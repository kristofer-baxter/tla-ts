use oxc::ast::ast::{
    Argument, ArrayExpression, ArrayExpressionElement, AssignmentExpression, AssignmentOperator,
    AssignmentTarget, BinaryExpression, BinaryOperator, ChainElement, ChainExpression, Expression,
    LogicalOperator, ObjectExpression, ObjectPropertyKind, PropertyKey, PropertyKind,
    SimpleAssignmentTarget, TemplateLiteral, UnaryExpression, UnaryOperator, UpdateOperator,
};
use tla_core::{Symbol, intern};

use crate::error::HeapError;
use crate::ir::{
    AssignOp, AssignTarget, BinaryOp, CallArg, Expr, LogicalOp, MemberKey, ObjectProp, UnaryOp,
    UpdateOp,
};
use crate::lower::Lowerer;

pub(crate) fn property_key_static(key: &PropertyKey<'_>) -> Result<Symbol, HeapError> {
    match key {
        PropertyKey::StaticIdentifier(ident) => Ok(intern(ident.name.as_str())),
        PropertyKey::StringLiteral(lit) => Ok(intern(lit.value.as_str())),
        PropertyKey::NumericLiteral(lit) => Ok(intern(&crate::value::format_js_number(lit.value))),
        other => Err(HeapError::Unsupported {
            feature: String::from("property key"),
            detail: format!("{other:?}"),
        }),
    }
}

impl Lowerer {
    fn lower_template_literal(&mut self, tpl: &TemplateLiteral<'_>) -> Result<Expr, HeapError> {
        let quasis = tpl
            .quasis
            .iter()
            .map(|q| intern(q.value.cooked.as_ref().map_or(q.value.raw.as_str(), |s| s.as_str())))
            .collect();
        let mut exprs = Vec::with_capacity(tpl.expressions.len());
        for item in &tpl.expressions {
            exprs.push(self.lower_expr(item)?);
        }
        Ok(Expr::Template { quasis, exprs })
    }

    fn lower_array_expr(&mut self, arr: &ArrayExpression<'_>) -> Result<Expr, HeapError> {
        let mut items = Vec::with_capacity(arr.elements.len());
        for elem in &arr.elements {
            match elem {
                ArrayExpressionElement::SpreadElement(spread) => {
                    items.push(CallArg::Spread(self.lower_expr(&spread.argument)?));
                }
                ArrayExpressionElement::Elision(_) => {
                    items.push(CallArg::Expr(Expr::Undefined));
                }
                other => {
                    items.push(CallArg::Expr(self.lower_expr(other.to_expression())?));
                }
            }
        }
        Ok(Expr::Array(items))
    }

    fn lower_object_expr(&mut self, obj: &ObjectExpression<'_>) -> Result<Expr, HeapError> {
        let mut props = Vec::with_capacity(obj.properties.len());
        for prop in &obj.properties {
            match prop {
                ObjectPropertyKind::ObjectProperty(kv) => {
                    let key = self.lower_property_key(&kv.key, kv.computed)?;
                    match kv.kind {
                        PropertyKind::Get => {
                            let Expression::FunctionExpression(func) = &kv.value else {
                                return Err(HeapError::Unsupported {
                                    feature: String::from("object getter"),
                                    detail: String::from(
                                        "getter value must be a function expression",
                                    ),
                                });
                            };
                            let fn_id = self.lower_function(func)?;
                            props.push(ObjectProp::Getter { key, fn_id });
                        }
                        PropertyKind::Set => {
                            let Expression::FunctionExpression(func) = &kv.value else {
                                return Err(HeapError::Unsupported {
                                    feature: String::from("object setter"),
                                    detail: String::from(
                                        "setter value must be a function expression",
                                    ),
                                });
                            };
                            let fn_id = self.lower_function(func)?;
                            props.push(ObjectProp::Setter { key, fn_id });
                        }
                        PropertyKind::Init => {
                            let value = self.lower_expr(&kv.value)?;
                            props.push(ObjectProp::KeyValue { key, value });
                        }
                    }
                }
                ObjectPropertyKind::SpreadProperty(spread) => {
                    props.push(ObjectProp::Spread(self.lower_expr(&spread.argument)?));
                }
            }
        }
        Ok(Expr::Object(props))
    }

    fn lower_unary_expr(&mut self, unary: &UnaryExpression<'_>) -> Result<Expr, HeapError> {
        if unary.operator == UnaryOperator::Delete {
            return match self.lower_expr(&unary.argument)? {
                Expr::Member { object, property, optional } => {
                    Ok(Expr::Delete { object, property, optional })
                }
                Expr::Chain(inner) => match *inner {
                    Expr::Member { object, property, optional } => {
                        Ok(Expr::Delete { object, property, optional })
                    }
                    other => {
                        Ok(Expr::Sequence(vec![Expr::Chain(Box::new(other)), Expr::Bool(true)]))
                    }
                },
                _ => Ok(Expr::Bool(true)),
            };
        }
        let op = match unary.operator {
            UnaryOperator::LogicalNot => UnaryOp::Not,
            UnaryOperator::UnaryNegation => UnaryOp::Neg,
            UnaryOperator::UnaryPlus => UnaryOp::Plus,
            UnaryOperator::BitwiseNot => UnaryOp::BitNot,
            UnaryOperator::Typeof => UnaryOp::Typeof,
            UnaryOperator::Void => UnaryOp::Void,
            UnaryOperator::Delete => unreachable!(),
        };
        Ok(Expr::Unary { op, arg: Box::new(self.lower_expr(&unary.argument)?) })
    }

    fn lower_binary_expr(&mut self, bin: &BinaryExpression<'_>) -> Result<Expr, HeapError> {
        let op = match bin.operator {
            BinaryOperator::Addition => BinaryOp::Add,
            BinaryOperator::Subtraction => BinaryOp::Sub,
            BinaryOperator::Multiplication => BinaryOp::Mul,
            BinaryOperator::Division => BinaryOp::Div,
            BinaryOperator::Remainder => BinaryOp::Rem,
            BinaryOperator::Exponential => BinaryOp::Pow,
            BinaryOperator::StrictEquality => BinaryOp::StrictEq,
            BinaryOperator::StrictInequality => BinaryOp::StrictNe,
            BinaryOperator::Equality => BinaryOp::LooseEq,
            BinaryOperator::Inequality => BinaryOp::LooseNe,
            BinaryOperator::LessThan => BinaryOp::Lt,
            BinaryOperator::LessEqualThan => BinaryOp::Le,
            BinaryOperator::GreaterThan => BinaryOp::Gt,
            BinaryOperator::GreaterEqualThan => BinaryOp::Ge,
            BinaryOperator::BitwiseAnd => BinaryOp::BitAnd,
            BinaryOperator::BitwiseOR => BinaryOp::BitOr,
            BinaryOperator::BitwiseXOR => BinaryOp::BitXor,
            BinaryOperator::ShiftLeft => BinaryOp::Shl,
            BinaryOperator::ShiftRight => BinaryOp::Shr,
            BinaryOperator::ShiftRightZeroFill => BinaryOp::UShr,
            BinaryOperator::In => BinaryOp::In,
            BinaryOperator::Instanceof => BinaryOp::Instanceof,
        };
        Ok(Expr::Binary {
            op,
            left: Box::new(self.lower_expr(&bin.left)?),
            right: Box::new(self.lower_expr(&bin.right)?),
        })
    }

    fn lower_assignment_expr(
        &mut self,
        assign: &AssignmentExpression<'_>,
    ) -> Result<Expr, HeapError> {
        let op = match assign.operator {
            AssignmentOperator::Assign => AssignOp::Assign,
            AssignmentOperator::Addition => AssignOp::AddAssign,
            AssignmentOperator::Subtraction => AssignOp::SubAssign,
            AssignmentOperator::Multiplication => AssignOp::MulAssign,
            AssignmentOperator::Division => AssignOp::DivAssign,
            AssignmentOperator::Remainder => AssignOp::RemAssign,
            AssignmentOperator::LogicalAnd => AssignOp::AndAssign,
            AssignmentOperator::LogicalOr => AssignOp::OrAssign,
            AssignmentOperator::LogicalNullish => AssignOp::NullishAssign,
            other => {
                return Err(HeapError::Unsupported {
                    feature: String::from("assignment operator"),
                    detail: format!("{other:?}"),
                });
            }
        };
        let target = self.lower_assign_target(&assign.left)?;
        let value = Box::new(self.lower_expr(&assign.right)?);
        Ok(Expr::Assign { op, target, value })
    }

    fn lower_chain_expr(&mut self, chain: &ChainExpression<'_>) -> Result<Expr, HeapError> {
        let inner = match &chain.expression {
            ChainElement::StaticMemberExpression(member) => Expr::Member {
                object: Box::new(self.lower_expr(&member.object)?),
                property: MemberKey::Static(intern(member.property.name.as_str())),
                optional: member.optional,
            },
            ChainElement::ComputedMemberExpression(member) => Expr::Member {
                object: Box::new(self.lower_expr(&member.object)?),
                property: MemberKey::Computed(Box::new(self.lower_expr(&member.expression)?)),
                optional: member.optional,
            },
            ChainElement::CallExpression(call) => Expr::Call {
                callee: Box::new(self.lower_expr(&call.callee)?),
                args: self.lower_call_args(&call.arguments)?,
                optional: call.optional,
            },
            other => {
                return Err(HeapError::Unsupported {
                    feature: String::from("chain expression"),
                    detail: format!("{other:?}"),
                });
            }
        };
        Ok(Expr::Chain(Box::new(inner)))
    }

    pub(crate) fn lower_expr(&mut self, expr: &Expression<'_>) -> Result<Expr, HeapError> {
        match expr {
            Expression::NullLiteral(_) => Ok(Expr::Null),
            Expression::BooleanLiteral(lit) => Ok(Expr::Bool(lit.value)),
            Expression::NumericLiteral(lit) => Ok(Expr::Num(lit.value)),
            Expression::StringLiteral(lit) => Ok(Expr::Str(intern(lit.value.as_str()))),
            Expression::ThisExpression(_) => Ok(Expr::This),
            Expression::Super(_) => Ok(Expr::Super),
            Expression::Identifier(ident) => {
                if ident.name == "undefined" {
                    Ok(Expr::Undefined)
                } else {
                    Ok(Expr::Ident(intern(ident.name.as_str())))
                }
            }
            Expression::ParenthesizedExpression(paren) => self.lower_expr(&paren.expression),
            Expression::TSAsExpression(ts) => self.lower_expr(&ts.expression),
            Expression::TSSatisfiesExpression(ts) => self.lower_expr(&ts.expression),
            Expression::TSNonNullExpression(ts) => self.lower_expr(&ts.expression),
            Expression::TSTypeAssertion(ts) => self.lower_expr(&ts.expression),
            Expression::TSInstantiationExpression(ts) => self.lower_expr(&ts.expression),
            Expression::TemplateLiteral(tpl) => self.lower_template_literal(tpl),
            Expression::ArrayExpression(arr) => self.lower_array_expr(arr),
            Expression::ObjectExpression(obj) => self.lower_object_expr(obj),
            Expression::ArrowFunctionExpression(arrow) => {
                Ok(Expr::Function(self.lower_arrow(arrow)?))
            }
            Expression::FunctionExpression(func) => Ok(Expr::Function(self.lower_function(func)?)),
            Expression::UnaryExpression(unary) => self.lower_unary_expr(unary),
            Expression::UpdateExpression(update) => {
                let op = match update.operator {
                    UpdateOperator::Increment => UpdateOp::Inc,
                    UpdateOperator::Decrement => UpdateOp::Dec,
                };
                let target = self.lower_simple_assign_target(&update.argument)?;
                Ok(Expr::Update { op, prefix: update.prefix, target })
            }
            Expression::BinaryExpression(bin) => self.lower_binary_expr(bin),
            Expression::LogicalExpression(logical) => {
                let op = match logical.operator {
                    LogicalOperator::And => LogicalOp::And,
                    LogicalOperator::Or => LogicalOp::Or,
                    LogicalOperator::Coalesce => LogicalOp::Nullish,
                };
                Ok(Expr::Logical {
                    op,
                    left: Box::new(self.lower_expr(&logical.left)?),
                    right: Box::new(self.lower_expr(&logical.right)?),
                })
            }
            Expression::ConditionalExpression(cond) => Ok(Expr::Conditional {
                test: Box::new(self.lower_expr(&cond.test)?),
                consequent: Box::new(self.lower_expr(&cond.consequent)?),
                alternate: Box::new(self.lower_expr(&cond.alternate)?),
            }),
            Expression::AssignmentExpression(assign) => self.lower_assignment_expr(assign),
            Expression::StaticMemberExpression(member) => Ok(Expr::Member {
                object: Box::new(self.lower_expr(&member.object)?),
                property: MemberKey::Static(intern(member.property.name.as_str())),
                optional: member.optional,
            }),
            Expression::ComputedMemberExpression(member) => Ok(Expr::Member {
                object: Box::new(self.lower_expr(&member.object)?),
                property: MemberKey::Computed(Box::new(self.lower_expr(&member.expression)?)),
                optional: member.optional,
            }),
            Expression::ChainExpression(chain) => self.lower_chain_expr(chain),
            Expression::CallExpression(call) => Ok(Expr::Call {
                callee: Box::new(self.lower_expr(&call.callee)?),
                args: self.lower_call_args(&call.arguments)?,
                optional: call.optional,
            }),
            Expression::NewExpression(new_expr) => Ok(Expr::New {
                callee: Box::new(self.lower_expr(&new_expr.callee)?),
                args: self.lower_call_args(&new_expr.arguments)?,
            }),
            Expression::AwaitExpression(await_expr) => {
                Ok(Expr::Await(Box::new(self.lower_expr(&await_expr.argument)?)))
            }
            Expression::SequenceExpression(seq) => {
                let mut exprs = Vec::with_capacity(seq.expressions.len());
                for item in &seq.expressions {
                    exprs.push(self.lower_expr(item)?);
                }
                Ok(Expr::Sequence(exprs))
            }
            other => Err(HeapError::Unsupported {
                feature: String::from("expression"),
                detail: format!("{other:?}"),
            }),
        }
    }

    fn lower_call_args(&mut self, args: &[Argument<'_>]) -> Result<Vec<CallArg>, HeapError> {
        let mut out = Vec::with_capacity(args.len());
        for arg in args {
            match arg {
                Argument::SpreadElement(spread) => {
                    out.push(CallArg::Spread(self.lower_expr(&spread.argument)?));
                }
                other => {
                    out.push(CallArg::Expr(self.lower_expr(other.to_expression())?));
                }
            }
        }
        Ok(out)
    }

    fn lower_property_key(
        &mut self,
        key: &PropertyKey<'_>,
        computed: bool,
    ) -> Result<MemberKey, HeapError> {
        if computed {
            return Ok(MemberKey::Computed(Box::new(self.lower_expr(key.to_expression())?)));
        }
        Ok(MemberKey::Static(property_key_static(key)?))
    }

    fn lower_assign_target(
        &mut self,
        target: &AssignmentTarget<'_>,
    ) -> Result<AssignTarget, HeapError> {
        match target {
            AssignmentTarget::AssignmentTargetIdentifier(ident) => {
                Ok(AssignTarget::Ident(intern(ident.name.as_str())))
            }
            AssignmentTarget::StaticMemberExpression(member) => Ok(AssignTarget::Member {
                object: Box::new(self.lower_expr(&member.object)?),
                property: MemberKey::Static(intern(member.property.name.as_str())),
            }),
            AssignmentTarget::ComputedMemberExpression(member) => Ok(AssignTarget::Member {
                object: Box::new(self.lower_expr(&member.object)?),
                property: MemberKey::Computed(Box::new(self.lower_expr(&member.expression)?)),
            }),
            AssignmentTarget::TSNonNullExpression(ts) => self.lower_expr_as_target(&ts.expression),
            AssignmentTarget::TSAsExpression(ts) => self.lower_expr_as_target(&ts.expression),
            other => Err(HeapError::Unsupported {
                feature: String::from("assignment target"),
                detail: format!("{other:?}"),
            }),
        }
    }

    fn lower_simple_assign_target(
        &mut self,
        target: &SimpleAssignmentTarget<'_>,
    ) -> Result<AssignTarget, HeapError> {
        match target {
            SimpleAssignmentTarget::AssignmentTargetIdentifier(ident) => {
                Ok(AssignTarget::Ident(intern(ident.name.as_str())))
            }
            SimpleAssignmentTarget::StaticMemberExpression(member) => Ok(AssignTarget::Member {
                object: Box::new(self.lower_expr(&member.object)?),
                property: MemberKey::Static(intern(member.property.name.as_str())),
            }),
            SimpleAssignmentTarget::ComputedMemberExpression(member) => Ok(AssignTarget::Member {
                object: Box::new(self.lower_expr(&member.object)?),
                property: MemberKey::Computed(Box::new(self.lower_expr(&member.expression)?)),
            }),
            other => Err(HeapError::Unsupported {
                feature: String::from("update target"),
                detail: format!("{other:?}"),
            }),
        }
    }

    fn lower_expr_as_target(&mut self, expr: &Expression<'_>) -> Result<AssignTarget, HeapError> {
        match expr {
            Expression::Identifier(ident) => Ok(AssignTarget::Ident(intern(ident.name.as_str()))),
            Expression::StaticMemberExpression(member) => Ok(AssignTarget::Member {
                object: Box::new(self.lower_expr(&member.object)?),
                property: MemberKey::Static(intern(member.property.name.as_str())),
            }),
            Expression::ComputedMemberExpression(member) => Ok(AssignTarget::Member {
                object: Box::new(self.lower_expr(&member.object)?),
                property: MemberKey::Computed(Box::new(self.lower_expr(&member.expression)?)),
            }),
            other => Err(HeapError::Unsupported {
                feature: String::from("assignment target expression"),
                detail: format!("{other:?}"),
            }),
        }
    }
}
