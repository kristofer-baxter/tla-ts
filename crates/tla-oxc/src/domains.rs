pub const DEFAULT_INT_MIN: i64 = -3;
pub const DEFAULT_INT_MAX: i64 = 3;
pub const DEFAULT_MAX_ARRAY_LENGTH: usize = 3;
pub const DEFAULT_MAX_ARG_TUPLES: usize = 10_000;
pub const DEFAULT_STATE_DOMAIN_LIMIT: usize = 1_000_000;
pub const DEFAULT_STRING_POOL: [&str; 3] = ["", "a", "b"];

/// Options controlling finite domain generation for TypeScript parameters and uninitialized state.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DomainOptions {
    pub int_min: i64,
    pub int_max: i64,
    pub max_array_length: usize,
    pub max_arg_tuples: usize,
}

impl Default for DomainOptions {
    fn default() -> Self {
        Self {
            int_min: DEFAULT_INT_MIN,
            int_max: DEFAULT_INT_MAX,
            max_array_length: DEFAULT_MAX_ARRAY_LENGTH,
            max_arg_tuples: DEFAULT_MAX_ARG_TUPLES,
        }
    }
}

/// One progressively smaller finite-domain generation rung used when parameter
/// cartesian products exceed `DomainOptions::max_arg_tuples`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DomainRung {
    pub strings: &'static [&'static str],
    pub max_len: usize,
    pub int_min: i64,
    pub int_max: i64,
}

/// Builds the three domain-shrinking rungs from `options`.
#[must_use]
pub fn build_rungs(options: DomainOptions) -> [DomainRung; 3] {
    let min = options.int_min;
    let max = options.int_max.max(min);
    let size = (max - min) + 1;

    let (r1_min, r1_max) = if size <= 3 {
        (min, max)
    } else if min <= -1 && max >= 1 {
        (-1, 1)
    } else {
        (min, min + 2)
    };

    let (r2_min, r2_max) = if size <= 2 {
        (min, max)
    } else if min <= 0 && max >= 1 {
        (0, 1)
    } else {
        (min, min + 1)
    };

    [
        DomainRung {
            strings: &DEFAULT_STRING_POOL,
            max_len: options.max_array_length,
            int_min: min,
            int_max: max,
        },
        DomainRung {
            strings: &DEFAULT_STRING_POOL[..2],
            max_len: options.max_array_length.min(2),
            int_min: r1_min,
            int_max: r1_max,
        },
        DomainRung {
            strings: &DEFAULT_STRING_POOL[..1],
            max_len: options.max_array_length.min(1),
            int_min: r2_min,
            int_max: r2_max,
        },
    ]
}

/// Computes the lexicographical cartesian product of `domains`.
#[must_use]
pub fn cartesian_product<T: Clone>(domains: &[Vec<T>]) -> Vec<Vec<T>> {
    let mut acc = vec![Vec::new()];
    for domain in domains {
        if domain.is_empty() {
            return Vec::new();
        }
        let mut next = Vec::with_capacity(acc.len() * domain.len());
        for prefix in &acc {
            for item in domain {
                let mut tuple = Vec::with_capacity(prefix.len() + 1);
                tuple.extend_from_slice(prefix);
                tuple.push(item.clone());
                next.push(tuple);
            }
        }
        acc = next;
    }
    acc
}
