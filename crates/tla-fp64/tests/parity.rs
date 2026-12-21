use std::path::PathBuf;
use std::process::Command;
use tla_fp64::{
    FINGERPRINT_POLYNOMIAL_COUNT, Fp64Table, FpExtension, FpValue, IRREDUCIBLE_POLYNOMIALS,
};

fn parity_cases() -> Vec<(&'static str, Vec<FpValue>)> {
    vec![
        ("bool_true", vec![FpValue::Bool(true)]),
        ("bool_false", vec![FpValue::Bool(false)]),
        ("int_zero", vec![FpValue::Int(0)]),
        ("int_pos", vec![FpValue::Int(42)]),
        ("int_neg", vec![FpValue::Int(-123_456_789)]),
        ("int_min", vec![FpValue::Int(i32::MIN)]),
        ("int_max", vec![FpValue::Int(i32::MAX)]),
        ("str_empty", vec![FpValue::Str(String::new())]),
        ("str_short", vec![FpValue::Str("abc".to_owned())]),
        (
            "str_long",
            vec![FpValue::Str("hello world, this is a longer string over 16 bytes!".to_owned())],
        ),
        ("str_utf16", vec![FpValue::Str("café 🚀".to_owned())]),
        ("tuple_empty", vec![FpValue::Tuple(vec![])]),
        (
            "tuple_mixed",
            vec![FpValue::Tuple(vec![
                FpValue::Int(1),
                FpValue::Str("two".to_owned()),
                FpValue::Bool(true),
                FpValue::Int(-5),
            ])],
        ),
        (
            "record_sorted",
            vec![FpValue::Record(vec![
                ("a".to_owned(), FpValue::Int(1)),
                ("b".to_owned(), FpValue::Bool(true)),
                ("c".to_owned(), FpValue::Str("xyz".to_owned())),
            ])],
        ),
        (
            "set_ints",
            vec![FpValue::Set(vec![
                FpValue::Int(1),
                FpValue::Int(2),
                FpValue::Int(3),
                FpValue::Int(10),
                FpValue::Int(100),
            ])],
        ),
        (
            "nested_state",
            vec![
                FpValue::Int(42),
                FpValue::Bool(false),
                FpValue::Str("state-name".to_owned()),
                FpValue::Tuple(vec![FpValue::Int(1), FpValue::Int(2), FpValue::Int(3)]),
                FpValue::Record(vec![
                    ("count".to_owned(), FpValue::Int(7)),
                    (
                        "items".to_owned(),
                        FpValue::Set(vec![
                            FpValue::Str("alpha".to_owned()),
                            FpValue::Str("beta".to_owned()),
                        ]),
                    ),
                ]),
                FpValue::Function(vec![
                    (FpValue::Str("k1".to_owned()), FpValue::Int(10)),
                    (FpValue::Str("k2".to_owned()), FpValue::Int(20)),
                ]),
            ],
        ),
    ]
}

#[test]
fn polynomial_table_matches_tlc_count_and_initial_fp() {
    assert_eq!(FINGERPRINT_POLYNOMIAL_COUNT, 131);
    for (index, &expected_poly) in IRREDUCIBLE_POLYNOMIALS.iter().enumerate() {
        let table = Fp64Table::new(index);
        assert_eq!(table.polynomial_index(), index);
        assert_eq!(table.polynomial(), expected_poly);
        assert_eq!(table.initial_fingerprint(), expected_poly);
    }
    assert!(Fp64Table::try_new(FINGERPRINT_POLYNOMIAL_COUNT).is_none());
}

struct GoldenPoly {
    poly_idx: usize,
    expected_poly: u64,
    cases: &'static [(&'static str, u64)],
}

const GOLDEN_EXPECTED: &[GoldenPoly] = &[
    GoldenPoly {
        poly_idx: 0,
        expected_poly: 0x9114_98ae_0e66_bad6,
        cases: &[
            ("bool_true", 0x6716_0b34_d23c_0a57),
            ("bool_false", 0xd912_ae59_071c_ef72),
            ("int_zero", 0xd0ba_3e88_0dcd_d983),
            ("int_pos", 0xd9f2_52e3_1aec_0f7a),
            ("int_neg", 0x2536_2c95_368a_7e24),
            ("int_min", 0x41ae_a626_03ab_6355),
            ("int_max", 0xbdf7_d22f_6e98_bb21),
            ("str_empty", 0x2d2c_4900_0856_a2b1),
            ("str_short", 0x7212_9dcd_5334_cbd6),
            ("str_long", 0xc3bc_d25a_4882_57c8),
            ("str_utf16", 0x503c_b59a_92f7_366c),
            ("tuple_empty", 0x4098_b34c_3ef7_abbc),
            ("tuple_mixed", 0xeb4d_b62c_65fb_9819),
            ("record_sorted", 0xd590_23fb_5f37_2b2b),
            ("set_ints", 0xe2c0_1a30_b8fc_2c93),
            ("nested_state", 0xe2cc_00ba_936a_08d8),
        ],
    },
    GoldenPoly {
        poly_idx: 1,
        expected_poly: 0xda8a_0ba6_6dae_0181,
        cases: &[
            ("bool_true", 0xe71d_b628_3834_af6f),
            ("bool_false", 0xef0b_6ee1_f435_877d),
            ("int_zero", 0x9ad6_2478_86d9_fcf9),
            ("int_pos", 0x6e61_5b32_ca68_c019),
            ("int_neg", 0xb9e7_9c79_82c4_3316),
            ("int_min", 0x405c_2fde_eb77_fd78),
            ("int_max", 0x5f9d_8b66_4a83_38d8),
            ("str_empty", 0x65f9_b151_e26c_afa7),
            ("str_short", 0x515d_2704_eb70_ddd3),
            ("str_long", 0xccfd_7bea_e13f_26a6),
            ("str_utf16", 0x422b_e2e3_fe8d_125a),
            ("tuple_empty", 0x0c40_5e44_a2b4_b787),
            ("tuple_mixed", 0x6717_8177_cb8f_5ef8),
            ("record_sorted", 0x057a_ff03_cdcf_cde9),
            ("set_ints", 0xa230_8502_578b_a843),
            ("nested_state", 0x7d4f_076d_609e_bfe0),
        ],
    },
    GoldenPoly {
        poly_idx: 36,
        expected_poly: 0xd9d6_0a9f_eff4_521a,
        cases: &[
            ("bool_true", 0x1cb0_fad5_7657_679e),
            ("bool_false", 0xd0a6_099a_e51d_2bae),
            ("int_zero", 0x29d1_a795_bfea_dcf9),
            ("int_pos", 0xe865_3390_dec6_7b82),
            ("int_neg", 0x017e_4754_f9cf_44ad),
            ("int_min", 0xf007_ad0a_501e_8ee3),
            ("int_max", 0x36dc_5a1c_86c9_92c1),
            ("str_empty", 0xda77_deb2_a02b_91b6),
            ("str_short", 0xe225_61c3_9d50_9ad4),
            ("str_long", 0x2e17_5579_9067_f3c6),
            ("str_utf16", 0x0a8f_059d_9098_bd9f),
            ("tuple_empty", 0x8010_6976_7f3e_a1af),
            ("tuple_mixed", 0xbb42_b657_d3a4_81fa),
            ("record_sorted", 0xbfbb_2c4b_6045_aafc),
            ("set_ints", 0x4f03_d40a_e593_edce),
            ("nested_state", 0x329f_5878_ad85_2466),
        ],
    },
    GoldenPoly {
        poly_idx: 111,
        expected_poly: 0x8ebe_9dad_c886_58ba,
        cases: &[
            ("bool_true", 0x1c47_d02e_0eee_6abc),
            ("bool_false", 0x0741_1037_dc54_dd42),
            ("int_zero", 0x4dcd_4877_0635_8df1),
            ("int_pos", 0x8f39_ed48_3dc9_50c6),
            ("int_neg", 0x947d_4fd6_d371_06a1),
            ("int_min", 0xc373_d5da_ceb3_d54b),
            ("int_max", 0xbb9d_8a32_c697_7251),
            ("str_empty", 0xa0de_573c_f187_9f4d),
            ("str_short", 0x29ef_ff1d_c0c4_a95c),
            ("str_long", 0xd839_35fb_5d9d_b659),
            ("str_utf16", 0x1f02_7f04_9eed_b84b),
            ("tuple_empty", 0xde06_78b4_6be8_149e),
            ("tuple_mixed", 0x713d_6343_6cc5_6c53),
            ("record_sorted", 0xe965_f48a_23b5_6640),
            ("set_ints", 0x525d_1449_7979_94b9),
            ("nested_state", 0x24bc_7995_e930_95c3),
        ],
    },
];

#[test]
fn golden_parity_against_ts_fingerprint_across_polynomials() {
    let cases = parity_cases();
    for entry in GOLDEN_EXPECTED {
        let table = Fp64Table::new(entry.poly_idx);
        assert_eq!(table.polynomial(), entry.expected_poly);
        for ((name, state), &(exp_name, exp_fp)) in cases.iter().zip(entry.cases.iter()) {
            assert_eq!(*name, exp_name);
            let actual = table.fingerprint_state(state);
            assert_eq!(
                actual, exp_fp,
                "mismatch for poly={} case={name}: got 0x{actual:016x}, expected 0x{exp_fp:016x}",
                entry.poly_idx
            );
        }
    }
}

#[test]
fn extend_long_matches_byte_by_byte() {
    for poly_idx in [0, 1, 36, 111] {
        let table = Fp64Table::new(poly_idx);
        for sample in [0_i64, 1, -1, i64::MIN, i64::MAX, 0x0123_4567_89ab_cdef_i64] {
            let via_long = table.extend_long(table.initial_fingerprint(), sample);
            let mut via_bytes = table.initial_fingerprint();
            for byte in sample.to_le_bytes() {
                via_bytes = table.extend_byte(via_bytes, byte);
            }
            assert_eq!(via_long, via_bytes);
        }
    }
}

#[test]
fn shift_by_bytes_and_combine_extensions_match_direct_extension() {
    for poly_idx in [0, 36, 111] {
        let table = Fp64Table::new(poly_idx);
        let init = table.initial_fingerprint();

        for length in [0_usize, 1, 3, 4, 5, 15, 16, 17, 31, 32, 64, 160, 513, 4096] {
            let shifted = table.shift_by_bytes(init, length);
            let mut direct = init;
            for _ in 0..length {
                direct = table.extend_byte(direct, 0);
            }
            assert_eq!(shifted, direct, "shift mismatch at poly={poly_idx} len={length}");
        }

        let cases = parity_cases();
        let (_, nested) = cases.last().expect("nested_state case exists");
        let direct_fp = table.fingerprint_state(nested);

        let mut combined = FpExtension { byte_len: 0, fp: 0 };
        for value in nested {
            let ext = table.extension_of_value(value);
            combined = table.combine_extensions(combined, ext);
        }
        let via_extension = table.apply_extension(init, combined);
        assert_eq!(via_extension, direct_fp);
    }
}

#[test]
fn live_node_parity_against_ts_fingerprint_module() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir
        .parent()
        .and_then(|parent| parent.parent())
        .expect("crate lives under repo/crates/tla-fp64");
    let ts_file = repo_root.join("packages/tla-ts/src/tlc/fingerprint.ts");
    if !ts_file.exists() {
        return;
    }

    let script = r#"
import { registerHooks } from "node:module";
import { existsSync } from "node:fs";
import { fileURLToPath, pathToFileURL } from "node:url";
import { dirname, resolve } from "node:path";

registerHooks({
  resolve(specifier, context, nextResolve) {
    if (specifier.startsWith(".") && context.parentURL && !specifier.endsWith(".ts") && !specifier.endsWith(".js")) {
      const candidate = resolve(dirname(fileURLToPath(context.parentURL)), specifier + ".ts");
      if (existsSync(candidate)) {
        return { url: pathToFileURL(candidate).href, shortCircuit: true };
      }
    }
    return nextResolve(specifier, context);
  },
});

const { setFingerprintPolynomial, getTlcFingerprint } = await import("./packages/tla-ts/src/tlc/fingerprint.ts");
const { createSet, createTuple, createRecord, createFunction } = await import("./packages/tla-ts/src/values.ts");

const state = [
  42,
  false,
  "state-name",
  createTuple([1, 2, 3]),
  createRecord([["count", 7], ["items", createSet(["alpha", "beta"])]]),
  createFunction([["k1", 10], ["k2", 20]]),
];

for (const polyIdx of [0, 1, 36, 111]) {
  setFingerprintPolynomial(polyIdx);
  console.log(`${polyIdx}:${getTlcFingerprint(state).toString(16).padStart(16, "0")}`);
}
"#;

    let output = Command::new("node")
        .current_dir(repo_root)
        .args(["--input-type=module", "-e", script])
        .output();

    let Ok(output) = output else {
        return;
    };
    assert!(
        output.status.success(),
        "node parity helper failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );

    let cases = parity_cases();
    let (_, nested) = cases.last().expect("nested_state case exists");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut checked = 0usize;
    for line in stdout.lines() {
        let Some((poly_str, hex)) = line.split_once(':') else {
            continue;
        };
        let poly_idx: usize = poly_str.parse().expect("valid poly index");
        let ts_fp = u64::from_str_radix(hex, 16).expect("valid hex fp");
        let rust_fp = Fp64Table::new(poly_idx).fingerprint_state(nested);
        assert_eq!(rust_fp, ts_fp, "live TS parity failed for poly={poly_idx}");
        checked += 1;
    }
    assert_eq!(checked, 4);
}
