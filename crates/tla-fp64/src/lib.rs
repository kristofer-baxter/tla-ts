use std::sync::OnceLock;

/// TLC's `FP64.Polys`, the 131 degree-64 irreducible polynomials over GF(2) selectable via `-fp`.
pub const IRREDUCIBLE_POLYNOMIALS: [u64; 131] = [
    0x9114_98ae_0e66_bad6,
    0xda8a_0ba6_6dae_0181,
    0xc02f_176b_8f26_8d9f,
    0xd617_bb12_20fc_7812,
    0xc6fd_951a_d34f_9f74,
    0xdd18_97bd_9917_04d4,
    0xf539_4c54_1cbf_d343,
    0xb1dd_ed37_b5c7_b8f7,
    0xb713_ff61_039d_c632,
    0xdfb3_40cb_2fb0_3d43,
    0xbc3e_7e4c_5ecb_76a3,
    0xdbb4_b134_9cd7_058a,
    0xf53e_9dcb_9e91_5cdf,
    0xca5f_58e9_0dd0_1848,
    0x80e7_ff44_0689_1aa1,
    0xab54_1bf8_81fa_8571,
    0xbf27_4e07_ac54_99d5,
    0x939b_1ea9_3304_0a4e,
    0xb791_a595_448d_75b1,
    0x8bf8_8d6e_f855_63a2,
    0xecb3_3ec3_3951_3a53,
    0xfa2d_3e72_2db5_208a,
    0xb4e2_058a_ac47_9d24,
    0xafbd_6474_e721_3b82,
    0x98c1_694d_14ff_aeef,
    0xe188_fb5c_0a12_5e24,
    0xfa71_cc38_6548_7d80,
    0x8911_35f7_c1c9_4569,
    0xcf77_cdd1_6d22_e3e6,
    0xeb5e_3a1d_2e2b_b4b5,
    0x92f7_f5b6_9cd0_0c55,
    0xa9fb_be40_ca3b_9ae9,
    0x84a7_b33d_8529_5bde,
    0xebd4_680d_bb6f_dee2,
    0xa31f_c46a_0583_b4d0,
    0xa792_c94f_15de_3e49,
    0xd9d6_0a9f_eff4_521a,
    0x9227_ba31_dfdd_a04b,
    0xfb4c_89c6_07ce_162d,
    0xa89b_3b2e_0147_9cc0,
    0xb35a_0c2a_28b8_9f7d,
    0x91d0_b700_b99d_9ec2,
    0xf064_6bbd_a050_20b0,
    0xcb5d_5f63_ce04_3056,
    0xd276_b6a0_4f42_a1b8,
    0xbc1a_7a7d_bfeb_47a3,
    0xe138_acff_7a96_3036,
    0xed86_0223_c155_7ee7,
    0x9b24_91e9_8015_0ab6,
    0xe7e0_3dd8_a5b4_e59e,
    0xaaa3_f5ea_c516_783c,
    0xfe78_cc26_7a72_4180,
    0xc225_19a2_1edf_ac64,
    0xcdb2_9419_33fe_c60f,
    0xc5f4_8555_1ef3_8aa1,
    0xa192_93d2_50bd_3335,
    0xa4d4_c215_a50b_7afe,
    0xc115_5176_406a_5070,
    0xecad_aa82_00e1_23ec,
    0xbacf_e629_d58b_2f08,
    0xded9_9108_2148_cb42,
    0x9a0c_cbe5_deaa_88db,
    0x9a83_246f_3420_61bb,
    0xb714_8284_2297_ab05,
    0xf240_7eeb_9975_92bd,
    0xb7b4_3d4b_5c4c_4bcc,
    0xb339_a256_8221_ffe7,
    0xdb4b_6b37_9446_ef9e,
    0xe43c_205b_b5c0_b2b6,
    0xe8e1_d141_f19d_6db0,
    0xd19e_8710_a4ea_1c86,
    0x9704_cecf_a8d6_d07b,
    0xb0a3_5716_162c_3f26,
    0xa2a6_8c0c_f563_90ac,
    0xe4a7_4bc6_01c9_5b46,
    0xe668_fff6_7559_5e56,
    0xe0ea_77eb_e06f_abbb,
    0xa8bb_94f5_8527_9523,
    0xbeb6_67b4_2b68_4f21,
    0xd7b6_5410_189e_28af,
    0x8572_2037_beff_c5b9,
    0xe7e7_c5f7_7342_6204,
    0xa5fd_0cc8_e060_c6f4,
    0xb8f9_1ee9_065d_cf95,
    0xb404_7008_040f_8b50,
    0xecb9_ab62_91c8_cfcc,
    0xe08b_b9b7_0caa_d6df,
    0xd6e0_86a3_01d9_5d56,
    0xf6a8_08f5_f3fb_9da3,
    0xfa74_b8a8_ef86_fbc5,
    0xa0b6_b33b_a9e6_381c,
    0x8c78_7034_2787_3dbb,
    0xc551_6ea4_2301_1021,
    0xb075_cce8_528a_e7e2,
    0x92e4_a379_79e2_b13b,
    0xafc9_ab00_0ed8_1026,
    0xf187_3f2a_861a_518a,
    0xf885_d6b3_5770_192c,
    0xd2a8_2f27_f71f_5f7e,
    0xd5e7_a4dd_8beb_2d9f,
    0xbab9_e7e6_5dc2_3e0f,
    0xd5fc_877c_0bdf_5b85,
    0xab42_8169_b9f3_1c02,
    0xb7b1_351f_9266_d3ea,
    0xfad5_6491_4328_f635,
    0x9623_ecb1_000d_b9bd,
    0x88d3_71ec_6644_c892,
    0xd0a7_1270_573e_271c,
    0xbd20_0d76_3f9d_81b4,
    0x8484_fd96_374b_f2ea,
    0xe0d0_8107_4943_2294,
    0x8ebe_9dad_c886_58ba,
    0xf626_8c58_993a_e542,
    0xd6cc_88fe_d0d3_59c9,
    0xbcad_db8d_40a1_6690,
    0x9281_7c6d_b421_cbf6,
    0xac63_7211_20a3_71b5,
    0xd6cc_137f_dced_0820,
    0xf1c5_fbae_bb61_7bd7,
    0xac35_d78c_7652_37a5,
    0xbd0a_471f_a9a2_3116,
    0x943a_7031_b946_a5ae,
    0xe4e8_3520_cb1a_aebb,
    0xe92a_4b73_246d_d124,
    0xafc1_e070_787c_4c86,
    0xdfe8_4d42_cf06_286b,
    0x8b29_ec96_2e4b_964b,
    0x807e_b5de_812e_de0f,
    0xa3cd_7129_9c8b_3bfd,
    0x845b_8031_ef88_6f35,
    0x91f5_a5fa_9c55_15a5,
];

pub const FINGERPRINT_POLYNOMIAL_COUNT: usize = IRREDUCIBLE_POLYNOMIALS.len();

pub const BOOL_VALUE: u8 = 0;
pub const INT_VALUE: u8 = 1;
pub const STRING_VALUE: u8 = 3;
pub const SET_ENUM_VALUE: u8 = 5;
pub const FCN_RCD_VALUE: u8 = 9;
pub const MODEL_VALUE: u8 = 21;

const POLYNOMIAL_BYTE: usize = 0x80;
const ZERO_POWER_SLOTS: usize = 28;

/// A cached GF(2)[x]/P(x) fingerprint delta of `byte_len` bytes starting from `0`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FpExtension {
    pub byte_len: usize,
    pub fp: u64,
}

/// Canonical TLA+ value representation for TLC FP64 fingerprinting.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FpValue {
    Bool(bool),
    Int(i32),
    Str(String),
    Utf16Str(Vec<u16>),
    Model { rank: i32 },
    Set(Vec<FpValue>),
    Tuple(Vec<FpValue>),
    Record(Vec<(String, FpValue)>),
    Function(Vec<(FpValue, FpValue)>),
}

/// Precomputed slice-by-4 and GF(2) zero-shift tables for one TLC FP64 polynomial.
#[derive(Debug)]
pub struct Fp64Table {
    polynomial_index: usize,
    polynomial: u64,
    slice: [[u64; 256]; 4],
    zero_power_tables: [OnceLock<Box<[u64; 2048]>>; ZERO_POWER_SLOTS],
}

impl Fp64Table {
    /// Builds tables for the TLC polynomial at `polynomial_index` (`0..131`).
    pub fn new(polynomial_index: usize) -> Self {
        Self::try_new(polynomial_index).unwrap_or_else(|| {
            panic!(
                "invalid TLC polynomial index {polynomial_index} (expected 0..{FINGERPRINT_POLYNOMIAL_COUNT})"
            )
        })
    }

    /// Builds tables for `polynomial_index`, returning `None` if out of range.
    pub fn try_new(polynomial_index: usize) -> Option<Self> {
        let polynomial = *IRREDUCIBLE_POLYNOMIALS.get(polynomial_index)?;
        let mut powers = [0u64; 72];
        let mut power = 1u64 << 63;
        for slot in &mut powers {
            *slot = power;
            power = (power >> 1) ^ if (power & 1) == 0 { 0 } else { polynomial };
        }

        let mut slice_0 = [0u64; 256];
        for (byte, entry) in slice_0.iter_mut().enumerate() {
            let mut acc = 0u64;
            for bit in 0..8 {
                if ((byte >> bit) & 1) != 0 {
                    acc ^= powers[71 - bit];
                }
            }
            *entry = acc;
        }

        let slice_1 = extend_slice(&slice_0, &slice_0);
        let slice_2 = extend_slice(&slice_1, &slice_0);
        let slice_3 = extend_slice(&slice_2, &slice_0);

        Some(Self {
            polynomial_index,
            polynomial,
            slice: [slice_0, slice_1, slice_2, slice_3],
            zero_power_tables: std::array::from_fn(|_| OnceLock::new()),
        })
    }

    pub const fn polynomial_index(&self) -> usize {
        self.polynomial_index
    }

    pub const fn polynomial(&self) -> u64 {
        self.polynomial
    }

    /// Initial TLC state fingerprint (`SLICE_0[0x80] == polynomial`).
    pub const fn initial_fingerprint(&self) -> u64 {
        self.slice[0][POLYNOMIAL_BYTE]
    }

    #[inline]
    pub fn extend_byte(&self, fp: u64, byte: u8) -> u64 {
        let low_byte = (fp & 0xff) as u8;
        let index = usize::from(byte ^ low_byte);
        (fp >> 8) ^ self.slice[0][index]
    }

    #[inline]
    pub fn extend_int(&self, fp: u64, word: i32) -> u64 {
        let low_word = (fp & 0xffff_ffff) as u32;
        let mixed = low_word ^ word.cast_unsigned();
        let first = (mixed & 0xff) as usize;
        let second = ((mixed >> 8) & 0xff) as usize;
        let third = ((mixed >> 16) & 0xff) as usize;
        let fourth = (mixed >> 24) as usize;
        (fp >> 32)
            ^ self.slice[3][first]
            ^ self.slice[2][second]
            ^ self.slice[1][third]
            ^ self.slice[0][fourth]
    }

    #[inline]
    pub fn extend_long(&self, fp: u64, word: i64) -> u64 {
        let bits = word.cast_unsigned();
        let low = (bits & 0xffff_ffff) as u32;
        let high = (bits >> 32) as u32;
        let fp = self.extend_int(fp, low.cast_signed());
        self.extend_int(fp, high.cast_signed())
    }

    #[inline]
    pub fn extend_bool(&self, fp: u64, value: bool) -> u64 {
        let fp = self.extend_byte(fp, BOOL_VALUE);
        self.extend_byte(fp, if value { b't' } else { b'f' })
    }

    #[inline]
    pub fn extend_int_value(&self, fp: u64, value: i32) -> u64 {
        let fp = self.extend_byte(fp, INT_VALUE);
        self.extend_int(fp, value)
    }

    #[inline]
    pub fn extend_model_value(&self, fp: u64, string_rank: i32) -> u64 {
        let fp = self.extend_byte(fp, MODEL_VALUE);
        self.extend_int(fp, string_rank.wrapping_add(1))
    }

    #[inline]
    pub fn extend_set_header(&self, fp: u64, len: i32) -> u64 {
        let fp = self.extend_byte(fp, SET_ENUM_VALUE);
        self.extend_int(fp, len)
    }

    #[inline]
    pub fn extend_function_header(&self, fp: u64, len: i32) -> u64 {
        let fp = self.extend_byte(fp, FCN_RCD_VALUE);
        self.extend_int(fp, len)
    }

    /// Extends a string matching TLC / `fingerprint.ts`:
    /// tag `STRING_VALUE`, 32-bit UTF-16 code unit length, and the low 8 bits of each UTF-16 code unit.
    pub fn extend_string(&self, fp: u64, text: &str) -> (u64, usize) {
        if text.is_ascii() {
            let bytes = text.as_bytes();
            let len = bytes.len();
            let mut fp = self.extend_byte(fp, STRING_VALUE);
            let len_i32 = i32::try_from(len).expect("string length fits in i32");
            fp = self.extend_int(fp, len_i32);
            let (chunks, remainder) = bytes.as_chunks::<4>();
            for &chunk in chunks {
                let word = u32::from_le_bytes(chunk);
                fp = self.extend_int(fp, word.cast_signed());
            }
            for &byte in remainder {
                fp = self.extend_byte(fp, byte);
            }
            return (fp, 5 + len);
        }

        let units: Vec<u16> = text.encode_utf16().collect();
        self.extend_utf16_string(fp, &units)
    }

    /// Extends a UTF-16 code unit sequence (supporting lone surrogates and non-BMP pairs).
    pub fn extend_utf16_string(&self, fp: u64, units: &[u16]) -> (u64, usize) {
        let len = units.len();
        let mut fp = self.extend_byte(fp, STRING_VALUE);
        let len_i32 = i32::try_from(len).expect("UTF-16 string length fits in i32");
        fp = self.extend_int(fp, len_i32);
        let (chunks, remainder) = units.as_chunks::<4>();
        for &chunk in chunks {
            let word = u32::from_le_bytes([
                (chunk[0] & 0xff) as u8,
                (chunk[1] & 0xff) as u8,
                (chunk[2] & 0xff) as u8,
                (chunk[3] & 0xff) as u8,
            ]);
            fp = self.extend_int(fp, word.cast_signed());
        }
        for &unit in remainder {
            fp = self.extend_byte(fp, (unit & 0xff) as u8);
        }
        (fp, 5 + len)
    }

    /// Shifts `fp` by `byte_len` zero bytes in GF(2)[x]/P(x) in O(log(`byte_len`)).
    pub fn shift_by_bytes(&self, mut fp: u64, byte_len: usize) -> u64 {
        if fp == 0 || byte_len == 0 {
            return fp;
        }
        let mut remaining = byte_len & 15;
        while remaining >= 4 {
            fp = self.extend_int(fp, 0);
            remaining -= 4;
        }
        while remaining > 0 {
            fp = self.extend_byte(fp, 0);
            remaining -= 1;
        }
        let mut blocks = byte_len >> 4;
        let mut power_slot = 0usize;
        while blocks != 0 {
            if (blocks & 1) != 0 {
                let table = self.zero_power_table(power_slot);
                fp = apply_zero_table(table, fp);
            }
            blocks >>= 1;
            power_slot += 1;
        }
        fp
    }

    /// Combines two cached zero-initial extensions: `ext(A || B) = shift(A, len(B)) ^ B`.
    #[inline]
    pub fn combine_extensions(&self, first: FpExtension, second: FpExtension) -> FpExtension {
        let shifted = self.shift_by_bytes(first.fp, second.byte_len);
        FpExtension { byte_len: first.byte_len + second.byte_len, fp: shifted ^ second.fp }
    }

    /// Applies a cached zero-initial extension `ext` onto an existing fingerprint `fp`.
    #[inline]
    pub fn apply_extension(&self, fp: u64, ext: FpExtension) -> u64 {
        self.shift_by_bytes(fp, ext.byte_len) ^ ext.fp
    }

    /// Extends `fp` with a structured `FpValue`, returning `(new_fp, bytes_written)`.
    pub fn extend_value(&self, fp: u64, value: &FpValue) -> (u64, usize) {
        match value {
            FpValue::Bool(flag) => (self.extend_bool(fp, *flag), 2),
            FpValue::Int(num) => (self.extend_int_value(fp, *num), 5),
            FpValue::Str(text) => self.extend_string(fp, text),
            FpValue::Utf16Str(units) => self.extend_utf16_string(fp, units),
            FpValue::Model { rank } => (self.extend_model_value(fp, *rank), 5),
            FpValue::Set(elements) => {
                let count = i32::try_from(elements.len()).expect("set length fits in i32");
                let mut fp = self.extend_set_header(fp, count);
                let mut byte_len = 5usize;
                for element in elements {
                    let (next_fp, len) = self.extend_value(fp, element);
                    fp = next_fp;
                    byte_len += len;
                }
                (fp, byte_len)
            }
            FpValue::Tuple(elements) => {
                let count = i32::try_from(elements.len()).expect("tuple length fits in i32");
                let mut fp = self.extend_function_header(fp, count);
                let mut byte_len = 5usize;
                for (index, element) in elements.iter().enumerate() {
                    let key = i32::try_from(index + 1).expect("tuple index fits in i32");
                    fp = self.extend_int_value(fp, key);
                    byte_len += 5;
                    let (next_fp, len) = self.extend_value(fp, element);
                    fp = next_fp;
                    byte_len += len;
                }
                (fp, byte_len)
            }
            FpValue::Record(fields) => {
                let count = i32::try_from(fields.len()).expect("record length fits in i32");
                let mut fp = self.extend_function_header(fp, count);
                let mut byte_len = 5usize;
                for (name, field_value) in fields {
                    let (next_fp, key_len) = self.extend_string(fp, name);
                    let (next_fp, val_len) = self.extend_value(next_fp, field_value);
                    fp = next_fp;
                    byte_len += key_len + val_len;
                }
                (fp, byte_len)
            }
            FpValue::Function(entries) => {
                let count = i32::try_from(entries.len()).expect("function length fits in i32");
                let mut fp = self.extend_function_header(fp, count);
                let mut byte_len = 5usize;
                for (domain_key, range_val) in entries {
                    let (next_fp, key_len) = self.extend_value(fp, domain_key);
                    let (next_fp, val_len) = self.extend_value(next_fp, range_val);
                    fp = next_fp;
                    byte_len += key_len + val_len;
                }
                (fp, byte_len)
            }
        }
    }

    /// Computes a reusable zero-initial `FpExtension` for `value`.
    pub fn extension_of_value(&self, value: &FpValue) -> FpExtension {
        let (fp, byte_len) = self.extend_value(0, value);
        FpExtension { byte_len, fp }
    }

    /// Computes the TLC state fingerprint for an ordered slice of state variable values.
    pub fn fingerprint_state(&self, state: &[FpValue]) -> u64 {
        let mut fp = self.initial_fingerprint();
        for value in state {
            let (next_fp, _) = self.extend_value(fp, value);
            fp = next_fp;
        }
        fp
    }

    fn zero_power_table(&self, power_slot: usize) -> &[u64; 2048] {
        self.zero_power_tables[power_slot].get_or_init(|| {
            if power_slot == 0 {
                build_zero_run_table(&self.slice[0], 16)
            } else {
                let prev = self.zero_power_table(power_slot - 1);
                square_zero_table(prev)
            }
        })
    }
}

fn extend_slice(previous: &[u64; 256], slice_0: &[u64; 256]) -> [u64; 256] {
    let mut next = [0u64; 256];
    for (byte, out) in next.iter_mut().enumerate() {
        let value = previous[byte];
        let index = (value & 0xff) as usize;
        *out = (value >> 8) ^ slice_0[index];
    }
    next
}

fn build_zero_run_table(slice_0: &[u64; 256], run_length: usize) -> Box<[u64; 2048]> {
    let mut table = Box::new([0u64; 2048]);
    let mut slice = *slice_0;
    for length in 1..=run_length {
        if length > 1 {
            slice = extend_slice(&slice, slice_0);
        }
        if run_length - length < 8 {
            let offset = (run_length - length) * 256;
            table[offset..offset + 256].copy_from_slice(&slice);
        }
    }
    table
}

#[inline]
fn apply_zero_table(table: &[u64; 2048], fp: u64) -> u64 {
    table[(fp & 0xff) as usize]
        ^ table[0x0100 | (((fp >> 8) & 0xff) as usize)]
        ^ table[0x0200 | (((fp >> 16) & 0xff) as usize)]
        ^ table[0x0300 | (((fp >> 24) & 0xff) as usize)]
        ^ table[0x0400 | (((fp >> 32) & 0xff) as usize)]
        ^ table[0x0500 | (((fp >> 40) & 0xff) as usize)]
        ^ table[0x0600 | (((fp >> 48) & 0xff) as usize)]
        ^ table[0x0700 | ((fp >> 56) as usize)]
}

fn square_zero_table(source: &[u64; 2048]) -> Box<[u64; 2048]> {
    let mut next = Box::new([0u64; 2048]);
    for pos in 0..8 {
        let base = pos << 8;
        let mut bit = 1usize;
        while bit < 256 {
            let value = source[base | bit];
            next[base | bit] = apply_zero_table(source, value);
            bit <<= 1;
        }
        for byte in 3usize..256 {
            let low_bit = byte.isolate_lowest_one();
            let rest = byte ^ low_bit;
            if rest != 0 {
                next[base | byte] = next[base | rest] ^ next[base | low_bit];
            }
        }
    }
    next
}
