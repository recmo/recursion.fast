// GumbiiDigital, Fast-BEEP #939, ee6f9fb432ffb9dd78f7409878a7a644753ef1e5.
// Extracted from prover-src/crates/r3core/src/open6.rs, balanced::crt.
pub mod crt {
    use super::F64 as F;
    const ONE: F = F(1);
    const ZERO: F = F(0);

    /// Expand the normalized subspace basis into ordinary monomials.
    pub fn monomial(a: &mut [F]) {
        assert!(a.len().is_power_of_two());
        let log = a.len().ilog2() as usize;
        let roots = verifier::subspace_roots(log);
        let mut w = vec![ONE];
        for (j, r) in roots[..log].iter().enumerate() {
            let h = 1 << j;
            let inv = F(r.inv().0);
            let mut next = vec![ZERO; w.len() + 1];
            for (i, &c) in w.iter().enumerate() {
                next[i] += c * F(r.0);
                next[i + 1] += c * c;
            }
            for block in a.chunks_exact_mut(2 * h) {
                // Ascending order preserves unread coefficients in the high half.
                for i in 0..h {
                    let c = block[h + i] * inv;
                    block[h + i] = c;
                    for (d, &v) in w[..j].iter().enumerate() {
                        block[i + (1 << d)] += c * v;
                    }
                }
            }
            w = next;
        }
    }

    fn cantor(n: usize) -> Vec<F> {
        let mut b = [ZERO; 64];
        b[63] = F(1 << 61);
        for j in (1..64).rev() {
            b[j - 1] = b[j] * b[j] + b[j];
        }
        assert_eq!(b[0], ONE);
        let mut t = vec![ZERO; n];
        for i in 1..n {
            t[i] = t[i & (i - 1)] + b[i.trailing_zeros() as usize];
        }
        t
    }

    const EVAL: usize = 0;
    const INTERP: usize = 1;
    const EVAL_T: usize = 2;
    const INTERP_T: usize = 3;
    fn fft<const OP: usize>(a: &mut [F], t: &[F]) {
        let down = OP == EVAL || OP == INTERP_T;
        let mut h = if down { a.len() / 2 } else { 1 };
        while h > 0 && h < a.len() {
            for (i, block) in a.chunks_exact_mut(2 * h).enumerate() {
                let c = t[2 * i];
                let (lo, hi) = block.split_at_mut(h);
                for (x, y) in lo.iter_mut().zip(hi) {
                    match OP {
                        EVAL => {
                            *x += *y * c;
                            *y += *x;
                        }
                        INTERP => {
                            *y += *x;
                            *x += *y * c;
                        }
                        EVAL_T => {
                            *x += *y;
                            *y += *x * c;
                        }
                        INTERP_T => {
                            *y += *x * c;
                            *x += *y;
                        }
                        _ => unreachable!(),
                    }
                }
            }
            h = if down { h / 2 } else { 2 * h };
        }
    }

    fn lower(h: usize, mut f: impl FnMut(usize)) {
        let m = h.ilog2();
        let mut j = m;
        while j > 0 {
            j = (j - 1) & m;
            f(1 << j);
        }
    }
    fn convert<const TRANSPOSE: bool>(a: &mut [F]) {
        let h = a.len() / 2;
        if h == 0 {
            return;
        }
        for i in (0..h).rev() {
            lower(h, |d| {
                if TRANSPOSE {
                    a[h + i] += a[i + d]
                } else {
                    a[i + d] += a[h + i]
                }
            });
        }
        convert::<TRANSPOSE>(&mut a[..h]);
        convert::<TRANSPOSE>(&mut a[h..]);
    }
    fn expand(a: &mut [F]) {
        let h = a.len() / 2;
        if h == 0 {
            return;
        }
        expand(&mut a[..h]);
        expand(&mut a[h..]);
        for i in 0..h {
            lower(h, |d| a[i + d] += a[h + i]);
        }
    }
    fn spectrum(a: &mut [F], t: &[F]) {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
        if !cfg!(test) || std::env::var_os("BALANCED_SCALAR").is_none() {
            unsafe {
                packed512::convert_horizontal_false(a);
                packed512::fft_horizontal::<true>(a, t);
            }
            return;
        }
        convert::<false>(a);
        fft::<EVAL>(a, t);
    }
    fn invert(a: &mut [F], t: &[F]) {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
        if !cfg!(test) || std::env::var_os("BALANCED_SCALAR").is_none() {
            unsafe {
                packed512::fft_horizontal::<false>(a, t);
                packed512::expand_horizontal(a);
            }
            return;
        }
        fft::<INTERP>(a, t);
        expand(a);
    }
    std::thread_local! {
        static RECIP_BUF: std::cell::RefCell<(Vec<F>, Vec<F>)> = const { std::cell::RefCell::new((Vec::new(), Vec::new())) };
    }
    fn reciprocal(p: &[F], t: &[F]) -> Vec<F> {
        let total = p.len();
        let mut out = vec![ZERO; total];
        if total == 0 {
            return out;
        }
        out[0] = ONE;
        RECIP_BUF.with(|cell| {
            let mut bufs = cell.borrow_mut();
            let (a_buf, b_buf) = &mut *bufs;
            if a_buf.len() < 2 * total {
                a_buf.resize(2 * total, ZERO);
                b_buf.resize(2 * total, ZERO);
            }
            #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
            let use512 = !cfg!(test) || std::env::var_os("BALANCED_SCALAR").is_none();
            let mut m = 2;
            while m <= total {
                let half = m / 2;
                let a = &mut a_buf[..2 * m];
                let b = &mut b_buf[..2 * m];
                a.fill(ZERO);
                b[..m].copy_from_slice(&p[..m]);
                b[m..].fill(ZERO);
                for i in 0..half {
                    let v = out[i];
                    a[2 * i] = v * v;
                }
                spectrum(a, t);
                spectrum(b, t);
                #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
                if use512 {
                    unsafe {
                        packed512::mul_slices_inplace(a, b);
                    }
                } else {
                    for (x, y) in a.iter_mut().zip(b.iter()) {
                        *x = *x * *y;
                    }
                }
                #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq")))]
                for (x, y) in a.iter_mut().zip(b.iter()) {
                    *x = *x * *y;
                }
                invert(a, t);
                out[..m].copy_from_slice(&a[..m]);
                m *= 2;
            }
        });
        out
    }

#[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
mod packed512 {
    use super::{F, lower};
    use std::arch::x86_64::*;
    type V = __m512i;

    #[inline(always)]
    unsafe fn table512() -> V {
        unsafe {
            let t128 = _mm_setr_epi8(
                0, 27, 45, 54, 90, 65, 119, 108, -81, -76, -126, -103, -11, -18, -40, -61,
            );
            _mm512_broadcast_i32x4(t128)
        }
    }

    #[inline(always)]
    unsafe fn mul_vec(x: V, y: V, _r27: V, ov_table: V) -> V {
        unsafe {
            let a = _mm512_clmulepi64_epi128::<0x00>(x, y);
            let b = _mm512_clmulepi64_epi128::<0x11>(x, y);
            let lo = _mm512_unpacklo_epi64(a, b);
            let hi = _mm512_unpackhi_epi64(a, b);
            let s1 = _mm512_slli_epi64::<1>(hi);
            let s3 = _mm512_slli_epi64::<3>(hi);
            let s4 = _mm512_slli_epi64::<4>(hi);
            let ov = _mm512_shuffle_epi8(ov_table, _mm512_srli_epi64::<60>(hi));
            let t0 = _mm512_ternarylogic_epi64::<0x96>(lo, hi, s1);
            let t1 = _mm512_ternarylogic_epi64::<0x96>(s3, s4, ov);
            _mm512_xor_si512(t0, t1)
        }
    }

    #[inline(always)]
    unsafe fn mul_c(x: V, c: F, r27: V, table: V) -> V {
        unsafe { mul_vec(x, _mm512_set1_epi64(c.0 as i64), r27, table) }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    unsafe fn fft512<const OP: usize>(a: &mut [V], t: &[F]) {
        unsafe {
            let n = a.len();
            if n <= 1 {
                return;
            }
            let r27 = _mm512_set1_epi64(27);
            let tab = table512();
            let log = n.trailing_zeros() as usize;

            if OP == 0 {
                let mut rem = log;
                if log > 10 {
                    if ((rem - 10) & 1) == 1 {
                        let h = 1 << (rem - 1);
                        let (lo, hi) = a.split_at_mut(h);
                        for j in 0..h {
                            hi[j] = _mm512_xor_si512(hi[j], lo[j]);
                        }
                        rem -= 1;
                    }
                    while rem > 10 {
                        let h = 1 << (rem - 2);
                        {
                            let c_r = _mm512_set1_epi64(t[2].0 as i64);
                            let p = a.as_mut_ptr();
                            for j in 0..h {
                                let x0 = *p.add(j);
                                let mut x1 = *p.add(h + j);
                                let mut x2 = *p.add(2 * h + j);
                                let mut x3 = *p.add(3 * h + j);
                                x2 = _mm512_xor_si512(x2, x0);
                                x3 = _mm512_xor_si512(x3, x1);
                                x1 = _mm512_xor_si512(x1, x0);
                                x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                                x3 = _mm512_xor_si512(x3, x2);
                                *p.add(j) = x0;
                                *p.add(h + j) = x1;
                                *p.add(2 * h + j) = x2;
                                *p.add(3 * h + j) = x3;
                            }
                        }
                        for (g, chunk) in a.chunks_exact_mut(4 * h).enumerate().skip(1) {
                            let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                            let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                            let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                            let p = chunk.as_mut_ptr();
                            for j in 0..h {
                                let mut x0 = *p.add(j);
                                let mut x1 = *p.add(h + j);
                                let mut x2 = *p.add(2 * h + j);
                                let mut x3 = *p.add(3 * h + j);
                                x0 = _mm512_xor_si512(x0, mul_vec(x2, c0, r27, tab));
                                x2 = _mm512_xor_si512(x2, x0);
                                x1 = _mm512_xor_si512(x1, mul_vec(x3, c0, r27, tab));
                                x3 = _mm512_xor_si512(x3, x1);
                                x0 = _mm512_xor_si512(x0, mul_vec(x1, c_l, r27, tab));
                                x1 = _mm512_xor_si512(x1, x0);
                                x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                                x3 = _mm512_xor_si512(x3, x2);
                                *p.add(j) = x0;
                                *p.add(h + j) = x1;
                                *p.add(2 * h + j) = x2;
                                *p.add(3 * h + j) = x3;
                            }
                        }
                        rem -= 2;
                    }
                    fft512::<0>(&mut a[..1024], t);
                    for (tile_idx, tile) in a.chunks_exact_mut(1024).enumerate().skip(1) {
                        for step in (0..5).rev() {
                            let h = 1 << (2 * step);
                            let g_base = tile_idx << (8 - 2 * step);
                            for (lg, chunk) in tile.chunks_exact_mut(4 * h).enumerate() {
                                let g = g_base + lg;
                                let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                                let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                                let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                                let p = chunk.as_mut_ptr();
                                for j in 0..h {
                                    let mut x0 = *p.add(j);
                                    let mut x1 = *p.add(h + j);
                                    let mut x2 = *p.add(2 * h + j);
                                    let mut x3 = *p.add(3 * h + j);
                                    x0 = _mm512_xor_si512(x0, mul_vec(x2, c0, r27, tab));
                                    x2 = _mm512_xor_si512(x2, x0);
                                    x1 = _mm512_xor_si512(x1, mul_vec(x3, c0, r27, tab));
                                    x3 = _mm512_xor_si512(x3, x1);
                                    x0 = _mm512_xor_si512(x0, mul_vec(x1, c_l, r27, tab));
                                    x1 = _mm512_xor_si512(x1, x0);
                                    x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                                    x3 = _mm512_xor_si512(x3, x2);
                                    *p.add(j) = x0;
                                    *p.add(h + j) = x1;
                                    *p.add(2 * h + j) = x2;
                                    *p.add(3 * h + j) = x3;
                                }
                            }
                        }
                    }
                    return;
                }
                if rem > 2 && (rem & 1) == 1 {
                    let h = 1 << (rem - 1);
                    let (lo, hi) = a.split_at_mut(h);
                    for j in 0..h {
                        hi[j] = _mm512_xor_si512(hi[j], lo[j]);
                    }
                    rem -= 1;
                }
                while rem >= 4 {
                    let h = 1 << (rem - 2);
                    {
                        let c_r = _mm512_set1_epi64(t[2].0 as i64);
                        let p = a.as_mut_ptr();
                        for j in 0..h {
                            let x0 = *p.add(j);
                            let mut x1 = *p.add(h + j);
                            let mut x2 = *p.add(2 * h + j);
                            let mut x3 = *p.add(3 * h + j);
                            x2 = _mm512_xor_si512(x2, x0);
                            x3 = _mm512_xor_si512(x3, x1);
                            x1 = _mm512_xor_si512(x1, x0);
                            x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                            x3 = _mm512_xor_si512(x3, x2);
                            *p.add(j) = x0;
                            *p.add(h + j) = x1;
                            *p.add(2 * h + j) = x2;
                            *p.add(3 * h + j) = x3;
                        }
                    }
                    for (g, chunk) in a.chunks_exact_mut(4 * h).enumerate().skip(1) {
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let p = chunk.as_mut_ptr();
                        for j in 0..h {
                            let mut x0 = *p.add(j);
                            let mut x1 = *p.add(h + j);
                            let mut x2 = *p.add(2 * h + j);
                            let mut x3 = *p.add(3 * h + j);
                            x0 = _mm512_xor_si512(x0, mul_vec(x2, c0, r27, tab));
                            x2 = _mm512_xor_si512(x2, x0);
                            x1 = _mm512_xor_si512(x1, mul_vec(x3, c0, r27, tab));
                            x3 = _mm512_xor_si512(x3, x1);
                            x0 = _mm512_xor_si512(x0, mul_vec(x1, c_l, r27, tab));
                            x1 = _mm512_xor_si512(x1, x0);
                            x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                            x3 = _mm512_xor_si512(x3, x2);
                            *p.add(j) = x0;
                            *p.add(h + j) = x1;
                            *p.add(2 * h + j) = x2;
                            *p.add(3 * h + j) = x3;
                        }
                    }
                    rem -= 2;
                }
                if rem == 2 {
                    {
                        let c_r = _mm512_set1_epi64(t[2].0 as i64);
                        let (x0, mut x1, mut x2, mut x3) = (a[0], a[1], a[2], a[3]);
                        x2 = _mm512_xor_si512(x2, x0);
                        x3 = _mm512_xor_si512(x3, x1);
                        x1 = _mm512_xor_si512(x1, x0);
                        x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                        x3 = _mm512_xor_si512(x3, x2);
                        a[0] = x0; a[1] = x1; a[2] = x2; a[3] = x3;
                    }
                    for (g, chunk) in a.chunks_exact_mut(4).enumerate().skip(1) {
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let (mut x0, mut x1, mut x2, mut x3) = (chunk[0], chunk[1], chunk[2], chunk[3]);
                        x0 = _mm512_xor_si512(x0, mul_vec(x2, c0, r27, tab));
                        x2 = _mm512_xor_si512(x2, x0);
                        x1 = _mm512_xor_si512(x1, mul_vec(x3, c0, r27, tab));
                        x3 = _mm512_xor_si512(x3, x1);
                        x0 = _mm512_xor_si512(x0, mul_vec(x1, c_l, r27, tab));
                        x1 = _mm512_xor_si512(x1, x0);
                        x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                        x3 = _mm512_xor_si512(x3, x2);
                        chunk[0] = x0; chunk[1] = x1; chunk[2] = x2; chunk[3] = x3;
                    }
                } else if rem == 1 {
                    a[1] = _mm512_xor_si512(a[1], a[0]);
                }
            } else if OP == 3 {
                let mut rem = log;
                if log > 10 {
                    if ((rem - 10) & 1) == 1 {
                        let h = 1 << (rem - 1);
                        let (lo, hi) = a.split_at_mut(h);
                        for j in 0..h {
                            lo[j] = _mm512_xor_si512(lo[j], hi[j]);
                        }
                        rem -= 1;
                    }
                    while rem > 10 {
                        let h = 1 << (rem - 2);
                        {
                            let c_r = _mm512_set1_epi64(t[2].0 as i64);
                            let p = a.as_mut_ptr();
                            for j in 0..h {
                                let mut x0 = *p.add(j);
                                let mut x1 = *p.add(h + j);
                                let mut x2 = *p.add(2 * h + j);
                                let mut x3 = *p.add(3 * h + j);
                                x0 = _mm512_xor_si512(x0, x2);
                                x1 = _mm512_xor_si512(x1, x3);
                                x0 = _mm512_xor_si512(x0, x1);
                                x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                                x2 = _mm512_xor_si512(x2, x3);
                                *p.add(j) = x0;
                                *p.add(h + j) = x1;
                                *p.add(2 * h + j) = x2;
                                *p.add(3 * h + j) = x3;
                            }
                        }
                        for (g, chunk) in a.chunks_exact_mut(4 * h).enumerate().skip(1) {
                            let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                            let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                            let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                            let p = chunk.as_mut_ptr();
                            for j in 0..h {
                                let mut x0 = *p.add(j);
                                let mut x1 = *p.add(h + j);
                                let mut x2 = *p.add(2 * h + j);
                                let mut x3 = *p.add(3 * h + j);
                                x2 = _mm512_xor_si512(x2, mul_vec(x0, c0, r27, tab));
                                x0 = _mm512_xor_si512(x0, x2);
                                x3 = _mm512_xor_si512(x3, mul_vec(x1, c0, r27, tab));
                                x1 = _mm512_xor_si512(x1, x3);
                                x1 = _mm512_xor_si512(x1, mul_vec(x0, c_l, r27, tab));
                                x0 = _mm512_xor_si512(x0, x1);
                                x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                                x2 = _mm512_xor_si512(x2, x3);
                                *p.add(j) = x0;
                                *p.add(h + j) = x1;
                                *p.add(2 * h + j) = x2;
                                *p.add(3 * h + j) = x3;
                            }
                        }
                        rem -= 2;
                    }
                    fft512::<3>(&mut a[..1024], t);
                    for (tile_idx, tile) in a.chunks_exact_mut(1024).enumerate().skip(1) {
                        for step in (0..5).rev() {
                            let h = 1 << (2 * step);
                            let g_base = tile_idx << (8 - 2 * step);
                            for (lg, chunk) in tile.chunks_exact_mut(4 * h).enumerate() {
                                let g = g_base + lg;
                                let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                                let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                                let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                                let p = chunk.as_mut_ptr();
                                for j in 0..h {
                                    let mut x0 = *p.add(j);
                                    let mut x1 = *p.add(h + j);
                                    let mut x2 = *p.add(2 * h + j);
                                    let mut x3 = *p.add(3 * h + j);
                                    x2 = _mm512_xor_si512(x2, mul_vec(x0, c0, r27, tab));
                                    x0 = _mm512_xor_si512(x0, x2);
                                    x3 = _mm512_xor_si512(x3, mul_vec(x1, c0, r27, tab));
                                    x1 = _mm512_xor_si512(x1, x3);
                                    x1 = _mm512_xor_si512(x1, mul_vec(x0, c_l, r27, tab));
                                    x0 = _mm512_xor_si512(x0, x1);
                                    x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                                    x2 = _mm512_xor_si512(x2, x3);
                                    *p.add(j) = x0;
                                    *p.add(h + j) = x1;
                                    *p.add(2 * h + j) = x2;
                                    *p.add(3 * h + j) = x3;
                                }
                            }
                        }
                    }
                    return;
                }
                if rem > 2 && (rem & 1) == 1 {
                    let h = 1 << (rem - 1);
                    let (lo, hi) = a.split_at_mut(h);
                    for j in 0..h {
                        lo[j] = _mm512_xor_si512(lo[j], hi[j]);
                    }
                    rem -= 1;
                }
                while rem >= 4 {
                    let h = 1 << (rem - 2);
                    {
                        let c_r = _mm512_set1_epi64(t[2].0 as i64);
                        let p = a.as_mut_ptr();
                        for j in 0..h {
                            let mut x0 = *p.add(j);
                            let mut x1 = *p.add(h + j);
                            let mut x2 = *p.add(2 * h + j);
                            let mut x3 = *p.add(3 * h + j);
                            x0 = _mm512_xor_si512(x0, x2);
                            x1 = _mm512_xor_si512(x1, x3);
                            x0 = _mm512_xor_si512(x0, x1);
                            x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                            x2 = _mm512_xor_si512(x2, x3);
                            *p.add(j) = x0;
                            *p.add(h + j) = x1;
                            *p.add(2 * h + j) = x2;
                            *p.add(3 * h + j) = x3;
                        }
                    }
                    for (g, chunk) in a.chunks_exact_mut(4 * h).enumerate().skip(1) {
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let p = chunk.as_mut_ptr();
                        for j in 0..h {
                            let mut x0 = *p.add(j);
                            let mut x1 = *p.add(h + j);
                            let mut x2 = *p.add(2 * h + j);
                            let mut x3 = *p.add(3 * h + j);
                            x2 = _mm512_xor_si512(x2, mul_vec(x0, c0, r27, tab));
                            x0 = _mm512_xor_si512(x0, x2);
                            x3 = _mm512_xor_si512(x3, mul_vec(x1, c0, r27, tab));
                            x1 = _mm512_xor_si512(x1, x3);
                            x1 = _mm512_xor_si512(x1, mul_vec(x0, c_l, r27, tab));
                            x0 = _mm512_xor_si512(x0, x1);
                            x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                            x2 = _mm512_xor_si512(x2, x3);
                            *p.add(j) = x0;
                            *p.add(h + j) = x1;
                            *p.add(2 * h + j) = x2;
                            *p.add(3 * h + j) = x3;
                        }
                    }
                    rem -= 2;
                }
                if rem == 2 {
                    {
                        let c_r = _mm512_set1_epi64(t[2].0 as i64);
                        let mut x0 = a[0];
                        let mut x1 = a[1];
                        let mut x2 = a[2];
                        let mut x3 = a[3];
                        x0 = _mm512_xor_si512(x0, x2);
                        x1 = _mm512_xor_si512(x1, x3);
                        x0 = _mm512_xor_si512(x0, x1);
                        x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                        x2 = _mm512_xor_si512(x2, x3);
                        a[0] = x0; a[1] = x1; a[2] = x2; a[3] = x3;
                    }
                    for (g, chunk) in a.chunks_exact_mut(4).enumerate().skip(1) {
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let mut x0 = chunk[0];
                        let mut x1 = chunk[1];
                        let mut x2 = chunk[2];
                        let mut x3 = chunk[3];
                        x2 = _mm512_xor_si512(x2, mul_vec(x0, c0, r27, tab));
                        x0 = _mm512_xor_si512(x0, x2);
                        x3 = _mm512_xor_si512(x3, mul_vec(x1, c0, r27, tab));
                        x1 = _mm512_xor_si512(x1, x3);
                        x1 = _mm512_xor_si512(x1, mul_vec(x0, c_l, r27, tab));
                        x0 = _mm512_xor_si512(x0, x1);
                        x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                        x2 = _mm512_xor_si512(x2, x3);
                        chunk[0] = x0; chunk[1] = x1; chunk[2] = x2; chunk[3] = x3;
                    }
                } else if rem == 1 {
                    a[0] = _mm512_xor_si512(a[0], a[1]);
                }
            } else {
                let mut done = 0;
                if log > 10 {
                    fft512::<OP>(&mut a[..1024], t);
                    for (tile_idx, tile) in a.chunks_exact_mut(1024).enumerate().skip(1) {
                        for step in 0..5 {
                            let h = 1 << (2 * step);
                            let g_base = tile_idx << (8 - 2 * step);
                            for (lg, chunk) in tile.chunks_exact_mut(4 * h).enumerate() {
                                let g = g_base + lg;
                                let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                                let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                                let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                                let p = chunk.as_mut_ptr();
                                for j in 0..h {
                                    let mut x0 = *p.add(j);
                                    let mut x1 = *p.add(h + j);
                                    let mut x2 = *p.add(2 * h + j);
                                    let mut x3 = *p.add(3 * h + j);
                                    if OP == 1 {
                                        x1 = _mm512_xor_si512(x1, x0);
                                        x0 = _mm512_xor_si512(x0, mul_vec(x1, c_l, r27, tab));
                                        x3 = _mm512_xor_si512(x3, x2);
                                        x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                                        x2 = _mm512_xor_si512(x2, x0);
                                        x0 = _mm512_xor_si512(x0, mul_vec(x2, c0, r27, tab));
                                        x3 = _mm512_xor_si512(x3, x1);
                                        x1 = _mm512_xor_si512(x1, mul_vec(x3, c0, r27, tab));
                                    } else {
                                        x0 = _mm512_xor_si512(x0, x1);
                                        x1 = _mm512_xor_si512(x1, mul_vec(x0, c_l, r27, tab));
                                        x2 = _mm512_xor_si512(x2, x3);
                                        x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                                        x0 = _mm512_xor_si512(x0, x2);
                                        x2 = _mm512_xor_si512(x2, mul_vec(x0, c0, r27, tab));
                                        x1 = _mm512_xor_si512(x1, x3);
                                        x3 = _mm512_xor_si512(x3, mul_vec(x1, c0, r27, tab));
                                    }
                                    *p.add(j) = x0;
                                    *p.add(h + j) = x1;
                                    *p.add(2 * h + j) = x2;
                                    *p.add(3 * h + j) = x3;
                                }
                            }
                        }
                    }
                    done = 10;
                } else if log >= 2 {
                    {
                        let c_r = _mm512_set1_epi64(t[2].0 as i64);
                        let mut x0 = a[0];
                        let mut x1 = a[1];
                        let mut x2 = a[2];
                        let mut x3 = a[3];
                        if OP == 1 {
                            x1 = _mm512_xor_si512(x1, x0);
                            x3 = _mm512_xor_si512(x3, x2);
                            x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                            x2 = _mm512_xor_si512(x2, x0);
                            x3 = _mm512_xor_si512(x3, x1);
                        } else {
                            x0 = _mm512_xor_si512(x0, x1);
                            x2 = _mm512_xor_si512(x2, x3);
                            x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                            x0 = _mm512_xor_si512(x0, x2);
                            x1 = _mm512_xor_si512(x1, x3);
                        }
                        a[0] = x0; a[1] = x1; a[2] = x2; a[3] = x3;
                    }
                    for (g, chunk) in a.chunks_exact_mut(4).enumerate().skip(1) {
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        let mut x0 = chunk[0];
                        let mut x1 = chunk[1];
                        let mut x2 = chunk[2];
                        let mut x3 = chunk[3];
                        if OP == 1 {
                            x1 = _mm512_xor_si512(x1, x0);
                            x0 = _mm512_xor_si512(x0, mul_vec(x1, c_l, r27, tab));
                            x3 = _mm512_xor_si512(x3, x2);
                            x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                            x2 = _mm512_xor_si512(x2, x0);
                            x0 = _mm512_xor_si512(x0, mul_vec(x2, c0, r27, tab));
                            x3 = _mm512_xor_si512(x3, x1);
                            x1 = _mm512_xor_si512(x1, mul_vec(x3, c0, r27, tab));
                        } else {
                            x0 = _mm512_xor_si512(x0, x1);
                            x1 = _mm512_xor_si512(x1, mul_vec(x0, c_l, r27, tab));
                            x2 = _mm512_xor_si512(x2, x3);
                            x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                            x0 = _mm512_xor_si512(x0, x2);
                            x2 = _mm512_xor_si512(x2, mul_vec(x0, c0, r27, tab));
                            x1 = _mm512_xor_si512(x1, x3);
                            x3 = _mm512_xor_si512(x3, mul_vec(x1, c0, r27, tab));
                        }
                        chunk[0] = x0; chunk[1] = x1; chunk[2] = x2; chunk[3] = x3;
                    }
                    done = 2;
                }
                while done + 2 <= log {
                    let h = 1 << done;
                    {
                        let c_r = _mm512_set1_epi64(t[2].0 as i64);
                        let p = a.as_mut_ptr();
                        for j in 0..h {
                            let mut x0 = *p.add(j);
                            let mut x1 = *p.add(h + j);
                            let mut x2 = *p.add(2 * h + j);
                            let mut x3 = *p.add(3 * h + j);
                            if OP == 1 {
                                x1 = _mm512_xor_si512(x1, x0);
                                x3 = _mm512_xor_si512(x3, x2);
                                x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                                x2 = _mm512_xor_si512(x2, x0);
                                x3 = _mm512_xor_si512(x3, x1);
                            } else {
                                x0 = _mm512_xor_si512(x0, x1);
                                x2 = _mm512_xor_si512(x2, x3);
                                x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                                x0 = _mm512_xor_si512(x0, x2);
                                x1 = _mm512_xor_si512(x1, x3);
                            }
                            *p.add(j) = x0;
                            *p.add(h + j) = x1;
                            *p.add(2 * h + j) = x2;
                            *p.add(3 * h + j) = x3;
                        }
                    }
                    for (g, chunk) in a.chunks_exact_mut(4 * h).enumerate().skip(1) {
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        let p = chunk.as_mut_ptr();
                        for j in 0..h {
                            let mut x0 = *p.add(j);
                            let mut x1 = *p.add(h + j);
                            let mut x2 = *p.add(2 * h + j);
                            let mut x3 = *p.add(3 * h + j);
                            if OP == 1 {
                                x1 = _mm512_xor_si512(x1, x0);
                                x0 = _mm512_xor_si512(x0, mul_vec(x1, c_l, r27, tab));
                                x3 = _mm512_xor_si512(x3, x2);
                                x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                                x2 = _mm512_xor_si512(x2, x0);
                                x0 = _mm512_xor_si512(x0, mul_vec(x2, c0, r27, tab));
                                x3 = _mm512_xor_si512(x3, x1);
                                x1 = _mm512_xor_si512(x1, mul_vec(x3, c0, r27, tab));
                            } else {
                                x0 = _mm512_xor_si512(x0, x1);
                                x1 = _mm512_xor_si512(x1, mul_vec(x0, c_l, r27, tab));
                                x2 = _mm512_xor_si512(x2, x3);
                                x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                                x0 = _mm512_xor_si512(x0, x2);
                                x2 = _mm512_xor_si512(x2, mul_vec(x0, c0, r27, tab));
                                x1 = _mm512_xor_si512(x1, x3);
                                x3 = _mm512_xor_si512(x3, mul_vec(x1, c0, r27, tab));
                            }
                            *p.add(j) = x0;
                            *p.add(h + j) = x1;
                            *p.add(2 * h + j) = x2;
                            *p.add(3 * h + j) = x3;
                        }
                    }
                    done += 2;
                }
                if done < log {
                    let h = 1 << done;
                    let (lo, hi) = a.split_at_mut(h);
                    if OP == 1 {
                        for j in 0..h {
                            hi[j] = _mm512_xor_si512(hi[j], lo[j]);
                        }
                    } else {
                        for j in 0..h {
                            lo[j] = _mm512_xor_si512(lo[j], hi[j]);
                        }
                    }
                }
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub unsafe fn fft_horizontal<const DOWN: bool>(a: &mut [F], t: &[F]) {
        unsafe {
            let n = a.len();
            if n <= 1 {
                return;
            }
            let r27 = _mm512_set1_epi64(27);
            let tab = table512();
            let mut h = if DOWN { n / 2 } else { 1 };
            while h > 0 && h < n {
                if h >= 8 {
                    {
                        let p = a.as_mut_ptr() as *mut i64;
                        let mut j = 0;
                        while j < h {
                            let x = _mm512_loadu_si512(p.add(j) as *const _);
                            let y = _mm512_loadu_si512(p.add(h + j) as *const _);
                            _mm512_storeu_si512(p.add(h + j) as *mut _, _mm512_xor_si512(x, y));
                            j += 8;
                        }
                    }
                    for (i, block) in a.chunks_exact_mut(2 * h).enumerate().skip(1) {
                        let vc = _mm512_set1_epi64(t[2 * i].0 as i64);
                        let p = block.as_mut_ptr() as *mut i64;
                        let mut j = 0;
                        while j < h {
                            let mut x = _mm512_loadu_si512(p.add(j) as *const _);
                            let mut y = _mm512_loadu_si512(p.add(h + j) as *const _);
                            if DOWN {
                                x = _mm512_xor_si512(x, mul_vec(y, vc, r27, tab));
                                y = _mm512_xor_si512(y, x);
                            } else {
                                y = _mm512_xor_si512(y, x);
                                x = _mm512_xor_si512(x, mul_vec(y, vc, r27, tab));
                            }
                            _mm512_storeu_si512(p.add(j) as *mut _, x);
                            _mm512_storeu_si512(p.add(h + j) as *mut _, y);
                            j += 8;
                        }
                    }
                } else {
                    {
                        let (lo, hi) = a[..2 * h].split_at_mut(h);
                        for (x, y) in lo.iter_mut().zip(hi) {
                            *y += *x;
                        }
                    }
                    for (i, block) in a.chunks_exact_mut(2 * h).enumerate().skip(1) {
                        let c = t[2 * i];
                        let (lo, hi) = block.split_at_mut(h);
                        for (x, y) in lo.iter_mut().zip(hi) {
                            if DOWN {
                                *x += *y * c;
                                *y += *x;
                            } else {
                                *y += *x;
                                *x += *y * c;
                            }
                        }
                    }
                }
                h = if DOWN { h / 2 } else { h * 2 };
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub unsafe fn mul_slices(dst: &mut [F], u: &[F], v: &[F]) {
        unsafe {
            let n = dst.len();
            let r27 = _mm512_set1_epi64(27);
            let tab = table512();
            let mut j = 0;
            while j + 8 <= n {
                let xu = _mm512_loadu_si512(u.as_ptr().add(j) as *const _);
                let xv = _mm512_loadu_si512(v.as_ptr().add(j) as *const _);
                _mm512_storeu_si512(dst.as_mut_ptr().add(j) as *mut _, mul_vec(xu, xv, r27, tab));
                j += 8;
            }
            while j < n {
                dst[j] = u[j] * v[j];
                j += 1;
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub unsafe fn mul_slices_inplace(a: &mut [F], b: &[F]) {
        unsafe {
            let n = a.len();
            let r27 = _mm512_set1_epi64(27);
            let tab = table512();
            let mut j = 0;
            while j + 8 <= n {
                let xa = _mm512_loadu_si512(a.as_ptr().add(j) as *const _);
                let xb = _mm512_loadu_si512(b.as_ptr().add(j) as *const _);
                _mm512_storeu_si512(a.as_mut_ptr().add(j) as *mut _, mul_vec(xa, xb, r27, tab));
                j += 8;
            }
            while j < n {
                a[j] = a[j] * b[j];
                j += 1;
            }
        }
    }

    #[inline(always)]
    unsafe fn fft512_tile1(tile: &mut [V], t: &[F], tile_offset: usize, r27: V, tab: V) {
        unsafe {
            let n = tile.len();
            let log = n.trailing_zeros() as usize;
            let mut done = 0;
            if log >= 2 {
                let g_base = tile_offset >> 2;
                for (g_loc, chunk) in tile.chunks_exact_mut(4).enumerate() {
                    let g = g_base + g_loc;
                    let x0 = chunk[0];
                    let mut x1 = chunk[1];
                    let mut x2 = chunk[2];
                    let mut x3 = chunk[3];
                    if g == 0 {
                        let c_r = _mm512_set1_epi64(t[2].0 as i64);
                        x1 = _mm512_xor_si512(x1, x0);
                        x3 = _mm512_xor_si512(x3, x2);
                        x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                        x2 = _mm512_xor_si512(x2, x0);
                        x3 = _mm512_xor_si512(x3, x1);
                        chunk[0] = x0;
                    } else {
                        let mut x0 = x0;
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        x1 = _mm512_xor_si512(x1, x0);
                        x0 = _mm512_xor_si512(x0, mul_vec(x1, c_l, r27, tab));
                        x3 = _mm512_xor_si512(x3, x2);
                        x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                        x2 = _mm512_xor_si512(x2, x0);
                        x0 = _mm512_xor_si512(x0, mul_vec(x2, c0, r27, tab));
                        x3 = _mm512_xor_si512(x3, x1);
                        x1 = _mm512_xor_si512(x1, mul_vec(x3, c0, r27, tab));
                        chunk[0] = x0;
                    }
                    chunk[1] = x1;
                    chunk[2] = x2;
                    chunk[3] = x3;
                }
                done = 2;
            }
            while done + 2 <= log {
                let h = 1 << done;
                let g_base = tile_offset / (4 * h);
                for (g_loc, chunk) in tile.chunks_exact_mut(4 * h).enumerate() {
                    let g = g_base + g_loc;
                    let p = chunk.as_mut_ptr();
                    if g == 0 {
                        let c_r = _mm512_set1_epi64(t[2].0 as i64);
                        for j in 0..h {
                            let x0 = *p.add(j);
                            let mut x1 = *p.add(h + j);
                            let mut x2 = *p.add(2 * h + j);
                            let mut x3 = *p.add(3 * h + j);
                            x1 = _mm512_xor_si512(x1, x0);
                            x3 = _mm512_xor_si512(x3, x2);
                            x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                            x2 = _mm512_xor_si512(x2, x0);
                            x3 = _mm512_xor_si512(x3, x1);
                            *p.add(j) = x0;
                            *p.add(h + j) = x1;
                            *p.add(2 * h + j) = x2;
                            *p.add(3 * h + j) = x3;
                        }
                    } else {
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        for j in 0..h {
                            let mut x0 = *p.add(j);
                            let mut x1 = *p.add(h + j);
                            let mut x2 = *p.add(2 * h + j);
                            let mut x3 = *p.add(3 * h + j);
                            x1 = _mm512_xor_si512(x1, x0);
                            x0 = _mm512_xor_si512(x0, mul_vec(x1, c_l, r27, tab));
                            x3 = _mm512_xor_si512(x3, x2);
                            x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                            x2 = _mm512_xor_si512(x2, x0);
                            x0 = _mm512_xor_si512(x0, mul_vec(x2, c0, r27, tab));
                            x3 = _mm512_xor_si512(x3, x1);
                            x1 = _mm512_xor_si512(x1, mul_vec(x3, c0, r27, tab));
                            *p.add(j) = x0;
                            *p.add(h + j) = x1;
                            *p.add(2 * h + j) = x2;
                            *p.add(3 * h + j) = x3;
                        }
                    }
                }
                done += 2;
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    unsafe fn fft512_top1(a: &mut [V], t: &[F], start_done: usize) {
        unsafe {
            let n = a.len();
            let log = n.trailing_zeros() as usize;
            let r27 = _mm512_set1_epi64(27);
            let tab = table512();
            let mut done = start_done;
            while done + 2 <= log {
                let h = 1 << done;
                {
                    let c_r = _mm512_set1_epi64(t[2].0 as i64);
                    let p = a.as_mut_ptr();
                    for j in 0..h {
                        let x0 = *p.add(j);
                        let mut x1 = *p.add(h + j);
                        let mut x2 = *p.add(2 * h + j);
                        let mut x3 = *p.add(3 * h + j);
                        x1 = _mm512_xor_si512(x1, x0);
                        x3 = _mm512_xor_si512(x3, x2);
                        x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                        x2 = _mm512_xor_si512(x2, x0);
                        x3 = _mm512_xor_si512(x3, x1);
                        *p.add(j) = x0;
                        *p.add(h + j) = x1;
                        *p.add(2 * h + j) = x2;
                        *p.add(3 * h + j) = x3;
                    }
                }
                for (g, chunk) in a.chunks_exact_mut(4 * h).enumerate().skip(1) {
                    let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                    let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                    let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                    let p = chunk.as_mut_ptr();
                    for j in 0..h {
                        let mut x0 = *p.add(j);
                        let mut x1 = *p.add(h + j);
                        let mut x2 = *p.add(2 * h + j);
                        let mut x3 = *p.add(3 * h + j);
                        x1 = _mm512_xor_si512(x1, x0);
                        x0 = _mm512_xor_si512(x0, mul_vec(x1, c_l, r27, tab));
                        x3 = _mm512_xor_si512(x3, x2);
                        x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                        x2 = _mm512_xor_si512(x2, x0);
                        x0 = _mm512_xor_si512(x0, mul_vec(x2, c0, r27, tab));
                        x3 = _mm512_xor_si512(x3, x1);
                        x1 = _mm512_xor_si512(x1, mul_vec(x3, c0, r27, tab));
                        *p.add(j) = x0;
                        *p.add(h + j) = x1;
                        *p.add(2 * h + j) = x2;
                        *p.add(3 * h + j) = x3;
                    }
                }
                done += 2;
            }
            if done < log {
                let h = 1 << done;
                let (lo, hi) = a.split_at_mut(h);
                for j in 0..h {
                    hi[j] = _mm512_xor_si512(hi[j], lo[j]);
                }
            }
        }
    }

    #[inline(always)]
    fn lower_offsets(h: usize, out: &mut [usize; 16]) -> (usize, usize) {
        let mut cnt = 0;
        let mut max_d = 0;
        lower(h, |d| {
            out[cnt] = d;
            cnt += 1;
            if d > max_d {
                max_d = d;
            }
        });
        (cnt, max_d)
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub unsafe fn expand_horizontal(a: &mut [F]) {
        unsafe {
            let n = a.len();
            if n <= 2048 {
                let mut ds = [0usize; 16];
                let mut h = 2;
                while h < n {
                    let (cnt, max_d) = lower_offsets(h, &mut ds);
                    if cnt > 0 {
                        for chunk in a.chunks_exact_mut(2 * h) {
                            let p = chunk.as_mut_ptr();
                            for j in 1..max_d {
                                let mut acc = (*p.add(j)).0;
                                for &d in &ds[..cnt] {
                                    if j >= d {
                                        acc ^= (*p.add(h + j - d)).0;
                                    }
                                }
                                (*p.add(j)).0 = acc;
                            }
                            let mut j = max_d;
                            while j + 8 <= h {
                                let mut acc = _mm512_loadu_si512(p.add(j) as *const _);
                                for &d in &ds[..cnt] {
                                    acc = _mm512_xor_si512(acc, _mm512_loadu_si512(p.add(h + j - d) as *const _));
                                }
                                _mm512_storeu_si512(p.add(j) as *mut _, acc);
                                j += 8;
                            }
                            while j < h {
                                let mut acc = (*p.add(j)).0;
                                for &d in &ds[..cnt] {
                                    acc ^= (*p.add(h + j - d)).0;
                                }
                                (*p.add(j)).0 = acc;
                                j += 1;
                            }
                            for off in 0..max_d {
                                let mut acc = (*p.add(h + off)).0;
                                for &d in &ds[..cnt] {
                                    if off < d {
                                        acc ^= (*p.add(2 * h + off - d)).0;
                                    }
                                }
                                (*p.add(h + off)).0 = acc;
                            }
                        }
                    }
                    h *= 2;
                }
                return;
            }
            let h = n / 2;
            expand_horizontal(&mut a[..h]);
            expand_horizontal(&mut a[h..]);
            let mut ds = [0usize; 16];
            let (cnt, max_d) = lower_offsets(h, &mut ds);
            if cnt > 0 {
                let p = a.as_mut_ptr();
                for j in 1..max_d {
                    let mut acc = (*p.add(j)).0;
                    for &d in &ds[..cnt] {
                        if j >= d {
                            acc ^= (*p.add(h + j - d)).0;
                        }
                    }
                    (*p.add(j)).0 = acc;
                }
                let mut j = max_d;
                while j + 8 <= h {
                    let mut acc = _mm512_loadu_si512(p.add(j) as *const _);
                    for &d in &ds[..cnt] {
                        acc = _mm512_xor_si512(acc, _mm512_loadu_si512(p.add(h + j - d) as *const _));
                    }
                    _mm512_storeu_si512(p.add(j) as *mut _, acc);
                    j += 8;
                }
                while j < h {
                    let mut acc = (*p.add(j)).0;
                    for &d in &ds[..cnt] {
                        acc ^= (*p.add(h + j - d)).0;
                    }
                    (*p.add(j)).0 = acc;
                    j += 1;
                }
                for off in 0..max_d {
                    let mut acc = (*p.add(h + off)).0;
                    for &d in &ds[..cnt] {
                        if off < d {
                            acc ^= (*p.add(2 * h + off - d)).0;
                        }
                    }
                    (*p.add(h + off)).0 = acc;
                }
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub unsafe fn convert_horizontal_false(a: &mut [F]) {
        unsafe {
            let n = a.len();
            if n <= 1 {
                return;
            }
            let h = n / 2;
            let mut ds = [0usize; 16];
            let (cnt, max_d) = lower_offsets(h, &mut ds);
            if cnt > 0 {
                let p = a.as_mut_ptr();
                // Notice convert<false> runs i from h-1 down to 0: a[i + d] ^= a[h + i]!
                // First update boundary j in [h, h + max_d) BEFORE touching a[0..h] (wait: i goes h-1 down to 0,
                // so boundary updates at i >= h - max_d happen FIRST in convert<false>, meaning smaller i' < i
                // never read those boundary indices i' + h < h + i = j - d + h < j! Even simpler: in convert<false>,
                // as i decreases from h-1 down to 0, when i writes to a[i + d] with i + d >= h, let i' = i + d - h < i!
                // Wait: in convert<false>, i' < i WILL LATER READ a[h + i'] = a[i + d] AFTER i MODIFIED IT!!
                // Good catch! Only `i + d < h` is non-aliased; for the tiny tail `i >= h - max_d` (<= 16 elements!),
                // run the exact sequential scalar loop `for i in ((h - max_d)..h).rev()`, THEN for `j in [1, h)` gather 8-wide!
                let split_i = h.saturating_sub(max_d);
                for i in (split_i..h).rev() {
                    let v = (*p.add(h + i)).0;
                    for &d in &ds[..cnt] {
                        (*p.add(i + d)).0 ^= v;
                    }
                }
                // Now remaining i in 0..split_i ONLY have i + d < split_i + max_d <= h, so they ONLY write to a[0..h)
                // and ONLY read unmodified a[h .. h + split_i)!
                if split_i > 0 {
                    for j in 1..max_d.min(h) {
                        let mut acc = (*p.add(j)).0;
                        for &d in &ds[..cnt] {
                            if j >= d && j - d < split_i {
                                acc ^= (*p.add(h + j - d)).0;
                            }
                        }
                        (*p.add(j)).0 = acc;
                    }
                    let end_vec = split_i; // for j < split_i, j - d < split_i is AUTOMATICALLY true!
                    let mut j = max_d;
                    while j + 8 <= end_vec {
                        let mut acc = _mm512_loadu_si512(p.add(j) as *const _);
                        for &d in &ds[..cnt] {
                            acc = _mm512_xor_si512(acc, _mm512_loadu_si512(p.add(h + j - d) as *const _));
                        }
                        _mm512_storeu_si512(p.add(j) as *mut _, acc);
                        j += 8;
                    }
                    while j < h {
                        let mut acc = (*p.add(j)).0;
                        for &d in &ds[..cnt] {
                            if j >= d && j - d < split_i {
                                acc ^= (*p.add(h + j - d)).0;
                            }
                        }
                        (*p.add(j)).0 = acc;
                        j += 1;
                    }
                }
            }
            if h >= 2 {
                convert_horizontal_false(&mut a[..h]);
                convert_horizontal_false(&mut a[h..]);
            }
        }
    }

    #[inline(always)]
    unsafe fn expand512_step(p: *mut V, h: usize, ds: &[usize], max_d: usize) {
        unsafe {
            for j in 1..max_d {
                let mut acc = *p.add(j);
                for &d in ds {
                    if j >= d {
                        acc = _mm512_xor_si512(acc, *p.add(h + j - d));
                    }
                }
                *p.add(j) = acc;
            }
            for j in max_d..h {
                let mut acc = *p.add(j);
                for &d in ds {
                    acc = _mm512_xor_si512(acc, *p.add(h + j - d));
                }
                *p.add(j) = acc;
            }
            for off in 0..max_d {
                let mut acc = *p.add(h + off);
                for &d in ds {
                    if off < d {
                        acc = _mm512_xor_si512(acc, *p.add(2 * h + off - d));
                    }
                }
                *p.add(h + off) = acc;
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    unsafe fn expand512(a: &mut [V]) {
        unsafe {
            let n = a.len();
            let mut ds = [0usize; 16];
            if n <= 1024 {
                let mut h = 2;
                while h < n {
                    let (cnt, max_d) = lower_offsets(h, &mut ds);
                    if cnt > 0 {
                        for chunk in a.chunks_exact_mut(2 * h) {
                            expand512_step(chunk.as_mut_ptr(), h, &ds[..cnt], max_d);
                        }
                    }
                    h *= 2;
                }
                return;
            }
            let h = n / 2;
            expand512(&mut a[..h]);
            expand512(&mut a[h..]);
            let (cnt, max_d) = lower_offsets(h, &mut ds);
            if cnt > 0 {
                expand512_step(a.as_mut_ptr(), h, &ds[..cnt], max_d);
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    unsafe fn convert512(a: &mut [V]) {
        unsafe {
            let n = a.len();
            if n <= 1024 {
                let mut h = n / 2;
                while h >= 2 {
                    for chunk in a.chunks_exact_mut(2 * h) {
                        let p = chunk.as_mut_ptr();
                        for i in (0..h).rev() {
                            let mut acc = *p.add(i + h);
                            lower(h, |d| {
                                acc = _mm512_xor_si512(acc, *p.add(i + d));
                            });
                            *p.add(i + h) = acc;
                        }
                    }
                    h /= 2;
                }
                return;
            }
            let h = n / 2;
            if h.ilog2() > 0 {
                let p = a.as_mut_ptr();
                for i in (0..h).rev() {
                    let mut acc = *p.add(i + h);
                    lower(h, |d| {
                        acc = _mm512_xor_si512(acc, *p.add(i + d));
                    });
                    *p.add(i + h) = acc;
                }
            }
            convert512(&mut a[..h]);
            convert512(&mut a[h..]);
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    unsafe fn descend512(
        data: &mut [V],
        tmp: &mut [V],
        layers_flat: &[F],
        layer_stride: usize,
        t: &[F],
        depth: usize,
        offset: usize,
        r27: V,
        tab: V,
    ) {
        unsafe {
            let n = data.len();
            debug_assert_eq!(n, 2 << depth);
            if n <= 1024 {
                for d in (0..=depth).rev() {
                    let h = 1 << d;
                    let layer_slice = &layers_flat[d * layer_stride + 2 * offset..][..2 * n];
                    if h == 1 {
                        for (x, pair) in data.chunks_exact_mut(2).zip(layer_slice.chunks_exact(4)) {
                            let (a, b) = (x[0], x[1]);
                            x[0] = _mm512_xor_si512(b, mul_c(a, pair[2], r27, tab));
                            x[1] = _mm512_xor_si512(b, mul_c(a, pair[0], r27, tab));
                        }
                        continue;
                    }
                    if h == 2 {
                        for (x, pair) in data.chunks_exact_mut(4).zip(layer_slice.chunks_exact(8)) {
                            let (a, b, c, d0) = (x[0], x[1], x[2], x[3]);
                            for (dst, src) in [(0, 4), (2, 0)] {
                                let p0 = pair[src];
                                let pq = pair[src + 1];
                                let q0 = p0 + pq;
                                x[dst] = _mm512_xor_si512(
                                    c,
                                    _mm512_xor_si512(
                                        mul_c(a, p0, r27, tab),
                                        mul_c(b, q0, r27, tab),
                                    ),
                                );
                                x[dst + 1] = _mm512_xor_si512(
                                    d0,
                                    _mm512_xor_si512(
                                        mul_c(b, pq, r27, tab),
                                        mul_c(c, q0, r27, tab),
                                    ),
                                );
                            }
                        }
                        continue;
                    }
                    if h == 4 {
                        let c2 = _mm512_set1_epi64(t[2].0 as i64);
                        let c4 = _mm512_set1_epi64(t[4].0 as i64);
                        let c6 = _mm512_set1_epi64(t[6].0 as i64);
                        for (x, pair) in data.chunks_exact_mut(8).zip(layer_slice.chunks_exact(16)) {
                            let (mut x0, mut x1, mut x2, mut x3) = (x[0], x[1], x[2], x[3]);
                            let (mut x4, mut x5, mut x6, mut x7) = (x[4], x[5], x[6], x[7]);
                            x0 = _mm512_xor_si512(x0, x4);
                            x1 = _mm512_xor_si512(x1, x5);
                            x2 = _mm512_xor_si512(x2, x6);
                            x3 = _mm512_xor_si512(x3, x7);

                            x0 = _mm512_xor_si512(x0, x2);
                            x1 = _mm512_xor_si512(x1, x3);
                            x0 = _mm512_xor_si512(x0, x1);
                            x3 = _mm512_xor_si512(x3, mul_vec(x2, c2, r27, tab));
                            x2 = _mm512_xor_si512(x2, x3);

                            x6 = _mm512_xor_si512(x6, mul_vec(x4, c2, r27, tab));
                            x4 = _mm512_xor_si512(x4, x6);
                            x7 = _mm512_xor_si512(x7, mul_vec(x5, c2, r27, tab));
                            x5 = _mm512_xor_si512(x5, x7);
                            x5 = _mm512_xor_si512(x5, mul_vec(x4, c4, r27, tab));
                            x4 = _mm512_xor_si512(x4, x5);
                            x7 = _mm512_xor_si512(x7, mul_vec(x6, c6, r27, tab));
                            x6 = _mm512_xor_si512(x6, x7);

                            let (mut u0, mut u1, mut u2, mut u3) = (
                                mul_c(x0, pair[0], r27, tab),
                                mul_c(x1, pair[1], r27, tab),
                                mul_c(x2, pair[2], r27, tab),
                                mul_c(x3, pair[3], r27, tab),
                            );
                            let (mut u4, mut u5, mut u6, mut u7) = (
                                mul_c(x4, pair[4], r27, tab),
                                mul_c(x5, pair[5], r27, tab),
                                mul_c(x6, pair[6], r27, tab),
                                mul_c(x7, pair[7], r27, tab),
                            );
                            x0 = mul_c(x0, pair[8], r27, tab);
                            x1 = mul_c(x1, pair[9], r27, tab);
                            x2 = mul_c(x2, pair[10], r27, tab);
                            x3 = mul_c(x3, pair[11], r27, tab);
                            x4 = mul_c(x4, pair[12], r27, tab);
                            x5 = mul_c(x5, pair[13], r27, tab);
                            x6 = mul_c(x6, pair[14], r27, tab);
                            x7 = mul_c(x7, pair[15], r27, tab);

                            x0 = _mm512_xor_si512(x0, x1);
                            x2 = _mm512_xor_si512(x2, x3);
                            x3 = _mm512_xor_si512(x3, mul_vec(x2, c2, r27, tab));
                            x0 = _mm512_xor_si512(x0, x2);
                            x1 = _mm512_xor_si512(x1, x3);

                            x4 = _mm512_xor_si512(x4, x5);
                            x5 = _mm512_xor_si512(x5, mul_vec(x4, c4, r27, tab));
                            x6 = _mm512_xor_si512(x6, x7);
                            x7 = _mm512_xor_si512(x7, mul_vec(x6, c6, r27, tab));
                            x4 = _mm512_xor_si512(x4, x6);
                            x6 = _mm512_xor_si512(x6, mul_vec(x4, c2, r27, tab));
                            x5 = _mm512_xor_si512(x5, x7);
                            x7 = _mm512_xor_si512(x7, mul_vec(x5, c2, r27, tab));

                            x[0] = _mm512_xor_si512(x0, x4);
                            x[1] = _mm512_xor_si512(x1, x5);
                            x[2] = _mm512_xor_si512(x2, x6);
                            x[3] = _mm512_xor_si512(x3, x7);

                            u0 = _mm512_xor_si512(u0, u1);
                            u2 = _mm512_xor_si512(u2, u3);
                            u3 = _mm512_xor_si512(u3, mul_vec(u2, c2, r27, tab));
                            u0 = _mm512_xor_si512(u0, u2);
                            u1 = _mm512_xor_si512(u1, u3);

                            u4 = _mm512_xor_si512(u4, u5);
                            u5 = _mm512_xor_si512(u5, mul_vec(u4, c4, r27, tab));
                            u6 = _mm512_xor_si512(u6, u7);
                            u7 = _mm512_xor_si512(u7, mul_vec(u6, c6, r27, tab));
                            u4 = _mm512_xor_si512(u4, u6);
                            u6 = _mm512_xor_si512(u6, mul_vec(u4, c2, r27, tab));
                            u5 = _mm512_xor_si512(u5, u7);
                            u7 = _mm512_xor_si512(u7, mul_vec(u5, c2, r27, tab));

                            x[4] = _mm512_xor_si512(u0, u4);
                            x[5] = _mm512_xor_si512(u1, u5);
                            x[6] = _mm512_xor_si512(u2, u6);
                            x[7] = _mm512_xor_si512(u3, u7);
                        }
                        continue;
                    }
                    for (x, pair) in data.chunks_exact_mut(2 * h).zip(layer_slice.chunks_exact(4 * h)) {
                        let (u, v) = pair.split_at(2 * h);
                        fft512::<3>(x, t);
                        for j in 0..2 * h {
                            let xj = x[j];
                            tmp[j] = mul_c(xj, u[j], r27, tab);
                            x[j] = mul_c(xj, v[j], r27, tab);
                        }
                        fft512::<2>(x, t);
                        fft512::<2>(&mut tmp[..2 * h], t);
                        x[h..].copy_from_slice(&tmp[..h]);
                    }
                }
                return;
            }
            let h = 1 << depth;
            let pair = &layers_flat[depth * layer_stride + 2 * offset..][..4 * h];
            let (u, v) = pair.split_at(2 * h);
            fft512::<3>(data, t);
            for j in 0..2 * h {
                let xj = data[j];
                tmp[j] = mul_c(xj, u[j], r27, tab);
                data[j] = mul_c(xj, v[j], r27, tab);
            }
            fft512::<2>(data, t);
            fft512::<2>(&mut tmp[..2 * h], t);
            data[h..].copy_from_slice(&tmp[..h]);
            descend512(&mut data[..h], tmp, layers_flat, layer_stride, t, depth - 1, offset, r27, tab);
            descend512(&mut data[h..], tmp, layers_flat, layer_stride, t, depth - 1, offset + h, r27, tab);
        }
    }

    #[inline(always)]
    unsafe fn mul_half_vec(x: V, y: V, ov_table: V) -> V {
        unsafe {
            // Single-VPCLMULQDQ 4-lane multiply on even qword lanes (0, 2, 4, 6), zero vpermt2q shuffles!
            let prod = _mm512_clmulepi64_epi128::<0x00>(x, y);
            let hi = _mm512_bsrli_epi128::<8>(prod);
            let s1 = _mm512_slli_epi64::<1>(hi);
            let s3 = _mm512_slli_epi64::<3>(hi);
            let s4 = _mm512_slli_epi64::<4>(hi);
            let ov = _mm512_shuffle_epi8(ov_table, _mm512_srli_epi64::<60>(hi));
            let t0 = _mm512_ternarylogic_epi64::<0x96>(prod, hi, s1);
            let t1 = _mm512_ternarylogic_epi64::<0x96>(s3, s4, ov);
            _mm512_xor_si512(t0, t1)
        }
    }

    #[inline(always)]
    unsafe fn mul_half_c(x: V, c: F, table: V) -> V {
        unsafe { mul_half_vec(x, _mm512_set1_epi64(c.0 as i64), table) }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    unsafe fn fft512_half<const OP: usize>(a: &mut [V], t: &[F]) {
        unsafe {
            let n = a.len();
            if n <= 1 {
                return;
            }
            let tab = table512();
            let log = n.trailing_zeros() as usize;
            if OP == 3 {
                let mut rem = log;
                if log > 10 {
                    if ((rem - 10) & 1) == 1 {
                        let h = 1 << (rem - 1);
                        let (lo, hi) = a.split_at_mut(h);
                        for j in 0..h {
                            lo[j] = _mm512_xor_si512(lo[j], hi[j]);
                        }
                        rem -= 1;
                    }
                    while rem > 10 {
                        let h = 1 << (rem - 2);
                        {
                            let c_r = _mm512_set1_epi64(t[2].0 as i64);
                            let p = a.as_mut_ptr();
                            for j in 0..h {
                                let (mut x0, mut x1, mut x2, mut x3) = (*p.add(j), *p.add(h + j), *p.add(2 * h + j), *p.add(3 * h + j));
                                x0 = _mm512_xor_si512(x0, x2);
                                x1 = _mm512_xor_si512(x1, x3);
                                x0 = _mm512_xor_si512(x0, x1);
                                x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                                x2 = _mm512_xor_si512(x2, x3);
                                *p.add(j) = x0; *p.add(h + j) = x1; *p.add(2 * h + j) = x2; *p.add(3 * h + j) = x3;
                            }
                        }
                        for (g, chunk) in a.chunks_exact_mut(4 * h).enumerate().skip(1) {
                            let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                            let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                            let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                            let p = chunk.as_mut_ptr();
                            for j in 0..h {
                                let (mut x0, mut x1, mut x2, mut x3) = (*p.add(j), *p.add(h + j), *p.add(2 * h + j), *p.add(3 * h + j));
                                x2 = _mm512_xor_si512(x2, mul_half_vec(x0, c0, tab));
                                x0 = _mm512_xor_si512(x0, x2);
                                x3 = _mm512_xor_si512(x3, mul_half_vec(x1, c0, tab));
                                x1 = _mm512_xor_si512(x1, x3);
                                x1 = _mm512_xor_si512(x1, mul_half_vec(x0, c_l, tab));
                                x0 = _mm512_xor_si512(x0, x1);
                                x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                                x2 = _mm512_xor_si512(x2, x3);
                                *p.add(j) = x0; *p.add(h + j) = x1; *p.add(2 * h + j) = x2; *p.add(3 * h + j) = x3;
                            }
                        }
                        rem -= 2;
                    }
                    fft512_half::<3>(&mut a[..1024], t);
                    for (tile_idx, tile) in a.chunks_exact_mut(1024).enumerate().skip(1) {
                        for step in (0..5).rev() {
                            let h = 1 << (2 * step);
                            let g_base = tile_idx << (8 - 2 * step);
                            for (lg, chunk) in tile.chunks_exact_mut(4 * h).enumerate() {
                                let g = g_base + lg;
                                let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                                let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                                let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                                let p = chunk.as_mut_ptr();
                                for j in 0..h {
                                    let (mut x0, mut x1, mut x2, mut x3) = (*p.add(j), *p.add(h + j), *p.add(2 * h + j), *p.add(3 * h + j));
                                    x2 = _mm512_xor_si512(x2, mul_half_vec(x0, c0, tab));
                                    x0 = _mm512_xor_si512(x0, x2);
                                    x3 = _mm512_xor_si512(x3, mul_half_vec(x1, c0, tab));
                                    x1 = _mm512_xor_si512(x1, x3);
                                    x1 = _mm512_xor_si512(x1, mul_half_vec(x0, c_l, tab));
                                    x0 = _mm512_xor_si512(x0, x1);
                                    x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                                    x2 = _mm512_xor_si512(x2, x3);
                                    *p.add(j) = x0; *p.add(h + j) = x1; *p.add(2 * h + j) = x2; *p.add(3 * h + j) = x3;
                                }
                            }
                        }
                    }
                    return;
                }
                if rem > 2 && (rem & 1) == 1 {
                    let h = 1 << (rem - 1);
                    let (lo, hi) = a.split_at_mut(h);
                    for j in 0..h {
                        lo[j] = _mm512_xor_si512(lo[j], hi[j]);
                    }
                    rem -= 1;
                }
                while rem >= 4 {
                    let h = 1 << (rem - 2);
                    {
                        let c_r = _mm512_set1_epi64(t[2].0 as i64);
                        let p = a.as_mut_ptr();
                        for j in 0..h {
                            let (mut x0, mut x1, mut x2, mut x3) = (*p.add(j), *p.add(h + j), *p.add(2 * h + j), *p.add(3 * h + j));
                            x0 = _mm512_xor_si512(x0, x2);
                            x1 = _mm512_xor_si512(x1, x3);
                            x0 = _mm512_xor_si512(x0, x1);
                            x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                            x2 = _mm512_xor_si512(x2, x3);
                            *p.add(j) = x0; *p.add(h + j) = x1; *p.add(2 * h + j) = x2; *p.add(3 * h + j) = x3;
                        }
                    }
                    for (g, chunk) in a.chunks_exact_mut(4 * h).enumerate().skip(1) {
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let p = chunk.as_mut_ptr();
                        for j in 0..h {
                            let (mut x0, mut x1, mut x2, mut x3) = (*p.add(j), *p.add(h + j), *p.add(2 * h + j), *p.add(3 * h + j));
                            x2 = _mm512_xor_si512(x2, mul_half_vec(x0, c0, tab));
                            x0 = _mm512_xor_si512(x0, x2);
                            x3 = _mm512_xor_si512(x3, mul_half_vec(x1, c0, tab));
                            x1 = _mm512_xor_si512(x1, x3);
                            x1 = _mm512_xor_si512(x1, mul_half_vec(x0, c_l, tab));
                            x0 = _mm512_xor_si512(x0, x1);
                            x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                            x2 = _mm512_xor_si512(x2, x3);
                            *p.add(j) = x0; *p.add(h + j) = x1; *p.add(2 * h + j) = x2; *p.add(3 * h + j) = x3;
                        }
                    }
                    rem -= 2;
                }
                if rem == 2 {
                    let c_r = _mm512_set1_epi64(t[2].0 as i64);
                    let (mut x0, mut x1, mut x2, mut x3) = (a[0], a[1], a[2], a[3]);
                    x0 = _mm512_xor_si512(x0, x2);
                    x1 = _mm512_xor_si512(x1, x3);
                    x0 = _mm512_xor_si512(x0, x1);
                    x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                    x2 = _mm512_xor_si512(x2, x3);
                    a[0] = x0; a[1] = x1; a[2] = x2; a[3] = x3;
                    for (g, chunk) in a.chunks_exact_mut(4).enumerate().skip(1) {
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let (mut x0, mut x1, mut x2, mut x3) = (chunk[0], chunk[1], chunk[2], chunk[3]);
                        x2 = _mm512_xor_si512(x2, mul_half_vec(x0, c0, tab));
                        x0 = _mm512_xor_si512(x0, x2);
                        x3 = _mm512_xor_si512(x3, mul_half_vec(x1, c0, tab));
                        x1 = _mm512_xor_si512(x1, x3);
                        x1 = _mm512_xor_si512(x1, mul_half_vec(x0, c_l, tab));
                        x0 = _mm512_xor_si512(x0, x1);
                        x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                        x2 = _mm512_xor_si512(x2, x3);
                        chunk[0] = x0; chunk[1] = x1; chunk[2] = x2; chunk[3] = x3;
                    }
                } else if rem == 1 {
                    a[0] = _mm512_xor_si512(a[0], a[1]);
                }
            } else {
                let mut done = 0;
                if log > 10 {
                    fft512_half::<OP>(&mut a[..1024], t);
                    for (tile_idx, tile) in a.chunks_exact_mut(1024).enumerate().skip(1) {
                        for step in 0..5 {
                            let h = 1 << (2 * step);
                            let g_base = tile_idx << (8 - 2 * step);
                            for (lg, chunk) in tile.chunks_exact_mut(4 * h).enumerate() {
                                let g = g_base + lg;
                                let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                                let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                                let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                                let p = chunk.as_mut_ptr();
                                for j in 0..h {
                                    let mut x0 = *p.add(j);
                                    let mut x1 = *p.add(h + j);
                                    let mut x2 = *p.add(2 * h + j);
                                    let mut x3 = *p.add(3 * h + j);
                                    if OP == 1 {
                                        x1 = _mm512_xor_si512(x1, x0);
                                        x0 = _mm512_xor_si512(x0, mul_half_vec(x1, c_l, tab));
                                        x3 = _mm512_xor_si512(x3, x2);
                                        x2 = _mm512_xor_si512(x2, mul_half_vec(x3, c_r, tab));
                                        x2 = _mm512_xor_si512(x2, x0);
                                        x0 = _mm512_xor_si512(x0, mul_half_vec(x2, c0, tab));
                                        x3 = _mm512_xor_si512(x3, x1);
                                        x1 = _mm512_xor_si512(x1, mul_half_vec(x3, c0, tab));
                                    } else {
                                        x0 = _mm512_xor_si512(x0, x1);
                                        x1 = _mm512_xor_si512(x1, mul_half_vec(x0, c_l, tab));
                                        x2 = _mm512_xor_si512(x2, x3);
                                        x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                                        x0 = _mm512_xor_si512(x0, x2);
                                        x2 = _mm512_xor_si512(x2, mul_half_vec(x0, c0, tab));
                                        x1 = _mm512_xor_si512(x1, x3);
                                        x3 = _mm512_xor_si512(x3, mul_half_vec(x1, c0, tab));
                                    }
                                    *p.add(j) = x0;
                                    *p.add(h + j) = x1;
                                    *p.add(2 * h + j) = x2;
                                    *p.add(3 * h + j) = x3;
                                }
                            }
                        }
                    }
                    done = 10;
                } else if log >= 2 {
                    let c_r = _mm512_set1_epi64(t[2].0 as i64);
                    let (mut x0, mut x1, mut x2, mut x3) = (a[0], a[1], a[2], a[3]);
                    if OP == 1 {
                        x1 = _mm512_xor_si512(x1, x0);
                        x3 = _mm512_xor_si512(x3, x2);
                        x2 = _mm512_xor_si512(x2, mul_half_vec(x3, c_r, tab));
                        x2 = _mm512_xor_si512(x2, x0);
                        x3 = _mm512_xor_si512(x3, x1);
                    } else {
                        x0 = _mm512_xor_si512(x0, x1);
                        x2 = _mm512_xor_si512(x2, x3);
                        x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                        x0 = _mm512_xor_si512(x0, x2);
                        x1 = _mm512_xor_si512(x1, x3);
                    }
                    a[0] = x0; a[1] = x1; a[2] = x2; a[3] = x3;
                    for (g, chunk) in a.chunks_exact_mut(4).enumerate().skip(1) {
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        let (mut x0, mut x1, mut x2, mut x3) = (chunk[0], chunk[1], chunk[2], chunk[3]);
                        if OP == 1 {
                            x1 = _mm512_xor_si512(x1, x0);
                            x0 = _mm512_xor_si512(x0, mul_half_vec(x1, c_l, tab));
                            x3 = _mm512_xor_si512(x3, x2);
                            x2 = _mm512_xor_si512(x2, mul_half_vec(x3, c_r, tab));
                            x2 = _mm512_xor_si512(x2, x0);
                            x0 = _mm512_xor_si512(x0, mul_half_vec(x2, c0, tab));
                            x3 = _mm512_xor_si512(x3, x1);
                            x1 = _mm512_xor_si512(x1, mul_half_vec(x3, c0, tab));
                        } else {
                            x0 = _mm512_xor_si512(x0, x1);
                            x1 = _mm512_xor_si512(x1, mul_half_vec(x0, c_l, tab));
                            x2 = _mm512_xor_si512(x2, x3);
                            x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                            x0 = _mm512_xor_si512(x0, x2);
                            x2 = _mm512_xor_si512(x2, mul_half_vec(x0, c0, tab));
                            x1 = _mm512_xor_si512(x1, x3);
                            x3 = _mm512_xor_si512(x3, mul_half_vec(x1, c0, tab));
                        }
                        chunk[0] = x0; chunk[1] = x1; chunk[2] = x2; chunk[3] = x3;
                    }
                    done = 2;
                }
                while done + 2 <= log {
                    let h = 1 << done;
                    {
                        let c_r = _mm512_set1_epi64(t[2].0 as i64);
                        let p = a.as_mut_ptr();
                        for j in 0..h {
                            let (mut x0, mut x1, mut x2, mut x3) = (*p.add(j), *p.add(h + j), *p.add(2 * h + j), *p.add(3 * h + j));
                            if OP == 1 {
                                x1 = _mm512_xor_si512(x1, x0);
                                x3 = _mm512_xor_si512(x3, x2);
                                x2 = _mm512_xor_si512(x2, mul_half_vec(x3, c_r, tab));
                                x2 = _mm512_xor_si512(x2, x0);
                                x3 = _mm512_xor_si512(x3, x1);
                            } else {
                                x0 = _mm512_xor_si512(x0, x1);
                                x2 = _mm512_xor_si512(x2, x3);
                                x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                                x0 = _mm512_xor_si512(x0, x2);
                                x1 = _mm512_xor_si512(x1, x3);
                            }
                            *p.add(j) = x0; *p.add(h + j) = x1; *p.add(2 * h + j) = x2; *p.add(3 * h + j) = x3;
                        }
                    }
                    for (g, chunk) in a.chunks_exact_mut(4 * h).enumerate().skip(1) {
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        let p = chunk.as_mut_ptr();
                        for j in 0..h {
                            let (mut x0, mut x1, mut x2, mut x3) = (*p.add(j), *p.add(h + j), *p.add(2 * h + j), *p.add(3 * h + j));
                            if OP == 1 {
                                x1 = _mm512_xor_si512(x1, x0);
                                x0 = _mm512_xor_si512(x0, mul_half_vec(x1, c_l, tab));
                                x3 = _mm512_xor_si512(x3, x2);
                                x2 = _mm512_xor_si512(x2, mul_half_vec(x3, c_r, tab));
                                x2 = _mm512_xor_si512(x2, x0);
                                x0 = _mm512_xor_si512(x0, mul_half_vec(x2, c0, tab));
                                x3 = _mm512_xor_si512(x3, x1);
                                x1 = _mm512_xor_si512(x1, mul_half_vec(x3, c0, tab));
                            } else {
                                x0 = _mm512_xor_si512(x0, x1);
                                x1 = _mm512_xor_si512(x1, mul_half_vec(x0, c_l, tab));
                                x2 = _mm512_xor_si512(x2, x3);
                                x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                                x0 = _mm512_xor_si512(x0, x2);
                                x2 = _mm512_xor_si512(x2, mul_half_vec(x0, c0, tab));
                                x1 = _mm512_xor_si512(x1, x3);
                                x3 = _mm512_xor_si512(x3, mul_half_vec(x1, c0, tab));
                            }
                            *p.add(j) = x0; *p.add(h + j) = x1; *p.add(2 * h + j) = x2; *p.add(3 * h + j) = x3;
                        }
                    }
                    done += 2;
                }
                if done < log {
                    let h = 1 << done;
                    let (lo, hi) = a.split_at_mut(h);
                    if OP == 1 {
                        for j in 0..h {
                            hi[j] = _mm512_xor_si512(hi[j], lo[j]);
                        }
                    } else {
                        for j in 0..h {
                            lo[j] = _mm512_xor_si512(lo[j], hi[j]);
                        }
                    }
                }
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    unsafe fn descend512_half(
        data: &mut [V],
        tmp: &mut [V],
        layers_flat: &[F],
        layer_stride: usize,
        t: &[F],
        depth: usize,
        offset: usize,
        tab: V,
    ) {
        unsafe {
            let n = data.len();
            if n <= 1024 {
                for d in (0..=depth).rev() {
                    let h = 1 << d;
                    let layer_slice = &layers_flat[d * layer_stride + 2 * offset..][..2 * n];
                    if h == 1 {
                        for (x, pair) in data.chunks_exact_mut(2).zip(layer_slice.chunks_exact(4)) {
                            let (a, b) = (x[0], x[1]);
                            x[0] = _mm512_xor_si512(b, mul_half_c(a, pair[2], tab));
                            x[1] = _mm512_xor_si512(b, mul_half_c(a, pair[0], tab));
                        }
                        continue;
                    }
                    if h == 2 {
                        for (x, pair) in data.chunks_exact_mut(4).zip(layer_slice.chunks_exact(8)) {
                            let (a, b, c, d0) = (x[0], x[1], x[2], x[3]);
                            for (dst, src) in [(0, 4), (2, 0)] {
                                let p0 = pair[src];
                                let pq = pair[src + 1];
                                let q0 = p0 + pq;
                                x[dst] = _mm512_ternarylogic_epi64::<0x96>(c, mul_half_c(a, p0, tab), mul_half_c(b, q0, tab));
                                x[dst + 1] = _mm512_ternarylogic_epi64::<0x96>(d0, mul_half_c(b, pq, tab), mul_half_c(c, q0, tab));
                            }
                        }
                        continue;
                    }
                    if h == 4 {
                        let c2 = _mm512_set1_epi64(t[2].0 as i64);
                        let c4 = _mm512_set1_epi64(t[4].0 as i64);
                        let c6 = _mm512_set1_epi64(t[6].0 as i64);
                        for (x, pair) in data.chunks_exact_mut(8).zip(layer_slice.chunks_exact(16)) {
                            let (mut x0, mut x1, mut x2, mut x3) = (x[0], x[1], x[2], x[3]);
                            let (mut x4, mut x5, mut x6, mut x7) = (x[4], x[5], x[6], x[7]);
                            x0 = _mm512_xor_si512(x0, x4); x1 = _mm512_xor_si512(x1, x5);
                            x2 = _mm512_xor_si512(x2, x6); x3 = _mm512_xor_si512(x3, x7);
                            x0 = _mm512_xor_si512(x0, x2); x1 = _mm512_xor_si512(x1, x3);
                            x0 = _mm512_xor_si512(x0, x1);
                            x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c2, tab));
                            x2 = _mm512_xor_si512(x2, x3);
                            x6 = _mm512_xor_si512(x6, mul_half_vec(x4, c2, tab)); x4 = _mm512_xor_si512(x4, x6);
                            x7 = _mm512_xor_si512(x7, mul_half_vec(x5, c2, tab)); x5 = _mm512_xor_si512(x5, x7);
                            x5 = _mm512_xor_si512(x5, mul_half_vec(x4, c4, tab)); x4 = _mm512_xor_si512(x4, x5);
                            x7 = _mm512_xor_si512(x7, mul_half_vec(x6, c6, tab)); x6 = _mm512_xor_si512(x6, x7);

                            let (mut u0, mut u1, mut u2, mut u3) = (
                                mul_half_c(x0, pair[0], tab), mul_half_c(x1, pair[1], tab),
                                mul_half_c(x2, pair[2], tab), mul_half_c(x3, pair[3], tab),
                            );
                            let (mut u4, mut u5, mut u6, mut u7) = (
                                mul_half_c(x4, pair[4], tab), mul_half_c(x5, pair[5], tab),
                                mul_half_c(x6, pair[6], tab), mul_half_c(x7, pair[7], tab),
                            );
                            x0 = mul_half_c(x0, pair[8], tab);  x1 = mul_half_c(x1, pair[9], tab);
                            x2 = mul_half_c(x2, pair[10], tab); x3 = mul_half_c(x3, pair[11], tab);
                            x4 = mul_half_c(x4, pair[12], tab); x5 = mul_half_c(x5, pair[13], tab);
                            x6 = mul_half_c(x6, pair[14], tab); x7 = mul_half_c(x7, pair[15], tab);

                            x0 = _mm512_xor_si512(x0, x1); x2 = _mm512_xor_si512(x2, x3);
                            x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c2, tab));
                            x0 = _mm512_xor_si512(x0, x2); x1 = _mm512_xor_si512(x1, x3);
                            x4 = _mm512_xor_si512(x4, x5); x5 = _mm512_xor_si512(x5, mul_half_vec(x4, c4, tab));
                            x6 = _mm512_xor_si512(x6, x7); x7 = _mm512_xor_si512(x7, mul_half_vec(x6, c6, tab));
                            x4 = _mm512_xor_si512(x4, x6); x6 = _mm512_xor_si512(x6, mul_half_vec(x4, c2, tab));
                            x5 = _mm512_xor_si512(x5, x7); x7 = _mm512_xor_si512(x7, mul_half_vec(x5, c2, tab));
                            x[0] = _mm512_xor_si512(x0, x4); x[1] = _mm512_xor_si512(x1, x5);
                            x[2] = _mm512_xor_si512(x2, x6); x[3] = _mm512_xor_si512(x3, x7);

                            u0 = _mm512_xor_si512(u0, u1); u2 = _mm512_xor_si512(u2, u3);
                            u3 = _mm512_xor_si512(u3, mul_half_vec(u2, c2, tab));
                            u0 = _mm512_xor_si512(u0, u2); u1 = _mm512_xor_si512(u1, u3);
                            u4 = _mm512_xor_si512(u4, u5); u5 = _mm512_xor_si512(u5, mul_half_vec(u4, c4, tab));
                            u6 = _mm512_xor_si512(u6, u7); u7 = _mm512_xor_si512(u7, mul_half_vec(u6, c6, tab));
                            u4 = _mm512_xor_si512(u4, u6); u6 = _mm512_xor_si512(u6, mul_half_vec(u4, c2, tab));
                            u5 = _mm512_xor_si512(u5, u7); u7 = _mm512_xor_si512(u7, mul_half_vec(u5, c2, tab));
                            x[4] = _mm512_xor_si512(u0, u4); x[5] = _mm512_xor_si512(u1, u5);
                            x[6] = _mm512_xor_si512(u2, u6); x[7] = _mm512_xor_si512(u3, u7);
                        }
                        continue;
                    }
                    for (x, pair) in data.chunks_exact_mut(2 * h).zip(layer_slice.chunks_exact(4 * h)) {
                        let (u, v) = pair.split_at(2 * h);
                        fft512_half::<3>(x, t);
                        for j in 0..2 * h {
                            let xj = x[j];
                            tmp[j] = mul_half_c(xj, u[j], tab);
                            x[j] = mul_half_c(xj, v[j], tab);
                        }
                        fft512_half::<2>(x, t);
                        fft512_half::<2>(&mut tmp[..2 * h], t);
                        x[h..].copy_from_slice(&tmp[..h]);
                    }
                }
                return;
            }
            let h = 1 << depth;
            let pair = &layers_flat[depth * layer_stride + 2 * offset..][..4 * h];
            let (u, v) = pair.split_at(2 * h);
            fft512_half::<3>(data, t);
            for j in 0..2 * h {
                let xj = data[j];
                tmp[j] = mul_half_c(xj, u[j], tab);
                data[j] = mul_half_c(xj, v[j], tab);
            }
            fft512_half::<2>(data, t);
            fft512_half::<2>(&mut tmp[..2 * h], t);
            data[h..].copy_from_slice(&tmp[..h]);
            descend512_half(&mut data[..h], tmp, layers_flat, layer_stride, t, depth - 1, offset, tab);
            descend512_half(&mut data[h..], tmp, layers_flat, layer_stride, t, depth - 1, offset + h, tab);
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    unsafe fn convert512_false(a: &mut [V]) {
        unsafe {
            let n = a.len();
            if n <= 1024 {
                let mut h = n / 2;
                while h >= 2 {
                    for chunk in a.chunks_exact_mut(2 * h) {
                        let p = chunk.as_mut_ptr();
                        for i in (0..h).rev() {
                            let v = *p.add(h + i);
                            lower(h, |d| {
                                let dst = p.add(i + d);
                                *dst = _mm512_xor_si512(*dst, v);
                            });
                        }
                    }
                    h /= 2;
                }
                return;
            }
            let h = n / 2;
            let p = a.as_mut_ptr();
            for i in (0..h).rev() {
                let v = *p.add(h + i);
                lower(h, |d| {
                    let dst = p.add(i + d);
                    *dst = _mm512_xor_si512(*dst, v);
                });
            }
            convert512_false(&mut a[..h]);
            convert512_false(&mut a[h..]);
        }
    }

    struct Tree8Buf {
        work8: Vec<V>,
        uv8: Vec<V>,
        inv8: Vec<V>,
        a8: Vec<V>,
        b8: Vec<V>,
        layers_all: Vec<F>,
        inv_all: Vec<F>,
        rows_b: Vec<F>,
    }
    impl Tree8Buf {
        const fn new() -> Self {
            Self {
                work8: Vec::new(),
                uv8: Vec::new(),
                inv8: Vec::new(),
                a8: Vec::new(),
                b8: Vec::new(),
                layers_all: Vec::new(),
                inv_all: Vec::new(),
                rows_b: Vec::new(),
            }
        }
        fn clear_allocs(&mut self) {
            *self = Self::new();
        }
    }

    std::thread_local! {
        static SCRATCH512: std::cell::RefCell<Vec<V>> = const { std::cell::RefCell::new(Vec::new()) };
        static TREE8_BUF: std::cell::RefCell<Tree8Buf> = const { std::cell::RefCell::new(Tree8Buf::new()) };
    }

    pub fn shrink_tree8_scratch() {
        TREE8_BUF.with(|cell| cell.borrow_mut().clear_allocs());
        SCRATCH512.with(|cell| *cell.borrow_mut() = Vec::new());
    }

    #[inline(always)]
    unsafe fn scatter_lanes8(src: &[V], dst_all: &mut [F], per_block: usize, off: usize) {
        unsafe {
            let len = src.len();
            let chunks = len / 8;
            for c in 0..chunks {
                let base = 8 * c;
                let mut tile = [[0u64; 8]; 8];
                for r in 0..8 {
                    let lanes: [u64; 8] = std::mem::transmute(src[base + r]);
                    for b in 0..8 {
                        tile[b][r] = lanes[b];
                    }
                }
                for b in 0..8 {
                    let p = dst_all.as_mut_ptr().add(b * per_block + off + base);
                    _mm512_storeu_si512(p as *mut _, _mm512_loadu_si512(tile[b].as_ptr() as *const _));
                }
            }
            for r in (8 * chunks)..len {
                let lanes: [u64; 8] = std::mem::transmute(src[r]);
                for b in 0..8 {
                    dst_all[b * per_block + off + r] = F(lanes[b]);
                }
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub unsafe fn evaluate_blocks8(
        packs8: &[Vec<[u64; 8]>],
        tail4: &[(usize, usize, Vec<[u64; 4]>)],
        width: usize,
        t: &[F],
        points8: &[F],
        on_block: &mut dyn FnMut(usize, &[F]),
    ) {
        unsafe {
            let k = t.len() / 2;
            debug_assert_eq!(points8.len(), 8 * k);
            let log_k = k.trailing_zeros() as usize;
            let per_block = log_k * 2 * k;
            let zero_v = _mm512_setzero_si512();
            let one_v = _mm512_set1_epi64(1);
            let r27 = zero_v;
            let tab = table512();

            TREE8_BUF.with(|cell| {
                let mut tb = cell.borrow_mut();
                if tb.work8.len() < k + 1 {
                    tb.work8.resize(k + 1, zero_v);
                }
                if tb.uv8.len() < 2 * k {
                    tb.uv8.resize(2 * k, zero_v);
                }
                if tb.inv8.len() < 2 * k {
                    tb.inv8.resize(2 * k, zero_v);
                }
                if tb.a8.len() < 2 * k {
                    tb.a8.resize(2 * k, zero_v);
                }
                if tb.b8.len() < 2 * k {
                    tb.b8.resize(2 * k, zero_v);
                }
                if tb.layers_all.len() < 8 * per_block {
                    tb.layers_all.resize(8 * per_block, F(0));
                }
                if tb.inv_all.len() < 8 * 2 * k {
                    tb.inv_all.resize(8 * 2 * k, F(0));
                }
                if tb.rows_b.len() < k * width {
                    tb.rows_b.resize(k * width, F(0));
                }

                // Scratch can still contain a previous, denser commitment.
                // The same live lanes are overwritten in all eight blocks.
                let live = 8 * packs8.len() + tail4.iter().map(|p| p.1).sum::<usize>();
                if live < width {
                    tb.rows_b[..k * width].fill(F(0));
                }
                let Tree8Buf {
                    work8,
                    uv8,
                    inv8,
                    a8,
                    b8,
                    layers_all,
                    inv_all,
                    rows_b,
                } = &mut *tb;

                for j in 0..k {
                    work8[j] = _mm512_setr_epi64(
                        points8[j].0 as i64,
                        points8[k + j].0 as i64,
                        points8[2 * k + j].0 as i64,
                        points8[3 * k + j].0 as i64,
                        points8[4 * k + j].0 as i64,
                        points8[5 * k + j].0 as i64,
                        points8[6 * k + j].0 as i64,
                        points8[7 * k + j].0 as i64,
                    );
                }

                for depth in 0..log_k {
                    let h = 1 << depth;
                    let depth_off = depth * 2 * k;
                    for (pair_idx, dst) in work8[..k].chunks_exact_mut(2 * h).enumerate() {
                        let (u, v) = uv8[..4 * h].split_at_mut(2 * h);
                        u[..h].copy_from_slice(&dst[..h]);
                        u[h] = one_v;
                        u[h + 1..2 * h].fill(zero_v);
                        v[..h].copy_from_slice(&dst[h..2 * h]);
                        v[h] = one_v;
                        v[h + 1..2 * h].fill(zero_v);
                        fft512::<0>(u, t);
                        fft512::<0>(v, t);
                        for j in 0..2 * h {
                            dst[j] = mul_vec(u[j], v[j], r27, tab);
                        }
                        fft512::<1>(dst, t);
                        scatter_lanes8(&uv8[..4 * h], layers_all, per_block, depth_off + pair_idx * 4 * h);
                    }
                }

                expand512(&mut work8[..k]);
                lower(k, |d| work8[d] = _mm512_xor_si512(work8[d], one_v));
                work8[k] = one_v;
                work8[..=k].reverse();

                inv8[0] = one_v;
                inv8[1..2 * k].fill(zero_v);
                let mut m = 2;
                while m <= k {
                    let half = m / 2;
                    a8[..2 * m].fill(zero_v);
                    for i in 0..half {
                        let v = inv8[i];
                        a8[2 * i] = mul_vec(v, v, r27, tab);
                    }
                    b8[..m].copy_from_slice(&work8[..m]);
                    b8[m..2 * m].fill(zero_v);
                    convert512_false(&mut a8[..2 * m]);
                    fft512::<0>(&mut a8[..2 * m], t);
                    convert512_false(&mut b8[..2 * m]);
                    fft512::<0>(&mut b8[..2 * m], t);
                    for j in 0..2 * m {
                        a8[j] = mul_vec(a8[j], b8[j], r27, tab);
                    }
                    fft512::<1>(&mut a8[..2 * m], t);
                    expand512(&mut a8[..2 * m]);
                    inv8[..m].copy_from_slice(&a8[..m]);
                    m *= 2;
                }
                inv8[k..2 * k].fill(zero_v);
                convert512_false(&mut inv8[..2 * k]);
                fft512::<0>(&mut inv8[..2 * k], t);
                scatter_lanes8(&inv8[..2 * k], inv_all, 2 * k, 0);

                for b in 0..8 {
                    let inv_slice = &inv_all[b * 2 * k..(b + 1) * 2 * k];
                    let layers_slice = if per_block > 0 {
                        &layers_all[b * per_block..(b + 1) * per_block]
                    } else {
                        &[]
                    };
                    let out_rows = &mut rows_b[..k * width];
                    evaluate_packs(packs8, tail4, width, t, inv_slice, layers_slice, log_k, out_rows);
                    on_block(b, out_rows);
                }
            });
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub unsafe fn evaluate_packs(
        packs8: &[Vec<[u64; 8]>],
        tail4: &[(usize, usize, Vec<[u64; 4]>)],
        width: usize,
        t: &[F],
        inverse: &[F],
        layers_flat: &[F],
        log_k: usize,
        rows: &mut [F],
    ) {
        unsafe {
            let k = t.len() / 2;
            let r27 = _mm512_setzero_si512();
            let tab = table512();

            SCRATCH512.with(|cell| {
                let mut sa_vec = cell.borrow_mut();
                if sa_vec.len() < 2 * k {
                    sa_vec.resize(2 * k, _mm512_setzero_si512());
                }
                let scratch = &mut sa_vec[..2 * k];
                const TILE: usize = 1024;

                for (g, pack) in packs8.iter().enumerate() {
                    if 2 * k >= TILE {
                        for (t_idx, (dst_tile, src_tile)) in scratch
                            .chunks_exact_mut(TILE)
                            .zip(pack.chunks_exact(TILE))
                            .enumerate()
                        {
                            let off = t_idx * TILE;
                            let inv_tile = &inverse[off..off + TILE];
                            for j in 0..TILE {
                                let x = _mm512_loadu_si512(src_tile[j].as_ptr() as *const _);
                                dst_tile[j] = mul_c(x, inv_tile[j], r27, tab);
                            }
                            fft512_tile1(dst_tile, t, off, r27, tab);
                        }
                        fft512_top1(scratch, t, 10);
                    } else {
                        for j in 0..2 * k {
                            let x = _mm512_loadu_si512(pack[j].as_ptr() as *const _);
                            scratch[j] = mul_c(x, inverse[j], r27, tab);
                        }
                        fft512::<1>(scratch, t);
                    }
                    expand512(scratch);
                    let (data, tmp) = scratch.split_at_mut(k);
                    convert512(data);
                    if log_k > 0 {
                        descend512(data, tmp, layers_flat, 2 * k, t, log_k - 1, 0, r27, tab);
                    }
                    let base_col = 8 * g;
                    for (row, &y) in rows.chunks_exact_mut(width).zip(data.iter()) {
                        _mm512_storeu_si512(row.as_mut_ptr().add(base_col) as *mut _, y);
                    }
                }

                // Single-VPCLMULQDQ zero-shuffle 4-lane AVX-512 evaluator for <=4 tail columns!
                for (base_col, active_cols, pack4) in tail4 {
                    for j in 0..2 * k {
                        let p = &pack4[j];
                        let x = _mm512_setr_epi64(p[0] as i64, 0, p[1] as i64, 0, p[2] as i64, 0, p[3] as i64, 0);
                        scratch[j] = mul_half_c(x, inverse[j], tab);
                    }
                    fft512_half::<1>(scratch, t);
                    expand512(scratch);
                    let (data, tmp) = scratch.split_at_mut(k);
                    convert512(data);
                    if log_k > 0 {
                        descend512_half(data, tmp, layers_flat, 2 * k, t, log_k - 1, 0, tab);
                    }
                    for (row, &y) in rows.chunks_exact_mut(width).zip(data.iter()) {
                        let arr: [u64; 8] = std::mem::transmute(y);
                        for c in 0..*active_cols {
                            row[*base_col + c] = F(arr[2 * c]);
                        }
                    }
                }
            });
        }
    }
}

// Four columns share a product tree. Specialize at compile time so
// feature dispatch remains outside the butterfly loops.
#[cfg(target_arch = "x86_64")]
macro_rules! packed_crt {
    ($name:ident, $features:literal, $wide:literal) => {
mod $name {
    use super::{F, lower};
    use std::arch::x86_64::*;
    type V = __m256i;

    #[inline(always)]
    unsafe fn mul(x: V, c: F) -> V {
        unsafe {
            let y = _mm256_set1_epi64x(c.0 as i64);
            let (a, b) = if $wide {
                (_mm256_clmulepi64_epi128::<0>(x, y), _mm256_clmulepi64_epi128::<1>(x, y))
            } else {
                // AVX2 predates VPCLMULQDQ. Form the same two products in
                // each 128-bit half and retain four lanes for the entire FFT.
                let l = _mm256_castsi256_si128(x);
                let h = _mm256_extracti128_si256::<1>(x);
                let c = _mm256_castsi256_si128(y);
                (_mm256_set_m128i(_mm_clmulepi64_si128::<0>(h, c), _mm_clmulepi64_si128::<0>(l, c)),
                 _mm256_set_m128i(_mm_clmulepi64_si128::<1>(h, c), _mm_clmulepi64_si128::<1>(l, c)))
            };
            let lo = _mm256_unpacklo_epi64(a, b);
            let hi = _mm256_unpackhi_epi64(a, b);
            let s1 = _mm256_slli_epi64::<1>(hi);
            let s3 = _mm256_slli_epi64::<3>(hi);
            let s4 = _mm256_slli_epi64::<4>(hi);
            let table = _mm256_setr_epi8(
                0, 27, 45, 54, 90, 65, 119, 108, -81, -76, -126, -103, -11, -18, -40, -61,
                0, 27, 45, 54, 90, 65, 119, 108, -81, -76, -126, -103, -11, -18, -40, -61,
            );
            let ov = _mm256_shuffle_epi8(table, _mm256_srli_epi64::<60>(hi));
            _mm256_xor_si256(
                _mm256_xor_si256(_mm256_xor_si256(lo, hi), _mm256_xor_si256(s1, s3)),
                _mm256_xor_si256(s4, ov),
            )
        }
    }

    #[inline(always)]
    unsafe fn fft<const OP: usize>(a: &mut [V], t: &[F]) {
        unsafe {
            let mut h = if OP == 3 { a.len() / 2 } else { 1 };
            while h > 0 && h < a.len() {
                // The first butterfly group always has twiddle zero.
                let (lo, hi) = a[..2 * h].split_at_mut(h);
                for (x, y) in lo.iter_mut().zip(hi) {
                    if OP == 1 {
                        *y = _mm256_xor_si256(*y, *x);
                    } else {
                        *x = _mm256_xor_si256(*x, *y);
                    }
                }
                for (i, pair) in a.chunks_exact_mut(2 * h).enumerate().skip(1) {
                    let c = t[2 * i];
                    let (l, r) = pair.split_at_mut(h);
                    for (x, y) in l.iter_mut().zip(r) {
                        if OP == 1 {
                            *y = _mm256_xor_si256(*y, *x);
                            *x = _mm256_xor_si256(*x, mul(*y, c));
                        } else if OP == 2 {
                            *x = _mm256_xor_si256(*x, *y);
                            *y = _mm256_xor_si256(*y, mul(*x, c));
                        } else {
                            *y = _mm256_xor_si256(*y, mul(*x, c));
                            *x = _mm256_xor_si256(*x, *y);
                        }
                    }
                }
                h = if OP == 3 { h / 2 } else { h * 2 };
            }
        }
    }

    std::thread_local! {
        static SCRATCH256: std::cell::RefCell<Vec<V>> = const { std::cell::RefCell::new(Vec::new()) };
    }

    #[target_feature(enable = $features)]
    unsafe fn expand256(a: &mut [V]) {
        unsafe {
            let n = a.len();
            if n <= 1024 {
                let mut h = 2;
                while h < n {
                    for chunk in a.chunks_exact_mut(2 * h) {
                        for i in 0..h {
                            let v = chunk[i + h];
                            lower(h, |d| chunk[i + d] = _mm256_xor_si256(chunk[i + d], v));
                        }
                    }
                    h *= 2;
                }
                return;
            }
            let h = n / 2;
            expand256(&mut a[..h]);
            expand256(&mut a[h..]);
            if h.ilog2() > 0 {
                for i in 0..h {
                    let v = a[i + h];
                    lower(h, |d| a[i + d] = _mm256_xor_si256(a[i + d], v));
                }
            }
        }
    }

    #[target_feature(enable = $features)]
    unsafe fn convert256(a: &mut [V]) {
        unsafe {
            let n = a.len();
            if n <= 1024 {
                let mut h = n / 2;
                while h >= 2 {
                    for chunk in a.chunks_exact_mut(2 * h) {
                        for i in (0..h).rev() {
                            let mut acc = chunk[i + h];
                            lower(h, |d| acc = _mm256_xor_si256(acc, chunk[i + d]));
                            chunk[i + h] = acc;
                        }
                    }
                    h /= 2;
                }
                return;
            }
            let h = n / 2;
            if h.ilog2() > 0 {
                for i in (0..h).rev() {
                    let mut acc = a[i + h];
                    lower(h, |d| acc = _mm256_xor_si256(acc, a[i + d]));
                    a[i + h] = acc;
                }
            }
            convert256(&mut a[..h]);
            convert256(&mut a[h..]);
        }
    }

    #[target_feature(enable = $features)]
    unsafe fn descend256(
        data: &mut [V],
        tmp: &mut [V],
        layers_flat: &[F],
        layer_stride: usize,
        t: &[F],
        depth: usize,
        offset: usize,
    ) {
        unsafe {
            let n = data.len();
            if n <= 1024 {
                for d in (0..=depth).rev() {
                    let h = 1 << d;
                    let layer_slice = &layers_flat[d * layer_stride + 2 * offset..][..2 * n];
                    if h == 1 {
                        for (x, pair) in data.chunks_exact_mut(2).zip(layer_slice.chunks_exact(4)) {
                            let (a, b) = (x[0], x[1]);
                            x[0] = _mm256_xor_si256(b, mul(a, pair[2]));
                            x[1] = _mm256_xor_si256(b, mul(a, pair[0]));
                        }
                        continue;
                    }
                    if h == 2 {
                        for (x, pair) in data.chunks_exact_mut(4).zip(layer_slice.chunks_exact(8)) {
                            let (a, b, c, d0) = (x[0], x[1], x[2], x[3]);
                            for (dst, src) in [(0, 4), (2, 0)] {
                                let p = pair[src];
                                let pq = pair[src + 1];
                                let q = p + pq;
                                x[dst] = _mm256_xor_si256(c, _mm256_xor_si256(mul(a, p), mul(b, q)));
                                x[dst + 1] = _mm256_xor_si256(d0, _mm256_xor_si256(mul(b, pq), mul(c, q)));
                            }
                        }
                        continue;
                    }
                    for (x, pair) in data.chunks_exact_mut(2 * h).zip(layer_slice.chunks_exact(4 * h)) {
                        let (u, v) = pair.split_at(2 * h);
                        fft::<3>(x, t);
                        for j in 0..2 * h {
                            tmp[j] = mul(x[j], u[j]);
                            x[j] = mul(x[j], v[j]);
                        }
                        fft::<2>(x, t);
                        fft::<2>(&mut tmp[..2 * h], t);
                        x[h..].copy_from_slice(&tmp[..h]);
                    }
                }
                return;
            }
            let h = 1 << depth;
            let pair = &layers_flat[depth * layer_stride + 2 * offset..][..4 * h];
            let (u, v) = pair.split_at(2 * h);
            fft::<3>(data, t);
            for j in 0..2 * h {
                tmp[j] = mul(data[j], u[j]);
                data[j] = mul(data[j], v[j]);
            }
            fft::<2>(data, t);
            fft::<2>(&mut tmp[..2 * h], t);
            data[h..].copy_from_slice(&tmp[..h]);
            descend256(&mut data[..h], tmp, layers_flat, layer_stride, t, depth - 1, offset);
            descend256(&mut data[h..], tmp, layers_flat, layer_stride, t, depth - 1, offset + h);
        }
    }

    // SAFETY: caller checks both features. All vector storage is owned and
    // aligned. Scalar row writes copy only the active lanes in the last pack.
    #[target_feature(enable = $features)]
    pub unsafe fn evaluate_packs(
        packs4: &[(usize, usize, Vec<[u64; 4]>)],
        width: usize,
        t: &[F],
        inverse: &[F],
        layers_flat: &[F],
        log_k: usize,
        rows: &mut [F],
    ) {
        unsafe {
            if packs4.is_empty() {
                return;
            }
            let k = t.len() / 2;
            SCRATCH256.with(|cell| {
                let mut scratch_vec = cell.borrow_mut();
                if scratch_vec.len() < 2 * k {
                    scratch_vec.resize(2 * k, _mm256_setzero_si256());
                }
                let scratch = &mut scratch_vec[..2 * k];
                for (base_col, active_cols, pack) in packs4 {
                    for j in 0..2 * k {
                        let x = _mm256_loadu_si256(pack[j].as_ptr() as *const _);
                        scratch[j] = mul(x, inverse[j]);
                    }
                    fft::<1>(scratch, t);
                    expand256(scratch);
                    let (data, tmp) = scratch.split_at_mut(k);
                    convert256(data);
                    if log_k > 0 {
                        descend256(data, tmp, layers_flat, 2 * k, t, log_k - 1, 0);
                    }
                    if *active_cols == 4 {
                        for (row, &y) in rows.chunks_exact_mut(width).zip(data.iter()) {
                            _mm256_storeu_si256(row.as_mut_ptr().add(*base_col) as *mut _, y);
                        }
                    } else {
                        for (row, &y) in rows.chunks_exact_mut(width).zip(data.iter()) {
                            let a: [u64; 4] = std::mem::transmute(y);
                            for j in 0..*active_cols {
                                row[*base_col + j] = F(a[j]);
                            }
                        }
                    }
                }
            });
        }
    }
}

    };
}
#[cfg(target_arch = "x86_64")]
packed_crt!(packed, "avx2,vpclmulqdq", true);
#[cfg(target_arch = "x86_64")]
packed_crt!(packed_avx2, "avx2,pclmulqdq", false);

    std::thread_local! {
        static BLOCK_BUF: std::cell::RefCell<(Vec<F>, Vec<F>)> = const { std::cell::RefCell::new((Vec::new(), Vec::new())) };
    }

    pub fn shrink_scratch() {
        BLOCK_BUF.with(|cell| *cell.borrow_mut() = (Vec::new(), Vec::new()));
        RECIP_BUF.with(|cell| *cell.borrow_mut() = (Vec::new(), Vec::new()));
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
        packed512::shrink_tree8_scratch();
    }

    #[allow(dead_code)]
    pub struct Prepared {
        width: usize,
        twiddles: Vec<F>,
        columns: Vec<Vec<F>>,
        packs8: Vec<Vec<[u64; 8]>>,
        tail4_for_512: Vec<(usize, usize, Vec<[u64; 4]>)>,
        packs4_all: Vec<(usize, usize, Vec<[u64; 4]>)>,
    }
    impl Prepared {
        pub fn new(columns: &[Vec<F>]) -> Self {
            let k = columns[0].len();
            assert!(k.is_power_of_two() && k <= 65536);
            let t = cantor(2 * k);
            // Preserve the leaf stride while omitting trailing zero polynomials.
            // In the sparse terminal layout this removes eight of 32 columns.
            let width = columns.len();
            assert!(columns.iter().all(|c| c.len() == k));
            let live = columns.iter().rposition(|c| c.iter().any(|&v| v != ZERO))
                .map_or(0, |i| i + 1);
            let cols = parallel::map_collect(live, |i| {
                let mut a = columns[i].clone();
                #[cfg(not(feature = "monomial"))]
                monomial(&mut a);
                a.reverse();
                a.resize(2 * k, ZERO);
                spectrum(&mut a, &t);
                a
            });
            let mut packs8 = Vec::new();
            let mut tail4_for_512 = Vec::new();
            let mut col_off = 0;
            for chunk in cols.chunks(8) {
                if chunk.len() == 8 || chunk.len() > 4 {
                    let mut pack = vec![[0u64; 8]; 2 * k];
                    for (lane, col) in chunk.iter().enumerate() {
                        for j in 0..2 * k {
                            pack[j][lane] = col[j].0;
                        }
                    }
                    if chunk.len() == 8 {
                        packs8.push(pack);
                    } else {
                        // Split >4 tail into one 4-pack + one <=4-pack in AVX2 so active_cols is respected!
                        let (lo, hi) = chunk.split_at(4);
                        let mut p_lo = vec![[0u64; 4]; 2 * k];
                        for (lane, col) in lo.iter().enumerate() {
                            for j in 0..2 * k {
                                p_lo[j][lane] = col[j].0;
                            }
                        }
                        tail4_for_512.push((col_off, 4, p_lo));
                        let mut p_hi = vec![[0u64; 4]; 2 * k];
                        for (lane, col) in hi.iter().enumerate() {
                            for j in 0..2 * k {
                                p_hi[j][lane] = col[j].0;
                            }
                        }
                        tail4_for_512.push((col_off + 4, hi.len(), p_hi));
                    }
                } else {
                    let mut p4 = vec![[0u64; 4]; 2 * k];
                    for (lane, col) in chunk.iter().enumerate() {
                        for j in 0..2 * k {
                            p4[j][lane] = col[j].0;
                        }
                    }
                    tail4_for_512.push((col_off, chunk.len(), p4));
                }
                col_off += chunk.len();
            }
            let mut packs4_all = Vec::new();
            for (g, chunk) in cols.chunks(4).enumerate() {
                let mut p4 = vec![[0u64; 4]; 2 * k];
                for (lane, col) in chunk.iter().enumerate() {
                    for j in 0..2 * k {
                        p4[j][lane] = col[j].0;
                    }
                }
                packs4_all.push((4 * g, chunk.len(), p4));
            }
            Self {
                twiddles: t,
                width,
                columns: cols,
                packs8,
                tail4_for_512,
                packs4_all,
            }
        }

        /// The product tree needs no differences of points as divisors.
        /// Repeated points and zero are valid and preserve their row indices.
        pub fn block(&self, points: &[F], rows: &mut [F]) {
            let k = points.len();
            let log_k = k.trailing_zeros() as usize;
            let t = &self.twiddles;
            assert_eq!(2 * k, t.len());
            let width = self.width;
            assert_eq!(rows.len(), k * width);
            if self.columns.len() < width {
                rows.fill(ZERO);
            }
            #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
            let use_avx512 = !cfg!(test) || std::env::var_os("BALANCED_SCALAR").is_none();

            BLOCK_BUF.with(|cell| {
                let mut bufs = cell.borrow_mut();
                let (work_buf, layers_buf) = &mut *bufs;
                work_buf.clear();
                work_buf.extend_from_slice(points);
                let needed_layers = log_k * 2 * k;
                if layers_buf.len() < needed_layers {
                    layers_buf.resize(needed_layers, ZERO);
                }
                let layers_flat = &mut layers_buf[..needed_layers];

                let mut depth = 0;
                let mut h = 1;
                while h < k {
                    let layer = &mut layers_flat[depth * 2 * k..(depth + 1) * 2 * k];
                    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
                    if use_avx512 && 2 * h >= 8 {
                        for (dst, pair) in work_buf[..k]
                            .chunks_exact_mut(2 * h)
                            .zip(layer.chunks_exact_mut(4 * h))
                        {
                            let (u, v) = pair.split_at_mut(2 * h);
                            u[..h].copy_from_slice(&dst[..h]);
                            u[h] = ONE;
                            u[h + 1..].fill(ZERO);
                            v[..h].copy_from_slice(&dst[h..]);
                            v[h] = ONE;
                            v[h + 1..].fill(ZERO);
                            unsafe {
                                packed512::fft_horizontal::<true>(u, t);
                                packed512::fft_horizontal::<true>(v, t);
                                packed512::mul_slices(dst, u, v);
                                packed512::fft_horizontal::<false>(dst, t);
                            }
                        }
                        depth += 1;
                        h *= 2;
                        continue;
                    }
                    for (dst, pair) in work_buf[..k]
                        .chunks_exact_mut(2 * h)
                        .zip(layer.chunks_exact_mut(4 * h))
                    {
                        let (u, v) = pair.split_at_mut(2 * h);
                        u[..h].copy_from_slice(&dst[..h]);
                        u[h] = ONE;
                        u[h + 1..].fill(ZERO);
                        v[..h].copy_from_slice(&dst[h..]);
                        v[h] = ONE;
                        v[h + 1..].fill(ZERO);
                        fft::<EVAL>(u, t);
                        fft::<EVAL>(v, t);
                        for j in 0..2 * h {
                            dst[j] = u[j] * v[j];
                        }
                        fft::<INTERP>(dst, t);
                    }
                    depth += 1;
                    h *= 2;
                }
                expand(&mut work_buf[..k]);
                lower(k, |d| work_buf[d] += ONE);
                work_buf.push(ONE);
                work_buf.reverse();
                let mut inverse = reciprocal(&work_buf[..k], t);
                inverse.resize(2 * k, ZERO);
                spectrum(&mut inverse, t);

                #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
                if use_avx512 {
                    unsafe {
                        packed512::evaluate_packs(&self.packs8, &self.tail4_for_512, width, t, &inverse, layers_flat, log_k, rows);
                    }
                    return;
                }
                #[cfg(target_arch = "x86_64")]
                if (!cfg!(test) || std::env::var_os("BALANCED_SCALAR").is_none())
                    && std::is_x86_feature_detected!("avx2")
                    && std::is_x86_feature_detected!("pclmulqdq")
                {
                    // SAFETY: both variants require AVX2 and the selected
                    // carry-less multiplication instruction is available.
                    unsafe {
                        if std::is_x86_feature_detected!("vpclmulqdq") {
                            packed::evaluate_packs(&self.packs4_all, width, t, &inverse, layers_flat, log_k, rows);
                            #[cfg(test)]
                            {
                                let mut alt = vec![ZERO; rows.len()];
                                packed_avx2::evaluate_packs(&self.packs4_all, width, t, &inverse, layers_flat, log_k, &mut alt);
                                assert_eq!(rows, alt.as_slice());
                            }
                        } else {
                            packed_avx2::evaluate_packs(&self.packs4_all, width, t, &inverse, layers_flat, log_k, rows);
                        }
                    }
                    return;
                }
                let mut scratch = vec![ZERO; 2 * k];
                for (col, prepared) in self.columns.iter().enumerate() {
                    for j in 0..2 * k {
                        scratch[j] = prepared[j] * inverse[j];
                    }
                    invert(&mut scratch, t);
                    let (data, tmp) = scratch.split_at_mut(k);
                    convert::<true>(data);
                    for d in (0..log_k).rev() {
                        let hh = 1 << d;
                        let layer = &layers_flat[d * 2 * k..(d + 1) * 2 * k];
                        for (x, pair) in data.chunks_exact_mut(2 * hh).zip(layer.chunks_exact(4 * hh)) {
                            let (u, v) = pair.split_at(2 * hh);
                            fft::<INTERP_T>(x, t);
                            for j in 0..2 * hh {
                                tmp[j] = x[j] * u[j];
                                x[j] = x[j] * v[j];
                            }
                            fft::<EVAL_T>(x, t);
                            fft::<EVAL_T>(&mut tmp[..2 * hh], t);
                            x[hh..].copy_from_slice(&tmp[..hh]);
                        }
                    }
                    for (row, &y) in rows.chunks_exact_mut(width).zip(data.iter()) {
                        row[col] = y;
                    }
                }
            });
        }

        pub fn blocks8(&self, points8: &[F], mut on_block: impl FnMut(usize, &[F])) {
            let k = self.twiddles.len() / 2;
            let width = self.width;
            assert_eq!(points8.len(), 8 * k);
            #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
            if !cfg!(test) || std::env::var_os("BALANCED_SCALAR").is_none() {
                unsafe {
                    packed512::evaluate_blocks8(
                        &self.packs8,
                        &self.tail4_for_512,
                        width,
                        &self.twiddles,
                        points8,
                        &mut on_block,
                    );
                }
                return;
            }
            let mut rows = vec![ZERO; k * width];
            for b in 0..8 {
                self.block(&points8[b * k..(b + 1) * k], &mut rows);
                on_block(b, &rows);
            }
        }
    }

    #[cfg(test)]
    fn check_block(log: usize) {
        #[cfg(not(feature = "monomial"))]
        use super::super::{K, Subspace, novel_basis};
        let k = 1 << log;
        let rand = |i: usize| F((i as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15));
        let cols: Vec<Vec<F>> = (0..3)
            .map(|j| (0..k).map(|i| rand(i + j * k)).collect())
            .collect();
        let mut points: Vec<_> = (0..k).map(|i| rand(4 * k + i)).collect();
        points[0] = ZERO;
        points[1] = ONE;
        points[k - 1] = points[2];
        let mut rows = vec![ZERO; 3 * k];
        let prepared = Prepared::new(&cols);
        prepared.block(&points, &mut rows);
        #[cfg(not(feature = "monomial"))]
        let sp = Subspace::new(log);
        for i in 0..k {
            if k > 256 && i > 4 && i % 2039 != 0 && i < k - 2 {
                continue;
            }
            #[cfg(not(feature = "monomial"))]
            let xs = novel_basis(&sp.at(K(points[i].0)), k);
            for j in 0..cols.len() {
                #[cfg(not(feature = "monomial"))]
                let want = cols[j]
                    .iter()
                    .zip(&xs)
                    .fold(ZERO, |a, (&v, x)| a + v * F(x.0));
                #[cfg(feature = "monomial")]
                let want = cols[j].iter().rev().fold(ZERO, |a, &v| a * points[i] + v);
                assert_eq!(rows[3 * i + j], want, "k={k} row={i} col={j}");
            }
        }
    }
    #[test]
    fn balanced_crt_zero_suffix() {
        let k = 64;
        let points = vec![ONE; 8 * k];
        for live in [32, 28, 24, 22, 0, 1, 31] {
            let mut cols = vec![vec![ZERO; k]; 32];
            for col in &mut cols[..live] {
                col[0] = ONE;
            }
            let prep = Prepared::new(&cols);
            let mut expected = [ZERO; 32];
            expected[..live].fill(ONE);
            let check = |rows: &[F]| {
                assert_eq!(rows.len(), 32 * k);
                assert!(rows.chunks_exact(32).all(|row| row == expected));
            };
            let mut rows = vec![ONE; 32 * k];
            prep.block(&points[..k], &mut rows);
            check(&rows);
            prep.blocks8(&points, |_, rows| check(rows));
        }
    }

    #[test]
    fn balanced_crt() {
        for j in 2..=8 {
            check_block(j);
        }
        let k = 64usize;
        let rand = |i: usize| F((i as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15));
        let cols: Vec<Vec<F>> = (0..10)
            .map(|j| (0..k).map(|i| rand(i + j * k)).collect())
            .collect();
        let points8: Vec<F> = (0..8 * k).map(|i| rand(99 * k + i)).collect();
        let prepared = Prepared::new(&cols);
        let mut ref_rows = vec![ZERO; 8 * k * 10];
        for b in 0..8 {
            prepared.block(&points8[b * k..(b + 1) * k], &mut ref_rows[b * k * 10..(b + 1) * k * 10]);
        }
        let mut got_rows = vec![ZERO; 8 * k * 10];
        prepared.blocks8(&points8, |b, out| {
            got_rows[b * k * 10..(b + 1) * k * 10].copy_from_slice(out);
        });
        assert_eq!(got_rows, ref_rows, "blocks8 8-way vertical subproduct tree mismatch");
    }
    #[test]
    #[ignore = "full-size CRT product trees"]
    fn balanced_crt_large() {
        for j in [11, 12, 16] {
            check_block(j);
        }
    }
}
