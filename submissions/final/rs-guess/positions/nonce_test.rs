use super::*;

// Exercise the actual nonce search on independent, reproducible challenge states.
// No signing key, service, or saved transcript is required.
#[test]
fn priced_search() {
    parallel::init();
    let o = oracle::Local::keyed(&[0x35; 32]);
    let mut search = Search::default();
    for i in 0..3 {
        let state = [0x73 + i as u8; 32];
        let t = LEVELS[i].query_t;
        let (first, digest, _) = fs6::transcript::least_nonce_t(&o, &state, t);
        let bytes = |pos: &[usize]| path(i, pos).iter().map(|&u| width(i, u)).sum::<usize>().div_ceil(8);
        let initial = bytes(&positions(&o, i, digest).0);
        let before = (search.work, search.prefix);
        let start = Instant::now();
        let (nonce, pos, last) = search.choose(&o, i, state, 0);
        let elapsed = start.elapsed();
        let trials = search.work - before.0;
        assert!(first <= nonce && nonce < trials && trials <= 1u64 << QUERY_BITS[i]);
        assert_eq!((trials - first - 1) % WINDOW, 0);
        assert!(bytes(&pos) <= initial);
        assert_eq!(search.prefix - before.1, bytes(&pos));
        let answer = o.ask(&[&state[..], &nonce.to_le_bytes()].concat());
        assert!(codec::pow_ok_t(&answer, t));
        assert_eq!(positions(&o, i, answer), (pos, last));
        // Exhausting the optional budget must retain the first valid ticket.
        let mut capped = Search::default();
        assert_eq!(capped.choose(&o, i, state, 26 * WINDOW).0, first);
        assert_eq!(capped.work, first + 1);
        assert_eq!(capped.prefix, initial);
        eprintln!("level {i} trials {trials} elapsed {elapsed:?} first bytes {initial}");
    }
}
