"""Model secure opening work separately from the fixed terminal computation."""
from fast_schedule import NEW, SCHEDULE
from fast_schedule18 import prices
from first_eligible import layer
from nine_pmf import work_law

# #1043, calibration.service.threads_8.calls_per_s, 64-byte queries.
RATE = 19_076_155


def forecast(draws):
    if draws == 11:
        import revive
        tickets, schedule, expected_size = revive.NEW, revive.SCHEDULE, 19520
    elif draws == 12:
        import fallback12
        tickets, schedule, expected_size = fallback12.NEW, fallback12.SCHEDULE, 19776
    else:
        tickets = NEW if draws == 17 else prices(False)
        schedule = ((*SCHEDULE[0][:3], draws), *SCHEDULE[1:])
        expected_size = (20984 if draws == 17 else 21240) - 1208
    for i, (n, _, _, q) in enumerate(schedule):
        expected_size += layer(i, n, q)
    # fs6::transcript chooses 2^16-query windows for these three thresholds.
    assert all(t * (1 << 18) < 1 << 64 for t in tickets)
    mean, tail, percentile = work_law((0, 0, 0), batch=1 << 16,
                                     tickets=[t / 2**64 for t in tickets])
    print("/".join(str(row[-1]) for row in schedule), f"mean bytes {float(expected_size):.2f}")
    for name, calls in [('mean', mean), ('p95', percentile(.95)), ('p99', percentile(.99))]:
        print(f"  {name} {calls:,.0f} calls  {calls / RATE:.3f}s search only")
    for fixed in (8, 10, 12, 14, 16):
        print(f"  {fixed}s fixed  {tail((20 - fixed) * RATE):.3%} over 20s")


if __name__ == '__main__':
    for count in (11, 12, 17, 18):
        forecast(count)
