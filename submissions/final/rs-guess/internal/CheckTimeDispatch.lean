import TimeDispatch
import PrivateSolution

open RecursionFast
set_option maxRecDepth 8192

theorem timing_acc_eq : timingEntry.accF = Challenge.submission.accF := by
  funext vk c p
  have hq : timingEntry.qV = Challenge.submission.qV := by
    exact Eq.trans (show timingEntry.qV = 16384 from rfl) (show 16384 = Challenge.submission.qV from rfl)
  have hv : timingEntry.V = Challenge.submission.V := rfl
  unfold Submission.accF
  rw [hq, hv]

theorem timing_check_eq : RFBadge.check timingEntry = RFBadge.check Challenge.submission := by
  funext vk c bytes
  unfold RFBadge.check
  rw [timing_acc_eq]

#print axioms timing_check_eq
