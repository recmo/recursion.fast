import LoweredTime
import PrivateSolution

open RecursionFast
set_option maxRecDepth 8192

theorem verifier_eq : timingEntry.V = Challenge.submission.V := by
  unfold timingEntry Challenge.submission
  rw [Packed674.Columns14.PrivateEntry.loweredDispatch_eq, Packed674.Columns14.PrivateEntry.quickDispatch_eq]

/-- Substitute only the compiled verifier. All claims, extraction and
    resource bounds come from the checked private submission. -/
def loweredSubmission : Submission :=
  { Challenge.submission with V := timingEntry.V }

theorem loweredCertified : CertificateR Challenge.declared loweredSubmission := by
  unfold loweredSubmission
  rw [verifier_eq]
  exact Challenge.certified

theorem timing_acc_eq : timingEntry.accF = Challenge.submission.accF := by
  funext vk c p
  have hq : timingEntry.qV = Challenge.submission.qV := by
    exact Eq.trans (show timingEntry.qV = 16384 from rfl) (show 16384 = Challenge.submission.qV from rfl)
  unfold Submission.accF
  rw [hq, verifier_eq]

theorem timing_check_eq : RFBadge.check timingEntry = RFBadge.check Challenge.submission := by
  funext vk c bytes
  unfold RFBadge.check
  rw [timing_acc_eq]

#print axioms timing_check_eq
#print axioms loweredCertified
