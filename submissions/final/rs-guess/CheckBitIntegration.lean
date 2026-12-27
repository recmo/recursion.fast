import BitWire
import SharedAcceptance
import SharedPipeline

/- Targeted development check. The three roots must come from the same
   bit-packed dependency graph. This file is outside the scored package. -/
open Packed674.Columns14

#print axioms BitLabels.wire_iff
#print axioms BitLabels.project_expand
#print axioms SharedEntry.query_bound
#print axioms SharedEntry.terminal_accepted
#print axioms SharedReader.accepted_draws
#print axioms Tagged.trial_computes
#print axioms Tagged.trial_terminal_size
#print axioms Tagged.trial_program_words
#print axioms Tagged.trial_program_size
