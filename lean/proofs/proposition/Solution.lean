import Mathlib
import Target
import LevProof.Gap

theorem wishpool_solution : wishpool_target_prop := by
  intro n r h hr
  unfold levBadTuples
  exact ⟨LevProof.gap_first n r h hr, LevProof.gap_second n r h hr⟩
