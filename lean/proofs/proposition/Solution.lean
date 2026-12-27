import Target
import Comparison

open QutritNeg

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hle := h (1/2) 0 (9/50) (9/50)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (complexMatrix rho) ((targetPSD_iff _).mpr rhoPSD) rho_trace_complex rho_left rho_right
  change negativity (complexMatrix rho) ≤ negativity (candidate (1/2) 0 (9/50) (9/50)) at hle
  rw [candidate_eq] at hle
  exact (not_le_of_gt (show (13/54 : ℝ) < 32/125 by norm_num))
    ((rho_bound.trans hle).trans sigma_bound)
