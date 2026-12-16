import Target
import PackingLower
import DominantLimits

open Filter Topology

theorem wishpool_solution : wishpool_target_prop := by
  intro r hr
  have t := CoordinateCube.pure_limit_of_mixed (q := 2) (r := r) (by decide)
    (by omega) (CoordinatePacking.mixed_lower (by decide) (by omega))
  have l := t.const_mul 2
  have v : 2 * CoordinateCube.score 2 r = (r:ℝ)/2^(r-1) := by
    unfold CoordinateCube.score
    norm_num only [Nat.cast_ofNat]
    have eq : (2:ℝ)^r = 2^(r-1)*2 := by
      nth_rw 1 [show r = r-1+1 by omega]
      rw [pow_succ]
    rw [eq]
    ring
  rw [v] at l
  apply l.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  have eq : (2:ℝ)^d = 2^(d-1)*2 := by
    nth_rw 1 [show d = d-1+1 by omega]
    rw [pow_succ]
  norm_num only [Nat.cast_ofNat]
  rw [gkwN,eq]
  ring
