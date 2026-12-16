import DimensionScores

namespace CoordinateCube

open Set Finset Filter Topology
open scoped Classical BigOperators

theorem upper_of_scores {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) {D : Set ℕ}
    {β : ℝ} (hi : ∀ r ∈ D, score q r ≤ β) :
    gkwF q d D ≤ Real.exp (β*(q:ℝ)^d*Real.log d+(1+Real.log 2)*(q:ℝ)^d) := by
  let S := gkwPartitions q d D (Set.univ : Set (Point q d))
  let N := (q:ℝ)^d
  apply count_of_code hq hd S (β*N) (Set.Subset.rfl)
  intro P hp
  let dim (B : NonemptyParts P) : ℕ := Classical.choose (hp.1 B.1 B.2.1)
  have hd (B : NonemptyParts P) : dim B ∈ D ∧ gkwCube B.1 (dim B) :=
    Classical.choose_spec (hp.1 B.1 B.2.1)
  rw [records_card hq hp dim (fun B => (hd B).2),Nat.cast_sum]
  have n : ∑ B : NonemptyParts P, (B.1.ncard:ℝ) = N := by
    have e := sum_of_parts hp
    change (Set.univ : Set (Point q d)).ncard = _ at e
    rw [Set.ncard_univ,Nat.card_fun,Nat.card_fin,Nat.card_fin] at e
    unfold N
    exact_mod_cast e.symm
  rw [← n,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro B _
  rw [cube_card (hd B).2,Nat.cast_pow]
  apply (div_le_iff₀ (by positivity : 0 < (q:ℝ)^dim B)).mp
  exact hi _ (hd B).1


end CoordinateCube
