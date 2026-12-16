import Anchors

namespace CoordinateCube

open Set Finset
open scoped Classical BigOperators

variable {q d : ℕ}

theorem records_card (hq : 2 ≤ q) {P : Parts q d} {D : Set ℕ} {A : Set (Point q d)}
    (valid : P ∈ gkwPartitions q d D A)
    (dim : (B : NonemptyParts P) → ℕ)
    (hcube : ∀ B, gkwCube B.1 (dim B)) :
    (records P).card = ∑ B, dim B := by
  let f (B : NonemptyParts P) :
      Finset (Point q d × Fin d) :=
    (freeCoordinates B.1 (anchor B.1 B.2.2)).map
      ⟨fun i => (anchor B.1 B.2.2,i),fun _ _ h => congrArg Prod.snd h⟩
  have dis : (↑(Finset.univ : Finset (NonemptyParts P)) : Set (NonemptyParts P)).PairwiseDisjoint f := by
    intro B _ C _ ne
    apply Finset.disjoint_left.mpr
    intro uv hb hc
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hb
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hc
    change (anchor B.1 B.2.2,i) = uv at hi
    change (anchor C.1 C.2.2,j) = uv at hj
    exact ne (Subtype.ext (anchor_injective valid.2.1 B.2.1 C.2.1 (congrArg Prod.fst (hi.trans hj.symm))))
  change (Finset.univ.biUnion f).card = _
  rw [Finset.card_biUnion dis]
  apply Finset.sum_congr rfl
  intro B _
  unfold f
  rw [Finset.card_map]
  exact (recover_face hq (hcube B) (anchor_mem B.1 B.2.2)).2

theorem sum_of_parts {P : Parts q d} {D : Set ℕ} {A : Set (Point q d)}
    (valid : P ∈ gkwPartitions q d D A) :
    A.ncard = ∑ B : NonemptyParts P, B.1.ncard := by
  let f (B : NonemptyParts P) := (Set.toFinite B.1).toFinset
  have dis : (↑(Finset.univ : Finset (NonemptyParts P)) : Set (NonemptyParts P)).PairwiseDisjoint f := by
    intro B _ C _ ne
    apply Finset.disjoint_left.mpr
    intro v hb hc
    exact Set.disjoint_left.mp (valid.2.1 B.2.1 C.2.1 (fun h => ne (Subtype.ext h)))
      (by simpa [f] using hb) (by simpa [f] using hc)
  have union : (↑(Finset.univ.biUnion f) : Set (Point q d)) = A := by
    ext v
    simp only [Finset.mem_coe,Finset.mem_biUnion,f,Finset.mem_univ,true_and,Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨B,hB⟩
      exact valid.2.2 ▸ Set.mem_sUnion_of_mem hB B.2.1
    · intro hv
      obtain ⟨B,hB,h⟩ := Set.mem_sUnion.mp (valid.2.2.symm ▸ hv)
      exact ⟨⟨B,hB,⟨v,h⟩⟩,h⟩
  rw [← union,Set.ncard_coe_finset,Finset.card_biUnion dis]
  exact Finset.sum_congr rfl (fun B _ => (Set.ncard_eq_toFinset_card B.1).symm)


end CoordinateCube
