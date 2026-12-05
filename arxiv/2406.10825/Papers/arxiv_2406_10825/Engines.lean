module

public import Papers.arxiv_2406_10825.Defs

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Subspace-Complement and Subgroup-Scaled Parameter Engines for `arXiv:2406.10825`

Provides constructive parameter, weight-distribution, projectivity, and geometric subspace
realization engines for `main.tex` built on
`PaperLib.InformationTheory.Coding.SubspaceComplement`.

## Main declarations

* `Papers.arxiv_2406_10825.isSpanning_pointMultiset_nsmul_iff`,
  `Papers.arxiv_2406_10825.div_sub_one_eq_qarySimplexLength_sub`.
* `Papers.arxiv_2406_10825.isProjective_of_isMonomialEquivalent`,
  `Papers.arxiv_2406_10825.isProjective_iff_of_isMonomialEquivalent`.
* `Papers.arxiv_2406_10825.subspaceComplementCode_params`,
  `Papers.arxiv_2406_10825.subgroupComplementCode_params`.
* `Papers.arxiv_2406_10825.weightDistribution_subspaceComplementCode_of_iSupIndep`,
  `Papers.arxiv_2406_10825.weightDistribution_subgroupComplementCode_of_iSupIndep`.
* `Papers.arxiv_2406_10825.hasLinearCodeParams_projective_sub`,
  `Papers.arxiv_2406_10825.hasLinearCodeParams_projective_sub_disjoint`,
  `Papers.arxiv_2406_10825.hasLinearCodeParams_fin_two_of_le`.
* `Papers.arxiv_2406_10825.exists_pairwise_disjoint_plane_and_lines`,
  `Papers.arxiv_2406_10825.exists_pairwise_disjoint_planes_and_two_lines_fin_four`.

## Source correspondence

Supports constructive realizations and non-optimality comparison codes across Sections 2–8 of
`main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function TauCeti CodingTheory

namespace Papers.arxiv_2406_10825

private lemma cover_le_one_of_pairwise_disjoint {F : Type*} [Field F] {k h : ℕ}
    {S : Fin h → Submodule F (Fin k → F)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (P : Projectivization F (Fin k → F)) :
    (by classical exact (Finset.univ.filter fun j : Fin h ↦ P.submodule ≤ S j).card) ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro i hi j hj
  by_contra hij
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  have hbot : P.submodule = ⊥ := le_bot_iff.mp ((hdisj hij) hi hj)
  have hmem : P.rep ∈ (⊥ : Submodule F (Fin k → F)) :=
    hbot ▸ (rep_mem_iff_submodule_le P P.submodule).mpr le_rfl
  exact P.rep_ne_zero ((Submodule.mem_bot F).mp hmem)

private lemma plane_prefix_finrank {F : Type*} [Field F] {k : ℕ} (hk : 2 ≤ k) :
    Module.finrank F (Submodule.pi Set.univ fun t : Fin k ↦
      if t.1 < 2 then (⊤ : Submodule F F) else ⊥) = 2 := by
  let L : Submodule F (Fin k → F) :=
    Submodule.pi Set.univ fun t : Fin k ↦ if t.1 < 2 then (⊤ : Submodule F F) else ⊥
  let e : (Fin 2 → F) ≃ₗ[F] ↥L :=
    { toFun := fun x ↦ ⟨fun t ↦ if ht : t.1 < 2 then x ⟨t.1, ht⟩ else 0,
        Submodule.mem_pi.mpr fun t _ ↦ by by_cases ht : t.1 < 2 <;> simp [ht]⟩
      invFun := fun y t ↦ y.1 ⟨t.1, by have := t.2; omega⟩
      map_add' := fun x y ↦ Subtype.ext <| funext fun t ↦ by
        by_cases ht : t.1 < 2
        · simp only [ht, ↓reduceDIte, Pi.add_apply, Submodule.coe_add]
        · simp only [ht, ↓reduceDIte, Pi.add_apply, Submodule.coe_add, add_zero]
      map_smul' := fun c x ↦ Subtype.ext <| funext fun t ↦ by
        by_cases ht : t.1 < 2
        · simp only [ht, ↓reduceDIte, Pi.smul_apply, SetLike.val_smul, RingHom.id_apply]
        · simp only [ht, ↓reduceDIte, Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, smul_zero]
      left_inv := fun x ↦ funext fun t ↦ by simp [t.2]
      right_inv := fun y ↦ Subtype.ext <| funext fun t ↦ by
        by_cases ht : t.1 < 2
        · simp only [ht, ↓reduceDIte]
        · simp only [ht, ↓reduceDIte]
          have hm := Submodule.mem_pi.mp y.2 t (Set.mem_univ t)
          simp only [ht, ↓reduceIte, Submodule.mem_bot] at hm
          exact hm.symm }
  rw [← LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

/-- Scaling a point multiset by `e ≥ 1` preserves `IsSpanning`. -/
theorem isSpanning_pointMultiset_nsmul_iff {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {e : ℕ} (he : 1 ≤ e) (M : PointMultiset F V)
    [Fintype (Projectivization F V)] :
    (e • M).IsSpanning ↔ M.IsSpanning := by
  simp only [PointMultiset.isSpanning_iff, PointMultiset.card_def,
    PointMultiset.evalSubspace_nsmul]
  refine forall₂_congr fun H _ ↦ ⟨fun h ↦ ?_, fun h ↦ Nat.mul_lt_mul_of_pos_left h he⟩
  exact Nat.lt_of_mul_lt_mul_left h

/-- Divisibility simplification `(e * (q ^ k - 1 - ∑ (q ^ u_i - 1))) / (q - 1) =
e * ([k]_q - ∑ [u_i]_q)`. -/
theorem div_sub_one_eq_qarySimplexLength_sub {q e k h : ℕ} (hq : 2 ≤ q) {u : Fin h → ℕ}
    (hle : ∑ i : Fin h, qarySimplexLength q (u i) ≤ qarySimplexLength q k) :
    (e * (q ^ k - 1 - ∑ i : Fin h, (q ^ u i - 1))) / (q - 1) =
      e * (qarySimplexLength q k - ∑ i : Fin h, qarySimplexLength q (u i)) := by
  have hq1 : 1 ≤ q := by omega
  have hterm : ∀ i : Fin h, q ^ u i - 1 = (q - 1) * qarySimplexLength q (u i) := fun i ↦ by
    have hs := sub_one_mul_qarySimplexLength_add_one hq1 (u i)
    omega
  have htop : q ^ k - 1 = (q - 1) * qarySimplexLength q k := by
    have hs := sub_one_mul_qarySimplexLength_add_one hq1 k
    omega
  have hsum : ∑ i : Fin h, (q ^ u i - 1) = (q - 1) * ∑ i : Fin h, qarySimplexLength q (u i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hterm i
  have hdiff_le : ∑ i : Fin h, (q ^ u i - 1) ≤ q ^ k - 1 := by
    rw [htop, hsum]; exact Nat.mul_le_mul_left _ hle
  rw [htop, hsum, ← Nat.mul_sub, ← mul_assoc, mul_comm e (q - 1), mul_assoc]
  exact Nat.mul_div_right _ (by omega)

/-- Monomial equivalence preserves projectivity (`LinearCode.IsProjective`). -/
theorem isProjective_of_isMonomialEquivalent {F ι κ : Type*} [Field F]
    {C : LinearCode F ι} {D : LinearCode F κ}
    (h : IsMonomialEquivalent C D) (hC : C.IsProjective) : D.IsProjective := by
  obtain ⟨u, e, rfl⟩ := isMonomialEquivalent_iff.mp h
  rw [LinearCode.isProjective_iff] at hC ⊢
  rw [LinearCode.isFullLength_iff] at hC ⊢
  refine ⟨fun j ↦ ?_, fun i j hij ⟨a, ha⟩ ↦ ?_⟩
  · obtain ⟨c, hc, hce⟩ := hC.1 (e.symm j)
    refine ⟨monomialEquiv u e c, ⟨c, hc, rfl⟩, ?_⟩
    rw [monomialEquiv_apply]
    exact mul_ne_zero (u (e.symm j)).ne_zero hce
  · refine hC.2 (e.symm i) (e.symm j) (e.symm.injective.ne hij)
      ⟨(u (e.symm i))⁻¹ * a * u (e.symm j), fun c hc ↦ ?_⟩
    have hcd := ha (monomialEquiv u e c) ⟨c, hc, rfl⟩
    rw [monomialEquiv_apply, monomialEquiv_apply] at hcd
    calc c (e.symm i)
        = (u (e.symm i))⁻¹ * ((u (e.symm i) : F) * c (e.symm i)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (u (e.symm i))⁻¹ * (a * ((u (e.symm j) : F) * c (e.symm j))) := by rw [hcd]
      _ = ((u (e.symm i))⁻¹ * a * u (e.symm j)) * c (e.symm j) := by ring

/-- Monomially equivalent codes are simultaneously projective or non-projective. -/
theorem isProjective_iff_of_isMonomialEquivalent {F ι κ : Type*} [Field F]
    {C : LinearCode F ι} {D : LinearCode F κ} (h : IsMonomialEquivalent C D) :
    C.IsProjective ↔ D.IsProjective :=
  ⟨isProjective_of_isMonomialEquivalent h, isProjective_of_isMonomialEquivalent h.symm⟩

/-- **Parameter realization for `subspaceComplementCode S`**: under pairwise disjointness,
positive subspace dimensions, and Condition 2, returns the exact cardinality, dimension `k`,
minimum-weight lower bound, `≤ 2 ^ h` distinct nonzero weights, and `HasLinearCodeParams`. -/
theorem subspaceComplementCode_params {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k h : ℕ} (hk : 1 ≤ k) {S : Fin h → Submodule F (Fin k → F)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hdim : ∀ i : Fin h, 1 ≤ Module.finrank F (S i))
    (hcond2 : ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1)) :
    let n := Fintype.card F ^ k - 1 - ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1)
    let d := (Fintype.card F - 1) *
      (Fintype.card F ^ (k - 1) - ∑ i : Fin h, Fintype.card F ^ (Module.finrank F (S i) - 1))
    Fintype.card (SubspaceComplementCoord S) = n ∧
      Module.finrank F (subspaceComplementCode S) = k ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → d ≤ hammingNorm c) ∧
      nonzeroWeightCount (subspaceComplementCode S) ≤ 2 ^ h ∧
      HasLinearCodeParams F n k d := by
  classical
  let _ : Fintype (Projectivization F (Fin k → F)) := Fintype.ofFinite _
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨_, _, himp⟩ := sum_pow_sub_one_lt_of_cond2 hq hcond2
  obtain ⟨hpow_lt, _⟩ := himp hdim
  let M := solomonStifflerMultiset 1 S
  have hcover := cover_le_one_of_pairwise_disjoint hdisj
  have hspan1 : M.IsSpanning :=
    isSpanning_solomonStifflerMultiset hk hcover hdim (by simpa using hpow_lt)
  have he : 1 ≤ Fintype.card F - 1 := by omega
  have hspan : ((Fintype.card F - 1) • M).IsSpanning :=
    (isSpanning_pointMultiset_nsmul_iff he M).mpr hspan1
  have hmeq := isMonomialEquivalent_subspaceComplementCode S
  have hcard_eq : Fintype.card (SubspaceComplementCoord S) =
      Fintype.card F ^ k - 1 - ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) := by
    have h1 := card_subspaceComplementCoord hdisj
    omega
  have hdim_eq : Module.finrank F (subspaceComplementCode S) = k := by
    rw [hmeq.finrank_eq, ((Fintype.card F - 1) • M).finrank_toLinearCode hspan]
  have hdist_ge : ∀ c ∈ subspaceComplementCode S, c ≠ 0 →
      (Fintype.card F - 1) *
        (Fintype.card F ^ (k - 1) -
          ∑ i : Fin h, Fintype.card F ^ (Module.finrank F (S i) - 1)) ≤
        hammingNorm c := by
    intro c hc hc0
    obtain ⟨w, hw, hwn⟩ := hmeq.symm.exists_mem_hammingNorm_eq hc
    rw [← hwn]
    obtain ⟨a, rfl⟩ := (PointMultiset.mem_toLinearCode ((Fintype.card F - 1) • M)).mp hw
    have ha : a ≠ 0 := fun h0 ↦ hc0 (by
      rw [h0] at hwn
      simp only [map_zero, hammingNorm_zero] at hwn
      exact hammingNorm_eq_zero.mp hwn.symm)
    have hwt := hammingNorm_nsmul_solomonStifflerOne_evalLinearMap_add (Fintype.card F - 1)
      hk hdisj hdim ha
    have hsub : ∑ j ∈ orthAvoidSet S a, Fintype.card F ^ (Module.finrank F (S j) - 1) ≤
        ∑ i : Fin h, Fintype.card F ^ (Module.finrank F (S i) - 1) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    change hammingNorm (((Fintype.card F - 1) • M).evalLinearMap a) +
        (Fintype.card F - 1) *
          ∑ j ∈ orthAvoidSet S a, Fintype.card F ^ (Module.finrank F (S j) - 1) =
      (Fintype.card F - 1) * Fintype.card F ^ (k - 1) at hwt
    rw [Nat.mul_sub_left_distrib]
    have hle_mul : (Fintype.card F - 1) *
          ∑ j ∈ orthAvoidSet S a, Fintype.card F ^ (Module.finrank F (S j) - 1) ≤
        (Fintype.card F - 1) * ∑ i : Fin h, Fintype.card F ^ (Module.finrank F (S i) - 1) :=
      Nat.mul_le_mul_left _ hsub
    omega
  have hwt_cnt : nonzeroWeightCount (subspaceComplementCode S) ≤ 2 ^ h := by
    rw [nonzeroWeightCount_eq_of_isMonomialEquivalent hmeq, nonzeroWeightCount_def]
    exact ncard_nonzeroWeights_le_two_pow (Fintype.card F - 1) hk hdisj hdim
  exact ⟨hcard_eq, hdim_eq, hdist_ge, hwt_cnt,
    hasLinearCodeParams_of_fintype hcard_eq (subspaceComplementCode S) hdim_eq hdist_ge⟩

/-- **Parameter realization for `subgroupComplementCode H S`** (Theorem 6): returns the exact
cardinality `e * ([k]_q - ∑ [dim S_i]_q)`, dimension `k`, minimum-weight lower bound
`e * (q^(k-1) - ∑ q^(dim S_i - 1))`, `≤ 2 ^ h` distinct nonzero weights, projectivity when
`Nat.card H = 1`, and `HasLinearCodeParams`. -/
theorem subgroupComplementCode_params {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k h : ℕ} (hk : 1 ≤ k) (H : Subgroup Fˣ) {S : Fin h → Submodule F (Fin k → F)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hdim : ∀ i : Fin h, 1 ≤ Module.finrank F (S i))
    (hcond2 : ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1)) :
    let e := Nat.card H
    let n := e * (qarySimplexLength (Fintype.card F) k -
      ∑ i : Fin h, qarySimplexLength (Fintype.card F) (Module.finrank F (S i)))
    let d := e * (Fintype.card F ^ (k - 1) -
      ∑ i : Fin h, Fintype.card F ^ (Module.finrank F (S i) - 1))
    Fintype.card (SubgroupComplementCoord H S) = n ∧
      Module.finrank F (subgroupComplementCode H S) = k ∧
      (∀ c ∈ subgroupComplementCode H S, c ≠ 0 → d ≤ hammingNorm c) ∧
      nonzeroWeightCount (subgroupComplementCode H S) ≤ 2 ^ h ∧
      (e = 1 → (subgroupComplementCode H S).IsProjective) ∧
      HasLinearCodeParams F n k d := by
  classical
  let _ : Fintype (Projectivization F (Fin k → F)) := Fintype.ofFinite _
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨_, _, himp⟩ := sum_pow_sub_one_lt_of_cond2 hq hcond2
  obtain ⟨hpow_lt, _⟩ := himp hdim
  let M := solomonStifflerMultiset 1 S
  have hcover := cover_le_one_of_pairwise_disjoint hdisj
  have hspan1 : M.IsSpanning :=
    isSpanning_solomonStifflerMultiset hk hcover hdim (by simpa using hpow_lt)
  have hepos : 1 ≤ Nat.card H := Nat.card_pos
  have hspan : (Nat.card H • M).IsSpanning :=
    (isSpanning_pointMultiset_nsmul_iff hepos M).mpr hspan1
  have hmeq := isMonomialEquivalent_subgroupComplementCode H S
  have hcard_eq : Fintype.card (SubgroupComplementCoord H S) =
      Nat.card H * (qarySimplexLength (Fintype.card F) k -
        ∑ i : Fin h, qarySimplexLength (Fintype.card F) (Module.finrank F (S i))) := by
    rw [card_subgroupComplementCoord_eq H S]
    have h1 := card_solomonStifflerOne_add hdisj
    congr 1; omega
  have hdim_eq : Module.finrank F (subgroupComplementCode H S) = k := by
    rw [hmeq.finrank_eq, (Nat.card H • M).finrank_toLinearCode hspan]
  have hdist_ge : ∀ c ∈ subgroupComplementCode H S, c ≠ 0 →
      Nat.card H * (Fintype.card F ^ (k - 1) -
        ∑ i : Fin h, Fintype.card F ^ (Module.finrank F (S i) - 1)) ≤ hammingNorm c := by
    intro c hc hc0
    obtain ⟨w, hw, hwn⟩ := hmeq.symm.exists_mem_hammingNorm_eq hc
    rw [← hwn]
    obtain ⟨a, rfl⟩ := (PointMultiset.mem_toLinearCode (Nat.card H • M)).mp hw
    have ha : a ≠ 0 := fun h0 ↦ hc0 (by
      rw [h0] at hwn
      simp only [map_zero, hammingNorm_zero] at hwn
      exact hammingNorm_eq_zero.mp hwn.symm)
    have hwt := hammingNorm_nsmul_solomonStifflerOne_evalLinearMap_add (Nat.card H)
      hk hdisj hdim ha
    have hsub : ∑ j ∈ orthAvoidSet S a, Fintype.card F ^ (Module.finrank F (S j) - 1) ≤
        ∑ i : Fin h, Fintype.card F ^ (Module.finrank F (S i) - 1) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    change hammingNorm ((Nat.card H • M).evalLinearMap a) +
        Nat.card H * ∑ j ∈ orthAvoidSet S a, Fintype.card F ^ (Module.finrank F (S j) - 1) =
      Nat.card H * Fintype.card F ^ (k - 1) at hwt
    rw [Nat.mul_sub_left_distrib]
    have hle_mul : Nat.card H *
          ∑ j ∈ orthAvoidSet S a, Fintype.card F ^ (Module.finrank F (S j) - 1) ≤
        Nat.card H * ∑ i : Fin h, Fintype.card F ^ (Module.finrank F (S i) - 1) :=
      Nat.mul_le_mul_left _ hsub
    omega
  have hwt_cnt : nonzeroWeightCount (subgroupComplementCode H S) ≤ 2 ^ h := by
    rw [nonzeroWeightCount_eq_of_isMonomialEquivalent hmeq, nonzeroWeightCount_def]
    exact ncard_nonzeroWeights_le_two_pow (Nat.card H) hk hdisj hdim
  have hproj : Nat.card H = 1 → (subgroupComplementCode H S).IsProjective := by
    intro he1
    rw [isProjective_iff_of_isMonomialEquivalent hmeq, he1, one_smul]
    refine isProjective_pointMultiset_toLinearCode fun P ↦ ?_
    simp [solomonStifflerMultiset_def]
  exact ⟨hcard_eq, hdim_eq, hdist_ge, hwt_cnt, hproj,
    hasLinearCodeParams_of_fintype hcard_eq (subgroupComplementCode H S) hdim_eq hdist_ge⟩

/-- Weight distribution transfer from `solomonStifflerMultiset` to `subspaceComplementCode S`. -/
theorem weightDistribution_subspaceComplementCode_of_iSupIndep {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k h : ℕ} (hk : 1 ≤ k) {S : Fin h → Submodule F (Fin k → F)}
    (hiSup : iSupIndep S) (hdim : ∀ i : Fin h, 1 ≤ Module.finrank F (S i))
    (hcond2 : ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1))
    {w : ℕ} (hw : 0 < w) :
    (subspaceComplementCode S :
        Set (SubspaceComplementCoord S → F)).weightDistribution w +
        (if w = (Fintype.card F - 1) * Fintype.card F ^ (k - 1) then 1 else 0) =
      Fintype.card F ^ (k - ∑ j : Fin h, Module.finrank F (S j)) *
        ∑ J ∈ (Finset.univ : Finset (Finset (Fin h))).filter (fun J ↦
          (Fintype.card F - 1) * (Fintype.card F ^ (k - 1) -
            ∑ j ∈ J, Fintype.card F ^ (Module.finrank F (S j) - 1)) = w),
          ∏ j ∈ J, (Fintype.card F ^ Module.finrank F (S j) - 1) := by
  classical
  let _ : Fintype (Projectivization F (Fin k → F)) := Fintype.ofFinite _
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨_, _, himp⟩ := sum_pow_sub_one_lt_of_cond2 hq hcond2
  obtain ⟨hpow_lt, _⟩ := himp hdim
  have hcover := cover_le_one_of_pairwise_disjoint hiSup.pairwiseDisjoint
  have hspan1 : (solomonStifflerMultiset 1 S).IsSpanning :=
    isSpanning_solomonStifflerMultiset hk hcover hdim (by simpa using hpow_lt)
  have he : 1 ≤ Fintype.card F - 1 := by omega
  have hspan : ((Fintype.card F - 1) • solomonStifflerMultiset 1 S).IsSpanning :=
    (isSpanning_pointMultiset_nsmul_iff he _).mpr hspan1
  rw [(isMonomialEquivalent_subspaceComplementCode S).weightDistribution_eq w]
  exact weightDistribution_nsmul_solomonStifflerOne_of_iSupIndep he hk hiSup hdim hspan hw

/-- Weight distribution transfer from `solomonStifflerMultiset` to `subgroupComplementCode H S`. -/
theorem weightDistribution_subgroupComplementCode_of_iSupIndep {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k h : ℕ} (hk : 1 ≤ k) (H : Subgroup Fˣ)
    {S : Fin h → Submodule F (Fin k → F)} (hiSup : iSupIndep S)
    (hdim : ∀ i : Fin h, 1 ≤ Module.finrank F (S i))
    (hcond2 : ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1))
    {w : ℕ} (hw : 0 < w) :
    (subgroupComplementCode H S :
        Set (SubgroupComplementCoord H S → F)).weightDistribution w +
        (if w = Nat.card H * Fintype.card F ^ (k - 1) then 1 else 0) =
      Fintype.card F ^ (k - ∑ j : Fin h, Module.finrank F (S j)) *
        ∑ J ∈ (Finset.univ : Finset (Finset (Fin h))).filter (fun J ↦
          Nat.card H * (Fintype.card F ^ (k - 1) -
            ∑ j ∈ J, Fintype.card F ^ (Module.finrank F (S j) - 1)) = w),
          ∏ j ∈ J, (Fintype.card F ^ Module.finrank F (S j) - 1) := by
  classical
  let _ : Fintype (Projectivization F (Fin k → F)) := Fintype.ofFinite _
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨_, _, himp⟩ := sum_pow_sub_one_lt_of_cond2 hq hcond2
  obtain ⟨hpow_lt, _⟩ := himp hdim
  have hcover := cover_le_one_of_pairwise_disjoint hiSup.pairwiseDisjoint
  have hspan1 : (solomonStifflerMultiset 1 S).IsSpanning :=
    isSpanning_solomonStifflerMultiset hk hcover hdim (by simpa using hpow_lt)
  have hepos : 1 ≤ Nat.card H := Nat.card_pos
  have hspan : (Nat.card H • solomonStifflerMultiset 1 S).IsSpanning :=
    (isSpanning_pointMultiset_nsmul_iff hepos _).mpr hspan1
  rw [(isMonomialEquivalent_subgroupComplementCode H S).weightDistribution_eq w]
  exact weightDistribution_nsmul_solomonStifflerOne_of_iSupIndep hepos hk hiSup hdim hspan hw

/-- **General projective subtracted-multiset code**: constructs a linear code from
`e • χ_⊤ - ∑ j, c j • χ_{S j}` whenever the pointwise subtracted multiplicity at every projective
point is at most `e`, yielding exact parameters and `IsProjective` when `e = 1`. -/
theorem hasLinearCodeParams_projective_sub {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k h : ℕ} (hk : 1 ≤ k) (e : ℕ) {S : Fin h → Submodule F (Fin k → F)}
    (c : Fin h → ℕ) (hdim : ∀ j : Fin h, 1 ≤ Module.finrank F (S j))
    (hcover : ∀ P : Projectivization F (Fin k → F),
      (by classical exact ∑ j : Fin h, if P.submodule ≤ S j then c j else 0) ≤ e)
    (hpos : ∑ j : Fin h, c j * Fintype.card F ^ (Module.finrank F (S j) - 1) <
      e * Fintype.card F ^ (k - 1)) :
    let n := e * qarySimplexLength (Fintype.card F) k -
      ∑ j : Fin h, c j * qarySimplexLength (Fintype.card F) (Module.finrank F (S j))
    let d := e * Fintype.card F ^ (k - 1) -
      ∑ j : Fin h, c j * Fintype.card F ^ (Module.finrank F (S j) - 1)
    ∃ C : LinearCode F (Fin n),
      Module.finrank F C = k ∧
      (∀ w ∈ C, w ≠ 0 → d ≤ hammingNorm w) ∧
      (e = 1 → C.IsProjective) ∧
      HasLinearCodeParams F n k d := by
  classical
  let _ : Fintype (Projectivization F (Fin k → F)) := Fintype.ofFinite _
  let M : PointMultiset F (Fin k → F) := fun P ↦
    e - ∑ j : Fin h, if P.submodule ≤ S j then c j else 0
  have heval_add : ∀ T : Submodule F (Fin k → F),
      M.evalSubspace T + ∑ j : Fin h, c j * (subspaceIndicator (S j)).evalSubspace T =
        e * (subspaceIndicator (⊤ : Submodule F (Fin k → F))).evalSubspace T := by
    intro T
    simp_rw [PointMultiset.evalSubspace_def, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    by_cases hPT : P.submodule ≤ T
    · simp only [hPT, ↓reduceIte, subspaceIndicator_top, mul_one, M]
      have hsumj : (∑ j : Fin h, c j * subspaceIndicator (S j) P) =
          ∑ j : Fin h, if P.submodule ≤ S j then c j else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [subspaceIndicator_apply]
          split_ifs <;> simp
      rw [hsumj]
      exact Nat.sub_add_cancel (hcover P)
    · simp [hPT]
  have hcard_add :
      M.card + ∑ j : Fin h, c j * qarySimplexLength (Fintype.card F) (Module.finrank F (S j)) =
        e * qarySimplexLength (Fintype.card F) k := by
    have h := heval_add ⊤
    simp_rw [← PointMultiset.card_def, card_subspaceIndicator, finrank_top,
      Module.finrank_fin_fun, ← qarySimplexLength_def] at h
    exact h
  have hcard_eq : M.card =
      e * qarySimplexLength (Fintype.card F) k -
        ∑ j : Fin h, c j * qarySimplexLength (Fintype.card F) (Module.finrank F (S j)) := by
    omega
  have hH_bound : ∀ H : Submodule F (Fin k → F), Module.finrank F H + 1 = k →
      M.evalSubspace H +
        (e * Fintype.card F ^ (k - 1) -
          ∑ j : Fin h, c j * Fintype.card F ^ (Module.finrank F (S j) - 1)) ≤ M.card := by
    intro H hH
    have htop := heval_add ⊤
    have hsub := heval_add H
    have hHtop : (subspaceIndicator (⊤ : Submodule F (Fin k → F))).evalSubspace ⊤ =
        (subspaceIndicator (⊤ : Submodule F (Fin k → F))).evalSubspace H +
          Fintype.card F ^ (k - 1) := by
      rw [evalSubspace_subspaceIndicator, evalSubspace_subspaceIndicator, top_inf_eq, inf_top_eq,
        finrank_top, Module.finrank_fin_fun, show Module.finrank F H = k - 1 by omega,
        show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
      simp
    have hSdiff : ∀ j : Fin h,
        (subspaceIndicator (S j)).evalSubspace ⊤ ≤
          (subspaceIndicator (S j)).evalSubspace H +
            Fintype.card F ^ (Module.finrank F (S j) - 1) := by
      intro j
      rw [evalSubspace_subspaceIndicator, evalSubspace_subspaceIndicator, top_inf_eq]
      have := Submodule.finrank_sup_add_finrank_inf_eq H (S j)
      have hsup : Module.finrank F ↥(H ⊔ S j) ≤ k := by
        have := Submodule.finrank_le (H ⊔ S j)
        rwa [Module.finrank_fin_fun] at this
      have : ∑ i ∈ Finset.range (Module.finrank F (S j) - 1), Fintype.card F ^ i ≤
          ∑ i ∈ Finset.range (Module.finrank F ↥(H ⊓ S j)), Fintype.card F ^ i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have : ∑ i ∈ Finset.range (Module.finrank F (S j)), Fintype.card F ^ i =
          (∑ i ∈ Finset.range (Module.finrank F (S j) - 1), Fintype.card F ^ i) +
            Fintype.card F ^ (Module.finrank F (S j) - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (hdim j), Finset.sum_range_succ]
      omega
    have hsum_le : ∑ j : Fin h, c j * (subspaceIndicator (S j)).evalSubspace ⊤ ≤
        (∑ j : Fin h, c j * (subspaceIndicator (S j)).evalSubspace H) +
          ∑ j : Fin h, c j * Fintype.card F ^ (Module.finrank F (S j) - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (hSdiff j)
    rw [← PointMultiset.card_def] at htop
    rw [hHtop, mul_add] at htop
    have := M.evalSubspace_le_card H
    omega
  have hspan : M.IsSpanning := by
    rw [PointMultiset.isSpanning_iff]
    intro H hH
    rw [Module.finrank_fin_fun] at hH
    have hb := hH_bound H hH
    omega
  let n := e * qarySimplexLength (Fintype.card F) k -
    ∑ j : Fin h, c j * qarySimplexLength (Fintype.card F) (Module.finrank F (S j))
  let d := e * Fintype.card F ^ (k - 1) -
    ∑ j : Fin h, c j * Fintype.card F ^ (Module.finrank F (S j) - 1)
  let σ : Fin n ≃ M.Coord :=
    (finCongr hcard_eq.symm).trans (Fintype.equivFinOfCardEq M.card_coord).symm
  let C := reindex M.toLinearCode σ
  have hperm := isPermutationEquivalent_reindex M.toLinearCode σ
  have hdimC : Module.finrank F C = k := by
    rw [finrank_reindex, M.finrank_toLinearCode hspan]
  have hdistC : ∀ w ∈ C, w ≠ 0 → d ≤ hammingNorm w := fun w hw hw0 ↦ by
    obtain ⟨x, hx, hxe⟩ := mem_reindex.mp hw
    have hweq : w = x ∘ σ := funext fun j ↦ (hxe j).symm
    rw [hweq, Equiv.hammingNorm_comp]
    exact (M.forall_le_hammingNorm_toLinearCode_iff hspan d).mpr hH_bound x hx
      fun h0 ↦ hw0 (by rw [hweq, h0]; rfl)
  have hprojC : e = 1 → C.IsProjective := fun he1 ↦ by
    rw [isProjective_iff_of_isMonomialEquivalent hperm.isMonomialEquivalent]
    exact isProjective_pointMultiset_toLinearCode fun P ↦ by dsimp [M]; omega
  exact ⟨C, hdimC, hdistC, hprojC, hasLinearCodeParams_iff.mpr ⟨C, hdimC, hdistC⟩⟩

/-- Disjoint specialization of `hasLinearCodeParams_projective_sub`: if `S` are pairwise disjoint
with `c j ≤ e`, the pointwise cover bound holds automatically. -/
theorem hasLinearCodeParams_projective_sub_disjoint {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k h : ℕ} (hk : 1 ≤ k) (e : ℕ)
    {S : Fin h → Submodule F (Fin k → F)} (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (c : Fin h → ℕ) (hce : ∀ j : Fin h, c j ≤ e)
    (hdim : ∀ j : Fin h, 1 ≤ Module.finrank F (S j))
    (hpos : ∑ j : Fin h, c j * Fintype.card F ^ (Module.finrank F (S j) - 1) <
      e * Fintype.card F ^ (k - 1)) :
    HasLinearCodeParams F
      (e * qarySimplexLength (Fintype.card F) k -
        ∑ j : Fin h, c j * qarySimplexLength (Fintype.card F) (Module.finrank F (S j)))
      k
      (e * Fintype.card F ^ (k - 1) -
        ∑ j : Fin h, c j * Fintype.card F ^ (Module.finrank F (S j) - 1)) := by
  classical
  have hcover : ∀ P : Projectivization F (Fin k → F),
      (∑ j : Fin h, if P.submodule ≤ S j then c j else 0) ≤ e := fun P ↦ by
    by_cases hex : ∃ j₀ : Fin h, P.submodule ≤ S j₀
    · obtain ⟨j₀, hj₀⟩ := hex
      have huniq : ∀ j : Fin h, j ≠ j₀ → ¬ P.submodule ≤ S j := fun j hne hj ↦ by
        have hbot : P.submodule = ⊥ := le_bot_iff.mp ((hdisj hne) hj hj₀)
        have hmem : P.rep ∈ (⊥ : Submodule F (Fin k → F)) :=
          hbot ▸ (rep_mem_iff_submodule_le P P.submodule).mpr le_rfl
        exact P.rep_ne_zero ((Submodule.mem_bot F).mp hmem)
      rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by simp [huniq j hne]) (by simp)]
      simpa [hj₀] using hce j₀
    · push Not at hex
      rw [Finset.sum_eq_zero fun j _ ↦ by simp [hex j]]
      exact Nat.zero_le e
  exact (hasLinearCodeParams_projective_sub hk e c hdim hcover hpos).choose_spec.2.2.2

/-- **Dimension-2 code existence** via puncturing copies of the `2`-dimensional simplex code:
if `1 ≤ d < n ≤ (n - d) * (q + 1)`, then `[n, 2, ≥ d]_q` exists. -/
theorem hasLinearCodeParams_fin_two_of_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} (hd : 1 ≤ d) (hdn : d < n) (hle : n ≤ (n - d) * (Fintype.card F + 1)) :
    HasLinearCodeParams F n 2 d := by
  let q := Fintype.card F
  let u := n - d
  have hu : 1 ≤ u := by omega
  have hS := (hasLinearCodeParams_projective_sub (F := F) (k := 2) (h := 0) (by decide) u
    (S := Fin.elim0) (c := Fin.elim0) (fun j ↦ j.elim0) (fun _ ↦ by simp)
    (by
      rw [Finset.univ_eq_empty, Finset.sum_empty, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      exact Nat.mul_pos hu Fintype.card_pos)).choose_spec.2.2.2
  have hs2 : qarySimplexLength (Fintype.card F) 2 = Fintype.card F + 1 := by
    rw [qarySimplexLength_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one]
    omega
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.sub_zero, hs2,
    show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hS
  change HasLinearCodeParams F (u * (q + 1)) 2 (u * q) at hS
  let r := u * (q + 1) - n
  have hr_le : r ≤ u * (q + 1) := Nat.sub_le _ _
  have hr_lt : r < u * q := by
    dsimp [r, q, u]
    have hmul : (n - d) * Fintype.card F + (n - d) = (n - d) * (Fintype.card F + 1) := by ring
    omega
  have hpunc := hasLinearCodeParams_puncture_of_lt hr_le hr_lt hS
  have hn_eq : u * (q + 1) - r = n := by dsimp [r, q, u]; omega
  have hd_eq : u * q - r = d := by
    dsimp [r, q, u]
    have hmul : (n - d) * Fintype.card F + (n - d) = (n - d) * (Fintype.card F + 1) := by ring
    omega
  rwa [hn_eq, hd_eq] at hpunc

/-- Constructive realization in `Fin 3 → F` of one `2`-dimensional plane and `r ≤ q ^ 2`
pairwise disjoint `1`-dimensional lines, all mutually disjoint. -/
theorem exists_pairwise_disjoint_plane_and_lines {F : Type*} [Field F] [Fintype F]
    {r : ℕ} (hr : r ≤ Fintype.card F ^ 2) :
    ∃ S : Fin (r + 1) → Submodule F (Fin 3 → F),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        Module.finrank F (S 0) = 2 ∧
        ∀ i : Fin r, Module.finrank F (S i.succ) = 1 := by
  classical
  let eF : Fin (Fintype.card F ^ 2) ≃ F × F :=
    (Fintype.equivFinOfCardEq (by simp [sq])).symm
  let L : Submodule F (Fin 3 → F) :=
    Submodule.pi Set.univ fun t : Fin 3 ↦ if t.1 < 2 then (⊤ : Submodule F F) else ⊥
  let v : Fin r → Fin 3 → F := fun i ↦
    let p := eF (Fin.castLE hr i)
    ![p.1, p.2, 1]
  have hv_ne : ∀ i : Fin r, v i ≠ 0 := fun i h ↦
    (one_ne_zero : (1 : F) ≠ 0) (by simpa [v] using congrFun h (2 : Fin 3))
  have hL_dim : Module.finrank F L = 2 := plane_prefix_finrank (F := F) (by decide : 2 ≤ 3)
  let S : Fin (r + 1) → Submodule F (Fin 3 → F) :=
    Fin.cons L fun i : Fin r ↦ Submodule.span F {v i}
  have hdisj_Lv : ∀ i : Fin r, Disjoint L (Submodule.span F {v i}) := fun i ↦ by
    rw [Submodule.disjoint_def]
    intro x hxL hxv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxv
    have hm : (c • v i) (2 : Fin 3) = 0 := by
      simpa [L] using Submodule.mem_pi.mp hxL (2 : Fin 3) (Set.mem_univ _)
    have hc : c = 0 := by simpa [v] using hm
    subst hc; simp
  have hdisj_vv : ∀ i j : Fin r, i ≠ j →
      Disjoint (Submodule.span F {v i}) (Submodule.span F {v j}) := fun i j hij ↦ by
    rw [Submodule.disjoint_def]
    intro x hxi hxj
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxi
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hxj
    have h2 : b = a := by simpa [v] using congrFun hb (2 : Fin 3)
    rw [h2] at hb
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · exfalso
      have h0 := congrFun hb (0 : Fin 3)
      have h1 := congrFun hb (1 : Fin 3)
      simp only [Pi.smul_apply, smul_eq_mul, v, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have hp : eF (Fin.castLE hr i) = eF (Fin.castLE hr j) :=
        Prod.ext (mul_left_cancel₀ ha0 h0).symm (mul_left_cancel₀ ha0 h1).symm
      exact hij (Fin.ext (by simpa using congrArg Fin.val (eF.injective hp)))
  refine ⟨S, fun a b hab ↦ ?_, hL_dim, fun i ↦ ?_⟩
  · induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact absurd rfl hab
      | succ j => exact hdisj_Lv j
    | succ i =>
      induction b using Fin.cases with
      | zero => exact (hdisj_Lv i).symm
      | succ j => exact hdisj_vv i j fun h ↦ hab (by subst h; rfl)
  · simp only [S]
    exact finrank_span_singleton (hv_ne i)

/-- Constructive realization in `Fin 4 → F` of `r ≤ q` pairwise disjoint `2`-dimensional planes
and `2` disjoint `1`-dimensional lines inside a disjoint complementary plane, all `r + 2` subspaces
mutually disjoint. -/
theorem exists_pairwise_disjoint_planes_and_two_lines_fin_four {F : Type*} [Field F] [Fintype F]
    {r : ℕ} (hr : r ≤ Fintype.card F) :
    ∃ S : Fin (r + 2) → Submodule F (Fin 4 → F),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        (∀ i : Fin r, Module.finrank F (S ⟨i.1, by omega⟩) = 2) ∧
        Module.finrank F (S ⟨r, by omega⟩) = 1 ∧
        Module.finrank F (S ⟨r + 1, by omega⟩) = 1 := by
  classical
  let eF : Fin (Fintype.card F) ≃ F := (Fintype.equivFinOfCardEq rfl).symm
  let cF : Fin r → F := fun i ↦ eF (Fin.castLE hr i)
  have hc_inj : Function.Injective cF :=
    eF.injective.comp (Fin.castLE_injective hr)
  let mkPlane : F → (Fin 2 → F) →ₗ[F] (Fin 4 → F) := fun c ↦
    { toFun := fun xy ↦ ![xy 0, xy 1, c * xy 0, c * xy 1]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun a u ↦ by
        ext i; fin_cases i <;> simp [mul_left_comm] }
  have hmk_inj : ∀ c : F, Function.Injective (mkPlane c) := fun c u v huv ↦ by
    ext i; fin_cases i
    · simpa [mkPlane] using congrFun huv 0
    · simpa [mkPlane] using congrFun huv 1
  let L0 : Submodule F (Fin 4 → F) := Submodule.span F {![(0 : F), 0, 1, 0]}
  let L1 : Submodule F (Fin 4 → F) := Submodule.span F {![(0 : F), 0, 0, 1]}
  let S : Fin (r + 2) → Submodule F (Fin 4 → F) := fun j ↦
    if hj : j.1 < r then LinearMap.range (mkPlane (cF ⟨j.1, hj⟩))
    else if j.1 = r then L0 else L1
  have hL0_ne : (![(0 : F), 0, 1, 0] : Fin 4 → F) ≠ 0 :=
    fun h ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h (2 : Fin 4))
  have hL1_ne : (![(0 : F), 0, 0, 1] : Fin 4 → F) ≠ 0 :=
    fun h ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h (3 : Fin 4))
  have hdisj_pp : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ →
      Disjoint (LinearMap.range (mkPlane (cF i₁))) (LinearMap.range (mkPlane (cF i₂))) := by
    intro i₁ i₂ hne
    rw [Submodule.disjoint_def]
    rintro x ⟨u₁, rfl⟩ ⟨u₂, hu₂⟩
    have h0 : u₂ 0 = u₁ 0 := by simpa [mkPlane] using congrFun hu₂ 0
    have h1 : u₂ 1 = u₁ 1 := by simpa [mkPlane] using congrFun hu₂ 1
    have h2 : cF i₂ * u₂ 0 = cF i₁ * u₁ 0 := by simpa [mkPlane] using congrFun hu₂ 2
    have h3 : cF i₂ * u₂ 1 = cF i₁ * u₁ 1 := by simpa [mkPlane] using congrFun hu₂ 3
    have hcd : cF i₂ - cF i₁ ≠ 0 := sub_ne_zero.mpr (hc_inj.ne hne.symm)
    have hx0 : u₁ 0 = 0 := by
      have hsub : (cF i₂ - cF i₁) * u₁ 0 = 0 := by
        calc (cF i₂ - cF i₁) * u₁ 0 = cF i₂ * u₂ 0 - cF i₁ * u₁ 0 := by rw [sub_mul, h0]
          _ = 0 := sub_eq_zero.mpr h2
      exact (mul_eq_zero.mp hsub).resolve_left hcd
    have hx1 : u₁ 1 = 0 := by
      have hsub : (cF i₂ - cF i₁) * u₁ 1 = 0 := by
        calc (cF i₂ - cF i₁) * u₁ 1 = cF i₂ * u₂ 1 - cF i₁ * u₁ 1 := by rw [sub_mul, h1]
          _ = 0 := sub_eq_zero.mpr h3
      exact (mul_eq_zero.mp hsub).resolve_left hcd
    have hu1 : u₁ = 0 := funext fun t ↦ by fin_cases t <;> assumption
    simp [hu1]
  have hdisj_pL : ∀ i : Fin r, Disjoint (LinearMap.range (mkPlane (cF i))) L0 ∧
      Disjoint (LinearMap.range (mkPlane (cF i))) L1 := fun i ↦ by
    constructor <;> rw [Submodule.disjoint_def] <;>
    · rintro x ⟨u, rfl⟩ hxL
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hxL
      have h0 : (0 : F) = u 0 := by simpa [mkPlane] using congrFun ha 0
      have h1 : (0 : F) = u 1 := by simpa [mkPlane] using congrFun ha 1
      have hu : u = 0 := funext fun t ↦ by
        fin_cases t
        · exact h0.symm
        · exact h1.symm
      simp [hu]
  have hdisj_L01 : Disjoint L0 L1 := by
    rw [Submodule.disjoint_def]
    intro x hx0 hx1
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx0
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hx1
    have ha : a = 0 := by simpa using (congrFun hb 2).symm
    subst ha; simp
  refine ⟨S, fun a b hab ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · by_cases ha : a.1 < r <;> by_cases hb : b.1 < r
    · simp only [S, ha, hb, ↓reduceDIte]
      exact hdisj_pp ⟨a.1, ha⟩ ⟨b.1, hb⟩ fun h ↦ hab (Fin.ext (by simpa using congrArg Fin.val h))
    · simp only [S, ha, hb, ↓reduceDIte]
      split_ifs
      · exact (hdisj_pL ⟨a.1, ha⟩).1
      · exact (hdisj_pL ⟨a.1, ha⟩).2
    · simp only [S, ha, hb, ↓reduceDIte]
      split_ifs
      · exact (hdisj_pL ⟨b.1, hb⟩).1.symm
      · exact (hdisj_pL ⟨b.1, hb⟩).2.symm
    · have har : a.1 = r ∨ a.1 = r + 1 := by omega
      have hbr : b.1 = r ∨ b.1 = r + 1 := by omega
      rcases har with ha' | ha' <;> rcases hbr with hb' | hb'
      · exact absurd (Fin.ext (ha'.trans hb'.symm)) hab
      · simp [S, ha', hb', hdisj_L01]
      · simp [S, ha', hb', hdisj_L01.symm]
      · exact absurd (Fin.ext (ha'.trans hb'.symm)) hab
  · have hfin_congr : ∀ {A B : Submodule F (Fin 4 → F)}, A = B →
        Module.finrank F A = Module.finrank F B := by rintro A _ rfl; rfl
    have hS_eq : S ⟨i.1, by omega⟩ = LinearMap.range (mkPlane (cF i)) := by
      dsimp only [S]
      have hi2 := i.2
      split_ifs; rfl
    refine (hfin_congr hS_eq).trans ?_
    rw [LinearMap.finrank_range_of_inj (hmk_inj _), Module.finrank_fin_fun]
  · have hfin_congr : ∀ {A B : Submodule F (Fin 4 → F)}, A = B →
        Module.finrank F A = Module.finrank F B := by rintro A _ rfl; rfl
    refine (hfin_congr ?_).trans (finrank_span_singleton hL0_ne)
    dsimp only [S]
    split_ifs <;> first | omega | rfl
  · have hfin_congr : ∀ {A B : Submodule F (Fin 4 → F)}, A = B →
        Module.finrank F A = Module.finrank F B := by rintro A _ rfl; rfl
    refine (hfin_congr ?_).trans (finrank_span_singleton hL1_ne)
    dsimp only [S]
    split_ifs <;> first | omega | rfl

end Papers.arxiv_2406_10825
