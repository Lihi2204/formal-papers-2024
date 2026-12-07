module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Eric Bonnetier, Alessandro
   Duca, "Networks of sign-changing metamaterials: existence and spectral properties",
   arXiv:2407.06661, https://arxiv.org/abs/2407.06661. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2407_06661.StarMixedSpectralStd

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Equilateral Pseudo-Eigenfunction Spectral Theory on Mixed Star Networks

This module formalizes Section 6.3 (`ammari_bonnetier_duca.tex:1324-1346`) of
Ammari--Bonnetier--Duca (`arXiv:2407.06661v2`) for the alternative mixed operator
`starMixedAltOperator` (`Ã_mix : ψ ↦ -ψ''` on `D(Ã_mix) = D(A_mix)`) on equilateral star
networks (`L_j = 1`) under standard Lean axioms, including exact Dirichlet-group, Neumann-group,
and coupled cotangent-tangent pseudo-eigenmode families and `0`-`sorry` refutations of Section 6.3
errata.

## Main declarations

* `starMixedEqAltOp`, `starWeightedGroupZeroSumSubmodule`,
  `finrank_starWeightedGroupZeroSumSubmodule`, `starMixedAltDirGroupSubmodule`,
  `starMixedAltDirMode`, `starMixedAltDirMode_eigenvector`,
  `starMixedAltDirEigenspace_classification`, `starMixedAltNeuGroupSubmodule`,
  `starMixedAltNeuMode`, `starMixedAltNeuMode_eigenvector`,
  `starMixedAltNeuEigenspace_classification`, `IsStarMixedAltCoupledDispersion`,
  `starMixedAltCoupledMode`, `starMixedAltCoupledMode_mem_domain_and_eig`, and
  `starMixedAltCoupledMode_2222_quarterPi`.
* Section 6.3 errata counterexamples:
  `counterexample_section63_L1330_fails` and
  `counterexample_section63_multiplicity_and_non_dense_2222`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Equilateral (`L = 1`) pseudo-eigenmodes of `starMixedAltOperator` (Section 6.3) -/

/-- Equilateral unit-edge mixed Dirichlet--Neumann alternative operator `Ã_mix`. -/
abbrev starMixedEqAltOp (N NdPos NnPos NdNeg : ℕ) (kMinus : ℝ) :=
  starMixedAltOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
    (isStarMixedDirEdge NdPos NnPos NdNeg) (starMixedConductivity NdPos NnPos kMinus)

/-- Conductivity-weighted zero-sum coefficient submodule supported on predicate `P`. -/
def starWeightedGroupZeroSumSubmodule (N : ℕ) (P : Fin N → Prop) (k : Fin N → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) where
  carrier := {c | (∀ j : Fin N, ¬ P j → c j = 0) ∧ ∑ j : Fin N, k j * c j = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl, by simp⟩
  add_mem' := fun ⟨hc₁, hs₁⟩ ⟨hc₂, hs₂⟩ ↦
    ⟨fun j hj ↦ by simp [hc₁ j hj, hc₂ j hj],
     by simp [mul_add, Finset.sum_add_distrib, hs₁, hs₂]⟩
  smul_mem' := fun r c ⟨hc, hs⟩ ↦
    ⟨fun j hj ↦ by simp [hc j hj],
     by simp [mul_left_comm _ r, ← Finset.mul_sum, hs]⟩

@[simp]
theorem mem_starWeightedGroupZeroSumSubmodule_iff {N : ℕ} {P : Fin N → Prop} {k : Fin N → ℝ}
    {c : EuclideanSpace ℝ (Fin N)} :
    c ∈ starWeightedGroupZeroSumSubmodule N P k ↔
      (∀ j : Fin N, ¬ P j → c j = 0) ∧ ∑ j : Fin N, k j * c j = 0 := Iff.rfl

private def groupSuppSubmodule (N : ℕ) (P : Fin N → Prop) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) where
  carrier := {c | ∀ j : Fin N, ¬ P j → c j = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun hc₁ hc₂ j hj ↦ by simp [hc₁ j hj, hc₂ j hj]
  smul_mem' := fun r c hc j hj ↦ by simp [hc j hj]

/-- Dimension of `starWeightedGroupZeroSumSubmodule N P k` equals `(Finset.univ.filter P).card - 1`
whenever `k j ≠ 0` on `P`. -/
theorem finrank_starWeightedGroupZeroSumSubmodule {N : ℕ} (P : Fin N → Prop) [DecidablePred P]
    {k : Fin N → ℝ} (hk : ∀ j, P j → k j ≠ 0) :
    Module.finrank ℝ (starWeightedGroupZeroSumSubmodule N P k) =
      (Finset.univ.filter P).card - 1 := by
  let s : Finset (Fin N) := Finset.univ.filter P
  let eSupp : groupSuppSubmodule N P ≃ₗ[ℝ] (↥s → ℝ) :=
    { toFun := fun c j ↦ c.1 j.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨WithLp.toLp 2 (fun j ↦ if hj : P j then
        f ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩ else 0),
        fun j hj ↦ dite_eq_right hj⟩
      left_inv := fun c ↦ Subtype.ext <| PiLp.ext fun j ↦ by
        change (if hj : P j then c.1 j else 0) = c.1 j
        by_cases hj : P j <;> [simp [hj]; simpa [hj] using (c.2 j hj).symm]
      right_inv := fun f ↦ funext fun j ↦ by
        have hj : P j.1 := (Finset.mem_filter.mp j.2).2
        change (if hj' : P j.1 then f ⟨j.1, _⟩ else 0) = f j
        simp [hj] }
  have hSupp_fin : Module.finrank ℝ (groupSuppSubmodule N P) = s.card :=
    (eSupp.finrank_eq).trans ((Module.finrank_pi ℝ).trans (Fintype.card_coe s))
  let sumMap : groupSuppSubmodule N P →ₗ[ℝ] ℝ :=
    { toFun := fun c ↦ ∑ j : Fin N, k j * c.1 j
      map_add' := fun c₁ c₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [mul_left_comm _ r, ← Finset.mul_sum] }
  let eZero : starWeightedGroupZeroSumSubmodule N P k ≃ₗ[ℝ] LinearMap.ker sumMap :=
    { toFun := fun c ↦ ⟨⟨c.1, c.2.1⟩, c.2.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨c.1.1, c.1.2, c.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [eZero.finrank_eq]
  change Module.finrank ℝ (LinearMap.ker sumMap) = s.card - 1
  rcases s.eq_empty_or_nonempty with hs | ⟨j₀, hj₀⟩
  · have h0 : Module.finrank ℝ (groupSuppSubmodule N P) = 0 := by rw [hSupp_fin, hs]; simp
    have hle : Module.finrank ℝ (LinearMap.ker sumMap) ≤
        Module.finrank ℝ (groupSuppSubmodule N P) := Submodule.finrank_le _
    rw [hs, Finset.card_empty]; omega
  · have _ : Module.Finite ℝ (groupSuppSubmodule N P) := eSupp.symm.finiteDimensional
    have hP₀ : P j₀ := (Finset.mem_filter.mp hj₀).2
    have hrange : LinearMap.range sumMap = ⊤ := top_le_iff.mp fun r _ ↦ by
      let v : groupSuppSubmodule N P :=
        ⟨WithLp.toLp 2 (fun j ↦ if j = j₀ then r / k j₀ else 0), fun j hj ↦ by
          change (if j = j₀ then r / k j₀ else 0) = 0
          split_ifs with h <;> [exact absurd (h ▸ hP₀) hj; rfl]⟩
      refine ⟨v, ?_⟩
      change ∑ j : Fin N, k j * (if j = j₀ then r / k j₀ else 0) = r
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj])
        (fun h ↦ absurd (Finset.mem_univ j₀) h)]
      simp [mul_div_cancel₀ r (hk j₀ hP₀)]
    have hrk := LinearMap.finrank_range_add_finrank_ker sumMap
    rw [hrange, finrank_top, Module.finrank_self, hSupp_fin] at hrk
    omega

private lemma card_filter_fin_Ico_pseudo (a b : ℕ) {N : ℕ} (hb : b ≤ N) :
    (Finset.univ.filter (fun j : Fin N ↦ a ≤ j.val ∧ j.val < b)).card = b - a := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  have him : (Finset.univ.filter (fun j : Fin N ↦ a ≤ j.val ∧ j.val < b)).image Fin.val =
      Finset.Ico a b := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨fun ⟨j, hj, hmj⟩ ↦ hmj ▸ hj, fun hm ↦ ⟨⟨m, lt_of_lt_of_le hm.2 hb⟩, hm, rfl⟩⟩
  rw [him, Nat.card_Ico]

private lemma card_filter_isStarMixedDirEdge {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) :
    (Finset.univ.filter (isStarMixedDirEdge NdPos NnPos NdNeg (N := N))).card = NdPos + NdNeg := by
  let s₁ := Finset.univ.filter (fun j : Fin N ↦ j.val < NdPos)
  let s₂ := Finset.univ.filter
    (fun j : Fin N ↦ NdPos + NnPos ≤ j.val ∧ j.val < NdPos + NnPos + NdNeg)
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
    have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2.1; omega
  have hunion : s₁ ∪ s₂ = Finset.univ.filter (isStarMixedDirEdge NdPos NnPos NdNeg (N := N)) := by
    ext j; simp [s₁, s₂, isStarMixedDirEdge_iff]
  have hc₁ : s₁.card = NdPos := by
    convert card_filter_fin_Ico_pseudo 0 NdPos (N := N) (by omega) using 2
    ext j; simp [s₁]
  have hc₂ : s₂.card = NdNeg := by
    convert card_filter_fin_Ico_pseudo (NdPos + NnPos) (NdPos + NnPos + NdNeg) (N := N)
      (by omega) using 2
    omega
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hc₁, hc₂]

private lemma card_filter_not_isStarMixedDirEdge {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) :
    (Finset.univ.filter (fun j : Fin N ↦ ¬ isStarMixedDirEdge NdPos NnPos NdNeg j)).card =
      NnPos + NnNeg := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N))) (p := isStarMixedDirEdge NdPos NnPos NdNeg (N := N))
  rw [card_filter_isStarMixedDirEdge hN, Finset.card_univ, Fintype.card_fin] at hsum
  omega

private lemma exists_isStarMixedDirEdge_pseudo {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg) :
    ∃ j₀ : Fin N, isStarMixedDirEdge NdPos NnPos NdNeg j₀ := by
  rcases Nat.eq_zero_or_pos NdPos with rfl | h1
  · exact ⟨⟨NnPos, by omega⟩,
      isStarMixedDirEdge_iff.mpr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)⟩
  · exact ⟨⟨0, by omega⟩, isStarMixedDirEdge_iff.mpr (Or.inl h1)⟩

private lemma starMixedConductivity_ne_zero_pseudo {N NdPos NnPos : ℕ} {kMinus : ℝ}
    (hkM : kMinus ≠ 0) (j : Fin N) : starMixedConductivity NdPos NnPos kMinus j ≠ 0 := by
  rw [starMixedConductivity_apply]; split_ifs <;> [exact one_ne_zero; exact hkM]

private lemma intervalSineHilbertBasis_unit_eq_pseudo (n : ℕ) :
    edgeValueL2 1 (edgeH2ToH1 1 (Real.sqrt 2 •
      w22Sin zero_lt_one (((n + 1 : ℕ) : ℝ) * Real.pi))) =
      intervalSineHilbertBasis zero_lt_one n := by
  rw [map_smul, map_smul, edgeH2ToH1_w22Sin]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul (Real.sqrt 2)
      (edgeValueL2 1 (w1pSin zero_lt_one (((n + 1 : ℕ) : ℝ) * Real.pi))),
    edgeValueL2_w1pSin_ae zero_lt_one (((n + 1 : ℕ) : ℝ) * Real.pi),
    coeFn_intervalSineHilbertBasis zero_lt_one n] with x h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, div_one]; ring_nf

private lemma intervalHalfCosineHilbertBasis_unit_eq_pseudo (n : ℕ) :
    edgeValueL2 1 (edgeH2ToH1 1 (Real.sqrt 2 •
      w22CosSub zero_lt_one (((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2) 0)) =
      intervalHalfCosineHilbertBasis zero_lt_one n := by
  rw [map_smul, map_smul, edgeH2ToH1_w22CosSub]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul (Real.sqrt 2)
      (edgeValueL2 1 (w1pCosSub zero_lt_one (((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2) 0)),
    edgeValueL2_w1pCosSub_ae zero_lt_one (((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2) 0,
    coeFn_intervalHalfCosineHilbertBasis zero_lt_one n] with x h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, div_one]; ring_nf

/-- Dirichlet-group weighted zero-sum coefficient submodule for `starMixedEqAltOp`. -/
def starMixedAltDirGroupSubmodule (N NdPos NnPos NdNeg : ℕ) (kMinus : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  starWeightedGroupZeroSumSubmodule N (isStarMixedDirEdge NdPos NnPos NdNeg)
    (starMixedConductivity NdPos NnPos kMinus)

@[simp]
theorem mem_starMixedAltDirGroupSubmodule_iff {N NdPos NnPos NdNeg : ℕ} {kMinus : ℝ}
    {c : EuclideanSpace ℝ (Fin N)} :
    c ∈ starMixedAltDirGroupSubmodule N NdPos NnPos NdNeg kMinus ↔
      (∀ j : Fin N, ¬ isStarMixedDirEdge NdPos NnPos NdNeg j → c j = 0) ∧
        (∑ j : Fin N with isStarMixedPosDir NdPos j, c j) +
          kMinus * (∑ j : Fin N with isStarMixedNegDir NdPos NnPos NdNeg j, c j) = 0 := by
  rw [starMixedAltDirGroupSubmodule, mem_starWeightedGroupZeroSumSubmodule_iff]
  refine and_congr_right fun hsupp ↦ ?_
  have hsplit : ∀ j : Fin N,
      starMixedConductivity NdPos NnPos kMinus j * c j =
        (if isStarMixedPosDir NdPos j then c j else 0) +
          (if isStarMixedNegDir NdPos NnPos NdNeg j then kMinus * c j else 0) := fun j ↦ by
    by_cases hdir : isStarMixedDirEdge NdPos NnPos NdNeg j
    · simp only [starMixedConductivity_apply, isStarMixedPosDir_iff, isStarMixedNegDir_iff]
      rcases isStarMixedDirEdge_iff.mp hdir with h1 | h2
      · split_ifs <;> try omega
        ring
      · split_ifs <;> try omega
        ring
    · have hpos : ¬ isStarMixedPosDir NdPos j :=
        fun h ↦ hdir (isStarMixedDirEdge_iff.mpr (Or.inl h))
      have hneg : ¬ isStarMixedNegDir NdPos NnPos NdNeg j :=
        fun h ↦ hdir (isStarMixedDirEdge_iff.mpr (Or.inr h))
      simp [hsupp j hdir, hpos, hneg]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum]

/-- Dimension of `starMixedAltDirGroupSubmodule` equals `(NdPos + NdNeg) - 1` when `kMinus ≠ 0`. -/
theorem finrank_starMixedAltDirGroupSubmodule {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) {kMinus : ℝ} (hkM : kMinus ≠ 0) :
    Module.finrank ℝ (starMixedAltDirGroupSubmodule N NdPos NnPos NdNeg kMinus) =
      (NdPos + NdNeg) - 1 := by
  rw [starMixedAltDirGroupSubmodule,
    finrank_starWeightedGroupZeroSumSubmodule _
      (fun j _ ↦ starMixedConductivity_ne_zero_pseudo hkM j),
    card_filter_isStarMixedDirEdge hN]

/-- Dirichlet-group mode `c ⊗ sin((n + 1) π x)` at eigenvalue `λ = ((n + 1) π)^2`. -/
def starMixedAltDirMode (N : ℕ) (c : EuclideanSpace ℝ (Fin N)) (n : ℕ) :
    StarL2 (fun _ : Fin N ↦ (1 : ℝ)) :=
  WithLp.toLp 2 (fun j : Fin N ↦ c j • intervalSineHilbertBasis zero_lt_one n)

@[simp]
theorem starMixedAltDirMode_apply (N : ℕ) (c : EuclideanSpace ℝ (Fin N)) (n : ℕ) (j : Fin N) :
    starMixedAltDirMode N c n j = c j • intervalSineHilbertBasis zero_lt_one n := (rfl)

/-- Every `c ∈ starMixedAltDirGroupSubmodule` yields an eigenfunction of `starMixedEqAltOp` at
eigenvalue `λ = ((n + 1) π)^2`. -/
theorem starMixedAltDirMode_eigenvector {N NdPos NnPos NdNeg : ℕ} (kMinus : ℝ)
    {c : EuclideanSpace ℝ (Fin N)}
    (hc : c ∈ starMixedAltDirGroupSubmodule N NdPos NnPos NdNeg kMinus) (n : ℕ) :
    let ψ := starMixedAltDirMode N c n
    ∃ hmem : ψ ∈ (starMixedEqAltOp N NdPos NnPos NdNeg kMinus).domain,
      starMixedEqAltOp N NdPos NnPos NdNeg kMinus ⟨ψ, hmem⟩ =
        (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 • ψ := by
  let L : Fin N → ℝ := fun _ ↦ 1
  let hL : ∀ j : Fin N, 0 < L j := fun _ ↦ zero_lt_one
  let isDir : Fin N → Prop := isStarMixedDirEdge NdPos NnPos NdNeg
  let k : Fin N → ℝ := starMixedConductivity NdPos NnPos kMinus
  let ω : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi
  let U : StarH2Hat L := fun j ↦ (c j * Real.sqrt 2) • w22Sin zero_lt_one ω
  have hL2 : starMixedH2HatToL2 L U = starMixedAltDirMode N c n := by
    refine PiLp.ext fun j ↦ ?_
    rw [starMixedH2HatToL2_apply, starMixedAltDirMode_apply]
    dsimp [U]; rw [mul_smul, map_smul, map_smul, intervalSineHilbertBasis_unit_eq_pseudo n]
  have htrL : ∀ j, edgeTraceL (hL j) (edgeH2ToH1 (L j) (U j)) = 0 := fun j ↦ by
    dsimp [U]; rw [map_smul, edgeH2ToH1_w22Sin, map_smul, edgeTraceL_w1pSin, mul_one,
      Real.sin_nat_mul_pi, smul_zero]
  have htr0 : ∀ j, isDir j →
      edgeTrace0 (hL j) (starMixedH2HatToH1Hat L U j) = 0 := fun j _ ↦ by
    rw [starMixedH2HatToH1Hat_apply]; dsimp [U]
    rw [map_smul, edgeH2ToH1_w22Sin, map_smul, edgeTrace0_w1pSin, smul_zero]
  have hneu : ∀ j, ¬ isDir j → edgeH2DerivTrace0 (hL j) (U j) = 0 := fun j hj ↦ by
    dsimp [U]; rw [hc.1 j hj, zero_mul, zero_smul, map_zero]
  have hkirch : ∑ j : Fin N, k j * edgeH2DerivTraceL (hL j) (U j) = 0 := by
    have hterm : ∀ j : Fin N, k j * edgeH2DerivTraceL (hL j) (U j) =
        (Real.sqrt 2 * ω * Real.cos ω) * (k j * c j) := fun j ↦ by
      dsimp [U]; rw [map_smul, edgeH2DerivTraceL_w22Sin, mul_one, smul_eq_mul]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [hc.2, mul_zero]
  have hmem : starMixedAltDirMode N c n ∈
      (starMixedEqAltOp N NdPos NnPos NdNeg kMinus).domain := by
    rw [starMixedAltOperator_domain, ← hL2]
    exact starMixedH2HatToL2_mem_starMixedOperatorDomainSubmodule
      (mem_starH1MixedSubmodule_iff.mpr ⟨fun i j ↦ by
        rw [starMixedH2HatToH1Hat_apply, starMixedH2HatToH1Hat_apply]
        exact (htrL i).trans (htrL j).symm, htr0⟩) hneu hkirch
  refine ⟨hmem, PiLp.ext fun j ↦ ?_⟩
  have hdom : (⟨starMixedAltDirMode N c n, hmem⟩ :
      (starMixedAltOperator L hL isDir k).domain) =
      ⟨starMixedH2HatToL2 L U, hL2.symm ▸ hmem⟩ := Subtype.ext hL2.symm
  change starMixedAltOperator L hL isDir k ⟨starMixedAltDirMode N c n, hmem⟩ j = _
  rw [hdom, starMixedAltOperator_apply_of_lift, PiLp.smul_apply, starMixedAltDirMode_apply]
  dsimp only [L, U]
  rw [map_smul, edgeSecondDerivL2_w22Sin zero_lt_one ω,
    ← intervalSineHilbertBasis_unit_eq_pseudo n, map_smul, edgeH2ToH1_w22Sin _ _, map_smul]
  simp only [neg_smul, smul_neg, neg_neg, smul_smul]
  congr 1; dsimp [ω]; ring

/-- Exact classification of the `λ = ((n + 1) π)^2` eigenspace of `starMixedEqAltOp` when
`1 ≤ NdPos + NdNeg`. -/
theorem starMixedAltDirEigenspace_classification {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg) (kMinus : ℝ) (n : ℕ)
    (φ : (starMixedEqAltOp N NdPos NnPos NdNeg kMinus).domain)
    (heig : starMixedEqAltOp N NdPos NnPos NdNeg kMinus φ =
      (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 • (φ : StarL2 (fun _ : Fin N ↦ (1 : ℝ)))) :
    ∃! c : starMixedAltDirGroupSubmodule N NdPos NnPos NdNeg kMinus,
      (φ : StarL2 (fun _ : Fin N ↦ (1 : ℝ))) = starMixedAltDirMode N c.1 n := by
  let L : Fin N → ℝ := fun _ ↦ 1
  let hL : ∀ j : Fin N, 0 < L j := fun _ ↦ zero_lt_one
  let isDir : Fin N → Prop := isStarMixedDirEdge NdPos NnPos NdNeg
  let k : Fin N → ℝ := starMixedConductivity NdPos NnPos kMinus
  let ω : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi
  have hω_pos : 0 < ω := mul_pos (by exact_mod_cast Nat.succ_pos n) Real.pi_pos
  have hsinω : Real.sin ω = 0 := Real.sin_nat_mul_pi (n + 1)
  have hcosω : Real.cos ω ≠ 0 := fun hc ↦ by
    have h1 := Real.sin_sq_add_cos_sq ω; rw [hsinω, hc] at h1; norm_num at h1
  let φ' : starMixedOperatorDomainSubmodule L hL isDir k :=
    ⟨φ.1, le_of_eq (starMixedAltOperator_domain L hL isDir k) φ.2⟩
  let U : StarH2Hat L := starMixedOperatorLift φ'
  have hU_L2 : starMixedH2HatToL2 L U = φ.1 := starMixedH2HatToL2_starMixedOperatorLift φ'
  obtain ⟨hcont, hdir0⟩ :=
    mem_starH1MixedSubmodule_iff.mp (starMixedOperatorLift_mem_starH1Mixed φ')
  have hode : ∀ j : Fin N, edgeSecondDerivL2 1 (U j) =
      -(ω ^ 2) • edgeValueL2 1 (edgeH2ToH1 1 (U j)) := fun j ↦ by
    have hj := congrArg (fun x : StarL2 L ↦ x j) heig
    have hj_l2 := congrArg (fun x : StarL2 L ↦ x j) hU_L2
    rw [starMixedAltOperator_apply_coe_eq, PiLp.smul_apply, ← hj_l2, starMixedH2HatToL2_apply,
      neg_eq_iff_eq_neg, ← neg_smul] at hj
    exact hj
  have hU_dir : ∀ j : Fin N, isDir j →
      U j = (edgeH2DerivTrace0 zero_lt_one (U j) / ω) • w22Sin zero_lt_one ω := fun j hj ↦
    eq_smul_w22Sin_of_edgeTrace0_eq_zero zero_lt_one hω_pos.ne' (hode j)
      (by simpa [U, starMixedH2HatToH1Hat_apply] using hdir0 j hj)
  obtain ⟨j₀, hj₀⟩ := exists_isStarMixedDirEdge_pseudo hN hDir
  have htrL_zero : ∀ j : Fin N, edgeTraceL zero_lt_one (edgeH2ToH1 1 (U j)) = 0 := fun j ↦ by
    have h1 : edgeTraceL zero_lt_one (edgeH2ToH1 1 (U j)) =
        edgeTraceL zero_lt_one (edgeH2ToH1 1 (U j₀)) := by
      simpa [U, starMixedH2HatToH1Hat_apply] using hcont j j₀
    rw [h1, hU_dir j₀ hj₀, map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTraceL_w1pSin, mul_one,
      hsinω, smul_zero]
  have hU_neu : ∀ j : Fin N, ¬ isDir j → U j = 0 := fun j hj ↦ by
    have hcos := eq_smul_w22CosSub_zero_of_edgeH2DerivTrace0_eq_zero zero_lt_one hω_pos.ne'
      (hode j) (starMixedOperatorLift_neumann0 φ' hj)
    have htr := congrArg (fun u ↦ edgeTraceL zero_lt_one (edgeH2ToH1 1 u)) hcos
    rw [htrL_zero j, map_smul, map_smul, edgeH2ToH1_w22CosSub, edgeTraceL_w1pCosSub, sub_zero,
      mul_one, smul_eq_mul] at htr
    rw [hcos, (mul_eq_zero.mp htr.symm).resolve_right hcosω, zero_smul]
  let cVec : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun j : Fin N ↦
    if isDir j then edgeH2DerivTrace0 zero_lt_one (U j) / (ω * Real.sqrt 2) else 0)
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hc_supp : ∀ j : Fin N, ¬ isDir j → cVec j = 0 := fun j hj ↦ ite_eq_right hj
  have hc_kirch : ∑ j : Fin N, k j * cVec j = 0 := by
    have hkirch := starMixedOperatorLift_kirchhoff φ'
    have hterm : ∀ j : Fin N, k j * edgeH2DerivTraceL zero_lt_one (U j) =
        (Real.sqrt 2 * ω * Real.cos ω) * (k j * cVec j) := fun j ↦ by
      by_cases hj : isDir j
      · have hcj : cVec j = edgeH2DerivTrace0 zero_lt_one (U j) / (ω * Real.sqrt 2) :=
          ite_eq_left hj
        rw [hU_dir j hj, map_smul, edgeH2DerivTraceL_w22Sin, mul_one, smul_eq_mul, hcj]
        field_simp [hω_pos.ne', hsq2]
      · rw [hU_neu j hj, map_zero, mul_zero, hc_supp j hj, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum, mul_eq_zero] at hkirch
    exact hkirch.resolve_left (mul_ne_zero (mul_ne_zero hsq2 hω_pos.ne') hcosω)
  let c : starMixedAltDirGroupSubmodule N NdPos NnPos NdNeg kMinus := ⟨cVec, hc_supp, hc_kirch⟩
  have hφ_eq : (φ : StarL2 L) = starMixedAltDirMode N c.1 n := PiLp.ext fun j ↦ by
    rw [← hU_L2, starMixedH2HatToL2_apply, starMixedAltDirMode_apply]
    by_cases hj : isDir j
    · have hcj : c.1 j = edgeH2DerivTrace0 zero_lt_one (U j) / (ω * Real.sqrt 2) :=
        ite_eq_left hj
      rw [hU_dir j hj, map_smul, map_smul, edgeH2ToH1_w22Sin,
        ← intervalSineHilbertBasis_unit_eq_pseudo n, map_smul, edgeH2ToH1_w22Sin, map_smul,
        smul_smul, hcj]
      congr 1; field_simp [hω_pos.ne', hsq2]
    · rw [hU_neu j hj, map_zero, map_zero, hc_supp j hj, zero_smul]
  refine ⟨c, hφ_eq, fun c' hc' ↦ Subtype.ext <| PiLp.ext fun j ↦ ?_⟩
  have h1 := congrArg (fun x : StarL2 L ↦ x j) (hφ_eq.symm.trans hc')
  rw [starMixedAltDirMode_apply, starMixedAltDirMode_apply] at h1
  have hb_ne : intervalSineHilbertBasis zero_lt_one n ≠ 0 := fun hb0 ↦ by
    have hn := (intervalSineHilbertBasis zero_lt_one).orthonormal.1 n
    rw [hb0, norm_zero] at hn; exact zero_ne_one hn
  exact ((smul_left_injective ℝ hb_ne) h1).symm

/-- Neumann-group weighted zero-sum coefficient submodule for `starMixedEqAltOp`. -/
def starMixedAltNeuGroupSubmodule (N NdPos NnPos NdNeg : ℕ) (kMinus : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  starWeightedGroupZeroSumSubmodule N (fun j : Fin N ↦ ¬ isStarMixedDirEdge NdPos NnPos NdNeg j)
    (starMixedConductivity NdPos NnPos kMinus)

theorem mem_starMixedAltNeuGroupSubmodule_iff {N NdPos NnPos NdNeg NnNeg : ℕ}
    (_hN : NdPos + NnPos + NdNeg + NnNeg = N) {kMinus : ℝ}
    {c : EuclideanSpace ℝ (Fin N)} :
    c ∈ starMixedAltNeuGroupSubmodule N NdPos NnPos NdNeg kMinus ↔
      (∀ j : Fin N, isStarMixedDirEdge NdPos NnPos NdNeg j → c j = 0) ∧
        (∑ j : Fin N with isStarMixedPosNeu NdPos NnPos j, c j) +
          kMinus * (∑ j : Fin N with isStarMixedNegNeu NdPos NnPos NdNeg j, c j) = 0 := by
  rw [starMixedAltNeuGroupSubmodule, mem_starWeightedGroupZeroSumSubmodule_iff]
  simp only [not_not]
  refine and_congr_right fun hsupp ↦ ?_
  have hsplit : ∀ j : Fin N,
      starMixedConductivity NdPos NnPos kMinus j * c j =
        (if isStarMixedPosNeu NdPos NnPos j then c j else 0) +
          (if isStarMixedNegNeu NdPos NnPos NdNeg j then kMinus * c j else 0) := fun j ↦ by
    by_cases hdir : isStarMixedDirEdge NdPos NnPos NdNeg j
    · simp only [isStarMixedDirEdge_iff] at hdir
      simp only [isStarMixedPosNeu_iff, isStarMixedNegNeu_iff, hsupp j
        (isStarMixedDirEdge_iff.mpr hdir)]
      split_ifs <;> try omega
      ring
    · rw [isStarMixedDirEdge_iff] at hdir
      by_cases hlt : j.val < NdPos + NnPos
      · have hp : isStarMixedPosNeu NdPos NnPos j := ⟨by omega, hlt⟩
        have hn : ¬ isStarMixedNegNeu NdPos NnPos NdNeg j := by
          rw [isStarMixedNegNeu_iff]; omega
        simp only [starMixedConductivity_apply, hlt, ↓reduceIte, hp, hn, add_zero, one_mul]
      · have hp : ¬ isStarMixedPosNeu NdPos NnPos j := by
          rw [isStarMixedPosNeu_iff]; omega
        have hn : isStarMixedNegNeu NdPos NnPos NdNeg j := by
          rw [isStarMixedNegNeu_iff]; omega
        simp only [starMixedConductivity_apply, hlt, ↓reduceIte, hp, hn, zero_add]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum]

/-- Dimension of `starMixedAltNeuGroupSubmodule` equals `(NnPos + NnNeg) - 1` when `kMinus ≠ 0`
(in particular `3` on `(2, 2, 2, 2)`, refuting L1328--1334's claimed multiplicity `4`). -/
theorem finrank_starMixedAltNeuGroupSubmodule {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) {kMinus : ℝ} (hkM : kMinus ≠ 0) :
    Module.finrank ℝ (starMixedAltNeuGroupSubmodule N NdPos NnPos NdNeg kMinus) =
      (NnPos + NnNeg) - 1 := by
  rw [starMixedAltNeuGroupSubmodule,
    finrank_starWeightedGroupZeroSumSubmodule _
      (fun j _ ↦ starMixedConductivity_ne_zero_pseudo hkM j),
    card_filter_not_isStarMixedDirEdge hN]

/-- Neumann-group mode `c ⊗ cos((2n + 1) π x / 2)` at eigenvalue `λ = ((2n + 1) π / 2)^2`. -/
def starMixedAltNeuMode (N : ℕ) (c : EuclideanSpace ℝ (Fin N)) (n : ℕ) :
    StarL2 (fun _ : Fin N ↦ (1 : ℝ)) :=
  WithLp.toLp 2 (fun j : Fin N ↦ c j • intervalHalfCosineHilbertBasis zero_lt_one n)

@[simp]
theorem starMixedAltNeuMode_apply (N : ℕ) (c : EuclideanSpace ℝ (Fin N)) (n : ℕ) (j : Fin N) :
    starMixedAltNeuMode N c n j = c j • intervalHalfCosineHilbertBasis zero_lt_one n := (rfl)

/-- Every `c ∈ starMixedAltNeuGroupSubmodule` yields an eigenfunction of `starMixedEqAltOp` at
eigenvalue `λ = ((2n + 1) π / 2)^2`. -/
theorem starMixedAltNeuMode_eigenvector {N NdPos NnPos NdNeg : ℕ} (kMinus : ℝ)
    {c : EuclideanSpace ℝ (Fin N)}
    (hc : c ∈ starMixedAltNeuGroupSubmodule N NdPos NnPos NdNeg kMinus) (n : ℕ) :
    let ψ := starMixedAltNeuMode N c n
    ∃ hmem : ψ ∈ (starMixedEqAltOp N NdPos NnPos NdNeg kMinus).domain,
      starMixedEqAltOp N NdPos NnPos NdNeg kMinus ⟨ψ, hmem⟩ =
        (((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2 • ψ := by
  let L : Fin N → ℝ := fun _ ↦ 1
  let hL : ∀ j : Fin N, 0 < L j := fun _ ↦ zero_lt_one
  let isDir : Fin N → Prop := isStarMixedDirEdge NdPos NnPos NdNeg
  let k : Fin N → ℝ := starMixedConductivity NdPos NnPos kMinus
  let ω : ℝ := ((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2
  let U : StarH2Hat L := fun j ↦ (c j * Real.sqrt 2) • w22CosSub zero_lt_one ω 0
  have hcosω : Real.cos ω = 0 := Real.cos_eq_zero_iff.mpr ⟨n, by simp [ω]⟩
  have hL2 : starMixedH2HatToL2 L U = starMixedAltNeuMode N c n := by
    refine PiLp.ext fun j ↦ ?_
    rw [starMixedH2HatToL2_apply, starMixedAltNeuMode_apply]
    dsimp [U]; rw [mul_smul, map_smul, map_smul, intervalHalfCosineHilbertBasis_unit_eq_pseudo n]
  have htrL : ∀ j, edgeTraceL (hL j) (edgeH2ToH1 (L j) (U j)) = 0 := fun j ↦ by
    dsimp [U]; rw [map_smul, edgeH2ToH1_w22CosSub, map_smul, edgeTraceL_w1pCosSub, sub_zero,
      mul_one, hcosω, smul_zero]
  have htr0 : ∀ j, isDir j →
      edgeTrace0 (hL j) (starMixedH2HatToH1Hat L U j) = 0 := fun j hj ↦ by
    rw [starMixedH2HatToH1Hat_apply]; dsimp [U]
    rw [hc.1 j (not_not.mpr hj), zero_mul, zero_smul, map_zero, map_zero]
  have hneu : ∀ j, ¬ isDir j → edgeH2DerivTrace0 (hL j) (U j) = 0 := fun j _ ↦ by
    dsimp [U]; rw [map_smul, edgeH2DerivTrace0_w22CosSub, mul_zero, Real.sin_zero, mul_zero,
      smul_zero]
  have hkirch : ∑ j : Fin N, k j * edgeH2DerivTraceL (hL j) (U j) = 0 := by
    have hterm : ∀ j : Fin N, k j * edgeH2DerivTraceL (hL j) (U j) =
        (-(Real.sqrt 2 * ω * Real.sin ω)) * (k j * c j) := fun j ↦ by
      dsimp [U]; rw [map_smul, edgeH2DerivTraceL_w22CosSub, sub_zero, mul_one, smul_eq_mul]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [hc.2, mul_zero]
  have hmem : starMixedAltNeuMode N c n ∈
      (starMixedEqAltOp N NdPos NnPos NdNeg kMinus).domain := by
    rw [starMixedAltOperator_domain, ← hL2]
    exact starMixedH2HatToL2_mem_starMixedOperatorDomainSubmodule
      (mem_starH1MixedSubmodule_iff.mpr ⟨fun i j ↦ by
        rw [starMixedH2HatToH1Hat_apply, starMixedH2HatToH1Hat_apply]
        exact (htrL i).trans (htrL j).symm, htr0⟩) hneu hkirch
  refine ⟨hmem, PiLp.ext fun j ↦ ?_⟩
  have hdom : (⟨starMixedAltNeuMode N c n, hmem⟩ :
      (starMixedAltOperator L hL isDir k).domain) =
      ⟨starMixedH2HatToL2 L U, hL2.symm ▸ hmem⟩ := Subtype.ext hL2.symm
  change starMixedAltOperator L hL isDir k ⟨starMixedAltNeuMode N c n, hmem⟩ j = _
  rw [hdom, starMixedAltOperator_apply_of_lift, PiLp.smul_apply, starMixedAltNeuMode_apply]
  dsimp only [L, U]
  rw [map_smul, edgeSecondDerivL2_w22CosSub zero_lt_one ω,
    ← intervalHalfCosineHilbertBasis_unit_eq_pseudo n, map_smul, edgeH2ToH1_w22CosSub _ _,
    map_smul]
  simp only [neg_smul, smul_neg, neg_neg, smul_smul]
  congr 1; dsimp [ω]; ring

/-- Exact classification of the `λ = ((2n + 1) π / 2)^2` eigenspace of `starMixedEqAltOp` when
`1 ≤ NnPos + NnNeg` (in particular on `(2, 2, 2, 2)`, where its dimension is `3`, not `4`). -/
theorem starMixedAltNeuEigenspace_classification {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hNeu : 1 ≤ NnPos + NnNeg) (kMinus : ℝ) (n : ℕ)
    (φ : (starMixedEqAltOp N NdPos NnPos NdNeg kMinus).domain)
    (heig : starMixedEqAltOp N NdPos NnPos NdNeg kMinus φ =
      (((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2 • (φ : StarL2 (fun _ : Fin N ↦ (1 : ℝ)))) :
    ∃! c : starMixedAltNeuGroupSubmodule N NdPos NnPos NdNeg kMinus,
      (φ : StarL2 (fun _ : Fin N ↦ (1 : ℝ))) = starMixedAltNeuMode N c.1 n := by
  let L : Fin N → ℝ := fun _ ↦ 1
  let hL : ∀ j : Fin N, 0 < L j := fun _ ↦ zero_lt_one
  let isDir : Fin N → Prop := isStarMixedDirEdge NdPos NnPos NdNeg
  let k : Fin N → ℝ := starMixedConductivity NdPos NnPos kMinus
  let ω : ℝ := ((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2
  have hω_pos : 0 < ω := by positivity [Real.pi_pos]
  have hcosω : Real.cos ω = 0 := Real.cos_eq_zero_iff.mpr ⟨n, by simp [ω]⟩
  have hsinω : Real.sin ω ≠ 0 := fun hs ↦ by
    have h1 := Real.sin_sq_add_cos_sq ω; rw [hs, hcosω] at h1; norm_num at h1
  let φ' : starMixedOperatorDomainSubmodule L hL isDir k :=
    ⟨φ.1, le_of_eq (starMixedAltOperator_domain L hL isDir k) φ.2⟩
  let U : StarH2Hat L := starMixedOperatorLift φ'
  have hU_L2 : starMixedH2HatToL2 L U = φ.1 := starMixedH2HatToL2_starMixedOperatorLift φ'
  obtain ⟨hcont, hdir0⟩ :=
    mem_starH1MixedSubmodule_iff.mp (starMixedOperatorLift_mem_starH1Mixed φ')
  have hode : ∀ j : Fin N, edgeSecondDerivL2 1 (U j) =
      -(ω ^ 2) • edgeValueL2 1 (edgeH2ToH1 1 (U j)) := fun j ↦ by
    have hj := congrArg (fun x : StarL2 L ↦ x j) heig
    have hj_l2 := congrArg (fun x : StarL2 L ↦ x j) hU_L2
    rw [starMixedAltOperator_apply_coe_eq, PiLp.smul_apply, ← hj_l2, starMixedH2HatToL2_apply,
      neg_eq_iff_eq_neg, ← neg_smul] at hj
    exact hj
  have hU_neu : ∀ j : Fin N, ¬ isDir j →
      U j = edgeTrace0 zero_lt_one (edgeH2ToH1 1 (U j)) • w22CosSub zero_lt_one ω 0 := fun j hj ↦
    eq_smul_w22CosSub_zero_of_edgeH2DerivTrace0_eq_zero zero_lt_one hω_pos.ne' (hode j)
      (starMixedOperatorLift_neumann0 φ' hj)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, ¬ isDir j₀ := by
    rcases Nat.eq_zero_or_pos NnPos with rfl | h1
    · refine ⟨⟨NdPos + NdNeg, by omega⟩, fun hd ↦ ?_⟩
      rcases isStarMixedDirEdge_iff.mp hd with h | h <;> dsimp at h <;> omega
    · refine ⟨⟨NdPos, by omega⟩, fun hd ↦ ?_⟩
      rcases isStarMixedDirEdge_iff.mp hd with h | h <;> dsimp at h <;> omega
  have htrL_zero : ∀ j : Fin N, edgeTraceL zero_lt_one (edgeH2ToH1 1 (U j)) = 0 := fun j ↦ by
    have h1 : edgeTraceL zero_lt_one (edgeH2ToH1 1 (U j)) =
        edgeTraceL zero_lt_one (edgeH2ToH1 1 (U j₀)) := by
      simpa [U, starMixedH2HatToH1Hat_apply] using hcont j j₀
    rw [h1, hU_neu j₀ hj₀, map_smul, map_smul, edgeH2ToH1_w22CosSub, edgeTraceL_w1pCosSub,
      sub_zero, mul_one, hcosω, smul_zero]
  have hU_dir : ∀ j : Fin N, isDir j → U j = 0 := fun j hj ↦ by
    have hsin := eq_smul_w22Sin_of_edgeTrace0_eq_zero zero_lt_one hω_pos.ne' (hode j)
      (by simpa [U, starMixedH2HatToH1Hat_apply] using hdir0 j hj)
    have htr := congrArg (fun u ↦ edgeTraceL zero_lt_one (edgeH2ToH1 1 u)) hsin
    rw [htrL_zero j, map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTraceL_w1pSin, mul_one,
      smul_eq_mul] at htr
    rw [hsin, (mul_eq_zero.mp htr.symm).resolve_right hsinω, zero_smul]
  let cVec : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun j : Fin N ↦
    if ¬ isDir j then edgeTrace0 zero_lt_one (edgeH2ToH1 1 (U j)) / Real.sqrt 2 else 0)
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hc_supp : ∀ j : Fin N, ¬ (¬ isDir j) → cVec j = 0 := fun j hj ↦ ite_eq_right hj
  have hc_kirch : ∑ j : Fin N, k j * cVec j = 0 := by
    have hkirch := starMixedOperatorLift_kirchhoff φ'
    have hterm : ∀ j : Fin N, k j * edgeH2DerivTraceL zero_lt_one (U j) =
        (-(Real.sqrt 2 * ω * Real.sin ω)) * (k j * cVec j) := fun j ↦ by
      by_cases hj : isDir j
      · rw [hU_dir j hj, map_zero, mul_zero, hc_supp j (not_not.mpr hj), mul_zero, mul_zero]
      · have hcj : cVec j = edgeTrace0 zero_lt_one (edgeH2ToH1 1 (U j)) / Real.sqrt 2 :=
          ite_eq_left hj
        rw [hU_neu j hj, map_smul, edgeH2DerivTraceL_w22CosSub, sub_zero, mul_one, smul_eq_mul,
          hcj]
        field_simp [hsq2]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum, mul_eq_zero] at hkirch
    exact hkirch.resolve_left (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hsq2 hω_pos.ne') hsinω))
  let c : starMixedAltNeuGroupSubmodule N NdPos NnPos NdNeg kMinus := ⟨cVec, hc_supp, hc_kirch⟩
  have hφ_eq : (φ : StarL2 L) = starMixedAltNeuMode N c.1 n := PiLp.ext fun j ↦ by
    rw [← hU_L2, starMixedH2HatToL2_apply, starMixedAltNeuMode_apply]
    by_cases hj : isDir j
    · rw [hU_dir j hj, map_zero, map_zero, hc_supp j (not_not.mpr hj), zero_smul]
    · have hcj : c.1 j = edgeTrace0 zero_lt_one (edgeH2ToH1 1 (U j)) / Real.sqrt 2 :=
        ite_eq_left hj
      rw [hU_neu j hj, map_smul, map_smul, edgeH2ToH1_w22CosSub,
        ← intervalHalfCosineHilbertBasis_unit_eq_pseudo n, map_smul, edgeH2ToH1_w22CosSub,
        map_smul, smul_smul, hcj]
      congr 1; field_simp [hsq2]
  refine ⟨c, hφ_eq, fun c' hc' ↦ Subtype.ext <| PiLp.ext fun j ↦ ?_⟩
  have h1 := congrArg (fun x : StarL2 L ↦ x j) (hφ_eq.symm.trans hc')
  rw [starMixedAltNeuMode_apply, starMixedAltNeuMode_apply] at h1
  have hb_ne : intervalHalfCosineHilbertBasis zero_lt_one n ≠ 0 := fun hb0 ↦ by
    have hn := (intervalHalfCosineHilbertBasis zero_lt_one).orthonormal.1 n
    rw [hb0, norm_zero] at hn; exact zero_ne_one hn
  exact ((smul_left_injective ℝ hb_ne) h1).symm

/-- Coupled cotangent-tangent dispersion relation omitted from Section 6.3
(`\tilde A_{\mathrm{mix}}` on `L = 1`):
`(NdPos + kMinus * NdNeg) * cot ω = (NnPos + kMinus * NnNeg) * tan ω`. -/
def IsStarMixedAltCoupledDispersion (NdPos NnPos NdNeg NnNeg : ℕ) (kMinus ω : ℝ) : Prop :=
  0 < ω ∧ Real.sin ω ≠ 0 ∧ Real.cos ω ≠ 0 ∧
    ((NdPos : ℝ) + kMinus * (NdNeg : ℝ)) * (Real.cos ω / Real.sin ω) =
      ((NnPos : ℝ) + kMinus * (NnNeg : ℝ)) * (Real.sin ω / Real.cos ω)

/-- `H²` profile of a coupled cotangent-tangent mode normalized to `U_j(1) = 1`. -/
def starMixedAltCoupledH2 (N NdPos NnPos NdNeg : ℕ) (ω : ℝ) :
    StarH2Hat (fun _ : Fin N ↦ (1 : ℝ)) := fun j ↦
  if isStarMixedDirEdge NdPos NnPos NdNeg j then (1 / Real.sin ω) • w22Sin zero_lt_one ω
  else (1 / Real.cos ω) • w22CosSub zero_lt_one ω 0

/-- `L²` profile of a coupled cotangent-tangent mode (`λ = ω^2 > 0`). -/
def starMixedAltCoupledMode (N NdPos NnPos NdNeg : ℕ) (ω : ℝ) :
    StarL2 (fun _ : Fin N ↦ (1 : ℝ)) :=
  starMixedH2HatToL2 _ (starMixedAltCoupledH2 N NdPos NnPos NdNeg ω)

/-- Every positive root `ω` of `IsStarMixedAltCoupledDispersion` yields a genuine coupled
eigenmode of `starMixedEqAltOp` with eigenvalue `ω ^ 2`. -/
theorem starMixedAltCoupledMode_mem_domain_and_eig {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hN1 : 1 ≤ N) {kMinus ω : ℝ}
    (hdisp : IsStarMixedAltCoupledDispersion NdPos NnPos NdNeg NnNeg kMinus ω) :
    starMixedAltCoupledMode N NdPos NnPos NdNeg ω ≠ 0 ∧
      ∃ hmem : starMixedAltCoupledMode N NdPos NnPos NdNeg ω ∈
          (starMixedEqAltOp N NdPos NnPos NdNeg kMinus).domain,
        starMixedEqAltOp N NdPos NnPos NdNeg kMinus
            ⟨starMixedAltCoupledMode N NdPos NnPos NdNeg ω, hmem⟩ =
          (ω ^ 2) • starMixedAltCoupledMode N NdPos NnPos NdNeg ω := by
  let L : Fin N → ℝ := fun _ ↦ 1
  let hL : ∀ j : Fin N, 0 < L j := fun _ ↦ zero_lt_one
  let isDir : Fin N → Prop := isStarMixedDirEdge NdPos NnPos NdNeg
  let k : Fin N → ℝ := starMixedConductivity NdPos NnPos kMinus
  let U := starMixedAltCoupledH2 N NdPos NnPos NdNeg ω
  obtain ⟨_, hsin, hcos, hcot⟩ := hdisp
  have htrL : ∀ j : Fin N, edgeTraceL zero_lt_one (edgeH2ToH1 1 (U j)) = 1 := fun j ↦ by
    dsimp [U, starMixedAltCoupledH2]; split_ifs
    · rw [map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTraceL_w1pSin, smul_eq_mul, mul_one,
        one_div_mul_cancel hsin]
    · rw [map_smul, map_smul, edgeH2ToH1_w22CosSub, edgeTraceL_w1pCosSub, sub_zero, mul_one,
        smul_eq_mul, one_div_mul_cancel hcos]
  have htr0 : ∀ j : Fin N, isDir j →
      edgeTrace0 zero_lt_one (starMixedH2HatToH1Hat L U j) = 0 := fun j hj ↦ by
    rw [starMixedH2HatToH1Hat_apply]; dsimp [U, starMixedAltCoupledH2]
    rw [ite_eq_left hj, map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTrace0_w1pSin, smul_zero]
  have hneu : ∀ j : Fin N, ¬ isDir j → edgeH2DerivTrace0 zero_lt_one (U j) = 0 := fun j hj ↦ by
    dsimp [U, starMixedAltCoupledH2]; rw [ite_eq_right hj, map_smul,
      edgeH2DerivTrace0_w22CosSub, mul_zero, Real.sin_zero, mul_zero, smul_zero]
  have hkirch : ∑ j : Fin N, k j * edgeH2DerivTraceL zero_lt_one (U j) = 0 := by
    have hterm : ∀ j : Fin N, k j * edgeH2DerivTraceL zero_lt_one (U j) =
        ω * ((if isStarMixedPosDir NdPos j then Real.cos ω / Real.sin ω else 0) +
          (if isStarMixedPosNeu NdPos NnPos j then -(Real.sin ω / Real.cos ω) else 0) +
          (if isStarMixedNegDir NdPos NnPos NdNeg j then
            kMinus * (Real.cos ω / Real.sin ω) else 0) +
          (if isStarMixedNegNeu NdPos NnPos NdNeg j then
            -(kMinus * (Real.sin ω / Real.cos ω)) else 0)) := fun j ↦ by
      have hj_lt := j.isLt
      dsimp [k, U, starMixedAltCoupledH2]
      by_cases hd : isStarMixedDirEdge NdPos NnPos NdNeg j
      · rw [ite_eq_left hd, map_smul, edgeH2DerivTraceL_w22Sin, smul_eq_mul, mul_one]
        simp only [isStarMixedDirEdge_iff] at hd
        simp only [starMixedConductivity_apply, isStarMixedPosDir_iff, isStarMixedPosNeu_iff,
          isStarMixedNegDir_iff, isStarMixedNegNeu_iff]
        split_ifs <;> try omega
        all_goals ring
      · rw [ite_eq_right hd, map_smul, edgeH2DerivTraceL_w22CosSub, sub_zero, mul_one, smul_eq_mul]
        simp only [isStarMixedDirEdge_iff] at hd
        simp only [starMixedConductivity_apply, isStarMixedPosDir_iff, isStarMixedPosNeu_iff,
          isStarMixedNegDir_iff, isStarMixedNegNeu_iff]
        split_ifs <;> try omega
        all_goals ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
    have c1 : (Finset.univ.filter (isStarMixedPosDir NdPos (N := N))).card = NdPos := by
      convert card_filter_fin_Ico_pseudo 0 NdPos (N := N) (by omega) using 2
      ext j; simp [isStarMixedPosDir_iff]
    have c2 : (Finset.univ.filter (isStarMixedPosNeu NdPos NnPos (N := N))).card = NnPos := by
      convert card_filter_fin_Ico_pseudo NdPos (NdPos + NnPos) (N := N) (by omega) using 2
      · ext j; simp [isStarMixedPosNeu_iff]
      · omega
    have c3 : (Finset.univ.filter (isStarMixedNegDir NdPos NnPos NdNeg (N := N))).card = NdNeg := by
      convert card_filter_fin_Ico_pseudo (NdPos + NnPos) (NdPos + NnPos + NdNeg) (N := N)
        (by omega) using 2
      · ext j; simp [isStarMixedNegDir_iff]
      · omega
    have c4 : (Finset.univ.filter (isStarMixedNegNeu NdPos NnPos NdNeg (N := N))).card = NnNeg := by
      convert card_filter_fin_Ico_pseudo (NdPos + NnPos + NdNeg) N (N := N) le_rfl using 2
      · ext j; have hj_lt := j.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isStarMixedNegNeu_iff]; omega
      · omega
    rw [c1, c2, c3, c4]; linear_combination ω * hcot
  have hmem : starMixedAltCoupledMode N NdPos NnPos NdNeg ω ∈
      (starMixedEqAltOp N NdPos NnPos NdNeg kMinus).domain := by
    rw [starMixedAltOperator_domain]
    exact starMixedH2HatToL2_mem_starMixedOperatorDomainSubmodule
      (mem_starH1MixedSubmodule_iff.mpr ⟨fun i j ↦ by
        rw [starMixedH2HatToH1Hat_apply, starMixedH2HatToH1Hat_apply]
        exact (htrL i).trans (htrL j).symm, htr0⟩) hneu hkirch
  refine ⟨fun h0 ↦ ?_, hmem, PiLp.ext fun j ↦ ?_⟩
  · have htr := htrL ⟨0, hN1⟩
    have hU0 : U = 0 := starMixedH2HatToL2_injective L
      (h0.trans (PiLp.ext fun _ ↦ by simp [starMixedH2HatToL2_apply]).symm)
    rw [congrFun hU0 ⟨0, hN1⟩, Pi.zero_apply, map_zero, map_zero] at htr
    exact zero_ne_one htr
  · have hmem' : starMixedH2HatToL2 L U ∈
        (starMixedAltOperator L hL isDir k).domain := hmem
    change starMixedAltOperator L hL isDir k ⟨starMixedH2HatToL2 L U, hmem'⟩ j =
      ((ω ^ 2) • starMixedAltCoupledMode N NdPos NnPos NdNeg ω) j
    rw [starMixedAltOperator_apply_of_lift hmem' j, PiLp.smul_apply, starMixedAltCoupledMode,
      starMixedH2HatToL2_apply]
    dsimp [U, starMixedAltCoupledH2]; split_ifs
    · rw [map_smul, edgeSecondDerivL2_w22Sin, map_smul, map_smul, edgeH2ToH1_w22Sin,
        smul_smul, smul_smul, ← neg_smul]; congr 1; ring
    · rw [map_smul, edgeSecondDerivL2_w22CosSub, map_smul, map_smul, edgeH2ToH1_w22CosSub,
        smul_smul, smul_smul, ← neg_smul]; congr 1; ring

/-- On `(NdPos, NnPos, NdNeg, NnNeg) = (2, 2, 2, 2)` for every `kMinus ≠ -1` and `n : ℕ`,
`ω_n = ((2n + 1) π / 4)` satisfies `IsStarMixedAltCoupledDispersion`, yielding the omitted
coupled eigenvalues `((2n + 1) π / 4)^2` (in particular `π^2 / 16` at `n = 0`). -/
theorem starMixedAltCoupledMode_2222_quarterPi {kMinus : ℝ} (_hk1 : kMinus ≠ -1) (n : ℕ) :
    let ω : ℝ := ((2 * n + 1 : ℕ) : ℝ) * Real.pi / 4
    IsStarMixedAltCoupledDispersion 2 2 2 2 kMinus ω ∧
      starMixedAltCoupledMode 8 2 2 2 ω ≠ 0 ∧
      ∃ hmem : starMixedAltCoupledMode 8 2 2 2 ω ∈ (starMixedEqAltOp 8 2 2 2 kMinus).domain,
        starMixedEqAltOp 8 2 2 2 kMinus ⟨starMixedAltCoupledMode 8 2 2 2 ω, hmem⟩ =
          (ω ^ 2) • starMixedAltCoupledMode 8 2 2 2 ω := by
  intro ω
  have hω_pos : 0 < ω := by positivity [Real.pi_pos]
  have h2ω : 2 * ω = ((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2 := by dsimp [ω]; ring
  have hcos2 : Real.cos (2 * ω) = 0 := Real.cos_eq_zero_iff.mpr ⟨n, by rw [h2ω]; push_cast; ring⟩
  have hsq_eq : Real.cos ω ^ 2 = Real.sin ω ^ 2 := by
    have hd := Real.cos_two_mul ω; rw [hcos2] at hd; linarith [Real.sin_sq_add_cos_sq ω]
  have hsin_ne : Real.sin ω ≠ 0 := fun hs ↦ by
    have h1 := Real.sin_sq_add_cos_sq ω; rw [hs] at h1; norm_num at h1
    rcases h1 with h | h <;> rw [h, hs] at hsq_eq <;> norm_num at hsq_eq
  have hcos_ne : Real.cos ω ≠ 0 := fun hc ↦ by
    have h1 := Real.sin_sq_add_cos_sq ω; rw [hc] at h1; norm_num at h1
    rcases h1 with h | h <;> rw [h, hc] at hsq_eq <;> norm_num at hsq_eq
  have hdisp : IsStarMixedAltCoupledDispersion 2 2 2 2 kMinus ω := by
    refine ⟨hω_pos, hsin_ne, hcos_ne, ?_⟩
    push_cast; congr 1
    rw [div_eq_div_iff hsin_ne hcos_ne]
    nlinarith [hsq_eq]
  obtain ⟨hne, hmem, heig⟩ := starMixedAltCoupledMode_mem_domain_and_eig (N := 8) (NdPos := 2)
    (NnPos := 2) (NdNeg := 2) (NnNeg := 2) rfl (by decide) hdisp
  exact ⟨hdisp, hne, hmem, heig⟩

/-! ### 2. Counterexamples to Section 6.3 errata (`kMinus < 0`) -/

/-- Literal first ansatz in Section 6.3 (`L1330`) at `ω = ((2n + 1) π / 2)` on `(2, 2, 2, 2)`,
putting `sin(ω x)` on Dirichlet edges and constant `1` on Neumann edges. -/
def paperSection63FirstAnsatzH2 (n : ℕ) : StarH2Hat (fun _ : Fin 8 ↦ (1 : ℝ)) := fun j ↦
  let ω : ℝ := ((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2
  if isStarMixedDirEdge 2 2 2 j then w22Sin zero_lt_one ω else w22Affine zero_lt_one 0 1

/-- **Section 6.3 L1330--1333 counterexample**: on `(2, 2, 2, 2)`, the first listed vector at
`L1330` (`paperSection63FirstAnsatzH2 n`) fails `-ψ_j'' = λ ψ_j` on Neumann edges for every
`n : ℕ` (and fails central continuity at `x = 1`, hence `∉ D(Ã_mix)`, for odd `n`), whereas the
three remaining vectors (`L1331--1333`) span the entire `3`-dimensional eigenspace when
`kMinus ≠ 0`. -/
theorem counterexample_section63_L1330_fails (kMinus : ℝ) :
    (∀ n : ℕ,
      (let ω : ℝ := ((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2;
      -(edgeSecondDerivL2 1 (paperSection63FirstAnsatzH2 n 2)) ≠
        (ω ^ 2) • edgeValueL2 1 (edgeH2ToH1 1 (paperSection63FirstAnsatzH2 n 2)) ∧
      ∀ hmem : starMixedH2HatToL2 (fun _ : Fin 8 ↦ (1 : ℝ)) (paperSection63FirstAnsatzH2 n) ∈
          (starMixedEqAltOp 8 2 2 2 kMinus).domain,
        (starMixedEqAltOp 8 2 2 2 kMinus
          ⟨starMixedH2HatToL2 _ (paperSection63FirstAnsatzH2 n), hmem⟩) ≠
          (ω ^ 2) • starMixedH2HatToL2 _ (paperSection63FirstAnsatzH2 n))) ∧
    edgeTraceL zero_lt_one (edgeH2ToH1 1 (paperSection63FirstAnsatzH2 1 0)) ≠
      edgeTraceL zero_lt_one (edgeH2ToH1 1 (paperSection63FirstAnsatzH2 1 2)) ∧
    starMixedH2HatToL2 (fun _ : Fin 8 ↦ (1 : ℝ)) (paperSection63FirstAnsatzH2 1) ∉
      (starMixedEqAltOp 8 2 2 2 kMinus).domain := by
  have h2_eq : ∀ n : ℕ, paperSection63FirstAnsatzH2 n 2 = w22Affine zero_lt_one 0 1 := fun n ↦ by
    dsimp [paperSection63FirstAnsatzH2]
  have h0_eq : ∀ n : ℕ, paperSection63FirstAnsatzH2 n 0 =
      w22Sin zero_lt_one (((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2) := fun n ↦ by
    dsimp [paperSection63FirstAnsatzH2]
  have htr_ne : edgeTraceL zero_lt_one (edgeH2ToH1 1 (paperSection63FirstAnsatzH2 1 0)) ≠
      edgeTraceL zero_lt_one (edgeH2ToH1 1 (paperSection63FirstAnsatzH2 1 2)) := by
    rw [h0_eq 1, h2_eq 1, edgeH2ToH1_w22Sin, edgeTraceL_w1pSin, edgeH2ToH1_w22Affine,
      edgeTraceL_w1pAffine, mul_one, zero_mul, zero_add,
      show ((2 * 1 + 1 : ℕ) : ℝ) * Real.pi / 2 = Real.pi / 2 + Real.pi by push_cast; ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
    norm_num
  refine ⟨fun n ↦ ?_, htr_ne, fun hmem ↦ htr_ne ?_⟩
  · intro ω
    have hω_pos : 0 < ω := by positivity [Real.pi_pos]
    have hode_ne : -(edgeSecondDerivL2 1 (paperSection63FirstAnsatzH2 n 2)) ≠
        (ω ^ 2) • edgeValueL2 1 (edgeH2ToH1 1 (paperSection63FirstAnsatzH2 n 2)) := by
      rw [h2_eq n, edgeSecondDerivL2_w22Affine, neg_zero]
      intro h0
      have h1 : edgeValueL2 1 (edgeH2ToH1 1 (w22Affine zero_lt_one 0 1)) = 0 :=
        (smul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero 2 hω_pos.ne')
      have htr := congrArg (edgeTrace0 zero_lt_one) (ext_edgeValueL2 (h1.trans (map_zero _).symm))
      rw [edgeH2ToH1_w22Affine, edgeTrace0_w1pAffine, map_zero] at htr
      exact one_ne_zero htr
    refine ⟨hode_ne, fun hmem heig ↦ hode_ne ?_⟩
    have hj := congrArg (fun x : StarL2 (fun _ : Fin 8 ↦ (1 : ℝ)) ↦ x 2) heig
    rwa [starMixedAltOperator_apply_of_lift hmem 2, PiLp.smul_apply,
      starMixedH2HatToL2_apply] at hj
  · let ψ' : starMixedOperatorDomainSubmodule (fun _ : Fin 8 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
        (isStarMixedDirEdge 2 2 2) (starMixedConductivity 2 2 kMinus) :=
      ⟨starMixedH2HatToL2 _ (paperSection63FirstAnsatzH2 1),
        le_of_eq (starMixedAltOperator_domain _ _ _ _) hmem⟩
    have hcont := (mem_starH1MixedSubmodule_iff.mp (starMixedOperatorLift_mem_starH1Mixed ψ')).1 0 2
    rwa [starMixedH2HatToH1Hat_apply, starMixedH2HatToH1Hat_apply,
      starMixedOperatorLift_eq_of_eq rfl] at hcont

/-- **Section 6.3 L1328--1334 multiplicity & completeness counterexample**: on `(2, 2, 2, 2)` for
every `kMinus ∉ {-1, 0}`:
1. The true eigenspace at `λ = π^2 / 4` has dimension `3` (not `4`).
2. The span `S` of all Dirichlet-group modes (`λ = ((n + 1) π)^2`) and all Neumann-group modes
   (`λ = ((2n + 1) π / 2)^2`) is not dense in `StarEqL2 8`, and the coupled mode at `λ = π^2 / 16`
   does not lie in `S.topologicalClosure`. -/
theorem counterexample_section63_multiplicity_and_non_dense_2222 {kMinus : ℝ}
    (hk0 : kMinus ≠ 0) (hk1 : kMinus ≠ -1) :
    Module.finrank ℝ (starMixedAltNeuGroupSubmodule 8 2 2 2 kMinus) = 3 ∧
    let S : Submodule ℝ (StarL2 (fun _ : Fin 8 ↦ (1 : ℝ))) :=
      Submodule.span ℝ
        ({x | ∃ (c : starMixedAltDirGroupSubmodule 8 2 2 2 kMinus) (n : ℕ),
            starMixedAltDirMode 8 c.1 n = x} ∪
         {x | ∃ (c : starMixedAltNeuGroupSubmodule 8 2 2 2 kMinus) (n : ℕ),
            starMixedAltNeuMode 8 c.1 n = x})
    ¬ Dense (S : Set (StarL2 (fun _ : Fin 8 ↦ (1 : ℝ)))) ∧
      starMixedAltCoupledMode 8 2 2 2 (Real.pi / 4) ∉ S.topologicalClosure := by
  refine ⟨by rw [finrank_starMixedAltNeuGroupSubmodule (N := 8) (NnNeg := 2) rfl hk0], ?_⟩
  intro S
  let wDir : StarL2 (fun _ : Fin 8 ↦ (1 : ℝ)) := WithLp.toLp 2 (fun j : Fin 8 ↦
    if isStarMixedDirEdge 2 2 2 j then
      starMixedConductivity 2 2 kMinus j • edgeValueL2 1 (w1pAffine zero_lt_one 0 1)
    else 0)
  have hwDir_orth : ∀ u ∈ S, ⟪wDir, u⟫_ℝ = 0 := by
    have hle : S ≤ LinearMap.ker (innerSL ℝ wDir).toLinearMap := by
      rw [Submodule.span_le]
      rintro x (⟨c, n, rfl⟩ | ⟨c, n, rfl⟩)
      · change ⟪wDir, starMixedAltDirMode 8 c.1 n⟫_ℝ = 0
        rw [inner_starL2_eq_sum]
        have hterm : ∀ j : Fin 8, ⟪wDir j, starMixedAltDirMode 8 c.1 n j⟫_ℝ =
            ⟪edgeValueL2 1 (w1pAffine zero_lt_one 0 1), intervalSineHilbertBasis zero_lt_one n⟫_ℝ *
              (starMixedConductivity 2 2 kMinus j * c.1 j) := fun j ↦ by
          by_cases hd : isStarMixedDirEdge 2 2 2 j
          · have hw : wDir j = starMixedConductivity 2 2 kMinus j •
                edgeValueL2 1 (w1pAffine zero_lt_one 0 1) := ite_eq_left hd
            rw [hw, starMixedAltDirMode_apply, inner_smul_left, inner_smul_right,
              RCLike.conj_to_real]; ring
          · have hw : wDir j = 0 := ite_eq_right hd
            rw [hw, inner_zero_left, c.2.1 j hd, mul_zero, mul_zero]
        simp_rw [hterm, ← Finset.mul_sum, c.2.2, mul_zero]
      · change ⟪wDir, starMixedAltNeuMode 8 c.1 n⟫_ℝ = 0
        rw [inner_starL2_eq_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hd : isStarMixedDirEdge 2 2 2 j
        · rw [starMixedAltNeuMode_apply, c.2.1 j (not_not.mpr hd), zero_smul, inner_zero_right]
        · have hw : wDir j = 0 := ite_eq_right hd
          rw [hw, inner_zero_left]
    exact fun u hu ↦ hle hu
  let ψC := starMixedAltCoupledMode 8 2 2 2 (Real.pi / 4)
  have hwDir_ψC : ⟪wDir, ψC⟫_ℝ ≠ 0 := by
    rw [inner_starL2_eq_sum]
    have hsum : (∑ j : Fin 8, ⟪wDir j, ψC j⟫_ℝ) =
        (2 + 2 * kMinus) * ((1 / Real.sin (Real.pi / 4)) *
          ⟪edgeValueL2 1 (w1pAffine zero_lt_one 0 1),
            edgeValueL2 1 (w1pSin zero_lt_one (Real.pi / 4))⟫_ℝ) := by
      have hterm : ∀ j : Fin 8, ⟪wDir j, ψC j⟫_ℝ =
          (if isStarMixedDirEdge 2 2 2 j then starMixedConductivity 2 2 kMinus j else 0) *
            ((1 / Real.sin (Real.pi / 4)) *
              ⟪edgeValueL2 1 (w1pAffine zero_lt_one 0 1),
                edgeValueL2 1 (w1pSin zero_lt_one (Real.pi / 4))⟫_ℝ) := fun j ↦ by
        by_cases hd : isStarMixedDirEdge 2 2 2 j
        · have hw : wDir j = starMixedConductivity 2 2 kMinus j •
              edgeValueL2 1 (w1pAffine zero_lt_one 0 1) := ite_eq_left hd
          have hψ : ψC j = (1 / Real.sin (Real.pi / 4)) •
              edgeValueL2 1 (w1pSin zero_lt_one (Real.pi / 4)) := by
            change starMixedH2HatToL2 (fun _ : Fin 8 ↦ (1 : ℝ))
              (starMixedAltCoupledH2 8 2 2 2 (Real.pi / 4)) j = _
            rw [starMixedH2HatToL2_apply]; dsimp [starMixedAltCoupledH2]
            rw [ite_eq_left hd, map_smul, edgeH2ToH1_w22Sin, map_smul]
          rw [hw, hψ, ite_eq_left hd, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        · have hw : wDir j = 0 := ite_eq_right hd
          rw [hw, ite_eq_right hd, inner_zero_left, zero_mul]
      simp_rw [hterm, ← Finset.sum_mul]
      congr 1; rw [Fin.sum_univ_eight]
      norm_num [isStarMixedDirEdge_iff, starMixedConductivity_apply]; ring
    rw [hsum]
    have hk_ne : 2 + 2 * kMinus ≠ 0 := fun h ↦ hk1 (by linarith)
    have hsin_ne : 1 / Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
    have hint_pos : 0 < ⟪edgeValueL2 1 (w1pAffine zero_lt_one 0 1),
        edgeValueL2 1 (w1pSin zero_lt_one (Real.pi / 4))⟫_ℝ := by
      rw [inner_edgeL2_eq_setIntegral]
      have hae : (fun x : ℝ ↦ (edgeValueL2 1 (w1pAffine zero_lt_one 0 1) : ℝ → ℝ) x *
            (edgeValueL2 1 (w1pSin zero_lt_one (Real.pi / 4)) : ℝ →
              ℝ) x) =ᵐ[volume.restrict (Ioo 0 1)]
          fun x ↦ Real.sin (Real.pi / 4 * x) := by
        filter_upwards [edgeValueL2_w1pAffine_ae zero_lt_one 0 1,
          edgeValueL2_w1pSin_ae zero_lt_one (Real.pi / 4)] with x h1 h2
        rw [h1, h2]; ring
      rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
      refine intervalIntegral.integral_pos zero_lt_one
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
        (fun x hx ↦ Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by positivity) hx.1.le)
          (by nlinarith [Real.pi_pos, hx.2]))
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])⟩
    exact mul_ne_zero hk_ne (mul_ne_zero hsin_ne hint_pos.ne')
  have hnot_cl : ψC ∉ S.topologicalClosure := fun hcl ↦ hwDir_ψC <|
    (isClosed_eq (innerSL ℝ wDir).continuous continuous_const).closure_subset_iff.mpr hwDir_orth hcl
  exact ⟨fun hd ↦ hnot_cl (by rw [Submodule.dense_iff_topologicalClosure_eq_top.mp hd]; trivial),
    hnot_cl⟩

end Papers.arxiv_2407_06661
