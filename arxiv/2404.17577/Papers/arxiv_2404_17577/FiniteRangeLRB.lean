module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2404_17577.DecayBounds
public import Papers.arxiv_2404_17577.LocalAlgebra
public import Papers.arxiv_2404_17577.Setup
public import Papers.arxiv_2404_17577.SpinSystem

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric B. Roon, Robert Sims, "On
   Quasi-Locality and Decay of Correlations for Long-Range Models of Open Quantum Spin Systems",
   arXiv:2404.17577, https://arxiv.org/abs/2404.17577, DOI:
   https://doi.org/10.1088/1751-8121/ad8609. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Finite-Range and NVZ Lieb–Robinson Bounds (`arxiv-2404.17577`)

Section 2.2 finite-range approximate and full finite-volume Lieb–Robinson bounds:
- Contractive `extendMap` norm bounds without site nonemptiness (`norm_extendMap_le`,
  `norm_extendMap_apply_le`) and empty-support vanishing helpers.
- `thm_appLRB` (`thm:appLRB`, `(344)`): finite-range Lieb–Robinson bound for `T_t^{Λ, R}`.
- `thm_NVZ_LRB` (`thm:NVZ_LRB`, `(418)`): full finite-volume Lieb–Robinson bound via saturation.

## Source correspondence

Cites `RoonSims_26.04.2024.tex` (`arXiv:2404.17577`):
- `\label{thm:appLRB}`, `(344)`: `thm_appLRB`.
- `\label{thm:NVZ_LRB}`, `(418)`: `thm_NVZ_LRB`.

## Formalization Notes

None in `thm:appLRB` or `thm:NVZ_LRB`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder
open Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_2404_17577

/-! ### 1. Contractive norm helpers, empty-support vanishing, and `C_A(Z, t)` -/

section Helpers

private def reindexCStarMatrix {α β A : Type*} [Fintype α] [Fintype β]
    [NonUnitalCStarAlgebra A] (e : α ≃ β) :
    CStarMatrix α α A ≃⋆ₐ[ℂ] CStarMatrix β β A where
  toFun M := CStarMatrix.ofMatrix <| Matrix.of fun b₁ b₂ ↦ M (e.symm b₁) (e.symm b₂)
  invFun N := CStarMatrix.ofMatrix <| Matrix.of fun a₁ a₂ ↦ N (e a₁) (e a₂)
  left_inv M := by ext a₁ a₂; simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  right_inv N := by ext b₁ b₂; simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  map_mul' M₁ M₂ := by
    ext b₁ b₂
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.mul_apply]
    exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
  map_add' _ _ := by ext; simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  map_smul' _ _ := by ext; simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  map_star' _ := by ext; simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.star_apply]

private def mapBlockEquiv {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*} [∀ x, Fintype (S x)]
    (n : ℕ) {Z Λ : Finset Γ} (h : Z ⊆ Λ) :
    CStarMatrix (Fin n) (Fin n) (LocalAlg S Λ) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin n) (Fin n)
        (CStarMatrix (ConfigComp S Z Λ) (ConfigComp S Z Λ) (LocalAlg S Z)) where
  toFun A := A.map (blockSplitEquiv h)
  invFun B := B.map (blockSplitEquiv h).symm
  left_inv A := CStarMatrix.ext fun i j ↦ (blockSplitEquiv h).left_inv (A i j)
  right_inv B := CStarMatrix.ext fun i j ↦ (blockSplitEquiv h).right_inv (B i j)
  map_mul' A B := by
    ext i j; simp only [CStarMatrix.map_apply, CStarMatrix.mul_apply, map_sum, map_mul]
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp
  map_star' _ := by ext i j; simp [CStarMatrix.star_apply]

private def flatBlockEquiv {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*} [∀ x, Fintype (S x)]
    (n : ℕ) {Z Λ : Finset Γ} (h : Z ⊆ Λ) :
    CStarMatrix (Fin n) (Fin n) (LocalAlg S Λ) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (Fintype.card (Fin n × ConfigComp S Z Λ)))
        (Fin (Fintype.card (Fin n × ConfigComp S Z Λ))) (LocalAlg S Z) :=
  (mapBlockEquiv n h).trans
    (CStarMatrix.blockNonUnitalStarAlgEquiv.trans (reindexCStarMatrix (Fintype.equivFin _)))

private lemma flatBlockEquiv_apply {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] (n : ℕ) {Z Λ : Finset Γ} (h : Z ⊆ Λ)
    (M : CStarMatrix (Fin n) (Fin n) (LocalAlg S Λ))
    (p q : Fin (Fintype.card (Fin n × ConfigComp S Z Λ))) :
    let e := Fintype.equivFin (Fin n × ConfigComp S Z Λ)
    flatBlockEquiv n h M p q =
      blockSplitEquiv h (M (e.symm p).1 (e.symm q).1) (e.symm p).2 (e.symm q).2 := by
  simp [flatBlockEquiv, mapBlockEquiv, reindexCStarMatrix,
    CStarMatrix.ofMatrix_apply, Matrix.of_apply]

/-- Complete boundedness contractivity `‖extendMap h Φ‖ ≤ ‖Φ‖` without nonemptiness of `S`. -/
lemma norm_extendMap_le {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] {Z Λ : Finset Γ} (h : Z ⊆ Λ)
    (Φ : CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z)) :
    ‖extendMap h Φ‖ ≤ ‖Φ‖ := by
  classical
  refine (CompletelyBoundedMap.norm_le_iff (extendMap h Φ) (norm_nonneg Φ)).mpr fun n ↦ ?_
  refine (ContinuousLinearMap.norm_opAmplify_le_iff _ (norm_nonneg Φ)).mpr fun x ↦ ?_
  rw [CStarAlgebra.cstar_matrixNorm_eq, CStarAlgebra.cstar_matrixNorm_eq]
  let M : CStarMatrix (Fin n) (Fin n) (LocalAlg S Λ) := CStarMatrix.ofMatrix x
  have hxmap : CStarMatrix.ofMatrix (x.map (extendMap h Φ).toContinuousLinearMap) =
      M.map (extendMap h Φ) := CStarMatrix.ext fun _ _ ↦ rfl
  rw [hxmap]
  let φ := flatBlockEquiv (S := S) n h
  have hmap : φ (M.map (extendMap h Φ)) = (φ M).map Φ := by
    refine CStarMatrix.ext fun p q ↦ ?_
    rw [CStarMatrix.map_apply, flatBlockEquiv_apply, flatBlockEquiv_apply, CStarMatrix.map_apply]
    simp [extendMap_apply]
  have hcb := Φ.matrixNorm_map_le (Fintype.card (Fin n × ConfigComp S Z Λ))
    (Fintype.card (Fin n × ConfigComp S Z Λ)) (CStarMatrix.ofMatrix.symm (φ M))
  rw [CStarAlgebra.cstar_matrixNorm_eq, CStarAlgebra.cstar_matrixNorm_eq,
    Equiv.apply_symm_apply] at hcb
  have hNeq : CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm (φ M)).map Φ) = (φ M).map Φ :=
    CStarMatrix.ext fun _ _ ↦ rfl
  rw [← StarAlgEquiv.norm_map φ (M.map (extendMap h Φ)), ← StarAlgEquiv.norm_map φ M, hmap, ← hNeq]
  exact hcb

/-- Pointwise norm bound `‖extendMap h Φ M‖ ≤ ‖Φ‖ * ‖M‖`. -/
lemma norm_extendMap_apply_le {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] {Z Λ : Finset Γ} (h : Z ⊆ Λ)
    (Φ : CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z)) (M : LocalAlg S Λ) :
    ‖extendMap h Φ M‖ ≤ ‖Φ‖ * ‖M‖ :=
  ((extendMap h Φ).toContinuousLinearMap.le_opNorm M).trans
    (mul_le_mul_of_nonneg_right
      ((CompletelyBoundedMap.norm_coe_le_norm _).trans (norm_extendMap_le h Φ)) (norm_nonneg M))

private lemma extendMap_smul_cb {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] {Z Λ : Finset Γ} (h : Z ⊆ Λ) (c : ℂ)
    (Φ : CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z)) (M : LocalAlg S Λ) :
    extendMap h (c • Φ) M = c • extendMap h Φ M := by
  ext σ τ
  rw [extendMap_apply_entry, CStarMatrix.smul_apply, extendMap_apply_entry, smul_eq_mul]
  rfl

private lemma config_empty_subsingleton {Γ : Type*} {S : Γ → Type*}
    (σ τ : Config S (∅ : Finset Γ)) : σ = τ :=
  funext fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)

/-- Every observable supported on `∅` is a scalar multiple of the identity `1`. -/
lemma localAlg_empty_eq_smul_one {Γ : Type*} {S : Γ → Type*}
    (A : LocalAlg S (∅ : Finset Γ)) :
    let σ₀ : Config S (∅ : Finset Γ) := fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)
    A = A σ₀ σ₀ • (1 : LocalAlg S (∅ : Finset Γ)) := by
  intro σ₀
  ext σ τ
  rw [CStarMatrix.smul_apply, CStarMatrix.one_apply, smul_eq_mul,
    ite_eq_left_iff.mpr fun hne ↦ absurd (config_empty_subsingleton σ τ) hne, mul_one,
    config_empty_subsingleton σ σ₀, config_empty_subsingleton τ σ₀]

/-- `qdsSubSemigroup` fixes observables supported on `∅` (as scalar multiples of `1`). -/
lemma qdsSubSemigroup_localInclusion_empty {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (s : Finset (Finset Γ)) (t : ℝ)
    (hX : (∅ : Finset Γ) ⊆ Λ) (A : LocalAlg S (∅ : Finset Γ)) :
    qdsSubSemigroup ℒ Λ s t (localInclusion hX A) = localInclusion hX A := by
  let σ₀ : Config S (∅ : Finset Γ) := fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)
  have hA : A = A σ₀ σ₀ • (1 : LocalAlg S (∅ : Finset Γ)) := localAlg_empty_eq_smul_one A
  rw [hA, map_smul, map_one, map_smul, qdsSubSemigroup_one]

/-- Extending a `CB_0` map on `Y` annihilates evolved observables supported on `∅`. -/
lemma extendMap_qdsSubSemigroup_empty_left {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (s : Finset (Finset Γ)) (t : ℝ)
    {Y : Finset Γ} (hX : (∅ : Finset Γ) ⊆ Λ) (hY : Y ⊆ Λ)
    (A : LocalAlg S (∅ : Finset Γ))
    (K : CompletelyBoundedMap ℂ (LocalAlg S Y) (LocalAlg S Y)) (hK : IsCBZero K) :
    extendMap hY K (qdsSubSemigroup ℒ Λ s t (localInclusion hX A)) = 0 := by
  let σ₀ : Config S (∅ : Finset Γ) := fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)
  have hA : A = A σ₀ σ₀ • (1 : LocalAlg S (∅ : Finset Γ)) := localAlg_empty_eq_smul_one A
  rw [qdsSubSemigroup_localInclusion_empty, hA, map_smul, map_one, map_smul,
    extendMap_one_eq_zero hY K ((isCBZero_iff K).mp hK), smul_zero]

/-- Extending a `CB_0` map supported on `∅` yields the zero map. -/
lemma extendMap_empty_right {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    {Λ : Finset Γ} (hY : (∅ : Finset Γ) ⊆ Λ)
    (K : CompletelyBoundedMap ℂ (LocalAlg S (∅ : Finset Γ)) (LocalAlg S (∅ : Finset Γ)))
    (hK : IsCBZero K) (M : LocalAlg S Λ) :
    extendMap hY K M = 0 := by
  have hK0 : K = 0 := by
    refine CompletelyBoundedMap.ext fun B ↦ ?_
    let σ₀ : Config S (∅ : Finset Γ) := fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)
    have hB : B = B σ₀ σ₀ • (1 : LocalAlg S (∅ : Finset Γ)) := localAlg_empty_eq_smul_one B
    rw [hB, map_smul, (isCBZero_iff K).mp hK, smul_zero, CompletelyBoundedMap.zero_apply]
  rw [hK0, extendMap_zero, CompletelyBoundedMap.zero_apply]

private abbrev CBZeroBall {Γ : Type*} [DecidableEq Γ] (S : Γ → Type*)
    [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] (Z : Finset Γ) :=
  { G : CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z) // IsCBZero G ∧ ‖G‖ ≤ 1 }

private lemma nonempty_cbZeroBall {Γ : Type*} [DecidableEq Γ] (S : Γ → Type*)
    [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] (Z : Finset Γ) :
    Nonempty (CBZeroBall S Z) :=
  ⟨⟨0, (isCBZero_iff 0).mpr rfl, by simp⟩⟩

private def cA {Γ : Type*} [MetricSpace Γ] [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (R : ℝ)
    {X : Finset Γ} (hX : X ⊆ Λ) (A : LocalAlg S X) (Z : Finset Γ) (t : ℝ) : ℝ :=
  if hZ : Z ⊆ Λ then
    ⨆ G : CBZeroBall S Z,
      ‖extendMap hZ G.1 (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A))‖
  else 0

private lemma cA_eq_iSup {Γ : Type*} [MetricSpace Γ] [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (R : ℝ)
    {X Z : Finset Γ} (hX : X ⊆ Λ) (hZ : Z ⊆ Λ) (A : LocalAlg S X) (t : ℝ) :
    cA ℒ Λ R hX A Z t =
      ⨆ G : CBZeroBall S Z,
        ‖extendMap hZ G.1 (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A))‖ := by
  simp [cA, hZ]

private lemma cA_bddAbove {Γ : Type*} [MetricSpace Γ] [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (R : ℝ)
    {X Z : Finset Γ} (hX : X ⊆ Λ) (hZ : Z ⊆ Λ) (A : LocalAlg S X) (t : ℝ) :
    BddAbove (Set.range fun G : CBZeroBall S Z ↦
      ‖extendMap hZ G.1 (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A))‖) := by
  refine ⟨‖qdsApproxSemigroup ℒ Λ R t (localInclusion hX A)‖, ?_⟩
  rintro _ ⟨G, rfl⟩
  calc ‖extendMap hZ G.1 (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A))‖
      ≤ ‖G.1‖ * ‖qdsApproxSemigroup ℒ Λ R t (localInclusion hX A)‖ :=
        norm_extendMap_apply_le hZ G.1 _
    _ ≤ 1 * ‖qdsApproxSemigroup ℒ Λ R t (localInclusion hX A)‖ :=
        mul_le_mul_of_nonneg_right G.2.2 (norm_nonneg _)
    _ = ‖qdsApproxSemigroup ℒ Λ R t (localInclusion hX A)‖ := one_mul _

private lemma cA_le_norm {Γ : Type*} [MetricSpace Γ] [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (R : ℝ)
    {X : Finset Γ} (hX : X ⊆ Λ) (A : LocalAlg S X) (Z : Finset Γ) {t : ℝ} (ht : 0 ≤ t) :
    cA ℒ Λ R hX A Z t ≤ ‖A‖ := by
  by_cases hZ : Z ⊆ Λ
  · have : Nonempty (CBZeroBall S Z) := nonempty_cbZeroBall S Z
    rw [cA_eq_iSup ℒ Λ R hX hZ A t]
    refine ciSup_le fun G ↦ ?_
    calc ‖extendMap hZ G.1 (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A))‖
        ≤ ‖G.1‖ * ‖qdsApproxSemigroup ℒ Λ R t (localInclusion hX A)‖ :=
          norm_extendMap_apply_le hZ G.1 _
      _ ≤ 1 * ‖qdsApproxSemigroup ℒ Λ R t (localInclusion hX A)‖ :=
          mul_le_mul_of_nonneg_right G.2.2 (norm_nonneg _)
      _ = ‖qdsApproxSemigroup ℒ Λ R t (localInclusion hX A)‖ := one_mul _
      _ ≤ ‖localInclusion hX A‖ := norm_qdsApproxSemigroup_apply_le ℒ Λ R ht _
      _ ≤ ‖A‖ := NonUnitalStarAlgHom.norm_apply_le (localInclusion hX) A
  · simp [cA, hZ, norm_nonneg]

private lemma cA_zero_le {Γ : Type*} [MetricSpace Γ] [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (R : ℝ)
    {X : Finset Γ} (hX : X ⊆ Λ) (A : LocalAlg S X) (Z : Finset Γ) :
    cA ℒ Λ R hX A Z 0 ≤ if Disjoint Z X then 0 else ‖A‖ := by
  split_ifs with hdisj
  · by_cases hZ : Z ⊆ Λ
    · have : Nonempty (CBZeroBall S Z) := nonempty_cbZeroBall S Z
      rw [cA_eq_iSup ℒ Λ R hX hZ A 0]
      refine ciSup_le fun G ↦ ?_
      rw [qdsApproxSemigroup_def, qdsSubSemigroup_zero, CompletelyBoundedMap.one_apply,
        extendMap_localInclusion_eq_zero_of_disjoint hX hZ hdisj.symm G.1
          ((isCBZero_iff G.1).mp G.2.1) A,
        norm_zero]
    · simp [cA, hZ]
  · exact cA_le_norm ℒ Λ R hX A Z le_rfl

private lemma norm_extendMap_le_mul_cA {Γ : Type*} [MetricSpace Γ] [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (R : ℝ)
    {X Z : Finset Γ} (hX : X ⊆ Λ) (hZ : Z ⊆ Λ) (A : LocalAlg S X)
    (Φ : CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z)) (hΦ : IsCBZero Φ) (t : ℝ) :
    ‖extendMap hZ Φ (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A))‖ ≤
      ‖Φ‖ * cA ℒ Λ R hX A Z t := by
  by_cases hΦ0 : Φ = 0
  · subst hΦ0; simp
  have hnorm_pos : 0 < ‖Φ‖ := norm_pos_iff.mpr hΦ0
  let G : CBZeroBall S Z :=
    ⟨(‖Φ‖⁻¹ : ℂ) • Φ, by
      rw [isCBZero_iff, CompletelyBoundedMap.smul_apply, (isCBZero_iff Φ).mp hΦ, smul_zero],
      by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
          inv_mul_cancel₀ hnorm_pos.ne']⟩
  have hle : ‖extendMap hZ G.1 (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A))‖ ≤
      cA ℒ Λ R hX A Z t := by
    rw [cA_eq_iSup ℒ Λ R hX hZ A t]
    exact le_ciSup (cA_bddAbove ℒ Λ R hX hZ A t) G
  have hscale : ‖extendMap hZ G.1 (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A))‖ =
      ‖Φ‖⁻¹ * ‖extendMap hZ Φ (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A))‖ := by
    dsimp [G]
    rw [extendMap_smul_cb, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hnorm_pos.le]
  rw [hscale] at hle
  have hmul := mul_le_mul_of_nonneg_left hle hnorm_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul] at hmul

private lemma continuous_cA {Γ : Type*} [MetricSpace Γ] [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (R : ℝ)
    {X : Finset Γ} (hX : X ⊆ Λ) (A : LocalAlg S X) (Z : Finset Γ) :
    Continuous fun t : ℝ ↦ cA ℒ Λ R hX A Z t := by
  by_cases hZ : Z ⊆ Λ
  · have : Nonempty (CBZeroBall S Z) := nonempty_cbZeroBall S Z
    have hT_cont : Continuous fun t : ℝ ↦ qdsApproxSemigroup ℒ Λ R t (localInclusion hX A) := by
      simp_rw [qdsApproxSemigroup_def]
      exact continuous_iff_continuousAt.mpr fun u ↦
        (hasDerivAt_qdsSubSemigroup ℒ Λ _ u (localInclusion hX A)).continuousAt
    refine Metric.continuous_iff.mpr fun t₀ ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hT_cont t₀ ε hε
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have hpt : ∀ (u₁ u₂ : ℝ), cA ℒ Λ R hX A Z u₁ ≤ cA ℒ Λ R hX A Z u₂ +
        ‖qdsApproxSemigroup ℒ Λ R u₁ (localInclusion hX A) -
          qdsApproxSemigroup ℒ Λ R u₂ (localInclusion hX A)‖ := fun u₁ u₂ ↦ by
      rw [cA_eq_iSup ℒ Λ R hX hZ A u₁]
      refine ciSup_le fun G ↦ ?_
      have h1 : ‖extendMap hZ G.1 (qdsApproxSemigroup ℒ Λ R u₁ (localInclusion hX A))‖ ≤
          ‖extendMap hZ G.1 (qdsApproxSemigroup ℒ Λ R u₂ (localInclusion hX A))‖ +
          ‖extendMap hZ G.1 (qdsApproxSemigroup ℒ Λ R u₁ (localInclusion hX A) -
            qdsApproxSemigroup ℒ Λ R u₂ (localInclusion hX A))‖ := by
        rw [map_sub]; exact norm_le_norm_add_norm_sub' _ _
      have h2 : ‖extendMap hZ G.1 (qdsApproxSemigroup ℒ Λ R u₁ (localInclusion hX A) -
            qdsApproxSemigroup ℒ Λ R u₂ (localInclusion hX A))‖ ≤
          ‖qdsApproxSemigroup ℒ Λ R u₁ (localInclusion hX A) -
            qdsApproxSemigroup ℒ Λ R u₂ (localInclusion hX A)‖ :=
        (norm_extendMap_apply_le hZ G.1 _).trans
          ((mul_le_mul_of_nonneg_right G.2.2 (norm_nonneg _)).trans_eq (one_mul _))
      have hsup : ‖extendMap hZ G.1 (qdsApproxSemigroup ℒ Λ R u₂ (localInclusion hX A))‖ ≤
          cA ℒ Λ R hX A Z u₂ := by
        rw [cA_eq_iSup ℒ Λ R hX hZ A u₂]
        exact le_ciSup (cA_bddAbove ℒ Λ R hX hZ A u₂) G
      linarith
    have hdiff : ‖qdsApproxSemigroup ℒ Λ R t (localInclusion hX A) -
        qdsApproxSemigroup ℒ Λ R t₀ (localInclusion hX A)‖ < ε := by
      simpa [dist_eq_norm] using hball t ht
    have h1 := hpt t t₀
    have h2 := hpt t₀ t
    rw [norm_sub_rev] at h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have hzero : (fun t : ℝ ↦ cA ℒ Λ R hX A Z t) = fun _ ↦ 0 := by ext t; simp [cA, hZ]
    exact hzero ▸ continuous_const

private lemma continuous_cb_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] {Φ : ℝ → CompletelyBoundedMap ℂ E E} {g : ℝ → E}
    (hΦ : Continuous Φ) (hg : Continuous g) : Continuous fun u : ℝ ↦ Φ u (g u) := by
  let evalB : CompletelyBoundedMap ℂ E E × E → E := fun p ↦ p.1 p.2
  have hb : IsBoundedBilinearMap ℂ evalB :=
    { add_left := fun _ _ _ ↦ rfl
      smul_left := fun _ _ _ ↦ rfl
      add_right := fun x _ _ ↦ map_add x _ _
      smul_right := fun c x y ↦ map_smul x c y
      bound := ⟨1, one_pos, fun x y ↦ by
        rw [one_mul]
        exact (x.toContinuousLinearMap.le_opNorm y).trans
          (mul_le_mul_of_nonneg_right (CompletelyBoundedMap.norm_coe_le_norm x) (norm_nonneg y))⟩ }
  exact hb.continuous.comp (hΦ.prodMk hg)

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun u : ℝ ↦ ∑ i ∈ s, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) (a b : ℝ) :
    ∫ u in a..b, ∑ i ∈ s, f i u = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add ((hf i (Finset.mem_insert_self i s)).intervalIntegrable a b)
      ((continuous_sum_finset s f fun j hj ↦
        hf j (Finset.mem_insert_of_mem hj)).intervalIntegrable a b),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

private lemma intervalIntegral_pow_div_factorial (n : ℕ) (t : ℝ) :
    ∫ u in (0 : ℝ)..t, u ^ n / (n.factorial : ℝ) = t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  let F : ℝ → ℝ := fun u ↦ u ^ (n + 1) / ((n + 1).factorial : ℝ)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F (u ^ n / (n.factorial : ℝ)) u :=
    fun u _ ↦ by
      refine ((hasDerivAt_pow (n + 1) u).div_const ((n + 1).factorial : ℝ)).congr_deriv ?_
      rw [Nat.factorial_succ]; push_cast
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp
  have hcont : Continuous fun u : ℝ ↦ u ^ n / (n.factorial : ℝ) :=
    (continuous_pow n).div_const _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)]
  simp [F]

private lemma cA_integral_ineq {Γ : Type*} [MetricSpace Γ] [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (R : ℝ)
    {X Z : Finset Γ} (hX : X ⊆ Λ) (hZ : Z ⊆ Λ) (A : LocalAlg S X) {t : ℝ} (ht : 0 ≤ t) :
    let sR := Λ.powerset.filter fun W ↦ setDiam W ≤ R
    cA ℒ Λ R hX A Z t ≤ cA ℒ Λ R hX A Z 0 +
      ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z),
        ‖ℒ.L W‖ * ∫ u in (0 : ℝ)..t, cA ℒ Λ R hX A W u := by
  intro sR
  have : Nonempty (CBZeroBall S Z) := nonempty_cbZeroBall S Z
  let sZ := sR.filter fun W ↦ Disjoint W Z
  have hsZ_sub : sZ ⊆ sR := Finset.filter_subset _ _
  have hs_diff : sR \ sZ = sR.filter (fun W ↦ ¬ Disjoint W Z) := by
    ext W; simp [sZ, Finset.mem_sdiff]; tauto
  rw [cA_eq_iSup ℒ Λ R hX hZ A t]
  refine ciSup_le fun G ↦ ?_
  let f : ℝ → LocalAlg S Λ :=
    fun u ↦ extendMap hZ G.1 (qdsSubSemigroup ℒ Λ sR u (localInclusion hX A))
  let g : ℝ → LocalAlg S Λ := fun u ↦ extendMap hZ G.1
    ((subGen ℒ Λ sR - subGen ℒ Λ sZ) (qdsSubSemigroup ℒ Λ sR u (localInclusion hX A)))
  have hf : ∀ u : ℝ, HasDerivAt f (subGen ℒ Λ sZ (f u) + g u) u := fun u ↦ by
    have hcomp := ((extendMap hZ G.1).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
      |>.comp_hasDerivAt u (hasDerivAt_qdsSubSemigroup_left ℒ Λ sR u (localInclusion hX A))
    refine hcomp.congr_deriv ?_
    change extendMap hZ G.1 (subGen ℒ Λ sR (qdsSubSemigroup ℒ Λ sR u (localInclusion hX A))) =
      subGen ℒ Λ sZ (f u) + g u
    have hsplit : subGen ℒ Λ sR (qdsSubSemigroup ℒ Λ sR u (localInclusion hX A)) =
        subGen ℒ Λ sZ (qdsSubSemigroup ℒ Λ sR u (localInclusion hX A)) +
        (subGen ℒ Λ sR - subGen ℒ Λ sZ) (qdsSubSemigroup ℒ Λ sR u (localInclusion hX A)) := by
      simp [CompletelyBoundedMap.sub_apply]
    rw [hsplit, map_add,
      commute_subGen_extendMap ℒ hZ (fun W hW ↦ (Finset.mem_filter.mp hW).2) G.1]
  have hg : Continuous g := by
    have hT : Continuous fun u : ℝ ↦ qdsSubSemigroup ℒ Λ sR u (localInclusion hX A) :=
      continuous_iff_continuousAt.mpr fun u ↦
        (hasDerivAt_qdsSubSemigroup ℒ Λ sR u (localInclusion hX A)).continuousAt
    exact (extendMap hZ G.1).toContinuousLinearMap.continuous.comp
      ((subGen ℒ Λ sR - subGen ℒ Λ sZ).toContinuousLinearMap.continuous.comp hT)
  have hf0 : ‖f 0‖ ≤ cA ℒ Λ R hX A Z 0 := by
    rw [cA_eq_iSup ℒ Λ R hX hZ A 0]
    dsimp [f]
    rw [← qdsApproxSemigroup_def]
    exact le_ciSup (cA_bddAbove ℒ Λ R hX hZ A 0) G
  have hnorm_eq : ‖f t‖ ≤ ‖f 0‖ +
      ∫ u in (0 : ℝ)..t, ‖qdsSubSemigroup ℒ Λ sZ (t - u) (g u)‖ := by
    calc ‖f t‖
        = ‖qdsSubSemigroup ℒ Λ sZ t (f 0) +
            ∫ u in (0 : ℝ)..t, qdsSubSemigroup ℒ Λ sZ (t - u) (g u)‖ :=
          congrArg norm (eq_qdsSubSemigroup_add_integral_of_hasDerivAt ℒ Λ sZ hf hg t)
      _ ≤ ‖qdsSubSemigroup ℒ Λ sZ t (f 0)‖ +
            ‖∫ u in (0 : ℝ)..t, qdsSubSemigroup ℒ Λ sZ (t - u) (g u)‖ := norm_add_le _ _
      _ ≤ ‖f 0‖ + ∫ u in (0 : ℝ)..t, ‖qdsSubSemigroup ℒ Λ sZ (t - u) (g u)‖ :=
            add_le_add (norm_qdsSubSemigroup_apply_le ℒ Λ sZ ht _)
              (intervalIntegral.norm_integral_le_integral_norm ht)
  have hint_bd : ∀ u ∈ Set.Icc (0 : ℝ) t,
      ‖qdsSubSemigroup ℒ Λ sZ (t - u) (g u)‖ ≤
        ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z), ‖ℒ.L W‖ * cA ℒ Λ R hX A W u := fun u hu ↦ by
    calc ‖qdsSubSemigroup ℒ Λ sZ (t - u) (g u)‖
        ≤ ‖g u‖ := norm_qdsSubSemigroup_apply_le ℒ Λ sZ (sub_nonneg.mpr hu.2) _
      _ ≤ ‖G.1‖ * ‖(subGen ℒ Λ sR - subGen ℒ Λ sZ)
            (qdsSubSemigroup ℒ Λ sR u (localInclusion hX A))‖ := norm_extendMap_apply_le hZ G.1 _
      _ ≤ ‖(subGen ℒ Λ sR - subGen ℒ Λ sZ)
            (qdsSubSemigroup ℒ Λ sR u (localInclusion hX A))‖ :=
          (mul_le_mul_of_nonneg_right G.2.2 (norm_nonneg _)).trans_eq (one_mul _)
      _ ≤ ∑ W ∈ sR \ sZ, if hW : W ⊆ Λ then
            ‖extendMap hW (ℒ.L W) (qdsSubSemigroup ℒ Λ sR u (localInclusion hX A))‖
          else 0 := norm_subGen_diff_apply_le ℒ hsZ_sub _
      _ ≤ ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z), ‖ℒ.L W‖ * cA ℒ Λ R hX A W u := by
          rw [hs_diff]
          refine Finset.sum_le_sum fun W hW ↦ ?_
          have hWΛ : W ⊆ Λ :=
            Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hW).1).1
          simp only [hWΛ, ↓reduceDIte]
          simpa only [qdsApproxSemigroup_def] using
            norm_extendMap_le_mul_cA ℒ Λ R hX hWΛ A (ℒ.L W) (ℒ.isCBZero W) u
  have hcont_L : Continuous fun u : ℝ ↦ ‖qdsSubSemigroup ℒ Λ sZ (t - u) (g u)‖ :=
    (continuous_cb_eval
      ((continuous_qdsSubSemigroup ℒ Λ sZ).comp (continuous_const.sub continuous_id)) hg).norm
  have hcont_R : Continuous fun u : ℝ ↦
      ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z), ‖ℒ.L W‖ * cA ℒ Λ R hX A W u :=
    continuous_sum_finset _ _ fun W _ ↦ continuous_const.mul (continuous_cA ℒ Λ R hX A W)
  have hint_sum : (∫ u in (0 : ℝ)..t,
        ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z), ‖ℒ.L W‖ * cA ℒ Λ R hX A W u) =
      ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z), ‖ℒ.L W‖ * ∫ u in (0 : ℝ)..t, cA ℒ Λ R hX A W u := by
    rw [intervalIntegral_finset_sum (sR.filter fun W ↦ ¬ Disjoint W Z)
      (fun W u ↦ ‖ℒ.L W‖ * cA ℒ Λ R hX A W u)
      (fun W _ ↦ continuous_const.mul (continuous_cA ℒ Λ R hX A W)) 0 t]
    exact Finset.sum_congr rfl fun W _ ↦ intervalIntegral.integral_const_mul _ _
  calc ‖extendMap hZ G.1 (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A))‖
      = ‖f t‖ := by simp [f, qdsApproxSemigroup_def, sR]
    _ ≤ ‖f 0‖ + ∫ u in (0 : ℝ)..t, ‖qdsSubSemigroup ℒ Λ sZ (t - u) (g u)‖ := hnorm_eq
    _ ≤ cA ℒ Λ R hX A Z 0 + ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z),
          ‖ℒ.L W‖ * ∫ u in (0 : ℝ)..t, cA ℒ Λ R hX A W u :=
        add_le_add hf0 ((intervalIntegral.integral_mono_on ht (hcont_L.intervalIntegrable 0 t)
          (hcont_R.intervalIntegrable 0 t) hint_bd).trans_eq hint_sum)

end Helpers

/-! ### 2. `thm:appLRB`: Finite-range Lieb–Robinson bound (`(344)`) -/

section FiniteRangeLRB

private def deltaX {Γ : Type*} [DecidableEq Γ] (X Z : Finset Γ) : ℝ :=
  if Disjoint Z X then 0 else 1

private def chainSum {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    (ℒ : DissipativeInteraction S) (X : Finset Γ) (sR : Finset (Finset Γ)) :
    ℕ → Finset Γ → ℝ
  | 0, Z => deltaX X Z
  | n + 1, Z => ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z), ‖ℒ.L W‖ * chainSum ℒ X sR n W

private lemma cA_le_chainSum_add_rem {Γ : Type*} [MetricSpace Γ] [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (R : ℝ)
    {X : Finset Γ} (hX : X ⊆ Λ) (A : LocalAlg S X) (N : ℕ) :
    let sR := Λ.powerset.filter fun W ↦ setDiam W ≤ R
    let M : ℝ := ∑ W ∈ sR, ‖ℒ.L W‖
    ∀ Z : Finset Γ, Z ⊆ Λ → ∀ t : ℝ, 0 ≤ t →
      cA ℒ Λ R hX A Z t ≤ ‖A‖ *
        (∑ n ∈ Finset.range N, chainSum ℒ X sR n Z * (t ^ n / (n.factorial : ℝ)) +
          M ^ N * (t ^ N / (N.factorial : ℝ))) := by
  intro sR M
  induction N with
  | zero =>
    intro Z _ t ht; simpa using cA_le_norm ℒ Λ R hX A Z ht
  | succ N ih =>
    intro Z hZ t ht
    have hZ0 : cA ℒ Λ R hX A Z 0 ≤ ‖A‖ * chainSum ℒ X sR 0 Z := by
      refine (cA_zero_le ℒ Λ R hX A Z).trans ?_
      dsimp [chainSum, deltaX]
      split_ifs <;> simp
    have hstep : ∀ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z),
        ∫ u in (0 : ℝ)..t, cA ℒ Λ R hX A W u ≤ ‖A‖ *
          (∑ n ∈ Finset.range N, chainSum ℒ X sR n W *
            (t ^ (n + 1) / ((n + 1).factorial : ℝ)) +
            M ^ N * (t ^ (N + 1) / ((N + 1).factorial : ℝ))) := fun W hW ↦ by
      have hWΛ : W ⊆ Λ :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hW).1).1
      let rhs : ℝ → ℝ := fun u ↦ ‖A‖ *
        (∑ n ∈ Finset.range N, chainSum ℒ X sR n W * (u ^ n / (n.factorial : ℝ)) +
          M ^ N * (u ^ N / (N.factorial : ℝ)))
      have hsum_cont : Continuous fun u : ℝ ↦
          ∑ n ∈ Finset.range N, chainSum ℒ X sR n W * (u ^ n / (n.factorial : ℝ)) :=
        continuous_sum_finset _ _ fun n _ ↦ continuous_const.mul ((continuous_pow n).div_const _)
      have hrem_cont : Continuous fun u : ℝ ↦ M ^ N * (u ^ N / (N.factorial : ℝ)) :=
        continuous_const.mul ((continuous_pow N).div_const _)
      have hmono : (∫ u in (0 : ℝ)..t, cA ℒ Λ R hX A W u) ≤ ∫ u in (0 : ℝ)..t, rhs u :=
        intervalIntegral.integral_mono_on ht
          ((continuous_cA ℒ Λ R hX A W).intervalIntegrable 0 t)
          ((continuous_const.mul (hsum_cont.add hrem_cont)).intervalIntegrable 0 t)
          (fun u hu ↦ ih W hWΛ u hu.1)
      have hrhs_int : ∫ u in (0 : ℝ)..t, rhs u = ‖A‖ *
          (∑ n ∈ Finset.range N, chainSum ℒ X sR n W *
            (t ^ (n + 1) / ((n + 1).factorial : ℝ)) +
            M ^ N * (t ^ (N + 1) / ((N + 1).factorial : ℝ))) := by
        dsimp [rhs]
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hsum_cont.intervalIntegrable 0 t)
            (hrem_cont.intervalIntegrable 0 t),
          intervalIntegral_finset_sum (Finset.range N)
            (fun n u ↦ chainSum ℒ X sR n W * (u ^ n / (n.factorial : ℝ)))
            (fun n _ ↦ continuous_const.mul ((continuous_pow n).div_const _)) 0 t,
          intervalIntegral.integral_const_mul, intervalIntegral_pow_div_factorial]
        have hsum_eq : (∑ n ∈ Finset.range N,
              ∫ u in (0 : ℝ)..t, chainSum ℒ X sR n W * (u ^ n / (n.factorial : ℝ))) =
            ∑ n ∈ Finset.range N,
              chainSum ℒ X sR n W * (t ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
          Finset.sum_congr rfl fun n _ ↦ by
            rw [intervalIntegral.integral_const_mul, intervalIntegral_pow_div_factorial]
        rw [hsum_eq]
      exact hmono.trans_eq hrhs_int
    have hM_le : ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z), ‖ℒ.L W‖ ≤ M :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ norm_nonneg _
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hsum_step : ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z),
          ‖ℒ.L W‖ * ∫ u in (0 : ℝ)..t, cA ℒ Λ R hX A W u ≤
        ‖A‖ * (∑ n ∈ Finset.range N, chainSum ℒ X sR (n + 1) Z *
            (t ^ (n + 1) / ((n + 1).factorial : ℝ)) +
          M ^ (N + 1) * (t ^ (N + 1) / ((N + 1).factorial : ℝ))) := by
      have h1 : ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z),
            ‖ℒ.L W‖ * ∫ u in (0 : ℝ)..t, cA ℒ Λ R hX A W u ≤
          ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z), ‖ℒ.L W‖ * (‖A‖ *
            (∑ n ∈ Finset.range N, chainSum ℒ X sR n W *
              (t ^ (n + 1) / ((n + 1).factorial : ℝ)) +
              M ^ N * (t ^ (N + 1) / ((N + 1).factorial : ℝ)))) :=
        Finset.sum_le_sum fun W hW ↦ mul_le_mul_of_nonneg_left (hstep W hW) (norm_nonneg _)
      have h2 : ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z), ‖ℒ.L W‖ * (‖A‖ *
            (∑ n ∈ Finset.range N, chainSum ℒ X sR n W *
              (t ^ (n + 1) / ((n + 1).factorial : ℝ)) +
              M ^ N * (t ^ (N + 1) / ((N + 1).factorial : ℝ)))) =
          ‖A‖ * (∑ n ∈ Finset.range N, chainSum ℒ X sR (n + 1) Z *
              (t ^ (n + 1) / ((n + 1).factorial : ℝ)) +
            (∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z), ‖ℒ.L W‖) * M ^ N *
              (t ^ (N + 1) / ((N + 1).factorial : ℝ))) := by
        have hexp : ∀ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z),
            ‖ℒ.L W‖ * (‖A‖ * (∑ n ∈ Finset.range N, chainSum ℒ X sR n W *
              (t ^ (n + 1) / ((n + 1).factorial : ℝ)) +
              M ^ N * (t ^ (N + 1) / ((N + 1).factorial : ℝ)))) =
            (∑ n ∈ Finset.range N, ‖A‖ * (‖ℒ.L W‖ * chainSum ℒ X sR n W) *
              (t ^ (n + 1) / ((n + 1).factorial : ℝ))) +
              ‖A‖ * (‖ℒ.L W‖ * M ^ N * (t ^ (N + 1) / ((N + 1).factorial : ℝ))) := fun W _ ↦ by
          rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun n _ ↦ by ring
          · ring
        rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, mul_add]
        congr 1
        · rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          dsimp only [chainSum]
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun W _ ↦ by ring
        · rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      have h3 : (∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z), ‖ℒ.L W‖) * M ^ N *
            (t ^ (N + 1) / ((N + 1).factorial : ℝ)) ≤
          M ^ (N + 1) * (t ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
        rw [show M ^ (N + 1) = M * M ^ N by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hM_le (pow_nonneg hM_nn N)) (by positivity)
      exact h1.trans (h2.le.trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl h3) (norm_nonneg A)))
    calc cA ℒ Λ R hX A Z t
        ≤ cA ℒ Λ R hX A Z 0 + ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z),
            ‖ℒ.L W‖ * ∫ u in (0 : ℝ)..t, cA ℒ Λ R hX A W u := cA_integral_ineq ℒ Λ R hX hZ A ht
      _ ≤ ‖A‖ * chainSum ℒ X sR 0 Z + ‖A‖ * (∑ n ∈ Finset.range N,
            chainSum ℒ X sR (n + 1) Z * (t ^ (n + 1) / ((n + 1).factorial : ℝ)) +
            M ^ (N + 1) * (t ^ (N + 1) / ((N + 1).factorial : ℝ))) := add_le_add hZ0 hsum_step
      _ = ‖A‖ * (∑ n ∈ Finset.range (N + 1),
            chainSum ℒ X sR n Z * (t ^ n / (n.factorial : ℝ)) +
            M ^ (N + 1) * (t ^ (N + 1) / ((N + 1).factorial : ℝ))) := by
          rw [Finset.sum_range_succ']; simp [pow_zero, Nat.factorial_zero]; ring

private lemma setDist_le_mul_of_chainSum_ne_zero {Γ : Type*} [MetricSpace Γ] [DecidableEq Γ]
    {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (R : ℝ)
    {X : Finset Γ} (hXne : X.Nonempty) (n : ℕ) {Z : Finset Γ} (hZne : Z.Nonempty) :
    let sR := Λ.powerset.filter fun W ↦ setDiam W ≤ R
    chainSum ℒ X sR n Z ≠ 0 → setDist X Z ≤ (n : ℝ) * R := by
  intro sR
  induction n generalizing Z with
  | zero =>
    intro hne
    dsimp [chainSum, deltaX] at hne
    have hnd : ¬ Disjoint Z X := fun hd ↦ hne (by simp [hd])
    obtain ⟨x, hxZ, hxX⟩ := Finset.not_disjoint_iff.mp hnd
    calc setDist X Z ≤ dist x x := setDist_le hxX hxZ
      _ = (0 : ℕ) * R := by simp
  | succ n ih =>
    intro hne
    obtain ⟨W, hW, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hW_mem := Finset.mem_filter.mp hW
    obtain ⟨z, hzW, hzZ⟩ := Finset.not_disjoint_iff.mp hW_mem.2
    have hWne : W.Nonempty := ⟨z, hzW⟩
    obtain ⟨⟨x₀, w₀⟩, hxw₀, heq⟩ :=
      (X ×ˢ W).exists_mem_eq_inf' (hXne.product hWne) (fun p : Γ × Γ ↦ dist p.1 p.2)
    rcases Finset.mem_product.mp hxw₀ with ⟨hx₀, hw₀⟩
    have hdist_eq : dist x₀ w₀ = setDist X W := by
      simp [setDist_def, hXne.product hWne, ← heq]
    calc setDist X Z ≤ dist x₀ z := setDist_le hx₀ hzZ
      _ ≤ dist x₀ w₀ + dist w₀ z := dist_triangle x₀ w₀ z
      _ ≤ setDist X W + setDiam W := add_le_add hdist_eq.le (dist_le_setDiam hw₀ hzW)
      _ ≤ (n : ℝ) * R + R :=
          add_le_add (ih hWne (right_ne_zero_of_mul hterm)) (Finset.mem_filter.mp hW_mem.1).2
      _ = ((n + 1 : ℕ) : ℝ) * R := by push_cast; ring

private lemma chainSum_le_fNorm_convConst {Γ : Type*} [MetricSpace Γ] [Countable Γ] [DecidableEq Γ]
    {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F) {ℒ : DissipativeInteraction S}
    (hfin : HasFiniteFNorm ℒ F) (Λ : Finset Γ) (R : ℝ)
    {X : Finset Γ} (hXne : X.Nonempty) (n : ℕ) (hn : 1 ≤ n) (Z : Finset Γ) :
    let sR := Λ.powerset.filter fun W ↦ setDiam W ≤ R
    chainSum ℒ X sR n Z ≤
      fNormInteraction ℒ F ^ n * convConst (Γ := Γ) F ^ (n - 1) *
        ∑ x ∈ X, ∑ z ∈ Z, F (dist x z) := by
  intro sR
  obtain ⟨x₀, _⟩ := hXne
  have : Nonempty Γ := ⟨x₀⟩
  induction n generalizing Z with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · simp only [zero_add, pow_one, Nat.sub_self, pow_zero, mul_one, chainSum, deltaX]
      have hterm : ∀ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z),
          ‖ℒ.L W‖ * (if Disjoint W X then (0 : ℝ) else 1) ≤
            ∑ x ∈ X, ∑ z ∈ Z, if x ∈ W ∧ z ∈ W then ‖ℒ.L W‖ else 0 := fun W hW ↦ by
        let f : Γ → Γ → ℝ := fun x z ↦ if x ∈ W ∧ z ∈ W then ‖ℒ.L W‖ else 0
        have hf_nn : ∀ x z, 0 ≤ f x z := fun x z ↦ by
          dsimp [f]; split_ifs <;> [exact norm_nonneg _; exact le_rfl]
        split_ifs with hWX
        · rw [mul_zero]
          exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _ _
        · rw [mul_one]
          obtain ⟨z₀, hz₀W, hz₀Z⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hW).2
          obtain ⟨x₁, hx₁W, hx₁X⟩ := Finset.not_disjoint_iff.mp hWX
          have h1 : ‖ℒ.L W‖ = f x₁ z₀ := by simp [f, hx₁W, hz₀W]
          conv_lhs => rw [h1]
          exact (Finset.single_le_sum (f := fun z ↦ f x₁ z) (fun z _ ↦ hf_nn x₁ z) hz₀Z).trans
            (Finset.single_le_sum (f := fun x ↦ ∑ z ∈ Z, f x z)
              (fun x _ ↦ Finset.sum_nonneg fun z _ ↦ hf_nn x z) hx₁X)
      calc ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z),
              ‖ℒ.L W‖ * (if Disjoint W X then (0 : ℝ) else 1)
          ≤ ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z),
              ∑ x ∈ X, ∑ z ∈ Z, if x ∈ W ∧ z ∈ W then ‖ℒ.L W‖ else 0 := Finset.sum_le_sum hterm
        _ = ∑ x ∈ X, ∑ z ∈ Z, ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z),
              if x ∈ W ∧ z ∈ W then ‖ℒ.L W‖ else 0 := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ ≤ ∑ x ∈ X, ∑ z ∈ Z, fNormInteraction ℒ F * F (dist x z) :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦
              ((hfin.summable_pair x z).sum_le_tsum _ fun _ _ ↦ by
                split_ifs <;> [exact norm_nonneg _; exact le_rfl]).trans
                (tsum_pair_le_fNormInteraction hF hfin x z)
        _ = fNormInteraction ℒ F * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z) := by simp_rw [Finset.mul_sum]
    · have ih' := ih hn_pos
      dsimp [chainSum]
      have hinner : ∀ x ∈ X,
          ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z), ‖ℒ.L W‖ * ∑ w ∈ W, F (dist x w) ≤
            fNormInteraction ℒ F * convConst (Γ := Γ) F * ∑ z ∈ Z, F (dist x z) := fun x _ ↦ by
        have hW_step : ∀ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z),
            ‖ℒ.L W‖ * ∑ w ∈ W, F (dist x w) ≤
              ∑ z ∈ Z, if z ∈ W then
                ∑ w ∈ Λ, if w ∈ W then ‖ℒ.L W‖ * F (dist x w) else 0 else 0 := fun W hW ↦ by
          have hWΛ : W ⊆ Λ :=
            Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hW).1).1
          obtain ⟨z₀, hz₀W, hz₀Z⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hW).2
          have hsumW : ‖ℒ.L W‖ * ∑ w ∈ W, F (dist x w) =
              ∑ w ∈ Λ, if w ∈ W then ‖ℒ.L W‖ * F (dist x w) else 0 := by
            rw [Finset.mul_sum, ← Finset.sum_filter]
            refine Finset.sum_congr (by ext w; simp only [Finset.mem_filter]; exact
              ⟨fun hw ↦ ⟨hWΛ hw, hw⟩, fun hw ↦ hw.2⟩) fun _ _ ↦ rfl
          let g : Γ → ℝ := fun z ↦
            if z ∈ W then ∑ w ∈ Λ, if w ∈ W then ‖ℒ.L W‖ * F (dist x w) else 0 else 0
          have hg_eq : ‖ℒ.L W‖ * ∑ w ∈ W, F (dist x w) = g z₀ := by
            simp [g, hz₀W, hsumW]
          rw [hg_eq]
          refine Finset.single_le_sum (f := g) (fun z _ ↦ ?_) hz₀Z
          dsimp [g]; split_ifs
          · exact Finset.sum_nonneg fun _ _ ↦ by
              split_ifs <;> [exact mul_nonneg (norm_nonneg _) (hF.pos dist_nonneg).le; exact le_rfl]
          · exact le_rfl
        calc ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z), ‖ℒ.L W‖ * ∑ w ∈ W, F (dist x w)
            ≤ ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z), ∑ z ∈ Z, if z ∈ W then
                ∑ w ∈ Λ, if w ∈ W then ‖ℒ.L W‖ * F (dist x w) else 0 else 0 :=
              Finset.sum_le_sum hW_step
          _ = ∑ z ∈ Z, ∑ w ∈ Λ, F (dist x w) *
                ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z),
                  (if w ∈ W ∧ z ∈ W then ‖ℒ.L W‖ else 0) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              have hswap : ∀ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z),
                  (if z ∈ W then ∑ w ∈ Λ, if w ∈ W then ‖ℒ.L W‖ * F (dist x w) else 0 else 0) =
                  ∑ w ∈ Λ, if w ∈ W ∧ z ∈ W then ‖ℒ.L W‖ * F (dist x w) else 0 := fun W _ ↦ by
                by_cases hzW : z ∈ W <;> simp [hzW]
              rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun W _ ↦ ?_; split_ifs <;> ring
          _ ≤ ∑ z ∈ Z, ∑ w ∈ Λ, F (dist x w) * (fNormInteraction ℒ F * F (dist w z)) :=
              Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun w _ ↦
                mul_le_mul_of_nonneg_left (((hfin.summable_pair w z).sum_le_tsum _ fun _ _ ↦ by
                  split_ifs <;> [exact norm_nonneg _; exact le_rfl]).trans
                  (tsum_pair_le_fNormInteraction hF hfin w z)) (hF.pos dist_nonneg).le
          _ = fNormInteraction ℒ F * ∑ z ∈ Z, ∑ w ∈ Λ, F (dist x w) * F (dist w z) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ fNormInteraction ℒ F * ∑ z ∈ Z, convConst (Γ := Γ) F * F (dist x z) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦
                ((summable_mul_dist hF x z).sum_le_tsum Λ fun _ _ ↦
                  mul_nonneg (hF.pos dist_nonneg).le (hF.pos dist_nonneg).le).trans
                  (tsum_mul_le_convConst hF x z)) (fNormInteraction_nonneg ℒ F)
          _ = fNormInteraction ℒ F * convConst (Γ := Γ) F * ∑ z ∈ Z, F (dist x z) := by
              rw [← Finset.mul_sum]; ring
      have hfac : (fNormInteraction ℒ F ^ n * convConst (Γ := Γ) F ^ (n - 1)) *
          (fNormInteraction ℒ F * convConst (Γ := Γ) F) =
          fNormInteraction ℒ F ^ (n + 1) * convConst (Γ := Γ) F ^ n := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
        simp only [Nat.succ_sub_one, pow_succ]; ring
      calc ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z), ‖ℒ.L W‖ * chainSum ℒ X sR n W
          ≤ ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z), ‖ℒ.L W‖ *
              (fNormInteraction ℒ F ^ n * convConst (Γ := Γ) F ^ (n - 1) *
                ∑ x ∈ X, ∑ w ∈ W, F (dist x w)) :=
            Finset.sum_le_sum fun W _ ↦ mul_le_mul_of_nonneg_left (ih' W) (norm_nonneg _)
        _ = (fNormInteraction ℒ F ^ n * convConst (Γ := Γ) F ^ (n - 1)) *
              ∑ x ∈ X, ∑ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z),
                ‖ℒ.L W‖ * ∑ w ∈ W, F (dist x w) := by
            have htermW : ∀ W ∈ sR.filter (fun W ↦ ¬ Disjoint W Z),
                ‖ℒ.L W‖ * (fNormInteraction ℒ F ^ n * convConst (Γ := Γ) F ^ (n - 1) *
                  ∑ x ∈ X, ∑ w ∈ W, F (dist x w)) =
                (fNormInteraction ℒ F ^ n * convConst (Γ := Γ) F ^ (n - 1)) *
                  ∑ x ∈ X, ‖ℒ.L W‖ * ∑ w ∈ W, F (dist x w) := fun W _ ↦ by
              rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [Finset.sum_congr rfl htermW, ← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (fNormInteraction ℒ F ^ n * convConst (Γ := Γ) F ^ (n - 1)) *
              (fNormInteraction ℒ F * convConst (Γ := Γ) F * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z)) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg
              (pow_nonneg (fNormInteraction_nonneg ℒ F) n) (pow_nonneg (convConst_pos hF).le _))
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hinner
        _ = fNormInteraction ℒ F ^ (n + 1) * convConst (Γ := Γ) F ^ n *
              ∑ x ∈ X, ∑ z ∈ Z, F (dist x z) := by rw [← mul_assoc, hfac]

/-- Finite-range Lieb–Robinson bound (`(344)`): for a dissipative interaction `ℒ` with finite
`F`-norm `‖ℒ‖_F` on a countable metric space `(Γ, d)`, disjoint finite sets `X, Y ⊆ Λ`,
`A ∈ LocalAlg S X`, and `K ∈ CB_0(Y)`, the finite-range dynamics `T_t^{Λ, R}` satisfies
`‖(K ⊗ id)(T_t^{Λ, R}(A))‖ ≤ (‖K‖_{cb} ‖A‖ / C_F) E_{vt}(d(X, Y) / R) ∑_{x ∈ X, y ∈ Y} F(d(x, y))`
for all `t ≥ 0` and `R > 0`, where `v = ‖ℒ‖_F C_F`. -/
theorem thm_appLRB {Γ : Type*} [MetricSpace Γ] [Countable Γ] [DecidableEq Γ]
    {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F)
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ F)
    {X Y Λ : Finset Γ} (hdisj : Disjoint X Y) (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (A : LocalAlg S X) (K : CompletelyBoundedMap ℂ (LocalAlg S Y) (LocalAlg S Y))
    (hK : IsCBZero K) {t R : ℝ} (ht : 0 ≤ t) (hR : 0 < R) :
    ‖extendMap hY K (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A))‖ ≤
      ‖K‖ * ‖A‖ / convConst (Γ := Γ) F *
        expTail (fNormInteraction ℒ F * convConst (Γ := Γ) F * t) (setDist X Y / R) *
        ∑ x ∈ X, ∑ y ∈ Y, F (dist x y) := by
  by_cases hXne : X.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hXne; subst hXne
    rw [qdsApproxSemigroup_def, extendMap_qdsSubSemigroup_empty_left ℒ Λ _ t hX hY A K hK,
      norm_zero]; simp
  by_cases hYne : Y.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hYne; subst hYne
    rw [extendMap_empty_right hY K hK, norm_zero]; simp
  obtain ⟨x₀, hx₀⟩ := hXne
  have hXne' : X.Nonempty := ⟨x₀, hx₀⟩
  have : Nonempty Γ := ⟨x₀⟩
  have hCF_pos : 0 < convConst (Γ := Γ) F := convConst_pos hF
  have hv0 : 0 ≤ fNormInteraction ℒ F * convConst (Γ := Γ) F :=
    mul_nonneg (fNormInteraction_nonneg ℒ F) hCF_pos.le
  let sR := Λ.powerset.filter fun W ↦ setDiam W ≤ R
  let M : ℝ := ∑ W ∈ sR, ‖ℒ.L W‖
  let v : ℝ := fNormInteraction ℒ F * convConst (Γ := Γ) F
  let cBound : ℝ := ‖A‖ / convConst (Γ := Γ) F *
    expTail (v * t) (setDist X Y / R) * ∑ x ∈ X, ∑ y ∈ Y, F (dist x y)
  have hterm_le : ∀ n : ℕ, ‖A‖ * (chainSum ℒ X sR n Y * (t ^ n / (n.factorial : ℝ))) ≤
      (‖A‖ / convConst (Γ := Γ) F * ∑ x ∈ X, ∑ y ∈ Y, F (dist x y)) *
        (if setDist X Y / R ≤ (n : ℝ) then (v * t) ^ n / (n.factorial : ℝ) else 0) := fun n ↦ by
    rcases eq_or_ne (chainSum ℒ X sR n Y) 0 with hzero | hne
    · rw [hzero, zero_mul, mul_zero]
      refine mul_nonneg (mul_nonneg (div_nonneg (norm_nonneg A) hCF_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le)) ?_
      split_ifs
      · exact div_nonneg (pow_nonneg (mul_nonneg hv0 ht) n) (Nat.cast_nonneg _)
      · exact le_rfl
    · have hle_n : setDist X Y / R ≤ (n : ℝ) :=
        (div_le_iff₀ hR).mpr (setDist_le_mul_of_chainSum_ne_zero ℒ Λ R hXne' n hYne hne)
      simp only [hle_n, ↓reduceIte]
      have hn1 : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · exact absurd (by simp [chainSum, deltaX, hdisj.symm]) hne
        · exact hpos
      have hpow_eq : fNormInteraction ℒ F ^ n * convConst (Γ := Γ) F ^ (n - 1) =
          (convConst (Γ := Γ) F)⁻¹ * v ^ n := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn1)
        simp only [Nat.succ_sub_one, mul_pow, pow_succ, v]
        calc fNormInteraction ℒ F ^ m * fNormInteraction ℒ F * convConst (Γ := Γ) F ^ m
            = fNormInteraction ℒ F ^ m * convConst (Γ := Γ) F ^ m *
                fNormInteraction ℒ F * ((convConst (Γ := Γ) F)⁻¹ * convConst (Γ := Γ) F) := by
              rw [inv_mul_cancel₀ hCF_pos.ne', mul_one]; ring
          _ = (convConst (Γ := Γ) F)⁻¹ * (fNormInteraction ℒ F ^ m * convConst (Γ := Γ) F ^ m *
                (fNormInteraction ℒ F * convConst (Γ := Γ) F)) := by ring
      calc ‖A‖ * (chainSum ℒ X sR n Y * (t ^ n / (n.factorial : ℝ)))
          ≤ ‖A‖ * ((fNormInteraction ℒ F ^ n * convConst (Γ := Γ) F ^ (n - 1) *
              ∑ x ∈ X, ∑ y ∈ Y, F (dist x y)) * (t ^ n / (n.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (chainSum_le_fNorm_convConst hF hfin Λ R hXne' n hn1 Y)
              (div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _))) (norm_nonneg A)
        _ = (‖A‖ / convConst (Γ := Γ) F * ∑ x ∈ X, ∑ y ∈ Y, F (dist x y)) *
              ((v * t) ^ n / (n.factorial : ℝ)) := by
            rw [hpow_eq, mul_pow, div_eq_mul_inv]; ring
  have hN_bound : ∀ N : ℕ,
      cA ℒ Λ R hX A Y t ≤ cBound + ‖A‖ * ((M * t) ^ N / (N.factorial : ℝ)) := fun N ↦ by
    have hsum_le : ∑ n ∈ Finset.range N,
          (if setDist X Y / R ≤ (n : ℝ) then (v * t) ^ n / (n.factorial : ℝ) else 0) ≤
        expTail (v * t) (setDist X Y / R) := by
      rw [expTail_def]
      exact (summable_expTail (v * t) (setDist X Y / R)).sum_le_tsum (Finset.range N) fun _ _ ↦ by
        split_ifs
        · exact div_nonneg (pow_nonneg (mul_nonneg hv0 ht) _) (Nat.cast_nonneg _)
        · exact le_rfl
    calc cA ℒ Λ R hX A Y t
        ≤ ‖A‖ * (∑ n ∈ Finset.range N, chainSum ℒ X sR n Y * (t ^ n / (n.factorial : ℝ)) +
            M ^ N * (t ^ N / (N.factorial : ℝ))) :=
          cA_le_chainSum_add_rem ℒ Λ R hX A N Y hY t ht
      _ = ∑ n ∈ Finset.range N, ‖A‖ * (chainSum ℒ X sR n Y * (t ^ n / (n.factorial : ℝ))) +
            ‖A‖ * ((M * t) ^ N / (N.factorial : ℝ)) := by
          rw [mul_add, Finset.mul_sum, mul_pow]; congr 1; ring
      _ ≤ ∑ n ∈ Finset.range N,
              (‖A‖ / convConst (Γ := Γ) F * ∑ x ∈ X, ∑ y ∈ Y, F (dist x y)) *
                (if setDist X Y / R ≤ (n : ℝ) then (v * t) ^ n / (n.factorial : ℝ) else 0) +
            ‖A‖ * ((M * t) ^ N / (N.factorial : ℝ)) :=
          add_le_add (Finset.sum_le_sum fun n _ ↦ hterm_le n) le_rfl
      _ = (‖A‖ / convConst (Γ := Γ) F * ∑ x ∈ X, ∑ y ∈ Y, F (dist x y)) *
            (∑ n ∈ Finset.range N,
              if setDist X Y / R ≤ (n : ℝ) then (v * t) ^ n / (n.factorial : ℝ) else 0) +
            ‖A‖ * ((M * t) ^ N / (N.factorial : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ cBound + ‖A‖ * ((M * t) ^ N / (N.factorial : ℝ)) := by
          refine add_le_add ?_ le_rfl
          rw [show cBound = (‖A‖ / convConst (Γ := Γ) F * ∑ x ∈ X, ∑ y ∈ Y, F (dist x y)) *
              expTail (v * t) (setDist X Y / R) by dsimp [cBound]; ring]
          exact mul_le_mul_of_nonneg_left hsum_le
            (mul_nonneg (div_nonneg (norm_nonneg A) hCF_pos.le)
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le))
  have htend : Tendsto (fun N : ℕ ↦ cBound + ‖A‖ * ((M * t) ^ N / (N.factorial : ℝ)))
      atTop (𝓝 cBound) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul
      (Real.summable_pow_div_factorial (M * t)).tendsto_atTop_zero)
  calc ‖extendMap hY K (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A))‖
      ≤ ‖K‖ * cA ℒ Λ R hX A Y t := norm_extendMap_le_mul_cA ℒ Λ R hX hY A K hK t
    _ ≤ ‖K‖ * cBound :=
        mul_le_mul_of_nonneg_left (ge_of_tendsto htend (Eventually.of_forall hN_bound))
          (norm_nonneg K)
    _ = ‖K‖ * ‖A‖ / convConst (Γ := Γ) F *
          expTail (fNormInteraction ℒ F * convConst (Γ := Γ) F * t) (setDist X Y / R) *
          ∑ x ∈ X, ∑ y ∈ Y, F (dist x y) := by dsimp [cBound, v]; ring

end FiniteRangeLRB

/-! ### 3. `thm:NVZ_LRB`: Full finite-volume Lieb–Robinson bound (`(418)`) -/

section NVZLRB

/-- Nachtergaele–Vershynina–Zagrebnov Lieb–Robinson bound (`(418)`) for the full finite-volume
dynamics `T_t^Λ`: under the hypotheses of `thm_appLRB`,
`‖(K ⊗ id)(T_t^Λ(A))‖ ≤ (‖K‖_{cb} ‖A‖ / C_F) (exp(‖ℒ‖_F C_F t) - 1) ∑_{x ∈ X, y ∈ Y} F(d(x, y))`
for all `t ≥ 0`. -/
theorem thm_NVZ_LRB {Γ : Type*} [MetricSpace Γ] [Countable Γ] [DecidableEq Γ]
    {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F)
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ F)
    {X Y Λ : Finset Γ} (hdisj : Disjoint X Y) (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (A : LocalAlg S X) (K : CompletelyBoundedMap ℂ (LocalAlg S Y) (LocalAlg S Y))
    (hK : IsCBZero K) {t : ℝ} (ht : 0 ≤ t) :
    ‖extendMap hY K (qdsSemigroup ℒ Λ t (localInclusion hX A))‖ ≤
      ‖K‖ * ‖A‖ / convConst (Γ := Γ) F *
        (Real.exp (fNormInteraction ℒ F * convConst (Γ := Γ) F * t) - 1) *
        ∑ x ∈ X, ∑ y ∈ Y, F (dist x y) := by
  by_cases hXne : X.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hXne; subst hXne
    rw [qdsSemigroup_def, extendMap_qdsSubSemigroup_empty_left ℒ Λ _ t hX hY A K hK, norm_zero]
    simp
  by_cases hYne : Y.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hYne; subst hYne
    rw [extendMap_empty_right hY K hK, norm_zero]; simp
  obtain ⟨x₀, hx₀⟩ := hXne
  have hXne' : X.Nonempty := ⟨x₀, hx₀⟩
  have : Nonempty Γ := ⟨x₀⟩
  have hCF_pos : 0 < convConst (Γ := Γ) F := convConst_pos hF
  let R : ℝ := 1 + Λ.powerset.sup' ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset Λ)⟩ setDiam
  have hR_pos : 0 < R := by
    have h0 := (setDiam_nonneg ∅).trans
      (Finset.le_sup' setDiam (Finset.mem_powerset.mpr (Finset.empty_subset Λ)))
    linarith
  have hfilter : Λ.powerset.filter (fun Z ↦ setDiam Z ≤ R) = Λ.powerset :=
    Finset.filter_eq_self.mpr fun Z hZ ↦ by have := Finset.le_sup' setDiam hZ; dsimp [R]; linarith
  have hT_eq : qdsSemigroup ℒ Λ t = qdsApproxSemigroup ℒ Λ R t := by
    rw [qdsSemigroup_def, qdsApproxSemigroup_def, hfilter]
  rw [hT_eq]
  have happ := thm_appLRB hF hfin hdisj hX hY A K hK ht hR_pos
  have hexp := expTail_le_exp_sub_one (mul_nonneg (mul_nonneg
    (fNormInteraction_nonneg ℒ F) hCF_pos.le) ht)
    (div_pos (setDist_pos_of_disjoint hXne' hYne hdisj) hR_pos)
  exact happ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp
    (div_nonneg (mul_nonneg (norm_nonneg K) (norm_nonneg A)) hCF_pos.le))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le))

end NVZLRB

end Papers.arxiv_2404_17577
