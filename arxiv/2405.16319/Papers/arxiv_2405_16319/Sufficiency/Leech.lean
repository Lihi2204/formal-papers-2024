module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott McCullough, Georgios Tsikalas, "The
   complete Pick property for pairs of kernels and Shimorin's factorization", arXiv:2405.16319,
   https://arxiv.org/abs/2405.16319v3, DOI: https://doi.org/10.1112/jlms.70325. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16319.Defs

import PaperLib.Analysis.InnerProductSpace.BlockOperator

import PaperLib.Analysis.ReproducingKernel.Leech
import Mathlib.Analysis.SpecificLimits.Normed
import Papers.arxiv_2405_16319.Certificates.Holomorphic
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Sufficiency of Strong Shimorin Certificates via Generalized Leech Factorization

This module formalizes Section 4.1 of McCullough and Tsikalas, *"The complete Pick property for
pairs of kernels and Shimorin's factorization"* (`arXiv:2405.16319`), under standard Lean axioms:

1. **Diagonal tensor action `I_N ⊗ T` on `PiLp 2 (fun _ : Fin N ↦ L)`**: `diagTensorOp`, its
   operator norm bounds `opNorm_diagTensorOp_le` and `opNorm_diagTensorOp_eq`, its Hilbert-space
   adjoint `adjoint_diagTensorOp`, and the scalar-diagonal composition formula
   `diagTensorOp_comp_adjoint`.
2. **Leech proof of sufficiency for strong Shimorin certificates**:
   `isCompletePickPair_of_hasStrongShimorinCertificate_leech` decomposes `X` into canonical
   irreducible blocks via `ne_zero_on_block_of_isStrongShimorinCertificate`, realizes `h` and `g`
   through their Kolmogorov Hilbert spaces, applies
   `RKHS.leech_of_isIrreducible_isCompletePickKernel` on each block, inverts
   `I_N - (I_N ⊗ Ψ(z)) Φ₂(z)`, and stitches the resulting blockwise contractive multipliers
   across `X`.
3. **Redheffer–Leech parametrization of contractive matrix multipliers**:
   `isUnit_id_sub_diagTensorOp_comp` and `isContractiveMatrixMultiplier_iff_exists_leech_param`.

## Main declarations

* `Papers.arxiv_2405_16319.diagTensorOp`,
  `Papers.arxiv_2405_16319.opNorm_diagTensorOp_le`,
  `Papers.arxiv_2405_16319.opNorm_diagTensorOp_eq`,
  `Papers.arxiv_2405_16319.adjoint_diagTensorOp`,
  `Papers.arxiv_2405_16319.diagTensorOp_comp_adjoint`.
* `Papers.arxiv_2405_16319.isUnit_id_sub_diagTensorOp_comp`,
  `Papers.arxiv_2405_16319.isContractiveMatrixMultiplier_iff_exists_leech_param`.
* `Papers.arxiv_2405_16319.isCompletePickPair_of_hasStrongShimorinCertificate_leech`.

## Source correspondence

Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`:
* Theorem 1.3 (mainShim) (Section 4.1 proof, Eq. (4.1) (otherinitial), Eq. (4.2) (WivPhi)):
  `isCompletePickPair_of_hasStrongShimorinCertificate_leech`.
* Corollary 4.1 (parametcorol): `isUnit_id_sub_diagTensorOp_comp`,
  `isContractiveMatrixMultiplier_iff_exists_leech_param`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_16319

open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Diagonal Tensor Action `I_N ⊗ T` on `PiLp 2 (fun _ : Fin N ↦ L)` -/

section DiagTensorOp

/-- Diagonal action `I_N ⊗ T` of a bounded linear functional `T : L →L[ℂ] ℂ` on the `N`-fold `ℓ²`
direct sum `PiLp 2 (fun _ : Fin N ↦ L)`, mapping `u` to `(T (u α))_{α : Fin N}` in
`EuclideanSpace ℂ (Fin N)`. -/
def diagTensorOp (N : ℕ) {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (T : L →L[ℂ] ℂ) : PiLp 2 (fun _ : Fin N ↦ L) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 fun α : Fin N ↦ T (u.ofLp α)
      map_add' := fun u v ↦
        WithLp.ofLp_injective 2 <| funext fun α ↦ map_add T (u.ofLp α) (v.ofLp α)
      map_smul' := fun c u ↦
        WithLp.ofLp_injective 2 <| funext fun α ↦ map_smul T c (u.ofLp α) }
    ‖T‖ fun u ↦ by
      have hsq : ‖(WithLp.toLp 2 fun α : Fin N ↦ T (u.ofLp α) : EuclideanSpace ℂ (Fin N))‖ ^ 2 ≤
          (‖T‖ * ‖u‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun α _ ↦ ?_
        have hle : ‖T (u.ofLp α)‖ ≤ ‖T‖ * ‖u.ofLp α‖ := T.le_opNorm (u.ofLp α)
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg u))).mp hsq

/-- Unfolding formula for `diagTensorOp` on vectors. -/
theorem diagTensorOp_def (N : ℕ) {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (T : L →L[ℂ] ℂ) (u : PiLp 2 (fun _ : Fin N ↦ L)) :
    diagTensorOp N T u = WithLp.toLp 2 fun α : Fin N ↦ T (u.ofLp α) := by rfl

/-- Coordinatewise evaluation of `diagTensorOp N T`. -/
@[simp, grind =]
theorem diagTensorOp_apply (N : ℕ) {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (T : L →L[ℂ] ℂ) (u : PiLp 2 (fun _ : Fin N ↦ L)) (α : Fin N) :
    (diagTensorOp N T u).ofLp α = T (u.ofLp α) := by rfl

/-- The operator norm of `diagTensorOp N T` is bounded above by `‖T‖`. -/
theorem opNorm_diagTensorOp_le (N : ℕ) {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (T : L →L[ℂ] ℂ) : ‖diagTensorOp N T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

/-- When `0 < N`, the operator norm of `diagTensorOp N T` equals `‖T‖`. -/
theorem opNorm_diagTensorOp_eq {N : ℕ} (hN : 0 < N) {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] (T : L →L[ℂ] ℂ) : ‖diagTensorOp N T‖ = ‖T‖ := by
  refine le_antisymm (opNorm_diagTensorOp_le N T) ?_
  let α₀ : Fin N := ⟨0, hN⟩
  refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) fun x ↦ ?_
  let u : PiLp 2 (fun _ : Fin N ↦ L) := WithLp.toLp 2 (Pi.single α₀ x)
  have hu_norm : ‖u‖ = ‖x‖ := by
    have hsq : ‖u‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single α₀]
      · simp [u]
      · intro β _ hβ; simp [u, hβ]
      · intro hnot; exact absurd (Finset.mem_univ α₀) hnot
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hTu_norm : ‖diagTensorOp N T u‖ = ‖T x‖ := by
    have hsq : ‖diagTensorOp N T u‖ ^ 2 = ‖T x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single α₀]
      · simp [u]
      · intro β _ hβ; simp [u, hβ]
      · intro hnot; exact absurd (Finset.mem_univ α₀) hnot
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [← hTu_norm, ← hu_norm]
  exact (diagTensorOp N T).le_opNorm u

/-- Explicit formula for the Hilbert-space adjoint of `diagTensorOp N T`. -/
theorem adjoint_diagTensorOp (N : ℕ) {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] (T : L →L[ℂ] ℂ) (v : EuclideanSpace ℂ (Fin N)) :
    (diagTensorOp N T).adjoint v = WithLp.toLp 2 fun α : Fin N ↦ v.ofLp α • T.adjoint 1 := by
  refine ext_inner_right ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  change ⟪v.ofLp α, T (u.ofLp α)⟫_ℂ = ⟪v.ofLp α • T.adjoint 1, u.ofLp α⟫_ℂ
  rw [inner_smul_left, ContinuousLinearMap.adjoint_inner_left, RCLike.inner_apply,
    RCLike.inner_apply, map_one]
  ring

/-- Coordinatewise evaluation of `(diagTensorOp N T).adjoint`. -/
@[simp, grind =]
theorem adjoint_diagTensorOp_apply (N : ℕ) {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] (T : L →L[ℂ] ℂ)
    (v : EuclideanSpace ℂ (Fin N)) (α : Fin N) :
    ((diagTensorOp N T).adjoint v).ofLp α = v.ofLp α • T.adjoint 1 := by
  rw [adjoint_diagTensorOp]

/-- Composing `diagTensorOp N T₁` with `(diagTensorOp N T₂).adjoint` yields the scalar multiple
`(T₁ (T₂.adjoint 1)) • id` on `EuclideanSpace ℂ (Fin N)`. -/
theorem diagTensorOp_comp_adjoint (N : ℕ) {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] (T₁ T₂ : L →L[ℂ] ℂ) :
    diagTensorOp N T₁ ∘L (diagTensorOp N T₂).adjoint =
      (T₁ (T₂.adjoint 1)) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)) := by
  refine ContinuousLinearMap.ext fun v ↦ WithLp.ofLp_injective 2 <| funext fun α ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, diagTensorOp_apply, adjoint_diagTensorOp_apply,
    map_smul, smul_eq_mul, smul_apply, ContinuousLinearMap.id_apply, WithLp.ofLp_smul,
    Pi.smul_apply]
  ring

end DiagTensorOp

/-! ### 2. Private Positivity, Norm, and Leech-Row Helpers -/

section Helpers

variable {X : Type*}

private lemma psd_re_diag_nonneg {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (x : X) :
    0 ≤ (k x x).re := (RCLike.nonneg_iff.mp (hk.diag_nonneg (i := x))).1

private lemma psd_im_diag_zero {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (x : X) :
    (k x x).im = 0 := (RCLike.nonneg_iff.mp (hk.diag_nonneg (i := x))).2

private lemma psd_diag_eq_ofReal_re {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (x : X) :
    k x x = ((k x x).re : ℂ) := Complex.ext (by simp) (psd_im_diag_zero hk x)

private lemma psd_re_diag_pos {k : X → X → ℂ} (hk : Matrix.PosSemidef k) {x : X}
    (hx : k x x ≠ 0) : 0 < (k x x).re :=
  lt_of_le_of_ne (psd_re_diag_nonneg hk x) fun h0 ↦
    hx (Complex.ext h0.symm (psd_im_diag_zero hk x))

private lemma apply_adjoint_one_eq_norm_sq {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] (T : L →L[ℂ] ℂ) :
    T (T.adjoint 1) = ((‖T‖ ^ 2 : ℝ) : ℂ) := by
  have hdual : InnerProductSpace.toDual ℂ L (T.adjoint 1) = T := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
      RCLike.inner_apply, map_one, mul_one]
  have hnorm : ‖T.adjoint 1‖ = ‖T‖ := by
    simpa only [LinearIsometryEquiv.norm_map] using congrArg norm hdual
  have hval : T (T.adjoint 1) = ⟪T.adjoint 1, T.adjoint 1⟫_ℂ := by
    simpa only [InnerProductSpace.toDual_apply_apply] using
      congrArg (fun F : L →L[ℂ] ℂ ↦ F (T.adjoint 1)) hdual.symm
  rw [hval, inner_self_eq_norm_sq_to_K, hnorm]
  push_cast; rfl

private lemma opNorm_lt_one_of_posSemidef_one_sub_mul {L₁ : Type*} [NormedAddCommGroup L₁]
    [InnerProductSpace ℂ L₁] [CompleteSpace L₁] {k s : X → X → ℂ} (hk : Matrix.PosSemidef k)
    (hk_diag : ∀ x, k x x ≠ 0) (hs : Matrix.PosSemidef s) {Ψ : X → (L₁ →L[ℂ] ℂ)}
    (hk_fac : ∀ z w, k z w = (1 - Ψ z ((Ψ w).adjoint 1)) * s z w) :
    (∀ x, s x x ≠ 0) ∧ ∀ x, ‖Ψ x‖ < 1 := by
  have hs_diag (x : X) : s x x ≠ 0 := fun h0 ↦ hk_diag x (by rw [hk_fac x x, h0, mul_zero])
  refine ⟨hs_diag, fun x ↦ ?_⟩
  have hkx_pos : 0 < (k x x).re := psd_re_diag_pos hk (hk_diag x)
  have hsx_pos : 0 < (s x x).re := psd_re_diag_pos hs (hs_diag x)
  have hre : (k x x).re = (1 - ‖Ψ x‖ ^ 2) * (s x x).re := by
    have h1 := congrArg Complex.re (hk_fac x x)
    rw [apply_adjoint_one_eq_norm_sq (Ψ x)] at h1
    conv_rhs at h1 => rw [psd_diag_eq_ofReal_re hs x]
    simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_self, mul_zero, sub_zero] at h1
    exact h1
  have hsq : ‖Ψ x‖ ^ 2 < 1 ^ 2 := by nlinarith
  exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma opNorm_le_one_of_posSemidef_multiplierDefectKernel {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {s : X → X → ℂ} (hs : Matrix.PosSemidef s) (hs_diag : ∀ x, s x x ≠ 0)
    {Φ : X → (E →L[ℂ] F)} (hΦ : (multiplierDefectKernel s s Φ).PosSemidef) (x : X) :
    ‖Φ x‖ ≤ 1 := by
  rw [← ContinuousLinearMap.adjoint.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  have hsx_pos : 0 < (s x x).re := psd_re_diag_pos hs (hs_diag x)
  have hquad := hΦ.re_sum_kernel' (Finsupp.single x v)
  simp only [Finsupp.sum_single_index, map_zero, inner_zero_left, inner_zero_right] at hquad
  have heval : RCLike.re ⟪multiplierDefectKernel s s Φ x x v, v⟫_ℂ =
      (s x x).re * (‖v‖ ^ 2 - ‖(Φ x).adjoint v‖ ^ 2) := by
    rw [multiplierDefectKernel_apply, inner_sub_left, inner_smul_left, inner_smul_left,
      ← ContinuousLinearMap.adjoint_inner_right (Φ x), inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K]
    simp only [map_sub, ← RCLike.ofReal_pow, RCLike.re_mul_ofReal, RCLike.conj_re,
      RCLike.re_to_complex]
    ring
  rw [heval] at hquad
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith)

/-- Pointwise strict-contraction and invertibility guarantee for the feedback denominator
`id - diagTensorOp N (Ψ z) ∘L Φ₂ z` associated with any contractive multiplier `Φ` of `s`. -/
theorem isUnit_id_sub_diagTensorOp_comp {L₁ L₂ : Type*}
    [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁] [CompleteSpace L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂] [CompleteSpace L₂]
    {k s : X → X → ℂ} (hk : Matrix.PosSemidef k) (hk_diag : ∀ x, k x x ≠ 0)
    (hs : Matrix.PosSemidef s) {Ψ : X → (L₁ →L[ℂ] ℂ)}
    (hk_fac : ∀ z w, k z w = (1 - Ψ z ((Ψ w).adjoint 1)) * s z w) {N : ℕ}
    {Φ : X → (EuclideanSpace ℂ (Fin N) →L[ℂ]
      WithLp 2 (PiLp 2 (fun _ : Fin N ↦ L₂) × PiLp 2 (fun _ : Fin N ↦ L₁)))}
    (hΦ : (multiplierDefectKernel s s Φ).PosSemidef) (z : X) :
    let Φ₂ := WithLp.sndL 2 ℂ (PiLp 2 (fun _ : Fin N ↦ L₂))
      (PiLp 2 (fun _ : Fin N ↦ L₁)) ∘L Φ z
    ‖diagTensorOp N (Ψ z) ∘L Φ₂‖ < 1 ∧
      IsUnit (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)) -
        diagTensorOp N (Ψ z) ∘L Φ₂) := by
  obtain ⟨hs_diag, hΨ_lt⟩ := opNorm_lt_one_of_posSemidef_one_sub_mul hk hk_diag hs hk_fac
  have hΦ_le : ‖Φ z‖ ≤ 1 := opNorm_le_one_of_posSemidef_multiplierDefectKernel hs hs_diag hΦ z
  let Φ₂ := WithLp.sndL 2 ℂ (PiLp 2 (fun _ : Fin N ↦ L₂))
    (PiLp 2 (fun _ : Fin N ↦ L₁)) ∘L Φ z
  have hΦ₂_le : ‖Φ₂‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (WithLp.norm_sndL_le_one 2 ℂ _ _) hΦ_le (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
  have hlt : ‖diagTensorOp N (Ψ z) ∘L Φ₂‖ < 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt <|
      (mul_le_mul (opNorm_diagTensorOp_le N (Ψ z)) hΦ₂_le (norm_nonneg _)
        (norm_nonneg _)).trans_lt (by linarith [hΨ_lt z])
  exact ⟨hlt, isUnit_one_sub_of_norm_lt_one hlt⟩

private def leechRowOp (N : ℕ) {L₁ L₂ : Type*}
    [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]
    (Gz : L₂ →L[ℂ] ℂ) (Ψz : L₁ →L[ℂ] ℂ)
    (Az : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) :
    WithLp 2 (PiLp 2 (fun _ : Fin N ↦ L₂) × PiLp 2 (fun _ : Fin N ↦ L₁)) →L[ℂ]
      EuclideanSpace ℂ (Fin N) :=
  diagTensorOp N Gz ∘L WithLp.fstL 2 ℂ (PiLp 2 (fun _ : Fin N ↦ L₂))
      (PiLp 2 (fun _ : Fin N ↦ L₁)) +
    (Az ∘L diagTensorOp N Ψz) ∘L WithLp.sndL 2 ℂ (PiLp 2 (fun _ : Fin N ↦ L₂))
      (PiLp 2 (fun _ : Fin N ↦ L₁))

private lemma leechRowOp_comp_adjoint_sub {L₁ L₂ : Type*}
    [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁] [CompleteSpace L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂] [CompleteSpace L₂]
    {k ℓ s : X → X → ℂ} {Ψ : X → (L₁ →L[ℂ] ℂ)} {G : X → (L₂ →L[ℂ] ℂ)}
    (hk_fac : ∀ z w, k z w = (1 - Ψ z ((Ψ w).adjoint 1)) * s z w)
    (hℓ_fac : ∀ z w, ℓ z w = s z w * G z ((G w).adjoint 1)) (N : ℕ)
    (Az Aw : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) (z w : X) :
    s z w • (leechRowOp N (G z) (Ψ z) Az ∘L (leechRowOp N (G w) (Ψ w) Aw).adjoint -
        Az ∘L Aw.adjoint) =
      ℓ z w • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)) -
        k z w • (Az ∘L Aw.adjoint) := by
  let M₂ := PiLp 2 (fun _ : Fin N ↦ L₂)
  let M₁ := PiLp 2 (fun _ : Fin N ↦ L₁)
  have hadj : (leechRowOp N (G w) (Ψ w) Aw).adjoint =
      WithLp.inlL 2 ℂ M₂ M₁ ∘L (diagTensorOp N (G w)).adjoint +
        WithLp.inrL 2 ℂ M₂ M₁ ∘L (diagTensorOp N (Ψ w)).adjoint ∘L Aw.adjoint := by
    simp only [leechRowOp, map_add, ContinuousLinearMap.adjoint_comp, WithLp.adjoint_fstL,
      WithLp.adjoint_sndL, ContinuousLinearMap.comp_assoc]
    rfl
  have hcomp : leechRowOp N (G z) (Ψ z) Az ∘L (leechRowOp N (G w) (Ψ w) Aw).adjoint =
      (diagTensorOp N (G z) ∘L (diagTensorOp N (G w)).adjoint) +
        Az ∘L (diagTensorOp N (Ψ z) ∘L (diagTensorOp N (Ψ w)).adjoint) ∘L Aw.adjoint := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, hadj]
    simp [leechRowOp]
  rw [hcomp, diagTensorOp_comp_adjoint, diagTensorOp_comp_adjoint]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, hk_fac z w, hℓ_fac z w, smul_sub, smul_add,
    smul_smul]
  module

private lemma leechRowOp_comp_eq_iff (N : ℕ) {L₁ L₂ : Type*}
    [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]
    (Gz : L₂ →L[ℂ] ℂ) (Ψz : L₁ →L[ℂ] ℂ)
    (Az : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (Φz : EuclideanSpace ℂ (Fin N) →L[ℂ]
      WithLp 2 (PiLp 2 (fun _ : Fin N ↦ L₂) × PiLp 2 (fun _ : Fin N ↦ L₁)))
    (hu : IsUnit (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)) -
      diagTensorOp N Ψz ∘L (WithLp.sndL 2 ℂ (PiLp 2 (fun _ : Fin N ↦ L₂))
        (PiLp 2 (fun _ : Fin N ↦ L₁)) ∘L Φz))) :
    leechRowOp N Gz Ψz Az ∘L Φz = Az ↔
      Az = (diagTensorOp N Gz ∘L (WithLp.fstL 2 ℂ (PiLp 2 (fun _ : Fin N ↦ L₂))
          (PiLp 2 (fun _ : Fin N ↦ L₁)) ∘L Φz)) ∘L
        Ring.inverse (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)) -
          diagTensorOp N Ψz ∘L (WithLp.sndL 2 ℂ (PiLp 2 (fun _ : Fin N ↦ L₂))
            (PiLp 2 (fun _ : Fin N ↦ L₁)) ∘L Φz)) := by
  let Φ₁ := WithLp.fstL 2 ℂ (PiLp 2 (fun _ : Fin N ↦ L₂))
    (PiLp 2 (fun _ : Fin N ↦ L₁)) ∘L Φz
  let Φ₂ := WithLp.sndL 2 ℂ (PiLp 2 (fun _ : Fin N ↦ L₂))
    (PiLp 2 (fun _ : Fin N ↦ L₁)) ∘L Φz
  let D := ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)) - diagTensorOp N Ψz ∘L Φ₂
  change leechRowOp N Gz Ψz Az ∘L Φz = Az ↔ Az = (diagTensorOp N Gz ∘L Φ₁) ∘L Ring.inverse D
  have hexp : leechRowOp N Gz Ψz Az ∘L Φz = diagTensorOp N Gz ∘L Φ₁ +
      Az ∘L (diagTensorOp N Ψz ∘L Φ₂) := by
    ext v; simp [leechRowOp, Φ₁, Φ₂]
  have hmul_inv : D ∘L Ring.inverse D = ContinuousLinearMap.id ℂ _ :=
    Ring.mul_inverse_cancel D hu
  have hinv_mul : Ring.inverse D ∘L D = ContinuousLinearMap.id ℂ _ :=
    Ring.inverse_mul_cancel D hu
  rw [hexp]
  constructor
  · intro h
    have hD : Az ∘L D = diagTensorOp N Gz ∘L Φ₁ := by
      simp only [D, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
      exact sub_eq_iff_eq_add.mpr h.symm
    calc Az = Az ∘L (D ∘L Ring.inverse D) := by rw [hmul_inv, ContinuousLinearMap.comp_id]
      _ = (Az ∘L D) ∘L Ring.inverse D := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = (diagTensorOp N Gz ∘L Φ₁) ∘L Ring.inverse D := by rw [hD]
  · intro h
    have hD : Az ∘L D = diagTensorOp N Gz ∘L Φ₁ := by
      rw [h, ContinuousLinearMap.comp_assoc, hinv_mul, ContinuousLinearMap.comp_id]
    simp only [D, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id] at hD
    rw [← hD]; abel

private lemma posSemidef_opKernel_conj {M E : Type*}
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {K : Matrix X X (M →L[ℂ] M)} (hK : K.PosSemidef) (H : X → (M →L[ℂ] E)) :
    (Matrix.of fun z w ↦ H z ∘L K z w ∘L (H w).adjoint).PosSemidef := by
  classical
  have hHerm := hK.isHermitian
  rw [posSemidef_iff_re_sum_kernel']; refine ⟨?_, fun vv ↦ ?_⟩
  · ext z w
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      show (K w z).adjoint = K z w from hHerm.apply z w, ContinuousLinearMap.comp_assoc]
  · let uu : X →₀ M := Finsupp.onFinset vv.support (fun x ↦ (H x).adjoint (vv x)) fun x hx ↦
      Finsupp.mem_support_iff.mpr fun h0 ↦ hx (by simp [h0])
    have hsub : uu.support ⊆ vv.support := Finsupp.support_onFinset_subset
    have heq : (vv.sum fun w v ↦ vv.sum fun z u ↦
          ⟪(Matrix.of fun a b ↦ H a ∘L K a b ∘L (H b).adjoint) z w v, u⟫_ℂ) =
        uu.sum fun w v' ↦ uu.sum fun z u' ↦ ⟪K z w v', u'⟫_ℂ := by
      rw [Finsupp.sum_of_support_subset uu hsub _ (fun _ _ ↦ by simp)]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finsupp.sum_of_support_subset uu hsub _ (fun _ _ ↦ by simp)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [Matrix.of_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right, uu, Finsupp.onFinset_apply]
    exact heq ▸ hK.re_sum_kernel' uu

private lemma eq_zero_of_mul_conjTranspose_diag_nonpos {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    {c : ℂ} (hc_pos : 0 < c.re) (hc_im : c.im = 0)
    (h : ∀ a : Fin N, 0 ≤ (-(c * (A * Aᴴ) a a)).re) : A = 0 := by
  ext a b; have ha := h a
  have hre : ((A * Aᴴ) a a).re = ∑ r : Fin N, ‖A a r‖ ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.re_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have him : ((A * Aᴴ) a a).im = 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.im_sum]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [Complex.mul_conj, Complex.ofReal_im]
  rw [Complex.neg_re, Complex.mul_re, hc_im, him, mul_zero, sub_zero, hre] at ha
  have hsum : ∑ r : Fin N, ‖A a r‖ ^ 2 ≤ 0 := by
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin N)))
      (f := fun r ↦ ‖A a r‖ ^ 2) (fun r _ ↦ sq_nonneg _)]
  have h0 : ‖A a b‖ ^ 2 = 0 :=
    le_antisymm ((Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖A a r‖)
      (Finset.mem_univ b)).trans hsum) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

private lemma isCompletePickKernel_submatrix {s : X → X → ℂ} (hs : IsCompletePickKernel s)
    (B : Set X) : IsCompletePickKernel fun z w : B ↦ s z.1 w.1 := by
  rcases isCompletePickPair_iff.mp (isCompletePickKernel_iff.mp hs) with ⟨hs_psd, _, hcp⟩
  refine isCompletePickKernel_iff.mpr (isCompletePickPair_iff.mpr
    ⟨hs_psd.submatrix Subtype.val, hs_psd.submatrix Subtype.val, fun n N z W hP ↦ ?_⟩)
  have hP' : (pickMatrix s s (fun i ↦ (z i).1) W).PosSemidef := by
    have heq : pickMatrix s s (fun i ↦ (z i).1) W =
        pickMatrix (fun a b : B ↦ s a.1 b.1) (fun a b : B ↦ s a.1 b.1) z W := by
      ext ⟨i, a⟩ ⟨j, b⟩; simp [pickMatrix_apply]
    exact heq ▸ hP
  obtain ⟨Φ, hΦ_psd, hΦ_int⟩ := hcp n N (fun i ↦ (z i).1) W hP'
  refine ⟨fun x ↦ Φ x.1, ?_, hΦ_int⟩
  have heq : matrixMultiplierDefect (fun a b : B ↦ s a.1 b.1) (fun a b : B ↦ s a.1 b.1)
      (fun x ↦ Φ x.1) = (matrixMultiplierDefect s s Φ).submatrix (Prod.map Subtype.val id)
        (Prod.map Subtype.val id) := by ext ⟨x, a⟩ ⟨y, b⟩; simp [matrixMultiplierDefect_apply]
  exact heq ▸ hΦ_psd.submatrix _

private lemma posSemidef_matrix_of_block_partition {P : Set (Set X)} (hP_cov : ⋃₀ P = Set.univ)
    {N : ℕ} {M : Matrix (X × Fin N) (X × Fin N) ℂ}
    (hM_out : ∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → ∀ x ∈ B₁, ∀ y ∈ B₂, ∀ a b : Fin N,
      M (x, a) (y, b) = 0)
    (hM_in : ∀ B ∈ P,
      (M.submatrix (Prod.map (Subtype.val : B → X) id)
        (Prod.map (Subtype.val : B → X) id)).PosSemidef) :
    M.PosSemidef := by
  classical
  have hmem (x : X) : ∃ B ∈ P, x ∈ B := Set.mem_sUnion.mp (hP_cov.symm ▸ Set.mem_univ x)
  choose blk hblk_mem hblk_in using hmem
  refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr ⟨fun ⟨x, a⟩ ⟨y, b⟩ ↦ ?_,
    fun {ι} _ v c ↦ ?_⟩
  · by_cases hsame : blk x = blk y
    · simpa [Matrix.submatrix_apply, Prod.map_apply] using
        (hM_in (blk x) (hblk_mem x)).isHermitian.apply
          (⟨y, hsame ▸ hblk_in y⟩, b) (⟨x, hblk_in x⟩, a)
    · rw [hM_out (blk x) (hblk_mem x) (blk y) (hblk_mem y) hsame x (hblk_in x) y (hblk_in y) a b,
        hM_out (blk y) (hblk_mem y) (blk x) (hblk_mem x) (Ne.symm hsame) y (hblk_in y) x
          (hblk_in x) b a, star_zero]
  · let Bs : Finset (Set X) := Finset.univ.image fun r : ι ↦ blk (v r).1
    have hfib (f : ι → ℂ) : ∑ r : ι, f r =
        ∑ B ∈ Bs, ∑ r ∈ Finset.univ.filter (fun r : ι ↦ blk (v r).1 = B), f r :=
      (Finset.sum_fiberwise_of_maps_to
        (fun r _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ r)) f).symm
    have hsplit : (∑ r : ι, ∑ s_idx : ι, star (c r) * M (v r) (v s_idx) * c s_idx) =
        ∑ B ∈ Bs, ∑ r ∈ Finset.univ.filter (fun r : ι ↦ blk (v r).1 = B),
          ∑ s_idx ∈ Finset.univ.filter (fun s_idx : ι ↦ blk (v s_idx).1 = B),
            star (c r) * M (v r) (v s_idx) * c s_idx := by
      rw [hfib]; refine Finset.sum_congr rfl fun B hB ↦ Finset.sum_congr rfl fun r hr ↦ ?_
      have hBr : blk (v r).1 = B := (Finset.mem_filter.mp hr).2
      rw [hfib, Finset.sum_eq_single B]
      · intro B' _ hB'B; refine Finset.sum_eq_zero fun s_idx hs_idx ↦ ?_
        have hM0 : M ((v r).1, (v r).2) ((v s_idx).1, (v s_idx).2) = 0 :=
          hM_out (blk (v r).1) (hblk_mem _) (blk (v s_idx).1) (hblk_mem _)
            (by rw [hBr, (Finset.mem_filter.mp hs_idx).2]; exact hB'B.symm)
            _ (hblk_in _) _ (hblk_in _) (v r).2 (v s_idx).2
        simp [hM0]
      · intro hnot; exact absurd hB hnot
    rw [hsplit]; refine Finset.sum_nonneg fun B hB ↦ ?_
    obtain ⟨r₀, _, rfl⟩ := Finset.mem_image.mp hB
    let SB : Finset ι := Finset.univ.filter (fun r : ι ↦ blk (v r).1 = blk (v r₀).1)
    have hsub :=
      (TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mp
        (hM_in (blk (v r₀).1) (hblk_mem (v r₀).1))).2 (ι := SB)
        (fun r ↦ (⟨(v r.1).1, (Finset.mem_filter.mp r.2).2 ▸ hblk_in (v r.1).1⟩, (v r.1).2))
        (fun r ↦ c r.1)
    have hcoe :
        (∑ r : SB, ∑ s_idx : SB, star (c r.1) *
            (M.submatrix (Prod.map Subtype.val id) (Prod.map Subtype.val id))
              (⟨(v r.1).1, (Finset.mem_filter.mp r.2).2 ▸ hblk_in (v r.1).1⟩, (v r.1).2)
              (⟨(v s_idx.1).1, (Finset.mem_filter.mp s_idx.2).2 ▸ hblk_in (v s_idx.1).1⟩,
                (v s_idx.1).2) * c s_idx.1) =
          ∑ r ∈ SB, ∑ s_idx ∈ SB, star (c r) * M (v r) (v s_idx) * c s_idx := by
      simp only [Matrix.submatrix_apply, Prod.map_apply, id_eq, Prod.mk.eta]
      rw [Finset.sum_coe_sort SB
        (f := fun r ↦ ∑ s_idx : SB, star (c r) * M (v r) (v s_idx.1) * c s_idx.1)]
      exact Finset.sum_congr rfl fun r _ ↦
        Finset.sum_coe_sort SB (f := fun s_idx ↦ star (c r) * M (v r) (v s_idx) * c s_idx)
    exact hcoe ▸ hsub

end Helpers

/-! ### 3. Redheffer–Leech Multiplier Parametrization and Leech Sufficiency Proof -/

section MainResults

variable {X : Type*}

/-- **Redheffer–Leech parametrization of contractive matrix multipliers**: suppose `s` is an
irreducible complete Pick kernel on `X`, `k z w = (1 - Ψ z ((Ψ w).adjoint 1)) * s z w` is positive
semidefinite with nonvanishing diagonal, and `ℓ z w = s z w * G z ((G w).adjoint 1)`. Then a
matrix-valued function `R : X → Matrix (Fin N) (Fin N) ℂ` has positive-semidefinite defect kernel
`matrixMultiplierDefect k ℓ R` if and only if there exists a contractive multiplier
`Φ = (Φ₁, Φ₂)` of `s` such that `id - diagTensorOp N (Ψ z) ∘L Φ₂ z` is pointwise invertible and
`R z` is given by `(diagTensorOp N (G z) ∘L Φ₁ z) ∘L (id - diagTensorOp N (Ψ z) ∘L Φ₂ z)⁻¹ʳ`. -/
theorem isContractiveMatrixMultiplier_iff_exists_leech_param {L₁ L₂ : Type*}
    [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁] [CompleteSpace L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂] [CompleteSpace L₂]
    {k ℓ s : X → X → ℂ} (hs_cp : IsCompletePickKernel s) (hirr : IsIrreducibleKernel s)
    (hk : Matrix.PosSemidef k) (hk_diag : ∀ x, k x x ≠ 0)
    {Ψ : X → (L₁ →L[ℂ] ℂ)} {G : X → (L₂ →L[ℂ] ℂ)}
    (hk_fac : ∀ z w, k z w = (1 - Ψ z ((Ψ w).adjoint 1)) * s z w)
    (hℓ_fac : ∀ z w, ℓ z w = s z w * G z ((G w).adjoint 1))
    {N : ℕ} (R : X → Matrix (Fin N) (Fin N) ℂ) :
    (matrixMultiplierDefect k ℓ R).PosSemidef ↔
      ∃ Φ : X → (EuclideanSpace ℂ (Fin N) →L[ℂ]
          WithLp 2 (PiLp 2 (fun _ : Fin N ↦ L₂) × PiLp 2 (fun _ : Fin N ↦ L₁))),
        (multiplierDefectKernel s s Φ).PosSemidef ∧
        ∀ z : X,
          let Φ₁ := WithLp.fstL 2 ℂ (PiLp 2 (fun _ : Fin N ↦ L₂))
            (PiLp 2 (fun _ : Fin N ↦ L₁)) ∘L Φ z
          let Φ₂ := WithLp.sndL 2 ℂ (PiLp 2 (fun _ : Fin N ↦ L₂))
            (PiLp 2 (fun _ : Fin N ↦ L₁)) ∘L Φ z
          IsUnit (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)) -
              diagTensorOp N (Ψ z) ∘L Φ₂) ∧
            (R z).toEuclideanLin.toContinuousLinearMap =
              (diagTensorOp N (G z) ∘L Φ₁) ∘L
                Ring.inverse (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)) -
                  diagTensorOp N (Ψ z) ∘L Φ₂) := by
  let Rop : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) :=
    fun z ↦ (R z).toEuclideanLin.toContinuousLinearMap
  let HR : X → (WithLp 2 (PiLp 2 (fun _ : Fin N ↦ L₂) × PiLp 2 (fun _ : Fin N ↦ L₁)) →L[ℂ]
      EuclideanSpace ℂ (Fin N)) := fun z ↦ leechRowOp N (G z) (Ψ z) (Rop z)
  obtain ⟨hs_diag, -⟩ := opNorm_lt_one_of_posSemidef_one_sub_mul hk hk_diag hs_cp.posSemidef hk_fac
  constructor
  · intro hR_mat_psd
    let U : Set X := Set.univ
    let A : U → _ := fun z ↦ HR z.1
    let B : U → _ := fun z ↦ Rop z.1
    have hAB_psd : (Matrix.of fun z w : U ↦
        s z.1 w.1 • (A z ∘L (A w).adjoint - B z ∘L (B w).adjoint)).PosSemidef := by
      have hU_mat : (matrixMultiplierDefect (fun z w : U ↦ k z.1 w.1) (fun z w : U ↦ ℓ z.1 w.1)
          (fun z : U ↦ R z.1)).PosSemidef := by
        have hsub : matrixMultiplierDefect (fun z w : U ↦ k z.1 w.1) (fun z w : U ↦ ℓ z.1 w.1)
            (fun z : U ↦ R z.1) =
            (matrixMultiplierDefect k ℓ R).submatrix (Prod.map Subtype.val id)
              (Prod.map Subtype.val id) := by
          ext ⟨z, a⟩ ⟨w, b⟩; simp [matrixMultiplierDefect_apply]
        exact hsub ▸ hR_mat_psd.submatrix _
      have hU_op := (posSemidef_matrixMultiplierDefect_iff
        (fun z w : U ↦ k z.1 w.1) (fun z w : U ↦ ℓ z.1 w.1) (fun z : U ↦ R z.1)).mp hU_mat
      have heq : (Matrix.of fun z w : U ↦
            s z.1 w.1 • (A z ∘L (A w).adjoint - B z ∘L (B w).adjoint)) =
          multiplierDefectKernel (fun z w : U ↦ k z.1 w.1) (fun z w : U ↦ ℓ z.1 w.1) B := by
        refine Matrix.ext fun z w ↦ ?_
        rw [Matrix.of_apply, multiplierDefectKernel_def, Matrix.of_apply]
        exact leechRowOp_comp_adjoint_sub hk_fac hℓ_fac N (Rop z.1) (Rop w.1) z.1 w.1
      exact heq ▸ hU_op
    obtain ⟨Φ, hΦ_psd, hΦ_int⟩ :=
      leech_of_isIrreducible_isCompletePickKernel hs_cp hs_diag hirr U A B hAB_psd
    refine ⟨Φ, hΦ_psd, fun z ↦ ?_⟩
    have hu := (isUnit_id_sub_diagTensorOp_comp hk hk_diag hs_cp.posSemidef hk_fac hΦ_psd z).2
    refine ⟨hu, ?_⟩
    exact (leechRowOp_comp_eq_iff N (G z) (Ψ z) (Rop z) (Φ z) hu).mp
      (hΦ_int ⟨z, Set.mem_univ z⟩)
  · rintro ⟨Φ, hΦ_psd, hΦ_eq⟩
    rw [posSemidef_matrixMultiplierDefect_iff]
    have hHR_Φ (z : X) : HR z ∘L Φ z = Rop z := by
      obtain ⟨hu, hz⟩ := hΦ_eq z
      exact (leechRowOp_comp_eq_iff N (G z) (Ψ z) (Rop z) (Φ z) hu).mpr hz
    have heq : multiplierDefectKernel k ℓ Rop =
        Matrix.of fun z w ↦ HR z ∘L multiplierDefectKernel s s Φ z w ∘L (HR w).adjoint := by
      refine Matrix.ext fun z w ↦ ?_
      have h1 := leechRowOp_comp_adjoint_sub hk_fac hℓ_fac N (Rop z) (Rop w) z w
      have h2 : s z w • (HR z ∘L (HR w).adjoint - Rop z ∘L (Rop w).adjoint) =
          HR z ∘L multiplierDefectKernel s s Φ z w ∘L (HR w).adjoint := by
        conv_lhs => rw [← hHR_Φ z, ← hHR_Φ w]
        refine ContinuousLinearMap.ext fun u ↦ ?_
        simp only [multiplierDefectKernel_apply, smul_apply, sub_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_comp, map_sub, map_smul,
          smul_sub]
      rw [multiplierDefectKernel_def, Matrix.of_apply, Matrix.of_apply, ← h1, h2]
    exact heq ▸ posSemidef_opKernel_conj hΦ_psd HR

private lemma leech_interpolate_on_irreducible {L₁ L₂ : Type*}
    [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁] [CompleteSpace L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂] [CompleteSpace L₂]
    {k ℓ s : X → X → ℂ} (hs_cp : IsCompletePickKernel s) (hirr : IsIrreducibleKernel s)
    (hk : Matrix.PosSemidef k) (hk_diag : ∀ x, k x x ≠ 0)
    {Ψ : X → (L₁ →L[ℂ] ℂ)} {G : X → (L₂ →L[ℂ] ℂ)}
    (hk_fac : ∀ z w, k z w = (1 - Ψ z ((Ψ w).adjoint 1)) * s z w)
    (hℓ_fac : ∀ z w, ℓ z w = s z w * G z ((G w).adjoint 1))
    {n N : ℕ} (z : Fin n → X) (W : Fin n → Matrix (Fin N) (Fin N) ℂ)
    (hP : (pickMatrix k ℓ z W).PosSemidef) :
    ∃ R : X → Matrix (Fin N) (Fin N) ℂ,
      (matrixMultiplierDefect k ℓ R).PosSemidef ∧ ∀ i : Fin n, R (z i) = W i := by
  obtain ⟨hs_diag, -⟩ := opNorm_lt_one_of_posSemidef_one_sub_mul hk hk_diag hs_cp.posSemidef hk_fac
  have hW_eq (i j : Fin n) (hij : z i = z j) : W i = W j := by
    refine sub_eq_zero.mp <| eq_zero_of_mul_conjTranspose_diag_nonpos
      (psd_re_diag_pos hk (hk_diag (z i))) (psd_im_diag_zero hk (z i)) fun a ↦ ?_
    let idx2 : Fin 2 → Fin n × Fin N := ![(i, a), (j, a)]
    let M2 := (pickMatrix k ℓ z W).submatrix idx2 idx2
    have hquad : 0 ≤ (star (![(1 : ℂ), -1]) ⬝ᵥ M2 *ᵥ ![(1 : ℂ), -1]).re :=
      (hP.submatrix idx2).re_dotProduct_nonneg ![(1 : ℂ), -1]
    have hval : star (![(1 : ℂ), -1]) ⬝ᵥ M2 *ᵥ ![(1 : ℂ), -1] =
        -(k (z i) (z i) * (((W i - W j) * (W i - W j)ᴴ) a a)) := by
      simp only [M2, idx2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.star_apply, star_one, star_neg, Matrix.submatrix_apply,
        pickMatrix_apply, Matrix.one_apply_eq, mul_one, hij, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.conjTranspose_sub, Matrix.sub_apply]
      ring
    rwa [hval] at hquad
  let Y : Set X := Set.range z
  let idx : Y → Fin n := fun y ↦ y.2.choose
  have hidx (y : Y) : z (idx y) = y.1 := y.2.choose_spec
  let B : Y → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) :=
    fun y ↦ (W (idx y)).toEuclideanLin.toContinuousLinearMap
  let A : Y → (WithLp 2 (PiLp 2 (fun _ : Fin N ↦ L₂) × PiLp 2 (fun _ : Fin N ↦ L₁)) →L[ℂ]
      EuclideanSpace ℂ (Fin N)) := fun y ↦ leechRowOp N (G y.1) (Ψ y.1) (B y)
  have hAB_psd : (Matrix.of fun y₁ y₂ : Y ↦
      s y₁.1 y₂.1 • (A y₁ ∘L (A y₂).adjoint - B y₁ ∘L (B y₂).adjoint)).PosSemidef := by
    have hmat :
        (matrixMultiplierDefect (fun y₁ y₂ : Y ↦ k y₁.1 y₂.1) (fun y₁ y₂ : Y ↦ ℓ y₁.1 y₂.1)
          (fun y : Y ↦ W (idx y))).PosSemidef := by
      have heq :
          matrixMultiplierDefect (fun y₁ y₂ : Y ↦ k y₁.1 y₂.1) (fun y₁ y₂ : Y ↦ ℓ y₁.1 y₂.1)
              (fun y : Y ↦ W (idx y)) =
            (pickMatrix k ℓ z W).submatrix (fun p : Y × Fin N ↦ (idx p.1, p.2))
              (fun p : Y × Fin N ↦ (idx p.1, p.2)) := by ext ⟨y₁, a⟩ ⟨y₂, b⟩; simp [hidx]
      exact heq ▸ hP.submatrix _
    have hop := (posSemidef_matrixMultiplierDefect_iff
      (fun y₁ y₂ : Y ↦ k y₁.1 y₂.1) (fun y₁ y₂ : Y ↦ ℓ y₁.1 y₂.1)
      (fun y : Y ↦ W (idx y))).mp hmat
    have heq_op : (Matrix.of fun y₁ y₂ : Y ↦
          s y₁.1 y₂.1 • (A y₁ ∘L (A y₂).adjoint - B y₁ ∘L (B y₂).adjoint)) =
        multiplierDefectKernel (fun y₁ y₂ : Y ↦ k y₁.1 y₂.1) (fun y₁ y₂ : Y ↦ ℓ y₁.1 y₂.1) B := by
      refine Matrix.ext fun y₁ y₂ ↦ ?_
      rw [Matrix.of_apply, multiplierDefectKernel_def, Matrix.of_apply]
      exact leechRowOp_comp_adjoint_sub hk_fac hℓ_fac N (B y₁) (B y₂) y₁.1 y₂.1
    exact heq_op ▸ hop
  obtain ⟨Φ, hΦ_psd, hΦ_int⟩ :=
    leech_of_isIrreducible_isCompletePickKernel hs_cp hs_diag hirr Y A B hAB_psd
  let Φ₁ (x : X) := WithLp.fstL 2 ℂ (PiLp 2 (fun _ : Fin N ↦ L₂))
    (PiLp 2 (fun _ : Fin N ↦ L₁)) ∘L Φ x
  let Φ₂ (x : X) := WithLp.sndL 2 ℂ (PiLp 2 (fun _ : Fin N ↦ L₂))
    (PiLp 2 (fun _ : Fin N ↦ L₁)) ∘L Φ x
  let Rop (x : X) : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
    (diagTensorOp N (G x) ∘L Φ₁ x) ∘L
      Ring.inverse (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)) -
        diagTensorOp N (Ψ x) ∘L Φ₂ x)
  let R (x : X) : Matrix (Fin N) (Fin N) ℂ := Matrix.toEuclideanLin.symm (Rop x).toLinearMap
  have hR_eq (x : X) : (R x).toEuclideanLin.toContinuousLinearMap = Rop x :=
    ContinuousLinearMap.ext fun v ↦ by
      change Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm (Rop x).toLinearMap) v = Rop x v
      simp
  have hR_psd : (matrixMultiplierDefect k ℓ R).PosSemidef :=
    (isContractiveMatrixMultiplier_iff_exists_leech_param hs_cp hirr hk hk_diag hk_fac
      hℓ_fac R).mpr ⟨Φ, hΦ_psd, fun x ↦
        ⟨(isUnit_id_sub_diagTensorOp_comp hk hk_diag hs_cp.posSemidef hk_fac hΦ_psd x).2, hR_eq x⟩⟩
  refine ⟨R, hR_psd, fun i ↦ ?_⟩
  let y : Y := ⟨z i, ⟨i, rfl⟩⟩
  have hu := (isUnit_id_sub_diagTensorOp_comp hk hk_diag hs_cp.posSemidef hk_fac hΦ_psd (z i)).2
  have hBy : B y = Rop (z i) :=
    (leechRowOp_comp_eq_iff N (G (z i)) (Ψ (z i)) (B y) (Φ (z i)) hu).mp (hΦ_int y)
  have hRi : R (z i) = W (idx y) := Matrix.toEuclideanLin.injective <| LinearMap.ext fun v ↦
    congrArg (fun T : _ →L[ℂ] _ ↦ T v) ((hR_eq (z i)).trans hBy.symm)
  exact hRi.trans (hW_eq (idx y) i (hidx y))

/-- **Sufficiency of strong Shimorin certificates via Leech's theorem**: if `k` is positive
semidefinite with nonvanishing diagonal and `(k, ℓ)` admits a strong Shimorin certificate, then
`(k, ℓ)` is a complete Pick pair. -/
theorem isCompletePickPair_of_hasStrongShimorinCertificate_leech {k ℓ : X → X → ℂ}
    (hk : Matrix.PosSemidef k) (hk_diag : ∀ x, k x x ≠ 0)
    (hstr : HasStrongShimorinCertificate k ℓ) : IsCompletePickPair k ℓ := by
  classical
  rcases hasStrongShimorinCertificate_iff.mp hstr with ⟨s, hs⟩
  rcases isStrongShimorinCertificate_iff.mp hs with
    ⟨hs_cp, ⟨h, hh_psd, hk_fac⟩, ⟨g, hg_psd, hℓ_fac⟩⟩
  have hℓ : Matrix.PosSemidef ℓ :=
    (funext₂ hℓ_fac).symm ▸ posSemidef_mul' hs_cp.posSemidef hg_psd
  obtain ⟨P, ⟨hP_ne, hP_disj, hP_cov, hP_in, hP_out⟩, -⟩ :=
    ne_zero_on_block_of_isStrongShimorinCertificate hk hk_diag hs
  refine isCompletePickPair_iff.mpr ⟨hk, hℓ, fun n N z W hPick ↦ ?_⟩
  have hmem (x : X) : ∃ B ∈ P, x ∈ B := Set.mem_sUnion.mp (hP_cov.symm ▸ Set.mem_univ x)
  choose blk hblk_mem hblk_in using hmem
  have hblk_eq {B : Set X} (hB : B ∈ P) {x : X} (hx : x ∈ B) : blk x = B :=
    by_contra fun hne ↦ Set.disjoint_left.mp (hP_disj (hblk_mem x) hB hne) (hblk_in x) hx
  let Ψ : X → (hh_psd.KolmogorovSpace →L[ℂ] ℂ) := fun x ↦ innerSL ℂ (hh_psd.kolmogorovFeature x)
  let G : X → (hg_psd.KolmogorovSpace →L[ℂ] ℂ) := fun x ↦ innerSL ℂ (hg_psd.kolmogorovFeature x)
  have hΨ_inner (a b : X) : Ψ a ((Ψ b).adjoint 1) = h a b := by
    simp only [Ψ, ContinuousLinearMap.adjoint_innerSL_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, innerSL_apply_apply,
      Matrix.PosSemidef.inner_kolmogorovFeature]
  have hG_inner (a b : X) : G a ((G b).adjoint 1) = g a b := by
    simp only [G, ContinuousLinearMap.adjoint_innerSL_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, innerSL_apply_apply,
      Matrix.PosSemidef.inner_kolmogorovFeature]
  have hblock_solve (B : Set X) (hB : B ∈ P) :
      ∃ RB : X → Matrix (Fin N) (Fin N) ℂ,
        (matrixMultiplierDefect (fun a b : B ↦ k a.1 b.1) (fun a b : B ↦ ℓ a.1 b.1)
          (fun a : B ↦ RB a.1)).PosSemidef ∧
        ∀ i : Fin n, z i ∈ B → RB (z i) = W i := by
    let sB : B → B → ℂ := fun a b ↦ s a.1 b.1
    let kB : B → B → ℂ := fun a b ↦ k a.1 b.1
    let ℓB : B → B → ℂ := fun a b ↦ ℓ a.1 b.1
    have hsB_cp : IsCompletePickKernel sB := isCompletePickKernel_submatrix hs_cp B
    have hsB_irr : IsIrreducibleKernel sB := by
      refine isIrreducibleKernel_iff.mpr ⟨(hP_ne B hB).coe_sort, ?_⟩
      rintro ⟨X₁, X₂, ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, -, -, hzero⟩
      exact (hP_in B hB a₁.1 a₁.2 a₂.1 a₂.2).1 (hzero a₁ ha₁ a₂ ha₂)
    let IB : Finset (Fin n) := Finset.univ.filter fun i ↦ z i ∈ B
    let eB : Fin (Fintype.card IB) ≃ IB := (Fintype.equivFin IB).symm
    let zB : Fin (Fintype.card IB) → B :=
      fun j ↦ ⟨z (eB j).1, (Finset.mem_filter.mp (eB j).2).2⟩
    let WB : Fin (Fintype.card IB) → Matrix (Fin N) (Fin N) ℂ := fun j ↦ W (eB j).1
    have hPB : (pickMatrix kB ℓB zB WB).PosSemidef := by
      have heq : pickMatrix kB ℓB zB WB =
          (pickMatrix k ℓ z W).submatrix (fun p ↦ ((eB p.1).1, p.2))
            (fun p ↦ ((eB p.1).1, p.2)) := by
        ext ⟨j₁, a⟩ ⟨j₂, b⟩; simp [pickMatrix_apply, kB, ℓB, zB, WB]
      exact heq ▸ hPick.submatrix _
    have hkB_psd : Matrix.PosSemidef kB := hk.submatrix Subtype.val
    obtain ⟨RB₀, hRB₀_psd, hRB₀_int⟩ := leech_interpolate_on_irreducible hsB_cp hsB_irr
      hkB_psd (fun a ↦ hk_diag a.1) (Ψ := fun a : B ↦ Ψ a.1) (G := fun a : B ↦ G a.1)
      (fun a b ↦ by dsimp only [kB, sB]; rw [hΨ_inner, hk_fac])
      (fun a b ↦ by dsimp only [ℓB, sB]; rw [hG_inner, hℓ_fac]) zB WB hPB
    let RB : X → Matrix (Fin N) (Fin N) ℂ := fun x ↦ if hx : x ∈ B then RB₀ ⟨x, hx⟩ else 0
    have hRB_on : (fun a : B ↦ RB a.1) = RB₀ := funext fun a ↦ by simp [RB]
    refine ⟨RB, hRB_on ▸ hRB₀_psd, fun i hi ↦ ?_⟩
    have hiIB : i ∈ IB := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    simpa [RB, hi, zB, WB] using hRB₀_int (eB.symm ⟨i, hiIB⟩)
  choose RB hRB_psd hRB_int using fun B : P ↦ hblock_solve B.1 B.2
  let R (x : X) : Matrix (Fin N) (Fin N) ℂ := RB ⟨blk x, hblk_mem x⟩ x
  refine ⟨R, ?_, fun i ↦ hRB_int ⟨blk (z i), hblk_mem (z i)⟩ i (hblk_in (z i))⟩
  refine posSemidef_matrix_of_block_partition hP_cov (fun B₁ hB₁ B₂ hB₂ hne x hx y hy a b ↦ ?_)
    (fun B hB ↦ ?_)
  · obtain ⟨hkxy, hℓxy, -⟩ := hP_out B₁ hB₁ B₂ hB₂ hne x hx y hy
    simp [matrixMultiplierDefect_apply, hkxy, hℓxy]
  · have hR_B (a : B) : R a.1 = RB ⟨B, hB⟩ a.1 := by
      have hBp : (⟨blk a.1, hblk_mem a.1⟩ : P) = ⟨B, hB⟩ := Subtype.ext (hblk_eq hB a.2)
      dsimp only [R]; rw [hBp]
    have heq : (matrixMultiplierDefect k ℓ R).submatrix
        (Prod.map (Subtype.val : B → X) id) (Prod.map (Subtype.val : B → X) id) =
        matrixMultiplierDefect (fun a b : B ↦ k a.1 b.1) (fun a b : B ↦ ℓ a.1 b.1)
          (fun a : B ↦ RB ⟨B, hB⟩ a.1) := by
      ext ⟨x, a⟩ ⟨y, b⟩; simp [matrixMultiplierDefect_apply, hR_B]
    exact heq ▸ hRB_psd ⟨B, hB⟩

end MainResults

end Papers.arxiv_2405_16319
