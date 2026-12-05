module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor Mirjanić and Challenger Mishra, "Symbolic Approximations to Ricci-flat Metrics Via Extrinsic
Symmetries of Calabi-Yau Hypersurfaces", arXiv:2412.19778 (v1), https://arxiv.org/abs/2412.19778.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2412_19778.FermatHypersurfaces

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Extrinsic Symmetries Conjecture, Feature Factorizations, and Dimension-1 Orbit Theorem

Formalization of Sections 3.3, 4, and 6 (conjectures and cross-dimensional embeddings) of
Viktor Mirjanić and Challenger Mishra, *"Symbolic Approximations to Ricci-flat Metrics Via
Extrinsic Symmetries of Calabi-Yau Hypersurfaces"* (`arXiv:2412.19778v1`):

## Source correspondence (`arXiv:2412.19778v1`)

- §3.3: `projDiffSym`, `ambientGradNormSqRatio`, `unitaryPolySym`,
  `unitaryPolySym_le_projDiffSym_gradNormSqRatio`, `ExtrinsicSymmetriesConjecture`
  (Conjecture 3.2, `\label{thm:hidden_sym}`), and `sledgehammer_u1_symmetry`
  (Proposition 3.3, `\label{prop:sledgehammer}`).
- §4.1 & Appendix A.2: `phi_by_norms_of_extrinsic_sym` (Proposition 4.1,
  `\label{prop:phi_by_norms}`) and `not_norms_in_general_iff` (Proposition 4.2 / A.5,
  `\label{prop:not_norms_in_general}`): isometry-invariant functions factor through coordinate
  norms for all `f` if and only if `d = 1`.
- §4.2 (`sec:01mixed`): `mixed01_feature_factorization` and `mixed01_real_feature_factorization`.
- §6: `fermat_power_embedding`, `SelfSimilarityConjecture` (Conjecture 6.1,
  `\label{conj:self_similarity}`), `GlobalExtremaConjecture` (Conjecture 6.2),
  `DerivativeBoundsConjecture` (Conjecture 6.3), and `ProportionalMetricLocusConjecture`
  (Conjecture 6.6).

## Formalization notes

In `body.tex:654-656`, the cross-dimensional Fermat power-scaling formula prints exponent `a / b`
instead of `(a + 2) / (b + 2)` (which matches the example `3 / 4` on line 656);
`fermat_power_embedding` uses the exact homogeneous exponent `(n₁ + 1) / (n₂ + 1)` (`n = d + 1`).
-/

public section
noncomputable section

open Finset Function Matrix MvPolynomial Projectivization Set
open scoped ContDiff ComplexConjugate LinearAlgebra.Projectivization Manifold MatrixGroups

namespace Papers.arxiv_2412_19778

/-! ### Section 4: Extrinsic Symmetries Conjecture and Feature Factorizations -/

/-- Symmetry subgroup `Sym(f) ≤ Diff(ℙⁿ)` stabilizing `f : ℙ ℂ (Fin (n + 1) → ℂ) → ℝ`. -/
def projDiffSym (n : ℕ) (f : ℙ ℂ (Fin (n + 1) → ℂ) → ℝ) :
    Subgroup (ℙ ℂ (Fin (n + 1) → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n → ℂ)⟯
      ℙ ℂ (Fin (n + 1) → ℂ)) where
  carrier := {ψ | ∀ p, f (ψ p) = f p}
  one_mem' _ := rfl
  mul_mem' {ψ φ} hψ hφ p := by change f (ψ (φ p)) = f p; rw [hψ, hφ]
  inv_mem' {ψ} hψ p := by have h := hψ (ψ.symm p); simpa using h.symm

@[simp, grind =]
theorem mem_projDiffSym_iff {n : ℕ} {f : ℙ ℂ (Fin (n + 1) → ℂ) → ℝ}
    {ψ : ℙ ℂ (Fin (n + 1) → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n → ℂ)⟯ ℙ ℂ (Fin (n + 1) → ℂ)} :
    ψ ∈ projDiffSym n f ↔ ∀ p, f (ψ p) = f p :=
  Iff.rfl

/-- View a complex `C^∞` diffeomorphism of `ℙⁿ` as a real `C^∞` diffeomorphism. -/
@[expose] def toRealDiffHom {n : ℕ}
    (ψ : ℙ ℂ (Fin (n + 1) → ℂ) ≃ₘ^∞⟮𝓘(ℂ, Fin n → ℂ), 𝓘(ℂ, Fin n → ℂ)⟯ ℙ ℂ (Fin (n + 1) → ℂ)) :
    ℙ ℂ (Fin (n + 1) → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n → ℂ)⟯ ℙ ℂ (Fin (n + 1) → ℂ) where
  toEquiv := ψ.toEquiv
  contMDiff_toFun := by simpa using ψ.contMDiff_toFun.restrictScalars ℝ
  contMDiff_invFun := by simpa using ψ.contMDiff_invFun.restrictScalars ℝ

@[simp, grind =]
theorem toRealDiffHom_apply {n : ℕ}
    (ψ : ℙ ℂ (Fin (n + 1) → ℂ) ≃ₘ^∞⟮𝓘(ℂ, Fin n → ℂ), 𝓘(ℂ, Fin n → ℂ)⟯ ℙ ℂ (Fin (n + 1) → ℂ))
    (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    toRealDiffHom ψ p = ψ p := rfl

private lemma proj_homog_div_mk {m k : ℕ} (F G : (Fin m → ℂ) → ℝ)
    (hF : ∀ (a : ℂˣ) (Z : Fin m → ℂ), F (a • Z) = (‖(a : ℂ)‖ ^ 2) ^ k * F Z)
    (hG : ∀ (a : ℂˣ) (Z : Fin m → ℂ), G (a • Z) = (‖(a : ℂ)‖ ^ 2) ^ k * G Z)
    (Z : Fin m → ℂ) (hZ : Z ≠ 0) :
    F (Projectivization.mk ℂ Z hZ).rep / G (Projectivization.mk ℂ Z hZ).rep = F Z / G Z := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ Z hZ
  have hc0 : (‖(a : ℂ)‖ ^ 2) ^ k ≠ 0 :=
    pow_ne_zero k (pow_ne_zero 2 (norm_ne_zero_iff.mpr a.ne_zero))
  rw [← ha, hF, hG, mul_div_mul_left _ _ hc0]

/-- Ambient gradient norm-squared ratio `‖∇Q(Z)‖² / ‖Z‖^{2n}` on `ℙ ℂ (Fin (n + 1) → ℂ)`. -/
def ambientGradNormSqRatio {n : ℕ} (Q : MvPolynomial (Fin (n + 1)) ℂ)
    (p : ℙ ℂ (Fin (n + 1) → ℂ)) : ℝ :=
  (∑ i : Fin (n + 1), ‖MvPolynomial.eval p.rep (MvPolynomial.pderiv i Q)‖ ^ 2) /
    (∑ i : Fin (n + 1), ‖p.rep i‖ ^ 2) ^ n

private lemma isHomogeneous_pderiv {n : ℕ} {Q : MvPolynomial (Fin (n + 1)) ℂ}
    (hQ : Q.IsHomogeneous (n + 1)) (i : Fin (n + 1)) :
    (MvPolynomial.pderiv i Q).IsHomogeneous n := by
  intro d hd; rw [MvPolynomial.coeff_pderiv] at hd
  have hw := hQ (left_ne_zero_of_mul hd)
  rw [map_add] at hw
  have h1 : Finsupp.weight (1 : Fin (n + 1) → ℕ) (Finsupp.single i 1) = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]; simp
  rw [h1] at hw
  exact Nat.add_right_cancel hw

/-- For homogeneous `Q` of degree `n + 1`, `ambientGradNormSqRatio Q` evaluates directly on any
nonzero homogeneous representative `Z`. -/
theorem ambientGradNormSqRatio_mk {n : ℕ} {Q : MvPolynomial (Fin (n + 1)) ℂ}
    (hQ : Q.IsHomogeneous (n + 1)) (Z : Fin (n + 1) → ℂ) (hZ : Z ≠ 0) :
    ambientGradNormSqRatio Q (Projectivization.mk ℂ Z hZ) =
      (∑ i : Fin (n + 1), ‖MvPolynomial.eval Z (MvPolynomial.pderiv i Q)‖ ^ 2) /
        (∑ i : Fin (n + 1), ‖Z i‖ ^ 2) ^ n := by
  unfold ambientGradNormSqRatio
  refine proj_homog_div_mk (k := n)
    (fun W ↦ ∑ i : Fin (n + 1), ‖MvPolynomial.eval W (MvPolynomial.pderiv i Q)‖ ^ 2)
    (fun W ↦ (∑ i : Fin (n + 1), ‖W i‖ ^ 2) ^ n) (fun a W ↦ ?_) (fun a W ↦ ?_) Z hZ
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Units.smul_def, (isHomogeneous_pderiv hQ i).eval_smul, norm_mul, norm_pow,
      mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
  · have hsum : ∑ i, ‖(a • W) i‖ ^ 2 = ‖(a : ℂ)‖ ^ 2 * ∑ i, ‖W i‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Units.smul_def, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [hsum, mul_pow]

/-- Unitary symmetry group `Sym(Q) ≤ U(n + 1)` preserving `Q` up to a unit-modulus scalar. -/
def unitaryPolySym {n : ℕ} (Q : MvPolynomial (Fin (n + 1)) ℂ) :
    Subgroup (Matrix.unitaryGroup (Fin (n + 1)) ℂ) where
  carrier := {U | ∃ c : ℂ, ‖c‖ = 1 ∧
    ∀ Z, MvPolynomial.eval (U.1 *ᵥ Z) Q = c * MvPolynomial.eval Z Q}
  one_mem' := ⟨1, norm_one, fun Z ↦ by simp⟩
  mul_mem' := by
    rintro U V ⟨cU, hcU, hU⟩ ⟨cV, hcV, hV⟩
    refine ⟨cU * cV, by rw [norm_mul, hcU, hcV, mul_one], fun Z ↦ ?_⟩
    change MvPolynomial.eval ((U.1 * V.1) *ᵥ Z) Q = (cU * cV) * MvPolynomial.eval Z Q
    rw [← Matrix.mulVec_mulVec, hU, hV, mul_assoc]
  inv_mem' := by
    rintro U ⟨c, hc, hU⟩
    have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
    refine ⟨c⁻¹, by rw [norm_inv, hc, inv_one], fun Z ↦ ?_⟩
    have h1 := hU (U⁻¹.1 *ᵥ Z)
    have hmul : U.1 *ᵥ (U⁻¹.1 *ᵥ Z) = Z := by
      rw [Matrix.mulVec_mulVec]; change (U * U⁻¹).1 *ᵥ Z = Z; simp
    rw [hmul] at h1; rw [h1, inv_mul_cancel_left₀ hc0]

private lemma hasDerivAt_eval_comp {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (u v : Fin (n + 1) → ℂ) :
    HasDerivAt (fun t : ℂ ↦ MvPolynomial.eval (u + t • v) P)
      (∑ j : Fin (n + 1), v j * MvPolynomial.eval u (MvPolynomial.pderiv j P)) 0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.pderiv_C] using hasDerivAt_const (0 : ℂ) a
  | add P₁ P₂ ih₁ ih₂ =>
    have hsum :
        (∑ j : Fin (n + 1), v j * MvPolynomial.eval u (MvPolynomial.pderiv j (P₁ + P₂))) =
          (∑ j : Fin (n + 1), v j * MvPolynomial.eval u (MvPolynomial.pderiv j P₁)) +
            (∑ j : Fin (n + 1), v j * MvPolynomial.eval u (MvPolynomial.pderiv j P₂)) := by
      simp only [map_add, mul_add, Finset.sum_add_distrib]
    rw [hsum]; simpa only [map_add] using ih₁.fun_add ih₂
  | mul_X P₁ k ih =>
    have hxk : HasDerivAt (fun t : ℂ ↦ u k + t * v k) (v k) 0 := by
      simpa using
        (hasDerivAt_const (0 : ℂ) (u k)).fun_add ((hasDerivAt_id (0 : ℂ)).mul_const (v k))
    have hprod := ih.fun_mul hxk
    simp only [zero_smul, add_zero, zero_mul] at hprod
    have hderiv :
        (∑ j, v j * MvPolynomial.eval u (MvPolynomial.pderiv j P₁)) * u k +
          MvPolynomial.eval u P₁ * v k =
        ∑ j, v j * MvPolynomial.eval u (MvPolynomial.pderiv j (P₁ * MvPolynomial.X k)) := by
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
        MvPolynomial.eval_X, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      · rw [Finset.sum_eq_single k]
        · simp [mul_comm]
        · intro j _ hjk; simp [Pi.single_eq_of_ne hjk.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
    simpa [hderiv] using hprod

private lemma sum_norm_sq_pos {n : ℕ} {Z : Fin (n + 1) → ℂ} (hZ : Z ≠ 0) :
    0 < ∑ i : Fin (n + 1), ‖Z i‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hZ; dsimp at hi
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg ‖Z j‖)
    ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

private lemma sum_norm_sq_unitary_mulVec {n : ℕ} (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (Z : Fin (n + 1) → ℂ) :
    ∑ i : Fin (n + 1), ‖(U.1 *ᵥ Z) i‖ ^ 2 = ∑ i : Fin (n + 1), ‖Z i‖ ^ 2 := by
  have hdot (v : Fin (n + 1) → ℂ) : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have h1 : star (U.1 *ᵥ Z) ⬝ᵥ (U.1 *ᵥ Z) = star Z ⬝ᵥ Z := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.2, Matrix.one_mulVec]
  rw [hdot, hdot] at h1
  exact Complex.ofReal_injective h1

/-- Inclusion `Sym(Q) ≤ Sym(‖∇Q‖ / ‖Z‖^n)`: every unitary polynomial symmetry of a homogeneous
degree-`(n + 1)` polynomial `Q` preserves `ambientGradNormSqRatio Q`. -/
theorem unitaryPolySym_le_projDiffSym_gradNormSqRatio {n : ℕ}
    {Q : MvPolynomial (Fin (n + 1)) ℂ} (hQ : Q.IsHomogeneous (n + 1))
    {U : Matrix.unitaryGroup (Fin (n + 1)) ℂ} (hU : U ∈ unitaryPolySym Q) :
    toRealDiffHom (TauCeti.unitaryBiholomorph n U) ∈
      projDiffSym n (ambientGradNormSqRatio Q) := by
  obtain ⟨c, hc, hQU⟩ := hU; rw [mem_projDiffSym_iff]; intro p
  induction p using Projectivization.ind with | h Z hZ =>
    rw [toRealDiffHom_apply, TauCeti.unitaryBiholomorph_mk,
      ambientGradNormSqRatio_mk hQ, ambientGradNormSqRatio_mk hQ, sum_norm_sq_unitary_mulVec]
    congr 1
    let gZ : Fin (n + 1) → ℂ := fun j ↦ MvPolynomial.eval Z (MvPolynomial.pderiv j Q)
    let gUZ : Fin (n + 1) → ℂ := fun j ↦ MvPolynomial.eval (U.1 *ᵥ Z) (MvPolynomial.pderiv j Q)
    have hgrad : U.1ᵀ *ᵥ gUZ = c • gZ := by
      ext i
      have hd1 := hasDerivAt_eval_comp Q (U.1 *ᵥ Z) (U.1 *ᵥ Pi.single i 1)
      have hd2 := (hasDerivAt_eval_comp Q Z (Pi.single i 1)).const_mul c
      have hfun_eq : (fun t : ℂ ↦ MvPolynomial.eval ((U.1 *ᵥ Z) + t • (U.1 *ᵥ Pi.single i 1)) Q) =
          fun t : ℂ ↦ c * MvPolynomial.eval (Z + t • Pi.single i 1) Q := by
        funext t; rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add, hQU]
      rw [hfun_eq] at hd1
      have huniq := hd1.unique hd2
      have hlhs : ∑ j : Fin (n + 1), (U.1 *ᵥ Pi.single i 1) j *
          MvPolynomial.eval (U.1 *ᵥ Z) (MvPolynomial.pderiv j Q) = (U.1ᵀ *ᵥ gUZ) i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, gUZ]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcol : ∑ k : Fin (n + 1), U.1 j k * Pi.single (M := fun _ ↦ ℂ) i 1 k = U.1 j i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki; simp [Pi.single_eq_of_ne hki]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hcol]
      have hrhs : c * ∑ j : Fin (n + 1), Pi.single (M := fun _ ↦ ℂ) i 1 j *
          MvPolynomial.eval Z (MvPolynomial.pderiv j Q) = (c • gZ) i := by
        rw [Finset.sum_eq_single i]
        · simp [gZ]
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rwa [hlhs, hrhs] at huniq
    have hUT : U.1ᵀ ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      have h1 := congrArg Matrix.transpose (Unitary.star_mul_self_of_mem U.2)
      rwa [Matrix.transpose_mul, Matrix.transpose_one] at h1
    have hnorm1 := sum_norm_sq_unitary_mulVec ⟨U.1ᵀ, hUT⟩ gUZ
    rw [hgrad] at hnorm1
    exact hnorm1.symm.trans (Finset.sum_congr rfl fun i _ ↦ by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul])

/-- If `Q` is homogeneous of degree `n + 1` with real coefficients, then complex conjugation
`conjProjectiveDiffeomorph n` preserves `ambientGradNormSqRatio Q`. -/
theorem conjProjectiveDiffeomorph_mem_projDiffSym_gradNormSqRatio {n : ℕ}
    {Q : MvPolynomial (Fin (n + 1)) ℂ} (hQ : Q.IsHomogeneous (n + 1))
    (hreal : ∀ m : Fin (n + 1) →₀ ℕ, (Q.coeff m).im = 0) :
    conjProjectiveDiffeomorph n ∈ projDiffSym n (ambientGradNormSqRatio Q) := by
  rw [mem_projDiffSym_iff]; intro p
  induction p using Projectivization.ind with | h Z hZ =>
    rw [conjProjectiveDiffeomorph_mk, ambientGradNormSqRatio_mk hQ, ambientGradNormSqRatio_mk hQ]
    simp only [Pi.star_apply, norm_star]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hstar : MvPolynomial.eval (star Z) (MvPolynomial.pderiv i Q) =
        star (MvPolynomial.eval Z (MvPolynomial.pderiv i Q)) := by
      conv_lhs => rw [(MvPolynomial.pderiv i Q).as_sum]
      conv_rhs => rw [(MvPolynomial.pderiv i Q).as_sum]
      rw [RCLike.star_def, map_sum (MvPolynomial.eval (star Z)), map_sum (MvPolynomial.eval Z),
        map_sum (starRingEnd ℂ)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, map_mul]
      congr 1
      · rw [MvPolynomial.coeff_pderiv, map_mul (starRingEnd ℂ), map_add (starRingEnd ℂ),
          map_natCast (starRingEnd ℂ), map_one (starRingEnd ℂ)]
        congr 1; exact Complex.ext (by simp) (by simp [hreal (m + Finsupp.single i 1)])
      · unfold Finsupp.prod
        rw [map_prod (starRingEnd ℂ)]
        exact Finset.prod_congr rfl fun j _ ↦ by simp
    rw [hstar, norm_star]

/-- **Extrinsic Symmetries Conjecture**: there exists a smooth ambient extension `φP : ℙⁿ → ℝ`
of `φ : CY → ℝ` whose diffeomorphism symmetry group in `Diff(ℙⁿ)` equals `Sym(‖∇Q‖ / ‖Z‖^n)`. -/
def ExtrinsicSymmetriesConjecture {n : ℕ} (Q : MvPolynomial (Fin (n + 1)) ℂ)
    (φ : TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ Q) → ℝ) : Prop :=
  ∃ φP : C^∞⟮𝓘(ℝ, Fin n → ℂ), ℙ ℂ (Fin (n + 1) → ℂ); 𝓘(ℝ, ℝ), ℝ⟯,
    (∀ p : TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ Q), φP p.1 = φ p) ∧
      projDiffSym n φP = projDiffSym n (ambientGradNormSqRatio Q)

/-- Definitional unfolding of `ExtrinsicSymmetriesConjecture`. -/
theorem ExtrinsicSymmetriesConjecture_def {n : ℕ} (Q : MvPolynomial (Fin (n + 1)) ℂ)
    (φ : TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ Q) → ℝ) :
    ExtrinsicSymmetriesConjecture Q φ ↔
      ∃ φP : C^∞⟮𝓘(ℝ, Fin n → ℂ), ℙ ℂ (Fin (n + 1) → ℂ); 𝓘(ℝ, ℝ), ℝ⟯,
        (∀ p : TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ Q), φP p.1 = φ p) ∧
          projDiffSym n φP = projDiffSym n (ambientGradNormSqRatio Q) :=
  Iff.rfl

private def fermatRoot (m₁ m₂ : ℕ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else Complex.exp (((m₁ : ℂ) / (m₂ : ℂ)) * Complex.log z)

private lemma fermatRoot_pow {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (z : ℂ) :
    (fermatRoot m₁ m₂ z) ^ m₂ = z ^ m₁ := by
  dsimp only [fermatRoot]; split_ifs with hz
  · rw [hz, zero_pow (by omega), zero_pow (by omega)]
  · rw [← Complex.exp_nat_mul]
    have hm₂0 : ((m₂ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : ((m₂ : ℕ) : ℂ) * (((m₁ : ℂ) / (m₂ : ℂ)) * Complex.log z) =
        ((m₁ : ℕ) : ℂ) * Complex.log z := by field_simp [hm₂0]
    rw [hmul, Complex.exp_nat_mul, Complex.exp_log hz]

/-- Power-scaled coordinate embedding `ℂ^{n₁+1} → ℂ^{n₂+1}` for `n₁ ≤ n₂`, prepending `n₂ - n₁`
zeros and raising each coordinate to `(n₁ + 1) / (n₂ + 1)`. -/
def fermatPowerEmbedVec {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (Z : Fin (n₁ + 1) → ℂ) : Fin (n₂ + 1) → ℂ :=
  fun j ↦ if h : n₂ - n₁ ≤ j.val then
    fermatRoot (n₁ + 1) (n₂ + 1) (Z ⟨j.val - (n₂ - n₁), by have := j.isLt; omega⟩)
  else 0

private lemma fermatPowerEmbedVec_ne_zero {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) {Z : Fin (n₁ + 1) → ℂ}
    (hZ : Z ≠ 0) : fermatPowerEmbedVec hn Z ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hZ; dsimp at hi
  have hi_lt : i.val < n₁ + 1 := i.isLt
  intro h0
  have hj := congrFun h0 ⟨(n₂ - n₁) + i.val, by omega⟩
  have hge : n₂ - n₁ ≤ (n₂ - n₁) + i.val := Nat.le_add_right _ _
  dsimp only [fermatPowerEmbedVec] at hj
  rw [dite_eq_left hge] at hj
  have hidx : (⟨(n₂ - n₁) + i.val - (n₂ - n₁), by omega⟩ : Fin (n₁ + 1)) = i :=
    Fin.ext (Nat.add_sub_cancel_left _ _)
  rw [hidx] at hj; dsimp only [fermatRoot] at hj
  rw [ite_eq_right hi] at hj
  exact Complex.exp_ne_zero _ hj

private lemma sum_fermatPowerEmbedVec_pow {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (Z : Fin (n₁ + 1) → ℂ) :
    ∑ j : Fin (n₂ + 1), (fermatPowerEmbedVec hn Z j) ^ (n₂ + 1) =
      ∑ i : Fin (n₁ + 1), Z i ^ (n₁ + 1) := by
  let emb : Fin (n₁ + 1) ↪ Fin (n₂ + 1) :=
    ⟨fun i ↦ ⟨(n₂ - n₁) + i.val, by have := i.isLt; omega⟩,
      fun {a b} h ↦ by injection h with h'; exact Fin.ext (by omega)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)), Finset.sum_map]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_lt : i.val < n₁ + 1 := i.isLt
    have hge : n₂ - n₁ ≤ (n₂ - n₁) + i.val := Nat.le_add_right _ _
    have hemb : (emb i).val = (n₂ - n₁) + i.val := rfl
    dsimp only [fermatPowerEmbedVec]
    rw [dite_eq_left (by omega : n₂ - n₁ ≤ (emb i).val)]
    have hidx : (⟨(emb i).val - (n₂ - n₁), by have := (emb i).isLt; omega⟩ : Fin (n₁ + 1)) = i :=
      Fin.ext (by dsimp only; rw [hemb, Nat.add_sub_cancel_left])
    rw [hidx]; exact fermatRoot_pow (by omega) (by omega) (Z i)
  · intro j _ hj; simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists] at hj
    have hj_lt : j.val < n₂ + 1 := j.isLt
    have hlt : ¬ n₂ - n₁ ≤ j.val := by
      intro hge
      refine hj ⟨j.val - (n₂ - n₁), by omega⟩ ?_
      ext; change (n₂ - n₁) + (j.val - (n₂ - n₁)) = j.val; omega
    dsimp only [fermatPowerEmbedVec]
    rw [dite_eq_right hlt, zero_pow (Nat.succ_ne_zero n₂)]

/-- Cross-dimensional power embedding of `fermatHypersurface n₁` into `fermatHypersurface n₂`
for `n₁ ≤ n₂`. -/
theorem fermat_power_embedding {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (p : fermatHypersurface n₁) :
    ∃ (Z : Fin (n₁ + 1) → ℂ) (hZ : Z ≠ 0) (W : Fin (n₂ + 1) → ℂ) (hW : W ≠ 0),
      Projectivization.mk ℂ Z hZ = p.1 ∧
      Projectivization.mk ℂ W hW ∈ fermatHypersurface n₂ ∧
      (∀ j : Fin (n₂ + 1), j.val < n₂ - n₁ → W j = 0) ∧
      (∀ i : Fin (n₁ + 1), W ⟨(n₂ - n₁) + i.val, by have := i.isLt; omega⟩ ^ (n₂ + 1) =
        Z i ^ (n₁ + 1)) := by
  rcases p with ⟨p₀, hp₀⟩
  induction p₀ using Projectivization.ind with | h Z hZ =>
    refine ⟨Z, hZ, fermatPowerEmbedVec hn Z, fermatPowerEmbedVec_ne_zero hn hZ, rfl, ?_, ?_, ?_⟩
    · rw [mem_fermatHypersurface_mk_iff] at hp₀ ⊢; rwa [sum_fermatPowerEmbedVec_pow hn]
    · intro j hj; dsimp only [fermatPowerEmbedVec]
      rw [dite_eq_right (Nat.not_le_of_gt hj)]
    · intro i
      have hi_lt : i.val < n₁ + 1 := i.isLt
      have hge : n₂ - n₁ ≤ (n₂ - n₁) + i.val := Nat.le_add_right _ _
      dsimp only [fermatPowerEmbedVec]; rw [dite_eq_left hge]
      have hidx : (⟨(n₂ - n₁) + i.val - (n₂ - n₁), by omega⟩ : Fin (n₁ + 1)) = i :=
        Fin.ext (Nat.add_sub_cancel_left _ _)
      rw [hidx]; exact fermatRoot_pow (by omega) (by omega) (Z i)

/-- Step power embedding `fermatHypersurface n → fermatHypersurface (n + 1)` (`W₀ = 0`). -/
def fermatStepEmbed (n : ℕ) (p : fermatHypersurface n) : fermatHypersurface (n + 1) :=
  ⟨Projectivization.mk ℂ (fermatPowerEmbedVec (Nat.le_succ n) p.1.rep)
      (fermatPowerEmbedVec_ne_zero (Nat.le_succ n) p.1.rep_ne_zero),
    by
      rw [mem_fermatHypersurface_mk_iff, sum_fermatPowerEmbedVec_pow (Nat.le_succ n),
        ← mem_fermatHypersurface_mk_iff _ p.1.rep_ne_zero, Projectivization.mk_rep]
      exact p.2⟩

/-- Counterexample refuting the unshifted cross-dimensional exponent `a / b` for `a = 1`,
`b = 2`: `Z = ![1, -1, 0]` lies on the Fermat torus `fermatHypersurface 2`
(`1³ + (-1)³ + 0³ = 0`), yet for any branch choice `W` satisfying `W k ^ 2 = Z k ^ 1` for
`k < 3` and `W 3 = 0`, we have `∑ j, W j ^ 4 = 2 ≠ 0`, so `[W] ∉ fermatHypersurface 3`. -/
theorem not_fermat_power_embedding_paper_exponent :
    let Z : Fin 3 → ℂ := ![1, -1, 0]
    have hZ : Z ≠ 0 := by intro h; have h0 := congrFun h 0; simp [Z] at h0
    Projectivization.mk ℂ Z hZ ∈ fermatHypersurface 2 ∧
      ∀ (W : Fin 4 → ℂ) (hW : W ≠ 0),
        W 0 ^ 2 = Z 0 ^ 1 → W 1 ^ 2 = Z 1 ^ 1 → W 2 ^ 2 = Z 2 ^ 1 → W 3 = 0 →
        Projectivization.mk ℂ W hW ∉ fermatHypersurface 3 := by
  intro Z hZ
  refine ⟨?_, fun W hW hw0 hw1 hw2 hw3 hmem ↦ ?_⟩
  · rw [mem_fermatHypersurface_mk_iff, Fin.sum_univ_three]
    norm_num [Z]
  · rw [mem_fermatHypersurface_mk_iff, Fin.sum_univ_four] at hmem
    have hp0 : W 0 ^ 4 = 1 := by
      rw [show W 0 ^ 4 = (W 0 ^ 2) ^ 2 by ring, hw0]; norm_num [Z]
    have hp1 : W 1 ^ 4 = 1 := by
      rw [show W 1 ^ 4 = (W 1 ^ 2) ^ 2 by ring, hw1]; norm_num [Z]
    have hp2 : W 2 ^ 4 = 0 := by
      rw [show W 2 ^ 4 = (W 2 ^ 2) ^ 2 by ring, hw2]; norm_num [Z]
    have hp3 : W 3 ^ 4 = 0 := by rw [hw3]; norm_num
    rw [hp0, hp1, hp2, hp3] at hmem
    norm_num at hmem

/-- Invariance of power sums under prepending a zero coordinate: `s_k(0, Z) = s_k(Z)` for
`1 ≤ k`. -/
theorem projPowerSum_cons_zero {n k : ℕ} (hk : 1 ≤ k) (Z : Fin (n + 1) → ℂ) (hZ : Z ≠ 0) :
    projPowerSum (n + 1) k (Projectivization.mk ℂ (Fin.cons 0 Z)
      (fun h ↦ hZ (by ext i; simpa using congrFun h i.succ))) =
      projPowerSum n k (Projectivization.mk ℂ Z hZ) := by
  rw [projPowerSum_mk, projPowerSum_mk]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, norm_zero, zero_pow (by omega : 2 * k ≠ 0),
    zero_add, Fin.cons_succ, zero_pow (by omega : 2 ≠ 0)]

/-- **Self-Similarity Conjecture**: for all `2 ≤ n`, the restriction of `φ (n + 1)` along the
step embedding `fermatStepEmbed n` factors through a continuous function `f : ℝ → ℝ` applied to
`φ n`. -/
def SelfSimilarityConjecture (φ : (n : ℕ) → fermatHypersurface n → ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ f : ℝ → ℝ, Continuous f ∧
    ∀ p : fermatHypersurface n, φ (n + 1) (fermatStepEmbed n p) = f (φ n p)

/-- **Global Extrema Conjecture**: `φ : fermatHypersurface n → ℝ` attains its global maximum at
every pseudo-origin and its global minimum along the equimodular locus; more generally, when
normalized coordinate moduli are fixed on a nonempty subset `S`, the minimum is attained when
the remaining coordinates have equal modulus and the maximum when all but one of the free
coordinates vanish. -/
def GlobalExtremaConjecture {n : ℕ} (φ : fermatHypersurface n → ℝ) : Prop :=
  (∀ p : fermatHypersurface n, IsPseudoOrigin p.1 → ∀ q : fermatHypersurface n, φ q ≤ φ p) ∧
  (∀ p : fermatHypersurface n, IsEquimodular p.1 → ∀ q : fermatHypersurface n, φ p ≤ φ q) ∧
  (∀ (S : Finset (Fin (n + 1))), S.Nonempty →
    ∀ p : fermatHypersurface n,
      ((∀ i ∉ S, ∀ j ∉ S,
          (projSpectralMatrix n p.1 i i).re = (projSpectralMatrix n p.1 j j).re) →
        ∀ q : fermatHypersurface n,
          (∀ i ∈ S, (projSpectralMatrix n q.1 i i).re = (projSpectralMatrix n p.1 i i).re) →
          φ p ≤ φ q) ∧
      ((∃ j ∉ S, ∀ i ∉ S, i ≠ j → (projSpectralMatrix n p.1 i i).re = 0) →
        ∀ q : fermatHypersurface n,
          (∀ i ∈ S, (projSpectralMatrix n q.1 i i).re = (projSpectralMatrix n p.1 i i).re) →
          φ q ≤ φ p))

/-- **Derivative Bounds Conjecture**: inverse-square bounds on the first- and second-order
Wirtinger derivatives of an ambient potential `φP : ℙⁿ → ℝ` along `fermatHypersurface n`, with
`∂ᵢ φ / Z̄ᵢ` and off-diagonal `∂ᵢ ∂̄ⱼ φ / (Z̄ᵢ Zⱼ)` real-valued. -/
def DerivativeBoundsConjecture {n : ℕ} (φP : ℙ ℂ (Fin (n + 1) → ℂ) → ℝ) : Prop :=
  let liftF : (Fin (n + 1) → ℂ) → ℂ :=
    fun Z ↦ if hZ : Z ≠ 0 then (φP (Projectivization.mk ℂ Z hZ) : ℂ) else 0
  ∃ a b c : ℝ, 0 < a ∧ a < b ∧ 0 < c ∧
    ∀ Z : Fin (n + 1) → ℂ, Z ≠ 0 → ∑ k : Fin (n + 1), Z k ^ (n + 1) = 0 →
      (∀ i : Fin (n + 1), Z i ≠ 0 →
        (TauCeti.wirtDel liftF Z i / star (Z i)).im = 0 ∧
        -(c / ‖Z i‖ ^ 2) < (TauCeti.wirtDel liftF Z i / star (Z i)).re ∧
        (TauCeti.wirtDel liftF Z i / star (Z i)).re < c / ‖Z i‖ ^ 2 ∧
        -(a / ‖Z i‖ ^ 2) <
          (TauCeti.wirtDel (fun W ↦ TauCeti.wirtDelBar liftF W i) Z i).re ∧
        (TauCeti.wirtDel (fun W ↦ TauCeti.wirtDelBar liftF W i) Z i).re < b / ‖Z i‖ ^ 2) ∧
      (∀ i j : Fin (n + 1), i ≠ j → Z i ≠ 0 → Z j ≠ 0 →
        (TauCeti.wirtDel (fun W ↦ TauCeti.wirtDelBar liftF W j) Z i /
          (star (Z i) * Z j)).im = 0 ∧
        -(b / (‖Z i‖ ^ 2 * ‖Z j‖ ^ 2)) <
          (TauCeti.wirtDel (fun W ↦ TauCeti.wirtDelBar liftF W j) Z i /
            (star (Z i) * Z j)).re ∧
        (TauCeti.wirtDel (fun W ↦ TauCeti.wirtDelBar liftF W j) Z i /
            (star (Z i) * Z j)).re <
          a / (‖Z i‖ ^ 2 * ‖Z j‖ ^ 2))

/-- **Proportional Metric Locus Conjecture**: for `2 ≤ d`, `g_fl` is a conformal scalar multiple
of `g_FS_pull` at a point `p : fermatHypersurface (d + 1)` if and only if `p` is a
pseudo-origin or lies on the equimodular locus. -/
def ProportionalMetricLocusConjecture (d : ℕ)
    (g_fl g_FS_pull : fermatHypersurface (d + 1) → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  2 ≤ d →
    ∀ p : fermatHypersurface (d + 1),
      (g_fl p =
        ((Real.rpow ((g_fl p).det.re / (g_FS_pull p).det.re) (1 / (d : ℝ)) : ℝ) : ℂ) •
          g_FS_pull p) ↔
        (IsPseudoOrigin p.1 ∨ IsEquimodular p.1)

/-- Unconditional ambient gradient symmetry: if variable `i` appears in `Q` only in monomials
proportional to `X_i^{n+1}`, then `ambientGradNormSqRatio Q` is invariant under
`diagSingleUnitary i θ`. -/
theorem diagSingleUnitary_mem_projDiffSym_gradNormSqRatio {n : ℕ}
    {Q : MvPolynomial (Fin (n + 1)) ℂ} (hQ : Q.IsHomogeneous (n + 1))
    (i : Fin (n + 1)) (hi : ∀ m ∈ Q.support, m i ≠ 0 → m = Finsupp.single i (n + 1))
    (θ : ℝ) :
    toRealDiffHom (TauCeti.unitaryBiholomorph n (diagSingleUnitary i θ)) ∈
      projDiffSym n (ambientGradNormSqRatio Q) := by
  classical
  rw [mem_projDiffSym_iff]; intro p
  induction p using Projectivization.ind with | h Z hZ =>
    rw [toRealDiffHom_apply, TauCeti.unitaryBiholomorph_mk,
      ambientGradNormSqRatio_mk hQ, ambientGradNormSqRatio_mk hQ, sum_norm_sq_unitary_mulVec]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    let c₀ : ℂ := Q.coeff (Finsupp.single i (n + 1))
    let Q₀ : MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.monomial (Finsupp.single i (n + 1)) c₀
    let Q₁ : MvPolynomial (Fin (n + 1)) ℂ := Q - Q₀
    have hQ_eq : Q = Q₀ + Q₁ := (add_sub_cancel Q₀ Q).symm
    have hQ₁_supp : ∀ m ∈ Q₁.support, m i = 0 := by
      intro m hm; by_contra hmi
      have hmQ : m ∈ Q.support := by
        rw [MvPolynomial.mem_support_iff] at hm ⊢
        intro h0; apply hm
        simp only [Q₁, Q₀, MvPolynomial.coeff_sub, h0, zero_sub, neg_eq_zero,
          MvPolynomial.coeff_monomial]
        split_ifs with heq
        · subst heq; exact h0
        · rfl
      have hsingle := hi m hmQ hmi
      rw [hsingle, MvPolynomial.mem_support_iff] at hm; simp [Q₁, Q₀, c₀] at hm
    have hQ₀_eq : Q₀ = MvPolynomial.C c₀ * (MvPolynomial.X i) ^ (n + 1) := by
      simp [Q₀, MvPolynomial.C_mul_X_pow_eq_monomial]
    by_cases hki : k = i
    · subst k
      have hp1 : MvPolynomial.pderiv i Q₁ = 0 := by
        rw [Q₁.as_sum, map_sum]; refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [MvPolynomial.pderiv_monomial, hQ₁_supp m hm, Nat.cast_zero, mul_zero,
          MvPolynomial.monomial_zero]
      have hpQ : MvPolynomial.pderiv i Q =
          MvPolynomial.C (c₀ * (n + 1 : ℂ)) * (MvPolynomial.X i) ^ n := by
        rw [hQ_eq, map_add, hp1, add_zero, hQ₀_eq, MvPolynomial.pderiv_C_mul,
          MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]
        simp [map_mul, map_add, map_natCast, map_one]; ring
      have hexp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]
      simp only [hpQ, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
        diagSingleUnitary_mulVec, Function.update_self, mul_pow, norm_mul, norm_pow,
        hexp, one_pow, one_mul]
    · have hp0 : MvPolynomial.pderiv k Q₀ = 0 := by
        rw [hQ₀_eq, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow,
          MvPolynomial.pderiv_X_of_ne (Ne.symm hki)]; simp
      have hpQ : MvPolynomial.pderiv k Q = MvPolynomial.pderiv k Q₁ := by
        rw [hQ_eq, map_add, hp0, zero_add]
      refine congrArg (fun x : ℝ ↦ x ^ 2) (congrArg norm ?_)
      rw [hpQ]; conv_lhs => rw [Q₁.as_sum]
      conv_rhs => rw [Q₁.as_sum]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · subst j; simp [hQ₁_supp m hm]
      · dsimp only; rw [diagSingleUnitary_mulVec, Function.update_of_ne hji]

/-- Individual `U(1)` symmetry principle: assuming `ExtrinsicSymmetriesConjecture Q φ`, if
variable `i` appears in `Q` only in monomials proportional to `X_i^{n+1}`, then `φP` is
`diagSingleUnitary i θ`-invariant. -/
theorem sledgehammer_u1_symmetry {n : ℕ} {Q : MvPolynomial (Fin (n + 1)) ℂ}
    (hQ : Q.IsHomogeneous (n + 1))
    {φ : TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ Q) → ℝ}
    (hconj : ExtrinsicSymmetriesConjecture Q φ)
    (i : Fin (n + 1)) (hi : ∀ m ∈ Q.support, m i ≠ 0 → m = Finsupp.single i (n + 1)) :
    ∃ φP : C^∞⟮𝓘(ℝ, Fin n → ℂ), ℙ ℂ (Fin (n + 1) → ℂ); 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ p : TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ Q), φP p.1 = φ p) ∧
        (∀ (θ : ℝ) (p : ℙ ℂ (Fin (n + 1) → ℂ)),
          φP (TauCeti.unitaryBiholomorph n (diagSingleUnitary i θ) p) = φP p) := by
  obtain ⟨φP, hφ_ext, hsym⟩ := hconj
  refine ⟨φP, hφ_ext, fun θ p ↦ ?_⟩
  have hmem := diagSingleUnitary_mem_projDiffSym_gradNormSqRatio hQ i hi θ
  rw [← hsym, mem_projDiffSym_iff] at hmem
  simpa [toRealDiffHom_apply] using hmem p

private lemma exists_phase_mul_eq_of_norm_eq {z w : ℂ} (h : ‖z‖ = ‖w‖) :
    ∃ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) * z = w := by
  by_cases hz : z = 0
  · subst hz; exact ⟨0, by simp [norm_eq_zero.mp (by simpa using h.symm)]⟩
  · have hnorm_div : ‖w / z‖ = 1 := by
      rw [norm_div, ← h, div_self (norm_ne_zero_iff.mpr hz)]
    have hdiv_ne : w / z ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm_div]; exact one_ne_zero)
    refine ⟨Complex.arg (w / z), ?_⟩
    have hlog : Complex.log (w / z) = Complex.I * (Complex.arg (w / z) : ℂ) := by
      rw [Complex.log, hnorm_div, Real.log_one, Complex.ofReal_zero, zero_add, mul_comm]
    rw [← hlog, Complex.exp_log hdiv_ne, div_mul_cancel₀ _ hz]

private lemma unitary_mulVec_ne_zero {n : ℕ} (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    {Z : Fin (n + 1) → ℂ} (hZ : Z ≠ 0) : U.1 *ᵥ Z ≠ 0 := by
  have hinj := (Matrix.UnitaryGroup.toLinearEquiv U).injective
  intro h0; exact hZ (hinj (by simpa [Matrix.UnitaryGroup.toLinearEquiv_apply] using h0))

private lemma phiP_toricUnitary_of_single_inv {n : ℕ}
    (φP : ℙ ℂ (Fin (n + 1) → ℂ) → ℝ) (s : Finset (Fin (n + 1)))
    (hsingle : ∀ i ∈ s, ∀ (θ : ℝ) (p : ℙ ℂ (Fin (n + 1) → ℂ)),
      φP (TauCeti.unitaryBiholomorph n (diagSingleUnitary i θ) p) = φP p)
    (θ : Fin (n + 1) → ℝ) (hθ : ∀ i, i ∉ s → θ i = 0) (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    φP (TauCeti.unitaryBiholomorph n (toricUnitary θ) p) = φP p := by
  induction p using Projectivization.ind with | h Z hZ =>
  rw [TauCeti.unitaryBiholomorph_mk]
  suffices h : ∀ (t : Finset (Fin (n + 1))) (ht : t ⊆ s) (V : Fin (n + 1) → ℂ) (hV : V ≠ 0),
      φP (Projectivization.mk ℂ ((toricUnitary (fun j ↦ if j ∈ t then θ j else 0)).1 *ᵥ V)
        (unitary_mulVec_ne_zero _ hV)) = φP (Projectivization.mk ℂ V hV) by
    have hteq : (fun j ↦ if j ∈ s then θ j else 0) = θ := by
      ext j; by_cases hj : j ∈ s
      · simp [hj]
      · simp [hj, hθ j hj]
    have h1 := h s (Finset.Subset.refl s) Z hZ
    have hmk : Projectivization.mk ℂ ((toricUnitary (fun j ↦ if j ∈ s then θ j else 0)).1 *ᵥ Z)
        (unitary_mulVec_ne_zero _ hZ) =
        Projectivization.mk ℂ ((toricUnitary θ).1 *ᵥ Z) (unitary_mulVec_ne_zero _ hZ) := by
      congr 1; rw [hteq]
    rwa [← hmk]
  intro t ht V hV
  induction t using Finset.induction_on with
  | empty =>
    have h1 : (toricUnitary (fun _ : Fin (n + 1) ↦ (0 : ℝ))).1 *ᵥ V = V := by
      ext j; simp [toricUnitary_mulVec]
    simp [h1]
  | @insert a t ha ih =>
    have has : a ∈ s := ht (Finset.mem_insert_self a t)
    have hts : t ⊆ s := Finset.Subset.trans (Finset.subset_insert a t) ht
    have hdecomp : (toricUnitary (fun j ↦ if j ∈ insert a t then θ j else 0)).1 *ᵥ V =
        (diagSingleUnitary a (θ a)).1 *ᵥ
          ((toricUnitary (fun j ↦ if j ∈ t then θ j else 0)).1 *ᵥ V) := by
      ext j
      rw [toricUnitary_mulVec, diagSingleUnitary_def, toricUnitary_mulVec, toricUnitary_mulVec,
        ← mul_assoc, ← Complex.exp_add]
      by_cases hja : j = a
      · subst j; simp [ha]
      · simp [hja]
    have hstep :
        Projectivization.mk ℂ ((toricUnitary (fun j ↦ if j ∈ insert a t then θ j else 0)).1 *ᵥ V)
          (unitary_mulVec_ne_zero _ hV) =
        TauCeti.unitaryBiholomorph n (diagSingleUnitary a (θ a))
          (Projectivization.mk ℂ ((toricUnitary (fun j ↦ if j ∈ t then θ j else 0)).1 *ᵥ V)
            (unitary_mulVec_ne_zero _ hV)) := by
      rw [TauCeti.unitaryBiholomorph_mk]; congr 1
    rw [hstep, hsingle a has (θ a), ih hts]

/-- Norm dependence under extrinsic symmetries: assuming
`ExtrinsicSymmetriesConjecture (fermatPoly n) φ`, `φ` depends only on the coordinate norms
(both in the standard affine chart `Z₀ = 1` and globally on `fermatHypersurface n`). -/
theorem phi_by_norms_of_extrinsic_sym {n : ℕ} {φ : fermatHypersurface n → ℝ}
    (hconj : ExtrinsicSymmetriesConjecture (fermatPoly n) φ) :
    (∃ f : (Fin n → ℝ) → ℝ,
      ∀ (p : fermatHypersurface n), p.1 ∈ Projectivization.affineOpen (0 : Fin (n + 1)) →
        φ p = f (fun j ↦ ‖Projectivization.affineChart (0 : Fin (n + 1)) p.1 j‖)) ∧
    (∃ F : (Fin (n + 1) → ℝ) → ℝ,
      ∀ (Z : Fin (n + 1) → ℂ) (hZ : Z ≠ 0) (hm : Projectivization.mk ℂ Z hZ ∈ fermatHypersurface n),
        φ ⟨Projectivization.mk ℂ Z hZ, hm⟩ = F (fun i ↦ ‖Z i‖)) := by
  classical
  obtain ⟨φP, hφ_ext, hsym⟩ := hconj
  have hsingle (i : Fin (n + 1)) (θ : ℝ) (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
      φP (TauCeti.unitaryBiholomorph n (diagSingleUnitary i θ) p) = φP p := by
    have hi : ∀ m ∈ (fermatPoly n).support, m i ≠ 0 → m = Finsupp.single i (n + 1) := by
      intro m hm hmi; by_contra hne
      rw [MvPolynomial.mem_support_iff, fermatPoly_def, MvPolynomial.coeff_sum] at hm
      apply hm; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · subst heq; by_cases hji : j = i
        · subst j; exact absurd rfl hne
        · simp [Finsupp.single_eq_of_ne (Ne.symm hji)] at hmi
      · rfl
    have hmem :=
      diagSingleUnitary_mem_projDiffSym_gradNormSqRatio (fermatPoly_isHomogeneous n) i hi θ
    rw [← hsym, mem_projDiffSym_iff] at hmem; exact hmem p
  have hnorm_eq {Z W : Fin (n + 1) → ℂ} (hZ : Z ≠ 0) (hW : W ≠ 0)
      (h : ∀ i : Fin (n + 1), ‖Z i‖ = ‖W i‖) :
      φP (Projectivization.mk ℂ Z hZ) = φP (Projectivization.mk ℂ W hW) := by
    choose θ hθ using fun i ↦ exists_phase_mul_eq_of_norm_eq (h i)
    have hvec : (toricUnitary θ).1 *ᵥ Z = W :=
      funext fun i ↦ by rw [toricUnitary_mulVec]; exact hθ i
    have h1 := phiP_toricUnitary_of_single_inv φP Finset.univ (fun i _ ↦ hsingle i)
      θ (fun _ hi ↦ absurd (Finset.mem_univ _) hi) (Projectivization.mk ℂ Z hZ)
    rw [TauCeti.unitaryBiholomorph_mk] at h1
    simpa [hvec] using h1.symm
  refine ⟨⟨fun r ↦ φP (Projectivization.mk ℂ
      (Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (fun j ↦ (r j : ℂ)))
      (Fin.insertNth_one_ne_zero 0 _)), ?_⟩,
    ⟨fun r ↦ if hr : (fun i ↦ (r i : ℂ)) ≠ 0 then
      φP (Projectivization.mk ℂ (fun i ↦ (r i : ℂ)) hr) else 0, ?_⟩⟩
  · intro p hp; rw [← hφ_ext p]
    let z := Projectivization.affineChart (0 : Fin (n + 1)) p.1
    have hp_eq : p.1 = Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) 0 1 z)
        (Fin.insertNth_one_ne_zero 0 z) := by
      rw [← Projectivization.affineChart_symm_apply,
        (Projectivization.affineChart (0 : Fin (n + 1))).left_inv (by simpa using hp)]
    conv_lhs => rw [hp_eq]
    exact hnorm_eq _ _ fun i ↦
      Fin.succAboveCases (0 : Fin (n + 1)) (by simp) (fun j ↦ by simp [z]) i
  · intro Z hZ hm
    have hr : (fun i ↦ (‖Z i‖ : ℂ)) ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hZ; dsimp at hi
      exact Function.ne_iff.mpr ⟨i, by simp [hi]⟩
    dsimp only; rw [dite_eq_left hr]
    exact (hφ_ext ⟨Projectivization.mk ℂ Z hZ, hm⟩).symm.trans (hnorm_eq _ _ fun i ↦ by simp)

/-- Given `ExtrinsicSymmetriesConjecture (fermatPoly n) φ`, the smooth ambient extension `φP`
is invariant under both the continuous torus `U(1)^{n + 1}` (`toricUnitary θ`) and coordinate
permutations `S_{n + 1}` (`permUnitary σ`) on `ℙⁿ`. -/
theorem fermat_extrinsic_sym_invariance {n : ℕ} {φ : fermatHypersurface n → ℝ}
    (hconj : ExtrinsicSymmetriesConjecture (fermatPoly n) φ) :
    ∃ φP : C^∞⟮𝓘(ℝ, Fin n → ℂ), ℙ ℂ (Fin (n + 1) → ℂ); 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ p : fermatHypersurface n, φP p.1 = φ p) ∧
      (∀ (θ : Fin (n + 1) → ℝ) (p : ℙ ℂ (Fin (n + 1) → ℂ)),
        φP (TauCeti.unitaryBiholomorph n (toricUnitary θ) p) = φP p) ∧
      (∀ (σ : Equiv.Perm (Fin (n + 1))) (p : ℙ ℂ (Fin (n + 1) → ℂ)),
        φP (TauCeti.unitaryBiholomorph n (permUnitary σ) p) = φP p) := by
  classical
  obtain ⟨φP, hφ_ext, hsym⟩ := hconj
  refine ⟨φP, hφ_ext, fun θ p ↦ ?_, fun σ p ↦ ?_⟩
  · have hsingle (i : Fin (n + 1)) (θ₀ : ℝ) (q : ℙ ℂ (Fin (n + 1) → ℂ)) :
        φP (TauCeti.unitaryBiholomorph n (diagSingleUnitary i θ₀) q) = φP q := by
      have hi : ∀ m ∈ (fermatPoly n).support, m i ≠ 0 → m = Finsupp.single i (n + 1) := by
        intro m hm hmi; by_contra hne
        rw [MvPolynomial.mem_support_iff, fermatPoly_def, MvPolynomial.coeff_sum] at hm
        apply hm; refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        split_ifs with heq
        · subst heq; by_cases hji : j = i
          · subst j; exact absurd rfl hne
          · simp [Finsupp.single_eq_of_ne (Ne.symm hji)] at hmi
        · rfl
      have hmem :=
        diagSingleUnitary_mem_projDiffSym_gradNormSqRatio (fermatPoly_isHomogeneous n) i hi θ₀
      have hmem' :
          toRealDiffHom (TauCeti.unitaryBiholomorph n (diagSingleUnitary i θ₀)) ∈
            projDiffSym n φP := by
        rw [hsym]; exact hmem
      rw [mem_projDiffSym_iff] at hmem'
      simpa [toRealDiffHom_apply] using hmem' q
    exact phiP_toricUnitary_of_single_inv φP Finset.univ (fun i _ ↦ hsingle i)
      θ (fun _ hi ↦ absurd (Finset.mem_univ _) hi) p
  · have hperm_sym : permUnitary σ ∈ unitaryPolySym (fermatPoly n) :=
      ⟨1, norm_one, fun Z ↦ by rw [one_mul]; exact permUnitary_eval_fermatPoly σ Z⟩
    have hmem :=
      unitaryPolySym_le_projDiffSym_gradNormSqRatio (fermatPoly_isHomogeneous n) hperm_sym
    have hmem' :
        toRealDiffHom (TauCeti.unitaryBiholomorph n (permUnitary σ)) ∈
          projDiffSym n φP := by
      rw [hsym]; exact hmem
    rw [mem_projDiffSym_iff] at hmem'
    simpa [toRealDiffHom_apply] using hmem' p

/-- Normalized homogeneous coordinate norms `p ↦ (|Z₀| / ‖Z‖, ..., |Zₙ| / ‖Z‖)` on `ℙⁿ`. -/
def projNorms (n : ℕ) (p : ℙ ℂ (Fin (n + 1) → ℂ)) : Fin (n + 1) → ℝ :=
  fun i ↦ Real.sqrt ((projSpectralMatrix n p i i).re)

theorem projNorms_mk {n : ℕ} (Z : Fin (n + 1) → ℂ) (hZ : Z ≠ 0) (i : Fin (n + 1)) :
    projNorms n (Projectivization.mk ℂ Z hZ) i =
      ‖Z i‖ / Real.sqrt (∑ j : Fin (n + 1), ‖Z j‖ ^ 2) := by
  rw [projNorms, projSpectralMatrix_mk, spectralMatrix_apply, RCLike.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_div, Complex.ofReal_re,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private lemma exists_unit_rep {n : ℕ} (Z : Fin (n + 1) → ℂ) (hZ : Z ≠ 0) :
    ∃ (Z' : Fin (n + 1) → ℂ) (hZ' : Z' ≠ 0),
      Projectivization.mk ℂ Z hZ = Projectivization.mk ℂ Z' hZ' ∧
      (∑ k : Fin (n + 1), ‖Z' k‖ ^ 2 = 1) ∧
      ∀ k : Fin (n + 1), ‖Z' k‖ = projNorms n (Projectivization.mk ℂ Z hZ) k := by
  let r := Real.sqrt (∑ k : Fin (n + 1), ‖Z k‖ ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (sum_norm_sq_pos hZ)
  let Z' : Fin (n + 1) → ℂ := ((r⁻¹ : ℝ) : ℂ) • Z
  have hZ' : Z' ≠ 0 := smul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hr.ne')) hZ
  refine ⟨Z', hZ', ((Projectivization.mk_eq_mk_iff' ℂ Z' Z hZ' hZ).mpr ⟨_, rfl⟩).symm, ?_, ?_⟩
  · have hsum : ∑ k : Fin (n + 1), ‖Z' k‖ ^ 2 = (r ^ 2)⁻¹ * ∑ k : Fin (n + 1), ‖Z k‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Z', Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_pow, inv_pow]
    rw [hsum, Real.sq_sqrt (sum_norm_sq_pos hZ).le, inv_mul_cancel₀ (sum_norm_sq_pos hZ).ne']
  · intro k; rw [projNorms_mk]
    simp only [Z', Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le), div_eq_inv_mul, r]

/-- The `n + 3` spectral features `(|Z_k|² / ‖Z‖², Re(Z₀ Z̄₁ / ‖Z‖²), Im(Z₀ Z̄₁ / ‖Z‖²))`
for the `0`–$1$ mixed Calabi–Yau family. -/
def mixed01Features (n : ℕ) (hn : 1 ≤ n) (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    (Fin (n + 1) → ℝ) × ℝ × ℝ :=
  ((fun k ↦ (projSpectralMatrix n p k k).re),
   (projSpectralMatrix n p ⟨0, by omega⟩ ⟨1, by omega⟩).re,
   (projSpectralMatrix n p ⟨0, by omega⟩ ⟨1, by omega⟩).im)

/-- The `n + 2` real-conjugation-invariant spectral features `(|Z_k|² / ‖Z‖², Re(Z₀ Z̄₁ / ‖Z‖²))`
for the real $0$–$1$ mixed family. -/
def mixed01RealFeatures (n : ℕ) (hn : 1 ≤ n) (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    (Fin (n + 1) → ℝ) × ℝ :=
  ((fun k ↦ (projSpectralMatrix n p k k).re),
   (projSpectralMatrix n p ⟨0, by omega⟩ ⟨1, by omega⟩).re)

private lemma eq_of_mixed01Features_eq {n : ℕ} (hn : 1 ≤ n) (ψ : ℂ)
    (φP : C^∞⟮𝓘(ℝ, Fin n → ℂ), ℙ ℂ (Fin (n + 1) → ℂ); 𝓘(ℝ, ℝ), ℝ⟯)
    (hsym : projDiffSym n φP = projDiffSym n (ambientGradNormSqRatio (mixed01Poly n ψ)))
    (p q : ℙ ℂ (Fin (n + 1) → ℂ)) (hpq : mixed01Features n hn p = mixed01Features n hn q) :
    φP p = φP q := by
  have hi (i : Fin (n + 1)) (h0 : i ≠ 0) (h1 : i ≠ 1) :
      ∀ m ∈ (mixed01Poly n ψ).support, m i ≠ 0 → m = Finsupp.single i (n + 1) := by
    intro m hm hmi; by_contra hsingle
    rw [MvPolynomial.mem_support_iff, mixed01Poly_def, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_C_mul] at hm
    apply hm
    have hf0 : (fermatPoly n).coeff m = 0 := by
      rw [fermatPoly_def, MvPolynomial.coeff_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · subst heq; by_cases hji : j = i
        · subst j; exact absurd rfl hsingle
        · simp [Finsupp.single_eq_of_ne (Ne.symm hji)] at hmi
      · rfl
    have hm0 : ((MvPolynomial.X (R := ℂ) (0 : Fin (n + 1))) ^ n *
        MvPolynomial.X (R := ℂ) (1 : Fin (n + 1))).coeff m = 0 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        one_mul, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · subst heq
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h0,
          Finsupp.single_eq_of_ne h1] at hmi
        exact absurd rfl hmi
      · rfl
    rw [hf0, hm0]
    ring
  have hsingle_inv (i : Fin (n + 1)) (h0 : i ≠ 0) (h1 : i ≠ 1) (θ : ℝ)
      (r : ℙ ℂ (Fin (n + 1) → ℂ)) :
      φP (TauCeti.unitaryBiholomorph n (diagSingleUnitary i θ) r) = φP r := by
    have hmem := diagSingleUnitary_mem_projDiffSym_gradNormSqRatio
      (mixed01Poly_isHomogeneous n ψ) i (hi i h0 h1) θ
    have hmem' :
        toRealDiffHom (TauCeti.unitaryBiholomorph n (diagSingleUnitary i θ)) ∈
          projDiffSym n φP := by
      rw [hsym]; exact hmem
    rw [mem_projDiffSym_iff] at hmem'
    simpa [toRealDiffHom_apply] using hmem' r
  induction p using Projectivization.ind with | h Z hZ =>
  induction q using Projectivization.ind with | h W hW =>
  obtain ⟨Z', hZ', hpZ, hsumZ', _⟩ := exists_unit_rep Z hZ
  obtain ⟨W', hW', hqW, hsumW', _⟩ := exists_unit_rep W hW
  rw [hpZ, hqW] at hpq ⊢
  have hnorm_k (k : Fin (n + 1)) : ‖Z' k‖ = ‖W' k‖ := by
    have hk := congrFun (congrArg Prod.fst hpq) k
    simp only [mixed01Features, projSpectralMatrix_mk, spectralMatrix_apply, hsumZ', hsumW',
      Complex.ofReal_one, div_one, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re] at hk
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hk
  have h01 : Z' ⟨0, by omega⟩ * star (Z' ⟨1, by omega⟩) =
      W' ⟨0, by omega⟩ * star (W' ⟨1, by omega⟩) := by
    have hre := congrArg (fun x ↦ x.2.1) hpq
    have him := congrArg (fun x ↦ x.2.2) hpq
    simp only [mixed01Features, projSpectralMatrix_mk, spectralMatrix_apply, hsumZ', hsumW',
      Complex.ofReal_one, div_one] at hre him
    exact Complex.ext hre him
  have h0_eq : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
  have h1_eq : (⟨1, by omega⟩ : Fin (n + 1)) = 1 := by
    ext; simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
  obtain ⟨α, hα⟩ : ∃ α : ℝ,
      let c := Complex.exp (Complex.I * (α : ℂ))
      (c • Z') 0 = W' 0 ∧ (c • Z') 1 = W' 1 := by
    by_cases hz0 : Z' 0 = 0
    · have hw0 : W' 0 = 0 := norm_eq_zero.mp (by rw [← hnorm_k 0, hz0, norm_zero])
      obtain ⟨α, hα1⟩ := exists_phase_mul_eq_of_norm_eq (hnorm_k 1)
      exact ⟨α, by simp [hz0, hw0], by simpa [Pi.smul_apply, smul_eq_mul] using hα1⟩
    · obtain ⟨α, hα0⟩ := exists_phase_mul_eq_of_norm_eq (hnorm_k 0)
      refine ⟨α, by simpa [Pi.smul_apply, smul_eq_mul] using hα0, ?_⟩
      have hw0 : W' 0 ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [← hnorm_k 0]; exact norm_ne_zero_iff.mpr hz0)
      let c := Complex.exp (Complex.I * (α : ℂ))
      have hc_mul : c * star c = 1 := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have : ‖c‖ = 1 := by dsimp [c]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        rw [this]; norm_num
      have h01' : Z' 0 * star (Z' 1) = W' 0 * star (W' 1) := by
        simpa only [h0_eq, h1_eq] using h01
      have hprod : W' 0 * star (c * Z' 1) = W' 0 * star (W' 1) := by
        calc W' 0 * star (c * Z' 1) = (c * Z' 0) * (star c * star (Z' 1)) := by rw [hα0, star_mul']
          _ = (c * star c) * (Z' 0 * star (Z' 1)) := by ring
          _ = W' 0 * star (W' 1) := by rw [hc_mul, one_mul, h01']
      simpa [Pi.smul_apply, smul_eq_mul] using star_injective (mul_left_cancel₀ hw0 hprod)
  let c := Complex.exp (Complex.I * (α : ℂ))
  let Z'' : Fin (n + 1) → ℂ := c • Z'
  have hZ'' : Z'' ≠ 0 := smul_ne_zero (Complex.exp_ne_zero _) hZ'
  rw [((Projectivization.mk_eq_mk_iff' ℂ Z'' Z' hZ'' hZ').mpr ⟨_, rfl⟩).symm]
  have hnorm'' (k : Fin (n + 1)) : ‖Z'' k‖ = ‖W' k‖ := by
    have hc1 : ‖c‖ = 1 := by dsimp [c]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    change ‖c * Z' k‖ = ‖W' k‖; rw [norm_mul, hc1, one_mul, hnorm_k k]
  choose θ hθ using fun k : Fin (n + 1) ↦ exists_phase_mul_eq_of_norm_eq (hnorm'' k)
  let θ' : Fin (n + 1) → ℝ := fun k ↦ if k = 0 ∨ k = 1 then 0 else θ k
  have htoric_eq : (toricUnitary θ').1 *ᵥ Z'' = W' := by
    ext k; rw [toricUnitary_mulVec]
    by_cases hk : k = 0 ∨ k = 1
    · simp only [θ', hk, ↓reduceIte, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      rcases hk with rfl | rfl
      · exact hα.1
      · exact hα.2
    · simp only [θ', hk, ↓reduceIte]; exact hθ k
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun k ↦ k ≠ 0 ∧ k ≠ 1
  have hfinal := phiP_toricUnitary_of_single_inv φP S
    (fun k hk ↦ hsingle_inv k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
    θ' (fun j hj ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hj
      by_cases hj0 : j = 0
      · simp [θ', hj0]
      · simp [θ', hj hj0])
    (Projectivization.mk ℂ Z'' hZ'')
  rw [TauCeti.unitaryBiholomorph_mk] at hfinal
  simpa [htoric_eq] using hfinal.symm

/-- **0–1 Mixed Feature Factorization**: assuming
`ExtrinsicSymmetriesConjecture (mixed01Poly n ψ) φ` for `1 ≤ n`, `φ` factors through the
`n + 3` spectral features `mixed01Features n hn`. -/
theorem mixed01_feature_factorization {n : ℕ} (hn : 1 ≤ n) (ψ : ℂ)
    {φ : mixed01Hypersurface n ψ → ℝ}
    (hconj : ExtrinsicSymmetriesConjecture (mixed01Poly n ψ) φ) :
    ∃ f : ((Fin (n + 1) → ℝ) × ℝ × ℝ) → ℝ,
      ∀ p : mixed01Hypersurface n ψ, φ p = f (mixed01Features n hn p.1) := by
  classical
  obtain ⟨φP, hφ_ext, hsym⟩ := hconj
  refine ⟨fun x ↦ if h : ∃ q : ℙ ℂ (Fin (n + 1) → ℂ), mixed01Features n hn q = x
    then φP h.choose else 0, fun p ↦ ?_⟩
  dsimp only; split_ifs with hex
  · rw [← hφ_ext p]; exact eq_of_mixed01Features_eq hn ψ φP hsym p.1 hex.choose hex.choose_spec.symm
  · exact absurd ⟨p.1, rfl⟩ hex

private lemma normSq_projSpectralMatrix_entry {n : ℕ} (Z : Fin (n + 1) → ℂ) (hZ : Z ≠ 0)
    (i j : Fin (n + 1)) :
    Complex.normSq (projSpectralMatrix n (Projectivization.mk ℂ Z hZ) i j) =
      (projSpectralMatrix n (Projectivization.mk ℂ Z hZ) i i).re *
        (projSpectralMatrix n (Projectivization.mk ℂ Z hZ) j j).re := by
  rw [projSpectralMatrix_mk, spectralMatrix_apply, spectralMatrix_apply, spectralMatrix_apply]
  set R : ℝ := ∑ k : Fin (n + 1), ‖Z k‖ ^ 2
  have hdiv (a b : ℂ) : a * star b / (R : ℂ) = ((R⁻¹ : ℝ) : ℂ) * (a * star b) := by
    rw [div_eq_mul_inv, Complex.ofReal_inv, mul_comm]
  rw [hdiv, hdiv, hdiv, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_mul,
    RCLike.star_def, Complex.normSq_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

private lemma projSpectralMatrix_conj {n : ℕ} (Z : Fin (n + 1) → ℂ) (hZ : Z ≠ 0)
    (i j : Fin (n + 1)) :
    projSpectralMatrix n (conjProjectiveDiffeomorph n (Projectivization.mk ℂ Z hZ)) i j =
      star (projSpectralMatrix n (Projectivization.mk ℂ Z hZ) i j) := by
  simp [conjProjectiveDiffeomorph_mk, projSpectralMatrix_mk, spectralMatrix_apply, RCLike.star_def]

/-- **Real 0–1 Mixed Feature Factorization**: when `ψ : ℝ` is real, assuming
`ExtrinsicSymmetriesConjecture (mixed01Poly n (ψ : ℂ)) φ` for `1 ≤ n`, `φ` is also
conjugation-invariant and factors through the `n + 2` features `mixed01RealFeatures n hn`. -/
theorem mixed01_real_feature_factorization {n : ℕ} (hn : 1 ≤ n) (ψ : ℝ)
    {φ : mixed01Hypersurface n (ψ : ℂ) → ℝ}
    (hconj : ExtrinsicSymmetriesConjecture (mixed01Poly n (ψ : ℂ)) φ) :
    ∃ f : ((Fin (n + 1) → ℝ) × ℝ) → ℝ,
      ∀ p : mixed01Hypersurface n (ψ : ℂ), φ p = f (mixed01RealFeatures n hn p.1) := by
  classical
  have hreal : ∀ m : Fin (n + 1) →₀ ℕ, ((mixed01Poly n (ψ : ℂ)).coeff m).im = 0 := by
    intro m; rw [mixed01Poly_def, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul]
    have hf : ((fermatPoly n).coeff m).im = 0 := by
      rw [fermatPoly_def, MvPolynomial.coeff_sum, Complex.im_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]; split_ifs <;> simp
    let M : MvPolynomial (Fin (n + 1)) ℂ :=
      (MvPolynomial.X (0 : Fin (n + 1))) ^ n * MvPolynomial.X (1 : Fin (n + 1))
    have hm_val : M.coeff m = if Finsupp.single 0 n + Finsupp.single 1 1 = m then 1 else 0 := by
      dsimp only [M]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        one_mul, MvPolynomial.coeff_monomial]
    have hc : (((n + 1 : ℂ) * (ψ : ℂ))).im = 0 := by
      have : (n + 1 : ℂ) * (ψ : ℂ) = (((n + 1 : ℝ) * ψ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    change ((fermatPoly n).coeff m).im - (((n + 1 : ℂ) * (ψ : ℂ)) * M.coeff m).im = 0
    rw [hf, Complex.mul_im, hc, hm_val]; split_ifs <;> simp
  obtain ⟨φP, hφ_ext, hsym⟩ := hconj
  have hconj_inv (p : ℙ ℂ (Fin (n + 1) → ℂ)) : φP (conjProjectiveDiffeomorph n p) = φP p := by
    have hmem := conjProjectiveDiffeomorph_mem_projDiffSym_gradNormSqRatio
      (mixed01Poly_isHomogeneous n (ψ : ℂ)) hreal
    rw [← hsym, mem_projDiffSym_iff] at hmem; exact hmem p
  have hreal_eq (p q : ℙ ℂ (Fin (n + 1) → ℂ))
      (hpq : mixed01RealFeatures n hn p = mixed01RealFeatures n hn q) : φP p = φP q := by
    induction p using Projectivization.ind with | h Z hZ =>
    induction q using Projectivization.ind with | h W hW =>
    let i0 : Fin (n + 1) := ⟨0, by omega⟩; let i1 : Fin (n + 1) := ⟨1, by omega⟩
    let cP : ℂ := projSpectralMatrix n (Projectivization.mk ℂ Z hZ) i0 i1
    let cQ : ℂ := projSpectralMatrix n (Projectivization.mk ℂ W hW) i0 i1
    have hfst : (fun k ↦ (projSpectralMatrix n (Projectivization.mk ℂ Z hZ) k k).re) =
        (fun k ↦ (projSpectralMatrix n (Projectivization.mk ℂ W hW) k k).re) :=
      congrArg Prod.fst hpq
    have hre : cP.re = cQ.re := congrArg Prod.snd hpq
    have hnormSq_eq : Complex.normSq cP = Complex.normSq cQ := by
      rw [normSq_projSpectralMatrix_entry Z hZ i0 i1, normSq_projSpectralMatrix_entry W hW i0 i1,
        congrFun hfst i0, congrFun hfst i1]
    rw [Complex.normSq_apply, Complex.normSq_apply, hre] at hnormSq_eq
    have him_sq : cP.im ^ 2 = cQ.im ^ 2 := by
      have : cP.im * cP.im = cQ.im * cQ.im := by linarith
      simpa [sq] using this
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
    · exact eq_of_mixed01Features_eq hn (ψ : ℂ) φP hsym _ _ (Prod.ext hfst (Prod.ext hre him))
    · rw [← hconj_inv (Projectivization.mk ℂ Z hZ)]
      apply eq_of_mixed01Features_eq hn (ψ : ℂ) φP hsym
      have hconj_feat :
          mixed01Features n hn (conjProjectiveDiffeomorph n (Projectivization.mk ℂ Z hZ)) =
            ((fun k ↦ (projSpectralMatrix n (Projectivization.mk ℂ Z hZ) k k).re),
              cP.re, -cP.im) := by
        apply Prod.ext
        · ext k
          change (projSpectralMatrix n (conjProjectiveDiffeomorph n
            (Projectivization.mk ℂ Z hZ)) k k).re = _
          rw [projSpectralMatrix_conj Z hZ k k]; simp
        · exact Prod.ext
            (by change (projSpectralMatrix n (conjProjectiveDiffeomorph n
                  (Projectivization.mk ℂ Z hZ)) i0 i1).re = cP.re
                rw [projSpectralMatrix_conj Z hZ i0 i1]; simp [cP])
            (by change (projSpectralMatrix n (conjProjectiveDiffeomorph n
                  (Projectivization.mk ℂ Z hZ)) i0 i1).im = -cP.im
                rw [projSpectralMatrix_conj Z hZ i0 i1]; simp [cP])
      rw [hconj_feat, him, neg_neg]; exact Prod.ext hfst (Prod.ext hre rfl)
  refine ⟨fun x ↦ if h : ∃ q : ℙ ℂ (Fin (n + 1) → ℂ), mixed01RealFeatures n hn q = x
    then φP h.choose else 0, fun p ↦ ?_⟩
  dsimp only; split_ifs with hex
  · rw [← hφ_ext p]; exact hreal_eq p.1 hex.choose hex.choose_spec.symm
  · exact absurd ⟨p.1, rfl⟩ hex

/-- Invariance of `f : fermatHypersurface n → ℝ` under the Fermat Calabi–Yau isometry group
generated by discrete toric symmetries, permutations, and complex conjugation. -/
def IsFermatIsomInvariant {n : ℕ} (f : fermatHypersurface n → ℝ) : Prop :=
  (∀ (k : Fin (n + 1) → ZMod (n + 1)) (p : fermatHypersurface n),
    f ⟨TauCeti.unitaryBiholomorph n (discreteToricUnitary k) p.1,
      discreteToricUnitary_mapsTo_fermatHypersurface k p.2⟩ = f p) ∧
  (∀ (σ : Equiv.Perm (Fin (n + 1))) (p : fermatHypersurface n),
    f ⟨TauCeti.unitaryBiholomorph n (permUnitary σ) p.1,
      permUnitary_mapsTo_fermatHypersurface σ p.2⟩ = f p) ∧
  (∀ (p : fermatHypersurface n),
    f ⟨conjProjectiveDiffeomorph n p.1,
      conjProjectiveDiffeomorph_mapsTo_fermatHypersurface p.2⟩ = f p)

private lemma exists_zmod_phase_of_pow_eq {m : ℕ} (hm : 1 ≤ m) {a b : ℂ} (hab : a ^ m = b ^ m) :
    ∃ k : ZMod m, Complex.exp (Complex.I * (2 * Real.pi * (k.val : ℝ) / (m : ℝ))) * a = b := by
  by_cases ha : a = 0
  · subst ha; rw [zero_pow (by omega)] at hab; exact ⟨0, by simp [eq_zero_of_pow_eq_zero hab.symm]⟩
  · have hdiv : (b / a) ^ m = 1 := by rw [div_pow, ← hab, div_self (pow_ne_zero m ha)]
    have : NeZero m := ⟨by omega⟩
    let root : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
    have hroot : IsPrimitiveRoot root m := Complex.isPrimitiveRoot_exp m (by omega)
    obtain ⟨j, hjlt, hj⟩ := hroot.eq_pow_of_pow_eq_one hdiv
    refine ⟨(j : ZMod m), ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjlt]
    have hexp : Complex.exp (Complex.I * (2 * Real.pi * (j : ℝ) / (m : ℝ))) = root ^ j := by
      dsimp only [root]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp, hj, div_mul_cancel₀ _ ha]

private def pad4Vec {N : ℕ} (v : Fin 4 → ℂ) : Fin N → ℂ :=
  fun k ↦ if h : k.val < 4 then v ⟨k.val, h⟩ else 0

private lemma sum_pad4Vec_pow {N : ℕ} (hN : 4 ≤ N) (v : Fin 4 → ℂ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ k : Fin N, (pad4Vec v k) ^ m = v 0 ^ m + v 1 ^ m + v 2 ^ m + v 3 ^ m := by
  let emb : Fin 4 ↪ Fin N :=
    ⟨fun i ↦ ⟨i.val, by have := i.isLt; omega⟩,
      fun {a b} h ↦ by injection h with h'; exact Fin.ext h'⟩
  have hemb (i : Fin 4) : pad4Vec v (emb i) = v i := by
    have hlt : (emb i).val < 4 := i.isLt
    dsimp only [pad4Vec]; rw [dite_eq_left hlt]; rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)), Finset.sum_map]
  · simp_rw [hemb]; rw [Fin.sum_univ_four]
  · intro k _ hk; simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists] at hk
    have hge : ¬ k.val < 4 := fun hlt ↦ hk ⟨k.val, hlt⟩ (Fin.ext rfl)
    dsimp only [pad4Vec]; rw [dite_eq_right hge, zero_pow (by omega)]

private lemma sum_pad4Vec_norm_sq {N : ℕ} (hN : 4 ≤ N) (v : Fin 4 → ℂ) :
    ∑ k : Fin N, ‖pad4Vec v k‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 + ‖v 3‖ ^ 2 := by
  let emb : Fin 4 ↪ Fin N :=
    ⟨fun i ↦ ⟨i.val, by have := i.isLt; omega⟩,
      fun {a b} h ↦ by injection h with h'; exact Fin.ext h'⟩
  have hemb (i : Fin 4) : pad4Vec v (emb i) = v i := by
    have hlt : (emb i).val < 4 := i.isLt
    dsimp only [pad4Vec]; rw [dite_eq_left hlt]; rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)), Finset.sum_map]
  · simp_rw [hemb]; rw [Fin.sum_univ_four]
  · intro k _ hk; simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists] at hk
    have hge : ¬ k.val < 4 := fun hlt ↦ hk ⟨k.val, hlt⟩ (Fin.ext rfl)
    dsimp only [pad4Vec]; rw [dite_eq_right hge, norm_zero, zero_pow two_ne_zero]

private lemma fermat_higher_not_factors_by_norms {d : ℕ} (hd2 : 2 ≤ d)
    (hall : ∀ f : fermatHypersurface (d + 1) → ℝ, IsFermatIsomInvariant f →
      ∃ g : (Fin (d + 2) → ℝ) → ℝ,
        ∀ p : fermatHypersurface (d + 1), f p = g (projNorms (d + 1) p.1)) : False := by
  let N : ℕ := d + 2; have hN : 4 ≤ N := by omega
  let H : ℙ ℂ (Fin N → ℂ) → ℝ := fun p ↦
    Complex.normSq (∑ i : Fin N, (p.rep i) ^ (2 * N)) / (∑ i : Fin N, ‖p.rep i‖ ^ 2) ^ (2 * N)
  have hH_mk (Z : Fin N → ℂ) (hZ : Z ≠ 0) :
      H (Projectivization.mk ℂ Z hZ) =
        Complex.normSq (∑ i : Fin N, Z i ^ (2 * N)) / (∑ i : Fin N, ‖Z i‖ ^ 2) ^ (2 * N) := by
    dsimp only [H]
    refine proj_homog_div_mk (k := 2 * N)
      (fun W ↦ Complex.normSq (∑ i : Fin N, W i ^ (2 * N)))
      (fun W ↦ (∑ i : Fin N, ‖W i‖ ^ 2) ^ (2 * N)) (fun a W ↦ ?_) (fun a W ↦ ?_) Z hZ
    · have hsum : ∑ i : Fin N, ((a • W) i) ^ (2 * N) =
          (a : ℂ) ^ (2 * N) * ∑ i : Fin N, W i ^ (2 * N) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Units.smul_def, Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [hsum, Complex.normSq_mul, map_pow Complex.normSq, Complex.normSq_eq_norm_sq]
    · have hsum : ∑ i : Fin N, ‖(a • W) i‖ ^ 2 = ‖(a : ℂ)‖ ^ 2 * ∑ i : Fin N, ‖W i‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Units.smul_def, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
      rw [hsum, mul_pow]
  let f : fermatHypersurface (d + 1) → ℝ := fun p ↦ H p.1
  have hf_inv : IsFermatIsomInvariant f := by
    refine ⟨fun k p ↦ ?_, fun σ p ↦ ?_, fun p ↦ ?_⟩
    · rcases p with ⟨p₀, hp₀⟩
      induction p₀ using Projectivization.ind with | h Z hZ =>
      dsimp only [f]; rw [TauCeti.unitaryBiholomorph_mk, hH_mk, hH_mk]
      have hnorm (i : Fin N) : ‖((discreteToricUnitary k).1 *ᵥ Z) i‖ = ‖Z i‖ := by
        rw [discreteToricUnitary_def, toricUnitary_mulVec, norm_mul, mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      have hpow (i : Fin N) : (((discreteToricUnitary k).1 *ᵥ Z) i) ^ (2 * N) = Z i ^ (2 * N) := by
        rw [discreteToricUnitary_def, toricUnitary_mulVec, mul_pow, ← Complex.exp_nat_mul]
        have harg : ((2 * N : ℕ) : ℂ) *
            (Complex.I * ((2 * Real.pi * ((k i).val : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) : ℝ) : ℂ)) =
            ((2 * (k i).val : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp only [N]
          push_cast
          have hd0' : ((d : ℂ) + 1 + 1) ≠ 0 := by
            intro h
            have h2 : (d : ℂ) + 2 = 0 := by linear_combination h
            exact absurd h2 (by exact_mod_cast (by omega : d + 2 ≠ 0))
          field_simp [hd0']
          ring
        rw [harg, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
      simp_rw [hnorm, hpow]
    · rcases p with ⟨p₀, hp₀⟩
      induction p₀ using Projectivization.ind with | h Z hZ =>
      dsimp only [f]; rw [TauCeti.unitaryBiholomorph_mk, hH_mk, hH_mk]
      simp only [permUnitary_mulVec, Function.comp_apply]
      rw [Equiv.sum_comp σ.symm (fun i ↦ Z i ^ (2 * N)),
        Equiv.sum_comp σ.symm (fun i ↦ ‖Z i‖ ^ 2)]
    · rcases p with ⟨p₀, hp₀⟩
      induction p₀ using Projectivization.ind with | h Z hZ =>
      dsimp only [f]; rw [conjProjectiveDiffeomorph_mk, hH_mk, hH_mk]
      have hsum : ∑ i : Fin N, (star Z i) ^ (2 * N) = star (∑ i : Fin N, Z i ^ (2 * N)) := by simp
      rw [hsum, RCLike.star_def, Complex.normSq_conj]; simp
  obtain ⟨g, hg⟩ := hall f hf_inv
  let α₁ : ℂ := Complex.exp (Complex.I * Real.pi / (N : ℂ))
  let αᵢ : ℂ := Complex.exp (Complex.I * Real.pi / (2 * (N : ℂ)))
  have hα₁_pow : α₁ ^ N = -1 := by
    dsimp only [α₁]; rw [← Complex.exp_nat_mul]
    have hN0 : ((N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm : ((N : ℕ) : ℂ) * (Complex.I * Real.pi / (N : ℂ)) = Real.pi * Complex.I := by
      field_simp [hN0]
    rw [hm, Complex.exp_pi_mul_I]
  have hαᵢ_pow : αᵢ ^ N = Complex.I := by
    dsimp only [αᵢ]; rw [← Complex.exp_nat_mul]
    have hN0 : ((N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm : ((N : ℕ) : ℂ) * (Complex.I * Real.pi / (2 * (N : ℂ))) =
        (Real.pi / 2) * Complex.I := by field_simp [hN0]
    rw [hm, Complex.exp_pi_div_two_mul_I]
  have hα₁_norm : ‖α₁‖ = 1 := by
    dsimp only [α₁]
    have : Complex.I * Real.pi / (N : ℂ) = ((Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hαᵢ_norm : ‖αᵢ‖ = 1 := by
    dsimp only [αᵢ]
    have : Complex.I * Real.pi / (2 * (N : ℂ)) =
        ((Real.pi / (2 * (N : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  let Z : Fin N → ℂ := pad4Vec ![1, α₁, 1, α₁]
  let W : Fin N → ℂ := pad4Vec ![1, αᵢ, α₁, α₁ * αᵢ]
  have hZ : Z ≠ 0 := fun h0 ↦ by have := congrFun h0 ⟨0, by omega⟩; simp [Z, pad4Vec] at this
  have hW : W ≠ 0 := fun h0 ↦ by have := congrFun h0 ⟨0, by omega⟩; simp [W, pad4Vec] at this
  have hZ_mem : Projectivization.mk ℂ Z hZ ∈ fermatHypersurface (d + 1) := by
    rw [mem_fermatHypersurface_mk_iff]; change ∑ k : Fin N, Z k ^ N = 0
    rw [sum_pad4Vec_pow hN _ (by omega)]; simp [one_pow, hα₁_pow]
  have hW_mem : Projectivization.mk ℂ W hW ∈ fermatHypersurface (d + 1) := by
    rw [mem_fermatHypersurface_mk_iff]; change ∑ k : Fin N, W k ^ N = 0
    rw [sum_pad4Vec_pow hN _ (by omega)]; simp [one_pow, mul_pow, hα₁_pow, hαᵢ_pow]
  have hnorms : projNorms (d + 1) (Projectivization.mk ℂ Z hZ) =
      projNorms (d + 1) (Projectivization.mk ℂ W hW) := by
    ext k; rw [projNorms_mk, projNorms_mk]
    have hnk (j : Fin N) : ‖Z j‖ = ‖W j‖ := by
      rcases j with ⟨jv, hjv⟩
      dsimp only [Z, W, pad4Vec]; split_ifs with hj
      · interval_cases jv <;> simp [hα₁_norm, hαᵢ_norm]
      · rfl
    change ‖Z k‖ / Real.sqrt (∑ j : Fin N, ‖Z j‖ ^ 2) =
      ‖W k‖ / Real.sqrt (∑ j : Fin N, ‖W j‖ ^ 2)
    simp_rw [hnk]
  have hfg : f ⟨Projectivization.mk ℂ Z hZ, hZ_mem⟩ = f ⟨Projectivization.mk ℂ W hW, hW_mem⟩ :=
    (hg ⟨_, hZ_mem⟩).trans ((congrArg g hnorms).trans (hg ⟨_, hW_mem⟩).symm)
  dsimp only [f] at hfg; rw [hH_mk, hH_mk] at hfg
  have hZ2N : ∑ k : Fin N, Z k ^ (2 * N) = 4 := by
    rw [sum_pad4Vec_pow hN _ (by omega)]
    have hα₁2 : α₁ ^ (2 * N) = 1 := by rw [pow_mul', hα₁_pow]; norm_num
    simp [one_pow, hα₁2]; norm_num
  have hW2N : ∑ k : Fin N, W k ^ (2 * N) = 0 := by
    rw [sum_pad4Vec_pow hN _ (by omega)]
    have hα₁2 : α₁ ^ (2 * N) = 1 := by rw [pow_mul', hα₁_pow]; norm_num
    have hαᵢ2 : αᵢ ^ (2 * N) = -1 := by rw [pow_mul', hαᵢ_pow, Complex.I_sq]
    simp [one_pow, mul_pow, hα₁2, hαᵢ2]
  have hden_eq : (∑ k : Fin N, ‖Z k‖ ^ 2) ^ (2 * N) = (∑ k : Fin N, ‖W k‖ ^ 2) ^ (2 * N) := by
    rw [sum_pad4Vec_norm_sq hN, sum_pad4Vec_norm_sq hN]; simp [hα₁_norm, hαᵢ_norm]
  rw [hZ2N, hW2N, hden_eq, Complex.normSq_zero, zero_div] at hfg
  have hnum_zero : Complex.normSq (4 : ℂ) = 0 :=
    (div_eq_zero_iff.mp hfg).resolve_right (pow_pos (sum_norm_sq_pos hW) (2 * N)).ne'
  norm_num at hnum_zero

private lemma fermat2_eq_of_ratios_pow {f : fermatHypersurface 2 → ℝ} (hf : IsFermatIsomInvariant f)
    {Z W : Fin 3 → ℂ} (hZ : Z ≠ 0) (hW : W ≠ 0) (hz0 : Z 0 ≠ 0) (hw0 : W 0 ≠ 0)
    (hp : Projectivization.mk ℂ Z hZ ∈ fermatHypersurface 2)
    (hq : Projectivization.mk ℂ W hW ∈ fermatHypersurface 2)
    (hr1 : (Z 1 / Z 0) ^ 3 = (W 1 / W 0) ^ 3) (hr2 : (Z 2 / Z 0) ^ 3 = (W 2 / W 0) ^ 3) :
    f ⟨Projectivization.mk ℂ Z hZ, hp⟩ = f ⟨Projectivization.mk ℂ W hW, hq⟩ := by
  obtain ⟨k₁, hk₁⟩ := exists_zmod_phase_of_pow_eq (by omega : 1 ≤ 3) hr1
  obtain ⟨k₂, hk₂⟩ := exists_zmod_phase_of_pow_eq (by omega : 1 ≤ 3) hr2
  let k : Fin 3 → ZMod 3 := ![0, k₁, k₂]
  have hU_mk : TauCeti.unitaryBiholomorph 2 (discreteToricUnitary k) (Projectivization.mk ℂ Z hZ) =
      Projectivization.mk ℂ W hW := by
    rw [TauCeti.unitaryBiholomorph_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨Units.mk0 (Z 0 / W 0) (div_ne_zero hz0 hw0), ?_⟩
    ext j
    simp only [Pi.smul_apply, Units.val_mk0, smul_eq_mul,
      discreteToricUnitary_def, toricUnitary_mulVec]
    fin_cases j
    · change Z 0 / W 0 * W 0 =
        Complex.exp (Complex.I * ((2 * Real.pi * ((k 0).val : ℝ) / (2 + 1 : ℝ) : ℝ) : ℂ)) * Z 0
      simp [k, div_mul_cancel₀ _ hw0]
    · change Z 0 / W 0 * W 1 =
        Complex.exp (Complex.I * ((2 * Real.pi * ((k 1).val : ℝ) / (2 + 1 : ℝ) : ℝ) : ℂ)) * Z 1
      have hk₁' : Complex.exp (Complex.I * (2 * Real.pi * (k₁.val : ℝ) / 3)) *
          (Z 1 / Z 0) = W 1 / W 0 := by simpa using hk₁
      calc Z 0 / W 0 * W 1 = (W 1 / W 0) * Z 0 := by ring
        _ = (Complex.exp (Complex.I * (2 * Real.pi * (k₁.val : ℝ) / 3)) * (Z 1 / Z 0)) * Z 0 := by
              rw [hk₁']
        _ = Complex.exp (Complex.I * ((2 * Real.pi * ((k 1).val : ℝ) / (2 + 1 : ℝ) : ℝ) : ℂ)) *
              Z 1 := by
            simp only [k, Matrix.cons_val_one]; rw [mul_assoc, div_mul_cancel₀ _ hz0]; norm_num
    · change Z 0 / W 0 * W 2 =
        Complex.exp (Complex.I * ((2 * Real.pi * ((k 2).val : ℝ) / (2 + 1 : ℝ) : ℝ) : ℂ)) * Z 2
      have hk₂' : Complex.exp (Complex.I * (2 * Real.pi * (k₂.val : ℝ) / 3)) *
          (Z 2 / Z 0) = W 2 / W 0 := by simpa using hk₂
      calc Z 0 / W 0 * W 2 = (W 2 / W 0) * Z 0 := by ring
        _ = (Complex.exp (Complex.I * (2 * Real.pi * (k₂.val : ℝ) / 3)) * (Z 2 / Z 0)) * Z 0 := by
              rw [hk₂']
        _ = Complex.exp (Complex.I * ((2 * Real.pi * ((k 2).val : ℝ) / (2 + 1 : ℝ) : ℝ) : ℂ)) *
              Z 2 := by
            simp only [k, Matrix.cons_val_two]; rw [mul_assoc, div_mul_cancel₀ _ hz0]; norm_num
  exact (hf.1 k ⟨Projectivization.mk ℂ Z hZ, hp⟩).symm.trans (congrArg f (Subtype.ext hU_mk))

private lemma fermat2_eq_of_norms_nonzero {f : fermatHypersurface 2 → ℝ}
    (hf : IsFermatIsomInvariant f) {Z W : Fin 3 → ℂ} (hZ : Z ≠ 0) (hW : W ≠ 0)
    (hz0 : Z 0 ≠ 0) (hnorm : ∀ k : Fin 3, ‖Z k‖ = ‖W k‖)
    (hp : Projectivization.mk ℂ Z hZ ∈ fermatHypersurface 2)
    (hq : Projectivization.mk ℂ W hW ∈ fermatHypersurface 2) :
    f ⟨Projectivization.mk ℂ Z hZ, hp⟩ = f ⟨Projectivization.mk ℂ W hW, hq⟩ := by
  have hw0 : W 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [← hnorm 0]; exact norm_ne_zero_iff.mpr hz0)
  have hsumZ : Z 0 ^ 3 + Z 1 ^ 3 + Z 2 ^ 3 = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using (mem_fermatHypersurface_mk_iff Z hZ).mp hp
  have hsumW : W 0 ^ 3 + W 1 ^ 3 + W 2 ^ 3 = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using (mem_fermatHypersurface_mk_iff W hW).mp hq
  let z₁ := Z 1 / Z 0; let z₂ := Z 2 / Z 0; let w₁ := W 1 / W 0; let w₂ := W 2 / W 0
  have hnz1 : ‖z₁‖ = ‖w₁‖ := by simp [z₁, w₁, hnorm 1, hnorm 0]
  have hnz2 : ‖z₂‖ = ‖w₂‖ := by simp [z₂, w₂, hnorm 2, hnorm 0]
  have hsum_z : 1 + z₁ ^ 3 + z₂ ^ 3 = 0 := by
    dsimp only [z₁, z₂]; rw [div_pow, div_pow]
    have : 1 + Z 1 ^ 3 / Z 0 ^ 3 + Z 2 ^ 3 / Z 0 ^ 3 = (Z 0 ^ 3 + Z 1 ^ 3 + Z 2 ^ 3) / Z 0 ^ 3 := by
      field_simp [pow_ne_zero 3 hz0]
    rw [this, hsumZ, zero_div]
  have hsum_w : 1 + w₁ ^ 3 + w₂ ^ 3 = 0 := by
    dsimp only [w₁, w₂]; rw [div_pow, div_pow]
    have : 1 + W 1 ^ 3 / W 0 ^ 3 + W 2 ^ 3 / W 0 ^ 3 = (W 0 ^ 3 + W 1 ^ 3 + W 2 ^ 3) / W 0 ^ 3 := by
      field_simp [pow_ne_zero 3 hw0]
    rw [this, hsumW, zero_div]
  have hre : (z₁ ^ 3).re = (w₁ ^ 3).re := by
    have h1 : Complex.normSq (z₁ ^ 3 + 1) = Complex.normSq (-z₂ ^ 3) := by
      congr 1; linear_combination hsum_z
    have h2 : Complex.normSq (w₁ ^ 3 + 1) = Complex.normSq (-w₂ ^ 3) := by
      congr 1; linear_combination hsum_w
    rw [Complex.normSq_apply, Complex.normSq_neg, map_pow Complex.normSq,
      Complex.normSq_eq_norm_sq, Complex.add_re, Complex.one_re, Complex.add_im,
      Complex.one_im, add_zero] at h1 h2
    have hns : (z₁ ^ 3).re * (z₁ ^ 3).re + (z₁ ^ 3).im * (z₁ ^ 3).im =
        (w₁ ^ 3).re * (w₁ ^ 3).re + (w₁ ^ 3).im * (w₁ ^ 3).im := by
      have : Complex.normSq (z₁ ^ 3) = Complex.normSq (w₁ ^ 3) := by
        simp only [map_pow Complex.normSq, Complex.normSq_eq_norm_sq, hnz1]
      simpa [Complex.normSq_apply] using this
    rw [hnz2] at h1; linarith
  have him_sq : (z₁ ^ 3).im ^ 2 = (w₁ ^ 3).im ^ 2 := by
    have : Complex.normSq (z₁ ^ 3) = Complex.normSq (w₁ ^ 3) := by
      simp only [map_pow Complex.normSq, Complex.normSq_eq_norm_sq, hnz1]
    have hns : (z₁ ^ 3).re * (z₁ ^ 3).re + (z₁ ^ 3).im * (z₁ ^ 3).im =
        (w₁ ^ 3).re * (w₁ ^ 3).re + (w₁ ^ 3).im * (w₁ ^ 3).im := by
      simpa [Complex.normSq_apply] using this
    rw [hre] at hns
    have : (z₁ ^ 3).im * (z₁ ^ 3).im = (w₁ ^ 3).im * (w₁ ^ 3).im := by linarith
    simpa [sq] using this
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
  · have hu1 : z₁ ^ 3 = w₁ ^ 3 := Complex.ext hre him
    exact fermat2_eq_of_ratios_pow hf hZ hW hz0 hw0 hp hq hu1
      (by linear_combination hsum_z - hsum_w - hu1)
  · rw [← hf.2.2 ⟨Projectivization.mk ℂ Z hZ, hp⟩]
    have hsz0 : star Z 0 ≠ 0 := by simp [hz0]
    have hsum_sz : 1 + (star Z 1 / star Z 0) ^ 3 + (star Z 2 / star Z 0) ^ 3 = 0 := by
      have := congrArg star hsum_z; simpa [z₁, z₂] using this
    have hu1 : (star Z 1 / star Z 0) ^ 3 = w₁ ^ 3 := by
      have hsc : (star Z 1 / star Z 0) ^ 3 = star (z₁ ^ 3) := by simp [z₁]
      rw [hsc, RCLike.star_def]
      exact Complex.ext (by rw [Complex.conj_re]; exact hre)
        (by rw [Complex.conj_im, him, neg_neg])
    have hsp : Projectivization.mk ℂ (star Z) (star_ne_zero.mpr hZ) ∈ fermatHypersurface 2 := by
      simpa [conjProjectiveDiffeomorph_mk] using
        conjProjectiveDiffeomorph_mapsTo_fermatHypersurface hp
    have heq_sub : (⟨(conjProjectiveDiffeomorph 2) (Projectivization.mk ℂ Z hZ),
        conjProjectiveDiffeomorph_mapsTo_fermatHypersurface hp⟩ : fermatHypersurface 2) =
        ⟨Projectivization.mk ℂ (star Z) (star_ne_zero.mpr hZ), hsp⟩ :=
      Subtype.ext (conjProjectiveDiffeomorph_mk Z hZ)
    rw [heq_sub]
    exact fermat2_eq_of_ratios_pow hf (star_ne_zero.mpr hZ) hW hsz0 hw0
      hsp hq hu1 (by linear_combination hsum_sz - hsum_w - hu1)

private lemma fermat_torus_factors_by_norms (f : fermatHypersurface 2 → ℝ)
    (hf : IsFermatIsomInvariant f) :
    ∃ g : (Fin 3 → ℝ) → ℝ, ∀ p : fermatHypersurface 2, f p = g (projNorms 2 p.1) := by
  classical
  have hfiber : ∀ p q : fermatHypersurface 2, projNorms 2 p.1 = projNorms 2 q.1 → f p = f q := by
    rintro ⟨p₀, hp₀⟩ ⟨q₀, hq₀⟩ hpq
    induction p₀ using Projectivization.ind with | h Z hZ =>
    induction q₀ using Projectivization.ind with | h W hW =>
    obtain ⟨Z', hZ', hpZ, _, hnZ'⟩ := exists_unit_rep Z hZ
    obtain ⟨W', hW', hqW, _, hnW'⟩ := exists_unit_rep W hW
    have hp₀' : Projectivization.mk ℂ Z' hZ' ∈ fermatHypersurface 2 := hpZ ▸ hp₀
    have hq₀' : Projectivization.mk ℂ W' hW' ∈ fermatHypersurface 2 := hqW ▸ hq₀
    suffices h : f ⟨Projectivization.mk ℂ Z' hZ', hp₀'⟩ = f ⟨Projectivization.mk ℂ W' hW', hq₀'⟩ by
      simpa only [hpZ, hqW] using h
    have hnorm (k : Fin 3) : ‖Z' k‖ = ‖W' k‖ := by rw [hnZ', hnW', hpq]
    by_cases hz0 : Z' 0 = 0
    · have hw0 : W' 0 = 0 := norm_eq_zero.mp (by rw [← hnorm 0, hz0, norm_zero])
      have hsumZ' : Z' 0 ^ 3 + Z' 1 ^ 3 + Z' 2 ^ 3 = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using (mem_fermatHypersurface_mk_iff Z' hZ').mp hp₀'
      have hz1 : Z' 1 ≠ 0 := by
        intro h1; rw [hz0, h1, zero_pow (by norm_num), zero_add, zero_add] at hsumZ'
        have h2 := eq_zero_of_pow_eq_zero hsumZ'
        exact hZ' (funext fun k ↦ by fin_cases k <;> assumption)
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      rw [← hf.2.1 σ ⟨Projectivization.mk ℂ Z' hZ', hp₀'⟩,
        ← hf.2.1 σ ⟨Projectivization.mk ℂ W' hW', hq₀'⟩]
      have hpmZ : Projectivization.mk ℂ ((permUnitary σ).1 *ᵥ Z')
          (unitary_mulVec_ne_zero _ hZ') ∈ fermatHypersurface 2 := by
        simpa [TauCeti.unitaryBiholomorph_mk] using permUnitary_mapsTo_fermatHypersurface σ hp₀'
      have hpmW : Projectivization.mk ℂ ((permUnitary σ).1 *ᵥ W')
          (unitary_mulVec_ne_zero _ hW') ∈ fermatHypersurface 2 := by
        simpa [TauCeti.unitaryBiholomorph_mk] using permUnitary_mapsTo_fermatHypersurface σ hq₀'
      have heqZ : (⟨TauCeti.unitaryBiholomorph 2 (permUnitary σ) (Projectivization.mk ℂ Z' hZ'),
          permUnitary_mapsTo_fermatHypersurface σ hp₀'⟩ : fermatHypersurface 2) =
          ⟨Projectivization.mk ℂ ((permUnitary σ).1 *ᵥ Z') (unitary_mulVec_ne_zero _ hZ'), hpmZ⟩ :=
        Subtype.ext (TauCeti.unitaryBiholomorph_mk (permUnitary σ) Z' hZ')
      have heqW : (⟨TauCeti.unitaryBiholomorph 2 (permUnitary σ) (Projectivization.mk ℂ W' hW'),
          permUnitary_mapsTo_fermatHypersurface σ hq₀'⟩ : fermatHypersurface 2) =
          ⟨Projectivization.mk ℂ ((permUnitary σ).1 *ᵥ W') (unitary_mulVec_ne_zero _ hW'), hpmW⟩ :=
        Subtype.ext (TauCeti.unitaryBiholomorph_mk (permUnitary σ) W' hW')
      rw [heqZ, heqW]
      exact fermat2_eq_of_norms_nonzero hf (unitary_mulVec_ne_zero _ hZ')
        (unitary_mulVec_ne_zero _ hW')
        (by simpa [σ, permUnitary_mulVec] using hz1)
        (fun k ↦ by simpa [σ, permUnitary_mulVec] using hnorm (σ.symm k)) hpmZ hpmW
    · exact fermat2_eq_of_norms_nonzero hf hZ' hW' hz0 hnorm hp₀' hq₀'
  refine ⟨fun r ↦ if h : ∃ q : fermatHypersurface 2, projNorms 2 q.1 = r then f h.choose else 0,
    fun p ↦ ?_⟩
  dsimp only; split_ifs with hex
  · exact (hfiber hex.choose p hex.choose_spec).symm
  · exact absurd ⟨p, rfl⟩ hex

/-- Orbit-norm characterization on Fermat hypersurfaces: on a `d`-dimensional Fermat Calabi–Yau
(`1 ≤ d`), every `Isom(CY)`-invariant function `f : CY → ℝ` factors through the coordinate norms
`projNorms (d + 1)` if and only if `d = 1`. -/
theorem not_norms_in_general_iff (d : ℕ) (hd : 1 ≤ d) :
    (∀ f : fermatHypersurface (d + 1) → ℝ, IsFermatIsomInvariant f →
      ∃ g : (Fin (d + 2) → ℝ) → ℝ,
        ∀ p : fermatHypersurface (d + 1), f p = g (projNorms (d + 1) p.1)) ↔ d = 1 := by
  constructor
  · intro hall; by_contra hd1; exact fermat_higher_not_factors_by_norms (by omega) hall
  · rintro rfl; exact fermat_torus_factors_by_norms

end Papers.arxiv_2412_19778
