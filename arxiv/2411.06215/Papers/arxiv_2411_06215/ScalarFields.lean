module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Peter Grindrod and Ka Man Yim, "Dynamical Systems On Generalised Klein Bottles",
   arXiv:2411.06215 (v1), https://arxiv.org/abs/2411.06215. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2411_06215.AnsatzFields
public import Papers.arxiv_2411_06215.TorusCover

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.Analysis.Fourier.Monomial

/-!
# Fourier Theory and Explicit Mode Bases of Scalar Fields on Generalised Klein Bottles

Appendix A of Peter Grindrod and Ka Man Yim, *Dynamical Systems On Generalised Klein Bottles*
(`arXiv:2411.06215v1`): general scalar symmetry and split-frequency dual Fourier operators
(`kleinScalarSymmetryOp`, `kleinDualScalarOp`), standard Klein bottle $\mathbb{K}(1, 1, (1))$
(`stdKleinCoeffBasis`, `stdKleinTrigBasis`, `not_linearIndependent_stdKleinCoeffGen`),
transpose-and-flip (`transposeFlipMatrix9`, `transposeFlipKerBasis`,
`finrank_printedTransposeFlipSubmodule`), and double-flip (`doubleFlipMatrix9`,
`doubleFlipKerBasis`, `span_doubleFlipTrigMode`).

## Main declarations

* `GeneralizedKleinBottle.kleinScalarSymmetryOp`, `GeneralizedKleinBottle.kleinDualScalarOp`,
  `GeneralizedKleinBottle.kleinDualScalarOpFinsupp`,
  `GeneralizedKleinBottle.invKleinFourierFinsupp`:
  scalar torus symmetry operator $\mathcal{L}$, split-frequency dual operator $\mathcal{L}^\star$,
  continuous Fourier invariance criterion, and trigonometric polynomial intertwining.
* `GeneralizedKleinBottle.stdKleinDualScalarOp`, `GeneralizedKleinBottle.stdKleinCoeffGen`,
  `GeneralizedKleinBottle.stdKleinCoeffBasis`, `GeneralizedKleinBottle.stdKleinTrigGen`,
  `GeneralizedKleinBottle.stdKleinTrigBasis`: standard Klein bottle $\mathbb{K}(1, 1, (1))$ dual
  operator, spanning families, and linearly independent Fourier mode bases.
* `GeneralizedKleinBottle.transposeFlipTwist`, `GeneralizedKleinBottle.transposeFlipMatrix9`,
  `GeneralizedKleinBottle.printedTransposeFlipSubmodule`,
  `GeneralizedKleinBottle.transposeFlipKerBasis`, `GeneralizedKleinBottle.transposeFlipTrigMode0`,
  `GeneralizedKleinBottle.transposeFlipTrigMode1`: transpose-and-flip $9 \times 9$ restricted dual
  matrix, four dual orbits on $\{-1, 0, 1\}^2$, orthogonal $2$-dimensional kernel basis, and
  trigonometric basis modes.
* `GeneralizedKleinBottle.doubleFlipMatrix9`, `GeneralizedKleinBottle.doubleFlipKerBasis`,
  `GeneralizedKleinBottle.doubleFlipTrigMode`: double-flip $\mathbb{K}(2, 2, I_2)$ restricted dual
  matrix and $1$-dimensional trigonometric kernel basis.

## Source correspondence

Anchored to `main.tex` (`arXiv:2411.06215v1`, Appendix A
`\label{appA}`):
* Scalar symmetry and dual Fourier operators (`\label{eq:operator_scalar}`,
  `\label{eq:dual_operator_scalar}`, `lines 575–584`): `kleinScalarSymmetryOp`,
  `mem_ker_kleinScalarSymmetryOp_iff_exists_torusPullback`, `kleinDualScalarOp`,
  `exists_continuous_torusToKlein_iff_mFourierCoeff_mem_ker`,
  `kleinScalarSymmetryOp_invKleinFourierFinsupp`, `contMDiff_torusDescend_invKleinFourierFinsupp`,
  `kleinFinsuppEquivOrbitDirectSum_kleinDualScalarOpFinsupp`.
* Standard Klein bottle example (`lines 587–614`): `stdKleinDualScalarOp_apply_eq`,
  `mem_ker_stdKleinDualScalarOp_iff`, `span_range_stdKleinCoeffGen`, `stdKleinCoeffBasis`,
  `span_range_stdKleinTrigGen`, `stdKleinTrigBasis`, `stdKleinTrigGen_deck_invariant`.
* Transpose-and-flip example (`\label{eq:orbits_flip_action}`, `\label{fig:orbits_flip}`,
  `lines 615–671`): `transposeFlipTwist`, `transposeFlipOrbit_zero`, `transposeFlipOrbit_diagSame`,
  `transposeFlipOrbit_diagOpp`, `transposeFlipOrbit_axes`, `transposeFlipMatrix9`,
  `kleinDualScalarOp_transposeFlip_eq_matrix`, `mulVec_transposeFlipMatrix9_eq_zero_iff`,
  `transposeFlipKerBasis`, `finrank_ker_transposeFlipMatrix9`, `span_transposeFlipTrigModes`,
  `transposeFlipTrigModes_kleinTorusAction`.
* Double-flip example (`lines 673–685`): `val_diagonalKleinTwist_one`,
  `kleinDualScalarOpFinsupp_doubleFlip_eq_matrix`, `doubleFlipKerBasis`, `span_doubleFlipTrigMode`,
  `doubleFlipTrigMode_kleinTorusAction`.
-/

public section
noncomputable section
open Complex Function Set
open scoped ContDiff DirectSum Manifold Matrix

namespace Papers.arxiv_2411_06215.GeneralizedKleinBottle

private lemma one_equiv_apply (x : ℂ) : (1 : ℂ ≃ₗ[ℂ] ℂ) x = x := rfl
private lemma zmod_two_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by revert u; decide
private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ u : ZMod 2, f u = f 0 + f 1 := Fintype.sum_eq_add 0 1 (by decide) fun u hu ↦ by
  rcases zmod_two_cases u with rfl | rfl <;> simp at hu
private lemma sum_fin9 {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp [Fin.sum_univ_succ, add_assoc]
private lemma modTwoGroup_inv_eq_self {k₂ : ℕ} (β : Multiplicative (Fin k₂ → ZMod 2)) : β⁻¹ = β :=
  inv_eq_of_mul_eq_one_right <| by ext j; exact CharTwo.add_self_eq_zero (Multiplicative.toAdd β j)
private lemma card_modTwoGroup (k₂ : ℕ) :
    Fintype.card (Multiplicative (Fin k₂ → ZMod 2)) = 2 ^ k₂ := by
  rw [Fintype.card_congr Multiplicative.toAdd]; simp [Fintype.card_pi]
private lemma finsupp_sum_apply {α ι : Type*} (s : Finset ι) (f : ι → α →₀ ℂ) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := map_sum (Finsupp.lapply (R := ℂ) a) f s
private lemma domLCongr_eval {α₁ α₂ : Type*} (e : α₁ ≃ α₂) (c : α₁ →₀ ℂ) (y : α₂) :
    (Finsupp.domLCongr (R := ℂ) (M := ℂ) e c) y = c (e.symm y) := by
  rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
private lemma domLCongr_symm_cancel {α₁ α₂ : Type*} (e : α₁ ≃ α₂) (d : α₁ →₀ ℂ) :
    Finsupp.domLCongr (R := ℂ) e.symm (Finsupp.domLCongr (R := ℂ) e d) = d := by
  ext m; rw [domLCongr_eval, domLCongr_eval, Equiv.symm_symm, Equiv.symm_apply_apply]
private lemma exp_neg_mul_I (z : ℂ) : exp (-(z * I)) = cos z - sin z * I := by
  rw [show -(z * I) = (-z) * I by ring, exp_mul_I, cos_neg, sin_neg]; ring
private lemma exp_add_neg_eq_two_mul_cos (z : ℂ) : exp (z * I) + exp (-(z * I)) = 2 * cos z := by
  rw [exp_mul_I, exp_neg_mul_I]; ring
private lemma exp_sub_neg_eq_two_I_mul_sin (z : ℂ) :
    exp (z * I) - exp (-(z * I)) = 2 * I * sin z := by rw [exp_mul_I, exp_neg_mul_I]; ring
private lemma inv_two_I_mul_two_I_mul (z : ℂ) : (2 * I)⁻¹ * (2 * I * z) = z := by
  rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero), one_mul]
private lemma sumArrowEquivProdArrow_symm_eq {α β γ : Type*} (p : (α → γ) × (β → γ)) :
    (Equiv.sumArrowEquivProdArrow α β γ).symm p = Sum.elim p.1 p.2 := by
  rcases p with ⟨f, g⟩; ext s; rcases s with a | b <;> simp
private lemma comp_freq_symm {k₁ k₂ : ℕ} (f : (Fin k₁ ⊕ Fin k₂ → ℤ) → ℂ) :
    (fun p : (Fin k₁ → ℤ) × (Fin k₂ → ℤ) ↦ f (Sum.elim p.1 p.2)) =
      f ∘ (Equiv.sumArrowEquivProdArrow (Fin k₁) (Fin k₂) ℤ).symm :=
  funext fun p ↦ by rw [Function.comp_apply, sumArrowEquivProdArrow_symm_eq]
private lemma span_image_smul {M : Type*} [AddCommGroup M] [Module ℂ M] {c : ℂ} (hc : c ≠ 0)
    (S : Set M) : Submodule.span ℂ ((c • ·) '' S) = Submodule.span ℂ S := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨x, hx, h⟩ ↦ h ▸ Submodule.smul_mem _ _
    (Submodule.subset_span hx)) (Submodule.span_le.mpr fun x hx ↦ ?_)
  rw [show x = c⁻¹ • (c • x) by rw [inv_smul_smul₀ hc]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
private lemma span_range_coe_basis {ι V : Type*} [AddCommGroup V] [Module ℂ V] {K : Submodule ℂ V}
    (b : Module.Basis ι ℂ K) : Submodule.span ℂ (Set.range fun i ↦ (b i : V)) = K := by
  rw [show (Set.range fun i ↦ (b i : V)) = K.subtype '' Set.range b by ext; simp,
    ← Submodule.map_span, b.span_eq]; ext x; simp

/-! ### Section 1: Scalar Symmetry Operator and Split-Frequency Dual Fourier Operator -/
section GeneralScalarFourier
variable {k₁ k₂ : ℕ} (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
/-- Scalar symmetry defect operator $\mathcal{L}$ on `UnitAddTorus (Fin k₁ ⊕ Fin k₂) → ℂ`. -/
def kleinScalarSymmetryOp (hφ : ∀ g, φ g ^ 2 = 1) :
    (UnitAddTorus (Fin k₁ ⊕ Fin k₂) → ℂ) →ₗ[ℂ] (UnitAddTorus (Fin k₁ ⊕ Fin k₂) → ℂ) where
  toFun h z := h z - ((2 : ℂ) ^ k₂)⁻¹ * ∑ β, h (kleinTorusAction φ hφ β z)
  map_add' _ _ := by ext z; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' _ _ := by
    ext z; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [← Finset.mul_sum]; ring
/-- Pointwise evaluation of `kleinScalarSymmetryOp`. -/
@[simp, grind =] theorem kleinScalarSymmetryOp_apply (hφ : ∀ g, φ g ^ 2 = 1)
    (h : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → ℂ) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    kleinScalarSymmetryOp φ hφ h z = h z - ((2 : ℂ) ^ k₂)⁻¹ * ∑ β, h (kleinTorusAction φ hφ β z) :=
  by rfl
/-- `kleinScalarSymmetryOp φ hφ` equals `EquivariantProjection.torusSymmetryOp` for `1`. -/
theorem kleinScalarSymmetryOp_eq_torusSymmetryOp (hφ : ∀ g, φ g ^ 2 = 1) :
    kleinScalarSymmetryOp φ hφ =
      EquivariantProjection.torusSymmetryOp (kleinTorusMatrixHom φ hφ) kleinTorusHalfShift 1 := by
  ext h z; rw [kleinScalarSymmetryOp_apply, EquivariantProjection.torusSymmetryOp_apply,
    card_modTwoGroup k₂]; simp [kleinTorusAction_def]
/-- Idempotence `𝓛 (𝓛 h) = 𝓛 h` of `kleinScalarSymmetryOp`. -/
theorem kleinScalarSymmetryOp_idem (hφ : ∀ g, φ g ^ 2 = 1)
    (h : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → ℂ) :
    kleinScalarSymmetryOp φ hφ (kleinScalarSymmetryOp φ hφ h) = kleinScalarSymmetryOp φ hφ h := by
  ext z; simp only [kleinScalarSymmetryOp_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hshift : ∀ β : Multiplicative (Fin k₂ → ZMod 2),
      (∑ γ, h ((kleinTorusAction φ hφ γ) ((kleinTorusAction φ hφ β) z))) =
      ∑ δ, h ((kleinTorusAction φ hφ δ) z) := fun β ↦ by
    simp_rw [← kleinTorusAction_mul_apply]
    exact Fintype.sum_equiv (Equiv.mulRight β) _ _ fun _ ↦ rfl
  rw [Finset.sum_congr rfl fun β _ ↦ hshift β, Finset.sum_const, Finset.card_univ,
    card_modTwoGroup, nsmul_eq_mul]; push_cast
  rw [← mul_assoc (((2 : ℂ) ^ k₂)⁻¹) ((2 : ℂ) ^ k₂),
    inv_mul_cancel₀ (pow_ne_zero k₂ two_ne_zero), one_mul]; ring
/-- Kernel characterization of `kleinScalarSymmetryOp φ hφ` via `kleinTorusAction`-invariance. -/
theorem mem_ker_kleinScalarSymmetryOp_iff (hφ : ∀ g, φ g ^ 2 = 1)
    (h : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → ℂ) : h ∈ LinearMap.ker (kleinScalarSymmetryOp φ hφ) ↔
      ∀ β z, h (kleinTorusAction φ hφ β z) = h z := by
  rw [kleinScalarSymmetryOp_eq_torusSymmetryOp, EquivariantProjection.mem_ker_torusSymmetryOp_iff
    (kleinTorusMatrixHom φ hφ) kleinTorusHalfShift (kleinTorusHalfShift_cocycle φ hφ) 1 h]
  simp [kleinTorusAction_def]
/-- A torus function lies in `ker (kleinScalarSymmetryOp φ hφ)` iff it is a `torusPullback`. -/
theorem mem_ker_kleinScalarSymmetryOp_iff_exists_torusPullback (hφ : ∀ g, φ g ^ 2 = 1)
    (h : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → ℂ) : h ∈ LinearMap.ker (kleinScalarSymmetryOp φ hφ) ↔
      ∃ f : GeneralizedKleinBottle φ → ℂ, torusPullback φ hφ f = h := by
  rw [mem_ker_kleinScalarSymmetryOp_iff, exists_torusPullback_eq_iff]
/-- Split-frequency dual Fourier operator $\mathcal{L}^\star$. -/
def kleinDualScalarOp (hφ : ∀ g, φ g ^ 2 = 1) :
    (((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) → ℂ) →ₗ[ℂ] (((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) → ℂ) where
  toFun c p := c p - ((2 : ℂ) ^ k₂)⁻¹ * ∑ β : Multiplicative (Fin k₂ → ZMod 2),
    ((-1 : ℂ) ^ (∑ j, p.2 j * ((Multiplicative.toAdd β j).val : ℤ))) *
      c ((modTwoKleinTwist φ hφ β).1ᵀ.mulVec p.1, p.2)
  map_add' _ _ := by ext p; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  map_smul' α _ := by ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; simp_rw [
    ← mul_left_comm α]; rw [← Finset.mul_sum]; ring
/-- Pointwise evaluation of `kleinDualScalarOp` on `(lam, zeta)`. -/
@[simp, grind =] theorem kleinDualScalarOp_apply (hφ : ∀ g, φ g ^ 2 = 1)
    (c : ((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) → ℂ) (lam : Fin k₁ → ℤ) (zeta : Fin k₂ → ℤ) :
    kleinDualScalarOp φ hφ c (lam, zeta) = c (lam, zeta) - ((2 : ℂ) ^ k₂)⁻¹ *
      ∑ β, ((-1 : ℂ) ^ (∑ j, zeta j * ((Multiplicative.toAdd β j).val : ℤ))) *
        c ((modTwoKleinTwist φ hφ β).1ᵀ.mulVec lam, zeta) := by rfl
/-- Exponential Fourier phase $\exp(2\pi i (\lambda, \zeta)^T A(\beta^{-1}) b(\beta))$. -/
theorem kleinTorusHalfShift_phase_eq (hφ : ∀ g, φ g ^ 2 = 1)
    (β : Multiplicative (Fin k₂ → ZMod 2)) (lam : Fin k₁ → ℤ) (zeta : Fin k₂ → ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ((∑ s, ((Sum.elim lam zeta s : ℤ) : ℝ) *
      (((kleinTorusMatrixHom φ hφ β⁻¹).1.map Int.cast).mulVec
        (kleinTorusHalfShift β) s) : ℝ) : ℂ)) =
      (-1 : ℂ) ^ (∑ j, zeta j * ((Multiplicative.toAdd β j).val : ℤ)) := by
  simp_rw [congr_fun (mulVec_kleinTorusMatrixHom_kleinTorusHalfShift φ hφ β⁻¹ β)]
  rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, kleinTorusHalfShift_inl, mul_zero,
    Finset.sum_const_zero, zero_add, Sum.elim_inr, kleinTorusHalfShift_inr]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I *
      ((∑ j, (zeta j : ℝ) * (((Multiplicative.toAdd β j).val : ℝ) / 2) : ℝ) : ℂ) =
      ((∑ j, zeta j * ((Multiplicative.toAdd β j).val : ℤ) : ℤ) : ℂ) * (Real.pi * Complex.I) := by
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, ofReal_sum, ofReal_mul, ofReal_div,
      ofReal_ofNat, ofReal_intCast, ofReal_natCast, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, Complex.exp_int_mul, Complex.exp_pi_mul_I]
/-- Intertwining between `kleinDualScalarOp` and `EquivariantProjection.dualSymmetryOp`. -/
theorem kleinDualScalarOp_comp_sumArrowEquivProdArrow (hφ : ∀ g, φ g ^ 2 = 1)
    (c : (Fin k₁ ⊕ Fin k₂ → ℤ) → ℂ) (lam : Fin k₁ → ℤ) (zeta : Fin k₂ → ℤ) :
    kleinDualScalarOp φ hφ (c ∘ (Equiv.sumArrowEquivProdArrow (Fin k₁) (Fin k₂) ℤ).symm)
      (lam, zeta) = EquivariantProjection.dualSymmetryOp (kleinTorusMatrixHom φ hφ)
        kleinTorusHalfShift 1 c (Sum.elim lam zeta) := by
  rw [kleinDualScalarOp_apply, EquivariantProjection.dualSymmetryOp_apply, card_modTwoGroup k₂]
  simp only [Function.comp_apply, sumArrowEquivProdArrow_symm_eq, Nat.cast_pow, Nat.cast_ofNat,
    MonoidHom.one_apply, one_equiv_apply, smul_eq_mul]
  congr 2; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [kleinTorusHalfShift_phase_eq φ hφ β lam zeta, modTwoGroup_inv_eq_self β,
    transpose_kleinTorusMatrixHom_mulVec_sumElim φ hφ β lam zeta]
/-- Fourier coefficients intertwine `kleinScalarSymmetryOp` with `kleinDualScalarOp`. -/
theorem mFourierCoeff_kleinScalarSymmetryOp (hφ : ∀ g, φ g ^ 2 = 1)
    (h : C(UnitAddTorus (Fin k₁ ⊕ Fin k₂), ℂ)) (lam : Fin k₁ → ℤ) (zeta : Fin k₂ → ℤ) :
    UnitAddTorus.mFourierCoeff (kleinScalarSymmetryOp φ hφ h) (Sum.elim lam zeta) =
      kleinDualScalarOp φ hφ
        (fun p ↦ UnitAddTorus.mFourierCoeff h (Sum.elim p.1 p.2)) (lam, zeta) := by
  rw [comp_freq_symm (UnitAddTorus.mFourierCoeff h), kleinDualScalarOp_comp_sumArrowEquivProdArrow,
    kleinScalarSymmetryOp_eq_torusSymmetryOp, funext (EquivariantProjection.torusSymmetryOp_apply
      (kleinTorusMatrixHom φ hφ) kleinTorusHalfShift 1 h)]
  exact EquivariantProjection.mFourierCoeff_torusSymmetryOp
    (kleinTorusMatrixHom φ hφ) kleinTorusHalfShift 1 h (Sum.elim lam zeta)
/-- Continuous scalar field Fourier characterization for `GeneralizedKleinBottle φ`. -/
theorem exists_continuous_torusToKlein_iff_mFourierCoeff_mem_ker (hφ : ∀ g, φ g ^ 2 = 1)
    (h : C(UnitAddTorus (Fin k₁ ⊕ Fin k₂), ℂ)) :
    (∃ f : C(GeneralizedKleinBottle φ, ℂ), ∀ z, h z = f (torusToKlein φ hφ z)) ↔
      (fun p : (Fin k₁ → ℤ) × (Fin k₂ → ℤ) ↦ UnitAddTorus.mFourierCoeff h (Sum.elim p.1 p.2)) ∈
        LinearMap.ker (kleinDualScalarOp φ hφ) := by
  have hdesc : (∃ f : C(GeneralizedKleinBottle φ, ℂ), ∀ z, h z = f (torusToKlein φ hφ z)) ↔
      ∀ β z, h (kleinTorusAction φ hφ β z) = h z :=
    ⟨fun ⟨f, hf⟩ β z ↦ by simp [hf], fun hh ↦
      let hsub : invariantTorusContinuousSubmodule φ hφ ℂ :=
        ⟨h, (mem_invariantTorusContinuousSubmodule_iff φ hφ).mpr hh⟩
      ⟨(torusPullbackContinuousLinearEquiv φ hφ ℂ).symm hsub, fun z ↦
        (torusPullbackContinuousLinearEquiv_symm_apply_torusToKlein φ hφ hsub z).symm⟩⟩
  have heqv := EquivariantProjection.torusAffine_equivariant_iff_mFourierCoeff_mem_ker_complex
    (kleinTorusMatrixHom φ hφ) kleinTorusHalfShift (kleinTorusHalfShift_cocycle φ hφ) 1 h
  simp only [MonoidHom.one_apply, one_equiv_apply, ← kleinTorusAction_def] at heqv
  rw [hdesc, heqv, LinearMap.mem_ker, LinearMap.mem_ker,
    comp_freq_symm (UnitAddTorus.mFourierCoeff h)]
  refine ⟨fun hker ↦ funext fun ⟨lam, zeta⟩ ↦ ?_, fun hker ↦ funext fun k ↦ ?_⟩
  · rw [Pi.zero_apply, kleinDualScalarOp_comp_sumArrowEquivProdArrow]; exact congr_fun hker _
  · rw [Pi.zero_apply, show k = Sum.elim (k ∘ Sum.inl) (k ∘ Sum.inr) by
      ext s; rcases s with i | j <;> rfl, ← kleinDualScalarOp_comp_sumArrowEquivProdArrow]
    exact congr_fun hker (k ∘ Sum.inl, k ∘ Sum.inr)
/-- Inverse Fourier transform on finitely supported split-frequency sequences. -/
def invKleinFourierFinsupp :
    (((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) →₀ ℂ) →ₗ[ℂ] C(UnitAddTorus (Fin k₁ ⊕ Fin k₂), ℂ) :=
  EquivariantProjection.invFourierFinsupp.comp
    (Finsupp.domLCongr (Equiv.sumArrowEquivProdArrow (Fin k₁) (Fin k₂) ℤ).symm).toLinearMap
/-- Evaluates `invKleinFourierFinsupp` on a single split-frequency Fourier mode. -/
@[simp, grind =] theorem invKleinFourierFinsupp_single (lam : Fin k₁ → ℤ) (zeta : Fin k₂ → ℤ)
    (a : ℂ) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    invKleinFourierFinsupp (Finsupp.single (lam, zeta) a) z =
      a * UnitAddTorus.mFourier (Sum.elim lam zeta) z := by
  rw [invKleinFourierFinsupp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.domLCongr_single, sumArrowEquivProdArrow_symm_eq,
    EquivariantProjection.invFourierFinsupp_single, smul_eq_mul, mul_comm]
/-- Pointwise finite-sum expansion of `invKleinFourierFinsupp c`. -/
theorem invKleinFourierFinsupp_apply (c : ((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) →₀ ℂ)
    (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) : invKleinFourierFinsupp c z =
      ∑ p ∈ c.support, c p * UnitAddTorus.mFourier (Sum.elim p.1 p.2) z := by
  conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  rw [ContinuousMap.sum_apply]; exact Finset.sum_congr rfl fun p _ ↦ by
    rw [← Prod.eta p, invKleinFourierFinsupp_single]
/-- Multivariate Fourier coefficients invert `invKleinFourierFinsupp`. -/
@[simp, grind =] theorem mFourierCoeff_invKleinFourierFinsupp
    (c : ((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) →₀ ℂ) (lam : Fin k₁ → ℤ) (zeta : Fin k₂ → ℤ) :
    UnitAddTorus.mFourierCoeff (invKleinFourierFinsupp c) (Sum.elim lam zeta) = c (lam, zeta) := by
  rw [invKleinFourierFinsupp, LinearMap.comp_apply,
    EquivariantProjection.mFourierCoeff_invFourierFinsupp, LinearEquiv.coe_toLinearMap,
    domLCongr_eval, Equiv.symm_symm]; rfl
/-- `invKleinFourierFinsupp` is injective on finitely supported Fourier sequences. -/
theorem invKleinFourierFinsupp_injective :
    Function.Injective (@invKleinFourierFinsupp k₁ k₂) := fun _ _ h ↦ by
  ext ⟨lam, zeta⟩; simpa using congrArg (fun f : C(UnitAddTorus (Fin k₁ ⊕ Fin k₂), ℂ) ↦
    UnitAddTorus.mFourierCoeff f (Sum.elim lam zeta)) h
/-- Restriction of `kleinDualScalarOp φ hφ` to finitely supported split-frequency sequences. -/
def kleinDualScalarOpFinsupp (hφ : ∀ g, φ g ^ 2 = 1) :
    (((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) →₀ ℂ) →ₗ[ℂ] (((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) →₀ ℂ) :=
  (Finsupp.domLCongr (Equiv.sumArrowEquivProdArrow (Fin k₁) (Fin k₂) ℤ)).toLinearMap.comp
    ((EquivariantProjection.dualSymmetryOpFinsupp
        (kleinTorusMatrixHom φ hφ) kleinTorusHalfShift 1).comp
      (Finsupp.domLCongr (Equiv.sumArrowEquivProdArrow (Fin k₁) (Fin k₂) ℤ).symm).toLinearMap)
/-- Pointwise agreement between `kleinDualScalarOpFinsupp` and `kleinDualScalarOp`. -/
@[simp, grind =] theorem kleinDualScalarOpFinsupp_apply (hφ : ∀ g, φ g ^ 2 = 1)
    (c : ((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) →₀ ℂ) (p : (Fin k₁ → ℤ) × (Fin k₂ → ℤ)) :
    kleinDualScalarOpFinsupp φ hφ c p = kleinDualScalarOp φ hφ c p := by
  rcases p with ⟨lam, zeta⟩
  have hfn : ⇑((Finsupp.domLCongr (R := ℂ) (M := ℂ)
      (Equiv.sumArrowEquivProdArrow (Fin k₁) (Fin k₂) ℤ).symm) c) =
      ⇑c ∘ (Equiv.sumArrowEquivProdArrow (Fin k₁) (Fin k₂) ℤ) := by
    ext k; rw [Function.comp_apply, domLCongr_eval, Equiv.symm_symm]
  simp only [kleinDualScalarOpFinsupp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    domLCongr_eval, sumArrowEquivProdArrow_symm_eq,
    EquivariantProjection.dualSymmetryOpFinsupp_apply, hfn,
    ← kleinDualScalarOp_comp_sumArrowEquivProdArrow]; congr 1
/-- Trigonometric polynomial intertwining for `kleinScalarSymmetryOp`. -/
theorem kleinScalarSymmetryOp_invKleinFourierFinsupp (hφ : ∀ g, φ g ^ 2 = 1)
    (c : ((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) →₀ ℂ) :
    kleinScalarSymmetryOp φ hφ (invKleinFourierFinsupp c) =
      ⇑(invKleinFourierFinsupp (kleinDualScalarOpFinsupp φ hφ c)) := by
  rw [kleinScalarSymmetryOp_eq_torusSymmetryOp, invKleinFourierFinsupp, LinearMap.comp_apply,
    EquivariantProjection.torusSymmetryOp_invFourierFinsupp, kleinDualScalarOpFinsupp]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  exact congrArg (fun x ↦ ⇑(EquivariantProjection.invFourierFinsupp x))
    (domLCongr_symm_cancel _ _).symm
/-- Kernel correspondence between `invKleinFourierFinsupp c` and `c`. -/
theorem invKleinFourierFinsupp_mem_ker_iff (hφ : ∀ g, φ g ^ 2 = 1)
    (c : ((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) →₀ ℂ) :
    ⇑(invKleinFourierFinsupp c) ∈ LinearMap.ker (kleinScalarSymmetryOp φ hφ) ↔
      c ∈ LinearMap.ker (kleinDualScalarOpFinsupp φ hφ) := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker, kleinScalarSymmetryOp_invKleinFourierFinsupp]
  refine ⟨fun h ↦ invKleinFourierFinsupp_injective (by rw [map_zero]; ext z; exact congr_fun h z),
    fun h ↦ by simp [h]⟩
/-- Every trigonometric polynomial `invKleinFourierFinsupp c` is $C^\infty$. -/
theorem contMDiff_invKleinFourierFinsupp (c : ((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) →₀ ℂ) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞
      (invKleinFourierFinsupp c) := by
  rw [← (isLocalDiffeomorph_euclidToTorus (k₁ := k₁) (k₂ := k₂) ∞).contMDiff_comp_iff
    euclidToTorus_surjective le_rfl, contMDiff_iff_contDiff]
  have hcomp : (⇑(invKleinFourierFinsupp c) ∘ (@euclidToTorus k₁ k₂)) =
      fun p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) ↦
        ∑ q ∈ c.support, c q * Complex.exp (2 * Real.pi * Complex.I * (∑ i, (q.1 i : ℂ) * p.1 i) +
          Real.pi * Complex.I * (∑ j, (q.2 j : ℂ) * p.2 j)) := by
    ext ⟨x, y⟩; rw [Function.comp_apply, invKleinFourierFinsupp_apply]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [mFourier_euclidToTorus]
  rw [hcomp]; refine ContDiff.sum fun q _ ↦ contDiff_const.mul (Complex.contDiff_exp.comp ?_)
  exact (contDiff_const.mul (ContDiff.sum fun i _ ↦ contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      contDiff_fst)))).add (contDiff_const.mul (ContDiff.sum fun j _ ↦ contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
      contDiff_snd))))
/-- Any `c ∈ ker (kleinDualScalarOpFinsupp φ hφ)` yields a `kleinTorusAction`-invariant map. -/
theorem invKleinFourierFinsupp_kleinTorusAction_of_mem_ker (hφ : ∀ g, φ g ^ 2 = 1)
    {c : ((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) →₀ ℂ}
    (hc : c ∈ LinearMap.ker (kleinDualScalarOpFinsupp φ hφ))
    (β : Multiplicative (Fin k₂ → ZMod 2)) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    invKleinFourierFinsupp c (kleinTorusAction φ hφ β z) = invKleinFourierFinsupp c z :=
  (mem_ker_kleinScalarSymmetryOp_iff φ hφ _).mp
    ((invKleinFourierFinsupp_mem_ker_iff φ hφ c).mpr hc) β z
/-- Smooth descent of an invariant trigonometric polynomial `invKleinFourierFinsupp c`. -/
theorem contMDiff_torusDescend_invKleinFourierFinsupp (hφ : ∀ g, φ g ^ 2 = 1)
    {c : ((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) →₀ ℂ}
    (hc : c ∈ LinearMap.ker (kleinDualScalarOpFinsupp φ hφ)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) 𝓘(ℝ, ℂ) ∞
      (torusDescend φ hφ (invKleinFourierFinsupp c)
        (invKleinFourierFinsupp_kleinTorusAction_of_mem_ker φ hφ hc)) :=
  (contMDiff_torusDescend_iff φ hφ _).mpr (contMDiff_invKleinFourierFinsupp c)
/-- Direct-sum decomposition of `((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) →₀ ℂ` into finite orbit blocks. -/
def kleinFinsuppEquivOrbitDirectSum (hφ : ∀ g, φ g ^ 2 = 1) :
    (((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) →₀ ℂ) ≃ₗ[ℂ]
      ⨁ O : EquivariantProjection.DualFreqOrbitQuot (kleinTorusMatrixHom φ hφ),
        Finsupp.supported ℂ ℂ (EquivariantProjection.orbitSet (kleinTorusMatrixHom φ hφ) O) :=
  (Finsupp.domLCongr (Equiv.sumArrowEquivProdArrow (Fin k₁) (Fin k₂) ℤ).symm).trans
    (EquivariantProjection.finsuppEquivOrbitDirectSum (kleinTorusMatrixHom φ hφ) ℂ)
/-- Direct-sum block decomposition of `kleinDualScalarOpFinsupp φ hφ`. -/
theorem kleinFinsuppEquivOrbitDirectSum_kleinDualScalarOpFinsupp (hφ : ∀ g, φ g ^ 2 = 1)
    (c : ((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) →₀ ℂ) :
    kleinFinsuppEquivOrbitDirectSum φ hφ (kleinDualScalarOpFinsupp φ hφ c) =
      DirectSum.lmap (fun O ↦ EquivariantProjection.dualSymmetryOpRestrict
          (kleinTorusMatrixHom φ hφ) kleinTorusHalfShift 1
          (EquivariantProjection.orbitSet_invariant (kleinTorusMatrixHom φ hφ) O))
        (kleinFinsuppEquivOrbitDirectSum φ hφ c) := by
  let e := Equiv.sumArrowEquivProdArrow (Fin k₁) (Fin k₂) ℤ
  let d := EquivariantProjection.dualSymmetryOpFinsupp (kleinTorusMatrixHom φ hφ)
    kleinTorusHalfShift 1 ((Finsupp.domLCongr (R := ℂ) (M := ℂ) e.symm) c)
  change EquivariantProjection.finsuppEquivOrbitDirectSum (kleinTorusMatrixHom φ hφ) ℂ
    ((Finsupp.domLCongr (R := ℂ) (M := ℂ) e.symm) ((Finsupp.domLCongr (R := ℂ) (M := ℂ) e) d)) = _
  rw [domLCongr_symm_cancel]
  exact EquivariantProjection.finsuppEquivOrbitDirectSum_dualSymmetryOpFinsupp
    (kleinTorusMatrixHom φ hφ) kleinTorusHalfShift 1
    ((Finsupp.domLCongr (R := ℂ) (M := ℂ) e.symm) c)
end GeneralScalarFourier

/-! ### Section 2: Standard Klein Bottle Scalar Fourier Basis -/
section StandardKleinBottle
/-- Canonical coordinate equivalence `((Fin 1 → ℤ) × (Fin 1 → ℤ)) ≃ (ℤ × ℤ)`. -/
def stdKleinFreqEquiv : ((Fin 1 → ℤ) × (Fin 1 → ℤ)) ≃ (ℤ × ℤ) :=
  ⟨fun p ↦ (p.1 0, p.2 0), fun q ↦ (fun _ ↦ q.1, fun _ ↦ q.2), fun _ ↦ Prod.ext
    (funext fun i ↦ by rw [Subsingleton.elim i 0]) (funext fun j ↦ by rw [Subsingleton.elim j 0]),
    fun _ ↦ rfl⟩
/-- Dual Fourier operator $\mathcal{L}^\star$ on `(ℤ × ℤ) → ℂ` for $\mathbb{K}(1, 1, (1))$. -/
def stdKleinDualScalarOp : ((ℤ × ℤ) → ℂ) →ₗ[ℂ] ((ℤ × ℤ) → ℂ) where
  toFun c q := kleinDualScalarOp (diagonalKleinTwist stdKleinMatrix)
    (diagonalKleinTwist_sq _) (c ∘ stdKleinFreqEquiv) (stdKleinFreqEquiv.symm q)
  map_add' c₁ c₂ := funext fun q ↦ congr_fun (map_add (kleinDualScalarOp _ _)
    (c₁ ∘ stdKleinFreqEquiv) (c₂ ∘ stdKleinFreqEquiv)) (stdKleinFreqEquiv.symm q)
  map_smul' α c := funext fun q ↦ congr_fun (map_smul (kleinDualScalarOp _ _) α
    (c ∘ stdKleinFreqEquiv)) (stdKleinFreqEquiv.symm q)
private theorem stdKleinDualScalarOp_def (c : (ℤ × ℤ) → ℂ) : stdKleinDualScalarOp c = fun q ↦
    kleinDualScalarOp (diagonalKleinTwist stdKleinMatrix) (diagonalKleinTwist_sq _)
      (c ∘ stdKleinFreqEquiv) (stdKleinFreqEquiv.symm q) := by rfl
/-- Closed-form two-term formula for `stdKleinDualScalarOp`. -/
@[simp, grind =] theorem stdKleinDualScalarOp_apply_eq (c : (ℤ × ℤ) → ℂ) (lam zeta : ℤ) :
    stdKleinDualScalarOp c (lam, zeta) =
      (2 : ℂ)⁻¹ * (c (lam, zeta) - (-1 : ℂ) ^ zeta * c (-lam, zeta)) := by
  rw [stdKleinDualScalarOp_def]; dsimp only [stdKleinFreqEquiv, Equiv.coe_fn_symm_mk]
  rw [kleinDualScalarOp_apply, pow_one]
  let eβ : Fin 2 ≃ Multiplicative (Fin 1 → ZMod 2) :=
    { toFun := fun u ↦ Multiplicative.ofAdd fun _ ↦ (u.val : ZMod 2)
      invFun := fun β ↦ ⟨(Multiplicative.toAdd β 0).val, (Multiplicative.toAdd β 0).val_lt⟩
      left_inv := fun u ↦ by fin_cases u <;> rfl
      right_inv := fun β ↦ by ext i; rw [Subsingleton.elim i 0]; simp }
  rw [← Equiv.sum_comp eβ, Fin.sum_univ_two]
  have h0 : ((modTwoKleinTwist (diagonalKleinTwist stdKleinMatrix)
      (diagonalKleinTwist_sq stdKleinMatrix) (eβ 0)).1ᵀ.mulVec (fun _ : Fin 1 ↦ lam)) 0 = lam := by
    rw [show eβ 0 = 1 by ext i; simp [eβ], map_one]; simp
  have h1 : ((modTwoKleinTwist (diagonalKleinTwist stdKleinMatrix)
      (diagonalKleinTwist_sq stdKleinMatrix) (eβ 1)).1ᵀ.mulVec (fun _ : Fin 1 ↦ lam)) 0 = -lam := by
    rw [← diagModTwoKleinTwist_def, val_diagModTwoKleinTwist]
    simp [eβ, Matrix.mulVec, dotProduct, ZMod.val_one]
  simp only [Fin.sum_univ_one, Function.comp_apply, Equiv.coe_fn_mk, h0, h1,
    show (Multiplicative.toAdd (eβ 0) 0).val = 0 from rfl,
    show (Multiplicative.toAdd (eβ 1) 0).val = 1 from rfl,
    Nat.cast_zero, mul_zero, zpow_zero, one_mul, Nat.cast_one, mul_one]; ring
/-- Parity characterization of `ker stdKleinDualScalarOp`. -/
theorem mem_ker_stdKleinDualScalarOp_iff (c : (ℤ × ℤ) → ℂ) :
    c ∈ LinearMap.ker stdKleinDualScalarOp ↔ ∀ lam zeta : ℤ,
      (Even zeta → c (lam, zeta) = c (-lam, zeta)) ∧
        (Odd zeta → c (lam, zeta) = -c (-lam, zeta)) := by
  rw [LinearMap.mem_ker, funext_iff]; simp only [Prod.forall, Pi.zero_apply,
    stdKleinDualScalarOp_apply_eq, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or,
    sub_eq_zero]; refine forall₂_congr fun lam zeta ↦ ?_
  rcases Int.even_or_odd zeta with hev | hodd
  · simp [hev, Int.not_odd_iff_even.mpr hev, hev.neg_one_zpow]
  · simp [hodd, Int.not_even_iff_odd.mpr hodd, hodd.neg_one_zpow]
/-- Finitely supported dual Fourier operator on `(ℤ × ℤ) →₀ ℂ` for the standard Klein bottle. -/
def stdKleinDualScalarOpFinsupp : ((ℤ × ℤ) →₀ ℂ) →ₗ[ℂ] ((ℤ × ℤ) →₀ ℂ) :=
  (Finsupp.domLCongr stdKleinFreqEquiv).toLinearMap.comp ((kleinDualScalarOpFinsupp
    (diagonalKleinTwist stdKleinMatrix) (diagonalKleinTwist_sq _)).comp
      (Finsupp.domLCongr stdKleinFreqEquiv.symm).toLinearMap)
/-- Pointwise agreement of `stdKleinDualScalarOpFinsupp` with `stdKleinDualScalarOp`. -/
@[simp, grind =] theorem stdKleinDualScalarOpFinsupp_apply (c : (ℤ × ℤ) →₀ ℂ) (q : ℤ × ℤ) :
    stdKleinDualScalarOpFinsupp c q = stdKleinDualScalarOp c q := by
  rw [stdKleinDualScalarOpFinsupp, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, domLCongr_eval stdKleinFreqEquiv,
    kleinDualScalarOpFinsupp_apply, stdKleinDualScalarOp_def]
  have hfun : ⇑((Finsupp.domLCongr (R := ℂ) (M := ℂ) stdKleinFreqEquiv.symm) c) =
      ⇑c ∘ stdKleinFreqEquiv := by ext p; rw [Function.comp_apply, domLCongr_eval, Equiv.symm_symm]
  dsimp only; rw [hfun]
/-- Parity characterization of `ker stdKleinDualScalarOpFinsupp`. -/
theorem mem_ker_stdKleinDualScalarOpFinsupp_iff (c : (ℤ × ℤ) →₀ ℂ) :
    c ∈ LinearMap.ker stdKleinDualScalarOpFinsupp ↔ ∀ lam zeta : ℤ,
      (Even zeta → c (lam, zeta) = c (-lam, zeta)) ∧
        (Odd zeta → c (lam, zeta) = -c (-lam, zeta)) := by
  rw [← mem_ker_stdKleinDualScalarOp_iff, LinearMap.mem_ker, LinearMap.mem_ker]
  exact ⟨fun h ↦ funext fun q ↦ by rw [← stdKleinDualScalarOpFinsupp_apply, h]; rfl,
    fun h ↦ Finsupp.ext fun q ↦ by rw [stdKleinDualScalarOpFinsupp_apply]; exact congr_fun h q⟩
/-- Indicator mode generators $1_{(\lambda, \zeta)} \pm 1_{(-\lambda, \zeta)}$ on `(ℤ × ℤ) →₀ ℂ`. -/
def stdKleinCoeffGen (lam : ℕ) (zeta : ℤ) : (ℤ × ℤ) →₀ ℂ :=
  if Even zeta then Finsupp.single ((lam : ℤ), zeta) 1 + Finsupp.single (-(lam : ℤ), zeta) 1
  else Finsupp.single ((lam : ℤ), zeta) 1 - Finsupp.single (-(lam : ℤ), zeta) 1
private lemma single_neg_fst_eval (a b l z : ℤ) :
    (Finsupp.single (a, b) (1 : ℂ)) (-l, z) = (Finsupp.single (-a, b) (1 : ℂ)) (l, z) := by
  by_cases h : l = -a ∧ z = b; · rcases h with ⟨rfl, rfl⟩; simp
  · rw [Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne] <;> grind
/-- Every generator `stdKleinCoeffGen lam zeta` belongs to `ker stdKleinDualScalarOpFinsupp`. -/
theorem stdKleinCoeffGen_mem_ker (lam : ℕ) (zeta : ℤ) :
    stdKleinCoeffGen lam zeta ∈ LinearMap.ker stdKleinDualScalarOpFinsupp := by
  rw [mem_ker_stdKleinDualScalarOpFinsupp_iff]; intro l z
  have h1 := single_neg_fst_eval (lam : ℤ) zeta l z
  have h2 : (Finsupp.single (-(lam : ℤ), zeta) (1 : ℂ)) (-l, z) =
      (Finsupp.single ((lam : ℤ), zeta) (1 : ℂ)) (l, z) := by
    simpa [neg_neg] using single_neg_fst_eval (-(lam : ℤ)) zeta l z
  have hne_z : z ≠ zeta → ∀ m : ℤ, stdKleinCoeffGen lam zeta (m, z) = 0 := fun hne m ↦ by
    have ha : (m, z) ≠ ((lam : ℤ), zeta) := fun h ↦ hne (congrArg Prod.snd h)
    have hb : (m, z) ≠ (-(lam : ℤ), zeta) := fun h ↦ hne (congrArg Prod.snd h)
    rw [stdKleinCoeffGen]; split_ifs <;> simp [Finsupp.single_eq_of_ne ha,
      Finsupp.single_eq_of_ne hb]
  constructor <;> intro hz <;> by_cases hz' : z = zeta
  · subst hz'; simp [stdKleinCoeffGen, hz, h1, h2, add_comm]
  · rw [hne_z hz' l, hne_z hz' (-l)]
  · subst hz'; simp only [stdKleinCoeffGen, Int.not_even_iff_odd.mpr hz, ↓reduceIte,
      Finsupp.sub_apply, h1, h2]; ring
  · rw [hne_z hz' l, hne_z hz' (-l), neg_zero]
private lemma stdKleinCoeffGen_zero_of_odd {zeta : ℤ} (hzeta : Odd zeta) :
    stdKleinCoeffGen 0 zeta = 0 := by simp [stdKleinCoeffGen, Int.not_even_iff_odd.mpr hzeta]
/-- Concrete boundary vanishing witness: `stdKleinCoeffGen 0 1 = 0`. -/
@[simp, grind =] theorem stdKleinCoeffGen_zero_one : stdKleinCoeffGen 0 1 = 0 :=
  stdKleinCoeffGen_zero_of_odd odd_one
/-- The unpruned `ℕ × ℤ`-indexed family `stdKleinCoeffGen` is not linearly independent over `ℂ`. -/
theorem not_linearIndependent_stdKleinCoeffGen :
    ¬ LinearIndependent ℂ (fun p : ℕ × ℤ ↦ stdKleinCoeffGen p.1 p.2) := fun hli ↦
  hli.ne_zero (0, 1) stdKleinCoeffGen_zero_one
private lemma avg_single_eq_smul_stdKleinCoeffGen (l z : ℤ) :
    Finsupp.single (l, z) (1 : ℂ) + (-1 : ℂ) ^ z • Finsupp.single (-l, z) (1 : ℂ) =
      (if Even z ∨ 0 ≤ l then (1 : ℂ) else -1) • stdKleinCoeffGen l.natAbs z := by
  rcases Int.even_or_odd z with hev | hodd
  · simp only [hev, true_or, ↓reduceIte, one_smul, hev.neg_one_zpow, stdKleinCoeffGen]
    rcases Int.natAbs_eq l with hl | hl; · conv_lhs => rw [hl]
    · conv_lhs => rw [hl, neg_neg]; exact add_comm _ _
  · simp only [Int.not_even_iff_odd.mpr hodd, false_or, hodd.neg_one_zpow, neg_one_smul,
      ← sub_eq_add_neg, stdKleinCoeffGen, ↓reduceIte]
    by_cases hl0 : 0 ≤ l; · simp only [hl0, ↓reduceIte, one_smul, Int.ofNat_natAbs_of_nonneg hl0]
    · simp [hl0, Int.ofNat_natAbs_of_nonpos (not_le.mp hl0).le, sub_eq_add_neg, add_comm]
/-- The `ℂ`-span of `stdKleinCoeffGen` equals `LinearMap.ker stdKleinDualScalarOpFinsupp`. -/
theorem span_range_stdKleinCoeffGen :
    Submodule.span ℂ (Set.range fun p : ℕ × ℤ ↦ stdKleinCoeffGen p.1 p.2) =
      LinearMap.ker stdKleinDualScalarOpFinsupp := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨⟨lam, zeta⟩, h⟩ ↦
    h ▸ stdKleinCoeffGen_mem_ker lam zeta) fun c hc ↦ ?_
  have hker := (mem_ker_stdKleinDualScalarOpFinsupp_iff c).mp hc
  have hdecomp : (2 : ℂ) • c = ∑ p ∈ c.support, c p •
      (Finsupp.single p (1 : ℂ) + (-1 : ℂ) ^ p.2 • Finsupp.single (-p.1, p.2) (1 : ℂ)) := by
    ext ⟨l, z⟩; rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, finsupp_sum_apply]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib]
    have hs1 : ∑ p ∈ c.support, c p * (Finsupp.single p (1 : ℂ)) (l, z) = c (l, z) := by
      simp only [Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      split_ifs with hm <;> simp_all
    have hs2 : ∑ p ∈ c.support,
        c p * ((-1 : ℂ) ^ p.2 * (Finsupp.single (-p.1, p.2) (1 : ℂ)) (l, z)) =
        (-1 : ℂ) ^ z * c (-l, z) := by
      have hp : ∀ p : ℤ × ℤ, (Finsupp.single (-p.1, p.2) (1 : ℂ)) (l, z) =
          if p = (-l, z) then 1 else 0 := fun ⟨p₁, p₂⟩ ↦ by
        rw [Finsupp.single_apply]; split_ifs <;> grind
      simp only [hp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      split_ifs with hm <;> simp_all [mul_comm]
    rw [hs1, hs2]; rcases Int.even_or_odd z with hev | hodd
    · rw [hev.neg_one_zpow, one_mul, ← (hker l z).1 hev]; ring
    · rw [hodd.neg_one_zpow, ← neg_eq_neg_one_mul, ← (hker l z).2 hodd]; ring
  rw [show c = (2 : ℂ)⁻¹ • ((2 : ℂ) • c) by rw [inv_smul_smul₀ (by norm_num)], hdecomp]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ ?_)
  rw [← Prod.eta p, avg_single_eq_smul_stdKleinCoeffGen]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(p.1.natAbs, p.2), rfl⟩)
/-- Non-vanishing index set `{p : ℕ × ℤ // Even p.2 ∨ 0 < p.1}` for the standard Klein bottle. -/
abbrev StdKleinModeIdx : Type := {p : ℕ × ℤ // Even p.2 ∨ 0 < p.1}
private lemma stdKleinCoeffGen_eval_diag (idx : StdKleinModeIdx) :
    stdKleinCoeffGen idx.1.1 idx.1.2 ((idx.1.1 : ℤ), idx.1.2) ≠ 0 := by
  rcases idx with ⟨⟨lam, zeta⟩, hcond⟩; dsimp only; by_cases hlam : lam = 0
  · subst hlam; simp only [stdKleinCoeffGen, hcond.resolve_right (lt_irrefl 0), ↓reduceIte,
      Nat.cast_zero, neg_zero, Finsupp.add_apply, Finsupp.single_eq_same]; norm_num
  · have hne : ((lam : ℤ), zeta) ≠ (-(lam : ℤ), zeta) := fun h ↦ by
      have := congrArg Prod.fst h; omega
    rw [stdKleinCoeffGen]; split_ifs <;> simp [Finsupp.single_eq_of_ne hne]
private lemma stdKleinCoeffGen_eval_offDiag {idx idx' : StdKleinModeIdx} (hne : idx' ≠ idx) :
    stdKleinCoeffGen idx'.1.1 idx'.1.2 ((idx.1.1 : ℤ), idx.1.2) = 0 := by
  rcases idx with ⟨⟨lam, zeta⟩, _⟩; rcases idx' with ⟨⟨lam', zeta'⟩, _⟩
  have hpair : (lam', zeta') ≠ (lam, zeta) := fun h ↦ hne (Subtype.ext h); dsimp only
  have hne1 : ((lam : ℤ), zeta) ≠ ((lam' : ℤ), zeta') := fun h ↦
    hpair (Prod.ext (Int.ofNat.inj (congrArg Prod.fst h).symm) (congrArg Prod.snd h).symm)
  have hne2 : ((lam : ℤ), zeta) ≠ (-(lam' : ℤ), zeta') := fun h ↦ by
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    have hl0 : lam = 0 ∧ lam' = 0 := by omega
    exact hpair (Prod.ext (hl0.2.trans hl0.1.symm) h2.symm)
  rw [stdKleinCoeffGen]; split_ifs <;> simp [Finsupp.single_eq_of_ne hne1,
    Finsupp.single_eq_of_ne hne2]
private lemma linearIndependent_stdKleinCoeffGen_idx :
    LinearIndependent ℂ (fun idx : StdKleinModeIdx ↦
      (⟨stdKleinCoeffGen idx.1.1 idx.1.2, stdKleinCoeffGen_mem_ker idx.1.1 idx.1.2⟩ :
        LinearMap.ker stdKleinDualScalarOpFinsupp)) := by
  refine LinearIndependent.of_comp (LinearMap.ker stdKleinDualScalarOpFinsupp).subtype ?_
  rw [linearIndependent_iff']; intro s g hsum idx hidx
  have heval := congrArg (fun f : (ℤ × ℤ) →₀ ℂ ↦ f ((idx.1.1 : ℤ), idx.1.2)) hsum
  rw [Finsupp.coe_zero, Pi.zero_apply, finsupp_sum_apply, Finset.sum_eq_single idx
    (fun idx' _ hne ↦ by simp [stdKleinCoeffGen_eval_offDiag hne])
    (fun hnot ↦ (hnot hidx).elim)] at heval
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero] at heval
  exact heval.resolve_right (stdKleinCoeffGen_eval_diag idx)
/-- Explicit `ℂ`-basis of `LinearMap.ker stdKleinDualScalarOpFinsupp` over `StdKleinModeIdx`. -/
def stdKleinCoeffBasis :
    Module.Basis StdKleinModeIdx ℂ (LinearMap.ker stdKleinDualScalarOpFinsupp) :=
  Module.Basis.mk linearIndependent_stdKleinCoeffGen_idx <| by
    rintro ⟨c, hc_mem⟩ -
    have hc_span := span_range_stdKleinCoeffGen.symm ▸ hc_mem
    have hspan_le : Submodule.span ℂ (Set.range fun p : ℕ × ℤ ↦ stdKleinCoeffGen p.1 p.2) ≤
        Submodule.map (LinearMap.ker stdKleinDualScalarOpFinsupp).subtype
          (Submodule.span ℂ (Set.range fun idx : StdKleinModeIdx ↦
            (⟨stdKleinCoeffGen idx.1.1 idx.1.2, stdKleinCoeffGen_mem_ker idx.1.1 idx.1.2⟩ :
              LinearMap.ker stdKleinDualScalarOpFinsupp))) := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨⟨lam, zeta⟩, rfl⟩; dsimp only
      by_cases hcond : Even zeta ∨ 0 < lam
      · exact ⟨⟨stdKleinCoeffGen lam zeta, stdKleinCoeffGen_mem_ker lam zeta⟩,
          Submodule.subset_span ⟨⟨(lam, zeta), hcond⟩, rfl⟩, rfl⟩
      · push Not at hcond; obtain ⟨hnot_ev, hlam0⟩ := hcond
        rw [Nat.le_zero.mp hlam0, stdKleinCoeffGen_zero_of_odd hnot_ev]
        exact Submodule.zero_mem _
    obtain ⟨u, hu, hval⟩ := hspan_le hc_span
    have hsub : u = ⟨c, hc_mem⟩ := Subtype.ext hval; exact hsub ▸ hu
/-- Evaluates `stdKleinCoeffBasis` on an index `idx : StdKleinModeIdx`. -/
@[simp, grind =] theorem coe_stdKleinCoeffBasis (idx : StdKleinModeIdx) :
    (stdKleinCoeffBasis idx : (ℤ × ℤ) →₀ ℂ) = stdKleinCoeffGen idx.1.1 idx.1.2 := by
  rw [stdKleinCoeffBasis, Module.Basis.coe_mk]
/-- Inverse Fourier transform on `(ℤ × ℤ) →₀ ℂ` for the standard Klein bottle. -/
def stdKleinInvFourier : ((ℤ × ℤ) →₀ ℂ) →ₗ[ℂ] C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ) :=
  invKleinFourierFinsupp.comp (Finsupp.domLCongr stdKleinFreqEquiv.symm).toLinearMap
/-- `stdKleinInvFourier` is injective. -/
theorem stdKleinInvFourier_injective : Function.Injective stdKleinInvFourier :=
  invKleinFourierFinsupp_injective.comp (Finsupp.domLCongr stdKleinFreqEquiv.symm).injective
/-- Evaluates `stdKleinInvFourier` on a single frequency mode `(lam, zeta)`. -/
@[simp, grind =] theorem stdKleinInvFourier_single (lam zeta : ℤ) (v : ℂ)
    (z : UnitAddTorus (Fin 1 ⊕ Fin 1)) :
    stdKleinInvFourier (Finsupp.single (lam, zeta) v) z =
      UnitAddTorus.mFourier (Sum.elim (fun _ ↦ lam) (fun _ ↦ zeta)) z * v := by
  rw [stdKleinInvFourier, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.domLCongr_single]; dsimp only [stdKleinFreqEquiv, Equiv.coe_fn_symm_mk]
  rw [invKleinFourierFinsupp_single, mul_comm]
/-- Trigonometric mode generator on `UnitAddTorus (Fin 1 ⊕ Fin 1)` for the standard Klein bottle. -/
def stdKleinTrigGen (lam : ℕ) (zeta : ℤ) : C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ) :=
  if Even zeta then (2 : ℂ)⁻¹ • stdKleinInvFourier (stdKleinCoeffGen lam zeta)
  else (2 * Complex.I)⁻¹ • stdKleinInvFourier (stdKleinCoeffGen lam zeta)
/-- Exact inverse Fourier relation for even $\zeta$. -/
theorem stdKleinInvFourier_stdKleinCoeffGen_of_even (lam : ℕ) {zeta : ℤ} (hzeta : Even zeta) :
    stdKleinInvFourier (stdKleinCoeffGen lam zeta) = (2 : ℂ) • stdKleinTrigGen lam zeta := by
  simp [stdKleinTrigGen, hzeta]
/-- Exact inverse Fourier relation for odd $\zeta$. -/
theorem stdKleinInvFourier_stdKleinCoeffGen_of_odd (lam : ℕ) {zeta : ℤ} (hzeta : Odd zeta) :
    stdKleinInvFourier (stdKleinCoeffGen lam zeta) =
      (2 * Complex.I) • stdKleinTrigGen lam zeta := by
  simp only [stdKleinTrigGen, Int.not_even_iff_odd.mpr hzeta, ↓reduceIte]
  rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul]
/-- Euclidean pullback formula for `stdKleinTrigGen`. -/
@[simp, grind =] theorem stdKleinTrigGen_euclidToTorus (lam : ℕ) (zeta : ℤ)
    (x y : EuclideanSpace ℝ (Fin 1)) : stdKleinTrigGen lam zeta (euclidToTorus (x, y)) =
      if Even zeta then
        Complex.cos (2 * Real.pi * lam * x 0) * Complex.exp (Real.pi * Complex.I * zeta * y 0)
      else
        Complex.sin (2 * Real.pi * lam * x 0) * Complex.exp (Real.pi * Complex.I * zeta * y 0) := by
  have hsingle : ∀ l : ℤ, stdKleinInvFourier (Finsupp.single (l, zeta) 1) (euclidToTorus (x, y)) =
      Complex.exp ((2 * Real.pi * l * x 0) * Complex.I) *
        Complex.exp (Real.pi * Complex.I * zeta * y 0) := fun l ↦ by
    have hdom : (Finsupp.domLCongr (R := ℂ) (M := ℂ) stdKleinFreqEquiv.symm)
        (Finsupp.single (l, zeta) 1) = Finsupp.single (fun _ ↦ l, fun _ ↦ zeta) 1 := by
      rw [Finsupp.domLCongr_single]; rfl
    rw [stdKleinInvFourier, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hdom,
      invKleinFourierFinsupp_single, one_mul, mFourier_euclidToTorus, Complex.exp_add]
    simp only [Fin.sum_univ_one]; congr 2 <;> ring
  have hneg : 2 * (Real.pi : ℂ) * -(lam : ℂ) * (x 0 : ℂ) * Complex.I =
      -((2 * (Real.pi : ℂ) * (lam : ℂ) * (x 0 : ℂ)) * Complex.I) := by ring
  by_cases hev : Even zeta
  · simp only [stdKleinTrigGen, stdKleinCoeffGen, hev, ↓reduceIte, map_add,
      ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul, hsingle, Int.cast_natCast,
      Int.cast_neg, hneg, ← add_mul, exp_add_neg_eq_two_mul_cos]; ring
  · simp only [stdKleinTrigGen, stdKleinCoeffGen, hev, ↓reduceIte, map_sub,
      ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul, hsingle, Int.cast_natCast,
      Int.cast_neg, hneg, ← sub_mul, exp_sub_neg_eq_two_I_mul_sin]
    rw [mul_assoc (2 * Complex.I), inv_two_I_mul_two_I_mul]
/-- Submodule of `kleinTorusAction`-invariant trigonometric polynomials for the standard bottle. -/
def stdKleinInvariantTrigSubmodule : Submodule ℂ C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ) :=
  (LinearMap.ker stdKleinDualScalarOpFinsupp).map stdKleinInvFourier
/-- Characterization of `stdKleinInvariantTrigSubmodule` via `stdKleinInvFourier` and `ker 𝓛`. -/
theorem mem_stdKleinInvariantTrigSubmodule_iff (h : C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ)) :
    h ∈ stdKleinInvariantTrigSubmodule ↔ h ∈ LinearMap.range stdKleinInvFourier ∧
      ⇑h ∈ LinearMap.ker (kleinScalarSymmetryOp (diagonalKleinTwist stdKleinMatrix)
        (diagonalKleinTwist_sq stdKleinMatrix)) := by
  rw [stdKleinInvariantTrigSubmodule, Submodule.mem_map]; constructor
  · rintro ⟨c, hc, rfl⟩; refine ⟨⟨c, rfl⟩, ?_⟩
    rw [stdKleinInvFourier, LinearMap.comp_apply, invKleinFourierFinsupp_mem_ker_iff]
    apply (Finsupp.domLCongr (R := ℂ) (M := ℂ) stdKleinFreqEquiv).injective
    simpa [stdKleinDualScalarOpFinsupp] using LinearMap.mem_ker.mp hc
  · rintro ⟨⟨c, rfl⟩, hker⟩; refine ⟨c, LinearMap.mem_ker.mpr ?_, rfl⟩
    rw [stdKleinInvFourier, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      invKleinFourierFinsupp_mem_ker_iff, LinearMap.mem_ker] at hker
    rw [stdKleinDualScalarOpFinsupp, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, hker, map_zero]
/-- Literal span identity `span {stdKleinTrigGen λ ζ} = stdKleinInvariantTrigSubmodule`. -/
theorem span_range_stdKleinTrigGen :
    Submodule.span ℂ (Set.range fun p : ℕ × ℤ ↦ stdKleinTrigGen p.1 p.2) =
      stdKleinInvariantTrigSubmodule := by
  rw [stdKleinInvariantTrigSubmodule, ← span_range_stdKleinCoeffGen, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨⟨lam, zeta⟩, rfl⟩; dsimp only [stdKleinTrigGen]; split_ifs <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨(lam, zeta), rfl⟩, rfl⟩)
  · rintro _ ⟨_, ⟨⟨lam, zeta⟩, rfl⟩, rfl⟩; rcases Int.even_or_odd zeta with hev | hodd
    · rw [stdKleinInvFourier_stdKleinCoeffGen_of_even lam hev]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(lam, zeta), rfl⟩)
    · rw [stdKleinInvFourier_stdKleinCoeffGen_of_odd lam hodd]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(lam, zeta), rfl⟩)
private def stdKleinTrigScale (idx : StdKleinModeIdx) : ℂˣ :=
  if Even idx.1.2 then Units.mk0 (2 : ℂ)⁻¹ (inv_ne_zero two_ne_zero)
  else Units.mk0 (2 * Complex.I)⁻¹ (inv_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero))
/-- Explicit `ℂ`-basis of `stdKleinInvariantTrigSubmodule` indexed by `StdKleinModeIdx`. -/
def stdKleinTrigBasis : Module.Basis StdKleinModeIdx ℂ stdKleinInvariantTrigSubmodule :=
  (stdKleinCoeffBasis.map (Submodule.equivMapOfInjective stdKleinInvFourier
    stdKleinInvFourier_injective (LinearMap.ker stdKleinDualScalarOpFinsupp))).unitsSMul
    stdKleinTrigScale
/-- Evaluates `stdKleinTrigBasis` at `idx : StdKleinModeIdx`. -/
@[simp, grind =] theorem coe_stdKleinTrigBasis (idx : StdKleinModeIdx) :
    (stdKleinTrigBasis idx : C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ)) =
      stdKleinTrigGen idx.1.1 idx.1.2 := by
  unfold stdKleinInvariantTrigSubmodule stdKleinTrigBasis
  rw [Module.Basis.unitsSMul_apply, Units.smul_def, Submodule.coe_smul, Module.Basis.map_apply]
  change (stdKleinTrigScale idx : ℂ) • stdKleinInvFourier (stdKleinCoeffBasis idx) = _
  rw [coe_stdKleinCoeffBasis, stdKleinTrigScale, stdKleinTrigGen]; split_ifs <;> rfl
/-- Direct Euclidean coordinate deck invariance of `stdKleinTrigGen lam zeta`. -/
theorem stdKleinTrigGen_deck_invariant (lam : ℕ) (zeta : ℤ) (a b : Fin 1 → ℤ)
    (x y : EuclideanSpace ℝ (Fin 1)) : stdKleinTrigGen lam zeta (euclidToTorus
      (glIntAction (diagonalKleinTwist stdKleinMatrix (Multiplicative.ofAdd b)) x + intVec a,
        y + intVec b)) = stdKleinTrigGen lam zeta (euclidToTorus (x, y)) := by
  rw [euclidToTorus_add_intVec_left, ← kleinTorusAction_ofAdd_euclidToTorus
    (diagonalKleinTwist stdKleinMatrix) (diagonalKleinTwist_sq stdKleinMatrix)]
  have hmem : stdKleinTrigGen lam zeta ∈ stdKleinInvariantTrigSubmodule := by
    rw [← span_range_stdKleinTrigGen]; exact Submodule.subset_span ⟨(lam, zeta), rfl⟩
  exact (mem_ker_kleinScalarSymmetryOp_iff _ _ _).mp
    ((mem_stdKleinInvariantTrigSubmodule_iff _).mp hmem).2 _ _
end StandardKleinBottle

/-! ### Section 3: Example A.2 — Transpose and Flip ($k_1 = k_2 = 2$) -/
section TransposeAndFlip
/-- Scalar involution $-I_2 \in \mathrm{GL}(2, \mathbb{Z})$. -/
def negOneGL2 : Matrix.GeneralLinearGroup (Fin 2) ℤ := Units.mkOfMulEqOne (-1) (-1) (by simp)
private def transposeFlipGen : Fin 2 → Matrix.GeneralLinearGroup (Fin 2) ℤ
  | 0 => negOneGL2 | 1 => swapGL2
private lemma transposeFlipGen_comm :
    Pairwise fun i j ↦ Commute (transposeFlipGen i) (transposeFlipGen j) := by
  intro i j hij; fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | (apply Units.ext; simp [transposeFlipGen, negOneGL2])
private lemma negOneGL2_sq : negOneGL2 ^ 2 = 1 := by apply Units.ext; simp [negOneGL2, sq]
/-- Twist homomorphism $\varphi(n_0, n_1) = (-1)^{n_0} \mathrm{swap}^{n_1}$. -/
def transposeFlipTwist : Multiplicative (Fin 2 → ℤ) →* Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  kleinTwistOfCommuting transposeFlipGen transposeFlipGen_comm
/-- Product formula for `transposeFlipTwist` on `Multiplicative.ofAdd n`. -/
theorem transposeFlipTwist_ofAdd (n : Fin 2 → ℤ) :
    transposeFlipTwist (Multiplicative.ofAdd n) = negOneGL2 ^ (n 0) * swapGL2 ^ (n 1) := by
  rw [transposeFlipTwist, kleinTwistOfCommuting_ofAdd, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_zero, List.prod_cons, List.prod_cons, List.prod_nil, mul_one]; rfl
/-- Explicit matrix evaluation $\varphi(n_0, n_1) = (-1)^{n_0} \mathrm{swap}^{n_1}$. -/
theorem val_transposeFlipTwist_ofAdd (n : Fin 2 → ℤ) :
    (transposeFlipTwist (Multiplicative.ofAdd n)).1 =
      (((-1 : ℤˣ) ^ (n 0) : ℤˣ) : ℤ) • (swapGL2 ^ (n 1)).1 := by
  rw [transposeFlipTwist_ofAdd, Units.val_mul]
  have hunit : negOneGL2 = Units.map (Int.castRingHom _).toMonoidHom (-1 : ℤˣ) := by
    apply Units.ext; simp [negOneGL2]
  have hneg : (negOneGL2 ^ (n 0)).1 = (((-1 : ℤˣ) ^ (n 0) : ℤˣ) : ℤ) • 1 := by
    rw [hunit, ← map_zpow, Units.coe_map]
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (n 0)) with h | h <;> simp [h]
  rw [hneg, smul_mul_assoc, one_mul]
/-- Every element in the image of `transposeFlipTwist` is an involution. -/
@[simp, grind =] theorem transposeFlipTwist_sq (g : Multiplicative (Fin 2 → ℤ)) :
    transposeFlipTwist g ^ 2 = 1 := by
  obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective g; rw [transposeFlipTwist_ofAdd]
  have hcomm : Commute (negOneGL2 ^ (n 0)) (swapGL2 ^ (n 1)) :=
    (transposeFlipGen_comm (by decide : (0 : Fin 2) ≠ 1)).zpow_zpow _ _
  rw [hcomm.mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm (n 0), zpow_mul, zpow_natCast,
    negOneGL2_sq, one_zpow, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm (n 1),
    zpow_mul, zpow_natCast, swapGL2_sq, one_zpow]
/-- The image of `transposeFlipTwist` contains non-diagonal matrices such as `swapGL2`. -/
theorem not_isDiag_transposeFlipTwist :
    ¬ Matrix.IsDiag (transposeFlipTwist (Multiplicative.ofAdd ![0, 1])).1 := by
  rw [show transposeFlipTwist (Multiplicative.ofAdd ![0, 1]) = swapGL2 by
    rw [transposeFlipTwist_ofAdd]; simp]; exact not_isDiag_swapGL2
/-- Dual $(\mathbb{Z}/2\mathbb{Z})^2$-action $\beta \cdot \lambda = \varphi(\beta)^T \lambda$. -/
def transposeFlipDualAction (β : Multiplicative (Fin 2 → ZMod 2)) (lam : Fin 2 → ℤ) : Fin 2 → ℤ :=
  (modTwoKleinTwist transposeFlipTwist transposeFlipTwist_sq β).1ᵀ.mulVec lam
/-- Explicit formula $\beta \cdot \lambda = (-1)^{\beta_0} \mathrm{swap}^{\beta_1} \lambda$. -/
theorem transposeFlipDualAction_eq (b : Fin 2 → ZMod 2) (lam : Fin 2 → ℤ) :
    transposeFlipDualAction (Multiplicative.ofAdd b) lam =
      (-1 : ℤ) ^ (b 0).val • ((swapGL2 ^ (b 1).val).1.mulVec lam) := by
  have hswapT : ∀ m : ℕ, (swapGL2 ^ m).1ᵀ = (swapGL2 ^ m).1 := fun m ↦ by
    induction m with | zero => simp | succ m ih =>
      have h1 : swapGL2.1ᵀ = swapGL2.1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [pow_succ, Units.val_mul, Matrix.transpose_mul, ih, h1, ← Units.val_mul, ← pow_succ',
        pow_succ, Units.val_mul]
  have hz : ((((-1 : ℤˣ) ^ (b 0).val : ℤˣ) : ℤ)) = (-1 : ℤ) ^ (b 0).val := by
    rcases zmod_two_cases (b 0) with h0 | h0 <;> simp [h0, ZMod.val_one]
  rw [transposeFlipDualAction, modTwoKleinTwist_def, toAdd_ofAdd, val_transposeFlipTwist_ofAdd]
  simp only [Matrix.transpose_smul, hswapT, zpow_natCast, Matrix.smul_mulVec, hz]
/-- Ordered enumeration of the $9$ frequencies in $\{-1, 0, 1\}^2$. -/
def transposeFlipVec : Fin 9 → (Fin 2 → ℤ)
  | 0 => ![0, 0] | 1 => ![-1, -1] | 2 => ![1, 1] | 3 => ![-1, 1] | 4 => ![1, -1]
  | 5 => ![-1, 0] | 6 => ![0, -1] | 7 => ![0, 1] | 8 => ![1, 0]
private lemma transposeFlipVec_mem (j : Fin 9) (i : Fin 2) :
    transposeFlipVec j i ∈ ({-1, 0, 1} : Finset ℤ) := by fin_cases j <;> fin_cases i <;> decide
private def transposeFlipIdx (lam : Fin 2 → ℤ) : Fin 9 :=
  if lam 0 = 0 ∧ lam 1 = 0 then 0 else if lam 0 = -1 ∧ lam 1 = -1 then 1
  else if lam 0 = 1 ∧ lam 1 = 1 then 2 else if lam 0 = -1 ∧ lam 1 = 1 then 3
  else if lam 0 = 1 ∧ lam 1 = -1 then 4 else if lam 0 = -1 ∧ lam 1 = 0 then 5
  else if lam 0 = 0 ∧ lam 1 = -1 then 6 else if lam 0 = 0 ∧ lam 1 = 1 then 7 else 8
private lemma transposeFlipVec_idx {lam : Fin 2 → ℤ} (hlam : ∀ i, lam i ∈ ({-1, 0, 1} : Finset ℤ)) :
    transposeFlipVec (transposeFlipIdx lam) = lam := by
  have h0 := hlam 0; have h1 := hlam 1; simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
  · ext i; fin_cases i <;> simp [transposeFlipIdx, transposeFlipVec, h0, h1]
/-- Bijection `Fin 9 ≃ {lam : Fin 2 → ℤ // ∀ i, lam i ∈ ({-1, 0, 1} : Finset ℤ)}`. -/
def transposeFlipGrid : Fin 9 ≃ {lam : Fin 2 → ℤ // ∀ i, lam i ∈ ({-1, 0, 1} : Finset ℤ)} :=
  ⟨fun j ↦ ⟨transposeFlipVec j, transposeFlipVec_mem j⟩, fun x ↦ transposeFlipIdx x.1,
    fun j ↦ by fin_cases j <;> decide, fun x ↦ Subtype.ext (transposeFlipVec_idx x.2)⟩
private lemma neg_pow_mem_box (u : ZMod 2) {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) :
    (-1 : ℤ) ^ u.val * a ∈ ({-1, 0, 1} : Finset ℤ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases zmod_two_cases u with rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> decide
private lemma transposeFlipDualAction_eval (u₀ u₁ : ZMod 2) (lam : Fin 2 → ℤ) :
    transposeFlipDualAction (Multiplicative.ofAdd ![u₀, u₁]) lam =
      ![(-1 : ℤ) ^ u₀.val * (if u₁ = 0 then lam 0 else lam 1),
        (-1 : ℤ) ^ u₀.val * (if u₁ = 0 then lam 1 else lam 0)] := by
  rw [transposeFlipDualAction_eq]; rcases zmod_two_cases u₁ with rfl | rfl <;>
  · ext i; fin_cases i <;> simp [swapGL2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      ZMod.val_zero, ZMod.val_one, pow_zero, pow_one]
/-- The box $\{-1, 0, 1\}^2$ is invariant under `transposeFlipDualAction`. -/
theorem transposeFlipDualAction_mem_box (β : Multiplicative (Fin 2 → ZMod 2))
    {lam : Fin 2 → ℤ} (hlam : ∀ i, lam i ∈ ({-1, 0, 1} : Finset ℤ)) (i : Fin 2) :
    transposeFlipDualAction β lam i ∈ ({-1, 0, 1} : Finset ℤ) := by
  rw [show β = Multiplicative.ofAdd ![Multiplicative.toAdd β 0, Multiplicative.toAdd β 1] by
    ext j; fin_cases j <;> rfl, transposeFlipDualAction_eval]
  fin_cases i <;> dsimp <;> split_ifs <;> exact neg_pow_mem_box _ (hlam _)
private def modTwoPairEquiv : ZMod 2 × ZMod 2 ≃ Multiplicative (Fin 2 → ZMod 2) :=
  ⟨fun p ↦ Multiplicative.ofAdd ![p.1, p.2],
    fun β ↦ (Multiplicative.toAdd β 0, Multiplicative.toAdd β 1),
    fun _ ↦ rfl, fun β ↦ by ext j; fin_cases j <;> rfl⟩
private lemma modTwoPairEquiv_apply (u₀ u₁ : ZMod 2) :
    modTwoPairEquiv (u₀, u₁) = Multiplicative.ofAdd ![u₀, u₁] := rfl
private lemma modTwoPair_phase (u₀ u₁ : ZMod 2) :
    ((-1 : ℂ) ^ (∑ j : Fin 2, (![1, 1] : Fin 2 → ℤ) j *
      ((Multiplicative.toAdd (modTwoPairEquiv (u₀, u₁)) j).val : ℤ))) =
      (-1 : ℂ) ^ (u₀.val + u₁.val) := by
  rw [modTwoPairEquiv_apply, toAdd_ofAdd, Fin.sum_univ_two]
  rcases zmod_two_cases u₀ with rfl | rfl <;> rcases zmod_two_cases u₁ with rfl | rfl <;>
    norm_num [ZMod.val_zero, ZMod.val_one]
private lemma range_transposeFlipDualAction (a b : ℤ) :
    Set.range (fun β ↦ transposeFlipDualAction β ![a, b]) =
      {![a, b], ![b, a], ![-a, -b], ![-b, -a]} := by
  ext v; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨β, rfl⟩
    rw [show β = Multiplicative.ofAdd ![Multiplicative.toAdd β 0, Multiplicative.toAdd β 1] by
      ext j; fin_cases j <;> rfl, transposeFlipDualAction_eval]
    rcases zmod_two_cases (Multiplicative.toAdd β 0) with hu0 | hu0 <;>
      rcases zmod_two_cases (Multiplicative.toAdd β 1) with hu1 | hu1
    · left; ext i; fin_cases i <;> simp [hu0, hu1]
    · right; left; ext i; fin_cases i <;> simp [hu0, hu1]
    · right; right; left; ext i; fin_cases i <;> simp [hu0, hu1, ZMod.val_one]
    · right; right; right; ext i; fin_cases i <;> simp [hu0, hu1, ZMod.val_one]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Multiplicative.ofAdd ![0, 0], by
        rw [transposeFlipDualAction_eval]; ext i; fin_cases i <;> simp⟩
    · exact ⟨Multiplicative.ofAdd ![0, 1], by
        rw [transposeFlipDualAction_eval]; ext i; fin_cases i <;> simp⟩
    · exact ⟨Multiplicative.ofAdd ![1, 0], by
        rw [transposeFlipDualAction_eval]; ext i; fin_cases i <;> simp [ZMod.val_one]⟩
    · exact ⟨Multiplicative.ofAdd ![1, 1], by
        rw [transposeFlipDualAction_eval]; ext i; fin_cases i <;> simp [ZMod.val_one]⟩
/-- Orbit of `(0, 0)` under `transposeFlipDualAction` is `{(0, 0)}`. -/
theorem transposeFlipOrbit_zero :
    Set.range (fun β ↦ transposeFlipDualAction β ![0, 0]) = {![0, 0]} := by
  rw [range_transposeFlipDualAction]; simp
/-- Orbit of `(-1, -1)` under `transposeFlipDualAction` is `{(-1, -1), (1, 1)}`. -/
theorem transposeFlipOrbit_diagSame :
    Set.range (fun β ↦ transposeFlipDualAction β ![-1, -1]) = {![-1, -1], ![1, 1]} := by
  rw [range_transposeFlipDualAction]; norm_num
/-- Orbit of `(-1, 1)` under `transposeFlipDualAction` is `{(-1, 1), (1, -1)}`. -/
theorem transposeFlipOrbit_diagOpp :
    Set.range (fun β ↦ transposeFlipDualAction β ![-1, 1]) = {![-1, 1], ![1, -1]} := by
  rw [range_transposeFlipDualAction]; norm_num; ext v; simp [or_comm]
/-- Orbit of `(-1, 0)` under `transposeFlipDualAction` is `{(-1, 0), (0, -1), (0, 1), (1, 0)}`. -/
theorem transposeFlipOrbit_axes :
    Set.range (fun β ↦ transposeFlipDualAction β ![-1, 0]) =
      {![-1, 0], ![0, -1], ![0, 1], ![1, 0]} := by
  rw [range_transposeFlipDualAction]; norm_num; ext v; simp; tauto
/-- Block matrix $4 \mathcal{L}^\star|_{|\lambda_i| \le 1,\, \zeta = (1, 1)}$ for transpose-flip. -/
def transposeFlipMatrix9 : Matrix (Fin 9) (Fin 9) ℂ :=
  Matrix.of fun i j ↦ (![![4, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 4, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 4, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 2, 0, 0, 0, 0], ![0, 0, 0, 2, 2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 3, 1, -1, 1], ![0, 0, 0, 0, 0, 1, 3, 1, -1], ![0, 0, 0, 0, 0, -1, 1, 3, 1],
    ![0, 0, 0, 0, 0, 1, -1, 1, 3]] : Fin 9 → Fin 9 → ℂ) i j
private lemma transposeFlipMatrix9_mulVec_apply (v : Fin 9 → ℂ) (i : Fin 9) :
    transposeFlipMatrix9.mulVec v i = ![4 * v 0, 4 * v 1, 4 * v 2, 2 * v 3 + 2 * v 4,
      2 * v 3 + 2 * v 4, 3 * v 5 + v 6 - v 7 + v 8, v 5 + 3 * v 6 + v 7 - v 8,
      -v 5 + v 6 + 3 * v 7 + v 8, v 5 - v 6 + v 7 + 3 * v 8] i := by
  fin_cases i <;>
  · dsimp only [transposeFlipMatrix9, Matrix.mulVec, dotProduct, Matrix.of_apply]; rw [sum_fin9]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_eq_add_neg]
/-- Embeds `v : Fin 9 → ℂ` into `((Fin 2 → ℤ) × (Fin 2 → ℤ)) →₀ ℂ` on `{-1, 0, 1}² × {(1, 1)}`. -/
def boxModeEmbed9 : (Fin 9 → ℂ) →ₗ[ℂ] (((Fin 2 → ℤ) × (Fin 2 → ℤ)) →₀ ℂ) where
  toFun v := ∑ j : Fin 9, Finsupp.single (transposeFlipVec j, ![1, 1]) (v j)
  map_add' _ _ := by simp [Finsupp.single_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finsupp.smul_single, Finset.smul_sum]
/-- Evaluates `boxModeEmbed9 v` at `(transposeFlipVec i, ![1, 1])`. -/
@[simp, grind =] theorem boxModeEmbed9_apply_vec (v : Fin 9 → ℂ) (i : Fin 9) :
    boxModeEmbed9 v (transposeFlipVec i, ![1, 1]) = v i := by
  dsimp only [boxModeEmbed9, LinearMap.coe_mk, AddHom.coe_mk]
  rw [finsupp_sum_apply, Finset.sum_eq_single i (fun j _ hji ↦ by
    have hne : (transposeFlipVec i, (![1, 1] : Fin 2 → ℤ)) ≠ (transposeFlipVec j, ![1, 1]) :=
      fun h ↦ hji (transposeFlipGrid.injective (Subtype.ext (congrArg Prod.fst h).symm))
    simp [Finsupp.single_eq_of_ne hne]) (fun h ↦ (h (Finset.mem_univ i)).elim),
    Finsupp.single_eq_same]
/-- `boxModeEmbed9 v` vanishes outside `{-1, 0, 1}² × {(1, 1)}`. -/
theorem boxModeEmbed9_apply_of_not_mem (v : Fin 9 → ℂ) {lam zeta : Fin 2 → ℤ}
    (h : ¬ ((∀ i, lam i ∈ ({-1, 0, 1} : Finset ℤ)) ∧ zeta = ![1, 1])) :
    boxModeEmbed9 v (lam, zeta) = 0 := by
  dsimp only [boxModeEmbed9, LinearMap.coe_mk, AddHom.coe_mk]; rw [finsupp_sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : (lam, zeta) ≠ (transposeFlipVec j, ![1, 1]) := fun heq ↦ by
    have hfst : lam = transposeFlipVec j := congrArg Prod.fst heq
    exact h ⟨fun i ↦ hfst ▸ transposeFlipVec_mem j i, congrArg Prod.snd heq⟩
  simp [Finsupp.single_eq_of_ne hne]
private lemma boxModeEmbed9_apply_pair (v : Fin 9 → ℂ) (a b : ℤ) :
    boxModeEmbed9 v (![a, b], ![1, 1]) = if a ∈ ({-1, 0, 1} : Finset ℤ) ∧
      b ∈ ({-1, 0, 1} : Finset ℤ) then v (transposeFlipIdx ![a, b]) else 0 := by
  split_ifs with h
  · have hlam : ∀ j, (![a, b] : Fin 2 → ℤ) j ∈ ({-1, 0, 1} : Finset ℤ) := fun j ↦ by
      fin_cases j <;> simp [h.1, h.2]
    conv_lhs => rw [← transposeFlipVec_idx hlam]
    exact boxModeEmbed9_apply_vec v (transposeFlipIdx ![a, b])
  · exact boxModeEmbed9_apply_of_not_mem v fun ⟨hlam, _⟩ ↦ h ⟨hlam 0, hlam 1⟩
private lemma kleinDualScalarOpFinsupp_box_eq
    {φ : Multiplicative (Fin 2 → ℤ) →* Matrix.GeneralLinearGroup (Fin 2) ℤ} (hφ : ∀ g, φ g ^ 2 = 1)
    {M : Matrix (Fin 9) (Fin 9) ℂ} {v : Fin 9 → ℂ}
    (hmat : ∀ i, kleinDualScalarOp φ hφ (boxModeEmbed9 v) (transposeFlipVec i, ![1, 1]) =
      (4 : ℂ)⁻¹ * M.mulVec v i)
    (hbox_inv : ∀ (β : Multiplicative (Fin 2 → ZMod 2)) {lam : Fin 2 → ℤ},
      (∀ i, lam i ∈ ({-1, 0, 1} : Finset ℤ)) →
      ∀ i, ((modTwoKleinTwist φ hφ β).1ᵀ.mulVec lam) i ∈ ({-1, 0, 1} : Finset ℤ)) :
    kleinDualScalarOpFinsupp φ hφ (boxModeEmbed9 v) = boxModeEmbed9 ((4 : ℂ)⁻¹ • M.mulVec v) := by
  ext ⟨lam, zeta⟩; rw [kleinDualScalarOpFinsupp_apply]
  by_cases h : (∀ i, lam i ∈ ({-1, 0, 1} : Finset ℤ)) ∧ zeta = ![1, 1]
  · obtain ⟨hlam, rfl⟩ := h
    rw [← transposeFlipVec_idx hlam, hmat, boxModeEmbed9_apply_vec, Pi.smul_apply, smul_eq_mul]
  · rw [boxModeEmbed9_apply_of_not_mem _ h, kleinDualScalarOp_apply,
      boxModeEmbed9_apply_of_not_mem _ h, zero_sub, neg_eq_zero, mul_eq_zero]
    right; refine Finset.sum_eq_zero fun β _ ↦ ?_
    let A := (modTwoKleinTwist φ hφ β).1ᵀ
    have hnot : ¬ ((∀ i, (A.mulVec lam) i ∈ ({-1, 0, 1} : Finset ℤ)) ∧ zeta = ![1, 1]) := by
      rintro ⟨hlam', rfl⟩; refine h ⟨fun i ↦ ?_, rfl⟩
      rw [show lam = A.mulVec (A.mulVec lam) by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul, ← sq,
          modTwoKleinTwist_sq, Units.val_one, Matrix.transpose_one, Matrix.one_mulVec]]
      exact hbox_inv β hlam' i
    rw [boxModeEmbed9_apply_of_not_mem _ hnot, mul_zero]
/-- Matrix formula $(\mathcal{L}^\star c)(\lambda_i, (1, 1)) = \frac{1}{4} (M v)_i$ on `Fin 9`. -/
theorem kleinDualScalarOp_transposeFlip_eq_matrix (v : Fin 9 → ℂ) (i : Fin 9) :
    kleinDualScalarOp transposeFlipTwist transposeFlipTwist_sq
        (boxModeEmbed9 v) (transposeFlipVec i, ![1, 1]) =
      (4 : ℂ)⁻¹ * transposeFlipMatrix9.mulVec v i := by
  rw [kleinDualScalarOp_apply, boxModeEmbed9_apply_vec, ← Equiv.sum_comp modTwoPairEquiv,
    Fintype.sum_prod_type, sum_zmod2, transposeFlipMatrix9_mulVec_apply]
  simp_rw [sum_zmod2, modTwoPair_phase]
  have hact : ∀ u₀ u₁ : ZMod 2, (modTwoKleinTwist transposeFlipTwist transposeFlipTwist_sq
      (modTwoPairEquiv (u₀, u₁))).1ᵀ.mulVec (transposeFlipVec i) =
    transposeFlipDualAction (Multiplicative.ofAdd ![u₀, u₁]) (transposeFlipVec i) := fun _ _ ↦ rfl
  simp_rw [hact, transposeFlipDualAction_eval]; fin_cases i <;>
  · simp only [transposeFlipVec, boxModeEmbed9_apply_pair, transposeFlipIdx]
    norm_num [ZMod.val_zero, ZMod.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring
/-- Operator equality for `kleinDualScalarOpFinsupp` on `boxModeEmbed9 v` in transpose-and-flip. -/
theorem kleinDualScalarOpFinsupp_transposeFlip_eq_matrix (v : Fin 9 → ℂ) :
    kleinDualScalarOpFinsupp transposeFlipTwist transposeFlipTwist_sq (boxModeEmbed9 v) =
      boxModeEmbed9 ((4 : ℂ)⁻¹ • transposeFlipMatrix9.mulVec v) :=
  kleinDualScalarOpFinsupp_box_eq transposeFlipTwist_sq
    (kleinDualScalarOp_transposeFlip_eq_matrix v)
    (fun β _ hlam' i ↦ transposeFlipDualAction_mem_box β hlam' i)
/-- The printed kernel equations on `Fin 9 → ℂ` for the transpose-and-flip example. -/
def printedTransposeFlipConstraint (v : Fin 9 → ℂ) : Prop := v 3 = v 4 ∧ -v 5 + v 6 - v 7 + v 8 = 0
/-- Submodule of `Fin 9 → ℂ` cut out by `printedTransposeFlipConstraint`. -/
def printedTransposeFlipSubmodule : Submodule ℂ (Fin 9 → ℂ) where
  carrier := {v | printedTransposeFlipConstraint v}
  zero_mem' := ⟨rfl, by simp⟩
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by
    simp only [Pi.add_apply]; linear_combination ha.2 + hb.2⟩
  smul_mem' c _ ha := ⟨by simp [ha.1], by
    simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * ha.2⟩
/-- The printed constraint submodule has dimension $7$ (rather than $2$). -/
theorem finrank_printedTransposeFlipSubmodule :
    Module.finrank ℂ printedTransposeFlipSubmodule = 7 := by
  let e : printedTransposeFlipSubmodule ≃ₗ[ℂ] (Fin 7 → ℂ) :=
    { toFun := fun v ↦ ![v.1 0, v.1 1, v.1 2, v.1 3, v.1 5, v.1 6, v.1 7]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      invFun := fun w ↦ ⟨![w 0, w 1, w 2, w 3, w 3, w 4, w 5, w 6, w 4 - w 5 + w 6], ⟨rfl, by simp⟩⟩
      left_inv := fun ⟨v, hv1, hv2⟩ ↦ by
        apply Subtype.ext; ext i; fin_cases i <;> simp [hv1]; linear_combination -hv2
      right_inv := fun w ↦ by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
/-- First counterexample to `printedTransposeFlipConstraint`: `Pi.single 3 1 + Pi.single 4 1`. -/
theorem transposeFlipMatrix9_counterexample_diag :
    printedTransposeFlipConstraint (Pi.single 3 1 + Pi.single 4 1) ∧
      transposeFlipMatrix9.mulVec (Pi.single 3 1 + Pi.single 4 1) ≠ 0 := by
  refine ⟨⟨by simp, by simp⟩, fun h ↦ ?_⟩
  have h3 := congr_fun h 3; rw [transposeFlipMatrix9_mulVec_apply] at h3; simp at h3
/-- Second counterexample to `printedTransposeFlipConstraint`: `Pi.single 5 1 + Pi.single 6 1`. -/
theorem transposeFlipMatrix9_counterexample_axis :
    printedTransposeFlipConstraint (Pi.single 5 1 + Pi.single 6 1) ∧
      transposeFlipMatrix9.mulVec (Pi.single 5 1 + Pi.single 6 1) ≠ 0 := by
  refine ⟨⟨by simp, by simp⟩, fun h ↦ ?_⟩
  have h5 := congr_fun h 5; rw [transposeFlipMatrix9_mulVec_apply] at h5; simp at h5; norm_num at h5
/-- Exact kernel characterization of `transposeFlipMatrix9`. -/
theorem mulVec_transposeFlipMatrix9_eq_zero_iff (v : Fin 9 → ℂ) :
    transposeFlipMatrix9.mulVec v = 0 ↔
      v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = -v 4 ∧ v 5 = -v 8 ∧ v 6 = v 8 ∧ v 7 = -v 8 := by
  rw [funext_iff]; simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true,
    transposeFlipMatrix9_mulVec_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
  exact ⟨fun ⟨h0, h1, h2, h3, _, h5, h6, h7, h8⟩ ↦
      ⟨by linear_combination (1 / 4 : ℂ) * h0, by linear_combination (1 / 4 : ℂ) * h1,
       by linear_combination (1 / 4 : ℂ) * h2, by linear_combination (1 / 2 : ℂ) * h3,
       by linear_combination (1 / 4 : ℂ) * (h5 + h8), by linear_combination (1 / 4 : ℂ) * (h6 - h8),
       by linear_combination (1 / 4 : ℂ) * (h7 + h8)⟩,
    fun ⟨hv0, hv1, hv2, hv3, hv5, hv6, hv7⟩ ↦
      ⟨by linear_combination 4 * hv0, by linear_combination 4 * hv1,
       by linear_combination 4 * hv2, by linear_combination 2 * hv3, by linear_combination 2 * hv3,
       by linear_combination 3 * hv5 + hv6 - hv7, by linear_combination hv5 + 3 * hv6 + hv7,
       by linear_combination -hv5 + hv6 + 3 * hv7, by linear_combination hv5 - hv6 + hv7⟩⟩
/-- First orthogonal kernel basis vector $-e_3 + e_4$ of `transposeFlipMatrix9`. -/
def transposeFlipKerVec0 : Fin 9 → ℂ := -Pi.single 3 1 + Pi.single 4 1
/-- Second orthogonal kernel basis vector $-e_5 + e_6 - e_7 + e_8$ of `transposeFlipMatrix9`. -/
def transposeFlipKerVec1 : Fin 9 → ℂ :=
  -Pi.single 5 1 + Pi.single 6 1 - Pi.single 7 1 + Pi.single 8 1
/-- Orthogonality of `transposeFlipKerVec0` and `transposeFlipKerVec1` in $\mathbb{C}^9$. -/
theorem transposeFlipKerVec_orthogonal :
    ∑ i : Fin 9, star (transposeFlipKerVec0 i) * transposeFlipKerVec1 i = 0 := by
  simp [transposeFlipKerVec0, transposeFlipKerVec1, sum_fin9]
private lemma transposeFlipKerVec0_mem_ker :
    transposeFlipKerVec0 ∈ LinearMap.ker (Matrix.toLin' transposeFlipMatrix9) := by
  simp [LinearMap.mem_ker, mulVec_transposeFlipMatrix9_eq_zero_iff, transposeFlipKerVec0]
private lemma transposeFlipKerVec1_mem_ker :
    transposeFlipKerVec1 ∈ LinearMap.ker (Matrix.toLin' transposeFlipMatrix9) := by
  simp [LinearMap.mem_ker, mulVec_transposeFlipMatrix9_eq_zero_iff, transposeFlipKerVec1]
private def transposeFlipKerBasisVec : Fin 2 → LinearMap.ker (Matrix.toLin' transposeFlipMatrix9)
  | 0 => ⟨transposeFlipKerVec0, transposeFlipKerVec0_mem_ker⟩
  | 1 => ⟨transposeFlipKerVec1, transposeFlipKerVec1_mem_ker⟩
/-- Explicit $2$-element orthogonal basis of `ker (Matrix.toLin' transposeFlipMatrix9)`. -/
def transposeFlipKerBasis :
    Module.Basis (Fin 2) ℂ (LinearMap.ker (Matrix.toLin' transposeFlipMatrix9)) :=
  Module.Basis.mk (v := transposeFlipKerBasisVec)
    (Fintype.linearIndependent_iff.mpr fun g hg ↦ Fin.forall_fin_two.mpr
      ⟨by simpa [Fin.sum_univ_two, transposeFlipKerBasisVec, transposeFlipKerVec0,
          transposeFlipKerVec1] using congr_fun (congrArg Subtype.val hg) 3,
       by simpa [Fin.sum_univ_two, transposeFlipKerBasisVec, transposeFlipKerVec0,
          transposeFlipKerVec1] using congr_fun (congrArg Subtype.val hg) 8⟩)
    (by rintro ⟨v, hv⟩ -
        rw [LinearMap.mem_ker, Matrix.toLin'_apply, mulVec_transposeFlipMatrix9_eq_zero_iff] at hv
        obtain ⟨hv0, hv1, hv2, hv3, hv5, hv6, hv7⟩ := hv
        rw [Submodule.mem_span_range_iff_exists_fun (R := ℂ)]
        refine ⟨![v 4, v 8], Subtype.ext ?_⟩; ext i; fin_cases i <;>
          simp [Fin.sum_univ_two, transposeFlipKerBasisVec, transposeFlipKerVec0,
            transposeFlipKerVec1, hv0, hv1, hv2, hv3, hv5, hv6, hv7])
/-- The kernel of `transposeFlipMatrix9` has dimension $2$. -/
theorem finrank_ker_transposeFlipMatrix9 :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' transposeFlipMatrix9)) = 2 := by
  rw [Module.finrank_eq_card_basis transposeFlipKerBasis, Fintype.card_fin]
/-- First trigonometric kernel mode $\sin(2\pi(x_0 - x_1)) e^{\pi i (y_0 + y_1)}$. -/
def transposeFlipTrigMode0 : C(UnitAddTorus (Fin 2 ⊕ Fin 2), ℂ) :=
  (2 * Complex.I)⁻¹ • invKleinFourierFinsupp (boxModeEmbed9 transposeFlipKerVec0)
/-- Second trigonometric kernel mode $(\sin(2\pi x_0) - \sin(2\pi x_1)) e^{\pi i (y_0 + y_1)}$. -/
def transposeFlipTrigMode1 : C(UnitAddTorus (Fin 2 ⊕ Fin 2), ℂ) :=
  (2 * Complex.I)⁻¹ • invKleinFourierFinsupp (boxModeEmbed9 transposeFlipKerVec1)
private lemma boxModeEmbed9_single (i : Fin 9) :
    boxModeEmbed9 (Pi.single i 1) = Finsupp.single (transposeFlipVec i, ![1, 1]) 1 := by
  dsimp only [boxModeEmbed9, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
    (fun h ↦ (h (Finset.mem_univ i)).elim), Pi.single_eq_same]
private lemma invFourier_box_single (i : Fin 9) (x y : EuclideanSpace ℝ (Fin 2)) :
    invKleinFourierFinsupp (boxModeEmbed9 (Pi.single i 1)) (euclidToTorus (x, y)) =
      Complex.exp (((transposeFlipVec i 0 : ℂ) * (2 * Real.pi * x 0)) * Complex.I) *
      Complex.exp (((transposeFlipVec i 1 : ℂ) * (2 * Real.pi * x 1)) * Complex.I) *
      Complex.exp (Real.pi * Complex.I * (y 0 + y 1)) := by
  rw [boxModeEmbed9_single, invKleinFourierFinsupp_single, one_mul, mFourier_euclidToTorus,
    ← Complex.exp_add, ← Complex.exp_add]; congr 1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one]; ring
private lemma inv_two_I_eq : (2 * Complex.I : ℂ)⁻¹ = -(Complex.I / 2) := by
  rw [mul_inv, Complex.inv_I]; ring
/-- Euclidean pullback formula for `transposeFlipTrigMode0`. -/
@[simp, grind =] theorem transposeFlipTrigMode0_euclidToTorus (x y : EuclideanSpace ℝ (Fin 2)) :
    transposeFlipTrigMode0 (euclidToTorus (x, y)) =
      Complex.sin (2 * Real.pi * (x 0 - x 1)) *
        Complex.exp (Real.pi * Complex.I * (y 0 + y 1)) := by
  simp only [transposeFlipTrigMode0, transposeFlipKerVec0, map_add, map_neg,
    ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.neg_apply, smul_eq_mul,
    inv_two_I_eq, invFourier_box_single, transposeFlipVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg]
  rw [show 2 * (Real.pi : ℂ) * (x 0 - x 1) = 2 * Real.pi * x 0 - 2 * Real.pi * x 1 by ring,
    Complex.sin_sub]; ring_nf; rw [Complex.I_sq]; ring
/-- Euclidean pullback formula for `transposeFlipTrigMode1`. -/
@[simp, grind =] theorem transposeFlipTrigMode1_euclidToTorus (x y : EuclideanSpace ℝ (Fin 2)) :
    transposeFlipTrigMode1 (euclidToTorus (x, y)) = (Complex.sin (2 * Real.pi * x 0) -
      Complex.sin (2 * Real.pi * x 1)) * Complex.exp (Real.pi * Complex.I * (y 0 + y 1)) := by
  simp only [transposeFlipTrigMode1, transposeFlipKerVec1, map_add, map_sub, map_neg,
    ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    ContinuousMap.neg_apply, smul_eq_mul, inv_two_I_eq, invFourier_box_single, transposeFlipVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one, Int.cast_neg,
    zero_mul, one_mul, neg_one_mul, Complex.exp_zero, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg]
  ring_nf; rw [Complex.I_sq]; ring
/-- Inverse Fourier image of `ker transposeFlipMatrix9` is `span {Mode0, Mode1}`. -/
theorem span_transposeFlipTrigModes :
    Submodule.span ℂ ({transposeFlipTrigMode0, transposeFlipTrigMode1} :
        Set C(UnitAddTorus (Fin 2 ⊕ Fin 2), ℂ)) =
      ((LinearMap.ker (Matrix.toLin' transposeFlipMatrix9)).map boxModeEmbed9).map
        invKleinFourierFinsupp := by
  have hrng : (Set.range fun i : Fin 2 ↦ (transposeFlipKerBasis i : Fin 9 → ℂ)) =
      {transposeFlipKerVec0, transposeFlipKerVec1} := by
    ext v; simp only [Set.mem_range, Fin.exists_fin_two, transposeFlipKerBasis,
      Module.Basis.coe_mk, transposeFlipKerBasisVec, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← span_range_coe_basis transposeFlipKerBasis, hrng, Submodule.map_span, Submodule.map_span]
  simp only [Set.image_insert_eq, Set.image_singleton]
  have hne : ((2 * Complex.I : ℂ)⁻¹) ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  simpa [transposeFlipTrigMode0, transposeFlipTrigMode1] using span_image_smul hne
    {invKleinFourierFinsupp (boxModeEmbed9 transposeFlipKerVec0),
      invKleinFourierFinsupp (boxModeEmbed9 transposeFlipKerVec1)}
/-- Both `transposeFlipTrigMode0` and `transposeFlipTrigMode1` are `kleinTorusAction`-invariant. -/
theorem transposeFlipTrigModes_kleinTorusAction
    (β : Multiplicative (Fin 2 → ZMod 2)) (z : UnitAddTorus (Fin 2 ⊕ Fin 2)) :
    transposeFlipTrigMode0 (kleinTorusAction transposeFlipTwist transposeFlipTwist_sq β z) =
        transposeFlipTrigMode0 z ∧
      transposeFlipTrigMode1 (kleinTorusAction transposeFlipTwist transposeFlipTwist_sq β z) =
        transposeFlipTrigMode1 z := by
  have hker : ∀ {v}, v ∈ LinearMap.ker (Matrix.toLin' transposeFlipMatrix9) →
      boxModeEmbed9 v ∈ LinearMap.ker (kleinDualScalarOpFinsupp transposeFlipTwist
        transposeFlipTwist_sq) := fun hv ↦ by
    rw [LinearMap.mem_ker, kleinDualScalarOpFinsupp_transposeFlip_eq_matrix,
      ← Matrix.toLin'_apply, LinearMap.mem_ker.mp hv, smul_zero, map_zero]
  exact ⟨by simp [transposeFlipTrigMode0, invKleinFourierFinsupp_kleinTorusAction_of_mem_ker _ _
      (hker transposeFlipKerVec0_mem_ker) β z],
    by simp [transposeFlipTrigMode1, invKleinFourierFinsupp_kleinTorusAction_of_mem_ker _ _
      (hker transposeFlipKerVec1_mem_ker) β z]⟩
end TransposeAndFlip

/-! ### Section 4: Example A.3 — Double Flip $\mathbb{K}(2, 2, I_2)$ -/
section DoubleFlip
/-- Diagonal matrix $\varphi(n_0, n_1) = \mathrm{diag}((-1)^{n_0}, (-1)^{n_1})$ for $B = I_2$. -/
theorem val_diagonalKleinTwist_one (n : Fin 2 → ℤ) :
    (diagonalKleinTwist (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) (Multiplicative.ofAdd n)).1 =
      Matrix.diagonal fun i : Fin 2 ↦ (((-1 : ℤˣ) ^ (n i) : ℤˣ) : ℤ) := by
  rw [val_diagonalKleinTwist_ofAdd]; congr 1; ext i
  rw [show ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).map ZMod.val).map (Nat.cast : ℕ → ℤ) = 1 by
    ext a b; fin_cases a <;> fin_cases b <;> rfl, Matrix.one_mulVec]
private lemma doubleFlip_modTwo_mulVec (u₀ u₁ : ZMod 2) (lam : Fin 2 → ℤ) :
    (modTwoKleinTwist (diagonalKleinTwist (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)))
      (diagonalKleinTwist_sq _) (modTwoPairEquiv (u₀, u₁))).1ᵀ.mulVec lam =
      ![(-1 : ℤ) ^ u₀.val * lam 0, (-1 : ℤ) ^ u₁.val * lam 1] := by
  rw [modTwoPairEquiv_apply, modTwoKleinTwist_def, toAdd_ofAdd, val_diagonalKleinTwist_one,
    Matrix.diagonal_transpose]; ext i; rw [Matrix.mulVec_diagonal]
  rcases zmod_two_cases u₀ with rfl | rfl <;> rcases zmod_two_cases u₁ with rfl | rfl <;>
    fin_cases i <;> simp [ZMod.val_one]
/-- Block matrix $4 \mathcal{L}^\star|_{|\lambda_i| \le 1,\, \zeta = (1, 1)}$ for double-flip. -/
def doubleFlipMatrix9 : Matrix (Fin 9) (Fin 9) ℂ :=
  Matrix.of fun i j ↦ (![![4, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 3, -1, 1, 1, 0, 0, 0, 0],
    ![0, -1, 3, 1, 1, 0, 0, 0, 0], ![0, 1, 1, 3, -1, 0, 0, 0, 0], ![0, 1, 1, -1, 3, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 4, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 4, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 4, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 4]] : Fin 9 → Fin 9 → ℂ) i j
private lemma doubleFlipMatrix9_mulVec_apply (v : Fin 9 → ℂ) (i : Fin 9) :
    doubleFlipMatrix9.mulVec v i = ![4 * v 0, 3 * v 1 - v 2 + v 3 + v 4,
      -v 1 + 3 * v 2 + v 3 + v 4, v 1 + v 2 + 3 * v 3 - v 4, v 1 + v 2 - v 3 + 3 * v 4,
      4 * v 5, 4 * v 6, 4 * v 7, 4 * v 8] i := by
  fin_cases i <;>
  · dsimp only [doubleFlipMatrix9, Matrix.mulVec, dotProduct, Matrix.of_apply]; rw [sum_fin9]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_eq_add_neg]
/-- Matrix action of `kleinDualScalarOpFinsupp` on `boxModeEmbed9 v` for $\mathbb{K}(2, 2, I_2)$. -/
theorem kleinDualScalarOpFinsupp_doubleFlip_eq_matrix (v : Fin 9 → ℂ) :
    kleinDualScalarOpFinsupp (diagonalKleinTwist (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)))
        (diagonalKleinTwist_sq _) (boxModeEmbed9 v) =
      boxModeEmbed9 ((4 : ℂ)⁻¹ • doubleFlipMatrix9.mulVec v) := by
  refine kleinDualScalarOpFinsupp_box_eq (diagonalKleinTwist_sq _) (fun i ↦ ?_) (fun β _ h i ↦ ?_)
  · rw [kleinDualScalarOp_apply, boxModeEmbed9_apply_vec, ← Equiv.sum_comp modTwoPairEquiv,
      Fintype.sum_prod_type, sum_zmod2, doubleFlipMatrix9_mulVec_apply]
    simp_rw [sum_zmod2, modTwoPair_phase, doubleFlip_modTwo_mulVec]
    fin_cases i <;>
    · simp only [transposeFlipVec, boxModeEmbed9_apply_pair, transposeFlipIdx]
      norm_num [ZMod.val_zero, ZMod.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
  · rw [show β = modTwoPairEquiv (Multiplicative.toAdd β 0, Multiplicative.toAdd β 1) by
      ext j; fin_cases j <;> rfl, doubleFlip_modTwo_mulVec]
    fin_cases i <;> exact neg_pow_mem_box _ (h _)
/-- Exact kernel characterization of `doubleFlipMatrix9`. -/
theorem mulVec_doubleFlipMatrix9_eq_zero_iff (v : Fin 9 → ℂ) :
    doubleFlipMatrix9.mulVec v = 0 ↔ v 0 = 0 ∧ v 1 = v 2 ∧ v 3 = -v 2 ∧ v 4 = -v 2 ∧
      v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0 ∧ v 8 = 0 := by
  rw [funext_iff]; simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true,
    doubleFlipMatrix9_mulVec_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
  exact ⟨fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦
      ⟨by linear_combination (1 / 4 : ℂ) * h0, by linear_combination (1 / 4 : ℂ) * (h1 - h2),
       by linear_combination (1 / 4 : ℂ) * (h2 + h3), by linear_combination (1 / 4 : ℂ) * (h2 + h4),
       by linear_combination (1 / 4 : ℂ) * h5, by linear_combination (1 / 4 : ℂ) * h6,
       by linear_combination (1 / 4 : ℂ) * h7, by linear_combination (1 / 4 : ℂ) * h8⟩,
    fun ⟨hv0, hv1, hv3, hv4, hv5, hv6, hv7, hv8⟩ ↦
      ⟨by linear_combination 4 * hv0, by linear_combination 3 * hv1 + hv3 + hv4,
       by linear_combination -hv1 + hv3 + hv4, by linear_combination hv1 + 3 * hv3 - hv4,
       by linear_combination hv1 - hv3 + 3 * hv4, by linear_combination 4 * hv5,
       by linear_combination 4 * hv6, by linear_combination 4 * hv7,
       by linear_combination 4 * hv8⟩⟩
/-- Generator vector $e_1 + e_2 - e_3 - e_4$ of `ker doubleFlipMatrix9`. -/
def doubleFlipKerVec : Fin 9 → ℂ := Pi.single 1 1 + Pi.single 2 1 - Pi.single 3 1 - Pi.single 4 1
private lemma doubleFlipKerVec_mem_ker :
    doubleFlipKerVec ∈ LinearMap.ker (Matrix.toLin' doubleFlipMatrix9) := by
  simp [LinearMap.mem_ker, mulVec_doubleFlipMatrix9_eq_zero_iff, doubleFlipKerVec]
private def doubleFlipKerBasisVec (_ : Fin 1) : LinearMap.ker (Matrix.toLin' doubleFlipMatrix9) :=
  ⟨doubleFlipKerVec, doubleFlipKerVec_mem_ker⟩
/-- Explicit $1$-element basis of `LinearMap.ker (Matrix.toLin' doubleFlipMatrix9)`. -/
def doubleFlipKerBasis : Module.Basis (Fin 1) ℂ (LinearMap.ker (Matrix.toLin' doubleFlipMatrix9)) :=
  Module.Basis.mk (v := doubleFlipKerBasisVec)
    (Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      rw [Subsingleton.elim i 0]
      simpa [doubleFlipKerBasisVec, doubleFlipKerVec] using congr_fun (congrArg Subtype.val hg) 2)
    (by rintro ⟨v, hv⟩ -
        rw [LinearMap.mem_ker, Matrix.toLin'_apply, mulVec_doubleFlipMatrix9_eq_zero_iff] at hv
        obtain ⟨hv0, hv1, hv3, hv4, hv5, hv6, hv7, hv8⟩ := hv
        rw [Submodule.mem_span_range_iff_exists_fun (R := ℂ)]
        refine ⟨fun _ ↦ v 2, Subtype.ext ?_⟩; ext i; fin_cases i <;>
          simp [doubleFlipKerBasisVec, doubleFlipKerVec, hv0, hv1, hv3, hv4, hv5, hv6, hv7, hv8])
/-- The kernel of `doubleFlipMatrix9` has dimension $1$. -/
theorem finrank_ker_doubleFlipMatrix9 :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' doubleFlipMatrix9)) = 1 := by
  rw [Module.finrank_eq_card_basis doubleFlipKerBasis, Fintype.card_fin]
/-- Trigonometric kernel mode $\sin(2\pi x_0) \sin(2\pi x_1) e^{\pi i (y_0 + y_1)}$. -/
def doubleFlipTrigMode : C(UnitAddTorus (Fin 2 ⊕ Fin 2), ℂ) :=
  (-4 : ℂ)⁻¹ • invKleinFourierFinsupp (boxModeEmbed9 doubleFlipKerVec)
/-- Euclidean pullback formula for `doubleFlipTrigMode`. -/
@[simp, grind =] theorem doubleFlipTrigMode_euclidToTorus (x y : EuclideanSpace ℝ (Fin 2)) :
    doubleFlipTrigMode (euclidToTorus (x, y)) =
      Complex.sin (2 * Real.pi * x 0) * Complex.sin (2 * Real.pi * x 1) *
        Complex.exp (Real.pi * Complex.I * (y 0 + y 1)) := by
  simp only [doubleFlipTrigMode, doubleFlipKerVec, map_sub, map_add, ContinuousMap.smul_apply,
    ContinuousMap.sub_apply, ContinuousMap.add_apply, smul_eq_mul, invFourier_box_single,
    transposeFlipVec, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_neg,
    one_mul, neg_one_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring_nf; rw [Complex.I_sq]; ring
/-- The inverse Fourier image of `ker doubleFlipMatrix9` equals `span {doubleFlipTrigMode}`. -/
theorem span_doubleFlipTrigMode :
    Submodule.span ℂ ({doubleFlipTrigMode} : Set C(UnitAddTorus (Fin 2 ⊕ Fin 2), ℂ)) =
      ((LinearMap.ker (Matrix.toLin' doubleFlipMatrix9)).map boxModeEmbed9).map
        invKleinFourierFinsupp := by
  have hrng : (Set.range fun i : Fin 1 ↦ (doubleFlipKerBasis i : Fin 9 → ℂ)) =
      {doubleFlipKerVec} := by ext v; simp [doubleFlipKerBasis, doubleFlipKerBasisVec]
  rw [← span_range_coe_basis doubleFlipKerBasis, hrng, Submodule.map_span, Submodule.map_span]
  simp only [Set.image_singleton]
  simpa [doubleFlipTrigMode] using span_image_smul (inv_ne_zero (by norm_num : (-4 : ℂ) ≠ 0))
    {invKleinFourierFinsupp (boxModeEmbed9 doubleFlipKerVec)}
/-- `doubleFlipTrigMode` is invariant under `kleinTorusAction (diagonalKleinTwist 1)`. -/
theorem doubleFlipTrigMode_kleinTorusAction
    (β : Multiplicative (Fin 2 → ZMod 2)) (z : UnitAddTorus (Fin 2 ⊕ Fin 2)) :
    doubleFlipTrigMode (kleinTorusAction
        (diagonalKleinTwist (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)))
        (diagonalKleinTwist_sq _) β z) = doubleFlipTrigMode z := by
  have hker : boxModeEmbed9 doubleFlipKerVec ∈ LinearMap.ker (kleinDualScalarOpFinsupp
      (diagonalKleinTwist (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) (diagonalKleinTwist_sq _)) := by
    rw [LinearMap.mem_ker, kleinDualScalarOpFinsupp_doubleFlip_eq_matrix,
      ← Matrix.toLin'_apply, LinearMap.mem_ker.mp doubleFlipKerVec_mem_ker, smul_zero, map_zero]
  simp [doubleFlipTrigMode, invKleinFourierFinsupp_kleinTorusAction_of_mem_ker _ _ hker β z]
end DoubleFlip

end Papers.arxiv_2411_06215.GeneralizedKleinBottle
