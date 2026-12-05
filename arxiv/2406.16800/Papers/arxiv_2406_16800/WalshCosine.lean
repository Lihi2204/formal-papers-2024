module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, Elżbieta Ratajczyk, "From
   snapping-out Brownian motions to Walsh’s spider processes on star-like graphs",
   arXiv:2406.16800, https://arxiv.org/abs/2406.16800, DOI: https://doi.org/10.4171/dm/1020.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16800.KelvinCosine
public import Papers.arxiv_2406_16800.SemigroupConvergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Generator.Uniqueness

/-!
# Walsh Cosine Family via Lord Kelvin Reflection

Formalization of Section 5 (`\eqref{coc:1}`–`\eqref{coc:2}`, Theorem `\label{coc:thm1}`(c), and
the non-sticky Walsh cosine generation remark at line 811) of Bobrowski–Ratajczyk
(`arXiv:2406.16800`):

1. **Walsh Lord Kelvin extension (`\eqref{coc:2}`)**:
   `walshNegBranch` (`g_i = 2 Π f - f_i`) and `walshKelvinExtensionOp : F0Submodule k →L[ℝ]
   GkSpace k` with `R ∘ E₀ = id`, `‖E₀‖ ≤ 3`, and algebraic Kelvin invariance
   `C_D(s) (E₀ f) = E₀ (R C_D(s) (E₀ f))`.
2. **Walsh cosine family (`\eqref{coc:1}`, Theorem 5.1(c))**:
   `walshCosineFamily` on $\mathfrak{F}_k^0$ (`F0Submodule k`) and its isometric realization
   `walshStarGraphCosineFamily` on $C(K_{1,k})$, uniform operator-norm bound `≤ 3`, generator
   identification with `walshGenerator k 0 α` (resp. `walshGeneratorOnStarGraph hk 0 α`), and
   Weierstrass semigroup coincidence with Walsh's non-sticky semigroup (`walshF0Semigroup` /
   `walshSemigroup`).
3. **Inverse-permeability realization and witness**:
   `exists_permeability_walshWeights_eq` (`c_i = α_i⁻¹` yields `walshWeights c = α`) and an
   asymmetric $k = 3$ non-vacuity witness.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2406.16800»`:

* `walshNegBranch`, `norm_walshNegBranch_le`, `walshKelvinExtensionOp`,
  `norm_walshKelvinExtensionOp_le`, `restrictionOp_walshKelvinExtensionOp`,
  `productCosineFamily_walshKelvinExtensionOp_eq`.
* `walshCosineFamily`, `walshCosineFamily_apply`, `walshCosineFamily_hasUniformBound`,
  `walshKelvinExtensionOp_mem_productCosineFamily_domain`, `walshCosineFamily_generator_eq`,
  `walshCosineFamily_weierstrassSemigroup_eq`.
* `walshStarGraphCosineFamily`, `walshStarGraphCosineFamily_apply`,
  `walshStarGraphCosineFamily_hasUniformBound`, `walshStarGraphCosineFamily_generator_eq`,
  `walshStarGraphCosineFamily_weierstrassSemigroup_eq`.
* `exists_permeability_walshWeights_eq`, `exists_walshCosineFamily_witness_fin_three`.

## Source correspondence

`fromsotows.tex` (`arXiv:2406.16800`):
* Section 5, Theorem `\label{coc:thm1}`(c) and eqs `\eqref{coc:1}`–`\eqref{coc:2}`:
  `walshNegBranch`, `walshKelvinExtensionOp`, `walshCosineFamily`, `walshCosineFamily_generator_eq`,
  `walshCosineFamily_weierstrassSemigroup_eq`, `walshStarGraphCosineFamily_generator_eq`.
* Section 5, non-sticky cosine generation remark (line 811):
  `exists_permeability_walshWeights_eq`, `walshStarGraphCosineFamily_generator_eq`.

-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology Papers.arxiv_2406_16800
open Filter Finset MeasureTheory Semigroups Set TauCeti TauCeti.Semigroups

namespace Papers.arxiv_2406_16800

/-! ### 1. Walsh Kelvin extension `E₀` and `walshCosineFamily` (`\eqref{coc:1}`–`\eqref{coc:2}`) -/
section WalshCosineFamily

variable {k : ℕ}

/-- Negative-halfline formula `\eqref{coc:2}`: `g_i = (2 Π f - f)_i` on `ℝ≥0∞`. -/
def walshNegBranch (α : Fin k → ℝ) (f : FkSpace k) (i : Fin k) : C(ℝ≥0∞, ℝ) :=
  (2 : ℝ) • walshProj α f i - f i

/-- Definitional expansion of `walshNegBranch`. -/
theorem walshNegBranch_def (α : Fin k → ℝ) (f : FkSpace k) (i : Fin k) :
    walshNegBranch α f i = (2 : ℝ) • walshProj α f i - f i := rfl

/-- Pointwise evaluation of `walshNegBranch`. -/
@[simp, grind =]
theorem walshNegBranch_apply (α : Fin k → ℝ) (f : FkSpace k) (i : Fin k) (x : ℝ≥0∞) :
    walshNegBranch α f i x = 2 * (∑ j : Fin k, α j * f j x) - f i x := by
  simp [walshNegBranch_def]

/-- Boundary matching `walshNegBranch α f i 0 = f i 0` for `f ∈ F0Submodule k` when
`∑ j, α j = 1`. -/
theorem walshNegBranch_zero {α : Fin k → ℝ} (hsum : ∑ j : Fin k, α j = 1) (f : F0Submodule k)
    (i : Fin k) : walshNegBranch α (f : FkSpace k) i 0 = f.1 i 0 := by
  rw [walshNegBranch_apply]
  have hs : ∑ j : Fin k, α j * f.1 j 0 = f.1 i 0 := by
    calc ∑ j : Fin k, α j * f.1 j 0
        = ∑ j : Fin k, α j * f.1 i 0 := Finset.sum_congr rfl fun j _ ↦ by rw [f.2 j i]
      _ = (∑ j : Fin k, α j) * f.1 i 0 := (Finset.sum_mul _ _ _).symm
      _ = f.1 i 0 := by rw [hsum, one_mul]
  rw [hs]; ring

/-- Additivity of `walshNegBranch` in `f`. -/
theorem walshNegBranch_add (α : Fin k → ℝ) (f₁ f₂ : FkSpace k) (i : Fin k) :
    walshNegBranch α (f₁ + f₂) i = walshNegBranch α f₁ i + walshNegBranch α f₂ i := by
  ext x; simp [mul_add, Finset.sum_add_distrib]; ring

/-- Scalar homogeneity of `walshNegBranch` in `f`. -/
theorem walshNegBranch_smul (α : Fin k → ℝ) (r : ℝ) (f : FkSpace k) (i : Fin k) :
    walshNegBranch α (r • f) i = r • walshNegBranch α f i := by
  ext x
  simp only [walshNegBranch_apply, Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul]
  have hs : ∑ j : Fin k, α j * (r * f j x) = r * ∑ j : Fin k, α j * f j x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hs]; ring

/-- Sup-norm bound on `walshNegBranch`: `‖walshNegBranch α f i‖ ≤ 3 * ‖f‖` when `α j ≥ 0` and
`∑ j, α j = 1`. -/
theorem norm_walshNegBranch_le {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i) (hsum : ∑ j : Fin k, α j = 1)
    (f : FkSpace k) (i : Fin k) :
    ‖walshNegBranch α f i‖ ≤ 3 * ‖f‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg f))]
  intro x
  rw [Real.norm_eq_abs, walshNegBranch_apply]
  have hsum_bound : |∑ j : Fin k, α j * f j x| ≤ ‖f‖ := by
    calc |∑ j : Fin k, α j * f j x|
        ≤ ∑ j : Fin k, |α j * f j x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin k, α j * ‖f‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hα j)]
          exact mul_le_mul_of_nonneg_left
            (((f j).norm_coe_le_norm x).trans (norm_le_pi_norm f j)) (hα j)
      _ = ‖f‖ := by rw [← Finset.sum_mul, hsum, one_mul]
  have hfi : |f i x| ≤ ‖f‖ := ((f i).norm_coe_le_norm x).trans (norm_le_pi_norm f i)
  calc |2 * (∑ j : Fin k, α j * f j x) - f i x|
      ≤ |2 * (∑ j : Fin k, α j * f j x)| + |f i x| := abs_sub _ _
    _ = 2 * |∑ j : Fin k, α j * f j x| + |f i x| := by
        rw [abs_mul, abs_of_pos two_pos]
    _ ≤ 3 * ‖f‖ := by linarith

private lemma walshNegBranch_norm_le_of_sum {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ j : Fin k, α j = 1) (f : F0Submodule k) (i : Fin k) :
    ‖walshNegBranch α (f : FkSpace k) i‖ ≤ 3 * ‖f‖ :=
  norm_walshNegBranch_le hα hsum (f : FkSpace k) i

/-- Lord Kelvin extension operator `E₀ : F0Submodule k →L[ℝ] GkSpace k` for Walsh's non-sticky
process, extending `f_i` onto `(-∞, 0]` via `\eqref{coc:2}`. -/
def walshKelvinExtensionOp {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i) (hsum : ∑ j : Fin k, α j = 1) :
    F0Submodule k →L[ℝ] GkSpace k :=
  LinearMap.mkContinuous
    { toFun := fun f i ↦
        gluedEReal (f.1 i) (walshNegBranch α (f : FkSpace k) i) (walshNegBranch_zero hsum f i).symm
      map_add' := fun f₁ f₂ ↦ funext fun i ↦ ContinuousMap.ext fun x ↦ by
        cases x using EReal.rec with
        | bot => simp [walshNegBranch_add]
        | top => simp
        | coe y =>
            rcases le_or_gt 0 y with hy | hy
            · simp [gluedEReal_of_nonneg _ _ _ hy]
            · have hy' : 0 ≤ -y := neg_nonneg.mpr hy.le
              have hneg : (y : EReal) = ((-(-y) : ℝ) : EReal) := by simp
              rw [hneg, gluedEReal_neg_of_nonneg _ _ _ hy', Pi.add_apply, ContinuousMap.add_apply,
                gluedEReal_neg_of_nonneg _ _ _ hy', gluedEReal_neg_of_nonneg _ _ _ hy']
              simp [walshNegBranch_add]
      map_smul' := fun r f ↦ funext fun i ↦ ContinuousMap.ext fun x ↦ by
        cases x using EReal.rec with
        | bot => simp [walshNegBranch_smul]
        | top => simp
        | coe y =>
            rcases le_or_gt 0 y with hy | hy
            · simp [gluedEReal_of_nonneg _ _ _ hy]
            · have hy' : 0 ≤ -y := neg_nonneg.mpr hy.le
              have hneg : (y : EReal) = ((-(-y) : ℝ) : EReal) := by simp
              rw [RingHom.id_apply, hneg, gluedEReal_neg_of_nonneg _ _ _ hy', Pi.smul_apply,
                ContinuousMap.smul_apply, gluedEReal_neg_of_nonneg _ _ _ hy']
              simp [walshNegBranch_smul] }
    3
    (fun f ↦ by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg f))]
      intro i
      rw [ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg f))]
      intro x
      change ‖gluedEReal (f.1 i) (walshNegBranch α (f : FkSpace k) i)
          (walshNegBranch_zero hsum f i).symm x‖ ≤ 3 * ‖f‖
      have hpos_le : ∀ z : ℝ≥0∞, ‖f.1 i z‖ ≤ 3 * ‖f‖ := fun z ↦
        (((f.1 i).norm_coe_le_norm z).trans (norm_le_pi_norm (f : FkSpace k) i)).trans
          (by change ‖f‖ ≤ 3 * ‖f‖; linarith [norm_nonneg f])
      have hneg_le : ∀ z : ℝ≥0∞, ‖walshNegBranch α (f : FkSpace k) i z‖ ≤ 3 * ‖f‖ := fun z ↦
        ((walshNegBranch α (f : FkSpace k) i).norm_coe_le_norm z).trans
          (walshNegBranch_norm_le_of_sum hα hsum f i)
      cases x using EReal.rec with
      | bot => simpa only [gluedEReal_bot] using hneg_le ⊤
      | top => simpa only [gluedEReal_top] using hpos_le ⊤
      | coe y =>
          rcases le_or_gt 0 y with hy | hy
          · simpa only [gluedEReal_of_nonneg _ _ _ hy] using hpos_le (ENNReal.ofReal y)
          · have hy' : 0 ≤ -y := neg_nonneg.mpr hy.le
            have hneg : (y : EReal) = ((-(-y) : ℝ) : EReal) := by simp
            rw [hneg, gluedEReal_neg_of_nonneg _ _ _ hy']
            exact hneg_le (ENNReal.ofReal (-y)))

/-- Evaluation of `walshKelvinExtensionOp` on nonnegative real points `0 ≤ x`. -/
@[simp, grind =]
theorem walshKelvinExtensionOp_apply_nonneg {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ j : Fin k, α j = 1) (f : F0Submodule k) (i : Fin k) {x : ℝ} (hx : 0 ≤ x) :
    walshKelvinExtensionOp hα hsum f i (x : EReal) = f.1 i (ENNReal.ofReal x) :=
  gluedEReal_of_nonneg (f.1 i) (walshNegBranch α (f : FkSpace k) i)
    (walshNegBranch_zero hsum f i).symm hx

/-- Evaluation of `walshKelvinExtensionOp` on nonpositive real points `-x` (`0 ≤ x`). -/
theorem walshKelvinExtensionOp_apply_neg_of_nonneg {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ j : Fin k, α j = 1) (f : F0Submodule k) (i : Fin k) {x : ℝ} (hx : 0 ≤ x) :
    walshKelvinExtensionOp hα hsum f i ((-x : ℝ) : EReal) =
      walshNegBranch α (f : FkSpace k) i (ENNReal.ofReal x) :=
  gluedEReal_neg_of_nonneg (f.1 i) (walshNegBranch α (f : FkSpace k) i)
    (walshNegBranch_zero hsum f i).symm hx

/-- Evaluation of `walshKelvinExtensionOp` at `+∞`. -/
@[simp, grind =]
theorem walshKelvinExtensionOp_apply_top {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ j : Fin k, α j = 1) (f : F0Submodule k) (i : Fin k) :
    walshKelvinExtensionOp hα hsum f i ⊤ = f.1 i ⊤ := rfl

/-- Evaluation of `walshKelvinExtensionOp` at `-∞`. -/
@[simp, grind =]
theorem walshKelvinExtensionOp_apply_bot {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ j : Fin k, α j = 1) (f : F0Submodule k) (i : Fin k) :
    walshKelvinExtensionOp hα hsum f i ⊥ = walshNegBranch α (f : FkSpace k) i ⊤ := rfl

/-- Left-inverse property `R (E₀ f) = (f : FkSpace k)`. -/
@[simp, grind =]
theorem restrictionOp_walshKelvinExtensionOp {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ j : Fin k, α j = 1) (f : F0Submodule k) :
    restrictionOp k (walshKelvinExtensionOp hα hsum f) = (f : FkSpace k) :=
  funext fun i ↦ restrictEReal_gluedEReal (f.1 i) (walshNegBranch α (f : FkSpace k) i)
    (walshNegBranch_zero hsum f i).symm

/-- Operator-norm bound `‖walshKelvinExtensionOp hα hsum‖ ≤ 3`. -/
theorem norm_walshKelvinExtensionOp_le {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ j : Fin k, α j = 1) :
    ‖walshKelvinExtensionOp hα hsum‖ ≤ 3 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

private lemma toEReal_ofReal_eq {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.ofReal x).toEReal = (x : EReal) := by
  change ((x.toNNReal : ℝ) : EReal) = (x : EReal); rw [Real.coe_toNNReal x hx]

private lemma walshKelvinExtensionOp_involution {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ j : Fin k, α j = 1) (f : F0Submodule k) (z : EReal) :
    (∑ j : Fin k, α j * walshKelvinExtensionOp hα hsum f j (-z) =
      ∑ j : Fin k, α j * walshKelvinExtensionOp hα hsum f j z) ∧
    (∀ i : Fin k, walshKelvinExtensionOp hα hsum f i (-z) =
      2 * (∑ j : Fin k, α j * walshKelvinExtensionOp hα hsum f j z) -
        walshKelvinExtensionOp hα hsum f i z) := by
  let F := walshKelvinExtensionOp hα hsum f
  have hsum_top : ∑ j : Fin k, α j * walshNegBranch α (f : FkSpace k) j ⊤ =
      ∑ j : Fin k, α j * f.1 j ⊤ := by
    simp only [walshNegBranch_apply, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hsum, one_mul]; ring
  cases z using EReal.rec with
  | bot =>
      rw [show -(⊥ : EReal) = ⊤ from rfl]
      refine ⟨hsum_top.symm, fun i ↦ ?_⟩
      simp only [walshKelvinExtensionOp_apply_top, walshKelvinExtensionOp_apply_bot, hsum_top]
      rw [walshNegBranch_apply]; ring
  | top =>
      rw [show -(⊤ : EReal) = ⊥ from rfl]
      refine ⟨hsum_top, fun i ↦ ?_⟩
      simp only [walshKelvinExtensionOp_apply_top, walshKelvinExtensionOp_apply_bot,
        walshNegBranch_apply]
  | coe y =>
      have hneg_y : -(y : EReal) = ((-y : ℝ) : EReal) := (EReal.coe_neg y).symm
      rw [hneg_y]
      rcases le_or_gt 0 y with hy | hy
      · have hsy : ∑ j : Fin k, α j * walshNegBranch α (f : FkSpace k) j (ENNReal.ofReal y) =
            ∑ j : Fin k, α j * f.1 j (ENNReal.ofReal y) := by
          simp only [walshNegBranch_apply, mul_sub, Finset.sum_sub_distrib]
          rw [← Finset.sum_mul, hsum, one_mul]; ring
        refine ⟨?_, fun i ↦ ?_⟩
        · simpa only [walshKelvinExtensionOp_apply_nonneg hα hsum f _ hy,
            walshKelvinExtensionOp_apply_neg_of_nonneg hα hsum f _ hy] using hsy
        · simp only [walshKelvinExtensionOp_apply_nonneg hα hsum f _ hy,
            walshKelvinExtensionOp_apply_neg_of_nonneg hα hsum f _ hy, walshNegBranch_apply]
      · have hy' : 0 ≤ -y := neg_nonneg.mpr hy.le
        have hsy : ∑ j : Fin k, α j * walshNegBranch α (f : FkSpace k) j (ENNReal.ofReal (-y)) =
            ∑ j : Fin k, α j * f.1 j (ENNReal.ofReal (-y)) := by
          simp only [walshNegBranch_apply, mul_sub, Finset.sum_sub_distrib]
          rw [← Finset.sum_mul, hsum, one_mul]; ring
        have hy_rew : (y : EReal) = ((-(-y) : ℝ) : EReal) := by simp
        refine ⟨?_, fun i ↦ ?_⟩
        · have hsum_pos : ∑ j : Fin k, α j * F j ((-y : ℝ) : EReal) =
              ∑ j : Fin k, α j * f.1 j (ENNReal.ofReal (-y)) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [walshKelvinExtensionOp_apply_nonneg hα hsum f j hy']
          have hsum_neg : ∑ j : Fin k, α j * F j (y : EReal) =
              ∑ j : Fin k, α j * walshNegBranch α (f : FkSpace k) j (ENNReal.ofReal (-y)) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [hy_rew, walshKelvinExtensionOp_apply_neg_of_nonneg hα hsum f j hy']
          exact hsum_pos.trans (hsy.symm.trans hsum_neg.symm)
        · have hneg := walshKelvinExtensionOp_apply_neg_of_nonneg hα hsum f i hy'
          rw [← hy_rew] at hneg
          have hpos := walshKelvinExtensionOp_apply_nonneg hα hsum f i hy'
          have hsum' : ∑ j : Fin k, α j * F j (y : EReal) =
              ∑ j : Fin k, α j * f.1 j (ENNReal.ofReal (-y)) := by
            refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsy
            have hj := walshKelvinExtensionOp_apply_neg_of_nonneg hα hsum f j hy'
            rw [← hy_rew] at hj
            change α j * F j (y : EReal) = _
            rw [hj]
          change F i ((-y : ℝ) : EReal) = 2 * (∑ j : Fin k, α j * F j (y : EReal)) - F i (y : EReal)
          rw [hpos, hneg, hsum', walshNegBranch_apply]; ring

private lemma translateEReal_neg (t : ℝ) (z : EReal) :
    translateEReal t (-z) = -translateEReal (-t) z := by
  cases z using EReal.rec with
  | bot => rfl
  | top => rfl
  | coe y =>
      change ((-y + t : ℝ) : EReal) = -((y + -t : ℝ) : EReal)
      rw [show ((-y + t : ℝ) : EReal) = ((-(y + -t) : ℝ) : EReal) by congr 1; ring]; rfl

/-- Symmetry of `productCosineFamily k s (walshKelvinExtensionOp hα hsum f)` under negation on
`EReal`. -/
private lemma productCosineFamily_walshKelvin_neg {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ j : Fin k, α j = 1) (f : F0Submodule k) (s : ℝ) (i : Fin k) (z : EReal) :
    productCosineFamily k s (walshKelvinExtensionOp hα hsum f) i (-z) =
      2 * (∑ j : Fin k, α j * productCosineFamily k s (walshKelvinExtensionOp hα hsum f) j z) -
        productCosineFamily k s (walshKelvinExtensionOp hα hsum f) i z := by
  let F := walshKelvinExtensionOp hα hsum f
  simp only [productCosineFamily_apply, basicCosineFamily_apply]
  rw [translateEReal_neg s z, translateEReal_neg (-s) z, neg_neg s]
  rw [(walshKelvinExtensionOp_involution hα hsum f (translateEReal (-s) z)).2 i,
    (walshKelvinExtensionOp_involution hα hsum f (translateEReal s z)).2 i]
  have hs1 : ∑ j : Fin k, α j * ((1 / 2 : ℝ) *
      (F j (translateEReal s z) + F j (translateEReal (-s) z))) =
      (1 / 2 : ℝ) * (∑ j : Fin k, α j * F j (translateEReal s z) +
        ∑ j : Fin k, α j * F j (translateEReal (-s) z)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  change (1 / 2 : ℝ) * (_ + _) = 2 * ∑ j : Fin k, α j * ((1 / 2 : ℝ) *
      (F j (translateEReal s z) + F j (translateEReal (-s) z))) -
      (1 / 2 : ℝ) * (F i (translateEReal s z) + F i (translateEReal (-s) z))
  rw [hs1]; ring

/-- For every `s : ℝ` and `f : F0Submodule k`, `R (C_D(s) (E₀ f))` lies in `F0Submodule k`. -/
theorem restrictionOp_productCosineFamily_walshKelvin_mem_F0Submodule {α : Fin k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsum : ∑ j : Fin k, α j = 1) (f : F0Submodule k) (s : ℝ) :
    restrictionOp k (productCosineFamily k s (walshKelvinExtensionOp hα hsum f)) ∈
      F0Submodule k := by
  intro i₁ i₂
  have heq (i : Fin k) :
      restrictionOp k (productCosineFamily k s (walshKelvinExtensionOp hα hsum f)) i 0 =
        ∑ j : Fin k, α j *
          productCosineFamily k s (walshKelvinExtensionOp hα hsum f) j (0 : EReal) := by
    have h0 := productCosineFamily_walshKelvin_neg hα hsum f s i (0 : EReal)
    rw [neg_zero] at h0
    rw [restrictionOp_apply, ENNReal.toEReal_zero]
    linarith
  rw [heq i₁, heq i₂]

/-- Algebraic Kelvin invariance `C_D(s) (E₀ f) = E₀ (R (C_D(s) (E₀ f)))` for all `s : ℝ` and
`f : F0Submodule k`. -/
theorem productCosineFamily_walshKelvinExtensionOp_eq {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ j : Fin k, α j = 1) (f : F0Submodule k) (s : ℝ) :
    productCosineFamily k s (walshKelvinExtensionOp hα hsum f) =
      walshKelvinExtensionOp hα hsum
        ⟨restrictionOp k (productCosineFamily k s (walshKelvinExtensionOp hα hsum f)),
          restrictionOp_productCosineFamily_walshKelvin_mem_F0Submodule hα hsum f s⟩ := by
  ext i x
  let G := productCosineFamily k s (walshKelvinExtensionOp hα hsum f)
  let Rg : F0Submodule k :=
    ⟨restrictionOp k G, restrictionOp_productCosineFamily_walshKelvin_mem_F0Submodule hα hsum f s⟩
  have hneg_R (z : ℝ≥0∞) : G i (-z.toEReal) = walshNegBranch α (Rg : FkSpace k) i z := by
    rw [walshNegBranch_apply]
    exact productCosineFamily_walshKelvin_neg hα hsum f s i z.toEReal
  cases x using EReal.rec with
  | top =>
      have ht := walshKelvinExtensionOp_apply_top hα hsum Rg i
      simpa only [G, Rg, EReal.coe_ennreal_top, restrictionOp_apply] using ht.symm
  | bot =>
      rw [walshKelvinExtensionOp_apply_bot, ← hneg_R ⊤]
      simp [G]
  | coe y =>
      rcases le_or_gt 0 y with hy | hy
      · rw [walshKelvinExtensionOp_apply_nonneg hα hsum Rg i hy]
        change G i (y : EReal) = restrictionOp k G i (ENNReal.ofReal y)
        rw [restrictionOp_apply, toEReal_ofReal_eq hy]
      · have hy' : 0 ≤ -y := neg_nonneg.mpr hy.le
        have hneg : (y : EReal) = ((-(-y) : ℝ) : EReal) := by simp
        rw [hneg, walshKelvinExtensionOp_apply_neg_of_nonneg hα hsum Rg i hy',
          ← hneg_R (ENNReal.ofReal (-y))]
        change G i ((-(-y) : ℝ) : EReal) = G i (-(ENNReal.ofReal (-y)).toEReal)
        rw [toEReal_ofReal_eq hy', ← EReal.coe_neg (-y)]

/-- Completeness of the closed subspace `F0Submodule k`. -/
scoped instance instCompleteSpaceF0Submodule (k : ℕ) : CompleteSpace (F0Submodule k) :=
  (isClosed_F0Submodule k).completeSpace_coe

/-- **Theorem 5.1(c) (`\label{coc:thm1}`, `\eqref{coc:1}`–`\eqref{coc:2}`)**: the strongly
continuous cosine family on $\mathfrak{F}_k^0$ defined by
$\mathrm{Cos}_{A^{\mathrm{sp}}_{0,\alpha}}(t) f = R C_D(t) E_0 f$ for nonnegative weights
$\alpha$ summing to $1$. -/
def walshCosineFamily {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i) (hsum : ∑ j : Fin k, α j = 1) :
    StronglyContinuousCosineFamily (F0Submodule k) where
  toFun t :=
    LinearMap.mkContinuous
      { toFun := fun f ↦
          ⟨restrictionOp k (productCosineFamily k t (walshKelvinExtensionOp hα hsum f)),
            restrictionOp_productCosineFamily_walshKelvin_mem_F0Submodule hα hsum f t⟩
        map_add' := fun f₁ f₂ ↦ Subtype.ext (by simp [map_add])
        map_smul' := fun r f ↦ Subtype.ext (by simp [map_smul]) }
      3
      (fun f ↦ by
        change ‖restrictionOp k (productCosineFamily k t (walshKelvinExtensionOp hα hsum f))‖ ≤
          3 * ‖f‖
        calc ‖restrictionOp k (productCosineFamily k t (walshKelvinExtensionOp hα hsum f))‖
            ≤ ‖restrictionOp k‖ *
                ‖productCosineFamily k t (walshKelvinExtensionOp hα hsum f)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * (1 * ‖walshKelvinExtensionOp hα hsum f‖) := by
              gcongr
              · exact norm_restrictionOp_le k
              · exact (productCosineFamily_hasUniformBound k).norm_apply_le t _
          _ = ‖walshKelvinExtensionOp hα hsum f‖ := by ring
          _ ≤ ‖walshKelvinExtensionOp hα hsum‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 3 * ‖f‖ := by
              gcongr; exact norm_walshKelvinExtensionOp_le hα hsum)
  map_zero' := ContinuousLinearMap.ext fun f ↦ Subtype.ext <| by
    change restrictionOp k (productCosineFamily k 0 (walshKelvinExtensionOp hα hsum f)) =
      (f : FkSpace k)
    rw [(productCosineFamily k).map_zero_apply]
    exact restrictionOp_walshKelvinExtensionOp hα hsum f
  dAlembert' t s := ContinuousLinearMap.ext fun f ↦ Subtype.ext <| by
    have hinv := productCosineFamily_walshKelvinExtensionOp_eq hα hsum f s
    have hstep : restrictionOp k (productCosineFamily k t (walshKelvinExtensionOp hα hsum
          ⟨restrictionOp k (productCosineFamily k s (walshKelvinExtensionOp hα hsum f)),
            restrictionOp_productCosineFamily_walshKelvin_mem_F0Submodule hα hsum f s⟩)) =
        restrictionOp k (productCosineFamily k t
          (productCosineFamily k s (walshKelvinExtensionOp hα hsum f))) := by
      rw [← hinv]
    change (2 : ℕ) • restrictionOp k (productCosineFamily k t (walshKelvinExtensionOp hα hsum
          ⟨restrictionOp k (productCosineFamily k s (walshKelvinExtensionOp hα hsum f)),
            restrictionOp_productCosineFamily_walshKelvin_mem_F0Submodule hα hsum f s⟩)) =
      restrictionOp k (productCosineFamily k (t + s) (walshKelvinExtensionOp hα hsum f)) +
        restrictionOp k (productCosineFamily k (t - s) (walshKelvinExtensionOp hα hsum f))
    rw [hstep, ← map_add, ← (productCosineFamily k).dAlembert_apply t s, map_smul,
      two_smul, two_smul]
  continuous_apply' f :=
    ((restrictionOp k).continuous.comp
      ((productCosineFamily k).continuous_apply (walshKelvinExtensionOp hα hsum f))).subtype_mk _

/-- Abstract Kelvin formula `\eqref{coc:1}` for `walshCosineFamily`. -/
@[simp, grind =]
theorem walshCosineFamily_apply {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i) (hsum : ∑ j : Fin k, α j = 1)
    (t : ℝ) (f : F0Submodule k) :
    (walshCosineFamily hα hsum t f : FkSpace k) =
      restrictionOp k (productCosineFamily k t (walshKelvinExtensionOp hα hsum f)) := rfl

/-- Uniform operator-norm bound `‖walshCosineFamily hα hsum t‖ ≤ 3` for all `t : ℝ`. -/
theorem walshCosineFamily_hasUniformBound {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ j : Fin k, α j = 1) : (walshCosineFamily hα hsum).HasUniformBound 3 := by
  rw [StronglyContinuousCosineFamily.hasUniformBound_iff]
  refine ⟨by norm_num, fun t ↦ ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f ↦ ?_⟩
  change ‖(walshCosineFamily hα hsum t f : FkSpace k)‖ ≤ 3 * ‖f‖
  rw [walshCosineFamily_apply]
  calc ‖restrictionOp k (productCosineFamily k t (walshKelvinExtensionOp hα hsum f))‖
      ≤ ‖restrictionOp k‖ *
          ‖productCosineFamily k t (walshKelvinExtensionOp hα hsum f)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (1 * ‖walshKelvinExtensionOp hα hsum f‖) := by
        gcongr
        · exact norm_restrictionOp_le k
        · exact (productCosineFamily_hasUniformBound k).norm_apply_le t _
    _ = ‖walshKelvinExtensionOp hα hsum f‖ := by ring
    _ ≤ ‖walshKelvinExtensionOp hα hsum‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 3 * ‖f‖ := by gcongr; exact norm_walshKelvinExtensionOp_le hα hsum

private lemma isHalfLineC2_walshNegBranch {α : Fin k → ℝ} {f : F0Submodule k}
    (hf : ∀ i : Fin k, IsHalfLineC2 (f.1 i)) (i : Fin k) :
    IsHalfLineC2 (walshNegBranch α (f : FkSpace k) i) := by
  have hproj_c2 : IsHalfLineC2 (walshProj α (f : FkSpace k) i) := by
    have heq : walshProj α (f : FkSpace k) i = ∑ j : Fin k, α j • f.1 j := by
      ext x; simp [walshProj_apply]
    rw [heq]
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact isHalfLineC2_zero
    | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact isHalfLineC2_add (isHalfLineC2_smul (hf a) (α a)) ih
  have hneg : walshNegBranch α (f : FkSpace k) i =
      (2 : ℝ) • walshProj α (f : FkSpace k) i + (-1 : ℝ) • f.1 i := by
    ext x; simp [walshNegBranch_apply, sub_eq_add_neg]
  rw [hneg]
  exact isHalfLineC2_add (isHalfLineC2_smul hproj_c2 2) (isHalfLineC2_smul (hf i) (-1))

private lemma halfLineDeriv_walshNegBranch_of_c2 {α : Fin k → ℝ} {f : F0Submodule k}
    (hf : ∀ i : Fin k, IsHalfLineC2 (f.1 i)) (i : Fin k) {x : ℝ} (hx : 0 ≤ x) :
    halfLineDeriv (walshNegBranch α (f : FkSpace k) i) x =
      2 * (∑ j : Fin k, α j * halfLineDeriv (f.1 j) x) - halfLineDeriv (f.1 i) x := by
  let S : C(ℝ≥0∞, ℝ) := ∑ j : Fin k, α j • f.1 j
  have hS_deriv (s : Finset (Fin k)) :
      IsHalfLineC2 (∑ j ∈ s, α j • f.1 j) ∧
        halfLineDeriv (∑ j ∈ s, α j • f.1 j) x = ∑ j ∈ s, α j * halfLineDeriv (f.1 j) x := by
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        refine ⟨isHalfLineC2_zero, ?_⟩
        rw [← ContinuousMap.const_zero, halfLineDeriv_const 0 x hx]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        refine ⟨isHalfLineC2_add (isHalfLineC2_smul (hf a) (α a)) ih.1, ?_⟩
        rw [halfLineDeriv_add (isHalfLineC2_smul (hf a) (α a)) ih.1 hx,
          halfLineDeriv_smul (hf a) (α a) hx, ih.2]
  have hSc2 := (hS_deriv Finset.univ).1
  have hneg : walshNegBranch α (f : FkSpace k) i = (2 : ℝ) • S + (-1 : ℝ) • f.1 i := by
    ext y; simp [S, walshNegBranch_apply, sub_eq_add_neg]
  rw [hneg, halfLineDeriv_add (isHalfLineC2_smul hSc2 2) (isHalfLineC2_smul (hf i) (-1)) hx,
    halfLineDeriv_smul hSc2 2 hx, halfLineDeriv_smul (hf i) (-1) hx, (hS_deriv Finset.univ).2]
  ring

private lemma halfLineSecondDeriv_walshNegBranch_of_c2 {α : Fin k → ℝ} {f : F0Submodule k}
    (hf : ∀ i : Fin k, IsHalfLineC2 (f.1 i)) (i : Fin k) {x : ℝ} (hx : 0 ≤ x) :
    halfLineSecondDeriv (walshNegBranch α (f : FkSpace k) i) x =
      2 * (∑ j : Fin k, α j * halfLineSecondDeriv (f.1 j) x) - halfLineSecondDeriv (f.1 i) x := by
  let S : C(ℝ≥0∞, ℝ) := ∑ j : Fin k, α j • f.1 j
  have hS_d2 (s : Finset (Fin k)) :
      IsHalfLineC2 (∑ j ∈ s, α j • f.1 j) ∧
        halfLineSecondDeriv (∑ j ∈ s, α j • f.1 j) x =
          ∑ j ∈ s, α j * halfLineSecondDeriv (f.1 j) x := by
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        refine ⟨isHalfLineC2_zero, ?_⟩
        rw [← ContinuousMap.const_zero, halfLineSecondDeriv_const 0 x hx]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        refine ⟨isHalfLineC2_add (isHalfLineC2_smul (hf a) (α a)) ih.1, ?_⟩
        rw [halfLineSecondDeriv_add (isHalfLineC2_smul (hf a) (α a)) ih.1 hx,
          halfLineSecondDeriv_smul (hf a) (α a) hx, ih.2]
  have hSc2 := (hS_d2 Finset.univ).1
  have hneg : walshNegBranch α (f : FkSpace k) i = (2 : ℝ) • S + (-1 : ℝ) • f.1 i := by
    ext y; simp [S, walshNegBranch_apply, sub_eq_add_neg]
  rw [hneg,
    halfLineSecondDeriv_add (isHalfLineC2_smul hSc2 2) (isHalfLineC2_smul (hf i) (-1)) hx,
    halfLineSecondDeriv_smul hSc2 2 hx, halfLineSecondDeriv_smul (hf i) (-1) hx,
    (hS_d2 Finset.univ).2]
  ring

/-- Every `f ∈ D(A^{sp}_{0, α})` maps under `walshKelvinExtensionOp` into
`(productCosineFamily k).domain`. -/
theorem walshKelvinExtensionOp_mem_productCosineFamily_domain {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ j : Fin k, α j = 1) {f : F0Submodule k} (hf : f ∈ (walshGenerator k 0 α).domain) :
    walshKelvinExtensionOp hα hsum f ∈ (productCosineFamily k).domain := by
  rw [walshGenerator_domain, mem_walshDomain_iff] at hf
  rw [mem_productCosineFamily_domain_iff]
  intro i
  refine gluedEReal_mem_laplacianEReal_domain (hf.1 i) (isHalfLineC2_walshNegBranch hf.1 i)
    (walshNegBranch_zero hsum f i).symm ?_ ?_
  · rw [halfLineDeriv_walshNegBranch_of_c2 hf.1 i le_rfl]
    have hbc := hf.2.2 i
    rw [zero_mul] at hbc
    rw [← hbc]; ring
  · rw [halfLineSecondDeriv_walshNegBranch_of_c2 hf.1 i le_rfl]
    have hs2 : ∑ j : Fin k, α j * halfLineSecondDeriv (f.1 j) 0 =
        halfLineSecondDeriv (f.1 i) 0 := by
      calc ∑ j : Fin k, α j * halfLineSecondDeriv (f.1 j) 0
          = ∑ j : Fin k, α j * halfLineSecondDeriv (f.1 i) 0 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hf.2.1 j i]
        _ = (∑ j : Fin k, α j) * halfLineSecondDeriv (f.1 i) 0 := (Finset.sum_mul _ _ _).symm
        _ = halfLineSecondDeriv (f.1 i) 0 := by rw [hsum, one_mul]
    rw [hs2]; ring

/-- **Theorem 5.1(c) (`\label{coc:thm1}`, generator identification)**: for any `1 ≤ k`,
`α_i ≥ 0`, and `∑ i, α_i = 1`, the generator of `walshCosineFamily hα hsum` equals
`walshGenerator k 0 α`. -/
theorem walshCosineFamily_generator_eq (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ j : Fin k, α j = 1) :
    (walshCosineFamily hα hsum).generator = walshGenerator k 0 α := by
  have hsum0 : (0 : ℝ) + ∑ j : Fin k, α j = 1 := by simpa using hsum
  have hle : walshGenerator k 0 α ≤ (walshCosineFamily hα hsum).generator := by
    refine ⟨fun f hf ↦ ?_, fun f₁ f₂ h12 ↦ ?_⟩
    · have hE := walshKelvinExtensionOp_mem_productCosineFamily_domain hα hsum hf
      have hElam : walshKelvinExtensionOp hα hsum f ∈ (productCosineFamily k).generator.domain := by
        rwa [(productCosineFamily k).generator_domain]
      have hgenlim :=
        (productCosineFamily k).hasGeneratorLimit_generator ⟨walshKelvinExtensionOp hα hsum f, hE⟩
      have hRlim := ((restrictionOp k).continuous.tendsto _).comp hgenlim
      have hval_eq :
          restrictionOp k ((productCosineFamily k).generator ⟨walshKelvinExtensionOp hα hsum f,
            hElam⟩) = (walshGenerator k 0 α ⟨f, hf⟩ : FkSpace k) := by
        ext i x
        rw [walshGenerator_apply, restrictionOp_apply]
        change restrictEReal ((productCosineFamily k).generator
            ⟨walshKelvinExtensionOp hα hsum f, hElam⟩ i) x = halfLineLaplacian (hf.1 i) x
        rw [productCosineFamily_generator_apply k ⟨walshKelvinExtensionOp hα hsum f, hE⟩ i,
          ← halfLineLaplacian_restrictEReal
            ((mem_productCosineFamily_domain_iff k _).mp hE i)]
        have hreq : restrictEReal (walshKelvinExtensionOp hα hsum f i) = f.1 i :=
          congrFun (restrictionOp_walshKelvinExtensionOp hα hsum f) i
        exact congrArg (fun φ : C(ℝ≥0∞, ℝ) ↦ φ x)
          (halfLineLaplacian_eq _ fun y hy ↦ by rw [halfLineLaplacian_ofReal _ hy, hreq])
      rw [hval_eq] at hRlim
      have hF0lim : Tendsto
          (fun t : ℝ ↦ (2 / t ^ 2) • (walshCosineFamily hα hsum t f - f))
          (𝓝[≠] 0) (𝓝 (walshGenerator k 0 α ⟨f, hf⟩)) := by
        refine tendsto_subtype_rng.mpr (hRlim.congr fun t ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [map_smul, map_sub, restrictionOp_walshKelvinExtensionOp]
        rfl
      rw [(walshCosineFamily hα hsum).generator_domain,
        (walshCosineFamily hα hsum).mem_domain_iff]
      exact ⟨walshGenerator k 0 α ⟨f, hf⟩, hF0lim⟩
    · have hE := walshKelvinExtensionOp_mem_productCosineFamily_domain hα hsum f₁.2
      have hElam : walshKelvinExtensionOp hα hsum f₁.1 ∈ (productCosineFamily k).generator.domain :=
        by rwa [(productCosineFamily k).generator_domain]
      have hgenlim := (productCosineFamily k).hasGeneratorLimit_generator
        ⟨walshKelvinExtensionOp hα hsum f₁.1, hE⟩
      have hRlim := ((restrictionOp k).continuous.tendsto _).comp hgenlim
      have hval_eq :
          restrictionOp k ((productCosineFamily k).generator
            ⟨walshKelvinExtensionOp hα hsum f₁.1, hElam⟩) =
          (walshGenerator k 0 α f₁ : FkSpace k) := by
        ext i x
        rw [walshGenerator_apply, restrictionOp_apply]
        change restrictEReal ((productCosineFamily k).generator
            ⟨walshKelvinExtensionOp hα hsum f₁.1, hElam⟩ i) x = halfLineLaplacian (f₁.2.1 i) x
        rw [productCosineFamily_generator_apply k ⟨walshKelvinExtensionOp hα hsum f₁.1, hE⟩ i,
          ← halfLineLaplacian_restrictEReal
            ((mem_productCosineFamily_domain_iff k _).mp hE i)]
        have hreq : restrictEReal (walshKelvinExtensionOp hα hsum f₁.1 i) = f₁.1.1 i :=
          congrFun (restrictionOp_walshKelvinExtensionOp hα hsum f₁.1) i
        exact congrArg (fun φ : C(ℝ≥0∞, ℝ) ↦ φ x)
          (halfLineLaplacian_eq _ fun y hy ↦ by rw [halfLineLaplacian_ofReal _ hy, hreq])
      rw [hval_eq] at hRlim
      have hF0lim : Tendsto
          (fun t : ℝ ↦ (2 / t ^ 2) • (walshCosineFamily hα hsum t f₁.1 - f₁.1))
          (𝓝[≠] 0) (𝓝 (walshGenerator k 0 α f₁)) := by
        refine tendsto_subtype_rng.mpr (hRlim.congr fun t ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [map_smul, map_sub, restrictionOp_walshKelvinExtensionOp]
        rfl
      have hf2_mem : (f₁ : F0Submodule k) ∈ (walshCosineFamily hα hsum).domain := by
        rw [← (walshCosineFamily hα hsum).generator_domain]
        exact h12 ▸ f₂.2
      have hf2_eq : f₂ = ⟨(f₁ : F0Submodule k), by
          rw [(walshCosineFamily hα hsum).generator_domain]; exact hf2_mem⟩ :=
        Subtype.ext h12.symm
      rw [hf2_eq]
      exact ((walshCosineFamily hα hsum).generator_apply_eq_of_tendsto hf2_mem hF0lim).symm
  have hM := walshCosineFamily_hasUniformBound hα hsum
  have hb := (walshCosineFamily hα hsum).weierstrassSemigroup_hasGrowthBound hM
  have hgenW := (walshCosineFamily hα hsum).weierstrassSemigroup_generator_eq hM
  have hsurj : Function.Surjective fun f : (walshGenerator k 0 α).domain ↦
      (1 : ℝ) • (f : F0Submodule k) - walshGenerator k 0 α f := fun g ↦
    ⟨⟨walshResolventFun hk 0 α one_pos g,
        walshResolventFun_mem_domain hk le_rfl hα hsum0 one_pos g⟩,
      smul_sub_walshGenerator_resolventFun hk le_rfl hα hsum0 one_pos g⟩
  have heq := ((walshCosineFamily hα hsum).weierstrassSemigroup hM
    ).generator_eq_of_le_of_surjective hb zero_lt_one (hgenW.symm ▸ hle) hsurj
  exact (hgenW ▸ heq).symm

/-- The Weierstrass semigroup associated with `walshCosineFamily hα hsum` coincides with Walsh's
non-sticky Feller semigroup `walshF0Semigroup` on `F0Submodule k`. -/
theorem walshCosineFamily_weierstrassSemigroup_eq (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsum : ∑ j : Fin k, α j = 1) :
    (walshCosineFamily hα hsum).weierstrassSemigroup (walshCosineFamily_hasUniformBound hα hsum) =
      (walshF0Semigroup hk le_rfl hα (by simpa using hsum)).toStronglyContinuousSemigroup :=
  StronglyContinuousSemigroup.eq_of_generator_eq <| by
    rw [(walshCosineFamily hα hsum).weierstrassSemigroup_generator_eq,
      walshCosineFamily_generator_eq hk hα hsum,
      walshF0Semigroup_generator_eq hk le_rfl hα (by simpa using hsum)]

/-- Isometric realization of `walshCosineFamily hα hsum` on $C(K_{1,k})$ via
`starGraphContinuousEquivF0 hk`. -/
def walshStarGraphCosineFamily (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ j : Fin k, α j = 1) :
    StronglyContinuousCosineFamily C(StarGraph k, ℝ) :=
  StronglyContinuousCosineFamily.ofKelvin (walshCosineFamily hα hsum)
    ((starGraphContinuousEquivF0 hk).symm.toContinuousLinearEquiv :
      F0Submodule k →L[ℝ] C(StarGraph k, ℝ))
    ((starGraphContinuousEquivF0 hk).toContinuousLinearEquiv :
      C(StarGraph k, ℝ) →L[ℝ] F0Submodule k)
    (ContinuousLinearMap.ext fun f ↦ by simp)
    (fun s ↦ ContinuousLinearMap.ext fun f ↦ by simp)

/-- Pointwise evaluation of `walshStarGraphCosineFamily`. -/
@[simp, grind =]
theorem walshStarGraphCosineFamily_apply (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ j : Fin k, α j = 1) (t : ℝ) (f : C(StarGraph k, ℝ)) :
    walshStarGraphCosineFamily hk hα hsum t f =
      (starGraphContinuousEquivF0 hk).symm
        (walshCosineFamily hα hsum t (starGraphContinuousEquivF0 hk f)) :=
  StronglyContinuousCosineFamily.ofKelvin_apply _ _ _ _ _ t f

/-- Uniform operator-norm bound `‖walshStarGraphCosineFamily hk hα hsum t‖ ≤ 3`. -/
theorem walshStarGraphCosineFamily_hasUniformBound (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsum : ∑ j : Fin k, α j = 1) :
    (walshStarGraphCosineFamily hk hα hsum).HasUniformBound 3 := by
  rw [StronglyContinuousCosineFamily.hasUniformBound_iff]
  refine ⟨by norm_num, fun t ↦ ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f ↦ ?_⟩
  rw [walshStarGraphCosineFamily_apply, (starGraphContinuousEquivF0 hk).symm.norm_map]
  calc ‖walshCosineFamily hα hsum t (starGraphContinuousEquivF0 hk f)‖
      ≤ 3 * ‖starGraphContinuousEquivF0 hk f‖ :=
        (walshCosineFamily_hasUniformBound hα hsum).norm_apply_le t _
    _ = 3 * ‖f‖ := by rw [(starGraphContinuousEquivF0 hk).norm_map]

/-- **Theorem 5.1(c) on $C(K_{1,k})$**: `walshStarGraphCosineFamily` is generated by
`walshGeneratorOnStarGraph hk 0 α`. -/
theorem walshStarGraphCosineFamily_generator_eq (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ j : Fin k, α j = 1) :
    (walshStarGraphCosineFamily hk hα hsum).generator = walshGeneratorOnStarGraph hk 0 α := by
  have hsum0 : (0 : ℝ) + ∑ j : Fin k, α j = 1 := by simpa using hsum
  let e := starGraphContinuousEquivF0 hk
  let R : F0Submodule k →L[ℝ] C(StarGraph k, ℝ) := e.symm.toContinuousLinearEquiv
  let E : C(StarGraph k, ℝ) →L[ℝ] F0Submodule k := e.toContinuousLinearEquiv
  have hle : walshGeneratorOnStarGraph hk 0 α ≤
      (walshStarGraphCosineFamily hk hα hsum).generator := by
    refine ⟨fun f hf ↦ ?_, fun f₁ f₂ h12 ↦ ?_⟩
    · have hf0 : E f ∈ (walshCosineFamily hα hsum).domain := by
        rw [← (walshCosineFamily hα hsum).generator_domain,
          walshCosineFamily_generator_eq hk hα hsum]
        exact hf
      rw [(walshStarGraphCosineFamily hk hα hsum).generator_domain]
      exact (StronglyContinuousCosineFamily.mem_ofKelvin_domain_of_mem_domain
        (walshCosineFamily hα hsum) R E (ContinuousLinearMap.ext fun g ↦ by simp [R, E])
        (fun s ↦ ContinuousLinearMap.ext fun g ↦ by simp [R, E]) hf0).1
    · have hf0 : E f₁.1 ∈ (walshCosineFamily hα hsum).domain := by
        rw [← (walshCosineFamily hα hsum).generator_domain,
          walshCosineFamily_generator_eq hk hα hsum]
        exact f₁.2
      have hmem := StronglyContinuousCosineFamily.mem_ofKelvin_domain_of_mem_domain
        (walshCosineFamily hα hsum) R E (ContinuousLinearMap.ext fun g ↦ by simp [R, E])
        (fun s ↦ ContinuousLinearMap.ext fun g ↦ by simp [R, E]) hf0
      have hf2_eq : f₂ = ⟨f₁.1, by
          rw [(walshStarGraphCosineFamily hk hα hsum).generator_domain]; exact hmem.1⟩ :=
        Subtype.ext h12.symm
      rw [hf2_eq]
      dsimp only [walshStarGraphCosineFamily]
      rw [hmem.2]
      have hgen_eq := walshCosineFamily_generator_eq hk hα hsum
      have hcongr : ∀ (B : F0Submodule k →ₗ.[ℝ] F0Submodule k)
          (h : (walshCosineFamily hα hsum).generator = B)
          (h1' : E f₁.1 ∈ (walshCosineFamily hα hsum).generator.domain)
          (h2' : E f₁.1 ∈ B.domain),
          (walshCosineFamily hα hsum).generator ⟨E f₁.1, h1'⟩ = B ⟨E f₁.1, h2'⟩ := by
        rintro B rfl h1' h2'; rfl
      change (walshGeneratorOnStarGraph hk 0 α) f₁ =
        R ((walshCosineFamily hα hsum).generator ⟨E f₁.1, _⟩)
      rw [hcongr (walshGenerator k 0 α) hgen_eq _ f₁.2]
      rfl
  have hM := walshStarGraphCosineFamily_hasUniformBound hk hα hsum
  have hb := (walshStarGraphCosineFamily hk hα hsum).weierstrassSemigroup_hasGrowthBound hM
  have hgenW := (walshStarGraphCosineFamily hk hα hsum).weierstrassSemigroup_generator_eq hM
  have hsurj := walshGeneratorOnStarGraph_smul_sub_surjective hk le_rfl hα hsum0 one_pos
  have heq := ((walshStarGraphCosineFamily hk hα hsum).weierstrassSemigroup hM
    ).generator_eq_of_le_of_surjective hb zero_lt_one (hgenW.symm ▸ hle) hsurj
  exact (hgenW ▸ heq).symm

/-- The Weierstrass semigroup associated with `walshStarGraphCosineFamily` coincides with Walsh's
non-sticky Feller semigroup `walshSemigroup` on $C(K_{1,k})$. -/
theorem walshStarGraphCosineFamily_weierstrassSemigroup_eq (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsum : ∑ j : Fin k, α j = 1) :
    (walshStarGraphCosineFamily hk hα hsum).weierstrassSemigroup
        (walshStarGraphCosineFamily_hasUniformBound hk hα hsum) =
      (walshSemigroup hk le_rfl hα (by simpa using hsum)).toStronglyContinuousSemigroup :=
  StronglyContinuousSemigroup.eq_of_generator_eq <| by
    rw [(walshStarGraphCosineFamily hk hα hsum).weierstrassSemigroup_generator_eq,
      walshStarGraphCosineFamily_generator_eq hk hα hsum,
      walshSemigroup_generator_eq hk le_rfl hα (by simpa using hsum)]

/-- **Section 5 remark (line 811)**: every positive Walsh weight vector `α` with `∑ j, α j = 1`
is realized as `walshWeights c` by choosing inverse permeabilities `c i = (α i)⁻¹`. -/
theorem exists_permeability_walshWeights_eq {α : Fin k → ℝ} (hα : ∀ i, 0 < α i)
    (hsum : ∑ j : Fin k, α j = 1) :
    ∃ c : Fin k → ℝ, (∀ i, 0 < c i) ∧ walshWeights c = α := by
  refine ⟨fun i ↦ (α i)⁻¹, fun i ↦ inv_pos.mpr (hα i), funext fun i ↦ ?_⟩
  rw [walshWeights_apply]
  have hs : ∑ j : Fin k, ((α j)⁻¹)⁻¹ = 1 := by simp only [inv_inv, hsum]
  rw [hs, mul_one, inv_inv]

/-- Concrete non-vacuity witness on $k = 3$ rays for `walshCosineFamily`,
`walshStarGraphCosineFamily`, and the inverse-permeability realization remark (`α = ![1/2, 1/3,
1/6]`, `c = ![2, 3, 6]`). -/
theorem exists_walshCosineFamily_witness_fin_three :
    ∃ (α c : Fin 3 → ℝ) (hα : ∀ i, 0 < α i) (hsum : ∑ j : Fin 3, α j = 1),
      (∀ i, 0 < c i) ∧ walshWeights c = α ∧
      (walshCosineFamily (fun i ↦ (hα i).le) hsum).generator = walshGenerator 3 0 α ∧
      (walshStarGraphCosineFamily (by omega : 1 ≤ 3) (fun i ↦ (hα i).le) hsum).generator =
        walshGeneratorOnStarGraph (by omega : 1 ≤ 3) 0 α := by
  let α : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  let c : Fin 3 → ℝ := ![2, 3, 6]
  have hα : ∀ i, 0 < α i := fun i ↦ by fin_cases i <;> norm_num [α]
  have hc : ∀ i, 0 < c i := fun i ↦ by fin_cases i <;> norm_num [c]
  have hsum : ∑ j : Fin 3, α j = 1 := by norm_num [Fin.sum_univ_three, α]
  have hwt : walshWeights c = α := by
    ext i; rw [walshWeights_apply]
    fin_cases i <;> norm_num [Fin.sum_univ_three, α, c]
  exact ⟨α, c, hα, hsum, hc, hwt,
    walshCosineFamily_generator_eq (by omega) (fun i ↦ (hα i).le) hsum,
    walshStarGraphCosineFamily_generator_eq (by omega) (fun i ↦ (hα i).le) hsum⟩

end WalshCosineFamily

end Papers.arxiv_2406_16800
