module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fajman, Maciej Maliborski, Maximilian
   Ofner, Todd Oliynyk, Zoe Wyatt, "Phase transition between shock formation and stability in
   cosmological fluids", arXiv:2405.03431 (v1), https://arxiv.org/abs/2405.03431v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2405_03431.FluidSystem
public import Papers.arxiv_2405_03431.PeriodicFourier
public import Papers.arxiv_2405_03431.RelativisticEuler
public import Papers.arxiv_2405_03431.SymmetrizedEuler
public import Papers.arxiv_2405_03431.SymmetrizedH2Bounds
public import Papers.arxiv_2405_03431.SymmetrizedEstimates
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Finset.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tame `H⁵` and Superlinear `H⁵` Energy Estimates for Symmetrized Euler

Formalizes the unweighted `H⁵` energy functional `symmH5Sq`, the explicit fourth- and fifth-order
chain rules (`iteratedDeriv_comp_four` and `iteratedDeriv_comp_five`), tame `H⁵` composition and
commutator bounds (`iteratedDeriv_five_comp_bound` and `iteratedDeriv_five_commutator_bound`), the
tame `H⁵` energy inner-product estimate (`symm_tame_h5_energy_inner_bound`), and the superlinear
`H⁵` corollary (`symm_superlinear_h5_energy_inner_bound`) for `arXiv:2405.03431v1`, completely under
standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_03431

open scoped ContDiff

/-! ### 1. Unweighted `H⁵` Energy Functional -/

/-- Squared unweighted `H⁵` energy `‖w‖²_{H⁵} + ‖z‖²_{H⁵}` on `[0, 2π]`. -/
def symmH5Sq (w z : ℝ → ℝ) : ℝ := periodicHmSq 5 w + periodicHmSq 5 z

/-- Definitional equality for `symmH5Sq`. -/
theorem symmH5Sq_def : symmH5Sq = fun w z ↦ periodicHmSq 5 w + periodicHmSq 5 z := by rfl

/-- Evaluation equation for `symmH5Sq`. -/
@[simp, grind =] theorem symmH5Sq_apply (w z : ℝ → ℝ) :
    symmH5Sq w z = periodicHmSq 5 w + periodicHmSq 5 z := by rfl

/-- Nonnegativity of `symmH5Sq`. -/
theorem symmH5Sq_nonneg (w z : ℝ → ℝ) : 0 ≤ symmH5Sq w z :=
  add_nonneg (zero_le_periodicHmSq 5 w) (zero_le_periodicHmSq 5 z)

/-- Symmetry of `symmH5Sq` in `(w, z)`. -/
theorem symmH5Sq_comm (w z : ℝ → ℝ) : symmH5Sq w z = symmH5Sq z w := add_comm _ _

/-- Embedding bound `symmH2Sq w z ≤ 3 * symmH5Sq w z` for `2π`-periodic `C⁵` functions. -/
theorem symmH2Sq_le_three_mul_symmH5Sq {w z : ℝ → ℝ}
    (hw_per : Function.Periodic w (2 * Real.pi)) (hz_per : Function.Periodic z (2 * Real.pi))
    (hw : ContDiff ℝ 5 w) (hz : ContDiff ℝ 5 z) :
    symmH2Sq w z ≤ 3 * symmH5Sq w z := by
  rw [symmH2Sq_apply, symmH5Sq_apply]
  have hterm : ∀ k ∈ Finset.range 3,
      periodicL2Sq (iteratedDeriv k w) + periodicL2Sq (iteratedDeriv k z) ≤
        periodicHmSq 5 w + periodicHmSq 5 z := fun k hk ↦ by
    have hk5 : k ≤ 5 := by have := Finset.mem_range.mp hk; omega
    have hw_k := integral_sq_iteratedDeriv_le_periodicHmSq hk5 hw_per hw
    have hz_k := integral_sq_iteratedDeriv_le_periodicHmSq hk5 hz_per hz
    rw [periodicL2Sq_apply, periodicL2Sq_apply]
    linarith
  have hsum := Finset.sum_le_sum hterm
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat] using hsum

/-! ### 2. Fourth- and Fifth-Order Chain Rules -/

private lemma contDiff_iteratedDeriv_one {m : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (m + 1 : ℕ) f) :
    ContDiff ℝ 1 (iteratedDeriv m f) := by
  simpa only [Nat.cast_one] using
    contDiff_iteratedDeriv_of_add_le (m := 1) (k := m) (by omega : 1 + m ≤ m + 1) hf

private lemma hasDerivAt_iteratedDeriv_self (m : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (m + 1 : ℕ) f)
    (x : ℝ) : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact ((contDiff_iteratedDeriv_one hf).differentiable_one x).hasDerivAt

private lemma hasDerivAt_iteratedDeriv_comp (m : ℕ) {f w : ℝ → ℝ}
    (hf : ContDiff ℝ (m + 1 : ℕ) f) (hw : ContDiff ℝ 1 w) (x : ℝ) :
    HasDerivAt (fun y ↦ iteratedDeriv m f (w y))
      (iteratedDeriv (m + 1) f (w x) * deriv w x) x := by
  rw [iteratedDeriv_succ]
  exact ((contDiff_iteratedDeriv_one hf).differentiable_one (w x)).hasDerivAt.comp x
    (hw.differentiable_one x).hasDerivAt

/-- Explicit `iteratedDeriv 4 (g ∘ w) x` chain rule. -/
theorem iteratedDeriv_comp_four {g w : ℝ → ℝ} (hg : ContDiff ℝ 4 g) (hw : ContDiff ℝ 4 w)
    (x : ℝ) :
    iteratedDeriv 4 (g ∘ w) x =
      iteratedDeriv 4 g (w x) * deriv w x ^ 4 +
        6 * iteratedDeriv 3 g (w x) * deriv w x ^ 2 * iteratedDeriv 2 w x +
        3 * iteratedDeriv 2 g (w x) * iteratedDeriv 2 w x ^ 2 +
        4 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 3 w x +
        deriv g (w x) * iteratedDeriv 4 w x := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hdw1 : HasDerivAt (deriv w) (iteratedDeriv 2 w x) x := by
    simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_self 1 (hw.of_le (by norm_num)) x
  have hdg1 : HasDerivAt (fun y ↦ deriv g (w y)) (iteratedDeriv 2 g (w x) * deriv w x) x := by
    simpa only [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_comp 1 (hg.of_le (by norm_num)) hw1 x
  have h3 : iteratedDeriv 3 (g ∘ w) = fun y ↦
      iteratedDeriv 3 g (w y) * deriv w y ^ 3 +
        3 * iteratedDeriv 2 g (w y) * deriv w y * iteratedDeriv 2 w y +
        deriv g (w y) * iteratedDeriv 3 w y :=
    funext fun y ↦ iteratedDeriv_comp_three (hg.of_le (by norm_num)) (hw.of_le (by norm_num)) y
  rw [iteratedDeriv_succ, h3]
  have ht1 : HasDerivAt (fun y ↦ iteratedDeriv 3 g (w y) * deriv w y ^ 3)
      (iteratedDeriv 4 g (w x) * deriv w x * deriv w x ^ 3 +
        iteratedDeriv 3 g (w x) * (3 * deriv w x ^ 2 * iteratedDeriv 2 w x)) x :=
    (hasDerivAt_iteratedDeriv_comp 3 hg hw1 x).mul ((hdw1.pow 3).congr_deriv (by norm_num))
  have ht2 : HasDerivAt (fun y ↦ 3 * iteratedDeriv 2 g (w y) * deriv w y * iteratedDeriv 2 w y)
      ((3 * (iteratedDeriv 3 g (w x) * deriv w x) * deriv w x +
          3 * iteratedDeriv 2 g (w x) * iteratedDeriv 2 w x) * iteratedDeriv 2 w x +
        3 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 3 w x) x :=
    ((((hasDerivAt_iteratedDeriv_comp 2 (hg.of_le (by norm_num)) hw1 x).const_mul 3).mul hdw1).mul
      (hasDerivAt_iteratedDeriv_self 2 (hw.of_le (by norm_num)) x))
  have ht3 : HasDerivAt (fun y ↦ deriv g (w y) * iteratedDeriv 3 w y)
      (iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 3 w x +
        deriv g (w x) * iteratedDeriv 4 w x) x :=
    hdg1.mul (hasDerivAt_iteratedDeriv_self 3 hw x)
  have hsum : HasDerivAt (fun y ↦
      iteratedDeriv 3 g (w y) * deriv w y ^ 3 +
        3 * iteratedDeriv 2 g (w y) * deriv w y * iteratedDeriv 2 w y +
        deriv g (w y) * iteratedDeriv 3 w y) _ x := (ht1.add ht2).add ht3
  rw [hsum.deriv]
  ring

/-- Explicit `iteratedDeriv 5 (g ∘ w) x` chain rule. -/
theorem iteratedDeriv_comp_five {g w : ℝ → ℝ} (hg : ContDiff ℝ 5 g) (hw : ContDiff ℝ 5 w)
    (x : ℝ) :
    iteratedDeriv 5 (g ∘ w) x =
      iteratedDeriv 5 g (w x) * deriv w x ^ 5 +
        10 * iteratedDeriv 4 g (w x) * deriv w x ^ 3 * iteratedDeriv 2 w x +
        15 * iteratedDeriv 3 g (w x) * deriv w x * iteratedDeriv 2 w x ^ 2 +
        10 * iteratedDeriv 3 g (w x) * deriv w x ^ 2 * iteratedDeriv 3 w x +
        10 * iteratedDeriv 2 g (w x) * iteratedDeriv 2 w x * iteratedDeriv 3 w x +
        5 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 4 w x +
        deriv g (w x) * iteratedDeriv 5 w x := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hd_comp : ∀ (m : ℕ) {f : ℝ → ℝ}, ContDiff ℝ (m + 1 : ℕ) f →
      HasDerivAt (fun y ↦ iteratedDeriv m f (w y))
        (iteratedDeriv (m + 1) f (w x) * deriv w x) x := fun m {f} hf ↦
    hasDerivAt_iteratedDeriv_comp m hf hw1 x
  have hdw1 : HasDerivAt (deriv w) (iteratedDeriv 2 w x) x := by
    simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_self 1 (hw.of_le (by norm_num)) x
  have hdg1 : HasDerivAt (fun y ↦ deriv g (w y)) (iteratedDeriv 2 g (w x) * deriv w x) x := by
    simpa only [iteratedDeriv_one] using hd_comp 1 (hg.of_le (by norm_num))
  have hd2w := hasDerivAt_iteratedDeriv_self 2 (hw.of_le (by norm_num)) x
  have hd3w := hasDerivAt_iteratedDeriv_self 3 (hw.of_le (by norm_num)) x
  have hd4w := hasDerivAt_iteratedDeriv_self 4 hw x
  have h4 : iteratedDeriv 4 (g ∘ w) = fun y ↦
      iteratedDeriv 4 g (w y) * deriv w y ^ 4 +
        6 * iteratedDeriv 3 g (w y) * deriv w y ^ 2 * iteratedDeriv 2 w y +
        3 * iteratedDeriv 2 g (w y) * iteratedDeriv 2 w y ^ 2 +
        4 * iteratedDeriv 2 g (w y) * deriv w y * iteratedDeriv 3 w y +
        deriv g (w y) * iteratedDeriv 4 w y :=
    funext fun y ↦ iteratedDeriv_comp_four (hg.of_le (by norm_num)) (hw.of_le (by norm_num)) y
  rw [iteratedDeriv_succ, h4]
  have ht1 : HasDerivAt (fun y ↦ iteratedDeriv 4 g (w y) * deriv w y ^ 4)
      (iteratedDeriv 5 g (w x) * deriv w x * deriv w x ^ 4 +
        iteratedDeriv 4 g (w x) * (4 * deriv w x ^ 3 * iteratedDeriv 2 w x)) x :=
    (hd_comp 4 hg).mul ((hdw1.pow 4).congr_deriv (by norm_num))
  have ht2 : HasDerivAt (fun y ↦ 6 * iteratedDeriv 3 g (w y) * deriv w y ^ 2 * iteratedDeriv 2 w y)
      ((6 * (iteratedDeriv 4 g (w x) * deriv w x) * deriv w x ^ 2 +
          6 * iteratedDeriv 3 g (w x) * (2 * deriv w x * iteratedDeriv 2 w x)) *
          iteratedDeriv 2 w x +
        6 * iteratedDeriv 3 g (w x) * deriv w x ^ 2 * iteratedDeriv 3 w x) x :=
    ((((hd_comp 3 (hg.of_le (by norm_num))).const_mul 6).mul
      ((hdw1.pow 2).congr_deriv (by norm_num))).mul hd2w)
  have ht3 : HasDerivAt (fun y ↦ 3 * iteratedDeriv 2 g (w y) * iteratedDeriv 2 w y ^ 2)
      (3 * (iteratedDeriv 3 g (w x) * deriv w x) * iteratedDeriv 2 w x ^ 2 +
        3 * iteratedDeriv 2 g (w x) * (2 * iteratedDeriv 2 w x * iteratedDeriv 3 w x)) x :=
    ((hd_comp 2 (hg.of_le (by norm_num))).const_mul 3).mul
      ((hd2w.pow 2).congr_deriv (by norm_num))
  have ht4 : HasDerivAt (fun y ↦ 4 * iteratedDeriv 2 g (w y) * deriv w y * iteratedDeriv 3 w y)
      ((4 * (iteratedDeriv 3 g (w x) * deriv w x) * deriv w x +
          4 * iteratedDeriv 2 g (w x) * iteratedDeriv 2 w x) * iteratedDeriv 3 w x +
        4 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 4 w x) x :=
    ((((hd_comp 2 (hg.of_le (by norm_num))).const_mul 4).mul hdw1).mul hd3w)
  have ht5 : HasDerivAt (fun y ↦ deriv g (w y) * iteratedDeriv 4 w y)
      (iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 4 w x +
        deriv g (w x) * iteratedDeriv 5 w x) x :=
    hdg1.mul hd4w
  have hsum : HasDerivAt (fun y ↦
      iteratedDeriv 4 g (w y) * deriv w y ^ 4 +
        6 * iteratedDeriv 3 g (w y) * deriv w y ^ 2 * iteratedDeriv 2 w y +
        3 * iteratedDeriv 2 g (w y) * iteratedDeriv 2 w y ^ 2 +
        4 * iteratedDeriv 2 g (w y) * deriv w y * iteratedDeriv 3 w y +
        deriv g (w y) * iteratedDeriv 4 w y) _ x :=
    (((ht1.add ht2).add ht3).add ht4).add ht5
  rw [hsum.deriv]
  ring

/-! ### 3. Sobolev Interpolation Helpers and Tame `H⁵` Composition / Commutator Bounds -/

private lemma pow_le_pow_of_one_le {a : ℝ} (ha : 1 ≤ a) {m n : ℕ} (hmn : m ≤ n) :
    a ^ m ≤ a ^ n := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih =>
    exact ih.trans (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans ha) _) ha)

private lemma self_le_pow_of_one_le {a : ℝ} (ha : 1 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    a ≤ a ^ n := by
  simpa only [pow_one] using pow_le_pow_of_one_le ha hn

private lemma continuous_deriv_of_cd5 {f : ℝ → ℝ} (hf : ContDiff ℝ 5 f) :
    Continuous (deriv f) :=
  (hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 5)).continuous_deriv le_rfl

private lemma continuous_iteratedDeriv_of_cd5 (r : ℕ) (hr : r ≤ 5) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 5 f) : Continuous (iteratedDeriv r f) :=
  (hf.of_le (by exact_mod_cast hr)).continuous_iteratedDeriv' r

private lemma commFive_l2_mul_mixed_le {a b : ℝ → ℝ} {c B M R q : ℝ} {j d N : ℕ}
    (hc0 : 0 ≤ c) (hB : 0 ≤ B) (hM : 1 ≤ M) (hR : 0 ≤ R) (hq : 0 ≤ q) (hjd : j + d ≤ N)
    (ha : Continuous a) (hb : Continuous b) (hpt : ∀ x, |a x| ≤ c * B * M ^ j * q)
    (hmix : q * periodicL2Norm b ≤ M ^ d * R) :
    periodicL2Norm (fun x ↦ a x * b x) ≤ c * B * M ^ N * R := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hnn : 0 ≤ c * B * M ^ j := by positivity
  have hle := periodicL2Norm_mul_le_left (mul_nonneg hnn hq) ha hb hpt
  calc periodicL2Norm (fun x ↦ a x * b x) ≤ (c * B * M ^ j * q) * periodicL2Norm b := hle
    _ = (c * B * M ^ j) * (q * periodicL2Norm b) := by ring
    _ ≤ (c * B * M ^ j) * (M ^ d * R) := mul_le_mul_of_nonneg_left hmix hnn
    _ = c * B * M ^ (j + d) * R := by rw [pow_add]; ring
    _ ≤ c * B * M ^ N * R := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_one_le hM hjd) (mul_nonneg hc0 hB)) hR

private lemma commFive_l2_mul_mixed {a b : ℝ → ℝ} {c B M R q : ℝ} {j d : ℕ}
    (hc0 : 0 ≤ c) (hB : 0 ≤ B) (hM : 1 ≤ M) (hR : 0 ≤ R) (hq : 0 ≤ q) (hjd : j + d ≤ 5)
    (ha : Continuous a) (hb : Continuous b) (hpt : ∀ x, |a x| ≤ c * B * M ^ j * q)
    (hmix : q * periodicL2Norm b ≤ M ^ d * R) :
    periodicL2Norm (fun x ↦ a x * b x) ≤ c * B * M ^ 5 * R :=
  commFive_l2_mul_mixed_le hc0 hB hM hR hq hjd ha hb hpt hmix

private lemma commFive_l2_mul_pow {a b : ℝ → ℝ} {c B M R : ℝ} {j d : ℕ}
    (hc0 : 0 ≤ c) (hB : 0 ≤ B) (hM : 1 ≤ M) (hR : 0 ≤ R) (hjd : j + d ≤ 5)
    (ha : Continuous a) (hb : Continuous b) (hpt : ∀ x, |a x| ≤ c * B * M ^ j)
    (hnb : periodicL2Norm b ≤ M ^ d * R) :
    periodicL2Norm (fun x ↦ a x * b x) ≤ c * B * M ^ 5 * R :=
  commFive_l2_mul_mixed_le hc0 hB hM hR zero_le_one hjd ha hb
    (fun x ↦ by simpa only [mul_one] using hpt x) (by simpa only [one_mul] using hnb)

private lemma periodicL2Sq_five_le {f : ℝ → ℝ} {E₅ : ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ 5 f)
    (hE : periodicHmSq 5 f ≤ E₅) : periodicL2Sq (iteratedDeriv 5 f) ≤ E₅ := by
  rw [periodicL2Sq_apply]
  exact (integral_sq_iteratedDeriv_le_periodicHmSq le_rfl hf_per hf).trans hE

private lemma periodicL2Norm_add3_le {f₁ f₂ f₃ : ℝ → ℝ} {b₁ b₂ b₃ : ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃)
    (h₁ : periodicL2Norm f₁ ≤ b₁) (h₂ : periodicL2Norm f₂ ≤ b₂)
    (h₃ : periodicL2Norm f₃ ≤ b₃) :
    periodicL2Norm (fun x ↦ f₁ x + f₂ x + f₃ x) ≤ b₁ + b₂ + b₃ := by
  have h12_c : Continuous fun x ↦ f₁ x + f₂ x := hf₁.add hf₂
  have h12 : periodicL2Norm (fun x ↦ f₁ x + f₂ x) ≤ b₁ + b₂ :=
    (periodicL2Norm_add_le hf₁ hf₂).trans (add_le_add h₁ h₂)
  exact (periodicL2Norm_add_le h12_c hf₃).trans (add_le_add h12 h₃)

private lemma periodicL2Norm_add5_le {f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ} {b₁ b₂ b₃ b₄ b₅ : ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃)
    (hf₄ : Continuous f₄) (hf₅ : Continuous f₅)
    (h₁ : periodicL2Norm f₁ ≤ b₁) (h₂ : periodicL2Norm f₂ ≤ b₂)
    (h₃ : periodicL2Norm f₃ ≤ b₃) (h₄ : periodicL2Norm f₄ ≤ b₄)
    (h₅ : periodicL2Norm f₅ ≤ b₅) :
    periodicL2Norm (fun x ↦ f₁ x + f₂ x + f₃ x + f₄ x + f₅ x) ≤
      b₁ + b₂ + b₃ + b₄ + b₅ := by
  have h13_c : Continuous fun x ↦ f₁ x + f₂ x + f₃ x := (hf₁.add hf₂).add hf₃
  have h14_c : Continuous fun x ↦ f₁ x + f₂ x + f₃ x + f₄ x := h13_c.add hf₄
  have h13 := periodicL2Norm_add3_le hf₁ hf₂ hf₃ h₁ h₂ h₃
  have h14 := (periodicL2Norm_add_le h13_c hf₄).trans (add_le_add h13 h₄)
  exact (periodicL2Norm_add_le h14_c hf₅).trans (add_le_add h14 h₅)

private lemma periodicL2Norm_add6_le {f₁ f₂ f₃ f₄ f₅ f₆ : ℝ → ℝ} {b₁ b₂ b₃ b₄ b₅ b₆ : ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃)
    (hf₄ : Continuous f₄) (hf₅ : Continuous f₅) (hf₆ : Continuous f₆)
    (h₁ : periodicL2Norm f₁ ≤ b₁) (h₂ : periodicL2Norm f₂ ≤ b₂)
    (h₃ : periodicL2Norm f₃ ≤ b₃) (h₄ : periodicL2Norm f₄ ≤ b₄)
    (h₅ : periodicL2Norm f₅ ≤ b₅) (h₆ : periodicL2Norm f₆ ≤ b₆) :
    periodicL2Norm (fun x ↦ f₁ x + f₂ x + f₃ x + f₄ x + f₅ x + f₆ x) ≤
      b₁ + b₂ + b₃ + b₄ + b₅ + b₆ := by
  have h15_c : Continuous fun x ↦ f₁ x + f₂ x + f₃ x + f₄ x + f₅ x :=
    (((hf₁.add hf₂).add hf₃).add hf₄).add hf₅
  have h15 := periodicL2Norm_add5_le hf₁ hf₂ hf₃ hf₄ hf₅ h₁ h₂ h₃ h₄ h₅
  exact (periodicL2Norm_add_le h15_c hf₆).trans (add_le_add h15 h₆)

private lemma periodicL2Norm_mul_le_right {f g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x : ℝ, |g x| ≤ B) :
    periodicL2Norm (fun x ↦ f x * g x) ≤ B * periodicL2Norm f := by
  have hcomm : (fun x ↦ f x * g x) = fun x ↦ g x * f x := funext fun x ↦ mul_comm _ _
  rw [hcomm]; exact periodicL2Norm_mul_le_left hB hg hf h

private lemma periodicL2Norm_le_of_sq_le {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : periodicL2Sq f ≤ M ^ 2) : periodicL2Norm f ≤ M := by
  rw [periodicL2Norm_apply, ← Real.sqrt_sq hM]; exact Real.sqrt_le_sqrt hf

private lemma periodicL2Norm_deriv_le_of_hm5 {f : ℝ → ℝ} {k : ℕ} (hk : k ≤ 5) {E₅ : ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ 5 f)
    (hE : periodicHmSq 5 f ≤ E₅) :
    periodicL2Norm (iteratedDeriv k f) ≤ Real.sqrt E₅ := by
  rw [periodicL2Norm_apply, periodicL2Sq_apply]
  exact Real.sqrt_le_sqrt ((integral_sq_iteratedDeriv_le_periodicHmSq hk hf_per hf).trans hE)

private lemma periodicL2Sq_three_cube_le {f : ℝ → ℝ} {M₂ E₅ : ℝ} (hM₂ : 0 ≤ M₂) (hE₅ : 0 ≤ E₅)
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ 5 f)
    (hf2 : periodicL2Sq (iteratedDeriv 2 f) ≤ M₂ ^ 2)
    (hf5 : periodicL2Sq (iteratedDeriv 5 f) ≤ E₅) :
    periodicL2Sq (iteratedDeriv 3 f) ^ 3 ≤ (1 + M₂) ^ 4 * (1 + Real.sqrt E₅) ^ 2 := by
  have hM2 : periodicL2Sq (iteratedDeriv 2 f) ≤ (1 + M₂) ^ 2 :=
    hf2.trans (pow_le_pow_left₀ hM₂ (by linarith) 2)
  have hE : periodicL2Sq (iteratedDeriv 5 f) ≤ (1 + Real.sqrt E₅) ^ 2 :=
    hf5.trans (calc E₅ = Real.sqrt E₅ ^ 2 := (Real.sq_sqrt hE₅).symm
      _ ≤ (1 + Real.sqrt E₅) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2)
  have hgn := cube_integral_sq_iteratedDeriv_three_le hf_per hf
  simp only [← periodicL2Sq_apply] at hgn
  have hsq : periodicL2Sq (iteratedDeriv 2 f) ^ 2 ≤ (1 + M₂) ^ 4 :=
    calc periodicL2Sq (iteratedDeriv 2 f) ^ 2 ≤ ((1 + M₂) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (periodicL2Sq_nonneg _) hM2 2
      _ = (1 + M₂) ^ 4 := by ring
  exact hgn.trans (mul_le_mul hsq hE (periodicL2Sq_nonneg _) (by positivity))

private lemma periodicL2Sq_four_cube_le {f : ℝ → ℝ} {M₂ E₅ : ℝ} (hM₂ : 0 ≤ M₂) (hE₅ : 0 ≤ E₅)
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ 5 f)
    (hf2 : periodicL2Sq (iteratedDeriv 2 f) ≤ M₂ ^ 2)
    (hf5 : periodicL2Sq (iteratedDeriv 5 f) ≤ E₅) :
    periodicL2Sq (iteratedDeriv 4 f) ^ 3 ≤ (1 + M₂) ^ 2 * (1 + Real.sqrt E₅) ^ 4 := by
  have hM2 : periodicL2Sq (iteratedDeriv 2 f) ≤ (1 + M₂) ^ 2 :=
    hf2.trans (pow_le_pow_left₀ hM₂ (by linarith) 2)
  have hE : periodicL2Sq (iteratedDeriv 5 f) ≤ (1 + Real.sqrt E₅) ^ 2 :=
    hf5.trans (calc E₅ = Real.sqrt E₅ ^ 2 := (Real.sq_sqrt hE₅).symm
      _ ≤ (1 + Real.sqrt E₅) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2)
  have hgn := cube_integral_sq_iteratedDeriv_four_le hf_per hf
  simp only [← periodicL2Sq_apply] at hgn
  have hsq : periodicL2Sq (iteratedDeriv 5 f) ^ 2 ≤ (1 + Real.sqrt E₅) ^ 4 :=
    calc periodicL2Sq (iteratedDeriv 5 f) ^ 2 ≤ ((1 + Real.sqrt E₅) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (periodicL2Sq_nonneg _) hE 2
      _ = (1 + Real.sqrt E₅) ^ 4 := by ring
  exact hgn.trans (mul_le_mul hM2 hsq (by positivity) (by positivity))

private lemma periodicL2Norm_three_le {f : ℝ → ℝ} {M₂ E₅ : ℝ} (hM₂ : 0 ≤ M₂) (hE₅ : 0 ≤ E₅)
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ 5 f)
    (hf2 : periodicL2Sq (iteratedDeriv 2 f) ≤ M₂ ^ 2)
    (hf5 : periodicL2Sq (iteratedDeriv 5 f) ≤ E₅) :
    periodicL2Norm (iteratedDeriv 3 f) ≤ (1 + M₂) * (1 + Real.sqrt E₅) ∧
      periodicL2Norm (iteratedDeriv 3 f) ^ 2 ≤ (1 + M₂) ^ 2 * (1 + Real.sqrt E₅) := by
  set M : ℝ := 1 + M₂; set R : ℝ := 1 + Real.sqrt E₅
  have hM1 : 1 ≤ M := by linarith
  have hR1 : 1 ≤ R := by linarith [Real.sqrt_nonneg E₅]
  have hcube := periodicL2Sq_three_cube_le hM₂ hE₅ hf_per hf hf2 hf5
  have hp6 : periodicL2Norm (iteratedDeriv 3 f) ^ 6 ≤ (M * R) ^ 6 := by
    calc periodicL2Norm (iteratedDeriv 3 f) ^ 6 = (periodicL2Norm (iteratedDeriv 3 f) ^ 2) ^ 3 := by
          ring
      _ = periodicL2Sq (iteratedDeriv 3 f) ^ 3 := by rw [sq_periodicL2Norm]
      _ ≤ M ^ 4 * R ^ 2 := hcube
      _ ≤ M ^ 6 * R ^ 6 := mul_le_mul (pow_le_pow_of_one_le hM1 (by norm_num))
          (pow_le_pow_of_one_le hR1 (by norm_num)) (by positivity) (by positivity)
      _ = (M * R) ^ 6 := by ring
  have hp3 : (periodicL2Norm (iteratedDeriv 3 f) ^ 2) ^ 3 ≤ (M ^ 2 * R) ^ 3 := by
    calc (periodicL2Norm (iteratedDeriv 3 f) ^ 2) ^ 3 = periodicL2Sq (iteratedDeriv 3 f) ^ 3 := by
          rw [sq_periodicL2Norm]
      _ ≤ M ^ 4 * R ^ 2 := hcube
      _ ≤ M ^ 6 * R ^ 3 := mul_le_mul (pow_le_pow_of_one_le hM1 (by norm_num))
          (pow_le_pow_of_one_le hR1 (by norm_num)) (by positivity) (by positivity)
      _ = (M ^ 2 * R) ^ 3 := by ring
  exact ⟨(pow_le_pow_iff_left₀ (periodicL2Norm_nonneg _) (by positivity) (by norm_num : 6 ≠ 0)).mp
      hp6,
    (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) (by norm_num : 3 ≠ 0)).mp hp3⟩

private lemma periodicL2Norm_four_le {f : ℝ → ℝ} {M₂ E₅ : ℝ} (hM₂ : 0 ≤ M₂) (hE₅ : 0 ≤ E₅)
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ 5 f)
    (hf2 : periodicL2Sq (iteratedDeriv 2 f) ≤ M₂ ^ 2)
    (hf5 : periodicL2Sq (iteratedDeriv 5 f) ≤ E₅) :
    periodicL2Norm (iteratedDeriv 4 f) ≤ (1 + M₂) * (1 + Real.sqrt E₅) := by
  set M : ℝ := 1 + M₂; set R : ℝ := 1 + Real.sqrt E₅
  have hM1 : 1 ≤ M := by linarith
  have hR1 : 1 ≤ R := by linarith [Real.sqrt_nonneg E₅]
  have hp6 : periodicL2Norm (iteratedDeriv 4 f) ^ 6 ≤ (M * R) ^ 6 := by
    calc periodicL2Norm (iteratedDeriv 4 f) ^ 6 = (periodicL2Norm (iteratedDeriv 4 f) ^ 2) ^ 3 := by
          ring
      _ = periodicL2Sq (iteratedDeriv 4 f) ^ 3 := by rw [sq_periodicL2Norm]
      _ ≤ M ^ 2 * R ^ 4 := periodicL2Sq_four_cube_le hM₂ hE₅ hf_per hf hf2 hf5
      _ ≤ M ^ 6 * R ^ 6 := mul_le_mul (pow_le_pow_of_one_le hM1 (by norm_num))
          (pow_le_pow_of_one_le hR1 (by norm_num)) (by positivity) (by positivity)
      _ = (M * R) ^ 6 := by ring
  exact (pow_le_pow_iff_left₀ (periodicL2Norm_nonneg _) (by positivity) (by norm_num : 6 ≠ 0)).mp
    hp6

private lemma periodicL2Norm_three_four_mixed_le {w u : ℝ → ℝ} {M₂ E₅ : ℝ} (hM₂ : 0 ≤ M₂)
    (hE₅ : 0 ≤ E₅) (hw_per : Function.Periodic w (2 * Real.pi))
    (hu_per : Function.Periodic u (2 * Real.pi)) (hw : ContDiff ℝ 5 w) (hu : ContDiff ℝ 5 u)
    (hw2 : periodicL2Sq (iteratedDeriv 2 w) ≤ M₂ ^ 2)
    (hu2 : periodicL2Sq (iteratedDeriv 2 u) ≤ M₂ ^ 2)
    (hw5 : periodicL2Sq (iteratedDeriv 5 w) ≤ E₅)
    (hu5 : periodicL2Sq (iteratedDeriv 5 u) ≤ E₅) :
    periodicL2Norm (iteratedDeriv 3 w) * periodicL2Norm (iteratedDeriv 4 u) ≤
        (1 + M₂) * (1 + Real.sqrt E₅) ∧
      periodicL2Norm (iteratedDeriv 3 w) * periodicL2Norm (iteratedDeriv 3 u) ≤
        (1 + M₂) ^ 2 * (1 + Real.sqrt E₅) := by
  set M : ℝ := 1 + M₂; set R : ℝ := 1 + Real.sqrt E₅
  have hM1 : 1 ≤ M := by linarith
  have hR1 : 1 ≤ R := by linarith [Real.sqrt_nonneg E₅]
  have hw3_cb := periodicL2Sq_three_cube_le hM₂ hE₅ hw_per hw hw2 hw5
  have hu3_cb := periodicL2Sq_three_cube_le hM₂ hE₅ hu_per hu hu2 hu5
  have hu4_cb := periodicL2Sq_four_cube_le hM₂ hE₅ hu_per hu hu2 hu5
  have h34_pow : (periodicL2Norm (iteratedDeriv 3 w) * periodicL2Norm (iteratedDeriv 4 u)) ^ 6 ≤
      (M * R) ^ 6 := by
    calc (periodicL2Norm (iteratedDeriv 3 w) * periodicL2Norm (iteratedDeriv 4 u)) ^ 6
        = (periodicL2Norm (iteratedDeriv 3 w) ^ 2) ^ 3 *
            (periodicL2Norm (iteratedDeriv 4 u) ^ 2) ^ 3 := by ring
      _ = periodicL2Sq (iteratedDeriv 3 w) ^ 3 * periodicL2Sq (iteratedDeriv 4 u) ^ 3 := by
          rw [sq_periodicL2Norm, sq_periodicL2Norm]
      _ ≤ (M ^ 4 * R ^ 2) * (M ^ 2 * R ^ 4) :=
          mul_le_mul hw3_cb hu4_cb (pow_nonneg (periodicL2Sq_nonneg _) 3) (by positivity)
      _ = (M * R) ^ 6 := by ring
  have h33_pow : (periodicL2Norm (iteratedDeriv 3 w) * periodicL2Norm (iteratedDeriv 3 u)) ^ 6 ≤
      (M ^ 2 * R) ^ 6 := by
    calc (periodicL2Norm (iteratedDeriv 3 w) * periodicL2Norm (iteratedDeriv 3 u)) ^ 6
        = (periodicL2Norm (iteratedDeriv 3 w) ^ 2) ^ 3 *
            (periodicL2Norm (iteratedDeriv 3 u) ^ 2) ^ 3 := by ring
      _ = periodicL2Sq (iteratedDeriv 3 w) ^ 3 * periodicL2Sq (iteratedDeriv 3 u) ^ 3 := by
          rw [sq_periodicL2Norm, sq_periodicL2Norm]
      _ ≤ (M ^ 4 * R ^ 2) * (M ^ 4 * R ^ 2) :=
          mul_le_mul hw3_cb hu3_cb (pow_nonneg (periodicL2Sq_nonneg _) 3) (by positivity)
      _ = M ^ 8 * R ^ 4 := by ring
      _ ≤ M ^ 12 * R ^ 6 := mul_le_mul (pow_le_pow_of_one_le hM1 (by norm_num))
          (pow_le_pow_of_one_le hR1 (by norm_num)) (by positivity) (by positivity)
      _ = (M ^ 2 * R) ^ 6 := by ring
  exact ⟨(pow_le_pow_iff_left₀ (mul_nonneg (periodicL2Norm_nonneg _) (periodicL2Norm_nonneg _))
      (by positivity) (by norm_num : 6 ≠ 0)).mp h34_pow,
    (pow_le_pow_iff_left₀ (mul_nonneg (periodicL2Norm_nonneg _) (periodicL2Norm_nonneg _))
      (by positivity) (by norm_num : 6 ≠ 0)).mp h33_pow⟩

private lemma abs_deriv_le_three_mul {f : ℝ → ℝ} {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ 5 f)
    (hf2 : periodicL2Sq (iteratedDeriv 2 f) ≤ M₂ ^ 2) (x : ℝ) :
    |deriv f x| ≤ 3 * (1 + M₂) := by
  have h1 := abs_iteratedDeriv_le_sqrt_two_pi_mul_l2 (k := 1) le_rfl hf_per
    (hf.of_le (by norm_num)) x
  rw [iteratedDeriv_one] at h1
  have hn2 : periodicL2Norm (iteratedDeriv 2 f) ≤ 1 + M₂ :=
    (periodicL2Norm_le_of_sq_le hM₂ hf2).trans (by linarith)
  exact h1.trans (mul_le_mul two_pi_sqrt_le_three hn2 (periodicL2Norm_nonneg _) (by norm_num))

private lemma abs_deriv_le_three_mul_m2 {f : ℝ → ℝ} {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ 5 f)
    (hf2 : periodicL2Sq (iteratedDeriv 2 f) ≤ M₂ ^ 2) (x : ℝ) :
    |deriv f x| ≤ 3 * M₂ := by
  have h1 := abs_iteratedDeriv_le_sqrt_two_pi_mul_l2 (k := 1) le_rfl hf_per
    (hf.of_le (by norm_num)) x
  rw [iteratedDeriv_one] at h1
  have hn2 : periodicL2Norm (iteratedDeriv 2 f) ≤ M₂ := periodicL2Norm_le_of_sq_le hM₂ hf2
  exact h1.trans (mul_le_mul two_pi_sqrt_le_three hn2 (periodicL2Norm_nonneg _) (by norm_num))

private lemma abs_iteratedDeriv_two_le {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ 5 f) (x : ℝ) :
    |iteratedDeriv 2 f x| ≤ 3 * periodicL2Norm (iteratedDeriv 3 f) :=
  (abs_iteratedDeriv_le_sqrt_two_pi_mul_l2 (k := 2) (by norm_num) hf_per
    (hf.of_le (by norm_num)) x).trans
    (mul_le_mul_of_nonneg_right two_pi_sqrt_le_three (periodicL2Norm_nonneg _))

private lemma abs_iteratedDeriv_three_le {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ 5 f) (x : ℝ) :
    |iteratedDeriv 3 f x| ≤ 3 * periodicL2Norm (iteratedDeriv 4 f) :=
  (abs_iteratedDeriv_le_sqrt_two_pi_mul_l2 (k := 3) (by norm_num) hf_per
    (hf.of_le (by norm_num)) x).trans
    (mul_le_mul_of_nonneg_right two_pi_sqrt_le_three (periodicL2Norm_nonneg _))

private noncomputable def compFiveRem (g w : ℝ → ℝ) (x : ℝ) : ℝ :=
  10 * iteratedDeriv 4 g (w x) * deriv w x ^ 3 * iteratedDeriv 2 w x +
    15 * iteratedDeriv 3 g (w x) * deriv w x * iteratedDeriv 2 w x ^ 2 +
    10 * iteratedDeriv 3 g (w x) * deriv w x ^ 2 * iteratedDeriv 3 w x +
    10 * iteratedDeriv 2 g (w x) * iteratedDeriv 2 w x * iteratedDeriv 3 w x +
    5 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 4 w x +
    deriv g (w x) * iteratedDeriv 5 w x

private lemma compFiveRem_terms_continuous {g w : ℝ → ℝ} (hg : ContDiff ℝ 5 g)
    (hw : ContDiff ℝ 5 w) :
    Continuous (fun x ↦ 10 * iteratedDeriv 4 g (w x) * deriv w x ^ 3 * iteratedDeriv 2 w x) ∧
    Continuous (fun x ↦ 15 * iteratedDeriv 3 g (w x) * deriv w x * iteratedDeriv 2 w x ^ 2) ∧
    Continuous (fun x ↦ 10 * iteratedDeriv 3 g (w x) * deriv w x ^ 2 * iteratedDeriv 3 w x) ∧
    Continuous (fun x ↦ 10 * iteratedDeriv 2 g (w x) * iteratedDeriv 2 w x * iteratedDeriv 3 w x) ∧
    Continuous (fun x ↦ 5 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 4 w x) ∧
    Continuous (fun x ↦ deriv g (w x) * iteratedDeriv 5 w x) := by
  have hdw := continuous_deriv_of_cd5 hw; have hdg := continuous_deriv_of_cd5 hg
  have hg2 := continuous_iteratedDeriv_of_cd5 2 (by norm_num) hg
  have hg3 := continuous_iteratedDeriv_of_cd5 3 (by norm_num) hg
  have hg4 := continuous_iteratedDeriv_of_cd5 4 (by norm_num) hg
  have hw2 := continuous_iteratedDeriv_of_cd5 2 (by norm_num) hw
  have hw3 := continuous_iteratedDeriv_of_cd5 3 (by norm_num) hw
  have hw4 := continuous_iteratedDeriv_of_cd5 4 (by norm_num) hw
  have hw5 := continuous_iteratedDeriv_of_cd5 5 le_rfl hw
  refine ⟨(((continuous_const.mul (hg4.comp hw.continuous)).mul (hdw.pow 3)).mul hw2),
    (((continuous_const.mul (hg3.comp hw.continuous)).mul hdw).mul (hw2.pow 2)),
    (((continuous_const.mul (hg3.comp hw.continuous)).mul (hdw.pow 2)).mul hw3),
    (((continuous_const.mul (hg2.comp hw.continuous)).mul hw2).mul hw3),
    (((continuous_const.mul (hg2.comp hw.continuous)).mul hdw).mul hw4),
    (hdg.comp hw.continuous).mul hw5⟩

private lemma compFiveRem_continuous {g w : ℝ → ℝ} (hg : ContDiff ℝ 5 g) (hw : ContDiff ℝ 5 w) :
    Continuous (compFiveRem g w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := compFiveRem_terms_continuous hg hw
  exact ((((h1.add h2).add h3).add h4).add h5).add h6

private lemma compFiveRem_l2_bound {g w : ℝ → ℝ} {B M₂ E₅ : ℝ}
    (hB : 0 ≤ B) (hM₂ : 0 ≤ M₂) (hE₅ : 0 ≤ E₅) (hg : ContDiff ℝ 5 g)
    (hgb : ∀ r ≤ 5, ∀ y, |iteratedDeriv r g y| ≤ B)
    (hw_per : Function.Periodic w (2 * Real.pi)) (hw : ContDiff ℝ 5 w)
    (hw2 : ∀ k ≤ 2, periodicL2Sq (iteratedDeriv k w) ≤ M₂ ^ 2)
    (hw5 : periodicHmSq 5 w ≤ E₅) :
    periodicL2Norm (compFiveRem g w) ≤ 541 * B * (1 + M₂) ^ 4 * (1 + Real.sqrt E₅) := by
  set M : ℝ := 1 + M₂; set R : ℝ := 1 + Real.sqrt E₅
  have hM1 : 1 ≤ M := by linarith
  have hR0 : 0 ≤ R := by linarith [Real.sqrt_nonneg E₅]
  have hR1 : 1 ≤ R := by linarith [Real.sqrt_nonneg E₅]
  have hdw_c := continuous_deriv_of_cd5 hw; have hdg_c := continuous_deriv_of_cd5 hg
  have hg2_c := continuous_iteratedDeriv_of_cd5 2 (by norm_num) hg
  have hg3_c := continuous_iteratedDeriv_of_cd5 3 (by norm_num) hg
  have hg4_c := continuous_iteratedDeriv_of_cd5 4 (by norm_num) hg
  have hw2_c := continuous_iteratedDeriv_of_cd5 2 (by norm_num) hw
  have hw3_c := continuous_iteratedDeriv_of_cd5 3 (by norm_num) hw
  have hw4_c := continuous_iteratedDeriv_of_cd5 4 (by norm_num) hw
  have hw5_c := continuous_iteratedDeriv_of_cd5 5 le_rfl hw
  have hdw_pt : ∀ x, |deriv w x| ≤ 3 * M := abs_deriv_le_three_mul hM₂ hw_per hw (hw2 2 le_rfl)
  have hdw2_pt := abs_iteratedDeriv_two_le hw_per hw
  have hw5_sq := periodicL2Sq_five_le hw_per hw hw5
  have ⟨hn3, hn3sq⟩ := periodicL2Norm_three_le hM₂ hE₅ hw_per hw (hw2 2 le_rfl) hw5_sq
  have hn4 := periodicL2Norm_four_le hM₂ hE₅ hw_per hw (hw2 2 le_rfl) hw5_sq
  have hn2 : periodicL2Norm (iteratedDeriv 2 w) ≤ M :=
    (periodicL2Norm_le_of_sq_le hM₂ (hw2 2 le_rfl)).trans (by linarith)
  have hn5 : periodicL2Norm (iteratedDeriv 5 w) ≤ R :=
    (periodicL2Norm_deriv_le_of_hm5 le_rfl hw_per hw hw5).trans (by linarith)
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := compFiveRem_terms_continuous hg hw
  have t1 : periodicL2Norm (fun x ↦
      10 * iteratedDeriv 4 g (w x) * deriv w x ^ 3 * iteratedDeriv 2 w x) ≤
      270 * B * M ^ 4 * R := by
    have hc : Continuous fun x ↦ 10 * iteratedDeriv 4 g (w x) * deriv w x ^ 3 :=
      (continuous_const.mul (hg4_c.comp hw.continuous)).mul (hdw_c.pow 3)
    have hpt : ∀ x, |10 * iteratedDeriv 4 g (w x) * deriv w x ^ 3| ≤ 270 * B * M ^ 3 * 1 :=
      fun x ↦ by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_pow, mul_one]
        have h1 : 10 * |iteratedDeriv 4 g (w x)| ≤ 10 * B :=
          mul_le_mul_of_nonneg_left (hgb 4 (by norm_num) (w x)) (by norm_num)
        calc 10 * |iteratedDeriv 4 g (w x)| * |deriv w x| ^ 3 ≤ 10 * B * (3 * M) ^ 3 :=
              mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) (hdw_pt x) 3) (by positivity)
                (by positivity)
          _ = 270 * B * M ^ 3 := by ring
    have hnw : 1 * periodicL2Norm (iteratedDeriv 2 w) ≤ M ^ 1 * R := by
      simpa only [one_mul, pow_one] using hn2.trans (le_mul_of_one_le_right (by positivity) hR1)
    exact commFive_l2_mul_mixed_le (by norm_num) hB hM1 hR0 zero_le_one
      (by norm_num : 3 + 1 ≤ 4) hc hw2_c hpt hnw
  have t2 : periodicL2Norm (fun x ↦
      15 * iteratedDeriv 3 g (w x) * deriv w x * iteratedDeriv 2 w x ^ 2) ≤
      135 * B * M ^ 4 * R := by
    have hrw : (fun x ↦ 15 * iteratedDeriv 3 g (w x) * deriv w x * iteratedDeriv 2 w x ^ 2) =
        fun x ↦ (15 * iteratedDeriv 3 g (w x) * deriv w x * iteratedDeriv 2 w x) *
          iteratedDeriv 2 w x := funext fun x ↦ by ring
    rw [hrw]
    have hc : Continuous fun x ↦
        15 * iteratedDeriv 3 g (w x) * deriv w x * iteratedDeriv 2 w x :=
      ((continuous_const.mul (hg3_c.comp hw.continuous)).mul hdw_c).mul hw2_c
    have hpt : ∀ x, |15 * iteratedDeriv 3 g (w x) * deriv w x * iteratedDeriv 2 w x| ≤
        135 * B * M ^ 1 * periodicL2Norm (iteratedDeriv 3 w) := fun x ↦ by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15), pow_one]
      have h1 : 15 * |iteratedDeriv 3 g (w x)| ≤ 15 * B :=
        mul_le_mul_of_nonneg_left (hgb 3 (by norm_num) (w x)) (by norm_num)
      have h2 := mul_le_mul h1 (hdw_pt x) (abs_nonneg _) (by positivity)
      calc 15 * |iteratedDeriv 3 g (w x)| * |deriv w x| * |iteratedDeriv 2 w x| ≤
            15 * B * (3 * M) * (3 * periodicL2Norm (iteratedDeriv 3 w)) :=
          mul_le_mul h2 (hdw2_pt x) (abs_nonneg _) (by positivity)
        _ = 135 * B * M * periodicL2Norm (iteratedDeriv 3 w) := by ring
    have hmix : periodicL2Norm (iteratedDeriv 3 w) * periodicL2Norm (iteratedDeriv 2 w) ≤
        M ^ 2 * R := by
      calc periodicL2Norm (iteratedDeriv 3 w) * periodicL2Norm (iteratedDeriv 2 w) ≤
            (M * R) * M := mul_le_mul hn3 hn2 (periodicL2Norm_nonneg _) (by positivity)
        _ = M ^ 2 * R := by ring
    exact commFive_l2_mul_mixed_le (by norm_num) hB hM1 hR0 (periodicL2Norm_nonneg _)
      (by norm_num : 1 + 2 ≤ 4) hc hw2_c hpt hmix
  have t3 : periodicL2Norm (fun x ↦
      10 * iteratedDeriv 3 g (w x) * deriv w x ^ 2 * iteratedDeriv 3 w x) ≤
      90 * B * M ^ 4 * R := by
    have hc : Continuous fun x ↦ 10 * iteratedDeriv 3 g (w x) * deriv w x ^ 2 :=
      (continuous_const.mul (hg3_c.comp hw.continuous)).mul (hdw_c.pow 2)
    have hpt : ∀ x, |10 * iteratedDeriv 3 g (w x) * deriv w x ^ 2| ≤ 90 * B * M ^ 2 * 1 :=
      fun x ↦ by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_pow, mul_one]
        have h1 : 10 * |iteratedDeriv 3 g (w x)| ≤ 10 * B :=
          mul_le_mul_of_nonneg_left (hgb 3 (by norm_num) (w x)) (by norm_num)
        calc 10 * |iteratedDeriv 3 g (w x)| * |deriv w x| ^ 2 ≤ 10 * B * (3 * M) ^ 2 :=
              mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) (hdw_pt x) 2) (by positivity)
                (by positivity)
          _ = 90 * B * M ^ 2 := by ring
    exact commFive_l2_mul_mixed_le (by norm_num) hB hM1 hR0 zero_le_one
      (by norm_num : 2 + 1 ≤ 4) hc hw3_c hpt (by simpa only [one_mul, pow_one] using hn3)
  have t4 : periodicL2Norm (fun x ↦
      10 * iteratedDeriv 2 g (w x) * iteratedDeriv 2 w x * iteratedDeriv 3 w x) ≤
      30 * B * M ^ 4 * R := by
    have hc : Continuous fun x ↦ 10 * iteratedDeriv 2 g (w x) * iteratedDeriv 2 w x :=
      (continuous_const.mul (hg2_c.comp hw.continuous)).mul hw2_c
    have hpt : ∀ x, |10 * iteratedDeriv 2 g (w x) * iteratedDeriv 2 w x| ≤
        30 * B * M ^ 0 * periodicL2Norm (iteratedDeriv 3 w) := fun x ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), pow_zero, mul_one]
      have h1 : 10 * |iteratedDeriv 2 g (w x)| ≤ 10 * B :=
        mul_le_mul_of_nonneg_left (hgb 2 (by norm_num) (w x)) (by norm_num)
      calc 10 * |iteratedDeriv 2 g (w x)| * |iteratedDeriv 2 w x| ≤
            10 * B * (3 * periodicL2Norm (iteratedDeriv 3 w)) :=
          mul_le_mul h1 (hdw2_pt x) (abs_nonneg _) (by positivity)
        _ = 30 * B * periodicL2Norm (iteratedDeriv 3 w) := by ring
    have hmix : periodicL2Norm (iteratedDeriv 3 w) * periodicL2Norm (iteratedDeriv 3 w) ≤
        M ^ 2 * R := by simpa only [sq] using hn3sq
    exact commFive_l2_mul_mixed_le (by norm_num) hB hM1 hR0 (periodicL2Norm_nonneg _)
      (by norm_num : 0 + 2 ≤ 4) hc hw3_c hpt hmix
  have t5 : periodicL2Norm (fun x ↦
      5 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 4 w x) ≤
      15 * B * M ^ 4 * R := by
    have hc : Continuous fun x ↦ 5 * iteratedDeriv 2 g (w x) * deriv w x :=
      (continuous_const.mul (hg2_c.comp hw.continuous)).mul hdw_c
    have hpt : ∀ x, |5 * iteratedDeriv 2 g (w x) * deriv w x| ≤ 15 * B * M ^ 1 * 1 :=
      fun x ↦ by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), pow_one, mul_one]
        have h1 : 5 * |iteratedDeriv 2 g (w x)| ≤ 5 * B :=
          mul_le_mul_of_nonneg_left (hgb 2 (by norm_num) (w x)) (by norm_num)
        calc 5 * |iteratedDeriv 2 g (w x)| * |deriv w x| ≤ 5 * B * (3 * M) :=
              mul_le_mul h1 (hdw_pt x) (abs_nonneg _) (by positivity)
          _ = 15 * B * M := by ring
    exact commFive_l2_mul_mixed_le (by norm_num) hB hM1 hR0 zero_le_one
      (by norm_num : 1 + 1 ≤ 4) hc hw4_c hpt (by simpa only [one_mul, pow_one] using hn4)
  have t6 : periodicL2Norm (fun x ↦ deriv g (w x) * iteratedDeriv 5 w x) ≤ B * M ^ 4 * R := by
    have hpt : ∀ x, |deriv g (w x)| ≤ 1 * B * M ^ 0 * 1 := fun x ↦ by
      simpa only [one_mul, pow_zero, mul_one, iteratedDeriv_one] using hgb 1 (by norm_num) (w x)
    exact (commFive_l2_mul_mixed_le (by norm_num) hB hM1 hR0 zero_le_one
      (by norm_num : 0 + 0 ≤ 4) (hdg_c.comp hw.continuous) hw5_c hpt
      (by simpa only [one_mul, pow_zero] using hn5)).trans_eq (by ring)
  have hsum := periodicL2Norm_add6_le c1 c2 c3 c4 c5 c6 t1 t2 t3 t4 t5 t6
  have hcomp_eq : compFiveRem g w = fun x ↦
      10 * iteratedDeriv 4 g (w x) * deriv w x ^ 3 * iteratedDeriv 2 w x +
        15 * iteratedDeriv 3 g (w x) * deriv w x * iteratedDeriv 2 w x ^ 2 +
        10 * iteratedDeriv 3 g (w x) * deriv w x ^ 2 * iteratedDeriv 3 w x +
        10 * iteratedDeriv 2 g (w x) * iteratedDeriv 2 w x * iteratedDeriv 3 w x +
        5 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 4 w x +
        deriv g (w x) * iteratedDeriv 5 w x := rfl
  rw [hcomp_eq]
  exact hsum.trans_eq (by ring)

/-- Tame `H⁵` composition bound on `‖(g ∘ w)⁽⁵⁾‖_{L²}` for `2π`-periodic `C⁵` functions. -/
theorem iteratedDeriv_five_comp_bound {g w : ℝ → ℝ} {B M₂ : ℝ}
    (hB : 0 ≤ B) (hM₂ : 0 ≤ M₂) (hg : ContDiff ℝ 5 g)
    (hgb : ∀ r ≤ 5, ∀ y, |iteratedDeriv r g y| ≤ B)
    (hw_per : Function.Periodic w (2 * Real.pi)) (hw : ContDiff ℝ 5 w)
    (hw2 : ∀ k ≤ 2, periodicL2Sq (iteratedDeriv k w) ≤ M₂ ^ 2) :
    periodicL2Norm (iteratedDeriv 5 (g ∘ w)) ≤
      622 * B * (1 + M₂) ^ 5 * (1 + Real.sqrt (periodicHmSq 5 w)) := by
  set M : ℝ := 1 + M₂; set E₅ : ℝ := periodicHmSq 5 w; set R : ℝ := 1 + Real.sqrt E₅
  have hE₅ : 0 ≤ E₅ := zero_le_periodicHmSq 5 w
  have hM1 : 1 ≤ M := by linarith
  have hR1 : 1 ≤ R := by linarith [Real.sqrt_nonneg E₅]
  have hg5_c : Continuous (iteratedDeriv 5 g) := hg.continuous_iteratedDeriv' 5
  have hw1_c : Continuous (deriv w) := (hw.of_le (by norm_num)).continuous_deriv le_rfl
  have htop_c : Continuous fun x ↦ iteratedDeriv 5 g (w x) * deriv w x ^ 5 :=
    (hg5_c.comp hw.continuous).mul (hw1_c.pow 5)
  have hrem_c : Continuous (compFiveRem g w) := compFiveRem_continuous hg hw
  have hdw_pt : ∀ x, |deriv w x| ≤ 3 * M := abs_deriv_le_three_mul hM₂ hw_per hw (hw2 2 le_rfl)
  have hn1 : periodicL2Norm (deriv w) ≤ M := by
    simpa only [iteratedDeriv_one] using
      (periodicL2Norm_le_of_sq_le hM₂ (hw2 1 (by norm_num))).trans (by linarith)
  have htop_l2 : periodicL2Norm (fun x ↦ iteratedDeriv 5 g (w x) * deriv w x ^ 5) ≤
      81 * B * M ^ 5 * R := by
    have hrw : (fun x ↦ iteratedDeriv 5 g (w x) * deriv w x ^ 5) =
        fun x ↦ (iteratedDeriv 5 g (w x) * deriv w x ^ 4) * deriv w x := funext fun x ↦ by ring
    rw [hrw]
    have hc : Continuous fun x ↦ iteratedDeriv 5 g (w x) * deriv w x ^ 4 :=
      (hg5_c.comp hw.continuous).mul (hw1_c.pow 4)
    have hpt : ∀ x, |iteratedDeriv 5 g (w x) * deriv w x ^ 4| ≤ 81 * B * M ^ 4 := fun x ↦ by
      rw [abs_mul, abs_pow]
      have hd4 := pow_le_pow_left₀ (abs_nonneg _) (hdw_pt x) 4
      calc |iteratedDeriv 5 g (w x)| * |deriv w x| ^ 4 ≤ B * (3 * M) ^ 4 :=
            mul_le_mul (hgb 5 le_rfl (w x)) hd4 (by positivity) hB
        _ = 81 * B * M ^ 4 := by ring
    have hle := (periodicL2Norm_mul_le_left (by positivity) hc hw1_c hpt).trans
      (mul_le_mul_of_nonneg_left hn1 (by positivity))
    calc periodicL2Norm _ ≤ 81 * B * M ^ 4 * M := hle
      _ = 81 * B * M ^ 5 * 1 := by ring
      _ ≤ 81 * B * M ^ 5 * R := mul_le_mul_of_nonneg_left hR1 (by positivity)
  have hrem_l2 := (compFiveRem_l2_bound hB hM₂ hE₅ hg hgb hw_per hw hw2 le_rfl).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_one_le hM1 (by norm_num : 4 ≤ 5)) (by positivity)) (by positivity))
  have hid : iteratedDeriv 5 (g ∘ w) =
      fun x ↦ iteratedDeriv 5 g (w x) * deriv w x ^ 5 + compFiveRem g w x :=
    funext fun x ↦ by rw [iteratedDeriv_comp_five hg hw x, compFiveRem]; ring
  rw [hid]
  exact ((periodicL2Norm_add_le htop_c hrem_c).trans (add_le_add htop_l2 hrem_l2)).trans_eq
    (by ring)

private lemma commFive_t0_le {g w u : ℝ → ℝ} {B M₂ E₅ : ℝ}
    (hB : 0 ≤ B) (hM₂ : 0 ≤ M₂) (hg : ContDiff ℝ 5 g)
    (hgb : ∀ r ≤ 5, ∀ y, |iteratedDeriv r g y| ≤ B)
    (hw_per : Function.Periodic w (2 * Real.pi)) (hu_per : Function.Periodic u (2 * Real.pi))
    (hw : ContDiff ℝ 5 w) (hu5_cd : ContDiff ℝ 5 u)
    (hw2 : periodicL2Sq (iteratedDeriv 2 w) ≤ M₂ ^ 2) (hu5 : periodicHmSq 5 u ≤ E₅) :
    periodicL2Norm (fun x ↦ 5 * iteratedDeriv 1 (g ∘ w) x * iteratedDeriv 5 u x) ≤
      15 * B * (1 + M₂) ^ 5 * (1 + Real.sqrt E₅) := by
  set M : ℝ := 1 + M₂; set R : ℝ := 1 + Real.sqrt E₅
  have hM1 : 1 ≤ M := by linarith
  have hR0 : 0 ≤ R := by linarith [Real.sqrt_nonneg E₅]
  have hdw_pt : ∀ x, |deriv w x| ≤ 3 * M := abs_deriv_le_three_mul hM₂ hw_per hw hw2
  have hn5u : periodicL2Norm (iteratedDeriv 5 u) ≤ R :=
    (periodicL2Norm_deriv_le_of_hm5 le_rfl hu_per hu5_cd hu5).trans (by linarith)
  have hc : Continuous fun x ↦ 5 * iteratedDeriv 1 (g ∘ w) x :=
    continuous_const.mul (continuous_iteratedDeriv_of_cd5 1 (by norm_num) (hg.comp hw))
  have hpt : ∀ x, |5 * iteratedDeriv 1 (g ∘ w) x| ≤ 15 * B * M ^ 1 := fun x ↦ by
    rw [iteratedDeriv_comp_one (hg.of_le (by norm_num)) (hw.of_le (by norm_num)) x,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), pow_one, ← mul_assoc]
    have hg1 : |deriv g (w x)| ≤ B := by
      simpa only [iteratedDeriv_one] using hgb 1 (by norm_num) (w x)
    have h1 : 5 * |deriv g (w x)| ≤ 5 * B := mul_le_mul_of_nonneg_left hg1 (by norm_num)
    calc 5 * |deriv g (w x)| * |deriv w x| ≤ 5 * B * (3 * M) :=
          mul_le_mul h1 (hdw_pt x) (abs_nonneg _) (by positivity)
      _ = 15 * B * M := by ring
  exact commFive_l2_mul_pow (by norm_num) hB hM1 hR0 (by norm_num : 1 + 0 ≤ 5) hc
    (continuous_iteratedDeriv_of_cd5 5 le_rfl hu5_cd) hpt
    (by simpa only [pow_zero, one_mul] using hn5u)

private lemma one_le_one_add {x : ℝ} (hx : 0 ≤ x) : 1 ≤ 1 + x := le_add_of_nonneg_right hx

private lemma zero_le_one_add_sqrt (x : ℝ) : 0 ≤ 1 + Real.sqrt x := by positivity

private lemma commFive_cd5_basics {g w : ℝ → ℝ} (hg : ContDiff ℝ 5 g) (hw : ContDiff ℝ 5 w) :
    Continuous (deriv w) ∧ Continuous (deriv g) ∧
      Continuous (iteratedDeriv 2 g) ∧ Continuous (iteratedDeriv 2 w) :=
  ⟨continuous_deriv_of_cd5 hw, continuous_deriv_of_cd5 hg,
    continuous_iteratedDeriv_of_cd5 2 (by norm_num) hg,
    continuous_iteratedDeriv_of_cd5 2 (by norm_num) hw⟩

private lemma commFive_t1_le {g w u : ℝ → ℝ} {B M₂ E₅ : ℝ}
    (hB : 0 ≤ B) (hM₂ : 0 ≤ M₂) (hg : ContDiff ℝ 5 g)
    (hgb : ∀ r ≤ 5, ∀ y, |iteratedDeriv r g y| ≤ B)
    (hw_per : Function.Periodic w (2 * Real.pi)) (hw : ContDiff ℝ 5 w) (hu5_cd : ContDiff ℝ 5 u)
    (hw2 : periodicL2Sq (iteratedDeriv 2 w) ≤ M₂ ^ 2)
    (hn4u : periodicL2Norm (iteratedDeriv 4 u) ≤ (1 + M₂) * (1 + Real.sqrt E₅))
    (hn34 : periodicL2Norm (iteratedDeriv 3 w) * periodicL2Norm (iteratedDeriv 4 u) ≤
      (1 + M₂) * (1 + Real.sqrt E₅)) :
    periodicL2Norm (fun x ↦ 10 * iteratedDeriv 2 (g ∘ w) x * iteratedDeriv 4 u x) ≤
      120 * B * (1 + M₂) ^ 5 * (1 + Real.sqrt E₅) := by
  set M : ℝ := 1 + M₂; set R : ℝ := 1 + Real.sqrt E₅
  have hM1 := one_le_one_add hM₂
  have hR0 := zero_le_one_add_sqrt E₅
  obtain ⟨hdw_c, hdg_c, hg2_c, hw2_c⟩ := commFive_cd5_basics hg hw
  have hu4_c := continuous_iteratedDeriv_of_cd5 4 (by norm_num) hu5_cd
  have hdw_pt : ∀ x, |deriv w x| ≤ 3 * M := abs_deriv_le_three_mul hM₂ hw_per hw hw2
  have hdw2_pt := abs_iteratedDeriv_two_le hw_per hw
  have hT1_eq : (fun x ↦ 10 * iteratedDeriv 2 (g ∘ w) x * iteratedDeriv 4 u x) = fun x ↦
      10 * iteratedDeriv 2 g (w x) * deriv w x ^ 2 * iteratedDeriv 4 u x +
        10 * deriv g (w x) * iteratedDeriv 2 w x * iteratedDeriv 4 u x := funext fun x ↦ by
    rw [iteratedDeriv_comp_two (hg.of_le (by norm_num)) (hw.of_le (by norm_num)) x]; ring
  have hcA : Continuous fun x ↦
      10 * iteratedDeriv 2 g (w x) * deriv w x ^ 2 * iteratedDeriv 4 u x :=
    ((continuous_const.mul (hg2_c.comp hw.continuous)).mul (hdw_c.pow 2)).mul hu4_c
  have hcB : Continuous fun x ↦ 10 * deriv g (w x) * iteratedDeriv 2 w x * iteratedDeriv 4 u x :=
    ((continuous_const.mul (hdg_c.comp hw.continuous)).mul hw2_c).mul hu4_c
  have hA : periodicL2Norm (fun x ↦
      10 * iteratedDeriv 2 g (w x) * deriv w x ^ 2 * iteratedDeriv 4 u x) ≤
      90 * B * M ^ 5 * R := by
    have hc : Continuous fun x ↦ 10 * iteratedDeriv 2 g (w x) * deriv w x ^ 2 :=
      (continuous_const.mul (hg2_c.comp hw.continuous)).mul (hdw_c.pow 2)
    have hpt : ∀ x, |10 * iteratedDeriv 2 g (w x) * deriv w x ^ 2| ≤ 90 * B * M ^ 2 := fun x ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_pow]
      have h1 : 10 * |iteratedDeriv 2 g (w x)| ≤ 10 * B :=
        mul_le_mul_of_nonneg_left (hgb 2 (by norm_num) (w x)) (by norm_num)
      calc 10 * |iteratedDeriv 2 g (w x)| * |deriv w x| ^ 2 ≤ 10 * B * (3 * M) ^ 2 :=
            mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) (hdw_pt x) 2) (by positivity)
              (by positivity)
        _ = 90 * B * M ^ 2 := by ring
    exact commFive_l2_mul_pow (by norm_num) hB hM1 hR0 (by norm_num : 2 + 1 ≤ 5) hc hu4_c hpt
      (by simpa only [pow_one] using hn4u)
  have hB_t : periodicL2Norm (fun x ↦
      10 * deriv g (w x) * iteratedDeriv 2 w x * iteratedDeriv 4 u x) ≤
      30 * B * M ^ 5 * R := by
    have hc : Continuous fun x ↦ 10 * deriv g (w x) * iteratedDeriv 2 w x :=
      (continuous_const.mul (hdg_c.comp hw.continuous)).mul hw2_c
    have hpt : ∀ x, |10 * deriv g (w x) * iteratedDeriv 2 w x| ≤
        30 * B * M ^ 0 * periodicL2Norm (iteratedDeriv 3 w) := fun x ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), pow_zero, mul_one]
      have hg1 : |deriv g (w x)| ≤ B := by
        simpa only [iteratedDeriv_one] using hgb 1 (by norm_num) (w x)
      have h1 : 10 * |deriv g (w x)| ≤ 10 * B := mul_le_mul_of_nonneg_left hg1 (by norm_num)
      calc 10 * |deriv g (w x)| * |iteratedDeriv 2 w x| ≤
            10 * B * (3 * periodicL2Norm (iteratedDeriv 3 w)) :=
          mul_le_mul h1 (hdw2_pt x) (abs_nonneg _) (by positivity)
        _ = 30 * B * periodicL2Norm (iteratedDeriv 3 w) := by ring
    exact commFive_l2_mul_mixed (by norm_num) hB hM1 hR0 (periodicL2Norm_nonneg _)
      (by norm_num : 0 + 1 ≤ 5) hc hu4_c hpt (by simpa only [pow_one] using hn34)
  rw [hT1_eq]
  exact ((periodicL2Norm_add_le hcA hcB).trans (add_le_add hA hB_t)).trans_eq (by ring)

private lemma commFive_t2_le {g w u : ℝ → ℝ} {B M₂ E₅ : ℝ}
    (hB : 0 ≤ B) (hM₂ : 0 ≤ M₂) (hg : ContDiff ℝ 5 g)
    (hgb : ∀ r ≤ 5, ∀ y, |iteratedDeriv r g y| ≤ B)
    (hw_per : Function.Periodic w (2 * Real.pi)) (hw : ContDiff ℝ 5 w) (hu5_cd : ContDiff ℝ 5 u)
    (hw2 : periodicL2Sq (iteratedDeriv 2 w) ≤ M₂ ^ 2)
    (hn3u : periodicL2Norm (iteratedDeriv 3 u) ≤ (1 + M₂) * (1 + Real.sqrt E₅))
    (hn33 : periodicL2Norm (iteratedDeriv 3 w) * periodicL2Norm (iteratedDeriv 3 u) ≤
      (1 + M₂) ^ 2 * (1 + Real.sqrt E₅))
    (hn43 : periodicL2Norm (iteratedDeriv 4 w) * periodicL2Norm (iteratedDeriv 3 u) ≤
      (1 + M₂) * (1 + Real.sqrt E₅)) :
    periodicL2Norm (fun x ↦ 10 * iteratedDeriv 3 (g ∘ w) x * iteratedDeriv 3 u x) ≤
      570 * B * (1 + M₂) ^ 5 * (1 + Real.sqrt E₅) := by
  set M : ℝ := 1 + M₂; set R : ℝ := 1 + Real.sqrt E₅
  obtain ⟨hdw_c, hdg_c, hg2_c, hw2_c⟩ := commFive_cd5_basics hg hw
  have hg3_c := continuous_iteratedDeriv_of_cd5 3 (by norm_num) hg
  have hw3_c := continuous_iteratedDeriv_of_cd5 3 (by norm_num) hw
  have hu3_c := continuous_iteratedDeriv_of_cd5 3 (by norm_num) hu5_cd
  have hM1 := one_le_one_add hM₂; have hR0 := zero_le_one_add_sqrt E₅
  have hdw_pt : ∀ x, |deriv w x| ≤ 3 * M := abs_deriv_le_three_mul hM₂ hw_per hw hw2
  have hdw2_pt := abs_iteratedDeriv_two_le hw_per hw
  have hdw3_pt := abs_iteratedDeriv_three_le hw_per hw
  have hT2_eq : (fun x ↦ 10 * iteratedDeriv 3 (g ∘ w) x * iteratedDeriv 3 u x) = fun x ↦
      10 * iteratedDeriv 3 g (w x) * deriv w x ^ 3 * iteratedDeriv 3 u x +
        30 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 2 w x * iteratedDeriv 3 u x +
        10 * deriv g (w x) * iteratedDeriv 3 w x * iteratedDeriv 3 u x := funext fun x ↦ by
    rw [iteratedDeriv_comp_three (hg.of_le (by norm_num)) (hw.of_le (by norm_num)) x]; ring
  have hcA : Continuous fun x ↦
      10 * iteratedDeriv 3 g (w x) * deriv w x ^ 3 * iteratedDeriv 3 u x :=
    ((continuous_const.mul (hg3_c.comp hw.continuous)).mul (hdw_c.pow 3)).mul hu3_c
  have hcB : Continuous fun x ↦
      30 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 2 w x * iteratedDeriv 3 u x :=
    (((continuous_const.mul (hg2_c.comp hw.continuous)).mul hdw_c).mul hw2_c).mul hu3_c
  have hcC : Continuous fun x ↦ 10 * deriv g (w x) * iteratedDeriv 3 w x * iteratedDeriv 3 u x :=
    ((continuous_const.mul (hdg_c.comp hw.continuous)).mul hw3_c).mul hu3_c
  have hA : periodicL2Norm (fun x ↦
      10 * iteratedDeriv 3 g (w x) * deriv w x ^ 3 * iteratedDeriv 3 u x) ≤
      270 * B * M ^ 5 * R := by
    have hc : Continuous fun x ↦ 10 * iteratedDeriv 3 g (w x) * deriv w x ^ 3 :=
      (continuous_const.mul (hg3_c.comp hw.continuous)).mul (hdw_c.pow 3)
    have hpt : ∀ x, |10 * iteratedDeriv 3 g (w x) * deriv w x ^ 3| ≤ 270 * B * M ^ 3 := fun x ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_pow]
      have h1 : 10 * |iteratedDeriv 3 g (w x)| ≤ 10 * B :=
        mul_le_mul_of_nonneg_left (hgb 3 (by norm_num) (w x)) (by norm_num)
      calc 10 * |iteratedDeriv 3 g (w x)| * |deriv w x| ^ 3 ≤ 10 * B * (3 * M) ^ 3 :=
            mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) (hdw_pt x) 3) (by positivity)
              (by positivity)
        _ = 270 * B * M ^ 3 := by ring
    exact commFive_l2_mul_pow (by norm_num) hB hM1 hR0 (by norm_num : 3 + 1 ≤ 5) hc hu3_c hpt
      (by simpa only [pow_one] using hn3u)
  have hB_t : periodicL2Norm (fun x ↦
      30 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 2 w x * iteratedDeriv 3 u x) ≤
      270 * B * M ^ 5 * R := by
    have hc : Continuous fun x ↦
        30 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 2 w x :=
      ((continuous_const.mul (hg2_c.comp hw.continuous)).mul hdw_c).mul hw2_c
    have hpt : ∀ x, |30 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 2 w x| ≤
        270 * B * M ^ 1 * periodicL2Norm (iteratedDeriv 3 w) := fun x ↦ by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 30), pow_one]
      have h1 : 30 * |iteratedDeriv 2 g (w x)| ≤ 30 * B :=
        mul_le_mul_of_nonneg_left (hgb 2 (by norm_num) (w x)) (by norm_num)
      have h2 := mul_le_mul h1 (hdw_pt x) (abs_nonneg _) (by positivity)
      calc 30 * |iteratedDeriv 2 g (w x)| * |deriv w x| * |iteratedDeriv 2 w x| ≤
            30 * B * (3 * M) * (3 * periodicL2Norm (iteratedDeriv 3 w)) :=
          mul_le_mul h2 (hdw2_pt x) (abs_nonneg _) (by positivity)
        _ = 270 * B * M * periodicL2Norm (iteratedDeriv 3 w) := by ring
    exact commFive_l2_mul_mixed (by norm_num) hB hM1 hR0 (periodicL2Norm_nonneg _)
      (by norm_num : 1 + 2 ≤ 5) hc hu3_c hpt hn33
  have hC_t : periodicL2Norm (fun x ↦
      10 * deriv g (w x) * iteratedDeriv 3 w x * iteratedDeriv 3 u x) ≤
      30 * B * M ^ 5 * R := by
    have hc : Continuous fun x ↦ 10 * deriv g (w x) * iteratedDeriv 3 w x :=
      (continuous_const.mul (hdg_c.comp hw.continuous)).mul hw3_c
    have hpt : ∀ x, |10 * deriv g (w x) * iteratedDeriv 3 w x| ≤
        30 * B * M ^ 0 * periodicL2Norm (iteratedDeriv 4 w) := fun x ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), pow_zero, mul_one]
      have hg1 : |deriv g (w x)| ≤ B := by
        simpa only [iteratedDeriv_one] using hgb 1 (by norm_num) (w x)
      have h1 : 10 * |deriv g (w x)| ≤ 10 * B := mul_le_mul_of_nonneg_left hg1 (by norm_num)
      calc 10 * |deriv g (w x)| * |iteratedDeriv 3 w x| ≤
            10 * B * (3 * periodicL2Norm (iteratedDeriv 4 w)) :=
          mul_le_mul h1 (hdw3_pt x) (abs_nonneg _) (by positivity)
        _ = 30 * B * periodicL2Norm (iteratedDeriv 4 w) := by ring
    exact commFive_l2_mul_mixed (by norm_num) hB hM1 hR0 (periodicL2Norm_nonneg _)
      (by norm_num : 0 + 1 ≤ 5) hc hu3_c hpt (by simpa only [pow_one] using hn43)
  rw [hT2_eq]
  exact (periodicL2Norm_add3_le hcA hcB hcC hA hB_t hC_t).trans_eq (by ring)

private lemma commFive_t3_le {g w u : ℝ → ℝ} {B M₂ E₅ : ℝ}
    (hB : 0 ≤ B) (hM₂ : 0 ≤ M₂) (hg : ContDiff ℝ 5 g)
    (hgb : ∀ r ≤ 5, ∀ y, |iteratedDeriv r g y| ≤ B)
    (hw_per : Function.Periodic w (2 * Real.pi)) (hu_per : Function.Periodic u (2 * Real.pi))
    (hw : ContDiff ℝ 5 w) (hu5_cd : ContDiff ℝ 5 u)
    (hw2 : periodicL2Sq (iteratedDeriv 2 w) ≤ M₂ ^ 2)
    (hu2 : periodicL2Sq (iteratedDeriv 2 u) ≤ M₂ ^ 2)
    (hn3u : periodicL2Norm (iteratedDeriv 3 u) ≤ (1 + M₂) * (1 + Real.sqrt E₅))
    (hn33 : periodicL2Norm (iteratedDeriv 3 w) * periodicL2Norm (iteratedDeriv 3 u) ≤
      (1 + M₂) ^ 2 * (1 + Real.sqrt E₅))
    (hn43 : periodicL2Norm (iteratedDeriv 4 w) * periodicL2Norm (iteratedDeriv 3 u) ≤
      (1 + M₂) * (1 + Real.sqrt E₅)) :
    periodicL2Norm (fun x ↦ 5 * iteratedDeriv 4 (g ∘ w) x * iteratedDeriv 2 u x) ≤
      1545 * B * (1 + M₂) ^ 5 * (1 + Real.sqrt E₅) := by
  set M : ℝ := 1 + M₂; set R : ℝ := 1 + Real.sqrt E₅
  have hM1 := one_le_one_add hM₂; have hR0 := zero_le_one_add_sqrt E₅
  obtain ⟨hdw_c, hdg_c, hg2_c, hw2_c⟩ := commFive_cd5_basics hg hw
  have hg3_c := continuous_iteratedDeriv_of_cd5 3 (by norm_num) hg
  have hg4_c := continuous_iteratedDeriv_of_cd5 4 (by norm_num) hg
  have hw3_c := continuous_iteratedDeriv_of_cd5 3 (by norm_num) hw
  have hw4_c := continuous_iteratedDeriv_of_cd5 4 (by norm_num) hw
  have hu2_c := continuous_iteratedDeriv_of_cd5 2 (by norm_num) hu5_cd
  have hdw_pt : ∀ x, |deriv w x| ≤ 3 * M := abs_deriv_le_three_mul hM₂ hw_per hw hw2
  have hdw2_pt := abs_iteratedDeriv_two_le hw_per hw
  have hdu2_pt := abs_iteratedDeriv_two_le hu_per hu5_cd
  have hn2w : periodicL2Norm (iteratedDeriv 2 w) ≤ M :=
    (periodicL2Norm_le_of_sq_le hM₂ hw2).trans (by linarith)
  have hn2u : periodicL2Norm (iteratedDeriv 2 u) ≤ M :=
    (periodicL2Norm_le_of_sq_le hM₂ hu2).trans (by linarith)
  have hT3_eq : (fun x ↦ 5 * iteratedDeriv 4 (g ∘ w) x * iteratedDeriv 2 u x) = fun x ↦
      5 * iteratedDeriv 4 g (w x) * deriv w x ^ 4 * iteratedDeriv 2 u x +
        30 * iteratedDeriv 3 g (w x) * deriv w x ^ 2 * iteratedDeriv 2 w x *
          iteratedDeriv 2 u x +
        15 * iteratedDeriv 2 g (w x) * iteratedDeriv 2 w x ^ 2 * iteratedDeriv 2 u x +
        20 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 3 w x * iteratedDeriv 2 u x +
        5 * deriv g (w x) * iteratedDeriv 4 w x * iteratedDeriv 2 u x := funext fun x ↦ by
    rw [iteratedDeriv_comp_four (hg.of_le (by norm_num)) (hw.of_le (by norm_num)) x]; ring
  have c1 : Continuous fun x ↦
      5 * iteratedDeriv 4 g (w x) * deriv w x ^ 4 * iteratedDeriv 2 u x :=
    ((continuous_const.mul (hg4_c.comp hw.continuous)).mul (hdw_c.pow 4)).mul hu2_c
  have c2 : Continuous fun x ↦
      30 * iteratedDeriv 3 g (w x) * deriv w x ^ 2 * iteratedDeriv 2 w x * iteratedDeriv 2 u x :=
    (((continuous_const.mul (hg3_c.comp hw.continuous)).mul (hdw_c.pow 2)).mul hw2_c).mul hu2_c
  have c3 : Continuous fun x ↦
      15 * iteratedDeriv 2 g (w x) * iteratedDeriv 2 w x ^ 2 * iteratedDeriv 2 u x :=
    ((continuous_const.mul (hg2_c.comp hw.continuous)).mul (hw2_c.pow 2)).mul hu2_c
  have c4 : Continuous fun x ↦
      20 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 3 w x * iteratedDeriv 2 u x :=
    (((continuous_const.mul (hg2_c.comp hw.continuous)).mul hdw_c).mul hw3_c).mul hu2_c
  have c5 : Continuous fun x ↦
      5 * deriv g (w x) * iteratedDeriv 4 w x * iteratedDeriv 2 u x :=
    ((continuous_const.mul (hdg_c.comp hw.continuous)).mul hw4_c).mul hu2_c
  have s1 : periodicL2Norm (fun x ↦
      5 * iteratedDeriv 4 g (w x) * deriv w x ^ 4 * iteratedDeriv 2 u x) ≤
      405 * B * M ^ 5 * R := by
    have hc : Continuous fun x ↦ 5 * iteratedDeriv 4 g (w x) * deriv w x ^ 4 :=
      (continuous_const.mul (hg4_c.comp hw.continuous)).mul (hdw_c.pow 4)
    have hpt : ∀ x, |5 * iteratedDeriv 4 g (w x) * deriv w x ^ 4| ≤ 405 * B * M ^ 4 := fun x ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_pow]
      have h1 : 5 * |iteratedDeriv 4 g (w x)| ≤ 5 * B :=
        mul_le_mul_of_nonneg_left (hgb 4 (by norm_num) (w x)) (by norm_num)
      calc 5 * |iteratedDeriv 4 g (w x)| * |deriv w x| ^ 4 ≤ 5 * B * (3 * M) ^ 4 :=
            mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) (hdw_pt x) 4) (by positivity)
              (by positivity)
        _ = 405 * B * M ^ 4 := by ring
    have hR1 : 1 ≤ R := by linarith [Real.sqrt_nonneg E₅]
    have hnu : periodicL2Norm (iteratedDeriv 2 u) ≤ M ^ 1 * R := by
      simpa only [pow_one] using (hn2u.trans (le_mul_of_one_le_right (by positivity) hR1))
    exact commFive_l2_mul_pow (by norm_num) hB hM1 hR0 (by norm_num : 4 + 1 ≤ 5) hc hu2_c hpt hnu
  have s2 : periodicL2Norm (fun x ↦
      30 * iteratedDeriv 3 g (w x) * deriv w x ^ 2 * iteratedDeriv 2 w x *
        iteratedDeriv 2 u x) ≤ 810 * B * M ^ 5 * R := by
    have hrw : (fun x ↦ 30 * iteratedDeriv 3 g (w x) * deriv w x ^ 2 * iteratedDeriv 2 w x *
        iteratedDeriv 2 u x) = fun x ↦
        (30 * iteratedDeriv 3 g (w x) * deriv w x ^ 2 * iteratedDeriv 2 u x) *
          iteratedDeriv 2 w x := funext fun x ↦ by ring
    rw [hrw]
    have hc : Continuous fun x ↦
        30 * iteratedDeriv 3 g (w x) * deriv w x ^ 2 * iteratedDeriv 2 u x :=
      ((continuous_const.mul (hg3_c.comp hw.continuous)).mul (hdw_c.pow 2)).mul hu2_c
    have hpt : ∀ x, |30 * iteratedDeriv 3 g (w x) * deriv w x ^ 2 * iteratedDeriv 2 u x| ≤
        810 * B * M ^ 2 * periodicL2Norm (iteratedDeriv 3 u) := fun x ↦ by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 30), abs_pow]
      have h1 : 30 * |iteratedDeriv 3 g (w x)| ≤ 30 * B :=
        mul_le_mul_of_nonneg_left (hgb 3 (by norm_num) (w x)) (by norm_num)
      have h2 := mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) (hdw_pt x) 2) (by positivity)
        (by positivity)
      calc 30 * |iteratedDeriv 3 g (w x)| * |deriv w x| ^ 2 * |iteratedDeriv 2 u x| ≤
            30 * B * (3 * M) ^ 2 * (3 * periodicL2Norm (iteratedDeriv 3 u)) :=
          mul_le_mul h2 (hdu2_pt x) (abs_nonneg _) (by positivity)
        _ = 810 * B * M ^ 2 * periodicL2Norm (iteratedDeriv 3 u) := by ring
    have hmix : periodicL2Norm (iteratedDeriv 3 u) * periodicL2Norm (iteratedDeriv 2 w) ≤
        M ^ 2 * R := by
      calc periodicL2Norm (iteratedDeriv 3 u) * periodicL2Norm (iteratedDeriv 2 w) ≤
            (M * R) * M := mul_le_mul hn3u hn2w (periodicL2Norm_nonneg _) (by positivity)
        _ = M ^ 2 * R := by ring
    exact commFive_l2_mul_mixed (by norm_num) hB hM1 hR0 (periodicL2Norm_nonneg _)
      (by norm_num : 2 + 2 ≤ 5) hc hw2_c hpt hmix
  have s3 : periodicL2Norm (fun x ↦
      15 * iteratedDeriv 2 g (w x) * iteratedDeriv 2 w x ^ 2 * iteratedDeriv 2 u x) ≤
      135 * B * M ^ 5 * R := by
    have hrw : (fun x ↦
        15 * iteratedDeriv 2 g (w x) * iteratedDeriv 2 w x ^ 2 * iteratedDeriv 2 u x) =
        fun x ↦ (15 * iteratedDeriv 2 g (w x) * iteratedDeriv 2 w x * iteratedDeriv 2 u x) *
          iteratedDeriv 2 w x := funext fun x ↦ by ring
    rw [hrw]
    have hc : Continuous fun x ↦
        15 * iteratedDeriv 2 g (w x) * iteratedDeriv 2 w x * iteratedDeriv 2 u x :=
      ((continuous_const.mul (hg2_c.comp hw.continuous)).mul hw2_c).mul hu2_c
    have h3w := periodicL2Norm_nonneg (iteratedDeriv 3 w)
    have hpt : ∀ x, |15 * iteratedDeriv 2 g (w x) * iteratedDeriv 2 w x * iteratedDeriv 2 u x| ≤
        135 * B * M ^ 0 * (periodicL2Norm (iteratedDeriv 3 w) *
          periodicL2Norm (iteratedDeriv 3 u)) := fun x ↦ by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15), pow_zero, mul_one]
      have h1 : 15 * |iteratedDeriv 2 g (w x)| ≤ 15 * B :=
        mul_le_mul_of_nonneg_left (hgb 2 (by norm_num) (w x)) (by norm_num)
      have h2 := mul_le_mul h1 (hdw2_pt x) (abs_nonneg _) (by positivity)
      calc 15 * |iteratedDeriv 2 g (w x)| * |iteratedDeriv 2 w x| * |iteratedDeriv 2 u x| ≤
            15 * B * (3 * periodicL2Norm (iteratedDeriv 3 w)) *
              (3 * periodicL2Norm (iteratedDeriv 3 u)) :=
          mul_le_mul h2 (hdu2_pt x) (abs_nonneg _) (by positivity)
        _ = 135 * B * (periodicL2Norm (iteratedDeriv 3 w) *
              periodicL2Norm (iteratedDeriv 3 u)) := by ring
    have hmix : (periodicL2Norm (iteratedDeriv 3 w) * periodicL2Norm (iteratedDeriv 3 u)) *
        periodicL2Norm (iteratedDeriv 2 w) ≤ M ^ 3 * R := by
      calc (periodicL2Norm (iteratedDeriv 3 w) * periodicL2Norm (iteratedDeriv 3 u)) *
            periodicL2Norm (iteratedDeriv 2 w) ≤ (M ^ 2 * R) * M :=
          mul_le_mul hn33 hn2w (periodicL2Norm_nonneg _) (by positivity)
        _ = M ^ 3 * R := by ring
    exact commFive_l2_mul_mixed (by norm_num) hB hM1 hR0
      (mul_nonneg h3w (periodicL2Norm_nonneg _)) (by norm_num : 0 + 3 ≤ 5) hc hw2_c hpt hmix
  have s4 : periodicL2Norm (fun x ↦
      20 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 3 w x * iteratedDeriv 2 u x) ≤
      180 * B * M ^ 5 * R := by
    have hrw : (fun x ↦ 20 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 3 w x *
        iteratedDeriv 2 u x) = fun x ↦
        (20 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 2 u x) *
          iteratedDeriv 3 w x := funext fun x ↦ by ring
    rw [hrw]
    have hc : Continuous fun x ↦
        20 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 2 u x :=
      ((continuous_const.mul (hg2_c.comp hw.continuous)).mul hdw_c).mul hu2_c
    have hpt : ∀ x, |20 * iteratedDeriv 2 g (w x) * deriv w x * iteratedDeriv 2 u x| ≤
        180 * B * M ^ 1 * periodicL2Norm (iteratedDeriv 3 u) := fun x ↦ by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20), pow_one]
      have h1 : 20 * |iteratedDeriv 2 g (w x)| ≤ 20 * B :=
        mul_le_mul_of_nonneg_left (hgb 2 (by norm_num) (w x)) (by norm_num)
      have h2 := mul_le_mul h1 (hdw_pt x) (abs_nonneg _) (by positivity)
      calc 20 * |iteratedDeriv 2 g (w x)| * |deriv w x| * |iteratedDeriv 2 u x| ≤
            20 * B * (3 * M) * (3 * periodicL2Norm (iteratedDeriv 3 u)) :=
          mul_le_mul h2 (hdu2_pt x) (abs_nonneg _) (by positivity)
        _ = 180 * B * M * periodicL2Norm (iteratedDeriv 3 u) := by ring
    have hmix : periodicL2Norm (iteratedDeriv 3 u) * periodicL2Norm (iteratedDeriv 3 w) ≤
        M ^ 2 * R := by rw [mul_comm]; exact hn33
    exact commFive_l2_mul_mixed (by norm_num) hB hM1 hR0 (periodicL2Norm_nonneg _)
      (by norm_num : 1 + 2 ≤ 5) hc hw3_c hpt hmix
  have s5 : periodicL2Norm (fun x ↦
      5 * deriv g (w x) * iteratedDeriv 4 w x * iteratedDeriv 2 u x) ≤
      15 * B * M ^ 5 * R := by
    have hrw : (fun x ↦ 5 * deriv g (w x) * iteratedDeriv 4 w x * iteratedDeriv 2 u x) =
        fun x ↦ (5 * deriv g (w x) * iteratedDeriv 2 u x) * iteratedDeriv 4 w x :=
      funext fun x ↦ by ring
    rw [hrw]
    have hc : Continuous fun x ↦ 5 * deriv g (w x) * iteratedDeriv 2 u x :=
      (continuous_const.mul (hdg_c.comp hw.continuous)).mul hu2_c
    have hpt : ∀ x, |5 * deriv g (w x) * iteratedDeriv 2 u x| ≤
        15 * B * M ^ 0 * periodicL2Norm (iteratedDeriv 3 u) := fun x ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), pow_zero, mul_one]
      have hg1 : |deriv g (w x)| ≤ B := by
        simpa only [iteratedDeriv_one] using hgb 1 (by norm_num) (w x)
      have h1 : 5 * |deriv g (w x)| ≤ 5 * B := mul_le_mul_of_nonneg_left hg1 (by norm_num)
      calc 5 * |deriv g (w x)| * |iteratedDeriv 2 u x| ≤
            5 * B * (3 * periodicL2Norm (iteratedDeriv 3 u)) :=
          mul_le_mul h1 (hdu2_pt x) (abs_nonneg _) (by positivity)
        _ = 15 * B * periodicL2Norm (iteratedDeriv 3 u) := by ring
    have hmix : periodicL2Norm (iteratedDeriv 3 u) * periodicL2Norm (iteratedDeriv 4 w) ≤
        M ^ 1 * R := by rw [mul_comm, pow_one]; exact hn43
    exact commFive_l2_mul_mixed (by norm_num) hB hM1 hR0 (periodicL2Norm_nonneg _)
      (by norm_num : 0 + 1 ≤ 5) hc hw4_c hpt hmix
  rw [hT3_eq]
  exact (periodicL2Norm_add5_le c1 c2 c3 c4 c5 s1 s2 s3 s4 s5).trans_eq (by ring)

private lemma commFive_t4_le {g w u : ℝ → ℝ} {B M₂ E₅ : ℝ}
    (hB : 0 ≤ B) (hM₂ : 0 ≤ M₂) (hE₅ : 0 ≤ E₅) (hg : ContDiff ℝ 5 g)
    (hgb : ∀ r ≤ 5, ∀ y, |iteratedDeriv r g y| ≤ B)
    (hw_per : Function.Periodic w (2 * Real.pi)) (hu_per : Function.Periodic u (2 * Real.pi))
    (hw : ContDiff ℝ 5 w) (hu5_cd : ContDiff ℝ 5 u)
    (hw2 : ∀ k ≤ 2, periodicL2Sq (iteratedDeriv k w) ≤ M₂ ^ 2)
    (hu2 : periodicL2Sq (iteratedDeriv 2 u) ≤ M₂ ^ 2)
    (hw5 : periodicHmSq 5 w ≤ E₅) (hu5 : periodicHmSq 5 u ≤ E₅) :
    periodicL2Norm (fun x ↦ iteratedDeriv 5 (g ∘ w) x * deriv u x) ≤
      1866 * B * (1 + M₂) ^ 5 * (1 + Real.sqrt E₅) := by
  set M : ℝ := 1 + M₂; set R : ℝ := 1 + Real.sqrt E₅
  have hM1 : 1 ≤ M := by linarith
  have hR0 : 0 ≤ R := by linarith [Real.sqrt_nonneg E₅]
  have hdw_c := continuous_deriv_of_cd5 hw
  have hdu_c := continuous_deriv_of_cd5 hu5_cd
  have hg5_c := continuous_iteratedDeriv_of_cd5 5 le_rfl hg
  have hdw_pt : ∀ x, |deriv w x| ≤ 3 * M := abs_deriv_le_three_mul hM₂ hw_per hw (hw2 2 le_rfl)
  have hdu_pt : ∀ x, |deriv u x| ≤ 3 * M := abs_deriv_le_three_mul hM₂ hu_per hu5_cd hu2
  have hn1u : periodicL2Norm (deriv u) ≤ R := by
    simpa only [iteratedDeriv_one] using
      (periodicL2Norm_deriv_le_of_hm5 (by norm_num : 1 ≤ 5) hu_per hu5_cd hu5).trans (by linarith)
  have hT4_eq : (fun x ↦ iteratedDeriv 5 (g ∘ w) x * deriv u x) = fun x ↦
      (iteratedDeriv 5 g (w x) * deriv w x ^ 5) * deriv u x +
        compFiveRem g w x * deriv u x := funext fun x ↦ by
    rw [iteratedDeriv_comp_five hg hw x, compFiveRem]; ring
  have hcA : Continuous fun x ↦ (iteratedDeriv 5 g (w x) * deriv w x ^ 5) * deriv u x :=
    ((hg5_c.comp hw.continuous).mul (hdw_c.pow 5)).mul hdu_c
  have hcB : Continuous fun x ↦ compFiveRem g w x * deriv u x :=
    (compFiveRem_continuous hg hw).mul hdu_c
  have hA : periodicL2Norm (fun x ↦ (iteratedDeriv 5 g (w x) * deriv w x ^ 5) * deriv u x) ≤
      243 * B * M ^ 5 * R := by
    have hc : Continuous fun x ↦ iteratedDeriv 5 g (w x) * deriv w x ^ 5 :=
      (hg5_c.comp hw.continuous).mul (hdw_c.pow 5)
    have hpt : ∀ x, |iteratedDeriv 5 g (w x) * deriv w x ^ 5| ≤ 243 * B * M ^ 5 := fun x ↦ by
      rw [abs_mul, abs_pow]
      calc |iteratedDeriv 5 g (w x)| * |deriv w x| ^ 5 ≤ B * (3 * M) ^ 5 :=
            mul_le_mul (hgb 5 le_rfl (w x)) (pow_le_pow_left₀ (abs_nonneg _) (hdw_pt x) 5)
              (by positivity) hB
        _ = 243 * B * M ^ 5 := by ring
    exact commFive_l2_mul_pow (by norm_num) hB hM1 hR0 (by norm_num : 5 + 0 ≤ 5) hc hdu_c hpt
      (by simpa only [pow_zero, one_mul] using hn1u)
  have hB_t : periodicL2Norm (fun x ↦ compFiveRem g w x * deriv u x) ≤ 1623 * B * M ^ 5 * R := by
    have hrem := compFiveRem_l2_bound hB hM₂ hE₅ hg hgb hw_per hw hw2 hw5
    have hle := periodicL2Norm_mul_le_right (by positivity : 0 ≤ 3 * M)
      (compFiveRem_continuous hg hw) hdu_c hdu_pt
    exact (hle.trans (mul_le_mul_of_nonneg_left hrem (by positivity))).trans_eq (by ring)
  rw [hT4_eq]
  exact ((periodicL2Norm_add_le hcA hcB).trans (add_le_add hA hB_t)).trans_eq (by ring)

private lemma iteratedDeriv_five_commutator_bound_aux {g w u : ℝ → ℝ} {B M₂ E₅ : ℝ}
    (hB : 0 ≤ B) (hM₂ : 0 ≤ M₂) (hE₅ : 0 ≤ E₅) (hg : ContDiff ℝ 5 g)
    (hgb : ∀ r ≤ 5, ∀ y, |iteratedDeriv r g y| ≤ B)
    (hw_per : Function.Periodic w (2 * Real.pi)) (hu_per : Function.Periodic u (2 * Real.pi))
    (hw : ContDiff ℝ 5 w) (hu : ContDiff ℝ 6 u)
    (hw2 : ∀ k ≤ 2, periodicL2Sq (iteratedDeriv k w) ≤ M₂ ^ 2)
    (hu2 : ∀ k ≤ 2, periodicL2Sq (iteratedDeriv k u) ≤ M₂ ^ 2)
    (hw5 : periodicHmSq 5 w ≤ E₅) (hu5 : periodicHmSq 5 u ≤ E₅) :
    periodicL2Norm (fun x ↦ iteratedDeriv 5 (fun y ↦ g (w y) * deriv u y) x -
        g (w x) * iteratedDeriv 6 u x) ≤
      4116 * B * (1 + M₂) ^ 5 * (1 + Real.sqrt E₅) := by
  have hu5_cd : ContDiff ℝ 5 u := hu.of_le (by norm_num)
  have hcomp_c : ∀ j : ℕ, j ≤ 5 → Continuous (iteratedDeriv j (g ∘ w)) := fun j hj ↦
    ((hg.of_le (by exact_mod_cast hj)).comp
      (hw.of_le (by exact_mod_cast hj))).continuous_iteratedDeriv' j
  have hu_c : ∀ r ≤ 5, Continuous (iteratedDeriv r u) := fun r hr ↦
    continuous_iteratedDeriv_of_cd5 r hr hu5_cd
  have hT0_c : Continuous fun x ↦ 5 * iteratedDeriv 1 (g ∘ w) x * iteratedDeriv 5 u x :=
    (continuous_const.mul (hcomp_c 1 (by norm_num))).mul (hu_c 5 le_rfl)
  have hT1_c : Continuous fun x ↦ 10 * iteratedDeriv 2 (g ∘ w) x * iteratedDeriv 4 u x :=
    (continuous_const.mul (hcomp_c 2 (by norm_num))).mul (hu_c 4 (by norm_num))
  have hT2_c : Continuous fun x ↦ 10 * iteratedDeriv 3 (g ∘ w) x * iteratedDeriv 3 u x :=
    (continuous_const.mul (hcomp_c 3 (by norm_num))).mul (hu_c 3 (by norm_num))
  have hT3_c : Continuous fun x ↦ 5 * iteratedDeriv 4 (g ∘ w) x * iteratedDeriv 2 u x :=
    (continuous_const.mul (hcomp_c 4 (by norm_num))).mul (hu_c 2 (by norm_num))
  have hT4_c : Continuous fun x ↦ iteratedDeriv 5 (g ∘ w) x * deriv u x :=
    (hcomp_c 5 le_rfl).mul (continuous_deriv_of_cd5 hu5_cd)
  have hw5_sq := periodicL2Sq_five_le hw_per hw hw5
  have hu5_sq := periodicL2Sq_five_le hu_per hu5_cd hu5
  have hn3u := (periodicL2Norm_three_le hM₂ hE₅ hu_per hu5_cd (hu2 2 le_rfl) hu5_sq).1
  have hn4u := periodicL2Norm_four_le hM₂ hE₅ hu_per hu5_cd (hu2 2 le_rfl) hu5_sq
  have ⟨hn34, hn33⟩ := periodicL2Norm_three_four_mixed_le hM₂ hE₅ hw_per hu_per hw hu5_cd
    (hw2 2 le_rfl) (hu2 2 le_rfl) hw5_sq hu5_sq
  have hn43 : periodicL2Norm (iteratedDeriv 4 w) * periodicL2Norm (iteratedDeriv 3 u) ≤
      (1 + M₂) * (1 + Real.sqrt E₅) := by
    rw [mul_comm]
    exact (periodicL2Norm_three_four_mixed_le hM₂ hE₅ hu_per hw_per hu5_cd hw
      (hu2 2 le_rfl) (hw2 2 le_rfl) hu5_sq hw5_sq).1
  have hT0 := commFive_t0_le hB hM₂ hg hgb hw_per hu_per hw hu5_cd (hw2 2 le_rfl) hu5
  have hT1 := commFive_t1_le hB hM₂ hg hgb hw_per hw hu5_cd (hw2 2 le_rfl) hn4u hn34
  have hT2 := commFive_t2_le hB hM₂ hg hgb hw_per hw hu5_cd (hw2 2 le_rfl) hn3u hn33 hn43
  have hT3 := commFive_t3_le hB hM₂ hg hgb hw_per hu_per hw hu5_cd
    (hw2 2 le_rfl) (hu2 2 le_rfl) hn3u hn33 hn43
  have hT4 := commFive_t4_le hB hM₂ hE₅ hg hgb hw_per hu_per hw hu5_cd
    hw2 (hu2 2 le_rfl) hw5 hu5
  have hcomm_eq : (fun x ↦ iteratedDeriv 5 (fun y ↦ g (w y) * deriv u y) x -
      g (w x) * iteratedDeriv 6 u x) = fun x ↦
      5 * iteratedDeriv 1 (g ∘ w) x * iteratedDeriv 5 u x +
        10 * iteratedDeriv 2 (g ∘ w) x * iteratedDeriv 4 u x +
        10 * iteratedDeriv 3 (g ∘ w) x * iteratedDeriv 3 u x +
        5 * iteratedDeriv 4 (g ∘ w) x * iteratedDeriv 2 u x +
        iteratedDeriv 5 (g ∘ w) x * deriv u x := by
    ext x
    have hgw5 : ContDiff ℝ 5 (fun y ↦ g (w y)) := hg.comp hw
    rw [iteratedDeriv_mul_deriv_eq (k := 5) hgw5 hu x]
    have h52 : Nat.choose 5 2 = 10 := by decide
    have h53 : Nat.choose 5 3 = 10 := by decide
    have h54 : Nat.choose 5 4 = 5 := by decide
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h52, h53, h54,
      Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat]
    norm_num [iteratedDeriv_one]; rfl
  rw [hcomm_eq]
  exact (periodicL2Norm_add5_le hT0_c hT1_c hT2_c hT3_c hT4_c hT0 hT1 hT2 hT3 hT4).trans_eq
    (by ring)

/-- Tame `H⁵` commutator bound on `‖(g(w) u')⁽⁵⁾ - g(w) u⁽⁶⁾‖_{L²}`. -/
theorem iteratedDeriv_five_commutator_bound {g w u : ℝ → ℝ} {B M₂ : ℝ}
    (hB : 0 ≤ B) (hM₂ : 0 ≤ M₂) (hg : ContDiff ℝ 5 g)
    (hgb : ∀ r ≤ 5, ∀ y, |iteratedDeriv r g y| ≤ B)
    (hw_per : Function.Periodic w (2 * Real.pi)) (hu_per : Function.Periodic u (2 * Real.pi))
    (hw : ContDiff ℝ 5 w) (hu : ContDiff ℝ 6 u)
    (hw2 : ∀ k ≤ 2, periodicL2Sq (iteratedDeriv k w) ≤ M₂ ^ 2)
    (hu2 : ∀ k ≤ 2, periodicL2Sq (iteratedDeriv k u) ≤ M₂ ^ 2) :
    periodicL2Norm (fun x ↦ iteratedDeriv 5 (fun y ↦ g (w y) * deriv u y) x -
        g (w x) * iteratedDeriv 6 u x) ≤
      4116 * B * (1 + M₂) ^ 5 * (1 + Real.sqrt (periodicHmSq 5 w + periodicHmSq 5 u)) :=
  iteratedDeriv_five_commutator_bound_aux hB hM₂
    (add_nonneg (zero_le_periodicHmSq 5 w) (zero_le_periodicHmSq 5 u))
    hg hgb hw_per hu_per hw hu hw2 hu2
    (le_add_of_nonneg_right (zero_le_periodicHmSq 5 u))
    (le_add_of_nonneg_left (zero_le_periodicHmSq 5 w))

/-! ### 4. Tame `H⁵` Energy Inner-Product Estimate and Superlinear Corollary -/

/-- Tame `H⁵` energy inner-product estimate for `(symmF, symmG)`. -/
theorem symm_tame_h5_energy_inner_bound {α K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 1 ≤ t → ∀ {wSrc : ℝ → ℝ}, |wSrc t| ≤ t ^ (-α) →
      ∀ {M₂ : ℝ}, 0 ≤ M₂ → ∀ {w z : ℝ → ℝ},
        Function.Periodic w (2 * Real.pi) → Function.Periodic z (2 * Real.pi) →
        ContDiff ℝ 6 w → ContDiff ℝ 6 z →
        symmH2Sq w z ≤ M₂ ^ 2 →
        (∫ x in (0 : ℝ)..(2 * Real.pi),
            w x * symmF wSrc α K t w z x + z x * symmG wSrc α K t w z x) +
          (∫ x in (0 : ℝ)..(2 * Real.pi),
            iteratedDeriv 5 w x * iteratedDeriv 5 (symmF wSrc α K t w z) x +
            iteratedDeriv 5 z x * iteratedDeriv 5 (symmG wSrc α K t w z) x) ≤
          C * (1 + M₂) ^ 5 * (symmH5Sq w z + 1) := by
  have hKlt : K < 1 := by linarith
  obtain ⟨_, C₀, hC₀_pos, hbd⟩ := symmCoeff_smooth_and_iteratedDeriv_bounds_le_six hK₁.le
  have hA5 : ContDiff ℝ 5 (symmTransA K) := contDiff_symmTransA hKlt
  have hB5 : ContDiff ℝ 5 (symmCoupB K) := contDiff_symmCoupB hKlt
  have hD5 : ContDiff ℝ 5 symmDampNonlin := contDiff_symmDampNonlin (n := (5 : ℕ∞))
  have hRW5 : ContDiff ℝ 5 (symmReactW K) := contDiff_symmReactW hKlt (n := (5 : ℕ∞))
  have hRZ5 : ContDiff ℝ 5 (symmReactZ K) := contDiff_symmReactZ hKlt (n := (5 : ℕ∞))
  have hA1 : ContDiff ℝ 1 (symmTransA K) := hA5.of_le (by norm_num)
  have hB1 : ContDiff ℝ 1 (symmCoupB K) := hB5.of_le (by norm_num)
  have hD1 : ContDiff ℝ 1 symmDampNonlin := hD5.of_le (by norm_num)
  have hRW1 : ContDiff ℝ 1 (symmReactW K) := hRW5.of_le (by norm_num)
  have hRZ1 : ContDiff ℝ 1 (symmReactZ K) := hRZ5.of_le (by norm_num)
  refine ⟨36669 * C₀, by positivity, fun {t} ht {wSrc} hwSrc {M₂} hM₂ {w z}
      hw_per hz_per hw hz hH2 ↦ ?_⟩
  set E₅ : ℝ := symmH5Sq w z
  set S : ℝ := Real.sqrt E₅
  set R : ℝ := 1 + S
  set M : ℝ := 1 + M₂
  have hE₅ : 0 ≤ E₅ := symmH5Sq_nonneg w z
  have hE₅_eq : E₅ = periodicHmSq 5 w + periodicHmSq 5 z := symmH5Sq_apply w z
  have hS_sq : S ^ 2 = E₅ := Real.sq_sqrt hE₅
  have hR_sq : R ^ 2 ≤ 2 * (E₅ + 1) := by nlinarith [sq_nonneg (1 - S), hS_sq]
  have hM1 : 1 ≤ M := by linarith
  have hM15 : M ≤ M ^ 5 := self_le_pow_of_one_le hM1 (by norm_num : 1 ≤ 5)
  have hw5 : ContDiff ℝ 5 w := hw.of_le (by norm_num)
  have hz5 : ContDiff ℝ 5 z := hz.of_le (by norm_num)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hz1 : ContDiff ℝ 1 z := hz.of_le (by norm_num)
  have hdw_m2 : ∀ x, |deriv w x| ≤ 3 * M₂ :=
    abs_deriv_le_three_mul_m2 hM₂ hw_per hw5 (symmH2Sq_l2_le (k := 2) le_rfl |>.1.trans hH2)
  have hdg_w : ∀ {g : ℝ → ℝ}, ContDiff ℝ 1 g → (∀ y, |deriv g y| ≤ C₀) →
      ∀ x, |deriv (fun y ↦ g (w y)) x| ≤ 3 * C₀ * M₂ := fun {g} hg hdg x ↦ by
    have hdx := ((hg.differentiable_one (w x)).hasDerivAt.comp x
      (hw1.differentiable_one x).hasDerivAt).deriv
    rw [show deriv (fun y ↦ g (w y)) x = deriv g (w x) * deriv w x from hdx, abs_mul]
    exact (mul_le_mul (hdg (w x)) (hdw_m2 x) (abs_nonneg _) hC₀_pos.le).trans_eq (by ring)
  have hda := hdg_w hA1 fun y ↦ by simpa only [iteratedDeriv_one] using (hbd 1 (by norm_num) y).1
  have hdb := hdg_w hB1 fun y ↦ by simpa only [iteratedDeriv_one] using (hbd 1 (by norm_num) y).2.1
  have hw_hm5 : periodicHmSq 5 w ≤ E₅ := by
    rw [hE₅_eq]; exact le_add_of_nonneg_right (zero_le_periodicHmSq 5 z)
  have hz_hm5 : periodicHmSq 5 z ≤ E₅ := by
    rw [hE₅_eq]; exact le_add_of_nonneg_left (zero_le_periodicHmSq 5 w)
  have hnw0 : periodicL2Norm w ≤ S := by
    simpa only [iteratedDeriv_zero] using
      periodicL2Norm_deriv_le_of_hm5 (by norm_num : 0 ≤ 5) hw_per hw5 hw_hm5
  have hnz0 : periodicL2Norm z ≤ S := by
    simpa only [iteratedDeriv_zero] using
      periodicL2Norm_deriv_le_of_hm5 (by norm_num : 0 ≤ 5) hz_per hz5 hz_hm5
  have hsq0 : periodicL2Sq w + periodicL2Sq z ≤ E₅ := by
    rw [periodicL2Sq_apply, periodicL2Sq_apply, hE₅_eq]
    exact add_le_add (integral_sq_iteratedDeriv_le_periodicHmSq (k := 0) (by norm_num) hw_per hw5)
      (integral_sq_iteratedDeriv_le_periodicHmSq (k := 0) (by norm_num) hz_per hz5)
  have hcomp0 : ∀ {g : ℝ → ℝ}, ContDiff ℝ 1 g → g 0 = 0 → (∀ y, |deriv g y| ≤ C₀) →
      periodicL2Norm (iteratedDeriv 0 (g ∘ w)) ≤ C₀ * S := fun {g} hg hg0 hdg ↦ by
    rw [iteratedDeriv_zero]
    have hbd_pt : ∀ x, |(g ∘ w) x| ≤ C₀ * |w x| := fun x ↦ by
      simpa [hg0] using lipschitz_of_abs_deriv_le hg hdg (w x) 0
    have hBg_c : Continuous fun x ↦ C₀ * |w x| := continuous_const.mul hw1.continuous.abs
    have hle := periodicL2Norm_le_of_abs_le (hg.continuous.comp hw1.continuous) hBg_c hbd_pt
    rw [periodicL2Norm_const_mul, abs_of_pos hC₀_pos, periodicL2Norm_abs] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left hnw0 hC₀_pos.le)
  have hk0 : (∫ x in (0 : ℝ)..(2 * Real.pi),
      w x * symmF wSrc α K t w z x + z x * symmG wSrc α K t w z x) ≤
      6 * C₀ * M ^ 5 * (E₅ + 1) := by
    have h0z : periodicL2Norm (fun _ : ℝ ↦ (0 : ℝ)) ≤ 0 := by
      rw [periodicL2Norm_apply, periodicL2Sq_apply]; simp
    have hF0 : (fun x ↦ (iteratedDeriv 0 (fun y ↦ symmTransA K (w y) * deriv w y) x -
        symmTransA K (w x) * iteratedDeriv 1 w x) +
        (iteratedDeriv 0 (fun y ↦ symmCoupB K (w y) * deriv z y) x -
          symmCoupB K (w x) * iteratedDeriv 1 z x)) = fun _ ↦ 0 := by
      ext x; simp [iteratedDeriv_zero, iteratedDeriv_one]
    have hG0 : (fun x ↦ (iteratedDeriv 0 (fun y ↦ symmCoupB K (w y) * deriv w y) x -
        symmCoupB K (w x) * iteratedDeriv 1 w x) +
        (iteratedDeriv 0 (fun y ↦ symmTransA K (w y) * deriv z y) x -
          symmTransA K (w x) * iteratedDeriv 1 z x)) = fun _ ↦ 0 := by
      ext x; simp [iteratedDeriv_zero, iteratedDeriv_one]
    have hstep := symm_deriv_inner_le hα₀ hα₁ hK₀ hK₁ ht hwSrc 0 hw_per hz_per hw1 hz1
      (by positivity : 0 ≤ 3 * C₀ * M₂) hda hdb
      (hcomp0 hD1 symmDampNonlin_zero fun y ↦ by
        simpa only [iteratedDeriv_one] using (hbd 1 (by norm_num) y).2.2.1)
      (hcomp0 hRW1 (symmReactW_zero K) fun y ↦ by
        simpa only [iteratedDeriv_one] using (hbd 1 (by norm_num) y).2.2.2.1)
      (hcomp0 hRZ1 (symmReactZ_zero K) fun y ↦ by
        simpa only [iteratedDeriv_one] using (hbd 1 (by norm_num) y).2.2.2.2)
      (BF := 0) (BG := 0) (by rw [hF0]; exact h0z) (by rw [hG0]; exact h0z)
    simp only [iteratedDeriv_zero] at hstep
    have ht1 : 3 * C₀ * M₂ * (periodicL2Sq w + periodicL2Sq z) ≤ 3 * C₀ * M * E₅ := by
      have hm1 := mul_le_mul_of_nonneg_left hsq0 (by positivity : 0 ≤ 3 * C₀ * M₂)
      exact hm1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith : M₂ ≤ M) (by positivity)) hE₅)
    have ht2 : periodicL2Norm w * (C₀ * S + 0 + C₀ * S) ≤ 2 * C₀ * E₅ := by
      have hmul := mul_le_mul_of_nonneg_right hnw0 (by positivity : 0 ≤ C₀ * S + 0 + C₀ * S)
      calc periodicL2Norm w * (C₀ * S + 0 + C₀ * S) ≤ S * (2 * C₀ * S) := by linarith
        _ = 2 * C₀ * S ^ 2 := by ring
        _ = 2 * C₀ * E₅ := by rw [hS_sq]
    have ht3 : periodicL2Norm z * (0 + C₀ * S) ≤ C₀ * E₅ := by
      have hmul := mul_le_mul_of_nonneg_right hnz0 (by positivity : 0 ≤ 0 + C₀ * S)
      calc periodicL2Norm z * (0 + C₀ * S) ≤ S * (C₀ * S) := by linarith
        _ = C₀ * S ^ 2 := by ring
        _ = C₀ * E₅ := by rw [hS_sq]
    have hE5_le : 3 * C₀ * M * E₅ + 3 * C₀ * E₅ ≤ 6 * C₀ * M ^ 5 * (E₅ + 1) := by
      have h1 : 3 * C₀ * M * E₅ ≤ 3 * C₀ * M ^ 5 * (E₅ + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hM15 (by positivity)) (by linarith) hE₅
          (by positivity)
      have h2 : 3 * C₀ * E₅ ≤ 3 * C₀ * M ^ 5 * (E₅ + 1) := by
        have h15 : 1 ≤ M ^ 5 := hM1.trans hM15
        have hM' : 3 * C₀ ≤ 3 * C₀ * M ^ 5 := by nlinarith
        exact mul_le_mul hM' (by linarith) hE₅ (by positivity)
      linarith
    linarith
  have hw2_k : ∀ k ≤ 2, periodicL2Sq (iteratedDeriv k w) ≤ M₂ ^ 2 := fun k hk ↦
    (symmH2Sq_l2_le hk).1.trans hH2
  have hz2_k : ∀ k ≤ 2, periodicL2Sq (iteratedDeriv k z) ≤ M₂ ^ 2 := fun k hk ↦
    (symmH2Sq_l2_le hk).2.trans hH2
  have hcomm_c : ∀ {g u : ℝ → ℝ}, ContDiff ℝ 5 g → ContDiff ℝ 6 u →
      Continuous fun x ↦ iteratedDeriv 5 (fun y ↦ g (w y) * deriv u y) x -
        g (w x) * iteratedDeriv 6 u x := fun {g u} hg hu ↦ by
    have hdu5 : ContDiff ℝ 5 (deriv u) := by
      simpa only [iteratedDeriv_one, Nat.cast_ofNat] using
        contDiff_iteratedDeriv_of_add_le (m := 5) (k := 1) (le_refl 6) hu
    have hu6 : ContDiff ℝ 6 u := hu
    exact (((hg.comp hw5).mul hdu5).continuous_iteratedDeriv' 5).sub
      ((hg.continuous.comp hw5.continuous).mul (hu6.continuous_iteratedDeriv' 6))
  have hRw : 1 + Real.sqrt (periodicHmSq 5 w) ≤ R := by linarith [Real.sqrt_le_sqrt hw_hm5]
  have hBD5 : periodicL2Norm (iteratedDeriv 5 (symmDampNonlin ∘ w)) ≤ 622 * C₀ * M ^ 5 * R :=
    (iteratedDeriv_five_comp_bound hC₀_pos.le hM₂ hD5 (fun r hr y ↦ (hbd r (by omega) y).2.2.1)
      hw_per hw5 hw2_k).trans (mul_le_mul_of_nonneg_left hRw (by positivity))
  have hRW5' : periodicL2Norm (iteratedDeriv 5 (symmReactW K ∘ w)) ≤ 622 * C₀ * M ^ 5 * R :=
    (iteratedDeriv_five_comp_bound hC₀_pos.le hM₂ hRW5 (fun r hr y ↦ (hbd r (by omega) y).2.2.2.1)
      hw_per hw5 hw2_k).trans (mul_le_mul_of_nonneg_left hRw (by positivity))
  have hRZ5' : periodicL2Norm (iteratedDeriv 5 (symmReactZ K ∘ w)) ≤ 622 * C₀ * M ^ 5 * R :=
    (iteratedDeriv_five_comp_bound hC₀_pos.le hM₂ hRZ5 (fun r hr y ↦ (hbd r (by omega) y).2.2.2.2)
      hw_per hw5 hw2_k).trans (mul_le_mul_of_nonneg_left hRw (by positivity))
  have hAW5 := iteratedDeriv_five_commutator_bound_aux hC₀_pos.le hM₂ hE₅ hA5
    (fun r hr y ↦ (hbd r (by omega) y).1) hw_per hw_per hw5 hw hw2_k hw2_k hw_hm5 hw_hm5
  have hBZ5 := iteratedDeriv_five_commutator_bound_aux hC₀_pos.le hM₂ hE₅ hB5
    (fun r hr y ↦ (hbd r (by omega) y).2.1) hw_per hz_per hw5 hz hw2_k hz2_k hw_hm5 hz_hm5
  have hBW5 := iteratedDeriv_five_commutator_bound_aux hC₀_pos.le hM₂ hE₅ hB5
    (fun r hr y ↦ (hbd r (by omega) y).2.1) hw_per hw_per hw5 hw hw2_k hw2_k hw_hm5 hw_hm5
  have hAZ5 := iteratedDeriv_five_commutator_bound_aux hC₀_pos.le hM₂ hE₅ hA5
    (fun r hr y ↦ (hbd r (by omega) y).1) hw_per hz_per hw5 hz hw2_k hz2_k hw_hm5 hz_hm5
  have hBF5 : periodicL2Norm (fun x ↦
      (iteratedDeriv 5 (fun y ↦ symmTransA K (w y) * deriv w y) x -
        symmTransA K (w x) * iteratedDeriv 6 w x) +
      (iteratedDeriv 5 (fun y ↦ symmCoupB K (w y) * deriv z y) x -
        symmCoupB K (w x) * iteratedDeriv 6 z x)) ≤ 8232 * C₀ * M ^ 5 * R :=
    (periodicL2Norm_add_le (hcomm_c hA5 hw) (hcomm_c hB5 hz)).trans (by linarith)
  have hBG5 : periodicL2Norm (fun x ↦
      (iteratedDeriv 5 (fun y ↦ symmCoupB K (w y) * deriv w y) x -
        symmCoupB K (w x) * iteratedDeriv 6 w x) +
      (iteratedDeriv 5 (fun y ↦ symmTransA K (w y) * deriv z y) x -
        symmTransA K (w x) * iteratedDeriv 6 z x)) ≤ 8232 * C₀ * M ^ 5 * R :=
    (periodicL2Norm_add_le (hcomm_c hB5 hw) (hcomm_c hA5 hz)).trans (by linarith)
  have hk5_step := symm_deriv_inner_le hα₀ hα₁ hK₀ hK₁ ht hwSrc 5 hw_per hz_per hw hz
    (by positivity : 0 ≤ 3 * C₀ * M₂) hda hdb hBD5 hRW5' hRZ5' hBF5 hBG5
  have hnw5 : periodicL2Norm (iteratedDeriv 5 w) ≤ R :=
    (periodicL2Norm_deriv_le_of_hm5 le_rfl hw_per hw5 hw_hm5).trans (by linarith)
  have hnz5 : periodicL2Norm (iteratedDeriv 5 z) ≤ R :=
    (periodicL2Norm_deriv_le_of_hm5 le_rfl hz_per hz5 hz_hm5).trans (by linarith)
  have hsq5 : periodicL2Sq (iteratedDeriv 5 w) + periodicL2Sq (iteratedDeriv 5 z) ≤ E₅ := by
    rw [periodicL2Sq_apply, periodicL2Sq_apply, hE₅_eq]
    exact add_le_add (integral_sq_iteratedDeriv_le_periodicHmSq le_rfl hw_per hw5)
      (integral_sq_iteratedDeriv_le_periodicHmSq le_rfl hz_per hz5)
  have ht_tr : 3 * C₀ * M₂ * (periodicL2Sq (iteratedDeriv 5 w) +
      periodicL2Sq (iteratedDeriv 5 z)) ≤ 3 * C₀ * M ^ 5 * (E₅ + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hsq5 (by positivity : 0 ≤ 3 * C₀ * M₂)
    exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left ((by linarith : M₂ ≤ M).trans hM15)
      (by positivity)) (by linarith) hE₅ (by positivity))
  have ht_w5 : periodicL2Norm (iteratedDeriv 5 w) *
      (622 * C₀ * M ^ 5 * R + 8232 * C₀ * M ^ 5 * R + 622 * C₀ * M ^ 5 * R) ≤
      18952 * C₀ * M ^ 5 * (E₅ + 1) := by
    have h1 := mul_le_mul_of_nonneg_right hnw5
      (by positivity : 0 ≤ 622 * C₀ * M ^ 5 * R + 8232 * C₀ * M ^ 5 * R + 622 * C₀ * M ^ 5 * R)
    calc periodicL2Norm (iteratedDeriv 5 w) * _ ≤ R * (9476 * C₀ * M ^ 5 * R) := by linarith
      _ = 9476 * C₀ * M ^ 5 * R ^ 2 := by ring
      _ ≤ 9476 * C₀ * M ^ 5 * (2 * (E₅ + 1)) := mul_le_mul_of_nonneg_left hR_sq (by positivity)
      _ = 18952 * C₀ * M ^ 5 * (E₅ + 1) := by ring
  have ht_z5 : periodicL2Norm (iteratedDeriv 5 z) *
      (8232 * C₀ * M ^ 5 * R + 622 * C₀ * M ^ 5 * R) ≤
      17708 * C₀ * M ^ 5 * (E₅ + 1) := by
    have h1 := mul_le_mul_of_nonneg_right hnz5
      (by positivity : 0 ≤ 8232 * C₀ * M ^ 5 * R + 622 * C₀ * M ^ 5 * R)
    calc periodicL2Norm (iteratedDeriv 5 z) * _ ≤ R * (8854 * C₀ * M ^ 5 * R) := by linarith
      _ = 8854 * C₀ * M ^ 5 * R ^ 2 := by ring
      _ ≤ 8854 * C₀ * M ^ 5 * (2 * (E₅ + 1)) := mul_le_mul_of_nonneg_left hR_sq (by positivity)
      _ = 17708 * C₀ * M ^ 5 * (E₅ + 1) := by ring
  linarith

/-- Superlinear `H⁵` energy inner-product estimate without an a priori `H²` bound. -/
theorem symm_superlinear_h5_energy_inner_bound {α K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 1 ≤ t → ∀ {wSrc : ℝ → ℝ}, |wSrc t| ≤ t ^ (-α) →
      ∀ {w z : ℝ → ℝ},
        Function.Periodic w (2 * Real.pi) → Function.Periodic z (2 * Real.pi) →
        ContDiff ℝ 6 w → ContDiff ℝ 6 z →
        (∫ x in (0 : ℝ)..(2 * Real.pi),
            w x * symmF wSrc α K t w z x + z x * symmG wSrc α K t w z x) +
          (∫ x in (0 : ℝ)..(2 * Real.pi),
            iteratedDeriv 5 w x * iteratedDeriv 5 (symmF wSrc α K t w z) x +
            iteratedDeriv 5 z x * iteratedDeriv 5 (symmG wSrc α K t w z) x) ≤
          C * (symmH5Sq w z + 1) ^ 4 := by
  obtain ⟨C₀, hC₀_pos, htame⟩ := symm_tame_h5_energy_inner_bound hα₀ hα₁ hK₀ hK₁
  refine ⟨243 * C₀, by positivity, fun {t} ht {wSrc} hwSrc {w z} hw_per hz_per hw hz ↦ ?_⟩
  set E : ℝ := symmH5Sq w z
  have hE : 0 ≤ E := symmH5Sq_nonneg w z
  have hH2 : symmH2Sq w z ≤ Real.sqrt (3 * E) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact symmH2Sq_le_three_mul_symmH5Sq hw_per hz_per (hw.of_le (by norm_num))
      (hz.of_le (by norm_num))
  have hstep := htame ht hwSrc (Real.sqrt_nonneg _) hw_per hz_per hw hz hH2
  set S : ℝ := Real.sqrt (E + 1)
  have hS1 : 1 ≤ S := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hS2 : S ^ 2 = E + 1 := Real.sq_sqrt (by linarith)
  have h3E : Real.sqrt (3 * E) ≤ 2 * S := by
    calc Real.sqrt (3 * E) ≤ Real.sqrt (4 * (E + 1)) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt (2 ^ 2 * (E + 1)) := by norm_num
      _ = 2 * S := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h13E : 1 + Real.sqrt (3 * E) ≤ 3 * S := by linarith
  have hpow5 : (1 + Real.sqrt (3 * E)) ^ 5 ≤ 243 * (E + 1) ^ 3 := by
    have hp := pow_le_pow_left₀ (by positivity) h13E 5
    have hS56 : S ^ 5 ≤ S ^ 6 := pow_le_pow_of_one_le hS1 (by norm_num : 5 ≤ 6)
    calc (1 + Real.sqrt (3 * E)) ^ 5 ≤ (3 * S) ^ 5 := hp
      _ = 243 * S ^ 5 := by ring
      _ ≤ 243 * S ^ 6 := mul_le_mul_of_nonneg_left hS56 (by norm_num)
      _ = 243 * (S ^ 2) ^ 3 := by ring
      _ = 243 * (E + 1) ^ 3 := by rw [hS2]
  calc _ ≤ C₀ * (1 + Real.sqrt (3 * E)) ^ 5 * (E + 1) := hstep
    _ ≤ C₀ * (243 * (E + 1) ^ 3) * (E + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow5 hC₀_pos.le) (by linarith)
    _ = 243 * C₀ * (E + 1) ^ 4 := by ring

end Papers.arxiv_2405_03431
