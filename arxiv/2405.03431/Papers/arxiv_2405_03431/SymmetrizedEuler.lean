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
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2405_03431.FluidSystem
public import Papers.arxiv_2405_03431.RelativisticEuler
public import TauCeti.Analysis.SpecialFunctions.Artanh
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Hyperbolic Symmetrization and Globally Smooth Symmetrized Euler System

Formalizes `(w, z) = (artanh v, (√K / (1 + K)) L)` and inverse `(v, L) = (tanh w, ((1 + K)/√K) z)`
for the 1D `2π`-periodic relativistic Euler system of `arXiv:2405.03431v1`, with smooth cutoff
`symmCutoff`, globally smooth (`C^∞`) derivative-bounded coefficients, sharp vanishing bounds at
`w = 0`, and exact bidirectional equivalence with `IsParameterizedEulerSolutionOn`, proved
completely under standard Lean axioms. Main declarations: `symmVarW`, `symmVarZ`, `invSymmVarV`,
`invSymmVarL`, `artanh_half_lt_one`, `symmCutoff`, `symmTransA`, `symmCoupB`, `symmDampNonlin`,
`symmReactW`, `symmReactZ`, `symmVelRhsWith`, `symmDensRhsWith`, `IsSymmEulerSolutionOn`,
`symmCoeff_smooth_and_iteratedDeriv_bounds_le_six`,
`isParameterizedEulerSolutionOn_of_isSymmEulerSolutionOn`, and
`isSymmEulerSolutionOn_of_isParameterizedEulerSolutionOn`.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_03431

open scoped ContDiff

/-! ### 1. Hyperbolic Symmetrization Variables and Inverse Identities -/

/-- Symmetrized velocity coordinate `w = artanh v`. -/
def symmVarW (v : ℝ) : ℝ := Real.artanh v
theorem symmVarW_def : symmVarW = fun v ↦ Real.artanh v := by rfl
@[simp, grind =] theorem symmVarW_apply (v : ℝ) : symmVarW v = Real.artanh v := by rfl

/-- Symmetrized logarithmic density coordinate `z = (√K / (1 + K)) L`. -/
def symmVarZ (K L : ℝ) : ℝ := (Real.sqrt K / (1 + K)) * L
theorem symmVarZ_def : symmVarZ = fun K L ↦ (Real.sqrt K / (1 + K)) * L := by rfl
@[simp, grind =] theorem symmVarZ_apply (K L : ℝ) :
    symmVarZ K L = (Real.sqrt K / (1 + K)) * L := by rfl

/-- Inverse velocity coordinate `v = tanh w`. -/
def invSymmVarV (w : ℝ) : ℝ := Real.tanh w
theorem invSymmVarV_def : invSymmVarV = fun w ↦ Real.tanh w := by rfl
@[simp, grind =] theorem invSymmVarV_apply (w : ℝ) : invSymmVarV w = Real.tanh w := by rfl

/-- Inverse logarithmic density coordinate `L = ((1 + K) / √K) z`. -/
def invSymmVarL (K z : ℝ) : ℝ := ((1 + K) / Real.sqrt K) * z
theorem invSymmVarL_def : invSymmVarL = fun K z ↦ ((1 + K) / Real.sqrt K) * z := by rfl
@[simp, grind =] theorem invSymmVarL_apply (K z : ℝ) :
    invSymmVarL K z = ((1 + K) / Real.sqrt K) * z := by rfl

theorem symmVarW_invSymmVarV (w : ℝ) : symmVarW (invSymmVarV w) = w := Real.artanh_tanh w
theorem invSymmVarV_symmVarW {v : ℝ} (hv : |v| < 1) : invSymmVarV (symmVarW v) = v :=
  Real.tanh_artanh (abs_lt.mp hv)
theorem symmVarZ_invSymmVarL {K : ℝ} (hK : 0 < K) (z : ℝ) :
    symmVarZ K (invSymmVarL K z) = z := by
  have := (Real.sqrt_pos.mpr hK).ne'; have : 1 + K ≠ 0 := by linarith
  rw [symmVarZ_apply, invSymmVarL_apply]; field_simp
theorem invSymmVarL_symmVarZ {K : ℝ} (hK : 0 < K) (L : ℝ) :
    invSymmVarL K (symmVarZ K L) = L := by
  have := (Real.sqrt_pos.mpr hK).ne'; have : 1 + K ≠ 0 := by linarith
  rw [invSymmVarL_apply, symmVarZ_apply]; field_simp

theorem abs_tanh_lt_one (w : ℝ) : |Real.tanh w| < 1 :=
  abs_lt.mpr ⟨Real.neg_one_lt_tanh w, Real.tanh_lt_one w⟩
theorem abs_invSymmVarV_lt_one (w : ℝ) : |invSymmVarV w| < 1 := abs_tanh_lt_one w

theorem one_sub_mul_sq_tanh_ge {K : ℝ} (hK : 0 ≤ K) (w : ℝ) :
    1 - K ≤ 1 - K * Real.tanh w ^ 2 := by
  have ht := abs_lt.mp (abs_tanh_lt_one w)
  nlinarith [mul_le_of_le_one_right hK (show Real.tanh w ^ 2 ≤ 1 by nlinarith)]
theorem one_sub_mul_sq_tanh_pos {K : ℝ} (hK : K ≤ 1) (w : ℝ) :
    0 < 1 - K * Real.tanh w ^ 2 := by
  have ht := abs_lt.mp (abs_tanh_lt_one w)
  have h1 : Real.tanh w ^ 2 < 1 := by nlinarith
  nlinarith [sq_nonneg (Real.tanh w)]

theorem artanh_half_lt_one : Real.artanh (1 / 2) < 1 := by
  linarith [Real.artanh_le_self_div_one_sub_sq (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
theorem abs_artanh_le_one_of_abs_le_half {v : ℝ} (hv : |v| ≤ 1 / 2) : |Real.artanh v| ≤ 1 := by
  rw [← Real.artanh_abs]
  exact (Real.artanh_le_artanh (by linarith [abs_nonneg v]) (by norm_num) hv).trans
    artanh_half_lt_one.le
theorem abs_symmVarW_le_one_of_abs_le_half {v : ℝ} (hv : |v| ≤ 1 / 2) : |symmVarW v| ≤ 1 :=
  abs_artanh_le_one_of_abs_le_half hv

theorem abs_tanh_le_abs (w : ℝ) : |Real.tanh w| ≤ |w| := by
  rcases le_or_gt 0 w with hw | hw
  · rw [abs_of_nonneg (Real.tanh_nonneg hw), abs_of_nonneg hw]; exact Real.tanh_le_self hw
  · rw [abs_of_neg (Real.tanh_neg_iff.mpr hw), abs_of_neg hw, ← Real.tanh_neg]
    exact Real.tanh_le_self (neg_nonneg.mpr hw.le)
theorem abs_tanh_le_half_of_abs_le_half {w : ℝ} (hw : |w| ≤ 1 / 2) : |Real.tanh w| ≤ 1 / 2 :=
  (abs_tanh_le_abs w).trans hw
theorem abs_invSymmVarV_le_half_of_abs_le_half {w : ℝ} (hw : |w| ≤ 1 / 2) :
    |invSymmVarV w| ≤ 1 / 2 := abs_tanh_le_half_of_abs_le_half hw

theorem hasDerivAt_invSymmVarV (w : ℝ) : HasDerivAt invSymmVarV (1 - Real.tanh w ^ 2) w := by
  rw [invSymmVarV_def, Real.one_sub_tanh_sq]; exact Real.hasDerivAt_tanh w
theorem hasDerivAt_symmVarW {v : ℝ} (hv : |v| < 1) : HasDerivAt symmVarW (1 - v ^ 2)⁻¹ v := by
  rw [symmVarW_def]; exact Real.hasDerivAt_artanh (abs_lt.mp hv)

/-! ### 2. Smooth Compactly Supported Cutoff `symmCutoff` -/

/-- Smooth cutoff `1 - Real.smoothTransition (w² - 1)` equal to `1` on `[-1, 1]` and `0` outside
`(-3/2, 3/2)`. -/
def symmCutoff (w : ℝ) : ℝ := 1 - Real.smoothTransition (w ^ 2 - 1)
theorem symmCutoff_def : symmCutoff = fun w ↦ 1 - Real.smoothTransition (w ^ 2 - 1) := by rfl
@[simp, grind =] theorem symmCutoff_apply (w : ℝ) :
    symmCutoff w = 1 - Real.smoothTransition (w ^ 2 - 1) := by rfl

theorem symmCutoff_eq_one_of_abs_le_one {w : ℝ} (hw : |w| ≤ 1) : symmCutoff w = 1 := by
  have := abs_le.mp hw
  rw [symmCutoff_apply, Real.smoothTransition.zero_of_nonpos (by nlinarith), sub_zero]
theorem symmCutoff_zero : symmCutoff 0 = 1 := symmCutoff_eq_one_of_abs_le_one (by norm_num)
theorem symmCutoff_eq_zero_of_three_halves_le_abs {w : ℝ} (hw : 3 / 2 ≤ |w|) :
    symmCutoff w = 0 := by
  have h1 : (3 / 2 : ℝ) ^ 2 ≤ |w| ^ 2 := by nlinarith
  rw [sq_abs] at h1
  rw [symmCutoff_apply, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem symmCutoff_nonneg (w : ℝ) : 0 ≤ symmCutoff w := by
  rw [symmCutoff_apply]; linarith [Real.smoothTransition.le_one (w ^ 2 - 1)]
theorem symmCutoff_le_one (w : ℝ) : symmCutoff w ≤ 1 := by
  rw [symmCutoff_apply]; linarith [Real.smoothTransition.nonneg (w ^ 2 - 1)]
theorem support_symmCutoff_subset :
    Function.support symmCutoff ⊆ Set.Icc (-(3 / 2 : ℝ)) (3 / 2) := fun _ hw ↦
  abs_le.mp <| not_lt.mp fun h ↦ hw (symmCutoff_eq_zero_of_three_halves_le_abs h.le)
theorem hasCompactSupport_symmCutoff : HasCompactSupport symmCutoff :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc support_symmCutoff_subset
theorem contDiff_symmCutoff {n : ℕ∞} : ContDiff ℝ n symmCutoff :=
  contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const))

private lemma exists_bound_iteratedDeriv_of_vanish_outside {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hzero : ∀ w : ℝ, 3 / 2 ≤ |w| → f w = 0) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, |iteratedDeriv k f w| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hf.continuous_iteratedDeriv k (by simp)).continuousOn (s := Set.Icc (-(2 : ℝ)) 2))
  refine ⟨max C 0, le_max_right C 0, fun w ↦ ?_⟩
  by_cases hw : w ∈ Set.Icc (-(2 : ℝ)) 2
  · exact (Real.norm_eq_abs _ ▸ hC w hw).trans (le_max_left C 0)
  · have hEq : Set.EqOn f (fun _ ↦ (0 : ℝ)) {x : ℝ | (3 / 2 : ℝ) < |x|} :=
      fun x hx ↦ hzero x (le_of_lt hx)
    have hwS : w ∈ {x : ℝ | (3 / 2 : ℝ) < |x|} :=
      lt_trans (by norm_num) (lt_of_not_ge fun h ↦ hw (abs_le.mp h))
    rw [(hEq.iteratedDeriv_of_isOpen (isOpen_lt continuous_const continuous_abs) k hwS).trans
      iteratedDeriv_const, ite_self, abs_zero]
    exact le_max_right C 0

theorem exists_bound_iteratedDeriv_symmCutoff (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, |iteratedDeriv k symmCutoff w| ≤ C :=
  exists_bound_iteratedDeriv_of_vanish_outside contDiff_symmCutoff
    (fun _ hw ↦ symmCutoff_eq_zero_of_three_halves_le_abs hw) k

/-! ### 3. Symmetrized Euler Coefficients, Equations, and Solution Predicate -/

/-- Symmetrized diagonal transport coefficient `A(w) = ((1 - K) / (1 - K tanh² w)) tanh w`. -/
def symmTransA (K w : ℝ) : ℝ := ((1 - K) / (1 - K * Real.tanh w ^ 2)) * Real.tanh w
theorem symmTransA_def :
    symmTransA = fun K w ↦ ((1 - K) / (1 - K * Real.tanh w ^ 2)) * Real.tanh w := by rfl
@[simp, grind =] theorem symmTransA_apply (K w : ℝ) :
    symmTransA K w = ((1 - K) / (1 - K * Real.tanh w ^ 2)) * Real.tanh w := by rfl

/-- Symmetrized off-diagonal acoustic coupling `B(w) = √K (1 - tanh² w) / (1 - K tanh² w)`. -/
def symmCoupB (K w : ℝ) : ℝ := Real.sqrt K * (1 - Real.tanh w ^ 2) / (1 - K * Real.tanh w ^ 2)
theorem symmCoupB_def : symmCoupB =
    fun K w ↦ Real.sqrt K * (1 - Real.tanh w ^ 2) / (1 - K * Real.tanh w ^ 2) := by rfl
@[simp, grind =] theorem symmCoupB_apply (K w : ℝ) :
    symmCoupB K w = Real.sqrt K * (1 - Real.tanh w ^ 2) / (1 - K * Real.tanh w ^ 2) := by rfl

/-- Symmetrized cubic damping nonlinearity `(sinh w cosh w - w) symmCutoff w`. -/
def symmDampNonlin (w : ℝ) : ℝ := (Real.sinh w * Real.cosh w - w) * symmCutoff w
theorem symmDampNonlin_def :
    symmDampNonlin = fun w ↦ (Real.sinh w * Real.cosh w - w) * symmCutoff w := by rfl
@[simp, grind =] theorem symmDampNonlin_apply (w : ℝ) :
    symmDampNonlin w = (Real.sinh w * Real.cosh w - w) * symmCutoff w := by rfl

/-- Symmetrized velocity reaction `(tanh³ w cosh² w / (1 - K tanh² w)) symmCutoff w`. -/
def symmReactW (K w : ℝ) : ℝ :=
  (Real.tanh w ^ 3 * Real.cosh w ^ 2 / (1 - K * Real.tanh w ^ 2)) * symmCutoff w
theorem symmReactW_def : symmReactW = fun K w ↦
    (Real.tanh w ^ 3 * Real.cosh w ^ 2 / (1 - K * Real.tanh w ^ 2)) * symmCutoff w := by rfl
@[simp, grind =] theorem symmReactW_apply (K w : ℝ) : symmReactW K w =
    (Real.tanh w ^ 3 * Real.cosh w ^ 2 / (1 - K * Real.tanh w ^ 2)) * symmCutoff w := by rfl

/-- Symmetrized density reaction `(tanh² w / (1 - K tanh² w)) symmCutoff w`. -/
def symmReactZ (K w : ℝ) : ℝ := (Real.tanh w ^ 2 / (1 - K * Real.tanh w ^ 2)) * symmCutoff w
theorem symmReactZ_def :
    symmReactZ = fun K w ↦ (Real.tanh w ^ 2 / (1 - K * Real.tanh w ^ 2)) * symmCutoff w := by rfl
@[simp, grind =] theorem symmReactZ_apply (K w : ℝ) :
    symmReactZ K w = (Real.tanh w ^ 2 / (1 - K * Real.tanh w ^ 2)) * symmCutoff w := by rfl

/-- Symmetrized velocity right-hand side parameterized by reaction weight `wSrc`. -/
def symmVelRhsWith (wSrc : ℝ → ℝ) (α K t w dw dz : ℝ) : ℝ :=
  -(α * (1 - 3 * K) / t) * (w + symmDampNonlin w) -
    t ^ (-α) * (symmTransA K w * dw + symmCoupB K w * dz) +
    α * (1 - K) * (1 - 3 * K) * wSrc t * symmReactW K w
theorem symmVelRhsWith_def : symmVelRhsWith = fun wSrc α K t w dw dz ↦
    -(α * (1 - 3 * K) / t) * (w + symmDampNonlin w) -
      t ^ (-α) * (symmTransA K w * dw + symmCoupB K w * dz) +
      α * (1 - K) * (1 - 3 * K) * wSrc t * symmReactW K w := by rfl
@[simp, grind =] theorem symmVelRhsWith_apply (wSrc : ℝ → ℝ) (α K t w dw dz : ℝ) :
    symmVelRhsWith wSrc α K t w dw dz = -(α * (1 - 3 * K) / t) * (w + symmDampNonlin w) -
      t ^ (-α) * (symmTransA K w * dw + symmCoupB K w * dz) +
      α * (1 - K) * (1 - 3 * K) * wSrc t * symmReactW K w := by rfl

/-- Symmetrized density right-hand side parameterized by reaction weight `wSrc`. -/
def symmDensRhsWith (wSrc : ℝ → ℝ) (α K t w dw dz : ℝ) : ℝ :=
  -(t ^ (-α)) * (symmCoupB K w * dw + symmTransA K w * dz) +
    α * Real.sqrt K * (1 - 3 * K) * wSrc t * symmReactZ K w
theorem symmDensRhsWith_def : symmDensRhsWith = fun wSrc α K t w dw dz ↦
    -(t ^ (-α)) * (symmCoupB K w * dw + symmTransA K w * dz) +
      α * Real.sqrt K * (1 - 3 * K) * wSrc t * symmReactZ K w := by rfl
@[simp, grind =] theorem symmDensRhsWith_apply (wSrc : ℝ → ℝ) (α K t w dw dz : ℝ) :
    symmDensRhsWith wSrc α K t w dw dz = -(t ^ (-α)) *
      (symmCoupB K w * dw + symmTransA K w * dz) +
      α * Real.sqrt K * (1 - 3 * K) * wSrc t * symmReactZ K w := by rfl

/-- Classical `2π`-periodic solution of the globally defined symmetrized Euler PDE on `S`. -/
def IsSymmEulerSolutionOn (wSrc : ℝ → ℝ) (α K : ℝ) (S : Set ℝ) (w z : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ S, Function.Periodic (w t) (2 * Real.pi) ∧ Function.Periodic (z t) (2 * Real.pi)) ∧
    (∀ t ∈ S, ∀ x : ℝ, HasDerivWithinAt (fun s ↦ w s x)
        (symmVelRhsWith wSrc α K t (w t x) (deriv (w t) x) (deriv (z t) x)) S t ∧
      HasDerivWithinAt (fun s ↦ z s x)
        (symmDensRhsWith wSrc α K t (w t x) (deriv (w t) x) (deriv (z t) x)) S t)
theorem isSymmEulerSolutionOn_def : IsSymmEulerSolutionOn = fun wSrc α K S w z ↦
    (∀ t ∈ S, Function.Periodic (w t) (2 * Real.pi) ∧ Function.Periodic (z t) (2 * Real.pi)) ∧
    (∀ t ∈ S, ∀ x : ℝ, HasDerivWithinAt (fun s ↦ w s x)
        (symmVelRhsWith wSrc α K t (w t x) (deriv (w t) x) (deriv (z t) x)) S t ∧
      HasDerivWithinAt (fun s ↦ z s x)
        (symmDensRhsWith wSrc α K t (w t x) (deriv (w t) x) (deriv (z t) x)) S t) := by rfl
@[simp, grind =] theorem isSymmEulerSolutionOn_iff (wSrc : ℝ → ℝ) (α K : ℝ) (S : Set ℝ)
    (w z : ℝ → ℝ → ℝ) : IsSymmEulerSolutionOn wSrc α K S w z ↔
    (∀ t ∈ S, Function.Periodic (w t) (2 * Real.pi) ∧ Function.Periodic (z t) (2 * Real.pi)) ∧
    (∀ t ∈ S, ∀ x : ℝ, HasDerivWithinAt (fun s ↦ w s x)
        (symmVelRhsWith wSrc α K t (w t x) (deriv (w t) x) (deriv (z t) x)) S t ∧
      HasDerivWithinAt (fun s ↦ z s x)
        (symmDensRhsWith wSrc α K t (w t x) (deriv (w t) x) (deriv (z t) x)) S t) := by rfl

theorem symmTransA_zero (K : ℝ) : symmTransA K 0 = 0 := by simp [symmTransA_apply]
theorem symmCoupB_zero (K : ℝ) : symmCoupB K 0 = Real.sqrt K := by simp [symmCoupB_apply]
theorem symmDampNonlin_zero : symmDampNonlin 0 = 0 := by simp [symmDampNonlin_apply]
theorem symmReactW_zero (K : ℝ) : symmReactW K 0 = 0 := by simp [symmReactW_apply]
theorem symmReactZ_zero (K : ℝ) : symmReactZ K 0 = 0 := by simp [symmReactZ_apply]

/-- Non-vacuity witness: quiet equilibria `(0, z₀)` solve `IsSymmEulerSolutionOn`. -/
theorem isSymmEulerSolutionOn_quiet (wSrc : ℝ → ℝ) (α K z₀ : ℝ) (S : Set ℝ) :
    IsSymmEulerSolutionOn wSrc α K S (fun _ _ ↦ 0) (fun _ _ ↦ z₀) := by
  refine ⟨fun _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, fun t _ x ↦ ?_⟩
  rw [deriv_const, deriv_const]
  exact ⟨(hasDerivWithinAt_const t S 0).congr_deriv (by simp [symmVelRhsWith_apply]),
    (hasDerivWithinAt_const t S z₀).congr_deriv (by simp [symmDensRhsWith_apply])⟩

theorem hasCompactSupport_symmDampNonlin : HasCompactSupport symmDampNonlin :=
  symmDampNonlin_def ▸ hasCompactSupport_symmCutoff.mul_left
theorem hasCompactSupport_symmReactW (K : ℝ) : HasCompactSupport (symmReactW K) :=
  symmReactW_def ▸ hasCompactSupport_symmCutoff.mul_left
theorem hasCompactSupport_symmReactZ (K : ℝ) : HasCompactSupport (symmReactZ K) :=
  symmReactZ_def ▸ hasCompactSupport_symmCutoff.mul_left

/-! ### 4. Global Smoothness and Uniform `iteratedDeriv` Bounds -/

theorem contDiff_symmTransA {K : ℝ} (hK : K < 1) {n : WithTop ℕ∞} : ContDiff ℝ n (symmTransA K) :=
  symmTransA_def ▸ (contDiff_const.div (contDiff_const.sub (contDiff_const.mul
    (Real.contDiff_tanh.pow 2))) fun w ↦ (one_sub_mul_sq_tanh_pos hK.le w).ne').mul
      Real.contDiff_tanh

theorem contDiff_symmCoupB {K : ℝ} (hK : K < 1) {n : WithTop ℕ∞} : ContDiff ℝ n (symmCoupB K) :=
  symmCoupB_def ▸ (contDiff_const.mul (contDiff_const.sub (Real.contDiff_tanh.pow 2))).div
    (contDiff_const.sub (contDiff_const.mul (Real.contDiff_tanh.pow 2)))
    fun w ↦ (one_sub_mul_sq_tanh_pos hK.le w).ne'

theorem contDiff_symmDampNonlin {n : ℕ∞} : ContDiff ℝ n symmDampNonlin := symmDampNonlin_def ▸
  ((Real.contDiff_sinh.mul Real.contDiff_cosh).sub contDiff_id).mul contDiff_symmCutoff

theorem contDiff_symmReactW {K : ℝ} (hK : K < 1) {n : ℕ∞} : ContDiff ℝ n (symmReactW K) :=
  symmReactW_def ▸ (((Real.contDiff_tanh.pow 3).mul (Real.contDiff_cosh.pow 2)).div
    (contDiff_const.sub (contDiff_const.mul (Real.contDiff_tanh.pow 2)))
    fun w ↦ (one_sub_mul_sq_tanh_pos hK.le w).ne').mul contDiff_symmCutoff

theorem contDiff_symmReactZ {K : ℝ} (hK : K < 1) {n : ℕ∞} : ContDiff ℝ n (symmReactZ K) :=
  symmReactZ_def ▸ ((Real.contDiff_tanh.pow 2).div
    (contDiff_const.sub (contDiff_const.mul (Real.contDiff_tanh.pow 2)))
    fun w ↦ (one_sub_mul_sq_tanh_pos hK.le w).ne').mul contDiff_symmCutoff

private noncomputable def tanhDiffStep (h : ℝ → ℝ) (u : ℝ) : ℝ := deriv h u * (1 - u ^ 2)

private lemma contDiffOn_tanhDiffStep {U : Set ℝ} (hU : IsOpen U) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ ∞ h U) : ContDiffOn ℝ ∞ (tanhDiffStep h) U :=
  ((contDiffOn_infty_iff_deriv_of_isOpen hU).mp hh).2.mul
    (contDiffOn_const.sub (contDiffOn_id.pow 2))

private lemma iteratedDeriv_comp_tanh_eq {U : Set ℝ} (hU : IsOpen U)
    (htanh_mem : ∀ w : ℝ, Real.tanh w ∈ U) :
    ∀ (k : ℕ) (h : ℝ → ℝ), ContDiffOn ℝ ∞ h U →
      ∀ w : ℝ, iteratedDeriv k (fun x ↦ h (Real.tanh x)) w = (tanhDiffStep^[k] h) (Real.tanh w)
  | 0, _, _, _ => by simp
  | k + 1, h, hh, w => by
    have hd : deriv (fun x ↦ h (Real.tanh x)) = fun x ↦ tanhDiffStep h (Real.tanh x) := by
      ext x
      have hdiff : DifferentiableAt ℝ h (Real.tanh x) :=
        ((hh.contDiffAt (hU.mem_nhds (htanh_mem x))).differentiableAt (by simp))
      exact (hdiff.hasDerivAt.comp x ((Real.one_sub_tanh_sq x ▸ Real.hasDerivAt_tanh x) :
        HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x)).deriv
    rw [iteratedDeriv_succ', hd, Function.iterate_succ_apply]
    exact iteratedDeriv_comp_tanh_eq hU htanh_mem k (tanhDiffStep h)
      (contDiffOn_tanhDiffStep hU hh) w

private lemma exists_bound_iteratedDeriv_comp_tanh {K : ℝ} (hK : K < 1) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g {u : ℝ | K * u ^ 2 < 1}) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, |iteratedDeriv k (fun x ↦ g (Real.tanh x)) w| ≤ C := by
  set U : Set ℝ := {u : ℝ | K * u ^ 2 < 1}
  have hU : IsOpen U := isOpen_lt (continuous_const.mul (continuous_id.pow 2)) continuous_const
  have hIcc_sub : Set.Icc (-1 : ℝ) 1 ⊆ U := fun u ⟨h1, h2⟩ ↦ by
    have hu_sq : u ^ 2 ≤ 1 := by nlinarith
    rcases le_or_gt 0 K with hK0 | hK0
    · change K * u ^ 2 < 1; linarith [mul_le_of_le_one_right hK0 hu_sq]
    · change K * u ^ 2 < 1; linarith [mul_nonpos_of_nonpos_of_nonneg hK0.le (sq_nonneg u)]
  have htanh_Icc : ∀ w : ℝ, Real.tanh w ∈ Set.Icc (-1 : ℝ) 1 := fun w ↦
    ⟨(Real.neg_one_lt_tanh w).le, (Real.tanh_lt_one w).le⟩
  have hstep_cd : ∀ m : ℕ, ContDiffOn ℝ ∞ (tanhDiffStep^[m] g) U := fun m ↦ by
    induction m with
    | zero => simpa using hg
    | succ m ih => rw [Function.iterate_succ_apply']; exact contDiffOn_tanhDiffStep hU ih
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hstep_cd k).continuousOn.mono hIcc_sub)
  refine ⟨max C 0, le_max_right C 0, fun w ↦ ?_⟩
  rw [iteratedDeriv_comp_tanh_eq hU (fun x ↦ hIcc_sub (htanh_Icc x)) k g hg w]
  exact (Real.norm_eq_abs _ ▸ hC (Real.tanh w) (htanh_Icc w)).trans (le_max_left C 0)

theorem exists_bound_iteratedDeriv_symmTransA {K : ℝ} (hK : K < 1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, |iteratedDeriv k (symmTransA K) w| ≤ C := by
  have hg : ContDiffOn ℝ ∞ (fun u ↦ ((1 - K) / (1 - K * u ^ 2)) * u) {u : ℝ | K * u ^ 2 < 1} :=
    (contDiffOn_const.div (contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_id.pow 2)))
      fun _ (hu : K * _ ^ 2 < 1) ↦ sub_ne_zero.mpr (ne_of_gt hu)).mul contDiffOn_id
  simpa only [symmTransA_def] using exists_bound_iteratedDeriv_comp_tanh hK hg k

theorem exists_bound_iteratedDeriv_symmCoupB {K : ℝ} (hK : K < 1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, |iteratedDeriv k (symmCoupB K) w| ≤ C := by
  have hg : ContDiffOn ℝ ∞ (fun u ↦ Real.sqrt K * (1 - u ^ 2) / (1 - K * u ^ 2))
      {u : ℝ | K * u ^ 2 < 1} :=
    (contDiffOn_const.mul (contDiffOn_const.sub (contDiffOn_id.pow 2))).div
      (contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_id.pow 2)))
      fun _ (hu : K * _ ^ 2 < 1) ↦ sub_ne_zero.mpr (ne_of_gt hu)
  simpa only [symmCoupB_def] using exists_bound_iteratedDeriv_comp_tanh hK hg k

theorem exists_bound_iteratedDeriv_symmDampNonlin (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, |iteratedDeriv k symmDampNonlin w| ≤ C :=
  exists_bound_iteratedDeriv_of_vanish_outside contDiff_symmDampNonlin (fun _ hw ↦ by
    rw [symmDampNonlin_apply, symmCutoff_eq_zero_of_three_halves_le_abs hw, mul_zero]) k
theorem exists_bound_iteratedDeriv_symmReactW {K : ℝ} (hK : K < 1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, |iteratedDeriv k (symmReactW K) w| ≤ C :=
  exists_bound_iteratedDeriv_of_vanish_outside (contDiff_symmReactW hK) (fun _ hw ↦ by
    rw [symmReactW_apply, symmCutoff_eq_zero_of_three_halves_le_abs hw, mul_zero]) k
theorem exists_bound_iteratedDeriv_symmReactZ {K : ℝ} (hK : K < 1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, |iteratedDeriv k (symmReactZ K) w| ≤ C :=
  exists_bound_iteratedDeriv_of_vanish_outside (contDiff_symmReactZ hK) (fun _ hw ↦ by
    rw [symmReactZ_apply, symmCutoff_eq_zero_of_three_halves_le_abs hw, mul_zero]) k

private lemma exists_uniform_bound_le_of_pointwise {g : ℕ → ℝ → ℝ}
    (h : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, |g k w| ≤ C) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ≤ m, ∀ w : ℝ, |g k w| ≤ C := by
  induction m with
  | zero =>
    obtain ⟨C, _, hC⟩ := h 0
    exact ⟨max C 1, by positivity, fun k hk w ↦
      (Nat.le_zero.mp hk ▸ hC w).trans (le_max_left C 1)⟩
  | succ m ih =>
    obtain ⟨C₁, hC₁, hm⟩ := ih; obtain ⟨C₂, _, hC₂⟩ := h (m + 1)
    refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun k hk w ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hk) with hlt | rfl
    · exact (hm k (Nat.lt_succ_iff.mp hlt) w).trans (le_max_left _ _)
    · exact (hC₂ w).trans (le_max_right _ _)

/-- Combined `C^∞` smoothness and uniform `iteratedDeriv k` bounds (`k ≤ 6`) across all five
symmetrized Euler coefficients whenever `K ≤ 1 / 3`. -/
theorem symmCoeff_smooth_and_iteratedDeriv_bounds_le_six {K : ℝ} (hK₁ : K ≤ 1 / 3) :
    (ContDiff ℝ ∞ (symmTransA K) ∧ ContDiff ℝ ∞ (symmCoupB K) ∧
      ContDiff ℝ ∞ symmDampNonlin ∧ ContDiff ℝ ∞ (symmReactW K) ∧
      ContDiff ℝ ∞ (symmReactZ K)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ k ≤ 6, ∀ w : ℝ,
        |iteratedDeriv k (symmTransA K) w| ≤ C ∧ |iteratedDeriv k (symmCoupB K) w| ≤ C ∧
        |iteratedDeriv k symmDampNonlin w| ≤ C ∧ |iteratedDeriv k (symmReactW K) w| ≤ C ∧
        |iteratedDeriv k (symmReactZ K) w| ≤ C := by
  have hKlt : K < 1 := by linarith
  refine ⟨⟨contDiff_symmTransA hKlt, contDiff_symmCoupB hKlt, contDiff_symmDampNonlin,
    contDiff_symmReactW hKlt, contDiff_symmReactZ hKlt⟩, ?_⟩
  let ub (g : ℕ → ℝ → ℝ) (h : ∀ k, ∃ C, 0 ≤ C ∧ ∀ w, |g k w| ≤ C) :=
    exists_uniform_bound_le_of_pointwise h 6
  obtain ⟨C₁, h1p, h1⟩ := ub _ (exists_bound_iteratedDeriv_symmTransA hKlt)
  obtain ⟨C₂, _, h2⟩ := ub _ (exists_bound_iteratedDeriv_symmCoupB hKlt)
  obtain ⟨C₃, _, h3⟩ := ub _ exists_bound_iteratedDeriv_symmDampNonlin
  obtain ⟨C₄, _, h4⟩ := ub _ (exists_bound_iteratedDeriv_symmReactW hKlt)
  obtain ⟨C₅, _, h5⟩ := ub _ (exists_bound_iteratedDeriv_symmReactZ hKlt)
  set C : ℝ := max C₁ (max C₂ (max C₃ (max C₄ C₅)))
  have hle : C₁ ≤ C ∧ C₂ ≤ C ∧ C₃ ≤ C ∧ C₄ ≤ C ∧ C₅ ≤ C := by simp [C, le_max_iff]
  exact ⟨C, lt_of_lt_of_le h1p hle.1, fun k hk w ↦ ⟨(h1 k hk w).trans hle.1,
    (h2 k hk w).trans hle.2.1, (h3 k hk w).trans hle.2.2.1, (h4 k hk w).trans hle.2.2.2.1,
    (h5 k hk w).trans hle.2.2.2.2⟩⟩

theorem symmCoeff_bounds_of_isDeceleratedFluidParam {α K : ℝ}
    (hparam : IsDeceleratedFluidParam α K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ≤ 6, ∀ w : ℝ,
      |iteratedDeriv k (symmTransA K) w| ≤ C ∧ |iteratedDeriv k (symmCoupB K) w| ≤ C ∧
      |iteratedDeriv k symmDampNonlin w| ≤ C ∧ |iteratedDeriv k (symmReactW K) w| ≤ C ∧
      |iteratedDeriv k (symmReactZ K) w| ≤ C :=
  (symmCoeff_smooth_and_iteratedDeriv_bounds_le_six
    ((isDeceleratedFluidParam_iff α K).mp hparam).2.2.2).2

/-! ### 5. Global Pointwise Order-of-Vanishing Bounds -/

private lemma tanh_sq_le_sq (w : ℝ) : Real.tanh w ^ 2 ≤ w ^ 2 := by
  have := abs_tanh_le_abs w
  nlinarith [abs_nonneg (Real.tanh w), abs_nonneg w, sq_abs (Real.tanh w), sq_abs w]

theorem abs_symmTransA_le_abs {K : ℝ} (hK₀ : 0 ≤ K) (hK₁ : K < 1) (w : ℝ) :
    |symmTransA K w| ≤ |w| := by
  have h1mK : 0 < 1 - K := sub_pos.mpr hK₁
  have hden_ge := one_sub_mul_sq_tanh_ge hK₀ w
  have hden_pos : 0 < 1 - K * Real.tanh w ^ 2 := lt_of_lt_of_le h1mK hden_ge
  rw [symmTransA_apply, abs_mul, abs_of_pos (div_pos h1mK hden_pos)]
  exact (mul_le_mul_of_nonneg_right ((div_le_one hden_pos).mpr hden_ge) (abs_nonneg _)).trans
    (by simpa using abs_tanh_le_abs w)

theorem abs_symmTransA_le {K : ℝ} (hK₀ : 0 ≤ K) (hK₁ : K < 1) (w : ℝ) :
    |symmTransA K w| ≤ (1 / (1 - K)) * |w| :=
  (abs_symmTransA_le_abs hK₀ hK₁ w).trans
    (le_mul_of_one_le_left (abs_nonneg w) ((one_le_div (sub_pos.mpr hK₁)).mpr (by linarith)))

theorem abs_symmCoupB_sub_sqrt_le_sq {K : ℝ} (hK₀ : 0 ≤ K) (hK₁ : K < 1) (w : ℝ) :
    |symmCoupB K w - Real.sqrt K| ≤ w ^ 2 := by
  have h1mK : 0 < 1 - K := sub_pos.mpr hK₁
  have hden_ge := one_sub_mul_sq_tanh_ge hK₀ w
  have hden_pos : 0 < 1 - K * Real.tanh w ^ 2 := lt_of_lt_of_le h1mK hden_ge
  have hdiff : symmCoupB K w - Real.sqrt K =
      -(Real.sqrt K * ((1 - K) / (1 - K * Real.tanh w ^ 2)) * Real.tanh w ^ 2) := by
    rw [symmCoupB_apply, div_sub' hden_pos.ne']
    rw [show Real.sqrt K * (1 - Real.tanh w ^ 2) - (1 - K * Real.tanh w ^ 2) * Real.sqrt K =
      -(Real.sqrt K * (1 - K) * Real.tanh w ^ 2) by ring]; ring
  rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
  have h1 : Real.sqrt K * ((1 - K) / (1 - K * Real.tanh w ^ 2)) ≤ 1 := by
    have := mul_le_mul (Real.sqrt_le_one.mpr hK₁.le) ((div_le_one hden_pos).mpr hden_ge)
      (by positivity) zero_le_one; linarith
  exact (mul_le_mul h1 (tanh_sq_le_sq w) (sq_nonneg _) zero_le_one).trans (by rw [one_mul])

theorem abs_symmCoupB_sub_sqrt_le {K : ℝ} (hK₀ : 0 ≤ K) (hK₁ : K < 1) (w : ℝ) :
    |symmCoupB K w - Real.sqrt K| ≤ (2 / (1 - K)) * w ^ 2 :=
  (abs_symmCoupB_sub_sqrt_le_sq hK₀ hK₁ w).trans
    (le_mul_of_one_le_left (sq_nonneg w) ((one_le_div (sub_pos.mpr hK₁)).mpr (by linarith)))

theorem abs_symmDampNonlin_le (w : ℝ) : |symmDampNonlin w| ≤ 18 * |w| ^ 3 := by
  rcases le_or_gt (3 / 2 : ℝ) |w| with hw_hi | hw_lo
  · rw [symmDampNonlin_apply, symmCutoff_eq_zero_of_three_halves_le_abs hw_hi, mul_zero, abs_zero]
    positivity
  · let g : ℝ → ℝ := fun x ↦ Real.sinh x * Real.cosh x - x
    have hg_nn : ∀ x : ℝ, 0 ≤ x → x < 3 / 2 → |g x| ≤ 18 * x ^ 3 := fun x hx0 hx_lt ↦ by
      rcases eq_or_lt_of_le hx0 with rfl | hx_pos
      · simp [g]
      · have hg_d : ∀ y : ℝ, HasDerivAt g (2 * Real.sinh y ^ 2) y := fun y ↦
          (((Real.hasDerivAt_sinh y).mul (Real.hasDerivAt_cosh y)).sub
            (hasDerivAt_id y)).congr_deriv (by linarith [Real.cosh_sq_sub_sinh_sq y])
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun y ↦ 2 * Real.sinh y ^ 2)
          hx_pos (fun y _ ↦ (hg_d y).continuousAt.continuousWithinAt) fun y _ ↦ hg_d y
        have hexp : Real.exp (c ^ 2 / 6) ≤ 3 :=
          (Real.exp_le_exp.mpr (by nlinarith [hc.1, hc.2])).trans
            (Real.exp_one_lt_d9.le.trans (by norm_num))
        have hsin_le : Real.sinh c ≤ 3 * x := (Real.sinh_le_mul_exp_sq_div_six hc.1.le).trans
          ((mul_le_mul hc.2.le hexp (Real.exp_nonneg _) hx0).trans_eq (mul_comm _ _))
        have hsin_nn : 0 ≤ Real.sinh c := Real.sinh_nonneg_iff.mpr hc.1.le
        have hsin_sq : Real.sinh c ^ 2 ≤ 9 * x ^ 2 := by nlinarith
        have heq : g x = 2 * Real.sinh c ^ 2 * x := by
          have := hslope.symm
          simp only [g, Real.sinh_zero, Real.cosh_zero, mul_one, sub_zero] at this
          rw [div_eq_iff hx_pos.ne'] at this; linarith
        rw [heq, abs_of_nonneg (by positivity)]; nlinarith
    have hg_bd : |g w| ≤ 18 * |w| ^ 3 := by
      rcases le_or_gt 0 w with hw0 | hw0
      · simpa [abs_of_nonneg hw0] using hg_nn w hw0 (by rwa [abs_of_nonneg hw0] at hw_lo)
      · have hodd : g w = -g (-w) := by simp [g, Real.sinh_neg, Real.cosh_neg]; ring
        rw [hodd, abs_neg, abs_of_neg hw0]
        exact hg_nn (-w) (neg_nonneg.mpr hw0.le) (by rwa [abs_of_neg hw0] at hw_lo)
    rw [symmDampNonlin_apply, abs_mul, abs_of_nonneg (symmCutoff_nonneg w)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (symmCutoff_le_one w)).trans
      (by simpa [g] using hg_bd)

theorem exists_bound_symmDampNonlin :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, |symmDampNonlin w| ≤ C * |w| ^ 3 :=
  ⟨18, by norm_num, abs_symmDampNonlin_le⟩

theorem abs_symmReactW_le {K : ℝ} (hK₀ : 0 ≤ K) (hK₁ : K < 1) (w : ℝ) :
    |symmReactW K w| ≤ (27 / (1 - K)) * |w| ^ 3 := by
  have h1mK : 0 < 1 - K := sub_pos.mpr hK₁
  rcases le_or_gt (3 / 2 : ℝ) |w| with hw_hi | hw_lo
  · rw [symmReactW_apply, symmCutoff_eq_zero_of_three_halves_le_abs hw_hi, mul_zero, abs_zero]
    positivity
  · have hden_ge := one_sub_mul_sq_tanh_ge hK₀ w
    have hden_pos : 0 < 1 - K * Real.tanh w ^ 2 := lt_of_lt_of_le h1mK hden_ge
    have hcosh_sq : Real.cosh w ^ 2 ≤ 27 := by
      have hsq : w ^ 2 / 2 ≤ 3 / 2 := by have := sq_abs w; nlinarith [abs_nonneg w]
      have hexp3 : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hexp3_le : Real.exp 3 ≤ 27 := by
        rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact (pow_le_pow_left₀ (Real.exp_pos 1).le
          (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ))) 3).trans_eq (by norm_num)
      have hle := (Real.cosh_le_exp_half_sq w).trans (Real.exp_le_exp.mpr hsq)
      nlinarith [Real.cosh_pos w, hle, hexp3, hexp3_le]
    have htanh3 : |Real.tanh w ^ 3| ≤ |w| ^ 3 :=
      (abs_pow (Real.tanh w) 3).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (abs_tanh_le_abs w) 3
    rw [symmReactW_apply, abs_mul, abs_of_nonneg (symmCutoff_nonneg w), abs_div,
      abs_of_pos hden_pos, abs_mul, abs_of_nonneg (sq_nonneg (Real.cosh w))]
    refine (mul_le_of_le_one_right (by positivity) (symmCutoff_le_one w)).trans ?_
    have hnum : |Real.tanh w ^ 3| * Real.cosh w ^ 2 ≤ 27 * |w| ^ 3 :=
      (mul_le_mul htanh3 hcosh_sq (sq_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl)
    exact (div_le_div₀ (by positivity) hnum h1mK hden_ge).trans_eq (by ring)

theorem exists_bound_symmReactW {K : ℝ} (hK₀ : 0 ≤ K) (hK₁ : K < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, |symmReactW K w| ≤ C * |w| ^ 3 :=
  ⟨27 / (1 - K), div_pos (by norm_num) (sub_pos.mpr hK₁), abs_symmReactW_le hK₀ hK₁⟩

theorem abs_symmReactZ_le {K : ℝ} (hK₀ : 0 ≤ K) (hK₁ : K < 1) (w : ℝ) :
    |symmReactZ K w| ≤ (1 / (1 - K)) * w ^ 2 := by
  have h1mK : 0 < 1 - K := sub_pos.mpr hK₁
  have hden_ge := one_sub_mul_sq_tanh_ge hK₀ w
  have hden_pos : 0 < 1 - K * Real.tanh w ^ 2 := lt_of_lt_of_le h1mK hden_ge
  rw [symmReactZ_apply, abs_mul, abs_of_nonneg (symmCutoff_nonneg w), abs_div,
    abs_of_nonneg (sq_nonneg (Real.tanh w)), abs_of_pos hden_pos]
  exact (mul_le_of_le_one_right (by positivity) (symmCutoff_le_one w)).trans
    ((div_le_div₀ (sq_nonneg w) (tanh_sq_le_sq w) h1mK hden_ge).trans_eq (by ring))

theorem exists_bound_symmReactZ {K : ℝ} (hK₀ : 0 ≤ K) (hK₁ : K < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, |symmReactZ K w| ≤ C * w ^ 2 :=
  ⟨1 / (1 - K), div_pos one_pos (sub_pos.mpr hK₁), abs_symmReactZ_le hK₀ hK₁⟩

/-! ### 6. Exact Bidirectional Equivalence with `IsParameterizedEulerSolutionOn` -/

private lemma one_sub_tanh_sq_mul_symmVelRhsWith {wSrc : ℝ → ℝ} {α K t w dw dz : ℝ}
    (hK₀ : 0 ≤ K) (hK₁ : K ≤ 1) (hw : |w| ≤ 1) :
    (1 - Real.tanh w ^ 2) * symmVelRhsWith wSrc α K t w dw dz =
      eulerVelRhsWith wSrc α K t (Real.tanh w) ((1 - Real.tanh w ^ 2) * dw)
        (((1 + K) / Real.sqrt K) * dz) := by
  have hcosh_ne : Real.cosh w ≠ 0 := (Real.cosh_pos w).ne'
  have h1mt : 1 - Real.tanh w ^ 2 = 1 / Real.cosh w ^ 2 := Real.one_sub_tanh_sq w
  have ht1 : (1 - Real.tanh w ^ 2) * (Real.sinh w * Real.cosh w) = Real.tanh w := by
    rw [h1mt, Real.tanh_eq_sinh_div_cosh]; field_simp [hcosh_ne]
  have ht2 : (1 - Real.tanh w ^ 2) * (Real.tanh w ^ 3 * Real.cosh w ^ 2 /
      (1 - K * Real.tanh w ^ 2)) = Real.tanh w ^ 3 / (1 - K * Real.tanh w ^ 2) := by
    rw [h1mt]; field_simp [hcosh_ne]
  have hcoup : (1 - Real.tanh w ^ 2) * (symmCoupB K w * dz) =
      (K / (1 + K)) * ((1 - Real.tanh w ^ 2) ^ 2 / (1 - K * Real.tanh w ^ 2)) *
        (((1 + K) / Real.sqrt K) * dz) := by
    by_cases hKzero : K = 0
    · subst hKzero; simp [symmCoupB_apply]
    · have := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hK₀ (Ne.symm hKzero))
      have : 1 + K ≠ 0 := by linarith
      have := (one_sub_mul_sq_tanh_pos hK₁ w).ne'
      rw [symmCoupB_apply, show K / (1 + K) = Real.sqrt K * Real.sqrt K / (1 + K) by
        rw [Real.mul_self_sqrt hK₀]]
      field_simp
  rw [symmVelRhsWith_apply, eulerVelRhsWith_apply, symmDampNonlin_apply, symmReactW_apply,
    symmCutoff_eq_one_of_abs_le_one hw, mul_one, mul_one,
    show w + (Real.sinh w * Real.cosh w - w) = Real.sinh w * Real.cosh w by ring]
  have h1 : (1 - Real.tanh w ^ 2) * (-(α * (1 - 3 * K) / t) * (Real.sinh w * Real.cosh w)) =
      -(α * (1 - 3 * K) / t) * Real.tanh w := by rw [mul_left_comm, ht1]
  have h2 : (1 - Real.tanh w ^ 2) * (t ^ (-α) * symmTransA K w * dw) =
      t ^ (-α) * ((1 - K) / (1 - K * Real.tanh w ^ 2)) * Real.tanh w *
        ((1 - Real.tanh w ^ 2) * dw) := by rw [symmTransA_apply]; ring
  have h4 : (1 - Real.tanh w ^ 2) * (α * (1 - K) * (1 - 3 * K) * wSrc t *
        (Real.tanh w ^ 3 * Real.cosh w ^ 2 / (1 - K * Real.tanh w ^ 2))) =
      α * (1 - K) * (1 - 3 * K) * (wSrc t / (1 - K * Real.tanh w ^ 2)) * Real.tanh w ^ 3 := by
    rw [mul_left_comm, ht2]; ring
  linear_combination h1 - h2 - t ^ (-α) * hcoup + h4

private lemma sqrt_div_one_add_mul_eulerLogRhoRhsWith {wSrc : ℝ → ℝ} {α K t w dw dL : ℝ}
    (hK₀ : 0 ≤ K) (hK₁ : K ≤ 1) (hw : |w| ≤ 1) :
    (Real.sqrt K / (1 + K)) * eulerLogRhoRhsWith wSrc α K t (Real.tanh w)
        ((1 - Real.tanh w ^ 2) * dw) dL =
      symmDensRhsWith wSrc α K t w dw ((Real.sqrt K / (1 + K)) * dL) := by
  have := (one_sub_mul_sq_tanh_pos hK₁ w).ne'; have : 1 + K ≠ 0 := by linarith
  rw [eulerLogRhoRhsWith_apply, symmDensRhsWith_apply, symmCoupB_apply, symmTransA_apply,
    symmReactZ_apply, symmCutoff_eq_one_of_abs_le_one hw, mul_one]
  field_simp; ring

/-- Forward PDE equivalence: any classical solution `(w, z)` of `IsSymmEulerSolutionOn` with
`|w t x| ≤ 1` maps via `(v, L) = (tanh w, ((1 + K) / √K) z)` to `IsParameterizedEulerSolutionOn`.
-/
theorem isParameterizedEulerSolutionOn_of_isSymmEulerSolutionOn
    {wSrc : ℝ → ℝ} {α K : ℝ} (hK₀ : 0 < K) (hK₁ : K < 1) {S : Set ℝ}
    {w z : ℝ → ℝ → ℝ} (hsol : IsSymmEulerSolutionOn wSrc α K S w z)
    (hw_bd : ∀ t ∈ S, ∀ x : ℝ, |w t x| ≤ 1) (hw_diff : ∀ t ∈ S, Differentiable ℝ (w t)) :
    IsParameterizedEulerSolutionOn wSrc α K S
      (fun t x ↦ Real.tanh (w t x)) (fun t x ↦ invSymmVarL K (z t x)) := by
  rcases (isSymmEulerSolutionOn_iff _ _ _ _ _ _).mp hsol with ⟨hper, heq⟩
  refine (isParameterizedEulerSolutionOn_iff _ _ _ _ _ _).mpr
    ⟨fun t ht ↦ ⟨fun x ↦ by simp [(hper t ht).1 x],
      fun x ↦ by simp [invSymmVarL_apply, (hper t ht).2 x]⟩,
    fun t _ x ↦ abs_tanh_lt_one (w t x), fun t ht x ↦ ?_⟩
  rcases heq t ht x with ⟨hwt, hzt⟩
  have hdv : deriv (fun y ↦ Real.tanh (w t y)) x = (1 - Real.tanh (w t x) ^ 2) * deriv (w t) x :=
    (((Real.one_sub_tanh_sq (w t x) ▸ Real.hasDerivAt_tanh (w t x)) :
      HasDerivAt Real.tanh (1 - Real.tanh (w t x) ^ 2) (w t x)).comp x
      (hw_diff t ht x).hasDerivAt).deriv
  have hdL : deriv (fun y ↦ invSymmVarL K (z t y)) x =
      ((1 + K) / Real.sqrt K) * deriv (z t) x := by
    simpa only [invSymmVarL_apply] using deriv_const_mul_field ((1 + K) / Real.sqrt K) (v := z t)
  have hvt_raw := ((Real.one_sub_tanh_sq (w t x) ▸ Real.hasDerivAt_tanh (w t x)) :
    HasDerivAt Real.tanh (1 - Real.tanh (w t x) ^ 2) (w t x)).comp_hasDerivWithinAt t hwt
  refine ⟨hvt_raw.congr_deriv ?_, (hzt.const_mul ((1 + K) / Real.sqrt K)).congr_deriv ?_⟩
  · rw [hdv, hdL]; exact one_sub_tanh_sq_mul_symmVelRhsWith hK₀.le hK₁.le (hw_bd t ht x)
  · have := (Real.sqrt_pos.mpr hK₀).ne'; have : 1 + K ≠ 0 := by linarith
    have hdens := sqrt_div_one_add_mul_eulerLogRhoRhsWith (wSrc := wSrc) (α := α) (t := t)
      (dw := deriv (w t) x) (dL := ((1 + K) / Real.sqrt K) * deriv (z t) x)
      hK₀.le hK₁.le (hw_bd t ht x)
    rw [show (Real.sqrt K / (1 + K)) * (((1 + K) / Real.sqrt K) * deriv (z t) x) =
        deriv (z t) x by field_simp] at hdens
    rw [hdv, hdL, ← hdens]; field_simp

/-- Backward PDE equivalence under `|Real.artanh (v t x)| ≤ 1`. -/
theorem isSymmEulerSolutionOn_of_isParameterizedEulerSolutionOn_of_abs_artanh_le_one
    {wSrc : ℝ → ℝ} {α K : ℝ} (hK₀ : 0 ≤ K) (hK₁ : K ≤ 1) {S : Set ℝ}
    {v L : ℝ → ℝ → ℝ} (hsol : IsParameterizedEulerSolutionOn wSrc α K S v L)
    (hv_bd : ∀ t ∈ S, ∀ x : ℝ, |Real.artanh (v t x)| ≤ 1)
    (hv_diff : ∀ t ∈ S, Differentiable ℝ (v t)) :
    IsSymmEulerSolutionOn wSrc α K S
      (fun t x ↦ Real.artanh (v t x)) (fun t x ↦ symmVarZ K (L t x)) := by
  rcases (isParameterizedEulerSolutionOn_iff _ _ _ _ _ _).mp hsol with ⟨hper, hsub, heq⟩
  refine (isSymmEulerSolutionOn_iff _ _ _ _ _ _).mpr
    ⟨fun t ht ↦ ⟨fun x ↦ by simp [(hper t ht).1 x],
      fun x ↦ by simp [symmVarZ_apply, (hper t ht).2 x]⟩, fun t ht x ↦ ?_⟩
  rcases heq t ht x with ⟨hvt, hLt⟩
  have hv_mem : v t x ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp (hsub t ht x)
  have h1mv_pos : 0 < 1 - v t x ^ 2 := by nlinarith [hv_mem.1, hv_mem.2]
  have hdw : deriv (fun y ↦ Real.artanh (v t y)) x = (1 - v t x ^ 2)⁻¹ * deriv (v t) x :=
    ((Real.hasDerivAt_artanh hv_mem).comp x (hv_diff t ht x).hasDerivAt).deriv
  have hdz : deriv (fun y ↦ symmVarZ K (L t y)) x = (Real.sqrt K / (1 + K)) * deriv (L t) x := by
    simpa only [symmVarZ_apply] using deriv_const_mul_field (Real.sqrt K / (1 + K)) (v := L t)
  have hwt_raw := (Real.hasDerivAt_artanh hv_mem).comp_hasDerivWithinAt t hvt
  set w := Real.artanh (v t x)
  have htv : Real.tanh w = v t x := Real.tanh_artanh hv_mem
  have hdv_eq : deriv (v t) x = (1 - Real.tanh w ^ 2) * deriv (fun y ↦ Real.artanh (v t y)) x :=
    by rw [htv, hdw]; field_simp [h1mv_pos.ne']
  refine ⟨hwt_raw.congr_deriv ?_, (hLt.const_mul (Real.sqrt K / (1 + K))).congr_deriv ?_⟩
  · have h0 := one_sub_tanh_sq_mul_symmVelRhsWith (wSrc := wSrc) (α := α) (t := t)
      (dw := deriv (fun y ↦ Real.artanh (v t y)) x)
      (dz := deriv (fun y ↦ symmVarZ K (L t y)) x) hK₀ hK₁ (hv_bd t ht x)
    have hrhs : (1 - Real.tanh w ^ 2) * symmVelRhsWith wSrc α K t w
        (deriv (fun y ↦ Real.artanh (v t y)) x) (deriv (fun y ↦ symmVarZ K (L t y)) x) =
        eulerVelRhsWith wSrc α K t (v t x) (deriv (v t) x) (deriv (L t) x) := by
      by_cases hKzero : K = 0
      · subst hKzero; rw [h0, ← hdv_eq, htv]; simp [eulerVelRhsWith_apply]
      · have := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hK₀ (Ne.symm hKzero))
        have : 1 + K ≠ 0 := by linarith
        rw [h0, ← hdv_eq, htv, hdz, show ((1 + K) / Real.sqrt K) *
          ((Real.sqrt K / (1 + K)) * deriv (L t) x) = deriv (L t) x by field_simp]
    rw [← hrhs, htv, ← mul_assoc, inv_mul_cancel₀ h1mv_pos.ne', one_mul]
  · have hdens := sqrt_div_one_add_mul_eulerLogRhoRhsWith (wSrc := wSrc) (α := α) (t := t)
      (dw := deriv (fun y ↦ Real.artanh (v t y)) x) (dL := deriv (L t) x) hK₀ hK₁ (hv_bd t ht x)
    rwa [← hdv_eq, htv, ← hdz] at hdens

/-- Backward PDE equivalence: any classical solution `(v, L)` of `IsParameterizedEulerSolutionOn`
with `|v t x| ≤ 1 / 2` satisfies `|Real.artanh (v t x)| ≤ 1` and maps via
`(w, z) = (artanh v, (√K / (1 + K)) L)` to `IsSymmEulerSolutionOn`. -/
theorem isSymmEulerSolutionOn_of_isParameterizedEulerSolutionOn
    {wSrc : ℝ → ℝ} {α K : ℝ} (hK₀ : 0 ≤ K) (hK₁ : K ≤ 1) {S : Set ℝ}
    {v L : ℝ → ℝ → ℝ} (hsol : IsParameterizedEulerSolutionOn wSrc α K S v L)
    (hv_bd : ∀ t ∈ S, ∀ x : ℝ, |v t x| ≤ 1 / 2) (hv_diff : ∀ t ∈ S, Differentiable ℝ (v t)) :
    IsSymmEulerSolutionOn wSrc α K S
      (fun t x ↦ Real.artanh (v t x)) (fun t x ↦ symmVarZ K (L t x)) :=
  isSymmEulerSolutionOn_of_isParameterizedEulerSolutionOn_of_abs_artanh_le_one
    hK₀ hK₁ hsol (fun t ht x ↦ abs_artanh_le_one_of_abs_le_half (hv_bd t ht x)) hv_diff

end Papers.arxiv_2405_03431
