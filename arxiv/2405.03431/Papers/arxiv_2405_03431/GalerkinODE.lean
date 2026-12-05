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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2405_03431.PeriodicFourier
public import Papers.arxiv_2405_03431.RelativisticEuler
public import Papers.arxiv_2405_03431.SymmetrizedEstimates
public import Papers.arxiv_2405_03431.SymmetrizedEuler
public import Papers.arxiv_2405_03431.SymmetrizedH2Bounds
public import Papers.arxiv_2405_03431.SymmetrizedTameH5
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Dimensional Galerkin ODE Theory for the Symmetrized Cosmological Euler System

Constructs the truncated Fourier–Galerkin ODE system for `(symmF, symmG)` on
`EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1))`, proves global existence
for the radially cut-off Galerkin ODE via Picard–Lindelöf, establishes exact `H²` and `H⁵`
energy-differentiation identities, and removes the cutoff via quartic Riccati and Grönwall
differential inequalities under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_03431

open MeasureTheory Set Filter
open scoped ContDiff NNReal

/-! ### 1. Scalar Differential Inequalities on Closed Intervals -/

/-- Homogeneous Grönwall inequality for functions differentiable within `Icc a b`. -/
theorem gronwall_hasDerivWithinAt_Icc {a b K : ℝ} {E E' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt E (E' t) (Icc a b) t)
    (hbound : ∀ t ∈ Icc a b, E' t ≤ K * E t) :
    ∀ t ∈ Icc a b, E t ≤ E a * Real.exp (K * (t - a)) := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  let g : ℝ → ℝ := fun s ↦ E s * Real.exp (-(K * (s - a)))
  let g' : ℝ → ℝ := fun s ↦ (E' s - K * E s) * Real.exp (-(K * (s - a)))
  have hg_d : ∀ s ∈ Icc a b, HasDerivWithinAt g (g' s) (Icc a b) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun r ↦ -(K * (r - a))) (-K) s := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id s).sub_const a).const_mul K).fun_neg
    have he : HasDerivWithinAt (fun r ↦ Real.exp (-(K * (r - a))))
        ((-K) * Real.exp (-(K * (s - a)))) (Icc a b) s := by
      simpa only [mul_comm] using h1.exp.hasDerivWithinAt
    exact ((hderiv s hs).mul he).congr_deriv (by dsimp [g']; ring)
  have hg_anti : AntitoneOn g (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun s hs ↦ (hg_d s hs).continuousWithinAt)
      (fun s hs ↦ (hg_d s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hbound s (interior_subset hs)))
        (Real.exp_nonneg _))
  have hle := hg_anti ⟨le_rfl, hab⟩ ht ht.1
  dsimp only [g] at hle
  rw [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (K * (t - a)))
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul

/-- Affine Grönwall inequality for functions differentiable within `Icc a b`. -/
theorem gronwall_affine_hasDerivWithinAt_Icc {a b K ε : ℝ} {E E' : ℝ → ℝ} (hK : 0 < K)
    (hε : 0 ≤ ε) (hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt E (E' t) (Icc a b) t)
    (hbound : ∀ t ∈ Icc a b, E' t ≤ K * E t + ε) :
    ∀ t ∈ Icc a b, E t ≤ (E a + ε / K) * Real.exp (K * (t - a)) := by
  have hshift := gronwall_hasDerivWithinAt_Icc (a := a) (b := b) (K := K)
    (E := fun s ↦ E s + ε / K) (E' := E')
    (fun s hs ↦ by simpa using (hderiv s hs).add_const (ε / K))
    (fun s hs ↦ by
      have hmul : K * (E s + ε / K) = K * E s + ε := by field_simp [hK.ne']
      linarith [hbound s hs])
  intro t ht
  have h := hshift t ht
  have hnonneg : 0 ≤ ε / K := div_nonneg hε hK.le
  linarith

/-- Quartic Riccati comparison `E' ≤ C E⁴` on `Icc a b` yielding `E t ≤ 2 M`. -/
theorem riccati_quartic_hasDerivWithinAt_Icc {a b C M : ℝ} {E E' : ℝ → ℝ} (hC : 0 < C)
    (hM : 1 ≤ M) (hEa : E a ≤ M) (hE1 : ∀ t ∈ Icc a b, 1 ≤ E t)
    (hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt E (E' t) (Icc a b) t)
    (hbound : ∀ t ∈ Icc a b, E' t ≤ C * E t ^ 4) (hstep : 3 * C * (b - a) * M ^ 3 ≤ 7 / 8) :
    ∀ t ∈ Icc a b, E t ≤ 2 * M := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let g : ℝ → ℝ := fun s ↦ -((E s ^ 3)⁻¹) - 3 * C * (s - a)
  let g' : ℝ → ℝ := fun s ↦ 3 * E' s / E s ^ 4 - 3 * C
  have hg_d : ∀ s ∈ Icc a b, HasDerivWithinAt g (g' s) (Icc a b) s := fun s hs ↦ by
    have hEs : 0 < E s := lt_of_lt_of_le zero_lt_one (hE1 s hs)
    have hpow : HasDerivWithinAt (fun r ↦ E r ^ 3) (3 * E s ^ 2 * E' s) (Icc a b) s := by
      simpa using (hderiv s hs).fun_pow 3
    have hinv := (hpow.inv (pow_ne_zero 3 hEs.ne')).neg
    have hlin : HasDerivWithinAt (fun r ↦ 3 * C * (r - a)) (3 * C) (Icc a b) s := by
      simpa [mul_one] using (((hasDerivWithinAt_id s (Icc a b)).sub_const a).const_mul (3 * C))
    refine (hinv.sub hlin).congr_deriv ?_
    dsimp only [g']; have hne := hEs.ne'; field_simp
  have hg_anti : AntitoneOn g (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun s hs ↦ (hg_d s hs).continuousWithinAt)
      (fun s hs ↦ (hg_d s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ by
        have hEs : 0 < E s := lt_of_lt_of_le zero_lt_one (hE1 s (interior_subset hs))
        have hE4 : 0 < E s ^ 4 := pow_pos hEs 4
        dsimp only [g']; rw [sub_nonpos, div_le_iff₀ hE4]
        linarith [hbound s (interior_subset hs)])
  have hle := hg_anti ⟨le_rfl, hab⟩ ht ht.1
  dsimp only [g] at hle
  rw [sub_self, mul_zero, sub_zero] at hle
  have hEa_pos : 0 < E a := lt_of_lt_of_le zero_lt_one (hE1 a ⟨le_rfl, hab⟩)
  have hEt_pos : 0 < E t := lt_of_lt_of_le zero_lt_one (hE1 t ht)
  have hinv_a : (M ^ 3)⁻¹ ≤ (E a ^ 3)⁻¹ :=
    inv_anti₀ (pow_pos hEa_pos 3) (pow_le_pow_left₀ hEa_pos.le hEa 3)
  have hdt : 3 * C * (t - a) ≤ 7 / 8 * (M ^ 3)⁻¹ := by
    have h1 : 3 * C * (t - a) ≤ 3 * C * (b - a) := by nlinarith [ht.2]
    have h2 : 3 * C * (b - a) ≤ 7 / 8 * (M ^ 3)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hMpos 3)]; exact hstep
    exact h1.trans h2
  have hinv_t : ((2 * M) ^ 3)⁻¹ ≤ (E t ^ 3)⁻¹ := by
    have h8 : ((2 * M) ^ 3)⁻¹ = 1 / 8 * (M ^ 3)⁻¹ := by rw [mul_pow, mul_inv]; norm_num
    linarith
  by_contra hgt
  push Not at hgt
  exact not_lt_of_ge hinv_t (inv_strictAnti₀ (pow_pos (by positivity) 3)
    (pow_lt_pow_left₀ hgt (by positivity) (by norm_num)))

/-! ### 2. Galerkin State Vector Field and Radial Cutoff -/

/-- Finite-dimensional Galerkin right-hand side on `ℝ^{2N+1} × ℝ^{2N+1}` for `(symmF, symmG)`. -/
def galerkinRhs (wSrc : ℝ → ℝ) (α K : ℝ) (N : ℕ) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1))) :
    EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1)) :=
  (trigCoeffVec N (symmF wSrc α K t (trigEval N u.1) (trigEval N u.2)),
    trigCoeffVec N (symmG wSrc α K t (trigEval N u.1) (trigEval N u.2)))

theorem galerkinRhs_def : galerkinRhs = fun wSrc α K N t u ↦
    (trigCoeffVec N (symmF wSrc α K t (trigEval N u.1) (trigEval N u.2)),
      trigCoeffVec N (symmG wSrc α K t (trigEval N u.1) (trigEval N u.2))) := by rfl

@[simp, grind =] theorem galerkinRhs_apply (wSrc : ℝ → ℝ) (α K : ℝ) (N : ℕ) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1))) :
    galerkinRhs wSrc α K N t u =
      (trigCoeffVec N (symmF wSrc α K t (trigEval N u.1) (trigEval N u.2)),
        trigCoeffVec N (symmG wSrc α K t (trigEval N u.1) (trigEval N u.2))) := by rfl

/-- Smooth radial cutoff equal to `1` for `‖u.1‖² + ‖u.2‖² ≤ R` and `0` for `≥ 2 R`. -/
def galerkinCut (R : ℝ) {N : ℕ}
    (u : EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1))) : ℝ :=
  1 - Real.smoothTransition ((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) / R - 1)

theorem galerkinCut_def (R : ℝ) {N : ℕ} : galerkinCut (N := N) R =
    fun u ↦ 1 - Real.smoothTransition ((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) / R - 1) := by rfl

@[simp, grind =] theorem galerkinCut_apply (R : ℝ) {N : ℕ}
    (u : EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1))) :
    galerkinCut R u = 1 - Real.smoothTransition ((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) / R - 1) := by rfl

theorem galerkinCut_nonneg (R : ℝ) {N : ℕ}
    (u : EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1))) :
    0 ≤ galerkinCut R u := by
  rw [galerkinCut_apply]; linarith [Real.smoothTransition.le_one ((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) / R - 1)]

theorem galerkinCut_le_one (R : ℝ) {N : ℕ}
    (u : EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1))) :
    galerkinCut R u ≤ 1 := by
  rw [galerkinCut_apply]; linarith [Real.smoothTransition.nonneg ((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) / R - 1)]

theorem galerkinCut_eq_one_of_le {R : ℝ} (hR : 0 < R) {N : ℕ}
    {u : EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1))}
    (hu : ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 ≤ R) : galerkinCut R u = 1 := by
  rw [galerkinCut_apply, Real.smoothTransition.zero_of_nonpos, sub_zero]
  rw [sub_nonpos, div_le_one hR]; exact hu

theorem galerkinCut_eq_zero_of_ge {R : ℝ} (hR : 0 < R) {N : ℕ}
    {u : EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1))}
    (hu : 2 * R ≤ ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) : galerkinCut R u = 0 := by
  rw [galerkinCut_apply, Real.smoothTransition.one_of_one_le, sub_self]
  rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hR]; exact hu

/-- Radially cut-off Galerkin right-hand side `galerkinCut R u • galerkinRhs wSrc α K N t u`. -/
def galerkinCutRhs (wSrc : ℝ → ℝ) (α K R : ℝ) (N : ℕ) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1))) :
    EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1)) :=
  galerkinCut R u • galerkinRhs wSrc α K N t u

theorem galerkinCutRhs_def : galerkinCutRhs = fun wSrc α K R N t u ↦
    galerkinCut R u • galerkinRhs wSrc α K N t u := by rfl

@[simp, grind =] theorem galerkinCutRhs_apply (wSrc : ℝ → ℝ) (α K R : ℝ) (N : ℕ) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1))) :
    galerkinCutRhs wSrc α K R N t u = galerkinCut R u • galerkinRhs wSrc α K N t u := by rfl

/-! ### 3. Picard–Lindelöf Existence for the Cut-Off Galerkin ODE -/

private lemma abs_trigMode_le_one (m : ℕ) (x : ℝ) : |trigMode m x| ≤ 1 := by
  have hpi : 1 ≤ Real.sqrt Real.pi := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  have h2pi : 1 ≤ Real.sqrt (2 * Real.pi) := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  rw [trigMode_apply]
  split_ifs
  · rw [abs_of_pos (by positivity)]; exact div_le_one_of_le₀ h2pi (by positivity)
  · rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
    exact div_le_one_of_le₀ ((Real.abs_cos_le_one _).trans hpi) (by positivity)
  · rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
    exact div_le_one_of_le₀ ((Real.abs_sin_le_one _).trans hpi) (by positivity)

private lemma abs_deriv_trigMode_le (m : ℕ) (x : ℝ) :
    |deriv (trigMode m) x| ≤ (trigFreq m : ℝ) := by
  have hpi : 1 ≤ Real.sqrt Real.pi := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  rcases m with _ | m
  · have h0 : trigMode 0 = fun _ ↦ 1 / Real.sqrt (2 * Real.pi) := funext trigMode_zero
    rw [h0, deriv_const, abs_zero]; positivity
  · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have h1 : trigMode (2 * k + 1) = fun y ↦ Real.cos (((k + 1 : ℕ) : ℝ) * y) /
          Real.sqrt Real.pi := funext (trigMode_two_mul_add_one k)
      have hd : HasDerivAt (trigMode (2 * k + 1))
          (-Real.sin (((k + 1 : ℕ) : ℝ) * x) * ((k + 1 : ℕ) : ℝ) / Real.sqrt Real.pi) x := by
        rw [h1]
        simpa [mul_one] using
          (((hasDerivAt_id x).const_mul ((k + 1 : ℕ) : ℝ)).cos).div_const (Real.sqrt Real.pi)
      rw [hd.deriv, trigFreq_two_mul_add_one, abs_div, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)),
        abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos), mul_div_assoc]
      calc |Real.sin (((k + 1 : ℕ) : ℝ) * x)| * (((k + 1 : ℕ) : ℝ) / Real.sqrt Real.pi)
          ≤ 1 * (((k + 1 : ℕ) : ℝ) / 1) := mul_le_mul (Real.abs_sin_le_one _)
            (div_le_div_of_nonneg_left (by positivity) zero_lt_one hpi) (by positivity) zero_le_one
        _ = ((k + 1 : ℕ) : ℝ) := by ring
    · have h2 : trigMode (2 * k + 2) = fun y ↦ Real.sin (((k + 1 : ℕ) : ℝ) * y) /
          Real.sqrt Real.pi := funext (trigMode_two_mul_add_two k)
      have hd : HasDerivAt (trigMode (2 * k + 2))
          (Real.cos (((k + 1 : ℕ) : ℝ) * x) * ((k + 1 : ℕ) : ℝ) / Real.sqrt Real.pi) x := by
        rw [h2]
        simpa [mul_one] using
          (((hasDerivAt_id x).const_mul ((k + 1 : ℕ) : ℝ)).sin).div_const (Real.sqrt Real.pi)
      rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, hd.deriv, trigFreq_two_mul_add_two, abs_div,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)),
        abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos), mul_div_assoc]
      calc |Real.cos (((k + 1 : ℕ) : ℝ) * x)| * (((k + 1 : ℕ) : ℝ) / Real.sqrt Real.pi)
          ≤ 1 * (((k + 1 : ℕ) : ℝ) / 1) := mul_le_mul (Real.abs_cos_le_one _)
            (div_le_div_of_nonneg_left (by positivity) zero_lt_one hpi) (by positivity) zero_le_one
        _ = ((k + 1 : ℕ) : ℝ) := by ring

private lemma iteratedDeriv_trigEval_eq (N k : ℕ) (v : EuclideanSpace ℝ (Fin (2 * N + 1)))
    (x : ℝ) : iteratedDeriv k (trigEval N v) x =
      ∑ i : Fin (2 * N + 1), v i * iteratedDeriv k (trigMode i.1) x := by
  rw [trigEval_def]
  exact (iteratedDeriv_fun_sum (I := Finset.univ) (𝕜 := ℝ) (x := x) (n := k)
    (f := fun i y ↦ v i * trigMode i.1 y) fun i _ ↦
      (contDiff_const.mul ((contDiff_trigMode i.1).of_le le_top)).contDiffAt).trans
    (Finset.sum_congr rfl fun i _ ↦ iteratedDeriv_const_mul_field _ _)

private lemma abs_trigEval_le (N : ℕ) (c : EuclideanSpace ℝ (Fin (2 * N + 1))) (x : ℝ) :
    |trigEval N c x| ≤ ((2 * N + 1 : ℕ) : ℝ) * ‖c‖ := by
  rw [trigEval_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc (∑ i : Fin (2 * N + 1), |c i * trigMode i.1 x|)
      ≤ ∑ _i : Fin (2 * N + 1), ‖c‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        have hci : |c i| ≤ ‖c‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le c i
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_trigMode_le_one i.1 x)).trans hci
    _ = ((2 * N + 1 : ℕ) : ℝ) * ‖c‖ := by simp

private lemma abs_deriv_trigEval_le (N : ℕ) (c : EuclideanSpace ℝ (Fin (2 * N + 1))) (x : ℝ) :
    |deriv (trigEval N c) x| ≤ ((2 * N + 1 : ℕ) : ℝ) * (N : ℝ) * ‖c‖ := by
  have h1 : deriv (trigEval N c) x = ∑ i : Fin (2 * N + 1), c i * deriv (trigMode i.1) x := by
    simpa only [iteratedDeriv_one] using iteratedDeriv_trigEval_eq N 1 c x
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc (∑ i : Fin (2 * N + 1), |c i * deriv (trigMode i.1) x|)
      ≤ ∑ _i : Fin (2 * N + 1), (N : ℝ) * ‖c‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, mul_comm |c i|]
        have hci : |c i| ≤ ‖c‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le c i
        have hfi : (trigFreq i.1 : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (by rw [trigFreq_apply]; omega : trigFreq i.1 ≤ N)
        exact mul_le_mul ((abs_deriv_trigMode_le i.1 x).trans hfi) hci (abs_nonneg _)
          (by positivity)
    _ = ((2 * N + 1 : ℕ) : ℝ) * (N : ℝ) * ‖c‖ := by simp [mul_assoc]

private lemma norm_trigCoeffVec_le (N : ℕ) {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B)
    (hfb : ∀ x, |f x| ≤ B) :
    ‖trigCoeffVec N f‖ ≤ Real.sqrt ((2 * N + 1 : ℕ) : ℝ) * (2 * Real.pi * B) := by
  have hcoeff : ∀ i : Fin (2 * N + 1), |trigCoeff f i.1| ≤ 2 * Real.pi * B := fun i ↦ by
    rw [trigCoeff_apply]
    refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) Real.two_pi_pos.le).trans ?_
    have hm := intervalIntegral.integral_mono_on Real.two_pi_pos.le (μ := volume)
      (f := fun x ↦ |f x * trigMode i.1 x|) (g := fun _ ↦ B)
      ((hf.mul (contDiff_trigMode i.1).continuous).abs.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun x _ ↦ by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_trigMode_le_one i.1 x)).trans (hfb x)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hm
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  have hsum : (∑ i : Fin (2 * N + 1), ‖trigCoeffVec N f i‖ ^ 2) ≤
      ((2 * N + 1 : ℕ) : ℝ) * (2 * Real.pi * B) ^ 2 := by
    calc (∑ i : Fin (2 * N + 1), ‖trigCoeffVec N f i‖ ^ 2)
        ≤ ∑ _i : Fin (2 * N + 1), (2 * Real.pi * B) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [trigCoeffVec_apply, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoeff i) 2
      _ = ((2 * N + 1 : ℕ) : ℝ) * (2 * Real.pi * B) ^ 2 := by simp
  refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

private lemma trigCoeffVec_sub (N : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    trigCoeffVec N f - trigCoeffVec N g = trigCoeffVec N (fun x ↦ f x - g x) := by
  ext i
  simp only [PiLp.sub_apply, trigCoeffVec_apply, trigCoeff_apply, sub_mul]
  exact (intervalIntegral.integral_sub
    (hf.mul (contDiff_trigMode i.1).continuous |>.intervalIntegrable _ _)
    (hg.mul (contDiff_trigMode i.1).continuous |>.intervalIntegrable _ _)).symm

private lemma continuousOn_galerkinRhs {wSrc : ℝ → ℝ} {α K a b : ℝ} (hK : K < 1) (ha : 1 ≤ a)
    (hwSrc_c : ContinuousOn wSrc (Ici 1)) (N : ℕ)
    (u : EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1))) :
    ContinuousOn (fun t ↦ galerkinRhs wSrc α K N t u) (Icc a b) := by
  set w := trigEval N u.1; set z := trigEval N u.2
  have hw_c : Continuous w := (contDiff_trigEval N u.1).continuous
  have hdw_c : Continuous (deriv w) :=
    ((contDiff_trigEval N u.1).of_le le_top).continuous_deriv le_rfl
  have hdz_c : Continuous (deriv z) :=
    ((contDiff_trigEval N u.2).of_le le_top).continuous_deriv le_rfl
  have hA_c := (contDiff_symmTransA hK (n := 1)).continuous.comp hw_c
  have hB_c := (contDiff_symmCoupB hK (n := 1)).continuous.comp hw_c
  have hD_c := (contDiff_symmDampNonlin (n := 1)).continuous.comp hw_c
  have hRW_c := (contDiff_symmReactW hK (n := 1)).continuous.comp hw_c
  have hRZ_c := (contDiff_symmReactZ hK (n := 1)).continuous.comp hw_c
  have ht_pos : ∀ t ∈ Icc a b, t ≠ 0 := fun t ht ↦ by linarith [ha, ht.1]
  have hc1 : ContinuousOn (fun t : ℝ ↦ -(α * (1 - 3 * K) / t)) (Icc a b) :=
    (continuousOn_const.div continuousOn_id ht_pos).neg
  have hc2 : ContinuousOn (fun t : ℝ ↦ t ^ (-α)) (Icc a b) :=
    continuousOn_id.rpow_const fun t ht ↦ Or.inl (ht_pos t ht)
  have hc3 : ContinuousOn (fun t : ℝ ↦ α * (1 - K) * (1 - 3 * K) * wSrc t) (Icc a b) :=
    continuousOn_const.mul (hwSrc_c.mono fun t ht ↦ ha.trans ht.1)
  have hc4 : ContinuousOn (fun t : ℝ ↦ α * Real.sqrt K * (1 - 3 * K) * wSrc t) (Icc a b) :=
    continuousOn_const.mul (hwSrc_c.mono fun t ht ↦ ha.trans ht.1)
  have hi : ∀ (f : ℝ → ℝ), Continuous f → ∀ m,
      IntervalIntegrable (fun x ↦ f x * trigMode m x) volume 0 (2 * Real.pi) :=
    fun f hf m ↦ (hf.mul (contDiff_trigMode m).continuous).intervalIntegrable _ _
  have hcomp : ∀ (f : ℝ → EuclideanSpace ℝ (Fin (2 * N + 1))),
      (∀ i, ContinuousOn (fun t ↦ f t i) (Icc a b)) → ContinuousOn f (Icc a b) :=
    fun f hf ↦ (PiLp.continuous_toLp 2 _).continuousOn.comp (continuousOn_pi.mpr hf)
      (mapsTo_univ _ _)
  refine ContinuousOn.prodMk (hcomp _ fun i ↦ ?_) (hcomp _ fun i ↦ ?_)
  · have h1 := hi (fun x ↦ w x + symmDampNonlin (w x)) (hw_c.add hD_c) i.1
    have h2 := hi (fun x ↦ symmTransA K (w x) * deriv w x + symmCoupB K (w x) * deriv z x)
      ((hA_c.mul hdw_c).add (hB_c.mul hdz_c)) i.1
    have h3 := hi (fun x ↦ symmReactW K (w x)) hRW_c i.1
    have hrew : (fun t ↦ trigCoeffVec N (symmF wSrc α K t w z) i) = fun t ↦
        (-(α * (1 - 3 * K) / t)) * trigCoeff (fun x ↦ w x + symmDampNonlin (w x)) i.1 -
          t ^ (-α) * trigCoeff (fun x ↦ symmTransA K (w x) * deriv w x +
            symmCoupB K (w x) * deriv z x) i.1 +
          (α * (1 - K) * (1 - 3 * K) * wSrc t) * trigCoeff (fun x ↦ symmReactW K (w x)) i.1 := by
      ext t; simp only [trigCoeffVec_apply, trigCoeff_apply, symmF_apply, symmVelRhsWith_apply]
      rw [show (fun x ↦ (-(α * (1 - 3 * K) / t) * (w x + symmDampNonlin (w x)) -
          t ^ (-α) * (symmTransA K (w x) * deriv w x + symmCoupB K (w x) * deriv z x) +
          α * (1 - K) * (1 - 3 * K) * wSrc t * symmReactW K (w x)) * trigMode i.1 x) =
          fun x ↦ (-(α * (1 - 3 * K) / t) * ((w x + symmDampNonlin (w x)) * trigMode i.1 x) -
            t ^ (-α) * ((symmTransA K (w x) * deriv w x + symmCoupB K (w x) * deriv z x) *
              trigMode i.1 x)) +
            (α * (1 - K) * (1 - 3 * K) * wSrc t) * (symmReactW K (w x) * trigMode i.1 x) by
          ext x; ring]
      rw [intervalIntegral.integral_add ((h1.const_mul _).sub (h2.const_mul _)) (h3.const_mul _),
        intervalIntegral.integral_sub (h1.const_mul _) (h2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rw [hrew]
    exact ((hc1.mul continuousOn_const).sub (hc2.mul continuousOn_const)).add
      (hc3.mul continuousOn_const)
  · have h1 := hi (fun x ↦ symmCoupB K (w x) * deriv w x + symmTransA K (w x) * deriv z x)
      ((hB_c.mul hdw_c).add (hA_c.mul hdz_c)) i.1
    have h2 := hi (fun x ↦ symmReactZ K (w x)) hRZ_c i.1
    have hrew : (fun t ↦ trigCoeffVec N (symmG wSrc α K t w z) i) = fun t ↦
        (-(t ^ (-α))) * trigCoeff (fun x ↦ symmCoupB K (w x) * deriv w x +
            symmTransA K (w x) * deriv z x) i.1 +
          (α * Real.sqrt K * (1 -
            3 * K) * wSrc t) * trigCoeff (fun x ↦ symmReactZ K (w x)) i.1 := by
      ext t; simp only [trigCoeffVec_apply, trigCoeff_apply, symmG_apply, symmDensRhsWith_apply]
      rw [show (fun x ↦ (-(t ^ (-α)) * (symmCoupB K (w x) * deriv w x +
          symmTransA K (w x) * deriv z x) +
          α * Real.sqrt K * (1 - 3 * K) * wSrc t * symmReactZ K (w x)) * trigMode i.1 x) =
          fun x ↦ (-(t ^ (-α))) * ((symmCoupB K (w x) * deriv w x +
              symmTransA K (w x) * deriv z x) * trigMode i.1 x) +
            (α * Real.sqrt K * (1 - 3 * K) * wSrc t) * (symmReactZ K (w x) * trigMode i.1 x) by
          ext x; ring]
      rw [intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hrew]
    exact (hc2.neg.mul continuousOn_const).add (hc4.mul continuousOn_const)

private lemma exists_lip_galerkinCut {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s₁ s₂ : ℝ,
      |(1 - Real.smoothTransition (s₁ / R - 1)) - (1 - Real.smoothTransition (s₂ / R - 1))| ≤
        C * |s₁ - s₂| := by
  let g : ℝ → ℝ := fun s ↦ 1 - Real.smoothTransition (s / R - 1)
  have hg : ContDiff ℝ 1 g := contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.div_const R).sub contDiff_const))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuous_deriv le_rfl).continuousOn (s := Icc (-R) (3 * R))
  refine ⟨max B 0, le_max_right B 0, fun s₁ s₂ ↦ lipschitz_of_abs_deriv_le hg (fun s ↦ ?_) s₁ s₂⟩
  by_cases hs : s ∈ Icc (-R) (3 * R)
  · exact (Real.norm_eq_abs _ ▸ hB s hs).trans (le_max_left B 0)
  · rcases lt_or_ge s (-R) with hlt | hge
    · have hEq : EqOn g (fun _ ↦ (1 : ℝ)) (Iio 0) := fun y hy ↦ by
        simp [g, Real.smoothTransition.zero_of_nonpos (show y / R - 1 ≤ 0 by
          have : y / R < 0 := div_neg_of_neg_of_pos hy hR; linarith)]
      have hmem : s ∈ Iio (0 : ℝ) := by simp only [mem_Iio]; linarith
      rw [(hEq.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hmem)).deriv_eq, deriv_const, abs_zero]
      exact le_max_right B 0
    · have hgt : 3 * R < s := lt_of_not_ge fun hle ↦ hs ⟨hge, hle⟩
      have hEq : EqOn g (fun _ ↦ (0 : ℝ)) (Ioi (2 * R)) := fun y hy ↦ by
        have : 2 < y / R := (lt_div_iff₀ hR).mpr hy
        simp [g, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ y / R - 1)]
      have hmem : s ∈ Ioi (2 * R) := by simp only [mem_Ioi]; linarith
      rw [(hEq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hmem)).deriv_eq, deriv_const, abs_zero]
      exact le_max_right B 0

private lemma galerkinRhs_ball_bound_and_lip {wSrc : ℝ → ℝ} {α K r₀ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (hr₀ : 0 < r₀)
    (hwSrc : ∀ t ≥ 1, |wSrc t| ≤ t ^ (-α)) (N : ℕ) :
    ∃ B_rhs K_rhs : ℝ, 0 ≤ B_rhs ∧ 0 ≤ K_rhs ∧ ∀ {t : ℝ}, 1 ≤ t →
      (∀ u : EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1)),
        ‖u‖ ≤ 2 * r₀ → ‖galerkinRhs wSrc α K N t u‖ ≤ B_rhs) ∧
      (∀ u v : EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1)),
        ‖u‖ ≤ 2 * r₀ → ‖v‖ ≤ 2 * r₀ →
        ‖galerkinRhs wSrc α K N t u - galerkinRhs wSrc α K N t v‖ ≤ K_rhs * ‖u - v‖) := by
  have hKlt : K < 1 := by linarith
  obtain ⟨_, C₀, hC₀, hbd⟩ := symmCoeff_smooth_and_iteratedDeriv_bounds_le_six hK₁.le
  have h0A : ∀ y, |symmTransA K y| ≤ C₀ := fun y ↦ by simpa using (hbd 0 (by norm_num) y).1
  have h0B : ∀ y, |symmCoupB K y| ≤ C₀ := fun y ↦ by simpa using (hbd 0 (by norm_num) y).2.1
  have h0D : ∀ y, |symmDampNonlin y| ≤ C₀ := fun y ↦ by simpa using (hbd 0 (by norm_num) y).2.2.1
  have h0RW : ∀ y, |symmReactW K y| ≤ C₀ := fun y ↦ by simpa using (hbd 0 (by norm_num) y).2.2.2.1
  have h0RZ : ∀ y, |symmReactZ K y| ≤ C₀ := fun y ↦ by simpa using (hbd 0 (by norm_num) y).2.2.2.2
  have h1A := lipschitz_of_abs_deriv_le (contDiff_symmTransA hKlt) fun y ↦ by
    simpa only [iteratedDeriv_one] using (hbd 1 (by norm_num) y).1
  have h1B := lipschitz_of_abs_deriv_le (contDiff_symmCoupB hKlt) fun y ↦ by
    simpa only [iteratedDeriv_one] using (hbd 1 (by norm_num) y).2.1
  have h1D := lipschitz_of_abs_deriv_le (contDiff_symmDampNonlin (n := (1 : ℕ∞))) fun y ↦ by
    simpa only [iteratedDeriv_one] using (hbd 1 (by norm_num) y).2.2.1
  have h1RW := lipschitz_of_abs_deriv_le (contDiff_symmReactW hKlt (n := (1 : ℕ∞))) fun y ↦ by
    simpa only [iteratedDeriv_one] using (hbd 1 (by norm_num) y).2.2.2.1
  have h1RZ := lipschitz_of_abs_deriv_le (contDiff_symmReactZ hKlt (n := (1 : ℕ∞))) fun y ↦ by
    simpa only [iteratedDeriv_one] using (hbd 1 (by norm_num) y).2.2.2.2
  set M_N : ℝ := ((2 * N + 1 : ℕ) : ℝ)
  set S_N : ℝ := Real.sqrt M_N * (2 * Real.pi)
  have hM_N : 0 ≤ M_N := by positivity
  have hS_N : 0 ≤ S_N := by positivity
  let B_rhs : ℝ := S_N * (M_N * (2 * r₀) + 2 * C₀ + 2 * C₀ * (M_N * (N : ℝ) * (2 * r₀)))
  let K_rhs : ℝ := S_N * (M_N * (1 + 2 * C₀) +
    2 * C₀ * (M_N * (N : ℝ) * (2 * r₀)) * M_N + 2 * C₀ * (M_N * (N : ℝ)))
  have habs3 : ∀ a b c : ℝ, |a - b + c| ≤ |a| + |b| + |c| := fun a b c ↦ by
    have := abs_add_le (a - b) c; have := abs_sub a b; linarith
  refine ⟨B_rhs, K_rhs, by positivity, by positivity, fun {t} ht ↦ ?_⟩
  have hd_c := abs_damp_coeff_le_one hα₀ hα₁ hK₀ hK₁ ht
  have hrW_c := abs_reactW_coeff_le_one hα₀ hα₁ hK₀ hK₁ ht (hwSrc t ht)
  have hrZ_c := abs_reactZ_coeff_le_one hα₀ hα₁ hK₀ hK₁ ht (hwSrc t ht)
  have ht_le : t ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)
  have ht_nn : 0 ≤ t ^ (-α) := Real.rpow_nonneg (by linarith) (-α)
  have hflux_bd : ∀ (c₁ c₂ : EuclideanSpace ℝ (Fin (2 * N + 1))),
      ‖c₁‖ ≤ 2 * r₀ → ‖c₂‖ ≤ 2 * r₀ → ∀ (g₁ g₂ : ℝ → ℝ),
      (∀ y, |g₁ y| ≤ C₀) → (∀ y, |g₂ y| ≤ C₀) →
      ∀ (w_fn : ℝ → ℝ) (x : ℝ), |t ^ (-α) * (g₁ (w_fn x) * deriv (trigEval N c₁) x +
        g₂ (w_fn x) * deriv (trigEval N c₂) x)| ≤ 2 * C₀ * (M_N * (N : ℝ) * (2 * r₀)) := by
    intro c₁ c₂ hc₁ hc₂ g₁ g₂ hg₁ hg₂ w_fn x
    rw [abs_mul, abs_of_nonneg ht_nn]
    have hdw := (abs_deriv_trigEval_le N c₁ x).trans (mul_le_mul_of_nonneg_left hc₁ (by positivity))
    have hdz := (abs_deriv_trigEval_le N c₂ x).trans (mul_le_mul_of_nonneg_left hc₂ (by positivity))
    have ha := mul_le_mul (hg₁ (w_fn x)) hdw (abs_nonneg _) hC₀.le
    have hb := mul_le_mul (hg₂ (w_fn x)) hdz (abs_nonneg _) hC₀.le
    have hsum : |g₁ (w_fn x) * deriv (trigEval N c₁) x + g₂ (w_fn x) * deriv (trigEval N c₂) x| ≤
        2 * C₀ * (M_N * (N : ℝ) * (2 * r₀)) := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]; linarith
    exact (mul_le_mul ht_le hsum (abs_nonneg _) zero_le_one).trans (by linarith)
  refine ⟨fun u hu ↦ ?_, fun u v hu hv ↦ ?_⟩
  · have h1 := (norm_fst_le u).trans hu
    have h2 := (norm_snd_le u).trans hu
    have hF_c := (contDiff_infty_symmF wSrc α hKlt t ((contDiff_trigEval N u.1).of_le le_top)
      ((contDiff_trigEval N u.2).of_le le_top)).continuous
    have hG_c := (contDiff_infty_symmG wSrc α hKlt t ((contDiff_trigEval N u.1).of_le le_top)
      ((contDiff_trigEval N u.2).of_le le_top)).continuous
    have hptF : ∀ x, |symmF wSrc α K t (trigEval N u.1) (trigEval N u.2) x| ≤
        M_N * (2 * r₀) + 2 * C₀ + 2 * C₀ * (M_N * (N : ℝ) * (2 * r₀)) := fun x ↦ by
      rw [symmF_apply, symmVelRhsWith_apply]
      have hw := (abs_trigEval_le N u.1 x).trans (mul_le_mul_of_nonneg_left h1 hM_N)
      have ht1 : |-(α * (1 - 3 * K) / t) * (trigEval N u.1 x + symmDampNonlin (trigEval N u.1 x))| ≤
          M_N * (2 * r₀) + C₀ := by
        rw [abs_mul, abs_neg]
        exact (mul_le_mul hd_c ((abs_add_le _ _).trans (add_le_add hw (h0D _)))
          (abs_nonneg _) zero_le_one).trans (by linarith)
      have ht2 := hflux_bd u.1 u.2 h1 h2 (symmTransA K) (symmCoupB K) h0A h0B (trigEval N u.1) x
      have ht3 :
          |α * (1 - K) * (1 - 3 * K) * wSrc t * symmReactW K (trigEval N u.1 x)| ≤ C₀ := by
        rw [abs_mul]
        exact (mul_le_mul hrW_c (h0RW _) (abs_nonneg _) zero_le_one).trans (by linarith)
      exact (habs3 _ _ _).trans (by linarith)
    have hptG : ∀ x, |symmG wSrc α K t (trigEval N u.1) (trigEval N u.2) x| ≤
        M_N * (2 * r₀) + 2 * C₀ + 2 * C₀ * (M_N * (N : ℝ) * (2 * r₀)) := fun x ↦ by
      rw [symmG_apply, symmDensRhsWith_apply]
      have ht1 : |-(t ^ (-α)) * (symmCoupB K (trigEval N u.1 x) * deriv (trigEval N u.1) x +
          symmTransA K (trigEval N u.1 x) * deriv (trigEval N u.2) x)| ≤
          2 * C₀ * (M_N * (N : ℝ) * (2 * r₀)) := by
        rw [neg_mul, abs_neg]
        exact hflux_bd u.1 u.2 h1 h2 (symmCoupB K) (symmTransA K) h0B h0A (trigEval N u.1) x
      have ht2 :
          |α * Real.sqrt K * (1 - 3 * K) * wSrc t * symmReactZ K (trigEval N u.1 x)| ≤ C₀ := by
        rw [abs_mul]
        exact (mul_le_mul hrZ_c (h0RZ _) (abs_nonneg _) zero_le_one).trans (by linarith)
      have hnn1 : 0 ≤ M_N * (2 * r₀) := by positivity
      exact (abs_add_le _ _).trans (by linarith)
    rw [galerkinRhs_apply, Prod.norm_def]
    exact max_le
      ((norm_trigCoeffVec_le N hF_c (by positivity) hptF).trans_eq (by dsimp [B_rhs, S_N]; ring))
      ((norm_trigCoeffVec_le N hG_c (by positivity) hptG).trans_eq (by dsimp [B_rhs, S_N]; ring))
  · have hdv1 : ‖v.1‖ ≤ 2 * r₀ := (norm_fst_le v).trans hv
    have hdv2 : ‖v.2‖ ≤ 2 * r₀ := (norm_snd_le v).trans hv
    have hdu1 : ‖u.1 - v.1‖ ≤ ‖u - v‖ := norm_fst_le (u - v)
    have hdu2 : ‖u.2 - v.2‖ ≤ ‖u - v‖ := norm_snd_le (u - v)
    have hdw_eq : ∀ x, trigEval N u.1 x - trigEval N v.1 x = trigEval N (u.1 - v.1) x := fun x ↦ by
      simp only [trigEval_apply, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hw : ∀ x, |trigEval N u.1 x - trigEval N v.1 x| ≤ M_N * ‖u - v‖ := fun x ↦ by
      rw [hdw_eq]
      exact (abs_trigEval_le N (u.1 - v.1) x).trans (mul_le_mul_of_nonneg_left hdu1 hM_N)
    have hmul_lip : ∀ {g : ℝ → ℝ}, (∀ y, |g y| ≤ C₀) →
        (∀ y₁ y₂, |g y₁ - g y₂| ≤ C₀ * |y₁ - y₂|) →
        ∀ (c₁ c₂ : EuclideanSpace ℝ (Fin (2 * N + 1))), ‖c₂‖ ≤ 2 * r₀ → ‖c₁ - c₂‖ ≤ ‖u - v‖ →
        ∀ x, |g (trigEval N u.1 x) * deriv (trigEval N c₁) x -
          g (trigEval N v.1 x) * deriv (trigEval N c₂) x| ≤
          (C₀ * (M_N * (N : ℝ) * (2 * r₀)) * M_N + C₀ * (M_N * (N : ℝ))) * ‖u - v‖ := by
      intro g hg0 hg1 c₁ c₂ hc₂ hcd x
      rw [show g (trigEval N u.1 x) * deriv (trigEval N c₁) x -
          g (trigEval N v.1 x) * deriv (trigEval N c₂) x =
          (g (trigEval N u.1 x) - g (trigEval N v.1 x)) * deriv (trigEval N c₂) x +
          g (trigEval N u.1 x) * (deriv (trigEval N c₁) x - deriv (trigEval N c₂) x) by ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      have h1 := (hg1 _ _).trans (mul_le_mul_of_nonneg_left (hw x) hC₀.le)
      have h2 :=
        (abs_deriv_trigEval_le N c₂ x).trans (mul_le_mul_of_nonneg_left hc₂ (by positivity))
      have h3 : |deriv (trigEval N c₁) x - deriv (trigEval N c₂) x| ≤ M_N * (N : ℝ) * ‖u - v‖ := by
        rw [show deriv (trigEval N c₁) x - deriv (trigEval N c₂) x =
            deriv (trigEval N (c₁ - c₂)) x by
          have ha : ∀ d, deriv (trigEval N d) x =
              ∑ i : Fin (2 * N + 1), d i * deriv (trigMode i.1) x := fun d ↦ by
            simpa only [iteratedDeriv_one] using iteratedDeriv_trigEval_eq N 1 d x
          simp only [ha, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]]
        exact (abs_deriv_trigEval_le N (c₁ - c₂) x).trans
          (mul_le_mul_of_nonneg_left hcd (by positivity))
      have hp1 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      have hp2 := mul_le_mul (hg0 (trigEval N u.1 x)) h3 (abs_nonneg _) hC₀.le
      linarith
    have hF_diff : ∀ x, |symmF wSrc α K t (trigEval N u.1) (trigEval N u.2) x -
        symmF wSrc α K t (trigEval N v.1) (trigEval N v.2) x| ≤
        (M_N * (1 + 2 * C₀) + 2 * C₀ * (M_N * (N : ℝ) * (2 * r₀)) * M_N +
          2 * C₀ * (M_N * (N : ℝ))) * ‖u - v‖ := fun x ↦ by
      rw [symmF_apply, symmF_apply, symmVelRhsWith_apply, symmVelRhsWith_apply]
      set wu := trigEval N u.1 x; set wv := trigEval N v.1 x
      set dwu := deriv (trigEval N u.1) x; set dwv := deriv (trigEval N v.1) x
      set dzu := deriv (trigEval N u.2) x; set dzv := deriv (trigEval N v.2) x
      rw [show (-(α * (1 - 3 * K) / t) * (wu + symmDampNonlin wu) -
          t ^ (-α) * (symmTransA K wu * dwu + symmCoupB K wu * dzu) +
          α * (1 - K) * (1 - 3 * K) * wSrc t * symmReactW K wu) -
        (-(α * (1 - 3 * K) / t) * (wv + symmDampNonlin wv) -
          t ^ (-α) * (symmTransA K wv * dwv + symmCoupB K wv * dzv) +
          α * (1 - K) * (1 - 3 * K) * wSrc t * symmReactW K wv) =
        -(α * (1 - 3 * K) / t) * ((wu - wv) + (symmDampNonlin wu - symmDampNonlin wv)) -
        t ^ (-α) * ((symmTransA K wu * dwu - symmTransA K wv * dwv) +
          (symmCoupB K wu * dzu - symmCoupB K wv * dzv)) +
        α * (1 - K) * (1 - 3 * K) * wSrc t * (symmReactW K wu - symmReactW K wv) by ring]
      have ht1 : |-(α * (1 - 3 * K) / t) * ((wu - wv) + (symmDampNonlin wu - symmDampNonlin wv))| ≤
          M_N * (1 + C₀) * ‖u - v‖ := by
        rw [abs_mul, abs_neg]
        exact (mul_le_mul hd_c ((abs_add_le _ _).trans (add_le_add (hw x)
          ((h1D wu wv).trans (mul_le_mul_of_nonneg_left (hw x) hC₀.le))))
          (abs_nonneg _) zero_le_one).trans (by linarith)
      have ht2 : |t ^ (-α) * ((symmTransA K wu * dwu - symmTransA K wv * dwv) +
          (symmCoupB K wu * dzu - symmCoupB K wv * dzv))| ≤
          (2 * C₀ * (M_N * (N : ℝ) * (2 * r₀)) * M_N + 2 * C₀ * (M_N * (N : ℝ))) * ‖u - v‖ := by
        rw [abs_mul, abs_of_nonneg ht_nn]
        exact (mul_le_mul ht_le ((abs_add_le _ _).trans (add_le_add
          (hmul_lip h0A h1A u.1 v.1 hdv1 hdu1 x) (hmul_lip h0B h1B u.2 v.2 hdv2 hdu2 x)))
          (abs_nonneg _) zero_le_one).trans (by linarith)
      have ht3 : |α * (1 - K) * (1 - 3 * K) * wSrc t * (symmReactW K wu - symmReactW K wv)| ≤
          C₀ * M_N * ‖u - v‖ := by
        rw [abs_mul]; exact (mul_le_mul hrW_c
          ((h1RW wu wv).trans (mul_le_mul_of_nonneg_left (hw x) hC₀.le))
          (abs_nonneg _) zero_le_one).trans (by linarith)
      exact (habs3 _ _ _).trans (by linarith)
    have hG_diff : ∀ x, |symmG wSrc α K t (trigEval N u.1) (trigEval N u.2) x -
        symmG wSrc α K t (trigEval N v.1) (trigEval N v.2) x| ≤
        (M_N * (1 + 2 * C₀) + 2 * C₀ * (M_N * (N : ℝ) * (2 * r₀)) * M_N +
          2 * C₀ * (M_N * (N : ℝ))) * ‖u - v‖ := fun x ↦ by
      rw [symmG_apply, symmG_apply, symmDensRhsWith_apply, symmDensRhsWith_apply]
      set wu := trigEval N u.1 x; set wv := trigEval N v.1 x
      set dwu := deriv (trigEval N u.1) x; set dwv := deriv (trigEval N v.1) x
      set dzu := deriv (trigEval N u.2) x; set dzv := deriv (trigEval N v.2) x
      rw [show (-(t ^ (-α)) * (symmCoupB K wu * dwu + symmTransA K wu * dzu) +
          α * Real.sqrt K * (1 - 3 * K) * wSrc t * symmReactZ K wu) -
        (-(t ^ (-α)) * (symmCoupB K wv * dwv + symmTransA K wv * dzv) +
          α * Real.sqrt K * (1 - 3 * K) * wSrc t * symmReactZ K wv) =
        -(t ^ (-α)) * ((symmCoupB K wu * dwu - symmCoupB K wv * dwv) +
          (symmTransA K wu * dzu - symmTransA K wv * dzv)) +
        α * Real.sqrt K * (1 - 3 * K) * wSrc t * (symmReactZ K wu - symmReactZ K wv) by ring]
      have ht1 : |-(t ^ (-α)) * ((symmCoupB K wu * dwu - symmCoupB K wv * dwv) +
          (symmTransA K wu * dzu - symmTransA K wv * dzv))| ≤
          (2 * C₀ * (M_N * (N : ℝ) * (2 * r₀)) * M_N + 2 * C₀ * (M_N * (N : ℝ))) * ‖u - v‖ := by
        rw [abs_mul, abs_neg, abs_of_nonneg ht_nn]
        exact (mul_le_mul ht_le ((abs_add_le _ _).trans (add_le_add
          (hmul_lip h0B h1B u.1 v.1 hdv1 hdu1 x) (hmul_lip h0A h1A u.2 v.2 hdv2 hdu2 x)))
          (abs_nonneg _) zero_le_one).trans (by linarith)
      have ht2 : |α * Real.sqrt K * (1 - 3 * K) * wSrc t * (symmReactZ K wu - symmReactZ K wv)| ≤
          C₀ * M_N * ‖u - v‖ := by
        rw [abs_mul]; exact (mul_le_mul hrZ_c
          ((h1RZ wu wv).trans (mul_le_mul_of_nonneg_left (hw x) hC₀.le))
          (abs_nonneg _) zero_le_one).trans (by linarith)
      have hnn : 0 ≤ M_N * (1 + C₀) * ‖u - v‖ := by positivity
      exact (abs_add_le _ _).trans (by linarith)
    have hFc1 := (contDiff_infty_symmF wSrc α hKlt t ((contDiff_trigEval N u.1).of_le le_top)
      ((contDiff_trigEval N u.2).of_le le_top)).continuous
    have hFc2 := (contDiff_infty_symmF wSrc α hKlt t ((contDiff_trigEval N v.1).of_le le_top)
      ((contDiff_trigEval N v.2).of_le le_top)).continuous
    have hGc1 := (contDiff_infty_symmG wSrc α hKlt t ((contDiff_trigEval N u.1).of_le le_top)
      ((contDiff_trigEval N u.2).of_le le_top)).continuous
    have hGc2 := (contDiff_infty_symmG wSrc α hKlt t ((contDiff_trigEval N v.1).of_le le_top)
      ((contDiff_trigEval N v.2).of_le le_top)).continuous
    rw [galerkinRhs_apply, galerkinRhs_apply, Prod.mk_sub_mk, Prod.norm_def,
      trigCoeffVec_sub N hFc1 hFc2, trigCoeffVec_sub N hGc1 hGc2]
    exact max_le
      ((norm_trigCoeffVec_le N (hFc1.sub hFc2) (by positivity) hF_diff).trans_eq
        (by dsimp [K_rhs, S_N]; ring))
      ((norm_trigCoeffVec_le N (hGc1.sub hGc2) (by positivity) hG_diff).trans_eq
        (by dsimp [K_rhs, S_N]; ring))

private lemma galerkinCutRhs_bound_and_lip {wSrc : ℝ → ℝ} {α K R : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (hR : 0 < R)
    (hwSrc : ∀ t ≥ 1, |wSrc t| ≤ t ^ (-α)) (N : ℕ) :
    ∃ (L K_lip : ℝ≥0), ∀ {t : ℝ}, 1 ≤ t →
      (∀ u, ‖galerkinCutRhs wSrc α K R N t u‖ ≤ L) ∧
      LipschitzWith K_lip (galerkinCutRhs wSrc α K R N t) := by
  set r₀ : ℝ := Real.sqrt (2 * R)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨B_rhs, K_rhs, hB_rhs_nn, hK_rhs_nn, hrhs⟩ :=
    galerkinRhs_ball_bound_and_lip hα₀ hα₁ hK₀ hK₁ hr₀_pos hwSrc N
  have hcut_bd : ∀ {t : ℝ}, 1 ≤ t →
      ∀ u : EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1)),
        ‖galerkinCutRhs wSrc α K R N t u‖ ≤ B_rhs := fun {t} ht u ↦ by
    by_cases hsq : 2 * R ≤ ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2
    · rw [galerkinCutRhs_apply, galerkinCut_eq_zero_of_ge hR hsq, zero_smul, norm_zero]
      exact hB_rhs_nn
    · push Not at hsq
      have hu : ‖u‖ ≤ 2 * r₀ := by
        rw [Prod.norm_def]
        have h1 : ‖u.1‖ ≤ r₀ :=
          (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
            (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖u.2‖]))
        have h2 : ‖u.2‖ ≤ r₀ :=
          (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
            (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖u.1‖]))
        exact max_le (by linarith) (by linarith)
      rw [galerkinCutRhs_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (galerkinCut_nonneg R u)]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (galerkinCut_le_one R u)).trans ((hrhs ht).1 u hu)
  obtain ⟨C_cut, hC_cut_nn, hcut_lip⟩ := exists_lip_galerkinCut hR
  let K_tot : ℝ := max (B_rhs / r₀) (8 * r₀ * C_cut * B_rhs + K_rhs)
  have hK_tot_nn : 0 ≤ K_tot := le_trans (by positivity) (le_max_left _ _)
  refine ⟨⟨B_rhs, hB_rhs_nn⟩, ⟨K_tot, hK_tot_nn⟩, fun {t} ht ↦ ⟨hcut_bd ht, ?_⟩⟩
  rw [lipschitzWith_iff_norm_sub_le (C := (⟨K_tot, hK_tot_nn⟩ : ℝ≥0))]
  intro u v
  have h_gt_sq : ∀ w : EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1)),
      ¬ ‖w‖ ≤ r₀ → 2 * R ≤ ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := fun w hw ↦ by
    push Not at hw; rw [Prod.norm_def] at hw
    rcases lt_max_iff.mp hw with h1 | h2
    · have : 2 * R < ‖w.1‖ ^ 2 := by nlinarith [Real.sq_sqrt (show 0 ≤ 2 * R by positivity)]
      nlinarith [sq_nonneg ‖w.2‖]
    · have : 2 * R < ‖w.2‖ ^ 2 := by nlinarith [Real.sq_sqrt (show 0 ≤ 2 * R by positivity)]
      nlinarith [sq_nonneg ‖w.1‖]
  have hcase : ∀ a b : EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1)),
      ‖a‖ ≤ r₀ →
      ‖galerkinCutRhs wSrc α K R N t a - galerkinCutRhs wSrc α K R N t b‖ ≤ K_tot * ‖a - b‖ := by
    intro a b ha
    by_cases hb : ‖b‖ ≤ 2 * r₀
    · have ha2 : ‖a‖ ≤ 2 * r₀ := by linarith
      have hsq_diff : |(‖a.1‖ ^ 2 + ‖a.2‖ ^ 2) - (‖b.1‖ ^ 2 + ‖b.2‖ ^ 2)| ≤ 8 * r₀ * ‖a - b‖ := by
        have h1 : |‖a.1‖ ^ 2 - ‖b.1‖ ^ 2| ≤ 4 * r₀ * ‖a - b‖ := by
          rw [show ‖a.1‖ ^ 2 - ‖b.1‖ ^ 2 = (‖a.1‖ + ‖b.1‖) * (‖a.1‖ - ‖b.1‖) by ring, abs_mul,
            abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul (by linarith [norm_fst_le a, norm_fst_le b])
            ((abs_norm_sub_norm_le a.1 b.1).trans (norm_fst_le (a -
              b))) (abs_nonneg _) (by positivity)
        have h2 : |‖a.2‖ ^ 2 - ‖b.2‖ ^ 2| ≤ 4 * r₀ * ‖a - b‖ := by
          rw [show ‖a.2‖ ^ 2 - ‖b.2‖ ^ 2 = (‖a.2‖ + ‖b.2‖) * (‖a.2‖ - ‖b.2‖) by ring, abs_mul,
            abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul (by linarith [norm_snd_le a, norm_snd_le b])
            ((abs_norm_sub_norm_le a.2 b.2).trans (norm_snd_le (a -
              b))) (abs_nonneg _) (by positivity)
        rw [show (‖a.1‖ ^ 2 + ‖a.2‖ ^ 2) - (‖b.1‖ ^ 2 + ‖b.2‖ ^ 2) =
            (‖a.1‖ ^ 2 - ‖b.1‖ ^ 2) + (‖a.2‖ ^ 2 - ‖b.2‖ ^ 2) by ring]
        exact (abs_add_le _ _).trans (by linarith)
      have hcut_ab : |galerkinCut R a - galerkinCut R b| ≤ 8 * r₀ * C_cut * ‖a - b‖ := by
        rw [galerkinCut_apply, galerkinCut_apply]
        exact (hcut_lip _ _).trans
          ((mul_le_mul_of_nonneg_left hsq_diff hC_cut_nn).trans_eq (by ring))
      rw [galerkinCutRhs_apply, galerkinCutRhs_apply,
        show galerkinCut R a • galerkinRhs wSrc α K N t a -
            galerkinCut R b • galerkinRhs wSrc α K N t b =
          (galerkinCut R a - galerkinCut R b) • galerkinRhs wSrc α K N t a +
          galerkinCut R b • (galerkinRhs wSrc α K N t a - galerkinRhs wSrc α K N t b) by
          rw [sub_smul, smul_sub]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (galerkinCut_nonneg R b)]
      have ht1 := mul_le_mul hcut_ab ((hrhs ht).1 a ha2) (norm_nonneg _) (by positivity)
      have ht2 := (mul_le_of_le_one_left (norm_nonneg _) (galerkinCut_le_one R b)).trans
        ((hrhs ht).2 a b ha2 hb)
      have hK_ge : 8 * r₀ * C_cut * B_rhs + K_rhs ≤ K_tot := le_max_right _ _
      nlinarith [norm_nonneg (a - b)]
    · have hb_sq : 2 * R ≤ ‖b.1‖ ^ 2 + ‖b.2‖ ^ 2 := h_gt_sq b fun hle ↦ hb (by linarith)
      rw [galerkinCutRhs_apply (u := b), galerkinCut_eq_zero_of_ge hR hb_sq, zero_smul, sub_zero]
      have hdist : r₀ ≤ ‖a - b‖ := by
        have := norm_sub_norm_le b a; rw [norm_sub_rev] at this; linarith
      calc ‖galerkinCutRhs wSrc α K R N t a‖ ≤ B_rhs := hcut_bd ht a
        _ = (B_rhs / r₀) * r₀ := (div_mul_cancel₀ B_rhs hr₀_pos.ne').symm
        _ ≤ K_tot * ‖a - b‖ := mul_le_mul (le_max_left _ _) hdist hr₀_pos.le hK_tot_nn
  by_cases hu : ‖u‖ ≤ r₀
  · exact hcase u v hu
  · by_cases hv : ‖v‖ ≤ r₀
    · rw [norm_sub_rev, norm_sub_rev u v]; exact hcase v u hv
    · rw [galerkinCutRhs_apply, galerkinCutRhs_apply, galerkinCut_eq_zero_of_ge hR (h_gt_sq u hu),
        galerkinCut_eq_zero_of_ge hR (h_gt_sq v hv), zero_smul, zero_smul, sub_self, norm_zero]
      exact mul_nonneg hK_tot_nn (norm_nonneg _)

/-- Global existence on `Icc a b` for the radially cut-off finite-dimensional Galerkin ODE. -/
theorem galerkinCut_ode_exists {wSrc : ℝ → ℝ} {α K R a b : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (hR : 0 < R)
    (ha : 1 ≤ a) (hab : a ≤ b) (hwSrc_c : ContinuousOn wSrc (Ici 1))
    (hwSrc : ∀ t ≥ 1, |wSrc t| ≤ t ^ (-α)) (N : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1))) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1)),
      u a = u₀ ∧ ∀ t ∈ Icc a b,
        HasDerivWithinAt u (galerkinCutRhs wSrc α K R N t (u t)) (Icc a b) t := by
  have hKlt : K < 1 := by linarith
  obtain ⟨L, K_lip, hbd⟩ := galerkinCutRhs_bound_and_lip hα₀ hα₁ hK₀ hK₁ hR hwSrc N
  let rad : ℝ≥0 := ⟨(L : ℝ) * (b - a) + 1, by positivity⟩
  have hpl : IsPicardLindelof (galerkinCutRhs wSrc α K R N) (tmin := a) (tmax := b)
      ⟨a, ⟨le_rfl, hab⟩⟩ u₀ rad 0 L K_lip :=
    { lipschitzOnWith := fun t ht ↦ (hbd (ha.trans ht.1)).2.lipschitzOnWith
      continuousOn := fun x _ ↦ by
        have hc := continuousOn_galerkinRhs (α := α) (b := b) hKlt ha hwSrc_c N x
        exact ((hc.fst.const_smul (galerkinCut R x)).prodMk
          (hc.snd.const_smul (galerkinCut R x))).congr fun _ _ ↦ rfl
      norm_le := fun t ht x _ ↦ (hbd (ha.trans ht.1)).1 x
      mul_max_le := by
        simp only [sub_self, max_eq_left (sub_nonneg.mpr hab), NNReal.coe_zero, sub_zero]
        exact le_add_of_nonneg_right zero_le_one }
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-! ### 4. Exact Galerkin Energy Differentiation Identities -/

private lemma hasDerivWithinAt_coord {N : ℕ} {S : Set ℝ} {t : ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin (2 * N + 1))} {c' : EuclideanSpace ℝ (Fin (2 * N + 1))}
    (hc : HasDerivWithinAt c c' S t) (i : Fin (2 * N + 1)) :
    HasDerivWithinAt (fun s ↦ c s i) (c' i) S t := by
  let e : EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] (Fin (2 * N + 1) → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (2 * N + 1) ↦ ℝ)).toContinuousLinearMap
  let pr : EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * N + 1) ↦ ℝ) i).comp e
  exact pr.hasFDerivAt.comp_hasDerivWithinAt t hc

/-- Time differentiation of spatial iterated derivatives of `trigEval N (c s)`. -/
theorem hasDerivWithinAt_iteratedDeriv_trigEval {N k : ℕ} {S : Set ℝ} {t : ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin (2 * N + 1))} {c' : EuclideanSpace ℝ (Fin (2 * N + 1))}
    (hc : HasDerivWithinAt c c' S t) (x : ℝ) :
    HasDerivWithinAt (fun s ↦ iteratedDeriv k (trigEval N (c s)) x)
      (iteratedDeriv k (trigEval N c') x) S t := by
  simp_rw [iteratedDeriv_trigEval_eq N k _ x]
  exact HasDerivWithinAt.fun_sum fun i _ ↦
    (hasDerivWithinAt_coord hc i).mul_const (iteratedDeriv k (trigMode i.1) x)

/-- Time differentiation of `∫₀^{2π} (∂_x^k trigEval N (c s))²` via finite bilinear expansion. -/
theorem hasDerivWithinAt_integral_sq_iteratedDeriv_trigEval {N k : ℕ} {S : Set ℝ} {t : ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin (2 * N + 1))} {c' : EuclideanSpace ℝ (Fin (2 * N + 1))}
    (hc : HasDerivWithinAt c c' S t) :
    HasDerivWithinAt
      (fun s ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv k (trigEval N (c s)) x ^ 2)
      (2 * ∫ x in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv k (trigEval N (c t)) x * iteratedDeriv k (trigEval N c') x) S t := by
  have hm_c : ∀ m, Continuous (iteratedDeriv k (trigMode m)) := fun m ↦
    ((contDiff_trigMode m).of_le le_top).continuous_iteratedDeriv' k
  have hbilin : ∀ u v : EuclideanSpace ℝ (Fin (2 * N + 1)),
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv k (trigEval N u) x * iteratedDeriv k (trigEval N v) x) =
      ∑ i : Fin (2 * N + 1), ∑ j : Fin (2 * N + 1), u i * v j *
        (∫ x in (0 : ℝ)..(2 * Real.pi),
          iteratedDeriv k (trigMode i.1) x * iteratedDeriv k (trigMode j.1) x) := fun u v ↦ by
    have hfn : (fun x ↦ iteratedDeriv k (trigEval N u) x * iteratedDeriv k (trigEval N v) x) =
        fun x ↦ ∑ i : Fin (2 * N + 1), ∑ j : Fin (2 * N + 1),
          (u i * v j) * (iteratedDeriv k (trigMode i.1) x * iteratedDeriv k (trigMode j.1) x) := by
      ext x; simp only [iteratedDeriv_trigEval_eq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfn, intervalIntegral.integral_finsetSum (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
        (s := (Finset.univ : Finset (Fin (2 * N + 1))))
        (f := fun i x ↦ ∑ j : Fin (2 * N + 1),
          (u i * v j) * (iteratedDeriv k (trigMode i.1) x * iteratedDeriv k (trigMode j.1) x))
        fun i _ ↦ (continuous_finsetSum _ fun j _ ↦
          continuous_const.mul ((hm_c i.1).mul (hm_c j.1))).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun j _ ↦
        (continuous_const.mul ((hm_c i.1).mul (hm_c j.1))).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
  have hsq_eq : (fun s ↦ ∫ x in (0 : ℝ)..(2 * Real.pi),
      iteratedDeriv k (trigEval N (c s)) x ^ 2) = fun s ↦
      ∑ i : Fin (2 * N + 1), ∑ j : Fin (2 * N + 1), c s i * c s j *
        (∫ x in (0 : ℝ)..(2 * Real.pi),
          iteratedDeriv k (trigMode i.1) x * iteratedDeriv k (trigMode j.1) x) := by
    ext s; simp_rw [sq]; exact hbilin (c s) (c s)
  rw [hsq_eq, hbilin (c t) c']
  have hd_sum : HasDerivWithinAt (fun s ↦
      ∑ i : Fin (2 * N + 1), ∑ j : Fin (2 * N + 1), c s i * c s j *
        (∫ x in (0 : ℝ)..(2 * Real.pi),
          iteratedDeriv k (trigMode i.1) x * iteratedDeriv k (trigMode j.1) x))
      (∑ i : Fin (2 * N + 1), ∑ j : Fin (2 * N + 1), (c' i * c t j + c t i * c' j) *
        (∫ x in (0 : ℝ)..(2 * Real.pi),
          iteratedDeriv k (trigMode i.1) x * iteratedDeriv k (trigMode j.1) x)) S t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
      ((hasDerivWithinAt_coord hc i).mul (hasDerivWithinAt_coord hc j)).mul_const _
  refine hd_sum.congr_deriv ?_
  set M : Fin (2 * N + 1) → Fin (2 * N + 1) → ℝ := fun i j ↦
    ∫ x in (0 : ℝ)..(2 * Real.pi),
      iteratedDeriv k (trigMode i.1) x * iteratedDeriv k (trigMode j.1) x
  have hM_sym : ∀ i j, M i j = M j i := fun i j ↦
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have h1 : (∑ i : Fin (2 * N + 1), ∑ j : Fin (2 * N + 1), (c' i * c t j + c t i * c' j) * M i j) =
      (∑ i, ∑ j, c' i * c t j * M i j) + ∑ i, ∑ j, c t i * c' j * M i j := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  have h2 : (∑ i : Fin (2 * N + 1), ∑ j : Fin (2 * N + 1), c' i * c t j * M i j) =
      ∑ i, ∑ j, c t i * c' j * M i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hM_sym j i]; ring
  rw [h1, h2, ← two_mul]

/-- Self-adjointness of `trigProj N` against `iteratedDeriv k (trigEval N c)`. -/
theorem integral_iteratedDeriv_trigEval_mul_smul_trigCoeffVec {N k : ℕ} (χ : ℝ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) {F : ℝ → ℝ}
    (hF_per : Function.Periodic F (2 * Real.pi)) (hF_reg : ContDiff ℝ k F) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      iteratedDeriv k (trigEval N c) x *
        iteratedDeriv k (trigEval N (χ • trigCoeffVec N F)) x) =
      χ * ∫ x in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv k (trigEval N c) x * iteratedDeriv k F x := by
  have hsmul : trigEval N (χ • trigCoeffVec N F) = fun x ↦ χ * trigProj N F x := by
    ext x
    simp only [trigEval_apply, PiLp.smul_apply, smul_eq_mul, trigCoeffVec_apply, trigProj_apply]
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun m ↦ χ * (trigCoeff F m * trigMode m x))
      (2 * N + 1)]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsmul]
  have hid : (fun x ↦ iteratedDeriv k (trigEval N c) x *
      iteratedDeriv k (fun y ↦ χ * trigProj N F y) x) =
      fun x ↦ χ * (trigProj N (iteratedDeriv k F) x * iteratedDeriv k (trigEval N c) x) := by
    ext x; rw [iteratedDeriv_const_mul_field, iteratedDeriv_trigProj k N hF_per hF_reg]; ring
  obtain ⟨d, hd⟩ := iteratedDeriv_trigEval_mem_range k N c
  rw [hid, intervalIntegral.integral_const_mul, ← hd,
    integral_trigProj_mul_trigEval N (hF_reg.continuous_iteratedDeriv' k) d]
  congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

/-- Exact time derivative of `symmH2Sq` along a (possibly cut-off) Galerkin ODE trajectory. -/
theorem hasDerivWithinAt_symmH2Sq_galerkin {wSrc : ℝ → ℝ} {α K χ : ℝ} (hK : K < 1) {N : ℕ}
    {S : Set ℝ} {t : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1))}
    (hu : HasDerivWithinAt u (χ • galerkinRhs wSrc α K N t (u t)) S t) :
    HasDerivWithinAt (fun s ↦ symmH2Sq (trigEval N (u s).1) (trigEval N (u s).2))
      (2 * χ * ∑ k ∈ Finset.range 3, ∫ x in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv k (trigEval N (u t).1) x *
          iteratedDeriv k (symmF wSrc α K t (trigEval N (u t).1) (trigEval N (u t).2)) x +
        iteratedDeriv k (trigEval N (u t).2) x *
          iteratedDeriv k (symmG wSrc α K t (trigEval N (u t).1) (trigEval N (u t).2)) x) S t := by
  set w := trigEval N (u t).1; set z := trigEval N (u t).2
  have hF_per := periodic_symmF wSrc α K t (periodic_trigEval N (u t).1)
    (periodic_trigEval N (u t).2)
  have hG_per := periodic_symmG wSrc α K t (periodic_trigEval N (u t).1)
    (periodic_trigEval N (u t).2)
  have hF_inf := contDiff_infty_symmF wSrc α hK t ((contDiff_trigEval N (u t).1).of_le le_top)
    ((contDiff_trigEval N (u t).2).of_le le_top)
  have hG_inf := contDiff_infty_symmG wSrc α hK t ((contDiff_trigEval N (u t).1).of_le le_top)
    ((contDiff_trigEval N (u t).2).of_le le_top)
  have hrew : (fun s ↦ symmH2Sq (trigEval N (u s).1) (trigEval N (u s).2)) = fun s ↦
      ∑ k ∈ Finset.range 3,
        ((∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv k (trigEval N (u s).1) x ^ 2) +
         (∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv k (trigEval N (u s).2) x ^ 2)) := by
    ext s; simp only [symmH2Sq_apply, periodicL2Sq_apply]
  rw [hrew]
  refine (HasDerivWithinAt.fun_sum fun k _ ↦
    (hasDerivWithinAt_integral_sq_iteratedDeriv_trigEval (k := k) hu.fst).add
      (hasDerivWithinAt_integral_sq_iteratedDeriv_trigEval (k := k) hu.snd)).congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hFk : ContDiff ℝ k (symmF wSrc α K t w z) := hF_inf.of_le (by exact_mod_cast le_top)
  have hGk : ContDiff ℝ k (symmG wSrc α K t w z) := hG_inf.of_le (by exact_mod_cast le_top)
  simp only [Prod.smul_fst, Prod.smul_snd, galerkinRhs_apply]
  rw [integral_iteratedDeriv_trigEval_mul_smul_trigCoeffVec χ (u t).1 hF_per hFk,
    integral_iteratedDeriv_trigEval_mul_smul_trigCoeffVec χ (u t).2 hG_per hGk]
  have hi1 : IntervalIntegrable (fun x ↦ iteratedDeriv k w x *
      iteratedDeriv k (symmF wSrc α K t w z) x) volume 0 (2 * Real.pi) :=
    ((((contDiff_trigEval N (u t).1).of_le le_top).continuous_iteratedDeriv' k).mul
      (hFk.continuous_iteratedDeriv' k)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x ↦ iteratedDeriv k z x *
      iteratedDeriv k (symmG wSrc α K t w z) x) volume 0 (2 * Real.pi) :=
    ((((contDiff_trigEval N (u t).2).of_le le_top).continuous_iteratedDeriv' k).mul
      (hGk.continuous_iteratedDeriv' k)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2]; ring

/-- Exact time derivative of `symmH5Sq` along a (possibly cut-off) Galerkin ODE trajectory. -/
theorem hasDerivWithinAt_symmH5Sq_galerkin {wSrc : ℝ → ℝ} {α K χ : ℝ} (hK : K < 1) {N : ℕ}
    {S : Set ℝ} {t : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1))}
    (hu : HasDerivWithinAt u (χ • galerkinRhs wSrc α K N t (u t)) S t) :
    HasDerivWithinAt (fun s ↦ symmH5Sq (trigEval N (u s).1) (trigEval N (u s).2))
      (2 * χ * ((∫ x in (0 : ℝ)..(2 * Real.pi),
          trigEval N (u t).1 x * symmF wSrc α K t (trigEval N (u t).1) (trigEval N (u t).2) x +
          trigEval N (u t).2 x * symmG wSrc α K t (trigEval N (u t).1) (trigEval N (u t).2) x) +
        (∫ x in (0 : ℝ)..(2 * Real.pi),
          iteratedDeriv 5 (trigEval N (u t).1) x *
            iteratedDeriv 5 (symmF wSrc α K t (trigEval N (u t).1) (trigEval N (u t).2)) x +
          iteratedDeriv 5 (trigEval N (u t).2) x *
            iteratedDeriv 5 (symmG wSrc α K t (trigEval N (u t).1) (trigEval N (u t).2)) x)))
      S t := by
  set w := trigEval N (u t).1; set z := trigEval N (u t).2
  have hF_per := periodic_symmF wSrc α K t (periodic_trigEval N (u t).1)
    (periodic_trigEval N (u t).2)
  have hG_per := periodic_symmG wSrc α K t (periodic_trigEval N (u t).1)
    (periodic_trigEval N (u t).2)
  have hF_inf := contDiff_infty_symmF wSrc α hK t ((contDiff_trigEval N (u t).1).of_le le_top)
    ((contDiff_trigEval N (u t).2).of_le le_top)
  have hG_inf := contDiff_infty_symmG wSrc α hK t ((contDiff_trigEval N (u t).1).of_le le_top)
    ((contDiff_trigEval N (u t).2).of_le le_top)
  have hF0 : ContDiff ℝ 0 (symmF wSrc α K t w z) := hF_inf.of_le (by norm_num)
  have hG0 : ContDiff ℝ 0 (symmG wSrc α K t w z) := hG_inf.of_le (by norm_num)
  have hF5 : ContDiff ℝ 5 (symmF wSrc α K t w z) := hF_inf.of_le (by norm_num)
  have hG5 : ContDiff ℝ 5 (symmG wSrc α K t w z) := hG_inf.of_le (by norm_num)
  have hrew : (fun s ↦ symmH5Sq (trigEval N (u s).1) (trigEval N (u s).2)) = fun s ↦
      ((∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 0 (trigEval N (u s).1) x ^ 2) +
       (∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 5 (trigEval N (u s).1) x ^ 2)) +
      ((∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 0 (trigEval N (u s).2) x ^ 2) +
       (∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 5 (trigEval N (u s).2) x ^ 2)) := by
    ext s
    rw [symmH5Sq_apply, periodicHmSq_eq_of_contDiff 5 (periodic_trigEval N (u s).1)
        ((contDiff_trigEval N (u s).1).of_le le_top),
      periodicHmSq_eq_of_contDiff 5 (periodic_trigEval N (u s).2)
        ((contDiff_trigEval N (u s).2).of_le le_top)]
    simp only [iteratedDeriv_zero]
  rw [hrew]
  refine (((hasDerivWithinAt_integral_sq_iteratedDeriv_trigEval (k := 0) hu.fst).add
    (hasDerivWithinAt_integral_sq_iteratedDeriv_trigEval (k := 5) hu.fst)).add
    ((hasDerivWithinAt_integral_sq_iteratedDeriv_trigEval (k := 0) hu.snd).add
      (hasDerivWithinAt_integral_sq_iteratedDeriv_trigEval (k := 5) hu.snd))).congr_deriv ?_
  simp only [Prod.smul_fst, Prod.smul_snd, galerkinRhs_apply]
  rw [integral_iteratedDeriv_trigEval_mul_smul_trigCoeffVec (k := 0) χ (u t).1 hF_per hF0,
    integral_iteratedDeriv_trigEval_mul_smul_trigCoeffVec (k := 5) χ (u t).1 hF_per hF5,
    integral_iteratedDeriv_trigEval_mul_smul_trigCoeffVec (k := 0) χ (u t).2 hG_per hG0,
    integral_iteratedDeriv_trigEval_mul_smul_trigCoeffVec (k := 5) χ (u t).2 hG_per hG5]
  simp only [iteratedDeriv_zero]
  have hi0F : IntervalIntegrable (fun x ↦ w x * symmF wSrc α K t w z x) volume 0 (2 * Real.pi) :=
    ((contDiff_trigEval N (u t).1).continuous.mul hF_inf.continuous).intervalIntegrable _ _
  have hi0G : IntervalIntegrable (fun x ↦ z x * symmG wSrc α K t w z x) volume 0 (2 * Real.pi) :=
    ((contDiff_trigEval N (u t).2).continuous.mul hG_inf.continuous).intervalIntegrable _ _
  have hi5F : IntervalIntegrable (fun x ↦ iteratedDeriv 5 w x *
      iteratedDeriv 5 (symmF wSrc α K t w z) x) volume 0 (2 * Real.pi) :=
    ((((contDiff_trigEval N (u t).1).of_le le_top).continuous_iteratedDeriv' 5).mul
      (hF5.continuous_iteratedDeriv' 5)).intervalIntegrable _ _
  have hi5G : IntervalIntegrable (fun x ↦ iteratedDeriv 5 z x *
      iteratedDeriv 5 (symmG wSrc α K t w z) x) volume 0 (2 * Real.pi) :=
    ((((contDiff_trigEval N (u t).2).of_le le_top).continuous_iteratedDeriv' 5).mul
      (hG5.continuous_iteratedDeriv' 5)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi0F hi0G, intervalIntegral.integral_add hi5F hi5G]; ring

/-! ### 5. Contraction Bounds and Un-Cut Galerkin Existence Theorems -/

/-- Galerkin projection contracts `symmH2Sq` on `IsPeriodicSobolev 5` functions. -/
theorem symmH2Sq_trigProj_le (N : ℕ) {w₀ z₀ : ℝ → ℝ}
    (hw₀ : IsPeriodicSobolev 5 w₀) (hz₀ : IsPeriodicSobolev 5 z₀) :
    symmH2Sq (trigProj N w₀) (trigProj N z₀) ≤ symmH2Sq w₀ z₀ := by
  have hw_per : Function.Periodic w₀ (2 * Real.pi) := (isPeriodicSobolev_iff 5 w₀).mp hw₀ |>.2.1
  have hz_per : Function.Periodic z₀ (2 * Real.pi) := (isPeriodicSobolev_iff 5 z₀).mp hz₀ |>.2.1
  have hw3 : ContDiff ℝ 3 w₀ := contDiff_three_of_isPeriodicSobolev_five hw₀
  have hz3 : ContDiff ℝ 3 z₀ := contDiff_three_of_isPeriodicSobolev_five hz₀
  rw [symmH2Sq_apply, symmH2Sq_apply]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk3 : k ≤ 3 := by have := Finset.mem_range.mp hk; omega
  have hwk : ContDiff ℝ k w₀ := hw3.of_le (by exact_mod_cast hk3)
  have hzk : ContDiff ℝ k z₀ := hz3.of_le (by exact_mod_cast hk3)
  rw [periodicL2Sq_apply, periodicL2Sq_apply, periodicL2Sq_apply, periodicL2Sq_apply,
    iteratedDeriv_trigProj k N hw_per hwk, iteratedDeriv_trigProj k N hz_per hzk]
  exact add_le_add (integral_sq_trigProj_le N (hwk.continuous_iteratedDeriv' k))
    (integral_sq_trigProj_le N (hzk.continuous_iteratedDeriv' k))

/-- Galerkin projection contracts `symmH5Sq` on `IsPeriodicSobolev 5` functions. -/
theorem symmH5Sq_trigProj_le (N : ℕ) {w₀ z₀ : ℝ → ℝ}
    (hw₀ : IsPeriodicSobolev 5 w₀) (hz₀ : IsPeriodicSobolev 5 z₀) :
    symmH5Sq (trigProj N w₀) (trigProj N z₀) ≤ symmH5Sq w₀ z₀ := by
  rw [symmH5Sq_apply, symmH5Sq_apply]
  exact add_le_add (periodicHmSq_trigProj_le 5 N hw₀) (periodicHmSq_trigProj_le 5 N hz₀)

/-- Squared Euclidean norm of Galerkin coefficients is bounded by `symmH5Sq`. -/
theorem norm_sq_add_le_symmH5Sq (N : ℕ)
    (u : EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1))) :
    ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 ≤ symmH5Sq (trigEval N u.1) (trigEval N u.2) := by
  rw [← integral_sq_trigEval N u.1, ← integral_sq_trigEval N u.2, symmH5Sq_apply]
  have h1 : (∫ x in (0 : ℝ)..(2 * Real.pi), trigEval N u.1 x ^ 2) ≤
      periodicHmSq 5 (trigEval N u.1) := by
    simpa only [iteratedDeriv_zero] using integral_sq_iteratedDeriv_le_periodicHmSq
      (m := 5) (k := 0) (by norm_num) (periodic_trigEval N u.1)
      ((contDiff_trigEval N u.1).of_le le_top)
  have h2 : (∫ x in (0 : ℝ)..(2 * Real.pi), trigEval N u.2 x ^ 2) ≤
      periodicHmSq 5 (trigEval N u.2) := by
    simpa only [iteratedDeriv_zero] using integral_sq_iteratedDeriv_le_periodicHmSq
      (m := 5) (k := 0) (by norm_num) (periodic_trigEval N u.2)
      ((contDiff_trigEval N u.2).of_le le_top)
  exact add_le_add h1 h2

private lemma hasDerivWithinAt_symmH5Sq_add_one_galerkin {wSrc : ℝ → ℝ} {α K χ : ℝ}
    (hK : K < 1) {N : ℕ} {S : Set ℝ} {t : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1))}
    (hu : HasDerivWithinAt u (χ • galerkinRhs wSrc α K N t (u t)) S t) :
    HasDerivWithinAt (fun s ↦ symmH5Sq (trigEval N (u s).1) (trigEval N (u s).2) + 1)
      (2 * χ * ((∫ x in (0 : ℝ)..(2 * Real.pi),
          trigEval N (u t).1 x * symmF wSrc α K t (trigEval N (u t).1) (trigEval N (u t).2) x +
          trigEval N (u t).2 x * symmG wSrc α K t (trigEval N (u t).1) (trigEval N (u t).2) x) +
        (∫ x in (0 : ℝ)..(2 * Real.pi),
          iteratedDeriv 5 (trigEval N (u t).1) x *
            iteratedDeriv 5 (symmF wSrc α K t (trigEval N (u t).1) (trigEval N (u t).2)) x +
          iteratedDeriv 5 (trigEval N (u t).2) x *
            iteratedDeriv 5 (symmG wSrc α K t (trigEval N (u t).1) (trigEval N (u t).2)) x)))
      S t :=
  (hasDerivWithinAt_symmH5Sq_galerkin hK hu).add_const 1

/-- Un-cut local Galerkin ODE existence on `[t₀, b]` via the superlinear `H⁵` Riccati bound. -/
theorem galerkin_exists_superlinear {α K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) :
    ∃ C_loc : ℝ, 0 < C_loc ∧ ∀ {wSrc : ℝ → ℝ}, ContinuousOn wSrc (Ici 1) →
      (∀ t ≥ 1, |wSrc t| ≤ t ^ (-α)) →
      ∀ {t₀ b M₅ : ℝ}, 1 ≤ t₀ → t₀ ≤ b → 0 ≤ M₅ → b ≤ t₀ + 1 / (C_loc * (M₅ + 1) ^ 3) →
      ∀ {w₀ z₀ : ℝ → ℝ}, IsPeriodicSobolev 5 w₀ → IsPeriodicSobolev 5 z₀ →
      symmH5Sq w₀ z₀ ≤ M₅ → ∀ N : ℕ,
      ∃ u : ℝ → EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1)),
        u t₀ = (trigCoeffVec N w₀, trigCoeffVec N z₀) ∧
        (∀ t ∈ Icc t₀ b, HasDerivWithinAt u (galerkinRhs wSrc α K N t (u t)) (Icc t₀ b) t) ∧
        (∀ t ∈ Icc t₀ b, symmH5Sq (trigEval N (u t).1) (trigEval N (u t).2) + 1 ≤
          2 * (M₅ + 1)) := by
  have hKlt : K < 1 := by linarith
  obtain ⟨C_sup, hC_sup_pos, hsup⟩ := symm_superlinear_h5_energy_inner_bound hα₀ hα₁ hK₀ hK₁
  refine ⟨8 * C_sup, by positivity, fun {wSrc} hwSrc_c hwSrc {t₀ b M₅} ht₀ htb _ hb_le
      {w₀ z₀} hw₀ hz₀ hH5 N ↦ ?_⟩
  set R : ℝ := 2 * (M₅ + 1)
  have hR_pos : 0 < R := by positivity
  obtain ⟨u, hu₀, hu_d⟩ := galerkinCut_ode_exists hα₀ hα₁ hK₀ hK₁ hR_pos ht₀ htb hwSrc_c hwSrc N
    (trigCoeffVec N w₀, trigCoeffVec N z₀)
  let E : ℝ → ℝ := fun s ↦ symmH5Sq (trigEval N (u s).1) (trigEval N (u s).2) + 1
  have hE_bd : ∀ t ∈ Icc t₀ b, E t ≤ 2 * (M₅ + 1) := by
    refine riccati_quartic_hasDerivWithinAt_Icc (C := 2 * C_sup) (M := M₅ + 1) (E := E)
      (by positivity) (by linarith) ?_ (fun t _ ↦ by
        have hnn := symmH5Sq_nonneg (trigEval N (u t).1) (trigEval N (u t).2)
        change 1 ≤ symmH5Sq (trigEval N (u t).1) (trigEval N (u t).2) + 1; linarith)
      (fun t ht ↦ hasDerivWithinAt_symmH5Sq_add_one_galerkin hKlt (hu_d t ht)) (fun t ht ↦ ?_) ?_
    · dsimp only [E]
      rw [hu₀, trigEval_trigCoeffVec_eq_trigProj, trigEval_trigCoeffVec_eq_trigProj]
      linarith [symmH5Sq_trigProj_le N hw₀ hz₀]
    · have hinner := hsup (ht₀.trans ht.1) (hwSrc t (ht₀.trans ht.1))
        (periodic_trigEval N (u t).1) (periodic_trigEval N (u t).2)
        ((contDiff_trigEval N (u t).1).of_le le_top) ((contDiff_trigEval N (u t).2).of_le le_top)
      have hcut_nn := galerkinCut_nonneg R (u t)
      have hcut_le := galerkinCut_le_one R (u t)
      have hrhs_nn : 0 ≤ C_sup * (symmH5Sq (trigEval N (u t).1) (trigEval N (u t).2) + 1) ^ 4 := by
        have := symmH5Sq_nonneg (trigEval N (u t).1) (trigEval N (u t).2); positivity
      have h1 := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 2 * galerkinCut R (u t))
      have h2 := mul_le_mul_of_nonneg_right (by linarith : 2 * galerkinCut R (u t) ≤ 2 * 1) hrhs_nn
      change 2 * galerkinCut R (u t) * _ ≤
        2 * C_sup * (symmH5Sq (trigEval N (u t).1) (trigEval N (u t).2) + 1) ^ 4
      linarith
    · have hsub : b - t₀ ≤ 1 / (8 * C_sup * (M₅ + 1) ^ 3) := by linarith
      calc 3 * (2 * C_sup) * (b - t₀) * (M₅ + 1) ^ 3
          ≤ 3 * (2 * C_sup) * (1 / (8 * C_sup * (M₅ + 1) ^ 3)) * (M₅ + 1) ^ 3 := by
            have hnn : 0 ≤ (M₅ + 1) ^ 3 := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 3 * (2 * C_sup))]
        _ = 3 / 4 := by field_simp [hC_sup_pos.ne', (by positivity : (M₅ + 1) ^ 3 ≠ 0)]; ring
        _ ≤ 7 / 8 := by norm_num
  refine ⟨u, hu₀, fun t ht ↦ ?_, hE_bd⟩
  have hcut1 : galerkinCut R (u t) = 1 := galerkinCut_eq_one_of_le hR_pos
    ((norm_sq_add_le_symmH5Sq N (u t)).trans (by have := hE_bd t ht; dsimp [E] at this; linarith))
  simpa only [galerkinCutRhs_apply, hcut1, one_smul] using hu_d t ht

/-- Un-cut finite-time `[1, T₀]` small-data Galerkin ODE existence with uniform `H²` and `H⁵`
control. -/
theorem galerkin_exists_small_h2 {α K T₀ δ_target : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (hT₀ : 1 ≤ T₀) (hδ₀ : 0 < δ_target) (hδ₁ : δ_target ≤ 1) :
    ∃ (η₁ C_tame : ℝ), 0 < η₁ ∧ 0 < C_tame ∧ ∀ {wSrc : ℝ → ℝ}, ContinuousOn wSrc (Ici 1) →
      (∀ t ≥ 1, |wSrc t| ≤ t ^ (-α)) →
      ∀ {w₀ z₀ : ℝ → ℝ}, IsPeriodicSobolev 5 w₀ → IsPeriodicSobolev 5 z₀ →
      symmH2Sq w₀ z₀ ≤ η₁ ^ 2 → ∀ N : ℕ,
      ∃ u : ℝ → EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1)),
        u 1 = (trigCoeffVec N w₀, trigCoeffVec N z₀) ∧
        (∀ t ∈ Icc 1 T₀, HasDerivWithinAt u (galerkinRhs wSrc α K N t (u t)) (Icc 1 T₀) t) ∧
        (∀ t ∈ Icc 1 T₀, symmH2Sq (trigEval N (u t).1) (trigEval N (u t).2) ≤ δ_target ^ 2) ∧
        (∀ t ∈ Icc 1 T₀, symmH5Sq (trigEval N (u t).1) (trigEval N (u t).2) + 1 ≤
          (symmH5Sq w₀ z₀ + 1) * Real.exp (C_tame * 32 * (T₀ - 1))) := by
  have hKlt : K < 1 := by linarith
  obtain ⟨C_h2, hC_h2_pos, hh2⟩ := symm_h2_energy_inner_bound hα₀ hα₁ hK₀ hK₁
  obtain ⟨C_t, _, htame⟩ := symm_tame_h5_energy_inner_bound hα₀ hα₁ hK₀ hK₁
  set η₁ : ℝ := δ_target / (2 * Real.exp (C_h2 * (T₀ - 1)))
  have hη₁_pos : 0 < η₁ := by positivity
  refine ⟨η₁, 2 * C_t, hη₁_pos, by positivity, fun {wSrc} hwSrc_c hwSrc {w₀ z₀} hw₀ hz₀ hH2₀ N ↦ ?_⟩
  set R : ℝ := (symmH5Sq w₀ z₀ + 1) * Real.exp (2 * C_t * 32 * (T₀ - 1))
  have hR_pos : 0 < R := mul_pos (by linarith [symmH5Sq_nonneg w₀ z₀]) (Real.exp_pos _)
  obtain ⟨u, hu₀, hu_d⟩ := galerkinCut_ode_exists hα₀ hα₁ hK₀ hK₁ hR_pos le_rfl hT₀ hwSrc_c hwSrc N
    (trigCoeffVec N w₀, trigCoeffVec N z₀)
  let E2 : ℝ → ℝ := fun s ↦ symmH2Sq (trigEval N (u s).1) (trigEval N (u s).2)
  let E2' : ℝ → ℝ := fun t ↦ 2 * galerkinCut R (u t) * ∑ k ∈ Finset.range 3,
    ∫ x in (0 : ℝ)..(2 * Real.pi),
      iteratedDeriv k (trigEval N (u t).1) x *
        iteratedDeriv k (symmF wSrc α K t (trigEval N (u t).1) (trigEval N (u t).2)) x +
      iteratedDeriv k (trigEval N (u t).2) x *
        iteratedDeriv k (symmG wSrc α K t (trigEval N (u t).1) (trigEval N (u t).2)) x
  have hE2_d : ∀ t ∈ Icc 1 T₀, HasDerivWithinAt E2 (E2' t) (Icc 1 T₀) t := fun t ht ↦
    hasDerivWithinAt_symmH2Sq_galerkin hKlt (hu_d t ht)
  have hE2_cont : ContinuousOn E2 (Icc 1 T₀) := fun t ht ↦ (hE2_d t ht).continuousWithinAt
  have hE2_init : E2 1 ≤ η₁ ^ 2 := by
    dsimp only [E2]; rw [hu₀, trigEval_trigCoeffVec_eq_trigProj, trigEval_trigCoeffVec_eq_trigProj]
    exact (symmH2Sq_trigProj_le N hw₀ hz₀).trans hH2₀
  have hη_exp : η₁ ^ 2 * Real.exp (2 * C_h2 * (T₀ - 1)) = δ_target ^ 2 / 4 := by
    dsimp only [η₁]; rw [div_pow, mul_pow, ← Real.exp_nat_mul]
    have hne : Real.exp (2 * C_h2 * (T₀ - 1)) ≠ 0 := (Real.exp_pos _).ne'
    rw [show (2 : ℕ) * (C_h2 * (T₀ - 1)) = 2 * C_h2 * (T₀ - 1) by ring]
    field_simp [hne]; ring
  have hE2_bd : ∀ t ∈ Icc 1 T₀, E2 t ≤ δ_target ^ 2 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₁, ht₁, hgt⟩ := hnot
    let Sbad : Set ℝ := Icc 1 T₀ ∩ E2 ⁻¹' Ici (δ_target ^ 2)
    have hSbad_ne : Sbad.Nonempty := ⟨t₁, ht₁, hgt.le⟩
    have hSbad_bdd : BddBelow Sbad := ⟨1, fun _ hs ↦ hs.1.1⟩
    set tstar : ℝ := sInf Sbad
    have hSbad_closed : IsClosed Sbad :=
      hE2_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have htstar_mem : tstar ∈ Sbad := hSbad_closed.csInf_mem hSbad_ne hSbad_bdd
    have hsub : Icc 1 tstar ⊆ Icc 1 T₀ := fun s hs ↦ ⟨hs.1, hs.2.trans htstar_mem.1.2⟩
    have hle_on : ∀ s ∈ Icc 1 tstar, E2 s ≤ δ_target ^ 2 := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · by_contra hgt'
        push Not at hgt'
        have hlt1 : 1 < tstar := by
          by_contra hle1
          have heq : tstar = 1 := le_antisymm (not_lt.mp hle1) htstar_mem.1.1
          rw [heq] at hgt'
          have hexp1 : 1 ≤ Real.exp (2 * C_h2 * (T₀ - 1)) := Real.one_le_exp (by positivity)
          nlinarith [sq_pos_of_pos hδ₀, sq_nonneg η₁]
        have hopen : (E2 ⁻¹' Ioi (δ_target ^ 2)) ∈ nhdsWithin tstar (Icc 1 T₀) :=
          (hE2_cont tstar htstar_mem.1).eventually (Ioi_mem_nhds hgt')
        rw [Metric.mem_nhdsWithin_iff] at hopen
        obtain ⟨ε, hε, hball⟩ := hopen
        set s₀ := max 1 (tstar - ε / 2)
        have hs₀_mem : s₀ ∈ Icc 1 T₀ :=
          ⟨le_max_left _ _, (max_le htstar_mem.1.1 (by linarith)).trans htstar_mem.1.2⟩
        have hs₀_dist : s₀ ∈ Metric.ball tstar ε := by
          rw [Metric.mem_ball, Real.dist_eq,
            abs_of_nonpos (sub_nonpos.mpr (max_le htstar_mem.1.1 (by linarith)))]
          have : tstar - ε / 2 ≤ s₀ := le_max_right _ _; linarith
        have hs₀_bad : s₀ ∈ Sbad := ⟨hs₀_mem, le_of_lt (hball ⟨hs₀_dist, hs₀_mem⟩)⟩
        exact not_lt_of_ge (csInf_le hSbad_bdd hs₀_bad) (max_lt hlt1 (by linarith))
      · by_contra hgt'
        push Not at hgt'
        exact not_lt_of_ge (csInf_le hSbad_bdd ⟨hsub hs, hgt'.le⟩) hlt
    have hgron := gronwall_hasDerivWithinAt_Icc (a := 1) (b := tstar) (K := 2 * C_h2) (E := E2)
      (E' := E2') (fun t ht ↦ (hE2_d t (hsub ht)).mono hsub) (fun t ht ↦ by
        have h1 : E2 t ≤ 1 := (hle_on t ht).trans (by nlinarith)
        have hinner := hh2 ht.1 (hwSrc t ht.1) (periodic_trigEval N (u t).1)
          (periodic_trigEval N (u t).2) ((contDiff_trigEval N (u t).1).of_le le_top)
          ((contDiff_trigEval N (u t).2).of_le le_top) h1
        have hcut_nn := galerkinCut_nonneg R (u t)
        have hcut_le := galerkinCut_le_one R (u t)
        have hE2_nn : 0 ≤ E2 t := symmH2Sq_nonneg _ _
        have hmul1 := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 2 * galerkinCut R (u t))
        have hmul2 := mul_le_mul_of_nonneg_right
          (by linarith : 2 * galerkinCut R (u t) ≤ 2 * 1) (by positivity : 0 ≤ C_h2 * E2 t)
        change 2 * galerkinCut R (u t) * _ ≤ 2 * C_h2 * E2 t
        linarith) tstar ⟨htstar_mem.1.1, le_rfl⟩
    have hexp_le : Real.exp (2 * C_h2 * (tstar - 1)) ≤ Real.exp (2 * C_h2 * (T₀ - 1)) :=
      Real.exp_le_exp.mpr (by nlinarith [htstar_mem.1.2])
    have hcontra : E2 tstar ≤ δ_target ^ 2 / 4 := calc
      E2 tstar ≤ E2 1 * Real.exp (2 * C_h2 * (tstar - 1)) := hgron
      _ ≤ η₁ ^ 2 * Real.exp (2 * C_h2 * (T₀ - 1)) :=
        mul_le_mul hE2_init hexp_le (Real.exp_nonneg _) (sq_nonneg _)
      _ = δ_target ^ 2 / 4 := hη_exp
    have hmem2 : δ_target ^ 2 ≤ E2 tstar := htstar_mem.2
    have hpos_d : 0 < δ_target ^ 2 := sq_pos_of_pos hδ₀
    linarith
  let E5 : ℝ → ℝ := fun s ↦ symmH5Sq (trigEval N (u s).1) (trigEval N (u s).2) + 1
  have hE5_bd : ∀ t ∈ Icc 1 T₀, E5 t ≤ R := fun t ht ↦ by
    have hgron := gronwall_hasDerivWithinAt_Icc (a := 1) (b := T₀) (K := 2 * C_t * 32) (E := E5)
      (fun s hs ↦ hasDerivWithinAt_symmH5Sq_add_one_galerkin hKlt (hu_d s hs)) (fun s hs ↦ by
        have hs_h2 : symmH2Sq (trigEval N (u s).1) (trigEval N (u s).2) ≤ 1 ^ 2 := by
          rw [one_pow]; exact (hE2_bd s hs).trans (by nlinarith)
        have hinner := htame hs.1 (hwSrc s hs.1) zero_le_one (periodic_trigEval N (u s).1)
          (periodic_trigEval N (u s).2) ((contDiff_trigEval N (u s).1).of_le le_top)
          ((contDiff_trigEval N (u s).2).of_le le_top) hs_h2
        have hcut_nn := galerkinCut_nonneg R (u s)
        have hcut_le := galerkinCut_le_one R (u s)
        have hE5_nn : 0 ≤ E5 s := by
          linarith [symmH5Sq_nonneg (trigEval N (u s).1) (trigEval N (u s).2)]
        have h32 : (1 + 1 : ℝ) ^ 5 = 32 := by norm_num
        rw [h32] at hinner
        have hmul1 := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 2 * galerkinCut R (u s))
        have hmul2 := mul_le_mul_of_nonneg_right
          (by linarith : 2 * galerkinCut R (u s) ≤ 2 * 1) (by positivity : 0 ≤ C_t * 32 * E5 s)
        change 2 * galerkinCut R (u s) * _ ≤ 2 * C_t * 32 * E5 s
        linarith) t ht
    have hinit : E5 1 ≤ symmH5Sq w₀ z₀ + 1 := by
      dsimp only [E5]; rw [hu₀, trigEval_trigCoeffVec_eq_trigProj,
        trigEval_trigCoeffVec_eq_trigProj]
      linarith [symmH5Sq_trigProj_le N hw₀ hz₀]
    have hexp : Real.exp (2 * C_t * 32 * (t - 1)) ≤ Real.exp (2 * C_t * 32 * (T₀ - 1)) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2])
    exact hgron.trans (mul_le_mul hinit hexp (Real.exp_nonneg _)
      (by linarith [symmH5Sq_nonneg w₀ z₀]))
  refine ⟨u, hu₀, fun t ht ↦ ?_, hE2_bd, hE5_bd⟩
  have hcut1 : galerkinCut R (u t) = 1 := galerkinCut_eq_one_of_le hR_pos
    ((norm_sq_add_le_symmH5Sq N (u t)).trans (by have := hE5_bd t ht; dsimp [E5] at this; linarith))
  simpa only [galerkinCutRhs_apply, hcut1, one_smul] using hu_d t ht

/-- Tame `H⁵` a priori bound along any un-cut Galerkin ODE solution with uniform `H²` bound. -/
theorem galerkin_tame_h5_bound_of_h2_bound {α K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) :
    ∃ C_tame : ℝ, 0 < C_tame ∧ ∀ {wSrc : ℝ → ℝ}, (∀ t ≥ 1, |wSrc t| ≤ t ^ (-α)) →
      ∀ {a b M₂ : ℝ}, 1 ≤ a → a ≤ b → 0 ≤ M₂ → ∀ {N : ℕ},
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin (2 * N + 1)) × EuclideanSpace ℝ (Fin (2 * N + 1))},
      (∀ t ∈ Icc a b, HasDerivWithinAt u (galerkinRhs wSrc α K N t (u t)) (Icc a b) t) →
      (∀ t ∈ Icc a b, symmH2Sq (trigEval N (u t).1) (trigEval N (u t).2) ≤ M₂ ^ 2) →
      ∀ t ∈ Icc a b, symmH5Sq (trigEval N (u t).1) (trigEval N (u t).2) + 1 ≤
        (symmH5Sq (trigEval N (u a).1) (trigEval N (u a).2) + 1) *
          Real.exp (C_tame * (1 + M₂) ^ 5 * (t - a)) := by
  have hKlt : K < 1 := by linarith
  obtain ⟨C_t, _, htame⟩ := symm_tame_h5_energy_inner_bound hα₀ hα₁ hK₀ hK₁
  refine ⟨2 * C_t, by positivity, fun {wSrc} hwSrc {a b M₂} ha _ hM₂ {N} {u} hu hh2 ↦ ?_⟩
  exact gronwall_hasDerivWithinAt_Icc (a := a) (b := b) (K := 2 * C_t * (1 + M₂) ^ 5)
    (E := fun s ↦ symmH5Sq (trigEval N (u s).1) (trigEval N (u s).2) + 1)
    (fun t ht ↦ hasDerivWithinAt_symmH5Sq_add_one_galerkin (χ := (1 : ℝ)) hKlt
      (by simpa only [one_smul] using hu t ht)) fun s hs ↦ by
      have hinner := htame (ha.trans hs.1) (hwSrc s (ha.trans hs.1)) hM₂
        (periodic_trigEval N (u s).1) (periodic_trigEval N (u s).2)
        ((contDiff_trigEval N (u s).1).of_le le_top) ((contDiff_trigEval N (u s).2).of_le le_top)
        (hh2 s hs)
      have hmul := mul_le_mul_of_nonneg_left hinner (by norm_num : (0 : ℝ) ≤ 2 * (1 : ℝ))
      change 2 * (1 : ℝ) * _ ≤ 2 * C_t * (1 + M₂) ^ 5 * (symmH5Sq (trigEval N (u s).1)
        (trigEval N (u s).2) + 1)
      linarith

end Papers.arxiv_2405_03431
