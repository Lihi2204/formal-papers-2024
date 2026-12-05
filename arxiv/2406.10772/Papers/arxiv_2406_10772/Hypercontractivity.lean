module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew J. Young, Henry D. Pfister, "On the
   maximal L1 influence of real-valued boolean functions", arXiv:2406.10772,
   https://arxiv.org/abs/2406.10772. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10772.Fourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $p$-Biased Hypercontractivity

This module formalizes Theorem `theorem_p-hypercontractivity` (`main.tex:142-207`) and Corollary
`corollary_p-hypercontractivity` (`main.tex:211-231`) of *On the maximal L1 influence of real-valued
boolean functions* (`arXiv:2406.10772`) by Andrew J. Young and Henry D. Pfister, proving all three
smoothing parameters `(i)` (O'Donnell), `(ii)` (optimal Latała–Oleszkiewicz), and `(iii)`
completely under standard Lean axioms.

The optimal parameter `(ii)` is proved from first principles: for `p = 1/2` it reduces directly to
`Cslib.BitString.lpNorm_noiseOp_le_lpNorm_two` from `CslibFrontier`; for `p ≠ 1/2` and `q > 2` we
prove the optimal two-point inequality of Latała–Oleszkiewicz (2000) / Oleszkiewicz (2003) via
third-derivative unimodality and Rolle's theorem, and tensorize it to arbitrary finite Boolean
cubes via Minkowski's inequality for $L^{q/2}$. Parameters `(i)` and `(iii)` then follow from
`(ii)` via elementary monotonicity inequalities and $L^q$-contractivity of $T_\delta$.

## Main definitions

* `Papers.arxiv_2406_10772.biasMin`: $\lambda = \min\{p, 1 - p\}$.
* `Papers.arxiv_2406_10772.rhoODonnell`, `Papers.arxiv_2406_10772.rhoLatalaOleszkiewicz`,
  `Papers.arxiv_2406_10772.rhoSimple`: the three smoothing parameters `(i)`, `(ii)`, `(iii)` of
  Theorem `theorem_p-hypercontractivity`.

## Main results

* `Papers.arxiv_2406_10772.theorem_p_hypercontractivity_ii`,
  `Papers.arxiv_2406_10772.theorem_p_hypercontractivity_i`,
  `Papers.arxiv_2406_10772.theorem_p_hypercontractivity_iii`,
  `Papers.arxiv_2406_10772.theorem_p_hypercontractivity_infty`: Theorem
  `theorem_p-hypercontractivity` (`main.tex:142-164, 170-177`).
* `Papers.arxiv_2406_10772.corollary_p_hypercontractivity`: Corollary
  `corollary_p-hypercontractivity` (`main.tex:211-231`).
-/

public section

namespace Papers.arxiv_2406_10772

open Set Cslib.BitString
open scoped BigOperators

section SmoothingParameters

/-- The smaller bias weight $\lambda = \min\{p, 1 - p\}$ (`main.tex:162`). -/
def biasMin (p : ℝ) : ℝ := min p (1 - p)

/-- Smoothing parameter `(i)` of Theorem `theorem_p-hypercontractivity` (`main.tex:152`):
$\rho(q) = \lambda^{\frac{1}{2} - \frac{1}{q}}$ (O'Donnell). -/
noncomputable def rhoODonnell (p q : ℝ) : ℝ :=
  biasMin p ^ ((1 : ℝ) / 2 - 1 / q)

/-- Smoothing parameter `(ii)` of Theorem `theorem_p-hypercontractivity` (`main.tex:156`):
optimal Latała–Oleszkiewicz parameter, extended continuously by `1` at the removable singularity
`p = 1/2`. -/
noncomputable def rhoLatalaOleszkiewicz (p q : ℝ) : ℝ :=
  if p = 1 / 2 then 1
  else √(q - 1) * √(Real.sinh (-(1 / q) * Real.log (biasMin p / (1 - biasMin p))) /
    Real.sinh (-(1 - 1 / q) * Real.log (biasMin p / (1 - biasMin p))))

/-- Smoothing parameter `(iii)` of Theorem `theorem_p-hypercontractivity` (`main.tex:160`):
$\rho(q) = \sqrt{\frac{\lambda}{1 - \lambda}}$. -/
noncomputable def rhoSimple (p : ℝ) : ℝ :=
  √(biasMin p / (1 - biasMin p))

/-- Reparameterization $\rho_1(\delta) = \rho(\delta^{-2} + 1)$ (`main.tex:217, 279`). -/
noncomputable def rhoOne (ρ : ℝ → ℝ) (δ : ℝ) : ℝ := ρ (1 / δ ^ 2 + 1)

theorem rhoOne_apply (ρ : ℝ → ℝ) (δ : ℝ) : rhoOne ρ δ = ρ (1 / δ ^ 2 + 1) := by
  unfold rhoOne; rfl

/-- Reparameterization $\rho_2(\alpha) = \rho(e^\alpha + 1)$ (`main.tex:73, 279`). -/
noncomputable def rhoTwo (ρ : ℝ → ℝ) (α : ℝ) : ℝ := ρ (Real.exp α + 1)

theorem rhoTwo_apply (ρ : ℝ → ℝ) (α : ℝ) : rhoTwo ρ α = ρ (Real.exp α + 1) := by
  unfold rhoTwo; rfl

private theorem sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private theorem sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

theorem biasMin_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < biasMin p :=
  lt_min hp0 (sub_pos.mpr hp1)

theorem biasMin_le_half (p : ℝ) : biasMin p ≤ 1 / 2 := by
  unfold biasMin
  rcases le_total p (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

theorem biasMin_lt_half {p : ℝ} (hne : p ≠ 1 / 2) : biasMin p < 1 / 2 := by
  unfold biasMin
  rcases lt_or_gt_of_ne hne with h | h
  · exact lt_of_le_of_lt (min_le_left _ _) h
  · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

theorem biasMin_one_sub (p : ℝ) : biasMin (1 - p) = biasMin p := by
  unfold biasMin
  rw [sub_sub_cancel, min_comm]

theorem rhoODonnell_pos {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < rhoODonnell p q :=
  Real.rpow_pos_of_pos (biasMin_pos hp0 hp1) _

theorem rhoODonnell_le_one {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 2 ≤ q) :
    rhoODonnell p q ≤ 1 := by
  unfold rhoODonnell
  have hlam0 : 0 < biasMin p := biasMin_pos hp0 hp1
  have hlam1 : biasMin p ≤ 1 := (biasMin_le_half p).trans (by norm_num)
  have hexp : 0 ≤ (1 : ℝ) / 2 - 1 / q := by
    rw [sub_nonneg, one_div, one_div]
    exact inv_anti₀ (by norm_num : (0 : ℝ) < 2) hq
  exact Real.rpow_le_one hlam0.le hlam1 hexp

theorem rhoSimple_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < rhoSimple p := by
  unfold rhoSimple
  have hlam0 : 0 < biasMin p := biasMin_pos hp0 hp1
  have h1lam : 0 < 1 - biasMin p := by linarith [biasMin_le_half p]
  exact Real.sqrt_pos.mpr (div_pos hlam0 h1lam)

theorem rhoSimple_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : rhoSimple p ≤ 1 := by
  unfold rhoSimple
  have hlam : biasMin p ≤ 1 - biasMin p := by linarith [biasMin_le_half p]
  have h1lam : 0 < 1 - biasMin p := by linarith [biasMin_le_half p]
  exact Real.sqrt_le_one.mpr ((div_le_one h1lam).mpr hlam)

theorem rhoSimple_one_half : rhoSimple (1 / 2) = 1 := by
  unfold rhoSimple biasMin
  norm_num

theorem rhoSimple_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    rhoSimple p ^ 2 = biasMin p / (1 - biasMin p) := by
  unfold rhoSimple
  have hlam0 : 0 < biasMin p := biasMin_pos hp0 hp1
  have h1lam : 0 < 1 - biasMin p := by linarith [biasMin_le_half p]
  exact Real.sq_sqrt (div_nonneg hlam0.le h1lam.le)

theorem neg_log_rhoSimple_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    -Real.log (rhoSimple p ^ 2) = |Real.log (p / (1 - p))| := by
  rw [rhoSimple_sq hp0 hp1]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  unfold biasMin
  rcases le_total p (1 - p) with h | h
  · rw [min_eq_left h]
    have hlog : Real.log (p / (1 - p)) ≤ 0 :=
      Real.log_nonpos (div_nonneg hp0.le h1p.le) ((div_le_one h1p).mpr h)
    rw [abs_of_nonpos hlog]
  · rw [min_eq_right h, sub_sub_cancel]
    have hinv : (1 - p) / p = (p / (1 - p))⁻¹ := by rw [inv_div]
    rw [hinv, Real.log_inv, neg_neg]
    have hlog : 0 ≤ Real.log (p / (1 - p)) :=
      Real.log_nonneg ((one_le_div h1p).mpr h)
    rw [abs_of_nonneg hlog]

private theorem hasDerivAt_sinh' (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have h1 : HasDerivAt (fun t ↦ (Real.exp t - Real.exp (-t)) / 2)
      ((Real.exp x - Real.exp (-x) * (-1)) / 2) x :=
    ((Real.hasDerivAt_exp x).fun_sub
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  have heq : (fun t ↦ (Real.exp t - Real.exp (-t)) / 2) = Real.sinh :=
    funext fun t ↦ (Real.sinh_eq t).symm
  rw [heq] at h1
  convert h1 using 1
  rw [Real.cosh_eq]; ring

private theorem hasDerivAt_cosh' (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have h1 : HasDerivAt (fun t ↦ (Real.exp t + Real.exp (-t)) / 2)
      ((Real.exp x + Real.exp (-x) * (-1)) / 2) x :=
    ((Real.hasDerivAt_exp x).fun_add
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  have heq : (fun t ↦ (Real.exp t + Real.exp (-t)) / 2) = Real.cosh :=
    funext fun t ↦ (Real.cosh_eq t).symm
  rw [heq] at h1
  convert h1 using 1
  rw [Real.sinh_eq]; ring

private theorem mul_sinh_le_sinh_mul {r u : ℝ} (hr : 1 ≤ r) (hu : 0 ≤ u) :
    r * Real.sinh u ≤ Real.sinh (r * u) := by
  have hmono : MonotoneOn (fun t : ℝ ↦ Real.sinh (r * t) - r * Real.sinh t) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun t ↦ r * (Real.cosh (r * t) - Real.cosh t)) ?_ ?_ ?_
    · exact ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).sub
        (continuous_const.mul Real.continuous_sinh)).continuousOn
    · intro t _
      have hmul : HasDerivAt (fun x ↦ r * x) r t := by
        simpa [mul_one] using (hasDerivAt_id t).const_mul r
      have h1 : HasDerivAt (fun x ↦ Real.sinh (r * x)) (Real.cosh (r * t) * r) t :=
        (hasDerivAt_sinh' (r * t)).comp t hmul
      have h2 : HasDerivAt (fun x ↦ r * Real.sinh x) (r * Real.cosh t) t :=
        (hasDerivAt_sinh' t).const_mul r
      convert (h1.fun_sub h2).hasDerivWithinAt using 1
      ring
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hrt : t ≤ r * t := by nlinarith
      have hcosh : Real.cosh t ≤ Real.cosh (r * t) := by
        have hm : MonotoneOn Real.cosh (Ici 0) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := Real.sinh)
            Real.continuous_cosh.continuousOn
            (fun x _ ↦ (hasDerivAt_cosh' x).hasDerivWithinAt)
            (fun x hx ↦ by
              rw [interior_Ici] at hx
              exact sinh_nonneg_of_nonneg (mem_Ioi.mp hx).le)
        exact hm ht0.le (show (0 : ℝ) ≤ r * t by nlinarith) hrt
      exact mul_nonneg (by linarith) (sub_nonneg.mpr hcosh)
  have h0 := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hu hu
  simp only [mul_zero, Real.sinh_zero, sub_self] at h0
  linarith

private theorem rpow_sub_one_le_mul_sub {r x : ℝ} (hr : 1 ≤ r) (hx : 1 ≤ x) :
    x ^ r - 1 ≤ r * x ^ (r - 1) * (x - 1) := by
  have hmono : MonotoneOn (fun t : ℝ ↦ (r - 1) * t ^ r - r * t ^ (r - 1) + 1) (Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      (f' := fun t ↦ r * (r - 1) * t ^ (r - 2) * (t - 1)) ?_ ?_ ?_
    · refine (((continuousOn_const.mul ?_).sub (continuousOn_const.mul ?_)).add continuousOn_const)
      · exact ContinuousOn.rpow_const continuousOn_id fun t ht ↦
          Or.inl (by linarith [mem_Ici.mp ht])
      · exact ContinuousOn.rpow_const continuousOn_id fun t ht ↦
          Or.inl (by linarith [mem_Ici.mp ht])
    · intro t ht
      rw [interior_Ici] at ht
      have ht1 : 1 < t := mem_Ioi.mp ht
      have ht0 : 0 < t := by linarith
      have h1 : HasDerivAt (fun y ↦ y ^ r) (r * t ^ (r - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
      have h2 : HasDerivAt (fun y ↦ y ^ (r - 1)) ((r - 1) * t ^ (r - 1 - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
      have hd := ((h1.const_mul (r - 1)).fun_sub (h2.const_mul r)).fun_add
        (hasDerivAt_const t (1 : ℝ))
      convert hd.hasDerivWithinAt using 1
      have hpow : t ^ (r - 1) = t ^ (r - 2) * t := by
        rw [← Real.rpow_add_one ht0.ne']
        congr 1; ring
      rw [show r - 1 - 1 = r - 2 by ring, hpow]
      ring
    · intro t ht
      rw [interior_Ici] at ht
      have ht1 : 1 < t := mem_Ioi.mp ht
      have ht0 : 0 < t := by linarith
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (Real.rpow_nonneg ht0.le _)) (by linarith)
  have h0 := hmono (show (1 : ℝ) ∈ Ici 1 from le_rfl) hx hx
  simp only [Real.one_rpow, mul_one] at h0
  have heq : (r - 1) * x ^ r - r * x ^ (r - 1) + 1 =
      r * x ^ (r - 1) * (x - 1) - (x ^ r - 1) := by
    have hx0 : x ≠ 0 := by linarith
    have hpow : x ^ r = x ^ (r - 1) * x := by
      rw [← Real.rpow_add_one hx0]
      congr 1; ring
    rw [hpow]; ring
  linarith

private theorem exp_neg_le_mul_sinh_div {r u : ℝ} (hr : 1 ≤ r) (hu : 0 < u) :
    Real.exp (-(r - 1) * u) ≤ r * Real.sinh u / Real.sinh (r * u) := by
  have hru : 0 < r * u := mul_pos (by linarith) hu
  have hsh_pos : 0 < Real.sinh (r * u) := sinh_pos_of_pos hru
  rw [le_div_iff₀ hsh_pos]
  set x := Real.exp (2 * u)
  have hx1 : 1 ≤ x := Real.one_le_exp (by linarith)
  have hkey := rpow_sub_one_le_mul_sub hr hx1
  have hxr : x ^ r = Real.exp (2 * r * u) := by
    rw [← Real.exp_mul]; congr 1; ring
  have hxr1 : x ^ (r - 1) = Real.exp (2 * (r - 1) * u) := by
    rw [← Real.exp_mul]; congr 1; ring
  rw [hxr, hxr1] at hkey
  have he_pos : 0 < Real.exp (r * u) := Real.exp_pos _
  have h1 : Real.exp (r * u) * (2 * Real.sinh (r * u)) = Real.exp (2 * r * u) - 1 := by
    rw [Real.sinh_eq]
    have : Real.exp (r * u) * Real.exp (-(r * u)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have : Real.exp (r * u) * Real.exp (r * u) = Real.exp (2 * r * u) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have h2 : Real.exp (r * u) * (2 * Real.sinh u * Real.exp ((r - 1) * u)) =
      Real.exp (2 * (r - 1) * u) * (Real.exp (2 * u) - 1) := by
    rw [Real.sinh_eq]
    have ha : Real.exp (r * u) * Real.exp u * Real.exp ((r - 1) * u) =
        Real.exp (2 * (r - 1) * u) * Real.exp (2 * u) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hb : Real.exp (r * u) * Real.exp (-u) * Real.exp ((r - 1) * u) =
        Real.exp (2 * (r - 1) * u) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linarith
  have hprod : Real.sinh (r * u) ≤ r * Real.sinh u * Real.exp ((r - 1) * u) := by
    nlinarith [he_pos]
  have hmul := mul_le_mul_of_nonneg_left hprod (Real.exp_pos (-(r - 1) * u)).le
  have hcancel : Real.exp (-(r - 1) * u) * (r * Real.sinh u * Real.exp ((r - 1) * u)) =
      r * Real.sinh u := by
    have : Real.exp (-(r - 1) * u) * Real.exp ((r - 1) * u) = 1 := by
      rw [← Real.exp_add, show -(r - 1) * u + (r - 1) * u = 0 by ring, Real.exp_zero]
    linear_combination r * Real.sinh u * this
  linarith

theorem rhoLatalaOleszkiewicz_pos {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 2 ≤ q) :
    0 < rhoLatalaOleszkiewicz p q := by
  unfold rhoLatalaOleszkiewicz
  split_ifs with hp
  · norm_num
  · have hlam0 : 0 < biasMin p := biasMin_pos hp0 hp1
    have hlamh : biasMin p < 1 / 2 := biasMin_lt_half hp
    have h1lam : 0 < 1 - biasMin p := by linarith
    have hlt1 : biasMin p / (1 - biasMin p) < 1 := (div_lt_one h1lam).mpr (by linarith)
    have hlog : Real.log (biasMin p / (1 - biasMin p)) < 0 :=
      Real.log_neg (div_pos hlam0 h1lam) hlt1
    have hq0 : 0 < q := by linarith
    have h1 : 0 < -(1 / q) * Real.log (biasMin p / (1 - biasMin p)) := by
      have : 0 < 1 / q := one_div_pos.mpr hq0
      nlinarith
    have h2 : 0 < -(1 - 1 / q) * Real.log (biasMin p / (1 - biasMin p)) := by
      have : 0 < 1 - 1 / q := by
        rw [sub_pos, one_div]; exact inv_lt_one_of_one_lt₀ (by linarith)
      nlinarith
    exact mul_pos (Real.sqrt_pos.mpr (by linarith))
      (Real.sqrt_pos.mpr (div_pos (sinh_pos_of_pos h1) (sinh_pos_of_pos h2)))

theorem rhoLatalaOleszkiewicz_le_one {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 2 ≤ q) :
    rhoLatalaOleszkiewicz p q ≤ 1 := by
  unfold rhoLatalaOleszkiewicz
  split_ifs with hp
  · exact le_rfl
  · have hlam0 : 0 < biasMin p := biasMin_pos hp0 hp1
    have hlamh : biasMin p < 1 / 2 := biasMin_lt_half hp
    have h1lam : 0 < 1 - biasMin p := by linarith
    have hlog : Real.log (biasMin p / (1 - biasMin p)) < 0 :=
      Real.log_neg (div_pos hlam0 h1lam) ((div_lt_one h1lam).mpr (by linarith))
    have hq0 : 0 < q := by linarith
    set t := -Real.log (biasMin p / (1 - biasMin p))
    have ht : 0 < t := neg_pos.mpr hlog
    have hu : 0 < t / q := div_pos ht hq0
    have harg1 : -(1 / q) * Real.log (biasMin p / (1 - biasMin p)) = t / q := by
      simp only [t]; ring
    have harg2 : -(1 - 1 / q) * Real.log (biasMin p / (1 - biasMin p)) = (q - 1) * (t / q) := by
      simp only [t]; field_simp [hq0.ne']
    rw [harg1, harg2]
    have hsh : (q - 1) * Real.sinh (t / q) ≤ Real.sinh ((q - 1) * (t / q)) :=
      mul_sinh_le_sinh_mul (by linarith) hu.le
    have hsh2_pos : 0 < Real.sinh ((q - 1) * (t / q)) :=
      sinh_pos_of_pos (mul_pos (by linarith) hu)
    rw [← Real.sqrt_mul (by linarith), Real.sqrt_le_one]
    rw [mul_div_assoc', div_le_one hsh2_pos]
    exact hsh

private theorem biasRatio_rpow_le_rhoLO_sq {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hpne : p ≠ 1 / 2) (hq : 2 ≤ q) :
    (biasMin p / (1 - biasMin p)) ^ (1 - 2 / q) ≤ rhoLatalaOleszkiewicz p q ^ 2 := by
  have hlam0 : 0 < biasMin p := biasMin_pos hp0 hp1
  have hlamh : biasMin p < 1 / 2 := biasMin_lt_half hpne
  have h1lam : 0 < 1 - biasMin p := by linarith
  have hratio_pos : 0 < biasMin p / (1 - biasMin p) := div_pos hlam0 h1lam
  have hlog : Real.log (biasMin p / (1 - biasMin p)) < 0 :=
    Real.log_neg hratio_pos ((div_lt_one h1lam).mpr (by linarith))
  have hq0 : 0 < q := by linarith
  set t := -Real.log (biasMin p / (1 - biasMin p))
  have ht : 0 < t := neg_pos.mpr hlog
  have hu : 0 < t / q := div_pos ht hq0
  have hkey := exp_neg_le_mul_sinh_div (r := q - 1) (u := t / q) (by linarith) hu
  have hexp_eq : Real.exp (-(q - 1 - 1) * (t / q)) =
      (biasMin p / (1 - biasMin p)) ^ (1 - 2 / q) := by
    rw [Real.rpow_def_of_pos hratio_pos]
    congr 1
    simp only [t]
    field_simp [hq0.ne']
    ring
  rw [hexp_eq] at hkey
  unfold rhoLatalaOleszkiewicz
  rw [ite_eq_right (fun h ↦ absurd h hpne), mul_pow, Real.sq_sqrt (by linarith)]
  have harg1 : -(1 / q) * Real.log (biasMin p / (1 - biasMin p)) = t / q := by
    simp only [t]; ring
  have harg2 : -(1 - 1 / q) * Real.log (biasMin p / (1 - biasMin p)) = (q - 1) * (t / q) := by
    simp only [t]; field_simp [hq0.ne']
  rw [harg1, harg2, Real.sq_sqrt (div_nonneg (sinh_pos_of_pos hu).le
    (sinh_pos_of_pos (mul_pos (by linarith) hu)).le), ← mul_div_assoc]
  exact hkey

/-- Parameter `(i)` is dominated by the optimal Latała–Oleszkiewicz parameter `(ii)`. -/
theorem rhoODonnell_le_rhoLatalaOleszkiewicz {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 2 ≤ q) :
    rhoODonnell p q ≤ rhoLatalaOleszkiewicz p q := by
  by_cases hp : p = 1 / 2
  · subst hp
    simpa [rhoLatalaOleszkiewicz] using rhoODonnell_le_one (p := 1 / 2) (by norm_num)
      (by norm_num) hq
  · have hlam0 : 0 < biasMin p := biasMin_pos hp0 hp1
    have h1lam : 0 < 1 - biasMin p := by linarith [biasMin_le_half p]
    have h1lam_le : 1 - biasMin p ≤ 1 := by linarith
    have hexp : 0 ≤ 1 - 2 / q := by
      have : 2 / q ≤ 1 := (div_le_one (by linarith)).mpr hq
      linarith
    have hsq : rhoODonnell p q ^ 2 ≤ rhoLatalaOleszkiewicz p q ^ 2 := by
      have h1 : rhoODonnell p q ^ 2 = biasMin p ^ (1 - 2 / q) := by
        unfold rhoODonnell
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0.le, Nat.cast_ofNat]
        congr 1; ring
      rw [h1]
      refine le_trans ?_ (biasRatio_rpow_le_rhoLO_sq hp0 hp1 hp hq)
      exact Real.rpow_le_rpow hlam0.le (le_div_self hlam0.le h1lam h1lam_le) hexp
    nlinarith [rhoODonnell_pos (q := q) hp0 hp1, rhoLatalaOleszkiewicz_pos hp0 hp1 hq]

/-- Parameter `(iii)` is dominated by the optimal Latała–Oleszkiewicz parameter `(ii)`. -/
theorem rhoSimple_le_rhoLatalaOleszkiewicz {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 2 ≤ q) :
    rhoSimple p ≤ rhoLatalaOleszkiewicz p q := by
  by_cases hp : p = 1 / 2
  · subst hp
    rw [rhoSimple_one_half]
    simp [rhoLatalaOleszkiewicz]
  · have hlam0 : 0 < biasMin p := biasMin_pos hp0 hp1
    have h1lam : 0 < 1 - biasMin p := by linarith [biasMin_le_half p]
    have hratio_pos : 0 < biasMin p / (1 - biasMin p) := div_pos hlam0 h1lam
    have hratio_le : biasMin p / (1 - biasMin p) ≤ 1 :=
      (div_le_one h1lam).mpr (by linarith [biasMin_le_half p])
    have hsq : rhoSimple p ^ 2 ≤ rhoLatalaOleszkiewicz p q ^ 2 := by
      rw [rhoSimple_sq hp0 hp1]
      refine le_trans ?_ (biasRatio_rpow_le_rhoLO_sq hp0 hp1 hp hq)
      conv_lhs => rw [← Real.rpow_one (biasMin p / (1 - biasMin p))]
      exact Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le (by
        have : 0 < 2 / q := div_pos (by norm_num) (by linarith)
        linarith)
    nlinarith [rhoSimple_pos hp0 hp1, rhoLatalaOleszkiewicz_pos hp0 hp1 hq]

end SmoothingParameters

section TwoPointLatalaOleszkiewicz

/-! ### Optimal two-point inequality of Latała–Oleszkiewicz (2000) / Oleszkiewicz (2003) -/

/-- Algebraic rewrite of the optimal Latała–Oleszkiewicz constant `c = γ⁻²` for `0 < p₂ < p₁`,
`p₁ + p₂ = 1`, `q > 2`. -/
private theorem c_eq_sinh_ratio {p₁ p₂ q : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hlt : p₂ < p₁)
    (hq : 2 < q) :
    (p₁ ^ (2 - 2 / q) - p₂ ^ (2 - 2 / q)) / (p₁ * p₂ * (p₂ ^ (-(2 / q)) - p₁ ^ (-(2 / q)))) =
      Real.sinh (-(1 - 1 / q) * Real.log (p₂ / p₁)) /
        Real.sinh (-(1 / q) * Real.log (p₂ / p₁)) := by
  have hq0 : 0 < q := by linarith
  have hlog : Real.log (p₂ / p₁) < 0 := Real.log_neg (div_pos hp₂ hp₁) ((div_lt_one hp₁).mpr hlt)
  set t := -Real.log (p₂ / p₁)
  have ht : 0 < t := neg_pos.mpr hlog
  have het : Real.exp t = p₁ / p₂ := by
    simp only [t, Real.exp_neg, Real.exp_log (div_pos hp₂ hp₁), inv_div]
  have hrpow : ∀ s : ℝ, Real.exp (s * t) = p₁ ^ s * p₂ ^ (-s) := by
    intro s
    rw [mul_comm s t, Real.exp_mul, het, Real.div_rpow hp₁.le hp₂.le, div_eq_mul_inv,
      ← Real.rpow_neg hp₂.le]
  have harg1 : -(1 - 1 / q) * Real.log (p₂ / p₁) = (1 - 1 / q) * t := by simp only [t]; ring
  have harg2 : -(1 / q) * Real.log (p₂ / p₁) = (1 / q) * t := by simp only [t]; ring
  rw [harg1, harg2, Real.sinh_eq, Real.sinh_eq]
  have hnum : Real.exp ((1 - 1 / q) * t) - Real.exp (-((1 - 1 / q) * t)) =
      (p₁ ^ (2 - 2 / q) - p₂ ^ (2 - 2 / q)) * (p₁ ^ (-(1 - 1 / q)) * p₂ ^ (-(1 - 1 / q))) := by
    rw [show -((1 - 1 / q) * t) = (-(1 - 1 / q)) * t by ring, hrpow, hrpow, neg_neg]
    have e1 : p₁ ^ (2 - 2 / q) * p₁ ^ (-(1 - 1 / q)) = p₁ ^ (1 - 1 / q) := by
      rw [← Real.rpow_add hp₁]; congr 1; ring
    have e2 : p₂ ^ (2 - 2 / q) * p₂ ^ (-(1 - 1 / q)) = p₂ ^ (1 - 1 / q) := by
      rw [← Real.rpow_add hp₂]; congr 1; ring
    calc p₁ ^ (1 - 1 / q) * p₂ ^ (-(1 - 1 / q)) - p₁ ^ (-(1 - 1 / q)) * p₂ ^ (1 - 1 / q)
        = (p₁ ^ (2 - 2 / q) * p₁ ^ (-(1 - 1 / q))) * p₂ ^ (-(1 - 1 / q)) -
            p₁ ^ (-(1 - 1 / q)) * (p₂ ^ (2 - 2 / q) * p₂ ^ (-(1 - 1 / q))) := by rw [e1, e2]
      _ = (p₁ ^ (2 - 2 / q) - p₂ ^ (2 - 2 / q)) *
            (p₁ ^ (-(1 - 1 / q)) * p₂ ^ (-(1 - 1 / q))) := by ring
  have hden : Real.exp ((1 / q) * t) - Real.exp (-((1 / q) * t)) =
      (p₁ * p₂ * (p₂ ^ (-(2 / q)) - p₁ ^ (-(2 / q)))) *
        (p₁ ^ (-(1 - 1 / q)) * p₂ ^ (-(1 - 1 / q))) := by
    rw [show -((1 / q) * t) = (-(1 / q)) * t by ring, hrpow, hrpow, neg_neg]
    have e1 : p₁ * p₁ ^ (-(1 - 1 / q)) = p₁ ^ (1 / q) := by
      calc p₁ * p₁ ^ (-(1 - 1 / q)) = p₁ ^ (1 : ℝ) * p₁ ^ (-(1 - 1 / q)) := by rw [Real.rpow_one]
        _ = p₁ ^ (1 + -(1 - 1 / q)) := (Real.rpow_add hp₁ _ _).symm
        _ = p₁ ^ (1 / q) := by congr 1; ring
    have e2 : p₂ * p₂ ^ (-(1 - 1 / q)) = p₂ ^ (1 / q) := by
      calc p₂ * p₂ ^ (-(1 - 1 / q)) = p₂ ^ (1 : ℝ) * p₂ ^ (-(1 - 1 / q)) := by rw [Real.rpow_one]
        _ = p₂ ^ (1 + -(1 - 1 / q)) := (Real.rpow_add hp₂ _ _).symm
        _ = p₂ ^ (1 / q) := by congr 1; ring
    have e3 : p₂ ^ (-(2 / q)) * p₂ ^ (1 / q) = p₂ ^ (-(1 / q)) := by
      rw [← Real.rpow_add hp₂]; congr 1; ring
    have e4 : p₁ ^ (-(2 / q)) * p₁ ^ (1 / q) = p₁ ^ (-(1 / q)) := by
      rw [← Real.rpow_add hp₁]; congr 1; ring
    calc p₁ ^ (1 / q) * p₂ ^ (-(1 / q)) - p₁ ^ (-(1 / q)) * p₂ ^ (1 / q)
        = p₁ ^ (1 / q) * (p₂ ^ (-(2 / q)) * p₂ ^ (1 / q)) -
            (p₁ ^ (-(2 / q)) * p₁ ^ (1 / q)) * p₂ ^ (1 / q) := by rw [e3, e4]
      _ = (p₁ ^ (1 / q) * p₂ ^ (1 / q)) * (p₂ ^ (-(2 / q)) - p₁ ^ (-(2 / q))) := by ring
      _ = ((p₁ * p₁ ^ (-(1 - 1 / q))) * (p₂ * p₂ ^ (-(1 - 1 / q)))) *
            (p₂ ^ (-(2 / q)) - p₁ ^ (-(2 / q))) := by rw [e1, e2]
      _ = (p₁ * p₂ * (p₂ ^ (-(2 / q)) - p₁ ^ (-(2 / q)))) *
            (p₁ ^ (-(1 - 1 / q)) * p₂ ^ (-(1 - 1 / q))) := by ring
  have hfac_ne : p₁ ^ (-(1 - 1 / q)) * p₂ ^ (-(1 - 1 / q)) ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos hp₁ _) (Real.rpow_pos_of_pos hp₂ _)).ne'
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), hnum, hden,
    mul_div_mul_right _ _ hfac_ne]

/-- Main 1D calculus lemma behind Latała–Oleszkiewicz's two-point inequality: for `0 < p₂ < p₁`,
`p₁ + p₂ = 1`, `q > 2`, and `t ≥ 0`,
`(p₁ + p₂ t ^ q) ^ (2 / q) ≤ (p₁ + p₂ t) ^ 2 + c p₁ p₂ (t - 1) ^ 2`. -/
private theorem twoPoint_latalaOleszkiewicz_nonneg_one {p₁ p₂ q : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hsum : p₁ + p₂ = 1) (hlt : p₂ < p₁) (hq : 2 < q) {t : ℝ} (ht : 0 ≤ t) :
    (p₁ + p₂ * t ^ q) ^ (2 / q) ≤
      (p₁ + p₂ * t) ^ 2 +
        ((p₁ ^ (2 - 2 / q) - p₂ ^ (2 - 2 / q)) / (p₂ ^ (-(2 / q)) - p₁ ^ (-(2 / q)))) *
          (t - 1) ^ 2 := by
  have hq0 : 0 < q := by linarith
  set A := (p₁ ^ (2 - 2 / q) - p₂ ^ (2 - 2 / q)) / (p₂ ^ (-(2 / q)) - p₁ ^ (-(2 / q))) with hA_def
  set H : ℝ → ℝ := fun u ↦ (p₁ + p₂ * u) ^ 2 + A * (u - 1) ^ 2 - (p₁ + p₂ * u ^ q) ^ (2 / q)
  set H₁ : ℝ → ℝ := fun u ↦
    2 * p₂ * (p₁ + p₂ * u) + 2 * A * (u - 1) -
      2 * p₂ * u ^ (q - 1) * (p₁ + p₂ * u ^ q) ^ (2 / q - 1)
  set H₂ : ℝ → ℝ := fun u ↦
    2 * p₂ ^ 2 + 2 * A -
      2 * p₂ * u ^ (q - 2) * (p₁ + p₂ * u ^ q) ^ (2 / q - 2) * ((q - 1) * p₁ + p₂ * u ^ q)
  set H₃ : ℝ → ℝ := fun u ↦
    -(2 * p₁ * p₂ * (q - 1) * (q - 2) * u ^ (q - 3) * (p₁ + p₂ * u ^ q) ^ (2 / q - 3) *
      (p₁ - p₂ * u ^ q))
  have hbase_pos : ∀ u : ℝ, 0 ≤ u → 0 < p₁ + p₂ * u ^ q := fun u hu ↦
    add_pos_of_pos_of_nonneg hp₁ (mul_nonneg hp₂.le (Real.rpow_nonneg hu q))
  have hpow_inner : ∀ u : ℝ, 0 < u →
      HasDerivAt (fun x ↦ p₁ + p₂ * x ^ q) (p₂ * (q * u ^ (q - 1))) u := by
    intro u hu
    have h1 := ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hu.ne')).const_mul p₂)
    simpa using (hasDerivAt_const u p₁).fun_add h1
  have hdH : ∀ u : ℝ, 0 < u → HasDerivAt H (H₁ u) u := by
    intro u hu
    have hbu : 0 < p₁ + p₂ * u ^ q := hbase_pos u hu.le
    have hq1 : HasDerivAt (fun x ↦ (p₁ + p₂ * x) ^ 2) (2 * (p₁ + p₂ * u) * p₂) u := by
      have hi : HasDerivAt (fun x ↦ p₁ + p₂ * x) p₂ u := by
        simpa using (hasDerivAt_const u p₁).fun_add ((hasDerivAt_id u).const_mul p₂)
      simpa using hi.fun_pow 2
    have hq2 : HasDerivAt (fun x ↦ A * (x - 1) ^ 2) (A * (2 * (u - 1))) u := by
      have hi : HasDerivAt (fun x ↦ x - 1) 1 u := (hasDerivAt_id u).sub_const 1
      simpa using (hi.fun_pow 2).const_mul A
    have hphi : HasDerivAt (fun x ↦ (p₁ + p₂ * x ^ q) ^ (2 / q))
        (2 / q * (p₁ + p₂ * u ^ q) ^ (2 / q - 1) * (p₂ * (q * u ^ (q - 1)))) u := by
      have hout : HasDerivAt (fun y ↦ y ^ (2 / q)) (2 / q * (p₁ + p₂ * u ^ q) ^ (2 / q - 1))
          (p₁ + p₂ * u ^ q) := Real.hasDerivAt_rpow_const (Or.inl hbu.ne')
      exact hout.comp u (hpow_inner u hu)
    convert (hq1.fun_add hq2).fun_sub hphi using 1
    simp only [H₁]
    field_simp [hq0.ne']
  have hdH₁ : ∀ u : ℝ, 0 < u → HasDerivAt H₁ (H₂ u) u := by
    intro u hu
    have hbu : 0 < p₁ + p₂ * u ^ q := hbase_pos u hu.le
    have hlin1 : HasDerivAt (fun x ↦ 2 * p₂ * (p₁ + p₂ * x)) (2 * p₂ * p₂) u := by
      have hi : HasDerivAt (fun x ↦ p₁ + p₂ * x) p₂ u := by
        simpa using (hasDerivAt_const u p₁).fun_add ((hasDerivAt_id u).const_mul p₂)
      exact hi.const_mul (2 * p₂)
    have hlin2 : HasDerivAt (fun x ↦ 2 * A * (x - 1)) (2 * A) u := by
      simpa using ((hasDerivAt_id u).sub_const 1).const_mul (2 * A)
    have hf1 : HasDerivAt (fun x ↦ 2 * p₂ * x ^ (q - 1))
        (2 * p₂ * ((q - 1) * u ^ (q - 1 - 1))) u :=
      (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).const_mul (2 * p₂)
    have hf2 : HasDerivAt (fun x ↦ (p₁ + p₂ * x ^ q) ^ (2 / q - 1))
        ((2 / q - 1) * (p₁ + p₂ * u ^ q) ^ (2 / q - 1 - 1) * (p₂ * (q * u ^ (q - 1)))) u := by
      have hout : HasDerivAt (fun y ↦ y ^ (2 / q - 1))
          ((2 / q - 1) * (p₁ + p₂ * u ^ q) ^ (2 / q - 1 - 1)) (p₁ + p₂ * u ^ q) :=
        Real.hasDerivAt_rpow_const (Or.inl hbu.ne')
      exact hout.comp u (hpow_inner u hu)
    convert (hlin1.fun_add hlin2).fun_sub (hf1.fun_mul hf2) using 1
    simp only [H₂]
    have hbu1 : (p₁ + p₂ * u ^ q) ^ (2 / q - 1) =
        (p₁ + p₂ * u ^ q) ^ (2 / q - 2) * (p₁ + p₂ * u ^ q) := by
      rw [← Real.rpow_add_one hbu.ne']; congr 1; ring
    have hu_sq : u ^ (q - 1) * u ^ (q - 1) = u ^ (q - 2) * u ^ q := by
      rw [← Real.rpow_add hu, ← Real.rpow_add hu]; congr 1; ring
    rw [show q - 1 - 1 = q - 2 by ring, show 2 / q - 1 - 1 = 2 / q - 2 by ring, hbu1]
    have hq_cancel : (2 / q - 1) * q = 2 - q := by field_simp [hq0.ne']
    linear_combination
      2 * p₂ ^ 2 * (p₁ + p₂ * u ^ q) ^ (2 / q - 2) * u ^ (q - 1) * u ^ (q - 1) * hq_cancel +
      2 * p₂ ^ 2 * (p₁ + p₂ * u ^ q) ^ (2 / q - 2) * (2 - q) * hu_sq
  have hdH₂ : ∀ u : ℝ, 0 < u → HasDerivAt H₂ (H₃ u) u := by
    intro u hu
    have hbu : 0 < p₁ + p₂ * u ^ q := hbase_pos u hu.le
    have hconst : HasDerivAt (fun _ : ℝ ↦ 2 * p₂ ^ 2 + 2 * A) 0 u := hasDerivAt_const u _
    have hf1 : HasDerivAt (fun x ↦ 2 * p₂ * x ^ (q - 2))
        (2 * p₂ * ((q - 2) * u ^ (q - 2 - 1))) u :=
      (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).const_mul (2 * p₂)
    have hf2 : HasDerivAt (fun x ↦ (p₁ + p₂ * x ^ q) ^ (2 / q - 2))
        ((2 / q - 2) * (p₁ + p₂ * u ^ q) ^ (2 / q - 2 - 1) * (p₂ * (q * u ^ (q - 1)))) u := by
      have hout : HasDerivAt (fun y ↦ y ^ (2 / q - 2))
          ((2 / q - 2) * (p₁ + p₂ * u ^ q) ^ (2 / q - 2 - 1)) (p₁ + p₂ * u ^ q) :=
        Real.hasDerivAt_rpow_const (Or.inl hbu.ne')
      exact hout.comp u (hpow_inner u hu)
    have hf3 : HasDerivAt (fun x ↦ (q - 1) * p₁ + p₂ * x ^ q) (p₂ * (q * u ^ (q - 1))) u := by
      have h1 := (Real.hasDerivAt_rpow_const (p := q) (Or.inl hu.ne')).const_mul p₂
      simpa using (hasDerivAt_const u ((q - 1) * p₁)).fun_add h1
    convert hconst.fun_sub ((hf1.fun_mul hf2).fun_mul hf3) using 1
    simp only [H₃]
    have hbu1 : (p₁ + p₂ * u ^ q) ^ (2 / q - 2) =
        (p₁ + p₂ * u ^ q) ^ (2 / q - 3) * (p₁ + p₂ * u ^ q) := by
      rw [← Real.rpow_add_one hbu.ne']; congr 1; ring
    have hu_prod : u ^ (q - 2) * u ^ (q - 1) = u ^ (q - 3) * u ^ q := by
      rw [← Real.rpow_add hu, ← Real.rpow_add hu]; congr 1; ring
    rw [show q - 2 - 1 = q - 3 by ring, show 2 / q - 2 - 1 = 2 / q - 3 by ring, hbu1]
    have hq_cancel : (2 / q - 2) * q = 2 - 2 * q := by field_simp [hq0.ne']
    set B := (p₁ + p₂ * u ^ q) ^ (2 / q - 3)
    linear_combination
      2 * p₂ ^ 2 * B * ((q - 1) * p₁ + p₂ * u ^ q) * u ^ (q - 2) * u ^ (q - 1) * hq_cancel +
      2 * p₂ ^ 2 * B * ((q - 1) * p₁ + p₂ * u ^ q) * (2 - 2 * q) * hu_prod +
      2 * p₂ ^ 2 * B * (p₁ + p₂ * u ^ q) * q * hu_prod
  -- Special points 1 < t* < t₀
  set tstar := (p₁ / p₂) ^ (1 / q)
  set t₀ := (p₁ / p₂) ^ (2 / q)
  have h1_lt_ratio : 1 < p₁ / p₂ := (one_lt_div hp₂).mpr hlt
  have h1_lt_tstar : 1 < tstar := Real.one_lt_rpow h1_lt_ratio (one_div_pos.mpr hq0)
  have htstar_lt_t₀ : tstar < t₀ :=
    Real.rpow_lt_rpow_of_exponent_lt h1_lt_ratio (div_lt_div_of_pos_right (by norm_num) hq0)
  have h1_lt_t₀ : 1 < t₀ := h1_lt_tstar.trans htstar_lt_t₀
  -- Values H(1) = H'(1) = H(t₀) = H'(t₀) = 0
  have hH_1 : H 1 = 0 := by simp [H, hsum]
  have hH₁_1 : H₁ 1 = 0 := by simp [H₁, hsum]
  have hA_mul : A * (p₁ ^ (2 / q) - p₂ ^ (2 / q)) =
      (p₁ * p₂) ^ (2 / q) * (p₁ ^ (2 - 2 / q) - p₂ ^ (2 - 2 / q)) := by
    have hden_ne : p₂ ^ (-(2 / q)) - p₁ ^ (-(2 / q)) ≠ 0 := by
      have hlt_rpow : p₁ ^ (-(2 / q)) < p₂ ^ (-(2 / q)) := by
        rw [Real.rpow_neg hp₁.le, Real.rpow_neg hp₂.le]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos hp₂ _)
          (Real.rpow_lt_rpow hp₂.le hlt (div_pos (by norm_num) hq0))
      linarith
    have hfactor : p₁ ^ (2 / q) - p₂ ^ (2 / q) =
        (p₁ * p₂) ^ (2 / q) * (p₂ ^ (-(2 / q)) - p₁ ^ (-(2 / q))) := by
      rw [Real.mul_rpow hp₁.le hp₂.le, mul_sub]
      have e1 : p₁ ^ (2 / q) * p₂ ^ (2 / q) * p₂ ^ (-(2 / q)) = p₁ ^ (2 / q) := by
        rw [mul_assoc, ← Real.rpow_add hp₂, add_neg_cancel, Real.rpow_zero, mul_one]
      have e2 : p₁ ^ (2 / q) * p₂ ^ (2 / q) * p₁ ^ (-(2 / q)) = p₂ ^ (2 / q) := by
        rw [mul_comm (p₁ ^ (2 / q)), mul_assoc, ← Real.rpow_add hp₁, add_neg_cancel,
          Real.rpow_zero, mul_one]
      rw [e1, e2]
    rw [hA_def, hfactor]
    field_simp [hden_ne]
  have ht₀_pow_q : t₀ ^ q = (p₁ / p₂) ^ 2 := by
    simp only [t₀]
    rw [← Real.rpow_mul (div_pos hp₁ hp₂).le, div_mul_cancel₀ _ hq0.ne', Real.rpow_two]
  have hbase_t₀ : p₁ + p₂ * t₀ ^ q = p₁ / p₂ := by
    rw [ht₀_pow_q]
    field_simp [hp₂.ne']
    nlinarith [hsum]
  have hH_t₀ : H t₀ = 0 := by
    have hp₂_pow : 0 < p₂ ^ (2 / q) := Real.rpow_pos_of_pos hp₂ _
    have ht₀_eq : t₀ = p₁ ^ (2 / q) / p₂ ^ (2 / q) := Real.div_rpow hp₁.le hp₂.le (2 / q)
    have hmul : p₂ ^ (4 / q) * H t₀ = 0 := by
      have hp₂_4q : p₂ ^ (4 / q) = (p₂ ^ (2 / q)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp₂.le, Nat.cast_ofNat]; congr 1; ring
      have hterm1 : p₂ ^ (2 / q) * (p₁ + p₂ * t₀) = p₁ * p₂ ^ (2 / q) + p₂ * p₁ ^ (2 / q) := by
        rw [ht₀_eq]; field_simp [hp₂_pow.ne']
      have hterm2 : p₂ ^ (2 / q) * (t₀ - 1) = p₁ ^ (2 / q) - p₂ ^ (2 / q) := by
        rw [ht₀_eq]; field_simp [hp₂_pow.ne']
      have hterm3 : p₂ ^ (4 / q) * (p₁ + p₂ * t₀ ^ q) ^ (2 / q) = (p₁ * p₂) ^ (2 / q) := by
        rw [hbase_t₀, Real.div_rpow hp₁.le hp₂.le, Real.mul_rpow hp₁.le hp₂.le, hp₂_4q]
        field_simp [hp₂_pow.ne']
      have h1 : p₂ ^ (4 / q) * H t₀ =
          (p₁ * p₂ ^ (2 / q) + p₂ * p₁ ^ (2 / q)) ^ 2 +
            A * (p₁ ^ (2 / q) - p₂ ^ (2 / q)) * (p₁ ^ (2 / q) - p₂ ^ (2 / q)) -
            (p₁ * p₂) ^ (2 / q) := by
        simp only [H]
        rw [mul_sub, mul_add, hterm3]
        have eq1 : p₂ ^ (4 / q) * (p₁ + p₂ * t₀) ^ 2 = (p₂ ^ (2 / q) * (p₁ + p₂ * t₀)) ^ 2 := by
          rw [mul_pow, ← hp₂_4q]
        have eq2 : p₂ ^ (4 / q) * (A * (t₀ - 1) ^ 2) = A * (p₂ ^ (2 / q) * (t₀ - 1)) ^ 2 := by
          rw [mul_pow, ← hp₂_4q]; ring
        rw [eq1, eq2, hterm1, hterm2]
        ring
      rw [h1, hA_mul]
      have ep1 : p₁ ^ (2 - 2 / q) * p₁ ^ (2 / q) = p₁ ^ 2 := by
        rw [← Real.rpow_add hp₁, sub_add_cancel, Real.rpow_two]
      have ep2 : p₂ ^ (2 - 2 / q) * p₂ ^ (2 / q) = p₂ ^ 2 := by
        rw [← Real.rpow_add hp₂, sub_add_cancel, Real.rpow_two]
      have ep12 : (p₁ * p₂) ^ (2 / q) = p₁ ^ (2 / q) * p₂ ^ (2 / q) :=
        Real.mul_rpow hp₁.le hp₂.le
      have em1 : (p₁ * p₂) ^ (2 / q) * p₁ ^ (2 - 2 / q) * p₂ ^ (2 / q) =
          p₁ ^ 2 * p₂ ^ (4 / q) := by
        rw [ep12, hp₂_4q]
        linear_combination p₂ ^ (2 / q) * p₂ ^ (2 / q) * ep1
      have em2 : (p₁ * p₂) ^ (2 / q) * p₂ ^ (2 - 2 / q) * p₁ ^ (2 / q) =
          p₂ ^ 2 * p₁ ^ (4 / q) := by
        have hp₁_4q : p₁ ^ (4 / q) = (p₁ ^ (2 / q)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp₁.le, Nat.cast_ofNat]; congr 1; ring
        rw [ep12, hp₁_4q]
        linear_combination p₁ ^ (2 / q) * p₁ ^ (2 / q) * ep2
      have hsq1 : (p₁ * p₂ ^ (2 / q) + p₂ * p₁ ^ (2 / q)) ^ 2 =
          p₁ ^ 2 * p₂ ^ (4 / q) + 2 * p₁ * p₂ * (p₁ * p₂) ^ (2 / q) + p₂ ^ 2 * p₁ ^ (4 / q) := by
        have hp₁_4q : p₁ ^ (4 / q) = (p₁ ^ (2 / q)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp₁.le, Nat.cast_ofNat]; congr 1; ring
        rw [hp₁_4q, hp₂_4q, ep12]; ring
      rw [hsq1]
      have hprod_exp : (p₁ * p₂) ^ (2 / q) * (p₁ ^ (2 - 2 / q) - p₂ ^ (2 - 2 / q)) *
          (p₁ ^ (2 / q) - p₂ ^ (2 / q)) =
          (p₁ * p₂) ^ (2 / q) * (p₁ ^ 2 + p₂ ^ 2) - p₁ ^ 2 * p₂ ^ (4 / q) -
            p₂ ^ 2 * p₁ ^ (4 / q) := by
        linear_combination (p₁ * p₂) ^ (2 / q) * (ep1 + ep2) - em1 - em2
      rw [hprod_exp]
      linear_combination (p₁ * p₂) ^ (2 / q) * (p₁ + p₂ + 1) * hsum
    exact (mul_eq_zero.mp hmul).resolve_left (Real.rpow_pos_of_pos hp₂ _).ne'
  have hH₁_t₀ : H₁ t₀ = 0 := by
    have hp₂_pow : 0 < p₂ ^ (2 / q) := Real.rpow_pos_of_pos hp₂ _
    have ht₀_eq : t₀ = p₁ ^ (2 / q) / p₂ ^ (2 / q) := Real.div_rpow hp₁.le hp₂.le (2 / q)
    have hphi' : 2 * p₂ * t₀ ^ (q - 1) * (p₁ + p₂ * t₀ ^ q) ^ (2 / q - 1) = 2 * p₁ := by
      rw [hbase_t₀]
      simp only [t₀]
      rw [← Real.rpow_mul (div_pos hp₁ hp₂).le, mul_assoc (2 * p₂),
        ← Real.rpow_add (div_pos hp₁ hp₂)]
      have hexp : 2 / q * (q - 1) + (2 / q - 1) = 1 := by field_simp [hq0.ne']; ring
      rw [hexp, Real.rpow_one]
      field_simp [hp₂.ne']
    have hmul : p₂ ^ (2 / q) * H₁ t₀ = 0 := by
      simp only [H₁, hphi']
      have h1 : p₂ ^ (2 / q) * (p₁ + p₂ * t₀) = p₁ * p₂ ^ (2 / q) + p₂ * p₁ ^ (2 / q) := by
        rw [ht₀_eq]; field_simp [hp₂_pow.ne']
      have h2 : p₂ ^ (2 / q) * (t₀ - 1) = p₁ ^ (2 / q) - p₂ ^ (2 / q) := by
        rw [ht₀_eq]; field_simp [hp₂_pow.ne']
      have h3 : p₂ ^ (2 / q) * (2 * p₂ * (p₁ + p₂ * t₀) + 2 * A * (t₀ - 1) - 2 * p₁) =
          2 * p₂ * (p₁ * p₂ ^ (2 / q) + p₂ * p₁ ^ (2 / q)) +
            2 * (A * (p₁ ^ (2 / q) - p₂ ^ (2 / q))) - 2 * p₁ * p₂ ^ (2 / q) := by
        linear_combination 2 * p₂ * h1 + 2 * A * h2
      rw [h3, hA_mul]
      have ep1 : (p₁ * p₂) ^ (2 / q) * p₁ ^ (2 - 2 / q) = p₁ ^ 2 * p₂ ^ (2 / q) := by
        rw [Real.mul_rpow hp₁.le hp₂.le]
        have : p₁ ^ (2 / q) * p₁ ^ (2 - 2 / q) = p₁ ^ 2 := by
          rw [← Real.rpow_add hp₁, add_sub_cancel, Real.rpow_two]
        linear_combination p₂ ^ (2 / q) * this
      have ep2 : (p₁ * p₂) ^ (2 / q) * p₂ ^ (2 - 2 / q) = p₂ ^ 2 * p₁ ^ (2 / q) := by
        rw [Real.mul_rpow hp₁.le hp₂.le]
        have : p₂ ^ (2 / q) * p₂ ^ (2 - 2 / q) = p₂ ^ 2 := by
          rw [← Real.rpow_add hp₂, add_sub_cancel, Real.rpow_two]
        linear_combination p₁ ^ (2 / q) * this
      linear_combination 2 * ep1 - 2 * ep2 + 2 * p₁ * p₂ ^ (2 / q) * hsum
    exact (mul_eq_zero.mp hmul).resolve_left hp₂_pow.ne'
  -- Step 1: Rolle gives 1 < c₁ < t₀ with H₁ c₁ = 0, then a ∈ (1, c₁) and b ∈ (c₁, t₀) with H₂ = 0
  have hcontH : ContinuousOn H (Ici 0) := by
    have hpow : ContinuousOn (fun x : ℝ ↦ x ^ q) (Ici 0) :=
      ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hq0.le
    have hbase : ContinuousOn (fun x : ℝ ↦ (p₁ + p₂ * x ^ q) ^ (2 / q)) (Ici 0) :=
      ContinuousOn.rpow_const (continuousOn_const.add (continuousOn_const.mul hpow)) fun x hx ↦
        Or.inl (hbase_pos x hx).ne'
    exact (((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2).add
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))).sub hbase
  have hcontH₁ : ContinuousOn H₁ (Ioi 0) := fun x hx ↦ (hdH₁ x hx).continuousAt.continuousWithinAt
  have hcontH₂ : ContinuousOn H₂ (Ioi 0) := fun x hx ↦ (hdH₂ x hx).continuousAt.continuousWithinAt
  obtain ⟨c₁, ⟨h1_c₁, hc₁_t₀⟩, hH₁_c₁⟩ := exists_hasDerivAt_eq_zero h1_lt_t₀
    (hcontH.mono fun x hx ↦ le_trans zero_le_one hx.1) (hH_1.trans hH_t₀.symm)
    fun x hx ↦ hdH x (lt_trans zero_lt_one hx.1)
  obtain ⟨a, ⟨h1_a, ha_c₁⟩, hH₂_a⟩ := exists_hasDerivAt_eq_zero h1_c₁
    (hcontH₁.mono fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1) (hH₁_1.trans hH₁_c₁.symm)
    fun x hx ↦ hdH₁ x (lt_trans zero_lt_one hx.1)
  obtain ⟨b, ⟨hc₁_b, hb_t₀⟩, hH₂_b⟩ := exists_hasDerivAt_eq_zero hc₁_t₀
    (hcontH₁.mono fun x hx ↦ lt_of_lt_of_le (lt_trans zero_lt_one h1_c₁) hx.1)
    (hH₁_c₁.trans hH₁_t₀.symm) fun x hx ↦ hdH₁ x (lt_trans (lt_trans zero_lt_one h1_c₁) hx.1)
  -- Step 2: H₂ is strictly decreasing on (0, t*] and strictly increasing on [t*, ∞)
  have hH₂_anti : StrictAntiOn H₂ (Ioc 0 tstar) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 tstar)
      (hcontH₂.mono fun x hx ↦ hx.1) fun x hx ↦ ?_
    rw [interior_Ioc] at hx
    rw [(hdH₂ x hx.1).deriv]
    simp only [H₃]
    have hltq : p₂ * x ^ q < p₁ := by
      have h1 : x ^ q < tstar ^ q := Real.rpow_lt_rpow hx.1.le hx.2 hq0
      have h2 : tstar ^ q = p₁ / p₂ := by
        simp only [tstar]
        rw [← Real.rpow_mul (div_pos hp₁ hp₂).le, one_div_mul_cancel hq0.ne', Real.rpow_one]
      rw [h2] at h1
      exact (lt_div_iff₀' hp₂).mp h1
    have hpos : 0 < 2 * p₁ * p₂ * (q - 1) * (q - 2) * x ^ (q - 3) *
        (p₁ + p₂ * x ^ q) ^ (2 / q - 3) * (p₁ - p₂ * x ^ q) := by
      have := hbase_pos x hx.1.le
      have := Real.rpow_pos_of_pos hx.1 (q - 3)
      have := Real.rpow_pos_of_pos (hbase_pos x hx.1.le) (2 / q - 3)
      have : 0 < p₁ - p₂ * x ^ q := sub_pos.mpr hltq
      have : 0 < q - 1 := by linarith
      have : 0 < q - 2 := by linarith
      positivity
    linarith
  have hH₂_mono : StrictMonoOn H₂ (Ici tstar) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici tstar)
      (hcontH₂.mono fun x hx ↦ lt_of_lt_of_le (lt_trans zero_lt_one h1_lt_tstar) hx) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hx0 : 0 < x := lt_trans (lt_trans zero_lt_one h1_lt_tstar) hx
    rw [(hdH₂ x hx0).deriv]
    simp only [H₃]
    have hgtq : p₁ < p₂ * x ^ q := by
      have h1 : tstar ^ q < x ^ q := Real.rpow_lt_rpow (lt_trans zero_lt_one h1_lt_tstar).le hx hq0
      have h2 : tstar ^ q = p₁ / p₂ := by
        simp only [tstar]
        rw [← Real.rpow_mul (div_pos hp₁ hp₂).le, one_div_mul_cancel hq0.ne', Real.rpow_one]
      rw [h2] at h1
      exact (div_lt_iff₀' hp₂).mp h1
    have hpos : 0 < 2 * p₁ * p₂ * (q - 1) * (q - 2) * x ^ (q - 3) *
        (p₁ + p₂ * x ^ q) ^ (2 / q - 3) * (p₂ * x ^ q - p₁) := by
      have := Real.rpow_pos_of_pos hx0 (q - 3)
      have := Real.rpow_pos_of_pos (hbase_pos x hx0.le) (2 / q - 3)
      have : 0 < p₂ * x ^ q - p₁ := sub_pos.mpr hgtq
      have : 0 < q - 1 := by linarith
      have : 0 < q - 2 := by linarith
      positivity
    linarith
  have ha_lt_tstar : a < tstar := by
    by_contra h
    push Not at h
    have hlt' := hH₂_mono h (le_trans h (ha_c₁.trans hc₁_b).le) (ha_c₁.trans hc₁_b)
    linarith [hH₂_a, hH₂_b]
  have htstar_lt_b : tstar < b := by
    by_contra h
    push Not at h
    have hgt' := hH₂_anti ⟨lt_trans zero_lt_one h1_a, ha_lt_tstar.le⟩
      ⟨lt_trans zero_lt_one (h1_a.trans (ha_c₁.trans hc₁_b)), h⟩ (ha_c₁.trans hc₁_b)
    linarith [hH₂_a, hH₂_b]
  -- Step 3: signs of H₂ on (0, a], [a, b], [b, ∞)
  have hH₂_nonneg_left : ∀ x ∈ Ioc 0 a, 0 ≤ H₂ x := by
    intro x hx
    rcases hx.2.eq_or_lt with rfl | hxa
    · exact hH₂_a.ge
    · exact (hH₂_a ▸ (hH₂_anti ⟨hx.1, hx.2.trans ha_lt_tstar.le⟩
        ⟨lt_trans zero_lt_one h1_a, ha_lt_tstar.le⟩ hxa).le)
  have hH₂_nonpos_mid : ∀ x ∈ Icc a b, H₂ x ≤ 0 := by
    intro x hx
    rcases le_total x tstar with hxt | htx
    · rcases hx.1.eq_or_lt with rfl | hax
      · exact hH₂_a.le
      · exact (hH₂_a ▸ (hH₂_anti ⟨lt_trans zero_lt_one h1_a, ha_lt_tstar.le⟩
          ⟨lt_trans (lt_trans zero_lt_one h1_a) hax, hxt⟩ hax).le)
    · rcases hx.2.eq_or_lt with rfl | hxb
      · exact hH₂_b.le
      · exact (hH₂_b ▸ (hH₂_mono htx htstar_lt_b.le hxb).le)
  have hH₂_nonneg_right : ∀ x ∈ Ici b, 0 ≤ H₂ x := by
    intro x hx
    rcases hx.eq_or_lt with rfl | hbx
    · exact hH₂_b.ge
    · exact (hH₂_b ▸ (hH₂_mono htstar_lt_b.le (htstar_lt_b.le.trans hx) hbx).le)
  -- Step 4: monotonicity of H₁ on (0, a], [a, b], [b, ∞) and signs of H₁
  have hH₁_mono1 : MonotoneOn H₁ (Ioc 0 a) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 a) (hcontH₁.mono fun x hx ↦ hx.1)
      (fun x hx ↦ by rw [interior_Ioc] at hx; exact (hdH₁ x hx.1).hasDerivWithinAt)
      (fun x hx ↦ by rw [interior_Ioc] at hx; exact hH₂_nonneg_left x ⟨hx.1, hx.2.le⟩)
  have hH₁_anti2 : AntitoneOn H₁ (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (hcontH₁.mono fun x hx ↦ lt_of_lt_of_le (lt_trans zero_lt_one h1_a) hx.1)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (hdH₁ x (lt_trans (lt_trans zero_lt_one h1_a) hx.1)).hasDerivWithinAt)
      (fun x hx ↦ by rw [interior_Icc] at hx; exact hH₂_nonpos_mid x ⟨hx.1.le, hx.2.le⟩)
  have hH₁_mono3 : MonotoneOn H₁ (Ici b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici b)
      (hcontH₁.mono fun x hx ↦ lt_of_lt_of_le (lt_trans (lt_trans zero_lt_one h1_lt_tstar)
        htstar_lt_b) hx)
      (fun x hx ↦ by
        rw [interior_Ici] at hx
        exact (hdH₁ x (lt_trans (lt_trans (lt_trans zero_lt_one h1_lt_tstar) htstar_lt_b)
          hx)).hasDerivWithinAt)
      (fun x hx ↦ by rw [interior_Ici] at hx; exact hH₂_nonneg_right x hx.le)
  have hH₁_nonpos_01 : ∀ x ∈ Ioo 0 1, H₁ x ≤ 0 := fun x hx ↦
    hH₁_1 ▸ hH₁_mono1 ⟨hx.1, hx.2.le.trans h1_a.le⟩ ⟨zero_lt_one, h1_a.le⟩ hx.2.le
  have hH₁_nonneg_1c : ∀ x ∈ Ioo 1 c₁, 0 ≤ H₁ x := by
    intro x hx
    rcases le_total x a with hxa | hax
    · exact hH₁_1 ▸ hH₁_mono1 ⟨zero_lt_one, h1_a.le⟩ ⟨lt_trans zero_lt_one hx.1, hxa⟩ hx.1.le
    · exact hH₁_c₁ ▸ hH₁_anti2 ⟨hax, hx.2.le.trans hc₁_b.le⟩ ⟨ha_c₁.le, hc₁_b.le⟩ hx.2.le
  have hH₁_nonpos_ct₀ : ∀ x ∈ Ioo c₁ t₀, H₁ x ≤ 0 := by
    intro x hx
    rcases le_total x b with hxb | hbx
    · exact hH₁_c₁ ▸ hH₁_anti2 ⟨ha_c₁.le, hc₁_b.le⟩ ⟨ha_c₁.le.trans hx.1.le, hxb⟩ hx.1.le
    · exact hH₁_t₀ ▸ hH₁_mono3 hbx hb_t₀.le hx.2.le
  have hH₁_nonneg_t₀ : ∀ x ∈ Ioi t₀, 0 ≤ H₁ x := fun x hx ↦
    hH₁_t₀ ▸ hH₁_mono3 hb_t₀.le (hb_t₀.le.trans hx.le) hx.le
  -- Step 5: H ≥ 0 on [0, ∞) by piecewise monotonicity on [0, 1], [1, c₁], [c₁, t₀], [t₀, ∞)
  have hH_nonneg : 0 ≤ H t := by
    rcases le_total t 1 with ht1 | h1t
    · have ha := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
        (hcontH.mono fun x hx ↦ hx.1)
        (fun x hx ↦ by rw [interior_Icc] at hx; exact (hdH x hx.1).hasDerivWithinAt)
        (fun x hx ↦ by rw [interior_Icc] at hx; exact hH₁_nonpos_01 x hx)
      exact hH_1 ▸ ha ⟨ht, ht1⟩ ⟨zero_le_one, le_rfl⟩ ht1
    · rcases le_total t c₁ with htc | hct
      · have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 c₁)
          (hcontH.mono fun x hx ↦ le_trans zero_le_one hx.1)
          (fun x hx ↦ by
            rw [interior_Icc] at hx
            exact (hdH x (lt_trans zero_lt_one hx.1)).hasDerivWithinAt)
          (fun x hx ↦ by rw [interior_Icc] at hx; exact hH₁_nonneg_1c x hx)
        exact hH_1 ▸ hm ⟨le_rfl, h1_c₁.le⟩ ⟨h1t, htc⟩ h1t
      · rcases le_total t t₀ with htt₀ | ht₀t
        · have ha := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc c₁ t₀)
            (hcontH.mono fun x hx ↦ le_trans (le_trans zero_le_one h1_c₁.le) hx.1)
            (fun x hx ↦ by
              rw [interior_Icc] at hx
              exact (hdH x (lt_trans (lt_trans zero_lt_one h1_c₁) hx.1)).hasDerivWithinAt)
            (fun x hx ↦ by rw [interior_Icc] at hx; exact hH₁_nonpos_ct₀ x hx)
          exact hH_t₀ ▸ ha ⟨hct, htt₀⟩ ⟨hc₁_t₀.le, le_rfl⟩ htt₀
        · have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₀)
            (hcontH.mono fun x hx ↦ le_trans (le_trans zero_le_one h1_lt_t₀.le) hx)
            (fun x hx ↦ by
              rw [interior_Ici] at hx
              exact (hdH x (lt_trans (lt_trans zero_lt_one h1_lt_t₀) hx)).hasDerivWithinAt)
            (fun x hx ↦ by rw [interior_Ici] at hx; exact hH₁_nonneg_t₀ x hx)
          exact hH_t₀ ▸ hm le_rfl ht₀t ht₀t
  simpa only [H, sub_nonneg] using hH_nonneg

/-- Full two-point Latała–Oleszkiewicz inequality for arbitrary real `x, y`. -/
private theorem twoPoint_latalaOleszkiewicz {p₁ p₂ q : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hsum : p₁ + p₂ = 1) (hlt : p₂ < p₁) (hq : 2 < q) (x y : ℝ) :
    (p₁ * |x| ^ q + p₂ * |y| ^ q) ^ (2 / q) ≤
      (p₁ * x + p₂ * y) ^ 2 +
        ((p₁ ^ (2 - 2 / q) - p₂ ^ (2 - 2 / q)) / (p₂ ^ (-(2 / q)) - p₁ ^ (-(2 / q)))) *
          (y - x) ^ 2 := by
  have hq0 : 0 < q := by linarith
  set A := (p₁ ^ (2 - 2 / q) - p₂ ^ (2 - 2 / q)) / (p₂ ^ (-(2 / q)) - p₁ ^ (-(2 / q)))
  have hc_ge : p₁ * p₂ ≤ A := by
    have hsinh := c_eq_sinh_ratio hp₁ hp₂ hlt hq
    have hlog : Real.log (p₂ / p₁) < 0 :=
      Real.log_neg (div_pos hp₂ hp₁) ((div_lt_one hp₁).mpr hlt)
    set t := -Real.log (p₂ / p₁)
    have ht : 0 < t := neg_pos.mpr hlog
    have hsh := mul_sinh_le_sinh_mul (r := q - 1) (u := t / q) (by linarith) (div_pos ht hq0).le
    have hsh1_pos : 0 < Real.sinh (t / q) := sinh_pos_of_pos (div_pos ht hq0)
    have harg1 : -(1 - 1 / q) * Real.log (p₂ / p₁) = (q - 1) * (t / q) := by
      simp only [t]; field_simp [hq0.ne']
    have harg2 : -(1 / q) * Real.log (p₂ / p₁) = t / q := by simp only [t]; ring
    rw [harg1, harg2] at hsinh
    have hc1 : 1 ≤ A / (p₁ * p₂) := by
      have hAe : A / (p₁ * p₂) = (p₁ ^ (2 - 2 / q) - p₂ ^ (2 - 2 / q)) /
          (p₁ * p₂ * (p₂ ^ (-(2 / q)) - p₁ ^ (-(2 / q)))) := by
        simp only [A]; rw [div_div, mul_comm (p₁ * p₂)]
      rw [hAe, hsinh, one_le_div hsh1_pos]
      nlinarith [hsh, hsh1_pos]
    exact (one_le_div (mul_pos hp₁ hp₂)).mp hc1
  have hsign : (p₁ * |x| + p₂ * |y|) ^ 2 + A * (|y| - |x|) ^ 2 ≤
      (p₁ * x + p₂ * y) ^ 2 + A * (y - x) ^ 2 := by
    have hdiff : ((p₁ * x + p₂ * y) ^ 2 + A * (y - x) ^ 2) -
        ((p₁ * |x| + p₂ * |y|) ^ 2 + A * (|y| - |x|) ^ 2) =
        2 * (A - p₁ * p₂) * (|x| * |y| - x * y) := by
      linear_combination -(p₁ ^ 2 + A) * sq_abs x - (p₂ ^ 2 + A) * sq_abs y
    have hxy : 0 ≤ |x| * |y| - x * y := by
      rw [← abs_mul]; exact sub_nonneg.mpr (le_abs_self _)
    nlinarith
  refine le_trans ?_ hsign
  set a := |x|
  set b := |y|
  have ha : 0 ≤ a := abs_nonneg x
  have hb : 0 ≤ b := abs_nonneg y
  have hpos_case : ∀ u : ℝ, 0 < u →
      (p₁ * u ^ q + p₂ * b ^ q) ^ (2 / q) ≤ (p₁ * u + p₂ * b) ^ 2 + A * (b - u) ^ 2 := by
    intro u hu
    have h1 := twoPoint_latalaOleszkiewicz_nonneg_one hp₁ hp₂ hsum hlt hq (div_nonneg hb hu.le)
    have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
    have hlhs : u ^ 2 * (p₁ + p₂ * (b / u) ^ q) ^ (2 / q) =
        (p₁ * u ^ q + p₂ * b ^ q) ^ (2 / q) := by
      have hu2 : u ^ 2 = (u ^ q) ^ (2 / q) := by
        rw [← Real.rpow_mul hu.le, mul_div_cancel₀ _ hq0.ne', Real.rpow_two]
      rw [hu2, ← Real.mul_rpow (Real.rpow_nonneg hu.le q)
        (add_nonneg hp₁.le (mul_nonneg hp₂.le (Real.rpow_nonneg (div_nonneg hb hu.le) q)))]
      congr 1
      rw [mul_add, mul_comm (u ^ q) p₁, Real.div_rpow hb hu.le]
      have huq : u ^ q ≠ 0 := (Real.rpow_pos_of_pos hu q).ne'
      field_simp [huq]
    have hrhs : u ^ 2 * ((p₁ + p₂ * (b / u)) ^ 2 + A * (b / u - 1) ^ 2) =
        (p₁ * u + p₂ * b) ^ 2 + A * (b - u) ^ 2 := by
      field_simp [hu.ne']
    linarith
  rcases ha.eq_or_lt with h0 | ha_pos
  · rw [← h0]
    have hcontL : ContinuousOn (fun u : ℝ ↦ (p₁ * u ^ q + p₂ * b ^ q) ^ (2 / q)) (Ici 0) := by
      have hpq : ContinuousOn (fun u : ℝ ↦ u ^ q) (Ici 0) :=
        ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hq0.le
      exact ContinuousOn.rpow_const
        ((continuousOn_const.mul hpq).add continuousOn_const)
        fun _ _ ↦ Or.inr (div_nonneg (by norm_num) hq0.le)
    have hcontR : ContinuousOn (fun u : ℝ ↦ (p₁ * u + p₂ * b) ^ 2 + A * (b - u) ^ 2) (Ici 0) :=
      (((continuousOn_const.mul continuousOn_id).add continuousOn_const).pow 2).add
        (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2))
    have hlim : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) Filter.atTop
        (nhdsWithin 0 (Ici 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_add_atTop_nat 1)),
        Filter.Eventually.of_forall fun n ↦ show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ by positivity⟩
    exact le_of_tendsto_of_tendsto
      ((hcontL 0 le_rfl).tendsto.comp hlim) ((hcontR 0 le_rfl).tendsto.comp hlim)
      (Filter.Eventually.of_forall fun n ↦ hpos_case _ (by positivity))
  · exact hpos_case a ha_pos

end TwoPointLatalaOleszkiewicz

section Tensorization

/-! ### Minkowski tensorization of $(2, q)$-hypercontractivity -/

/-- Finite-sum Minkowski inequality for nonnegative functions and `1 ≤ r`. -/
private theorem finset_Lp_sum_le_of_nonneg {α β : Type*} (s : Finset α)
    (t : Finset β) {r : ℝ} (hr : 1 ≤ r) (f : α → β → ℝ) (hf : ∀ a ∈ s, ∀ b ∈ t, 0 ≤ f a b) :
    (∑ b ∈ t, (∑ a ∈ s, f a b) ^ r) ^ (1 / r) ≤
      ∑ a ∈ s, (∑ b ∈ t, f a b ^ r) ^ (1 / r) := by
  classical
  have hr0 : 0 < r := by linarith
  induction s using Finset.induction_on with
  | empty =>
    simp [Real.zero_rpow hr0.ne', Real.zero_rpow (inv_ne_zero hr0.ne')]
  | insert a₀ s ha₀ ih =>
    have hsum_eq : ∀ b ∈ t, ∑ a ∈ insert a₀ s, f a b = f a₀ b + ∑ a ∈ s, f a b :=
      fun b _ ↦ Finset.sum_insert ha₀
    have h1 : (∑ b ∈ t, (∑ a ∈ insert a₀ s, f a b) ^ r) ^ (1 / r) =
        (∑ b ∈ t, (f a₀ b + ∑ a ∈ s, f a b) ^ r) ^ (1 / r) := by
      congr 1
      exact Finset.sum_congr rfl fun b hb ↦ by rw [hsum_eq b hb]
    rw [h1, Finset.sum_insert ha₀]
    have hadd := Real.Lp_add_le_of_nonneg (s := t) (f := fun b ↦ f a₀ b)
      (g := fun b ↦ ∑ a ∈ s, f a b) hr
      (fun b hb ↦ hf a₀ (Finset.mem_insert_self a₀ s) b hb)
      (fun b hb ↦ Finset.sum_nonneg fun a ha ↦ hf a (Finset.mem_insert_of_mem ha) b hb)
    exact hadd.trans
      (add_le_add le_rfl (ih fun a ha b hb ↦ hf a (Finset.mem_insert_of_mem ha) b hb))

/-- Weighted Minkowski inequality for `L^{q/2}` on a product cube `ι ⊕ κ` when `2 ≤ q`. -/
private theorem pBiasedLpNorm_sq_bernoulliAverage_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 2 ≤ q)
    (g : (ι → Bool) → (κ → Bool) → ℝ) :
    (bernoulliAverage p fun x₂ ↦
        (bernoulliAverage p fun x₁ ↦ g x₁ x₂ ^ 2) ^ (q / 2)) ^ (2 / q) ≤
      bernoulliAverage p fun x₁ ↦ pBiasedLpNorm p q (fun x₂ ↦ g x₁ x₂) ^ 2 := by
  have hq0 : 0 < q := by linarith
  set r := q / 2
  have hr : 1 ≤ r := by simp only [r]; linarith
  have hr0 : 0 < r := by linarith
  have hinv : 1 / r = 2 / q := by simp only [r]; field_simp [hq0.ne']
  let F : (ι → Bool) → (κ → Bool) → ℝ :=
    fun x₁ x₂ ↦ bernoulliWeight p x₂ ^ r⁻¹ * (bernoulliWeight p x₁ * g x₁ x₂ ^ 2)
  have hF_nn : ∀ x₁ ∈ (Finset.univ : Finset (ι → Bool)),
      ∀ x₂ ∈ (Finset.univ : Finset (κ → Bool)), 0 ≤ F x₁ x₂ := fun x₁ _ x₂ _ ↦
    mul_nonneg (Real.rpow_nonneg (bernoulliWeight_nonneg hp0 hp1 x₂) _)
      (mul_nonneg (bernoulliWeight_nonneg hp0 hp1 x₁) (sq_nonneg _))
  have hmink := finset_Lp_sum_le_of_nonneg Finset.univ Finset.univ hr F hF_nn
  have hlhs : (∑ x₂ : κ → Bool, (∑ x₁ : ι → Bool, F x₁ x₂) ^ r) ^ (1 / r) =
      (bernoulliAverage p fun x₂ ↦
        (bernoulliAverage p fun x₁ ↦ g x₁ x₂ ^ 2) ^ (q / 2)) ^ (2 / q) := by
    rw [hinv]
    congr 1
    unfold bernoulliAverage
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    simp only [F, ← Finset.mul_sum]
    have hw₂ := bernoulliWeight_nonneg hp0 hp1 x₂
    have hs_nn : 0 ≤ ∑ x₁ : ι → Bool, bernoulliWeight p x₁ * g x₁ x₂ ^ 2 :=
      Finset.sum_nonneg fun x₁ _ ↦ mul_nonneg (bernoulliWeight_nonneg hp0 hp1 x₁) (sq_nonneg _)
    rw [Real.mul_rpow (Real.rpow_nonneg hw₂ _) hs_nn, ← Real.rpow_mul hw₂,
      inv_mul_cancel₀ hr0.ne', Real.rpow_one]
  have hrhs : ∑ x₁ : ι → Bool, (∑ x₂ : κ → Bool, F x₁ x₂ ^ r) ^ (1 / r) =
      bernoulliAverage p fun x₁ ↦ pBiasedLpNorm p q (fun x₂ ↦ g x₁ x₂) ^ 2 := by
    unfold bernoulliAverage
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    have hw₁ := bernoulliWeight_nonneg hp0 hp1 x₁
    have hinner : ∑ x₂ : κ → Bool, F x₁ x₂ ^ r =
        bernoulliWeight p x₁ ^ r * bernoulliAverage p (fun x₂ ↦ |g x₁ x₂| ^ q) := by
      unfold bernoulliAverage
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      have hw₂ := bernoulliWeight_nonneg hp0 hp1 x₂
      simp only [F]
      rw [Real.mul_rpow (Real.rpow_nonneg hw₂ _) (mul_nonneg hw₁ (sq_nonneg _)),
        ← Real.rpow_mul hw₂, inv_mul_cancel₀ hr0.ne', Real.rpow_one,
        Real.mul_rpow hw₁ (sq_nonneg _), ← sq_abs (g x₁ x₂), ← Real.rpow_natCast,
        ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat, show (2 : ℝ) * r = q by simp [r]; ring]
      ring
    rw [hinner, Real.mul_rpow (Real.rpow_nonneg hw₁ _)
      (bernoulliAverage_nonneg hp0 hp1 fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul hw₁, mul_one_div_cancel hr0.ne', Real.rpow_one, hinv]
    congr 1
    exact (pBiasedLpNorm_sq_eq hp0 hp1 (fun x₂ ↦ g x₁ x₂)).symm
  linarith

private theorem hypercontractivity_transfer {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {p q γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (e : α ≃ β)
    (hα : ∀ g : (α → Bool) → ℝ, pBiasedLpNorm p q (pBiasedNoiseOp p γ g) ≤ pBiasedLpNorm p 2 g)
    (g : (β → Bool) → ℝ) :
    pBiasedLpNorm p q (pBiasedNoiseOp p γ g) ≤ pBiasedLpNorm p 2 g := by
  let g' : (α → Bool) → ℝ := fun x ↦ g (fun j ↦ x (e.symm j))
  have h1 := hα g'
  have hn : pBiasedNoiseOp p γ g' = fun x ↦ pBiasedNoiseOp p γ g (fun j ↦ x (e.symm j)) :=
    funext fun x ↦ pBiasedNoiseOp_reindex e hp0 hp1 γ g x
  rw [hn, pBiasedLpNorm_reindex e, pBiasedLpNorm_reindex e] at h1
  exact h1

/-- Tensorization of $p$-biased $(2, q)$-hypercontractivity: if $\|T_\gamma f\|_q \le \|f\|_2$
holds on a single bit `Unit → Bool`, then it holds on every finite cube `ι → Bool`. -/
private theorem pBiasedLpNorm_noiseOp_le_two_of_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 2 ≤ q)
    (hunit : ∀ f : (Unit → Bool) → ℝ,
      pBiasedLpNorm p q (pBiasedNoiseOp p γ f) ≤ pBiasedLpNorm p 2 f)
    (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p q (pBiasedNoiseOp p γ f) ≤ pBiasedLpNorm p 2 f := by
  have hq0 : 0 < q := by linarith
  have hstep : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β],
      (∀ g : (α → Bool) → ℝ, pBiasedLpNorm p q (pBiasedNoiseOp p γ g) ≤ pBiasedLpNorm p 2 g) →
      (∀ g : (β → Bool) → ℝ, pBiasedLpNorm p q (pBiasedNoiseOp p γ g) ≤ pBiasedLpNorm p 2 g) →
      (∀ g : (α ⊕ β → Bool) → ℝ,
        pBiasedLpNorm p q (pBiasedNoiseOp p γ g) ≤ pBiasedLpNorm p 2 g) := by
    intro α β _ _ _ _ hα hβ g
    let h : (α → Bool) → (β → Bool) → ℝ :=
      fun x₁ x₂ ↦ pBiasedNoiseOp p γ (fun y₂ ↦ g (Sum.elim x₁ y₂)) x₂
    have hT : ∀ x₁ x₂, pBiasedNoiseOp p γ g (Sum.elim x₁ x₂) =
        pBiasedNoiseOp p γ (fun y₁ ↦ h y₁ x₂) x₁ :=
      fun x₁ x₂ ↦ pBiasedNoiseOp_sumElim hp0 hp1 γ g x₁ x₂
    suffices hsq : pBiasedLpNorm p q (pBiasedNoiseOp p γ g) ^ 2 ≤ pBiasedLpNorm p 2 g ^ 2 by
      nlinarith [pBiasedLpNorm_nonneg hp0.le hp1.le q (pBiasedNoiseOp p γ g),
        pBiasedLpNorm_nonneg hp0.le hp1.le 2 g]
    have h1 : pBiasedLpNorm p q (pBiasedNoiseOp p γ g) ^ 2 =
        (bernoulliAverage p fun x₂ ↦
          (pBiasedLpNorm p q (fun x₁ ↦ pBiasedNoiseOp p γ (fun y₁ ↦ h y₁ x₂) x₁) ^ 2) ^
            (q / 2)) ^ (2 / q) := by
      rw [pBiasedLpNorm_sq_eq hp0.le hp1.le]
      congr 1
      rw [bernoulliAverage_sumElim]
      have hswap : bernoulliAverage p (fun x₁ : α → Bool ↦
          bernoulliAverage p (fun x₂ : β → Bool ↦
            |pBiasedNoiseOp p γ g (Sum.elim x₁ x₂)| ^ q)) =
          bernoulliAverage p (fun x₂ : β → Bool ↦
            bernoulliAverage p (fun x₁ : α → Bool ↦
              |pBiasedNoiseOp p γ g (Sum.elim x₁ x₂)| ^ q)) := by
        unfold bernoulliAverage
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ by ring
      rw [hswap]
      unfold bernoulliAverage
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      congr 1
      dsimp only
      rw [pBiasedLpNorm_sq_eq hp0.le hp1.le]
      have hnn2 := bernoulliAverage_nonneg hp0.le hp1.le
        fun x₁ ↦ Real.rpow_nonneg (abs_nonneg (pBiasedNoiseOp p γ (fun y₁ ↦ h y₁ x₂) x₁)) q
      rw [← Real.rpow_mul hnn2, show 2 / q * (q / 2) = 1 by field_simp [hq0.ne'], Real.rpow_one]
      unfold bernoulliAverage
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [hT x₁ x₂]
    have h2 : (bernoulliAverage p fun x₂ ↦
          (pBiasedLpNorm p q (fun x₁ ↦ pBiasedNoiseOp p γ (fun y₁ ↦ h y₁ x₂) x₁) ^ 2) ^
            (q / 2)) ^ (2 / q) ≤
        (bernoulliAverage p fun x₂ ↦
          (bernoulliAverage p fun x₁ ↦ h x₁ x₂ ^ 2) ^ (q / 2)) ^ (2 / q) := by
      refine Real.rpow_le_rpow
        (bernoulliAverage_nonneg hp0.le hp1.le fun _ ↦ Real.rpow_nonneg (sq_nonneg _) _)
        (bernoulliAverage_mono hp0.le hp1.le fun x₂ ↦ ?_) (div_nonneg (by norm_num) hq0.le)
      refine Real.rpow_le_rpow (sq_nonneg _) ?_ (by positivity)
      rw [← pBiasedLpNorm_two_sq hp0.le hp1.le]
      exact pow_le_pow_left₀ (pBiasedLpNorm_nonneg hp0.le hp1.le q _) (hα (fun y₁ ↦ h y₁ x₂)) 2
    have h3 := pBiasedLpNorm_sq_bernoulliAverage_le hp0.le hp1.le hq h
    have h4 : bernoulliAverage p (fun x₁ ↦ pBiasedLpNorm p q (fun x₂ ↦ h x₁ x₂) ^ 2) ≤
        pBiasedLpNorm p 2 g ^ 2 := by
      rw [pBiasedLpNorm_two_sq hp0.le hp1.le, bernoulliAverage_sumElim]
      refine bernoulliAverage_mono hp0.le hp1.le fun x₁ ↦ ?_
      rw [← pBiasedLpNorm_two_sq hp0.le hp1.le]
      exact pow_le_pow_left₀ (pBiasedLpNorm_nonneg hp0.le hp1.le q _)
        (hβ (fun y₂ ↦ g (Sum.elim x₁ y₂))) 2
    linarith
  have hfin : ∀ n : ℕ, ∀ g : (Fin n → Bool) → ℝ,
      pBiasedLpNorm p q (pBiasedNoiseOp p γ g) ≤ pBiasedLpNorm p 2 g := by
    intro n
    induction n with
    | zero =>
      intro g
      rw [pBiasedLpNorm_of_isEmpty hq0.ne' _ (fun i ↦ Fin.elim0 i),
        pBiasedLpNorm_of_isEmpty (by norm_num : (2 : ℝ) ≠ 0) _ (fun i ↦ Fin.elim0 i),
        pBiasedNoiseOp_of_isEmpty hp0 hp1]
    | succ n ih =>
      have e : Fin n ⊕ Unit ≃ Fin (n + 1) :=
        (Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv
      exact hypercontractivity_transfer hp0 hp1 e (hstep ih hunit)
  exact hypercontractivity_transfer hp0 hp1 (Fintype.equivFin ι).symm (hfin (Fintype.card ι)) f

end Tensorization

section MainTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-bit optimal Latała–Oleszkiewicz $(2, q)$-hypercontractivity for
`0 < p < 1/2`, `2 < q`. -/
private theorem pBiased_hypercontractivity_ii_unit_of_lt_half {p q : ℝ} (hp0 : 0 < p)
    (hph : p < 1 / 2) (hq : 2 < q) (f : (Unit → Bool) → ℝ) :
    pBiasedLpNorm p q (pBiasedNoiseOp p (rhoLatalaOleszkiewicz p q / √(q - 1)) f) ≤
      pBiasedLpNorm p 2 f := by
  have hp1 : p < 1 := by linarith
  have hpne : p ≠ 1 / 2 := hph.ne
  have hq0 : 0 < q := by linarith
  set p₁ := 1 - p
  set p₂ := p
  have hp₁ : 0 < p₁ := by linarith
  have hp₂ : 0 < p₂ := hp0
  have hsum : p₁ + p₂ = 1 := by ring
  have hlt : p₂ < p₁ := by linarith
  have hlam : biasMin p = p₂ := min_eq_left hlt.le
  set γ := rhoLatalaOleszkiewicz p q / √(q - 1)
  have hγ_pos : 0 < γ :=
    div_pos (rhoLatalaOleszkiewicz_pos hp0 hp1 hq.le) (Real.sqrt_pos.mpr (by linarith))
  have hγ_sq : γ ^ 2 = Real.sinh (-(1 / q) * Real.log (p₂ / p₁)) /
      Real.sinh (-(1 - 1 / q) * Real.log (p₂ / p₁)) := by
    have hrho_eq : rhoLatalaOleszkiewicz p q =
        √(q - 1) * √(Real.sinh (-(1 / q) * Real.log (p₂ / p₁)) /
          Real.sinh (-(1 - 1 / q) * Real.log (p₂ / p₁))) := by
      unfold rhoLatalaOleszkiewicz
      rw [ite_eq_right (fun h ↦ absurd h hpne), hlam]
    have hq1 : 0 < q - 1 := by linarith
    have hlog : Real.log (p₂ / p₁) < 0 := Real.log_neg (div_pos hp₂ hp₁) ((div_lt_one hp₁).mpr hlt)
    have h1 : 0 < -(1 / q) * Real.log (p₂ / p₁) := by
      have : 0 < 1 / q := one_div_pos.mpr hq0
      nlinarith
    have h2 : 0 < -(1 - 1 / q) * Real.log (p₂ / p₁) := by
      have : 0 < 1 - 1 / q := by
        rw [sub_pos, one_div]; exact inv_lt_one_of_one_lt₀ (by linarith)
      nlinarith
    simp only [γ, hrho_eq, div_pow, mul_pow]
    rw [Real.sq_sqrt hq1.le, Real.sq_sqrt (div_nonneg (sinh_pos_of_pos h1).le
      (sinh_pos_of_pos h2).le)]
    field_simp [hq1.ne']
  have hγ_inv : p₁ * p₂ / γ ^ 2 =
      (p₁ ^ (2 - 2 / q) - p₂ ^ (2 - 2 / q)) / (p₂ ^ (-(2 / q)) - p₁ ^ (-(2 / q))) := by
    rw [hγ_sq, div_div_eq_mul_div]
    have hsinh := c_eq_sinh_ratio hp₁ hp₂ hlt hq
    have hmul_div : p₁ * p₂ * Real.sinh (-(1 - 1 / q) * Real.log (p₂ / p₁)) /
        Real.sinh (-(1 / q) * Real.log (p₂ / p₁)) =
        p₁ * p₂ * (Real.sinh (-(1 - 1 / q) * Real.log (p₂ / p₁)) /
          Real.sinh (-(1 / q) * Real.log (p₂ / p₁))) := by ring
    rw [hmul_div, ← hsinh]
    field_simp [(mul_pos hp₁ hp₂).ne']
  set x := pBiasedNoiseOp p γ f (fun _ ↦ false)
  set y := pBiasedNoiseOp p γ f (fun _ ↦ true)
  have hT_vals : x = p₁ * f (fun _ ↦ false) + p₂ * f (fun _ ↦ true) +
        γ * (p₂ * (f (fun _ ↦ false) - f (fun _ ↦ true))) ∧
      y = p₁ * f (fun _ ↦ false) + p₂ * f (fun _ ↦ true) +
        γ * (p₁ * (f (fun _ ↦ true) - f (fun _ ↦ false))) := by
    constructor
    · simp only [x, pBiasedNoiseOp_unit hp0 hp1 γ f false, Bool.false_eq_true, ↓reduceIte, p₁, p₂]
      ring
    · simp only [y, pBiasedNoiseOp_unit hp0 hp1 γ f true, Bool.true_eq_false, ↓reduceIte, p₁, p₂]
      ring
  have hmean : p₁ * x + p₂ * y = p₁ * f (fun _ ↦ false) + p₂ * f (fun _ ↦ true) := by
    rw [hT_vals.1, hT_vals.2]; ring
  have hdiff : y - x = γ * (f (fun _ ↦ true) - f (fun _ ↦ false)) := by
    rw [hT_vals.1, hT_vals.2]; ring
  have hl2 : pBiasedLpNorm p 2 f ^ 2 = (p₁ * x + p₂ * y) ^ 2 + (p₁ * p₂ / γ ^ 2) * (y - x) ^ 2 := by
    rw [pBiasedLpNorm_two_sq hp0.le hp1.le, bernoulliAverage_unit, hmean, hdiff]
    field_simp [hγ_pos.ne']
    linear_combination
      -(p₁ * p₂ * (f (fun _ ↦ false) - f (fun _ ↦ true)) ^ 2 +
        (p₁ * f (fun _ ↦ false) ^ 2 + p₂ * f (fun _ ↦ true) ^ 2)) * hsum
  have hlq : pBiasedLpNorm p q (pBiasedNoiseOp p γ f) ^ 2 =
      (p₁ * |x| ^ q + p₂ * |y| ^ q) ^ (2 / q) := by
    rw [pBiasedLpNorm_sq_eq hp0.le hp1.le, bernoulliAverage_unit]
  have hkey := twoPoint_latalaOleszkiewicz hp₁ hp₂ hsum hlt hq x y
  rw [← hγ_inv, ← hl2, ← hlq] at hkey
  nlinarith [pBiasedLpNorm_nonneg hp0.le hp1.le q (pBiasedNoiseOp p γ f),
    pBiasedLpNorm_nonneg hp0.le hp1.le 2 f]

/-- **Theorem `theorem_p-hypercontractivity`, item `(ii)`** (`main.tex:142-157`):
optimal $p$-biased $(2, q)$-hypercontractivity of Latała–Oleszkiewicz (2000). -/
theorem theorem_p_hypercontractivity_ii {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 2 ≤ q)
    (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p q (pBiasedNoiseOp p (rhoLatalaOleszkiewicz p q / √(q - 1)) f) ≤
      pBiasedLpNorm p 2 f := by
  by_cases hp : p = 1 / 2
  · subst hp
    have hrho : rhoLatalaOleszkiewicz (1 / 2) q = 1 := by simp [rhoLatalaOleszkiewicz]
    rw [hrho, pBiasedNoiseOp_one_half, pBiasedLpNorm_one_half, pBiasedLpNorm_one_half, one_div]
    exact Cslib.BitString.lpNorm_noiseOp_le_lpNorm_two hq
      (inv_nonneg.mpr (Real.sqrt_nonneg _)) le_rfl f
  · rcases hq.eq_or_lt with rfl | hq_gt
    · have hrho : rhoLatalaOleszkiewicz p 2 = 1 := by
        unfold rhoLatalaOleszkiewicz
        rw [ite_eq_right (fun h ↦ absurd h hp)]
        have hlam0 : 0 < biasMin p := biasMin_pos hp0 hp1
        have hlamh : biasMin p < 1 / 2 := biasMin_lt_half hp
        have h1lam : 0 < 1 - biasMin p := by linarith
        have hlog : Real.log (biasMin p / (1 - biasMin p)) < 0 :=
          Real.log_neg (div_pos hlam0 h1lam) ((div_lt_one h1lam).mpr (by linarith))
        have hpos : 0 < -(1 / 2) * Real.log (biasMin p / (1 - biasMin p)) := by nlinarith
        have hne : Real.sinh (-(1 / 2) * Real.log (biasMin p / (1 - biasMin p))) ≠ 0 :=
          (sinh_pos_of_pos hpos).ne'
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_self hne]
        norm_num
      rw [hrho, show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one, div_one,
        pBiasedNoiseOp_one hp0 hp1]
    · rcases lt_or_gt_of_ne hp with hlt | hgt
      · exact pBiasedLpNorm_noiseOp_le_two_of_unit hp0 hp1 hq_gt.le
          (pBiased_hypercontractivity_ii_unit_of_lt_half hp0 hlt hq_gt) f
      · have hrho_sym : rhoLatalaOleszkiewicz (1 - p) q = rhoLatalaOleszkiewicz p q := by
          unfold rhoLatalaOleszkiewicz
          rw [ite_eq_right (fun h ↦ absurd (by linarith : p = 1 / 2) hp),
            ite_eq_right (fun h ↦ absurd h hp), biasMin_one_sub]
        rw [pBiasedLpNorm_not p q, pBiasedLpNorm_not p 2 f]
        have hcongr : (fun x ↦ pBiasedNoiseOp p (rhoLatalaOleszkiewicz p q / √(q - 1)) f
            (fun i ↦ !(x i))) =
            pBiasedNoiseOp (1 - p) (rhoLatalaOleszkiewicz (1 - p) q / √(q - 1))
              (fun y ↦ f (fun i ↦ !(y i))) := by
          funext x
          rw [pBiasedNoiseOp_not hp0 hp1, hrho_sym]
        rw [hcongr]
        exact pBiasedLpNorm_noiseOp_le_two_of_unit (sub_pos.mpr hp1) (by linarith) hq_gt.le
          (pBiased_hypercontractivity_ii_unit_of_lt_half (sub_pos.mpr hp1) (by linarith) hq_gt) _

/-- Monotonicity of $(2, q)$-hypercontractivity in the smoothing parameter
$\rho \in [0, \rho_{\mathrm{LO}}]$. -/
theorem theorem_p_hypercontractivity_of_le_rhoLO {p q r : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : 2 ≤ q) (hr0 : 0 ≤ r) (hr : r ≤ rhoLatalaOleszkiewicz p q) (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p q (pBiasedNoiseOp p (r / √(q - 1)) f) ≤ pBiasedLpNorm p 2 f := by
  have hlo_pos : 0 < rhoLatalaOleszkiewicz p q := rhoLatalaOleszkiewicz_pos hp0 hp1 hq
  set δ := r / rhoLatalaOleszkiewicz p q
  have hδ0 : 0 ≤ δ := div_nonneg hr0 hlo_pos.le
  have hδ1 : δ ≤ 1 := (div_le_one hlo_pos).mpr hr
  have hsplit : pBiasedNoiseOp p (r / √(q - 1)) f =
      pBiasedNoiseOp p δ (pBiasedNoiseOp p (rhoLatalaOleszkiewicz p q / √(q - 1)) f) := by
    rw [pBiasedNoiseOp_noiseOp hp0 hp1]
    congr 1
    simp only [δ]
    field_simp [hlo_pos.ne']
  rw [hsplit]
  exact (pBiasedLpNorm_noiseOp_le hp0 hp1 hδ0 hδ1 (by linarith) _).trans
    (theorem_p_hypercontractivity_ii hp0 hp1 hq f)

/-- **Theorem `theorem_p-hypercontractivity`, item `(i)`** (`main.tex:142-153`):
O'Donnell's $p$-biased $(2, q)$-hypercontractivity with
$\rho(q) = \lambda^{\frac{1}{2} - \frac{1}{q}}$. -/
theorem theorem_p_hypercontractivity_i {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 2 ≤ q)
    (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p q (pBiasedNoiseOp p (rhoODonnell p q / √(q - 1)) f) ≤
      pBiasedLpNorm p 2 f :=
  theorem_p_hypercontractivity_of_le_rhoLO hp0 hp1 hq (rhoODonnell_pos hp0 hp1).le
    (rhoODonnell_le_rhoLatalaOleszkiewicz hp0 hp1 hq) f

/-- **Theorem `theorem_p-hypercontractivity`, item `(iii)`** (`main.tex:142-162`):
$p$-biased $(2, q)$-hypercontractivity with $\rho(q) = \sqrt{\frac{\lambda}{1 - \lambda}}$. -/
theorem theorem_p_hypercontractivity_iii {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 2 ≤ q)
    (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p q (pBiasedNoiseOp p (rhoSimple p / √(q - 1)) f) ≤
      pBiasedLpNorm p 2 f :=
  theorem_p_hypercontractivity_of_le_rhoLO hp0 hp1 hq (rhoSimple_pos hp0 hp1).le
    (rhoSimple_le_rhoLatalaOleszkiewicz hp0 hp1 hq) f

/-- The $q = \infty$ boundary case of Theorem `theorem_p-hypercontractivity` (`main.tex:170-177`):
$\|T_0 f\|_\infty = |E[f]| \le \|f\|_1 \le \|f\|_2$. -/
theorem theorem_p_hypercontractivity_infty {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (ι → Bool) → ℝ) :
    supNorm (pBiasedNoiseOp p 0 f) ≤ pBiasedLpNorm p 2 f := by
  have hconst : pBiasedNoiseOp p 0 f = fun _ ↦ bernoulliAverage p f :=
    funext (pBiasedNoiseOp_zero p f)
  have h1 : |bernoulliAverage p f| ≤ pBiasedLpNorm p 1 f := by
    rw [pBiasedLpNorm_one]
    unfold bernoulliAverage
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (bernoulliWeight_nonneg hp0.le hp1.le x)]
  rw [hconst, supNorm_const]
  exact h1.trans (pBiasedLpNorm_le_of_le hp0.le hp1.le zero_lt_one (by norm_num) f)

/-- **Corollary `corollary_p-hypercontractivity`** (`main.tex:211-231`):
for any smoothing parameter $\rho$ satisfying Theorem `theorem_p-hypercontractivity` and any
$0 \le \delta \le 1$, $\|T_{\rho_1(\delta)\delta} f\|_2 \le \|f\|_{1 + \delta^2}$. -/
theorem corollary_p_hypercontractivity {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {ρ : ℝ → ℝ}
    (hhyper : ∀ (g : (ι → Bool) → ℝ) {q : ℝ}, 2 ≤ q →
      pBiasedLpNorm p q (pBiasedNoiseOp p (ρ q / √(q - 1)) g) ≤ pBiasedLpNorm p 2 g)
    (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p 2 (pBiasedNoiseOp p (rhoOne ρ δ * δ) f) ≤
      pBiasedLpNorm p (1 + δ ^ 2) f := by
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · simp only [mul_zero, sq, add_zero]
    have hT0 : pBiasedLpNorm p 2 (pBiasedNoiseOp p 0 f) = |bernoulliAverage p f| := by
      have hconst : pBiasedNoiseOp p 0 f = fun _ ↦ bernoulliAverage p f :=
        funext (pBiasedNoiseOp_zero p f)
      rw [hconst, pBiasedLpNorm_const (by norm_num)]
    rw [hT0, pBiasedLpNorm_one]
    unfold bernoulliAverage
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (bernoulliWeight_nonneg hp0.le hp1.le x)]
  · set q := 1 / δ ^ 2 + 1
    have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
    have hδ2_le : δ ^ 2 ≤ 1 := by nlinarith
    have hq : 2 ≤ q := by
      simp only [q]
      have : 1 ≤ 1 / δ ^ 2 := (one_le_div hδ2_pos).mpr hδ2_le
      linarith
    have hq_gt : 1 < q := by linarith
    set r := 1 + δ ^ 2
    have hr_gt : 1 < r := by simp only [r]; linarith
    have hqr : q⁻¹ + r⁻¹ = 1 := by
      simp only [q, r]
      field_simp [hδ2_pos.ne']
      ring
    set γ := rhoOne ρ δ * δ
    have hγ_eq : γ = ρ q / √(q - 1) := by
      simp only [γ, rhoOne, q, add_sub_cancel_right]
      rw [one_div, Real.sqrt_inv, Real.sqrt_sq hδ_pos.le, div_inv_eq_mul]
    have hstep1 : pBiasedLpNorm p 2 (pBiasedNoiseOp p γ f) ^ 2 ≤
        pBiasedLpNorm p q (pBiasedNoiseOp p (γ ^ 2) f) * pBiasedLpNorm p r f := by
      rw [pBiasedInner_noiseOp_self hp0 hp1 γ f]
      exact pBiasedInner_le_mul_lpNorm hp0.le hp1.le hq_gt hr_gt hqr _ _
    have hstep2 : pBiasedLpNorm p q (pBiasedNoiseOp p (γ ^ 2) f) ≤
        pBiasedLpNorm p 2 (pBiasedNoiseOp p γ f) := by
      rw [sq, ← pBiasedNoiseOp_noiseOp hp0 hp1 γ γ f]
      simpa only [← hγ_eq] using hhyper (pBiasedNoiseOp p γ f) hq
    have hcomb : pBiasedLpNorm p 2 (pBiasedNoiseOp p γ f) ^ 2 ≤
        pBiasedLpNorm p 2 (pBiasedNoiseOp p γ f) * pBiasedLpNorm p r f :=
      hstep1.trans (mul_le_mul_of_nonneg_right hstep2 (pBiasedLpNorm_nonneg hp0.le hp1.le r f))
    have hnn := pBiasedLpNorm_nonneg hp0.le hp1.le 2 (pBiasedNoiseOp p γ f)
    rcases hnn.eq_or_lt with h0 | hpos
    · rw [← h0]; exact pBiasedLpNorm_nonneg hp0.le hp1.le r f
    · nlinarith

/-- Corollary `corollary_p-hypercontractivity` instantiated for smoothing parameter `(i)`. -/
theorem corollary_p_hypercontractivity_i {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p 2 (pBiasedNoiseOp p (rhoOne (rhoODonnell p) δ * δ) f) ≤
      pBiasedLpNorm p (1 + δ ^ 2) f :=
  corollary_p_hypercontractivity hp0 hp1 hδ0 hδ1
    (fun g {_} hq ↦ theorem_p_hypercontractivity_i hp0 hp1 hq g) f

/-- Corollary `corollary_p-hypercontractivity` instantiated for smoothing parameter `(ii)`. -/
theorem corollary_p_hypercontractivity_ii {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p 2 (pBiasedNoiseOp p (rhoOne (rhoLatalaOleszkiewicz p) δ * δ) f) ≤
      pBiasedLpNorm p (1 + δ ^ 2) f :=
  corollary_p_hypercontractivity hp0 hp1 hδ0 hδ1
    (fun g {_} hq ↦ theorem_p_hypercontractivity_ii hp0 hp1 hq g) f

/-- Corollary `corollary_p-hypercontractivity` instantiated for smoothing parameter `(iii)`. -/
theorem corollary_p_hypercontractivity_iii {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p 2 (pBiasedNoiseOp p (rhoOne (fun _ ↦ rhoSimple p) δ * δ) f) ≤
      pBiasedLpNorm p (1 + δ ^ 2) f :=
  corollary_p_hypercontractivity hp0 hp1 hδ0 hδ1
    (fun g {_} hq ↦ theorem_p_hypercontractivity_iii hp0 hp1 hq g) f

end MainTheorems

end Papers.arxiv_2406_10772
