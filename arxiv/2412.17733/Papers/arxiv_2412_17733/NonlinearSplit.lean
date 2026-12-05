module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy E. Faver, Hermen Jan Hupkes, J.
   Douglas Wright, "Small-amplitude periodic traveling waves in dimer Fermi-Pasta-Ulam-Tsingou
   lattices", arXiv:2412.17733, https://arxiv.org/abs/2412.17733v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17733.GradientProperties

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Zero-Derivative-Loss Nonlinear Splitting for Dimer FPUT Traveling Waves

This module establishes under standard Lean axioms the zero-derivative-loss nonlinear split
`forceNonlinear`, integral factorization `forceQuadIntegral` and `forceFactored`, quadratic
bounds, and local Lipschitz estimates for `PhibAt` and `Phib` from `arXiv:2412.17733v1`.

## Main declarations

* `Papers.arxiv_2412_17733.forceNonlinear`, `PhibAt_eq_linL_sub`, `Phib_eq_linL_sub`
* `Papers.arxiv_2412_17733.forceQuadIntegral`, `forceFactored`
* `Papers.arxiv_2412_17733.forceNonlinear_smul_eq_smul_forceFactored`
* `Papers.arxiv_2412_17733.norm_forceNonlinear_le`, `norm_forceFactored_le`,
  `norm_forceFactored_sub_le`, `norm_forceNonlinear_sub_le`

## Source correspondence

* `arXiv:2412.17733v1`, Sections 3.3–3.5 and 6.2: zero-derivative-loss decomposition of `Phib_c`
  and integral factored quadratic/Lipschitz bounds on `SobolevPair s` (`s ≥ 2`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Sobolev Topology TauCeti
open scoped InnerProductSpace NNReal Sobolev.CircleRealSobolev

namespace Papers.arxiv_2412_17733

section Helpers

private theorem pair_ext {s : ℝ} {a b : SobolevPair s} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) :
    a = b :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private theorem norm_fst_le {s : ℝ} (p : SobolevPair s) : ‖p.fst‖ ≤ ‖p‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 <| by
    rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖p.snd‖]

private theorem norm_snd_le {s : ℝ} (p : SobolevPair s) : ‖p.snd‖ ≤ ‖p‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 <| by
    rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖p.fst‖]

private theorem norm_fst_sub_le {s : ℝ} (p q : SobolevPair s) : ‖p.fst - q.fst‖ ≤ ‖p - q‖ := by
  rw [← WithLp.sub_fst]; exact norm_fst_le _

private theorem norm_snd_sub_le {s : ℝ} (p q : SobolevPair s) : ‖p.snd - q.snd‖ ≤ ‖p - q‖ := by
  rw [← WithLp.sub_snd]; exact norm_snd_le _

private theorem norm_pair_le_two_mul {s : ℝ} {p : SobolevPair s} {B : ℝ} (hB : 0 ≤ B)
    (h1 : ‖p.fst‖ ≤ B) (h2 : ‖p.snd‖ ≤ B) : ‖p‖ ≤ 2 * B :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 <| by
    rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2,
      sq_nonneg B]

private theorem contDiff_deriv_nat {n : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ (n + 1 : ℕ) g) :
    ContDiff ℝ n (deriv g) :=
  (by exact_mod_cast hg : ContDiff ℝ ((n : WithTop ℕ∞) + 1) g).deriv'

private theorem contDiff_deriv_top {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv g) :=
  contDiff_infty.2 fun n ↦ contDiff_deriv_nat (contDiff_infty.1 hg (n + 1))

end Helpers

/-! ### Zero-derivative-loss nonlinear split and factored integral bounds -/

section NonlinearSplit

/-- Nonlinear spring force `Vb'(p) - (p₁, κ p₂)` on `SobolevPair s` (`s > 1 / 2`). -/
def forceNonlinear {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) (κ : ℝ)
    (p : SobolevPair s) : SobolevPair s :=
  forceMap hs V₁ V₂ p - WithLp.toLp 2 (p.fst, κ • p.snd)

theorem forceNonlinear_def {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) (κ : ℝ) :
    forceNonlinear hs V₁ V₂ κ = fun p : SobolevPair s ↦
      forceMap hs V₁ V₂ p - WithLp.toLp 2 (p.fst, κ • p.snd) := by rfl

@[simp]
theorem forceNonlinear_fst {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) (κ : ℝ) (p : SobolevPair s) :
    (forceNonlinear hs V₁ V₂ κ p).fst =
      CircleRealSobolev.nemytskii hs (deriv V₁) p.fst - p.fst := by
  rw [forceNonlinear_def]; simp

@[simp]
theorem forceNonlinear_snd {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) (κ : ℝ) (p : SobolevPair s) :
    (forceNonlinear hs V₁ V₂ κ p).snd =
      CircleRealSobolev.nemytskii hs (deriv V₂) p.snd - κ • p.snd := by
  rw [forceNonlinear_def]; simp

@[simp]
theorem forceNonlinear_zero {s : ℝ} (hs : 1 / 2 < s) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : deriv V₁ 0 = 0) (hV₂ : deriv V₂ 0 = 0) (κ : ℝ) :
    forceNonlinear hs V₁ V₂ κ 0 = 0 :=
  pair_ext (by simp [CircleRealSobolev.nemytskii_zero, hV₁])
    (by simp [CircleRealSobolev.nemytskii_zero, hV₂])

theorem pairInclusion_forceNonlinear {r s : ℝ} (hs2 : 2 ≤ s) (hr : 1 / 2 < r) (hrs : r ≤ s)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (κ : ℝ) (p : SobolevPair s) :
    pairInclusion hrs (forceNonlinear (by linarith : 1 / 2 < s) V₁ V₂ κ p) =
      forceNonlinear hr V₁ V₂ κ (pairInclusion hrs p) := by
  have hd₁ : ContDiff ℝ ⌈s⌉₊ (deriv V₁) := contDiff_infty.1 (contDiff_deriv_top hV₁) _
  have hd₂ : ContDiff ℝ ⌈s⌉₊ (deriv V₂) := contDiff_infty.1 (contDiff_deriv_top hV₂) _
  refine pair_ext ?_ ?_
  · simp only [pairInclusion_apply, WithLp.toLp_fst, forceNonlinear_fst, map_sub,
      CircleRealSobolev.inclusion_nemytskii hs2 hr hrs hd₁]
  · simp only [pairInclusion_apply, WithLp.toLp_snd, forceNonlinear_snd, map_sub, map_smul,
      CircleRealSobolev.inclusion_nemytskii hs2 hr hrs hd₂]

private theorem linD_eq_neg_DeltaMinus {r s : ℝ} (h : r ≤ s) (κ ω : ℝ) (φ : SobolevPair s) :
    linD r s h κ ω φ = -DeltaMinus ω (pairInclusion h
      (WithLp.toLp 2 ((DeltaPlus ω φ).fst, κ • (DeltaPlus ω φ).snd))) := by
  apply ext_coeffPair; intro n
  have hexp : Complex.exp (I * (ω : ℂ) * n) * Complex.exp (-(I * (ω : ℂ) * n)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  ext i
  fin_cases i <;>
    simp only [coeffPair_linD, coeffPair_neg_apply, coeffPair_zero_coord, coeffPair_one_coord,
      PiLp.neg_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, symbolD_zero_zero, symbolD_zero_one,
      symbolD_one_zero, symbolD_one_one, DeltaMinus_fst, DeltaMinus_snd, DeltaPlus_fst,
      DeltaPlus_snd, pairInclusion_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      CircleRealSobolev.coeff_inclusion, CircleRealSobolev.coeff_add,
      CircleRealSobolev.coeff_neg_apply, CircleRealSobolev.coeff_sub,
      CircleRealSobolev.coeff_smul, CircleRealSobolev.coeff_shift, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_neg,
      Complex.real_smul] <;>
    rw [show Complex.exp (I * n * ω) = Complex.exp (I * (ω : ℂ) * n) by congr 1; ring,
      show Complex.exp (I * n * -ω) = Complex.exp (-(I * (ω : ℂ) * n)) by congr 1; ring,
      show Complex.exp (I * ((ω : ℂ) * n)) = Complex.exp (I * (ω : ℂ) * n) by congr 1; ring,
      show Complex.exp (-I * ((ω : ℂ) * n)) = Complex.exp (-(I * (ω : ℂ) * n)) by congr 1; ring]
  · ring
  · linear_combination -((1 + (κ : ℂ)) * φ.snd.coeff n) * hexp

/-- Zero-derivative-loss operator decomposition
`PhibAt ... V₁ V₂ m c φ ω = linL r s hrs κ m c ω φ - Δ_-(ω)(ι(forceNonlinear ... (Δ_+(ω) φ)))`.
-/
theorem PhibAt_eq_linL_sub {r s : ℝ} (hs2 : 2 ≤ s) (hrs : r + 2 ≤ s) (V₁ V₂ : ℝ → ℝ)
    (κ m c : ℝ) (φ : SobolevPair s) (ω : ℝ) :
    PhibAt hs2 hrs V₁ V₂ m c φ ω =
      linL r s hrs κ m c ω φ -
        DeltaMinus ω (pairInclusion (by linarith : r ≤ s)
          (forceNonlinear (by linarith : 1 / 2 < s) V₁ V₂ κ (DeltaPlus ω φ))) := by
  rw [PhibAt_eq_sub_DeltaMinus, forceNonlinear_def, map_sub, map_sub, linL_apply,
    linD_eq_neg_DeltaMinus (by linarith : r ≤ s) κ ω φ]; abel

/-- Base-space operator decomposition `Phib V₁ V₂ m c φ ω = linL 0 2 ... - Δ_-(ω)(ι(...))`. -/
theorem Phib_eq_linL_sub (V₁ V₂ : ℝ → ℝ) (κ m c : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    Phib V₁ V₂ m c φ ω =
      linL 0 2 (by norm_num) κ m c ω φ -
        DeltaMinus ω (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
          (forceNonlinear (by norm_num : (1 / 2 : ℝ) < 2) V₁ V₂ κ (DeltaPlus ω φ))) :=
  PhibAt_eq_linL_sub le_rfl (by norm_num) V₁ V₂ κ m c φ ω

private def quadInt {s : ℝ} (hs : 1 / 2 < s) (g : ℝ → ℝ) (a : ℝ) (u : CircleRealSobolev s) :
    CircleRealSobolev s :=
  ∫ t in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1,
    t • CircleRealSobolev.mul hs (CircleRealSobolev.mul hs
      (CircleRealSobolev.nemytskii hs (deriv (deriv g)) ((τ * t * a) • u)) u) u

private theorem continuous_quadInt_integrand {s : ℝ} (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⌈s⌉₊ + 2 : ℕ) g) (a : ℝ) (u : CircleRealSobolev s) :
    Continuous (Function.uncurry fun t τ : ℝ ↦
      t • CircleRealSobolev.mul (by linarith : 1 / 2 < s)
        (CircleRealSobolev.mul (by linarith : 1 / 2 < s)
          (CircleRealSobolev.nemytskii (by linarith : 1 / 2 < s) (deriv (deriv g))
            ((τ * t * a) • u)) u) u) :=
  (continuous_fst (X := ℝ) (Y := ℝ)).smul
    (((CircleRealSobolev.mul (by linarith : 1 / 2 < s)).flip u).continuous.comp
      (((CircleRealSobolev.mul (by linarith : 1 / 2 < s)).flip u).continuous.comp
        ((CircleRealSobolev.continuous_nemytskii hs2
          (contDiff_deriv_nat (contDiff_deriv_nat hg))).comp
          ((((continuous_snd (X := ℝ) (Y := ℝ)).mul
            (continuous_fst (X := ℝ) (Y := ℝ))).mul continuous_const).smul continuous_const))))

private theorem quadInt_outer_integrable {s : ℝ} (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⌈s⌉₊ + 2 : ℕ) g) (a : ℝ) (u : CircleRealSobolev s) :
    IntervalIntegrable (fun t ↦ ∫ τ in (0 : ℝ)..1,
      t • CircleRealSobolev.mul (by linarith : 1 / 2 < s)
        (CircleRealSobolev.mul (by linarith : 1 / 2 < s)
          (CircleRealSobolev.nemytskii (by linarith : 1 / 2 < s) (deriv (deriv g))
            ((τ * t * a) • u)) u) u) volume 0 1 :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (continuous_quadInt_integrand hs2 hg a u) 0 1).intervalIntegrable 0 1

private theorem quadInt_inner_integrable {s : ℝ} (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⌈s⌉₊ + 2 : ℕ) g) (a : ℝ) (u : CircleRealSobolev s) (t : ℝ) :
    IntervalIntegrable (fun τ ↦
      t • CircleRealSobolev.mul (by linarith : 1 / 2 < s)
        (CircleRealSobolev.mul (by linarith : 1 / 2 < s)
          (CircleRealSobolev.nemytskii (by linarith : 1 / 2 < s) (deriv (deriv g))
            ((τ * t * a) • u)) u) u) volume 0 1 :=
  ((continuous_quadInt_integrand hs2 hg a u).comp
    (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1

private theorem norm_mul_mul_le {s : ℝ} (hs : 1 / 2 < s) {x y z : CircleRealSobolev s}
    {bx by_ bz : ℝ} (hx : ‖x‖ ≤ bx) (hy : ‖y‖ ≤ by_) (hz : ‖z‖ ≤ bz) :
    ‖CircleRealSobolev.mul hs (CircleRealSobolev.mul hs x y) z‖ ≤
      ‖CircleRealSobolev.mul (s := s) hs‖ ^ 2 * bx * by_ * bz := by
  have h1 := (CircleRealSobolev.mul hs).le_opNorm₂ (CircleRealSobolev.mul hs x y) z
  have h2 := (CircleRealSobolev.mul hs).le_opNorm₂ x y
  have hbx : 0 ≤ bx := (norm_nonneg _).trans hx
  have hby : 0 ≤ by_ := (norm_nonneg _).trans hy
  calc _ ≤ ‖CircleRealSobolev.mul (s := s) hs‖ * (‖CircleRealSobolev.mul (s := s) hs‖ * ‖x‖ * ‖y‖)
        * ‖z‖ := h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2 (norm_nonneg (CircleRealSobolev.mul (s := s) hs)))
          (norm_nonneg z))
    _ ≤ ‖CircleRealSobolev.mul (s := s) hs‖ * (‖CircleRealSobolev.mul (s := s) hs‖ * bx * by_) *
        bz := by gcongr
    _ = _ := by ring

private theorem quadInt_eq_nemytskii {s : ℝ} (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⌈s⌉₊ + 2 : ℕ) g) (hg0 : g 0 = 0) (hdg0 : deriv g 0 = 0)
    (a : ℝ) (u : CircleRealSobolev s) :
    CircleRealSobolev.nemytskii (by linarith : 1 / 2 < s) g (a • u) =
      a ^ 2 • quadInt (by linarith : 1 / 2 < s) g a u := by
  have hs : (1 / 2 : ℝ) < s := by linarith
  have hdg : ContDiff ℝ (⌈s⌉₊ + 1 : ℕ) (deriv g) := contDiff_deriv_nat hg
  have hstep1 := CircleRealSobolev.nemytskii_sub_eq_integral hs2
    (hg.of_le (by exact_mod_cast Nat.add_le_add_left (by norm_num : 1 ≤ 2) ⌈s⌉₊)) 0 (a • u)
  simp only [CircleRealSobolev.nemytskii_zero, CircleRealSobolev.constMode_zero, hg0,
    sub_zero, zero_add] at hstep1
  have hinner (t : ℝ) :
      CircleRealSobolev.mul hs (CircleRealSobolev.nemytskii hs (deriv g) (t • (a • u))) (a • u) =
        a ^ 2 • ∫ τ in (0 : ℝ)..1, t • CircleRealSobolev.mul hs (CircleRealSobolev.mul hs
          (CircleRealSobolev.nemytskii hs (deriv (deriv g)) ((τ * t * a) • u)) u) u := by
    have hstep2 := CircleRealSobolev.nemytskii_sub_eq_integral hs2 hdg 0 ((t * a) • u)
    simp only [CircleRealSobolev.nemytskii_zero, CircleRealSobolev.constMode_zero, hdg0,
      sub_zero, zero_add] at hstep2
    have hcont : Continuous fun τ : ℝ ↦ CircleRealSobolev.mul hs
        (CircleRealSobolev.nemytskii hs (deriv (deriv g)) ((τ * t * a) • u)) u :=
      ((CircleRealSobolev.mul hs).flip u).continuous.comp
        ((CircleRealSobolev.continuous_nemytskii hs2 (contDiff_deriv_nat hdg)).comp
          (((continuous_id.mul continuous_const).mul continuous_const).smul continuous_const))
    have hdg_eq : CircleRealSobolev.nemytskii hs (deriv g) (t • (a • u)) =
        (t * a) • ∫ τ in (0 : ℝ)..1, CircleRealSobolev.mul hs
          (CircleRealSobolev.nemytskii hs (deriv (deriv g)) ((τ * t * a) • u)) u := by
      rw [smul_smul, hstep2, ← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun τ _ ↦ by rw [smul_smul, ← mul_assoc, map_smul]
    rw [hdg_eq, map_smul, map_smul, smul_apply, smul_smul, show a * (t * a) = a ^ 2 * t by ring,
      ← smul_smul]
    have hcomm := ((CircleRealSobolev.mul hs).flip u).intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := volume) 0 1)
    change a ^ 2 • t • (((CircleRealSobolev.mul hs).flip u)
      (∫ τ in (0 : ℝ)..1, CircleRealSobolev.mul hs
        (CircleRealSobolev.nemytskii hs (deriv (deriv g)) ((τ * t * a) • u)) u)) = _
    rw [← hcomm, ← intervalIntegral.integral_smul]; rfl
  rw [hstep1]; simp_rw [hinner]; rw [intervalIntegral.integral_smul]; rfl

private theorem inclusion_quadInt {r s : ℝ} (hs2 : 2 ≤ s) (hr2 : 2 ≤ r) (hrs : r ≤ s)
    {g : ℝ → ℝ} (hg : ContDiff ℝ (⌈s⌉₊ + 2 : ℕ) g) (a : ℝ) (u : CircleRealSobolev s) :
    CircleRealSobolev.inclusion hrs (quadInt (by linarith : 1 / 2 < s) g a u) =
      quadInt (by linarith : 1 / 2 < r) g a (CircleRealSobolev.inclusion hrs u) := by
  have hr : (1 / 2 : ℝ) < r := by linarith
  have hddg : ContDiff ℝ ⌈s⌉₊ (deriv (deriv g)) := contDiff_deriv_nat (contDiff_deriv_nat hg)
  rw [quadInt, ← (CircleRealSobolev.inclusion hrs).intervalIntegral_comp_comm
    (quadInt_outer_integrable hs2 hg a u)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← (CircleRealSobolev.inclusion hrs).intervalIntegral_comp_comm
    (quadInt_inner_integrable hs2 hg a u t)]
  exact intervalIntegral.integral_congr fun τ _ ↦ by
    rw [map_smul, CircleRealSobolev.inclusion_mul hr hrs, CircleRealSobolev.inclusion_mul hr hrs,
      CircleRealSobolev.inclusion_nemytskii hs2 hr hrs hddg, map_smul]

private theorem norm_quadInt_le {s : ℝ} (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⌈s⌉₊ + 2 : ℕ) g) (R : ℝ) :
    ∃ C ≥ 0, ∀ (a : ℝ) (u : CircleRealSobolev s), |a| * ‖u‖ ≤ R →
      ‖quadInt (by linarith : 1 / 2 < s) g a u‖ ≤ C * ‖u‖ ^ 2 := by
  have hs : (1 / 2 : ℝ) < s := by linarith
  obtain ⟨B, hB0, hB⟩ := CircleRealSobolev.exists_norm_nemytskii_le hs2
    (contDiff_deriv_nat (contDiff_deriv_nat hg)) R
  refine ⟨‖CircleRealSobolev.mul (s := s) hs‖ ^ 2 * B, by positivity, fun a u hau ↦ ?_⟩
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ‖CircleRealSobolev.mul (s := s) hs‖ ^ 2 * B * ‖u‖ ^ 2) fun t ht ↦ ?_).trans_eq
    (by simp)
  rw [Set.uIoc_of_le zero_le_one] at ht
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ‖CircleRealSobolev.mul (s := s) hs‖ ^ 2 * B * ‖u‖ ^ 2) fun τ hτ ↦ ?_).trans_eq
    (by simp)
  rw [Set.uIoc_of_le zero_le_one] at hτ
  have harg : ‖(τ * t * a) • u‖ ≤ R := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hτ.1, abs_of_pos ht.1]
    have hτt : τ * t ≤ 1 := (mul_le_mul hτ.2 ht.2 ht.1.le zero_le_one).trans_eq (one_mul _)
    exact (calc τ * t * |a| * ‖u‖ = (τ * t) * (|a| * ‖u‖) := by ring
      _ ≤ 1 * R := by gcongr).trans_eq (one_mul R)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
  have hp := norm_mul_mul_le hs (hB _ harg) (le_refl ‖u‖) (le_refl ‖u‖)
  exact (mul_le_mul ht.2 hp (norm_nonneg _) zero_le_one).trans_eq (by ring)

private theorem norm_quadInt_sub_le {s : ℝ} (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⌈s⌉₊ + 3 : ℕ) g) {A_max R : ℝ} (hA : 0 ≤ A_max) (hR : 0 ≤ R) :
    ∃ L ≥ 0, ∀ {a a' : ℝ} {u u' : CircleRealSobolev s},
      |a| ≤ A_max → |a'| ≤ A_max → ‖u‖ ≤ R → ‖u'‖ ≤ R →
      ‖quadInt (by linarith : 1 / 2 < s) g a u - quadInt (by linarith : 1 / 2 < s) g a' u'‖ ≤
        L * (‖u - u'‖ + |a - a'|) := by
  have hs : (1 / 2 : ℝ) < s := by linarith
  have hddg : ContDiff ℝ (⌈s⌉₊ + 1 : ℕ) (deriv (deriv g)) :=
    contDiff_deriv_nat (contDiff_deriv_nat hg)
  have hg2 : ContDiff ℝ (⌈s⌉₊ + 2 : ℕ) g :=
    hg.of_le (by exact_mod_cast Nat.add_le_add_left (by norm_num : 2 ≤ 3) ⌈s⌉₊)
  obtain ⟨B, _, hB⟩ := CircleRealSobolev.exists_norm_nemytskii_le hs2
    (hddg.of_le (by exact_mod_cast Nat.le_succ ⌈s⌉₊)) (A_max * R)
  obtain ⟨L_n, hLn0, hLn⟩ := CircleRealSobolev.nemytskii_sub_norm_le_of_le hs2 hddg (A_max * R)
  let M : ℝ := ‖CircleRealSobolev.mul (s := s) hs‖
  let L : ℝ := M ^ 2 * (L_n * R ^ 2 * max A_max R + 2 * B * R)
  refine ⟨L, by positivity, fun {a a' u u'} ha ha' hu hu' ↦ ?_⟩
  rw [quadInt, quadInt, ← intervalIntegral.integral_sub
    (quadInt_outer_integrable hs2 hg2 a u) (quadInt_outer_integrable hs2 hg2 a' u')]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := L * (‖u - u'‖ + |a - a'|)) fun t ht ↦ ?_).trans_eq (by simp)
  rw [Set.uIoc_of_le zero_le_one] at ht
  rw [← intervalIntegral.integral_sub
    (quadInt_inner_integrable hs2 hg2 a u t) (quadInt_inner_integrable hs2 hg2 a' u' t)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := L * (‖u - u'‖ + |a - a'|)) fun τ hτ ↦ ?_).trans_eq (by simp)
  rw [Set.uIoc_of_le zero_le_one] at hτ
  have hτ0 : 0 ≤ τ := hτ.1.le
  have ht0 : 0 ≤ t := ht.1.le
  have hτt : τ * t ≤ 1 := (mul_le_mul hτ.2 ht.2 ht0 zero_le_one).trans_eq (one_mul _)
  have hτt0 : 0 ≤ τ * t := mul_nonneg hτ0 ht0
  have harg (c : ℝ) (hc : |c| ≤ A_max) (w : CircleRealSobolev s) (hw : ‖w‖ ≤ R) :
      ‖(τ * t * c) • w‖ ≤ A_max * R := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hτ.1, abs_of_pos ht.1]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hc hτt0) hw (norm_nonneg _)
      (mul_nonneg hτt0 hA)).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hA hτt) hR)
  set N := CircleRealSobolev.nemytskii hs (deriv (deriv g)) ((τ * t * a) • u)
  set N' := CircleRealSobolev.nemytskii hs (deriv (deriv g)) ((τ * t * a') • u')
  have harg_sub : ‖(τ * t * a) • u - (τ * t * a') • u'‖ ≤ A_max * ‖u - u'‖ + R * |a - a'| := by
    rw [show (τ * t * a) • u - (τ * t * a') • u' =
      (τ * t * a) • (u - u') + (τ * t * (a - a')) • u' by rw [smul_sub, mul_sub, sub_smul]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_mul, abs_of_pos hτ.1, abs_of_pos ht.1]
    have h1 : τ * t * |a| * ‖u - u'‖ ≤ A_max * ‖u - u'‖ :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ha hτt0).trans
        (mul_le_of_le_one_left hA hτt)) (norm_nonneg _)
    have h2 : τ * t * |a - a'| * ‖u'‖ ≤ R * |a - a'| := by
      calc τ * t * |a - a'| * ‖u'‖
          ≤ 1 * |a - a'| * R := mul_le_mul (mul_le_mul_of_nonneg_right hτt (abs_nonneg _))
            hu' (norm_nonneg _) (mul_nonneg zero_le_one (abs_nonneg _))
        _ = R * |a - a'| := by ring
    exact add_le_add h1 h2
  have hN_sub := (hLn _ _ (harg a' ha' u' hu') (harg a ha u hu)).trans
    (mul_le_mul_of_nonneg_left harg_sub hLn0)
  have hN' : ‖N'‖ ≤ B := hB _ (harg a' ha' u' hu')
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1,
    show CircleRealSobolev.mul hs (CircleRealSobolev.mul hs N u) u -
      CircleRealSobolev.mul hs (CircleRealSobolev.mul hs N' u') u' =
      CircleRealSobolev.mul hs (CircleRealSobolev.mul hs (N - N') u) u +
        CircleRealSobolev.mul hs (CircleRealSobolev.mul hs N' (u - u')) u +
        CircleRealSobolev.mul hs (CircleRealSobolev.mul hs N' u') (u - u') by
      simp only [map_sub, sub_apply]; abel]
  have hm1 := norm_mul_mul_le hs hN_sub hu hu
  have hm2 := norm_mul_mul_le hs hN' (le_refl ‖u - u'‖) hu
  have hm3 := norm_mul_mul_le hs hN' hu' (le_refl ‖u - u'‖)
  have htri : ‖_‖ ≤ L * (‖u - u'‖ + |a - a'|) :=
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add hm1 hm2) hm3).trans (by
        have har : A_max * ‖u - u'‖ + R * |a - a'| ≤ max A_max R * (‖u - u'‖ + |a - a'|) := by
          nlinarith [le_max_left A_max R, le_max_right A_max R, norm_nonneg (u - u'),
            abs_nonneg (a - a')]
        dsimp [L]
        nlinarith [show 0 ≤ M ^ 2 * L_n * R ^ 2 by positivity,
          show 0 ≤ M ^ 2 * B * R by positivity, abs_nonneg (a - a')]))
  exact (mul_le_mul ht.2 htri (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Quadratic integral core `forceQuadIntegral hs V₁ V₂ a p` satisfying
`forceNonlinear hs V₁ V₂ κ (a • p) = a ^ 2 • forceQuadIntegral hs V₁ V₂ a p`. -/
def forceQuadIntegral {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) (a : ℝ)
    (p : SobolevPair s) : SobolevPair s :=
  WithLp.toLp 2 (quadInt hs (deriv V₁) a p.fst, quadInt hs (deriv V₂) a p.snd)

theorem forceQuadIntegral_def {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) (a : ℝ) :
    forceQuadIntegral hs V₁ V₂ a = fun p : SobolevPair s ↦ WithLp.toLp 2
      (∫ t in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, t • CircleRealSobolev.mul hs (CircleRealSobolev.mul hs
          (CircleRealSobolev.nemytskii hs (deriv (deriv (deriv V₁))) ((τ * t * a) • p.fst))
          p.fst) p.fst,
       ∫ t in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, t • CircleRealSobolev.mul hs (CircleRealSobolev.mul hs
          (CircleRealSobolev.nemytskii hs (deriv (deriv (deriv V₂))) ((τ * t * a) • p.snd))
          p.snd) p.snd) := by rfl

@[simp]
theorem forceQuadIntegral_fst {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) (a : ℝ) (p : SobolevPair s) :
    (forceQuadIntegral hs V₁ V₂ a p).fst = ∫ t in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1,
      t • CircleRealSobolev.mul hs (CircleRealSobolev.mul hs (CircleRealSobolev.nemytskii hs
        (deriv (deriv (deriv V₁))) ((τ * t * a) • p.fst)) p.fst) p.fst := by
  simp [forceQuadIntegral, quadInt]

@[simp]
theorem forceQuadIntegral_snd {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) (a : ℝ) (p : SobolevPair s) :
    (forceQuadIntegral hs V₁ V₂ a p).snd = ∫ t in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1,
      t • CircleRealSobolev.mul hs (CircleRealSobolev.mul hs (CircleRealSobolev.nemytskii hs
        (deriv (deriv (deriv V₂))) ((τ * t * a) • p.snd)) p.snd) p.snd := by
  simp [forceQuadIntegral, quadInt]

/-- Factored nonlinear spring term `a • forceQuadIntegral hs V₁ V₂ a p`, smooth in `(a, p)`
with zero division by `a`. -/
def forceFactored {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) (a : ℝ)
    (p : SobolevPair s) : SobolevPair s :=
  a • forceQuadIntegral hs V₁ V₂ a p

theorem forceFactored_def {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) (a : ℝ) :
    forceFactored hs V₁ V₂ a = fun p : SobolevPair s ↦ a • forceQuadIntegral hs V₁ V₂ a p := by
  rfl

@[simp]
theorem forceFactored_zero_left {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) (p : SobolevPair s) :
    forceFactored hs V₁ V₂ 0 p = 0 := by simp [forceFactored_def]

theorem pairInclusion_forceQuadIntegral {r s : ℝ} (hs2 : 2 ≤ s) (hr2 : 2 ≤ r) (hrs : r ≤ s)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (a : ℝ) (p : SobolevPair s) :
    pairInclusion hrs (forceQuadIntegral (by linarith : 1 / 2 < s) V₁ V₂ a p) =
      forceQuadIntegral (by linarith : 1 / 2 < r) V₁ V₂ a (pairInclusion hrs p) :=
  pair_ext
    (inclusion_quadInt hs2 hr2 hrs (contDiff_infty.1 (contDiff_deriv_top hV₁) _) a p.fst)
    (inclusion_quadInt hs2 hr2 hrs (contDiff_infty.1 (contDiff_deriv_top hV₂) _) a p.snd)

theorem pairInclusion_forceFactored {r s : ℝ} (hs2 : 2 ≤ s) (hr2 : 2 ≤ r) (hrs : r ≤ s)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (a : ℝ) (p : SobolevPair s) :
    pairInclusion hrs (forceFactored (by linarith : 1 / 2 < s) V₁ V₂ a p) =
      forceFactored (by linarith : 1 / 2 < r) V₁ V₂ a (pairInclusion hrs p) := by
  rw [forceFactored_def, forceFactored_def, map_smul,
    pairInclusion_forceQuadIntegral hs2 hr2 hrs hV₁ hV₂ a p]

private theorem nemytskii_deriv_sub_linear {s : ℝ} (hs2 : 2 ≤ s) {V : ℝ → ℝ}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (c : ℝ) (u : CircleRealSobolev s) :
    CircleRealSobolev.nemytskii (by linarith : 1 / 2 < s) (deriv V) u - c • u =
      CircleRealSobolev.nemytskii (by linarith) (fun z ↦ deriv V z - c * z) u ∧
    deriv (fun z ↦ deriv V z - c * z) = fun z ↦ deriv (deriv V) z - c := by
  have hs : (1 / 2 : ℝ) < s := by linarith
  have hVsm := contDiff_deriv_top hV
  have hg_top : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ deriv V z - c * z) :=
    hVsm.sub (contDiff_const.mul contDiff_id)
  refine ⟨CircleRealSobolev.toRealContinuousMap_injective hs (ContinuousMap.ext fun x ↦ ?_), ?_⟩
  · simp [CircleRealSobolev.toRealContinuousMap_nemytskii_of_contDiff_top hs2 hVsm,
      CircleRealSobolev.toRealContinuousMap_nemytskii_of_contDiff_top hs2 hg_top]
  · ext z
    have h1 := ((contDiff_infty.1 hVsm 1).differentiable one_ne_zero z).hasDerivAt
    exact ((h1.sub ((hasDerivAt_id z).const_mul c)).congr_deriv (by ring)).deriv

/-- Exact factored identity `forceNonlinear hs V₁ V₂ κ (a • p) = a • forceFactored hs V₁ V₂ a p`
valid for all `a : ℝ` (including `a = 0`). -/
theorem forceNonlinear_smul_eq_smul_forceFactored {s : ℝ} (hs2 : 2 ≤ s) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (a : ℝ) (p : SobolevPair s) :
    forceNonlinear (by linarith : 1 / 2 < s) V₁ V₂ κ (a • p) =
      a • forceFactored (by linarith : 1 / 2 < s) V₁ V₂ a p := by
  have hs : (1 / 2 : ℝ) < s := by linarith
  have hcomp {V : ℝ → ℝ} (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hV0 : deriv V 0 = 0) (c : ℝ)
      (hVc : deriv (deriv V) 0 = c) (u : CircleRealSobolev s) :
      CircleRealSobolev.nemytskii hs (deriv V) (a • u) - c • (a • u) =
        a ^ 2 • quadInt hs (deriv V) a u := by
    obtain ⟨hnem, hdg⟩ := nemytskii_deriv_sub_linear hs2 hV c (a • u)
    have hg_top : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ deriv V z - c * z) :=
      (contDiff_deriv_top hV).sub (contDiff_const.mul contDiff_id)
    have hddg : deriv (deriv fun z ↦ deriv V z - c * z) = deriv (deriv (deriv V)) := by
      ext z; rw [hdg]; simp
    rw [hnem, quadInt_eq_nemytskii hs2 (contDiff_infty.1 hg_top _)
      (by simp [hV0]) (by rw [hdg]; simp [hVc])]
    simp [quadInt, hddg]
  refine pair_ext ?_ ?_
  · simp only [forceNonlinear_fst, forceFactored_def, forceQuadIntegral, WithLp.smul_fst,
      WithLp.toLp_fst, smul_smul, ← sq]
    simpa [one_smul] using hcomp hV₁ hV₁' 1 hV₁'' p.fst
  · simp only [forceNonlinear_snd, forceFactored_def, forceQuadIntegral, WithLp.smul_snd,
      WithLp.toLp_snd, smul_smul, ← sq]
    simpa only [smul_smul] using hcomp hV₂ hV₂' κ hV₂'' p.snd

theorem forceNonlinear_eq_forceFactored_one {s : ℝ} (hs2 : 2 ≤ s) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (p : SobolevPair s) :
    forceNonlinear (by linarith : 1 / 2 < s) V₁ V₂ κ p =
      forceFactored (by linarith : 1 / 2 < s) V₁ V₂ 1 p := by
  simpa using forceNonlinear_smul_eq_smul_forceFactored hs2 hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' 1 p

theorem smul_forceFactored_eq_forceNonlinear {s : ℝ} (hs2 : 2 ≤ s) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {a : ℝ} (ha : a ≠ 0) (p : SobolevPair s) :
    a⁻¹ • forceNonlinear (by linarith : 1 / 2 < s) V₁ V₂ κ (a • p) =
      forceFactored (by linarith : 1 / 2 < s) V₁ V₂ a p := by
  rw [forceNonlinear_smul_eq_smul_forceFactored hs2 hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' a p,
    smul_smul, inv_mul_cancel₀ ha, one_smul]

private theorem norm_forceQuadIntegral_le {s : ℝ} (hs2 : 2 ≤ s) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (R : ℝ) :
    ∃ C > 0, ∀ (a : ℝ) (p : SobolevPair s), |a| * ‖p‖ ≤ R →
      ‖forceQuadIntegral (by linarith : 1 / 2 < s) V₁ V₂ a p‖ ≤ C * ‖p‖ ^ 2 := by
  obtain ⟨C₁, _, hq₁⟩ := norm_quadInt_le hs2 (contDiff_infty.1 (contDiff_deriv_top hV₁) _) R
  obtain ⟨C₂, _, hq₂⟩ := norm_quadInt_le hs2 (contDiff_infty.1 (contDiff_deriv_top hV₂) _) R
  let C : ℝ := max 1 (max C₁ C₂)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun a p hap ↦ ?_⟩
  have hb₁ : ‖(forceQuadIntegral (by linarith : 1 / 2 < s) V₁ V₂ a p).fst‖ ≤ C * ‖p.fst‖ ^ 2 :=
    (hq₁ a p.fst ((mul_le_mul_of_nonneg_left (norm_fst_le p) (abs_nonneg a)).trans hap)).trans
      (mul_le_mul_of_nonneg_right ((le_max_left C₁ C₂).trans (le_max_right 1 _)) (sq_nonneg _))
  have hb₂ : ‖(forceQuadIntegral (by linarith : 1 / 2 < s) V₁ V₂ a p).snd‖ ≤ C * ‖p.snd‖ ^ 2 :=
    (hq₂ a p.snd ((mul_le_mul_of_nonneg_left (norm_snd_le p) (abs_nonneg a)).trans hap)).trans
      (mul_le_mul_of_nonneg_right ((le_max_right C₁ C₂).trans (le_max_right 1 _)) (sq_nonneg _))
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  have hs1 : ‖(forceQuadIntegral (by linarith : 1 / 2 < s) V₁ V₂ a p).fst‖ ^ 2 ≤
      C ^ 2 * ‖p.fst‖ ^ 4 :=
    (pow_le_pow_left₀ (norm_nonneg _) hb₁ 2).trans_eq (by ring)
  have hs2' : ‖(forceQuadIntegral (by linarith : 1 / 2 < s) V₁ V₂ a p).snd‖ ^ 2 ≤
      C ^ 2 * ‖p.snd‖ ^ 4 :=
    (pow_le_pow_left₀ (norm_nonneg _) hb₂ 2).trans_eq (by ring)
  calc ‖(forceQuadIntegral (by linarith : 1 / 2 < s) V₁ V₂ a p).fst‖ ^ 2 +
        ‖(forceQuadIntegral (by linarith : 1 / 2 < s) V₁ V₂ a p).snd‖ ^ 2
      ≤ C ^ 2 * ‖p.fst‖ ^ 4 + C ^ 2 * ‖p.snd‖ ^ 4 := add_le_add hs1 hs2'
    _ ≤ C ^ 2 * (‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (C * ‖p.fst‖ * ‖p.snd‖)]

/-- Quadratic bound `‖forceNonlinear hs V₁ V₂ κ p‖ ≤ C_nl * ‖p‖ ^ 2` for `‖p‖ ≤ R`. -/
theorem norm_forceNonlinear_le {s : ℝ} (hs2 : 2 ≤ s) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ) (R : ℝ) :
    ∃ C_nl > 0, ∀ p : SobolevPair s, ‖p‖ ≤ R →
      ‖forceNonlinear (by linarith : 1 / 2 < s) V₁ V₂ κ p‖ ≤ C_nl * ‖p‖ ^ 2 := by
  obtain ⟨C, hC, hq⟩ := norm_forceQuadIntegral_le hs2 hV₁ hV₂ R
  refine ⟨C, hC, fun p hp ↦ ?_⟩
  rw [forceNonlinear_eq_forceFactored_one hs2 hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' p]
  simpa only [forceFactored_def, one_smul] using hq 1 p (by simpa using hp)

/-- Quadratic-in-`(a, p)` bound `‖forceNonlinear hs V₁ V₂ κ (a • p)‖ ≤ |a| ^ 2 * C_nl * ‖p‖ ^ 2`
for `|a| * ‖p‖ ≤ R`. -/
theorem norm_forceNonlinear_smul_le {s : ℝ} (hs2 : 2 ≤ s) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ) (R : ℝ) :
    ∃ C_nl > 0, ∀ (a : ℝ) (p : SobolevPair s), |a| * ‖p‖ ≤ R →
      ‖forceNonlinear (by linarith : 1 / 2 < s) V₁ V₂ κ (a • p)‖ ≤
        |a| ^ 2 * C_nl * ‖p‖ ^ 2 := by
  obtain ⟨C, hC, hq⟩ := norm_forceQuadIntegral_le hs2 hV₁ hV₂ R
  refine ⟨C, hC, fun a p hap ↦ ?_⟩
  rw [forceNonlinear_smul_eq_smul_forceFactored hs2 hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' a p,
    forceFactored_def, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul, ← sq]
  exact (mul_le_mul_of_nonneg_left (hq a p hap) (sq_nonneg _)).trans_eq (by ring)

/-- Factored bound `‖forceFactored hs V₁ V₂ a p‖ ≤ |a| * C_nl * ‖p‖ ^ 2` for `|a| * ‖p‖ ≤ R`. -/
theorem norm_forceFactored_le {s : ℝ} (hs2 : 2 ≤ s) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (R : ℝ) :
    ∃ C_nl > 0, ∀ (a : ℝ) (p : SobolevPair s), |a| * ‖p‖ ≤ R →
      ‖forceFactored (by linarith : 1 / 2 < s) V₁ V₂ a p‖ ≤ |a| * C_nl * ‖p‖ ^ 2 := by
  obtain ⟨C, hC, hq⟩ := norm_forceQuadIntegral_le hs2 hV₁ hV₂ R
  refine ⟨C, hC, fun a p hap ↦ ?_⟩
  rw [forceFactored_def, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hq a p hap) (abs_nonneg _)).trans_eq (by ring)

/-- Lipschitz bound on `forceFactored` on bounded balls `|a|, |a'| ≤ A_max` and
`‖p‖, ‖p'‖ ≤ R`. -/
theorem norm_forceFactored_sub_le {s : ℝ} (hs2 : 2 ≤ s) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    {A_max R : ℝ} (hA : 0 ≤ A_max) (hR : 0 ≤ R) :
    ∃ L_nl > 0, ∀ (a a' : ℝ) (p p' : SobolevPair s),
      |a| ≤ A_max → |a'| ≤ A_max → ‖p‖ ≤ R → ‖p'‖ ≤ R →
      ‖forceFactored (by linarith : 1 / 2 < s) V₁ V₂ a p -
          forceFactored (by linarith : 1 / 2 < s) V₁ V₂ a' p'‖ ≤
        L_nl * (‖p - p'‖ + |a - a'|) := by
  have hs : (1 / 2 : ℝ) < s := by linarith
  obtain ⟨L₁, _, hsub₁⟩ :=
    norm_quadInt_sub_le hs2 (contDiff_infty.1 (contDiff_deriv_top hV₁) _) hA hR
  obtain ⟨L₂, _, hsub₂⟩ :=
    norm_quadInt_sub_le hs2 (contDiff_infty.1 (contDiff_deriv_top hV₂) _) hA hR
  obtain ⟨C_q, hCq, hq⟩ := norm_forceQuadIntegral_le hs2 hV₁ hV₂ (A_max * R)
  let L_q : ℝ := max L₁ L₂
  let L_nl : ℝ := max 1 (A_max * (2 * L_q) + C_q * R ^ 2)
  refine ⟨L_nl, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun a a' p p' ha ha' hp hp' ↦ ?_⟩
  have hQ_sub : ‖forceQuadIntegral hs V₁ V₂ a p - forceQuadIntegral hs V₁ V₂ a' p'‖ ≤
      2 * (L_q * (‖p - p'‖ + |a - a'|)) := by
    refine norm_pair_le_two_mul (B := L_q * (‖p - p'‖ + |a - a'|)) (by positivity) ?_ ?_
    · rw [WithLp.sub_fst]; dsimp only [forceQuadIntegral]; rw [WithLp.toLp_fst, WithLp.toLp_fst]
      have := le_max_left L₁ L₂; have := norm_fst_sub_le p p'
      exact (hsub₁ ha ha' ((norm_fst_le p).trans hp) ((norm_fst_le p').trans hp')).trans (by gcongr)
    · rw [WithLp.sub_snd]; dsimp only [forceQuadIntegral]; rw [WithLp.toLp_snd, WithLp.toLp_snd]
      have := le_max_right L₁ L₂; have := norm_snd_sub_le p p'
      exact (hsub₂ ha ha' ((norm_snd_le p).trans hp) ((norm_snd_le p').trans hp')).trans (by gcongr)
  have hQ' : ‖forceQuadIntegral hs V₁ V₂ a' p'‖ ≤ C_q * R ^ 2 :=
    (hq a' p' (mul_le_mul ha' hp' (norm_nonneg _) hA)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp' 2) hCq.le)
  rw [show forceFactored hs V₁ V₂ a p - forceFactored hs V₁ V₂ a' p' =
    a • (forceQuadIntegral hs V₁ V₂ a p - forceQuadIntegral hs V₁ V₂ a' p') +
      (a - a') • forceQuadIntegral hs V₁ V₂ a' p' by
    simp only [forceFactored_def, smul_sub, sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |a| * ‖forceQuadIntegral hs V₁ V₂ a p - forceQuadIntegral hs V₁ V₂ a' p'‖ +
        |a - a'| * ‖forceQuadIntegral hs V₁ V₂ a' p'‖
      ≤ A_max * (2 * (L_q * (‖p - p'‖ + |a - a'|))) + |a - a'| * (C_q * R ^ 2) :=
        add_le_add (mul_le_mul ha hQ_sub (norm_nonneg _) hA)
          (mul_le_mul_of_nonneg_left hQ' (abs_nonneg _))
    _ ≤ L_nl * (‖p - p'‖ + |a - a'|) := by
        have := le_max_right 1 (A_max * (2 * L_q) + C_q * R ^ 2)
        nlinarith [norm_nonneg (p - p'), abs_nonneg (a - a'), show 0 ≤ C_q * R ^ 2 by positivity]

/-- Quadratic-order Lipschitz estimate
`‖forceNonlinear hs V₁ V₂ κ p₁ - forceNonlinear hs V₁ V₂ κ p₂‖ ≤ L * (‖p₁‖ + ‖p₂‖) * ‖p₁ - p₂‖`
on bounded balls `‖p₁‖, ‖p₂‖ ≤ R`. -/
theorem norm_forceNonlinear_sub_le {s : ℝ} (hs2 : 2 ≤ s) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {R : ℝ} (_hR : 0 ≤ R) :
    ∃ L > 0, ∀ p₁ p₂ : SobolevPair s, ‖p₁‖ ≤ R → ‖p₂‖ ≤ R →
      ‖forceNonlinear (by linarith : 1 / 2 < s) V₁ V₂ κ p₁ -
          forceNonlinear (by linarith : 1 / 2 < s) V₁ V₂ κ p₂‖ ≤
        L * (‖p₁‖ + ‖p₂‖) * ‖p₁ - p₂‖ := by
  have hs : (1 / 2 : ℝ) < s := by linarith
  let M : ℝ := ‖CircleRealSobolev.mul (s := s) hs‖
  have hcomp {V : ℝ → ℝ} (hV : ContDiff ℝ (⊤ : ℕ∞) V) (c : ℝ) (hVc : deriv (deriv V) 0 = c) :
      ∃ L_c > 0, ∀ u₁ u₂ : CircleRealSobolev s, ‖u₁‖ ≤ R → ‖u₂‖ ≤ R →
        ‖(CircleRealSobolev.nemytskii hs (deriv V) u₁ - c • u₁) -
            (CircleRealSobolev.nemytskii hs (deriv V) u₂ - c • u₂)‖ ≤
          L_c * (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖ := by
    let g : ℝ → ℝ := fun z ↦ deriv V z - c * z
    have hg_top : ContDiff ℝ (⊤ : ℕ∞) g :=
      (contDiff_deriv_top hV).sub (contDiff_const.mul contDiff_id)
    obtain ⟨B, _, hB⟩ := CircleRealSobolev.exists_norm_nemytskii_le hs2
      (contDiff_deriv_nat (contDiff_infty.1 (contDiff_deriv_top hg_top) _)) (2 * R)
    refine ⟨max 1 (M ^ 2 * B), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun u₁ u₂ hu₁ hu₂ ↦ ?_⟩
    obtain ⟨hn1, hdg⟩ := nemytskii_deriv_sub_linear hs2 hV c u₁
    obtain ⟨hn2, _⟩ := nemytskii_deriv_sub_linear hs2 hV c u₂
    rw [hn1, hn2, CircleRealSobolev.nemytskii_sub_eq_integral hs2 (contDiff_infty.1 hg_top _) u₂ u₁]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := max 1 (M ^ 2 * B) * (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖) fun τ hτ ↦ ?_).trans_eq (by simp)
    rw [Set.uIoc_of_le zero_le_one] at hτ
    set w := u₂ + τ • (u₁ - u₂)
    have hw_norm : ‖w‖ ≤ ‖u₁‖ + ‖u₂‖ := by
      rw [show w = (1 - τ) • u₂ + τ • u₁ by simp only [w, sub_smul, one_smul, smul_sub]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 hτ.2), abs_of_pos hτ.1]
      nlinarith [norm_nonneg u₁, norm_nonneg u₂, hτ.1, hτ.2]
    have hdg_bound : ‖CircleRealSobolev.nemytskii hs (deriv g) w‖ ≤ M * B * ‖w‖ := by
      have hs2' := CircleRealSobolev.nemytskii_sub_eq_integral hs2
        (contDiff_infty.1 (contDiff_deriv_top hg_top) _) 0 w
      simp only [CircleRealSobolev.nemytskii_zero, CircleRealSobolev.constMode_zero,
        show deriv g 0 = 0 by rw [hdg]; simp [hVc], sub_zero, zero_add] at hs2'
      rw [hs2']
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := M * B * ‖w‖) fun σ hσ ↦ ?_).trans_eq (by simp)
      rw [Set.uIoc_of_le zero_le_one] at hσ
      have hσw : ‖σ • w‖ ≤ 2 * R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ.1]
        exact (mul_le_mul hσ.2 hw_norm (norm_nonneg _) zero_le_one).trans (by linarith)
      exact ((CircleRealSobolev.mul hs).le_opNorm₂ _ w).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hB _ hσw) (norm_nonneg (CircleRealSobolev.mul (s := s) hs)))
        (norm_nonneg w))
    have hmul := ((CircleRealSobolev.mul hs).le_opNorm₂
      (CircleRealSobolev.nemytskii hs (deriv g) w) (u₁ - u₂)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdg_bound (norm_nonneg (CircleRealSobolev.mul (s := s) hs)))
        (norm_nonneg (u₁ - u₂)))
    exact hmul.trans (by
      have := le_max_right 1 (M ^ 2 * B)
      calc M * (M * B * ‖w‖) * ‖u₁ - u₂‖
          ≤ M * (M * B * (‖u₁‖ + ‖u₂‖)) * ‖u₁ - u₂‖ := by gcongr
        _ ≤ max 1 (M ^ 2 * B) * (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖ := by
            nlinarith [show 0 ≤ (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖ by positivity])
  obtain ⟨L₁, _, hc₁⟩ := hcomp hV₁ 1 hV₁''
  obtain ⟨L₂, _, hc₂⟩ := hcomp hV₂ κ hV₂''
  refine ⟨2 * max L₁ L₂, by positivity, fun p₁ p₂ hp₁ hp₂ ↦
    (norm_pair_le_two_mul (B := max L₁ L₂ * (‖p₁‖ + ‖p₂‖) * ‖p₁ - p₂‖)
      (by positivity) ?_ ?_).trans_eq
      (by ring)⟩
  · rw [WithLp.sub_fst, forceNonlinear_fst, forceNonlinear_fst]
    have h1 := hc₁ p₁.fst p₂.fst ((norm_fst_le p₁).trans hp₁) ((norm_fst_le p₂).trans hp₂)
    simp only [one_smul] at h1
    have := le_max_left L₁ L₂; have := add_le_add (norm_fst_le p₁) (norm_fst_le p₂)
    have := norm_fst_sub_le p₁ p₂; exact h1.trans (by gcongr)
  · rw [WithLp.sub_snd, forceNonlinear_snd, forceNonlinear_snd]
    have := le_max_right L₁ L₂; have := add_le_add (norm_snd_le p₁) (norm_snd_le p₂)
    have := norm_snd_sub_le p₁ p₂
    exact (hc₂ p₁.snd p₂.snd ((norm_snd_le p₁).trans hp₁) ((norm_snd_le p₂).trans hp₂)).trans
      (by gcongr)

end NonlinearSplit

end Papers.arxiv_2412_17733
