module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kalev, Itay Hen, "A simple quantum
   simulation algorithm with near-optimal precision scaling", arXiv:2412.10667,
   https://arxiv.org/abs/2412.10667, DOI: https://doi.org/10.1088/2058-9565/ae075a. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_10667.DividedDiff
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Hermite–Genocchi Representation and Variance-Controlled Phase Bounds

This module establishes the Hermite–Genocchi simplex-expectation representation of
`expDividedDiff`, the sharp magnitude bound `‖e^{-i τ [x_0, ..., x_q]}‖ ≤ |τ|^q / q!`, the
variance-controlled single-interval phase approximation bound (Appendix B, Eq. (35)), and the
exact maximum-variance bound under consecutive energy differences `|x_{j+1} - x_j| ≤ ΔE` for
Amir Kalev and Itay Hen, *A simple quantum simulation algorithm with near-optimal precision
scaling* (`arXiv:2412.10667`).

## Main definitions

* `simplexAvg`: the uniform expectation over the standard `q`-simplex (`Dirichlet(1, ..., 1)`),
  defined recursively via one-dimensional interval integrals.
* `nodeMean`, `nodeVariance`: the sample mean and variance of `{x_0, ..., x_q}`.

## Main results

* `expDividedDiff_eq_simplexAvg`, `norm_expDividedDiff_le`: Hermite–Genocchi representation and
  sharp magnitude bound.
* `norm_expDividedDiff_sub_phase_le`, `norm_expDividedDiff_ratio_sub_one_le`: Appendix B Eq. (35).
* `nodeVariance_arithProg`, `nodeVariance_le_of_step_bound`,
  `norm_expDividedDiff_sub_phase_step_le`: maximum variance under `|x_{j+1} - x_j| ≤ ΔE` and the
  resulting cancellation of `(q + 2)`.
-/

public section

namespace Papers.arxiv_2412_10667

open Complex Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

/-! ### Recursive simplex expectation (Hermite–Genocchi kernel) -/

/-- Uniform expectation of `h : ℝ → ℂ` over the convex hull of `x_0, ..., x_q` weighted by the
standard `q`-simplex (`Dirichlet(1, ..., 1)`), defined recursively by one-dimensional integration:
`E_0(x_0; h) = h(x_0)` and
`E_{q+1}(x_0, ..., x_{q+1}; h) = (q + 1) ∫_0^1 u^q E_q(x_{\le q}; y ↦ h(u y + (1 - u) x_{q+1}))`.
-/
noncomputable def simplexAvg : ∀ {q : ℕ}, (Fin (q + 1) → ℝ) → (ℝ → ℂ) → ℂ
  | 0, x, h => h (x 0)
  | q + 1, x, h =>
      ((q + 1 : ℕ) : ℂ) *
        ∫ u in (0 : ℝ)..1,
          ((u ^ q : ℝ) : ℂ) *
            simplexAvg (x ∘ Fin.castSucc) (fun y ↦ h (u * y + (1 - u) * x (Fin.last (q + 1))))

/-- The sample mean `\bar{x} = (1 / (q + 1)) ∑_{j=0}^q x_j`. -/
noncomputable def nodeMean {q : ℕ} (x : Fin (q + 1) → ℝ) : ℝ :=
  (∑ j : Fin (q + 1), x j) / (q + 1 : ℝ)

/-- Explicit sum formula for `nodeMean`. -/
theorem nodeMean_eq_sum {q : ℕ} (x : Fin (q + 1) → ℝ) :
    nodeMean x = (∑ j : Fin (q + 1), x j) / (q + 1 : ℝ) := by
  rfl

/-- Adding a constant `c` to every node shifts `nodeMean` by `c`. -/
theorem nodeMean_add_const {q : ℕ} (x : Fin (q + 1) → ℝ) (c : ℝ) :
    nodeMean (fun j ↦ x j + c) = nodeMean x + c := by
  unfold nodeMean
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    add_div, Nat.cast_add, Nat.cast_one]
  have hpos : (q : ℝ) + 1 ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ c hpos]

/-- The sample variance `σ^2 = (1 / (q + 1)) ∑_{j=0}^q (x_j - \bar{x})^2`. -/
noncomputable def nodeVariance {q : ℕ} (x : Fin (q + 1) → ℝ) : ℝ :=
  (∑ j : Fin (q + 1), (x j - nodeMean x) ^ 2) / (q + 1 : ℝ)

theorem nodeVariance_nonneg {q : ℕ} (x : Fin (q + 1) → ℝ) : 0 ≤ nodeVariance x := by
  unfold nodeVariance
  positivity

private theorem continuous_simplexAvg_affine :
    ∀ {q : ℕ} (x : Fin (q + 1) → ℝ) {h : ℝ → ℂ}, Continuous h →
      Continuous fun p : ℝ × ℝ ↦ simplexAvg x (fun y ↦ h (p.1 * y + p.2))
  | 0, x, h, hh => by
    simp only [simplexAvg]
    exact hh.comp ((continuous_fst.mul continuous_const).add continuous_snd)
  | q + 1, x, h, hh => by
    simp only [simplexAvg]
    refine continuous_const.mul ?_
    have hjoint : Continuous fun pq : (ℝ × ℝ) × ℝ ↦
        ((pq.2 ^ q : ℝ) : ℂ) *
          simplexAvg (x ∘ Fin.castSucc)
            (fun y ↦ h ((pq.1.1 * pq.2) * y +
              (pq.1.1 * ((1 - pq.2) * x (Fin.last (q + 1))) + pq.1.2))) := by
      refine (Complex.continuous_ofReal.comp (continuous_snd.pow q)).mul ?_
      have hind := continuous_simplexAvg_affine (x ∘ Fin.castSucc) hh
      have hmap : Continuous fun pq : (ℝ × ℝ) × ℝ ↦
          (pq.1.1 * pq.2, pq.1.1 * ((1 - pq.2) * x (Fin.last (q + 1))) + pq.1.2) :=
        ((continuous_fst.comp continuous_fst).mul continuous_snd).prodMk
          (((continuous_fst.comp continuous_fst).mul
            ((continuous_const.sub continuous_snd).mul continuous_const)).add
            (continuous_snd.comp continuous_fst))
      exact hind.comp hmap
    have heq : (fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..1,
        ((u ^ q : ℝ) : ℂ) *
          simplexAvg (x ∘ Fin.castSucc)
            (fun y ↦ h (p.1 * (u * y + (1 - u) * x (Fin.last (q + 1))) + p.2))) =
      (fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..1,
        ((u ^ q : ℝ) : ℂ) *
          simplexAvg (x ∘ Fin.castSucc)
            (fun y ↦ h ((p.1 * u) * y +
              (p.1 * ((1 - u) * x (Fin.last (q + 1))) + p.2)))) := by
      ext p
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      congr 2; ext y; ring_nf
    rw [heq]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 1

private theorem continuous_simplexAvg_step {q : ℕ} (x : Fin (q + 2) → ℝ) {h : ℝ → ℂ}
    (hh : Continuous h) :
    Continuous fun u : ℝ ↦
      ((u ^ q : ℝ) : ℂ) *
        simplexAvg (x ∘ Fin.castSucc) (fun y ↦ h (u * y + (1 - u) * x (Fin.last (q + 1)))) := by
  refine (Complex.continuous_ofReal.comp (continuous_id.pow q)).mul ?_
  have h1 := continuous_simplexAvg_affine (x ∘ Fin.castSucc) hh
  have hpair : Continuous (fun u : ℝ ↦ (u, (1 - u) * x (Fin.last (q + 1)))) :=
    continuous_id.prodMk ((continuous_const.sub continuous_id).mul continuous_const)
  exact h1.comp hpair

/-- Constant preservation of `simplexAvg`: `E_q(x; const c) = c`. -/
theorem simplexAvg_const :
    ∀ {q : ℕ} (x : Fin (q + 1) → ℝ) (c : ℂ), simplexAvg x (fun _ ↦ c) = c
  | 0, _, _ => rfl
  | q + 1, x, c => by
    simp only [simplexAvg, simplexAvg_const (x ∘ Fin.castSucc) c]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, integral_pow]
    push_cast
    have hq : ((q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
    field_simp [hq]
    ring

/-- Additivity of `simplexAvg` on continuous functions. -/
theorem simplexAvg_add :
    ∀ {q : ℕ} (x : Fin (q + 1) → ℝ) {f g : ℝ → ℂ}, Continuous f → Continuous g →
      simplexAvg x (fun y ↦ f y + g y) = simplexAvg x f + simplexAvg x g
  | 0, _, _, _, _, _ => rfl
  | q + 1, x, f, g, hf, hg => by
    simp only [simplexAvg]
    have hcongr : ∀ u : ℝ,
        ((u ^ q : ℝ) : ℂ) *
          simplexAvg (x ∘ Fin.castSucc)
            (fun y ↦ f (u * y + (1 - u) * x (Fin.last (q + 1))) +
              g (u * y + (1 - u) * x (Fin.last (q + 1)))) =
        ((u ^ q : ℝ) : ℂ) *
          simplexAvg (x ∘ Fin.castSucc) (fun y ↦ f (u * y + (1 - u) * x (Fin.last (q + 1)))) +
        ((u ^ q : ℝ) : ℂ) *
          simplexAvg (x ∘ Fin.castSucc) (fun y ↦ g (u * y + (1 - u) * x (Fin.last (q + 1)))) := by
      intro u
      have hfu : Continuous fun y ↦ f (u * y + (1 - u) * x (Fin.last (q + 1))) :=
        hf.comp ((continuous_const.mul continuous_id).add continuous_const)
      have hgu : Continuous fun y ↦ g (u * y + (1 - u) * x (Fin.last (q + 1))) :=
        hg.comp ((continuous_const.mul continuous_id).add continuous_const)
      rw [simplexAvg_add (x ∘ Fin.castSucc) hfu hgu, mul_add]
    simp_rw [hcongr]
    rw [intervalIntegral.integral_add
      ((continuous_simplexAvg_step x hf).intervalIntegrable 0 1)
      ((continuous_simplexAvg_step x hg).intervalIntegrable 0 1), mul_add]

/-- Scalar multiplication of `simplexAvg`. -/
theorem simplexAvg_const_mul :
    ∀ {q : ℕ} (x : Fin (q + 1) → ℝ) (c : ℂ) (f : ℝ → ℂ),
      simplexAvg x (fun y ↦ c * f y) = c * simplexAvg x f
  | 0, _, _, _ => rfl
  | q + 1, x, c, f => by
    simp only [simplexAvg, simplexAvg_const_mul (x ∘ Fin.castSucc) c]
    have hpull : (fun u : ℝ ↦ ((u ^ q : ℝ) : ℂ) * (c *
        simplexAvg (x ∘ Fin.castSucc) (fun y ↦ f (u * y + (1 - u) * x (Fin.last (q + 1)))))) =
      fun u : ℝ ↦ c * (((u ^ q : ℝ) : ℂ) *
        simplexAvg (x ∘ Fin.castSucc) (fun y ↦ f (u * y + (1 - u) * x (Fin.last (q + 1))))) := by
      ext u; ring
    rw [hpull, intervalIntegral.integral_const_mul]
    ring

private theorem simplexAvg_ofReal_im :
    ∀ {m : ℕ} (z : Fin (m + 1) → ℝ) (k : ℝ → ℝ),
      (simplexAvg z (fun y ↦ (k y : ℂ))).im = 0
  | 0, _, _ => by simp [simplexAvg]
  | m + 1, z, k => by
    simp only [simplexAvg]
    have hcast : ∀ w : ℝ, ((w ^ m : ℝ) : ℂ) *
        simplexAvg (z ∘ Fin.castSucc)
          (fun y ↦ ((k (w * y + (1 - w) * z (Fin.last (m + 1))) : ℝ) : ℂ)) =
        ((w ^ m * (simplexAvg (z ∘ Fin.castSucc)
          (fun y ↦ ((k (w * y + (1 - w) * z (Fin.last (m + 1))) : ℝ) : ℂ))).re : ℝ) : ℂ) := by
      intro w
      have him := simplexAvg_ofReal_im (z ∘ Fin.castSucc)
        (fun y ↦ k (w * y + (1 - w) * z (Fin.last (m + 1))))
      apply Complex.ext
      · simp [Complex.mul_re, him]
      · simp [Complex.mul_im, him]
    simp_rw [hcast]
    rw [intervalIntegral.integral_ofReal]
    simp

/-- Pointwise norm domination under `simplexAvg`: if `‖f y‖ ≤ g y` everywhere with `f`, `g`
continuous, then `‖simplexAvg x f‖ ≤ (simplexAvg x (fun y ↦ (g y : ℂ))).re`. -/
theorem norm_simplexAvg_le_of_le :
    ∀ {q : ℕ} (x : Fin (q + 1) → ℝ) {f : ℝ → ℂ} {g : ℝ → ℝ},
      Continuous f → Continuous g → (∀ y, ‖f y‖ ≤ g y) →
      ‖simplexAvg x f‖ ≤ (simplexAvg x (fun y ↦ (g y : ℂ))).re
  | 0, x, f, g, _, _, hfg => by
    simp only [simplexAvg, Complex.ofReal_re]
    exact hfg (x 0)
  | q + 1, x, f, g, hf, hg, hfg => by
    simp only [simplexAvg]
    have hcast_rhs :
        (fun u : ℝ ↦ ((u ^ q : ℝ) : ℂ) *
          simplexAvg (x ∘ Fin.castSucc)
            (fun y ↦ ((g (u * y + (1 - u) * x (Fin.last (q + 1))) : ℝ) : ℂ))) =
        fun u : ℝ ↦ ((u ^ q * (simplexAvg (x ∘ Fin.castSucc)
            (fun y ↦ ((g (u * y + (1 - u) * x (Fin.last (q + 1))) : ℝ) : ℂ))).re : ℝ) : ℂ) := by
      ext u
      have him := simplexAvg_ofReal_im (x ∘ Fin.castSucc)
        (fun y ↦ g (u * y + (1 - u) * x (Fin.last (q + 1))))
      apply Complex.ext
      · simp [Complex.mul_re, him]
      · simp [Complex.mul_im, him]
    rw [hcast_rhs, intervalIntegral.integral_ofReal]
    have hrhs_re :
        (((q + 1 : ℕ) : ℂ) *
          ((∫ u in (0 : ℝ)..1, u ^ q *
            (simplexAvg (x ∘ Fin.castSucc)
              (fun y ↦ ((g (u * y + (1 - u) * x (Fin.last (q + 1))) : ℝ) : ℂ))).re : ℝ) : ℂ)).re =
        ((q + 1 : ℕ) : ℝ) *
          ∫ u in (0 : ℝ)..1, u ^ q *
            (simplexAvg (x ∘ Fin.castSucc)
              (fun y ↦ ((g (u * y + (1 - u) * x (Fin.last (q + 1))) : ℝ) : ℂ))).re := by
      simp
    rw [hrhs_re, norm_mul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hstep_le : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ‖((u ^ q : ℝ) : ℂ) *
          simplexAvg (x ∘ Fin.castSucc)
            (fun y ↦ f (u * y + (1 - u) * x (Fin.last (q + 1))))‖ ≤
        u ^ q *
          (simplexAvg (x ∘ Fin.castSucc)
            (fun y ↦ ((g (u * y + (1 - u) * x (Fin.last (q + 1))) : ℝ) : ℂ))).re := by
      intro u hu
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hu.1 q)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hu.1 q)
      exact norm_simplexAvg_le_of_le (x ∘ Fin.castSucc)
        (hf.comp ((continuous_const.mul continuous_id).add continuous_const))
        (hg.comp ((continuous_const.mul continuous_id).add continuous_const))
        (fun y ↦ hfg _)
    have hcont_re : Continuous fun u : ℝ ↦
        u ^ q * (simplexAvg (x ∘ Fin.castSucc)
          (fun y ↦ ((g (u * y + (1 - u) * x (Fin.last (q + 1))) : ℝ) : ℂ))).re := by
      refine (continuous_id.pow q).mul ?_
      have h1 := continuous_simplexAvg_affine (x ∘ Fin.castSucc)
        (Complex.continuous_ofReal.comp hg)
      have hpair : Continuous (fun u : ℝ ↦ (u, (1 - u) * x (Fin.last (q + 1)))) :=
        continuous_id.prodMk ((continuous_const.sub continuous_id).mul continuous_const)
      exact Complex.continuous_re.comp (h1.comp hpair)
    exact intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := 1) zero_le_one
      (Filter.Eventually.of_forall fun u hu ↦ hstep_le u ⟨hu.1.le, hu.2⟩)
      (hcont_re.intervalIntegrable 0 1)

/-- First moment of the uniform simplex average: `E_q(x; y ↦ y) = nodeMean x`. -/
theorem simplexAvg_id :
    ∀ {q : ℕ} (x : Fin (q + 1) → ℝ),
      simplexAvg x (fun y ↦ (y : ℂ)) = (nodeMean x : ℂ)
  | 0, x => by
    simp [simplexAvg, nodeMean]
  | q + 1, x => by
    simp only [simplexAvg]
    have hinner : ∀ u : ℝ,
        simplexAvg (x ∘ Fin.castSucc)
          (fun y : ℝ ↦ ((u * y + (1 - u) * x (Fin.last (q + 1)) : ℝ) : ℂ)) =
        ((u * nodeMean (x ∘ Fin.castSucc) + (1 - u) * x (Fin.last (q + 1)) : ℝ) : ℂ) := by
      intro u
      have hcast : (fun y : ℝ ↦ ((u * y + (1 - u) * x (Fin.last (q + 1)) : ℝ) : ℂ)) =
          fun y : ℝ ↦ (u : ℂ) * (y : ℂ) + (((1 - u) * x (Fin.last (q + 1)) : ℝ) : ℂ) := by
        ext y; push_cast; ring
      rw [hcast]
      rw [simplexAvg_add (x ∘ Fin.castSucc)
        (f := fun y : ℝ ↦ (u : ℂ) * (y : ℂ))
        (g := fun _ : ℝ ↦ (((1 - u) * x (Fin.last (q + 1)) : ℝ) : ℂ))
        (continuous_const.mul Complex.continuous_ofReal) continuous_const,
        simplexAvg_const_mul, simplexAvg_id (x ∘ Fin.castSucc), simplexAvg_const]
      push_cast; ring
    simp_rw [hinner]
    set m0 : ℝ := nodeMean (x ∘ Fin.castSucc)
    set a : ℝ := x (Fin.last (q + 1))
    have hsplit : (fun u : ℝ ↦ ((u ^ q : ℝ) : ℂ) * ((u * m0 + (1 - u) * a : ℝ) : ℂ)) =
        fun u : ℝ ↦ ((u ^ (q + 1) * m0 + (u ^ q - u ^ (q + 1)) * a : ℝ) : ℂ) := by
      ext u; push_cast; ring
    rw [hsplit, intervalIntegral.integral_ofReal]
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (q + 1) * m0) volume 0 1 :=
      ((continuous_id.pow (q + 1)).mul continuous_const).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun u : ℝ ↦ (u ^ q - u ^ (q + 1)) * a) volume 0 1 :=
      (((continuous_id.pow q).sub (continuous_id.pow (q + 1))).mul
        continuous_const).intervalIntegrable 0 1
    have hint_p : IntervalIntegrable (fun u : ℝ ↦ u ^ q) volume 0 1 :=
      (continuous_id.pow q).intervalIntegrable 0 1
    have hint_p1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (q + 1)) volume 0 1 :=
      (continuous_id.pow (q + 1)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub hint_p hint_p1,
      integral_pow, integral_pow]
    have hreal :
        ((q + 1 : ℕ) : ℝ) *
          (((1 ^ (q + 1 + 1) - 0 ^ (q + 1 + 1)) / (↑(q + 1) + 1)) * m0 +
            (((1 ^ (q + 1) - 0 ^ (q + 1)) / (↑q + 1)) -
              ((1 ^ (q + 1 + 1) - 0 ^ (q + 1 + 1)) / (↑(q + 1) + 1))) * a) =
        nodeMean x := by
      dsimp only [m0, a]
      unfold nodeMean
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [Function.comp_apply]
      push_cast
      have h1 : (q : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (q : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
    exact_mod_cast hreal

/-- Second moment of the uniform simplex average:
`E_q(x; y ↦ y^2) = (∑ x_j^2 + (∑ x_j)^2) / ((q + 1)(q + 2))`. -/
theorem simplexAvg_sq :
    ∀ {q : ℕ} (x : Fin (q + 1) → ℝ),
      simplexAvg x (fun y ↦ ((y ^ 2 : ℝ) : ℂ)) =
        (((∑ j : Fin (q + 1), x j ^ 2) + (∑ j : Fin (q + 1), x j) ^ 2) /
          (((q + 1 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ)) : ℂ)
  | 0, x => by
    simp [simplexAvg]
  | q + 1, x => by
    simp only [simplexAvg]
    set S1 : ℝ := ∑ j : Fin (q + 1), x j.castSucc
    set S2 : ℝ := ∑ j : Fin (q + 1), x j.castSucc ^ 2
    set a : ℝ := x (Fin.last (q + 1))
    set c2 : ℝ := (S2 + S1 ^ 2) / (((q + 1 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ))
    set c1 : ℝ := 2 * a * (S1 / ((q + 1 : ℕ) : ℝ))
    set c0 : ℝ := a ^ 2
    have hinner : ∀ u : ℝ,
        simplexAvg (x ∘ Fin.castSucc)
          (fun y : ℝ ↦ (((u * y + (1 - u) * a) ^ 2 : ℝ) : ℂ)) =
        ((u ^ 2 * c2 + u * (1 - u) * c1 + (1 - u) ^ 2 * c0 : ℝ) : ℂ) := by
      intro u
      have hexp : (fun y : ℝ ↦ (((u * y + (1 - u) * a) ^ 2 : ℝ) : ℂ)) =
          fun y : ℝ ↦
            (((u ^ 2 : ℝ) : ℂ) * ((y ^ 2 : ℝ) : ℂ) +
              (((2 * u * (1 - u) * a : ℝ) : ℂ) * (y : ℂ))) +
            (((1 - u) ^ 2 * a ^ 2 : ℝ) : ℂ) := by
        ext y; push_cast; ring
      rw [hexp]
      rw [simplexAvg_add (x ∘ Fin.castSucc)
          (f := fun y : ℝ ↦ ((u ^ 2 : ℝ) : ℂ) * ((y ^ 2 : ℝ) : ℂ) +
            (((2 * u * (1 - u) * a : ℝ) : ℂ) * (y : ℂ)))
          (g := fun _ : ℝ ↦ (((1 - u) ^ 2 * a ^ 2 : ℝ) : ℂ))
          ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.pow 2))).add
            (continuous_const.mul Complex.continuous_ofReal))
          continuous_const]
      rw [simplexAvg_add (x ∘ Fin.castSucc)
          (f := fun y : ℝ ↦ ((u ^ 2 : ℝ) : ℂ) * ((y ^ 2 : ℝ) : ℂ))
          (g := fun y : ℝ ↦ (((2 * u * (1 - u) * a : ℝ) : ℂ) * (y : ℂ)))
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.pow 2)))
          (continuous_const.mul Complex.continuous_ofReal)]
      rw [simplexAvg_const_mul, simplexAvg_const_mul,
        simplexAvg_sq (x ∘ Fin.castSucc), simplexAvg_id (x ∘ Fin.castSucc), simplexAvg_const]
      unfold nodeMean
      simp only [Function.comp_apply, S1, S2, c2, c1, c0]
      push_cast
      ring
    simp_rw [hinner]
    have hsplit : (fun u : ℝ ↦ ((u ^ q : ℝ) : ℂ) *
        ((u ^ 2 * c2 + u * (1 - u) * c1 + (1 - u) ^ 2 * c0 : ℝ) : ℂ)) =
        fun u : ℝ ↦ ((u ^ (q + 2) * c2 +
          (u ^ (q + 1) - u ^ (q + 2)) * c1 +
          (u ^ q - 2 * u ^ (q + 1) + u ^ (q + 2)) * c0 : ℝ) : ℂ) := by
      ext u; push_cast; ring
    rw [hsplit, intervalIntegral.integral_ofReal]
    have hp0 : IntervalIntegrable (fun u : ℝ ↦ u ^ q) volume 0 1 :=
      (continuous_id.pow q).intervalIntegrable 0 1
    have hp1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (q + 1)) volume 0 1 :=
      (continuous_id.pow (q + 1)).intervalIntegrable 0 1
    have hp2 : IntervalIntegrable (fun u : ℝ ↦ u ^ (q + 2)) volume 0 1 :=
      (continuous_id.pow (q + 2)).intervalIntegrable 0 1
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (q + 2) * c2) volume 0 1 :=
      hp2.mul_const c2
    have hint2 : IntervalIntegrable (fun u : ℝ ↦ (u ^ (q + 1) - u ^ (q + 2)) * c1) volume 0 1 :=
      (hp1.sub hp2).mul_const c1
    have hint3 : IntervalIntegrable
        (fun u : ℝ ↦ (u ^ q - 2 * u ^ (q + 1) + u ^ (q + 2)) * c0) volume 0 1 :=
      ((hp0.sub (hp1.const_mul 2)).add hp2).mul_const c0
    rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub hp1 hp2,
      intervalIntegral.integral_add (hp0.sub (hp1.const_mul 2)) hp2,
      intervalIntegral.integral_sub hp0 (hp1.const_mul 2),
      intervalIntegral.integral_const_mul,
      integral_pow, integral_pow, integral_pow]
    rw [Fin.sum_univ_castSucc (f := fun j : Fin (q + 2) ↦ x j ^ 2),
      Fin.sum_univ_castSucc (f := fun j : Fin (q + 2) ↦ x j)]
    have hreal :
        ((q + 1 : ℕ) : ℝ) *
          (((1 ^ (q + 2 + 1) - 0 ^ (q + 2 + 1)) / (↑(q + 2) + 1)) * c2 +
            (((1 ^ (q + 1 + 1) - 0 ^ (q + 1 + 1)) / (↑(q + 1) + 1)) -
              ((1 ^ (q + 2 + 1) - 0 ^ (q + 2 + 1)) / (↑(q + 2) + 1))) * c1 +
            (((1 ^ (q + 1) - 0 ^ (q + 1)) / (↑q + 1)) -
              2 * ((1 ^ (q + 1 + 1) - 0 ^ (q + 1 + 1)) / (↑(q + 1) + 1)) +
              ((1 ^ (q + 2 + 1) - 0 ^ (q + 2 + 1)) / (↑(q + 2) + 1))) * c0) =
        ((S2 + a ^ 2) + (S1 + a) ^ 2) / (((q + 1 + 1 : ℕ) : ℝ) * ((q + 1 + 2 : ℕ) : ℝ)) := by
      dsimp only [c2, c1, c0]
      push_cast
      have h1 : (q : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (q : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (q : ℝ) + 3 ≠ 0 := by positivity
      field_simp [h1, h2, h3]
      ring
    exact_mod_cast hreal

private theorem nodeVariance_eq_mean_sq_sub_sq_mean {q : ℕ} (x : Fin (q + 1) → ℝ) :
    nodeVariance x = (∑ j : Fin (q + 1), x j ^ 2) / (q + 1 : ℝ) - nodeMean x ^ 2 := by
  unfold nodeVariance nodeMean
  set S1 : ℝ := ∑ i : Fin (q + 1), x i
  set S2 : ℝ := ∑ j : Fin (q + 1), x j ^ 2
  have hsum : ∑ j : Fin (q + 1), (x j - S1 / (q + 1 : ℝ)) ^ 2 = S2 - S1 ^ 2 / (q + 1 : ℝ) := by
    have h2 : ∀ j : Fin (q + 1),
        (x j - S1 / (q + 1 : ℝ)) ^ 2 =
          x j ^ 2 - (2 * (S1 / (q + 1 : ℝ))) * x j + (S1 / (q + 1 : ℝ)) ^ 2 := fun _ ↦ by ring
    simp_rw [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change S2 - 2 * (S1 / ((q : ℝ) + 1)) * S1 + ((q + 1 : ℕ) : ℝ) * (S1 / ((q : ℝ) + 1)) ^ 2 =
      S2 - S1 ^ 2 / ((q : ℝ) + 1)
    push_cast
    have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hq1]
    ring
  rw [hsum]
  have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hq1]

/-- Centered second moment of the uniform simplex average:
`E_q(x; y ↦ (y - \bar{x})^2) = σ^2 / (q + 2)`. -/
theorem simplexAvg_centered_sq {q : ℕ} (x : Fin (q + 1) → ℝ) :
    simplexAvg x (fun y ↦ (((y - nodeMean x) ^ 2 : ℝ) : ℂ)) =
      ((nodeVariance x / (q + 2 : ℝ) : ℝ) : ℂ) := by
  have hexp : (fun y : ℝ ↦ (((y - nodeMean x) ^ 2 : ℝ) : ℂ)) =
      fun y : ℝ ↦
        (((y ^ 2 : ℝ) : ℂ) + (((-2 * nodeMean x : ℝ) : ℂ) * (y : ℂ))) +
        (((nodeMean x ^ 2 : ℝ) : ℂ)) := by
    ext y; push_cast; ring
  rw [hexp]
  rw [simplexAvg_add x
      (f := fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ) + (((-2 * nodeMean x : ℝ) : ℂ) * (y : ℂ)))
      (g := fun _ : ℝ ↦ ((nodeMean x ^ 2 : ℝ) : ℂ))
      ((Complex.continuous_ofReal.comp (continuous_id.pow 2)).add
        (continuous_const.mul Complex.continuous_ofReal))
      continuous_const]
  rw [simplexAvg_add x
      (f := fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ))
      (g := fun y : ℝ ↦ (((-2 * nodeMean x : ℝ) : ℂ) * (y : ℂ)))
      (Complex.continuous_ofReal.comp (continuous_id.pow 2))
      (continuous_const.mul Complex.continuous_ofReal)]
  rw [simplexAvg_const_mul, simplexAvg_sq, simplexAvg_id, simplexAvg_const,
    nodeVariance_eq_mean_sq_sub_sq_mean]
  unfold nodeMean
  push_cast
  have h1 : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  have h2 : (q : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (q + 1)
  field_simp [h1, h2]
  ring

private theorem hasDerivAt_expDividedDiff_succ {q : ℕ} (x : Fin (q + 2) → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ expDividedDiff s x)
      ((-Complex.I * (x (Fin.last (q + 1)) : ℂ)) * expDividedDiff t x +
        (-Complex.I) * expDividedDiff t (x ∘ Fin.castSucc)) t := by
  let _ : NormedAlgebra ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℂ) := Matrix.l2OpNormedAlgebraReal
  let A : Matrix (Fin (q + 2)) (Fin (q + 2)) ℂ := (-Complex.I) • bidiagMatrix x
  have hderiv : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (NormedSpace.exp (t • A) * A) t :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) A t
  let ev : Matrix (Fin (q + 2)) (Fin (q + 2)) ℂ →L[ℝ] ℂ :=
    { toLinearMap :=
        { toFun := fun M ↦ M 0 (Fin.last (q + 1))
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := (continuous_apply (Fin.last (q + 1))).comp (continuous_apply 0) }
  have hev : ∀ M : Matrix (Fin (q + 2)) (Fin (q + 2)) ℂ, ev M = M 0 (Fin.last (q + 1)) :=
    fun _ ↦ rfl
  have hcomp := ev.hasFDerivAt.comp_hasDerivAt t hderiv
  have hsm_all : ∀ s : ℝ, s • A = (-Complex.I * (s : ℂ)) • bidiagMatrix x := fun s ↦ by
    dsimp only [A]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_comm]
    rfl
  have hfun : (⇑ev ∘ fun s : ℝ ↦ NormedSpace.exp (s • A)) = fun s : ℝ ↦ expDividedDiff s x := by
    ext s
    rw [Function.comp_apply, hev, hsm_all s, exp_bidiagMatrix_top_right]
  rw [hfun] at hcomp
  convert hcomp using 1
  rw [hev, hsm_all t, Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hrest : ∑ k : Fin q,
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • bidiagMatrix x) 0 k.castSucc.castSucc *
        A k.castSucc.castSucc (Fin.last (q + 1)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hgt : k.castSucc.castSucc.1 + 1 < (Fin.last (q + 1) : Fin (q + 2)).1 := by
      simp only [Fin.val_castSucc, Fin.val_last]; omega
    simp only [A, Matrix.smul_apply, smul_eq_mul, bidiagMatrix_apply_of_gt_succ x hgt, mul_zero]
  rw [hrest, zero_add]
  have hA1 : A (Fin.castSucc (Fin.last q)) (Fin.last (q + 1)) = -Complex.I := by
    simp [A, bidiagMatrix_apply_superdiag x (Fin.castSucc (Fin.last q)) (Fin.last (q + 1))
      (by simp)]
  have hA2 : A (Fin.last (q + 1)) (Fin.last (q + 1)) =
      -Complex.I * (x (Fin.last (q + 1)) : ℂ) := by
    simp [A]
  rw [hA1, hA2]
  have hE0 : NormedSpace.exp ((-Complex.I * (t : ℂ)) • bidiagMatrix x)
      0 (Fin.castSucc (Fin.last q)) = expDividedDiff t (x ∘ Fin.castSucc) := by
    rw [exp_bidiagMatrix_apply_eq_expDividedDiff t x (Fin.zero_le _)]
    have hlen : (Fin.castSucc (Fin.last q) : Fin (q + 2)).1 - (0 : Fin (q + 2)).1 = q := by simp
    have hcast : ∀ (m : ℕ) (hm : m = q) (y : Fin (m + 1) → ℝ),
        (∀ k : Fin (m + 1), y k = (x ∘ Fin.castSucc) ⟨k.1, by omega⟩) →
        expDividedDiff t y = expDividedDiff t (x ∘ Fin.castSucc) := by
      rintro _ rfl y hy; congr 1; ext k; exact hy k
    exact hcast _ hlen _ fun k ↦ by simp [subSlice_apply, Fin.castSucc]
  rw [hE0, exp_bidiagMatrix_top_right]
  ring

private theorem continuous_expDividedDiff {q : ℕ} (x : Fin (q + 1) → ℝ) :
    Continuous fun t : ℝ ↦ expDividedDiff t x := by
  let _ : NormedAlgebra ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hcont : Continuous fun t : ℝ ↦
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • bidiagMatrix x) :=
    NormedSpace.exp_continuous.comp <|
      (continuous_const.mul Complex.continuous_ofReal).smul continuous_const
  have hcomp : Continuous fun t : ℝ ↦
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • bidiagMatrix x) 0 (Fin.last q) :=
    (continuous_apply (Fin.last q)).comp ((continuous_apply 0).comp hcont)
  simpa only [exp_bidiagMatrix_top_right] using hcomp

/-- **Hermite–Genocchi integral representation**:
`e^{-i τ [x_0, ..., x_q]} = ((-i τ)^q / q!) · E_q(x; y ↦ e^{-i τ y})`. -/
theorem expDividedDiff_eq_simplexAvg (τ : ℝ) :
    ∀ {q : ℕ} (x : Fin (q + 1) → ℝ),
      expDividedDiff τ x =
        (-Complex.I * (τ : ℂ)) ^ q / (q.factorial : ℂ) *
          simplexAvg x (fun y ↦ Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)))
  | 0, x => by
    simp [expDividedDiff_zero, simplexAvg]
  | q + 1, x => by
    set a : ℝ := x (Fin.last (q + 1))
    have hderiv : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * (a : ℂ)) * expDividedDiff s x)
          (-Complex.I * Complex.exp (Complex.I * (t : ℂ) * (a : ℂ)) *
            expDividedDiff t (x ∘ Fin.castSucc)) t := by
      intro t
      have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * (a : ℂ)))
          (Complex.exp (Complex.I * (t : ℂ) * (a : ℂ)) * (Complex.I * (a : ℂ))) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ) * (a : ℂ))
            (Complex.I * (a : ℂ)) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
          have h2 := (h1.const_mul Complex.I).mul_const (a : ℂ)
          simpa using h2
        simpa using hlin.cexp
      have hprod := hexp.mul (hasDerivAt_expDividedDiff_succ x t)
      convert hprod using 1
      ring
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ -Complex.I * Complex.exp (Complex.I * (t : ℂ) * (a : ℂ)) *
          expDividedDiff t (x ∘ Fin.castSucc)) volume 0 τ :=
      ((continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).mul
        (continuous_expDividedDiff (x ∘ Fin.castSucc))).intervalIntegrable 0 τ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hderiv t) hint
    have hzero : expDividedDiff 0 x = 0 := by
      simp [expDividedDiff_at_zero]
    rw [hzero, mul_zero, sub_zero] at hftc
    have hsolve : expDividedDiff τ x =
        Complex.exp (-Complex.I * (τ : ℂ) * (a : ℂ)) *
          ∫ s in (0 : ℝ)..τ,
            -Complex.I * Complex.exp (Complex.I * (s : ℂ) * (a : ℂ)) *
              expDividedDiff s (x ∘ Fin.castSucc) := by
      rw [hftc, ← mul_assoc, ← Complex.exp_add]
      have hcancel : -Complex.I * (τ : ℂ) * (a : ℂ) + Complex.I * (τ : ℂ) * (a : ℂ) = 0 := by ring
      rw [hcancel, Complex.exp_zero, one_mul]
    have hchg := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := fun s : ℝ ↦ -Complex.I * Complex.exp (Complex.I * (s : ℂ) * (a : ℂ)) *
        expDividedDiff s (x ∘ Fin.castSucc)) τ
    rw [mul_zero, mul_one] at hchg
    rw [hsolve, ← hchg, Complex.real_smul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    have hintegrand : ∀ u : ℝ,
        Complex.exp (-Complex.I * (τ : ℂ) * (a : ℂ)) *
          ((τ : ℂ) *
            (-Complex.I * Complex.exp (Complex.I * ((τ * u : ℝ) : ℂ) * (a : ℂ)) *
              expDividedDiff (τ * u) (x ∘ Fin.castSucc))) =
        ((-Complex.I * (τ : ℂ)) ^ (q + 1) / ((q + 1).factorial : ℂ) * ((q + 1 : ℕ) : ℂ)) *
          (((u ^ q : ℝ) : ℂ) *
            simplexAvg (x ∘ Fin.castSucc)
              (fun y ↦ Complex.exp (-Complex.I * (τ : ℂ) * ((u * y + (1 - u) * a : ℝ) : ℂ)))) := by
      intro u
      rw [expDividedDiff_eq_simplexAvg (τ * u) (x ∘ Fin.castSucc)]
      have hshift_exp :
          Complex.exp (-Complex.I * (τ : ℂ) * ((1 - u : ℝ) : ℂ) * (a : ℂ)) *
            simplexAvg (x ∘ Fin.castSucc)
              (fun y ↦ Complex.exp (-Complex.I * ((τ * u : ℝ) : ℂ) * (y : ℂ))) =
          simplexAvg (x ∘ Fin.castSucc)
            (fun y ↦ Complex.exp (-Complex.I * (τ : ℂ) * ((u * y + (1 - u) * a : ℝ) : ℂ))) := by
        rw [← simplexAvg_const_mul]
        congr 1; ext y
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      rw [← hshift_exp]
      have hcomb : Complex.exp (-Complex.I * (τ : ℂ) * (a : ℂ)) *
          Complex.exp (Complex.I * ((τ * u : ℝ) : ℂ) * (a : ℂ)) =
          Complex.exp (-Complex.I * (τ : ℂ) * ((1 - u : ℝ) : ℂ) * (a : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      have hfac : ((q + 1).factorial : ℂ) = ((q + 1 : ℕ) : ℂ) * (q.factorial : ℂ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hq1 : ((q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
      have hqf : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
      calc
        Complex.exp (-Complex.I * (τ : ℂ) * (a : ℂ)) *
            ((τ : ℂ) *
              (-Complex.I * Complex.exp (Complex.I * ((τ * u : ℝ) : ℂ) * (a : ℂ)) *
                ((-Complex.I * ((τ * u : ℝ) : ℂ)) ^ q / (q.factorial : ℂ) *
                  simplexAvg (x ∘ Fin.castSucc)
                    (fun y ↦ Complex.exp (-Complex.I * ((τ * u : ℝ) : ℂ) * (y : ℂ))))))
            = (Complex.exp (-Complex.I * (τ : ℂ) * (a : ℂ)) *
                Complex.exp (Complex.I * ((τ * u : ℝ) : ℂ) * (a : ℂ))) *
              ((-Complex.I * (τ : ℂ)) * ((-Complex.I * (τ : ℂ) * (u : ℂ)) ^ q / (q.factorial : ℂ)) *
                simplexAvg (x ∘ Fin.castSucc)
                  (fun y ↦ Complex.exp (-Complex.I * ((τ * u : ℝ) : ℂ) * (y : ℂ)))) := by
          push_cast; ring
        _ = ((-Complex.I * (τ : ℂ)) ^ (q + 1) / ((q + 1).factorial : ℂ) * ((q + 1 : ℕ) : ℂ)) *
              (((u ^ q : ℝ) : ℂ) *
                (Complex.exp (-Complex.I * (τ : ℂ) * ((1 - u : ℝ) : ℂ) * (a : ℂ)) *
                  simplexAvg (x ∘ Fin.castSucc)
                    (fun y ↦ Complex.exp (-Complex.I * ((τ * u : ℝ) : ℂ) * (y : ℂ))))) := by
          rw [hcomb, hfac, mul_pow, pow_succ]
          push_cast
          field_simp [hq1, hqf]
    simp_rw [hintegrand]
    rw [intervalIntegral.integral_const_mul]
    simp only [simplexAvg, a]
    ring

/-- Sharp magnitude bound for exponential divided differences:
`‖e^{-i τ [x_0, ..., x_q]}‖ ≤ |τ|^q / q!` for all real `τ` and real nodes `x_0, ..., x_q`. -/
theorem norm_expDividedDiff_le (τ : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ) :
    ‖expDividedDiff τ x‖ ≤ |τ| ^ q / (q.factorial : ℝ) := by
  rw [expDividedDiff_eq_simplexAvg, norm_mul, norm_div, norm_pow, norm_mul, norm_neg,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  have h1 : ‖simplexAvg x (fun y ↦ Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)))‖ ≤ 1 := by
    have hle := norm_simplexAvg_le_of_le x
      (f := fun y ↦ Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ))) (g := fun _ ↦ (1 : ℝ))
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      continuous_const
      (fun y ↦ by
        have : -Complex.I * (τ : ℂ) * (y : ℂ) = ((-(τ * y) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I])
    simpa [simplexAvg_const] using hle
  calc
    |τ| ^ q / (q.factorial : ℝ) *
        ‖simplexAvg x (fun y ↦ Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)))‖
      ≤ |τ| ^ q / (q.factorial : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = |τ| ^ q / (q.factorial : ℝ) := mul_one _

private theorem norm_exp_neg_I_sub_one_add_I_le (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ)) - 1 + Complex.I * (θ : ℂ)‖ ≤ θ ^ 2 / 2 := by
  have h1 : ∀ t : ℝ, ‖Complex.exp (-Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
    intro t
    have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ Complex.exp (-Complex.I * (r : ℂ)))
        (-Complex.I * Complex.exp (-Complex.I * (s : ℂ))) s := by
      intro s
      have hlin : HasDerivAt (fun r : ℝ ↦ -Complex.I * (r : ℂ)) (-Complex.I) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-Complex.I)
      simpa [mul_comm] using hlin.cexp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ ↦ hd s)
      ((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 t)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hftc
    rw [← hftc]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 1)
      (f := fun s : ℝ ↦ -Complex.I * Complex.exp (-Complex.I * (s : ℂ))) (fun s _ ↦ by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
        have : -Complex.I * (s : ℂ) = ((-s : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I])
    simpa using hbound
  have hd2 : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ Complex.exp (-Complex.I * (r : ℂ)) - 1 + Complex.I * (r : ℂ))
        (-Complex.I * (Complex.exp (-Complex.I * (s : ℂ)) - 1)) s := by
    intro s
    have hlin1 : HasDerivAt (fun r : ℝ ↦ -Complex.I * (r : ℂ)) (-Complex.I) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-Complex.I)
    have hlin2 : HasDerivAt (fun r : ℝ ↦ Complex.I * (r : ℂ)) Complex.I s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
    have hcomb := (hlin1.cexp.sub (hasDerivAt_const s (1 : ℂ))).add hlin2
    convert hcomb using 1
    ring
  have hint2 : IntervalIntegrable
      (fun s : ℝ ↦ -Complex.I * (Complex.exp (-Complex.I * (s : ℂ)) - 1)) volume 0 θ :=
    (continuous_const.mul ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).sub
      continuous_const)).intervalIntegrable 0 θ
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := θ)
    (fun s _ ↦ hd2 s) hint2
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, add_zero, sub_zero] at hftc2
  rw [← hftc2]
  rcases le_total 0 θ with hθ | hθ
  · have hbound := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hθ
      (f := fun s : ℝ ↦ -Complex.I * (Complex.exp (-Complex.I * (s : ℂ)) - 1))
      (g := fun s : ℝ ↦ s)
      (Filter.Eventually.of_forall fun s hs ↦ by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
        exact (h1 s).trans_eq (abs_of_nonneg hs.1.le))
      (continuous_id.intervalIntegrable 0 θ)
    simpa [integral_id] using hbound
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hθ
      (f := fun s : ℝ ↦ -Complex.I * (Complex.exp (-Complex.I * (s : ℂ)) - 1))
      (g := fun s : ℝ ↦ -s)
      (Filter.Eventually.of_forall fun s hs ↦ by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
        exact (h1 s).trans_eq (abs_of_nonpos hs.2))
      (continuous_neg.intervalIntegrable θ 0)
    have hneg : ∫ x in θ..0, -x = -(∫ x in θ..0, x) := intervalIntegral.integral_neg (μ := volume)
    rw [hneg, integral_id] at hbound
    linarith

/-- **Variance-controlled phase approximation bound** (Appendix B, Eq. (35)):
`‖e^{-i τ [x_0, ..., x_q]} - ((-i τ)^q / q!) e^{-i τ \bar{x}}‖ ≤
(|τ|^q / q!) · σ^2 τ^2 / (2(q + 2))`.
Holds unconditionally for all `τ : ℝ` and all real nodes `x_0, ..., x_q`. -/
theorem norm_expDividedDiff_sub_phase_le (τ : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ) :
    ‖expDividedDiff τ x -
        (-Complex.I * (τ : ℂ)) ^ q / (q.factorial : ℂ) *
          Complex.exp (-Complex.I * (τ : ℂ) * (nodeMean x : ℂ))‖ ≤
      |τ| ^ q / (q.factorial : ℝ) * (nodeVariance x * τ ^ 2 / (2 * (q + 2 : ℝ))) := by
  rw [expDividedDiff_eq_simplexAvg]
  set μ : ℝ := nodeMean x
  have hfactor :
      (-Complex.I * (τ : ℂ)) ^ q / (q.factorial : ℂ) *
          simplexAvg x (fun y ↦ Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ))) -
        (-Complex.I * (τ : ℂ)) ^ q / (q.factorial : ℂ) *
          Complex.exp (-Complex.I * (τ : ℂ) * (μ : ℂ)) =
      ((-Complex.I * (τ : ℂ)) ^ q / (q.factorial : ℂ) *
          Complex.exp (-Complex.I * (τ : ℂ) * (μ : ℂ))) *
        simplexAvg x (fun y ↦
          Complex.exp (-Complex.I * (τ : ℂ) * ((y - μ : ℝ) : ℂ)) - 1 +
            Complex.I * (τ : ℂ) * ((y - μ : ℝ) : ℂ)) := by
    have hmean0 : simplexAvg x (fun y ↦ Complex.I * (τ : ℂ) * ((y - μ : ℝ) : ℂ)) = 0 := by
      have hre : (fun y : ℝ ↦ Complex.I * (τ : ℂ) * ((y - μ : ℝ) : ℂ)) =
          fun y : ℝ ↦ Complex.I * (τ : ℂ) * ((y : ℂ) + (-(μ : ℂ))) := by
        ext y; push_cast; ring
      rw [hre, simplexAvg_const_mul,
        simplexAvg_add x (f := fun y : ℝ ↦ (y : ℂ)) (g := fun _ : ℝ ↦ -(μ : ℂ))
          Complex.continuous_ofReal continuous_const,
        simplexAvg_id, simplexAvg_const]
      simp [μ]
    have h1 : simplexAvg x (fun y ↦
          Complex.exp (-Complex.I * (τ : ℂ) * ((y - μ : ℝ) : ℂ)) - 1 +
            Complex.I * (τ : ℂ) * ((y - μ : ℝ) : ℂ)) =
        simplexAvg x (fun y ↦ Complex.exp (-Complex.I * (τ : ℂ) * ((y - μ : ℝ) : ℂ))) - 1 := by
      have hsplit : (fun y : ℝ ↦
            Complex.exp (-Complex.I * (τ : ℂ) * ((y - μ : ℝ) : ℂ)) - 1 +
              Complex.I * (τ : ℂ) * ((y - μ : ℝ) : ℂ)) =
          fun y : ℝ ↦
            (Complex.exp (-Complex.I * (τ : ℂ) * ((y - μ : ℝ) : ℂ)) + (-1 : ℂ)) +
              Complex.I * (τ : ℂ) * ((y - μ : ℝ) : ℂ) := by
        ext y; ring
      have hc1 : Continuous fun y : ℝ ↦
          Complex.exp (-Complex.I * (τ : ℂ) * ((y - μ : ℝ) : ℂ)) :=
        Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_id.sub continuous_const)))
      have hc2 : Continuous fun y : ℝ ↦ Complex.I * (τ : ℂ) * ((y - μ : ℝ) : ℂ) :=
        continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))
      rw [hsplit,
        simplexAvg_add x
          (f := fun y : ℝ ↦ Complex.exp (-Complex.I * (τ : ℂ) * ((y - μ : ℝ) : ℂ)) + (-1 : ℂ))
          (g := fun y : ℝ ↦ Complex.I * (τ : ℂ) * ((y - μ : ℝ) : ℂ))
          (hc1.add continuous_const) hc2,
        simplexAvg_add x
          (f := fun y : ℝ ↦ Complex.exp (-Complex.I * (τ : ℂ) * ((y - μ : ℝ) : ℂ)))
          (g := fun _ : ℝ ↦ (-1 : ℂ))
          hc1 continuous_const,
        simplexAvg_const, hmean0, add_zero]
      ring
    rw [h1]
    have hshift : Complex.exp (-Complex.I * (τ : ℂ) * (μ : ℂ)) *
        simplexAvg x (fun y ↦ Complex.exp (-Complex.I * (τ : ℂ) * ((y - μ : ℝ) : ℂ))) =
        simplexAvg x (fun y ↦ Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ))) := by
      rw [← simplexAvg_const_mul]
      congr 1; ext y; rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc
      (-Complex.I * (τ : ℂ)) ^ q / (q.factorial : ℂ) *
          simplexAvg x (fun y ↦ Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ))) -
        (-Complex.I * (τ : ℂ)) ^ q / (q.factorial : ℂ) *
          Complex.exp (-Complex.I * (τ : ℂ) * (μ : ℂ))
        = (-Complex.I * (τ : ℂ)) ^ q / (q.factorial : ℂ) *
            (Complex.exp (-Complex.I * (τ : ℂ) * (μ : ℂ)) *
              simplexAvg x (fun y ↦ Complex.exp (-Complex.I * (τ : ℂ) * ((y - μ : ℝ) : ℂ))) -
              Complex.exp (-Complex.I * (τ : ℂ) * (μ : ℂ))) := by
          rw [hshift]; ring
      _ = _ := by ring
  rw [hfactor, norm_mul, norm_mul, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  have hphase_norm : ‖Complex.exp (-Complex.I * (τ : ℂ) * (μ : ℂ))‖ = 1 := by
    have : -Complex.I * (τ : ℂ) * (μ : ℂ) = ((-(τ * μ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [hphase_norm, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle := norm_simplexAvg_le_of_le x
    (f := fun y ↦ Complex.exp (-Complex.I * (τ : ℂ) * ((y - μ : ℝ) : ℂ)) - 1 +
      Complex.I * (τ : ℂ) * ((y - μ : ℝ) : ℂ))
    (g := fun y ↦ (τ ^ 2 / 2) * (y - μ) ^ 2)
    (((Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.sub continuous_const)))).sub continuous_const).add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.sub continuous_const))))
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
    (fun y ↦ by
      have harg : -Complex.I * (τ : ℂ) * ((y - μ : ℝ) : ℂ) =
          -Complex.I * ((τ * (y - μ) : ℝ) : ℂ) := by push_cast; ring
      have harg2 : Complex.I * (τ : ℂ) * ((y - μ : ℝ) : ℂ) =
          Complex.I * ((τ * (y - μ) : ℝ) : ℂ) := by push_cast; ring
      rw [harg, harg2]
      calc
        ‖Complex.exp (-Complex.I * ((τ * (y - μ) : ℝ) : ℂ)) - 1 +
            Complex.I * ((τ * (y - μ) : ℝ) : ℂ)‖
          ≤ (τ * (y - μ)) ^ 2 / 2 := norm_exp_neg_I_sub_one_add_I_le (τ * (y - μ))
        _ = τ ^ 2 / 2 * (y - μ) ^ 2 := by ring)
  refine hle.trans_eq ?_
  have hpull : (fun y : ℝ ↦ ((τ ^ 2 / 2 * (y - μ) ^ 2 : ℝ) : ℂ)) =
      fun y : ℝ ↦ ((τ ^ 2 / 2 : ℝ) : ℂ) * (((y - μ) ^ 2 : ℝ) : ℂ) := by
    ext y; push_cast; ring
  rw [hpull, simplexAvg_const_mul, simplexAvg_centered_sq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hq2 : (q : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hq2]

/-- Ratio form of Appendix B, Eq. (35): for `τ ≠ 0`,
`‖q! e^{-i τ [x_0, ..., x_q]} / ((-i τ)^q e^{-i τ \bar{x}}) - 1‖ ≤ σ^2 τ^2 / (2(q + 2))`. -/
theorem norm_expDividedDiff_ratio_sub_one_le {τ : ℝ} (hτ : τ ≠ 0) {q : ℕ}
    (x : Fin (q + 1) → ℝ) :
    ‖((q.factorial : ℂ) * expDividedDiff τ x) /
        ((-Complex.I * (τ : ℂ)) ^ q *
          Complex.exp (-Complex.I * (τ : ℂ) * (nodeMean x : ℂ))) - 1‖ ≤
      nodeVariance x * τ ^ 2 / (2 * (q + 2 : ℝ)) := by
  have hpow_ne : (-Complex.I * (τ : ℂ)) ^ q ≠ 0 :=
    pow_ne_zero q (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hτ))
  have hexp_ne : Complex.exp (-Complex.I * (τ : ℂ) * (nodeMean x : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hqf : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hrew : ((q.factorial : ℂ) * expDividedDiff τ x) /
        ((-Complex.I * (τ : ℂ)) ^ q *
          Complex.exp (-Complex.I * (τ : ℂ) * (nodeMean x : ℂ))) - 1 =
      (expDividedDiff τ x -
        (-Complex.I * (τ : ℂ)) ^ q / (q.factorial : ℂ) *
          Complex.exp (-Complex.I * (τ : ℂ) * (nodeMean x : ℂ))) /
        ((-Complex.I * (τ : ℂ)) ^ q / (q.factorial : ℂ) *
          Complex.exp (-Complex.I * (τ : ℂ) * (nodeMean x : ℂ))) := by
    have hpow_ne' : (-(Complex.I * (τ : ℂ))) ^ q ≠ 0 := by simpa [neg_mul] using hpow_ne
    field_simp [hpow_ne, hpow_ne', hexp_ne, hqf]
  rw [hrew, norm_div]
  have hnorm_den : ‖(-Complex.I * (τ : ℂ)) ^ q / (q.factorial : ℂ) *
      Complex.exp (-Complex.I * (τ : ℂ) * (nodeMean x : ℂ))‖ = |τ| ^ q / (q.factorial : ℝ) := by
    rw [norm_mul, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    have : -Complex.I * (τ : ℂ) * (nodeMean x : ℂ) =
        ((-(τ * nodeMean x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hnorm_den]
  have hpos : (0 : ℝ) < |τ| ^ q / (q.factorial : ℝ) := by
    have : 0 < |τ| := abs_pos.mpr hτ
    positivity
  rw [div_le_iff₀ hpos, mul_comm (nodeVariance x * τ ^ 2 / (2 * (q + 2 : ℝ)))]
  exact norm_expDividedDiff_sub_phase_le τ x

/-! ### Exact variance bound under consecutive energy differences `|x_{j+1} - x_j| ≤ ΔE` -/

private theorem sum_sub_sq_eq_variance {q : ℕ} (x : Fin (q + 1) → ℝ) :
    ∑ i : Fin (q + 1), ∑ j : Fin (q + 1), (x i - x j) ^ 2 =
      2 * ((q + 1 : ℝ) ^ 2 * nodeVariance x) := by
  have h1 : ∀ i j : Fin (q + 1), (x i - x j) ^ 2 = x i ^ 2 - 2 * (x i * x j) + x j ^ 2 :=
    fun _ _ ↦ by ring
  have hcross : ∑ i : Fin (q + 1), ∑ j : Fin (q + 1), 2 * (x i * x j) =
      2 * (∑ i : Fin (q + 1), x i) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hleft : ∑ i : Fin (q + 1), ∑ _j : Fin (q + 1), x i ^ 2 =
      ((q + 1 : ℕ) : ℝ) * ∑ i : Fin (q + 1), x i ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
  have hright : ∑ _i : Fin (q + 1), ∑ j : Fin (q + 1), x j ^ 2 =
      ((q + 1 : ℕ) : ℝ) * ∑ j : Fin (q + 1), x j ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcross, hleft, hright]
  rw [nodeVariance_eq_mean_sq_sub_sq_mean]
  unfold nodeMean
  have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hq1]
  ring

private theorem sum_fin_nat_sq : ∀ n : ℕ,
    ∑ i : Fin n, ((i.1 : ℝ) ^ 2) = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6
  | 0 => by simp
  | n + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_fin_nat_sq n]
    push_cast
    ring

private theorem sum_fin_nat : ∀ n : ℕ,
    ∑ i : Fin n, (i.1 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2
  | 0 => by simp
  | n + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_fin_nat n]
    push_cast
    ring

/-- The variance of the arithmetic progression `0, ΔE, ..., q ΔE` is `q (q + 2) / 12 · ΔE^2`. -/
theorem nodeVariance_arithProg (q : ℕ) (ΔE : ℝ) :
    nodeVariance (fun j : Fin (q + 1) ↦ (j.1 : ℝ) * ΔE) =
      (q : ℝ) * ((q : ℝ) + 2) / 12 * ΔE ^ 2 := by
  have hpair := sum_sub_sq_eq_variance (fun j : Fin (q + 1) ↦ (j.1 : ℝ) * ΔE)
  have hsum : ∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
      ((i.1 : ℝ) * ΔE - (j.1 : ℝ) * ΔE) ^ 2 =
      2 * ((q + 1 : ℝ) ^ 2 * ((q : ℝ) * ((q : ℝ) + 2) / 12 * ΔE ^ 2)) := by
    have h1 : ∀ i j : Fin (q + 1), ((i.1 : ℝ) * ΔE - (j.1 : ℝ) * ΔE) ^ 2 =
        ΔE ^ 2 * ((i.1 : ℝ) ^ 2 - 2 * ((i.1 : ℝ) * (j.1 : ℝ)) + (j.1 : ℝ) ^ 2) :=
      fun _ _ ↦ by ring
    have hcross : ∑ i : Fin (q + 1), ∑ j : Fin (q + 1), 2 * ((i.1 : ℝ) * (j.1 : ℝ)) =
        2 * (∑ i : Fin (q + 1), (i.1 : ℝ)) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hleft : ∑ i : Fin (q + 1), ∑ _j : Fin (q + 1), (i.1 : ℝ) ^ 2 =
        ((q + 1 : ℕ) : ℝ) * ∑ i : Fin (q + 1), (i.1 : ℝ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
    have hright : ∑ _i : Fin (q + 1), ∑ j : Fin (q + 1), (j.1 : ℝ) ^ 2 =
        ((q + 1 : ℕ) : ℝ) * ∑ j : Fin (q + 1), (j.1 : ℝ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcross,
      hleft, hright, sum_fin_nat_sq, sum_fin_nat]
    push_cast
    ring
  rw [hsum] at hpair
  have hpos : (2 : ℝ) * ((q : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  have hmul : (2 * ((q : ℝ) + 1) ^ 2) * ((q : ℝ) * ((q : ℝ) + 2) / 12 * ΔE ^ 2) =
      (2 * ((q : ℝ) + 1) ^ 2) * nodeVariance (fun j : Fin (q + 1) ↦ (j.1 : ℝ) * ΔE) := by
    simpa only [mul_assoc] using hpair
  exact (mul_left_cancel₀ hpos hmul).symm

private theorem abs_sub_le_of_step_bound {q : ℕ} {x : Fin (q + 1) → ℝ} {ΔE : ℝ}
    (hstep : ∀ j : Fin q, |x j.succ - x j.castSucc| ≤ ΔE) :
    ∀ i j : Fin (q + 1), |x i - x j| ≤ |(i.1 : ℝ) - (j.1 : ℝ)| * ΔE := by
  have hle_right : ∀ a b : Fin (q + 1), a ≤ b →
      |x b - x a| ≤ ((b.1 : ℝ) - (a.1 : ℝ)) * ΔE := by
    intro a b hab
    have hdiff : ∀ d : ℕ, ∀ (a : Fin (q + 1)) (h : a.1 + d < q + 1),
        |x ⟨a.1 + d, h⟩ - x a| ≤ (d : ℝ) * ΔE := by
      intro d
      induction d with
      | zero =>
        intro a _
        simp
      | succ d ih =>
        intro a h
        have hlt : a.1 + d < q := by omega
        have h1 := ih a (by omega)
        have h2 := hstep ⟨a.1 + d, hlt⟩
        have htri : |x ⟨a.1 + (d + 1), h⟩ - x a| ≤
            |x ⟨a.1 + (d + 1), h⟩ - x ⟨a.1 + d, by omega⟩| +
              |x ⟨a.1 + d, by omega⟩ - x a| := by
          have := abs_add_le (x ⟨a.1 + (d + 1), h⟩ - x ⟨a.1 + d, by omega⟩)
            (x ⟨a.1 + d, by omega⟩ - x a)
          simpa [sub_add_sub_cancel] using this
        have hcast : x ⟨a.1 + (d + 1), h⟩ - x ⟨a.1 + d, by omega⟩ =
            x (⟨a.1 + d, hlt⟩ : Fin q).succ - x (⟨a.1 + d, hlt⟩ : Fin q).castSucc := rfl
        rw [hcast] at htri
        push_cast
        linarith
    have hd := hdiff (b.1 - a.1) a (by omega)
    have hbeq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (q + 1)) = b := by ext; simp; omega
    rw [hbeq, Nat.cast_sub hab] at hd
    exact hd
  intro i j
  rcases le_total i j with hij | hji
  · rw [abs_sub_comm (x i) (x j), abs_sub_comm (i.1 : ℝ) (j.1 : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij))]
    exact hle_right i j hij
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hji))]
    exact hle_right j i hji

/-- **Maximum-variance theorem under consecutive energy differences**:
if `|x_{j+1} - x_j| ≤ ΔE` for all `j`, then `σ^2(x) ≤ q (q + 2) / 12 · ΔE^2`, with equality
attained by the arithmetic progression `x_j = j ΔE`. -/
theorem nodeVariance_le_of_step_bound {q : ℕ} {x : Fin (q + 1) → ℝ} {ΔE : ℝ}
    (hstep : ∀ j : Fin q, |x j.succ - x j.castSucc| ≤ ΔE) :
    nodeVariance x ≤ (q : ℝ) * ((q : ℝ) + 2) / 12 * ΔE ^ 2 := by
  have hpair := sum_sub_sq_eq_variance x
  have hpair_ap := sum_sub_sq_eq_variance (fun j : Fin (q + 1) ↦ (j.1 : ℝ) * ΔE)
  rw [nodeVariance_arithProg] at hpair_ap
  have hle : ∑ i : Fin (q + 1), ∑ j : Fin (q + 1), (x i - x j) ^ 2 ≤
      ∑ i : Fin (q + 1), ∑ j : Fin (q + 1), ((i.1 : ℝ) * ΔE - (j.1 : ℝ) * ΔE) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have habs := abs_sub_le_of_step_bound hstep i j
    have hsq := sq_le_sq' (by linarith [abs_nonneg (x i - x j)]) habs
    have h1 : (|x i - x j|) ^ 2 = (x i - x j) ^ 2 := sq_abs _
    have h2 : (|(i.1 : ℝ) - (j.1 : ℝ)| * ΔE) ^ 2 = ((i.1 : ℝ) * ΔE - (j.1 : ℝ) * ΔE) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    linarith
  rw [hpair, hpair_ap] at hle
  have hpos : (0 : ℝ) < 2 * ((q : ℝ) + 1) ^ 2 := by positivity
  have hmul : (2 * ((q : ℝ) + 1) ^ 2) * nodeVariance x ≤
      (2 * ((q : ℝ) + 1) ^ 2) * ((q : ℝ) * ((q : ℝ) + 2) / 12 * ΔE ^ 2) := by
    simpa only [mul_assoc] using hle
  exact le_of_mul_le_mul_left hmul hpos

/-- **Single-interval phase approximation bound under consecutive energy differences**:
if `|x_{j+1} - x_j| ≤ ΔE` for all `j`, then
`‖e^{-i τ [x_0, ..., x_q]} - ((-i τ)^q / q!) e^{-i τ \bar{x}}‖ ≤
(|τ|^q / q!) · (q / 6) · (τ ΔE / 2)^2`.
The factor `(q + 2)` in Eq. (35) cancels identically with the `(q + 2)` factor in the maximum
variance `q (q + 2) ΔE^2 / 12`. -/
theorem norm_expDividedDiff_sub_phase_step_le (τ : ℝ) {q : ℕ} {x : Fin (q + 1) → ℝ} {ΔE : ℝ}
    (hstep : ∀ j : Fin q, |x j.succ - x j.castSucc| ≤ ΔE) :
    ‖expDividedDiff τ x -
        (-Complex.I * (τ : ℂ)) ^ q / (q.factorial : ℂ) *
          Complex.exp (-Complex.I * (τ : ℂ) * (nodeMean x : ℂ))‖ ≤
      |τ| ^ q / (q.factorial : ℝ) * ((q : ℝ) / 6 * (τ * ΔE / 2) ^ 2) := by
  refine (norm_expDividedDiff_sub_phase_le τ x).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hv := nodeVariance_le_of_step_bound hstep
  have hq2 : (0 : ℝ) < (q : ℝ) + 2 := by positivity
  calc
    nodeVariance x * τ ^ 2 / (2 * ((q : ℝ) + 2))
      ≤ ((q : ℝ) * ((q : ℝ) + 2) / 12 * ΔE ^ 2) * τ ^ 2 / (2 * ((q : ℝ) + 2)) := by
        gcongr
    _ = (q : ℝ) / 6 * (τ * ΔE / 2) ^ 2 := by
        field_simp [hq2.ne']
        ring

end Papers.arxiv_2412_10667
