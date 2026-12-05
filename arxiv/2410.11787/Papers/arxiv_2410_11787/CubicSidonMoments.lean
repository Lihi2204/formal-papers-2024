module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Non-recurrence and
   divergent $\bf ({p(n)},{q(n)})$-averages for deterministic automorphisms", arXiv:2410.11787,
   https://arxiv.org/abs/2410.11787. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.KoopmanOperator.SpectralMeasure
public import Papers.arxiv_2410_11787.CubicSidonRankOne
public import Papers.arxiv_2410_11787.RankOne

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Riesz-Product Majorant and $L^1$ Moment Bounds for Cubic $B_3$ Sidon Polynomials

Constructs the stage-$k$ trigonometric Riesz-product factors `cubicSidonSpherePoly` and
`cubicSidonTrigPoly` attached to `cubicSidonParams`, introduces the cubic polynomial majorant
`cubicSidonMajorant` via an exact sum-of-squares certificate `cubicSidonMajorant_sq_ge`, expands
`cubicSidonMajorant (‖cubicSidonTrigPoly k θ‖ ^ 2)` as a band-limited Fourier polynomial with
spectral gap `8 * height k`, and proves exponential $L^1$ decay `(127 / 128) ^ (j - m)` for
products across consecutive stages `m ≤ j`.

## Main declarations

- `Papers.«arxiv-2410.11787».cubicSidonSpherePoly`,
  `Papers.«arxiv-2410.11787».cubicSidonTrigPoly`,
  `Papers.«arxiv-2410.11787».cubicSidonSpherePoly_exp`: stage-$k$ normalized column-start
  trigonometric polynomials on $S^1$ and on $\mathbb{R}$.
- `Papers.«arxiv-2410.11787».cubicSidonMajorant`,
  `Papers.«arxiv-2410.11787».cubicSidonMajorant_sq_ge`,
  `Papers.«arxiv-2410.11787».cubicSidon_norm_trigPoly_le`: cubic polynomial majorant satisfying
  $t \le \mathrm{cubicSidonMajorant}(t^2)$ for all $t \in \mathbb{R}$.
- `Papers.«arxiv-2410.11787».cubicSidon_riesz_majorant_integral_eq`,
  `Papers.«arxiv-2410.11787».cubicSidon_riesz_product_integral_le`,
  `Papers.«arxiv-2410.11787».cubicSidon_riesz_sphere_prod_integral_le`: Riesz-product $L^1$
  exponential decay bounds over $(-\pi, \pi]$ for products over stages `Finset.Ico m j`.

## Source correspondence

Formalizes the Riesz-product $L^1$ moment estimate underlying the $\ell^4$ Sidon correlation bound
in Section 4 (`main.tex` line 204, citing Ryzhikov, *Mat. Sb.* 215:7 (2024)) of
`arXiv:2410.11787`.
-/

public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2410_11787

/-! ### 1. Stage Trigonometric Polynomials and Sum-of-Squares Majorant -/

section StagePolynomialsAndMajorant

/-- Continuous stage-`k` normalized column-start polynomial on the unit circle `S¹ ⊆ ℂ`. -/
def cubicSidonSpherePoly (k : ℕ) : C(Metric.sphere (0 : ℂ) 1, ℂ) :=
  ⟨fun z ↦ ((Real.sqrt (cubicSidonParams.r k : ℝ))⁻¹ : ℂ) *
      ∑ c ∈ Finset.range (cubicSidonParams.r k),
        (star (z : ℂ)) ^ (cubicSidonParams.colStart k c), by fun_prop⟩

/-- Function-valued unfolding lemma for `cubicSidonSpherePoly`. -/
theorem cubicSidonSpherePoly_def (k : ℕ) :
    (cubicSidonSpherePoly k : Metric.sphere (0 : ℂ) 1 → ℂ) =
      fun z : Metric.sphere (0 : ℂ) 1 ↦
        ((Real.sqrt (cubicSidonParams.r k : ℝ))⁻¹ : ℂ) *
          ∑ c ∈ Finset.range (cubicSidonParams.r k),
            (star (z : ℂ)) ^ (cubicSidonParams.colStart k c) := by rfl

/-- Evaluation formula for `cubicSidonSpherePoly`. -/
@[simp] theorem cubicSidonSpherePoly_apply (k : ℕ) (z : Metric.sphere (0 : ℂ) 1) :
    cubicSidonSpherePoly k z = ((Real.sqrt (cubicSidonParams.r k : ℝ))⁻¹ : ℂ) *
      ∑ c ∈ Finset.range (cubicSidonParams.r k),
        (star (z : ℂ)) ^ (cubicSidonParams.colStart k c) := by rfl

/-- Stage-`k` normalized column-start trigonometric polynomial evaluated at angle `θ : ℝ`. -/
def cubicSidonTrigPoly (k : ℕ) (θ : ℝ) : ℂ :=
  ((Real.sqrt (cubicSidonParams.r k : ℝ))⁻¹ : ℂ) *
    ∑ c ∈ Finset.range (cubicSidonParams.r k),
      Complex.exp (-Complex.I * (cubicSidonParams.colStart k c : ℂ) * (θ : ℂ))

/-- Function-valued unfolding lemma for `cubicSidonTrigPoly`. -/
theorem cubicSidonTrigPoly_def (k : ℕ) :
    cubicSidonTrigPoly k = fun θ : ℝ ↦
      ((Real.sqrt (cubicSidonParams.r k : ℝ))⁻¹ : ℂ) *
        ∑ c ∈ Finset.range (cubicSidonParams.r k),
          Complex.exp (-Complex.I * (cubicSidonParams.colStart k c : ℂ) * (θ : ℂ)) := by rfl

/-- Evaluation formula for `cubicSidonTrigPoly`. -/
@[simp] theorem cubicSidonTrigPoly_apply (k : ℕ) (θ : ℝ) :
    cubicSidonTrigPoly k θ =
      ((Real.sqrt (cubicSidonParams.r k : ℝ))⁻¹ : ℂ) *
        ∑ c ∈ Finset.range (cubicSidonParams.r k),
          Complex.exp (-Complex.I * (cubicSidonParams.colStart k c : ℂ) * (θ : ℂ)) := by rfl

/-- Evaluating `cubicSidonSpherePoly k` at `exp (I * θ)` recovers `cubicSidonTrigPoly k θ`. -/
theorem cubicSidonSpherePoly_exp (k : ℕ) (θ : ℝ)
    (hz : Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.sphere (0 : ℂ) 1) :
    cubicSidonSpherePoly k ⟨Complex.exp (Complex.I * (θ : ℂ)), hz⟩ = cubicSidonTrigPoly k θ := by
  rw [cubicSidonSpherePoly_apply, cubicSidonTrigPoly_apply]
  congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hconj : star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-Complex.I * (θ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [hconj, ← Complex.exp_nat_mul]; congr 1; ring

/-- Cubic polynomial majorant `u ↦ 3/8 + 25/32 u - 3/16 u^2 + 1/32 u^3`. -/
def cubicSidonMajorant (u : ℝ) : ℝ :=
  3 / 8 + 25 / 32 * u - 3 / 16 * u ^ 2 + 1 / 32 * u ^ 3

/-- Function-valued unfolding lemma for `cubicSidonMajorant`. -/
theorem cubicSidonMajorant_def :
    cubicSidonMajorant = fun u ↦ 3 / 8 + 25 / 32 * u - 3 / 16 * u ^ 2 + 1 / 32 * u ^ 3 := by rfl

/-- Evaluation formula for `cubicSidonMajorant`. -/
@[simp] theorem cubicSidonMajorant_apply (u : ℝ) :
    cubicSidonMajorant u = 3 / 8 + 25 / 32 * u - 3 / 16 * u ^ 2 + 1 / 32 * u ^ 3 := by rfl

/-- Exact sum-of-squares inequality `t ≤ cubicSidonMajorant (t ^ 2)` for all `t : ℝ`. -/
theorem cubicSidonMajorant_sq_ge (t : ℝ) : t ≤ cubicSidonMajorant (t ^ 2) := by
  rw [cubicSidonMajorant_apply]
  have h : 64 * (3 / 8 + 25 / 32 * t ^ 2 - 3 / 16 * (t ^ 2) ^ 2 + 1 / 32 * (t ^ 2) ^ 3 - t) =
      (t ^ 3 - t ^ 2 - t + 1) ^ 2 + (t ^ 3 + t ^ 2 - 6 * t + 4) ^ 2 + 7 * (t - 1) ^ 2 := by ring
  linarith [sq_nonneg (t ^ 3 - t ^ 2 - t + 1), sq_nonneg (t ^ 3 + t ^ 2 - 6 * t + 4),
    sq_nonneg (t - 1)]

/-- Pointwise norm majorization and nonnegativity for `cubicSidonTrigPoly`. -/
theorem cubicSidon_norm_trigPoly_le (k : ℕ) (θ : ℝ) :
    ‖cubicSidonTrigPoly k θ‖ ≤ cubicSidonMajorant (‖cubicSidonTrigPoly k θ‖ ^ 2) ∧
      0 ≤ cubicSidonMajorant (‖cubicSidonTrigPoly k θ‖ ^ 2) :=
  ⟨cubicSidonMajorant_sq_ge _, (norm_nonneg _).trans (cubicSidonMajorant_sq_ge _)⟩

end StagePolynomialsAndMajorant

/-! ### 2. Band-Limited Trigonometric Polynomials and Convolution -/

section BandLimitedTrig

private def evalTrig (B : ℕ) (w : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(B : ℤ)) B, w k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))

private lemma intervalIntegral_exp_I_mul_int (n : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hn
  · subst hn; simp [intervalIntegral.integral_const, Complex.real_smul]; ring
  · have hint := integral_exp_mul_complex (a := -Real.pi) (b := Real.pi)
      (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn))
    have hexp : Complex.exp (Complex.I * (n : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (n : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      rw [show Complex.I * (n : ℂ) * (Real.pi : ℂ) = Complex.I * (n : ℂ) * ((-Real.pi : ℝ) : ℂ) +
          (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hint, hexp, sub_self, zero_div]

private lemma intervalIntegral_evalTrig (B : ℕ) (w : ℤ → ℂ) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, evalTrig B w θ = w 0 := by
  simp_rw [evalTrig]
  rw [intervalIntegral.integral_finsetSum
    fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
  have hterm : ∀ k ∈ Finset.Icc (-(B : ℤ)) B,
      ∫ θ in (-Real.pi)..Real.pi, w k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
        if k = 0 then w 0 * (2 * Real.pi : ℂ) else 0 := fun k _ ↦ by
    rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_I_mul_int]
    split_ifs with hk
    · subst hk; ring
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(B : ℤ)) B := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, mul_left_comm, inv_mul_cancel₀ h2pi, mul_one]

private def trigConv (B₁ B₂ : ℕ) (w₁ w₂ : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(B₁ : ℤ)) B₁, if |n - k| ≤ (B₂ : ℤ) then w₁ k * w₂ (n - k) else 0

private lemma evalTrig_mul (B₁ B₂ : ℕ) (w₁ w₂ : ℤ → ℂ) (θ : ℝ) :
    evalTrig B₁ w₁ θ * evalTrig B₂ w₂ θ = evalTrig (B₁ + B₂) (trigConv B₁ B₂ w₁ w₂) θ := by
  rw [evalTrig, evalTrig, evalTrig, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  conv_rhs =>
    simp only [trigConv, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]; tactic => simp_rw [← Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  refine Finset.sum_bij (fun l _ ↦ k + l) ?_ (fun _ _ _ _ h ↦ add_left_cancel h) ?_ ?_
  · intro l hl; rw [Finset.mem_Icc] at hl
    rw [Finset.mem_filter, Finset.mem_Icc, add_sub_cancel_left]
    exact ⟨⟨by omega, by omega⟩, abs_le.mpr hl⟩
  · intro n hn; rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact ⟨n - k, Finset.mem_Icc.mpr (abs_le.mp hn.2), by omega⟩
  · intro l _; rw [show k + l - k = l by omega, mul_mul_mul_comm]
    congr 1; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma trigConv_zero_of_gap {B₁ B₂ G : ℕ} (w₁ w₂ : ℤ → ℂ) (hBG : B₁ < G)
    (hgap : ∀ m : ℤ, 0 < |m| → |m| < (G : ℤ) → w₂ m = 0) :
    trigConv B₁ B₂ w₁ w₂ 0 = w₁ 0 * w₂ 0 := by
  rw [trigConv, Finset.sum_eq_single (0 : ℤ)]
  · simp only [sub_zero, abs_zero, Nat.cast_nonneg, ↓reduceIte]
  · intro k hk hkne; rw [Finset.mem_Icc] at hk
    rw [hgap (0 - k) (abs_pos.mpr (by omega)) (abs_lt.mpr ⟨by omega, by omega⟩)]; simp
  · exact fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h

private lemma trigConv_eq_zero_of_gt (B₁ B₂ : ℕ) (w₁ w₂ : ℤ → ℂ) {n : ℤ}
    (hn : ((B₁ + B₂ : ℕ) : ℤ) < |n|) : trigConv B₁ B₂ w₁ w₂ n = 0 := by
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk; rw [ite_eq_right_iff]; intro hle
  have hnk := abs_le.mp hle; rw [lt_abs] at hn; rcases hn with h | h <;> omega

private lemma evalTrig_mono {B B' : ℕ} (hBB' : B ≤ B') (w : ℤ → ℂ)
    (hw : ∀ n : ℤ, (B : ℤ) < |n| → w n = 0) (θ : ℝ) : evalTrig B w θ = evalTrig B' w θ := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun n hn hnin ↦ ?_
  rw [Finset.mem_Icc] at hn hnin; rw [hw n (lt_abs.mpr (by omega)), zero_mul]

private lemma evalTrig_add (B : ℕ) (w₁ w₂ : ℤ → ℂ) (θ : ℝ) :
    evalTrig B (fun n ↦ w₁ n + w₂ n) θ = evalTrig B w₁ θ + evalTrig B w₂ θ := by
  simp only [evalTrig, add_mul, Finset.sum_add_distrib]

private lemma evalTrig_smul (B : ℕ) (c : ℂ) (w : ℤ → ℂ) (θ : ℝ) :
    evalTrig B (fun n ↦ c * w n) θ = c * evalTrig B w θ := by
  simp only [evalTrig, mul_assoc, ← Finset.mul_sum]

private lemma evalTrig_single_zero (B : ℕ) (c : ℂ) (θ : ℝ) :
    evalTrig B (fun n ↦ if n = 0 then c else 0) θ = c := by
  rw [evalTrig, Finset.sum_eq_single (0 : ℤ)] <;> simp +contextual [Finset.mem_Icc]

private lemma sum_exp_eq_evalTrig {F : Type*} [Fintype F] (B : ℕ) (f : F → ℤ)
    (hf : ∀ x : F, |f x| ≤ (B : ℤ)) (θ : ℝ) :
    ∑ x : F, Complex.exp (Complex.I * (f x : ℂ) * (θ : ℂ)) =
      evalTrig B (fun m ↦ ((Finset.univ.filter fun x : F ↦ f x = m).card : ℂ)) θ := by
  rw [evalTrig, ← Finset.sum_fiberwise_of_maps_to
    (fun x _ ↦ Finset.mem_Icc.mpr (abs_le.mp (hf x)))
    (fun x ↦ Complex.exp (Complex.I * (f x : ℂ) * (θ : ℂ)))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const,
    nsmul_eq_mul]

end BandLimitedTrig

/-! ### 3. Stage-`k` Fourier Expansion, Spectral Gap, and Zero-Mode Bound -/

section StageMajorantFourier

private def countDiff1 (k : ℕ) (m : ℤ) : ℕ :=
  (Finset.univ.filter fun x : Fin (cubicSidonParams.r k) × Fin (cubicSidonParams.r k) ↦
    (cubicSidonParams.colStart k x.2.1 : ℤ) - cubicSidonParams.colStart k x.1.1 = m).card

private def countDiff2 (k : ℕ) (m : ℤ) : ℕ :=
  (Finset.univ.filter fun x : (Fin (cubicSidonParams.r k) × Fin (cubicSidonParams.r k)) ×
      (Fin (cubicSidonParams.r k) × Fin (cubicSidonParams.r k)) ↦
    (cubicSidonParams.colStart k x.2.1.1 : ℤ) + cubicSidonParams.colStart k x.2.2.1 -
      (cubicSidonParams.colStart k x.1.1.1 + cubicSidonParams.colStart k x.1.2.1) = m).card

private def countDiff3 (k : ℕ) (m : ℤ) : ℕ :=
  (Finset.univ.filter fun x : (Fin 3 → Fin (cubicSidonParams.r k)) ×
      (Fin 3 → Fin (cubicSidonParams.r k)) ↦
    (∑ i, (cubicSidonParams.colStart k (x.2 i).1 : ℤ)) -
      (∑ i, (cubicSidonParams.colStart k (x.1 i).1 : ℤ)) = m).card

private def stageMajorantCoeff (k : ℕ) (m : ℤ) : ℂ :=
  let r : ℂ := cubicSidonParams.r k
  (if m = 0 then (3 / 8 : ℂ) else 0) +
    (25 / 32 : ℂ) * r⁻¹ * (countDiff1 k m : ℂ) +
    -(3 / 16 : ℂ) * (r ^ 2)⁻¹ * (countDiff2 k m : ℂ) +
    (1 / 32 : ℂ) * (r ^ 3)⁻¹ * (countDiff3 k m : ℂ)

private lemma sum_exp_mul_sum_exp {A₁ A₂ : Type*} [Fintype A₁] [Fintype A₂]
    (f₁ : A₁ → ℤ) (f₂ : A₂ → ℤ) (θ : ℝ) :
    (∑ a₁ : A₁, Complex.exp (-Complex.I * (f₁ a₁ : ℂ) * (θ : ℂ))) *
      (∑ a₂ : A₂, Complex.exp (Complex.I * (f₂ a₂ : ℂ) * (θ : ℂ))) =
      ∑ x : A₁ × A₂, Complex.exp (Complex.I * ((f₂ x.2 - f₁ x.1 : ℤ) : ℂ) * (θ : ℂ)) := by
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; symm; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma sum_exp_sq {A : Type*} [Fintype A] (σ : ℂ) (f : A → ℤ) (θ : ℝ) :
    (∑ a : A, Complex.exp (σ * (f a : ℂ) * (θ : ℂ))) ^ 2 =
      ∑ p : A × A, Complex.exp (σ * ((f p.1 + f p.2 : ℤ) : ℂ) * (θ : ℂ)) := by
  rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; symm; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma sum_exp_cube {A : Type*} [Fintype A] (σ : ℂ) (f : A → ℤ) (θ : ℝ) :
    (∑ a : A, Complex.exp (σ * (f a : ℂ) * (θ : ℂ))) ^ 3 =
      ∑ c : Fin 3 → A, Complex.exp (σ * ((∑ i : Fin 3, f (c i) : ℤ) : ℂ) * (θ : ℂ)) := by
  have h3 : (∑ a : A, Complex.exp (σ * (f a : ℂ) * (θ : ℂ))) ^ 3 =
      ∏ _ : Fin 3, ∑ a : A, Complex.exp (σ * (f a : ℂ) * (θ : ℂ)) := by
    rw [Finset.prod_const, Finset.card_fin]
  rw [h3, Fintype.prod_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by
    rw [← Complex.exp_sum]; congr 1; push_cast; simp [Finset.mul_sum, Finset.sum_mul, mul_assoc]

private lemma cubicSidonTrigPoly_norm_sq_eq (k : ℕ) (θ : ℝ) :
    ((‖cubicSidonTrigPoly k θ‖ ^ 2 : ℝ) : ℂ) =
      (cubicSidonParams.r k : ℂ)⁻¹ *
        ((∑ c : Fin (cubicSidonParams.r k),
          Complex.exp (-Complex.I * (cubicSidonParams.colStart k c.1 : ℂ) * (θ : ℂ))) *
        (∑ c : Fin (cubicSidonParams.r k),
          Complex.exp (Complex.I * (cubicSidonParams.colStart k c.1 : ℂ) * (θ : ℂ)))) := by
  let r := cubicSidonParams.r k
  let S : ℂ := ∑ c : Fin r,
    Complex.exp (-Complex.I * (cubicSidonParams.colStart k c.1 : ℂ) * (θ : ℂ))
  have hpoly : cubicSidonTrigPoly k θ = ((Real.sqrt (r : ℝ))⁻¹ : ℂ) * S := by
    rw [cubicSidonTrigPoly_apply]; congr 1; exact (Fin.sum_univ_eq_sum_range _ r).symm
  have hstar : star S = ∑ c : Fin r,
      Complex.exp (Complex.I * (cubicSidonParams.colStart k c.1 : ℂ) * (θ : ℂ)) := by
    rw [star_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_I, neg_neg, map_natCast, Complex.conj_ofReal]
  have hsqrt : ((Real.sqrt (r : ℝ))⁻¹ : ℂ) * star ((Real.sqrt (r : ℝ))⁻¹ : ℂ) = (r : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg r),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  calc
    ((‖cubicSidonTrigPoly k θ‖ ^ 2 : ℝ) : ℂ)
        = cubicSidonTrigPoly k θ * star (cubicSidonTrigPoly k θ) := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
    _ = (((Real.sqrt (r : ℝ))⁻¹ : ℂ) * star ((Real.sqrt (r : ℝ))⁻¹ : ℂ)) * (S * star S) := by
          rw [hpoly, star_mul]; ring
    _ = _ := by rw [hsqrt, hstar]

private lemma evalTrig_stageMajorantCoeff (k : ℕ) (θ : ℝ) :
    evalTrig (3 * cubicSidonParams.height (k + 1)) (stageMajorantCoeff k) θ =
      (cubicSidonMajorant (‖cubicSidonTrigPoly k θ‖ ^ 2) : ℂ) := by
  let r := cubicSidonParams.r k
  let B := 3 * cubicSidonParams.height (k + 1)
  let αZ : Fin r → ℤ := fun c ↦ (cubicSidonParams.colStart k c.1 : ℤ)
  let S : ℂ := ∑ c : Fin r, Complex.exp (-Complex.I * (αZ c : ℂ) * (θ : ℂ))
  let T : ℂ := ∑ c : Fin r, Complex.exp (Complex.I * (αZ c : ℂ) * (θ : ℂ))
  change evalTrig B (stageMajorantCoeff k) θ = _
  have hB : (B : ℤ) = 3 * (cubicSidonParams.height (k + 1) : ℤ) := by dsimp only [B]; push_cast; rfl
  have hα : ∀ c : Fin r, 0 ≤ αZ c ∧ αZ c ≤ (cubicSidonParams.height (k + 1) : ℤ) := fun c ↦
    ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (cubicSidonParams_colStart_lt_height k c.2).le⟩
  have hST1 : S * T = evalTrig B (fun m ↦ (countDiff1 k m : ℂ)) θ := by
    simp only [countDiff1]; rw [show S * T = _ from sum_exp_mul_sum_exp αZ αZ θ]
    refine sum_exp_eq_evalTrig B _ (fun x ↦ ?_) θ
    rw [hB, abs_le]; constructor <;> linarith [(hα x.1).1, (hα x.1).2, (hα x.2).1, (hα x.2).2]
  have hST2 : S ^ 2 * T ^ 2 = evalTrig B (fun m ↦ (countDiff2 k m : ℂ)) θ := by
    simp only [countDiff2]
    have heq : S ^ 2 * T ^ 2 = ∑ x : (Fin r × Fin r) × (Fin r × Fin r), Complex.exp
        (Complex.I * (((αZ x.2.1 + αZ x.2.2) - (αZ x.1.1 + αZ x.1.2) : ℤ) : ℂ) * (θ : ℂ)) := by
      dsimp only [S, T]; rw [sum_exp_sq (-Complex.I) αZ θ, sum_exp_sq Complex.I αZ θ,
        sum_exp_mul_sum_exp (fun p : Fin r × Fin r ↦ αZ p.1 + αZ p.2)
          (fun q : Fin r × Fin r ↦ αZ q.1 + αZ q.2) θ]
    rw [heq]; refine sum_exp_eq_evalTrig B _ (fun x ↦ ?_) θ
    rw [hB, abs_le]; constructor <;> linarith [(hα x.1.1).1, (hα x.1.1).2, (hα x.1.2).1,
      (hα x.1.2).2, (hα x.2.1).1, (hα x.2.1).2, (hα x.2.2).1, (hα x.2.2).2]
  have hST3 : S ^ 3 * T ^ 3 = evalTrig B (fun m ↦ (countDiff3 k m : ℂ)) θ := by
    simp only [countDiff3]
    have heq : S ^ 3 * T ^ 3 = ∑ x : (Fin 3 → Fin r) × (Fin 3 → Fin r), Complex.exp
        (Complex.I * (((∑ i, αZ (x.2 i)) - (∑ i, αZ (x.1 i)) : ℤ) : ℂ) * (θ : ℂ)) := by
      dsimp only [S, T]; rw [sum_exp_cube (-Complex.I) αZ θ, sum_exp_cube Complex.I αZ θ,
        sum_exp_mul_sum_exp (fun c : Fin 3 → Fin r ↦ ∑ i, αZ (c i))
          (fun d : Fin 3 → Fin r ↦ ∑ i, αZ (d i)) θ]
    rw [heq]; refine sum_exp_eq_evalTrig B _ (fun x ↦ ?_) θ
    rw [Fin.sum_univ_three, Fin.sum_univ_three, hB, abs_le]
    constructor <;> linarith [(hα (x.1 0)).1, (hα (x.1 0)).2, (hα (x.1 1)).1, (hα (x.1 1)).2,
      (hα (x.1 2)).1, (hα (x.1 2)).2, (hα (x.2 0)).1, (hα (x.2 0)).2,
      (hα (x.2 1)).1, (hα (x.2 1)).2, (hα (x.2 2)).1, (hα (x.2 2)).2]
  have hfun : stageMajorantCoeff k = fun m ↦
      ((if m = 0 then (3 / 8 : ℂ) else 0) + (25 / 32 : ℂ) * (r : ℂ)⁻¹ * (countDiff1 k m : ℂ) +
        -(3 / 16 : ℂ) * ((r : ℂ) ^ 2)⁻¹ * (countDiff2 k m : ℂ)) +
        (1 / 32 : ℂ) * ((r : ℂ) ^ 3)⁻¹ * (countDiff3 k m : ℂ) := funext fun m ↦ by
    rw [stageMajorantCoeff]
  have hnorm : ((‖cubicSidonTrigPoly k θ‖ ^ 2 : ℝ) : ℂ) = (r : ℂ)⁻¹ * (S * T) := by
    rw [cubicSidonTrigPoly_norm_sq_eq]; simp only [r, S, T, αZ, Int.cast_natCast]
  rw [hfun, evalTrig_add, evalTrig_add, evalTrig_add, evalTrig_single_zero, evalTrig_smul,
    evalTrig_smul, evalTrig_smul, ← hST1, ← hST2, ← hST3, cubicSidonMajorant_apply]
  push_cast; rw [← Complex.ofReal_pow, hnorm]; ring

private lemma cubic_colStart_triple_sep_ge (k : ℕ) {c₁ c₂ c₃ d₁ d₂ d₃ : ℕ}
    (hc₁ : c₁ < cubicSidonParams.r k) (hc₂ : c₂ < cubicSidonParams.r k)
    (hc₃ : c₃ < cubicSidonParams.r k) (hd₁ : d₁ < cubicSidonParams.r k)
    (hd₂ : d₂ < cubicSidonParams.r k) (hd₃ : d₃ < cubicSidonParams.r k)
    {m : ℤ} (hm : 0 < |m|)
    (heq : (cubicSidonParams.colStart k c₁ + cubicSidonParams.colStart k c₂ +
        cubicSidonParams.colStart k c₃ : ℤ) -
      (cubicSidonParams.colStart k d₁ + cubicSidonParams.colStart k d₂ +
        cubicSidonParams.colStart k d₃ : ℤ) = m) :
    8 * (cubicSidonParams.height k : ℤ) ≤ |m| := by
  refine heq ▸ cubic_colDiff3_sep k hc₁ hc₂ hc₃ hd₁ hd₂ hd₃ fun hms ↦ ?_
  have hsum := congr_arg (fun s : Multiset ℕ ↦ (s.map (cubicSidonParams.colStart k)).sum) hms
  simp only [Multiset.map_coe, List.map_cons, List.map_nil, Multiset.sum_coe, List.sum_cons,
    List.sum_nil, add_zero] at hsum
  exact absurd (by omega : m = 0) (abs_pos.mp hm)

private lemma stageMajorantCoeff_eq_zero_of_gap (k : ℕ) {m : ℤ} (hm0 : 0 < |m|)
    (hm8 : |m| < 8 * (cubicSidonParams.height k : ℤ)) : stageMajorantCoeff k m = 0 := by
  have hr0 : 0 < cubicSidonParams.r k := lt_of_lt_of_le (by decide) (cubicSidonParams.hr k)
  have h00 : cubicSidonParams.colStart k 0 = 0 := cubicSidonParams.colStart_zero k
  have hp0 : (if m = 0 then (3 / 8 : ℂ) else 0) = 0 := by simp [abs_pos.mp hm0]
  have hf1 : countDiff1 k m = 0 := by
    rw [countDiff1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro x _ heq
    linarith [cubic_colStart_triple_sep_ge k x.2.2 hr0 hr0 x.1.2 hr0 hr0 hm0
      (by rw [h00]; simp only [Nat.cast_zero, add_zero]; exact heq)]
  have hf2 : countDiff2 k m = 0 := by
    rw [countDiff2, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro x _ heq
    linarith [cubic_colStart_triple_sep_ge k x.2.1.2 x.2.2.2 hr0 x.1.1.2 x.1.2.2 hr0 hm0
      (by rw [h00]; simp only [Nat.cast_zero, add_zero]; exact heq)]
  have hf3 : countDiff3 k m = 0 := by
    rw [countDiff3, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro x _ heq
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at heq
    linarith [cubic_colStart_triple_sep_ge k (x.2 0).2 (x.2 1).2 (x.2 2).2
      (x.1 0).2 (x.1 1).2 (x.1 2).2 hm0 heq]
  rw [stageMajorantCoeff, hp0, hf1, hf2, hf3]; simp

private lemma multiset_pair_cases {α : Type*} {a₁ a₂ b₁ b₂ : α}
    (h : a₁ ::ₘ ({a₂} : Multiset α) = b₁ ::ₘ ({b₂} : Multiset α)) :
    (b₁ = a₁ ∧ b₂ = a₂) ∨ (b₁ = a₂ ∧ b₂ = a₁) := by
  rcases Multiset.mem_cons.mp (h ▸ Multiset.mem_cons_self b₁ {b₂}) with rfl | h2
  · exact Or.inl ⟨rfl, (Multiset.singleton_inj.mp ((Multiset.cons_inj_right b₁).mp h)).symm⟩
  · have hb : b₁ = a₂ := Multiset.mem_singleton.mp h2; subst hb
    rw [show a₁ ::ₘ ({b₁} : Multiset α) = b₁ ::ₘ ({a₁} : Multiset α) from
      Multiset.cons_swap a₁ b₁ 0] at h
    exact Or.inr ⟨rfl, (Multiset.singleton_inj.mp ((Multiset.cons_inj_right b₁).mp h)).symm⟩

private lemma multiset_triple_perm {α : Type*} (a b : Fin 3 → α)
    (h : Multiset.ofList [a 0, a 1, a 2] = Multiset.ofList [b 0, b 1, b 2]) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, b i = a (σ i) := by
  have hc : a 0 ::ₘ a 1 ::ₘ ({a 2} : Multiset α) = b 0 ::ₘ b 1 ::ₘ ({b 2} : Multiset α) := h
  rcases Multiset.mem_cons.mp (hc ▸ Multiset.mem_cons_self (b 0) (b 1 ::ₘ {b 2})) with h0 | h12
  · rw [← h0] at hc
    rcases multiset_pair_cases ((Multiset.cons_inj_right (b 0)).mp hc) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨1, fun i ↦ by fin_cases i <;> simp [h0, h1, h2]⟩
    · exact ⟨Equiv.swap 1 2, fun i ↦ by fin_cases i <;> simp [h0, h1, h2, Equiv.swap_apply_def]⟩
  · rcases Multiset.mem_cons.mp h12 with h1 | h2
    · rw [Multiset.cons_swap (a 0) (a 1) {a 2}, ← h1] at hc
      rcases multiset_pair_cases ((Multiset.cons_inj_right (b 0)).mp hc) with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact ⟨Equiv.swap 0 1, fun i ↦ by fin_cases i <;> simp [h1, h3, h4, Equiv.swap_apply_def]⟩
      · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, fun i ↦ by
          fin_cases i <;> simp [h1, h3, h4, Equiv.Perm.mul_apply, Equiv.swap_apply_def]⟩
    · have h2eq : b 0 = a 2 := Multiset.mem_singleton.mp h2
      rw [show a 1 ::ₘ ({a 2} : Multiset α) = a 2 ::ₘ ({a 1} : Multiset α) from
          Multiset.cons_swap (a 1) (a 2) 0,
        Multiset.cons_swap (a 0) (a 2) {a 1}, ← h2eq] at hc
      rcases multiset_pair_cases ((Multiset.cons_inj_right (b 0)).mp hc) with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, fun i ↦ by
          fin_cases i <;> simp [h2eq, h3, h4, Equiv.Perm.mul_apply, Equiv.swap_apply_def]⟩
      · exact ⟨Equiv.swap 0 2, fun i ↦ by
          fin_cases i <;> simp [h2eq, h3, h4, Equiv.swap_apply_def]⟩

private lemma stageMajorantCoeff_zero_real_le (k : ℕ) :
    stageMajorantCoeff k 0 = ((stageMajorantCoeff k 0).re : ℂ) ∧
      0 ≤ (stageMajorantCoeff k 0).re ∧ (stageMajorantCoeff k 0).re ≤ 127 / 128 := by
  let r := cubicSidonParams.r k
  have hcoe : stageMajorantCoeff k 0 =
      ((3 / 8 + 25 / 32 * (r : ℝ)⁻¹ * (countDiff1 k 0 : ℝ) -
        3 / 16 * ((r : ℝ) ^ 2)⁻¹ * (countDiff2 k 0 : ℝ) +
        1 / 32 * ((r : ℝ) ^ 3)⁻¹ * (countDiff3 k 0 : ℝ) : ℝ) : ℂ) := by
    rw [stageMajorantCoeff]; simp only [↓reduceIte]; push_cast; ring
  have hreal : stageMajorantCoeff k 0 = ((stageMajorantCoeff k 0).re : ℂ) := by
    rw [hcoe, Complex.ofReal_re]
  have hre_nonneg : 0 ≤ (stageMajorantCoeff k 0).re := by
    have h1 := intervalIntegral_evalTrig (3 * cubicSidonParams.height (k + 1))
      (stageMajorantCoeff k)
    simp_rw [evalTrig_stageMajorantCoeff, intervalIntegral.integral_ofReal] at h1
    have h1r : (((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        cubicSidonMajorant (‖cubicSidonTrigPoly k θ‖ ^ 2) : ℝ) : ℂ) = stageMajorantCoeff k 0 := by
      push_cast; exact h1
    rw [← h1r, Complex.ofReal_re]
    exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (intervalIntegral.integral_nonneg (neg_le_self Real.pi_pos.le)
        fun θ _ ↦ (cubicSidon_norm_trigPoly_le k θ).2)
  have hr_ge : 8 ≤ r := by
    have := Nat.one_le_two_pow (n := k); have := cubicSidonParams.height_pos k
    change 8 ≤ cubicSidonParams.r k; rw [cubicSidonParams_r_eq k]; nlinarith
  have hN1 : countDiff1 k 0 = r := by
    have hm := colStartNat_mono_of_pos (cubicSidonParams.height_pos k) (cubicSidonParams.r k)
      (cubicSidonParams.s k)
    rw [countDiff1, ← Fintype.card_fin r]
    refine Finset.card_bij (fun x _ ↦ x.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ h₁ x₂ h₂ ha ↦ ?_) (fun a _ ↦ ⟨(a, a), by simp, rfl⟩)
    have h₁' := (Finset.mem_filter.mp h₁).2; have h₂' := (Finset.mem_filter.mp h₂).2
    have hb₁ : x₁.2 = x₁.1 := Fin.ext (hm.injective (by
      omega : cubicSidonParams.colStart k x₁.2.1 = cubicSidonParams.colStart k x₁.1.1))
    have hb₂ : x₂.2 = x₂.1 := Fin.ext (hm.injective (by
      omega : cubicSidonParams.colStart k x₂.2.1 = cubicSidonParams.colStart k x₂.1.1))
    exact Prod.ext ha (by rw [hb₁, hb₂, ha])
  have hN2 : 2 * r ^ 2 - r ≤ countDiff2 k 0 := by
    let S₂ := Finset.univ.filter fun x : (Fin r × Fin r) × (Fin r × Fin r) ↦
      (cubicSidonParams.colStart k x.2.1.1 : ℤ) + cubicSidonParams.colStart k x.2.2.1 -
        (cubicSidonParams.colStart k x.1.1.1 + cubicSidonParams.colStart k x.1.2.1) = 0
    let A := (Finset.univ : Finset (Fin r × Fin r)).image fun p ↦ (p, p)
    let B := (Finset.univ : Finset (Fin r)).offDiag.image fun p ↦ (p, (p.2, p.1))
    have hA_sub : A ⊆ S₂ := fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩; simp [S₂]
    have hB_sub : B ⊆ S₂ := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]; ring
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
      rcases Finset.mem_image.mp hxA with ⟨p, _, rfl⟩
      rcases Finset.mem_image.mp hxB with ⟨q, hq, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, h2⟩
      exact (Finset.mem_offDiag.mp hq).2.2 (Prod.mk.inj h2).1.symm
    have hA_card : A.card = r ^ 2 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
    have hB_card : B.card = r ^ 2 - r := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
        Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, sq]
    have hle := Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
    rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card] at hle
    rw [countDiff2]; change _ ≤ S₂.card; omega
  have hN3 : countDiff3 k 0 ≤ 6 * r ^ 3 := by
    let S₃ := Finset.univ.filter fun x : (Fin 3 → Fin r) × (Fin 3 → Fin r) ↦
      (∑ i, (cubicSidonParams.colStart k (x.2 i).1 : ℤ)) -
        (∑ i, (cubicSidonParams.colStart k (x.1 i).1 : ℤ)) = 0
    let img := Finset.univ.image
      fun p : (Fin 3 → Fin r) × Equiv.Perm (Fin 3) ↦ (p.1, fun i ↦ p.1 (p.2 i))
    have hsub : S₃ ⊆ img := fun ⟨c, d⟩ hcd ↦ by
      have hsum_eq := (Finset.mem_filter.mp hcd).2
      have hms : Multiset.ofList [(c 0).1, (c 1).1, (c 2).1] =
          Multiset.ofList [(d 0).1, (d 1).1, (d 2).1] := by
        by_contra hne
        have hsep := cubic_colDiff3_sep k (c 0).2 (c 1).2 (c 2).2 (d 0).2 (d 1).2 (d 2).2 hne
        rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum_eq
        have hzero : (cubicSidonParams.colStart k (c 0).1 +
            cubicSidonParams.colStart k (c 1).1 + cubicSidonParams.colStart k (c 2).1 : ℤ) -
            (cubicSidonParams.colStart k (d 0).1 + cubicSidonParams.colStart k (d 1).1 +
              cubicSidonParams.colStart k (d 2).1 : ℤ) = 0 := by linarith
        rw [hzero, abs_zero] at hsep; have hh := cubicSidonParams.height_pos k; omega
      obtain ⟨σ, hσ⟩ := multiset_triple_perm (fun i ↦ (c i).1) (fun i ↦ (d i).1) hms
      exact Finset.mem_image.mpr ⟨(c, σ), Finset.mem_univ _,
        Prod.ext rfl (funext fun i ↦ Fin.ext (hσ i).symm)⟩
    have hcard_le := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_perm, Fintype.card_fin] at hcard_le
    norm_num at hcard_le; rw [countDiff3]; change S₃.card ≤ _; linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hN1r : (countDiff1 k 0 : ℝ) / (r : ℝ) = 1 := by rw [hN1, div_self hr_pos.ne']
  have hN2r : 15 / 8 ≤ (countDiff2 k 0 : ℝ) / (r : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h2 : 2 * (r : ℝ) ^ 2 ≤ (countDiff2 k 0 : ℝ) + (r : ℝ) := by
      exact_mod_cast (by omega : 2 * r ^ 2 ≤ countDiff2 k 0 + r)
    have h8r : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
    nlinarith
  have hN3r : (countDiff3 k 0 : ℝ) / (r : ℝ) ^ 3 ≤ 6 := by
    rw [div_le_iff₀ (by positivity)]; exact_mod_cast hN3
  have hre_eq : (stageMajorantCoeff k 0).re = 3 / 8 + 25 / 32 * ((countDiff1 k 0 : ℝ) / (r : ℝ)) -
      3 / 16 * ((countDiff2 k 0 : ℝ) / (r : ℝ) ^ 2) +
      1 / 32 * ((countDiff3 k 0 : ℝ) / (r : ℝ) ^ 3) := by rw [hcoe, Complex.ofReal_re]; ring
  refine ⟨hreal, hre_nonneg, ?_⟩; rw [hre_eq, hN1r]; linarith

end StageMajorantFourier

/-! ### 4. Main Riesz-Product $L^1$ Exponential Decay Bounds -/

section MainRieszProductBounds

/-- Exact Riesz-product $L^1$ bound for the majorant product over stages `Finset.Ico m j`. -/
theorem cubicSidon_riesz_majorant_integral_eq (m j : ℕ) (hmj : m ≤ j) :
    (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
      ∏ k ∈ Finset.Ico m j, cubicSidonMajorant (‖cubicSidonTrigPoly k θ‖ ^ 2) ≤
        (127 / 128 : ℝ) ^ (j - m) := by
  have hrep : ∀ j', m ≤ j' → ∃ w : ℤ → ℂ,
      (∀ θ : ℝ, ((∏ k ∈ Finset.Ico m j',
          cubicSidonMajorant (‖cubicSidonTrigPoly k θ‖ ^ 2) : ℝ) : ℂ) =
        evalTrig (4 * cubicSidonParams.height j') w θ) ∧
      w 0 = ((w 0).re : ℂ) ∧ 0 ≤ (w 0).re ∧ (w 0).re ≤ (127 / 128 : ℝ) ^ (j' - m) := by
    intro j' hj'
    induction j', hj' using Nat.le_induction with
    | base =>
      refine ⟨fun n ↦ if n = 0 then (1 : ℂ) else 0, fun θ ↦ ?_, by simp, by norm_num, by simp⟩
      rw [Finset.Ico_self, Finset.prod_empty, Complex.ofReal_one, evalTrig_single_zero]
    | succ j' hmj' ih =>
      obtain ⟨w, hw_eq, hw0_real, hw0_nn, hw0_le⟩ := ih
      let w' := trigConv (4 * cubicSidonParams.height j') (3 * cubicSidonParams.height (j' + 1))
        w (stageMajorantCoeff j')
      have hw'0 : w' 0 = w 0 * stageMajorantCoeff j' 0 :=
        trigConv_zero_of_gap (G := 8 * cubicSidonParams.height j') w (stageMajorantCoeff j')
          (by have := cubicSidonParams.height_pos j'; omega)
          (fun n hn0 hn8 ↦ stageMajorantCoeff_eq_zero_of_gap j' hn0 (by exact_mod_cast hn8))
      obtain ⟨hc0_real, hc0_nn, hc0_le⟩ := stageMajorantCoeff_zero_real_le j'
      have hw'0_re : w' 0 = (((w 0).re * (stageMajorantCoeff j' 0).re : ℝ) : ℂ) := by
        conv_lhs => rw [hw'0, hw0_real, hc0_real, ← Complex.ofReal_mul]
      refine ⟨w', fun θ ↦ ?_, by rw [hw'0_re, Complex.ofReal_re],
        by rw [hw'0_re, Complex.ofReal_re]; exact mul_nonneg hw0_nn hc0_nn, ?_⟩
      · rw [Finset.prod_Ico_succ_top hmj', Complex.ofReal_mul, hw_eq θ,
          ← evalTrig_stageMajorantCoeff j' θ, evalTrig_mul]
        refine evalTrig_mono ?_ w' (fun n hn ↦ trigConv_eq_zero_of_gt _ _ _ _ hn) θ
        have h8 := cubicSidonParams_eight_mul_height_le j'; omega
      · rw [hw'0_re, Complex.ofReal_re, show j' + 1 - m = (j' - m) + 1 by omega, pow_succ]
        exact mul_le_mul hw0_le hc0_le hc0_nn (by positivity)
  obtain ⟨w, hw_eq, hw0_real, _, hw0_le⟩ := hrep j hmj
  have hint_c : (((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
      ∏ k ∈ Finset.Ico m j, cubicSidonMajorant (‖cubicSidonTrigPoly k θ‖ ^ 2) : ℝ) : ℂ) =
      ((w 0).re : ℂ) := by
    push_cast; rw [← intervalIntegral.integral_ofReal]; simp_rw [hw_eq]
    rw [intervalIntegral_evalTrig]; exact hw0_real
  exact (Complex.ofReal_inj.mp hint_c).symm ▸ hw0_le

private lemma continuous_cubicSidonTrigPoly (k : ℕ) : Continuous (cubicSidonTrigPoly k) := by
  change Continuous fun θ : ℝ ↦ cubicSidonTrigPoly k θ; simp_rw [cubicSidonTrigPoly_apply]; fun_prop

/-- Exponential $L^1$ bound for the product of `cubicSidonTrigPoly k` over `Finset.Ico m j`. -/
theorem cubicSidon_riesz_product_integral_le (m j : ℕ) (hmj : m ≤ j) :
    ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖∏ k ∈ Finset.Ico m j, cubicSidonTrigPoly k θ‖ ≤
      (2 * Real.pi) * (127 / 128 : ℝ) ^ (j - m) := by
  have hpi : -Real.pi ≤ Real.pi := neg_le_self Real.pi_pos.le
  have h2pi := Real.two_pi_pos
  have hk := continuous_cubicSidonTrigPoly
  have hm : Continuous cubicSidonMajorant := by
    change Continuous fun u ↦ cubicSidonMajorant u; simp_rw [cubicSidonMajorant_apply]; fun_prop
  have hc₁ : Continuous fun θ ↦ ‖∏ k ∈ Finset.Ico m j, cubicSidonTrigPoly k θ‖ := by fun_prop
  have hc₂ : Continuous fun θ ↦
      ∏ k ∈ Finset.Ico m j, cubicSidonMajorant (‖cubicSidonTrigPoly k θ‖ ^ 2) := by fun_prop
  rw [← intervalIntegral.integral_of_le hpi]
  calc
    _ ≤ ∫ θ in (-Real.pi)..Real.pi,
          ∏ k ∈ Finset.Ico m j, cubicSidonMajorant (‖cubicSidonTrigPoly k θ‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on hpi (hc₁.intervalIntegrable _ _)
          (hc₂.intervalIntegrable _ _) fun θ _ ↦ ?_
        rw [norm_prod]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun k _ ↦ (cubicSidon_norm_trigPoly_le k θ).1
    _ = (2 * Real.pi) * ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
          ∏ k ∈ Finset.Ico m j, cubicSidonMajorant (‖cubicSidonTrigPoly k θ‖ ^ 2)) := by
        rw [← mul_assoc, mul_inv_cancel₀ h2pi.ne', one_mul]
    _ ≤ (2 * Real.pi) * (127 / 128 : ℝ) ^ (j - m) :=
        mul_le_mul_of_nonneg_left (cubicSidon_riesz_majorant_integral_eq m j hmj) h2pi.le

/-- Exponential $L^1$ bound for the product of `cubicSidonSpherePoly k` evaluated on
`θ ↦ exp (I * θ)` over `(-π, π]`. -/
theorem cubicSidon_riesz_sphere_prod_integral_le (m j : ℕ) (hmj : m ≤ j) :
    ∫ θ in Set.Ioc (-Real.pi) Real.pi,
      ‖(∏ k ∈ Finset.Ico m j, cubicSidonSpherePoly k)
        ⟨Complex.exp (Complex.I * (θ : ℂ)),
          mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_I_mul_ofReal θ)⟩‖ ≤
      (2 * Real.pi) * (127 / 128 : ℝ) ^ (j - m) := by
  have heq : ∀ θ : ℝ, ‖(∏ k ∈ Finset.Ico m j, cubicSidonSpherePoly k)
      ⟨Complex.exp (Complex.I * (θ : ℂ)),
        mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_I_mul_ofReal θ)⟩‖ =
      ‖∏ k ∈ Finset.Ico m j, cubicSidonTrigPoly k θ‖ := fun θ ↦ by
    rw [ContinuousMap.coe_prod, Finset.prod_apply]
    exact congrArg norm (Finset.prod_congr rfl fun k _ ↦ cubicSidonSpherePoly_exp k θ _)
  simp_rw [heq]; exact cubicSidon_riesz_product_integral_le m j hmj

end MainRieszProductBounds

end Papers.arxiv_2410_11787
