module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Bouaziz--Ermann, Garazi Muguruza,
   "Quantum Pseudorandomness Cannot Be Shrunk In a Black-Box Way", arXiv:2402.13324,
   https://arxiv.org/abs/2402.13324. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2402_13324.Defs

import CslibFrontier.Foundations.Probability.Gaussian.ExpSq
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.SubGaussian

/-!
# Concentration Inequalities and Haar-State Coordinate Statistics

Elementary tail and anti-concentration bounds under standard Lean axioms used across the
formalization of `arXiv:2402.13324`:

* Discrete i.i.d. Bernoulli Hoeffding bounds (`bernoulli_upper_tail_le`, `bernoulli_lower_tail_le`,
  `bernoulli_two_sided_tail_le`) for parallel repetition and tomography thresholding.
* Discrete i.i.d. bounded Chebyshev bound (`iid_bounded_chebyshev`) for Hadamard-test estimation.
* Exact exponential tail (`prob_sqNormCoord_ge`), chi-squared sum tails
  (`prob_sqNormTotal_le_dim`, `prob_sqNormTotal_upper`, `prob_sqNormTotal_lower`), single-coordinate
  anti-concentration (`haar_coord_interval_prob_le`), and joint box-probability upper bound
  (`haar_box_prob_le`) for Haar-random `n`-qubit quantum states `haarStateMeasure n`.
-/

public section

namespace Papers.arxiv_2402_13324

open Cslib.Quantum MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal BigOperators

/-! ### Elementary exponential-inequality helpers -/

private theorem one_sub_div_pow_le_exp_neg (x : ℝ) (k : ℕ) (hk : 1 ≤ k) (hx : x ≤ k) :
    (1 - x / (k : ℝ)) ^ k ≤ Real.exp (-x) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 0 ≤ 1 - x / (k : ℝ) := by
    rw [sub_nonneg, div_le_one hkpos]
    exact hx
  have h2 : 1 - x / (k : ℝ) ≤ Real.exp (-x / (k : ℝ)) := by
    have hle := Real.add_one_le_exp (-x / (k : ℝ))
    have hneg : -x / (k : ℝ) = -(x / (k : ℝ)) := neg_div (k : ℝ) x
    linarith
  calc (1 - x / (k : ℝ)) ^ k
      ≤ Real.exp (-x / (k : ℝ)) ^ k := pow_le_pow_left₀ h1 h2 k
    _ = Real.exp ((k : ℝ) * (-x / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
    _ = Real.exp (-x) := by congr 1; field_simp [hkpos.ne']

private theorem one_add_add_half_sq_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-! ### Discrete i.i.d. Bernoulli Hoeffding bounds -/

/-- Product Bernoulli weight of a Boolean tuple `v : Fin R → Bool` with success probability `p`. -/
def bernWeight {R : ℕ} (p : ℝ) (v : Fin R → Bool) : ℝ :=
  ∏ r : Fin R, if v r then p else 1 - p

theorem bernWeight_eq {R : ℕ} (p : ℝ) (v : Fin R → Bool) :
    bernWeight p v = ∏ r : Fin R, if v r then p else 1 - p := by
  rfl

theorem bernWeight_nonneg {R : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : Fin R → Bool) :
    0 ≤ bernWeight p v :=
  Finset.prod_nonneg fun r _ => by split_ifs <;> linarith

theorem sum_bernWeight {R : ℕ} (p : ℝ) :
    ∑ v : Fin R → Bool, bernWeight p v = 1 := by
  unfold bernWeight
  rw [← Fintype.prod_sum (fun (_ : Fin R) (b : Bool) => if b then p else 1 - p)]
  simp

/-- Number of `true` entries in a Boolean tuple `v : Fin R → Bool`. -/
def countTrue {R : ℕ} (v : Fin R → Bool) : ℕ :=
  (Finset.univ.filter fun r : Fin R => v r = true).card

theorem countTrue_eq {R : ℕ} (v : Fin R → Bool) :
    countTrue v = (Finset.univ.filter fun r : Fin R => v r = true).card := by
  rfl

private theorem one_bit_hoeffding {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) :
    p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (s * (-p)) ≤ Real.exp (s ^ 2 / 8) := by
  -- Realize as a 2-point probability measure on `Bool` and apply Mathlib's Hoeffding lemma.
  let μ : Measure Bool := ENNReal.ofReal p • Measure.dirac true +
    ENNReal.ofReal (1 - p) • Measure.dirac false
  have hμ_univ : μ Set.univ = 1 := by
    simp [μ, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
  have : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hμ_int : ∀ f : Bool → ℝ, ∫ b, f b ∂μ = p * f true + (1 - p) * f false := fun f => by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [μ, Measure.real, ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
  let X : Bool → ℝ := fun b => if b then 1 else 0
  have hmean : ∫ b, X b ∂μ = p := by
    rw [hμ_int]
    simp [X]
  have hsg := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := X) (a := 0) (b := 1)
    (measurable_of_finite X).aemeasurable
    (Filter.Eventually.of_forall fun b => by cases b <;> simp [X])
  have hmgf := hsg.mgf_le s
  rw [hmean] at hmgf
  have hmgf_eq : mgf (fun b => X b - p) μ s =
      p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (s * (-p)) := by
    rw [mgf, hμ_int]
    simp [X]
  rw [hmgf_eq] at hmgf
  have hrhs : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * s ^ 2 / 2 = s ^ 2 / 8 := by
    push_cast
    norm_num
    ring
  rw [hrhs] at hmgf
  exact hmgf

/-- Product MGF bound for `R` independent `Bernoulli(p)` variables. -/
private theorem sum_bernWeight_exp_le {R : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) :
    ∑ v : Fin R → Bool, bernWeight p v *
        Real.exp (s * ((countTrue v : ℝ) - (R : ℝ) * p)) ≤
      Real.exp ((R : ℝ) * s ^ 2 / 8) := by
  have hexp : ∀ v : Fin R → Bool,
      bernWeight p v * Real.exp (s * ((countTrue v : ℝ) - (R : ℝ) * p)) =
        ∏ r : Fin R, (if v r then p * Real.exp (s * (1 - p)) else
          (1 - p) * Real.exp (s * (-p))) := fun v => by
    unfold bernWeight countTrue
    have hcard : ((Finset.univ.filter fun r : Fin R => v r = true).card : ℝ) - (R : ℝ) * p =
        ∑ r : Fin R, ((if v r then (1 : ℝ) else 0) - p) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_boole]
    rw [hcard, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    cases v r <;> simp
  simp_rw [hexp]
  rw [← Fintype.prod_sum (fun (_ : Fin R) (b : Bool) =>
    if b then p * Real.exp (s * (1 - p)) else (1 - p) * Real.exp (s * (-p)))]
  have h1 : ∏ _ : Fin R, (p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (s * (-p))) ≤
      ∏ _ : Fin R, Real.exp (s ^ 2 / 8) :=
    Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => one_bit_hoeffding hp0 hp1 s)
  have h2 : ∏ _ : Fin R, Real.exp (s ^ 2 / 8) = Real.exp ((R : ℝ) * s ^ 2 / 8) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    congr 1; ring
  simpa [Fintype.sum_bool] using h1.trans_eq h2

/-- **Upper Hoeffding tail** for `R` independent `Bernoulli(p)` trials. -/
theorem bernoulli_upper_tail_le {R : ℕ} {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t) :
    ∑ v : Fin R → Bool with (R : ℝ) * (p + t) ≤ (countTrue v : ℝ), bernWeight p v ≤
      Real.exp (-2 * (R : ℝ) * t ^ 2) := by
  let s : ℝ := 4 * t
  have hs : 0 ≤ s := by positivity
  have hmarkov : Real.exp (s * ((R : ℝ) * t)) *
      ∑ v : Fin R → Bool with (R : ℝ) * (p + t) ≤ (countTrue v : ℝ), bernWeight p v ≤
      ∑ v : Fin R → Bool, bernWeight p v *
        Real.exp (s * ((countTrue v : ℝ) - (R : ℝ) * p)) := by
    rw [Finset.mul_sum]
    calc ∑ v with (R : ℝ) * (p + t) ≤ (countTrue v : ℝ),
            Real.exp (s * ((R : ℝ) * t)) * bernWeight p v
        ≤ ∑ v with (R : ℝ) * (p + t) ≤ (countTrue v : ℝ),
            bernWeight p v * Real.exp (s * ((countTrue v : ℝ) - (R : ℝ) * p)) := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (bernWeight_nonneg hp0 hp1 v)
          have hmem : (R : ℝ) * (p + t) ≤ (countTrue v : ℝ) := (Finset.mem_filter.mp hv).2
          nlinarith
      _ ≤ ∑ v : Fin R → Bool,
            bernWeight p v * Real.exp (s * ((countTrue v : ℝ) - (R : ℝ) * p)) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun v => ?_
          exact mul_nonneg (bernWeight_nonneg hp0 hp1 v) (Real.exp_pos _).le
  have htot := hmarkov.trans (sum_bernWeight_exp_le hp0 hp1 s)
  have hpos : 0 < Real.exp (s * ((R : ℝ) * t)) := Real.exp_pos _
  rw [← le_div_iff₀' hpos, ← Real.exp_sub] at htot
  refine htot.trans_eq ?_
  congr 1
  dsimp only [s]
  ring

/-- **Lower Hoeffding tail** for `R` independent `Bernoulli(p)` trials. -/
theorem bernoulli_lower_tail_le {R : ℕ} {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t) :
    ∑ v : Fin R → Bool with (countTrue v : ℝ) ≤ (R : ℝ) * (p - t), bernWeight p v ≤
      Real.exp (-2 * (R : ℝ) * t ^ 2) := by
  let s : ℝ := -(4 * t)
  have hmarkov : Real.exp (4 * t * ((R : ℝ) * t)) *
      ∑ v : Fin R → Bool with (countTrue v : ℝ) ≤ (R : ℝ) * (p - t), bernWeight p v ≤
      ∑ v : Fin R → Bool, bernWeight p v *
        Real.exp (s * ((countTrue v : ℝ) - (R : ℝ) * p)) := by
    rw [Finset.mul_sum]
    calc ∑ v with (countTrue v : ℝ) ≤ (R : ℝ) * (p - t),
            Real.exp (4 * t * ((R : ℝ) * t)) * bernWeight p v
        ≤ ∑ v with (countTrue v : ℝ) ≤ (R : ℝ) * (p - t),
            bernWeight p v * Real.exp (s * ((countTrue v : ℝ) - (R : ℝ) * p)) := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (bernWeight_nonneg hp0 hp1 v)
          have hmem : (countTrue v : ℝ) ≤ (R : ℝ) * (p - t) := (Finset.mem_filter.mp hv).2
          dsimp only [s]
          nlinarith
      _ ≤ ∑ v : Fin R → Bool,
            bernWeight p v * Real.exp (s * ((countTrue v : ℝ) - (R : ℝ) * p)) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun v => ?_
          exact mul_nonneg (bernWeight_nonneg hp0 hp1 v) (Real.exp_pos _).le
  have htot := hmarkov.trans (sum_bernWeight_exp_le hp0 hp1 s)
  have hpos : 0 < Real.exp (4 * t * ((R : ℝ) * t)) := Real.exp_pos _
  rw [← le_div_iff₀' hpos, ← Real.exp_sub] at htot
  refine htot.trans_eq ?_
  congr 1
  dsimp only [s]
  ring

/-- **Two-sided Hoeffding tail** for `R` independent `Bernoulli(p)` trials. -/
theorem bernoulli_two_sided_tail_le {R : ℕ} {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t) :
    ∑ v : Fin R → Bool with (R : ℝ) * t ≤ |(countTrue v : ℝ) - (R : ℝ) * p|, bernWeight p v ≤
      2 * Real.exp (-2 * (R : ℝ) * t ^ 2) := by
  let s₁ := Finset.univ.filter fun v : Fin R → Bool => (R : ℝ) * (p + t) ≤ (countTrue v : ℝ)
  let s₂ := Finset.univ.filter fun v : Fin R → Bool => (countTrue v : ℝ) ≤ (R : ℝ) * (p - t)
  have hsub : (Finset.univ.filter fun v : Fin R → Bool =>
      (R : ℝ) * t ≤ |(countTrue v : ℝ) - (R : ℝ) * p|) ⊆ s₁ ∪ s₂ := by
    intro v hv
    simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rcases le_abs.mp hv with h | h
    · left; linarith
    · right; linarith
  have hunion : ∑ v ∈ s₁ ∪ s₂, bernWeight p v ≤
      (∑ v ∈ s₁, bernWeight p v) + ∑ v ∈ s₂, bernWeight p v := by
    have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := bernWeight p)
    have hnn : 0 ≤ ∑ v ∈ s₁ ∩ s₂, bernWeight p v :=
      Finset.sum_nonneg fun v _ => bernWeight_nonneg hp0 hp1 v
    linarith
  calc ∑ v with (R : ℝ) * t ≤ |(countTrue v : ℝ) - (R : ℝ) * p|, bernWeight p v
      ≤ ∑ v ∈ s₁ ∪ s₂, bernWeight p v :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => bernWeight_nonneg hp0 hp1 v
    _ ≤ (∑ v ∈ s₁, bernWeight p v) + ∑ v ∈ s₂, bernWeight p v := hunion
    _ ≤ Real.exp (-2 * (R : ℝ) * t ^ 2) + Real.exp (-2 * (R : ℝ) * t ^ 2) :=
        add_le_add (bernoulli_upper_tail_le hp0 hp1 ht) (bernoulli_lower_tail_le hp0 hp1 ht)
    _ = 2 * Real.exp (-2 * (R : ℝ) * t ^ 2) := by ring

/-! ### Discrete i.i.d. Chebyshev bound for bounded variables -/

/-- **Chebyshev inequality for `R` independent copies** of a `[-1, 1]`-valued function on a finite
probability space `(α, w)`. -/
theorem iid_bounded_chebyshev {α : Type*} [Fintype α] {w : α → ℝ} (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a, w a = 1) {f : α → ℝ} (hf : ∀ a, |f a| ≤ 1) {R : ℕ} (hR : 1 ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    let μ := ∑ a, w a * f a
    ∑ v : Fin R → α with ε ≤ |(∑ r : Fin R, f (v r)) / (R : ℝ) - μ|, (∏ r : Fin R, w (v r)) ≤
      1 / ((R : ℝ) * ε ^ 2) := by
  intro μ
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  let g : α → ℝ := fun a => f a - μ
  have hg_mean : ∑ a, w a * g a = 0 := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, μ, sub_self]
  have hg_var : ∑ a, w a * g a ^ 2 ≤ 1 := by
    have hsq : ∑ a, w a * g a ^ 2 = (∑ a, w a * f a ^ 2) - μ ^ 2 := by
      have hexp : ∀ a, w a * g a ^ 2 = w a * f a ^ 2 - 2 * μ * (w a * f a) + μ ^ 2 * w a :=
        fun a => by dsimp only [g]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1]
      dsimp only [μ]; ring
    rw [hsq]
    have hf2 : ∑ a, w a * f a ^ 2 ≤ 1 := by
      calc ∑ a, w a * f a ^ 2
          ≤ ∑ a, w a * 1 := Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (by nlinarith [abs_le.mp (hf a)]) (hw0 a)
        _ = 1 := by simp [hw1]
    nlinarith [sq_nonneg μ]
  have hsecond : ∑ v : Fin R → α, (∏ r : Fin R, w (v r)) * (∑ r : Fin R, g (v r)) ^ 2 =
      (R : ℝ) * ∑ a, w a * g a ^ 2 := by
    have hexp : ∀ v : Fin R → α,
        (∏ r : Fin R, w (v r)) * (∑ r : Fin R, g (v r)) ^ 2 =
          ∑ r₁ : Fin R, ∑ r₂ : Fin R, (∏ r : Fin R, w (v r)) * (g (v r₁) * g (v r₂)) := fun v => by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ r₁ : Fin R,
        ∑ v : Fin R → α, ∑ r₂ : Fin R, (∏ r : Fin R, w (v r)) * (g (v r₁) * g (v r₂)) =
          ∑ a, w a * g a ^ 2 := fun r₁ => by
      rw [Finset.sum_comm]
      have hterm : ∀ r₂ : Fin R,
          ∑ v : Fin R → α, (∏ r : Fin R, w (v r)) * (g (v r₁) * g (v r₂)) =
            if r₂ = r₁ then ∑ a, w a * g a ^ 2 else 0 := fun r₂ => by
        by_cases h12 : r₂ = r₁
        · subst h12
          simp only [↓reduceIte]
          have hfac : ∀ v : Fin R → α,
              (∏ r : Fin R, w (v r)) * (g (v r₂) * g (v r₂)) =
                ∏ r : Fin R, (if r = r₂ then w (v r) * g (v r) ^ 2 else w (v r)) := fun v => by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₂),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ r₂)]
            simp only [↓reduceIte]
            have hrest : ∏ r ∈ Finset.univ.erase r₂,
                (if r = r₂ then w (v r) * g (v r) ^ 2 else w (v r)) =
                ∏ r ∈ Finset.univ.erase r₂, w (v r) :=
              Finset.prod_congr rfl fun r hr => by simp [(Finset.mem_erase.mp hr).1]
            rw [hrest]; ring
          simp_rw [hfac]
          rw [← Fintype.prod_sum (fun (r : Fin R) (a : α) =>
            if r = r₂ then w a * g a ^ 2 else w a)]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₂)]
          simp only [↓reduceIte]
          have hones : ∏ r ∈ Finset.univ.erase r₂,
              ∑ a : α, (if r = r₂ then w a * g a ^ 2 else w a) = 1 :=
            Finset.prod_eq_one fun r hr => by simp [(Finset.mem_erase.mp hr).1, hw1]
          rw [hones, mul_one]
        · simp only [h12, ↓reduceIte]
          have hfac : ∀ v : Fin R → α,
              (∏ r : Fin R, w (v r)) * (g (v r₁) * g (v r₂)) =
                ∏ r : Fin R, (if r = r₁ then w (v r) * g (v r) else
                  if r = r₂ then w (v r) * g (v r) else w (v r)) := fun v => by
            have hmem2 : r₂ ∈ Finset.univ.erase r₁ :=
              Finset.mem_erase.mpr ⟨h12, Finset.mem_univ r₂⟩
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₁),
              ← Finset.mul_prod_erase _ _ hmem2,
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ r₁),
              ← Finset.mul_prod_erase _ _ hmem2]
            simp only [↓reduceIte, h12]
            have hrest : ∏ r ∈ (Finset.univ.erase r₁).erase r₂,
                (if r = r₁ then w (v r) * g (v r) else
                  if r = r₂ then w (v r) * g (v r) else w (v r)) =
                ∏ r ∈ (Finset.univ.erase r₁).erase r₂, w (v r) :=
              Finset.prod_congr rfl fun r hr => by
                have hne2 : r ≠ r₂ := (Finset.mem_erase.mp hr).1
                have hne1 : r ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
                simp [hne1, hne2]
            rw [hrest]; ring
          simp_rw [hfac]
          rw [← Fintype.prod_sum (fun (r : Fin R) (a : α) =>
            if r = r₁ then w a * g a else if r = r₂ then w a * g a else w a)]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₁)]
          simp [hg_mean]
      simp_rw [hterm]
      simp
    simp_rw [hinner]
    simp
  let bad : Finset (Fin R → α) :=
    Finset.univ.filter fun v => ε ≤ |(∑ r : Fin R, f (v r)) / (R : ℝ) - μ|
  change ∑ v ∈ bad, (∏ r : Fin R, w (v r)) ≤ 1 / ((R : ℝ) * ε ^ 2)
  have hmarkov : ((R : ℝ) * ε) ^ 2 * ∑ v ∈ bad, (∏ r : Fin R, w (v r)) ≤
      ∑ v : Fin R → α, (∏ r : Fin R, w (v r)) * (∑ r : Fin R, g (v r)) ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ v ∈ bad, ((R : ℝ) * ε) ^ 2 * ∏ r : Fin R, w (v r)
        ≤ ∑ v ∈ bad, (∏ r : Fin R, w (v r)) * (∑ r : Fin R, g (v r)) ^ 2 := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun r _ => hw0 (v r))
          have hmem : ε ≤ |(∑ r : Fin R, f (v r)) / (R : ℝ) - μ| := (Finset.mem_filter.mp hv).2
          have hsum_g : ∑ r : Fin R, g (v r) =
              (R : ℝ) * ((∑ r : Fin R, f (v r)) / (R : ℝ) - μ) := by
            simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            field_simp [hRpos.ne']
          rw [hsum_g, mul_pow, mul_pow]
          have hsq : ε ^ 2 ≤ ((∑ r : Fin R, f (v r)) / (R : ℝ) - μ) ^ 2 := by
            rw [← sq_abs ((∑ r : Fin R, f (v r)) / (R : ℝ) - μ)]
            exact pow_le_pow_left₀ hε.le hmem 2
          exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ ≤ ∑ v : Fin R → α, (∏ r : Fin R, w (v r)) * (∑ r : Fin R, g (v r)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun v =>
            mul_nonneg (Finset.prod_nonneg fun r _ => hw0 (v r)) (sq_nonneg _)
  have hle : ((R : ℝ) * ε) ^ 2 * ∑ v ∈ bad, (∏ r : Fin R, w (v r)) ≤ (R : ℝ) := by
    calc _ ≤ (R : ℝ) * ∑ a, w a * g a ^ 2 := hmarkov.trans_eq hsecond
      _ ≤ (R : ℝ) * 1 := mul_le_mul_of_nonneg_left hg_var hRpos.le
      _ = (R : ℝ) := mul_one _
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (R : ℝ) * ε ^ 2)]
  nlinarith

/-! ### Complex Gaussian and Haar-state coordinate statistics -/

/-- Squared modulus `|Z_j|^2 = Re(Z_j)^2 + Im(Z_j)^2` of coordinate `j`. -/
def sqNormCoord {n : ℕ} (z : (Fin n → Bool) → ℝ × ℝ) (j : Fin n → Bool) : ℝ :=
  (z j).1 ^ 2 + (z j).2 ^ 2

/-- Total squared Euclidean norm `∑_j |Z_j|^2 = ‖gaussToQubits n z‖^2`. -/
def sqNormTotal {n : ℕ} (z : (Fin n → Bool) → ℝ × ℝ) : ℝ :=
  ∑ j : Fin n → Bool, sqNormCoord z j

theorem norm_sq_gaussToQubits {n : ℕ} (z : (Fin n → Bool) → ℝ × ℝ) :
    ‖gaussToQubits n z‖ ^ 2 = sqNormTotal z := by
  rw [EuclideanSpace.norm_sq_eq, sqNormTotal]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gaussToQubits_ofLp, sqNormCoord, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem norm_sq_normalizeQubits_gaussToQubits {n : ℕ} {z : (Fin n → Bool) → ℝ × ℝ}
    (hz : sqNormTotal z ≠ 0) (j : Fin n → Bool) :
    ‖(normalizeQubits n (gaussToQubits n z)).ofLp j‖ ^ 2 = sqNormCoord z j / sqNormTotal z := by
  have hnorm0 : ‖gaussToQubits n z‖ ≠ 0 := by
    intro h
    apply hz
    rw [← norm_sq_gaussToQubits, h, zero_pow two_ne_zero]
  have hcoord : ‖(gaussToQubits n z).ofLp j‖ ^ 2 = sqNormCoord z j := by
    rw [gaussToQubits_ofLp, sqNormCoord, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [normalizeQubits_of_norm_ne_zero hnorm0]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow, inv_pow,
    hcoord, norm_sq_gaussToQubits, div_eq_inv_mul]

/-- The 2D standard Gaussian measure `(gaussianReal 0 1).prod (gaussianReal 0 1)`. -/
noncomputable abbrev stdComplexGauss : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- Moment generating function of `X^2 + Y^2` for i.i.d. standard Gaussians `X, Y`:
`𝔼[exp (s (X^2 + Y^2))] = (1 - 2 s)⁻¹` for `s < 1 / 2`. -/
theorem integral_exp_mul_sq_add_sq {s : ℝ} (hs : s < 1 / 2) :
    ∫ p : ℝ × ℝ, Real.exp (s * (p.1 ^ 2 + p.2 ^ 2)) ∂stdComplexGauss = (1 - 2 * s)⁻¹ := by
  have hs1 : s * (1 : ℝ≥0) < 1 / 2 := by simpa using hs
  have hprod : (fun p : ℝ × ℝ => Real.exp (s * (p.1 ^ 2 + p.2 ^ 2))) =
      fun p => Real.exp (s * p.1 ^ 2) * Real.exp (s * p.2 ^ 2) := by
    funext p; rw [mul_add, Real.exp_add]
  rw [hprod, stdComplexGauss,
    integral_prod_mul (f := fun x : ℝ => Real.exp (s * x ^ 2))
      (g := fun y : ℝ => Real.exp (s * y ^ 2)),
    integral_exp_mul_sq_gaussianReal hs1]
  have hpos : 0 < 1 - 2 * s := by linarith
  simp only [NNReal.coe_one, mul_one, ← mul_inv, ← Real.sqrt_mul hpos.le,
    Real.sqrt_mul_self hpos.le]

/-- Expected value `𝔼[X^2 + Y^2] = 2` for i.i.d. standard Gaussians `X, Y`. -/
theorem integral_sq_add_sq_stdComplexGauss :
    ∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) ∂stdComplexGauss = 2 := by
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal 2 (μ := 0) (v := 1)).integrable_sq
    simpa using this
  have h1 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (measurable_id.aemeasurable)] at hvar
    simpa [integral_id_gaussianReal] using hvar
  have hint1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) stdComplexGauss :=
    hsq.comp_fst _
  have hint2 : Integrable (fun p : ℝ × ℝ => p.2 ^ 2) stdComplexGauss :=
    hsq.comp_snd _
  rw [integral_add hint1 hint2, stdComplexGauss, integral_prod _ hint1, integral_prod _ hint2]
  simp [h1]
  norm_num

/-- Exact exponential tail law of `X^2 + Y^2` under `stdComplexGauss`:
`Pr[X^2 + Y^2 ≥ t] = exp (-t / 2)` for all `t ≥ 0`. -/
theorem prob_sqNormCoord_ge {t : ℝ} (ht : 0 ≤ t) :
    stdComplexGauss.real {p : ℝ × ℝ | t ≤ p.1 ^ 2 + p.2 ^ 2} = Real.exp (-t / 2) := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | t ≤ p.1 ^ 2 + p.2 ^ 2} :=
    measurableSet_le measurable_const (by fun_prop)
  -- Express as a Lebesgue integral over `ℝ × ℝ` via `gaussianPDFReal 0 1`.
  have hreal : stdComplexGauss.real {p : ℝ × ℝ | t ≤ p.1 ^ 2 + p.2 ^ 2} =
      ∫ p : ℝ × ℝ, {p : ℝ × ℝ | t ≤ p.1 ^ 2 + p.2 ^ 2}.indicator
        (1 : ℝ × ℝ → ℝ) p ∂stdComplexGauss := by
    rw [integral_indicator_one hmeas]
  rw [hreal]
  have hint_ind : Integrable ({p : ℝ × ℝ | t ≤ p.1 ^ 2 + p.2 ^ 2}.indicator (1 : ℝ × ℝ → ℝ))
      stdComplexGauss :=
    (integrable_const (1 : ℝ)).indicator hmeas
  rw [stdComplexGauss, integral_prod _ hint_ind]
  simp_rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0), smul_eq_mul]
  have hvol_int : Integrable (fun p : ℝ × ℝ =>
      gaussianPDFReal 0 1 p.1 * (gaussianPDFReal 0 1 p.2 *
        {p : ℝ × ℝ | t ≤ p.1 ^ 2 + p.2 ^ 2}.indicator (1 : ℝ × ℝ → ℝ) p))
      (volume.prod volume) := by
    have hg : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
    have hprod : Integrable (fun p : ℝ × ℝ => gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2)
        (volume.prod volume) := hg.mul_prod hg
    refine hprod.mono' (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
    rw [← mul_assoc, Set.indicator_apply]
    have h1 := gaussianPDFReal_nonneg 0 1 p.1
    have h2 := gaussianPDFReal_nonneg 0 1 p.2
    split_ifs <;> simp [abs_of_nonneg h1, abs_of_nonneg h2, mul_nonneg h1 h2]
  have hrewrite : (∫ x : ℝ, gaussianPDFReal 0 1 x *
      ∫ y : ℝ, gaussianPDFReal 0 1 y *
        {p : ℝ × ℝ | t ≤ p.1 ^ 2 + p.2 ^ 2}.indicator (1 : ℝ × ℝ → ℝ) (x, y)) =
      ∫ p : ℝ × ℝ, (2 * π)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) *
        {p : ℝ × ℝ | t ≤ p.1 ^ 2 + p.2 ^ 2}.indicator (1 : ℝ × ℝ → ℝ) p := by
    have h1 : ∀ x : ℝ, gaussianPDFReal 0 1 x *
        (∫ y : ℝ, gaussianPDFReal 0 1 y *
          {p : ℝ × ℝ | t ≤ p.1 ^ 2 + p.2 ^ 2}.indicator (1 : ℝ × ℝ → ℝ) (x, y)) =
        ∫ y : ℝ, gaussianPDFReal 0 1 x * (gaussianPDFReal 0 1 y *
          {p : ℝ × ℝ | t ≤ p.1 ^ 2 + p.2 ^ 2}.indicator (1 : ℝ × ℝ → ℝ) (x, y)) :=
      fun x => (integral_const_mul _ _).symm
    simp_rw [h1]
    rw [← integral_prod _ hvol_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    have hcoeff : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt Real.two_pi_pos.le]
    have hexp : Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.2 ^ 2 / 2) =
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (√(2 * π))⁻¹ * Real.exp (-p.1 ^ 2 / 2) *
            ((√(2 * π))⁻¹ * Real.exp (-p.2 ^ 2 / 2) *
              {p : ℝ × ℝ | t ≤ p.1 ^ 2 + p.2 ^ 2}.indicator (1 : ℝ × ℝ → ℝ) p)
        = ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) *
            (Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.2 ^ 2 / 2)) *
            {p : ℝ × ℝ | t ≤ p.1 ^ 2 + p.2 ^ 2}.indicator (1 : ℝ × ℝ → ℝ) p := by ring
      _ = (2 * π)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) *
            {p : ℝ × ℝ | t ≤ p.1 ^ 2 + p.2 ^ 2}.indicator (1 : ℝ × ℝ → ℝ) p := by
          rw [hcoeff, hexp]
  rw [hrewrite, ← integral_comp_polarCoord_symm]
  have hpolar_simp : ∀ q : ℝ × ℝ, q ∈ polarCoord.target →
      q.1 • ((2 * π)⁻¹ * Real.exp (-((polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2) / 2) *
        {p : ℝ × ℝ | t ≤ p.1 ^ 2 + p.2 ^ 2}.indicator (1 : ℝ × ℝ → ℝ) (polarCoord.symm q)) =
      ((2 * π)⁻¹ * (Set.Ici (Real.sqrt t)).indicator (fun r => r * Real.exp (-r ^ 2 / 2)) q.1) *
        (1 : ℝ) := by
    intro q hq
    have hsq : (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 = q.1 ^ 2 := by
      simp only [polarCoord_symm_apply]
      have := Real.cos_sq_add_sin_sq q.2
      nlinarith
    have hq0 : 0 < q.1 := hq.1
    have hiff : t ≤ q.1 ^ 2 ↔ Real.sqrt t ≤ q.1 := by
      rw [← Real.sqrt_le_left hq0.le]
    simp only [smul_eq_mul, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, Set.mem_Ici,
      hsq, hiff]
    split_ifs <;> ring
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpolar_simp]
  rw [polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod_mul (f := fun r : ℝ =>
      (2 * π)⁻¹ * (Set.Ici (Real.sqrt t)).indicator (fun r => r * Real.exp (-r ^ 2 / 2)) r)
      (g := fun _ : ℝ => (1 : ℝ))]
  have htheta : (∫ _ in Set.Ioo (-π) π, (1 : ℝ)) = 2 * π := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  rw [htheta, integral_const_mul]
  have hcancel : (2 * π)⁻¹ *
      (∫ r in Set.Ioi (0 : ℝ),
        (Set.Ici (Real.sqrt t)).indicator (fun r => r * Real.exp (-r ^ 2 / 2)) r) * (2 * π) =
      ∫ r in Set.Ioi (0 : ℝ),
        (Set.Ici (Real.sqrt t)).indicator (fun r => r * Real.exp (-r ^ 2 / 2)) r := by
    field_simp [Real.two_pi_pos.ne']
  rw [hcancel]
  -- Evaluate `∫_{√t}^∞ r exp(-r²/2) dr = exp(-t/2)` by fundamental theorem of calculus.
  have hset_eq : (∫ r in Set.Ioi (0 : ℝ),
      (Set.Ici (Real.sqrt t)).indicator (fun r => r * Real.exp (-r ^ 2 / 2)) r) =
      ∫ r in Set.Ioi (Real.sqrt t), r * Real.exp (-r ^ 2 / 2) := by
    rw [setIntegral_indicator measurableSet_Ici]
    have hdiff : Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.sqrt t) =ᵐ[volume] Set.Ioi (Real.sqrt t) := by
      have hsub1 : Set.Ioi (Real.sqrt t) ⊆ Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.sqrt t) := fun r hr =>
        ⟨lt_of_le_of_lt (Real.sqrt_nonneg t) hr, le_of_lt hr⟩
      have hsub2 : Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.sqrt t) ⊆
          Set.Ioi (Real.sqrt t) ∪ {Real.sqrt t} := fun r hr => by
        rcases eq_or_lt_of_le hr.2 with rfl | hlt
        · right; rfl
        · left; exact hlt
      exact ae_eq_set.mpr
        ⟨measure_mono_null (fun r hr => by
           rcases hsub2 hr.1 with h | h
           · exact absurd h hr.2
           · exact h) (measure_singleton _),
         measure_mono_null (fun r hr => absurd (hsub1 hr.1) hr.2) measure_empty⟩
    exact setIntegral_congr_set hdiff
  rw [hset_eq]
  have hderiv : ∀ r ∈ Set.Ici (Real.sqrt t),
      HasDerivAt (fun x : ℝ => -Real.exp (-x ^ 2 / 2)) (r * Real.exp (-r ^ 2 / 2)) r :=
    fun r _ => by
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-r) r := by
      have := ((hasDerivAt_pow 2 r).neg).div_const (2 : ℝ)
      convert this using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => -Real.exp (-x ^ 2 / 2))
        (-(Real.exp (-r ^ 2 / 2) * (-r))) r := h1.exp.neg
    convert h2 using 1; ring
  have htend : Filter.Tendsto (fun x : ℝ => -Real.exp (-x ^ 2 / 2)) Filter.atTop (nhds 0) := by
    have hsq_top : Filter.Tendsto (fun x : ℝ => -(x ^ 2 / 2)) Filter.atTop Filter.atBot := by
      refine Filter.tendsto_neg_atTop_atBot.comp ?_
      exact (Filter.tendsto_pow_atTop (two_ne_zero)).atTop_div_const (by norm_num : (0 : ℝ) < 2)
    have h0 := (Real.tendsto_exp_atBot.comp hsq_top).neg
    simpa [neg_div] using h0
  have hint_r : IntegrableOn (fun r : ℝ => r * Real.exp (-r ^ 2 / 2)) (Set.Ioi (Real.sqrt t)) := by
    have hnonneg : ∀ r ∈ Set.Ioi (Real.sqrt t), 0 ≤ r * Real.exp (-r ^ 2 / 2) := fun r hr =>
      mul_nonneg (le_trans (Real.sqrt_nonneg t) hr.le) (Real.exp_pos _).le
    exact integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_r htend
  rw [hval, zero_sub, neg_neg, Real.sq_sqrt ht]

/-- Exponential tail of `sqNormTotal` under `gaussCoordMeasure n` for arbitrary `s < 1 / 2`. -/
private theorem integral_exp_sqNormTotal {n : ℕ} {s : ℝ} (hs : s < 1 / 2) :
    ∫ z, Real.exp (s * sqNormTotal z) ∂(gaussCoordMeasure n) =
      ((1 - 2 * s)⁻¹) ^ (2 ^ n) := by
  have hfac : (fun z : (Fin n → Bool) → ℝ × ℝ => Real.exp (s * sqNormTotal z)) =
      fun z => ∏ j : Fin n → Bool, Real.exp (s * ((z j).1 ^ 2 + (z j).2 ^ 2)) := by
    funext z; simp [sqNormTotal, sqNormCoord, Finset.mul_sum, Real.exp_sum]
  rw [hfac, gaussCoordMeasure_eq,
    integral_fintype_prod_eq_prod
      (f := fun (_ : Fin n → Bool) (p : ℝ × ℝ) => Real.exp (s * (p.1 ^ 2 + p.2 ^ 2)))]
  simp [integral_exp_mul_sq_add_sq hs, Fintype.card_fin]

private theorem integrable_exp_sqNormTotal {n : ℕ} {s : ℝ} (hs : s < 1 / 2) :
    Integrable (fun z => Real.exp (s * sqNormTotal z)) (gaussCoordMeasure n) := by
  have hfac : (fun z : (Fin n → Bool) → ℝ × ℝ => Real.exp (s * sqNormTotal z)) =
      fun z => ∏ j : Fin n → Bool, Real.exp (s * ((z j).1 ^ 2 + (z j).2 ^ 2)) := by
    funext z; simp [sqNormTotal, sqNormCoord, Finset.mul_sum, Real.exp_sum]
  rw [hfac, gaussCoordMeasure_eq]
  refine Integrable.fintype_prod
    (f := fun (_ : Fin n → Bool) (p : ℝ × ℝ) => Real.exp (s * (p.1 ^ 2 + p.2 ^ 2))) fun _ => ?_
  have hs1 : s * (1 : ℝ≥0) < 1 / 2 := by simpa using hs
  have hint := integrable_exp_mul_sq_gaussianReal hs1
  have hprod : (fun p : ℝ × ℝ => Real.exp (s * (p.1 ^ 2 + p.2 ^ 2))) =
      fun p => Real.exp (s * p.1 ^ 2) * Real.exp (s * p.2 ^ 2) := by
    funext p; rw [mul_add, Real.exp_add]
  rw [hprod]
  exact hint.mul_prod hint

/-- Lower tail of `sqNormTotal` at `d = 2^n`: `Pr[‖Z‖^2 ≤ d] ≤ exp (-d / 8)`. -/
theorem prob_sqNormTotal_le_dim (n : ℕ) :
    (gaussCoordMeasure n).real {z | sqNormTotal z ≤ (2 ^ n : ℝ)} ≤
      Real.exp (-(2 ^ n : ℝ) / 8) := by
  let d : ℕ := 2 ^ n
  let s : ℝ := -(1 / 4)
  have hs : s < 1 / 2 := by norm_num [s]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := gaussCoordMeasure n) (f := fun z => Real.exp (s * sqNormTotal z))
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (integrable_exp_sqNormTotal hs) (Real.exp (s * (d : ℝ)))
  have hsub : {z : (Fin n → Bool) → ℝ × ℝ | sqNormTotal z ≤ (d : ℝ)} ⊆
      {z : (Fin n → Bool) → ℝ × ℝ | Real.exp (s * (d : ℝ)) ≤ Real.exp (s * sqNormTotal z)} :=
    fun z hz => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hz (by norm_num [s]))
  have hle : Real.exp (s * (d : ℝ)) * (gaussCoordMeasure n).real {z | sqNormTotal z ≤ (d : ℝ)} ≤
      ((1 - 2 * s)⁻¹) ^ d := by
    calc Real.exp (s * (d : ℝ)) * (gaussCoordMeasure n).real {z | sqNormTotal z ≤ (d : ℝ)}
        ≤ Real.exp (s * (d : ℝ)) *
            (gaussCoordMeasure n).real
              {z | Real.exp (s * (d : ℝ)) ≤ Real.exp (s * sqNormTotal z)} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le
      _ ≤ ∫ z, Real.exp (s * sqNormTotal z) ∂(gaussCoordMeasure n) := hmarkov
      _ = ((1 - 2 * s)⁻¹) ^ d := integral_exp_sqNormTotal hs
  have hbase : (1 - 2 * s)⁻¹ * Real.exp (-s) ≤ Real.exp (-(1 / 8 : ℝ)) := by
    have h1 : (2 / 3 : ℝ) ≤ Real.exp (-(3 / 8 : ℝ)) := by
      have h4 := one_sub_div_pow_le_exp_neg (3 / 8) 4 (by omega) (by norm_num)
      linarith [show (2 / 3 : ℝ) ≤ (1 - (3 / 8 : ℝ) / 4) ^ 4 by norm_num]
    have h2 : (1 - 2 * s)⁻¹ = 2 / 3 := by norm_num [s]
    have h3 : Real.exp (-(3 / 8 : ℝ)) = Real.exp (-(1 / 8 : ℝ)) * Real.exp (s) := by
      rw [← Real.exp_add]; congr 1; norm_num [s]
    rw [h2]
    have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rw [h3, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
    exact hmul
  have hpos : 0 < Real.exp (s * (d : ℝ)) := Real.exp_pos _
  rw [← le_div_iff₀' hpos] at hle
  have hcast : ((2 : ℝ) ^ n) = (d : ℝ) := by simp [d]
  rw [hcast]
  calc (gaussCoordMeasure n).real {z | sqNormTotal z ≤ (d : ℝ)}
      ≤ ((1 - 2 * s)⁻¹) ^ d / Real.exp (s * (d : ℝ)) := hle
    _ = ((1 - 2 * s)⁻¹ * Real.exp (-s)) ^ d := by
        rw [mul_pow, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
        congr 2; ring
    _ ≤ (Real.exp (-(1 / 8 : ℝ))) ^ d :=
        pow_le_pow_left₀ (by positivity) hbase d
    _ = Real.exp (-(d : ℝ) / 8) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- Upper tail of `sqNormTotal` at `2.2 * 2^n`: `Pr[‖Z‖^2 ≥ 2.2 d] ≤ exp (-d / 300)`. -/
theorem prob_sqNormTotal_upper (n : ℕ) :
    (gaussCoordMeasure n).real {z | (11 / 5 : ℝ) * (2 ^ n : ℝ) ≤ sqNormTotal z} ≤
      Real.exp (-(2 ^ n : ℝ) / 300) := by
  let d : ℕ := 2 ^ n
  let s : ℝ := 1 / 20
  have hs : s < 1 / 2 := by norm_num [s]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := gaussCoordMeasure n) (f := fun z => Real.exp (s * sqNormTotal z))
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (integrable_exp_sqNormTotal hs) (Real.exp (s * ((11 / 5 : ℝ) * (d : ℝ))))
  have hsub : {z : (Fin n → Bool) → ℝ × ℝ | (11 / 5 : ℝ) * (d : ℝ) ≤ sqNormTotal z} ⊆
      {z : (Fin n → Bool) → ℝ × ℝ |
        Real.exp (s * ((11 / 5 : ℝ) * (d : ℝ))) ≤ Real.exp (s * sqNormTotal z)} :=
    fun z hz => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz (by norm_num [s]))
  have hle : Real.exp (s * ((11 / 5 : ℝ) * (d : ℝ))) *
      (gaussCoordMeasure n).real {z | (11 / 5 : ℝ) * (d : ℝ) ≤ sqNormTotal z} ≤
      ((1 - 2 * s)⁻¹) ^ d := by
    calc _ ≤ Real.exp (s * ((11 / 5 : ℝ) * (d : ℝ))) *
            (gaussCoordMeasure n).real
              {z | Real.exp (s * ((11 / 5 : ℝ) * (d : ℝ))) ≤ Real.exp (s * sqNormTotal z)} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le
      _ ≤ ∫ z, Real.exp (s * sqNormTotal z) ∂(gaussCoordMeasure n) := hmarkov
      _ = ((1 - 2 * s)⁻¹) ^ d := integral_exp_sqNormTotal hs
  have hbase : (1 - 2 * s)⁻¹ * Real.exp (-(11 / 100 : ℝ)) ≤ Real.exp (-(1 / 300 : ℝ)) := by
    have h1 : (10 / 9 : ℝ) ≤ Real.exp (8 / 75 : ℝ) := by
      have := one_add_add_half_sq_le_exp (show (0 : ℝ) ≤ 8 / 75 by norm_num)
      linarith [show (10 / 9 : ℝ) ≤ 1 + (8 / 75 : ℝ) + (8 / 75 : ℝ) ^ 2 / 2 by norm_num]
    have h2 : (1 - 2 * s)⁻¹ = 10 / 9 := by norm_num [s]
    rw [h2]
    have hexp_pos : 0 < Real.exp (-(11 / 100 : ℝ)) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rw [← Real.exp_add] at hmul
    convert hmul using 2; norm_num
  have hpos : 0 < Real.exp (s * ((11 / 5 : ℝ) * (d : ℝ))) := Real.exp_pos _
  rw [← le_div_iff₀' hpos] at hle
  have hcast : ((2 : ℝ) ^ n) = (d : ℝ) := by simp [d]
  rw [hcast]
  calc (gaussCoordMeasure n).real {z | (11 / 5 : ℝ) * (d : ℝ) ≤ sqNormTotal z}
      ≤ ((1 - 2 * s)⁻¹) ^ d / Real.exp (s * ((11 / 5 : ℝ) * (d : ℝ))) := hle
    _ = ((1 - 2 * s)⁻¹ * Real.exp (-(11 / 100 : ℝ))) ^ d := by
        rw [mul_pow, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
        congr 2; dsimp only [s]; ring
    _ ≤ (Real.exp (-(1 / 300 : ℝ))) ^ d :=
        pow_le_pow_left₀ (by positivity) hbase d
    _ = Real.exp (-(d : ℝ) / 300) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- Lower tail of `sqNormTotal` at `1.8 * 2^n`: `Pr[‖Z‖^2 ≤ 1.8 d] ≤ exp (-d / 300)`. -/
theorem prob_sqNormTotal_lower (n : ℕ) :
    (gaussCoordMeasure n).real {z | sqNormTotal z ≤ (9 / 5 : ℝ) * (2 ^ n : ℝ)} ≤
      Real.exp (-(2 ^ n : ℝ) / 300) := by
  let d : ℕ := 2 ^ n
  let s : ℝ := -(1 / 20)
  have hs : s < 1 / 2 := by norm_num [s]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := gaussCoordMeasure n) (f := fun z => Real.exp (s * sqNormTotal z))
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (integrable_exp_sqNormTotal hs) (Real.exp (s * ((9 / 5 : ℝ) * (d : ℝ))))
  have hsub : {z : (Fin n → Bool) → ℝ × ℝ | sqNormTotal z ≤ (9 / 5 : ℝ) * (d : ℝ)} ⊆
      {z : (Fin n → Bool) → ℝ × ℝ |
        Real.exp (s * ((9 / 5 : ℝ) * (d : ℝ))) ≤ Real.exp (s * sqNormTotal z)} :=
    fun z hz => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hz (by norm_num [s]))
  have hle : Real.exp (s * ((9 / 5 : ℝ) * (d : ℝ))) *
      (gaussCoordMeasure n).real {z | sqNormTotal z ≤ (9 / 5 : ℝ) * (d : ℝ)} ≤
      ((1 - 2 * s)⁻¹) ^ d := by
    calc _ ≤ Real.exp (s * ((9 / 5 : ℝ) * (d : ℝ))) *
            (gaussCoordMeasure n).real
              {z | Real.exp (s * ((9 / 5 : ℝ) * (d : ℝ))) ≤ Real.exp (s * sqNormTotal z)} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le
      _ ≤ ∫ z, Real.exp (s * sqNormTotal z) ∂(gaussCoordMeasure n) := hmarkov
      _ = ((1 - 2 * s)⁻¹) ^ d := integral_exp_sqNormTotal hs
  have hbase : (1 - 2 * s)⁻¹ * Real.exp (9 / 100 : ℝ) ≤ Real.exp (-(1 / 300 : ℝ)) := by
    have h1 : (10 / 11 : ℝ) ≤ Real.exp (-(7 / 75 : ℝ)) := by
      have h4 := one_sub_div_pow_le_exp_neg (7 / 75) 4 (by omega) (by norm_num)
      linarith [show (10 / 11 : ℝ) ≤ (1 - (7 / 75 : ℝ) / 4) ^ 4 by norm_num]
    have h2 : (1 - 2 * s)⁻¹ = 10 / 11 := by norm_num [s]
    rw [h2]
    have hexp_pos : 0 < Real.exp (9 / 100 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rw [← Real.exp_add] at hmul
    convert hmul using 2; norm_num
  have hpos : 0 < Real.exp (s * ((9 / 5 : ℝ) * (d : ℝ))) := Real.exp_pos _
  rw [← le_div_iff₀' hpos] at hle
  have hcast : ((2 : ℝ) ^ n) = (d : ℝ) := by simp [d]
  rw [hcast]
  calc (gaussCoordMeasure n).real {z | sqNormTotal z ≤ (9 / 5 : ℝ) * (d : ℝ)}
      ≤ ((1 - 2 * s)⁻¹) ^ d / Real.exp (s * ((9 / 5 : ℝ) * (d : ℝ))) := hle
    _ = ((1 - 2 * s)⁻¹ * Real.exp (9 / 100 : ℝ)) ^ d := by
        rw [mul_pow, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
        congr 2; dsimp only [s]; ring
    _ ≤ (Real.exp (-(1 / 300 : ℝ))) ^ d :=
        pow_le_pow_left₀ (by positivity) hbase d
    _ = Real.exp (-(d : ℝ) / 300) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- The zero vector has measure zero under `gaussCoordMeasure n`. -/
theorem ae_sqNormTotal_ne_zero (n : ℕ) :
    ∀ᵐ z ∂gaussCoordMeasure n, sqNormTotal z ≠ 0 := by
  have h0 : (gaussCoordMeasure n) {z | sqNormTotal z = 0} = 0 := by
    let j0 : Fin n → Bool := fun _ => false
    have hsub : {z : (Fin n → Bool) → ℝ × ℝ | sqNormTotal z = 0} ⊆
        {z | (z j0).1 = 0} := fun z hz => by
      simp only [Set.mem_ofPred_eq, sqNormTotal] at hz ⊢
      have hterm : sqNormCoord z j0 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          add_nonneg (sq_nonneg _) (sq_nonneg _)).mp hz j0 (Finset.mem_univ j0)
      have h1 : (z j0).1 ^ 2 = 0 := by
        unfold sqNormCoord at hterm
        nlinarith [sq_nonneg (z j0).1, sq_nonneg (z j0).2]
      exact sq_eq_zero_iff.mp h1
    refine measure_mono_null hsub ?_
    have hpre : {z : (Fin n → Bool) → ℝ × ℝ | (z j0).1 = 0} =
        (fun z : (Fin n → Bool) → ℝ × ℝ => (z j0).1) ⁻¹' {0} := rfl
    rw [hpre]
    have hmp : MeasurePreserving (fun z : (Fin n → Bool) → ℝ × ℝ => (z j0).1)
        (gaussCoordMeasure n) (gaussianReal 0 1) :=
      (MeasureTheory.measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).comp
        (by rw [gaussCoordMeasure_eq]; exact MeasureTheory.measurePreserving_eval _ j0)
    rw [hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet]
    exact (gaussianReal_absolutelyContinuous 0 one_ne_zero) (by simp)
  exact ae_iff.mpr (by simpa using h0)

/-- **Single-coordinate anti-concentration for Haar-random `n`-qubit states**:
for `0 ≤ a ≤ b ≤ 1 / 2` and any basis index `j`, the probability that `|⟨j|ν⟩|^2 ∈ [a, b]` is
at most `4 * 2^n * (b - a)`. -/
theorem haar_coord_interval_prob_le {n : ℕ} (j : Fin n → Bool) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    (haarStateMeasure n).real {ψ | a ≤ ‖ψ.ofLp j‖ ^ 2 ∧ ‖ψ.ofLp j‖ ^ 2 ≤ b} ≤
      4 * (2 ^ n : ℝ) * (b - a) := by
  have hmeas_set : MeasurableSet {ψ : Qubits n | a ≤ ‖ψ.ofLp j‖ ^ 2 ∧ ‖ψ.ofLp j‖ ^ 2 ≤ b} := by
    have hcoord : Measurable fun ψ : Qubits n => ‖ψ.ofLp j‖ ^ 2 := by
      have hc : Continuous fun ψ : Qubits n => ψ.ofLp j :=
        (continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n → Bool => ℂ))
      exact (hc.norm.pow 2).measurable
    exact (measurableSet_le measurable_const hcoord).inter
      (measurableSet_le hcoord measurable_const)
  -- Pull back to `gaussCoordMeasure n` and split coordinate `j` from the remaining coordinates.
  rw [haarStateMeasure_eq, Measure.real,
    Measure.map_apply ((measurable_normalizeQubits n).comp (continuous_gaussToQubits n).measurable)
      hmeas_set]
  let rest : (Fin n → Bool) → Type := fun _ => ℝ × ℝ
  let splitE : ((Fin n → Bool) → ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × ({i : Fin n → Bool // i ≠ j} → ℝ × ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd rest (fun i => i = j)).trans
      (MeasurableEquiv.prodCongr
        ((MeasurableEquiv.piUnique fun _ : {i // i = j} => ℝ × ℝ))
        (MeasurableEquiv.refl _))
  let μrest : Measure ({i : Fin n → Bool // i ≠ j} → ℝ × ℝ) :=
    Measure.pi fun _ => stdComplexGauss
  have hmp : MeasurePreserving splitE (gaussCoordMeasure n) (stdComplexGauss.prod μrest) := by
    rw [gaussCoordMeasure_eq]
    have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n → Bool => stdComplexGauss)
      (fun i => i = j)
    have h2 : MeasurePreserving
        (MeasurableEquiv.piUnique fun _ : {i : Fin n → Bool // i = j} => ℝ × ℝ)
        (@Measure.pi {i : Fin n → Bool // i = j} (fun _ => ℝ × ℝ)
          (Subtype.fintype fun i => i = j) _ fun _ => stdComplexGauss)
        stdComplexGauss :=
      @measurePreserving_eval {i : Fin n → Bool // i = j} (fun _ => ℝ × ℝ)
        (Subtype.fintype fun i => i = j) _ (fun _ => stdComplexGauss) _ ⟨j, rfl⟩
    exact (h2.prod (MeasurePreserving.id μrest)).comp h1
  let A : Set ((Fin n → Bool) → ℝ × ℝ) :=
    (normalizeQubits n ∘ gaussToQubits n) ⁻¹' {ψ | a ≤ ‖ψ.ofLp j‖ ^ 2 ∧ ‖ψ.ofLp j‖ ^ 2 ≤ b}
  let B : Set ((ℝ × ℝ) × ({i : Fin n → Bool // i ≠ j} → ℝ × ℝ)) :=
    {q | let s := ∑ i : {i : Fin n → Bool // i ≠ j}, ((q.2 i).1 ^ 2 + (q.2 i).2 ^ 2)
      a / (1 - a) * s ≤ q.1.1 ^ 2 + q.1.2 ^ 2 ∧ q.1.1 ^ 2 + q.1.2 ^ 2 ≤ b / (1 - b) * s}
  have hmeasB : MeasurableSet B := by
    have hs : Measurable fun q : (ℝ × ℝ) × ({i : Fin n → Bool // i ≠ j} → ℝ × ℝ) =>
        ∑ i : {i : Fin n → Bool // i ≠ j}, ((q.2 i).1 ^ 2 + (q.2 i).2 ^ 2) := by
      refine Finset.measurable_sum _ fun i _ => ?_
      have h1 : Measurable fun q : (ℝ × ℝ) × ({i : Fin n → Bool // i ≠ j} → ℝ × ℝ) => (q.2 i).1 :=
        measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
      have h2 : Measurable fun q : (ℝ × ℝ) × ({i : Fin n → Bool // i ≠ j} → ℝ × ℝ) => (q.2 i).2 :=
        measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)
      exact (h1.pow_const 2).add (h2.pow_const 2)
    have he : Measurable fun q : (ℝ × ℝ) × ({i : Fin n → Bool // i ≠ j} → ℝ × ℝ) =>
        q.1.1 ^ 2 + q.1.2 ^ 2 := by
      have h1 : Measurable fun q : (ℝ × ℝ) × ({i : Fin n → Bool // i ≠ j} → ℝ × ℝ) => q.1.1 :=
        measurable_fst.comp measurable_fst
      have h2 : Measurable fun q : (ℝ × ℝ) × ({i : Fin n → Bool // i ≠ j} → ℝ × ℝ) => q.1.2 :=
        measurable_snd.comp measurable_fst
      exact (h1.pow_const 2).add (h2.pow_const 2)
    exact (measurableSet_le (measurable_const.mul hs) he).inter
      (measurableSet_le he (measurable_const.mul hs))
  have hae_sub : A ≤ᵐ[gaussCoordMeasure n] splitE ⁻¹' B := by
    filter_upwards [ae_sqNormTotal_ne_zero n] with z hz hmem
    have hcoord := norm_sq_normalizeQubits_gaussToQubits hz j
    simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, hcoord] at hmem
    have hsplit : sqNormTotal z =
        sqNormCoord z j + ∑ i : {i : Fin n → Bool // i ≠ j}, sqNormCoord z i.1 := by
      unfold sqNormTotal
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      exact Finset.sum_subtype (Finset.univ.erase j) (fun i => by simp) (fun i => sqNormCoord z i)
    have htot_pos : 0 < sqNormTotal z :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hz.symm
    have h1a : 0 < 1 - a := by linarith
    have h1b : 0 < 1 - b := by linarith
    have hlow : a * sqNormTotal z ≤ sqNormCoord z j := (le_div_iff₀ htot_pos).mp hmem.1
    have hhigh : sqNormCoord z j ≤ b * sqNormTotal z := (div_le_iff₀ htot_pos).mp hmem.2
    rw [hsplit] at hlow hhigh
    have hlow' : a / (1 - a) * (∑ i : {i : Fin n → Bool // i ≠ j}, sqNormCoord z i.1) ≤
        sqNormCoord z j := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h1a]; linarith
    have hhigh' : sqNormCoord z j ≤
        b / (1 - b) * (∑ i : {i : Fin n → Bool // i ≠ j}, sqNormCoord z i.1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1b]; linarith
    simpa [B, splitE, sqNormCoord] using ⟨hlow', hhigh'⟩
  have hle_B : ((gaussCoordMeasure n) A).toReal ≤ (stdComplexGauss.prod μrest).real B := by
    have h1 : (gaussCoordMeasure n) A ≤ (gaussCoordMeasure n) (splitE ⁻¹' B) :=
      measure_mono_ae hae_sub
    rw [hmp.measure_preimage hmeasB.nullMeasurableSet] at h1
    exact ENNReal.toReal_mono (measure_ne_top _ _) h1
  -- Compute `(stdComplexGauss.prod μrest).real B` by Tonelli/Fubini conditioning on `q.2`.
  let sFun : ({i : Fin n → Bool // i ≠ j} → ℝ × ℝ) → ℝ :=
    fun r => ∑ i : {i : Fin n → Bool // i ≠ j}, ((r i).1 ^ 2 + (r i).2 ^ 2)
  have hsFun_nonneg : ∀ r, 0 ≤ sFun r :=
    fun r => Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hslice : ∀ r, stdComplexGauss.real
      {p : ℝ × ℝ | a / (1 - a) * sFun r ≤ p.1 ^ 2 + p.2 ^ 2 ∧
        p.1 ^ 2 + p.2 ^ 2 ≤ b / (1 - b) * sFun r} ≤ 2 * (b - a) * sFun r := fun r => by
    let u := a / (1 - a) * sFun r
    let v := b / (1 - b) * sFun r
    have hu0 : 0 ≤ u := mul_nonneg (div_nonneg ha (by linarith)) (hsFun_nonneg r)
    have hv0 : 0 ≤ v := mul_nonneg (div_nonneg (ha.trans hab) (by linarith)) (hsFun_nonneg r)
    have huv : u ≤ v := by
      refine mul_le_mul_of_nonneg_right ?_ (hsFun_nonneg r)
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hcompl : {p : ℝ × ℝ | u ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ v} ⊆
        {p : ℝ × ℝ | u ≤ p.1 ^ 2 + p.2 ^ 2} \ {p : ℝ × ℝ | v < p.1 ^ 2 + p.2 ^ 2} :=
      fun p hp => ⟨hp.1, not_lt.mpr hp.2⟩
    have hgt : stdComplexGauss.real {p : ℝ × ℝ | v < p.1 ^ 2 + p.2 ^ 2} = Real.exp (-v / 2) := by
      -- Boundary circle `{p.1^2 + p.2^2 = v}` has probability 0 because `exp(-t/2)` is continuous.
      have hge : {p : ℝ × ℝ | v < p.1 ^ 2 + p.2 ^ 2} ⊆ {p : ℝ × ℝ | v ≤ p.1 ^ 2 + p.2 ^ 2} :=
        fun _ (h : v < _) => le_of_lt h
      have hupper := (measureReal_mono hge).trans_eq (prob_sqNormCoord_ge hv0)
      have hlower : Real.exp (-v / 2) ≤
          stdComplexGauss.real {p : ℝ × ℝ | v < p.1 ^ 2 + p.2 ^ 2} := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hcont : ContinuousAt (fun x : ℝ => Real.exp (-x / 2)) v := by fun_prop
        obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
        have hsub : {p : ℝ × ℝ | v + δ / 2 ≤ p.1 ^ 2 + p.2 ^ 2} ⊆
            {p : ℝ × ℝ | v < p.1 ^ 2 + p.2 ^ 2} := fun p hp => by
          simp only [Set.mem_ofPred_eq] at hp ⊢; linarith
        have hm := (prob_sqNormCoord_ge (by linarith : 0 ≤ v + δ / 2)).symm.trans_le
          (measureReal_mono hsub)
        have hdist : |Real.exp (-(v + δ / 2) / 2) - Real.exp (-v / 2)| < ε :=
          hδ (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
        linarith [(abs_lt.mp hdist).1]
      exact le_antisymm hupper hlower
    have hmeas_lt : MeasurableSet {p : ℝ × ℝ | v < p.1 ^ 2 + p.2 ^ 2} :=
      measurableSet_lt measurable_const (by fun_prop)
    have hsub_lt : {p : ℝ × ℝ | v < p.1 ^ 2 + p.2 ^ 2} ⊆ {p : ℝ × ℝ | u ≤ p.1 ^ 2 + p.2 ^ 2} :=
      fun p hp => lt_of_le_of_lt huv hp |>.le
    have hdiff_eq : stdComplexGauss.real
        ({p : ℝ × ℝ | u ≤ p.1 ^ 2 + p.2 ^ 2} \ {p : ℝ × ℝ | v < p.1 ^ 2 + p.2 ^ 2}) =
        Real.exp (-u / 2) - Real.exp (-v / 2) := by
      rw [measureReal_sdiff (μ := stdComplexGauss) hsub_lt hmeas_lt,
        prob_sqNormCoord_ge hu0, hgt]
    have h1 := (measureReal_mono hcompl).trans_eq hdiff_eq
    have hexp_diff : Real.exp (-u / 2) - Real.exp (-v / 2) ≤ (v - u) / 2 := by
      have hpos_e : 0 ≤ Real.exp (-u / 2) := (Real.exp_pos _).le
      have hle_one : Real.exp (-u / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hstep : 1 - (v - u) / 2 ≤ Real.exp (-(v - u) / 2) := by
        have := Real.add_one_le_exp (-(v - u) / 2); linarith
      have hmul := mul_le_mul_of_nonneg_left hstep hpos_e
      rw [← Real.exp_add] at hmul
      have hadd : -u / 2 + -(v - u) / 2 = -v / 2 := by ring
      rw [hadd] at hmul
      nlinarith
    have hvu : (v - u) / 2 ≤ 2 * (b - a) * sFun r := by
      have hrat : b / (1 - b) - a / (1 - a) = (b - a) / ((1 - a) * (1 - b)) := by
        have h1a : (1 - a) ≠ 0 := by linarith
        have h1b : (1 - b) ≠ 0 := by linarith
        field_simp [h1a, h1b]; ring
      have hden : (1 / 4 : ℝ) ≤ (1 - a) * (1 - b) := by nlinarith
      have hfrac : (b - a) / ((1 - a) * (1 - b)) ≤ 4 * (b - a) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      dsimp only [u, v]
      rw [← sub_mul, hrat]
      nlinarith [hsFun_nonneg r]
    exact h1.trans (hexp_diff.trans hvu)
  have hsq_coord : Integrable (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) stdComplexGauss := by
    have h1 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
      simpa using (memLp_id_gaussianReal 2 (μ := 0) (v := 1)).integrable_sq
    exact (h1.comp_fst _).add (h1.comp_snd _)
  have hint_term : ∀ i : {i : Fin n → Bool // i ≠ j},
      Integrable (fun r : {i : Fin n → Bool // i ≠ j} → ℝ × ℝ =>
        (r i).1 ^ 2 + (r i).2 ^ 2) μrest := fun i =>
    (MeasureTheory.measurePreserving_eval
      (fun _ : {i : Fin n → Bool // i ≠ j} => stdComplexGauss) i).integrable_comp_of_integrable
      hsq_coord
  have hint_s : Integrable sFun μrest :=
    integrable_finsetSum Finset.univ fun i _ => hint_term i
  have hval_s : ∫ r, sFun r ∂μrest ≤ 2 * (2 ^ n : ℝ) := by
    have hsum : ∫ r, sFun r ∂μrest =
        ∑ i : {i : Fin n → Bool // i ≠ j},
          ∫ r, ((r i).1 ^ 2 + (r i).2 ^ 2) ∂μrest :=
      integral_finsetSum Finset.univ fun i _ => hint_term i
    rw [hsum]
    have heach : ∀ i : {i : Fin n → Bool // i ≠ j},
        ∫ r, ((r i).1 ^ 2 + (r i).2 ^ 2) ∂μrest = 2 := fun i => by
      have hmp_i := MeasureTheory.measurePreserving_eval
        (fun _ : {i : Fin n → Bool // i ≠ j} => stdComplexGauss) i
      rw [← integral_sq_add_sq_stdComplexGauss, ← hmp_i.map_eq,
        integral_map hmp_i.aemeasurable
          (by rw [hmp_i.map_eq]; exact hsq_coord.aestronglyMeasurable)]
    simp_rw [heach]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card {i : Fin n → Bool // i ≠ j} : ℝ) ≤ (2 ^ n : ℝ) := by
      have hle : Fintype.card {i : Fin n → Bool // i ≠ j} ≤ Fintype.card (Fin n → Bool) :=
        Fintype.card_subtype_le _
      have hcast : (Fintype.card {i : Fin n → Bool // i ≠ j} : ℝ) ≤
          (Fintype.card (Fin n → Bool) : ℝ) := Nat.cast_le.mpr hle
      have hpow : (Fintype.card (Fin n → Bool) : ℝ) = (2 ^ n : ℝ) := by
        simp [Fintype.card_fin]
      linarith
    linarith
  have hprod_bound : (stdComplexGauss.prod μrest).real B ≤ 4 * (2 ^ n : ℝ) * (b - a) := by
    have hintB : Integrable
        (B.indicator (1 : (ℝ × ℝ) × ({i : Fin n → Bool // i ≠ j} → ℝ × ℝ) → ℝ))
        (stdComplexGauss.prod μrest) :=
      (integrable_const (1 : ℝ)).indicator hmeasB
    rw [← integral_indicator_one hmeasB, integral_prod_symm _ hintB]
    have hslice_eq : ∀ r,
        ∫ p, B.indicator (1 : (ℝ × ℝ) × ({i : Fin n → Bool // i ≠ j} → ℝ × ℝ) → ℝ) (p, r)
          ∂stdComplexGauss =
        stdComplexGauss.real
          {p : ℝ × ℝ | a / (1 - a) * sFun r ≤ p.1 ^ 2 + p.2 ^ 2 ∧
            p.1 ^ 2 + p.2 ^ 2 ≤ b / (1 - b) * sFun r} := fun r => by
      have hsq_m : Measurable fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 :=
        (measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)
      have hms : MeasurableSet {p : ℝ × ℝ | a / (1 - a) * sFun r ≤ p.1 ^ 2 + p.2 ^ 2 ∧
          p.1 ^ 2 + p.2 ^ 2 ≤ b / (1 - b) * sFun r} :=
        (measurableSet_le measurable_const hsq_m).inter
          (measurableSet_le hsq_m measurable_const)
      rw [← integral_indicator_one hms]
      rfl
    simp_rw [hslice_eq]
    have hint_lhs : Integrable (fun r => stdComplexGauss.real
        {p : ℝ × ℝ | a / (1 - a) * sFun r ≤ p.1 ^ 2 + p.2 ^ 2 ∧
          p.1 ^ 2 + p.2 ^ 2 ≤ b / (1 - b) * sFun r}) μrest := by
      simpa only [hslice_eq] using hintB.integral_prod_right
    calc ∫ r, stdComplexGauss.real
            {p : ℝ × ℝ | a / (1 - a) * sFun r ≤ p.1 ^ 2 + p.2 ^ 2 ∧
              p.1 ^ 2 + p.2 ^ 2 ≤ b / (1 - b) * sFun r} ∂μrest
        ≤ ∫ r, (2 * (b - a)) * sFun r ∂μrest :=
          integral_mono hint_lhs (hint_s.const_mul _) (fun r => by
            simpa [mul_assoc] using hslice r)
      _ = 2 * (b - a) * ∫ r, sFun r ∂μrest := integral_const_mul _ _
      _ ≤ 2 * (b - a) * (2 * (2 ^ n : ℝ)) :=
          mul_le_mul_of_nonneg_left hval_s (by linarith)
      _ = 4 * (2 ^ n : ℝ) * (b - a) := by ring
  exact hle_B.trans hprod_bound

/-- **Joint box-probability bound for Haar-random `n`-qubit states**:
for any subset `S` of basis indices, any target bits `y : (Fin n → Bool) → Bool`, and tolerance
`0 ≤ δ ≤ 1 / (100 * 2^n)`, the probability that every `j ∈ S` lands on the `y j`-side of
`7 / (10 * 2^n)` within margin `δ` is at most `(3 / 5)^|S| + 2 exp (-2^n / 300)`. -/
theorem haar_box_prob_le {n : ℕ} (S : Finset (Fin n → Bool)) (y : (Fin n → Bool) → Bool)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ (100 * (2 ^ n : ℝ))⁻¹) :
    (haarStateMeasure n).real
        {ψ | ∀ j ∈ S, if y j then 7 / (10 * (2 ^ n : ℝ)) - δ ≤ ‖ψ.ofLp j‖ ^ 2
          else ‖ψ.ofLp j‖ ^ 2 ≤ 7 / (10 * (2 ^ n : ℝ)) + δ} ≤
      (3 / 5 : ℝ) ^ S.card + 2 * Real.exp (-(2 ^ n : ℝ) / 300) := by
  let d : ℝ := (2 ^ n : ℝ)
  have hd_pos : 0 < d := by positivity
  let E_box : Set (Qubits n) :=
    {ψ | ∀ j ∈ S, if y j then 7 / (10 * d) - δ ≤ ‖ψ.ofLp j‖ ^ 2
      else ‖ψ.ofLp j‖ ^ 2 ≤ 7 / (10 * d) + δ}
  have hmeas_box : MeasurableSet E_box := by
    have hcoord : ∀ j, Measurable fun ψ : Qubits n => ‖ψ.ofLp j‖ ^ 2 := fun j => by
      have hc : Continuous fun ψ : Qubits n => ψ.ofLp j :=
        (continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n → Bool => ℂ))
      exact (hc.norm.pow 2).measurable
    have : E_box = ⋂ j ∈ S,
        if y j then {ψ | 7 / (10 * d) - δ ≤ ‖ψ.ofLp j‖ ^ 2}
        else {ψ | ‖ψ.ofLp j‖ ^ 2 ≤ 7 / (10 * d) + δ} := by
      ext ψ; simp only [E_box, Set.mem_ofPred_eq, Set.mem_iInter]; constructor
      · intro h j hj; specialize h j hj; split_ifs at h ⊢ <;> exact h
      · intro h j hj; specialize h j hj; split_ifs at h ⊢ <;> exact h
    rw [this]
    refine Finset.measurableSet_biInter S fun j _ => ?_
    split_ifs
    · exact measurableSet_le measurable_const (hcoord j)
    · exact measurableSet_le (hcoord j) measurable_const
  rw [haarStateMeasure_eq, Measure.real,
    Measure.map_apply ((measurable_normalizeQubits n).comp (continuous_gaussToQubits n).measurable)
      hmeas_box]
  -- Define independent coordinate events `I_j` on `gaussCoordMeasure n`.
  let I : (Fin n → Bool) → Set (ℝ × ℝ) := fun j =>
    if y j then {p : ℝ × ℝ | (621 / 500 : ℝ) ≤ p.1 ^ 2 + p.2 ^ 2}
    else {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (781 / 500 : ℝ)}
  let cyl : Set ((Fin n → Bool) → ℝ × ℝ) := Set.pi (S : Set (Fin n → Bool)) I
  have hae_sub : (normalizeQubits n ∘ gaussToQubits n) ⁻¹' E_box ≤ᵐ[gaussCoordMeasure n]
      cyl ∪ {z | (11 / 5 : ℝ) * d ≤ sqNormTotal z} ∪ {z | sqNormTotal z ≤ (9 / 5 : ℝ) * d} := by
    filter_upwards [ae_sqNormTotal_ne_zero n] with z hz hmem
    by_cases hhi : (11 / 5 : ℝ) * d ≤ sqNormTotal z
    · exact Or.inl (Or.inr hhi)
    by_cases hlo : sqNormTotal z ≤ (9 / 5 : ℝ) * d
    · exact Or.inr hlo
    left; left
    intro j hj
    have hcoord := norm_sq_normalizeQubits_gaussToQubits hz j
    have hmem_j := hmem j hj
    simp only [Function.comp_apply, hcoord] at hmem_j
    have htot_pos : 0 < sqNormTotal z :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hz.symm
    have hδd : δ * d ≤ 1 / 100 := by
      have := mul_le_mul_of_nonneg_right hδ hd_pos.le
      have h100 : (100 * d)⁻¹ * d = 1 / 100 := by field_simp [hd_pos.ne']
      linarith
    simp only [I]
    by_cases hy : y j = true
    · simp only [hy, ↓reduceIte, Set.mem_ofPred_eq] at hmem_j ⊢
      have hmul : (7 / (10 * d) - δ) * sqNormTotal z ≤ sqNormCoord z j :=
        (le_div_iff₀ htot_pos).mp hmem_j
      have hcoef : 69 / (100 * d) ≤ 7 / (10 * d) - δ := by
        have h1 : 7 / (10 * d) - 69 / (100 * d) = (100 * d)⁻¹ := by field_simp [hd_pos.ne']; ring
        linarith
      have hlower : (69 / (100 * d)) * ((9 / 5 : ℝ) * d) ≤ sqNormCoord z j := by
        have hpos_c : 0 ≤ 69 / (100 * d) := by positivity
        nlinarith [not_le.mp hlo]
      have hsimp : (69 / (100 * d)) * ((9 / 5 : ℝ) * d) = 621 / 500 := by
        field_simp [hd_pos.ne']; norm_num
      unfold sqNormCoord at hlower
      linarith
    · simp only [hy, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hmem_j ⊢
      have hmul : sqNormCoord z j ≤ (7 / (10 * d) + δ) * sqNormTotal z :=
        (div_le_iff₀ htot_pos).mp hmem_j
      have hcoef : 7 / (10 * d) + δ ≤ 71 / (100 * d) := by
        have h1 : 71 / (100 * d) - 7 / (10 * d) = (100 * d)⁻¹ := by field_simp [hd_pos.ne']; ring
        linarith
      have hupper : sqNormCoord z j ≤ (71 / (100 * d)) * ((11 / 5 : ℝ) * d) := by
        have hpos_c : 0 ≤ 7 / (10 * d) + δ := by positivity
        nlinarith [not_le.mp hhi]
      have hsimp : (71 / (100 * d)) * ((11 / 5 : ℝ) * d) = 781 / 500 := by
        field_simp [hd_pos.ne']; norm_num
      unfold sqNormCoord at hupper
      linarith
  -- Compute `(gaussCoordMeasure n).real cyl ≤ (3 / 5) ^ S.card`.
  have hI_bound : ∀ j : Fin n → Bool, stdComplexGauss.real (I j) ≤ (3 / 5 : ℝ) := fun j => by
    simp only [I]
    split_ifs
    · rw [prob_sqNormCoord_ge (by norm_num)]
      have h1 : (5 / 3 : ℝ) ≤ Real.exp (621 / 1000 : ℝ) := by
        have := one_add_add_half_sq_le_exp (show (0 : ℝ) ≤ 621 / 1000 by norm_num)
        linarith [show (5 / 3 : ℝ) ≤ 1 + (621 / 1000 : ℝ) + (621 / 1000 : ℝ) ^ 2 / 2 by norm_num]
      rw [show -(621 / 500 : ℝ) / 2 = -(621 / 1000 : ℝ) by norm_num, Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    · have hdisj : Disjoint {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (781 / 500 : ℝ)}
          {p : ℝ × ℝ | (782 / 500 : ℝ) ≤ p.1 ^ 2 + p.2 ^ 2} :=
        Set.disjoint_left.mpr fun p h1 h2 => by
          simp only [Set.mem_ofPred_eq] at h1 h2; linarith
      have hmeas2 : MeasurableSet {p : ℝ × ℝ | (782 / 500 : ℝ) ≤ p.1 ^ 2 + p.2 ^ 2} :=
        measurableSet_le measurable_const (by fun_prop)
      have hadd := measureReal_union (μ := stdComplexGauss) hdisj hmeas2
      have hle1 : stdComplexGauss.real
          ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (781 / 500 : ℝ)} ∪
            {p : ℝ × ℝ | (782 / 500 : ℝ) ≤ p.1 ^ 2 + p.2 ^ 2}) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)
      have hprob2 := prob_sqNormCoord_ge (show (0 : ℝ) ≤ 782 / 500 by norm_num)
      have h25 : (2 / 5 : ℝ) ≤ Real.exp (-(782 / 500 : ℝ) / 2) := by
        have h3 := one_sub_div_pow_le_exp_neg (782 / 1000) 3 (by omega) (by norm_num)
        rw [show -(782 / 500 : ℝ) / 2 = -(782 / 1000 : ℝ) by norm_num]
        linarith [show (2 / 5 : ℝ) ≤ (1 - (782 / 1000 : ℝ) / 3) ^ 3 by norm_num]
      linarith
  have hcyl_le : (gaussCoordMeasure n).real cyl ≤ (3 / 5 : ℝ) ^ S.card := by
    have hprod_eq : (∏ j : Fin n → Bool,
        stdComplexGauss (if j ∈ S then I j else Set.univ)).toReal =
        ∏ j ∈ S, stdComplexGauss.real (I j) := by
      rw [ENNReal.toReal_prod]
      have : ∀ j : Fin n → Bool,
          (stdComplexGauss (if j ∈ S then I j else Set.univ)).toReal =
            if j ∈ S then stdComplexGauss.real (I j) else 1 := fun j => by
        split_ifs <;> simp [Measure.real]
      simp_rw [this, Finset.prod_ite_mem, Finset.univ_inter]
    have hpi_eq : cyl = Set.univ.pi (fun j => if j ∈ S then I j else Set.univ) := by
      ext z
      simp only [cyl, Set.mem_pi, Finset.mem_coe, Set.mem_univ, true_implies]
      constructor
      · intro h j; split_ifs with hj <;> [exact h j hj; trivial]
      · intro h j hj; simpa [hj] using h j
    rw [Measure.real, gaussCoordMeasure_eq, hpi_eq, Measure.pi_pi, hprod_eq]
    calc ∏ j ∈ S, stdComplexGauss.real (I j)
        ≤ ∏ _ ∈ S, (3 / 5 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) (fun j _ => hI_bound j)
      _ = (3 / 5 : ℝ) ^ S.card := by rw [Finset.prod_const]
  have hunion : ((gaussCoordMeasure n) ((normalizeQubits n ∘ gaussToQubits n) ⁻¹' E_box)).toReal ≤
      (gaussCoordMeasure n).real cyl +
      (gaussCoordMeasure n).real {z | (11 / 5 : ℝ) * d ≤ sqNormTotal z} +
      (gaussCoordMeasure n).real {z | sqNormTotal z ≤ (9 / 5 : ℝ) * d} := by
    have h1 := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
    have h2 := measureReal_union_le (μ := gaussCoordMeasure n)
      (cyl ∪ {z | (11 / 5 : ℝ) * d ≤ sqNormTotal z}) {z | sqNormTotal z ≤ (9 / 5 : ℝ) * d}
    have h3 := measureReal_union_le (μ := gaussCoordMeasure n)
      cyl {z | (11 / 5 : ℝ) * d ≤ sqNormTotal z}
    exact h1.trans (h2.trans (add_le_add h3 le_rfl))
  have hup := prob_sqNormTotal_upper n
  have hlo := prob_sqNormTotal_lower n
  linarith

end Papers.arxiv_2402_13324
