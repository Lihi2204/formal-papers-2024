module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Bun, Gautam Kamath, Argyris Mouzakis,
   Vikrant Singhal, "Not All Learnable Distribution Classes are Privately Learnable",
   arXiv:2402.00267, https://arxiv.org/abs/2402.00267. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00267.FingerprintingPrior
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fingerprinting Lower Bound for Binary Product Distributions (Proposition 3.3)

This module proves Proposition 3.3 (`\label{prop:fingerprinting}`, recalling Lemma 6.2 of
Kamath–Li–Singhal–Ullman, COLT 2019) from scratch under standard Lean axioms, combining the
multi-dimensional fingerprinting correlation lower bound of `FingerprintingPrior.lean` with a
support-bounded `(ε, δ)`-DP expectation upper bound.

## Main results

* `Papers.arxiv_2402_00267.dp_expect_sub_le_of_support_bdd`: support-bounded `(ε, δ)`-DP
  expectation bound via `Cslib.Privacy.DifferentiallyPrivate.tsum_mul_le`.
* `Papers.arxiv_2402_00267.fpScore_indep_mean_zero`, `fpScore_indep_sq_expect_le`: zero-mean
  and second-moment bounds for `fpScore` on an independent fresh sample.
* `Papers.arxiv_2402_00267.pi_resample_swap_expect`: resampling symmetry for `PMF.pi`.
* `Papers.arxiv_2402_00267.fingerprinting_lower_bound_mse`,
  `fingerprinting_lower_bound_mse_div`: Proposition 3.3, showing
  `d / 32 ≤ n * α * ε` (hence `n ≥ d / (32 * α * ε)`) for every `(ε, δ)`-DP estimator into
  `[1/3, 2/3]^d` with `ε ∈ [0, 1]`, `n * δ ≤ 1 / 16`, and worst-case MSE `≤ α² ≤ d / 720`.
-/

public section

namespace Papers.arxiv_2402_00267

open scoped ENNReal BigOperators
open MeasureTheory Cslib.Privacy Cslib.Probability

/-! ### Support-Bounded `(ε, δ)`-DP Expectation Inequality -/

/-- Support-bounded `(ε, δ)`-DP expectation bound: if `μ` and `ν` satisfy symmetric `(ε, δ)`-DP
bounds (`δ ≠ ⊤`) and `|f r| ≤ B` for every `r ∈ μ.support ∪ ν.support`, then
`E_μ[f] ≤ e^ε E_ν[f₊] - e^{-ε} E_ν[f₋] + (1 + e^{-ε}) B δ`. -/
theorem dp_expect_sub_le_of_support_bdd {R : Type*} {μ ν : PMF R} {ε : ℝ} {δ : ℝ≥0∞}
    (hδ_top : δ ≠ ⊤)
    (h1 : ∀ S : Set R, μ.toOuterMeasure S ≤ ENNReal.ofReal (Real.exp ε) * ν.toOuterMeasure S + δ)
    (h2 : ∀ S : Set R, ν.toOuterMeasure S ≤ ENNReal.ofReal (Real.exp ε) * μ.toOuterMeasure S + δ)
    {f : R → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf_μ : ∀ r ∈ μ.support, |f r| ≤ B) (hf_ν : ∀ r ∈ ν.support, |f r| ≤ B) :
    pmfExpect μ f ≤
      Real.exp ε * pmfExpect ν (fun r => max (f r) 0) -
        Real.exp (-ε) * pmfExpect ν (fun r => max (-f r) 0) +
        (1 + Real.exp (-ε)) * B * δ.toReal := by
  let M2 : Bool → PMF R := fun b => if b then μ else ν
  have hDP2 : IsDifferentiallyPrivate (fun b₁ b₂ : Bool => b₁ ≠ b₂) M2 ε δ := by
    intro b₁ b₂ hne S
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · simpa [M2] using h2 S
    · simpa [M2] using h1 S
    · exact absurd rfl hne
  have hnonneg_bound (ρ σ : PMF R) (hDP_dir : ∀ g : R → ℝ≥0∞, (∀ r, g r ≤ 1) →
      ∑' r, ρ r * g r ≤ ENNReal.ofReal (Real.exp ε) * ∑' r, σ r * g r + δ)
      (u : R → ℝ) (hu0 : ∀ r, 0 ≤ u r)
      (hu_ρ : ∀ r ∈ ρ.support, u r ≤ B) (hu_σ : ∀ r ∈ σ.support, u r ≤ B) :
      pmfExpect ρ u ≤ Real.exp ε * pmfExpect σ u + B * δ.toReal := by
    rcases eq_or_lt_of_le hB with rfl | hBpos
    · have hρ0 : pmfExpect ρ u = 0 := by
        rw [pmfExpect_congr_support ρ (g := fun _ => 0) fun r hr =>
          le_antisymm (hu_ρ r hr) (hu0 r), pmfExpect_const]
      have hσ0 : pmfExpect σ u = 0 := by
        rw [pmfExpect_congr_support σ (g := fun _ => 0) fun r hr =>
          le_antisymm (hu_σ r hr) (hu0 r), pmfExpect_const]
      rw [hρ0, hσ0]
      simp
    · let g : R → ℝ≥0∞ := fun r => min 1 (ENNReal.ofReal (u r / B))
      have hstep := hDP_dir g fun _ => min_le_left _ _
      have hsum_eq (τ : PMF R) (hu_τ : ∀ r ∈ τ.support, u r ≤ B) :
          (∑' r, τ r * g r).toReal = pmfExpect τ u / B := by
        rw [ENNReal.tsum_toReal_eq fun r =>
          ENNReal.mul_ne_top (τ.apply_ne_top r)
            (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))]
        have hdiv : pmfExpect τ u / B = pmfExpect τ (fun r => u r / B) := by
          rw [div_eq_inv_mul, ← pmfExpect_const_mul]
          congr 1 with r; ring
        rw [hdiv, pmfExpect_eq_tsum]
        refine tsum_congr fun r => ?_
        by_cases hr : r ∈ τ.support
        · have hle1 : ENNReal.ofReal (u r / B) ≤ 1 := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal ((div_le_one hBpos).mpr (hu_τ r hr))
          rw [min_eq_right hle1, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (div_nonneg (hu0 r) hBpos.le)]
        · rw [(τ.apply_eq_zero_iff r).mpr hr, zero_mul, ENNReal.toReal_zero, zero_mul]
      have hR_ne_top : ENNReal.ofReal (Real.exp ε) * (∑' r, σ r * g r) ≠ ⊤ := by
        refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
        calc
          ∑' r, σ r * g r ≤ ∑' r, σ r * 1 := tsum_le_tsum fun r =>
            mul_le_mul_right (min_le_left _ _) _
          _ = 1 := by simp [σ.tsum_coe]
      have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hR_ne_top, hδ_top⟩) hstep
      rw [ENNReal.toReal_add hR_ne_top hδ_top, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.exp_pos ε).le, hsum_eq ρ hu_ρ, hsum_eq σ hu_σ] at hreal
      have hmul := (mul_le_mul_iff_right₀ hBpos).mpr hreal
      have hcancelL : B * (pmfExpect ρ u / B) = pmfExpect ρ u := by field_simp
      have hcancelR : B * (Real.exp ε * (pmfExpect σ u / B) + δ.toReal) =
          Real.exp ε * pmfExpect σ u + B * δ.toReal := by field_simp
      linarith
  have hpos := hnonneg_bound μ ν
    (fun g hg => hDP2.tsum_mul_le (x := true) (y := false) (by decide) hg)
    (fun r => max (f r) 0) (fun _ => le_max_right _ _)
    (fun r hr => max_le ((le_abs_self _).trans (hf_μ r hr)) hB)
    (fun r hr => max_le ((le_abs_self _).trans (hf_ν r hr)) hB)
  have hneg := hnonneg_bound ν μ
    (fun g hg => hDP2.tsum_mul_le (x := false) (y := true) (by decide) hg)
    (fun r => max (-f r) 0) (fun _ => le_max_right _ _)
    (fun r hr => max_le ((neg_le_abs _).trans (hf_ν r hr)) hB)
    (fun r hr => max_le ((neg_le_abs _).trans (hf_μ r hr)) hB)
  have hneg_scaled :
      Real.exp (-ε) * pmfExpect ν (fun r => max (-f r) 0) - Real.exp (-ε) * B * δ.toReal ≤
        pmfExpect μ (fun r => max (-f r) 0) := by
    have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos (-ε)).le
    have hinv : Real.exp (-ε) * Real.exp ε = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hsimp :
        Real.exp (-ε) * (Real.exp ε * pmfExpect μ (fun r => max (-f r) 0) + B * δ.toReal) =
          pmfExpect μ (fun r => max (-f r) 0) + Real.exp (-ε) * B * δ.toReal := by
      calc
        Real.exp (-ε) * (Real.exp ε * pmfExpect μ (fun r => max (-f r) 0) + B * δ.toReal)
            = (Real.exp (-ε) * Real.exp ε) * pmfExpect μ (fun r => max (-f r) 0) +
                Real.exp (-ε) * B * δ.toReal := by ring
        _ = pmfExpect μ (fun r => max (-f r) 0) + Real.exp (-ε) * B * δ.toReal := by
              rw [hinv, one_mul]
    linarith
  have hdecomp : pmfExpect μ f =
      pmfExpect μ (fun r => max (f r) 0) - pmfExpect μ (fun r => max (-f r) 0) := by
    let fc : R → ℝ := fun r => max (-B) (min B (f r))
    have hf_eq : pmfExpect μ f = pmfExpect μ fc :=
      pmfExpect_congr_support μ fun r hr => (clamp_eq_self_of_abs_le (hf_μ r hr)).symm
    have hpos_eq : pmfExpect μ (fun r => max (f r) 0) = pmfExpect μ (fun r => max (fc r) 0) :=
      pmfExpect_congr_support μ fun r hr => by
        dsimp only [fc]; rw [clamp_eq_self_of_abs_le (hf_μ r hr)]
    have hneg_eq : pmfExpect μ (fun r => max (-f r) 0) = pmfExpect μ (fun r => max (-fc r) 0) :=
      pmfExpect_congr_support μ fun r hr => by
        dsimp only [fc]; rw [clamp_eq_self_of_abs_le (hf_μ r hr)]
    rw [hf_eq, hpos_eq, hneg_eq, ← pmfExpect_sub μ (Bf := B) (Bg := B)
      (fun r => by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans (abs_clamp_le hB)) hB)
      (fun r => by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le ((neg_le_abs _).trans (abs_clamp_le hB)) hB)]
    congr 1 with r
    rcases le_total 0 (fc r) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  linarith

/-! ### Independent Resample Zero-Mean and Second-Moment Bound -/

/-- For a fixed `r : Fin d → ℝ` and `p ∈ [1/3, 2/3]^d`, the fingerprinting score on an independent
draw `x ~ P_p` has mean zero. -/
theorem fpScore_indep_mean_zero {d : ℕ} {p : Fin d → ℝ} (hp : InMiddleCube d p) (r : Fin d → ℝ) :
    pmfExpect (bernoulliProduct p hp.inUnitCube) (fun x => fpScore p x r) = 0 := by
  rw [pmfExpect_eq_sum, bernoulliProduct_eq_pi]
  simp_rw [fpScore_eq_sum]
  rw [Cslib.Probability.PMF.sum_pi_mul_sum (fun j => bernoulliPMF (p j) (hp.inUnitCube j))
    (fun j b => (r j - p j) * (((if b then (1 : ℝ) else 0) - p j) / (p j * (1 - p j))))]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Fintype.sum_bool, bernoulliPMF_toReal_true, bernoulliPMF_toReal_false]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- For a fixed `r : Fin d → ℝ` and `p ∈ [1/3, 2/3]^d`, the second moment of `fpScore p x r` over
an independent draw `x ~ P_p` is at most `(9 / 2) * ‖r - p‖₂²`. -/
theorem fpScore_indep_sq_expect_le {d : ℕ} {p : Fin d → ℝ} (hp : InMiddleCube d p)
    (r : Fin d → ℝ) :
    pmfExpect (bernoulliProduct p hp.inUnitCube) (fun x => (fpScore p x r) ^ 2) ≤
      (9 / 2 : ℝ) * l2DistSq r p := by
  rw [pmfExpect_eq_sum, bernoulliProduct_eq_pi]
  let term (j : Fin d) (b : Bool) : ℝ :=
    (r j - p j) * (((if b then (1 : ℝ) else 0) - p j) / (p j * (1 - p j)))
  have hsq (x : Fin d → Bool) :
      (fpScore p x r) ^ 2 = ∑ j : Fin d, ∑ k : Fin d, term j (x j) * term k (x k) := by
    rw [fpScore_eq_sum, sq, Finset.sum_mul_sum]
  simp_rw [hsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have houter :
      ∑ j : Fin d, ∑ x : Fin d → Bool, ∑ k : Fin d,
          (Cslib.Probability.PMF.pi (fun l => bernoulliPMF (p l) (hp.inUnitCube l)) x).toReal *
            (term j (x j) * term k (x k)) =
      ∑ j : Fin d, ∑ k : Fin d, ∑ x : Fin d → Bool,
          (Cslib.Probability.PMF.pi (fun l => bernoulliPMF (p l) (hp.inUnitCube l)) x).toReal *
            (term j (x j) * term k (x k)) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [houter]
  have hcross (j k : Fin d) (hjk : j ≠ k) :
      ∑ x : Fin d → Bool,
        (Cslib.Probability.PMF.pi (fun l => bernoulliPMF (p l) (hp.inUnitCube l)) x).toReal *
          (term j (x j) * term k (x k)) = 0 := by
    have hpi (x : Fin d → Bool) :
        (Cslib.Probability.PMF.pi (fun l => bernoulliPMF (p l) (hp.inUnitCube l)) x).toReal *
          (term j (x j) * term k (x k)) =
        ∏ l : Fin d, (bernoulliPMF (p l) (hp.inUnitCube l) (x l)).toReal *
          (if l = j then term j (x l) else if l = k then term k (x l) else 1) := by
      rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl,
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩),
        ite_eq_right hjk.symm, ite_eq_left rfl]
      have hrest :
          ∏ l ∈ (Finset.univ.erase j).erase k,
            (if l = j then term j (x l) else if l = k then term k (x l) else 1) = 1 :=
        Finset.prod_eq_one fun l hl => by
          have hlk := (Finset.mem_erase.mp hl).1
          have hlj := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          rw [ite_eq_right hlj, ite_eq_right hlk]
      rw [hrest, mul_one]
    simp_rw [hpi]
    rw [← Fintype.prod_sum (fun l b => (bernoulliPMF (p l) (hp.inUnitCube l) b).toReal *
      (if l = j then term j b else if l = k then term k b else 1))]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp only [↓reduceIte, Bool.false_eq_true, Fintype.sum_bool, bernoulliPMF_toReal_true,
      bernoulliPMF_toReal_false, term]
    ring
  have hdiag (j : Fin d) :
      ∑ x : Fin d → Bool,
        (Cslib.Probability.PMF.pi (fun l => bernoulliPMF (p l) (hp.inUnitCube l)) x).toReal *
          (term j (x j) * term j (x j)) =
      (r j - p j) ^ 2 / (p j * (1 - p j)) := by
    rw [Cslib.Probability.PMF.sum_pi_mul_eval
      (fun l => bernoulliPMF (p l) (hp.inUnitCube l)) j (fun b => term j b * term j b),
      Fintype.sum_bool, bernoulliPMF_toReal_true, bernoulliPMF_toReal_false]
    dsimp only [term]
    simp only [↓reduceIte, Bool.false_eq_true]
    have hp0 : p j ≠ 0 := by linarith [(hp j).1]
    have hp1 : 1 - p j ≠ 0 := by linarith [(hp j).2]
    field_simp
    ring
  have hdiag_sum :
      ∑ j : Fin d, ∑ k : Fin d, ∑ x : Fin d → Bool,
          (Cslib.Probability.PMF.pi (fun l => bernoulliPMF (p l) (hp.inUnitCube l)) x).toReal *
            (term j (x j) * term k (x k)) =
      ∑ j : Fin d, (r j - p j) ^ 2 / (p j * (1 - p j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · exact hdiag j
    · intro k _ hkj; exact hcross j k hkj.symm
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hdiag_sum, l2DistSq_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hden : (2 / 9 : ℝ) ≤ p j * (1 - p j) := by nlinarith [(hp j).1, (hp j).2]
  have hden_pos : 0 < p j * (1 - p j) := by linarith
  rw [div_le_iff₀ hden_pos]
  nlinarith [sq_nonneg (r j - p j)]

/-- Elementary bound `e^ε - e^{-ε} ≤ 3 * ε` for `ε ∈ [0, 1]`. -/
theorem exp_sub_exp_neg_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Real.exp ε - Real.exp (-ε) ≤ 3 * ε := by
  have h1 : Real.exp (-ε) ≥ 1 - ε := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-ε)
  have h2 : Real.exp ε ≤ 1 + 2 * ε := by
    have hconv : Real.exp ε ≤ (1 - ε) * Real.exp 0 + ε * Real.exp 1 := by
      have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
        (sub_nonneg.mpr hε1) hε0 (by ring)
      simpa using h
    have he3 : Real.exp 1 ≤ 3 := by
      have h := Real.exp_one_lt_d9
      linarith
    rw [Real.exp_zero, mul_one] at hconv
    nlinarith
  linarith

/-- Resampling symmetry for `pi`: replacing coordinate `i` of `X ~ P^{⊗ n}` by an independent draw
`x̃ ~ P` preserves the joint law of `(update X i x̃, X i)` as `(Y, ỹ) ~ P^{⊗ n} × P`. -/
theorem pi_resample_swap_expect {α : Type*} [Fintype α] {n : ℕ} (P : PMF α) (i : Fin n)
    (F : (Fin n → α) → α → ℝ) :
    ∑ X : Fin n → α, (Cslib.Probability.PMF.pi (fun _ : Fin n => P) X).toReal *
        (∑ x' : α, (P x').toReal * F (Function.update X i x') (X i)) =
      ∑ Y : Fin n → α, (Cslib.Probability.PMF.pi (fun _ : Fin n => P) Y).toReal *
        (∑ y' : α, (P y').toReal * F Y y') := by
  let swap : (Fin n → α) × α → (Fin n → α) × α :=
    fun p => (Function.update p.1 i p.2, p.1 i)
  have hinv : Function.Involutive swap := by
    rintro ⟨X, x'⟩
    dsimp only [swap]
    ext j
    · rcases eq_or_ne j i with rfl | hji
      · simp
      · simp [Function.update_of_ne hji]
    · simp
  have hwt (p : (Fin n → α) × α) :
      (Cslib.Probability.PMF.pi (fun _ : Fin n => P) p.1).toReal * (P p.2).toReal =
        (Cslib.Probability.PMF.pi (fun _ : Fin n => P) (swap p).1).toReal *
          (P (swap p).2).toReal := by
    rcases p with ⟨X, x'⟩
    dsimp only [swap]
    simp only [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (s := Finset.univ)
        (f := fun j => (P (Function.update X i x' j)).toReal) (Finset.mem_univ i),
      Function.update_self]
    have herase :
        ∏ j ∈ Finset.univ.erase i, (P (Function.update X i x' j)).toReal =
          ∏ j ∈ Finset.univ.erase i, (P (X j)).toReal :=
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [herase]
    ring
  have hprod :
      ∑ X : Fin n → α, (Cslib.Probability.PMF.pi (fun _ : Fin n => P) X).toReal *
          (∑ x' : α, (P x').toReal * F (Function.update X i x') (X i)) =
      ∑ p : (Fin n → α) × α,
          ((Cslib.Probability.PMF.pi (fun _ : Fin n => P) (swap p).1).toReal *
            (P (swap p).2).toReal) * F (swap p).1 (swap p).2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← hwt (X, x')]
    dsimp only [swap]
    ring
  rw [hprod]
  let g : (Fin n → α) × α → ℝ := fun q =>
    ((Cslib.Probability.PMF.pi (fun _ : Fin n => P) q.1).toReal * (P q.2).toReal) * F q.1 q.2
  have hbij : ∑ p : (Fin n → α) × α, g (swap p) = ∑ q : (Fin n → α) × α, g q :=
    Fintype.sum_equiv hinv.toPerm (fun p => g (swap p)) g fun _ => rfl
  change ∑ p : (Fin n → α) × α, g (swap p) = _
  rw [hbij]
  dsimp only [g]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => by ring

/-- Average positive/negative-part simplification for an independent draw `(r, y') ~ μ × P_p` where
`r ∈ [1/3, 2/3]^d` almost surely. -/
theorem fpScore_indep_pos_neg_bound {d : ℕ} {p : Fin d → ℝ} (hp : InMiddleCube d p)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) (ρ : PMF (Fin d → ℝ))
    (hρ : ∀ r ∈ ρ.support, InMiddleCube d r) :
    let P := bernoulliProduct p hp.inUnitCube
    let ν := ρ.bind fun r => P.map (r, ·)
    Real.exp ε * pmfExpect ν (fun ry => max (fpScore p ry.2 ry.1) 0) -
        Real.exp (-ε) * pmfExpect ν (fun ry => max (-fpScore p ry.2 ry.1) 0) ≤
      4 * Real.sqrt (pmfExpect ρ (fun r => l2DistSq r p)) * ε := by
  intro P ν
  have hν_bdd : ∀ ry ∈ ν.support, |fpScore p ry.2 ry.1| ≤ (d : ℝ) := by
    intro ry hry
    rw [PMF.mem_support_bind_iff] at hry
    rcases hry with ⟨r, hr, hry⟩
    rw [PMF.mem_support_map_iff] at hry
    rcases hry with ⟨y', _, rfl⟩
    exact abs_fpScore_le_card hp (hρ r hr) y'
  have hν_zero : pmfExpect ν (fun ry => fpScore p ry.2 ry.1) = 0 := by
    dsimp only [ν]
    rw [pmfExpect_bind_of_support_bdd ρ (fun r => P.map (r, ·)) (B := (d : ℝ))
      (Nat.cast_nonneg d) (fun r hr ry hry => by
        rw [PMF.mem_support_map_iff] at hry
        rcases hry with ⟨y', _, rfl⟩
        exact abs_fpScore_le_card hp (hρ r hr) y')]
    rw [pmfExpect_congr_support ρ (g := fun _ => 0) fun r hr => ?_, pmfExpect_const]
    have hc : pmfExpect (P.map (r, ·)) (fun ry => fpScore p ry.2 ry.1) =
        pmfExpect (P.map (r, ·)) (fun ry => max (-(d : ℝ)) (min (d : ℝ) (fpScore p ry.2 ry.1))) :=
      pmfExpect_congr_support _ fun ry hry => by
        rw [PMF.mem_support_map_iff] at hry
        rcases hry with ⟨y', _, rfl⟩
        exact (clamp_eq_self_of_abs_le (abs_fpScore_le_card hp (hρ r hr) y')).symm
    rw [hc, pmfExpect_map P (r, ·) (B := (d : ℝ)) (fun _ => abs_clamp_le (Nat.cast_nonneg d)),
      pmfExpect_congr_support P fun y' _ =>
        clamp_eq_self_of_abs_le (abs_fpScore_le_card hp (hρ r hr) y')]
    exact fpScore_indep_mean_zero hp r
  have hpos_eq_neg :
      pmfExpect ν (fun ry => max (fpScore p ry.2 ry.1) 0) =
        pmfExpect ν (fun ry => max (-fpScore p ry.2 ry.1) 0) ∧
      pmfExpect ν (fun ry => max (fpScore p ry.2 ry.1) 0) =
        pmfExpect ν (fun ry => |fpScore p ry.2 ry.1|) / 2 := by
    let fc (ry : (Fin d → ℝ) × (Fin d → Bool)) : ℝ :=
      max (-(d : ℝ)) (min (d : ℝ) (fpScore p ry.2 ry.1))
    have hP : pmfExpect ν (fun ry => max (fpScore p ry.2 ry.1) 0) =
        pmfExpect ν (fun ry => max (fc ry) 0) :=
      pmfExpect_congr_support ν fun ry hry => by
        dsimp only [fc]; rw [clamp_eq_self_of_abs_le (hν_bdd ry hry)]
    have hN : pmfExpect ν (fun ry => max (-fpScore p ry.2 ry.1) 0) =
        pmfExpect ν (fun ry => max (-fc ry) 0) :=
      pmfExpect_congr_support ν fun ry hry => by
        dsimp only [fc]; rw [clamp_eq_self_of_abs_le (hν_bdd ry hry)]
    have hA : pmfExpect ν (fun ry => |fpScore p ry.2 ry.1|) = pmfExpect ν (fun ry => |fc ry|) :=
      pmfExpect_congr_support ν fun ry hry => by
        dsimp only [fc]; rw [clamp_eq_self_of_abs_le (hν_bdd ry hry)]
    have hZ : pmfExpect ν fc = 0 := by
      rw [← hν_zero]
      exact (pmfExpect_congr_support ν fun ry hry =>
        (clamp_eq_self_of_abs_le (hν_bdd ry hry)).symm).symm
    have hPosBdd : ∀ ry, |max (fc ry) 0| ≤ (d : ℝ) := fun ry => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans (abs_clamp_le (Nat.cast_nonneg d))) (Nat.cast_nonneg d)
    have hNegBdd : ∀ ry, |max (-fc ry) 0| ≤ (d : ℝ) := fun ry => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((neg_le_abs _).trans (abs_clamp_le (Nat.cast_nonneg d))) (Nat.cast_nonneg d)
    have hpt_sub : (fun ry => max (fc ry) 0 - max (-fc ry) 0) = fc := by
      funext ry
      rcases le_total 0 (fc ry) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    have hsub :
        pmfExpect ν (fun ry => max (fc ry) 0) - pmfExpect ν (fun ry => max (-fc ry) 0) = 0 := by
      rw [← pmfExpect_sub ν hPosBdd hNegBdd, hpt_sub, hZ]
    have hpt_add : (fun ry => max (fc ry) 0 + max (-fc ry) 0) = fun ry => |fc ry| := by
      funext ry
      rcases le_total 0 (fc ry) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
    have hadd : pmfExpect ν (fun ry => max (fc ry) 0) + pmfExpect ν (fun ry => max (-fc ry) 0) =
        pmfExpect ν (fun ry => |fc ry|) := by
      rw [← pmfExpect_add ν hPosBdd hNegBdd, hpt_add]
    rw [hP, hN, hA]
    constructor <;> linarith
  have habs_sq : (pmfExpect ν (fun ry => |fpScore p ry.2 ry.1|)) ^ 2 ≤
      (9 / 2 : ℝ) * pmfExpect ρ (fun r => l2DistSq r p) := by
    have hj := sq_pmfExpect_le_pmfExpect_sq_of_support_bdd ν
      (f := fun ry => |fpScore p ry.2 ry.1|) (Nat.cast_nonneg d)
      (fun ry hry => by simpa [abs_abs] using hν_bdd ry hry)
    simp_rw [sq_abs] at hj
    refine hj.trans ?_
    dsimp only [ν]
    rw [pmfExpect_bind_of_support_bdd ρ (fun r => P.map (r, ·)) (B := (d : ℝ) ^ 2)
      (sq_nonneg _) (fun r hr ry hry => by
        rw [PMF.mem_support_map_iff] at hry
        rcases hry with ⟨y', _, rfl⟩
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_fpScore_le_card hp (hρ r hr) y') 2),
      ← pmfExpect_const_mul]
    classical
    have hcongrL :
        pmfExpect ρ (fun r => pmfExpect (P.map (r, ·)) (fun ry => (fpScore p ry.2 ry.1) ^ 2)) =
        pmfExpect ρ (fun r => if r ∈ ρ.support then
          pmfExpect P (fun y' => (fpScore p y' r) ^ 2) else 0) := by
      refine pmfExpect_congr_support ρ fun r hr => ?_
      rw [ite_eq_left hr]
      have hc : pmfExpect (P.map (r, ·)) (fun ry => (fpScore p ry.2 ry.1) ^ 2) =
          pmfExpect (P.map (r, ·)) (fun ry =>
            max (-((d : ℝ) ^ 2)) (min ((d : ℝ) ^ 2) ((fpScore p ry.2 ry.1) ^ 2))) :=
        pmfExpect_congr_support _ fun ry hry => by
          rw [PMF.mem_support_map_iff] at hry
          rcases hry with ⟨y', _, rfl⟩
          refine (clamp_eq_self_of_abs_le ?_).symm
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_fpScore_le_card hp (hρ r hr) y') 2
      rw [hc, pmfExpect_map P (r, ·) (B := (d : ℝ) ^ 2) (fun _ => abs_clamp_le (sq_nonneg _))]
      exact pmfExpect_congr_support P fun y' _ => by
        refine clamp_eq_self_of_abs_le ?_
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_fpScore_le_card hp (hρ r hr) y') 2
    have hcongrR :
        pmfExpect ρ (fun r => (9 / 2 : ℝ) * l2DistSq r p) =
        pmfExpect ρ (fun r => if r ∈ ρ.support then (9 / 2 : ℝ) * l2DistSq r p else 0) :=
      pmfExpect_congr_support ρ fun r hr => (ite_eq_left hr).symm
    rw [hcongrL, hcongrR]
    refine pmfExpect_mono ρ (Bf := (d : ℝ) ^ 2) (Bg := (d : ℝ) / 2) (fun r => by
      by_cases hr : r ∈ ρ.support
      · rw [ite_eq_left hr, abs_of_nonneg (pmfExpect_nonneg _ fun _ => sq_nonneg _)]
        exact pmfExpect_le_const P (B := (d : ℝ) ^ 2) (fun y' => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_fpScore_le_card hp (hρ r hr) y') 2)
          (fun y' => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_fpScore_le_card hp (hρ r hr) y') 2)
      · rw [ite_eq_right hr, abs_zero]; positivity) (fun r => by
      by_cases hr : r ∈ ρ.support
      · rw [ite_eq_left hr, abs_of_nonneg (mul_nonneg (by norm_num) (l2DistSq_nonneg _ _))]
        have h := l2DistSq_le_div_nine_of_inMiddleCube (hρ r hr) hp
        linarith
      · rw [ite_eq_right hr, abs_zero]; positivity) fun r => by
      by_cases hr : r ∈ ρ.support
      · rw [ite_eq_left hr, ite_eq_left hr]
        exact fpScore_indep_sq_expect_le hp r
      · rw [ite_eq_right hr, ite_eq_right hr]
  have habs_le : pmfExpect ν (fun ry => |fpScore p ry.2 ry.1|) ≤
      Real.sqrt ((9 / 2 : ℝ) * pmfExpect ρ (fun r => l2DistSq r p)) :=
    Real.le_sqrt_of_sq_le habs_sq
  have habs_nonneg : 0 ≤ pmfExpect ν (fun ry => |fpScore p ry.2 ry.1|) :=
    pmfExpect_nonneg ν fun _ => abs_nonneg _
  have hsinh : Real.exp ε - Real.exp (-ε) ≤ 3 * ε := exp_sub_exp_neg_le hε.1 hε.2
  have hsqrt_const : (3 / 2 : ℝ) * Real.sqrt ((9 / 2 : ℝ) * pmfExpect ρ (fun r => l2DistSq r p)) ≤
      4 * Real.sqrt (pmfExpect ρ (fun r => l2DistSq r p)) := by
    rw [Real.sqrt_mul (by norm_num)]
    have h92 : Real.sqrt (9 / 2 : ℝ) ≤ 8 / 3 := by rw [Real.sqrt_le_iff]; norm_num
    nlinarith [Real.sqrt_nonneg (pmfExpect ρ (fun r => l2DistSq r p))]
  have h1 :
      Real.exp ε * pmfExpect ν (fun ry => max (fpScore p ry.2 ry.1) 0) -
        Real.exp (-ε) * pmfExpect ν (fun ry => max (-fpScore p ry.2 ry.1) 0) =
      (Real.exp ε - Real.exp (-ε)) * (pmfExpect ν (fun ry => |fpScore p ry.2 ry.1|) / 2) := by
    rw [← hpos_eq_neg.1, hpos_eq_neg.2]
    ring
  rw [h1]
  calc
    (Real.exp ε - Real.exp (-ε)) * (pmfExpect ν (fun ry => |fpScore p ry.2 ry.1|) / 2)
        ≤ (3 * ε) * (Real.sqrt ((9 / 2 : ℝ) * pmfExpect ρ (fun r => l2DistSq r p)) / 2) :=
          mul_le_mul hsinh (by linarith) (by positivity) (by linarith [hε.1])
    _ = ((3 / 2 : ℝ) * Real.sqrt ((9 / 2 : ℝ) * pmfExpect ρ (fun r => l2DistSq r p))) * ε := by
          ring
    _ ≤ (4 * Real.sqrt (pmfExpect ρ (fun r => l2DistSq r p))) * ε :=
          mul_le_mul_of_nonneg_right hsqrt_const hε.1

/-- Average of `G(fpScore p y' r)` over `Y ~ μX`, `y' ~ P`, `r ~ M Y` equals `pmfExpect` on the
independent pair distribution `(μX.bind M) × P`. -/
theorem sum_pi_mul_sum_pmfExpect_fpScore {d n : ℕ}
    (M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ))
    (hRange : ∀ X, ∀ r ∈ (M X).support, InMiddleCube d r)
    {p : Fin d → ℝ} (hp : InMiddleCube d p)
    (G : ℝ → ℝ) (hG : ∀ x, |x| ≤ (d : ℝ) → |G x| ≤ (d : ℝ)) :
    let P := bernoulliProduct p hp.inUnitCube
    let μX := Cslib.Probability.PMF.pi fun _ : Fin n => P
    ∑ Y : Fin n → Fin d → Bool, (μX Y).toReal *
        (∑ y' : Fin d → Bool, (P y').toReal * pmfExpect (M Y) (fun r => G (fpScore p y' r))) =
      pmfExpect ((μX.bind M).bind fun r => P.map (r, ·)) (fun ry => G (fpScore p ry.2 ry.1)) := by
  intro P μX
  classical
  have hinner (Y : Fin n → Fin d → Bool) :
      ∑ y' : Fin d → Bool, (P y').toReal * pmfExpect (M Y) (fun r => G (fpScore p y' r)) =
        pmfExpect (M Y) (fun r => ∑ y' : Fin d → Bool, (P y').toReal * G (fpScore p y' r)) := by
    have hcomm :
        pmfExpect (M Y) (fun r => ∑ y' : Fin d → Bool, (P y').toReal * G (fpScore p y' r)) =
          pmfExpect (M Y) (fun r => ∑ y' : Fin d → Bool,
            if r ∈ (M Y).support then (P y').toReal * G (fpScore p y' r) else 0) :=
      pmfExpect_congr_support (M Y) fun r hr =>
        Finset.sum_congr rfl fun _ _ => (ite_eq_left hr).symm
    rw [hcomm, pmfExpect_finset_sum (B := (d : ℝ)) _ _ _ (fun y' _ r => by
      by_cases hr : r ∈ (M Y).support
      · rw [ite_eq_left hr, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        have hP1 : (P y').toReal ≤ 1 := by
          rw [← ENNReal.toReal_one]
          exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one P y')
        exact (mul_le_mul_of_nonneg_left (hG _ (abs_fpScore_le_card hp (hRange Y r hr) y'))
          ENNReal.toReal_nonneg).trans (mul_le_of_le_one_left (Nat.cast_nonneg d) hP1)
      · rw [ite_eq_right hr, abs_zero]; positivity)]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [← pmfExpect_const_mul]
    exact (pmfExpect_congr_support (M Y) fun r hr => ite_eq_left hr).symm
  simp_rw [hinner]
  rw [← pmfExpect_eq_sum]
  rw [← pmfExpect_bind_of_support_bdd μX M (B := (d : ℝ)) (Nat.cast_nonneg d) (fun Y _ r hr => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ y' : Fin d → Bool, |(P y').toReal * G (fpScore p y' r)|
          ≤ ∑ y' : Fin d → Bool, (P y').toReal * (d : ℝ) :=
            Finset.sum_le_sum fun y' _ => by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              exact mul_le_mul_of_nonneg_left (hG _ (abs_fpScore_le_card hp (hRange Y r hr) y'))
                ENNReal.toReal_nonneg
      _ = (d : ℝ) := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul])]
  rw [pmfExpect_bind_of_support_bdd (μX.bind M) (fun r => P.map (r, ·)) (B := (d : ℝ))
    (Nat.cast_nonneg d) (fun r hr ry hry => by
      rw [PMF.mem_support_map_iff] at hry
      rcases hry with ⟨y', _, rfl⟩
      rw [PMF.mem_support_bind_iff] at hr
      rcases hr with ⟨Y, _, hYr⟩
      exact hG _ (abs_fpScore_le_card hp (hRange Y r hYr) y'))]
  refine pmfExpect_congr_support (μX.bind M) fun r hr => ?_
  rw [PMF.mem_support_bind_iff] at hr
  rcases hr with ⟨Y, _, hYr⟩
  have hmap_eq :
      pmfExpect (P.map (r, ·)) (fun ry => G (fpScore p ry.2 ry.1)) =
        pmfExpect (P.map (r, ·)) (fun ry =>
          max (-(d : ℝ)) (min (d : ℝ) (G (fpScore p ry.2 ry.1)))) :=
    pmfExpect_congr_support _ fun ry hry => by
      rw [PMF.mem_support_map_iff] at hry
      rcases hry with ⟨y', _, rfl⟩
      exact (clamp_eq_self_of_abs_le (hG _ (abs_fpScore_le_card hp (hRange Y r hYr) y'))).symm
  rw [hmap_eq, pmfExpect_map P (r, ·) (B := (d : ℝ)) (fun _ => abs_clamp_le (Nat.cast_nonneg d)),
    pmfExpect_eq_sum]
  refine Finset.sum_congr rfl fun y' _ => by
    congr 1
    exact (clamp_eq_self_of_abs_le (hG _ (abs_fpScore_le_card hp (hRange Y r hYr) y'))).symm

/-- Per-sample DP correlation upper bound for any `(ε, δ)`-DP mechanism outputting in `[1/3, 2/3]^d`
with `ε ∈ [0, 1]` and `δ ≠ ⊤`. -/
theorem fingerprinting_sample_ub {d n : ℕ}
    (M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ))
    {ε : ℝ} {δ : ℝ≥0∞} (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hδ_top : δ ≠ ⊤)
    (hDP : IsHammingDP M ε δ)
    (hRange : ∀ X, ∀ r ∈ (M X).support, InMiddleCube d r)
    (p : Fin d → ℝ) (hp : InMiddleCube d p) (i : Fin n) :
    pmfExpect (Cslib.Probability.PMF.pi fun _ : Fin n => bernoulliProduct p hp.inUnitCube)
        (fun X => pmfExpect (M X) (fun r => fpScore p (X i) r)) ≤
      4 * Real.sqrt (fpExpectedMSE M p) * ε + 2 * (d : ℝ) * δ.toReal := by
  let P := bernoulliProduct p hp.inUnitCube
  let μX := Cslib.Probability.PMF.pi fun _ : Fin n => P
  have hstep (X : Fin n → Fin d → Bool) (x' : Fin d → Bool) :
      pmfExpect (M X) (fun r => fpScore p (X i) r) ≤
        Real.exp ε * pmfExpect (M (Function.update X i x')) (fun r => max (fpScore p (X i) r) 0) -
        Real.exp (-ε) *
          pmfExpect (M (Function.update X i x')) (fun r => max (-fpScore p (X i) r) 0) +
        (1 + Real.exp (-ε)) * (d : ℝ) * δ.toReal := by
    have hadj : HammingAdjacent X (Function.update X i x') := hammingAdjacent_update X i x'
    exact dp_expect_sub_le_of_support_bdd hδ_top (hDP hadj) (hDP hadj.symm)
      (Nat.cast_nonneg d) (fun r hr => abs_fpScore_le_card hp (hRange X r hr) (X i))
      (fun r hr => abs_fpScore_le_card hp (hRange _ r hr) (X i))
  have havg :
      pmfExpect μX (fun X => pmfExpect (M X) (fun r => fpScore p (X i) r)) ≤
        Real.exp ε * (∑ Y : Fin n → Fin d → Bool, (μX Y).toReal *
          (∑ y' : Fin d → Bool, (P y').toReal *
            pmfExpect (M Y) (fun r => max (fpScore p y' r) 0))) -
        Real.exp (-ε) * (∑ Y : Fin n → Fin d → Bool, (μX Y).toReal *
          (∑ y' : Fin d → Bool, (P y').toReal *
            pmfExpect (M Y) (fun r => max (-fpScore p y' r) 0))) +
        (1 + Real.exp (-ε)) * (d : ℝ) * δ.toReal := by
    rw [pmfExpect_eq_sum]
    have hL : ∑ X : Fin n → Fin d → Bool, (μX X).toReal *
        pmfExpect (M X) (fun r => fpScore p (X i) r) =
        ∑ X : Fin n → Fin d → Bool, (μX X).toReal *
          ∑ x' : Fin d → Bool, (P x').toReal * pmfExpect (M X) (fun r => fpScore p (X i) r) := by
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    rw [hL]
    calc
      ∑ X : Fin n → Fin d → Bool, (μX X).toReal *
          ∑ x' : Fin d → Bool, (P x').toReal * pmfExpect (M X) (fun r => fpScore p (X i) r)
          ≤ ∑ X : Fin n → Fin d → Bool, (μX X).toReal *
              ∑ x' : Fin d → Bool, (P x').toReal *
                (Real.exp ε *
                    pmfExpect (M (Function.update X i x')) (fun r => max (fpScore p (X i) r) 0) -
                  Real.exp (-ε) *
                    pmfExpect (M (Function.update X i x')) (fun r => max (-fpScore p (X i) r) 0) +
                  (1 + Real.exp (-ε)) * (d : ℝ) * δ.toReal) :=
            Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left (hstep X x')
                ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
      _ = Real.exp ε * (∑ X : Fin n → Fin d → Bool, (μX X).toReal *
              ∑ x' : Fin d → Bool, (P x').toReal *
                pmfExpect (M (Function.update X i x')) (fun r => max (fpScore p (X i) r) 0)) -
          Real.exp (-ε) * (∑ X : Fin n → Fin d → Bool, (μX X).toReal *
              ∑ x' : Fin d → Bool, (P x').toReal *
                pmfExpect (M (Function.update X i x')) (fun r => max (-fpScore p (X i) r) 0)) +
          (1 + Real.exp (-ε)) * (d : ℝ) * δ.toReal := by
            simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul, Finset.mul_sum]
            have hpull (c : ℝ) (G : (Fin n → Fin d → Bool) → (Fin d → Bool) → ℝ) :
                ∑ X : Fin n → Fin d → Bool, ∑ x' : Fin d → Bool,
                    (μX X).toReal * ((P x').toReal * (c * G X x')) =
                  ∑ X : Fin n → Fin d → Bool, ∑ x' : Fin d → Bool,
                    c * ((μX X).toReal * ((P x').toReal * G X x')) :=
              Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun x' _ => by ring
            rw [hpull, hpull]
      _ = _ := by
            rw [pi_resample_swap_expect P i (fun Y y' =>
                  pmfExpect (M Y) (fun r => max (fpScore p y' r) 0)),
                pi_resample_swap_expect P i (fun Y y' =>
                  pmfExpect (M Y) (fun r => max (-fpScore p y' r) 0))]
  rw [sum_pi_mul_sum_pmfExpect_fpScore M hRange hp (fun x => max x 0) (fun x hx => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans hx) (Nat.cast_nonneg d)),
    sum_pi_mul_sum_pmfExpect_fpScore M hRange hp (fun x => max (-x) 0) (fun x hx => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((neg_le_abs _).trans hx) (Nat.cast_nonneg d))] at havg
  have hmain := fpScore_indep_pos_neg_bound hp hε (μX.bind M) fun r hr => by
    rw [PMF.mem_support_bind_iff] at hr
    rcases hr with ⟨Y, _, hYr⟩
    exact hRange Y r hYr
  rw [← fpExpectedMSE_of_inMiddleCube M hp] at hmain
  have hexp_neg_le : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hε.1])
  have hterm2 : (1 + Real.exp (-ε)) * (d : ℝ) * δ.toReal ≤ 2 * (d : ℝ) * δ.toReal := by
    have hdδ : 0 ≤ (d : ℝ) * δ.toReal := mul_nonneg (Nat.cast_nonneg d) ENNReal.toReal_nonneg
    nlinarith
  linarith

/-! ### Proposition 3.3 (Lemma 6.2 of Kamath–Li–Singhal–Ullman, COLT 2019) -/

/-- Proposition 3.3 (`\label{prop:fingerprinting}`, Lemma 6.2 of [KLSU19]), multiplicative form:
every `(ε, δ)`-DP mechanism `M : ({0, 1}^d)^n → PMF ([1/3, 2/3]^d)` with `ε ∈ [0, 1]`,
`n * δ ≤ 1 / 16`, and worst-case MSE `≤ α² ≤ d / 720` over all `p ∈ [1/3, 2/3]^d` satisfies
`d / 32 ≤ n * α * ε`. -/
theorem fingerprinting_lower_bound_mse {d n : ℕ} {α ε : ℝ} {δ : ℝ≥0∞}
    (hα0 : 0 ≤ α) (hα_ub : α ^ 2 ≤ (d : ℝ) / 720)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hδ_top : δ ≠ ⊤) (hδ : (n : ℝ) * δ.toReal ≤ 1 / 16)
    (M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ))
    (hDP : IsHammingDP M ε δ)
    (hRange : ∀ X, ∀ r ∈ (M X).support, InMiddleCube d r)
    (hMSE : ∀ (p : Fin d → ℝ) (hp : InMiddleCube d p),
      pmfExpect ((Cslib.Probability.PMF.pi (fun _ : Fin n =>
        bernoulliProduct p hp.inUnitCube)).bind M) (fun r => l2DistSq r p) ≤ α ^ 2) :
    (d : ℝ) / 32 ≤ (n : ℝ) * α * ε := by
  have hMSE_clamp (p : Fin d → ℝ) : fpExpectedMSE M p ≤ α ^ 2 := by
    have hq := clampToThirdTwoThirds_inMiddleCube p
    rw [← fpExpectedMSE_clampToThirdTwoThirds M p, fpExpectedMSE_of_inMiddleCube M hq]
    exact hMSE _ hq
  have hScore_ub (p : Fin d → ℝ) :
      fpExpectedScore M p ≤ (n : ℝ) * (4 * α * ε + 2 * (d : ℝ) * δ.toReal) := by
    set q := clampToThirdTwoThirds p
    have hq := clampToThirdTwoThirds_inMiddleCube p
    rw [← fpExpectedScore_clampToThirdTwoThirds M p, fpExpectedScore_of_inMiddleCube M hq]
    let μX := Cslib.Probability.PMF.pi fun _ : Fin n => bernoulliProduct q hq.inUnitCube
    have hsum_i :
        pmfExpect μX (fun X => pmfExpect (M X) (fun r => fpTotalScore q X r)) =
          ∑ i : Fin n, pmfExpect μX (fun X => pmfExpect (M X) (fun r => fpScore q (X i) r)) := by
      have hinner (X : Fin n → Fin d → Bool) :
          pmfExpect (M X) (fun r => fpTotalScore q X r) =
            ∑ i : Fin n, pmfExpect (M X) (fun r => fpScore q (X i) r) := by
        classical
        simp_rw [fpTotalScore_eq_sum]
        have hc :
            pmfExpect (M X) (fun r => ∑ i : Fin n, fpScore q (X i) r) =
              pmfExpect (M X) (fun r => ∑ i : Fin n,
                if r ∈ (M X).support then fpScore q (X i) r else 0) :=
          pmfExpect_congr_support (M X) fun r hr =>
            Finset.sum_congr rfl fun _ _ => (ite_eq_left hr).symm
        rw [hc, pmfExpect_finset_sum (B := (d : ℝ)) _ _ _ (fun i _ r => by
          by_cases hr : r ∈ (M X).support
          · rw [ite_eq_left hr]
            exact abs_fpScore_le_card hq (hRange X r hr) (X i)
          · rw [ite_eq_right hr, abs_zero]; positivity)]
        refine Finset.sum_congr rfl fun _ _ =>
          pmfExpect_congr_support (M X) fun r hr => ite_eq_left hr
      simp_rw [hinner, pmfExpect_eq_sum, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum_i]
    calc
      ∑ i : Fin n, pmfExpect μX (fun X => pmfExpect (M X) (fun r => fpScore q (X i) r))
          ≤ ∑ _i : Fin n, (4 * α * ε + 2 * (d : ℝ) * δ.toReal) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hi := fingerprinting_sample_ub M hε hδ_top hDP hRange q hq i
            have hsqrt : Real.sqrt (fpExpectedMSE M q) ≤ α := by
              rw [Real.sqrt_le_iff]
              exact ⟨hα0, hMSE_clamp q⟩
            have h4 : 4 * Real.sqrt (fpExpectedMSE M q) * ε ≤ 4 * α * ε := by
              nlinarith [hε.1]
            linarith
      _ = (n : ℝ) * (4 * α * ε + 2 * (d : ℝ) * δ.toReal) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hLB := fingerprinting_correlation_lb M hRange
  have hIntMSE : ∫ p, fpExpectedMSE M p ∂priorPi d ≤ α ^ 2 := by
    have h := MeasureTheory.integral_mono (integrable_fpExpectedMSE M hRange)
      (integrable_const (α ^ 2)) hMSE_clamp
    simpa [integral_const, probReal_univ] using h
  have hIntScore :
      ∫ p, fpExpectedScore M p ∂priorPi d ≤ (n : ℝ) * (4 * α * ε + 2 * (d : ℝ) * δ.toReal) := by
    have h := MeasureTheory.integral_mono (integrable_fpExpectedScore M hRange)
      (integrable_const _) hScore_ub
    simpa [integral_const, probReal_univ] using h
  have hδd : (n : ℝ) * (2 * (d : ℝ) * δ.toReal) ≤ (d : ℝ) / 8 := by
    have : (n : ℝ) * (2 * (d : ℝ) * δ.toReal) = 2 * (d : ℝ) * ((n : ℝ) * δ.toReal) := by ring
    rw [this]
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  linarith

/-- Proposition 3.3, explicit sample-complexity form:
when `0 < α` and `0 < ε`, `n ≥ d / (32 * α * ε)`. -/
theorem fingerprinting_lower_bound_mse_div {d n : ℕ} {α ε : ℝ} {δ : ℝ≥0∞}
    (hα0 : 0 < α) (hα_ub : α ^ 2 ≤ (d : ℝ) / 720)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ_top : δ ≠ ⊤) (hδ : (n : ℝ) * δ.toReal ≤ 1 / 16)
    (M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ))
    (hDP : IsHammingDP M ε δ)
    (hRange : ∀ X, ∀ r ∈ (M X).support, InMiddleCube d r)
    (hMSE : ∀ (p : Fin d → ℝ) (hp : InMiddleCube d p),
      pmfExpect ((Cslib.Probability.PMF.pi (fun _ : Fin n =>
        bernoulliProduct p hp.inUnitCube)).bind M) (fun r => l2DistSq r p) ≤ α ^ 2) :
    (d : ℝ) / (32 * α * ε) ≤ (n : ℝ) := by
  have h := fingerprinting_lower_bound_mse hα0.le hα_ub ⟨hε0.le, hε1⟩ hδ_top hδ M hDP hRange hMSE
  rw [div_le_iff₀ (by positivity)]
  linarith

end Papers.arxiv_2402_00267
