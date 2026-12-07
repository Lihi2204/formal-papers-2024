module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michail Fasoulakis, Konstantinos Varsos,
   Apostolos Traganitis, "Revisit the Arimoto-Blahut algorithm: New Analysis with
   Approximation", arXiv:2407.06013 (v6), https://arxiv.org/abs/2407.06013v6. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06013.ApproxAnalysis
public import Papers.arxiv_2407_06013.LiteratureRates

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Exact-Solution Convergence Analysis and Global Inverse-Exponential Rates

Formalization of Section 4 (`\label{Exact solutions}`, `main.tex:365-478`) of `arXiv:2407.06013v6`
(*Revisit the Arimoto-Blahut algorithm: New Analysis with Approximation*):

1. **Fact 1 (`fact1_kl_convex_in_output`, `fact1_output_support_subset_of_interior`,
   `fact1_kl_convex_in_input`, `fact1_kl_convex_in_input_of_interior`)**: convexity of
   `q ↦ D_KL(q* ‖ q)` in the output distribution and of `p ↦ D_KL(p* W ‖ p W)` in the input
   distribution under output-support dominance (in particular on `interiorSimplex X`).
2. **Lemma 3 (`lemma3_max_kl_on_ball`)**: on any closed $\ell_1$-ball `simplexBall p_star ρ ⊆
   optimalInputSet W` (`0 ≤ ρ`), output uniqueness forces `D_KL(p* W ‖ p W) = 0` identically on
   the ball, so its maximum `ξ` equals `0` and is attained at a boundary point `p_bd` (with
   `pmfL1Dist p_star p_bd = ρ` whenever the complement is nonempty).
3. **Corollary 2 (`cor2_kl_lt_xi_optimal`, `cor2_kl_lt_xi_optimal_of_interior`)**: strict
   inequality `D_KL(p* W ‖ p W) < ξ` under output-support dominance (e.g. `p ∈ interiorSimplex X`)
   forces `p ∈ simplexBall p_star ρ ∧ p ∈ optimalInputSet W` (vacuously, as `ξ = 0`).
4. **Theorem 6 (`simplexBall_subset_optimalInputSet_const_channel`,
   `thm6_exact_convergence_positive_ball`)**: any positive-radius ball `simplexBall p_star ρ ⊆
   optimalInputSet W` (`0 < ρ`) forces `W x = channelOutputPMF p_star W` for all `x`, zero
   capacity, and `optimalInputSet W = Set.univ`, so uniform initialization stays at `p₀` with
   `abError = 0` and `HasInverseExponentialRate · 0`.
5. **Repaired Corollaries 3 & 4 (`cor3_approx_kl_hitting`, `cor4_approx_norm_hitting`)**: assuming
   uniqueness `optimalInputSet W = {p_star}`, for every `δ > 0` there exist `ε > 0`, `c > 1`, and a
   first hitting step `t⁰ : ℕ` where `D_KL(p* ‖ p^{t⁰}) < δ`, `pmfL1Dist (p^{t⁰}) p* < δ`, and
   `pmfRNormDist r (p^{t⁰}) p* < δ` (`r ≥ 1`), with inverse-exponential bounds `log |X| / c^t` on
   `abError` and `D_KL(p* ‖ p^t)` and `√(2 * log |X|) / (√c)^t` on `pmfL1Dist` for all `t < t⁰`.
6. **Theorems 7 & 8 (`thm7_unique_interior_global_exponential`,
   `thm8_unique_typeII_empty_global_exponential`)**: global `HasInverseExponentialRate` and
   explicit `C / c^t` bounds for `abError`, `pmfL1Dist`, `pmfRNormDist r` (`r ≥ 1`), and
   `discreteKLDiv` from uniform initialization whenever `optimalInputSet W = {p_star}` and either
   `p_star ∈ interiorSimplex X` or `channelTypeIISet W p_star = ∅`.

## Source correspondence

In `main.tex` (`main.tex:365-478`):
- Fact 1 (`main.tex:365-367`): `fact1_kl_convex_in_output`,
  `fact1_output_support_subset_of_interior`, `fact1_kl_convex_in_input`,
  `fact1_kl_convex_in_input_of_interior`.
- Lemma `\label{lemma:boundary}` (`main.tex:369-379`): `lemma3_max_kl_on_ball`.
- Corollary `\label{corollary 1}` (`main.tex:383-386`): `cor2_kl_lt_xi_optimal`,
  `cor2_kl_lt_xi_optimal_of_interior`.
- Theorem `\label{thm: converge to exact solution in the interior}` (`main.tex:388-441`):
  `simplexBall_subset_optimalInputSet_const_channel`, `thm6_exact_convergence_positive_ball`.
- Corollaries `\label{Corollary:3}` and `\label{Corollary:4}` (`main.tex:449-458`):
  `cor3_approx_kl_hitting`, `cor4_approx_norm_hitting`.
- Theorem `\label{thm:new Nakagawa}` (`main.tex:462-469`):
  `thm7_unique_interior_global_exponential`.
- Theorem `\label{thm:new AB}` (`main.tex:472-478`):
  `thm8_unique_typeII_empty_global_exponential`.

## Formalization notes

See `Papers/arxiv_2407_06013/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2407_06013/Errata.lean`:
- In Lemma 3 (`lemma:boundary`) and Corollary 2 (`corollary 1`), output uniqueness across
  `optimalInputSet W` forces `ξ = 0`, making the strict inequality `D_KL(p* W ‖ p W) < ξ`
  vacuous under the output-support guard (`erratum2_xi_always_zero`,
  `erratum2_corollary1_zero_kl_not_optimal`).
- In Theorem 6 (`thm: converge to exact solution in the interior`), any positive ball
  `simplexBall p_star ρ ⊆ optimalInputSet W` collapses `W` to a constant-row zero-capacity
  channel (`simplexBall_subset_optimalInputSet_const_channel`), so `p₀ := PMF.uniformFintype X` is
  already optimal at `t = 0`. Since `PMF X` carries no `TopologicalSpace` instance, convergence of
  the sequence in Theorem 6 is expressed via `arimotoBlahutSeq W p₀ t = p₀` and `pmfL1Dist`
  convergence to `0`.
- In Corollaries 3 and 4 (`Corollary:3`, `Corollary:4`), the missing uniqueness hypothesis
  `optimalInputSet W = {p_star}` is required (`erratum3_cor3_cor4_fail_without_uniqueness`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Asymptotics Filter InformationTheory ProbabilityTheory Set

namespace Papers.arxiv_2407_06013

/-! ### Private geometric and asymptotic helpers -/

section Helpers

private lemma mix_toReal_apply {α : Type*} {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF α)
    (x : α) : (p.mix hab q x).toReal = (a : ℝ) * (p x).toReal + (b : ℝ) * (q x).toReal := by
  rw [PMF.mix_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p.apply_ne_top x))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (q.apply_ne_top x)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

private lemma pmfL1Dist_mix_left {α : Type*} [Fintype α] {a b : ℝ≥0} (hab : a + b = 1)
    (p q : PMF α) : pmfL1Dist p (p.mix hab q) = (b : ℝ) * pmfL1Dist p q := by
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  rw [pmfL1Dist_def, pmfL1Dist_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mix_toReal_apply hab]
  have hdiff : (p x).toReal - ((a : ℝ) * (p x).toReal + (b : ℝ) * (q x).toReal) =
      (b : ℝ) * ((p x).toReal - (q x).toReal) := by
    have h1 : (p x).toReal = ((a : ℝ) + (b : ℝ)) * (p x).toReal := by rw [hab_r, one_mul]
    linarith
  rw [hdiff, abs_mul, abs_of_nonneg b.coe_nonneg]

private lemma channelOutputPMF_eq_and_kl_zero_of_mem_ball {X Y : Type*} [Fintype X] [Fintype Y]
    {W : DiscreteChannel X Y} {p_star p : PMF X} (hp_opt : p_star ∈ optimalInputSet W)
    {ρ : ℝ} (hball : simplexBall p_star ρ ⊆ optimalInputSet W) (hp : p ∈ simplexBall p_star ρ) :
    channelOutputPMF p W = channelOutputPMF p_star W ∧
      discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
        (fun y ↦ (channelOutputPMF p W y).toReal) = 0 := by
  have hout : channelOutputPMF p W = channelOutputPMF p_star W :=
    channelOutputPMF_eq_of_mem_optimalInputSet (hball hp) hp_opt
  refine ⟨hout, ?_⟩
  rw [hout, discreteKLDiv_self]

private lemma sqrt_two_mul_div_pow {D c : ℝ} (hD : 0 ≤ D) (hc : 0 < c) (t : ℕ) :
    √(2 * (D / c ^ t)) = √(2 * D) / (√c) ^ t := by
  have hsqrt_pow : √(c ^ t) = (√c) ^ t := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hc.le t), ih]
  calc √(2 * (D / c ^ t))
      = √((2 * D) / c ^ t) := by ring_nf
    _ = √(2 * D) / √(c ^ t) := Real.sqrt_div (by positivity) (c ^ t)
    _ = √(2 * D) / (√c) ^ t := by rw [hsqrt_pow]

private lemma global_exp_of_prefix_suffix {u : ℕ → ℝ} (hu_nn : ∀ t : ℕ, 0 ≤ u t) {t₀ : ℕ}
    {C₁ c₁ : ℝ} (hC₁ : 0 ≤ C₁) (hc₁ : 1 < c₁) (hpre : ∀ t : ℕ, t < t₀ → u t ≤ C₁ / c₁ ^ t)
    {C₂ θ₂ : ℝ} (hC₂ : 0 ≤ C₂) (hθ₂0 : 0 ≤ θ₂) (hθ₂1 : θ₂ < 1)
    (hsuf : ∀ t : ℕ, t₀ ≤ t → u t ≤ C₂ * θ₂ ^ (t - t₀)) :
    ∃ C > 0, ∃ c : ℝ, 1 < c ∧ (∀ t : ℕ, u t ≤ C / c ^ t) ∧
      HasInverseExponentialRate u 0 := by
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁
  let θ : ℝ := max c₁⁻¹ (max (1 / 2 : ℝ) θ₂)
  have hθ_half : (1 / 2 : ℝ) ≤ θ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ_half
  have hθ_lt : θ < 1 :=
    max_lt (inv_lt_one_of_one_lt₀ hc₁) (max_lt (by norm_num) hθ₂1)
  have hc₁_inv_le : c₁⁻¹ ≤ θ := le_max_left _ _
  have hθ₂_le : θ₂ ≤ θ := le_trans (le_max_right _ _) (le_max_right _ _)
  let c : ℝ := θ⁻¹
  have hc_gt : 1 < c := (one_lt_inv₀ hθ_pos).mpr hθ_lt
  let C : ℝ := max 1 (max C₁ (C₂ / θ ^ t₀))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC₁_le : C₁ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC₂_le : C₂ / θ ^ t₀ ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hmul : ∀ t : ℕ, u t ≤ C * θ ^ t := fun t ↦ by
    by_cases ht : t < t₀
    · calc u t ≤ C₁ / c₁ ^ t := hpre t ht
        _ = C₁ * (c₁⁻¹) ^ t := by rw [div_eq_mul_inv, inv_pow]
        _ ≤ C₁ * θ ^ t := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (inv_nonneg.mpr hc₁_pos.le) hc₁_inv_le t) hC₁
        _ ≤ C * θ ^ t := mul_le_mul_of_nonneg_right hC₁_le (pow_nonneg hθ_pos.le t)
    · have hge : t₀ ≤ t := not_lt.1 ht
      have hpow_shift : θ ^ (t - t₀) = (θ ^ t₀)⁻¹ * θ ^ t := by
        have ht_eq : θ ^ t = θ ^ (t - t₀) * θ ^ t₀ := by
          rw [← pow_add, Nat.sub_add_cancel hge]
        rw [ht_eq, mul_comm (θ ^ (t - t₀)), ← mul_assoc,
          inv_mul_cancel₀ (pow_pos hθ_pos t₀).ne', one_mul]
      calc u t ≤ C₂ * θ₂ ^ (t - t₀) := hsuf t hge
        _ ≤ C₂ * θ ^ (t - t₀) := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hθ₂0 hθ₂_le (t - t₀)) hC₂
        _ = (C₂ / θ ^ t₀) * θ ^ t := by rw [hpow_shift, div_eq_mul_inv]; ring
        _ ≤ C * θ ^ t := mul_le_mul_of_nonneg_right hC₂_le (pow_nonneg hθ_pos.le t)
  have hdiv : ∀ t : ℕ, u t ≤ C / c ^ t := fun t ↦ by
    refine (hmul t).trans_eq ?_
    simp [c, div_eq_mul_inv, inv_pow]
  have hrate : HasInverseExponentialRate u 0 :=
    hasInverseExponentialRate_zero_of_le_mul_pow hu_nn hC_pos.le hθ_pos.le hθ_lt (N := 0)
      fun t _ ↦ hmul t
  exact ⟨C, hC_pos, c, hc_gt, hdiv, hrate⟩

end Helpers

/-! ### Fact 1: Convexity of output KL divergence -/

section Fact1

variable {X Y : Type*}

/-- **Fact 1 (output-space KL convexity)**: for `q_star, q₁, q₂ : PMF Y` with
`q_star.support ⊆ q₁.support` and `q_star.support ⊆ q₂.support`, and `a + b = 1`,
`D_KL(q* ‖ a q₁ + b q₂) ≤ a * D_KL(q* ‖ q₁) + b * D_KL(q* ‖ q₂)`. -/
theorem fact1_kl_convex_in_output [Fintype Y] {q_star q₁ q₂ : PMF Y}
    (h₁ : q_star.support ⊆ q₁.support) (h₂ : q_star.support ⊆ q₂.support)
    {a b : ℝ≥0} (hab : a + b = 1) :
    discreteKLDiv (fun y ↦ (q_star y).toReal) (fun y ↦ ((q₁.mix hab q₂) y).toReal) ≤
      (a : ℝ) * discreteKLDiv (fun y ↦ (q_star y).toReal) (fun y ↦ (q₁ y).toReal) +
        (b : ℝ) * discreteKLDiv (fun y ↦ (q_star y).toReal) (fun y ↦ (q₂ y).toReal) :=
  discreteKLDiv_convex_right h₁ h₂ hab

/-- Every full-support input distribution `p ∈ interiorSimplex X` induces an output distribution
dominating every channel output support: `(p_star W).support ⊆ (p W).support`. -/
theorem fact1_output_support_subset_of_interior {W : DiscreteChannel X Y} {p_star p : PMF X}
    (hp : p ∈ interiorSimplex X) :
    (channelOutputPMF p_star W).support ⊆ (channelOutputPMF p W).support := by
  intro y hy
  rw [PMF.mem_support_iff, channelOutputPMF_def, PMF.bind_apply] at hy ⊢
  intro hzero
  apply hy
  refine tsum_eq_zero_iff.mpr fun x ↦ ?_
  have hpx_ne : p x ≠ 0 :=
    (p.mem_support_iff x).1 ((mem_interiorSimplex_iff.1 hp).symm ▸ mem_univ x)
  have hprod : p x * W x y = 0 := (tsum_eq_zero_iff.1 hzero) x
  have hwy : W x y = 0 := (mul_eq_zero.1 hprod).resolve_left hpx_ne
  simp [hwy]

/-- **Fact 1 (input-space KL convexity under output-support dominance)**: for `p_star, p₁, p₂`
satisfying `(p* W).support ⊆ (p₁ W).support` and `(p* W).support ⊆ (p₂ W).support`,
`D_KL(p* W ‖ (a p₁ + b p₂) W) ≤ a * D_KL(p* W ‖ p₁ W) + b * D_KL(p* W ‖ p₂ W)`. -/
theorem fact1_kl_convex_in_input [Fintype Y] {W : DiscreteChannel X Y} {p_star p₁ p₂ : PMF X}
    (h₁ : (channelOutputPMF p_star W).support ⊆ (channelOutputPMF p₁ W).support)
    (h₂ : (channelOutputPMF p_star W).support ⊆ (channelOutputPMF p₂ W).support)
    {a b : ℝ≥0} (hab : a + b = 1) :
    discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
        (fun y ↦ (channelOutputPMF (p₁.mix hab p₂) W y).toReal) ≤
      (a : ℝ) * discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
          (fun y ↦ (channelOutputPMF p₁ W y).toReal) +
        (b : ℝ) * discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
          (fun y ↦ (channelOutputPMF p₂ W y).toReal) := by
  rw [channelOutputPMF_mix_left hab p₁ p₂ W]
  exact fact1_kl_convex_in_output h₁ h₂ hab

/-- **Fact 1 (input-space KL convexity on `interiorSimplex X`)**: for any `p₁, p₂ ∈ interiorSimplex
X`, `p ↦ D_KL(p* W ‖ p W)` is convex on convex combinations of `p₁` and `p₂`. -/
theorem fact1_kl_convex_in_input_of_interior [Fintype Y] {W : DiscreteChannel X Y}
    {p_star p₁ p₂ : PMF X} (hp₁ : p₁ ∈ interiorSimplex X) (hp₂ : p₂ ∈ interiorSimplex X)
    {a b : ℝ≥0} (hab : a + b = 1) :
    discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
        (fun y ↦ (channelOutputPMF (p₁.mix hab p₂) W y).toReal) ≤
      (a : ℝ) * discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
          (fun y ↦ (channelOutputPMF p₁ W y).toReal) +
        (b : ℝ) * discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
          (fun y ↦ (channelOutputPMF p₂ W y).toReal) :=
  fact1_kl_convex_in_input (fact1_output_support_subset_of_interior hp₁)
    (fact1_output_support_subset_of_interior hp₂) hab

end Fact1

/-! ### Lemma 3, Corollary 2, and Theorem 6 -/

section BallAndTheorem6

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Lemma 3 (`lemma:boundary`)**: on any closed ball `simplexBall p_star ρ ⊆ optimalInputSet W`
(`0 ≤ ρ`, `p_star ∈ optimalInputSet W`), the maximum `ξ` of `p ↦ D_KL(p* W ‖ p W)` over
`simplexBall p_star ρ` exists, equals `0`, and is attained at a point `p_bd ∈ simplexBall p_star ρ`
satisfying `pmfL1Dist p_star p_bd = ρ` whenever `(simplexBall p_star ρ)ᶜ.Nonempty`. -/
theorem lemma3_max_kl_on_ball {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hball : simplexBall p_star ρ ⊆ optimalInputSet W) :
    ∃ ξ : ℝ,
      IsGreatest
        ((fun p ↦ discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
          (fun y ↦ (channelOutputPMF p W y).toReal)) '' simplexBall p_star ρ) ξ ∧
        ξ = 0 ∧
        ∃ p_bd ∈ simplexBall p_star ρ,
          discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
            (fun y ↦ (channelOutputPMF p_bd W y).toReal) = ξ ∧
          ((simplexBall p_star ρ)ᶜ.Nonempty → pmfL1Dist p_star p_bd = ρ) := by
  have hpoint : ∀ p ∈ simplexBall p_star ρ,
      discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
        (fun y ↦ (channelOutputPMF p W y).toReal) = 0 := fun p hp ↦
    (channelOutputPMF_eq_and_kl_zero_of_mem_ball hp_opt hball hp).2
  have hgreat : IsGreatest
      ((fun p ↦ discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
        (fun y ↦ (channelOutputPMF p W y).toReal)) '' simplexBall p_star ρ) 0 := by
    refine ⟨⟨p_star, self_mem_simplexBall p_star hρ,
      hpoint p_star (self_mem_simplexBall p_star hρ)⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (hpoint p hp).le
  refine ⟨0, hgreat, rfl, ?_⟩
  by_cases hne : (simplexBall p_star ρ)ᶜ.Nonempty
  · obtain ⟨q, hq⟩ := hne
    have hq_gt : ρ < pmfL1Dist p_star q := by
      simpa [mem_simplexBall_iff] using hq
    have hdist_pos : 0 < pmfL1Dist p_star q := hρ.trans_lt hq_gt
    let b_real : ℝ := ρ / pmfL1Dist p_star q
    have hb_nn : 0 ≤ b_real := div_nonneg hρ hdist_pos.le
    have hb_lt_one : b_real < 1 := (div_lt_one hdist_pos).2 hq_gt
    let b : ℝ≥0 := ⟨b_real, hb_nn⟩
    let a : ℝ≥0 := 1 - b
    have hab : a + b = 1 := tsub_add_cancel_of_le hb_lt_one.le
    let p_bd : PMF X := p_star.mix hab q
    have hdist_bd : pmfL1Dist p_star p_bd = ρ := by
      rw [pmfL1Dist_mix_left hab]
      exact div_mul_cancel₀ ρ hdist_pos.ne'
    have hp_bd_mem : p_bd ∈ simplexBall p_star ρ := by
      rw [mem_simplexBall_iff, hdist_bd]
    exact ⟨p_bd, hp_bd_mem, hpoint p_bd hp_bd_mem, fun _ ↦ hdist_bd⟩
  · exact ⟨p_star, self_mem_simplexBall p_star hρ,
      hpoint p_star (self_mem_simplexBall p_star hρ), fun h ↦ absurd h hne⟩

/-- **Corollary 2 (`corollary 1`, general support-dominance form)**: under the assumptions of
Lemma 3, if `(p* W).support ⊆ (p W).support` and `D_KL(p* W ‖ p W) < ξ`, then
`p ∈ simplexBall p_star ρ ∧ p ∈ optimalInputSet W`. Note that `ξ = 0` makes `< ξ` vacuous under the
support guard (see `Papers/arxiv_2407_06013/Errata.lean`). -/
theorem cor2_kl_lt_xi_optimal {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hball : simplexBall p_star ρ ⊆ optimalInputSet W) {ξ : ℝ}
    (hξ : IsGreatest
      ((fun p ↦ discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
        (fun y ↦ (channelOutputPMF p W y).toReal)) '' simplexBall p_star ρ) ξ)
    {p : PMF X}
    (hsupp : (channelOutputPMF p_star W).support ⊆ (channelOutputPMF p W).support)
    (hlt : discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
      (fun y ↦ (channelOutputPMF p W y).toReal) < ξ) :
    p ∈ simplexBall p_star ρ ∧ p ∈ optimalInputSet W := by
  obtain ⟨ξ₀, hξ₀, hξ₀_eq, _⟩ := lemma3_max_kl_on_ball hp_opt hρ hball
  have hξ0 : ξ = 0 := (hξ.unique hξ₀).trans hξ₀_eq
  have hkl_nn : 0 ≤ discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
      (fun y ↦ (channelOutputPMF p W y).toReal) := discreteKLDiv_input_nonneg hsupp
  exact absurd (hlt.trans_eq hξ0) (not_lt.mpr hkl_nn)

/-- **Corollary 2 (`corollary 1`, `interiorSimplex X` form)**: specialization of
`cor2_kl_lt_xi_optimal` to `p ∈ interiorSimplex X`, where output-support dominance holds
automatically (`fact1_output_support_subset_of_interior`); `ξ = 0` still makes `< ξ` vacuous
(see `Papers/arxiv_2407_06013/Errata.lean`). -/
theorem cor2_kl_lt_xi_optimal_of_interior {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hball : simplexBall p_star ρ ⊆ optimalInputSet W) {ξ : ℝ}
    (hξ : IsGreatest
      ((fun p ↦ discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
        (fun y ↦ (channelOutputPMF p W y).toReal)) '' simplexBall p_star ρ) ξ)
    {p : PMF X} (hp_int : p ∈ interiorSimplex X)
    (hlt : discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
      (fun y ↦ (channelOutputPMF p W y).toReal) < ξ) :
    p ∈ simplexBall p_star ρ ∧ p ∈ optimalInputSet W :=
  cor2_kl_lt_xi_optimal hp_opt hρ hball hξ (fact1_output_support_subset_of_interior hp_int) hlt

/-- **Positive-radius optimal ball collapse**: if `simplexBall p_star ρ ⊆ optimalInputSet W` for
some `0 < ρ` and `p_star ∈ optimalInputSet W`, then `W` has identical rows `channelOutputPMF p* W`,
every input `p` induces output `channelOutputPMF p* W`, `infoCapacity W = 0`, `infoCapacityNat W =
0`, and `optimalInputSet W = Set.univ`. -/
theorem simplexBall_subset_optimalInputSet_const_channel {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : simplexBall p_star ρ ⊆ optimalInputSet W) :
    (∀ x : X, W x = channelOutputPMF p_star W) ∧
      (∀ p : PMF X, channelOutputPMF p W = channelOutputPMF p_star W) ∧
      infoCapacity W = 0 ∧
      infoCapacityNat W = 0 ∧
      optimalInputSet W = Set.univ := by
  let b_real : ℝ := min (1 / 2 : ℝ) (ρ / 2)
  have hb_pos : 0 < b_real := lt_min (by norm_num) (half_pos hρ)
  have hb_le_half : b_real ≤ 1 / 2 := min_le_left _ _
  have hb_le_rho : b_real ≤ ρ / 2 := min_le_right _ _
  have hb_lt_one : b_real < 1 := hb_le_half.trans_lt (by norm_num)
  let b : ℝ≥0 := ⟨b_real, hb_pos.le⟩
  let a : ℝ≥0 := 1 - b
  have hab : a + b = 1 := tsub_add_cancel_of_le hb_lt_one.le
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hW_row : ∀ x : X, W x = channelOutputPMF p_star W := fun x ↦ by
    let q : PMF X := p_star.mix hab (PMF.pure x)
    have hq_ball : q ∈ simplexBall p_star ρ := by
      rw [mem_simplexBall_iff, pmfL1Dist_mix_left hab]
      calc (b : ℝ) * pmfL1Dist p_star (PMF.pure x)
          ≤ b_real * 2 := mul_le_mul_of_nonneg_left (pmfL1Dist_le_two _ _) hb_pos.le
        _ ≤ (ρ / 2) * 2 := mul_le_mul_of_nonneg_right hb_le_rho (by norm_num)
        _ = ρ := by ring
    have hout_q : channelOutputPMF q W = channelOutputPMF p_star W :=
      channelOutputPMF_eq_of_mem_optimalInputSet (hball hq_ball) hp_opt
    rw [channelOutputPMF_mix_left hab, channelOutputPMF_pure] at hout_q
    ext y
    apply (ENNReal.toReal_eq_toReal_iff' ((W x).apply_ne_top y)
      ((channelOutputPMF p_star W).apply_ne_top y)).1
    have hy := congrArg (fun r : PMF Y ↦ (r y).toReal) hout_q
    rw [mix_toReal_apply hab] at hy
    have hdiff : (b : ℝ) * ((W x y).toReal - (channelOutputPMF p_star W y).toReal) = 0 := by
      have h1 : (channelOutputPMF p_star W y).toReal =
          ((a : ℝ) + (b : ℝ)) * (channelOutputPMF p_star W y).toReal := by rw [hab_r, one_mul]
      linarith
    have hsub0 : (W x y).toReal - (channelOutputPMF p_star W y).toReal = 0 :=
      (mul_eq_zero.1 hdiff).resolve_left hb_pos.ne'
    linarith
  have hout_all : ∀ p : PMF X, channelOutputPMF p W = channelOutputPMF p_star W := fun p ↦ by
    calc channelOutputPMF p W
        = p.bind W := channelOutputPMF_def p W
      _ = p.bind (fun _ ↦ channelOutputPMF p_star W) := by
          congr 1; funext x; exact hW_row x
      _ = channelOutputPMF p_star W := p.bind_const (channelOutputPMF p_star W)
  have hmi_zero : ∀ p : PMF X, channelMutualInfo p W = 0 := fun p ↦ by
    rw [channelMutualInfo_def, hout_all p]
    have hcond : ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W x) =
        pmfShannonEntropyReal (channelOutputPMF p_star W) := by
      simp_rw [hW_row, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
    rw [hcond, sub_self, zero_div]
  have hcap0 : infoCapacity W = 0 := by
    have h1 := mem_optimalInputSet_iff.1 hp_opt
    rw [hmi_zero p_star] at h1
    exact h1.symm
  have hcap_nat0 : infoCapacityNat W = 0 := by
    rw [infoCapacityNat_def, hcap0, mul_zero]
  have huniv : optimalInputSet W = Set.univ := by
    ext p
    simp [mem_optimalInputSet_iff, hmi_zero p, hcap0]
  exact ⟨hW_row, hout_all, hcap0, hcap_nat0, huniv⟩

/-- **Theorem 6 (`thm: converge to exact solution in the interior`)**: whenever
`simplexBall p_star ρ ⊆ optimalInputSet W` with `0 < ρ` and `p_star ∈ optimalInputSet W`, uniform
initialization `p₀ := PMF.uniformFintype X` stays fixed at `p₀ ∈ optimalInputSet W`, has zero
error `abError W (p^t) = 0 ≤ Real.log |X| / 2^t` at all `t`, converges in `pmfL1Dist` to `p₀`,
and satisfies `HasInverseExponentialRate (fun t ↦ abError W (p^t)) 0`. -/
theorem thm6_exact_convergence_positive_ball [Nonempty X] {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : simplexBall p_star ρ ⊆ optimalInputSet W) :
    let p₀ : PMF X := PMF.uniformFintype X
    (∀ t : ℕ, arimotoBlahutSeq W p₀ t = p₀) ∧
      p₀ ∈ optimalInputSet W ∧
      (∀ t : ℕ, abError W (arimotoBlahutSeq W p₀ t) = 0) ∧
      (∀ t : ℕ, abError W (arimotoBlahutSeq W p₀ t) ≤ Real.log (Fintype.card X) / (2 : ℝ) ^ t) ∧
      Tendsto (fun t ↦ pmfL1Dist (arimotoBlahutSeq W p₀ t) p₀) atTop (𝓝 0) ∧
      HasInverseExponentialRate (fun t ↦ abError W (arimotoBlahutSeq W p₀ t)) 0 := by
  intro p₀
  obtain ⟨_, _, _, _, huniv⟩ := simplexBall_subset_optimalInputSet_const_channel hp_opt hρ hball
  have hp₀_opt : p₀ ∈ optimalInputSet W := by rw [huniv]; exact mem_univ p₀
  have hstep : arimotoBlahutStep W p₀ = p₀ :=
    arimotoBlahutStep_eq_self_of_mem_optimalInputSet hp₀_opt
  have hseq : ∀ t : ℕ, arimotoBlahutSeq W p₀ t = p₀ := fun t ↦ by
    induction t with
    | zero => exact arimotoBlahutSeq_zero W p₀
    | succ t ih => rw [arimotoBlahutSeq_succ, ih, hstep]
  have herr0 : ∀ t : ℕ, abError W (arimotoBlahutSeq W p₀ t) = 0 := fun t ↦ by
    rw [hseq t]
    exact abError_eq_zero_of_mem_optimalInputSet hp₀_opt
  have hlog_nn : 0 ≤ Real.log (Fintype.card X) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have herr_geo : ∀ t : ℕ,
      abError W (arimotoBlahutSeq W p₀ t) ≤ Real.log (Fintype.card X) / (2 : ℝ) ^ t := fun t ↦ by
    rw [herr0 t]
    exact div_nonneg hlog_nn (pow_nonneg (by norm_num) t)
  have htend : Tendsto (fun t ↦ pmfL1Dist (arimotoBlahutSeq W p₀ t) p₀) atTop (𝓝 0) := by
    simp only [hseq, pmfL1Dist_self]
    exact tendsto_const_nhds
  have hrate : HasInverseExponentialRate (fun t ↦ abError W (arimotoBlahutSeq W p₀ t)) 0 :=
    hasInverseExponentialRate_zero_of_le_mul_pow (fun t ↦ abError_nonneg W _) hlog_nn
      (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1) (N := 0) fun t _ ↦ by
        simpa [div_eq_mul_inv, inv_pow] using herr_geo t
  exact ⟨hseq, hp₀_opt, herr0, herr_geo, htend, hrate⟩

/-- **Non-vacuity witness for Theorem 6 (`thm6_exact_convergence_positive_ball`)**: on the
symmetric memoryless channel `binarySymmetricChannel (1 / 2)` over `Bool`, `p_star :=
PMF.uniformFintype Bool` and `ρ := 1` satisfy `0 < ρ` and `simplexBall p_star ρ ⊆
optimalInputSet W`. -/
theorem thm6_positive_ball_witness :
    let W : DiscreteChannel Bool Bool :=
      binarySymmetricChannel (1 / 2 : ℝ) (by norm_num) (by norm_num)
    let p_star : PMF Bool := PMF.uniformFintype Bool
    p_star ∈ optimalInputSet W ∧ (0 : ℝ) < 1 ∧ simplexBall p_star 1 ⊆ optimalInputSet W := by
  intro W p_star
  have hrow : ∀ x : Bool, W x = PMF.uniformFintype Bool := fun x ↦ by
    ext y
    apply (ENNReal.toReal_eq_toReal_iff' ((W x).apply_ne_top y)
      ((PMF.uniformFintype Bool).apply_ne_top y)).1
    rw [toReal_binarySymmetricChannel_apply, PMF.uniformFintype_apply, Fintype.card_bool,
      ENNReal.toReal_inv]
    split_ifs <;> norm_num
  have hout : ∀ p : PMF Bool, channelOutputPMF p W = PMF.uniformFintype Bool := fun p ↦ by
    calc channelOutputPMF p W = p.bind W := channelOutputPMF_def p W
      _ = p.bind (fun _ ↦ PMF.uniformFintype Bool) := by congr 1; funext x; exact hrow x
      _ = PMF.uniformFintype Bool := p.bind_const _
  have hmi : ∀ p : PMF Bool, channelMutualInfo p W = 0 := fun p ↦ by
    rw [channelMutualInfo_def, hout p]
    have hcond : ∑ x : Bool, (p x).toReal * pmfShannonEntropyReal (W x) =
        pmfShannonEntropyReal (PMF.uniformFintype Bool) := by
      simp_rw [hrow, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
    rw [hcond, sub_self, zero_div]
  have hcap0 : infoCapacity W = 0 := by
    rw [infoCapacity_def]
    refine le_antisymm ?_ (infoCapacity_def W ▸ infoCapacity_nonneg W)
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    exact (hmi p).le
  have huniv : optimalInputSet W = Set.univ := by
    ext p
    simp [mem_optimalInputSet_iff, hmi p, hcap0]
  exact ⟨by simp [huniv], zero_lt_one, by rw [huniv]; exact Set.subset_univ _⟩

end BallAndTheorem6

/-! ### Repaired Corollaries 3 & 4: Pre-hitting inverse-exponential rates -/

section Corollaries3And4

variable {X Y : Type*} [Fintype X] [Fintype Y]

private lemma cor3_cor4_joint_hitting [Nonempty X] {W : DiscreteChannel X Y} {p_star : PMF X}
    (huniq : optimalInputSet W = {p_star}) {δ : ℝ} (hδ : 0 < δ) :
    let p₀ : PMF X := PMF.uniformFintype X
    ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 1 < c ∧
      (Nontrivial X → ε < Real.log (Fintype.card X) ∧
        c = Real.log (Fintype.card X) / (Real.log (Fintype.card X) - ε)) ∧
      ∃ t₀ : ℕ,
        discreteKLDiv (fun x ↦ (p_star x).toReal)
            (fun x ↦ (arimotoBlahutSeq W p₀ t₀ x).toReal) < δ ∧
          pmfL1Dist (arimotoBlahutSeq W p₀ t₀) p_star < δ ∧
          (∀ r : ℕ, 1 ≤ r → pmfRNormDist r (arimotoBlahutSeq W p₀ t₀) p_star < δ) ∧
          (∀ t : ℕ, t < t₀ →
            abError W (arimotoBlahutSeq W p₀ t) ≤ Real.log (Fintype.card X) / c ^ t) ∧
          (∀ t : ℕ, t < t₀ →
            discreteKLDiv (fun x ↦ (p_star x).toReal)
              (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) ≤ Real.log (Fintype.card X) / c ^ t) ∧
          (∀ t : ℕ, t < t₀ →
            pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star ≤
              √(2 * Real.log (Fintype.card X)) / (√c) ^ t) := by
  classical
  intro p₀
  have hp_opt : p_star ∈ optimalInputSet W := by rw [huniq]; exact mem_singleton p_star
  have hsub : p_star.support ⊆ p₀.support := by simp [p₀]
  obtain ⟨hl1_lim, hkl_lim⟩ := tendsto_arimotoBlahutSeq_of_unique huniq hsub
  let P : ℕ → Prop := fun t ↦
    discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) < δ ∧
      pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star < δ
  have h_ex : ∃ t : ℕ, P t := by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hkl_lim.eventually (Iio_mem_nhds hδ))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hl1_lim.eventually (Iio_mem_nhds hδ))
    exact ⟨max N₁ N₂, hN₁ _ (le_max_left N₁ N₂), hN₂ _ (le_max_right N₁ N₂)⟩
  let t₀ : ℕ := Nat.find h_ex
  have ht₀ : P t₀ := Nat.find_spec h_ex
  have hmin : ∀ s < t₀, ¬ P s := fun s hs ↦ Nat.find_min h_ex hs
  have hrnorm : ∀ r : ℕ, 1 ≤ r → pmfRNormDist r (arimotoBlahutSeq W p₀ t₀) p_star < δ :=
    fun r hr ↦ (pmfRNormDist_le_pmfL1Dist hr _ _).trans_lt ht₀.2
  rcases Nat.eq_zero_or_pos t₀ with ht0 | ht_pos
  · by_cases hnt : Nontrivial X
    · let D : ℝ := Real.log (Fintype.card X)
      have hD_pos : 0 < D := Real.log_pos (by exact_mod_cast Fintype.one_lt_card)
      have hc_eq : (2 : ℝ) = D / (D - D / 2) := by
        have hhalf : D - D / 2 = D / 2 := by ring
        rw [hhalf, div_div_eq_mul_div, mul_div_cancel_left₀ _ hD_pos.ne']
      refine ⟨D / 2, half_pos hD_pos, 2, by norm_num,
        fun _ ↦ ⟨half_lt_self hD_pos, hc_eq⟩, t₀, ht₀.1, ht₀.2, hrnorm, ?_, ?_, ?_⟩
      · intro t ht; rw [ht0] at ht; exact absurd ht (Nat.not_lt_zero t)
      · intro t ht; rw [ht0] at ht; exact absurd ht (Nat.not_lt_zero t)
      · intro t ht; rw [ht0] at ht; exact absurd ht (Nat.not_lt_zero t)
    · refine ⟨1 / 2, by norm_num, 2, by norm_num, fun h ↦ absurd h hnt, t₀,
        ht₀.1, ht₀.2, hrnorm, ?_, ?_, ?_⟩
      · intro t ht; rw [ht0] at ht; exact absurd ht (Nat.not_lt_zero t)
      · intro t ht; rw [ht0] at ht; exact absurd ht (Nat.not_lt_zero t)
      · intro t ht; rw [ht0] at ht; exact absurd ht (Nat.not_lt_zero t)
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'
    have hnot0 : ¬ P 0 := hmin 0 ht_pos
    have hp₀_ne : p₀ ≠ p_star := by
      intro heq
      apply hnot0
      dsimp only [P]
      rw [arimotoBlahutSeq_zero, heq, discreteKLDiv_self, pmfL1Dist_self]
      exact ⟨hδ, hδ⟩
    have : Nontrivial X := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      apply hp₀_ne
      ext x
      have hp₀1 := p₀.tsum_coe; rw [tsum_fintype, Fintype.sum_subsingleton _ x] at hp₀1
      have hstar1 := p_star.tsum_coe; rw [tsum_fintype, Fintype.sum_subsingleton _ x] at hstar1
      exact hp₀1.trans hstar1.symm
    let D : ℝ := Real.log (Fintype.card X)
    have hD_pos : 0 < D := Real.log_pos (by exact_mod_cast Fintype.one_lt_card)
    have hD₀ : discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p₀ x).toReal) ≤ D :=
      discreteKLDiv_uniformFintype_right_le p_star
    rcases m with _ | m'
    · have ht1 : t₀ = 1 := hm
      have hc_eq : (2 : ℝ) = D / (D - D / 2) := by
        have hhalf : D - D / 2 = D / 2 := by ring
        rw [hhalf, div_div_eq_mul_div, mul_div_cancel_left₀ _ hD_pos.ne']
      refine ⟨D / 2, half_pos hD_pos, 2, by norm_num,
        fun _ ↦ ⟨half_lt_self hD_pos, hc_eq⟩, t₀, ht₀.1, ht₀.2, hrnorm, ?_, ?_, ?_⟩
      · intro t ht
        rw [ht1, Nat.lt_one_iff] at ht
        subst ht
        rw [arimotoBlahutSeq_zero, pow_zero, div_one, abError_def]
        exact (arimotoBlahutGap_le_discreteKLDiv hp_opt hsub).trans hD₀
      · intro t ht
        rw [ht1, Nat.lt_one_iff] at ht
        subst ht
        rw [arimotoBlahutSeq_zero, pow_zero, div_one]
        exact hD₀
      · intro t ht
        rw [ht1, Nat.lt_one_iff] at ht
        subst ht
        rw [arimotoBlahutSeq_zero, pow_zero, div_one, pmfL1Dist_comm]
        exact (pmfL1Dist_le_sqrt_two_mul_discreteKLDiv hsub).trans
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hD₀ (by norm_num)))
    · have hgap_pos : ∀ s : ℕ, s ≤ m' → 0 < abError W (arimotoBlahutSeq W p₀ s) := by
        intro s hs
        by_contra hle
        have herr0 : abError W (arimotoBlahutSeq W p₀ s) = 0 :=
          le_antisymm (not_lt.1 hle) (abError_nonneg W _)
        have hstep_gap := mul_infoCapacity_sub_mul_channelMutualInfo_step_le W
          (arimotoBlahutSeq W p₀ s)
        rw [← abError_def, herr0, ← arimotoBlahutSeq_succ] at hstep_gap
        have hmi_le := mul_le_mul_of_nonneg_left
          (channelMutualInfo_le_infoCapacity (arimotoBlahutSeq W p₀ (s + 1)) W)
          (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
        have hmi_eq : channelMutualInfo (arimotoBlahutSeq W p₀ (s + 1)) W = infoCapacity W := by
          have hmul_eq : Real.log 2 * channelMutualInfo (arimotoBlahutSeq W p₀ (s + 1)) W =
              Real.log 2 * infoCapacity W := by linarith
          exact mul_left_cancel₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' hmul_eq
        have hs1_opt : arimotoBlahutSeq W p₀ (s + 1) ∈ optimalInputSet W :=
          mem_optimalInputSet_iff.2 hmi_eq
        have hs1_eq : arimotoBlahutSeq W p₀ (s + 1) = p_star := by
          rw [huniq] at hs1_opt
          exact mem_singleton_iff.1 hs1_opt
        have hPs1 : P (s + 1) := by
          dsimp only [P]
          rw [hs1_eq, discreteKLDiv_self, pmfL1Dist_self]
          exact ⟨hδ, hδ⟩
        have hs1_lt : s + 1 < t₀ := by omega
        exact hmin (s + 1) hs1_lt hPs1
      let ε : ℝ := min (D / 2) (abError W (arimotoBlahutSeq W p₀ m') / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hD_pos) (half_pos (hgap_pos m' le_rfl))
      have hε_lt : ε < D := (min_le_left _ _).trans_lt (half_lt_self hD_pos)
      let c : ℝ := D / (D - ε)
      have hc_gt : 1 < c := (one_lt_div (sub_pos.mpr hε_lt)).mpr (by linarith)
      have hc_pos : 0 < c := zero_lt_one.trans hc_gt
      have hpre_ε : ∀ s : ℕ, s ≤ m' → ε ≤ arimotoBlahutGap W (arimotoBlahutSeq W p₀ s) := by
        intro s hs
        have h1 : ε ≤ abError W (arimotoBlahutSeq W p₀ m') / 2 := min_le_right _ _
        have h2 : abError W (arimotoBlahutSeq W p₀ m') / 2 ≤
            abError W (arimotoBlahutSeq W p₀ m') :=
          half_le_self (abError_nonneg W _)
        have h3 : abError W (arimotoBlahutSeq W p₀ m') ≤ abError W (arimotoBlahutSeq W p₀ s) :=
          abError_antitone W p₀ hs
        rw [← abError_def]
        exact h1.trans (h2.trans h3)
      have hkl_geo : ∀ t : ℕ, t < t₀ →
          discreteKLDiv (fun x ↦ (p_star x).toReal)
            (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) ≤ D / c ^ t := fun t ht ↦ by
        have hpre_t : ∀ s < t, ε ≤ arimotoBlahutGap W (arimotoBlahutSeq W p₀ s) := fun s hst ↦
          hpre_ε s (by omega)
        exact discreteKLDiv_arimotoBlahutSeq_le_geometric hp_opt hsub hD₀ hε_pos hε_lt t hpre_t
      have herr_geo : ∀ t : ℕ, t < t₀ → abError W (arimotoBlahutSeq W p₀ t) ≤ D / c ^ t :=
        fun t ht ↦ by
          have hsub_t : p_star.support ⊆ (arimotoBlahutSeq W p₀ t).support :=
            hsub.trans (support_arimotoBlahutSeq W p₀ t).symm.subset
          rw [abError_def]
          exact (arimotoBlahutGap_le_discreteKLDiv hp_opt hsub_t).trans (hkl_geo t ht)
      have hl1_geo : ∀ t : ℕ, t < t₀ →
          pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star ≤ √(2 * D) / (√c) ^ t := fun t ht ↦ by
        have hsub_t : p_star.support ⊆ (arimotoBlahutSeq W p₀ t).support :=
          hsub.trans (support_arimotoBlahutSeq W p₀ t).symm.subset
        rw [pmfL1Dist_comm]
        calc pmfL1Dist p_star (arimotoBlahutSeq W p₀ t)
            ≤ √(2 * discreteKLDiv (fun x ↦ (p_star x).toReal)
                (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal)) :=
              pmfL1Dist_le_sqrt_two_mul_discreteKLDiv hsub_t
          _ ≤ √(2 * (D / c ^ t)) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hkl_geo t ht) (by norm_num))
          _ = √(2 * D) / (√c) ^ t := sqrt_two_mul_div_pow hD_pos.le hc_pos t
      exact ⟨ε, hε_pos, c, hc_gt, fun _ ↦ ⟨hε_lt, rfl⟩,
        t₀, ht₀.1, ht₀.2, hrnorm, herr_geo, hkl_geo, hl1_geo⟩

/-- **Corollary 3 (`Corollary:3`, repaired with uniqueness)**: when `optimalInputSet W = {p_star}`,
for every `δ > 0` there exist `ε > 0`, `c > 1`, and a hitting index `t₀ : ℕ` such that
`D_KL(p* ‖ p^{t₀}) < δ`, and for all `t < t₀` both `abError W (p^t) ≤ Real.log |X| / c^t` and
`D_KL(p* ‖ p^t) ≤ Real.log |X| / c^t`, where `c = log |X| / (log |X| - ε)` on nontrivial `X`. -/
theorem cor3_approx_kl_hitting [Nonempty X] {W : DiscreteChannel X Y} {p_star : PMF X}
    (huniq : optimalInputSet W = {p_star}) {δ : ℝ} (hδ : 0 < δ) :
    let p₀ : PMF X := PMF.uniformFintype X
    ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 1 < c ∧
      (Nontrivial X → ε < Real.log (Fintype.card X) ∧
        c = Real.log (Fintype.card X) / (Real.log (Fintype.card X) - ε)) ∧
      ∃ t₀ : ℕ,
        discreteKLDiv (fun x ↦ (p_star x).toReal)
            (fun x ↦ (arimotoBlahutSeq W p₀ t₀ x).toReal) < δ ∧
          (∀ t : ℕ, t < t₀ →
            abError W (arimotoBlahutSeq W p₀ t) ≤ Real.log (Fintype.card X) / c ^ t) ∧
          (∀ t : ℕ, t < t₀ →
            discreteKLDiv (fun x ↦ (p_star x).toReal)
              (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) ≤ Real.log (Fintype.card X) / c ^ t) :=
  by
  intro p₀
  obtain ⟨ε, hε, c, hc, hlink, t₀, hkl0, _, _, herr, hkl, _⟩ := cor3_cor4_joint_hitting huniq hδ
  exact ⟨ε, hε, c, hc, hlink, t₀, hkl0, herr, hkl⟩

/-- **Corollary 4 (`Corollary:4`, repaired with uniqueness)**: when `optimalInputSet W = {p_star}`,
for every `δ > 0` there exist `ε > 0`, `c > 1`, and a hitting index `t₀ : ℕ` such that
`pmfL1Dist (p^{t₀}) p* < δ`, `pmfRNormDist r (p^{t₀}) p* < δ` for all `r ≥ 1`, and for all
`t < t₀`: `abError W (p^t) ≤ Real.log |X| / c^t`, `D_KL(p* ‖ p^t) ≤ Real.log |X| / c^t`, and
`pmfL1Dist (p^t) p* ≤ √(2 * Real.log |X|) / (√c)^t` (with `1 < √c`). -/
theorem cor4_approx_norm_hitting [Nonempty X] {W : DiscreteChannel X Y} {p_star : PMF X}
    (huniq : optimalInputSet W = {p_star}) {δ : ℝ} (hδ : 0 < δ) :
    let p₀ : PMF X := PMF.uniformFintype X
    ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 1 < c ∧
      (Nontrivial X → ε < Real.log (Fintype.card X) ∧
        c = Real.log (Fintype.card X) / (Real.log (Fintype.card X) - ε)) ∧
      ∃ t₀ : ℕ,
        pmfL1Dist (arimotoBlahutSeq W p₀ t₀) p_star < δ ∧
          (∀ r : ℕ, 1 ≤ r → pmfRNormDist r (arimotoBlahutSeq W p₀ t₀) p_star < δ) ∧
          (∀ t : ℕ, t < t₀ →
            abError W (arimotoBlahutSeq W p₀ t) ≤ Real.log (Fintype.card X) / c ^ t) ∧
          (∀ t : ℕ, t < t₀ →
            discreteKLDiv (fun x ↦ (p_star x).toReal)
              (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) ≤ Real.log (Fintype.card X) / c ^ t) ∧
          (∀ t : ℕ, t < t₀ →
            pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star ≤
              √(2 * Real.log (Fintype.card X)) / (√c) ^ t) := by
  intro p₀
  obtain ⟨ε, hε, c, hc, hlink, t₀, _, hl10, hrnorm0, herr, hkl, hl1⟩ :=
    cor3_cor4_joint_hitting huniq hδ
  exact ⟨ε, hε, c, hc, hlink, t₀, hl10, hrnorm0, herr, hkl, hl1⟩

end Corollaries3And4

/-! ### Theorems 7 & 8: Global inverse-exponential convergence -/

section Theorems7And8

variable {X Y : Type*} [Fintype X] [Fintype Y]

private lemma arimotoBlahutSeq_shift (W : DiscreteChannel X Y) (p₀ : PMF X) {t₀ t : ℕ}
    (ht : t₀ ≤ t) :
    arimotoBlahutSeq W p₀ t = arimotoBlahutSeq W (arimotoBlahutSeq W p₀ t₀) (t - t₀) := by
  rw [arimotoBlahutSeq_def, arimotoBlahutSeq_def, arimotoBlahutSeq_def,
    ← Function.iterate_add_apply, Nat.sub_add_cancel ht]

private lemma suffix_kl_bound_of_rate [Nonempty X] {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) (t₀ : ℕ)
    (hrate : HasInverseExponentialRate
      (fun k ↦ discreteKLDiv (fun x ↦ (p_star x).toReal)
        (fun x ↦ (arimotoBlahutSeq W (arimotoBlahutSeq W (PMF.uniformFintype X) t₀) k x).toReal))
      0) :
    ∃ C₂ ≥ 0, ∃ θ₂ : ℝ, 0 ≤ θ₂ ∧ θ₂ < 1 ∧
      ∀ t : ℕ, t₀ ≤ t →
        discreteKLDiv (fun x ↦ (p_star x).toReal)
          (fun x ↦ (arimotoBlahutSeq W (PMF.uniformFintype X) t x).toReal) ≤
          C₂ * θ₂ ^ (t - t₀) := by
  let p₀ : PMF X := PMF.uniformFintype X
  have hsub : p_star.support ⊆ p₀.support := by simp [p₀]
  obtain ⟨_, _, c_kl, hc_kl, hO⟩ := (hasInverseExponentialRate_iff).1 hrate
  obtain ⟨C_kl, hC_kl_pos, hEv⟩ := hO.exists_pos
  obtain ⟨N_kl, hN_kl⟩ := eventually_atTop.1 hEv.bound
  have hc_kl_pos : 0 < c_kl := zero_lt_one.trans hc_kl
  let D : ℝ := Real.log (Fintype.card X)
  have hD_nn : 0 ≤ D := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  let θ₂ : ℝ := c_kl⁻¹
  have hθ₂0 : 0 ≤ θ₂ := inv_nonneg.mpr hc_kl_pos.le
  have hθ₂1 : θ₂ < 1 := inv_lt_one_of_one_lt₀ hc_kl
  let C₂ : ℝ := max C_kl (D * c_kl ^ N_kl)
  have hC₂_nn : 0 ≤ C₂ := le_trans hC_kl_pos.le (le_max_left _ _)
  refine ⟨C₂, hC₂_nn, θ₂, hθ₂0, hθ₂1, fun t ht ↦ ?_⟩
  let k : ℕ := t - t₀
  have hkl_nn : 0 ≤ discreteKLDiv (fun x ↦ (p_star x).toReal)
      (fun x ↦ (arimotoBlahutSeq W (arimotoBlahutSeq W p₀ t₀) k x).toReal) :=
    discreteKLDiv_input_nonneg
      (hsub.trans (by simp [p₀]))
  rw [arimotoBlahutSeq_shift W p₀ ht]
  by_cases hk : N_kl ≤ k
  · have hbound := hN_kl k hk
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hkl_nn, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hc_kl_pos.le k)), ← inv_pow] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hθ₂0 k))
  · have hk_lt : k < N_kl := not_le.1 hk
    rw [← arimotoBlahutSeq_shift W p₀ ht]
    have hanti : discreteKLDiv (fun x ↦ (p_star x).toReal)
          (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) ≤
        discreteKLDiv (fun x ↦ (p_star x).toReal)
          (fun x ↦ (arimotoBlahutSeq W p₀ 0 x).toReal) :=
      discreteKLDiv_arimotoBlahutSeq_antitone hp_opt hsub (Nat.zero_le t)
    have hle_D : discreteKLDiv (fun x ↦ (p_star x).toReal)
        (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) ≤ D := by
      refine hanti.trans ?_
      rw [arimotoBlahutSeq_zero]
      exact discreteKLDiv_uniformFintype_right_le p_star
    have hpow_le : c_kl ^ k ≤ c_kl ^ N_kl := pow_le_pow_right₀ hc_kl.le hk_lt.le
    have hD_eq : D = (D * c_kl ^ k) * θ₂ ^ k := by
      have hc_pow_ne : c_kl ^ k ≠ 0 := (pow_pos hc_kl_pos k).ne'
      simp only [θ₂, inv_pow]
      field_simp [hc_pow_ne]
    calc discreteKLDiv (fun x ↦ (p_star x).toReal)
          (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal)
        ≤ D := hle_D
      _ = (D * c_kl ^ k) * θ₂ ^ k := hD_eq
      _ ≤ (D * c_kl ^ N_kl) * θ₂ ^ k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hD_nn)
            (pow_nonneg hθ₂0 k)
      _ ≤ C₂ * θ₂ ^ k :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hθ₂0 k)

private lemma stitch_err_l1_rates [Nonempty X] {W : DiscreteChannel X Y} {p_star : PMF X}
    {t₀ : ℕ} {c₁ K θ : ℝ} (hc₁ : 1 < c₁) (hK : 0 < K) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (herr_pre : ∀ t : ℕ, t < t₀ →
      abError W (arimotoBlahutSeq W (PMF.uniformFintype X) t) ≤
        Real.log (Fintype.card X) / c₁ ^ t)
    (hl1_pre : ∀ t : ℕ, t < t₀ →
      pmfL1Dist (arimotoBlahutSeq W (PMF.uniformFintype X) t) p_star ≤
        √(2 * Real.log (Fintype.card X)) / (√c₁) ^ t)
    (hl1_suf : ∀ k : ℕ,
      pmfL1Dist (arimotoBlahutSeq W (arimotoBlahutSeq W (PMF.uniformFintype X) t₀) k) p_star <
        K * θ ^ k)
    (herr_suf : ∀ k : ℕ,
      abError W (arimotoBlahutSeq W (arimotoBlahutSeq W (PMF.uniformFintype X) t₀) k) <
        2 * K * θ ^ k) :
    let p₀ : PMF X := PMF.uniformFintype X
    HasInverseExponentialRate (fun t ↦ abError W (arimotoBlahutSeq W p₀ t)) 0 ∧
      (∃ C > 0, ∃ c : ℝ, 1 < c ∧ ∀ t : ℕ, abError W (arimotoBlahutSeq W p₀ t) ≤ C / c ^ t) ∧
      HasInverseExponentialRate (fun t ↦ pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star) 0 ∧
      (∃ C > 0, ∃ c : ℝ, 1 < c ∧
        ∀ t : ℕ, pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star ≤ C / c ^ t) := by
  intro p₀
  have hD_nn : 0 ≤ Real.log (Fintype.card X) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  obtain ⟨C_err, hC_err, c_err, hc_err, herr_glob, hrate_err⟩ :=
    global_exp_of_prefix_suffix (u := fun t ↦ abError W (arimotoBlahutSeq W p₀ t))
      (fun _ ↦ abError_nonneg W _) (t₀ := t₀) hD_nn hc₁ herr_pre
      (C₂ := 2 * K) (by positivity) hθ0 hθ1
      fun t ht ↦ by
        rw [arimotoBlahutSeq_shift W p₀ ht]
        exact (herr_suf (t - t₀)).le
  have hsqrt_c₁ : 1 < √c₁ := (Real.lt_sqrt (by norm_num)).2 (by linarith)
  obtain ⟨C_l1, hC_l1, c_l1, hc_l1, hl1_glob, hrate_l1⟩ :=
    global_exp_of_prefix_suffix (u := fun t ↦ pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star)
      (fun _ ↦ pmfL1Dist_nonneg _ _) (t₀ := t₀) (Real.sqrt_nonneg _) hsqrt_c₁ hl1_pre
      (C₂ := K) hK.le hθ0 hθ1
      fun t ht ↦ by
        rw [arimotoBlahutSeq_shift W p₀ ht]
        exact (hl1_suf (t - t₀)).le
  exact ⟨hrate_err, ⟨C_err, hC_err, c_err, hc_err, herr_glob⟩,
    hrate_l1, ⟨C_l1, hC_l1, c_l1, hc_l1, hl1_glob⟩⟩

private lemma rnorm_bounds_of_l1_bound [Nonempty X] {p_star : PMF X} {W : DiscreteChannel X Y}
    {C_l1 c_l1 : ℝ} (hC_l1 : 0 < C_l1) (hc_l1 : 1 < c_l1)
    (hl1_glob : ∀ t : ℕ, pmfL1Dist (arimotoBlahutSeq W (PMF.uniformFintype X) t) p_star ≤
      C_l1 / c_l1 ^ t) :
    let p₀ : PMF X := PMF.uniformFintype X
    (∀ r : ℕ, 1 ≤ r →
      HasInverseExponentialRate
        (fun t ↦ pmfRNormDist r (arimotoBlahutSeq W p₀ t) p_star) 0) ∧
      (∀ r : ℕ, 1 ≤ r → ∃ C > 0, ∃ c : ℝ, 1 < c ∧
        ∀ t : ℕ, pmfRNormDist r (arimotoBlahutSeq W p₀ t) p_star ≤ C / c ^ t) := by
  intro p₀
  have hc_l1_pos : 0 < c_l1 := zero_lt_one.trans hc_l1
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ⟨C_l1, hC_l1, c_l1, hc_l1,
    fun t ↦ (pmfRNormDist_le_pmfL1Dist hr _ _).trans (hl1_glob t)⟩⟩
  exact hasInverseExponentialRate_zero_of_le_mul_pow
    (fun _ ↦ pmfRNormDist_nonneg _ _ _) hC_l1.le (inv_nonneg.mpr hc_l1_pos.le)
    (inv_lt_one_of_one_lt₀ hc_l1) (N := 0) fun t _ ↦ by
      have hle := (pmfRNormDist_le_pmfL1Dist hr _ _).trans (hl1_glob t)
      simpa [div_eq_mul_inv, inv_pow] using hle

private lemma stitch_kl_rate [Nonempty X] {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) {t₀ : ℕ} {c₁ : ℝ} (hc₁ : 1 < c₁)
    (hkl_pre : ∀ t : ℕ, t < t₀ →
      discreteKLDiv (fun x ↦ (p_star x).toReal)
        (fun x ↦ (arimotoBlahutSeq W (PMF.uniformFintype X) t x).toReal) ≤
        Real.log (Fintype.card X) / c₁ ^ t)
    (hkl_rate_suf : HasInverseExponentialRate
      (fun k ↦ discreteKLDiv (fun x ↦ (p_star x).toReal)
        (fun x ↦ (arimotoBlahutSeq W (arimotoBlahutSeq W (PMF.uniformFintype X) t₀) k x).toReal))
      0) :
    let p₀ : PMF X := PMF.uniformFintype X
    HasInverseExponentialRate
      (fun t ↦ discreteKLDiv (fun x ↦ (p_star x).toReal)
        (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal)) 0 ∧
      (∃ C > 0, ∃ c : ℝ, 1 < c ∧
        ∀ t : ℕ,
          discreteKLDiv (fun x ↦ (p_star x).toReal)
            (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) ≤ C / c ^ t) := by
  intro p₀
  have hD_nn : 0 ≤ Real.log (Fintype.card X) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hsub : p_star.support ⊆ p₀.support := by simp [p₀]
  obtain ⟨C₂, hC₂_nn, θ₂, hθ₂0, hθ₂1, hkl_suf⟩ := suffix_kl_bound_of_rate hp_opt t₀ hkl_rate_suf
  obtain ⟨C_kl, hC_kl, c_kl, hc_kl, hkl_glob, hrate_kl⟩ :=
    global_exp_of_prefix_suffix
      (u := fun t ↦ discreteKLDiv (fun x ↦ (p_star x).toReal)
        (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal))
      (fun t ↦ discreteKLDiv_input_nonneg
        (hsub.trans (support_arimotoBlahutSeq W p₀ t).symm.subset))
      (t₀ := t₀) hD_nn hc₁ hkl_pre hC₂_nn hθ₂0 hθ₂1 hkl_suf
  exact ⟨hrate_kl, ⟨C_kl, hC_kl, c_kl, hc_kl, hkl_glob⟩⟩

/-- **Theorem 7 (`thm:new Nakagawa`)**: if `optimalInputSet W = {p_star}` and
`p_star ∈ interiorSimplex X`, then starting from `p₀ := PMF.uniformFintype X`, `abError`,
`pmfL1Dist`, `pmfRNormDist r` (`r ≥ 1`), and `discreteKLDiv p_star (p^t)` all converge to `0` at
a global inverse-exponential rate (`HasInverseExponentialRate` and explicit `C / c^t` bounds). -/
theorem thm7_unique_interior_global_exponential [Nonempty X] {W : DiscreteChannel X Y}
    {p_star : PMF X} (huniq : optimalInputSet W = {p_star})
    (hp_int : p_star ∈ interiorSimplex X) :
    let p₀ : PMF X := PMF.uniformFintype X
    HasInverseExponentialRate (fun t ↦ abError W (arimotoBlahutSeq W p₀ t)) 0 ∧
      HasInverseExponentialRate (fun t ↦ pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star) 0 ∧
      (∀ r : ℕ, 1 ≤ r →
        HasInverseExponentialRate
          (fun t ↦ pmfRNormDist r (arimotoBlahutSeq W p₀ t) p_star) 0) ∧
      HasInverseExponentialRate
        (fun t ↦ discreteKLDiv (fun x ↦ (p_star x).toReal)
          (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal)) 0 ∧
      (∃ C > 0, ∃ c : ℝ, 1 < c ∧ ∀ t : ℕ, abError W (arimotoBlahutSeq W p₀ t) ≤ C / c ^ t) ∧
      (∃ C > 0, ∃ c : ℝ, 1 < c ∧
        ∀ t : ℕ, pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star ≤ C / c ^ t) ∧
      (∀ r : ℕ, 1 ≤ r → ∃ C > 0, ∃ c : ℝ, 1 < c ∧
        ∀ t : ℕ, pmfRNormDist r (arimotoBlahutSeq W p₀ t) p_star ≤ C / c ^ t) ∧
      (∃ C > 0, ∃ c : ℝ, 1 < c ∧
        ∀ t : ℕ,
          discreteKLDiv (fun x ↦ (p_star x).toReal)
            (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) ≤ C / c ^ t) := by
  intro p₀
  have hp_opt : p_star ∈ optimalInputSet W := by rw [huniq]; exact mem_singleton p_star
  have hII : channelTypeIISet W p_star = ∅ :=
    channelTypeIISet_eq_empty_of_mem_interiorSimplex hp_int
  obtain ⟨δ, hδ_pos, K, hK_pos, θ, hθ0, hθ1, hloc⟩ :=
    thm2_nakagawa_local_kl_exponential hp_opt huniq hII
  obtain ⟨_, _, c₁, hc₁, _, t₀, hkl_hit, herr_pre, hkl_pre⟩ := cor3_approx_kl_hitting huniq hδ_pos
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁
  have hD_nn : 0 ≤ Real.log (Fintype.card X) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hl1_pre : ∀ t : ℕ, t < t₀ →
      pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star ≤
        √(2 * Real.log (Fintype.card X)) / (√c₁) ^ t := fun t ht ↦ by
    have hsub_t : p_star.support ⊆ (arimotoBlahutSeq W p₀ t).support := by simp [p₀]
    rw [pmfL1Dist_comm]
    calc pmfL1Dist p_star (arimotoBlahutSeq W p₀ t)
        ≤ √(2 * discreteKLDiv (fun x ↦ (p_star x).toReal)
            (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal)) :=
          pmfL1Dist_le_sqrt_two_mul_discreteKLDiv hsub_t
      _ ≤ √(2 * (Real.log (Fintype.card X) / c₁ ^ t)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hkl_pre t ht) (by norm_num))
      _ = √(2 * Real.log (Fintype.card X)) / (√c₁) ^ t :=
          sqrt_two_mul_div_pow hD_nn hc₁_pos t
  have hsub_t₀ : p_star.support ⊆ (arimotoBlahutSeq W p₀ t₀).support := by simp [p₀]
  obtain ⟨hl1_suf, herr_suf, _, _, hkl_rate_suf⟩ :=
    hloc (arimotoBlahutSeq W p₀ t₀) hsub_t₀ hkl_hit
  obtain ⟨hr_err, hb_err, hr_l1, C_l1, hC_l1, c_l1, hc_l1, hl1_glob⟩ :=
    stitch_err_l1_rates hc₁ hK_pos hθ0 hθ1 herr_pre hl1_pre hl1_suf herr_suf
  obtain ⟨hr_rn, hb_rn⟩ := rnorm_bounds_of_l1_bound hC_l1 hc_l1 hl1_glob
  obtain ⟨hr_kl, hb_kl⟩ := stitch_kl_rate hp_opt hc₁ hkl_pre hkl_rate_suf
  exact ⟨hr_err, hr_l1, hr_rn, hr_kl, hb_err, ⟨C_l1, hC_l1, c_l1, hc_l1, hl1_glob⟩, hb_rn, hb_kl⟩

/-- **Theorem 8 (`thm:new AB`)**: if `optimalInputSet W = {p_star}` and
`channelTypeIISet W p_star = ∅`, then starting from `p₀ := PMF.uniformFintype X`, `abError`,
`pmfL1Dist`, `pmfRNormDist r` (`r ≥ 1`), and `discreteKLDiv p_star (p^t)` all converge to `0` at
a global inverse-exponential rate (`HasInverseExponentialRate` and explicit `C / c^t` bounds). -/
theorem thm8_unique_typeII_empty_global_exponential [Nonempty X] {W : DiscreteChannel X Y}
    {p_star : PMF X} (huniq : optimalInputSet W = {p_star})
    (hII : channelTypeIISet W p_star = ∅) :
    let p₀ : PMF X := PMF.uniformFintype X
    HasInverseExponentialRate (fun t ↦ abError W (arimotoBlahutSeq W p₀ t)) 0 ∧
      HasInverseExponentialRate (fun t ↦ pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star) 0 ∧
      (∀ r : ℕ, 1 ≤ r →
        HasInverseExponentialRate
          (fun t ↦ pmfRNormDist r (arimotoBlahutSeq W p₀ t) p_star) 0) ∧
      HasInverseExponentialRate
        (fun t ↦ discreteKLDiv (fun x ↦ (p_star x).toReal)
          (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal)) 0 ∧
      (∃ C > 0, ∃ c : ℝ, 1 < c ∧ ∀ t : ℕ, abError W (arimotoBlahutSeq W p₀ t) ≤ C / c ^ t) ∧
      (∃ C > 0, ∃ c : ℝ, 1 < c ∧
        ∀ t : ℕ, pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star ≤ C / c ^ t) ∧
      (∀ r : ℕ, 1 ≤ r → ∃ C > 0, ∃ c : ℝ, 1 < c ∧
        ∀ t : ℕ, pmfRNormDist r (arimotoBlahutSeq W p₀ t) p_star ≤ C / c ^ t) ∧
      (∃ C > 0, ∃ c : ℝ, 1 < c ∧
        ∀ t : ℕ,
          discreteKLDiv (fun x ↦ (p_star x).toReal)
            (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) ≤ C / c ^ t) := by
  intro p₀
  have hp_opt : p_star ∈ optimalInputSet W := by rw [huniq]; exact mem_singleton p_star
  obtain ⟨δ, hδ_pos, K, hK_pos, θ, hθ0, hθ1, hloc⟩ :=
    thm2_nakagawa_local_exponential hp_opt huniq hII 1 le_rfl
  obtain ⟨_, _, c₁, hc₁, _, t₀, hl1_hit, _, herr_pre, hkl_pre, hl1_pre⟩ :=
    cor4_approx_norm_hitting huniq hδ_pos
  have hr1_hit : pmfRNormDist 1 (arimotoBlahutSeq W p₀ t₀) p_star < δ := by
    rwa [pmfRNormDist_one_eq_pmfL1Dist]
  obtain ⟨_, hl1_suf, herr_suf, _, _, _, hkl_rate_suf⟩ :=
    hloc (arimotoBlahutSeq W p₀ t₀) hr1_hit
  obtain ⟨hr_err, hb_err, hr_l1, C_l1, hC_l1, c_l1, hc_l1, hl1_glob⟩ :=
    stitch_err_l1_rates hc₁ hK_pos hθ0 hθ1 herr_pre hl1_pre hl1_suf herr_suf
  obtain ⟨hr_rn, hb_rn⟩ := rnorm_bounds_of_l1_bound hC_l1 hc_l1 hl1_glob
  obtain ⟨hr_kl, hb_kl⟩ := stitch_kl_rate hp_opt hc₁ hkl_pre hkl_rate_suf
  exact ⟨hr_err, hr_l1, hr_rn, hr_kl, hb_err, ⟨C_l1, hC_l1, c_l1, hc_l1, hl1_glob⟩, hb_rn, hb_kl⟩

end Theorems7And8

end Papers.arxiv_2407_06013

end
