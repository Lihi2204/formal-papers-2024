module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Travis E. Gibson, Sawal Acharya, Anjali Parashar, Joseph E. Gaudio, and Anuradha M. Annaswamy,
"On the stability of gradient descent with second order dynamics for time-varying cost
functions", arXiv:2405.13765 (v1), https://arxiv.org/abs/2405.13765. Original paper copyright
(c) 2024-2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_13765.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counterexamples for Compiled Source Discrepancies

Genuine one-dimensional (`E = ℝ`) counterexamples satisfying all standing assumptions of Gibson,
Acharya, Parashar, Gaudio, and Annaswamy (*On the stability of gradient descent with second order
dynamics for time-varying cost functions*, `arXiv:2405.13765v1`) that witness five statement
discrepancies in Theorem 2 and Proposition 2 of `main.tex`.

## Main declarations

- `Papers.arxiv_2405_13765.thm2_next_iterate_counterexample`
- `Papers.arxiv_2405_13765.thm2_vanishing_gamma_counterexample`
- `Papers.arxiv_2405_13765.prop2_equality_counterexample`
- `Papers.arxiv_2405_13765.prop2_zero_beta_counterexample`
- `Papers.arxiv_2405_13765.prop2_zero_sigma_counterexample`

## Source correspondence

From `main.tex` (`arXiv:2405.13765v1`):

- Section 2.2, Theorem 1 (`\label{thm:2}`, line 333 vs. proof line 380):
  `Papers.arxiv_2405_13765.thm2_next_iterate_counterexample`.
- Section 2.2, Theorem 1 (`\label{thm:2}`, lines 314–328):
  `Papers.arxiv_2405_13765.thm2_vanishing_gamma_counterexample`.
- Section 2.3, Proposition 2 (`\label{prop:2}`, `\eqref{eq:exp}`, lines 431 and 444):
  `Papers.arxiv_2405_13765.prop2_equality_counterexample`.
- Section 2.3, Proposition 2 (`\label{prop:2}`, line 429):
  `Papers.arxiv_2405_13765.prop2_zero_beta_counterexample`.
- Section 2, Definition (`\label{strongly_convex_defi}`, line 161) and Section 2.3, Proposition 2
  (`\label{prop:2}`, line 429):
  `Papers.arxiv_2405_13765.prop2_zero_sigma_counterexample`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Topology

namespace Papers.arxiv_2405_13765

section Helpers

private lemma strongConvexOn_half_sq_sub (c : ℝ) :
    StrongConvexOn Set.univ (1 : ℝ) (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - c) ^ 2) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hid :
      a * ((1 / 2 : ℝ) * (x - c) ^ 2 - 1 / 2 * x ^ 2) +
        (1 - a) * ((1 / 2 : ℝ) * (y - c) ^ 2 - 1 / 2 * y ^ 2) =
      (1 / 2 : ℝ) * ((a * x + (1 - a) * y) - c) ^ 2 - 1 / 2 * (a * x + (1 - a) * y) ^ 2 := by
    ring
  linarith

private lemma convexOn_half_sq_sub (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - c) ^ 2) :=
  strongConvexOn_zero.1 ((strongConvexOn_half_sq_sub c).mono zero_le_one)

private lemma hasLipschitzGrad_half_sq_sub (c : ℝ) :
    TauCeti.HasLipschitzGrad (1 : ℝ)
      (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - c) ^ 2) (fun x : ℝ ↦ x - c) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsub : HasDerivAt (fun z : ℝ ↦ z - c) 1 x := (hasDerivAt_id x).sub_const c
    have hpow : HasDerivAt (fun z : ℝ ↦ (z - c) ^ 2) (2 * (x - c) ^ 1 * 1) x := hsub.pow 2
    have hd :
        HasFDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) • (z - c) ^ 2)
          ((1 / 2 : ℝ) • ContinuousLinearMap.toSpanSingleton ℝ (2 * (x - c) ^ 1 * 1)) x :=
      (hpow : HasFDerivAt (fun z : ℝ ↦ (z - c) ^ 2) _ x).const_smul (1 / 2 : ℝ)
    refine hd.congr_fderiv ?_
    ext
    simp
  · simp

private lemma isMinOn_half_sq_sub (c : ℝ) :
    IsMinOn (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - c) ^ 2) Set.univ c := by
  intro x _
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  exact mul_nonneg (by norm_num) (sq_nonneg (x - c))

private lemma convexOn_zero_real :
    ConvexOn ℝ Set.univ (fun _ : ℝ ↦ (0 : ℝ)) :=
  convexOn_const 0 convex_univ

private lemma strongConvexOn_zero_real :
    StrongConvexOn Set.univ (0 : ℝ) (fun _ : ℝ ↦ (0 : ℝ)) :=
  strongConvexOn_zero.2 convexOn_zero_real

private lemma hasLipschitzGrad_zero_real :
    TauCeti.HasLipschitzGrad (0 : ℝ) (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨le_rfl, fun x ↦ ?_, fun x y ↦ by simp⟩
  simpa using hasFDerivAt_const (0 : ℝ) x

private lemma isMinOn_zero_real :
    IsMinOn (fun _ : ℝ ↦ (0 : ℝ)) Set.univ (0 : ℝ) :=
  fun _ _ ↦ le_rfl

private lemma not_tendsto_zero_of_even_eq {u : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hu : ∀ k : ℕ, u (2 * k) = c) :
    ¬ Filter.Tendsto u Filter.atTop (𝓝 0) := by
  intro h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h c hc
  have hlt := hN (2 * N) (by omega)
  rw [hu N, Real.dist_eq, sub_zero, abs_of_pos hc] at hlt
  exact lt_irrefl c hlt

private lemma not_tendsto_zero_of_ge {u : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hu : ∀ t : ℕ, c ≤ u t) :
    ¬ Filter.Tendsto u Filter.atTop (𝓝 0) := by
  intro h
  have hle := ge_of_tendsto h (Filter.Eventually.of_forall hu)
  linarith

end Helpers

/-- Counterexample to the next-iterate convergence claim `lim_{t → ∞} [f_t(x_{t+1}) - f_t(x*)] = 0`
in Theorem 2 (`main.tex` line 333 vs. proof line 380): on `E = ℝ`, a period-2 smooth convex
system with common minimizer `x* = 0`, `ε = 1 / 2`, `λ_t = 0`, `γ_t ≥ 1 / 4`, and `thm2QuadCond`
has constant weighted Lyapunov function `W_t = 32` and `f_t(x_t) - f_t(0) = 0`, while
`f_{2k}(x_{2k+1}) - f_{2k}(0) = 9 / 2` for every `k : ℕ`. -/
theorem thm2_next_iterate_counterexample :
    ∃ (f : ℕ → ℝ → ℝ) (g : ℕ → ℝ → ℝ) (L normP γ μ β ξ lam x y z : ℕ → ℝ) (ε : ℝ),
      IsSmoothConvexBounded f g L ∧
      HasCommonMinimizer f 0 ∧
      IsSmoothnessUpperBound L normP ∧
      (∀ t : ℕ, 0 < normP t) ∧
      IsHighOrderTuner g γ μ β normP x y z ∧
      0 < ε ∧
      (∀ t : ℕ, lam t ∈ Set.Icc (0 : ℝ) (1 - ε)) ∧
      (∀ t : ℕ, ε ≤ ξ t) ∧
      (∀ t : ℕ, 1 / 4 ≤ γ t) ∧
      (∀ t : ℕ, thm2QuadCond γ μ β ξ lam t) ∧
      (∀ t : ℕ, lyapW ξ 0 y z t = 32) ∧
      BddAbove (Set.range (lyapW ξ 0 y z)) ∧
      (∀ t : ℕ, f t (x t) - f t 0 = 0) ∧
      Filter.Tendsto (fun t ↦ f t (x t) - f t 0) Filter.atTop (𝓝 0) ∧
      (∀ k : ℕ, f (2 * k) (x (2 * k + 1)) - f (2 * k) 0 = 9 / 2) ∧
      ¬ Filter.Tendsto (fun t ↦ f t (x (t + 1)) - f t 0) Filter.atTop (𝓝 0) := by
  let f : ℕ → ℝ → ℝ := fun t x ↦ if Even t then (1 / 2 : ℝ) * x ^ 2 else 0
  let g : ℕ → ℝ → ℝ := fun t x ↦ if Even t then x else 0
  let L : ℕ → ℝ := fun t ↦ if Even t then 1 else 0
  let normP : ℕ → ℝ := fun t ↦ 1
  let γ : ℕ → ℝ := fun t ↦ if Even t then 1 / 4 else 1 / 2
  let μ : ℕ → ℝ := fun t ↦ if Even t then 1 / 2 else 17 / 32
  let β : ℕ → ℝ := fun t ↦ if Even t then -3 else 3 / 4
  let ξ : ℕ → ℝ := fun t ↦ if Even t then 16 else 1
  let lam : ℕ → ℝ := fun t ↦ 0
  let x : ℕ → ℝ := fun t ↦ if Even t then 0 else 3
  let y : ℕ → ℝ := fun t ↦ if Even t then 3 else 0
  let z : ℕ → ℝ := fun t ↦ 4
  let ε : ℝ := 1 / 2
  refine ⟨f, g, L, normP, γ, μ, β, ξ, lam, x, y, z, ε, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isSmoothConvexBounded_iff]
    refine ⟨fun t ↦ ?_, ⟨1, ?_⟩⟩
    · by_cases ht : Even t
      · simp only [f, g, L, ht, ↓reduceIte]
        exact ⟨by simpa using convexOn_half_sq_sub 0, by simpa using hasLipschitzGrad_half_sq_sub 0⟩
      · simp only [f, g, L, ht, ↓reduceIte]
        exact ⟨convexOn_zero_real, hasLipschitzGrad_zero_real⟩
    · rintro val ⟨t, rfl⟩
      by_cases ht : Even t
      · simp [L, ht]
      · simp [L, ht]
  · rw [hasCommonMinimizer_iff]
    intro t
    by_cases ht : Even t
    · simpa [f, ht] using isMinOn_half_sq_sub 0
    · simpa [f, ht] using isMinOn_zero_real
  · rw [isSmoothnessUpperBound_iff]
    refine ⟨fun t ↦ ?_, ⟨1, by rintro val ⟨t, rfl⟩; simp [normP]⟩⟩
    dsimp only [L, normP]
    split_ifs <;> norm_num
  · intro t
    simp [normP]
  · rw [isHighOrderTuner_iff]
    intro t
    rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
    · have hev : Even (2 * k) := even_two_mul k
      have hodd : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
      simp only [x, y, z, β, μ, γ, normP, g, hev, hodd, ↓reduceIte, smul_eq_mul]
      norm_num
    · have hodd : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
      have hev : Even (2 * k + 1 + 1) := even_two_mul (k + 1)
      simp only [x, y, z, β, μ, γ, normP, g, hev, hodd, ↓reduceIte, smul_eq_mul]
      norm_num
  · norm_num [ε]
  · intro t
    simp only [lam, ε, Set.mem_Icc]
    norm_num
  · intro t
    by_cases ht : Even t <;> simp [ξ, ε, ht] <;> norm_num
  · intro t
    by_cases ht : Even t
    · simp [γ, ht]
    · simp [γ, ht]
      norm_num
  · intro t
    rw [thm2QuadCond_iff, thm2C5_def, thm2C6_def, thm2C7_def]
    rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
    · have hev : Even (2 * k) := even_two_mul k
      have hodd : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
      simp only [γ, μ, β, ξ, lam, hev, hodd, ↓reduceIte]
      norm_num
    · have hodd : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
      have hev : Even (2 * k + 1 + 1) := even_two_mul (k + 1)
      simp only [γ, μ, β, ξ, lam, hev, hodd, ↓reduceIte]
      norm_num
  · have hW : ∀ t : ℕ, lyapW ξ 0 y z t = 32 := by
      intro t
      rw [lyapW_def]
      by_cases ht : Even t <;> simp [ξ, y, z, ht] <;> norm_num
    have hfx : ∀ t : ℕ, f t (x t) - f t 0 = 0 := by
      intro t
      by_cases ht : Even t <;> simp [f, x, ht]
    have htend : Filter.Tendsto (fun t ↦ f t (x t) - f t 0) Filter.atTop (𝓝 0) := by
      simp only [hfx]
      exact tendsto_const_nhds
    have hnext : ∀ k : ℕ, f (2 * k) (x (2 * k + 1)) - f (2 * k) 0 = 9 / 2 := by
      intro k
      have hev : Even (2 * k) := even_two_mul k
      have hodd : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
      simp only [f, x, hev, hodd, ↓reduceIte]
      norm_num
    exact ⟨hW, ⟨32, by rintro val ⟨t, rfl⟩; exact (hW t).le⟩, hfx, htend, hnext,
      not_tendsto_zero_of_even_eq (by norm_num) hnext⟩

/-- Counterexample showing that Theorem 2 (`main.tex` lines 314–328) fails without a positive lower
bound on `\gamma_t`: on `E = ℝ` with `f_t(x) = (1 / 2) * (x - 1) ^ 2` (`x* = 1`), `N_t = L_t = 1`,
`\beta_t = \xi_t = \epsilon = 1 / 2`, `\lambda_t = 0`, and summable step rates
`\gamma_t = \mu_t = 1 / (4 * 2 ^ t)`, all quadratic stability conditions hold and `W_t` is
bounded, yet `f_t(x_t) - f_t(1) ≥ 1 / 8` for all `t : ℕ`. -/
theorem thm2_vanishing_gamma_counterexample :
    ∃ (f : ℕ → ℝ → ℝ) (g : ℕ → ℝ → ℝ) (L normP γ μ β ξ lam x y z : ℕ → ℝ) (ε : ℝ),
      IsSmoothConvexBounded f g L ∧
      HasCommonMinimizer f 1 ∧
      IsSmoothnessUpperBound L normP ∧
      (∀ t : ℕ, 0 < normP t) ∧
      IsHighOrderTuner g γ μ β normP x y z ∧
      0 < ε ∧
      (∀ t : ℕ, lam t ∈ Set.Icc (0 : ℝ) (1 - ε)) ∧
      (∀ t : ℕ, ε ≤ ξ t) ∧
      (∀ t : ℕ, thm2QuadCond γ μ β ξ lam t) ∧
      BddAbove (Set.range (lyapW ξ 1 y z)) ∧
      (∀ t : ℕ, 1 / 8 ≤ f t (x t) - f t 1) ∧
      ¬ Filter.Tendsto (fun t ↦ f t (x t) - f t 1) Filter.atTop (𝓝 0) := by
  let f : ℕ → ℝ → ℝ := fun t x ↦ (1 / 2 : ℝ) * (x - 1) ^ 2
  let g : ℕ → ℝ → ℝ := fun t x ↦ x - 1
  let L : ℕ → ℝ := fun t ↦ 1
  let normP : ℕ → ℝ := fun t ↦ 1
  let γ : ℕ → ℝ := fun t ↦ 1 / (4 * (2 : ℝ) ^ t)
  let μ : ℕ → ℝ := fun t ↦ 1 / (4 * (2 : ℝ) ^ t)
  let β : ℕ → ℝ := fun t ↦ 1 / 2
  let ξ : ℕ → ℝ := fun t ↦ 1 / 2
  let lam : ℕ → ℝ := fun t ↦ 0
  let y : ℕ → ℝ := htY g γ μ β normP 0 0
  let z : ℕ → ℝ := htZ g γ μ β normP 0 0
  let x : ℕ → ℝ := htX g γ μ β normP 0 0
  let ε : ℝ := 1 / 2
  have hγ_pos : ∀ t : ℕ, 0 < γ t := fun t ↦ by dsimp only [γ]; positivity
  have hγ_le : ∀ t : ℕ, γ t ≤ 1 / 4 := by
    intro t
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    dsimp only [γ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have htraj : ∀ t : ℕ, y t = z t ∧ 1 / 2 + 1 / (2 * (2 : ℝ) ^ t) ≤ 1 - z t ∧ 1 - z t ≤ 1 := by
    intro t
    induction t with
    | zero =>
      simp [y, z]
      norm_num
    | succ t ih =>
      rcases ih with ⟨hyz, hlow, hupp⟩
      have hx_eq : x t = z t := by
        dsimp only [x]
        rw [htX_eq]
        change β t * z t + (1 - β t) * y t = z t
        rw [hyz]
        simp only [β]
        ring
      have hy_succ : y (t + 1) = z t - γ t * (z t - 1) := by
        dsimp only [y]
        rw [htY_succ]
        change x t - (μ t / normP t) • g t (x t) = z t - γ t * (z t - 1)
        rw [hx_eq]
        simp [normP, g, μ, γ]
      have hz_succ : z (t + 1) = z t - γ t * (z t - 1) := by
        dsimp only [z]
        rw [htZ_succ]
        change z t - (γ t / normP t) • g t (x t) = z t - γ t * (z t - 1)
        rw [hx_eq]
        simp [normP, g]
      have h1z : 1 - z (t + 1) = (1 - γ t) * (1 - z t) := by
        rw [hz_succ]
        ring
      refine ⟨hy_succ.trans hz_succ.symm, ?_, ?_⟩
      · set u : ℝ := 1 / (2 : ℝ) ^ t
        have hu_pos : 0 < u := by dsimp only [u]; positivity
        have hu_le : u ≤ 1 := by
          dsimp only [u]
          exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
        have hγu : γ t = u / 4 := by
          dsimp only [γ, u]
          ring
        have hnext_u : (1 : ℝ) / (2 * (2 : ℝ) ^ (t + 1)) = u / 4 := by
          dsimp only [u]
          rw [pow_succ]
          ring
        have hlow' : 1 / 2 + u / 2 ≤ 1 - z t := by
          have hu2 : (1 : ℝ) / (2 * (2 : ℝ) ^ t) = u / 2 := by
            dsimp only [u]
            ring
          linarith
        have hmul : (1 - u / 4) * (1 / 2 + u / 2) ≤ (1 - u / 4) * (1 - z t) :=
          mul_le_mul_of_nonneg_left hlow' (by linarith)
        have huv : 0 ≤ u * (1 - u) := mul_nonneg hu_pos.le (sub_nonneg.2 hu_le)
        rw [h1z, hγu, hnext_u]
        linarith
      · have h1 : 1 - γ t ≤ 1 := by linarith [hγ_pos t]
        have h2 : 0 ≤ 1 - z t := by
          have hp : (0 : ℝ) < 1 / (2 * (2 : ℝ) ^ t) := by positivity
          linarith
        rw [h1z]
        nlinarith
  refine ⟨f, g, L, normP, γ, μ, β, ξ, lam, x, y, z, ε, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isSmoothConvexBounded_iff]
    exact ⟨fun t ↦ ⟨convexOn_half_sq_sub 1, hasLipschitzGrad_half_sq_sub 1⟩,
      ⟨1, by rintro val ⟨t, rfl⟩; exact le_rfl⟩⟩
  · rw [hasCommonMinimizer_iff]
    intro t
    exact isMinOn_half_sq_sub 1
  · rw [isSmoothnessUpperBound_iff]
    exact ⟨fun t ↦ le_rfl, ⟨1, by rintro val ⟨t, rfl⟩; exact le_rfl⟩⟩
  · intro t
    exact zero_lt_one
  · exact isHighOrderTuner_ht g γ μ β normP 0 0
  · norm_num [ε]
  · intro t
    simp only [lam, ε, Set.mem_Icc]
    norm_num
  · intro t
    simp only [ξ, ε]
    norm_num
  · intro t
    have hc5 : thm2C5 γ μ ξ lam t < 0 := by
      rw [thm2C5_def]
      simp only [μ, ξ, lam]
      nlinarith [hγ_pos t, hγ_le t]
    rw [thm2QuadCond_iff_of_beta_ne_one hc5 (by simp only [β]; norm_num)]
    rw [thm2C6_def, thm2C5_def, thm2D7_def]
    simp only [μ, ξ, lam, β]
    nlinarith [hγ_pos t, hγ_le t]
  · refine ⟨1, ?_⟩
    rintro val ⟨t, rfl⟩
    rcases htraj t with ⟨hyz, hlow, hupp⟩
    have h1z_nn : 0 ≤ 1 - z t := by
      have hp : (0 : ℝ) < 1 / (2 * (2 : ℝ) ^ t) := by positivity
      linarith
    have hz_sq : ‖z t - 1‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith
    rw [lyapW_def, hyz, sub_self, norm_zero]
    simpa using hz_sq
  · have hsub : ∀ t : ℕ, 1 / 8 ≤ f t (x t) - f t 1 := by
      intro t
      rcases htraj t with ⟨hyz, hlow, hupp⟩
      have hx_eq : x t = z t := by
        dsimp only [x]
        rw [htX_eq]
        change β t * z t + (1 - β t) * y t = z t
        rw [hyz]
        simp only [β]
        ring
      have hp : (0 : ℝ) < 1 / (2 * (2 : ℝ) ^ t) := by positivity
      have hhalf : 1 / 2 ≤ 1 - z t := by linarith
      dsimp only [f]
      rw [hx_eq]
      nlinarith
    exact ⟨hsub, not_tendsto_zero_of_ge (by norm_num) hsub⟩

/-- Counterexample to the equality `V_{t+1} = (1 - \omega_t) V_t` in Proposition 2 (`main.tex` eq.
`\eqref{eq:exp}` line 431 and line 444): on `E = ℝ` with `f_t(x) = x ^ 2 / 2`
(`\sigma_t = L_t = 1`), `N_t = 1`, `\epsilon = \beta_t = \mu_t = \nu_t = 1 / 2`, `\gamma_t = 1 / 4`,
and `(y_0, z_0) = (2, 0)`, all hypotheses of Proposition 2 hold, while
`V_1 = 5 / 8 ≠ 22 / 7 = (1 - \omega_0) V_0`. -/
theorem prop2_equality_counterexample :
    ∃ (f : ℕ → ℝ → ℝ) (g : ℕ → ℝ → ℝ) (σ L normP γ μ β ν x y z : ℕ → ℝ) (ε : ℝ),
      IsSmoothConvexBounded f g L ∧
      HasCommonMinimizer f 0 ∧
      IsSmoothnessUpperBound L normP ∧
      (∀ t : ℕ, 0 < normP t) ∧
      (∀ t : ℕ, 0 < σ t) ∧
      (∀ t : ℕ, StrongConvexOn Set.univ (σ t) (f t)) ∧
      IsHighOrderTuner g γ μ β normP x y z ∧
      0 < ε ∧
      (∀ t : ℕ, β t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t : ℕ, μ t ∈ Set.Icc ε 1) ∧
      (∀ t : ℕ, γ t = μ t / 2) ∧
      (∀ t : ℕ, ν t ∈ Set.Icc ε (1 - ε)) ∧
      lyapV 0 y z 1 = 5 / 8 ∧
      (1 - prop2Omega μ β ν σ normP 0) * lyapV 0 y z 0 = 22 / 7 ∧
      lyapV 0 y z 1 ≠ (1 - prop2Omega μ β ν σ normP 0) * lyapV 0 y z 0 := by
  let f : ℕ → ℝ → ℝ := fun t x ↦ (1 / 2 : ℝ) * x ^ 2
  let g : ℕ → ℝ → ℝ := fun t x ↦ x
  let σ : ℕ → ℝ := fun t ↦ 1
  let L : ℕ → ℝ := fun t ↦ 1
  let normP : ℕ → ℝ := fun t ↦ 1
  let γ : ℕ → ℝ := fun t ↦ 1 / 4
  let μ : ℕ → ℝ := fun t ↦ 1 / 2
  let β : ℕ → ℝ := fun t ↦ 1 / 2
  let ν : ℕ → ℝ := fun t ↦ 1 / 2
  let y : ℕ → ℝ := htY g γ μ β normP 2 0
  let z : ℕ → ℝ := htZ g γ μ β normP 2 0
  let x : ℕ → ℝ := htX g γ μ β normP 2 0
  let ε : ℝ := 1 / 2
  have hf_eq : f = fun t x ↦ (1 / 2 : ℝ) * (x - 0) ^ 2 := by
    ext t x
    ring
  have hg_eq : g = fun t x ↦ x - 0 := by
    ext t x
    ring
  have hx0 : x 0 = 1 := by
    dsimp only [x]
    rw [htX_eq, htY_zero, htZ_zero]
    simp only [β, smul_eq_mul]
    norm_num
  have hy1 : y 1 = 1 / 2 := by
    dsimp only [y]
    rw [htY_succ]
    change x 0 - (μ 0 / normP 0) • g 0 (x 0) = 1 / 2
    rw [hx0]
    simp only [μ, normP, g, smul_eq_mul]
    norm_num
  have hz1 : z 1 = -1 / 4 := by
    dsimp only [z]
    rw [htZ_succ]
    change z 0 - (γ 0 / normP 0) • g 0 (x 0) = -1 / 4
    rw [hx0]
    dsimp only [z]
    rw [htZ_zero]
    simp only [γ, normP, g, smul_eq_mul]
    norm_num
  have hV0 : lyapV 0 y z 0 = 4 := by
    rw [lyapV_def]
    dsimp only [y, z]
    rw [htY_zero, htZ_zero]
    norm_num
  have hV1 : lyapV 0 y z 1 = 5 / 8 := by
    rw [lyapV_def, hy1, hz1]
    norm_num
  have hω : prop2Omega μ β ν σ normP 0 = 3 / 14 := by
    rw [prop2Omega_def, prop2Rho_def]
    simp only [μ, β, ν, σ, normP]
    norm_num
  have hprod : (1 - prop2Omega μ β ν σ normP 0) * lyapV 0 y z 0 = 22 / 7 := by
    rw [hω, hV0]
    norm_num
  refine ⟨f, g, σ, L, normP, γ, μ, β, ν, x, y, z, ε, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, hV1, hprod, ?_⟩
  · rw [isSmoothConvexBounded_iff, hf_eq, hg_eq]
    exact ⟨fun t ↦ ⟨convexOn_half_sq_sub 0, hasLipschitzGrad_half_sq_sub 0⟩,
      ⟨1, by rintro val ⟨t, rfl⟩; exact le_rfl⟩⟩
  · rw [hasCommonMinimizer_iff, hf_eq]
    intro t
    exact isMinOn_half_sq_sub 0
  · rw [isSmoothnessUpperBound_iff]
    exact ⟨fun t ↦ le_rfl, ⟨1, by rintro val ⟨t, rfl⟩; exact le_rfl⟩⟩
  · intro t
    exact zero_lt_one
  · intro t
    exact zero_lt_one
  · rw [hf_eq]
    intro t
    exact strongConvexOn_half_sq_sub 0
  · exact isHighOrderTuner_ht g γ μ β normP 2 0
  · norm_num [ε]
  · intro t
    simp only [β, Set.mem_Icc]
    norm_num
  · intro t
    simp only [μ, ε, Set.mem_Icc]
    norm_num
  · intro t
    simp only [γ, μ]
    norm_num
  · intro t
    simp only [ν, ε, Set.mem_Icc]
    norm_num
  · rw [hV1, hprod]
    norm_num

/-- Counterexample showing that Proposition 2 (`main.tex` line 429) fails at the boundary
`\beta_t = 0`: on `E = ℝ` with `f_t(x) = x ^ 2 / 2` (`\sigma_t = L_t = 1`), `N_t = \mu_t = 1`,
`\gamma_t = \nu_t = \epsilon = 1 / 2`, `\beta_t = 0`, and `(y_0, z_0) = (0, 10)`, all hypotheses of
Proposition 2 hold, while `V_t = 200` for every `t : ℕ`. -/
theorem prop2_zero_beta_counterexample :
    ∃ (f : ℕ → ℝ → ℝ) (g : ℕ → ℝ → ℝ) (σ L normP γ μ β ν x y z : ℕ → ℝ) (ε : ℝ),
      IsSmoothConvexBounded f g L ∧
      HasCommonMinimizer f 0 ∧
      IsSmoothnessUpperBound L normP ∧
      (∀ t : ℕ, 0 < normP t) ∧
      (∀ t : ℕ, 0 < σ t) ∧
      (∀ t : ℕ, StrongConvexOn Set.univ (σ t) (f t)) ∧
      IsHighOrderTuner g γ μ β normP x y z ∧
      0 < ε ∧
      (∀ t : ℕ, β t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t : ℕ, μ t ∈ Set.Icc ε 1) ∧
      (∀ t : ℕ, γ t = μ t / 2) ∧
      (∀ t : ℕ, ν t ∈ Set.Icc ε (1 - ε)) ∧
      (∀ t : ℕ, lyapV 0 y z t = 200) ∧
      ¬ Filter.Tendsto (lyapV 0 y z) Filter.atTop (𝓝 0) := by
  let f : ℕ → ℝ → ℝ := fun t x ↦ (1 / 2 : ℝ) * x ^ 2
  let g : ℕ → ℝ → ℝ := fun t x ↦ x
  let σ : ℕ → ℝ := fun t ↦ 1
  let L : ℕ → ℝ := fun t ↦ 1
  let normP : ℕ → ℝ := fun t ↦ 1
  let γ : ℕ → ℝ := fun t ↦ 1 / 2
  let μ : ℕ → ℝ := fun t ↦ 1
  let β : ℕ → ℝ := fun t ↦ 0
  let ν : ℕ → ℝ := fun t ↦ 1 / 2
  let x : ℕ → ℝ := fun t ↦ 0
  let y : ℕ → ℝ := fun t ↦ 0
  let z : ℕ → ℝ := fun t ↦ 10
  let ε : ℝ := 1 / 2
  have hf_eq : f = fun t x ↦ (1 / 2 : ℝ) * (x - 0) ^ 2 := by
    ext t x
    ring
  have hg_eq : g = fun t x ↦ x - 0 := by
    ext t x
    ring
  have hV : ∀ t : ℕ, lyapV 0 y z t = 200 := by
    intro t
    rw [lyapV_def]
    simp only [y, z]
    norm_num
  refine ⟨f, g, σ, L, normP, γ, μ, β, ν, x, y, z, ε, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, hV, not_tendsto_zero_of_ge (by norm_num) (fun t ↦ (hV t).ge)⟩
  · rw [isSmoothConvexBounded_iff, hf_eq, hg_eq]
    exact ⟨fun t ↦ ⟨convexOn_half_sq_sub 0, hasLipschitzGrad_half_sq_sub 0⟩,
      ⟨1, by rintro val ⟨t, rfl⟩; exact le_rfl⟩⟩
  · rw [hasCommonMinimizer_iff, hf_eq]
    intro t
    exact isMinOn_half_sq_sub 0
  · rw [isSmoothnessUpperBound_iff]
    exact ⟨fun t ↦ le_rfl, ⟨1, by rintro val ⟨t, rfl⟩; exact le_rfl⟩⟩
  · intro t
    exact zero_lt_one
  · intro t
    exact zero_lt_one
  · rw [hf_eq]
    intro t
    exact strongConvexOn_half_sq_sub 0
  · rw [isHighOrderTuner_iff]
    intro t
    simp [x, y, z, β, μ, γ, normP, g]
  · norm_num [ε]
  · intro t
    simp only [β, Set.mem_Icc]
    norm_num
  · intro t
    simp only [μ, ε, Set.mem_Icc]
    norm_num
  · intro t
    simp only [γ, μ]
  · intro t
    simp only [ν, ε, Set.mem_Icc]
    norm_num

/-- Counterexample showing that Proposition 2 (`main.tex` lines 161 and 429) fails when
`\sigma_t = 0`: on `E = ℝ` with `f_t(x) = 0` (`\sigma_t = L_t = 0`), `N_t = 1`,
`\beta_t = \mu_t = \nu_t = \epsilon = 1 / 2`, `\gamma_t = 1 / 4`, and
`y_0 = z_0 = 10 * Real.sqrt 2`, all hypotheses of Proposition 2 hold, while `V_t = 200` for every
`t : ℕ`. -/
theorem prop2_zero_sigma_counterexample :
    ∃ (f : ℕ → ℝ → ℝ) (g : ℕ → ℝ → ℝ) (σ L normP γ μ β ν x y z : ℕ → ℝ) (ε : ℝ),
      IsSmoothConvexBounded f g L ∧
      HasCommonMinimizer f 0 ∧
      IsSmoothnessUpperBound L normP ∧
      (∀ t : ℕ, 0 < normP t) ∧
      (∀ t : ℕ, 0 ≤ σ t) ∧
      (∀ t : ℕ, StrongConvexOn Set.univ (σ t) (f t)) ∧
      IsHighOrderTuner g γ μ β normP x y z ∧
      0 < ε ∧
      (∀ t : ℕ, β t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t : ℕ, μ t ∈ Set.Icc ε 1) ∧
      (∀ t : ℕ, γ t = μ t / 2) ∧
      (∀ t : ℕ, ν t ∈ Set.Icc ε (1 - ε)) ∧
      (∀ t : ℕ, lyapV 0 y z t = 200) ∧
      ¬ Filter.Tendsto (lyapV 0 y z) Filter.atTop (𝓝 0) := by
  let f : ℕ → ℝ → ℝ := fun t x ↦ 0
  let g : ℕ → ℝ → ℝ := fun t x ↦ 0
  let σ : ℕ → ℝ := fun t ↦ 0
  let L : ℕ → ℝ := fun t ↦ 0
  let normP : ℕ → ℝ := fun t ↦ 1
  let γ : ℕ → ℝ := fun t ↦ 1 / 4
  let μ : ℕ → ℝ := fun t ↦ 1 / 2
  let β : ℕ → ℝ := fun t ↦ 1 / 2
  let ν : ℕ → ℝ := fun t ↦ 1 / 2
  let c : ℝ := 10 * Real.sqrt 2
  let x : ℕ → ℝ := fun t ↦ c
  let y : ℕ → ℝ := fun t ↦ c
  let z : ℕ → ℝ := fun t ↦ c
  let ε : ℝ := 1 / 2
  have hV : ∀ t : ℕ, lyapV 0 y z t = 200 := by
    intro t
    rw [lyapV_def]
    simp only [y, z, c, sub_self, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [Real.sq_sqrt zero_le_two]
    norm_num
  refine ⟨f, g, σ, L, normP, γ, μ, β, ν, x, y, z, ε, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, hV, not_tendsto_zero_of_ge (by norm_num) (fun t ↦ (hV t).ge)⟩
  · rw [isSmoothConvexBounded_iff]
    exact ⟨fun t ↦ ⟨convexOn_zero_real, hasLipschitzGrad_zero_real⟩,
      ⟨0, by rintro val ⟨t, rfl⟩; exact le_rfl⟩⟩
  · rw [hasCommonMinimizer_iff]
    intro t
    exact isMinOn_zero_real
  · rw [isSmoothnessUpperBound_iff]
    exact ⟨fun t ↦ zero_le_one, ⟨1, by rintro val ⟨t, rfl⟩; exact le_rfl⟩⟩
  · intro t
    exact zero_lt_one
  · intro t
    exact le_rfl
  · intro t
    exact strongConvexOn_zero_real
  · rw [isHighOrderTuner_iff]
    intro t
    simp [x, y, z, β, μ, γ, normP, g]
    ring
  · norm_num [ε]
  · intro t
    simp only [β, Set.mem_Icc]
    norm_num
  · intro t
    simp only [μ, ε, Set.mem_Icc]
    norm_num
  · intro t
    simp only [γ, μ]
    norm_num
  · intro t
    simp only [ν, ε, Set.mem_Icc]
    norm_num

end Papers.arxiv_2405_13765

end
