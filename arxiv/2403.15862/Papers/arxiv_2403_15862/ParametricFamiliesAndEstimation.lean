module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Fabio Baione,
   "Non-monotone dependence modeling with copulas: an application to the volume-return
   relationship", arXiv:2403.15862 (v1), https://arxiv.org/abs/2403.15862. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15862.MonotoneAndMeasurePreserving
public import Papers.arxiv_2403_15862.NonMonotoneCopula
public import PaperLib.Probability.Copula.Archimedean.Families
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Parametric Generator Families, Likelihood Model Selection, and Tawn Copula Benchmarks

This module formalizes Sections 4 and 5 of Marchione and Baione (`arXiv:2403.15862v1`), covering
the bivariate density formula for non-monotone copulas, log-likelihood estimation, AIC and BIC
model selection criteria, empirical pseudo-observations, the three parametric generator families
`f₁, f₂, f₃`, and the three-parameter Tawn copula and 90°-rotated Tawn type 1 copula benchmarks.

## Main declarations

- `Papers.arxiv_2403_15862.nonMonotoneCopulaDensity`,
  `hasDerivAt_nonMonotoneCopulaDensity`, and `nonMonotoneCopulaDensity_nonneg`:
  the copula density formula (`\label{density}`) obtained by differentiating
  `Q(u, v) = C(u, f(v)) - C(u, f(v) - v)`.
- `Papers.arxiv_2403_15862.logLikelihood`, `aic`, `bic`, and `aic_lt_bic_of_eight_le`:
  sample log-likelihood, Akaike and Bayesian information criteria, and the stronger parameter
  penalty `AIC < BIC` for `n ≥ 8` and `k > 0`.
- `Papers.arxiv_2403_15862.dailyReturn`, `empiricalCdf`, `pseudoObservation`,
  `pseudoObservation_eq_mul_empiricalCdf`, `pseudoObservation_mem_Ioo`, and
  `pseudoObservation_mono`: daily percentage returns and empirical probability integral
  transforms into `(0, 1)`.
- `Papers.arxiv_2403_15862.paramGen1`, `paramGen2`, `paramGen3`, and admissibility theorems
  verifying `IsNonMonotoneGenerator` (Theorem 2, `\label{mainthm}`).
- `Papers.arxiv_2403_15862.tawnPickands`, `tawnCopulaFun`, `tawnCopula`,
  `tawnCopula_one_one_apply_of_pos`, `rotate90Copula`, and `tawnType1RotatedCopula`:
  the three-parameter Tawn copula (`\label{tawncopula}`), its Gumbel copula specialization at
  `ψ₁ = ψ₂ = 1`, and the 90°-rotated Tawn type 1 copula (`\label{tawncopularot}`).

## Source correspondence

- `MarchioneBaione_-_Arxiv.tex`, Section 4 (`\label{methodology}`,
  lines 224–241) and Section 5 (`\label{sec:datierisultati}`, lines 246–381).
- Equations `\label{Qtoest}`, `\label{density}`, `\label{tawncopula}`, and
  `\label{tawncopularot}`.

## Verification

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_15862

open ProbabilityTheory Set

/-! ### 1. Non-Monotone Copula Density, Log-Likelihood, AIC, and BIC (Section 4) -/

/-- Bivariate probability density formula (`\label{density}`, Section 4) for a copula
`Q(u, v) = C(u, f(v)) - C(u, f(v) - v)` constructed from a copula density `c` and a
differentiable generator `f` with derivative `df`:
`q(u, v) = (c(u, f(v)) - c(u, f(v) - v)) * df(v) + c(u, f(v) - v)`. -/
def nonMonotoneCopulaDensity (c : ℝ → ℝ → ℝ) (f df : ℝ → ℝ) (u v : ℝ) : ℝ :=
  (c u (f v) - c u (f v - v)) * df v + c u (f v - v)

/-- Definitional unfolding of `nonMonotoneCopulaDensity`. -/
theorem nonMonotoneCopulaDensity_def (c : ℝ → ℝ → ℝ) (f df : ℝ → ℝ) (u v : ℝ) :
    nonMonotoneCopulaDensity c f df u v =
      (c u (f v) - c u (f v - v)) * df v + c u (f v - v) := (rfl)

/-- Differentiation derivation of Equation `\label{density}`: if `C₁(u, ·)` has derivative
`c(u, ·)` at `f(v)` and `f(v) - v`, and `f` has derivative `df(v)` at `v`, then
`t ↦ C₁(u, f(t)) - C₁(u, f(t) - t)` has derivative
`nonMonotoneCopulaDensity c f df u v` at `v`. -/
theorem hasDerivAt_nonMonotoneCopulaDensity {C₁ c : ℝ → ℝ → ℝ} {f df : ℝ → ℝ} {u v : ℝ}
    (hC₁_fv : HasDerivAt (C₁ u) (c u (f v)) (f v))
    (hC₁_fv_sub : HasDerivAt (C₁ u) (c u (f v - v)) (f v - v))
    (hf : HasDerivAt f (df v) v) :
    HasDerivAt (fun t ↦ C₁ u (f t) - C₁ u (f t - t))
      (nonMonotoneCopulaDensity c f df u v) v := by
  have h1 : HasDerivAt (fun t ↦ C₁ u (f t)) (c u (f v) * df v) v :=
    HasDerivAt.comp v hC₁_fv hf
  have h2 : HasDerivAt (fun t ↦ C₁ u (f t - t)) (c u (f v - v) * (df v - 1)) v :=
    HasDerivAt.comp v hC₁_fv_sub (hf.sub (hasDerivAt_id v))
  convert h1.sub h2 using 1
  rw [nonMonotoneCopulaDensity_def]
  ring

/-- Nonnegativity of `nonMonotoneCopulaDensity` when `c` is nonnegative and `0 ≤ df(v) ≤ 1`. -/
theorem nonMonotoneCopulaDensity_nonneg {c : ℝ → ℝ → ℝ} {f df : ℝ → ℝ} {u v : ℝ}
    (hc₁ : 0 ≤ c u (f v)) (hc₂ : 0 ≤ c u (f v - v))
    (hdf₀ : 0 ≤ df v) (hdf₁ : df v ≤ 1) :
    0 ≤ nonMonotoneCopulaDensity c f df u v := by
  rw [nonMonotoneCopulaDensity_def]
  have hid : (c u (f v) - c u (f v - v)) * df v + c u (f v - v) =
      c u (f v) * df v + c u (f v - v) * (1 - df v) := by ring
  rw [hid]
  exact add_nonneg (mul_nonneg hc₁ hdf₀) (mul_nonneg hc₂ (sub_nonneg.mpr hdf₁))

/-- Sample log-likelihood `ℓ(q; u, v) = ∑_{k=1}^n log q(u_k, v_k)` (Section 4, line 229). -/
def logLikelihood {n : ℕ} (q : ℝ → ℝ → ℝ) (u v : Fin n → ℝ) : ℝ :=
  ∑ k, Real.log (q (u k) (v k))

/-- Definitional unfolding of `logLikelihood`. -/
theorem logLikelihood_def {n : ℕ} (q : ℝ → ℝ → ℝ) (u v : Fin n → ℝ) :
    logLikelihood q u v = ∑ k, Real.log (q (u k) (v k)) := (rfl)

/-- Akaike Information Criterion `AIC = 2k - 2ℓ̂` (Section 4, line 234). -/
def aic (k : ℕ) (maxLogLik : ℝ) : ℝ :=
  2 * (k : ℝ) - 2 * maxLogLik

/-- Definitional unfolding of `aic`. -/
theorem aic_def (k : ℕ) (maxLogLik : ℝ) :
    aic k maxLogLik = 2 * (k : ℝ) - 2 * maxLogLik := (rfl)

/-- Bayesian Information Criterion `BIC = log(n) * k - 2ℓ̂` (Section 4, line 238). -/
def bic (n k : ℕ) (maxLogLik : ℝ) : ℝ :=
  Real.log n * (k : ℝ) - 2 * maxLogLik

/-- Definitional unfolding of `bic`. -/
theorem bic_def (n k : ℕ) (maxLogLik : ℝ) :
    bic n k maxLogLik = Real.log n * (k : ℝ) - 2 * maxLogLik := (rfl)

/-- For sample size `n ≥ 8` and positive parameter count `k > 0`, `AIC < BIC` because
`exp(2) < 8 ≤ n` implies `2 < log(n)` (Section 4, line 240). -/
theorem aic_lt_bic_of_eight_le {n k : ℕ} (hn : 8 ≤ n) (hk : 0 < k) (maxLogLik : ℝ) :
    aic k maxLogLik < bic n k maxLogLik := by
  rw [aic_def, bic_def]
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp2 : Real.exp 2 < (n : ℝ) := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hn' : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hlog : (2 : ℝ) < Real.log (n : ℝ) := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) hexp2
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  nlinarith

/-! ### 2. Daily Returns, Empirical Pseudo-Observations & Parametric Generators (Section 5) -/

/-- Daily percentage return `r_k = (p_k - p_{k-1}) / p_{k-1}` from a price series `p`
(Section 5, line 249). -/
def dailyReturn (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  (p k - p (k - 1)) / p (k - 1)

/-- Definitional unfolding of `dailyReturn`. -/
theorem dailyReturn_def (p : ℕ → ℝ) (k : ℕ) :
    dailyReturn p k = (p k - p (k - 1)) / p (k - 1) := (rfl)

/-- Empirical cumulative distribution function `F̂_x(t) = (1 / n) ∑_{j=1}^n 𝟙(x_j ≤ t)`
(Section 5, line 252). -/
def empiricalCdf {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ((Finset.univ.filter fun j ↦ x j ≤ t).card : ℝ) / n

/-- Definitional unfolding of `empiricalCdf`. -/
theorem empiricalCdf_def {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    empiricalCdf x t = ((Finset.univ.filter fun j ↦ x j ≤ t).card : ℝ) / n := (rfl)

/-- Empirical probability integral transform (pseudo-observation)
`u_k = (1 / (n + 1)) ∑_{j=1}^n 𝟙(x_j ≤ x_k)` (Section 5, lines 252–253). -/
def pseudoObservation {n : ℕ} (x : Fin n → ℝ) (k : Fin n) : ℝ :=
  ((Finset.univ.filter fun j ↦ x j ≤ x k).card : ℝ) / (n + 1)

/-- Definitional unfolding of `pseudoObservation`. -/
theorem pseudoObservation_def {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    pseudoObservation x k = ((Finset.univ.filter fun j ↦ x j ≤ x k).card : ℝ) / (n + 1) := (rfl)

/-- Relation `u_k = (n / (n + 1)) * F̂_x(x_k)` between pseudo-observations and the empirical CDF
for nonempty samples `n ≠ 0` (Section 5, lines 252–253). -/
theorem pseudoObservation_eq_mul_empiricalCdf {n : ℕ} (hn : n ≠ 0) (x : Fin n → ℝ) (k : Fin n) :
    pseudoObservation x k = ((n : ℝ) / (n + 1)) * empiricalCdf x (x k) := by
  rw [pseudoObservation_def, empiricalCdf_def]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp [hn']

/-- Every empirical pseudo-observation lies strictly inside `(0, 1)`. -/
theorem pseudoObservation_mem_Ioo {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    0 < pseudoObservation x k ∧ pseudoObservation x k < 1 := by
  rw [pseudoObservation_def]
  have hmem : k ∈ Finset.univ.filter fun j ↦ x j ≤ x k :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩
  have hpos : (0 : ℝ) < ((Finset.univ.filter fun j ↦ x j ≤ x k).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨k, hmem⟩)
  have hcard_le : ((Finset.univ.filter fun j ↦ x j ≤ x k).card : ℝ) ≤ (n : ℝ) := by
    have hle := Finset.card_filter_le Finset.univ (fun j ↦ x j ≤ x k)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    exact_mod_cast hle
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨div_pos hpos hden, ?_⟩
  rw [div_lt_one hden]
  linarith

/-- Empirical pseudo-observations are monotone with respect to sample values. -/
theorem pseudoObservation_mono {n : ℕ} (x : Fin n → ℝ) {k l : Fin n} (hkl : x k ≤ x l) :
    pseudoObservation x k ≤ pseudoObservation x l := by
  rw [pseudoObservation_def, pseudoObservation_def]
  have hsub : (Finset.univ.filter fun j ↦ x j ≤ x k) ⊆
      Finset.univ.filter fun j ↦ x j ≤ x l := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.trans hkl⟩
  have hcard : ((Finset.univ.filter fun j ↦ x j ≤ x k).card : ℝ) ≤
      ((Finset.univ.filter fun j ↦ x j ≤ x l).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  exact div_le_div_of_nonneg_right hcard (by positivity)

private lemma isNonMonotoneGenerator_of_hasDerivAt {f df : ℝ → ℝ}
    (hf1 : f 1 = 1) (hcont : ContinuousOn f (Set.Icc 0 1))
    (hderiv : ∀ v ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (df v) v)
    (hdf₀ : ∀ v ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ df v)
    (hdf₁ : ∀ v ∈ Set.Ioo (0 : ℝ) 1, df v ≤ 1) :
    IsNonMonotoneGenerator f := by
  have hmono : MonotoneOn f (Set.Icc 0 1) := by
    have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 1)) := fun v hv ↦ by
      rw [interior_Icc] at hv
      exact (hderiv v hv).differentiableAt.differentiableWithinAt
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont hdiff fun v hv ↦ ?_
    rw [interior_Icc] at hv
    rw [(hderiv v hv).deriv]
    exact hdf₀ v hv
  have hsub_mono : MonotoneOn (fun v ↦ v - f v) (Set.Icc 0 1) := by
    have hdiff : DifferentiableOn ℝ (fun v ↦ v - f v) (interior (Set.Icc 0 1)) := fun v hv ↦ by
      rw [interior_Icc] at hv
      exact ((hasDerivAt_id v).sub (hderiv v hv)).differentiableAt.differentiableWithinAt
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (continuousOn_id.sub hcont) hdiff fun v hv ↦ ?_
    rw [interior_Icc] at hv
    have hd : HasDerivAt (fun t ↦ t - f t) (1 - df v) v := (hasDerivAt_id v).sub (hderiv v hv)
    rw [hd.deriv]
    exact sub_nonneg.mpr (hdf₁ v hv)
  refine isNonMonotoneGenerator_iff.mpr ⟨hmono, hf1, fun v hv ↦ ?_, fun v₁ hv₁ v₂ hv₂ hle ↦ ?_⟩
  · have h := hsub_mono hv ⟨zero_le_one, le_rfl⟩ hv.2
    simp only [hf1, sub_self, sub_nonpos] at h
    exact h
  · have h := hsub_mono hv₁ hv₂ hle
    linarith

/-- First parametric generator family `f₁(v; c) = (v + c) / (1 + c)` for `c ≥ 0`
(Section 5, line 265). -/
def paramGen1 (c v : ℝ) : ℝ :=
  (v + c) / (1 + c)

/-- Definitional unfolding of `paramGen1`. -/
theorem paramGen1_def (c v : ℝ) : paramGen1 c v = (v + c) / (1 + c) := (rfl)

/-- For `c ≥ 0`, `paramGen1 c` satisfies `IsNonMonotoneGenerator` (Section 5, line 265). -/
theorem isNonMonotoneGenerator_paramGen1 {c : ℝ} (hc : 0 ≤ c) :
    IsNonMonotoneGenerator (paramGen1 c) := by
  have h1c : 0 < 1 + c := by linarith
  refine isNonMonotoneGenerator_of_hasDerivAt
    (df := fun _ ↦ 1 / (1 + c)) ?_ ?_ (fun v _ ↦ ?_)
    (fun _ _ ↦ div_nonneg zero_le_one h1c.le)
    (fun _ _ ↦ (div_le_one h1c).mpr (by linarith))
  · simp [paramGen1_def, div_self h1c.ne']
  · exact (continuous_id.add continuous_const).div_const (1 + c) |>.continuousOn
  · change HasDerivAt (fun t ↦ (t + c) / (1 + c)) (1 / (1 + c)) v
    have h1 : HasDerivAt (fun t : ℝ ↦ (t + c) / (1 + c)) ((1 + 0) / (1 + c)) v :=
      ((hasDerivAt_id v).add (hasDerivAt_const v c)).div_const (1 + c)
    convert h1 using 1
    ring

/-- Second parametric generator family `f₂(v; a, c) = a v² + (1 - a - c) v + c`
(Section 5, line 266). -/
def paramGen2 (a c v : ℝ) : ℝ :=
  a * v ^ 2 + (1 - a - c) * v + c

/-- Definitional unfolding of `paramGen2`. -/
theorem paramGen2_def (a c v : ℝ) :
    paramGen2 a c v = a * v ^ 2 + (1 - a - c) * v + c := (rfl)

/-- For `0 ≤ a + c ≤ 1` and `0 ≤ 1 + a - c ≤ 1` (satisfied under the paper's `c ≥ 0`
constraints), `paramGen2 a c` satisfies `IsNonMonotoneGenerator` (Section 5, line 266). -/
theorem isNonMonotoneGenerator_paramGen2 {a c : ℝ}
    (hac₀ : 0 ≤ a + c) (hac₁ : a + c ≤ 1) (h1ac₀ : 0 ≤ 1 + a - c) (h1ac₁ : 1 + a - c ≤ 1) :
    IsNonMonotoneGenerator (paramGen2 a c) := by
  refine isNonMonotoneGenerator_of_hasDerivAt
    (df := fun v ↦ 2 * a * v + (1 - a - c)) ?_ ?_ (fun v _ ↦ ?_) (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · simp only [paramGen2_def]; ring
  · change ContinuousOn (fun v ↦ a * v ^ 2 + (1 - a - c) * v + c) (Set.Icc 0 1)
    fun_prop
  · change HasDerivAt (fun t ↦ a * t ^ 2 + (1 - a - c) * t + c) (2 * a * v + (1 - a - c)) v
    have h1 : HasDerivAt (fun t : ℝ ↦ a * t ^ 2 + (1 - a - c) * t + c)
        (a * (2 * v ^ 1) + (1 - a - c) * 1) v :=
      (((hasDerivAt_pow 2 v).const_mul a).add
        ((hasDerivAt_id v).const_mul (1 - a - c))).add_const c
    convert h1 using 1
    ring
  · have hconv : 2 * a * v + (1 - a - c) =
        (1 - v) * (1 - a - c) + v * (1 + a - c) := by ring
    rw [hconv]
    exact add_nonneg (mul_nonneg (by linarith [hv.2]) (by linarith))
      (mul_nonneg hv.1.le h1ac₀)
  · have hconv : 2 * a * v + (1 - a - c) =
        (1 - v) * (1 - a - c) + v * (1 + a - c) := by ring
    rw [hconv]
    have hv0 : 0 ≤ 1 - v := by linarith [hv.2]
    nlinarith [hv.1]

/-- Setting `a = 0` and reparametrizing `c ↦ c / (1 + c)` recovers `paramGen1` from `paramGen2`
(Section 5, line 357). -/
theorem paramGen2_zero_eq_paramGen1 {c : ℝ} (hc : 0 ≤ c) :
    paramGen2 0 (c / (1 + c)) = paramGen1 c := by
  ext v
  simp only [paramGen2_def, paramGen1_def]
  have h1c : 1 + c ≠ 0 := by linarith
  field_simp [h1c]
  ring

/-- Third parametric generator family `f₃(v; a, c) = ((v + c) / (1 + c))^a`
(Section 5, line 267). -/
def paramGen3 (a c v : ℝ) : ℝ :=
  ((v + c) / (1 + c)) ^ a

/-- Definitional unfolding of `paramGen3`. -/
theorem paramGen3_def (a c v : ℝ) :
    paramGen3 a c v = ((v + c) / (1 + c)) ^ a := (rfl)

/-- For `a > 0`, `c > 0`, `a ≤ 1 + c`, and `(c / (1 + c))^(a - 1) ≤ (1 + c) / a`,
`paramGen3 a c` satisfies `IsNonMonotoneGenerator` (Section 5, line 267; `a > 0` and `c > 0` avoid
division by zero in `(1 + c) / a` and `(c / (1 + c))^(a - 1)` when `a < 1`). -/
theorem isNonMonotoneGenerator_paramGen3 {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hac : a ≤ 1 + c) (hderiv : (c / (1 + c)) ^ (a - 1) ≤ (1 + c) / a) :
    IsNonMonotoneGenerator (paramGen3 a c) := by
  have h1c : 0 < 1 + c := by linarith
  refine isNonMonotoneGenerator_of_hasDerivAt
    (df := fun v ↦ (a / (1 + c)) * ((v + c) / (1 + c)) ^ (a - 1)) ?_ ?_
    (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · simp [paramGen3_def, div_self h1c.ne']
  · change ContinuousOn (fun v ↦ ((v + c) / (1 + c)) ^ a) (Set.Icc 0 1)
    refine ContinuousOn.rpow_const ?_ (fun v hv ↦ Or.inl ?_)
    · exact ((continuous_id.add continuous_const).div_const (1 + c)).continuousOn
    · have : 0 < (v + c) / (1 + c) := div_pos (by linarith [hv.1]) h1c
      exact this.ne'
  · change HasDerivAt (fun t ↦ ((t + c) / (1 + c)) ^ a)
        ((a / (1 + c)) * ((v + c) / (1 + c)) ^ (a - 1)) v
    have hbase_pos : 0 < (v + c) / (1 + c) := div_pos (by linarith [hv.1]) h1c
    have hlin : HasDerivAt (fun t : ℝ ↦ (t + c) / (1 + c)) (1 / (1 + c)) v := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t + c) / (1 + c)) ((1 + 0) / (1 + c)) v :=
        ((hasDerivAt_id v).add (hasDerivAt_const v c)).div_const (1 + c)
      convert h1 using 1
      ring
    convert HasDerivAt.rpow_const hlin (Or.inl hbase_pos.ne') using 1
    ring
  · have hbase_nonneg : 0 ≤ (v + c) / (1 + c) := div_nonneg (by linarith [hv.1]) h1c.le
    exact mul_nonneg (div_nonneg ha.le h1c.le) (Real.rpow_nonneg hbase_nonneg _)
  · have hbase_pos : 0 < (v + c) / (1 + c) := div_pos (by linarith [hv.1]) h1c
    have ha_div_le : a / (1 + c) ≤ 1 := (div_le_one h1c).mpr hac
    rcases le_or_gt 1 a with ha1 | ha1
    · have hbase_nonneg : 0 ≤ (v + c) / (1 + c) := hbase_pos.le
      have hbase_le : (v + c) / (1 + c) ≤ 1 := (div_le_one h1c).mpr (by linarith [hv.2])
      have hpow_le : ((v + c) / (1 + c)) ^ (a - 1) ≤ 1 :=
        Real.rpow_le_one hbase_nonneg hbase_le (sub_nonneg.mpr ha1)
      calc (a / (1 + c)) * ((v + c) / (1 + c)) ^ (a - 1)
          ≤ (a / (1 + c)) * 1 := by
            gcongr
        _ ≤ 1 := by linarith
    · have hc_div_pos : 0 < c / (1 + c) := div_pos hc h1c
      have hc_div_le : c / (1 + c) ≤ (v + c) / (1 + c) :=
        div_le_div_of_nonneg_right (by linarith [hv.1]) h1c.le
      have hpow_le : ((v + c) / (1 + c)) ^ (a - 1) ≤ (c / (1 + c)) ^ (a - 1) :=
        Real.rpow_le_rpow_of_nonpos hc_div_pos hc_div_le (sub_nonpos.mpr ha1.le)
      calc (a / (1 + c)) * ((v + c) / (1 + c)) ^ (a - 1)
          ≤ (a / (1 + c)) * (c / (1 + c)) ^ (a - 1) := by
            gcongr
        _ ≤ (a / (1 + c)) * ((1 + c) / a) := by
            gcongr
        _ = 1 := by field_simp [ha.ne', h1c.ne']

/-- Boundary case `a = 0` for `paramGen3`: `paramGen3 0 c = 1` satisfies
`IsNonMonotoneGenerator`. -/
theorem isNonMonotoneGenerator_paramGen3_zero (c : ℝ) :
    IsNonMonotoneGenerator (paramGen3 0 c) := by
  have heq : paramGen3 0 c = fun _ ↦ 1 := by
    ext v; simp [paramGen3_def]
  rw [heq]
  exact isNonMonotoneGenerator_iff.mpr
    ⟨fun _ _ _ _ _ ↦ le_rfl, rfl, fun _ hv ↦ hv.2, fun _ _ _ _ hle ↦ by linarith⟩

/-- Boundary case `a = 1, c ≥ 0` for `paramGen3`: `paramGen3 1 c = paramGen1 c` satisfies
`IsNonMonotoneGenerator`. -/
theorem isNonMonotoneGenerator_paramGen3_one {c : ℝ} (hc : 0 ≤ c) :
    IsNonMonotoneGenerator (paramGen3 1 c) := by
  have heq : paramGen3 1 c = paramGen1 c := by
    ext v; simp [paramGen3_def, paramGen1_def]
  rw [heq]
  exact isNonMonotoneGenerator_paramGen1 hc

/-! ### 3. Tawn Copula, Gumbel Specialization & 90°-Rotated Tawn Type 1 Copula (Section 5) -/

/-- Pickands dependence function `A_{θ, ψ₁, ψ₂}(t)` of the three-parameter Tawn copula
(Section 5, line 374):
`A_{θ, ψ₁, ψ₂}(t) = (ψ₂ - ψ₁) t + (1 - ψ₂) + ((ψ₂ (1 - t))^θ + (ψ₁ t)^θ)^(1 / θ)`. -/
def tawnPickands (θ ψ₁ ψ₂ t : ℝ) : ℝ :=
  (ψ₂ - ψ₁) * t + (1 - ψ₂) + ((ψ₂ * (1 - t)) ^ θ + (ψ₁ * t) ^ θ) ^ (1 / θ)

/-- Definitional unfolding of `tawnPickands`. -/
theorem tawnPickands_def (θ ψ₁ ψ₂ t : ℝ) :
    tawnPickands θ ψ₁ ψ₂ t =
      (ψ₂ - ψ₁) * t + (1 - ψ₂) + ((ψ₂ * (1 - t)) ^ θ + (ψ₁ * t) ^ θ) ^ (1 / θ) := (rfl)

/-- Tail dependence exponent function `H_{θ, ψ₁, ψ₂}(x, y)` of the Tawn copula on `(0, ∞)²`:
`H_{θ, ψ₁, ψ₂}(x, y) = (1 - ψ₁) x + (1 - ψ₂) y + ((ψ₁ x)^θ + (ψ₂ y)^θ)^(1 / θ)`. -/
def tawnExponent (θ ψ₁ ψ₂ x y : ℝ) : ℝ :=
  (1 - ψ₁) * x + (1 - ψ₂) * y + ((ψ₁ * x) ^ θ + (ψ₂ * y) ^ θ) ^ (1 / θ)

/-- Definitional unfolding of `tawnExponent`. -/
theorem tawnExponent_def (θ ψ₁ ψ₂ x y : ℝ) :
    tawnExponent θ ψ₁ ψ₂ x y =
      (1 - ψ₁) * x + (1 - ψ₂) * y + ((ψ₁ * x) ^ θ + (ψ₂ * y) ^ θ) ^ (1 / θ) := (rfl)

/-- Raw bivariate function defining the three-parameter Tawn copula `\label{tawncopula}`
(Section 5, line 370), extended continuously to the boundary of `[0, 1]²`. -/
def tawnCopulaFun (θ ψ₁ ψ₂ : ℝ) (u v : unitInterval) : ℝ :=
  if (u : ℝ) = 0 ∨ (v : ℝ) = 0 then 0
  else if (v : ℝ) = 1 then (u : ℝ)
  else if (u : ℝ) = 1 then (v : ℝ)
  else ((u : ℝ) * v) ^ tawnPickands θ ψ₁ ψ₂ (Real.log u / Real.log ((u : ℝ) * v))

/-- Definitional unfolding of `tawnCopulaFun`. -/
theorem tawnCopulaFun_def (θ ψ₁ ψ₂ : ℝ) (u v : unitInterval) :
    tawnCopulaFun θ ψ₁ ψ₂ u v =
      if (u : ℝ) = 0 ∨ (v : ℝ) = 0 then 0
      else if (v : ℝ) = 1 then (u : ℝ)
      else if (u : ℝ) = 1 then (v : ℝ)
      else ((u : ℝ) * v) ^ tawnPickands θ ψ₁ ψ₂ (Real.log u / Real.log ((u : ℝ) * v)) := (rfl)

private lemma tawnCopulaFun_zero_right (θ ψ₁ ψ₂ : ℝ) (u : unitInterval) :
    tawnCopulaFun θ ψ₁ ψ₂ u 0 = 0 := by
  simp [tawnCopulaFun_def]

private lemma tawnCopulaFun_zero_left (θ ψ₁ ψ₂ : ℝ) (v : unitInterval) :
    tawnCopulaFun θ ψ₁ ψ₂ 0 v = 0 := by
  simp [tawnCopulaFun_def]

private lemma tawnCopulaFun_one_right (θ ψ₁ ψ₂ : ℝ) (u : unitInterval) :
    tawnCopulaFun θ ψ₁ ψ₂ u 1 = u := by
  by_cases hu : (u : ℝ) = 0
  · simp [tawnCopulaFun_def, hu]
  · simp [tawnCopulaFun_def, hu]

private lemma tawnCopulaFun_one_left (θ ψ₁ ψ₂ : ℝ) (v : unitInterval) :
    tawnCopulaFun θ ψ₁ ψ₂ 1 v = v := by
  by_cases hv : (v : ℝ) = 0
  · simp [tawnCopulaFun_def, hv]
  · by_cases hv1 : (v : ℝ) = 1
    · simp [tawnCopulaFun_def, hv1]
    · simp [tawnCopulaFun_def, hv, hv1]

/-- Exponential representation of `tawnCopulaFun` on the open unit square `(0, 1)²`:
`C_{θ, ψ₁, ψ₂}(u, v) = exp(-H_{θ, ψ₁, ψ₂}(-log u, -log v))`. -/
theorem tawnCopulaFun_of_pos {θ ψ₁ ψ₂ : ℝ} (hθ : 1 ≤ θ)
    (hψ₁ : ψ₁ ∈ Set.Icc (0 : ℝ) 1) (hψ₂ : ψ₂ ∈ Set.Icc (0 : ℝ) 1)
    {u v : unitInterval} (hu₀ : 0 < (u : ℝ)) (hu₁ : (u : ℝ) < 1)
    (hv₀ : 0 < (v : ℝ)) (hv₁ : (v : ℝ) < 1) :
    tawnCopulaFun θ ψ₁ ψ₂ u v =
      Real.exp (-tawnExponent θ ψ₁ ψ₂ (-Real.log u) (-Real.log v)) := by
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ
  have huv_pos : 0 < (u : ℝ) * v := mul_pos hu₀ hv₀
  have huv_lt : (u : ℝ) * v < 1 := by nlinarith [unitInterval.le_one v]
  set x : ℝ := -Real.log u
  set y : ℝ := -Real.log v
  have hx : 0 < x := neg_pos.mpr (Real.log_neg hu₀ hu₁)
  have hy : 0 < y := neg_pos.mpr (Real.log_neg hv₀ hv₁)
  have hxy : 0 < x + y := add_pos hx hy
  have hlog_uv : Real.log ((u : ℝ) * v) = -(x + y) := by
    rw [Real.log_mul hu₀.ne' hv₀.ne']
    simp only [x, y]; ring
  have ht_eq : Real.log u / Real.log ((u : ℝ) * v) = x / (x + y) := by
    rw [hlog_uv]
    have : Real.log u = -x := by simp [x]
    rw [this, neg_div_neg_eq]
  have h1t_eq : 1 - x / (x + y) = y / (x + y) := by
    field_simp [hxy.ne']; ring
  have hhom : (x + y) * tawnPickands θ ψ₁ ψ₂ (x / (x + y)) = tawnExponent θ ψ₁ ψ₂ x y := by
    rw [tawnPickands_def, tawnExponent_def, h1t_eq]
    have hmul1 : ψ₂ * (y / (x + y)) = (ψ₂ * y) / (x + y) := by ring
    have hmul2 : ψ₁ * (x / (x + y)) = (ψ₁ * x) / (x + y) := by ring
    rw [hmul1, hmul2,
      Real.div_rpow (mul_nonneg hψ₂.1 hy.le) hxy.le,
      Real.div_rpow (mul_nonneg hψ₁.1 hx.le) hxy.le,
      ← add_div,
      Real.div_rpow (add_nonneg (Real.rpow_nonneg (mul_nonneg hψ₂.1 hy.le) _)
        (Real.rpow_nonneg (mul_nonneg hψ₁.1 hx.le) _)) (Real.rpow_nonneg hxy.le _),
      ← Real.rpow_mul hxy.le, mul_one_div_cancel hθ_pos.ne', Real.rpow_one]
    have hcancel : (x + y) * (((ψ₂ * y) ^ θ + (ψ₁ * x) ^ θ) ^ (1 / θ) / (x + y)) =
        ((ψ₁ * x) ^ θ + (ψ₂ * y) ^ θ) ^ (1 / θ) := by
      rw [mul_div_cancel₀ _ hxy.ne', add_comm ((ψ₂ * y) ^ θ)]
    have hlin : (x + y) * ((ψ₂ - ψ₁) * (x / (x + y)) + (1 - ψ₂)) =
        (1 - ψ₁) * x + (1 - ψ₂) * y := by
      field_simp [hxy.ne']; ring
    linarith [mul_add (x + y) ((ψ₂ - ψ₁) * (x / (x + y)) + (1 - ψ₂))
      (((ψ₂ * y) ^ θ + (ψ₁ * x) ^ θ) ^ (1 / θ) / (x + y))]
  simp only [tawnCopulaFun_def, hu₀.ne', hv₀.ne', or_self, ↓reduceIte, hu₁.ne, hv₁.ne]
  rw [ht_eq, Real.rpow_def_of_pos huv_pos, hlog_uv]
  congr 1
  linarith

private lemma tawnPickands_bounds {θ ψ₁ ψ₂ t : ℝ} (hθ : 1 ≤ θ)
    (hψ₁ : ψ₁ ∈ Set.Icc (0 : ℝ) 1) (hψ₂ : ψ₂ ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    max t (1 - t) ≤ tawnPickands θ ψ₁ ψ₂ t ∧ tawnPickands θ ψ₁ ψ₂ t ≤ 1 := by
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ
  have hinv_nonneg : 0 ≤ 1 / θ := div_nonneg zero_le_one hθ_pos.le
  set a : ℝ := ψ₁ * t
  set b : ℝ := ψ₂ * (1 - t)
  have ha : 0 ≤ a := mul_nonneg hψ₁.1 ht.1
  have hb : 0 ≤ b := mul_nonneg hψ₂.1 (sub_nonneg.mpr ht.2)
  have haθ : 0 ≤ a ^ θ := Real.rpow_nonneg ha θ
  have hbθ : 0 ≤ b ^ θ := Real.rpow_nonneg hb θ
  have ha_le_norm : a ≤ (b ^ θ + a ^ θ) ^ (1 / θ) := by
    calc a = (a ^ θ) ^ (1 / θ) := by
          rw [← Real.rpow_mul ha, mul_one_div_cancel hθ_pos.ne', Real.rpow_one]
      _ ≤ (b ^ θ + a ^ θ) ^ (1 / θ) :=
          Real.rpow_le_rpow haθ (le_add_of_nonneg_left hbθ) hinv_nonneg
  have hb_le_norm : b ≤ (b ^ θ + a ^ θ) ^ (1 / θ) := by
    calc b = (b ^ θ) ^ (1 / θ) := by
          rw [← Real.rpow_mul hb, mul_one_div_cancel hθ_pos.ne', Real.rpow_one]
      _ ≤ (b ^ θ + a ^ θ) ^ (1 / θ) :=
          Real.rpow_le_rpow hbθ (le_add_of_nonneg_right haθ) hinv_nonneg
  have hnorm_le_sum : (b ^ θ + a ^ θ) ^ (1 / θ) ≤ a + b := by
    rcases eq_or_lt_of_le (add_nonneg ha hb) with hs0 | hs_pos
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      simp [ha0, hb0, Real.zero_rpow hθ_pos.ne', Real.zero_rpow (inv_ne_zero hθ_pos.ne')]
    · set s : ℝ := a + b
      have has_le : a / s ≤ 1 := (div_le_one hs_pos).mpr (by linarith)
      have hbs_le : b / s ≤ 1 := (div_le_one hs_pos).mpr (by linarith)
      have ha_pow : (a / s) ^ θ ≤ a / s :=
        Real.rpow_le_self_of_le_one (div_nonneg ha hs_pos.le) has_le hθ
      have hb_pow : (b / s) ^ θ ≤ b / s :=
        Real.rpow_le_self_of_le_one (div_nonneg hb hs_pos.le) hbs_le hθ
      have hsum_div : (b ^ θ + a ^ θ) / s ^ θ ≤ 1 := by
        rw [add_div, ← Real.div_rpow hb hs_pos.le, ← Real.div_rpow ha hs_pos.le]
        have : b / s + a / s = 1 := by
          simp only [s]; field_simp [hs_pos.ne']; rw [add_comm]; exact div_self hs_pos.ne'
        linarith
      have hsum_le : b ^ θ + a ^ θ ≤ s ^ θ :=
        (div_le_one (Real.rpow_pos_of_pos hs_pos θ)).mp hsum_div
      calc (b ^ θ + a ^ θ) ^ (1 / θ)
          ≤ (s ^ θ) ^ (1 / θ) := Real.rpow_le_rpow (add_nonneg hbθ haθ) hsum_le hinv_nonneg
        _ = s := by rw [← Real.rpow_mul hs_pos.le, mul_one_div_cancel hθ_pos.ne', Real.rpow_one]
  rw [tawnPickands_def]
  refine ⟨max_le ?_ ?_, ?_⟩
  · have : ψ₂ * (1 - t) ≤ 1 - t := mul_le_of_le_one_left (sub_nonneg.mpr ht.2) hψ₂.2
    linarith
  · have : ψ₁ * t ≤ t := mul_le_of_le_one_left ht.1 hψ₁.2
    linarith
  · linarith

private lemma tawnCopulaFun_sandwich {θ ψ₁ ψ₂ : ℝ} (hθ : 1 ≤ θ)
    (hψ₁ : ψ₁ ∈ Set.Icc (0 : ℝ) 1) (hψ₂ : ψ₂ ∈ Set.Icc (0 : ℝ) 1)
    (u v : unitInterval) :
    (u : ℝ) * v ≤ tawnCopulaFun θ ψ₁ ψ₂ u v ∧ tawnCopulaFun θ ψ₁ ψ₂ u v ≤ min (u : ℝ) v := by
  have hu0 := unitInterval.nonneg u
  have hu1 := unitInterval.le_one u
  have hv0 := unitInterval.nonneg v
  have hv1 := unitInterval.le_one v
  rcases eq_or_lt_of_le hu0 with hu_eq0 | hu_pos
  · rw [← hu_eq0]
    have h0 : u = 0 := Subtype.ext hu_eq0.symm
    rw [h0, tawnCopulaFun_zero_left]
    simp [hv0]
  rcases eq_or_lt_of_le hv0 with hv_eq0 | hv_pos
  · rw [← hv_eq0]
    have h0 : v = 0 := Subtype.ext hv_eq0.symm
    rw [h0, tawnCopulaFun_zero_right]
    simp [hu0]
  rcases lt_or_eq_of_le hu1 with hu_lt1 | hu_eq1
  · rcases lt_or_eq_of_le hv1 with hv_lt1 | hv_eq1
    · have huv_pos : 0 < (u : ℝ) * v := mul_pos hu_pos hv_pos
      have huv_lt : (u : ℝ) * v < 1 := by nlinarith
      have hlog_u : Real.log u < 0 := Real.log_neg hu_pos hu_lt1
      have hlog_v : Real.log v < 0 := Real.log_neg hv_pos hv_lt1
      have hlog_uv : Real.log ((u : ℝ) * v) = Real.log u + Real.log v :=
        Real.log_mul hu_pos.ne' hv_pos.ne'
      have hlog_uv_neg : Real.log ((u : ℝ) * v) < 0 := by linarith
      set t : ℝ := Real.log u / Real.log ((u : ℝ) * v)
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg_of_nonpos hlog_u.le hlog_uv_neg.le, ?_⟩
        rw [div_le_iff_of_neg hlog_uv_neg]
        linarith
      have hA := tawnPickands_bounds hθ hψ₁ hψ₂ ht_mem
      have hval : tawnCopulaFun θ ψ₁ ψ₂ u v = ((u : ℝ) * v) ^ tawnPickands θ ψ₁ ψ₂ t := by
        simp [tawnCopulaFun_def, hu_pos.ne', hv_pos.ne', hu_lt1.ne, hv_lt1.ne, t]
      rw [hval, Real.rpow_def_of_pos huv_pos]
      refine ⟨?_, le_min ?_ ?_⟩
      · conv_lhs => rw [← Real.exp_log huv_pos]
        exact Real.exp_le_exp.mpr (by nlinarith [hA.2])
      · conv_rhs => rw [← Real.exp_log hu_pos]
        refine Real.exp_le_exp.mpr ?_
        have hle_t : t ≤ tawnPickands θ ψ₁ ψ₂ t := (le_max_left t (1 - t)).trans hA.1
        have hmul : Real.log ((u : ℝ) * v) * tawnPickands θ ψ₁ ψ₂ t ≤
            Real.log ((u : ℝ) * v) * t :=
          mul_le_mul_of_nonpos_left hle_t hlog_uv_neg.le
        have hcancel : Real.log ((u : ℝ) * v) * t = Real.log u :=
          mul_div_cancel₀ _ hlog_uv_neg.ne
        linarith
      · conv_rhs => rw [← Real.exp_log hv_pos]
        refine Real.exp_le_exp.mpr ?_
        have hle_1t : 1 - t ≤ tawnPickands θ ψ₁ ψ₂ t := (le_max_right t (1 - t)).trans hA.1
        have hmul : Real.log ((u : ℝ) * v) * tawnPickands θ ψ₁ ψ₂ t ≤
            Real.log ((u : ℝ) * v) * (1 - t) :=
          mul_le_mul_of_nonpos_left hle_1t hlog_uv_neg.le
        have hcancel : Real.log ((u : ℝ) * v) * (1 - t) = Real.log v := by
          simp only [t]
          rw [hlog_uv]
          field_simp [show Real.log u + Real.log v ≠ 0 by linarith]
          ring
        linarith
    · have h1 : v = 1 := Subtype.ext hv_eq1
      rw [h1, tawnCopulaFun_one_right]
      simp [hu1]
  · have h1 : u = 1 := Subtype.ext hu_eq1
    rw [h1, tawnCopulaFun_one_left]
    simp [hv1]

private lemma continuous_tawnCopulaFun {θ ψ₁ ψ₂ : ℝ} (hθ : 1 ≤ θ)
    (hψ₁ : ψ₁ ∈ Set.Icc (0 : ℝ) 1) (hψ₂ : ψ₂ ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (Function.uncurry (tawnCopulaFun θ ψ₁ ψ₂)) := by
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ
  have hfst : Continuous (fun p : unitInterval × unitInterval ↦ (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hsnd : Continuous (fun p : unitInterval × unitInterval ↦ (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hprod_cont : Continuous (fun p : unitInterval × unitInterval ↦ (p.1 : ℝ) * p.2) :=
    hfst.mul hsnd
  refine continuous_iff_continuousAt.mpr fun ⟨u₀, v₀⟩ ↦ ?_
  have hsqueeze_zero_u (hu : (u₀ : ℝ) = 0) :
      ContinuousAt (Function.uncurry (tawnCopulaFun θ ψ₁ ψ₂)) (u₀, v₀) := by
    have h0 : u₀ = 0 := Subtype.ext hu
    rw [ContinuousAt, Function.uncurry_apply_pair, h0, tawnCopulaFun_zero_left]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun _ : unitInterval × unitInterval ↦ (0 : ℝ))
      (h := fun p : unitInterval × unitInterval ↦ (p.1 : ℝ)) tendsto_const_nhds ?_
      (fun p ↦ (mul_nonneg (unitInterval.nonneg p.1) (unitInterval.nonneg p.2)).trans
        (tawnCopulaFun_sandwich hθ hψ₁ hψ₂ p.1 p.2).1)
      (fun p ↦ (tawnCopulaFun_sandwich hθ hψ₁ hψ₂ p.1 p.2).2.trans (min_le_left _ _))
    simpa [h0] using hfst.tendsto (u₀, v₀)
  have hsqueeze_zero_v (hv : (v₀ : ℝ) = 0) :
      ContinuousAt (Function.uncurry (tawnCopulaFun θ ψ₁ ψ₂)) (u₀, v₀) := by
    have h0 : v₀ = 0 := Subtype.ext hv
    rw [ContinuousAt, Function.uncurry_apply_pair, h0, tawnCopulaFun_zero_right]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun _ : unitInterval × unitInterval ↦ (0 : ℝ))
      (h := fun p : unitInterval × unitInterval ↦ (p.2 : ℝ)) tendsto_const_nhds ?_
      (fun p ↦ (mul_nonneg (unitInterval.nonneg p.1) (unitInterval.nonneg p.2)).trans
        (tawnCopulaFun_sandwich hθ hψ₁ hψ₂ p.1 p.2).1)
      (fun p ↦ (tawnCopulaFun_sandwich hθ hψ₁ hψ₂ p.1 p.2).2.trans (min_le_right _ _))
    simpa [h0] using hsnd.tendsto (u₀, v₀)
  have hsqueeze_one_u (hu : (u₀ : ℝ) = 1) :
      ContinuousAt (Function.uncurry (tawnCopulaFun θ ψ₁ ψ₂)) (u₀, v₀) := by
    have h1 : u₀ = 1 := Subtype.ext hu
    rw [ContinuousAt, Function.uncurry_apply_pair, h1, tawnCopulaFun_one_left]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun p : unitInterval × unitInterval ↦ (p.1 : ℝ) * p.2)
      (h := fun p : unitInterval × unitInterval ↦ (p.2 : ℝ)) ?_ ?_
      (fun p ↦ (tawnCopulaFun_sandwich hθ hψ₁ hψ₂ p.1 p.2).1)
      (fun p ↦ (tawnCopulaFun_sandwich hθ hψ₁ hψ₂ p.1 p.2).2.trans (min_le_right _ _))
    · simpa [h1] using hprod_cont.tendsto (u₀, v₀)
    · simpa [h1] using hsnd.tendsto (u₀, v₀)
  have hsqueeze_one_v (hv : (v₀ : ℝ) = 1) :
      ContinuousAt (Function.uncurry (tawnCopulaFun θ ψ₁ ψ₂)) (u₀, v₀) := by
    have h1 : v₀ = 1 := Subtype.ext hv
    rw [ContinuousAt, Function.uncurry_apply_pair, h1, tawnCopulaFun_one_right]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun p : unitInterval × unitInterval ↦ (p.1 : ℝ) * p.2)
      (h := fun p : unitInterval × unitInterval ↦ (p.1 : ℝ)) ?_ ?_
      (fun p ↦ (tawnCopulaFun_sandwich hθ hψ₁ hψ₂ p.1 p.2).1)
      (fun p ↦ (tawnCopulaFun_sandwich hθ hψ₁ hψ₂ p.1 p.2).2.trans (min_le_left _ _))
    · simpa [h1] using hprod_cont.tendsto (u₀, v₀)
    · simpa [h1] using hfst.tendsto (u₀, v₀)
  rcases eq_or_lt_of_le (unitInterval.nonneg u₀) with hu0 | hu0
  · exact hsqueeze_zero_u hu0.symm
  rcases eq_or_lt_of_le (unitInterval.nonneg v₀) with hv0 | hv0
  · exact hsqueeze_zero_v hv0.symm
  rcases lt_or_eq_of_le (unitInterval.le_one u₀) with hu1 | hu1
  · rcases lt_or_eq_of_le (unitInterval.le_one v₀) with hv1 | hv1
    · let S : Set (unitInterval × unitInterval) :=
        {p | (p.1 : ℝ) ∈ Set.Ioo 0 1 ∧ (p.2 : ℝ) ∈ Set.Ioo 0 1}
      have hS_open : IsOpen S := (isOpen_Ioo.preimage hfst).inter (isOpen_Ioo.preimage hsnd)
      have hS_mem : (u₀, v₀) ∈ S := ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
      let g : unitInterval × unitInterval → ℝ := fun p ↦
        Real.exp (-tawnExponent θ ψ₁ ψ₂ (-Real.log p.1) (-Real.log p.2))
      have hg_cont : ContinuousAt g (u₀, v₀) := by
        refine Real.continuous_exp.continuousAt.comp (ContinuousAt.neg ?_)
        have hlog1 :
            ContinuousAt (fun p : unitInterval × unitInterval ↦ -Real.log p.1) (u₀, v₀) :=
          ((Real.continuousAt_log hu0.ne').comp
            (f := fun p : unitInterval × unitInterval ↦ (p.1 : ℝ))
            (hfst.continuousAt (x := (u₀, v₀)))).neg
        have hlog2 :
            ContinuousAt (fun p : unitInterval × unitInterval ↦ -Real.log p.2) (u₀, v₀) :=
          ((Real.continuousAt_log hv0.ne').comp
            (f := fun p : unitInterval × unitInterval ↦ (p.2 : ℝ))
            (hsnd.continuousAt (x := (u₀, v₀)))).neg
        have hterm1 : ContinuousAt (fun p : unitInterval × unitInterval ↦
            (1 - ψ₁) * (-Real.log p.1) + (1 - ψ₂) * (-Real.log p.2)) (u₀, v₀) :=
          (continuousAt_const.mul hlog1).add (continuousAt_const.mul hlog2)
        have hpow1 : ContinuousAt (fun p : unitInterval × unitInterval ↦
            (ψ₁ * (-Real.log p.1)) ^ θ) (u₀, v₀) :=
          (continuousAt_const.mul hlog1).rpow_const (Or.inr hθ_pos.le)
        have hpow2 : ContinuousAt (fun p : unitInterval × unitInterval ↦
            (ψ₂ * (-Real.log p.2)) ^ θ) (u₀, v₀) :=
          (continuousAt_const.mul hlog2).rpow_const (Or.inr hθ_pos.le)
        have hnorm : ContinuousAt (fun p : unitInterval × unitInterval ↦
            ((ψ₁ * (-Real.log p.1)) ^ θ + (ψ₂ * (-Real.log p.2)) ^ θ) ^ (1 / θ)) (u₀, v₀) :=
          (hpow1.add hpow2).rpow_const (Or.inr (div_nonneg zero_le_one hθ_pos.le))
        convert hterm1.add hnorm using 1
        ext p; simp only [tawnExponent_def, Pi.add_apply]
      refine hg_cont.congr ?_
      filter_upwards [hS_open.mem_nhds hS_mem] with p hp
      exact (tawnCopulaFun_of_pos hθ hψ₁ hψ₂ hp.1.1 hp.1.2 hp.2.1 hp.2.2).symm
    · exact hsqueeze_one_v hv1
  · exact hsqueeze_one_u hu1

private lemma monotoneOn_Ioo_of_hasDerivAt {φ φ' : ℝ → ℝ}
    (hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' x) x)
    (hnonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ φ' x) :
    MonotoneOn φ (Set.Ioo 0 1) := by
  have hdiff : DifferentiableOn ℝ φ (interior (Set.Ioo 0 1)) := fun x hx ↦ by
    rw [isOpen_Ioo.interior_eq] at hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ hdiff fun x hx ↦ ?_
  · rw [isOpen_Ioo.interior_eq] at hdiff
    exact hdiff.continuousOn
  · rw [isOpen_Ioo.interior_eq] at hx
    rw [(hd x hx).deriv]
    exact hnonneg x hx

private lemma tawn_exp_rectVol_nonneg {θ ψ₁ ψ₂ : ℝ} (hθ : 1 < θ)
    (hψ₁ : 0 < ψ₁) (hψ₁_le : ψ₁ ≤ 1) (hψ₂ : 0 < ψ₂) (hψ₂_le : ψ₂ ≤ 1)
    {u₁ u₂ v₁ v₂ : ℝ} (hu₁ : 0 < u₁) (hu : u₁ ≤ u₂) (hu₂ : u₂ < 1)
    (hv₁ : 0 < v₁) (hv : v₁ ≤ v₂) (hv₂ : v₂ < 1) :
    0 ≤ Real.exp (-tawnExponent θ ψ₁ ψ₂ (-Real.log u₂) (-Real.log v₂)) -
        Real.exp (-tawnExponent θ ψ₁ ψ₂ (-Real.log u₂) (-Real.log v₁)) -
        Real.exp (-tawnExponent θ ψ₁ ψ₂ (-Real.log u₁) (-Real.log v₂)) +
        Real.exp (-tawnExponent θ ψ₁ ψ₂ (-Real.log u₁) (-Real.log v₁)) := by
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  let S : ℝ → ℝ → ℝ := fun u v ↦
    (ψ₁ * (-Real.log u)) ^ θ + (ψ₂ * (-Real.log v)) ^ θ
  let H : ℝ → ℝ → ℝ := fun u v ↦
    tawnExponent θ ψ₁ ψ₂ (-Real.log u) (-Real.log v)
  let Hu : ℝ → ℝ → ℝ := fun u v ↦
    (1 - ψ₁) + ψ₁ * (ψ₁ * (-Real.log u)) ^ (θ - 1) * (S u v) ^ (1 / θ - 1)
  let Hv : ℝ → ℝ → ℝ := fun u v ↦
    (1 - ψ₂) + ψ₂ * (ψ₂ * (-Real.log v)) ^ (θ - 1) * (S u v) ^ (1 / θ - 1)
  let Huv : ℝ → ℝ → ℝ := fun u v ↦
    ψ₁ * (ψ₁ * (-Real.log u)) ^ (θ - 1) * (1 / θ - 1) * (S u v) ^ (1 / θ - 2) *
      (θ * (ψ₂ * (-Real.log v)) ^ (θ - 1) * ψ₂)
  let F : ℝ → ℝ → ℝ := fun u v ↦ Real.exp (-H u v)
  let Fu : ℝ → ℝ → ℝ := fun u v ↦ (1 / u) * F u v * Hu u v
  let Fuv : ℝ → ℝ → ℝ := fun u v ↦ (1 / (u * v)) * F u v * (Hu u v * Hv u v - Huv u v)
  have hx_pos : ∀ {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → 0 < ψ₁ * (-Real.log u) := fun hu' ↦
    mul_pos hψ₁ (neg_pos.mpr (Real.log_neg hu'.1 hu'.2))
  have hy_pos : ∀ {v : ℝ}, v ∈ Set.Ioo (0 : ℝ) 1 → 0 < ψ₂ * (-Real.log v) := fun hv' ↦
    mul_pos hψ₂ (neg_pos.mpr (Real.log_neg hv'.1 hv'.2))
  have hS_pos : ∀ {u v : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → v ∈ Set.Ioo (0 : ℝ) 1 → 0 < S u v :=
    fun hu' hv' ↦
      add_pos (Real.rpow_pos_of_pos (hx_pos hu') θ) (Real.rpow_pos_of_pos (hy_pos hv') θ)
  have hH_du : ∀ {u v : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → v ∈ Set.Ioo (0 : ℝ) 1 →
      HasDerivAt (fun t ↦ H t v) (-(1 / u) * Hu u v) u := by
    intro u v hu' hv'
    have hlog : HasDerivAt (fun t ↦ ψ₁ * (-Real.log t)) (ψ₁ * (-(1 / u))) u := by
      convert ((Real.hasDerivAt_log hu'.1.ne').neg).const_mul ψ₁ using 1
      ring
    have hpow1 : HasDerivAt (fun t ↦ (ψ₁ * (-Real.log t)) ^ θ)
        (θ * (ψ₁ * (-Real.log u)) ^ (θ - 1) * (ψ₁ * (-(1 / u)))) u := by
      convert HasDerivAt.rpow_const hlog (Or.inl (hx_pos hu').ne') using 1
      ring
    have hS_d : HasDerivAt (fun t ↦ S t v)
        (θ * (ψ₁ * (-Real.log u)) ^ (θ - 1) * (ψ₁ * (-(1 / u)))) u := by
      simpa only [S] using hpow1.add_const ((ψ₂ * (-Real.log v)) ^ θ)
    have hnorm_d : HasDerivAt (fun t ↦ (S t v) ^ (1 / θ))
        ((1 / θ) * (S u v) ^ (1 / θ - 1) *
          (θ * (ψ₁ * (-Real.log u)) ^ (θ - 1) * (ψ₁ * (-(1 / u))))) u := by
      convert HasDerivAt.rpow_const hS_d (Or.inl (hS_pos hu' hv').ne') using 1
      ring
    have hlin_d : HasDerivAt (fun t ↦ (1 - ψ₁) * (-Real.log t) + (1 - ψ₂) * (-Real.log v))
        ((1 - ψ₁) * (-(1 / u))) u := by
      convert (((Real.hasDerivAt_log hu'.1.ne').neg).const_mul (1 - ψ₁)).add_const _ using 1
      ring
    convert hlin_d.add hnorm_d using 1
    · ext t; simp only [H, tawnExponent_def, S, Pi.add_apply]
    · simp only [Hu]
      have h1 : (1 : ℝ) / θ - 1 = (1 - θ) / θ := by field_simp [hθ_pos.ne']
      rw [h1]
      field_simp [hθ_pos.ne']
      ring
  have hH_dv : ∀ {u v : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → v ∈ Set.Ioo (0 : ℝ) 1 →
      HasDerivAt (fun t ↦ H u t) (-(1 / v) * Hv u v) v := by
    intro u v hu' hv'
    have hlog : HasDerivAt (fun t ↦ ψ₂ * (-Real.log t)) (ψ₂ * (-(1 / v))) v := by
      convert ((Real.hasDerivAt_log hv'.1.ne').neg).const_mul ψ₂ using 1
      ring
    have hpow2 : HasDerivAt (fun t ↦ (ψ₂ * (-Real.log t)) ^ θ)
        (θ * (ψ₂ * (-Real.log v)) ^ (θ - 1) * (ψ₂ * (-(1 / v)))) v := by
      convert HasDerivAt.rpow_const hlog (Or.inl (hy_pos hv').ne') using 1
      ring
    have hS_d : HasDerivAt (fun t ↦ S u t)
        (θ * (ψ₂ * (-Real.log v)) ^ (θ - 1) * (ψ₂ * (-(1 / v)))) v := by
      simpa only [S] using hpow2.const_add ((ψ₁ * (-Real.log u)) ^ θ)
    have hnorm_d : HasDerivAt (fun t ↦ (S u t) ^ (1 / θ))
        ((1 / θ) * (S u v) ^ (1 / θ - 1) *
          (θ * (ψ₂ * (-Real.log v)) ^ (θ - 1) * (ψ₂ * (-(1 / v))))) v := by
      convert HasDerivAt.rpow_const hS_d (Or.inl (hS_pos hu' hv').ne') using 1
      ring
    have hlin_d : HasDerivAt (fun t ↦ (1 - ψ₁) * (-Real.log u) + (1 - ψ₂) * (-Real.log t))
        ((1 - ψ₂) * (-(1 / v))) v := by
      convert (((Real.hasDerivAt_log hv'.1.ne').neg).const_mul (1 - ψ₂)).const_add _ using 1
      ring
    convert hlin_d.add hnorm_d using 1
    · ext t; simp only [H, tawnExponent_def, S, Pi.add_apply]
    · simp only [Hv]
      have h1 : (1 : ℝ) / θ - 1 = (1 - θ) / θ := by field_simp [hθ_pos.ne']
      rw [h1]
      field_simp [hθ_pos.ne']
      ring
  have hHu_dv : ∀ {u v : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → v ∈ Set.Ioo (0 : ℝ) 1 →
      HasDerivAt (fun t ↦ Hu u t) (-(1 / v) * Huv u v) v := by
    intro u v hu' hv'
    have hlog : HasDerivAt (fun t ↦ ψ₂ * (-Real.log t)) (ψ₂ * (-(1 / v))) v := by
      convert ((Real.hasDerivAt_log hv'.1.ne').neg).const_mul ψ₂ using 1
      ring
    have hpow2 : HasDerivAt (fun t ↦ (ψ₂ * (-Real.log t)) ^ θ)
        (θ * (ψ₂ * (-Real.log v)) ^ (θ - 1) * (ψ₂ * (-(1 / v)))) v := by
      convert HasDerivAt.rpow_const hlog (Or.inl (hy_pos hv').ne') using 1
      ring
    have hS_d : HasDerivAt (fun t ↦ S u t)
        (θ * (ψ₂ * (-Real.log v)) ^ (θ - 1) * (ψ₂ * (-(1 / v)))) v := by
      simpa only [S] using hpow2.const_add ((ψ₁ * (-Real.log u)) ^ θ)
    have hpowS : HasDerivAt (fun t ↦ (S u t) ^ (1 / θ - 1))
        ((1 / θ - 1) * (S u v) ^ (1 / θ - 1 - 1) *
          (θ * (ψ₂ * (-Real.log v)) ^ (θ - 1) * (ψ₂ * (-(1 / v))))) v := by
      convert HasDerivAt.rpow_const hS_d (Or.inl (hS_pos hu' hv').ne') using 1
      ring
    have hmul : HasDerivAt (fun t ↦ (1 - ψ₁) +
        ψ₁ * (ψ₁ * (-Real.log u)) ^ (θ - 1) * (S u t) ^ (1 / θ - 1))
        (ψ₁ * (ψ₁ * (-Real.log u)) ^ (θ - 1) *
          ((1 / θ - 1) * (S u v) ^ (1 / θ - 1 - 1) *
            (θ * (ψ₂ * (-Real.log v)) ^ (θ - 1) * (ψ₂ * (-(1 / v)))))) v :=
      (hpowS.const_mul (ψ₁ * (ψ₁ * (-Real.log u)) ^ (θ - 1))).const_add (1 - ψ₁)
    convert hmul using 1
    simp only [Huv, S]
    have hexp : (1 : ℝ) / θ - 1 - 1 = 1 / θ - 2 := by ring
    rw [hexp]
    ring
  have hF_du : ∀ {u v : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → v ∈ Set.Ioo (0 : ℝ) 1 →
      HasDerivAt (fun t ↦ F t v) (Fu u v) u := by
    intro u v hu' hv'
    have hexp : HasDerivAt (fun t ↦ Real.exp (-H t v))
        (Real.exp (-H u v) * -(-(1 / u) * Hu u v)) u :=
      (hH_du hu' hv').neg.exp
    convert hexp using 1
    simp only [F, Fu]; ring
  have hFu_dv : ∀ {u v : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → v ∈ Set.Ioo (0 : ℝ) 1 →
      HasDerivAt (fun t ↦ Fu u t) (Fuv u v) v := by
    intro u v hu' hv'
    have hF_dv : HasDerivAt (fun t ↦ F u t) (F u v * (1 / v) * Hv u v) v := by
      have hexp := (hH_dv hu' hv').neg.exp
      convert hexp using 1
      simp only [F]
      dsimp
      ring
    have hprod : HasDerivAt (fun t ↦ (1 / u) * (F u t * Hu u t))
        ((1 / u) * ((F u v * (1 / v) * Hv u v) * Hu u v + F u v * (-(1 / v) * Huv u v))) v :=
      (hF_dv.mul (hHu_dv hu' hv')).const_mul (1 / u)
    have heq_fn : (fun t ↦ Fu u t) = (fun t ↦ (1 / u) * (F u t * Hu u t)) := by
      ext t; simp only [Fu]; ring
    rw [heq_fn]
    convert hprod using 1
    simp only [Fuv]
    field_simp [hu'.1.ne', hv'.1.ne']
    ring
  have hFuv_nonneg : ∀ {u v : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → v ∈ Set.Ioo (0 : ℝ) 1 →
      0 ≤ Fuv u v := by
    intro u v hu' hv'
    have hHu0 : 0 ≤ Hu u v :=
      add_nonneg (sub_nonneg.mpr hψ₁_le) (mul_nonneg
        (mul_nonneg hψ₁.le (Real.rpow_nonneg (hx_pos hu').le _))
        (Real.rpow_nonneg (hS_pos hu' hv').le _))
    have hHv0 : 0 ≤ Hv u v :=
      add_nonneg (sub_nonneg.mpr hψ₂_le) (mul_nonneg
        (mul_nonneg hψ₂.le (Real.rpow_nonneg (hy_pos hv').le _))
        (Real.rpow_nonneg (hS_pos hu' hv').le _))
    have h1θ : 1 / θ - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one hθ_pos).mpr hθ.le)
    have hHuv0 : Huv u v ≤ 0 := by
      have h1 : 0 ≤ ψ₁ * (ψ₁ * (-Real.log u)) ^ (θ - 1) :=
        mul_nonneg hψ₁.le (Real.rpow_nonneg (hx_pos hu').le _)
      have h2 : 0 ≤ (S u v) ^ (1 / θ - 2) * (θ * (ψ₂ * (-Real.log v)) ^ (θ - 1) * ψ₂) :=
        mul_nonneg (Real.rpow_nonneg (hS_pos hu' hv').le _)
          (mul_nonneg (mul_nonneg hθ_pos.le (Real.rpow_nonneg (hy_pos hv').le _)) hψ₂.le)
      have hid : Huv u v = (ψ₁ * (ψ₁ * (-Real.log u)) ^ (θ - 1)) *
          ((1 / θ - 1) * ((S u v) ^ (1 / θ - 2) *
            (θ * (ψ₂ * (-Real.log v)) ^ (θ - 1) * ψ₂))) := by
        simp only [Huv]; ring
      rw [hid]
      exact mul_nonpos_of_nonneg_of_nonpos h1 (mul_nonpos_of_nonpos_of_nonneg h1θ h2)
    have hpos_pref : 0 ≤ (1 / (u * v)) * F u v :=
      mul_nonneg (div_nonneg zero_le_one (mul_nonneg hu'.1.le hv'.1.le)) (Real.exp_pos _).le
    exact mul_nonneg hpos_pref (sub_nonneg.mpr (hHuv0.trans (mul_nonneg hHu0 hHv0)))
  have hFu_mono : ∀ {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → 0 ≤ Fu u v₂ - Fu u v₁ := by
    intro u hu'
    have hm := monotoneOn_Ioo_of_hasDerivAt (fun v hv' ↦ hFu_dv hu' hv')
      (fun v hv' ↦ hFuv_nonneg hu' hv')
    exact sub_nonneg.mpr (hm ⟨hv₁, hv.trans_lt hv₂⟩ ⟨hv₁.trans_le hv, hv₂⟩ hv)
  have hF_diff_mono : MonotoneOn (fun u ↦ F u v₂ - F u v₁) (Set.Ioo 0 1) :=
    monotoneOn_Ioo_of_hasDerivAt
      (fun u hu' ↦ (hF_du hu' ⟨hv₁.trans_le hv, hv₂⟩).sub (hF_du hu' ⟨hv₁, hv.trans_lt hv₂⟩))
      (fun u hu' ↦ hFu_mono hu')
  have hres := hF_diff_mono ⟨hu₁, hu.trans_lt hu₂⟩ ⟨hu₁.trans_le hu, hu₂⟩ hu
  simp only [F, H] at hres
  linarith

private lemma tawnCopulaFun_eq_indep_of_deg {θ ψ₁ ψ₂ : ℝ} (hθ : 1 ≤ θ)
    (hψ₁ : ψ₁ ∈ Set.Icc (0 : ℝ) 1) (hψ₂ : ψ₂ ∈ Set.Icc (0 : ℝ) 1)
    (hdeg : θ = 1 ∨ ψ₁ = 0 ∨ ψ₂ = 0) (u v : unitInterval) :
    tawnCopulaFun θ ψ₁ ψ₂ u v = (u : ℝ) * v := by
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu0
  · have h0 : u = 0 := Subtype.ext hu0.symm
    rw [h0, tawnCopulaFun_zero_left]; simp
  rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv0
  · have h0 : v = 0 := Subtype.ext hv0.symm
    rw [h0, tawnCopulaFun_zero_right]; simp
  rcases lt_or_eq_of_le (unitInterval.le_one u) with hu1 | hu1
  · rcases lt_or_eq_of_le (unitInterval.le_one v) with hv1 | hv1
    · rw [tawnCopulaFun_of_pos hθ hψ₁ hψ₂ hu0 hu1 hv0 hv1]
      set x : ℝ := -Real.log u
      set y : ℝ := -Real.log v
      have hx : 0 ≤ x := neg_nonneg.mpr (Real.log_nonpos hu0.le (unitInterval.le_one u))
      have hy : 0 ≤ y := neg_nonneg.mpr (Real.log_nonpos hv0.le (unitInterval.le_one v))
      have hH : tawnExponent θ ψ₁ ψ₂ x y = x + y := by
        rw [tawnExponent_def]
        rcases hdeg with rfl | rfl | rfl
        · simp; ring
        · simp [Real.zero_rpow hθ_pos.ne', ← Real.rpow_mul (mul_nonneg hψ₂.1 hy),
            mul_inv_cancel₀ hθ_pos.ne']
          ring
        · simp [Real.zero_rpow hθ_pos.ne', ← Real.rpow_mul (mul_nonneg hψ₁.1 hx),
            mul_inv_cancel₀ hθ_pos.ne']
          ring
      rw [hH]
      simp only [x, y, neg_add_rev, neg_neg]
      rw [add_comm, Real.exp_add, Real.exp_log hu0, Real.exp_log hv0]
    · have h1 : v = 1 := Subtype.ext hv1
      rw [h1, tawnCopulaFun_one_right]; simp
  · have h1 : u = 1 := Subtype.ext hu1
    rw [h1, tawnCopulaFun_one_left]; simp

private lemma exists_unit_interior_approx {a b : unitInterval} (hab : a < b) :
    ∃ (s₁ s₂ : ℕ → unitInterval),
      Filter.Tendsto s₁ Filter.atTop (nhds a) ∧
      Filter.Tendsto s₂ Filter.atTop (nhds b) ∧
      ∀ n, 0 < (s₁ n : ℝ) ∧ (s₁ n : ℝ) ≤ (s₂ n : ℝ) ∧ (s₂ n : ℝ) < 1 := by
  have hdu : 0 < (b : ℝ) - a := sub_pos.mpr hab
  have hstep : Filter.Tendsto (fun n : ℕ ↦ ((b : ℝ) - a) / (3 * ((n : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ ((b : ℝ) - a) / 3 * (1 / ((n : ℝ) + 1)))
        Filter.atTop (nhds (((b : ℝ) - a) / 3 * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    convert h1 using 1
    · ext n; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
    · simp only [mul_zero]
  have hbnd : ∀ n : ℕ, 0 < ((b : ℝ) - a) / (3 * ((n : ℝ) + 1)) ∧
      2 * (((b : ℝ) - a) / (3 * ((n : ℝ) + 1))) < (b : ℝ) - a := by
    intro n
    refine ⟨by positivity, ?_⟩
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  let s₁ : ℕ → unitInterval := fun n ↦ ⟨(a : ℝ) + ((b : ℝ) - a) / (3 * ((n : ℝ) + 1)),
    by linarith [(hbnd n).1, unitInterval.nonneg a],
    by linarith [(hbnd n).2, unitInterval.le_one b]⟩
  let s₂ : ℕ → unitInterval := fun n ↦ ⟨(b : ℝ) - ((b : ℝ) - a) / (3 * ((n : ℝ) + 1)),
    by linarith [(hbnd n).2, unitInterval.nonneg a],
    by linarith [(hbnd n).1, unitInterval.le_one b]⟩
  refine ⟨s₁, s₂, ?_, ?_, fun n ↦ ?_⟩
  · rw [tendsto_subtype_rng]; simpa using tendsto_const_nhds.add hstep
  · rw [tendsto_subtype_rng]; simpa using tendsto_const_nhds.sub hstep
  · dsimp [s₁, s₂]
    refine ⟨by linarith [(hbnd n).1, unitInterval.nonneg a],
      by linarith [(hbnd n).2],
      by linarith [(hbnd n).1, unitInterval.le_one b]⟩

private lemma tawnCopulaFun_rectVol_nonneg_of_lt {θ ψ₁ ψ₂ : ℝ} (hθ : 1 < θ)
    (hψ₁ : 0 < ψ₁) (hψ₁_le : ψ₁ ≤ 1) (hψ₂ : 0 < ψ₂) (hψ₂_le : ψ₂ ≤ 1)
    {u₁ u₂ v₁ v₂ : unitInterval} (hu_lt : u₁ < u₂) (hv_lt : v₁ < v₂) :
    0 ≤ tawnCopulaFun θ ψ₁ ψ₂ u₂ v₂ - tawnCopulaFun θ ψ₁ ψ₂ u₂ v₁ -
        tawnCopulaFun θ ψ₁ ψ₂ u₁ v₂ + tawnCopulaFun θ ψ₁ ψ₂ u₁ v₁ := by
  have hθ_ge : 1 ≤ θ := hθ.le
  have hψ₁_mem : ψ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hψ₁.le, hψ₁_le⟩
  have hψ₂_mem : ψ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hψ₂.le, hψ₂_le⟩
  have hcont := continuous_tawnCopulaFun hθ_ge hψ₁_mem hψ₂_mem
  obtain ⟨u₁s, u₂s, hu₁_lim, hu₂_lim, hu_prop⟩ := exists_unit_interior_approx hu_lt
  obtain ⟨v₁s, v₂s, hv₁_lim, hv₂_lim, hv_prop⟩ := exists_unit_interior_approx hv_lt
  have hlim22 : Filter.Tendsto (fun n ↦ tawnCopulaFun θ ψ₁ ψ₂ (u₂s n) (v₂s n))
      Filter.atTop (nhds (tawnCopulaFun θ ψ₁ ψ₂ u₂ v₂)) := by
    have hpair : Filter.Tendsto (fun n ↦ (u₂s n, v₂s n)) Filter.atTop (nhds (u₂, v₂)) := by
      rw [nhds_prod_eq]; exact hu₂_lim.prodMk hv₂_lim
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      (hcont.tendsto (u₂, v₂)).comp hpair
  have hlim21 : Filter.Tendsto (fun n ↦ tawnCopulaFun θ ψ₁ ψ₂ (u₂s n) (v₁s n))
      Filter.atTop (nhds (tawnCopulaFun θ ψ₁ ψ₂ u₂ v₁)) := by
    have hpair : Filter.Tendsto (fun n ↦ (u₂s n, v₁s n)) Filter.atTop (nhds (u₂, v₁)) := by
      rw [nhds_prod_eq]; exact hu₂_lim.prodMk hv₁_lim
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      (hcont.tendsto (u₂, v₁)).comp hpair
  have hlim12 : Filter.Tendsto (fun n ↦ tawnCopulaFun θ ψ₁ ψ₂ (u₁s n) (v₂s n))
      Filter.atTop (nhds (tawnCopulaFun θ ψ₁ ψ₂ u₁ v₂)) := by
    have hpair : Filter.Tendsto (fun n ↦ (u₁s n, v₂s n)) Filter.atTop (nhds (u₁, v₂)) := by
      rw [nhds_prod_eq]; exact hu₁_lim.prodMk hv₂_lim
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      (hcont.tendsto (u₁, v₂)).comp hpair
  have hlim11 : Filter.Tendsto (fun n ↦ tawnCopulaFun θ ψ₁ ψ₂ (u₁s n) (v₁s n))
      Filter.atTop (nhds (tawnCopulaFun θ ψ₁ ψ₂ u₁ v₁)) := by
    have hpair : Filter.Tendsto (fun n ↦ (u₁s n, v₁s n)) Filter.atTop (nhds (u₁, v₁)) := by
      rw [nhds_prod_eq]; exact hu₁_lim.prodMk hv₁_lim
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      (hcont.tendsto (u₁, v₁)).comp hpair
  have hvol_lim : Filter.Tendsto
      (fun n ↦ tawnCopulaFun θ ψ₁ ψ₂ (u₂s n) (v₂s n) - tawnCopulaFun θ ψ₁ ψ₂ (u₂s n) (v₁s n) -
        tawnCopulaFun θ ψ₁ ψ₂ (u₁s n) (v₂s n) + tawnCopulaFun θ ψ₁ ψ₂ (u₁s n) (v₁s n))
      Filter.atTop
      (nhds (tawnCopulaFun θ ψ₁ ψ₂ u₂ v₂ - tawnCopulaFun θ ψ₁ ψ₂ u₂ v₁ -
        tawnCopulaFun θ ψ₁ ψ₂ u₁ v₂ + tawnCopulaFun θ ψ₁ ψ₂ u₁ v₁)) :=
    ((hlim22.sub hlim21).sub hlim12).add hlim11
  refine ge_of_tendsto' hvol_lim fun n ↦ ?_
  obtain ⟨hu₁s_pos, hu_le_s, hu₂s_lt1⟩ := hu_prop n
  obtain ⟨hv₁s_pos, hv_le_s, hv₂s_lt1⟩ := hv_prop n
  have h22 : tawnCopulaFun θ ψ₁ ψ₂ (u₂s n) (v₂s n) =
      Real.exp (-tawnExponent θ ψ₁ ψ₂ (-Real.log (u₂s n)) (-Real.log (v₂s n))) :=
    tawnCopulaFun_of_pos hθ_ge hψ₁_mem hψ₂_mem
      (hu₁s_pos.trans_le hu_le_s) hu₂s_lt1 (hv₁s_pos.trans_le hv_le_s) hv₂s_lt1
  have h21 : tawnCopulaFun θ ψ₁ ψ₂ (u₂s n) (v₁s n) =
      Real.exp (-tawnExponent θ ψ₁ ψ₂ (-Real.log (u₂s n)) (-Real.log (v₁s n))) :=
    tawnCopulaFun_of_pos hθ_ge hψ₁_mem hψ₂_mem
      (hu₁s_pos.trans_le hu_le_s) hu₂s_lt1 hv₁s_pos (hv_le_s.trans_lt hv₂s_lt1)
  have h12 : tawnCopulaFun θ ψ₁ ψ₂ (u₁s n) (v₂s n) =
      Real.exp (-tawnExponent θ ψ₁ ψ₂ (-Real.log (u₁s n)) (-Real.log (v₂s n))) :=
    tawnCopulaFun_of_pos hθ_ge hψ₁_mem hψ₂_mem
      hu₁s_pos (hu_le_s.trans_lt hu₂s_lt1) (hv₁s_pos.trans_le hv_le_s) hv₂s_lt1
  have h11 : tawnCopulaFun θ ψ₁ ψ₂ (u₁s n) (v₁s n) =
      Real.exp (-tawnExponent θ ψ₁ ψ₂ (-Real.log (u₁s n)) (-Real.log (v₁s n))) :=
    tawnCopulaFun_of_pos hθ_ge hψ₁_mem hψ₂_mem
      hu₁s_pos (hu_le_s.trans_lt hu₂s_lt1) hv₁s_pos (hv_le_s.trans_lt hv₂s_lt1)
  rw [h22, h21, h12, h11]
  exact tawn_exp_rectVol_nonneg hθ hψ₁ hψ₁_le hψ₂ hψ₂_le
    hu₁s_pos hu_le_s hu₂s_lt1 hv₁s_pos hv_le_s hv₂s_lt1

/-- For `θ ≥ 1` and `ψ₁, ψ₂ ∈ [0, 1]`, `tawnCopulaFun θ ψ₁ ψ₂` satisfies all bivariate copula
axioms (`ProbabilityTheory.IsCopula`). -/
theorem isCopula_tawnCopulaFun {θ ψ₁ ψ₂ : ℝ} (hθ : 1 ≤ θ)
    (hψ₁ : ψ₁ ∈ Set.Icc (0 : ℝ) 1) (hψ₂ : ψ₂ ∈ Set.Icc (0 : ℝ) 1) :
    IsCopula (tawnCopulaFun θ ψ₁ ψ₂) := by
  refine isCopula_iff.mpr ⟨tawnCopulaFun_zero_right θ ψ₁ ψ₂, tawnCopulaFun_zero_left θ ψ₁ ψ₂,
    tawnCopulaFun_one_right θ ψ₁ ψ₂, tawnCopulaFun_one_left θ ψ₁ ψ₂, fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩
  by_cases hdeg : θ = 1 ∨ ψ₁ = 0 ∨ ψ₂ = 0
  · simp only [tawnCopulaFun_eq_indep_of_deg hθ hψ₁ hψ₂ hdeg]
    have hfac : (u₂ : ℝ) * v₂ - (u₂ : ℝ) * v₁ - (u₁ : ℝ) * v₂ + (u₁ : ℝ) * v₁ =
        ((u₂ : ℝ) - u₁) * ((v₂ : ℝ) - v₁) := by ring
    rw [hfac]
    exact mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
  push Not at hdeg
  rcases hdeg with ⟨hθ1, hψ₁0, hψ₂0⟩
  rcases eq_or_lt_of_le hu with rfl | hu_lt
  · ring_nf; exact le_rfl
  rcases eq_or_lt_of_le hv with rfl | hv_lt
  · ring_nf; exact le_rfl
  exact tawnCopulaFun_rectVol_nonneg_of_lt (lt_of_le_of_ne hθ (Ne.symm hθ1))
    (lt_of_le_of_ne hψ₁.1 (Ne.symm hψ₁0)) hψ₁.2
    (lt_of_le_of_ne hψ₂.1 (Ne.symm hψ₂0)) hψ₂.2 hu_lt hv_lt

/-- Bundled three-parameter Tawn copula `C_{θ, ψ₁, ψ₂}` (`\label{tawncopula}`, Section 5,
line 370) for `θ ≥ 1` and `ψ₁, ψ₂ ∈ [0, 1]`. -/
def tawnCopula (θ ψ₁ ψ₂ : ℝ) (hθ : 1 ≤ θ)
    (hψ₁ : ψ₁ ∈ Set.Icc (0 : ℝ) 1) (hψ₂ : ψ₂ ∈ Set.Icc (0 : ℝ) 1) : Copula :=
  Copula.ofIsCopula (tawnCopulaFun θ ψ₁ ψ₂) (isCopula_tawnCopulaFun hθ hψ₁ hψ₂)

/-- Pointwise evaluation of `tawnCopula`. -/
@[simp, grind =] theorem tawnCopula_apply (θ ψ₁ ψ₂ : ℝ) (hθ : 1 ≤ θ)
    (hψ₁ : ψ₁ ∈ Set.Icc (0 : ℝ) 1) (hψ₂ : ψ₂ ∈ Set.Icc (0 : ℝ) 1) (u v : unitInterval) :
    tawnCopula θ ψ₁ ψ₂ hθ hψ₁ hψ₂ u v = tawnCopulaFun θ ψ₁ ψ₂ u v :=
  Copula.ofIsCopula_apply (tawnCopulaFun θ ψ₁ ψ₂) (isCopula_tawnCopulaFun hθ hψ₁ hψ₂) u v

/-- For `ψ₁ = ψ₂ = 1`, the Tawn copula specializes to the Gumbel copula
`C_{θ, 1, 1}(u, v) = exp(-((-log u)^θ + (-log v)^θ)^(1 / θ))` on `(0, 1)²`
(Section 5, line 376). -/
theorem tawnCopula_one_one_apply_of_pos {θ : ℝ} (hθ : 1 ≤ θ)
    {u v : unitInterval} (hu₀ : 0 < (u : ℝ)) (hu₁ : (u : ℝ) < 1)
    (hv₀ : 0 < (v : ℝ)) (hv₁ : (v : ℝ) < 1) :
    tawnCopula θ 1 1 hθ (Set.right_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one) u v =
      Real.exp (-(((-Real.log u) ^ θ + (-Real.log v) ^ θ) ^ (1 / θ))) := by
  rw [tawnCopula_apply,
    tawnCopulaFun_of_pos hθ (Set.right_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one) hu₀ hu₁ hv₀ hv₁]
  simp [tawnExponent_def]

/-- Counterclockwise `90°` rotation of a bivariate copula:
`C^{Rot}(u, v) = v - C(1 - u, v)` (Section 5, line 378). -/
def rotate90Copula (C : Copula) : Copula :=
  Copula.ofIsCopula (fun u v ↦ (v : ℝ) - C (unitInterval.symm u) v) (isCopula_iff.mpr
    ⟨fun u ↦ by simp, fun v ↦ by simp, fun u ↦ by simp [unitInterval.coe_symm_eq],
      fun v ↦ by simp, fun u₁ u₂ v₁ v₂ hu hv ↦ by
        have h := C.rectVol_nonneg (unitInterval.symm_le_symm.mpr hu) hv
        rw [Copula.rectVol_def] at h
        linarith⟩)

/-- Pointwise evaluation of `rotate90Copula`. -/
@[simp, grind =] theorem rotate90Copula_apply (C : Copula) (u v : unitInterval) :
    rotate90Copula C u v = (v : ℝ) - C (unitInterval.symm u) v :=
  Copula.ofIsCopula_apply _ _ u v

/-- The `90°`-rotated Tawn type 1 copula (`\label{tawncopularot}`, Section 5, line 378):
`C_{θ, ψ₁}^{Rot}(u, v) = v - C_{θ, ψ₁, 1}(1 - u, v)` for `θ ≥ 1` and `ψ₁ ∈ [0, 1]`. -/
def tawnType1RotatedCopula (θ ψ₁ : ℝ) (hθ : 1 ≤ θ) (hψ₁ : ψ₁ ∈ Set.Icc (0 : ℝ) 1) : Copula :=
  rotate90Copula (tawnCopula θ ψ₁ 1 hθ hψ₁ (Set.right_mem_Icc.mpr zero_le_one))

/-- Pointwise evaluation of `tawnType1RotatedCopula`. -/
@[simp, grind =] theorem tawnType1RotatedCopula_apply (θ ψ₁ : ℝ) (hθ : 1 ≤ θ)
    (hψ₁ : ψ₁ ∈ Set.Icc (0 : ℝ) 1) (u v : unitInterval) :
    tawnType1RotatedCopula θ ψ₁ hθ hψ₁ u v =
      (v : ℝ) - tawnCopula θ ψ₁ 1 hθ hψ₁ (Set.right_mem_Icc.mpr zero_le_one)
        (unitInterval.symm u) v :=
  rotate90Copula_apply _ u v

/-- Concrete non-triviality check: combining the Tawn/Gumbel copula (`θ = 2`, `ψ₁ = ψ₂ = 1`)
with the quadratic generator `paramGen2 (-1/4) (1/2)` produces a valid non-monotone copula. -/
def exampleTawnParamGen2Copula : Copula :=
  nonMonotoneCopula
    (tawnCopula 2 1 1 (by norm_num) (Set.right_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one))
    (isNonMonotoneGenerator_paramGen2 (a := -1 / 4) (c := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- Combining the Clayton copula (`θ = 2`) with the power generator `paramGen3 (1/2) (1/2)`
also satisfies all Theorem 2 admissibility hypotheses jointly. -/
def exampleClaytonParamGen3Copula : Copula :=
  nonMonotoneCopula
    (Copula.clayton 2 (by norm_num))
    (isNonMonotoneGenerator_paramGen3 (a := 1 / 2) (c := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by
        have h : ((1 / 2 : ℝ) / (1 + 1 / 2)) ^ (1 / 2 - 1 : ℝ) = Real.sqrt 3 := by
          have h1 : (1 / 2 : ℝ) / (1 + 1 / 2) = 3⁻¹ := by norm_num
          have h2 : (1 / 2 - 1 : ℝ) = -(1 / 2) := by norm_num
          rw [h1, h2, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
            ← Real.sqrt_eq_rpow]
        have hrhs : (1 + (1 / 2 : ℝ)) / (1 / 2) = 3 := by norm_num
        rw [h, hrhs]
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩))

/-- Concrete evaluation of `exampleTawnParamGen2Copula` at `(1/2, 1/2)` using the Gumbel
specialization `tawnCopula_one_one_apply_of_pos`. -/
theorem exampleTawnParamGen2Copula_apply_half :
    exampleTawnParamGen2Copula ⟨1 / 2, by norm_num, by norm_num⟩
      ⟨1 / 2, by norm_num, by norm_num⟩ =
      Real.exp (-(((-Real.log (1 / 2)) ^ (2 : ℝ) +
          (-Real.log (13 / 16)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ))) -
        Real.exp (-(((-Real.log (1 / 2)) ^ (2 : ℝ) +
          (-Real.log (5 / 16)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ))) := by
  have hf : paramGen2 (-1 / 4) (1 / 2) (1 / 2) = 13 / 16 := by
    rw [paramGen2_def]; norm_num
  have hsub : paramGen2 (-1 / 4) (1 / 2) (1 / 2) - (1 / 2 : ℝ) = 5 / 16 := by
    rw [hf]; norm_num
  rw [exampleTawnParamGen2Copula, nonMonotoneCopula_apply,
    Copula.cdf_of_mem_Icc _ (by norm_num) (by rw [hf]; norm_num),
    Copula.cdf_of_mem_Icc _ (by norm_num) (by rw [hsub]; norm_num),
    tawnCopula_one_one_apply_of_pos (θ := 2) (by norm_num)
      (by norm_num) (by norm_num) (by dsimp only; rw [hf]; norm_num)
      (by dsimp only; rw [hf]; norm_num),
    tawnCopula_one_one_apply_of_pos (θ := 2) (by norm_num)
      (by norm_num) (by norm_num) (by dsimp only; rw [hsub]; norm_num)
      (by dsimp only; rw [hsub]; norm_num)]
  simp only [hf]; norm_num

/-- Joint non-vacuity and non-triviality witness: `exampleClaytonParamGen3Copula` satisfies
all hypotheses of Theorem 2 and `paramGen3` jointly and differs from `Copula.indep`
at `(1/2, 1/6)` (`Q(1/2, 1/6) < 1/12`). -/
theorem exampleClaytonParamGen3Copula_ne_indep :
    exampleClaytonParamGen3Copula ≠ Copula.indep := by
  intro heq
  have hval := congr_arg
    (fun C : Copula ↦ C ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1 / 6, by norm_num, by norm_num⟩)
    heq
  have hf : paramGen3 (1 / 2) (1 / 2) (1 / 6) = 2 / 3 := by
    rw [paramGen3_def]
    have hbase : ((1 / 6 : ℝ) + 1 / 2) / (1 + 1 / 2) = (2 / 3) ^ (2 : ℕ) := by norm_num
    rw [hbase, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
  have hsub : paramGen3 (1 / 2) (1 / 2) (1 / 6) - (1 / 6 : ℝ) = 1 / 2 := by
    rw [hf]; norm_num
  rw [exampleClaytonParamGen3Copula, nonMonotoneCopula_apply,
    Copula.cdf_of_mem_Icc _ (by norm_num) (by rw [hf]; norm_num),
    Copula.cdf_of_mem_Icc _ (by norm_num) (by rw [hsub]; norm_num),
    Copula.clayton_apply_of_pos (θ := 2) (by norm_num)
      (by norm_num) (by dsimp only; rw [hf]; norm_num),
    Copula.clayton_apply_of_pos (θ := 2) (by norm_num)
      (by norm_num) (by dsimp only; rw [hsub]; norm_num),
    Copula.indep_apply] at hval
  simp only [hf] at hval
  norm_num at hval
  have hc1 : (21 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 / Real.sqrt 21 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], inv_div]
  have hc2 : (7 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 7)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  rw [hc1, hc2] at hval
  have hsq21 : (9 / 2 : ℝ) < Real.sqrt 21 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq7 : Real.sqrt 7 < (27 / 10 : ℝ) :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have h1 : 2 / Real.sqrt 21 < 4 / 9 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith
  have h2 : (10 / 27 : ℝ) < (Real.sqrt 7)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
    linarith
  linarith

/-- Parametric generator `paramGen1` specialization of `nonMonotoneCopulaDensity`:
for `c ≥ 0`, the derivative `1 / (1 + c)` gives a nonnegative density whenever `c_cop ≥ 0`. -/
theorem nonMonotoneCopulaDensity_paramGen1_nonneg {c : ℝ} (hc : 0 ≤ c) {c_cop : ℝ → ℝ → ℝ}
    {u v : ℝ} (h1 : 0 ≤ c_cop u (paramGen1 c v))
    (h2 : 0 ≤ c_cop u (paramGen1 c v - v)) :
    0 ≤ nonMonotoneCopulaDensity c_cop (paramGen1 c) (fun _ ↦ 1 / (1 + c)) u v :=
  nonMonotoneCopulaDensity_nonneg h1 h2 (div_nonneg zero_le_one (by linarith))
    ((div_le_one (by linarith)).mpr (by linarith))

/-- Counterexample to the reversed Fréchet–Hoeffding inequalities printed in Section 2 (line 106):
for `C = Copula.indep` at `(1/2, 1/2)`, `C(1/2, 1/2) = 1/4`, which violates both
`min(1/2, 1/2) ≤ C(1/2, 1/2)` and `C(1/2, 1/2) ≤ max(1/2 + 1/2 - 1, 0)`. -/
theorem indep_half_violates_reversed_frechet :
    let u : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    ¬ (min (u : ℝ) u ≤ Copula.indep u u) ∧
      ¬ (Copula.indep u u ≤ max ((u : ℝ) + u - 1) 0) := by
  dsimp only
  rw [Copula.indep_apply]
  norm_num

/-- Counterexample showing why `0 < c` is needed in `isNonMonotoneGenerator_paramGen3` when
`0 < a < 1` (Section 5, line 267): for `a = 1/2` and `c = 0`, `paramGen3 (1/2) 0 (1/4) = 1/2`,
violating `f(1/4) - f(0) ≤ 1/4 - 0`. -/
theorem not_isNonMonotoneGenerator_paramGen3_half_zero :
    ¬ IsNonMonotoneGenerator (paramGen3 (1 / 2) 0) := by
  intro hf
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h14 : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlip := hf.sub_le_sub h0 h14 (by norm_num)
  have hv0 : paramGen3 (1 / 2) 0 0 = 0 := by
    rw [paramGen3_def]; norm_num
  have hv14 : paramGen3 (1 / 2) 0 (1 / 4) = 1 / 2 := by
    rw [paramGen3_def]
    have hbase : ((1 / 4 : ℝ) + 0) / (1 + 0) = (1 / 2) ^ (2 : ℕ) := by norm_num
    rw [hbase, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
  rw [hv0, hv14] at hlip
  linarith

end Papers.arxiv_2403_15862
