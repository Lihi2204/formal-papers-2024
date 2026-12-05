module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Lee, C. A. Morales, "L-shadowing lemma
   for the Cauchy equation", arXiv:2406.03951v1, https://arxiv.org/abs/2406.03951. Original paper
   Copyright © 2024 K. Lee, C. A. Morales, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03951.Defs
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Preliminary Lemmas (Section 2)

This module formalizes Section 2 (`\label{sec2}`, Preliminary lemmas) of K. Lee and
C. A. Morales, *L-shadowing lemma for the Cauchy equation* (`arXiv:2406.03951v1`), together with
Part 2 of Example 1 from Section 1:

* `IsUniformlyContracting` and `IsEventuallyContractive` (`main.tex:268-284`).
* **Lemma 1 (`\label{federal}`, `main.tex:278-297`)**: `lemma_federal`,
  `hasStrongLShadowing_of_isEventuallyContractive`, `hasLShadowing_of_isEventuallyContractive`,
  `hasStrongShadowing_of_isEventuallyContractive`, and `hasShadowing_of_isEventuallyContractive`,
  formalizing the contraction-mapping argument on sequences (`federalGamma`, `federalFixedPoint`)
  from `main.tex:299-409`.
* **Example 1, Part 2 (`main.tex:173-174`)**:
  `cauchyHasLShadowing_of_isUniformlyExponentiallyStable` and
  `cauchyHasShadowing_of_isUniformlyExponentiallyStable`.
* **Lemma 2 (`\label{abe}`, `main.tex:415-434`)**: `lemma_abe`,
  `hasStrongLShadowing_of_invertible_decay`, and `hasStrongShadowing_of_invertible_decay`,
  formalizing the convergent backward series $x = x_0 + \sum_{k=1}^\infty T(\hat{t}_k)^{-1} h_{k-1}$
  from `main.tex:436-534`.
* **Lemma 3 (`\label{lanza}`, `main.tex:542-548`)**: `lemma_lanza`, `lemma_lanza_shadowing`,
  `hasLShadowing_subspace_of_retraction`, `hasShadowing_subspace_of_retraction`, and
  `cauchyHasLShadowing_restrict_of_isCompl`, formalizing the invariant direct-sum restriction
  proof from `main.tex:551-591`.

All proofs run under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Metric Set TauCeti.Semigroups
open scoped NNReal Topology

namespace Papers.arxiv_2406_03951

/-! ### Section 2.1: Uniformly and eventually contractive semiflows & Lemma 1 -/

/-- A semiflow `T` on a metric space `X` is *uniformly contracting* if there is `λ > 0` such that
`dist (T t x) (T t y) ≤ e^{-t λ} dist x y` for all `x, y ∈ X` and `t ≥ 0` (`main.tex:268-272`). -/
def IsUniformlyContracting {X : Type*} [PseudoMetricSpace X] (T : ℝ → X → X) : Prop :=
  ∃ lam > 0, ∀ (x y : X) (t : ℝ), 0 ≤ t →
    dist (T t x) (T t y) ≤ Real.exp (-t * lam) * dist x y

theorem isUniformlyContracting_def {X : Type*} [PseudoMetricSpace X] (T : ℝ → X → X) :
    IsUniformlyContracting T =
      (∃ lam > 0, ∀ (x y : X) (t : ℝ), 0 ≤ t →
        dist (T t x) (T t y) ≤ Real.exp (-t * lam) * dist x y) := by
  rfl

@[simp, grind =]
theorem isUniformlyContracting_iff {X : Type*} [PseudoMetricSpace X] {T : ℝ → X → X} :
    IsUniformlyContracting T ↔
      ∃ lam > 0, ∀ (x y : X) (t : ℝ), 0 ≤ t →
        dist (T t x) (T t y) ≤ Real.exp (-t * lam) * dist x y := by
  rw [isUniformlyContracting_def]

/-- A semiflow `T` on a metric space `X` is *eventually contractive* with constants `K, λ > 0` if
`dist (T t x) (T t y) ≤ K e^{-λ t} dist x y` for all `x, y ∈ X` and `t ≥ 0` (`main.tex:280-284`). -/
def IsEventuallyContractive {X : Type*} [PseudoMetricSpace X] (T : ℝ → X → X)
    (K lam : ℝ) : Prop :=
  0 < K ∧ 0 < lam ∧ ∀ (x y : X) (t : ℝ), 0 ≤ t →
    dist (T t x) (T t y) ≤ K * Real.exp (-lam * t) * dist x y

theorem isEventuallyContractive_def {X : Type*} [PseudoMetricSpace X] (T : ℝ → X → X)
    (K lam : ℝ) :
    IsEventuallyContractive T K lam =
      (0 < K ∧ 0 < lam ∧ ∀ (x y : X) (t : ℝ), 0 ≤ t →
        dist (T t x) (T t y) ≤ K * Real.exp (-lam * t) * dist x y) := by
  rfl

@[simp, grind =]
theorem isEventuallyContractive_iff {X : Type*} [PseudoMetricSpace X] {T : ℝ → X → X}
    {K lam : ℝ} :
    IsEventuallyContractive T K lam ↔
      0 < K ∧ 0 < lam ∧ ∀ (x y : X) (t : ℝ), 0 ≤ t →
        dist (T t x) (T t y) ≤ K * Real.exp (-lam * t) * dist x y := by
  rw [isEventuallyContractive_def]

theorem IsUniformlyContracting.exists_isEventuallyContractive
    {X : Type*} [PseudoMetricSpace X] {T : ℝ → X → X} (h : IsUniformlyContracting T) :
    ∃ lam > 0, IsEventuallyContractive T 1 lam := by
  obtain ⟨lam, hlam, hbound⟩ := h
  refine ⟨lam, hlam, zero_lt_one, hlam, fun x y t ht ↦ ?_⟩
  rw [one_mul, show -lam * t = -t * lam by ring]
  exact hbound x y t ht

/-- The sequence operator $\Gamma(y)_0 = x_0$, $\Gamma(y)_{i+1} = T(t_i) y_i$ from the proof of
Lemma 1 (`main.tex:324-330`). -/
def federalGamma {X : Type*} (T : ℝ → X → X) (x : ℕ → X) (t : ℕ → ℝ) (y : ℕ → X) : ℕ → X
  | 0 => x 0
  | i + 1 => T (t i) (y i)

@[simp, grind =]
theorem federalGamma_zero {X : Type*} (T : ℝ → X → X) (x : ℕ → X) (t : ℕ → ℝ) (y : ℕ → X) :
    federalGamma T x t y 0 = x 0 := by
  rfl

@[simp, grind =]
theorem federalGamma_succ {X : Type*} (T : ℝ → X → X) (x : ℕ → X) (t : ℕ → ℝ) (y : ℕ → X)
    (i : ℕ) : federalGamma T x t y (i + 1) = T (t i) (y i) := by
  rfl

/-- The explicit fixed point $y_i = T(\hat{t}_i) x_0$ of $\Gamma$ in the proof of Lemma 1
(`main.tex:374`). -/
def federalFixedPoint {X : Type*} (T : ℝ → X → X) (x : ℕ → X) (t : ℕ → ℝ) (i : ℕ) : X :=
  T (accumTime t i) (x 0)

theorem federalFixedPoint_def {X : Type*} (T : ℝ → X → X) (x : ℕ → X) (t : ℕ → ℝ) (i : ℕ) :
    federalFixedPoint T x t i = T (accumTime t i) (x 0) := by
  rfl

/-- Equation `\eqref{dady}` (`main.tex:367-375`): for any semiflow `T` and positive jump times
`t_i ≥ R > 0`, a sequence `y : ℕ → X` is a fixed point of `federalGamma T x t` if and only if
`y_i = T(\hat{t}_i) x_0` for all `i ≥ 0`. -/
theorem federalGamma_eq_self_iff {X : Type*} [TopologicalSpace X] {T : ℝ → X → X}
    (hT : IsSemiflow T) (x : ℕ → X) {t : ℕ → ℝ} {R : ℝ} (hR : 0 ≤ R) (ht : ∀ j, R ≤ t j)
    (y : ℕ → X) :
    federalGamma T x t y = y ↔ y = federalFixedPoint T x t := by
  constructor
  · intro hfix
    ext i
    induction i with
    | zero =>
      have h0 := congrFun hfix 0
      rw [federalGamma_zero] at h0
      rw [← h0, federalFixedPoint_def, accumTime_zero, hT.map_zero]
    | succ i ih =>
      have hi := congrFun hfix (i + 1)
      rw [federalGamma_succ, ih, federalFixedPoint_def] at hi
      rw [← hi, federalFixedPoint_def, accumTime_succ, add_comm,
        hT.map_add (hR.trans (ht i)) (accumTime_nonneg hR ht i)]
  · rintro rfl
    ext i
    cases i with
    | zero =>
      rw [federalGamma_zero, federalFixedPoint_def, accumTime_zero, hT.map_zero]
    | succ i =>
      rw [federalGamma_succ, federalFixedPoint_def, federalFixedPoint_def, accumTime_succ,
        add_comm, hT.map_add (hR.trans (ht i)) (accumTime_nonneg hR ht i)]

/-- Inequality `\eqref{common}` (`main.tex:336-345`): if `y ∈ E` satisfies
`dist (x i) (y i) ≤ ε / K` for all `i`, then `federalGamma T x t y` also belongs to `E`. -/
theorem dist_federalGamma_le {X : Type*} [PseudoMetricSpace X] {T : ℝ → X → X}
    {K lam R ε : ℝ} (hK : 0 < K) (hC : IsEventuallyContractive T K lam)
    {x : ℕ → X} {t : ℕ → ℝ}
    (hpo : IsPseudoOrbit T ((1 - K * Real.exp (-lam * R)) * (ε / K)) R x t)
    (hR : 0 < R) (hε : 0 ≤ ε) {y : ℕ → X} (hy : ∀ i, dist (x i) (y i) ≤ ε / K) (i : ℕ) :
    dist (x i) (federalGamma T x t y i) ≤ ε / K := by
  cases i with
  | zero =>
    rw [federalGamma_zero, dist_self]
    exact div_nonneg hε hK.le
  | succ i =>
    rw [federalGamma_succ]
    have hti_ge : R ≤ t i := hpo.le_time i
    have hti_nn : 0 ≤ t i := hR.le.trans hti_ge
    have hexp_le : Real.exp (-lam * t i) ≤ Real.exp (-lam * R) :=
      Real.exp_le_exp.mpr (by nlinarith [hC.2.1])
    calc dist (x (i + 1)) (T (t i) (y i))
        ≤ dist (x (i + 1)) (T (t i) (x i)) + dist (T (t i) (x i)) (T (t i) (y i)) :=
          dist_triangle _ _ _
      _ = dist (T (t i) (x i)) (x (i + 1)) + dist (T (t i) (x i)) (T (t i) (y i)) := by
          rw [dist_comm (x (i + 1))]
      _ ≤ (1 - K * Real.exp (-lam * R)) * (ε / K) +
            K * Real.exp (-lam * t i) * dist (x i) (y i) :=
          add_le_add (hpo.dist_lt i).le (hC.2.2 (x i) (y i) (t i) hti_nn)
      _ ≤ (1 - K * Real.exp (-lam * R)) * (ε / K) +
            K * Real.exp (-lam * R) * (ε / K) :=
          add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hK.le) (hy i)
            dist_nonneg (by positivity))
      _ = ε / K := by ring

/-- Helper for linear recursive decay $a_{i+1} \le b_i + q a_i$ with $0 \le q < 1$ and
$b_i \to 0$ (`main.tex:396-402`). -/
private theorem tendsto_zero_of_rec_le {a b : ℕ → ℝ} {q : ℝ}
    (ha_nn : ∀ i, 0 ≤ a i) (hq_nn : 0 ≤ q) (hq_lt : q < 1)
    (hrec : ∀ i, a (i + 1) ≤ b i + q * a i) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  have hη2 : 0 < (1 - q) * (η / 2) := mul_pos h1q (half_pos hη)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hb) ((1 - q) * (η / 2)) hη2
  have hind : ∀ m : ℕ, a (N₁ + m) ≤ η / 2 + q ^ m * a N₁ := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero, pow_zero, one_mul]
      linarith
    | succ m ih =>
      have hbi : b (N₁ + m) ≤ (1 - q) * (η / 2) := by
        have hd := hN₁ (N₁ + m) (Nat.le_add_right N₁ m)
        rw [Real.dist_eq, sub_zero] at hd
        exact (le_abs_self _).trans hd.le
      calc a (N₁ + (m + 1))
          = a ((N₁ + m) + 1) := by rw [add_assoc]
        _ ≤ b (N₁ + m) + q * a (N₁ + m) := hrec (N₁ + m)
        _ ≤ (1 - q) * (η / 2) + q * (η / 2 + q ^ m * a N₁) :=
            add_le_add hbi (mul_le_mul_of_nonneg_left ih hq_nn)
        _ = η / 2 + q ^ (m + 1) * a N₁ := by rw [pow_succ']; ring
  have hpow : Tendsto (fun m : ℕ ↦ q ^ m * a N₁) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const (a N₁)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hpow) (η / 2) (half_pos hη)
  refine ⟨N₁ + N₂, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = N₁ + m := ⟨n - N₁, (Nat.add_sub_of_le ( by omega)).symm⟩
  have hm : N₂ ≤ m := by omega
  have hqm : q ^ m * a N₁ < η / 2 := by
    have hd := hN₂ m hm
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn (N₁ + m))]
  linarith [hind m]

/-- By completeness of the closed balls `Metric.closedBall (x i) (ε' / K)` in `X`
(`main.tex:304-375`) and the self-map bound `dist_federalGamma_le`, the fixed point
`y = federalFixedPoint T x t` of `federalGamma T x t` satisfies `dist (x i) (y i) ≤ ε' / K` for all
`i : ℕ`. -/
theorem dist_federalFixedPoint_le {X : Type*} [MetricSpace X] [CompleteSpace X]
    {T : ℝ → X → X} (hT : IsSemiflow T) {K lam R ε' : ℝ}
    (hC : IsEventuallyContractive T K lam) (hR : 0 < R) (hε' : 0 ≤ ε')
    {x : ℕ → X} {t : ℕ → ℝ}
    (hpo : IsPseudoOrbit T ((1 - K * Real.exp (-lam * R)) * (ε' / K)) R x t) (i : ℕ) :
    dist (x i) (federalFixedPoint T x t i) ≤ ε' / K := by
  have hK : 0 < K := hC.1
  have hfix : federalGamma T x t (federalFixedPoint T x t) = federalFixedPoint T x t :=
    (federalGamma_eq_self_iff hT x hR.le hpo.le_time (federalFixedPoint T x t)).mpr rfl
  have hmem : ∀ j : ℕ,
      federalFixedPoint T x t j ∈ Metric.closedBall (x j) (ε' / K) := by
    intro j
    induction j with
    | zero =>
      have hsc : IsComplete (Metric.closedBall (x 0) (ε' / K)) :=
        Metric.isClosed_closedBall.isComplete
      have hx0 : x 0 ∈ Metric.closedBall (x 0) (ε' / K) :=
        Metric.mem_closedBall_self (div_nonneg hε' hK.le)
      have hsf : MapsTo (fun _ : X ↦ federalFixedPoint T x t 0)
          (Metric.closedBall (x 0) (ε' / K)) (Metric.closedBall (x 0) (ε' / K)) := by
        intro _ _
        simpa [← congrFun hfix 0] using hx0
      have hcontr0 : ContractingWith 0
          (hsf.restrict (fun _ : X ↦ federalFixedPoint T x t 0) _ _) :=
        ⟨zero_lt_one, LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp [MapsTo.restrict, Subtype.map]⟩
      obtain ⟨w, hw_mem, hw_fix, -⟩ :=
        hcontr0.exists_fixedPoint' hsc hsf hx0 (edist_ne_top _ _)
      exact hw_fix.eq.symm ▸ hw_mem
    | succ j ih =>
      rw [Metric.mem_closedBall, ← congrFun hfix (j + 1), federalGamma_succ]
      have htj_ge : R ≤ t j := hpo.le_time j
      have htj_nn : 0 ≤ t j := hR.le.trans htj_ge
      have hlam : 0 < lam := hC.2.1
      have hexp_le : Real.exp (-lam * t j) ≤ Real.exp (-lam * R) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hij : dist (x j) (federalFixedPoint T x t j) ≤ ε' / K := by
        simpa [Metric.mem_closedBall, dist_comm] using ih
      calc dist (T (t j) (federalFixedPoint T x t j)) (x (j + 1))
          ≤ dist (T (t j) (x j)) (x (j + 1)) +
              dist (T (t j) (x j)) (T (t j) (federalFixedPoint T x t j)) := by
            rw [dist_comm (T (t j) (federalFixedPoint T x t j)) (x (j + 1)),
              dist_comm (T (t j) (x j)) (x (j + 1))]
            exact dist_triangle _ _ _
        _ ≤ (1 - K * Real.exp (-lam * R)) * (ε' / K) +
              K * Real.exp (-lam * t j) * dist (x j) (federalFixedPoint T x t j) :=
            add_le_add (hpo.dist_lt j).le (hC.2.2 (x j) _ (t j) htj_nn)
        _ ≤ (1 - K * Real.exp (-lam * R)) * (ε' / K) +
              K * Real.exp (-lam * R) * (ε' / K) := by
            gcongr
        _ = ε' / K := by ring
  simpa [Metric.mem_closedBall, dist_comm] using hmem i

/-- **Lemma 1 (`\label{federal}`, `main.tex:278-297`)**: Let `T` be a semiflow of a complete metric
space `X` (note: completeness of `X` guarantees completeness of the sequence space `E` in the
paper's Banach contraction argument, and the explicit fixed point $y_i = T(\hat{t}_i) x_0$ of
$\Gamma$ gives the shadowing point $x = x_0$). Suppose there are $K, \lambda > 0$ such that
$d(T(t)x, T(t)y) \le K e^{-\lambda t} d(x, y)$ for all $x, y \in X$ and $t \ge 0$. Then for every
$\epsilon > 0$ there are $\delta, R > 0$ such that for every $(\delta, R)$-pseudo orbit
$(x_i, t_i)_{i \ge 0}$ satisfying $\lim_{i \to \infty} d(T(t_i) x_i, x_{i+1}) = 0$, there is
$x \in X$ (namely $x = x_0$) such that $d(T(t) x, x_0 * t) < \epsilon$ (hence $\le \epsilon$) for
all $t \ge 0$ and $\lim_{t \to \infty} d(T(t) x, x_0 * t) = 0$. -/
theorem lemma_federal {X : Type*} [MetricSpace X] [CompleteSpace X]
    {T : ℝ → X → X} (hT : IsSemiflow T) {K lam : ℝ} (hC : IsEventuallyContractive T K lam)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∃ R > 0, ∀ (x : ℕ → X) (t : ℕ → ℝ),
      IsPseudoOrbit T δ R x t →
      Tendsto (fun i : ℕ ↦ dist (T (t i) (x i)) (x (i + 1))) atTop (𝓝 0) →
      ∃ y : X,
        (∀ τ ≥ 0, dist (T τ y) (pseudoTrajectory T x t τ) < ε) ∧
        (∀ τ ≥ 0, dist (T τ y) (pseudoTrajectory T x t τ) ≤ ε) ∧
        Tendsto (fun τ : ℝ ↦ dist (T τ y) (pseudoTrajectory T x t τ)) atTop (𝓝 0) := by
  have hC' : IsEventuallyContractive T K lam := hC
  rcases hC with ⟨hK, hlam, hcontr⟩
  -- Choose R > 0 large enough that K * e^{-lam * R} < 1 (main.tex:302-303)
  let R : ℝ := max 1 ((Real.log K + 1) / lam)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hq_lt : K * Real.exp (-lam * R) < 1 := by
    have hlog_lt : Real.log K < lam * R := by
      have hle : (Real.log K + 1) / lam ≤ R := le_max_right _ _
      have hmul := (div_le_iff₀ hlam).mp hle
      linarith [mul_comm R lam]
    calc K * Real.exp (-lam * R)
        = Real.exp (Real.log K) * Real.exp (-lam * R) := by rw [Real.exp_log hK]
      _ = Real.exp (Real.log K + (-lam * R)) := (Real.exp_add _ _).symm
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  let q : ℝ := K * Real.exp (-lam * R)
  have hq_pos : 0 < q := mul_pos hK (Real.exp_pos _)
  -- Take δ = (1 - K e^{-lam R}) * (ε / (2 K)) > 0 so the uniform bound is ≤ ε / 2 < ε
  let ε' : ℝ := ε / 2
  have hε'_pos : 0 < ε' := half_pos hε
  let δ : ℝ := (1 - q) * (ε' / K)
  have hδ_pos : 0 < δ := mul_pos (sub_pos.mpr hq_lt) (div_pos hε'_pos hK)
  refine ⟨δ, hδ_pos, R, hR_pos, fun x t hpo hlim ↦ ?_⟩
  -- The fixed point of federalGamma T x t is y_i = T(\hat{t}_i) x_0 (main.tex:367-375)
  let y : ℕ → X := federalFixedPoint T x t
  have hfix : federalGamma T x t y = y :=
    (federalGamma_eq_self_iff hT x hR_pos.le hpo.le_time y).mpr rfl
  have hy_bound : ∀ i : ℕ, dist (x i) (y i) ≤ ε' / K :=
    dist_federalFixedPoint_le hT hC' hR_pos hε'_pos.le hpo
  -- Pointwise trajectory bound (main.tex:381-385): for τ ∈ [\hat{t}_i, \hat{t}_{i+1}),
  -- dist (T τ (x 0)) (x_0 * τ) ≤ K * dist (y i) (x i)
  have htraj_le : ∀ τ ≥ 0,
      dist (T τ (x 0)) (pseudoTrajectory T x t τ) ≤
        K * dist (x (stepIndex t τ)) (y (stepIndex t τ)) := by
    intro τ hτ
    set i := stepIndex t τ
    have h1 : accumTime t i ≤ τ := accumTime_stepIndex_le t hτ
    have h2 : τ < accumTime t (i + 1) := lt_accumTime_stepIndex_succ hR_pos hpo.le_time τ
    rw [pseudoTrajectory_eq_of_mem_Ico T x hR_pos hpo.le_time h1 h2]
    have hsplit : τ = (τ - accumTime t i) + accumTime t i := by ring
    have hsub_nn : 0 ≤ τ - accumTime t i := sub_nonneg.mpr h1
    have hacc_nn : 0 ≤ accumTime t i := accumTime_nonneg hR_pos.le hpo.le_time i
    have hTτ : T τ (x 0) = T (τ - accumTime t i) (y i) := by
      dsimp only [y, federalFixedPoint]
      rw [← hT.map_add hsub_nn hacc_nn (x 0), ← hsplit]
    rw [hTτ]
    have hexp_le1 : Real.exp (-lam * (τ - accumTime t i)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    calc dist (T (τ - accumTime t i) (y i)) (T (τ - accumTime t i) (x i))
        ≤ K * Real.exp (-lam * (τ - accumTime t i)) * dist (y i) (x i) :=
          hcontr (y i) (x i) (τ - accumTime t i) hsub_nn
      _ ≤ K * 1 * dist (y i) (x i) := by gcongr
      _ = K * dist (x i) (y i) := by rw [mul_one, dist_comm]
  -- Moreover, y ∈ E_0: dist (x i) (y i) → 0 as i → ∞ (main.tex:391-402)
  have hy_lim : Tendsto (fun i : ℕ ↦ dist (x i) (y i)) atTop (𝓝 0) := by
    refine tendsto_zero_of_rec_le (fun _ ↦ dist_nonneg) hq_pos.le hq_lt (fun i ↦ ?_) hlim
    rw [← congrFun hfix (i + 1), federalGamma_succ]
    have hti_ge : R ≤ t i := hpo.le_time i
    have hti_nn : 0 ≤ t i := hR_pos.le.trans hti_ge
    have hexp_le : Real.exp (-lam * t i) ≤ Real.exp (-lam * R) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc dist (x (i + 1)) (T (t i) (y i))
        ≤ dist (T (t i) (x i)) (x (i + 1)) + dist (T (t i) (x i)) (T (t i) (y i)) := by
          rw [dist_comm (T (t i) (x i)) (x (i + 1))]
          exact dist_triangle _ _ _
      _ ≤ dist (T (t i) (x i)) (x (i + 1)) + K * Real.exp (-lam * t i) * dist (x i) (y i) :=
          add_le_add le_rfl (hcontr (x i) (y i) (t i) hti_nn)
      _ ≤ dist (T (t i) (x i)) (x (i + 1)) + q * dist (x i) (y i) := by
          dsimp only [q]
          gcongr
  refine ⟨x 0, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_, ?_⟩
  · calc dist (T τ (x 0)) (pseudoTrajectory T x t τ)
        ≤ K * dist (x (stepIndex t τ)) (y (stepIndex t τ)) := htraj_le τ hτ
      _ ≤ K * (ε' / K) := mul_le_mul_of_nonneg_left (hy_bound _) hK.le
      _ = ε' := mul_div_cancel₀ ε' hK.ne'
      _ < ε := half_lt_self hε
  · calc dist (T τ (x 0)) (pseudoTrajectory T x t τ)
        ≤ K * dist (x (stepIndex t τ)) (y (stepIndex t τ)) := htraj_le τ hτ
      _ ≤ K * (ε' / K) := mul_le_mul_of_nonneg_left (hy_bound _) hK.le
      _ = ε' := mul_div_cancel₀ ε' hK.ne'
      _ ≤ ε := (half_lt_self hε).le
  · -- By (2.3) (main.tex:403-407), dist (T τ (x 0)) (x_0 * τ) → 0 as τ → ∞
    have hcomp : Tendsto (fun τ : ℝ ↦ K * dist (x (stepIndex t τ)) (y (stepIndex t τ)))
        atTop (𝓝 0) := by
      simpa using (hy_lim.comp (stepIndex_tendsto_atTop hR_pos hpo.le_time)).const_mul K
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hcomp
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    exact htraj_le τ hτ

theorem hasStrongLShadowing_of_isEventuallyContractive {X : Type*} [MetricSpace X]
    [CompleteSpace X] {T : ℝ → X → X} (hT : IsSemiflow T) {K lam : ℝ}
    (hC : IsEventuallyContractive T K lam) : HasStrongLShadowing T := by
  rw [hasStrongLShadowing_iff]
  intro ε hε
  obtain ⟨δ, hδ, R, hR, htr⟩ := lemma_federal hT hC ε hε
  refine ⟨δ, hδ, R, hR, fun x t hpo hlim ↦ ?_⟩
  obtain ⟨y, hy1, -, hy2⟩ := htr x t hpo hlim
  exact ⟨y, hy1, hy2⟩

theorem hasLShadowing_of_isEventuallyContractive {X : Type*} [MetricSpace X]
    [CompleteSpace X] {T : ℝ → X → X} (hT : IsSemiflow T) {K lam : ℝ}
    (hC : IsEventuallyContractive T K lam) : HasLShadowing T :=
  (hasStrongLShadowing_of_isEventuallyContractive hT hC).hasLShadowing

/-- Remark 3.4 of `\cite{gd}` mentioned on `main.tex:273`: every eventually contractive (and hence
every uniformly contracting) semiflow on a complete metric space also has the strong shadowing and
shadowing properties. -/
theorem hasStrongShadowing_of_isEventuallyContractive {X : Type*} [MetricSpace X]
    [CompleteSpace X] {T : ℝ → X → X} (hT : IsSemiflow T) {K lam : ℝ}
    (hC : IsEventuallyContractive T K lam) : HasStrongShadowing T := by
  have hC' : IsEventuallyContractive T K lam := hC
  rcases hC with ⟨hK, hlam, hcontr⟩
  rw [hasStrongShadowing_iff]
  intro ε hε
  let R : ℝ := max 1 ((Real.log K + 1) / lam)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hq_lt : K * Real.exp (-lam * R) < 1 := by
    have hlog_lt : Real.log K < lam * R := by
      have hle : (Real.log K + 1) / lam ≤ R := le_max_right _ _
      have hmul := (div_le_iff₀ hlam).mp hle
      linarith [mul_comm R lam]
    calc K * Real.exp (-lam * R)
        = Real.exp (Real.log K) * Real.exp (-lam * R) := by rw [Real.exp_log hK]
      _ = Real.exp (Real.log K + (-lam * R)) := (Real.exp_add _ _).symm
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  let q : ℝ := K * Real.exp (-lam * R)
  let ε' : ℝ := ε / 2
  have hε'_pos : 0 < ε' := half_pos hε
  let δ : ℝ := (1 - q) * (ε' / K)
  have hδ_pos : 0 < δ := mul_pos (sub_pos.mpr hq_lt) (div_pos hε'_pos hK)
  refine ⟨δ, hδ_pos, R, hR_pos, fun x t hpo ↦ ?_⟩
  let y : ℕ → X := federalFixedPoint T x t
  have hy_bound : ∀ i : ℕ, dist (x i) (y i) ≤ ε' / K :=
    dist_federalFixedPoint_le hT hC' hR_pos hε'_pos.le hpo
  refine ⟨x 0, fun τ hτ ↦ ?_⟩
  set i := stepIndex t τ
  have h1 : accumTime t i ≤ τ := accumTime_stepIndex_le t hτ
  have h2 : τ < accumTime t (i + 1) := lt_accumTime_stepIndex_succ hR_pos hpo.le_time τ
  rw [pseudoTrajectory_eq_of_mem_Ico T x hR_pos hpo.le_time h1 h2]
  have hsplit : τ = (τ - accumTime t i) + accumTime t i := by ring
  have hsub_nn : 0 ≤ τ - accumTime t i := sub_nonneg.mpr h1
  have hacc_nn : 0 ≤ accumTime t i := accumTime_nonneg hR_pos.le hpo.le_time i
  have hTτ : T τ (x 0) = T (τ - accumTime t i) (y i) := by
    dsimp only [y, federalFixedPoint]
    rw [← hT.map_add hsub_nn hacc_nn (x 0), ← hsplit]
  rw [hTτ]
  have hexp_le1 : Real.exp (-lam * (τ - accumTime t i)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  calc dist (T (τ - accumTime t i) (y i)) (T (τ - accumTime t i) (x i))
      ≤ K * Real.exp (-lam * (τ - accumTime t i)) * dist (y i) (x i) :=
        hcontr (y i) (x i) (τ - accumTime t i) hsub_nn
    _ ≤ K * 1 * (ε' / K) := by
        rw [dist_comm]
        gcongr
        exact hy_bound i
    _ = ε' := by rw [mul_one, mul_div_cancel₀ ε' hK.ne']
    _ < ε := half_lt_self hε

theorem hasShadowing_of_isEventuallyContractive {X : Type*} [MetricSpace X]
    [CompleteSpace X] {T : ℝ → X → X} (hT : IsSemiflow T) {K lam : ℝ}
    (hC : IsEventuallyContractive T K lam) : HasShadowing T :=
  (hasStrongShadowing_of_isEventuallyContractive hT hC).hasShadowing

/-! ### Section 2.2: Example 1, Part 2 (`main.tex:173-174`) -/

/-- **Example 1, Part 2 (`main.tex:173-174`)**: Any uniformly exponentially stable $C_0$-semigroup
`S` on a Banach space `X` (in particular, $e^{t A}$ when
$\sigma(A) \subseteq \{\mathrm{Re}(z) < 0\}$ by Pazy Theorem 4.3 p. 118) satisfies the hypothesis
of Lemma 1 and therefore has the L-shadowing property and the shadowing
property. -/
theorem cauchyHasLShadowing_of_isUniformlyExponentiallyStable
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} (hS : S.IsUniformlyExponentiallyStable) :
    CauchyHasLShadowing S := by
  rw [cauchyHasLShadowing_iff]
  obtain ⟨lam, hlam, K, hb⟩ := S.isUniformlyExponentiallyStable_iff.mp hS
  have hK : 0 < K := zero_lt_one.trans_le hb.one_le
  have hC : IsEventuallyContractive (semigroupSemiflow S) K lam := by
    refine ⟨hK, hlam, fun x y t ht ↦ ?_⟩
    rw [semigroupSemiflow_apply, semigroupSemiflow_apply, dist_eq_norm, dist_eq_norm,
      ← map_sub]
    exact ((S.realOperator t).le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg (x - y)))
  exact hasLShadowing_of_isEventuallyContractive (isSemiflow_semigroupSemiflow S) hC

theorem cauchyHasShadowing_of_isUniformlyExponentiallyStable
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} (hS : S.IsUniformlyExponentiallyStable) :
    CauchyHasShadowing S := by
  rw [cauchyHasShadowing_iff]
  obtain ⟨lam, hlam, K, hb⟩ := S.isUniformlyExponentiallyStable_iff.mp hS
  have hK : 0 < K := zero_lt_one.trans_le hb.one_le
  have hC : IsEventuallyContractive (semigroupSemiflow S) K lam := by
    refine ⟨hK, hlam, fun x y t ht ↦ ?_⟩
    rw [semigroupSemiflow_apply, semigroupSemiflow_apply, dist_eq_norm, dist_eq_norm,
      ← map_sub]
    exact ((S.realOperator t).le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg (x - y)))
  exact hasShadowing_of_isEventuallyContractive (isSemiflow_semigroupSemiflow S) hC

/-! ### Section 2.3: Lemma 2 (`\label{abe}`, `main.tex:415-434`) -/

/-- **Lemma 2 (`\label{abe}`, `main.tex:415-434`)**: Let `T` be a semigroup of bounded linear
operators on a Banach space `X` such that `T(t)` is invertible for all `t ≥ 0` with inverse
`T_inv(t) = (T(t))⁻¹`, and suppose there are `λ, K > 0` such that `‖(T(t))⁻¹‖ ≤ K e^{-t λ}` for all
`t ≥ 0`. Then for every `ε > 0` there is `δ > 0` such that for every `(δ, 1)`-pseudo orbit
`(x_i, t_i)_{i ≥ 0}` satisfying $\lim_{i \to \infty} \|T(t_i) x_i - x_{i+1}\| = 0$, there is
`x ∈ X` such that `‖T(t) x - x_0 * t‖ < ε` (hence `≤ ε`) for all `t ≥ 0` and
$\lim_{t \to \infty} \|T(t) x - x_0 * t\| = 0$. -/
theorem lemma_abe {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T T_inv : ℝ → X →L[ℝ] X}
    (hT0 : T 0 = ContinuousLinearMap.id ℝ X)
    (hT_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t))
    (h_right_inv : ∀ t : ℝ, 0 ≤ t → ∀ x : X, T t (T_inv t x) = x)
    (h_left_inv : ∀ t : ℝ, 0 ≤ t → ∀ x : X, T_inv t (T t x) = x)
    {K lam : ℝ} (hK : 0 < K) (hlam : 0 < lam)
    (hinv_bound : ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖T_inv t x‖ ≤ K * Real.exp (-t * lam) * ‖x‖)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x : ℕ → X) (t : ℕ → ℝ),
      IsPseudoOrbit (fun s z ↦ T s z) δ 1 x t →
      Tendsto (fun i : ℕ ↦ ‖T (t i) (x i) - x (i + 1)‖) atTop (𝓝 0) →
      ∃ y : X,
        (∀ τ ≥ 0, ‖T τ y - pseudoTrajectory (fun s z ↦ T s z) x t τ‖ < ε) ∧
        (∀ τ ≥ 0, ‖T τ y - pseudoTrajectory (fun s z ↦ T s z) x t τ‖ ≤ ε) ∧
        Tendsto (fun τ : ℝ ↦ ‖T τ y - pseudoTrajectory (fun s z ↦ T s z) x t τ‖) atTop (𝓝 0) := by
  let q : ℝ := Real.exp (-lam)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hsum_q : HasSum (fun k : ℕ ↦ q ^ k) (1 - q)⁻¹ := hasSum_geometric_of_lt_one hq_pos.le hq_lt
  -- Choose δ > 0 such that K * (∑_{k=0}^∞ (e^{-lam})^k) * δ < ε (main.tex:441)
  let δ : ℝ := (1 - q) * ε / (2 * K)
  have hδ_pos : 0 < δ := div_pos (mul_pos h1q_pos hε) (by positivity)
  have hK_sum_δ : K * (1 - q)⁻¹ * δ = ε / 2 := by
    dsimp only [δ]
    have hK_ne : K ≠ 0 := hK.ne'
    have h1q_ne : 1 - q ≠ 0 := h1q_pos.ne'
    field_simp
  refine ⟨δ, hδ_pos, fun x t hpo hlim ↦ ?_⟩
  have ht1 : ∀ j : ℕ, 1 ≤ t j := hpo.le_time
  have hacc_nn : ∀ i : ℕ, 0 ≤ accumTime t i := accumTime_nonneg zero_le_one ht1
  -- Define h_k = x_{k+1} - T(t_k) x_k (main.tex:452)
  let h : ℕ → X := fun k ↦ x (k + 1) - T (t k) (x k)
  have hh_le : ∀ k : ℕ, ‖h k‖ ≤ δ := fun k ↦ by
    dsimp only [h]
    rw [norm_sub_rev, ← dist_eq_norm]
    exact (hpo.dist_lt k).le
  -- Inductive formula (main.tex:465):
  -- x_i = T(\hat{t}_i) (x_0 + ∑_{k=0}^{i-1} T(\hat{t}_{k+1})⁻¹ h_k)
  let term : ℕ → X := fun k ↦ T_inv (accumTime t (k + 1)) (h k)
  have hxi_eq : ∀ i : ℕ,
      x i = T (accumTime t i) (x 0 + ∑ k ∈ Finset.range i, term k) := by
    intro i
    induction i with
    | zero =>
      rw [accumTime_zero, hT0, Finset.range_zero, Finset.sum_empty, add_zero,
        ContinuousLinearMap.id_apply]
    | succ i ih =>
      have hstep : T (accumTime t (i + 1)) = (T (t i)).comp (T (accumTime t i)) := by
        rw [accumTime_succ, add_comm,
          hT_add (t i) (accumTime t i) (zero_le_one.trans (ht1 i)) (hacc_nn i)]
      rw [Finset.sum_range_succ, ← add_assoc, map_add, hstep, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ← ih, ← ContinuousLinearMap.comp_apply, ← hstep]
      dsimp only [term, h]
      rw [h_right_inv (accumTime t (i + 1)) (hacc_nn (i + 1)), add_sub_cancel]
  -- Bound on each term: ‖term k‖ ≤ K * q^{k+1} * δ ≤ (K * δ) * q^k (main.tex:470-474)
  have hterm_le : ∀ k : ℕ, ‖term k‖ ≤ (K * δ) * q ^ k := by
    intro k
    have hk_le : ((k : ℝ) ≤ accumTime t (k + 1)) := by
      have h1 := mul_le_accumTime ht1 (k + 1)
      push_cast at h1
      linarith
    have hexp_le : Real.exp (-accumTime t (k + 1) * lam) ≤ q ^ k := by
      rw [show q ^ k = Real.exp (-(k : ℝ) * lam) by
        dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc ‖term k‖
        ≤ K * Real.exp (-accumTime t (k + 1) * lam) * ‖h k‖ :=
          hinv_bound (accumTime t (k + 1)) (hacc_nn (k + 1)) (h k)
      _ ≤ K * q ^ k * δ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hK.le) (hh_le k) (norm_nonneg _)
            (by positivity)
      _ = (K * δ) * q ^ k := by ring
  have hterm_summable : Summable term :=
    Summable.of_norm_bounded (hsum_q.summable.mul_left (K * δ)) hterm_le
  -- Define the shadowing initial point y = x_0 + ∑_{k=0}^∞ term k (main.tex:477)
  let y : X := x 0 + ∑' k : ℕ, term k
  -- Key inverse-semigroup identity: for 0 ≤ τ ≤ s, T(τ) (T_inv(s) z) = T_inv(s - τ) z
  have hT_Tinv : ∀ (τ s : ℝ) (hτ : 0 ≤ τ) (hτs : τ ≤ s) (z : X),
      T τ (T_inv s z) = T_inv (s - τ) z := by
    intro τ s hτ hτs z
    have hsub_nn : 0 ≤ s - τ := sub_nonneg.mpr hτs
    have hsplit : s = (s - τ) + τ := by ring
    calc T τ (T_inv s z)
        = T_inv (s - τ) (T (s - τ) (T τ (T_inv s z))) :=
          (h_left_inv (s - τ) hsub_nn _).symm
      _ = T_inv (s - τ) (T s (T_inv s z)) := by
          rw [← ContinuousLinearMap.comp_apply (T (s - τ)) (T τ),
            ← hT_add (s - τ) τ hsub_nn hτ, ← hsplit]
      _ = T_inv (s - τ) z := by rw [h_right_inv s (hτ.trans hτs)]
  -- Tail formula and bound for τ ∈ [\hat{t}_i, \hat{t}_{i+1}) (main.tex:483-504):
  have htail_bound : ∀ (i : ℕ) (τ : ℝ) (h₁ : accumTime t i ≤ τ) (h₂ : τ < accumTime t (i + 1))
      {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ m : ℕ, ‖h (m + i)‖ ≤ B),
      ‖T τ y - T (τ - accumTime t i) (x i)‖ ≤ K * (1 - q)⁻¹ * B := by
    intro i τ h₁ h₂ B hB_nn hB
    have hτ_nn : 0 ≤ τ := (hacc_nn i).trans h₁
    have hsub_nn : 0 ≤ τ - accumTime t i := sub_nonneg.mpr h₁
    have hsplit_τ : τ = (τ - accumTime t i) + accumTime t i := by ring
    have hTxi : T (τ - accumTime t i) (x i) =
        T τ (x 0 + ∑ k ∈ Finset.range i, term k) := by
      rw [hxi_eq i]
      conv_rhs => rw [hsplit_τ]
      rw [hT_add (τ - accumTime t i) (accumTime t i) hsub_nn (hacc_nn i),
        ContinuousLinearMap.comp_apply]
    have hdiff : T τ y - T (τ - accumTime t i) (x i) =
        ∑' m : ℕ, T_inv (accumTime t (m + i + 1) - τ) (h (m + i)) := by
      rw [hTxi]
      dsimp only [y]
      rw [← hterm_summable.sum_add_tsum_nat_add i, ← add_assoc, map_add, add_sub_cancel_left]
      have hshift : Summable (fun m : ℕ ↦ term (m + i)) :=
        (summable_nat_add_iff i).mpr hterm_summable
      rw [(T τ).map_tsum hshift]
      refine tsum_congr fun m ↦ ?_
      dsimp only [term]
      have hle_s : τ ≤ accumTime t (m + i + 1) :=
        h₂.le.trans (accumTime_monotone zero_le_one ht1 (by omega))
      exact hT_Tinv τ (accumTime t (m + i + 1)) hτ_nn hle_s (h (m + i))
    rw [hdiff]
    have hterm_tail_le : ∀ m : ℕ,
        ‖T_inv (accumTime t (m + i + 1) - τ) (h (m + i))‖ ≤ (K * B) * q ^ m := by
      intro m
      have hm_le : (m : ℝ) ≤ accumTime t (m + i + 1) - τ := by
        have hstep := mul_le_accumTime_sub ht1 (show i + 1 ≤ m + i + 1 by omega)
        have hsub : (m + i + 1) - (i + 1) = m := by omega
        rw [hsub, mul_one] at hstep
        linarith
      have hsub_pos : 0 ≤ accumTime t (m + i + 1) - τ :=
        (Nat.cast_nonneg m).trans hm_le
      have hexp_le : Real.exp (-(accumTime t (m + i + 1) - τ) * lam) ≤ q ^ m := by
        rw [show q ^ m = Real.exp (-(m : ℝ) * lam) by
          dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring]
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc ‖T_inv (accumTime t (m + i + 1) - τ) (h (m + i))‖
          ≤ K * Real.exp (-(accumTime t (m + i + 1) - τ) * lam) * ‖h (m + i)‖ :=
            hinv_bound _ hsub_pos _
        _ ≤ K * q ^ m * B :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hK.le) (hB m) (norm_nonneg _)
              (by positivity)
        _ = (K * B) * q ^ m := by ring
    have hsum_bound : HasSum (fun m : ℕ ↦ (K * B) * q ^ m) (K * (1 - q)⁻¹ * B) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hsum_q.mul_left (K * B)
    exact tsum_of_norm_bounded hsum_bound hterm_tail_le
  refine ⟨y, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_, ?_⟩
  · set i := stepIndex t τ
    have h1 : accumTime t i ≤ τ := accumTime_stepIndex_le t hτ
    have h2 : τ < accumTime t (i + 1) := lt_accumTime_stepIndex_succ zero_lt_one ht1 τ
    rw [pseudoTrajectory_eq_of_mem_Ico (fun s z ↦ T s z) x zero_lt_one ht1 h1 h2]
    calc ‖T τ y - T (τ - accumTime t i) (x i)‖
        ≤ K * (1 - q)⁻¹ * δ := htail_bound i τ h1 h2 hδ_pos.le (fun m ↦ hh_le (m + i))
      _ = ε / 2 := hK_sum_δ
      _ < ε := half_lt_self hε
  · set i := stepIndex t τ
    have h1 : accumTime t i ≤ τ := accumTime_stepIndex_le t hτ
    have h2 : τ < accumTime t (i + 1) := lt_accumTime_stepIndex_succ zero_lt_one ht1 τ
    rw [pseudoTrajectory_eq_of_mem_Ico (fun s z ↦ T s z) x zero_lt_one ht1 h1 h2]
    calc ‖T τ y - T (τ - accumTime t i) (x i)‖
        ≤ K * (1 - q)⁻¹ * δ := htail_bound i τ h1 h2 hδ_pos.le (fun m ↦ hh_le (m + i))
      _ = ε / 2 := hK_sum_δ
      _ ≤ ε := (half_lt_self hε).le
  · -- Asymptotic convergence as τ → ∞ (main.tex:514-533)
    rw [Metric.tendsto_atTop]
    intro Δ hΔ
    let B : ℝ := (1 - q) * Δ / (2 * K)
    have hB_pos : 0 < B := div_pos (mul_pos h1q_pos hΔ) (by positivity)
    have hKB : K * (1 - q)⁻¹ * B = Δ / 2 := by
      dsimp only [B]
      have hK_ne : K ≠ 0 := hK.ne'
      have h1q_ne : 1 - q ≠ 0 := h1q_pos.ne'
      field_simp
    have hh_lim : Tendsto (fun k : ℕ ↦ ‖h k‖) atTop (𝓝 0) := by
      refine hlim.congr fun k ↦ ?_
      dsimp only [h]
      exact norm_sub_rev _ _
    obtain ⟨i_Δ, hi_Δ⟩ := (Metric.tendsto_atTop.mp hh_lim) B hB_pos
    refine ⟨max 0 (accumTime t i_Δ), fun τ hτ ↦ ?_⟩
    have hτ_nn : 0 ≤ τ := (le_max_left _ _).trans hτ
    have hτ_acc : accumTime t i_Δ ≤ τ := (le_max_right _ _).trans hτ
    set i := stepIndex t τ
    have hi_ge : i_Δ ≤ i := le_stepIndex_of_accumTime_le zero_lt_one ht1 hτ_acc
    have h1 : accumTime t i ≤ τ := accumTime_stepIndex_le t hτ_nn
    have h2 : τ < accumTime t (i + 1) := lt_accumTime_stepIndex_succ zero_lt_one ht1 τ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
      pseudoTrajectory_eq_of_mem_Ico (fun s z ↦ T s z) x zero_lt_one ht1 h1 h2]
    have hB_tail : ∀ m : ℕ, ‖h (m + i)‖ ≤ B := fun m ↦ by
      have hd := hi_Δ (m + i) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
      exact hd.le
    calc ‖T τ y - T (τ - accumTime t i) (x i)‖
        ≤ K * (1 - q)⁻¹ * B := htail_bound i τ h1 h2 hB_pos.le hB_tail
      _ = Δ / 2 := hKB
      _ < Δ := half_lt_self hΔ

theorem hasStrongLShadowing_of_invertible_decay
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T T_inv : ℝ → X →L[ℝ] X}
    (hT0 : T 0 = ContinuousLinearMap.id ℝ X)
    (hT_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t))
    (h_right_inv : ∀ t : ℝ, 0 ≤ t → ∀ x : X, T t (T_inv t x) = x)
    (h_left_inv : ∀ t : ℝ, 0 ≤ t → ∀ x : X, T_inv t (T t x) = x)
    {K lam : ℝ} (hK : 0 < K) (hlam : 0 < lam)
    (hinv_bound : ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖T_inv t x‖ ≤ K * Real.exp (-t * lam) * ‖x‖) :
    HasStrongLShadowing (fun s z ↦ T s z) := by
  rw [hasStrongLShadowing_iff]
  intro ε hε
  obtain ⟨δ, hδ, htr⟩ :=
    lemma_abe hT0 hT_add h_right_inv h_left_inv hK hlam hinv_bound ε hε
  refine ⟨δ, hδ, 1, zero_lt_one, fun x t hpo hlim ↦ ?_⟩
  have hlim' : Tendsto (fun i : ℕ ↦ ‖T (t i) (x i) - x (i + 1)‖) atTop (𝓝 0) := by
    simpa [dist_eq_norm] using hlim
  obtain ⟨y, hy1, -, hy2⟩ := htr x t hpo hlim'
  refine ⟨y, fun τ hτ ↦ by simpa [dist_eq_norm] using hy1 τ hτ,
    by simpa [dist_eq_norm] using hy2⟩

theorem hasStrongShadowing_of_invertible_decay
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T T_inv : ℝ → X →L[ℝ] X}
    (hT0 : T 0 = ContinuousLinearMap.id ℝ X)
    (hT_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t))
    (h_right_inv : ∀ t : ℝ, 0 ≤ t → ∀ x : X, T t (T_inv t x) = x)
    (h_left_inv : ∀ t : ℝ, 0 ≤ t → ∀ x : X, T_inv t (T t x) = x)
    {K lam : ℝ} (hK : 0 < K) (hlam : 0 < lam)
    (hinv_bound : ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖T_inv t x‖ ≤ K * Real.exp (-t * lam) * ‖x‖) :
    HasStrongShadowing (fun s z ↦ T s z) := by
  let q : ℝ := Real.exp (-lam)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hsum_q : HasSum (fun k : ℕ ↦ q ^ k) (1 - q)⁻¹ := hasSum_geometric_of_lt_one hq_pos.le hq_lt
  rw [hasStrongShadowing_iff]
  intro ε hε
  let δ : ℝ := (1 - q) * ε / (2 * K)
  have hδ_pos : 0 < δ := div_pos (mul_pos h1q_pos hε) (by positivity)
  have hK_sum_δ : K * (1 - q)⁻¹ * δ = ε / 2 := by
    dsimp only [δ]
    have hK_ne : K ≠ 0 := hK.ne'
    have h1q_ne : 1 - q ≠ 0 := h1q_pos.ne'
    field_simp
  refine ⟨δ, hδ_pos, 1, zero_lt_one, fun x t hpo ↦ ?_⟩
  have ht1 : ∀ j : ℕ, 1 ≤ t j := hpo.le_time
  have hacc_nn : ∀ i : ℕ, 0 ≤ accumTime t i := accumTime_nonneg zero_le_one ht1
  let h : ℕ → X := fun k ↦ x (k + 1) - T (t k) (x k)
  have hh_le : ∀ k : ℕ, ‖h k‖ ≤ δ := fun k ↦ by
    dsimp only [h]
    rw [norm_sub_rev, ← dist_eq_norm]
    exact (hpo.dist_lt k).le
  let term : ℕ → X := fun k ↦ T_inv (accumTime t (k + 1)) (h k)
  have hxi_eq : ∀ i : ℕ,
      x i = T (accumTime t i) (x 0 + ∑ k ∈ Finset.range i, term k) := by
    intro i
    induction i with
    | zero =>
      rw [accumTime_zero, hT0, Finset.range_zero, Finset.sum_empty, add_zero,
        ContinuousLinearMap.id_apply]
    | succ i ih =>
      have hstep : T (accumTime t (i + 1)) = (T (t i)).comp (T (accumTime t i)) := by
        rw [accumTime_succ, add_comm,
          hT_add (t i) (accumTime t i) (zero_le_one.trans (ht1 i)) (hacc_nn i)]
      rw [Finset.sum_range_succ, ← add_assoc, map_add, hstep, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ← ih, ← ContinuousLinearMap.comp_apply, ← hstep]
      dsimp only [term, h]
      rw [h_right_inv (accumTime t (i + 1)) (hacc_nn (i + 1)), add_sub_cancel]
  have hterm_le : ∀ k : ℕ, ‖term k‖ ≤ (K * δ) * q ^ k := by
    intro k
    have hk_le : ((k : ℝ) ≤ accumTime t (k + 1)) := by
      have h1 := mul_le_accumTime ht1 (k + 1)
      push_cast at h1
      linarith
    have hexp_le : Real.exp (-accumTime t (k + 1) * lam) ≤ q ^ k := by
      rw [show q ^ k = Real.exp (-(k : ℝ) * lam) by
        dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc ‖term k‖
        ≤ K * Real.exp (-accumTime t (k + 1) * lam) * ‖h k‖ :=
          hinv_bound (accumTime t (k + 1)) (hacc_nn (k + 1)) (h k)
      _ ≤ K * q ^ k * δ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hK.le) (hh_le k) (norm_nonneg _)
            (by positivity)
      _ = (K * δ) * q ^ k := by ring
  have hterm_summable : Summable term :=
    Summable.of_norm_bounded (hsum_q.summable.mul_left (K * δ)) hterm_le
  let y : X := x 0 + ∑' k : ℕ, term k
  have hT_Tinv : ∀ (τ s : ℝ) (hτ : 0 ≤ τ) (hτs : τ ≤ s) (z : X),
      T τ (T_inv s z) = T_inv (s - τ) z := by
    intro τ s hτ hτs z
    have hsub_nn : 0 ≤ s - τ := sub_nonneg.mpr hτs
    have hsplit : s = (s - τ) + τ := by ring
    calc T τ (T_inv s z)
        = T_inv (s - τ) (T (s - τ) (T τ (T_inv s z))) :=
          (h_left_inv (s - τ) hsub_nn _).symm
      _ = T_inv (s - τ) (T s (T_inv s z)) := by
          rw [← ContinuousLinearMap.comp_apply (T (s - τ)) (T τ),
            ← hT_add (s - τ) τ hsub_nn hτ, ← hsplit]
      _ = T_inv (s - τ) z := by rw [h_right_inv s (hτ.trans hτs)]
  refine ⟨y, fun τ hτ ↦ ?_⟩
  set i := stepIndex t τ
  have h1 : accumTime t i ≤ τ := accumTime_stepIndex_le t hτ
  have h2 : τ < accumTime t (i + 1) := lt_accumTime_stepIndex_succ zero_lt_one ht1 τ
  rw [dist_eq_norm, pseudoTrajectory_eq_of_mem_Ico (fun s z ↦ T s z) x zero_lt_one ht1 h1 h2]
  have hsub_nn : 0 ≤ τ - accumTime t i := sub_nonneg.mpr h1
  have hsplit_τ : τ = (τ - accumTime t i) + accumTime t i := by ring
  have hTxi : T (τ - accumTime t i) (x i) =
      T τ (x 0 + ∑ k ∈ Finset.range i, term k) := by
    rw [hxi_eq i]
    conv_rhs => rw [hsplit_τ]
    rw [hT_add (τ - accumTime t i) (accumTime t i) hsub_nn (hacc_nn i),
      ContinuousLinearMap.comp_apply]
  have hdiff : T τ y - T (τ - accumTime t i) (x i) =
      ∑' m : ℕ, T_inv (accumTime t (m + i + 1) - τ) (h (m + i)) := by
    rw [hTxi]
    dsimp only [y]
    rw [← hterm_summable.sum_add_tsum_nat_add i, ← add_assoc, map_add, add_sub_cancel_left]
    have hshift : Summable (fun m : ℕ ↦ term (m + i)) :=
      (summable_nat_add_iff i).mpr hterm_summable
    rw [(T τ).map_tsum hshift]
    refine tsum_congr fun m ↦ ?_
    dsimp only [term]
    have hle_s : τ ≤ accumTime t (m + i + 1) :=
      h2.le.trans (accumTime_monotone zero_le_one ht1 (by omega))
    exact hT_Tinv τ (accumTime t (m + i + 1)) hτ hle_s (h (m + i))
  rw [hdiff]
  have hterm_tail_le : ∀ m : ℕ,
      ‖T_inv (accumTime t (m + i + 1) - τ) (h (m + i))‖ ≤ (K * δ) * q ^ m := by
    intro m
    have hm_le : (m : ℝ) ≤ accumTime t (m + i + 1) - τ := by
      have hstep := mul_le_accumTime_sub ht1 (show i + 1 ≤ m + i + 1 by omega)
      have hsub : (m + i + 1) - (i + 1) = m := by omega
      rw [hsub, mul_one] at hstep
      linarith
    have hsub_pos : 0 ≤ accumTime t (m + i + 1) - τ :=
      (Nat.cast_nonneg m).trans hm_le
    have hexp_le : Real.exp (-(accumTime t (m + i + 1) - τ) * lam) ≤ q ^ m := by
      rw [show q ^ m = Real.exp (-(m : ℝ) * lam) by
        dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc ‖T_inv (accumTime t (m + i + 1) - τ) (h (m + i))‖
        ≤ K * Real.exp (-(accumTime t (m + i + 1) - τ) * lam) * ‖h (m + i)‖ :=
          hinv_bound _ hsub_pos _
      _ ≤ K * q ^ m * δ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hK.le) (hh_le (m + i)) (norm_nonneg _)
            (by positivity)
      _ = (K * δ) * q ^ m := by ring
  have hsum_bound : HasSum (fun m : ℕ ↦ (K * δ) * q ^ m) (K * (1 - q)⁻¹ * δ) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hsum_q.mul_left (K * δ)
  calc ‖∑' m : ℕ, T_inv (accumTime t (m + i + 1) - τ) (h (m + i))‖
      ≤ K * (1 - q)⁻¹ * δ := tsum_of_norm_bounded hsum_bound hterm_tail_le
    _ = ε / 2 := hK_sum_δ
    _ < ε := half_lt_self hε

/-! ### Section 2.4: Lemma 3 (`\label{lanza}`, `main.tex:542-548`) -/

/-- The restricted semiflow `T|_M` on a `T`-invariant submodule `M : Submodule 𝕜 X`
(`main.tex:547, 552`). -/
def restrictSubmoduleSemiflow {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    (T : ℝ → X → X) (M : Submodule 𝕜 X) (hM : ∀ (t : ℝ) (x : X), x ∈ M → T t x ∈ M)
    (t : ℝ) (x : M) : M :=
  ⟨T t (x : X), hM t (x : X) x.2⟩

theorem restrictSubmoduleSemiflow_def {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    (T : ℝ → X → X) (M : Submodule 𝕜 X) (hM : ∀ (t : ℝ) (x : X), x ∈ M → T t x ∈ M) :
    restrictSubmoduleSemiflow T M hM = fun t x ↦ ⟨T t (x : X), hM t (x : X) x.2⟩ := by
  rfl

@[simp, grind =]
theorem coe_restrictSubmoduleSemiflow_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] (T : ℝ → X → X) (M : Submodule 𝕜 X)
    (hM : ∀ (t : ℝ) (x : X), x ∈ M → T t x ∈ M) (t : ℝ) (x : M) :
    ((restrictSubmoduleSemiflow T M hM t x : M) : X) = T t (x : X) := by
  rfl

@[simp]
theorem coe_pseudoTrajectory_restrictSubmoduleSemiflow {𝕜 X : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] (T : ℝ → X → X) (M : Submodule 𝕜 X)
    (hM : ∀ (t : ℝ) (x : X), x ∈ M → T t x ∈ M) (x : ℕ → M) (t : ℕ → ℝ) (τ : ℝ) :
    ((pseudoTrajectory (restrictSubmoduleSemiflow T M hM) x t τ : M) : X) =
      pseudoTrajectory T (fun i ↦ (x i : X)) t τ := by
  rw [pseudoTrajectory_def, pseudoTrajectory_def, coe_restrictSubmoduleSemiflow_apply]

/-- Core projection lemma for **Lemma 3 (`\label{lanza}`, `main.tex:542-591`)**: if a semiflow `T`
on a normed space `X` has the L-shadowing property and `P : X →L[𝕜] X` is a continuous linear
retraction onto a `T`-invariant submodule `M` (`∀ x, P x ∈ M`, `∀ x ∈ M, P x = x`, and
`∀ t ≥ 0, ∀ x, P (T t x) = T t (P x)`), then the restricted semiflow `T|_M` has the L-shadowing
property. -/
theorem hasLShadowing_subspace_of_retraction
    {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {T : ℝ → X → X} (hL : HasLShadowing T) (M : Submodule 𝕜 X)
    (hM : ∀ (t : ℝ) (x : X), x ∈ M → T t x ∈ M) (P : X →L[𝕜] X)
    (hP_mem : ∀ x : X, P x ∈ M) (hP_id : ∀ x ∈ M, P x = x)
    (hP_comm : ∀ (t : ℝ), 0 ≤ t → ∀ x : X, P (T t x) = T t (P x)) :
    HasLShadowing (restrictSubmoduleSemiflow T M hM) := by
  rw [hasLShadowing_iff] at hL ⊢
  intro ε hε
  let C : ℝ := ‖P‖ + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  obtain ⟨δ, hδ, R, hR, htr⟩ := hL (ε / C) (div_pos hε hC_pos)
  refine ⟨δ, hδ, R, hR, fun x t hpo hlim ↦ ?_⟩
  let xX : ℕ → X := fun i ↦ (x i : X)
  have hpoX : IsPseudoOrbit T δ R xX t :=
    isPseudoOrbit_iff.mpr fun i ↦ ⟨hpo.le_time i, hpo.dist_lt i⟩
  have hlimX : Tendsto (fun i : ℕ ↦ dist (T (t i) (xX i)) (xX (i + 1))) atTop (𝓝 0) := hlim
  obtain ⟨y, h, hh, hbound, hdecay⟩ := htr xX t hpoX hlimX
  let yM : M := ⟨P y, hP_mem y⟩
  have hproj_le : ∀ (s τ : ℝ), 0 ≤ s →
      dist (restrictSubmoduleSemiflow T M hM s yM)
        (pseudoTrajectory (restrictSubmoduleSemiflow T M hM) x t τ) ≤
        ‖P‖ * dist (T s y) (pseudoTrajectory T xX t τ) := by
    intro s τ hs
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, coe_restrictSubmoduleSemiflow_apply,
      coe_pseudoTrajectory_restrictSubmoduleSemiflow, Submodule.coe_mk]
    have hmem_traj : pseudoTrajectory T xX t τ ∈ M := by
      rw [pseudoTrajectory_def]
      exact hM _ _ (x (stepIndex t τ)).2
    have hdiff_P : T s (P y) - pseudoTrajectory T xX t τ =
        P (T s y - pseudoTrajectory T xX t τ) := by
      rw [map_sub, hP_comm s hs y, hP_id _ hmem_traj]
    rw [hdiff_P]
    exact P.le_opNorm _
  refine ⟨yM, h, hh, fun τ hτ ↦ ?_, ?_⟩
  · calc dist (restrictSubmoduleSemiflow T M hM (h τ) yM)
          (pseudoTrajectory (restrictSubmoduleSemiflow T M hM) x t τ)
        ≤ ‖P‖ * dist (T (h τ) y) (pseudoTrajectory T xX t τ) :=
          hproj_le (h τ) τ (hh.nonneg hτ)
      _ ≤ ‖P‖ * (ε / C) := mul_le_mul_of_nonneg_left (hbound τ hτ).le (norm_nonneg P)
      _ < C * (ε / C) :=
          mul_lt_mul_of_pos_right (by dsimp only [C]; linarith) (div_pos hε hC_pos)
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  · have hcomp : Tendsto (fun τ : ℝ ↦ ‖P‖ * dist (T τ y) (pseudoTrajectory T xX t τ))
        atTop (𝓝 0) := by
      simpa using hdecay.const_mul ‖P‖
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hcomp
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    exact hproj_le τ τ hτ

/-- Shadowing counterpart of `hasLShadowing_subspace_of_retraction` for Remark 1. -/
theorem hasShadowing_subspace_of_retraction
    {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {T : ℝ → X → X} (hS : HasShadowing T) (M : Submodule 𝕜 X)
    (hM : ∀ (t : ℝ) (x : X), x ∈ M → T t x ∈ M) (P : X →L[𝕜] X)
    (hP_mem : ∀ x : X, P x ∈ M) (hP_id : ∀ x ∈ M, P x = x)
    (hP_comm : ∀ (t : ℝ), 0 ≤ t → ∀ x : X, P (T t x) = T t (P x)) :
    HasShadowing (restrictSubmoduleSemiflow T M hM) := by
  rw [hasShadowing_iff] at hS ⊢
  intro ε hε
  let C : ℝ := ‖P‖ + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  obtain ⟨δ, hδ, R, hR, htr⟩ := hS (ε / C) (div_pos hε hC_pos)
  refine ⟨δ, hδ, R, hR, fun x t hpo ↦ ?_⟩
  let xX : ℕ → X := fun i ↦ (x i : X)
  have hpoX : IsPseudoOrbit T δ R xX t :=
    isPseudoOrbit_iff.mpr fun i ↦ ⟨hpo.le_time i, hpo.dist_lt i⟩
  obtain ⟨y, h, hh, hbound⟩ := htr xX t hpoX
  let yM : M := ⟨P y, hP_mem y⟩
  refine ⟨yM, h, hh, fun τ hτ ↦ ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm, coe_restrictSubmoduleSemiflow_apply,
    coe_pseudoTrajectory_restrictSubmoduleSemiflow, Submodule.coe_mk,
    ← hP_comm (h τ) (hh.nonneg hτ) y]
  have hmem_traj : pseudoTrajectory T xX t τ ∈ M := by
    rw [pseudoTrajectory_def]
    exact hM _ _ (x (stepIndex t τ)).2
  rw [← hP_id (pseudoTrajectory T xX t τ) hmem_traj, ← map_sub]
  calc ‖P (T (h τ) y - pseudoTrajectory T xX t τ)‖
      ≤ ‖P‖ * ‖T (h τ) y - pseudoTrajectory T xX t τ‖ := P.le_opNorm _
    _ = ‖P‖ * dist (T (h τ) y) (pseudoTrajectory T xX t τ) := by rw [dist_eq_norm]
    _ ≤ ‖P‖ * (ε / C) := mul_le_mul_of_nonneg_left (hbound τ hτ).le (norm_nonneg P)
    _ < C * (ε / C) :=
        mul_lt_mul_of_pos_right (by dsimp only [C]; linarith) (div_pos hε hC_pos)
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Continuous linear projection onto `M` along `N` for closed complementary subspaces `M, N` of a
Banach space `X`, constructed via the closed graph theorem (`main.tex:554-558`). -/
def closedComplProjection {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (M N : Submodule ℝ X) (hMN : IsCompl M N)
    (hM_closed : IsClosed (M : Set X)) (hN_closed : IsClosed (N : Set X)) : X →L[ℝ] X :=
  ContinuousLinearMap.ofIsClosedGraph (g := M.projection N hMN)
    (by
      have hgraph :
          ((M.projection N hMN).graph : Set (X × X)) =
            {p : X × X | p.2 ∈ M ∧ p.1 - p.2 ∈ N} := by
        ext ⟨x, y⟩
        change (x, y) ∈ (M.projection N hMN).graph ↔ y ∈ M ∧ x - y ∈ N
        rw [LinearMap.mem_graph_iff]
        dsimp only
        constructor
        · rintro rfl
          refine ⟨M.projection_apply_mem hMN x, ?_⟩
          rw [← M.projection_eq_self_sub_projection hMN x]
          exact N.projection_apply_mem hMN.symm x
        · rintro ⟨hyM, hxyN⟩
          have hx : x = y + (x - y) := (add_sub_cancel y x).symm
          conv_rhs => rw [hx, map_add]
          rw [M.projection_apply_of_mem_left hMN hyM,
            M.projection_apply_of_mem_right hMN hxyN, add_zero]
      rw [hgraph]
      exact (hM_closed.preimage continuous_snd).inter
        (hN_closed.preimage (continuous_fst.sub continuous_snd)))

theorem closedComplProjection_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (M N : Submodule ℝ X) (hMN : IsCompl M N)
    (hM_closed : IsClosed (M : Set X)) (hN_closed : IsClosed (N : Set X)) (x : X) :
    closedComplProjection M N hMN hM_closed hN_closed x = M.projection N hMN x := by
  rw [closedComplProjection, ContinuousLinearMap.coeFn_ofIsClosedGraph]

theorem closedComplProjection_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (M N : Submodule ℝ X) (hMN : IsCompl M N)
    (hM_closed : IsClosed (M : Set X)) (hN_closed : IsClosed (N : Set X)) (x : X) :
    closedComplProjection M N hMN hM_closed hN_closed x ∈ M := by
  rw [closedComplProjection_apply]
  exact M.projection_apply_mem hMN x

theorem closedComplProjection_eq_self_of_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (M N : Submodule ℝ X) (hMN : IsCompl M N)
    (hM_closed : IsClosed (M : Set X)) (hN_closed : IsClosed (N : Set X))
    {x : X} (hx : x ∈ M) :
    closedComplProjection M N hMN hM_closed hN_closed x = x := by
  rw [closedComplProjection_apply]
  exact M.projection_apply_of_mem_left hMN hx

theorem closedComplProjection_eq_zero_of_mem_right {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (M N : Submodule ℝ X) (hMN : IsCompl M N)
    (hM_closed : IsClosed (M : Set X)) (hN_closed : IsClosed (N : Set X))
    {x : X} (hx : x ∈ N) :
    closedComplProjection M N hMN hM_closed hN_closed x = 0 := by
  rw [closedComplProjection_apply]
  exact M.projection_apply_of_mem_right hMN hx

theorem closedComplProjection_comm_of_invariant {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (M N : Submodule ℝ X) (hMN : IsCompl M N)
    (hM_closed : IsClosed (M : Set X)) (hN_closed : IsClosed (N : Set X))
    (B : X →ₗ[ℝ] X) (hBM : ∀ x ∈ M, B x ∈ M) (hBN : ∀ x ∈ N, B x ∈ N) (x : X) :
    closedComplProjection M N hMN hM_closed hN_closed (B x) =
      B (closedComplProjection M N hMN hM_closed hN_closed x) := by
  let P := closedComplProjection M N hMN hM_closed hN_closed
  have hP_mem : P x ∈ M := closedComplProjection_mem M N hMN hM_closed hN_closed x
  have hsub_mem : x - P x ∈ N := by
    dsimp only [P]
    rw [closedComplProjection_apply, ← M.projection_eq_self_sub_projection hMN x]
    exact N.projection_apply_mem hMN.symm x
  have hx_split : x = P x + (x - P x) := (add_sub_cancel (P x) x).symm
  conv_lhs => rw [hx_split, map_add, map_add]
  rw [closedComplProjection_eq_self_of_mem M N hMN hM_closed hN_closed (hBM (P x) hP_mem),
    closedComplProjection_eq_zero_of_mem_right M N hMN hM_closed hN_closed
      (hBN (x - P x) hsub_mem),
    add_zero]

/-- Single-factor version of **Lemma 3**: if `S` has the L-shadowing property and
`X = M ⊕ N` is a direct sum of `S`-invariant closed subspaces, then `S|_M` has the L-shadowing
property. -/
theorem cauchyHasLShadowing_restrict_of_isCompl
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (hL : CauchyHasLShadowing S)
    (M N : Submodule ℝ X) (hMN : IsCompl M N)
    (hM_closed : IsClosed (M : Set X)) (hN_closed : IsClosed (N : Set X))
    (hM_inv : ∀ t : ℝ≥0, ∀ x ∈ M, S t x ∈ M)
    (hN_inv : ∀ t : ℝ≥0, ∀ x ∈ N, S t x ∈ N) :
    CauchyHasLShadowing (S.restrict M hM_inv) := by
  let P := closedComplProjection M N hMN hM_closed hN_closed
  have hM_real : ∀ (t : ℝ) (x : X), x ∈ M → semigroupSemiflow S t x ∈ M := by
    intro t x hx
    rw [semigroupSemiflow_apply, StronglyContinuousSemigroup.realOperator_def]
    exact hM_inv t.toNNReal x hx
  have hN_real : ∀ (t : ℝ) (x : X), x ∈ N → semigroupSemiflow S t x ∈ N := by
    intro t x hx
    rw [semigroupSemiflow_apply, StronglyContinuousSemigroup.realOperator_def]
    exact hN_inv t.toNNReal x hx
  have hsf_eq : semigroupSemiflow (S.restrict M hM_inv) =
      restrictSubmoduleSemiflow (semigroupSemiflow S) M hM_real := by
    ext t w
    simp [semigroupSemiflow_apply, restrictSubmoduleSemiflow_def]
  rw [cauchyHasLShadowing_iff] at hL ⊢
  rw [hsf_eq]
  refine hasLShadowing_subspace_of_retraction hL M hM_real P
    (closedComplProjection_mem M N hMN hM_closed hN_closed)
    (fun _ hx ↦ closedComplProjection_eq_self_of_mem M N hMN hM_closed hN_closed hx)
    (fun t _ x ↦ ?_)
  have hcomm := closedComplProjection_comm_of_invariant M N hMN hM_closed hN_closed
    (S.realOperator t).toLinearMap
    (fun z hz ↦ by simpa [semigroupSemiflow_apply] using hM_real t z hz)
    (fun z hz ↦ by simpa [semigroupSemiflow_apply] using hN_real t z hz) x
  rw [semigroupSemiflow_apply, semigroupSemiflow_apply]
  exact hcomm

/-- **Lemma 3 (`\label{lanza}`, `main.tex:542-548`)**: Let `T` be a semigroup of linear operators
of a Banach space `X`. If `T` has the L-shadowing property, and there is a direct sum `X = M ⊕ N`
by closed subspaces `M, N` such that `T(t) M ⊂ M` and `T(t) N ⊂ N` for all `t ≥ 0`, then the
restricted semigroups `T|_M` and `T|_N` have the L-shadowing property. -/
theorem lemma_lanza
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (hL : CauchyHasLShadowing S)
    (M N : Submodule ℝ X) (hMN : IsCompl M N)
    (hM_closed : IsClosed (M : Set X)) (hN_closed : IsClosed (N : Set X))
    (hM_inv : ∀ t : ℝ≥0, ∀ x ∈ M, S t x ∈ M)
    (hN_inv : ∀ t : ℝ≥0, ∀ x ∈ N, S t x ∈ N) :
    CauchyHasLShadowing (S.restrict M hM_inv) ∧
      CauchyHasLShadowing (S.restrict N hN_inv) :=
  ⟨cauchyHasLShadowing_restrict_of_isCompl S hL M N hMN hM_closed hN_closed hM_inv hN_inv,
    cauchyHasLShadowing_restrict_of_isCompl S hL N M hMN.symm hN_closed hM_closed hN_inv hM_inv⟩

/-- Shadowing counterpart of **Lemma 3** for Remark 1. -/
theorem lemma_lanza_shadowing
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (hSh : CauchyHasShadowing S)
    (M N : Submodule ℝ X) (hMN : IsCompl M N)
    (hM_closed : IsClosed (M : Set X)) (hN_closed : IsClosed (N : Set X))
    (hM_inv : ∀ t : ℝ≥0, ∀ x ∈ M, S t x ∈ M)
    (hN_inv : ∀ t : ℝ≥0, ∀ x ∈ N, S t x ∈ N) :
    CauchyHasShadowing (S.restrict M hM_inv) ∧
      CauchyHasShadowing (S.restrict N hN_inv) := by
  have hsingle : ∀ (A B : Submodule ℝ X) (hAB : IsCompl A B)
      (hA_cl : IsClosed (A : Set X)) (hB_cl : IsClosed (B : Set X))
      (hA_inv : ∀ t : ℝ≥0, ∀ x ∈ A, S t x ∈ A)
      (hB_inv : ∀ t : ℝ≥0, ∀ x ∈ B, S t x ∈ B),
      CauchyHasShadowing (S.restrict A hA_inv) := by
    intro A B hAB hA_cl hB_cl hA_inv hB_inv
    let P := closedComplProjection A B hAB hA_cl hB_cl
    have hA_real : ∀ (t : ℝ) (x : X), x ∈ A → semigroupSemiflow S t x ∈ A := by
      intro t x hx
      rw [semigroupSemiflow_apply, StronglyContinuousSemigroup.realOperator_def]
      exact hA_inv t.toNNReal x hx
    have hB_real : ∀ (t : ℝ) (x : X), x ∈ B → semigroupSemiflow S t x ∈ B := by
      intro t x hx
      rw [semigroupSemiflow_apply, StronglyContinuousSemigroup.realOperator_def]
      exact hB_inv t.toNNReal x hx
    have hsf_eq : semigroupSemiflow (S.restrict A hA_inv) =
        restrictSubmoduleSemiflow (semigroupSemiflow S) A hA_real := by
      ext t w
      simp [semigroupSemiflow_apply, restrictSubmoduleSemiflow_def]
    have hSh' := cauchyHasShadowing_iff.mp hSh
    rw [cauchyHasShadowing_iff, hsf_eq]
    refine hasShadowing_subspace_of_retraction hSh' A hA_real P
      (closedComplProjection_mem A B hAB hA_cl hB_cl)
      (fun _ hx ↦ closedComplProjection_eq_self_of_mem A B hAB hA_cl hB_cl hx)
      (fun t _ x ↦ ?_)
    have hcomm := closedComplProjection_comm_of_invariant A B hAB hA_cl hB_cl
      (S.realOperator t).toLinearMap
      (fun z hz ↦ by simpa [semigroupSemiflow_apply] using hA_real t z hz)
      (fun z hz ↦ by simpa [semigroupSemiflow_apply] using hB_real t z hz) x
    rw [semigroupSemiflow_apply, semigroupSemiflow_apply]
    exact hcomm
  exact ⟨hsingle M N hMN hM_closed hN_closed hM_inv hN_inv,
    hsingle N M hMN.symm hN_closed hM_closed hN_inv hM_inv⟩

end Papers.arxiv_2406_03951

end
