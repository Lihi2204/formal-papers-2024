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

public import PaperLib.Analysis.Semigroups.ExponentialDichotomy
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Definitions and Examples for the L-Shadowing Lemma for the Cauchy Equation

This module formalizes Section 1 (Introduction) of K. Lee and C. A. Morales,
*L-shadowing lemma for the Cauchy equation* (`arXiv:2406.03951v1`), including:

* Continuous-time semiflows `IsSemiflow` on a topological or metric space `X`.
* `(δ, R)`-pseudo orbits (`IsPseudoOrbit`), accumulated jump times `accumTime`
  ($\hat{t}_0 = 0$, $\hat{t}_i = \sum_{j=0}^{i-1} t_j$), step index `stepIndex`, and the
  piecewise trajectory `pseudoTrajectory` ($x_0 * t = T(t - \hat{t}_i) x_i$ for
  $\hat{t}_i \le t < \hat{t}_{i+1}$).
* Time reparametrizations `IsReparametrization` (increasing homeomorphisms
  $h : [0, \infty) \to [0, \infty)$).
* **Definition 1** (`HasShadowing`) and **Definition 2** (`HasLShadowing`), together with their
  unreparametrized strong counterparts (`HasStrongShadowing`, `HasStrongLShadowing`).
* **Definition 3** (`CauchyHasShadowing`, `CauchyHasLShadowing`) and **Definition 4**
  (`IsHyperbolicOperator`, `IsHyperbolicSemigroup`) for $C_0$-semigroups and the abstract Cauchy
  problem $\dot{u} = A u$ on a complex Banach space `X`.
* **Example 1** (`not_cauchyHasLShadowing_id`, `not_cauchyHasShadowing_id`): the trivial
  semigroup $T(t) = I$ on a nontrivial normed space does not have the L-shadowing (or shadowing)
  property.

All proofs run under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Metric Set TauCeti.Semigroups
open scoped NNReal Topology

namespace Papers.arxiv_2406_03951

/-! ### Section 1.1: Semiflows, pseudo orbits, and piecewise trajectories -/

/-- A continuous-time semiflow on a topological space `X`: a family `T : ℝ → X → X` such that
`T(t)` is continuous for every `t ≥ 0`, `T(0) = id`, and `T(s + t) = T(s) ∘ T(t)` for all
`s, t ≥ 0` (`main.tex:95`). -/
def IsSemiflow {X : Type*} [TopologicalSpace X] (T : ℝ → X → X) : Prop :=
  (∀ t : ℝ, 0 ≤ t → Continuous (T t)) ∧
    (∀ x : X, T 0 x = x) ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x : X, T (s + t) x = T s (T t x))

theorem isSemiflow_def {X : Type*} [TopologicalSpace X] (T : ℝ → X → X) :
    IsSemiflow T =
      ((∀ t : ℝ, 0 ≤ t → Continuous (T t)) ∧
        (∀ x : X, T 0 x = x) ∧
        (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x : X, T (s + t) x = T s (T t x))) := by
  rfl

@[simp, grind =]
theorem isSemiflow_iff {X : Type*} [TopologicalSpace X] {T : ℝ → X → X} :
    IsSemiflow T ↔
      (∀ t : ℝ, 0 ≤ t → Continuous (T t)) ∧
        (∀ x : X, T 0 x = x) ∧
        (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x : X, T (s + t) x = T s (T t x)) := by
  rw [isSemiflow_def]

theorem IsSemiflow.continuous {X : Type*} [TopologicalSpace X] {T : ℝ → X → X}
    (hT : IsSemiflow T) {t : ℝ} (ht : 0 ≤ t) : Continuous (T t) :=
  hT.1 t ht

theorem IsSemiflow.map_zero {X : Type*} [TopologicalSpace X] {T : ℝ → X → X}
    (hT : IsSemiflow T) (x : X) : T 0 x = x :=
  hT.2.1 x

theorem IsSemiflow.map_add {X : Type*} [TopologicalSpace X] {T : ℝ → X → X}
    (hT : IsSemiflow T) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) :
    T (s + t) x = T s (T t x) :=
  hT.2.2 s t hs ht x

/-- A sequence `(x_i, t_i)_{i ≥ 0}` in `X × (0, ∞)` is a `(δ, R)`-pseudo orbit of `T` if
`t_i ≥ R` and `dist (T (t_i) x_i) x_{i+1} < δ` for all `i ≥ 0` (`main.tex:100-104`). -/
def IsPseudoOrbit {X : Type*} [PseudoMetricSpace X] (T : ℝ → X → X) (δ R : ℝ)
    (x : ℕ → X) (t : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, R ≤ t i ∧ dist (T (t i) (x i)) (x (i + 1)) < δ

theorem isPseudoOrbit_def {X : Type*} [PseudoMetricSpace X] (T : ℝ → X → X) (δ R : ℝ)
    (x : ℕ → X) (t : ℕ → ℝ) :
    IsPseudoOrbit T δ R x t = (∀ i : ℕ, R ≤ t i ∧ dist (T (t i) (x i)) (x (i + 1)) < δ) := by
  rfl

@[simp, grind =]
theorem isPseudoOrbit_iff {X : Type*} [PseudoMetricSpace X] {T : ℝ → X → X} {δ R : ℝ}
    {x : ℕ → X} {t : ℕ → ℝ} :
    IsPseudoOrbit T δ R x t ↔ ∀ i : ℕ, R ≤ t i ∧ dist (T (t i) (x i)) (x (i + 1)) < δ := by
  rw [isPseudoOrbit_def]

theorem IsPseudoOrbit.le_time {X : Type*} [PseudoMetricSpace X] {T : ℝ → X → X} {δ R : ℝ}
    {x : ℕ → X} {t : ℕ → ℝ} (h : IsPseudoOrbit T δ R x t) (i : ℕ) : R ≤ t i :=
  (h i).1

theorem IsPseudoOrbit.dist_lt {X : Type*} [PseudoMetricSpace X] {T : ℝ → X → X} {δ R : ℝ}
    {x : ℕ → X} {t : ℕ → ℝ} (h : IsPseudoOrbit T δ R x t) (i : ℕ) :
    dist (T (t i) (x i)) (x (i + 1)) < δ :=
  (h i).2

theorem IsPseudoOrbit.mono {X : Type*} [PseudoMetricSpace X] {T : ℝ → X → X}
    {δ δ' R R' : ℝ} {x : ℕ → X} {t : ℕ → ℝ} (h : IsPseudoOrbit T δ R x t)
    (hδ : δ ≤ δ') (hR : R' ≤ R) : IsPseudoOrbit T δ' R' x t := fun i ↦
  ⟨hR.trans (h.le_time i), (h.dist_lt i).trans_le hδ⟩

/-- The accumulated jump times $\hat{t}_0 = 0$ and $\hat{t}_i = \sum_{j=0}^{i-1} t_j$ for $i > 0$
(`main.tex:106-110`). -/
def accumTime (t : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, t j

theorem accumTime_def (t : ℕ → ℝ) (i : ℕ) :
    accumTime t i = ∑ j ∈ Finset.range i, t j := by
  rfl

@[simp, grind =]
theorem accumTime_zero (t : ℕ → ℝ) : accumTime t 0 = 0 := by
  rw [accumTime_def, Finset.range_zero, Finset.sum_empty]

@[simp, grind =]
theorem accumTime_succ (t : ℕ → ℝ) (i : ℕ) :
    accumTime t (i + 1) = accumTime t i + t i := by
  rw [accumTime_def, accumTime_def, Finset.sum_range_succ]

theorem accumTime_one (t : ℕ → ℝ) : accumTime t 1 = t 0 := by
  rw [accumTime_succ, accumTime_zero, zero_add]

theorem accumTime_add (t : ℕ → ℝ) (i k : ℕ) :
    accumTime t (i + k) = accumTime t i + ∑ j ∈ Finset.range k, t (i + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, accumTime_succ, ih, Finset.sum_range_succ, add_assoc]

theorem mul_le_accumTime_sub {t : ℕ → ℝ} {R : ℝ} (ht : ∀ j, R ≤ t j) {i k : ℕ} (hik : i ≤ k) :
    ((k - i : ℕ) : ℝ) * R ≤ accumTime t k - accumTime t i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hik
  rw [Nat.add_sub_cancel_left, accumTime_add, add_sub_cancel_left]
  calc ((m : ℝ) * R)
      = ∑ _j ∈ Finset.range m, R := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range m, t (i + j) := Finset.sum_le_sum fun j _ ↦ ht (i + j)

theorem mul_le_accumTime {t : ℕ → ℝ} {R : ℝ} (ht : ∀ j, R ≤ t j) (i : ℕ) :
    (i : ℝ) * R ≤ accumTime t i := by
  simpa using mul_le_accumTime_sub ht (Nat.zero_le i)

theorem accumTime_nonneg {t : ℕ → ℝ} {R : ℝ} (hR : 0 ≤ R) (ht : ∀ j, R ≤ t j) (i : ℕ) :
    0 ≤ accumTime t i :=
  (mul_nonneg (Nat.cast_nonneg i) hR).trans (mul_le_accumTime ht i)

theorem accumTime_monotone {t : ℕ → ℝ} {R : ℝ} (hR : 0 ≤ R) (ht : ∀ j, R ≤ t j) :
    Monotone (accumTime t) := by
  intro i k hik
  have hsub := mul_le_accumTime_sub ht hik
  have hnn : 0 ≤ ((k - i : ℕ) : ℝ) * R := mul_nonneg (Nat.cast_nonneg _) hR
  linarith

theorem accumTime_strictMono {t : ℕ → ℝ} {R : ℝ} (hR : 0 < R) (ht : ∀ j, R ≤ t j) :
    StrictMono (accumTime t) := by
  intro i k hik
  have hsub := mul_le_accumTime_sub ht hik.le
  have hpos : 0 < ((k - i : ℕ) : ℝ) * R :=
    mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hik)) hR
  linarith

theorem exists_lt_accumTime {t : ℕ → ℝ} {R : ℝ} (hR : 0 < R) (ht : ∀ j, R ≤ t j) (τ : ℝ) :
    ∃ i : ℕ, τ < accumTime t (i + 1) := by
  obtain ⟨i, hi⟩ := exists_nat_gt (τ / R)
  refine ⟨i, ?_⟩
  have hlt : τ < (i : ℝ) * R := (div_lt_iff₀ hR).mp hi
  have hle : (i : ℝ) * R ≤ accumTime t i := mul_le_accumTime ht i
  have hstep : accumTime t i < accumTime t (i + 1) :=
    accumTime_strictMono hR ht (Nat.lt_succ_self i)
  linarith

/-- The step index `i` of a time `τ : ℝ` with respect to jump durations `t : ℕ → ℝ`, returning
the smallest `i : ℕ` with `τ < \hat{t}_{i+1}` when one exists and `0` otherwise. -/
def stepIndex (t : ℕ → ℝ) (τ : ℝ) : ℕ :=
  sInf {i : ℕ | τ < accumTime t (i + 1)}

theorem stepIndex_def (t : ℕ → ℝ) (τ : ℝ) :
    stepIndex t τ = sInf {i : ℕ | τ < accumTime t (i + 1)} := by
  rfl

theorem lt_accumTime_stepIndex_succ {t : ℕ → ℝ} {R : ℝ} (hR : 0 < R) (ht : ∀ j, R ≤ t j)
    (τ : ℝ) : τ < accumTime t (stepIndex t τ + 1) := by
  have hex : {i : ℕ | τ < accumTime t (i + 1)}.Nonempty := exists_lt_accumTime hR ht τ
  rw [stepIndex_def]
  exact Nat.sInf_mem hex

theorem accumTime_stepIndex_le (t : ℕ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    accumTime t (stepIndex t τ) ≤ τ := by
  rcases Nat.eq_zero_or_pos (stepIndex t τ) with h0 | hpos
  · rw [h0, accumTime_zero]
    exact hτ
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hk]
    by_contra! hlt
    have hle : stepIndex t τ ≤ k := by
      rw [stepIndex_def]
      exact Nat.sInf_le hlt
    omega

theorem stepIndex_eq_of_mem_Ico {t : ℕ → ℝ} {R : ℝ} (hR : 0 < R) (ht : ∀ j, R ≤ t j)
    {i : ℕ} {τ : ℝ} (h₁ : accumTime t i ≤ τ) (h₂ : τ < accumTime t (i + 1)) :
    stepIndex t τ = i := by
  have hτ : 0 ≤ τ := (accumTime_nonneg hR.le ht i).trans h₁
  have hle1 : accumTime t (stepIndex t τ) < accumTime t (i + 1) :=
    (accumTime_stepIndex_le t hτ).trans_lt h₂
  have hle2 : accumTime t i < accumTime t (stepIndex t τ + 1) :=
    h₁.trans_lt (lt_accumTime_stepIndex_succ hR ht τ)
  have hlt1 : stepIndex t τ < i + 1 := (accumTime_strictMono hR ht).lt_iff_lt.mp hle1
  have hlt2 : i < stepIndex t τ + 1 := (accumTime_strictMono hR ht).lt_iff_lt.mp hle2
  omega

theorem stepIndex_accumTime {t : ℕ → ℝ} {R : ℝ} (hR : 0 < R) (ht : ∀ j, R ≤ t j) (i : ℕ) :
    stepIndex t (accumTime t i) = i :=
  stepIndex_eq_of_mem_Ico hR ht le_rfl (accumTime_strictMono hR ht (Nat.lt_succ_self i))

theorem le_stepIndex_of_accumTime_le {t : ℕ → ℝ} {R : ℝ} (hR : 0 < R) (ht : ∀ j, R ≤ t j)
    {i : ℕ} {τ : ℝ} (h : accumTime t i ≤ τ) : i ≤ stepIndex t τ := by
  have hlt : accumTime t i < accumTime t (stepIndex t τ + 1) :=
    h.trans_lt (lt_accumTime_stepIndex_succ hR ht τ)
  have hlt' : i < stepIndex t τ + 1 := (accumTime_strictMono hR ht).lt_iff_lt.mp hlt
  omega

theorem stepIndex_tendsto_atTop {t : ℕ → ℝ} {R : ℝ} (hR : 0 < R) (ht : ∀ j, R ≤ t j) :
    Tendsto (stepIndex t) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro i
  refine ⟨accumTime t i, fun τ hτ ↦ le_stepIndex_of_accumTime_le hR ht hτ⟩

/-- The piecewise trajectory $x_0 * \tau = T(\tau - \hat{t}_i) x_i$ for
$\hat{t}_i \le \tau < \hat{t}_{i+1}$ associated to a sequence `(x_i, t_i)_{i ≥ 0}`
(`main.tex:112-114`). -/
def pseudoTrajectory {X : Type*} (T : ℝ → X → X) (x : ℕ → X) (t : ℕ → ℝ) (τ : ℝ) : X :=
  T (τ - accumTime t (stepIndex t τ)) (x (stepIndex t τ))

theorem pseudoTrajectory_def {X : Type*} (T : ℝ → X → X) (x : ℕ → X) (t : ℕ → ℝ) (τ : ℝ) :
    pseudoTrajectory T x t τ = T (τ - accumTime t (stepIndex t τ)) (x (stepIndex t τ)) := by
  rfl

theorem pseudoTrajectory_eq_of_mem_Ico {X : Type*} (T : ℝ → X → X) (x : ℕ → X)
    {t : ℕ → ℝ} {R : ℝ} (hR : 0 < R) (ht : ∀ j, R ≤ t j) {i : ℕ} {τ : ℝ}
    (h₁ : accumTime t i ≤ τ) (h₂ : τ < accumTime t (i + 1)) :
    pseudoTrajectory T x t τ = T (τ - accumTime t i) (x i) := by
  rw [pseudoTrajectory_def, stepIndex_eq_of_mem_Ico hR ht h₁ h₂]

theorem pseudoTrajectory_accumTime {X : Type*} {T : ℝ → X → X}
    (hT0 : ∀ y : X, T 0 y = y) (x : ℕ → X) {t : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (ht : ∀ j, R ≤ t j) (i : ℕ) :
    pseudoTrajectory T x t (accumTime t i) = x i := by
  rw [pseudoTrajectory_def, stepIndex_accumTime hR ht i, sub_self, hT0]

theorem pseudoTrajectory_zero {X : Type*} {T : ℝ → X → X}
    (hT0 : ∀ y : X, T 0 y = y) (x : ℕ → X) {t : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (ht : ∀ j, R ≤ t j) :
    pseudoTrajectory T x t 0 = x 0 := by
  simpa using pseudoTrajectory_accumTime hT0 x hR ht 0

/-! ### Section 1.2: Reparametrizations, shadowing, and L-shadowing (Definitions 1 & 2) -/

/-- An increasing homeomorphism $h : [0, \infty) \to [0, \infty)$ (`main.tex:118, 135`). -/
def IsReparametrization (h : ℝ → ℝ) : Prop :=
  ContinuousOn h (Ici 0) ∧ StrictMonoOn h (Ici 0) ∧ BijOn h (Ici 0) (Ici 0)

theorem isReparametrization_def (h : ℝ → ℝ) :
    IsReparametrization h =
      (ContinuousOn h (Ici 0) ∧ StrictMonoOn h (Ici 0) ∧ BijOn h (Ici 0) (Ici 0)) := by
  rfl

@[simp, grind =]
theorem isReparametrization_iff {h : ℝ → ℝ} :
    IsReparametrization h ↔
      ContinuousOn h (Ici 0) ∧ StrictMonoOn h (Ici 0) ∧ BijOn h (Ici 0) (Ici 0) := by
  rw [isReparametrization_def]

theorem isReparametrization_id : IsReparametrization id :=
  ⟨continuousOn_id, strictMonoOn_id, bijOn_id (Ici 0)⟩

theorem IsReparametrization.nonneg {h : ℝ → ℝ} (hh : IsReparametrization h) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ h t :=
  hh.2.2.mapsTo ht

theorem IsReparametrization.map_zero {h : ℝ → ℝ} (hh : IsReparametrization h) : h 0 = 0 := by
  have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
  obtain ⟨t, ht, ht0⟩ := hh.2.2.surjOn h0_mem
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hpos
  · exact ht0
  · have hlt : h 0 < h t := hh.2.1 h0_mem ht hpos
    have hge : 0 ≤ h 0 := hh.nonneg le_rfl
    linarith

/-- **Definition 1 (`main.tex:116-122`)**: A semiflow `T` has the *shadowing property* if for
every `ε > 0` there are `δ, R > 0` such that for every `(δ, R)`-pseudo orbit `(x_i, t_i)` of `T`
there are `x ∈ X` and an increasing homeomorphism `h : [0, ∞) → [0, ∞)` such that
`dist (T (h t) x) (x_0 * t) < ε` for all `t ≥ 0`. -/
def HasShadowing {X : Type*} [PseudoMetricSpace X] (T : ℝ → X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ R > 0, ∀ (x : ℕ → X) (t : ℕ → ℝ),
    IsPseudoOrbit T δ R x t →
    ∃ (y : X) (h : ℝ → ℝ), IsReparametrization h ∧
      ∀ τ ≥ 0, dist (T (h τ) y) (pseudoTrajectory T x t τ) < ε

theorem hasShadowing_def {X : Type*} [PseudoMetricSpace X] (T : ℝ → X → X) :
    HasShadowing T =
      (∀ ε > 0, ∃ δ > 0, ∃ R > 0, ∀ (x : ℕ → X) (t : ℕ → ℝ),
        IsPseudoOrbit T δ R x t →
        ∃ (y : X) (h : ℝ → ℝ), IsReparametrization h ∧
          ∀ τ ≥ 0, dist (T (h τ) y) (pseudoTrajectory T x t τ) < ε) := by
  rfl

@[simp, grind =]
theorem hasShadowing_iff {X : Type*} [PseudoMetricSpace X] {T : ℝ → X → X} :
    HasShadowing T ↔
      ∀ ε > 0, ∃ δ > 0, ∃ R > 0, ∀ (x : ℕ → X) (t : ℕ → ℝ),
        IsPseudoOrbit T δ R x t →
        ∃ (y : X) (h : ℝ → ℝ), IsReparametrization h ∧
          ∀ τ ≥ 0, dist (T (h τ) y) (pseudoTrajectory T x t τ) < ε := by
  rw [hasShadowing_def]

/-- **Definition 2 (`main.tex:128-141`)**: A semiflow `T` has the *L-shadowing property* if for
every `ε > 0` there are `δ, R > 0` such that for every `(δ, R)`-pseudo orbit `(x_i, t_i)` of `T`
satisfying $\lim_{i \to \infty} d(T(t_i) x_i, x_{i+1}) = 0$, there are `x ∈ X` and an increasing
homeomorphism `h : [0, ∞) → [0, ∞)` such that `dist (T (h t) x) (x_0 * t) < ε` for all `t ≥ 0`
and $\lim_{t \to \infty} d(T(t) x, x_0 * t) = 0$. -/
def HasLShadowing {X : Type*} [PseudoMetricSpace X] (T : ℝ → X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ R > 0, ∀ (x : ℕ → X) (t : ℕ → ℝ),
    IsPseudoOrbit T δ R x t →
    Tendsto (fun i : ℕ ↦ dist (T (t i) (x i)) (x (i + 1))) atTop (𝓝 0) →
    ∃ (y : X) (h : ℝ → ℝ), IsReparametrization h ∧
      (∀ τ ≥ 0, dist (T (h τ) y) (pseudoTrajectory T x t τ) < ε) ∧
      Tendsto (fun τ : ℝ ↦ dist (T τ y) (pseudoTrajectory T x t τ)) atTop (𝓝 0)

theorem hasLShadowing_def {X : Type*} [PseudoMetricSpace X] (T : ℝ → X → X) :
    HasLShadowing T =
      (∀ ε > 0, ∃ δ > 0, ∃ R > 0, ∀ (x : ℕ → X) (t : ℕ → ℝ),
        IsPseudoOrbit T δ R x t →
        Tendsto (fun i : ℕ ↦ dist (T (t i) (x i)) (x (i + 1))) atTop (𝓝 0) →
        ∃ (y : X) (h : ℝ → ℝ), IsReparametrization h ∧
          (∀ τ ≥ 0, dist (T (h τ) y) (pseudoTrajectory T x t τ) < ε) ∧
          Tendsto (fun τ : ℝ ↦ dist (T τ y) (pseudoTrajectory T x t τ)) atTop (𝓝 0)) := by
  rfl

@[simp, grind =]
theorem hasLShadowing_iff {X : Type*} [PseudoMetricSpace X] {T : ℝ → X → X} :
    HasLShadowing T ↔
      ∀ ε > 0, ∃ δ > 0, ∃ R > 0, ∀ (x : ℕ → X) (t : ℕ → ℝ),
        IsPseudoOrbit T δ R x t →
        Tendsto (fun i : ℕ ↦ dist (T (t i) (x i)) (x (i + 1))) atTop (𝓝 0) →
        ∃ (y : X) (h : ℝ → ℝ), IsReparametrization h ∧
          (∀ τ ≥ 0, dist (T (h τ) y) (pseudoTrajectory T x t τ) < ε) ∧
          Tendsto (fun τ : ℝ ↦ dist (T τ y) (pseudoTrajectory T x t τ)) atTop (𝓝 0) := by
  rw [hasLShadowing_def]

/-- Unreparametrized (strong) shadowing property (`main.tex:228`, Komuro `\cite{k}`): shadowing
with the identity reparametrization $h(t) = t$. -/
def HasStrongShadowing {X : Type*} [PseudoMetricSpace X] (T : ℝ → X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ R > 0, ∀ (x : ℕ → X) (t : ℕ → ℝ),
    IsPseudoOrbit T δ R x t →
    ∃ y : X, ∀ τ ≥ 0, dist (T τ y) (pseudoTrajectory T x t τ) < ε

theorem hasStrongShadowing_def {X : Type*} [PseudoMetricSpace X] (T : ℝ → X → X) :
    HasStrongShadowing T =
      (∀ ε > 0, ∃ δ > 0, ∃ R > 0, ∀ (x : ℕ → X) (t : ℕ → ℝ),
        IsPseudoOrbit T δ R x t →
        ∃ y : X, ∀ τ ≥ 0, dist (T τ y) (pseudoTrajectory T x t τ) < ε) := by
  rfl

@[simp, grind =]
theorem hasStrongShadowing_iff {X : Type*} [PseudoMetricSpace X] {T : ℝ → X → X} :
    HasStrongShadowing T ↔
      ∀ ε > 0, ∃ δ > 0, ∃ R > 0, ∀ (x : ℕ → X) (t : ℕ → ℝ),
        IsPseudoOrbit T δ R x t →
        ∃ y : X, ∀ τ ≥ 0, dist (T τ y) (pseudoTrajectory T x t τ) < ε := by
  rw [hasStrongShadowing_def]

theorem HasStrongShadowing.hasShadowing {X : Type*} [PseudoMetricSpace X] {T : ℝ → X → X}
    (h : HasStrongShadowing T) : HasShadowing T := by
  intro ε hε
  obtain ⟨δ, hδ, R, hR, htr⟩ := h ε hε
  refine ⟨δ, hδ, R, hR, fun x t hpo ↦ ?_⟩
  obtain ⟨y, hy⟩ := htr x t hpo
  exact ⟨y, id, isReparametrization_id, hy⟩

/-- Unreparametrized (strong) L-shadowing property: L-shadowing with the identity
reparametrization $h(t) = t$ (`main.tex:228, 674`). -/
def HasStrongLShadowing {X : Type*} [PseudoMetricSpace X] (T : ℝ → X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ R > 0, ∀ (x : ℕ → X) (t : ℕ → ℝ),
    IsPseudoOrbit T δ R x t →
    Tendsto (fun i : ℕ ↦ dist (T (t i) (x i)) (x (i + 1))) atTop (𝓝 0) →
    ∃ y : X,
      (∀ τ ≥ 0, dist (T τ y) (pseudoTrajectory T x t τ) < ε) ∧
      Tendsto (fun τ : ℝ ↦ dist (T τ y) (pseudoTrajectory T x t τ)) atTop (𝓝 0)

theorem hasStrongLShadowing_def {X : Type*} [PseudoMetricSpace X] (T : ℝ → X → X) :
    HasStrongLShadowing T =
      (∀ ε > 0, ∃ δ > 0, ∃ R > 0, ∀ (x : ℕ → X) (t : ℕ → ℝ),
        IsPseudoOrbit T δ R x t →
        Tendsto (fun i : ℕ ↦ dist (T (t i) (x i)) (x (i + 1))) atTop (𝓝 0) →
        ∃ y : X,
          (∀ τ ≥ 0, dist (T τ y) (pseudoTrajectory T x t τ) < ε) ∧
          Tendsto (fun τ : ℝ ↦ dist (T τ y) (pseudoTrajectory T x t τ)) atTop (𝓝 0)) := by
  rfl

@[simp, grind =]
theorem hasStrongLShadowing_iff {X : Type*} [PseudoMetricSpace X] {T : ℝ → X → X} :
    HasStrongLShadowing T ↔
      ∀ ε > 0, ∃ δ > 0, ∃ R > 0, ∀ (x : ℕ → X) (t : ℕ → ℝ),
        IsPseudoOrbit T δ R x t →
        Tendsto (fun i : ℕ ↦ dist (T (t i) (x i)) (x (i + 1))) atTop (𝓝 0) →
        ∃ y : X,
          (∀ τ ≥ 0, dist (T τ y) (pseudoTrajectory T x t τ) < ε) ∧
          Tendsto (fun τ : ℝ ↦ dist (T τ y) (pseudoTrajectory T x t τ)) atTop (𝓝 0) := by
  rw [hasStrongLShadowing_def]

theorem HasStrongLShadowing.hasLShadowing {X : Type*} [PseudoMetricSpace X] {T : ℝ → X → X}
    (h : HasStrongLShadowing T) : HasLShadowing T := by
  intro ε hε
  obtain ⟨δ, hδ, R, hR, htr⟩ := h ε hε
  refine ⟨δ, hδ, R, hR, fun x t hpo hlim ↦ ?_⟩
  obtain ⟨y, hy1, hy2⟩ := htr x t hpo hlim
  exact ⟨y, id, isReparametrization_id, hy1, hy2⟩

/-! ### Section 1.3: $C_0$-semigroups, Cauchy problem shadowing, and hyperbolicity (Defs 3 & 4) -/

/-- The underlying semiflow `t ↦ S.realOperator t` of a $C_0$-semigroup `S` on a normed space `X`
(`main.tex:146-158`). -/
def semigroupSemiflow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : StronglyContinuousSemigroup X) (t : ℝ) (x : X) : X :=
  S.realOperator t x

theorem semigroupSemiflow_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : StronglyContinuousSemigroup X) :
    semigroupSemiflow S = fun t x ↦ S.realOperator t x := by
  rfl

@[simp, grind =]
theorem semigroupSemiflow_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : StronglyContinuousSemigroup X) (t : ℝ) (x : X) :
    semigroupSemiflow S t x = S.realOperator t x := by
  rw [semigroupSemiflow_def]

theorem isSemiflow_semigroupSemiflow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : StronglyContinuousSemigroup X) : IsSemiflow (semigroupSemiflow S) := by
  refine ⟨fun t _ ↦ (S.realOperator t).continuous, fun x ↦ ?_, fun s t hs ht x ↦ ?_⟩
  · simp [semigroupSemiflow, S.realOperator_zero]
  · simp [semigroupSemiflow, S.realOperator_add_apply s t hs ht x]

/-- **Definition 3 (`main.tex:182-185`)**: The Cauchy problem $\dot{u} = A u$ (with $A$ generating
the $C_0$-semigroup `S`) has the *L-shadowing property* if `S` has the L-shadowing property. -/
def CauchyHasLShadowing {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : StronglyContinuousSemigroup X) : Prop :=
  HasLShadowing (semigroupSemiflow S)

theorem cauchyHasLShadowing_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : StronglyContinuousSemigroup X) :
    CauchyHasLShadowing S = HasLShadowing (semigroupSemiflow S) := by
  rfl

@[simp, grind =]
theorem cauchyHasLShadowing_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : StronglyContinuousSemigroup X} :
    CauchyHasLShadowing S ↔ HasLShadowing (semigroupSemiflow S) := by
  rw [cauchyHasLShadowing_def]

/-- Companion to **Definition 3 (`main.tex:189`)**: The Cauchy problem $\dot{u} = A u$ (with $A$
generating the $C_0$-semigroup `S`) has the *shadowing property* if `S` has the shadowing
property. -/
def CauchyHasShadowing {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : StronglyContinuousSemigroup X) : Prop :=
  HasShadowing (semigroupSemiflow S)

theorem cauchyHasShadowing_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : StronglyContinuousSemigroup X) :
    CauchyHasShadowing S = HasShadowing (semigroupSemiflow S) := by
  rfl

@[simp, grind =]
theorem cauchyHasShadowing_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : StronglyContinuousSemigroup X} :
    CauchyHasShadowing S ↔ HasShadowing (semigroupSemiflow S) := by
  rw [cauchyHasShadowing_def]

/-- A bounded linear operator `B : X →L[ℂ] X` on a complex Banach space `X` is *hyperbolic* if its
spectrum `σ(B)` does not intersect the complex unit circle `S¹ = Metric.sphere 0 1`
(`main.tex:192`). -/
def IsHyperbolicOperator {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (B : X →L[ℂ] X) : Prop :=
  Disjoint (spectrum ℂ B) (Metric.sphere (0 : ℂ) 1)

theorem isHyperbolicOperator_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (B : X →L[ℂ] X) :
    IsHyperbolicOperator B = Disjoint (spectrum ℂ B) (Metric.sphere (0 : ℂ) 1) := by
  rfl

@[simp, grind =]
theorem isHyperbolicOperator_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {B : X →L[ℂ] X} :
    IsHyperbolicOperator B ↔ Disjoint (spectrum ℂ B) (Metric.sphere (0 : ℂ) 1) := by
  rw [isHyperbolicOperator_def]

/-- **Definition 4 (`main.tex:196-198`)**: A complex-linear $C_0$-semigroup `S` on a complex
Banach space `X` (and its associated Cauchy problem $\dot{u} = A u$) is *hyperbolic* if its
time-one operator `S(1) = S.complexLinearOperator hS 1` is a hyperbolic operator. -/
def IsHyperbolicSemigroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) : Prop :=
  IsHyperbolicOperator (S.complexLinearOperator hS 1)

theorem isHyperbolicSemigroup_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    IsHyperbolicSemigroup S hS = IsHyperbolicOperator (S.complexLinearOperator hS 1) := by
  rfl

@[simp, grind =]
theorem isHyperbolicSemigroup_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear} :
    IsHyperbolicSemigroup S hS ↔
      Disjoint (spectrum ℂ (S.complexLinearOperator hS 1)) (Metric.sphere (0 : ℂ) 1) := by
  rw [isHyperbolicSemigroup_def, isHyperbolicOperator_def]

/-- Bridge to Engel–Nagel Proposition V.1.15 (`main.tex:631-641`): a complex-linear $C_0$-semigroup
on a complex Banach space `X` is hyperbolic in the sense of Definition 4 if and only if it admits
an exponential dichotomy (`S.HasExponentialDichotomy hS`). -/
theorem isHyperbolicSemigroup_iff_hasExponentialDichotomy
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    IsHyperbolicSemigroup S hS ↔ S.HasExponentialDichotomy hS :=
  (isHyperbolicSemigroup_iff.trans
    (S.hasExponentialDichotomy_iff_disjoint_spectrum_unitCircle hS).symm)

/-! ### Section 1.4: Example 1 (The trivial semigroup does not have L-shadowing) -/

/-- Partial harmonic sums $H_n = \sum_{j=0}^{n-1} (j + 1)^{-1}$ used to construct diverging
pseudo orbits with step jumps $(i + 1)^{-1} \to 0$. -/
def harmonicPartialSum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹

theorem harmonicPartialSum_def (n : ℕ) :
    harmonicPartialSum n = ∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹ := by
  rfl

@[simp, grind =]
theorem harmonicPartialSum_zero : harmonicPartialSum 0 = 0 := by
  rw [harmonicPartialSum_def, Finset.range_zero, Finset.sum_empty]

@[simp, grind =]
theorem harmonicPartialSum_succ (n : ℕ) :
    harmonicPartialSum (n + 1) = harmonicPartialSum n + ((n : ℝ) + 1)⁻¹ := by
  rw [harmonicPartialSum_def, harmonicPartialSum_def, Finset.sum_range_succ]

theorem harmonicPartialSum_nonneg (n : ℕ) : 0 ≤ harmonicPartialSum n :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

theorem harmonicPartialSum_monotone : Monotone harmonicPartialSum := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    rw [harmonicPartialSum_succ]
    have hpos : 0 ≤ ((k : ℝ) + 1)⁻¹ := by positivity
    linarith

private theorem half_mul_le_harmonicPartialSum_two_pow (k : ℕ) :
    (k : ℝ) / 2 ≤ harmonicPartialSum (2 ^ k) := by
  induction k with
  | zero =>
    have hnn := harmonicPartialSum_nonneg 1
    norm_num at hnn ⊢
  | succ k ih =>
    have hsplit : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := Nat.two_pow_succ k
    rw [hsplit, harmonicPartialSum_def, Finset.sum_range_add, ← harmonicPartialSum_def]
    have htail : (1 : ℝ) / 2 ≤
        ∑ j ∈ Finset.range (2 ^ k), (((2 ^ k + j : ℕ) : ℝ) + 1)⁻¹ := by
      have hcard : (1 : ℝ) / 2 =
          ∑ _j ∈ Finset.range (2 ^ k), ((2 : ℝ) ^ (k + 1))⁻¹ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
          pow_succ]
        have hpos : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
        field_simp
      rw [hcard]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hle : ((2 ^ k + j : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by
        have hnat : 2 ^ k + j + 1 ≤ 2 ^ (k + 1) := by omega
        exact_mod_cast hnat
      exact inv_anti₀ (by positivity) hle
    have hcast : ((k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) / 2 + 1 / 2 := by
      push_cast
      ring
    rw [hcast]
    linarith

theorem exists_harmonicPartialSum_gt (M : ℝ) : ∃ n : ℕ, M < harmonicPartialSum n := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * M)
  refine ⟨2 ^ k, ?_⟩
  have hle := half_mul_le_harmonicPartialSum_two_pow k
  linarith

/-- **Example 1, Part 1 (`main.tex:171-172`)**: The trivial semigroup $T(t) = I$ on any nontrivial
normed space `X` does not have the L-shadowing property. -/
theorem not_cauchyHasLShadowing_id {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] : ¬ CauchyHasLShadowing (StronglyContinuousSemigroup.id X) := by
  intro hL
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : X)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let u : X := ‖v₀‖⁻¹ • v₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv₀_pos, inv_mul_cancel₀ hv₀_pos.ne']
  obtain ⟨δ, hδ, R, hR, htr⟩ := hL 1 zero_lt_one
  let c : ℝ := δ / 2
  have hc_pos : 0 < c := half_pos hδ
  have hc_lt : c < δ := half_lt_self hδ
  let x : ℕ → X := fun i ↦ (c * harmonicPartialSum i) • u
  let t : ℕ → ℝ := fun _ ↦ R
  have hId : ∀ (τ : ℝ) (z : X), semigroupSemiflow (StronglyContinuousSemigroup.id X) τ z = z := by
    intro τ z
    rw [semigroupSemiflow_apply, StronglyContinuousSemigroup.realOperator_def,
      StronglyContinuousSemigroup.id_apply, ContinuousLinearMap.id_apply]
  have hjump : ∀ i : ℕ,
      dist (semigroupSemiflow (StronglyContinuousSemigroup.id X) (t i) (x i)) (x (i + 1)) =
        c * ((i : ℝ) + 1)⁻¹ := by
    intro i
    rw [hId, dist_eq_norm]
    have hsub : x i - x (i + 1) = (-(c * ((i : ℝ) + 1)⁻¹)) • u := by
      dsimp only [x]
      rw [harmonicPartialSum_succ, ← sub_smul]
      congr 1
      ring
    rw [hsub, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_pos (mul_pos hc_pos (by positivity))]
  have hpo : IsPseudoOrbit (semigroupSemiflow (StronglyContinuousSemigroup.id X)) δ R x t := by
    intro i
    refine ⟨le_rfl, ?_⟩
    rw [hjump i]
    have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hinv_le : ((i : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    calc c * ((i : ℝ) + 1)⁻¹ ≤ c * 1 := mul_le_mul_of_nonneg_left hinv_le hc_pos.le
      _ = c := mul_one c
      _ < δ := hc_lt
  have hlim : Tendsto (fun i : ℕ ↦
      dist (semigroupSemiflow (StronglyContinuousSemigroup.id X) (t i) (x i)) (x (i + 1)))
      atTop (𝓝 0) := by
    simp_rw [hjump]
    have h0 : (0 : ℝ) = c * 0 := (mul_zero c).symm
    rw [h0]
    exact (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul c
  obtain ⟨y, h, -, hbound, -⟩ := htr x t hpo hlim
  obtain ⟨n, hn⟩ := exists_harmonicPartialSum_gt ((‖y‖ + 1) / c)
  have hτ_nn : 0 ≤ accumTime t n := accumTime_nonneg hR.le (fun _ ↦ le_rfl) n
  have hbn := hbound (accumTime t n) hτ_nn
  rw [hId, pseudoTrajectory_accumTime (fun z ↦ hId 0 z) x hR (fun _ ↦ le_rfl) n,
    dist_eq_norm] at hbn
  have hnorm_xn : ‖x n‖ = c * harmonicPartialSum n := by
    dsimp only [x]
    rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hc_pos.le (harmonicPartialSum_nonneg n))]
  have htri : ‖x n‖ - ‖y‖ ≤ ‖y - x n‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le (x n) y
  have hgt : ‖y‖ + 1 < c * harmonicPartialSum n := by
    have hmul := (div_lt_iff₀ hc_pos).mp hn
    linarith [mul_comm (harmonicPartialSum n) c]
  linarith

/-- The trivial semigroup $T(t) = I$ on any nontrivial normed space `X` also fails to have the
shadowing property (`main.tex:171-172`, Remark 1). -/
theorem not_cauchyHasShadowing_id {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] : ¬ CauchyHasShadowing (StronglyContinuousSemigroup.id X) := by
  intro hS
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : X)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let u : X := ‖v₀‖⁻¹ • v₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv₀_pos, inv_mul_cancel₀ hv₀_pos.ne']
  obtain ⟨δ, hδ, R, hR, htr⟩ := hS 1 zero_lt_one
  let c : ℝ := δ / 2
  have hc_pos : 0 < c := half_pos hδ
  have hc_lt : c < δ := half_lt_self hδ
  let x' : ℕ → X := fun i ↦ (c * harmonicPartialSum i) • u
  let t' : ℕ → ℝ := fun _ ↦ R
  have hId : ∀ (τ : ℝ) (z : X), semigroupSemiflow (StronglyContinuousSemigroup.id X) τ z = z := by
    intro τ z
    rw [semigroupSemiflow_apply, StronglyContinuousSemigroup.realOperator_def,
      StronglyContinuousSemigroup.id_apply, ContinuousLinearMap.id_apply]
  have hpo' : IsPseudoOrbit (semigroupSemiflow (StronglyContinuousSemigroup.id X)) δ R x' t' := by
    intro i
    refine ⟨le_rfl, ?_⟩
    rw [hId, dist_eq_norm]
    have hsub : x' i - x' (i + 1) = (-(c * ((i : ℝ) + 1)⁻¹)) • u := by
      dsimp only [x']
      rw [harmonicPartialSum_succ, ← sub_smul]
      congr 1
      ring
    rw [hsub, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_pos (mul_pos hc_pos (by positivity))]
    have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hinv_le : ((i : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    calc c * ((i : ℝ) + 1)⁻¹ ≤ c * 1 := mul_le_mul_of_nonneg_left hinv_le hc_pos.le
      _ < δ := by linarith
  obtain ⟨y', h', -, hbound'⟩ := htr x' t' hpo'
  obtain ⟨n, hn⟩ := exists_harmonicPartialSum_gt ((‖y'‖ + 1) / c)
  have hτ_nn : 0 ≤ accumTime t' n := accumTime_nonneg hR.le (fun _ ↦ le_rfl) n
  have hbn := hbound' (accumTime t' n) hτ_nn
  rw [hId, pseudoTrajectory_accumTime (fun z ↦ hId 0 z) x' hR (fun _ ↦ le_rfl) n,
    dist_eq_norm] at hbn
  have hnorm_xn : ‖x' n‖ = c * harmonicPartialSum n := by
    dsimp only [x']
    rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hc_pos.le (harmonicPartialSum_nonneg n))]
  have htri : ‖x' n‖ - ‖y'‖ ≤ ‖y' - x' n‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le (x' n) y'
  have hgt : ‖y'‖ + 1 < c * harmonicPartialSum n := by
    have hmul := (div_lt_iff₀ hc_pos).mp hn
    linarith [mul_comm (harmonicPartialSum n) c]
  linarith

end Papers.arxiv_2406_03951

end
