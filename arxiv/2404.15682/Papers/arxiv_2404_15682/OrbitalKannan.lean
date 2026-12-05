module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Maria Pacurar, Ovidiu Popescu,
   "Fixed points for three point generalized orbital triangular contractions", arXiv:2404.15682,
   https://arxiv.org/abs/2404.15682. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_15682.Preliminaries

import PaperLib.Topology.FixedPoint.Maia
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Generalized Orbital Triangular Kannan Contractions

Formalization of Section 4 (*Generalized orbital triangular Kannan contractions*) of Păcurar and
Popescu, *Fixed points for three point generalized orbital triangular contractions*
(`arXiv:2404.15682`).

## Main declarations

- `Papers.arxiv_2404_15682.IsGenOrbitalKannanWith`,
  `Papers.arxiv_2404_15682.IsGenOrbitalKannan`: generalized orbital triangular Kannan
  contraction predicates on pseudometric spaces.
- `Papers.arxiv_2404_15682.isKannanContraction_isGenOrbitalKannanWith`,
  `Papers.arxiv_2404_15682.isKannanContraction_isGenOrbitalKannan`: every Kannan contraction
  with parameter $C < 1 / 3$ is a generalized orbital triangular Kannan contraction with constant
  $2 C$.
- `Papers.arxiv_2404_15682.IsGenOrbitalKannanWith.exists_isFixedPt_tendsto_iterate`,
  `Papers.arxiv_2404_15682.IsGenOrbitalKannanWith.exists_isFixedPt`,
  `Papers.arxiv_2404_15682.IsGenOrbitalKannan.exists_isFixedPt_tendsto_iterate`,
  `Papers.arxiv_2404_15682.IsGenOrbitalKannan.exists_isFixedPt`: Picard orbit convergence and
  fixed-point existence on complete metric spaces without periodic points of prime period $2$.
- `Papers.arxiv_2404_15682.FourPointKannanSpace`,
  `Papers.arxiv_2404_15682.fourPointKannanMap`: four-point complete metric space and separating
  self-map admitting three fixed points that is a generalized orbital triangular Kannan contraction
  without prime period-$2$ points, yet is neither a Kannan contraction, nor a generalized Kannan
  mapping, nor a Banach contraction.

## Source correspondence

- Source preprint: `arXiv:2404.15682`, Section 4 (Generalized orbital triangular Kannan
  contractions).
- Definition 4.1: `IsGenOrbitalKannanWith`,
  `isGenOrbitalKannanWith_iff`, `IsGenOrbitalKannan`, `isGenOrbitalKannan_iff`.
- Remark 4.1: `isKannanContraction_isGenOrbitalKannanWith`,
  `isKannanContraction_isGenOrbitalKannan`.
- Theorem 4.1:
  `IsGenOrbitalKannanWith.exists_isFixedPt_tendsto_iterate`,
  `IsGenOrbitalKannanWith.exists_isFixedPt`,
  `IsGenOrbitalKannan.exists_isFixedPt_tendsto_iterate`, `IsGenOrbitalKannan.exists_isFixedPt`.
- Example 4.1: `FourPointKannanSpace`, `fourPointKannanMap`,
  `not_isKannanContraction_fourPointKannanMap`, `fourPointKannanMap_trianglePerimeter_ABD`,
  `not_isGeneralizedKannan_fourPointKannanMap`, `isGenOrbitalKannanWith_fourPointKannanMap`,
  `isGenOrbitalKannan_fourPointKannanMap`, `minimalPeriod_ne_two_fourPointKannanMap`,
  `not_isBanachContraction_fourPointKannanMap`, `fixedPoints_fourPointKannanMap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_15682

open Filter Function
open scoped Topology

section GenOrbitalKannan

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *generalized orbital triangular
Kannan contraction* with constant $\beta \in [0, 2/3)$ if
$$d(Tx, T^2 x) + d(T^2 x, Ty) + d(Ty, Tx) \le
  \beta \bigl(d(x, Tx) + d(y, Ty) + d(Tx, T^2 x)\bigr)$$
for all $x, y \in X$ such that $x, y, Tx$ are pairwise distinct. -/
def IsGenOrbitalKannanWith {X : Type*} [PseudoMetricSpace X] (β : ℝ) (T : X → X) : Prop :=
  0 ≤ β ∧ β < 2 / 3 ∧
    ∀ ⦃x y : X⦄, x ≠ y → y ≠ T x → x ≠ T x →
      dist (T x) (T^[2] x) + dist (T^[2] x) (T y) + dist (T y) (T x) ≤
        β * (dist x (T x) + dist y (T y) + dist (T x) (T^[2] x))

/-- Unfolding characterization of `IsGenOrbitalKannanWith β T`. -/
@[grind =]
lemma isGenOrbitalKannanWith_iff {X : Type*} [PseudoMetricSpace X] {β : ℝ} {T : X → X} :
    IsGenOrbitalKannanWith β T ↔
      0 ≤ β ∧ β < 2 / 3 ∧
        ∀ ⦃x y : X⦄, x ≠ y → y ≠ T x → x ≠ T x →
          dist (T x) (T^[2] x) + dist (T^[2] x) (T y) + dist (T y) (T x) ≤
            β * (dist x (T x) + dist y (T y) + dist (T x) (T^[2] x)) :=
  Iff.rfl

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *generalized orbital triangular
Kannan contraction* if it satisfies `IsGenOrbitalKannanWith β T` for some
$\beta \in [0, 2/3)$. -/
def IsGenOrbitalKannan {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ β : ℝ, IsGenOrbitalKannanWith β T

/-- Unfolding characterization of `IsGenOrbitalKannan T`. -/
@[grind =]
lemma isGenOrbitalKannan_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsGenOrbitalKannan T ↔ ∃ β : ℝ, IsGenOrbitalKannanWith β T :=
  Iff.rfl

/-- Every Kannan contraction with parameter $C < 1 / 3$ is a generalized orbital triangular Kannan
contraction with constant $2 C$. -/
theorem isKannanContraction_isGenOrbitalKannanWith {X : Type*} [PseudoMetricSpace X]
    {C : ℝ} {T : X → X} (hT : IsKannanContraction C T) (hC : C < 1 / 3) :
    IsGenOrbitalKannanWith (2 * C) T := by
  rw [isKannanContraction_iff] at hT
  obtain ⟨hC₀, _, hdist⟩ := hT
  rw [isGenOrbitalKannanWith_iff]
  refine ⟨by linarith, by linarith, fun x y _ _ _ ↦ ?_⟩
  have h1 : dist (T x) (T^[2] x) ≤ C * (dist x (T x) + dist (T x) (T^[2] x)) := by
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using hdist x (T x)
  have h2 : dist (T^[2] x) (T y) ≤ C * (dist (T x) (T^[2] x) + dist y (T y)) := by
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using hdist (T x) y
  have h3 : dist (T y) (T x) ≤ C * (dist y (T y) + dist x (T x)) := hdist y x
  have hsum :
      C * (dist x (T x) + dist (T x) (T^[2] x)) +
        C * (dist (T x) (T^[2] x) + dist y (T y)) +
        C * (dist y (T y) + dist x (T x)) =
      2 * C * (dist x (T x) + dist y (T y) + dist (T x) (T^[2] x)) := by
    ring
  linarith

/-- Every Kannan contraction with parameter $C < 1 / 3$ is a generalized orbital triangular Kannan
contraction. -/
theorem isKannanContraction_isGenOrbitalKannan {X : Type*} [PseudoMetricSpace X]
    {C : ℝ} {T : X → X} (hT : IsKannanContraction C T) (hC : C < 1 / 3) :
    IsGenOrbitalKannan T :=
  isGenOrbitalKannan_iff.mpr ⟨2 * C, isKannanContraction_isGenOrbitalKannanWith hT hC⟩

namespace IsGenOrbitalKannanWith

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {β : ℝ} {T : X → X}

/-- Nonnegativity of the contraction parameter $\beta \ge 0$. -/
theorem beta_nonneg (hT : IsGenOrbitalKannanWith β T) : 0 ≤ β :=
  (isGenOrbitalKannanWith_iff.mp hT).1

/-- Strict upper bound on the contraction parameter $\beta < 2 / 3$. -/
theorem beta_lt (hT : IsGenOrbitalKannanWith β T) : β < 2 / 3 :=
  (isGenOrbitalKannanWith_iff.mp hT).2.1

/-- The generalized orbital triangular Kannan contraction inequality on pairwise distinct triples
$(x, y, Tx)$. -/
theorem bound (hT : IsGenOrbitalKannanWith β T) {x y : X}
    (hxy : x ≠ y) (hyTx : y ≠ T x) (hxTx : x ≠ T x) :
    dist (T x) (T^[2] x) + dist (T^[2] x) (T y) + dist (T y) (T x) ≤
      β * (dist x (T x) + dist y (T y) + dist (T x) (T^[2] x)) :=
  (isGenOrbitalKannanWith_iff.mp hT).2.2 hxy hyTx hxTx

/-- Forget the explicit constant $\beta$ to obtain `IsGenOrbitalKannan T`. -/
theorem isGenOrbitalKannan (hT : IsGenOrbitalKannanWith β T) : IsGenOrbitalKannan T :=
  isGenOrbitalKannan_iff.mpr ⟨β, hT⟩

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X] {β : ℝ} {T : X → X}

/-- One-step geometric decay $d(T^{[n+1]} x_0, T^{[n+2]} x_0) \le \frac{\beta}{2 - 2\beta}
d(T^{[n]} x_0, T^{[n+1]} x_0)$ along a fixed-point-free Picard orbit when $T$ has no periodic
points of minimal period $2$. -/
theorem step_dist_le_of_not_isFixedPt (hT : IsGenOrbitalKannanWith β T) {x₀ : X}
    (hfix : ∀ n : ℕ, ¬ IsFixedPt T (T^[n] x₀))
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) (n : ℕ) :
    dist (T^[n + 1] x₀) (T^[n + 2] x₀) ≤
      (β / (2 - 2 * β)) * dist (T^[n] x₀) (T^[n + 1] x₀) := by
  have hxy : T^[n] x₀ ≠ T^[n + 2] x₀ :=
    iterate_ne_iterate_add_two_of_not_isFixedPt_of_minimalPeriod_ne_two (hfix n) (hper (T^[n] x₀))
  have hyTx : T^[n + 2] x₀ ≠ T (T^[n] x₀) := by
    simpa only [Function.iterate_succ_apply'] using
      (iterate_ne_iterate_succ_of_not_isFixedPt (hfix (n + 1))).symm
  have hxTx : T^[n] x₀ ≠ T (T^[n] x₀) := by
    simpa only [Function.iterate_succ_apply'] using
      iterate_ne_iterate_succ_of_not_isFixedPt (hfix n)
  have hbound := hT.bound hxy hyTx hxTx
  have hiter1 : T (T^[n] x₀) = T^[n + 1] x₀ := (Function.iterate_succ_apply' T n x₀).symm
  have hiter2 : T^[2] (T^[n] x₀) = T^[n + 2] x₀ := by
    simpa only [Nat.add_comm 2 n] using (Function.iterate_add_apply T 2 n x₀).symm
  have hiter3 : T (T^[n + 2] x₀) = T^[n + 3] x₀ :=
    (Function.iterate_succ_apply' T (n + 2) x₀).symm
  rw [hiter1, hiter2, hiter3, mul_add, mul_add] at hbound
  set d₀ := dist (T^[n] x₀) (T^[n + 1] x₀)
  set d₁ := dist (T^[n + 1] x₀) (T^[n + 2] x₀)
  set d₂ := dist (T^[n + 2] x₀) (T^[n + 3] x₀)
  set d₁₃ := dist (T^[n + 3] x₀) (T^[n + 1] x₀)
  have htri1 : d₁ ≤ d₂ + d₁₃ := by
    calc d₁ = dist (T^[n + 1] x₀) (T^[n + 2] x₀) := rfl
      _ ≤ dist (T^[n + 1] x₀) (T^[n + 3] x₀) + dist (T^[n + 3] x₀) (T^[n + 2] x₀) :=
          dist_triangle _ _ _
      _ = d₂ + d₁₃ := by
          rw [dist_comm (T^[n + 1] x₀) (T^[n + 3] x₀),
            dist_comm (T^[n + 3] x₀) (T^[n + 2] x₀), add_comm]
  have htri2 : d₂ ≤ d₁ + d₁₃ := by
    calc d₂ = dist (T^[n + 2] x₀) (T^[n + 3] x₀) := rfl
      _ ≤ dist (T^[n + 2] x₀) (T^[n + 1] x₀) + dist (T^[n + 1] x₀) (T^[n + 3] x₀) :=
          dist_triangle _ _ _
      _ = d₁ + d₁₃ := by
          rw [dist_comm (T^[n + 2] x₀) (T^[n + 1] x₀),
            dist_comm (T^[n + 1] x₀) (T^[n + 3] x₀)]
  have hpos : 0 < 2 - 2 * β := by linarith [hT.beta_lt]
  have hmain : (2 - 2 * β) * d₁ ≤ β * d₀ := by
    by_cases hle : d₂ ≤ d₁
    · have hmul : β * d₂ ≤ β * d₁ := mul_le_mul_of_nonneg_left hle hT.beta_nonneg
      calc (2 - 2 * β) * d₁ = 2 * d₁ - 2 * (β * d₁) := by ring
        _ ≤ β * d₀ := by linarith
    · have hsub : 0 ≤ 2 - β := by linarith [hT.beta_lt]
      have hmul : (2 - β) * d₁ ≤ (2 - β) * d₂ :=
        mul_le_mul_of_nonneg_left (le_of_not_ge hle) hsub
      rw [sub_mul, sub_mul] at hmul
      calc (2 - 2 * β) * d₁ = 2 * d₁ - 2 * (β * d₁) := by ring
        _ ≤ β * d₀ := by linarith
  rw [show β / (2 - 2 * β) * d₀ = (β * d₀) / (2 - 2 * β) by ring, le_div_iff₀ hpos, mul_comm]
  exact hmain

/-- A fixed-point-free Picard orbit of a generalized orbital triangular Kannan contraction without
periodic points of minimal period $2$ is a Cauchy sequence. -/
theorem cauchySeq_iterate_of_not_isFixedPt (hT : IsGenOrbitalKannanWith β T) {x₀ : X}
    (hfix : ∀ n : ℕ, ¬ IsFixedPt T (T^[n] x₀))
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    CauchySeq (fun n ↦ T^[n] x₀) := by
  have hpos : 0 < 2 - 2 * β := by linarith [hT.beta_lt]
  have hr₀ : 0 ≤ β / (2 - 2 * β) := div_nonneg hT.beta_nonneg hpos.le
  have hr₁ : β / (2 - 2 * β) < 1 := (div_lt_one hpos).mpr (by linarith [hT.beta_lt])
  exact cauchySeq_of_step_decay hr₀ hr₁ (fun _ ↦ le_rfl)
    (hT.step_dist_le_of_not_isFixedPt hfix hper)

/-- A fixed-point-free Picard orbit of a generalized orbital triangular Kannan contraction without
periodic points of minimal period $2$ is injective. -/
theorem injective_iterate_of_not_isFixedPt (hT : IsGenOrbitalKannanWith β T) {x₀ : X}
    (hfix : ∀ n : ℕ, ¬ IsFixedPt T (T^[n] x₀))
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    Function.Injective (fun n ↦ T^[n] x₀) := by
  have hpos : 0 < 2 - 2 * β := by linarith [hT.beta_lt]
  have hr₁ : β / (2 - 2 * β) < 1 := (div_lt_one hpos).mpr (by linarith [hT.beta_lt])
  exact injective_iterate_of_step_dist_le hr₁ hfix (hT.step_dist_le_of_not_isFixedPt hfix hper)

/-- On a complete metric space, if a generalized orbital triangular Kannan contraction $T$ has no
periodic points of minimal period $2$, then every Picard orbit $(T^{[n]}(x_0))_{n \ge 0}$
converges to a fixed point of $T$. -/
theorem exists_isFixedPt_tendsto_iterate [CompleteSpace X]
    (hT : IsGenOrbitalKannanWith β T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) (x₀ : X) :
    ∃ p : X, IsFixedPt T p ∧ Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) := by
  by_cases hfix : ∃ n : ℕ, IsFixedPt T (T^[n] x₀)
  · obtain ⟨n, hn⟩ := hfix
    refine ⟨T^[n] x₀, hn, tendsto_atTop_of_eventually_const (i₀ := n) fun m hm ↦ ?_⟩
    have hmn : m = (m - n) + n := (Nat.sub_add_cancel hm).symm
    rw [hmn, Function.iterate_add_apply, hn.iterate]
  · push Not at hfix
    obtain ⟨p, hp⟩ :=
      cauchySeq_tendsto_of_complete (hT.cauchySeq_iterate_of_not_isFixedPt hfix hper)
    refine ⟨p, ?_, hp⟩
    have hinj := hT.injective_iterate_of_not_isFixedPt hfix hper
    have hev : ∀ᶠ n in atTop,
        dist (T^[n + 1] x₀) (T^[n + 2] x₀) + dist (T^[n + 2] x₀) (T p) +
          dist (T p) (T^[n + 1] x₀) ≤
        β * (dist (T^[n] x₀) (T^[n + 1] x₀) + dist p (T p) +
          dist (T^[n + 1] x₀) (T^[n + 2] x₀)) := by
      refine (eventually_iterate_ne_and_ne_apply (p := p) hinj).mono fun n ⟨h1, h2, h3⟩ ↦ ?_
      have hiter1 : T (T^[n] x₀) = T^[n + 1] x₀ := (Function.iterate_succ_apply' T n x₀).symm
      have hiter2 : T^[2] (T^[n] x₀) = T^[n + 2] x₀ := by
        simpa only [Nat.add_comm 2 n] using (Function.iterate_add_apply T 2 n x₀).symm
      simpa only [hiter1, hiter2] using hT.bound h1 h2 h3
    have hp1 : Tendsto (fun n ↦ T^[n + 1] x₀) atTop (𝓝 p) :=
      (tendsto_add_atTop_iff_nat 1).mpr hp
    have hp2 : Tendsto (fun n ↦ T^[n + 2] x₀) atTop (𝓝 p) :=
      (tendsto_add_atTop_iff_nat 2).mpr hp
    have hd01 : Tendsto (fun n ↦ dist (T^[n] x₀) (T^[n + 1] x₀)) atTop (𝓝 (dist p p)) :=
      hp.dist hp1
    have hd12 : Tendsto (fun n ↦ dist (T^[n + 1] x₀) (T^[n + 2] x₀)) atTop (𝓝 (dist p p)) :=
      hp1.dist hp2
    have hd2p : Tendsto (fun n ↦ dist (T^[n + 2] x₀) (T p)) atTop (𝓝 (dist p (T p))) :=
      hp2.dist tendsto_const_nhds
    have hdp1 : Tendsto (fun n ↦ dist (T p) (T^[n + 1] x₀)) atTop (𝓝 (dist (T p) p)) :=
      tendsto_const_nhds.dist hp1
    have hlhs := (hd12.add hd2p).add hdp1
    have hrhs := ((hd01.add (tendsto_const_nhds (x := dist p (T p)))).add hd12).const_mul β
    have hlim := le_of_tendsto_of_tendsto hlhs hrhs hev
    simp only [dist_self, zero_add, add_zero, dist_comm (T p) p] at hlim
    have hmul : β * dist p (T p) ≤ (2 / 3) * dist p (T p) :=
      mul_le_mul_of_nonneg_right hT.beta_lt.le dist_nonneg
    have hdist0 : dist p (T p) = 0 := le_antisymm (by linarith) dist_nonneg
    exact (dist_eq_zero.mp hdist0).symm

/-- Every generalized orbital triangular Kannan contraction on a nonempty complete metric space
without periodic points of minimal period $2$ admits a fixed point. -/
theorem exists_isFixedPt [CompleteSpace X] [Nonempty X]
    (hT : IsGenOrbitalKannanWith β T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    ∃ p : X, IsFixedPt T p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp, _⟩ := hT.exists_isFixedPt_tendsto_iterate hper x₀
  exact ⟨p, hp⟩

end Metric

end IsGenOrbitalKannanWith

namespace IsGenOrbitalKannan

section Metric

variable {X : Type*} [MetricSpace X] {T : X → X}

/-- On a complete metric space, if a generalized orbital triangular Kannan contraction $T$ has no
periodic points of minimal period $2$, then every Picard orbit $(T^{[n]}(x_0))_{n \ge 0}$
converges to a fixed point of $T$. -/
theorem exists_isFixedPt_tendsto_iterate [CompleteSpace X]
    (hT : IsGenOrbitalKannan T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) (x₀ : X) :
    ∃ p : X, IsFixedPt T p ∧ Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) := by
  rw [isGenOrbitalKannan_iff] at hT
  obtain ⟨_, hβ⟩ := hT
  exact hβ.exists_isFixedPt_tendsto_iterate hper x₀

/-- Every generalized orbital triangular Kannan contraction on a nonempty complete metric space
without periodic points of minimal period $2$ admits a fixed point. -/
theorem exists_isFixedPt [CompleteSpace X] [Nonempty X]
    (hT : IsGenOrbitalKannan T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    ∃ p : X, IsFixedPt T p := by
  rw [isGenOrbitalKannan_iff] at hT
  obtain ⟨_, hβ⟩ := hT
  exact hβ.exists_isFixedPt hper

end Metric

end IsGenOrbitalKannan

end GenOrbitalKannan

section FourPointWitness

/-- Four-element metric space $\{A, B, C, D\}$ with $d(A, B) = d(A, C) = d(A, D) = 4$,
$d(B, C) = d(C, D) = 1$, and $d(B, D) = 2$. -/
inductive FourPointKannanSpace : Type
  /-- First vertex $A$. -/
  | A
  /-- Second vertex $B$. -/
  | B
  /-- Third vertex $C$. -/
  | C
  /-- Fourth vertex $D$. -/
  | D
  deriving DecidableEq

/-- Explicit metric distance function on `FourPointKannanSpace`. -/
def fourPointKannanDist : FourPointKannanSpace → FourPointKannanSpace → ℝ
  | .A, .A => 0
  | .A, .B => 4
  | .A, .C => 4
  | .A, .D => 4
  | .B, .A => 4
  | .B, .B => 0
  | .B, .C => 1
  | .B, .D => 2
  | .C, .A => 4
  | .C, .B => 1
  | .C, .C => 0
  | .C, .D => 1
  | .D, .A => 4
  | .D, .B => 2
  | .D, .C => 1
  | .D, .D => 0

namespace FourPointKannanSpace

/-- `FourPointKannanSpace` is nonempty. -/
instance : Nonempty FourPointKannanSpace := ⟨.A⟩

/-- `FourPointKannanSpace` is nontrivial ($A \ne B$). -/
instance : Nontrivial FourPointKannanSpace := ⟨.A, .B, by decide⟩

/-- Metric space structure on `FourPointKannanSpace`. -/
instance : MetricSpace FourPointKannanSpace where
  dist := fourPointKannanDist
  dist_self x := by cases x <;> rfl
  dist_comm x y := by cases x <;> cases y <;> rfl
  dist_triangle x y z := by cases x <;> cases y <;> cases z <;> norm_num [fourPointKannanDist]
  eq_of_dist_eq_zero {x y} h := by
    cases x <;> cases y <;> simp_all [fourPointKannanDist]

/-- Distance evaluation formula on `FourPointKannanSpace`. -/
@[simp, grind =]
lemma dist_eq (x y : FourPointKannanSpace) : dist x y = fourPointKannanDist x y :=
  rfl

/-- `FourPointKannanSpace` is complete (every Cauchy sequence is eventually constant). -/
instance : CompleteSpace FourPointKannanSpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (1 / 2) (by norm_num)
  refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_⟩
  have hlt := hN n hn N le_rfl
  rw [FourPointKannanSpace.dist_eq] at hlt
  cases h1 : u n <;> cases h2 : u N <;> rw [h1, h2] at hlt
  all_goals norm_num [fourPointKannanDist] at hlt

end FourPointKannanSpace

/-- Separating self-mapping on `FourPointKannanSpace`: $A \mapsto C$, $B \mapsto B$, $C \mapsto C$,
$D \mapsto D$. -/
def fourPointKannanMap : FourPointKannanSpace → FourPointKannanSpace
  | .A => .C
  | .B => .B
  | .C => .C
  | .D => .D

/-- Explicit unfolding formula for `fourPointKannanMap`. -/
lemma fourPointKannanMap_def :
    fourPointKannanMap = fun x ↦ match x with
      | .A => .C
      | .B => .B
      | .C => .C
      | .D => .D :=
  rfl

/-- Value of `fourPointKannanMap` at `A`. -/
@[simp, grind =]
lemma fourPointKannanMap_A : fourPointKannanMap .A = .C := rfl

/-- Value of `fourPointKannanMap` at `B`. -/
@[simp, grind =]
lemma fourPointKannanMap_B : fourPointKannanMap .B = .B := rfl

/-- Value of `fourPointKannanMap` at `C`. -/
@[simp, grind =]
lemma fourPointKannanMap_C : fourPointKannanMap .C = .C := rfl

/-- Value of `fourPointKannanMap` at `D`. -/
@[simp, grind =]
lemma fourPointKannanMap_D : fourPointKannanMap .D = .D := rfl

/-- `fourPointKannanMap` is not a Kannan contraction for any constant $C$. -/
theorem not_isKannanContraction_fourPointKannanMap (C : ℝ) :
    ¬ IsKannanContraction C fourPointKannanMap := by
  rw [isKannanContraction_iff]
  rintro ⟨_, _, hdist⟩
  have hBD := hdist .B .D
  simp only [fourPointKannanMap_B, fourPointKannanMap_D, FourPointKannanSpace.dist_eq] at hBD
  norm_num [fourPointKannanDist] at hBD

/-- Triangle perimeter identities on the triple $(A, B, D)$ for `fourPointKannanMap`:
$d(TA, TB) + d(TB, TD) + d(TD, TA) = 4$ and $d(A, TA) + d(B, TB) + d(D, TD) = 4$. -/
theorem fourPointKannanMap_trianglePerimeter_ABD :
    dist (fourPointKannanMap .A) (fourPointKannanMap .B) +
        dist (fourPointKannanMap .B) (fourPointKannanMap .D) +
        dist (fourPointKannanMap .D) (fourPointKannanMap .A) = 4 ∧
      dist .A (fourPointKannanMap .A) + dist .B (fourPointKannanMap .B) +
        dist .D (fourPointKannanMap .D) = 4 := by
  simp only [fourPointKannanMap_A, fourPointKannanMap_B, fourPointKannanMap_D,
    FourPointKannanSpace.dist_eq]
  norm_num [fourPointKannanDist]

/-- `fourPointKannanMap` is not a generalized Kannan mapping. -/
theorem not_isGeneralizedKannan_fourPointKannanMap :
    ¬ IsGeneralizedKannan fourPointKannanMap := by
  rw [isGeneralizedKannan_iff]
  rintro ⟨C, hC⟩
  rw [isGeneralizedKannanWith_iff] at hC
  obtain ⟨_, hC_lt, hbound⟩ := hC
  have hABD := hbound (x := .A) (y := .B) (z := .D) (by decide) (by decide) (by decide)
  have heq := fourPointKannanMap_trianglePerimeter_ABD
  rw [heq.1, heq.2] at hABD
  linarith

/-- `fourPointKannanMap` is a generalized orbital triangular Kannan contraction with constant
$\beta = 1 / 2$. -/
theorem isGenOrbitalKannanWith_fourPointKannanMap :
    IsGenOrbitalKannanWith (1 / 2) fourPointKannanMap := by
  rw [isGenOrbitalKannanWith_iff]
  refine ⟨by norm_num, by norm_num, fun x y hxy hyTx hxTx ↦ ?_⟩
  cases x <;> cases y <;>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      fourPointKannanMap_A, fourPointKannanMap_B, fourPointKannanMap_C, fourPointKannanMap_D,
      FourPointKannanSpace.dist_eq] at hxy hyTx hxTx ⊢ <;>
    first
    | exact absurd rfl hxy
    | exact absurd rfl hyTx
    | exact absurd rfl hxTx
    | norm_num [fourPointKannanDist]

/-- `fourPointKannanMap` is a generalized orbital triangular Kannan contraction. -/
theorem isGenOrbitalKannan_fourPointKannanMap :
    IsGenOrbitalKannan fourPointKannanMap :=
  isGenOrbitalKannan_iff.mpr ⟨1 / 2, isGenOrbitalKannanWith_fourPointKannanMap⟩

/-- `fourPointKannanMap` has no periodic points of prime period $2$. -/
theorem minimalPeriod_ne_two_fourPointKannanMap (z : FourPointKannanSpace) :
    Function.minimalPeriod fourPointKannanMap z ≠ 2 := by
  rw [Function.minimalPeriod_ne_two_iff]
  cases z <;> simp

/-- `fourPointKannanMap` is not a Banach contraction. -/
theorem not_isBanachContraction_fourPointKannanMap :
    ¬ IsBanachContraction fourPointKannanMap := by
  rw [isBanachContraction_iff]
  rintro ⟨C, hC⟩
  rw [isBanachContractionWith_iff] at hC
  obtain ⟨_, hC₁, hdist⟩ := hC
  have hBD := hdist .B .D
  simp only [fourPointKannanMap_B, fourPointKannanMap_D, FourPointKannanSpace.dist_eq] at hBD
  norm_num [fourPointKannanDist] at hBD
  linarith

/-- The fixed-point set of `fourPointKannanMap` is $\{B, C, D\}$. -/
theorem fixedPoints_fourPointKannanMap :
    Function.fixedPoints fourPointKannanMap = {.B, .C, .D} := by
  ext x
  cases x <;> simp [Function.IsFixedPt]

end FourPointWitness

end Papers.arxiv_2404_15682
