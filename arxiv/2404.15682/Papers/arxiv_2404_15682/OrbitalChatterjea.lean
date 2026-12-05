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
# Generalized Orbital Triangular Chatterjea Contractions

Formalization of generalized orbital triangular Chatterjea contractions on pseudometric and
complete metric spaces, their relationship to classical Chatterjea contractions, Picard orbit
convergence and unique fixed-point theorem in the absence of periodic points of prime period $2$,
and the separating four-point metric example.

## Main declarations

- `Papers.arxiv_2404_15682.IsGenOrbitalChatterjeaWith`,
  `Papers.arxiv_2404_15682.IsGenOrbitalChatterjea`: generalized orbital triangular Chatterjea
  contraction predicates and unfolding characterizations.
- `Papers.arxiv_2404_15682.isChatterjeaContraction_isGenOrbitalChatterjeaWith`,
  `Papers.arxiv_2404_15682.isChatterjeaContraction_isGenOrbitalChatterjea`: inclusion of
  Chatterjea contractions into generalized orbital triangular Chatterjea contractions.
- `Papers.arxiv_2404_15682.IsGenOrbitalChatterjeaWith.existsUnique_fixedPt`,
  `Papers.arxiv_2404_15682.IsGenOrbitalChatterjeaWith.fixedPoint`,
  `Papers.arxiv_2404_15682.IsGenOrbitalChatterjeaWith.tendsto_iterate`,
  `Papers.arxiv_2404_15682.IsGenOrbitalChatterjea.existsUnique_fixedPt`,
  `Papers.arxiv_2404_15682.IsGenOrbitalChatterjea.fixedPoint`,
  `Papers.arxiv_2404_15682.IsGenOrbitalChatterjea.tendsto_iterate`: fixed-point existence,
  uniqueness, and Picard orbit convergence without periodic points of prime period $2$.
- `Papers.arxiv_2404_15682.FourPointChatterjeaSpace`,
  `Papers.arxiv_2404_15682.fourPointChatterjeaMap`: four-point metric space and separating
  generalized orbital triangular Chatterjea contraction that is not a Chatterjea contraction.

## Source correspondence

- Source preprint: `arXiv:2404.15682`, Section 5 (Generalized orbital triangular Chatterjea
  contractions).
- Definition 5.1: `IsGenOrbitalChatterjeaWith`,
  `isGenOrbitalChatterjeaWith_iff`, `IsGenOrbitalChatterjea`, `isGenOrbitalChatterjea_iff`.
- Remark 5.1: `isChatterjeaContraction_isGenOrbitalChatterjeaWith`,
  `isChatterjeaContraction_isGenOrbitalChatterjea`.
- Theorem 5.1: `IsGenOrbitalChatterjeaWith.eq_of_isFixedPt`,
  `IsGenOrbitalChatterjeaWith.tendsto_iterate_fixedPt`,
  `IsGenOrbitalChatterjeaWith.existsUnique_fixedPt`,
  `IsGenOrbitalChatterjeaWith.fixedPoint`, `IsGenOrbitalChatterjeaWith.fixedPoint_def`,
  `IsGenOrbitalChatterjeaWith.isFixedPt_fixedPoint`,
  `IsGenOrbitalChatterjeaWith.eq_fixedPoint_of_isFixedPt`,
  `IsGenOrbitalChatterjeaWith.tendsto_iterate`, and the corresponding declarations on
  `IsGenOrbitalChatterjea`.
- Example 5.1: `FourPointChatterjeaSpace`, `fourPointChatterjeaMap`,
  `fixedPoints_fourPointChatterjeaMap`, `minimalPeriod_ne_two_fourPointChatterjeaMap`,
  `not_isChatterjeaContraction_fourPointChatterjeaMap`,
  `isGenOrbitalChatterjeaWith_fourPointChatterjeaMap`,
  `isGenOrbitalChatterjea_fourPointChatterjeaMap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_15682

open Filter Function
open scoped Topology

section Definitions

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *generalized orbital triangular
Chatterjea contraction* with parameter $\gamma \in [0, 1/2)$ if
$$d(Tx, T^2 x) + d(T^2 x, Ty) + d(Ty, Tx) \le
  \gamma \bigl(d(x, Ty) + d(y, Tx) + d(x, T^2 x) + d(y, T^2 x) + d(Tx, Ty)\bigr)$$
for all $x, y \in X$ satisfying $x \ne y$ and $y \ne Tx$. -/
def IsGenOrbitalChatterjeaWith {X : Type*} [PseudoMetricSpace X] (γ : ℝ) (T : X → X) : Prop :=
  0 ≤ γ ∧ γ < 1 / 2 ∧
    ∀ ⦃x y : X⦄, x ≠ y → y ≠ T x →
      dist (T x) (T^[2] x) + dist (T^[2] x) (T y) + dist (T y) (T x) ≤
        γ * (dist x (T y) + dist y (T x) + dist x (T^[2] x) +
          dist y (T^[2] x) + dist (T x) (T y))

/-- Unfolding characterization of `IsGenOrbitalChatterjeaWith γ T`. -/
@[grind =]
lemma isGenOrbitalChatterjeaWith_iff {X : Type*} [PseudoMetricSpace X] {γ : ℝ} {T : X → X} :
    IsGenOrbitalChatterjeaWith γ T ↔
      0 ≤ γ ∧ γ < 1 / 2 ∧
        ∀ ⦃x y : X⦄, x ≠ y → y ≠ T x →
          dist (T x) (T^[2] x) + dist (T^[2] x) (T y) + dist (T y) (T x) ≤
            γ * (dist x (T y) + dist y (T x) + dist x (T^[2] x) +
              dist y (T^[2] x) + dist (T x) (T y)) :=
  Iff.rfl

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *generalized orbital triangular
Chatterjea contraction* if it satisfies `IsGenOrbitalChatterjeaWith γ T` for some
$\gamma \in [0, 1/2)$. -/
def IsGenOrbitalChatterjea {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ γ : ℝ, IsGenOrbitalChatterjeaWith γ T

/-- Unfolding characterization of `IsGenOrbitalChatterjea T`. -/
@[grind =]
lemma isGenOrbitalChatterjea_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsGenOrbitalChatterjea T ↔ ∃ γ : ℝ, IsGenOrbitalChatterjeaWith γ T :=
  Iff.rfl

namespace IsGenOrbitalChatterjeaWith

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ} {T : X → X}

/-- Nonnegativity of the contraction parameter $\gamma \ge 0$. -/
theorem gamma_nonneg (hT : IsGenOrbitalChatterjeaWith γ T) : 0 ≤ γ :=
  hT.1

/-- Strict upper bound $\gamma < 1/2$ on the contraction parameter. -/
theorem gamma_lt_half (hT : IsGenOrbitalChatterjeaWith γ T) : γ < 1 / 2 :=
  hT.2.1

/-- Orbital triangular Chatterjea contraction bound for points $x, y$ with $x \ne y$ and
$y \ne Tx$. -/
theorem bound (hT : IsGenOrbitalChatterjeaWith γ T) {x y : X} (hxy : x ≠ y) (hyTx : y ≠ T x) :
    dist (T x) (T^[2] x) + dist (T^[2] x) (T y) + dist (T y) (T x) ≤
      γ * (dist x (T y) + dist y (T x) + dist x (T^[2] x) +
        dist y (T^[2] x) + dist (T x) (T y)) :=
  hT.2.2 hxy hyTx

/-- Forget the explicit parameter $\gamma$ to obtain `IsGenOrbitalChatterjea T`. -/
theorem isGenOrbitalChatterjea (hT : IsGenOrbitalChatterjeaWith γ T) :
    IsGenOrbitalChatterjea T :=
  ⟨γ, hT⟩

end IsGenOrbitalChatterjeaWith

end Definitions

section ChatterjeaBridge

/-- Every Chatterjea contraction with parameter $C$ is a generalized orbital triangular Chatterjea
contraction with parameter $C$. -/
theorem isChatterjeaContraction_isGenOrbitalChatterjeaWith {X : Type*} [PseudoMetricSpace X]
    {C : ℝ} {T : X → X} (hT : IsChatterjeaContraction C T) :
    IsGenOrbitalChatterjeaWith C T := by
  rw [isChatterjeaContraction_iff] at hT
  rcases hT with ⟨hC₀, hChalf, hbound⟩
  rw [isGenOrbitalChatterjeaWith_iff]
  refine ⟨hC₀, hChalf, fun x y _ _ ↦ ?_⟩
  have h1 : dist (T x) (T^[2] x) ≤ C * dist x (T^[2] x) := by
    have h := hbound x (T x)
    rw [dist_self, add_zero] at h
    exact h
  have h2 : dist (T^[2] x) (T y) ≤ C * (dist (T x) (T y) + dist y (T^[2] x)) :=
    hbound (T x) y
  have h3 : dist (T y) (T x) ≤ C * (dist x (T y) + dist y (T x)) := by
    have h := hbound y x
    rwa [add_comm (dist y (T x)) (dist x (T y))] at h
  linarith

/-- Every Chatterjea contraction is a generalized orbital triangular Chatterjea contraction. -/
theorem isChatterjeaContraction_isGenOrbitalChatterjea {X : Type*} [PseudoMetricSpace X]
    {C : ℝ} {T : X → X} (hT : IsChatterjeaContraction C T) :
    IsGenOrbitalChatterjea T :=
  ⟨C, isChatterjeaContraction_isGenOrbitalChatterjeaWith hT⟩

end ChatterjeaBridge

section FixedPointTheorem

namespace IsGenOrbitalChatterjeaWith

variable {X : Type*} [MetricSpace X] {γ : ℝ} {T : X → X}

/-- Uniqueness of fixed points for a generalized orbital triangular Chatterjea contraction on a
metric space. -/
theorem eq_of_isFixedPt (hT : IsGenOrbitalChatterjeaWith γ T) {p q : X}
    (hp : IsFixedPt T p) (hq : IsFixedPt T q) : p = q := by
  by_contra hpq
  have hqTp : q ≠ T p := by simpa only [hp.eq] using Ne.symm hpq
  have hle := hT.bound hpq hqTp
  have hp2 : T^[2] p = p := hp.iterate 2
  rw [hp.eq, hp2, hq.eq, dist_self, zero_add, add_zero, dist_comm q p] at hle
  have hpos : 0 < dist p q := dist_pos.mpr hpq
  nlinarith [hT.gamma_lt_half]

private lemma trianglePerimeter_iterate_succ_le (hT : IsGenOrbitalChatterjeaWith γ T) {x₀ : X}
    (hfix : ∀ n : ℕ, ¬ IsFixedPt T (T^[n] x₀))
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) (n : ℕ) :
    trianglePerimeter (T^[n + 1] x₀) (T^[n + 2] x₀) (T^[n + 3] x₀) ≤
      γ / (1 - γ) * trianglePerimeter (T^[n] x₀) (T^[n + 1] x₀) (T^[n + 2] x₀) := by
  have h12 : T^[n + 1] x₀ ≠ T^[n + 2] x₀ := iterate_ne_iterate_succ_of_not_isFixedPt (hfix (n + 1))
  have h02 : T^[n] x₀ ≠ T^[n + 2] x₀ :=
    iterate_ne_iterate_add_two_of_not_isFixedPt_of_minimalPeriod_ne_two
      (hfix n) (hper (T^[n] x₀))
  have hne : T^[n + 2] x₀ ≠ T (T^[n] x₀) := by
    simpa only [Function.iterate_succ_apply'] using h12.symm
  have hle := hT.bound h02 hne
  have ht1 : T (T^[n] x₀) = T^[n + 1] x₀ := (Function.iterate_succ_apply' T n x₀).symm
  have ht2 : T^[2] (T^[n] x₀) = T^[n + 2] x₀ := by
    rw [← Function.iterate_add_apply, Nat.add_comm 2 n]
  have ht3 : T (T^[n + 2] x₀) = T^[n + 3] x₀ := (Function.iterate_succ_apply' T (n + 2) x₀).symm
  rw [ht1, ht2, ht3] at hle
  have htri : dist (T^[n] x₀) (T^[n + 3] x₀) ≤
      dist (T^[n] x₀) (T^[n + 1] x₀) + dist (T^[n + 1] x₀) (T^[n + 2] x₀) +
        dist (T^[n + 2] x₀) (T^[n + 3] x₀) :=
    dist_triangle4 _ _ _ _
  rw [dist_self, dist_comm (T^[n + 2] x₀) (T^[n + 1] x₀),
    dist_comm (T^[n] x₀) (T^[n + 2] x₀), dist_comm (T^[n + 1] x₀) (T^[n + 3] x₀)] at hle
  have hp0 : trianglePerimeter (T^[n] x₀) (T^[n + 1] x₀) (T^[n + 2] x₀) =
      dist (T^[n] x₀) (T^[n + 1] x₀) + dist (T^[n + 1] x₀) (T^[n + 2] x₀) +
        dist (T^[n + 2] x₀) (T^[n] x₀) :=
    trianglePerimeter_eq_add_dist_comm _ _ _
  have hp1 : trianglePerimeter (T^[n + 1] x₀) (T^[n + 2] x₀) (T^[n + 3] x₀) =
      dist (T^[n + 1] x₀) (T^[n + 2] x₀) + dist (T^[n + 2] x₀) (T^[n + 3] x₀) +
        dist (T^[n + 3] x₀) (T^[n + 1] x₀) :=
    trianglePerimeter_eq_add_dist_comm _ _ _
  have hsum : trianglePerimeter (T^[n + 1] x₀) (T^[n + 2] x₀) (T^[n + 3] x₀) ≤
      γ * (trianglePerimeter (T^[n] x₀) (T^[n + 1] x₀) (T^[n + 2] x₀) +
        trianglePerimeter (T^[n + 1] x₀) (T^[n + 2] x₀) (T^[n + 3] x₀)) := by
    rw [hp0, hp1]
    nlinarith [hT.gamma_nonneg]
  have h1γ : 0 < 1 - γ := by linarith [hT.gamma_lt_half]
  rw [div_mul_eq_mul_div, le_div_iff₀ h1γ]
  linarith

private lemma cauchySeq_and_injective_of_not_isFixedPt (hT : IsGenOrbitalChatterjeaWith γ T)
    {x₀ : X} (hfix : ∀ n : ℕ, ¬ IsFixedPt T (T^[n] x₀))
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    CauchySeq (fun n ↦ T^[n] x₀) ∧ Function.Injective (fun n ↦ T^[n] x₀) := by
  have h1γ : 0 < 1 - γ := by linarith [hT.gamma_lt_half]
  have hδ₀ : 0 ≤ γ / (1 - γ) := div_nonneg hT.gamma_nonneg h1γ.le
  have hδ₁ : γ / (1 - γ) < 1 := (div_lt_one h1γ).mpr (by linarith [hT.gamma_lt_half])
  have hstep := hT.trianglePerimeter_iterate_succ_le hfix hper
  have hcauchy : CauchySeq (fun n ↦ T^[n] x₀) :=
    cauchySeq_of_step_decay hδ₀ hδ₁
      (fun n ↦ dist_le_trianglePerimeter_left (T^[n] x₀) (T^[n + 1] x₀) (T^[n + 2] x₀)) hstep
  have hanti : StrictAnti
      (fun n ↦ trianglePerimeter (T^[n] x₀) (T^[n + 1] x₀) (T^[n + 2] x₀)) := by
    refine strictAnti_nat_of_succ_lt fun n ↦ ?_
    have h01 : T^[n] x₀ ≠ T^[n + 1] x₀ := iterate_ne_iterate_succ_of_not_isFixedPt (hfix n)
    have hpos : 0 < trianglePerimeter (T^[n] x₀) (T^[n + 1] x₀) (T^[n + 2] x₀) :=
      trianglePerimeter_pos_of_ne_left h01
    exact (hstep n).trans_lt (by nlinarith)
  exact ⟨hcauchy, injective_iterate_of_strictAnti_triple hanti⟩

private lemma isFixedPt_of_tendsto_iterate_of_injective (hT : IsGenOrbitalChatterjeaWith γ T)
    {x₀ p : X} (hinj : Function.Injective (fun n ↦ T^[n] x₀))
    (hx : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p)) :
    IsFixedPt T p := by
  have hev := eventually_iterate_ne_and_ne_apply (p := p) hinj
  have hbound : ∀ᶠ n in atTop,
      dist (T^[n + 1] x₀) (T^[n + 2] x₀) + dist (T^[n + 2] x₀) (T p) +
        dist (T p) (T^[n + 1] x₀) ≤
      γ * (dist (T^[n] x₀) (T p) + dist p (T^[n + 1] x₀) + dist (T^[n] x₀) (T^[n + 2] x₀) +
        dist p (T^[n + 2] x₀) + dist (T^[n + 1] x₀) (T p)) := by
    refine hev.mono fun n ⟨hnp, hpTn, _⟩ ↦ ?_
    have hle := hT.bound hnp hpTn
    have ht1 : T (T^[n] x₀) = T^[n + 1] x₀ := (Function.iterate_succ_apply' T n x₀).symm
    have ht2 : T^[2] (T^[n] x₀) = T^[n + 2] x₀ := by
      rw [← Function.iterate_add_apply, Nat.add_comm 2 n]
    rwa [ht1, ht2] at hle
  have hx1 : Tendsto (fun n ↦ T^[n + 1] x₀) atTop (𝓝 p) :=
    (tendsto_add_atTop_iff_nat 1).mpr hx
  have hx2 : Tendsto (fun n ↦ T^[n + 2] x₀) atTop (𝓝 p) :=
    (tendsto_add_atTop_iff_nat 2).mpr hx
  have hlhs : Tendsto (fun n ↦ dist (T^[n + 1] x₀) (T^[n + 2] x₀) +
      dist (T^[n + 2] x₀) (T p) + dist (T p) (T^[n + 1] x₀)) atTop
      (𝓝 (2 * dist p (T p))) := by
    have h12 : Tendsto (fun n ↦ dist (T^[n + 1] x₀) (T^[n + 2] x₀)) atTop (𝓝 (dist p p)) :=
      hx1.dist hx2
    have h2p : Tendsto (fun n ↦ dist (T^[n + 2] x₀) (T p)) atTop (𝓝 (dist p (T p))) :=
      hx2.dist tendsto_const_nhds
    have hp1 : Tendsto (fun n ↦ dist (T p) (T^[n + 1] x₀)) atTop (𝓝 (dist (T p) p)) :=
      tendsto_const_nhds.dist hx1
    simpa only [dist_self, zero_add, dist_comm (T p) p, two_mul] using (h12.add h2p).add hp1
  have hrhs : Tendsto (fun n ↦ γ * (dist (T^[n] x₀) (T p) + dist p (T^[n + 1] x₀) +
      dist (T^[n] x₀) (T^[n + 2] x₀) + dist p (T^[n + 2] x₀) + dist (T^[n + 1] x₀) (T p)))
      atTop (𝓝 (2 * γ * dist p (T p))) := by
    have h0p : Tendsto (fun n ↦ dist (T^[n] x₀) (T p)) atTop (𝓝 (dist p (T p))) :=
      hx.dist tendsto_const_nhds
    have hp1 : Tendsto (fun n ↦ dist p (T^[n + 1] x₀)) atTop (𝓝 (dist p p)) :=
      tendsto_const_nhds.dist hx1
    have h02 : Tendsto (fun n ↦ dist (T^[n] x₀) (T^[n + 2] x₀)) atTop (𝓝 (dist p p)) :=
      hx.dist hx2
    have hp2 : Tendsto (fun n ↦ dist p (T^[n + 2] x₀)) atTop (𝓝 (dist p p)) :=
      tendsto_const_nhds.dist hx2
    have h1p : Tendsto (fun n ↦ dist (T^[n + 1] x₀) (T p)) atTop (𝓝 (dist p (T p))) :=
      hx1.dist tendsto_const_nhds
    have hmul := ((((h0p.add hp1).add h02).add hp2).add h1p).const_mul γ
    have heq : γ * (dist p (T p) + dist p p + dist p p + dist p p + dist p (T p)) =
        2 * γ * dist p (T p) := by
      rw [dist_self]
      ring
    rwa [heq] at hmul
  have hlim : 2 * dist p (T p) ≤ 2 * γ * dist p (T p) :=
    le_of_tendsto_of_tendsto hlhs hrhs hbound
  have hle0 : dist p (T p) ≤ 0 := by nlinarith [hT.gamma_lt_half, dist_nonneg (x := p) (y := T p)]
  exact (dist_le_zero.mp hle0).symm

/-- Orbit convergence for a generalized orbital triangular Chatterjea contraction: on a complete
metric space without periodic points of prime period $2$, every Picard orbit converges to a fixed
point of $T$. -/
theorem tendsto_iterate_fixedPt [CompleteSpace X]
    (hT : IsGenOrbitalChatterjeaWith γ T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) (x₀ : X) :
    ∃ p : X, IsFixedPt T p ∧ Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) := by
  by_cases hfix : ∃ n : ℕ, IsFixedPt T (T^[n] x₀)
  · obtain ⟨n, hn⟩ := hfix
    refine ⟨T^[n] x₀, hn, tendsto_atTop_of_eventually_const (i₀ := n) fun m hm ↦ ?_⟩
    have hmn : m = (m - n) + n := (Nat.sub_add_cancel hm).symm
    rw [hmn, Function.iterate_add_apply, hn.iterate]
  · push Not at hfix
    obtain ⟨hcauchy, hinj⟩ := hT.cauchySeq_and_injective_of_not_isFixedPt hfix hper
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcauchy
    exact ⟨p, hT.isFixedPt_of_tendsto_iterate_of_injective hinj hp, hp⟩

/-- Every Picard orbit of a generalized orbital triangular Chatterjea contraction on a complete
metric space without periodic points of prime period $2$ converges to any given fixed point of
$T$. -/
theorem tendsto_iterate_of_isFixedPt [CompleteSpace X]
    (hT : IsGenOrbitalChatterjeaWith γ T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2)
    {p : X} (hp : IsFixedPt T p) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) := by
  obtain ⟨q, hq, hlim⟩ := hT.tendsto_iterate_fixedPt hper x₀
  rwa [hT.eq_of_isFixedPt hq hp] at hlim

variable [CompleteSpace X] [Nonempty X]

/-- Fixed-point theorem for generalized orbital triangular Chatterjea contractions: on a nonempty
complete metric space, if $T$ is a generalized orbital triangular Chatterjea contraction with
parameter $\gamma$ and has no periodic points of prime period $2$, then $T$ admits a unique fixed
point. -/
theorem existsUnique_fixedPt (hT : IsGenOrbitalChatterjeaWith γ T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    ∃! p : X, IsFixedPt T p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp, _⟩ := hT.tendsto_iterate_fixedPt hper x₀
  exact ⟨p, hp, fun q hq ↦ hT.eq_of_isFixedPt hq hp⟩

/-- Distinguished unique fixed point of a generalized orbital triangular Chatterjea contraction on a
nonempty complete metric space. -/
noncomputable def fixedPoint (hT : IsGenOrbitalChatterjeaWith γ T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) : X :=
  (hT.existsUnique_fixedPt hper).choose

/-- Explicit definition of `IsGenOrbitalChatterjeaWith.fixedPoint`. -/
lemma fixedPoint_def (hT : IsGenOrbitalChatterjeaWith γ T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    hT.fixedPoint hper = (hT.existsUnique_fixedPt hper).choose :=
  rfl

/-- `IsGenOrbitalChatterjeaWith.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint (hT : IsGenOrbitalChatterjeaWith γ T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    IsFixedPt T (hT.fixedPoint hper) :=
  (hT.existsUnique_fixedPt hper).choose_spec.1

/-- Uniqueness characterization of `IsGenOrbitalChatterjeaWith.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (hT : IsGenOrbitalChatterjeaWith γ T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) {q : X} (hq : IsFixedPt T q) :
    q = hT.fixedPoint hper :=
  (hT.existsUnique_fixedPt hper).choose_spec.2 q hq

/-- The fixed-point set of a generalized orbital triangular Chatterjea contraction without periodic
points of prime period $2$ is the singleton of its distinguished fixed point. -/
theorem fixedPoints_eq_singleton (hT : IsGenOrbitalChatterjeaWith γ T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    Function.fixedPoints T = {hT.fixedPoint hper} :=
  Set.ext fun _ ↦
    ⟨fun hq ↦ hT.eq_fixedPoint_of_isFixedPt hper hq,
      fun hq ↦ hq.symm ▸ hT.isFixedPt_fixedPoint hper⟩

/-- Every Picard orbit of a generalized orbital triangular Chatterjea contraction without periodic
points of prime period $2$ converges to `IsGenOrbitalChatterjeaWith.fixedPoint`. -/
theorem tendsto_iterate (hT : IsGenOrbitalChatterjeaWith γ T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 (hT.fixedPoint hper)) :=
  hT.tendsto_iterate_of_isFixedPt hper (hT.isFixedPt_fixedPoint hper) x₀

end IsGenOrbitalChatterjeaWith

namespace IsGenOrbitalChatterjea

variable {X : Type*} [MetricSpace X] {T : X → X}

/-- Uniqueness of fixed points for a generalized orbital triangular Chatterjea contraction on a
metric space. -/
theorem eq_of_isFixedPt (hT : IsGenOrbitalChatterjea T) {p q : X}
    (hp : IsFixedPt T p) (hq : IsFixedPt T q) : p = q := by
  obtain ⟨_, hγ⟩ := hT
  exact hγ.eq_of_isFixedPt hp hq

/-- Orbit convergence for a generalized orbital triangular Chatterjea contraction on a complete
metric space without periodic points of prime period $2$. -/
theorem tendsto_iterate_fixedPt [CompleteSpace X]
    (hT : IsGenOrbitalChatterjea T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) (x₀ : X) :
    ∃ p : X, IsFixedPt T p ∧ Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) := by
  obtain ⟨_, hγ⟩ := hT
  exact hγ.tendsto_iterate_fixedPt hper x₀

/-- Every Picard orbit of a generalized orbital triangular Chatterjea contraction on a complete
metric space without periodic points of prime period $2$ converges to any given fixed point of
$T$. -/
theorem tendsto_iterate_of_isFixedPt [CompleteSpace X]
    (hT : IsGenOrbitalChatterjea T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2)
    {p : X} (hp : IsFixedPt T p) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) := by
  obtain ⟨_, hγ⟩ := hT
  exact hγ.tendsto_iterate_of_isFixedPt hper hp x₀

variable [CompleteSpace X] [Nonempty X]

/-- Fixed-point theorem for generalized orbital triangular Chatterjea contractions: on a nonempty
complete metric space, every generalized orbital triangular Chatterjea contraction without periodic
points of prime period $2$ admits a unique fixed point. -/
theorem existsUnique_fixedPt (hT : IsGenOrbitalChatterjea T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    ∃! p : X, IsFixedPt T p := by
  obtain ⟨_, hγ⟩ := hT
  exact hγ.existsUnique_fixedPt hper

/-- Distinguished unique fixed point of a generalized orbital triangular Chatterjea contraction on a
nonempty complete metric space. -/
noncomputable def fixedPoint (hT : IsGenOrbitalChatterjea T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) : X :=
  (hT.existsUnique_fixedPt hper).choose

/-- Explicit definition of `IsGenOrbitalChatterjea.fixedPoint`. -/
lemma fixedPoint_def (hT : IsGenOrbitalChatterjea T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    hT.fixedPoint hper = (hT.existsUnique_fixedPt hper).choose :=
  rfl

/-- `IsGenOrbitalChatterjea.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint (hT : IsGenOrbitalChatterjea T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    IsFixedPt T (hT.fixedPoint hper) :=
  (hT.existsUnique_fixedPt hper).choose_spec.1

/-- Uniqueness characterization of `IsGenOrbitalChatterjea.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (hT : IsGenOrbitalChatterjea T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) {q : X} (hq : IsFixedPt T q) :
    q = hT.fixedPoint hper :=
  (hT.existsUnique_fixedPt hper).choose_spec.2 q hq

/-- The fixed-point set of a generalized orbital triangular Chatterjea contraction without periodic
points of prime period $2$ is the singleton of its distinguished fixed point. -/
theorem fixedPoints_eq_singleton (hT : IsGenOrbitalChatterjea T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    Function.fixedPoints T = {hT.fixedPoint hper} :=
  Set.ext fun _ ↦
    ⟨fun hq ↦ hT.eq_fixedPoint_of_isFixedPt hper hq,
      fun hq ↦ hq.symm ▸ hT.isFixedPt_fixedPoint hper⟩

/-- Every Picard orbit of a generalized orbital triangular Chatterjea contraction without periodic
points of prime period $2$ converges to `IsGenOrbitalChatterjea.fixedPoint`. -/
theorem tendsto_iterate (hT : IsGenOrbitalChatterjea T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 (hT.fixedPoint hper)) :=
  hT.tendsto_iterate_of_isFixedPt hper (hT.isFixedPt_fixedPoint hper) x₀

end IsGenOrbitalChatterjea

end FixedPointTheorem

section SeparatingExample

/-- Four-point metric space $\{0, 1, 2, 3\}$ endowed with the standard Euclidean distance
$d(x, y) = |x - y|$. -/
inductive FourPointChatterjeaSpace : Type
  /-- Point $0$. -/
  | zero
  /-- Point $1$. -/
  | one
  /-- Point $2$. -/
  | two
  /-- Point $3$. -/
  | three
  deriving DecidableEq

namespace FourPointChatterjeaSpace

/-- Canonical embedding of `FourPointChatterjeaSpace` into $\mathbb{R}$ sending
`zero, one, two, three` to $0, 1, 2, 3$. -/
def toReal : FourPointChatterjeaSpace → ℝ
  | .zero => 0
  | .one => 1
  | .two => 2
  | .three => 3

/-- Value of `toReal` at `zero`. -/
@[simp, grind =]
lemma toReal_zero : toReal .zero = 0 := rfl

/-- Value of `toReal` at `one`. -/
@[simp, grind =]
lemma toReal_one : toReal .one = 1 := rfl

/-- Value of `toReal` at `two`. -/
@[simp, grind =]
lemma toReal_two : toReal .two = 2 := rfl

/-- Value of `toReal` at `three`. -/
@[simp, grind =]
lemma toReal_three : toReal .three = 3 := rfl

/-- Injectivity of `FourPointChatterjeaSpace.toReal`. -/
lemma toReal_injective : Function.Injective toReal := by
  intro x y hxy
  cases x <;> cases y <;> first | rfl | simp at hxy

/-- `FourPointChatterjeaSpace` is nonempty (`zero` inhabits it). -/
instance : Nonempty FourPointChatterjeaSpace :=
  ⟨.zero⟩

/-- `FourPointChatterjeaSpace` is nontrivial (`zero ≠ one`). -/
instance : Nontrivial FourPointChatterjeaSpace :=
  ⟨.zero, .one, by decide⟩

/-- Metric space structure $d(x, y) = |x - y|$ on `FourPointChatterjeaSpace`. -/
instance : MetricSpace FourPointChatterjeaSpace :=
  MetricSpace.induced toReal toReal_injective inferInstance

/-- Explicit distance formula $d(x, y) = |x - y|$ on `FourPointChatterjeaSpace`. -/
@[simp, grind =]
lemma dist_eq (x y : FourPointChatterjeaSpace) : dist x y = |x.toReal - y.toReal| :=
  rfl

private lemma one_le_dist_of_ne {x y : FourPointChatterjeaSpace} (hxy : x ≠ y) :
    1 ≤ dist x y := by
  cases x <;> cases y <;> (first | exact absurd rfl hxy | simp [dist_eq]) <;> norm_num

/-- `FourPointChatterjeaSpace` is complete (every Cauchy sequence is eventually constant). -/
instance : CompleteSpace FourPointChatterjeaSpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (1 / 2) (by norm_num)
  refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_⟩
  by_contra hne
  linarith [one_le_dist_of_ne hne, hN n hn N le_rfl]

end FourPointChatterjeaSpace

/-- Four-point self-mapping $T : \{0, 1, 2, 3\} \to \{0, 1, 2, 3\}$ given by
$T 0 = T 1 = T 2 = 0$ and $T 3 = 2$. -/
def fourPointChatterjeaMap : FourPointChatterjeaSpace → FourPointChatterjeaSpace
  | .zero => .zero
  | .one => .zero
  | .two => .zero
  | .three => .two

/-- Explicit unfolding formula for `fourPointChatterjeaMap`. -/
lemma fourPointChatterjeaMap_def :
    fourPointChatterjeaMap = fun x ↦ match x with
      | .zero => .zero
      | .one => .zero
      | .two => .zero
      | .three => .two :=
  rfl

/-- Value of `fourPointChatterjeaMap` at `zero`. -/
@[simp, grind =]
lemma fourPointChatterjeaMap_zero : fourPointChatterjeaMap .zero = .zero := rfl

/-- Value of `fourPointChatterjeaMap` at `one`. -/
@[simp, grind =]
lemma fourPointChatterjeaMap_one : fourPointChatterjeaMap .one = .zero := rfl

/-- Value of `fourPointChatterjeaMap` at `two`. -/
@[simp, grind =]
lemma fourPointChatterjeaMap_two : fourPointChatterjeaMap .two = .zero := rfl

/-- Value of `fourPointChatterjeaMap` at `three`. -/
@[simp, grind =]
lemma fourPointChatterjeaMap_three : fourPointChatterjeaMap .three = .two := rfl

/-- The unique fixed point of `fourPointChatterjeaMap` is `zero`. -/
theorem fixedPoints_fourPointChatterjeaMap :
    Function.fixedPoints fourPointChatterjeaMap = {.zero} := by
  ext x
  cases x <;> simp [IsFixedPt]

/-- `fourPointChatterjeaMap` has no periodic points of prime period $2$. -/
theorem minimalPeriod_ne_two_fourPointChatterjeaMap (z : FourPointChatterjeaSpace) :
    Function.minimalPeriod fourPointChatterjeaMap z ≠ 2 := by
  rw [Function.minimalPeriod_ne_two_iff]
  cases z <;> simp

/-- `fourPointChatterjeaMap` is not a Chatterjea contraction for any parameter
$C \in \mathbb{R}$. -/
theorem not_isChatterjeaContraction_fourPointChatterjeaMap (C : ℝ) :
    ¬ IsChatterjeaContraction C fourPointChatterjeaMap := by
  intro hC
  rw [isChatterjeaContraction_iff] at hC
  have hle := hC.2.2 .two .three
  simp only [fourPointChatterjeaMap_two, fourPointChatterjeaMap_three,
    FourPointChatterjeaSpace.dist_eq, FourPointChatterjeaSpace.toReal_zero,
    FourPointChatterjeaSpace.toReal_two, FourPointChatterjeaSpace.toReal_three] at hle
  norm_num at hle
  linarith [hC.2.1]

/-- `fourPointChatterjeaMap` is not a Chatterjea contraction for any parameter $C$. -/
theorem not_exists_isChatterjeaContraction_fourPointChatterjeaMap :
    ¬ ∃ C : ℝ, IsChatterjeaContraction C fourPointChatterjeaMap :=
  not_exists.mpr not_isChatterjeaContraction_fourPointChatterjeaMap

/-- `fourPointChatterjeaMap` is a generalized orbital triangular Chatterjea contraction with
parameter $\gamma = 2/5$. -/
theorem isGenOrbitalChatterjeaWith_fourPointChatterjeaMap :
    IsGenOrbitalChatterjeaWith (2 / 5) fourPointChatterjeaMap := by
  rw [isGenOrbitalChatterjeaWith_iff]
  refine ⟨by norm_num, by norm_num, fun x y hxy hyTx ↦ ?_⟩
  cases x <;> cases y <;>
    first
    | exact absurd rfl hxy
    | exact absurd rfl hyTx
    | (simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
        fourPointChatterjeaMap_zero, fourPointChatterjeaMap_one,
        fourPointChatterjeaMap_two, fourPointChatterjeaMap_three,
        FourPointChatterjeaSpace.dist_eq, FourPointChatterjeaSpace.toReal_zero,
        FourPointChatterjeaSpace.toReal_one, FourPointChatterjeaSpace.toReal_two,
        FourPointChatterjeaSpace.toReal_three]; norm_num)

/-- `fourPointChatterjeaMap` is a generalized orbital triangular Chatterjea contraction. -/
theorem isGenOrbitalChatterjea_fourPointChatterjeaMap :
    IsGenOrbitalChatterjea fourPointChatterjeaMap :=
  ⟨2 / 5, isGenOrbitalChatterjeaWith_fourPointChatterjeaMap⟩

/-- The distinguished fixed point of `fourPointChatterjeaMap` given by the fixed-point theorem
equals `zero`. -/
theorem fixedPoint_fourPointChatterjeaMap :
    isGenOrbitalChatterjeaWith_fourPointChatterjeaMap.fixedPoint
      minimalPeriod_ne_two_fourPointChatterjeaMap = .zero :=
  (isGenOrbitalChatterjeaWith_fourPointChatterjeaMap.eq_fixedPoint_of_isFixedPt
    minimalPeriod_ne_two_fourPointChatterjeaMap (by simp [IsFixedPt])).symm

/-- Every Picard orbit of `fourPointChatterjeaMap` converges to `zero`. -/
theorem tendsto_iterate_fourPointChatterjeaMap (x₀ : FourPointChatterjeaSpace) :
    Tendsto (fun n ↦ fourPointChatterjeaMap^[n] x₀) atTop (𝓝 .zero) := by
  simpa only [fixedPoint_fourPointChatterjeaMap] using
    isGenOrbitalChatterjeaWith_fourPointChatterjeaMap.tendsto_iterate
      minimalPeriod_ne_two_fourPointChatterjeaMap x₀

/-- Separating non-vacuity witness: there exists a `Nontrivial` complete metric space and a
generalized orbital triangular Chatterjea contraction without periodic points of prime period $2$
that is not a Chatterjea contraction for any parameter $C \in \mathbb{R}$. -/
theorem exists_nontrivial_complete_isGenOrbitalChatterjea_not_chatterjea :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsGenOrbitalChatterjea X m.toPseudoMetricSpace T ∧
        (∀ z : X, Function.minimalPeriod T z ≠ 2) ∧
        ∀ C : ℝ, ¬ @IsChatterjeaContraction X m.toPseudoMetricSpace C T :=
  ⟨FourPointChatterjeaSpace, inferInstance, fourPointChatterjeaMap, inferInstance,
    inferInstance, isGenOrbitalChatterjea_fourPointChatterjeaMap,
    minimalPeriod_ne_two_fourPointChatterjeaMap,
    not_isChatterjeaContraction_fourPointChatterjeaMap⟩

end SeparatingExample

end Papers.arxiv_2404_15682
