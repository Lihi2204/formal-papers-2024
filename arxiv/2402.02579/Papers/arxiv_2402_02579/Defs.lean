module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Lanchier, Max Mercer, "Limiting
   behavior of a kindness model", arXiv:2402.02579, https://arxiv.org/abs/2402.02579. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Basic

/-!
# Kindness Operators, Graph Drift, Exponential Tilt, and Calculus Bounds

Deterministic, graph-theoretic, and real-analytic infrastructure for the kindness interacting
particle system on finite simple graphs, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2402.02579».kindProb`, `Papers.«arxiv-2402.02579».unkindProb`,
  `Papers.«arxiv-2402.02579».kindUpdate`, `Papers.«arxiv-2402.02579».unkindUpdate`: interaction
  probabilities $1/2 \pm a/2$ and belief update maps on $[-1, 1]$, voter-model specialization at
  $\mu = 1$, and optimist-pessimist negation duality.
* `Papers.«arxiv-2402.02579».clampUnit`, `Papers.«arxiv-2402.02579».pureKind`,
  `Papers.«arxiv-2402.02579».pureUnkind`, `Papers.«arxiv-2402.02579».configSum`: $[-1, 1]$ clamping,
  consensus states $\pm \mathbf{1}_V$, aggregate kindness $\sum_{x \in V} \xi(x)$, and filter
  convergence equivalences between $\sum_x \xi_t(x) \to \pm |V|$ and $\xi_t \to \pm \mathbf{1}_V$.
* `Papers.«arxiv-2402.02579».edgeDrift`, `Papers.«arxiv-2402.02579».edgeDisagreement`,
  `Papers.«arxiv-2402.02579».edgeDisagreementSum`, `Papers.«arxiv-2402.02579».totalDrift`:
  oriented-edge drift $\rho_{\vec{xy}}$, undirected edge disagreement $1 - \xi(x)\xi(y)$, and
  $\sum_{\vec{xy}} \rho_{\vec{xy}} = (\mu_+ - \mu_-) \sum_{xy} (1 - \xi(x)\xi(y))$.
* `Papers.«arxiv-2402.02579».exists_adj_mul_le_one_sub_of_configSum_mem_Icc`,
  `Papers.«arxiv-2402.02579».le_edgeDisagreementSum_of_configSum_mem_Icc`,
  `Papers.«arxiv-2402.02579».le_edgeDisagreementSum_of_exists_lt_of_exists_gt`: connected-graph
  drift lower bounds away from pure consensus.
* `Papers.«arxiv-2402.02579».edgeExpTilt`, `Papers.«arxiv-2402.02579».totalExpTilt`,
  `Papers.«arxiv-2402.02579».hasDerivAt_totalExpTilt_one`,
  `Papers.«arxiv-2402.02579».totalExpTilt_le_neg_mul_edgeDisagreementSum`,
  `Papers.«arxiv-2402.02579».totalExpTilt_nonpos`: exponential tilt $\Phi(c)$, derivative at
  $c = 1$, and uniform nonpositivity for $1 < c \le \exp((\mu_+ - \mu_-)/3)$.
* `Papers.«arxiv-2402.02579».log_moment_bounds_of_lt_exp`,
  `Papers.«arxiv-2402.02579».eventually_nhdsWithin_Ioi_one_log_moment_bounds`: bounds
  $1/2 < (c^2 - 1)/(2c \ln c) < c^{\varepsilon/2}$ for uniform $[-1, 1]$ initial beliefs.

## Source correspondence

* Interaction probabilities, belief updates, voter-model specialization, negation symmetry, pure
  states, and aggregate kindness: `kindness.tex`, Section 1.
* Oriented-edge drift $\rho_{\vec{xy}}^t$ and submartingale drift sum:
  `kindness.tex`, Section 2, Lemma 2 and Lemma 3.
* Connected-graph neighbor-product bounds: `kindness.tex`, Lemma 4.
* Exponential tilt $\Phi_t(c)$: `kindness.tex`, Lemma 5.
* Logarithmic moment inequality: `kindness.tex`, Lemma 6.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2402_02579

/-! ### Single-site interaction probabilities, belief updates, clamping, and pure states -/

/-- Probability $1/2 + a/2$ that a sender with belief $a \in [-1, 1]$ initiates a kind
interaction. -/
noncomputable def kindProb (a : ℝ) : ℝ := 1 / 2 + a / 2

/-- Probability $1/2 - a/2$ that a sender with belief $a \in [-1, 1]$ initiates an unkind
interaction. -/
noncomputable def unkindProb (a : ℝ) : ℝ := 1 / 2 - a / 2

/-- Definitional unfolding of `kindProb`. -/
theorem kindProb_def (a : ℝ) : kindProb a = 1 / 2 + a / 2 := rfl

/-- Definitional unfolding of `unkindProb`. -/
theorem unkindProb_def (a : ℝ) : unkindProb a = 1 / 2 - a / 2 := rfl

/-- The kind and unkind interaction probabilities sum to $1$. -/
@[simp] theorem kindProb_add_unkindProb (a : ℝ) : kindProb a + unkindProb a = 1 := by
  simp only [kindProb, unkindProb]; ring

/-- Negating the sender belief swaps kind and unkind interaction probabilities. -/
@[simp] theorem kindProb_neg (a : ℝ) : kindProb (-a) = unkindProb a := by
  simp only [kindProb, unkindProb]; ring

/-- Negating the sender belief swaps unkind and kind interaction probabilities. -/
@[simp] theorem unkindProb_neg (a : ℝ) : unkindProb (-a) = kindProb a := by
  simp only [kindProb, unkindProb]; ring

/-- At belief $1$, `kindProb` equals $1$. -/
@[simp] theorem kindProb_one : kindProb 1 = 1 := by norm_num [kindProb]

/-- At belief $-1$, `kindProb` equals $0$. -/
theorem kindProb_neg_one : kindProb (-1) = 0 := by norm_num [kindProb]

/-- At belief $1$, `unkindProb` equals $0$. -/
@[simp] theorem unkindProb_one : unkindProb 1 = 0 := by norm_num [unkindProb]

/-- At belief $-1$, `unkindProb` equals $1$. -/
theorem unkindProb_neg_one : unkindProb (-1) = 1 := by norm_num [unkindProb]

/-- For $a \in [-1, 1]$, `kindProb a` is nonnegative. -/
theorem kindProb_nonneg {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ kindProb a := by
  simp only [kindProb]; linarith [ha.1]

/-- For $a \in [-1, 1]$, `kindProb a` is at most $1$. -/
theorem kindProb_le_one {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) : kindProb a ≤ 1 := by
  simp only [kindProb]; linarith [ha.2]

/-- Whenever $a > -1$, `kindProb a` is strictly positive. -/
theorem kindProb_pos {a : ℝ} (ha : -1 < a) : 0 < kindProb a := by simp only [kindProb]; linarith

/-- For $a \in [-1, 1]$, `unkindProb a` is nonnegative. -/
theorem unkindProb_nonneg {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ unkindProb a := by
  simp only [unkindProb]; linarith [ha.2]

/-- For $a \in [-1, 1]$, `unkindProb a` is at most $1$. -/
theorem unkindProb_le_one {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) : unkindProb a ≤ 1 := by
  simp only [unkindProb]; linarith [ha.1]

/-- Whenever $a < 1$, `unkindProb a` is strictly positive. -/
theorem unkindProb_pos {a : ℝ} (ha : a < 1) : 0 < unkindProb a := by
  simp only [unkindProb]; linarith

/-- Updated kindness belief $u + \mu_+(1 - u)$ after a kind interaction of sensitivity $\mu_+$. -/
def kindUpdate (μ_pos u : ℝ) : ℝ := u + μ_pos * (1 - u)

/-- Updated belief $u - \mu_-(1 + u)$ after an unkind interaction of sensitivity $\mu_-$. -/
def unkindUpdate (μ_neg u : ℝ) : ℝ := u - μ_neg * (1 + u)

/-- Definitional unfolding of `kindUpdate`. -/
theorem kindUpdate_def (μ_pos u : ℝ) : kindUpdate μ_pos u = u + μ_pos * (1 - u) := rfl

/-- Definitional unfolding of `unkindUpdate`. -/
theorem unkindUpdate_def (μ_neg u : ℝ) : unkindUpdate μ_neg u = u - μ_neg * (1 + u) := rfl

/-- Kind updates preserve $[-1, 1]$ for sensitivity $\mu_+ \in [0, 1]$. -/
theorem kindUpdate_mem_Icc {μ_pos u : ℝ} (hμ : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) : kindUpdate μ_pos u ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor <;> simp only [kindUpdate] <;> nlinarith [hμ.1, hμ.2, hu.1, hu.2]

/-- Unkind updates preserve $[-1, 1]$ for sensitivity $\mu_- \in [0, 1]$. -/
theorem unkindUpdate_mem_Icc {μ_neg u : ℝ} (hμ : μ_neg ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) : unkindUpdate μ_neg u ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor <;> simp only [unkindUpdate] <;> nlinarith [hμ.1, hμ.2, hu.1, hu.2]

/-- Voter-model specialization: at $\mu_+ = 1$, `kindUpdate` maps every belief to $1$. -/
@[simp] theorem kindUpdate_one_left (u : ℝ) : kindUpdate 1 u = 1 := by simp [kindUpdate]

/-- Voter-model specialization: at $\mu_- = 1$, `unkindUpdate` maps every belief to $-1$. -/
@[simp] theorem unkindUpdate_one_left (u : ℝ) : unkindUpdate 1 u = -1 := by
  simp only [unkindUpdate]; ring

/-- State $1$ is a fixed point of `kindUpdate` for every sensitivity $\mu_+$. -/
@[simp] theorem kindUpdate_one (μ_pos : ℝ) : kindUpdate μ_pos 1 = 1 := by simp [kindUpdate]

/-- State $-1$ is a fixed point of `unkindUpdate` for every sensitivity $\mu_-$. -/
@[simp] theorem unkindUpdate_neg_one (μ_neg : ℝ) : unkindUpdate μ_neg (-1) = -1 := by
  simp [unkindUpdate]

/-- Optimist-pessimist negation duality: `-kindUpdate μ u = unkindUpdate μ (-u)`. -/
theorem neg_kindUpdate (μ u : ℝ) : -kindUpdate μ u = unkindUpdate μ (-u) := by
  simp only [kindUpdate, unkindUpdate]; ring

/-- Optimist-pessimist negation duality: `-unkindUpdate μ u = kindUpdate μ (-u)`. -/
theorem neg_unkindUpdate (μ u : ℝ) : -unkindUpdate μ u = kindUpdate μ (-u) := by
  simp only [kindUpdate, unkindUpdate]; ring

/-- A kind interaction with $\mu_+ > 0$ strictly increases any belief $u < 1$. -/
theorem lt_kindUpdate {μ_pos u : ℝ} (hμ : 0 < μ_pos) (hu : u < 1) : u < kindUpdate μ_pos u := by
  simp only [kindUpdate]; nlinarith

/-- An unkind interaction with $\mu_- > 0$ strictly decreases any belief $u > -1$. -/
theorem unkindUpdate_lt {μ_neg u : ℝ} (hμ : 0 < μ_neg) (hu : -1 < u) :
    unkindUpdate μ_neg u < u := by simp only [unkindUpdate]; nlinarith

/-- Projection clamping a real number into $[-1, 1]$. -/
def clampUnit (u : ℝ) : ℝ := max (-1) (min 1 u)

/-- Definitional unfolding of `clampUnit`. -/
theorem clampUnit_def (u : ℝ) : clampUnit u = max (-1) (min 1 u) := rfl

/-- `clampUnit u` always lies in $[-1, 1]$. -/
theorem clampUnit_mem_Icc (u : ℝ) : clampUnit u ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_max_left (-1) (min 1 u), max_le (by norm_num) (min_le_left 1 u)⟩

/-- `clampUnit` is the identity on $[-1, 1]$. -/
theorem clampUnit_eq_self {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) : clampUnit u = u := by
  rw [clampUnit, min_eq_right hu.2, max_eq_right hu.1]

/-- `clampUnit` is idempotent. -/
@[simp] theorem clampUnit_idem (u : ℝ) : clampUnit (clampUnit u) = clampUnit u :=
  clampUnit_eq_self (clampUnit_mem_Icc u)

/-- `clampUnit` is Borel-measurable on $\mathbb{R}$. -/
theorem measurable_clampUnit : Measurable clampUnit :=
  (continuous_const.max (continuous_const.min continuous_id)).measurable

/-- Purely kind configuration $+\mathbf{1}_V$, assigning belief $1$ to every vertex of $V$. -/
def pureKind (V : Type*) : V → ℝ := fun _ ↦ 1

/-- Purely unkind configuration $-\mathbf{1}_V$, assigning belief $-1$ to every vertex of $V$. -/
def pureUnkind (V : Type*) : V → ℝ := fun _ ↦ -1

/-- Evaluation of `pureKind` at any vertex is $1$. -/
@[simp] theorem pureKind_apply (V : Type*) (x : V) : pureKind V x = 1 := rfl

/-- Evaluation of `pureUnkind` at any vertex is $-1$. -/
@[simp] theorem pureUnkind_apply (V : Type*) (x : V) : pureUnkind V x = -1 := rfl

/-- Pointwise negation swaps `pureKind` and `pureUnkind`. -/
@[simp] theorem neg_pureKind (V : Type*) : -pureKind V = pureUnkind V := by ext; simp

/-- Pointwise negation swaps `pureUnkind` and `pureKind`. -/
@[simp] theorem neg_pureUnkind (V : Type*) : -pureUnkind V = pureKind V := by ext; simp

/-! ### Aggregate kindness `configSum` and topological consensus bridges -/

/-- Aggregate kindness $\sum_{x \in V} \xi(x)$ of a configuration $\xi : V \to \mathbb{R}$. -/
def configSum {V : Type*} [Fintype V] (ξ : V → ℝ) : ℝ := ∑ x : V, ξ x

/-- Definitional unfolding of `configSum`. -/
theorem configSum_def {V : Type*} [Fintype V] (ξ : V → ℝ) : configSum ξ = ∑ x : V, ξ x := rfl

/-- Aggregate kindness of $+\mathbf{1}_V$ equals $|V|$. -/
@[simp] theorem configSum_pureKind (V : Type*) [Fintype V] :
    configSum (pureKind V) = (Fintype.card V : ℝ) := by simp [configSum]

/-- Aggregate kindness of $-\mathbf{1}_V$ equals $-|V|$. -/
@[simp] theorem configSum_pureUnkind (V : Type*) [Fintype V] :
    configSum (pureUnkind V) = -(Fintype.card V : ℝ) := by simp [configSum]

/-- `configSum` commutes with pointwise negation. -/
@[simp] theorem configSum_neg {V : Type*} [Fintype V] (ξ : V → ℝ) :
    configSum (-ξ) = -configSum ξ := by simp [configSum, Finset.sum_neg_distrib]

/-- For a $[-1, 1]$-valued configuration, $|`configSum`\,\xi| \le |V|$. -/
theorem abs_configSum_le_card {V : Type*} [Fintype V] {ξ : V → ℝ}
    (hξ : ∀ x, ξ x ∈ Set.Icc (-1 : ℝ) 1) : |configSum ξ| ≤ (Fintype.card V : ℝ) :=
  abs_le.mpr ⟨by simpa [configSum] using Finset.sum_le_sum (s := Finset.univ) fun x _ ↦ (hξ x).1,
    by simpa [configSum] using Finset.sum_le_sum (s := Finset.univ) fun x _ ↦ (hξ x).2⟩

private theorem one_sub_le_card_sub_configSum {V : Type*} [Fintype V] {ξ : V → ℝ}
    (hξ : ∀ y, ξ y ∈ Set.Icc (-1 : ℝ) 1) (x : V) :
    1 - ξ x ≤ (Fintype.card V : ℝ) - configSum ξ := by
  have hle := Finset.single_le_sum (f := fun y ↦ 1 - ξ y)
    (fun y _ ↦ sub_nonneg.mpr (hξ y).2) (Finset.mem_univ x)
  have hsum : (∑ y : V, (1 - ξ y)) = (Fintype.card V : ℝ) - configSum ξ := by
    simp [configSum, Finset.sum_sub_distrib]
  linarith

/-- A $[-1, 1]$-valued configuration equals $+\mathbf{1}_V$ iff `configSum ξ = |V|`. -/
theorem eq_pureKind_iff_configSum_eq {V : Type*} [Fintype V] {ξ : V → ℝ}
    (hξ : ∀ x, ξ x ∈ Set.Icc (-1 : ℝ) 1) :
    ξ = pureKind V ↔ configSum ξ = (Fintype.card V : ℝ) := by
  refine ⟨fun h ↦ by simp [h], fun hsum ↦ funext fun x ↦ ?_⟩
  simp only [pureKind_apply]
  linarith [one_sub_le_card_sub_configSum hξ x, (hξ x).2]

/-- A $[-1, 1]$-valued configuration equals $-\mathbf{1}_V$ iff `configSum ξ = -|V|`. -/
theorem eq_pureUnkind_iff_configSum_eq {V : Type*} [Fintype V] {ξ : V → ℝ}
    (hξ : ∀ x, ξ x ∈ Set.Icc (-1 : ℝ) 1) :
    ξ = pureUnkind V ↔ configSum ξ = -(Fintype.card V : ℝ) := by
  have hneg : ∀ x, (-ξ) x ∈ Set.Icc (-1 : ℝ) 1 :=
    fun x ↦ ⟨by simp; linarith [(hξ x).2], by simp; linarith [(hξ x).1]⟩
  rw [← neg_inj, neg_pureUnkind, eq_pureKind_iff_configSum_eq hneg, configSum_neg,
    neg_eq_iff_eq_neg]

/-- `configSum` is continuous for the product topology on $V \to \mathbb{R}$. -/
theorem continuous_configSum (V : Type*) [Fintype V] : Continuous (configSum (V := V)) := by
  have h : ∀ s : Finset V, Continuous (fun ξ : V → ℝ ↦ ∑ x ∈ s, ξ x) := fun s ↦ by
    classical
    refine Finset.induction_on s (by simpa using continuous_const) fun a t ha ht ↦ ?_
    simp only [Finset.sum_insert ha]; exact (continuous_apply a).add ht
  exact h Finset.univ

/-- `configSum` is measurable on $V \to \mathbb{R}$. -/
theorem measurable_configSum (V : Type*) [Fintype V] : Measurable (configSum (V := V)) :=
  (continuous_configSum V).measurable

/-- Along any filter, $[-1, 1]$-valued configurations have sum tending to $|V|$ iff they converge
pointwise to $+\mathbf{1}_V$. -/
theorem tendsto_configSum_nhds_card_iff {V ι : Type*} [Fintype V] {l : Filter ι}
    {ξ : ι → V → ℝ} (hξ : ∀ t x, ξ t x ∈ Set.Icc (-1 : ℝ) 1) :
    Filter.Tendsto (fun t ↦ configSum (ξ t)) l (𝓝 (Fintype.card V : ℝ)) ↔
      Filter.Tendsto ξ l (𝓝 (pureKind V)) := by
  refine ⟨fun hsum ↦ tendsto_pi_nhds.mpr fun x ↦ ?_, fun hlim ↦ ?_⟩
  · have hzero : Filter.Tendsto (fun t ↦ (Fintype.card V : ℝ) - configSum (ξ t)) l (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (Fintype.card V : ℝ))).sub hsum
      rwa [sub_self] at h
    have hdiff : Filter.Tendsto (fun t ↦ 1 - ξ t x) l (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
        (fun t ↦ sub_nonneg.mpr (hξ t x).2) (fun t ↦ one_sub_le_card_sub_configSum (hξ t) x)
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff
    simp only [sub_sub_cancel, sub_zero, pureKind_apply] at h1 ⊢; exact h1
  · have h := ((continuous_configSum V).tendsto (pureKind V)).comp hlim
    rwa [configSum_pureKind] at h

/-- Along any filter, $[-1, 1]$-valued configurations have sum tending to $-|V|$ iff they converge
pointwise to $-\mathbf{1}_V$. -/
theorem tendsto_configSum_nhds_neg_card_iff {V ι : Type*} [Fintype V] {l : Filter ι}
    {ξ : ι → V → ℝ} (hξ : ∀ t x, ξ t x ∈ Set.Icc (-1 : ℝ) 1) :
    Filter.Tendsto (fun t ↦ configSum (ξ t)) l (𝓝 (-(Fintype.card V : ℝ))) ↔
      Filter.Tendsto ξ l (𝓝 (pureUnkind V)) := by
  have hneg : ∀ t x, (-ξ t) x ∈ Set.Icc (-1 : ℝ) 1 :=
    fun t x ↦ ⟨by simp; linarith [(hξ t x).2], by simp; linarith [(hξ t x).1]⟩
  have hlhs : Filter.Tendsto (fun t ↦ configSum (ξ t)) l (𝓝 (-(Fintype.card V : ℝ))) ↔
      Filter.Tendsto (fun t ↦ configSum (-ξ t)) l (𝓝 (Fintype.card V : ℝ)) :=
    ⟨fun h ↦ by simpa [configSum_neg] using h.neg, fun h ↦ by simpa [configSum_neg] using h.neg⟩
  rw [hlhs, tendsto_configSum_nhds_card_iff hneg]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hn := h.neg
    rwa [neg_pureKind, show (fun t ↦ - -ξ t) = ξ from funext fun _ ↦ neg_neg _] at hn
  · have hn := h.neg
    rwa [neg_pureUnkind] at hn

/-! ### Oriented-edge drift, undirected edge disagreement, and symmetrized total drift -/

private theorem dart_finite {V : Type*} [Finite V] (G : SimpleGraph V) : Finite G.Dart :=
  Finite.of_injective SimpleGraph.Dart.toProd SimpleGraph.Dart.toProd_injective

private theorem edgeSet_finite {V : Type*} [Finite V] (G : SimpleGraph V) : Finite G.edgeSet :=
  Subtype.finite

private theorem two_mul_tsum_dart_eq_tsum_add_symm {V : Type*} [Finite V] (G : SimpleGraph V)
    (f : G.Dart → ℝ) : 2 * (∑' d : G.Dart, f d) = ∑' d : G.Dart, (f d + f d.symm) := by
  have _ : Finite G.Dart := dart_finite G
  cases nonempty_fintype G.Dart
  rw [tsum_fintype, tsum_fintype, Finset.sum_add_distrib]
  have hsymm : (∑ d : G.Dart, f d.symm) = ∑ d : G.Dart, f d :=
    Equiv.sum_comp (SimpleGraph.Dart.symm_involutive.toPerm SimpleGraph.Dart.symm) f
  linarith

/-- Expected aggregate-kindness increment $\rho_{\vec{xy}}$ when oriented edge $d = \vec{xy}$
becomes active in configuration $\xi$. -/
noncomputable def edgeDrift {V : Type*} {G : SimpleGraph V} (μ_neg μ_pos : ℝ) (ξ : V → ℝ)
    (d : G.Dart) : ℝ :=
  kindProb (ξ d.fst) * (μ_pos * (1 - ξ d.snd)) -
    unkindProb (ξ d.fst) * (μ_neg * (1 + ξ d.snd))

/-- Definitional unfolding of `edgeDrift`. -/
theorem edgeDrift_def {V : Type*} {G : SimpleGraph V} (μ_neg μ_pos : ℝ) (ξ : V → ℝ)
    (d : G.Dart) :
    edgeDrift μ_neg μ_pos ξ d =
      kindProb (ξ d.fst) * (μ_pos * (1 - ξ d.snd)) -
        unkindProb (ξ d.fst) * (μ_neg * (1 + ξ d.snd)) := rfl

/-- `edgeDrift` equals the probability-weighted single-site belief increment along $d$. -/
theorem edgeDrift_eq_expected_increment {V : Type*} {G : SimpleGraph V} (μ_neg μ_pos : ℝ)
    (ξ : V → ℝ) (d : G.Dart) :
    kindProb (ξ d.fst) * (kindUpdate μ_pos (ξ d.snd) - ξ d.snd) +
        unkindProb (ξ d.fst) * (unkindUpdate μ_neg (ξ d.snd) - ξ d.snd) =
      edgeDrift μ_neg μ_pos ξ d := by simp only [edgeDrift, kindUpdate, unkindUpdate]; ring

/-- Symmetric-pair cancellation: $\rho_{\vec{xy}} + \rho_{\vec{yx}} =
(\mu_+ - \mu_-)(1 - \xi(x)\xi(y))$. -/
theorem edgeDrift_add_symm {V : Type*} {G : SimpleGraph V} (μ_neg μ_pos : ℝ) (ξ : V → ℝ)
    (d : G.Dart) :
    edgeDrift μ_neg μ_pos ξ d + edgeDrift μ_neg μ_pos ξ d.symm =
      (μ_pos - μ_neg) * (1 - ξ d.fst * ξ d.snd) := by
  simp only [edgeDrift, kindProb, unkindProb, SimpleGraph.Dart.symm_toProd, Prod.fst_swap,
    Prod.snd_swap]; ring

private theorem one_sub_mul_nonneg {a b : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    (hb : b ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ 1 - a * b := by
  have hident : 2 * (1 - a * b) = (1 - a) * (1 + b) + (1 + a) * (1 - b) := by ring
  nlinarith [ha.1, ha.2, hb.1, hb.2]

/-- When $\mu_- \le \mu_+$ and endpoint beliefs lie in $[-1, 1]$, $\rho_{\vec{xy}} + \rho_{\vec{yx}}
\ge 0$. -/
theorem edgeDrift_add_symm_nonneg {V : Type*} {G : SimpleGraph V} {μ_neg μ_pos : ℝ} {ξ : V → ℝ}
    {d : G.Dart} (hμ : μ_neg ≤ μ_pos) (h₁ : ξ d.fst ∈ Set.Icc (-1 : ℝ) 1)
    (h₂ : ξ d.snd ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ edgeDrift μ_neg μ_pos ξ d + edgeDrift μ_neg μ_pos ξ d.symm := by
  rw [edgeDrift_add_symm]
  exact mul_nonneg (sub_nonneg.mpr hμ) (one_sub_mul_nonneg h₁ h₂)

/-- Undirected edge disagreement $1 - \xi(x)\xi(y)$ lifted symmetrically to `Sym2 V`. -/
def edgeDisagreement {V : Type*} (ξ : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y ↦ 1 - ξ x * ξ y, fun x y ↦ by ring⟩

/-- Evaluation of `edgeDisagreement` on an unordered pair $s(x, y)$. -/
@[simp] theorem edgeDisagreement_mk {V : Type*} (ξ : V → ℝ) (x y : V) :
    edgeDisagreement ξ s(x, y) = 1 - ξ x * ξ y := rfl

/-- For $[-1, 1]$-valued configurations, `edgeDisagreement ξ e` is nonnegative on every pair $e$. -/
theorem edgeDisagreement_nonneg {V : Type*} {ξ : V → ℝ} (hξ : ∀ x, ξ x ∈ Set.Icc (-1 : ℝ) 1)
    (e : Sym2 V) : 0 ≤ edgeDisagreement ξ e := by
  induction e using Sym2.ind with | _ x y => exact one_sub_mul_nonneg (hξ x) (hξ y)

/-- Total undirected edge disagreement $\sum_{xy \in E} (1 - \xi(x)\xi(y))$ over $G$. -/
noncomputable def edgeDisagreementSum {V : Type*} (G : SimpleGraph V) (ξ : V → ℝ) : ℝ :=
  ∑' e : G.edgeSet, edgeDisagreement ξ e.1

/-- Definitional unfolding of `edgeDisagreementSum`. -/
theorem edgeDisagreementSum_def {V : Type*} (G : SimpleGraph V) (ξ : V → ℝ) :
    edgeDisagreementSum G ξ = ∑' e : G.edgeSet, edgeDisagreement ξ e.1 := rfl

/-- On a finite graph with decidable adjacency, `edgeDisagreementSum` agrees with the finite sum
over `G.edgeFinset`. -/
@[simp] theorem edgeDisagreementSum_eq_sum_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ξ : V → ℝ) :
    edgeDisagreementSum G ξ = ∑ e ∈ G.edgeFinset, edgeDisagreement ξ e := by
  have _ : Finite G.edgeSet := edgeSet_finite G
  rw [edgeDisagreementSum, tsum_fintype]
  exact (Finset.sum_subtype G.edgeFinset (fun _ ↦ G.mem_edgeFinset) (edgeDisagreement ξ)).symm

/-- Total edge disagreement is nonnegative for $[-1, 1]$-valued configurations. -/
theorem edgeDisagreementSum_nonneg {V : Type*} [Finite V] (G : SimpleGraph V) {ξ : V → ℝ}
    (hξ : ∀ x, ξ x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ edgeDisagreementSum G ξ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [edgeDisagreementSum, tsum_fintype]
  exact Finset.sum_nonneg fun e _ ↦ edgeDisagreement_nonneg hξ e.1

/-- Any single adjacent pair $x \sim y$ bounds `edgeDisagreementSum` from below on $[-1, 1]^V$. -/
theorem one_sub_mul_le_edgeDisagreementSum {V : Type*} [Finite V] {G : SimpleGraph V} {ξ : V → ℝ}
    (hξ : ∀ z, ξ z ∈ Set.Icc (-1 : ℝ) 1) {x y : V} (hadj : G.Adj x y) :
    1 - ξ x * ξ y ≤ edgeDisagreementSum G ξ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [edgeDisagreementSum, tsum_fintype]
  let e₀ : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
  simpa [e₀] using Finset.single_le_sum (fun e _ ↦ edgeDisagreement_nonneg hξ e.1)
    (Finset.mem_univ e₀)

/-- Double-counting darts by undirected edges: $2 \sum_{xy \in E} (1 - \xi(x)\xi(y)) =
\sum_{\vec{xy}} (1 - \xi(x)\xi(y))$. -/
theorem two_mul_edgeDisagreementSum_eq_tsum_dart {V : Type*} [Finite V] (G : SimpleGraph V)
    (ξ : V → ℝ) :
    2 * edgeDisagreementSum G ξ = ∑' d : G.Dart, (1 - ξ d.fst * ξ d.snd) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [edgeDisagreementSum, tsum_fintype, tsum_fintype]
  let proj : G.Dart → G.edgeSet := fun d ↦ ⟨d.edge, d.edge_mem⟩
  rw [(Finset.sum_fiberwise_of_maps_to (g := proj) (fun _ _ ↦ Finset.mem_univ _) _).symm,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    let d₁ : G.Dart := ⟨(x, y), G.mem_edgeSet.mp he⟩
    have hfilter :
        Finset.univ.filter (fun d : G.Dart ↦ proj d = ⟨s(x, y), he⟩) = {d₁, d₁.symm} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj, Subtype.mk.injEq,
        Finset.mem_insert, Finset.mem_singleton]
      exact SimpleGraph.dart_edge_eq_iff d d₁
    rw [hfilter, Finset.sum_pair d₁.symm_ne.symm]
    simp only [d₁, SimpleGraph.Dart.symm_toProd, Prod.fst_swap, Prod.snd_swap, edgeDisagreement_mk]
    ring

/-- Total instantaneous aggregate-kindness drift $\sum_{\vec{xy}} \rho_{\vec{xy}}$ over $G$. -/
noncomputable def totalDrift {V : Type*} (G : SimpleGraph V) (μ_neg μ_pos : ℝ)
    (ξ : V → ℝ) : ℝ := ∑' d : G.Dart, edgeDrift μ_neg μ_pos ξ d

/-- Definitional unfolding of `totalDrift`. -/
theorem totalDrift_def {V : Type*} (G : SimpleGraph V) (μ_neg μ_pos : ℝ)
    (ξ : V → ℝ) : totalDrift G μ_neg μ_pos ξ = ∑' d : G.Dart, edgeDrift μ_neg μ_pos ξ d := rfl

/-- Symmetrized drift identity: $\sum_{\vec{xy}} \rho_{\vec{xy}} = (\mu_+ - \mu_-) \sum_{xy \in E}
(1 - \xi(x)\xi(y))$. -/
theorem totalDrift_eq_sub_mul_edgeDisagreementSum {V : Type*} [Finite V] (G : SimpleGraph V)
    (μ_neg μ_pos : ℝ) (ξ : V → ℝ) :
    totalDrift G μ_neg μ_pos ξ = (μ_pos - μ_neg) * edgeDisagreementSum G ξ := by
  let _ : Fintype V := Fintype.ofFinite V
  have h2 : 2 * totalDrift G μ_neg μ_pos ξ = 2 * ((μ_pos - μ_neg) * edgeDisagreementSum G ξ) := by
    rw [totalDrift, two_mul_tsum_dart_eq_tsum_add_symm]
    simp_rw [edgeDrift_add_symm, tsum_mul_left, ← two_mul_edgeDisagreementSum_eq_tsum_dart]; ring
  linarith

/-- Submartingale drift sign: when $\mu_- \le \mu_+$ and $\xi \in [-1, 1]^V$, `totalDrift ≥ 0`. -/
theorem totalDrift_nonneg {V : Type*} [Finite V] (G : SimpleGraph V) {μ_neg μ_pos : ℝ}
    {ξ : V → ℝ} (hμ : μ_neg ≤ μ_pos) (hξ : ∀ x, ξ x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ totalDrift G μ_neg μ_pos ξ := by
  rw [totalDrift_eq_sub_mul_edgeDisagreementSum]
  exact mul_nonneg (sub_nonneg.mpr hμ) (edgeDisagreementSum_nonneg G hξ)

/-! ### Connected-graph configuration drift bounds -/

private theorem exists_adj_of_walk {V : Type*} {G : SimpleGraph V} {P : V → Prop} {x y : V}
    (w : G.Walk x y) (hx : P x) (hy : ¬ P y) : ∃ u v : V, G.Adj u v ∧ P u ∧ ¬ P v := by
  induction w with
  | nil => exact (hy hx).elim
  | @cons a b _ hab _ ih => by_cases hb : P b; exacts [ih hb hy, ⟨a, b, hab, hx, hb⟩]

private theorem exists_adj_of_connected {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (x : V) : ∃ y : V, G.Adj x y := by
  obtain ⟨z, hz⟩ := exists_ne x
  obtain ⟨w⟩ := hG.preconnected x z
  cases w with
  | nil => exact (hz.symm rfl).elim
  | @cons _ y _ hadj _ => exact ⟨y, hadj⟩

private theorem exists_adj_mul_le_of_interval {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {ξ : V → ℝ} (hξ : ∀ x, ξ x ∈ Set.Icc (-1 : ℝ) 1) {a b : ℝ}
    (ha₀ : a ≤ 0) (hb₀ : 0 ≤ b) (hab : -b ≤ a) (hu : ∃ u : V, ξ u < b) (hv : ∃ v : V, a < ξ v) :
    ∃ x y : V, G.Adj x y ∧ ξ x * ξ y ≤ b := by
  by_cases hmid : ∃ z : V, ξ z ∈ Set.Icc a b
  · obtain ⟨z, hz₁, hz₂⟩ := hmid
    obtain ⟨w, hzw⟩ := exists_adj_of_connected hG z
    have habs_z : |ξ z| ≤ b := abs_le.mpr ⟨by linarith, hz₂⟩
    have habs_w : |ξ w| ≤ 1 := abs_le.mpr ⟨(hξ w).1, (hξ w).2⟩
    exact ⟨z, w, hzw, (le_abs_self _).trans ((abs_mul (ξ z) (ξ w)).trans_le
      ((mul_le_mul habs_z habs_w (abs_nonneg _) hb₀).trans_eq (mul_one b)))⟩
  · simp only [Set.mem_Icc, not_exists, not_and, not_le] at hmid
    obtain ⟨u, hu_lt⟩ := hu
    obtain ⟨v, hv_gt⟩ := hv
    have hu_low : ξ u < a := by by_contra hge; linarith [hmid u (not_lt.mp hge)]
    have hv_high : b < ξ v := hmid v (le_of_lt hv_gt)
    obtain ⟨w⟩ := hG.preconnected u v
    obtain ⟨x, y, hadj, hx, hy⟩ :=
      exists_adj_of_walk (P := fun z ↦ ξ z < a) w hu_low (not_lt.mpr (by linarith))
    exact ⟨x, y, hadj, by nlinarith [hmid y (not_lt.mp hy)]⟩

/-- Symmetric separation neighbor bound: on a nontrivial connected graph, if $\delta \le 1$ and a
$[-1, 1]$-valued configuration takes values both below $1 - \delta$ and above $-1 + \delta$, some
adjacent pair satisfies $\xi(x)\xi(y) \le 1 - \delta$. -/
theorem exists_adj_mul_le_one_sub_of_exists_lt_of_exists_gt {V : Type*} [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {ξ : V → ℝ}
    (hξ : ∀ x, ξ x ∈ Set.Icc (-1 : ℝ) 1) {δ : ℝ} (hδ₁ : δ ≤ 1)
    (hu : ∃ u : V, ξ u < 1 - δ) (hv : ∃ v : V, -1 + δ < ξ v) :
    ∃ x y : V, G.Adj x y ∧ ξ x * ξ y ≤ 1 - δ :=
  exists_adj_mul_le_of_interval hG hξ (by linarith) (by linarith) (by linarith) hu hv

/-- Symmetric separation disagreement bound: under the hypotheses of
`exists_adj_mul_le_one_sub_of_exists_lt_of_exists_gt`, `edgeDisagreementSum G ξ ≥ δ`. -/
theorem le_edgeDisagreementSum_of_exists_lt_of_exists_gt {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {ξ : V → ℝ}
    (hξ : ∀ x, ξ x ∈ Set.Icc (-1 : ℝ) 1) {δ : ℝ} (hδ₁ : δ ≤ 1)
    (hu : ∃ u : V, ξ u < 1 - δ) (hv : ∃ v : V, -1 + δ < ξ v) :
    δ ≤ edgeDisagreementSum G ξ := by
  obtain ⟨x, y, hadj, hmul⟩ :=
    exists_adj_mul_le_one_sub_of_exists_lt_of_exists_gt hG hξ hδ₁ hu hv
  linarith [one_sub_mul_le_edgeDisagreementSum hξ hadj]

/-- Connected-graph drift bound on $[- \varepsilon |V|, (1 - \varepsilon)|V|]$: if $0 < \varepsilon
\le 1/2$ and `configSum ξ` lies in $[- \varepsilon |V|, (1 - \varepsilon)|V|]$, then $G$ contains
adjacent vertices $x \sim y$ with $\xi(x)\xi(y) \le 1 - \varepsilon$. -/
theorem exists_adj_mul_le_one_sub_of_configSum_mem_Icc {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {ξ : V → ℝ}
    (hξ : ∀ x, ξ x ∈ Set.Icc (-1 : ℝ) 1) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hlo : -ε * (Fintype.card V : ℝ) ≤ configSum ξ)
    (hhi : configSum ξ ≤ (1 - ε) * (Fintype.card V : ℝ)) :
    ∃ x y : V, G.Adj x y ∧ ξ x * ξ y ≤ 1 - ε := by
  by_cases hmid : ∃ z : V, ξ z ∈ Set.Icc (-ε) (1 - ε)
  · obtain ⟨z, hz₁, hz₂⟩ := hmid
    obtain ⟨w, hzw⟩ := exists_adj_of_connected hG z
    have habs_z : |ξ z| ≤ 1 - ε := abs_le.mpr ⟨by linarith, hz₂⟩
    have habs_w : |ξ w| ≤ 1 := abs_le.mpr ⟨(hξ w).1, (hξ w).2⟩
    exact ⟨z, w, hzw, (le_abs_self _).trans ((abs_mul (ξ z) (ξ w)).trans_le
      ((mul_le_mul habs_z habs_w (abs_nonneg _) (by linarith)).trans_eq (mul_one _)))⟩
  · simp only [Set.mem_Icc, not_exists, not_and, not_le] at hmid
    have hu : ∃ u : V, ξ u < 1 - ε := by
      by_contra hall; push Not at hall
      have hgt : ∑ _z : V, (1 - ε) < ∑ z : V, ξ z := Finset.sum_lt_sum_of_nonempty
        Finset.univ_nonempty fun z _ ↦ hmid z (by linarith [hall z])
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hgt
      linarith [configSum_def ξ]
    have hv : ∃ v : V, -ε < ξ v := by
      by_contra hall; push Not at hall
      have hall_lt : ∀ z : V, ξ z < -ε := fun z ↦
        lt_of_le_of_ne (hall z) fun heq ↦ absurd (by linarith : ξ z ≤ 1 - ε)
          (not_le.mpr (hmid z (by linarith)))
      have hlt : ∑ z : V, ξ z < ∑ _z : V, (-ε) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z _ ↦ hall_lt z
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
      linarith [configSum_def ξ]
    exact exists_adj_mul_le_of_interval hG hξ (by linarith) (by linarith) (by linarith) hu hv

/-- Total disagreement lower bound on $[- \varepsilon |V|, (1 - \varepsilon)|V|]$: under the
hypotheses of `exists_adj_mul_le_one_sub_of_configSum_mem_Icc`, `edgeDisagreementSum G ξ ≥ ε`. -/
theorem le_edgeDisagreementSum_of_configSum_mem_Icc {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {ξ : V → ℝ}
    (hξ : ∀ x, ξ x ∈ Set.Icc (-1 : ℝ) 1) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hlo : -ε * (Fintype.card V : ℝ) ≤ configSum ξ)
    (hhi : configSum ξ ≤ (1 - ε) * (Fintype.card V : ℝ)) :
    ε ≤ edgeDisagreementSum G ξ := by
  obtain ⟨x, y, hadj, hmul⟩ :=
    exists_adj_mul_le_one_sub_of_configSum_mem_Icc hG hξ hε₀ hε₁ hlo hhi
  linarith [one_sub_mul_le_edgeDisagreementSum hξ hadj]

/-! ### Exponential tilt, derivatives at $c = 1$, and uniform supermartingale bound -/

/-- Oriented-edge exponential-martingale tilt
$\phi_{\vec{xy}}(c) = (1/2 + \xi(x)/2)c^{-\mu_+(1-\xi(y))} +
(1/2 - \xi(x)/2)c^{\mu_-(1+\xi(y))} - 1$. -/
noncomputable def edgeExpTilt {V : Type*} {G : SimpleGraph V} (μ_neg μ_pos : ℝ) (ξ : V → ℝ)
    (d : G.Dart) (c : ℝ) : ℝ :=
  kindProb (ξ d.fst) * c ^ (-μ_pos * (1 - ξ d.snd)) +
    unkindProb (ξ d.fst) * c ^ (μ_neg * (1 + ξ d.snd)) - 1

/-- Total exponential-martingale tilt $\Phi(c) = \sum_{\vec{xy}} \phi_{\vec{xy}}(c)$ over $G$. -/
noncomputable def totalExpTilt {V : Type*} (G : SimpleGraph V) (μ_neg μ_pos : ℝ)
    (ξ : V → ℝ) (c : ℝ) : ℝ := ∑' d : G.Dart, edgeExpTilt μ_neg μ_pos ξ d c

/-- Definitional unfolding of `edgeExpTilt`. -/
theorem edgeExpTilt_def {V : Type*} {G : SimpleGraph V} (μ_neg μ_pos : ℝ) (ξ : V → ℝ)
    (d : G.Dart) (c : ℝ) :
    edgeExpTilt μ_neg μ_pos ξ d c =
      kindProb (ξ d.fst) * c ^ (-μ_pos * (1 - ξ d.snd)) +
        unkindProb (ξ d.fst) * c ^ (μ_neg * (1 + ξ d.snd)) - 1 := rfl

/-- Definitional unfolding of `totalExpTilt`. -/
theorem totalExpTilt_def {V : Type*} (G : SimpleGraph V) (μ_neg μ_pos : ℝ)
    (ξ : V → ℝ) (c : ℝ) :
    totalExpTilt G μ_neg μ_pos ξ c = ∑' d : G.Dart, edgeExpTilt μ_neg μ_pos ξ d c := rfl

/-- At $c = 1$, every oriented-edge exponential tilt vanishes. -/
@[simp] theorem edgeExpTilt_one {V : Type*} {G : SimpleGraph V} (μ_neg μ_pos : ℝ) (ξ : V → ℝ)
    (d : G.Dart) : edgeExpTilt μ_neg μ_pos ξ d 1 = 0 := by
  simp only [edgeExpTilt, Real.one_rpow, mul_one, kindProb_add_unkindProb, sub_self]

/-- At $c = 1$, the total exponential tilt $\Phi(1)$ vanishes. -/
@[simp] theorem totalExpTilt_one {V : Type*} (G : SimpleGraph V) (μ_neg μ_pos : ℝ)
    (ξ : V → ℝ) : totalExpTilt G μ_neg μ_pos ξ 1 = 0 := by simp [totalExpTilt]

/-- Multiplicative factorization of the expected jump of $c^{-X}$ along $d$ for $c > 0$. -/
theorem expected_rpow_jump_eq_mul_edgeExpTilt {V : Type*} {G : SimpleGraph V} (μ_neg μ_pos : ℝ)
    (ξ : V → ℝ) (d : G.Dart) {c : ℝ} (hc : 0 < c) (X : ℝ) :
    kindProb (ξ d.fst) * c ^ (-X - μ_pos * (1 - ξ d.snd)) +
        unkindProb (ξ d.fst) * c ^ (-X + μ_neg * (1 + ξ d.snd)) - c ^ (-X) =
      c ^ (-X) * edgeExpTilt μ_neg μ_pos ξ d c := by
  rw [sub_eq_add_neg (-X), Real.rpow_add hc, ← neg_mul, Real.rpow_add hc (-X), edgeExpTilt]; ring

private theorem hasDerivAt_rpow_one (w : ℝ) : HasDerivAt (fun c : ℝ ↦ c ^ w) w 1 := by
  simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := w) (Or.inl one_ne_zero)

/-- Derivative of a single oriented-edge exponential tilt at $c = 1$ equals `-edgeDrift`. -/
theorem hasDerivAt_edgeExpTilt_one {V : Type*} {G : SimpleGraph V} (μ_neg μ_pos : ℝ) (ξ : V → ℝ)
    (d : G.Dart) :
    HasDerivAt (edgeExpTilt μ_neg μ_pos ξ d) (-edgeDrift μ_neg μ_pos ξ d) 1 := by
  have h₁ := (hasDerivAt_rpow_one (-μ_pos * (1 - ξ d.snd))).const_mul (kindProb (ξ d.fst))
  have h₂ := (hasDerivAt_rpow_one (μ_neg * (1 + ξ d.snd))).const_mul (unkindProb (ξ d.fst))
  unfold edgeExpTilt
  convert (h₁.fun_add h₂).sub_const 1 using 1
  simp only [edgeDrift]; ring

/-- Derivative of $\phi_{\vec{xy}}(c) + \phi_{\vec{yx}}(c)$ at $c = 1$ equals
$-(\mu_+ - \mu_-)(1 - \xi(x)\xi(y))$. -/
theorem hasDerivAt_edgeExpTilt_add_symm_one {V : Type*} {G : SimpleGraph V} (μ_neg μ_pos : ℝ)
    (ξ : V → ℝ) (d : G.Dart) :
    HasDerivAt (fun c ↦ edgeExpTilt μ_neg μ_pos ξ d c + edgeExpTilt μ_neg μ_pos ξ d.symm c)
      (-(μ_pos - μ_neg) * (1 - ξ d.fst * ξ d.snd)) 1 := by
  convert (hasDerivAt_edgeExpTilt_one μ_neg μ_pos ξ d).fun_add
    (hasDerivAt_edgeExpTilt_one μ_neg μ_pos ξ d.symm) using 1
  linarith [edgeDrift_add_symm μ_neg μ_pos ξ d]

/-- Derivative of the total exponential tilt $\Phi(c)$ at $c = 1$ equals `-totalDrift`. -/
theorem hasDerivAt_totalExpTilt_one {V : Type*} [Finite V] (G : SimpleGraph V) (μ_neg μ_pos : ℝ)
    (ξ : V → ℝ) :
    HasDerivAt (totalExpTilt G μ_neg μ_pos ξ) (-totalDrift G μ_neg μ_pos ξ) 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hfun : totalExpTilt G μ_neg μ_pos ξ =
      fun c ↦ ∑ d : G.Dart, edgeExpTilt μ_neg μ_pos ξ d c := funext fun _ ↦ tsum_fintype _
  have hval : -totalDrift G μ_neg μ_pos ξ = ∑ d : G.Dart, -edgeDrift μ_neg μ_pos ξ d := by
    rw [totalDrift, tsum_fintype, Finset.sum_neg_distrib]
  rw [hfun, hval]
  exact HasDerivAt.fun_sum fun d _ ↦ hasDerivAt_edgeExpTilt_one μ_neg μ_pos ξ d

/-- On $[- \varepsilon |V|, (1 - \varepsilon)|V|]$ with $\mu_- \le \mu_+$, $\Phi'(1) \le
-(\mu_+ - \mu_-)\varepsilon$ (hence $\Phi'(1) < 0$ when $\mu_- < \mu_+$). -/
theorem deriv_totalExpTilt_one_le_neg_sub_mul {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {μ_neg μ_pos : ℝ} (hμ : μ_neg ≤ μ_pos) {ξ : V → ℝ}
    (hξ : ∀ x, ξ x ∈ Set.Icc (-1 : ℝ) 1) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hlo : -ε * (Fintype.card V : ℝ) ≤ configSum ξ)
    (hhi : configSum ξ ≤ (1 - ε) * (Fintype.card V : ℝ)) :
    deriv (totalExpTilt G μ_neg μ_pos ξ) 1 ≤ -(μ_pos - μ_neg) * ε := by
  rw [(hasDerivAt_totalExpTilt_one G μ_neg μ_pos ξ).deriv,
    totalDrift_eq_sub_mul_edgeDisagreementSum]
  nlinarith [le_edgeDisagreementSum_of_configSum_mem_Icc hG hξ hε₀ hε₁ hlo hhi]

private theorem exp_neg_sub_one_le_quad {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) - 1 ≤ -z + z ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hd : ∀ t : ℝ, HasDerivAt f (-1 + t + Real.exp (-t)) t := fun t ↦ by
    have h₁ : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have h₂ : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    have h₃ : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      convert (hasDerivAt_id' t).fun_neg.exp using 1; ring
    convert (h₁.fun_add h₂).fun_sub h₃ using 1; ring
  have hmono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t _ ↦ by
      rw [(hd t).deriv]; linarith [Real.add_one_le_exp (-t)]
  have h0 : f 0 ≤ f z := hmono (Set.mem_Ici.mpr le_rfl) hz hz
  simp only [f, neg_zero, Real.exp_zero] at h0; linarith

private theorem exp_sub_one_le_quad_of_mem_Icc {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    Real.exp z - 1 ≤ z + z ^ 2 :=
  by linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (abs_le.mpr ⟨by linarith, hz₁⟩))).2]

private theorem mul_sq_one_sub_sq_le {μ x y : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    (1 + x) * μ ^ 2 * (1 - y) ^ 2 ≤ 2 * (1 + x) * (1 - y) := by
  have hμsq : μ ^ 2 ≤ 1 := by nlinarith [hμ.1, hμ.2]
  have hnn : 0 ≤ (1 + x) * (1 - y) := mul_nonneg (by linarith [hx.1]) (by linarith [hy.2])
  have heq : (1 + x) * μ ^ 2 * (1 - y) ^ 2 = ((1 + x) * (1 - y)) * (μ ^ 2 * (1 - y)) := by ring
  exact (heq.trans_le (mul_le_mul_of_nonneg_left
    (by nlinarith [hy.1, hy.2] : μ ^ 2 * (1 - y) ≤ 2) hnn)).trans_eq (by ring)

private theorem log_tilt_coeff_nonneg {μ_neg μ_pos c : ℝ} (hc₁ : 1 < c)
    (hc₂ : c ≤ Real.exp ((μ_pos - μ_neg) / 3)) :
    0 ≤ Real.log c * ((μ_pos - μ_neg) - 3 * Real.log c) := by
  have hlog_pos : 0 < Real.log c := Real.log_pos hc₁
  have hlog_le : Real.log c ≤ (μ_pos - μ_neg) / 3 := by
    simpa [Real.log_exp] using Real.log_le_log (by linarith) hc₂
  exact mul_nonneg hlog_pos.le (by linarith)

private theorem single_edgeExpTilt_le_quad {μ_neg μ_pos u c x y : ℝ} (hc₀ : 0 < c)
    (hu : u = Real.log c) (hu₀ : 0 < u) (hu_third : u ≤ 1 / 3)
    (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    kindProb x * c ^ (-μ_pos * (1 - y)) + unkindProb x * c ^ (μ_neg * (1 + y)) - 1 ≤
      kindProb x * (-(u * μ_pos * (1 - y)) + (u * μ_pos * (1 - y)) ^ 2 / 2) +
        unkindProb x * (u * μ_neg * (1 + y) + (u * μ_neg * (1 + y)) ^ 2) := by
  have hz₁_nn : 0 ≤ u * μ_pos * (1 - y) :=
    mul_nonneg (mul_nonneg hu₀.le hμ_pos.1) (sub_nonneg.mpr hy.2)
  have hz₂_nn : 0 ≤ u * μ_neg * (1 + y) :=
    mul_nonneg (mul_nonneg hu₀.le hμ_neg.1) (by linarith [hy.1])
  have hp : u * μ_neg ≤ 1 / 3 :=
    (mul_le_mul_of_nonneg_left hμ_neg.2 hu₀.le).trans (by linarith)
  have hz₂_le : u * μ_neg * (1 + y) ≤ 1 :=
    (mul_le_mul hp (by linarith [hy.2] : 1 + y ≤ 2) (by linarith [hy.1]) (by norm_num)).trans
      (by norm_num)
  have hr₁ : c ^ (-μ_pos * (1 - y)) = Real.exp (-(u * μ_pos * (1 - y))) := by
    rw [Real.rpow_def_of_pos hc₀, ← hu]; congr 1; ring
  have hr₂ : c ^ (μ_neg * (1 + y)) = Real.exp (u * μ_neg * (1 + y)) := by
    rw [Real.rpow_def_of_pos hc₀, ← hu]; congr 1; ring
  have hrew : kindProb x * Real.exp (-(u * μ_pos * (1 - y))) +
      unkindProb x * Real.exp (u * μ_neg * (1 + y)) - 1 =
      kindProb x * (Real.exp (-(u * μ_pos * (1 - y))) - 1) +
      unkindProb x * (Real.exp (u * μ_neg * (1 + y)) - 1) := by
    simp only [kindProb, unkindProb]; ring
  rw [hr₁, hr₂, hrew]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (exp_neg_sub_one_le_quad hz₁_nn) (kindProb_nonneg hx))
    (mul_le_mul_of_nonneg_left (exp_sub_one_le_quad_of_mem_Icc hz₂_nn hz₂_le)
      (unkindProb_nonneg hx))

/-- Uniform symmetric-pair quadratic-exponential bound: for $\mu_-, \mu_+ \in [0, 1]$,
$\xi \in [-1, 1]^V$, and $1 < c \le \exp((\mu_+ - \mu_-)/3)$, $\phi_{\vec{xy}}(c) +
\phi_{\vec{yx}}(c) \le -\ln c \cdot ((\mu_+ - \mu_-) - 3 \ln c)(1 - \xi(x)\xi(y))$. -/
theorem edgeExpTilt_add_symm_le {V : Type*} {G : SimpleGraph V} {μ_neg μ_pos : ℝ}
    (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    {ξ : V → ℝ} (hξ : ∀ x, ξ x ∈ Set.Icc (-1 : ℝ) 1) (d : G.Dart) {c : ℝ}
    (hc₁ : 1 < c) (hc₂ : c ≤ Real.exp ((μ_pos - μ_neg) / 3)) :
    edgeExpTilt μ_neg μ_pos ξ d c + edgeExpTilt μ_neg μ_pos ξ d.symm c ≤
      -Real.log c * ((μ_pos - μ_neg) - 3 * Real.log c) * (1 - ξ d.fst * ξ d.snd) := by
  have hc₀ : 0 < c := by linarith
  let u : ℝ := Real.log c
  have hu₀ : 0 < u := Real.log_pos hc₁
  have hu_le : u ≤ (μ_pos - μ_neg) / 3 := by simpa [u, Real.log_exp] using Real.log_le_log hc₀ hc₂
  have hu_third : u ≤ 1 / 3 := by linarith [hμ_neg.1, hμ_pos.2]
  have ha := hξ d.fst; have hb := hξ d.snd
  have hd₁ := single_edgeExpTilt_le_quad hc₀ (rfl : u = Real.log c) hu₀ hu_third hμ_neg hμ_pos ha hb
  have hd₂ := single_edgeExpTilt_le_quad hc₀ (rfl : u = Real.log c) hu₀ hu_third hμ_neg hμ_pos hb ha
  have hna : -ξ d.fst ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hnb : -ξ d.snd ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hq₁ := mul_le_mul_of_nonneg_left (mul_sq_one_sub_sq_le hμ_pos ha hb) (sq_nonneg u)
  have hq₂ := mul_le_mul_of_nonneg_left (mul_sq_one_sub_sq_le hμ_neg hna hnb) (sq_nonneg u)
  have hq₃ := mul_le_mul_of_nonneg_left (mul_sq_one_sub_sq_le hμ_pos hb ha) (sq_nonneg u)
  have hq₄ := mul_le_mul_of_nonneg_left (mul_sq_one_sub_sq_le hμ_neg hnb hna) (sq_nonneg u)
  change edgeExpTilt μ_neg μ_pos ξ d c ≤ _ at hd₁
  change edgeExpTilt μ_neg μ_pos ξ d.symm c ≤ _ at hd₂
  simp only [kindProb, unkindProb] at hd₁ hd₂
  exact (add_le_add hd₁ hd₂).trans (by linarith)

/-- For $1 < c \le \exp((\mu_+ - \mu_-)/3)$, $\phi_{\vec{xy}}(c) + \phi_{\vec{yx}}(c) \le 0$ on
every edge. -/
theorem edgeExpTilt_add_symm_nonpos {V : Type*} {G : SimpleGraph V} {μ_neg μ_pos : ℝ}
    (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    {ξ : V → ℝ} (hξ : ∀ x, ξ x ∈ Set.Icc (-1 : ℝ) 1) (d : G.Dart) {c : ℝ}
    (hc₁ : 1 < c) (hc₂ : c ≤ Real.exp ((μ_pos - μ_neg) / 3)) :
    edgeExpTilt μ_neg μ_pos ξ d c + edgeExpTilt μ_neg μ_pos ξ d.symm c ≤ 0 := by
  refine (edgeExpTilt_add_symm_le hμ_neg hμ_pos hξ d hc₁ hc₂).trans ?_
  linarith [mul_nonneg (log_tilt_coeff_nonneg hc₁ hc₂) (one_sub_mul_nonneg (hξ d.fst) (hξ d.snd))]

/-- Uniform total-tilt bound: for $\mu_-, \mu_+ \in [0, 1]$, $\xi \in [-1, 1]^V$, and
$1 < c \le \exp((\mu_+ - \mu_-)/3)$ (independent of $|V|$ and $G$),
$\Phi(c) \le -\ln c \cdot ((\mu_+ - \mu_-) - 3 \ln c) \sum_{xy \in E} (1 - \xi(x)\xi(y))$. -/
theorem totalExpTilt_le_neg_mul_edgeDisagreementSum {V : Type*} [Finite V] (G : SimpleGraph V)
    {μ_neg μ_pos : ℝ} (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    {ξ : V → ℝ} (hξ : ∀ x, ξ x ∈ Set.Icc (-1 : ℝ) 1) {c : ℝ}
    (hc₁ : 1 < c) (hc₂ : c ≤ Real.exp ((μ_pos - μ_neg) / 3)) :
    totalExpTilt G μ_neg μ_pos ξ c ≤
      -Real.log c * ((μ_pos - μ_neg) - 3 * Real.log c) * edgeDisagreementSum G ξ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have h2 : 2 * totalExpTilt G μ_neg μ_pos ξ c ≤
      2 * (-Real.log c * ((μ_pos - μ_neg) - 3 * Real.log c) * edgeDisagreementSum G ξ) := by
    rw [totalExpTilt, two_mul_tsum_dart_eq_tsum_add_symm, tsum_fintype]
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset G.Dart)) fun d _ ↦
      edgeExpTilt_add_symm_le hμ_neg hμ_pos hξ d hc₁ hc₂
    have hd := two_mul_edgeDisagreementSum_eq_tsum_dart G ξ
    rw [tsum_fintype] at hd; rw [← Finset.mul_sum, ← hd] at hle; linarith
  linarith

/-- Uniform supermartingale tilt sign: for any $\xi \in [-1, 1]^V$ on any finite graph $G$ and any
$1 < c \le \exp((\mu_+ - \mu_-)/3)$, $\Phi(c) \le 0$. -/
theorem totalExpTilt_nonpos {V : Type*} [Finite V] (G : SimpleGraph V)
    {μ_neg μ_pos : ℝ} (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    {ξ : V → ℝ} (hξ : ∀ x, ξ x ∈ Set.Icc (-1 : ℝ) 1) {c : ℝ}
    (hc₁ : 1 < c) (hc₂ : c ≤ Real.exp ((μ_pos - μ_neg) / 3)) :
    totalExpTilt G μ_neg μ_pos ξ c ≤ 0 := by
  refine (totalExpTilt_le_neg_mul_edgeDisagreementSum G hμ_neg hμ_pos hξ hc₁ hc₂).trans ?_
  linarith [mul_nonneg (log_tilt_coeff_nonneg hc₁ hc₂) (edgeDisagreementSum_nonneg G hξ)]

/-! ### Logarithmic moment bounds for uniform $[-1, 1]$ initial beliefs -/

private theorem two_mul_lt_exp_sub_exp_neg {u : ℝ} (hu : 0 < u) :
    2 * u < Real.exp u - Real.exp (-u) := by
  let h : ℝ → ℝ := fun t ↦ Real.exp t - Real.exp (-t) - 2 * t
  have hderiv : ∀ t : ℝ, HasDerivAt h (Real.exp t + Real.exp (-t) - 2) t := fun t ↦ by
    have h₂ : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      convert (hasDerivAt_id' t).fun_neg.exp using 1; ring
    have h₃ : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by simpa using (hasDerivAt_id' t).const_mul 2
    convert ((Real.hasDerivAt_exp t).fun_sub h₂).fun_sub h₃ using 1; ring
  have hstrict : StrictMonoOn h (Set.Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) fun t ht ↦ by
      have ht_pos : 0 < t := by simpa [interior_Ici] using ht
      rw [(hderiv t).deriv]
      have hprod : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by rw [← Real.exp_add]; simp
      have hsq₁ : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [sq, ← Real.exp_add]; ring_nf
      have hsq₂ : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by rw [sq, ← Real.exp_add]; ring_nf
      have hpos_sq : 0 < (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 :=
        sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
      nlinarith
  have hlt := hstrict (Set.mem_Ici.mpr le_rfl) (le_of_lt hu) hu
  simp only [h, neg_zero, Real.exp_zero] at hlt; linarith

private theorem abs_exp_sub_sum_range_13 {x : ℝ} (hx : |x| ≤ 6) :
    |Real.exp x - ∑ m ∈ Finset.range 13, x ^ m / (m.factorial : ℝ)| ≤
      |x| ^ 13 / ((13 : ℕ).factorial : ℝ) * 2 := by
  have hnorm : ‖(x : ℂ)‖ / (13 : ℕ).succ ≤ 1 / 2 := by
    rw [Complex.norm_real]; change |x| / 14 ≤ 1 / 2; linarith
  have hcb := Complex.exp_bound' (x := (x : ℂ)) (n := 13) hnorm
  rw [Complex.norm_real] at hcb
  have hre : (Complex.exp x - ∑ m ∈ Finset.range 13, (x : ℂ) ^ m / (m.factorial : ℂ)).re =
      Real.exp x - ∑ m ∈ Finset.range 13, x ^ m / (m.factorial : ℝ) := by
    simp [Complex.exp_ofReal_re, ← Complex.ofReal_pow, Complex.div_natCast_re]
  exact hre ▸ (Complex.abs_re_le_norm _).trans hcb

private theorem exp_sub_exp_neg_le_two_mul_exp_sq_div_six {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u - Real.exp (-u) ≤ 2 * u * Real.exp (u ^ 2 / 6) := by
  by_cases hu6 : u ≤ 6
  · have habs_u : |u| ≤ 6 := abs_le.mpr ⟨by linarith, hu6⟩
    have hb_pos := (abs_sub_le_iff.mp (abs_exp_sub_sum_range_13 habs_u)).1
    have hb_neg := (abs_sub_le_iff.mp (abs_exp_sub_sum_range_13 (by rwa [abs_neg]))).2
    rw [abs_of_nonneg hu] at hb_pos; rw [abs_neg, abs_of_nonneg hu] at hb_neg
    have hmul_low := mul_le_mul_of_nonneg_left
      (Real.sum_le_exp_of_nonneg (x := u ^ 2 / 6) (by positivity) 7) (by linarith : 0 ≤ 2 * u)
    suffices hdiff : 0 ≤
        2 * u * (∑ j ∈ Finset.range 7, (u ^ 2 / 6) ^ j / (j.factorial : ℝ)) -
          ((∑ m ∈ Finset.range 13, u ^ m / (m.factorial : ℝ)) -
            (∑ m ∈ Finset.range 13, (-u) ^ m / (m.factorial : ℝ)) +
            4 * (u ^ 13 / ((13 : ℕ).factorial : ℝ))) by linarith
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring_nf; positivity
  · push Not at hu6
    have hexp_le : Real.exp u ≤ Real.exp (u ^ 2 / 6) := Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [Real.exp_pos (-u), Real.exp_pos (u ^ 2 / 6)]

/-- For every $c > 1$, the moment-generating ratio $(c^2 - 1)/(2c \ln c)$ strictly exceeds $1$. -/
theorem one_lt_sq_sub_one_div_two_mul_log {c : ℝ} (hc : 1 < c) :
    1 < (c ^ 2 - 1) / (2 * c * Real.log c) := by
  have hc₀ : 0 < c := by linarith
  have hu : 0 < Real.log c := Real.log_pos hc
  rw [one_lt_div (mul_pos (mul_pos (by norm_num) hc₀) hu)]
  have hexp_pos := two_mul_lt_exp_sub_exp_neg hu
  rw [Real.exp_log hc₀, Real.exp_neg, Real.exp_log hc₀] at hexp_pos
  have hmul := mul_lt_mul_of_pos_left hexp_pos hc₀
  have hrhs : c * (c - c⁻¹) = c ^ 2 - 1 := by field_simp
  linarith

/-- Explicit quantitative logarithmic moment bounds: for any $\varepsilon \in \mathbb{R}$ and any
$c$ satisfying $1 < c < \exp(3\varepsilon)$,
$1/2 < c/(2 \ln c) - 1/(2c \ln c) = (c^2 - 1)/(2c \ln c) < c^{\varepsilon/2}$. -/
theorem log_moment_bounds_of_lt_exp {ε c : ℝ} (hc₁ : 1 < c) (hc₂ : c < Real.exp (3 * ε)) :
    1 / 2 < c / (2 * Real.log c) - 1 / (2 * c * Real.log c) ∧
      c / (2 * Real.log c) - 1 / (2 * c * Real.log c) = (c ^ 2 - 1) / (2 * c * Real.log c) ∧
      (c ^ 2 - 1) / (2 * c * Real.log c) < c ^ (ε / 2) := by
  have hc₀ : 0 < c := by linarith
  have hu₀ : 0 < Real.log c := Real.log_pos hc₁
  have heq :
      c / (2 * Real.log c) - 1 / (2 * c * Real.log c) = (c ^ 2 - 1) / (2 * c * Real.log c) := by
    have hc_ne : c ≠ 0 := hc₀.ne'; have hlog_ne : Real.log c ≠ 0 := hu₀.ne'; field_simp
  refine ⟨by linarith [one_lt_sq_sub_one_div_two_mul_log hc₁], heq, ?_⟩
  let u : ℝ := Real.log c
  have hu_lt : u < 3 * ε := by simpa [u, Real.log_exp] using Real.log_lt_log hc₀ hc₂
  have hden : 0 < 2 * c * u := mul_pos (mul_pos (by norm_num) hc₀) hu₀
  have hsinh := exp_sub_exp_neg_le_two_mul_exp_sq_div_six hu₀.le
  rw [Real.exp_log hc₀, Real.exp_neg, Real.exp_log hc₀] at hsinh
  have hmul := mul_le_mul_of_nonneg_left hsinh hc₀.le
  have hlhs : c * (c - c⁻¹) = c ^ 2 - 1 := by field_simp
  have hdiv : (c ^ 2 - 1) / (2 * c * u) ≤ Real.exp (u ^ 2 / 6) := by rw [div_le_iff₀ hden]; linarith
  have hexp_lt : Real.exp (u ^ 2 / 6) < c ^ (ε / 2) := by
    rw [Real.rpow_def_of_pos hc₀]
    refine Real.exp_lt_exp.mpr ?_
    simpa [u, sq, mul_div_assoc] using mul_lt_mul_of_pos_left (by linarith : u / 6 < ε / 2) hu₀
  exact hdiv.trans_lt hexp_lt

/-- Filter-eventual logarithmic moment bounds as $c \to 1^+$: for $\varepsilon > 0$, for all
$c > 1$ sufficiently close to $1$,
$1/2 < c/(2 \ln c) - 1/(2c \ln c) = (c^2 - 1)/(2c \ln c) < c^{\varepsilon/2}$. -/
theorem eventually_nhdsWithin_Ioi_one_log_moment_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝[>] (1 : ℝ),
      1 / 2 < c / (2 * Real.log c) - 1 / (2 * c * Real.log c) ∧
        c / (2 * Real.log c) - 1 / (2 * c * Real.log c) = (c ^ 2 - 1) / (2 * c * Real.log c) ∧
        (c ^ 2 - 1) / (2 * c * Real.log c) < c ^ (ε / 2) := by
  have hev₁ : ∀ᶠ c in 𝓝[>] (1 : ℝ), 1 < c := self_mem_nhdsWithin
  have hev₂ : ∀ᶠ c in 𝓝[>] (1 : ℝ), c < Real.exp (3 * ε) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (Real.one_lt_exp_iff.mpr (by linarith)))
  exact (hev₁.and hev₂).mono fun c ⟨hc₁, hc₂⟩ ↦ log_moment_bounds_of_lt_exp hc₁ hc₂

end Papers.arxiv_2402_02579
