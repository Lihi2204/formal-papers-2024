module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiranjib Mukherjee, Konstantin Recke,
   "Coarse embeddability, $L^1$-compression and Percolations on General Graphs",
   arXiv:2406.04222, https://arxiv.org/abs/2406.04222. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.GroupTheory.AsymptoticRigidity.Defs
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
public import PaperLib.Probability.Percolation.GraphPercolation
public import PaperLib.Topology.Coarse.Maps
public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Regular

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Core Percolation, Kernel, Wall Space, and Compression Definitions

Core definitions and bridges for `arXiv:2406.04222v4` ("Coarse embeddability, $L^1$-compression and
Percolations on General Graphs" by Chiranjib Mukherjee and Konstantin Recke), proved under
standard Lean axioms.

## Main declarations
- Percolation and FKG: `edgeOpenEvent`, `bondConnEvent_self`, `twoPointFun`, `HasMarginalsGe`,
  `HasMarginalsGt`, `SatisfiesFKG`, `satisfiesFKG_iff_integral_mul_ge`, `autEdgeMap`,
  `IsInvariantBondPercolation`, `VanishesAtInfinity`, `HasConnectivityDecay`.
- Kernels and wall spaces: `IsPosDefKernel`, `IsNormalizedKernel`, `IsCondNegDefKernel`,
  `IsMeasureDefiniteKernel`, `IsL1Kernel`, `WallSpace`, `wallCut`, `edgeWalls`, `edgeKernelSup`.
- Coarse embeddability and compression: `AdmitsHilbertCoarseEmbedding`,
  `GraphAdmitsHilbertCoarseEmbedding`, `HasLpCompressionExp`, `lpCompressionExp`,
  `l1CompressionExp`, `graphL1CompressionExp`, `graphLpCompressionExp`, `IsCayleyGenSet`,
  `GroupAdmitsHilbertCoarseEmbedding`, `groupL1CompressionExp`.

## Source correspondence
- `General_percolation.tex` (`20 October, 2026`; `\label{sec intro}`,
  `\label{section-Preliminaries}`, `\label{section-ConstructionWalls}`):
  - `\label{equ-CoarseEmbedding}`, `\label{equ-DefL1Compression}`:
    `AdmitsHilbertCoarseEmbedding`, `GraphAdmitsHilbertCoarseEmbedding`, `HasLpCompressionExp`,
    `l1CompressionExp`, `graphL1CompressionExp`, `GroupAdmitsHilbertCoarseEmbedding`,
    `groupL1CompressionExp`.
  - `\label{equ-LargeMarginals}`, `\label{def-TPF}`, `\label{FKG-inequality}`:
    `edgeOpenEvent`, `HasMarginalsGe`, `HasMarginalsGt`, `twoPointFun`, `SatisfiesFKG`,
    `satisfiesFKG_iff_integral_mul_ge`, `IsInvariantBondPercolation`.
  - `\label{def-PD}`, `\label{def-CND}`: `IsPosDefKernel`, `IsNormalizedKernel`,
    `IsCondNegDefKernel`, `IsMeasureDefiniteKernel`, `IsL1Kernel`.
  - `\label{section-ConstructionWalls}`: `WallSpace`, `wallCut`, `edgeWalls`, `edgeKernelSup`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2406_04222

universe u w

/-! ### 1. General Bond Percolation, Marginals, Two-Point Function, and FKG -/

section BondPercolation

variable {V : Type u}

/-- Single-edge open event $\{\omega \in \{0, 1\}^E : \omega(e) = \mathrm{true}\}$ on $G$. -/
def edgeOpenEvent (G : SimpleGraph V) (e : G.edgeSet) : Set (G.edgeSet → Bool) := {ω | ω e = true}

/-- Unfolding identity for `edgeOpenEvent`. -/
theorem edgeOpenEvent_def (G : SimpleGraph V) (e : G.edgeSet) :
    edgeOpenEvent G e = {ω | ω e = true} := by rfl

/-- Membership in `edgeOpenEvent G e` holds iff edge $e$ is open in $\omega$. -/
@[simp, grind =] theorem mem_edgeOpenEvent {G : SimpleGraph V} {e : G.edgeSet}
    {ω : G.edgeSet → Bool} : ω ∈ edgeOpenEvent G e ↔ ω e = true := by rfl

/-- Every single-edge open event is measurable in the product $\sigma$-algebra. -/
theorem measurableSet_edgeOpenEvent (G : SimpleGraph V) (e : G.edgeSet) :
    MeasurableSet (edgeOpenEvent G e) :=
  (measurableSet_singleton true).preimage (measurable_pi_apply e)

/-- Every single-edge open event is increasing (`IsUpperSet`). -/
theorem isUpperSet_edgeOpenEvent (G : SimpleGraph V) (e : G.edgeSet) :
    IsUpperSet (edgeOpenEvent G e) := fun _ _ hle hω₁ ↦ by
  rw [mem_edgeOpenEvent] at hω₁ ⊢; have h := hle e; rw [hω₁] at h; exact Bool.eq_true_of_true_le h

/-- Symmetry of `G.bondConnEvent u v`. -/
theorem bondConnEvent_comm (G : SimpleGraph V) (u v : V) :
    G.bondConnEvent u v = G.bondConnEvent v u := by
  ext ω; simp only [G.mem_bondConnEvent]; exact ⟨.symm, .symm⟩

/-- Self-connectivity event `G.bondConnEvent v v` is `Set.univ`. -/
theorem bondConnEvent_self (G : SimpleGraph V) (v : V) : G.bondConnEvent v v = Set.univ :=
  Set.eq_univ_of_forall fun ω ↦ (G.mem_bondConnEvent v v ω).mpr .rfl

/-- If $e = \{u, v\} \in E(G)$, `edgeOpenEvent G e` is contained in `G.bondConnEvent u v`. -/
theorem edgeOpenEvent_subset_bondConnEvent (G : SimpleGraph V) {u v : V}
    (h : s(u, v) ∈ G.edgeSet) : edgeOpenEvent G ⟨s(u, v), h⟩ ⊆ G.bondConnEvent u v := fun ω hω ↦
  (G.mem_bondConnEvent u v ω).mpr
    (((G.bondOpenGraph_adj ω u v).mpr ⟨G.mem_edgeSet.mp h, hω⟩).reachable)

/-- Two-point connection function $\tau(u, v) = P[u \leftrightarrow v]$ of a bond percolation. -/
noncomputable def twoPointFun (G : SimpleGraph V) (P : Measure (G.edgeSet → Bool))
    (u v : V) : ℝ := P.real (G.bondConnEvent u v)

/-- Unfolding identity for `twoPointFun`. -/
theorem twoPointFun_def (G : SimpleGraph V) (P : Measure (G.edgeSet → Bool)) (u v : V) :
    twoPointFun G P u v = P.real (G.bondConnEvent u v) := by rfl

/-- On the diagonal, $\tau(v, v) = 1$ for every probability measure $P$. -/
@[simp] theorem twoPointFun_self (G : SimpleGraph V) (P : Measure (G.edgeSet → Bool))
    [IsProbabilityMeasure P] (v : V) : twoPointFun G P v v = 1 := by
  rw [twoPointFun_def, bondConnEvent_self, probReal_univ]

/-- Symmetry $\tau(u, v) = \tau(v, u)$ of `twoPointFun`. -/
theorem twoPointFun_symm (G : SimpleGraph V) (P : Measure (G.edgeSet → Bool)) (u v : V) :
    twoPointFun G P u v = twoPointFun G P v u := by
  rw [twoPointFun_def, twoPointFun_def, bondConnEvent_comm]

/-- Nonnegativity $0 \le \tau(u, v)$ of `twoPointFun`. -/
theorem twoPointFun_nonneg (G : SimpleGraph V) (P : Measure (G.edgeSet → Bool)) (u v : V) :
    0 ≤ twoPointFun G P u v := by rw [twoPointFun_def]; exact measureReal_nonneg

/-- Upper bound $\tau(u, v) \le 1$ for every probability measure $P$. -/
theorem twoPointFun_le_one (G : SimpleGraph V) (P : Measure (G.edgeSet → Bool))
    [IsProbabilityMeasure P] (u v : V) : twoPointFun G P u v ≤ 1 := by
  rw [twoPointFun_def]; exact measureReal_le_one

/-- For any finite measure $P$, the single-edge marginal is at most `twoPointFun G P u v`. -/
theorem measureReal_edgeOpenEvent_le_twoPointFun (G : SimpleGraph V)
    (P : Measure (G.edgeSet → Bool)) [IsFiniteMeasure P] {u v : V} (h : s(u, v) ∈ G.edgeSet) :
    P.real (edgeOpenEvent G ⟨s(u, v), h⟩) ≤ twoPointFun G P u v := by
  rw [twoPointFun_def]; exact measureReal_mono (edgeOpenEvent_subset_bondConnEvent G h)

/-- Marginal lower bound $P[\omega(e) = 1] \ge p$ for all $e \in E(G)$. -/
def HasMarginalsGe (G : SimpleGraph V) (P : Measure (G.edgeSet → Bool)) (p : ℝ) : Prop :=
  ∀ e : G.edgeSet, p ≤ P.real (edgeOpenEvent G e)

/-- Unfolding identity for `HasMarginalsGe`. -/
theorem hasMarginalsGe_def (G : SimpleGraph V) (P : Measure (G.edgeSet → Bool)) (p : ℝ) :
    HasMarginalsGe G P p = (∀ e : G.edgeSet, p ≤ P.real (edgeOpenEvent G e)) := by rfl

/-- Pointwise characterization of `HasMarginalsGe`. -/
@[simp, grind =] theorem hasMarginalsGe_iff {G : SimpleGraph V} {P : Measure (G.edgeSet → Bool)}
    {p : ℝ} : HasMarginalsGe G P p ↔ ∀ e : G.edgeSet, p ≤ P.real (edgeOpenEvent G e) := by rfl

/-- Strict marginal lower bound $P[\omega(e) = 1] > p$ for all $e \in E(G)$. -/
def HasMarginalsGt (G : SimpleGraph V) (P : Measure (G.edgeSet → Bool)) (p : ℝ) : Prop :=
  ∀ e : G.edgeSet, p < P.real (edgeOpenEvent G e)

/-- Unfolding identity for `HasMarginalsGt`. -/
theorem hasMarginalsGt_def (G : SimpleGraph V) (P : Measure (G.edgeSet → Bool)) (p : ℝ) :
    HasMarginalsGt G P p = (∀ e : G.edgeSet, p < P.real (edgeOpenEvent G e)) := by rfl

/-- Pointwise characterization of `HasMarginalsGt`. -/
@[simp, grind =] theorem hasMarginalsGt_iff {G : SimpleGraph V} {P : Measure (G.edgeSet → Bool)}
    {p : ℝ} : HasMarginalsGt G P p ↔ ∀ e : G.edgeSet, p < P.real (edgeOpenEvent G e) := by rfl

/-- Strict marginal lower bound `HasMarginalsGt` implies `HasMarginalsGe`. -/
theorem HasMarginalsGt.hasMarginalsGe {G : SimpleGraph V} {P : Measure (G.edgeSet → Bool)}
    {p : ℝ} (h : HasMarginalsGt G P p) : HasMarginalsGe G P p := fun e ↦ (h e).le

/-- Positive associations (FKG inequality) $P(A) P(B) \le P(A \cap B)$ for increasing events. -/
def SatisfiesFKG (G : SimpleGraph V) (P : Measure (G.edgeSet → Bool)) : Prop :=
  ∀ ⦃A B : Set (G.edgeSet → Bool)⦄, IsUpperSet A → IsUpperSet B →
    MeasurableSet A → MeasurableSet B → P.real A * P.real B ≤ P.real (A ∩ B)

/-- Unfolding identity for `SatisfiesFKG`. -/
theorem satisfiesFKG_def (G : SimpleGraph V) (P : Measure (G.edgeSet → Bool)) :
    SatisfiesFKG G P = ∀ ⦃A B : Set (G.edgeSet → Bool)⦄, IsUpperSet A → IsUpperSet B →
      MeasurableSet A → MeasurableSet B → P.real A * P.real B ≤ P.real (A ∩ B) := by rfl

/-- Characterization of `SatisfiesFKG`. -/
@[simp, grind =] theorem satisfiesFKG_iff {G : SimpleGraph V} {P : Measure (G.edgeSet → Bool)} :
    SatisfiesFKG G P ↔ ∀ ⦃A B : Set (G.edgeSet → Bool)⦄, IsUpperSet A → IsUpperSet B →
      MeasurableSet A → MeasurableSet B → P.real A * P.real B ≤ P.real (A ∩ B) := by rfl

/-- Homogeneous Bernoulli bond percolation `G.bondMeasure p` satisfies the FKG inequality. -/
theorem satisfiesFKG_bondMeasure [Countable V] (G : SimpleGraph V) (p : unitInterval) :
    SatisfiesFKG G (G.bondMeasure p) := fun _ _ hA hB hmA hmB ↦ by
  rw [G.bondMeasure_def, ProbabilityTheory.bernoulliHomMeasure_def]
  exact ProbabilityTheory.bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet _ hA hB hmA hmB

private lemma unit_step_approx {Ω : Type*} (f : Ω → ℝ) {N : ℕ} (hN : 0 < N) {ω : Ω}
    (hf0 : 0 ≤ f ω) (hf1 : f ω ≤ 1) :
    (∑ k ∈ Finset.range N,
      {ω' : Ω | ((k + 1 : ℕ) : ℝ) / N ≤ f ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) / N =
      (⌊f ω * N⌋₊ : ℝ) / N := by
  let m : ℕ := ⌊f ω * N⌋₊
  have hmN : m ≤ N := Nat.floor_le_of_le
    ((mul_le_mul_of_nonneg_right hf1 (Nat.cast_nonneg N)).trans_eq (one_mul _))
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hfn0 : 0 ≤ f ω * N := mul_nonneg hf0 hNpos.le
  congr 1
  have hflt : (Finset.range N).filter (fun k ↦ ((k + 1 : ℕ) : ℝ) / N ≤ f ω) = Finset.range m := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨_, hk⟩ ↦ Nat.lt_of_succ_le
        ((Nat.le_floor_iff hfn0).mpr ((div_le_iff₀ hNpos).mp hk)),
      fun hkm ↦ ⟨hkm.trans_le hmN, (div_le_iff₀ hNpos).mpr
        ((Nat.le_floor_iff hfn0).mp (Nat.succ_le_of_lt hkm))⟩⟩
  rw [Finset.sum_congr rfl (fun k _ ↦ by simp [Set.indicator_apply] :
      ∀ k ∈ Finset.range N, _ = if ((k + 1 : ℕ) : ℝ) / N ≤ f ω then (1 : ℝ) else 0),
    ← Finset.sum_filter, hflt, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma satisfiesFKG_integral_unit {G : SimpleGraph V} {P : Measure (G.edgeSet → Bool)}
    [IsProbabilityMeasure P] (hFKG : SatisfiesFKG G P) {f g : (G.edgeSet → Bool) → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hmf : Measurable f) (hmg : Measurable g)
    (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1) (hg0 : ∀ ω, 0 ≤ g ω) (hg1 : ∀ ω, g ω ≤ 1) :
    (∫ ω, f ω ∂P) * (∫ ω, g ω ∂P) ≤ ∫ ω, f ω * g ω ∂P := by
  let approx (h : (G.edgeSet → Bool) → ℝ) (N : ℕ) (ω : G.edgeSet → Bool) : ℝ :=
    (∑ k ∈ Finset.range (N + 1),
      {ω' | ((k + 1 : ℕ) : ℝ) / (N + 1 : ℕ) ≤ h ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) / (N + 1 : ℕ)
  have hstep : ∀ N : ℕ,
      (∫ ω, approx f N ω ∂P) * (∫ ω, approx g N ω ∂P) ≤ ∫ ω, approx f N ω * approx g N ω ∂P := by
    intro N
    let c : ℝ := ((N + 1 : ℕ) : ℝ)⁻¹
    let lvl (h : (G.edgeSet → Bool) → ℝ) (k : ℕ) := {ω | ((k + 1 : ℕ) : ℝ) / (N + 1 : ℕ) ≤ h ω}
    have hlvl : ∀ {h}, Measurable h → ∀ k, MeasurableSet (lvl h k) :=
      fun hm _ ↦ measurableSet_Ici.preimage hm
    have hint : ∀ {h}, Measurable h →
        ∫ ω, approx h N ω ∂P = c * ∑ k ∈ Finset.range (N + 1), P.real (lvl h k) := fun hm ↦ by
      dsimp only [approx, c, lvl]
      rw [integral_div, integral_finsetSum _ fun k _ ↦
        (integrable_const (1 : ℝ)).indicator (hlvl hm k), div_eq_inv_mul]
      exact congrArg (c * ·) (Finset.sum_congr rfl fun k _ ↦ integral_indicator_one (hlvl hm k))
    have hprod_eq : (fun ω ↦ approx f N ω * approx g N ω) = fun ω ↦
        (c * c) * ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          (lvl f k ∩ lvl g j).indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext ω
      change ((∑ k ∈ Finset.range (N + 1), (lvl f k).indicator (fun _ ↦ (1 : ℝ)) ω) /
        (N + 1 : ℕ)) *
        ((∑ j ∈ Finset.range (N + 1), (lvl g j).indicator (fun _ ↦ (1 : ℝ)) ω) / (N + 1 : ℕ)) = _
      rw [div_mul_div_comm, ← inv_mul_eq_div, mul_inv, Finset.sum_mul_sum]
      refine congrArg ((c * c) * ·)
        (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
      by_cases hk : ω ∈ lvl f k <;> by_cases hj : ω ∈ lvl g j <;> simp [hk, hj]
    have hintAB : ∫ ω, approx f N ω * approx g N ω ∂P = (c * c) *
        ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), P.real (lvl f k ∩ lvl g j) := by
      rw [hprod_eq, integral_const_mul, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _
        fun j _ ↦ (integrable_const (1 : ℝ)).indicator ((hlvl hmf k).inter (hlvl hmg j))]
      refine congrArg ((c * c) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [integral_finsetSum _ fun j _ ↦
        (integrable_const (1 : ℝ)).indicator ((hlvl hmf k).inter (hlvl hmg j))]
      exact Finset.sum_congr rfl fun j _ ↦
        integral_indicator_one ((hlvl hmf k).inter (hlvl hmg j))
    rw [hint hmf, hint hmg, hintAB, show (c * ∑ k ∈ Finset.range (N + 1), P.real (lvl f k)) *
        (c * ∑ j ∈ Finset.range (N + 1), P.real (lvl g j)) = (c * c) *
        ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          P.real (lvl f k) * P.real (lvl g j) by rw [← Finset.sum_mul_sum]; ring]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦
      hFKG (fun _ _ hle hω ↦ hω.trans (hf hle)) (fun _ _ hle hω ↦ hω.trans (hg hle))
        (hlvl hmf k) (hlvl hmg j)) (by positivity)
  have hbd : ∀ {h : (G.edgeSet → Bool) → ℝ}, (∀ ω, 0 ≤ h ω) → (∀ ω, h ω ≤ 1) →
      ∀ N ω, 0 ≤ approx h N ω ∧ approx h N ω ≤ h ω ∧
        h ω - ((N + 1 : ℕ) : ℝ)⁻¹ ≤ approx h N ω := by
    intro h hh0 hh1 N ω
    have hN0 : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    have heq : approx h N ω = (⌊h ω * (N + 1 : ℕ)⌋₊ : ℝ) / (N + 1 : ℕ) :=
      unit_step_approx h (Nat.succ_pos N) (hh0 ω) (hh1 ω)
    rw [heq]
    refine ⟨by positivity, (div_le_iff₀ hN0).mpr (Nat.floor_le (mul_nonneg (hh0 ω) hN0.le)), ?_⟩
    calc h ω - ((N + 1 : ℕ) : ℝ)⁻¹
        = (h ω * (N + 1 : ℕ) - 1) / (N + 1 : ℕ) := by
          rw [sub_div, mul_div_cancel_right₀ _ hN0.ne', one_div]
      _ ≤ (⌊h ω * (N + 1 : ℕ)⌋₊ : ℝ) / (N + 1 : ℕ) :=
          div_le_div_of_nonneg_right (Nat.sub_one_lt_floor _).le hN0.le
  have htend_pt : ∀ {h : (G.edgeSet → Bool) → ℝ}, (∀ ω, 0 ≤ h ω) → (∀ ω, h ω ≤ 1) →
      ∀ ω, Tendsto (fun N ↦ approx h N ω) atTop (𝓝 (h ω)) := fun hh0 hh1 ω ↦ by
    have hinv : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := _)).sub hinv) tendsto_const_nhds
      (Filter.Eventually.of_forall fun N ↦ (hbd hh0 hh1 N ω).2.2)
      (Filter.Eventually.of_forall fun N ↦ (hbd hh0 hh1 N ω).2.1)
  have hm_approx : ∀ {h}, Measurable h → ∀ N, AEStronglyMeasurable (approx h N) P := fun hmh N ↦
    ((Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator
      (measurableSet_Ici.preimage hmh)).div_const _).aestronglyMeasurable
  have htend_1 : ∀ {h}, Measurable h → (∀ ω, 0 ≤ h ω) → (∀ ω, h ω ≤ 1) →
      Tendsto (fun N ↦ ∫ ω, approx h N ω ∂P) atTop (𝓝 (∫ ω, h ω ∂P)) := fun hmh hh0 hh1 ↦
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (hm_approx hmh)
      (integrable_const 1)
      (fun N ↦ Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hbd hh0 hh1 N ω).1]; exact (hbd hh0 hh1 N ω).2.1.trans (hh1 ω))
      (Filter.Eventually.of_forall (htend_pt hh0 hh1))
  have htend_fg := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun N ↦ (hm_approx hmf N).mul (hm_approx hmg N)) (integrable_const 1)
    (fun N ↦ Filter.Eventually.of_forall fun ω ↦ by
      change ‖approx f N ω * approx g N ω‖ ≤ 1
      rw [Real.norm_of_nonneg (mul_nonneg (hbd hf0 hf1 N ω).1 (hbd hg0 hg1 N ω).1)]
      exact (mul_le_mul ((hbd hf0 hf1 N ω).2.1.trans (hf1 ω))
        ((hbd hg0 hg1 N ω).2.1.trans (hg1 ω)) (hbd hg0 hg1 N ω).1 zero_le_one).trans_eq
        (one_mul 1))
    (Filter.Eventually.of_forall fun ω ↦ (htend_pt hf0 hf1 ω).mul (htend_pt hg0 hg1 ω))
  exact le_of_tendsto_of_tendsto ((htend_1 hmf hf0 hf1).mul (htend_1 hmg hg0 hg1)) htend_fg
    (Filter.Eventually.of_forall hstep)

private lemma satisfiesFKG_integral_bdd {G : SimpleGraph V} {P : Measure (G.edgeSet → Bool)}
    [IsProbabilityMeasure P] (hFKG : SatisfiesFKG G P) {f g : (G.edgeSet → Bool) → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hmf : Measurable f) (hmg : Measurable g) {M : ℝ}
    (hM : 0 < M) (hfM : ∀ ω, |f ω| ≤ M) (hgM : ∀ ω, |g ω| ≤ M) :
    (∫ ω, f ω ∂P) * (∫ ω, g ω ∂P) ≤ ∫ ω, f ω * g ω ∂P := by
  let shift (h : (G.edgeSet → Bool) → ℝ) (ω : G.edgeSet → Bool) : ℝ := (h ω + M) / (2 * M)
  have hint_b : ∀ {h}, Measurable h → (∀ ω, |h ω| ≤ M) → Integrable h P := fun hm hb ↦
    Integrable.of_bound hm.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hb ω)
  have hf_int := hint_b hmf hfM; have hg_int := hint_b hmg hgM
  have hfg_int : Integrable (fun ω ↦ f ω * g ω) P :=
    Integrable.of_bound (hmf.mul hmg).aestronglyMeasurable (M * M)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hfM ω) (hgM ω) (abs_nonneg _) hM.le)
  have hu : (∫ ω, shift f ω ∂P) * (∫ ω, shift g ω ∂P) ≤ ∫ ω, shift f ω * shift g ω ∂P :=
    satisfiesFKG_integral_unit hFKG
      (fun _ _ hle ↦ div_le_div_of_nonneg_right (by linarith [hf hle]) (by positivity))
      (fun _ _ hle ↦ div_le_div_of_nonneg_right (by linarith [hg hle]) (by positivity))
      ((hmf.add_const M).div_const (2 * M)) ((hmg.add_const M).div_const (2 * M))
      (fun ω ↦ div_nonneg (by linarith [(abs_le.mp (hfM ω)).1]) (by positivity))
      (fun ω ↦ (div_le_one (by positivity)).mpr (by linarith [(abs_le.mp (hfM ω)).2]))
      (fun ω ↦ div_nonneg (by linarith [(abs_le.mp (hgM ω)).1]) (by positivity))
      (fun ω ↦ (div_le_one (by positivity)).mpr (by linarith [(abs_le.mp (hgM ω)).2]))
  have hprob_c : ∀ c : ℝ, ∫ _, c ∂P = c := fun c ↦ by rw [integral_const, probReal_univ, one_smul]
  have hint_s : ∀ {h}, Integrable h P → ∫ ω, shift h ω ∂P = ((∫ ω, h ω ∂P) + M) / (2 * M) :=
    fun hi ↦ by
      dsimp only [shift]; rw [integral_div, integral_add hi (integrable_const M), hprob_c]
  have hi₁ : Integrable (fun ω ↦ f ω * g ω + M * f ω) P := hfg_int.add (hf_int.const_mul M)
  have hi₂ : Integrable (fun ω ↦ (f ω * g ω + M * f ω) + M * g ω) P :=
    hi₁.add (hg_int.const_mul M)
  have hexp : (fun ω ↦ shift f ω * shift g ω) =
      fun ω ↦ (((f ω * g ω + M * f ω) + M * g ω) + M * M) / (4 * (M * M)) := by
    ext ω; dsimp only [shift]; rw [div_mul_div_comm]; congr 1 <;> ring
  have hint_fg₁ : ∫ ω, shift f ω * shift g ω ∂P =
      ((∫ ω, f ω * g ω ∂P) + M * (∫ ω, f ω ∂P) + M * (∫ ω, g ω ∂P) + M * M) / (4 * (M * M)) := by
    rw [hexp, integral_div, integral_add hi₂ (integrable_const (M * M)),
      integral_add hi₁ (hg_int.const_mul M), integral_add hfg_int (hf_int.const_mul M),
      integral_const_mul, integral_const_mul, hprob_c]
  rw [hint_s hf_int, hint_s hg_int, hint_fg₁, div_mul_div_comm,
    show (2 * M) * (2 * M) = 4 * (M * M) by ring,
    div_le_div_iff_of_pos_right (by positivity)] at hu
  linarith [show ((∫ ω, f ω ∂P) + M) * ((∫ ω, g ω ∂P) + M) =
    (∫ ω, f ω ∂P) * (∫ ω, g ω ∂P) + M * (∫ ω, f ω ∂P) + M * (∫ ω, g ω ∂P) + M * M by ring]

/-- **Functional $L^2$ characterization of the FKG inequality**: for a probability measure $P$ on
$\{0, 1\}^{E(G)}$, `SatisfiesFKG G P` holds iff $\mathbb{E}[f] \mathbb{E}[g] \le \mathbb{E}[fg]$
for all increasing measurable $f, g \in L^2(P)$. -/
theorem satisfiesFKG_iff_integral_mul_ge {G : SimpleGraph V}
    {P : Measure (G.edgeSet → Bool)} [IsProbabilityMeasure P] :
    SatisfiesFKG G P ↔ ∀ ⦃f g : (G.edgeSet → Bool) → ℝ⦄,
      Monotone f → Monotone g → Measurable f → Measurable g → MemLp f 2 P → MemLp g 2 P →
        (∫ ω, f ω ∂P) * (∫ ω, g ω ∂P) ≤ ∫ ω, f ω * g ω ∂P := by
  refine ⟨fun hFKG f g hf hg hmf hmg hf2 hg2 ↦ ?_, fun hInt A B hA hB hmA hmB ↦ ?_⟩
  · let clamp (n : ℕ) (x : ℝ) : ℝ := max (-(n + 1 : ℝ)) (min (n + 1 : ℝ) x)
    have hcm : ∀ n, Monotone (clamp n) := fun _ _ _ hxy ↦
      max_le_max le_rfl (min_le_min le_rfl hxy)
    have hcmeas : ∀ n, Measurable (clamp n) := fun _ ↦
      measurable_const.max (measurable_const.min measurable_id)
    have hc_n : ∀ n x, |clamp n x| ≤ (n + 1 : ℝ) := fun _ _ ↦
      abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hc_x : ∀ n x, |clamp n x| ≤ |x| := fun _ x ↦ abs_le.mpr
      ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg x]) (neg_abs_le x)),
       max_le (by linarith [abs_nonneg x]) ((min_le_right _ _).trans (le_abs_self x))⟩
    have hc_lim : ∀ x, Tendsto (fun n : ℕ ↦ clamp n x) atTop (𝓝 x) := fun x ↦ by
      refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨⌈|x|⌉₊, fun n hn ↦ ?_⟩)
      have hx : |x| ≤ (n + 1 : ℝ) :=
        (Nat.le_ceil |x|).trans (by exact_mod_cast hn.trans (Nat.le_succ n))
      dsimp only [clamp]; rw [min_eq_right (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]
    have hstep : ∀ n : ℕ, (∫ ω, clamp n (f ω) ∂P) * (∫ ω, clamp n (g ω) ∂P) ≤
        ∫ ω, clamp n (f ω) * clamp n (g ω) ∂P := fun n ↦
      satisfiesFKG_integral_bdd hFKG ((hcm n).comp hf) ((hcm n).comp hg)
        ((hcmeas n).comp hmf) ((hcmeas n).comp hmg) (by positivity)
        (fun ω ↦ hc_n n (f ω)) (fun ω ↦ hc_n n (g ω))
    have htend_1 : ∀ {h}, Measurable h → MemLp h 2 P →
        Tendsto (fun n ↦ ∫ ω, clamp n (h ω) ∂P) atTop (𝓝 (∫ ω, h ω ∂P)) := fun {h} hmh hh2 ↦
      tendsto_integral_of_dominated_convergence (fun ω ↦ ‖h ω‖)
        (fun n ↦ ((hcmeas n).comp hmh).aestronglyMeasurable) (hh2.integrable one_le_two).norm
        (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
          simpa [Real.norm_eq_abs] using hc_x n (h ω))
        (Filter.Eventually.of_forall fun ω ↦ hc_lim (h ω))
    have htend_fg := tendsto_integral_of_dominated_convergence (fun ω ↦ ‖f ω * g ω‖)
      (fun n ↦ (((hcmeas n).comp hmf).mul ((hcmeas n).comp hmg)).aestronglyMeasurable)
      (hf2.integrable_mul hg2).norm
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        change ‖clamp n (f ω) * clamp n (g ω)‖ ≤ ‖f ω * g ω‖
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hc_x n (f ω)) (hc_x n (g ω)) (abs_nonneg _) (abs_nonneg _))
      (Filter.Eventually.of_forall fun ω ↦ (hc_lim (f ω)).mul (hc_lim (g ω)))
    exact le_of_tendsto_of_tendsto ((htend_1 hmf hf2).mul (htend_1 hmg hg2)) htend_fg
      (Filter.Eventually.of_forall hstep)
  · let oneF : (G.edgeSet → Bool) → ℝ := 1
    have ind_ok : ∀ {S : Set (G.edgeSet → Bool)}, IsUpperSet S → MeasurableSet S →
        Monotone (S.indicator oneF) ∧ Measurable (S.indicator oneF) ∧
          MemLp (S.indicator oneF) 2 P := fun {S} hS hmS ↦
      ⟨fun ω₁ ω₂ hle ↦ by
        by_cases h₁ : ω₁ ∈ S
        · simp [oneF, Set.indicator_of_mem h₁, Set.indicator_of_mem (hS hle h₁)]
        · by_cases h₂ : ω₂ ∈ S <;> simp [oneF, h₁, h₂],
       measurable_const.indicator hmS,
       MemLp.of_bound (measurable_const.indicator hmS).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ S <;> simp [oneF, hω])⟩
    obtain ⟨hf₁, hf₂, hf₃⟩ := ind_ok hA hmA
    obtain ⟨hg₁, hg₂, hg₃⟩ := ind_ok hB hmB
    have hineq := hInt hf₁ hg₁ hf₂ hg₂ hf₃ hg₃
    have hprod : (fun ω ↦ A.indicator oneF ω * B.indicator oneF ω) = (A ∩ B).indicator oneF := by
      ext ω; by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B <;> simp [oneF, hωA, hωB]
    rwa [integral_indicator_one hmA, integral_indicator_one hmB, hprod,
      integral_indicator_one (hmA.inter hmB)] at hineq

/-- Every graph automorphism maps `G.edgeSet` into itself under `Sym2.map`. -/
theorem sym2_map_mem_edgeSet {G : SimpleGraph V} (ψ : G ≃g G) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : Sym2.map ψ e ∈ G.edgeSet := by
  induction e using Sym2.ind with
  | _ u v => exact G.mem_edgeSet.mpr (ψ.map_adj_iff.mpr (G.mem_edgeSet.mp he))

/-- Induced action of $\varphi \in \mathrm{Aut}(G)$ on $\{0, 1\}^{E(G)}$ via
$(\varphi \cdot \omega)(e) = \omega(\varphi^{-1}(e))$. -/
def autEdgeMap {G : SimpleGraph V} (φ : G ≃g G) (ω : G.edgeSet → Bool) : G.edgeSet → Bool :=
  fun e ↦ ω ⟨Sym2.map φ.symm e.1, sym2_map_mem_edgeSet φ.symm e.2⟩

/-- Unfolding identity for `autEdgeMap`. -/
theorem autEdgeMap_def {G : SimpleGraph V} (φ : G ≃g G) :
    autEdgeMap φ = fun ω e ↦ ω ⟨Sym2.map φ.symm e.1, sym2_map_mem_edgeSet φ.symm e.2⟩ := by rfl

/-- Evaluation of `autEdgeMap φ ω` at an edge $e \in E(G)$. -/
@[simp, grind =] theorem autEdgeMap_apply {G : SimpleGraph V} (φ : G ≃g G) (ω : G.edgeSet → Bool)
    (e : G.edgeSet) :
    autEdgeMap φ ω e = ω ⟨Sym2.map φ.symm e.1, sym2_map_mem_edgeSet φ.symm e.2⟩ := by rfl

/-- Measurability of `autEdgeMap φ` with respect to the product $\sigma$-algebra. -/
theorem measurable_autEdgeMap {G : SimpleGraph V} (φ : G ≃g G) : Measurable (autEdgeMap φ) :=
  measurable_pi_iff.mpr fun e ↦
    measurable_pi_apply (⟨Sym2.map φ.symm e.1, sym2_map_mem_edgeSet φ.symm e.2⟩ : G.edgeSet)

/-- Subgroup invariance of a bond percolation measure $P$ under $\Gamma \le \mathrm{Aut}(G)$. -/
def IsInvariantBondPercolation (G : SimpleGraph V) (Γ : Subgroup (G ≃g G))
    (P : Measure (G.edgeSet → Bool)) : Prop := ∀ γ ∈ Γ, P.map (autEdgeMap γ) = P

/-- Unfolding identity for `IsInvariantBondPercolation`. -/
theorem isInvariantBondPercolation_def (G : SimpleGraph V) (Γ : Subgroup (G ≃g G))
    (P : Measure (G.edgeSet → Bool)) :
    IsInvariantBondPercolation G Γ P = (∀ γ ∈ Γ, P.map (autEdgeMap γ) = P) := by rfl

/-- Characterization of `IsInvariantBondPercolation`. -/
@[simp, grind =] theorem isInvariantBondPercolation_iff {G : SimpleGraph V}
    {Γ : Subgroup (G ≃g G)} {P : Measure (G.edgeSet → Bool)} :
    IsInvariantBondPercolation G Γ P ↔ ∀ γ ∈ Γ, P.map (autEdgeMap γ) = P := by rfl

/-- Uniform decay of the two-point function at infinity:
$\lim_{r \to \infty} \sup \{ \tau(u, v) : d_G(u, v) > r \} = 0$. -/
def VanishesAtInfinity (G : SimpleGraph V) (P : Measure (G.edgeSet → Bool)) : Prop :=
  Filter.Tendsto
    (fun r : ℝ ↦ sSup {x : ℝ | ∃ u v : V, r < (G.dist u v : ℝ) ∧ x = twoPointFun G P u v})
    Filter.atTop (𝓝 0)

/-- Unfolding identity for `VanishesAtInfinity`. -/
theorem vanishesAtInfinity_def (G : SimpleGraph V) (P : Measure (G.edgeSet → Bool)) :
    VanishesAtInfinity G P = Filter.Tendsto
      (fun r : ℝ ↦ sSup {x : ℝ | ∃ u v : V, r < (G.dist u v : ℝ) ∧ x = twoPointFun G P u v})
      Filter.atTop (𝓝 0) := by rfl

/-- Epsilon-radius characterization of `VanishesAtInfinity` for a probability measure $P$. -/
theorem vanishesAtInfinity_iff {G : SimpleGraph V} {P : Measure (G.edgeSet → Bool)}
    [IsProbabilityMeasure P] : VanishesAtInfinity G P ↔
      ∀ ε > 0, ∃ R : ℝ, ∀ u v : V, R < (G.dist u v : ℝ) → twoPointFun G P u v < ε := by
  rw [vanishesAtInfinity_def, Metric.tendsto_atTop]
  let S (r : ℝ) : Set ℝ := {x : ℝ | ∃ u v : V, r < (G.dist u v : ℝ) ∧ x = twoPointFun G P u v}
  have hS0 : ∀ r, 0 ≤ sSup (S r) := fun r ↦
    Real.sSup_nonneg (by rintro x ⟨u, v, _, rfl⟩; exact twoPointFun_nonneg G P u v)
  have hSb : ∀ r, BddAbove (S r) := fun r ↦
    ⟨1, by rintro x ⟨u, v, _, rfl⟩; exact twoPointFun_le_one G P u v⟩
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨R, hR⟩ := h (ε / 2) (half_pos hε)
    refine ⟨R, fun u v huv ↦ (le_csSup (hSb R) ⟨u, v, huv, rfl⟩).trans_lt ?_⟩
    have hlt := hR R le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hS0 R)] at hlt
    exact hlt.trans (half_lt_self hε)
  · obtain ⟨R, hR⟩ := h (ε / 2) (half_pos hε)
    refine ⟨R, fun r hr ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hS0 r)]
    exact (Real.sSup_le (by rintro x ⟨u, v, huv, rfl⟩; exact (hR u v (hr.trans_lt huv)).le)
      (half_pos hε).le).trans_lt (half_lt_self hε)

/-- Global connectivity decay $\inf_{u, v \in V} \tau(u, v) = 0$. -/
def HasConnectivityDecay (G : SimpleGraph V) (P : Measure (G.edgeSet → Bool)) : Prop :=
  ⨅ u : V, ⨅ v : V, twoPointFun G P u v = 0

/-- Unfolding identity for `HasConnectivityDecay`. -/
theorem hasConnectivityDecay_def (G : SimpleGraph V) (P : Measure (G.edgeSet → Bool)) :
    HasConnectivityDecay G P = (⨅ u : V, ⨅ v : V, twoPointFun G P u v = 0) := by rfl

/-- Over a nonempty vertex set $V$, `HasConnectivityDecay G P` holds iff for every
$\varepsilon > 0$ there exist $u, v \in V$ with $\tau(u, v) < \varepsilon$. -/
theorem hasConnectivityDecay_iff [Nonempty V] {G : SimpleGraph V}
    {P : Measure (G.edgeSet → Bool)} :
    HasConnectivityDecay G P ↔ ∀ ε > 0, ∃ u v : V, twoPointFun G P u v < ε := by
  have hbdd : BddBelow (Set.range fun p : V × V ↦ twoPointFun G P p.1 p.2) :=
    ⟨0, Set.forall_mem_range.mpr fun p ↦ twoPointFun_nonneg G P p.1 p.2⟩
  rw [hasConnectivityDecay_def, ← ciInf_prod (f := fun p : V × V ↦ twoPointFun G P p.1 p.2) hbdd]
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ le_antisymm ?_
    (Real.iInf_nonneg fun p ↦ twoPointFun_nonneg G P p.1 p.2)⟩
  · obtain ⟨p, huv⟩ := exists_lt_of_ciInf_lt (h.symm ▸ hε); exact ⟨p.1, p.2, huv⟩
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨u, v, huv⟩ := h ε hε; rw [zero_add]; exact (ciInf_le hbdd (u, v)).trans_lt huv

end BondPercolation

/-! ### 2. Positive Definite, Negative Definite, Measure Definite, and $L^1$-Kernels -/

section Kernels

variable {X : Type u}

/-- Positive definite real kernel $k : X \times X \to \mathbb{R}$ over complex scalars. -/
def IsPosDefKernel (k : X → X → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X) (a : Fin n → ℂ), 0 ≤ ∑ i, ∑ j, star (a i) * a j * (k (x i) (x j) : ℂ)

/-- Unfolding identity for `IsPosDefKernel`. -/
theorem isPosDefKernel_def (k : X → X → ℝ) : IsPosDefKernel k = ∀ (n : ℕ) (x : Fin n → X)
    (a : Fin n → ℂ), 0 ≤ ∑ i, ∑ j, star (a i) * a j * (k (x i) (x j) : ℂ) := by rfl

/-- Characterization of `IsPosDefKernel`. -/
@[simp, grind =] theorem isPosDefKernel_iff {k : X → X → ℝ} : IsPosDefKernel k ↔
    ∀ (n : ℕ) (x : Fin n → X) (a : Fin n → ℂ),
      0 ≤ ∑ i, ∑ j, star (a i) * a j * (k (x i) (x j) : ℂ) := by rfl

/-- Every real kernel satisfying `IsPosDefKernel` is symmetric. -/
theorem IsPosDefKernel.symm {k : X → X → ℝ} (hk : IsPosDefKernel k) (x y : X) :
    k x y = k y x := by
  have h := (Complex.nonneg_iff.mp (hk 2 ![x, y] ![1, Complex.I])).2
  simp [Fin.sum_univ_two] at h; linarith

/-- Equivalence between `IsPosDefKernel k` and `Matrix.PosSemidef` of the complexified kernel. -/
theorem isPosDefKernel_iff_posSemidef_complex {k : X → X → ℝ} :
    IsPosDefKernel k ↔ Matrix.PosSemidef (fun x y : X ↦ (k x y : ℂ)) := by
  rw [TauCeti.posSemidef_iff_finite_sum]
  refine ⟨fun hk ↦ ⟨fun x y ↦ by simp [hk.symm x y], fun {ι : Type} _ v c ↦ ?_⟩,
    fun ⟨_, hpos⟩ n x a ↦ (hpos x a).trans_eq <| Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring⟩
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine (hk (Fintype.card ι) (fun i ↦ v (e i)) (fun i ↦ c (e i))).trans_eq ?_
  refine Fintype.sum_equiv e _ (fun i ↦ ∑ j, star (c i) * (k (v i) (v j) : ℂ) * c j) fun i ↦ ?_
  exact Fintype.sum_equiv e _
    (fun j ↦ star (c (e i)) * (k (v (e i)) (v j) : ℂ) * c j) fun _ ↦ by ring

/-- Equivalence between `IsPosDefKernel k` and `Matrix.PosSemidef k`. -/
theorem isPosDefKernel_iff_posSemidef {k : X → X → ℝ} : IsPosDefKernel k ↔ Matrix.PosSemidef k :=
  isPosDefKernel_iff_posSemidef_complex.trans (Matrix.posSemidef_ofReal_iff (𝕜 := ℂ))

/-- Normalized kernel predicate $k(x, x) = 1$ for all $x \in X$. -/
def IsNormalizedKernel (k : X → X → ℝ) : Prop := ∀ x : X, k x x = 1

/-- Unfolding identity for `IsNormalizedKernel`. -/
theorem isNormalizedKernel_def (k : X → X → ℝ) :
    IsNormalizedKernel k = (∀ x : X, k x x = 1) := by rfl

/-- Characterization of `IsNormalizedKernel`. -/
@[simp, grind =] theorem isNormalizedKernel_iff {k : X → X → ℝ} :
    IsNormalizedKernel k ↔ ∀ x : X, k x x = 1 := by rfl

/-- Every normalized positive definite kernel satisfies $|k(x, y)| \le 1$. -/
theorem IsPosDefKernel.abs_le_one_of_isNormalized {k : X → X → ℝ} (hk : IsPosDefKernel k)
    (hn : IsNormalizedKernel k) (x y : X) : |k x y| ≤ 1 := by
  have h1 := (Complex.nonneg_iff.mp (hk 2 ![x, y] ![1, 1])).1
  have h2 := (Complex.nonneg_iff.mp (hk 2 ![x, y] ![1, -1])).1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hn x, hn y, hk.symm y x] at h1 h2
  norm_num at h1 h2; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Nonnegative symmetric conditionally negative definite kernel vanishing on the diagonal. -/
def IsCondNegDefKernel (k : X → X → ℝ) : Prop :=
  (∀ x y : X, 0 ≤ k x y) ∧ (∀ x : X, k x x = 0) ∧ (∀ x y : X, k x y = k y x) ∧
    ∀ (n : ℕ) (x : Fin n → X) (a : Fin n → ℝ),
      ∑ i, a i = 0 → ∑ i, ∑ j, a i * a j * k (x i) (x j) ≤ 0

/-- Unfolding identity for `IsCondNegDefKernel`. -/
theorem isCondNegDefKernel_def (k : X → X → ℝ) : IsCondNegDefKernel k =
    ((∀ x y : X, 0 ≤ k x y) ∧ (∀ x : X, k x x = 0) ∧ (∀ x y : X, k x y = k y x) ∧
      ∀ (n : ℕ) (x : Fin n → X) (a : Fin n → ℝ),
        ∑ i, a i = 0 → ∑ i, ∑ j, a i * a j * k (x i) (x j) ≤ 0) := by rfl

/-- Characterization of `IsCondNegDefKernel`. -/
@[simp, grind =] theorem isCondNegDefKernel_iff {k : X → X → ℝ} : IsCondNegDefKernel k ↔
    (∀ x y : X, 0 ≤ k x y) ∧ (∀ x : X, k x x = 0) ∧ (∀ x y : X, k x y = k y x) ∧
      ∀ (n : ℕ) (x : Fin n → X) (a : Fin n → ℝ),
        ∑ i, a i = 0 → ∑ i, ∑ j, a i * a j * k (x i) (x j) ≤ 0 := by rfl

/-- Bridge between `IsCondNegDefKernel` and `TauCeti.IsConditionallyNegDef`. -/
theorem isCondNegDefKernel_iff_tauCeti {k : X → X → ℝ} : IsCondNegDefKernel k ↔
    (∀ x y : X, 0 ≤ k x y) ∧ (∀ x : X, k x x = 0) ∧ TauCeti.IsConditionallyNegDef k := by
  simp [TauCeti.isConditionallyNegDef_iff]

/-- Nonnegativity projection for `IsCondNegDefKernel`. -/
theorem IsCondNegDefKernel.nonneg {k : X → X → ℝ} (hk : IsCondNegDefKernel k) (x y : X) :
    0 ≤ k x y := hk.1 x y

/-- Diagonal vanishing projection for `IsCondNegDefKernel`. -/
theorem IsCondNegDefKernel.diag_zero {k : X → X → ℝ} (hk : IsCondNegDefKernel k) (x : X) :
    k x x = 0 := hk.2.1 x

/-- Symmetry projection for `IsCondNegDefKernel`. -/
theorem IsCondNegDefKernel.symm {k : X → X → ℝ} (hk : IsCondNegDefKernel k) (x y : X) :
    k x y = k y x := hk.2.2.1 x y

/-- Underlying `TauCeti.IsConditionallyNegDef` witness for `IsCondNegDefKernel`. -/
theorem IsCondNegDefKernel.isConditionallyNegDef {k : X → X → ℝ} (hk : IsCondNegDefKernel k) :
    TauCeti.IsConditionallyNegDef k := (isCondNegDefKernel_iff_tauCeti.mp hk).2.2

/-- Measure definite kernel $k(x, y) = \mu(S_x \triangle S_y)$ on $X : \mathrm{Type}\ u$. -/
def IsMeasureDefiniteKernel {X : Type u} (k : X → X → ℝ) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (S : X → Set Ω),
    (∀ x, MeasurableSet (S x)) ∧
      ∀ x y : X, 0 ≤ k x y ∧ ENNReal.ofReal (k x y) = μ (symmDiff (S x) (S y))

/-- Unfolding identity for `IsMeasureDefiniteKernel`. -/
theorem isMeasureDefiniteKernel_def {X : Type u} (k : X → X → ℝ) : IsMeasureDefiniteKernel k =
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (S : X → Set Ω),
      (∀ x, MeasurableSet (S x)) ∧
        ∀ x y : X, 0 ≤ k x y ∧ ENNReal.ofReal (k x y) = μ (symmDiff (S x) (S y)) := by rfl

/-- Characterization of `IsMeasureDefiniteKernel`. -/
@[simp, grind =] theorem isMeasureDefiniteKernel_iff {X : Type u} {k : X → X → ℝ} :
    IsMeasureDefiniteKernel k ↔
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (S : X → Set Ω),
        (∀ x, MeasurableSet (S x)) ∧
          ∀ x y : X, 0 ≤ k x y ∧ ENNReal.ofReal (k x y) = μ (symmDiff (S x) (S y)) := by rfl

/-- Universe-lifting constructor for `IsMeasureDefiniteKernel` via pushforward to `X → Bool`. -/
theorem IsMeasureDefiniteKernel.of_measure {X : Type u} {Ω : Type w} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : X → Set Ω) (hS : ∀ x, MeasurableSet (S x)) {k : X → X → ℝ}
    (hk0 : ∀ x y, 0 ≤ k x y) (hk : ∀ x y, ENNReal.ofReal (k x y) = μ (symmDiff (S x) (S y))) :
    IsMeasureDefiniteKernel k := by
  classical
  let φ : Ω → (X → Bool) := fun ω x ↦ if ω ∈ S x then true else false
  have hφ : Measurable φ :=
    measurable_pi_iff.mpr fun x ↦ Measurable.ite (hS x) measurable_const measurable_const
  let S' : X → Set (X → Bool) := fun x ↦ {c | c x = true}
  have hS' : ∀ x, MeasurableSet (S' x) :=
    fun x ↦ (measurableSet_singleton true).preimage (measurable_pi_apply x)
  have hpre : ∀ x, φ ⁻¹' S' x = S x := fun x ↦ by ext ω; simp [φ, S']
  refine ⟨X → Bool, inferInstance, μ.map φ, S', hS', fun x y ↦ ⟨hk0 x y, ?_⟩⟩
  rw [Measure.map_apply hφ ((hS' x).symmDiff (hS' y)), Set.preimage_symmDiff, hpre x, hpre y,
    hk x y]

private lemma exists_type_u_lp_isometry {X : Type u} {Y : Type w} [MeasurableSpace Y]
    (p : ℝ≥0∞) (ν : Measure Y) (f : X → Lp ℝ p ν) :
    ∃ (Y' : Type u) (_ : MeasurableSpace Y') (ν' : Measure Y') (f' : X → Lp ℝ p ν'),
      ∀ x y : X, ‖f' x - f' y‖ = ‖f x - f y‖ := by
  have hfm : ∀ x : X, AEMeasurable (f x) ν := fun x ↦ (Lp.aestronglyMeasurable (f x)).aemeasurable
  let Φ : Y → (X → ℝ) := fun y x ↦ (hfm x).mk (f x) y
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun x ↦ (hfm x).measurable_mk
  let ν' : Measure (X → ℝ) := ν.map Φ
  have hmem : ∀ x : X, MemLp (fun z : X → ℝ ↦ z x) p ν' := fun x ↦
    (memLp_map_measure_iff (measurable_pi_apply x).aestronglyMeasurable hΦ.aemeasurable).mpr
      ((Lp.memLp (f x)).ae_eq (hfm x).ae_eq_mk)
  let f' (x : X) : Lp ℝ p ν' := (hmem x).toLp (fun z ↦ z x)
  refine ⟨X → ℝ, inferInstance, ν', f', fun x y ↦ ?_⟩
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  have hsub' := (Lp.coeFn_sub (f' x) (f' y)).trans
    (Filter.EventuallyEq.sub (MemLp.coeFn_toLp (hmem x)) (MemLp.coeFn_toLp (hmem y)))
  have hsub := (Lp.coeFn_sub (f x) (f y)).trans
    (Filter.EventuallyEq.sub (hfm x).ae_eq_mk (hfm y).ae_eq_mk)
  rw [eLpNorm_congr_ae hsub', eLpNorm_congr_ae hsub]
  exact eLpNorm_map_measure
    ((measurable_pi_apply x).sub (measurable_pi_apply y)).aestronglyMeasurable hΦ.aemeasurable

/-- $L^1$-kernel $k(x, y) = \|f(x) - f(y)\|_1$ on $X : \mathrm{Type}\ u$. -/
def IsL1Kernel {X : Type u} (k : X → X → ℝ) : Prop :=
  ∃ (Y : Type u) (_ : MeasurableSpace Y) (ν : Measure Y) (f : X → Lp ℝ 1 ν),
    ∀ x y : X, k x y = ‖f x - f y‖

/-- Unfolding identity for `IsL1Kernel`. -/
theorem isL1Kernel_def {X : Type u} (k : X → X → ℝ) : IsL1Kernel k =
    ∃ (Y : Type u) (_ : MeasurableSpace Y) (ν : Measure Y) (f : X → Lp ℝ 1 ν),
      ∀ x y : X, k x y = ‖f x - f y‖ := by rfl

/-- Characterization of `IsL1Kernel`. -/
@[simp, grind =] theorem isL1Kernel_iff {X : Type u} {k : X → X → ℝ} : IsL1Kernel k ↔
    ∃ (Y : Type u) (_ : MeasurableSpace Y) (ν : Measure Y) (f : X → Lp ℝ 1 ν),
      ∀ x y : X, k x y = ‖f x - f y‖ := by rfl

/-- Universe-lifting constructor for `IsL1Kernel` from $(Y, \nu)$ in `Type w`. -/
theorem IsL1Kernel.of_lp {X : Type u} {Y : Type w} [MeasurableSpace Y]
    (ν : Measure Y) (f : X → Lp ℝ 1 ν) {k : X → X → ℝ} (hk : ∀ x y, k x y = ‖f x - f y‖) :
    IsL1Kernel k := by
  obtain ⟨Y', mY', ν', f', hiso⟩ := exists_type_u_lp_isometry 1 ν f
  exact ⟨Y', mY', ν', f', fun x y ↦ (hk x y).trans (hiso x y).symm⟩

end Kernels

/-! ### 3. Wall Space and Edge Wall Structures -/

section WallSpace

/-- Universal wall space $\Omega_X = \{0, 1\}^X \setminus \{\mathbf{0}, \mathbf{1}\}$ of proper,
nonempty cuts of $X$. -/
abbrev WallSpace (X : Type u) : Type u :=
  {c : X → Bool // c ≠ (fun _ ↦ false) ∧ c ≠ (fun _ ↦ true)}

/-- Cut set $S_x = \{c \in \Omega_X : c(x) = \mathrm{true}\}$ of nontrivial cuts containing
$x$. -/
def wallCut {X : Type u} (x : X) : Set (WallSpace X) := {c | c.1 x = true}

/-- Unfolding identity for `wallCut`. -/
theorem wallCut_def {X : Type u} (x : X) : wallCut x = {c : WallSpace X | c.1 x = true} := by rfl

/-- Membership in `wallCut x` holds iff $c(x) = \mathrm{true}$. -/
@[simp, grind =] theorem mem_wallCut {X : Type u} {x : X} {c : WallSpace X} :
    c ∈ wallCut x ↔ c.1 x = true := by rfl

/-- Every cut set `wallCut x` is measurable in `WallSpace X`. -/
theorem measurableSet_wallCut {X : Type u} (x : X) : MeasurableSet (wallCut x) :=
  (measurableSet_singleton true).preimage ((measurable_pi_apply x).comp measurable_subtype_coe)

/-- Every cut set `wallCut x` is clopen in `WallSpace X`. -/
theorem isClopen_wallCut {X : Type u} (x : X) : IsClopen (wallCut x) :=
  (isClopen_discrete {true}).preimage ((continuous_apply x).comp continuous_subtype_val)

/-- Every wall set $S_x \triangle S_y$ is clopen in `WallSpace X`. -/
theorem isClopen_symmDiff_wallCut {X : Type u} (x y : X) :
    IsClopen (symmDiff (wallCut x) (wallCut y)) :=
  ((isClopen_wallCut x).diff (isClopen_wallCut y)).union
    ((isClopen_wallCut y).diff (isClopen_wallCut x))

/-- Every wall set $S_x \triangle S_y$ is compact in `WallSpace X`. -/
theorem isCompact_symmDiff_wallCut {X : Type u} (x y : X) :
    IsCompact (symmDiff (wallCut x) (wallCut y)) := by
  let K : Set (X → Bool) := symmDiff {c : X → Bool | c x = true} {c : X → Bool | c y = true}
  have hKc : IsClopen K :=
    (((isClopen_discrete {true}).preimage (continuous_apply x)).diff
      ((isClopen_discrete {true}).preimage (continuous_apply y))).union
    (((isClopen_discrete {true}).preimage (continuous_apply y)).diff
      ((isClopen_discrete {true}).preimage (continuous_apply x)))
  have himg : (Subtype.val : WallSpace X → X → Bool) '' symmDiff (wallCut x) (wallCut y) = K := by
    ext c; simp only [Set.mem_image, Subtype.exists, K, Set.mem_symmDiff, mem_wallCut,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, _, hsep, hce⟩ ↦ hce ▸ hsep, fun hsep ↦ ⟨c, ⟨?_, ?_⟩, hsep, rfl⟩⟩ <;>
      · rintro rfl; simp at hsep
  exact Topology.IsEmbedding.subtypeVal.isInducing.isCompact_iff.mpr
    (himg.symm ▸ hKc.isClosed.isCompact)

/-- The wall sets $S_x \triangle S_y$ cover `WallSpace X` as $(x, y)$ ranges over $X \times X$. -/
theorem iUnion_symmDiff_wallCut {X : Type u} :
    (⋃ p : X × X, symmDiff (wallCut p.1) (wallCut p.2)) = Set.univ := by
  ext c; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp c.2.1; obtain ⟨y, hy⟩ := Function.ne_iff.mp c.2.2
  exact ⟨(x, y), Or.inl ⟨by cases h : c.1 x <;> simp_all, hy⟩⟩

/-- Set $W_e = S_u \triangle S_v$ of walls separating the endpoints of an edge $e \in E(G)$. -/
def edgeWalls {V : Type u} (G : SimpleGraph V) (e : G.edgeSet) : Set (WallSpace V) :=
  Sym2.lift ⟨fun u v ↦ symmDiff (wallCut u) (wallCut v),
    fun u v ↦ symmDiff_comm (wallCut u) (wallCut v)⟩ e.1

/-- Unfolding identity for `edgeWalls`. -/
theorem edgeWalls_def {V : Type u} (G : SimpleGraph V) (e : G.edgeSet) :
    edgeWalls G e = Sym2.lift ⟨fun u v ↦ symmDiff (wallCut u) (wallCut v),
      fun u v ↦ symmDiff_comm (wallCut u) (wallCut v)⟩ e.1 := by rfl

/-- Evaluation of `edgeWalls G` on an unordered edge $s(u, v) \in E(G)$. -/
@[simp, grind =] theorem edgeWalls_mk {V : Type u} (G : SimpleGraph V) (u v : V)
    (h : s(u, v) ∈ G.edgeSet) : edgeWalls G ⟨s(u, v), h⟩ = symmDiff (wallCut u) (wallCut v) := by
  rfl

/-- Every edge wall set `edgeWalls G e` is measurable in `WallSpace V`. -/
theorem measurableSet_edgeWalls {V : Type u} (G : SimpleGraph V) (e : G.edgeSet) :
    MeasurableSet (edgeWalls G e) := by
  rcases e with ⟨s, _⟩; induction s using Sym2.ind with
  | _ u v => exact (measurableSet_wallCut u).symmDiff (measurableSet_wallCut v)

/-- Every edge wall set `edgeWalls G e` is compact in `WallSpace V`. -/
theorem isCompact_edgeWalls {V : Type u} (G : SimpleGraph V) (e : G.edgeSet) :
    IsCompact (edgeWalls G e) := by
  rcases e with ⟨s, _⟩; induction s using Sym2.ind with
  | _ u v => exact isCompact_symmDiff_wallCut u v

/-- Supremum $\sup_{u \sim_G v} \mathrm{ofReal}(w(u, v)) \in [0, \infty]$ over adjacent pairs. -/
noncomputable def edgeKernelSup {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ) : ℝ≥0∞ :=
  ⨆ (u : V) (v : V) (_ : G.Adj u v), ENNReal.ofReal (w u v)

/-- Unfolding identity for `edgeKernelSup`. -/
theorem edgeKernelSup_def {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ) :
    edgeKernelSup G w = ⨆ (u : V) (v : V) (_ : G.Adj u v), ENNReal.ofReal (w u v) := by rfl

/-- Pointwise bound $\mathrm{ofReal}(w(u, v)) \le \mathrm{edgeKernelSup}(G, w)$ for
$u \sim_G v$. -/
theorem le_edgeKernelSup {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ} {u v : V}
    (h : G.Adj u v) : ENNReal.ofReal (w u v) ≤ edgeKernelSup G w := by
  rw [edgeKernelSup_def]; exact le_iSup₂_of_le u v (le_iSup_of_le h le_rfl)

/-- Upper bound characterization for `edgeKernelSup`. -/
theorem edgeKernelSup_le_iff {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ} {c : ℝ≥0∞} :
    edgeKernelSup G w ≤ c ↔ ∀ u v : V, G.Adj u v → ENNReal.ofReal (w u v) ≤ c := by
  simp [edgeKernelSup_def]

end WallSpace

/-! ### 4. Coarse Embeddability and $L^p$ / $L^1$ Compression Exponents -/

section CoarseAndCompression

/-- Existence of a coarse embedding from a pseudometric space $X$ into a real Hilbert space. -/
def AdmitsHilbertCoarseEmbedding (X : Type u) [PseudoMetricSpace X] : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (f : X → H), @CoarseSpace.IsCoarseEmbedding X H
      (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace H) f

/-- Unfolding identity for `AdmitsHilbertCoarseEmbedding`. -/
theorem admitsHilbertCoarseEmbedding_def (X : Type u) [PseudoMetricSpace X] :
    AdmitsHilbertCoarseEmbedding X =
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (f : X → H), @CoarseSpace.IsCoarseEmbedding X H
          (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace H) f := by rfl

/-- Characterization of `AdmitsHilbertCoarseEmbedding`. -/
@[simp, grind =] theorem admitsHilbertCoarseEmbedding_iff {X : Type u} [PseudoMetricSpace X] :
    AdmitsHilbertCoarseEmbedding X ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (f : X → H), @CoarseSpace.IsCoarseEmbedding X H
          (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace H) f := by rfl

/-- Metric control-function characterization of `AdmitsHilbertCoarseEmbedding`. -/
theorem admitsHilbertCoarseEmbedding_iff_control (X : Type u) [PseudoMetricSpace X] :
    AdmitsHilbertCoarseEmbedding X ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (f : X → H) (ρ₁ ρ₂ : ℝ → ℝ),
        Monotone ρ₁ ∧ Monotone ρ₂ ∧ (∀ t ≥ 0, 0 ≤ ρ₂ t) ∧
          Filter.Tendsto ρ₁ Filter.atTop Filter.atTop ∧
          ∀ u v : X, ρ₁ (dist u v) ≤ ‖f u - f v‖ ∧ ‖f u - f v‖ ≤ ρ₂ (dist u v) := by
  rw [admitsHilbertCoarseEmbedding_def]
  refine ⟨fun ⟨H, nH, iH, cH, f, hf⟩ ↦ ?_, fun ⟨H, nH, iH, cH, f, ρ₁, ρ₂, hρ₁, hρ₂, _, ht, hb⟩ ↦
    ⟨H, nH, iH, cH, f, CoarseSpace.isCoarseEmbedding_ofPseudoMetricSpace_iff.mpr
      ⟨ρ₁, ρ₂, hρ₁, hρ₂, ht, fun u v ↦ by simpa only [dist_eq_norm] using hb u v⟩⟩⟩
  obtain ⟨ρ₁, ρ₂, hρ₁, hρ₂, ht, hb⟩ := CoarseSpace.isCoarseEmbedding_ofPseudoMetricSpace_iff.mp hf
  refine ⟨H, nH, iH, cH, f, ρ₁, fun t ↦ max 0 (ρ₂ t), hρ₁,
    fun _ _ hab ↦ max_le_max le_rfl (hρ₂ hab), fun _ _ ↦ le_max_left 0 _, ht, fun u v ↦ ?_⟩
  have huv := hb u v; rw [dist_eq_norm] at huv; exact ⟨huv.1, huv.2.trans (le_max_right 0 _)⟩

/-- Hilbert coarse embeddability of a connected graph $G$ equipped with its graph metric. -/
def GraphAdmitsHilbertCoarseEmbedding {V : Type u} (G : SimpleGraph V)
    (hG : G.Connected) : Prop :=
  @AdmitsHilbertCoarseEmbedding V hG.metricSpace.toPseudoMetricSpace

/-- Unfolding identity for `GraphAdmitsHilbertCoarseEmbedding`. -/
theorem graphAdmitsHilbertCoarseEmbedding_def {V : Type u} (G : SimpleGraph V)
    (hG : G.Connected) : GraphAdmitsHilbertCoarseEmbedding G hG =
      @AdmitsHilbertCoarseEmbedding V hG.metricSpace.toPseudoMetricSpace := by rfl

/-- Characterization of `GraphAdmitsHilbertCoarseEmbedding`. -/
@[simp, grind =] theorem graphAdmitsHilbertCoarseEmbedding_iff {V : Type u} {G : SimpleGraph V}
    {hG : G.Connected} : GraphAdmitsHilbertCoarseEmbedding G hG ↔
      @AdmitsHilbertCoarseEmbedding V hG.metricSpace.toPseudoMetricSpace := by rfl

/-- Achievement of an $L^p$-compression exponent $\alpha \in [0, 1]$ ($1 \le p$) on $X$. -/
def HasLpCompressionExp (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type u) [PseudoMetricSpace X]
    (α : ℝ) : Prop :=
  α ∈ Set.Icc (0 : ℝ) 1 ∧
    ∃ (Y : Type u) (_ : MeasurableSpace Y) (ν : Measure Y) (L : ℝ≥0) (c : ℝ) (f : X → Lp ℝ p ν),
      0 < c ∧ LipschitzWith L f ∧ ∀ u v : X, u ≠ v → c * dist u v ^ α ≤ ‖f u - f v‖

/-- Unfolding identity for `HasLpCompressionExp`. -/
theorem hasLpCompressionExp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type u) [PseudoMetricSpace X]
    (α : ℝ) : HasLpCompressionExp p X α = (α ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ (Y : Type u) (_ : MeasurableSpace Y) (ν : Measure Y) (L : ℝ≥0) (c : ℝ) (f : X → Lp ℝ p ν),
        0 < c ∧ LipschitzWith L f ∧ ∀ u v : X, u ≠ v → c * dist u v ^ α ≤ ‖f u - f v‖) := by rfl

/-- Characterization of `HasLpCompressionExp`. -/
@[simp, grind =] theorem hasLpCompressionExp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type u}
    [PseudoMetricSpace X] {α : ℝ} : HasLpCompressionExp p X α ↔ α ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ (Y : Type u) (_ : MeasurableSpace Y) (ν : Measure Y) (L : ℝ≥0) (c : ℝ) (f : X → Lp ℝ p ν),
        0 < c ∧ LipschitzWith L f ∧ ∀ u v : X, u ≠ v → c * dist u v ^ α ≤ ‖f u - f v‖ := by rfl

/-- For $\alpha > 0$, `HasLpCompressionExp` holds without the $u \ne v$ guard since
$0^\alpha = 0$. -/
theorem hasLpCompressionExp_iff_forall_of_pos {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type u}
    [PseudoMetricSpace X] {α : ℝ} (hα : 0 < α) : HasLpCompressionExp p X α ↔ α ≤ 1 ∧
      ∃ (Y : Type u) (_ : MeasurableSpace Y) (ν : Measure Y) (L : ℝ≥0) (c : ℝ) (f : X → Lp ℝ p ν),
        0 < c ∧ LipschitzWith L f ∧ ∀ u v : X, c * dist u v ^ α ≤ ‖f u - f v‖ := by
  rw [hasLpCompressionExp_def, Set.mem_Icc]
  refine ⟨fun ⟨⟨_, hα1⟩, Y, mY, ν, L, c, f, hc, hLip, hb⟩ ↦
    ⟨hα1, Y, mY, ν, L, c, f, hc, hLip, fun u v ↦ ?_⟩,
    fun ⟨hα1, Y, mY, ν, L, c, f, hc, hLip, hb⟩ ↦
      ⟨⟨hα.le, hα1⟩, Y, mY, ν, L, c, f, hc, hLip, fun u v _ ↦ hb u v⟩⟩
  by_cases huv : u = v
  · subst huv; simp [Real.zero_rpow hα.ne']
  · exact hb u v huv

/-- Universe-lifting constructor for `HasLpCompressionExp` from $(Y, \nu)$ in `Type w`. -/
theorem HasLpCompressionExp.of_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type u} [PseudoMetricSpace X]
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {Y : Type w} [MeasurableSpace Y] (ν : Measure Y)
    {L : ℝ≥0} {c : ℝ} (hc : 0 < c) {f : X → Lp ℝ p ν} (hLip : LipschitzWith L f)
    (hb : ∀ u v : X, u ≠ v → c * dist u v ^ α ≤ ‖f u - f v‖) : HasLpCompressionExp p X α := by
  obtain ⟨Y', mY', ν', f', hiso⟩ := exists_type_u_lp_isometry p ν f
  have hLip' : LipschitzWith L f' := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_eq_norm, hiso u v, ← dist_eq_norm]; exact hLip.dist_le_mul u v
  exact ⟨hα, Y', mY', ν', L, c, f', hc, hLip',
    fun u v huv ↦ (hb u v huv).trans_eq (hiso u v).symm⟩

/-- $L^p$-compression exponent $\alpha_p^*(X)$ ($1 \le p$) of a pseudometric space $X$. -/
noncomputable def lpCompressionExp (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type u)
    [PseudoMetricSpace X] : ℝ := sSup {α : ℝ | HasLpCompressionExp p X α}

/-- Unfolding identity for `lpCompressionExp`. -/
theorem lpCompressionExp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type u) [PseudoMetricSpace X] :
    lpCompressionExp p X = sSup {α : ℝ | HasLpCompressionExp p X α} := by rfl

/-- $L^1$-compression exponent $\alpha_1^*(X)$ of a pseudometric space $X$. -/
noncomputable def l1CompressionExp (X : Type u) [PseudoMetricSpace X] : ℝ := lpCompressionExp 1 X

/-- Unfolding identity for `l1CompressionExp`. -/
theorem l1CompressionExp_def (X : Type u) [PseudoMetricSpace X] :
    l1CompressionExp X = lpCompressionExp 1 X := by rfl

/-- $L^1$-compression exponent $\alpha_1^*(G)$ of a connected graph $G$. -/
noncomputable def graphL1CompressionExp {V : Type u} (G : SimpleGraph V) (hG : G.Connected) : ℝ :=
  @l1CompressionExp V hG.metricSpace.toPseudoMetricSpace

/-- Unfolding identity for `graphL1CompressionExp`. -/
theorem graphL1CompressionExp_def {V : Type u} (G : SimpleGraph V) (hG : G.Connected) :
    graphL1CompressionExp G hG = @l1CompressionExp V hG.metricSpace.toPseudoMetricSpace := by rfl

/-- $L^p$-compression exponent $\alpha_p^*(G)$ ($1 \le p$) of a connected graph $G$. -/
noncomputable def graphLpCompressionExp (p : ℝ≥0∞) [Fact (1 ≤ p)] {V : Type u}
    (G : SimpleGraph V) (hG : G.Connected) : ℝ :=
  @lpCompressionExp p _ V hG.metricSpace.toPseudoMetricSpace

/-- Unfolding identity for `graphLpCompressionExp`. -/
theorem graphLpCompressionExp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {V : Type u} (G : SimpleGraph V)
    (hG : G.Connected) : graphLpCompressionExp p G hG =
      @lpCompressionExp p _ V hG.metricSpace.toPseudoMetricSpace := by rfl

/-! #### Group and Cayley Graph Bridges -/

section CayleyGenSet

variable {Γ : Type u} [Group Γ]

/-- Finite symmetric Cayley generating set $S \subseteq \Gamma$ ($S$ finite, $S^{-1} = S$,
$\langle S \rangle = \Gamma$). -/
def IsCayleyGenSet (S : Set Γ) : Prop := S.Finite ∧ S⁻¹ = S ∧ Subgroup.closure S = ⊤

/-- Unfolding identity for `IsCayleyGenSet`. -/
theorem isCayleyGenSet_def (S : Set Γ) :
    IsCayleyGenSet S = (S.Finite ∧ S⁻¹ = S ∧ Subgroup.closure S = ⊤) := by rfl

/-- Characterization of `IsCayleyGenSet`. -/
@[simp, grind =] theorem isCayleyGenSet_iff {S : Set Γ} :
    IsCayleyGenSet S ↔ S.Finite ∧ S⁻¹ = S ∧ Subgroup.closure S = ⊤ := by rfl

/-- Finiteness projection for `IsCayleyGenSet`. -/
theorem IsCayleyGenSet.finite {S : Set Γ} (hS : IsCayleyGenSet S) : S.Finite := hS.1

/-- Inversion symmetry projection for `IsCayleyGenSet`. -/
theorem IsCayleyGenSet.inv_eq_self {S : Set Γ} (hS : IsCayleyGenSet S) : S⁻¹ = S := hS.2.1

/-- Subgroup generation projection for `IsCayleyGenSet`. -/
theorem IsCayleyGenSet.closure_eq_top {S : Set Γ} (hS : IsCayleyGenSet S) :
    Subgroup.closure S = ⊤ := hS.2.2

/-- Inserting $1$ into an `IsCayleyGenSet` yields a `Group.IsFiniteSymmGenSet`. -/
theorem IsCayleyGenSet.isFiniteSymmGenSet_insert_one {S : Set Γ} (hS : IsCayleyGenSet S) :
    Group.IsFiniteSymmGenSet (insert (1 : Γ) S) := by
  refine ⟨hS.finite.insert 1, Set.mem_insert 1 S, ?_,
    eq_top_iff.mpr (hS.closure_eq_top ▸ Subgroup.closure_mono (Set.subset_insert 1 S))⟩
  ext x; simp only [Set.mem_inv, Set.mem_insert_iff, inv_eq_one]
  exact or_congr_right ⟨fun h ↦ by rw [← hS.inv_eq_self, Set.mem_inv, inv_inv] at h; exact h,
    fun h ↦ by rw [← hS.inv_eq_self, Set.mem_inv, inv_inv]; exact h⟩

/-- Every `Group.IsFiniteSymmGenSet` is an `IsCayleyGenSet`. -/
theorem IsCayleyGenSet.of_isFiniteSymmGenSet {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S) :
    IsCayleyGenSet S := ⟨hS.finite, hS.inv_eq_self, hS.closure_eq_top⟩

private lemma walk_inv_mul_mem_cayleyBall {S : Set Γ} (hSymm : S⁻¹ = S) {x y : Γ}
    (w : (SimpleGraph.mulCayley S).Walk x y) : x⁻¹ * y ∈ Group.cayleyBall S w.length := by
  induction w with
  | nil => simp
  | @cons u v z hadj _ ih =>
    rw [SimpleGraph.Walk.length_cons, Group.cayleyBall_def, pow_succ']
    have huv : u⁻¹ * v ∈ S := by
      rcases (SimpleGraph.mulCayley_adj S u v).mp hadj with ⟨-, h₁ | h₂⟩
      · exact h₁
      · rw [← hSymm, Set.mem_inv, mul_inv_rev, inv_inv]; exact h₂
    exact ⟨u⁻¹ * v, huv, v⁻¹ * z, ih, by group⟩

private lemma exists_walk_mulCayley_of_inv_mul_mem {S : Set Γ} :
    ∀ (n : ℕ) {x y : Γ}, x⁻¹ * y ∈ Group.cayleyBall S n →
      ∃ w : (SimpleGraph.mulCayley S).Walk x y, w.length ≤ n
  | 0, x, y, hmem => by
    obtain rfl : x = y := inv_mul_eq_one.mp (by simpa [Group.cayleyBall_zero] using hmem)
    exact ⟨.nil, le_rfl⟩
  | n + 1, x, y, hmem => by
    rcases (Group.cayleyBall_succ S n ▸ hmem) with ⟨a, ha, s, hs, has⟩
    let z : Γ := x * a
    obtain ⟨w₀, hw₀⟩ := exists_walk_mulCayley_of_inv_mul_mem n (x := x) (y := z) (by simpa [z])
    by_cases hEq : z = y
    · subst hEq; exact ⟨w₀, hw₀.trans (Nat.le_succ n)⟩
    · have hzy : z⁻¹ * y ∈ S := by
        have hcalc : z⁻¹ * y = s := by
          calc z⁻¹ * y = a⁻¹ * (x⁻¹ * y) := by dsimp [z]; group
            _ = a⁻¹ * (a * s) := by rw [← (has : a * s = x⁻¹ * y)]
            _ = s := inv_mul_cancel_left a s
        rwa [hcalc]
      let e : (SimpleGraph.mulCayley S).Walk z y :=
        .cons ((SimpleGraph.mulCayley_adj S z y).mpr ⟨hEq, Or.inl hzy⟩) .nil
      refine ⟨w₀.append e, ?_⟩
      rw [SimpleGraph.Walk.length_append]; simpa [e] using Nat.add_le_add_right hw₀ 1

/-- Connectedness of `SimpleGraph.mulCayley S` for `IsCayleyGenSet S`. -/
theorem IsCayleyGenSet.connected_mulCayley {S : Set Γ} (hS : IsCayleyGenSet S) :
    (SimpleGraph.mulCayley S).Connected := by
  rw [← SimpleGraph.mulCayley_insert_one (s := S)]; refine ⟨fun g h ↦ ?_⟩
  obtain ⟨n, hn⟩ := hS.isFiniteSymmGenSet_insert_one.exists_mem_cayleyBall (g⁻¹ * h)
  obtain ⟨w, _⟩ := exists_walk_mulCayley_of_inv_mul_mem n hn; exact ⟨w⟩

/-- Local finiteness of `SimpleGraph.mulCayley S` for `IsCayleyGenSet S`. -/
@[instance_reducible]
noncomputable def IsCayleyGenSet.locallyFinite_mulCayley {S : Set Γ} (hS : IsCayleyGenSet S) :
    (SimpleGraph.mulCayley S).LocallyFinite := fun x ↦ by
  refine ((hS.finite.image (x * ·)).subset fun y hy ↦ ?_).fintype
  rcases (SimpleGraph.mulCayley_adj S x y).mp hy with ⟨-, h₁ | h₂⟩
  · exact ⟨x⁻¹ * y, h₁, mul_inv_cancel_left x y⟩
  · exact ⟨x⁻¹ * y, by rw [← hS.inv_eq_self, Set.mem_inv, mul_inv_rev, inv_inv]; exact h₂,
      mul_inv_cancel_left x y⟩

/-- Graph distance on `SimpleGraph.mulCayley S` equals `Group.cayleyWordDist (insert 1 S)`. -/
theorem IsCayleyGenSet.mulCayley_dist_eq {S : Set Γ} (hS : IsCayleyGenSet S) (g h : Γ) :
    (SimpleGraph.mulCayley S).dist g h = Group.cayleyWordDist (insert (1 : Γ) S) g h := by
  let S₁ : Set Γ := insert (1 : Γ) S
  have hS₁ : Group.IsFiniteSymmGenSet S₁ := hS.isFiniteSymmGenSet_insert_one
  have hconn : (SimpleGraph.mulCayley S₁).Connected :=
    (SimpleGraph.mulCayley_insert_one (s := S)).symm ▸ hS.connected_mulCayley
  rw [← SimpleGraph.mulCayley_insert_one (s := S)]
  obtain ⟨w_geo, hw_geo⟩ := (hconn g h).exists_walk_length_eq_dist
  obtain ⟨w_up, hw_up⟩ := exists_walk_mulCayley_of_inv_mul_mem (Group.cayleyWordDist S₁ g h)
    (hS₁.mem_cayleyBall_cayleyWordLength (g⁻¹ * h))
  refine le_antisymm ((SimpleGraph.dist_le w_up).trans hw_up) ?_
  rw [← hw_geo, Group.cayleyWordDist_def, hS₁.cayleyWordLength_le_iff]
  exact walk_inv_mul_mem_cayleyBall hS₁.inv_eq_self w_geo

/-- Equality of `MetricSpace` structures between `mulCayley S` and `wordMetricSpace`. -/
theorem IsCayleyGenSet.mulCayley_metricSpace_eq {S : Set Γ} (hS : IsCayleyGenSet S) :
    hS.connected_mulCayley.metricSpace = hS.isFiniteSymmGenSet_insert_one.wordMetricSpace := by
  ext g h; rw [SimpleGraph.Connected.metricSpace_dist_eq,
    Group.IsFiniteSymmGenSet.wordMetricSpace_dist, hS.mulCayley_dist_eq]

private lemma wordMetric_biLipschitz {S₁ S₂ : Set Γ} (hS₁ : Group.IsFiniteSymmGenSet S₁)
    (hS₂ : Group.IsFiniteSymmGenSet S₂) : ∃ L : ℕ, 1 ≤ L ∧ ∀ g h : Γ,
      Group.cayleyWordDist S₁ g h ≤ L * Group.cayleyWordDist S₂ g h ∧
      Group.cayleyWordDist S₂ g h ≤ L * Group.cayleyWordDist S₁ g h := by
  obtain ⟨L, hL, hb⟩ := Group.exists_cayleyBall_subset_mul_of_isFiniteSymmGenSet hS₁ hS₂
  exact ⟨L, hL, fun g h ↦
    ⟨hS₁.cayleyWordLength_le_iff.mpr ((hb _).2 (hS₂.mem_cayleyBall_cayleyWordLength (g⁻¹ * h))),
     hS₂.cayleyWordLength_le_iff.mpr ((hb _).1 (hS₁.mem_cayleyBall_cayleyWordLength (g⁻¹ * h)))⟩⟩

private lemma admitsHilbertCoarseEmbedding_wordMetricSpace_mono {A B : Set Γ}
    (hA : Group.IsFiniteSymmGenSet A) (hB : Group.IsFiniteSymmGenSet B)
    (hEmb : @AdmitsHilbertCoarseEmbedding Γ hA.wordMetricSpace.toPseudoMetricSpace) :
    @AdmitsHilbertCoarseEmbedding Γ hB.wordMetricSpace.toPseudoMetricSpace := by
  obtain ⟨L, hL, hbi⟩ := wordMetric_biLipschitz hA hB
  rw [@admitsHilbertCoarseEmbedding_iff_control Γ hA.wordMetricSpace.toPseudoMetricSpace] at hEmb
  rw [@admitsHilbertCoarseEmbedding_iff_control Γ hB.wordMetricSpace.toPseudoMetricSpace]
  obtain ⟨H, nH, iH, cH, f, ρ₁, ρ₂, hρ₁, hρ₂, hρ₂0, ht, hb⟩ := hEmb
  have hL0 : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  refine ⟨H, nH, iH, cH, f, fun t ↦ ρ₁ (t / (L : ℝ)), fun t ↦ ρ₂ ((L : ℝ) * t),
    fun _ _ hab ↦ hρ₁ (div_le_div_of_nonneg_right hab hL0.le),
    fun _ _ hab ↦ hρ₂ (mul_le_mul_of_nonneg_left hab hL0.le),
    fun t ht0 ↦ hρ₂0 _ (mul_nonneg hL0.le ht0),
    ht.comp (Filter.Tendsto.atTop_div_const hL0 Filter.tendsto_id), fun u v ↦ ?_⟩
  change ρ₁ ((Group.cayleyWordDist B u v : ℝ) / (L : ℝ)) ≤ ‖f u - f v‖ ∧
    ‖f u - f v‖ ≤ ρ₂ ((L : ℝ) * (Group.cayleyWordDist B u v : ℝ))
  have huv : ρ₁ (Group.cayleyWordDist A u v : ℝ) ≤ ‖f u - f v‖ ∧
      ‖f u - f v‖ ≤ ρ₂ (Group.cayleyWordDist A u v : ℝ) := hb u v
  exact ⟨(hρ₁ ((div_le_iff₀' hL0).mpr (by exact_mod_cast (hbi u v).2))).trans huv.1,
    huv.2.trans (hρ₂ (by exact_mod_cast (hbi u v).1))⟩

/-- Independence of `AdmitsHilbertCoarseEmbedding` from `Group.IsFiniteSymmGenSet`. -/
theorem admitsHilbertCoarseEmbedding_wordMetricSpace_iff {S₁ S₂ : Set Γ}
    (hS₁ : Group.IsFiniteSymmGenSet S₁) (hS₂ : Group.IsFiniteSymmGenSet S₂) :
    @AdmitsHilbertCoarseEmbedding Γ hS₁.wordMetricSpace.toPseudoMetricSpace ↔
      @AdmitsHilbertCoarseEmbedding Γ hS₂.wordMetricSpace.toPseudoMetricSpace :=
  ⟨admitsHilbertCoarseEmbedding_wordMetricSpace_mono hS₁ hS₂,
   admitsHilbertCoarseEmbedding_wordMetricSpace_mono hS₂ hS₁⟩

private lemma hasLpCompressionExp_wordMetricSpace_mono (p : ℝ≥0∞) [Fact (1 ≤ p)] {A B : Set Γ}
    (hA : Group.IsFiniteSymmGenSet A) (hB : Group.IsFiniteSymmGenSet B) {α : ℝ}
    (hExp : @HasLpCompressionExp p _ Γ hA.wordMetricSpace.toPseudoMetricSpace α) :
    @HasLpCompressionExp p _ Γ hB.wordMetricSpace.toPseudoMetricSpace α := by
  obtain ⟨K, hK, hbi⟩ := wordMetric_biLipschitz hA hB
  rw [@hasLpCompressionExp_def p _ Γ hA.wordMetricSpace.toPseudoMetricSpace α] at hExp
  rw [@hasLpCompressionExp_def p _ Γ hB.wordMetricSpace.toPseudoMetricSpace α]
  rcases hExp with ⟨hα, Y, mY, ν, L, c, f, hc, hLip, hb⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  refine ⟨hα, Y, mY, ν, L * (K : ℝ≥0), c / (K : ℝ) ^ α, f,
    div_pos hc (Real.rpow_pos_of_pos hKpos α), ?_, fun u v huv ↦ ?_⟩
  · refine @LipschitzWith.of_dist_le_mul Γ (Lp ℝ p ν)
      hB.wordMetricSpace.toPseudoMetricSpace _ (L * (K : ℝ≥0)) f fun u v ↦ ?_
    calc dist (f u) (f v)
        ≤ (L : ℝ) * (Group.cayleyWordDist A u v : ℝ) :=
          @LipschitzWith.dist_le_mul Γ (Lp ℝ p ν)
            hA.wordMetricSpace.toPseudoMetricSpace _ L f hLip u v
      _ ≤ (L : ℝ) * ((K : ℝ) * (Group.cayleyWordDist B u v : ℝ)) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast (hbi u v).1) L.coe_nonneg
      _ = ↑(L * (K : ℝ≥0)) * (Group.cayleyWordDist B u v : ℝ) := by push_cast; ring
  · change (c / (K : ℝ) ^ α) * (Group.cayleyWordDist B u v : ℝ) ^ α ≤ ‖f u - f v‖
    have hdB : (Group.cayleyWordDist B u v : ℝ) ≤
        (K : ℝ) * (Group.cayleyWordDist A u v : ℝ) := by exact_mod_cast (hbi u v).2
    calc (c / (K : ℝ) ^ α) * (Group.cayleyWordDist B u v : ℝ) ^ α
        ≤ (c / (K : ℝ) ^ α) * ((K : ℝ) * (Group.cayleyWordDist A u v : ℝ)) ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hdB hα.1) (by positivity)
      _ = c * (Group.cayleyWordDist A u v : ℝ) ^ α := by
          rw [Real.mul_rpow hKpos.le (by positivity)]
          field_simp [(Real.rpow_pos_of_pos hKpos α).ne']
      _ ≤ ‖f u - f v‖ := hb u v huv

/-- Independence of `HasLpCompressionExp` from `Group.IsFiniteSymmGenSet`. -/
theorem hasLpCompressionExp_wordMetricSpace_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {S₁ S₂ : Set Γ}
    (hS₁ : Group.IsFiniteSymmGenSet S₁) (hS₂ : Group.IsFiniteSymmGenSet S₂) (α : ℝ) :
    @HasLpCompressionExp p _ Γ hS₁.wordMetricSpace.toPseudoMetricSpace α ↔
      @HasLpCompressionExp p _ Γ hS₂.wordMetricSpace.toPseudoMetricSpace α :=
  ⟨hasLpCompressionExp_wordMetricSpace_mono p hS₁ hS₂,
   hasLpCompressionExp_wordMetricSpace_mono p hS₂ hS₁⟩

/-- Independence of `lpCompressionExp` from `Group.IsFiniteSymmGenSet`. -/
theorem lpCompressionExp_wordMetricSpace_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] {S₁ S₂ : Set Γ}
    (hS₁ : Group.IsFiniteSymmGenSet S₁) (hS₂ : Group.IsFiniteSymmGenSet S₂) :
    @lpCompressionExp p _ Γ hS₁.wordMetricSpace.toPseudoMetricSpace =
      @lpCompressionExp p _ Γ hS₂.wordMetricSpace.toPseudoMetricSpace := by
  simp only [lpCompressionExp_def, hasLpCompressionExp_wordMetricSpace_iff p hS₁ hS₂]

end CayleyGenSet

/-- Hilbert coarse embeddability of a finitely generated group $\Gamma$. -/
def GroupAdmitsHilbertCoarseEmbedding (Γ : Type u) [Group Γ] [Group.FG Γ] : Prop :=
  @AdmitsHilbertCoarseEmbedding Γ (Classical.choose_spec
    (Group.exists_isFiniteSymmGenSet Γ)).wordMetricSpace.toPseudoMetricSpace

/-- Unfolding identity for `GroupAdmitsHilbertCoarseEmbedding`. -/
theorem groupAdmitsHilbertCoarseEmbedding_def (Γ : Type u) [Group Γ] [Group.FG Γ] :
    GroupAdmitsHilbertCoarseEmbedding Γ = @AdmitsHilbertCoarseEmbedding Γ (Classical.choose_spec
      (Group.exists_isFiniteSymmGenSet Γ)).wordMetricSpace.toPseudoMetricSpace := by rfl

/-- `GroupAdmitsHilbertCoarseEmbedding Γ` holds iff `AdmitsHilbertCoarseEmbedding` holds for any
`Group.IsFiniteSymmGenSet`. -/
theorem groupAdmitsHilbertCoarseEmbedding_iff_of_isFiniteSymmGenSet {Γ : Type u} [Group Γ]
    [Group.FG Γ] {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S) :
    GroupAdmitsHilbertCoarseEmbedding Γ ↔
      @AdmitsHilbertCoarseEmbedding Γ hS.wordMetricSpace.toPseudoMetricSpace := by
  rw [groupAdmitsHilbertCoarseEmbedding_def]
  exact admitsHilbertCoarseEmbedding_wordMetricSpace_iff _ hS

/-- Existential generating-set characterization of `GroupAdmitsHilbertCoarseEmbedding`. -/
theorem groupAdmitsHilbertCoarseEmbedding_iff_exists {Γ : Type u} [Group Γ] [Group.FG Γ] :
    GroupAdmitsHilbertCoarseEmbedding Γ ↔ ∃ (S : Set Γ) (hS : Group.IsFiniteSymmGenSet S),
      @AdmitsHilbertCoarseEmbedding Γ hS.wordMetricSpace.toPseudoMetricSpace :=
  ⟨fun h ↦ ⟨_, Classical.choose_spec (Group.exists_isFiniteSymmGenSet Γ), h⟩,
   fun ⟨_, hS, h⟩ ↦ (groupAdmitsHilbertCoarseEmbedding_iff_of_isFiniteSymmGenSet hS).mpr h⟩

/-- Equivalence between `GroupAdmitsHilbertCoarseEmbedding Γ` and
`GraphAdmitsHilbertCoarseEmbedding (SimpleGraph.mulCayley S)`. -/
theorem IsCayleyGenSet.groupAdmitsHilbertCoarseEmbedding_iff {Γ : Type u} [Group Γ] [Group.FG Γ]
    {S : Set Γ} (hS : IsCayleyGenSet S) : GroupAdmitsHilbertCoarseEmbedding Γ ↔
      GraphAdmitsHilbertCoarseEmbedding (SimpleGraph.mulCayley S) hS.connected_mulCayley := by
  rw [groupAdmitsHilbertCoarseEmbedding_iff_of_isFiniteSymmGenSet hS.isFiniteSymmGenSet_insert_one,
    graphAdmitsHilbertCoarseEmbedding_def, hS.mulCayley_metricSpace_eq]

/-- $L^1$-compression exponent $\alpha_1^*(\Gamma)$ of a finitely generated group $\Gamma$. -/
noncomputable def groupL1CompressionExp (Γ : Type u) [Group Γ] [Group.FG Γ] : ℝ :=
  @l1CompressionExp Γ (Classical.choose_spec
    (Group.exists_isFiniteSymmGenSet Γ)).wordMetricSpace.toPseudoMetricSpace

/-- Unfolding identity for `groupL1CompressionExp`. -/
theorem groupL1CompressionExp_def (Γ : Type u) [Group Γ] [Group.FG Γ] :
    groupL1CompressionExp Γ = @l1CompressionExp Γ (Classical.choose_spec
      (Group.exists_isFiniteSymmGenSet Γ)).wordMetricSpace.toPseudoMetricSpace := by rfl

/-- `groupL1CompressionExp Γ` equals `l1CompressionExp` for any `Group.IsFiniteSymmGenSet`. -/
theorem groupL1CompressionExp_eq_of_isFiniteSymmGenSet {Γ : Type u} [Group Γ] [Group.FG Γ]
    {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S) :
    groupL1CompressionExp Γ = @l1CompressionExp Γ hS.wordMetricSpace.toPseudoMetricSpace := by
  rw [groupL1CompressionExp_def, @l1CompressionExp_def Γ (Classical.choose_spec
    (Group.exists_isFiniteSymmGenSet Γ)).wordMetricSpace.toPseudoMetricSpace,
    @l1CompressionExp_def Γ hS.wordMetricSpace.toPseudoMetricSpace]
  exact lpCompressionExp_wordMetricSpace_eq 1 _ hS

/-- For any `IsCayleyGenSet S`, `groupL1CompressionExp Γ` equals
`graphL1CompressionExp (SimpleGraph.mulCayley S)`. -/
theorem IsCayleyGenSet.groupL1CompressionExp_eq_graphL1CompressionExp {Γ : Type u} [Group Γ]
    [Group.FG Γ] {S : Set Γ} (hS : IsCayleyGenSet S) : groupL1CompressionExp Γ =
      graphL1CompressionExp (SimpleGraph.mulCayley S) hS.connected_mulCayley := by
  rw [groupL1CompressionExp_eq_of_isFiniteSymmGenSet hS.isFiniteSymmGenSet_insert_one,
    graphL1CompressionExp_def, hS.mulCayley_metricSpace_eq]

end CoarseAndCompression

end Papers.arxiv_2406_04222
