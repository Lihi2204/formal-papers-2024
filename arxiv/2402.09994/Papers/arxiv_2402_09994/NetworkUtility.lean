module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Yixin Tao, László A. Végh,
   "Approximating Competitive Equilibrium by Nash Welfare", arXiv:2402.09994 (v3),
   https://arxiv.org/abs/2402.09994v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2402_09994.Utility
public import Papers.arxiv_2402_09994.GaleDemand

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Generalized Network Utilities and Special Cases (`arxiv-2402.09994`, Section 2.1)

Formalization of generalized network utility functions (`GeneralizedNetwork`,
`IsGeneralizedNetworkUtility`, Definition 2.5), Proposition 2.6 (`prop:gnuf-basic`) establishing
continuity, concavity, monotonicity, and polyhedral sequential demand attainment, and network
representations of separable piecewise linear concave (SPLC), Leontief-free, and production
utilities (Figure 2, `fig:utilities-production`).

## Main declarations

- **Network carrier and utility**: `GeneralizedNetwork`, `GeneralizedNetwork.supplySet`,
  `GeneralizedNetwork.supplyVec`, `GeneralizedNetwork.IsFeasible`, `GeneralizedNetwork.utility`,
  `IsGeneralizedNetworkUtility`.
- **Utility axioms and attainment (`prop:gnuf-basic`)**: `GeneralizedNetwork.continuousOn_utility`,
  `GeneralizedNetwork.isUtilityFun`, `isUtilityFun_of_isGeneralizedNetworkUtility`,
  `GeneralizedNetwork.hasSequentialDemandAttainment`,
  `hasSequentialDemandAttainment_of_isGeneralizedNetworkUtility`,
  `galePriceDomain_eq_nonnegOrthant_of_network`.
- **SPLC, Leontief-free, and production embeddings**: `splcNetwork`, `splcUtility`,
  `splcUtility_isGeneralizedNetworkUtility`, `leontiefFreeNetwork`, `leontiefFreeUtility`,
  `leontiefFreeUtility_isGeneralizedNetworkUtility`, `productionNetwork`, `productionUtility`,
  `productionUtility_isGeneralizedNetworkUtility`.

## Source correspondence

- `setting.tex`, Section `\label{sec:utility}` (lines 63--118):
  Definition 2.5 (generalized network utilities), Proposition `\label{prop:gnuf-basic}`, SPLC and
  Leontief-free special cases, and Utilities from production / Figure 2.

## Formalization notes

- None.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2402_09994

namespace GeneralizedFlow

/-- A directed generalized flow network with sink vertex, edge capacities, and positive gains. -/
@[ext] structure GeneralizedFlowNetwork (V E : Type*) where
  /-- Source vertex of each directed edge. -/
  src : E → V
  /-- Destination vertex of each directed edge. -/
  dst : E → V
  /-- Designated sink vertex. -/
  sink : V
  /-- Nonnegative capacity of each edge. -/
  cap : E → ℝ
  /-- Strictly positive gain factor of each edge. -/
  gain : E → ℝ
  /-- Every edge capacity is nonnegative. -/
  cap_nonneg : ∀ e, 0 ≤ cap e
  /-- Every edge gain factor is strictly positive. -/
  gain_pos : ∀ e, 0 < gain e

section Basic

variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- Net inflow into vertex `v` under edge flow `f` in a generalized flow network `N`. -/
def netFlow (N : GeneralizedFlowNetwork V E) (f : E → ℝ) (v : V) : ℝ :=
  (∑ e : E, if N.dst e = v then N.gain e * f e else 0) -
    (∑ e : E, if N.src e = v then f e else 0)

theorem netFlow_def (N : GeneralizedFlowNetwork V E) (f : E → ℝ) (v : V) :
    netFlow N f v =
      (∑ e : E, if N.dst e = v then N.gain e * f e else 0) -
        (∑ e : E, if N.src e = v then f e else 0) := rfl

@[simp] theorem netFlow_zero (N : GeneralizedFlowNetwork V E) (v : V) :
    netFlow N 0 v = 0 := by simp [netFlow]

theorem netFlow_add (N : GeneralizedFlowNetwork V E) (f g : E → ℝ) (v : V) :
    netFlow N (f + g) v = netFlow N f v + netFlow N g v := by
  simp only [netFlow, Pi.add_apply]
  have h1 : (∑ e : E, if N.dst e = v then N.gain e * (f e + g e) else 0) =
      (∑ e : E, if N.dst e = v then N.gain e * f e else 0) +
        (∑ e : E, if N.dst e = v then N.gain e * g e else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
  have h2 : (∑ e : E, if N.src e = v then f e + g e else 0) =
      (∑ e : E, if N.src e = v then f e else 0) +
        (∑ e : E, if N.src e = v then g e else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
  rw [h1, h2]; ring

theorem netFlow_smul (N : GeneralizedFlowNetwork V E) (c : ℝ) (f : E → ℝ) (v : V) :
    netFlow N (c • f) v = c * netFlow N f v := by
  simp only [netFlow, Pi.smul_apply, smul_eq_mul]
  have h1 : (∑ e : E, if N.dst e = v then N.gain e * (c * f e) else 0) =
      c * ∑ e : E, if N.dst e = v then N.gain e * f e else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
  have h2 : (∑ e : E, if N.src e = v then c * f e else 0) =
      c * ∑ e : E, if N.src e = v then f e else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
  rw [h1, h2]; ring

theorem netFlow_sub (N : GeneralizedFlowNetwork V E) (f g : E → ℝ) (v : V) :
    netFlow N (f - g) v = netFlow N f v - netFlow N g v := by
  have h : f - g = f + (-1 : ℝ) • g := by ext e; simp [sub_eq_add_neg]
  rw [h, netFlow_add, netFlow_smul]; ring

theorem sum_mul_netFlow [Fintype V] (N : GeneralizedFlowNetwork V E) (f : E → ℝ) (pi : V → ℝ) :
    (∑ v : V, pi v * netFlow N f v) =
      ∑ e : E, (N.gain e * pi (N.dst e) - pi (N.src e)) * f e := by
  simp only [netFlow, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have hs1 : (∑ v : V, ∑ e : E, pi v * if N.dst e = v then N.gain e * f e else 0) =
      ∑ e : E, ∑ v : V, pi v * if N.dst e = v then N.gain e * f e else 0 := Finset.sum_comm
  have hs2 : (∑ v : V, ∑ e : E, pi v * if N.src e = v then f e else 0) =
      ∑ e : E, ∑ v : V, pi v * if N.src e = v then f e else 0 := Finset.sum_comm
  rw [hs1, hs2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h1 : (∑ v : V, pi v * if N.dst e = v then N.gain e * f e else 0) =
      pi (N.dst e) * (N.gain e * f e) := by
    have : ∀ v : V, pi v * (if N.dst e = v then N.gain e * f e else 0) =
        if N.dst e = v then pi v * (N.gain e * f e) else 0 := fun v ↦ by split_ifs <;> ring
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h2 : (∑ v : V, pi v * if N.src e = v then f e else 0) = pi (N.src e) * f e := by
    have : ∀ v : V, pi v * (if N.src e = v then f e else 0) =
        if N.src e = v then pi v * f e else 0 := fun v ↦ by split_ifs <;> ring
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [h1, h2]; ring

private lemma continuous_sum_gf {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (F : ι → α → ℝ) (h : ∀ i ∈ s, Continuous (F i)) : Continuous fun a ↦ ∑ i ∈ s, F i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma continuous_netFlow (N : GeneralizedFlowNetwork V E) (v : V) :
    Continuous fun f : E → ℝ ↦ netFlow N f v := by
  simp only [netFlow]
  refine Continuous.sub (continuous_sum_gf _ _ fun e _ ↦ ?_) (continuous_sum_gf _ _ fun e _ ↦ ?_)
  · by_cases h : N.dst e = v
    · simp only [h, ↓reduceIte]; exact continuous_const.mul (continuous_apply e)
    · simp only [h, ↓reduceIte]; exact continuous_const
  · by_cases h : N.src e = v
    · simp only [h, ↓reduceIte]; exact continuous_apply e
    · simp only [h, ↓reduceIte]; exact continuous_const

private lemma tendsto_sum_atTop_gf {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ) (l : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (a i) atTop (𝓝 (l i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, a i k) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Feasibility of an edge flow `f` in `N` with supply set `S` and supply vector `y`. -/
def IsFeasibleFlow (N : GeneralizedFlowNetwork V E) (S : Set V) (y : V → ℝ) (f : E → ℝ) : Prop :=
  (∀ e, 0 ≤ f e ∧ f e ≤ N.cap e) ∧
    (∀ v ∈ S, -y v ≤ netFlow N f v) ∧
    (∀ v, v ∉ S → v ≠ N.sink → 0 ≤ netFlow N f v)

theorem isFeasibleFlow_iff (N : GeneralizedFlowNetwork V E) (S : Set V) (y : V → ℝ) (f : E → ℝ) :
    IsFeasibleFlow N S y f ↔
      (∀ e, 0 ≤ f e ∧ f e ≤ N.cap e) ∧
        (∀ v ∈ S, -y v ≤ netFlow N f v) ∧
        (∀ v, v ∉ S → v ≠ N.sink → 0 ≤ netFlow N f v) := Iff.rfl

theorem IsFeasibleFlow.nonneg {N : GeneralizedFlowNetwork V E} {S : Set V} {y : V → ℝ}
    {f : E → ℝ} (hf : IsFeasibleFlow N S y f) (e : E) : 0 ≤ f e := (hf.1 e).1

theorem IsFeasibleFlow.le_cap {N : GeneralizedFlowNetwork V E} {S : Set V} {y : V → ℝ}
    {f : E → ℝ} (hf : IsFeasibleFlow N S y f) (e : E) : f e ≤ N.cap e := (hf.1 e).2

theorem IsFeasibleFlow.supply_le_netFlow {N : GeneralizedFlowNetwork V E} {S : Set V} {y : V → ℝ}
    {f : E → ℝ} (hf : IsFeasibleFlow N S y f) {v : V} (hv : v ∈ S) :
    -y v ≤ netFlow N f v := hf.2.1 v hv

theorem IsFeasibleFlow.zero_le_netFlow {N : GeneralizedFlowNetwork V E} {S : Set V} {y : V → ℝ}
    {f : E → ℝ} (hf : IsFeasibleFlow N S y f) {v : V} (hvS : v ∉ S) (hvt : v ≠ N.sink) :
    0 ≤ netFlow N f v := hf.2.2 v hvS hvt

theorem isFeasibleFlow_zero (N : GeneralizedFlowNetwork V E) {S : Set V} {y : V → ℝ}
    (hy : ∀ v ∈ S, 0 ≤ y v) : IsFeasibleFlow N S y 0 := by
  refine ⟨fun e ↦ ⟨le_rfl, N.cap_nonneg e⟩, fun v hv ↦ ?_, fun v _ _ ↦ ?_⟩
  · rw [netFlow_zero]; linarith [hy v hv]
  · rw [netFlow_zero]

theorem IsFeasibleFlow.convex {N : GeneralizedFlowNetwork V E} {S : Set V} {y₁ y₂ : V → ℝ}
    {f₁ f₂ : E → ℝ} {a b : ℝ} (hf₁ : IsFeasibleFlow N S y₁ f₁) (hf₂ : IsFeasibleFlow N S y₂ f₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsFeasibleFlow N S (a • y₁ + b • y₂) (a • f₁ + b • f₂) := by
  refine ⟨fun e ↦ ?_, fun v hv ↦ ?_, fun v hvS hvt ↦ ?_⟩
  · refine ⟨add_nonneg (mul_nonneg ha (hf₁.nonneg e)) (mul_nonneg hb (hf₂.nonneg e)), ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hf₁.le_cap e) ha
    have h2 := mul_le_mul_of_nonneg_left (hf₂.le_cap e) hb
    calc a * f₁ e + b * f₂ e ≤ a * N.cap e + b * N.cap e := add_le_add h1 h2
      _ = (a + b) * N.cap e := by ring
      _ = N.cap e := by rw [hab, one_mul]
  · rw [netFlow_add, netFlow_smul, netFlow_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hf₁.supply_le_netFlow hv) ha
    have h2 := mul_le_mul_of_nonneg_left (hf₂.supply_le_netFlow hv) hb
    linarith
  · rw [netFlow_add, netFlow_smul, netFlow_smul]
    exact add_nonneg (mul_nonneg ha (hf₁.zero_le_netFlow hvS hvt))
      (mul_nonneg hb (hf₂.zero_le_netFlow hvS hvt))

theorem IsFeasibleFlow.mono_supply {N : GeneralizedFlowNetwork V E} {S : Set V} {y₁ y₂ : V → ℝ}
    {f : E → ℝ} (hf : IsFeasibleFlow N S y₁ f) (hle : ∀ v ∈ S, y₁ v ≤ y₂ v) :
    IsFeasibleFlow N S y₂ f :=
  ⟨hf.1, fun v hv ↦ le_trans (neg_le_neg (hle v hv)) (hf.supply_le_netFlow hv), hf.2.2⟩

theorem IsFeasibleFlow.netFlow_sink_le_sum_gain_mul_cap {N : GeneralizedFlowNetwork V E}
    {S : Set V} {y : V → ℝ} {f : E → ℝ} (hf : IsFeasibleFlow N S y f) :
    netFlow N f N.sink ≤ ∑ e : E, N.gain e * N.cap e := by
  rw [netFlow_def]
  have h1 : (∑ e : E, if N.dst e = N.sink then N.gain e * f e else 0) ≤
      ∑ e : E, N.gain e * N.cap e := Finset.sum_le_sum fun e _ ↦ by
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hf.le_cap e) (N.gain_pos e).le
    · exact mul_nonneg (N.gain_pos e).le (N.cap_nonneg e)
  have h2 : 0 ≤ ∑ e : E, if N.src e = N.sink then f e else 0 :=
    Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact hf.nonneg e; exact le_rfl]
  linarith

/-- Maximum sink inflow achievable by feasible generalized flows from supply vector `y`. -/
noncomputable def maxFlowValue (N : GeneralizedFlowNetwork V E) (S : Set V) (y : V → ℝ) : ℝ :=
  sSup {val : ℝ | ∃ f, IsFeasibleFlow N S y f ∧ netFlow N f N.sink = val}

theorem maxFlowValue_def (N : GeneralizedFlowNetwork V E) (S : Set V) (y : V → ℝ) :
    maxFlowValue N S y =
      sSup {val : ℝ | ∃ f, IsFeasibleFlow N S y f ∧ netFlow N f N.sink = val} := rfl

theorem bddAbove_flowValues (N : GeneralizedFlowNetwork V E) (S : Set V) (y : V → ℝ) :
    BddAbove {val : ℝ | ∃ f, IsFeasibleFlow N S y f ∧ netFlow N f N.sink = val} := by
  refine ⟨∑ e : E, N.gain e * N.cap e, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact hf.netFlow_sink_le_sum_gain_mul_cap

theorem IsFeasibleFlow.netFlow_sink_le_maxFlowValue {N : GeneralizedFlowNetwork V E} {S : Set V}
    {y : V → ℝ} {f : E → ℝ} (hf : IsFeasibleFlow N S y f)
    (hbdd : BddAbove {val : ℝ | ∃ f', IsFeasibleFlow N S y f' ∧ netFlow N f' N.sink = val}) :
    netFlow N f N.sink ≤ maxFlowValue N S y := le_csSup hbdd ⟨f, hf, rfl⟩

theorem exists_isOptimalFlow (N : GeneralizedFlowNetwork V E) (S : Set V) (y : V → ℝ)
    (hy : ∀ v ∈ S, 0 ≤ y v)
    (hbdd : BddAbove {val : ℝ | ∃ f, IsFeasibleFlow N S y f ∧ netFlow N f N.sink = val}) :
    ∃ f : E → ℝ, IsFeasibleFlow N S y f ∧ netFlow N f N.sink = maxFlowValue N S y := by
  let F : Set (E → ℝ) := {f | IsFeasibleFlow N S y f}
  have hF_ne : F.Nonempty := ⟨0, isFeasibleFlow_zero N hy⟩
  have hbox : IsCompact (Set.pi Set.univ fun e : E ↦ Set.Icc (0 : ℝ) (N.cap e)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hF_sub : F ⊆ Set.pi Set.univ fun e : E ↦ Set.Icc (0 : ℝ) (N.cap e) :=
    fun f hf e _ ↦ ⟨hf.nonneg e, hf.le_cap e⟩
  have hF_closed : IsClosed F := by
    have h1 : IsClosed {f : E → ℝ | ∀ e, 0 ≤ f e ∧ f e ≤ N.cap e} := by
      have heq : {f : E → ℝ | ∀ e, 0 ≤ f e ∧ f e ≤ N.cap e} =
          ⋂ e, ({f : E → ℝ | 0 ≤ f e} ∩ {f : E → ℝ | f e ≤ N.cap e}) := by ext f; simp
      rw [heq]
      exact isClosed_iInter fun e ↦
        (isClosed_le continuous_const (continuous_apply e)).inter
          (isClosed_le (continuous_apply e) continuous_const)
    have h2 : IsClosed {f : E → ℝ | ∀ v ∈ S, -y v ≤ netFlow N f v} := by
      have heq : {f : E → ℝ | ∀ v ∈ S, -y v ≤ netFlow N f v} =
          ⋂ v, ⋂ (_ : v ∈ S), {f : E → ℝ | -y v ≤ netFlow N f v} := by ext f; simp
      rw [heq]
      exact isClosed_iInter fun v ↦
        isClosed_iInter fun _ ↦ isClosed_le continuous_const (continuous_netFlow N v)
    have h3 : IsClosed {f : E → ℝ | ∀ v, v ∉ S → v ≠ N.sink → 0 ≤ netFlow N f v} := by
      have heq : {f : E → ℝ | ∀ v, v ∉ S → v ≠ N.sink → 0 ≤ netFlow N f v} =
          ⋂ v, ⋂ (_ : v ∉ S), ⋂ (_ : v ≠ N.sink), {f : E → ℝ | 0 ≤ netFlow N f v} := by
        ext f; simp
      rw [heq]
      exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (continuous_netFlow N v)
    exact h1.inter (h2.inter h3)
  obtain ⟨fStar, hfStar_mem, hfStar_max⟩ :=
    (hbox.of_isClosed_subset hF_closed hF_sub).exists_isMaxOn hF_ne
      (continuous_netFlow N N.sink).continuousOn
  refine ⟨fStar, hfStar_mem, le_antisymm (hfStar_mem.netFlow_sink_le_maxFlowValue hbdd) ?_⟩
  refine csSup_le ⟨netFlow N fStar N.sink, fStar, hfStar_mem, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩; exact hfStar_max hf

theorem maxFlowValue_nonneg (N : GeneralizedFlowNetwork V E) {S : Set V} {y : V → ℝ}
    (hy : ∀ v ∈ S, 0 ≤ y v) : 0 ≤ maxFlowValue N S y := by
  simpa [netFlow_zero] using
    (isFeasibleFlow_zero N hy).netFlow_sink_le_maxFlowValue (bddAbove_flowValues N S y)

theorem maxFlowValue_mono (N : GeneralizedFlowNetwork V E) {S : Set V} {y₁ y₂ : V → ℝ}
    (hy₁ : ∀ v ∈ S, 0 ≤ y₁ v) (hle : ∀ v ∈ S, y₁ v ≤ y₂ v) :
    maxFlowValue N S y₁ ≤ maxFlowValue N S y₂ := by
  obtain ⟨f₁, hf₁, hval₁⟩ := exists_isOptimalFlow N S y₁ hy₁ (bddAbove_flowValues N S y₁)
  rw [← hval₁]
  exact (hf₁.mono_supply hle).netFlow_sink_le_maxFlowValue (bddAbove_flowValues N S y₂)

theorem concaveOn_maxFlowValue (N : GeneralizedFlowNetwork V E) (S : Set V)
    (hbdd : ∀ y : V → ℝ, (∀ v ∈ S, 0 ≤ y v) →
      BddAbove {val : ℝ | ∃ f, IsFeasibleFlow N S y f ∧ netFlow N f N.sink = val}) :
    ConcaveOn ℝ {y : V → ℝ | ∀ v ∈ S, 0 ≤ y v} (maxFlowValue N S) := by
  refine ⟨fun y₁ hy₁ y₂ hy₂ a b ha hb _ v hv ↦
      add_nonneg (mul_nonneg ha (hy₁ v hv)) (mul_nonneg hb (hy₂ v hv)), ?_⟩
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  obtain ⟨f₁, hf₁, hval₁⟩ := exists_isOptimalFlow N S y₁ hy₁ (hbdd y₁ hy₁)
  obtain ⟨f₂, hf₂, hval₂⟩ := exists_isOptimalFlow N S y₂ hy₂ (hbdd y₂ hy₂)
  have hle := (hf₁.convex hf₂ ha hb hab).netFlow_sink_le_maxFlowValue
    (hbdd _ fun v hv ↦ add_nonneg (mul_nonneg ha (hy₁ v hv)) (mul_nonneg hb (hy₂ v hv)))
  rw [netFlow_add, netFlow_smul, netFlow_smul, hval₁, hval₂] at hle
  simpa [smul_eq_mul] using hle

theorem exists_attainment_of_tendsto_ite [Fintype V] (N : GeneralizedFlowNetwork V E) (S : Set V)
    [DecidablePred (· ∈ S)] (hzero : maxFlowValue N S 0 = 0)
    (hbdd : ∀ y : V → ℝ, (∀ v ∈ S, 0 ≤ y v) →
      BddAbove {val : ℝ | ∃ f, IsFeasibleFlow N S y f ∧ netFlow N f N.sink = val})
    {p : V → ℝ} (hp : ∀ v ∈ S, 0 ≤ p v) {y : ℕ → V → ℝ}
    (hy_nn : ∀ k, ∀ v ∈ S, 0 ≤ y k v) {b val : ℝ}
    (hlim_b : Tendsto (fun k ↦ ∑ v : V, if v ∈ S then p v * y k v else 0) atTop (𝓝 b))
    (hlim_u : Tendsto (fun k ↦ maxFlowValue N S (y k)) atTop (𝓝 val)) :
    ∃ yStar : V → ℝ, (∀ v ∈ S, 0 ≤ yStar v) ∧ maxFlowValue N S yStar = val ∧
      (∑ v : V, if v ∈ S then p v * yStar v else 0) ≤ b := by
  have hval_nn : 0 ≤ val := ge_of_tendsto' hlim_u fun k ↦ maxFlowValue_nonneg N (hy_nn k)
  choose f hf_feas hf_val using
    fun k ↦ exists_isOptimalFlow N S (y k) (hy_nn k) (hbdd (y k) (hy_nn k))
  let K : Set (E → ℝ) := Set.pi Set.univ fun e ↦ Set.Icc (0 : ℝ) (N.cap e)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨fStar, hfStar_mem, φ, hφ_mono, hfStar_lim⟩ :=
    hK.tendsto_subseq fun k e _ ↦ ⟨(hf_feas k).nonneg e, (hf_feas k).le_cap e⟩
  let y₀ : V → ℝ := fun v ↦ if v ∈ S then max 0 (-netFlow N fStar v) else 0
  have hy₀_nn : ∀ v ∈ S, 0 ≤ y₀ v := fun v hv ↦ by simp [y₀, hv]
  have hfStar_feas : IsFeasibleFlow N S y₀ fStar := by
    refine ⟨fun e ↦ hfStar_mem e (Set.mem_univ e), fun v hv ↦ ?_, fun v hvS hvt ↦ ?_⟩
    · simp only [y₀, hv, ↓reduceIte]; linarith [le_max_right (0 : ℝ) (-netFlow N fStar v)]
    · exact ge_of_tendsto' (((continuous_netFlow N v).tendsto fStar).comp hfStar_lim)
        fun k ↦ (hf_feas (φ k)).zero_le_netFlow hvS hvt
  have hval_eq_sink : netFlow N fStar N.sink = val := by
    have h1 : Tendsto (fun k ↦ netFlow N (f (φ k)) N.sink) atTop (𝓝 (netFlow N fStar N.sink)) :=
      ((continuous_netFlow N N.sink).tendsto fStar).comp hfStar_lim
    have h2 : Tendsto (fun k ↦ netFlow N (f (φ k)) N.sink) atTop (𝓝 val) := by
      simp_rw [hf_val]; exact hlim_u.comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have hval_le_y₀ : val ≤ maxFlowValue N S y₀ := by
    rw [← hval_eq_sink]; exact hfStar_feas.netFlow_sink_le_maxFlowValue (hbdd y₀ hy₀_nn)
  have hcost_y₀ : (∑ v : V, if v ∈ S then p v * y₀ v else 0) ≤ b := by
    have hlim_lhs : Tendsto
        (fun k ↦ ∑ v : V, if v ∈ S then p v * max 0 (-netFlow N (f (φ k)) v) else 0)
        atTop (𝓝 (∑ v : V, if v ∈ S then p v * y₀ v else 0)) := by
      refine tendsto_sum_atTop_gf Finset.univ
        (fun v k ↦ if v ∈ S then p v * max 0 (-netFlow N (f (φ k)) v) else 0)
        (fun v ↦ if v ∈ S then p v * y₀ v else 0) fun v _ ↦ ?_
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceIte, y₀]
        exact tendsto_const_nhds.mul
          (tendsto_const_nhds.max (((continuous_netFlow N v).tendsto fStar).comp hfStar_lim).neg)
      · simp only [hv, ↓reduceIte]; exact tendsto_const_nhds
    refine le_of_tendsto_of_tendsto hlim_lhs (hlim_b.comp hφ_mono.tendsto_atTop)
      (Eventually.of_forall fun k ↦ Finset.sum_le_sum fun v _ ↦ ?_)
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceIte]
      refine mul_le_mul_of_nonneg_left (max_le (hy_nn (φ k) v hv) ?_) (hp v hv)
      linarith [(hf_feas (φ k)).supply_le_netFlow hv]
    · simp only [hv, ↓reduceIte, le_rfl]
  have hcost_y₀_nn : 0 ≤ ∑ v : V, if v ∈ S then p v * y₀ v else 0 :=
    Finset.sum_nonneg fun v _ ↦ by
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceIte]; exact mul_nonneg (hp v hv) (hy₀_nn v hv)
      · simp only [hv, ↓reduceIte, le_rfl]
  let g : ℝ → ℝ := fun t ↦ maxFlowValue N S (t • y₀)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine SeqContinuous.continuous fun tSeq t₀ hlim_t ↦ ?_
    change Tendsto (fun k ↦ g (tSeq k : ℝ)) atTop (𝓝 (g (t₀ : ℝ)))
    have hlim_val : Tendsto (fun k ↦ (tSeq k : ℝ)) atTop (𝓝 (t₀ : ℝ)) :=
      (continuous_subtype_val.tendsto t₀).comp hlim_t
    rw [tendsto_order]
    refine ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
    · rcases eq_or_lt_of_le t₀.2.1 with ht0 | ht0_pos
      · have hgt0 : g (t₀ : ℝ) = 0 := by simp [g, ← ht0, hzero]
        exact Eventually.of_forall fun k ↦ by
          have hnn : 0 ≤ g (tSeq k : ℝ) := maxFlowValue_nonneg N
            fun v hv ↦ mul_nonneg (tSeq k).2.1 (hy₀_nn v hv)
          linarith
      · have hgt0_nn : 0 ≤ g (t₀ : ℝ) := maxFlowValue_nonneg N
          fun v hv ↦ mul_nonneg t₀.2.1 (hy₀_nn v hv)
        rcases eq_or_lt_of_le hgt0_nn with hgt0 | hgt0_pos
        · exact Eventually.of_forall fun k ↦ by
            have hnn : 0 ≤ g (tSeq k : ℝ) := maxFlowValue_nonneg N
              fun v hv ↦ mul_nonneg (tSeq k).2.1 (hy₀_nn v hv)
            linarith
        · let ε : ℝ := g (t₀ : ℝ) - l
          have hε : 0 < ε := sub_pos.mpr hl
          let r : ℝ := max 0 (1 - ε / (2 * g (t₀ : ℝ)))
          have hr1 : r < 1 := max_lt zero_lt_one (sub_lt_self _ (div_pos hε (by positivity)))
          have hrt : r * (t₀ : ℝ) < (t₀ : ℝ) := by nlinarith
          have hrg : l < r * g (t₀ : ℝ) := by
            have h1 : (1 - ε / (2 * g (t₀ : ℝ))) * g (t₀ : ℝ) = g (t₀ : ℝ) - ε / 2 := by
              have hne : g (t₀ : ℝ) ≠ 0 := hgt0_pos.ne'
              field_simp
            have h2 := mul_le_mul_of_nonneg_right
              (le_max_right (0 : ℝ) (1 - ε / (2 * g (t₀ : ℝ)))) hgt0_pos.le
            linarith
          refine (hlim_val.eventually (Ioi_mem_nhds hrt)).mono fun k hk ↦ ?_
          have hr_nn : 0 ≤ r := le_max_left _ _
          have hconc := (concaveOn_maxFlowValue N S hbdd).2
            (x := (t₀ : ℝ) • y₀) (y := 0)
            (fun v hv ↦ mul_nonneg t₀.2.1 (hy₀_nn v hv)) (fun _ _ ↦ le_rfl)
            hr_nn (sub_nonneg.mpr hr1.le) (add_sub_cancel r 1)
          have hsmul : r * g (t₀ : ℝ) ≤ maxFlowValue N S ((r * (t₀ : ℝ)) • y₀) := by
            simpa [g, hzero, smul_eq_mul, mul_smul] using hconc
          have hmono : maxFlowValue N S ((r * (t₀ : ℝ)) • y₀) ≤ g (tSeq k : ℝ) :=
            maxFlowValue_mono N (fun v hv ↦ mul_nonneg (mul_nonneg hr_nn t₀.2.1) (hy₀_nn v hv))
              fun v hv ↦ mul_le_mul_of_nonneg_right hk.le (hy₀_nn v hv)
          linarith
    · by_contra hnot
      obtain ⟨ψ, hψ_mono, hψ_ge⟩ := extraction_of_frequently_atTop
        ((Filter.not_eventually.mp hnot).mono fun _ hk ↦ not_lt.mp hk)
      choose f' hf'_feas hf'_val using fun k ↦
        exists_isOptimalFlow N S ((tSeq (ψ k) : ℝ) • y₀)
          (fun v hv ↦ mul_nonneg (tSeq (ψ k)).2.1 (hy₀_nn v hv))
          (hbdd _ (fun v hv ↦ mul_nonneg (tSeq (ψ k)).2.1 (hy₀_nn v hv)))
      obtain ⟨f₀, hf₀_mem, χ, hχ_mono, hf₀_lim⟩ :=
        hK.tendsto_subseq fun k e _ ↦ ⟨(hf'_feas k).nonneg e, (hf'_feas k).le_cap e⟩
      have ht_sub : Tendsto (fun k ↦ (tSeq (ψ (χ k)) : ℝ)) atTop (𝓝 (t₀ : ℝ)) :=
        hlim_val.comp (hψ_mono.tendsto_atTop.comp hχ_mono.tendsto_atTop)
      have hf₀_feas : IsFeasibleFlow N S ((t₀ : ℝ) • y₀) f₀ := by
        refine ⟨fun e ↦ hf₀_mem e (Set.mem_univ e), fun v hv ↦ ?_, fun v hvS hvt ↦ ?_⟩
        · exact le_of_tendsto_of_tendsto ((ht_sub.mul_const (y₀ v)).neg)
            (((continuous_netFlow N v).tendsto f₀).comp hf₀_lim)
            (Eventually.of_forall fun k ↦ (hf'_feas (χ k)).supply_le_netFlow hv)
        · exact ge_of_tendsto' (((continuous_netFlow N v).tendsto f₀).comp hf₀_lim)
            fun k ↦ (hf'_feas (χ k)).zero_le_netFlow hvS hvt
      have hu_le : u ≤ netFlow N f₀ N.sink :=
        ge_of_tendsto' (((continuous_netFlow N N.sink).tendsto f₀).comp hf₀_lim)
          fun k ↦ by change u ≤ netFlow N (f' (χ k)) N.sink; rw [hf'_val (χ k)]; exact hψ_ge (χ k)
      have hle_g : netFlow N f₀ N.sink ≤ g (t₀ : ℝ) := hf₀_feas.netFlow_sink_le_maxFlowValue
        (hbdd _ (fun v hv ↦ mul_nonneg t₀.2.1 (hy₀_nn v hv)))
      linarith
  have hmem : val ∈ Set.Icc (g 0) (g 1) :=
    ⟨by simpa [g, hzero] using hval_nn, by simpa [g] using hval_le_y₀⟩
  obtain ⟨t, ht_mem, hgt⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont hmem
  refine ⟨t • y₀, fun v hv ↦ mul_nonneg ht_mem.1 (hy₀_nn v hv), hgt, ?_⟩
  have hsum_t : (∑ v : V, if v ∈ S then p v * (t • y₀) v else 0) =
      t * ∑ v : V, if v ∈ S then p v * y₀ v else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceIte, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [hv, ↓reduceIte, mul_zero]
  rw [hsum_t]
  exact (mul_le_of_le_one_left hcost_y₀_nn ht_mem.2).trans hcost_y₀

end Basic

end GeneralizedFlow

/-! ### 1. Generalized network carrier and Proposition 2.6 (`prop:gnuf-basic`) -/
section NetworkCarrier
/-- A generalized flow network with an injective embedding of goods `M` into non-sink vertices. -/
@[ext] structure GeneralizedNetwork (M V E : Type*) where
  /-- Underlying directed generalized flow network with sink, capacities, and positive gains. -/
  net : GeneralizedFlow.GeneralizedFlowNetwork V E
  /-- Injection mapping each good `j : M` to its supply vertex in `V`. -/
  supplyVertex : M ↪ V
  /-- Every supply vertex is distinct from the network sink. -/
  disjoint_sink : ∀ j : M, supplyVertex j ≠ net.sink
section BasicAPI
variable {M V E : Type*}
/-- The set of supply vertices `Set.range GN.supplyVertex` in `V`. -/
def GeneralizedNetwork.supplySet (GN : GeneralizedNetwork M V E) : Set V :=
  Set.range GN.supplyVertex
theorem GeneralizedNetwork.supplySet_def (GN : GeneralizedNetwork M V E) :
    GN.supplySet = Set.range GN.supplyVertex := rfl
@[simp, grind =] theorem GeneralizedNetwork.mem_supplySet_iff {GN : GeneralizedNetwork M V E}
    {v : V} : v ∈ GN.supplySet ↔ ∃ j : M, GN.supplyVertex j = v := Iff.rfl
theorem GeneralizedNetwork.supplyVertex_mem_supplySet (GN : GeneralizedNetwork M V E)
    (j : M) : GN.supplyVertex j ∈ GN.supplySet := Set.mem_range_self j
theorem GeneralizedNetwork.sink_notMem_supplySet (GN : GeneralizedNetwork M V E) :
    GN.net.sink ∉ GN.supplySet := fun ⟨j, hj⟩ ↦ GN.disjoint_sink j hj
/-- Extension of a supply bundle `x : M → ℝ` to a vertex supply vector `V → ℝ`. -/
noncomputable def GeneralizedNetwork.supplyVec (GN : GeneralizedNetwork M V E) (x : M → ℝ) :
    V → ℝ := Function.extend GN.supplyVertex x 0
theorem GeneralizedNetwork.supplyVec_def (GN : GeneralizedNetwork M V E) (x : M → ℝ) :
    GN.supplyVec x = Function.extend GN.supplyVertex x 0 := rfl
@[simp, grind =] theorem GeneralizedNetwork.supplyVec_apply_supplyVertex
    (GN : GeneralizedNetwork M V E) (x : M → ℝ) (j : M) :
    GN.supplyVec x (GN.supplyVertex j) = x j := GN.supplyVertex.injective.extend_apply x 0 j
@[simp, grind =] theorem GeneralizedNetwork.supplyVec_apply_of_notMem
    (GN : GeneralizedNetwork M V E) (x : M → ℝ) {v : V} (hv : v ∉ GN.supplySet) :
    GN.supplyVec x v = 0 := Function.extend_apply' x (0 : V → ℝ) v hv
@[simp] theorem GeneralizedNetwork.supplyVec_apply_sink (GN : GeneralizedNetwork M V E)
    (x : M → ℝ) : GN.supplyVec x GN.net.sink = 0 :=
  GN.supplyVec_apply_of_notMem x GN.sink_notMem_supplySet
private lemma supplyVec_ext (GN : GeneralizedNetwork M V E) {f : M → ℝ} {g : V → ℝ}
    (h1 : ∀ j, f j = g (GN.supplyVertex j)) (h2 : ∀ v ∉ GN.supplySet, g v = 0) :
    GN.supplyVec f = g := by
  ext v; by_cases hv : v ∈ GN.supplySet
  · rcases hv with ⟨j, rfl⟩; simp [h1 j]
  · simp [hv, h2 v hv]
@[simp] theorem GeneralizedNetwork.supplyVec_zero (GN : GeneralizedNetwork M V E) :
    GN.supplyVec (0 : M → ℝ) = 0 := supplyVec_ext GN (fun _ ↦ rfl) (fun _ _ ↦ rfl)
theorem GeneralizedNetwork.supplyVec_add (GN : GeneralizedNetwork M V E) (x y : M → ℝ) :
    GN.supplyVec (x + y) = GN.supplyVec x + GN.supplyVec y :=
  supplyVec_ext GN (fun _ ↦ by simp) (fun _ hv ↦ by simp [hv])
theorem GeneralizedNetwork.supplyVec_smul (GN : GeneralizedNetwork M V E) (c : ℝ) (x : M → ℝ) :
    GN.supplyVec (c • x) = c • GN.supplyVec x :=
  supplyVec_ext GN (fun _ ↦ by simp) (fun _ hv ↦ by simp [hv])
theorem GeneralizedNetwork.supplyVec_nonneg_on_supplySet {GN : GeneralizedNetwork M V E}
    {x : M → ℝ} (hx : x ∈ nonnegOrthant M) : ∀ v ∈ GN.supplySet, 0 ≤ GN.supplyVec x v := by
  rintro v ⟨j, rfl⟩; simpa using hx j
private lemma supplyVec_single [DecidableEq M] [DecidableEq V] (GN : GeneralizedNetwork M V E)
    (j : M) (c : ℝ) (v : V) :
    GN.supplyVec (Pi.single j c) v = if v = GN.supplyVertex j then c else 0 := by
  by_cases hv : v = GN.supplyVertex j
  · subst hv; simp
  · by_cases hvS : v ∈ GN.supplySet
    · rcases hvS with ⟨i, rfl⟩
      simp [hv, show i ≠ j from fun h ↦ hv (congrArg GN.supplyVertex h)]
    · simp [hv, hvS]
/-- Updating a supply bundle `x` by `Pi.single j c` shifts `GN.supplyVec` at
`GN.supplyVertex j`. -/
theorem GeneralizedNetwork.supplyVec_add_single [DecidableEq M] [DecidableEq V]
    (GN : GeneralizedNetwork M V E) (x : M → ℝ) (j : M) (c : ℝ) (v : V) :
    GN.supplyVec (x + Pi.single j c) v =
      GN.supplyVec x v + if v = GN.supplyVertex j then c else 0 := by
  rw [GN.supplyVec_add, Pi.add_apply, supplyVec_single]
end BasicAPI
section FeasibleAndUtility
variable {M V E : Type*} [Fintype E] [DecidableEq V]
/-- Feasibility of an edge flow `f : E → ℝ` for supply bundle `x : M → ℝ` in `GN`. -/
def GeneralizedNetwork.IsFeasible (GN : GeneralizedNetwork M V E) (x : M → ℝ) (f : E → ℝ) :
    Prop := GeneralizedFlow.IsFeasibleFlow GN.net GN.supplySet (GN.supplyVec x) f
theorem GeneralizedNetwork.isFeasible_def (GN : GeneralizedNetwork M V E) (x : M → ℝ)
    (f : E → ℝ) : GN.IsFeasible x f =
      GeneralizedFlow.IsFeasibleFlow GN.net GN.supplySet (GN.supplyVec x) f := rfl
@[simp, grind =] theorem GeneralizedNetwork.isFeasible_iff (GN : GeneralizedNetwork M V E)
    (x : M → ℝ) (f : E → ℝ) : GN.IsFeasible x f ↔ (∀ e, 0 ≤ f e ∧ f e ≤ GN.net.cap e) ∧
      (∀ j : M, -x j ≤ GeneralizedFlow.netFlow GN.net f (GN.supplyVertex j)) ∧
      (∀ v, v ∉ GN.supplySet → v ≠ GN.net.sink → 0 ≤ GeneralizedFlow.netFlow GN.net f v) := by
  rw [GeneralizedNetwork.isFeasible_def, GeneralizedFlow.isFeasibleFlow_iff]
  exact and_congr Iff.rfl (and_congr
    ⟨fun h j ↦ by simpa using h _ (GN.supplyVertex_mem_supplySet j),
     fun h v hv ↦ by rcases hv with ⟨j, rfl⟩; simpa using h j⟩ Iff.rfl)
theorem GeneralizedNetwork.IsFeasible.to_isFeasibleFlow {GN : GeneralizedNetwork M V E}
    {x : M → ℝ} {f : E → ℝ} (hf : GN.IsFeasible x f) :
    GeneralizedFlow.IsFeasibleFlow GN.net GN.supplySet (GN.supplyVec x) f := hf
theorem GeneralizedNetwork.IsFeasible.nonneg {GN : GeneralizedNetwork M V E} {x : M → ℝ}
    {f : E → ℝ} (hf : GN.IsFeasible x f) (e : E) : 0 ≤ f e := hf.to_isFeasibleFlow.nonneg e
theorem GeneralizedNetwork.IsFeasible.le_cap {GN : GeneralizedNetwork M V E} {x : M → ℝ}
    {f : E → ℝ} (hf : GN.IsFeasible x f) (e : E) : f e ≤ GN.net.cap e :=
  hf.to_isFeasibleFlow.le_cap e
theorem GeneralizedNetwork.IsFeasible.supply_le_netFlow {GN : GeneralizedNetwork M V E}
    {x : M → ℝ} {f : E → ℝ} (hf : GN.IsFeasible x f) (j : M) :
    -x j ≤ GeneralizedFlow.netFlow GN.net f (GN.supplyVertex j) :=
  (GN.isFeasible_iff x f).mp hf |>.2.1 j
theorem GeneralizedNetwork.IsFeasible.zero_le_netFlow {GN : GeneralizedNetwork M V E}
    {x : M → ℝ} {f : E → ℝ} (hf : GN.IsFeasible x f) {v : V} (hvS : v ∉ GN.supplySet)
    (hvt : v ≠ GN.net.sink) : 0 ≤ GeneralizedFlow.netFlow GN.net f v :=
  hf.to_isFeasibleFlow.zero_le_netFlow hvS hvt
theorem GeneralizedNetwork.isFeasible_zero (GN : GeneralizedNetwork M V E) {x : M → ℝ}
    (hx : x ∈ nonnegOrthant M) : GN.IsFeasible x 0 :=
  GeneralizedFlow.isFeasibleFlow_zero GN.net (GN.supplyVec_nonneg_on_supplySet hx)
theorem GeneralizedNetwork.IsFeasible.convex {GN : GeneralizedNetwork M V E} {x₁ x₂ : M → ℝ}
    {f₁ f₂ : E → ℝ} {a b : ℝ} (hf₁ : GN.IsFeasible x₁ f₁) (hf₂ : GN.IsFeasible x₂ f₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    GN.IsFeasible (a • x₁ + b • x₂) (a • f₁ + b • f₂) := by
  rw [GeneralizedNetwork.isFeasible_def, GN.supplyVec_add, GN.supplyVec_smul, GN.supplyVec_smul]
  exact hf₁.to_isFeasibleFlow.convex hf₂.to_isFeasibleFlow ha hb hab
theorem GeneralizedNetwork.IsFeasible.mono_supply {GN : GeneralizedNetwork M V E}
    {x₁ x₂ : M → ℝ} {f : E → ℝ} (hf : GN.IsFeasible x₁ f) (hle : x₁ ≤ x₂) :
    GN.IsFeasible x₂ f :=
  hf.to_isFeasibleFlow.mono_supply fun _ ⟨j, hj⟩ ↦ by subst hj; simpa using hle j
/-- Maximum sink inflow achievable by feasible generalized flows from supply `x`. -/
noncomputable def GeneralizedNetwork.utility (GN : GeneralizedNetwork M V E) (x : M → ℝ) : ℝ :=
  GeneralizedFlow.maxFlowValue GN.net GN.supplySet (GN.supplyVec x)
theorem GeneralizedNetwork.utility_def (GN : GeneralizedNetwork M V E) (x : M → ℝ) :
    GN.utility x = GeneralizedFlow.maxFlowValue GN.net GN.supplySet (GN.supplyVec x) := rfl
theorem GeneralizedNetwork.utility_eq_sSup (GN : GeneralizedNetwork M V E) (x : M → ℝ) :
    GN.utility x = sSup {val : ℝ | ∃ f,
      GN.IsFeasible x f ∧ GeneralizedFlow.netFlow GN.net f GN.net.sink = val} := rfl
theorem GeneralizedNetwork.netFlow_sink_le_utility {GN : GeneralizedNetwork M V E} {x : M → ℝ}
    {f : E → ℝ} (hf : GN.IsFeasible x f) : GeneralizedFlow.netFlow GN.net f GN.net.sink ≤
      GN.utility x := hf.to_isFeasibleFlow.netFlow_sink_le_maxFlowValue
    (GeneralizedFlow.bddAbove_flowValues GN.net GN.supplySet (GN.supplyVec x))
theorem GeneralizedNetwork.exists_optimalFlow (GN : GeneralizedNetwork M V E) {x : M → ℝ}
    (hx : x ∈ nonnegOrthant M) : ∃ f : E → ℝ, GN.IsFeasible x f ∧
      GeneralizedFlow.netFlow GN.net f GN.net.sink = GN.utility x :=
  GeneralizedFlow.exists_isOptimalFlow GN.net GN.supplySet (GN.supplyVec x)
    (GN.supplyVec_nonneg_on_supplySet hx)
    (GeneralizedFlow.bddAbove_flowValues GN.net GN.supplySet (GN.supplyVec x))
theorem GeneralizedNetwork.utility_nonneg (GN : GeneralizedNetwork M V E) {x : M → ℝ}
    (hx : x ∈ nonnegOrthant M) : 0 ≤ GN.utility x :=
  GeneralizedFlow.maxFlowValue_nonneg GN.net (GN.supplyVec_nonneg_on_supplySet hx)
theorem GeneralizedNetwork.utility_mono (GN : GeneralizedNetwork M V E) {x y : M → ℝ}
    (hx : x ∈ nonnegOrthant M) (hxy : x ≤ y) : GN.utility x ≤ GN.utility y :=
  GeneralizedFlow.maxFlowValue_mono GN.net (GN.supplyVec_nonneg_on_supplySet hx)
    fun _ ⟨j, hj⟩ ↦ by subst hj; simpa using hxy j
theorem GeneralizedNetwork.concaveOn_utility (GN : GeneralizedNetwork M V E) :
    ConcaveOn ℝ (nonnegOrthant M) GN.utility := by
  have hconc := GeneralizedFlow.concaveOn_maxFlowValue GN.net GN.supplySet
    (fun y _ ↦ GeneralizedFlow.bddAbove_flowValues GN.net GN.supplySet y)
  refine ⟨convex_nonnegOrthant M, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  simpa only [GeneralizedNetwork.utility_def, GN.supplyVec_add, GN.supplyVec_smul] using
    hconc.2 (GN.supplyVec_nonneg_on_supplySet hx₁)
      (GN.supplyVec_nonneg_on_supplySet hx₂) ha hb hab
end FeasibleAndUtility
/-- Reindexing vertices and edges of a `GeneralizedNetwork` along `eV : V ≃ V'` and
`eE : E ≃ E'`. -/
def GeneralizedNetwork.reindex {M V E V' E' : Type*} (GN : GeneralizedNetwork M V E)
    (eV : V ≃ V') (eE : E ≃ E') : GeneralizedNetwork M V' E' where
  net :=
    { src := fun e' ↦ eV (GN.net.src (eE.symm e')), dst := fun e' ↦ eV (GN.net.dst (eE.symm e'))
      sink := eV GN.net.sink, cap := fun e' ↦ GN.net.cap (eE.symm e')
      gain := fun e' ↦ GN.net.gain (eE.symm e'), cap_nonneg := fun _ ↦ GN.net.cap_nonneg _
      gain_pos := fun e' ↦ GN.net.gain_pos (eE.symm e') }
  supplyVertex := GN.supplyVertex.trans eV.toEmbedding
  disjoint_sink := fun j h ↦ GN.disjoint_sink j (eV.injective h)
/-- Reindexing vertices and edges preserves `GeneralizedNetwork.utility`. -/
theorem GeneralizedNetwork.utility_reindex {M V E V' E' : Type*}
    [Fintype E] [Fintype E'] [DecidableEq V] [DecidableEq V']
    (GN : GeneralizedNetwork M V E) (eV : V ≃ V') (eE : E ≃ E') (x : M → ℝ) :
    (GN.reindex eV eE).utility x = GN.utility x := by
  have hnet (f' : E' → ℝ) (v : V) : GeneralizedFlow.netFlow (GN.reindex eV eE).net f' (eV v) =
      GeneralizedFlow.netFlow GN.net (fun e ↦ f' (eE e)) v := by
    simp only [GeneralizedFlow.netFlow_def, GeneralizedNetwork.reindex]
    congr 1 <;> exact (Fintype.sum_equiv eE _ _ fun e ↦ by simp [eV.apply_eq_iff_eq]).symm
  have hfeas (f' : E' → ℝ) :
      (GN.reindex eV eE).IsFeasible x f' ↔ GN.IsFeasible x (fun e ↦ f' (eE e)) := by
    rw [GeneralizedNetwork.isFeasible_iff, GeneralizedNetwork.isFeasible_iff]
    refine and_congr ⟨fun h e ↦ by simpa [GeneralizedNetwork.reindex] using h (eE e),
        fun h e' ↦ by simpa [GeneralizedNetwork.reindex] using h (eE.symm e')⟩
      (and_congr (forall_congr' fun j ↦ (hnet f' (GN.supplyVertex j)) ▸ Iff.rfl)
        ⟨fun h v hvS hvt ↦ (hnet f' v) ▸ h (eV v) (fun ⟨j, hj⟩ ↦ hvS ⟨j, eV.injective hj⟩)
          (eV.injective.ne hvt), fun h v' hvS' hvt' ↦ by
            obtain ⟨v, rfl⟩ := eV.surjective v'
            exact (hnet f' v).symm ▸ h v (fun ⟨j, hj⟩ ↦ hvS' ⟨j, congrArg eV hj⟩)
              (fun h' ↦ hvt' (congrArg eV h'))⟩)
  simp only [GeneralizedNetwork.utility_eq_sSup]; congr 1; ext val; constructor
  · rintro ⟨f', hf', rfl⟩
    exact ⟨fun e ↦ f' (eE e), (hfeas f').mp hf', (hnet f' GN.net.sink).symm⟩
  · rintro ⟨f, hf, rfl⟩; refine ⟨fun e' ↦ f (eE.symm e'), (hfeas _).mpr (by simpa using hf), ?_⟩
    simpa [GeneralizedNetwork.reindex] using hnet (fun e' ↦ f (eE.symm e')) GN.net.sink
/-- A utility function `u : (M → ℝ) → ℝ` is a generalized network utility function if it agrees on
`nonnegOrthant M` with `GN.utility` for some finite `GN` with `GN.utility 0 = 0` and
`0 < GN.utility x` for some `x ∈ nonnegOrthant M`. -/
def IsGeneralizedNetworkUtility {M : Type*} (u : (M → ℝ) → ℝ) : Prop :=
  ∃ (nV nE : ℕ) (GN : GeneralizedNetwork M (Fin nV) (Fin nE)), GN.utility 0 = 0 ∧
    (∃ x ∈ nonnegOrthant M, 0 < GN.utility x) ∧ ∀ x ∈ nonnegOrthant M, u x = GN.utility x
theorem isGeneralizedNetworkUtility_def {M : Type*} (u : (M → ℝ) → ℝ) :
    IsGeneralizedNetworkUtility u = (∃ (nV nE : ℕ) (GN : GeneralizedNetwork M (Fin nV) (Fin nE)),
      GN.utility 0 = 0 ∧ (∃ x ∈ nonnegOrthant M, 0 < GN.utility x) ∧
        ∀ x ∈ nonnegOrthant M, u x = GN.utility x) := rfl
theorem isGeneralizedNetworkUtility_iff {M : Type*} {u : (M → ℝ) → ℝ} :
    IsGeneralizedNetworkUtility u ↔ ∃ (nV nE : ℕ) (GN : GeneralizedNetwork M (Fin nV) (Fin nE)),
      GN.utility 0 = 0 ∧ (∃ x ∈ nonnegOrthant M, 0 < GN.utility x) ∧
        ∀ x ∈ nonnegOrthant M, u x = GN.utility x := Iff.rfl
theorem IsGeneralizedNetworkUtility.of_eq_on {M : Type*} {u v : (M → ℝ) → ℝ}
    (hu : IsGeneralizedNetworkUtility u) (huv : ∀ x ∈ nonnegOrthant M, v x = u x) :
    IsGeneralizedNetworkUtility v := by
  rcases hu with ⟨nV, nE, GN, hzero, hpos, heq⟩
  exact ⟨nV, nE, GN, hzero, hpos, fun x hx ↦ (huv x hx).trans (heq x hx)⟩
theorem GeneralizedNetwork.isGeneralizedNetworkUtility {M V E : Type*}
    [Finite V] [Fintype E] [DecidableEq V]
    (GN : GeneralizedNetwork M V E) (hzero : GN.utility 0 = 0)
    (hpos : ∃ x ∈ nonnegOrthant M, 0 < GN.utility x) :
    IsGeneralizedNetworkUtility GN.utility := by
  cases nonempty_fintype V; let eV := Fintype.equivFin V; let eE := Fintype.equivFin E
  exact ⟨_, _, GN.reindex eV eE, by simpa [GN.utility_reindex eV eE 0] using hzero,
    let ⟨x, hx, hux⟩ := hpos; ⟨x, hx, by simpa [GN.utility_reindex eV eE x] using hux⟩,
    fun x _ ↦ (GN.utility_reindex eV eE x).symm⟩
private lemma continuous_netFlow {V E : Type*} [Fintype E] [DecidableEq V]
    (N : GeneralizedFlow.GeneralizedFlowNetwork V E) (v : V) :
    Continuous fun f : E → ℝ ↦ GeneralizedFlow.netFlow N f v := by
  classical
  have hsum : ∀ (s : Finset E) (g : E → (E → ℝ) → ℝ), (∀ e, Continuous (g e)) →
      Continuous fun f ↦ ∑ e ∈ s, g e f := by
    intro s g hg; induction s using Finset.induction with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have hadd : Continuous fun f ↦ g a f + ∑ e ∈ s, g e f := (hg a).add ih
      simpa [Finset.sum_insert ha] using hadd
  simp only [GeneralizedFlow.netFlow_def]
  refine Continuous.sub (hsum Finset.univ _ fun e ↦ ?_) (hsum Finset.univ _ fun e ↦ ?_)
  · by_cases h : N.dst e = v
    · simp only [h, ↓reduceIte]; exact continuous_const.mul (continuous_apply e)
    · simp only [h, ↓reduceIte]; exact continuous_const
  · by_cases h : N.src e = v
    · simp only [h, ↓reduceIte]; exact continuous_apply e
    · simp only [h, ↓reduceIte]; exact continuous_const

private lemma tendsto_utility_of_tendsto {M V E : Type*} [Finite M] [Fintype E]
    [DecidableEq V] (GN : GeneralizedNetwork M V E) (hzero : GN.utility 0 = 0)
    {x : M → ℝ} (hx : x ∈ nonnegOrthant M) {xSeq : ℕ → M → ℝ}
    (hxSeq : ∀ k, xSeq k ∈ nonnegOrthant M) (hlim : Tendsto xSeq atTop (𝓝 x)) :
    Tendsto (fun k ↦ GN.utility (xSeq k)) atTop (𝓝 (GN.utility x)) := by
  cases nonempty_fintype M
  rw [tendsto_order]
  refine ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · have hε : 0 < GN.utility x - l := sub_pos.mpr hl
    rcases eq_or_lt_of_le (GN.utility_nonneg hx) with hu0 | hupos
    · refine Eventually.of_forall fun k ↦ ?_
      have hnn := GN.utility_nonneg (hxSeq k)
      linarith
    · let ε : ℝ := GN.utility x - l
      let t : ℝ := max 0 (1 - ε / (2 * GN.utility x))
      have ht0 : 0 ≤ t := le_max_left _ _
      have ht1 : t < 1 := max_lt zero_lt_one (sub_lt_self _ (div_pos hε (by positivity)))
      have htu : l < t * GN.utility x := by
        have h1 : (1 - ε / (2 * GN.utility x)) * GN.utility x = GN.utility x - ε / 2 := by
          field_simp [hupos.ne']
        have h2 : (1 - ε / (2 * GN.utility x)) * GN.utility x ≤ t * GN.utility x :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hupos.le
        linarith
      have hcoord : ∀ j : M, ∀ᶠ k in atTop, t * x j ≤ xSeq k j := by
        intro j
        rcases eq_or_lt_of_le (hx j) with hxj0 | hxj_pos
        · exact Eventually.of_forall fun k ↦ by simpa [← hxj0] using hxSeq k j
        · have htxj : t * x j < x j := by nlinarith
          have hlim_j : Tendsto (fun k ↦ xSeq k j) atTop (𝓝 (x j)) :=
            ((continuous_apply j).tendsto x).comp hlim
          exact (hlim_j.eventually (Ioi_mem_nhds htxj)).mono fun k hk ↦ hk.le
      have hle_seq : ∀ᶠ k in atTop, t • x ≤ xSeq k :=
        (eventually_all.mpr hcoord).mono fun k hk j ↦ hk j
      refine hle_seq.mono fun k hk ↦ ?_
      have hconc := GN.concaveOn_utility.2 hx (zero_mem_nonnegOrthant M) ht0
        (sub_nonneg.mpr ht1.le) (add_sub_cancel t 1)
      have hsmul : t * GN.utility x ≤ GN.utility (t • x) := by
        simpa [hzero, smul_eq_mul] using hconc
      have hmono : GN.utility (t • x) ≤ GN.utility (xSeq k) :=
        GN.utility_mono (smul_mem_nonnegOrthant ht0 hx) hk
      linarith
  · have hε : 0 < u - GN.utility x := sub_pos.mpr hu
    by_contra hnot
    have hfreq : ∃ᶠ k in atTop, u ≤ GN.utility (xSeq k) :=
      (Filter.not_eventually.mp hnot).mono fun _ hk ↦ not_lt.mp hk
    obtain ⟨φ, hφ_mono, hφ_ge⟩ := extraction_of_frequently_atTop hfreq
    have hopt : ∀ k, ∃ f : E → ℝ, GN.IsFeasible (xSeq (φ k)) f ∧
        GeneralizedFlow.netFlow GN.net f GN.net.sink = GN.utility (xSeq (φ k)) :=
      fun k ↦ GN.exists_optimalFlow (hxSeq (φ k))
    choose f hf_feas hf_val using hopt
    let K : Set (E → ℝ) := Set.pi Set.univ fun e ↦ Set.Icc 0 (GN.net.cap e)
    have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hf_mem : ∀ k, f k ∈ K := fun k e _ ↦ ⟨(hf_feas k).nonneg e, (hf_feas k).le_cap e⟩
    obtain ⟨fStar, hfStar_mem, ψ, hψ_mono, hfStar_lim⟩ := hK.tendsto_subseq hf_mem
    have hx_sub : Tendsto (fun k ↦ xSeq (φ (ψ k))) atTop (𝓝 x) :=
      hlim.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
    have hfStar_feas : GN.IsFeasible x fStar := by
      rw [GN.isFeasible_iff]
      refine ⟨fun e ↦ hfStar_mem e (Set.mem_univ e), fun j ↦ ?_, fun v hvS hvt ↦ ?_⟩
      · have hlim_lhs : Tendsto (fun k ↦ -(xSeq (φ (ψ k)) j)) atTop (𝓝 (-x j)) :=
          (((continuous_apply j).tendsto x).comp hx_sub).neg
        have hlim_rhs : Tendsto
            (fun k ↦ GeneralizedFlow.netFlow GN.net (f (ψ k)) (GN.supplyVertex j))
            atTop (𝓝 (GeneralizedFlow.netFlow GN.net fStar (GN.supplyVertex j))) :=
          ((continuous_netFlow GN.net (GN.supplyVertex j)).tendsto fStar).comp hfStar_lim
        exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
          (Eventually.of_forall fun k ↦ (hf_feas (ψ k)).supply_le_netFlow j)
      · have hlim_net : Tendsto (fun k ↦ GeneralizedFlow.netFlow GN.net (f (ψ k)) v)
            atTop (𝓝 (GeneralizedFlow.netFlow GN.net fStar v)) :=
          ((continuous_netFlow GN.net v).tendsto fStar).comp hfStar_lim
        exact ge_of_tendsto hlim_net
          (Eventually.of_forall fun k ↦ (hf_feas (ψ k)).zero_le_netFlow hvS hvt)
    have hle_u : GeneralizedFlow.netFlow GN.net fStar GN.net.sink ≤ GN.utility x :=
      GN.netFlow_sink_le_utility hfStar_feas
    have hlim_sink : Tendsto (fun k ↦ GeneralizedFlow.netFlow GN.net (f (ψ k)) GN.net.sink)
        atTop (𝓝 (GeneralizedFlow.netFlow GN.net fStar GN.net.sink)) :=
      ((continuous_netFlow GN.net GN.net.sink).tendsto fStar).comp hfStar_lim
    have hge_u : u ≤ GeneralizedFlow.netFlow GN.net fStar GN.net.sink :=
      ge_of_tendsto hlim_sink (Eventually.of_forall fun k ↦
        (hφ_ge (ψ k)).trans_eq (hf_val (ψ k)).symm)
    linarith

/-- A generalized network utility function with zero value at zero is continuous on the
nonnegative orthant. -/
theorem GeneralizedNetwork.continuousOn_utility {M V E : Type*} [Finite M] [Fintype E]
    [DecidableEq V] (GN : GeneralizedNetwork M V E) (hzero : GN.utility 0 = 0) :
    ContinuousOn GN.utility (nonnegOrthant M) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact SeqContinuous.continuous fun u v huv ↦
    tendsto_utility_of_tendsto GN hzero v.2 (fun k ↦ (u k).2)
      ((continuous_subtype_val.tendsto v).comp huv)

theorem GeneralizedNetwork.isUtilityFun {M V E : Type*} [Fintype M] [Fintype E] [DecidableEq V]
    (GN : GeneralizedNetwork M V E) (hzero : GN.utility 0 = 0)
    (hpos : ∃ x ∈ nonnegOrthant M, 0 < GN.utility x) : IsUtilityFun GN.utility where
  map_zero := hzero
  concaveOn := GN.concaveOn_utility
  continuousOn := GN.continuousOn_utility hzero
  monotoneOn := fun _ hx _ _ hxy ↦ GN.utility_mono hx hxy
  exists_pos := hpos

theorem isUtilityFun_of_isGeneralizedNetworkUtility {M : Type*} [Fintype M]
    {u : (M → ℝ) → ℝ} (hu : IsGeneralizedNetworkUtility u) : IsUtilityFun u := by
  rcases hu with ⟨nV, nE, GN, hzero, hpos, heq⟩; have hGN := GN.isUtilityFun hzero hpos
  refine ⟨(heq 0 (zero_mem_nonnegOrthant M)).trans hzero, ⟨convex_nonnegOrthant M, ?_⟩,
    hGN.continuousOn.congr heq, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    rw [heq x hx, heq y hy, heq _ (convex_nonnegOrthant M hx hy ha hb hab)]
    exact hGN.concaveOn.2 hx hy ha hb hab
  · intro x hx y hy hxy; rw [heq x hx, heq y hy]; exact hGN.monotoneOn hx hy hxy
  · rcases hpos with ⟨x, hx, hux⟩; exact ⟨x, hx, (heq x hx).symm ▸ hux⟩
/-- Weighted sum over `GN.supplySet` pulls back along `GN.supplyVertex` to `M`. -/
theorem GeneralizedNetwork.sum_ite_supplySet_mul {M V E : Type*} [Fintype M] [Fintype V]
    (GN : GeneralizedNetwork M V E) [DecidablePred (· ∈ GN.supplySet)] (p : M → ℝ) (y : V → ℝ) :
    (∑ v : V, if v ∈ GN.supplySet then GN.supplyVec p v * y v else 0) =
      ∑ j : M, p j * y (GN.supplyVertex j) := by
  classical
  have hf : Finset.univ.filter (· ∈ GN.supplySet) = Finset.univ.image GN.supplyVertex := by
    ext v; simp [GN.supplySet_def]
  rw [← Finset.sum_filter, hf, Finset.sum_image fun j _ j' _ h ↦ GN.supplyVertex.injective h]
  exact Finset.sum_congr rfl fun j _ ↦ by simp
theorem GeneralizedNetwork.hasSequentialDemandAttainment {M V E : Type*}
    [Fintype M] [Finite V] [Fintype E] [DecidableEq V]
    (GN : GeneralizedNetwork M V E) (hzero : GN.utility 0 = 0) :
    HasSequentialDemandAttainment GN.utility := by
  classical
  cases nonempty_fintype V; rw [hasSequentialDemandAttainment_iff]
  intro p hp b hb x hx val hlim_b hlim_u; have hlim_b' : Tendsto (fun k ↦ ∑ v : V,
      if v ∈ GN.supplySet then GN.supplyVec p v * GN.supplyVec (x k) v else 0) atTop (𝓝 b) :=
    hlim_b.congr' (Eventually.of_forall fun k ↦ by
      dsimp only; rw [sum_ite_supplySet_mul]; exact Finset.sum_congr rfl fun j _ ↦ by simp)
  obtain ⟨y_star, hy_nn, hy_val, hy_b⟩ := GeneralizedFlow.exists_attainment_of_tendsto_ite
    GN.net GN.supplySet (by simpa [GeneralizedNetwork.utility_def] using hzero)
    (fun y _ ↦ GeneralizedFlow.bddAbove_flowValues GN.net GN.supplySet y)
    (GN.supplyVec_nonneg_on_supplySet hp)
    (fun k v hv ↦ GN.supplyVec_nonneg_on_supplySet (hx k) v hv) hlim_b' hlim_u
  let xStar : M → ℝ := fun j ↦ y_star (GN.supplyVertex j)
  refine ⟨xStar, fun j ↦ hy_nn (GN.supplyVertex j) (GN.supplyVertex_mem_supplySet j), ?_, ?_⟩
  · rw [GeneralizedNetwork.utility_def, GeneralizedFlow.maxFlowValue_def]
    simp_rw [show ∀ f : E → ℝ, GeneralizedFlow.IsFeasibleFlow GN.net GN.supplySet
        (GN.supplyVec xStar) f ↔ GeneralizedFlow.IsFeasibleFlow GN.net GN.supplySet y_star f
      from fun f ↦ by
        rw [GeneralizedFlow.isFeasibleFlow_iff, GeneralizedFlow.isFeasibleFlow_iff]
        exact and_congr Iff.rfl (and_congr (forall₂_congr fun v hv ↦ by
          rcases hv with ⟨j, rfl⟩; simp [xStar]) Iff.rfl)]
    exact hy_val
  · rw [show p ⬝ᵥ xStar = ∑ v : V, if v ∈ GN.supplySet then GN.supplyVec p v * y_star v else 0
      from (GN.sum_ite_supplySet_mul p y_star).symm]; exact hy_b
theorem hasSequentialDemandAttainment_of_isGeneralizedNetworkUtility {M : Type*} [Fintype M]
    {u : (M → ℝ) → ℝ} (hu : IsGeneralizedNetworkUtility u) : HasSequentialDemandAttainment u := by
  rcases hu with ⟨nV, nE, GN, hzero, _, heq⟩
  rw [hasSequentialDemandAttainment_iff]; intro p hp b hb x hx val hlim_b hlim_u
  obtain ⟨xStar, hxStar_nn, hu_eq, hb_eq⟩ := GN.hasSequentialDemandAttainment hzero p hp b hb x hx
    val hlim_b (hlim_u.congr fun k ↦ heq (x k) (hx k))
  exact ⟨xStar, hxStar_nn, (heq xStar hxStar_nn).trans hu_eq, hb_eq⟩
theorem galePriceDomain_eq_nonnegOrthant_of_network {M V E : Type*}
    [Fintype M] [Fintype E] [DecidableEq V] (GN : GeneralizedNetwork M V E) :
    galePriceDomain GN.utility = nonnegOrthant M := by
  refine subset_antisymm (fun q hq ↦ (mem_galePriceDomain_iff.mp hq).1) fun q hq ↦ ?_
  refine mem_galePriceDomain_iff.mpr ⟨hq, 1, zero_lt_one,
    Real.log (∑ e : E, GN.net.gain e * GN.net.cap e), ?_⟩
  rintro r ⟨y, ⟨hy_nn, hy_pos⟩, rfl⟩
  have hy_le : GN.utility y ≤ ∑ e : E, GN.net.gain e * GN.net.cap e := by
    rw [GeneralizedNetwork.utility_eq_sSup]
    refine csSup_le ⟨0, 0, GN.isFeasible_zero hy_nn, GeneralizedFlow.netFlow_zero GN.net _⟩ ?_
    rintro _ ⟨f, hf, rfl⟩; exact hf.to_isFeasibleFlow.netFlow_sink_le_sum_gain_mul_cap
  have hlog := Real.log_le_log hy_pos hy_le
  have hqy : 0 ≤ q ⬝ᵥ y := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hq j) (hy_nn j)
  rw [galeObj_def, one_mul]; linarith
theorem galePriceDomain_eq_nonnegOrthant_of_isGeneralizedNetworkUtility {M : Type*} [Fintype M]
    {u : (M → ℝ) → ℝ} (hu : IsGeneralizedNetworkUtility u) :
    galePriceDomain u = nonnegOrthant M := by
  rcases hu with ⟨nV, nE, GN, _, _, heq⟩
  have hdom : galePriceDomain u = galePriceDomain GN.utility := by
    ext q; simp only [mem_galePriceDomain_iff]
    refine and_congr Iff.rfl (exists_congr fun b ↦ and_congr Iff.rfl ?_)
    have himg : (galeObj u q b) '' {y ∈ nonnegOrthant M | 0 < u y} =
        (galeObj GN.utility q b) '' {y ∈ nonnegOrthant M | 0 < GN.utility y} := by
      ext r; simp only [Set.mem_image, Set.mem_sep_iff, galeObj_def]
      constructor <;> rintro ⟨y, ⟨hy, huy⟩, rfl⟩
      · exact ⟨y, ⟨hy, (heq y hy) ▸ huy⟩, by rw [heq y hy]⟩
      · exact ⟨y, ⟨hy, (heq y hy).symm ▸ huy⟩, by rw [heq y hy]⟩
    rw [himg]
  exact hdom.trans (galePriceDomain_eq_nonnegOrthant_of_network GN)
end NetworkCarrier

/-! ### 2. SPLC, Leontief-free, and production embeddings (`setting.tex`, lines 94--118) -/
section Embeddings
private lemma sum_prod_subtype {M K : Type*} [Fintype M] [Fintype K]
    (P : M × K → Prop) [DecidablePred P] [Fintype {p : M × K // P p}]
    (g : ∀ j k, P (j, k) → ℝ) : (∑ e : {p : M × K // P p}, g e.1.1 e.1.2 e.2) =
      ∑ j : M, ∑ k : K, if h : P (j, k) then g j k h else 0 := by
  have h1 : (∑ e : {p : M × K // P p}, g e.1.1 e.1.2 e.2) =
      ∑ p ∈ Finset.univ.filter P, if h : P p then g p.1 p.2 h else 0 :=
    Finset.sum_bij (fun e _ ↦ e.1) (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
      fun e _ ↦ by simp [e.2]
  rw [h1, Finset.sum_filter]
  exact (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp_all)
private lemma sum_prod_ite_eq {M K : Type*} [Finite M] [Fintype K] [DecidableEq M]
    (P : M × K → Prop) [DecidablePred P] [Fintype {p : M × K // P p}]
    (g : ∀ j k, P (j, k) → ℝ) (j₀ : M) :
    (∑ e : {p : M × K // P p}, if e.1.1 = j₀ then g e.1.1 e.1.2 e.2 else 0) =
      ∑ k : K, if h : P (j₀, k) then g j₀ k h else 0 := by
  cases nonempty_fintype M
  rw [sum_prod_subtype P (fun j k h ↦ if j = j₀ then g j k h else 0),
    Finset.sum_eq_single j₀ _ (fun h ↦ absurd (Finset.mem_univ j₀) h)]
  · exact Finset.sum_congr rfl fun k _ ↦ by simp
  · intro j _ hj; exact Finset.sum_eq_zero fun k _ ↦ by simp [hj]
/-- One-layer generalized flow network representing an SPLC utility function. -/
def splcNetwork {M K : Type*} (segLen segRate : M → K → ℝ) (hlen : ∀ j k, 0 ≤ segLen j k) :
    GeneralizedNetwork M (M ⊕ Unit) {p : M × K // 0 < segRate p.1 p.2} where
  net :=
    { src := fun e ↦ Sum.inl e.1.1, dst := fun _ ↦ Sum.inr (), sink := Sum.inr ()
      cap := fun e ↦ segLen e.1.1 e.1.2, gain := fun e ↦ segRate e.1.1 e.1.2
      cap_nonneg := fun e ↦ hlen e.1.1 e.1.2, gain_pos := fun e ↦ e.2 }
  supplyVertex := Function.Embedding.inl; disjoint_sink := fun _ ↦ Sum.inl_ne_inr
/-- Separable piecewise linear concave (SPLC) utility function. -/
noncomputable def splcUtility {M K : Type*} [Fintype M] [Fintype K]
    (segLen segRate : M → K → ℝ) (x : M → ℝ) : ℝ :=
  sSup {val : ℝ | ∃ z : M → K → ℝ, (∀ j k, 0 ≤ z j k ∧ z j k ≤ segLen j k) ∧
    (∀ j, (∑ k, z j k) ≤ x j) ∧ (∑ j, ∑ k, segRate j k * z j k) = val}
theorem splcUtility_def {M K : Type*} [Fintype M] [Fintype K]
    (segLen segRate : M → K → ℝ) (x : M → ℝ) :
    splcUtility segLen segRate x =
      sSup {val : ℝ | ∃ z : M → K → ℝ, (∀ j k, 0 ≤ z j k ∧ z j k ≤ segLen j k) ∧
        (∀ j, (∑ k, z j k) ≤ x j) ∧ (∑ j, ∑ k, segRate j k * z j k) = val} :=
  rfl
/-- On `nonnegOrthant M`, the utility of `splcNetwork` equals `splcUtility`. -/
theorem splcNetwork_utility_eq {M K : Type*} [Fintype M] [Fintype K] [DecidableEq M]
    (segLen segRate : M → K → ℝ) [Fintype {p : M × K // 0 < segRate p.1 p.2}]
    (hlen : ∀ j k, 0 ≤ segLen j k) (hrate : ∀ j k, 0 ≤ segRate j k)
    {x : M → ℝ} (_hx : x ∈ nonnegOrthant M) :
    (splcNetwork segLen segRate hlen).utility x = splcUtility segLen segRate x := by
  classical
  let GN := splcNetwork segLen segRate hlen
  let extF (f : {p : M × K // 0 < segRate p.1 p.2} → ℝ) (j : M) (k : K) : ℝ :=
    if h : 0 < segRate j k then f ⟨(j, k), h⟩ else 0
  have hnet_in (f j) : GeneralizedFlow.netFlow GN.net f (.inl j) = -∑ k : K, extF f j k := by
    rw [GeneralizedFlow.netFlow_def]
    simp only [GN, splcNetwork, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, zero_sub,
      neg_inj, Sum.inl.injEq]
    exact sum_prod_ite_eq (fun p : M × K ↦ 0 < segRate p.1 p.2) (fun j' k h ↦ f ⟨(j', k), h⟩) j
  have hnet_sink (f) : GeneralizedFlow.netFlow GN.net f GN.net.sink =
      ∑ j : M, ∑ k : K, segRate j k * extF f j k := by
    rw [GeneralizedFlow.netFlow_def]
    simp only [GN, splcNetwork, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, sub_zero]
    rw [sum_prod_subtype (fun p : M × K ↦ 0 < segRate p.1 p.2)
      (fun j k h ↦ segRate j k * f ⟨(j, k), h⟩)]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      by_cases h : 0 < segRate j k <;> simp [extF, h]
  have hfeas (f) : GN.IsFeasible x f ↔
      (∀ j k, 0 ≤ extF f j k ∧ extF f j k ≤ segLen j k) ∧ (∀ j, (∑ k, extF f j k) ≤ x j) := by
    rw [GN.isFeasible_iff]; constructor
    · rintro ⟨hcap, hsup, _⟩; refine ⟨fun j k ↦ ?_, fun j ↦ ?_⟩
      · by_cases h : 0 < segRate j k
        · simpa [extF, h, GN, splcNetwork] using hcap ⟨(j, k), h⟩
        · simp [extF, h, hlen j k]
      · have hj := hsup j; change -x j ≤ GeneralizedFlow.netFlow GN.net f (.inl j) at hj
        rw [hnet_in f j] at hj; linarith
    · rintro ⟨hz, hx_le⟩; refine ⟨fun e ↦ ?_, fun j ↦ ?_, fun v hvS hvt ↦ ?_⟩
      · simpa [extF, e.2, GN, splcNetwork] using hz e.1.1 e.1.2
      · change -x j ≤ GeneralizedFlow.netFlow GN.net f (.inl j); rw [hnet_in f j]
        linarith [hx_le j]
      · rcases v with j | ⟨⟩
        · exact False.elim (hvS (GN.supplyVertex_mem_supplySet j))
        · exact False.elim (hvt rfl)
  rw [GN.utility_eq_sSup, splcUtility]; congr 1; ext val; constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨extF f, (hfeas f).mp hf |>.1, (hfeas f).mp hf |>.2, (hnet_sink f).symm⟩
  · rintro ⟨z, hz, hsum, rfl⟩
    let f : {p : M × K // 0 < segRate p.1 p.2} → ℝ := fun e ↦ z e.1.1 e.1.2
    have hext_le (j k) : extF f j k ≤ z j k := by
      by_cases h : 0 < segRate j k <;> simp [extF, h, f, (hz j k).1]
    refine ⟨f, (hfeas f).mpr ⟨fun j k ↦ ⟨by
        by_cases h : 0 < segRate j k <;> simp [extF, h, f, (hz j k).1],
      (hext_le j k).trans (hz j k).2⟩,
      fun j ↦ (Finset.sum_le_sum fun k _ ↦ hext_le j k).trans (hsum j)⟩, ?_⟩
    rw [hnet_sink f]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : 0 < segRate j k
    · simp [extF, h, f]
    · simp [extF, le_antisymm (not_lt.mp h) (hrate j k)]
/-- SPLC utility is a generalized network utility function when some segment has positive length
and positive rate. -/
theorem splcUtility_isGeneralizedNetworkUtility
    {M K : Type*} [Fintype M] [Fintype K] (segLen segRate : M → K → ℝ)
    (hlen : ∀ j k, 0 ≤ segLen j k) (hrate : ∀ j k, 0 ≤ segRate j k)
    (hpos : ∃ j k, 0 < segLen j k ∧ 0 < segRate j k) :
    IsGeneralizedNetworkUtility (splcUtility segLen segRate) := by
  classical
  let GN := splcNetwork segLen segRate hlen
  have hzero : GN.utility 0 = 0 := by
    have hnn := GN.utility_nonneg (zero_mem_nonnegOrthant M)
    rw [splcNetwork_utility_eq segLen segRate hlen hrate (zero_mem_nonnegOrthant M),
      splcUtility] at hnn ⊢
    refine le_antisymm (csSup_le ⟨0, 0, fun j k ↦ ⟨le_rfl, hlen j k⟩,
      fun _ ↦ by simp, by simp⟩ ?_) hnn
    rintro _ ⟨z, hz, hx0, rfl⟩; exact Finset.sum_nonpos fun j _ ↦ Finset.sum_nonpos fun k _ ↦ by
      have hz0 : z j k = 0 := le_antisymm
        ((Finset.single_le_sum (fun k' _ ↦ (hz j k').1) (Finset.mem_univ k)).trans (hx0 j))
        (hz j k).1
      simp [hz0]
  obtain ⟨j₀, k₀, hlen₀, hrate₀⟩ := hpos
  let x₀ : M → ℝ := fun j ↦ if j = j₀ then segLen j₀ k₀ else 0
  have hx₀ : x₀ ∈ nonnegOrthant M := fun j ↦ by by_cases hj : j = j₀ <;> simp [x₀, hj, hlen]
  let z₀ : M → K → ℝ := fun j k ↦ if j = j₀ then (if k = k₀ then segLen j₀ k₀ else 0) else 0
  have hpos_val : 0 < GN.utility x₀ := by
    rw [splcNetwork_utility_eq segLen segRate hlen hrate hx₀, splcUtility]
    refine lt_of_lt_of_le (mul_pos hrate₀ hlen₀) (le_csSup ⟨∑ j, ∑ k, segRate j k * segLen j k, by
      rintro _ ⟨z, hz, _, rfl⟩; exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hz j k).2 (hrate j k)⟩ ⟨z₀, fun j k ↦ ?_, fun j ↦ ?_,
      by simp [z₀, mul_ite]⟩)
    · by_cases hj : j = j₀ <;> by_cases hk : k = k₀ <;> simp [z₀, hj, hk, hlen]
    · by_cases hj : j = j₀ <;> simp [z₀, x₀, hj]
  exact (GN.isGeneralizedNetworkUtility hzero ⟨x₀, hx₀, hpos_val⟩).of_eq_on
    fun x hx ↦ (splcNetwork_utility_eq segLen segRate hlen hrate hx).symm
/-- Two-layer generalized flow network representing a Leontief-free utility function. -/
noncomputable def leontiefFreeNetwork {M K : Type*} (a : M → K → ℝ) (ell : K → ℝ)
    (ha : ∀ j k, 0 ≤ a j k) (hell : ∀ k, 0 ≤ ell k) :
    GeneralizedNetwork M (M ⊕ K ⊕ Unit) ({p : M × K // 0 < a p.1 p.2} ⊕ K) where
  net :=
    { src := fun e ↦ match e with | .inl e₁ => .inl e₁.1.1 | .inr k => .inr (.inl k)
      dst := fun e ↦ match e with | .inl e₁ => .inr (.inl e₁.1.2) | .inr _ => .inr (.inr ())
      sink := .inr (.inr ())
      cap := fun e ↦ match e with | .inl e₁ => ell e₁.1.2 / a e₁.1.1 e₁.1.2 | .inr k => ell k
      gain := fun e ↦ match e with | .inl e₁ => a e₁.1.1 e₁.1.2 | .inr _ => 1
      cap_nonneg := fun e ↦ match e with
        | .inl e₁ => div_nonneg (hell e₁.1.2) (ha e₁.1.1 e₁.1.2) | .inr k => hell k
      gain_pos := fun e ↦ match e with | .inl e₁ => e₁.2 | .inr _ => zero_lt_one }
  supplyVertex := Function.Embedding.inl; disjoint_sink := fun _ ↦ Sum.inl_ne_inr
/-- Leontief-free utility function `max ∑ k, u k` subject to `u k = ∑ j, a j k * z j k ≤ ell k`,
`∑ k, z j k ≤ x j`, and `z ≥ 0`. -/
noncomputable def leontiefFreeUtility {M K : Type*} [Fintype M] [Fintype K]
    (a : M → K → ℝ) (ell : K → ℝ) (x : M → ℝ) : ℝ :=
  sSup {val : ℝ | ∃ (u : K → ℝ) (z : M → K → ℝ),
    (∀ j k, 0 ≤ z j k) ∧ (∀ k, (∑ j, a j k * z j k) ≤ ell k) ∧
    (∀ j, (∑ k, z j k) ≤ x j) ∧ (∀ k, u k = ∑ j, a j k * z j k) ∧ (∑ k, u k) = val}
/-- On `nonnegOrthant M`, the utility of `leontiefFreeNetwork` equals `leontiefFreeUtility`. -/
theorem leontiefFreeNetwork_utility_eq {M K : Type*} [Fintype M] [Fintype K]
    [DecidableEq M] [DecidableEq K] (a : M → K → ℝ) (ell : K → ℝ)
    [Fintype {p : M × K // 0 < a p.1 p.2}] (ha : ∀ j k, 0 ≤ a j k) (hell : ∀ k, 0 ≤ ell k)
    {x : M → ℝ} (_hx : x ∈ nonnegOrthant M) :
    (leontiefFreeNetwork a ell ha hell).utility x = leontiefFreeUtility a ell x := by
  classical
  let GN := leontiefFreeNetwork a ell ha hell
  let extF (f : {p : M × K // 0 < a p.1 p.2} ⊕ K → ℝ) (j : M) (k : K) : ℝ :=
    if h : 0 < a j k then f (.inl ⟨(j, k), h⟩) else 0
  have hnet_in (f j) : GeneralizedFlow.netFlow GN.net f (.inl j) = -∑ k : K, extF f j k := by
    rw [GeneralizedFlow.netFlow_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [GN, leontiefFreeNetwork, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero,
      add_zero, Sum.inl.injEq]
    rw [zero_sub, neg_inj]
    exact sum_prod_ite_eq (fun p : M × K ↦ 0 < a p.1 p.2) (fun j' k h ↦ f (.inl ⟨(j', k), h⟩)) j
  have hnet_mid (f k) : GeneralizedFlow.netFlow GN.net f (.inr (.inl k)) =
      (∑ j : M, a j k * extF f j k) - f (.inr k) := by
    rw [GeneralizedFlow.netFlow_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [GN, leontiefFreeNetwork, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, ↓reduceIte,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, add_zero, zero_add]; congr 1
    rw [sum_prod_subtype (fun p : M × K ↦ 0 < a p.1 p.2)
      (fun j k' h ↦ if k' = k then a j k' * f (.inl ⟨(j, k'), h⟩) else 0), Finset.sum_comm,
      Finset.sum_eq_single k _ (fun h ↦ absurd (Finset.mem_univ k) h)]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [extF]
    · intro k' _ hk'; exact Finset.sum_eq_zero fun j _ ↦ by simp [hk']
  have hnet_sink (f) : GeneralizedFlow.netFlow GN.net f GN.net.sink = ∑ k : K, f (.inr k) := by
    rw [GeneralizedFlow.netFlow_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [GN, leontiefFreeNetwork]
  rw [GN.utility_eq_sSup, leontiefFreeUtility]; congr 1; ext val; constructor
  · rintro ⟨f, hf, rfl⟩; rw [GN.isFeasible_iff] at hf; rcases hf with ⟨hcap, hsup, hmid⟩
    let inflow : K → ℝ := fun k ↦ ∑ j : M, a j k * extF f j k
    have hin_nn (k) : 0 ≤ inflow k := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (ha j k) (by by_cases h : 0 < a j k <;> simp [extF, h, (hcap _).1])
    have hfk_le (k) : f (.inr k) ≤ inflow k := sub_nonneg.mp <| by
      have hk := hmid (.inr (.inl k)) (by rintro ⟨j, hj⟩; exact Sum.inl_ne_inr hj)
        (by simp [GN, leontiefFreeNetwork]); rwa [hnet_mid f k] at hk
    let theta : K → ℝ := fun k ↦ if 0 < inflow k then f (.inr k) / inflow k else 0
    have hθ_mul (k) : theta k * inflow k = f (.inr k) := by
      by_cases hk : 0 < inflow k
      · simp [theta, hk, div_mul_cancel₀ _ hk.ne']
      · have hin0 := le_antisymm (not_lt.mp hk) (hin_nn k)
        have hfk0 := le_antisymm ((hfk_le k).trans_eq hin0) (hcap (.inr k)).1
        simp [theta, hin0, hfk0]
    let z : M → K → ℝ := fun j k ↦ theta k * extF f j k
    have hsum_z (k) : (∑ j, a j k * z j k) = theta k * inflow k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [z]; ring
    refine ⟨fun k ↦ ∑ j, a j k * z j k, z, fun j k ↦ mul_nonneg ?_
        (by by_cases h : 0 < a j k <;> simp [extF, h, (hcap _).1]),
      fun k ↦ by rw [hsum_z, hθ_mul]; exact (hcap (.inr k)).2, fun j ↦ ?_, fun _ ↦ rfl, ?_⟩
    · by_cases hk : 0 < inflow k
      · simp [theta, hk, div_nonneg (hcap (.inr k)).1 hk.le]
      · simp [theta, hk]
    · have hj := hsup j; change -x j ≤ GeneralizedFlow.netFlow GN.net f (.inl j) at hj
      rw [hnet_in f j] at hj
      have hle : (∑ k, z j k) ≤ ∑ k, extF f j k := Finset.sum_le_sum fun k _ ↦ by
        have hθ1 : theta k ≤ 1 := by
          by_cases hk : 0 < inflow k
          · simp [theta, hk, (div_le_one hk).mpr (hfk_le k)]
          · simp [theta, hk]
        have he0 : 0 ≤ extF f j k := by by_cases h : 0 < a j k <;> simp [extF, h, (hcap _).1]
        simpa [z] using mul_le_of_le_one_left he0 hθ1
      linarith
    · rw [hnet_sink f]; exact Finset.sum_congr rfl fun k _ ↦ (hsum_z k).trans (hθ_mul k)
  · rintro ⟨u, z, hz0, hle_ell, hle_x, hu_eq, rfl⟩
    let f : {p : M × K // 0 < a p.1 p.2} ⊕ K → ℝ :=
      Sum.elim (fun e₁ ↦ z e₁.1.1 e₁.1.2) (fun k ↦ ∑ j, a j k * z j k)
    have hext_le (j k) : extF f j k ≤ z j k := by
      by_cases h : 0 < a j k <;> simp [extF, h, f, hz0 j k]
    have hext_mul (j k) : a j k * extF f j k = a j k * z j k := by
      by_cases h : 0 < a j k
      · simp [extF, h, f]
      · simp [extF, le_antisymm (not_lt.mp h) (ha j k)]
    refine ⟨f, (GN.isFeasible_iff x f).mpr ⟨fun e ↦ ?_, fun j ↦ ?_, fun v hvS hvt ↦ ?_⟩, ?_⟩
    · rcases e with ⟨⟨j, k⟩, hjk⟩ | k
      · exact ⟨hz0 j k, (le_div_iff₀' hjk).mpr ((Finset.single_le_sum (fun j' _ ↦
          mul_nonneg (ha j' k) (hz0 j' k)) (Finset.mem_univ j)).trans (hle_ell k))⟩
      · exact ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j k) (hz0 j k), hle_ell k⟩
    · change -x j ≤ GeneralizedFlow.netFlow GN.net f (.inl j); rw [hnet_in f j]
      linarith [(Finset.sum_le_sum fun k _ ↦ hext_le j k).trans (hle_x j)]
    · rcases v with j | k | ⟨⟩
      · exact False.elim (hvS (GN.supplyVertex_mem_supplySet j))
      · rw [hnet_mid f k]; simp [f, hext_mul]
      · exact False.elim (hvt rfl)
    · rw [hnet_sink f]; exact Finset.sum_congr rfl fun k _ ↦ (hu_eq k).symm
/-- Leontief-free utility is a generalized network utility function when there exists `(j, k)`
with `0 < a j k` and `0 < ell k`. -/
theorem leontiefFreeUtility_isGeneralizedNetworkUtility
    {M K : Type*} [Fintype M] [Fintype K] (a : M → K → ℝ) (ell : K → ℝ)
    (ha : ∀ j k, 0 ≤ a j k) (hell : ∀ k, 0 ≤ ell k) (hpos : ∃ j k, 0 < a j k ∧ 0 < ell k) :
    IsGeneralizedNetworkUtility (leontiefFreeUtility a ell) := by
  classical
  let GN := leontiefFreeNetwork a ell ha hell
  have hzero : GN.utility 0 = 0 := by
    have hnn := GN.utility_nonneg (zero_mem_nonnegOrthant M)
    rw [leontiefFreeNetwork_utility_eq a ell ha hell (zero_mem_nonnegOrthant M),
      leontiefFreeUtility] at hnn ⊢
    refine le_antisymm (csSup_le ⟨0, 0, 0, fun _ _ ↦ le_rfl, fun _ ↦ by simp [hell],
      fun _ ↦ by simp, fun _ ↦ by simp, by simp⟩ ?_) hnn
    rintro _ ⟨u, z, hz0, _, hx0, hu, rfl⟩
    refine Finset.sum_nonpos fun k _ ↦ ?_; rw [hu k]; refine Finset.sum_nonpos fun j _ ↦ ?_
    have hzjk : z j k = 0 := le_antisymm
      ((Finset.single_le_sum (fun k' _ ↦ hz0 j k') (Finset.mem_univ k)).trans (hx0 j)) (hz0 j k)
    simp [hzjk]
  obtain ⟨j₀, k₀, ha₀, hell₀⟩ := hpos
  let x₀ : M → ℝ := fun j ↦ if j = j₀ then ell k₀ / a j₀ k₀ else 0
  have hx₀ : x₀ ∈ nonnegOrthant M := fun j ↦ by
    by_cases hj : j = j₀ <;> simp [x₀, hj, div_nonneg (hell k₀) (ha j₀ k₀)]
  let z₀ : M → K → ℝ := fun j k ↦ if j = j₀ then (if k = k₀ then ell k₀ / a j₀ k₀ else 0) else 0
  have hpos_val : 0 < GN.utility x₀ := by
    rw [leontiefFreeNetwork_utility_eq a ell ha hell hx₀, leontiefFreeUtility]
    have hsum_k (k : K) : (∑ j : M, a j k * z₀ j k) = if k = k₀ then ell k₀ else 0 := by
      by_cases hk : k = k₀ <;> simp [z₀, hk, mul_div_cancel₀ _ ha₀.ne']
    refine lt_of_lt_of_le hell₀ (le_csSup ⟨∑ k, ell k, by
      rintro _ ⟨u, z, _, hl, _, hu, rfl⟩; exact Finset.sum_le_sum fun k _ ↦ (hu k).symm ▸ hl k⟩
      ⟨fun k ↦ ∑ j, a j k * z₀ j k, z₀, fun j k ↦ ?_, fun k ↦ ?_, fun j ↦ ?_,
        fun _ ↦ rfl, by simp [hsum_k]⟩)
    · by_cases hj : j = j₀ <;> by_cases hk : k = k₀ <;>
        simp [z₀, hj, hk, div_nonneg (hell k₀) (ha j₀ k₀)]
    · rw [hsum_k k]; by_cases hk : k = k₀ <;> simp [hk, hell k]
    · by_cases hj : j = j₀ <;> simp [x₀, z₀, hj]
  exact (GN.isGeneralizedNetworkUtility hzero ⟨x₀, hx₀, hpos_val⟩).of_eq_on
    fun x hx ↦ (leontiefFreeNetwork_utility_eq a ell ha hell hx).symm

private lemma sum_subtype_eq {K : Type*} [Fintype K]
    (P : K → Prop) [DecidablePred P] [Fintype {k : K // P k}]
    (g : ∀ k, P k → ℝ) :
    (∑ e : {k : K // P k}, g e.1 e.2) = ∑ k : K, if h : P k then g k h else 0 := by
  have h1 : (∑ e : {k : K // P k}, g e.1 e.2) =
      ∑ k ∈ Finset.univ.filter P, if h : P k then g k h else 0 :=
    Finset.sum_bij (fun e _ ↦ e.1) (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
      fun e _ ↦ by simp [e.2]
  rw [h1, Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : P k <;> simp [hk]

private lemma sum_subtype_ite_eq {K : Type*} [Finite K] [DecidableEq K]
    (P : K → Prop) [DecidablePred P] [Fintype {k : K // P k}]
    (g : ∀ k, P k → ℝ) (k₀ : K) :
    (∑ e : {k : K // P k}, if e.1 = k₀ then g e.1 e.2 else 0) =
      if h : P k₀ then g k₀ h else 0 := by
  cases nonempty_fintype K
  rw [sum_subtype_eq P (fun k h ↦ if k = k₀ then g k h else 0),
    Finset.sum_eq_single k₀ _ (fun h ↦ absurd (Finset.mem_univ k₀) h)]
  · simp
  · intro k _ hk; simp [hk]

/-- Two-layer generalized flow network representing a production utility function. -/
def productionNetwork {M K : Type*} (a t : M → K → ℝ) (r d : K → ℝ)
    (ht : ∀ j k, 0 ≤ t j k) (hd : ∀ k, 0 ≤ d k) :
    GeneralizedNetwork M (M ⊕ K ⊕ Unit)
      ({p : M × K // 0 < a p.1 p.2} ⊕ {k : K // 0 < r k}) where
  net :=
    { src := fun e ↦ match e with | .inl e₁ => .inl e₁.1.1 | .inr e₂ => .inr (.inl e₂.1)
      dst := fun e ↦ match e with | .inl e₁ => .inr (.inl e₁.1.2) | .inr _ => .inr (.inr ())
      sink := .inr (.inr ())
      cap := fun e ↦ match e with | .inl e₁ => t e₁.1.1 e₁.1.2 | .inr e₂ => d e₂.1
      gain := fun e ↦ match e with | .inl e₁ => a e₁.1.1 e₁.1.2 | .inr e₂ => r e₂.1
      cap_nonneg := fun e ↦ match e with
        | .inl e₁ => ht e₁.1.1 e₁.1.2 | .inr e₂ => hd e₂.1
      gain_pos := fun e ↦ match e with | .inl e₁ => e₁.2 | .inr e₂ => e₂.2 }
  supplyVertex := Function.Embedding.inl; disjoint_sink := fun _ ↦ Sum.inl_ne_inr

/-- Production utility function `max ∑ k, r k * y k` subject to `y k = ∑ j, a j k * z j k ≤ d k`,
`0 ≤ z j k ≤ t j k`, and `∑ k, z j k ≤ x j`. -/
noncomputable def productionUtility {M K : Type*} [Fintype M] [Fintype K]
    (a t : M → K → ℝ) (r d : K → ℝ) (x : M → ℝ) : ℝ :=
  sSup {val : ℝ | ∃ (y : K → ℝ) (z : M → K → ℝ),
    (∀ j k, 0 ≤ z j k ∧ z j k ≤ t j k) ∧ (∀ k, (∑ j, a j k * z j k) ≤ d k) ∧
    (∀ j, (∑ k, z j k) ≤ x j) ∧ (∀ k, y k = ∑ j, a j k * z j k) ∧ (∑ k, r k * y k) = val}

theorem productionUtility_def {M K : Type*} [Fintype M] [Fintype K]
    (a t : M → K → ℝ) (r d : K → ℝ) (x : M → ℝ) :
    productionUtility a t r d x =
      sSup {val : ℝ | ∃ (y : K → ℝ) (z : M → K → ℝ),
        (∀ j k, 0 ≤ z j k ∧ z j k ≤ t j k) ∧ (∀ k, (∑ j, a j k * z j k) ≤ d k) ∧
        (∀ j, (∑ k, z j k) ≤ x j) ∧ (∀ k, y k = ∑ j, a j k * z j k) ∧ (∑ k, r k * y k) = val} :=
  rfl

/-- On `nonnegOrthant M`, the utility of `productionNetwork` equals `productionUtility`. -/
theorem productionNetwork_utility_eq {M K : Type*} [Fintype M] [Fintype K]
    [DecidableEq M] [DecidableEq K] (a t : M → K → ℝ) (r d : K → ℝ)
    [Fintype {p : M × K // 0 < a p.1 p.2}] [Fintype {k : K // 0 < r k}]
    (ha : ∀ j k, 0 ≤ a j k) (ht : ∀ j k, 0 ≤ t j k) (hr : ∀ k, 0 ≤ r k) (hd : ∀ k, 0 ≤ d k)
    {x : M → ℝ} (_hx : x ∈ nonnegOrthant M) :
    (productionNetwork a t r d ht hd).utility x = productionUtility a t r d x := by
  classical
  let GN := productionNetwork a t r d ht hd
  let extF (f : {p : M × K // 0 < a p.1 p.2} ⊕ {k : K // 0 < r k} → ℝ) (j : M) (k : K) : ℝ :=
    if h : 0 < a j k then f (.inl ⟨(j, k), h⟩) else 0
  let extG (f : {p : M × K // 0 < a p.1 p.2} ⊕ {k : K // 0 < r k} → ℝ) (k : K) : ℝ :=
    if h : 0 < r k then f (.inr ⟨k, h⟩) else 0
  have hnet_in (f j) : GeneralizedFlow.netFlow GN.net f (.inl j) = -∑ k : K, extF f j k := by
    rw [GeneralizedFlow.netFlow_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [GN, productionNetwork, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero,
      add_zero, Sum.inl.injEq]
    rw [zero_sub, neg_inj]
    exact sum_prod_ite_eq (fun p : M × K ↦ 0 < a p.1 p.2) (fun j' k h ↦ f (.inl ⟨(j', k), h⟩)) j
  have hnet_mid (f k) : GeneralizedFlow.netFlow GN.net f (.inr (.inl k)) =
      (∑ j : M, a j k * extF f j k) - extG f k := by
    rw [GeneralizedFlow.netFlow_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [GN, productionNetwork, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, ↓reduceIte,
      Finset.sum_const_zero, add_zero, zero_add]
    congr 1
    · rw [sum_prod_subtype (fun p : M × K ↦ 0 < a p.1 p.2)
        (fun j k' h ↦ if k' = k then a j k' * f (.inl ⟨(j, k'), h⟩) else 0), Finset.sum_comm,
        Finset.sum_eq_single k _ (fun h ↦ absurd (Finset.mem_univ k) h)]
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [extF]
      · intro k' _ hk'; exact Finset.sum_eq_zero fun j _ ↦ by simp [hk']
    · exact sum_subtype_ite_eq (fun k' ↦ 0 < r k') (fun k' h ↦ f (.inr ⟨k', h⟩)) k
  have hnet_sink (f) : GeneralizedFlow.netFlow GN.net f GN.net.sink =
      ∑ k : K, r k * extG f k := by
    rw [GeneralizedFlow.netFlow_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [GN, productionNetwork, Sum.inr.injEq, reduceCtorEq, ↓reduceIte,
      Finset.sum_const_zero, zero_add, add_zero, sub_zero]
    rw [sum_subtype_eq (fun k ↦ 0 < r k) (fun k h ↦ r k * f (.inr ⟨k, h⟩))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : 0 < r k
    · simp [extG, h]
    · simp [extG, le_antisymm (not_lt.mp h) (hr k)]
  rw [GN.utility_eq_sSup, productionUtility]; congr 1; ext val; constructor
  · rintro ⟨f, hf, rfl⟩; rw [GN.isFeasible_iff] at hf; rcases hf with ⟨hcap, hsup, hmid⟩
    let inflow : K → ℝ := fun k ↦ ∑ j : M, a j k * extF f j k
    have hin_nn (k) : 0 ≤ inflow k := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (ha j k) (by by_cases h : 0 < a j k <;> simp [extF, h, (hcap _).1])
    have hg_nn (k) : 0 ≤ extG f k := by
      by_cases h : 0 < r k <;> simp [extG, h, (hcap _).1]
    have hg_le_d (k) : extG f k ≤ d k := by
      by_cases h : 0 < r k
      · simpa [extG, h, GN, productionNetwork] using (hcap (.inr ⟨k, h⟩)).2
      · simp [extG, h, hd k]
    have hg_le (k) : extG f k ≤ inflow k := sub_nonneg.mp <| by
      have hk := hmid (.inr (.inl k)) (by rintro ⟨j, hj⟩; exact Sum.inl_ne_inr hj)
        (by simp [GN, productionNetwork]); rwa [hnet_mid f k] at hk
    let theta : K → ℝ := fun k ↦ if 0 < inflow k then extG f k / inflow k else 0
    have hθ_mul (k) : theta k * inflow k = extG f k := by
      by_cases hk : 0 < inflow k
      · simp [theta, hk, div_mul_cancel₀ _ hk.ne']
      · have hin0 := le_antisymm (not_lt.mp hk) (hin_nn k)
        have hg0 := le_antisymm ((hg_le k).trans_eq hin0) (hg_nn k)
        simp [theta, hin0, hg0]
    have hθ_nn (k) : 0 ≤ theta k := by
      by_cases hk : 0 < inflow k
      · simp [theta, hk, div_nonneg (hg_nn k) hk.le]
      · simp [theta, hk]
    have hθ_le (k) : theta k ≤ 1 := by
      by_cases hk : 0 < inflow k
      · simp [theta, hk, (div_le_one hk).mpr (hg_le k)]
      · simp [theta, hk]
    let z : M → K → ℝ := fun j k ↦ theta k * extF f j k
    have hsum_z (k) : (∑ j, a j k * z j k) = theta k * inflow k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [z]; ring
    refine ⟨fun k ↦ ∑ j, a j k * z j k, z, fun j k ↦ ?_,
      fun k ↦ by rw [hsum_z, hθ_mul]; exact hg_le_d k, fun j ↦ ?_, fun _ ↦ rfl, ?_⟩
    · have he0 : 0 ≤ extF f j k := by by_cases h : 0 < a j k <;> simp [extF, h, (hcap _).1]
      have het : extF f j k ≤ t j k := by
        by_cases h : 0 < a j k
        · simpa [extF, h, GN, productionNetwork] using (hcap (.inl ⟨(j, k), h⟩)).2
        · simp [extF, h, ht j k]
      exact ⟨mul_nonneg (hθ_nn k) he0, (mul_le_of_le_one_left he0 (hθ_le k)).trans het⟩
    · have hj := hsup j; change -x j ≤ GeneralizedFlow.netFlow GN.net f (.inl j) at hj
      rw [hnet_in f j] at hj
      have hle : (∑ k, z j k) ≤ ∑ k, extF f j k := Finset.sum_le_sum fun k _ ↦ by
        have he0 : 0 ≤ extF f j k := by by_cases h : 0 < a j k <;> simp [extF, h, (hcap _).1]
        simpa [z] using mul_le_of_le_one_left he0 (hθ_le k)
      linarith
    · rw [hnet_sink f]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only; rw [hsum_z k, hθ_mul k]
  · rintro ⟨y, z, hz, hle_d, hle_x, hy_eq, rfl⟩
    let f : {p : M × K // 0 < a p.1 p.2} ⊕ {k : K // 0 < r k} → ℝ :=
      Sum.elim (fun e₁ ↦ z e₁.1.1 e₁.1.2) (fun e₂ ↦ ∑ j, a j e₂.1 * z j e₂.1)
    have hext_le (j k) : extF f j k ≤ z j k := by
      by_cases h : 0 < a j k <;> simp [extF, h, f, (hz j k).1]
    have hext_mul (j k) : a j k * extF f j k = a j k * z j k := by
      by_cases h : 0 < a j k
      · simp [extF, h, f]
      · simp [extF, le_antisymm (not_lt.mp h) (ha j k)]
    have hextG_le (k) : extG f k ≤ ∑ j, a j k * z j k := by
      by_cases h : 0 < r k
      · simp [extG, h, f]
      · simp [extG, h, Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j k) (hz j k).1]
    have hextG_mul (k) : r k * extG f k = r k * ∑ j, a j k * z j k := by
      by_cases h : 0 < r k
      · simp [extG, h, f]
      · simp [extG, le_antisymm (not_lt.mp h) (hr k)]
    refine ⟨f, (GN.isFeasible_iff x f).mpr ⟨fun e ↦ ?_, fun j ↦ ?_, fun v hvS hvt ↦ ?_⟩, ?_⟩
    · rcases e with ⟨⟨j, k⟩, _⟩ | ⟨k, _⟩
      · exact hz j k
      · exact ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j k) (hz j k).1, hle_d k⟩
    · change -x j ≤ GeneralizedFlow.netFlow GN.net f (.inl j); rw [hnet_in f j]
      linarith [(Finset.sum_le_sum fun k _ ↦ hext_le j k).trans (hle_x j)]
    · rcases v with j | k | ⟨⟩
      · exact False.elim (hvS (GN.supplyVertex_mem_supplySet j))
      · rw [hnet_mid f k]; simp_rw [hext_mul]; linarith [hextG_le k]
      · exact False.elim (hvt rfl)
    · rw [hnet_sink f]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hextG_mul k, hy_eq k]

/-- Production utility is a generalized network utility function when there exists `(j, k)`
with positive efficiency `a j k`, machine limit `t j k`, revenue `r k`, and product limit `d k`.
-/
theorem productionUtility_isGeneralizedNetworkUtility {M K : Type*} [Fintype M] [Fintype K]
    (a t : M → K → ℝ) (r d : K → ℝ)
    (ha : ∀ j k, 0 ≤ a j k) (ht : ∀ j k, 0 ≤ t j k) (hr : ∀ k, 0 ≤ r k) (hd : ∀ k, 0 ≤ d k)
    (hpos : ∃ j k, 0 < a j k ∧ 0 < t j k ∧ 0 < r k ∧ 0 < d k) :
    IsGeneralizedNetworkUtility (productionUtility a t r d) := by
  classical
  let GN := productionNetwork a t r d ht hd
  have hzero : GN.utility 0 = 0 := by
    have hnn := GN.utility_nonneg (zero_mem_nonnegOrthant M)
    rw [productionNetwork_utility_eq a t r d ha ht hr hd (zero_mem_nonnegOrthant M),
      productionUtility] at hnn ⊢
    refine le_antisymm (csSup_le ⟨0, 0, 0, fun j k ↦ ⟨le_rfl, ht j k⟩, fun k ↦ by simp [hd k],
      fun _ ↦ by simp, fun _ ↦ by simp, by simp⟩ ?_) hnn
    rintro _ ⟨y, z, hz, _, hx0, hy, rfl⟩
    refine Finset.sum_nonpos fun k _ ↦ ?_
    have hy0 : y k = 0 := by
      rw [hy k]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hzjk : z j k = 0 := le_antisymm
        ((Finset.single_le_sum (fun k' _ ↦ (hz j k').1) (Finset.mem_univ k)).trans (hx0 j))
        (hz j k).1
      simp [hzjk]
    simp [hy0]
  obtain ⟨j₀, k₀, ha₀, ht₀, hr₀, hd₀⟩ := hpos
  let zAmt : ℝ := min (t j₀ k₀) (d k₀ / a j₀ k₀)
  have hzAmt_pos : 0 < zAmt := lt_min ht₀ (div_pos hd₀ ha₀)
  let x₀ : M → ℝ := fun j ↦ if j = j₀ then zAmt else 0
  have hx₀ : x₀ ∈ nonnegOrthant M := fun j ↦ by
    by_cases hj : j = j₀ <;> simp [x₀, hj, hzAmt_pos.le]
  let z₀ : M → K → ℝ := fun j k ↦ if j = j₀ then (if k = k₀ then zAmt else 0) else 0
  have hpos_val : 0 < GN.utility x₀ := by
    rw [productionNetwork_utility_eq a t r d ha ht hr hd hx₀, productionUtility]
    have hsum_k (k : K) : (∑ j : M, a j k * z₀ j k) =
        if k = k₀ then a j₀ k₀ * zAmt else 0 := by
      by_cases hk : k = k₀ <;> simp [z₀, hk]
    have hrev_pos : 0 < r k₀ * (a j₀ k₀ * zAmt) := mul_pos hr₀ (mul_pos ha₀ hzAmt_pos)
    refine lt_of_lt_of_le hrev_pos (le_csSup ⟨∑ k, r k * d k, by
      rintro _ ⟨y, z, _, hd_le, _, hy, rfl⟩
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ((hy k).symm ▸ hd_le k) (hr k)⟩
      ⟨fun k ↦ ∑ j, a j k * z₀ j k, z₀, fun j k ↦ ?_, fun k ↦ ?_, fun j ↦ ?_,
        fun _ ↦ rfl, by simp [hsum_k]⟩)
    · dsimp only [z₀]; split_ifs with hj hk
      · subst hj hk; exact ⟨hzAmt_pos.le, min_le_left _ _⟩
      · exact ⟨le_rfl, ht _ _⟩
      · exact ⟨le_rfl, ht _ _⟩
    · rw [hsum_k k]; by_cases hk : k = k₀
      · simp only [hk, ↓reduceIte]
        calc a j₀ k₀ * zAmt ≤ a j₀ k₀ * (d k₀ / a j₀ k₀) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) ha₀.le
          _ = d k₀ := mul_div_cancel₀ _ ha₀.ne'
      · simp only [hk, ↓reduceIte]; exact hd k
    · by_cases hj : j = j₀ <;> simp [x₀, z₀, hj]
  exact (GN.isGeneralizedNetworkUtility hzero ⟨x₀, hx₀, hpos_val⟩).of_eq_on
    fun x hx ↦ (productionNetwork_utility_eq a t r d ha ht hr hd hx).symm
end Embeddings

end Papers.arxiv_2402_09994
