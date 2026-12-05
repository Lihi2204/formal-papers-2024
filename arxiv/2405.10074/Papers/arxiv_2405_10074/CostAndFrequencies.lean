module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Schmidt, Anita Schöbel, "Planning and
   Optimizing Transit Lines", arXiv:2405.10074, https://arxiv.org/abs/2405.10074v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Cast.Basic
public import Papers.arxiv_2405_10074.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Cost, Frequencies, and Indicators (`arXiv:2405.10074`, Sections 2.2–2.5)

This module formalizes Sections 2.2, 2.3, 2.4, and 2.5 of Schmidt and Schöbel, *Planning and
Optimizing Transit Lines* (`arXiv:2405.10074`):

- **Basic line planning cost model (Section 2.2)**:
  - Cumulative link frequencies `linkFrequency` and upper/lower feasibility constraints
    `IsFrequencyFeasible`.
  - Link traffic load `trafficLoad` from shortest-path passenger routing and equivalence between
    summing over active OD pairs and summing over all station pairs.
  - Minimum vehicle lower bound `minVehicleLowerBound` and exact equivalence
    `linkCapacity_ge_trafficLoad_iff_minVehicleLowerBound` (`d ≤ f_a * C ↔ ⌈d / C⌉ ≤ f_a`).
  - Line concept cost `lineConceptCost`, cost-optimal line concepts `IsCostOptimal`,
    feasibility-implied bound consistency `isFrequencyFeasible_imp_bounds_le`, and reduction to
    binary line selection when link upper bounds are at most `1`
    (`lineSelection_le_one_of_upper_le_one`).
- **Shortest walks and line pool generation (Section 2.3)**:
  - Directed walk length `walkLength`, shortest-walk predicate `IsShortestWalk`, vertex-simplicity
    of shortest walks under strictly positive link weights (`isShortestWalk_isPath`), and
    detour-bounded line pools (`IsDetourBoundedPool`).
- **Modeling frequencies (Section 2.4)**:
  - System frequencies `IsSystemFrequency` and divisibility of cumulative link frequencies
    (`systemFrequency_dvd_linkFrequency`).
  - Binary frequency choice indicators `IsBinaryFrequencyConfig`, induced frequency vectors
    `freqFromBinaryConfig`, and exact characterization `exists_isBinaryFrequencyConfig_iff`.
  - Regular timetable headways `regularHeadway`, period identity `regularHeadway_mul_eq`,
    integer headway divisibility `regularHeadway_eq_nat_of_dvd`, feasible configuration set
    `frequencyConfigurations`, regular timetable synchronization theorem
    `regularSchedule_sync_iff`, and `T = 60` concrete synchronization witnesses comparing
    `(f₁ = 2, f₂ = 4)` against `(f₁ = 2, f₂ = 3)`.
- **Performance indicators (Section 2.5)**:
  - Fixed and variable line concept costs `fixedAndVariableCost`.
  - Arc-additive line costs `arcAdditiveCost` and the double-counting identity
    `sum_arcAdditiveCost_mul_eq` for simple line pools.
  - Line-pure fleet size estimation `estimatedFleetSize`, passenger travel time decomposition
    `passengerTravelTime`, direct-traveler coverage `directTravelerCoverage`
    (`directTravelerCoverage_le_totalDemand`), revenue `lineConceptRevenue`, profit
    `lineConceptProfit`, and passenger comfort feasibility `IsComfortFeasible`.
- **Intended-domain non-vacuity verification**: concrete feasibility, cost optimality, system
  frequency, binary configuration, fleet size, and double-counting witnesses on `corridorLinePool`.

## Main declarations

- `Papers.arxiv_2405_10074.linkFrequency`,
  `Papers.arxiv_2405_10074.IsFrequencyFeasible`,
  `Papers.arxiv_2405_10074.trafficLoad`,
  `Papers.arxiv_2405_10074.minVehicleLowerBound`,
  `Papers.arxiv_2405_10074.linkCapacity_ge_trafficLoad_iff_minVehicleLowerBound`,
  `Papers.arxiv_2405_10074.lineConceptCost`,
  `Papers.arxiv_2405_10074.IsCostOptimal`,
  `Papers.arxiv_2405_10074.isFrequencyFeasible_imp_bounds_le`,
  `Papers.arxiv_2405_10074.lineSelection_le_one_of_upper_le_one`
- `Papers.arxiv_2405_10074.walkLength`,
  `Papers.arxiv_2405_10074.IsShortestWalk`,
  `Papers.arxiv_2405_10074.isShortestWalk_isPath`,
  `Papers.arxiv_2405_10074.IsDetourBoundedPool`
- `Papers.arxiv_2405_10074.IsSystemFrequency`,
  `Papers.arxiv_2405_10074.systemFrequency_dvd_linkFrequency`,
  `Papers.arxiv_2405_10074.IsBinaryFrequencyConfig`,
  `Papers.arxiv_2405_10074.freqFromBinaryConfig`,
  `Papers.arxiv_2405_10074.exists_isBinaryFrequencyConfig_iff`,
  `Papers.arxiv_2405_10074.regularHeadway`,
  `Papers.arxiv_2405_10074.regularHeadway_mul_eq`,
  `Papers.arxiv_2405_10074.regularHeadway_eq_nat_of_dvd`,
  `Papers.arxiv_2405_10074.frequencyConfigurations`,
  `Papers.arxiv_2405_10074.regularSchedule_sync_iff`
- `Papers.arxiv_2405_10074.fixedAndVariableCost`,
  `Papers.arxiv_2405_10074.arcAdditiveCost`,
  `Papers.arxiv_2405_10074.sum_arcAdditiveCost_mul_eq`,
  `Papers.arxiv_2405_10074.estimatedFleetSize`,
  `Papers.arxiv_2405_10074.passengerTravelTime`,
  `Papers.arxiv_2405_10074.directTravelerCoverage`,
  `Papers.arxiv_2405_10074.directTravelerCoverage_le_totalDemand`,
  `Papers.arxiv_2405_10074.lineConceptRevenue`,
  `Papers.arxiv_2405_10074.lineConceptProfit`,
  `Papers.arxiv_2405_10074.IsComfortFeasible`

## Source correspondence

- `transit.tex`:
  - Section 2.2 (`\label{sec-costmodel}`, eqs `constraint-costmodel`, `var-costmodel`,
    `trafficload`, `costmodel`)
  - Section 2.3
  - Section 2.4
  - Section 2.5

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_10074

open Finset

universe u v w

/-! ### Section 2.2: A basic line planning model -/

section CostModel

variable {V : Type u} {Arc : V → V → Type v} {L : Type w}

/-- Cumulative frequency `∑_{l ∈ L^Pool : l ∋ a} f_l` of all transit lines traversing link `a`. -/
noncomputable def linkFrequency [Fintype L] (pool : LinePool V Arc L) (f : L → ℕ)
    (a : PTNArc Arc) : ℕ :=
  ∑ l ∈ pool.arcLines a, f l

theorem linkFrequency_def [Fintype L] (pool : LinePool V Arc L) (f : L → ℕ)
    (a : PTNArc Arc) :
    linkFrequency pool f a = ∑ l ∈ pool.arcLines a, f l :=
  rfl

/-- Equivalent expression for `linkFrequency` as a sum over all candidate lines in the pool. -/
theorem linkFrequency_eq_sum_ite [Fintype L] (pool : LinePool V Arc L) (f : L → ℕ)
    (a : PTNArc Arc) :
    linkFrequency pool f a =
      ∑ l : L, by classical exact if (pool.line l).ContainsArc a then f l else 0 := by
  classical
  rw [linkFrequency_def, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext l
  simp [LinePool.mem_arcLines_iff]

/-- Every individual line traversing link `a` contributes at most the cumulative link frequency. -/
theorem single_le_linkFrequency [Fintype L] (pool : LinePool V Arc L) (f : L → ℕ)
    (a : PTNArc Arc) {l : L} (hl : (pool.line l).ContainsArc a) :
    f l ≤ linkFrequency pool f a := by
  rw [linkFrequency_def]
  exact Finset.single_le_sum (fun l' _ ↦ Nat.zero_le (f l'))
    ((pool.mem_arcLines_iff a l).mpr hl)

@[simp]
theorem linkFrequency_zero [Fintype L] (pool : LinePool V Arc L) (a : PTNArc Arc) :
    linkFrequency pool 0 a = 0 := by
  simp [linkFrequency]

/-- Basic frequency feasibility constraints `L_a ≤ ∑_{l : l ∋ a} f_l ≤ U_a` across all links `a`. -/
def IsFrequencyFeasible [Fintype L] (pool : LinePool V Arc L)
    (lo hi : PTNArc Arc → ℕ) (f : L → ℕ) : Prop :=
  ∀ a, lo a ≤ linkFrequency pool f a ∧ linkFrequency pool f a ≤ hi a

theorem isFrequencyFeasible_def [Fintype L] (pool : LinePool V Arc L)
    (lo hi : PTNArc Arc → ℕ) (f : L → ℕ) :
    IsFrequencyFeasible pool lo hi f ↔
      ∀ a, lo a ≤ linkFrequency pool f a ∧ linkFrequency pool f a ≤ hi a :=
  Iff.rfl

/-- Feasibility of any frequency assignment implies `L_a ≤ U_a` on every link `a`. -/
theorem isFrequencyFeasible_imp_bounds_le [Fintype L] {pool : LinePool V Arc L}
    {lo hi : PTNArc Arc → ℕ} {f : L → ℕ} (h : IsFrequencyFeasible pool lo hi f) :
    ∀ a, lo a ≤ hi a :=
  fun a ↦ le_trans (h a).1 (h a).2

/-- When every link upper bound satisfies `U_a ≤ 1` and every candidate line traverses at least one
link, any feasible frequency vector satisfies `f_l ≤ 1`, reducing frequency setting to binary line
selection. -/
theorem lineSelection_le_one_of_upper_le_one [Fintype L] {pool : LinePool V Arc L}
    {lo hi : PTNArc Arc → ℕ} {f : L → ℕ}
    (hhi : ∀ a, hi a ≤ 1)
    (hne : ∀ l, ∃ a, (pool.line l).ContainsArc a)
    (hfeas : IsFrequencyFeasible pool lo hi f) :
    ∀ l, f l ≤ 1 := by
  intro l
  rcases hne l with ⟨a, ha⟩
  exact le_trans (single_le_linkFrequency pool f a ha)
    (le_trans (hfeas a).2 (hhi a))

/-- When `f_l ≤ 1`, the frequency `f_l` coincides with the binary selection indicator `y_l` of
the induced active line plan. -/
theorem lineSelection_eq_lineIndicator_of_upper_le_one [Fintype L] {pool : LinePool V Arc L}
    {lo hi : PTNArc Arc → ℕ} {f : L → ℕ}
    (hhi : ∀ a, hi a ≤ 1)
    (hne : ∀ l, ∃ a, (pool.line l).ContainsArc a)
    (hfeas : IsFrequencyFeasible pool lo hi f) :
    ∀ l, f l = lineIndicator (activeLinePlan f) l := by
  intro l
  have hle : f l ≤ 1 := lineSelection_le_one_of_upper_le_one hhi hne hfeas l
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hz | ho
  · have hnot : l ∉ activeLinePlan f := by simp [hz]
    rw [hz, lineIndicator_of_notMem hnot]
  · have hmem : l ∈ activeLinePlan f := by simp [ho]
    rw [ho, lineIndicator_of_mem hmem]

/-- Traffic load `d_a := ∑_{(s, t) ∈ OD : a ∈ P_{s, t}} OD_{s, t}` on link `a` induced by routing
each active OD pair `(s, t)` along `route s t`. -/
noncomputable def trafficLoad [Fintype V] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)]
    (od : ODMatrix V ℕ) (route : ∀ s t, TauCeti.ArrowWalk Arc s t) (a : PTNArc Arc) : ℕ :=
  ∑ p ∈ od.activePairs, if a ∈ (route p.1 p.2).arrows then od.demand p.1 p.2 else 0

theorem trafficLoad_def [Fintype V] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)]
    (od : ODMatrix V ℕ) (route : ∀ s t, TauCeti.ArrowWalk Arc s t) (a : PTNArc Arc) :
    trafficLoad od route a =
      ∑ p ∈ od.activePairs, if a ∈ (route p.1 p.2).arrows then od.demand p.1 p.2 else 0 :=
  rfl

/-- Traffic load summed over active OD pairs coincides with the sum over all station pairs
`(s, t) ∈ V × V`. -/
theorem trafficLoad_eq_sum_univ [Fintype V] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)]
    (od : ODMatrix V ℕ) (route : ∀ s t, TauCeti.ArrowWalk Arc s t) (a : PTNArc Arc) :
    trafficLoad od route a =
      ∑ p : V × V, if a ∈ (route p.1 p.2).arrows then od.demand p.1 p.2 else 0 := by
  rw [trafficLoad_def]
  refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
  rw [← Prod.eta p, ODMatrix.mem_activePairs_iff, not_lt, Nat.le_zero] at hp
  simp [hp]

/-- Equivalent representation of `trafficLoad` as a filtered sum over `(s, t)` with
`a ∈ (route s t).arrows`. -/
theorem trafficLoad_eq_sum_filter [Fintype V] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)]
    (od : ODMatrix V ℕ) (route : ∀ s t, TauCeti.ArrowWalk Arc s t) (a : PTNArc Arc) :
    trafficLoad od route a =
      ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ a ∈ (route p.1 p.2).arrows),
        od.demand p.1 p.2 := by
  rw [trafficLoad_eq_sum_univ, Finset.sum_filter]

/-- Minimum vehicle frequency lower bound `L_a := ⌈d_a / C⌉` needed to accommodate traffic load
`d` with vehicle capacity `C`. -/
noncomputable def minVehicleLowerBound (C d : ℕ) : ℕ :=
  Nat.ceil ((d : ℝ) / C)

theorem minVehicleLowerBound_def (C d : ℕ) :
    minVehicleLowerBound C d = Nat.ceil ((d : ℝ) / C) :=
  rfl

/-- General ceiling-multiplication equivalence: for positive `C : ℕ`, `d ≤ k * C ↔ ⌈d / C⌉ ≤ k`. -/
theorem le_mul_iff_minVehicleLowerBound_le {C : ℕ} (hC : 0 < C) (d k : ℕ) :
    d ≤ k * C ↔ minVehicleLowerBound C d ≤ k := by
  rw [minVehicleLowerBound_def, Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.mpr hC)]
  exact_mod_cast Iff.rfl

/-- Exact capacity equivalence: for positive vehicle capacity `C > 0`, link capacity
`linkFrequency pool f a * C` meets traffic load `d` if and only if
`minVehicleLowerBound C d ≤ linkFrequency pool f a`. -/
theorem linkCapacity_ge_trafficLoad_iff_minVehicleLowerBound [Fintype L]
    (pool : LinePool V Arc L) (f : L → ℕ) (a : PTNArc Arc)
    {C : ℕ} (hC : 0 < C) (d : ℕ) :
    d ≤ linkFrequency pool f a * C ↔ minVehicleLowerBound C d ≤ linkFrequency pool f a :=
  le_mul_iff_minVehicleLowerBound_le hC d (linkFrequency pool f a)

/-- Total variable operating cost `cost((L^Pool, f)) := ∑_{l ∈ L^Pool} c_l * f_l` of a line
concept. -/
def lineConceptCost [Fintype L] (c : L → ℝ) (f : L → ℕ) : ℝ :=
  ∑ l, c l * (f l : ℝ)

theorem lineConceptCost_def [Fintype L] (c : L → ℝ) (f : L → ℕ) :
    lineConceptCost c f = ∑ l, c l * (f l : ℝ) :=
  rfl

@[simp]
theorem lineConceptCost_zero [Fintype L] (c : L → ℝ) :
    lineConceptCost c 0 = 0 := by
  simp [lineConceptCost]

theorem lineConceptCost_nonneg [Fintype L] {c : L → ℝ} (hc : ∀ l, 0 ≤ c l) (f : L → ℕ) :
    0 ≤ lineConceptCost c f := by
  refine Finset.sum_nonneg fun l _ ↦ mul_nonneg (hc l) (Nat.cast_nonneg _)

/-- A frequency assignment `f` is cost-optimal for `(pool, lo, hi, c)` when it is frequency-feasible
and minimizes `lineConceptCost c` over all frequency-feasible assignments. -/
def IsCostOptimal [Fintype L] (pool : LinePool V Arc L)
    (lo hi : PTNArc Arc → ℕ) (c : L → ℝ) (f : L → ℕ) : Prop :=
  IsFrequencyFeasible pool lo hi f ∧
    ∀ g, IsFrequencyFeasible pool lo hi g → lineConceptCost c f ≤ lineConceptCost c g

theorem isCostOptimal_def [Fintype L] (pool : LinePool V Arc L)
    (lo hi : PTNArc Arc → ℕ) (c : L → ℝ) (f : L → ℕ) :
    IsCostOptimal pool lo hi c f ↔
      IsFrequencyFeasible pool lo hi f ∧
        ∀ g, IsFrequencyFeasible pool lo hi g → lineConceptCost c f ≤ lineConceptCost c g :=
  Iff.rfl

end CostModel

/-! ### Section 2.4: Modeling frequencies -/

section FrequencyModeling

variable {V : Type u} {Arc : V → V → Type v} {L : Type w}

/-- System frequency condition: every line frequency `f_l` is a nonnegative integer multiple
`step * α_l` of a common base step `step`. -/
def IsSystemFrequency (step : ℕ) (f : L → ℕ) : Prop :=
  ∀ l, ∃ α : ℕ, f l = step * α

theorem isSystemFrequency_def (step : ℕ) (f : L → ℕ) :
    IsSystemFrequency step f ↔ ∀ l, ∃ α : ℕ, f l = step * α :=
  Iff.rfl

theorem isSystemFrequency_iff_dvd (step : ℕ) (f : L → ℕ) :
    IsSystemFrequency step f ↔ ∀ l, step ∣ f l :=
  Iff.rfl

private theorem dvd_finset_sum_nat {ι : Type*} (s : Finset ι) (g : ι → ℕ) (d : ℕ)
    (h : ∀ x ∈ s, d ∣ g x) : d ∣ ∑ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.sum_insert hx]
      exact dvd_add (h x (Finset.mem_insert_self x s))
        (ih fun y hy ↦ h y (Finset.mem_insert_of_mem hy))

/-- If every line frequency is a multiple of `step`, then every cumulative link frequency is
divisible by `step`. -/
theorem systemFrequency_dvd_linkFrequency [Fintype L] (pool : LinePool V Arc L)
    {step : ℕ} {f : L → ℕ} (hf : IsSystemFrequency step f) (a : PTNArc Arc) :
    step ∣ linkFrequency pool f a := by
  rw [linkFrequency_def]
  exact dvd_finset_sum_nat (pool.arcLines a) f step fun l _ ↦ hf l

/-- Binary frequency choice configuration `z_l^φ ∈ {0, 1}` with at most one active frequency
`∑_{φ ∈ Φ} z_l^φ ≤ 1` per line `l`. -/
def IsBinaryFrequencyConfig (Φ : Finset ℕ) (z : L → ℕ → ℕ) : Prop :=
  ∀ l, (∀ φ ∈ Φ, z l φ = 0 ∨ z l φ = 1) ∧ ∑ φ ∈ Φ, z l φ ≤ 1

theorem isBinaryFrequencyConfig_def (Φ : Finset ℕ) (z : L → ℕ → ℕ) :
    IsBinaryFrequencyConfig Φ z ↔
      ∀ l, (∀ φ ∈ Φ, z l φ = 0 ∨ z l φ = 1) ∧ ∑ φ ∈ Φ, z l φ ≤ 1 :=
  Iff.rfl

/-- Frequency vector `f_l := ∑_{φ ∈ Φ} φ * z_l^φ` induced by a binary frequency configuration
`z`. -/
def freqFromBinaryConfig (Φ : Finset ℕ) (z : L → ℕ → ℕ) (l : L) : ℕ :=
  ∑ φ ∈ Φ, φ * z l φ

@[simp]
theorem freqFromBinaryConfig_apply (Φ : Finset ℕ) (z : L → ℕ → ℕ) (l : L) :
    freqFromBinaryConfig Φ z l = ∑ φ ∈ Φ, φ * z l φ :=
  rfl

private theorem sum_ite_one_le_one (Φ : Finset ℕ) (a : ℕ) :
    (∑ φ ∈ Φ, if a = φ then 1 else 0) ≤ 1 := by
  induction Φ using Finset.induction_on with
  | empty => simp
  | @insert φ s hφ ih =>
      rw [Finset.sum_insert hφ]
      split_ifs with h
      · subst h
        have hzero : (∑ ψ ∈ s, if a = ψ then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun ψ hψ ↦ ?_
          have hne : a ≠ ψ := fun heq ↦ hφ (heq ▸ hψ)
          simp [hne]
        omega
      · omega

/-- Exact characterization of frequencies representable via binary frequency choice variables over
an allowed frequency set `Φ`: `f` arises from a valid binary configuration iff every `f_l` lies in
`Φ ∪ {0}`. -/
theorem exists_isBinaryFrequencyConfig_iff (Φ : Finset ℕ) (f : L → ℕ) :
    (∃ z, IsBinaryFrequencyConfig Φ z ∧ f = freqFromBinaryConfig Φ z) ↔
      ∀ l, f l ∈ Φ ∨ f l = 0 := by
  constructor
  · rintro ⟨z, hz, rfl⟩ l
    rcases hz l with ⟨hbin, hsum⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsum with h0 | h1
    · right
      have hall0 : ∀ φ ∈ Φ, z l φ = 0 :=
        fun φ hφ ↦ (Finset.sum_eq_zero_iff.mp h0) φ hφ
      rw [freqFromBinaryConfig_apply]
      exact Finset.sum_eq_zero fun φ hφ ↦ by simp [hall0 φ hφ]
    · left
      have hne0 : ¬ ∀ φ ∈ Φ, z l φ = 0 := by
        intro hall0
        have hzero : ∑ φ ∈ Φ, z l φ = 0 :=
          Finset.sum_eq_zero fun φ hφ ↦ hall0 φ hφ
        omega
      push Not at hne0
      rcases hne0 with ⟨φ₀, hφ₀, hzne⟩
      have hz1 : z l φ₀ = 1 := (hbin φ₀ hφ₀).resolve_left hzne
      have herase : ∑ φ ∈ Φ.erase φ₀, z l φ = 0 := by
        have hsplit := Finset.add_sum_erase Φ (fun φ ↦ z l φ) hφ₀
        omega
      have hall0 : ∀ φ ∈ Φ.erase φ₀, z l φ = 0 :=
        fun φ hφ ↦ (Finset.sum_eq_zero_iff.mp herase) φ hφ
      have hval : freqFromBinaryConfig Φ z l = φ₀ := by
        rw [freqFromBinaryConfig_apply, ← Finset.add_sum_erase Φ (fun φ ↦ φ * z l φ) hφ₀]
        have hrest : ∑ φ ∈ Φ.erase φ₀, φ * z l φ = 0 :=
          Finset.sum_eq_zero fun φ hφ ↦ by simp [hall0 φ hφ]
        rw [hz1, mul_one, hrest, add_zero]
      rwa [hval]
  · intro hf
    refine ⟨fun l φ ↦ if f l = φ then 1 else 0, ?_, ?_⟩
    · intro l
      refine ⟨fun φ _ ↦ ?_, sum_ite_one_le_one Φ (f l)⟩
      dsimp only
      split_ifs <;> simp
    · funext l
      rw [freqFromBinaryConfig_apply]
      rcases hf l with hmem | hzero
      · symm
        calc
          (∑ φ ∈ Φ, φ * if f l = φ then 1 else 0)
              = ∑ φ ∈ Φ, if f l = φ then φ else 0 := by
                  refine Finset.sum_congr rfl fun φ _ ↦ ?_
                  split_ifs <;> simp
          _ = f l := by
                  rw [← Finset.sum_filter]
                  have hfilt : Φ.filter (fun φ ↦ f l = φ) = {f l} := by
                    ext φ
                    simp only [Finset.mem_filter, Finset.mem_singleton]
                    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨h ▸ hmem, h.symm⟩⟩
                  rw [hfilt, Finset.sum_singleton]
      · symm
        rw [hzero]
        refine Finset.sum_eq_zero fun φ _ ↦ ?_
        split_ifs with heq
        · simp [← heq]
        · simp

/-- Regular timetable headway `h_l := T / f_l` between consecutive departures of a line with
frequency `f_l` in a planning period of duration `T`. -/
noncomputable def regularHeadway (T : ℝ) (f : ℕ) : ℝ :=
  T / (f : ℝ)

theorem regularHeadway_def (T : ℝ) (f : ℕ) :
    regularHeadway T f = T / (f : ℝ) :=
  rfl

/-- Multiplying the regular headway `T / f` by the nonzero frequency `f` recovers the period `T`. -/
theorem regularHeadway_mul_eq (T : ℝ) {f : ℕ} (hf : f ≠ 0) :
    regularHeadway T f * f = T :=
  div_mul_cancel₀ T (Nat.cast_ne_zero.mpr hf)

/-- Regular timetable synchronization theorem: for positive period `T > 0` and positive
frequencies `f₁, f₂ > 0`, the `k`-th departure of line 1 coincides with the `m`-th departure of
line 2 (`k * (T / f₁) = m * (T / f₂)`) if and only if `k * f₂ = m * f₁`. -/
theorem regularSchedule_sync_iff {T : ℝ} (hT : 0 < T) {f₁ f₂ : ℕ}
    (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (k m : ℕ) :
    (k : ℝ) * regularHeadway T f₁ = (m : ℝ) * regularHeadway T f₂ ↔ k * f₂ = m * f₁ := by
  rw [regularHeadway_def, regularHeadway_def]
  have h1 : (k : ℝ) * (T / (f₁ : ℝ)) = T * ((k : ℝ) / (f₁ : ℝ)) := by ring
  have h2 : (m : ℝ) * (T / (f₂ : ℝ)) = T * ((m : ℝ) / (f₂ : ℝ)) := by ring
  rw [h1, h2]
  have hT_ne : T ≠ 0 := hT.ne'
  have hf₁_ne : (f₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hf₁.ne'
  have hf₂_ne : (f₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hf₂.ne'
  constructor
  · intro h
    have hdiv : (k : ℝ) / (f₁ : ℝ) = (m : ℝ) / (f₂ : ℝ) := mul_left_cancel₀ hT_ne h
    rw [div_eq_div_iff hf₁_ne hf₂_ne] at hdiv
    exact_mod_cast hdiv
  · intro h
    have hmul : (k : ℝ) * (f₂ : ℝ) = (m : ℝ) * (f₁ : ℝ) := by exact_mod_cast h
    rw [← div_eq_div_iff hf₁_ne hf₂_ne] at hmul
    rw [hmul]

/-- Concrete `T = 60` synchronization witness for `(f₁ = 2, f₂ = 4)`: departures coincide twice
inside one period, at `(k, m) = (0, 0)` (minute `0`) and `(k, m) = (1, 2)` (minute `30`). -/
theorem regularSchedule_sync_two_four :
    (0 : ℝ) * regularHeadway 60 2 = (0 : ℝ) * regularHeadway 60 4 ∧
      (1 : ℝ) * regularHeadway 60 2 = (2 : ℝ) * regularHeadway 60 4 ∧
      ∀ k : ℕ, k < 2 → ∀ m : ℕ, m < 4 →
        ((k : ℝ) * regularHeadway 60 2 = (m : ℝ) * regularHeadway 60 4 ↔
          (k = 0 ∧ m = 0) ∨ (k = 1 ∧ m = 2)) := by
  refine ⟨by norm_num [regularHeadway], by norm_num [regularHeadway], fun k hk m hm ↦ ?_⟩
  rw [regularSchedule_sync_iff (by norm_num) (by norm_num) (by norm_num) k m]
  omega

/-- Concrete `T = 60` synchronization witness for `(f₁ = 2, f₂ = 3)`: `(0, 0)` is the unique
coincidence inside `[0, 60)`. -/
theorem regularSchedule_sync_two_three_unique :
    ∀ k : ℕ, k < 2 → ∀ m : ℕ, m < 3 →
      ((k : ℝ) * regularHeadway 60 2 = (m : ℝ) * regularHeadway 60 3 ↔ k = 0 ∧ m = 0) := by
  intro k hk m hm
  rw [regularSchedule_sync_iff (by norm_num) (by norm_num) (by norm_num) k m]
  omega

/-- Concrete `T = 60` separation witness for `(f₁ = 2, f₂ = 3)`: for all interior departures
`0 < k < 2` and `0 < m < 3`, the separation is `10 = 60 / Nat.lcm 2 3` minutes. -/
theorem regularSchedule_sync_two_three_separation :
    (∀ k : ℕ, 0 < k → k < 2 → ∀ m : ℕ, 0 < m → m < 3 →
      |(k : ℝ) * regularHeadway 60 2 - (m : ℝ) * regularHeadway 60 3| =
        ((60 / Nat.lcm 2 3 : ℕ) : ℝ)) ∧
      60 / Nat.lcm 2 3 = 10 := by
  have hlcm : Nat.lcm 2 3 = 6 := rfl
  refine ⟨fun k hk1 hk2 m hm1 hm2 ↦ ?_, by rw [hlcm]⟩
  have hk_eq : k = 1 := by omega
  rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl <;>
    simp [hk_eq, hlcm, regularHeadway] <;> norm_num

end FrequencyModeling

/-! ### Section 2.5: Performance indicators -/

section PerformanceIndicators

variable {V : Type u} {Arc : V → V → Type v} {L : Type w}

/-- Combined fixed and variable line concept cost
`∑_{l ∈ L^Pool} (cost^v_l * y_l + c_l * f_l)` where `y_l` indicates `f_l > 0`. -/
noncomputable def fixedAndVariableCost [Fintype L]
    (cFix cVar : L → ℝ) (f : L → ℕ) : ℝ :=
  ∑ l, (cFix l * (lineIndicator (activeLinePlan f) l : ℝ) + cVar l * (f l : ℝ))

theorem fixedAndVariableCost_def [Fintype L] (cFix cVar : L → ℝ) (f : L → ℕ) :
    fixedAndVariableCost cFix cVar f =
      ∑ l, (cFix l * (lineIndicator (activeLinePlan f) l : ℝ) + cVar l * (f l : ℝ)) :=
  rfl

/-- Decomposition of `fixedAndVariableCost` into total fixed setup cost plus variable operating
cost `lineConceptCost cVar f`. -/
theorem fixedAndVariableCost_eq_add [Fintype L] (cFix cVar : L → ℝ) (f : L → ℕ) :
    fixedAndVariableCost cFix cVar f =
      (∑ l, cFix l * (lineIndicator (activeLinePlan f) l : ℝ)) + lineConceptCost cVar f := by
  rw [fixedAndVariableCost_def, Finset.sum_add_distrib, lineConceptCost_def]

/-- Equivalent representation of `fixedAndVariableCost` summing fixed costs over
`activeLinePlan f`. -/
theorem fixedAndVariableCost_eq_sum_activeLinePlan [Fintype L]
    (cFix cVar : L → ℝ) (f : L → ℕ) :
    fixedAndVariableCost cFix cVar f =
      (∑ l ∈ activeLinePlan f, cFix l) + lineConceptCost cVar f := by
  classical
  rw [fixedAndVariableCost_eq_add]
  congr 1
  have hcongr : ∑ l ∈ Finset.univ.filter (fun l ↦ l ∈ activeLinePlan f),
      cFix l * (lineIndicator (activeLinePlan f) l : ℝ) =
      ∑ l ∈ Finset.univ.filter (fun l ↦ l ∈ activeLinePlan f), cFix l := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_filter] at hl
    simp [lineIndicator_of_mem hl.2]
  have hzero : ∑ l ∈ Finset.univ.filter (fun l ↦ ¬ l ∈ activeLinePlan f),
      cFix l * (lineIndicator (activeLinePlan f) l : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [Finset.mem_filter] at hl
    simp [lineIndicator_of_notMem hl.2]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l ↦ l ∈ activeLinePlan f),
    hcongr, hzero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext l
  simp

/-- Arc-additive line cost `c_l := ∑_{a ∈ l} cost_a` summing link costs along the traversed arcs
of transit line `l`. -/
def arcAdditiveCost (arcCost : PTNArc Arc → ℝ) (l : TransitLine Arc) : ℝ :=
  (l.walk.arrows.map arcCost).sum

theorem arcAdditiveCost_def (arcCost : PTNArc Arc → ℝ) (l : TransitLine Arc) :
    arcAdditiveCost arcCost l = (l.walk.arrows.map arcCost).sum :=
  rfl

/-- Physical length/travel time of a transit line in a PTN is an instance of `arcAdditiveCost`. -/
theorem TransitLine.length_eq_arcAdditiveCost (ptn : PublicTransportNetwork V Arc)
    (l : TransitLine Arc) :
    l.length ptn = arcAdditiveCost (fun a ↦ ptn.linkWeight a.2.2) l :=
  rfl

private theorem list_sum_map_eq_sum_ite {α : Type*} [Fintype α] [DecidableEq α]
    (g : α → ℝ) : ∀ (xs : List α), xs.Nodup →
      (xs.map g).sum = ∑ a : α, if a ∈ xs then g a else 0
  | [], _ => by simp
  | x :: xs, hnodup => by
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hx_notMem, hxs_nodup⟩
      rw [List.map_cons, List.sum_cons, list_sum_map_eq_sum_ite g xs hxs_nodup]
      have hsplit : (∑ a : α, if a ∈ x :: xs then g a else 0) =
          (∑ a : α, if a = x then g a else 0) + ∑ a : α, if a ∈ xs then g a else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases hax : a = x
        · subst hax
          simp [hx_notMem]
        · by_cases haxs : a ∈ xs <;> simp [hax, haxs]
      rw [hsplit, Finset.sum_ite_eq' Finset.univ x g]
      simp

/-- Double-counting identity for arc-additive line costs on simple line pools: summing line costs
weighted by line frequencies equals summing arc costs weighted by cumulative link frequencies. -/
theorem sum_arcAdditiveCost_mul_eq [Fintype L] [Fintype (PTNArc Arc)]
    (pool : LinePool V Arc L) (hsimple : pool.IsSimple)
    (arcCost : PTNArc Arc → ℝ) (f : L → ℕ) :
    ∑ l, arcAdditiveCost arcCost (pool.line l) * (f l : ℝ) =
      ∑ a, arcCost a * (linkFrequency pool f a : ℝ) := by
  classical
  have hline : ∀ l : L, arcAdditiveCost arcCost (pool.line l) * (f l : ℝ) =
      ∑ a : PTNArc Arc,
        if (pool.line l).ContainsArc a then arcCost a * (f l : ℝ) else 0 := by
    intro l
    rw [arcAdditiveCost_def,
      list_sum_map_eq_sum_ite arcCost (pool.line l).walk.arrows
        (TransitLine.nodup_arrows_of_isSimple (hsimple l)),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [TransitLine.containsArc_def]
    split_ifs <;> simp
  calc
    (∑ l : L, arcAdditiveCost arcCost (pool.line l) * (f l : ℝ))
        = ∑ l : L, ∑ a : PTNArc Arc,
            if (pool.line l).ContainsArc a then arcCost a * (f l : ℝ) else 0 :=
            Finset.sum_congr rfl fun l _ ↦ hline l
    _ = ∑ a : PTNArc Arc, ∑ l : L,
            if (pool.line l).ContainsArc a then arcCost a * (f l : ℝ) else 0 :=
            Finset.sum_comm
    _ = ∑ a : PTNArc Arc, arcCost a * (linkFrequency pool f a : ℝ) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.sum_filter]
            have hfilt : Finset.univ.filter (fun l ↦ (pool.line l).ContainsArc a) =
                pool.arcLines a := rfl
            rw [hfilt, ← Finset.mul_sum, ← Nat.cast_sum, ← linkFrequency_def]

/-- Estimated number of vehicles `∑_{l ∈ L^Pool} (time_l * f_l) / T` required under a line-pure
vehicle schedule for planning period `T`. -/
noncomputable def estimatedFleetSize [Fintype L] (T : ℝ) (tripTime : L → ℝ) (f : L → ℕ) : ℝ :=
  ∑ l, (tripTime l * (f l : ℝ)) / T

theorem estimatedFleetSize_def [Fintype L] (T : ℝ) (tripTime : L → ℝ) (f : L → ℕ) :
    estimatedFleetSize T tripTime f = ∑ l, (tripTime l * (f l : ℝ)) / T :=
  rfl

theorem estimatedFleetSize_eq_div [Fintype L] (T : ℝ) (tripTime : L → ℝ) (f : L → ℕ) :
    estimatedFleetSize T tripTime f = (∑ l, tripTime l * (f l : ℝ)) / T := by
  rw [estimatedFleetSize_def]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]

theorem estimatedFleetSize_eq_lineConceptCost [Fintype L]
    (T : ℝ) (tripTime : L → ℝ) (f : L → ℕ) :
    estimatedFleetSize T tripTime f = lineConceptCost tripTime f / T :=
  estimatedFleetSize_eq_div T tripTime f

/-- Estimated fleet size is nonnegative when the planning period `T` is positive and all trip
times are nonnegative. -/
theorem estimatedFleetSize_nonneg [Fintype L] {T : ℝ} (hT : 0 < T)
    {tripTime : L → ℝ} (htime : ∀ l, 0 ≤ tripTime l) (f : L → ℕ) :
    0 ≤ estimatedFleetSize T tripTime f := by
  rw [estimatedFleetSize_eq_lineConceptCost]
  exact div_nonneg (lineConceptCost_nonneg htime f) hT.le

/-- In-vehicle travel time aggregating driving time and dwell/waiting time at intermediate stops. -/
def inVehicleTime (driving waiting : ℝ) : ℝ :=
  driving + waiting

theorem inVehicleTime_def (driving waiting : ℝ) :
    inVehicleTime driving waiting = driving + waiting :=
  rfl

/-- Total passenger travel time decomposed into driving, waiting, transfer, adaption, and access
time components. -/
def passengerTravelTime (driving waiting transfer adaption access : ℝ) : ℝ :=
  driving + waiting + transfer + adaption + access

theorem passengerTravelTime_def (driving waiting transfer adaption access : ℝ) :
    passengerTravelTime driving waiting transfer adaption access =
      driving + waiting + transfer + adaption + access :=
  rfl

theorem passengerTravelTime_eq_inVehicle (driving waiting transfer adaption access : ℝ) :
    passengerTravelTime driving waiting transfer adaption access =
      inVehicleTime driving waiting + transfer + adaption + access :=
  rfl

/-- Passenger travel time is nonnegative whenever all five time components are nonnegative. -/
theorem passengerTravelTime_nonneg {driving waiting transfer adaption access : ℝ}
    (hdr : 0 ≤ driving) (hwa : 0 ≤ waiting) (htr : 0 ≤ transfer)
    (had : 0 ≤ adaption) (hac : 0 ≤ access) :
    0 ≤ passengerTravelTime driving waiting transfer adaption access := by
  rw [passengerTravelTime_def]
  linarith

/-- Total weight (distance or driving time) of a directed PTN walk `w`. -/
def walkLength (ptn : PublicTransportNetwork V Arc) {s t : V}
    (w : TauCeti.ArrowWalk Arc s t) : ℝ :=
  (w.arrows.map fun a ↦ ptn.linkWeight a.2.2).sum

theorem walkLength_def (ptn : PublicTransportNetwork V Arc) {s t : V}
    (w : TauCeti.ArrowWalk Arc s t) :
    walkLength ptn w = (w.arrows.map fun a ↦ ptn.linkWeight a.2.2).sum :=
  rfl

@[simp]
theorem walkLength_nil (ptn : PublicTransportNetwork V Arc) (s : V) :
    walkLength ptn (TauCeti.ArrowWalk.nil s) = 0 := by
  simp [walkLength_def]

@[simp]
theorem walkLength_comp (ptn : PublicTransportNetwork V Arc) {s y t : V}
    (p : TauCeti.ArrowWalk Arc s y) (q : TauCeti.ArrowWalk Arc y t) :
    walkLength ptn (p.comp q) = walkLength ptn p + walkLength ptn q := by
  simp [walkLength_def]

private theorem sublist_sum_le_of_nonneg {α : Type*} (f : α → ℝ) :
    ∀ {l₁ l₂ : List α}, List.Sublist l₁ l₂ → (∀ x ∈ l₂, 0 ≤ f x) →
      (l₁.map f).sum ≤ (l₂.map f).sum
  | _, _, .slnil, _ => le_rfl
  | l₁, b :: l₂, .cons _ hsub, hnonneg => by
      have hnonneg₂ : ∀ x ∈ l₂, 0 ≤ f x := fun x hx ↦ hnonneg x (List.mem_cons_of_mem b hx)
      have hb : 0 ≤ f b := hnonneg b List.mem_cons_self
      rw [List.map_cons, List.sum_cons]
      linarith [sublist_sum_le_of_nonneg f hsub hnonneg₂]
  | _ :: l₁, b :: l₂, .cons_cons _ hsub, hnonneg => by
      have hnonneg₂ : ∀ x ∈ l₂, 0 ≤ f x := fun x hx ↦ hnonneg x (List.mem_cons_of_mem b hx)
      simp only [List.map_cons, List.sum_cons]
      linarith [sublist_sum_le_of_nonneg f hsub hnonneg₂]

private theorem sublist_sum_lt_of_pos {α : Type*} (f : α → ℝ) :
    ∀ {l₁ l₂ : List α}, List.Sublist l₁ l₂ → (∀ x ∈ l₂, 0 < f x) →
      l₁.length < l₂.length → (l₁.map f).sum < (l₂.map f).sum
  | _, _, .slnil, _, hlen => by simp at hlen
  | l₁, b :: l₂, .cons _ hsub, hpos, hlen => by
      have hpos₂ : ∀ x ∈ l₂, 0 < f x := fun x hx ↦ hpos x (List.mem_cons_of_mem b hx)
      have hb : 0 < f b := hpos b List.mem_cons_self
      rw [List.map_cons, List.sum_cons]
      rcases Nat.lt_or_eq_of_le (List.Sublist.length_le hsub) with hlt | heq
      · linarith [sublist_sum_lt_of_pos f hsub hpos₂ hlt]
      · have hle : (l₁.map f).sum ≤ (l₂.map f).sum :=
          sublist_sum_le_of_nonneg f hsub fun x hx ↦ le_of_lt (hpos₂ x hx)
        linarith
  | _ :: l₁, b :: l₂, .cons_cons _ hsub, hpos, hlen => by
      have hpos₂ : ∀ x ∈ l₂, 0 < f x := fun x hx ↦ hpos x (List.mem_cons_of_mem b hx)
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hlen
      simp only [List.map_cons, List.sum_cons]
      linarith [sublist_sum_lt_of_pos f hsub hpos₂ hlen]

private theorem exists_isPath_sublist_arrows {s t : V} (p : TauCeti.ArrowWalk Arc s t) :
    ∃ p' : TauCeti.ArrowWalk Arc s t, p'.IsPath ∧ List.Sublist p'.arrows p.arrows := by
  classical
  induction p with
  | nil => exact ⟨TauCeti.ArrowWalk.nil s, TauCeti.ArrowWalk.isPath_nil s, List.Sublist.refl _⟩
  | @cons x y p e ih =>
    obtain ⟨p', hp', hsub⟩ := ih
    rw [TauCeti.ArrowWalk.arrows_cons]
    by_cases hy : y ∈ p'.vertices
    · obtain ⟨p₁, p₂, hp⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Arc⟩ _ _ p' _ hy
      have hp : p' = TauCeti.ArrowWalk.comp (Q := Arc) p₁ p₂ := hp
      subst hp
      refine ⟨p₁, hp'.of_comp_left, ?_⟩
      have hp12 : List.Sublist (TauCeti.ArrowWalk.arrows (Q := Arc) p₁)
          (TauCeti.ArrowWalk.arrows (Q := Arc) (TauCeti.ArrowWalk.comp (Q := Arc) p₁ p₂)) := by
        rw [TauCeti.ArrowWalk.arrows_comp]
        exact List.sublist_append_left _ _
      exact List.Sublist.trans (List.Sublist.trans hp12 hsub) (List.sublist_append_left _ _)
    · have hv : (p'.cons e).vertices = p'.vertices.concat y :=
        @Quiver.Path.vertices_cons V ⟨Arc⟩ _ _ _ p' e
      refine ⟨p'.cons e, ?_, ?_⟩
      · rw [TauCeti.ArrowWalk.isPath_def] at hp' ⊢
        rw [hv]
        exact hp'.concat hy
      · rw [TauCeti.ArrowWalk.arrows_cons]
        exact List.Sublist.append_right hsub [⟨x, y, e⟩]

/-- A directed walk `w` from `s` to `t` is a shortest walk in `ptn` when its weight is at most
that of every walk from `s` to `t`. -/
def IsShortestWalk (ptn : PublicTransportNetwork V Arc) {s t : V}
    (w : TauCeti.ArrowWalk Arc s t) : Prop :=
  ∀ w' : TauCeti.ArrowWalk Arc s t, walkLength ptn w ≤ walkLength ptn w'

/-- In a public transportation network with strictly positive link weights, every shortest walk
`w` is vertex-simple (`w.IsPath`). -/
theorem isShortestWalk_isPath {ptn : PublicTransportNetwork V Arc} (hptn : ptn.PosWeights)
    {s t : V} {w : TauCeti.ArrowWalk Arc s t} (hshort : IsShortestWalk ptn w) :
    w.IsPath := by
  by_contra hnot
  obtain ⟨p', hp', hsub⟩ := exists_isPath_sublist_arrows w
  have hlen_ne : p'.arrows.length ≠ w.arrows.length := by
    intro heq
    have harrows : p'.arrows = w.arrows := List.Sublist.eq_of_length hsub heq
    have hvert : p'.vertices = w.vertices := by
      rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows p',
        TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows w, harrows]
    rw [TauCeti.ArrowWalk.isPath_def, hvert, ← TauCeti.ArrowWalk.isPath_def] at hp'
    exact hnot hp'
  have hlen_lt : p'.arrows.length < w.arrows.length :=
    lt_of_le_of_ne (List.Sublist.length_le hsub) hlen_ne
  have hlt : walkLength ptn p' < walkLength ptn w :=
    sublist_sum_lt_of_pos (fun a : PTNArc Arc ↦ ptn.linkWeight a.2.2) hsub
      (fun a _ ↦ hptn a.1 a.2.1 a.2.2) hlen_lt
  exact absurd (hshort p') (not_le_of_gt hlt)

/-- Detour-bounded line pool condition (Section 2.3): every candidate line `l` in `pool` has
length at most `factor * shortestDist l.origin l.destination`. -/
def IsDetourBoundedPool (ptn : PublicTransportNetwork V Arc) (shortestDist : V → V → ℝ)
    (factor : ℝ) (pool : LinePool V Arc L) : Prop :=
  ∀ l, (pool.line l).length ptn ≤
    factor * shortestDist (pool.line l).origin (pool.line l).destination

/-- Integer headway divisibility (Section 2.4): whenever positive frequency `f` divides the
planning period `T : ℕ`, the regular headway `(T : ℝ) / f` equals the natural number `T / f`. -/
theorem regularHeadway_eq_nat_of_dvd {T f : ℕ} (hf : 0 < f) (hdvd : f ∣ T) :
    regularHeadway (T : ℝ) f = ((T / f : ℕ) : ℝ) := by
  rw [regularHeadway_def, div_eq_iff (Nat.cast_ne_zero.mpr hf.ne'), ← Nat.cast_mul,
    Nat.div_mul_cancel hdvd]

/-- Set of feasible frequency configurations `{f | IsFrequencyFeasible pool lo hi f}` (Section 2.4).
-/
def frequencyConfigurations [Fintype L] (pool : LinePool V Arc L)
    (lo hi : PTNArc Arc → ℕ) : Set (L → ℕ) :=
  {f | IsFrequencyFeasible pool lo hi f}

/-- Direct-traveler OD coverage (Section 2.5): total demand across active OD pairs `(s, t)` for
which at least one active line (`0 < f l`) visits both `s` and `t`. -/
noncomputable def directTravelerCoverage [Fintype V] [Fintype L]
    (pool : LinePool V Arc L) (od : ODMatrix V ℝ) (f : L → ℕ) : ℝ := by
  classical
  exact ∑ p ∈ od.activePairs,
    if ∃ l, 0 < f l ∧ (pool.line l).ContainsStation p.1 ∧ (pool.line l).ContainsStation p.2
    then od.demand p.1 p.2
    else 0

/-- Direct-traveler OD coverage never exceeds total OD demand when all OD entries are nonnegative.
-/
theorem directTravelerCoverage_le_totalDemand [Fintype V] [Fintype L]
    (pool : LinePool V Arc L) (od : ODMatrix V ℝ) (hnonneg : ∀ s t, 0 ≤ od.demand s t)
    (f : L → ℕ) :
    directTravelerCoverage pool od f ≤ od.totalDemand := by
  classical
  rw [directTravelerCoverage, od.totalDemand_eq_sum_activePairs hnonneg]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hnonneg p.1 p.2

/-- Total ticket and subsidy revenue `∑ p ∈ od.activePairs, (fare p.1 p.2 + subsidy) * covered p`
from transported passengers (Section 2.5). -/
noncomputable def lineConceptRevenue [Fintype V] (od : ODMatrix V ℝ) (fare : V → V → ℝ)
    (subsidy : ℝ) (servedFrac : V → V → ℝ) : ℝ :=
  ∑ p ∈ od.activePairs, (fare p.1 p.2 + subsidy) * (servedFrac p.1 p.2 * od.demand p.1 p.2)

/-- Net operating profit `revenue - cost` of a line concept (Section 2.5). -/
def lineConceptProfit (revenue cost : ℝ) : ℝ :=
  revenue - cost

/-- Passenger comfort / load-factor constraint (Section 2.5): on every link `a` and line `l`, the
assigned passenger load `load a l` does not exceed `maxLoadFactor * (f l * Q l)`. -/
def IsComfortFeasible (Q : L → ℝ) (f : L → ℕ) (load : PTNArc Arc → L → ℝ)
    (maxLoadFactor : ℝ) : Prop :=
  ∀ a l, load a l ≤ maxLoadFactor * ((f l : ℝ) * Q l)

end PerformanceIndicators

/-! ### Intended-domain non-vacuity verification on `corridorLinePool` -/

section CorridorWitness

/-- Concrete OD demand matrix on the 4-station corridor: `120` passengers from `0` to `2` and `60`
passengers from `1` to `3`. -/
def corridorOD : ODMatrix (Fin 4) ℕ where
  demand
    | 0, 2 => 120
    | 1, 3 => 60
    | _, _ => 0

/-- Directed walk from station `s` to station `0` along reverse corridor links. -/
def corridorToZero : ∀ s : Fin 4, TauCeti.ArrowWalk CorridorArc s 0
  | 0 => TauCeti.ArrowWalk.nil 0
  | 1 => (TauCeti.ArrowWalk.nil 1).cons .step10
  | 2 => ((TauCeti.ArrowWalk.nil 2).cons .step21).cons .step10
  | 3 => (((TauCeti.ArrowWalk.nil 3).cons .step32).cons .step21).cons .step10

/-- Directed walk from station `0` to station `t` along forward corridor links. -/
def corridorFromZero : ∀ t : Fin 4, TauCeti.ArrowWalk CorridorArc 0 t
  | 0 => TauCeti.ArrowWalk.nil 0
  | 1 => (TauCeti.ArrowWalk.nil 0).cons .step01
  | 2 => ((TauCeti.ArrowWalk.nil 0).cons .step01).cons .step12
  | 3 => (((TauCeti.ArrowWalk.nil 0).cons .step01).cons .step12).cons .step23

/-- Concrete shortest-path routing on the 4-station corridor matching the active OD pairs. -/
def corridorRoute : ∀ s t : Fin 4, TauCeti.ArrowWalk CorridorArc s t
  | 0, 2 => (TauCeti.ArrowWalk.nil 0).cons .step01 |>.cons .step12
  | 1, 3 => (TauCeti.ArrowWalk.nil 1).cons .step12 |>.cons .step23
  | s, t => (corridorToZero s).comp (corridorFromZero t)

/-- Traffic load on corridor link `0 → 1` under `corridorOD` and `corridorRoute` equals `120`. -/
theorem corridor_trafficLoad_step01 :
    trafficLoad corridorOD corridorRoute ⟨0, 1, .step01⟩ = 120 := by
  rw [trafficLoad_eq_sum_univ, Fintype.sum_prod_type]
  simp [Fin.sum_univ_four, corridorOD, corridorRoute]

/-- Traffic load on corridor link `1 → 2` under `corridorOD` and `corridorRoute` equals `180`. -/
theorem corridor_trafficLoad_step12 :
    trafficLoad corridorOD corridorRoute ⟨1, 2, .step12⟩ = 180 := by
  rw [trafficLoad_eq_sum_univ, Fintype.sum_prod_type]
  simp [Fin.sum_univ_four, corridorOD, corridorRoute]

/-- Traffic load on corridor link `2 → 3` under `corridorOD` and `corridorRoute` equals `60`. -/
theorem corridor_trafficLoad_step23 :
    trafficLoad corridorOD corridorRoute ⟨2, 3, .step23⟩ = 60 := by
  rw [trafficLoad_eq_sum_univ, Fintype.sum_prod_type]
  simp [Fin.sum_univ_four, corridorOD, corridorRoute]

/-- Minimum vehicle lower bounds `(2, 3, 1)` on the forward corridor links for capacity `60`. -/
theorem corridor_minVehicleLowerBound :
    minVehicleLowerBound 60 120 = 2 ∧
      minVehicleLowerBound 60 180 = 3 ∧
      minVehicleLowerBound 60 60 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [minVehicleLowerBound_def, Nat.ceil_eq_iff (by norm_num)] <;>
    norm_num

/-- Minimum link frequency lower bounds induced by vehicle capacity `C = 60` on the corridor. -/
def corridorLo : PTNArc CorridorArc → ℕ
  | ⟨0, 1, .step01⟩ => 2
  | ⟨1, 2, .step12⟩ => 3
  | ⟨2, 3, .step23⟩ => 1
  | _ => 0

/-- Infrastructure link frequency upper bounds on the 4-station corridor. -/
def corridorHi : PTNArc CorridorArc → ℕ
  | ⟨0, 1, .step01⟩ => 4
  | ⟨1, 2, .step12⟩ => 6
  | ⟨2, 3, .step23⟩ => 4
  | _ => 2

/-- Optimal corridor frequency assignment: `2` trips/h on local line `0`, `1` trip/h on local
line `1`, and `0` trips/h on express line `2`. -/
def corridorFreq : Fin 3 → ℕ
  | 0 => 2
  | 1 => 1
  | 2 => 0

private theorem corridorLine0_eq :
    corridorLinePool.line 0 =
      { origin := 0
        destination := 2
        walk := ((TauCeti.ArrowWalk.nil 0).cons .step01).cons .step12 } :=
  rfl

private theorem corridorLine1_eq :
    corridorLinePool.line 1 =
      { origin := 1
        destination := 3
        walk := ((TauCeti.ArrowWalk.nil 1).cons .step12).cons .step23 } :=
  rfl

private theorem corridorLine2_eq :
    corridorLinePool.line 2 =
      { origin := 0
        destination := 3
        walk := (((TauCeti.ArrowWalk.nil 0).cons .step01).cons .step12).cons .step23 } :=
  rfl

private theorem corridorLine0_arrows :
    (corridorLinePool.line 0).walk.arrows = [⟨0, 1, .step01⟩, ⟨1, 2, .step12⟩] := by
  rw [corridorLine0_eq]
  simp

private theorem corridorLine1_arrows :
    (corridorLinePool.line 1).walk.arrows = [⟨1, 2, .step12⟩, ⟨2, 3, .step23⟩] := by
  rw [corridorLine1_eq]
  simp

private theorem corridorLine2_arrows :
    (corridorLinePool.line 2).walk.arrows =
      [⟨0, 1, .step01⟩, ⟨1, 2, .step12⟩, ⟨2, 3, .step23⟩] := by
  rw [corridorLine2_eq]
  simp

private theorem corridor_linkFrequency_step01 (f : Fin 3 → ℕ) :
    linkFrequency corridorLinePool f ⟨0, 1, .step01⟩ = f 0 + f 2 := by
  rw [linkFrequency_eq_sum_ite, Fin.sum_univ_three]
  simp only [Fin.isValue, TransitLine.containsArc_def,
    corridorLine0_arrows, corridorLine1_arrows, corridorLine2_arrows]
  simp

private theorem corridor_linkFrequency_step12 (f : Fin 3 → ℕ) :
    linkFrequency corridorLinePool f ⟨1, 2, .step12⟩ = f 0 + f 1 + f 2 := by
  rw [linkFrequency_eq_sum_ite, Fin.sum_univ_three]
  simp only [Fin.isValue, TransitLine.containsArc_def,
    corridorLine0_arrows, corridorLine1_arrows, corridorLine2_arrows]
  simp

private theorem corridor_linkFrequency_step23 (f : Fin 3 → ℕ) :
    linkFrequency corridorLinePool f ⟨2, 3, .step23⟩ = f 1 + f 2 := by
  rw [linkFrequency_eq_sum_ite, Fin.sum_univ_three]
  simp only [Fin.isValue, TransitLine.containsArc_def,
    corridorLine0_arrows, corridorLine1_arrows, corridorLine2_arrows]
  simp

private theorem corridor_linkFrequency_rev (f : Fin 3 → ℕ) :
    linkFrequency corridorLinePool f ⟨1, 0, .step10⟩ = 0 ∧
      linkFrequency corridorLinePool f ⟨2, 1, .step21⟩ = 0 ∧
      linkFrequency corridorLinePool f ⟨3, 2, .step32⟩ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [linkFrequency_eq_sum_ite, Fin.sum_univ_three]
     simp only [Fin.isValue, TransitLine.containsArc_def,
       corridorLine0_arrows, corridorLine1_arrows, corridorLine2_arrows]
     simp)

/-- The frequency vector `corridorFreq` satisfies the corridor frequency feasibility bounds. -/
theorem corridorFreq_isFrequencyFeasible :
    IsFrequencyFeasible corridorLinePool corridorLo corridorHi corridorFreq := by
  rintro ⟨u, v, e⟩
  cases e
  · rw [corridor_linkFrequency_step01]
    simp [corridorLo, corridorHi, corridorFreq]
  · rw [corridor_linkFrequency_step12]
    simp [corridorLo, corridorHi, corridorFreq]
  · rw [corridor_linkFrequency_step23]
    simp [corridorLo, corridorHi, corridorFreq]
  · rw [(corridor_linkFrequency_rev _).1]
    simp [corridorLo, corridorHi]
  · rw [(corridor_linkFrequency_rev _).2.1]
    simp [corridorLo, corridorHi]
  · rw [(corridor_linkFrequency_rev _).2.2]
    simp [corridorLo, corridorHi]

/-- Distance-proportional variable line costs `(10, 11, 15)` matching `corridorPTN` line lengths. -/
def corridorLineCost : Fin 3 → ℝ
  | 0 => 10
  | 1 => 11
  | 2 => 15

/-- The frequency vector `corridorFreq = (2, 1, 0)` minimizes variable operating cost over all
corridor-feasible frequency assignments. -/
theorem corridorFreq_isCostOptimal :
    IsCostOptimal corridorLinePool corridorLo corridorHi corridorLineCost corridorFreq := by
  refine ⟨corridorFreq_isFrequencyFeasible, fun g hg ↦ ?_⟩
  have h01 : 2 ≤ g 0 + g 2 := by
    have h := (hg ⟨0, 1, .step01⟩).1
    rw [corridor_linkFrequency_step01] at h
    exact h
  have h12 : 3 ≤ g 0 + g 1 + g 2 := by
    have h := (hg ⟨1, 2, .step12⟩).1
    rw [corridor_linkFrequency_step12] at h
    exact h
  have h23 : 1 ≤ g 1 + g 2 := by
    have h := (hg ⟨2, 3, .step23⟩).1
    rw [corridor_linkFrequency_step23] at h
    exact h
  have h01' : (2 : ℝ) ≤ g 0 + g 2 := by exact_mod_cast h01
  have h12' : (3 : ℝ) ≤ g 0 + g 1 + g 2 := by exact_mod_cast h12
  have h23' : (1 : ℝ) ≤ g 1 + g 2 := by exact_mod_cast h23
  simp only [lineConceptCost_def, Fin.sum_univ_three, corridorLineCost, corridorFreq]
  norm_num at *
  linarith

/-- Any corridor-feasible frequency assignment under unit link upper bounds `hi a ≤ 1` takes binary
values `f l ≤ 1`. -/
theorem corridor_lineSelection_le_one {lo hi : PTNArc CorridorArc → ℕ}
    (hhi : ∀ a, hi a ≤ 1) {f : Fin 3 → ℕ}
    (hfeas : IsFrequencyFeasible corridorLinePool lo hi f) :
    ∀ l, f l ≤ 1 := by
  refine lineSelection_le_one_of_upper_le_one hhi ?_ hfeas
  intro l
  refine ⟨⟨1, 2, .step12⟩, ?_⟩
  fin_cases l <;>
    simp [TransitLine.containsArc_def,
      corridorLine0_arrows, corridorLine1_arrows, corridorLine2_arrows]

/-- System-frequency assignment with step `2` on the 4-station corridor. -/
def corridorSystemFreq : Fin 3 → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 2

/-- Every entry of `corridorSystemFreq` is a multiple of system frequency `2`. -/
theorem corridorSystemFreq_isSystemFrequency :
    IsSystemFrequency 2 corridorSystemFreq := by
  intro l
  fin_cases l
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩

/-- Every cumulative link frequency induced by `corridorSystemFreq` is divisible by `2`. -/
theorem corridorSystemFreq_dvd_linkFrequency (a : PTNArc CorridorArc) :
    2 ∣ linkFrequency corridorLinePool corridorSystemFreq a :=
  systemFrequency_dvd_linkFrequency corridorLinePool corridorSystemFreq_isSystemFrequency a

/-- `corridorSystemFreq` is represented by a binary frequency choice configuration over `{1, 2, 4}`.
-/
theorem corridorSystemFreq_exists_binaryConfig :
    ∃ z, IsBinaryFrequencyConfig {1, 2, 4} z ∧
      corridorSystemFreq = freqFromBinaryConfig {1, 2, 4} z := by
  rw [exists_isBinaryFrequencyConfig_iff]
  intro l
  fin_cases l <;> simp [corridorSystemFreq]

/-- Fixed setup costs for the 3 corridor candidate lines. -/
def corridorFixedCost : Fin 3 → ℝ
  | 0 => 50
  | 1 => 50
  | 2 => 80

/-- Combined fixed and variable cost of `corridorFreq` on the 4-station corridor equals `131`. -/
theorem corridor_fixedAndVariableCost :
    fixedAndVariableCost corridorFixedCost corridorLineCost corridorFreq = 131 := by
  rw [fixedAndVariableCost_eq_add, lineConceptCost_def]
  simp [Fin.sum_univ_three, corridorFixedCost, corridorLineCost, corridorFreq]
  norm_num

/-- Estimated line-pure fleet size of `corridorFreq` for period `T = 60` equals `31 / 60`. -/
theorem corridor_estimatedFleetSize :
    estimatedFleetSize 60 corridorLineCost corridorFreq = 31 / 60 := by
  rw [estimatedFleetSize_eq_div]
  simp [Fin.sum_univ_three, corridorLineCost, corridorFreq]
  norm_num

/-- Finite enumeration of all six directed links in `CorridorArc`. -/
instance instFintypePTNArcCorridorArc : Fintype (PTNArc CorridorArc) :=
  Fintype.ofList
    [⟨0, 1, .step01⟩, ⟨1, 2, .step12⟩, ⟨2, 3, .step23⟩,
     ⟨1, 0, .step10⟩, ⟨2, 1, .step21⟩, ⟨3, 2, .step32⟩]
    (by
      rintro ⟨u, v, e⟩
      cases e <;> simp)

/-- Double-counting identity instantiated on the 4-station corridor line pool and travel times. -/
theorem corridor_sum_arcAdditiveCost_mul_eq (f : Fin 3 → ℕ) :
    ∑ l, arcAdditiveCost (fun a ↦ corridorPTN.linkWeight a.2.2)
        (corridorLinePool.line l) * (f l : ℝ) =
      ∑ a : PTNArc CorridorArc,
        corridorPTN.linkWeight a.2.2 * (linkFrequency corridorLinePool f a : ℝ) :=
  sum_arcAdditiveCost_mul_eq corridorLinePool corridorLinePool_isSimple
    (fun a ↦ corridorPTN.linkWeight a.2.2) f

end CorridorWitness

end Papers.arxiv_2405_10074
