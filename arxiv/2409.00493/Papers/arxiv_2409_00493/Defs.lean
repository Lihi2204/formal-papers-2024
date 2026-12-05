module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Amir Noori, Babak Tavassoli, and Alireza
Fereidunian, "Evaluation of Prosumer Networks for Peak Load Management in Iran: A Distributed
Contextual Stochastic Optimization Approach", arXiv:2409.00493 (v1),
https://arxiv.org/abs/2409.00493. Original paper copyright (c) 2024 Amir Noori, Babak Tavassoli,
Alireza Fereidunian, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.Compact

/-!
# Prosumer Energy Management Parameters, Schedules, Costs, and Feasibility Sets

Core definitions, algebraic/topological structures, state trajectories, Euclidean `L²` cost
functionals, and local/coupled feasibility predicates for Section II of Amir Noori, Babak
Tavassoli, and Alireza Fereidunian, *Evaluation of Prosumer Networks for Peak Load Management in
Iran: A Distributed Contextual Stochastic Optimization Approach* (`arXiv:2409.00493v1`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2409_00493`:

* **Nonnegative projection**: `posPart`, `posPart_def`, `abs_sub_posPart_le`, `convexOn_posPart`.
* **Parameters & network**: `ProsumerParams`, `ProsumerParams.IsWellPosed`, `CommunityNetwork`.
* **Schedules & trajectories**: `ProsumerSchedule`, `ProsumerSchedule.equivProd`,
  `ProsumerSchedule.toLinearEquiv`, `ProsumerSchedule.homeomorphProd`, `totalP2PTrade`, `bessSoC`,
  `bessSoC_zero`, `bessSoC_castSucc_succ`, `bessSoC_affine`, `bessSoC_mono`, `shiftState`,
  `shiftState_zero`, `shiftState_succ`, `shiftState_affine`, `shiftState_last_eq_initShiftState`.
* **Costs (`EuclideanSpace ℝ (Fin T)`)**: `PriceScenario`, `bessDegradationCost`,
  `bessDegradationCost_eq_sum`, `shiftDiscomfortCost`, `shiftDiscomfortCost_eq_sum`,
  `shiftDiscomfortCost_eq_zero_iff`, `energyTradingCost`, `prosumerTotalCost`, `communityTotalCost`.
* **Feasibility predicates & sets**: `IsPowerBalanced`, `IsBessFeasible`, `IsShiftFeasible`,
  `IsSplitNoArbitrage`, `IsNoArbitrage`, `IsP2PCapacityBounded`, `IsGridBounded`,
  `IsProsumerFeasible`, `localFeasibleSet`, `IsReciprocalTrade`, `coupledFeasibleSet`.

## Source correspondence

Anchored to `MyManuscript25.tex` (`arXiv:2409.00493v1`):

* Notation (`\label{tab:notation}`, `[a]^+ := \max\{a, 0\}`): `posPart`, `abs_sub_posPart_le`,
  `ProsumerParams`, `ProsumerSchedule`, `PriceScenario`, `totalP2PTrade`.
* Section II (`\label{sec2}`, `\label{st1}`–`\label{st3}`, `\label{sh1}`–`\label{sh2}`,
  `\label{recipe1}`–`\label{recipe2}`)
  and Appendix A bounds: `CommunityNetwork`, `bessSoC`, `shiftState`, `bessDegradationCost`,
  `shiftDiscomfortCost`, `energyTradingCost`, `prosumerTotalCost`, `IsPowerBalanced`,
  `IsBessFeasible`, `IsShiftFeasible`, `IsSplitNoArbitrage`, `IsNoArbitrage`,
  `IsP2PCapacityBounded`, `IsGridBounded`, `IsProsumerFeasible`, `localFeasibleSet`,
  `IsReciprocalTrade`, `coupledFeasibleSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_00493

/-- Nonnegative-part operator `[a]⁺ = max a 0` mapping a real scalar to `[0, ∞)`. -/
def posPart (a : ℝ) : ℝ := max a 0

/-- Unfolding lemma for `posPart`. -/
theorem posPart_def (a : ℝ) : posPart a = max a 0 := rfl

@[simp, grind =] theorem posPart_zero : posPart 0 = 0 := max_self 0

@[simp] theorem posPart_nonneg (a : ℝ) : 0 ≤ posPart a := le_max_right a 0

/-- Evaluation of `posPart` on nonnegative reals. -/
theorem posPart_of_nonneg {a : ℝ} (ha : 0 ≤ a) : posPart a = a := max_eq_left ha

/-- Evaluation of `posPart` on nonpositive reals. -/
theorem posPart_of_nonpos {a : ℝ} (ha : a ≤ 0) : posPart a = 0 := max_eq_right ha

@[simp, grind =] theorem posPart_idem (a : ℝ) : posPart (posPart a) = posPart a :=
  posPart_of_nonneg (posPart_nonneg a)

/-- Nearest-point distance optimality of `posPart a` over all `y ∈ [0, ∞)`. -/
theorem abs_sub_posPart_le (a : ℝ) {y : ℝ} (hy : 0 ≤ y) : |a - posPart a| ≤ |a - y| := by
  rcases le_total 0 a with ha | ha
  · simp [posPart_of_nonneg ha]
  · rw [posPart_of_nonpos ha, sub_zero, abs_of_nonpos ha, abs_of_nonpos (by linarith)]; linarith

/-- Convexity of `posPart` on `Set.univ`. -/
theorem convexOn_posPart : ConvexOn ℝ Set.univ posPart :=
  ⟨convex_univ, fun x _ y _ _ _ ha hb _ ↦ max_le
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_left x 0) ha)
      (mul_le_mul_of_nonneg_left (le_max_left y 0) hb))
    (add_nonneg (mul_nonneg ha (le_max_right x 0)) (mul_nonneg hb (le_max_right y 0)))⟩

/-- Physical, operational, and economic parameters of a single prosumer over a discrete horizon of
`T` time periods within a prosumer index type `N`. -/
@[ext]
structure ProsumerParams (N : Type*) (T : ℕ) where
  /-- Bilateral peer-to-peer trading partners of the prosumer. -/
  neighbors : Finset N
  /-- Photovoltaic (PV) renewable power output profile across periods. -/
  pvGen : Fin T → ℝ
  /-- Must-run inflexible load demand profile across periods. -/
  mustRunLoad : Fin T → ℝ
  /-- Desired reference consumption profile of shiftable loads across periods. -/
  desiredShiftLoad : Fin T → ℝ
  /-- Total required shiftable-load energy consumption over the horizon. -/
  totalShiftEnergy : ℝ
  /-- Duration of each discrete time period. -/
  timeStep : ℝ
  /-- Positive quadratic degradation cost coefficient of the battery storage unit. -/
  bessWeight : ℝ
  /-- Positive quadratic discomfort cost coefficient of shiftable loads. -/
  shiftWeight : ℝ
  /-- Charging efficiency of the battery energy storage unit. -/
  bessEff : ℝ
  /-- Initial battery state of charge at the start of the horizon. -/
  initSoC : ℝ
  /-- Minimum allowable battery state of charge. -/
  minSoC : ℝ
  /-- Maximum allowable battery state of charge. -/
  maxSoC : ℝ
  /-- Maximum allowable battery charging power per period. -/
  maxBessPower : ℝ
  /-- Initial shiftable-load cumulative energy shift state at the start of the horizon. -/
  initShiftState : ℝ
  /-- Maximum allowable shiftable-load power magnitude per period. -/
  maxShiftPower : ℝ
  /-- Lower bound on day-ahead energy exchange with the main grid across periods. -/
  minDayAheadGrid : Fin T → ℝ
  /-- Upper bound on day-ahead energy exchange with the main grid across periods. -/
  maxDayAheadGrid : Fin T → ℝ
  /-- Lower bound on real-time energy exchange with the main grid across periods. -/
  minRealTimeGrid : Fin T → ℝ
  /-- Upper bound on real-time energy exchange with the main grid across periods. -/
  maxRealTimeGrid : Fin T → ℝ

/-- Physical and economic well-posedness conditions on `ProsumerParams N T`: positive cost weights,
efficiency in `(0, 1]`, positive time-step duration, consistent state-of-charge and power bounds,
nonnegative generation and must-run demand, and ordered grid trade intervals. -/
def ProsumerParams.IsWellPosed {N : Type*} {T : ℕ} (P : ProsumerParams N T) : Prop :=
  0 < P.bessWeight ∧ 0 < P.shiftWeight ∧ 0 < P.bessEff ∧ P.bessEff ≤ 1 ∧ 0 < P.timeStep ∧
    0 ≤ P.minSoC ∧ P.minSoC ≤ P.initSoC ∧ P.initSoC ≤ P.maxSoC ∧ 0 ≤ P.maxBessPower ∧
    0 ≤ P.maxShiftPower ∧ (∀ t : Fin T, 0 ≤ P.pvGen t) ∧ (∀ t : Fin T, 0 ≤ P.mustRunLoad t) ∧
    (∀ t : Fin T, P.minDayAheadGrid t ≤ P.maxDayAheadGrid t) ∧
    (∀ t : Fin T, P.minRealTimeGrid t ≤ P.maxRealTimeGrid t)

@[simp, grind =] theorem ProsumerParams.isWellPosed_iff {N : Type*} {T : ℕ}
    {P : ProsumerParams N T} :
    P.IsWellPosed ↔
      0 < P.bessWeight ∧ 0 < P.shiftWeight ∧ 0 < P.bessEff ∧ P.bessEff ≤ 1 ∧ 0 < P.timeStep ∧
        0 ≤ P.minSoC ∧ P.minSoC ≤ P.initSoC ∧ P.initSoC ≤ P.maxSoC ∧ 0 ≤ P.maxBessPower ∧
        0 ≤ P.maxShiftPower ∧ (∀ t : Fin T, 0 ≤ P.pvGen t) ∧ (∀ t : Fin T, 0 ≤ P.mustRunLoad t) ∧
        (∀ t : Fin T, P.minDayAheadGrid t ≤ P.maxDayAheadGrid t) ∧
        (∀ t : Fin T, P.minRealTimeGrid t ≤ P.maxRealTimeGrid t) := Iff.rfl

/-- Multi-prosumer peer-to-peer energy community with symmetric, irreflexive bilateral trading
partnerships over horizon `T`. -/
@[ext]
structure CommunityNetwork (N : Type*) (T : ℕ) where
  /-- Individual prosumer parameters indexed by `n : N`. -/
  params : N → ProsumerParams N T
  /-- Bilateral symmetry of peer-to-peer trading neighbor sets. -/
  symm_neighbors : ∀ n m : N, m ∈ (params n).neighbors ↔ n ∈ (params m).neighbors
  /-- Absence of self-loops in peer-to-peer trading neighbor sets. -/
  loopless_neighbors : ∀ n : N, n ∉ (params n).neighbors

/-- Operational and trading decision vector `(p_n^b, p_n^s, p_n^{mt}, q_n^{mt}, p_{nm})` of a
prosumer across horizon `T`. -/
@[ext]
structure ProsumerSchedule (N : Type*) (T : ℕ) where
  /-- Battery energy storage charging power schedule across periods. -/
  bessPower : Fin T → ℝ
  /-- Shiftable load consumption power schedule across periods. -/
  shiftPower : Fin T → ℝ
  /-- Day-ahead main-grid energy trade schedule across periods. -/
  dayAheadGrid : Fin T → ℝ
  /-- Real-time main-grid energy trade schedule across periods. -/
  realTimeGrid : Fin T → ℝ
  /-- Bilateral peer-to-peer energy trade schedule with each partner across periods. -/
  p2pTrade : N → Fin T → ℝ

/-- Market and bilateral price scenario `(c_p^{mt}, c̃_q^{mt}, c̃_{nm})` over horizon `T`. -/
@[ext]
structure PriceScenario (N : Type*) (T : ℕ) where
  /-- Deterministic day-ahead main-grid electricity price across periods. -/
  dayAheadPrice : Fin T → ℝ
  /-- Uncertain real-time main-grid electricity price across periods. -/
  realTimePrice : Fin T → ℝ
  /-- Uncertain bilateral peer-to-peer trading prices across partners and periods. -/
  p2pPrice : N → Fin T → ℝ

namespace ProsumerSchedule

/-- Equivalence between `ProsumerSchedule N T` and the product of its five component profiles. -/
def equivProd (N : Type*) (T : ℕ) :
    ProsumerSchedule N T ≃
      (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) × (N → Fin T → ℝ) where
  toFun z := (z.bessPower, z.shiftPower, z.dayAheadGrid, z.realTimeGrid, z.p2pTrade)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  left_inv z := by cases z; rfl
  right_inv x := by rcases x with ⟨_, _, _, _, _⟩; rfl

section AlgebraAndTopology
variable {N : Type*} {T : ℕ}
/-- Zero decision schedule with zero power and energy trades at all periods. -/
instance : Zero (ProsumerSchedule N T) := ⟨⟨0, 0, 0, 0, 0⟩⟩
/-- Pointwise addition of prosumer decision schedules. -/
instance : Add (ProsumerSchedule N T) :=
  ⟨fun z₁ z₂ ↦ ⟨z₁.bessPower + z₂.bessPower, z₁.shiftPower + z₂.shiftPower,
    z₁.dayAheadGrid + z₂.dayAheadGrid, z₁.realTimeGrid + z₂.realTimeGrid,
    z₁.p2pTrade + z₂.p2pTrade⟩⟩
/-- Pointwise negation of a prosumer decision schedule. -/
instance : Neg (ProsumerSchedule N T) :=
  ⟨fun z ↦ ⟨-z.bessPower, -z.shiftPower, -z.dayAheadGrid, -z.realTimeGrid, -z.p2pTrade⟩⟩
/-- Pointwise subtraction of prosumer decision schedules. -/
instance : Sub (ProsumerSchedule N T) :=
  ⟨fun z₁ z₂ ↦ ⟨z₁.bessPower - z₂.bessPower, z₁.shiftPower - z₂.shiftPower,
    z₁.dayAheadGrid - z₂.dayAheadGrid, z₁.realTimeGrid - z₂.realTimeGrid,
    z₁.p2pTrade - z₂.p2pTrade⟩⟩
/-- Scalar multiplication of a prosumer decision schedule by a scalar in `R`. -/
instance {R : Type*} [SMul R ℝ] : SMul R (ProsumerSchedule N T) :=
  ⟨fun c z ↦ ⟨c • z.bessPower, c • z.shiftPower, c • z.dayAheadGrid, c • z.realTimeGrid,
    c • z.p2pTrade⟩⟩
@[simp, grind =] theorem zero_bessPower : (0 : ProsumerSchedule N T).bessPower = 0 := rfl
@[simp, grind =] theorem zero_shiftPower : (0 : ProsumerSchedule N T).shiftPower = 0 := rfl
@[simp, grind =] theorem zero_dayAheadGrid : (0 : ProsumerSchedule N T).dayAheadGrid = 0 := rfl
@[simp, grind =] theorem zero_realTimeGrid : (0 : ProsumerSchedule N T).realTimeGrid = 0 := rfl
@[simp, grind =] theorem zero_p2pTrade : (0 : ProsumerSchedule N T).p2pTrade = 0 := rfl
@[simp, grind =] theorem add_bessPower (z₁ z₂ : ProsumerSchedule N T) :
    (z₁ + z₂).bessPower = z₁.bessPower + z₂.bessPower := rfl
@[simp, grind =] theorem add_shiftPower (z₁ z₂ : ProsumerSchedule N T) :
    (z₁ + z₂).shiftPower = z₁.shiftPower + z₂.shiftPower := rfl
@[simp, grind =] theorem add_dayAheadGrid (z₁ z₂ : ProsumerSchedule N T) :
    (z₁ + z₂).dayAheadGrid = z₁.dayAheadGrid + z₂.dayAheadGrid := rfl
@[simp, grind =] theorem add_realTimeGrid (z₁ z₂ : ProsumerSchedule N T) :
    (z₁ + z₂).realTimeGrid = z₁.realTimeGrid + z₂.realTimeGrid := rfl
@[simp, grind =] theorem add_p2pTrade (z₁ z₂ : ProsumerSchedule N T) :
    (z₁ + z₂).p2pTrade = z₁.p2pTrade + z₂.p2pTrade := rfl
@[simp, grind =] theorem smul_bessPower {R : Type*} [SMul R ℝ] (c : R) (z : ProsumerSchedule N T) :
    (c • z).bessPower = c • z.bessPower := rfl
@[simp, grind =] theorem smul_shiftPower {R : Type*} [SMul R ℝ] (c : R) (z : ProsumerSchedule N T) :
    (c • z).shiftPower = c • z.shiftPower := rfl
@[simp, grind =] theorem smul_dayAheadGrid {R : Type*} [SMul R ℝ] (c : R)
    (z : ProsumerSchedule N T) : (c • z).dayAheadGrid = c • z.dayAheadGrid := rfl
@[simp, grind =] theorem smul_realTimeGrid {R : Type*} [SMul R ℝ] (c : R)
    (z : ProsumerSchedule N T) : (c • z).realTimeGrid = c • z.realTimeGrid := rfl
@[simp, grind =] theorem smul_p2pTrade {R : Type*} [SMul R ℝ] (c : R) (z : ProsumerSchedule N T) :
    (c • z).p2pTrade = c • z.p2pTrade := rfl
@[simp, grind =] theorem equivProd_apply (z : ProsumerSchedule N T) :
    equivProd N T z = (z.bessPower, z.shiftPower, z.dayAheadGrid, z.realTimeGrid, z.p2pTrade) := rfl
@[simp, grind =] theorem equivProd_symm_apply
    (x : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) × (N → Fin T → ℝ)) :
    (equivProd N T).symm x = ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩ := rfl
/-- Additive commutative group structure on `ProsumerSchedule N T`. -/
instance : AddCommGroup (ProsumerSchedule N T) :=
  (equivProd N T).injective.addCommGroup _
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Real vector space structure on `ProsumerSchedule N T`. -/
instance : Module ℝ (ProsumerSchedule N T) :=
  (equivProd N T).injective.module ℝ
    { toFun := equivProd N T, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)
/-- Product topology on `ProsumerSchedule N T` induced via `ProsumerSchedule.equivProd`. -/
instance : TopologicalSpace (ProsumerSchedule N T) :=
  TopologicalSpace.induced (equivProd N T) inferInstance
end AlgebraAndTopology

/-- Real linear equivalence between `ProsumerSchedule N T` and the five-component product space. -/
def toLinearEquiv (N : Type*) (T : ℕ) :
    ProsumerSchedule N T ≃ₗ[ℝ]
      (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) × (N → Fin T → ℝ) :=
  { equivProd N T with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Homeomorphism between `ProsumerSchedule N T` and its five-component product space. -/
def homeomorphProd (N : Type*) (T : ℕ) :
    ProsumerSchedule N T ≃ₜ
      (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) × (N → Fin T → ℝ) :=
  { equivProd N T with
    continuous_toFun := continuous_induced_dom
    continuous_invFun := continuous_induced_rng.mpr continuous_id }

section Projections
variable {N : Type*} {T : ℕ}
@[simp, grind =] theorem toLinearEquiv_apply (z : ProsumerSchedule N T) :
    toLinearEquiv N T z = equivProd N T z := rfl
@[simp, grind =] theorem homeomorphProd_apply (z : ProsumerSchedule N T) :
    homeomorphProd N T z = equivProd N T z := rfl
/-- Continuity of `ProsumerSchedule.bessPower`. -/
@[fun_prop] theorem continuous_bessPower : Continuous (bessPower (N := N) (T := T)) :=
  continuous_fst.comp (homeomorphProd N T).continuous
/-- Continuity of `ProsumerSchedule.shiftPower`. -/
@[fun_prop] theorem continuous_shiftPower : Continuous (shiftPower (N := N) (T := T)) :=
  continuous_fst.comp (continuous_snd.comp (homeomorphProd N T).continuous)
/-- Continuity of `ProsumerSchedule.dayAheadGrid`. -/
@[fun_prop] theorem continuous_dayAheadGrid : Continuous (dayAheadGrid (N := N) (T := T)) :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (homeomorphProd N T).continuous))
/-- Continuity of `ProsumerSchedule.realTimeGrid`. -/
@[fun_prop] theorem continuous_realTimeGrid : Continuous (realTimeGrid (N := N) (T := T)) :=
  continuous_fst.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp (homeomorphProd N T).continuous)))
/-- Continuity of `ProsumerSchedule.p2pTrade`. -/
@[fun_prop] theorem continuous_p2pTrade : Continuous (p2pTrade (N := N) (T := T)) :=
  continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp (homeomorphProd N T).continuous)))
end Projections

end ProsumerSchedule

section Trajectories

variable {N : Type*} {T : ℕ}

/-- Continuity of a finite sum of continuous real-valued functions. -/
theorem continuous_finset_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Total peer-to-peer energy trade `∑ m ∈ neighbors, z.p2pTrade m t` at period `t`. -/
def totalP2PTrade (neighbors : Finset N) (z : ProsumerSchedule N T) (t : Fin T) : ℝ :=
  ∑ m ∈ neighbors, z.p2pTrade m t

/-- Unfolding lemma for `totalP2PTrade`. -/
theorem totalP2PTrade_def (neighbors : Finset N) (z : ProsumerSchedule N T) (t : Fin T) :
    totalP2PTrade neighbors z t = ∑ m ∈ neighbors, z.p2pTrade m t := rfl

@[simp, grind =] theorem totalP2PTrade_empty (z : ProsumerSchedule N T) (t : Fin T) :
    totalP2PTrade ∅ z t = 0 := Finset.sum_empty

@[simp, grind =] theorem totalP2PTrade_zero (neighbors : Finset N) (t : Fin T) :
    totalP2PTrade neighbors 0 t = 0 := Finset.sum_const_zero

@[simp, grind =] theorem totalP2PTrade_add (neighbors : Finset N) (z₁ z₂ : ProsumerSchedule N T)
    (t : Fin T) :
    totalP2PTrade neighbors (z₁ + z₂) t =
      totalP2PTrade neighbors z₁ t + totalP2PTrade neighbors z₂ t := Finset.sum_add_distrib

@[simp, grind =] theorem totalP2PTrade_smul (neighbors : Finset N) (c : ℝ)
    (z : ProsumerSchedule N T) (t : Fin T) :
    totalP2PTrade neighbors (c • z) t = c * totalP2PTrade neighbors z t := by
  simp [totalP2PTrade_def, Finset.mul_sum]

/-- Continuity of `totalP2PTrade neighbors · t`. -/
@[fun_prop] theorem continuous_totalP2PTrade (neighbors : Finset N) (t : Fin T) :
    Continuous (fun z : ProsumerSchedule N T ↦ totalP2PTrade neighbors z t) :=
  continuous_finset_sum neighbors fun _ _ ↦ by fun_prop

private lemma sum_lt_succ (v : Fin T → ℝ) (t : Fin T) :
    (∑ s : Fin T with s.val < t.succ.val, v s) =
      v t + ∑ s : Fin T with s.val < t.castSucc.val, v s := by
  have hflt : Finset.univ.filter (fun s : Fin T ↦ s.val < t.succ.val) =
      insert t (Finset.univ.filter (fun s : Fin T ↦ s.val < t.castSucc.val)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.val_castSucc, Fin.ext_iff]
    omega
  have hmem : t ∉ Finset.univ.filter (fun s : Fin T ↦ s.val < t.castSucc.val) := by
    simp [Fin.val_castSucc]
  rw [hflt, Finset.sum_insert hmem]

/-- Battery state-of-charge (SoC) trajectory `e_n : Fin (T + 1) → ℝ` induced by charging power
schedule `pB`, starting at `P.initSoC` and evolving with charging efficiency `P.bessEff`. -/
def bessSoC (P : ProsumerParams N T) (pB : Fin T → ℝ) (k : Fin (T + 1)) : ℝ :=
  P.initSoC + P.bessEff * ∑ s : Fin T with s.val < k.val, pB s

/-- Unfolding lemma for `bessSoC`. -/
theorem bessSoC_def (P : ProsumerParams N T) (pB : Fin T → ℝ) (k : Fin (T + 1)) :
    bessSoC P pB k = P.initSoC + P.bessEff * ∑ s : Fin T with s.val < k.val, pB s := rfl

@[simp, grind =] theorem bessSoC_zero (P : ProsumerParams N T) (pB : Fin T → ℝ) :
    bessSoC P pB 0 = P.initSoC := by simp [bessSoC_def]

/-- One-step battery state-of-charge recursion `e_{n,t+1} = e_{n,t} + η_n p_{n,t}^b`. -/
@[simp, grind =] theorem bessSoC_castSucc_succ (P : ProsumerParams N T) (pB : Fin T → ℝ)
    (t : Fin T) : bessSoC P pB t.succ = bessSoC P pB t.castSucc + P.bessEff * pB t := by
  rw [bessSoC_def, bessSoC_def, sum_lt_succ]; ring

/-- Terminal battery state-of-charge at `Fin.last T`. -/
theorem bessSoC_last (P : ProsumerParams N T) (pB : Fin T → ℝ) :
    bessSoC P pB (Fin.last T) = P.initSoC + P.bessEff * ∑ t : Fin T, pB t := by simp [bessSoC_def]

/-- Affineness of `bessSoC P · k` under affine combinations `a + b = 1`. -/
theorem bessSoC_affine (P : ProsumerParams N T) {a b : ℝ} (hab : a + b = 1) (pB₁ pB₂ : Fin T → ℝ)
    (k : Fin (T + 1)) :
    bessSoC P (a • pB₁ + b • pB₂) k = a * bessSoC P pB₁ k + b * bessSoC P pB₂ k := by
  simp only [bessSoC_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  nth_rw 1 [← one_mul P.initSoC]; rw [← hab]; ring

/-- Monotonicity of `bessSoC P · k` with respect to charging power when `0 ≤ P.bessEff`. -/
theorem bessSoC_mono {P : ProsumerParams N T} (hη : 0 ≤ P.bessEff) {pB₁ pB₂ : Fin T → ℝ}
    (hle : pB₁ ≤ pB₂) (k : Fin (T + 1)) : bessSoC P pB₁ k ≤ bessSoC P pB₂ k :=
  add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hle s) hη) P.initSoC

/-- Continuity of `bessSoC P · k`. -/
@[fun_prop] theorem continuous_bessSoC (P : ProsumerParams N T) (k : Fin (T + 1)) :
    Continuous (fun pB : Fin T → ℝ ↦ bessSoC P pB k) :=
  continuous_const.add (continuous_const.mul (continuous_finset_sum _ fun s _ ↦ continuous_apply s))

/-- Shiftable-load cumulative energy shift trajectory `s_n : Fin (T + 1) → ℝ`, starting at
`P.initShiftState` and accumulating deviations `pS t - P.desiredShiftLoad t`. -/
def shiftState (P : ProsumerParams N T) (pS : Fin T → ℝ) (k : Fin (T + 1)) : ℝ :=
  P.initShiftState + ∑ s : Fin T with s.val < k.val, (pS s - P.desiredShiftLoad s)

/-- Unfolding lemma for `shiftState`. -/
theorem shiftState_def (P : ProsumerParams N T) (pS : Fin T → ℝ) (k : Fin (T + 1)) :
    shiftState P pS k =
      P.initShiftState + ∑ s : Fin T with s.val < k.val, (pS s - P.desiredShiftLoad s) := rfl

@[simp, grind =] theorem shiftState_zero (P : ProsumerParams N T) (pS : Fin T → ℝ) :
    shiftState P pS 0 = P.initShiftState := by simp [shiftState_def]

/-- One-step shiftable-load shift-state recursion
`s_{n,t+1} = s_{n,t} + (p_{n,t}^s - p_{n,t}^{s,r})`. -/
@[simp, grind =] theorem shiftState_succ (P : ProsumerParams N T) (pS : Fin T → ℝ) (t : Fin T) :
    shiftState P pS t.succ = shiftState P pS t.castSucc + (pS t - P.desiredShiftLoad t) := by
  rw [shiftState_def, shiftState_def, sum_lt_succ]; ring

/-- Terminal shiftable-load cumulative shift state at `Fin.last T`. -/
theorem shiftState_last (P : ProsumerParams N T) (pS : Fin T → ℝ) :
    shiftState P pS (Fin.last T) =
      P.initShiftState + ∑ t : Fin T, (pS t - P.desiredShiftLoad t) := by simp [shiftState_def]

@[simp, grind =] theorem shiftState_desiredShiftLoad (P : ProsumerParams N T) (k : Fin (T + 1)) :
    shiftState P P.desiredShiftLoad k = P.initShiftState := by simp [shiftState_def]

/-- Affineness of `shiftState P · k` under affine combinations `a + b = 1`. -/
theorem shiftState_affine (P : ProsumerParams N T) {a b : ℝ} (hab : a + b = 1)
    (pS₁ pS₂ : Fin T → ℝ) (k : Fin (T + 1)) :
    shiftState P (a • pS₁ + b • pS₂) k = a * shiftState P pS₁ k + b * shiftState P pS₂ k := by
  calc shiftState P (a • pS₁ + b • pS₂) k
      = (a + b) * P.initShiftState + ∑ s : Fin T with s.val < k.val,
          (a * (pS₁ s - P.desiredShiftLoad s) + b * (pS₂ s - P.desiredShiftLoad s)) := by
        rw [shiftState_def]; congr 1; · rw [hab, one_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nth_rw 1 [← one_mul (P.desiredShiftLoad s)]; rw [← hab]; ring
    _ = a * shiftState P pS₁ k + b * shiftState P pS₂ k := by
        simp only [shiftState_def, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Continuity of `shiftState P · k`. -/
@[fun_prop] theorem continuous_shiftState (P : ProsumerParams N T) (k : Fin (T + 1)) :
    Continuous (fun pS : Fin T → ℝ ↦ shiftState P pS k) :=
  continuous_const.add
    (continuous_finset_sum _ fun s _ ↦ (continuous_apply s).sub continuous_const)

/-- Terminal shift-state conservation: if `pS` and `P.desiredShiftLoad` both deliver
`P.totalShiftEnergy` with `P.timeStep ≠ 0`, `shiftState P pS (Fin.last T) = P.initShiftState`. -/
theorem shiftState_last_eq_initShiftState {P : ProsumerParams N T} {pS : Fin T → ℝ}
    (hpS : ∑ t : Fin T, pS t * P.timeStep = P.totalShiftEnergy)
    (href : ∑ t : Fin T, P.desiredShiftLoad t * P.timeStep = P.totalShiftEnergy)
    (hΔ : P.timeStep ≠ 0) : shiftState P pS (Fin.last T) = P.initShiftState := by
  rw [shiftState_last]
  have hmul : (∑ t : Fin T, (pS t - P.desiredShiftLoad t)) * P.timeStep = 0 := by
    rw [Finset.sum_mul]; simp only [sub_mul, Finset.sum_sub_distrib, hpS, href, sub_self]
  linarith [(mul_eq_zero.mp hmul).resolve_right hΔ]
end Trajectories

noncomputable section Costs
variable {N : Type*} {T : ℕ}
/-- Quadratic battery degradation cost `α_n^b ‖p_n^b‖_2^2` on `EuclideanSpace ℝ (Fin T)`. -/
def bessDegradationCost (P : ProsumerParams N T) (pB : Fin T → ℝ) : ℝ :=
  P.bessWeight * ‖(WithLp.toLp 2 pB : EuclideanSpace ℝ (Fin T))‖ ^ 2

/-- Unfolding lemma for `bessDegradationCost`. -/
theorem bessDegradationCost_def (P : ProsumerParams N T) (pB : Fin T → ℝ) :
    bessDegradationCost P pB =
      P.bessWeight * ‖(WithLp.toLp 2 pB : EuclideanSpace ℝ (Fin T))‖ ^ 2 := rfl

/-- Coordinate-sum form of `bessDegradationCost`. -/
theorem bessDegradationCost_eq_sum (P : ProsumerParams N T) (pB : Fin T → ℝ) :
    bessDegradationCost P pB = P.bessWeight * ∑ t : Fin T, (pB t) ^ 2 := by
  simp [bessDegradationCost_def, EuclideanSpace.real_norm_sq_eq]

@[simp, grind =] theorem bessDegradationCost_zero (P : ProsumerParams N T) :
    bessDegradationCost P 0 = 0 := by simp [bessDegradationCost_eq_sum]

/-- Nonnegativity of `bessDegradationCost` when `0 ≤ P.bessWeight`. -/
theorem bessDegradationCost_nonneg {P : ProsumerParams N T} (hb : 0 ≤ P.bessWeight)
    (pB : Fin T → ℝ) : 0 ≤ bessDegradationCost P pB := mul_nonneg hb (sq_nonneg _)

/-- Quadratic shiftable-load discomfort cost `α_n^s ‖s_n‖_2^2` on `EuclideanSpace ℝ (Fin T)`. -/
def shiftDiscomfortCost (P : ProsumerParams N T) (pS : Fin T → ℝ) : ℝ :=
  P.shiftWeight *
    ‖(WithLp.toLp 2 (fun t : Fin T ↦ shiftState P pS t.succ) : EuclideanSpace ℝ (Fin T))‖ ^ 2

/-- Unfolding lemma for `shiftDiscomfortCost`. -/
theorem shiftDiscomfortCost_def (P : ProsumerParams N T) (pS : Fin T → ℝ) :
    shiftDiscomfortCost P pS = P.shiftWeight *
      ‖(WithLp.toLp 2 (fun t : Fin T ↦ shiftState P pS t.succ) : EuclideanSpace ℝ (Fin T))‖ ^ 2 :=
  rfl

/-- Coordinate-sum form of `shiftDiscomfortCost`. -/
theorem shiftDiscomfortCost_eq_sum (P : ProsumerParams N T) (pS : Fin T → ℝ) :
    shiftDiscomfortCost P pS = P.shiftWeight * ∑ t : Fin T, (shiftState P pS t.succ) ^ 2 := by
  simp [shiftDiscomfortCost_def, EuclideanSpace.real_norm_sq_eq]

/-- Nonnegativity of `shiftDiscomfortCost` when `0 ≤ P.shiftWeight`. -/
theorem shiftDiscomfortCost_nonneg {P : ProsumerParams N T} (hs : 0 ≤ P.shiftWeight)
    (pS : Fin T → ℝ) : 0 ≤ shiftDiscomfortCost P pS := mul_nonneg hs (sq_nonneg _)

/-- For `P.initShiftState = 0` and `0 < P.shiftWeight`, discomfort cost vanishes iff
`pS = P.desiredShiftLoad`. -/
theorem shiftDiscomfortCost_eq_zero_iff {P : ProsumerParams N T} (hs : 0 < P.shiftWeight)
    (hinit : P.initShiftState = 0) {pS : Fin T → ℝ} :
    shiftDiscomfortCost P pS = 0 ↔ pS = P.desiredShiftLoad := by
  rw [shiftDiscomfortCost_def, mul_eq_zero, or_iff_right hs.ne', sq_eq_zero_iff, norm_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ext t; simp [hinit]⟩
  have hsucc : ∀ t : Fin T, shiftState P pS t.succ = 0 := fun t ↦
    congr_fun (congr_arg WithLp.ofLp h) t
  have hcast : ∀ t : Fin T, shiftState P pS t.castSucc = 0 := by
    rintro ⟨_ | m, hk⟩
    · change shiftState P pS 0 = 0; rw [shiftState_zero, hinit]
    · exact hsucc ⟨m, Nat.lt_of_succ_lt hk⟩
  ext t; have hstep := hsucc t
  rwa [shiftState_succ, hcast t, zero_add, sub_eq_zero] at hstep

/-- Energy trading cost across day-ahead grid, real-time grid, and bilateral P2P partners. -/
def energyTradingCost (neighbors : Finset N) (Y : PriceScenario N T)
    (z : ProsumerSchedule N T) : ℝ :=
  (Y.dayAheadPrice ⬝ᵥ z.dayAheadGrid) + (Y.realTimePrice ⬝ᵥ z.realTimeGrid) +
    ∑ m ∈ neighbors, (Y.p2pPrice m ⬝ᵥ z.p2pTrade m)

/-- Unfolding lemma for `energyTradingCost`. -/
theorem energyTradingCost_def (neighbors : Finset N) (Y : PriceScenario N T)
    (z : ProsumerSchedule N T) : energyTradingCost neighbors Y z =
      (Y.dayAheadPrice ⬝ᵥ z.dayAheadGrid) + (Y.realTimePrice ⬝ᵥ z.realTimeGrid) +
        ∑ m ∈ neighbors, (Y.p2pPrice m ⬝ᵥ z.p2pTrade m) := rfl

/-- Coordinate-sum form of `energyTradingCost`. -/
theorem energyTradingCost_eq_sum (neighbors : Finset N) (Y : PriceScenario N T)
    (z : ProsumerSchedule N T) : energyTradingCost neighbors Y z =
      (∑ t : Fin T, Y.dayAheadPrice t * z.dayAheadGrid t) +
        (∑ t : Fin T, Y.realTimePrice t * z.realTimeGrid t) +
        ∑ m ∈ neighbors, ∑ t : Fin T, Y.p2pPrice m t * z.p2pTrade m t := rfl

@[simp, grind =] theorem energyTradingCost_zero (neighbors : Finset N) (Y : PriceScenario N T) :
    energyTradingCost neighbors Y 0 = 0 := by simp [energyTradingCost_def]

@[simp, grind =] theorem energyTradingCost_add (neighbors : Finset N) (Y : PriceScenario N T)
    (z₁ z₂ : ProsumerSchedule N T) :
    energyTradingCost neighbors Y (z₁ + z₂) =
      energyTradingCost neighbors Y z₁ + energyTradingCost neighbors Y z₂ := by
  simp only [energyTradingCost_def, ProsumerSchedule.add_dayAheadGrid,
    ProsumerSchedule.add_realTimeGrid, ProsumerSchedule.add_p2pTrade, Pi.add_apply, dotProduct_add,
    Finset.sum_add_distrib]
  ring

@[simp, grind =] theorem energyTradingCost_smul (neighbors : Finset N) (Y : PriceScenario N T)
    (c : ℝ) (z : ProsumerSchedule N T) :
    energyTradingCost neighbors Y (c • z) = c * energyTradingCost neighbors Y z := by
  simp only [energyTradingCost_def, ProsumerSchedule.smul_dayAheadGrid,
    ProsumerSchedule.smul_realTimeGrid, ProsumerSchedule.smul_p2pTrade, Pi.smul_apply,
    dotProduct_smul, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Total single-prosumer operational and trading objective `C(z_n; Y_n)`. -/
def prosumerTotalCost (P : ProsumerParams N T) (Y : PriceScenario N T)
    (z : ProsumerSchedule N T) : ℝ :=
  energyTradingCost P.neighbors Y z + bessDegradationCost P z.bessPower +
    shiftDiscomfortCost P z.shiftPower

/-- Unfolding lemma for `prosumerTotalCost`. -/
theorem prosumerTotalCost_def (P : ProsumerParams N T) (Y : PriceScenario N T)
    (z : ProsumerSchedule N T) : prosumerTotalCost P Y z =
      energyTradingCost P.neighbors Y z + bessDegradationCost P z.bessPower +
        shiftDiscomfortCost P z.shiftPower := rfl

/-- Aggregate social operational and trading cost across a finite community `N`. -/
def communityTotalCost [Fintype N] (P : N → ProsumerParams N T) (Y : N → PriceScenario N T)
    (z : N → ProsumerSchedule N T) : ℝ := ∑ n : N, prosumerTotalCost (P n) (Y n) (z n)

/-- Unfolding lemma for `communityTotalCost`. -/
theorem communityTotalCost_def [Fintype N] (P : N → ProsumerParams N T)
    (Y : N → PriceScenario N T) (z : N → ProsumerSchedule N T) :
    communityTotalCost P Y z = ∑ n : N, prosumerTotalCost (P n) (Y n) (z n) := rfl
end Costs

section Feasibility
variable {N : Type*} {T : ℕ}
/-- Nodal prosumer power balance at every period `t : Fin T`. -/
def IsPowerBalanced (P : ProsumerParams N T) (z : ProsumerSchedule N T) : Prop :=
  ∀ t : Fin T, z.dayAheadGrid t + z.realTimeGrid t + P.pvGen t + totalP2PTrade P.neighbors z t =
    P.mustRunLoad t + z.bessPower t + z.shiftPower t

@[simp, grind =] theorem isPowerBalanced_iff {P : ProsumerParams N T} {z : ProsumerSchedule N T} :
    IsPowerBalanced P z ↔ ∀ t : Fin T,
      z.dayAheadGrid t + z.realTimeGrid t + P.pvGen t + totalP2PTrade P.neighbors z t =
        P.mustRunLoad t + z.bessPower t + z.shiftPower t := Iff.rfl

/-- Battery storage state-of-charge and charging power bounds across all periods. -/
def IsBessFeasible (P : ProsumerParams N T) (pB : Fin T → ℝ) : Prop :=
  (∀ t : Fin T, P.minSoC ≤ bessSoC P pB t.succ ∧ bessSoC P pB t.succ ≤ P.maxSoC) ∧
    (∀ t : Fin T, 0 ≤ pB t ∧ pB t ≤ P.maxBessPower)

@[simp, grind =] theorem isBessFeasible_iff {P : ProsumerParams N T} {pB : Fin T → ℝ} :
    IsBessFeasible P pB ↔
      (∀ t : Fin T, P.minSoC ≤ bessSoC P pB t.succ ∧ bessSoC P pB t.succ ≤ P.maxSoC) ∧
        (∀ t : Fin T, 0 ≤ pB t ∧ pB t ≤ P.maxBessPower) := Iff.rfl

/-- Shiftable-load total horizon energy requirement and per-period power bounds. -/
def IsShiftFeasible (P : ProsumerParams N T) (pS : Fin T → ℝ) : Prop :=
  (∑ t : Fin T, pS t * P.timeStep = P.totalShiftEnergy) ∧
    (∀ t : Fin T, -P.maxShiftPower ≤ pS t ∧ pS t ≤ P.maxShiftPower)

@[simp, grind =] theorem isShiftFeasible_iff {P : ProsumerParams N T} {pS : Fin T → ℝ} :
    IsShiftFeasible P pS ↔ (∑ t : Fin T, pS t * P.timeStep = P.totalShiftEnergy) ∧
      (∀ t : Fin T, -P.maxShiftPower ≤ pS t ∧ pS t ≤ P.maxShiftPower) := Iff.rfl

/-- General split charge/discharge anti-arbitrage condition for all `m ∈ P.neighbors`. -/
def IsSplitNoArbitrage (P : ProsumerParams N T) (pCharge pDischarge : Fin T → ℝ)
    (z : ProsumerSchedule N T) : Prop :=
  ∀ m ∈ P.neighbors, ∀ t : Fin T,
    -P.pvGen t - pDischarge t ≤ z.p2pTrade m t ∧ z.p2pTrade m t ≤ pCharge t + z.shiftPower t

@[simp, grind =] theorem isSplitNoArbitrage_iff {P : ProsumerParams N T}
    {pCharge pDischarge : Fin T → ℝ} {z : ProsumerSchedule N T} :
    IsSplitNoArbitrage P pCharge pDischarge z ↔ ∀ m ∈ P.neighbors, ∀ t : Fin T,
      -P.pvGen t - pDischarge t ≤ z.p2pTrade m t ∧
        z.p2pTrade m t ≤ pCharge t + z.shiftPower t := Iff.rfl

/-- Single-variable BESS anti-arbitrage condition `-p_n^g ≤ p_{nm} ≤ p_n^b + p_n^s` on neighbors. -/
def IsNoArbitrage (P : ProsumerParams N T) (z : ProsumerSchedule N T) : Prop :=
  ∀ m ∈ P.neighbors, ∀ t : Fin T,
    -P.pvGen t ≤ z.p2pTrade m t ∧ z.p2pTrade m t ≤ z.bessPower t + z.shiftPower t

@[simp, grind =] theorem isNoArbitrage_iff {P : ProsumerParams N T} {z : ProsumerSchedule N T} :
    IsNoArbitrage P z ↔ ∀ m ∈ P.neighbors, ∀ t : Fin T,
      -P.pvGen t ≤ z.p2pTrade m t ∧ z.p2pTrade m t ≤ z.bessPower t + z.shiftPower t := Iff.rfl

/-- At zero discharging power `pDischarge = 0` and `pCharge = z.bessPower`, `IsSplitNoArbitrage`
reduces to `IsNoArbitrage`. -/
theorem isSplitNoArbitrage_zero_iff {P : ProsumerParams N T} {z : ProsumerSchedule N T} :
    IsSplitNoArbitrage P z.bessPower 0 z ↔ IsNoArbitrage P z := by
  simp [IsSplitNoArbitrage, IsNoArbitrage]

/-- Bilateral peer-to-peer line capacity bound `-maxP2PTrade ≤ p_{nm}(t) ≤ maxP2PTrade`. -/
def IsP2PCapacityBounded (maxP2PTrade : ℝ) (neighbors : Finset N)
    (z : ProsumerSchedule N T) : Prop :=
  ∀ m ∈ neighbors, ∀ t : Fin T, -maxP2PTrade ≤ z.p2pTrade m t ∧ z.p2pTrade m t ≤ maxP2PTrade

@[simp, grind =] theorem isP2PCapacityBounded_iff {maxP2PTrade : ℝ} {neighbors : Finset N}
    {z : ProsumerSchedule N T} :
    IsP2PCapacityBounded maxP2PTrade neighbors z ↔
      ∀ m ∈ neighbors, ∀ t : Fin T,
        -maxP2PTrade ≤ z.p2pTrade m t ∧ z.p2pTrade m t ≤ maxP2PTrade := Iff.rfl

/-- Main-grid day-ahead and real-time exchange bounds and zero P2P trade with non-neighbors. -/
def IsGridBounded (P : ProsumerParams N T) (z : ProsumerSchedule N T) : Prop :=
  (∀ t : Fin T, P.minDayAheadGrid t ≤ z.dayAheadGrid t ∧ z.dayAheadGrid t ≤ P.maxDayAheadGrid t) ∧
    (∀ t : Fin T, P.minRealTimeGrid t ≤ z.realTimeGrid t ∧
      z.realTimeGrid t ≤ P.maxRealTimeGrid t) ∧
    (∀ m ∉ P.neighbors, z.p2pTrade m = 0)

@[simp, grind =] theorem isGridBounded_iff {P : ProsumerParams N T} {z : ProsumerSchedule N T} :
    IsGridBounded P z ↔
      (∀ t : Fin T, P.minDayAheadGrid t ≤ z.dayAheadGrid t ∧
          z.dayAheadGrid t ≤ P.maxDayAheadGrid t) ∧
        (∀ t : Fin T, P.minRealTimeGrid t ≤ z.realTimeGrid t ∧
          z.realTimeGrid t ≤ P.maxRealTimeGrid t) ∧
        (∀ m ∉ P.neighbors, z.p2pTrade m = 0) := Iff.rfl

/-- Complete local feasibility predicate for a single prosumer's decentralized decision problem. -/
def IsProsumerFeasible (P : ProsumerParams N T) (z : ProsumerSchedule N T) : Prop :=
  IsPowerBalanced P z ∧ IsBessFeasible P z.bessPower ∧ IsShiftFeasible P z.shiftPower ∧
    IsNoArbitrage P z ∧ IsGridBounded P z

@[simp, grind =] theorem isProsumerFeasible_iff {P : ProsumerParams N T}
    {z : ProsumerSchedule N T} :
    IsProsumerFeasible P z ↔ IsPowerBalanced P z ∧ IsBessFeasible P z.bessPower ∧
      IsShiftFeasible P z.shiftPower ∧ IsNoArbitrage P z ∧ IsGridBounded P z := Iff.rfl

/-- Local feasible decision set `{z | IsProsumerFeasible P z}` of a single prosumer. -/
def localFeasibleSet (P : ProsumerParams N T) : Set (ProsumerSchedule N T) :=
  {z | IsProsumerFeasible P z}

@[simp, grind =] theorem mem_localFeasibleSet_iff {P : ProsumerParams N T}
    {z : ProsumerSchedule N T} : z ∈ localFeasibleSet P ↔ IsProsumerFeasible P z := Iff.rfl

/-- Bilateral peer-to-peer reciprocity condition `p_{nm}(t) + p_{mn}(t) = 0` on neighbors. -/
def IsReciprocalTrade (P : N → ProsumerParams N T) (z : N → ProsumerSchedule N T) : Prop :=
  ∀ n : N, ∀ m ∈ (P n).neighbors, ∀ t : Fin T, (z n).p2pTrade m t + (z m).p2pTrade n t = 0

@[simp, grind =] theorem isReciprocalTrade_iff {P : N → ProsumerParams N T}
    {z : N → ProsumerSchedule N T} :
    IsReciprocalTrade P z ↔ ∀ n : N, ∀ m ∈ (P n).neighbors, ∀ t : Fin T,
      (z n).p2pTrade m t + (z m).p2pTrade n t = 0 := Iff.rfl

/-- Coupled community-wide feasible schedule set combining local feasibility and reciprocity. -/
def coupledFeasibleSet (P : N → ProsumerParams N T) : Set (N → ProsumerSchedule N T) :=
  {z | (∀ n : N, z n ∈ localFeasibleSet (P n)) ∧ IsReciprocalTrade P z}

@[simp, grind =] theorem mem_coupledFeasibleSet_iff {P : N → ProsumerParams N T}
    {z : N → ProsumerSchedule N T} :
    z ∈ coupledFeasibleSet P ↔
      (∀ n : N, z n ∈ localFeasibleSet (P n)) ∧ IsReciprocalTrade P z := Iff.rfl
end Feasibility

end Papers.arxiv_2409_00493
