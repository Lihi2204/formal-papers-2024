module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaike van Twiller, Agnieszka Sivertsen,
   Rune M. Jensen, Kent H. Andersen, "An Efficient Integer Programming Model for Solving the
   Master Planning Problem of Container Vessel Stowage", arXiv:2408.08224,
   https://arxiv.org/abs/2408.08224v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08224.AllocationModel

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Template Planning 0-1 Integer Programming Model

Formalizes the 0-1 integer programming (IP) template planning model for paired block stowage in
the multi-port Master Planning Problem from `arXiv:2408.08224v1` (Section 4.3), together with its
leg-span objective identity, zero-demand irredundancy pruning, and capacity-aggregation bridge
from the allocation planning MIP model.

## Main declarations

- `Papers.arxiv_2408_08224.TemplatePlan`: binary decision variables $x^k_{i,j} \in \{0, 1\}$
  indicating whether block $k$ is assigned to transport $(i, j)$.
- `Papers.arxiv_2408_08224.templateObjective`, `templateObjective_eq_sum_legSpan`: objective
  `\label{obj}` minimizing total onboard block-legs used and its leg-span reformulation.
- `Papers.arxiv_2408_08224.SatisfiesUniqueTemplate`, `SatisfiesLinkTemplate`,
  `SatisfiesVolumeTemplate`, `SatisfiesReeferTemplate`, `SatisfiesWeightTemplate`,
  `SatisfiesMakespanTemplate`, `SatisfiesTrimTemplate`, `SatisfiesBendingTemplate`,
  `IsFeasibleTemplate`: constraints `\label{unique}`--`\label{bending}` and full feasibility.
- `Papers.arxiv_2408_08224.IsIrredundantTemplate`, `TemplatePlan.pruneZeroDemand`,
  `TemplatePlan.templateObjective_pruneZeroDemand_le`: zero-demand assignment pruning showing
  that setting $x^k_{i,j} = 0$ on zero-demand transports preserves uniqueness, linking, crane
  makespan, and zero-weight hydrostatic bounds while never increasing the objective value.
- `Papers.arxiv_2408_08224.allocation_satisfies_template_capacities`: capacity-aggregation
  bridge showing that any allocation plan meeting total demand and per-block capacities induces a
  template plan satisfying the aggregate TEU, reefer, and weight constraints.

## Source correspondence

- `sections/04_model.tex` (`\label{sec:template}`,
  `\label{obj}`--`\label{bending}`): Template 0-1 IP formulation and full-block-load
  approximations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_08224

/-! ### Decision Variables and Objective (`obj`) -/

/-- Decision variables of the template planning 0-1 IP model: binary indicators
$x^k_{i,j} \in \{0, 1\}$ assigning each block $k$ to at most one POD per leg. -/
@[ext]
structure TemplatePlan (n m : ℕ) (hc : Fin m → ℕ) : Type where
  /-- Binary indicator $x^k_{i,j} \in \{0, 1\}$ that block $k$ is used for transport $(i, j)$. -/
  useBlock : Block m hc → Transport n → Bool

/-- Project an `AllocationPlan` onto its binary block-assignment `TemplatePlan`. -/
def AllocationPlan.toTemplatePlan {n m : ℕ} {hc : Fin m → ℕ}
    (sol : AllocationPlan n m hc) : TemplatePlan n m hc where
  useBlock := sol.useBlock

/-- Objective function of the template planning model: total active block-legs summed over all
ports $p \in P$ and onboard transports $(i, j) \in \mathrm{TR}^{\mathrm{OB}}_p$. -/
def templateObjective {n m : ℕ} (inst : MPPInstance n m)
    (sol : TemplatePlan n m inst.hatchCovers) : ℝ :=
  ∑ p : Fin (n + 1), ∑ _tr ∈ onboardTransports n p, ∑ b : Fin m,
    ∑ k : Fin (inst.hatchCovers b - 1), boolToReal (sol.useBlock ⟨b, k⟩ _tr)

/-- Definitional unfolding of `templateObjective`. -/
lemma templateObjective_def {n m : ℕ} (inst : MPPInstance n m)
    (sol : TemplatePlan n m inst.hatchCovers) :
    templateObjective inst sol =
      ∑ p : Fin (n + 1), ∑ tr ∈ onboardTransports n p, ∑ b : Fin m,
        ∑ k : Fin (inst.hatchCovers b - 1), boolToReal (sol.useBlock ⟨b, k⟩ tr) := rfl

/-- Projecting an `AllocationPlan` to its `TemplatePlan` preserves the objective value. -/
@[simp, grind =]
lemma templateObjective_toTemplatePlan {n m : ℕ} (inst : MPPInstance n m)
    (sol : AllocationPlan n m inst.hatchCovers) :
    templateObjective inst sol.toTemplatePlan = allocObjective inst sol := rfl

/-- Leg-span reformulation of `templateObjective`: total onboard block-legs equal
$\sum_{(i,j) \in \mathrm{TR}} (j - i) \sum_{b \in B} \sum_{k \in \mathrm{BL}_b} x^{(b,k)}_{i,j}$.
-/
theorem templateObjective_eq_sum_legSpan {n m : ℕ} (inst : MPPInstance n m)
    (sol : TemplatePlan n m inst.hatchCovers) :
    templateObjective inst sol =
      ∑ tr : Transport n, ((tr.1.2.1 - tr.1.1.1 : ℕ) : ℝ) *
        ∑ b : Fin m, ∑ k : Fin (inst.hatchCovers b - 1), boolToReal (sol.useBlock ⟨b, k⟩ tr) := by
  rw [templateObjective_def, sum_onboardTransports_eq_sum_legSpan]
  refine Finset.sum_congr rfl fun tr _ ↦ ?_
  rw [nsmul_eq_mul]

/-! ### Constraints (`unique` through `bending`) -/

section Constraints

variable {n m : ℕ} (inst : MPPInstance n m) (sol : TemplatePlan n m inst.hatchCovers)

/-- Uniqueness constraint: at each departure port $p \in P^{n-1}_0$, each block $(b, k)$ can be
assigned to at most one POD $j \in P^n_{p+1}$:
$\sum_{tr \in \mathrm{TR}^L_p} x^{(b,k)}_{tr} \le 1$. -/
def SatisfiesUniqueTemplate : Prop :=
  ∀ (p : Fin (n + 1)), p.1 ≤ n - 1 → ∀ (b : Fin m) (k : Fin (inst.hatchCovers b - 1)),
    ∑ tr ∈ loadTransports n p, boolToReal (sol.useBlock ⟨b, k⟩ tr) ≤ 1

/-- Big-$M$ demand linking constraint requiring at least one active block for transport $(i, j)$
whenever $\sum_{l \in \mathrm{CL}} V_l (D^l_{i,j} + R^l_{i,j}) > 0$. -/
def SatisfiesLinkTemplate : Prop :=
  ∀ tr : Transport n,
    (∑ l : CargoLength,
      CargoLength.teuVolume l * ((inst.regDemand tr l + inst.reeferDemand tr l : ℕ) : ℝ)) ≤
      inst.bigM * ∑ b : Fin m, ∑ k : Fin (inst.hatchCovers b - 1),
        boolToReal (sol.useBlock ⟨b, k⟩ tr)

/-- Aggregate onboard TEU capacity constraint across active blocks at every port $p \in P$. -/
def SatisfiesVolumeTemplate : Prop :=
  ∀ p : Fin (n + 1),
    (∑ tr ∈ onboardTransports n p, ∑ l : CargoLength,
      CargoLength.teuVolume l * ((inst.regDemand tr l + inst.reeferDemand tr l : ℕ) : ℝ)) ≤
      ∑ b : Fin m, ∑ k : Fin (inst.hatchCovers b - 1),
        inst.volCap ⟨b, k⟩ *
          ∑ tr ∈ onboardTransports n p, boolToReal (sol.useBlock ⟨b, k⟩ tr)

/-- Aggregate onboard reefer plug capacity constraint across active blocks at every port $p \in P$.
-/
def SatisfiesReeferTemplate : Prop :=
  ∀ p : Fin (n + 1),
    (∑ tr ∈ onboardTransports n p, ∑ l : CargoLength, (inst.reeferDemand tr l : ℝ)) ≤
      ∑ b : Fin m, ∑ k : Fin (inst.hatchCovers b - 1),
        inst.reeferCap ⟨b, k⟩ *
          ∑ tr ∈ onboardTransports n p, boolToReal (sol.useBlock ⟨b, k⟩ tr)

/-- Aggregate onboard weight capacity constraint across active blocks at every port $p \in P$. -/
def SatisfiesWeightTemplate : Prop :=
  ∀ p : Fin (n + 1),
    (∑ tr ∈ onboardTransports n p,
      inst.avgWeight tr *
        ∑ l : CargoLength, ((inst.regDemand tr l + inst.reeferDemand tr l : ℕ) : ℝ)) ≤
      ∑ b : Fin m, ∑ k : Fin (inst.hatchCovers b - 1),
        inst.weightCap ⟨b, k⟩ *
          ∑ tr ∈ onboardTransports n p, boolToReal (sol.useBlock ⟨b, k⟩ tr)

/-- Estimated crane workload $\hat{O}^k = C^k_V / 1.5$ constraint summed over adjacent bay pairs
$b' = (b_1, b_2) \in B'$ at intermediate ports $p \in P^{n-1}_1$. -/
noncomputable def SatisfiesMakespanTemplate : Prop :=
  ∀ (p : Fin (n + 1)), 1 ≤ p.1 → p.1 ≤ n - 1 → ∀ bp ∈ adjacentBayPairs m,
    ((∑ k : Fin (inst.hatchCovers bp.1 - 1), ∑ tr ∈ moveTransports n p,
        inst.estCraneOps ⟨bp.1, k⟩ * boolToReal (sol.useBlock ⟨bp.1, k⟩ tr)) +
      ∑ k : Fin (inst.hatchCovers bp.2 - 1), ∑ tr ∈ moveTransports n p,
        inst.estCraneOps ⟨bp.2, k⟩ * boolToReal (sol.useBlock ⟨bp.2, k⟩ tr)) ≤
      inst.maxCraneMakespan p

/-- Full-block-load approximated longitudinal centre of gravity (LCG) bounds at every load port
$p \in \mathrm{LP}^{n-1}_1$. -/
def SatisfiesTrimTemplate : Prop :=
  ∀ p ∈ inst.loadPorts,
    inst.lcgLower p ≤
      (∑ b : Fin m, inst.bayMidPos b * ∑ k : Fin (inst.hatchCovers b - 1),
        ∑ tr ∈ onboardTransports n p,
          inst.avgWeight tr * inst.volCap ⟨b, k⟩ * boolToReal (sol.useBlock ⟨b, k⟩ tr)) ∧
    (∑ b : Fin m, inst.bayMidPos b * ∑ k : Fin (inst.hatchCovers b - 1),
        ∑ tr ∈ onboardTransports n p,
          inst.avgWeight tr * inst.volCap ⟨b, k⟩ * boolToReal (sol.useBlock ⟨b, k⟩ tr)) ≤
      inst.lcgUpper p

/-- Full-block-load approximated bending moment bounds at every bay $b \in B$ and load port
$p \in \mathrm{LP}^{n-1}_1$. -/
def SatisfiesBendingTemplate : Prop :=
  ∀ p ∈ inst.loadPorts, ∀ b : Fin m,
    inst.bmLower b ≤
      (∑ b' ∈ foreBays m b, inst.longDist b' b *
        ((∑ k : Fin (inst.hatchCovers b' - 1), ∑ tr ∈ onboardTransports n p,
          inst.avgWeight tr * inst.volCap ⟨b', k⟩ * boolToReal (sol.useBlock ⟨b', k⟩ tr)) -
          inst.buoyancy p b')) ∧
    (∑ b' ∈ foreBays m b, inst.longDist b' b *
        ((∑ k : Fin (inst.hatchCovers b' - 1), ∑ tr ∈ onboardTransports n p,
          inst.avgWeight tr * inst.volCap ⟨b', k⟩ * boolToReal (sol.useBlock ⟨b', k⟩ tr)) -
          inst.buoyancy p b')) ≤
      inst.bmUpper b

/-- Full feasibility of a template plan `sol` for `inst` across all template constraints. -/
noncomputable def IsFeasibleTemplate : Prop :=
  SatisfiesUniqueTemplate inst sol ∧
  SatisfiesLinkTemplate inst sol ∧
  SatisfiesVolumeTemplate inst sol ∧
  SatisfiesReeferTemplate inst sol ∧
  SatisfiesWeightTemplate inst sol ∧
  SatisfiesMakespanTemplate inst sol ∧
  SatisfiesTrimTemplate inst sol ∧
  SatisfiesBendingTemplate inst sol

/-- Irredundancy (zero-demand variable fixing): no block is assigned to a transport pair
$(i, j)$ whose regular and reefer container demand are both zero. -/
def IsIrredundantTemplate : Prop :=
  ∀ (tr : Transport n),
    (∀ l : CargoLength, inst.regDemand tr l + inst.reeferDemand tr l = 0) →
    ∀ bk : Block m inst.hatchCovers, sol.useBlock bk tr = false

end Constraints

/-! ### Irredundant Pruning and Objective Monotonicity -/

/-- Prune assignments on zero-demand transports from a `TemplatePlan`. -/
def TemplatePlan.pruneZeroDemand {n m : ℕ} (inst : MPPInstance n m)
    (sol : TemplatePlan n m inst.hatchCovers) : TemplatePlan n m inst.hatchCovers where
  useBlock bk tr :=
    if ∀ l : CargoLength, inst.regDemand tr l + inst.reeferDemand tr l = 0 then false
    else sol.useBlock bk tr

/-- Pruning zero-demand transports yields an irredundant `TemplatePlan`. -/
theorem TemplatePlan.isIrredundantTemplate_pruneZeroDemand {n m : ℕ} (inst : MPPInstance n m)
    (sol : TemplatePlan n m inst.hatchCovers) :
    IsIrredundantTemplate inst (sol.pruneZeroDemand inst) := by
  intro tr hzero bk
  dsimp only [TemplatePlan.pruneZeroDemand]
  split_ifs
  rfl

/-- Pruning zero-demand transports never increases `boolToReal (useBlock bk tr)`. -/
lemma TemplatePlan.boolToReal_pruneZeroDemand_le {n m : ℕ} (inst : MPPInstance n m)
    (sol : TemplatePlan n m inst.hatchCovers) (bk : Block m inst.hatchCovers)
    (tr : Transport n) :
    boolToReal ((sol.pruneZeroDemand inst).useBlock bk tr) ≤ boolToReal (sol.useBlock bk tr) := by
  dsimp only [TemplatePlan.pruneZeroDemand]
  split_ifs
  · exact boolToReal_nonneg _
  · exact le_rfl

/-- Pruning zero-demand transports never increases the template objective `templateObjective`. -/
theorem TemplatePlan.templateObjective_pruneZeroDemand_le {n m : ℕ} (inst : MPPInstance n m)
    (sol : TemplatePlan n m inst.hatchCovers) :
    templateObjective inst (sol.pruneZeroDemand inst) ≤ templateObjective inst sol := by
  unfold templateObjective
  refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun tr _ ↦
    Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
  exact sol.boolToReal_pruneZeroDemand_le inst ⟨b, k⟩ tr

/-- Pruning zero-demand transports preserves `SatisfiesUniqueTemplate`, `SatisfiesLinkTemplate`,
`SatisfiesMakespanTemplate` (for `0 ≤ C^k_V`), `SatisfiesTrimTemplate`, and
`SatisfiesBendingTemplate` (whenever zero-demand transports have `avgWeight = 0`). -/
theorem TemplatePlan.pruneZeroDemand_preserves_operational {n m : ℕ} (inst : MPPInstance n m)
    (sol : TemplatePlan n m inst.hatchCovers)
    (huniq : SatisfiesUniqueTemplate inst sol)
    (hlink : SatisfiesLinkTemplate inst sol)
    (hmk : SatisfiesMakespanTemplate inst sol)
    (htrim : SatisfiesTrimTemplate inst sol)
    (hbm : SatisfiesBendingTemplate inst sol)
    (hcapV : ∀ bk : Block m inst.hatchCovers, 0 ≤ inst.volCap bk)
    (hzeroW : ∀ tr : Transport n,
      (∀ l : CargoLength, inst.regDemand tr l + inst.reeferDemand tr l = 0) →
      inst.avgWeight tr = 0) :
    SatisfiesUniqueTemplate inst (sol.pruneZeroDemand inst) ∧
    SatisfiesLinkTemplate inst (sol.pruneZeroDemand inst) ∧
    SatisfiesMakespanTemplate inst (sol.pruneZeroDemand inst) ∧
    SatisfiesTrimTemplate inst (sol.pruneZeroDemand inst) ∧
    SatisfiesBendingTemplate inst (sol.pruneZeroDemand inst) := by
  have hle : ∀ bk tr,
      boolToReal ((sol.pruneZeroDemand inst).useBlock bk tr) ≤ boolToReal (sol.useBlock bk tr) :=
    sol.boolToReal_pruneZeroDemand_le inst
  have hwt_eq : ∀ bk tr,
      inst.avgWeight tr * inst.volCap bk *
        boolToReal ((sol.pruneZeroDemand inst).useBlock bk tr) =
      inst.avgWeight tr * inst.volCap bk * boolToReal (sol.useBlock bk tr) := by
    intro bk tr
    dsimp only [TemplatePlan.pruneZeroDemand]
    split_ifs with hz
    · rw [hzeroW tr hz]; ring
    · rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp b k
    exact (Finset.sum_le_sum fun tr _ ↦ hle ⟨b, k⟩ tr).trans (huniq p hp b k)
  · intro tr
    by_cases hz : ∀ l : CargoLength, inst.regDemand tr l + inst.reeferDemand tr l = 0
    · have hlhs :
          (∑ l : CargoLength, CargoLength.teuVolume l *
            ((inst.regDemand tr l + inst.reeferDemand tr l : ℕ) : ℝ)) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by rw [hz l]; simp
      have hrhs :
          inst.bigM * ∑ b : Fin m, ∑ k : Fin (inst.hatchCovers b - 1),
            boolToReal ((sol.pruneZeroDemand inst).useBlock ⟨b, k⟩ tr) = 0 := by
        have h0 : ∑ b : Fin m, ∑ k : Fin (inst.hatchCovers b - 1),
            boolToReal ((sol.pruneZeroDemand inst).useBlock ⟨b, k⟩ tr) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun k _ ↦ by
            dsimp only [TemplatePlan.pruneZeroDemand]
            split_ifs
            exact boolToReal_false
        rw [h0, mul_zero]
      rw [hlhs, hrhs]
    · have heq : ∀ b k,
          boolToReal ((sol.pruneZeroDemand inst).useBlock ⟨b, k⟩ tr) =
            boolToReal (sol.useBlock ⟨b, k⟩ tr) := by
        intro b k
        dsimp only [TemplatePlan.pruneZeroDemand]
        split_ifs
        rfl
      simpa only [heq] using hlink tr
  · intro p hp1 hp2 bp hbp
    have hO : ∀ bk : Block m inst.hatchCovers, 0 ≤ inst.estCraneOps bk :=
      fun bk ↦ div_nonneg (hcapV bk) (by norm_num)
    refine le_trans ?_ (hmk p hp1 hp2 bp hbp)
    refine add_le_add
      (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun tr _ ↦
        mul_le_mul_of_nonneg_left (hle ⟨bp.1, k⟩ tr) (hO ⟨bp.1, k⟩))
      (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun tr _ ↦
        mul_le_mul_of_nonneg_left (hle ⟨bp.2, k⟩ tr) (hO ⟨bp.2, k⟩))
  · intro p hp
    simpa only [hwt_eq] using htrim p hp
  · intro p hp b
    simpa only [hwt_eq] using hbm p hp b

/-! ### Capacity Aggregation Bridge from Allocation to Template Planning -/

private lemma sum_tr_l_b_k {n m : ℕ} {hc : Fin m → ℕ} (s : Finset (Transport n))
    (g : Fin m → (b : Fin m) → Fin (hc b - 1) → Transport n → CargoLength → ℝ) :
    (∑ tr ∈ s, ∑ l : CargoLength, ∑ b : Fin m, ∑ k : Fin (hc b - 1), g b b k tr l) =
      ∑ b : Fin m, ∑ k : Fin (hc b - 1), ∑ tr ∈ s, ∑ l : CargoLength, g b b k tr l := by
  calc
    (∑ tr ∈ s, ∑ l : CargoLength, ∑ b : Fin m, ∑ k : Fin (hc b - 1), g b b k tr l)
      = ∑ tr ∈ s, ∑ b : Fin m, ∑ l : CargoLength, ∑ k : Fin (hc b - 1), g b b k tr l :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ b : Fin m, ∑ tr ∈ s, ∑ l : CargoLength, ∑ k : Fin (hc b - 1), g b b k tr l :=
          Finset.sum_comm
    _ = ∑ b : Fin m, ∑ tr ∈ s, ∑ k : Fin (hc b - 1), ∑ l : CargoLength, g b b k tr l :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ b : Fin m, ∑ k : Fin (hc b - 1), ∑ tr ∈ s, ∑ l : CargoLength, g b b k tr l :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- **Capacity Aggregation from Allocation to Template Planning**: if an allocation plan `sol`
satisfies combined demand satisfaction (`SatisfiesCombinedVolumeAlloc`,
`SatisfiesReeferVolumeAlloc`) and on-off block capacities (`SatisfiesCapacityAlloc`,
`SatisfiesReeferCapacityAlloc`, `SatisfiesWeightCapacityAlloc`), then its projected `TemplatePlan`
satisfies the aggregate onboard TEU (`SatisfiesVolumeTemplate`), reefer
(`SatisfiesReeferTemplate`), and weight (`SatisfiesWeightTemplate`) constraints. -/
theorem allocation_satisfies_template_capacities {n m : ℕ} (inst : MPPInstance n m)
    (sol : AllocationPlan n m inst.hatchCovers)
    (hvolD : SatisfiesCombinedVolumeAlloc inst sol)
    (hrefD : SatisfiesReeferVolumeAlloc inst sol)
    (hcapV : SatisfiesCapacityAlloc inst sol)
    (hcapR : SatisfiesReeferCapacityAlloc inst sol)
    (hcapW : SatisfiesWeightCapacityAlloc inst sol) :
    SatisfiesVolumeTemplate inst sol.toTemplatePlan ∧
    SatisfiesReeferTemplate inst sol.toTemplatePlan ∧
    SatisfiesWeightTemplate inst sol.toTemplatePlan := by
  have hd : ∀ tr l,
      ((inst.regDemand tr l + inst.reeferDemand tr l : ℕ) : ℝ) =
        ∑ b : Fin m, ∑ k : Fin (inst.hatchCovers b - 1),
          (sol.totalContainers ⟨b, k⟩ tr l : ℝ) := fun tr l ↦ by
    exact_mod_cast (hvolD tr l).symm
  have hr : ∀ tr l,
      (inst.reeferDemand tr l : ℝ) =
        ∑ b : Fin m, ∑ k : Fin (inst.hatchCovers b - 1),
          (sol.reeferContainers ⟨b, k⟩ tr l : ℝ) := fun tr l ↦ by
    exact_mod_cast (hrefD tr l).symm
  refine ⟨?_, ?_, ?_⟩
  · intro p
    have hlhs :
        (∑ tr ∈ onboardTransports n p, ∑ l : CargoLength,
          CargoLength.teuVolume l * ((inst.regDemand tr l + inst.reeferDemand tr l : ℕ) : ℝ)) =
        ∑ b : Fin m, ∑ k : Fin (inst.hatchCovers b - 1),
          ∑ tr ∈ onboardTransports n p, ∑ l : CargoLength,
            CargoLength.teuVolume l * (sol.totalContainers ⟨b, k⟩ tr l : ℝ) := by
      simp_rw [hd, Finset.mul_sum]
      exact sum_tr_l_b_k (onboardTransports n p)
        (fun _ b k tr l ↦ CargoLength.teuVolume l * (sol.totalContainers ⟨b, k⟩ tr l : ℝ))
    rw [hlhs]
    exact Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun k _ ↦ hcapV p b k
  · intro p
    have hlhs :
        (∑ tr ∈ onboardTransports n p, ∑ l : CargoLength, (inst.reeferDemand tr l : ℝ)) =
        ∑ b : Fin m, ∑ k : Fin (inst.hatchCovers b - 1),
          ∑ tr ∈ onboardTransports n p, ∑ l : CargoLength,
            (sol.reeferContainers ⟨b, k⟩ tr l : ℝ) := by
      simp_rw [hr]
      exact sum_tr_l_b_k (onboardTransports n p)
        (fun _ b k tr l ↦ (sol.reeferContainers ⟨b, k⟩ tr l : ℝ))
    rw [hlhs]
    exact Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun k _ ↦ hcapR p b k
  · intro p
    have hlhs :
        (∑ tr ∈ onboardTransports n p,
          inst.avgWeight tr *
            ∑ l : CargoLength, ((inst.regDemand tr l + inst.reeferDemand tr l : ℕ) : ℝ)) =
        ∑ b : Fin m, ∑ k : Fin (inst.hatchCovers b - 1),
          ∑ tr ∈ onboardTransports n p, ∑ l : CargoLength,
            inst.avgWeight tr * (sol.totalContainers ⟨b, k⟩ tr l : ℝ) := by
      simp_rw [hd, Finset.mul_sum]
      exact sum_tr_l_b_k (onboardTransports n p)
        (fun _ b k tr l ↦ inst.avgWeight tr * (sol.totalContainers ⟨b, k⟩ tr l : ℝ))
    rw [hlhs]
    exact Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun k _ ↦ hcapW p b k

end Papers.arxiv_2408_08224
