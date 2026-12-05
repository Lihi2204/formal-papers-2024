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

public import Papers.arxiv_2408_08224.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Allocation Planning Mixed-Integer Programming Model

Formalizes the traditional cargo-to-block allocation mixed-integer programming (MIP) model for the
multi-port Master Planning Problem from `arXiv:2408.08224v1` (Section 4.2), together with the
exact relationship between on-off block capacity constraints and static block capacity constraints
under binary indicator linking.

## Main declarations

- `Papers.arxiv_2408_08224.AllocationPlan`: decision variables $x^k_{i,j} \in \{0, 1\}$,
  $y^{k,l}_{i,j} \in \mathbb{N}_0$, and $z^{k,l}_{i,j} \in \mathbb{N}_0$.
- `Papers.arxiv_2408_08224.allocObjective`: objective `\label{obj_alloc}` minimizing total
  onboard block-legs used.
- `Papers.arxiv_2408_08224.SatisfiesUniqueAlloc`, `SatisfiesLinkAlloc`, `SatisfiesVolumeAlloc`,
  `SatisfiesCombinedVolumeAlloc`, `SatisfiesReeferVolumeAlloc`, `SatisfiesCapacityAlloc`,
  `SatisfiesReeferCapacityAlloc`, `SatisfiesWeightCapacityAlloc`, `SatisfiesMakespanAlloc`,
  `SatisfiesTrimAlloc`, `SatisfiesBendingAlloc`, `SatisfiesBendingAllocLiteral`,
  `IsFeasibleAllocation`, `IsFeasibleAllocationLiteral`: individual constraints
  `\label{unique_alloc}`--`\label{bending_alloc}` and feasibility predicates.
- `Papers.arxiv_2408_08224.satisfiesCapacityAlloc_of_static`,
  `satisfiesCapacityAlloc_iff_static_of_atMostOneOnboard`,
  `satisfiesReeferCapacityAlloc_of_static`,
  `satisfiesReeferCapacityAlloc_iff_static_of_atMostOneOnboard`,
  `satisfiesWeightCapacityAlloc_of_static`,
  `satisfiesWeightCapacityAlloc_iff_static_of_atMostOneOnboard`: formalization of Section 4.2
  (p. 6) showing that static block capacities imply on-off capacities under indicator linking,
  and are equivalent when at most one onboard transport occupies each block at port $p$.

## Source correspondence

- `sections/04_model.tex` (`\label{sec:allocation}`,
  `\label{obj_alloc}`--`\label{bending_alloc}`): Allocation MIP formulation and on-off capacity
  constraints.

## Formalization Notes

- Section 4.2 (`\label{volume_alloc}` vs `\label{tab:params}` and `\label{link}`--`\label{weight}`):
  `\label{tab:params}` defines $D^l_{i,j}$ as regular cargo demand and $R^l_{i,j}$ as reefer
  demand, and `\label{link}`, `\label{weight}` sum $D^l_{i,j} + R^l_{i,j}$ as
  total cargo demand, whereas `\label{volume_alloc}` writes
  $\sum_{b,k} (y^{k,l}_{i,j} + z^{k,l}_{i,j}) = D^l_{i,j}$. `SatisfiesVolumeAlloc` preserves the
  literal RHS `D^l_{i,j}` (with `IsFeasibleAllocationLiteral`), while `SatisfiesCombinedVolumeAlloc`
  and `IsFeasibleAllocation` use the combined RHS $D^l_{i,j} + R^l_{i,j}$ required for
  `allocation_satisfies_template_capacities` whenever $R^l_{i,j} > 0$.
- Section 4.2 (`\label{bending_alloc}` vs `\label{bending}` and prose p. 6): the displayed
  equation places `(` inside the three inner sums (`\sum_k \sum_l \sum_{(i,j)} (... - Z_{p,b'})`),
  multiplying $-Z_{p,b'}$ by the cardinality of the triple sum rather than once per fore-side bay
  $b'$. `SatisfiesBendingAlloc` subtracts $Z_{p,b'}$ once per bay $b'$ (matching prose and
  `\label{bending}`), while `SatisfiesBendingAllocLiteral` preserves the literal printed formula.
-/

@[expose] public section

namespace Papers.arxiv_2408_08224

/-! ### Decision Variables and Objective (`obj_alloc`) -/

/-- Decision variables of the allocation planning MIP model: binary block-transport indicators
$x^k_{i,j} \in \{0, 1\}$, non-reefer container counts $y^{k,l}_{i,j} \in \mathbb{N}_0$, and reefer
container counts $z^{k,l}_{i,j} \in \mathbb{N}_0$. -/
@[ext]
structure AllocationPlan (n m : ℕ) (hc : Fin m → ℕ) : Type where
  /-- Binary indicator $x^k_{i,j} \in \{0, 1\}$ that block $k$ carries transport $(i, j)$. -/
  useBlock : Block m hc → Transport n → Bool
  /-- Number of stowed non-reefer containers $y^{k,l}_{i,j} \in \mathbb{N}_0$. -/
  regContainers : Block m hc → Transport n → CargoLength → ℕ
  /-- Number of stowed reefer containers $z^{k,l}_{i,j} \in \mathbb{N}_0$. -/
  reeferContainers : Block m hc → Transport n → CargoLength → ℕ

namespace AllocationPlan

variable {n m : ℕ} {hc : Fin m → ℕ}

/-- Total containers $y^{k,l}_{i,j} + z^{k,l}_{i,j}$ stowed in block `bk` for transport `tr` and
length `l`. -/
def totalContainers (sol : AllocationPlan n m hc) (bk : Block m hc)
    (tr : Transport n) (l : CargoLength) : ℕ :=
  sol.regContainers bk tr l + sol.reeferContainers bk tr l

/-- Definitional unfolding of `totalContainers`. -/
lemma totalContainers_def (sol : AllocationPlan n m hc) (bk : Block m hc)
    (tr : Transport n) (l : CargoLength) :
    sol.totalContainers bk tr l = sol.regContainers bk tr l + sol.reeferContainers bk tr l := rfl

/-- Total container weight $\sum_{l \in \mathrm{CL}} \bar{W}_{i,j}(y^{k,l}_{i,j} + z^{k,l}_{i,j})$
in block `bk` for transport `tr`. -/
def blockTransportWeight (inst : MPPInstance n m)
    (sol : AllocationPlan n m inst.hatchCovers)
    (bk : Block m inst.hatchCovers) (tr : Transport n) : ℝ :=
  ∑ l : CargoLength, inst.avgWeight tr * (sol.totalContainers bk tr l : ℝ)

/-- Total onboard container weight in bay `b` upon departure from port `p`. -/
def bayOnboardWeight (inst : MPPInstance n m)
    (sol : AllocationPlan n m inst.hatchCovers) (p : Fin (n + 1)) (b : Fin m) : ℝ :=
  ∑ k : Fin (inst.hatchCovers b - 1), ∑ l : CargoLength, ∑ tr ∈ onboardTransports n p,
    inst.avgWeight tr * (sol.totalContainers ⟨b, k⟩ tr l : ℝ)

/-- Definitional unfolding of `bayOnboardWeight`. -/
lemma bayOnboardWeight_def (inst : MPPInstance n m)
    (sol : AllocationPlan n m inst.hatchCovers) (p : Fin (n + 1)) (b : Fin m) :
    sol.bayOnboardWeight inst p b =
      ∑ k : Fin (inst.hatchCovers b - 1), ∑ l : CargoLength, ∑ tr ∈ onboardTransports n p,
        inst.avgWeight tr * (sol.totalContainers ⟨b, k⟩ tr l : ℝ) := rfl

end AllocationPlan

/-- Objective function of the allocation planning model: total active block-transport indicators
summed over all ports $p \in P$ and onboard transports $(i, j) \in \mathrm{TR}^{\mathrm{OB}}_p$. -/
def allocObjective {n m : ℕ} (inst : MPPInstance n m)
    (sol : AllocationPlan n m inst.hatchCovers) : ℝ :=
  ∑ p : Fin (n + 1), ∑ _tr ∈ onboardTransports n p, ∑ b : Fin m,
    ∑ k : Fin (inst.hatchCovers b - 1), boolToReal (sol.useBlock ⟨b, k⟩ _tr)

/-- Definitional unfolding of `allocObjective`. -/
lemma allocObjective_def {n m : ℕ} (inst : MPPInstance n m)
    (sol : AllocationPlan n m inst.hatchCovers) :
    allocObjective inst sol =
      ∑ p : Fin (n + 1), ∑ tr ∈ onboardTransports n p, ∑ b : Fin m,
        ∑ k : Fin (inst.hatchCovers b - 1), boolToReal (sol.useBlock ⟨b, k⟩ tr) := rfl

/-! ### Constraints (`unique_alloc` through `bending_alloc`) -/

section Constraints

variable {n m : ℕ} (inst : MPPInstance n m) (sol : AllocationPlan n m inst.hatchCovers)

/-- Uniqueness constraint: for each departure port $p \in P^{n-1}_0$ and block $(b, k)$, at most
one POD $j \in P^n_{p+1}$ may be assigned: $\sum_{tr \in \mathrm{TR}^L_p} x^{(b,k)}_{tr} \le 1$.
-/
def SatisfiesUniqueAlloc : Prop :=
  ∀ (p : Fin (n + 1)), p.1 ≤ n - 1 → ∀ (b : Fin m) (k : Fin (inst.hatchCovers b - 1)),
    ∑ tr ∈ loadTransports n p, boolToReal (sol.useBlock ⟨b, k⟩ tr) ≤ 1

/-- Big-$M$ linking constraint between container counts and binary block indicators:
$\sum_{l \in \mathrm{CL}} (y^{k,l}_{i,j} + z^{k,l}_{i,j}) \le M x^k_{i,j}$. -/
def SatisfiesLinkAlloc : Prop :=
  ∀ (tr : Transport n) (b : Fin m) (k : Fin (inst.hatchCovers b - 1)),
    (∑ l : CargoLength, (sol.totalContainers ⟨b, k⟩ tr l : ℝ)) ≤
      inst.bigM * boolToReal (sol.useBlock ⟨b, k⟩ tr)

/-- Literal volume demand equation: total stowed containers $y^{k,l}_{i,j} + z^{k,l}_{i,j}$ summed
over all blocks equal $D^l_{i,j}$. -/
def SatisfiesVolumeAlloc : Prop :=
  ∀ (tr : Transport n) (l : CargoLength),
    ∑ b : Fin m, ∑ k : Fin (inst.hatchCovers b - 1), sol.totalContainers ⟨b, k⟩ tr l =
      inst.regDemand tr l

/-- Combined demand satisfaction: total stowed containers $y^{k,l}_{i,j} + z^{k,l}_{i,j}$ equal
$D^l_{i,j} + R^l_{i,j}$, where $D^l_{i,j}$ is regular demand and $R^l_{i,j}$ is reefer demand. -/
def SatisfiesCombinedVolumeAlloc : Prop :=
  ∀ (tr : Transport n) (l : CargoLength),
    ∑ b : Fin m, ∑ k : Fin (inst.hatchCovers b - 1), sol.totalContainers ⟨b, k⟩ tr l =
      inst.regDemand tr l + inst.reeferDemand tr l

/-- Reefer volume demand constraint: total stowed reefer containers $z^{k,l}_{i,j}$ summed over
all blocks equal reefer demand $R^l_{i,j}$. -/
def SatisfiesReeferVolumeAlloc : Prop :=
  ∀ (tr : Transport n) (l : CargoLength),
    ∑ b : Fin m, ∑ k : Fin (inst.hatchCovers b - 1), sol.reeferContainers ⟨b, k⟩ tr l =
      inst.reeferDemand tr l

/-- On-off TEU slot capacity limit per block $(b, k)$ at each port $p \in P$. -/
def SatisfiesCapacityAlloc : Prop :=
  ∀ (p : Fin (n + 1)) (b : Fin m) (k : Fin (inst.hatchCovers b - 1)),
    (∑ tr ∈ onboardTransports n p, ∑ l : CargoLength,
      CargoLength.teuVolume l * (sol.totalContainers ⟨b, k⟩ tr l : ℝ)) ≤
      inst.volCap ⟨b, k⟩ *
        ∑ tr ∈ onboardTransports n p, boolToReal (sol.useBlock ⟨b, k⟩ tr)

/-- On-off reefer plug capacity limit per block $(b, k)$ at each port $p \in P$. -/
def SatisfiesReeferCapacityAlloc : Prop :=
  ∀ (p : Fin (n + 1)) (b : Fin m) (k : Fin (inst.hatchCovers b - 1)),
    (∑ tr ∈ onboardTransports n p, ∑ l : CargoLength,
      (sol.reeferContainers ⟨b, k⟩ tr l : ℝ)) ≤
      inst.reeferCap ⟨b, k⟩ *
        ∑ tr ∈ onboardTransports n p, boolToReal (sol.useBlock ⟨b, k⟩ tr)

/-- On-off weight capacity limit per block $(b, k)$ at each port $p \in P$. -/
def SatisfiesWeightCapacityAlloc : Prop :=
  ∀ (p : Fin (n + 1)) (b : Fin m) (k : Fin (inst.hatchCovers b - 1)),
    (∑ tr ∈ onboardTransports n p, ∑ l : CargoLength,
      inst.avgWeight tr * (sol.totalContainers ⟨b, k⟩ tr l : ℝ)) ≤
      inst.weightCap ⟨b, k⟩ *
        ∑ tr ∈ onboardTransports n p, boolToReal (sol.useBlock ⟨b, k⟩ tr)

/-- Crane makespan limit on every adjacent bay pair $b' = (b_1, b_2) \in B'$ at intermediate ports
$p \in P^{n-1}_1$. -/
def SatisfiesMakespanAlloc : Prop :=
  ∀ (p : Fin (n + 1)), 1 ≤ p.1 → p.1 ≤ n - 1 → ∀ bp ∈ adjacentBayPairs m,
    ((∑ k : Fin (inst.hatchCovers bp.1 - 1), ∑ tr ∈ moveTransports n p, ∑ l : CargoLength,
        (sol.totalContainers ⟨bp.1, k⟩ tr l : ℝ)) +
      ∑ k : Fin (inst.hatchCovers bp.2 - 1), ∑ tr ∈ moveTransports n p, ∑ l : CargoLength,
        (sol.totalContainers ⟨bp.2, k⟩ tr l : ℝ)) ≤ inst.maxCraneMakespan p

/-- Longitudinal centre of gravity (LCG) trim bounds at every load port
$p \in \mathrm{LP}^{n-1}_1$. -/
def SatisfiesTrimAlloc : Prop :=
  ∀ p ∈ inst.loadPorts,
    inst.lcgLower p ≤
      (∑ b : Fin m, inst.bayMidPos b * sol.bayOnboardWeight inst p b) ∧
    (∑ b : Fin m, inst.bayMidPos b * sol.bayOnboardWeight inst p b) ≤
      inst.lcgUpper p

/-- Longitudinal bending moment bounds at every bay $b \in B$ and load port
$p \in \mathrm{LP}^{n-1}_1$, subtracting buoyancy $Z_{p,b'}$ once per fore-side bay $b'$. -/
def SatisfiesBendingAlloc : Prop :=
  ∀ (b : Fin m), ∀ p ∈ inst.loadPorts,
    inst.bmLower b ≤
      (∑ b' ∈ foreBays m b, inst.longDist b' b *
        (sol.bayOnboardWeight inst p b' - inst.buoyancy p b')) ∧
    (∑ b' ∈ foreBays m b, inst.longDist b' b *
        (sol.bayOnboardWeight inst p b' - inst.buoyancy p b')) ≤
      inst.bmUpper b

/-- Literal displayed bending moment inequality with buoyancy $-Z_{p,b'}$ placed inside the
triple sum over blocks, cargo lengths, and onboard transports. -/
def SatisfiesBendingAllocLiteral : Prop :=
  ∀ (b : Fin m), ∀ p ∈ inst.loadPorts,
    inst.bmLower b ≤
      (∑ b' ∈ foreBays m b, inst.longDist b' b *
        ∑ k : Fin (inst.hatchCovers b' - 1), ∑ _l : CargoLength,
          ∑ tr ∈ onboardTransports n p,
            (inst.avgWeight tr * (sol.totalContainers ⟨b', k⟩ tr _l : ℝ) -
              inst.buoyancy p b')) ∧
    (∑ b' ∈ foreBays m b, inst.longDist b' b *
        ∑ k : Fin (inst.hatchCovers b' - 1), ∑ _l : CargoLength,
          ∑ tr ∈ onboardTransports n p,
            (inst.avgWeight tr * (sol.totalContainers ⟨b', k⟩ tr _l : ℝ) -
              inst.buoyancy p b')) ≤
      inst.bmUpper b

/-- Full feasibility of an allocation plan `sol` for `inst` with combined regular and reefer
demand balance (`SatisfiesCombinedVolumeAlloc`). -/
def IsFeasibleAllocation : Prop :=
  SatisfiesUniqueAlloc inst sol ∧
  SatisfiesLinkAlloc inst sol ∧
  SatisfiesCombinedVolumeAlloc inst sol ∧
  SatisfiesReeferVolumeAlloc inst sol ∧
  SatisfiesCapacityAlloc inst sol ∧
  SatisfiesReeferCapacityAlloc inst sol ∧
  SatisfiesWeightCapacityAlloc inst sol ∧
  SatisfiesMakespanAlloc inst sol ∧
  SatisfiesTrimAlloc inst sol ∧
  SatisfiesBendingAlloc inst sol

/-- Feasibility using the literal displayed volume equation (`SatisfiesVolumeAlloc`) and literal
displayed bending moment equation (`SatisfiesBendingAllocLiteral`). -/
def IsFeasibleAllocationLiteral : Prop :=
  SatisfiesUniqueAlloc inst sol ∧
  SatisfiesLinkAlloc inst sol ∧
  SatisfiesVolumeAlloc inst sol ∧
  SatisfiesReeferVolumeAlloc inst sol ∧
  SatisfiesCapacityAlloc inst sol ∧
  SatisfiesReeferCapacityAlloc inst sol ∧
  SatisfiesWeightCapacityAlloc inst sol ∧
  SatisfiesMakespanAlloc inst sol ∧
  SatisfiesTrimAlloc inst sol ∧
  SatisfiesBendingAllocLiteral inst sol

end Constraints

/-! ### On-Off Capacity Relations (Section 4.2, p. 6) -/

private lemma zero_containers_of_useBlock_false {n m : ℕ} (inst : MPPInstance n m)
    (sol : AllocationPlan n m inst.hatchCovers) (hlink : SatisfiesLinkAlloc inst sol)
    (bk : Block m inst.hatchCovers) (tr : Transport n)
    (huse : sol.useBlock bk tr = false) (l : CargoLength) :
    sol.totalContainers bk tr l = 0 := by
  have h1 := hlink tr bk.1 bk.2
  rw [huse, boolToReal_false, mul_zero] at h1
  have hnonneg : ∀ l' : CargoLength, 0 ≤ (sol.totalContainers bk tr l' : ℝ) :=
    fun _ ↦ Nat.cast_nonneg _
  have hle : (sol.totalContainers bk tr l : ℝ) ≤
      ∑ l' : CargoLength, (sol.totalContainers bk tr l' : ℝ) :=
    Finset.single_le_sum (fun l' _ ↦ hnonneg l') (Finset.mem_univ l)
  have hzero : (sol.totalContainers bk tr l : ℝ) = 0 := le_antisymm (hle.trans h1) (hnonneg l)
  exact Nat.cast_eq_zero.mp hzero

private lemma sum_boolToReal_cases {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    (∀ i ∈ s, f i = false) ∨ (1 ≤ ∑ i ∈ s, boolToReal (f i)) := by
  by_cases hall : ∀ i ∈ s, f i = false
  · exact Or.inl hall
  · push Not at hall
    rcases hall with ⟨i, hi, hne⟩
    have htrue : f i = true := Bool.eq_true_of_not_eq_false hne
    right
    have hle : boolToReal (f i) ≤ ∑ j ∈ s, boolToReal (f j) :=
      Finset.single_le_sum (fun j _ ↦ boolToReal_nonneg (f j)) hi
    rwa [htrue, boolToReal_true] at hle

private lemma cap_mul_sum_useBlock_eq_zero {n m : ℕ} {hc : Fin m → ℕ}
    (sol : AllocationPlan n m hc) (p : Fin (n + 1)) (bk : Block m hc) (cap : ℝ)
    (hall : ∀ tr ∈ onboardTransports n p, sol.useBlock bk tr = false) :
    cap * ∑ tr ∈ onboardTransports n p, boolToReal (sol.useBlock bk tr) = 0 := by
  have h0 : ∑ tr ∈ onboardTransports n p, boolToReal (sol.useBlock bk tr) = 0 :=
    Finset.sum_eq_zero fun tr htr ↦ by rw [hall tr htr, boolToReal_false]
  rw [h0, mul_zero]

/-- **Static TEU Capacity Implies On-Off TEU Capacity**: under binary indicator linking
`SatisfiesLinkAlloc` and non-negative block slot capacities `0 ≤ C^k_V`, static block TEU
capacity implies `SatisfiesCapacityAlloc`. -/
theorem satisfiesCapacityAlloc_of_static {n m : ℕ} (inst : MPPInstance n m)
    (sol : AllocationPlan n m inst.hatchCovers)
    (hlink : SatisfiesLinkAlloc inst sol)
    (hcap : ∀ bk : Block m inst.hatchCovers, 0 ≤ inst.volCap bk)
    (hstat : ∀ (p : Fin (n + 1)) (b : Fin m) (k : Fin (inst.hatchCovers b - 1)),
      (∑ tr ∈ onboardTransports n p, ∑ l : CargoLength,
        CargoLength.teuVolume l * (sol.totalContainers ⟨b, k⟩ tr l : ℝ)) ≤
        inst.volCap ⟨b, k⟩) :
    SatisfiesCapacityAlloc inst sol := by
  intro p b k
  rcases sum_boolToReal_cases (onboardTransports n p) (sol.useBlock ⟨b, k⟩) with hall | hge1
  · have hsum0 :
        (∑ tr ∈ onboardTransports n p, ∑ l : CargoLength,
          CargoLength.teuVolume l * (sol.totalContainers ⟨b, k⟩ tr l : ℝ)) = 0 :=
      Finset.sum_eq_zero fun tr htr ↦ Finset.sum_eq_zero fun l _ ↦ by
        rw [zero_containers_of_useBlock_false inst sol hlink ⟨b, k⟩ tr (hall tr htr) l]; simp
    rw [hsum0, cap_mul_sum_useBlock_eq_zero sol p ⟨b, k⟩ (inst.volCap ⟨b, k⟩) hall]
  · exact (hstat p b k).trans (le_mul_of_one_le_right (hcap ⟨b, k⟩) hge1)

/-- **On-Off vs. Static TEU Capacity Equivalence under Single-Transport Block Occupancy**: when
each block carries at most one active onboard transport at port $p$, `SatisfiesCapacityAlloc` is
equivalent to static block TEU capacity. -/
theorem satisfiesCapacityAlloc_iff_static_of_atMostOneOnboard {n m : ℕ} (inst : MPPInstance n m)
    (sol : AllocationPlan n m inst.hatchCovers)
    (hlink : SatisfiesLinkAlloc inst sol)
    (hcap : ∀ bk : Block m inst.hatchCovers, 0 ≤ inst.volCap bk)
    (hatmost1 : ∀ (p : Fin (n + 1)) (b : Fin m) (k : Fin (inst.hatchCovers b - 1)),
      ∑ tr ∈ onboardTransports n p, boolToReal (sol.useBlock ⟨b, k⟩ tr) ≤ 1) :
    SatisfiesCapacityAlloc inst sol ↔
      ∀ (p : Fin (n + 1)) (b : Fin m) (k : Fin (inst.hatchCovers b - 1)),
        (∑ tr ∈ onboardTransports n p, ∑ l : CargoLength,
          CargoLength.teuVolume l * (sol.totalContainers ⟨b, k⟩ tr l : ℝ)) ≤
          inst.volCap ⟨b, k⟩ := by
  refine ⟨fun honoff p b k ↦ (honoff p b k).trans ?_,
    satisfiesCapacityAlloc_of_static inst sol hlink hcap⟩
  exact mul_le_of_le_one_right (hcap ⟨b, k⟩) (hatmost1 p b k)

/-- **Static Reefer Capacity Implies On-Off Reefer Capacity**: under `SatisfiesLinkAlloc` and
non-negative reefer capacities `0 ≤ C^k_R`, static reefer capacity implies
`SatisfiesReeferCapacityAlloc`. -/
theorem satisfiesReeferCapacityAlloc_of_static {n m : ℕ} (inst : MPPInstance n m)
    (sol : AllocationPlan n m inst.hatchCovers)
    (hlink : SatisfiesLinkAlloc inst sol)
    (hcap : ∀ bk : Block m inst.hatchCovers, 0 ≤ inst.reeferCap bk)
    (hstat : ∀ (p : Fin (n + 1)) (b : Fin m) (k : Fin (inst.hatchCovers b - 1)),
      (∑ tr ∈ onboardTransports n p, ∑ l : CargoLength,
        (sol.reeferContainers ⟨b, k⟩ tr l : ℝ)) ≤
        inst.reeferCap ⟨b, k⟩) :
    SatisfiesReeferCapacityAlloc inst sol := by
  have hz0 : ∀ (tr : Transport n) (bk : Block m inst.hatchCovers),
      sol.useBlock bk tr = false → ∀ l : CargoLength, sol.reeferContainers bk tr l = 0 := by
    intro tr bk huse l
    have htot := zero_containers_of_useBlock_false inst sol hlink bk tr huse l
    simp only [AllocationPlan.totalContainers] at htot
    omega
  intro p b k
  rcases sum_boolToReal_cases (onboardTransports n p) (sol.useBlock ⟨b, k⟩) with hall | hge1
  · have hsum0 :
        (∑ tr ∈ onboardTransports n p, ∑ l : CargoLength,
          (sol.reeferContainers ⟨b, k⟩ tr l : ℝ)) = 0 :=
      Finset.sum_eq_zero fun tr htr ↦ Finset.sum_eq_zero fun l _ ↦ by
        rw [hz0 tr ⟨b, k⟩ (hall tr htr) l]; simp
    rw [hsum0, cap_mul_sum_useBlock_eq_zero sol p ⟨b, k⟩ (inst.reeferCap ⟨b, k⟩) hall]
  · exact (hstat p b k).trans (le_mul_of_one_le_right (hcap ⟨b, k⟩) hge1)

/-- **On-Off vs. Static Reefer Capacity Equivalence under Single-Transport Block Occupancy**. -/
theorem satisfiesReeferCapacityAlloc_iff_static_of_atMostOneOnboard
    {n m : ℕ} (inst : MPPInstance n m)
    (sol : AllocationPlan n m inst.hatchCovers)
    (hlink : SatisfiesLinkAlloc inst sol)
    (hcap : ∀ bk : Block m inst.hatchCovers, 0 ≤ inst.reeferCap bk)
    (hatmost1 : ∀ (p : Fin (n + 1)) (b : Fin m) (k : Fin (inst.hatchCovers b - 1)),
      ∑ tr ∈ onboardTransports n p, boolToReal (sol.useBlock ⟨b, k⟩ tr) ≤ 1) :
    SatisfiesReeferCapacityAlloc inst sol ↔
      ∀ (p : Fin (n + 1)) (b : Fin m) (k : Fin (inst.hatchCovers b - 1)),
        (∑ tr ∈ onboardTransports n p, ∑ l : CargoLength,
          (sol.reeferContainers ⟨b, k⟩ tr l : ℝ)) ≤
          inst.reeferCap ⟨b, k⟩ := by
  refine ⟨fun honoff p b k ↦ (honoff p b k).trans ?_,
    satisfiesReeferCapacityAlloc_of_static inst sol hlink hcap⟩
  exact mul_le_of_le_one_right (hcap ⟨b, k⟩) (hatmost1 p b k)

/-- **Static Weight Capacity Implies On-Off Weight Capacity**: under `SatisfiesLinkAlloc` and
non-negative weight capacities `0 ≤ C^k_W`, static weight capacity implies
`SatisfiesWeightCapacityAlloc`. -/
theorem satisfiesWeightCapacityAlloc_of_static {n m : ℕ} (inst : MPPInstance n m)
    (sol : AllocationPlan n m inst.hatchCovers)
    (hlink : SatisfiesLinkAlloc inst sol)
    (hcap : ∀ bk : Block m inst.hatchCovers, 0 ≤ inst.weightCap bk)
    (hstat : ∀ (p : Fin (n + 1)) (b : Fin m) (k : Fin (inst.hatchCovers b - 1)),
      (∑ tr ∈ onboardTransports n p, ∑ l : CargoLength,
        inst.avgWeight tr * (sol.totalContainers ⟨b, k⟩ tr l : ℝ)) ≤
        inst.weightCap ⟨b, k⟩) :
    SatisfiesWeightCapacityAlloc inst sol := by
  intro p b k
  rcases sum_boolToReal_cases (onboardTransports n p) (sol.useBlock ⟨b, k⟩) with hall | hge1
  · have hsum0 :
        (∑ tr ∈ onboardTransports n p, ∑ l : CargoLength,
          inst.avgWeight tr * (sol.totalContainers ⟨b, k⟩ tr l : ℝ)) = 0 :=
      Finset.sum_eq_zero fun tr htr ↦ Finset.sum_eq_zero fun l _ ↦ by
        rw [zero_containers_of_useBlock_false inst sol hlink ⟨b, k⟩ tr (hall tr htr) l]; simp
    rw [hsum0, cap_mul_sum_useBlock_eq_zero sol p ⟨b, k⟩ (inst.weightCap ⟨b, k⟩) hall]
  · exact (hstat p b k).trans (le_mul_of_one_le_right (hcap ⟨b, k⟩) hge1)

/-- **On-Off vs. Static Weight Capacity Equivalence under Single-Transport Block Occupancy**. -/
theorem satisfiesWeightCapacityAlloc_iff_static_of_atMostOneOnboard
    {n m : ℕ} (inst : MPPInstance n m)
    (sol : AllocationPlan n m inst.hatchCovers)
    (hlink : SatisfiesLinkAlloc inst sol)
    (hcap : ∀ bk : Block m inst.hatchCovers, 0 ≤ inst.weightCap bk)
    (hatmost1 : ∀ (p : Fin (n + 1)) (b : Fin m) (k : Fin (inst.hatchCovers b - 1)),
      ∑ tr ∈ onboardTransports n p, boolToReal (sol.useBlock ⟨b, k⟩ tr) ≤ 1) :
    SatisfiesWeightCapacityAlloc inst sol ↔
      ∀ (p : Fin (n + 1)) (b : Fin m) (k : Fin (inst.hatchCovers b - 1)),
        (∑ tr ∈ onboardTransports n p, ∑ l : CargoLength,
          inst.avgWeight tr * (sol.totalContainers ⟨b, k⟩ tr l : ℝ)) ≤
          inst.weightCap ⟨b, k⟩ := by
  refine ⟨fun honoff p b k ↦ (honoff p b k).trans ?_,
    satisfiesWeightCapacityAlloc_of_static inst sol hlink hcap⟩
  exact mul_le_of_le_one_right (hcap ⟨b, k⟩) (hatmost1 p b k)

end Papers.arxiv_2408_08224
