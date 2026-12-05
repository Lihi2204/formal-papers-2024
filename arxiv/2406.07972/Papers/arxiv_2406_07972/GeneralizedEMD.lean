module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Q. Erickson, "Expected value and a
   Cayley-Menger type formula for the generalized earth mover's distance", arXiv:2406.07972,
   https://arxiv.org/abs/2406.07972v1, DOI: https://doi.org/10.2140/astat.2025.16.55. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.MongeCoupling.Optimality
public import Papers.arxiv_2406_07972.DispersionAndSimplex

/-!
# Generalized Earth Mover's Distance and the $\mathrm{GREEDY}_d$ Optimal Plan

Formalization under standard Lean axioms of the generalized transportation problem, the
distribution-equalization / $1$-Wasserstein barycenter interpretation, the $\mathrm{GREEDY}_d$
northwest-corner interval transport plan, and the cumulative-slice $L^1$ dispersion formula for the
generalized earth mover's distance from William Q. Erickson, *Expected value and a Cayley--Menger
type formula for the generalized earth mover's distance*, *Algebraic Statistics* **16** (2025),
55--75 (`main.tex`, `arXiv:2406.07972v1`).

## Main declarations

* `ProbabilityTheory.IsTransportPlan`, `ProbabilityTheory.transportPlanCost`,
  `ProbabilityTheory.genEMD`: feasible multi-marginal transport plans on `Fin d → Fin (n + 1)`,
  their linear-programming objective against `ProbabilityTheory.gridCostArray`, and the generalized
  earth mover's distance $\mathrm{EMD}(\mathbf{x})$.
* `ProbabilityTheory.transportPlanOfMultiCoupling`,
  `ProbabilityTheory.multiCouplingOfTransportPlan`: cost-preserving bridges between real transport
  plans and `TauCeti.FiniteMultiCoupling` on `ProbabilityTheory.pmfOfProbSimplex`.
* `ProbabilityTheory.greedyInterval`, `ProbabilityTheory.greedyPlan`,
  `ProbabilityTheory.greedyPlan_const_zero`,
  `ProbabilityTheory.greedyPlan_eq_zero_of_first_coord_le`,
  `ProbabilityTheory.isTransportPlan_greedyPlan`,
  `ProbabilityTheory.isLeast_transportPlanCost_greedyPlan`,
  `ProbabilityTheory.genEMD_eq_transportPlanCost_greedyPlan`: the $\mathrm{GREEDY}_d$ interval
  partition of $[0, 1)$, its northwest-corner initial and hyperplane-zeroing steps, its
  identification with `TauCeti.FiniteMultiCoupling.monotone`, and its optimality for
  `ProbabilityTheory.gridCostArray`.
* `ProbabilityTheory.genEMD_eq_sum_l1Dispersion`: explicit formula
  $\mathrm{EMD}(\mathbf{x}) = \sum_{j=1}^n C(\mathbf{X}^\bullet_j)$ expressing `genEMD x` as the
  sum of `Real.l1Dispersion` across cumulative slices, together with measurability, boundedness,
  and integrability helpers (`ProbabilityTheory.measurable_genEMD`,
  `ProbabilityTheory.aemeasurable_genEMD`,
  `ProbabilityTheory.ae_eq_sum_l1Dispersion_of_ae_mem_probSimplex`,
  `ProbabilityTheory.integrable_genEMD_of_ae_mem_probSimplex`).
* `ProbabilityTheory.equalizedDist`, `ProbabilityTheory.equalizedDist_mem_probSimplex_and_repl`,
  `ProbabilityTheory.medianBarycenter`, `ProbabilityTheory.isLeast_sum_pair_genEMD`: mass
  replacement along $L^1$-dispersion minimizers transforming all `x i` into a common distribution
  in `probSimplex n`, and attainment of $\min_{b \in \mathcal{P}_n} \sum_{i=1}^d
  \mathrm{EMD}(x^i, b) = \mathrm{EMD}(\mathbf{x})$ at the median-cumulative distribution.

## Source correspondence

* `\label{transportation problem}` — `ProbabilityTheory.IsTransportPlan`,
  `ProbabilityTheory.transportPlanCost`, `ProbabilityTheory.genEMD`,
  `ProbabilityTheory.transportPlanOfMultiCoupling`,
  `ProbabilityTheory.multiCouplingOfTransportPlan`.
* `\label{remark:equalize}` — `ProbabilityTheory.equalizedDist`,
  `ProbabilityTheory.equalizedDist_mem_probSimplex_and_repl`,
  `ProbabilityTheory.medianBarycenter`, `ProbabilityTheory.isLeast_sum_pair_genEMD`.
* `\label{I(y)}` — `ProbabilityTheory.greedyInterval`, `ProbabilityTheory.greedyInterval_eq_iInter`,
  `ProbabilityTheory.greedyInterval_eq_quantileCell`.
* `\label{Tx(y) formula}` — `ProbabilityTheory.greedyPlan`,
  `ProbabilityTheory.greedyPlan_const_zero`,
  `ProbabilityTheory.greedyPlan_eq_zero_of_first_coord_le`,
  `ProbabilityTheory.greedyPlan_eq_monotone_toReal`,
  `ProbabilityTheory.isTransportPlan_greedyPlan`,
  `ProbabilityTheory.isLeast_transportPlanCost_greedyPlan`.
* `\label{EMD CI}` — `ProbabilityTheory.genEMD_eq_transportPlanCost_greedyPlan`.
* `\label{disjoint union}` — `ProbabilityTheory.pairwise_disjoint_greedyInterval`,
  `ProbabilityTheory.iUnion_greedyInterval_of_mem_probSimplex`.
* `\label{y's and X's}` — `ProbabilityTheory.card_gt_eq_card_cumulDist_le_of_mem_greedyInterval`.
* `\label{prop:EMD equals C}` — `ProbabilityTheory.genEMD_eq_sum_l1Dispersion`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Generalized transportation problem and `FiniteMultiCoupling` bridge -/

/-- A real array `T : (Fin d → Fin (n + 1)) → ℝ` is a transport plan for
`x : Fin d → EuclideanSpace ℝ (Fin (n + 1))` if all entries of `T` are nonnegative and each
marginal sum along `y i = j` equals `x i j`. -/
def IsTransportPlan {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1)))
    (T : (Fin d → Fin (n + 1)) → ℝ) : Prop :=
  (∀ y, 0 ≤ T y) ∧ ∀ (i : Fin d) (j : Fin (n + 1)), (∑ y with y i = j, T y) = x i j

/-- Definitional expansion of `IsTransportPlan`. -/
theorem isTransportPlan_def {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1)))
    (T : (Fin d → Fin (n + 1)) → ℝ) :
    IsTransportPlan x T =
      ((∀ y, 0 ≤ T y) ∧
        ∀ (i : Fin d) (j : Fin (n + 1)), (∑ y with y i = j, T y) = x i j) := by rfl

@[simp, grind =]
theorem isTransportPlan_iff {n d : ℕ} {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))}
    {T : (Fin d → Fin (n + 1)) → ℝ} :
    IsTransportPlan x T ↔
      (∀ y, 0 ≤ T y) ∧
        ∀ (i : Fin d) (j : Fin (n + 1)), (∑ y with y i = j, T y) = x i j := Iff.rfl

/-- Every entry of a feasible transport plan is nonnegative. -/
theorem IsTransportPlan.nonneg {n d : ℕ} {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))}
    {T : (Fin d → Fin (n + 1)) → ℝ} (hT : IsTransportPlan x T)
    (y : Fin d → Fin (n + 1)) : 0 ≤ T y :=
  hT.1 y

/-- For a feasible transport plan `T`, summing over `{y | y i = j}` recovers `x i j`. -/
theorem IsTransportPlan.sum_eq {n d : ℕ} {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))}
    {T : (Fin d → Fin (n + 1)) → ℝ} (hT : IsTransportPlan x T)
    (i : Fin d) (j : Fin (n + 1)) :
    (∑ y with y i = j, T y) = x i j :=
  hT.2 i j

private lemma sum_univ_eq_sum_coord_of_isTransportPlan {n d : ℕ}
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} {T : (Fin d → Fin (n + 1)) → ℝ}
    (hT : IsTransportPlan x T) (i : Fin d) :
    (∑ y : Fin d → Fin (n + 1), T y) = ∑ j : Fin (n + 1), x i j := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : Fin d → Fin (n + 1) ↦ y i)
    (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun j _ ↦ hT.sum_eq i j

/-- When `0 < d` and every `x i` lies in `probSimplex n`, the total mass of any transport plan `T`
for `x` equals $1$. -/
theorem IsTransportPlan.sum_univ_eq_one {n d : ℕ} (hd : 0 < d)
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n)
    {T : (Fin d → Fin (n + 1)) → ℝ} (hT : IsTransportPlan x T) :
    (∑ y : Fin d → Fin (n + 1), T y) = 1 := by
  rw [sum_univ_eq_sum_coord_of_isTransportPlan hT ⟨0, hd⟩]
  exact sum_eq_one_of_mem_probSimplex (hx ⟨0, hd⟩)

/-- Objective cost `∑ y, C(y) T(y)` of an array `T : (Fin d → Fin (n + 1)) → ℝ` against the
discrete $L^1$ cost array `gridCostArray n d`. -/
def transportPlanCost (n d : ℕ) (T : (Fin d → Fin (n + 1)) → ℝ) : ℝ :=
  ∑ y : Fin d → Fin (n + 1), gridCostArray n d y * T y

/-- Definitional expansion of `transportPlanCost`. -/
theorem transportPlanCost_def (n d : ℕ) (T : (Fin d → Fin (n + 1)) → ℝ) :
    transportPlanCost n d T = ∑ y : Fin d → Fin (n + 1), gridCostArray n d y * T y := by rfl

/-- When `T` is pointwise nonnegative, `transportPlanCost n d T` is nonnegative. -/
theorem transportPlanCost_nonneg {n d : ℕ} {T : (Fin d → Fin (n + 1)) → ℝ}
    (hT : ∀ y, 0 ≤ T y) : 0 ≤ transportPlanCost n d T := by
  rw [transportPlanCost_def]
  refine Finset.sum_nonneg fun y _ ↦ mul_nonneg ?_ (hT y)
  rw [gridCostArray_apply]
  exact Real.l1Dispersion_nonneg _

private lemma transportPlanCost_zero_dim (n : ℕ) (T : (Fin 0 → Fin (n + 1)) → ℝ) :
    transportPlanCost n 0 T = 0 := by
  rw [transportPlanCost_def]
  simp [Real.l1Dispersion_empty]

private lemma bddBelow_image_transportPlanCost {n d : ℕ}
    (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) :
    BddBelow (transportPlanCost n d '' {T | IsTransportPlan x T}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  exact transportPlanCost_nonneg hT.nonneg

/-- The generalized earth mover's distance $\mathrm{EMD}(\mathbf{x})$ of a $d$-tuple
`x : Fin d → EuclideanSpace ℝ (Fin (n + 1))`, defined as the infimum of `transportPlanCost n d T`
over all feasible transport plans `T` satisfying `IsTransportPlan x T`. -/
def genEMD {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  sInf (transportPlanCost n d '' {T | IsTransportPlan x T})

/-- Definitional expansion of `genEMD`. -/
theorem genEMD_def {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) :
    genEMD x = sInf (transportPlanCost n d '' {T | IsTransportPlan x T}) := by rfl

/-- The generalized earth mover's distance is always nonnegative. -/
theorem genEMD_nonneg {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) :
    0 ≤ genEMD x := by
  rw [genEMD_def]
  rcases (transportPlanCost n d '' {T | IsTransportPlan x T}).eq_empty_or_nonempty with h | h
  · rw [h, Real.sInf_empty]
  · refine le_csInf h ?_
    rintro _ ⟨T, hT, rfl⟩
    exact transportPlanCost_nonneg hT.nonneg

/-- Every feasible transport plan `T` for `x` bounds `genEMD x` from above. -/
theorem genEMD_le_transportPlanCost {n d : ℕ} {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))}
    {T : (Fin d → Fin (n + 1)) → ℝ} (hT : IsTransportPlan x T) :
    genEMD x ≤ transportPlanCost n d T := by
  rw [genEMD_def]
  exact csInf_le (bddBelow_image_transportPlanCost x) ⟨T, hT, rfl⟩

@[simp, grind =]
theorem genEMD_zero_dim {n : ℕ} (x : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) :
    genEMD x = 0 := by
  refine le_antisymm ?_ (genEMD_nonneg x)
  have h0 : IsTransportPlan x 0 := ⟨fun _ ↦ le_rfl, fun i ↦ Fin.elim0 i⟩
  exact (genEMD_le_transportPlanCost h0).trans_eq (transportPlanCost_zero_dim n 0)

/-- Real transport plan `y ↦ (π.1 y).toReal` associated to a finite multi-marginal coupling
`π : TauCeti.FiniteMultiCoupling (fun i ↦ pmfOfProbSimplex (hx i))`. -/
def transportPlanOfMultiCoupling {n d : ℕ} {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, x i ∈ probSimplex n)
    (π : TauCeti.FiniteMultiCoupling (fun i ↦ pmfOfProbSimplex (hx i)))
    (y : Fin d → Fin (n + 1)) : ℝ :=
  (π.1 y).toReal

/-- Definitional expansion of `transportPlanOfMultiCoupling`. -/
theorem transportPlanOfMultiCoupling_def {n d : ℕ} {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, x i ∈ probSimplex n)
    (π : TauCeti.FiniteMultiCoupling (fun i ↦ pmfOfProbSimplex (hx i))) :
    transportPlanOfMultiCoupling hx π = fun y ↦ (π.1 y).toReal := by rfl

@[simp, grind =]
theorem transportPlanOfMultiCoupling_apply {n d : ℕ} {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, x i ∈ probSimplex n)
    (π : TauCeti.FiniteMultiCoupling (fun i ↦ pmfOfProbSimplex (hx i)))
    (y : Fin d → Fin (n + 1)) :
    transportPlanOfMultiCoupling hx π y = (π.1 y).toReal := by rfl

/-- For every finite multi-marginal coupling `π` of `fun i ↦ pmfOfProbSimplex (hx i)`,
`transportPlanOfMultiCoupling hx π` satisfies `IsTransportPlan x`. -/
theorem isTransportPlan_transportPlanOfMultiCoupling {n d : ℕ}
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n)
    (π : TauCeti.FiniteMultiCoupling (fun i ↦ pmfOfProbSimplex (hx i))) :
    IsTransportPlan x (transportPlanOfMultiCoupling hx π) := by
  refine isTransportPlan_iff.mpr ⟨fun y ↦ ENNReal.toReal_nonneg, fun i j ↦ ?_⟩
  have hmap := congrArg (fun ν : PMF (Fin (n + 1)) ↦ (ν j).toReal) (π.map_eval i)
  rw [pmfOfProbSimplex_toReal_apply (hx i) j, PMF.map_apply, tsum_fintype] at hmap
  rw [← hmap, ENNReal.toReal_sum fun y _ ↦ by
    by_cases hy : j = y i <;> simp [hy, π.1.apply_ne_top y], Finset.sum_filter]
  exact Finset.sum_congr rfl fun y _ ↦ by simp [Function.eval, apply_ite ENNReal.toReal, eq_comm]

@[simp, grind =]
theorem transportPlanCost_transportPlanOfMultiCoupling {n d : ℕ}
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n)
    (π : TauCeti.FiniteMultiCoupling (fun i ↦ pmfOfProbSimplex (hx i))) :
    transportPlanCost n d (transportPlanOfMultiCoupling hx π) = π.cost (gridCostArray n d) := by
  rw [transportPlanCost_def, TauCeti.FiniteMultiCoupling.cost_def]; rfl

/-- Finite multi-marginal coupling constructed from a feasible real transport plan `T` for `x`
when `0 < d` and every `x i` lies in `probSimplex n`. -/
def multiCouplingOfTransportPlan {n d : ℕ} (hd : 0 < d)
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n)
    {T : (Fin d → Fin (n + 1)) → ℝ} (hT : IsTransportPlan x T) :
    TauCeti.FiniteMultiCoupling (fun i ↦ pmfOfProbSimplex (hx i)) :=
  ⟨PMF.ofFintype (fun y ↦ ENNReal.ofReal (T y)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hT.nonneg y,
        hT.sum_univ_eq_one hd hx, ENNReal.ofReal_one]),
    fun i ↦ by
      ext j
      rw [PMF.map_ofFintype, PMF.ofFintype_apply, pmfOfProbSimplex_apply,
        ← hT.sum_eq i j, ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hT.nonneg y]
      exact Finset.sum_congr (by ext y; simp [Function.eval]) fun _ _ ↦ rfl⟩

/-- Evaluation of `multiCouplingOfTransportPlan` in `ℝ≥0∞`. -/
theorem multiCouplingOfTransportPlan_apply {n d : ℕ} (hd : 0 < d)
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n)
    {T : (Fin d → Fin (n + 1)) → ℝ} (hT : IsTransportPlan x T)
    (y : Fin d → Fin (n + 1)) :
    (multiCouplingOfTransportPlan hd hx hT).1 y = ENNReal.ofReal (T y) := by
  simp [multiCouplingOfTransportPlan]

@[simp, grind =]
theorem multiCouplingOfTransportPlan_toReal_apply {n d : ℕ} (hd : 0 < d)
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n)
    {T : (Fin d → Fin (n + 1)) → ℝ} (hT : IsTransportPlan x T)
    (y : Fin d → Fin (n + 1)) :
    ((multiCouplingOfTransportPlan hd hx hT).1 y).toReal = T y := by
  rw [multiCouplingOfTransportPlan_apply, ENNReal.toReal_ofReal (hT.nonneg y)]

@[simp, grind =]
theorem cost_multiCouplingOfTransportPlan {n d : ℕ} (hd : 0 < d)
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n)
    {T : (Fin d → Fin (n + 1)) → ℝ} (hT : IsTransportPlan x T) :
    (multiCouplingOfTransportPlan hd hx hT).cost (gridCostArray n d) =
      transportPlanCost n d T := by
  rw [TauCeti.FiniteMultiCoupling.cost_def, transportPlanCost_def]
  simp_rw [multiCouplingOfTransportPlan_toReal_apply]

/-! ### 2. $\mathrm{GREEDY}_d$ / northwest-corner interval plan and optimality -/

/-- The half-open quantile-overlap interval
$I(y) = [0, 1) \cap \bigcap_{i=1}^d [X^i_{y_i - 1}, X^i_{y_i})$ associated by the
$\mathrm{GREEDY}_d$ algorithm to `x` and `y : Fin d → Fin (n + 1)` (intersected with `[0, 1)` so
the `d = 0` case also has unit total length). -/
def greedyInterval {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1)))
    (y : Fin d → Fin (n + 1)) : Set ℝ :=
  Set.Ico (0 : ℝ) 1 ∩
    ⋂ i : Fin d, Set.Ico (cumulDistExt (x i) (y i).castSucc) (cumulDistExt (x i) (y i).succ)

/-- Definitional expansion of `greedyInterval`. -/
theorem greedyInterval_def {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1)))
    (y : Fin d → Fin (n + 1)) :
    greedyInterval x y =
      Set.Ico (0 : ℝ) 1 ∩
        ⋂ i : Fin d,
          Set.Ico (cumulDistExt (x i) (y i).castSucc) (cumulDistExt (x i) (y i).succ) := by rfl

@[simp, grind =]
theorem prefixLtSum_pmfOfProbSimplex {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ probSimplex n) (j : Fin (n + 1)) :
    (pmfOfProbSimplex hx).prefixLtSum j = cumulDistExt x j.castSucc := by
  rw [PMF.prefixLtSum_def, cumulDistExt_def]
  simp_rw [pmfOfProbSimplex_toReal_apply]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc]

@[simp, grind =]
theorem prefixLeSum_pmfOfProbSimplex {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ probSimplex n) (j : Fin (n + 1)) :
    (pmfOfProbSimplex hx).prefixLeSum j = cumulDistExt x j.succ := by
  rw [PMF.prefixLeSum_def, cumulDistExt_def]
  simp_rw [pmfOfProbSimplex_toReal_apply]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_succ]
  omega

/-- For `x` with entries in `probSimplex n`, `greedyInterval x y` coincides with
`PMF.quantileCell (fun i ↦ pmfOfProbSimplex (hx i)) y`. -/
theorem greedyInterval_eq_quantileCell {n d : ℕ} {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, x i ∈ probSimplex n) (y : Fin d → Fin (n + 1)) :
    greedyInterval x y = PMF.quantileCell (fun i ↦ pmfOfProbSimplex (hx i)) y := by
  rw [greedyInterval_def, PMF.quantileCell_def]
  simp_rw [prefixLtSum_pmfOfProbSimplex, prefixLeSum_pmfOfProbSimplex]

/-- When `0 < d` and every `x i` lies in `probSimplex n`, `greedyInterval x y` equals the pure
coordinate intersection `⋂ i, Set.Ico (cumulDistExt (x i) (y i).castSucc)
(cumulDistExt (x i) (y i).succ)`. -/
theorem greedyInterval_eq_iInter {n d : ℕ} (hd : 0 < d)
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n)
    (y : Fin d → Fin (n + 1)) :
    greedyInterval x y =
      ⋂ i : Fin d, Set.Ico (cumulDistExt (x i) (y i).castSucc) (cumulDistExt (x i) (y i).succ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [greedyInterval_eq_quantileCell hx, PMF.quantileCell_eq_iInter]
  simp_rw [prefixLtSum_pmfOfProbSimplex, prefixLeSum_pmfOfProbSimplex]

/-- Every `greedyInterval x y` is measurable in `ℝ`. -/
theorem measurableSet_greedyInterval {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1)))
    (y : Fin d → Fin (n + 1)) :
    MeasurableSet (greedyInterval x y) :=
  measurableSet_Ico.inter (MeasurableSet.iInter fun _ ↦ measurableSet_Ico)

/-- For `x` with entries in `probSimplex n`, the intervals `greedyInterval x y` are pairwise
disjoint across `y : Fin d → Fin (n + 1)`. -/
theorem pairwise_disjoint_greedyInterval {n d : ℕ} {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, x i ∈ probSimplex n) :
    Pairwise fun y z ↦ Disjoint (greedyInterval x y) (greedyInterval x z) := by
  simp_rw [greedyInterval_eq_quantileCell hx]
  exact PMF.pairwise_disjoint_quantileCell _

/-- For `x` with entries in `probSimplex n`, the intervals `greedyInterval x y` partition
`[0, 1)`. -/
@[simp]
theorem iUnion_greedyInterval_of_mem_probSimplex {n d : ℕ}
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n) :
    (⋃ y : Fin d → Fin (n + 1), greedyInterval x y) = Set.Ico (0 : ℝ) 1 := by
  simp_rw [greedyInterval_eq_quantileCell hx]
  exact PMF.iUnion_quantileCell _

/-- The $\mathrm{GREEDY}_d$ transport plan `T^*_x(y) = volume.real (greedyInterval x y)`. -/
def greedyPlan {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1)))
    (y : Fin d → Fin (n + 1)) : ℝ :=
  MeasureTheory.volume.real (greedyInterval x y)

/-- Definitional expansion of `greedyPlan`. -/
theorem greedyPlan_def {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1)))
    (y : Fin d → Fin (n + 1)) :
    greedyPlan x y = MeasureTheory.volume.real (greedyInterval x y) := by rfl

/-- Every entry of `greedyPlan x` is nonnegative. -/
theorem greedyPlan_nonneg {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1)))
    (y : Fin d → Fin (n + 1)) : 0 ≤ greedyPlan x y := by
  rw [greedyPlan_def]; exact MeasureTheory.measureReal_nonneg

private lemma cumulDistExt_zero_succ {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    cumulDistExt x (0 : Fin (n + 1)).succ = x 0 := by
  have hsub := cumulDistExt_succ_sub_castSucc x 0
  rwa [show (0 : Fin (n + 1)).castSucc = 0 from rfl, cumulDistExt_zero, sub_zero] at hsub

/-- Northwest-corner initialization step of $\mathrm{GREEDY}_d$: for `0 < d` and
`x i ∈ probSimplex n`, the initial corner entry `greedyPlan x (fun _ ↦ 0)` equals
`min_i x i 0`. -/
theorem greedyPlan_const_zero {n d : ℕ} (hd : 0 < d)
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n) :
    greedyPlan x (fun _ ↦ 0) =
      Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun i ↦ x i 0 := by
  let hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.inf' hne fun i ↦ x i 0
  have hm0 : 0 ≤ m := Finset.le_inf' hne _ fun i _ ↦ nonneg_of_mem_probSimplex (hx i) 0
  have hint : greedyInterval x (fun _ ↦ 0) = Set.Ico 0 m := by
    rw [greedyInterval_eq_iInter hd hx]
    ext t
    simp only [Set.mem_iInter, Set.mem_Ico]
    have hcast : (0 : Fin (n + 1)).castSucc = 0 := rfl
    simp_rw [hcast, cumulDistExt_zero, cumulDistExt_zero_succ]
    refine ⟨fun ht ↦ ⟨(ht ⟨0, hd⟩).1, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ (ht i).2⟩, ?_⟩
    rintro ⟨ht0, htm⟩ i
    exact ⟨ht0, (Finset.lt_inf'_iff hne).mp htm i (Finset.mem_univ i)⟩
  rw [greedyPlan_def, hint, Measure.real, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hm0]

/-- Northwest-corner hyperplane-zeroing step of $\mathrm{GREEDY}_d$: if `x i₀ 0 ≤ x k 0`,
`y i₀ = 0`, and `y k ≠ 0`, then `greedyPlan x y = 0`. -/
theorem greedyPlan_eq_zero_of_first_coord_le {n d : ℕ}
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n)
    {i₀ k : Fin d} (hle : x i₀ 0 ≤ x k 0) {y : Fin d → Fin (n + 1)}
    (hyi : y i₀ = 0) (hyk : y k ≠ 0) :
    greedyPlan x y = 0 := by
  have hempty : greedyInterval x y = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro t ht
    rw [greedyInterval_def] at ht
    have hti := Set.mem_iInter.mp ht.2 i₀
    have htk := Set.mem_iInter.mp ht.2 k
    rw [hyi, cumulDistExt_zero_succ] at hti
    have hyk_pos : 1 ≤ (y k).1 := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hyk (Fin.ext h0)
    have hsucc_le : (0 : Fin (n + 1)).succ ≤ (y k).castSucc := by
      simp [Fin.le_def, Fin.val_castSucc, hyk_pos]
    have hmono := monotone_cumulDistExt_of_mem_probSimplex (hx k) hsucc_le
    rw [cumulDistExt_zero_succ] at hmono
    linarith [hti.2, htk.1]
  rw [greedyPlan_def, hempty, MeasureTheory.measureReal_empty]

/-- For `x` with entries in `probSimplex n`, `greedyPlan x` agrees pointwise with the real weights
of `TauCeti.FiniteMultiCoupling.monotone (fun i ↦ pmfOfProbSimplex (hx i))`. -/
theorem greedyPlan_eq_monotone_toReal {n d : ℕ} {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, x i ∈ probSimplex n) (y : Fin d → Fin (n + 1)) :
    greedyPlan x y =
      ((TauCeti.FiniteMultiCoupling.monotone (fun i ↦ pmfOfProbSimplex (hx i))).1 y).toReal := by
  rw [greedyPlan_def, greedyInterval_eq_quantileCell hx,
    TauCeti.FiniteMultiCoupling.monotone_toReal_apply]

/-- Whenever every `x i` lies in `probSimplex n`, `greedyPlan x` satisfies `IsTransportPlan x`. -/
theorem isTransportPlan_greedyPlan {n d : ℕ} {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, x i ∈ probSimplex n) : IsTransportPlan x (greedyPlan x) := by
  rw [funext (greedyPlan_eq_monotone_toReal hx), ← transportPlanOfMultiCoupling_def]
  exact isTransportPlan_transportPlanOfMultiCoupling hx _

/-- Whenever every `x i` lies in `probSimplex n`, `greedyPlan x` minimizes `transportPlanCost n d`
across all feasible transport plans for `x`. -/
theorem isLeast_transportPlanCost_greedyPlan {n d : ℕ}
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n) :
    IsLeast (transportPlanCost n d '' {T | IsTransportPlan x T})
      (transportPlanCost n d (greedyPlan x)) := by
  refine ⟨⟨greedyPlan x, isTransportPlan_greedyPlan hx, rfl⟩, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [transportPlanCost_zero_dim, transportPlanCost_zero_dim]
  · rw [funext (greedyPlan_eq_monotone_toReal hx), ← transportPlanOfMultiCoupling_def hx,
      transportPlanCost_transportPlanOfMultiCoupling, ← cost_multiCouplingOfTransportPlan hd hx hT]
    convert TauCeti.FiniteMultiCoupling.monotone_cost_le (fun i ↦ pmfOfProbSimplex (hx i))
      (isSubmodular_gridCostArray n d) (multiCouplingOfTransportPlan hd hx hT)

/-- Interval-length formula for the generalized earth mover's distance: for `x` with entries in
`probSimplex n`, `genEMD x` equals `∑ y, gridCostArray n d y * greedyPlan x y`. -/
theorem genEMD_eq_transportPlanCost_greedyPlan {n d : ℕ}
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n) :
    genEMD x = ∑ y : Fin d → Fin (n + 1), gridCostArray n d y * greedyPlan x y := by
  rw [genEMD_def, (isLeast_transportPlanCost_greedyPlan hx).csInf_eq, transportPlanCost_def]

/-! ### 3. Cumulative-slice $L^1$ dispersion formula and integrability -/

/-- For `t ∈ greedyInterval x y` and `x i ∈ probSimplex n`, the number of coordinates exceeding
`j.castSucc` equals the number of cumulative coordinates `cumulDist (x i) j` at most `t`. -/
theorem card_gt_eq_card_cumulDist_le_of_mem_greedyInterval {n d : ℕ}
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n)
    {y : Fin d → Fin (n + 1)} {t : ℝ} (ht : t ∈ greedyInterval x y) (j : Fin n) :
    #{i : Fin d | j.castSucc < y i} = #{i : Fin d | cumulDist (x i) j ≤ t} := by
  rw [greedyInterval_def] at ht
  refine congrArg Finset.card ?_
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hti := Set.mem_iInter.mp ht.2 i
  rw [← cumulDistExt_castSucc_succ (x i) j]
  constructor
  · intro hlt
    have hle_idx : j.castSucc.succ ≤ (y i).castSucc := by
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      exact Nat.succ_le_of_lt hlt
    exact (monotone_cumulDistExt_of_mem_probSimplex (hx i) hle_idx).trans hti.1
  · intro hle
    by_contra hnot
    have hle_y : y i ≤ j.castSucc := le_of_not_gt hnot
    have hle_idx : (y i).succ ≤ j.castSucc.succ := Fin.succ_le_succ_iff.mpr hle_y
    have hgt := hti.2.trans_le (monotone_cumulDistExt_of_mem_probSimplex (hx i) hle_idx)
    linarith

private lemma volume_greedyInterval_ne_top {n d : ℕ}
    (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) (y : Fin d → Fin (n + 1)) :
    volume (greedyInterval x y) ≠ ⊤ := by
  have hsub : greedyInterval x y ⊆ Set.Ico (0 : ℝ) 1 := by
    rw [greedyInterval_def]
    exact Set.inter_subset_left
  refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
  rw [Real.volume_Ico]
  exact ENNReal.ofReal_ne_top

private lemma biUnion_greedyInterval_card_gt_eq {n d : ℕ}
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n)
    (j : Fin n) (k : ℕ) :
    (⋃ y ∈ Finset.univ.filter (fun y : Fin d → Fin (n + 1) ↦ #{i : Fin d | j.castSucc < y i} = k),
        greedyInterval x y) =
      {t ∈ Set.Ico (0 : ℝ) 1 | #{i : Fin d | cumulDist (x i) j ≤ t} = k} := by
  ext t
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, rfl, ht⟩
    have ht01 : t ∈ Set.Ico (0 : ℝ) 1 := by
      rw [greedyInterval_def] at ht
      exact ht.1
    exact ⟨ht01, (card_gt_eq_card_cumulDist_le_of_mem_greedyInterval hx ht j).symm⟩
  · rintro ⟨ht01, hcard⟩
    have hmem : t ∈ ⋃ y : Fin d → Fin (n + 1), greedyInterval x y := by
      rwa [iUnion_greedyInterval_of_mem_probSimplex hx]
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hmem
    exact ⟨y, (card_gt_eq_card_cumulDist_le_of_mem_greedyInterval hx hy j).trans hcard, hy⟩

private lemma setOf_card_cumulDist_le_eq_Ico {n d : ℕ}
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n)
    (j : Fin n) (r : Fin (d - 1)) :
    {t ∈ Set.Ico (0 : ℝ) 1 | #{i : Fin d | cumulDist (x i) j ≤ t} = r.1 + 1} =
      Set.Ico (cumulOrderStat x j ⟨r.1, by omega⟩) (cumulOrderStat x j ⟨r.1 + 1, by omega⟩) := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_Ico]
  have hle_lo : cumulOrderStat x j ⟨r.1, by omega⟩ ≤ t ↔
      r.1 < #{i : Fin d | cumulDist (x i) j ≤ t} := by
    rw [cumulOrderStat_def, TauCeti.orderStatistic_le_iff]
    simp_rw [cumulSlice_apply]
  have hlt_hi : t < cumulOrderStat x j ⟨r.1 + 1, by omega⟩ ↔
      ¬ (r.1 + 1 < #{i : Fin d | cumulDist (x i) j ≤ t}) := by
    rw [← not_le, cumulOrderStat_def, TauCeti.orderStatistic_le_iff]
    simp_rw [cumulSlice_apply]
  rw [hle_lo, hlt_hi]
  constructor
  · rintro ⟨_, hcard⟩
    omega
  · rintro ⟨h1, h2⟩
    have hcard : #{i : Fin d | cumulDist (x i) j ≤ t} = r.1 + 1 := by omega
    refine ⟨⟨?_, ?_⟩, hcard⟩
    · have h0 := (cumulOrderStat_mem_Icc_of_mem_probSimplex hx j ⟨r.1, by omega⟩).1
      exact h0.trans (hle_lo.mpr h1)
    · have h1_ub := (cumulOrderStat_mem_Icc_of_mem_probSimplex hx j ⟨r.1 + 1, by omega⟩).2
      exact (hlt_hi.mpr h2).trans_le h1_ub

/-- **Cumulative-Slice Formula for Generalized EMD.** For every $d$-tuple `x` of distributions in
`probSimplex n`, the generalized earth mover's distance `genEMD x` equals the sum over
`j : Fin n` of the $L^1$ dispersions `Real.l1Dispersion (cumulSlice x j)`. -/
theorem genEMD_eq_sum_l1Dispersion {n d : ℕ}
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, x i ∈ probSimplex n) :
    genEMD x = ∑ j : Fin n, Real.l1Dispersion (cumulSlice x j) := by
  rw [genEMD_eq_transportPlanCost_greedyPlan hx]
  simp_rw [gridCostArray_apply, l1Dispersion_fin_eq_sum_leeWeight_card_gt, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.range (d + 1))
    (g := fun y : Fin d → Fin (n + 1) ↦ #{i : Fin d | j.castSucc < y i})
    (fun y _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      simpa using Finset.card_le_univ ({i : Fin d | j.castSucc < y i} : Finset (Fin d)))))]
  have hfiber : ∀ k ∈ Finset.range (d + 1),
      (∑ y ∈ Finset.univ.filter (fun y : Fin d → Fin (n + 1) ↦ #{i : Fin d | j.castSucc < y i} = k),
          (leeWeight d #{i : Fin d | j.castSucc < y i} : ℝ) * greedyPlan x y) =
        (leeWeight d k : ℝ) *
          volume.real {t ∈ Set.Ico (0 : ℝ) 1 | #{i : Fin d | cumulDist (x i) j ≤ t} = k} := by
    intro k _
    let S := Finset.univ.filter fun y : Fin d → Fin (n + 1) ↦ #{i : Fin d | j.castSucc < y i} = k
    have hcongr : (∑ y ∈ S, (leeWeight d #{i : Fin d | j.castSucc < y i} : ℝ) * greedyPlan x y) =
        (leeWeight d k : ℝ) * ∑ y ∈ S, volume.real (greedyInterval x y) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2, greedyPlan_def]
    have hdisj : (S : Set (Fin d → Fin (n + 1))).PairwiseDisjoint (greedyInterval x) :=
      fun _ _ _ _ hne ↦ pairwise_disjoint_greedyInterval hx hne
    rw [hcongr, ← MeasureTheory.measureReal_biUnion_finset hdisj
      (fun y _ ↦ measurableSet_greedyInterval x y) (fun y _ ↦ volume_greedyInterval_ne_top x y),
      biUnion_greedyInterval_card_gt_eq hx j k]
  rw [Finset.sum_congr rfl hfiber, l1Dispersion_eq_sum_leeWeight_mul_orderStatDiff]
  let f : ℕ → ℝ := fun k ↦
    (leeWeight d k : ℝ) *
      volume.real {t ∈ Set.Ico (0 : ℝ) 1 | #{i : Fin d | cumulDist (x i) j ≤ t} = k}
  change ∑ k ∈ Finset.range (d + 1), f k = _
  have hf0 : f 0 = 0 := by simp [f]
  have hfd : f d = 0 := by simp [f]
  have hsub : ∑ k ∈ Finset.range (d + 1), f k = ∑ r : Fin (d - 1), f (r.1 + 1) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [hf0]
    · rw [Finset.sum_range_succ, hfd, add_zero, Finset.sum_range_eq_add_Ico _ hd, hf0, zero_add]
      refine Finset.sum_bij (fun k hk ↦ ⟨k - 1, by rw [Finset.mem_Ico] at hk; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          rw [Finset.mem_Ico] at hk₁ hk₂
          have hval := congrArg Fin.val h; dsimp at hval; omega)
        (fun r _ ↦ ⟨r.1 + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by ext; simp⟩)
        (fun k hk ↦ by rw [Finset.mem_Ico] at hk; congr 1; dsimp only; omega)
  rw [hsub]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  dsimp only [f]
  rw [setOf_card_cumulDist_le_eq_Ico hx j r, Measure.real, Real.volume_Ico,
    ← cumulOrderStatDiff_eq_sub, ENNReal.toReal_ofReal (cumulOrderStatDiff_nonneg x j r),
    cumulOrderStatDiff_def]

/-- For a single distribution `x : Fin 1 → EuclideanSpace ℝ (Fin (n + 1))` in `probSimplex n`,
`genEMD x = 0`. -/
theorem genEMD_one_dim_of_mem_probSimplex {n : ℕ}
    {x : Fin 1 → EuclideanSpace ℝ (Fin (n + 1))} (hx : x 0 ∈ probSimplex n) :
    genEMD x = 0 := by
  have hx' : ∀ i : Fin 1, x i ∈ probSimplex n := fun i ↦ by
    rw [Fin.eq_zero i]
    exact hx
  rw [genEMD_eq_sum_l1Dispersion hx']
  simp [l1Dispersion_one_dim]

/-- On the $0$-simplex `probSimplex 0` (a single ground point), `genEMD x = 0`. -/
theorem genEMD_zero_categories_of_mem_probSimplex {d : ℕ}
    {x : Fin d → EuclideanSpace ℝ (Fin 1)} (hx : ∀ i, x i ∈ probSimplex 0) :
    genEMD x = 0 := by
  rw [genEMD_eq_sum_l1Dispersion hx]
  simp

/-- Upper bound `genEMD x ≤ n * (d / 2 : ℝ)` for any tuple `x` of distributions in
`probSimplex n`. -/
theorem genEMD_le_mul_of_mem_probSimplex {n d : ℕ}
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n) :
    genEMD x ≤ n * (d / 2 : ℝ) := by
  rw [genEMD_eq_sum_l1Dispersion hx]
  have hslice : ∀ j : Fin n, Real.l1Dispersion (cumulSlice x j) ≤ (d / 2 : ℝ) := by
    intro j
    rw [l1Dispersion_eq_sum_orderStatistic_sub]
    have h1 :
        (∑ i : Fin (d / 2),
          (TauCeti.orderStatistic ⟨d - 1 - i.1, by omega⟩ (cumulSlice x j) -
            TauCeti.orderStatistic ⟨i.1, by omega⟩ (cumulSlice x j))) ≤
          ∑ _i : Fin (d / 2), (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← cumulOrderStat_def, ← cumulOrderStat_def]
      have hlo := (cumulOrderStat_mem_Icc_of_mem_probSimplex hx j ⟨i.1, by omega⟩).1
      have hhi := (cumulOrderStat_mem_Icc_of_mem_probSimplex hx j ⟨d - 1 - i.1, by omega⟩).2
      linarith
    have hdiv : ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) / 2 := by
      have hnat : 2 * (d / 2) ≤ d := Nat.mul_div_le d 2
      have hcast : (2 : ℝ) * ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hnat
      linarith
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at h1
    exact h1.trans hdiv
  calc
    (∑ j : Fin n, Real.l1Dispersion (cumulSlice x j)) ≤ ∑ _j : Fin n, (d / 2 : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ hslice j
    _ = n * (d / 2 : ℝ) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma genEMD_eq_indicator_sum_l1Dispersion {n d : ℕ} (hd : 0 < d) :
    (genEMD (n := n) (d := d)) =
      Set.indicator
        {x : Fin d → EuclideanSpace ℝ (Fin (n + 1)) |
          (∀ i j, 0 ≤ x i j) ∧ ∀ i, ∑ j, x i j = ∑ j, x ⟨0, hd⟩ j}
        (fun x ↦ ∑ j : Fin n, Real.l1Dispersion (cumulSlice x j)) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let E : Set (Fin d → EuclideanSpace ℝ (Fin (n + 1))) :=
    {x | (∀ i j, 0 ≤ x i j) ∧ ∀ i, ∑ j, x i j = ∑ j, x i₀ j}
  ext x
  by_cases hxE : x ∈ E
  · rw [Set.indicator_of_mem hxE]
    let s : ℝ := ∑ j, x i₀ j
    have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ hxE.1 i₀ j
    rcases hs_nonneg.eq_or_lt with hs0 | hs_pos
    · have hx_zero : x = 0 := by
        ext i j
        have hsum_i : ∑ k, x i k = 0 := (hxE.2 i).trans hs0.symm
        exact le_antisymm
          ((Finset.single_le_sum (fun k _ ↦ hxE.1 i k) (Finset.mem_univ j)).trans hsum_i.le)
          (hxE.1 i j)
      subst hx_zero
      have hslice0 :
          ∀ j : Fin n, cumulSlice (0 : Fin d → EuclideanSpace ℝ (Fin (n + 1))) j = 0 := fun j ↦ by
        ext i; rw [cumulSlice_apply, cumulDist_def]; simp
      simp_rw [hslice0, Real.l1Dispersion_zero, Finset.sum_const_zero]
      have hplan0 : IsTransportPlan (0 : Fin d → EuclideanSpace ℝ (Fin (n + 1))) 0 :=
        isTransportPlan_iff.mpr ⟨fun _ ↦ le_rfl, fun _ _ ↦ by simp⟩
      exact le_antisymm ((genEMD_le_transportPlanCost hplan0).trans_eq
        (by rw [transportPlanCost_def]; simp)) (genEMD_nonneg 0)
    · have hs_ne : s ≠ 0 := hs_pos.ne'
      let x' : Fin d → EuclideanSpace ℝ (Fin (n + 1)) := fun i ↦ s⁻¹ • x i
      have hx' : ∀ i, x' i ∈ probSimplex n := fun i ↦ mem_probSimplex_iff.mpr
        ⟨fun j ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (hxE.1 i j), by
          simp only [x', PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hxE.2 i]
          exact inv_mul_cancel₀ hs_ne⟩
      have hT_opt : IsTransportPlan x (fun y ↦ s * greedyPlan x' y) :=
        isTransportPlan_iff.mpr ⟨fun y ↦ mul_nonneg hs_pos.le (greedyPlan_nonneg x' y), fun i j ↦ by
          rw [← Finset.mul_sum, (isTransportPlan_greedyPlan hx').sum_eq i j]
          simp [x', smul_eq_mul, mul_inv_cancel_left₀ hs_ne]⟩
      have hcost_opt : transportPlanCost n d (fun y ↦ s * greedyPlan x' y) = s * genEMD x' := by
        rw [genEMD_eq_transportPlanCost_greedyPlan hx', transportPlanCost_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      have hle : genEMD x ≤ s * genEMD x' :=
        (genEMD_le_transportPlanCost hT_opt).trans_eq hcost_opt
      have hge : s * genEMD x' ≤ genEMD x := by
        rw [genEMD_def]
        refine le_csInf ⟨_, _, hT_opt, rfl⟩ ?_
        rintro _ ⟨T, hT, rfl⟩
        have hT' : IsTransportPlan x' (fun y ↦ s⁻¹ * T y) := isTransportPlan_iff.mpr
          ⟨fun y ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (hT.nonneg y), fun i j ↦ by
            rw [← Finset.mul_sum, hT.sum_eq i j]; simp [x', smul_eq_mul]⟩
        have hcost' :
            transportPlanCost n d (fun y ↦ s⁻¹ * T y) = s⁻¹ * transportPlanCost n d T := by
          rw [transportPlanCost_def, transportPlanCost_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
        exact (mul_le_mul_of_nonneg_left ((genEMD_le_transportPlanCost hT').trans_eq hcost')
          hs_pos.le).trans_eq (mul_inv_cancel_left₀ hs_ne _)
      have hscale_slice : ∀ j : Fin n, cumulSlice x j = s • cumulSlice x' j := fun j ↦ by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, cumulSlice_apply, cumulDist_def, x',
          PiLp.smul_apply, ← Finset.mul_sum]
        exact (mul_inv_cancel_left₀ hs_ne _).symm
      rw [le_antisymm hle hge, genEMD_eq_sum_l1Dispersion hx', Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hscale_slice j, Real.l1Dispersion_smul, abs_of_pos hs_pos]
  · rw [Set.indicator_of_notMem hxE, genEMD_def]
    have hempty : {T | IsTransportPlan x T} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun T hT ↦
      hxE ⟨fun i j ↦ (hT.sum_eq i j) ▸ Finset.sum_nonneg fun y _ ↦ hT.nonneg y,
        fun i ↦ (sum_univ_eq_sum_coord_of_isTransportPlan hT i).symm.trans
          (sum_univ_eq_sum_coord_of_isTransportPlan hT i₀)⟩
    rw [hempty, Set.image_empty, Real.sInf_empty]

/-- Borel measurability of `genEMD` on `Fin d → EuclideanSpace ℝ (Fin (n + 1))`. -/
@[fun_prop]
theorem measurable_genEMD {n d : ℕ} : Measurable (genEMD (n := n) (d := d)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show (genEMD (n := n) (d := 0)) = fun _ ↦ 0 from funext genEMD_zero_dim]
    exact measurable_const
  · rw [genEMD_eq_indicator_sum_l1Dispersion hd]
    have hF : Measurable fun x : Fin d → EuclideanSpace ℝ (Fin (n + 1)) ↦
        ∑ j : Fin n, Real.l1Dispersion (cumulSlice x j) :=
      Finset.measurable_sum _ fun j _ ↦ measurable_l1Dispersion.comp (measurable_cumulSlice j)
    have hclosed : IsClosed {x : Fin d → EuclideanSpace ℝ (Fin (n + 1)) |
        (∀ i j, 0 ≤ x i j) ∧ ∀ i, ∑ j, x i j = ∑ j, x ⟨0, hd⟩ j} := by
      rw [show {x : Fin d → EuclideanSpace ℝ (Fin (n + 1)) |
          (∀ i j, 0 ≤ x i j) ∧ ∀ i, ∑ j, x i j = ∑ j, x ⟨0, hd⟩ j} =
        (⋂ (i : Fin d) (j : Fin (n + 1)), {x | 0 ≤ x i j}) ∩
          ⋂ i : Fin d, {x | ∑ j, x i j = ∑ j, x ⟨0, hd⟩ j} by ext x; simp]
      refine IsClosed.inter ?_ ?_
      · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_le continuous_const ((PiLp.continuous_apply 2 _ j).comp (continuous_apply i))
      · exact isClosed_iInter fun i ↦ isClosed_eq
          (continuous_finsetSum _ fun j _ ↦
            (PiLp.continuous_apply 2 _ j).comp (continuous_apply i))
          (continuous_finsetSum _ fun j _ ↦
            (PiLp.continuous_apply 2 _ j).comp (continuous_apply (⟨0, hd⟩ : Fin d)))
    exact hF.indicator hclosed.measurableSet

/-- Almost-everywhere measurability of `genEMD` with respect to any measure `μ`. -/
@[fun_prop]
theorem aemeasurable_genEMD {n d : ℕ}
    {μ : Measure (Fin d → EuclideanSpace ℝ (Fin (n + 1)))} :
    AEMeasurable (genEMD (n := n) (d := d)) μ :=
  measurable_genEMD.aemeasurable

/-- For any measure `μ` supported almost everywhere on `(probSimplex n)^d`, `genEMD` agrees
`μ`-almost everywhere with `x ↦ ∑ j : Fin n, Real.l1Dispersion (cumulSlice x j)`. -/
theorem ae_eq_sum_l1Dispersion_of_ae_mem_probSimplex {n d : ℕ}
    {μ : Measure (Fin d → EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : ∀ᵐ x ∂μ, ∀ i, x i ∈ probSimplex n) :
    (genEMD (n := n) (d := d)) =ᵐ[μ]
      fun x ↦ ∑ j : Fin n, Real.l1Dispersion (cumulSlice x j) :=
  hμ.mono fun _ hx ↦ genEMD_eq_sum_l1Dispersion hx

/-- For any finite measure `μ` supported almost everywhere on `(probSimplex n)^d`, `genEMD` is
`μ`-integrable. -/
theorem integrable_genEMD_of_ae_mem_probSimplex {n d : ℕ}
    {μ : Measure (Fin d → EuclideanSpace ℝ (Fin (n + 1)))} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ∀ i, x i ∈ probSimplex n) :
    Integrable (genEMD (n := n) (d := d)) μ := by
  refine Integrable.of_mem_Icc 0 (n * (d / 2 : ℝ)) aemeasurable_genEMD ?_
  filter_upwards [hμ] with x hx
  exact ⟨genEMD_nonneg x, genEMD_le_mul_of_mem_probSimplex hx⟩

/-! ### 4. Equalizing distributions and $1$-Wasserstein barycenter -/

/-- The common distribution in `EuclideanSpace ℝ (Fin (n + 1))` produced from a transport plan `T`
and a target-site map `a : (Fin d → Fin (n + 1)) → Fin (n + 1)`, with $k$-th coordinate
`∑ y with a y = k, T y`. -/
def equalizedDist {n d : ℕ} (T : (Fin d → Fin (n + 1)) → ℝ)
    (a : (Fin d → Fin (n + 1)) → Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm fun k ↦ ∑ y with a y = k, T y

/-- Definitional expansion of `equalizedDist`. -/
theorem equalizedDist_def {n d : ℕ} (T : (Fin d → Fin (n + 1)) → ℝ)
    (a : (Fin d → Fin (n + 1)) → Fin (n + 1)) :
    equalizedDist T a =
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm fun k ↦ ∑ y with a y = k, T y := by rfl

@[simp, grind =]
theorem equalizedDist_apply {n d : ℕ} (T : (Fin d → Fin (n + 1)) → ℝ)
    (a : (Fin d → Fin (n + 1)) → Fin (n + 1)) (k : Fin (n + 1)) :
    equalizedDist T a k = ∑ y with a y = k, T y := by rfl

/-- Mass replacement along site minimizers `a y : Fin (n + 1)` of `∑ i, |(y i : ℝ) - (a y : ℝ)|`:
for `0 < d`, `x i ∈ probSimplex n`, and `IsTransportPlan x T`, `equalizedDist T a` lies in
`probSimplex n`, equals the result of moving `T y` units of mass in each `x i` from coordinate
`y i` to `a y`, and has total replacement cost `transportPlanCost n d T`. -/
theorem equalizedDist_mem_probSimplex_and_repl {n d : ℕ} (hd : 0 < d)
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n)
    {T : (Fin d → Fin (n + 1)) → ℝ} (hT : IsTransportPlan x T)
    {a : (Fin d → Fin (n + 1)) → Fin (n + 1)}
    (ha : ∀ y, (∑ i : Fin d, |(y i : ℝ) - (a y : ℝ)|) = gridCostArray n d y) :
    equalizedDist T a ∈ probSimplex n ∧
      (∀ i : Fin d,
        x i +
          (∑ y : Fin d → Fin (n + 1),
            T y • (EuclideanSpace.single (a y) (1 : ℝ) - EuclideanSpace.single (y i) (1 : ℝ))) =
          equalizedDist T a) ∧
      (∑ y : Fin d → Fin (n + 1), (∑ i : Fin d, |(y i : ℝ) - (a y : ℝ)|) * T y) =
        transportPlanCost n d T := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_probSimplex_iff]
    refine ⟨fun k ↦ Finset.sum_nonneg fun y _ ↦ hT.nonneg y, ?_⟩
    simp_rw [equalizedDist_apply]
    rw [Finset.sum_fiberwise_of_maps_to (g := a) (fun _ _ ↦ Finset.mem_univ _)]
    exact hT.sum_univ_eq_one hd hx
  · intro i
    let e := EuclideanSpace.equiv (Fin (n + 1)) ℝ
    apply e.injective
    ext k
    simp only [map_add, map_sum, map_smul, map_sub, Finset.sum_apply, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have he_app : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), e v k = v k := fun _ ↦ rfl
    simp_rw [he_app, equalizedDist_apply, EuclideanSpace.single, PiLp.single_apply]
    have hrepl :
        (∑ y : Fin d → Fin (n + 1),
          T y * ((if a y = k then (1 : ℝ) else 0) - (if y i = k then (1 : ℝ) else 0))) =
          (∑ y with a y = k, T y) - ∑ y with y i = k, T y := by
      simp_rw [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, ← Finset.sum_filter]
    have hvec :
        (∑ y : Fin d → Fin (n + 1),
          T y * ((if k = a y then (1 : ℝ) else 0) - (if k = y i then (1 : ℝ) else 0))) =
          (∑ y with a y = k, T y) - ∑ y with y i = k, T y := by
      simpa only [eq_comm] using hrepl
    rw [hvec, hT.sum_eq i k]
    ring
  · rw [transportPlanCost_def]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [ha y]

/-- Extended median cumulative distribution on `Fin (n + 2)` for `x` (`0 < d`), taking value `0`
at `0`, `cumulOrderStat x ⟨k - 1, _⟩ ⟨(d - 1) / 2, _⟩` on interior indices `1 ≤ k ≤ n`, and `1` at
`Fin.last (n + 1)`. -/
def medianCumulExt {n d : ℕ} (hd : 0 < d)
    (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) (k : Fin (n + 2)) : ℝ :=
  if hk0 : k.1 = 0 then 0
  else if hkn : k.1 ≤ n then cumulOrderStat x ⟨k.1 - 1, by omega⟩ ⟨(d - 1) / 2, by omega⟩
  else 1

/-- Definitional expansion of `medianCumulExt`. -/
theorem medianCumulExt_def {n d : ℕ} (hd : 0 < d)
    (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) (k : Fin (n + 2)) :
    medianCumulExt hd x k =
      if hk0 : k.1 = 0 then 0
      else if hkn : k.1 ≤ n then cumulOrderStat x ⟨k.1 - 1, by omega⟩ ⟨(d - 1) / 2, by omega⟩
      else 1 := by rfl

private lemma orderStatistic_mono_tuple {d : ℕ} {u v : Fin d → ℝ} (huv : ∀ i, u i ≤ v i)
    (q : Fin d) :
    TauCeti.orderStatistic q u ≤ TauCeti.orderStatistic q v := by
  rw [TauCeti.orderStatistic_le_iff]
  have hv : q.1 < #{i : Fin d | v i ≤ TauCeti.orderStatistic q v} :=
    (TauCeti.orderStatistic_le_iff q v (TauCeti.orderStatistic q v)).mp le_rfl
  refine hv.trans_le (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (huv i).trans hi

private lemma monotone_medianCumulExt {n d : ℕ} (hd : 0 < d)
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n) :
    Monotone (medianCumulExt hd x) := by
  intro k₁ k₂ hk
  have hk' : k₁.1 ≤ k₂.1 := hk
  rw [medianCumulExt_def, medianCumulExt_def]
  split_ifs with h10 h20 h2n h1n h2n'
  · exact le_rfl
  · exact (cumulOrderStat_mem_Icc_of_mem_probSimplex hx ⟨k₂.1 - 1, by omega⟩ _).1
  · norm_num
  · omega
  · rw [cumulOrderStat_def, cumulOrderStat_def]
    refine orderStatistic_mono_tuple (fun i ↦ ?_) _
    rw [cumulSlice_apply, cumulSlice_apply]
    exact monotone_cumulDist_of_mem_probSimplex (hx i) (Fin.mk_le_mk.mpr (by omega))
  · exact (cumulOrderStat_mem_Icc_of_mem_probSimplex hx ⟨k₁.1 - 1, by omega⟩ _).2
  · omega
  · omega
  · exact le_rfl

/-- Canonical $1$-Wasserstein barycenter of `x : Fin d → EuclideanSpace ℝ (Fin (n + 1))` (`0 < d`),
defined as the vector whose cumulative distribution at `j : Fin n` is the median order statistic
`cumulOrderStat x j ⟨(d - 1) / 2, _⟩`. -/
def medianBarycenter {n d : ℕ} (hd : 0 < d)
    (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm fun j ↦
    medianCumulExt hd x j.succ - medianCumulExt hd x j.castSucc

/-- Definitional expansion of `medianBarycenter`. -/
theorem medianBarycenter_def {n d : ℕ} (hd : 0 < d)
    (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) :
    medianBarycenter hd x =
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm fun j ↦
        medianCumulExt hd x j.succ - medianCumulExt hd x j.castSucc := by rfl

@[simp, grind =]
theorem medianBarycenter_apply {n d : ℕ} (hd : 0 < d)
    (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    medianBarycenter hd x j =
      medianCumulExt hd x j.succ - medianCumulExt hd x j.castSucc := by rfl

private lemma sum_Iic_medianBarycenter {n d : ℕ} (hd : 0 < d)
    (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) (r : Fin (n + 1)) :
    (∑ k ∈ Finset.Iic r, medianBarycenter hd x k) = medianCumulExt hd x r.succ := by
  let g : ℕ → ℝ := fun m ↦ if hm : m < n + 2 then medianCumulExt hd x ⟨m, hm⟩ else 0
  have hsum : (∑ k ∈ Finset.Iic r, medianBarycenter hd x k) =
      ∑ m ∈ Finset.range (r.1 + 1), (g (m + 1) - g m) :=
    Finset.sum_bij (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hk))))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
        Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))), rfl⟩)
      (fun k _ ↦ by
        have hk1 : k.1 + 1 < n + 2 := by omega
        have hk0 : k.1 < n + 2 := by omega
        simp only [medianBarycenter_apply, g, hk1, hk0, ↓reduceDIte]
        rfl)
  have hr1 : r.1 + 1 < n + 2 := by omega
  have htop : g (r.1 + 1) = medianCumulExt hd x r.succ := by simp only [g, hr1, ↓reduceDIte]; rfl
  have hbot : g 0 = 0 := by simp [g, medianCumulExt_def]
  rw [hsum, Finset.sum_range_sub, htop, hbot, sub_zero]

/-- When `0 < d` and every `x i` lies in `probSimplex n`, `medianBarycenter hd x` belongs to
`probSimplex n`. -/
theorem medianBarycenter_mem_probSimplex {n d : ℕ} (hd : 0 < d)
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n) :
    medianBarycenter hd x ∈ probSimplex n := by
  rw [mem_probSimplex_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [medianBarycenter_apply, sub_nonneg]
    exact monotone_medianCumulExt hd hx (Fin.castSucc_le_succ j)
  · have huniv : (Finset.univ : Finset (Fin (n + 1))) = Finset.Iic (Fin.last n) := by
      ext k; simp [Fin.le_last]
    rw [huniv, sum_Iic_medianBarycenter hd x (Fin.last n), medianCumulExt_def]
    simp

/-- The cumulative distribution of `medianBarycenter hd x` at `j : Fin n` is the median order
statistic `cumulOrderStat x j ⟨(d - 1) / 2, _⟩`. -/
@[simp, grind =]
theorem cumulDist_medianBarycenter {n d : ℕ} (hd : 0 < d)
    (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) :
    cumulDist (medianBarycenter hd x) j =
      cumulOrderStat x j ⟨(d - 1) / 2, by omega⟩ := by
  rw [cumulDist_def, sum_Iic_medianBarycenter hd x j.castSucc, medianCumulExt_def]
  have hjn : j.1 + 1 ≤ n := j.2
  simp [hjn]

private lemma genEMD_pair_eq_sum_abs_cumulDist {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ probSimplex n) (hv : v ∈ probSimplex n) :
    genEMD ![u, v] = ∑ j : Fin n, |cumulDist u j - cumulDist v j| := by
  have huv : ∀ i : Fin 2, ![u, v] i ∈ probSimplex n := Fin.forall_fin_two.mpr ⟨hu, hv⟩
  rw [genEMD_eq_sum_l1Dispersion huv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.l1Dispersion_fin_two, cumulSlice_apply, cumulSlice_apply]
  rfl

/-- At `medianBarycenter hd x`, the sum of pairwise distances `∑ i, genEMD ![x i, b]` equals
`genEMD x`. -/
theorem sum_pair_genEMD_medianBarycenter {n d : ℕ} (hd : 0 < d)
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n) :
    (∑ i : Fin d, genEMD ![x i, medianBarycenter hd x]) = genEMD x := by
  simp_rw [genEMD_pair_eq_sum_abs_cumulDist (hx _) (medianBarycenter_mem_probSimplex hd hx),
    cumulDist_medianBarycenter]
  rw [Finset.sum_comm, genEMD_eq_sum_l1Dispersion hx]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.l1Dispersion_eq_sum_orderStatistic hd (cumulSlice x j), cumulOrderStat_def]
  simp_rw [cumulSlice_apply]

/-- Minimum-equalization characterization of `genEMD`: for `0 < d` and `x i ∈ probSimplex n`,
`genEMD x` is the minimum over all target distributions `b ∈ probSimplex n` of the sum of pairwise
distances `∑ i : Fin d, genEMD ![x i, b]`, attained at `medianBarycenter hd x`. -/
theorem isLeast_sum_pair_genEMD {n d : ℕ} (hd : 0 < d)
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n) :
    IsLeast ((fun b ↦ ∑ i : Fin d, genEMD ![x i, b]) '' probSimplex n) (genEMD x) := by
  refine ⟨⟨medianBarycenter hd x, medianBarycenter_mem_probSimplex hd hx,
    sum_pair_genEMD_medianBarycenter hd hx⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  dsimp only
  simp_rw [genEMD_pair_eq_sum_abs_cumulDist (hx _) hb]
  rw [Finset.sum_comm, genEMD_eq_sum_l1Dispersion hx]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [cumulSlice_apply] using
    Real.l1Dispersion_le_sum_abs_sub (cumulSlice x j) (cumulDist b j)

end ProbabilityTheory

end
