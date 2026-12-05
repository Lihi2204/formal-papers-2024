module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huayan Zhang, Ruibin Bai, Tie-Yan Liu, Jiawei Li, Bingchen Lin, and Jianfeng Ren,
"Pattern based learning and optimisation through pricing for bin packing problem",
arXiv:2409.04456, https://arxiv.org/abs/2409.04456.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical formulations, algorithms, and results formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2409_04456.Formulation
public import Papers.arxiv_2409_04456.LagrangianDuality

/-!
# Column Generation, Pricing Subproblem, and LP Optimality

Formalization of Section 4.3 (Restricted Master Problem, LP relaxation and dual shadow prices,
knapsack pricing subproblem, global LP optimality criterion, and finite termination of column
generation) of Huayan Zhang, Ruibin Bai, Tie-Yan Liu, Jiawei Li, Bingchen Lin, and Jianfeng Ren,
*Pattern based learning and optimisation through pricing for bin packing problem*
(`arXiv:2409.04456`), together with the pattern-LP Lagrangian discrepancy witness and a concrete
LP-vs-IP integrality gap witness.

## Main declarations
- **Restricted Master LP (Section 4.3)**: `unitCost`, `patternMatrix`, `singletonPattern`,
  `singletonPatternFinset`, `singletonPatternFinset_subset_feasiblePatternFinset`,
  `exists_rmp_primalFeasible`, `isIneqDualFeasible_zero`, `exists_rmp_primal_dual_optimal`.
- **Pricing subproblem & global optimality**: `reducedCost`, `dualSlack_patternMatrix_apply`,
  `isIneqDualFeasible_patternMatrix_iff`, `IsPricingOptimal`, `zero_isFeasiblePattern`,
  `zero_mem_feasiblePatternFinset`, `exists_isPricingOptimal`, `extendPatternWeights`,
  `rmp_optimal_obj_antitone`, `rmp_optimal_obj_unique`, `rmp_optimal_on_full_of_pricing_nonneg`,
  `rmp_optimal_on_full_of_isPricingOptimal`.
- **Column generation loop & termination**: `not_mem_of_isIneqDualFeasible_of_reducedCost_neg`,
  `rmpStepSol`, `pricingStepSol`, `columnGenLoop`, `columnGenRun`, `columnGenLoop_spec`,
  `columnGenRun_terminates_optimal`.
- **Lagrangian discrepancy & integrality gap witnesses**: `patternLPProgram`,
  `fullPatternLPProgram`, `patternLPProgram_isFeasible_iff`, `patternLPProgram_isOptimal_iff`,
  `patternLPProgram_lagrangian_eq`, `erratum1_patternLP_lagrangian_min_infeasible`,
  `exists_columnGen_pricing_and_integrality_gap`.

## Source correspondence (`main.tex`)
- Section 4.3 (`\label{sec:planning}`, ll. 542–558): Restricted Master Problem on `P ⊆ Q`,
  initial single-item pattern set `singletonPatternFinset`, shadow prices `δ`, LP relaxation
  strong duality (`exists_rmp_primal_dual_optimal`).
- Eqs. (`\label{eqn:pricing_obj}`, `\label{eqn:pricing_constr}`, ll. 551–555):
  `reducedCost`, `IsPricingOptimal`, `exists_isPricingOptimal`.
- Section 4.3 & Algorithm 1 (`\label{algo:planning}`, ll. 556, 583–595): global optimality
  criterion `rmp_optimal_on_full_of_pricing_nonneg`, strict column growth
  `not_mem_of_isIneqDualFeasible_of_reducedCost_neg`, finite termination
  `columnGenRun_terminates_optimal`, and LP-vs-IP gap
  `exists_columnGen_pricing_and_integrality_gap`.
- Section 2.3 (l. 416) instantiated on the pattern LP: `patternLPProgram`,
  `erratum1_patternLP_lagrangian_min_infeasible` (see `README.md` Formalization Notes).
-/

@[expose] public section

open scoped Matrix

namespace Papers.«arxiv_2409_04456»

/-! ### Restricted Master LP Formulation and Feasibility -/

section RestrictedMasterLP

/-- Unit objective cost vector `fun _ ↦ 1` for the pattern-based LP over `P`. -/
def unitCost {ι : Type*} (P : Finset (ι → ℕ)) : P → ℝ := fun _ ↦ 1

lemma unitCost_def {ι : Type*} (P : Finset (ι → ℕ)) : unitCost P = fun _ ↦ 1 := rfl

@[simp, grind =]
lemma unitCost_apply {ι : Type*} (P : Finset (ι → ℕ)) (p : P) : unitCost P p = 1 := rfl

/-- The objective `unitCost P ⬝ᵥ z` equals the total fractional bin count `∑ p : P, z p`. -/
theorem unitCost_dotProduct {ι : Type*} (P : Finset (ι → ℕ)) (z : P → ℝ) :
    unitCost P ⬝ᵥ z = ∑ p : P, z p := by
  simp [dotProduct]

/-- Pattern incidence matrix for `P`: entry `(t, p)` is the multiplicity `(p.1 t : ℝ)`. -/
def patternMatrix {ι : Type*} (P : Finset (ι → ℕ)) : Matrix ι P ℝ :=
  Matrix.of fun t p ↦ (p.1 t : ℝ)

lemma patternMatrix_def {ι : Type*} (P : Finset (ι → ℕ)) :
    patternMatrix P = Matrix.of fun t p ↦ (p.1 t : ℝ) := rfl

@[simp, grind =]
lemma patternMatrix_apply {ι : Type*} (P : Finset (ι → ℕ)) (t : ι) (p : P) :
    patternMatrix P t p = (p.1 t : ℝ) := rfl

/-- Evaluation of `(patternMatrix P *ᵥ z) t` as the weighted item count `∑ p : P, p.1 t * z p`. -/
theorem patternMatrix_mulVec_apply {ι : Type*} (P : Finset (ι → ℕ)) (z : P → ℝ) (t : ι) :
    (patternMatrix P *ᵥ z) t = ∑ p : P, (p.1 t : ℝ) * z p := by
  simp [Matrix.mulVec, dotProduct]

/-- Evaluation of `((patternMatrix P)ᵀ *ᵥ δ) p` as `∑ t, δ t * p.1 t`. -/
theorem transpose_patternMatrix_mulVec_apply {ι : Type*} [Fintype ι] (P : Finset (ι → ℕ))
    (δ : ι → ℝ) (p : P) :
    ((patternMatrix P)ᵀ *ᵥ δ) p = ∑ t : ι, δ t * (p.1 t : ℝ) := by
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Single-item-type pattern placing one item of type `t` and zero of all other types. -/
def singletonPattern {ι : Type*} [DecidableEq ι] (t : ι) : ι → ℕ :=
  fun t' ↦ if t' = t then 1 else 0

lemma singletonPattern_def {ι : Type*} [DecidableEq ι] (t : ι) :
    singletonPattern t = fun t' ↦ if t' = t then 1 else 0 := rfl

@[simp, grind =]
lemma singletonPattern_apply {ι : Type*} [DecidableEq ι] (t t' : ι) :
    singletonPattern t t' = if t' = t then 1 else 0 := rfl

/-- Injectivity of `singletonPattern`. -/
theorem singletonPattern_injective {ι : Type*} [DecidableEq ι] :
    Function.Injective (singletonPattern (ι := ι)) := by
  intro t₁ t₂ h
  have h1 := congrFun h t₁
  simp only [singletonPattern_apply, ↓reduceIte] at h1
  by_contra hne
  simp [hne] at h1

/-- Initial pattern set containing one single-item pattern for every item type `t : ι`. -/
def singletonPatternFinset (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι → ℕ) :=
  Finset.univ.image singletonPattern

lemma singletonPatternFinset_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    singletonPatternFinset ι = Finset.univ.image singletonPattern := rfl

@[simp, grind =]
lemma mem_singletonPatternFinset_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ} :
    p ∈ singletonPatternFinset ι ↔ ∃ t : ι, singletonPattern t = p := by
  simp [singletonPatternFinset_def]

/-- Every `singletonPattern t` belongs to `singletonPatternFinset ι`. -/
theorem singletonPattern_mem_singletonPatternFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι) : singletonPattern t ∈ singletonPatternFinset ι :=
  mem_singletonPatternFinset_iff.2 ⟨t, rfl⟩

/-- When all item sizes are strictly positive and at most `B`, all singleton patterns belong to
`feasiblePatternFinset B s`. -/
theorem singletonPatternFinset_subset_feasiblePatternFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ℝ} {s : ι → ℝ} (hsPos : ∀ t, 0 < s t) (hsLe : ∀ t, s t ≤ B) :
    singletonPatternFinset ι ⊆ feasiblePatternFinset B s := by
  intro p hp
  obtain ⟨t, rfl⟩ := mem_singletonPatternFinset_iff.1 hp
  rw [mem_feasiblePatternFinset_iff hsPos, isFeasiblePattern_iff]
  have hsum : ∑ t' : ι, (singletonPattern t t' : ℝ) * s t' = s t := by
    simp [singletonPattern_apply]
  exact hsum.trans_le (hsLe t)

/-- If `P` contains all singleton patterns and `q ≥ 0`, the RMP LP is primal feasible. -/
theorem exists_rmp_primalFeasible {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Finset (ι → ℕ)} {q : ι → ℝ}
    (hsub : singletonPatternFinset ι ⊆ P) (hq : ∀ t, 0 ≤ q t) :
    ∃ z : P → ℝ, LinearProgramming.IsIneqPrimalFeasible (patternMatrix P) q z := by
  classical
  let z : P → ℝ := fun p ↦ ∑ t : ι, if p.1 = singletonPattern t then q t else 0
  refine ⟨z, LinearProgramming.isIneqPrimalFeasible_iff.2 ⟨fun t ↦ ?_, fun p ↦ ?_⟩⟩
  · let p₀ : P := ⟨singletonPattern t, hsub (singletonPattern_mem_singletonPatternFinset t)⟩
    have hnonneg : ∀ p : P, 0 ≤ (p.1 t : ℝ) * z p := fun p ↦
      mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun t' _ ↦ by split_ifs <;> [exact hq t'; exact le_rfl])
    have hsingle : (p₀.1 t : ℝ) * z p₀ ≤ (patternMatrix P *ᵥ z) t := by
      rw [patternMatrix_mulVec_apply]
      exact Finset.single_le_sum (fun p _ ↦ hnonneg p) (Finset.mem_univ p₀)
    have hzp₀ : z p₀ = q t := by
      dsimp [z, p₀]
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ hne
        simp [singletonPattern_injective.ne hne.symm]
      · intro ht
        exact absurd (Finset.mem_univ t) ht
    have hp₀t : (p₀.1 t : ℝ) = 1 := by simp [p₀]
    rw [hp₀t, one_mul, hzp₀] at hsingle
    exact hsingle
  · exact Finset.sum_nonneg fun t _ ↦ by split_ifs <;> [exact hq t; exact le_rfl]

/-- Zero multipliers `0 : ι → ℝ` are dual feasible for the RMP LP on any pattern set `P`. -/
theorem isIneqDualFeasible_zero {ι : Type*} [Fintype ι] (P : Finset (ι → ℕ)) :
    LinearProgramming.IsIneqDualFeasible (patternMatrix P) (unitCost P) 0 := by
  rw [LinearProgramming.isIneqDualFeasible_iff]
  refine ⟨fun p ↦ ?_, fun _ ↦ le_rfl⟩
  simp [Matrix.mulVec_zero]

/-- Whenever `P` contains all singleton patterns and `q ≥ 0`, strong LP duality yields optimal
primal pattern weights `zStar` and dual shadow prices `deltaStar` for the RMP LP with zero
duality gap. -/
theorem exists_rmp_primal_dual_optimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Finset (ι → ℕ)} {q : ι → ℝ}
    (hsub : singletonPatternFinset ι ⊆ P) (hq : ∀ t, 0 ≤ q t) :
    ∃ (zStar : P → ℝ) (deltaStar : ι → ℝ),
      LinearProgramming.IsIneqPrimalOptimal (patternMatrix P) q (unitCost P) zStar ∧
        LinearProgramming.IsIneqDualOptimal (patternMatrix P) q (unitCost P) deltaStar ∧
        unitCost P ⬝ᵥ zStar = q ⬝ᵥ deltaStar :=
  LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible
    (exists_rmp_primalFeasible hsub hq) ⟨0, isIneqDualFeasible_zero P⟩

end RestrictedMasterLP

/-! ### Pricing Subproblem and Global LP Optimality -/

section PricingAndGlobalOptimality

/-- Reduced cost `1 - ∑ t, δ t * p t` of pattern `p` under shadow prices `δ`
(`eqn:pricing_obj`). -/
def reducedCost {ι : Type*} [Fintype ι] (δ : ι → ℝ) (p : ι → ℕ) : ℝ :=
  1 - ∑ t, δ t * (p t : ℝ)

lemma reducedCost_def {ι : Type*} [Fintype ι] (δ : ι → ℝ) (p : ι → ℕ) :
    reducedCost δ p = 1 - ∑ t, δ t * (p t : ℝ) := rfl

/-- Reduced cost written via dot product with the real cast of `p`. -/
theorem reducedCost_eq_sub_dotProduct {ι : Type*} [Fintype ι] (δ : ι → ℝ) (p : ι → ℕ) :
    reducedCost δ p = 1 - δ ⬝ᵥ fun t ↦ (p t : ℝ) := rfl

/-- The LP dual slack on column `p : P` equals `reducedCost δ p.1`. -/
theorem dualSlack_patternMatrix_apply {ι : Type*} [Fintype ι] (P : Finset (ι → ℕ))
    (δ : ι → ℝ) (p : P) :
    LinearProgramming.dualSlack (patternMatrix P) (unitCost P) δ p = reducedCost δ p.1 := by
  rw [LinearProgramming.dualSlack_apply, unitCost_apply, transpose_patternMatrix_mulVec_apply,
    reducedCost_def]

/-- Dual feasibility for the RMP LP on `P` holds iff `δ ≥ 0` and every `p ∈ P` has nonnegative
reduced cost. -/
theorem isIneqDualFeasible_patternMatrix_iff {ι : Type*} [Fintype ι] (P : Finset (ι → ℕ))
    (δ : ι → ℝ) :
    LinearProgramming.IsIneqDualFeasible (patternMatrix P) (unitCost P) δ ↔
      (∀ p ∈ P, 0 ≤ reducedCost δ p) ∧ (∀ t, 0 ≤ δ t) := by
  rw [LinearProgramming.isIneqDualFeasible_iff]
  refine and_congr ⟨fun h p hp ↦ ?_, fun h p ↦ ?_⟩ Iff.rfl
  · have hp' := h ⟨p, hp⟩
    rw [transpose_patternMatrix_mulVec_apply, unitCost_apply] at hp'
    rw [reducedCost_def]
    linarith
  · rw [transpose_patternMatrix_mulVec_apply, unitCost_apply]
    have hrc := h p.1 p.2
    rw [reducedCost_def] at hrc
    linarith

/-- Optimality predicate for the knapsack pricing subproblem (`eqn:pricing_obj` and
`eqn:pricing_constr`): `pStar` is feasible and minimizes `reducedCost δ` over all feasible
patterns. -/
def IsPricingOptimal {ι : Type*} [Fintype ι] (B : ℝ) (s δ : ι → ℝ) (pStar : ι → ℕ) : Prop :=
  IsFeasiblePattern B s pStar ∧ ∀ p, IsFeasiblePattern B s p → reducedCost δ pStar ≤ reducedCost δ p

lemma isPricingOptimal_def {ι : Type*} [Fintype ι] (B : ℝ) (s δ : ι → ℝ) (pStar : ι → ℕ) :
    IsPricingOptimal B s δ pStar =
      (IsFeasiblePattern B s pStar ∧
        ∀ p, IsFeasiblePattern B s p → reducedCost δ pStar ≤ reducedCost δ p) := rfl

@[simp, grind =]
lemma isPricingOptimal_iff {ι : Type*} [Fintype ι] {B : ℝ} {s δ : ι → ℝ} {pStar : ι → ℕ} :
    IsPricingOptimal B s δ pStar ↔
      IsFeasiblePattern B s pStar ∧
        ∀ p, IsFeasiblePattern B s p → reducedCost δ pStar ≤ reducedCost δ p := Iff.rfl

/-- An optimal pricing pattern is feasible for capacity `B`. -/
theorem IsPricingOptimal.isFeasiblePattern {ι : Type*} [Fintype ι] {B : ℝ} {s δ : ι → ℝ}
    {pStar : ι → ℕ} (h : IsPricingOptimal B s δ pStar) : IsFeasiblePattern B s pStar := h.1

/-- An optimal pricing pattern achieves minimum reduced cost among all feasible patterns. -/
theorem IsPricingOptimal.le_reducedCost {ι : Type*} [Fintype ι] {B : ℝ} {s δ : ι → ℝ}
    {pStar : ι → ℕ} (h : IsPricingOptimal B s δ pStar) {p : ι → ℕ}
    (hp : IsFeasiblePattern B s p) : reducedCost δ pStar ≤ reducedCost δ p := h.2 p hp

/-- The zero pattern `0` is feasible whenever bin capacity `B ≥ 0`. -/
theorem zero_isFeasiblePattern {ι : Type*} [Fintype ι] {B : ℝ} (hB : 0 ≤ B) (s : ι → ℝ) :
    IsFeasiblePattern B s 0 := by
  rw [isFeasiblePattern_iff]
  simpa using hB

/-- The zero pattern belongs to `feasiblePatternFinset B s` when `0 ≤ B` and `∀ t, 0 < s t`. -/
theorem zero_mem_feasiblePatternFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ℝ} {s : ι → ℝ} (hB : 0 ≤ B) (hs : ∀ t, 0 < s t) :
    (0 : ι → ℕ) ∈ feasiblePatternFinset B s :=
  (mem_feasiblePatternFinset_iff hs).2 (zero_isFeasiblePattern hB s)

/-- Existence of a pricing minimizer `pStar ∈ feasiblePatternFinset B s` when `0 ≤ B` and all item
sizes are strictly positive. -/
theorem exists_isPricingOptimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ℝ} {s : ι → ℝ} (hB : 0 ≤ B) (hs : ∀ t, 0 < s t) (δ : ι → ℝ) :
    ∃ pStar ∈ feasiblePatternFinset B s, IsPricingOptimal B s δ pStar := by
  obtain ⟨pStar, hpMem, hmin⟩ :=
    Finset.exists_min_image (feasiblePatternFinset B s) (reducedCost δ)
      ⟨0, zero_mem_feasiblePatternFinset hB hs⟩
  refine ⟨pStar, hpMem, (mem_feasiblePatternFinset_iff hs).1 hpMem, fun p hp ↦ ?_⟩
  exact hmin p ((mem_feasiblePatternFinset_iff hs).2 hp)

/-- Zero-extension of pattern weights `z : P → ℝ` to `Q → ℝ` (assigning `0` outside `P`). -/
noncomputable def extendPatternWeights {ι : Type*} (P Q : Finset (ι → ℕ)) (z : P → ℝ) :
    Q → ℝ :=
  fun p ↦ @dite _ (p.1 ∈ P) (Classical.propDecidable _) (fun hp ↦ z ⟨p.1, hp⟩) (fun _ ↦ 0)

lemma extendPatternWeights_def {ι : Type*} (P Q : Finset (ι → ℕ)) (z : P → ℝ) :
    extendPatternWeights P Q z = fun p ↦
      @dite _ (p.1 ∈ P) (Classical.propDecidable _) (fun hp ↦ z ⟨p.1, hp⟩) (fun _ ↦ 0) := rfl

/-- Evaluation of `extendPatternWeights` at a pattern belonging to `P`. -/
theorem extendPatternWeights_apply_mem {ι : Type*} {P Q : Finset (ι → ℕ)} {z : P → ℝ}
    {p : Q} (hp : p.1 ∈ P) : extendPatternWeights P Q z p = z ⟨p.1, hp⟩ := by
  simp [extendPatternWeights_def, hp]

/-- Evaluation of `extendPatternWeights` at a pattern outside `P`. -/
theorem extendPatternWeights_apply_notMem {ι : Type*} {P Q : Finset (ι → ℕ)} {z : P → ℝ}
    {p : Q} (hp : p.1 ∉ P) : extendPatternWeights P Q z p = 0 := by
  simp [extendPatternWeights_def, hp]

private lemma sum_extendPatternWeights_mul {ι : Type*} {P Q : Finset (ι → ℕ)} (hPQ : P ⊆ Q)
    (z : P → ℝ) (w : (ι → ℕ) → ℝ) :
    ∑ p : Q, w p.1 * extendPatternWeights P Q z p = ∑ p : P, w p.1 * z p := by
  classical
  let g : (ι → ℕ) → ℝ := fun p ↦ if hp : p ∈ P then w p * z ⟨p, hp⟩ else 0
  have hQ : ∑ p : Q, w p.1 * extendPatternWeights P Q z p = ∑ p ∈ Q, g p := by
    rw [← Finset.sum_coe_sort Q g]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p.1 ∈ P
    · rw [extendPatternWeights_apply_mem hp]; simp [g, hp]
    · rw [extendPatternWeights_apply_notMem hp]; simp [g, hp]
  have hP : ∑ p : P, w p.1 * z p = ∑ p ∈ P, g p := by
    rw [← Finset.sum_coe_sort P g]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [g, p.2]
  rw [hQ, hP]
  exact (Finset.sum_subset hPQ fun p _ hp ↦ by simp [g, hp]).symm

/-- When `P ⊆ Q`, extending `z : P → ℝ` by zero to `Q` preserves `patternMatrix *ᵥ z`. -/
theorem patternMatrix_mulVec_extendPatternWeights {ι : Type*} {P Q : Finset (ι → ℕ)}
    (hPQ : P ⊆ Q) (z : P → ℝ) :
    patternMatrix Q *ᵥ extendPatternWeights P Q z = patternMatrix P *ᵥ z := by
  ext t
  rw [patternMatrix_mulVec_apply, patternMatrix_mulVec_apply]
  exact sum_extendPatternWeights_mul hPQ z (fun p ↦ (p t : ℝ))

/-- When `P ⊆ Q`, extending `z : P → ℝ` by zero to `Q` preserves the total bin count
`unitCost ⬝ᵥ z`. -/
theorem unitCost_dotProduct_extendPatternWeights {ι : Type*} {P Q : Finset (ι → ℕ)}
    (hPQ : P ⊆ Q) (z : P → ℝ) :
    unitCost Q ⬝ᵥ extendPatternWeights P Q z = unitCost P ⬝ᵥ z := by
  rw [unitCost_dotProduct, unitCost_dotProduct]
  simpa using sum_extendPatternWeights_mul hPQ z (fun _ ↦ (1 : ℝ))

/-- Zero-extension preserves primal feasibility of pattern weights when `P ⊆ Q`. -/
theorem isIneqPrimalFeasible_extendPatternWeights {ι : Type*} {P Q : Finset (ι → ℕ)}
    {q : ι → ℝ} {z : P → ℝ} (hPQ : P ⊆ Q)
    (hz : LinearProgramming.IsIneqPrimalFeasible (patternMatrix P) q z) :
    LinearProgramming.IsIneqPrimalFeasible (patternMatrix Q) q
      (extendPatternWeights P Q z) := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff]
  refine ⟨fun t ↦ ?_, fun p ↦ ?_⟩
  · rw [patternMatrix_mulVec_extendPatternWeights hPQ]
    exact hz.le_mulVec t
  · classical
    by_cases hp : p.1 ∈ P
    · rw [extendPatternWeights_apply_mem hp]
      exact hz.nonneg ⟨p.1, hp⟩
    · rw [extendPatternWeights_apply_notMem hp]

/-- Adding columns (`P ⊆ P'`) cannot increase the optimal RMP LP objective value. -/
theorem rmp_optimal_obj_antitone {ι : Type*} {P P' : Finset (ι → ℕ)} {q : ι → ℝ}
    {z : P → ℝ} {z' : P' → ℝ} (hPP' : P ⊆ P')
    (hz : LinearProgramming.IsIneqPrimalFeasible (patternMatrix P) q z)
    (hz' : LinearProgramming.IsIneqPrimalOptimal (patternMatrix P') q (unitCost P') z') :
    unitCost P' ⬝ᵥ z' ≤ unitCost P ⬝ᵥ z := by
  have hle := hz'.le_dotProduct (isIneqPrimalFeasible_extendPatternWeights hPP' hz)
  rwa [unitCost_dotProduct_extendPatternWeights hPP'] at hle

/-- All primal optimal solutions of the RMP LP on `P` share the same objective value. -/
theorem rmp_optimal_obj_unique {ι : Type*} {P : Finset (ι → ℕ)} {q : ι → ℝ} {z₁ z₂ : P → ℝ}
    (hz₁ : LinearProgramming.IsIneqPrimalOptimal (patternMatrix P) q (unitCost P) z₁)
    (hz₂ : LinearProgramming.IsIneqPrimalOptimal (patternMatrix P) q (unitCost P) z₂) :
    unitCost P ⬝ᵥ z₁ = unitCost P ⬝ᵥ z₂ :=
  le_antisymm (hz₁.le_dotProduct hz₂.isIneqPrimalFeasible)
    (hz₂.le_dotProduct hz₁.isIneqPrimalFeasible)

/-- **Global Master LP Optimality Theorem**: if `(zStar, deltaStar)` closes the duality gap on
`P ⊆ Q` and every pattern in `Q` has nonnegative reduced cost under `deltaStar`, then extending
`zStar` by zeros to `Q` is globally primal optimal on `Q`, `deltaStar` is globally dual optimal on
`Q`, and the optimal objective value is preserved. -/
theorem rmp_optimal_on_full_of_pricing_nonneg {ι : Type*} [Fintype ι]
    {P Q : Finset (ι → ℕ)} {q : ι → ℝ} {zStar : P → ℝ} {deltaStar : ι → ℝ}
    (hPQ : P ⊆ Q)
    (hz : LinearProgramming.IsIneqPrimalFeasible (patternMatrix P) q zStar)
    (hdelta : LinearProgramming.IsIneqDualFeasible (patternMatrix P) (unitCost P) deltaStar)
    (hgap : unitCost P ⬝ᵥ zStar = q ⬝ᵥ deltaStar)
    (hrc : ∀ p ∈ Q, 0 ≤ reducedCost deltaStar p) :
    LinearProgramming.IsIneqDualFeasible (patternMatrix Q) (unitCost Q) deltaStar ∧
      LinearProgramming.IsIneqDualOptimal (patternMatrix Q) q (unitCost Q) deltaStar ∧
      LinearProgramming.IsIneqPrimalOptimal (patternMatrix Q) q (unitCost Q)
        (extendPatternWeights P Q zStar) ∧
      unitCost Q ⬝ᵥ extendPatternWeights P Q zStar = unitCost P ⬝ᵥ zStar := by
  have hzExt : LinearProgramming.IsIneqPrimalFeasible (patternMatrix Q) q
      (extendPatternWeights P Q zStar) :=
    isIneqPrimalFeasible_extendPatternWeights hPQ hz
  have hdQ : LinearProgramming.IsIneqDualFeasible (patternMatrix Q) (unitCost Q) deltaStar :=
    (isIneqDualFeasible_patternMatrix_iff Q deltaStar).2 ⟨hrc, hdelta.nonneg⟩
  have hobj : unitCost Q ⬝ᵥ extendPatternWeights P Q zStar = unitCost P ⬝ᵥ zStar :=
    unitCost_dotProduct_extendPatternWeights hPQ zStar
  have hgapQ : unitCost Q ⬝ᵥ extendPatternWeights P Q zStar = q ⬝ᵥ deltaStar :=
    hobj.trans hgap
  refine ⟨hdQ, ⟨hdQ, fun _ hdy ↦ ?_⟩, ⟨hzExt, fun _ hzx ↦ ?_⟩, hobj⟩
  · exact (LinearProgramming.ineq_weak_duality hzExt hdy).trans_eq hgapQ
  · exact hgapQ.trans_le (LinearProgramming.ineq_weak_duality hzx hdQ)

/-- Specialization of `rmp_optimal_on_full_of_pricing_nonneg` to `Q = feasiblePatternFinset B s`
certified by a pricing minimizer `pStar` with `0 ≤ reducedCost deltaStar pStar`. -/
theorem rmp_optimal_on_full_of_isPricingOptimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ℝ} {s q : ι → ℝ} (hsPos : ∀ t, 0 < s t)
    {P : Finset (ι → ℕ)} (hPQ : P ⊆ feasiblePatternFinset B s)
    {zStar : P → ℝ} {deltaStar : ι → ℝ} {pStar : ι → ℕ}
    (hz : LinearProgramming.IsIneqPrimalFeasible (patternMatrix P) q zStar)
    (hdelta : LinearProgramming.IsIneqDualFeasible (patternMatrix P) (unitCost P) deltaStar)
    (hgap : unitCost P ⬝ᵥ zStar = q ⬝ᵥ deltaStar)
    (hpStar : IsPricingOptimal B s deltaStar pStar)
    (hrc : 0 ≤ reducedCost deltaStar pStar) :
    LinearProgramming.IsIneqDualFeasible
        (patternMatrix (feasiblePatternFinset B s)) (unitCost (feasiblePatternFinset B s))
        deltaStar ∧
      LinearProgramming.IsIneqDualOptimal
        (patternMatrix (feasiblePatternFinset B s)) q (unitCost (feasiblePatternFinset B s))
        deltaStar ∧
      LinearProgramming.IsIneqPrimalOptimal
        (patternMatrix (feasiblePatternFinset B s)) q (unitCost (feasiblePatternFinset B s))
        (extendPatternWeights P (feasiblePatternFinset B s) zStar) ∧
      unitCost (feasiblePatternFinset B s) ⬝ᵥ
          extendPatternWeights P (feasiblePatternFinset B s) zStar =
        unitCost P ⬝ᵥ zStar :=
  rmp_optimal_on_full_of_pricing_nonneg hPQ hz hdelta hgap fun _ hp ↦
    hrc.trans (hpStar.le_reducedCost ((mem_feasiblePatternFinset_iff hsPos).1 hp))

end PricingAndGlobalOptimality

/-! ### Strict Column Growth and Finite Termination of Column Generation -/

section ColumnGenerationLoop

/-- Any pattern with strictly negative reduced cost relative to an RMP dual feasible `δ` is
strictly absent from the current pattern set `P`. -/
theorem not_mem_of_isIneqDualFeasible_of_reducedCost_neg {ι : Type*} [Fintype ι]
    {P : Finset (ι → ℕ)} {δ : ι → ℝ} {pStar : ι → ℕ}
    (hdelta : LinearProgramming.IsIneqDualFeasible (patternMatrix P) (unitCost P) δ)
    (hneg : reducedCost δ pStar < 0) : pStar ∉ P := by
  intro hp
  have hnonneg := ((isIneqDualFeasible_patternMatrix_iff P δ).1 hdelta).1 pStar hp
  linarith

/-- Chosen RMP primal–dual optimal solution `(zStar, deltaStar)` on pattern set `P`. -/
noncomputable def rmpStepSol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq : ∀ t, 0 ≤ q t) (P : Finset (ι → ℕ))
    (hP₀ : singletonPatternFinset ι ⊆ P) : (P → ℝ) × (ι → ℝ) :=
  let h := exists_rmp_primal_dual_optimal hP₀ hq
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

/-- Primal optimality of `(rmpStepSol q hq P hP₀).1` on pattern set `P`. -/
theorem rmpStepSol_primalOptimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq : ∀ t, 0 ≤ q t) (P : Finset (ι → ℕ))
    (hP₀ : singletonPatternFinset ι ⊆ P) :
    LinearProgramming.IsIneqPrimalOptimal (patternMatrix P) q (unitCost P)
      (rmpStepSol q hq P hP₀).1 :=
  (Classical.choose_spec (Classical.choose_spec (exists_rmp_primal_dual_optimal hP₀ hq))).1

/-- Dual optimality of `(rmpStepSol q hq P hP₀).2` on pattern set `P`. -/
theorem rmpStepSol_dualOptimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq : ∀ t, 0 ≤ q t) (P : Finset (ι → ℕ))
    (hP₀ : singletonPatternFinset ι ⊆ P) :
    LinearProgramming.IsIneqDualOptimal (patternMatrix P) q (unitCost P)
      (rmpStepSol q hq P hP₀).2 :=
  (Classical.choose_spec (Classical.choose_spec (exists_rmp_primal_dual_optimal hP₀ hq))).2.1

/-- Zero LP duality gap for `rmpStepSol q hq P hP₀`. -/
theorem rmpStepSol_dualityGap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq : ∀ t, 0 ≤ q t) (P : Finset (ι → ℕ))
    (hP₀ : singletonPatternFinset ι ⊆ P) :
    unitCost P ⬝ᵥ (rmpStepSol q hq P hP₀).1 = q ⬝ᵥ (rmpStepSol q hq P hP₀).2 :=
  (Classical.choose_spec (Classical.choose_spec (exists_rmp_primal_dual_optimal hP₀ hq))).2.2

/-- Chosen optimal pricing pattern `pStar ∈ feasiblePatternFinset B s` for shadow prices `δ`. -/
noncomputable def pricingStepSol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℝ) (hB : 0 ≤ B) (s : ι → ℝ) (hsPos : ∀ t, 0 < s t) (δ : ι → ℝ) : ι → ℕ :=
  Classical.choose (exists_isPricingOptimal hB hsPos δ)

/-- Membership of `pricingStepSol B hB s hsPos δ` in `feasiblePatternFinset B s`. -/
theorem pricingStepSol_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℝ) (hB : 0 ≤ B) (s : ι → ℝ) (hsPos : ∀ t, 0 < s t) (δ : ι → ℝ) :
    pricingStepSol B hB s hsPos δ ∈ feasiblePatternFinset B s :=
  (Classical.choose_spec (exists_isPricingOptimal hB hsPos δ)).1

/-- Optimality of `pricingStepSol B hB s hsPos δ` for the pricing subproblem. -/
theorem pricingStepSol_isPricingOptimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℝ) (hB : 0 ≤ B) (s : ι → ℝ) (hsPos : ∀ t, 0 < s t) (δ : ι → ℝ) :
    IsPricingOptimal B s δ (pricingStepSol B hB s hsPos δ) :=
  (Classical.choose_spec (exists_isPricingOptimal hB hsPos δ)).2

private lemma sdiff_insert_card_lt {α : Type*} [DecidableEq α] {Q P : Finset α} {x : α}
    (hxQ : x ∈ Q) (hxP : x ∉ P) : (Q \ insert x P).card < (Q \ P).card := by
  have heq : Q \ insert x P = (Q \ P).erase x := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [heq]
  exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.2 ⟨hxQ, hxP⟩)

/-- Well-founded column generation loop (Algorithm 1, ll. 585–593): starting from `P ⊆ Q`
containing the singleton basis, repeatedly solves the RMP LP, prices a minimum-reduced-cost
feasible pattern `pStar`, and inserts `pStar` while `reducedCost δ pStar < 0`, terminating by
strict decrease of `(Q \ P).card`. -/
noncomputable def columnGenLoop {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℝ) (hB : 0 ≤ B) (s : ι → ℝ) (hsPos : ∀ t, 0 < s t)
    (q : ι → ℝ) (hq : ∀ t, 0 ≤ q t)
    (P : Finset (ι → ℕ)) (hP₀ : singletonPatternFinset ι ⊆ P)
    (hPQ : P ⊆ feasiblePatternFinset B s) : Finset (ι → ℕ) :=
  let deltaStar := (rmpStepSol q hq P hP₀).2
  let pStar := pricingStepSol B hB s hsPos deltaStar
  if reducedCost deltaStar pStar < 0 then
    columnGenLoop B hB s hsPos q hq (insert pStar P)
      (hP₀.trans (Finset.subset_insert _ _))
      (Finset.insert_subset (pricingStepSol_mem B hB s hsPos deltaStar) hPQ)
  else P
termination_by (feasiblePatternFinset B s \ P).card
decreasing_by
  exact sdiff_insert_card_lt (pricingStepSol_mem B hB s hsPos _)
    (not_mem_of_isIneqDualFeasible_of_reducedCost_neg
      (rmpStepSol_dualOptimal q hq P hP₀).isIneqDualFeasible ‹_›)

/-- Column generation executed from the initial singleton pattern basis `singletonPatternFinset ι`.
-/
noncomputable def columnGenRun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℝ) (hB : 0 ≤ B) (s : ι → ℝ) (hsPos : ∀ t, 0 < s t) (hsLe : ∀ t, s t ≤ B)
    (q : ι → ℝ) (hq : ∀ t, 0 ≤ q t) : Finset (ι → ℕ) :=
  columnGenLoop B hB s hsPos q hq (singletonPatternFinset ι) Finset.Subset.rfl
    (singletonPatternFinset_subset_feasiblePatternFinset hsPos hsLe)

/-- Correctness invariant for `columnGenLoop`: the output pattern set `P_final` extends `P`,
remains inside `feasiblePatternFinset B s`, and its RMP shadow prices yield nonnegative reduced
costs across all feasible patterns. -/
theorem columnGenLoop_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℝ) (hB : 0 ≤ B) (s : ι → ℝ) (hsPos : ∀ t, 0 < s t)
    (q : ι → ℝ) (hq : ∀ t, 0 ≤ q t)
    (P : Finset (ι → ℕ)) (hP₀ : singletonPatternFinset ι ⊆ P)
    (hPQ : P ⊆ feasiblePatternFinset B s) :
    let P_final := columnGenLoop B hB s hsPos q hq P hP₀ hPQ
    ∃ (hSub : P ⊆ P_final), P_final ⊆ feasiblePatternFinset B s ∧
      ∀ p ∈ feasiblePatternFinset B s,
        0 ≤ reducedCost (rmpStepSol q hq P_final (hP₀.trans hSub)).2 p := by
  rw [columnGenLoop]
  split_ifs with hneg
  · let deltaStar := (rmpStepSol q hq P hP₀).2
    let pStar := pricingStepSol B hB s hsPos deltaStar
    have ih := columnGenLoop_spec B hB s hsPos q hq (insert pStar P)
      (hP₀.trans (Finset.subset_insert _ _))
      (Finset.insert_subset (pricingStepSol_mem B hB s hsPos deltaStar) hPQ)
    rcases ih with ⟨hSub', hFQ', hrc'⟩
    exact ⟨(Finset.subset_insert _ _).trans hSub', hFQ', hrc'⟩
  · refine ⟨Finset.Subset.rfl, hPQ, fun p hp ↦ ?_⟩
    have hnonneg : 0 ≤ reducedCost (rmpStepSol q hq P hP₀).2
        (pricingStepSol B hB s hsPos (rmpStepSol q hq P hP₀).2) := le_of_not_gt hneg
    have hopt := pricingStepSol_isPricingOptimal B hB s hsPos (rmpStepSol q hq P hP₀).2
    exact hnonneg.trans (hopt.le_reducedCost ((mem_feasiblePatternFinset_iff hsPos).1 hp))
termination_by (feasiblePatternFinset B s \ P).card
decreasing_by
  exact sdiff_insert_card_lt (pricingStepSol_mem B hB s hsPos _)
    (not_mem_of_isIneqDualFeasible_of_reducedCost_neg
      (rmpStepSol_dualOptimal q hq P hP₀).isIneqDualFeasible hneg)

/-- **Finite Termination and Global Optimality of Column Generation**: starting from
`P₀ = singletonPatternFinset ι`, `columnGenRun` terminates at `P_final` satisfying
`P₀ ⊆ P_final ⊆ Q` with RMP optimal `(z*, δ*)` having nonnegative reduced costs on all of `Q`,
and therefore globally primal and dual LP-optimal over the full pattern set `Q`. -/
theorem columnGenRun_terminates_optimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℝ) (hB : 0 ≤ B) (s : ι → ℝ) (hsPos : ∀ t, 0 < s t) (hsLe : ∀ t, s t ≤ B)
    (q : ι → ℝ) (hq : ∀ t, 0 ≤ q t) :
    let Q := feasiblePatternFinset B s
    let P_final := columnGenRun B hB s hsPos hsLe q hq
    singletonPatternFinset ι ⊆ P_final ∧ P_final ⊆ Q ∧
      ∃ (zStar : P_final → ℝ) (deltaStar : ι → ℝ),
        LinearProgramming.IsIneqPrimalOptimal (patternMatrix P_final) q (unitCost P_final) zStar ∧
        LinearProgramming.IsIneqDualOptimal (patternMatrix P_final) q (unitCost P_final)
          deltaStar ∧
        unitCost P_final ⬝ᵥ zStar = q ⬝ᵥ deltaStar ∧
        (∀ p ∈ Q, 0 ≤ reducedCost deltaStar p) ∧
        LinearProgramming.IsIneqDualOptimal (patternMatrix Q) q (unitCost Q) deltaStar ∧
        LinearProgramming.IsIneqPrimalOptimal (patternMatrix Q) q (unitCost Q)
          (extendPatternWeights P_final Q zStar) ∧
        unitCost Q ⬝ᵥ extendPatternWeights P_final Q zStar = unitCost P_final ⬝ᵥ zStar := by
  dsimp only
  obtain ⟨hP₀, hFQ, hrc⟩ := columnGenLoop_spec B hB s hsPos q hq (singletonPatternFinset ι)
    Finset.Subset.rfl (singletonPatternFinset_subset_feasiblePatternFinset hsPos hsLe)
  have hP₀' : singletonPatternFinset ι ⊆ columnGenRun B hB s hsPos hsLe q hq := hP₀
  let sol := rmpStepSol q hq (columnGenRun B hB s hsPos hsLe q hq) hP₀'
  have hzOpt := rmpStepSol_primalOptimal q hq (columnGenRun B hB s hsPos hsLe q hq) hP₀'
  have hdOpt := rmpStepSol_dualOptimal q hq (columnGenRun B hB s hsPos hsLe q hq) hP₀'
  have hgap := rmpStepSol_dualityGap q hq (columnGenRun B hB s hsPos hsLe q hq) hP₀'
  obtain ⟨_, hdQOpt, hzQOpt, hobjQ⟩ := rmp_optimal_on_full_of_pricing_nonneg hFQ
    hzOpt.isIneqPrimalFeasible hdOpt.isIneqDualFeasible hgap hrc
  exact ⟨hP₀', hFQ, sol.1, sol.2, hzOpt, hdOpt, hgap, hrc, hdQOpt, hzQOpt, hobjQ⟩

end ColumnGenerationLoop

/-! ### Pattern-LP Lagrangian Discrepancy Witness and LP-vs-IP Integrality Gap -/

section Witnesses

/-- The RMP LP over `P` packaged as a `ConstrainedProgram` from Section 2.3: minimize
`unitCost P ⬝ᵥ z` on `{z | ∀ p, 0 ≤ z p}` subject to `q t - (patternMatrix P *ᵥ z) t ≤ 0`. -/
def patternLPProgram {ι : Type*} (q : ι → ℝ) (P : Finset (ι → ℕ)) :
    ConstrainedProgram (P → ℝ) ι Empty where
  domain := {z : P → ℝ | ∀ p, 0 ≤ z p}
  obj := fun z ↦ unitCost P ⬝ᵥ z
  ineqCon := fun t z ↦ q t - (patternMatrix P *ᵥ z) t
  eqCon := Empty.elim

/-- Full pattern-LP `ConstrainedProgram` on `feasiblePatternFinset B s`. -/
noncomputable def fullPatternLPProgram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℝ) (s q : ι → ℝ) :
    ConstrainedProgram (feasiblePatternFinset B s → ℝ) ι Empty :=
  patternLPProgram q (feasiblePatternFinset B s)

@[simp, grind =]
lemma patternLPProgram_mem_domain_iff {ι : Type*} (q : ι → ℝ) (P : Finset (ι → ℕ))
    (z : P → ℝ) : z ∈ (patternLPProgram q P).domain ↔ ∀ p, 0 ≤ z p := by
  simp [patternLPProgram]

/-- Primal feasibility of `patternLPProgram q P` coincides with
`LinearProgramming.IsIneqPrimalFeasible (patternMatrix P) q z`. -/
theorem patternLPProgram_isFeasible_iff {ι : Type*} (q : ι → ℝ) (P : Finset (ι → ℕ))
    (z : P → ℝ) :
    (patternLPProgram q P).IsFeasible z ↔
      LinearProgramming.IsIneqPrimalFeasible (patternMatrix P) q z := by
  rw [ConstrainedProgram.isFeasible_iff, LinearProgramming.isIneqPrimalFeasible_iff,
    patternLPProgram_mem_domain_iff]
  simp only [patternLPProgram, IsEmpty.forall_iff, and_true, sub_nonpos]
  exact and_comm

/-- Primal optimality of `patternLPProgram q P` coincides with
`LinearProgramming.IsIneqPrimalOptimal (patternMatrix P) q (unitCost P) z`. -/
theorem patternLPProgram_isOptimal_iff {ι : Type*} (q : ι → ℝ) (P : Finset (ι → ℕ))
    (z : P → ℝ) :
    (patternLPProgram q P).IsOptimal z ↔
      LinearProgramming.IsIneqPrimalOptimal (patternMatrix P) q (unitCost P) z := by
  rw [ConstrainedProgram.isOptimal_iff, LinearProgramming.isIneqPrimalOptimal_iff]
  simp only [patternLPProgram_isFeasible_iff]
  rfl

/-- Exact formula for the pattern-LP Lagrangian:
`L(z, δ, Empty.elim) = q ⬝ᵥ δ + ∑ p : P, reducedCost δ p.1 * z p`. -/
theorem patternLPProgram_lagrangian_eq {ι : Type*} [Fintype ι] (q : ι → ℝ) (P : Finset (ι → ℕ))
    (z : P → ℝ) (δ : ι → ℝ) :
    (patternLPProgram q P).lagrangian z δ Empty.elim =
      q ⬝ᵥ δ + ∑ p : P, reducedCost δ p.1 * z p := by
  rw [ConstrainedProgram.lagrangian_def]
  simp only [patternLPProgram, Fintype.sum_empty, add_zero]
  have h1 : ∑ t : ι, δ t * (q t - (patternMatrix P *ᵥ z) t) =
      q ⬝ᵥ δ - ∑ t : ι, δ t * ∑ p : P, (p.1 t : ℝ) * z p := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, patternMatrix_mulVec_apply]
    congr 1
    simp [dotProduct, mul_comm]
  have h2 : ∑ p : P, reducedCost δ p.1 * z p =
      unitCost P ⬝ᵥ z - ∑ t : ι, δ t * ∑ p : P, (p.1 t : ℝ) * z p := by
    simp_rw [reducedCost_def, sub_mul, one_mul, Finset.sum_sub_distrib, unitCost_dotProduct]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  linarith

/-- **Pattern-LP Lagrangian Discrepancy Witness**: on the concrete pattern LP
`fullPatternLPProgram 10 ![5] ![2]` over `P = feasiblePatternFinset 10 ![5]`, `δ* = ![1 / 2]`
achieves strong duality (`primalVal = dualVal = 1`, attained at `zOpt` supported at `![2]`), yet
`z* = 0` minimizes the Lagrangian `L(·, δ*, Empty.elim)` on `domain = {z | ∀ p, 0 ≤ z p}` while
failing feasibility and optimality. -/
theorem erratum1_patternLP_lagrangian_min_infeasible :
    let B : ℝ := 10
    let s : Fin 1 → ℝ := ![5]
    let q : Fin 1 → ℝ := ![2]
    let P := feasiblePatternFinset B s
    let prog := patternLPProgram q P
    let δStar : Fin 1 → ℝ := ![1 / 2]
    let ηStar : Empty → ℝ := Empty.elim
    (∃ zOpt : P → ℝ, prog.IsOptimal zOpt ∧ prog.obj zOpt = 1 ∧
      (∀ t, 0 ≤ δStar t) ∧
      BddBelow (Set.range fun z : prog.domain ↦ prog.lagrangian z.1 δStar ηStar) ∧
      prog.dualObj δStar ηStar = 1 ∧
      prog.primalVal = 1 ∧
      prog.dualVal = 1 ∧
      (∀ (δ : Fin 1 → ℝ) (η : Empty → ℝ), (∀ t, 0 ≤ δ t) →
        BddBelow (Set.range fun z : prog.domain ↦ prog.lagrangian z.1 δ η) →
          prog.dualObj δ η ≤ prog.dualObj δStar ηStar)) ∧
      (0 : P → ℝ) ∈ prog.domain ∧
      (∀ z ∈ prog.domain,
        prog.lagrangian 0 δStar ηStar ≤ prog.lagrangian z δStar ηStar) ∧
      ¬ prog.IsFeasible 0 ∧ ¬ prog.IsOptimal 0 := by
  classical
  let B : ℝ := 10
  let s : Fin 1 → ℝ := ![5]
  let q : Fin 1 → ℝ := ![2]
  let P := feasiblePatternFinset B s
  let prog := patternLPProgram q P
  let δStar : Fin 1 → ℝ := ![1 / 2]
  let ηStar : Empty → ℝ := Empty.elim
  have hsPos : ∀ t : Fin 1, 0 < s t := fun t ↦ by fin_cases t; simp [s]
  let p₂ : Fin 1 → ℕ := ![2]
  have hp₂Mem : p₂ ∈ P := by
    rw [mem_feasiblePatternFinset_iff hsPos, isFeasiblePattern_iff]
    simp [p₂, s, B]
    norm_num
  have hrc_nonneg : ∀ p ∈ P, 0 ≤ reducedCost δStar p := fun p hp ↦ by
    have hfp := (mem_feasiblePatternFinset_iff hsPos).1 hp
    rw [isFeasiblePattern_iff, Fin.sum_univ_one] at hfp
    rw [reducedCost_def, Fin.sum_univ_one]
    simp only [s, δStar, Matrix.cons_val_zero] at hfp ⊢
    linarith
  let p₂Sub : P := ⟨p₂, hp₂Mem⟩
  let zOpt : P → ℝ := fun p ↦ if p = p₂Sub then 1 else 0
  have hzOpt_sum : ∀ f : P → ℝ, ∑ p : P, f p * zOpt p = f p₂Sub := fun f ↦ by
    have hsplit : ∀ p : P, f p * zOpt p = if p = p₂Sub then f p else 0 := fun p ↦ by
      dsimp [zOpt]; split_ifs <;> simp
    simp [hsplit]
  have hzOpt_nonneg : ∀ p : P, 0 ≤ zOpt p := fun p ↦ by dsimp [zOpt]; split_ifs <;> norm_num
  have hzOpt_mulVec : (patternMatrix P *ᵥ zOpt) 0 = 2 := by
    rw [patternMatrix_mulVec_apply, hzOpt_sum (fun p ↦ (p.1 0 : ℝ))]; simp [p₂Sub, p₂]
  have hzOpt_feas : prog.IsFeasible zOpt := by
    rw [patternLPProgram_isFeasible_iff, LinearProgramming.isIneqPrimalFeasible_iff]
    exact ⟨fun t ↦ by fin_cases t; simpa [q] using hzOpt_mulVec.ge, hzOpt_nonneg⟩
  have hzOpt_obj : prog.obj zOpt = 1 := by
    change unitCost P ⬝ᵥ zOpt = 1
    rw [unitCost_dotProduct]; simpa using hzOpt_sum (fun _ ↦ (1 : ℝ))
  have hcompl : ∀ t : Fin 1, δStar t * prog.ineqCon t zOpt = 0 := fun t ↦ by
    fin_cases t; simp [prog, patternLPProgram, q, hzOpt_mulVec]
  have hmin_zOpt : ∀ z ∈ prog.domain,
      prog.lagrangian zOpt δStar ηStar ≤ prog.lagrangian z δStar ηStar := fun z hz ↦ by
    rw [patternLPProgram_mem_domain_iff] at hz
    rw [patternLPProgram_lagrangian_eq, patternLPProgram_lagrangian_eq]
    have h0 : ∑ p : P, reducedCost δStar p.1 * zOpt p = 0 := by
      rw [hzOpt_sum]; simp [reducedCost_def, δStar, p₂Sub, p₂]
    rw [h0, add_zero]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun p _ ↦ mul_nonneg (hrc_nonneg p.1 p.2) (hz p))
  have hδ_nn : ∀ t : Fin 1, 0 ≤ δStar t := fun t ↦ by fin_cases t; simp [δStar]
  obtain ⟨hopt, hbdd, hd_eq, hpval, hdval, hd_max⟩ :=
    ConstrainedProgram.lagrangian_min_feasible_compl_duality hδ_nn hzOpt_feas hcompl hmin_zOpt
  have h0_dom : (0 : P → ℝ) ∈ prog.domain :=
    (patternLPProgram_mem_domain_iff q P 0).2 fun _ ↦ le_rfl
  have h0_min : ∀ z ∈ prog.domain,
      prog.lagrangian 0 δStar ηStar ≤ prog.lagrangian z δStar ηStar := fun z hz ↦ by
    rw [patternLPProgram_mem_domain_iff] at hz
    rw [patternLPProgram_lagrangian_eq, patternLPProgram_lagrangian_eq]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun p _ ↦ mul_nonneg (hrc_nonneg p.1 p.2) (hz p))
  have h0_nfeas : ¬ prog.IsFeasible 0 := by
    rw [patternLPProgram_isFeasible_iff, LinearProgramming.isIneqPrimalFeasible_iff]
    intro h; have h0 := h.1 0; simp [q, Matrix.mulVec_zero] at h0; norm_num at h0
  refine ⟨⟨zOpt, hopt, hzOpt_obj, hδ_nn, hbdd, ?_, ?_, ?_, hd_max⟩,
    h0_dom, h0_min, h0_nfeas, fun h ↦ h0_nfeas h.1⟩
  · rw [hd_eq, hzOpt_obj]
  · rw [hpval, hzOpt_obj]
  · rw [hdval, hd_eq, hzOpt_obj]

private lemma sum_eq_add_of_two_mem {α : Type*} {P : Finset α} [DecidableEq P]
    {p₁ p₂ : P} (hne : p₁ ≠ p₂) (a b : ℝ) (f : P → ℝ) :
    (∑ p : P, f p * (if p = p₁ then a else if p = p₂ then b else 0)) =
      f p₁ * a + f p₂ * b := by
  have hsplit : ∀ p : P,
      f p * (if p = p₁ then a else if p = p₂ then b else 0) =
        (if p = p₁ then f p * a else 0) + (if p = p₂ then f p * b else 0) := fun p ↦ by
    by_cases h1 : p = p₁
    · subst h1; simp [hne]
    · by_cases h2 : p = p₂
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp [hsplit, Finset.sum_add_distrib]

/-- **Concrete Column Generation Step & Strict LP-vs-IP Integrality Gap Witness**: for bin capacity
`B = 10`, sizes `s = ![5, 4]`, and demands `qNat = ![1, 2]`:
(a) the initial singleton basis `P₀ = {![1, 0], ![0, 1]}` has RMP LP optimum `3` with shadow prices
`δ₀ = ![1, 1]`;
(b) pricing at `δ₀` discovers `![2, 0]` and `![0, 2]` with negative reduced cost `-1 < 0`;
(c) `columnGenRun` strictly enlarges `P₀` and converges to a global LP optimum over
`Q = feasiblePatternFinset 10 ![5, 4]` with fractional value `3 / 2`, whereas
`minBinsPattern Q ![1, 2] = 2 = minBinsILP 10 ![5, 4] ![1, 2] 3` and `(3 / 2 : ℝ) < 2`. -/
theorem exists_columnGen_pricing_and_integrality_gap :
    let B : ℝ := 10
    let s : Fin 2 → ℝ := ![5, 4]
    let qNat : Fin 2 → ℕ := ![1, 2]
    let q : Fin 2 → ℝ := ![1, 2]
    let P₀ := singletonPatternFinset (Fin 2)
    let Q := feasiblePatternFinset B s
    let δ₀ : Fin 2 → ℝ := ![1, 1]
    (∃ z₀ : P₀ → ℝ,
      LinearProgramming.IsIneqPrimalOptimal (patternMatrix P₀) q (unitCost P₀) z₀ ∧
      LinearProgramming.IsIneqDualOptimal (patternMatrix P₀) q (unitCost P₀) δ₀ ∧
      unitCost P₀ ⬝ᵥ z₀ = 3 ∧ q ⬝ᵥ δ₀ = 3) ∧
    (![2, 0] ∈ Q ∧ ![2, 0] ∉ P₀ ∧ IsPricingOptimal B s δ₀ ![2, 0] ∧
      reducedCost δ₀ ![2, 0] = -1) ∧
    (![0, 2] ∈ Q ∧ ![0, 2] ∉ P₀ ∧ IsPricingOptimal B s δ₀ ![0, 2] ∧
      reducedCost δ₀ ![0, 2] = -1) ∧
    (∃ (hB : 0 ≤ B) (hsPos : ∀ t, 0 < s t) (hsLe : ∀ t, s t ≤ B) (hq : ∀ t, 0 ≤ q t),
      let P_final := columnGenRun B hB s hsPos hsLe q hq
      ∃ (zFinal : P_final → ℝ) (δFinal : Fin 2 → ℝ),
        P₀ ⊆ P_final ∧ P₀ ≠ P_final ∧ P_final ⊆ Q ∧
        LinearProgramming.IsIneqPrimalOptimal (patternMatrix Q) q (unitCost Q)
          (extendPatternWeights P_final Q zFinal) ∧
        LinearProgramming.IsIneqDualOptimal (patternMatrix Q) q (unitCost Q) δFinal ∧
        unitCost P_final ⬝ᵥ zFinal = 3 / 2 ∧
        minBinsPattern Q qNat = 2 ∧
        minBinsILP B s qNat 3 = 2 ∧
        unitCost P_final ⬝ᵥ zFinal < 2) := by
  classical
  let B : ℝ := 10
  let s : Fin 2 → ℝ := ![5, 4]
  let qNat : Fin 2 → ℕ := ![1, 2]
  let q : Fin 2 → ℝ := ![1, 2]
  let P₀ := singletonPatternFinset (Fin 2)
  let Q := feasiblePatternFinset B s
  let δ₀ : Fin 2 → ℝ := ![1, 1]
  have hsPos : ∀ t : Fin 2, 0 < s t := fun t ↦ by fin_cases t <;> simp [s]
  have hsLe : ∀ t : Fin 2, s t ≤ B := fun t ↦ by fin_cases t <;> simp [s, B] <;> norm_num
  have hqNonneg : ∀ t : Fin 2, 0 ≤ q t := fun t ↦ by fin_cases t <;> simp [q]
  have hB : (0 : ℝ) ≤ B := by norm_num [B]
  -- (a) Initial singleton basis LP value = 3 and shadow prices δ₀ = ![1, 1]
  let p10 : Fin 2 → ℕ := ![1, 0]
  let p01 : Fin 2 → ℕ := ![0, 1]
  have hp10_mem : p10 ∈ P₀ := (by ext t; fin_cases t <;> rfl :
    singletonPattern (0 : Fin 2) = p10) ▸ singletonPattern_mem_singletonPatternFinset 0
  have hp01_mem : p01 ∈ P₀ := (by ext t; fin_cases t <;> rfl :
    singletonPattern (1 : Fin 2) = p01) ▸ singletonPattern_mem_singletonPatternFinset 1
  let p10Sub : P₀ := ⟨p10, hp10_mem⟩
  let p01Sub : P₀ := ⟨p01, hp01_mem⟩
  have hne_p0 : p10Sub ≠ p01Sub := fun h ↦ by
    have h0 := congrArg (fun x : P₀ ↦ x.1 0) h; simp [p10Sub, p01Sub, p10, p01] at h0
  let z₀ : P₀ → ℝ := fun p ↦ if p = p10Sub then 1 else if p = p01Sub then 2 else 0
  have hz₀_feas : LinearProgramming.IsIneqPrimalFeasible (patternMatrix P₀) q z₀ := by
    rw [LinearProgramming.isIneqPrimalFeasible_iff]
    refine ⟨fun t ↦ ?_, fun p ↦ by dsimp [z₀]; split_ifs <;> norm_num⟩
    rw [patternMatrix_mulVec_apply, sum_eq_add_of_two_mem hne_p0 1 2 (fun p ↦ (p.1 t : ℝ))]
    fin_cases t <;> simp [p10Sub, p01Sub, p10, p01, q]
  have hz₀_obj : unitCost P₀ ⬝ᵥ z₀ = 3 := by
    rw [unitCost_dotProduct]
    have hsum := sum_eq_add_of_two_mem hne_p0 1 2 (fun _ : P₀ ↦ (1 : ℝ))
    simp only [one_mul] at hsum; rw [hsum]; norm_num
  have hδ₀_feas : LinearProgramming.IsIneqDualFeasible (patternMatrix P₀) (unitCost P₀) δ₀ := by
    rw [isIneqDualFeasible_patternMatrix_iff]
    refine ⟨fun p hp ↦ ?_, fun t ↦ by fin_cases t <;> simp [δ₀]⟩
    obtain ⟨t, rfl⟩ := mem_singletonPatternFinset_iff.1 hp
    fin_cases t <;> simp [reducedCost_def, δ₀]
  have hqδ₀ : q ⬝ᵥ δ₀ = 3 := by simp [q, δ₀, dotProduct, Fin.sum_univ_two]; norm_num
  have hz₀_opt : LinearProgramming.IsIneqPrimalOptimal (patternMatrix P₀) q (unitCost P₀) z₀ :=
    ⟨hz₀_feas, fun _ hx' ↦ (hz₀_obj.trans hqδ₀.symm).trans_le
      (LinearProgramming.ineq_weak_duality hx' hδ₀_feas)⟩
  have hδ₀_opt : LinearProgramming.IsIneqDualOptimal (patternMatrix P₀) q (unitCost P₀) δ₀ :=
    ⟨hδ₀_feas, fun _ hy' ↦
      (LinearProgramming.ineq_weak_duality hz₀_feas hy').trans_eq (hz₀_obj.trans hqδ₀.symm)⟩
  -- (b) Pricing discovery at δ₀ = ![1, 1]
  have hsum_le_two : ∀ p : Fin 2 → ℕ, IsFeasiblePattern B s p → p 0 + p 1 ≤ 2 := fun p hp ↦ by
    rw [isFeasiblePattern_iff, Fin.sum_univ_two] at hp
    simp only [s, B, Matrix.cons_val_zero, Matrix.cons_val_one] at hp
    have h4 : ((4 : ℕ) * (p 0 + p 1) : ℝ) ≤ 10 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) (p 0)]
    have hnat : 4 * (p 0 + p 1) ≤ 10 := by exact_mod_cast h4
    omega
  let p20 : Fin 2 → ℕ := ![2, 0]
  let p02 : Fin 2 → ℕ := ![0, 2]
  have hp20_feas : IsFeasiblePattern B s p20 := by
    rw [isFeasiblePattern_iff, Fin.sum_univ_two]; simp [p20, s, B]; norm_num
  have hp02_feas : IsFeasiblePattern B s p02 := by
    rw [isFeasiblePattern_iff, Fin.sum_univ_two]; simp [p02, s, B]; norm_num
  have hp20_memQ : p20 ∈ Q := (mem_feasiblePatternFinset_iff hsPos).2 hp20_feas
  have hp02_memQ : p02 ∈ Q := (mem_feasiblePatternFinset_iff hsPos).2 hp02_feas
  have hp20_nmem : p20 ∉ P₀ := fun h ↦ by
    obtain ⟨t, ht⟩ := mem_singletonPatternFinset_iff.1 h
    have h0 := congrFun ht 0; fin_cases t <;> simp [p20] at h0
  have hp02_nmem : p02 ∉ P₀ := fun h ↦ by
    obtain ⟨t, ht⟩ := mem_singletonPatternFinset_iff.1 h
    have h1 := congrFun ht 1; fin_cases t <;> simp [p02] at h1
  have hrc_p20 : reducedCost δ₀ p20 = -1 := by
    simp [reducedCost_def, δ₀, p20, Fin.sum_univ_two]; norm_num
  have hrc_p02 : reducedCost δ₀ p02 = -1 := by
    simp [reducedCost_def, δ₀, p02, Fin.sum_univ_two]; norm_num
  have hpr_p20 : IsPricingOptimal B s δ₀ p20 := ⟨hp20_feas, fun p hp ↦ by
    rw [hrc_p20, reducedCost_def, Fin.sum_univ_two]
    simp only [δ₀, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    have h2 : (p 0 : ℝ) + (p 1 : ℝ) ≤ 2 := by exact_mod_cast hsum_le_two p hp
    linarith⟩
  have hpr_p02 : IsPricingOptimal B s δ₀ p02 := ⟨hp02_feas, fun p hp ↦ by
    rw [hrc_p02, reducedCost_def, Fin.sum_univ_two]
    simp only [δ₀, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    have h2 : (p 0 : ℝ) + (p 1 : ℝ) ≤ 2 := by exact_mod_cast hsum_le_two p hp
    linarith⟩
  -- (c) Full LP optimal value 3 / 2 vs IP minimum 2
  let p20Sub : Q := ⟨p20, hp20_memQ⟩
  let p02Sub : Q := ⟨p02, hp02_memQ⟩
  have hne_Q : p20Sub ≠ p02Sub := fun h ↦ by
    have h0 := congrArg (fun x : Q ↦ x.1 0) h; simp [p20Sub, p02Sub, p20, p02] at h0
  let zStarQ : Q → ℝ := fun p ↦ if p = p20Sub then 1 / 2 else if p = p02Sub then 1 else 0
  have hzStarQ_feas : LinearProgramming.IsIneqPrimalFeasible (patternMatrix Q) q zStarQ := by
    rw [LinearProgramming.isIneqPrimalFeasible_iff]
    refine ⟨fun t ↦ ?_, fun p ↦ by dsimp [zStarQ]; split_ifs <;> norm_num⟩
    rw [patternMatrix_mulVec_apply, sum_eq_add_of_two_mem hne_Q (1 / 2) 1 (fun p ↦ (p.1 t : ℝ))]
    fin_cases t <;> simp [p20Sub, p02Sub, p20, p02, q]
  have hzStarQ_obj : unitCost Q ⬝ᵥ zStarQ = 3 / 2 := by
    rw [unitCost_dotProduct]
    have hsum := sum_eq_add_of_two_mem hne_Q (1 / 2) 1 (fun _ : Q ↦ (1 : ℝ))
    simp only [one_mul] at hsum; rw [hsum]; norm_num
  let δStarQ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hδStarQ_feas :
      LinearProgramming.IsIneqDualFeasible (patternMatrix Q) (unitCost Q) δStarQ := by
    rw [isIneqDualFeasible_patternMatrix_iff]
    refine ⟨fun p hp ↦ ?_, fun t ↦ by fin_cases t <;> simp [δStarQ]⟩
    have h2 : (p 0 : ℝ) + (p 1 : ℝ) ≤ 2 := by
      exact_mod_cast hsum_le_two p ((mem_feasiblePatternFinset_iff hsPos).1 hp)
    rw [reducedCost_def, Fin.sum_univ_two]
    simp only [δStarQ, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have hqδStarQ : q ⬝ᵥ δStarQ = 3 / 2 := by
    simp [q, δStarQ, dotProduct, Fin.sum_univ_two]; norm_num
  have hzStarQ_opt :
      LinearProgramming.IsIneqPrimalOptimal (patternMatrix Q) q (unitCost Q) zStarQ :=
    ⟨hzStarQ_feas, fun _ hx' ↦ (hzStarQ_obj.trans hqδStarQ.symm).trans_le
      (LinearProgramming.ineq_weak_duality hx' hδStarQ_feas)⟩
  obtain ⟨hP₀', hFQ, zFinal, δFinal, hzFinal, _, _, _, hδFinalQ, hzFinalQ, hobjFinal⟩ :=
    columnGenRun_terminates_optimal B hB s hsPos hsLe q hqNonneg
  have hvalFinal : unitCost _ ⬝ᵥ zFinal = 3 / 2 := by
    rw [← hobjFinal]; exact (rmp_optimal_obj_unique hzFinalQ hzStarQ_opt).trans hzStarQ_obj
  have hstrict : P₀ ≠ columnGenRun B hB s hsPos hsLe q hqNonneg := fun heq ↦ by
    have hle := hz₀_opt.le_dotProduct
      (isIneqPrimalFeasible_extendPatternWeights heq.symm.subset hzFinal.isIneqPrimalFeasible)
    rw [unitCost_dotProduct_extendPatternWeights heq.symm.subset, hvalFinal, hz₀_obj] at hle
    norm_num at hle
  -- Integer minimum minBinsPattern Q qNat = 2
  have hp10_memQ : p10 ∈ Q := (mem_feasiblePatternFinset_iff hsPos).2 (by
    rw [isFeasiblePattern_iff, Fin.sum_univ_two]; simp [p10, s, B]; norm_num)
  have hne_int : p10 ≠ p02 := fun h ↦ by have h0 := congrFun h 0; simp [p10, p02] at h0
  let zInt : (Fin 2 → ℕ) → ℕ := fun p ↦ if p = p10 then 1 else if p = p02 then 1 else 0
  have hzInt_split : ∀ f : (Fin 2 → ℕ) → ℕ, (∑ p ∈ Q, f p * zInt p) = f p10 + f p02 := fun f ↦ by
    have h1 : ∀ p : Fin 2 → ℕ, f p * zInt p =
        (if p = p10 then f p else 0) + (if p = p02 then f p else 0) := fun p ↦ by
      dsimp [zInt]
      by_cases h1 : p = p10
      · subst h1; simp [hne_int]
      · by_cases h2 : p = p02
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp [h1, Finset.sum_add_distrib, hp10_memQ, hp02_memQ]
  have hzInt_feas : IsPatternPlanFeasible Q qNat zInt := fun t ↦ by
    rw [hzInt_split (fun p ↦ p t)]; fin_cases t <;> simp [p10, p02, qNat]
  have hzInt_cnt : patternPlanBinCount Q zInt = 2 := by
    rw [patternPlanBinCount_def]; simpa using hzInt_split (fun _ ↦ 1)
  have hmin_ub : minBinsPattern Q qNat ≤ 2 := by
    simpa [hzInt_cnt] using minBinsPattern_le_binCount hzInt_feas
  have hmin_lb : 2 ≤ minBinsPattern Q qNat := by
    rw [minBinsPattern_def]; refine le_sInf fun n ⟨z, hz, hn⟩ ↦ ?_; subst hn
    have hdem0 := hz 0; have hdem1 := hz 1
    have hvol : 13 ≤ ∑ p ∈ Q, (5 * p 0 + 4 * p 1) * z p := by
      have h13 : 13 ≤ 5 * (∑ p ∈ Q, p 0 * z p) + 4 * (∑ p ∈ Q, p 1 * z p) := by
        simp only [qNat, Matrix.cons_val_zero, Matrix.cons_val_one] at hdem0 hdem1; omega
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib] at h13
      exact h13.trans_eq (Finset.sum_congr rfl fun p _ ↦ by ring)
    have hcap : ∑ p ∈ Q, (5 * p 0 + 4 * p 1) * z p ≤ 10 * patternPlanBinCount Q z := by
      rw [patternPlanBinCount_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hfp := (mem_feasiblePatternFinset_iff hsPos).1 hp
      rw [isFeasiblePattern_iff, Fin.sum_univ_two] at hfp
      simp only [s, B, Matrix.cons_val_zero, Matrix.cons_val_one] at hfp
      have h54nat : 5 * p 0 + 4 * p 1 ≤ 10 := by exact_mod_cast (by linarith :
        (5 * (p 0 : ℝ) + 4 * (p 1 : ℝ)) ≤ 10)
      exact Nat.mul_le_mul_right (z p) h54nat
    exact Nat.cast_le.mpr (by omega : 2 ≤ patternPlanBinCount Q z)
  have hmin_eq : minBinsPattern Q qNat = 2 := le_antisymm hmin_ub hmin_lb
  have hmin_ilp : minBinsILP B s qNat 3 = 2 := by
    have hU : ∑ t : Fin 2, qNat t ≤ 3 := by simp [qNat, Fin.sum_univ_two]
    rw [minBinsILP_eq_minBinsPattern hsPos hsLe hU]; exact hmin_eq
  refine ⟨⟨z₀, hz₀_opt, hδ₀_opt, hz₀_obj, hqδ₀⟩,
    ⟨hp20_memQ, hp20_nmem, hpr_p20, hrc_p20⟩,
    ⟨hp02_memQ, hp02_nmem, hpr_p02, hrc_p02⟩,
    ⟨hB, hsPos, hsLe, hqNonneg, zFinal, δFinal, hP₀', hstrict, hFQ, hzFinalQ, hδFinalQ,
      hvalFinal, hmin_eq, hmin_ilp, by linarith⟩⟩

end Witnesses

end Papers.«arxiv_2409_04456»
