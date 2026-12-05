module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Mo Liu, Yining Wang, Yuan Zhou, "A
   Re-solving Heuristic for Dynamic Assortment Optimization with Knapsack Constraints",
   arXiv:2407.05564, https://arxiv.org/abs/2407.05564. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Dynamic Assortment Optimization with Knapsack Constraints: Core Definitions

Core definitions and technical assumptions for the multi-period dynamic assortment optimization
problem under the multinomial logit (MNL) choice model and resource knapsack constraints
(`arXiv:2407.05564`).

## Main declarations

- `Papers.arxiv_2407_05564.MNLAssortmentModel`: MNL model `(A, r, v)` with `N` products and `M`
  resources, `A_{ij} ≥ 0`, `r_i ∈ [0, 1]`, and `v_i > 0`.
- `Papers.arxiv_2407_05564.mnlChoiceProb`, `assortmentRevenue`, `assortmentResourceUse`:
  MNL choice probabilities, assortment expected revenue `R(S)`, and expected resource use.
- `Papers.arxiv_2407_05564.fluidRevenue`, `fluidPurchaseProb`, `fluidResourceUse`:
  fractional relaxation `R(x)`, `ν(x)`, and `Aᵀ ν(x)` on `[0, 1]^N`.
- `Papers.arxiv_2407_05564.FluidFeasible`, `fluidOptVal`, `IsFluidOptimal`:
  the fluid approximation program `Φ(γ)`.
- `Papers.arxiv_2407_05564.PsiFeasible`, `psiOptVal`, `IsPsiOptimal`:
  the denominator-budgeted linear program `Ψ(γ, s)`.
- `Papers.arxiv_2407_05564.PsiConstraintIdx`, `psiStdMatrix`, `psiStdRhs`:
  standard inequality form `Ã x ≤ b̃` for `Ψ(γ, s)`.
- `Papers.arxiv_2407_05564.AssumptionsA1A2A3`: standing boundedness, positive inventory, and
  non-degeneracy assumptions (A1)–(A3).
- `Papers.arxiv_2407_05564.remainingInv`, `IsAdmissiblePolicy`: multi-period admissible policy
  dynamics under knapsack inventory constraints and MNL customer choice.

## Source correspondence

- Problem formulation and MNL model: `arxiv.tex`.
- Fluid approximation and LP reformulation: `\label{defn:fluid}`, `\label{eq:Psi}`.
- Assumptions (A1)–(A3): `arxiv.tex` §2.2.

## Formalization notes

None in the core definitions of this module.
-/

namespace Papers.arxiv_2407_05564

public section

open Finset Matrix MeasureTheory

/-- An MNL assortment optimization model `ℳ = (A, r, v)` with `N` products and `M` resources. -/
@[ext]
structure MNLAssortmentModel (N M : ℕ) where
  /-- Resource consumption matrix `A_{ij}`: units of resource `j` consumed by one unit of `i`. -/
  A : Matrix (Fin N) (Fin M) ℝ
  /-- Product profits `r_i ∈ [0, 1]`. -/
  r : Fin N → ℝ
  /-- MNL preference scores `v_i > 0` (with no-purchase score normalized to `v_0 = 1`). -/
  v : Fin N → ℝ
  /-- Nonnegativity of resource consumption `A_{ij} ≥ 0`. -/
  A_nonneg : ∀ i j, 0 ≤ A i j
  /-- Nonnegativity of product profits `r_i ≥ 0`. -/
  r_nonneg : ∀ i, 0 ≤ r i
  /-- Upper bound `r_i ≤ 1` on product profits. -/
  r_le_one : ∀ i, r i ≤ 1
  /-- Positivity of preference scores `v_i > 0`. -/
  v_pos : ∀ i, 0 < v i

section BasicDefs

variable {N M : ℕ} (model : MNLAssortmentModel N M)

/-- Indicator vector `1_{i ∈ S}` of an assortment `S ⊆ Fin N`. -/
def indicatorVec (S : Finset (Fin N)) : Fin N → ℝ :=
  fun i ↦ if i ∈ S then 1 else 0

lemma indicatorVec_def (S : Finset (Fin N)) :
    indicatorVec S = fun i ↦ if i ∈ S then 1 else 0 := by
  rfl

@[simp]
lemma indicatorVec_apply (S : Finset (Fin N)) (i : Fin N) :
    indicatorVec S i = if i ∈ S then 1 else 0 := by
  rfl

lemma indicatorVec_nonneg (S : Finset (Fin N)) (i : Fin N) : 0 ≤ indicatorVec S i := by
  simp only [indicatorVec_apply]; split_ifs <;> norm_num

lemma indicatorVec_le_one (S : Finset (Fin N)) (i : Fin N) : indicatorVec S i ≤ 1 := by
  simp only [indicatorVec_apply]; split_ifs <;> norm_num

lemma sum_indicatorVec (S : Finset (Fin N)) :
    ∑ i : Fin N, indicatorVec S i = (S.card : ℝ) := by
  simp [indicatorVec_apply]

/-- MNL denominator `1 + ∑ i, v_i x_i` for a fractional assortment `x : Fin N → ℝ`. -/
def mnlDenom (x : Fin N → ℝ) : ℝ :=
  1 + ∑ i : Fin N, model.v i * x i

lemma mnlDenom_def (x : Fin N → ℝ) :
    mnlDenom model x = 1 + ∑ i : Fin N, model.v i * x i := by
  rfl

/-- MNL denominator `1 + ∑ i ∈ S, v_i` for a discrete assortment `S : Finset (Fin N)`. -/
def assortmentDenom (S : Finset (Fin N)) : ℝ :=
  1 + ∑ i ∈ S, model.v i

lemma assortmentDenom_def (S : Finset (Fin N)) :
    assortmentDenom model S = 1 + ∑ i ∈ S, model.v i := by
  rfl

@[simp]
lemma mnlDenom_indicatorVec (S : Finset (Fin N)) :
    mnlDenom model (indicatorVec S) = assortmentDenom model S := by
  simp [mnlDenom_def, assortmentDenom_def, indicatorVec_apply, mul_ite, Finset.sum_ite_mem]

lemma one_le_mnlDenom {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i) : 1 ≤ mnlDenom model x := by
  rw [mnlDenom_def]
  have hsum : 0 ≤ ∑ i : Fin N, model.v i * x i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (model.v_pos i).le (hx i)
  linarith

lemma mnlDenom_pos {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 < mnlDenom model x :=
  lt_of_lt_of_le one_pos (one_le_mnlDenom model hx)

lemma one_le_assortmentDenom (S : Finset (Fin N)) : 1 ≤ assortmentDenom model S := by
  rw [← mnlDenom_indicatorVec]
  exact one_le_mnlDenom model (indicatorVec_nonneg S)

lemma assortmentDenom_pos (S : Finset (Fin N)) : 0 < assortmentDenom model S :=
  lt_of_lt_of_le one_pos (one_le_assortmentDenom model S)

/-- MNL choice probability `Pr[i_t = i | S]` for product `i` given assortment `S`. -/
noncomputable def mnlChoiceProb (S : Finset (Fin N)) (i : Fin N) : ℝ :=
  if i ∈ S then model.v i / assortmentDenom model S else 0

lemma mnlChoiceProb_def (S : Finset (Fin N)) :
    mnlChoiceProb model S = fun i ↦ if i ∈ S then model.v i / assortmentDenom model S else 0 := by
  rfl

@[simp]
lemma mnlChoiceProb_apply (S : Finset (Fin N)) (i : Fin N) :
    mnlChoiceProb model S i = if i ∈ S then model.v i / assortmentDenom model S else 0 := by
  rfl

/-- MNL no-purchase probability `Pr[i_t = 0 | S]` given assortment `S`. -/
noncomputable def mnlNoPurchaseProb (S : Finset (Fin N)) : ℝ :=
  1 / assortmentDenom model S

lemma mnlNoPurchaseProb_def (S : Finset (Fin N)) :
    mnlNoPurchaseProb model S = 1 / assortmentDenom model S := by
  rfl

lemma mnlChoiceProb_nonneg (S : Finset (Fin N)) (i : Fin N) : 0 ≤ mnlChoiceProb model S i := by
  rw [mnlChoiceProb_apply]
  split_ifs
  · exact div_nonneg (model.v_pos i).le (assortmentDenom_pos model S).le
  · exact le_rfl

lemma mnlNoPurchaseProb_pos (S : Finset (Fin N)) : 0 < mnlNoPurchaseProb model S :=
  one_div_pos.mpr (assortmentDenom_pos model S)

lemma mnlNoPurchaseProb_add_sum_choiceProb (S : Finset (Fin N)) :
    mnlNoPurchaseProb model S + ∑ i : Fin N, mnlChoiceProb model S i = 1 := by
  rw [mnlNoPurchaseProb_def, mnlChoiceProb_def]
  simp only [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, ← add_div]
  have hpos : assortmentDenom model S ≠ 0 := (assortmentDenom_pos model S).ne'
  rw [div_eq_one_iff_eq hpos, assortmentDenom_def]

/-- Expected revenue `R(S)` of offering assortment `S`. -/
noncomputable def assortmentRevenue (S : Finset (Fin N)) : ℝ :=
  (∑ i ∈ S, model.r i * model.v i) / assortmentDenom model S

lemma assortmentRevenue_def (S : Finset (Fin N)) :
    assortmentRevenue model S = (∑ i ∈ S, model.r i * model.v i) / assortmentDenom model S := by
  rfl

lemma assortmentRevenue_eq_sum_mul (S : Finset (Fin N)) :
    assortmentRevenue model S = ∑ i : Fin N, model.r i * mnlChoiceProb model S i := by
  rw [assortmentRevenue_def, mnlChoiceProb_def]
  simp only [mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, mul_div_assoc',
    ← Finset.sum_div]

lemma assortmentRevenue_nonneg (S : Finset (Fin N)) : 0 ≤ assortmentRevenue model S := by
  rw [assortmentRevenue_def]
  exact div_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (model.r_nonneg i) (model.v_pos i).le)
    (assortmentDenom_pos model S).le

lemma assortmentRevenue_lt_one (S : Finset (Fin N)) : assortmentRevenue model S < 1 := by
  rw [assortmentRevenue_def, div_lt_one (assortmentDenom_pos model S), assortmentDenom_def]
  have hle : ∑ i ∈ S, model.r i * model.v i ≤ ∑ i ∈ S, model.v i :=
    Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_left (model.v_pos i).le (model.r_le_one i)
  linarith

/-- Expected consumption `(Aᵀ ν(S))_j` of resource `j` when offering assortment `S`. -/
noncomputable def assortmentResourceUse (S : Finset (Fin N)) (j : Fin M) : ℝ :=
  ∑ i : Fin N, model.A i j * mnlChoiceProb model S i

lemma assortmentResourceUse_def (S : Finset (Fin N)) :
    assortmentResourceUse model S = fun j ↦ ∑ i : Fin N, model.A i j * mnlChoiceProb model S i := by
  rfl

@[simp]
lemma assortmentResourceUse_apply (S : Finset (Fin N)) (j : Fin M) :
    assortmentResourceUse model S j = ∑ i : Fin N, model.A i j * mnlChoiceProb model S i := by
  rfl

/-- Fractional objective `R(x) = (∑ i, r_i v_i x_i) / (1 + ∑ i, v_i x_i)`. -/
noncomputable def fluidRevenue (x : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, model.r i * model.v i * x i) / mnlDenom model x

lemma fluidRevenue_def (x : Fin N → ℝ) :
    fluidRevenue model x = (∑ i : Fin N, model.r i * model.v i * x i) / mnlDenom model x := by
  rfl

@[simp]
lemma fluidRevenue_indicatorVec (S : Finset (Fin N)) :
    fluidRevenue model (indicatorVec S) = assortmentRevenue model S := by
  rw [fluidRevenue_def, assortmentRevenue_def, mnlDenom_indicatorVec]
  congr 1
  simp [indicatorVec_apply, mul_ite, Finset.sum_ite_mem]

lemma fluidRevenue_nonneg {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ fluidRevenue model x := by
  rw [fluidRevenue_def]
  exact div_nonneg
    (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (model.r_nonneg i) (model.v_pos i).le) (hx i))
    (mnlDenom_pos model hx).le

lemma fluidRevenue_lt_one {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i) :
    fluidRevenue model x < 1 := by
  rw [fluidRevenue_def, div_lt_one (mnlDenom_pos model hx), mnlDenom_def]
  have hle : ∑ i : Fin N, model.r i * model.v i * x i ≤ ∑ i : Fin N, model.v i * x i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (model.v_pos i).le (hx i)) (model.r_le_one i)
  linarith

/-- Fractional purchase probability `[ν(x)]_i = v_i x_i / (1 + ∑ k, v_k x_k)`. -/
noncomputable def fluidPurchaseProb (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  model.v i * x i / mnlDenom model x

lemma fluidPurchaseProb_def (x : Fin N → ℝ) :
    fluidPurchaseProb model x = fun i ↦ model.v i * x i / mnlDenom model x := by
  rfl

@[simp]
lemma fluidPurchaseProb_apply (x : Fin N → ℝ) (i : Fin N) :
    fluidPurchaseProb model x i = model.v i * x i / mnlDenom model x := by
  rfl

lemma fluidPurchaseProb_indicatorVec (S : Finset (Fin N)) (i : Fin N) :
    fluidPurchaseProb model (indicatorVec S) i = mnlChoiceProb model S i := by
  rw [fluidPurchaseProb_apply, mnlChoiceProb_apply, mnlDenom_indicatorVec, indicatorVec_apply]
  split_ifs <;> simp

/-- Fractional resource consumption `(Aᵀ ν(x))_j = ∑ i, A_{ij} ν_i(x)`. -/
noncomputable def fluidResourceUse (x : Fin N → ℝ) (j : Fin M) : ℝ :=
  ∑ i : Fin N, model.A i j * fluidPurchaseProb model x i

lemma fluidResourceUse_def (x : Fin N → ℝ) :
    fluidResourceUse model x = fun j ↦ ∑ i : Fin N, model.A i j * fluidPurchaseProb model x i := by
  rfl

@[simp]
lemma fluidResourceUse_apply (x : Fin N → ℝ) (j : Fin M) :
    fluidResourceUse model x j = ∑ i : Fin N, model.A i j * fluidPurchaseProb model x i := by
  rfl

lemma fluidResourceUse_indicatorVec (S : Finset (Fin N)) (j : Fin M) :
    fluidResourceUse model (indicatorVec S) j = assortmentResourceUse model S j := by
  simp only [fluidResourceUse_apply, assortmentResourceUse_apply, fluidPurchaseProb_indicatorVec,
    mnlChoiceProb_apply, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]

end BasicDefs

section Programs

variable {N M : ℕ} (model : MNLAssortmentModel N M)

/-- Feasibility in the fluid approximation `Φ(γ)`: `x ∈ [0,1]^N`, `∑ x_i ≤ K`, `Aᵀ ν(x) ≤ γ`. -/
def FluidFeasible (K : ℕ) (γ : Fin M → ℝ) (x : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ (∑ i : Fin N, x i ≤ (K : ℝ)) ∧
    ∀ j, fluidResourceUse model x j ≤ γ j

lemma fluidFeasible_def (K : ℕ) (γ : Fin M → ℝ) (x : Fin N → ℝ) :
    FluidFeasible model K γ x =
      ((∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ (∑ i : Fin N, x i ≤ (K : ℝ)) ∧
        ∀ j, fluidResourceUse model x j ≤ γ j) := by
  rfl

@[simp]
lemma fluidFeasible_iff (K : ℕ) (γ : Fin M → ℝ) (x : Fin N → ℝ) :
    FluidFeasible model K γ x ↔
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ (∑ i : Fin N, x i ≤ (K : ℝ)) ∧
        ∀ j, fluidResourceUse model x j ≤ γ j := by rfl

lemma fluidFeasible_zero {K : ℕ} {γ : Fin M → ℝ} (hγ : ∀ j, 0 ≤ γ j) :
    FluidFeasible model K γ 0 := by
  refine ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp, fun j ↦ ?_⟩
  simpa [fluidResourceUse_apply, fluidPurchaseProb_apply] using hγ j

/-- Optimal value `Φ(γ)` of the fluid approximation problem. -/
noncomputable def fluidOptVal (K : ℕ) (γ : Fin M → ℝ) : ℝ :=
  sSup (fluidRevenue model '' {x | FluidFeasible model K γ x})

lemma fluidOptVal_def (K : ℕ) (γ : Fin M → ℝ) :
    fluidOptVal model K γ = sSup (fluidRevenue model '' {x | FluidFeasible model K γ x}) := by
  rfl

/-- Optimality of `x` in the fluid approximation problem `Φ(γ)`. -/
def IsFluidOptimal (K : ℕ) (γ : Fin M → ℝ) (x : Fin N → ℝ) : Prop :=
  FluidFeasible model K γ x ∧ ∀ y, FluidFeasible model K γ y →
    fluidRevenue model y ≤ fluidRevenue model x

lemma isFluidOptimal_def (K : ℕ) (γ : Fin M → ℝ) (x : Fin N → ℝ) :
    IsFluidOptimal model K γ x =
      (FluidFeasible model K γ x ∧ ∀ y, FluidFeasible model K γ y →
        fluidRevenue model y ≤ fluidRevenue model x) := by
  rfl

@[simp]
lemma isFluidOptimal_iff (K : ℕ) (γ : Fin M → ℝ) (x : Fin N → ℝ) :
    IsFluidOptimal model K γ x ↔
      FluidFeasible model K γ x ∧ ∀ y, FluidFeasible model K γ y →
        fluidRevenue model y ≤ fluidRevenue model x := by rfl

lemma isFluidOptimal_eq_fluidOptVal {K : ℕ} {γ : Fin M → ℝ} {x : Fin N → ℝ}
    (hx : IsFluidOptimal model K γ x) :
    fluidRevenue model x = fluidOptVal model K γ := by
  rw [fluidOptVal_def]
  refine le_antisymm ?_ ?_
  · refine le_csSup ?_ ⟨x, hx.1, rfl⟩
    exact ⟨1, by rintro _ ⟨y, hy, rfl⟩; exact (fluidRevenue_lt_one model fun i ↦ (hy.1 i).1).le⟩
  · refine csSup_le ⟨fluidRevenue model x, x, hx.1, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hx.2 y hy

/-- Linear objective `∑ i, r_i v_i x_i` of the LP reformulation `Ψ(γ, s)`. -/
def psiObj (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, model.r i * model.v i * x i

lemma psiObj_def (x : Fin N → ℝ) :
    psiObj model x = ∑ i : Fin N, model.r i * model.v i * x i := by
  rfl

lemma psiObj_eq_fluidRevenue_mul {x : Fin N → ℝ} (hx : mnlDenom model x ≠ 0) :
    psiObj model x = fluidRevenue model x * mnlDenom model x := by
  rw [psiObj_def, fluidRevenue_def, div_mul_cancel₀ _ hx]

/-- Feasibility in the denominator-budgeted LP `Ψ(γ, s)`. -/
def PsiFeasible (K : ℕ) (γ : Fin M → ℝ) (s : ℝ) (x : Fin N → ℝ) : Prop :=
  FluidFeasible model K γ x ∧ mnlDenom model x ≤ s

lemma psiFeasible_def (K : ℕ) (γ : Fin M → ℝ) (s : ℝ) (x : Fin N → ℝ) :
    PsiFeasible model K γ s x = (FluidFeasible model K γ x ∧ mnlDenom model x ≤ s) := by
  rfl

@[simp]
lemma psiFeasible_iff (K : ℕ) (γ : Fin M → ℝ) (s : ℝ) (x : Fin N → ℝ) :
    PsiFeasible model K γ s x ↔ FluidFeasible model K γ x ∧ mnlDenom model x ≤ s := by rfl

lemma psiFeasible_zero {K : ℕ} {γ : Fin M → ℝ} {s : ℝ} (hγ : ∀ j, 0 ≤ γ j) (hs : 1 ≤ s) :
    PsiFeasible model K γ s 0 :=
  ⟨fluidFeasible_zero model hγ, by simpa [mnlDenom_def] using hs⟩

/-- Optimal value `Ψ(γ, s)` of the denominator-budgeted LP. -/
noncomputable def psiOptVal (K : ℕ) (γ : Fin M → ℝ) (s : ℝ) : ℝ :=
  sSup (psiObj model '' {x | PsiFeasible model K γ s x})

lemma psiOptVal_def (K : ℕ) (γ : Fin M → ℝ) (s : ℝ) :
    psiOptVal model K γ s = sSup (psiObj model '' {x | PsiFeasible model K γ s x}) := by
  rfl

/-- Optimality of `x` in `Ψ(γ, s)`. -/
def IsPsiOptimal (K : ℕ) (γ : Fin M → ℝ) (s : ℝ) (x : Fin N → ℝ) : Prop :=
  PsiFeasible model K γ s x ∧ ∀ y, PsiFeasible model K γ s y → psiObj model y ≤ psiObj model x

lemma isPsiOptimal_def (K : ℕ) (γ : Fin M → ℝ) (s : ℝ) (x : Fin N → ℝ) :
    IsPsiOptimal model K γ s x =
      (PsiFeasible model K γ s x ∧
        ∀ y, PsiFeasible model K γ s y → psiObj model y ≤ psiObj model x) := by
  rfl

@[simp]
lemma isPsiOptimal_iff (K : ℕ) (γ : Fin M → ℝ) (s : ℝ) (x : Fin N → ℝ) :
    IsPsiOptimal model K γ s x ↔
      PsiFeasible model K γ s x ∧
        ∀ y, PsiFeasible model K γ s y → psiObj model y ≤ psiObj model x :=
  by rfl

lemma isPsiOptimal_eq_psiOptVal {K : ℕ} {γ : Fin M → ℝ} {s : ℝ} {x : Fin N → ℝ}
    (hx : IsPsiOptimal model K γ s x) :
    psiObj model x = psiOptVal model K γ s := by
  rw [psiOptVal_def]
  refine le_antisymm ?_ ?_
  · refine le_csSup ?_ ⟨x, hx.1, rfl⟩
    refine ⟨∑ i : Fin N, model.v i, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact Finset.sum_le_sum fun i _ ↦ by
      have h1 : model.r i * model.v i ≤ model.v i :=
        mul_le_of_le_one_left (model.v_pos i).le (model.r_le_one i)
      have h2 : model.r i * model.v i * y i ≤ model.r i * model.v i * 1 :=
        mul_le_mul_of_nonneg_left (hy.1.1 i).2
          (mul_nonneg (model.r_nonneg i) (model.v_pos i).le)
      linarith
  · refine csSup_le ⟨psiObj model x, x, hx.1, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hx.2 y hy

end Programs

section StandardFormPsi

/-- Index type for the `M + 2 + 2N` linear inequality constraints of `Ψ(γ, s)`. -/
inductive PsiConstraintIdx (N M : ℕ) : Type
  /-- Capacity constraint `∑ x_i ≤ K`. -/
  | cap : PsiConstraintIdx N M
  /-- Resource constraint `∑_i (A_{ij} - γ_j) v_i x_i ≤ γ_j`. -/
  | resource (j : Fin M) : PsiConstraintIdx N M
  /-- Denominator constraint `∑_i v_i x_i ≤ s - 1`. -/
  | denom : PsiConstraintIdx N M
  /-- Variable upper bound `x_i ≤ 1`. -/
  | upper (i : Fin N) : PsiConstraintIdx N M
  /-- Variable lower bound `-x_i ≤ 0`. -/
  | lower (i : Fin N) : PsiConstraintIdx N M
  deriving DecidableEq, Fintype

variable {N M : ℕ} (model : MNLAssortmentModel N M)

/-- Standard-form constraint matrix `Ã(γ)` for `Ψ(γ, s)`. -/
def psiStdMatrix (γ : Fin M → ℝ) : Matrix (PsiConstraintIdx N M) (Fin N) ℝ :=
  Matrix.of fun c i ↦ match c with
    | .cap => 1
    | .resource j => (model.A i j - γ j) * model.v i
    | .denom => model.v i
    | .upper i' => if i = i' then 1 else 0
    | .lower i' => if i = i' then -1 else 0

lemma psiStdMatrix_def (γ : Fin M → ℝ) :
    psiStdMatrix model γ = Matrix.of fun c i ↦ match c with
      | .cap => 1
      | .resource j => (model.A i j - γ j) * model.v i
      | .denom => model.v i
      | .upper i' => if i = i' then 1 else 0
      | .lower i' => if i = i' then -1 else 0 := by
  rfl

@[simp]
lemma psiStdMatrix_apply (γ : Fin M → ℝ) (c : PsiConstraintIdx N M) (i : Fin N) :
    psiStdMatrix model γ c i = match c with
      | .cap => 1
      | .resource j => (model.A i j - γ j) * model.v i
      | .denom => model.v i
      | .upper i' => if i = i' then 1 else 0
      | .lower i' => if i = i' then -1 else 0 := by
  rfl

/-- Standard-form right-hand side vector `b̃(γ, s)` for `Ψ(γ, s)`. -/
def psiStdRhs (K : ℕ) (γ : Fin M → ℝ) (s : ℝ) (c : PsiConstraintIdx N M) : ℝ :=
  match c with
    | .cap => (K : ℝ)
    | .resource j => γ j
    | .denom => s - 1
    | .upper _ => 1
    | .lower _ => 0

lemma psiStdRhs_def (K : ℕ) (γ : Fin M → ℝ) (s : ℝ) :
    psiStdRhs (N := N) (M := M) K γ s = fun c ↦ match c with
      | .cap => (K : ℝ)
      | .resource j => γ j
      | .denom => s - 1
      | .upper _ => 1
      | .lower _ => 0 := by
  rfl

@[simp]
lemma psiStdRhs_apply (K : ℕ) (γ : Fin M → ℝ) (s : ℝ) (c : PsiConstraintIdx N M) :
    psiStdRhs K γ s c = match c with
      | .cap => (K : ℝ)
      | .resource j => γ j
      | .denom => s - 1
      | .upper _ => 1
      | .lower _ => 0 := by
  rfl

lemma psiStdMatrix_mulVec_eq (γ : Fin M → ℝ) (x : Fin N → ℝ) :
    (psiStdMatrix model γ *ᵥ x) .cap = ∑ i : Fin N, x i ∧
    (∀ j, (psiStdMatrix model γ *ᵥ x) (.resource j) =
      ∑ i : Fin N, (model.A i j - γ j) * model.v i * x i) ∧
    (psiStdMatrix model γ *ᵥ x) .denom = ∑ i : Fin N, model.v i * x i ∧
    (∀ i, (psiStdMatrix model γ *ᵥ x) (.upper i) = x i) ∧
    (∀ i, (psiStdMatrix model γ *ᵥ x) (.lower i) = -x i) := by
  refine ⟨?_, fun j ↦ ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    simp [Matrix.mulVec, dotProduct, psiStdMatrix_apply]

lemma psiFeasible_iff_std (K : ℕ) (γ : Fin M → ℝ) (s : ℝ) (x : Fin N → ℝ) :
    PsiFeasible model K γ s x ↔
      ∀ c : PsiConstraintIdx N M, (psiStdMatrix model γ *ᵥ x) c ≤ psiStdRhs K γ s c := by
  obtain ⟨hcap, hres, hden, hup, hlo⟩ := psiStdMatrix_mulVec_eq model γ x
  constructor
  · rintro ⟨⟨hx01, hxK, hxres⟩, hxden⟩ c
    cases c with
    | cap => simpa [hcap] using hxK
    | resource j =>
      rw [hres j, psiStdRhs_apply]
      have hpos : 0 < mnlDenom model x := mnlDenom_pos model fun i ↦ (hx01 i).1
      have h1 := (div_le_iff₀ hpos).mp (by
        simpa [fluidResourceUse_apply, fluidPurchaseProb_apply, mul_div_assoc', ← Finset.sum_div]
          using hxres j)
      rw [mnlDenom_def] at h1
      have hsub : ∑ i : Fin N, (model.A i j - γ j) * model.v i * x i =
          (∑ i : Fin N, model.A i j * (model.v i * x i)) -
            γ j * ∑ i : Fin N, model.v i * x i := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
      dsimp only
      linarith
    | denom =>
      rw [hden, psiStdRhs_apply]
      rw [mnlDenom_def] at hxden
      dsimp only
      linarith
    | upper i => simpa [hup i] using (hx01 i).2
    | lower i => simpa [hlo i] using (hx01 i).1
  · intro h
    have hx0 : ∀ i, 0 ≤ x i := fun i ↦ by simpa [hlo i] using h (.lower i)
    have hx1 : ∀ i, x i ≤ 1 := fun i ↦ by simpa [hup i] using h (.upper i)
    refine ⟨⟨fun i ↦ ⟨hx0 i, hx1 i⟩, ?_, ?_⟩, ?_⟩
    · simpa [hcap] using h .cap
    · intro j
      have hj := h (.resource j)
      rw [hres j, psiStdRhs_apply] at hj
      dsimp only at hj
      have hpos : 0 < mnlDenom model x := mnlDenom_pos model hx0
      rw [fluidResourceUse_apply]
      simp only [fluidPurchaseProb_apply, mul_div_assoc', ← Finset.sum_div]
      rw [div_le_iff₀ hpos, mnlDenom_def]
      have hsub : ∑ i : Fin N, (model.A i j - γ j) * model.v i * x i =
          (∑ i : Fin N, model.A i j * (model.v i * x i)) -
            γ j * ∑ i : Fin N, model.v i * x i := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
      linarith
    · have hd := h .denom
      rw [hden, psiStdRhs_apply] at hd
      dsimp only at hd
      rw [mnlDenom_def]
      linarith

/-- Standing Assumptions (A1)–(A3) on the model `ℳ`, capacity `K`, and normalized initial
inventory `γ₀`, with parameters `A₀`, `B₀`, `γmin`, `ρ₀`, `χ₀`, fluid optimum `xF`, and
invariant active basis `B`. -/
structure AssumptionsA1A2A3 (model : MNLAssortmentModel N M) (K : ℕ) (γ₀ : Fin M → ℝ)
    (A₀ B₀ γmin ρ₀ χ₀ : ℝ) (xF : Fin N → ℝ) (B : Fin N → PsiConstraintIdx N M) : Prop where
  /-- Positivity of `A₀ ≥ 0` and `B₀ > 0` in (A1). -/
  A₀_nonneg : 0 ≤ A₀
  B₀_pos : 0 < B₀
  /-- (A1): `v_i ≤ B₀` for all `i`. -/
  v_le_B₀ : ∀ i, model.v i ≤ B₀
  /-- (A1): `A_{ij} ≤ A₀` for all `i, j`. -/
  A_le_A₀ : ∀ i j, model.A i j ≤ A₀
  /-- Positivity of `γmin > 0` in (A2). -/
  γmin_pos : 0 < γmin
  /-- (A2): `γ_{0,j} ≥ γmin` for all `j`. -/
  γmin_le_γ₀ : ∀ j, γmin ≤ γ₀ j
  /-- Positivity and ordering of `ρ₀, χ₀ ∈ (0, γmin)` in (A3). -/
  ρ₀_pos : 0 < ρ₀
  χ₀_pos : 0 < χ₀
  ρ₀_lt_γmin : ρ₀ < γmin
  χ₀_lt_γmin : χ₀ < γmin
  /-- `xF` is an optimal solution to the fluid problem `Φ(γ₀)`. -/
  xF_opt : IsFluidOptimal model K γ₀ xF
  /-- (A3)(1): `∑ i, v_i x_i^F > ρ₀`. -/
  denom_slack_gt_ρ₀ : ρ₀ < ∑ i : Fin N, model.v i * xF i
  /-- Injectivity of the active basis indexing `B : Fin N → PsiConstraintIdx N M`. -/
  basis_injective : Function.Injective B
  /-- (A3)(2)–(3): on the `ρ₀`-neighborhood of `(γ₀, 1 + ∑ v_i x_i^F)`, every optimal solution to
  `Ψ(γ, s)` exists with exact binding constraint set `Set.range B`, and the binding submatrix
  is invertible with smallest singular value at least `χ₀`. -/
  local_stability :
    ∀ (δ : Fin M → ℝ) (ε : ℝ), (∀ j, |δ j| ≤ ρ₀) → |ε| ≤ ρ₀ →
      let γ := γ₀ + δ
      let s := mnlDenom model xF + ε
      (∃ x', IsPsiOptimal model K γ s x') ∧
      (∀ x', IsPsiOptimal model K γ s x' →
        {c | (psiStdMatrix model γ *ᵥ x') c = psiStdRhs K γ s c} = Set.range B) ∧
      IsUnit ((psiStdMatrix model γ).submatrix B id) ∧
      (1 ≤ N → χ₀ ≤ ((psiStdMatrix model γ).submatrix B id).singularValue (N - 1))

end StandardFormPsi

section AdmissiblePolicy

variable {N M : ℕ} (model : MNLAssortmentModel N M)

/-- Single-period realized profit `r_{i_t}` (with `r_0 = 0` for `none`). -/
def choiceProfit : Option (Fin N) → ℝ
  | none => 0
  | some i => model.r i

lemma choiceProfit_def (c : Option (Fin N)) :
    choiceProfit model c = match c with | none => 0 | some i => model.r i := by
  cases c <;> rfl

@[simp]
lemma choiceProfit_none : choiceProfit model none = 0 := by rfl

@[simp]
lemma choiceProfit_some (i : Fin N) : choiceProfit model (some i) = model.r i := by rfl

lemma choiceProfit_nonneg (c : Option (Fin N)) : 0 ≤ choiceProfit model c := by
  cases c with
  | none => exact le_rfl
  | some i => exact model.r_nonneg i

/-- Single-period realized consumption `A_{i_t, j}` of resource `j` (`0` for `none`). -/
def choiceResourceUse : Option (Fin N) → Fin M → ℝ
  | none, _ => 0
  | some i, j => model.A i j

lemma choiceResourceUse_def (c : Option (Fin N)) (j : Fin M) :
    choiceResourceUse model c j = match c with | none => 0 | some i => model.A i j := by
  cases c <;> rfl

@[simp]
lemma choiceResourceUse_none (j : Fin M) : choiceResourceUse model none j = 0 := by rfl

@[simp]
lemma choiceResourceUse_some (i : Fin N) (j : Fin M) :
    choiceResourceUse model (some i) j = model.A i j := by rfl

lemma choiceResourceUse_nonneg (c : Option (Fin N)) (j : Fin M) :
    0 ≤ choiceResourceUse model c j := by
  cases c with
  | none => exact le_rfl
  | some i => exact model.A_nonneg i j

/-- Remaining inventory `C_{t, j}` at the start of period `t ∈ {0, …, T}` given initial
inventory `C₀` and realized customer choices `choice`. -/
def remainingInv (C₀ : Fin M → ℝ) {T : ℕ} {Ω : Type*}
    (choice : Fin T → Ω → Option (Fin N)) (t : Fin (T + 1)) (ω : Ω) (j : Fin M) : ℝ :=
  C₀ j - ∑ s : Fin T, if (s : ℕ) < (t : ℕ) then choiceResourceUse model (choice s ω) j else 0

lemma remainingInv_def (C₀ : Fin M → ℝ) {T : ℕ} {Ω : Type*}
    (choice : Fin T → Ω → Option (Fin N)) (t : Fin (T + 1)) (ω : Ω) (j : Fin M) :
    remainingInv model C₀ choice t ω j =
      C₀ j - ∑ s : Fin T,
        if (s : ℕ) < (t : ℕ) then choiceResourceUse model (choice s ω) j else 0 := by rfl

@[simp]
lemma remainingInv_zero (C₀ : Fin M → ℝ) {T : ℕ} {Ω : Type*}
    (choice : Fin T → Ω → Option (Fin N)) (ω : Ω) (j : Fin M) :
    remainingInv model C₀ choice 0 ω j = C₀ j := by
  simp [remainingInv_def]

lemma remainingInv_succ (C₀ : Fin M → ℝ) {T : ℕ} {Ω : Type*}
    (choice : Fin T → Ω → Option (Fin N)) (t : Fin T) (ω : Ω) (j : Fin M) :
    remainingInv model C₀ choice t.succ ω j =
      remainingInv model C₀ choice t.castSucc ω j -
        choiceResourceUse model (choice t ω) j := by
  simp only [remainingInv_def, Fin.val_succ, Fin.val_castSucc]
  have hsum : (∑ s : Fin T,
      if (s : ℕ) < (t : ℕ) + 1 then choiceResourceUse model (choice s ω) j else 0) =
      (∑ s : Fin T, if (s : ℕ) < (t : ℕ) then choiceResourceUse model (choice s ω) j else 0) +
        choiceResourceUse model (choice t ω) j := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ t),
      ← Finset.sum_erase_add Finset.univ (fun s : Fin T ↦
        if (s : ℕ) < (t : ℕ) then choiceResourceUse model (choice s ω) j else 0)
        (Finset.mem_univ t)]
    simp only [lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_irrefl, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hne : (s : ℕ) ≠ (t : ℕ) := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hs)
    have hiff : ((s : ℕ) < (t : ℕ) + 1) ↔ ((s : ℕ) < (t : ℕ)) := by omega
    simp [hiff]
  linarith

lemma remainingInv_last (C₀ : Fin M → ℝ) {T : ℕ} {Ω : Type*}
    (choice : Fin T → Ω → Option (Fin N)) (ω : Ω) (j : Fin M) :
    remainingInv model C₀ choice (Fin.last T) ω j =
      C₀ j - ∑ s : Fin T, choiceResourceUse model (choice s ω) j := by
  simp [remainingInv_def, Fin.is_lt]

/-- An admissible multi-period assortment policy execution over `T` periods with capacity `K`
and initial inventory `C₀` on a probability space `(Ω, P)`: each offered assortment `S_t` has
size at most `K`, respects remaining inventory `C_t ≥ A_{i,·}` for all `i ∈ S_t`, and induces
realized customer choices `choice t` distributed according to the MNL choice model given `S_t`. -/
structure IsAdmissiblePolicy (K : ℕ) (C₀ : Fin M → ℝ) {T : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Fin T → Ω → Finset (Fin N)) (choice : Fin T → Ω → Option (Fin N)) : Prop where
  /-- Level sets of `S t` are measurable. -/
  measurableSet_assortment : ∀ (t : Fin T) (s : Finset (Fin N)), MeasurableSet {ω | S t ω = s}
  /-- Level sets of `choice t` are measurable. -/
  measurableSet_choice : ∀ (t : Fin T) (c : Option (Fin N)), MeasurableSet {ω | choice t ω = c}
  /-- Hard assortment cardinality constraint `|S_t| ≤ K`. -/
  card_le : ∀ (t : Fin T) (ω : Ω), (S t ω).card ≤ K
  /-- Inventory sufficiency `C_{t,j} ≥ A_{ij}` for every offered item `i ∈ S_t`. -/
  inv_sufficient : ∀ (t : Fin T) (ω : Ω) (i : Fin N) (j : Fin M),
    i ∈ S t ω → model.A i j ≤ remainingInv model C₀ choice t.castSucc ω j
  /-- Customer purchases only from the offered assortment `S_t`. -/
  choice_mem : ∀ (t : Fin T) (ω : Ω) (i : Fin N), choice t ω = some i → i ∈ S t ω
  /-- Conditional MNL purchase law `Pr[i_t = i ∧ S_t = s] = Pr[S_t = s] · Pr[i_t = i | s]`. -/
  mnl_law : ∀ (t : Fin T) (s : Finset (Fin N)) (i : Fin N),
    P.real {ω | S t ω = s ∧ choice t ω = some i} =
      P.real {ω | S t ω = s} * mnlChoiceProb model s i

lemma IsAdmissiblePolicy.remainingInv_nonneg {K : ℕ} {C₀ : Fin M → ℝ} (hC₀ : ∀ j, 0 ≤ C₀ j)
    {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Fin T → Ω → Finset (Fin N)} {choice : Fin T → Ω → Option (Fin N)}
    (hπ : IsAdmissiblePolicy model K C₀ P S choice) (t : Fin (T + 1)) (ω : Ω) (j : Fin M) :
    0 ≤ remainingInv model C₀ choice t ω j := by
  induction t using Fin.induction with
  | zero => simpa using hC₀ j
  | succ t ih =>
    rw [remainingInv_succ]
    cases hc : choice t ω with
    | none => simp [ih]
    | some i =>
      have hi : i ∈ S t ω := hπ.choice_mem t ω i hc
      have hle := hπ.inv_sufficient t ω i j hi
      simpa [choiceResourceUse_some] using sub_nonneg.mpr hle

lemma IsAdmissiblePolicy.sum_choiceResourceUse_le {K : ℕ} {C₀ : Fin M → ℝ}
    (hC₀ : ∀ j, 0 ≤ C₀ j) {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Fin T → Ω → Finset (Fin N)} {choice : Fin T → Ω → Option (Fin N)}
    (hπ : IsAdmissiblePolicy model K C₀ P S choice) (ω : Ω) (j : Fin M) :
    ∑ t : Fin T, choiceResourceUse model (choice t ω) j ≤ C₀ j := by
  have h := hπ.remainingInv_nonneg model hC₀ (Fin.last T) ω j
  rw [remainingInv_last] at h
  linarith

end AdmissiblePolicy

end

end Papers.arxiv_2407_05564
