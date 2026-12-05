module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew L. Daggitt, Wen Kokke, Robert
   Atkey, "Compiling High-Level Neural Network Specifications into VNN-LIB Queries",
   arXiv:2402.01353, https://arxiv.org/abs/2402.01353. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01353.Syntax
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.Finsupp.SMul
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Query Language, Sparse Linear Expressions, Boolean Trees, and VNN-LIB Semantics

This module formalizes both the generic neural network solver query language of Section 2.1
(Figure 1, `main.tex:560-593`) and the compiler's internal query representation of Section 3.8
(`main.tex:998-1030`) of `arXiv:2402.01353`.

## Main definitions

* `LinearExpr`: sparse linear expression `∑ cᵢ vᵢ + const` (`main.tex:1003`).
* `RealEquality`, `RealInequality`, `VectorEquality`, `Assertion`: assertions
  (`main.tex:1007-1010`).
* `MaybeTrivial`, `Tree`, `Query`, `QuerySet`, `Property`: query boolean structure
  (`main.tex:1014-1024`).
* `andTrivial`, `orTrivial`, `negTrivial`, `filterTrivial`, `flattenTrivial`, `cartesianProduct`.
* `Tree.toDNF`: disjunctive normal form conversion (Section 2.1, `main.tex:590-592`).
* `VnnVar`, `VnnRel`, `VnnAssertion`, `VnnQuery`, `NetworkBlockLayout`: Figure 1 VNN-LIB queries
  with flat `Xᵢ`/`Yⱼ` indexing across `l` neural networks (`main.tex:562-584`).

## Main results

* `LinearExpr.evalReal_split_var`, `LinearExpr.evalVec_split_var`: isolating a variable from a
  sparse linear expression for Gaussian substitution and Fourier–Motzkin elimination.
* `andTrivial_eval_iff`, `orTrivial_eval_iff`, `cartesianProduct_eval_iff`,
  `flattenTrivial_eval_iff`, `filterTrivial_eval_iff`: soundness of query combinators.
* `Tree.eval_iff_toDNF`: exact semantic equivalence of DNF conversion.
-/

public section

namespace Papers.arxiv_2402_01353

/-- Sparse linear expression `∑_{v} c_v · v + const` generic over variable and constant types
(`data LinearExpr var const = LinearExpr (Map var Real) const`, Section 3.8, `main.tex:1003`). -/
@[ext] structure LinearExpr (Var : Type*) (Const : Type*) where
  /-- Sparse map from variables to nonzero real coefficients. -/
  coeffs : Var →₀ ℝ
  /-- Constant offset term. -/
  const : Const

/-- Constant linear expression with zero variable coefficients. -/
def LinearExpr.constExpr {Var Const : Type*} (c : Const) : LinearExpr Var Const :=
  ⟨0, c⟩

/-- Single-variable linear expression `c · v` with zero constant term. -/
noncomputable def LinearExpr.singleVar {Var Const : Type*} [Zero Const]
    (v : Var) (c : ℝ) : LinearExpr Var Const :=
  ⟨Finsupp.single v c, 0⟩

/-- Addition of linear expressions. -/
noncomputable def LinearExpr.add {Var Const : Type*} [Add Const]
    (e₁ e₂ : LinearExpr Var Const) : LinearExpr Var Const :=
  ⟨e₁.coeffs + e₂.coeffs, e₁.const + e₂.const⟩

/-- Subtraction of linear expressions. -/
noncomputable def LinearExpr.sub {Var Const : Type*} [Sub Const]
    (e₁ e₂ : LinearExpr Var Const) : LinearExpr Var Const :=
  ⟨e₁.coeffs - e₂.coeffs, e₁.const - e₂.const⟩

/-- Real scalar multiplication of a linear expression. -/
noncomputable def LinearExpr.smul {Var Const : Type*} [SMul ℝ Const]
    (a : ℝ) (e : LinearExpr Var Const) : LinearExpr Var Const :=
  ⟨a • e.coeffs, a • e.const⟩

/-- Coefficient of variable `v` in a linear expression. -/
def LinearExpr.coeff {Var Const : Type*} (e : LinearExpr Var Const) (v : Var) : ℝ :=
  e.coeffs v

/-- Whether variable `v` occurs with a nonzero coefficient in `e`. -/
def LinearExpr.references {Var Const : Type*} (v : Var) (e : LinearExpr Var Const) : Prop :=
  e.coeffs v ≠ 0

/-- Erase variable `v` from the coefficients of `e`, keeping the remaining terms and constant. -/
noncomputable def LinearExpr.eraseVar {Var Const : Type*} (v : Var)
    (e : LinearExpr Var Const) : LinearExpr Var Const :=
  ⟨e.coeffs.erase v, e.const⟩

/-- Evaluate a real-valued linear expression under variable assignment `ρ`. -/
noncomputable def LinearExpr.evalReal {Var : Type*} (ρ : Var → ℝ) (e : LinearExpr Var ℝ) : ℝ :=
  e.coeffs.sum (fun v c => c * ρ v) + e.const

/-- Evaluate coordinate `i` of a vector-valued linear expression under vector assignment `ρ`. -/
noncomputable def LinearExpr.evalVec {Var : Type*} {n : ℕ} (ρ : Var → Fin n → ℝ)
    (e : LinearExpr Var (Fin n → ℝ)) (i : Fin n) : ℝ :=
  e.coeffs.sum (fun v c => c * ρ v i) + e.const i

/-- Project coordinate `i` of a vector linear expression using element variable map `elemAt`. -/
noncomputable def LinearExpr.projectCoord {n : ℕ} (elemAt : VectorVar → Fin n → RealVar)
    (e : LinearExpr VectorVar (Fin n → ℝ)) (i : Fin n) : LinearExpr RealVar ℝ :=
  ⟨e.coeffs.sum (fun w c => Finsupp.single (elemAt w i) c), e.const i⟩

/-- Expanding `LinearExpr.evalReal` into its finite weighted sum plus constant. -/
theorem LinearExpr.evalReal_eq_sum {Var : Type*} (ρ : Var → ℝ) (e : LinearExpr Var ℝ) :
    e.evalReal ρ = e.coeffs.sum (fun v c => c * ρ v) + e.const := by rfl

/-- Expanding `LinearExpr.evalVec` into its finite weighted sum plus constant coordinate. -/
theorem LinearExpr.evalVec_eq_sum {Var : Type*} {n : ℕ} (ρ : Var → Fin n → ℝ)
    (e : LinearExpr Var (Fin n → ℝ)) (i : Fin n) :
    e.evalVec ρ i = e.coeffs.sum (fun v c => c * ρ v i) + e.const i := by rfl

/-- Coefficient of a constant linear expression is zero everywhere. -/
@[simp] theorem LinearExpr.coeff_constExpr {Var Const : Type*} (c : Const) (v : Var) :
    (LinearExpr.constExpr c).coeff v = 0 := by
  simp [LinearExpr.constExpr, LinearExpr.coeff]

/-- Coefficient of a single-variable linear expression. -/
@[simp] theorem LinearExpr.coeff_singleVar {Var Const : Type*} [DecidableEq Var] [Zero Const]
    (v w : Var) (c : ℝ) :
    (LinearExpr.singleVar (Const := Const) v c).coeff w = if v = w then c else 0 := by
  simp [LinearExpr.singleVar, LinearExpr.coeff, Finsupp.single_apply]

/-- Coefficient of a sum of linear expressions. -/
@[simp] theorem LinearExpr.coeff_add {Var Const : Type*} [Add Const]
    (e₁ e₂ : LinearExpr Var Const) (v : Var) :
    (e₁.add e₂).coeff v = e₁.coeff v + e₂.coeff v := by
  simp [LinearExpr.add, LinearExpr.coeff]

/-- Coefficient of a difference of linear expressions. -/
@[simp] theorem LinearExpr.coeff_sub {Var Const : Type*} [Sub Const]
    (e₁ e₂ : LinearExpr Var Const) (v : Var) :
    (e₁.sub e₂).coeff v = e₁.coeff v - e₂.coeff v := by
  simp [LinearExpr.sub, LinearExpr.coeff]

/-- Coefficient of a scaled linear expression. -/
@[simp] theorem LinearExpr.coeff_smul {Var Const : Type*} [SMul ℝ Const]
    (a : ℝ) (e : LinearExpr Var Const) (v : Var) :
    (e.smul a).coeff v = a * e.coeff v := by
  simp [LinearExpr.smul, LinearExpr.coeff, smul_eq_mul]

/-- Erasing variable `v` sets its coefficient to zero. -/
@[simp] theorem LinearExpr.coeff_eraseVar_self {Var Const : Type*} (v : Var)
    (e : LinearExpr Var Const) : (e.eraseVar v).coeff v = 0 := by
  simp [LinearExpr.eraseVar, LinearExpr.coeff]

/-- Erasing variable `v` removes it from `references`. -/
@[simp] theorem LinearExpr.not_references_eraseVar {Var Const : Type*} (v : Var)
    (e : LinearExpr Var Const) : ¬ (e.eraseVar v).references v := by
  simp [LinearExpr.references, LinearExpr.eraseVar]

/-- Erasing variable `v` leaves coefficients of other variables unchanged. -/
theorem LinearExpr.coeff_eraseVar_ne {Var Const : Type*} {v w : Var} (h : w ≠ v)
    (e : LinearExpr Var Const) : (e.eraseVar v).coeff w = e.coeff w := by
  simp [LinearExpr.eraseVar, LinearExpr.coeff, Finsupp.erase_ne h]

/-- Evaluation of a constant scalar linear expression. -/
@[simp] theorem LinearExpr.evalReal_constExpr {Var : Type*} (ρ : Var → ℝ) (c : ℝ) :
    (LinearExpr.constExpr c).evalReal ρ = c := by
  simp [LinearExpr.evalReal, LinearExpr.constExpr]

/-- Evaluation of a single-variable scalar linear expression. -/
@[simp] theorem LinearExpr.evalReal_singleVar {Var : Type*} (ρ : Var → ℝ) (v : Var) (c : ℝ) :
    (LinearExpr.singleVar v c).evalReal ρ = c * ρ v := by
  simp [LinearExpr.evalReal, LinearExpr.singleVar]

/-- Evaluation of a sum of scalar linear expressions. -/
@[simp] theorem LinearExpr.evalReal_add {Var : Type*} (ρ : Var → ℝ)
    (e₁ e₂ : LinearExpr Var ℝ) :
    (e₁.add e₂).evalReal ρ = e₁.evalReal ρ + e₂.evalReal ρ := by
  simp only [LinearExpr.evalReal, LinearExpr.add]
  rw [Finsupp.sum_add_index' (fun _ => by ring) (fun _ _ _ => by ring)]
  ring

/-- Evaluation of a difference of scalar linear expressions. -/
@[simp] theorem LinearExpr.evalReal_sub {Var : Type*} (ρ : Var → ℝ)
    (e₁ e₂ : LinearExpr Var ℝ) :
    (e₁.sub e₂).evalReal ρ = e₁.evalReal ρ - e₂.evalReal ρ := by
  simp only [LinearExpr.evalReal, LinearExpr.sub]
  rw [Finsupp.sum_sub_index (fun _ _ _ => by ring)]
  ring

/-- Evaluation of a scaled scalar linear expression. -/
@[simp] theorem LinearExpr.evalReal_smul {Var : Type*} (ρ : Var → ℝ)
    (a : ℝ) (e : LinearExpr Var ℝ) :
    (e.smul a).evalReal ρ = a * e.evalReal ρ := by
  simp only [LinearExpr.evalReal, LinearExpr.smul, smul_eq_mul, Finsupp.sum]
  rw [Finset.sum_subset (Finsupp.support_smul (b := a) (g := e.coeffs))]
  · simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    ring
  · intro x _ hx
    simp [Finsupp.notMem_support_iff.1 hx]

/-- Splitting out variable `v` from `evalReal`:
`evalReal ρ e = e.coeff v * ρ v + (e.eraseVar v).evalReal ρ`. -/
theorem LinearExpr.evalReal_split_var {Var : Type*} (ρ : Var → ℝ) (v : Var)
    (e : LinearExpr Var ℝ) :
    e.evalReal ρ = e.coeff v * ρ v + (e.eraseVar v).evalReal ρ := by
  classical
  have hEq : e = (LinearExpr.singleVar v (e.coeff v)).add (e.eraseVar v) := by
    ext w
    · simp only [LinearExpr.add, LinearExpr.singleVar, LinearExpr.eraseVar, LinearExpr.coeff,
        Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finsupp.erase_apply]
      by_cases hw : w = v
      · subst hw; simp
      · have hne : v ≠ w := Ne.symm hw
        simp [hw, hne]
    · simp [LinearExpr.add, LinearExpr.singleVar, LinearExpr.eraseVar]
  conv_lhs => rw [hEq]
  rw [LinearExpr.evalReal_add, LinearExpr.evalReal_singleVar]

/-- Evaluating a real linear expression depends only on variables with nonzero coefficient. -/
theorem LinearExpr.evalReal_congr {Var : Type*} {ρ₁ ρ₂ : Var → ℝ} {e : LinearExpr Var ℝ}
    (h : ∀ v, e.references v → ρ₁ v = ρ₂ v) :
    e.evalReal ρ₁ = e.evalReal ρ₂ := by
  simp only [LinearExpr.evalReal, Finsupp.sum]
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [h v (Finsupp.mem_support_iff.1 hv)]

/-- Updating a variable not referenced by `e` does not change `evalReal`. -/
theorem LinearExpr.evalReal_update_of_not_references {Var : Type*} [DecidableEq Var]
    {ρ : Var → ℝ} {e : LinearExpr Var ℝ} {v : Var} (h : ¬ e.references v) (x : ℝ) :
    e.evalReal (Function.update ρ v x) = e.evalReal ρ := by
  refine LinearExpr.evalReal_congr fun w hw => ?_
  have hne : w ≠ v := fun heq => h (heq ▸ hw)
  simp [Function.update, hne]

/-- Coordinatewise evaluation of a constant vector linear expression. -/
@[simp] theorem LinearExpr.evalVec_constExpr {Var : Type*} {n : ℕ}
    (ρ : Var → Fin n → ℝ) (c : Fin n → ℝ) (i : Fin n) :
    (LinearExpr.constExpr c).evalVec ρ i = c i := by
  simp [LinearExpr.evalVec, LinearExpr.constExpr]

/-- Coordinatewise evaluation of a single-variable vector linear expression. -/
@[simp] theorem LinearExpr.evalVec_singleVar {Var : Type*} {n : ℕ}
    (ρ : Var → Fin n → ℝ) (v : Var) (c : ℝ) (i : Fin n) :
    (LinearExpr.singleVar (Const := Fin n → ℝ) v c).evalVec ρ i = c * ρ v i := by
  simp [LinearExpr.evalVec, LinearExpr.singleVar]

/-- Coordinatewise evaluation of a sum of vector linear expressions. -/
@[simp] theorem LinearExpr.evalVec_add {Var : Type*} {n : ℕ} (ρ : Var → Fin n → ℝ)
    (e₁ e₂ : LinearExpr Var (Fin n → ℝ)) (i : Fin n) :
    (e₁.add e₂).evalVec ρ i = e₁.evalVec ρ i + e₂.evalVec ρ i := by
  simp only [LinearExpr.evalVec, LinearExpr.add, Pi.add_apply]
  rw [Finsupp.sum_add_index' (fun _ => by ring) (fun _ _ _ => by ring)]
  ring

/-- Coordinatewise evaluation of a difference of vector linear expressions. -/
@[simp] theorem LinearExpr.evalVec_sub {Var : Type*} {n : ℕ} (ρ : Var → Fin n → ℝ)
    (e₁ e₂ : LinearExpr Var (Fin n → ℝ)) (i : Fin n) :
    (e₁.sub e₂).evalVec ρ i = e₁.evalVec ρ i - e₂.evalVec ρ i := by
  simp only [LinearExpr.evalVec, LinearExpr.sub, Pi.sub_apply]
  rw [Finsupp.sum_sub_index (fun _ _ _ => by ring)]
  ring

/-- Coordinatewise evaluation of a scaled vector linear expression. -/
@[simp] theorem LinearExpr.evalVec_smul {Var : Type*} {n : ℕ} (ρ : Var → Fin n → ℝ)
    (a : ℝ) (e : LinearExpr Var (Fin n → ℝ)) (i : Fin n) :
    (e.smul a).evalVec ρ i = a * e.evalVec ρ i := by
  simp only [LinearExpr.evalVec, LinearExpr.smul, Pi.smul_apply, smul_eq_mul, Finsupp.sum]
  rw [Finset.sum_subset (Finsupp.support_smul (b := a) (g := e.coeffs))]
  · simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    ring
  · intro x _ hx
    simp [Finsupp.notMem_support_iff.1 hx]

/-- Splitting out vector variable `v` from `evalVec`. -/
theorem LinearExpr.evalVec_split_var {Var : Type*} {n : ℕ} (ρ : Var → Fin n → ℝ)
    (v : Var) (e : LinearExpr Var (Fin n → ℝ)) (i : Fin n) :
    e.evalVec ρ i = e.coeff v * ρ v i + (e.eraseVar v).evalVec ρ i := by
  classical
  have hEq : e = (LinearExpr.singleVar v (e.coeff v)).add (e.eraseVar v) := by
    ext w
    · simp only [LinearExpr.add, LinearExpr.singleVar, LinearExpr.eraseVar, LinearExpr.coeff,
        Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finsupp.erase_apply]
      by_cases hw : w = v
      · subst hw; simp
      · have hne : v ≠ w := Ne.symm hw
        simp [hw, hne]
    · simp [LinearExpr.add, LinearExpr.singleVar, LinearExpr.eraseVar]
  conv_lhs => rw [hEq]
  rw [LinearExpr.evalVec_add, LinearExpr.evalVec_singleVar]

/-- Updating an unreferenced vector variable does not change `evalVec`. -/
theorem LinearExpr.evalVec_update_of_not_references {Var : Type*} [DecidableEq Var] {n : ℕ}
    {ρ : Var → Fin n → ℝ} {e : LinearExpr Var (Fin n → ℝ)} {v : Var}
    (h : ¬ e.references v) (x : Fin n → ℝ) (i : Fin n) :
    e.evalVec (Function.update ρ v x) i = e.evalVec ρ i := by
  simp only [LinearExpr.evalVec, Finsupp.sum]
  congr 1
  refine Finset.sum_congr rfl fun w hw => ?_
  have hne : w ≠ v := fun heq => h (heq ▸ Finsupp.mem_support_iff.1 hw)
  simp [Function.update, hne]

/-- Characterization of `LinearExpr.references` in terms of `LinearExpr.coeff`. -/
theorem LinearExpr.references_iff {Var Const : Type*} (v : Var) (e : LinearExpr Var Const) :
    e.references v ↔ e.coeff v ≠ 0 := by rfl

/-- Coefficient of a vector variable's own element variable in `projectCoord`. -/
theorem LinearExpr.projectCoord_coeff_self {n : ℕ} {v : VectorVar}
    {e : LinearExpr VectorVar (Fin n → ℝ)}
    {elemAt : VectorVar → Fin n → RealVar}
    (hdisj : ∀ w, e.references w → w ≠ v → ∀ i j, elemAt w i ≠ elemAt v j)
    (i : Fin n) :
    (e.projectCoord elemAt i).coeff (elemAt v i) = e.coeff v := by
  classical
  simp only [LinearExpr.projectCoord, LinearExpr.coeff, Finsupp.sum]
  have hsum : ∀ (s : Finset VectorVar) (f : VectorVar → RealVar →₀ ℝ) (a : RealVar),
      (∑ x ∈ s, f x) a = ∑ x ∈ s, f x a := by
    intro s f a
    refine Finset.induction_on s (by simp) (fun x s hx ih => ?_)
    simp [Finset.sum_insert hx, Finsupp.add_apply, ih]
  rw [hsum]
  by_cases hv : v ∈ e.coeffs.support
  · rw [Finset.sum_eq_single v]
    · simp
    · intro w hw hne
      have hne' : elemAt w i ≠ elemAt v i := hdisj w (Finsupp.mem_support_iff.1 hw) hne i i
      simp [hne']
    · intro h; exact False.elim (h hv)
  · have hzero : e.coeffs v = 0 := Finsupp.notMem_support_iff.1 hv
    rw [hzero]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hne : w ≠ v := fun heq => hv (heq ▸ hw)
    have hne' : elemAt w i ≠ elemAt v i := hdisj w (Finsupp.mem_support_iff.1 hw) hne i i
    simp [hne']

/-- Coordinate projection of a vector linear expression preserves evaluation whenever each vector
variable matches its element real variables. -/
theorem LinearExpr.evalReal_projectCoord {n : ℕ} (elemAt : VectorVar → Fin n → RealVar)
    (ρReal : RealVar → ℝ) (ρVec : VectorVar → Fin n → ℝ)
    (e : LinearExpr VectorVar (Fin n → ℝ)) (i : Fin n)
    (hcoh : ∀ w, e.references w → ρVec w i = ρReal (elemAt w i)) :
    (e.projectCoord elemAt i).evalReal ρReal = e.evalVec ρVec i := by
  classical
  simp only [LinearExpr.projectCoord, LinearExpr.evalReal, LinearExpr.evalVec]
  congr 1
  rw [Finsupp.sum_sum_index (fun _ => by ring) (fun _ _ _ => by ring)]
  refine Finset.sum_congr rfl fun w hw => ?_
  dsimp only
  rw [Finsupp.sum_single_index (by ring), hcoh w (Finsupp.mem_support_iff.1 hw)]

/-- Any scalar variable referenced in `e.projectCoord elemAt i` comes from a vector variable
referenced in `e`. -/
theorem LinearExpr.projectCoord_references_imp {n : ℕ} {elemAt : VectorVar → Fin n → RealVar}
    {e : LinearExpr VectorVar (Fin n → ℝ)} {i : Fin n} {r : RealVar}
    (hr : (e.projectCoord elemAt i).references r) :
    ∃ w, e.references w ∧ elemAt w i = r := by
  classical
  simp only [LinearExpr.references, LinearExpr.projectCoord, Finsupp.sum] at hr
  have hsum : ∀ (s : Finset VectorVar) (f : VectorVar → RealVar →₀ ℝ) (a : RealVar),
      (∑ x ∈ s, f x) a = ∑ x ∈ s, f x a := by
    intro s f a
    refine Finset.induction_on s (by simp) (fun x s hx ih => ?_)
    simp [Finset.sum_insert hx, Finsupp.add_apply, ih]
  rw [hsum] at hr
  obtain ⟨w, hw, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
  simp only [Finsupp.single_apply, ne_eq, ite_eq_right_iff, not_forall] at hne
  exact ⟨w, Finsupp.mem_support_iff.1 hw, hne.1⟩

/-- A scalar `LinearExpr` with zero coefficients evaluates to its constant term. -/
theorem LinearExpr.evalReal_of_coeffs_zero {Var : Type*} {ρ : Var → ℝ}
    {e : LinearExpr Var ℝ} (h : e.coeffs = 0) : e.evalReal ρ = e.const := by
  simp [LinearExpr.evalReal, h]

/-- A vector `LinearExpr` with zero coefficients evaluates coordinatewise to its constant vector. -/
theorem LinearExpr.evalVec_of_coeffs_zero {Var : Type*} {n : ℕ} {ρ : Var → Fin n → ℝ}
    {e : LinearExpr Var (Fin n → ℝ)} (h : e.coeffs = 0) (i : Fin n) :
    e.evalVec ρ i = e.const i := by
  simp [LinearExpr.evalVec, h]

/-- Evaluating a vector linear expression depends only on variables with nonzero coefficient. -/
theorem LinearExpr.evalVec_congr {Var : Type*} {n : ℕ} {ρ₁ ρ₂ : Var → Fin n → ℝ}
    {e : LinearExpr Var (Fin n → ℝ)} (h : ∀ v, e.references v → ρ₁ v = ρ₂ v) (i : Fin n) :
    e.evalVec ρ₁ i = e.evalVec ρ₂ i := by
  simp only [LinearExpr.evalVec, Finsupp.sum]
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [h v (Finsupp.mem_support_iff.1 hv)]

/-- A constant linear expression references no variable. -/
@[simp] theorem LinearExpr.not_references_constExpr {Var Const : Type*} (c : Const) (v : Var) :
    ¬ (LinearExpr.constExpr c).references v := by
  simp [LinearExpr.references, LinearExpr.constExpr]

/-! ### Assertions, Boolean Trees, Queries, QuerySets, and Properties (Section 3.8) -/

/-- Scalar linear equality `e = 0` (`data RealEquality`, `main.tex:1007`). -/
@[ext] structure RealEquality where
  /-- Linear expression constrained to equal `0`. -/
  expr : LinearExpr RealVar ℝ

/-- Scalar linear inequality `e op 0` (`data RealInequality`, `main.tex:1008`). -/
@[ext] structure RealInequality where
  /-- Strict or non-strict comparison operator. -/
  op : OrderOp
  /-- Linear expression compared against `0`. -/
  expr : LinearExpr RealVar ℝ

/-- Vector linear equality `e = 0 ∈ ℝ^dim` (`data VectorEquality`, `main.tex:1009`). -/
@[ext] structure VectorEquality where
  /-- Vector dimension `n`. -/
  dim : ℕ
  /-- Vector linear expression constrained to equal the zero vector. -/
  expr : LinearExpr VectorVar (Fin dim → ℝ)

/-- Atomic assertion in a solver query (`data Assertion = RE | RI | VE`, `main.tex:1010`). -/
inductive Assertion where
  /-- Real linear equality. -/
  | re (eq : RealEquality) : Assertion
  /-- Real linear inequality. -/
  | ri (ineq : RealInequality) : Assertion
  /-- Vector linear equality. -/
  | ve (veq : VectorEquality) : Assertion

/-- Semantics of a `RealEquality`: `evalReal ρ eq.expr = 0`. -/
def RealEquality.eval (ρReal : RealVar → ℝ) (eq : RealEquality) : Prop :=
  eq.expr.evalReal ρReal = 0

/-- Semantics of a `RealInequality`: `ineq.op.eval (evalReal ρ ineq.expr) 0`. -/
def RealInequality.eval (ρReal : RealVar → ℝ) (ineq : RealInequality) : Prop :=
  ineq.op.eval (ineq.expr.evalReal ρReal) 0

/-- Semantics of a `VectorEquality`: every coordinate equals `0`. -/
def VectorEquality.eval (ρVec : VectorVar → (n : ℕ) → Fin n → ℝ) (veq : VectorEquality) : Prop :=
  ∀ i : Fin veq.dim, veq.expr.evalVec (fun v => ρVec v veq.dim) i = 0

/-- Semantics of an `Assertion` under real and vector variable valuations. -/
def Assertion.eval (ρReal : RealVar → ℝ) (ρVec : VectorVar → (n : ℕ) → Fin n → ℝ) :
    Assertion → Prop
  | .re eq => eq.eval ρReal
  | .ri ineq => ineq.eval ρReal
  | .ve veq => veq.eval ρVec

/-- Whether scalar variable `v` is referenced in an `Assertion`. -/
def Assertion.referencesReal (v : RealVar) : Assertion → Prop
  | .re eq => eq.expr.references v
  | .ri ineq => ineq.expr.references v
  | .ve _ => False

/-- Whether vector variable `v` is referenced in an `Assertion`. -/
def Assertion.referencesVec (v : VectorVar) : Assertion → Prop
  | .re _ => False
  | .ri _ => False
  | .ve veq => veq.expr.references v

/-- Evaluating a real equality assertion reduces to `RealEquality.eval`. -/
@[simp] theorem Assertion.eval_re (ρR : RealVar → ℝ) (ρV : VectorVar → (n : ℕ) → Fin n → ℝ)
    (eq : RealEquality) : (Assertion.re eq).eval ρR ρV ↔ eq.eval ρR := by rfl

/-- Evaluating a real inequality assertion reduces to `RealInequality.eval`. -/
@[simp] theorem Assertion.eval_ri (ρR : RealVar → ℝ) (ρV : VectorVar → (n : ℕ) → Fin n → ℝ)
    (ineq : RealInequality) : (Assertion.ri ineq).eval ρR ρV ↔ ineq.eval ρR := by rfl

/-- Evaluating a vector equality assertion reduces to `VectorEquality.eval`. -/
@[simp] theorem Assertion.eval_ve (ρR : RealVar → ℝ) (ρV : VectorVar → (n : ℕ) → Fin n → ℝ)
    (veq : VectorEquality) : (Assertion.ve veq).eval ρR ρV ↔ veq.eval ρV := by rfl

/-- Evaluation characterization for `RealEquality`. -/
theorem RealEquality.eval_iff (ρR : RealVar → ℝ) (eq : RealEquality) :
    eq.eval ρR ↔ eq.expr.evalReal ρR = 0 := by rfl

/-- Evaluation characterization for `RealInequality`. -/
theorem RealInequality.eval_iff (ρR : RealVar → ℝ) (ineq : RealInequality) :
    ineq.eval ρR ↔ ineq.op.eval (ineq.expr.evalReal ρR) 0 := by rfl

/-- Evaluation characterization for `VectorEquality`. -/
theorem VectorEquality.eval_iff (ρV : VectorVar → (n : ℕ) → Fin n → ℝ) (veq : VectorEquality) :
    veq.eval ρV ↔ ∀ i : Fin veq.dim, veq.expr.evalVec (fun v => ρV v veq.dim) i = 0 := by rfl

/-- Scalar variable reference check on a real equality assertion. -/
@[simp] theorem Assertion.referencesReal_re (v : RealVar) (eq : RealEquality) :
    (Assertion.re eq).referencesReal v ↔ eq.expr.references v := by rfl

/-- Scalar variable reference check on a real inequality assertion. -/
@[simp] theorem Assertion.referencesReal_ri (v : RealVar) (ineq : RealInequality) :
    (Assertion.referencesReal v (.ri ineq)) ↔ ineq.expr.references v := by rfl

/-- Vector equality assertions reference no scalar variables directly. -/
@[simp] theorem Assertion.referencesReal_ve (v : RealVar) (veq : VectorEquality) :
    ¬ (Assertion.ve veq).referencesReal v := by exact id

/-- Real equality assertions reference no vector variables directly. -/
@[simp] theorem Assertion.referencesVec_re (v : VectorVar) (eq : RealEquality) :
    ¬ (Assertion.re eq).referencesVec v := by exact id

/-- Real inequality assertions reference no vector variables directly. -/
@[simp] theorem Assertion.referencesVec_ri (v : VectorVar) (ineq : RealInequality) :
    ¬ (Assertion.ri ineq).referencesVec v := by exact id

/-- Vector variable reference check on a vector equality assertion. -/
@[simp] theorem Assertion.referencesVec_ve (v : VectorVar) (veq : VectorEquality) :
    (Assertion.ve veq).referencesVec v ↔ veq.expr.references v := by rfl

/-- Updating an unreferenced real variable preserves `Assertion.eval`. -/
theorem Assertion.eval_updateReal_of_not_references {ρR : RealVar → ℝ}
    {ρV : VectorVar → (n : ℕ) → Fin n → ℝ} {a : Assertion} {v : RealVar}
    (h : ¬ a.referencesReal v) (x : ℝ) :
    a.eval (Function.update ρR v x) ρV ↔ a.eval ρR ρV := by
  cases a with
  | re eq =>
    simp only [Assertion.eval, RealEquality.eval,
      LinearExpr.evalReal_update_of_not_references h x]
  | ri ineq =>
    simp only [Assertion.eval, RealInequality.eval,
      LinearExpr.evalReal_update_of_not_references h x]
  | ve _ => rfl

/-- Updating an unreferenced vector variable preserves `Assertion.eval`. -/
theorem Assertion.eval_updateVec_of_not_references {ρR : RealVar → ℝ}
    {ρV : VectorVar → (n : ℕ) → Fin n → ℝ} {a : Assertion} {v : VectorVar}
    (h : ¬ a.referencesVec v) (f : (n : ℕ) → Fin n → ℝ) :
    a.eval ρR (Function.update ρV v f) ↔ a.eval ρR ρV := by
  cases a with
  | re _ => rfl
  | ri _ => rfl
  | ve veq =>
    simp only [Assertion.eval, VectorEquality.eval]
    refine forall_congr' fun i => ?_
    have hfun : (fun w => Function.update ρV v f w veq.dim) =
        Function.update (fun w => ρV w veq.dim) v (f veq.dim) := by
      funext w
      by_cases hw : w = v <;> simp [Function.update, hw]
    rw [hfun, LinearExpr.evalVec_update_of_not_references h]

/-- Wrapper for possibly trivial boolean formulas (`data MaybeTrivial a`, `main.tex:1016`). -/
inductive MaybeTrivial (α : Type*) where
  /-- Formula simplified to constant `true` or `false`. -/
  | trivial (b : Bool) : MaybeTrivial α
  /-- Non-trivial formula payload. -/
  | nonTrivial (val : α) : MaybeTrivial α
  deriving DecidableEq, Repr

/-- Conjunction/disjunction tree over leaves of type `α` (`data Tree a`, `main.tex:1017`). -/
inductive Tree (α : Type*) where
  /-- Leaf assertion. -/
  | atom (val : α) : Tree α
  /-- Conjunction of subtrees. -/
  | conj (l r : Tree α) : Tree α
  /-- Disjunction of subtrees. -/
  | disj (l r : Tree α) : Tree α
  deriving DecidableEq, Repr

/-- A single solver query is a boolean tree of assertions (`type Query = Tree Assertion`). -/
abbrev Query := Tree Assertion

/-- A `QuerySet` is a disjunction of queries
(`type QuerySet = Disjuncts Query`, `main.tex:1022`). -/
abbrev QuerySet := List Query

/-- A compiled top-level property (`type Property = MaybeTrivial (Tree (Bool, QuerySet))`,
`main.tex:1023`), where the `Bool` flag records negation from a top-level universal quantifier. -/
abbrev Property := MaybeTrivial (Tree (Bool × QuerySet))

/-- Evaluate a `Tree α` given leaf semantics `evalAtom : α → Prop`. -/
def Tree.eval {α : Type*} (evalAtom : α → Prop) : Tree α → Prop
  | .atom a => evalAtom a
  | .conj l r => l.eval evalAtom ∧ r.eval evalAtom
  | .disj l r => l.eval evalAtom ∨ r.eval evalAtom

/-- Evaluating a leaf tree reduces to evaluating its atom. -/
@[simp] theorem Tree.eval_atom {α : Type*} (evalAtom : α → Prop) (a : α) :
    (Tree.atom a).eval evalAtom ↔ evalAtom a := by rfl

/-- Evaluating a conjunctive tree reduces to the conjunction of its subtrees. -/
@[simp] theorem Tree.eval_conj {α : Type*} (evalAtom : α → Prop) (l r : Tree α) :
    (Tree.conj l r).eval evalAtom ↔ l.eval evalAtom ∧ r.eval evalAtom := by rfl

/-- Evaluating a disjunctive tree reduces to the disjunction of its subtrees. -/
@[simp] theorem Tree.eval_disj {α : Type*} (evalAtom : α → Prop) (l r : Tree α) :
    (Tree.disj l r).eval evalAtom ↔ l.eval evalAtom ∨ r.eval evalAtom := by rfl

/-- Evaluate a `MaybeTrivial α` given payload semantics `evalVal : α → Prop`. -/
def MaybeTrivial.eval {α : Type*} (evalVal : α → Prop) : MaybeTrivial α → Prop
  | .trivial b => b = true
  | .nonTrivial x => evalVal x

/-- Evaluating a trivial `MaybeTrivial` yields `b = true`. -/
@[simp] theorem MaybeTrivial.eval_trivial {α : Type*} (evalVal : α → Prop) (b : Bool) :
    (MaybeTrivial.trivial b).eval evalVal ↔ b = true := by rfl

/-- Evaluating a non-trivial `MaybeTrivial` evaluates its payload. -/
@[simp] theorem MaybeTrivial.eval_nonTrivial {α : Type*} (evalVal : α → Prop) (x : α) :
    (MaybeTrivial.nonTrivial x).eval evalVal ↔ evalVal x := by rfl

/-- Map a function over a `MaybeTrivial` payload. -/
def MaybeTrivial.map {α β : Type*} (f : α → β) : MaybeTrivial α → MaybeTrivial β
  | .trivial b => .trivial b
  | .nonTrivial x => .nonTrivial (f x)

/-- Mapping over a trivial `MaybeTrivial` leaves it unchanged. -/
@[simp] theorem MaybeTrivial.map_trivial {α β : Type*} (f : α → β) (b : Bool) :
    (MaybeTrivial.trivial b).map f = .trivial b := by rfl

/-- Mapping over a non-trivial `MaybeTrivial` applies `f` to its payload. -/
@[simp] theorem MaybeTrivial.map_nonTrivial {α β : Type*} (f : α → β) (x : α) :
    (MaybeTrivial.nonTrivial x).map f = .nonTrivial (f x) := by rfl

/-- Semantics of a `Query` under `(ρReal, ρVec)`. -/
def Query.eval (ρR : RealVar → ℝ) (ρV : VectorVar → (n : ℕ) → Fin n → ℝ) (q : Query) : Prop :=
  Tree.eval (Assertion.eval ρR ρV) q

/-- Semantics of a `QuerySet` as the disjunction of its constituent queries. -/
def QuerySet.eval (ρR : RealVar → ℝ) (ρV : VectorVar → (n : ℕ) → Fin n → ℝ)
    (qs : QuerySet) : Prop :=
  ∃ q ∈ qs, Query.eval ρR ρV q

/-- An empty `QuerySet` is unsatisfiable. -/
@[simp] theorem QuerySet.eval_nil (ρR : RealVar → ℝ) (ρV : VectorVar → (n : ℕ) → Fin n → ℝ) :
    ¬ QuerySet.eval ρR ρV [] := by simp [QuerySet.eval]

/-- A singleton `QuerySet` evaluates identically to its unique query. -/
@[simp] theorem QuerySet.eval_singleton (ρR : RealVar → ℝ)
    (ρV : VectorVar → (n : ℕ) → Fin n → ℝ) (q : Query) :
    QuerySet.eval ρR ρV [q] ↔ Query.eval ρR ρV q := by simp [QuerySet.eval]

/-- Characterization of `QuerySet.eval`. -/
theorem QuerySet.eval_iff (ρR : RealVar → ℝ) (ρV : VectorVar → (n : ℕ) → Fin n → ℝ)
    (qs : QuerySet) : QuerySet.eval ρR ρV qs ↔ ∃ q ∈ qs, Query.eval ρR ρV q := by rfl

/-- Whether scalar variable `v` occurs anywhere in a `Query`. -/
def Query.referencesReal (v : RealVar) : Query → Prop
  | .atom a => a.referencesReal v
  | .conj l r => Query.referencesReal v l ∨ Query.referencesReal v r
  | .disj l r => Query.referencesReal v l ∨ Query.referencesReal v r

/-- Whether vector variable `v` occurs anywhere in a `Query`. -/
def Query.referencesVec (v : VectorVar) : Query → Prop
  | .atom a => a.referencesVec v
  | .conj l r => Query.referencesVec v l ∨ Query.referencesVec v r
  | .disj l r => Query.referencesVec v l ∨ Query.referencesVec v r

/-- Scalar reference check on an atomic query. -/
@[simp] theorem Query.referencesReal_atom (v : RealVar) (a : Assertion) :
    Query.referencesReal v (.atom a) ↔ a.referencesReal v := by rfl

/-- Scalar reference check on a conjunctive query. -/
theorem Query.referencesReal_conj_iff (v : RealVar) (l r : Query) :
    Query.referencesReal v (.conj l r) ↔
      Query.referencesReal v l ∨ Query.referencesReal v r := by rfl

/-- Scalar reference check on a disjunctive query. -/
theorem Query.referencesReal_disj_iff (v : RealVar) (l r : Query) :
    Query.referencesReal v (.disj l r) ↔
      Query.referencesReal v l ∨ Query.referencesReal v r := by rfl

/-- Vector reference check on an atomic query. -/
@[simp] theorem Query.referencesVec_atom (v : VectorVar) (a : Assertion) :
    Query.referencesVec v (.atom a) ↔ a.referencesVec v := by rfl

/-- Vector reference check on a conjunctive query. -/
theorem Query.referencesVec_conj_iff (v : VectorVar) (l r : Query) :
    Query.referencesVec v (.conj l r) ↔
      Query.referencesVec v l ∨ Query.referencesVec v r := by rfl

/-- Vector reference check on a disjunctive query. -/
theorem Query.referencesVec_disj_iff (v : VectorVar) (l r : Query) :
    Query.referencesVec v (.disj l r) ↔
      Query.referencesVec v l ∨ Query.referencesVec v r := by rfl

/-- Evaluating an atomic query reduces to `Assertion.eval`. -/
@[simp] theorem Query.eval_atom (ρR : RealVar → ℝ) (ρV : VectorVar → (n : ℕ) → Fin n → ℝ)
    (a : Assertion) : Query.eval ρR ρV (.atom a) ↔ a.eval ρR ρV := by rfl

/-- Evaluating a conjunctive query reduces to the conjunction of its subqueries. -/
@[simp] theorem Query.eval_conj (ρR : RealVar → ℝ) (ρV : VectorVar → (n : ℕ) → Fin n → ℝ)
    (l r : Query) : Query.eval ρR ρV (.conj l r) ↔ Query.eval ρR ρV l ∧ Query.eval ρR ρV r := by
  rfl

/-- Evaluating a disjunctive query reduces to the disjunction of its subqueries. -/
@[simp] theorem Query.eval_disj (ρR : RealVar → ℝ) (ρV : VectorVar → (n : ℕ) → Fin n → ℝ)
    (l r : Query) : Query.eval ρR ρV (.disj l r) ↔ Query.eval ρR ρV l ∨ Query.eval ρR ρV r := by
  rfl

/-- Updating an unreferenced real variable preserves `Query.eval`. -/
theorem Query.eval_updateReal_of_not_references {ρR : RealVar → ℝ}
    {ρV : VectorVar → (n : ℕ) → Fin n → ℝ} {q : Query} {v : RealVar}
    (h : ¬ Query.referencesReal v q) (x : ℝ) :
    Query.eval (Function.update ρR v x) ρV q ↔ Query.eval ρR ρV q := by
  induction q with
  | atom a => exact Assertion.eval_updateReal_of_not_references h x
  | conj l r ihl ihr =>
    simp only [Query.referencesReal, not_or] at h
    exact and_congr (ihl h.1) (ihr h.2)
  | disj l r ihl ihr =>
    simp only [Query.referencesReal, not_or] at h
    exact or_congr (ihl h.1) (ihr h.2)

/-- Updating an unreferenced vector variable preserves `Query.eval`. -/
theorem Query.eval_updateVec_of_not_references {ρR : RealVar → ℝ}
    {ρV : VectorVar → (n : ℕ) → Fin n → ℝ} {q : Query} {v : VectorVar}
    (h : ¬ Query.referencesVec v q) (f : (n : ℕ) → Fin n → ℝ) :
    Query.eval ρR (Function.update ρV v f) q ↔ Query.eval ρR ρV q := by
  induction q with
  | atom a => exact Assertion.eval_updateVec_of_not_references h f
  | conj l r ihl ihr =>
    simp only [Query.referencesVec, not_or] at h
    exact and_congr (ihl h.1) (ihr h.2)
  | disj l r ihl ihr =>
    simp only [Query.referencesVec, not_or] at h
    exact or_congr (ihl h.1) (ihr h.2)

/-- Conjunction combinator on `MaybeTrivial` (`andTrivial`, Sections 3.9 & 3.10). -/
def andTrivial {α : Type*} (combine : α → α → α) :
    MaybeTrivial α → MaybeTrivial α → MaybeTrivial α
  | .trivial false, _ => .trivial false
  | _, .trivial false => .trivial false
  | .trivial true, y => y
  | x, .trivial true => x
  | .nonTrivial x, .nonTrivial y => .nonTrivial (combine x y)

/-- Left false absorption of `andTrivial`. -/
@[simp] theorem andTrivial_trivial_false {α : Type*} (combine : α → α → α) (y : MaybeTrivial α) :
    andTrivial combine (.trivial false) y = .trivial false := by rfl

/-- Left true identity of `andTrivial`. -/
@[simp] theorem andTrivial_trivial_true {α : Type*} (combine : α → α → α) (y : MaybeTrivial α) :
    andTrivial combine (.trivial true) y = y := by
  cases y with | trivial b => cases b <;> rfl | nonTrivial _ => rfl

/-- Right false absorption of `andTrivial`. -/
@[simp] theorem andTrivial_right_trivial_false {α : Type*} (combine : α → α → α)
    (x : MaybeTrivial α) : andTrivial combine x (.trivial false) = .trivial false := by
  cases x with | trivial b => cases b <;> rfl | nonTrivial _ => rfl

/-- Right true identity of `andTrivial`. -/
@[simp] theorem andTrivial_right_trivial_true {α : Type*} (combine : α → α → α)
    (x : MaybeTrivial α) : andTrivial combine x (.trivial true) = x := by
  cases x with | trivial b => cases b <;> rfl | nonTrivial _ => rfl

/-- Non-trivial case of `andTrivial`. -/
@[simp] theorem andTrivial_nonTrivial {α : Type*} (combine : α → α → α) (x y : α) :
    andTrivial combine (.nonTrivial x) (.nonTrivial y) = .nonTrivial (combine x y) := by rfl

/-- Disjunction combinator on `MaybeTrivial` (`orTrivial`, Sections 3.9 & 3.10). -/
def orTrivial {α : Type*} (combine : α → α → α) :
    MaybeTrivial α → MaybeTrivial α → MaybeTrivial α
  | .trivial true, _ => .trivial true
  | _, .trivial true => .trivial true
  | .trivial false, y => y
  | x, .trivial false => x
  | .nonTrivial x, .nonTrivial y => .nonTrivial (combine x y)

/-- Left true absorption of `orTrivial`. -/
@[simp] theorem orTrivial_trivial_true {α : Type*} (combine : α → α → α) (y : MaybeTrivial α) :
    orTrivial combine (.trivial true) y = .trivial true := by rfl

/-- Left false identity of `orTrivial`. -/
@[simp] theorem orTrivial_trivial_false {α : Type*} (combine : α → α → α) (y : MaybeTrivial α) :
    orTrivial combine (.trivial false) y = y := by
  cases y with | trivial b => cases b <;> rfl | nonTrivial _ => rfl

/-- Right true absorption of `orTrivial`. -/
@[simp] theorem orTrivial_right_trivial_true {α : Type*} (combine : α → α → α)
    (x : MaybeTrivial α) : orTrivial combine x (.trivial true) = .trivial true := by
  cases x with | trivial b => cases b <;> rfl | nonTrivial _ => rfl

/-- Right false identity of `orTrivial`. -/
@[simp] theorem orTrivial_right_trivial_false {α : Type*} (combine : α → α → α)
    (x : MaybeTrivial α) : orTrivial combine x (.trivial false) = x := by
  cases x with | trivial b => cases b <;> rfl | nonTrivial _ => rfl

/-- Non-trivial case of `orTrivial`. -/
@[simp] theorem orTrivial_nonTrivial {α : Type*} (combine : α → α → α) (x y : α) :
    orTrivial combine (.nonTrivial x) (.nonTrivial y) = .nonTrivial (combine x y) := by rfl

/-- Cartesian product combinator (`cartesianProduct`, Sections 3.9 & 3.10). -/
def cartesianProduct {α β γ : Type*} (f : α → β → γ) (xs : List α) (ys : List β) : List γ :=
  xs.flatMap (fun x => ys.map (fun y => f x y))

/-- Combine a list of `MaybeTrivial` disjuncts into a single `MaybeTrivial (List α)`,
short-circuiting on `Trivial true` and dropping `Trivial false`
(`filterTrivial`, `main.tex:1164`). -/
def filterTrivial {α : Type*} : List (MaybeTrivial α) → MaybeTrivial (List α)
  | [] => .trivial false
  | m :: ms =>
    match m with
    | .trivial true => .trivial true
    | .trivial false => filterTrivial ms
    | .nonTrivial x =>
      match filterTrivial ms with
      | .trivial true => .trivial true
      | .trivial false => .nonTrivial [x]
      | .nonTrivial xs => .nonTrivial (x :: xs)

/-- Flatten a nested `MaybeTrivial (List (MaybeTrivial (List α)))` into `MaybeTrivial (List α)`
(`flattenTrivial`, `main.tex:1164`). -/
def flattenTrivial {α : Type*} :
    MaybeTrivial (List (MaybeTrivial (List α))) → MaybeTrivial (List α)
  | .trivial b => .trivial b
  | .nonTrivial ms =>
    match filterTrivial ms with
    | .trivial b => .trivial b
    | .nonTrivial xss => .nonTrivial xss.flatten

/-- Property preservation for `flattenTrivial`: if every non-trivial element satisfies `P`, then
every element of the flattened non-trivial list satisfies `P`. -/
theorem flattenTrivial_forall {α : Type*} {P : α → Prop}
    {m : MaybeTrivial (List (MaybeTrivial (List α)))}
    (h : match m with
      | .trivial _ => True
      | .nonTrivial ms => ∀ m' ∈ ms, match m' with
          | .trivial _ => True
          | .nonTrivial xs => ∀ x ∈ xs, P x) :
    match flattenTrivial m with
    | .trivial _ => True
    | .nonTrivial xs => ∀ x ∈ xs, P x := by
  have hfilter : ∀ ms : List (MaybeTrivial (List α)),
      (∀ m' ∈ ms, match m' with | .trivial _ => True | .nonTrivial xs => ∀ x ∈ xs, P x) →
      match filterTrivial ms with
      | .trivial _ => True
      | .nonTrivial xss => ∀ xs ∈ xss, ∀ x ∈ xs, P x := by
    intro ms
    induction ms with
    | nil => intro _; trivial
    | cons m' ms ih =>
      intro hall
      have hm' := hall m' List.mem_cons_self
      have hms := ih fun m'' hm'' => hall m'' (List.mem_cons_of_mem _ hm'')
      cases m' with
      | trivial b => cases b with | true => trivial | false => exact hms
      | nonTrivial xs =>
        simp only [filterTrivial]
        cases hf : filterTrivial ms with
        | trivial b => cases b with | true => trivial | false => simpa using hm'
        | nonTrivial xss =>
          rw [hf] at hms
          intro xs' hxs'
          rcases List.mem_cons.1 hxs' with rfl | hrest
          · exact hm'
          · exact hms xs' hrest
  cases m with
  | trivial _ => trivial
  | nonTrivial ms =>
    simp only [flattenTrivial]
    have hf := hfilter ms h
    cases hft : filterTrivial ms with
    | trivial _ => trivial
    | nonTrivial xss =>
      rw [hft] at hf
      intro x hx
      obtain ⟨xs, hxs, hxmem⟩ := List.mem_flatten.1 hx
      exact hf xs hxs x hxmem

/-- Exact semantic soundness of `andTrivial`. -/
theorem andTrivial_eval_iff {α : Type*} {evalVal : α → Prop} {combine : α → α → α}
    (hcomb : ∀ x y, evalVal (combine x y) ↔ evalVal x ∧ evalVal y)
    (m₁ m₂ : MaybeTrivial α) :
    (andTrivial combine m₁ m₂).eval evalVal ↔ m₁.eval evalVal ∧ m₂.eval evalVal := by
  cases m₁ with
  | trivial b₁ =>
    cases b₁ <;> cases m₂ with
    | trivial b₂ => cases b₂ <;> simp [andTrivial]
    | nonTrivial _ => simp [andTrivial]
  | nonTrivial x =>
    cases m₂ with
    | trivial b₂ => cases b₂ <;> simp [andTrivial]
    | nonTrivial y => simp [andTrivial, hcomb]

/-- Exact semantic soundness of `orTrivial`. -/
theorem orTrivial_eval_iff {α : Type*} {evalVal : α → Prop} {combine : α → α → α}
    (hcomb : ∀ x y, evalVal (combine x y) ↔ evalVal x ∨ evalVal y)
    (m₁ m₂ : MaybeTrivial α) :
    (orTrivial combine m₁ m₂).eval evalVal ↔ m₁.eval evalVal ∨ m₂.eval evalVal := by
  cases m₁ with
  | trivial b₁ =>
    cases b₁ <;> cases m₂ with
    | trivial b₂ => cases b₂ <;> simp [orTrivial]
    | nonTrivial _ => simp [orTrivial]
  | nonTrivial x =>
    cases m₂ with
    | trivial b₂ => cases b₂ <;> simp [orTrivial]
    | nonTrivial y => simp [orTrivial, hcomb]

/-- Membership characterization for `cartesianProduct`. -/
theorem mem_cartesianProduct_iff {α β γ : Type*} {f : α → β → γ} {xs : List α} {ys : List β}
    {z : γ} :
    z ∈ cartesianProduct f xs ys ↔ ∃ x ∈ xs, ∃ y ∈ ys, f x y = z := by
  simp [cartesianProduct, List.mem_flatMap, List.mem_map]

/-- Exact disjunctive-conjunctive distribution of `cartesianProduct Tree.conj` on `QuerySet`s
(used in `compileQueries` for `And`, `main.tex:1098`). -/
theorem cartesianProduct_conj_eval_iff (ρR : RealVar → ℝ)
    (ρV : VectorVar → (n : ℕ) → Fin n → ℝ) (qs₁ qs₂ : QuerySet) :
    QuerySet.eval ρR ρV (cartesianProduct Tree.conj qs₁ qs₂) ↔
      QuerySet.eval ρR ρV qs₁ ∧ QuerySet.eval ρR ρV qs₂ := by
  simp only [QuerySet.eval, mem_cartesianProduct_iff]
  constructor
  · rintro ⟨q, ⟨q₁, h₁, q₂, h₂, rfl⟩, hq⟩
    simp only [Query.eval_conj] at hq
    exact ⟨⟨q₁, h₁, hq.1⟩, ⟨q₂, h₂, hq.2⟩⟩
  · rintro ⟨⟨q₁, h₁, hq₁⟩, ⟨q₂, h₂, hq₂⟩⟩
    exact ⟨.conj q₁ q₂, ⟨q₁, h₁, q₂, h₂, rfl⟩, ⟨hq₁, hq₂⟩⟩

/-- Exact disjunctive semantics of `filterTrivial`. -/
theorem filterTrivial_eval_iff {α : Type*} (evalAtom : α → Prop)
    (ms : List (MaybeTrivial α)) :
    (filterTrivial ms).eval (fun xs => ∃ x ∈ xs, evalAtom x) ↔
      ∃ m ∈ ms, m.eval evalAtom := by
  induction ms with
  | nil => simp [filterTrivial]
  | cons m ms ih =>
    cases m with
    | trivial b =>
      cases b with
      | true => simp [filterTrivial]
      | false =>
        simp only [filterTrivial, ih, List.mem_cons]
        constructor
        · rintro ⟨m', hm', hm'e⟩
          exact ⟨m', Or.inr hm', hm'e⟩
        · rintro ⟨m', rfl | hm', hm'e⟩
          · simp at hm'e
          · exact ⟨m', hm', hm'e⟩
    | nonTrivial x =>
      simp only [filterTrivial]
      cases hft : filterTrivial ms with
      | trivial b =>
        cases b with
        | true =>
          rw [hft] at ih
          have hms : ∃ m' ∈ ms, m'.eval evalAtom := ih.1 rfl
          rcases hms with ⟨m', hm', hm'e⟩
          simp only [MaybeTrivial.eval_trivial, true_iff]
          exact ⟨m', List.mem_cons_of_mem _ hm', hm'e⟩
        | false =>
          rw [hft] at ih
          have hms : ¬ ∃ m' ∈ ms, m'.eval evalAtom := by
            intro h
            have := ih.2 h
            simp at this
          simp only [MaybeTrivial.eval_nonTrivial, List.mem_cons, List.not_mem_nil, or_false,
            exists_eq_left]
          constructor
          · intro hx
            exact ⟨.nonTrivial x, Or.inl rfl, hx⟩
          · rintro ⟨m', rfl | hm', hm'e⟩
            · exact hm'e
            · exact False.elim (hms ⟨m', hm', hm'e⟩)
      | nonTrivial xs =>
        rw [hft] at ih
        simp only [MaybeTrivial.eval_nonTrivial] at ih ⊢
        constructor
        · rintro ⟨y, hy, hye⟩
          rcases List.mem_cons.1 hy with rfl | hys
          · exact ⟨.nonTrivial y, List.mem_cons_self, hye⟩
          · obtain ⟨m', hm', hm'e⟩ := ih.1 ⟨y, hys, hye⟩
            exact ⟨m', List.mem_cons_of_mem _ hm', hm'e⟩
        · rintro ⟨m', hm', hm'e⟩
          rcases List.mem_cons.1 hm' with rfl | hms'
          · exact ⟨x, List.mem_cons_self, hm'e⟩
          · obtain ⟨y, hys, hye⟩ := ih.2 ⟨m', hms', hm'e⟩
            exact ⟨y, List.mem_cons_of_mem _ hys, hye⟩

/-- Exact disjunctive semantics of `flattenTrivial`. -/
theorem flattenTrivial_eval_iff {α : Type*} (evalAtom : α → Prop)
    (m : MaybeTrivial (List (MaybeTrivial (List α)))) :
    (flattenTrivial m).eval (fun xs => ∃ x ∈ xs, evalAtom x) ↔
      m.eval (fun ms => ∃ m' ∈ ms, m'.eval (fun xs => ∃ x ∈ xs, evalAtom x)) := by
  cases m with
  | trivial b => simp [flattenTrivial]
  | nonTrivial ms =>
    simp only [flattenTrivial, MaybeTrivial.eval_nonTrivial]
    have hft := filterTrivial_eval_iff (fun xs : List α => ∃ x ∈ xs, evalAtom x) ms
    cases h : filterTrivial ms with
    | trivial b =>
      rw [h] at hft
      exact hft
    | nonTrivial xss =>
      rw [h] at hft
      simp only [MaybeTrivial.eval_nonTrivial] at hft ⊢
      rw [← hft]
      simp only [List.mem_flatten]
      constructor
      · rintro ⟨x, ⟨l, hl, hx⟩, hxe⟩
        exact ⟨l, hl, x, hx, hxe⟩
      · rintro ⟨l, hl, x, hx, hxe⟩
        exact ⟨x, ⟨l, hl, hx⟩, hxe⟩

/-- Convert a boolean `Tree α` into disjunctive normal form (a list of conjunctive clauses),
corresponding to Section 2.1 (`main.tex:590-592`). -/
def Tree.toDNF {α : Type*} : Tree α → List (List α)
  | .atom a => [[a]]
  | .disj l r => l.toDNF ++ r.toDNF
  | .conj l r => cartesianProduct (· ++ ·) l.toDNF r.toDNF

/-- **DNF Conversion Soundness** (Section 2.1, `main.tex:590-592`):
converting a `Tree α` (in particular any `Query`) to DNF preserves exact truth value. -/
theorem Tree.eval_iff_toDNF {α : Type*} (evalAtom : α → Prop) (t : Tree α) :
    t.eval evalAtom ↔ ∃ clause ∈ t.toDNF, ∀ a ∈ clause, evalAtom a := by
  induction t with
  | atom a => simp [Tree.toDNF]
  | disj l r ihl ihr =>
    simp only [Tree.eval_disj, Tree.toDNF, List.mem_append, ihl, ihr]
    constructor
    · rintro (⟨c, hc, hce⟩ | ⟨c, hc, hce⟩)
      · exact ⟨c, Or.inl hc, hce⟩
      · exact ⟨c, Or.inr hc, hce⟩
    · rintro ⟨c, hc | hc, hce⟩
      · exact Or.inl ⟨c, hc, hce⟩
      · exact Or.inr ⟨c, hc, hce⟩
  | conj l r ihl ihr =>
    simp only [Tree.eval_conj, Tree.toDNF, mem_cartesianProduct_iff, ihl, ihr]
    constructor
    · rintro ⟨⟨c₁, hc₁, he₁⟩, ⟨c₂, hc₂, he₂⟩⟩
      refine ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, ?_⟩
      intro a ha
      rcases List.mem_append.1 ha with h₁ | h₂
      · exact he₁ a h₁
      · exact he₂ a h₂
    · rintro ⟨c, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, he⟩
      exact ⟨⟨c₁, hc₁, fun a ha => he a (List.mem_append_left _ ha)⟩,
        ⟨c₂, hc₂, fun a ha => he a (List.mem_append_right _ ha)⟩⟩

/-! ### Figure 1 Generic Neural Network Solver (VNN-LIB) Query Language (`main.tex:562-584`) -/

/-- Embedding-space variable `Xᵢ` or `Yⱼ` in Figure 1 (`main.tex:564-578`). -/
inductive VnnVar where
  /-- Flattened network input variable `Xᵢ`. -/
  | input (idx : ℕ) : VnnVar
  /-- Flattened network output variable `Yⱼ`. -/
  | output (idx : ℕ) : VnnVar
  deriving DecidableEq, Repr

/-- Comparison relation in a Figure 1 assertion (`==`, `<=`, `>=`, `<`, `>`, `main.tex:575`). -/
inductive VnnRel where
  /-- Equality `==`. -/
  | eq : VnnRel
  /-- Inequality `op`. -/
  | order (op : OrderOp) : VnnRel
  deriving DecidableEq, Repr

/-- Semantics of a `VnnRel` on `ℝ`. -/
@[expose] def VnnRel.eval : VnnRel → ℝ → ℝ → Prop
  | .eq, x, y => x = y
  | .order op, x, y => op.eval x y

/-- A Figure 1 assertion `e rel c` where `e` is a linear combination of `Xᵢ` and `Yⱼ` variables
and `c : ℝ` (`main.tex:575-578`). -/
@[ext] structure VnnAssertion where
  /-- Sparse linear combination of embedding-space variables `Xᵢ` and `Yⱼ`. -/
  lhs : VnnVar →₀ ℝ
  /-- Comparison relation `==`, `<=`, `>=`, `<`, `>`. -/
  rel : VnnRel
  /-- Right-hand side real constant `c`. -/
  rhs : ℝ

/-- A Figure 1 neural network solver query (`<query>`, `main.tex:571`). -/
abbrev VnnQuery := Tree VnnAssertion

/-- Semantics of a `VnnAssertion` under flattened input/output arrays `(X, Y)`. -/
@[expose] def VnnAssertion.eval (X Y : ℕ → ℝ) (a : VnnAssertion) : Prop :=
  let val : VnnVar → ℝ := fun v => match v with | .input i => X i | .output j => Y j
  a.rel.eval (a.lhs.sum fun v c => c * val v) a.rhs

/-- Semantics of a `VnnQuery` under flattened input/output arrays `(X, Y)`. -/
@[expose] def VnnQuery.eval (X Y : ℕ → ℝ) (q : VnnQuery) : Prop :=
  Tree.eval (VnnAssertion.eval X Y) q

/-- Flat input offset `∑_{k < a} m_k` for the `a`-th network in a list of `(m_k, n_k)` dimensions
(Section 2.1, `main.tex:564-567`). -/
@[expose] def flatInputOffset (dims : List (ℕ × ℕ)) (a : ℕ) : ℕ :=
  ((dims.take a).map Prod.fst).sum

/-- Flat output offset `∑_{k < a} n_k` for the `a`-th network in a list of `(m_k, n_k)` dimensions
(Section 2.1, `main.tex:564-567`). -/
@[expose] def flatOutputOffset (dims : List (ℕ × ℕ)) (a : ℕ) : ℕ :=
  ((dims.take a).map Prod.snd).sum

/-- Satisfiability of a Figure 1 `VnnQuery` with respect to a list of neural networks
`f₁ : ℝ^{m₁} → ℝ^{n₁}, ..., f_l : ℝ^{m_l} → ℝ^{n_l}` (`main.tex:562-567`):
there exist flattened input/output vectors `(X, Y)` consistent with every `f_a` satisfying `q`. -/
@[expose] def VnnQuery.Satisfiable (dims : List (ℕ × ℕ))
    (nets : ∀ (a : Fin dims.length), (Fin (dims[a].1) → ℝ) → (Fin (dims[a].2) → ℝ))
    (q : VnnQuery) : Prop :=
  ∃ (X Y : ℕ → ℝ),
    (∀ (a : Fin dims.length) (j : Fin (dims[a].2)),
      Y (flatOutputOffset dims a.1 + j.1) =
        nets a (fun i => X (flatInputOffset dims a.1 + i.1)) j) ∧
    q.eval X Y

/-- Evaluation of `VnnRel.eq` is equality on `ℝ`. -/
@[simp] theorem VnnRel.eval_eq (x y : ℝ) : VnnRel.eq.eval x y ↔ x = y := Iff.rfl

/-- Evaluation of `VnnRel.order op` delegates to `OrderOp.eval`. -/
@[simp] theorem VnnRel.eval_order (op : OrderOp) (x y : ℝ) :
    (VnnRel.order op).eval x y ↔ op.eval x y := Iff.rfl

/-- Characterization of `VnnAssertion.eval` as `a.rel.eval` on the sparse linear sum. -/
theorem VnnAssertion.eval_iff (X Y : ℕ → ℝ) (a : VnnAssertion) :
    a.eval X Y ↔
      a.rel.eval (a.lhs.sum fun v c => c * match v with | .input i => X i | .output j => Y j)
        a.rhs :=
  Iff.rfl

/-- Evaluation of an atomic `VnnQuery`. -/
@[simp] theorem VnnQuery.eval_atom (X Y : ℕ → ℝ) (a : VnnAssertion) :
    VnnQuery.eval X Y (.atom a) ↔ a.eval X Y := Iff.rfl

/-- Evaluation of a conjunctive `VnnQuery`. -/
@[simp] theorem VnnQuery.eval_conj (X Y : ℕ → ℝ) (l r : VnnQuery) :
    VnnQuery.eval X Y (.conj l r) ↔ VnnQuery.eval X Y l ∧ VnnQuery.eval X Y r := Iff.rfl

/-- Evaluation of a disjunctive `VnnQuery`. -/
@[simp] theorem VnnQuery.eval_disj (X Y : ℕ → ℝ) (l r : VnnQuery) :
    VnnQuery.eval X Y (.disj l r) ↔ VnnQuery.eval X Y l ∨ VnnQuery.eval X Y r := Iff.rfl

/-- Flat input offset at index `0` is `0`. -/
@[simp] theorem flatInputOffset_zero (dims : List (ℕ × ℕ)) : flatInputOffset dims 0 = 0 := rfl

/-- Flat input offset recurrence on a cons list. -/
@[simp] theorem flatInputOffset_cons_succ (d : ℕ × ℕ) (ds : List (ℕ × ℕ)) (k : ℕ) :
    flatInputOffset (d :: ds) (k + 1) = d.1 + flatInputOffset ds k := rfl

/-- Flat output offset at index `0` is `0`. -/
@[simp] theorem flatOutputOffset_zero (dims : List (ℕ × ℕ)) : flatOutputOffset dims 0 = 0 := rfl

/-- Flat output offset recurrence on a cons list. -/
@[simp] theorem flatOutputOffset_cons_succ (d : ℕ × ℕ) (ds : List (ℕ × ℕ)) (k : ℕ) :
    flatOutputOffset (d :: ds) (k + 1) = d.2 + flatOutputOffset ds k := rfl

/-- Unfolding characterization of `VnnQuery.Satisfiable`. -/
theorem VnnQuery.satisfiable_iff (dims : List (ℕ × ℕ))
    (nets : ∀ (a : Fin dims.length), (Fin (dims[a].1) → ℝ) → (Fin (dims[a].2) → ℝ))
    (q : VnnQuery) :
    q.Satisfiable dims nets ↔
      ∃ (X Y : ℕ → ℝ),
        (∀ (a : Fin dims.length) (j : Fin (dims[a].2)),
          Y (flatOutputOffset dims a.1 + j.1) =
            nets a (fun i => X (flatInputOffset dims a.1 + i.1)) j) ∧
        q.eval X Y :=
  Iff.rfl

end Papers.arxiv_2402_01353
