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

public import Papers.arxiv_2402_01353.Constraints
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.FourierMotzkin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Variable Elimination: Gaussian Substitution, Fourier–Motzkin, and `solveVariable`

This module formalizes the variable-elimination engine of Section 3.10
(`main.tex:1160-1165, 1232-1253`) of `arXiv:2402.01353`:
- Gaussian linear substitution (`substRealQuery`, `substVecQuery`) for scalar and vector
  equalities (substituting both vector variables and their registered element variables);
- Fourier–Motzkin elimination (`fourierMotzkinElimination`) for mixed strict (`<`, `>`) and
  non-strict (`≤`, `≥`) real linear inequalities, together with a direct bridge to
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.FourierMotzkin.exists_smul_add_le_iff`
  on non-strict systems;
- `solveConstraintsReal`, `solveRealVariable`, `solveRealVariables`, `solveConstraintsVec`, and
  `solveVectorVariable`.

## Main definitions

* `substRealInLinearExpr`, `substRealQuery`, `substVecInLinearExpr`, `substVecQuery`.
* `fourierMotzkinElimination`: mixed strict/non-strict Fourier–Motzkin elimination over `ℝ`.
* `solveConstraintsReal`, `solveRealVariable`, `solveRealVariables`, `solveConstraintsVec`,
  `solveVectorVariable`.

## Main results

* `substRealQuery_equisat`, `substVecQuery_equisat`: exact equisatisfiability of Gaussian
  scalar and vector variable substitution.
* `fourierMotzkin_nonstrict_cslib_bridge`: direct reuse of
  `Matrix.FourierMotzkin.exists_smul_add_le_iff` on non-strict inequality lists.
* `fourierMotzkinElimination_equisat`: exact equisatisfiability of mixed strict/non-strict
  Fourier–Motzkin elimination over `ℝ`.
* `solveRealVariable_equisat`, `solveRealVariable_not_references`: soundness and complete
  elimination for `solveVariable` on scalar variables.
* `solveVectorVariable_equisat`: soundness for `solveVariable` on vector variables (both
  vector-level equality solving and element-variable fallback).
-/

public section

namespace Papers.arxiv_2402_01353

/-! ### Gaussian Linear Substitution (`substituteFor`, `main.tex:1234-1235, 1246-1247`) -/

/-- Substitute `v` solved from `eq` (`c · v + rest = 0`, `c ≠ 0`) into a scalar linear
expression `e`, yielding `e_rest - (e.coeff v / c) · eq_rest`. -/
noncomputable def substRealInLinearExpr (v : RealVar) (eq : RealEquality)
    (e : LinearExpr RealVar ℝ) : LinearExpr RealVar ℝ :=
  (e.eraseVar v).sub ((eq.expr.eraseVar v).smul (e.coeff v / eq.expr.coeff v))

/-- Substituting `v` eliminates `v` from `e`. -/
theorem substRealInLinearExpr_not_references (v : RealVar) (eq : RealEquality)
    (e : LinearExpr RealVar ℝ) :
    ¬ (substRealInLinearExpr v eq e).references v := by
  rw [LinearExpr.references_iff]
  simp [substRealInLinearExpr]

/-- Exact evaluation identity for Gaussian substitution into a scalar linear expression. -/
theorem substRealInLinearExpr_evalReal {v : RealVar} {eq : RealEquality}
    (hv : eq.expr.references v) (ρ : RealVar → ℝ) (e : LinearExpr RealVar ℝ) :
    let sol : ℝ := -(eq.expr.eraseVar v).evalReal ρ / eq.expr.coeff v
    (substRealInLinearExpr v eq e).evalReal ρ = e.evalReal (Function.update ρ v sol) := by
  intro sol
  have hc : eq.expr.coeff v ≠ 0 := (LinearExpr.references_iff v eq.expr).1 hv
  rw [LinearExpr.evalReal_split_var (Function.update ρ v sol) v e, Function.update_self,
    LinearExpr.evalReal_update_of_not_references (LinearExpr.not_references_eraseVar v e)]
  simp only [substRealInLinearExpr, LinearExpr.evalReal_sub, LinearExpr.evalReal_smul, sol]
  field_simp [hc]
  ring

/-- Substitute scalar variable `v` solved from `eq` throughout an `Assertion`. -/
noncomputable def substRealAssertion (v : RealVar) (eq : RealEquality) : Assertion → Assertion
  | .re eq' => .re ⟨substRealInLinearExpr v eq eq'.expr⟩
  | .ri ineq => .ri ⟨ineq.op, substRealInLinearExpr v eq ineq.expr⟩
  | .ve veq => .ve veq

/-- Substitute scalar variable `v` solved from `eq` throughout a `Query`. -/
noncomputable def substRealQuery (v : RealVar) (eq : RealEquality) : Query → Query
  | .atom a => .atom (substRealAssertion v eq a)
  | .conj l r => .conj (substRealQuery v eq l) (substRealQuery v eq r)
  | .disj l r => .disj (substRealQuery v eq l) (substRealQuery v eq r)

/-- Substituting `v` eliminates all occurrences of `v` from a `Query`. -/
theorem substRealQuery_not_references (v : RealVar) (eq : RealEquality) (q : Query) :
    ¬ Query.referencesReal v (substRealQuery v eq q) := by
  induction q with
  | atom a =>
    cases a with
    | re eq' =>
      simpa [substRealQuery, substRealAssertion] using
        substRealInLinearExpr_not_references v eq eq'.expr
    | ri ineq =>
      simpa [substRealQuery, substRealAssertion] using
        substRealInLinearExpr_not_references v eq ineq.expr
    | ve veq => simp [substRealQuery, substRealAssertion]
  | conj l r ihl ihr =>
    simp only [substRealQuery, Query.referencesReal_conj_iff, not_or]
    exact ⟨ihl, ihr⟩
  | disj l r ihl ihr =>
    simp only [substRealQuery, Query.referencesReal_disj_iff, not_or]
    exact ⟨ihl, ihr⟩

/-- **Soundness of Scalar Gaussian Substitution** (`substituteFor`, Section 3.10, `main.tex:1235`):
if `eq` references `v` (nonzero coefficient), then `∃ x, eq[v ↦ x] ∧ q[v ↦ x]` is equivalent
to `substRealQuery v eq q`. -/
theorem substRealQuery_equisat {v : RealVar} {eq : RealEquality} (hv : eq.expr.references v)
    (ρR : RealVar → ℝ) (ρV : VectorVar → (n : ℕ) → Fin n → ℝ) (q : Query) :
    (∃ x : ℝ, eq.eval (Function.update ρR v x) ∧ Query.eval (Function.update ρR v x) ρV q) ↔
      Query.eval ρR ρV (substRealQuery v eq q) := by
  have hc : eq.expr.coeff v ≠ 0 := (LinearExpr.references_iff v eq.expr).1 hv
  set sol : ℝ := -(eq.expr.eraseVar v).evalReal ρR / eq.expr.coeff v
  have hsol_eq : ∀ x : ℝ, eq.eval (Function.update ρR v x) ↔ x = sol := by
    intro x
    rw [RealEquality.eval_iff]
    rw [LinearExpr.evalReal_split_var (Function.update ρR v x) v eq.expr, Function.update_self,
      LinearExpr.evalReal_update_of_not_references (LinearExpr.not_references_eraseVar v eq.expr)]
    constructor
    · intro h
      have h1 : eq.expr.coeff v * x = -(eq.expr.eraseVar v).evalReal ρR := by linarith
      exact eq_div_of_mul_eq hc (by linarith)
    · rintro rfl
      simp only [sol]
      field_simp [hc]
      ring
  have hsubst : ∀ q' : Query,
      Query.eval (Function.update ρR v sol) ρV q' ↔
        Query.eval ρR ρV (substRealQuery v eq q') := by
    intro q'
    induction q' with
    | atom a =>
      cases a with
      | re eq' =>
        simp only [substRealQuery, substRealAssertion, Query.eval_atom, Assertion.eval_re,
          RealEquality.eval_iff, substRealInLinearExpr_evalReal hv ρR eq'.expr, sol]
      | ri ineq =>
        simp only [substRealQuery, substRealAssertion, Query.eval_atom, Assertion.eval_ri,
          RealInequality.eval_iff, substRealInLinearExpr_evalReal hv ρR ineq.expr, sol]
      | ve _ => simp [substRealQuery, substRealAssertion]
    | conj l r ihl ihr =>
      simp only [substRealQuery, Query.eval_conj]
      exact and_congr ihl ihr
    | disj l r ihl ihr =>
      simp only [substRealQuery, Query.eval_disj]
      exact or_congr ihl ihr
  constructor
  · rintro ⟨x, heq, hq⟩
    have hx : x = sol := (hsol_eq x).1 heq
    subst hx
    exact (hsubst q).1 hq
  · intro hq
    exact ⟨sol, (hsol_eq sol).2 rfl, (hsubst q).2 hq⟩

/-- Substitute vector variable `v` solved from `veq` into another vector linear expression `e`
of the same dimension `dim`. -/
noncomputable def substVecInLinearExpr (v : VectorVar) (veq : VectorEquality)
    (e : LinearExpr VectorVar (Fin veq.dim → ℝ)) : LinearExpr VectorVar (Fin veq.dim → ℝ) :=
  (e.eraseVar v).sub ((veq.expr.eraseVar v).smul (e.coeff v / veq.expr.coeff v))

/-- Vector substitution eliminates `v` from a vector linear expression. -/
theorem substVecInLinearExpr_not_references (v : VectorVar) (veq : VectorEquality)
    (e : LinearExpr VectorVar (Fin veq.dim → ℝ)) :
    ¬ (substVecInLinearExpr v veq e).references v := by
  rw [LinearExpr.references_iff]
  simp [substVecInLinearExpr]

/-- Exact evaluation identity for vector Gaussian substitution. -/
theorem substVecInLinearExpr_evalVec {v : VectorVar} {veq : VectorEquality}
    (hv : veq.expr.references v) (ρ : VectorVar → Fin veq.dim → ℝ)
    (e : LinearExpr VectorVar (Fin veq.dim → ℝ)) (i : Fin veq.dim) :
    let sol : Fin veq.dim → ℝ := fun j => -(veq.expr.eraseVar v).evalVec ρ j / veq.expr.coeff v
    (substVecInLinearExpr v veq e).evalVec ρ i = e.evalVec (Function.update ρ v sol) i := by
  intro sol
  have hc : veq.expr.coeff v ≠ 0 := (LinearExpr.references_iff v veq.expr).1 hv
  rw [LinearExpr.evalVec_split_var (Function.update ρ v sol) v e i, Function.update_self,
    LinearExpr.evalVec_update_of_not_references (LinearExpr.not_references_eraseVar v e)]
  simp only [substVecInLinearExpr, LinearExpr.evalVec_sub, LinearExpr.evalVec_smul, sol]
  field_simp [hc]
  ring

/-- Substitute both a vector variable `v` and all of its registered element variables
`elemAt v i` (`i : Fin veq.dim`) throughout a `Query`, matching `main.tex:1247`. -/
noncomputable def substVecAssertion (v : VectorVar) (veq : VectorEquality)
    (elemAt : VectorVar → Fin veq.dim → RealVar) : Assertion → Assertion
  | .re eq =>
      let e' := (List.finRange veq.dim).foldl (fun acc i =>
        substRealInLinearExpr (elemAt v i) ⟨veq.expr.projectCoord elemAt i⟩ acc) eq.expr
      .re ⟨e'⟩
  | .ri ineq =>
      let e' := (List.finRange veq.dim).foldl (fun acc i =>
        substRealInLinearExpr (elemAt v i) ⟨veq.expr.projectCoord elemAt i⟩ acc) ineq.expr
      .ri ⟨ineq.op, e'⟩
  | .ve veq' =>
      if hdim : veq'.dim = veq.dim then
        let eCast : LinearExpr VectorVar (Fin veq.dim → ℝ) := hdim ▸ veq'.expr
        .ve ⟨veq.dim, substVecInLinearExpr v veq eCast⟩
      else
        .ve veq'

/-- Substitute vector variable `v` and its element variables throughout a `Query`. -/
noncomputable def substVecQuery (v : VectorVar) (veq : VectorEquality)
    (elemAt : VectorVar → Fin veq.dim → RealVar) : Query → Query
  | .atom a => .atom (substVecAssertion v veq elemAt a)
  | .conj l r => .conj (substVecQuery v veq elemAt l) (substVecQuery v veq elemAt r)
  | .disj l r => .disj (substVecQuery v veq elemAt l) (substVecQuery v veq elemAt r)

/-- Update `ρR` on a list of coordinates `js` of `elemAt v` to match `sol`. -/
def updateVecElems {n : ℕ} (ρR : RealVar → ℝ) (elems : Fin n → RealVar)
    (sol : Fin n → ℝ) : List (Fin n) → RealVar → ℝ
  | [], r => ρR r
  | i :: is, r => Function.update (updateVecElems ρR elems sol is) (elems i) (sol i) r

/-- Reading an element variable `elems i` from `updateVecElems` returns `sol i` when `i ∈ is`. -/
theorem updateVecElems_apply_of_mem {n : ℕ} {ρR : RealVar → ℝ} {elems : Fin n → RealVar}
    (hinj : Function.Injective elems) (sol : Fin n → ℝ) {is : List (Fin n)} {i : Fin n}
    (hi : i ∈ is) :
    updateVecElems ρR elems sol is (elems i) = sol i := by
  induction is with
  | nil => cases hi
  | cons j js ih =>
    simp only [updateVecElems]
    by_cases hij : elems i = elems j
    · have := hinj hij
      subst this
      simp [Function.update]
    · simp only [Function.update, hij]
      rcases List.mem_cons.1 hi with rfl | hmem
      · exact False.elim (hij rfl)
      · exact ih hmem

/-- Reading a variable outside `elems '' is` from `updateVecElems` leaves `ρR` unchanged. -/
theorem updateVecElems_apply_of_not_mem {n : ℕ} {ρR : RealVar → ℝ}
    {elems : Fin n → RealVar} (sol : Fin n → ℝ) {is : List (Fin n)} {r : RealVar}
    (hnot : ∀ i ∈ is, r ≠ elems i) :
    updateVecElems ρR elems sol is r = ρR r := by
  induction is with
  | nil => rfl
  | cons j js ih =>
    simp only [updateVecElems, Function.update]
    have hne : r ≠ elems j := hnot j List.mem_cons_self
    simp only [hne]
    exact ih fun i hi => hnot i (List.mem_cons_of_mem _ hi)

private theorem foldl_substReal_eval {v : VectorVar} {veq : VectorEquality}
    (hv : veq.expr.references v)
    (ρR : RealVar → ℝ) (ρV : VectorVar → (n : ℕ) → Fin n → ℝ)
    (elemAt : VectorVar → Fin veq.dim → RealVar)
    (hdisj : ∀ w, veq.expr.references w → w ≠ v → ∀ i j, elemAt w i ≠ elemAt v j)
    (hcoh : ∀ w, veq.expr.references w → w ≠ v →
      ∀ i : Fin veq.dim, ρV w veq.dim i = ρR (elemAt w i))
    (is : List (Fin veq.dim)) (hnd : is.Nodup) (e : LinearExpr RealVar ℝ) :
    let sol : Fin veq.dim → ℝ :=
      fun j => -(veq.expr.eraseVar v).evalVec (fun w => ρV w veq.dim) j / veq.expr.coeff v
    (is.foldl (fun acc i =>
      substRealInLinearExpr (elemAt v i) ⟨veq.expr.projectCoord elemAt i⟩ acc) e).evalReal ρR =
      e.evalReal (updateVecElems ρR (elemAt v) sol is) := by
  intro sol
  induction is generalizing e with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons, List.nodup_cons] at hnd ⊢
    rw [ih hnd.2]
    set ρ' := updateVecElems ρR (elemAt v) sol is
    have hcoeff : (veq.expr.projectCoord elemAt i).coeff (elemAt v i) = veq.expr.coeff v :=
      LinearExpr.projectCoord_coeff_self hdisj i
    have href : (veq.expr.projectCoord elemAt i).references (elemAt v i) :=
      (LinearExpr.references_iff _ _).2 (hcoeff ▸ (LinearExpr.references_iff _ _).1 hv)
    have hsolEq : -(((veq.expr.projectCoord elemAt i).eraseVar (elemAt v i)).evalReal ρ') /
        (veq.expr.projectCoord elemAt i).coeff (elemAt v i) = sol i := by
      rw [hcoeff]
      congr 1
      rw [neg_inj]
      have hsplit := LinearExpr.evalReal_split_var ρ' (elemAt v i)
        (veq.expr.projectCoord elemAt i)
      have hproj : (veq.expr.projectCoord elemAt i).evalReal ρ' =
          veq.expr.evalVec (Function.update (fun w => ρV w veq.dim) v
            (fun j => ρ' (elemAt v j))) i := by
        refine LinearExpr.evalReal_projectCoord elemAt ρ' _ veq.expr i ?_
        intro w hw
        by_cases hwv : w = v
        · subst hwv; simp [Function.update]
        · rw [Function.update_of_ne hwv]
          rw [hcoh w hw hwv i]
          symm
          exact updateVecElems_apply_of_not_mem sol fun j _ => hdisj w hw hwv i j
      rw [hproj, LinearExpr.evalVec_split_var _ v veq.expr i, Function.update_self,
        LinearExpr.evalVec_update_of_not_references (LinearExpr.not_references_eraseVar v veq.expr)]
        at hsplit
      rw [hcoeff] at hsplit
      linarith
    rw [substRealInLinearExpr_evalReal href ρ' e, hsolEq]
    rfl

/-- **Soundness of Vector Gaussian Substitution** (`substituteFor` on `VectorEquality`,
Section 3.10, `main.tex:1235, 1247`):
eliminating a vector variable `v` together with all of its element variables `elemAt v i`
using a vector equality `veq` preserves exact equisatisfiability. -/
theorem substVecQuery_equisat {v : VectorVar} {veq : VectorEquality}
    (hv : veq.expr.references v)
    (ρR : RealVar → ℝ) (ρV : VectorVar → (n : ℕ) → Fin n → ℝ)
    (elemAt : VectorVar → Fin veq.dim → RealVar)
    (hdisj : ∀ w, veq.expr.references w → w ≠ v → ∀ i j, elemAt w i ≠ elemAt v j)
    (hcoh : ∀ w, veq.expr.references w → w ≠ v →
      ∀ i : Fin veq.dim, ρV w veq.dim i = ρR (elemAt w i))
    (q : Query) :
    let updVec (x : Fin veq.dim → ℝ) : VectorVar → (n : ℕ) → Fin n → ℝ :=
      Function.update ρV v (fun n => if h : n = veq.dim then h ▸ x else ρV v n)
    let updReal (x : Fin veq.dim → ℝ) : RealVar → ℝ :=
      updateVecElems ρR (elemAt v) x (List.finRange veq.dim)
    (∃ x : Fin veq.dim → ℝ,
        veq.eval (updVec x) ∧ Query.eval (updReal x) (updVec x) q) ↔
      Query.eval ρR ρV (substVecQuery v veq elemAt q) := by
  intro updVec updReal
  have hc : veq.expr.coeff v ≠ 0 := (LinearExpr.references_iff v veq.expr).1 hv
  set sol : Fin veq.dim → ℝ :=
    fun j => -(veq.expr.eraseVar v).evalVec (fun w => ρV w veq.dim) j / veq.expr.coeff v
  have hupd_dim : ∀ x : Fin veq.dim → ℝ,
      (fun w => updVec x w veq.dim) = Function.update (fun w => ρV w veq.dim) v x := by
    intro x
    funext w
    by_cases hw : w = v <;> simp [updVec, Function.update, hw]
  have hsol_eq : ∀ x : Fin veq.dim → ℝ, veq.eval (updVec x) ↔ x = sol := by
    intro x
    rw [VectorEquality.eval_iff, hupd_dim x]
    constructor
    · intro h
      funext i
      have hi := h i
      rw [LinearExpr.evalVec_split_var _ v veq.expr i, Function.update_self,
        LinearExpr.evalVec_update_of_not_references
          (LinearExpr.not_references_eraseVar v veq.expr)] at hi
      exact eq_div_of_mul_eq hc (by linarith)
    · rintro rfl i
      rw [LinearExpr.evalVec_split_var _ v veq.expr i, Function.update_self,
        LinearExpr.evalVec_update_of_not_references
          (LinearExpr.not_references_eraseVar v veq.expr)]
      simp only [sol]
      field_simp [hc]
      ring
  have hsubst : ∀ q' : Query,
      Query.eval (updReal sol) (updVec sol) q' ↔
        Query.eval ρR ρV (substVecQuery v veq elemAt q') := by
    intro q'
    induction q' with
    | atom a =>
      cases a with
      | re eq =>
        simp only [substVecQuery, substVecAssertion, Query.eval_atom, Assertion.eval_re,
          RealEquality.eval_iff]
        rw [foldl_substReal_eval hv ρR ρV elemAt hdisj hcoh (List.finRange veq.dim)
          (List.nodup_finRange veq.dim) eq.expr]
      | ri ineq =>
        simp only [substVecQuery, substVecAssertion, Query.eval_atom, Assertion.eval_ri,
          RealInequality.eval_iff]
        rw [foldl_substReal_eval hv ρR ρV elemAt hdisj hcoh (List.finRange veq.dim)
          (List.nodup_finRange veq.dim) ineq.expr]
      | ve veq' =>
        simp only [substVecQuery, substVecAssertion, Query.eval_atom]
        split_ifs with hdim
        · cases veq' with
          | mk dim' expr' =>
            dsimp only at hdim
            subst hdim
            simp only [Assertion.eval_ve, VectorEquality.eval_iff, hupd_dim sol]
            refine forall_congr' fun i => ?_
            rw [substVecInLinearExpr_evalVec hv (fun w => ρV w veq.dim) expr' i]
        · simp only [Assertion.eval_ve, VectorEquality.eval_iff]
          refine forall_congr' fun i => ?_
          have hfun : (fun w => updVec sol w veq'.dim) = (fun w => ρV w veq'.dim) := by
            funext w
            by_cases hw : w = v
            · subst hw; simp [updVec, hdim]
            · simp [updVec, hw]
          rw [hfun]
    | conj l r ihl ihr =>
      simp only [substVecQuery, Query.eval_conj]
      exact and_congr ihl ihr
    | disj l r ihl ihr =>
      simp only [substVecQuery, Query.eval_disj]
      exact or_congr ihl ihr
  constructor
  · rintro ⟨x, hveq, hq⟩
    have hx : x = sol := (hsol_eq x).1 hveq
    subst hx
    exact (hsubst q).1 hq
  · intro hq
    exact ⟨sol, (hsol_eq sol).2 rfl, (hsubst q).2 hq⟩

/-! ### Fourier–Motzkin Elimination (Mixed Strict / Non-Strict + `CslibFrontier` Bridge) -/

/-- Direct bridge from a finite list of non-strict `≤` `RealInequality` constraints to upstream
`CslibFrontier.Foundations.LinearAlgebra.Matrix.FourierMotzkin.exists_smul_add_le_iff`. -/
theorem fourierMotzkin_nonstrict_cslib_bridge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : RealVar) (ineqs : ι → LinearExpr RealVar ℝ) (ρ : RealVar → ℝ) :
    let a : ι → ℝ := fun i => (ineqs i).coeff v
    let r : ι → ℝ := fun i => (ineqs i).eraseVar v |>.evalReal ρ
    (∃ t : ℝ, ∀ i, (ineqs i).evalReal (Function.update ρ v t) ≤ 0) ↔
      Matrix.mulVec (Matrix.FourierMotzkin.combination a) r ≤
        Matrix.mulVec (Matrix.FourierMotzkin.combination a) 0 := by
  intro a r
  have hEq : (∃ t : ℝ, ∀ i, (ineqs i).evalReal (Function.update ρ v t) ≤ 0) ↔
      (∃ t : ℝ, t • a + r ≤ (0 : ι → ℝ)) := by
    refine exists_congr fun t => forall_congr' fun i => ?_
    rw [LinearExpr.evalReal_split_var (Function.update ρ v t) v (ineqs i),
      Function.update_self,
      LinearExpr.evalReal_update_of_not_references (LinearExpr.not_references_eraseVar v (ineqs i))]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, a, r]
    constructor <;> intro h <;> linarith
  exact hEq.trans (Matrix.FourierMotzkin.exists_smul_add_le_iff a r 0)

/-- Normalize any `RealInequality` (`<`, `≤`, `>`, `≥`) into a canonical `(strict, expr)` pair
representing `expr < 0` (`strict = true`) or `expr ≤ 0` (`strict = false`). -/
noncomputable def normalizeIneq (ineq : RealInequality) : Bool × LinearExpr RealVar ℝ :=
  match ineq.op with
  | .lt => (true, ineq.expr)
  | .le => (false, ineq.expr)
  | .gt => (true, ineq.expr.smul (-1))
  | .ge => (false, ineq.expr.smul (-1))

/-- Semantics of a normalized `(strict, expr)` inequality against `0`. -/
def evalNormIneq (ρ : RealVar → ℝ) (ni : Bool × LinearExpr RealVar ℝ) : Prop :=
  if ni.1 then ni.2.evalReal ρ < 0 else ni.2.evalReal ρ ≤ 0

/-- Denormalize a `(strict, expr)` inequality back into a `RealInequality`. -/
def denormalizeIneq (ni : Bool × LinearExpr RealVar ℝ) : RealInequality :=
  ⟨if ni.1 then .lt else .le, ni.2⟩

/-- Soundness of normalizing a `RealInequality` into `(strict, expr)`. -/
theorem normalizeIneq_eval_iff (ρ : RealVar → ℝ) (ineq : RealInequality) :
    evalNormIneq ρ (normalizeIneq ineq) ↔ ineq.eval ρ := by
  rw [RealInequality.eval_iff]
  cases h : ineq.op <;> simp [normalizeIneq, evalNormIneq, h]

/-- Soundness of denormalizing a `(strict, expr)` pair back to a `RealInequality`. -/
theorem denormalizeIneq_eval_iff (ρ : RealVar → ℝ) (ni : Bool × LinearExpr RealVar ℝ) :
    (denormalizeIneq ni).eval ρ ↔ evalNormIneq ρ ni := by
  rw [RealInequality.eval_iff]
  cases ni with
  | mk s e => cases s <;> simp [denormalizeIneq, evalNormIneq]

/-- Core dense-linear-order theorem for mixed strict/non-strict Fourier–Motzkin over `ℝ`:
there exists `t : ℝ` satisfying all finite lower bounds `lo` and upper bounds `hi` iff every
lower-upper pair `(l, u)` satisfies `l < u` (if either is strict) or `l ≤ u` (if both are
non-strict). -/
theorem exists_between_mixed (lo hi : List (Bool × ℝ)) :
    (∃ t : ℝ,
      (∀ l ∈ lo, if l.1 then l.2 < t else l.2 ≤ t) ∧
      (∀ u ∈ hi, if u.1 then t < u.2 else t ≤ u.2)) ↔
    (∀ l ∈ lo, ∀ u ∈ hi, if l.1 || u.1 then l.2 < u.2 else l.2 ≤ u.2) := by
  constructor
  · rintro ⟨t, hlo, hhi⟩ l hl u hu
    have h₁ := hlo l hl
    have h₂ := hhi u hu
    cases ls : l.1 <;> cases us : u.1 <;> simp [ls, us] at h₁ h₂ ⊢ <;> linarith
  · intro hpair
    have hmax_exists : ∀ (xs : List (Bool × ℝ)), xs ≠ [] →
        ∃ m ∈ xs, ∀ x ∈ xs, x.2 ≤ m.2 := by
      intro xs
      induction xs with
      | nil => intro h; exact False.elim (h rfl)
      | cons x xs ih =>
        intro _
        cases xs with
        | nil => exact ⟨x, List.mem_cons_self, fun y hy => by
            simp only [List.mem_singleton] at hy; subst hy; exact le_rfl⟩
        | cons y ys =>
          obtain ⟨m, hm, hge⟩ := ih (List.cons_ne_nil y ys)
          by_cases hxm : x.2 ≤ m.2
          · refine ⟨m, List.mem_cons_of_mem _ hm, fun z hz => ?_⟩
            rcases List.mem_cons.1 hz with rfl | hz'
            · exact hxm
            · exact hge z hz'
          · refine ⟨x, List.mem_cons_self, fun z hz => ?_⟩
            rcases List.mem_cons.1 hz with rfl | hz'
            · exact le_rfl
            · exact le_trans (hge z hz') (le_of_not_ge hxm)
    have hmin_exists : ∀ (xs : List (Bool × ℝ)), xs ≠ [] →
        ∃ m ∈ xs, ∀ x ∈ xs, m.2 ≤ x.2 := by
      intro xs
      induction xs with
      | nil => intro h; exact False.elim (h rfl)
      | cons x xs ih =>
        intro _
        cases xs with
        | nil => exact ⟨x, List.mem_cons_self, fun y hy => by
            simp only [List.mem_singleton] at hy; subst hy; exact le_rfl⟩
        | cons y ys =>
          obtain ⟨m, hm, hle⟩ := ih (List.cons_ne_nil y ys)
          by_cases hxm : m.2 ≤ x.2
          · refine ⟨m, List.mem_cons_of_mem _ hm, fun z hz => ?_⟩
            rcases List.mem_cons.1 hz with rfl | hz'
            · exact hxm
            · exact hle z hz'
          · refine ⟨x, List.mem_cons_self, fun z hz => ?_⟩
            rcases List.mem_cons.1 hz with rfl | hz'
            · exact le_rfl
            · exact le_trans (le_of_not_ge hxm) (hle z hz')
    cases hlo_eq : lo with
    | nil =>
      cases hhi_eq : hi with
      | nil => exact ⟨0, by simp, by simp⟩
      | cons u us =>
        obtain ⟨umin, _, humin⟩ := hmin_exists (u :: us) (List.cons_ne_nil _ _)
        refine ⟨umin.2 - 1, by simp, fun x hx => ?_⟩
        have hle := humin x hx
        cases xs : x.1 <;> simp <;> linarith
    | cons l ls =>
      cases hhi_eq : hi with
      | nil =>
        obtain ⟨lmax, _, hlmax⟩ := hmax_exists (l :: ls) (List.cons_ne_nil _ _)
        refine ⟨lmax.2 + 1, fun x hx => ?_, by simp⟩
        have hle := hlmax x hx
        cases xs : x.1 <;> simp <;> linarith
      | cons u us =>
        rw [hlo_eq, hhi_eq] at hpair
        obtain ⟨lmax, hlmax_mem, hlmax⟩ := hmax_exists (l :: ls) (List.cons_ne_nil _ _)
        obtain ⟨umin, humin_mem, humin⟩ := hmin_exists (u :: us) (List.cons_ne_nil _ _)
        have hlu : lmax.2 ≤ umin.2 := by
          have hp := hpair lmax hlmax_mem umin humin_mem
          cases ls1 : lmax.1 <;> cases us1 : umin.1 <;> simp [ls1, us1] at hp <;> linarith
        rcases lt_or_eq_of_le hlu with hlt | heq
        · refine ⟨(lmax.2 + umin.2) / 2, fun x hx => ?_, fun y hy => ?_⟩
          · have hxle := hlmax x hx
            cases xs : x.1 <;> simp <;> linarith
          · have hyle := humin y hy
            cases ys : y.1 <;> simp <;> linarith
        · refine ⟨lmax.2, fun x hx => ?_, fun y hy => ?_⟩
          · have hxle := hlmax x hx
            cases xs : x.1
            · simp [hxle]
            · simp only [↓reduceIte]
              have hp := hpair x hx umin humin_mem
              simp only [xs, Bool.true_or, ↓reduceIte] at hp
              linarith
          · have hyle := humin y hy
            cases ys : y.1
            · simp [heq, hyle]
            · simp only [↓reduceIte]
              have hp := hpair lmax hlmax_mem y hy
              simp only [ys, Bool.or_true, ↓reduceIte] at hp
              linarith

/-- Raw Fourier–Motzkin elimination producing the list of `v`-free normalized inequalities
from a list of `RealInequality` constraints (`fourierMotzkinElimination`, Section 3.10,
`main.tex:1237, 1248`). -/
noncomputable def fourierMotzkinList (v : RealVar) (ineqs : List RealInequality) :
    List RealInequality := by
  classical
  let norm := ineqs.map normalizeIneq
  let zeros := norm.filter (fun ni => decide (ni.2.coeff v = 0))
  let pos := norm.filter (fun ni => decide (0 < ni.2.coeff v))
  let neg := norm.filter (fun ni => decide (ni.2.coeff v < 0))
  let combined := cartesianProduct (fun p q =>
    (p.1 || q.1, (p.2.smul (-q.2.coeff v)).add (q.2.smul (p.2.coeff v)))) pos neg
  exact (zeros ++ combined).map denormalizeIneq

/-- Fold a list of `RealInequality`s into a `MaybeTrivial Query` (`Trivial true` if empty). -/
def conjoinIneqs : List RealInequality → MaybeTrivial Query
  | [] => .trivial true
  | i :: is =>
      match conjoinIneqs is with
      | .trivial true => .nonTrivial (.atom (.ri i))
      | .trivial false => .trivial false
      | .nonTrivial q => .nonTrivial (.conj (.atom (.ri i)) q)

/-- Full Fourier–Motzkin elimination returning a `MaybeTrivial Query` (`main.tex:1237`). -/
noncomputable def fourierMotzkinElimination (v : RealVar) (ineqs : List RealInequality) :
    MaybeTrivial Query :=
  conjoinIneqs (fourierMotzkinList v ineqs)

/-- Evaluation semantics of `conjoinIneqs`. -/
theorem conjoinIneqs_eval_iff (ρR : RealVar → ℝ) (ρV : VectorVar → (n : ℕ) → Fin n → ℝ)
    (is : List RealInequality) :
    (conjoinIneqs is).eval (Query.eval ρR ρV) ↔ ∀ i ∈ is, i.eval ρR := by
  induction is with
  | nil => simp [conjoinIneqs]
  | cons i is ih =>
    simp only [conjoinIneqs, List.mem_cons, forall_eq_or_imp]
    cases h : conjoinIneqs is with
    | trivial b =>
      rw [h] at ih
      cases b with
      | true =>
        have hall : ∀ j ∈ is, j.eval ρR := ih.1 (by simp)
        simp only [MaybeTrivial.eval_nonTrivial, Query.eval_atom, Assertion.eval_ri, iff_self_and]
        exact fun _ => hall
      | false =>
        have hfalse : ¬ ∀ j ∈ is, j.eval ρR := by
          intro hall; have := ih.2 hall; simp at this
        simp [hfalse]
    | nonTrivial q =>
      rw [h] at ih
      simpa using and_congr_right fun _ => ih

/-- Every inequality produced by `fourierMotzkinList v ineqs` is free of `v`. -/
theorem fourierMotzkinList_not_references (v : RealVar) (ineqs : List RealInequality) :
    ∀ i ∈ fourierMotzkinList v ineqs, ¬ i.expr.references v := by
  classical
  intro i hi
  simp only [fourierMotzkinList, List.mem_map, List.mem_append, List.mem_filter,
    mem_cartesianProduct_iff, decide_eq_true_eq] at hi
  rcases hi with ⟨ni, ⟨_, hzero⟩ | ⟨p, ⟨_, _⟩, q, ⟨_, _⟩, rfl⟩, rfl⟩
  · rw [LinearExpr.references_iff, not_not]
    exact hzero
  · rw [LinearExpr.references_iff, not_not]
    simp only [denormalizeIneq, LinearExpr.coeff_add, LinearExpr.coeff_smul]
    ring

/-- The query tree produced by `fourierMotzkinElimination v ineqs` never references `v`. -/
theorem fourierMotzkinElimination_not_references (v : RealVar) (ineqs : List RealInequality) :
    ¬ (fourierMotzkinElimination v ineqs).referencesReal v := by
  have hconjoin : ∀ is : List RealInequality, (∀ i ∈ is, ¬ i.expr.references v) →
      ¬ (conjoinIneqs is).referencesReal v := by
    intro is
    induction is with
    | nil => intro _; simp [conjoinIneqs]
    | cons i is ih =>
      intro hall
      have hi : ¬ i.expr.references v := hall i List.mem_cons_self
      have his := ih (fun j hj => hall j (List.mem_cons_of_mem _ hj))
      simp only [conjoinIneqs]
      cases h : conjoinIneqs is with
      | trivial b =>
        cases b <;> simp [hi]
      | nonTrivial q =>
        rw [h, MaybeTrivial.referencesReal_nonTrivial] at his
        simp only [MaybeTrivial.referencesReal_nonTrivial, Query.referencesReal_conj_iff,
          Query.referencesReal_atom, Assertion.referencesReal_ri, not_or]
        exact ⟨hi, his⟩
  exact hconjoin _ (fourierMotzkinList_not_references v ineqs)

/-- **Soundness of Mixed Strict / Non-Strict Fourier–Motzkin Elimination** (Section 3.10,
`main.tex:1237, 1248`):
eliminating scalar variable `v` from any finite list of real linear inequalities (`<`, `≤`,
`>`, `≥`) preserves exact equisatisfiability over `ℝ`. -/
theorem fourierMotzkinElimination_equisat (v : RealVar) (ineqs : List RealInequality)
    (ρR : RealVar → ℝ) (ρV : VectorVar → (n : ℕ) → Fin n → ℝ) :
    (∃ x : ℝ, ∀ i ∈ ineqs, i.eval (Function.update ρR v x)) ↔
      (fourierMotzkinElimination v ineqs).eval (Query.eval ρR ρV) := by
  classical
  rw [fourierMotzkinElimination, conjoinIneqs_eval_iff]
  set norm := ineqs.map normalizeIneq
  set zeros := norm.filter (fun ni => decide (ni.2.coeff v = 0))
  set pos := norm.filter (fun ni => decide (0 < ni.2.coeff v))
  set neg := norm.filter (fun ni => decide (ni.2.coeff v < 0))
  have h_ex : (∃ x : ℝ, ∀ i ∈ ineqs, i.eval (Function.update ρR v x)) ↔
      (∃ x : ℝ, ∀ ni ∈ norm, evalNormIneq (Function.update ρR v x) ni) := by
    refine exists_congr fun x => ?_
    simp only [norm, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall_congr' fun i => imp_congr_right fun _ =>
      (normalizeIneq_eval_iff (Function.update ρR v x) i).symm
  rw [h_ex]
  let lo : List (Bool × ℝ) :=
    neg.map (fun q => (q.1, -(q.2.eraseVar v).evalReal ρR / q.2.coeff v))
  let hi : List (Bool × ℝ) :=
    pos.map (fun p => (p.1, -(p.2.eraseVar v).evalReal ρR / p.2.coeff v))
  have h_split : ∀ x : ℝ,
      (∀ ni ∈ norm, evalNormIneq (Function.update ρR v x) ni) ↔
        (∀ z ∈ zeros, evalNormIneq ρR z) ∧
        (∀ l ∈ lo, if l.1 then l.2 < x else l.2 ≤ x) ∧
        (∀ u ∈ hi, if u.1 then x < u.2 else x ≤ u.2) := by
    intro x
    have hpt : ∀ ni : Bool × LinearExpr RealVar ℝ,
        ni.2.evalReal (Function.update ρR v x) =
          ni.2.coeff v * x + (ni.2.eraseVar v).evalReal ρR := fun ni => by
      rw [LinearExpr.evalReal_split_var (Function.update ρR v x) v ni.2, Function.update_self,
        LinearExpr.evalReal_update_of_not_references (LinearExpr.not_references_eraseVar v ni.2)]
    constructor
    · intro hall
      refine ⟨?_, ?_, ?_⟩
      · intro z hz
        obtain ⟨hzn, hzc⟩ := List.mem_filter.1 hz
        have hzc' : z.2.coeff v = 0 := of_decide_eq_true hzc
        have h := hall z hzn
        have hupd : z.2.evalReal (Function.update ρR v x) = z.2.evalReal ρR :=
          LinearExpr.evalReal_update_of_not_references
            (by rw [LinearExpr.references_iff, not_not]; exact hzc') x
        simpa [evalNormIneq, hupd] using h
      · intro l hl
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
        obtain ⟨hqn, hqc⟩ := List.mem_filter.1 hq
        have hqc' : q.2.coeff v < 0 := of_decide_eq_true hqc
        have h := hall q hqn
        simp only [evalNormIneq, hpt q] at h
        cases hs : q.1 <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h ⊢
        · rw [div_le_iff_of_neg hqc']; linarith
        · rw [div_lt_iff_of_neg hqc']; linarith
      · intro u hu
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu
        obtain ⟨hpn, hpc⟩ := List.mem_filter.1 hp
        have hpc' : 0 < p.2.coeff v := of_decide_eq_true hpc
        have h := hall p hpn
        simp only [evalNormIneq, hpt p] at h
        cases hs : p.1 <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h ⊢
        · rw [le_div_iff₀ hpc']; linarith
        · rw [lt_div_iff₀ hpc']; linarith
    · rintro ⟨hz, hlo, hhi⟩ ni hni
      rcases lt_trichotomy (ni.2.coeff v) 0 with hlt | heq | hgt
      · have hq : ni ∈ neg := List.mem_filter.2 ⟨hni, decide_eq_true hlt⟩
        have h := hlo _ (List.mem_map.2 ⟨ni, hq, rfl⟩)
        simp only [evalNormIneq, hpt ni]
        cases hs : ni.1 <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h ⊢
        · rw [div_le_iff_of_neg hlt] at h; linarith
        · rw [div_lt_iff_of_neg hlt] at h; linarith
      · have hz' := hz ni (List.mem_filter.2 ⟨hni, decide_eq_true heq⟩)
        have hupd : ni.2.evalReal (Function.update ρR v x) = ni.2.evalReal ρR :=
          LinearExpr.evalReal_update_of_not_references
            (by rw [LinearExpr.references_iff, not_not]; exact heq) x
        simpa [evalNormIneq, hupd] using hz'
      · have hp : ni ∈ pos := List.mem_filter.2 ⟨hni, decide_eq_true hgt⟩
        have h := hhi _ (List.mem_map.2 ⟨ni, hp, rfl⟩)
        simp only [evalNormIneq, hpt ni]
        cases hs : ni.1 <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h ⊢
        · rw [le_div_iff₀ hgt] at h; linarith
        · rw [lt_div_iff₀ hgt] at h; linarith
  have h_step1 : (∃ x : ℝ, ∀ ni ∈ norm, evalNormIneq (Function.update ρR v x) ni) ↔
      (∀ z ∈ zeros, evalNormIneq ρR z) ∧
      (∀ l ∈ lo, ∀ u ∈ hi, if l.1 || u.1 then l.2 < u.2 else l.2 ≤ u.2) := by
    simp_rw [h_split]
    rw [exists_and_left, exists_between_mixed lo hi]
  rw [h_step1]
  have hcomb_equiv :
      (∀ l ∈ lo, ∀ u ∈ hi, if l.1 || u.1 then l.2 < u.2 else l.2 ≤ u.2) ↔
      ∀ p ∈ pos, ∀ q ∈ neg,
        evalNormIneq ρR (p.1 || q.1, (p.2.smul (-q.2.coeff v)).add (q.2.smul (p.2.coeff v))) := by
    constructor
    · intro hpair p hp q hq
      have hpc : 0 < p.2.coeff v := of_decide_eq_true (List.mem_filter.1 hp).2
      have hqc : q.2.coeff v < 0 := of_decide_eq_true (List.mem_filter.1 hq).2
      have h := hpair _ (List.mem_map.2 ⟨q, hq, rfl⟩) _ (List.mem_map.2 ⟨p, hp, rfl⟩)
      have hval : ((p.2.smul (-q.2.coeff v)).add (q.2.smul (p.2.coeff v))).evalReal ρR =
          -q.2.coeff v * (p.2.eraseVar v).evalReal ρR +
            p.2.coeff v * (q.2.eraseVar v).evalReal ρR := by
        simp only [LinearExpr.evalReal_add, LinearExpr.evalReal_smul]
        rw [LinearExpr.evalReal_split_var ρR v p.2, LinearExpr.evalReal_split_var ρR v q.2]
        ring
      simp only [evalNormIneq, hval]
      cases hs : p.1 <;> cases hq1 : q.1 <;>
        simp only [hs, hq1, Bool.or_false, Bool.or_true, ↓reduceIte, Bool.false_eq_true] at h ⊢
      · have h1 : -(q.2.eraseVar v).evalReal ρR / q.2.coeff v * p.2.coeff v ≤
            -(p.2.eraseVar v).evalReal ρR := (le_div_iff₀ hpc).1 h
        have hmul : (-(q.2.eraseVar v).evalReal ρR / q.2.coeff v) * (p.2.coeff v * (-q.2.coeff v)) ≤
            (-(p.2.eraseVar v).evalReal ρR) * (-q.2.coeff v) := by
          have : 0 < -q.2.coeff v := by linarith
          nlinarith
        have hcancel : (-(q.2.eraseVar v).evalReal ρR / q.2.coeff v) *
            (p.2.coeff v * (-q.2.coeff v)) = p.2.coeff v * (q.2.eraseVar v).evalReal ρR := by
          have hne : q.2.coeff v ≠ 0 := ne_of_lt hqc
          field_simp [hne]
        linarith
      · have h1 : -(q.2.eraseVar v).evalReal ρR / q.2.coeff v * p.2.coeff v <
            -(p.2.eraseVar v).evalReal ρR := (lt_div_iff₀ hpc).1 h
        have hmul : (-(q.2.eraseVar v).evalReal ρR / q.2.coeff v) * (p.2.coeff v * (-q.2.coeff v)) <
            (-(p.2.eraseVar v).evalReal ρR) * (-q.2.coeff v) := by
          have : 0 < -q.2.coeff v := by linarith
          nlinarith
        have hcancel : (-(q.2.eraseVar v).evalReal ρR / q.2.coeff v) *
            (p.2.coeff v * (-q.2.coeff v)) = p.2.coeff v * (q.2.eraseVar v).evalReal ρR := by
          have hne : q.2.coeff v ≠ 0 := ne_of_lt hqc
          field_simp [hne]
        linarith
      · have h1 : -(q.2.eraseVar v).evalReal ρR / q.2.coeff v * p.2.coeff v <
            -(p.2.eraseVar v).evalReal ρR := (lt_div_iff₀ hpc).1 h
        have hmul : (-(q.2.eraseVar v).evalReal ρR / q.2.coeff v) * (p.2.coeff v * (-q.2.coeff v)) <
            (-(p.2.eraseVar v).evalReal ρR) * (-q.2.coeff v) := by
          have : 0 < -q.2.coeff v := by linarith
          nlinarith
        have hcancel : (-(q.2.eraseVar v).evalReal ρR / q.2.coeff v) *
            (p.2.coeff v * (-q.2.coeff v)) = p.2.coeff v * (q.2.eraseVar v).evalReal ρR := by
          have hne : q.2.coeff v ≠ 0 := ne_of_lt hqc
          field_simp [hne]
        linarith
      · have h1 : -(q.2.eraseVar v).evalReal ρR / q.2.coeff v * p.2.coeff v <
            -(p.2.eraseVar v).evalReal ρR := (lt_div_iff₀ hpc).1 h
        have hmul : (-(q.2.eraseVar v).evalReal ρR / q.2.coeff v) * (p.2.coeff v * (-q.2.coeff v)) <
            (-(p.2.eraseVar v).evalReal ρR) * (-q.2.coeff v) := by
          have : 0 < -q.2.coeff v := by linarith
          nlinarith
        have hcancel : (-(q.2.eraseVar v).evalReal ρR / q.2.coeff v) *
            (p.2.coeff v * (-q.2.coeff v)) = p.2.coeff v * (q.2.eraseVar v).evalReal ρR := by
          have hne : q.2.coeff v ≠ 0 := ne_of_lt hqc
          field_simp [hne]
        linarith
    · intro hcomb l hl u hu
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu
      have hpc : 0 < p.2.coeff v := of_decide_eq_true (List.mem_filter.1 hp).2
      have hqc : q.2.coeff v < 0 := of_decide_eq_true (List.mem_filter.1 hq).2
      have h := hcomb p hp q hq
      have hval : ((p.2.smul (-q.2.coeff v)).add (q.2.smul (p.2.coeff v))).evalReal ρR =
          -q.2.coeff v * (p.2.eraseVar v).evalReal ρR +
            p.2.coeff v * (q.2.eraseVar v).evalReal ρR := by
        simp only [LinearExpr.evalReal_add, LinearExpr.evalReal_smul]
        rw [LinearExpr.evalReal_split_var ρR v p.2, LinearExpr.evalReal_split_var ρR v q.2]
        ring
      simp only [evalNormIneq, hval] at h
      cases hq1 : q.1 <;> cases hs : p.1 <;>
        simp only [hs, hq1, Bool.or_false, Bool.or_true, ↓reduceIte, Bool.false_eq_true] at h ⊢
      · rw [le_div_iff₀ hpc, div_mul_eq_mul_div, div_le_iff_of_neg hqc]
        nlinarith
      · rw [lt_div_iff₀ hpc, div_mul_eq_mul_div, div_lt_iff_of_neg hqc]
        nlinarith
      · rw [lt_div_iff₀ hpc, div_mul_eq_mul_div, div_lt_iff_of_neg hqc]
        nlinarith
      · rw [lt_div_iff₀ hpc, div_mul_eq_mul_div, div_lt_iff_of_neg hqc]
        nlinarith
  rw [hcomb_equiv]
  simp only [fourierMotzkinList, List.mem_map, List.mem_append, mem_cartesianProduct_iff]
  constructor
  · rintro ⟨hz, hcomb⟩ i ⟨ni, hni | ⟨p, hp, q, hq, rfl⟩, rfl⟩
    · exact (denormalizeIneq_eval_iff ρR ni).2 (hz ni hni)
    · exact (denormalizeIneq_eval_iff ρR _).2 (hcomb p hp q hq)
  · intro hall
    refine ⟨fun z hz => (denormalizeIneq_eval_iff ρR z).1
        (hall (denormalizeIneq z) ⟨z, Or.inl hz, rfl⟩),
      fun p hp q hq => (denormalizeIneq_eval_iff ρR _).1
        (hall (denormalizeIneq _) ⟨_, Or.inr ⟨p, hp, q, hq, rfl⟩, rfl⟩)⟩

/-! ### `solveConstraints` and `solveVariable` (`main.tex:1160-1165, 1232-1253`) -/

/-- Solve a `ConstrainedQuery` for scalar variable `v` (`solveConstraints`, `main.tex:1232`). -/
noncomputable def solveConstraintsReal (v : RealVar) : ConstrainedQuery → MaybeTrivial QuerySet
  | .equality (.inl eq) rem =>
      (rem.map (substRealQuery v eq)).map (fun q => [q])
  | .equality (.inr _) rem => rem.map (fun q => [q])
  | .inequalities ineqs rem =>
      let newIneqs := fourierMotzkinElimination v ineqs
      (andTrivial .conj rem newIneqs).map (fun q => [q])
  | .noConstraints q => .nonTrivial [q]

/-- Eliminate scalar variable `v` across a `MaybeTrivial QuerySet`
(`solveVariable`, Section 3.10, `main.tex:1160-1165`). -/
noncomputable def solveRealVariable (queries : MaybeTrivial QuerySet) (v : RealVar) :
    MaybeTrivial QuerySet :=
  flattenTrivial (queries.map fun qs =>
    qs.flatMap fun q => (findConstraintsReal v q).map (solveConstraintsReal v))

/-- Soundness of `solveConstraintsReal` on any `ValidReal v` branch. -/
theorem solveConstraintsReal_equisat {v : RealVar} {cq : ConstrainedQuery}
    (hvalid : cq.ValidReal v) (ρR : RealVar → ℝ)
    (ρV : VectorVar → (n : ℕ) → Fin n → ℝ) :
    (∃ x : ℝ, cq.eval (Function.update ρR v x) ρV) ↔
      (solveConstraintsReal v cq).eval (QuerySet.eval ρR ρV) := by
  cases cq with
  | equality eq rem =>
    cases eq with
    | inr veq => exact False.elim (ConstrainedQuery.not_validReal_equality_inr v veq rem hvalid)
    | inl re =>
      have href : re.expr.references v :=
        (ConstrainedQuery.validReal_equality_inl_iff v re rem).1 hvalid
      cases rem with
      | trivial b =>
        simp only [solveConstraintsReal, MaybeTrivial.map_trivial, MaybeTrivial.eval_trivial,
          ConstrainedQuery.eval_equality_inl]
        have hsol : ∃ x : ℝ, re.eval (Function.update ρR v x) := by
          have hc : re.expr.coeff v ≠ 0 := (LinearExpr.references_iff v re.expr).1 href
          refine ⟨-(re.expr.eraseVar v).evalReal ρR / re.expr.coeff v, ?_⟩
          rw [RealEquality.eval_iff]
          rw [LinearExpr.evalReal_split_var _ v re.expr, Function.update_self,
            LinearExpr.evalReal_update_of_not_references
              (LinearExpr.not_references_eraseVar v re.expr)]
          field_simp [hc]
          ring
        cases b <;> simp [hsol]
      | nonTrivial q =>
        simp only [solveConstraintsReal, MaybeTrivial.map_nonTrivial, MaybeTrivial.eval_nonTrivial,
          QuerySet.eval_singleton, ConstrainedQuery.eval_equality_inl]
        exact substRealQuery_equisat href ρR ρV q
  | inequalities ineqs rem =>
    obtain ⟨_, hrem_not⟩ := (ConstrainedQuery.validReal_inequalities_iff v ineqs rem).1 hvalid
    have hrem_indep : ∀ x : ℝ,
        rem.eval (Query.eval (Function.update ρR v x) ρV) ↔ rem.eval (Query.eval ρR ρV) := by
      intro x
      cases rem with
      | trivial _ => simp
      | nonTrivial q =>
        rw [MaybeTrivial.referencesReal_nonTrivial] at hrem_not
        simp only [MaybeTrivial.eval_nonTrivial]
        exact Query.eval_updateReal_of_not_references hrem_not x
    simp only [solveConstraintsReal, ConstrainedQuery.eval_inequalities]
    have hmap : ∀ m : MaybeTrivial Query,
        (m.map (fun q => [q])).eval (QuerySet.eval ρR ρV) ↔ m.eval (Query.eval ρR ρV) := by
      intro m
      cases m <;> simp
    rw [hmap, andTrivial_eval_iff (fun _ _ => Query.eval_conj ρR ρV _ _),
      ← fourierMotzkinElimination_equisat v ineqs ρR ρV]
    simp_rw [hrem_indep]
    exact exists_and_right.trans and_comm
  | noConstraints q =>
    have hq_not : ¬ Query.referencesReal v q :=
      (ConstrainedQuery.validReal_noConstraints_iff v q).1 hvalid
    simp only [solveConstraintsReal, MaybeTrivial.eval_nonTrivial, QuerySet.eval_singleton,
      ConstrainedQuery.eval_noConstraints]
    simp_rw [Query.eval_updateReal_of_not_references hq_not]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

/-- **Soundness of `solveRealVariable`** (`solveVariable`, Section 3.10, `main.tex:1160-1165`):
eliminating an existentially quantified scalar user variable `v` from a `MaybeTrivial QuerySet`
preserves exact equisatisfiability over `ℝ`. -/
theorem solveRealVariable_equisat (queries : MaybeTrivial QuerySet) (v : RealVar)
    (ρR : RealVar → ℝ) (ρV : VectorVar → (n : ℕ) → Fin n → ℝ) :
    (∃ x : ℝ, queries.eval (QuerySet.eval (Function.update ρR v x) ρV)) ↔
      (solveRealVariable queries v).eval (QuerySet.eval ρR ρV) := by
  simp only [solveRealVariable]
  have hflat := flattenTrivial_eval_iff (Query.eval ρR ρV)
    (queries.map fun qs =>
      qs.flatMap fun q => (findConstraintsReal v q).map (solveConstraintsReal v))
  have heq : ∀ m : MaybeTrivial QuerySet,
      m.eval (QuerySet.eval ρR ρV) ↔ m.eval (fun xs => ∃ q ∈ xs, Query.eval ρR ρV q) := by
    intro m; cases m <;> simp [QuerySet.eval_iff]
  rw [heq, hflat]
  cases queries with
  | trivial b =>
    cases b <;> simp
  | nonTrivial qs =>
    simp only [MaybeTrivial.map_nonTrivial, MaybeTrivial.eval_nonTrivial, QuerySet.eval_iff,
      List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, q, hq, hqe⟩
      obtain ⟨cq, hcq, hcqe⟩ := (findConstraintsReal_eval_iff v (Function.update ρR v x) ρV q).1 hqe
      refine ⟨solveConstraintsReal v cq, ⟨q, hq, cq, hcq, rfl⟩, ?_⟩
      exact (heq _).1 ((solveConstraintsReal_equisat (findConstraintsReal_valid v q cq hcq) ρR ρV).1
        ⟨x, hcqe⟩)
    · rintro ⟨m, ⟨q, hq, cq, hcq, rfl⟩, hm⟩
      obtain ⟨x, hcqe⟩ :=
        (solveConstraintsReal_equisat (findConstraintsReal_valid v q cq hcq) ρR ρV).2 ((heq _).2 hm)
      exact ⟨x, q, hq, (findConstraintsReal_eval_iff v (Function.update ρR v x) ρV q).2
        ⟨cq, hcq, hcqe⟩⟩

/-- Every query remaining after `solveRealVariable queries v` is completely free of `v`. -/
theorem solveRealVariable_not_references (queries : MaybeTrivial QuerySet) (v : RealVar) :
    match solveRealVariable queries v with
    | .trivial _ => True
    | .nonTrivial qs => ∀ q ∈ qs, ¬ Query.referencesReal v q := by
  have hsc : ∀ cq : ConstrainedQuery, cq.ValidReal v →
      match solveConstraintsReal v cq with
      | .trivial _ => True
      | .nonTrivial qs => ∀ q ∈ qs, ¬ Query.referencesReal v q := by
    intro cq hvalid
    cases cq with
    | equality eq rem =>
      cases eq with
      | inr veq => exact False.elim (ConstrainedQuery.not_validReal_equality_inr v veq rem hvalid)
      | inl re =>
        cases rem with
        | trivial _ => simp [solveConstraintsReal]
        | nonTrivial q =>
          simp only [solveConstraintsReal, MaybeTrivial.map_nonTrivial, List.mem_singleton,
            forall_eq]
          exact substRealQuery_not_references v re q
    | inequalities ineqs rem =>
      have hrem := ((ConstrainedQuery.validReal_inequalities_iff v ineqs rem).1 hvalid).2
      have hfm := fourierMotzkinElimination_not_references v ineqs
      have hand := andTrivial_not_referencesReal hrem hfm
      simp only [solveConstraintsReal]
      cases h : andTrivial .conj rem (fourierMotzkinElimination v ineqs) with
      | trivial _ => simp
      | nonTrivial q =>
        rw [h, MaybeTrivial.referencesReal_nonTrivial] at hand
        simp only [MaybeTrivial.map_nonTrivial, List.mem_singleton, forall_eq]
        exact hand
    | noConstraints q =>
      simp only [solveConstraintsReal, List.mem_singleton, forall_eq]
      exact (ConstrainedQuery.validReal_noConstraints_iff v q).1 hvalid
  have h := flattenTrivial_forall (P := fun q => ¬ Query.referencesReal v q)
    (m := queries.map fun qs =>
      qs.flatMap fun q => (findConstraintsReal v q).map (solveConstraintsReal v)) (by
      cases queries with
      | trivial _ => simp
      | nonTrivial qs =>
        simp only [MaybeTrivial.map_nonTrivial, List.mem_flatMap, List.mem_map]
        rintro m ⟨q, _, cq, hcq, rfl⟩
        have h' := hsc cq (findConstraintsReal_valid v q cq hcq)
        cases hm : solveConstraintsReal v cq with
        | trivial _ => trivial
        | nonTrivial xs => rw [hm] at h'; exact h')
  rw [solveRealVariable]
  cases hfl : flattenTrivial (queries.map fun qs =>
      qs.flatMap fun q => (findConstraintsReal v q).map (solveConstraintsReal v)) with
  | trivial _ => trivial
  | nonTrivial qs =>
    rw [hfl] at h
    exact h

/-- Sequentially eliminate a list of element real variables (`solveRealVariables`, matching the
element-variable fallback in `solveConstraints`, Section 3.10, `main.tex:1244`). -/
noncomputable def solveRealVariables (queries : MaybeTrivial QuerySet) :
    List RealVar → MaybeTrivial QuerySet
  | [] => queries
  | v :: vs => solveRealVariable (solveRealVariables queries vs) v

/-- Exact equisatisfiability of sequentially eliminating a list of real variables. -/
theorem solveRealVariables_equisat (queries : MaybeTrivial QuerySet) (vs : List RealVar)
    (ρR : RealVar → ℝ) (ρV : VectorVar → (n : ℕ) → Fin n → ℝ) :
    (∃ xs : List ℝ, xs.length = vs.length ∧
      queries.eval (QuerySet.eval
        ((vs.zip xs).foldl (fun acc p => Function.update acc p.1 p.2) ρR) ρV)) ↔
      (solveRealVariables queries vs).eval (QuerySet.eval ρR ρV) := by
  induction vs generalizing ρR with
  | nil =>
    simp only [solveRealVariables, List.length_nil]
    exact ⟨fun ⟨xs, hlen, h⟩ => by cases xs <;> simp_all, fun h => ⟨[], rfl, h⟩⟩
  | cons v vs ih =>
    simp only [solveRealVariables]
    rw [← solveRealVariable_equisat]
    simp_rw [← ih]
    constructor
    · rintro ⟨xs, hlen, hq⟩
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        exact ⟨x, xs, hlen, by simpa [List.zip_cons_cons, List.foldl_cons] using hq⟩
    · rintro ⟨x, xs, hlen, hq⟩
      exact ⟨x :: xs, by simp [hlen], by simpa [List.zip_cons_cons, List.foldl_cons] using hq⟩

private theorem foldl_zip_finRange_eq_updateVecElems {n : ℕ} (ρR : RealVar → ℝ)
    (elems : Fin n → RealVar) (hinj : Function.Injective elems)
    (sol : Fin n → ℝ) (is : List (Fin n)) (hnd : is.Nodup) :
    ((is.map elems).zip (is.map sol)).foldl (fun acc p => Function.update acc p.1 p.2) ρR =
      updateVecElems ρR elems sol is := by
  induction is generalizing ρR with
  | nil => rfl
  | cons i is ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
    rw [ih (Function.update ρR (elems i) (sol i)) hnd.2]
    funext r
    simp only [updateVecElems]
    by_cases hmem : ∃ j ∈ is, r = elems j
    · rcases hmem with ⟨j, hj, rfl⟩
      have hne : elems j ≠ elems i := fun h => hnd.1 ((hinj h) ▸ hj)
      rw [updateVecElems_apply_of_mem hinj sol hj, Function.update_of_ne hne,
        updateVecElems_apply_of_mem hinj sol hj]
    · push Not at hmem
      by_cases hri : r = elems i
      · subst hri
        rw [updateVecElems_apply_of_not_mem sol hmem, Function.update_self, Function.update_self]
      · rw [updateVecElems_apply_of_not_mem sol hmem, Function.update_of_ne hri,
          Function.update_of_ne hri, updateVecElems_apply_of_not_mem sol hmem]

/-- Solve a single `ConstrainedQuery` for a vector variable `v : VectorVar` of dimension `n`
(`solveConstraints`, Section 3.10, `main.tex:1232-1245`):
- if a vector equality `veq` of dimension `n` was found, substitute `v` and its element variables;
- if no vector-level constraints were found, fall back to solving each element variable in
  `List.finRange n` sequentially (`main.tex:1244`). -/
noncomputable def solveConstraintsVec {n : ℕ} (v : VectorVar)
    (elemAt : VectorVar → Fin n → RealVar) : ConstrainedQuery → MaybeTrivial QuerySet
  | .equality (.inr veq) rem =>
      if hdim : veq.dim = n then
        let elemCast : VectorVar → Fin veq.dim → RealVar := hdim.symm ▸ elemAt
        (rem.map (substVecQuery v veq elemCast)).map (fun q => [q])
      else
        rem.map (fun q => [q])
  | .noConstraints q =>
      solveRealVariables (.nonTrivial [q]) ((List.finRange n).map (elemAt v))
  | .equality (.inl _) rem => rem.map (fun q => [q])
  | .inequalities _ rem => rem.map (fun q => [q])

/-- Eliminate vector variable `v : VectorVar` of dimension `n` across a `MaybeTrivial QuerySet`
(`solveVariable` for vector variables, Section 3.10, `main.tex:1160-1165, 1232-1253`). -/
noncomputable def solveVectorVariable {n : ℕ} (queries : MaybeTrivial QuerySet) (v : VectorVar)
    (elemAt : VectorVar → Fin n → RealVar) : MaybeTrivial QuerySet :=
  flattenTrivial (queries.map fun qs =>
    qs.flatMap fun q => (findConstraintsVec v q).map (solveConstraintsVec v elemAt))

/-- **Soundness of `solveVectorVariable`** (`solveVariable` for vector variables, Section 3.10,
`main.tex:1160-1165, 1232-1253`):
eliminating an existentially quantified vector variable `v` of dimension `n` (simultaneously
updating `ρV v n` and its registered element variables `elemAt v i`) preserves exact
equisatisfiability whenever every vector equality referencing `v` has matching dimension `n`
and other vector variables have coherent, disjoint element variables. -/
theorem solveVectorVariable_equisat {n : ℕ} (queries : MaybeTrivial QuerySet) (v : VectorVar)
    (elemAt : VectorVar → Fin n → RealVar)
    (ρR : RealVar → ℝ) (ρV : VectorVar → (m : ℕ) → Fin m → ℝ)
    (hinj : Function.Injective (elemAt v))
    (hvec_ok : match queries with
      | .trivial _ => True
      | .nonTrivial qs => ∀ q' ∈ qs, ∀ cq ∈ findConstraintsVec v q',
          ∀ veq rem, cq = .equality (.inr veq) rem →
            veq.dim = n ∧
            (∀ w, veq.expr.references w → w ≠ v → ∀ i j : Fin n, elemAt w i ≠ elemAt v j) ∧
            (∀ w, veq.expr.references w → w ≠ v → ∀ i : Fin n, ρV w n i = ρR (elemAt w i))) :
    let updVec (x : Fin n → ℝ) : VectorVar → (m : ℕ) → Fin m → ℝ :=
      Function.update ρV v (fun m => if h : m = n then h ▸ x else ρV v m)
    let updReal (x : Fin n → ℝ) : RealVar → ℝ :=
      updateVecElems ρR (elemAt v) x (List.finRange n)
    (∃ x : Fin n → ℝ, queries.eval (QuerySet.eval (updReal x) (updVec x))) ↔
      (solveVectorVariable queries v elemAt).eval (QuerySet.eval ρR ρV) := by
  intro updVec updReal
  simp only [solveVectorVariable]
  have hflat := flattenTrivial_eval_iff (Query.eval ρR ρV)
    (queries.map fun qs =>
      qs.flatMap fun q => (findConstraintsVec v q).map (solveConstraintsVec v elemAt))
  have heq : ∀ m : MaybeTrivial QuerySet,
      m.eval (QuerySet.eval ρR ρV) ↔ m.eval (fun xs => ∃ q ∈ xs, Query.eval ρR ρV q) := by
    intro m; cases m <;> simp [QuerySet.eval_iff]
  rw [heq, hflat]
  cases queries with
  | trivial b =>
    cases b <;> simp
  | nonTrivial qs =>
    simp only [MaybeTrivial.map_nonTrivial, MaybeTrivial.eval_nonTrivial, QuerySet.eval_iff,
      List.mem_flatMap, List.mem_map]
    have hbranch : ∀ q' ∈ qs, ∀ cq ∈ findConstraintsVec v q',
        (∃ x : Fin n → ℝ, cq.eval (updReal x) (updVec x)) ↔
          (solveConstraintsVec v elemAt cq).eval (QuerySet.eval ρR ρV) := by
      intro q' hq' cq hcq
      have hval := findConstraintsVec_valid v q' cq hcq
      cases cq with
      | equality eq rem =>
        cases eq with
        | inl re => exact False.elim (ConstrainedQuery.not_validVec_equality_inl v re rem hval)
        | inr veq =>
          obtain ⟨hdim, hdisj, hcoh⟩ := hvec_ok q' hq' _ hcq veq rem rfl
          have href : veq.expr.references v :=
            (ConstrainedQuery.validVec_equality_inr_iff v veq rem).1 hval
          cases veq with
          | mk dim expr =>
            dsimp only at hdim href hdisj hcoh
            subst hdim
            simp only [solveConstraintsVec, ↓reduceDIte]
            cases rem with
            | trivial b =>
              simp only [MaybeTrivial.map_trivial, MaybeTrivial.eval_trivial,
                ConstrainedQuery.eval_equality_inr]
              have hsol : ∃ x : Fin dim → ℝ,
                  (VectorEquality.mk dim expr).eval (updVec x) := by
                have hc : expr.coeff v ≠ 0 := (LinearExpr.references_iff v expr).1 href
                let sol : Fin dim → ℝ :=
                  fun j => -(expr.eraseVar v).evalVec (fun w => ρV w dim) j / expr.coeff v
                refine ⟨sol, (VectorEquality.eval_iff _ _).2 fun i => ?_⟩
                have hfun : (fun w => updVec sol w dim) =
                    Function.update (fun w => ρV w dim) v sol := by
                  funext w
                  by_cases hw : w = v <;> simp [updVec, Function.update, hw]
                rw [hfun, LinearExpr.evalVec_split_var _ v expr i, Function.update_self,
                  LinearExpr.evalVec_update_of_not_references
                    (LinearExpr.not_references_eraseVar v expr)]
                simp only [sol]
                field_simp [hc]
                ring
              cases b <;> simp [hsol]
            | nonTrivial qrem =>
              simp only [MaybeTrivial.map_nonTrivial, MaybeTrivial.eval_nonTrivial,
                QuerySet.eval_singleton, ConstrainedQuery.eval_equality_inr]
              exact substVecQuery_equisat (veq := ⟨dim, expr⟩) href ρR ρV elemAt
                hdisj hcoh qrem
      | inequalities ineqs rem =>
        exact False.elim (ConstrainedQuery.not_validVec_inequalities v ineqs rem hval)
      | noConstraints qrem =>
        have hq_not : ¬ Query.referencesVec v qrem :=
          (ConstrainedQuery.validVec_noConstraints_iff v qrem).1 hval
        simp only [solveConstraintsVec, ConstrainedQuery.eval_noConstraints]
        rw [← solveRealVariables_equisat]
        simp only [MaybeTrivial.eval_nonTrivial, QuerySet.eval_singleton]
        constructor
        · rintro ⟨x, hqx⟩
          refine ⟨(List.finRange n).map x, by simp, ?_⟩
          rw [foldl_zip_finRange_eq_updateVecElems ρR (elemAt v) hinj x (List.finRange n)
            (List.nodup_finRange n)]
          exact (Query.eval_updateVec_of_not_references hq_not _).1 hqx
        · rintro ⟨xs, hlen, hqxs⟩
          simp only [List.length_map, List.length_finRange] at hlen
          let x : Fin n → ℝ := fun i => xs[i.1]'(by omega)
          have hxs_eq : xs = (List.finRange n).map x := by
            apply List.ext_getElem (by simp [hlen])
            intro k hk₁ hk₂
            simp [x]
          rw [hxs_eq, foldl_zip_finRange_eq_updateVecElems ρR (elemAt v) hinj x (List.finRange n)
            (List.nodup_finRange n)] at hqxs
          exact ⟨x, (Query.eval_updateVec_of_not_references hq_not _).2 hqxs⟩
    constructor
    · rintro ⟨x, q', hq', hqe⟩
      obtain ⟨cq, hcq, hcqe⟩ := (findConstraintsVec_eval_iff v (updReal x) (updVec x) q').1 hqe
      exact ⟨solveConstraintsVec v elemAt cq, ⟨q', hq', cq, hcq, rfl⟩,
        (heq _).1 ((hbranch q' hq' cq hcq).1 ⟨x, hcqe⟩)⟩
    · rintro ⟨m, ⟨q', hq', cq, hcq, rfl⟩, hm⟩
      obtain ⟨x, hcqe⟩ := (hbranch q' hq' cq hcq).2 ((heq _).2 hm)
      exact ⟨x, q', hq', (findConstraintsVec_eval_iff v (updReal x) (updVec x) q').2
        ⟨cq, hcq, hcqe⟩⟩

/-! ### Variable Scoping Preservation for `solveRealVariable` / `solveVectorVariable` -/

private theorem substRealInLinearExpr_scoped {realOk : RealVar → Prop}
    {v : RealVar} {eq : RealEquality} {e : LinearExpr RealVar ℝ}
    (heq : ∀ w, eq.expr.references w → realOk w) (he : ∀ w, e.references w → realOk w) :
    ∀ w, (substRealInLinearExpr v eq e).references w → realOk w := by
  intro w hw
  rw [LinearExpr.references_iff] at hw
  simp only [substRealInLinearExpr, LinearExpr.coeff_sub, LinearExpr.coeff_smul] at hw
  by_cases hwe : (e.eraseVar v).coeff w ≠ 0
  · by_cases hwv : w = v
    · subst hwv; simp at hwe
    · rw [LinearExpr.coeff_eraseVar_ne hwv] at hwe
      exact he w ((LinearExpr.references_iff w e).2 hwe)
  · push Not at hwe
    rw [hwe, zero_sub, neg_ne_zero] at hw
    have hq : (eq.expr.eraseVar v).coeff w ≠ 0 := right_ne_zero_of_mul hw
    by_cases hwv : w = v
    · subst hwv; simp at hq
    · rw [LinearExpr.coeff_eraseVar_ne hwv] at hq
      exact heq w ((LinearExpr.references_iff w eq.expr).2 hq)

private theorem substRealQuery_scoped {realOk : RealVar → Prop} {vecOk : VectorVar → ℕ → Prop}
    {v : RealVar} {eq : RealEquality} {q : Query}
    (heq : ∀ w, eq.expr.references w → realOk w) (hq : Query.Scoped realOk vecOk q) :
    Query.Scoped realOk vecOk (substRealQuery v eq q) := by
  induction q with
  | atom a =>
    cases a with
    | re eq' => exact substRealInLinearExpr_scoped heq hq
    | ri ineq => exact substRealInLinearExpr_scoped heq hq
    | ve veq => exact hq
  | conj l r ihl ihr => exact ⟨ihl hq.1, ihr hq.2⟩
  | disj l r ihl ihr => exact ⟨ihl hq.1, ihr hq.2⟩

private theorem fourierMotzkinList_scoped {realOk : RealVar → Prop}
    (v : RealVar) {ineqs : List RealInequality}
    (hineqs : ∀ i ∈ ineqs, ∀ w, i.expr.references w → realOk w) :
    ∀ i ∈ fourierMotzkinList v ineqs, ∀ w, i.expr.references w → realOk w := by
  classical
  have hnorm : ∀ i ∈ ineqs, ∀ w, (normalizeIneq i).2.references w → realOk w := by
    intro i hi w hw
    rw [LinearExpr.references_iff] at hw
    cases hop : i.op <;> simp only [normalizeIneq, hop, LinearExpr.coeff_smul] at hw
    · exact hineqs i hi w ((LinearExpr.references_iff w i.expr).2 hw)
    · exact hineqs i hi w ((LinearExpr.references_iff w i.expr).2 hw)
    · exact hineqs i hi w ((LinearExpr.references_iff w i.expr).2 (right_ne_zero_of_mul hw))
    · exact hineqs i hi w ((LinearExpr.references_iff w i.expr).2 (right_ne_zero_of_mul hw))
  intro i hi w hw
  simp only [fourierMotzkinList, List.mem_map, List.mem_append, List.mem_filter,
    mem_cartesianProduct_iff] at hi
  rcases hi with ⟨ni, ⟨hni_mem, _⟩ | ⟨p, ⟨hp_mem, _⟩, q, ⟨hq_mem, _⟩, rfl⟩, rfl⟩
  · obtain ⟨i₀, hi₀, rfl⟩ := hni_mem
    cases hni1 : (normalizeIneq i₀).1 <;>
      simp only [denormalizeIneq, hni1] at hw <;>
      exact hnorm i₀ hi₀ w hw
  · obtain ⟨ip, hip, rfl⟩ := hp_mem
    obtain ⟨iq, hiq, rfl⟩ := hq_mem
    have hadd_ref : (((normalizeIneq ip).2.smul (-(normalizeIneq iq).2.coeff v)).add
        ((normalizeIneq iq).2.smul ((normalizeIneq ip).2.coeff v))).references w := by
      cases hb : ((normalizeIneq ip).1 || (normalizeIneq iq).1) <;>
        simp only [denormalizeIneq, hb] at hw <;> exact hw
    rw [LinearExpr.references_iff, LinearExpr.coeff_add, LinearExpr.coeff_smul,
      LinearExpr.coeff_smul] at hadd_ref
    by_cases h1 : (normalizeIneq ip).2.coeff w ≠ 0
    · exact hnorm ip hip w ((LinearExpr.references_iff w _).2 h1)
    · push Not at h1
      rw [h1, mul_zero, zero_add] at hadd_ref
      exact hnorm iq hiq w ((LinearExpr.references_iff w _).2 (right_ne_zero_of_mul hadd_ref))

private theorem conjoinIneqs_scoped {realOk : RealVar → Prop} {vecOk : VectorVar → ℕ → Prop}
    {is : List RealInequality} (h : ∀ i ∈ is, ∀ w, i.expr.references w → realOk w) :
    (conjoinIneqs is).QueryScoped realOk vecOk := by
  induction is with
  | nil => trivial
  | cons i is ih =>
    have hi := h i List.mem_cons_self
    have his := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [conjoinIneqs]
    cases hc : conjoinIneqs is with
    | trivial b =>
      cases b with
      | true => exact hi
      | false => trivial
    | nonTrivial q =>
      rw [hc] at his
      exact ⟨hi, his⟩

private theorem map_singleton_scoped {realOk : RealVar → Prop} {vecOk : VectorVar → ℕ → Prop}
    {m : MaybeTrivial Query} (h : m.QueryScoped realOk vecOk) :
    match m.map (fun q => [q]) with
    | .trivial _ => True
    | .nonTrivial qs => ∀ q ∈ qs, Query.Scoped realOk vecOk q := by
  cases m with
  | trivial _ => simp
  | nonTrivial q =>
    simp only [MaybeTrivial.map_nonTrivial]
    intro q' hq'; simp only [List.mem_singleton] at hq'; subst hq'; exact h

/-- `solveRealVariable` preserves `Query.Scoped`. -/
theorem solveRealVariable_scoped {realOk : RealVar → Prop} {vecOk : VectorVar → ℕ → Prop}
    {queries : MaybeTrivial QuerySet} (v : RealVar)
    (hqs : match queries with
      | .trivial _ => True
      | .nonTrivial qs => ∀ q ∈ qs, Query.Scoped realOk vecOk q) :
    match solveRealVariable queries v with
    | .trivial _ => True
    | .nonTrivial qs => ∀ q ∈ qs, Query.Scoped realOk vecOk q := by
  have hsc : ∀ cq : ConstrainedQuery, cq.Scoped realOk vecOk →
      match solveConstraintsReal v cq with
      | .trivial _ => True
      | .nonTrivial qs => ∀ q ∈ qs, Query.Scoped realOk vecOk q := by
    intro cq hcq
    cases cq with
    | equality eq rem =>
      cases eq with
      | inl re =>
        dsimp only [solveConstraintsReal]
        refine map_singleton_scoped ?_
        cases rem with
        | trivial _ => simp only [MaybeTrivial.map_trivial, MaybeTrivial.queryScoped_trivial]
        | nonTrivial q =>
          rw [MaybeTrivial.map_nonTrivial]
          exact substRealQuery_scoped hcq.1 hcq.2
      | inr _ => exact map_singleton_scoped hcq.2
    | inequalities ineqs rem =>
      exact map_singleton_scoped
        (andTrivial_queryScoped hcq.2 (conjoinIneqs_scoped (fourierMotzkinList_scoped v hcq.1)))
    | noConstraints q =>
      simp only [solveConstraintsReal]
      intro q' hq'; simp only [List.mem_singleton] at hq'; subst hq'; exact hcq
  dsimp only [solveRealVariable]
  have hfl := flattenTrivial_forall (P := Query.Scoped realOk vecOk)
    (m := queries.map fun qs =>
      qs.flatMap fun q => (findConstraintsReal v q).map (solveConstraintsReal v)) (by
      cases queries with
      | trivial _ => simp
      | nonTrivial qs =>
        simp only [MaybeTrivial.map_nonTrivial]
        intro m hm
        simp only [List.mem_flatMap, List.mem_map] at hm
        rcases hm with ⟨q, hq, cq, hcq, rfl⟩
        have h1 := hsc cq (findConstraintsReal_scoped v (hqs q hq) cq hcq)
        cases h2 : solveConstraintsReal v cq with
        | trivial _ => trivial
        | nonTrivial qs' => rw [h2] at h1; exact h1)
  cases h : flattenTrivial (queries.map fun qs =>
      qs.flatMap fun q => (findConstraintsReal v q).map (solveConstraintsReal v)) with
  | trivial _ => trivial
  | nonTrivial qs => rw [h] at hfl; exact hfl

/-- `solveRealVariables` preserves `Query.Scoped`. -/
theorem solveRealVariables_scoped {realOk : RealVar → Prop} {vecOk : VectorVar → ℕ → Prop}
    {queries : MaybeTrivial QuerySet} (vs : List RealVar)
    (hqs : match queries with
      | .trivial _ => True
      | .nonTrivial qs => ∀ q ∈ qs, Query.Scoped realOk vecOk q) :
    match solveRealVariables queries vs with
    | .trivial _ => True
    | .nonTrivial qs => ∀ q ∈ qs, Query.Scoped realOk vecOk q := by
  induction vs with
  | nil => exact hqs
  | cons v vs ih => simpa [solveRealVariables] using solveRealVariable_scoped v ih

private theorem substVecInLinearExpr_scoped {vecOk : VectorVar → ℕ → Prop}
    {v : VectorVar} {veq : VectorEquality} {e : LinearExpr VectorVar (Fin veq.dim → ℝ)}
    (hveq : ∀ w, veq.expr.references w → vecOk w veq.dim)
    (he : ∀ w, e.references w → vecOk w veq.dim) :
    ∀ w, (substVecInLinearExpr v veq e).references w → vecOk w veq.dim := by
  intro w hw
  rw [LinearExpr.references_iff] at hw
  simp only [substVecInLinearExpr, LinearExpr.coeff_sub, LinearExpr.coeff_smul] at hw
  by_cases hwe : (e.eraseVar v).coeff w ≠ 0
  · by_cases hwv : w = v
    · subst hwv; simp at hwe
    · rw [LinearExpr.coeff_eraseVar_ne hwv] at hwe
      exact he w ((LinearExpr.references_iff w e).2 hwe)
  · push Not at hwe
    rw [hwe, zero_sub, neg_ne_zero] at hw
    have hq : (veq.expr.eraseVar v).coeff w ≠ 0 := right_ne_zero_of_mul hw
    by_cases hwv : w = v
    · subst hwv; simp at hq
    · rw [LinearExpr.coeff_eraseVar_ne hwv] at hq
      exact hveq w ((LinearExpr.references_iff w veq.expr).2 hq)

private theorem projectCoord_scoped {realOk : RealVar → Prop} {vecOk : VectorVar → ℕ → Prop}
    {n : ℕ} {elemAt : VectorVar → Fin n → RealVar}
    (helem : ∀ w, vecOk w n → ∀ i : Fin n, realOk (elemAt w i))
    {e : LinearExpr VectorVar (Fin n → ℝ)}
    (he : ∀ w, e.references w → vecOk w n) (i : Fin n) :
    ∀ r, (e.projectCoord elemAt i).references r → realOk r := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := LinearExpr.projectCoord_references_imp hr
  exact helem w (he w hw) i

private theorem substVecQuery_scoped {realOk : RealVar → Prop} {vecOk : VectorVar → ℕ → Prop}
    {v : VectorVar} {veq : VectorEquality} {elemAt : VectorVar → Fin veq.dim → RealVar}
    (helem : ∀ w, vecOk w veq.dim → ∀ i : Fin veq.dim, realOk (elemAt w i))
    (hveq : ∀ w, veq.expr.references w → vecOk w veq.dim)
    {q : Query} (hq : Query.Scoped realOk vecOk q) :
    Query.Scoped realOk vecOk (substVecQuery v veq elemAt q) := by
  have hfold : ∀ (is : List (Fin veq.dim)) (e : LinearExpr RealVar ℝ),
      (∀ r, e.references r → realOk r) →
      ∀ r, (is.foldl (fun acc i =>
        substRealInLinearExpr (elemAt v i) ⟨veq.expr.projectCoord elemAt i⟩ acc) e).references r →
        realOk r := by
    intro is
    induction is with
    | nil => intro e he; exact he
    | cons i is ih =>
      intro e he
      exact ih _ (substRealInLinearExpr_scoped (projectCoord_scoped helem hveq i) he)
  induction q with
  | atom a =>
    cases a with
    | re eq => exact hfold (List.finRange veq.dim) eq.expr hq
    | ri ineq => exact hfold (List.finRange veq.dim) ineq.expr hq
    | ve veq' =>
      dsimp only [substVecQuery, substVecAssertion]
      split_ifs with hdim
      · cases veq' with
        | mk d' e' =>
          dsimp only at hdim hq ⊢
          subst hdim
          exact substVecInLinearExpr_scoped hveq hq
      · exact hq
  | conj l r ihl ihr => exact ⟨ihl hq.1, ihr hq.2⟩
  | disj l r ihl ihr => exact ⟨ihl hq.1, ihr hq.2⟩

/-- `solveVectorVariable` preserves `Query.Scoped` whenever every scoped vector variable of
dimension `n` has scoped element variables `elemAt w i`. -/
theorem solveVectorVariable_scoped {realOk : RealVar → Prop} {vecOk : VectorVar → ℕ → Prop}
    {n : ℕ} {queries : MaybeTrivial QuerySet} (v : VectorVar)
    (elemAt : VectorVar → Fin n → RealVar)
    (helem : ∀ w, vecOk w n → ∀ i : Fin n, realOk (elemAt w i))
    (hqs : match queries with
      | .trivial _ => True
      | .nonTrivial qs => ∀ q ∈ qs, Query.Scoped realOk vecOk q) :
    match solveVectorVariable queries v elemAt with
    | .trivial _ => True
    | .nonTrivial qs => ∀ q ∈ qs, Query.Scoped realOk vecOk q := by
  have hsc : ∀ cq : ConstrainedQuery, cq.Scoped realOk vecOk →
      match solveConstraintsVec v elemAt cq with
      | .trivial _ => True
      | .nonTrivial qs => ∀ q ∈ qs, Query.Scoped realOk vecOk q := by
    intro cq hcq
    cases cq with
    | equality eq rem =>
      cases eq with
      | inl _ => exact map_singleton_scoped hcq.2
      | inr veq =>
        dsimp only [solveConstraintsVec]
        split_ifs with hdim
        · refine map_singleton_scoped ?_
          cases rem with
          | trivial _ => simp only [MaybeTrivial.map_trivial, MaybeTrivial.queryScoped_trivial]
          | nonTrivial q =>
            rw [MaybeTrivial.map_nonTrivial]
            cases veq with
            | mk d e =>
              dsimp only at hdim hcq ⊢; subst hdim
              exact substVecQuery_scoped helem hcq.1 hcq.2
        · exact map_singleton_scoped hcq.2
    | inequalities _ rem => exact map_singleton_scoped hcq.2
    | noConstraints q =>
      exact solveRealVariables_scoped ((List.finRange n).map (elemAt v))
        (fun q' hq' => by simp only [List.mem_singleton] at hq'; subst hq'; exact hcq)
  dsimp only [solveVectorVariable]
  have hfl := flattenTrivial_forall (P := Query.Scoped realOk vecOk)
    (m := queries.map fun qs =>
      qs.flatMap fun q => (findConstraintsVec v q).map (solveConstraintsVec v elemAt)) (by
      cases queries with
      | trivial _ => simp
      | nonTrivial qs =>
        simp only [MaybeTrivial.map_nonTrivial]
        intro m hm
        simp only [List.mem_flatMap, List.mem_map] at hm
        rcases hm with ⟨q, hq, cq, hcq, rfl⟩
        have h1 := hsc cq (findConstraintsVec_scoped v (hqs q hq) cq hcq)
        cases h2 : solveConstraintsVec v elemAt cq with
        | trivial _ => trivial
        | nonTrivial qs' => rw [h2] at h1; exact h1)
  cases h : flattenTrivial (queries.map fun qs =>
      qs.flatMap fun q => (findConstraintsVec v q).map (solveConstraintsVec v elemAt)) with
  | trivial _ => trivial
  | nonTrivial qs => rw [h] at hfl; exact hfl

end Papers.arxiv_2402_01353
