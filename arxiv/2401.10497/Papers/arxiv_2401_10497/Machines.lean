module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anay Aggarwal, Manu Isaacs,
   "An Elementary Method For Fast Modular Exponentiation With Factored Modulus",
   arXiv:2401.10497, https://arxiv.org/abs/2401.10497. Original paper copyright (c) 2024
   Anay Aggarwal, Manu Isaacs, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log

/-!
# Matrix and Algebra Straight-Line Programs for Fast Modular Exponentiation

Elementary straight-line program (SLP) operational complexity models for square matrices over
`ZMod m` and algebras over `ZMod (p ^ k)`, supporting Section 5 of Anay Aggarwal and Manu Isaacs,
*An Elementary Method For Fast Modular Exponentiation With Factored Modulus* (`arXiv:2401.10497`),
formalized under standard Lean axioms.

Both models restrict primitive instructions strictly to ring/algebra constants, scalar actions,
addition, subtraction, and binary multiplication (zero built-in powering or inversion primitives):

1. **Matrix straight-line programs** (`Matrix.MatInstr`, `Matrix.evalMatSLP`, `Matrix.mulSteps`):
   straight-line programs over `Matrix (Fin d) (Fin d) (ZMod m)` with `1`, input `A`, `+`, `-`,
   `ℤ`-scaling, and `*`, together with verified binary powering `Matrix.matPowSLP` and truncated
   binomial fast exponentiation `Matrix.matFastExpSLP`.
2. **Algebra straight-line programs** (`Algebra.AlgInstr`, `Algebra.evalAlgSLP`):
   straight-line programs over any `R₀`-algebra `R` with `0`, `1`, input `x`, scalars from `R₀`,
   `+`, `-`, and `*`, together with verified truncated binomial fast exponentiation
   `Algebra.algFastExpSLP` over `ZMod (p ^ k)`.

## Main declarations

- **Generic history-based SLP core**:
  - `List.evalSLPHistGen`, `List.powSLPAuxGen`.
- **Matrix straight-line programs**:
  - `Matrix.MatInstr`, `Matrix.evalMatInstr`, `Matrix.evalMatSLP`, `Matrix.mulSteps`,
    `Matrix.matPowSLP`, `Matrix.evalMatSLP_matPowSLP`, `Matrix.matPowSLP_length_le`,
    `Matrix.mulSteps_matPowSLP_le`, `Matrix.matBinomLoop`, `Matrix.matFastExpSLP`,
    `Matrix.evalMatSLP_matFastExpSLP`, `Matrix.mulSteps_matFastExpSLP_le`,
    `Matrix.matFastExpSLP_length_le`.
- **Algebra straight-line programs**:
  - `Algebra.AlgInstr`, `Algebra.evalAlgInstr`, `Algebra.evalAlgSLP`, `Algebra.algBinomLoop`,
    `Algebra.algFastExpSLP`, `Algebra.evalAlgSLP_algFastExpSLP`,
    `Algebra.algFastExpSLP_length_le`.

## Source correspondence

- Section 5 (`\label{matmodexp}`, linear-recurrence corollary, and
  `ZMod (p ^ k)` ring-extension exponentiation theorem) of `arXiv:2401.10497`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_10497


private lemma list_getLastD_eq_getD_pred {α : Type*} (l : List α) (x d : α) (hl : 0 < l.length) :
    l.getLastD d = l.getD (l.length - 1) x := by
  induction l generalizing d with
  | nil => simp at hl
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      have h1 : (a :: b :: t').getLastD d = (b :: t').getLastD a := by
        simp only [List.getLastD_eq_getLast?, List.getLast?_cons_cons]
        cases h : (b :: t').getLast? with
        | none => exact absurd h (List.getLast?_eq_none_iff.not.mpr (List.cons_ne_nil b t'))
        | some v => rfl
      rw [h1, ih a (by simp)]; simp

private lemma nat_log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right h

private lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma list_getD_append_single {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_concat_length]; rfl

/-! ## Generic Ring Straight-Line Program Core -/


/-- Generic history-based straight-line program evaluator shared by matrix and algebra SLPs,
appending each newly evaluated element to the computation history `hist`. -/
def List.evalSLPHistGen {I R : Type*} (step : List R → I → R) (hist : List R) :
    List I → List R
  | [] => hist
  | ins :: rest => evalSLPHistGen step (hist ++ [step hist ins]) rest

@[simp, grind =]
lemma List.evalSLPHistGen_nil {I R : Type*} (step : List R → I → R) (hist : List R) :
    evalSLPHistGen step hist [] = hist := rfl

@[simp, grind =]
lemma List.evalSLPHistGen_cons {I R : Type*} (step : List R → I → R) (hist : List R)
    (ins : I) (rest : List I) :
    evalSLPHistGen step hist (ins :: rest) =
      evalSLPHistGen step (hist ++ [step hist ins]) rest := rfl

@[simp, grind =]
lemma List.evalSLPHistGen_append {I R : Type*} (step : List R → I → R) (hist : List R)
    (p₁ p₂ : List I) :
    evalSLPHistGen step hist (p₁ ++ p₂) = evalSLPHistGen step (evalSLPHistGen step hist p₁) p₂ := by
  induction p₁ generalizing hist with
  | nil => rfl
  | cons ins rest ih => simp only [List.cons_append, evalSLPHistGen, ih]

private lemma List.evalSLPHistGen_length {I R : Type*} (step : List R → I → R) (hist : List R)
    (prog : List I) : (evalSLPHistGen step hist prog).length = hist.length + prog.length := by
  induction prog generalizing hist with
  | nil => simp [evalSLPHistGen]
  | cons ins rest ih =>
    simp only [evalSLPHistGen, ih, List.length_append, List.length_cons, List.length_nil]; omega

private lemma List.evalSLPHistGen_getD_prefix {I R : Type*} (step : List R → I → R) (d : R)
    (hist : List R) (prog : List I) {idx : ℕ} (hidx : idx < hist.length) :
    (evalSLPHistGen step hist prog).getD idx d = hist.getD idx d := by
  induction prog generalizing hist with
  | nil => rfl
  | cons ins rest ih =>
    rw [evalSLPHistGen, ih _ (by simp; omega), list_getD_append_left _ _ _ hidx]

/-- Generic binary powering straight-line program builder parameterized by a binary multiplication
instruction constructor `mkMul`, returning `(instructions, outputHistoryIndex)`. -/
def List.powSLPAuxGen {I : Type*} (mkMul : ℕ → ℕ → I) (oneIdx xIdx : ℕ) :
    ℕ → ℕ → List I × ℕ
  | _, 0 => ([], oneIdx) | _, 1 => ([], xIdx)
  | base, E + 2 =>
    let n := E + 2
    let (pHalf, hIdx) := powSLPAuxGen mkMul oneIdx xIdx base (n / 2)
    let sqIdx := base + pHalf.length
    if n % 2 = 0 then (pHalf ++ [mkMul hIdx hIdx], sqIdx)
    else (pHalf ++ [mkMul hIdx hIdx, mkMul sqIdx xIdx], sqIdx + 1)
termination_by _ E => E
decreasing_by omega

private lemma List.powSLPAuxGen_length_le {I : Type*} (mkMul : ℕ → ℕ → I) (oneIdx xIdx base E : ℕ) :
    (powSLPAuxGen mkMul oneIdx xIdx base E).1.length ≤ 2 * Nat.log2 E := by
  induction E using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => simp [powSLPAuxGen]
    | k + 2 =>
      rw [powSLPAuxGen]; have hrec := ih ((k + 2) / 2) (by omega)
      have hlog : Nat.log2 (k + 2) = Nat.log2 ((k + 2) / 2) + 1 := by
        rw [Nat.log2_def]; simp [show 2 ≤ k + 2 by omega]
      split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

private lemma List.powSLPAuxGen_spec {I R : Type*} [Ring R] (step : List R → I → R)
    (mkMul : ℕ → ℕ → I) (hmul : ∀ h i j, step h (mkMul i j) = h.getD i 0 * h.getD j 0)
    (x : R) {oneIdx xIdx : ℕ} (hist : List R)
    (h1lt : oneIdx < hist.length) (hxlt : xIdx < hist.length)
    (h1 : hist.getD oneIdx 0 = 1) (hx : hist.getD xIdx 0 = x) (E : ℕ) :
    let res := powSLPAuxGen mkMul oneIdx xIdx hist.length E
    let hist' := evalSLPHistGen step hist res.1
    res.2 < hist'.length ∧ hist'.getD res.2 0 = x ^ E := by
  induction E using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact ⟨by simpa [powSLPAuxGen] using h1lt, by simpa [powSLPAuxGen] using h1⟩
    | 1 => exact ⟨by simpa [powSLPAuxGen] using hxlt, by simpa [powSLPAuxGen] using hx⟩
    | k + 2 =>
      rw [powSLPAuxGen]; have hrec := ih ((k + 2) / 2) (by omega)
      set pHalf := (powSLPAuxGen mkMul oneIdx xIdx hist.length ((k + 2) / 2)).1
      set hIdx := (powSLPAuxGen mkMul oneIdx xIdx hist.length ((k + 2) / 2)).2
      set histH := evalSLPHistGen step hist pHalf
      have hlenH : histH.length = hist.length + pHalf.length :=
        evalSLPHistGen_length step hist pHalf
      have hsq : histH.getD hIdx 0 * histH.getD hIdx 0 = x ^ (2 * ((k + 2) / 2)) := by
        rw [hrec.2, ← pow_add, two_mul]
      split_ifs with hmod
      · dsimp only; rw [evalSLPHistGen_append, evalSLPHistGen, evalSLPHistGen]
        have heval : step histH (mkMul hIdx hIdx) = x ^ (k + 2) := by
          rw [hmul, hsq]; congr 1; omega
        exact ⟨by change hist.length + pHalf.length < (histH ++ _).length
                  rw [List.length_append, List.length_cons, List.length_nil, hlenH]; omega,
          by change (histH ++ _).getD (hist.length + pHalf.length) 0 = _
             rw [← hlenH, list_getD_append_single, heval]⟩
      · dsimp only; rw [evalSLPHistGen_append, evalSLPHistGen, evalSLPHistGen, evalSLPHistGen]
        have hxH : histH.getD xIdx 0 = x :=
          (evalSLPHistGen_getD_prefix step 0 hist pHalf hxlt).trans hx
        set hist1 := histH ++ [step histH (mkMul hIdx hIdx)]
        have hlen1 : hist1.length = hist.length + pHalf.length + 1 := by simp [hist1, hlenH]
        have h1_val : hist1.getD (hist.length + pHalf.length) 0 = x ^ (2 * ((k + 2) / 2)) := by
          rw [← hlenH, list_getD_append_single, hmul, hsq]
        have hx_val : hist1.getD xIdx 0 = x := by
          rw [list_getD_append_left _ _ _ (by omega : xIdx < histH.length), hxH]
        have hfinal : step hist1 (mkMul (hist.length + pHalf.length) xIdx) = x ^ (k + 2) := by
          rw [hmul, h1_val, hx_val, ← pow_succ]; congr 1; omega
        exact ⟨by change hist.length + pHalf.length + 1 < (hist1 ++ [_]).length
                  rw [List.length_append, List.length_cons, List.length_nil, hlen1]; omega,
          by change (hist1 ++ [_]).getD (hist.length + pHalf.length + 1) 0 = _
             rw [← hlen1, list_getD_append_single, hfinal]⟩


/-! ## Matrix Straight-Line Programs -/


open Papers.arxiv_2401_10497.List

/-- Elementary instructions for a straight-line program over `Matrix (Fin d) (Fin d) (ZMod m)`. -/
inductive Matrix.MatInstr (d m : ℕ) : Type
  /-- The identity matrix `1`. -/ | one
  /-- The input matrix `A`. -/ | inputMat
  /-- Sum of previously computed matrices at indices `i` and `j`. -/ | add (i j : ℕ)
  /-- Difference of previously computed matrices at indices `i` and `j`. -/ | sub (i j : ℕ)
  /-- Integer scalar multiple `c • M_i` of previously computed matrix `M_i`. -/
  | zsmul (c : ℤ) (i : ℕ)
  /-- Matrix product `M_i * M_j` of previously computed matrices. -/ | mul (i j : ℕ)
  deriving DecidableEq

/-- Evaluate a single matrix straight-line instruction given input `A` and history `hist`. -/
def Matrix.evalMatInstr {d m : ℕ} (A : Matrix (Fin d) (Fin d) (ZMod m))
    (hist : List (Matrix (Fin d) (Fin d) (ZMod m))) :
    MatInstr d m → Matrix (Fin d) (Fin d) (ZMod m)
  | .one => 1 | .inputMat => A
  | .add i j => hist.getD i 0 + hist.getD j 0 | .sub i j => hist.getD i 0 - hist.getD j 0
  | .zsmul c i => c • hist.getD i 0 | .mul i j => hist.getD i 0 * hist.getD j 0

/-- Execute a matrix straight-line program on input `A`, returning the final computed matrix
(or `1` on an empty program). -/
def Matrix.evalMatSLP {d m : ℕ} (A : Matrix (Fin d) (Fin d) (ZMod m))
    (prog : List (MatInstr d m)) : Matrix (Fin d) (Fin d) (ZMod m) :=
  (evalSLPHistGen (evalMatInstr A) [] prog).getLastD 1

lemma Matrix.evalMatSLP_def {d m : ℕ} (A : Matrix (Fin d) (Fin d) (ZMod m))
    (prog : List (MatInstr d m)) :
    evalMatSLP A prog = (evalSLPHistGen (evalMatInstr A) [] prog).getLastD 1 := rfl

/-- Number of matrix multiplication instructions in a matrix straight-line program. -/
def Matrix.mulSteps {d m : ℕ} (prog : List (MatInstr d m)) : ℕ :=
  prog.countP (fun | .mul _ _ => true | _ => false)

lemma Matrix.mulSteps_def {d m : ℕ} (prog : List (MatInstr d m)) :
    mulSteps prog = prog.countP (fun | .mul _ _ => true | _ => false) := rfl

@[simp, grind =] lemma Matrix.mulSteps_nil {d m : ℕ} :
    mulSteps ([] : List (MatInstr d m)) = 0 := rfl
@[simp, grind =] lemma Matrix.mulSteps_append {d m : ℕ} (p₁ p₂ : List (MatInstr d m)) :
    mulSteps (p₁ ++ p₂) = mulSteps p₁ + mulSteps p₂ := List.countP_append

private lemma Matrix.mulSteps_le_length {d m : ℕ} (prog : List (MatInstr d m)) :
    mulSteps prog ≤ prog.length := List.countP_le_length

/-- Matrix straight-line program computing `A ^ E` for any `A : Matrix (Fin d) (Fin d) (ZMod m)`. -/
def Matrix.matPowSLP (d m E : ℕ) : List (MatInstr d m) :=
  match E with
  | 0 => [.one] | 1 => [.inputMat]
  | E + 2 => [.one, .inputMat] ++ (powSLPAuxGen MatInstr.mul 0 1 2 (E + 2)).1

/-- Correctness of `matPowSLP`: computes `A ^ E` for every `d × d` matrix `A` over `ZMod m`. -/
theorem Matrix.evalMatSLP_matPowSLP {d m : ℕ} (A : Matrix (Fin d) (Fin d) (ZMod m)) (E : ℕ) :
    evalMatSLP A (matPowSLP d m E) = A ^ E := by
  cases E with
  | zero => simp [evalMatSLP, matPowSLP, evalSLPHistGen, evalMatInstr]
  | succ E =>
    cases E with
    | zero => simp [evalMatSLP, matPowSLP, evalSLPHistGen, evalMatInstr]
    | succ E =>
      rw [evalMatSLP, matPowSLP, evalSLPHistGen_append]
      have h0 : evalSLPHistGen (evalMatInstr A) [] [.one, .inputMat] = [1, A] := by
        simp [evalSLPHistGen, evalMatInstr]
      rw [h0]
      have hspec := powSLPAuxGen_spec (evalMatInstr A) MatInstr.mul (fun _ _ _ ↦ rfl) A [1, A]
        (oneIdx := 0) (xIdx := 1) (by simp) (by simp) (by simp) (by simp) (E + 2)
      set res := powSLPAuxGen (MatInstr.mul (d := d) (m := m)) 0 1 2 (E + 2)
      have hidx : res.2 = (evalSLPHistGen (evalMatInstr A) [1, A] res.1).length - 1 := by
        have hlen := evalSLPHistGen_length (evalMatInstr A) [1, A] res.1
        have hres : res.2 = 2 + res.1.length - 1 := by
          dsimp only [res]; rw [powSLPAuxGen]; split_ifs <;> simp; omega
        simp only [List.length_cons, List.length_nil] at hlen; omega
      have hpos : 0 < (evalSLPHistGen (evalMatInstr A) [1, A] res.1).length := by
        rw [evalSLPHistGen_length]; simp
      rw [list_getLastD_eq_getD_pred _ 0 _ hpos, ← hidx]; exact hspec.2

/-- Total instruction count bound for `matPowSLP`: at most `2 * Nat.log2 E + 3`. -/
theorem Matrix.matPowSLP_length_le (d m E : ℕ) : (matPowSLP d m E).length ≤ 2 * Nat.log2 E + 3 := by
  cases E with
  | zero => simp [matPowSLP]
  | succ E =>
    cases E with
    | zero => simp [matPowSLP]
    | succ E =>
      have hb := powSLPAuxGen_length_le (MatInstr.mul (d := d) (m := m)) 0 1 2 (E + 2)
      change ([MatInstr.one, MatInstr.inputMat] ++
        (powSLPAuxGen MatInstr.mul 0 1 2 (E + 2)).1).length ≤ 2 * Nat.log2 (E + 2) + 3
      simp only [List.length_append, List.length_cons, List.length_nil]; omega

/-- Matrix multiplication count bound for `matPowSLP`: at most `2 * Nat.log2 E + 2`. -/
theorem Matrix.mulSteps_matPowSLP_le (d m E : ℕ) :
    mulSteps (matPowSLP d m E) ≤ 2 * Nat.log2 E + 2 := by
  cases E with
  | zero => simp [matPowSLP, mulSteps]
  | succ E =>
    cases E with
    | zero => simp [matPowSLP, mulSteps]
    | succ E =>
      have hb := (mulSteps_le_length (powSLPAuxGen (MatInstr.mul (d := d) (m := m)) 0 1 2
        (E + 2)).1).trans (powSLPAuxGen_length_le MatInstr.mul 0 1 2 (E + 2))
      change mulSteps ([.one, .inputMat] ++ (powSLPAuxGen MatInstr.mul 0 1 2 (E + 2)).1) ≤
        2 * Nat.log2 (E + 2) + 2
      rw [mulSteps_append]
      have h0 : mulSteps ([.one, .inputMat] : List (MatInstr d m)) = 0 := rfl
      rw [h0]; omega

/-- Binomial sum accumulation loop for matrix fast exponentiation. -/
def Matrix.matBinomLoop (d m q bIdx : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List (MatInstr d m) × ℕ
  | _, accIdx, _, _, 0 => ([], accIdx)
  | base, accIdx, bpowIdx, curIdx, rem + 1 =>
    let step : List (MatInstr d m) :=
      [.mul bpowIdx bIdx, .zsmul (q.choose (curIdx + 1) : ℤ) base, .add accIdx (base + 1)]
    let (rest, outIdx) := matBinomLoop d m q bIdx (base + 3) (base + 2) base (curIdx + 1) rem
    (step ++ rest, outIdx)

private lemma Matrix.matBinomLoop_bounds (d m q bIdx : ℕ) :
    ∀ base accIdx bpowIdx curIdx rem,
      mulSteps (matBinomLoop d m q bIdx base accIdx bpowIdx curIdx rem).1 = rem ∧
      (matBinomLoop d m q bIdx base accIdx bpowIdx curIdx rem).1.length = 3 * rem := by
  intro base accIdx bpowIdx curIdx rem
  induction rem generalizing base accIdx bpowIdx curIdx with
  | zero => simp [matBinomLoop]
  | succ rem ih =>
    rw [matBinomLoop]; rcases ih (base + 3) (base + 2) base (curIdx + 1) with ⟨hm, hl⟩
    refine ⟨?_, ?_⟩
    · rw [mulSteps_append]
      have h1 : mulSteps ([.mul bpowIdx bIdx, .zsmul (q.choose (curIdx + 1) : ℤ) base,
        .add accIdx (base + 1)] : List (MatInstr d m)) = 1 := rfl
      rw [h1, hm]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil, hl]; omega

private lemma Matrix.matBinomLoop_spec {d m : ℕ} (A B : Matrix (Fin d) (Fin d) (ZMod m))
    (q bIdx : ℕ) :
    ∀ (rem : ℕ) (hist : List (Matrix (Fin d) (Fin d) (ZMod m))) (accIdx bpowIdx curIdx : ℕ),
      bIdx < hist.length → accIdx < hist.length → bpowIdx < hist.length →
      hist.getD bIdx 0 = B →
      hist.getD accIdx 0 = ∑ j ∈ Finset.range (curIdx + 1), (q.choose j : ℤ) • B ^ j →
      hist.getD bpowIdx 0 = B ^ curIdx →
      let res := matBinomLoop d m q bIdx hist.length accIdx bpowIdx curIdx rem
      let hist' := evalSLPHistGen (evalMatInstr A) hist res.1
      res.2 < hist'.length ∧
      hist'.getD res.2 0 = ∑ j ∈ Finset.range (curIdx + 1 + rem), (q.choose j : ℤ) • B ^ j := by
  intro rem; induction rem with
  | zero =>
    intro hist accIdx bpowIdx curIdx _ hacc _ _ haccV _
    exact ⟨hacc, by simpa [matBinomLoop, evalSLPHistGen] using haccV⟩
  | succ rem ih =>
    intro hist accIdx bpowIdx curIdx hb hacc hbp hbV haccV hbpV
    rw [matBinomLoop]
    set step : List (MatInstr d m) :=
      [.mul bpowIdx bIdx, .zsmul (q.choose (curIdx + 1) : ℤ) hist.length,
       .add accIdx (hist.length + 1)]
    set h1 := evalSLPHistGen (evalMatInstr A) hist step
    have h1_len : h1.length = hist.length + 3 := by simp [h1, step, evalSLPHistGen]
    have h1_b : h1.getD bIdx 0 = B :=
      (evalSLPHistGen_getD_prefix (evalMatInstr A) 0 hist step hb).trans hbV
    have hstep0 : evalMatInstr A hist (.mul bpowIdx bIdx) = B ^ (curIdx + 1) := by
      change hist.getD bpowIdx 0 * hist.getD bIdx 0 = B ^ (curIdx + 1); rw [hbpV, hbV, pow_succ]
    set hist1 := hist ++ [evalMatInstr A hist (.mul bpowIdx bIdx)]
    have h1_pow : hist1.getD hist.length 0 = B ^ (curIdx + 1) := by
      rw [list_getD_append_single, hstep0]
    have hstep1 : evalMatInstr A hist1 (.zsmul (q.choose (curIdx + 1) : ℤ) hist.length) =
        (q.choose (curIdx + 1) : ℤ) • B ^ (curIdx + 1) := by
      change (q.choose (curIdx + 1) : ℤ) • hist1.getD hist.length 0 = _; rw [h1_pow]
    set hist2 := hist1 ++ [evalMatInstr A hist1 (.zsmul (q.choose (curIdx + 1) : ℤ) hist.length)]
    have h2_acc : hist2.getD accIdx 0 =
        ∑ j ∈ Finset.range (curIdx + 1), (q.choose j : ℤ) • B ^ j := by
      rw [list_getD_append_left _ _ _ (by simp [hist1]; omega),
        list_getD_append_left _ _ _ hacc, haccV]
    have h2_term : hist2.getD (hist.length + 1) 0 =
        (q.choose (curIdx + 1) : ℤ) • B ^ (curIdx + 1) := by
      rw [show hist.length + 1 = hist1.length by simp [hist1], list_getD_append_single, hstep1]
    have h1_pow' : h1.getD hist.length 0 = B ^ (curIdx + 1) := by
      change (hist2 ++ [evalMatInstr A hist2 (.add accIdx (hist.length + 1))]).getD
        hist.length 0 = _
      rw [list_getD_append_left _ _ _ (by simp [hist2, hist1]),
        list_getD_append_left _ _ _ (by simp [hist1]), h1_pow]
    have h1_acc' : h1.getD (hist.length + 2) 0 =
        ∑ j ∈ Finset.range (curIdx + 2), (q.choose j : ℤ) • B ^ j := by
      change (hist2 ++ [evalMatInstr A hist2 (.add accIdx (hist.length + 1))]).getD
        (hist.length + 2) 0 = _
      rw [show hist.length + 2 = hist2.length by simp [hist2, hist1], list_getD_append_single]
      change hist2.getD accIdx 0 + hist2.getD (hist.length + 1) 0 = _
      rw [h2_acc, h2_term, ← Finset.sum_range_succ]
    have hrec := ih h1 (hist.length + 2) hist.length (curIdx + 1)
      (by omega) (by omega) (by omega) h1_b h1_acc' h1_pow'
    dsimp only; rw [evalSLPHistGen_append, ← h1_len]
    exact ⟨hrec.1, by rw [hrec.2, show curIdx + 1 + 1 + rem = curIdx + 1 + (rem + 1) by omega]⟩

/-- Fast matrix exponentiation straight-line program using the truncated binomial expansion
`A ^ n = A ^ (n % G_ord) * ∑_{i < min ell (n / G_ord + 1)} (n / G_ord).choose i •
(A ^ G_ord - 1) ^ i`. -/
def Matrix.matFastExpSLP (d m G_ord ell n : ℕ) : List (MatInstr d m) :=
  let r := n % G_ord; let q := n / G_ord
  let p0 : List (MatInstr d m) := [.one, .inputMat]
  let (pr, rIdx) := powSLPAuxGen MatInstr.mul 0 1 2 r
  let b1 := 2 + pr.length
  let (pG, gIdx) := powSLPAuxGen MatInstr.mul 0 1 b1 G_ord
  let b2 := b1 + pG.length
  let t := min ell (q + 1)
  let (pSum, sumIdx) := matBinomLoop d m q b2 (b2 + 1) 0 0 0 (t - 1)
  p0 ++ pr ++ pG ++ [.sub gIdx 0] ++ pSum ++ [.mul rIdx sumIdx]

/-- Correctness of `matFastExpSLP`: whenever `1 ≤ G_ord`, `1 ≤ ell`, and
`(A ^ G_ord - 1) ^ ell = 0`, `evalMatSLP A (matFastExpSLP d m G_ord ell n) = A ^ n`. -/
theorem Matrix.evalMatSLP_matFastExpSLP {d m : ℕ} (A : Matrix (Fin d) (Fin d) (ZMod m))
    {G_ord ell : ℕ} (hG : 1 ≤ G_ord) (hell : 1 ≤ ell) (hnilp : (A ^ G_ord - 1) ^ ell = 0)
    (n : ℕ) : evalMatSLP A (matFastExpSLP d m G_ord ell n) = A ^ n := by
  obtain ⟨G', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.pos_iff_ne_zero.mp hG)
  set G_ord := G' + 1
  set r := n % G_ord; set q := n / G_ord; set t := min ell (q + 1)
  have ht : 1 ≤ t := Nat.le_min.mpr ⟨hell, Nat.succ_le_succ (Nat.zero_le _)⟩
  rw [evalMatSLP, matFastExpSLP]; dsimp only
  rw [evalSLPHistGen_append, evalSLPHistGen_append, evalSLPHistGen_append,
    evalSLPHistGen_append, evalSLPHistGen_append]
  have h0 : evalSLPHistGen (evalMatInstr A) [] [.one, .inputMat] = [1, A] := by
    simp [evalSLPHistGen, evalMatInstr]
  rw [h0]
  set pr := (powSLPAuxGen (MatInstr.mul (d := d) (m := m)) 0 1 2 r).1
  set rIdx := (powSLPAuxGen (MatInstr.mul (d := d) (m := m)) 0 1 2 r).2
  set h1 := evalSLPHistGen (evalMatInstr A) [1, A] pr
  have hspec1 := powSLPAuxGen_spec (evalMatInstr A) MatInstr.mul (fun _ _ _ ↦ rfl) A [1, A]
    (oneIdx := 0) (xIdx := 1) (by simp) (by simp) (by simp) (by simp) r
  have hrIdx_lt : rIdx < h1.length := hspec1.1
  have h1_len : h1.length = 2 + pr.length := by simp [h1, evalSLPHistGen_length]
  have h1_one : h1.getD 0 0 = 1 :=
    (evalSLPHistGen_getD_prefix (evalMatInstr A) 0 [1, A] pr (by simp)).trans (by simp)
  have h1_a : h1.getD 1 0 = A :=
    (evalSLPHistGen_getD_prefix (evalMatInstr A) 0 [1, A] pr (by simp)).trans (by simp)
  set pG := (powSLPAuxGen (MatInstr.mul (d := d) (m := m)) 0 1 (2 + pr.length) G_ord).1
  set gIdx := (powSLPAuxGen (MatInstr.mul (d := d) (m := m)) 0 1 (2 + pr.length) G_ord).2
  set h2 := evalSLPHistGen (evalMatInstr A) h1 pG
  have hspec2 := powSLPAuxGen_spec (evalMatInstr A) MatInstr.mul (fun _ _ _ ↦ rfl) A h1
    (oneIdx := 0) (xIdx := 1) (by omega) (by omega) h1_one h1_a G_ord
  rw [h1_len] at hspec2
  have h2_len : h2.length = 2 + pr.length + pG.length := by rw [evalSLPHistGen_length, h1_len]
  have h2_one : h2.getD 0 0 = 1 :=
    (evalSLPHistGen_getD_prefix (evalMatInstr A) 0 h1 pG (by omega)).trans h1_one
  have h2_r : h2.getD rIdx 0 = A ^ r :=
    (evalSLPHistGen_getD_prefix (evalMatInstr A) 0 h1 pG hrIdx_lt).trans hspec1.2
  set B := A ^ G_ord - 1; set h3 := evalSLPHistGen (evalMatInstr A) h2 [.sub gIdx 0]
  have h3_eq : h3 = h2 ++ [B] := by
    change h2 ++ [h2.getD gIdx 0 - h2.getD 0 0] = h2 ++ [B]; rw [hspec2.2, h2_one]
  have h3_len : h3.length = 2 + pr.length + pG.length + 1 := by simp [h3_eq, h2_len]
  have h3_one : h3.getD 0 0 = 1 := by
    rw [h3_eq, list_getD_append_left _ _ _ (by omega : 0 < h2.length), h2_one]
  have h3_B : h3.getD (2 + pr.length + pG.length) 0 = B := by
    rw [h3_eq, ← h2_len, list_getD_append_single]
  have h3_r : h3.getD rIdx 0 = A ^ r := by
    rw [h3_eq, list_getD_append_left _ _ _ (by omega : rIdx < h2.length), h2_r]
  set resSum := matBinomLoop d m q (2 + pr.length + pG.length) (2 + pr.length + pG.length + 1)
    0 0 0 (t - 1)
  have hspecSum := matBinomLoop_spec A B q (2 + pr.length + pG.length) (t - 1) h3 0 0 0
    (by omega) (by omega) (by omega) h3_B (by rw [h3_one]; simp) (by rw [h3_one]; simp)
  rw [h3_len] at hspecSum
  set h4 := evalSLPHistGen (evalMatInstr A) h3 resSum.1
  have h4_r : h4.getD rIdx 0 = A ^ r :=
    (evalSLPHistGen_getD_prefix (evalMatInstr A) 0 h3 resSum.1 (by omega)).trans h3_r
  have h4_sum : h4.getD resSum.2 0 = ∑ j ∈ Finset.range t, (q.choose j : ℤ) • B ^ j := by
    have h := hspecSum.2; rw [show 0 + 1 + (t - 1) = t by omega] at h; exact h
  rw [evalSLPHistGen, evalSLPHistGen]
  have hlast : (h4 ++ [evalMatInstr A h4 (.mul rIdx resSum.2)]).getLastD 1 =
      A ^ r * ∑ j ∈ Finset.range t, (q.choose j : ℤ) • B ^ j := by
    rw [list_getLastD_eq_getD_pred _ 0 _ (by simp),
      show (h4 ++ [evalMatInstr A h4 (.mul rIdx resSum.2)]).length - 1 = h4.length by simp,
      list_getD_append_single]
    change h4.getD rIdx 0 * h4.getD resSum.2 0 = _; rw [h4_r, h4_sum]
  rw [hlast]
  have hbinom : (A ^ G_ord) ^ q = ∑ j ∈ Finset.range t, (q.choose j : ℤ) • B ^ j := by
    have hsplit : A ^ G_ord = B + 1 := by simp [B]
    rw [hsplit, (Commute.one_right B).add_pow q]
    have hsum_eq : ∑ j ∈ Finset.range (q + 1), B ^ j * 1 ^ (q - j) * (q.choose j : _) =
        ∑ j ∈ Finset.range (q + 1), (q.choose j : ℤ) • B ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, ← nsmul_eq_mul', natCast_zsmul]
    rw [hsum_eq]; symm
    refine Finset.sum_subset (Finset.range_mono (Nat.min_le_right _ _)) fun j hj hjnot ↦ ?_
    rw [Finset.mem_range] at hj hjnot; have hjge : ell ≤ j := by omega
    have hBj : B ^ j = 0 := by rw [← Nat.add_sub_of_le hjge, pow_add, hnilp, zero_mul]
    rw [hBj, smul_zero]
  rw [← hbinom, ← pow_mul, ← pow_add]; congr 1
  have hdiv : G_ord * q + r = n := Nat.div_add_mod n G_ord
  omega

/-- Matrix multiplication count bound for `matFastExpSLP`: at most `4 * Nat.log2 G_ord + ell + 6`
when `1 ≤ G_ord`. -/
theorem Matrix.mulSteps_matFastExpSLP_le (d m G_ord ell n : ℕ) (hG : 1 ≤ G_ord) :
    mulSteps (matFastExpSLP d m G_ord ell n) ≤ 4 * Nat.log2 G_ord + ell + 6 := by
  have h1m := (mulSteps_le_length (powSLPAuxGen (MatInstr.mul (d := d) (m := m)) 0 1 2
    (n % G_ord)).1).trans (powSLPAuxGen_length_le MatInstr.mul 0 1 2 (n % G_ord))
  have h2m := (mulSteps_le_length (powSLPAuxGen (MatInstr.mul (d := d) (m := m)) 0 1
    (2 + (powSLPAuxGen (MatInstr.mul (d := d) (m := m)) 0 1 2 (n % G_ord)).1.length) G_ord).1).trans
    (powSLPAuxGen_length_le MatInstr.mul 0 1 _ G_ord)
  have hsm := (matBinomLoop_bounds d m (n / G_ord)
    (2 + (powSLPAuxGen (MatInstr.mul (d := d) (m := m)) 0 1 2 (n % G_ord)).1.length +
      (powSLPAuxGen (MatInstr.mul (d := d) (m := m)) 0 1
        (2 + (powSLPAuxGen (MatInstr.mul (d := d) (m := m)) 0 1 2 (n % G_ord)).1.length)
        G_ord).1.length)
    (2 + (powSLPAuxGen (MatInstr.mul (d := d) (m := m)) 0 1 2 (n % G_ord)).1.length +
      (powSLPAuxGen (MatInstr.mul (d := d) (m := m)) 0 1
        (2 + (powSLPAuxGen (MatInstr.mul (d := d) (m := m)) 0 1 2 (n % G_ord)).1.length)
        G_ord).1.length + 1)
    0 0 0 (min ell (n / G_ord + 1) - 1)).1
  have hlogr : Nat.log2 (n % G_ord) ≤ Nat.log2 G_ord :=
    nat_log2_mono (le_of_lt (Nat.mod_lt n (by omega)))
  have ht_le : min ell (n / G_ord + 1) ≤ ell := Nat.min_le_left _ _
  simp only [matFastExpSLP, mulSteps_append]
  have hm0 : mulSteps ([.one, .inputMat] : List (MatInstr d m)) = 0 := rfl
  have hmSub : ∀ i, mulSteps ([.sub i 0] : List (MatInstr d m)) = 0 := fun _ ↦ rfl
  have hmMul : ∀ i j, mulSteps ([.mul i j] : List (MatInstr d m)) = 1 := fun _ _ ↦ rfl
  rw [hm0, hmSub, hmMul]; omega

/-- Total instruction count bound for `matFastExpSLP`: at most `4 * Nat.log2 G_ord + 4 * ell + 10`
when `1 ≤ G_ord`. -/
theorem Matrix.matFastExpSLP_length_le (d m G_ord ell n : ℕ) (hG : 1 ≤ G_ord) :
    (matFastExpSLP d m G_ord ell n).length ≤ 4 * Nat.log2 G_ord + 4 * ell + 10 := by
  have h1l := powSLPAuxGen_length_le (MatInstr.mul (d := d) (m := m)) 0 1 2 (n % G_ord)
  have h2l := powSLPAuxGen_length_le (MatInstr.mul (d := d) (m := m)) 0 1
    (2 + (powSLPAuxGen (MatInstr.mul (d := d) (m := m)) 0 1 2 (n % G_ord)).1.length) G_ord
  have hsl := (matBinomLoop_bounds d m (n / G_ord)
    (2 + (powSLPAuxGen (MatInstr.mul (d := d) (m := m)) 0 1 2 (n % G_ord)).1.length +
      (powSLPAuxGen (MatInstr.mul (d := d) (m := m)) 0 1
        (2 + (powSLPAuxGen (MatInstr.mul (d := d) (m := m)) 0 1 2 (n % G_ord)).1.length)
        G_ord).1.length)
    (2 + (powSLPAuxGen (MatInstr.mul (d := d) (m := m)) 0 1 2 (n % G_ord)).1.length +
      (powSLPAuxGen (MatInstr.mul (d := d) (m := m)) 0 1
        (2 + (powSLPAuxGen (MatInstr.mul (d := d) (m := m)) 0 1 2 (n % G_ord)).1.length)
        G_ord).1.length + 1)
    0 0 0 (min ell (n / G_ord + 1) - 1)).2
  have hlogr : Nat.log2 (n % G_ord) ≤ Nat.log2 G_ord :=
    nat_log2_mono (le_of_lt (Nat.mod_lt n (by omega)))
  have ht_le : min ell (n / G_ord + 1) ≤ ell := Nat.min_le_left _ _
  simp only [matFastExpSLP, List.length_append, List.length_cons, List.length_nil]; omega


/-! ## Algebra Straight-Line Programs -/


open Papers.arxiv_2401_10497.List

/-- Elementary instructions for a straight-line program over an `R₀`-algebra `R`. -/
inductive Algebra.AlgInstr (R₀ : Type*) : Type _
  /-- The zero element `0`. -/ | zero
  /-- The identity element `1`. -/ | one
  /-- The input element `x`. -/ | inputX
  /-- The algebra scalar image `algebraMap R₀ R c`. -/ | scalar (c : R₀)
  /-- Sum of previously computed elements at indices `i` and `j`. -/ | add (i j : ℕ)
  /-- Difference of previously computed elements at indices `i` and `j`. -/ | sub (i j : ℕ)
  /-- Product of previously computed elements at indices `i` and `j`. -/ | mul (i j : ℕ)

/-- Evaluate a single algebra straight-line instruction given input `x` and history `hist`. -/
def Algebra.evalAlgInstr {R₀ R : Type*} [CommSemiring R₀] [Ring R] [Algebra R₀ R]
    (x : R) (hist : List R) : AlgInstr R₀ → R
  | .zero => 0 | .one => 1 | .inputX => x | .scalar c => algebraMap R₀ R c
  | .add i j => hist.getD i 0 + hist.getD j 0 | .sub i j => hist.getD i 0 - hist.getD j 0
  | .mul i j => hist.getD i 0 * hist.getD j 0

/-- Execute an algebra straight-line program on input `x`, returning the final computed element
(or `1` on an empty program). -/
def Algebra.evalAlgSLP {R₀ R : Type*} [CommSemiring R₀] [Ring R] [Algebra R₀ R]
    (x : R) (prog : List (AlgInstr R₀)) : R :=
  (evalSLPHistGen (evalAlgInstr (R₀ := R₀) x) [] prog).getLastD 1

lemma Algebra.evalAlgSLP_def {R₀ R : Type*} [CommSemiring R₀] [Ring R] [Algebra R₀ R]
    (x : R) (prog : List (AlgInstr R₀)) :
    evalAlgSLP x prog = (evalSLPHistGen (evalAlgInstr (R₀ := R₀) x) [] prog).getLastD 1 := rfl

/-- Binomial sum accumulation loop for algebra fast exponentiation over `ZMod (p ^ k)`. -/
def Algebra.algBinomLoop (p k M bIdx : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → List (AlgInstr (ZMod (p ^ k))) × ℕ
  | _, accIdx, _, _, 0 => ([], accIdx)
  | base, accIdx, bpowIdx, curIdx, rem + 1 =>
    let step : List (AlgInstr (ZMod (p ^ k))) :=
      [.mul bpowIdx bIdx, .scalar ((M.choose (curIdx + 1) : ℕ) : ZMod (p ^ k)),
       .mul (base + 1) base, .add accIdx (base + 2)]
    let (rest, outIdx) := algBinomLoop p k M bIdx (base + 4) (base + 3) base (curIdx + 1) rem
    (step ++ rest, outIdx)

private lemma Algebra.algBinomLoop_length (p k M bIdx : ℕ) :
    ∀ base accIdx bpowIdx curIdx rem,
      (algBinomLoop p k M bIdx base accIdx bpowIdx curIdx rem).1.length = 4 * rem := by
  intro base accIdx bpowIdx curIdx rem
  induction rem generalizing base accIdx bpowIdx curIdx with
  | zero => simp [algBinomLoop]
  | succ rem ih =>
    rw [algBinomLoop]; simp only [List.length_append, List.length_cons, List.length_nil, ih]; omega

private lemma Algebra.algBinomLoop_spec {p k : ℕ} {R : Type*} [Ring R] [Algebra (ZMod (p ^ k)) R]
    (x b : R) (M bIdx : ℕ) :
    ∀ (rem : ℕ) (hist : List R) (accIdx bpowIdx curIdx : ℕ),
      bIdx < hist.length → accIdx < hist.length → bpowIdx < hist.length →
      hist.getD bIdx 0 = b →
      hist.getD accIdx 0 =
        ∑ j ∈ Finset.range (curIdx + 1),
          algebraMap (ZMod (p ^ k)) R (M.choose j : ZMod (p ^ k)) * b ^ j →
      hist.getD bpowIdx 0 = b ^ curIdx →
      let res := algBinomLoop p k M bIdx hist.length accIdx bpowIdx curIdx rem
      let hist' := evalSLPHistGen (evalAlgInstr (R₀ := ZMod (p ^ k)) x) hist res.1
      res.2 < hist'.length ∧
      hist'.getD res.2 0 =
        ∑ j ∈ Finset.range (curIdx + 1 + rem),
          algebraMap (ZMod (p ^ k)) R (M.choose j : ZMod (p ^ k)) * b ^ j := by
  intro rem; induction rem with
  | zero =>
    intro hist accIdx bpowIdx curIdx _ hacc _ _ haccV _
    exact ⟨hacc, by simpa [algBinomLoop, evalSLPHistGen] using haccV⟩
  | succ rem ih =>
    intro hist accIdx bpowIdx curIdx hb hacc hbp hbV haccV hbpV
    rw [algBinomLoop]
    set step : List (AlgInstr (ZMod (p ^ k))) :=
      [.mul bpowIdx bIdx, .scalar ((M.choose (curIdx + 1) : ℕ) : ZMod (p ^ k)),
       .mul (hist.length + 1) hist.length, .add accIdx (hist.length + 2)]
    set h1 := evalSLPHistGen (evalAlgInstr (R₀ := ZMod (p ^ k)) x) hist step
    have h1_len : h1.length = hist.length + 4 := by simp [h1, step, evalSLPHistGen]
    have h1_b : h1.getD bIdx 0 = b :=
      (evalSLPHistGen_getD_prefix (evalAlgInstr (R₀ := ZMod (p ^ k)) x) 0 hist step hb).trans hbV
    have hstep0 : evalAlgInstr (R₀ := ZMod (p ^ k)) x hist (.mul bpowIdx bIdx) =
        b ^ (curIdx + 1) := by
      change hist.getD bpowIdx 0 * hist.getD bIdx 0 = b ^ (curIdx + 1); rw [hbpV, hbV, pow_succ]
    set l1 := hist ++ [b ^ (curIdx + 1)]
    set cVal := algebraMap (ZMod (p ^ k)) R (M.choose (curIdx + 1) : ZMod (p ^ k))
    set l2 := l1 ++ [cVal]; set l3 := l2 ++ [cVal * b ^ (curIdx + 1)]
    have h1_eq : h1 = l3 ++ [hist.getD accIdx 0 + cVal * b ^ (curIdx + 1)] := by
      have hl1 : l1.getD hist.length 0 = b ^ (curIdx + 1) := list_getD_append_single _ _ _
      have hl2_sc : l2.getD (hist.length + 1) 0 = cVal := by
        rw [show hist.length + 1 = l1.length by simp [l1], list_getD_append_single]
      have hl2_pow : l2.getD hist.length 0 = b ^ (curIdx + 1) := by
        rw [list_getD_append_left _ _ _ (by simp [l1]), hl1]
      have hl3_acc : l3.getD accIdx 0 = hist.getD accIdx 0 := by
        rw [list_getD_append_left _ _ _ (by simp [l2, l1]; omega),
          list_getD_append_left _ _ _ (by simp [l1]; omega), list_getD_append_left _ _ _ hacc]
      have hl3_term : l3.getD (hist.length + 2) 0 = cVal * b ^ (curIdx + 1) := by
        rw [show hist.length + 2 = l2.length by simp [l2, l1], list_getD_append_single]
      simp only [h1, step, evalSLPHistGen, hstep0]
      change (((l1 ++ [cVal]) ++ [l2.getD (hist.length + 1) 0 * l2.getD hist.length 0]) ++
        [(l2 ++ [l2.getD (hist.length + 1) 0 * l2.getD hist.length 0]).getD accIdx 0 +
          (l2 ++ [l2.getD (hist.length + 1) 0 * l2.getD hist.length 0]).getD
            (hist.length + 2) 0]) = _
      rw [hl2_sc, hl2_pow]; change l3 ++ [l3.getD accIdx 0 + l3.getD (hist.length + 2) 0] = _
      rw [hl3_acc, hl3_term]
    have h1_pow : h1.getD hist.length 0 = b ^ (curIdx + 1) := by
      rw [h1_eq, list_getD_append_left _ _ _ (by simp [l3, l2, l1]),
        list_getD_append_left _ _ _ (by simp [l2, l1]),
        list_getD_append_left _ _ _ (by simp [l1]), list_getD_append_single]
    have h1_acc : h1.getD (hist.length + 3) 0 =
        ∑ j ∈ Finset.range (curIdx + 2),
          algebraMap (ZMod (p ^ k)) R (M.choose j : ZMod (p ^ k)) * b ^ j := by
      rw [h1_eq, show hist.length + 3 = l3.length by simp [l3, l2, l1], list_getD_append_single,
        haccV, ← Finset.sum_range_succ]
    have hrec := ih h1 (hist.length + 3) hist.length (curIdx + 1)
      (by omega) (by omega) (by omega) h1_b h1_acc h1_pow
    dsimp only; rw [evalSLPHistGen_append, ← h1_len]
    exact ⟨hrec.1, by rw [hrec.2, show curIdx + 1 + 1 + rem = curIdx + 1 + (rem + 1) by omega]⟩

/-- Fast exponentiation straight-line program over `ZMod (p ^ k)`-algebras. Handles `k = 0`,
`N < k` (via binary powering), and `1 ≤ k ≤ N` (via `N = M * (cardF - 1) + r` with
`k ≤ r < k + cardF - 1` and the `k`-term binomial expansion of
`(1 + (x ^ (cardF - 1) - 1)) ^ M`). -/
def Algebra.algFastExpSLP (p k cardF N : ℕ) : List (AlgInstr (ZMod (p ^ k))) :=
  if k = 0 then [.zero]
  else if N < k then
    match N with
    | 0 => [.one] | 1 => [.inputX]
    | n + 2 => [.one, .inputX] ++ (powSLPAuxGen AlgInstr.mul 0 1 2 (n + 2)).1
  else
    let dF := cardF - 1; let r₀ := (N - k) % dF; let M := (N - k) / dF; let r := k + r₀
    let p0 : List (AlgInstr (ZMod (p ^ k))) := [.one, .inputX]
    let (pr, rIdx) := powSLPAuxGen AlgInstr.mul 0 1 2 r
    let b1 := 2 + pr.length
    let (pD, dIdx) := powSLPAuxGen AlgInstr.mul 0 1 b1 dF
    let b2 := b1 + pD.length
    let (pSum, sumIdx) := algBinomLoop p k M b2 (b2 + 1) 0 0 0 (k - 1)
    p0 ++ pr ++ pD ++ [.sub dIdx 0] ++ pSum ++ [.mul rIdx sumIdx]

/-- Correctness of `algFastExpSLP`: for any commutative `ZMod (p ^ k)`-algebra `R` (with `k = 0`
or `2 ≤ cardF`) and any `x : R` such that either `(x ^ (cardF - 1) - 1) ^ k = 0` or `x ^ k = 0`,
`evalAlgSLP x (algFastExpSLP p k cardF N) = x ^ N`. -/
theorem Algebra.evalAlgSLP_algFastExpSLP {p k cardF N : ℕ} {R : Type*} [CommRing R]
    [Algebra (ZMod (p ^ k)) R] (hkF : k = 0 ∨ 2 ≤ cardF) (x : R)
    (hx : (x ^ (cardF - 1) - 1) ^ k = 0 ∨ x ^ k = 0) :
    evalAlgSLP x (algFastExpSLP p k cardF N) = x ^ N := by
  unfold algFastExpSLP; by_cases hk0 : k = 0
  · subst hk0
    have h10 : (1 : R) = 0 := by
      have hsub : (1 : ZMod (p ^ 0)) = 0 := by
        have h : (1 : ZMod 1) = 0 := Subsingleton.elim _ _; exact h
      rw [← map_one (algebraMap (ZMod (p ^ 0)) R), hsub, map_zero]
    have hR0 : ∀ y : R, y = 0 := fun y ↦ by rw [← mul_one y, h10, mul_zero]
    simp only [↓reduceIte, evalAlgSLP, evalSLPHistGen, evalAlgInstr, List.nil_append,
      List.getLastD_cons]
    exact (hR0 (x ^ N)).symm
  · simp only [hk0, ↓reduceIte]; have hcard : 2 ≤ cardF := hkF.resolve_left hk0
    by_cases hNk : N < k
    · simp only [hNk, ↓reduceIte]
      cases N with
      | zero => simp [evalAlgSLP, evalSLPHistGen, evalAlgInstr]
      | succ N =>
        cases N with
        | zero => simp [evalAlgSLP, evalSLPHistGen, evalAlgInstr]
        | succ N =>
          rw [evalAlgSLP, evalSLPHistGen_append]
          have h0 : evalSLPHistGen (evalAlgInstr (R₀ := ZMod (p ^ k)) x) [] [.one, .inputX] =
              [1, x] := by simp [evalSLPHistGen, evalAlgInstr]
          rw [h0]
          have hspec := powSLPAuxGen_spec (evalAlgInstr (R₀ := ZMod (p ^ k)) x) AlgInstr.mul
            (fun _ _ _ ↦ rfl) x [1, x] (oneIdx := 0) (xIdx := 1)
            (by simp) (by simp) (by simp) (by simp) (N + 2)
          set res := powSLPAuxGen (AlgInstr.mul (R₀ := ZMod (p ^ k))) 0 1 2 (N + 2)
          have hidx : res.2 =
              (evalSLPHistGen (evalAlgInstr (R₀ := ZMod (p ^ k)) x) [1, x] res.1).length - 1 := by
            have hlen := evalSLPHistGen_length (evalAlgInstr (R₀ := ZMod (p ^ k)) x) [1, x] res.1
            have hres : res.2 = 2 + res.1.length - 1 := by
              dsimp only [res]; rw [powSLPAuxGen]; split_ifs <;> simp; omega
            simp only [List.length_cons, List.length_nil] at hlen; omega
          have hpos : 0 <
              (evalSLPHistGen (evalAlgInstr (R₀ := ZMod (p ^ k)) x) [1, x] res.1).length := by
            rw [evalSLPHistGen_length]; simp
          rw [list_getLastD_eq_getD_pred _ 0 _ hpos, ← hidx]; exact hspec.2
    · simp only [hNk, ↓reduceIte]
      set dF := cardF - 1; set r₀ := (N - k) % dF; set M := (N - k) / dF; set r := k + r₀
      rw [evalAlgSLP, evalSLPHistGen_append, evalSLPHistGen_append, evalSLPHistGen_append,
        evalSLPHistGen_append, evalSLPHistGen_append]
      have h0 : evalSLPHistGen (evalAlgInstr (R₀ := ZMod (p ^ k)) x) [] [.one, .inputX] =
          [1, x] := by simp [evalSLPHistGen, evalAlgInstr]
      rw [h0]
      set pr := (powSLPAuxGen (AlgInstr.mul (R₀ := ZMod (p ^ k))) 0 1 2 r).1
      set rIdx := (powSLPAuxGen (AlgInstr.mul (R₀ := ZMod (p ^ k))) 0 1 2 r).2
      set h1 := evalSLPHistGen (evalAlgInstr (R₀ := ZMod (p ^ k)) x) [1, x] pr
      have hspec1 := powSLPAuxGen_spec (evalAlgInstr (R₀ := ZMod (p ^ k)) x) AlgInstr.mul
        (fun _ _ _ ↦ rfl) x [1, x] (oneIdx := 0) (xIdx := 1)
        (by simp) (by simp) (by simp) (by simp) r
      have hrIdx_lt : rIdx < h1.length := hspec1.1
      have h1_len : h1.length = 2 + pr.length := by simp [h1, evalSLPHistGen_length]
      have h1_one : h1.getD 0 0 = 1 :=
        (evalSLPHistGen_getD_prefix (evalAlgInstr (R₀ := ZMod (p ^ k)) x) 0 [1, x] pr
          (by simp)).trans (by simp)
      have h1_x : h1.getD 1 0 = x :=
        (evalSLPHistGen_getD_prefix (evalAlgInstr (R₀ := ZMod (p ^ k)) x) 0 [1, x] pr
          (by simp)).trans (by simp)
      set pD := (powSLPAuxGen (AlgInstr.mul (R₀ := ZMod (p ^ k))) 0 1 (2 + pr.length) dF).1
      set dIdx := (powSLPAuxGen (AlgInstr.mul (R₀ := ZMod (p ^ k))) 0 1 (2 + pr.length) dF).2
      set h2 := evalSLPHistGen (evalAlgInstr (R₀ := ZMod (p ^ k)) x) h1 pD
      have hspec2 := powSLPAuxGen_spec (evalAlgInstr (R₀ := ZMod (p ^ k)) x) AlgInstr.mul
        (fun _ _ _ ↦ rfl) x h1 (oneIdx := 0) (xIdx := 1) (by omega) (by omega) h1_one h1_x dF
      rw [h1_len] at hspec2
      have h2_len : h2.length = 2 + pr.length + pD.length := by rw [evalSLPHistGen_length, h1_len]
      have h2_one : h2.getD 0 0 = 1 :=
        (evalSLPHistGen_getD_prefix (evalAlgInstr (R₀ := ZMod (p ^ k)) x) 0 h1 pD
          (by omega)).trans h1_one
      have h2_r : h2.getD rIdx 0 = x ^ r :=
        (evalSLPHistGen_getD_prefix (evalAlgInstr (R₀ := ZMod (p ^ k)) x) 0 h1 pD
          hrIdx_lt).trans hspec1.2
      set b := x ^ dF - 1
      set h3 := evalSLPHistGen (evalAlgInstr (R₀ := ZMod (p ^ k)) x) h2 [.sub dIdx 0]
      have h3_eq : h3 = h2 ++ [b] := by
        change h2 ++ [h2.getD dIdx 0 - h2.getD 0 0] = h2 ++ [b]; rw [hspec2.2, h2_one]
      have h3_len : h3.length = 2 + pr.length + pD.length + 1 := by simp [h3_eq, h2_len]
      have h3_one : h3.getD 0 0 = 1 := by
        rw [h3_eq, list_getD_append_left _ _ _ (by omega : 0 < h2.length), h2_one]
      have h3_b : h3.getD (2 + pr.length + pD.length) 0 = b := by
        rw [h3_eq, ← h2_len, list_getD_append_single]
      have h3_r : h3.getD rIdx 0 = x ^ r := by
        rw [h3_eq, list_getD_append_left _ _ _ (by omega : rIdx < h2.length), h2_r]
      set resSum := algBinomLoop p k M (2 + pr.length + pD.length)
        (2 + pr.length + pD.length + 1) 0 0 0 (k - 1)
      have hspecSum := algBinomLoop_spec (p := p) (k := k) x b M
        (2 + pr.length + pD.length) (k - 1) h3 0 0 0
        (by omega) (by omega) (by omega) h3_b (by rw [h3_one]; simp) (by rw [h3_one]; simp)
      rw [h3_len] at hspecSum
      set h4 := evalSLPHistGen (evalAlgInstr (R₀ := ZMod (p ^ k)) x) h3 resSum.1
      have h4_r : h4.getD rIdx 0 = x ^ r :=
        (evalSLPHistGen_getD_prefix (evalAlgInstr (R₀ := ZMod (p ^ k)) x) 0 h3 resSum.1
          (by omega)).trans h3_r
      have h4_sum : h4.getD resSum.2 0 =
          ∑ j ∈ Finset.range k,
            algebraMap (ZMod (p ^ k)) R (M.choose j : ZMod (p ^ k)) * b ^ j := by
        have h := hspecSum.2; rw [show 0 + 1 + (k - 1) = k by omega] at h; exact h
      rw [evalSLPHistGen, evalSLPHistGen]
      have hlast : (h4 ++ [evalAlgInstr (R₀ := ZMod (p ^ k)) x h4 (.mul rIdx resSum.2)]).getLastD
          1 = x ^ r * ∑ j ∈ Finset.range k,
            algebraMap (ZMod (p ^ k)) R (M.choose j : ZMod (p ^ k)) * b ^ j := by
        rw [list_getLastD_eq_getD_pred _ 0 _ (by simp),
          show (h4 ++ [evalAlgInstr (R₀ := ZMod (p ^ k)) x h4 (.mul rIdx resSum.2)]).length - 1 =
            h4.length by simp, list_getD_append_single]
        change h4.getD rIdx 0 * h4.getD resSum.2 0 = _; rw [h4_r, h4_sum]
      rw [hlast]
      have hN_eq : N = r + dF * M := by
        have hdiv : dF * M + r₀ = N - k := Nat.div_add_mod (N - k) dF
        omega
      rcases hx with hbnilp | hxnilp
      · have hbinom : (x ^ dF) ^ M =
            ∑ j ∈ Finset.range k,
              algebraMap (ZMod (p ^ k)) R (M.choose j : ZMod (p ^ k)) * b ^ j := by
          have hsplit : x ^ dF = b + 1 := by simp [b]
          rw [hsplit, add_pow]
          have hcast : ∀ j, b ^ j * 1 ^ (M - j) * (M.choose j : R) =
              algebraMap (ZMod (p ^ k)) R (M.choose j : ZMod (p ^ k)) * b ^ j := by
            intro j; rw [one_pow, mul_one, map_natCast, mul_comm]
          simp_rw [hcast]
          by_cases hkM : k ≤ M + 1
          · symm; refine Finset.sum_subset (Finset.range_mono hkM) fun j hj hjnot ↦ ?_
            rw [Finset.mem_range] at hj hjnot; have hjge : k ≤ j := by omega
            have hbj : b ^ j = 0 := by rw [← Nat.add_sub_of_le hjge, pow_add, hbnilp, zero_mul]
            rw [hbj, mul_zero]
          · refine Finset.sum_subset (Finset.range_mono (by omega : M + 1 ≤ k)) fun j hj hjnot ↦ ?_
            rw [Finset.mem_range] at hj hjnot
            rw [Nat.choose_eq_zero_of_lt (by omega : M < j), Nat.cast_zero, map_zero, zero_mul]
        rw [← hbinom, ← pow_mul, ← pow_add, ← hN_eq]
      · have hxr : x ^ r = 0 := by rw [show r = k + r₀ from rfl, pow_add, hxnilp, zero_mul]
        rw [hxr, zero_mul, hN_eq, pow_add, hxr, zero_mul]

/-- Total instruction count bound for `algFastExpSLP`: at most
`10 * k + 10 * Nat.log2 cardF + 20` whenever `k = 0` or `2 ≤ cardF`. -/
theorem Algebra.algFastExpSLP_length_le (p k cardF N : ℕ) (hkF : k = 0 ∨ 2 ≤ cardF) :
    (algFastExpSLP p k cardF N).length ≤ 10 * k + 10 * Nat.log2 cardF + 20 := by
  unfold algFastExpSLP; by_cases hk0 : k = 0
  · simp [hk0]
  · simp only [hk0, ↓reduceIte]; have hcard : 2 ≤ cardF := hkF.resolve_left hk0
    by_cases hNk : N < k
    · simp only [hNk, ↓reduceIte]
      cases N with
      | zero => simp
      | succ N =>
        cases N with
        | zero => simp
        | succ N =>
          have h1l := powSLPAuxGen_length_le (AlgInstr.mul (R₀ := ZMod (p ^ k))) 0 1 2 (N + 2)
          have hlogN : Nat.log2 (N + 2) ≤ N + 2 := Nat.log2_le_self _
          simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · simp only [hNk, ↓reduceIte]
      set dF := cardF - 1; set r₀ := (N - k) % dF; set M := (N - k) / dF; set r := k + r₀
      have h1l := powSLPAuxGen_length_le (AlgInstr.mul (R₀ := ZMod (p ^ k))) 0 1 2 r
      set pr := (powSLPAuxGen (AlgInstr.mul (R₀ := ZMod (p ^ k))) 0 1 2 r).1
      have h2l := powSLPAuxGen_length_le (AlgInstr.mul (R₀ := ZMod (p ^ k))) 0 1
        (2 + pr.length) dF
      set pD := (powSLPAuxGen (AlgInstr.mul (R₀ := ZMod (p ^ k))) 0 1 (2 + pr.length) dF).1
      have hsl := algBinomLoop_length p k M (2 + pr.length + pD.length)
        (2 + pr.length + pD.length + 1) 0 0 0 (k - 1)
      have hlogd : Nat.log2 dF ≤ Nat.log2 cardF := nat_log2_mono (Nat.sub_le _ _)
      have hlogr : Nat.log2 r ≤ k + Nat.log2 cardF + 1 := by
        have hdpos : 0 < dF := by omega
        have hr0lt : r₀ < cardF := lt_of_lt_of_le (Nat.mod_lt _ hdpos) (Nat.sub_le _ _)
        have hpow : r < 2 ^ (k + Nat.log2 cardF + 1) := by
          have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
          have hc_lt : cardF < 2 ^ (Nat.log2 cardF + 1) := by
            cases cardF with | zero => omega | succ m => exact Nat.lt_log2_self
          have h1' : 2 ^ k ≤ 2 ^ (k + Nat.log2 cardF) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have h2' : 2 ^ (Nat.log2 cardF + 1) ≤ 2 ^ (k + Nat.log2 cardF) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have h3' : 2 ^ (k + Nat.log2 cardF + 1) =
              2 ^ (k + Nat.log2 cardF) + 2 ^ (k + Nat.log2 cardF) := by
            rw [pow_succ, mul_two]
          omega
        by_cases hr0 : r = 0
        · simp [hr0]
        · have : Nat.log2 r < k + Nat.log2 cardF + 1 := (Nat.log2_lt hr0).mpr hpow; omega
      simp only [List.length_append, List.length_cons, List.length_nil]; omega




end Papers.arxiv_2401_10497

end
