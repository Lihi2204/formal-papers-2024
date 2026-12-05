module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nis Meinert, "Walking Your Frog Fast in 4
   LoC", arXiv:2404.05708, https://arxiv.org/abs/2404.05708. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Vector.Basic

/-!
# Scan and Fold Operators (Appendix A)

Formalization of the left scan (`\`) and left fold (`/`) operators from Appendix A
(Algorithms `alg:scan` and `alg:fold`, `main.tex:480-519`) of Nis Meinert,
*Walking Your Frog Fast in 4 LoC* (`arXiv:2404.05708`).

## Main definitions

* `Papers.arxiv_2404_05708.scan`: heterogeneous left scan prepending the initial accumulator
  (Algorithm `alg:scan`, two-argument form).
* `Papers.arxiv_2404_05708.scan₁`: homogeneous left scan initialized with the first entry
  (Algorithm `alg:scan`, one-argument form).
* `Papers.arxiv_2404_05708.fold`: heterogeneous left fold
  (Algorithm `alg:fold`, two-argument form).
* `Papers.arxiv_2404_05708.fold₁`: homogeneous left fold initialized with the first entry
  (Algorithm `alg:fold`, one-argument form).

## Main results

* `scan_zero`, `scan_succ`, `scan_last`: defining boundary and step equations for `scan`,
  and agreement of its final entry with `fold`.
* `scan₁_zero`, `scan₁_succ`: defining equations for `scan₁`.
* `fold_zero`, `fold_succ`, `fold₁_eq_fold`: defining equations for `fold` and `fold₁`.
* `ofFn_scan`, `fold_eq_list_foldl`: equivalence with `List.scanl` and `List.foldl`.
-/

public section

namespace Papers.arxiv_2404_05708

/-- Heterogeneous left scan operator `f\(t₀, x)` from Algorithm `alg:scan` (`main.tex:480-494`).
Given `f : β → α → β`, initial value `t₀ : β`, and sequence `x : Fin n → α`, returns the sequence
`y : Fin (n + 1) → β` with `y 0 = t₀` and `y (i + 1) = f (y i) (x i)`. -/
def scan {α β : Type*} (f : β → α → β) : {n : ℕ} → β → (Fin n → α) → (Fin (n + 1) → β)
  | 0, t₀, _ => fun _ ↦ t₀
  | _ + 1, t₀, x => Fin.cons t₀ (scan f (f t₀ (x 0)) (Fin.tail x))

/-- Homogeneous left scan operator `f\(x)` from Algorithm `alg:scan` (`main.tex:496-498`),
using the first entry `x 0` as initial value and scanning over `Fin.tail x`. -/
def scan₁ {α : Type*} {n : ℕ} (f : α → α → α) (x : Fin (n + 1) → α) : Fin (n + 1) → α :=
  scan f (x 0) (Fin.tail x)

/-- Heterogeneous left fold operator `f/(t₀, x)` from Algorithm `alg:fold` (`main.tex:506-513`).
Given `f : β → α → β`, initial value `t₀ : β`, and sequence `x : Fin n → α`, iterates
`t ↦ f t (x i)` for `i = 0, ..., n - 1`. -/
def fold {α β : Type*} (f : β → α → β) : {n : ℕ} → β → (Fin n → α) → β
  | 0, t₀, _ => t₀
  | _ + 1, t₀, x => fold f (f t₀ (x 0)) (Fin.tail x)

/-- Homogeneous left fold operator `f/(x)` from Algorithm `alg:fold` (`main.tex:515-517`),
using the first entry `x 0` as initial value and folding over `Fin.tail x`. -/
def fold₁ {α : Type*} {n : ℕ} (f : α → α → α) (x : Fin (n + 1) → α) : α :=
  fold f (x 0) (Fin.tail x)

/-- The initial entry of `scan f t₀ x` equals `t₀`. -/
@[simp]
theorem scan_zero {α β : Type*} (f : β → α → β) {n : ℕ} (t₀ : β) (x : Fin n → α) :
    scan f t₀ x 0 = t₀ := by
  cases n <;> rfl

/-- Step recurrence for `scan`: entry `i.succ` applies `f` to entry `i.castSucc` and `x i`. -/
@[simp]
theorem scan_succ {α β : Type*} (f : β → α → β) :
    ∀ {n : ℕ} (t₀ : β) (x : Fin n → α) (i : Fin n),
      scan f t₀ x i.succ = f (scan f t₀ x i.castSucc) (x i)
  | 0, _, _, i => i.elim0
  | n + 1, t₀, x, i => by
    refine Fin.cases ?_ ?_ i
    · simp [scan]
    · intro k
      simpa [scan, Fin.tail] using scan_succ f (f t₀ (x 0)) (Fin.tail x) k

/-- Extensionality characterization of `scan`: any vector satisfying the initial and step
equations equals `scan f t₀ x`. -/
theorem eq_scan_of_rec {α β : Type*} {f : β → α → β} {n : ℕ} {t₀ : β} {x : Fin n → α}
    {y : Fin (n + 1) → β} (h0 : y 0 = t₀)
    (hstep : ∀ i : Fin n, y i.succ = f (y i.castSucc) (x i)) :
    y = scan f t₀ x := by
  funext j
  induction j using Fin.induction with
  | zero => exact h0.trans (scan_zero f t₀ x).symm
  | succ i ih =>
    rw [hstep i, ih, scan_succ]

/-- Cons recurrence for `scan` on nonempty sequences. -/
theorem scan_cons {α β : Type*} (f : β → α → β) {n : ℕ} (t₀ : β) (x : Fin (n + 1) → α) :
    scan f t₀ x = Fin.cons t₀ (scan f (f t₀ (x 0)) (Fin.tail x)) := by
  rfl

/-- Unfolding `scan₁` in terms of `scan`. -/
theorem scan₁_eq_scan {α : Type*} {n : ℕ} (f : α → α → α) (x : Fin (n + 1) → α) :
    scan₁ f x = scan f (x 0) (Fin.tail x) := by
  rfl

/-- Extensionality characterization of `scan₁`. -/
theorem eq_scan₁_of_rec {α : Type*} {f : α → α → α} {n : ℕ} {x y : Fin (n + 1) → α}
    (h0 : y 0 = x 0) (hstep : ∀ i : Fin n, y i.succ = f (y i.castSucc) (x i.succ)) :
    y = scan₁ f x :=
  eq_scan_of_rec h0 hstep

/-- The initial entry of `scan₁ f x` equals `x 0`. -/
@[simp]
theorem scan₁_zero {α : Type*} {n : ℕ} (f : α → α → α) (x : Fin (n + 1) → α) :
    scan₁ f x 0 = x 0 :=
  scan_zero f (x 0) (Fin.tail x)

/-- Step recurrence for `scan₁`: entry `i.succ` applies `f` to entry `i.castSucc` and `x i.succ`. -/
@[simp]
theorem scan₁_succ {α : Type*} {n : ℕ} (f : α → α → α) (x : Fin (n + 1) → α) (i : Fin n) :
    scan₁ f x i.succ = f (scan₁ f x i.castSucc) (x i.succ) :=
  scan_succ f (x 0) (Fin.tail x) i

/-- Folding an empty sequence returns the initial accumulator. -/
@[simp]
theorem fold_zero {α β : Type*} (f : β → α → β) (t₀ : β) (x : Fin 0 → α) :
    fold f t₀ x = t₀ := by
  rfl

/-- Folding a nonempty sequence consumes its head `x 0` first. -/
theorem fold_cons {α β : Type*} (f : β → α → β) {n : ℕ} (t₀ : β) (x : Fin (n + 1) → α) :
    fold f t₀ x = fold f (f t₀ (x 0)) (Fin.tail x) := by
  rfl

/-- Snoc recurrence for `fold`: folding `n + 1` elements folds the first `n` elements and then
applies `f` to the last element. -/
theorem fold_succ {α β : Type*} (f : β → α → β) :
    ∀ {n : ℕ} (t₀ : β) (x : Fin (n + 1) → α),
      fold f t₀ x = f (fold f t₀ (Fin.init x)) (x (Fin.last n))
  | 0, t₀, x => by rfl
  | n + 1, t₀, x => by
    rw [fold_cons, fold_succ f (f t₀ (x 0)) (Fin.tail x)]
    rfl

/-- The final entry of `scan f t₀ x` equals `fold f t₀ x`. -/
theorem scan_last {α β : Type*} (f : β → α → β) :
    ∀ {n : ℕ} (t₀ : β) (x : Fin n → α),
      scan f t₀ x (Fin.last n) = fold f t₀ x
  | 0, t₀, _ => by rfl
  | _ + 1, t₀, x => by
    simpa [scan, fold] using scan_last f (f t₀ (x 0)) (Fin.tail x)

/-- The final entry of `scan₁ f x` equals `fold₁ f x`. -/
theorem scan₁_last {α : Type*} {n : ℕ} (f : α → α → α) (x : Fin (n + 1) → α) :
    scan₁ f x (Fin.last n) = fold₁ f x :=
  scan_last f (x 0) (Fin.tail x)

/-- Unfolding `fold₁` in terms of `fold`. -/
theorem fold₁_eq_fold {α : Type*} {n : ℕ} (f : α → α → α) (x : Fin (n + 1) → α) :
    fold₁ f x = fold f (x 0) (Fin.tail x) := by
  rfl

/-- Congruence for `scan`: pointwise equal sequences and equal initial values yield equal scans. -/
theorem scan_congr {α β : Type*} (f : β → α → β) {n : ℕ} {t₀ t₁ : β} {x y : Fin n → α}
    (ht : t₀ = t₁) (hxy : ∀ i, x i = y i) :
    scan f t₀ x = scan f t₁ y := by
  subst ht
  have h : x = y := funext hxy
  subst h
  rfl

/-- Congruence for `fold`: pointwise equal sequences and equal initial values yield equal folds. -/
theorem fold_congr {α β : Type*} (f : β → α → β) {n : ℕ} {t₀ t₁ : β} {x y : Fin n → α}
    (ht : t₀ = t₁) (hxy : ∀ i, x i = y i) :
    fold f t₀ x = fold f t₁ y := by
  subst ht
  have h : x = y := funext hxy
  subst h
  rfl

/-- `scan` agrees with `List.scanl` under `List.ofFn`. -/
theorem ofFn_scan {α β : Type*} (f : β → α → β) :
    ∀ {n : ℕ} (t₀ : β) (x : Fin n → α),
      List.ofFn (scan f t₀ x) = List.scanl f t₀ (List.ofFn x)
  | 0, t₀, x => by simp [scan]
  | n + 1, t₀, x => by
    conv_rhs => rw [List.ofFn_succ, List.scanl_cons]
    rw [List.ofFn_succ]
    simp only [scan, Fin.cons_zero, Fin.cons_succ]
    congr 1
    exact ofFn_scan f (f t₀ (x 0)) (Fin.tail x)

/-- `fold` agrees with `List.foldl` under `List.ofFn`. -/
theorem fold_eq_list_foldl {α β : Type*} (f : β → α → β) :
    ∀ {n : ℕ} (t₀ : β) (x : Fin n → α),
      fold f t₀ x = List.foldl f t₀ (List.ofFn x)
  | 0, t₀, _ => by simp [fold]
  | n + 1, t₀, x => by
    rw [fold_cons, List.ofFn_succ, List.foldl_cons]
    exact fold_eq_list_foldl f (f t₀ (x 0)) (Fin.tail x)

private theorem vector_ofFn_val {α : Type*} :
    ∀ {n : ℕ} (f : Fin n → α), (List.Vector.ofFn f).val = List.ofFn f
  | 0, _ => rfl
  | _ + 1, f => by
    rw [List.ofFn_succ, List.Vector.ofFn]
    exact congrArg (f 0 :: ·) (vector_ofFn_val fun i ↦ f i.succ)

/-- `scan` agrees with Mathlib's `List.Vector.scanl` via `List.Vector.ofFn`. -/
theorem scan_eq_vector_scanl {α β : Type*} (f : β → α → β) {n : ℕ} (t₀ : β) (x : Fin n → α) :
    List.Vector.ofFn (scan f t₀ x) = List.Vector.scanl f t₀ (List.Vector.ofFn x) := by
  apply Subtype.ext
  rw [List.Vector.scanl_val, vector_ofFn_val, vector_ofFn_val]
  exact ofFn_scan f t₀ x

/-- Iterative loop formulation of `fold` matching the loop in Algorithm `alg:fold`. -/
theorem fold_eq_fin_foldl {α β : Type*} (f : β → α → β) :
    ∀ {n : ℕ} (t₀ : β) (x : Fin n → α),
      fold f t₀ x = Fin.foldl n (fun acc i ↦ f acc (x i)) t₀
  | 0, t₀, _ => by simp [fold]
  | n + 1, t₀, x => by
    rw [fold_cons, Fin.foldl_succ]
    exact fold_eq_fin_foldl f (f t₀ (x 0)) (Fin.tail x)

end Papers.arxiv_2404_05708
