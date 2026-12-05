module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reynald Affeldt, Alessandro Bruni,
   Ekaterina Komendantskaya, Natalia Ślusarz, Kathrin Stark, "Taming Differentiable Logics with
   Coq Formalisation", arXiv:2403.13700, https://arxiv.org/abs/2403.13700. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Operations
public import Papers.arxiv_2403_13700.Syntax
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# DL2 Differentiable Logic on `ℝ` and `EReal`

This module formalizes both the real-valued (`True ↦ 0`, `False ↦ -1`) and extended-real
(`True ↦ 0`, `False ↦ ⊥`) interpretations of the DL2 differentiable logic on the negation-free
fragment `Expr boolTUndef` (Table 1, Table 2, Section 4.1 `dl2_andA`, Section 4.2, and Table 3
`dl2.v` / `dl2_ereal.v`) from Affeldt, Bruni, Komendantskaya, Ślusarz, and Stark,
*"Taming Differentiable Logics with Coq Formalisation"* (`arXiv:2403.13700`).

## Main definitions

- `evalDL2Formula`: Real-valued DL2 interpretation on `Expr boolTUndef` with range `(-∞, 0]`.
- `evalDL2ERealFormula`: Extended-real DL2 interpretation on `Expr boolTUndef` with range `[⊥, 0]`.
- `isDL2`, `isDL2EReal`: Interval soundness predicates (`0 ≤ x` for `true`, `x < 0` for `false`).

## Main results

- Range invariants: `evalDL2Formula_nonpos`, `evalDL2ERealFormula_nonpos`.
- Logical properties (Table 2, Section 4.1): commutativity, associativity (`dl2_associative_and`
  matches `dl2_andA`), and failure of idempotence for both `ℝ` and `EReal` variants.
- Soundness (Table 2, Section 4.2): both interval soundness (`dl2_soundness_iff`,
  `dl2_ereal_soundness_iff`) and Definition 1 soundness (`dl2_soundness`, `dl2_ereal_soundness`).
-/

public section

namespace Papers.arxiv_2403_13700

/-! ### 1. Real-Valued DL2 (`(-∞, 0]`, `True ↦ 0`, `False ↦ -1`) -/

/-- Truth-value interpretation of Boolean literals in real-valued DL2 (`True ↦ 0`, `False ↦ -1`,
Section 4.2). -/
def dl2OfBool (b : Bool) : ℝ :=
  if b then 0 else -1

/-- DL2 `n`-ary conjunction `∑ a` (Table 1). -/
def dl2And (s : List ℝ) : ℝ :=
  s.sum

/-- Semantic characterization of `dl2And` as the list sum. -/
theorem dl2And_eq_sum (s : List ℝ) : dl2And s = s.sum := by rfl

/-- DL2 `n`-ary disjunction `(-1)^{|s|+1} · ∏ a` (Table 1). -/
def dl2Or (s : List ℝ) : ℝ :=
  (-1 : ℝ) ^ (s.length + 1) * s.prod

/-- DL2 less-than-or-equal comparison `-max (x - y) 0` (Table 1). -/
def dl2Le (x y : ℝ) : ℝ :=
  -max (x - y) 0

/-- DL2 equality comparison `-|y - x|` (Table 1). -/
def dl2Eq (x y : ℝ) : ℝ :=
  -|y - x|

/-- Real-valued DL2 interpretation of negation-free Boolean formulas (`Expr boolTUndef`, Table 1).
-/
noncomputable def evalDL2Formula : Expr boolTUndef → ℝ :=
  evalRealUndefFormula dl2OfBool dl2And dl2Or dl2Le dl2Eq

/-- Interval soundness predicate for real-valued DL2 (Section 4.2): `0 ≤ x` (equivalently `x = 0`
on `(-∞, 0]`) for `true`, and `x < 0` for `false`. -/
def isDL2 (b : Bool) (x : ℝ) : Prop :=
  if b then 0 ≤ x else x < 0

@[simp] theorem dl2OfBool_true : dl2OfBool true = 0 := by simp [dl2OfBool]

@[simp] theorem dl2OfBool_false : dl2OfBool false = -1 := by simp [dl2OfBool]

@[simp] theorem isDL2_true (x : ℝ) : isDL2 true x ↔ 0 ≤ x := by simp [isDL2]

@[simp] theorem isDL2_false (x : ℝ) : isDL2 false x ↔ x < 0 := by simp [isDL2]

@[simp] theorem evalDL2Formula_bool (b : Bool) :
    evalDL2Formula (.bool .undefined b) = dl2OfBool b := by
  simp [evalDL2Formula]

@[simp] theorem evalDL2Formula_and (s : ExprList .undefined) :
    evalDL2Formula (.and .undefined s) = dl2And (s.toList.map evalDL2Formula) := by
  simp [evalDL2Formula]

@[simp] theorem evalDL2Formula_or (s : ExprList .undefined) :
    evalDL2Formula (.or .undefined s) = dl2Or (s.toList.map evalDL2Formula) := by
  simp [evalDL2Formula]

@[simp] theorem evalDL2Formula_cmp_le (e₁ e₂ : Expr .realT) :
    evalDL2Formula (.cmp .undefined .le e₁ e₂) = dl2Le (evalRealExpr e₁) (evalRealExpr e₂) := by
  simp [evalDL2Formula]

@[simp] theorem evalDL2Formula_cmp_eq (e₁ e₂ : Expr .realT) :
    evalDL2Formula (.cmp .undefined .eq e₁ e₂) = dl2Eq (evalRealExpr e₁) (evalRealExpr e₂) := by
  simp [evalDL2Formula]

/-- Sign-factored form of DL2 disjunction: `dl2Or s = - ∏_{a ∈ s} (-a)`. -/
theorem dl2Or_eq_neg_prod_neg (s : List ℝ) :
    dl2Or s = -(s.map (fun a ↦ -a)).prod := by
  induction s with
  | nil => simp [dl2Or]
  | cons a t ih =>
    simp only [dl2Or, List.length_cons, List.prod_cons, List.map_cons] at ih ⊢
    rw [pow_succ]
    calc (-1 : ℝ) ^ (t.length + 1) * -1 * (a * t.prod)
        = (-a) * ((-1 : ℝ) ^ (t.length + 1) * t.prod) := by ring
      _ = (-a) * -(t.map (fun x ↦ -x)).prod := by rw [ih]
      _ = -(-a * (t.map (fun x ↦ -x)).prod) := by ring

private theorem list_sum_nonpos {s : List ℝ} (hs : ∀ a ∈ s, a ≤ 0) : s.sum ≤ 0 := by
  induction s with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons]
    linarith [hs a List.mem_cons_self, ih (fun b hb ↦ hs b (List.mem_cons_of_mem a hb))]

private theorem list_prod_nonneg {s : List ℝ} (hs : ∀ a ∈ s, 0 ≤ a) : 0 ≤ s.prod := by
  induction s with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons]
    exact mul_nonneg (hs a List.mem_cons_self) (ih (fun b hb ↦ hs b (List.mem_cons_of_mem a hb)))

/-- Range invariant: real-valued DL2 maps every negation-free formula into `(-∞, 0]`. -/
theorem evalDL2Formula_nonpos (e : Expr boolTUndef) : evalDL2Formula e ≤ 0 := by
  induction e using Expr.boolUndefRec with
  | hbool b => cases b <;> simp
  | hand s ih =>
    rw [evalDL2Formula_and]
    apply list_sum_nonpos
    intro a ha
    rcases List.mem_map.1 ha with ⟨e', he', rfl⟩
    exact ih e' he'
  | hor s ih =>
    rw [evalDL2Formula_or, dl2Or_eq_neg_prod_neg]
    have hnn : 0 ≤ ((s.toList.map evalDL2Formula).map (fun a ↦ -a)).prod := by
      apply list_prod_nonneg
      intro y hy
      rcases List.mem_map.1 hy with ⟨a, ha, rfl⟩
      rcases List.mem_map.1 ha with ⟨e', he', rfl⟩
      linarith [ih e' he']
    linarith
  | hcmp c e₁ e₂ =>
    cases c
    · rw [evalDL2Formula_cmp_le, dl2Le]
      linarith [le_max_right (evalRealExpr e₁ - evalRealExpr e₂) 0]
    · rw [evalDL2Formula_cmp_eq, dl2Eq]
      linarith [abs_nonneg (evalRealExpr e₂ - evalRealExpr e₁)]

/-- Real-valued DL2 `n`-ary conjunction is commutative (Table 2). -/
theorem dl2_commutative_and : IsCommutativeAnd evalDL2Formula := by
  rw [isCommutativeAnd_iff]
  intro s₁ s₂ hperm
  simp only [evalDL2Formula_and, ExprList.toList_ofList, dl2And]
  exact (hperm.map evalDL2Formula).sum_eq

/-- Real-valued DL2 `n`-ary disjunction is commutative (Table 2). -/
theorem dl2_commutative_or : IsCommutativeOr evalDL2Formula := by
  rw [isCommutativeOr_iff]
  intro s₁ s₂ hperm
  simp only [evalDL2Formula_or, ExprList.toList_ofList, dl2Or]
  have hp := hperm.map evalDL2Formula
  rw [hp.length_eq, hp.prod_eq]

/-- Real-valued DL2 conjunction is associative (Table 2, Section 4.1 `dl2_andA`). -/
theorem dl2_associative_and : IsAssociativeAnd evalDL2Formula := by
  rw [isAssociativeAnd_iff]
  intro p₀ p₁ p₂
  simp only [evalDL2Formula_and, ExprList.toList_ofList, List.map_cons, List.map_nil, dl2And,
    List.sum_cons, List.sum_nil]
  ring

/-- Real-valued DL2 disjunction is associative (Table 2). -/
theorem dl2_associative_or : IsAssociativeOr evalDL2Formula := by
  rw [isAssociativeOr_iff]
  intro p₀ p₁ p₂
  simp only [evalDL2Formula_or, ExprList.toList_ofList, List.map_cons, List.map_nil, dl2Or,
    List.length_cons, List.length_nil, List.prod_cons, List.prod_nil]
  ring

/-- Real-valued DL2 conjunction is not idempotent (Table 2). -/
theorem dl2_not_idempotent_and : ¬IsIdempotentAnd evalDL2Formula := by
  rw [isIdempotentAnd_iff]
  intro hidem
  have h := hidem 1 (.bool .undefined false)
  simp only [evalDL2Formula_and, ExprList.toList_ofList, List.replicate_succ, List.replicate_zero,
    List.map_cons, List.map_nil, evalDL2Formula_bool, dl2OfBool_false, dl2And, List.sum_cons,
    List.sum_nil] at h
  norm_num at h

/-- Real-valued DL2 disjunction is not idempotent (Table 2). -/
theorem dl2_not_idempotent_or : ¬IsIdempotentOr evalDL2Formula := by
  rw [isIdempotentOr_iff]
  intro hidem
  let p : Expr boolTUndef := Expr.le (.real 2) (.real 0)
  have h := hidem 1 p
  simp only [p, evalDL2Formula_or, ExprList.toList_ofList, List.replicate_succ, List.replicate_zero,
    List.map_cons, List.map_nil, evalDL2Formula_cmp_le, evalRealExpr_real, dl2Le, dl2Or,
    List.length_cons, List.length_nil, List.prod_cons, List.prod_nil] at h
  norm_num at h

private theorem list_sum_eq_zero_iff_of_nonpos {s : List ℝ} (hs : ∀ a ∈ s, a ≤ 0) :
    s.sum = 0 ↔ ∀ a ∈ s, a = 0 := by
  induction s with
  | nil => simp
  | cons a t ih =>
    have ha := hs a List.mem_cons_self
    have ht_mem : ∀ b ∈ t, b ≤ 0 := fun b hb ↦ hs b (List.mem_cons_of_mem a hb)
    have ht := list_sum_nonpos ht_mem
    simp only [List.sum_cons, List.mem_cons, forall_eq_or_imp]
    rw [← ih ht_mem]
    constructor
    · intro h
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, h2⟩
      simp [h2]

/-- Exact soundness characterization for real-valued DL2 on `Expr boolTUndef` (Table 2,
Section 4.2). -/
theorem dl2_soundness_iff (e : Expr boolTUndef) (b : Bool) :
    isDL2 b (evalDL2Formula e) ↔ evalBoolFormula e = b := by
  suffices h0 : 0 ≤ evalDL2Formula e ↔ evalBoolFormula e = true by
    cases b
    · simp only [isDL2_false, Bool.eq_false_iff]
      constructor
      · intro hlt ht
        linarith [h0.2 ht]
      · intro hnt
        exact lt_of_not_ge (fun hge ↦ hnt (h0.1 hge))
    · simpa only [isDL2_true] using h0
  induction e using Expr.boolUndefRec with
  | hbool b₀ =>
    cases b₀ <;> simp
  | hand s ih =>
    rw [evalDL2Formula_and, evalBoolFormula_and, List.all_eq_true]
    have hnonpos : ∀ a ∈ s.toList.map evalDL2Formula, a ≤ 0 := by
      intro a ha
      rcases List.mem_map.1 ha with ⟨e', _, rfl⟩
      exact evalDL2Formula_nonpos e'
    have hsum_le : dl2And (s.toList.map evalDL2Formula) ≤ 0 := list_sum_nonpos hnonpos
    constructor
    · intro hge e' he'
      have hsum0 : (s.toList.map evalDL2Formula).sum = 0 := le_antisymm hsum_le hge
      have ha0 := (list_sum_eq_zero_iff_of_nonpos hnonpos).1 hsum0 _ (List.mem_map_of_mem he')
      exact (ih e' he').1 ha0.ge
    · intro hall
      have hall0 : ∀ a ∈ s.toList.map evalDL2Formula, a = 0 := by
        intro a ha
        rcases List.mem_map.1 ha with ⟨e', he', rfl⟩
        exact le_antisymm (evalDL2Formula_nonpos e') ((ih e' he').2 (hall e' he'))
      exact ((list_sum_eq_zero_iff_of_nonpos hnonpos).2 hall0).ge
  | hor s ih =>
    rw [evalDL2Formula_or, dl2Or_eq_neg_prod_neg, evalBoolFormula_or, List.any_eq_true]
    have hnn : 0 ≤ ((s.toList.map evalDL2Formula).map (fun a ↦ -a)).prod := by
      apply list_prod_nonneg
      intro y hy
      rcases List.mem_map.1 hy with ⟨a, ha, rfl⟩
      rcases List.mem_map.1 ha with ⟨e', _, rfl⟩
      linarith [evalDL2Formula_nonpos e']
    constructor
    · intro hge
      have hp0 : ((s.toList.map evalDL2Formula).map (fun a ↦ -a)).prod = 0 := by linarith
      rw [List.prod_eq_zero_iff] at hp0
      rcases List.mem_map.1 hp0 with ⟨a, ha, ha0⟩
      rcases List.mem_map.1 ha with ⟨e', he', rfl⟩
      exact ⟨e', he', (ih e' he').1 (by linarith)⟩
    · rintro ⟨e', he', hbt⟩
      have he'0 : evalDL2Formula e' = 0 :=
        le_antisymm (evalDL2Formula_nonpos e') ((ih e' he').2 hbt)
      have h0mem : (0 : ℝ) ∈ (s.toList.map evalDL2Formula).map (fun a ↦ -a) := by
        refine List.mem_map.2 ⟨evalDL2Formula e', List.mem_map_of_mem he', ?_⟩
        linarith
      have hp0 : ((s.toList.map evalDL2Formula).map (fun a ↦ -a)).prod = 0 :=
        List.prod_eq_zero h0mem
      linarith
  | hcmp c e₁ e₂ =>
    cases c
    · rw [evalDL2Formula_cmp_le, evalBoolFormula_cmp_le_eq_true, dl2Le]
      constructor
      · intro h
        have hle : max (evalRealExpr e₁ - evalRealExpr e₂) 0 ≤ 0 := by linarith
        linarith [le_max_left (evalRealExpr e₁ - evalRealExpr e₂) 0]
      · intro h
        rw [max_eq_right (by linarith)]
        norm_num
    · rw [evalDL2Formula_cmp_eq, evalBoolFormula_cmp_eq_eq_true, dl2Eq]
      constructor
      · intro h
        have habs : |evalRealExpr e₂ - evalRealExpr e₁| = 0 :=
          le_antisymm (by linarith) (abs_nonneg _)
        rw [abs_eq_zero] at habs
        linarith
      · intro h
        rw [h, sub_self, abs_zero, neg_zero]

/-- Interval soundness of real-valued DL2 (Section 4.2). -/
theorem dl2_soundness_interval (e : Expr boolTUndef) (b : Bool)
    (h : isDL2 b (evalDL2Formula e)) : evalBoolFormula e = b :=
  (dl2_soundness_iff e b).1 h

/-- Definition 1 soundness of real-valued DL2 (Table 2, Section 4.2). -/
theorem dl2_soundness : IsSound evalDL2Formula := by
  rw [isSound_iff]
  intro e b h
  apply dl2_soundness_interval e b
  rw [h, evalDL2Formula_bool]
  cases b <;> simp

/-! ### 2. Extended-Real DL2 (`[⊥, 0]`, `True ↦ 0`, `False ↦ ⊥`, `dl2_ereal.v`) -/

/-- Truth-value interpretation of Boolean literals in extended-real DL2 (`True ↦ 0`, `False ↦ ⊥`,
Table 1 and Section 4.2). -/
noncomputable def dl2ERealOfBool (b : Bool) : EReal :=
  if b then 0 else ⊥

/-- Extended-real DL2 `n`-ary conjunction `∑ a` in `EReal`. -/
noncomputable def dl2ERealAnd (s : List EReal) : EReal :=
  s.sum

/-- Extended-real DL2 `n`-ary disjunction in `EReal`: `⊥` on `[]`, and `- ∏ (-a)` on nonempty
lists (matching `(-1)^{|s|+1} · ∏ a` on finite nonpositive values and `0` iff some disjunct is
`0`). -/
noncomputable def dl2ERealOr : List EReal → EReal
  | [] => ⊥
  | s => -(s.map (fun a ↦ -a)).prod

/-- Extended-real DL2 `≤` comparison. -/
def dl2ERealLe (x y : ℝ) : EReal :=
  (dl2Le x y : EReal)

/-- Extended-real DL2 `=` comparison. -/
def dl2ERealEq (x y : ℝ) : EReal :=
  (dl2Eq x y : EReal)

/-- Extended-real DL2 interpretation of negation-free Boolean formulas (`Expr boolTUndef`,
Section 4.2 and Table 3 `dl2_ereal.v`). -/
noncomputable def evalDL2ERealFormula : Expr boolTUndef → EReal :=
  evalERealUndefFormula dl2ERealOfBool dl2ERealAnd dl2ERealOr dl2ERealLe dl2ERealEq

/-- Interval soundness predicate for extended-real DL2 (`0 ≤ x` for `true`, `x < 0` for `false`). -/
def isDL2EReal (b : Bool) (x : EReal) : Prop :=
  if b then 0 ≤ x else x < 0

@[simp] theorem dl2ERealOfBool_true : dl2ERealOfBool true = 0 := by simp [dl2ERealOfBool]

@[simp] theorem dl2ERealOfBool_false : dl2ERealOfBool false = ⊥ := by simp [dl2ERealOfBool]

@[simp] theorem isDL2EReal_true (x : EReal) : isDL2EReal true x ↔ 0 ≤ x := by simp [isDL2EReal]

@[simp] theorem isDL2EReal_false (x : EReal) : isDL2EReal false x ↔ x < 0 := by simp [isDL2EReal]

@[simp] theorem evalDL2ERealFormula_bool (b : Bool) :
    evalDL2ERealFormula (.bool .undefined b) = dl2ERealOfBool b := by
  simp [evalDL2ERealFormula]

@[simp] theorem evalDL2ERealFormula_and (s : ExprList .undefined) :
    evalDL2ERealFormula (.and .undefined s) = dl2ERealAnd (s.toList.map evalDL2ERealFormula) := by
  simp [evalDL2ERealFormula]

@[simp] theorem evalDL2ERealFormula_or (s : ExprList .undefined) :
    evalDL2ERealFormula (.or .undefined s) = dl2ERealOr (s.toList.map evalDL2ERealFormula) := by
  simp [evalDL2ERealFormula]

@[simp] theorem evalDL2ERealFormula_cmp_le (e₁ e₂ : Expr .realT) :
    evalDL2ERealFormula (.cmp .undefined .le e₁ e₂) =
      dl2ERealLe (evalRealExpr e₁) (evalRealExpr e₂) := by
  simp [evalDL2ERealFormula]

@[simp] theorem evalDL2ERealFormula_cmp_eq (e₁ e₂ : Expr .realT) :
    evalDL2ERealFormula (.cmp .undefined .eq e₁ e₂) =
      dl2ERealEq (evalRealExpr e₁) (evalRealExpr e₂) := by
  simp [evalDL2ERealFormula]

private theorem ereal_list_sum_nonpos {s : List EReal} (hs : ∀ a ∈ s, a ≤ 0) : s.sum ≤ 0 := by
  induction s with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons]
    have ha := hs a List.mem_cons_self
    have ht := ih (fun b hb ↦ hs b (List.mem_cons_of_mem a hb))
    simpa using add_le_add ha ht

private theorem ereal_list_prod_nonneg {s : List EReal} (hs : ∀ a ∈ s, 0 ≤ a) : 0 ≤ s.prod := by
  induction s with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons]
    exact EReal.mul_nonneg (hs a List.mem_cons_self)
      (ih (fun b hb ↦ hs b (List.mem_cons_of_mem a hb)))

private theorem ereal_mul_assoc_of_nonneg {a b c : EReal}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c = a * (b * c) := by
  have hab : 0 ≤ a * b := EReal.mul_nonneg ha hb
  have hbc : 0 ≤ b * c := EReal.mul_nonneg hb hc
  have h1 : (a * b * c).toENNReal = (a * (b * c)).toENNReal := by
    rw [EReal.toENNReal_mul hab, EReal.toENNReal_mul ha, EReal.toENNReal_mul ha,
      EReal.toENNReal_mul hb, mul_assoc]
  rw [← EReal.coe_toENNReal (EReal.mul_nonneg hab hc),
      ← EReal.coe_toENNReal (EReal.mul_nonneg ha hbc), h1]

private theorem ereal_list_prod_perm_of_nonneg {s₁ s₂ : List EReal} (h : s₁.Perm s₂)
    (hnn : ∀ a ∈ s₁, 0 ≤ a) : s₁.prod = s₂.prod := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    simp only [List.prod_cons]
    congr 1
    exact ih (fun b hb ↦ hnn b (List.mem_cons_of_mem a hb))
  | swap a b t =>
    simp only [List.prod_cons]
    have ha : 0 ≤ a := hnn a (List.mem_cons_of_mem b List.mem_cons_self)
    have hb : 0 ≤ b := hnn b List.mem_cons_self
    have ht : 0 ≤ t.prod := ereal_list_prod_nonneg (fun c hc ↦
      hnn c (List.mem_cons_of_mem b (List.mem_cons_of_mem a hc)))
    rw [← ereal_mul_assoc_of_nonneg ha hb ht, EReal.mul_comm a b,
      ereal_mul_assoc_of_nonneg hb ha ht]
  | trans h₁ _ ih₁ ih₂ =>
    exact (ih₁ hnn).trans (ih₂ (fun b hb ↦ hnn b (h₁.symm.subset hb)))

/-- Range invariant: extended-real DL2 maps every negation-free formula into `[⊥, 0]`. -/
theorem evalDL2ERealFormula_nonpos (e : Expr boolTUndef) : evalDL2ERealFormula e ≤ 0 := by
  induction e using Expr.boolUndefRec with
  | hbool b => cases b <;> simp
  | hand s ih =>
    rw [evalDL2ERealFormula_and]
    apply ereal_list_sum_nonpos
    intro a ha
    rcases List.mem_map.1 ha with ⟨e', he', rfl⟩
    exact ih e' he'
  | hor s ih =>
    rw [evalDL2ERealFormula_or]
    cases hlist : s.toList.map evalDL2ERealFormula with
    | nil => simp [dl2ERealOr]
    | cons a t =>
      simp only [dl2ERealOr]
      have hnn : 0 ≤ ((a :: t).map (fun x ↦ -x)).prod := by
        apply ereal_list_prod_nonneg
        intro y hy
        rcases List.mem_map.1 hy with ⟨z, hz, rfl⟩
        rw [← hlist] at hz
        rcases List.mem_map.1 hz with ⟨e', he', rfl⟩
        have hneg : -(0 : EReal) ≤ -evalDL2ERealFormula e' := EReal.neg_le_neg_iff.2 (ih e' he')
        simpa using hneg
      have hneg : -((a :: t).map (fun x ↦ -x)).prod ≤ -(0 : EReal) :=
        EReal.neg_le_neg_iff.2 hnn
      simpa using hneg
  | hcmp c e₁ e₂ =>
    cases c
    · rw [evalDL2ERealFormula_cmp_le, dl2ERealLe, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      simp only [dl2Le]
      linarith [le_max_right (evalRealExpr e₁ - evalRealExpr e₂) 0]
    · rw [evalDL2ERealFormula_cmp_eq, dl2ERealEq, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      simp only [dl2Eq]
      linarith [abs_nonneg (evalRealExpr e₂ - evalRealExpr e₁)]

/-- Extended-real DL2 `n`-ary conjunction is commutative (Table 2). -/
theorem dl2_ereal_commutative_and : IsCommutativeAnd evalDL2ERealFormula := by
  rw [isCommutativeAnd_iff]
  intro s₁ s₂ hperm
  simp only [evalDL2ERealFormula_and, ExprList.toList_ofList, dl2ERealAnd]
  exact (hperm.map evalDL2ERealFormula).sum_eq

/-- Extended-real DL2 `n`-ary disjunction is commutative (Table 2). -/
theorem dl2_ereal_commutative_or : IsCommutativeOr evalDL2ERealFormula := by
  rw [isCommutativeOr_iff]
  intro s₁ s₂ hperm
  simp only [evalDL2ERealFormula_or, ExprList.toList_ofList]
  have hp := hperm.map evalDL2ERealFormula
  cases hs₁ : s₁.map evalDL2ERealFormula with
  | nil =>
    have hs₂ : s₂.map evalDL2ERealFormula = [] := by
      rw [hs₁] at hp
      exact hp.nil_eq.symm
    rw [hs₂]
  | cons a t =>
    cases hs₂ : s₂.map evalDL2ERealFormula with
    | nil =>
      rw [hs₁, hs₂] at hp
      exact absurd hp.symm.nil_eq.symm (List.cons_ne_nil a t)
    | cons b u =>
      rw [hs₁, hs₂] at hp
      simp only [dl2ERealOr]
      congr 1
      refine ereal_list_prod_perm_of_nonneg (hp.map (fun x : EReal ↦ -x)) ?_
      intro y hy
      rcases List.mem_map.1 hy with ⟨z, hz, rfl⟩
      rw [← hs₁] at hz
      rcases List.mem_map.1 hz with ⟨e', _, rfl⟩
      have hneg : -(0 : EReal) ≤ -evalDL2ERealFormula e' :=
        EReal.neg_le_neg_iff.2 (evalDL2ERealFormula_nonpos e')
      simpa using hneg

/-- Extended-real DL2 conjunction is associative (Table 2). -/
theorem dl2_ereal_associative_and : IsAssociativeAnd evalDL2ERealFormula := by
  rw [isAssociativeAnd_iff]
  intro p₀ p₁ p₂
  simp only [evalDL2ERealFormula_and, ExprList.toList_ofList, List.map_cons, List.map_nil,
    dl2ERealAnd, List.sum_cons, List.sum_nil, add_zero, add_assoc]

/-- Extended-real DL2 disjunction is associative (Table 2). -/
theorem dl2_ereal_associative_or : IsAssociativeOr evalDL2ERealFormula := by
  rw [isAssociativeOr_iff]
  intro p₀ p₁ p₂
  simp only [evalDL2ERealFormula_or, ExprList.toList_ofList, List.map_cons, List.map_nil,
    dl2ERealOr, List.prod_cons, List.prod_nil, mul_one, neg_neg]
  congr 1
  have h0 : 0 ≤ -evalDL2ERealFormula p₀ := by
    simpa using EReal.neg_le_neg_iff.2 (evalDL2ERealFormula_nonpos p₀)
  have h1 : 0 ≤ -evalDL2ERealFormula p₁ := by
    simpa using EReal.neg_le_neg_iff.2 (evalDL2ERealFormula_nonpos p₁)
  have h2 : 0 ≤ -evalDL2ERealFormula p₂ := by
    simpa using EReal.neg_le_neg_iff.2 (evalDL2ERealFormula_nonpos p₂)
  exact ereal_mul_assoc_of_nonneg h0 h1 h2

/-- Extended-real DL2 conjunction is not idempotent (Table 2). -/
theorem dl2_ereal_not_idempotent_and : ¬IsIdempotentAnd evalDL2ERealFormula := by
  rw [isIdempotentAnd_iff]
  intro hidem
  let p : Expr boolTUndef := Expr.le (.real 1) (.real 0)
  have h := hidem 1 p
  simp only [p, evalDL2ERealFormula_and, ExprList.toList_ofList, List.replicate_succ,
    List.replicate_zero, List.map_cons, List.map_nil, evalDL2ERealFormula_cmp_le,
    evalRealExpr_real, dl2ERealLe, dl2Le, dl2ERealAnd, List.sum_cons, List.sum_nil, add_zero] at h
  have h1 : -max ((1 : ℝ) - 0) 0 = (-1 : ℝ) := by norm_num
  rw [h1, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h
  norm_num at h

/-- Extended-real DL2 disjunction is not idempotent (Table 2). -/
theorem dl2_ereal_not_idempotent_or : ¬IsIdempotentOr evalDL2ERealFormula := by
  rw [isIdempotentOr_iff]
  intro hidem
  let p : Expr boolTUndef := Expr.le (.real 2) (.real 0)
  have h := hidem 1 p
  simp only [p, evalDL2ERealFormula_or, ExprList.toList_ofList, List.replicate_succ,
    List.replicate_zero, List.map_cons, List.map_nil, evalDL2ERealFormula_cmp_le,
    evalRealExpr_real, dl2ERealLe, dl2Le, dl2ERealOr, List.prod_cons, List.prod_nil, mul_one] at h
  have h2 : -max ((2 : ℝ) - 0) 0 = (-2 : ℝ) := by norm_num
  rw [h2, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_neg, EReal.coe_eq_coe_iff] at h
  norm_num at h

private theorem ereal_list_sum_eq_zero_iff_of_nonpos {s : List EReal} (hs : ∀ a ∈ s, a ≤ 0) :
    s.sum = 0 ↔ ∀ a ∈ s, a = 0 := by
  induction s with
  | nil => simp
  | cons a t ih =>
    have ha := hs a List.mem_cons_self
    have ht_mem : ∀ b ∈ t, b ≤ 0 := fun b hb ↦ hs b (List.mem_cons_of_mem a hb)
    have ht := ereal_list_sum_nonpos ht_mem
    simp only [List.sum_cons, List.mem_cons, forall_eq_or_imp]
    rw [← ih ht_mem]
    constructor
    · intro h
      have ha0 : a = 0 := by
        by_contra hne
        have hlt : a < 0 := lt_of_le_of_ne ha hne
        have hadd : a + t.sum < 0 := by
          by_cases hbot : t.sum = ⊥
          · rw [hbot, EReal.add_bot]; exact EReal.bot_lt_zero
          · exact EReal.add_lt_add_of_lt_of_le hlt ht hbot (by simp)
            |> fun h' ↦ by simpa using h'
        exact hlt.ne (by rw [h] at hadd; exact absurd hadd (lt_irrefl 0))
      subst ha0
      exact ⟨rfl, by simpa using h⟩
    · rintro ⟨rfl, h2⟩
      simp [h2]

private theorem ereal_list_prod_eq_zero_iff {s : List EReal} :
    s.prod = 0 ↔ (0 : EReal) ∈ s := by
  induction s with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons, List.mem_cons, mul_eq_zero, ih, eq_comm (a := (0 : EReal))]

/-- Exact soundness characterization for extended-real DL2 on `Expr boolTUndef` (Table 2,
Section 4.2, Table 3 `dl2_ereal.v`). -/
theorem dl2_ereal_soundness_iff (e : Expr boolTUndef) (b : Bool) :
    isDL2EReal b (evalDL2ERealFormula e) ↔ evalBoolFormula e = b := by
  suffices h0 : 0 ≤ evalDL2ERealFormula e ↔ evalBoolFormula e = true by
    cases b
    · simp only [isDL2EReal_false, Bool.eq_false_iff]
      constructor
      · intro hlt ht
        exact absurd (h0.2 ht) (not_le_of_gt hlt)
      · intro hnt
        exact lt_of_not_ge (fun hge ↦ hnt (h0.1 hge))
    · simpa only [isDL2EReal_true] using h0
  induction e using Expr.boolUndefRec with
  | hbool b₀ =>
    cases b₀ <;> simp
  | hand s ih =>
    rw [evalDL2ERealFormula_and, evalBoolFormula_and, List.all_eq_true]
    have hnonpos : ∀ a ∈ s.toList.map evalDL2ERealFormula, a ≤ 0 := by
      intro a ha
      rcases List.mem_map.1 ha with ⟨e', _, rfl⟩
      exact evalDL2ERealFormula_nonpos e'
    have hsum_le : dl2ERealAnd (s.toList.map evalDL2ERealFormula) ≤ 0 :=
      ereal_list_sum_nonpos hnonpos
    constructor
    · intro hge e' he'
      have hsum0 : (s.toList.map evalDL2ERealFormula).sum = 0 := le_antisymm hsum_le hge
      have ha0 := (ereal_list_sum_eq_zero_iff_of_nonpos hnonpos).1 hsum0 _ (List.mem_map_of_mem he')
      exact (ih e' he').1 ha0.ge
    · intro hall
      have hall0 : ∀ a ∈ s.toList.map evalDL2ERealFormula, a = 0 := by
        intro a ha
        rcases List.mem_map.1 ha with ⟨e', he', rfl⟩
        exact le_antisymm (evalDL2ERealFormula_nonpos e') ((ih e' he').2 (hall e' he'))
      exact ((ereal_list_sum_eq_zero_iff_of_nonpos hnonpos).2 hall0).ge
  | hor s ih =>
    rw [evalDL2ERealFormula_or, evalBoolFormula_or, List.any_eq_true]
    cases hlist : s.toList.map evalDL2ERealFormula with
    | nil =>
      have hempty : s.toList = [] := List.map_eq_nil_iff.1 hlist
      simp [dl2ERealOr, hempty]
    | cons a t =>
      simp only [dl2ERealOr]
      have hnn : 0 ≤ ((a :: t).map (fun x ↦ -x)).prod := by
        apply ereal_list_prod_nonneg
        intro y hy
        rcases List.mem_map.1 hy with ⟨z, hz, rfl⟩
        rw [← hlist] at hz
        rcases List.mem_map.1 hz with ⟨e', _, rfl⟩
        have hneg : -(0 : EReal) ≤ -evalDL2ERealFormula e' :=
          EReal.neg_le_neg_iff.2 (evalDL2ERealFormula_nonpos e')
        simpa using hneg
      constructor
      · intro hge
        have hle0 : ((a :: t).map (fun x ↦ -x)).prod ≤ 0 := by
          have := EReal.neg_le_neg_iff.2 hge
          simpa using this
        have hp0 : ((a :: t).map (fun x ↦ -x)).prod = 0 := le_antisymm hle0 hnn
        rw [ereal_list_prod_eq_zero_iff] at hp0
        rcases List.mem_map.1 hp0 with ⟨z, hz, hz0⟩
        rw [← hlist] at hz
        rcases List.mem_map.1 hz with ⟨e', he', rfl⟩
        have he'0 : evalDL2ERealFormula e' = 0 := EReal.neg_eq_zero_iff.1 hz0
        exact ⟨e', he', (ih e' he').1 he'0.ge⟩
      · rintro ⟨e', he', hbt⟩
        have he'0 : evalDL2ERealFormula e' = 0 :=
          le_antisymm (evalDL2ERealFormula_nonpos e') ((ih e' he').2 hbt)
        have h0mem : (0 : EReal) ∈ (a :: t).map (fun x ↦ -x) := by
          rw [← hlist]
          exact List.mem_map.2 ⟨evalDL2ERealFormula e', List.mem_map_of_mem he', by simp [he'0]⟩
        have hp0 : ((a :: t).map (fun x ↦ -x)).prod = 0 := ereal_list_prod_eq_zero_iff.2 h0mem
        rw [hp0]
        simp
  | hcmp c e₁ e₂ =>
    cases c
    · rw [evalDL2ERealFormula_cmp_le, evalBoolFormula_cmp_le_eq_true, dl2ERealLe,
        ← EReal.coe_zero, EReal.coe_le_coe_iff, dl2Le]
      constructor
      · intro h
        have hle : max (evalRealExpr e₁ - evalRealExpr e₂) 0 ≤ 0 := by linarith
        linarith [le_max_left (evalRealExpr e₁ - evalRealExpr e₂) 0]
      · intro h
        rw [max_eq_right (by linarith)]
        norm_num
    · rw [evalDL2ERealFormula_cmp_eq, evalBoolFormula_cmp_eq_eq_true, dl2ERealEq,
        ← EReal.coe_zero, EReal.coe_le_coe_iff, dl2Eq]
      constructor
      · intro h
        have habs : |evalRealExpr e₂ - evalRealExpr e₁| = 0 :=
          le_antisymm (by linarith) (abs_nonneg _)
        rw [abs_eq_zero] at habs
        linarith
      · intro h
        rw [h, sub_self, abs_zero, neg_zero]

/-- Interval soundness of extended-real DL2 (Section 4.2). -/
theorem dl2_ereal_soundness_interval (e : Expr boolTUndef) (b : Bool)
    (h : isDL2EReal b (evalDL2ERealFormula e)) : evalBoolFormula e = b :=
  (dl2_ereal_soundness_iff e b).1 h

/-- Definition 1 soundness of extended-real DL2 (Table 2, Section 4.2, `dl2_ereal.v`). -/
theorem dl2_ereal_soundness : IsSound evalDL2ERealFormula := by
  rw [isSound_iff]
  intro e b h
  apply dl2_ereal_soundness_interval e b
  rw [h, evalDL2ERealFormula_bool]
  cases b <;> simp

end Papers.arxiv_2403_13700
