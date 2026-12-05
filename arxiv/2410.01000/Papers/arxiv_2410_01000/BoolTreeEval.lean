module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Adenyo, Mireille E. Schnitzer,
   David Berger, Jason R. Guertin, Bernard Candas, and Denis Talbot, "Longitudinal efficient
   adjustment sets for time-varying treatment effect estimation in nonparametric causal
   graphical models" (arXiv metadata title: "Efficient adjustment sets for time-dependent
   treatment effect estimation in nonparametric causal graphical model"), arXiv:2410.01000v2,
   https://arxiv.org/abs/2410.01000. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Computable Binary Decision Tree (`BoolTree`) Exact Rational Evaluator

Complete binary decision tree (`BoolTree`) storing exact `ℚ` values at `2^n` leaves, supporting
$O(n \cdot 2^n)$ kernel evaluation of cylinder marginals (`cylMarg`), pointwise arithmetic,
filtering, overlap checks (`checkWherePos`), and computable causal estimands and influence
functions (`btFiniteBSeq`, `btPropensityFactor`, `btLambdaProd`, `btTrueWeight`, `btPaperEIF`,
`btTrueEIF`, `btGFormulaMean`, `btIPWEstimand`, `btVariance`).

## Main declarations

- `Papers.«arxiv-2410.01000».BoolTree`
- `Papers.«arxiv-2410.01000».BoolTree.eval`, `Papers.«arxiv-2410.01000».BoolTree.const`,
  `Papers.«arxiv-2410.01000».BoolTree.ofFun`, `Papers.«arxiv-2410.01000».BoolTree.filter`,
  `Papers.«arxiv-2410.01000».BoolTree.sum`, `Papers.«arxiv-2410.01000».BoolTree.cylMarg`,
  `Papers.«arxiv-2410.01000».BoolTree.checkWherePos`
- `Papers.«arxiv-2410.01000».piBoolEquiv`, `Papers.«arxiv-2410.01000».btCovarMask`,
  `Papers.«arxiv-2410.01000».btPastPred`, `Papers.«arxiv-2410.01000».btStepPred`,
  `Papers.«arxiv-2410.01000».btFullPrefixPred`, `Papers.«arxiv-2410.01000».btStepCondProbTree`,
  `Papers.«arxiv-2410.01000».btFiniteBSeq`, `Papers.«arxiv-2410.01000».btPropensityFactor`,
  `Papers.«arxiv-2410.01000».btLambdaProd`, `Papers.«arxiv-2410.01000».btTrueWeight`,
  `Papers.«arxiv-2410.01000».btPaperEIF`, `Papers.«arxiv-2410.01000».btTrueEIF`,
  `Papers.«arxiv-2410.01000».btLinearComb`, `Papers.«arxiv-2410.01000».btGFormulaMean`,
  `Papers.«arxiv-2410.01000».btIPWEstimand`, `Papers.«arxiv-2410.01000».btVariance`

## Source correspondence

`Main.tex` (`arXiv:2410.01000v2`), Sections 4–5: kernel-computable
rational evaluator used to check exact formulas and variances in Examples 1–2 and errata models.
-/

@[expose] public section

namespace Papers.arxiv_2410_01000

open scoped BigOperators

section BoolTreeEvaluator

/-- Complete binary decision tree of depth `n` storing exact rational values at its `2^n` leaves,
enabling $O(n \cdot 2^n)$ kernel-level evaluation of cylinder marginals and causal variances. -/
inductive BoolTree : ℕ → Type
  | /-- Depth-0 leaf carrying a rational value. -/ leaf : ℚ → BoolTree 0
  | /-- Internal node branching on coordinate `0` (`false` left, `true` right). -/
    node : {n : ℕ} → BoolTree n → BoolTree n → BoolTree (n + 1)
  deriving DecidableEq

namespace BoolTree

/-- Evaluates a `BoolTree n` at `b : Fin n → Bool`. -/
def eval : {n : ℕ} → BoolTree n → (Fin n → Bool) → ℚ
  | 0, leaf q, _ => q
  | _ + 1, node f t, b => if b 0 then eval t (fun i ↦ b i.succ) else eval f (fun i ↦ b i.succ)

@[simp]
lemma eval_leaf (q : ℚ) (b : Fin 0 → Bool) : (leaf q).eval b = q := rfl

@[simp]
lemma eval_node {n : ℕ} (f t : BoolTree n) (b : Fin (n + 1) → Bool) :
    (node f t).eval b = if b 0 then t.eval (fun i ↦ b i.succ) else f.eval (fun i ↦ b i.succ) :=
  rfl

/-- Builds a constant `BoolTree n`. -/
def const : (n : ℕ) → ℚ → BoolTree n
  | 0, q => leaf q
  | n + 1, q => let c := const n q; node c c

@[simp]
lemma eval_const {n : ℕ} (q : ℚ) (b : Fin n → Bool) : (const n q).eval b = q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [const, eval_node]
    split_ifs <;> exact ih _

/-- Constructs a `BoolTree n` from a computable function `(Fin n → Bool) → ℚ`. -/
def ofFun : {n : ℕ} → ((Fin n → Bool) → ℚ) → BoolTree n
  | 0, f => leaf (f Fin.elim0)
  | _ + 1, f => node (ofFun fun b ↦ f (Fin.cons false b)) (ofFun fun b ↦ f (Fin.cons true b))

@[simp]
lemma eval_ofFun {n : ℕ} (f : (Fin n → Bool) → ℚ) (b : Fin n → Bool) :
    (ofFun f).eval b = f b := by
  induction n with
  | zero =>
    simp only [ofFun, eval_leaf]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [ofFun, eval_node]
    cases hb : b 0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      exact congrArg f (funext fun i ↦ Fin.cases hb.symm (fun _ ↦ rfl) i)
    | true =>
      simp only [↓reduceIte, ih]
      exact congrArg f (funext fun i ↦ Fin.cases hb.symm (fun _ ↦ rfl) i)

/-- Pointwise unary map on `BoolTree n`. -/
def map (g : ℚ → ℚ) : {n : ℕ} → BoolTree n → BoolTree n
  | 0, leaf q => leaf (g q)
  | _ + 1, node f t => node (map g f) (map g t)

@[simp]
lemma eval_map {n : ℕ} (g : ℚ → ℚ) (t : BoolTree n) (b : Fin n → Bool) :
    (t.map g).eval b = g (t.eval b) := by
  induction t with
  | leaf q => rfl
  | node f t ihf iht =>
    simp only [map, eval_node]
    split_ifs
    · exact iht _
    · exact ihf _

/-- Pointwise binary map on `BoolTree n`. -/
def zipWith (g : ℚ → ℚ → ℚ) : {n : ℕ} → BoolTree n → BoolTree n → BoolTree n
  | 0, leaf q₁, leaf q₂ => leaf (g q₁ q₂)
  | _ + 1, node f₁ t₁, node f₂ t₂ => node (zipWith g f₁ f₂) (zipWith g t₁ t₂)

@[simp]
lemma eval_zipWith {n : ℕ} (g : ℚ → ℚ → ℚ) (t₁ t₂ : BoolTree n) (b : Fin n → Bool) :
    (zipWith g t₁ t₂).eval b = g (t₁.eval b) (t₂.eval b) := by
  induction n with
  | zero =>
    cases t₁; cases t₂; rfl
  | succ n ih =>
    cases t₁ with | node f₁ t₁ =>
    cases t₂ with | node f₂ t₂ =>
    simp only [zipWith, eval_node]
    split_ifs
    · exact ih t₁ t₂ _
    · exact ih f₁ f₂ _

/-- Pointwise addition of `BoolTree n`. -/
def add {n : ℕ} : BoolTree n → BoolTree n → BoolTree n := zipWith (· + ·)
/-- Pointwise subtraction of `BoolTree n`. -/
def sub {n : ℕ} : BoolTree n → BoolTree n → BoolTree n := zipWith (· - ·)
/-- Pointwise multiplication of `BoolTree n`. -/
def mul {n : ℕ} : BoolTree n → BoolTree n → BoolTree n := zipWith (· * ·)
/-- Pointwise division of `BoolTree n`. -/
def div {n : ℕ} : BoolTree n → BoolTree n → BoolTree n := zipWith (· / ·)
/-- Pointwise scalar multiplication of `BoolTree n`. -/
def smul {n : ℕ} (q : ℚ) : BoolTree n → BoolTree n := map (q * ·)

@[simp] lemma eval_add {n : ℕ} (a c : BoolTree n) (b : Fin n → Bool) :
    (a.add c).eval b = a.eval b + c.eval b := eval_zipWith _ a c b
@[simp] lemma eval_sub {n : ℕ} (a c : BoolTree n) (b : Fin n → Bool) :
    (a.sub c).eval b = a.eval b - c.eval b := eval_zipWith _ a c b
@[simp] lemma eval_mul {n : ℕ} (a c : BoolTree n) (b : Fin n → Bool) :
    (a.mul c).eval b = a.eval b * c.eval b := eval_zipWith _ a c b
@[simp] lemma eval_div {n : ℕ} (a c : BoolTree n) (b : Fin n → Bool) :
    (a.div c).eval b = a.eval b / c.eval b := eval_zipWith _ a c b
@[simp] lemma eval_smul {n : ℕ} (q : ℚ) (a : BoolTree n) (b : Fin n → Bool) :
    (a.smul q).eval b = q * a.eval b := eval_map _ a b

/-- Filters a `BoolTree n` by zeroing leaves where `pred b = false`. -/
def filter : {n : ℕ} → ((Fin n → Bool) → Bool) → BoolTree n → BoolTree n
  | 0, pred, leaf q => if pred Fin.elim0 then leaf q else leaf 0
  | _ + 1, pred, node f t =>
    node (filter (fun b ↦ pred (Fin.cons false b)) f)
      (filter (fun b ↦ pred (Fin.cons true b)) t)

@[simp]
lemma eval_filter {n : ℕ} (pred : (Fin n → Bool) → Bool) (t : BoolTree n) (b : Fin n → Bool) :
    (t.filter pred).eval b = if pred b = true then t.eval b else 0 := by
  induction n with
  | zero =>
    cases t with | leaf q =>
    dsimp [filter]
    rw [Subsingleton.elim Fin.elim0 b]
    split_ifs <;> rfl
  | succ n ih =>
    cases t with | node f t =>
    simp only [filter, eval_node]
    cases hb : b 0 with
    | false =>
      have hsub : Fin.cons false (fun i ↦ b i.succ) = b :=
        funext fun i ↦ Fin.cases hb.symm (fun _ ↦ rfl) i
      simp only [Bool.false_eq_true, ↓reduceIte, ih, hsub]
    | true =>
      have hsub : Fin.cons true (fun i ↦ b i.succ) = b :=
        funext fun i ↦ Fin.cases hb.symm (fun _ ↦ rfl) i
      simp only [↓reduceIte, ih, hsub]

/-- Total sum of all leaves of a `BoolTree n`. -/
def sum : {n : ℕ} → BoolTree n → ℚ
  | 0, leaf q => q
  | _ + 1, node f t => sum f + sum t

private def eFinConsEquiv (n : ℕ) : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun b := (b 0, fun i ↦ b i.succ)
  left_inv p := by ext <;> rfl
  right_inv b := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i

lemma sum_eq_sum_eval {n : ℕ} (t : BoolTree n) :
    t.sum = ∑ b : Fin n → Bool, t.eval b := by
  induction n with
  | zero =>
    cases t with | leaf q =>
    simp [sum, eval_leaf, Finset.univ_unique]
  | succ n ih =>
    cases t with | node f t =>
    simp only [sum]
    rw [ih f, ih t, ← (eFinConsEquiv n).sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, eFinConsEquiv, Equiv.coe_fn_mk, eval_node, Fin.cons_zero,
      Fin.cons_succ, Bool.false_eq_true, ↓reduceIte]
    exact add_comm _ _

/-- Computes the cylinder marginal over coordinates outside `mask` in $O(n \cdot 2^n)$ time. -/
def cylMarg : {n : ℕ} → (Fin n → Bool) → BoolTree n → BoolTree n
  | 0, _, leaf q => leaf q
  | _ + 1, mask, node f t =>
    let f' := cylMarg (fun i ↦ mask i.succ) f
    let t' := cylMarg (fun i ↦ mask i.succ) t
    if mask 0 then node f' t'
    else
      let s := add f' t'
      node s s

lemma eval_cylMarg {n : ℕ} (mask : Fin n → Bool) (tree : BoolTree n) (b : Fin n → Bool) :
    (tree.cylMarg mask).eval b =
      ∑ y : Fin n → Bool, if (∀ i : Fin n, mask i = true → y i = b i) then tree.eval y else 0 := by
  induction n with
  | zero =>
    cases tree with | leaf q =>
    simp [cylMarg, eval_leaf, Finset.univ_unique]
  | succ n ih =>
    cases tree with | node f t =>
    simp only [cylMarg]
    rw [← (eFinConsEquiv n).sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, eFinConsEquiv, Equiv.coe_fn_mk, eval_node, Fin.cons_zero,
      Fin.cons_succ, Bool.false_eq_true, ↓reduceIte]
    have hfsum : (∑ y : Fin n → Bool, if ∀ i : Fin (n + 1), mask i = true →
          (Fin.cons false y : Fin (n + 1) → Bool) i = b i then f.eval y else 0) =
        if (mask 0 = true → b 0 = false) then (f.cylMarg (fun i ↦ mask i.succ)).eval
            (fun i ↦ b i.succ) else 0 := by
      by_cases hm : mask 0 = true → b 0 = false
      · rw [ite_eq_left hm, ih (fun i ↦ mask i.succ) f (fun i ↦ b i.succ)]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hiff : (∀ i : Fin (n + 1), mask i = true →
              (Fin.cons false y : Fin (n + 1) → Bool) i = b i) ↔
            (∀ i : Fin n, mask i.succ = true → y i = b i.succ) := by
          refine ⟨fun h i hi ↦ by simpa using h i.succ hi, fun h i hi ↦ ?_⟩
          refine Fin.cases ?_ (fun j hj ↦ h j hj) i hi
          intro h0; exact (hm h0).symm
        simp [hiff]
      · rw [ite_eq_right hm]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        rw [ite_eq_right]
        intro h
        exact hm fun h0 ↦ (h 0 h0).symm
    have htsum : (∑ y : Fin n → Bool, if ∀ i : Fin (n + 1), mask i = true →
          (Fin.cons true y : Fin (n + 1) → Bool) i = b i then t.eval y else 0) =
        if (mask 0 = true → b 0 = true) then (t.cylMarg (fun i ↦ mask i.succ)).eval
            (fun i ↦ b i.succ) else 0 := by
      by_cases hm : mask 0 = true → b 0 = true
      · rw [ite_eq_left hm, ih (fun i ↦ mask i.succ) t (fun i ↦ b i.succ)]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hiff : (∀ i : Fin (n + 1), mask i = true →
              (Fin.cons true y : Fin (n + 1) → Bool) i = b i) ↔
            (∀ i : Fin n, mask i.succ = true → y i = b i.succ) := by
          refine ⟨fun h i hi ↦ by simpa using h i.succ hi, fun h i hi ↦ ?_⟩
          refine Fin.cases ?_ (fun j hj ↦ h j hj) i hi
          intro h0; exact (hm h0).symm
        simp [hiff]
      · rw [ite_eq_right hm]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        rw [ite_eq_right]
        intro h
        exact hm fun h0 ↦ (h 0 h0).symm
    rw [hfsum, htsum]
    cases hm0 : mask 0 <;> cases hb0 : b 0 <;> simp [hb0, add_comm]

/-- Checks whether `pred q = true` at every leaf where the corresponding leaf of `condTree` is
strictly positive. -/
def checkWherePos (pred : ℚ → Bool) : {n : ℕ} → BoolTree n → BoolTree n → Bool
  | 0, leaf c, leaf v => if 0 < c then pred v else true
  | _ + 1, node cf ct, node vf vt => checkWherePos pred cf vf && checkWherePos pred ct vt

lemma checkWherePos_iff {n : ℕ} (pred : ℚ → Bool) (condTree valTree : BoolTree n) :
    checkWherePos pred condTree valTree = true ↔
      ∀ b : Fin n → Bool, 0 < condTree.eval b → pred (valTree.eval b) = true := by
  induction n with
  | zero =>
    cases condTree with | leaf c =>
    cases valTree with | leaf v =>
    dsimp [checkWherePos, eval]
    refine ⟨fun h b hb ↦ by simpa [hb] using h, fun h ↦ ?_⟩
    split_ifs with hc
    · exact h Fin.elim0 hc
    · rfl
  | succ n ih =>
    cases condTree with | node cf ct =>
    cases valTree with | node vf vt =>
    simp only [checkWherePos, eval_node]
    rw [Bool.and_eq_true, ih cf vf, ih ct vt]
    refine ⟨fun ⟨hl, hr⟩ b hb ↦ ?_, fun h ↦ ⟨fun b' hb' ↦ ?_, fun b' hb' ↦ ?_⟩⟩
    · cases hb0 : b 0 with
      | false => exact hl _ (by simpa [hb0] using hb)
      | true => exact hr _ (by simpa [hb0] using hb)
    · simpa [Fin.cons_zero] using h (Fin.cons false b') (by simpa [Fin.cons_zero] using hb')
    · simpa [Fin.cons_zero] using h (Fin.cons true b') (by simpa [Fin.cons_zero] using hb')

end BoolTree

section BoolTreeConstructors

/-- Canonical equivalence `(Fin n → Bool) ≃ (V → Bool)` induced by `e : V ≃ Fin n`. -/
def piBoolEquiv {V : Type*} {n : ℕ} (e : V ≃ Fin n) : (Fin n → Bool) ≃ (V → Bool) where
  toFun b v := b (e v)
  invFun x i := x (e.symm i)
  left_inv b := funext fun i ↦ by simp
  right_inv x := funext fun v ↦ by simp

@[simp]
lemma piBoolEquiv_apply {V : Type*} {n : ℕ} (e : V ≃ Fin n) (b : Fin n → Bool) (v : V) :
    piBoolEquiv e b v = b (e v) := rfl

@[simp]
lemma piBoolEquiv_symm_apply {V : Type*} {n : ℕ} (e : V ≃ Fin n) (x : V → Bool) (i : Fin n) :
    (piBoolEquiv e).symm x i = x (e.symm i) := rfl

variable {n q : ℕ}

/-- Computable covariate mask `Z k \ Set.range trtNodes` on `Fin n`. -/
def btCovarMask (trtIdx : Fin (q + 1) → Fin n) (zMask : Fin (q + 1) → Fin n → Bool)
    (k : Fin (q + 1)) (i : Fin n) : Bool :=
  zMask k i && !(List.finRange (q + 1)).any (fun j ↦ trtIdx j == i)

lemma btCovarMask_apply (trtIdx : Fin (q + 1) → Fin n) (zMask : Fin (q + 1) → Fin n → Bool)
    (k : Fin (q + 1)) (i : Fin n) :
    btCovarMask trtIdx zMask k i =
      (zMask k i && !(List.finRange (q + 1)).any (fun j ↦ trtIdx j == i)) := rfl

/-- Computable `activePastEvent` predicate on `Fin n → Bool`. -/
def btPastPred (trtIdx : Fin (q + 1) → Fin n) (zMask : Fin (q + 1) → Fin n → Bool)
    (a : Fin (q + 1) → Bool) (k : Fin (q + 1)) (b : Fin n → Bool) : Bool :=
  (List.finRange (q + 1)).all fun j ↦
    if decide (j < k) && zMask k (trtIdx j) then b (trtIdx j) == a j else true

lemma btPastPred_apply (trtIdx : Fin (q + 1) → Fin n) (zMask : Fin (q + 1) → Fin n → Bool)
    (a : Fin (q + 1) → Bool) (k : Fin (q + 1)) (b : Fin n → Bool) :
    btPastPred trtIdx zMask a k b =
      ((List.finRange (q + 1)).all fun j ↦
        if decide (j < k) && zMask k (trtIdx j) then b (trtIdx j) == a j else true) := rfl

/-- Computable `activeStepEvent` predicate on `Fin n → Bool`. -/
def btStepPred (trtIdx : Fin (q + 1) → Fin n) (zMask : Fin (q + 1) → Fin n → Bool)
    (a : Fin (q + 1) → Bool) (k : Fin (q + 1)) (b : Fin n → Bool) : Bool :=
  (b (trtIdx k) == a k) && btPastPred trtIdx zMask a k b

lemma btStepPred_apply (trtIdx : Fin (q + 1) → Fin n) (zMask : Fin (q + 1) → Fin n → Bool)
    (a : Fin (q + 1) → Bool) (k : Fin (q + 1)) (b : Fin n → Bool) :
    btStepPred trtIdx zMask a k b =
      ((b (trtIdx k) == a k) && btPastPred trtIdx zMask a k b) := rfl

/-- Computable `fullTrtPrefixEvent` predicate on `Fin n → Bool`. -/
def btFullPrefixPred (trtIdx : Fin (q + 1) → Fin n)
    (a : Fin (q + 1) → Bool) (k : ℕ) (b : Fin n → Bool) : Bool :=
  (List.finRange (q + 1)).all fun j ↦
    if decide (j.1 < k) then b (trtIdx j) == a j else true

lemma btFullPrefixPred_apply (trtIdx : Fin (q + 1) → Fin n)
    (a : Fin (q + 1) → Bool) (k : ℕ) (b : Fin n → Bool) :
    btFullPrefixPred trtIdx a k b =
      ((List.finRange (q + 1)).all fun j ↦
        if decide (j.1 < k) then b (trtIdx j) == a j else true) := rfl

/-- Computable `BoolTree n` for `finiteStepCondProb`. -/
def btStepCondProbTree (pTree : BoolTree n) (trtIdx : Fin (q + 1) → Fin n)
    (zMask : Fin (q + 1) → Fin n → Bool) (a : Fin (q + 1) → Bool)
    (k : Fin (q + 1)) : BoolTree n :=
  let mask := btCovarMask trtIdx zMask k
  let step := btStepPred trtIdx zMask a k
  (pTree.filter step |>.cylMarg mask).div (pTree.cylMarg mask)

lemma btStepCondProbTree_def (pTree : BoolTree n) (trtIdx : Fin (q + 1) → Fin n)
    (zMask : Fin (q + 1) → Fin n → Bool) (a : Fin (q + 1) → Bool)
    (k : Fin (q + 1)) :
    btStepCondProbTree pTree trtIdx zMask a k =
      let mask := btCovarMask trtIdx zMask k
      let step := btStepPred trtIdx zMask a k
      (pTree.filter step |>.cylMarg mask).div (pTree.cylMarg mask) := rfl

/-- Computable `BoolTree n` for `finiteBSeq`. -/
def btFiniteBSeq (pTree yTree : BoolTree n) (trtIdx : Fin (q + 1) → Fin n)
    (zMask : Fin (q + 1) → Fin n → Bool) (a : Fin (q + 1) → Bool) : ℕ → BoolTree n
  | k =>
    if hk : k < q + 1 then
      let kf : Fin (q + 1) := ⟨k, hk⟩
      let mask := btCovarMask trtIdx zMask kf
      let step := btStepPred trtIdx zMask a kf
      let bNext := btFiniteBSeq pTree yTree trtIdx zMask a (k + 1)
      ((pTree.mul bNext).filter step |>.cylMarg mask).div ((pTree.filter step).cylMarg mask)
    else yTree
termination_by k => q + 1 - k

@[simp]
lemma btFiniteBSeq_last (pTree yTree : BoolTree n) (trtIdx : Fin (q + 1) → Fin n)
    (zMask : Fin (q + 1) → Fin n → Bool) (a : Fin (q + 1) → Bool) :
    btFiniteBSeq pTree yTree trtIdx zMask a (q + 1) = yTree := by
  rw [btFiniteBSeq]; simp

lemma btFiniteBSeq_lt (pTree yTree : BoolTree n) (trtIdx : Fin (q + 1) → Fin n)
    (zMask : Fin (q + 1) → Fin n → Bool) (a : Fin (q + 1) → Bool)
    {k : ℕ} (hk : k < q + 1) :
    btFiniteBSeq pTree yTree trtIdx zMask a k =
      let kf : Fin (q + 1) := ⟨k, hk⟩
      let mask := btCovarMask trtIdx zMask kf
      let step := btStepPred trtIdx zMask a kf
      let bNext := btFiniteBSeq pTree yTree trtIdx zMask a (k + 1)
      ((pTree.mul bNext).filter step |>.cylMarg mask).div ((pTree.filter step).cylMarg mask) := by
  rw [btFiniteBSeq]; simp [hk]

/-- Computable `BoolTree n` for `finitePropensityFactor`. -/
def btPropensityFactor (pTree : BoolTree n) (trtIdx : Fin (q + 1) → Fin n)
    (zMask : Fin (q + 1) → Fin n → Bool) (a : Fin (q + 1) → Bool)
    (k : Fin (q + 1)) : BoolTree n :=
  let mask := btCovarMask trtIdx zMask k
  ((pTree.filter (btStepPred trtIdx zMask a k)).cylMarg mask).div
    ((pTree.filter (btPastPred trtIdx zMask a k)).cylMarg mask)

lemma btPropensityFactor_def (pTree : BoolTree n) (trtIdx : Fin (q + 1) → Fin n)
    (zMask : Fin (q + 1) → Fin n → Bool) (a : Fin (q + 1) → Bool)
    (k : Fin (q + 1)) :
    btPropensityFactor pTree trtIdx zMask a k =
      let mask := btCovarMask trtIdx zMask k
      ((pTree.filter (btStepPred trtIdx zMask a k)).cylMarg mask).div
        ((pTree.filter (btPastPred trtIdx zMask a k)).cylMarg mask) := rfl

/-- Computable `BoolTree n` for `finiteLambdaProd`. -/
def btLambdaProd (pTree : BoolTree n) (trtIdx : Fin (q + 1) → Fin n)
    (zMask : Fin (q + 1) → Fin n → Bool) (a : Fin (q + 1) → Bool) (k : ℕ) : BoolTree n :=
  (List.finRange (q + 1)).foldl
    (fun acc j ↦ if j.1 < k then
      acc.mul (btPropensityFactor pTree trtIdx zMask a j) else acc)
    (BoolTree.const n 1)

lemma btLambdaProd_def (pTree : BoolTree n) (trtIdx : Fin (q + 1) → Fin n)
    (zMask : Fin (q + 1) → Fin n → Bool) (a : Fin (q + 1) → Bool) (k : ℕ) :
    btLambdaProd pTree trtIdx zMask a k =
      (List.finRange (q + 1)).foldl
        (fun acc j ↦ if j.1 < k then
          acc.mul (btPropensityFactor pTree trtIdx zMask a j) else acc)
        (BoolTree.const n 1) := rfl

/-- Computable `BoolTree n` for `finiteTrueWeight`. -/
def btTrueWeight (pTree : BoolTree n) (trtIdx : Fin (q + 1) → Fin n)
    (zMask : Fin (q + 1) → Fin n → Bool) (a : Fin (q + 1) → Bool) : ℕ → BoolTree n
  | 0 => BoolTree.const n 1
  | k + 1 =>
    if hk : k < q + 1 then
      let kf : Fin (q + 1) := ⟨k, hk⟩
      let mask := btCovarMask trtIdx zMask kf
      let step := btStepPred trtIdx zMask a kf
      let wPrev := btTrueWeight pTree trtIdx zMask a k
      (((pTree.mul wPrev).cylMarg mask).filter step).div ((pTree.filter step).cylMarg mask)
    else btTrueWeight pTree trtIdx zMask a k

@[simp]
lemma btTrueWeight_zero (pTree : BoolTree n) (trtIdx : Fin (q + 1) → Fin n)
    (zMask : Fin (q + 1) → Fin n → Bool) (a : Fin (q + 1) → Bool) :
    btTrueWeight pTree trtIdx zMask a 0 = BoolTree.const n 1 := rfl

lemma btTrueWeight_succ (pTree : BoolTree n) (trtIdx : Fin (q + 1) → Fin n)
    (zMask : Fin (q + 1) → Fin n → Bool) (a : Fin (q + 1) → Bool)
    {k : ℕ} (hk : k < q + 1) :
    btTrueWeight pTree trtIdx zMask a (k + 1) =
      let kf : Fin (q + 1) := ⟨k, hk⟩
      let mask := btCovarMask trtIdx zMask kf
      let step := btStepPred trtIdx zMask a kf
      let wPrev := btTrueWeight pTree trtIdx zMask a k
      (((pTree.mul wPrev).cylMarg mask).filter step).div ((pTree.filter step).cylMarg mask) := by
  rw [btTrueWeight]; simp [hk]

/-- Computable `BoolTree n` for `finitePaperEIF`. -/
def btPaperEIF (pTree yTree : BoolTree n) (trtIdx : Fin (q + 1) → Fin n)
    (zMask : Fin (q + 1) → Fin n → Bool) (a : Fin (q + 1) → Bool)
    (chi : ℚ) : BoolTree n :=
  let bFn := btFiniteBSeq pTree yTree trtIdx zMask a
  let lamFn := btLambdaProd pTree trtIdx zMask a
  let tail := (((BoolTree.const n 1).filter (btFullPrefixPred trtIdx a (q + 1))).div
    (lamFn (q + 1))).mul (yTree.sub (bFn q))
  (List.finRange (q + 1)).foldl
    (fun acc k ↦
      let prev := if k.1 = 0 then BoolTree.const n chi else bFn (k.1 - 1)
      let term := (((BoolTree.const n 1).filter (btFullPrefixPred trtIdx a k.1)).div
        (lamFn k.1)).mul ((bFn k.1).sub prev)
      acc.add term)
    tail

lemma btPaperEIF_def (pTree yTree : BoolTree n) (trtIdx : Fin (q + 1) → Fin n)
    (zMask : Fin (q + 1) → Fin n → Bool) (a : Fin (q + 1) → Bool) (chi : ℚ) :
    btPaperEIF pTree yTree trtIdx zMask a chi =
      let bFn := btFiniteBSeq pTree yTree trtIdx zMask a
      let lamFn := btLambdaProd pTree trtIdx zMask a
      let tail := (((BoolTree.const n 1).filter (btFullPrefixPred trtIdx a (q + 1))).div
        (lamFn (q + 1))).mul (yTree.sub (bFn q))
      (List.finRange (q + 1)).foldl
        (fun acc k ↦
          let prev := if k.1 = 0 then BoolTree.const n chi else bFn (k.1 - 1)
          let term := (((BoolTree.const n 1).filter (btFullPrefixPred trtIdx a k.1)).div
            (lamFn k.1)).mul ((bFn k.1).sub prev)
          acc.add term)
        tail := rfl

/-- Computable `BoolTree n` for `finiteTrueEIF`. -/
def btTrueEIF (pTree yTree : BoolTree n) (trtIdx : Fin (q + 1) → Fin n)
    (zMask : Fin (q + 1) → Fin n → Bool) (a : Fin (q + 1) → Bool)
    (chi : ℚ) : BoolTree n :=
  let bFn := btFiniteBSeq pTree yTree trtIdx zMask a
  let wFn := btTrueWeight pTree trtIdx zMask a
  let tail := (wFn (q + 1)).mul (yTree.sub (bFn q))
  (List.finRange (q + 1)).foldl
    (fun acc k ↦
      let prev := if k.1 = 0 then BoolTree.const n chi else bFn (k.1 - 1)
      acc.add ((wFn k.1).mul ((bFn k.1).sub prev)))
    tail

lemma btTrueEIF_def (pTree yTree : BoolTree n) (trtIdx : Fin (q + 1) → Fin n)
    (zMask : Fin (q + 1) → Fin n → Bool) (a : Fin (q + 1) → Bool) (chi : ℚ) :
    btTrueEIF pTree yTree trtIdx zMask a chi =
      let bFn := btFiniteBSeq pTree yTree trtIdx zMask a
      let wFn := btTrueWeight pTree trtIdx zMask a
      let tail := (wFn (q + 1)).mul (yTree.sub (bFn q))
      (List.finRange (q + 1)).foldl
        (fun acc k ↦
          let prev := if k.1 = 0 then BoolTree.const n chi else bFn (k.1 - 1)
          acc.add ((wFn k.1).mul ((bFn k.1).sub prev)))
        tail := rfl

/-- Computable `BoolTree n` for linear combinations `∑ i, c i * trees i`. -/
def btLinearComb {ι : Type*} (l : List ι) (c : ι → ℚ) (trees : ι → BoolTree n) : BoolTree n :=
  l.foldl (fun acc i ↦ acc.add ((trees i).smul (c i))) (BoolTree.const n 0)

lemma btLinearComb_def {ι : Type*} (l : List ι) (c : ι → ℚ) (trees : ι → BoolTree n) :
    btLinearComb l c trees =
      l.foldl (fun acc i ↦ acc.add ((trees i).smul (c i))) (BoolTree.const n 0) := rfl

/-- Computable `ℚ` $g$-formula mean on `BoolTree n`. -/
def btGFormulaMean (pTree yTree : BoolTree n) (trtIdx : Fin (q + 1) → Fin n)
    (zMask : Fin (q + 1) → Fin n → Bool) (a : Fin (q + 1) → Bool) : ℚ :=
  (pTree.mul (btFiniteBSeq pTree yTree trtIdx zMask a 0)).sum

lemma btGFormulaMean_def (pTree yTree : BoolTree n) (trtIdx : Fin (q + 1) → Fin n)
    (zMask : Fin (q + 1) → Fin n → Bool) (a : Fin (q + 1) → Bool) :
    btGFormulaMean pTree yTree trtIdx zMask a =
      (pTree.mul (btFiniteBSeq pTree yTree trtIdx zMask a 0)).sum := rfl

/-- Computable `ℚ` IPW estimand on `BoolTree n`. -/
def btIPWEstimand (pTree yTree : BoolTree n) (trtIdx : Fin (q + 1) → Fin n)
    (zMask : Fin (q + 1) → Fin n → Bool) (a : Fin (q + 1) → Bool) : ℚ :=
  let lam := btLambdaProd pTree trtIdx zMask a (q + 1)
  (pTree.mul (((BoolTree.const n 1).div lam).mul yTree |>.filter
    (btFullPrefixPred trtIdx a (q + 1)))).sum

lemma btIPWEstimand_def (pTree yTree : BoolTree n) (trtIdx : Fin (q + 1) → Fin n)
    (zMask : Fin (q + 1) → Fin n → Bool) (a : Fin (q + 1) → Bool) :
    btIPWEstimand pTree yTree trtIdx zMask a =
      let lam := btLambdaProd pTree trtIdx zMask a (q + 1)
      (pTree.mul (((BoolTree.const n 1).div lam).mul yTree |>.filter
        (btFullPrefixPred trtIdx a (q + 1)))).sum := rfl

/-- Computable `ℚ` variance `E[f^2] - (E[f])^2` on `BoolTree n`. -/
def btVariance (pTree psiTree : BoolTree n) : ℚ :=
  let m := (pTree.mul psiTree).sum
  (pTree.mul (psiTree.mul psiTree)).sum - m * m

lemma btVariance_def (pTree psiTree : BoolTree n) :
    btVariance pTree psiTree =
      let m := (pTree.mul psiTree).sum
      (pTree.mul (psiTree.mul psiTree)).sum - m * m := rfl

lemma eval_foldl_add {α : Type*} (l : List α) (f : α → BoolTree n) (init : BoolTree n)
    (b : Fin n → Bool) :
    (l.foldl (fun acc i ↦ acc.add (f i)) init).eval b =
      init.eval b + (l.map fun i ↦ (f i).eval b).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp [List.foldl_cons, ih, add_assoc]

lemma eval_foldl_mul_ite {k : ℕ} (l : List (Fin (q + 1))) (f : Fin (q + 1) → BoolTree n)
    (init : BoolTree n) (b : Fin n → Bool) :
    (l.foldl (fun acc j ↦ if j.1 < k then acc.mul (f j) else acc) init).eval b =
      init.eval b * (l.map fun j ↦ if j.1 < k then (f j).eval b else 1).prod := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x.1 < k
    · simp [List.foldl_cons, hx, ih, mul_assoc]
    · simp [List.foldl_cons, hx, ih]

end BoolTreeConstructors

end BoolTreeEvaluator

end Papers.arxiv_2410_01000
