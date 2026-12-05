module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Finite and Symmetric Euler
   Sums and Finite and Symmetric (Alternating) Multiple $T$-Values", arXiv:2403.18075 (v1),
   https://arxiv.org/abs/2403.18075, DOI: https://doi.org/10.3390/axioms13040210. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18075.FESBasisSolver

/-!
# Pure-Integer Balanced Trees, Sparse Rows, and Integer Stuffle Expressions

This module provides the core data types and algebraic evaluation primitives for pure-`ℤ`
balanced-tree certificates supporting Theorem 3.10 (`\label{thm:FESbasis}`) and Theorem 3.13
(`\label{thm:FMTVbasis}`) of Jianqiang Zhao, *Finite and Symmetric Euler Sums and Finite and
Symmetric (Alternating) Multiple $T$-Values* (`arXiv:2403.18075v1`, *Axioms* 2024, 13(4), 210):

- Sparse integer matrix entries (`P`, `IntRow`), integer stuffle expressions (`IntExpr`), and
  balanced binary lookup trees (`BinTree`).
- Sparse integer scaling, sorted merging (`sparseIntAdd`), balanced reduction (`sumBalanced`),
  and integer stuffle multiplication (`intStuffleMul`, `rowStuffleDecomp`) with soundness proofs in
  `KanekoZagierRing`.
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

section IntegerCertificatesCore

/-- Sparse `(column, coefficient)` entry for pure-`ℤ` relation matrices. -/
structure P where
  /-- Column index into the weight-$w$ signed-composition enumeration. -/
  i : ℕ
  /-- Integer coefficient. -/
  c : ℤ
  deriving DecidableEq

/-- Sparse integer matrix row. -/
abbrev IntRow : Type := List P

/-- Integer linear combination of signed compositions. -/
abbrev IntExpr : Type := List (ℤ × List SignedIndex)

/-- Balanced binary lookup tree supporting `O(log N)` kernel indexing in `by decide`. -/
inductive BinTree (α : Type*) : Type _
  | leaf : α → BinTree α
  | node : BinTree α → BinTree α → BinTree α

/-- Depth-indexed tree lookup returning `dflt` on out-of-shape access. -/
def BinTree.get {α : Type*} (dflt : α) : ℕ → ℕ → BinTree α → ℕ → α
  | 0, _, .leaf x, _ => x
  | d + 1, half, .node l r, idx =>
      if idx < half then BinTree.get dflt d (half / 2) l idx
      else BinTree.get dflt d (half / 2) r (idx - half)
  | _, _, _, _ => dflt

/-- Depth-indexed tree constructor from a flat list padded with `dflt`. -/
def BinTree.ofList {α : Type*} (dflt : α) : ℕ → ℕ → List α → BinTree α
  | 0, _, x :: _ => .leaf x
  | 0, _, [] => .leaf dflt
  | d + 1, half, xs =>
      .node (BinTree.ofList dflt d (half / 2) (xs.take half))
        (BinTree.ofList dflt d (half / 2) (xs.drop half))

/-- Step data for one elimination row of the pure-`ℤ` sparse `(L, U)` certificate. -/
structure LUStep where
  /-- Pivot column index eliminated at this step. -/
  pv : ℕ
  /-- Row index in `aTree` where this pivot row originated. -/
  baseR : ℕ
  /-- Nonzero integer denominator multiplier `d_i` for `u_i`. -/
  di : ℤ
  /-- Integer multiplier `m_0` on `aTree[baseR]`. -/
  m0 : ℤ
  /-- Lower-triangular multipliers `(earlierStep, coeff)` against `uTree`. -/
  uterms : IntRow
  deriving DecidableEq

/-- Default empty `LUStep` for tree padding. -/
def LUStep.default : LUStep := ⟨0, 0, 0, 0, []⟩

/-- Binary search on an untrusted sorted `(encodeSignedList s, idx)` tree. -/
def bsearchAux (tree : BinTree (ℕ × ℕ)) (target D H : ℕ) :
    ℕ → ℕ → ℕ → Option ℕ
  | 0, _, lo =>
      let p := tree.get (999999999, 0) D H lo
      if p.1 == target then some p.2 else none
  | d + 1, half, lo =>
      let mid := lo + half
      let p := tree.get (999999999, 0) D H mid
      if target < p.1 then bsearchAux tree target D H d (half / 2) lo
      else if p.1 < target then bsearchAux tree target D H d (half / 2) mid
      else some p.2

/-- Integer scaling of a sparse row. -/
def sparseIntScale (c : ℤ) (r : IntRow) : IntRow :=
  if c == 0 then [] else r.map fun p ↦ P.mk p.i (c * p.c)

/-- Fuel-bounded sparse addition of two index-sorted `IntRow`s. -/
def sparseIntAddAux : ℕ → IntRow → IntRow → IntRow
  | 0, r₁, r₂ => match r₁, r₂ with | [], r => r | r, [] => r | _, _ => []
  | _ + 1, [], r₂ => r₂
  | _ + 1, r₁, [] => r₁
  | n + 1, p₁ :: t₁, p₂ :: t₂ =>
      if p₁.i < p₂.i then p₁ :: sparseIntAddAux n t₁ (p₂ :: t₂)
      else if p₂.i < p₁.i then p₂ :: sparseIntAddAux n (p₁ :: t₁) t₂
      else
        let c := p₁.c + p₂.c
        if c == 0 then sparseIntAddAux n t₁ t₂ else P.mk p₁.i c :: sparseIntAddAux n t₁ t₂

/-- Sparse addition of two index-sorted `IntRow`s. -/
def sparseIntAdd (r₁ r₂ : IntRow) : IntRow :=
  sparseIntAddAux (r₁.length + r₂.length) r₁ r₂

/-- Pairwise adjacent sparse addition for one tree-reduction level. -/
def pairAdd : List IntRow → List IntRow
  | [] => []
  | [x] => [x]
  | x :: y :: tail => sparseIntAdd x y :: pairAdd tail

/-- Balanced binary-tree reduction summing a list of `IntRow`s. -/
def sumBalanced : ℕ → List IntRow → IntRow
  | 0, xs => xs.foldr sparseIntAdd []
  | _ + 1, [] => []
  | _ + 1, [x] => x
  | d + 1, x :: y :: tail => sumBalanced d (pairAdd (x :: y :: tail))

/-- Evaluates any `ℕ → KanekoZagierRing` column basis linearly along an `IntRow`. -/
noncomputable def genRowEval (f : ℕ → KanekoZagierRing) (r : IntRow) : KanekoZagierRing :=
  (r.map fun p ↦ (p.c : ℚ) • f p.i).sum

/-- Evaluates an `IntRow` via the column-index tree `sTree`. -/
noncomputable def intRowEval (sTree : BinTree (List SignedIndex)) (D H : ℕ)
    (r : IntRow) : KanekoZagierRing :=
  genRowEval (fun i ↦ finiteEulerSum (sTree.get [] D H i)) r

/-- Evaluates an `IntExpr` directly in `KanekoZagierRing`. -/
noncomputable def intExprEval (e : IntExpr) : KanekoZagierRing :=
  (e.map fun p ↦ (p.1 : ℚ) • finiteEulerSum p.2).sum

/-- Evaluates a dense integer coefficient vector against a generator list. -/
noncomputable def intVecEval (gens : List KanekoZagierRing) (v : List ℤ) : KanekoZagierRing :=
  (List.zipWith (fun (c : ℤ) g ↦ (c : ℚ) • g) v gens).sum

lemma genRowEval_def (f : ℕ → KanekoZagierRing) (r : IntRow) :
    genRowEval f r = (r.map fun p ↦ (p.c : ℚ) • f p.i).sum := rfl

lemma intRowEval_def (sTree : BinTree (List SignedIndex)) (D H : ℕ) (r : IntRow) :
    intRowEval sTree D H r = genRowEval (fun i ↦ finiteEulerSum (sTree.get [] D H i)) r := rfl

lemma intExprEval_def (e : IntExpr) :
    intExprEval e = (e.map fun p ↦ (p.1 : ℚ) • finiteEulerSum p.2).sum := rfl

lemma intExprEval_eq_stuffleEval (e : IntExpr) :
    intExprEval e = stuffleEval (e.map fun p ↦ ((p.1 : ℚ), p.2)) := by
  rw [intExprEval_def, stuffleEval_def, List.map_map]; rfl

lemma intExprEval_nil : intExprEval [] = 0 := by simp [intExprEval]

lemma intExprEval_cons (c : ℤ) (s : List SignedIndex) (rest : IntExpr) :
    intExprEval ((c, s) :: rest) = (c : ℚ) • finiteEulerSum s + intExprEval rest := by
  simp [intExprEval]

lemma intExprEval_append (e₁ e₂ : IntExpr) :
    intExprEval (e₁ ++ e₂) = intExprEval e₁ + intExprEval e₂ := by
  simp [intExprEval, List.map_append, List.sum_append]

lemma intVecEval_nil_left (v : List ℤ) : intVecEval [] v = 0 := by
  cases v <;> simp [intVecEval]

lemma intVecEval_nil_right (gens : List KanekoZagierRing) : intVecEval gens [] = 0 := by
  simp [intVecEval]

lemma intVecEval_cons (g : KanekoZagierRing) (gs : List KanekoZagierRing)
    (c : ℤ) (cs : List ℤ) :
    intVecEval (g :: gs) (c :: cs) = (c : ℚ) • g + intVecEval gs cs := by
  simp [intVecEval]

lemma intVecEval_eq_vecEval (gens : List KanekoZagierRing) (v : List ℤ) :
    intVecEval gens v = vecEval gens (v.map Int.cast) := by
  induction v generalizing gens with
  | nil => rw [intVecEval_nil_right, vecEval_def]; simp
  | cons c cs ih =>
    cases gens with
    | nil => rw [intVecEval_nil_left, vecEval_def]; simp
    | cons g gs =>
      rw [intVecEval_cons, List.map_cons, vecEval_def, List.zipWith_cons_cons, List.sum_cons,
        ← vecEval_def, ih gs]

lemma intVecEval_mem_span (gens : List KanekoZagierRing) (v : List ℤ) :
    intVecEval gens v ∈ Submodule.span ℚ ({x | x ∈ gens} : Set KanekoZagierRing) := by
  induction v generalizing gens with
  | nil => simp [intVecEval_nil_right]
  | cons c cs ih =>
    cases gens with
    | nil => simp [intVecEval_nil_left]
    | cons g gs =>
      rw [intVecEval_cons]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span List.mem_cons_self))
        ?_
      exact Submodule.span_mono (fun _ hz ↦ List.mem_cons_of_mem _ hz) (ih gs)

lemma intVecEval_map_mul (gens : List KanekoZagierRing) (d : ℤ) (v : List ℤ) :
    intVecEval gens (v.map (· * d)) = (d : ℚ) • intVecEval gens v := by
  induction v generalizing gens with
  | nil => simp [intVecEval_nil_right]
  | cons c cs ih =>
    cases gens with
    | nil => simp [intVecEval_nil_left]
    | cons g gs =>
      rw [List.map_cons, intVecEval_cons, intVecEval_cons, ih gs, smul_add, smul_smul,
        Int.cast_mul, mul_comm (c : ℚ) (d : ℚ)]

lemma intVecEval_map_mul_left (gens : List KanekoZagierRing) (c : ℤ) (v : List ℤ) :
    intVecEval gens (v.map (c * ·)) = (c : ℚ) • intVecEval gens v := by
  have h : (fun x : ℤ ↦ c * x) = fun x ↦ x * c := funext fun x ↦ Int.mul_comm c x
  rw [h]; exact intVecEval_map_mul gens c v

lemma intVecEval_add (gens : List KanekoZagierRing) {v₁ v₂ : List ℤ}
    (hlen : v₁.length = v₂.length) :
    intVecEval gens (List.zipWith (· + ·) v₁ v₂) = intVecEval gens v₁ + intVecEval gens v₂ := by
  induction v₁ generalizing v₂ gens with
  | nil => cases v₂ with | nil => simp [intVecEval_nil_right] | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases v₂ with
    | nil => simp at hlen
    | cons y ys =>
      cases gens with
      | nil => simp [intVecEval_nil_left]
      | cons g gs =>
        rw [List.zipWith_cons_cons, intVecEval_cons, intVecEval_cons, intVecEval_cons,
          ih gs (Nat.succ.inj hlen), Int.cast_add, add_smul]
        abel

lemma intVecEval_zeroVec (gens : List KanekoZagierRing) :
    intVecEval gens (List.replicate gens.length (0 : ℤ)) = 0 := by
  rw [intVecEval_eq_vecEval, List.map_replicate, Int.cast_zero]
  exact vecEval_zeroVec gens

lemma intVecEval_unit (gens : List KanekoZagierRing) {k : ℕ} (hk : k < gens.length) (d : ℤ) :
    intVecEval gens ((List.range gens.length).map fun j ↦ if j = k then d else 0) =
      (d : ℚ) • gens[k] := by
  rw [intVecEval_eq_vecEval, List.map_map]
  have heq : (Int.cast ∘ fun j ↦ if j = k then d else (0 : ℤ)) =
      fun j ↦ (d : ℚ) * (if j = k then 1 else 0) := by
    ext j; dsimp only [Function.comp_apply]; split_ifs <;> simp
  have hmap : ((List.range gens.length).map fun j ↦ (d : ℚ) * (if j = k then 1 else 0)) =
      vecScale (d : ℚ) (unitVec gens.length k) := by
    rw [vecScale_def, unitVec_def, List.map_map]; rfl
  rw [heq, hmap, vecEval_vecScale, vecEval_unitVec gens hk]

lemma genRowEval_nil (f : ℕ → KanekoZagierRing) : genRowEval f [] = 0 := by
  simp [genRowEval]

lemma genRowEval_cons (f : ℕ → KanekoZagierRing) (p : P) (r : IntRow) :
    genRowEval f (p :: r) = (p.c : ℚ) • f p.i + genRowEval f r := by
  simp [genRowEval]

lemma genRowEval_sparseIntScale (f : ℕ → KanekoZagierRing) (c : ℤ) (r : IntRow) :
    genRowEval f (sparseIntScale c r) = (c : ℚ) • genRowEval f r := by
  dsimp only [sparseIntScale]; split_ifs with hc
  · rw [beq_iff_eq.mp hc, Int.cast_zero, zero_smul, genRowEval_nil]
  · induction r with
    | nil => simp [genRowEval]
    | cons p ps ih =>
      simp only [List.map_cons, genRowEval_cons, smul_add, ih]
      rw [Int.cast_mul, mul_smul]

private lemma genRowEval_sparseIntAddAux (f : ℕ → KanekoZagierRing) :
    ∀ (n : ℕ) (r₁ r₂ : IntRow), r₁.length + r₂.length ≤ n →
      genRowEval f (sparseIntAddAux n r₁ r₂) = genRowEval f r₁ + genRowEval f r₂
  | 0, [], [], _ => by simp [sparseIntAddAux, genRowEval]
  | 0, _ :: _, _, h => by simp at h
  | 0, _, _ :: _, h => by simp at h
  | _ + 1, [], r₂, _ => by simp [sparseIntAddAux, genRowEval]
  | _ + 1, r₁, [], _ => by cases r₁ <;> simp [sparseIntAddAux, genRowEval]
  | n + 1, p₁ :: t₁, p₂ :: t₂, hlen => by
      dsimp only [sparseIntAddAux]
      split_ifs with hlt1 hlt2 hc0
      · have ih := genRowEval_sparseIntAddAux f n t₁ (p₂ :: t₂) (by simp at hlen ⊢; omega)
        simp only [genRowEval_cons] at ih ⊢
        rw [ih]; abel
      · have ih := genRowEval_sparseIntAddAux f n (p₁ :: t₁) t₂ (by simp at hlen ⊢; omega)
        simp only [genRowEval_cons] at ih ⊢
        rw [ih]; abel
      · have hi : p₁.i = p₂.i := by omega
        have hc : p₁.c + p₂.c = 0 := beq_iff_eq.mp hc0
        have ih := genRowEval_sparseIntAddAux f n t₁ t₂ (by simp at hlen ⊢; omega)
        simp only [genRowEval_cons] at ih ⊢
        have hsum0 : (p₁.c : ℚ) • f p₁.i + (p₂.c : ℚ) • f p₂.i = 0 := by
          rw [hi, ← add_smul, ← Int.cast_add, hc, Int.cast_zero, zero_smul]
        rw [ih]
        calc genRowEval f t₁ + genRowEval f t₂
            = ((p₁.c : ℚ) • f p₁.i + (p₂.c : ℚ) • f p₂.i) +
                (genRowEval f t₁ + genRowEval f t₂) := by rw [hsum0, zero_add]
          _ = _ := by abel
      · have hi : p₁.i = p₂.i := by omega
        have ih := genRowEval_sparseIntAddAux f n t₁ t₂ (by simp at hlen ⊢; omega)
        simp only [genRowEval_cons] at ih ⊢
        rw [ih, hi, Int.cast_add, add_smul]; abel

lemma genRowEval_sparseIntAdd (f : ℕ → KanekoZagierRing) (r₁ r₂ : IntRow) :
    genRowEval f (sparseIntAdd r₁ r₂) = genRowEval f r₁ + genRowEval f r₂ := by
  dsimp only [sparseIntAdd]
  exact genRowEval_sparseIntAddAux f (r₁.length + r₂.length) r₁ r₂ le_rfl

private lemma pairAdd_eval_aux (f : ℕ → KanekoZagierRing) :
    ∀ (m : ℕ) (xs : List IntRow), xs.length ≤ m →
      ((pairAdd xs).map (genRowEval f)).sum = (xs.map (genRowEval f)).sum
  | _, [], _ => rfl
  | _, [x], _ => rfl
  | 0, _ :: _ :: _, h => by simp at h
  | m + 1, x :: y :: tail, hlen => by
      have hlen' : tail.length ≤ m := by simp at hlen ⊢; omega
      have ih := pairAdd_eval_aux f m tail hlen'
      change genRowEval f (sparseIntAdd x y) + ((pairAdd tail).map (genRowEval f)).sum =
        genRowEval f x + (genRowEval f y + (tail.map (genRowEval f)).sum)
      rw [genRowEval_sparseIntAdd, ih, add_assoc]

lemma genRowEval_sumBalanced (f : ℕ → KanekoZagierRing) :
    ∀ (d : ℕ) (xs : List IntRow),
      genRowEval f (sumBalanced d xs) = (xs.map (genRowEval f)).sum
  | 0, xs => by
      dsimp only [sumBalanced]
      induction xs with
      | nil => simp [genRowEval]
      | cons x xs ih =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
        rw [genRowEval_sparseIntAdd, ih]
  | _ + 1, [] => by simp [sumBalanced, genRowEval]
  | _ + 1, [x] => by simp [sumBalanced]
  | d + 1, x :: y :: tail => by
      rw [sumBalanced, genRowEval_sumBalanced f d (pairAdd (x :: y :: tail)),
        pairAdd_eval_aux f (x :: y :: tail).length _ le_rfl]

private lemma sparseIntAddAux_mem_lt (N : ℕ) :
    ∀ (n : ℕ) (r₁ r₂ : IntRow), r₁.length + r₂.length ≤ n →
      (∀ p ∈ r₁, p.i < N) → (∀ p ∈ r₂, p.i < N) →
      ∀ p ∈ sparseIntAddAux n r₁ r₂, p.i < N
  | 0, [], [], _, _, _, _, hp => by simp [sparseIntAddAux] at hp
  | 0, _ :: _, _, h, _, _, _, _ => by simp at h
  | 0, _, _ :: _, h, _, _, _, _ => by simp at h
  | _ + 1, [], r₂, _, _, h₂, p, hp => h₂ p hp
  | _ + 1, r₁, [], _, h₁, _, p, hp => by cases r₁ <;> exact h₁ p hp
  | n + 1, p₁ :: t₁, p₂ :: t₂, hlen, h₁, h₂, p, hp => by
      dsimp only [sparseIntAddAux] at hp
      split_ifs at hp with hlt1 hlt2 hc0
      · rcases List.mem_cons.mp hp with hp_eq | hmem
        · exact hp_eq ▸ h₁ p₁ List.mem_cons_self
        · exact sparseIntAddAux_mem_lt N n t₁ (p₂ :: t₂) (by simp at hlen ⊢; omega)
            (fun q hq ↦ h₁ q (List.mem_cons_of_mem _ hq)) h₂ p hmem
      · rcases List.mem_cons.mp hp with hp_eq | hmem
        · exact hp_eq ▸ h₂ p₂ List.mem_cons_self
        · exact sparseIntAddAux_mem_lt N n (p₁ :: t₁) t₂ (by simp at hlen ⊢; omega)
            h₁ (fun q hq ↦ h₂ q (List.mem_cons_of_mem _ hq)) p hmem
      · exact sparseIntAddAux_mem_lt N n t₁ t₂ (by simp at hlen ⊢; omega)
          (fun q hq ↦ h₁ q (List.mem_cons_of_mem _ hq))
          (fun q hq ↦ h₂ q (List.mem_cons_of_mem _ hq)) p hp
      · rcases List.mem_cons.mp hp with hp_eq | hmem
        · exact hp_eq ▸ h₁ p₁ List.mem_cons_self
        · exact sparseIntAddAux_mem_lt N n t₁ t₂ (by simp at hlen ⊢; omega)
            (fun q hq ↦ h₁ q (List.mem_cons_of_mem _ hq))
            (fun q hq ↦ h₂ q (List.mem_cons_of_mem _ hq)) p hmem

private lemma sparseIntAdd_mem_lt {N : ℕ} {r₁ r₂ : IntRow}
    (h₁ : ∀ p ∈ r₁, p.i < N) (h₂ : ∀ p ∈ r₂, p.i < N) :
    ∀ p ∈ sparseIntAdd r₁ r₂, p.i < N := by
  dsimp only [sparseIntAdd]
  exact sparseIntAddAux_mem_lt N (r₁.length + r₂.length) r₁ r₂ le_rfl h₁ h₂

private lemma pairAdd_mem_lt {N : ℕ} :
    ∀ (m : ℕ) (xs : List IntRow), xs.length ≤ m →
      (∀ r ∈ xs, ∀ p ∈ r, p.i < N) → ∀ r ∈ pairAdd xs, ∀ p ∈ r, p.i < N
  | _, [], _, _, _, hr => by simp [pairAdd] at hr
  | _, [x], _, hx, r, hr => by
      simp only [pairAdd, List.mem_singleton] at hr; subst hr
      exact hx r List.mem_cons_self
  | 0, _ :: _ :: _, h, _, _, _ => by simp at h
  | m + 1, x :: y :: tail, hlen, hxs, r, hr => by
      simp only [pairAdd, List.mem_cons] at hr
      rcases hr with rfl | htail
      · exact sparseIntAdd_mem_lt (hxs x List.mem_cons_self)
          (hxs y (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact pairAdd_mem_lt m tail (by simp at hlen ⊢; omega)
          (fun z hz ↦ hxs z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))) r htail

lemma sumBalanced_mem_lt (N : ℕ) :
    ∀ (d : ℕ) (xs : List IntRow), (∀ r ∈ xs, ∀ p ∈ r, p.i < N) →
      ∀ p ∈ sumBalanced d xs, p.i < N
  | 0, xs, hxs, p, hp => by
      dsimp only [sumBalanced] at hp
      induction xs generalizing p with
      | nil => simp at hp
      | cons x xs ih =>
        dsimp only [List.foldr_cons] at hp
        exact sparseIntAdd_mem_lt (hxs x List.mem_cons_self)
          (fun q hq ↦ ih (fun z hz ↦ hxs z (List.mem_cons_of_mem _ hz)) q hq) p hp
  | _ + 1, [], _, p, hp => by simp [sumBalanced] at hp
  | _ + 1, [x], hxs, p, hp => by
      simp only [sumBalanced] at hp
      exact hxs x List.mem_cons_self p hp
  | d + 1, x :: y :: tail, hxs, p, hp => by
      rw [sumBalanced] at hp
      exact sumBalanced_mem_lt N d (pairAdd (x :: y :: tail))
        (pairAdd_mem_lt (x :: y :: tail).length _ le_rfl hxs) p hp

/-- Accumulator converting each `(c, s)` term of an `IntExpr` into a singleton `IntRow`. -/
def intExprTermsAcc (sTree : BinTree (List SignedIndex)) (cTree : BinTree (ℕ × ℕ))
    (D H N : ℕ) : IntExpr → List IntRow → Option (List IntRow)
  | [], acc => some acc
  | (c, s) :: rest, acc =>
      match bsearchAux cTree (encodeSignedList s) D H D H 0 with
      | some idx =>
          if idx < N && sTree.get [] D H idx == s then
            let acc2 := if c == 0 then acc else [P.mk idx c] :: acc
            intExprTermsAcc sTree cTree D H N rest acc2
          else none
      | none => none

/-- Converts an `IntExpr` into a sorted `IntRow` indexed by `sTree`/`cTree`. -/
def intExprToRow (sTree : BinTree (List SignedIndex)) (cTree : BinTree (ℕ × ℕ))
    (D H N : ℕ) (e : IntExpr) : Option IntRow :=
  match intExprTermsAcc sTree cTree D H N e [] with
  | some rows => some (sumBalanced 8 rows)
  | none => none

private lemma intExprTermsAcc_sound (sTree : BinTree (List SignedIndex))
    (cTree : BinTree (ℕ × ℕ)) (D H N : ℕ) :
    ∀ (e : IntExpr) (acc rows : List IntRow),
      intExprTermsAcc sTree cTree D H N e acc = some rows →
      (∀ r ∈ acc, ∀ p ∈ r, p.i < N) →
      (∀ r ∈ rows, ∀ p ∈ r, p.i < N) ∧
        (rows.map (intRowEval sTree D H)).sum =
          intExprEval e + (acc.map (intRowEval sTree D H)).sum
  | [], acc, rows, h, hacc => by
      dsimp only [intExprTermsAcc] at h; cases h
      exact ⟨hacc, by simp [intExprEval]⟩
  | (c, s) :: rest, acc, rows, h, hacc => by
      dsimp only [intExprTermsAcc] at h
      cases hb : bsearchAux cTree (encodeSignedList s) D H D H 0 with
      | none => simp [hb] at h
      | some idx =>
        simp only [hb] at h
        by_cases hchk : (idx < N && sTree.get [] D H idx == s) = true
        · simp only [hchk, ↓reduceIte] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
          by_cases hc0 : (c == 0) = true
          · simp only [hc0, ↓reduceIte] at h
            obtain ⟨hrows_lt, hsum⟩ :=
              intExprTermsAcc_sound sTree cTree D H N rest acc rows h hacc
            refine ⟨hrows_lt, ?_⟩
            rw [hsum, intExprEval_cons, beq_iff_eq.mp hc0, Int.cast_zero, zero_smul, zero_add]
          · simp only [hc0] at h
            have hacc2_lt : ∀ r ∈ [P.mk idx c] :: acc, ∀ p ∈ r, p.i < N := by
              intro r hr p hp
              rcases List.mem_cons.mp hr with rfl | hmem
              · simp only [List.mem_singleton] at hp; subst hp; exact hchk.1
              · exact hacc r hmem p hp
            obtain ⟨hrows_lt, hsum⟩ :=
              intExprTermsAcc_sound sTree cTree D H N rest ([P.mk idx c] :: acc) rows h hacc2_lt
            refine ⟨hrows_lt, ?_⟩
            rw [hsum, intExprEval_cons]
            simp only [List.map_cons, List.sum_cons, intRowEval, genRowEval, List.map_nil,
              List.sum_nil, add_zero, hchk.2]
            abel
        · simp [hchk] at h

lemma intExprToRow_sound (sTree : BinTree (List SignedIndex)) (cTree : BinTree (ℕ × ℕ))
    (D H N : ℕ) (e : IntExpr) {r : IntRow}
    (hr : intExprToRow sTree cTree D H N e = some r) :
    (∀ p ∈ r, p.i < N) ∧ intRowEval sTree D H r = intExprEval e := by
  dsimp only [intExprToRow] at hr
  cases hacc : intExprTermsAcc sTree cTree D H N e [] with
  | none => simp [hacc] at hr
  | some rows =>
    simp only [hacc, Option.some.injEq] at hr; subst hr
    obtain ⟨hrows_lt, hsum⟩ := intExprTermsAcc_sound sTree cTree D H N e [] rows hacc (by simp)
    refine ⟨sumBalanced_mem_lt N 8 rows hrows_lt, ?_⟩
    have hev : intRowEval sTree D H (sumBalanced 8 rows) = (rows.map (intRowEval sTree D H)).sum :=
      genRowEval_sumBalanced (fun i ↦ finiteEulerSum (sTree.get [] D H i)) 8 rows
    rw [hev, hsum]
    simp

/-- Integer stuffle multiplication of two `IntExpr`s. -/
def intStuffleMul (e₁ e₂ : IntExpr) : IntExpr :=
  e₁.flatMap fun p₁ ↦ e₂.flatMap fun p₂ ↦
    (signedStuffleFuel (p₁.2.length + p₂.2.length) p₁.2 p₂.2).map fun w ↦ (p₁.1 * p₂.1, w)

lemma intExprEval_intStuffleMul (e₁ e₂ : IntExpr) :
    intExprEval (intStuffleMul e₁ e₂) = intExprEval e₁ * intExprEval e₂ := by
  rw [intExprEval_eq_stuffleEval, intExprEval_eq_stuffleEval, intExprEval_eq_stuffleEval,
    ← stuffleEval_mul]
  congr 1
  have hsm : ∀ a b : StuffleExpr, stuffleMul a b =
      a.flatMap fun p₁ ↦ b.flatMap fun p₂ ↦
        (signedStuffleFuel (p₁.2.length + p₂.2.length) p₁.2 p₂.2).map fun w ↦ (p₁.1 * p₂.1, w) :=
    fun _ _ ↦ rfl
  rw [hsm]
  simp only [intStuffleMul, List.map_flatMap, List.flatMap_map, List.map_map,
    Function.comp_def, Int.cast_mul]

/-- Inserts one `(encodeSignedList s, c, s)` term into a sorted deduplicated term list. -/
def insTerm : ℕ × ℤ × List SignedIndex → List (ℕ × ℤ × List SignedIndex) →
    List (ℕ × ℤ × List SignedIndex)
  | x, [] => [x]
  | x, y :: ys =>
      if x.1 < y.1 then x :: y :: ys
      else if y.1 < x.1 then y :: insTerm x ys
      else if x.2.2 == y.2.2 then
        let c := x.2.1 + y.2.1
        if c == 0 then ys else (x.1, c, x.2.2) :: ys
      else y :: insTerm x ys

/-- Combines like compositions in an `IntExpr` to shrink repeated stuffle products. -/
def dedupIntExpr (e : IntExpr) : IntExpr :=
  let sorted := e.foldl
    (fun acc p ↦ if p.1 == 0 then acc else insTerm (encodeSignedList p.2, p.1, p.2) acc) []
  sorted.map fun p ↦ (p.2.1, p.2.2)

private lemma intExprEval_insTerm (x : ℕ × ℤ × List SignedIndex)
    (l : List (ℕ × ℤ × List SignedIndex)) :
    intExprEval ((insTerm x l).map fun p ↦ (p.2.1, p.2.2)) =
      (x.2.1 : ℚ) • finiteEulerSum x.2.2 + intExprEval (l.map fun p ↦ (p.2.1, p.2.2)) := by
  induction l with
  | nil => simp [insTerm, intExprEval]
  | cons y ys ih =>
    dsimp only [insTerm]; split_ifs with hlt1 hlt2 heq hc0
    · simp [intExprEval]
    · simp only [List.map_cons, intExprEval_cons] at ih ⊢; rw [ih]; abel
    · have hs : x.2.2 = y.2.2 := beq_iff_eq.mp heq
      have hc : x.2.1 + y.2.1 = 0 := beq_iff_eq.mp hc0
      simp only [List.map_cons, intExprEval_cons, hs]
      have hsum0 :
          (x.2.1 : ℚ) • finiteEulerSum y.2.2 + (y.2.1 : ℚ) • finiteEulerSum y.2.2 = 0 := by
        rw [← add_smul, ← Int.cast_add, hc, Int.cast_zero, zero_smul]
      calc intExprEval (ys.map fun p ↦ (p.2.1, p.2.2))
          = ((x.2.1 : ℚ) • finiteEulerSum y.2.2 + (y.2.1 : ℚ) • finiteEulerSum y.2.2) +
              intExprEval (ys.map fun p ↦ (p.2.1, p.2.2)) := by rw [hsum0, zero_add]
        _ = _ := by abel
    · have hs : x.2.2 = y.2.2 := beq_iff_eq.mp heq
      simp only [List.map_cons, intExprEval_cons, hs, Int.cast_add, add_smul]; abel
    · simp only [List.map_cons, intExprEval_cons] at ih ⊢; rw [ih]; abel

lemma intExprEval_dedupIntExpr (e : IntExpr) :
    intExprEval (dedupIntExpr e) = intExprEval e := by
  dsimp only [dedupIntExpr]
  have haux : ∀ (acc : List (ℕ × ℤ × List SignedIndex)) (l : IntExpr),
      intExprEval ((l.foldl (fun a p ↦
        if p.1 == 0 then a else insTerm (encodeSignedList p.2, p.1, p.2) a) acc).map
          fun p ↦ (p.2.1, p.2.2)) =
        intExprEval l + intExprEval (acc.map fun p ↦ (p.2.1, p.2.2)) := by
    intro acc l; induction l generalizing acc with
    | nil => simp [intExprEval]
    | cons p ps ih =>
      dsimp only [List.foldl]
      split_ifs with hp0
      · rw [ih, intExprEval_cons, beq_iff_eq.mp hp0, Int.cast_zero, zero_smul, zero_add]
      · rw [ih, intExprEval_insTerm, intExprEval_cons]; dsimp only; abel
  simpa [intExprEval] using haux [] e

/-- Sequences a list of `Option α` values without intermediate monad overhead. -/
def optionListSeq {α : Type*} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some x :: rest => match optionListSeq rest with | some xs => some (x :: xs) | none => none

private lemma optionListSeq_eq_some {α : Type*} :
    ∀ {ps : List (Option α)} {rs : List α},
      optionListSeq ps = some rs → ps = rs.map some
  | [], rs, h => by dsimp only [optionListSeq] at h; cases h; rfl
  | none :: _, _, h => by simp [optionListSeq] at h
  | some x :: rest, rs, h => by
      dsimp only [optionListSeq] at h
      cases hrest : optionListSeq rest with
      | none => simp [hrest] at h
      | some xs =>
        simp only [hrest, Option.some.injEq] at h; subst h
        simp [optionListSeq_eq_some hrest]

private lemma map_intExprToRow_eval (sTree : BinTree (List SignedIndex))
    (cTree : BinTree (ℕ × ℕ)) (D H N : ℕ) (p₁ : ℤ × List SignedIndex) (e₂ : IntExpr)
    (hall : ∀ p₂ ∈ e₂, ∃ row, intExprToRow sTree cTree D H N (intStuffleMul [p₁] [p₂]) = some row) :
    ((e₂.map fun p₂ ↦
      intExprToRow sTree cTree D H N (intStuffleMul [p₁] [p₂])).map
        (Option.elim · 0 (intRowEval sTree D H))).sum =
      ((p₁.1 : ℚ) • finiteEulerSum p₁.2) * intExprEval e₂ := by
  induction e₂ with
  | nil => simp [intExprEval]
  | cons p₂ ps₂ ih₂ =>
    obtain ⟨row, hrow⟩ := hall p₂ List.mem_cons_self
    rw [List.map_cons, List.map_cons, List.sum_cons,
      ih₂ (fun q₂ hq₂ ↦ hall q₂ (List.mem_cons_of_mem _ hq₂)),
      intExprEval_cons, mul_add, hrow, Option.elim_some,
      (intExprToRow_sound sTree cTree D H N _ hrow).2, intExprEval_intStuffleMul]
    simp [intExprEval]

private lemma flatMap_intExprToRow_eval (sTree : BinTree (List SignedIndex))
    (cTree : BinTree (ℕ × ℕ)) (D H N : ℕ) (e₁ e₂ : IntExpr)
    (hall : ∀ p₁ ∈ e₁, ∀ p₂ ∈ e₂,
      ∃ row, intExprToRow sTree cTree D H N (intStuffleMul [p₁] [p₂]) = some row) :
    ((e₁.flatMap fun p₁ ↦ e₂.map fun p₂ ↦
      intExprToRow sTree cTree D H N (intStuffleMul [p₁] [p₂])).map
        (Option.elim · 0 (intRowEval sTree D H))).sum =
      intExprEval e₁ * intExprEval e₂ := by
  induction e₁ with
  | nil => simp [intExprEval]
  | cons p₁ ps₁ ih₁ =>
    rw [List.flatMap_cons, List.map_append, List.sum_append,
      ih₁ (fun q₁ hq₁ p₂ hp₂ ↦ hall q₁ (List.mem_cons_of_mem _ hq₁) p₂ hp₂),
      intExprEval_cons, add_mul, map_intExprToRow_eval sTree cTree D H N p₁ e₂
        (hall p₁ List.mem_cons_self)]

/-- Computes a sparse `IntRow` for `e₁ * e₂` by decomposing into single-term stuffle products. -/
def rowStuffleDecomp (sTree : BinTree (List SignedIndex)) (cTree : BinTree (ℕ × ℕ))
    (D H N : ℕ) (e₁ e₂ : IntExpr) : Option IntRow :=
  let parts := e₁.flatMap fun p₁ ↦ e₂.map fun p₂ ↦
    intExprToRow sTree cTree D H N (intStuffleMul [p₁] [p₂])
  match optionListSeq parts with
  | some rows => some (sumBalanced 5 rows)
  | none => none

lemma rowStuffleDecomp_sound (sTree : BinTree (List SignedIndex)) (cTree : BinTree (ℕ × ℕ))
    (D H N : ℕ) (e₁ e₂ : IntExpr) {r : IntRow}
    (hr : rowStuffleDecomp sTree cTree D H N e₁ e₂ = some r) :
    (∀ p ∈ r, p.i < N) ∧ intRowEval sTree D H r = intExprEval e₁ * intExprEval e₂ := by
  dsimp only [rowStuffleDecomp] at hr
  set parts := e₁.flatMap fun p₁ ↦ e₂.map fun p₂ ↦
    intExprToRow sTree cTree D H N (intStuffleMul [p₁] [p₂])
  cases hseq : optionListSeq parts with
  | none => simp [hseq] at hr
  | some rows =>
    simp only [hseq, Option.some.injEq] at hr; subst hr
    have hps := optionListSeq_eq_some hseq
    have heach : ∀ p₁ ∈ e₁, ∀ p₂ ∈ e₂,
        ∃ row, intExprToRow sTree cTree D H N (intStuffleMul [p₁] [p₂]) = some row := by
      intro p₁ hp₁ p₂ hp₂
      have hmem : intExprToRow sTree cTree D H N (intStuffleMul [p₁] [p₂]) ∈ parts :=
        List.mem_flatMap.mpr ⟨p₁, hp₁, List.mem_map.mpr ⟨p₂, hp₂, rfl⟩⟩
      rw [hps, List.mem_map] at hmem
      rcases hmem with ⟨row, _, hrow_eq⟩
      exact ⟨row, hrow_eq.symm⟩
    have hrows_lt : ∀ row ∈ rows, ∀ p ∈ row, p.i < N := by
      intro row hrow
      have hmem : some row ∈ parts := hps ▸ List.mem_map.mpr ⟨row, hrow, rfl⟩
      simp only [parts, List.mem_flatMap, List.mem_map] at hmem
      rcases hmem with ⟨p₁, _, p₂, _, hrow_eq⟩
      exact (intExprToRow_sound sTree cTree D H N _ hrow_eq).1
    refine ⟨sumBalanced_mem_lt N 5 rows hrows_lt, ?_⟩
    have hev : intRowEval sTree D H (sumBalanced 5 rows) = (rows.map (intRowEval sTree D H)).sum :=
      genRowEval_sumBalanced (fun i ↦ finiteEulerSum (sTree.get [] D H i)) 5 rows
    have hsum_parts : (rows.map (intRowEval sTree D H)).sum =
        (parts.map (Option.elim · 0 (intRowEval sTree D H))).sum := by
      rw [hps, List.map_map]; rfl
    rw [hev, hsum_parts]
    exact flatMap_intExprToRow_eval sTree cTree D H N e₁ e₂ heach

end IntegerCertificatesCore

end Papers.arxiv_2403_18075
