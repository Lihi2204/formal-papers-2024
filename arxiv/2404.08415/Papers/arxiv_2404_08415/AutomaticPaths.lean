module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manosij Ghosh Dastidar and Michael Wallner,
"Asymptotics of relaxed k-ary trees", arXiv:2404.08415 (v1), https://arxiv.org/abs/2404.08415.
Original paper copyright (c) 2024 Manosij Ghosh Dastidar and Michael Wallner, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_08415.DecoratedPaths

import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Automatic $B$-Paths and Minimal DFAs

Combinatorial lattice path model (automatic $B$-paths) and exact bivariate recurrence for minimal
deterministic finite automata recognizing finite languages over a $k$-letter alphabet, proved in
Lean with standard axioms.

## Main declarations
* Automatic $B$-paths and stack semantics: `BPathStep`,
  `bStepsToPathSteps`, `evalBPathStackFrom`,
  `evalBPathStack`, `IsValidBEmitted`,
  `AutomaticBPath`, `AutomaticBPathAt`,
  `instFintypeAutomaticBPathAt`.
* Minimal DFA bivariate recurrence and enumeration: `dfaPathCount`,
  `dfaPathCount_zero_right`, `dfaPathCount_eq_zero`,
  `dfaPathCount_eq`, `card_automaticBPathAt`,
  `dfaPathCount_table_k2`, `dfaPathCount_table_k3`,
  `dfaPathCount_table_k4`, `dfaPathCount_table_k5`.
* Source erratum witness: `dfaPathCountUnrepaired`,
  `dfaPathCountUnrepaired_ne_card`.

## Source correspondence
* Section 2, automatic $B$-paths, Proposition 11, and Table 3 (`\label{prop:minimalDFAs}`,
  `main.tex:462–494`): bivariate recurrence and initial values for minimal
  DFAs over a $k$-letter alphabet.

## Formalization Notes
* In `arXiv:2404.08415v1`, Section 2, Proposition 11 (`\label{prop:minimalDFAs}`,
  `main.tex:469–473`), the boundary condition is written $b_{n,0} = 1$ for $n \ge 0$. At
  $(n, m) = (k - 1, 1)$, the recurrence $b_{n,m} = 2 b_{n,m-1} + (m + 1) b_{n-1,m} - m b_{n-k,m-1}$
  evaluates $b_{-1,0}$; setting $b_{-1,0} = 0$ produces $b_{1,1} = 2$ for $k = 2$, whereas there is
  a single automatic $B$-path at $(1, 1)$ (matching Table 3). Extending the boundary condition to
  $b_{n,0} = 1$ for $n \ge -1$ (and $0$ for $n < -1$) restores exact agreement with automatic
  $B$-path enumeration for all $k \ge 2$ and all entries of Table 3.
-/

public section

namespace Papers.arxiv_2404_08415

/-! ### Automatic $B$-paths, minimal DFAs, and boundary condition -/

/-- Elementary step in the tail of an automatic $B$-path: either an upward step `(0, 1)` colored
with an acceptance bit `accept : Bool`, or a horizontal step `(1, 0)` carrying box cross `cross`. -/
inductive BPathStep where
  /-- Colored upward step `(0, 1)` with acceptance label `accept`. -/
  | up (accept : Bool) : BPathStep
  /-- Horizontal step `(1, 0)` carrying vertical box index `cross`. -/
  | horiz (cross : ℕ) : BPathStep
  deriving DecidableEq, Repr

/-- Underlying uncolored `PathStep` obtained by forgetting the acceptance bit of `BPathStep.up`. -/
@[expose] def BPathStep.toPathStep : BPathStep → PathStep
  | .up _ => .up
  | .horiz c => .horiz c

@[simp, grind =] theorem BPathStep.toPathStep_up (b : Bool) :
    (BPathStep.up b).toPathStep = .up := by rfl
@[simp, grind =] theorem BPathStep.toPathStep_horiz (c : ℕ) :
    (BPathStep.horiz c).toPathStep = .horiz c := by rfl

/-- Underlying uncolored step sequence obtained by erasing acceptance colors. -/
@[expose] def bStepsToPathSteps (s : List BPathStep) : List PathStep := s.map BPathStep.toPathStep

@[simp, grind =] theorem bStepsToPathSteps_nil : bStepsToPathSteps [] = [] := by rfl
@[simp, grind =] theorem bStepsToPathSteps_cons (step : BPathStep) (s : List BPathStep) :
    bStepsToPathSteps (step :: s) = step.toPathStep :: bStepsToPathSteps s := by rfl
@[simp, grind =] theorem bStepsToPathSteps_append (s₁ s₂ : List BPathStep) :
    bStepsToPathSteps (s₁ ++ s₂) = bStepsToPathSteps s₁ ++ bStepsToPathSteps s₂ :=
  List.map_append

/-- Postfix stack evaluator for automatic $B$-paths, tracking the active spine stack and the
list of emitted `(childrenTuple, accept)` pairs. -/
@[expose] def evalBPathStackFrom (k : ℕ) :
    ℕ → List ℕ → List (List ℕ × Bool) → List BPathStep → List ℕ × List (List ℕ × Bool)
  | _, stk, emitted, [] => (stk, emitted)
  | y, stk, emitted, .horiz c :: rest => evalBPathStackFrom k y (c :: stk) emitted rest
  | y, stk, emitted, .up b :: rest =>
    evalBPathStackFrom k (y + 1) ((y + 1) :: stk.drop k)
      (emitted ++ [((stk.take k).reverse, b)]) rest

@[simp, grind =] theorem evalBPathStackFrom_nil (k y : ℕ) (stk : List ℕ)
    (em : List (List ℕ × Bool)) : evalBPathStackFrom k y stk em [] = (stk, em) := by rfl
@[simp, grind =] theorem evalBPathStackFrom_cons_horiz (k y c : ℕ) (stk : List ℕ)
    (em : List (List ℕ × Bool)) (rest : List BPathStep) :
    evalBPathStackFrom k y stk em (.horiz c :: rest) =
      evalBPathStackFrom k y (c :: stk) em rest := by rfl
@[simp, grind =] theorem evalBPathStackFrom_cons_up (k y : ℕ) (b : Bool) (stk : List ℕ)
    (em : List (List ℕ × Bool)) (rest : List BPathStep) :
    evalBPathStackFrom k y stk em (.up b :: rest) =
      evalBPathStackFrom k (y + 1) ((y + 1) :: stk.drop k)
        (em ++ [((stk.take k).reverse, b)]) rest := by rfl

@[simp, grind =]
theorem evalBPathStackFrom_append (k y : ℕ) (stk : List ℕ) (em : List (List ℕ × Bool))
    (s₁ s₂ : List BPathStep) :
    evalBPathStackFrom k y stk em (s₁ ++ s₂) =
      let res := evalBPathStackFrom k y stk em s₁
      evalBPathStackFrom k (y + pathEndY (bStepsToPathSteps s₁)) res.1 res.2 s₂ := by
  induction s₁ generalizing y stk em with
  | nil => simp
  | cons step s₁ ih =>
    cases step with
    | horiz c => simp [ih]
    | up b =>
      simp only [List.cons_append, evalBPathStackFrom_cons_up, ih, bStepsToPathSteps_cons,
        BPathStep.toPathStep_up, pathEndY_cons_up]
      rw [show y + 1 + pathEndY (bStepsToPathSteps s₁) =
        y + (pathEndY (bStepsToPathSteps s₁) + 1) by omega]

/-- Postfix stack evaluator for automatic $B$-paths starting from `([0], [])` at `(0, 0)`. -/
@[expose] def evalBPathStack (k : ℕ) (s : List BPathStep) : List ℕ × List (List ℕ × Bool) :=
  evalBPathStackFrom k 0 [0] [] s

private lemma evalBPathStackFrom_fst_eq (k y : ℕ) (stk : List ℕ) (emB : List (List ℕ × Bool))
    (em : List (List ℕ)) (s : List BPathStep) :
    (evalBPathStackFrom k y stk emB s).1 =
      (evalPathStackFrom k y stk em (bStepsToPathSteps s)).1 := by
  induction s generalizing y stk emB em with
  | nil => rfl
  | cons step s ih =>
    cases step with
    | horiz _ => exact ih y _ emB em
    | up _ => exact ih (y + 1) _ _ _

private lemma evalBPathStackFrom_map_fst (k y : ℕ) (stk : List ℕ) (emB : List (List ℕ × Bool))
    (s : List BPathStep) :
    (evalBPathStackFrom k y stk emB s).2.map Prod.fst =
      (evalPathStackFrom k y stk (emB.map Prod.fst) (bStepsToPathSteps s)).2 := by
  induction s generalizing y stk emB with
  | nil => rfl
  | cons step s ih =>
    cases step with
    | horiz c => exact ih y (c :: stk) emB
    | up b =>
      simp only [evalBPathStackFrom_cons_up, bStepsToPathSteps_cons, BPathStep.toPathStep_up,
        evalPathStackFrom_cons_up]
      simpa using ih (y + 1) ((y + 1) :: stk.drop k) (emB ++ [((stk.take k).reverse, b)])

private lemma evalBPathStack_fst_eq (k : ℕ) (s : List BPathStep) :
    (evalBPathStack k s).1 = (evalPathStack k (bStepsToPathSteps s)).1 :=
  evalBPathStackFrom_fst_eq k 0 [0] [] [] s

private lemma evalBPathStack_emitted_len (k : ℕ) (s : List BPathStep) :
    (evalBPathStack k s).2.length = pathEndY (bStepsToPathSteps s) := by
  have h := congrArg List.length (evalBPathStackFrom_map_fst k 0 [0] [] s)
  simp only [List.length_map] at h
  change (evalBPathStack k s).2.length = (evalPathStack k (bStepsToPathSteps s)).2.length at h
  rw [h]
  have hinv : ∀ (y : ℕ) (stk : List ℕ) (em : List (List ℕ)) (t : List PathStep),
      (evalPathStackFrom k y stk em t).2.length = em.length + pathEndY t := by
    intro y stk em t; induction t generalizing y stk em with
    | nil => simp
    | cons step t ih =>
      cases step with
      | horiz c => simpa using ih y (c :: stk) em
      | up =>
        simp only [evalPathStackFrom_cons_up, pathEndY_cons_up]
        rw [ih (y + 1) _ (em ++ [(stk.take k).reverse]), List.length_append, List.length_singleton]
        omega
  simpa [evalPathStack_def] using hinv 0 [0] [] (bStepsToPathSteps s)

/-- Predicate for valid emitted pairs of an automatic $B$-path: `(List.replicate k 0, false)` is
never emitted, and all emitted `(childrenTuple, accept)` pairs are pairwise distinct. -/
@[expose] def IsValidBEmitted (k : ℕ) (em : List (List ℕ × Bool)) : Prop :=
  (List.replicate k 0, false) ∉ em ∧ em.Nodup

@[simp, grind =] theorem isValidBEmitted_iff (k : ℕ) (em : List (List ℕ × Bool)) :
    IsValidBEmitted k em ↔ (List.replicate k 0, false) ∉ em ∧ em.Nodup := by rfl

instance instDecidablePredIsValidBEmitted (k : ℕ) : DecidablePred (IsValidBEmitted k) := fun em ↦
  inferInstanceAs (Decidable ((List.replicate k 0, false) ∉ em ∧ em.Nodup))

/-- An automatic $B$-path corresponding to a minimal DFA over a $k$-letter alphabet. -/
@[ext]
structure AutomaticBPath (k : ℕ) where
  /-- Colored step sequence starting from `(0, 0)`. -/
  steps : List BPathStep
  /-- Underlying lattice path validity (`(k - 1) * y ≤ x` and `c < y + 1`). -/
  decorated : IsHorizDecoratedFrom k 0 0 (bStepsToPathSteps steps)
  /-- Minimality/reachability invariant on emitted `(childrenTuple, accept)` pairs. -/
  validEmitted : IsValidBEmitted k (evalBPathStack k steps).2
  deriving DecidableEq

/-- Horizontal endpoint coordinate `x` of an automatic $B$-path. -/
@[expose] def AutomaticBPath.endX {k : ℕ} (p : AutomaticBPath k) : ℕ :=
  pathEndX (bStepsToPathSteps p.steps)
/-- Vertical endpoint coordinate `y` of an automatic $B$-path. -/
@[expose] def AutomaticBPath.endY {k : ℕ} (p : AutomaticBPath k) : ℕ :=
  pathEndY (bStepsToPathSteps p.steps)

/-- Automatic $B$-paths ending at `(n, m)`. -/
structure AutomaticBPathAt (k n m : ℕ) extends AutomaticBPath k where
  /-- Horizontal endpoint equals `n`. -/
  endX_eq : toAutomaticBPath.endX = n
  /-- Vertical endpoint equals `m`. -/
  endY_eq : toAutomaticBPath.endY = m
  deriving DecidableEq

@[ext]
theorem AutomaticBPathAt.ext {k n m : ℕ} {p q : AutomaticBPathAt k n m}
    (h : p.steps = q.steps) : p = q := by
  cases p; cases q; have hpq := AutomaticBPath.ext h; subst hpq; rfl

private lemma bpath_diag_le {k n m : ℕ} (p : AutomaticBPathAt k n m) : (k - 1) * m ≤ n := by
  have h := diag_le_of_isHorizDecoratedFrom (Nat.zero_le 0) p.decorated
  have hx : pathEndX (bStepsToPathSteps p.steps) = n := p.endX_eq
  have hy : pathEndY (bStepsToPathSteps p.steps) = m := p.endY_eq
  rwa [Nat.zero_add, Nat.zero_add, hx, hy] at h

private def extractBBools : List BPathStep → List Bool
  | [] => []
  | .horiz _ :: s => extractBBools s
  | .up b :: s => b :: extractBBools s

private lemma extractBBools_len (s : List BPathStep) :
    (extractBBools s).length = pathEndY (bStepsToPathSteps s) := by
  induction s with | nil => rfl | cons step s ih => cases step <;> simp [extractBBools, ih]

private def mergeBSteps : List PathStep → List Bool → List BPathStep
  | [], _ => []
  | .horiz c :: s, bs => .horiz c :: mergeBSteps s bs
  | .up :: s, b :: bs => .up b :: mergeBSteps s bs
  | .up :: s, [] => .up false :: mergeBSteps s []

private lemma mergeBSteps_bSteps (s : List BPathStep) :
    mergeBSteps (bStepsToPathSteps s) (extractBBools s) = s := by
  induction s with
  | nil => rfl
  | cons step s ih => cases step <;> simp [mergeBSteps, extractBBools, ih]

private lemma bStepsToPathSteps_mergeBSteps : ∀ (s : List PathStep) (bs : List Bool),
    pathEndY s ≤ bs.length → bStepsToPathSteps (mergeBSteps s bs) = s := by
  intro s
  induction s with
  | nil => intro bs _; rfl
  | cons step s ih =>
    intro bs h
    cases step with
    | horiz c => simp only [mergeBSteps, bStepsToPathSteps_cons, BPathStep.toPathStep_horiz]
                 exact congrArg _ (ih bs h)
    | up =>
      cases bs with
      | nil => simp at h
      | cons b bs =>
        simp only [mergeBSteps, bStepsToPathSteps_cons, BPathStep.toPathStep_up]
        exact congrArg _ (ih bs (by simp at h; omega))

private lemma extractBBools_mergeBSteps : ∀ (s : List PathStep) (bs : List Bool),
    pathEndY s = bs.length → extractBBools (mergeBSteps s bs) = bs := by
  intro s
  induction s with
  | nil => intro bs h; cases bs with | nil => rfl | cons _ _ => simp at h
  | cons step s ih =>
    intro bs h
    cases step with
    | horiz c => exact ih bs (by simpa using h)
    | up =>
      cases bs with
      | nil => simp at h
      | cons b bs =>
        simp only [mergeBSteps, extractBBools]
        exact congrArg _ (ih bs (by simp at h; omega))

private def bpathSubtypeEquiv (k n m : ℕ) :
    AutomaticBPathAt k n m ≃
      { q : HorizDecoratedPathAt k n m × (Fin m → Bool) //
        IsValidBEmitted k (evalBPathStack k (mergeBSteps q.1.steps (List.ofFn q.2))).2 } where
  toFun p :=
    have hy : pathEndY (bStepsToPathSteps p.steps) = m := p.endY_eq
    let bs : Fin m → Bool := fun i ↦
      (extractBBools p.steps)[i.val]'(by rw [extractBBools_len, hy]; exact i.isLt)
    have hbs_eq : List.ofFn bs = extractBBools p.steps :=
      List.ext_getElem (by simp [extractBBools_len, hy]) (fun i h1 h2 ↦ by simp [bs])
    ⟨(⟨⟨bStepsToPathSteps p.steps, p.decorated⟩, p.endX_eq, p.endY_eq⟩, bs), by
      rw [hbs_eq, mergeBSteps_bSteps]; exact p.validEmitted⟩
  invFun q :=
    have hlen : pathEndY q.1.1.steps = (List.ofFn q.1.2).length := by
      rw [List.length_ofFn]; exact q.1.1.endY_eq
    have hto : bStepsToPathSteps (mergeBSteps q.1.1.steps (List.ofFn q.1.2)) = q.1.1.steps :=
      bStepsToPathSteps_mergeBSteps q.1.1.steps (List.ofFn q.1.2) hlen.le
    ⟨⟨mergeBSteps q.1.1.steps (List.ofFn q.1.2), by rw [hto]; exact q.1.1.decorated, q.2⟩,
      by change pathEndX (bStepsToPathSteps _) = n; rw [hto]; exact q.1.1.endX_eq,
      by change pathEndY (bStepsToPathSteps _) = m; rw [hto]; exact q.1.1.endY_eq⟩
  left_inv p := by
    ext1; dsimp only
    have hy : pathEndY (bStepsToPathSteps p.steps) = m := p.endY_eq
    have hbs_eq : List.ofFn (fun i : Fin m ↦ (extractBBools p.steps)[i.val]'(by
        rw [extractBBools_len, hy]; exact i.isLt)) = extractBBools p.steps :=
      List.ext_getElem (by simp [extractBBools_len, hy]) (fun _ _ _ ↦ by simp)
    rw [hbs_eq, mergeBSteps_bSteps]
  right_inv q := by
    rcases q with ⟨⟨q1, bs⟩, hval⟩
    have hlen : pathEndY q1.steps = (List.ofFn bs).length := by
      rw [List.length_ofFn]; exact q1.endY_eq
    ext1
    · apply Prod.ext
      · exact HorizDecoratedPathAt.ext
          (bStepsToPathSteps_mergeBSteps q1.steps (List.ofFn bs) hlen.le)
      · funext i; dsimp only; simp_rw [extractBBools_mergeBSteps q1.steps (List.ofFn bs) hlen]
        simp

/-- Finite enumeration instance for automatic $B$-paths ending at `(n, m)`. -/
@[instance_reducible]
def instFintypeAutomaticBPathAt (k n m : ℕ) : Fintype (AutomaticBPathAt k n m) :=
  Fintype.ofEquiv _ (bpathSubtypeEquiv k n m).symm

attribute [scoped instance] instFintypeAutomaticBPathAt

private def automaticBPathAt_zero_iff (k n : ℕ) : AutomaticBPathAt k n 0 ≃ Unit where
  toFun _ := ()
  invFun _ :=
    { steps := List.replicate n (.horiz 0)
      decorated := by
        have hmap : bStepsToPathSteps (List.replicate n (BPathStep.horiz 0)) =
            List.replicate n (PathStep.horiz 0) := by simp [bStepsToPathSteps]
        rw [hmap]; exact isHorizDecoratedFrom_replicate_horiz_zero k 0 0 n
      validEmitted := by
        have hl := evalBPathStack_emitted_len k (List.replicate n (BPathStep.horiz 0))
        have hy : pathEndY (bStepsToPathSteps (List.replicate n (BPathStep.horiz 0))) = 0 := by
          simp [bStepsToPathSteps]
        rw [hy] at hl; rw [List.eq_nil_of_length_eq_zero hl]; simp
      endX_eq := by simp [AutomaticBPath.endX, bStepsToPathSteps]
      endY_eq := by simp [AutomaticBPath.endY, bStepsToPathSteps] }
  left_inv p := by
    ext1; dsimp only
    have hx : pathEndX (bStepsToPathSteps p.steps) = n := p.endX_eq
    have hy : pathEndY (bStepsToPathSteps p.steps) = 0 := p.endY_eq
    have hrep := eq_replicate_horiz_zero_of_pathEndY_eq_zero p.decorated hy; rw [hx] at hrep
    have hgen : ∀ (ps : List BPathStep) (m' : ℕ),
        bStepsToPathSteps ps = List.replicate m' (.horiz 0) →
        ps = List.replicate m' (.horiz 0) := by
      intro ps; induction ps with
      | nil => intro m' h; cases m' with | zero => rfl | succ _ => simp [bStepsToPathSteps] at h
      | cons step s ih =>
        intro m' h; cases m' with
        | zero => simp [bStepsToPathSteps] at h
        | succ m' =>
          cases step with
          | up b => simp [bStepsToPathSteps, List.replicate_succ] at h
          | horiz c =>
            simp only [bStepsToPathSteps_cons, BPathStep.toPathStep_horiz, List.replicate_succ] at h
            have hc := (List.cons.injEq _ _ _ _).mp h
            have hc0 := PathStep.horiz.inj hc.1; subst hc0
            rw [List.replicate_succ]; exact congrArg _ (ih m' hc.2)
    exact (hgen p.steps n hrep).symm
  right_inv _ := rfl

private lemma bpath_emitted_prop {k n m : ℕ} (hk : 2 ≤ k) (p : AutomaticBPathAt k n m) :
    (evalBPathStack k p.steps).2.length = m ∧
      (∀ pr ∈ (evalBPathStack k p.steps).2, pr.1.length = k ∧ ∀ w ∈ pr.1, w ≤ m) := by
  have hlen := evalBPathStack_emitted_len k p.steps
  have hy : pathEndY (bStepsToPathSteps p.steps) = m := p.endY_eq
  rw [hy] at hlen; refine ⟨hlen, fun pr hpr ↦ ?_⟩
  have hinv := evalPathStackFrom_invariant hk [0] [] (bStepsToPathSteps p.steps)
    (Nat.zero_le 0) (by simp)
    (fun w hw ↦ by rw [List.mem_singleton] at hw; subst hw; exact le_rfl) p.decorated
  rcases hinv with ⟨_, _, _, _, htup⟩
  have hmap : (evalBPathStack k p.steps).2.map Prod.fst =
      (evalPathStack k (bStepsToPathSteps p.steps)).2 :=
    evalBPathStackFrom_map_fst k 0 [0] [] p.steps
  have hm_map : pr.1 ∈ (evalPathStack k (bStepsToPathSteps p.steps)).2 := by
    rw [← hmap, List.mem_map]; exact ⟨pr, hpr, rfl⟩
  rcases htup pr.1 hm_map with hnil | hok
  · exfalso; simp at hnil
  · simpa [hy] using hok

private lemma bpath_append_horiz_snd {k : ℕ} (s : List BPathStep) (hs : List ℕ) :
    (evalBPathStack k (s ++ hs.map BPathStep.horiz)).2 = (evalBPathStack k s).2 := by
  have hpush : ∀ (l : List ℕ) (y : ℕ) (stk : List ℕ) (em : List (List ℕ × Bool)),
      (evalBPathStackFrom k y stk em (l.map BPathStep.horiz)).2 = em := by
    intro l; induction l with | nil => intros; simp | cons c l ih => intros; simp [ih]
  rw [evalBPathStack, evalBPathStackFrom_append]; exact hpush hs _ _ _

private lemma bpath_mem_forbidden_iff_endsWith_horiz {k : ℕ} (hk : 2 ≤ k) {s : List BPathStep}
    (hs_dec : IsHorizDecoratedFrom k 0 0 (bStepsToPathSteps s))
    (hk_len : k ≤ (evalBPathStack k s).1.length) (b : Bool)
    (hhy : 1 ≤ pathEndY (bStepsToPathSteps s)) :
    let tup := ((evalBPathStack k s).1.take k).reverse
    (tup, b) ∈ (List.replicate k 0, false) :: (evalBPathStack k s).2 ↔
      (tup, b) ∈ (List.replicate k 0, false) :: (evalBPathStack k s).2 ∧
        ∃ s₀ : List BPathStep, s = s₀ ++ tup.map BPathStep.horiz := by
  intro tup; refine ⟨fun hmem ↦ ⟨hmem, ?_⟩, fun h ↦ h.1⟩
  have hk_len' : k ≤ (evalPathStack k (bStepsToPathSteps s)).1.length := by
    rwa [← evalBPathStack_fst_eq]
  have htup_eq : tup = ((evalPathStack k (bStepsToPathSteps s)).1.take k).reverse := by
    simp only [tup, evalBPathStack_fst_eq]
  have hsp : ∃ s₀_path, bStepsToPathSteps s = s₀_path ++ tup.map PathStep.horiz := by
    rcases List.mem_cons.mp hmem with hhead | htail
    · have h_tup : tup = List.replicate k 0 := (Prod.mk.injEq _ _ _ _).mp hhead |>.1
      obtain ⟨s₀_path, hs₀⟩ := pop_eq_replicate_zero_endsWith_horiz hk_len' hhy
        (by rw [← htup_eq, h_tup])
      exact ⟨s₀_path, by rw [h_tup]; exact hs₀⟩
    · have hm_path : ((evalPathStack k (bStepsToPathSteps s)).1.take k).reverse ∈
          (evalPathStack k (bStepsToPathSteps s)).2 := by
        rw [← htup_eq]
        have hmap := evalBPathStackFrom_map_fst k 0 [0] [] s
        change (evalBPathStack k s).2.map Prod.fst =
          (evalPathStack k (bStepsToPathSteps s)).2 at hmap
        rw [← hmap, List.mem_map]; exact ⟨(tup, b), htail, rfl⟩
      rw [htup_eq]
      exact ((pop_mem_emitted_iff_endsWith_horiz hk hs_dec hk_len').mp hm_path).2
  rcases hsp with ⟨s₀_path, hsplit_path⟩
  have hlen_s0 : s₀_path.length = s.length - tup.length := by
    have := congrArg List.length hsplit_path
    simp only [bStepsToPathSteps, List.length_map, List.length_append] at this; omega
  have hdrop_eq : bStepsToPathSteps (s.drop (s.length - tup.length)) = tup.map PathStep.horiz := by
    have h1 := congrArg (List.drop s₀_path.length) hsplit_path
    rw [bStepsToPathSteps, ← List.map_drop, List.drop_left] at h1
    rwa [← hlen_s0]
  have hgen_drop : ∀ (d : List BPathStep) (l : List ℕ),
      bStepsToPathSteps d = l.map PathStep.horiz → d = l.map BPathStep.horiz := by
    intro d; induction d with
    | nil => intro l hl; cases l with | nil => rfl | cons _ _ => simp [bStepsToPathSteps] at hl
    | cons step d ih =>
      intro l hl; cases l with
      | nil => simp [bStepsToPathSteps] at hl
      | cons c l' =>
        cases step with
        | up b' => simp [bStepsToPathSteps] at hl
        | horiz c' =>
          simp only [bStepsToPathSteps_cons, BPathStep.toPathStep_horiz, List.map_cons,
            List.cons.injEq] at hl
          have hc0 := PathStep.horiz.inj hl.1; subst hc0
          rw [List.map_cons]; exact congrArg _ (ih l' hl.2)
  have hdrop_horiz := hgen_drop (s.drop (s.length - tup.length)) tup hdrop_eq
  exact ⟨s.take (s.length - tup.length),
    by conv_lhs => rw [← List.take_append_drop (s.length - tup.length) s, hdrop_horiz]⟩

/-- Repaired bivariate count `b_{n, m}` of automatic $B$-paths ending at `(n, m)` (`2 ≤ k`).
Extended by `0` when `k < 2` so that the recurrence is well-founded on all `ℕ × ℤ × ℕ`. -/
def dfaPathCount (k : ℕ) (n : ℤ) (m : ℕ) : ℤ :=
  if k < 2 then 0 else
  match m with
  | 0 => if -1 ≤ n then 1 else 0
  | m + 1 =>
    if n < ((k : ℤ) - 1) * ((m : ℤ) + 1) then 0
    else
      2 * dfaPathCount k n m +
        ((m : ℤ) + 2) * dfaPathCount k (n - 1) (m + 1) -
        ((m : ℤ) + 1) * dfaPathCount k (n - (k : ℤ)) m
termination_by (n.toNat, m)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self m)
  · apply Prod.Lex.left
    have hmul : (1 : ℤ) ≤ ((k : ℤ) - 1) * ((m : ℤ) + 1) := by nlinarith
    omega
  · apply Prod.Lex.left
    have hmul : (1 : ℤ) ≤ ((k : ℤ) - 1) * ((m : ℤ) + 1) := by nlinarith
    omega

@[simp, grind =] theorem dfaPathCount_zero_right {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    dfaPathCount k n 0 = if -1 ≤ n then 1 else 0 := by
  rw [dfaPathCount, ite_eq_right (by omega)]

/-- Vanishing `b_{n, m} = 0` strictly above the diagonal `n < (k - 1) * m` (`2 ≤ k`, `1 ≤ m`). -/
theorem dfaPathCount_eq_zero {k : ℕ} (hk : 2 ≤ k) {n : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (h : n < ((k : ℤ) - 1) * (m : ℤ)) : dfaPathCount k n m = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [dfaPathCount, ite_eq_right (by omega), ite_eq_left (by push_cast at h ⊢; exact h)]

/-- Bivariate step recurrence for minimal DFAs on or below the diagonal (`2 ≤ k`, `1 ≤ m`,
`(k - 1) * m ≤ n`). -/
theorem dfaPathCount_eq {k : ℕ} (hk : 2 ≤ k) {n : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hdiag : ((k : ℤ) - 1) * (m : ℤ) ≤ n) :
    dfaPathCount k n m =
      2 * dfaPathCount k n (m - 1) + ((m : ℤ) + 1) * dfaPathCount k (n - 1) m -
        (m : ℤ) * dfaPathCount k (n - (k : ℤ)) (m - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [dfaPathCount, ite_eq_right (by omega), ite_eq_right (by push_cast at hdiag ⊢; omega)]
  push_cast; ring_nf

/-- Unrepaired DFA recurrence with literal boundary condition `b_{n, 0} = 1` only for `0 ≤ n`
and `0` for `n < 0`. -/
def dfaPathCountUnrepaired (k : ℕ) (n : ℤ) (m : ℕ) : ℤ :=
  if k < 2 then 0 else
  match m with
  | 0 => if 0 ≤ n then 1 else 0
  | m + 1 =>
    if n < ((k : ℤ) - 1) * ((m : ℤ) + 1) then 0
    else
      2 * dfaPathCountUnrepaired k n m +
        ((m : ℤ) + 2) * dfaPathCountUnrepaired k (n - 1) (m + 1) -
        ((m : ℤ) + 1) * dfaPathCountUnrepaired k (n - (k : ℤ)) m
termination_by (n.toNat, m)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self m)
  · apply Prod.Lex.left
    have hmul : (1 : ℤ) ≤ ((k : ℤ) - 1) * ((m : ℤ) + 1) := by nlinarith
    omega
  · apply Prod.Lex.left
    have hmul : (1 : ℤ) ≤ ((k : ℤ) - 1) * ((m : ℤ) + 1) := by nlinarith
    omega


private lemma bpath_forbidden_to_horiz {k n m : ℕ} (hk : 2 ≤ k)
    (hdiag : (k - 1) * (m + 1) ≤ n + 1) (hm : 1 ≤ m) : k ≤ n + 1 := by
  calc k ≤ 2 * (k - 1) := by omega
    _ ≤ (k - 1) * 2 := by rw [Nat.mul_comm]
    _ ≤ (k - 1) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ n + 1 := hdiag

private def peelBAtSucc (k n m : ℕ) :
    ∀ (r : List BPathStep),
      IsHorizDecoratedFrom k 0 0 (bStepsToPathSteps r.reverse) →
      IsValidBEmitted k (evalBPathStack k r.reverse).2 →
      pathEndX (bStepsToPathSteps r.reverse) = n + 1 →
      pathEndY (bStepsToPathSteps r.reverse) = m + 1 →
      { p : { _u : Unit // (k - 1) * (m + 1) ≤ n + 1 } × Bool × AutomaticBPathAt k (n + 1) m //
        let tup := ((evalBPathStack k p.2.2.steps).1.take k).reverse
        (tup, p.2.1) ≠ (List.replicate k 0, false) ∧
          (tup, p.2.1) ∉ (evalBPathStack k p.2.2.steps).2 } ⊕
        (Fin (m + 2) × AutomaticBPathAt k n (m + 1))
  | [], _, _, _, hy => by simp [bStepsToPathSteps] at hy
  | .up b :: rest, hdec, hval, hx, hy =>
    have hx' : pathEndX (bStepsToPathSteps rest.reverse) = n + 1 := by
      simpa [List.reverse_cons, bStepsToPathSteps_append] using hx
    have hy' : pathEndY (bStepsToPathSteps rest.reverse) = m := by
      simp only [List.reverse_cons, bStepsToPathSteps_append, bStepsToPathSteps_cons,
        bStepsToPathSteps_nil, BPathStep.toPathStep_up, pathEndY_append, pathEndY_cons_up,
        pathEndY_nil] at hy
      omega
    have hdec_and : IsHorizDecoratedFrom k 0 0 (bStepsToPathSteps rest.reverse) ∧
        (k - 1) * (m + 1) ≤ n + 1 := by
      simp only [List.reverse_cons, bStepsToPathSteps_append, bStepsToPathSteps_cons,
        bStepsToPathSteps_nil, BPathStep.toPathStep_up, isHorizDecoratedFrom_append,
        hx', hy', Nat.zero_add, isHorizDecoratedFrom_cons_up, isHorizDecoratedFrom_nil,
        and_true] at hdec
      exact hdec
    have hval_split : IsValidBEmitted k (evalBPathStack k rest.reverse).2 ∧
        let tup := ((evalBPathStack k rest.reverse).1.take k).reverse
        (tup, b) ≠ (List.replicate k 0, false) ∧
          (tup, b) ∉ (evalBPathStack k rest.reverse).2 := by
      simp only [List.reverse_cons, evalBPathStack, evalBPathStackFrom_append,
        evalBPathStackFrom_cons_up, evalBPathStackFrom_nil, isValidBEmitted_iff,
        List.mem_append, List.mem_singleton, not_or, List.nodup_append,
        List.nodup_singleton, ne_eq, Prod.mk.injEq, true_and] at hval
      exact ⟨⟨hval.1.1, hval.2.1⟩, fun h ↦ hval.1.2 (by
        have h' := Prod.mk.inj h; exact ⟨h'.1.symm, h'.2.symm⟩),
        fun hmem ↦ hval.2.2 _ hmem _ rfl rfl⟩
    Sum.inl ⟨(⟨(), hdec_and.2⟩, b, ⟨⟨rest.reverse, hdec_and.1, hval_split.1⟩, hx', hy'⟩),
      hval_split.2⟩
  | .horiz c :: rest, hdec, hval, hx, hy =>
    have hx' : pathEndX (bStepsToPathSteps rest.reverse) = n := by
      simp only [List.reverse_cons, bStepsToPathSteps_append, bStepsToPathSteps_cons,
        bStepsToPathSteps_nil, BPathStep.toPathStep_horiz, pathEndX_append, pathEndX_cons_horiz,
        pathEndX_nil] at hx
      omega
    have hy' : pathEndY (bStepsToPathSteps rest.reverse) = m + 1 := by
      simpa [List.reverse_cons, bStepsToPathSteps_append] using hy
    have hv : IsHorizDecoratedFrom k 0 0 (bStepsToPathSteps rest.reverse) ∧ c < m + 2 := by
      simp only [List.reverse_cons, bStepsToPathSteps_append, bStepsToPathSteps_cons,
        bStepsToPathSteps_nil, BPathStep.toPathStep_horiz, isHorizDecoratedFrom_append,
        hx', hy', Nat.zero_add, isHorizDecoratedFrom_cons_horiz, isHorizDecoratedFrom_nil,
        and_true] at hdec
      exact hdec
    have hval' : IsValidBEmitted k (evalBPathStack k rest.reverse).2 := by
      simpa [List.reverse_cons, evalBPathStack] using hval
    Sum.inr (⟨c, hv.2⟩, ⟨⟨rest.reverse, hv.1, hval'⟩, hx', hy'⟩)

private def unpeelBAtSucc (k n m : ℕ) :
    { p : { _u : Unit // (k - 1) * (m + 1) ≤ n + 1 } × Bool × AutomaticBPathAt k (n + 1) m //
      let tup := ((evalBPathStack k p.2.2.steps).1.take k).reverse
      (tup, p.2.1) ≠ (List.replicate k 0, false) ∧
        (tup, p.2.1) ∉ (evalBPathStack k p.2.2.steps).2 } ⊕
      (Fin (m + 2) × AutomaticBPathAt k n (m + 1)) →
      AutomaticBPathAt k (n + 1) (m + 1)
  | Sum.inl ⟨(hdiag, b, q), hok⟩ =>
    { steps := q.steps ++ [.up b]
      decorated := by
        rw [bStepsToPathSteps_append, bStepsToPathSteps_cons, bStepsToPathSteps_nil,
          BPathStep.toPathStep_up, isHorizDecoratedFrom_append]
        have hx : pathEndX (bStepsToPathSteps q.steps) = n + 1 := q.endX_eq
        have hy : pathEndY (bStepsToPathSteps q.steps) = m := q.endY_eq
        simpa [hx, hy] using And.intro q.decorated hdiag.2
      validEmitted := by
        simp only [evalBPathStack, evalBPathStackFrom_append, evalBPathStackFrom_cons_up,
          evalBPathStackFrom_nil, isValidBEmitted_iff, List.mem_append, List.mem_singleton,
          not_or, List.nodup_append, List.nodup_singleton, true_and]
        have hv := q.validEmitted
        refine ⟨⟨hv.1, fun h ↦ hok.1 h.symm⟩, hv.2, fun a ha b_1 hb_1 ↦ ?_⟩
        subst hb_1; exact fun h ↦ hok.2 (h ▸ ha)
      endX_eq := by
        have hx : pathEndX (bStepsToPathSteps q.steps) = n + 1 := q.endX_eq
        simpa [AutomaticBPath.endX, bStepsToPathSteps_append] using hx
      endY_eq := by
        have hy : pathEndY (bStepsToPathSteps q.steps) = m := q.endY_eq
        simp only [AutomaticBPath.endY, bStepsToPathSteps_append, bStepsToPathSteps_cons,
          bStepsToPathSteps_nil, BPathStep.toPathStep_up, pathEndY_append, pathEndY_cons_up,
          pathEndY_nil, hy] }
  | Sum.inr (c, q) =>
    { steps := q.steps ++ [.horiz c.val]
      decorated := by
        rw [bStepsToPathSteps_append, bStepsToPathSteps_cons, bStepsToPathSteps_nil,
          BPathStep.toPathStep_horiz, isHorizDecoratedFrom_append]
        have hy : pathEndY (bStepsToPathSteps q.steps) = m + 1 := q.endY_eq
        refine ⟨q.decorated, ?_⟩
        simp only [hy, Nat.zero_add, isHorizDecoratedFrom_cons_horiz,
          isHorizDecoratedFrom_nil, and_true]
        exact c.isLt
      validEmitted := by simpa [evalBPathStack] using q.validEmitted
      endX_eq := by
        have hx : pathEndX (bStepsToPathSteps q.steps) = n := q.endX_eq
        simp only [AutomaticBPath.endX, bStepsToPathSteps_append, bStepsToPathSteps_cons,
          bStepsToPathSteps_nil, BPathStep.toPathStep_horiz, pathEndX_append,
          pathEndX_cons_horiz, pathEndX_nil, hx]
      endY_eq := by
        have hy : pathEndY (bStepsToPathSteps q.steps) = m + 1 := q.endY_eq
        simpa [AutomaticBPath.endY, bStepsToPathSteps_append] using hy }

private def bpathLastStepEquiv (k n m : ℕ) :
    AutomaticBPathAt k (n + 1) (m + 1) ≃
      { p : { _u : Unit // (k - 1) * (m + 1) ≤ n + 1 } × Bool × AutomaticBPathAt k (n + 1) m //
        let tup := ((evalBPathStack k p.2.2.steps).1.take k).reverse
        (tup, p.2.1) ≠ (List.replicate k 0, false) ∧
          (tup, p.2.1) ∉ (evalBPathStack k p.2.2.steps).2 } ⊕
        (Fin (m + 2) × AutomaticBPathAt k n (m + 1)) where
  toFun p := peelBAtSucc k n m p.steps.reverse
    (by rw [List.reverse_reverse]; exact p.decorated)
    (by rw [List.reverse_reverse]; exact p.validEmitted)
    (by rw [List.reverse_reverse]; exact p.endX_eq)
    (by rw [List.reverse_reverse]; exact p.endY_eq)
  invFun := unpeelBAtSucc k n m
  left_inv p := by
    ext1; dsimp only
    have hgen : ∀ (r : List BPathStep) hdec hval hx hy,
        (unpeelBAtSucc k n m (peelBAtSucc k n m r hdec hval hx hy)).steps = r.reverse := by
      intro r hdec hval hx hy
      cases r with
      | nil => simp [bStepsToPathSteps] at hy
      | cons step rest => cases step <;> simp [peelBAtSucc, unpeelBAtSucc]
    exact (hgen p.steps.reverse _ _ _ _).trans (List.reverse_reverse p.steps)
  right_inv := by
    rintro (⟨⟨⟨⟨⟩, hdiag⟩, b, q⟩, hok⟩ | ⟨c, q⟩)
    · dsimp only [unpeelBAtSucc]
      have hconcat : (q.steps ++ [BPathStep.up b]).reverse = .up b :: q.steps.reverse :=
        List.reverse_concat
      have hgen : ∀ (r : List BPathStep) hdec hval hx hy, r = .up b :: q.steps.reverse →
          peelBAtSucc k n m r hdec hval hx hy = Sum.inl ⟨(⟨(), hdiag⟩, b, q), hok⟩ := by
        rintro _ hdec hval hx hy rfl; simp only [peelBAtSucc]; apply congrArg Sum.inl
        exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (AutomaticBPathAt.ext
          (List.reverse_reverse q.steps))))
      exact hgen _ _ _ _ _ hconcat
    · dsimp only [unpeelBAtSucc]
      have hconcat : (q.steps ++ [BPathStep.horiz c.val]).reverse =
          .horiz c.val :: q.steps.reverse := List.reverse_concat
      have hgen : ∀ (r : List BPathStep) hdec hval hx hy, r = .horiz c.val :: q.steps.reverse →
          peelBAtSucc k n m r hdec hval hx hy = Sum.inr (c, q) := by
        rintro _ hdec hval hx hy rfl; simp only [peelBAtSucc]; apply congrArg Sum.inr
        exact Prod.ext rfl (AutomaticBPathAt.ext (List.reverse_reverse q.steps))
      exact hgen _ _ _ _ _ hconcat

private def bpathForbiddenEquiv {k n m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hdiag : (k - 1) * (m + 1) ≤ n + 1) :
    { p : Bool × AutomaticBPathAt k (n + 1) m //
      let tup := ((evalBPathStack k p.2.steps).1.take k).reverse
      (tup, p.1) = (List.replicate k 0, false) ∨
        (tup, p.1) ∈ (evalBPathStack k p.2.steps).2 } ≃
      Fin (m + 1) × AutomaticBPathAt k (n + 1 - k) m where
  toFun p :=
    have hkn : k ≤ n + 1 := bpath_forbidden_to_horiz hk hdiag hm
    have hlen_stk : (evalBPathStack k p.1.2.steps).1.length + (k - 1) * m = 1 + (n + 1) := by
      rw [evalBPathStack_fst_eq]
      have hinv :=
        (evalPathStack_stack_length hk ⟨bStepsToPathSteps p.1.2.steps, p.1.2.decorated⟩).1
      have hx : pathEndX (bStepsToPathSteps p.1.2.steps) = n + 1 := p.1.2.endX_eq
      have hy : pathEndY (bStepsToPathSteps p.1.2.steps) = m := p.1.2.endY_eq
      simpa [HorizDecoratedPath.endX_def, HorizDecoratedPath.endY_def, hx, hy] using hinv
    have hk_le : k ≤ (evalBPathStack k p.1.2.steps).1.length := by
      have hmul : (k - 1) * (m + 1) = (k - 1) * m + (k - 1) := by ring
      omega
    have hy_ge : 1 ≤ pathEndY (bStepsToPathSteps p.1.2.steps) := by
      have hy : pathEndY (bStepsToPathSteps p.1.2.steps) = m := p.1.2.endY_eq; omega
    let tup := ((evalBPathStack k p.1.2.steps).1.take k).reverse
    have hmem : (tup, p.1.1) ∈ (List.replicate k 0, false) :: (evalBPathStack k p.1.2.steps).2 :=
      List.mem_cons.mpr p.2
    have hpop :=
      (bpath_mem_forbidden_iff_endsWith_horiz hk p.1.2.decorated hk_le p.1.1 hy_ge).mp hmem
    have hlen_tup : tup.length = k := by
      rw [List.length_reverse, List.length_take, Nat.min_eq_left hk_le]
    let s₀ := p.1.2.steps.take (p.1.2.steps.length - k)
    have hs₀_eq : p.1.2.steps = s₀ ++ tup.map BPathStep.horiz := by
      rcases hpop.2 with ⟨s₀', hs₀'⟩
      have htake : p.1.2.steps.take (p.1.2.steps.length - k) = s₀' := by
        rw [hs₀', List.length_append, List.length_map, hlen_tup, Nat.add_sub_cancel, List.take_left]
      dsimp only [s₀]; rw [htake]; exact hs₀'
    have hdec₀ : IsHorizDecoratedFrom k 0 0 (bStepsToPathSteps s₀) := by
      have := p.1.2.decorated
      rw [hs₀_eq, bStepsToPathSteps_append, isHorizDecoratedFrom_append] at this; exact this.1
    have hmap : bStepsToPathSteps (tup.map BPathStep.horiz) = tup.map PathStep.horiz := by
      simp [bStepsToPathSteps, List.map_map, Function.comp_def]
    have hx₀ : pathEndX (bStepsToPathSteps s₀) = n + 1 - k := by
      have hx : pathEndX (bStepsToPathSteps p.1.2.steps) = n + 1 := p.1.2.endX_eq
      rw [hs₀_eq, bStepsToPathSteps_append, hmap, pathEndX_append, pathEndX_map_horiz,
        hlen_tup] at hx
      omega
    have hy₀ : pathEndY (bStepsToPathSteps s₀) = m := by
      have hy : pathEndY (bStepsToPathSteps p.1.2.steps) = m := p.1.2.endY_eq
      rw [hs₀_eq, bStepsToPathSteps_append, hmap, pathEndY_append, pathEndY_map_horiz,
        Nat.add_zero] at hy
      exact hy
    have hemit₀ : (evalBPathStack k s₀).2 = (evalBPathStack k p.1.2.steps).2 := by
      conv_rhs => rw [hs₀_eq]
      exact (bpath_append_horiz_snd s₀ tup).symm
    let q₀ : AutomaticBPathAt k (n + 1 - k) m :=
      ⟨⟨s₀, hdec₀, by rw [hemit₀]; exact p.1.2.validEmitted⟩, hx₀, hy₀⟩
    let forb := (List.replicate k 0, false) :: (evalBPathStack k q₀.steps).2
    have hmem₀ : (tup, p.1.1) ∈ forb := by simpa [forb, q₀, hemit₀] using hmem
    have hlen_forb : forb.length = m + 1 := by simp [forb, (bpath_emitted_prop hk q₀).1]
    (⟨forb.idxOf (tup, p.1.1), by rw [← hlen_forb]; exact List.idxOf_lt_length_of_mem hmem₀⟩, q₀)
  invFun
    | (idx, q₀) =>
      let forb := (List.replicate k 0, false) :: (evalBPathStack k q₀.steps).2
      have hlen_forb : forb.length = m + 1 := by simp [forb, (bpath_emitted_prop hk q₀).1]
      have hidx_lt : idx.val < forb.length := by rw [hlen_forb]; exact idx.isLt
      let pr := forb[idx.val]'hidx_lt
      have hpr_mem : pr ∈ forb := List.getElem_mem hidx_lt
      have hlen_tup : pr.1.length = k := by
        rcases List.mem_cons.mp hpr_mem with h0 | htail
        · rw [h0]; simp
        · exact ((bpath_emitted_prop hk q₀).2 pr htail).1
      have hle_tup : ∀ w ∈ pr.1, w ≤ m := by
        rcases List.mem_cons.mp hpr_mem with h0 | htail
        · rw [h0]; intro w hw; rw [List.mem_replicate] at hw; omega
        · exact ((bpath_emitted_prop hk q₀).2 pr htail).2
      have hkn : k ≤ n + 1 := bpath_forbidden_to_horiz hk hdiag hm
      have hmap_horiz : bStepsToPathSteps (pr.1.map BPathStep.horiz) = pr.1.map PathStep.horiz := by
        simp [bStepsToPathSteps, List.map_map, Function.comp_def]
      let q : AutomaticBPathAt k (n + 1) m :=
        { steps := q₀.steps ++ pr.1.map BPathStep.horiz
          decorated := by
            rw [bStepsToPathSteps_append, hmap_horiz, isHorizDecoratedFrom_append]
            refine ⟨q₀.decorated, ?_⟩
            have hy₀ : pathEndY (bStepsToPathSteps q₀.steps) = m := q₀.endY_eq
            rw [Nat.zero_add, hy₀, isHorizDecoratedFrom_map_horiz]
            intro c hc; have hle := hle_tup c hc; omega
          validEmitted := by rw [bpath_append_horiz_snd]; exact q₀.validEmitted
          endX_eq := by
            have hx₀ : pathEndX (bStepsToPathSteps q₀.steps) = n + 1 - k := q₀.endX_eq
            simp only [AutomaticBPath.endX, bStepsToPathSteps_append, hmap_horiz, pathEndX_append,
              pathEndX_map_horiz, hlen_tup, hx₀]
            omega
          endY_eq := by
            have hy₀ : pathEndY (bStepsToPathSteps q₀.steps) = m := q₀.endY_eq
            simp only [AutomaticBPath.endY, bStepsToPathSteps_append, hmap_horiz, pathEndY_append,
              pathEndY_map_horiz, Nat.add_zero, hy₀] }
      have htake_q : ((evalBPathStack k q.steps).1.take k).reverse = pr.1 := by
        change ((evalBPathStack k (q₀.steps ++ pr.1.map BPathStep.horiz)).1.take k).reverse = pr.1
        rw [evalBPathStack_fst_eq, bStepsToPathSteps_append, hmap_horiz]
        exact evalPathStack_append_map_horiz_take (bStepsToPathSteps q₀.steps) pr.1 hlen_tup
      have hemit_q : (evalBPathStack k q.steps).2 = (evalBPathStack k q₀.steps).2 :=
        bpath_append_horiz_snd q₀.steps pr.1
      ⟨(pr.2, q), by simpa [htake_q, hemit_q, forb] using List.mem_cons.mp hpr_mem⟩
  left_inv p := by
    have hkn : k ≤ n + 1 := bpath_forbidden_to_horiz hk hdiag hm
    have hlen_stk : (evalBPathStack k p.1.2.steps).1.length + (k - 1) * m = 1 + (n + 1) := by
      rw [evalBPathStack_fst_eq]
      have hinv :=
        (evalPathStack_stack_length hk ⟨bStepsToPathSteps p.1.2.steps, p.1.2.decorated⟩).1
      have hx : pathEndX (bStepsToPathSteps p.1.2.steps) = n + 1 := p.1.2.endX_eq
      have hy : pathEndY (bStepsToPathSteps p.1.2.steps) = m := p.1.2.endY_eq
      simpa [HorizDecoratedPath.endX_def, HorizDecoratedPath.endY_def, hx, hy] using hinv
    have hk_le : k ≤ (evalBPathStack k p.1.2.steps).1.length := by
      have hmul : (k - 1) * (m + 1) = (k - 1) * m + (k - 1) := by ring
      omega
    have hy_ge : 1 ≤ pathEndY (bStepsToPathSteps p.1.2.steps) := by
      have hy : pathEndY (bStepsToPathSteps p.1.2.steps) = m := p.1.2.endY_eq; omega
    have hmem : (((evalBPathStack k p.1.2.steps).1.take k).reverse, p.1.1) ∈
        (List.replicate k 0, false) :: (evalBPathStack k p.1.2.steps).2 := List.mem_cons.mpr p.2
    have hpop_iff :=
      (bpath_mem_forbidden_iff_endsWith_horiz hk p.1.2.decorated hk_le p.1.1 hy_ge).mp hmem
    rcases hpop_iff.2 with ⟨s₀', hs₀'⟩
    have hlen_tup : (((evalBPathStack k p.1.2.steps).1.take k).reverse).length = k := by
      rw [List.length_reverse, List.length_take, Nat.min_eq_left hk_le]
    have htake : p.1.2.steps.take (p.1.2.steps.length - k) = s₀' := by
      rw [hs₀', List.length_append, List.length_map, hlen_tup, Nat.add_sub_cancel, List.take_left]
    have hemit₀ : (evalBPathStack k (p.1.2.steps.take (p.1.2.steps.length - k))).2 =
        (evalBPathStack k p.1.2.steps).2 := by
      rw [htake]; conv_rhs => rw [hs₀']
      exact (bpath_append_horiz_snd s₀' _).symm
    let forb := (List.replicate k 0, false) ::
      (evalBPathStack k (p.1.2.steps.take (p.1.2.steps.length - k))).2
    have hidx_lt : forb.idxOf (((evalBPathStack k p.1.2.steps).1.take k).reverse, p.1.1) <
        forb.length := by
      apply List.idxOf_lt_length_of_mem
      dsimp only [forb]; rw [hemit₀]; exact hmem
    have hget :
        forb[forb.idxOf (((evalBPathStack k p.1.2.steps).1.take k).reverse, p.1.1)]'hidx_lt =
          (((evalBPathStack k p.1.2.steps).1.take k).reverse, p.1.1) := List.getElem_idxOf _
    apply Subtype.ext; apply Prod.ext
    · exact congrArg Prod.snd hget
    · apply AutomaticBPathAt.ext
      have hfst := congrArg Prod.fst hget; dsimp only [forb] at hfst ⊢; rw [hfst, htake, ← hs₀']
  right_inv x := by
    rcases x with ⟨idx, q₀⟩; dsimp only
    let forb := (List.replicate k 0, false) :: (evalBPathStack k q₀.steps).2
    have hlen_forb : forb.length = m + 1 := by simp [forb, (bpath_emitted_prop hk q₀).1]
    have hidx_lt : idx.val < forb.length := by rw [hlen_forb]; exact idx.isLt
    let pr := forb[idx.val]'hidx_lt
    have hlen_tup : pr.1.length = k := by
      rcases List.mem_cons.mp (List.getElem_mem hidx_lt) with h0 | htail
      · change pr = (List.replicate k 0, false) at h0; rw [h0]; simp
      · exact ((bpath_emitted_prop hk q₀).2 pr htail).1
    have htake_s₀ : (q₀.steps ++ pr.1.map BPathStep.horiz).take
        ((q₀.steps ++ pr.1.map BPathStep.horiz).length - k) = q₀.steps := by
      rw [List.length_append, List.length_map, hlen_tup, Nat.add_sub_cancel, List.take_left]
    have hmap_horiz : bStepsToPathSteps (pr.1.map BPathStep.horiz) = pr.1.map PathStep.horiz := by
      simp [bStepsToPathSteps, List.map_map, Function.comp_def]
    have htake_q : ((evalBPathStack k (q₀.steps ++ pr.1.map BPathStep.horiz)).1.take k).reverse =
        pr.1 := by
      rw [evalBPathStack_fst_eq, bStepsToPathSteps_append, hmap_horiz]
      exact evalPathStack_append_map_horiz_take (bStepsToPathSteps q₀.steps) pr.1 hlen_tup
    have hnodup : forb.Nodup := by
      rw [List.nodup_cons]; exact ⟨q₀.validEmitted.1, q₀.validEmitted.2⟩
    apply Prod.ext
    · apply Fin.ext; dsimp only
      rw [htake_s₀, htake_q]
      exact List.Nodup.idxOf_getElem hnodup idx.val hidx_lt
    · exact AutomaticBPathAt.ext htake_s₀

private def bpathStepEquiv {k n m : ℕ} (hk : 2 ≤ k) (hdiag : (k - 1) * (m + 1) ≤ n + 1) :
    AutomaticBPathAt k (n + 1) (m + 1) ⊕
      (Fin (m + 1) × (if k ≤ n + 1 then AutomaticBPathAt k (n + 1 - k) m else Unit)) ≃
      (Bool × AutomaticBPathAt k (n + 1) m) ⊕ (Fin (m + 2) × AutomaticBPathAt k n (m + 1)) := by
  have hdrop_u :
      { p : { _u : Unit // (k - 1) * (m + 1) ≤ n + 1 } × Bool × AutomaticBPathAt k (n + 1) m //
        let tup := ((evalBPathStack k p.2.2.steps).1.take k).reverse
        (tup, p.2.1) ≠ (List.replicate k 0, false) ∧
          (tup, p.2.1) ∉ (evalBPathStack k p.2.2.steps).2 } ≃
      { p : Bool × AutomaticBPathAt k (n + 1) m //
        let tup := ((evalBPathStack k p.2.steps).1.take k).reverse
        (tup, p.1) ≠ (List.replicate k 0, false) ∧
          (tup, p.1) ∉ (evalBPathStack k p.2.steps).2 } :=
    { toFun := fun p ↦ ⟨p.1.2, p.2⟩, invFun := fun p ↦ ⟨(⟨(), hdiag⟩, p.1), p.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  by_cases hm : m = 0
  · subst hm
    have hbase : ∀ (q : AutomaticBPathAt k (n + 1) 0),
        ((evalBPathStack k q.steps).1.take k).reverse = List.replicate k 0 ∧
          (evalBPathStack k q.steps).2 = [] := by
      intro q
      have hq := (automaticBPathAt_zero_iff k (n + 1)).left_inv q
      have hsteps : q.steps = List.replicate (n + 1) (.horiz 0) :=
        (congrArg (fun x : AutomaticBPathAt k (n + 1) 0 ↦ x.steps) hq).symm
      rw [hsteps]
      have hl := evalBPathStack_emitted_len k (List.replicate (n + 1) (BPathStep.horiz 0))
      have hy : pathEndY (bStepsToPathSteps (List.replicate (n + 1) (BPathStep.horiz 0))) = 0 := by
        simp [bStepsToPathSteps]
      rw [hy] at hl
      have hgen : ∀ (l : ℕ) (stk : List ℕ) (em : List (List ℕ × Bool)),
          (evalBPathStackFrom k 0 stk em (List.replicate l (.horiz 0))).1 =
            List.replicate l 0 ++ stk := by
        intro l; induction l with
        | zero => intro stk em; simp
        | succ l ih =>
          intro stk em; rw [List.replicate_succ, evalBPathStackFrom_cons_horiz, ih]
          clear ih; induction l with
          | zero => simp
          | succ l' ihl =>
            rw [List.replicate_succ]
            calc List.replicate (l' + 1) 0 ++ 0 :: stk
                = 0 :: (List.replicate l' 0 ++ 0 :: stk) := rfl
              _ = 0 :: (0 :: List.replicate l' 0 ++ stk) := by rw [ihl]; rfl
      have hrep_append : ∀ m' : ℕ, List.replicate m' 0 ++ [0] = List.replicate (m' + 1) 0 := by
        intro m'; induction m' with
        | zero => rfl
        | succ m' ih => rw [List.replicate_succ, List.cons_append, ih]; rfl
      refine ⟨?_, List.eq_nil_of_length_eq_zero hl⟩
      rw [evalBPathStack, hgen (n + 1) [0] [], hrep_append (n + 1), List.take_replicate,
        Nat.min_eq_left (by omega), List.reverse_replicate]
    have he_if : (if k ≤ n + 1 then AutomaticBPathAt k (n + 1 - k) 0 else Unit) ≃ Unit := by
      split_ifs <;> [exact automaticBPathAt_zero_iff k (n + 1 - k); exact Equiv.refl Unit]
    let p_pred : Bool × AutomaticBPathAt k (n + 1) 0 → Prop := fun p ↦
      let tup := ((evalBPathStack k p.2.steps).1.take k).reverse
      ¬ ((tup, p.1) ≠ (List.replicate k 0, false) ∧ (tup, p.1) ∉ (evalBPathStack k p.2.steps).2)
    have hforb : (Fin 1 × (if k ≤ n + 1 then AutomaticBPathAt k (n + 1 - k) 0 else Unit)) ≃
        { p // p_pred p } :=
      { toFun := fun _ ↦ ⟨(false, (automaticBPathAt_zero_iff k (n + 1)).symm ()), by
          dsimp only [p_pred]; rw [(hbase _).1]; simp⟩
        invFun := fun _ ↦ (0, he_if.symm ())
        left_inv := fun ⟨idx, q⟩ ↦ Prod.ext (Fin.ext (by omega)) (he_if.injective (by simp))
        right_inv := fun ⟨⟨b, q⟩, hnot⟩ ↦ by
          dsimp only [p_pred] at hnot
          have hb := hbase q; rw [hb.1, hb.2] at hnot
          have hb' : b = false := by simpa using hnot
          subst hb'
          exact Subtype.ext
            (Prod.ext rfl ((automaticBPathAt_zero_iff k (n + 1)).injective rfl)) }
    have hnot_eq : { p // ¬ p_pred p } ≃ { p : Bool × AutomaticBPathAt k (n + 1) 0 //
        let tup := ((evalBPathStack k p.2.steps).1.take k).reverse
        (tup, p.1) ≠ (List.replicate k 0, false) ∧ (tup, p.1) ∉ (evalBPathStack k p.2.steps).2 } :=
      { toFun := fun p ↦ ⟨p.1, not_not.mp p.2⟩, invFun := fun p ↦ ⟨p.1, not_not.mpr p.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have h1 := (bpathLastStepEquiv k n 0).trans (Equiv.sumCongr hdrop_u (Equiv.refl _))
    refine (Equiv.sumCongr h1 hforb).trans ?_
    exact (Equiv.sumAssoc _ _ _).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
        ((Equiv.sumAssoc _ _ _).symm.trans
          (Equiv.sumCongr (((Equiv.sumComm _ _).trans
            (Equiv.sumCongr (Equiv.refl _) hnot_eq.symm)).trans (Equiv.sumCompl p_pred))
            (Equiv.refl _))))
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hkn : k ≤ n + 1 := bpath_forbidden_to_horiz hk hdiag hm1
    have he_if : (if k ≤ n + 1 then AutomaticBPathAt k (n + 1 - k) m else Unit) ≃
        AutomaticBPathAt k (n + 1 - k) m := Equiv.cast (by simp [hkn])
    let p_pred : Bool × AutomaticBPathAt k (n + 1) m → Prop := fun p ↦
      let tup := ((evalBPathStack k p.2.steps).1.take k).reverse
      (tup, p.1) = (List.replicate k 0, false) ∨ (tup, p.1) ∈ (evalBPathStack k p.2.steps).2
    have hcomp_ok : { p // ¬ p_pred p } ≃ { p : Bool × AutomaticBPathAt k (n + 1) m //
        let tup := ((evalBPathStack k p.2.steps).1.take k).reverse
        (tup, p.1) ≠ (List.replicate k 0, false) ∧ (tup, p.1) ∉ (evalBPathStack k p.2.steps).2 } :=
      { toFun := fun p ↦ ⟨p.1, by simpa [p_pred, not_or] using p.2⟩
        invFun := fun p ↦ ⟨p.1, by simpa [p_pred, not_or] using p.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have h1 := (bpathLastStepEquiv k n m).trans (Equiv.sumCongr hdrop_u (Equiv.refl _))
    have h2 := (Equiv.prodCongr (Equiv.refl _) he_if).trans
      (bpathForbiddenEquiv hk hm1 hdiag).symm
    refine (Equiv.sumCongr h1 h2).trans ?_
    exact (Equiv.sumAssoc _ _ _).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
        ((Equiv.sumAssoc _ _ _).symm.trans
          (Equiv.sumCongr (((Equiv.sumComm _ _).trans
            (Equiv.sumCongr (Equiv.refl _) hcomp_ok.symm)).trans (Equiv.sumCompl p_pred))
            (Equiv.refl _))))

private lemma dfaPathCount_neg_eq_zero {k : ℕ} (hk : 2 ≤ k) {n : ℤ} {m : ℕ}
    (hm : 1 ≤ m) (hn : n < 0) : dfaPathCount k n m = 0 := by
  have hlt : n < ((k : ℤ) - 1) * (m : ℤ) := by
    have : (0 : ℤ) ≤ ((k : ℤ) - 1) * (m : ℤ) := mul_nonneg (by omega) (by omega); omega
  exact dfaPathCount_eq_zero hk hm hlt

/-- Bijective enumeration: for `2 ≤ k`, the number of automatic $B$-paths ending at `(n, m)`
equals `dfaPathCount k n m`. -/
theorem card_automaticBPathAt {k : ℕ} (hk : 2 ≤ k) (n m : ℕ) :
    (Fintype.card (AutomaticBPathAt k n m) : ℤ) = dfaPathCount k (n : ℤ) m := by
  induction hsum : n + m using Nat.strong_induction_on generalizing n m with
  | _ s ih =>
    subst hsum
    cases m with
    | zero =>
      rw [Fintype.card_congr (automaticBPathAt_zero_iff k n), Fintype.card_unit, Nat.cast_one,
        dfaPathCount_zero_right hk, ite_eq_left (by omega)]
    | succ m =>
      cases n with
      | zero =>
        have hfalse : ¬ (k - 1) * (m + 1) ≤ 0 := by
          have : 1 * 1 ≤ (k - 1) * (m + 1) := Nat.mul_le_mul (by omega) (by omega); omega
        have hc0 : Fintype.card (AutomaticBPathAt k 0 (m + 1)) = 0 :=
          Fintype.card_eq_zero_iff.mpr ⟨fun p ↦ hfalse (bpath_diag_le p)⟩
        rw [hc0, Nat.cast_zero]; change (0 : ℤ) = dfaPathCount k (0 : ℤ) (m + 1)
        rw [dfaPathCount_eq_zero hk (by omega) (by
          have : (1 : ℤ) ≤ ((k : ℤ) - 1) * ((m + 1 : ℕ) : ℤ) := by push_cast; nlinarith
          omega)]
      | succ n =>
        by_cases hlt : n + 1 < (k - 1) * (m + 1)
        · have hc0 : Fintype.card (AutomaticBPathAt k (n + 1) (m + 1)) = 0 :=
            Fintype.card_eq_zero_iff.mpr ⟨fun p ↦ Nat.not_le_of_gt hlt (bpath_diag_le p)⟩
          rw [hc0, Nat.cast_zero, dfaPathCount_eq_zero hk (by omega) (by
            have h1 : ((n + 1 : ℕ) : ℤ) < ((k : ℤ) - 1) * ((m + 1 : ℕ) : ℤ) := by
              have : ((n + 1 : ℕ) : ℤ) < (((k - 1) * (m + 1) : ℕ) : ℤ) := Int.ofNat_lt.mpr hlt
              push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at this ⊢; exact this
            exact h1)]
        · have hdiag : (k - 1) * (m + 1) ≤ n + 1 := Nat.le_of_not_lt hlt
          let T := if k ≤ n + 1 then AutomaticBPathAt k (n + 1 - k) m else Unit
          have _ : Fintype T := by dsimp [T]; split_ifs <;> infer_instance
          have e : AutomaticBPathAt k (n + 1) (m + 1) ⊕ (Fin (m + 1) × T) ≃
              (Bool × AutomaticBPathAt k (n + 1) m) ⊕
                (Fin (m + 2) × AutomaticBPathAt k n (m + 1)) :=
            bpathStepEquiv hk hdiag
          have hcard := Fintype.card_congr e
          rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin] at hcard
          have hcard_z : (Fintype.card (AutomaticBPathAt k (n + 1) (m + 1)) : ℤ) +
              ((m : ℤ) + 1) * (Fintype.card T : ℤ) =
              2 * (Fintype.card (AutomaticBPathAt k (n + 1) m) : ℤ) +
                ((m : ℤ) + 2) * (Fintype.card (AutomaticBPathAt k n (m + 1)) : ℤ) := by
            exact_mod_cast hcard
          have h1 := ih (n + 1 + m) (by omega) (n + 1) m rfl
          have h2 := ih (n + (m + 1)) (by omega) n (m + 1) rfl
          have h3 : (Fintype.card T : ℤ) =
              dfaPathCount k ((n + 1 : ℕ) - (k : ℤ)) m := by
            dsimp only [T]
            split_ifs with hkn
            · have heq := ih (n + 1 - k + m) (by omega) (n + 1 - k) m rfl
              rwa [show ((n + 1 - k : ℕ) : ℤ) = (n + 1 : ℕ) - (k : ℤ) by omega] at heq
            · have hm0 : m = 0 := by
                by_contra hm_ne
                exact hkn (bpath_forbidden_to_horiz hk hdiag (Nat.one_le_iff_ne_zero.mpr hm_ne))
              subst hm0
              have hk_le : k - 1 ≤ n + 1 := by simpa using hdiag
              rw [Fintype.card_unit, Nat.cast_one, dfaPathCount_zero_right hk,
                ite_eq_left (by omega)]
          have hrec := dfaPathCount_eq hk (n := ((n + 1 : ℕ) : ℤ)) (m := m + 1) (by omega) (by
            have : (((k - 1) * (m + 1) : ℕ) : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := Int.ofNat_le.mpr hdiag
            push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at this ⊢; exact this)
          simp only [Nat.add_sub_cancel] at hrec
          have hns : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by omega
          rw [hns] at hrec
          rw [h1, h2, h3] at hcard_z
          rw [hrec]
          simp only [Nat.cast_add, Nat.cast_one] at hcard_z ⊢
          linarith

/-- Boundary-condition counterexample witness: with `b_{n, 0} = 1` restricted to `0 ≤ n`,
`dfaPathCountUnrepaired 2 1 1 = 2` whereas `Fintype.card (AutomaticBPathAt 2 1 1) = 1`. -/
theorem dfaPathCountUnrepaired_ne_card :
    dfaPathCountUnrepaired 2 1 1 = 2 ∧
      Fintype.card (AutomaticBPathAt 2 1 1) = 1 ∧
      dfaPathCountUnrepaired 2 1 1 ≠ (Fintype.card (AutomaticBPathAt 2 1 1) : ℤ) := by
  have h1 : dfaPathCountUnrepaired 2 1 1 = 2 := by
    rw [dfaPathCountUnrepaired, ite_eq_right (by omega), ite_eq_right (by norm_num)]
    have ha : dfaPathCountUnrepaired 2 1 0 = 1 := by
      rw [dfaPathCountUnrepaired, ite_eq_right (by omega)]; rfl
    have hb : dfaPathCountUnrepaired 2 0 1 = 0 := by
      rw [dfaPathCountUnrepaired, ite_eq_right (by omega), ite_eq_left (by norm_num)]
    have hc : dfaPathCountUnrepaired 2 (-1) 0 = 0 := by
      rw [dfaPathCountUnrepaired, ite_eq_right (by omega)]; rfl
    norm_num [ha, hb, hc]
  have h2 : (Fintype.card (AutomaticBPathAt 2 1 1) : ℤ) = 1 := by
    rw [card_automaticBPathAt (by omega) 1 1, dfaPathCount_eq (by omega) (by omega) (by norm_num)]
    have ha : dfaPathCount 2 1 0 = 1 := by rw [dfaPathCount_zero_right (by omega)]; norm_num
    have hb : dfaPathCount 2 0 1 = 0 := by
      rw [dfaPathCount_eq_zero (by omega) (by omega) (by norm_num)]
    have hc : dfaPathCount 2 (-1) 0 = 1 := by rw [dfaPathCount_zero_right (by omega)]; norm_num
    norm_num [ha, hb, hc]
  exact ⟨h1, by omega, by omega⟩

private def dfaCountNat (k x m : ℕ) : ℤ := dfaPathCount k (x : ℤ) m

private def dfaNextRow (stepFn : ℕ → ℤ → ℤ → ℤ → ℤ) (x : ℕ) (acc : ℤ) :
    List ℤ → List ℤ → List ℤ
  | prevX :: rest, prevKm :: restKm =>
    let val := stepFn x acc prevX prevKm
    val :: dfaNextRow stepFn (x + 1) val rest restKm
  | _, _ => []

private lemma dfaNextRow_spec (f : ℕ → ℤ) (stepFn : ℕ → ℤ → ℤ → ℤ → ℤ)
    (g h : ℕ → ℤ) (hrec : ∀ x : ℕ, stepFn x (f (x - 1)) (g x) (h x) = f x)
    (N x : ℕ) (hx : 1 ≤ x) :
    dfaNextRow stepFn x (f (x - 1))
      ((List.range N).map (fun i ↦ g (x + i))) ((List.range N).map (fun i ↦ h (x + i))) =
      (List.range N).map (fun i ↦ f (x + i)) := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.add_zero, dfaNextRow, hrec]
    congr 1
    have h1 : ((fun i ↦ g (x + i)) ∘ Nat.succ) = fun i ↦ g (x + 1 + i) := by
      funext i; dsimp only [Function.comp_apply]; congr 1; omega
    have h2 : ((fun i ↦ h (x + i)) ∘ Nat.succ) = fun i ↦ h (x + 1 + i) := by
      funext i; dsimp only [Function.comp_apply]; congr 1; omega
    have h3 : ((fun i ↦ f (x + i)) ∘ Nat.succ) = fun i ↦ f (x + 1 + i) := by
      funext i; dsimp only [Function.comp_apply]; congr 1; omega
    rw [h1, h2, h3]; simpa [Nat.add_sub_cancel] using ih (x + 1) (by omega)

private lemma dfaNextRow_take_eq (stepFn : ℕ → ℤ → ℤ → ℤ → ℤ) :
    ∀ (N : ℕ) (a b : List ℤ) (x : ℕ) (acc : ℤ),
      a.length = N → b.length ≥ N →
      dfaNextRow stepFn x acc a b = dfaNextRow stepFn x acc a (b.take N) := by
  intro N a; induction a generalizing N with
  | nil => intro b x acc ha _; cases N with | zero => simp [dfaNextRow] | succ _ => simp at ha
  | cons a0 ar iha =>
    intro b x acc ha hb; cases N with
    | zero => simp at ha
    | succ N' => cases b with | nil => simp at hb | cons b0 br =>
      simp only [List.take_succ_cons, dfaNextRow]
      congr 1; exact iha N' br (x + 1) _ (by simp at ha; omega) (by simp at hb; omega)

private def dfaPad (k : ℕ) : ℕ → List ℤ
  | 0 => List.replicate (k - 1) 0 ++ [1]
  | _ + 1 => List.replicate k 0

private lemma dfaPad_len {k : ℕ} (hk : 2 ≤ k) (m : ℕ) : (dfaPad k m).length = k := by
  cases m with
  | zero => simp [dfaPad]; omega
  | succ _ => simp [dfaPad]

private def dfaRowDP (k N : ℕ) : ℕ → List ℤ
  | 0 => List.replicate (N + 1) 1
  | m + 1 =>
    let prev := dfaRowDP k N m
    0 :: dfaNextRow
      (fun x acc prevX prevKm ↦
        if (x : ℤ) < ((k : ℤ) - 1) * ((m : ℤ) + 1) then 0
        else 2 * prevX + ((m : ℤ) + 2) * acc - ((m : ℤ) + 1) * prevKm)
      1 0 prev.tail (dfaPad k m ++ prev).tail

private lemma dfaRowDP_spec {k : ℕ} (hk : 2 ≤ k) (N m : ℕ) :
    dfaRowDP k N m = (List.range (N + 1)).map (fun x ↦ dfaCountNat k x m) := by
  induction m with
  | zero =>
    apply List.ext_getElem
    · simp [dfaRowDP]
    · intro i h1 h2
      simp only [dfaRowDP, dfaCountNat, List.getElem_replicate, List.getElem_map,
        List.getElem_range]
      rw [dfaPathCount_zero_right hk, ite_eq_left (by omega)]
  | succ m ih =>
    rw [dfaRowDP, ih]
    have h0 : dfaCountNat k 0 (m + 1) = 0 :=
      dfaPathCount_eq_zero hk (by omega) (by push_cast; nlinarith)
    have hpad_len : (dfaPad k m).length = k := dfaPad_len hk m
    have hlen_sh : (dfaPad k m ++
        (List.range (N + 1)).map (fun x ↦ dfaCountNat k x m)).tail.length ≥ N := by
      simp only [List.length_tail, List.length_append, hpad_len, List.length_map,
        List.length_range]
      omega
    have htake_eq : (dfaPad k m ++
          (List.range (N + 1)).map (fun x ↦ dfaCountNat k x m)).tail.take N =
        (List.range N).map (fun i ↦ dfaPathCount k (((1 + i : ℕ) : ℤ) - (k : ℤ)) m) := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_tail, List.length_append, hpad_len,
          List.length_map, List.length_range]
        omega
      · intro i h1 h2
        simp only [List.getElem_take, List.getElem_tail, List.getElem_append, hpad_len,
          List.getElem_map, List.getElem_range, dfaCountNat]
        split_ifs with hlt
        · cases m with
          | zero =>
            simp only [dfaPad, List.getElem_append, List.length_replicate, List.getElem_replicate,
              List.getElem_singleton]
            split_ifs with hlt2
            · rw [dfaPathCount_zero_right hk, ite_eq_right (by omega)]
            · have heq : ((1 + i : ℕ) : ℤ) - (k : ℤ) = -1 := by omega
              rw [heq, dfaPathCount_zero_right hk, ite_eq_left (by omega)]
          | succ m' =>
            simp only [dfaPad, List.getElem_replicate]
            rw [dfaPathCount_neg_eq_zero hk (by omega) (by omega)]
        · congr 2; omega
    have hlen_tail : ((List.range (N + 1)).map
        (fun x ↦ dfaCountNat k x m)).tail.length = N := by simp
    rw [dfaNextRow_take_eq _ N _ _ 1 0 hlen_tail hlen_sh, htake_eq]
    have hstep := dfaNextRow_spec (fun x ↦ dfaCountNat k x (m + 1))
      (fun x acc prevX prevKm ↦
        if (x : ℤ) < ((k : ℤ) - 1) * ((m : ℤ) + 1) then 0
        else 2 * prevX + ((m : ℤ) + 2) * acc - ((m : ℤ) + 1) * prevKm)
      (fun x ↦ dfaCountNat k x m) (fun x ↦ dfaPathCount k ((x : ℤ) - (k : ℤ)) m)
      (fun x ↦ by
        cases x with
        | zero =>
          have hlt0 : ((0 : ℕ) : ℤ) < ((k : ℤ) - 1) * ((m : ℤ) + 1) := by push_cast; nlinarith
          rw [ite_eq_left hlt0, h0]
        | succ x =>
          simp only [dfaCountNat]
          by_cases hlt : ((x + 1 : ℕ) : ℤ) < ((k : ℤ) - 1) * ((m : ℤ) + 1)
          · rw [ite_eq_left hlt,
              dfaPathCount_eq_zero hk (by omega) (by push_cast at hlt ⊢; linarith)]
          · rw [ite_eq_right hlt]
            have hle : ((k : ℤ) - 1) * ((m + 1 : ℕ) : ℤ) ≤ ((x + 1 : ℕ) : ℤ) := by
              push_cast at hlt ⊢; linarith
            conv_rhs => rw [dfaPathCount_eq hk (by omega) hle]
            simp only [Nat.add_sub_cancel]
            have hx1 : (((x + 1 : ℕ) : ℤ) - 1) = (x : ℤ) := by omega
            rw [hx1]; push_cast; ring)
      N 1 (by omega)
    rw [List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
    simp only [List.map_cons, List.map_map]
    rw [h0]; congr 1
    have h1 : ((fun x ↦ dfaCountNat k x m) ∘ Nat.succ) =
        fun i ↦ dfaCountNat k (1 + i) m := by funext i; simp [Nat.add_comm]
    have h2 : ((fun x ↦ dfaCountNat k x (m + 1)) ∘ Nat.succ) =
        fun i ↦ dfaCountNat k (1 + i) (m + 1) := by funext i; simp [Nat.add_comm]
    rw [h1, h2]; simpa [h0] using hstep

private lemma dfaCountNat_eq_dp {k : ℕ} (hk : 2 ≤ k) (n m : ℕ) :
    dfaCountNat k n m = (dfaRowDP k n m).getLastD 0 := by
  have hspec := dfaRowDP_spec hk n m
  rw [List.range_succ, List.map_append, List.map_singleton] at hspec
  rw [hspec, List.getLastD_concat]

/-- Initial values of `b_{(2 - 1) n, n}` for binary minimal DFAs (`k = 2`, `n = 0..5`). -/
theorem dfaPathCount_table_k2 :
    (List.range 6).map (fun n : ℕ ↦ dfaPathCount 2 (((2 : ℤ) - 1) * (n : ℤ)) n) =
      [1, 1, 6, 60, 900, 18480] := by
  have hcast : ∀ n : ℕ, dfaPathCount 2 (((2 : ℤ) - 1) * (n : ℤ)) n =
      dfaCountNat 2 ((2 - 1) * n) n := fun n ↦ by
    dsimp only [dfaCountNat]; apply congrArg (fun z ↦ dfaPathCount 2 z n); omega
  simp_rw [hcast, dfaCountNat_eq_dp (k := 2) (by omega)]; decide

/-- Initial values of `b_{(3 - 1) n, n}` for ternary minimal DFAs (`k = 3`, `n = 0..4`). -/
theorem dfaPathCount_table_k3 :
    (List.range 5).map (fun n : ℕ ↦ dfaPathCount 3 (((3 : ℤ) - 1) * (n : ℤ)) n) =
      [1, 1, 14, 532, 42644] := by
  have hcast : ∀ n : ℕ, dfaPathCount 3 (((3 : ℤ) - 1) * (n : ℤ)) n =
      dfaCountNat 3 ((3 - 1) * n) n := fun n ↦ by
    dsimp only [dfaCountNat]; apply congrArg (fun z ↦ dfaPathCount 3 z n); omega
  simp_rw [hcast, dfaCountNat_eq_dp (k := 3) (by omega)]; decide

/-- Initial values of `b_{(4 - 1) n, n}` for quaternary minimal DFAs (`k = 4`, `n = 0..4`). -/
theorem dfaPathCount_table_k4 :
    (List.range 5).map (fun n : ℕ ↦ dfaPathCount 4 (((4 : ℤ) - 1) * (n : ℤ)) n) =
      [1, 1, 30, 3900, 1460700] := by
  have hcast : ∀ n : ℕ, dfaPathCount 4 (((4 : ℤ) - 1) * (n : ℤ)) n =
      dfaCountNat 4 ((4 - 1) * n) n := fun n ↦ by
    dsimp only [dfaCountNat]; apply congrArg (fun z ↦ dfaPathCount 4 z n); omega
  simp_rw [hcast, dfaCountNat_eq_dp (k := 4) (by omega)]; decide

/-- Initial values of `b_{(5 - 1) n, n}` for `5`-ary minimal DFAs (`k = 5`, `n = 0..4`). -/
theorem dfaPathCount_table_k5 :
    (List.range 5).map (fun n : ℕ ↦ dfaPathCount 5 (((5 : ℤ) - 1) * (n : ℤ)) n) =
      [1, 1, 62, 26164, 43023908] := by
  have hcast : ∀ n : ℕ, dfaPathCount 5 (((5 : ℤ) - 1) * (n : ℤ)) n =
      dfaCountNat 5 ((5 - 1) * n) n := fun n ↦ by
    dsimp only [dfaCountNat]; apply congrArg (fun z ↦ dfaPathCount 5 z n); omega
  simp_rw [hcast, dfaCountNat_eq_dp (k := 5) (by omega)]; decide

end Papers.arxiv_2404_08415
