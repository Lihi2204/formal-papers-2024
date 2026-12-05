module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwoo Kim, "Program Synthesis is
   $\Sigma_3^0$-Complete", arXiv:2405.16997, https://arxiv.org/abs/2405.16997. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16997.ImpSemantics

/-!
# Regular Tree Grammars and Loop-Free Sublanguages of IMP

This module formalizes regular tree grammars (`RTG`) generating sublanguages of `IMP`,
including the full grammar `gImp` (`fig:gtgt`), the loop-free constant grammar `gConst`
(`6variants.tex:278`), Example `ex:suboptimal`'s grammar `gSuboptimal` (`6variants.tex:176-180`),
primitive-recursive grammar membership (`primrec_rtg_memBool`), and primitive-recursive total
evaluation for loop-free statements (`evalLoopFree`, `primrec_stmt_depth`).

## Main definitions

* `Papers.arxiv_2405_16997.RTGRhs`, `RTGRule`, `RTG`: regular tree grammars over `IMP`.
* `Papers.arxiv_2405_16997.RTG.mem`, `RTG.memBool`, `RTG.IsLoopFree`, `Stmt.IsLoopFree`.
* `Papers.arxiv_2405_16997.gImp`, `gConst`, `gSuboptimal`.
* `Papers.arxiv_2405_16997.evalLoopFree`, `Stmt.depth`.

## Main results

* `Papers.arxiv_2405_16997.primrec_rtg_memBool`: uniform primitive recursiveness of grammar
  membership `(G, s) ↦ s ∈ L(G)`.
* `Papers.arxiv_2405_16997.isLoopFree_of_derivesStmt`, `evalStmt_iff_evalLoopFree`,
  `execStmt_depth_of_isLoopFree`, `primrec_stmt_depth`.
* `Papers.arxiv_2405_16997.mem_gImp`, `mem_gConst_ofNat`, `exists_const_of_mem_gConst`.
-/

public section

open Encodable Denumerable

namespace Papers.arxiv_2405_16997

/-! ### Regular tree grammars for sublanguages of IMP -/

/-- Right-hand side of a regular tree grammar production over the operators of `IMP`
(`fig:gtgt`). -/
inductive RTGRhs : Type
  /-- Arithmetic literal `0`. -/
  | aZero
  /-- Arithmetic literal `1`. -/
  | aOne
  /-- Specific variable `x_v`. -/
  | aVar (v : ℕ)
  /-- Any variable `x_v` (`v : ℕ`), as in the full grammar `G_IMP`. -/
  | aAnyVar
  /-- Addition `N₁ + N₂`. -/
  | aAdd (n₁ n₂ : ℕ)
  /-- Subtraction `N₁ - N₂`. -/
  | aSub (n₁ n₂ : ℕ)
  /-- Multiplication `N₁ * N₂`. -/
  | aMul (n₁ n₂ : ℕ)
  /-- Division `N₁ / N₂`. -/
  | aDiv (n₁ n₂ : ℕ)
  /-- Boolean literal `true`. -/
  | bTt
  /-- Boolean literal `false`. -/
  | bFf
  /-- Boolean negation `!N₁`. -/
  | bNot (n₁ : ℕ)
  /-- Boolean conjunction `N₁ ∧ N₂`. -/
  | bAnd (n₁ n₂ : ℕ)
  /-- Integer comparison `N₁ < N₂`. -/
  | bLt (n₁ n₂ : ℕ)
  /-- Integer equality `N₁ = N₂`. -/
  | bEq (n₁ n₂ : ℕ)
  /-- Assignment to a fixed variable `x_v := N_e`. -/
  | sAssign (v nE : ℕ)
  /-- Assignment to any variable `x_v := N_e` (`v : ℕ`), as in `G_IMP`. -/
  | sAssignAnyVar (nE : ℕ)
  /-- Sequential composition `N₁ ; N₂`. -/
  | sSeq (n₁ n₂ : ℕ)
  /-- Conditional `if N_b then N_s`. -/
  | sIfThen (nB nS : ℕ)
  /-- Loop `while N_b do N_s`. -/
  | sWhileDo (nB nS : ℕ)
  deriving DecidableEq, Repr

/-- A single production `lhs ::= rhs` of a regular tree grammar. -/
@[ext]
structure RTGRule where
  /-- Left-hand side nonterminal index. -/
  lhs : ℕ
  /-- Right-hand side constructor and child nonterminals. -/
  rhs : RTGRhs
  deriving DecidableEq, Repr

/-- A regular tree grammar generating a sublanguage of `IMP` statements. -/
@[ext]
structure RTG where
  /-- Start nonterminal index. -/
  start : ℕ
  /-- Finite list of productions. -/
  rules : List RTGRule
  deriving DecidableEq, Repr

/-- Exact encoding `RTGRhs → ℕ`. -/
@[expose]
def encodeRTGRhs : RTGRhs → ℕ
  | .aZero => 0
  | .aOne => 1
  | .aAnyVar => 2
  | .bTt => 3
  | .bFf => 4
  | .aVar v => 14 * v + 5
  | .aAdd a b => 14 * Nat.pair a b + 6
  | .aSub a b => 14 * Nat.pair a b + 7
  | .aMul a b => 14 * Nat.pair a b + 8
  | .aDiv a b => 14 * Nat.pair a b + 9
  | .bNot a => 14 * a + 10
  | .bAnd a b => 14 * Nat.pair a b + 11
  | .bLt a b => 14 * Nat.pair a b + 12
  | .bEq a b => 14 * Nat.pair a b + 13
  | .sAssign v e => 14 * Nat.pair v e + 14
  | .sAssignAnyVar e => 14 * e + 15
  | .sSeq a b => 14 * Nat.pair a b + 16
  | .sIfThen a b => 14 * Nat.pair a b + 17
  | .sWhileDo a b => 14 * Nat.pair a b + 18

/-- Inverse of `encodeRTGRhs`. -/
@[expose]
def decodeRTGRhs : ℕ → RTGRhs
  | 0 => .aZero
  | 1 => .aOne
  | 2 => .aAnyVar
  | 3 => .bTt
  | 4 => .bFf
  | n + 5 =>
    let q := n / 14
    match n % 14 with
    | 0 => .aVar q
    | 1 => .aAdd q.unpair.1 q.unpair.2
    | 2 => .aSub q.unpair.1 q.unpair.2
    | 3 => .aMul q.unpair.1 q.unpair.2
    | 4 => .aDiv q.unpair.1 q.unpair.2
    | 5 => .bNot q
    | 6 => .bAnd q.unpair.1 q.unpair.2
    | 7 => .bLt q.unpair.1 q.unpair.2
    | 8 => .bEq q.unpair.1 q.unpair.2
    | 9 => .sAssign q.unpair.1 q.unpair.2
    | 10 => .sAssignAnyVar q
    | 11 => .sSeq q.unpair.1 q.unpair.2
    | 12 => .sIfThen q.unpair.1 q.unpair.2
    | _ => .sWhileDo q.unpair.1 q.unpair.2

/-- `decodeRTGRhs` is a left inverse of `encodeRTGRhs`. -/
theorem decodeRTGRhs_encodeRTGRhs (r : RTGRhs) : decodeRTGRhs (encodeRTGRhs r) = r := by
  cases r with
  | aZero | aOne | aAnyVar | bTt | bFf => rfl
  | aVar v =>
    change decodeRTGRhs ((14 * v) + 5) = .aVar v
    have hq : (14 * v) / 14 = v := by omega
    have hr : (14 * v) % 14 = 0 := by omega
    simp [decodeRTGRhs, hq, hr]
  | aAdd a b =>
    change decodeRTGRhs ((14 * Nat.pair a b + 1) + 5) = .aAdd a b
    have hq : (14 * Nat.pair a b + 1) / 14 = Nat.pair a b := by omega
    have hr : (14 * Nat.pair a b + 1) % 14 = 1 := by omega
    simp [decodeRTGRhs, hq, hr]
  | aSub a b =>
    change decodeRTGRhs ((14 * Nat.pair a b + 2) + 5) = .aSub a b
    have hq : (14 * Nat.pair a b + 2) / 14 = Nat.pair a b := by omega
    have hr : (14 * Nat.pair a b + 2) % 14 = 2 := by omega
    simp [decodeRTGRhs, hq, hr]
  | aMul a b =>
    change decodeRTGRhs ((14 * Nat.pair a b + 3) + 5) = .aMul a b
    have hq : (14 * Nat.pair a b + 3) / 14 = Nat.pair a b := by omega
    have hr : (14 * Nat.pair a b + 3) % 14 = 3 := by omega
    simp [decodeRTGRhs, hq, hr]
  | aDiv a b =>
    change decodeRTGRhs ((14 * Nat.pair a b + 4) + 5) = .aDiv a b
    have hq : (14 * Nat.pair a b + 4) / 14 = Nat.pair a b := by omega
    have hr : (14 * Nat.pair a b + 4) % 14 = 4 := by omega
    simp [decodeRTGRhs, hq, hr]
  | bNot a =>
    change decodeRTGRhs ((14 * a + 5) + 5) = .bNot a
    have hq : (14 * a + 5) / 14 = a := by omega
    have hr : (14 * a + 5) % 14 = 5 := by omega
    simp [decodeRTGRhs, hq, hr]
  | bAnd a b =>
    change decodeRTGRhs ((14 * Nat.pair a b + 6) + 5) = .bAnd a b
    have hq : (14 * Nat.pair a b + 6) / 14 = Nat.pair a b := by omega
    have hr : (14 * Nat.pair a b + 6) % 14 = 6 := by omega
    simp [decodeRTGRhs, hq, hr]
  | bLt a b =>
    change decodeRTGRhs ((14 * Nat.pair a b + 7) + 5) = .bLt a b
    have hq : (14 * Nat.pair a b + 7) / 14 = Nat.pair a b := by omega
    have hr : (14 * Nat.pair a b + 7) % 14 = 7 := by omega
    simp [decodeRTGRhs, hq, hr]
  | bEq a b =>
    change decodeRTGRhs ((14 * Nat.pair a b + 8) + 5) = .bEq a b
    have hq : (14 * Nat.pair a b + 8) / 14 = Nat.pair a b := by omega
    have hr : (14 * Nat.pair a b + 8) % 14 = 8 := by omega
    simp [decodeRTGRhs, hq, hr]
  | sAssign v e =>
    change decodeRTGRhs ((14 * Nat.pair v e + 9) + 5) = .sAssign v e
    have hq : (14 * Nat.pair v e + 9) / 14 = Nat.pair v e := by omega
    have hr : (14 * Nat.pair v e + 9) % 14 = 9 := by omega
    simp [decodeRTGRhs, hq, hr]
  | sAssignAnyVar e =>
    change decodeRTGRhs ((14 * e + 10) + 5) = .sAssignAnyVar e
    have hq : (14 * e + 10) / 14 = e := by omega
    have hr : (14 * e + 10) % 14 = 10 := by omega
    simp [decodeRTGRhs, hq, hr]
  | sSeq a b =>
    change decodeRTGRhs ((14 * Nat.pair a b + 11) + 5) = .sSeq a b
    have hq : (14 * Nat.pair a b + 11) / 14 = Nat.pair a b := by omega
    have hr : (14 * Nat.pair a b + 11) % 14 = 11 := by omega
    simp [decodeRTGRhs, hq, hr]
  | sIfThen a b =>
    change decodeRTGRhs ((14 * Nat.pair a b + 12) + 5) = .sIfThen a b
    have hq : (14 * Nat.pair a b + 12) / 14 = Nat.pair a b := by omega
    have hr : (14 * Nat.pair a b + 12) % 14 = 12 := by omega
    simp [decodeRTGRhs, hq, hr]
  | sWhileDo a b =>
    change decodeRTGRhs ((14 * Nat.pair a b + 13) + 5) = .sWhileDo a b
    have hq : (14 * Nat.pair a b + 13) / 14 = Nat.pair a b := by omega
    have hr : (14 * Nat.pair a b + 13) % 14 = 13 := by omega
    simp [decodeRTGRhs, hq, hr]

/-- `decodeRTGRhs` is a right inverse of `encodeRTGRhs`. -/
theorem encodeRTGRhs_decodeRTGRhs (n : ℕ) : encodeRTGRhs (decodeRTGRhs n) = n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | m + 5 =>
    have hlt : m % 14 < 14 := Nat.mod_lt m (by decide)
    have hdiv : 14 * (m / 14) + m % 14 = m := by omega
    simp only [decodeRTGRhs]
    generalize m % 14 = r at hlt hdiv
    match r with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 =>
      simp [encodeRTGRhs]; omega
    | k + 14 => omega

/-- Denumerable (hence primitive-codable) instance for `RTGRhs`. -/
instance instDenumerableRTGRhs : Denumerable RTGRhs :=
  Denumerable.mk'
    { toFun := encodeRTGRhs
      invFun := decodeRTGRhs
      left_inv := decodeRTGRhs_encodeRTGRhs
      right_inv := encodeRTGRhs_decodeRTGRhs }

/-- Primitive-codable instance for `RTGRule`. -/
instance instPrimcodableRTGRule : Primcodable RTGRule :=
  Primcodable.ofEquiv (ℕ × RTGRhs)
    { toFun := fun r ↦ (r.lhs, r.rhs)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Primitive-codable instance for `RTG`. -/
instance instPrimcodableRTG : Primcodable RTG :=
  Primcodable.ofEquiv (ℕ × List RTGRule)
    { toFun := fun G ↦ (G.start, G.rules)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Decidable structural membership of an arithmetic expression from nonterminal `nt` in `G`. -/
@[expose]
def derivesAExp (G : RTG) : ℕ → AExp → Bool
  | nt, .zero => G.rules.any fun r ↦ decide (r.lhs = nt ∧ r.rhs = .aZero)
  | nt, .one => G.rules.any fun r ↦ decide (r.lhs = nt ∧ r.rhs = .aOne)
  | nt, .var v => G.rules.any fun r ↦
      decide (r.lhs = nt ∧ (r.rhs = .aVar v ∨ r.rhs = .aAnyVar))
  | nt, .add e₁ e₂ => G.rules.any fun r ↦
      match r.rhs with
      | .aAdd n₁ n₂ => decide (r.lhs = nt) && derivesAExp G n₁ e₁ && derivesAExp G n₂ e₂
      | _ => false
  | nt, .sub e₁ e₂ => G.rules.any fun r ↦
      match r.rhs with
      | .aSub n₁ n₂ => decide (r.lhs = nt) && derivesAExp G n₁ e₁ && derivesAExp G n₂ e₂
      | _ => false
  | nt, .mul e₁ e₂ => G.rules.any fun r ↦
      match r.rhs with
      | .aMul n₁ n₂ => decide (r.lhs = nt) && derivesAExp G n₁ e₁ && derivesAExp G n₂ e₂
      | _ => false
  | nt, .div e₁ e₂ => G.rules.any fun r ↦
      match r.rhs with
      | .aDiv n₁ n₂ => decide (r.lhs = nt) && derivesAExp G n₁ e₁ && derivesAExp G n₂ e₂
      | _ => false

/-- Decidable structural membership of a Boolean expression from nonterminal `nt` in `G`. -/
@[expose]
def derivesBExp (G : RTG) : ℕ → BExp → Bool
  | nt, .tt => G.rules.any fun r ↦ decide (r.lhs = nt ∧ r.rhs = .bTt)
  | nt, .ff => G.rules.any fun r ↦ decide (r.lhs = nt ∧ r.rhs = .bFf)
  | nt, .not b => G.rules.any fun r ↦
      match r.rhs with
      | .bNot n₁ => decide (r.lhs = nt) && derivesBExp G n₁ b
      | _ => false
  | nt, .and b₁ b₂ => G.rules.any fun r ↦
      match r.rhs with
      | .bAnd n₁ n₂ => decide (r.lhs = nt) && derivesBExp G n₁ b₁ && derivesBExp G n₂ b₂
      | _ => false
  | nt, .lt e₁ e₂ => G.rules.any fun r ↦
      match r.rhs with
      | .bLt n₁ n₂ => decide (r.lhs = nt) && derivesAExp G n₁ e₁ && derivesAExp G n₂ e₂
      | _ => false
  | nt, .eq e₁ e₂ => G.rules.any fun r ↦
      match r.rhs with
      | .bEq n₁ n₂ => decide (r.lhs = nt) && derivesAExp G n₁ e₁ && derivesAExp G n₂ e₂
      | _ => false

/-- Decidable structural membership of a statement from nonterminal `nt` in `G`. -/
@[expose]
def derivesStmt (G : RTG) : ℕ → Stmt → Bool
  | nt, .assign v e => G.rules.any fun r ↦
      match r.rhs with
      | .sAssign w nE => decide (r.lhs = nt ∧ w = v) && derivesAExp G nE e
      | .sAssignAnyVar nE => decide (r.lhs = nt) && derivesAExp G nE e
      | _ => false
  | nt, .seq s₁ s₂ => G.rules.any fun r ↦
      match r.rhs with
      | .sSeq n₁ n₂ => decide (r.lhs = nt) && derivesStmt G n₁ s₁ && derivesStmt G n₂ s₂
      | _ => false
  | nt, .ifThen b s => G.rules.any fun r ↦
      match r.rhs with
      | .sIfThen nB nS => decide (r.lhs = nt) && derivesBExp G nB b && derivesStmt G nS s
      | _ => false
  | nt, .whileDo b s => G.rules.any fun r ↦
      match r.rhs with
      | .sWhileDo nB nS => decide (r.lhs = nt) && derivesBExp G nB b && derivesStmt G nS s
      | _ => false

/-- Language membership `s ∈ L(G)`. -/
@[expose]
def RTG.mem (G : RTG) (s : Stmt) : Prop :=
  derivesStmt G G.start s = true

/-- Boolean language membership `s ∈ L(G)`. -/
@[expose]
def RTG.memBool (G : RTG) (s : Stmt) : Bool :=
  derivesStmt G G.start s

/-- A grammar `G` is **loop-free** if none of its productions introduces a `while` loop
(`6variants.tex`). -/
@[expose]
def RTG.IsLoopFree (G : RTG) : Prop :=
  ∀ r ∈ G.rules, ∀ nB nS, r.rhs ≠ .sWhileDo nB nS

/-- A statement `s` is **loop-free** if it contains no `while` construct. -/
@[expose]
def Stmt.IsLoopFree : Stmt → Prop
  | .assign _ _ => True
  | .seq s₁ s₂ => s₁.IsLoopFree ∧ s₂.IsLoopFree
  | .ifThen _ s => s.IsLoopFree
  | .whileDo _ _ => False

/-- Every statement generated by a loop-free grammar is loop-free. -/
theorem isLoopFree_of_derivesStmt {G : RTG} (hG : G.IsLoopFree) {nt : ℕ} {s : Stmt}
    (hs : derivesStmt G nt s = true) : s.IsLoopFree := by
  induction s generalizing nt with
  | assign _ _ => trivial
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [derivesStmt, List.any_eq_true] at hs
    obtain ⟨r, -, hr⟩ := hs
    cases hrhs : r.rhs with
    | sSeq n₁ n₂ =>
      simp only [hrhs, Bool.and_eq_true] at hr
      exact ⟨ih₁ hr.1.2, ih₂ hr.2⟩
    | _ => simp [hrhs] at hr
  | ifThen b s ih =>
    simp only [derivesStmt, List.any_eq_true] at hs
    obtain ⟨r, -, hr⟩ := hs
    cases hrhs : r.rhs with
    | sIfThen nB nS =>
      simp only [hrhs, Bool.and_eq_true] at hr
      exact ih hr.2
    | _ => simp [hrhs] at hr
  | whileDo b s _ =>
    simp only [derivesStmt, List.any_eq_true] at hs
    obtain ⟨r, hrmem, hr⟩ := hs
    cases hrhs : r.rhs with
    | sWhileDo nB nS => exact absurd hrhs (hG r hrmem nB nS)
    | _ => simp [hrhs] at hr

/-- Total evaluator for loop-free statements (`6variants.tex`). -/
@[expose]
def evalLoopFree : Stmt → State → State
  | .assign v e, σ => σ.set v (evalAExp σ e)
  | .seq s₁ s₂, σ => evalLoopFree s₂ (evalLoopFree s₁ σ)
  | .ifThen b s, σ => if evalBExp σ b then evalLoopFree s σ else σ
  | .whileDo _ _, σ => σ

/-- Every loop-free statement terminates on every state with output `evalLoopFree s σ`. -/
theorem evalStmt_evalLoopFree {s : Stmt} (hs : s.IsLoopFree) (σ : State) :
    EvalStmt s σ (evalLoopFree s σ) := by
  induction s generalizing σ with
  | assign v e => exact EvalStmt.assign v e σ
  | seq s₁ s₂ ih₁ ih₂ => exact EvalStmt.seq (ih₁ hs.1 σ) (ih₂ hs.2 (evalLoopFree s₁ σ))
  | ifThen b s ih =>
    cases hb : evalBExp σ b with
    | true => simpa [evalLoopFree, hb] using EvalStmt.ifTrue hb (ih hs σ)
    | false => simpa [evalLoopFree, hb] using EvalStmt.ifFalse hb
  | whileDo _ _ => exact False.elim hs

/-- For a loop-free statement, `EvalStmt s σ π` is equivalent to `π = evalLoopFree s σ`. -/
theorem evalStmt_iff_evalLoopFree {s : Stmt} (hs : s.IsLoopFree) (σ π : State) :
    EvalStmt s σ π ↔ π = evalLoopFree s σ :=
  ⟨fun h ↦ evalStmt_deterministic h (evalStmt_evalLoopFree hs σ),
   fun h ↦ h ▸ evalStmt_evalLoopFree hs σ⟩

/-- Structural statement depth, serving as a uniform fuel bound for loop-free statements. -/
@[expose]
def Stmt.depth : Stmt → ℕ
  | .assign _ _ => 1
  | .seq s₁ s₂ => max s₁.depth s₂.depth + 1
  | .ifThen _ s => s.depth + 1
  | .whileDo _ s => s.depth + 1

/-- Any loop-free statement evaluates to `evalLoopFree s σ` within `s.depth` fuel steps. -/
theorem execStmt_depth_of_isLoopFree {s : Stmt} (hs : s.IsLoopFree) (σ : State) :
    execStmt s.depth s σ = some (evalLoopFree s σ) := by
  induction s generalizing σ with
  | assign v e => rfl
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [Stmt.depth, execStmt_succ_seq, evalLoopFree]
    rw [execStmt_mono (le_max_left s₁.depth s₂.depth) (ih₁ hs.1 σ)]
    exact execStmt_mono (le_max_right s₁.depth s₂.depth) (ih₂ hs.2 _)
  | ifThen b s ih =>
    simp only [Stmt.depth, execStmt_succ_ifThen, evalLoopFree]
    split_ifs
    · exact ih hs σ
    · rfl
  | whileDo _ _ => exact False.elim hs

/-- Primitive recursiveness of `Stmt.depth`. -/
theorem primrec_stmt_depth : Primrec Stmt.depth := by
  have hnat : Primrec (fun n : ℕ ↦ (decodeStmt n).depth) := by
    let g : Unit → List ℕ → Option ℕ := fun _ prev ↦
      let n := prev.length
      let q := n / 4
      match n % 4 with
      | 0 => some 1
      | 1 => some (max ((prev[q.unpair.1]?).getD 0) ((prev[q.unpair.2]?).getD 0) + 1)
      | _ => some ((prev[q.unpair.2]?).getD 0 + 1)
    have hg : Primrec₂ g := by
      have hlen : Primrec (fun p : Unit × List ℕ ↦ p.2.length) :=
        Primrec.list_length.comp Primrec.snd
      have hq : Primrec (fun p : Unit × List ℕ ↦ p.2.length / 4) :=
        Primrec.nat_div.comp hlen (Primrec.const 4)
      have hr : Primrec (fun p : Unit × List ℕ ↦ p.2.length % 4) :=
        Primrec.nat_mod.comp hlen (Primrec.const 4)
      have hd1 : Primrec (fun p : Unit × List ℕ ↦ (p.2[(p.2.length / 4).unpair.1]?).getD 0) :=
        Primrec.option_getD.comp
          (Primrec.list_getElem?.comp Primrec.snd (Primrec.fst.comp (Primrec.unpair.comp hq)))
          (Primrec.const 0)
      have hd2 : Primrec (fun p : Unit × List ℕ ↦ (p.2[(p.2.length / 4).unpair.2]?).getD 0) :=
        Primrec.option_getD.comp
          (Primrec.list_getElem?.comp Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp hq)))
          (Primrec.const 0)
      have hmax : Primrec (fun p : Unit × List ℕ ↦
          max ((p.2[(p.2.length / 4).unpair.1]?).getD 0)
            ((p.2[(p.2.length / 4).unpair.2]?).getD 0)) :=
        (Primrec.ite (Primrec.nat_le.comp hd1 hd2) hd2 hd1).of_eq fun p ↦ by
          by_cases h : (p.2[(p.2.length / 4).unpair.1]?).getD 0 ≤
              (p.2[(p.2.length / 4).unpair.2]?).getD 0
          · simp [h]
          · simp [h]; omega
      have hbody :=
        Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) (Primrec.const 1)
          (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1))
            (Primrec.succ.comp hmax) (Primrec.succ.comp hd2))
      refine (Primrec.option_some.comp hbody).of_eq fun ⟨_, prev⟩ ↦ ?_
      dsimp only [g]
      have hcases : prev.length % 4 = 0 ∨ prev.length % 4 = 1 ∨
          prev.length % 4 = 2 ∨ prev.length % 4 = 3 := by omega
      rcases hcases with h | h | h | h <;> simp [h]
    have hrec := Primrec.nat_strong_rec (fun (_ : Unit) (n : ℕ) ↦ (decodeStmt n).depth) hg
      fun _ n ↦ by
        simp only [g, List.length_map, List.length_range]
        have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hcases with hr | hr | hr | hr
        · rw [hr, decodeStmt_mod_zero hr]; rfl
        · have hq : n / 4 < n := by omega
          have h1 : (n / 4).unpair.1 < n := lt_of_le_of_lt (n / 4).unpair_left_le hq
          have h2 : (n / 4).unpair.2 < n := lt_of_le_of_lt (n / 4).unpair_right_le hq
          rw [hr, decodeStmt_mod_one hr, List.getElem?_map, List.getElem?_map,
            List.getElem?_range h1, List.getElem?_range h2]
          rfl
        · have hq : n / 4 < n := by omega
          have h2 : (n / 4).unpair.2 < n := lt_of_le_of_lt (n / 4).unpair_right_le hq
          rw [hr, decodeStmt_mod_two hr]
          simp only [List.getElem?_map, List.getElem?_range h2]
          rfl
        · have hq : n / 4 < n := by omega
          have h2 : (n / 4).unpair.2 < n := lt_of_le_of_lt (n / 4).unpair_right_le hq
          rw [hr, decodeStmt_mod_three hr]
          simp only [List.getElem?_map, List.getElem?_range h2]
          rfl
    exact hrec.comp (Primrec.const ()) Primrec.id
  exact (hnat.comp Primrec.encode).of_eq fun s ↦ by
    change (decodeStmt (encodeStmt s)).depth = s.depth
    rw [decodeStmt_encodeStmt]

/-- Standard grammars: `gImp` (`fig:gtgt`), `gConst` (`6variants.tex:278`), and `gSuboptimal`
(`ex:suboptimal`, `6variants.tex:176-180`). -/
@[expose]
def gImp : RTG where
  start := 0
  rules :=
    [ ⟨2, .aZero⟩, ⟨2, .aOne⟩, ⟨2, .aAnyVar⟩,
      ⟨2, .aAdd 2 2⟩, ⟨2, .aSub 2 2⟩, ⟨2, .aMul 2 2⟩, ⟨2, .aDiv 2 2⟩,
      ⟨1, .bTt⟩, ⟨1, .bFf⟩, ⟨1, .bNot 1⟩, ⟨1, .bAnd 1 1⟩, ⟨1, .bLt 2 2⟩, ⟨1, .bEq 2 2⟩,
      ⟨0, .sAssignAnyVar 2⟩, ⟨0, .sSeq 0 0⟩, ⟨0, .sIfThen 1 0⟩, ⟨0, .sWhileDo 1 0⟩ ]

/-- Every arithmetic expression is derivable from nonterminal `2` in `gImp`. -/
theorem derivesAExp_gImp (e : AExp) : derivesAExp gImp 2 e = true := by
  induction e with
  | zero => decide
  | one => decide
  | var v =>
    rw [derivesAExp, List.any_eq_true]
    exact ⟨⟨2, .aAnyVar⟩, by simp [gImp], rfl⟩
  | add _ _ ih₁ ih₂ =>
    rw [derivesAExp, List.any_eq_true]
    exact ⟨⟨2, .aAdd 2 2⟩, by simp [gImp], by simp [ih₁, ih₂]⟩
  | sub _ _ ih₁ ih₂ =>
    rw [derivesAExp, List.any_eq_true]
    exact ⟨⟨2, .aSub 2 2⟩, by simp [gImp], by simp [ih₁, ih₂]⟩
  | mul _ _ ih₁ ih₂ =>
    rw [derivesAExp, List.any_eq_true]
    exact ⟨⟨2, .aMul 2 2⟩, by simp [gImp], by simp [ih₁, ih₂]⟩
  | div _ _ ih₁ ih₂ =>
    rw [derivesAExp, List.any_eq_true]
    exact ⟨⟨2, .aDiv 2 2⟩, by simp [gImp], by simp [ih₁, ih₂]⟩

/-- Every Boolean expression is derivable from nonterminal `1` in `gImp`. -/
theorem derivesBExp_gImp (b : BExp) : derivesBExp gImp 1 b = true := by
  induction b with
  | tt => decide
  | ff => decide
  | not _ ih =>
    rw [derivesBExp, List.any_eq_true]
    exact ⟨⟨1, .bNot 1⟩, by simp [gImp], by simp [ih]⟩
  | and _ _ ih₁ ih₂ =>
    rw [derivesBExp, List.any_eq_true]
    exact ⟨⟨1, .bAnd 1 1⟩, by simp [gImp], by simp [ih₁, ih₂]⟩
  | lt _ _ =>
    rw [derivesBExp, List.any_eq_true]
    exact ⟨⟨1, .bLt 2 2⟩, by simp [gImp], by simp [derivesAExp_gImp]⟩
  | eq _ _ =>
    rw [derivesBExp, List.any_eq_true]
    exact ⟨⟨1, .bEq 2 2⟩, by simp [gImp], by simp [derivesAExp_gImp]⟩

/-- Every `IMP` statement belongs to `L(gImp)`. -/
theorem mem_gImp (s : Stmt) : gImp.mem s := by
  change derivesStmt gImp 0 s = true
  induction s with
  | assign _ _ =>
    rw [derivesStmt, List.any_eq_true]
    exact ⟨⟨0, .sAssignAnyVar 2⟩, by simp [gImp], by simp [derivesAExp_gImp]⟩
  | seq _ _ ih₁ ih₂ =>
    rw [derivesStmt, List.any_eq_true]
    exact ⟨⟨0, .sSeq 0 0⟩, by simp [gImp], by simp [ih₁, ih₂]⟩
  | ifThen _ _ ih =>
    rw [derivesStmt, List.any_eq_true]
    exact ⟨⟨0, .sIfThen 1 0⟩, by simp [gImp], by simp [derivesBExp_gImp, ih]⟩
  | whileDo _ _ ih =>
    rw [derivesStmt, List.any_eq_true]
    exact ⟨⟨0, .sWhileDo 1 0⟩, by simp [gImp], by simp [derivesBExp_gImp, ih]⟩

/-- The loop-free constant grammar `C` (`S ::= x₀ := E`, `E ::= 0 | 1 | E + E`,
`6variants.tex:278`). -/
@[expose]
def gConst : RTG where
  start := 0
  rules := [⟨0, .sAssign 0 1⟩, ⟨1, .aZero⟩, ⟨1, .aOne⟩, ⟨1, .aAdd 1 1⟩]

/-- `gConst` is loop-free. -/
theorem isLoopFree_gConst : gConst.IsLoopFree := by
  intro r hr nB nS
  simp only [gConst, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> simp

/-- Every constant assignment `x₀ := ofNat n` belongs to `L(gConst)`. -/
theorem mem_gConst_ofNat (n : ℕ) : gConst.mem (.assign 0 (AExp.ofNat n)) := by
  suffices derivesAExp gConst 1 (AExp.ofNat n) = true by
    change derivesStmt gConst 0 (.assign 0 (AExp.ofNat n)) = true
    rw [derivesStmt, List.any_eq_true]
    exact ⟨⟨0, .sAssign 0 1⟩, by simp [gConst], by simp [this]⟩
  induction n with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      change derivesAExp gConst 1 (.add (AExp.ofNat (m + 1)) .one) = true
      have h1 : derivesAExp gConst 1 .one = true := by decide
      rw [derivesAExp, List.any_eq_true]
      exact ⟨⟨1, .aAdd 1 1⟩, by simp [gConst], by simp [ih, h1]⟩

/-- Every term in `L(gConst)` evaluates `x₀` to a fixed nonnegative integer constant independent
of the input state. -/
theorem exists_const_of_mem_gConst {s : Stmt} (hs : gConst.mem s) :
    ∃ c : ℕ, ∀ σ : State, EvalStmt s σ (σ.set 0 (c : ℤ)) := by
  have ha : ∀ e : AExp, derivesAExp gConst 1 e = true → ∃ c : ℕ, ∀ σ, evalAExp σ e = c := by
    intro e he
    induction e with
    | zero => exact ⟨0, fun _ ↦ rfl⟩
    | one => exact ⟨1, fun _ ↦ rfl⟩
    | var _ => simp [derivesAExp, gConst] at he
    | add e₁ e₂ ih₁ ih₂ =>
      simp only [derivesAExp, gConst, List.any_cons, List.any_nil, Bool.or_false, Bool.false_or,
        decide_true, Bool.true_and, Bool.and_eq_true] at he
      obtain ⟨c₁, hc₁⟩ := ih₁ he.1
      obtain ⟨c₂, hc₂⟩ := ih₂ he.2
      exact ⟨c₁ + c₂, fun σ ↦ by simp [hc₁ σ, hc₂ σ]⟩
    | sub _ _ => simp [derivesAExp, gConst] at he
    | mul _ _ => simp [derivesAExp, gConst] at he
    | div _ _ => simp [derivesAExp, gConst] at he
  cases s with
  | assign v e =>
    simp only [RTG.mem, derivesStmt, gConst, List.any_cons, List.any_nil, Bool.or_false,
      Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases hs with ⟨⟨-, rfl⟩, he⟩
    obtain ⟨c, hc⟩ := ha e he
    exact ⟨c, fun σ ↦ by rw [← hc σ]; exact EvalStmt.assign 0 e σ⟩
  | seq _ _ => simp [RTG.mem, derivesStmt, gConst] at hs
  | ifThen _ _ => simp [RTG.mem, derivesStmt, gConst] at hs
  | whileDo _ _ => simp [RTG.mem, derivesStmt, gConst] at hs

/-- The grammar of Example `ex:suboptimal` (`6variants.tex:176-180`):
`S ::= x₀ := E | if E == x₁ then S | S ; S`, `E ::= 0 | 1 | E + E`. -/
@[expose]
def gSuboptimal : RTG where
  start := 0
  rules :=
    [ ⟨0, .sAssign 0 2⟩, ⟨0, .sIfThen 1 0⟩, ⟨0, .sSeq 0 0⟩,
      ⟨1, .bEq 2 3⟩, ⟨3, .aVar 1⟩,
      ⟨2, .aZero⟩, ⟨2, .aOne⟩, ⟨2, .aAdd 2 2⟩ ]

/-- `gSuboptimal` is loop-free. -/
theorem isLoopFree_gSuboptimal : gSuboptimal.IsLoopFree := by
  intro r hr nB nS
  simp only [gSuboptimal, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- `gSuboptimal` derives every natural numeral `AExp.ofNat n` from nonterminal `2`. -/
theorem derivesAExp_gSuboptimal_ofNat (n : ℕ) :
    derivesAExp gSuboptimal 2 (AExp.ofNat n) = true := by
  have h0 : derivesAExp gSuboptimal 2 .zero = true := by
    rw [derivesAExp, List.any_eq_true]
    exact ⟨⟨2, .aZero⟩, by simp [gSuboptimal], by simp⟩
  have h1 : derivesAExp gSuboptimal 2 .one = true := by
    rw [derivesAExp, List.any_eq_true]
    exact ⟨⟨2, .aOne⟩, by simp [gSuboptimal], by simp⟩
  induction n with
  | zero => exact h0
  | succ k ih =>
    cases k with
    | zero => exact h1
    | succ m =>
      change derivesAExp gSuboptimal 2 (.add (AExp.ofNat (m + 1)) .one) = true
      rw [derivesAExp, List.any_eq_true]
      exact ⟨⟨2, .aAdd 2 2⟩, by simp [gSuboptimal], by simp [ih, h1]⟩

/-- Closure of `gSuboptimal` under `x₀ := e` for `e` derived from nonterminal `2`. -/
theorem mem_gSuboptimal_assign0 {e : AExp} (he : derivesAExp gSuboptimal 2 e = true) :
    gSuboptimal.mem (.assign 0 e) := by
  change derivesStmt gSuboptimal 0 (.assign 0 e) = true
  rw [derivesStmt, List.any_eq_true]
  exact ⟨⟨0, .sAssign 0 2⟩, by simp [gSuboptimal], by simp [he]⟩

/-- Closure of `gSuboptimal` under sequential composition. -/
theorem mem_gSuboptimal_seq {s₁ s₂ : Stmt} (h₁ : gSuboptimal.mem s₁) (h₂ : gSuboptimal.mem s₂) :
    gSuboptimal.mem (.seq s₁ s₂) := by
  change derivesStmt gSuboptimal 0 (.seq s₁ s₂) = true
  rw [derivesStmt, List.any_eq_true]
  exact ⟨⟨0, .sSeq 0 0⟩, by simp [gSuboptimal],
    by simp only [decide_true, Bool.true_and, Bool.and_eq_true]; exact ⟨h₁, h₂⟩⟩

/-- Closure of `gSuboptimal` under `if e = x₁ then s`. -/
theorem mem_gSuboptimal_ifEqVar1 {e : AExp} {s : Stmt}
    (he : derivesAExp gSuboptimal 2 e = true) (hs : gSuboptimal.mem s) :
    gSuboptimal.mem (.ifThen (.eq e (.var 1)) s) := by
  change derivesStmt gSuboptimal 0 (.ifThen (.eq e (.var 1)) s) = true
  have hvar1 : derivesAExp gSuboptimal 3 (.var 1) = true := by
    rw [derivesAExp, List.any_eq_true]
    exact ⟨⟨3, .aVar 1⟩, by simp [gSuboptimal], by simp⟩
  have hbeq : derivesBExp gSuboptimal 1 (.eq e (.var 1)) = true := by
    rw [derivesBExp, List.any_eq_true]
    exact ⟨⟨1, .bEq 2 3⟩, by simp [gSuboptimal], by simp [he, hvar1]⟩
  rw [derivesStmt, List.any_eq_true]
  exact ⟨⟨0, .sIfThen 1 0⟩, by simp [gSuboptimal],
    by simp only [decide_true, Bool.true_and, hbeq]; exact hs⟩

/-- Structural inversion for `AExp`s derived from nonterminal `2` in `gSuboptimal`. -/
theorem derivesAExp_gSuboptimal_cases {e : AExp} (he : derivesAExp gSuboptimal 2 e = true) :
    e = .zero ∨ e = .one ∨
      ∃ e₁ e₂, e = .add e₁ e₂ ∧
        derivesAExp gSuboptimal 2 e₁ = true ∧ derivesAExp gSuboptimal 2 e₂ = true := by
  cases e with
  | zero => exact Or.inl rfl
  | one => exact Or.inr (Or.inl rfl)
  | add e₁ e₂ =>
    simp only [derivesAExp, gSuboptimal, List.any_cons, List.any_nil, Bool.or_false, Bool.false_or,
      decide_true, Bool.true_and, Bool.and_eq_true] at he
    exact Or.inr (Or.inr ⟨e₁, e₂, rfl, he.1, he.2⟩)
  | var _ | sub _ _ | mul _ _ | div _ _ => simp [derivesAExp, gSuboptimal] at he

/-- Structural inversion for statements in `L(gSuboptimal)`. -/
theorem mem_gSuboptimal_cases {s : Stmt} (hs : gSuboptimal.mem s) :
    (∃ e, s = .assign 0 e ∧ derivesAExp gSuboptimal 2 e = true) ∨
    (∃ s₁ s₂, s = .seq s₁ s₂ ∧ gSuboptimal.mem s₁ ∧ gSuboptimal.mem s₂) ∨
    (∃ b s', s = .ifThen b s' ∧ gSuboptimal.mem s') := by
  cases s with
  | assign v e =>
    simp only [RTG.mem, derivesStmt, gSuboptimal, List.any_cons, List.any_nil, Bool.or_false,
      Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases hs with ⟨⟨-, rfl⟩, he⟩
    exact Or.inl ⟨e, rfl, he⟩
  | seq s₁ s₂ =>
    simp only [RTG.mem, derivesStmt, gSuboptimal, List.any_cons, List.any_nil, Bool.or_false,
      Bool.false_or, decide_true, Bool.true_and, Bool.and_eq_true] at hs
    exact Or.inr (Or.inl ⟨s₁, s₂, rfl, hs.1, hs.2⟩)
  | ifThen b s' =>
    simp only [RTG.mem, derivesStmt, gSuboptimal, List.any_cons, List.any_nil, Bool.or_false,
      Bool.false_or, decide_true, Bool.true_and, Bool.and_eq_true] at hs
    exact Or.inr (Or.inr ⟨b, s', rfl, hs.2⟩)
  | whileDo _ _ => simp [RTG.mem, derivesStmt, gSuboptimal] at hs

/-! ### Primitive recursiveness of uniform RTG membership -/

private def rtgMaxNT (G : RTG) : ℕ :=
  G.rules.foldl (fun m r ↦ max m (r.lhs + 1)) (G.start + 1)

private theorem lhs_lt_rtgMaxNT {G : RTG} {r : RTGRule} (hr : r ∈ G.rules) :
    r.lhs < rtgMaxNT G := by
  suffices ∀ (l : List RTGRule) (init : ℕ),
      (∀ x ∈ l, x.lhs < l.foldl (fun m r ↦ max m (r.lhs + 1)) init) ∧
      init ≤ l.foldl (fun m r ↦ max m (r.lhs + 1)) init from
    (this G.rules (G.start + 1)).1 r hr
  intro l
  induction l with
  | nil => intro init; exact ⟨fun _ h ↦ absurd h (List.not_mem_nil), le_rfl⟩
  | cons a as ih =>
    intro init
    have ⟨h1, h2⟩ := ih (max init (a.lhs + 1))
    refine ⟨fun x hx ↦ ?_, le_trans (le_max_left _ _) h2⟩
    rcases List.mem_cons.1 hx with rfl | hmem
    · have : x.lhs + 1 ≤ max init (x.lhs + 1) := le_max_right _ _
      simp only [List.foldl_cons]
      omega
    · exact h1 x hmem

private theorem start_lt_rtgMaxNT (G : RTG) : G.start < rtgMaxNT G := by
  suffices ∀ (l : List RTGRule) (init : ℕ), init ≤ l.foldl (fun m r ↦ max m (r.lhs + 1)) init by
    have := this G.rules (G.start + 1); unfold rtgMaxNT; omega
  intro l
  induction l with
  | nil => intro _; exact le_rfl
  | cons a as ih => intro init; exact le_trans (le_max_left _ _) (ih _)

private theorem derivesAExp_eq_false_of_ge {G : RTG} {nt : ℕ} (h : rtgMaxNT G ≤ nt) (e : AExp) :
    derivesAExp G nt e = false := by
  have hne : ∀ r ∈ G.rules, r.lhs ≠ nt := fun r hr heq ↦ by
    have := lhs_lt_rtgMaxNT hr; omega
  cases e with
  | zero | one | var _ =>
    simp only [derivesAExp, List.any_eq_false]
    intro r hr; simp [hne r hr]
  | add _ _ | sub _ _ | mul _ _ | div _ _ =>
    simp only [derivesAExp, List.any_eq_false]
    intro r hr; cases r.rhs <;> simp [hne r hr]

private theorem derivesBExp_eq_false_of_ge {G : RTG} {nt : ℕ} (h : rtgMaxNT G ≤ nt) (b : BExp) :
    derivesBExp G nt b = false := by
  have hne : ∀ r ∈ G.rules, r.lhs ≠ nt := fun r hr heq ↦ by
    have := lhs_lt_rtgMaxNT hr; omega
  cases b with
  | tt | ff =>
    simp only [derivesBExp, List.any_eq_false]
    intro r hr; simp [hne r hr]
  | not _ | and _ _ | lt _ _ | eq _ _ =>
    simp only [derivesBExp, List.any_eq_false]
    intro r hr; cases r.rhs <;> simp [hne r hr]

private theorem derivesStmt_eq_false_of_ge {G : RTG} {nt : ℕ} (h : rtgMaxNT G ≤ nt) (s : Stmt) :
    derivesStmt G nt s = false := by
  have hne : ∀ r ∈ G.rules, r.lhs ≠ nt := fun r hr heq ↦ by
    have := lhs_lt_rtgMaxNT hr; omega
  cases s with
  | assign _ _ | seq _ _ | ifThen _ _ | whileDo _ _ =>
    simp only [derivesStmt, List.any_eq_false]
    intro r hr; cases r.rhs <;> simp [hne r hr]

private theorem primrec_rtg_start : Primrec RTG.start :=
  (Primrec.fst.comp (Primrec.unpair.comp Primrec.encode)).of_eq fun G ↦ by
    change (Nat.pair G.start (encode G.rules)).unpair.1 = G.start
    simp

private theorem primrec_rtg_rules : Primrec RTG.rules := by
  have h : Primrec (fun G : RTG ↦ encode G.rules) :=
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.encode)).of_eq fun G ↦ by
      change (Nat.pair G.start (encode G.rules)).unpair.2 = encode G.rules
      simp
  exact Primrec.encode_iff.1 h

private theorem primrec_rtgRule_lhs : Primrec RTGRule.lhs :=
  (Primrec.fst.comp (Primrec.unpair.comp Primrec.encode)).of_eq fun r ↦ by
    change (Nat.pair r.lhs (encode r.rhs)).unpair.1 = r.lhs
    simp

private theorem primrec_rtgRule_rhs : Primrec RTGRule.rhs :=
  Primrec.encode_iff.1 <|
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.encode)).of_eq fun r ↦ by
      change (Nat.pair r.lhs (encode r.rhs)).unpair.2 = encode r.rhs
      simp

private theorem primrec_nat_max : Primrec₂ (max : ℕ → ℕ → ℕ) :=
  (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).of_eq
    fun ⟨a, b⟩ ↦ by by_cases h : a ≤ b <;> simp [h]; omega

private theorem list_any_congr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.any_cons, h a (List.mem_cons_self),
      ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)]

private theorem primrec_rtgMaxNT : Primrec rtgMaxNT :=
  Primrec.list_foldl primrec_rtg_rules (Primrec.succ.comp primrec_rtg_start)
    ((primrec_nat_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.succ.comp (primrec_rtgRule_lhs.comp (Primrec.snd.comp Primrec.snd)))).to₂)

private theorem primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α → β → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec (fun a ↦ (l a).any (p a)) := by
  have heq : (fun a ↦ (l a).any (p a)) = fun a ↦ (l a).foldl (fun acc b ↦ acc || p a b) false := by
    funext a
    suffices ∀ (xs : List β) (init : Bool),
        xs.foldl (fun acc b ↦ acc || p a b) init = (init || xs.any (p a)) by
      simpa using (this (l a) false).symm
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp [ih, Bool.or_assoc]
  rw [heq]
  exact Primrec.list_foldl hl (Primrec.const false)
    ((Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂)

private theorem primrec_list_all_rtg {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α → β → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec (fun a ↦ (l a).all (p a)) := by
  have heq : (fun a ↦ (l a).all (p a)) = fun a ↦ (l a).foldl (fun acc b ↦ acc && p a b) true := by
    funext a
    suffices ∀ (xs : List β) (init : Bool),
        xs.foldl (fun acc b ↦ acc && p a b) init = (init && xs.all (p a)) by
      simpa using (this (l a) true).symm
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp [ih, Bool.and_assoc]
  rw [heq]
  exact Primrec.list_foldl hl (Primrec.const true)
    ((Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂)

/-- Boolean decision procedure for `RTG.IsLoopFree`. -/
@[expose]
def RTG.isLoopFreeBool (G : RTG) : Bool :=
  G.rules.all fun r ↦
    match r.rhs with
    | .sWhileDo _ _ => false
    | _ => true

/-- `G.isLoopFreeBool = true` iff `G.IsLoopFree`. -/
theorem RTG.isLoopFreeBool_eq_true_iff (G : RTG) :
    G.isLoopFreeBool = true ↔ G.IsLoopFree := by
  simp only [RTG.isLoopFreeBool, RTG.IsLoopFree, List.all_eq_true]
  constructor
  · intro h r hr nB nS heq
    have := h r hr
    rw [heq] at this
    exact Bool.false_ne_true this
  · intro h r hr
    cases heq : r.rhs with
    | sWhileDo nB nS => exact False.elim (h r hr nB nS heq)
    | _ => rfl

/-- `RTG.isLoopFreeBool` is primitive recursive. -/
theorem primrec_rtg_isLoopFreeBool : Primrec RTG.isLoopFreeBool := by
  have hrhs : Primrec (fun p : RTG × RTGRule ↦ encodeRTGRhs p.2.rhs) :=
    Primrec.encode.comp (primrec_rtgRule_rhs.comp Primrec.snd)
  have hp : Primrec₂ (fun (_ : RTG) (r : RTGRule) ↦
      match r.rhs with
      | .sWhileDo _ _ => false
      | _ => true) := by
    have h1 := (Primrec.nat_le.comp (Primrec.const 5) hrhs).decide
    have h2 := (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_sub.comp hrhs (Primrec.const 5))
      (Primrec.const 14)) (Primrec.const 13)).decide
    refine (Primrec.not.comp (Primrec.and.comp h1 h2)).of_eq fun ⟨_, ⟨_, rhs⟩⟩ ↦ ?_
    cases rhs <;> simp [encodeRTGRhs]
  exact primrec_list_all_rtg primrec_rtg_rules hp

private abbrev RTGStepArg := ((RTG × List (List Bool)) × ℕ) × RTGRule

private theorem primrec_rtgStep_G : Primrec (fun u : RTGStepArg ↦ u.1.1.1) :=
  Primrec.fst.comp (Primrec.fst.comp Primrec.fst)

private theorem primrec_rtgStep_prev : Primrec (fun u : RTGStepArg ↦ u.1.1.2) :=
  Primrec.snd.comp (Primrec.fst.comp Primrec.fst)

private theorem primrec_rtgStep_nt : Primrec (fun u : RTGStepArg ↦ u.1.2) :=
  Primrec.snd.comp Primrec.fst

private theorem primrec_rtgStep_lhs : Primrec (fun u : RTGStepArg ↦ u.2.lhs) :=
  primrec_rtgRule_lhs.comp Primrec.snd

private theorem primrec_rtgStep_rc : Primrec (fun u : RTGStepArg ↦ encodeRTGRhs u.2.rhs) :=
  Primrec.encode.comp (primrec_rtgRule_rhs.comp Primrec.snd)

private theorem primrec_rtgStep_rcTag :
    Primrec (fun u : RTGStepArg ↦ (encodeRTGRhs u.2.rhs - 5) % 14) :=
  Primrec.nat_mod.comp (Primrec.nat_sub.comp primrec_rtgStep_rc (Primrec.const 5))
    (Primrec.const 14)

private theorem primrec_rtgStep_rcQ :
    Primrec (fun u : RTGStepArg ↦ (encodeRTGRhs u.2.rhs - 5) / 14) :=
  Primrec.nat_div.comp (Primrec.nat_sub.comp primrec_rtgStep_rc (Primrec.const 5))
    (Primrec.const 14)

private theorem primrec_rtgStep_binLookup {t1 t2 : RTGStepArg → List Bool} {p : RTGStepArg → Bool}
    (hp : Primrec p) (ht1 : Primrec t1) (ht2 : Primrec t2) :
    Primrec (fun u : RTGStepArg ↦
      p u && ((t1 u)[((encodeRTGRhs u.2.rhs - 5) / 14).unpair.1]?).getD false &&
        ((t2 u)[((encodeRTGRhs u.2.rhs - 5) / 14).unpair.2]?).getD false) :=
  Primrec.and.comp
    (Primrec.and.comp hp
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp ht1
          (Primrec.fst.comp (Primrec.unpair.comp primrec_rtgStep_rcQ)))
        (Primrec.const false)))
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp ht2
        (Primrec.snd.comp (Primrec.unpair.comp primrec_rtgStep_rcQ)))
      (Primrec.const false))

private theorem primrec_rtg_table_of_step
    (f : RTG → ℕ → ℕ → Bool)
    (hge : ∀ {G nt k}, rtgMaxNT G ≤ nt → f G nt k = false)
    (stepRule : (RTG × List (List Bool)) × ℕ → RTGRule → Bool)
    (hstepRule : Primrec₂ stepRule)
    (heq : ∀ (G : RTG) (n nt : ℕ),
      let prev := (List.range n).map fun k ↦ (List.range (rtgMaxNT G)).map fun nt' ↦ f G nt' k
      (∀ k, k < n → ∀ j, ((prev[k]?).getD [])[j]?.getD false = f G j k) →
      prev.length = n →
      G.rules.any (stepRule ((G, prev), nt)) = f G nt n) :
    Primrec₂ (fun (G : RTG) (n : ℕ) ↦ (List.range (rtgMaxNT G)).map fun nt ↦ f G nt n) := by
  let g : RTG → List (List Bool) → Option (List Bool) := fun G prev ↦
    some ((List.range (rtgMaxNT G)).map fun nt ↦ G.rules.any (stepRule ((G, prev), nt)))
  have hg : Primrec₂ g :=
    Primrec.option_some.comp <|
      Primrec.list_map (Primrec.list_range.comp (primrec_rtgMaxNT.comp Primrec.fst))
        (primrec_list_any (primrec_rtg_rules.comp (Primrec.fst.comp Primrec.fst)) hstepRule)
  refine Primrec.nat_strong_rec _ hg fun G n ↦ ?_
  simp only [g, Option.some.injEq]
  apply List.map_congr_left
  intro nt _
  refine heq G n nt (fun k hk j ↦ ?_) (by simp)
  rw [List.getElem?_map, List.getElem?_range hk]
  simp only [Option.map_some, Option.getD_some]
  by_cases hj : j < rtgMaxNT G
  · rw [List.getElem?_map, List.getElem?_range hj]; rfl
  · rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega)]
    exact (hge (not_lt.1 hj)).symm

private theorem primrec_derivesAExp_table :
    Primrec₂ (fun (G : RTG) (n : ℕ) ↦
      (List.range (rtgMaxNT G)).map fun nt ↦ derivesAExp G nt (decodeAExp n)) := by
  let stepRule : (RTG × List (List Bool)) × ℕ → RTGRule → Bool := fun p r ↦
    let prev := p.1.2
    let n := prev.length
    let nt := p.2
    let rc := encodeRTGRhs r.rhs
    if n = 0 then decide (r.lhs = nt ∧ rc = 0)
    else if n = 1 then decide (r.lhs = nt ∧ rc = 1)
    else
      let m := n - 2
      let q := m / 5
      let tag := m % 5
      if tag = 0 then decide (r.lhs = nt ∧ (rc = 14 * q + 5 ∨ rc = 2))
      else
        let t1 := (prev[q.unpair.1]?).getD []
        let t2 := (prev[q.unpair.2]?).getD []
        let rcTag := (rc - 5) % 14
        let rcQ := (rc - 5) / 14
        decide (r.lhs = nt ∧ 5 ≤ rc ∧ rcTag = tag) &&
          (t1[rcQ.unpair.1]?).getD false && (t2[rcQ.unpair.2]?).getD false
  have hstepRule : Primrec₂ stepRule := by
    have hprev := primrec_rtgStep_prev
    have hn := Primrec.list_length.comp hprev
    have hnt := primrec_rtgStep_nt
    have hlhs := primrec_rtgStep_lhs
    have hrc := primrec_rtgStep_rc
    have hm := Primrec.nat_sub.comp hn (Primrec.const 2)
    have hq := Primrec.nat_div.comp hm (Primrec.const 5)
    have htag := Primrec.nat_mod.comp hm (Primrec.const 5)
    have ht1 : Primrec (fun u : RTGStepArg ↦
        (u.1.1.2[((u.1.1.2.length - 2) / 5).unpair.1]?).getD []) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp hprev (Primrec.fst.comp (Primrec.unpair.comp hq)))
        (Primrec.const ([] : List Bool))
    have ht2 : Primrec (fun u : RTGStepArg ↦
        (u.1.1.2[((u.1.1.2.length - 2) / 5).unpair.2]?).getD []) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp hprev (Primrec.snd.comp (Primrec.unpair.comp hq)))
        (Primrec.const ([] : List Bool))
    have hrcTag := primrec_rtgStep_rcTag
    have h0 := (Primrec.eq.comp hlhs hnt |>.and (Primrec.eq.comp hrc (Primrec.const 0))).decide
    have h1 := (Primrec.eq.comp hlhs hnt |>.and (Primrec.eq.comp hrc (Primrec.const 1))).decide
    have hvar := (Primrec.eq.comp hlhs hnt |>.and
      ((Primrec.eq.comp hrc
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 14) hq) (Primrec.const 5))).or
        (Primrec.eq.comp hrc (Primrec.const 2)))).decide
    have hbin := primrec_rtgStep_binLookup
      ((Primrec.eq.comp hlhs hnt |>.and
        ((Primrec.nat_le.comp (Primrec.const 5) hrc).and (Primrec.eq.comp hrcTag htag))).decide)
      ht1 ht2
    exact Primrec.ite (Primrec.eq.comp hn (Primrec.const 0)) h0
      (Primrec.ite (Primrec.eq.comp hn (Primrec.const 1)) h1
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hvar hbin))
  refine primrec_rtg_table_of_step (fun G nt k ↦ derivesAExp G nt (decodeAExp k))
    (fun h ↦ derivesAExp_eq_false_of_ge h _) stepRule hstepRule fun G n nt hlookup hlen ↦ ?_
  match n with
  | 0 =>
    simp only [decodeAExp_zero, derivesAExp, stepRule, hlen, ↓reduceIte]
    apply list_any_congr
    intro r _
    cases r.rhs <;> simp [encodeRTGRhs]
  | 1 =>
    simp only [decodeAExp_one, derivesAExp, stepRule, hlen, one_ne_zero, ↓reduceIte]
    apply list_any_congr
    intro r _
    cases r.rhs <;> simp [encodeRTGRhs]
  | m + 2 =>
    have h0 : m + 2 ≠ 0 := by omega
    have h1 : m + 2 ≠ 1 := by omega
    let q := m / 5
    have hq : q < m + 2 := by omega
    have hq1 : q.unpair.1 < m + 2 := lt_of_le_of_lt q.unpair_left_le hq
    have hq2 : q.unpair.2 < m + 2 := lt_of_le_of_lt q.unpair_right_le hq
    simp only [decodeAExp_add_two, stepRule, hlen, h0, h1, ↓reduceIte, Nat.add_sub_cancel]
    have hcases : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
    rcases hcases with hr | hr | hr | hr | hr
    · simp only [hr, ↓reduceIte, derivesAExp]
      apply list_any_congr; rintro ⟨lhs, rhs⟩ _
      cases rhs <;> simp [encodeRTGRhs] <;> omega
    · simp only [hr, one_ne_zero, ↓reduceIte, derivesAExp]
      apply list_any_congr; rintro ⟨lhs, rhs⟩ _
      cases rhs with
      | aAdd n₁ n₂ =>
        have hqeq : (14 * Nat.pair n₁ n₂ + 6 - 5) / 14 = Nat.pair n₁ n₂ := by omega
        have hreq : (14 * Nat.pair n₁ n₂ + 6 - 5) % 14 = 1 := by omega
        have h5 : 5 ≤ 14 * Nat.pair n₁ n₂ + 6 := by omega
        simp only [encodeRTGRhs, hqeq, hreq, h5, and_true, Nat.unpair_pair,
          hlookup q.unpair.1 hq1, hlookup q.unpair.2 hq2, q]
      | _ => simp [encodeRTGRhs]
    · simp only [hr, OfNat.ofNat_ne_zero, ↓reduceIte, derivesAExp]
      apply list_any_congr; rintro ⟨lhs, rhs⟩ _
      cases rhs with
      | aSub n₁ n₂ =>
        have hqeq : (14 * Nat.pair n₁ n₂ + 7 - 5) / 14 = Nat.pair n₁ n₂ := by omega
        have hreq : (14 * Nat.pair n₁ n₂ + 7 - 5) % 14 = 2 := by omega
        have h5 : 5 ≤ 14 * Nat.pair n₁ n₂ + 7 := by omega
        simp only [encodeRTGRhs, hqeq, hreq, h5, and_true, Nat.unpair_pair,
          hlookup q.unpair.1 hq1, hlookup q.unpair.2 hq2, q]
      | _ => simp [encodeRTGRhs]
    · simp only [hr, OfNat.ofNat_ne_zero, ↓reduceIte, derivesAExp]
      apply list_any_congr; rintro ⟨lhs, rhs⟩ _
      cases rhs with
      | aMul n₁ n₂ =>
        have hqeq : (14 * Nat.pair n₁ n₂ + 8 - 5) / 14 = Nat.pair n₁ n₂ := by omega
        have hreq : (14 * Nat.pair n₁ n₂ + 8 - 5) % 14 = 3 := by omega
        have h5 : 5 ≤ 14 * Nat.pair n₁ n₂ + 8 := by omega
        simp only [encodeRTGRhs, hqeq, hreq, h5, and_true, Nat.unpair_pair,
          hlookup q.unpair.1 hq1, hlookup q.unpair.2 hq2, q]
      | _ => simp [encodeRTGRhs]
    · simp only [hr, OfNat.ofNat_ne_zero, ↓reduceIte, derivesAExp]
      apply list_any_congr; rintro ⟨lhs, rhs⟩ _
      cases rhs with
      | aDiv n₁ n₂ =>
        have hqeq : (14 * Nat.pair n₁ n₂ + 9 - 5) / 14 = Nat.pair n₁ n₂ := by omega
        have hreq : (14 * Nat.pair n₁ n₂ + 9 - 5) % 14 = 4 := by omega
        have h5 : 5 ≤ 14 * Nat.pair n₁ n₂ + 9 := by omega
        simp only [encodeRTGRhs, hqeq, hreq, h5, and_true, Nat.unpair_pair,
          hlookup q.unpair.1 hq1, hlookup q.unpair.2 hq2, q]
      | _ => simp [encodeRTGRhs]

private theorem primrec_derivesAExp :
    Primrec (fun p : (RTG × ℕ) × AExp ↦ derivesAExp p.1.1 p.1.2 p.2) := by
  have hfst : Primrec (fun p : (RTG × ℕ) × AExp ↦ p.1) := Primrec.fst
  have hsnd : Primrec (fun p : (RTG × ℕ) × AExp ↦ p.2) := Primrec.snd
  have h := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp
      (primrec_derivesAExp_table.comp (Primrec.fst.comp hfst) (Primrec.encode.comp hsnd))
      (Primrec.snd.comp hfst))
    (Primrec.const false)
  refine h.of_eq fun ⟨⟨G, nt⟩, e⟩ ↦ ?_
  change (((List.range (rtgMaxNT G)).map fun nt' ↦
      derivesAExp G nt' (decodeAExp (encodeAExp e)))[nt]?).getD false = derivesAExp G nt e
  rw [decodeAExp_encodeAExp]
  by_cases hlt : nt < rtgMaxNT G
  · rw [List.getElem?_map, List.getElem?_range hlt]; rfl
  · rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega)]
    exact (derivesAExp_eq_false_of_ge (not_lt.1 hlt) e).symm

private theorem primrec_derivesBExp_table :
    Primrec₂ (fun (G : RTG) (n : ℕ) ↦
      (List.range (rtgMaxNT G)).map fun nt ↦ derivesBExp G nt (decodeBExp n)) := by
  let stepRule : (RTG × List (List Bool)) × ℕ → RTGRule → Bool := fun p r ↦
    let G := p.1.1
    let prev := p.1.2
    let n := prev.length
    let nt := p.2
    let rc := encodeRTGRhs r.rhs
    if n = 0 then decide (r.lhs = nt ∧ rc = 3)
    else if n = 1 then decide (r.lhs = nt ∧ rc = 4)
    else
      let m := n - 2
      let q := m / 4
      let tag := m % 4
      let rcTag := (rc - 5) % 14
      let rcQ := (rc - 5) / 14
      if tag = 0 then
        let tq := (prev[q]?).getD []
        decide (r.lhs = nt ∧ 5 ≤ rc ∧ rcTag = 5) && (tq[rcQ]?).getD false
      else if tag = 1 then
        let t1 := (prev[q.unpair.1]?).getD []
        let t2 := (prev[q.unpair.2]?).getD []
        decide (r.lhs = nt ∧ 5 ≤ rc ∧ rcTag = 6) &&
          (t1[rcQ.unpair.1]?).getD false && (t2[rcQ.unpair.2]?).getD false
      else
        decide (r.lhs = nt ∧ 5 ≤ rc ∧ rcTag = tag + 5) &&
          derivesAExp G rcQ.unpair.1 (decodeAExp q.unpair.1) &&
          derivesAExp G rcQ.unpair.2 (decodeAExp q.unpair.2)
  have hstepRule : Primrec₂ stepRule := by
    have hG := primrec_rtgStep_G
    have hprev := primrec_rtgStep_prev
    have hn := Primrec.list_length.comp hprev
    have hnt := primrec_rtgStep_nt
    have hlhs := primrec_rtgStep_lhs
    have hrc := primrec_rtgStep_rc
    have hm := Primrec.nat_sub.comp hn (Primrec.const 2)
    have hq := Primrec.nat_div.comp hm (Primrec.const 4)
    have htag := Primrec.nat_mod.comp hm (Primrec.const 4)
    have hrcTag := primrec_rtgStep_rcTag
    have hrcQ := primrec_rtgStep_rcQ
    have htq := Primrec.option_getD.comp (Primrec.list_getElem?.comp hprev hq)
      (Primrec.const ([] : List Bool))
    have ht1 := Primrec.option_getD.comp
      (Primrec.list_getElem?.comp hprev (Primrec.fst.comp (Primrec.unpair.comp hq)))
      (Primrec.const ([] : List Bool))
    have ht2 := Primrec.option_getD.comp
      (Primrec.list_getElem?.comp hprev (Primrec.snd.comp (Primrec.unpair.comp hq)))
      (Primrec.const ([] : List Bool))
    have h0 := (Primrec.eq.comp hlhs hnt |>.and (Primrec.eq.comp hrc (Primrec.const 3))).decide
    have h1 := (Primrec.eq.comp hlhs hnt |>.and (Primrec.eq.comp hrc (Primrec.const 4))).decide
    have hnot := Primrec.and.comp
      ((Primrec.eq.comp hlhs hnt |>.and
        ((Primrec.nat_le.comp (Primrec.const 5) hrc).and
          (Primrec.eq.comp hrcTag (Primrec.const 5)))).decide)
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp htq hrcQ) (Primrec.const false))
    have hand := primrec_rtgStep_binLookup
      ((Primrec.eq.comp hlhs hnt |>.and
        ((Primrec.nat_le.comp (Primrec.const 5) hrc).and
          (Primrec.eq.comp hrcTag (Primrec.const 6)))).decide)
      ht1 ht2
    have hcmp := Primrec.and.comp
      (Primrec.and.comp
        ((Primrec.eq.comp hlhs hnt |>.and
          ((Primrec.nat_le.comp (Primrec.const 5) hrc).and
            (Primrec.eq.comp hrcTag (Primrec.nat_add.comp htag (Primrec.const 5))))).decide)
        (primrec_derivesAExp.comp
          ((hG.pair (Primrec.fst.comp (Primrec.unpair.comp hrcQ))).pair
            ((Primrec.ofNat (α := AExp)).comp (Primrec.fst.comp (Primrec.unpair.comp hq))))))
      (primrec_derivesAExp.comp
        ((hG.pair (Primrec.snd.comp (Primrec.unpair.comp hrcQ))).pair
          ((Primrec.ofNat (α := AExp)).comp (Primrec.snd.comp (Primrec.unpair.comp hq)))))
    exact Primrec.ite (Primrec.eq.comp hn (Primrec.const 0)) h0
      (Primrec.ite (Primrec.eq.comp hn (Primrec.const 1)) h1
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hnot
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hand hcmp)))
  refine primrec_rtg_table_of_step (fun G nt k ↦ derivesBExp G nt (decodeBExp k))
    (fun h ↦ derivesBExp_eq_false_of_ge h _) stepRule hstepRule fun G n nt hlookup hlen ↦ ?_
  match n with
  | 0 =>
    simp only [decodeBExp_zero, derivesBExp, stepRule, hlen, ↓reduceIte]
    apply list_any_congr; intro r _; cases r.rhs <;> simp [encodeRTGRhs]
  | 1 =>
    simp only [decodeBExp_one, derivesBExp, stepRule, hlen, one_ne_zero, ↓reduceIte]
    apply list_any_congr; intro r _; cases r.rhs <;> simp [encodeRTGRhs]
  | m + 2 =>
    have h0 : m + 2 ≠ 0 := by omega
    have h1 : m + 2 ≠ 1 := by omega
    let q := m / 4
    have hq : q < m + 2 := by omega
    have hq1 : q.unpair.1 < m + 2 := lt_of_le_of_lt q.unpair_left_le hq
    have hq2 : q.unpair.2 < m + 2 := lt_of_le_of_lt q.unpair_right_le hq
    simp only [decodeBExp_add_two, stepRule, hlen, h0, h1, ↓reduceIte, Nat.add_sub_cancel]
    have hcases : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hcases with hr | hr | hr | hr
    · simp only [hr, ↓reduceIte, derivesBExp]
      apply list_any_congr; rintro ⟨lhs, rhs⟩ _
      cases rhs with
      | bNot n₁ =>
        have hqeq : (14 * n₁ + 10 - 5) / 14 = n₁ := by omega
        have hreq : (14 * n₁ + 10 - 5) % 14 = 5 := by omega
        have h5 : 5 ≤ 14 * n₁ + 10 := by omega
        simp only [encodeRTGRhs, hqeq, hreq, h5, and_true, hlookup q hq, q]
      | _ => simp [encodeRTGRhs]
    · simp only [hr, one_ne_zero, ↓reduceIte, derivesBExp]
      apply list_any_congr; rintro ⟨lhs, rhs⟩ _
      cases rhs with
      | bAnd n₁ n₂ =>
        have hqeq : (14 * Nat.pair n₁ n₂ + 11 - 5) / 14 = Nat.pair n₁ n₂ := by omega
        have hreq : (14 * Nat.pair n₁ n₂ + 11 - 5) % 14 = 6 := by omega
        have h5 : 5 ≤ 14 * Nat.pair n₁ n₂ + 11 := by omega
        simp only [encodeRTGRhs, hqeq, hreq, h5, and_true, Nat.unpair_pair,
          hlookup q.unpair.1 hq1, hlookup q.unpair.2 hq2, q]
      | _ => simp [encodeRTGRhs]
    · simp only [hr, OfNat.ofNat_ne_zero, (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, derivesBExp]
      apply list_any_congr; rintro ⟨lhs, rhs⟩ _
      cases rhs with
      | bLt n₁ n₂ =>
        have hqeq : (14 * Nat.pair n₁ n₂ + 12 - 5) / 14 = Nat.pair n₁ n₂ := by omega
        have hreq : (14 * Nat.pair n₁ n₂ + 12 - 5) % 14 = 7 := by omega
        have h5 : 5 ≤ 14 * Nat.pair n₁ n₂ + 12 := by omega
        simp only [encodeRTGRhs, hqeq, hreq, h5, and_true, Nat.unpair_pair]
      | _ => simp [encodeRTGRhs]
    · simp only [hr, OfNat.ofNat_ne_zero, (by decide : (3 : ℕ) ≠ 1), ↓reduceIte, derivesBExp]
      apply list_any_congr; rintro ⟨lhs, rhs⟩ _
      cases rhs with
      | bEq n₁ n₂ =>
        have hqeq : (14 * Nat.pair n₁ n₂ + 13 - 5) / 14 = Nat.pair n₁ n₂ := by omega
        have hreq : (14 * Nat.pair n₁ n₂ + 13 - 5) % 14 = 8 := by omega
        have h5 : 5 ≤ 14 * Nat.pair n₁ n₂ + 13 := by omega
        simp only [encodeRTGRhs, hqeq, hreq, h5, and_true, Nat.unpair_pair]
      | _ => simp [encodeRTGRhs]

private theorem primrec_derivesBExp :
    Primrec (fun p : (RTG × ℕ) × BExp ↦ derivesBExp p.1.1 p.1.2 p.2) := by
  have hfst : Primrec (fun p : (RTG × ℕ) × BExp ↦ p.1) := Primrec.fst
  have hsnd : Primrec (fun p : (RTG × ℕ) × BExp ↦ p.2) := Primrec.snd
  have h := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp
      (primrec_derivesBExp_table.comp (Primrec.fst.comp hfst) (Primrec.encode.comp hsnd))
      (Primrec.snd.comp hfst))
    (Primrec.const false)
  refine h.of_eq fun ⟨⟨G, nt⟩, b⟩ ↦ ?_
  change (((List.range (rtgMaxNT G)).map fun nt' ↦
      derivesBExp G nt' (decodeBExp (encodeBExp b)))[nt]?).getD false = derivesBExp G nt b
  rw [decodeBExp_encodeBExp]
  by_cases hlt : nt < rtgMaxNT G
  · rw [List.getElem?_map, List.getElem?_range hlt]; rfl
  · rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega)]
    exact (derivesBExp_eq_false_of_ge (not_lt.1 hlt) b).symm

private theorem primrec_derivesStmt_table :
    Primrec₂ (fun (G : RTG) (n : ℕ) ↦
      (List.range (rtgMaxNT G)).map fun nt ↦ derivesStmt G nt (decodeStmt n)) := by
  let stepRule : (RTG × List (List Bool)) × ℕ → RTGRule → Bool := fun p r ↦
    let G := p.1.1
    let prev := p.1.2
    let n := prev.length
    let q := n / 4
    let tag := n % 4
    let nt := p.2
    let rc := encodeRTGRhs r.rhs
    let rcTag := (rc - 5) % 14
    let rcQ := (rc - 5) / 14
    if tag = 0 then
      (decide (r.lhs = nt ∧ 5 ≤ rc ∧ rcTag = 9 ∧ rcQ.unpair.1 = q.unpair.1) &&
        derivesAExp G rcQ.unpair.2 (decodeAExp q.unpair.2)) ||
      (decide (r.lhs = nt ∧ 5 ≤ rc ∧ rcTag = 10) &&
        derivesAExp G rcQ (decodeAExp q.unpair.2))
    else if tag = 1 then
      let t1 := (prev[q.unpair.1]?).getD []
      let t2 := (prev[q.unpair.2]?).getD []
      decide (r.lhs = nt ∧ 5 ≤ rc ∧ rcTag = 11) &&
        (t1[rcQ.unpair.1]?).getD false && (t2[rcQ.unpair.2]?).getD false
    else
      let t2 := (prev[q.unpair.2]?).getD []
      decide (r.lhs = nt ∧ 5 ≤ rc ∧ rcTag = tag + 10) &&
        derivesBExp G rcQ.unpair.1 (decodeBExp q.unpair.1) &&
        (t2[rcQ.unpair.2]?).getD false
  have hstepRule : Primrec₂ stepRule := by
    have hG := primrec_rtgStep_G
    have hprev := primrec_rtgStep_prev
    have hn := Primrec.list_length.comp hprev
    have hq := Primrec.nat_div.comp hn (Primrec.const 4)
    have htag := Primrec.nat_mod.comp hn (Primrec.const 4)
    have hnt := primrec_rtgStep_nt
    have hlhs := primrec_rtgStep_lhs
    have hrc := primrec_rtgStep_rc
    have hrcTag := primrec_rtgStep_rcTag
    have hrcQ := primrec_rtgStep_rcQ
    have ht1 := Primrec.option_getD.comp
      (Primrec.list_getElem?.comp hprev (Primrec.fst.comp (Primrec.unpair.comp hq)))
      (Primrec.const ([] : List Bool))
    have ht2 := Primrec.option_getD.comp
      (Primrec.list_getElem?.comp hprev (Primrec.snd.comp (Primrec.unpair.comp hq)))
      (Primrec.const ([] : List Bool))
    have h0 := Primrec.or.comp
      (Primrec.and.comp
        ((Primrec.eq.comp hlhs hnt |>.and
          ((Primrec.nat_le.comp (Primrec.const 5) hrc).and
            ((Primrec.eq.comp hrcTag (Primrec.const 9)).and
              (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp hrcQ))
                (Primrec.fst.comp (Primrec.unpair.comp hq)))))).decide)
        (primrec_derivesAExp.comp
          ((hG.pair (Primrec.snd.comp (Primrec.unpair.comp hrcQ))).pair
            ((Primrec.ofNat (α := AExp)).comp (Primrec.snd.comp (Primrec.unpair.comp hq))))))
      (Primrec.and.comp
        ((Primrec.eq.comp hlhs hnt |>.and
          ((Primrec.nat_le.comp (Primrec.const 5) hrc).and
            (Primrec.eq.comp hrcTag (Primrec.const 10)))).decide)
        (primrec_derivesAExp.comp
          ((hG.pair hrcQ).pair
            ((Primrec.ofNat (α := AExp)).comp (Primrec.snd.comp (Primrec.unpair.comp hq))))))
    have h1 := primrec_rtgStep_binLookup
      ((Primrec.eq.comp hlhs hnt |>.and
        ((Primrec.nat_le.comp (Primrec.const 5) hrc).and
          (Primrec.eq.comp hrcTag (Primrec.const 11)))).decide)
      ht1 ht2
    have h23 := Primrec.and.comp
      (Primrec.and.comp
        ((Primrec.eq.comp hlhs hnt |>.and
          ((Primrec.nat_le.comp (Primrec.const 5) hrc).and
            (Primrec.eq.comp hrcTag (Primrec.nat_add.comp htag (Primrec.const 10))))).decide)
        (primrec_derivesBExp.comp
          ((hG.pair (Primrec.fst.comp (Primrec.unpair.comp hrcQ))).pair
            ((Primrec.ofNat (α := BExp)).comp (Primrec.fst.comp (Primrec.unpair.comp hq))))))
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp ht2 (Primrec.snd.comp (Primrec.unpair.comp hrcQ)))
        (Primrec.const false))
    exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) h0
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) h1 h23)
  refine primrec_rtg_table_of_step (fun G nt k ↦ derivesStmt G nt (decodeStmt k))
    (fun h ↦ derivesStmt_eq_false_of_ge h _) stepRule hstepRule fun G n nt hlookup hlen ↦ ?_
  have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hcases with hr | hr | hr | hr
  · rw [decodeStmt_mod_zero hr]
    simp only [derivesStmt, stepRule, hlen, hr, ↓reduceIte]
    apply list_any_congr; rintro ⟨lhs, rhs⟩ _
    cases rhs with
    | sAssign w nE =>
      have hqeq : (14 * Nat.pair w nE + 14 - 5) / 14 = Nat.pair w nE := by omega
      have hreq : (14 * Nat.pair w nE + 14 - 5) % 14 = 9 := by omega
      have h5 : 5 ≤ 14 * Nat.pair w nE + 14 := by omega
      have hne10 : (9 : ℕ) ≠ 10 := by decide
      simp only [encodeRTGRhs, hqeq, hreq, h5, hne10, true_and, and_false,
        decide_false, Bool.false_and, Bool.or_false, Nat.unpair_pair]
    | sAssignAnyVar nE =>
      have hqeq : (14 * nE + 15 - 5) / 14 = nE := by omega
      have hreq : (14 * nE + 15 - 5) % 14 = 10 := by omega
      have h5 : 5 ≤ 14 * nE + 15 := by omega
      have hne9 : (10 : ℕ) ≠ 9 := by decide
      simp only [encodeRTGRhs, hqeq, hreq, h5, hne9, and_true, false_and, and_false,
        decide_false, Bool.false_and, Bool.false_or]
    | _ => simp [encodeRTGRhs]
  · have hq : n / 4 < n := by omega
    have hq1 : (n / 4).unpair.1 < n := lt_of_le_of_lt (n / 4).unpair_left_le hq
    have hq2 : (n / 4).unpair.2 < n := lt_of_le_of_lt (n / 4).unpair_right_le hq
    rw [decodeStmt_mod_one hr]
    simp only [derivesStmt, stepRule, hlen, hr, one_ne_zero, ↓reduceIte]
    apply list_any_congr; rintro ⟨lhs, rhs⟩ _
    cases rhs with
    | sSeq n₁ n₂ =>
      have hqeq : (14 * Nat.pair n₁ n₂ + 16 - 5) / 14 = Nat.pair n₁ n₂ := by omega
      have hreq : (14 * Nat.pair n₁ n₂ + 16 - 5) % 14 = 11 := by omega
      have h5 : 5 ≤ 14 * Nat.pair n₁ n₂ + 16 := by omega
      simp only [encodeRTGRhs, hqeq, hreq, h5, and_true, Nat.unpair_pair,
        hlookup _ hq1, hlookup _ hq2]
    | _ => simp [encodeRTGRhs]
  · have hq : n / 4 < n := by omega
    have hq2 : (n / 4).unpair.2 < n := lt_of_le_of_lt (n / 4).unpair_right_le hq
    rw [decodeStmt_mod_two hr]
    simp only [derivesStmt, stepRule, hlen, hr, OfNat.ofNat_ne_zero,
      (by decide : (2 : ℕ) ≠ 1), ↓reduceIte]
    apply list_any_congr; rintro ⟨lhs, rhs⟩ _
    cases rhs with
    | sIfThen nB nS =>
      have hqeq : (14 * Nat.pair nB nS + 17 - 5) / 14 = Nat.pair nB nS := by omega
      have hreq : (14 * Nat.pair nB nS + 17 - 5) % 14 = 12 := by omega
      have h5 : 5 ≤ 14 * Nat.pair nB nS + 17 := by omega
      simp only [encodeRTGRhs, hqeq, hreq, h5, and_true, Nat.unpair_pair,
        hlookup _ hq2]
    | _ => simp [encodeRTGRhs]
  · have hq : n / 4 < n := by omega
    have hq2 : (n / 4).unpair.2 < n := lt_of_le_of_lt (n / 4).unpair_right_le hq
    rw [decodeStmt_mod_three hr]
    simp only [derivesStmt, stepRule, hlen, hr, OfNat.ofNat_ne_zero,
      (by decide : (3 : ℕ) ≠ 1), ↓reduceIte]
    apply list_any_congr; rintro ⟨lhs, rhs⟩ _
    cases rhs with
    | sWhileDo nB nS =>
      have hqeq : (14 * Nat.pair nB nS + 18 - 5) / 14 = Nat.pair nB nS := by omega
      have hreq : (14 * Nat.pair nB nS + 18 - 5) % 14 = 13 := by omega
      have h5 : 5 ≤ 14 * Nat.pair nB nS + 18 := by omega
      simp only [encodeRTGRhs, hqeq, hreq, h5, and_true, Nat.unpair_pair,
        hlookup _ hq2]
    | _ => simp [encodeRTGRhs]

/-- Uniform primitive recursiveness of RTG language membership `RTG.memBool`. -/
theorem primrec_rtg_memBool : Primrec₂ RTG.memBool := by
  have hfst : Primrec (fun p : RTG × Stmt ↦ p.1) := Primrec.fst
  have hsnd : Primrec (fun p : RTG × Stmt ↦ p.2) := Primrec.snd
  have h := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp
      (primrec_derivesStmt_table.comp hfst (Primrec.encode.comp hsnd))
      (primrec_rtg_start.comp hfst))
    (Primrec.const false)
  refine h.of_eq fun ⟨G, s⟩ ↦ ?_
  change (((List.range (rtgMaxNT G)).map fun nt' ↦
      derivesStmt G nt' (decodeStmt (encodeStmt s)))[G.start]?).getD false =
    derivesStmt G G.start s
  rw [decodeStmt_encodeStmt, List.getElem?_map, List.getElem?_range (start_lt_rtgMaxNT G)]
  rfl

end Papers.arxiv_2405_16997
