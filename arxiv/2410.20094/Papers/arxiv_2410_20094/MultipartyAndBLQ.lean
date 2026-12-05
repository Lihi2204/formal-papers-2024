module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Sherstov, Andrey A.
   Storozhenko, "The Communication Complexity of Approximating Matrix Rank", arXiv:2410.20094,
   https://arxiv.org/abs/2410.20094. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.RandomizedCost
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2410_20094.Communication

import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiparty Number-in-Hand Communication and Bilinear Query Complexity

Formalization of the number-in-hand (NIH) blackboard multiparty communication model (Section 1.5
and Appendix B), the Phillips–Verbin–Zhang symmetrization theorem (`prop:2party-multiparty`), and
the bilinear query complexity model (`BLQ`, Section 1.6) from Alexander A. Sherstov and Andrey A.
Storozhenko, *The Communication Complexity of Approximating Matrix Rank* (`arXiv:2410.20094`),
under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2410_20094.NIHProtocol`: deterministic `t`-party number-in-hand blackboard
  protocol trees, with `eval`, `depth`, `partyBits`, `runAll`, and `randomizedCost`.
* `Papers.arxiv_2410_20094.nihRcc`, `nihRccFun`: public-coin randomized `t`-party NIH
  communication complexity `R_ε(F)`.
* `Papers.arxiv_2410_20094.BLQTree`: adaptive bilinear query decision trees over matrices
  `Matrix (Fin n) (Fin m) F`, with `eval`, `depth`, `ofQueries`, and `randomizedCost`.
* `Papers.arxiv_2410_20094.blq`: `ε`-error randomized bilinear query complexity `BLQ_ε(f)`.

## Main results

* `nihRcc_amplify_one_third_to_one_sixth`: majority amplification `R_{1/6}(F) ≤ 32 R_{1/3}(F)`.
* `twelve_mul_nihRcc_ge` (`prop:2party-multiparty`): Phillips–Verbin–Zhang symmetrization
  `t * R_{1/3}(F_2) ≤ 12 * R_{1/6}(F_t)` for additive functions over a finite Abelian group.
* `nihRcc_one_third_ge`: `t * R_{1/3}(F_2) ≤ 384 * R_{1/3}(F_t)`.
* `rcc_le_two_mul_clog_mul_blq`: `R_ε(A, B ↦ f (A + B)) ≤ 2 ⌈log₂ |F|⌉ · BLQ_ε(f)`.
* `one_le_blq_of_nonconst`: `1 ≤ BLQ_ε(f)` for any nonconstant partial function and `ε < 1/2`.
-/

public section

namespace Papers.arxiv_2410_20094

open Finset Matrix Cslib Cslib.Communication Cslib.Probability

/-! ### Number-in-hand blackboard multiparty communication model -/

section NIHModel

/-- A deterministic `t`-party number-in-hand (NIH) blackboard communication protocol tree on inputs
`Fin t → X` producing output in `Z` (`ff-rank.tex:897-905`). At each internal node, player
`speaker` writes 1 bit depending solely on her private input `x speaker` to the shared blackboard.
-/
inductive NIHProtocol (t : ℕ) (X Z : Type*) where
  /-- Terminate and output `z`. -/
  | output (z : Z) : NIHProtocol t X Z
  /-- Player `speaker` writes `send (x speaker)` to the blackboard and branches accordingly. -/
  | speak (speaker : Fin t) (send : X → Bool) (onFalse onTrue : NIHProtocol t X Z) :
      NIHProtocol t X Z

namespace NIHProtocol

variable {t : ℕ} {X X' Z Z' : Type*}

/-- Evaluate a deterministic NIH protocol on `t`-party input `x : Fin t → X`. -/
@[expose] def eval : NIHProtocol t X Z → (Fin t → X) → Z
  | output z, _ => z
  | speak i send p₀ p₁, x => if send (x i) then p₁.eval x else p₀.eval x

/-- Worst-case communication cost (maximum number of bits written to the blackboard). -/
@[expose] def depth : NIHProtocol t X Z → ℕ
  | output _ => 0
  | speak _ _ p₀ p₁ => max p₀.depth p₁.depth + 1

/-- Evaluation of a leaf NIH protocol. -/
theorem eval_output (z : Z) (x : Fin t → X) :
    (NIHProtocol.output (t := t) (X := X) z).eval x = z := rfl

/-- Evaluation of a branching NIH protocol. -/
theorem eval_speak (i : Fin t) (send : X → Bool) (p₀ p₁ : NIHProtocol t X Z) (x : Fin t → X) :
    (NIHProtocol.speak i send p₀ p₁).eval x = if send (x i) then p₁.eval x else p₀.eval x := rfl

/-- Depth of a leaf NIH protocol. -/
theorem depth_output (z : Z) :
    (NIHProtocol.output (t := t) (X := X) z).depth = 0 := rfl

/-- Depth of a branching NIH protocol. -/
theorem depth_speak (i : Fin t) (send : X → Bool) (p₀ p₁ : NIHProtocol t X Z) :
    (NIHProtocol.speak i send p₀ p₁).depth = max p₀.depth p₁.depth + 1 := rfl

/-- Number of bits written by player `k` during execution of `p` on input `x`. -/
def partyBits : NIHProtocol t X Z → (Fin t → X) → Fin t → ℕ
  | output _, _, _ => 0
  | speak i send p₀ p₁, x, k =>
      (if i = k then 1 else 0) + if send (x i) then p₁.partyBits x k else p₀.partyBits x k

/-- Total bits written by all players on any input `x` is at most `p.depth`. -/
theorem sum_partyBits_le_depth (p : NIHProtocol t X Z) (x : Fin t → X) :
    ∑ k : Fin t, p.partyBits x k ≤ p.depth := by
  induction p with
  | output z => simp [partyBits, depth]
  | speak i send p₀ p₁ ih₀ ih₁ =>
    simp only [partyBits, depth, Finset.sum_add_distrib]
    have h1 : ∑ k : Fin t, (if i = k then (1 : ℕ) else 0) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [h1]
    split_ifs
    · have := le_max_right p₀.depth p₁.depth; omega
    · have := le_max_left p₀.depth p₁.depth; omega

/-- Post-compose the output of an NIH protocol. -/
def map (f : Z → Z') : NIHProtocol t X Z → NIHProtocol t X Z'
  | output z => output (f z)
  | speak i send p₀ p₁ => speak i send (p₀.map f) (p₁.map f)

/-- Evaluation semantics of `NIHProtocol.map`. -/
theorem eval_map (f : Z → Z') (p : NIHProtocol t X Z) (x : Fin t → X) :
    (p.map f).eval x = f (p.eval x) := by
  induction p with
  | output z => rfl
  | speak i send p₀ p₁ ih₀ ih₁ =>
    simp only [map, eval]; split_ifs <;> assumption

/-- Depth preservation of `NIHProtocol.map`. -/
theorem depth_map (f : Z → Z') (p : NIHProtocol t X Z) : (p.map f).depth = p.depth := by
  induction p with
  | output z => rfl
  | speak i send p₀ p₁ ih₀ ih₁ => simp [map, depth, ih₀, ih₁]

/-- Sequentially compose two NIH protocols. -/
def bind : NIHProtocol t X Z → (Z → NIHProtocol t X Z') → NIHProtocol t X Z'
  | output z, k => k z
  | speak i send p₀ p₁, k => speak i send (p₀.bind k) (p₁.bind k)

/-- Evaluation semantics of `NIHProtocol.bind`. -/
theorem eval_bind (p : NIHProtocol t X Z) (k : Z → NIHProtocol t X Z') (x : Fin t → X) :
    (p.bind k).eval x = (k (p.eval x)).eval x := by
  induction p with
  | output z => rfl
  | speak i send p₀ p₁ ih₀ ih₁ =>
    simp only [bind, eval]; split_ifs <;> assumption

/-- Depth bound for `NIHProtocol.bind`. -/
theorem depth_bind_le (p : NIHProtocol t X Z) (k : Z → NIHProtocol t X Z') {d : ℕ}
    (hk : ∀ z, (k z).depth ≤ d) :
    (p.bind k).depth ≤ p.depth + d := by
  induction p with
  | output z => simpa [bind, depth] using hk z
  | speak i send p₀ p₁ ih₀ ih₁ =>
    simp only [bind, depth]; omega

/-- Run `k` NIH protocols sequentially and combine their outputs via `g`. -/
def runAll : {k : ℕ} → (Fin k → NIHProtocol t X Z) → ((Fin k → Z) → Z') → NIHProtocol t X Z'
  | 0, _, g => output (g Fin.elim0)
  | _ + 1, ps, g =>
      (ps 0).bind fun z ↦
        runAll (fun i ↦ ps i.succ) (fun zs ↦ g (Fin.cons z zs))

/-- Evaluation semantics of `NIHProtocol.runAll`. -/
theorem eval_runAll : ∀ {k : ℕ} (ps : Fin k → NIHProtocol t X Z) (g : (Fin k → Z) → Z')
    (x : Fin t → X), (runAll ps g).eval x = g (fun i ↦ (ps i).eval x)
  | 0, _, g, _ => by
    simp only [runAll, eval]
    congr 1; ext i; exact Fin.elim0 i
  | _ + 1, ps, g, x => by
    simp only [runAll, eval_bind, eval_runAll]
    congr 1; ext i; refine Fin.cases rfl (fun _ ↦ rfl) i

/-- Depth bound for `NIHProtocol.runAll`. -/
theorem depth_runAll_le : ∀ {k d : ℕ} {ps : Fin k → NIHProtocol t X Z} {g : (Fin k → Z) → Z'},
    (∀ i, (ps i).depth ≤ d) → (runAll ps g).depth ≤ k * d
  | 0, _, _, _, _ => by simp [runAll, depth]
  | k + 1, d, ps, g, hps => by
    simp only [runAll]
    have hrest : ∀ z, (runAll (fun i : Fin k ↦ ps i.succ) (fun zs ↦ g (Fin.cons z zs))).depth ≤
        k * d := fun _ ↦ depth_runAll_le fun i ↦ hps i.succ
    have h1 := depth_bind_le (ps 0) _ hrest
    have h0 := hps 0
    have hmul : (k + 1) * d = d + k * d := by ring
    omega

/-- `Cslib.RandomizedCost` instance for `t`-party NIH blackboard communication protocols. -/
@[expose] def randomizedCost (t : ℕ) (X Z : Type*) :
    RandomizedCost (NIHProtocol t X Z) (Fin t → X) Z where
  eval := NIHProtocol.eval
  cost := NIHProtocol.depth

end NIHProtocol

/-- Partial-function correctness relation for a `t`-party partial Boolean function. -/
@[expose] def nihPartialRel {t : ℕ} {X : Type*} (F : (Fin t → X) → Option Bool)
    (x : Fin t → X) (b : Bool) : Prop :=
  ∀ b₀, F x = some b₀ → b = b₀

/-- `ε`-error public-coin randomized `t`-party NIH communication complexity `R_ε(F)` of a partial
Boolean function `F : (Fin t → X) → Option Bool`. -/
@[expose] noncomputable def nihRcc {t : ℕ} {X : Type*} (ε : ℝ) (F : (Fin t → X) → Option Bool) :
    ℕ∞ :=
  (NIHProtocol.randomizedCost t X Bool).ecomplexity ε (nihPartialRel F) Set.univ

/-- `ε`-error public-coin randomized `t`-party NIH communication complexity of a total function
`f : (Fin t → X) → Z`. -/
@[expose] noncomputable def nihRccFun {t : ℕ} {X Z : Type*} (ε : ℝ) (f : (Fin t → X) → Z) : ℕ∞ :=
  (NIHProtocol.randomizedCost t X Z).ecomplexityFun ε f

/-- Simplified error criterion for a `t`-party public-coin protocol solving a partial Boolean
function `F`. -/
theorem nih_solves_partialRel_iff {t : ℕ} {X : Type*} {μ : PMF (NIHProtocol t X Bool)}
    {ε : ℝ} (hε : 0 ≤ ε) {F : (Fin t → X) → Option Bool} :
    (NIHProtocol.randomizedCost t X Bool).Solves μ ε (nihPartialRel F) Set.univ ↔
      ∀ x b, F x = some b → (μ.toOuterMeasure {p | p.eval x ≠ b}).toReal ≤ ε := by
  constructor
  · intro h x b hF
    have hx := h x trivial
    have hset : {p : NIHProtocol t X Bool | ¬nihPartialRel F x (p.eval x)} =
        {p : NIHProtocol t X Bool | p.eval x ≠ b} := by
      ext p; simp [nihPartialRel, hF]
    simpa [RandomizedCost.errorProb, PMF.errorProb, NIHProtocol.randomizedCost, hset] using hx
  · intro h x _
    cases hF : F x with
    | none =>
      have hset : {p : NIHProtocol t X Bool | ¬nihPartialRel F x (p.eval x)} = ∅ := by
        ext p; simp [nihPartialRel, hF]
      simpa [RandomizedCost.errorProb, PMF.errorProb, NIHProtocol.randomizedCost, hset] using hε
    | some b =>
      have hset : {p : NIHProtocol t X Bool | ¬nihPartialRel F x (p.eval x)} =
          {p : NIHProtocol t X Bool | p.eval x ≠ b} := by
        ext p; simp [nihPartialRel, hF]
      simpa [RandomizedCost.errorProb, PMF.errorProb, NIHProtocol.randomizedCost, hset] using
        h x b hF

/-- Monotonicity of `nihRcc` in the error parameter. -/
theorem nihRcc_anti {t : ℕ} {X : Type*} {F : (Fin t → X) → Option Bool} {ε ε' : ℝ}
    (hε : ε ≤ ε') :
    nihRcc ε' F ≤ nihRcc ε F :=
  RandomizedCost.ecomplexity_anti hε

/-- Majority amplification for partial Boolean functions in the `t`-party NIH model. -/
theorem nihRcc_amplify {t : ℕ} {X : Type*} {F : (Fin t → X) → Option Bool} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (r : ℕ) :
    nihRcc ((4 * ε * (1 - ε)) ^ r) F ≤ 2 * r * nihRcc ε F := by
  let C := NIHProtocol.randomizedCost t X Bool
  let f : (Fin t → X) → Bool := fun x ↦ (F x).getD false
  let A : Set (Fin t → X) := {x | (F x).isSome}
  have heq_solves (δ : ℝ) (hδ : 0 ≤ δ) (μ : PMF (NIHProtocol t X Bool)) :
      C.Solves μ δ (nihPartialRel F) Set.univ ↔ C.Solves μ δ (fun x b ↦ f x = b) A := by
    rw [nih_solves_partialRel_iff hδ]
    constructor
    · intro h x hx
      cases hF : F x with
      | none => simp [A, hF] at hx
      | some b =>
        have hset : {p : NIHProtocol t X Bool | ¬f x = p.eval x} =
            {p : NIHProtocol t X Bool | p.eval x ≠ b} := by
          ext p; simp [f, hF, eq_comm]
        simpa [RandomizedCost.errorProb, PMF.errorProb, C, NIHProtocol.randomizedCost, hset]
          using h x b hF
    · intro h x b hF
      have hx : x ∈ A := by simp [A, hF]
      have hset : {p : NIHProtocol t X Bool | ¬f x = p.eval x} =
          {p : NIHProtocol t X Bool | p.eval x ≠ b} := by
        ext p; simp [f, hF, eq_comm]
      simpa [RandomizedCost.errorProb, PMF.errorProb, C, NIHProtocol.randomizedCost, hset]
        using h x hx
  have heq_ec (δ : ℝ) (hδ : 0 ≤ δ) :
      nihRcc δ F = C.ecomplexity δ (fun x b ↦ f x = b) A := by
    apply le_antisymm
    · exact RandomizedCost.le_ecomplexity_iff.mpr fun μ hμ ↦
        RandomizedCost.ecomplexity_le_maxCost ((heq_solves δ hδ μ).mpr hμ)
    · exact RandomizedCost.le_ecomplexity_iff.mpr fun μ hμ ↦
        RandomizedCost.ecomplexity_le_maxCost ((heq_solves δ hδ μ).mp hμ)
  have hδ0 : 0 ≤ (4 * ε * (1 - ε)) ^ r := pow_nonneg (by nlinarith) r
  rw [heq_ec _ hδ0, heq_ec _ hε0]
  exact RandomizedCost.ecomplexity_le_two_mul_mul (C := C) (runAll := NIHProtocol.runAll)
    (fun ms g x ↦ NIHProtocol.eval_runAll ms g x)
    (fun hcost ↦ NIHProtocol.depth_runAll_le hcost)
    ⟨NIHProtocol.output false, rfl⟩ hε r

/-- Amplifying error from `1 / 3` to `1 / 6` in the `t`-party NIH model multiplies cost by at most
`32` (since `(8 / 9) ^ 16 ≤ 1 / 6`). -/
theorem nihRcc_one_sixth_le_thirtytwo_mul_one_third {t : ℕ} {X : Type*}
    (F : (Fin t → X) → Option Bool) :
    nihRcc (1 / 6) F ≤ 32 * nihRcc (1 / 3) F := by
  have hpow : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 16 ≤ 1 / 6 := by norm_num
  calc nihRcc (1 / 6) F
      ≤ nihRcc ((4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 16) F := nihRcc_anti hpow
    _ ≤ 2 * (16 : ℕ) * nihRcc (1 / 3) F := nihRcc_amplify (by norm_num) (by norm_num) 16
    _ = 32 * nihRcc (1 / 3) F := by norm_num

/-- Sending a single element of a finite type `α` by player `speaker` in `Nat.clog 2 |α|` bits. -/
private def nihSendElemAux {t : ℕ} {X α Z : Type*} (speaker : Fin t) (f : X → α)
    (bits : α → ℕ → Bool) : (k : ℕ) → (Fin k → Bool) → ((Fin k → Bool) → NIHProtocol t X Z) →
    NIHProtocol t X Z
  | 0, _, cont => cont Fin.elim0
  | k + 1, _, cont =>
      NIHProtocol.speak speaker (fun x ↦ bits (f x) k)
        (nihSendElemAux speaker f bits k (fun _ ↦ false) fun bs ↦ cont (Fin.snoc bs false))
        (nihSendElemAux speaker f bits k (fun _ ↦ false) fun bs ↦ cont (Fin.snoc bs true))

private theorem eval_nihSendElemAux {t : ℕ} {X α Z : Type*} (speaker : Fin t) (f : X → α)
    (bits : α → ℕ → Bool) : ∀ (k : ℕ) (dummy : Fin k → Bool)
      (cont : (Fin k → Bool) → NIHProtocol t X Z) (x : Fin t → X),
      (nihSendElemAux speaker f bits k dummy cont).eval x =
        (cont (fun i : Fin k ↦ bits (f (x speaker)) i.1)).eval x
  | 0, _, cont, x => by
    simp only [nihSendElemAux]
    congr 2; ext i; exact Fin.elim0 i
  | k + 1, _, cont, x => by
    simp only [nihSendElemAux, NIHProtocol.eval]
    cases hb : bits (f (x speaker)) k
    · simp only [Bool.false_eq_true, ↓reduceIte, eval_nihSendElemAux]
      congr 2; ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [hb]
      · simp
    · simp only [↓reduceIte, eval_nihSendElemAux]
      congr 2; ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [hb]
      · simp

private theorem depth_nihSendElemAux_le {t : ℕ} {X α Z : Type*} (speaker : Fin t) (f : X → α)
    (bits : α → ℕ → Bool) : ∀ (k d : ℕ) (dummy : Fin k → Bool)
      (cont : (Fin k → Bool) → NIHProtocol t X Z),
      (∀ bs, (cont bs).depth ≤ d) → (nihSendElemAux speaker f bits k dummy cont).depth ≤ k + d
  | 0, d, _, cont, hc => by simpa [nihSendElemAux] using hc Fin.elim0
  | k + 1, d, _, cont, hc => by
    simp only [nihSendElemAux, NIHProtocol.depth]
    have h0 := depth_nihSendElemAux_le speaker f bits k d (fun _ ↦ false) _
      (fun bs ↦ hc (Fin.snoc bs false))
    have h1 := depth_nihSendElemAux_le speaker f bits k d (fun _ ↦ false) _
      (fun bs ↦ hc (Fin.snoc bs true))
    omega

/-- Convert a bit vector `Fin k → Bool` into a natural number `< 2 ^ k`. -/
private def bitsToNat : {k : ℕ} → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, bs => bitsToNat (Fin.init bs) + if bs (Fin.last k) then 2 ^ k else 0

private theorem bitsToNat_testBit : ∀ (k n : ℕ), n < 2 ^ k →
    bitsToNat (fun i : Fin k ↦ n.testBit i.1) = n
  | 0, n, hn => by simp [bitsToNat]; omega
  | k + 1, n, hn => by
    simp only [bitsToNat, Fin.val_last]
    have hmod : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
    have hbits : Fin.init (fun i : Fin (k + 1) ↦ n.testBit i.1) =
        (fun i : Fin k ↦ (n % 2 ^ k).testBit i.1) := by
      ext i
      simp only [Fin.init, Fin.val_castSucc]
      rw [Nat.testBit_mod_two_pow]
      simp [i.2]
    rw [hbits, bitsToNat_testBit k (n % 2 ^ k) hmod]
    have hdiv : n / 2 ^ k < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ'] using hn
    have hcases : n / 2 ^ k = 0 ∨ n / 2 ^ k = 1 :=
      Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hdiv)
    have htb : n.testBit k = decide (n / 2 ^ k = 1) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rcases hcases with h0 | h1
      · simp [h0]
      · simp [h1]
    simp only [htb]
    have hdm := Nat.div_add_mod n (2 ^ k)
    rcases hcases with h0 | h1
    · simp only [h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [h0, mul_zero, zero_add] at hdm; exact hdm
    · simp only [h1, decide_true, ↓reduceIte]
      rw [h1, mul_one, add_comm] at hdm; exact hdm

/-- Player `speaker` writes `f (x speaker) : α` to the blackboard using `Nat.clog 2 |α|` bits. -/
noncomputable def NIHProtocol.sendValue {t : ℕ} {X α Z : Type*} [Fintype α] [Nonempty α]
    (speaker : Fin t) (f : X → α) (cont : α → NIHProtocol t X Z) : NIHProtocol t X Z :=
  let e := Fintype.equivFin α
  let k := Nat.clog 2 (Fintype.card α)
  let bits : α → ℕ → Bool := fun a i ↦ (e a).1.testBit i
  let decode (bs : Fin k → Bool) : α :=
    if h : bitsToNat bs < Fintype.card α then e.symm ⟨bitsToNat bs, h⟩ else Classical.arbitrary α
  nihSendElemAux speaker f bits k (fun _ ↦ false) (fun bs ↦ cont (decode bs))

/-- Correctness of `NIHProtocol.sendValue`. -/
theorem NIHProtocol.eval_sendValue {t : ℕ} {X α Z : Type*} [Fintype α] [Nonempty α]
    (speaker : Fin t) (f : X → α) (cont : α → NIHProtocol t X Z) (x : Fin t → X) :
    (NIHProtocol.sendValue speaker f cont).eval x = (cont (f (x speaker))).eval x := by
  unfold sendValue
  dsimp only
  rw [eval_nihSendElemAux]
  set e := Fintype.equivFin α
  set k := Nat.clog 2 (Fintype.card α)
  have hlt : (e (f (x speaker))).1 < 2 ^ k :=
    lt_of_lt_of_le (e (f (x speaker))).2 (Nat.le_pow_clog one_lt_two _)
  have hdec : bitsToNat (fun i : Fin k ↦ (e (f (x speaker))).1.testBit i.1) =
      (e (f (x speaker))).1 := bitsToNat_testBit k _ hlt
  simp only [hdec, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

/-- Depth bound for `NIHProtocol.sendValue`. -/
theorem NIHProtocol.depth_sendValue_le {t : ℕ} {X α Z : Type*} [Fintype α] [Nonempty α]
    (speaker : Fin t) (f : X → α) (cont : α → NIHProtocol t X Z) {d : ℕ}
    (hcont : ∀ a, (cont a).depth ≤ d) :
    (NIHProtocol.sendValue speaker f cont).depth ≤ Nat.clog 2 (Fintype.card α) + d :=
  depth_nihSendElemAux_le _ _ _ _ _ _ _ (fun _ ↦ hcont _)

/-- All `t` players sequentially broadcast `f i (x i) : α`, then output `g` of all broadcasts. -/
noncomputable def NIHProtocol.broadcastAll {t : ℕ} {X α Z : Type*} [Fintype α] [Nonempty α]
    (f : Fin t → X → α) (g : (Fin t → α) → Z) : NIHProtocol t X Z :=
  aux t le_rfl (fun _ ↦ Classical.arbitrary α)
where
  aux : (m : ℕ) → m ≤ t → (Fin t → α) → NIHProtocol t X Z
  | 0, _, acc => NIHProtocol.output (g acc)
  | m + 1, hm, acc =>
      let idx : Fin t := ⟨m, hm⟩
      NIHProtocol.sendValue idx (f idx) fun a ↦
        aux m (Nat.le_of_succ_le hm) (Function.update acc idx a)

private theorem eval_broadcastAll_aux {t : ℕ} {X α Z : Type*} [Fintype α] [Nonempty α]
    (f : Fin t → X → α) (g : (Fin t → α) → Z) (x : Fin t → X) :
    ∀ (m : ℕ) (hm : m ≤ t) (acc : Fin t → α),
      (NIHProtocol.broadcastAll.aux f g m hm acc).eval x =
        g (fun i ↦ if i.1 < m then f i (x i) else acc i)
  | 0, _, acc => by simp [NIHProtocol.broadcastAll.aux, NIHProtocol.eval]
  | m + 1, hm, acc => by
    simp only [NIHProtocol.broadcastAll.aux, NIHProtocol.eval_sendValue, eval_broadcastAll_aux]
    congr 1; ext i
    by_cases hlt : i.1 < m
    · simp [hlt, show i.1 < m + 1 by omega]
    · by_cases heq : i.1 = m
      · have hi : i = ⟨m, hm⟩ := Fin.ext heq
        subst hi; simp
      · have hne : i ≠ ⟨m, hm⟩ := fun h ↦ heq (congrArg Fin.val h)
        simp [hlt, show ¬(i.1 < m + 1) by omega, Function.update_of_ne hne]

/-- Correctness of `NIHProtocol.broadcastAll`. -/
theorem NIHProtocol.eval_broadcastAll {t : ℕ} {X α Z : Type*} [Fintype α] [Nonempty α]
    (f : Fin t → X → α) (g : (Fin t → α) → Z) (x : Fin t → X) :
    (NIHProtocol.broadcastAll f g).eval x = g (fun i ↦ f i (x i)) := by
  unfold broadcastAll
  rw [eval_broadcastAll_aux]
  congr 1; ext i; simp [i.2]

private theorem depth_broadcastAll_aux_le {t : ℕ} {X α Z : Type*} [Fintype α] [Nonempty α]
    (f : Fin t → X → α) (g : (Fin t → α) → Z) :
    ∀ (m : ℕ) (hm : m ≤ t) (acc : Fin t → α),
      (NIHProtocol.broadcastAll.aux f g m hm acc).depth ≤ m * Nat.clog 2 (Fintype.card α)
  | 0, _, _ => by simp [NIHProtocol.broadcastAll.aux, NIHProtocol.depth]
  | m + 1, hm, acc => by
    simp only [NIHProtocol.broadcastAll.aux]
    have h1 := NIHProtocol.depth_sendValue_le ⟨m, hm⟩ (f ⟨m, hm⟩) _
      (fun a ↦ depth_broadcastAll_aux_le f g m (Nat.le_of_succ_le hm)
        (Function.update acc ⟨m, hm⟩ a))
    have hmul : (m + 1) * Nat.clog 2 (Fintype.card α) =
        Nat.clog 2 (Fintype.card α) + m * Nat.clog 2 (Fintype.card α) := by ring
    omega

/-- Depth bound for `NIHProtocol.broadcastAll`. -/
theorem NIHProtocol.depth_broadcastAll_le {t : ℕ} {X α Z : Type*} [Fintype α] [Nonempty α]
    (f : Fin t → X → α) (g : (Fin t → α) → Z) :
    (NIHProtocol.broadcastAll f g).depth ≤ t * Nat.clog 2 (Fintype.card α) :=
  depth_broadcastAll_aux_le f g t le_rfl _

/-! ### Phillips–Verbin–Zhang multiparty symmetrization (`prop:2party-multiparty`) -/

/-- Truncated two-party simulation of a `t`-party NIH protocol `p` where Alice simulates all players
except `j` (with shift `a` at `i`), Bob simulates all players except `i` (with shift `b` at `j`),
and the simulation aborts after at most `budget` bits are exchanged. -/
private def simTrunc {t : ℕ} {X : Type*} [AddCommGroup X] (i j : Fin t) (hij : i ≠ j)
    (r : Fin t → X) : (budget : ℕ) → NIHProtocol t X Bool → Protocol X X Bool
  | _, NIHProtocol.output b => Protocol.output b
  | 0, NIHProtocol.speak k send p₀ p₁ =>
      if k = i ∨ k = j then Protocol.output false
      else
        if send (r k) then simTrunc i j hij r 0 p₁
        else simTrunc i j hij r 0 p₀
  | budget + 1, NIHProtocol.speak k send p₀ p₁ =>
      if k = i then
        Protocol.alice (fun a ↦ send (r i + a))
          (simTrunc i j hij r budget p₀)
          (simTrunc i j hij r budget p₁)
      else if k = j then
        Protocol.bob (fun b ↦ send (r j + b))
          (simTrunc i j hij r budget p₀)
          (simTrunc i j hij r budget p₁)
      else
        if send (r k) then simTrunc i j hij r (budget + 1) p₁
        else simTrunc i j hij r (budget + 1) p₀

private theorem depth_simTrunc_le {t : ℕ} {X : Type*} [AddCommGroup X] (i j : Fin t)
    (hij : i ≠ j) (r : Fin t → X) :
    ∀ (budget : ℕ) (p : NIHProtocol t X Bool), (simTrunc i j hij r budget p).depth ≤ budget
  | budget, NIHProtocol.output b => by simp [simTrunc]
  | 0, NIHProtocol.speak k send p₀ p₁ => by
    simp only [simTrunc]
    split_ifs
    · simp
    · exact depth_simTrunc_le i j hij r 0 p₁
    · exact depth_simTrunc_le i j hij r 0 p₀
  | budget + 1, NIHProtocol.speak k send p₀ p₁ => by
    simp only [simTrunc]
    split_ifs
    · simp only [Protocol.depth]
      have h0 := depth_simTrunc_le i j hij r budget p₀
      have h1 := depth_simTrunc_le i j hij r budget p₁
      omega
    · simp only [Protocol.depth]
      have h0 := depth_simTrunc_le i j hij r budget p₀
      have h1 := depth_simTrunc_le i j hij r budget p₁
      omega
    · exact depth_simTrunc_le i j hij r (budget + 1) p₁
    · exact depth_simTrunc_le i j hij r (budget + 1) p₀

private def embedShift {t : ℕ} {X : Type*} [AddCommGroup X] (i j : Fin t) (a b : X)
    (r : Fin t → X) : Fin t → X :=
  fun k ↦ r k + (if k = i then a else 0) + (if k = j then b else 0)

private theorem run_simTrunc_eq_eval {t : ℕ} {X : Type*} [AddCommGroup X] (i j : Fin t)
    (hij : i ≠ j) (r : Fin t → X) (a b : X) :
    ∀ (budget : ℕ) (p : NIHProtocol t X Bool),
      p.partyBits (embedShift i j a b r) i + p.partyBits (embedShift i j a b r) j ≤ budget →
      (simTrunc i j hij r budget p).run a b = p.eval (embedShift i j a b r)
  | _, NIHProtocol.output z, _ => rfl
  | 0, NIHProtocol.speak k send p₀ p₁, hbits => by
    simp only [NIHProtocol.partyBits] at hbits
    have hki : k ≠ i := by intro h; subst h; simp at hbits
    have hkj : k ≠ j := by intro h; subst h; simp at hbits
    have hxk : embedShift i j a b r k = r k := by simp [embedShift, hki, hkj]
    simp only [simTrunc, hki, hkj, or_self, ↓reduceIte, NIHProtocol.eval, hxk]
    simp only [hki, hkj, ↓reduceIte, zero_add, hxk] at hbits
    split_ifs with hs
    · simp only [hs, ↓reduceIte] at hbits
      exact run_simTrunc_eq_eval i j hij r a b 0 p₁ hbits
    · simp only [hs] at hbits
      exact run_simTrunc_eq_eval i j hij r a b 0 p₀ hbits
  | budget + 1, NIHProtocol.speak k send p₀ p₁, hbits => by
    simp only [NIHProtocol.partyBits] at hbits
    simp only [simTrunc, NIHProtocol.eval]
    by_cases hki : k = i
    · subst hki
      have hxi : embedShift k j a b r k = r k + a := by simp [embedShift, hij]
      simp only [↓reduceIte, Protocol.run_alice, hxi]
      simp only [↓reduceIte, hij, zero_add, hxi] at hbits
      cases hs : send (r k + a)
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hbits ⊢
        exact run_simTrunc_eq_eval k j hij r a b budget p₀ (by omega)
      · simp only [hs, ↓reduceIte] at hbits ⊢
        exact run_simTrunc_eq_eval k j hij r a b budget p₁ (by omega)
    · by_cases hkj : k = j
      · subst hkj
        have hxj : embedShift i k a b r k = r k + b := by simp [embedShift, Ne.symm hij]
        simp only [hki, ↓reduceIte, Protocol.run_bob, hxj]
        simp only [hki, ↓reduceIte, zero_add, hxj] at hbits
        cases hs : send (r k + b)
        · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hbits ⊢
          exact run_simTrunc_eq_eval i k hij r a b budget p₀ (by omega)
        · simp only [hs, ↓reduceIte] at hbits ⊢
          exact run_simTrunc_eq_eval i k hij r a b budget p₁ (by omega)
      · have hxk : embedShift i j a b r k = r k := by simp [embedShift, hki, hkj]
        simp only [hki, hkj, ↓reduceIte, hxk]
        simp only [hki, hkj, ↓reduceIte, zero_add, hxk] at hbits
        split_ifs with hs
        · simp only [hs, ↓reduceIte] at hbits
          exact run_simTrunc_eq_eval i j hij r a b (budget + 1) p₁ hbits
        · simp only [hs] at hbits
          exact run_simTrunc_eq_eval i j hij r a b (budget + 1) p₀ hbits

private theorem ennr_tsum_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → α → ENNReal) :
    ∑' a : α, ∑ i ∈ s, f i a = ∑ i ∈ s, ∑' a : α, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, tsum_add, ih]

/-- **Phillips–Verbin–Zhang multiparty symmetrization** (`prop:2party-multiparty`,
`ff-rank.tex:924`, Appendix B `ff-rank.tex:6011`): for any finite Abelian group `(X, +)`,
partial Boolean function `f : X → Option Bool`, and `t ≥ 2`,
`R_{1/6}(F_t) ≥ (1/12) * t * R_{1/3}(F_2)`, stated cleanly in `ℕ∞` as
`t * R_{1/3}(F_2) ≤ 12 * R_{1/6}(F_t)`. -/
theorem twelve_mul_nihRcc_ge {X : Type*} [AddCommGroup X] [Finite X]
    (f : X → Option Bool) {t : ℕ} (ht : 2 ≤ t) :
    (t : ℕ∞) * rcc (1 / 3) (fun a b : X ↦ f (a + b)) ≤
      12 * nihRcc (1 / 6) (fun x : Fin t → X ↦ f (∑ k : Fin t, x k)) := by
  classical
  let := Fintype.ofFinite X
  let F2 : X → X → Option Bool := fun a b ↦ f (a + b)
  let Ft : (Fin t → X) → Option Bool := fun x ↦ f (∑ k : Fin t, x k)
  cases htop : nihRcc (1 / 6) Ft using ENat.recTopCoe with
  | top =>
    rw [ENat.mul_top (by norm_num)]
    exact le_top
  | coe c =>
    obtain ⟨μ, hsol, hcost⟩ := RandomizedCost.ecomplexity_le_iff.mp htop.le
    let B : ℕ := (12 * c) / t
    let ZeroSum := {r : Fin t → X // ∑ k : Fin t, r k = 0}
    let DPair := {ij : Fin t × Fin t // ij.1 ≠ ij.2}
    have hZS_ne : Nonempty ZeroSum := ⟨⟨fun _ ↦ 0, by simp⟩⟩
    have hDP_ne : Nonempty DPair :=
      ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩⟩
    let unifZS : PMF ZeroSum := PMF.uniformOfFintype ZeroSum
    let unifDP : PMF DPair := PMF.uniformOfFintype DPair
    let ν : PublicCoin X X Bool :=
      μ.bind fun p ↦
        unifDP.bind fun ij ↦
          unifZS.map fun r ↦ simTrunc ij.1.1 ij.1.2 ij.2 r.1 B p
    have hν_depth : ν.depth ≤ B := by
      refine PublicCoin.depth_le_iff.mpr fun q hq ↦ ?_
      obtain ⟨p, _, hq1⟩ := (PMF.mem_support_bind_iff _ _ _).mp hq
      obtain ⟨ij, _, hq2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hq1
      obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq2
      exact_mod_cast depth_simTrunc_le ij.1.1 ij.1.2 ij.2 r.1 B p
    have hDP_card : Fintype.card DPair = t * (t - 1) := by
      have hcard : Fintype.card DPair =
          (Finset.univ.filter fun ij : Fin t × Fin t ↦ ¬ij.1 = ij.2).card := by
        rw [Fintype.card_subtype]
      rw [hcard]
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin t × Fin t)))
        (fun ij : Fin t × Fin t ↦ ij.1 = ij.2)
      have heq_card : (Finset.univ.filter fun ij : Fin t × Fin t ↦ ij.1 = ij.2).card = t := by
        have hbij : (Finset.univ.filter fun ij : Fin t × Fin t ↦ ij.1 = ij.2).card =
            (Finset.univ : Finset (Fin t)).card :=
          Finset.card_bij (fun ij _ ↦ ij.1) (fun _ _ ↦ Finset.mem_univ _)
            (fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
              exact Prod.ext heq (h₁.symm.trans (heq.trans h₂)))
            (fun a _ ↦ ⟨(a, a), by simp, rfl⟩)
        simpa using hbij
      have hprod : (Finset.univ : Finset (Fin t × Fin t)).card = t * t := by simp
      rw [heq_card, hprod] at htot
      have hmul : t * (t - 1) + t = t * t := by
        have : t - 1 + 1 = t := by omega
        calc t * (t - 1) + t = t * (t - 1 + 1) := by ring
          _ = t * t := by rw [this]
      omega
    have hν_sol : ν.Solves (1 / 3) (partialRel F2) Set.univ Set.univ := by
      rw [publicCoin_solves_partialRel_iff (by norm_num)]
      intro a b z hF2
      let SumEq := {x : Fin t → X // ∑ k : Fin t, x k = a + b}
      let embedEquiv (ij : DPair) : ZeroSum ≃ SumEq :=
        { toFun := fun r ↦
            ⟨embedShift ij.1.1 ij.1.2 a b r.1, by
              simp only [embedShift, Finset.sum_add_distrib, r.2, zero_add]
              rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
              simp⟩
          invFun := fun x ↦
            ⟨fun k ↦ x.1 k - (if k = ij.1.1 then a else 0) - (if k = ij.1.2 then b else 0), by
              simp only [Finset.sum_sub_distrib, x.2, Finset.sum_ite_eq', Finset.mem_univ,
                ↓reduceIte]
              abel⟩
          left_inv := fun r ↦ by
            apply Subtype.ext; ext k; simp only [embedShift]; abel
          right_inv := fun x ↦ by
            apply Subtype.ext; ext k; simp only [embedShift]; abel }
      have hcard_eq : Fintype.card ZeroSum = Fintype.card SumEq :=
        Fintype.card_congr (embedEquiv (Classical.arbitrary DPair))
      have hZS_pos : (0 : ℝ) < Fintype.card ZeroSum := by
        exact_mod_cast Fintype.card_pos (α := ZeroSum)
      have hDP_pos : (0 : ℝ) < Fintype.card DPair := by
        exact_mod_cast Fintype.card_pos (α := DPair)
      -- Decompose the failure event into (1) `p` errs on `x` OR (2) `i,j` exceed budget `B`.
      let Eerr : Set (Protocol X X Bool) := {q | q.run a b ≠ z}
      have hprob_eq :
          (ν.toOuterMeasure Eerr).toReal =
          ((Fintype.card DPair : ℝ) * (Fintype.card ZeroSum : ℝ))⁻¹ *
            ∑ ij : DPair, ∑ r : ZeroSum,
              (μ.toOuterMeasure
                {p | (simTrunc ij.1.1 ij.1.2 ij.2 r.1 B p).run a b ≠ z}).toReal := by
        have hstep1 :
            ν.toOuterMeasure Eerr =
            ∑' p : NIHProtocol t X Bool, μ p *
              ∑ ij : DPair, (Fintype.card DPair : ENNReal)⁻¹ *
                ∑ r : ZeroSum, (Fintype.card ZeroSum : ENNReal)⁻¹ *
                  if (simTrunc ij.1.1 ij.1.2 ij.2 r.1 B p).run a b ≠ z then
                    (1 : ENNReal) else 0 := by
          rw [PMF.toOuterMeasure_bind_apply]
          refine tsum_congr fun p ↦ ?_
          congr 1
          rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
          refine Finset.sum_congr rfl fun ij _ ↦ ?_
          simp only [unifDP, PMF.uniformOfFintype_apply]
          congr 1
          rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [unifZS, Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq, Eerr,
            PMF.uniformOfFintype_apply]
          split_ifs <;> simp
        -- Swap finite sums outside `∑' p` using `ennr_tsum_finset_sum`.
        have hswap :
            (∑' p : NIHProtocol t X Bool, μ p *
              ∑ ij : DPair, (Fintype.card DPair : ENNReal)⁻¹ *
                ∑ r : ZeroSum, (Fintype.card ZeroSum : ENNReal)⁻¹ *
                  if (simTrunc ij.1.1 ij.1.2 ij.2 r.1 B p).run a b ≠ z then
                    (1 : ENNReal) else 0) =
            ((Fintype.card DPair : ENNReal) * (Fintype.card ZeroSum : ENNReal))⁻¹ *
              ∑ ij : DPair, ∑ r : ZeroSum,
                μ.toOuterMeasure {p | (simTrunc ij.1.1 ij.1.2 ij.2 r.1 B p).run a b ≠ z} := by
          have hinner (p : NIHProtocol t X Bool) :
              μ p * (∑ ij : DPair, (Fintype.card DPair : ENNReal)⁻¹ *
                ∑ r : ZeroSum, (Fintype.card ZeroSum : ENNReal)⁻¹ *
                  if (simTrunc ij.1.1 ij.1.2 ij.2 r.1 B p).run a b ≠ z then
                    (1 : ENNReal) else 0) =
              ((Fintype.card DPair : ENNReal) * (Fintype.card ZeroSum : ENNReal))⁻¹ *
                ∑ ij : DPair, ∑ r : ZeroSum,
                  ({p : NIHProtocol t X Bool |
                    (simTrunc ij.1.1 ij.1.2 ij.2 r.1 B p).run a b ≠ z} : Set _).indicator μ p := by
            rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
              (Or.inl (ENNReal.natCast_ne_top _))]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ij _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [Set.indicator_apply, Set.mem_ofPred_eq]
            split_ifs <;> ring
          simp_rw [hinner, ENNReal.tsum_mul_left, ennr_tsum_finset_sum, PMF.toOuterMeasure_apply]
        rw [hstep1, hswap, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul,
          ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_sum]
        · congr 1
          refine Finset.sum_congr rfl fun ij _ ↦ ?_
          rw [ENNReal.toReal_sum (fun r _ ↦ PMF.toOuterMeasure_ne_top _ _)]
        · intro ij _
          exact ENNReal.sum_ne_top.mpr fun r _ ↦ PMF.toOuterMeasure_ne_top _ _
      rw [hprob_eq]
      -- Bound each term by `Pr[p errs on x] + Pr[p exceeds B on (x, ij)]`.
      have hterm_le (ij : DPair) (r : ZeroSum) :
          (μ.toOuterMeasure {p | (simTrunc ij.1.1 ij.1.2 ij.2 r.1 B p).run a b ≠ z}).toReal ≤
          (μ.toOuterMeasure {p | p.eval (embedShift ij.1.1 ij.1.2 a b r.1) ≠ z}).toReal +
          (μ.toOuterMeasure {p | B < p.partyBits (embedShift ij.1.1 ij.1.2 a b r.1) ij.1.1 +
            p.partyBits (embedShift ij.1.1 ij.1.2 a b r.1) ij.1.2}).toReal := by
        have hsub :
            {p : NIHProtocol t X Bool | (simTrunc ij.1.1 ij.1.2 ij.2 r.1 B p).run a b ≠ z} ⊆
            {p : NIHProtocol t X Bool | p.eval (embedShift ij.1.1 ij.1.2 a b r.1) ≠ z} ∪
            {p : NIHProtocol t X Bool | B < p.partyBits (embedShift ij.1.1 ij.1.2 a b r.1) ij.1.1 +
              p.partyBits (embedShift ij.1.1 ij.1.2 a b r.1) ij.1.2} := by
          intro p hp
          by_cases hle : p.partyBits (embedShift ij.1.1 ij.1.2 a b r.1) ij.1.1 +
              p.partyBits (embedShift ij.1.1 ij.1.2 a b r.1) ij.1.2 ≤ B
          · left
            simpa [run_simTrunc_eq_eval ij.1.1 ij.1.2 ij.2 r.1 a b B p hle] using hp
          · right; exact lt_of_not_ge hle
        have hle' :
            μ.toOuterMeasure {p | (simTrunc ij.1.1 ij.1.2 ij.2 r.1 B p).run a b ≠ z} ≤
            μ.toOuterMeasure {p | p.eval (embedShift ij.1.1 ij.1.2 a b r.1) ≠ z} +
            μ.toOuterMeasure {p | B < p.partyBits (embedShift ij.1.1 ij.1.2 a b r.1) ij.1.1 +
              p.partyBits (embedShift ij.1.1 ij.1.2 a b r.1) ij.1.2} := by
          rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
            ← tsum_add]
          refine tsum_le_tsum fun p ↦ ?_
          simp only [Set.indicator_apply]
          split_ifs with h1 h2 h3 h3
          · exact le_add_of_le_left le_rfl
          · exact le_add_of_le_left le_rfl
          · exact le_add_of_le_right le_rfl
          · exfalso
            rcases hsub h1 with h1a | h1b
            · exact h2 h1a
            · exact h3 h1b
          · exact bot_le
          · exact bot_le
          · exact bot_le
          · exact bot_le
        have hfin : (μ.toOuterMeasure
              {p | p.eval (embedShift ij.1.1 ij.1.2 a b r.1) ≠ z} +
            μ.toOuterMeasure {p | B < p.partyBits (embedShift ij.1.1 ij.1.2 a b r.1) ij.1.1 +
              p.partyBits (embedShift ij.1.1 ij.1.2 a b r.1) ij.1.2}) ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, PMF.toOuterMeasure_ne_top _ _⟩
        calc (μ.toOuterMeasure {p | (simTrunc ij.1.1 ij.1.2 ij.2 r.1 B p).run a b ≠ z}).toReal
            ≤ (μ.toOuterMeasure {p | p.eval (embedShift ij.1.1 ij.1.2 a b r.1) ≠ z} +
                μ.toOuterMeasure {p | B < p.partyBits (embedShift ij.1.1 ij.1.2 a b r.1) ij.1.1 +
                  p.partyBits (embedShift ij.1.1 ij.1.2 a b r.1) ij.1.2}).toReal :=
              ENNReal.toReal_mono hfin hle'
          _ = _ := ENNReal.toReal_add
              (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)
      have herr_le (ij : DPair) (r : ZeroSum) :
          (μ.toOuterMeasure {p | p.eval (embedShift ij.1.1 ij.1.2 a b r.1) ≠ z}).toReal ≤
            1 / 6 := by
        have hFt_eq : Ft (embedShift ij.1.1 ij.1.2 a b r.1) = some z := by
          have hsum : ∑ k : Fin t, embedShift ij.1.1 ij.1.2 a b r.1 k = a + b :=
            (embedEquiv ij r).2
          simpa [Ft, hsum] using hF2
        exact (nih_solves_partialRel_iff (by norm_num)).mp hsol _ z hFt_eq
      -- Bound the average budget-exceedance probability by `1 / 6` via Markov's inequality.
      have hmarkov :
          ((Fintype.card DPair : ℝ) * (Fintype.card ZeroSum : ℝ))⁻¹ *
            ∑ ij : DPair, ∑ r : ZeroSum,
              (μ.toOuterMeasure {p | B < p.partyBits (embedShift ij.1.1 ij.1.2 a b r.1) ij.1.1 +
                p.partyBits (embedShift ij.1.1 ij.1.2 a b r.1) ij.1.2}).toReal ≤ 1 / 6 := by
        have hreindex (ij : DPair) :
            ∑ r : ZeroSum,
              (μ.toOuterMeasure {p | B < p.partyBits (embedShift ij.1.1 ij.1.2 a b r.1) ij.1.1 +
                p.partyBits (embedShift ij.1.1 ij.1.2 a b r.1) ij.1.2}).toReal =
            ∑ x : SumEq,
              (μ.toOuterMeasure {p | B < p.partyBits x.1 ij.1.1 + p.partyBits x.1 ij.1.2}).toReal :=
          Fintype.sum_equiv (embedEquiv ij) _ _ (fun _ ↦ rfl)
        simp_rw [hreindex]
        rw [Finset.sum_comm]
        -- For each fixed `x : SumEq`, bound `∑ ij, Pr[p.partyBits x i + p.partyBits x j > B]`.
        have hper_x (x : SumEq) :
            ∑ ij : DPair,
              (μ.toOuterMeasure {p | B < p.partyBits x.1 ij.1.1 + p.partyBits x.1 ij.1.2}).toReal ≤
            (Fintype.card DPair : ℝ) / 6 := by
          have hind_le (ij : DPair) :
              ((B + 1 : ℕ) : ENNReal) *
                μ.toOuterMeasure {p | B < p.partyBits x.1 ij.1.1 + p.partyBits x.1 ij.1.2} ≤
              ∑' p : NIHProtocol t X Bool,
                μ p * ((p.partyBits x.1 ij.1.1 + p.partyBits x.1 ij.1.2 : ℕ) : ENNReal) := by
            rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
            refine tsum_le_tsum fun p ↦ ?_
            simp only [Set.indicator_apply, Set.mem_ofPred_eq]
            split_ifs with hgt
            · rw [mul_comm]
              exact mul_le_mul_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)) (μ p)
            · simp
          have hsum_enn :
              ((B + 1 : ℕ) : ENNReal) *
                ∑ ij : DPair,
                  μ.toOuterMeasure {p | B < p.partyBits x.1 ij.1.1 + p.partyBits x.1 ij.1.2} ≤
              ((2 * (t - 1) * c : ℕ) : ENNReal) := by
            rw [Finset.mul_sum]
            calc ∑ ij : DPair, ((B + 1 : ℕ) : ENNReal) *
                    μ.toOuterMeasure {p | B < p.partyBits x.1 ij.1.1 + p.partyBits x.1 ij.1.2}
                ≤ ∑ ij : DPair, ∑' p : NIHProtocol t X Bool,
                    μ p * ((p.partyBits x.1 ij.1.1 + p.partyBits x.1 ij.1.2 : ℕ) : ENNReal) :=
                  Finset.sum_le_sum fun ij _ ↦ hind_le ij
              _ = ∑' p : NIHProtocol t X Bool,
                    μ p * ∑ ij : DPair,
                      ((p.partyBits x.1 ij.1.1 + p.partyBits x.1 ij.1.2 : ℕ) : ENNReal) := by
                  rw [← ennr_tsum_finset_sum]
                  refine tsum_congr fun p ↦ (Finset.mul_sum _ _ _).symm
              _ ≤ ∑' p : NIHProtocol t X Bool, μ p * ((2 * (t - 1) * c : ℕ) : ENNReal) := by
                  refine tsum_le_tsum fun p ↦ ?_
                  by_cases hp : p ∈ μ.support
                  · have hp_depth : p.depth ≤ c := by
                      exact_mod_cast (PMF.le_maxCost hp).trans hcost
                    have hsum_dp :
                        ∑ ij : DPair, (p.partyBits x.1 ij.1.1 + p.partyBits x.1 ij.1.2) =
                        2 * (t - 1) * ∑ k : Fin t, p.partyBits x.1 k := by
                      rw [Finset.sum_add_distrib]
                      have hfirst : ∑ ij : DPair, p.partyBits x.1 ij.1.1 =
                          (t - 1) * ∑ k : Fin t, p.partyBits x.1 k := by
                        have hsub : ∑ ij : DPair, p.partyBits x.1 ij.1.1 =
                            ∑ i : Fin t, ∑ _j ∈ Finset.univ.erase i, p.partyBits x.1 i := by
                          let eDP : DPair ≃
                              Σ i : Fin t, {j : Fin t // j ∈ Finset.univ.erase i} :=
                            { toFun := fun ij ↦ ⟨ij.1.1, ⟨ij.1.2,
                                Finset.mem_erase.mpr ⟨ij.2.symm, Finset.mem_univ _⟩⟩⟩
                              invFun := fun s ↦ ⟨(s.1, s.2.1),
                                (Finset.mem_erase.mp s.2.2).1.symm⟩
                              left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
                              right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
                          rw [Fintype.sum_equiv eDP (fun ij ↦ p.partyBits x.1 ij.1.1)
                            (fun s ↦ p.partyBits x.1 s.1) (fun _ ↦ rfl), Fintype.sum_sigma]
                          refine Finset.sum_congr rfl fun i _ ↦ ?_
                          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe]
                        rw [hsub]
                        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                          Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.mul_sum]
                      have hsecond : ∑ ij : DPair, p.partyBits x.1 ij.1.2 =
                          ∑ ij : DPair, p.partyBits x.1 ij.1.1 := by
                        let sw : DPair ≃ DPair :=
                          { toFun := fun ij ↦ ⟨(ij.1.2, ij.1.1), ij.2.symm⟩
                            invFun := fun ij ↦ ⟨(ij.1.2, ij.1.1), ij.2.symm⟩
                            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
                            right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
                        exact Fintype.sum_equiv sw _ _ (fun _ ↦ rfl)
                      rw [hsecond, hfirst]; ring
                    have hle_nat :
                        ∑ ij : DPair, (p.partyBits x.1 ij.1.1 + p.partyBits x.1 ij.1.2) ≤
                        2 * (t - 1) * c := by
                      rw [hsum_dp]
                      exact Nat.mul_le_mul_left _ ((p.sum_partyBits_le_depth x.1).trans hp_depth)
                    have hle_enn :
                        (∑ ij : DPair,
                          ((p.partyBits x.1 ij.1.1 + p.partyBits x.1 ij.1.2 : ℕ) : ENNReal)) ≤
                        ((2 * (t - 1) * c : ℕ) : ENNReal) := by
                      rw [← Nat.cast_sum]; exact_mod_cast hle_nat
                    gcongr
                  · have h0 : μ p = 0 := (PMF.apply_eq_zero_iff μ p).mpr hp
                    simp [h0]
              _ = ((2 * (t - 1) * c : ℕ) : ENNReal) := by
                  rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
          have hreal := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hsum_enn
          rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
            ENNReal.toReal_sum (fun ij _ ↦ PMF.toOuterMeasure_ne_top _ _)] at hreal
          have hB1 : (12 * c : ℝ) < (t : ℝ) * ((B + 1 : ℕ) : ℝ) := by
            have hnat : 12 * c < t * (B + 1) := by
              have hdm := Nat.div_add_mod (12 * c) t
              have hmod : (12 * c) % t < t := Nat.mod_lt _ (by omega)
              dsimp only [B]; nlinarith
            exact_mod_cast hnat
          have hBpos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
          have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
          have h1 : (∑ ij : DPair,
              (μ.toOuterMeasure {p | B < p.partyBits x.1 ij.1.1 +
                p.partyBits x.1 ij.1.2}).toReal) ≤
              ((2 * (t - 1) * c : ℕ) : ℝ) / ((B + 1 : ℕ) : ℝ) := by
            rw [le_div_iff₀ hBpos]; linarith
          refine h1.trans ?_
          rw [hDP_card, div_le_div_iff₀ hBpos (by norm_num)]
          have hcast : ((2 * (t - 1) * c : ℕ) : ℝ) * 6 = ((t - 1 : ℕ) : ℝ) * (12 * c : ℝ) := by
            push_cast; ring
          have hcast2 : ((t * (t - 1) : ℕ) : ℝ) * ((B + 1 : ℕ) : ℝ) =
              ((t - 1 : ℕ) : ℝ) * ((t : ℝ) * ((B + 1 : ℕ) : ℝ)) := by
            push_cast; ring
          rw [hcast, hcast2]
          exact mul_le_mul_of_nonneg_left hB1.le (Nat.cast_nonneg _)
        calc ((Fintype.card DPair : ℝ) * (Fintype.card ZeroSum : ℝ))⁻¹ *
              ∑ x : SumEq, ∑ ij : DPair,
                (μ.toOuterMeasure {p | B < p.partyBits x.1 ij.1.1 +
                  p.partyBits x.1 ij.1.2}).toReal
            ≤ ((Fintype.card DPair : ℝ) * (Fintype.card ZeroSum : ℝ))⁻¹ *
              ∑ _x : SumEq, (Fintype.card DPair : ℝ) / 6 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hper_x x)
                (by positivity)
          _ = 1 / 6 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hcard_eq]
              field_simp [hDP_pos.ne', hZS_pos.ne']
      calc ((Fintype.card DPair : ℝ) * (Fintype.card ZeroSum : ℝ))⁻¹ *
            ∑ ij : DPair, ∑ r : ZeroSum,
              (μ.toOuterMeasure {p | (simTrunc ij.1.1 ij.1.2 ij.2 r.1 B p).run a b ≠ z}).toReal
          ≤ ((Fintype.card DPair : ℝ) * (Fintype.card ZeroSum : ℝ))⁻¹ *
            ∑ ij : DPair, ∑ r : ZeroSum,
              ((μ.toOuterMeasure {p | p.eval (embedShift ij.1.1 ij.1.2 a b r.1) ≠ z}).toReal +
               (μ.toOuterMeasure {p | B < p.partyBits (embedShift ij.1.1 ij.1.2 a b r.1) ij.1.1 +
                 p.partyBits (embedShift ij.1.1 ij.1.2 a b r.1) ij.1.2}).toReal) := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun ij _ ↦ Finset.sum_le_sum fun r _ ↦ hterm_le ij r)
              (by positivity)
        _ = ((Fintype.card DPair : ℝ) * (Fintype.card ZeroSum : ℝ))⁻¹ *
              (∑ ij : DPair, ∑ r : ZeroSum,
                (μ.toOuterMeasure {p | p.eval (embedShift ij.1.1 ij.1.2 a b r.1) ≠ z}).toReal) +
            ((Fintype.card DPair : ℝ) * (Fintype.card ZeroSum : ℝ))⁻¹ *
              (∑ ij : DPair, ∑ r : ZeroSum,
                (μ.toOuterMeasure {p | B < p.partyBits (embedShift ij.1.1 ij.1.2 a b r.1) ij.1.1 +
                  p.partyBits (embedShift ij.1.1 ij.1.2 a b r.1) ij.1.2}).toReal) := by
            simp_rw [Finset.sum_add_distrib]; ring
        _ ≤ 1 / 6 + 1 / 6 := by
            have h1 : ((Fintype.card DPair : ℝ) * (Fintype.card ZeroSum : ℝ))⁻¹ *
                (∑ ij : DPair, ∑ r : ZeroSum,
                  (μ.toOuterMeasure {p | p.eval (embedShift ij.1.1 ij.1.2 a b r.1) ≠ z}).toReal) ≤
                1 / 6 := by
              calc _ ≤ ((Fintype.card DPair : ℝ) * (Fintype.card ZeroSum : ℝ))⁻¹ *
                    ∑ _ij : DPair, ∑ _r : ZeroSum, (1 / 6 : ℝ) :=
                    mul_le_mul_of_nonneg_left
                      (Finset.sum_le_sum fun ij _ ↦ Finset.sum_le_sum fun r _ ↦ herr_le ij r)
                      (by positivity)
                _ = 1 / 6 := by
                    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                    field_simp [hDP_pos.ne', hZS_pos.ne']
            linarith
        _ = 1 / 3 := by norm_num
    have hrcc_le : rcc (1 / 3) F2 ≤ B := (rcc_le_depth hν_sol).trans hν_depth
    calc (t : ℕ∞) * rcc (1 / 3) F2
        ≤ (t : ℕ∞) * (B : ℕ∞) := mul_le_mul_right hrcc_le (t : ℕ∞)
      _ = ((t * B : ℕ) : ℕ∞) := by norm_cast
      _ ≤ ((12 * c : ℕ) : ℕ∞) := by exact_mod_cast Nat.mul_div_le (12 * c) t
      _ = 12 * (c : ℕ∞) := by norm_cast

/-- Constant-error (`1 / 3`) multiparty symmetrization corollary:
`t * R_{1/3}(F_2) ≤ 384 * R_{1/3}(F_t)`. -/
theorem nihRcc_one_third_ge {X : Type*} [AddCommGroup X] [Finite X]
    (f : X → Option Bool) {t : ℕ} (ht : 2 ≤ t) :
    (t : ℕ∞) * rcc (1 / 3) (fun a b : X ↦ f (a + b)) ≤
      384 * nihRcc (1 / 3) (fun x : Fin t → X ↦ f (∑ k : Fin t, x k)) := by
  have h1 := twelve_mul_nihRcc_ge f ht
  have h2 := nihRcc_one_sixth_le_thirtytwo_mul_one_third (fun x : Fin t → X ↦ f (∑ k : Fin t, x k))
  calc (t : ℕ∞) * rcc (1 / 3) (fun a b : X ↦ f (a + b))
      ≤ 12 * nihRcc (1 / 6) (fun x : Fin t → X ↦ f (∑ k : Fin t, x k)) := h1
    _ ≤ 12 * (32 * nihRcc (1 / 3) (fun x : Fin t → X ↦ f (∑ k : Fin t, x k))) :=
        mul_le_mul_right h2 12
    _ = 384 * nihRcc (1 / 3) (fun x : Fin t → X ↦ f (∑ k : Fin t, x k)) := by
        rw [← mul_assoc]; norm_num

end NIHModel

/-! ### Bilinear query complexity model (`BLQ`, Section 1.6) -/

section BLQModel

/-- An adaptive deterministic bilinear query decision tree on `Matrix (Fin n) (Fin m) F`
(`ff-rank.tex:1003-1019`). Each internal node queries `uᵀ A v ∈ F` for vectors `u ∈ F^n`,
`v ∈ F^m` and branches on the field-element answer. -/
inductive BLQTree (F : Type*) (n m : ℕ) (Z : Type*) where
  /-- Terminate and output `z`. -/
  | output (z : Z) : BLQTree F n m Z
  /-- Query `uᵀ A v` and branch on the answer in `F`. -/
  | query (u : Fin n → F) (v : Fin m → F) (next : F → BLQTree F n m Z) : BLQTree F n m Z

namespace BLQTree

variable {F Z : Type*} {n m : ℕ}

/-- Evaluate a bilinear query decision tree on matrix `A`. -/
@[expose] def eval [Semiring F] : BLQTree F n m Z → Matrix (Fin n) (Fin m) F → Z
  | output z, _ => z
  | query u v next, A => (next (dotProduct u (A *ᵥ v))).eval A

/-- Worst-case number of bilinear queries made by `T`. -/
@[expose] def depth [Fintype F] : BLQTree F n m Z → ℕ
  | output _ => 0
  | query _ _ next => (Finset.univ.sup fun a : F ↦ (next a).depth) + 1

/-- Construct a nonadaptive bilinear query tree making `k` queries `(u i, v i)` and applying `g`
to the tuple of answers. -/
def ofQueries : {k : ℕ} → (Fin k → Fin n → F) → (Fin k → Fin m → F) →
    ((Fin k → F) → Z) → BLQTree F n m Z
  | 0, _, _, g => output (g Fin.elim0)
  | _ + 1, us, vs, g =>
      query (us 0) (vs 0) fun a ↦
        ofQueries (fun i ↦ us i.succ) (fun i ↦ vs i.succ) (fun as ↦ g (Fin.cons a as))

/-- Evaluation semantics of `BLQTree.ofQueries`. -/
theorem eval_ofQueries [Semiring F] : ∀ {k : ℕ} (us : Fin k → Fin n → F)
    (vs : Fin k → Fin m → F) (g : (Fin k → F) → Z) (A : Matrix (Fin n) (Fin m) F),
    (ofQueries us vs g).eval A = g (fun i ↦ dotProduct (us i) (A *ᵥ vs i))
  | 0, _, _, g, _ => by
    simp only [ofQueries, eval]; congr 1; ext i; exact Fin.elim0 i
  | _ + 1, us, vs, g, A => by
    simp only [ofQueries, eval, eval_ofQueries]
    congr 1; ext i; refine Fin.cases rfl (fun _ ↦ rfl) i

/-- Depth of `BLQTree.ofQueries` equals the number of queries `k`. -/
theorem depth_ofQueries [Fintype F] [Nonempty F] : ∀ {k : ℕ} (us : Fin k → Fin n → F)
    (vs : Fin k → Fin m → F) (g : (Fin k → F) → Z),
    (ofQueries us vs g).depth = k
  | 0, _, _, _ => rfl
  | k + 1, us, vs, g => by
    simp only [ofQueries, depth, depth_ofQueries]
    have hsup : (Finset.univ.sup fun _ : F ↦ k) = k := by
      apply le_antisymm
      · exact Finset.sup_le fun _ _ ↦ le_rfl
      · exact Finset.le_sup (f := fun _ : F ↦ k) (Finset.mem_univ (Classical.arbitrary F))
    rw [hsup]

/-- `Cslib.RandomizedCost` instance for bilinear query trees over `Matrix (Fin n) (Fin m) F`. -/
@[expose] def randomizedCost (F : Type*) [Semiring F] [Fintype F] (n m : ℕ) (Z : Type*) :
    RandomizedCost (BLQTree F n m Z) (Matrix (Fin n) (Fin m) F) Z where
  eval := BLQTree.eval
  cost := BLQTree.depth

end BLQTree

/-- Partial-function correctness relation for a matrix function
`f : Matrix (Fin n) (Fin m) F → Option Bool`. -/
@[expose] def blqPartialRel {F : Type*} {n m : ℕ} (f : Matrix (Fin n) (Fin m) F → Option Bool)
    (A : Matrix (Fin n) (Fin m) F) (b : Bool) : Prop :=
  ∀ b₀, f A = some b₀ → b = b₀

/-- `ε`-error randomized bilinear query complexity `BLQ_ε(f)` (`ff-rank.tex:1015`). -/
@[expose] noncomputable def blq {F : Type*} [Semiring F] [Fintype F] {n m : ℕ} (ε : ℝ)
    (f : Matrix (Fin n) (Fin m) F → Option Bool) : ℕ∞ :=
  (BLQTree.randomizedCost F n m Bool).ecomplexity ε (blqPartialRel f) Set.univ

/-- Simplified error criterion for a randomized bilinear query algorithm solving `f`. -/
theorem blq_solves_partialRel_iff {F : Type*} [Semiring F] [Fintype F] {n m : ℕ}
    {μ : PMF (BLQTree F n m Bool)} {ε : ℝ} (hε : 0 ≤ ε)
    {f : Matrix (Fin n) (Fin m) F → Option Bool} :
    (BLQTree.randomizedCost F n m Bool).Solves μ ε (blqPartialRel f) Set.univ ↔
      ∀ A b, f A = some b → (μ.toOuterMeasure {T | T.eval A ≠ b}).toReal ≤ ε := by
  constructor
  · intro h A b hf
    have hA := h A trivial
    have hset : {T : BLQTree F n m Bool | ¬blqPartialRel f A (T.eval A)} =
        {T : BLQTree F n m Bool | T.eval A ≠ b} := by
      ext T; simp [blqPartialRel, hf]
    simpa [RandomizedCost.errorProb, PMF.errorProb, BLQTree.randomizedCost, hset] using hA
  · intro h A _
    cases hf : f A with
    | none =>
      have hset : {T : BLQTree F n m Bool | ¬blqPartialRel f A (T.eval A)} = ∅ := by
        ext T; simp [blqPartialRel, hf]
      simpa [RandomizedCost.errorProb, PMF.errorProb, BLQTree.randomizedCost, hset] using hε
    | some b =>
      have hset : {T : BLQTree F n m Bool | ¬blqPartialRel f A (T.eval A)} =
          {T : BLQTree F n m Bool | T.eval A ≠ b} := by
        ext T; simp [blqPartialRel, hf]
      simpa [RandomizedCost.errorProb, PMF.errorProb, BLQTree.randomizedCost, hset] using h A b hf

private def aliceSendBits {X Y α Z : Type*} (f : X → α) (bits : α → ℕ → Bool) :
    (k : ℕ) → ((Fin k → Bool) → Protocol X Y Z) → Protocol X Y Z
  | 0, cont => cont Fin.elim0
  | k + 1, cont =>
      Protocol.alice (fun x ↦ bits (f x) k)
        (aliceSendBits f bits k fun bs ↦ cont (Fin.snoc bs false))
        (aliceSendBits f bits k fun bs ↦ cont (Fin.snoc bs true))

private theorem run_aliceSendBits {X Y α Z : Type*} (f : X → α) (bits : α → ℕ → Bool) :
    ∀ (k : ℕ) (cont : (Fin k → Bool) → Protocol X Y Z) (x : X) (y : Y),
      (aliceSendBits f bits k cont).run x y =
        (cont (fun i : Fin k ↦ bits (f x) i.1)).run x y
  | 0, cont, x, y => by
    simp only [aliceSendBits]; congr 2; ext i; exact Fin.elim0 i
  | k + 1, cont, x, y => by
    simp only [aliceSendBits, Protocol.run_alice]
    cases hb : bits (f x) k
    · simp only [run_aliceSendBits]
      have hfun : Fin.snoc (fun i : Fin k ↦ bits (f x) i.1) false =
          fun i : Fin (k + 1) ↦ bits (f x) i.1 := by
        ext i; refine Fin.lastCases (by simp [hb]) (fun _ ↦ by simp) i
      rw [hfun]; rfl
    · simp only [run_aliceSendBits]
      have hfun : Fin.snoc (fun i : Fin k ↦ bits (f x) i.1) true =
          fun i : Fin (k + 1) ↦ bits (f x) i.1 := by
        ext i; refine Fin.lastCases (by simp [hb]) (fun _ ↦ by simp) i
      rw [hfun]; rfl

private theorem depth_aliceSendBits_le {X Y α Z : Type*} (f : X → α) (bits : α → ℕ → Bool) :
    ∀ (k d : ℕ) (cont : (Fin k → Bool) → Protocol X Y Z),
      (∀ bs, (cont bs).depth ≤ d) → (aliceSendBits f bits k cont).depth ≤ k + d
  | 0, _, cont, hc => by simpa [aliceSendBits] using hc Fin.elim0
  | k + 1, d, cont, hc => by
    simp only [aliceSendBits, Protocol.depth]
    have h0 := depth_aliceSendBits_le f bits k d _ (fun bs ↦ hc (Fin.snoc bs false))
    have h1 := depth_aliceSendBits_le f bits k d _ (fun bs ↦ hc (Fin.snoc bs true))
    omega

private def bobSendBits {X Y α Z : Type*} (g : Y → α) (bits : α → ℕ → Bool) :
    (k : ℕ) → ((Fin k → Bool) → Protocol X Y Z) → Protocol X Y Z
  | 0, cont => cont Fin.elim0
  | k + 1, cont =>
      Protocol.bob (fun y ↦ bits (g y) k)
        (bobSendBits g bits k fun bs ↦ cont (Fin.snoc bs false))
        (bobSendBits g bits k fun bs ↦ cont (Fin.snoc bs true))

private theorem run_bobSendBits {X Y α Z : Type*} (g : Y → α) (bits : α → ℕ → Bool) :
    ∀ (k : ℕ) (cont : (Fin k → Bool) → Protocol X Y Z) (x : X) (y : Y),
      (bobSendBits g bits k cont).run x y =
        (cont (fun i : Fin k ↦ bits (g y) i.1)).run x y
  | 0, cont, x, y => by
    simp only [bobSendBits]; congr 2; ext i; exact Fin.elim0 i
  | k + 1, cont, x, y => by
    simp only [bobSendBits, Protocol.run_bob]
    cases hb : bits (g y) k
    · simp only [run_bobSendBits]
      have hfun : Fin.snoc (fun i : Fin k ↦ bits (g y) i.1) false =
          fun i : Fin (k + 1) ↦ bits (g y) i.1 := by
        ext i; refine Fin.lastCases (by simp [hb]) (fun _ ↦ by simp) i
      rw [hfun]; rfl
    · simp only [run_bobSendBits]
      have hfun : Fin.snoc (fun i : Fin k ↦ bits (g y) i.1) true =
          fun i : Fin (k + 1) ↦ bits (g y) i.1 := by
        ext i; refine Fin.lastCases (by simp [hb]) (fun _ ↦ by simp) i
      rw [hfun]; rfl

private theorem depth_bobSendBits_le {X Y α Z : Type*} (g : Y → α) (bits : α → ℕ → Bool) :
    ∀ (k d : ℕ) (cont : (Fin k → Bool) → Protocol X Y Z),
      (∀ bs, (cont bs).depth ≤ d) → (bobSendBits g bits k cont).depth ≤ k + d
  | 0, _, cont, hc => by simpa [bobSendBits] using hc Fin.elim0
  | k + 1, d, cont, hc => by
    simp only [bobSendBits, Protocol.depth]
    have h0 := depth_bobSendBits_le g bits k d _ (fun bs ↦ hc (Fin.snoc bs false))
    have h1 := depth_bobSendBits_le g bits k d _ (fun bs ↦ hc (Fin.snoc bs true))
    omega

/-- Simulate a bilinear query tree `T` on `A + B` by a two-party communication protocol exchanging
`2 ⌈log₂ |F|⌉` bits per query (`ff-rank.tex:1050-1059`). -/
noncomputable def BLQTree.toCommProtocol {F Z : Type*} [Field F] [Fintype F] {n m : ℕ} :
    BLQTree F n m Z → Protocol (Matrix (Fin n) (Fin m) F) (Matrix (Fin n) (Fin m) F) Z
  | output z => Protocol.output z
  | query u v next =>
      let e := Fintype.equivFin F
      let k := Nat.clog 2 (Fintype.card F)
      let bits : F → ℕ → Bool := fun a i ↦ (e a).1.testBit i
      let decode (bs : Fin k → Bool) : F :=
        if h : bitsToNat bs < Fintype.card F then e.symm ⟨bitsToNat bs, h⟩ else 0
      aliceSendBits (fun A : Matrix (Fin n) (Fin m) F ↦ dotProduct u (A *ᵥ v)) bits k fun bsA ↦
        bobSendBits (fun B : Matrix (Fin n) (Fin m) F ↦ dotProduct u (B *ᵥ v)) bits k fun bsB ↦
          (next (decode bsA + decode bsB)).toCommProtocol

theorem BLQTree.run_toCommProtocol {F Z : Type*} [Field F] [Fintype F] {n m : ℕ}
    (T : BLQTree F n m Z) (A B : Matrix (Fin n) (Fin m) F) :
    T.toCommProtocol.run A B = T.eval (A + B) := by
  induction T with
  | output z => rfl
  | query u v next ih =>
    simp only [toCommProtocol, run_aliceSendBits, run_bobSendBits, ih, eval]
    set e := Fintype.equivFin F
    set k := Nat.clog 2 (Fintype.card F)
    have hdec (a : F) :
        (if h : bitsToNat (fun i : Fin k ↦ (e a).1.testBit i.1) < Fintype.card F then
          e.symm ⟨bitsToNat (fun i : Fin k ↦ (e a).1.testBit i.1), h⟩ else 0) = a := by
      have hlt : (e a).1 < 2 ^ k := lt_of_lt_of_le (e a).2 (Nat.le_pow_clog one_lt_two _)
      have hb := bitsToNat_testBit k _ hlt
      simp only [hb, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    rw [hdec, hdec, Matrix.add_mulVec, dotProduct_add]

theorem BLQTree.depth_toCommProtocol_le {F Z : Type*} [Field F] [Fintype F] {n m : ℕ}
    (T : BLQTree F n m Z) :
    T.toCommProtocol.depth ≤ 2 * Nat.clog 2 (Fintype.card F) * T.depth := by
  induction T with
  | output z => simp [toCommProtocol, BLQTree.depth]
  | query u v next ih =>
    simp only [toCommProtocol, BLQTree.depth]
    set k := Nat.clog 2 (Fintype.card F)
    set s := Finset.univ.sup fun a : F ↦ (next a).depth
    have hmul : 2 * k * (s + 1) = k + (k + 2 * k * s) := by ring
    rw [hmul]
    refine depth_aliceSendBits_le _ _ k (k + 2 * k * s) _ fun bsA ↦
      depth_bobSendBits_le _ _ k (2 * k * s) _ fun bsB ↦ ?_
    refine (ih _).trans (Nat.mul_le_mul_left _ ?_)
    exact Finset.le_sup (f := fun a : F ↦ (next a).depth) (Finset.mem_univ _)

/-- **Communication-to-BLQ reduction** (`ff-rank.tex:1058`):
`R_ε(A, B ↦ f (A + B)) ≤ 2 ⌈log₂ |F|⌉ · BLQ_ε(f)`. -/
theorem rcc_le_two_mul_clog_mul_blq {F : Type*} [Field F] [Fintype F] {n m : ℕ}
    {ε : ℝ} (hε : 0 ≤ ε) (f : Matrix (Fin n) (Fin m) F → Option Bool) :
    rcc ε (fun A B : Matrix (Fin n) (Fin m) F ↦ f (A + B)) ≤
      (2 * Nat.clog 2 (Fintype.card F) : ℕ∞) * blq ε f := by
  cases htop : blq ε f using ENat.recTopCoe with
  | top =>
    have hpos : 0 < 2 * Nat.clog 2 (Fintype.card F) := by
      have hc : 1 < Fintype.card F := Fintype.one_lt_card
      have hlog : 0 < Nat.clog 2 (Fintype.card F) := Nat.clog_pos one_lt_two hc
      omega
    rw [ENat.mul_top (by exact_mod_cast hpos.ne')]
    exact le_top
  | coe c =>
    obtain ⟨μ, hsol, hcost⟩ := RandomizedCost.ecomplexity_le_iff.mp htop.le
    let μ' : PublicCoin (Matrix (Fin n) (Fin m) F) (Matrix (Fin n) (Fin m) F) Bool :=
      μ.map BLQTree.toCommProtocol
    have hsol' : μ'.Solves ε (partialRel (fun A B ↦ f (A + B))) Set.univ Set.univ := by
      rw [publicCoin_solves_partialRel_iff hε]
      intro A B b hF
      have hμ := (blq_solves_partialRel_iff hε).mp hsol (A + B) b hF
      have hpre : BLQTree.toCommProtocol ⁻¹' {p | p.run A B ≠ b} =
          {T : BLQTree F n m Bool | T.eval (A + B) ≠ b} := by
        ext T; simp [BLQTree.run_toCommProtocol]
      simpa [μ', PMF.toOuterMeasure_map_apply, hpre] using hμ
    have hdepth' : μ'.depth ≤ (2 * Nat.clog 2 (Fintype.card F) * c : ℕ) := by
      refine PublicCoin.depth_le_iff.mpr fun p hp ↦ ?_
      obtain ⟨T, hT, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
      have hTd : T.depth ≤ c := by exact_mod_cast (PMF.le_maxCost hT).trans hcost
      exact_mod_cast T.depth_toCommProtocol_le.trans (Nat.mul_le_mul_left _ hTd)
    calc rcc ε (fun A B ↦ f (A + B))
        ≤ μ'.depth := rcc_le_depth hsol'
      _ ≤ ((2 * Nat.clog 2 (Fintype.card F) * c : ℕ) : ℕ∞) := hdepth'
      _ = (2 * Nat.clog 2 (Fintype.card F) : ℕ∞) * (c : ℕ∞) := by norm_cast

/-- Any nonconstant partial Boolean matrix function has `BLQ_ε(f) ≥ 1` for `0 ≤ ε < 1/2`. -/
theorem one_le_blq_of_nonconst {F : Type*} [Semiring F] [Fintype F] {n m : ℕ}
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    {f : Matrix (Fin n) (Fin m) F → Option Bool}
    {A₀ A₁ : Matrix (Fin n) (Fin m) F} (h0 : f A₀ = some false) (h1 : f A₁ = some true) :
    1 ≤ blq ε f := by
  by_contra hlt
  have hle0 : blq ε f ≤ (0 : ℕ) := by
    have : blq ε f < 1 := lt_of_not_ge hlt
    exact Order.le_of_lt_add_one (by simpa using this)
  obtain ⟨μ, hsol, hcost⟩ := RandomizedCost.ecomplexity_le_iff.mp hle0
  have he0 := (blq_solves_partialRel_iff hε0).mp hsol A₀ false h0
  have he1 := (blq_solves_partialRel_iff hε0).mp hsol A₁ true h1
  have hconst (T : BLQTree F n m Bool) (hT : T ∈ μ.support) : T.eval A₀ = T.eval A₁ := by
    have hd : T.depth = 0 := by
      have : (T.depth : ℕ∞) ≤ 0 := (PMF.le_maxCost hT).trans hcost
      exact_mod_cast le_antisymm this bot_le
    cases T with
    | output z => rfl
    | query u v next => simp [BLQTree.depth] at hd
  have hcompl := PMF.toOuterMeasure_toReal_add_compl μ {T : BLQTree F n m Bool | T.eval A₀ ≠ false}
  have hge : (μ.toOuterMeasure ({T : BLQTree F n m Bool | T.eval A₀ ≠ false})ᶜ).toReal ≤
      (μ.toOuterMeasure {T : BLQTree F n m Bool | T.eval A₁ ≠ true}).toReal := by
    refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) ?_
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun T ↦ ?_
    by_cases hT : T ∈ μ.support
    · simp only [Set.indicator_apply, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
      have hc := hconst T hT
      split_ifs with hA0 hA1
      · exact le_rfl
      · exfalso; rw [← hc, hA0] at hA1; simp at hA1
      · exact bot_le
      · exact le_rfl
    · have hμ0 : μ T = 0 := (PMF.apply_eq_zero_iff μ T).mpr hT
      simp [Set.indicator_apply, hμ0]
  linarith

end BLQModel

end Papers.arxiv_2410_20094
