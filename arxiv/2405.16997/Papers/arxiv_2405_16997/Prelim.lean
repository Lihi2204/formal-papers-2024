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

public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.Reduce
public import Mathlib.Logic.Godel.GodelBetaFunction
public import PaperLib.Computability.TuringDegree.PostTheorem
public import TauCeti.Computability.Hierarchy.Basic
import Mathlib.Computability.PartrecCode
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One

/-!
# Preliminaries: Arithmetical Hierarchy and the Target Language IMP

This module formalizes Section 2 (`2prelim.tex`) of Jinwoo Kim, *"Program Synthesis is
$\Sigma_3^0$-Complete"* (`arXiv:2405.16997`), covering:
* Decision problems, decidability, recursive enumerability, and co-recursive enumerability
  (`def:problem`).
* Gödel's $\beta$-function lemma (`lem:beta`).
* The arithmetical hierarchy $\Sigma_n^0$, $\Pi_n^0$, $\Delta_n^0$, completeness (`def:ah`),
  and its computability characterization via oracles (`thm:ah`), recalled from
  `PaperLib.Computability.TuringDegree.PostTheorem`.
* The imperative target language `IMP` (`fig:gtgt`) syntax and its exact denumerable encodings
  and primitive-recursive constructors.

## Main definitions

* `Papers.arxiv_2405_16997.Problem`, `DecidableProblem`, `REProblem`, `CoREProblem`.
* `Papers.arxiv_2405_16997.godelBeta`: Gödel's $\beta$-function $\beta(a, b, i)$.
* `Papers.arxiv_2405_16997.InSigma`, `InPi`, `InDelta`, `SigmaHard`, `SigmaComplete`,
  `PiHard`, `PiComplete`.
* `Papers.arxiv_2405_16997.AExp`, `BExp`, `Stmt`: syntax of `IMP` (`fig:gtgt`).

## Main results

* `Papers.arxiv_2405_16997.godel_beta_lemma` (`lem:beta`).
* `Papers.arxiv_2405_16997.arithmetical_hierarchy_computability` (`thm:ah`).
* Primitive-recursive integer arithmetic and `IMP` syntax constructors.
-/

public section

open Encodable Denumerable PaperLib.Computability
open TauCeti.ArithmeticalHierarchy TauCeti.Oracle.Single

namespace Papers.arxiv_2405_16997

/-! ### Decision problems, Gödel's β-function, and the arithmetical hierarchy -/

/-- A decision problem over a primitive-codable input type `α` (`def:problem`). -/
abbrev Problem (α : Type*) := α → Prop

/-- A problem is decidable if its membership predicate is computable (`def:problem`). -/
abbrev DecidableProblem {α : Type*} [Primcodable α] (P : Problem α) : Prop :=
  ComputablePred P

/-- A problem is recursively enumerable (r.e.) if its membership predicate is r.e.
(`def:problem`). -/
abbrev REProblem {α : Type*} [Primcodable α] (P : Problem α) : Prop :=
  REPred P

/-- A problem is co-recursively enumerable (co-r.e.) if its complement is r.e. (`def:problem`). -/
abbrev CoREProblem {α : Type*} [Primcodable α] (P : Problem α) : Prop :=
  REPred (fun x ↦ ¬P x)

/-- Gödel's $\beta$-function $\beta(a, b, i) = a \bmod (1 + (i + 1) \cdot b)$ (`lem:beta`). -/
def godelBeta (a b i : ℕ) : ℕ :=
  Nat.beta (Nat.pair a b) i

/-- Explicit modulus formula for `godelBeta`. -/
theorem godelBeta_eq (a b i : ℕ) : godelBeta a b i = a % (1 + (i + 1) * b) := by
  simp [godelBeta, Nat.beta, add_comm]

/-- Gödel's $\beta$-function is primitive recursive. -/
theorem primrec_godelBeta : Primrec (fun p : (ℕ × ℕ) × ℕ ↦ godelBeta p.1.1 p.1.2 p.2) := by
  have heq : (fun p : (ℕ × ℕ) × ℕ ↦ godelBeta p.1.1 p.1.2 p.2) =
      fun p ↦ p.1.1 % (1 + (p.2 + 1) * p.1.2) := by
    funext p
    exact godelBeta_eq p.1.1 p.1.2 p.2
  rw [heq]
  exact Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst)
    (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))

/-- **Gödel's $\beta$-function lemma** (`lem:beta`): every finite sequence of natural numbers
`l : List ℕ` can be encoded by a pair `(a, b) : ℕ × ℕ` such that `godelBeta a b i = l[i]` for
all `i < l.length`. -/
theorem godel_beta_lemma (l : List ℕ) :
    ∃ a b : ℕ, ∀ (i : ℕ) (hi : i < l.length), godelBeta a b i = l[i] := by
  refine ⟨(Nat.unbeta l).unpair.1, (Nat.unbeta l).unpair.2, fun i hi ↦ ?_⟩
  simpa [godelBeta, Nat.pair_unpair] using Nat.beta_unbeta_coe l ⟨i, hi⟩

/-- The unrelativized arithmetical hierarchy class $\Sigma_n^0$ (`def:ah`). -/
abbrev InSigma {α : Type*} [Primcodable α] (n : ℕ) (P : Problem α) : Prop :=
  IsSigma ∅ n P

/-- The unrelativized arithmetical hierarchy class $\Pi_n^0$ (`def:ah`). -/
abbrev InPi {α : Type*} [Primcodable α] (n : ℕ) (P : Problem α) : Prop :=
  IsPi ∅ n P

/-- The unrelativized arithmetical hierarchy class $\Delta_n^0 = \Sigma_n^0 \cap \Pi_n^0$
(`def:ah`). -/
abbrev InDelta {α : Type*} [Primcodable α] (n : ℕ) (P : Problem α) : Prop :=
  IsDelta ∅ n P

/-- Many-one $\Sigma_n^0$-hardness on natural-number-encoded problems (`def:ah`). -/
@[expose]
def SigmaHard {α : Type*} [Primcodable α] (n : ℕ) (P : Problem α) : Prop :=
  ∀ Q : Problem ℕ, InSigma n Q → ManyOneReducible Q P

/-- Many-one $\Sigma_n^0$-completeness (`def:ah`). -/
@[expose]
def SigmaComplete {α : Type*} [Primcodable α] (n : ℕ) (P : Problem α) : Prop :=
  InSigma n P ∧ SigmaHard n P

/-- Many-one $\Pi_n^0$-hardness (`def:ah`). -/
@[expose]
def PiHard {α : Type*} [Primcodable α] (n : ℕ) (P : Problem α) : Prop :=
  ∀ Q : Problem ℕ, InPi n Q → ManyOneReducible Q P

/-- Many-one $\Pi_n^0$-completeness (`def:ah`). -/
@[expose]
def PiComplete {α : Type*} [Primcodable α] (n : ℕ) (P : Problem α) : Prop :=
  InPi n P ∧ PiHard n P

/-- A $\Sigma_{n+1}^0$-hard problem does not lie in $\Pi_{n+1}^0$. -/
theorem not_inPi_of_sigmaHard {α : Type*} [Primcodable α] {n : ℕ} {P : Problem α}
    (h : SigmaHard (n + 1) P) : ¬InPi (n + 1) P :=
  not_isPi_of_manyOneHard_sigma h

/-- A $\Pi_{n+1}^0$-hard problem does not lie in $\Sigma_{n+1}^0$. -/
theorem not_inSigma_of_piHard {α : Type*} [Primcodable α] {n : ℕ} {P : Problem α}
    (h : PiHard (n + 1) P) : ¬InSigma (n + 1) P := by
  intro hS
  have hPnot : InPi (n + 1) (fun x ↦ ¬P x) := isPi_not_iff.2 hS
  have hhard : SigmaHard (n + 1) (fun x ↦ ¬P x) := by
    intro Q hQ
    have hQnot : InPi (n + 1) (fun y ↦ ¬Q y) := isPi_not_iff.2 hQ
    obtain ⟨f, hf, hiff⟩ := h _ hQnot
    exact ⟨f, hf, fun y ↦ ⟨fun hq hp ↦ (hiff y).2 hp hq, fun hnp ↦ by_contra fun hnq ↦
      hnp ((hiff y).1 hnq)⟩⟩
  exact not_inPi_of_sigmaHard hhard hPnot

/-- **Computability of the Arithmetical Hierarchy** (`thm:ah`):
* `P` is decidable iff `P ∈ Σ⁰₁ ∩ Π⁰₁` (`Δ⁰₁`).
* `P` is r.e. iff `P ∈ Σ⁰₁`.
* `P` is co-r.e. iff `P ∈ Π⁰₁`.
* If `P ∈ Σ⁰_{n+1}` and `O` is a $\Pi_n^0$-hard oracle, then `P` is r.e. relative to `O`
  (`IsSigma O 1 P`).
* If `P ∈ Π⁰_{n+1}` and `O` is a $\Sigma_n^0$-hard oracle, then `P` is co-r.e. relative to `O`
  (`IsPi O 1 P`). -/
theorem arithmetical_hierarchy_computability {α : Type*} [Primcodable α] (P : Problem α) :
    (DecidableProblem P ↔ InSigma 1 P ∧ InPi 1 P) ∧
    (REProblem P ↔ InSigma 1 P) ∧
    (CoREProblem P ↔ InPi 1 P) ∧
    (∀ (n : ℕ) (O : Set ℕ), InSigma (n + 1) P → PiHard n (· ∈ O) → IsSigma O 1 P) ∧
    (∀ (n : ℕ) (O : Set ℕ), InPi (n + 1) P → SigmaHard n (· ∈ O) → IsPi O 1 P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← isDelta_iff]
    exact isDelta_one_empty_iff_computablePred.symm
  · exact isSigma_one_empty_iff_rePred.symm
  · exact isPi_one_empty_iff_coREPred.symm
  · intro n O hP hO
    exact isSigma_one_of_manyOneHard_pi hP (Set.empty_turingReducible O.oracle)
      (fun _ hq ↦ hO _ hq)
  · intro n O hP hO
    exact isPi_one_of_manyOneHard_sigma hP (Set.empty_turingReducible O.oracle)
      (fun _ hq ↦ hO _ hq)

/-! ### Primitive-recursive integer arithmetic -/

private theorem encode_int_ofNat (n : ℕ) : encode (Int.ofNat n) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = 2 * n
  change Nat.bit false n = 2 * n
  simp [Nat.bit_val]

private theorem encode_int_negSucc (n : ℕ) : encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = 2 * n + 1
  change Nat.bit true n = 2 * n + 1
  simp [Nat.bit_val]

/-- Primitive recursiveness of `Int.ofNat`. -/
theorem primrec_int_ofNat : Primrec (Int.ofNat : ℕ → ℤ) :=
  Primrec.encode_iff.1 <|
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq fun n ↦ (encode_int_ofNat n).symm

/-- Primitive recursiveness of `Int.negSucc`. -/
theorem primrec_int_negSucc : Primrec (Int.negSucc : ℕ → ℤ) :=
  Primrec.encode_iff.1 <|
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).of_eq fun n ↦
      (encode_int_negSucc n).symm

/-- Primitive recursiveness of `Int.natAbs`. -/
theorem primrec_int_natAbs : Primrec (Int.natAbs : ℤ → ℕ) := by
  have heq : (Int.natAbs : ℤ → ℕ) = fun z ↦
      bif (encode z).bodd then (encode z).div2 + 1 else (encode z).div2 := by
    funext z
    cases z with
    | ofNat n =>
      change n = bif (encode (Int.ofNat n)).bodd then _ else _
      rw [encode_int_ofNat]
      simp [Nat.div2_val]
    | negSucc n =>
      change n + 1 = bif (encode (Int.negSucc n)).bodd then _ else _
      rw [encode_int_negSucc]
      simp [Nat.div2_val]
  rw [heq]
  exact Primrec.cond (Primrec.nat_bodd.comp Primrec.encode)
    (Primrec.succ.comp (Primrec.nat_div2.comp Primrec.encode))
    (Primrec.nat_div2.comp Primrec.encode)

/-- Primitive recursiveness of `z < 0` on `ℤ`. -/
theorem primrec_int_isNeg : Primrec (fun z : ℤ ↦ decide (z < 0)) := by
  have heq : (fun z : ℤ ↦ decide (z < 0)) = fun z ↦ (encode z).bodd := by
    funext z
    cases z with
    | ofNat n =>
      rw [encode_int_ofNat]
      simp
    | negSucc n =>
      rw [encode_int_negSucc]
      simp
  rw [heq]
  exact Primrec.nat_bodd.comp Primrec.encode

/-- Primitive recursiveness of integer negation. -/
theorem primrec_int_neg : Primrec (Neg.neg : ℤ → ℤ) := by
  have heq : (Neg.neg : ℤ → ℤ) = fun z ↦
      bif decide (z < 0) then Int.ofNat z.natAbs
      else bif decide (z.natAbs = 0) then (0 : ℤ)
      else Int.negSucc (z.natAbs - 1) := by
    funext z
    cases z with
    | ofNat n =>
      cases n with
      | zero => simp
      | succ k => simp; omega
    | negSucc n => simp
  rw [heq]
  exact Primrec.cond primrec_int_isNeg
    (primrec_int_ofNat.comp primrec_int_natAbs)
    (Primrec.cond ((Primrec.eq.comp primrec_int_natAbs (Primrec.const 0)).decide)
      (Primrec.const 0)
      (primrec_int_negSucc.comp (Primrec.pred.comp primrec_int_natAbs)))

private theorem primrec_int_subNatNat : Primrec₂ Int.subNatNat := by
  have heq : (fun p : ℕ × ℕ ↦ Int.subNatNat p.1 p.2) = fun p ↦
      bif decide (p.2 ≤ p.1) then Int.ofNat (p.1 - p.2) else Int.negSucc (p.2 - p.1 - 1) := by
    funext ⟨m, n⟩
    rw [Int.subNatNat_eq_coe]
    by_cases h : n ≤ m <;> simp [h] <;> omega
  change Primrec (fun p : ℕ × ℕ ↦ Int.subNatNat p.1 p.2)
  rw [heq]
  have hfst : Primrec (fun p : ℕ × ℕ ↦ p.1) := Primrec.fst
  have hsnd : Primrec (fun p : ℕ × ℕ ↦ p.2) := Primrec.snd
  exact Primrec.cond ((Primrec.nat_le.comp hsnd hfst).decide)
    (primrec_int_ofNat.comp (Primrec.nat_sub.comp hfst hsnd))
    (primrec_int_negSucc.comp
      (Primrec.nat_sub.comp (Primrec.nat_sub.comp hsnd hfst) (Primrec.const 1)))

/-- Primitive recursiveness of integer addition. -/
theorem primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have heq : (fun p : ℤ × ℤ ↦ p.1 + p.2) = fun p ↦
      bif decide (p.1 < 0) then
        (bif decide (p.2 < 0) then -(Int.ofNat (p.1.natAbs + p.2.natAbs))
         else Int.subNatNat p.2.natAbs p.1.natAbs)
      else
        (bif decide (p.2 < 0) then Int.subNatNat p.1.natAbs p.2.natAbs
         else Int.ofNat (p.1.natAbs + p.2.natAbs)) := by
    funext ⟨a, b⟩
    cases a <;> cases b <;> simp [Int.subNatNat_eq_coe] <;> omega
  change Primrec (fun p : ℤ × ℤ ↦ p.1 + p.2)
  rw [heq]
  have ha : Primrec (fun p : ℤ × ℤ ↦ p.1.natAbs) := primrec_int_natAbs.comp Primrec.fst
  have hb : Primrec (fun p : ℤ × ℤ ↦ p.2.natAbs) := primrec_int_natAbs.comp Primrec.snd
  exact Primrec.cond (primrec_int_isNeg.comp Primrec.fst)
    (Primrec.cond (primrec_int_isNeg.comp Primrec.snd)
      (primrec_int_neg.comp (primrec_int_ofNat.comp (Primrec.nat_add.comp ha hb)))
      (primrec_int_subNatNat.comp hb ha))
    (Primrec.cond (primrec_int_isNeg.comp Primrec.snd)
      (primrec_int_subNatNat.comp ha hb)
      (primrec_int_ofNat.comp (Primrec.nat_add.comp ha hb)))

/-- Primitive recursiveness of integer subtraction. -/
theorem primrec_int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) := by
  have heq : (fun p : ℤ × ℤ ↦ p.1 - p.2) = fun p ↦ p.1 + (-p.2) := by
    funext ⟨a, b⟩; exact Int.sub_eq_add_neg
  change Primrec (fun p : ℤ × ℤ ↦ p.1 - p.2)
  rw [heq]
  exact primrec_int_add.comp Primrec.fst (primrec_int_neg.comp Primrec.snd)

/-- Primitive recursiveness of integer multiplication. -/
theorem primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have heq : (fun p : ℤ × ℤ ↦ p.1 * p.2) = fun p ↦
      bif Bool.xor (decide (p.1 < 0)) (decide (p.2 < 0)) then
        -(Int.ofNat (p.1.natAbs * p.2.natAbs))
      else Int.ofNat (p.1.natAbs * p.2.natAbs) := by
    funext ⟨a, b⟩
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n =>
        simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast, Int.natCast_mul, Bool.cond_eq_ite,
          bne_iff_ne, ne_eq, decide_eq_decide, ite_not, left_eq_ite_iff]
        intro h
        exfalso
        exact h ⟨fun hm ↦ by omega, fun hn ↦ by omega⟩
      | negSucc n => simp [Int.ofNat_mul_negSucc]
    | negSucc m =>
      cases b with
      | ofNat n => simp [Int.negSucc_mul_ofNat]
      | negSucc n => simp [Int.negSucc_mul_negSucc]
  change Primrec (fun p : ℤ × ℤ ↦ p.1 * p.2)
  rw [heq]
  have hprod : Primrec (fun p : ℤ × ℤ ↦ Int.ofNat (p.1.natAbs * p.2.natAbs)) :=
    primrec_int_ofNat.comp
      (Primrec.nat_mul.comp (primrec_int_natAbs.comp Primrec.fst)
        (primrec_int_natAbs.comp Primrec.snd))
  have hxor : Primrec (fun p : ℤ × ℤ ↦ Bool.xor (decide (p.1 < 0)) (decide (p.2 < 0))) := by
    have hbx : Primrec (fun q : Bool × Bool ↦ Bool.xor q.1 q.2) :=
      (Primrec.cond Primrec.fst (Primrec.not.comp Primrec.snd) Primrec.snd).of_eq fun ⟨x, y⟩ ↦ by
        cases x <;> cases y <;> rfl
    exact hbx.comp ((primrec_int_isNeg.comp Primrec.fst).pair (primrec_int_isNeg.comp Primrec.snd))
  exact Primrec.cond hxor (primrec_int_neg.comp hprod) hprod

/-- Primitive recursiveness of Euclidean integer division (`(· / ·) : ℤ → ℤ → ℤ`). -/
theorem primrec_int_ediv : Primrec₂ ((· / ·) : ℤ → ℤ → ℤ) := by
  have heq : (fun p : ℤ × ℤ ↦ p.1 / p.2) = fun p ↦
      bif decide (p.2 = 0) then (0 : ℤ)
      else bif decide (p.1 < 0) then
        (bif decide (p.2 < 0) then
          Int.ofNat ((p.1.natAbs - 1) / p.2.natAbs + 1)
         else
          Int.negSucc ((p.1.natAbs - 1) / p.2.natAbs))
      else
        (bif decide (p.2 < 0) then
          -(Int.ofNat (p.1.natAbs / p.2.natAbs))
         else
          Int.ofNat (p.1.natAbs / p.2.natAbs)) := by
    funext ⟨a, b⟩
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n =>
        cases n with
        | zero => simp
        | succ k =>
          change Int.ediv (Int.ofNat m) (Int.ofNat (k + 1)) = _
          simp only [Int.ediv, Int.ofNat_eq_natCast, Int.natAbs_natCast, Bool.cond_eq_ite,
            decide_eq_true_eq]
          split_ifs <;> omega
      | negSucc k =>
        change Int.ediv (Int.ofNat m) (Int.negSucc k) = _
        simp [Int.ediv]
    | negSucc m =>
      cases b with
      | ofNat n =>
        cases n with
        | zero => simp
        | succ k =>
          change Int.ediv (Int.negSucc m) (Int.ofNat (k + 1)) = _
          simp only [Int.ediv, Int.ofNat_eq_natCast, Int.natAbs_negSucc, Int.natAbs_natCast,
            Bool.cond_eq_ite, decide_eq_true_eq]
          split_ifs <;> try omega
          rfl
      | negSucc k =>
        change Int.ediv (Int.negSucc m) (Int.negSucc k) = _
        simp [Int.ediv]
  change Primrec (fun p : ℤ × ℤ ↦ p.1 / p.2)
  rw [heq]
  have ha : Primrec (fun p : ℤ × ℤ ↦ p.1.natAbs) := primrec_int_natAbs.comp Primrec.fst
  have hb : Primrec (fun p : ℤ × ℤ ↦ p.2.natAbs) := primrec_int_natAbs.comp Primrec.snd
  have hdiv0 := Primrec.nat_div.comp ha hb
  have hdiv1 := Primrec.nat_div.comp (Primrec.pred.comp ha) hb
  exact Primrec.cond ((Primrec.eq.comp Primrec.snd (Primrec.const (0 : ℤ))).decide)
    (Primrec.const 0)
    (Primrec.cond (primrec_int_isNeg.comp Primrec.fst)
      (Primrec.cond (primrec_int_isNeg.comp Primrec.snd)
        (primrec_int_ofNat.comp (Primrec.succ.comp hdiv1))
        (primrec_int_negSucc.comp hdiv1))
      (Primrec.cond (primrec_int_isNeg.comp Primrec.snd)
        (primrec_int_neg.comp (primrec_int_ofNat.comp hdiv0))
        (primrec_int_ofNat.comp hdiv0)))

/-- Primitive recursiveness of strict inequality `<` on `ℤ`. -/
theorem primrec_int_lt : Primrec (fun p : ℤ × ℤ ↦ decide (p.1 < p.2)) := by
  have heq : (fun p : ℤ × ℤ ↦ decide (p.1 < p.2)) = fun p ↦ decide (p.1 - p.2 < 0) := by
    funext ⟨a, b⟩; simp
  rw [heq]
  exact primrec_int_isNeg.comp primrec_int_sub

/-! ### Syntax of the target language IMP (`fig:gtgt`) -/

/-- Arithmetic expressions of `IMP` (`fig:gtgt`): `0`, `1`, variables, and binary `+`, `-`, `*`,
`/`. -/
inductive AExp : Type
  /-- The integer literal `0`. -/
  | zero
  /-- Variable `x_v`. -/
  | var (v : ℕ)
  /-- The integer literal `1`. -/
  | one
  /-- Addition `e₁ + e₂`. -/
  | add (e₁ e₂ : AExp)
  /-- Subtraction `e₁ - e₂`. -/
  | sub (e₁ e₂ : AExp)
  /-- Multiplication `e₁ * e₂`. -/
  | mul (e₁ e₂ : AExp)
  /-- Integer division `e₁ / e₂`. -/
  | div (e₁ e₂ : AExp)
  deriving DecidableEq, Repr

/-- Boolean expressions of `IMP` (`fig:gtgt`): `true`, `false`, `!b`, `b₁ ∧ b₂`, `e₁ < e₂`,
`e₁ = e₂`. -/
inductive BExp : Type
  /-- Boolean literal `true`. -/
  | tt
  /-- Boolean literal `false`. -/
  | ff
  /-- Logical negation `!b`. -/
  | not (b : BExp)
  /-- Logical conjunction `b₁ ∧ b₂`. -/
  | and (b₁ b₂ : BExp)
  /-- Strict integer comparison `e₁ < e₂`. -/
  | lt (e₁ e₂ : AExp)
  /-- Integer equality `e₁ = e₂`. -/
  | eq (e₁ e₂ : AExp)
  deriving DecidableEq, Repr

/-- Imperative statements of `IMP` (`fig:gtgt`): assignment, sequential composition, one-branch
conditional `if b then s`, and `while b do s`. Every operator has arity at most `2`. -/
inductive Stmt : Type
  /-- Variable assignment `v := e`. -/
  | assign (v : ℕ) (e : AExp)
  /-- Sequential composition `s₁ ; s₂`. -/
  | seq (s₁ s₂ : Stmt)
  /-- Conditional `if b then s`. -/
  | ifThen (b : BExp) (s : Stmt)
  /-- Loop `while b do s`. -/
  | whileDo (b : BExp) (s : Stmt)
  deriving DecidableEq, Repr

/-- Encode any natural number `n` as an `AExp` built from `0`, `1`, and `+`. -/
@[expose]
def AExp.ofNat : ℕ → AExp
  | 0 => .zero
  | 1 => .one
  | n + 2 => .add (AExp.ofNat (n + 1)) .one

/-- A no-op statement in `IMP` (`x₀ := x₀`). -/
@[expose]
def Stmt.noop : Stmt :=
  .assign 0 (.var 0)

/-- Characterization of `Stmt.noop` as `x₀ := x₀`. -/
theorem stmt_noop_eq : Stmt.noop = .assign 0 (.var 0) := rfl

/-! ### Exact denumerable encodings of IMP syntax -/

/-- Canonical bijection `AExp → ℕ`. -/
@[expose]
def encodeAExp : AExp → ℕ
  | .zero => 0
  | .one => 1
  | .var v => 5 * v + 2
  | .add e₁ e₂ => 5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 3
  | .sub e₁ e₂ => 5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 4
  | .mul e₁ e₂ => 5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 5
  | .div e₁ e₂ => 5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 6

/-- Inverse of `encodeAExp`. -/
@[expose]
def decodeAExp : ℕ → AExp
  | 0 => .zero
  | 1 => .one
  | n + 2 =>
    let q := n / 5
    have hq : q < n + 2 := by omega
    have _h1 : q.unpair.1 < n + 2 := lt_of_le_of_lt q.unpair_left_le hq
    have _h2 : q.unpair.2 < n + 2 := lt_of_le_of_lt q.unpair_right_le hq
    match n % 5 with
    | 0 => .var q
    | 1 => .add (decodeAExp q.unpair.1) (decodeAExp q.unpair.2)
    | 2 => .sub (decodeAExp q.unpair.1) (decodeAExp q.unpair.2)
    | 3 => .mul (decodeAExp q.unpair.1) (decodeAExp q.unpair.2)
    | _ => .div (decodeAExp q.unpair.1) (decodeAExp q.unpair.2)

/-- Base case `decodeAExp 0 = .zero`. -/
theorem decodeAExp_zero : decodeAExp 0 = .zero := by rw [decodeAExp]

/-- Base case `decodeAExp 1 = .one`. -/
theorem decodeAExp_one : decodeAExp 1 = .one := by rw [decodeAExp]

/-- Recursive unfolding equation for `decodeAExp (m + 2)`. -/
theorem decodeAExp_add_two (m : ℕ) :
    decodeAExp (m + 2) =
      match m % 5 with
      | 0 => .var (m / 5)
      | 1 => .add (decodeAExp (m / 5).unpair.1) (decodeAExp (m / 5).unpair.2)
      | 2 => .sub (decodeAExp (m / 5).unpair.1) (decodeAExp (m / 5).unpair.2)
      | 3 => .mul (decodeAExp (m / 5).unpair.1) (decodeAExp (m / 5).unpair.2)
      | _ => .div (decodeAExp (m / 5).unpair.1) (decodeAExp (m / 5).unpair.2) := by
  rw [decodeAExp]

/-- `decodeAExp` is a left inverse of `encodeAExp`. -/
theorem decodeAExp_encodeAExp (e : AExp) : decodeAExp (encodeAExp e) = e := by
  induction e with
  | zero => simp [encodeAExp, decodeAExp]
  | one => simp [encodeAExp, decodeAExp]
  | var v =>
    change decodeAExp (5 * v + 2) = .var v
    simp [decodeAExp, Nat.mul_div_right _ (by decide : 0 < 5), Nat.mul_mod_right]
  | add e₁ e₂ ih₁ ih₂ =>
    have hq : (5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 1) / 5 =
        Nat.pair (encodeAExp e₁) (encodeAExp e₂) := by omega
    have hr : (5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 1) % 5 = 1 := by omega
    change decodeAExp ((5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 1) + 2) = .add e₁ e₂
    simp [decodeAExp, hq, hr, ih₁, ih₂]
  | sub e₁ e₂ ih₁ ih₂ =>
    have hq : (5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 2) / 5 =
        Nat.pair (encodeAExp e₁) (encodeAExp e₂) := by omega
    have hr : (5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 2) % 5 = 2 := by omega
    change decodeAExp ((5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 2) + 2) = .sub e₁ e₂
    simp [decodeAExp, hq, hr, ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ =>
    have hq : (5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 3) / 5 =
        Nat.pair (encodeAExp e₁) (encodeAExp e₂) := by omega
    have hr : (5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 3) % 5 = 3 := by omega
    change decodeAExp ((5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 3) + 2) = .mul e₁ e₂
    simp [decodeAExp, hq, hr, ih₁, ih₂]
  | div e₁ e₂ ih₁ ih₂ =>
    have hq : (5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 4) / 5 =
        Nat.pair (encodeAExp e₁) (encodeAExp e₂) := by omega
    have hr : (5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 4) % 5 = 4 := by omega
    change decodeAExp ((5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 4) + 2) = .div e₁ e₂
    simp [decodeAExp, hq, hr, ih₁, ih₂]

/-- `decodeAExp` is a right inverse of `encodeAExp`. -/
theorem encodeAExp_decodeAExp (n : ℕ) : encodeAExp (decodeAExp n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [decodeAExp, encodeAExp]
    | 1 => simp [decodeAExp, encodeAExp]
    | m + 2 =>
      let q := m / 5
      have hq : q < m + 2 := by omega
      have h1 : q.unpair.1 < m + 2 := lt_of_le_of_lt q.unpair_left_le hq
      have h2 : q.unpair.2 < m + 2 := lt_of_le_of_lt q.unpair_right_le hq
      have ih1 := ih q.unpair.1 h1
      have ih2 := ih q.unpair.2 h2
      have hlt : m % 5 < 5 := Nat.mod_lt m (by decide)
      have hdiv : 5 * q + m % 5 = m := by omega
      unfold decodeAExp
      generalize hr : m % 5 = r at hlt hdiv
      match r with
      | 0 => simp [encodeAExp]; omega
      | 1 => simp [encodeAExp, ih1, ih2, q]; omega
      | 2 => simp [encodeAExp, ih1, ih2, q]; omega
      | 3 => simp [encodeAExp, ih1, ih2, q]; omega
      | 4 => simp [encodeAExp, ih1, ih2, q]; omega
      | k + 5 => omega

/-- Denumerable (and hence primitive-codable) instance for `AExp`. -/
instance instDenumerableAExp : Denumerable AExp :=
  Denumerable.mk'
    { toFun := encodeAExp
      invFun := decodeAExp
      left_inv := decodeAExp_encodeAExp
      right_inv := encodeAExp_decodeAExp }

/-- Canonical bijection `BExp → ℕ`. -/
@[expose]
def encodeBExp : BExp → ℕ
  | .tt => 0
  | .ff => 1
  | .not b => 4 * encodeBExp b + 2
  | .and b₁ b₂ => 4 * Nat.pair (encodeBExp b₁) (encodeBExp b₂) + 3
  | .lt e₁ e₂ => 4 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 4
  | .eq e₁ e₂ => 4 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 5

/-- Inverse of `encodeBExp`. -/
@[expose]
def decodeBExp : ℕ → BExp
  | 0 => .tt
  | 1 => .ff
  | n + 2 =>
    let q := n / 4
    have hq : q < n + 2 := by omega
    have _h1 : q.unpair.1 < n + 2 := lt_of_le_of_lt q.unpair_left_le hq
    have _h2 : q.unpair.2 < n + 2 := lt_of_le_of_lt q.unpair_right_le hq
    match n % 4 with
    | 0 => .not (decodeBExp q)
    | 1 => .and (decodeBExp q.unpair.1) (decodeBExp q.unpair.2)
    | 2 => .lt (decodeAExp q.unpair.1) (decodeAExp q.unpair.2)
    | _ => .eq (decodeAExp q.unpair.1) (decodeAExp q.unpair.2)

/-- Base case `decodeBExp 0 = .tt`. -/
theorem decodeBExp_zero : decodeBExp 0 = .tt := by rw [decodeBExp]

/-- Base case `decodeBExp 1 = .ff`. -/
theorem decodeBExp_one : decodeBExp 1 = .ff := by rw [decodeBExp]

/-- Recursive unfolding equation for `decodeBExp (m + 2)`. -/
theorem decodeBExp_add_two (m : ℕ) :
    decodeBExp (m + 2) =
      match m % 4 with
      | 0 => .not (decodeBExp (m / 4))
      | 1 => .and (decodeBExp (m / 4).unpair.1) (decodeBExp (m / 4).unpair.2)
      | 2 => .lt (decodeAExp (m / 4).unpair.1) (decodeAExp (m / 4).unpair.2)
      | _ => .eq (decodeAExp (m / 4).unpair.1) (decodeAExp (m / 4).unpair.2) := by
  rw [decodeBExp]

/-- `decodeBExp` is a left inverse of `encodeBExp`. -/
theorem decodeBExp_encodeBExp (b : BExp) : decodeBExp (encodeBExp b) = b := by
  induction b with
  | tt => simp [encodeBExp, decodeBExp]
  | ff => simp [encodeBExp, decodeBExp]
  | not b ih =>
    have hq : (4 * encodeBExp b) / 4 = encodeBExp b := by omega
    have hr : (4 * encodeBExp b) % 4 = 0 := by omega
    change decodeBExp (4 * encodeBExp b + 2) = .not b
    simp [decodeBExp, hq, hr, ih]
  | and b₁ b₂ ih₁ ih₂ =>
    have hq : (4 * Nat.pair (encodeBExp b₁) (encodeBExp b₂) + 1) / 4 =
        Nat.pair (encodeBExp b₁) (encodeBExp b₂) := by omega
    have hr : (4 * Nat.pair (encodeBExp b₁) (encodeBExp b₂) + 1) % 4 = 1 := by omega
    change decodeBExp ((4 * Nat.pair (encodeBExp b₁) (encodeBExp b₂) + 1) + 2) = .and b₁ b₂
    simp [decodeBExp, hq, hr, ih₁, ih₂]
  | lt e₁ e₂ =>
    have hq : (4 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 2) / 4 =
        Nat.pair (encodeAExp e₁) (encodeAExp e₂) := by omega
    have hr : (4 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 2) % 4 = 2 := by omega
    change decodeBExp ((4 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 2) + 2) = .lt e₁ e₂
    simp [decodeBExp, hq, hr, decodeAExp_encodeAExp]
  | eq e₁ e₂ =>
    have hq : (4 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 3) / 4 =
        Nat.pair (encodeAExp e₁) (encodeAExp e₂) := by omega
    have hr : (4 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 3) % 4 = 3 := by omega
    change decodeBExp ((4 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 3) + 2) = .eq e₁ e₂
    simp [decodeBExp, hq, hr, decodeAExp_encodeAExp]

/-- `decodeBExp` is a right inverse of `encodeBExp`. -/
theorem encodeBExp_decodeBExp (n : ℕ) : encodeBExp (decodeBExp n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [decodeBExp, encodeBExp]
    | 1 => simp [decodeBExp, encodeBExp]
    | m + 2 =>
      let q := m / 4
      have hq : q < m + 2 := by omega
      have h1 : q.unpair.1 < m + 2 := lt_of_le_of_lt q.unpair_left_le hq
      have h2 : q.unpair.2 < m + 2 := lt_of_le_of_lt q.unpair_right_le hq
      have ihq := ih q hq
      have ih1 := ih q.unpair.1 h1
      have ih2 := ih q.unpair.2 h2
      have hlt : m % 4 < 4 := Nat.mod_lt m (by decide)
      have hdiv : 4 * q + m % 4 = m := by omega
      unfold decodeBExp
      generalize hr : m % 4 = r at hlt hdiv
      match r with
      | 0 => simp [encodeBExp, ihq, q]; omega
      | 1 => simp [encodeBExp, ih1, ih2, q]; omega
      | 2 => simp [encodeBExp, encodeAExp_decodeAExp]; omega
      | 3 => simp [encodeBExp, encodeAExp_decodeAExp]; omega
      | k + 4 => omega

/-- Denumerable (and hence primitive-codable) instance for `BExp`. -/
instance instDenumerableBExp : Denumerable BExp :=
  Denumerable.mk'
    { toFun := encodeBExp
      invFun := decodeBExp
      left_inv := decodeBExp_encodeBExp
      right_inv := encodeBExp_decodeBExp }

/-- Canonical bijection `Stmt → ℕ`. -/
@[expose]
def encodeStmt : Stmt → ℕ
  | .assign v e => 4 * Nat.pair v (encodeAExp e)
  | .seq s₁ s₂ => 4 * Nat.pair (encodeStmt s₁) (encodeStmt s₂) + 1
  | .ifThen b s => 4 * Nat.pair (encodeBExp b) (encodeStmt s) + 2
  | .whileDo b s => 4 * Nat.pair (encodeBExp b) (encodeStmt s) + 3

/-- Encoding formula for `Stmt.assign`. -/
theorem encodeStmt_assign (v : ℕ) (e : AExp) :
    encodeStmt (.assign v e) = 4 * Nat.pair v (encodeAExp e) := rfl

/-- Encoding formula for `Stmt.seq`. -/
theorem encodeStmt_seq (s₁ s₂ : Stmt) :
    encodeStmt (.seq s₁ s₂) = 4 * Nat.pair (encodeStmt s₁) (encodeStmt s₂) + 1 := rfl

/-- Encoding formula for `Stmt.ifThen`. -/
theorem encodeStmt_ifThen (b : BExp) (s : Stmt) :
    encodeStmt (.ifThen b s) = 4 * Nat.pair (encodeBExp b) (encodeStmt s) + 2 := rfl

/-- Encoding formula for `Stmt.whileDo`. -/
theorem encodeStmt_whileDo (b : BExp) (s : Stmt) :
    encodeStmt (.whileDo b s) = 4 * Nat.pair (encodeBExp b) (encodeStmt s) + 3 := rfl

/-- Inverse of `encodeStmt`. -/
@[expose]
def decodeStmt (n : ℕ) : Stmt :=
  let q := n / 4
  match h : n % 4 with
  | 0 => .assign q.unpair.1 (decodeAExp q.unpair.2)
  | 1 =>
    have hq : q < n := by omega
    have _h1 : q.unpair.1 < n := lt_of_le_of_lt q.unpair_left_le hq
    have _h2 : q.unpair.2 < n := lt_of_le_of_lt q.unpair_right_le hq
    .seq (decodeStmt q.unpair.1) (decodeStmt q.unpair.2)
  | 2 =>
    have hq : q < n := by omega
    have _h2 : q.unpair.2 < n := lt_of_le_of_lt q.unpair_right_le hq
    .ifThen (decodeBExp q.unpair.1) (decodeStmt q.unpair.2)
  | _ + 3 =>
    have hq : q < n := by omega
    have _h2 : q.unpair.2 < n := lt_of_le_of_lt q.unpair_right_le hq
    .whileDo (decodeBExp q.unpair.1) (decodeStmt q.unpair.2)

/-- Decoding formula for `decodeStmt n` when `n % 4 = 0`. -/
theorem decodeStmt_mod_zero {n : ℕ} (h : n % 4 = 0) :
    decodeStmt n = .assign (n / 4).unpair.1 (decodeAExp (n / 4).unpair.2) := by
  rw [decodeStmt]; split <;> [rfl; omega; omega; omega]

/-- Decoding formula for `decodeStmt n` when `n % 4 = 1`. -/
theorem decodeStmt_mod_one {n : ℕ} (h : n % 4 = 1) :
    decodeStmt n = .seq (decodeStmt (n / 4).unpair.1) (decodeStmt (n / 4).unpair.2) := by
  rw [decodeStmt]; split <;> [omega; rfl; omega; omega]

/-- Decoding formula for `decodeStmt n` when `n % 4 = 2`. -/
theorem decodeStmt_mod_two {n : ℕ} (h : n % 4 = 2) :
    decodeStmt n = .ifThen (decodeBExp (n / 4).unpair.1) (decodeStmt (n / 4).unpair.2) := by
  rw [decodeStmt]; split <;> [omega; omega; rfl; omega]

/-- Decoding formula for `decodeStmt n` when `n % 4 = 3`. -/
theorem decodeStmt_mod_three {n : ℕ} (h : n % 4 = 3) :
    decodeStmt n = .whileDo (decodeBExp (n / 4).unpair.1) (decodeStmt (n / 4).unpair.2) := by
  rw [decodeStmt]; split <;> [omega; omega; omega; rfl]

/-- `decodeStmt` is a left inverse of `encodeStmt`. -/
theorem decodeStmt_encodeStmt (s : Stmt) : decodeStmt (encodeStmt s) = s := by
  induction s with
  | assign v e =>
    have hq : (4 * Nat.pair v (encodeAExp e)) / 4 = Nat.pair v (encodeAExp e) := by omega
    have hr : (4 * Nat.pair v (encodeAExp e)) % 4 = 0 := by omega
    rw [encodeStmt, decodeStmt]
    split
    · simp [hq, decodeAExp_encodeAExp]
    · omega
    · omega
    · omega
  | seq s₁ s₂ ih₁ ih₂ =>
    have hq : (4 * Nat.pair (encodeStmt s₁) (encodeStmt s₂) + 1) / 4 =
        Nat.pair (encodeStmt s₁) (encodeStmt s₂) := by omega
    have hr : (4 * Nat.pair (encodeStmt s₁) (encodeStmt s₂) + 1) % 4 = 1 := by omega
    rw [encodeStmt, decodeStmt]
    split
    · omega
    · simp [hq, ih₁, ih₂]
    · omega
    · omega
  | ifThen b s ih =>
    have hq : (4 * Nat.pair (encodeBExp b) (encodeStmt s) + 2) / 4 =
        Nat.pair (encodeBExp b) (encodeStmt s) := by omega
    have hr : (4 * Nat.pair (encodeBExp b) (encodeStmt s) + 2) % 4 = 2 := by omega
    rw [encodeStmt, decodeStmt]
    split
    · omega
    · omega
    · simp [hq, decodeBExp_encodeBExp, ih]
    · omega
  | whileDo b s ih =>
    have hq : (4 * Nat.pair (encodeBExp b) (encodeStmt s) + 3) / 4 =
        Nat.pair (encodeBExp b) (encodeStmt s) := by omega
    have hr : (4 * Nat.pair (encodeBExp b) (encodeStmt s) + 3) % 4 = 3 := by omega
    rw [encodeStmt, decodeStmt]
    split
    · omega
    · omega
    · omega
    · simp [hq, decodeBExp_encodeBExp, ih]

/-- `decodeStmt` is a right inverse of `encodeStmt`. -/
theorem encodeStmt_decodeStmt (n : ℕ) : encodeStmt (decodeStmt n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
    have hdiv : 4 * (n / 4) + n % 4 = n := by omega
    unfold decodeStmt
    split
    · next h0 =>
      simp only [encodeStmt, encodeAExp_decodeAExp, Nat.pair_unpair]
      omega
    · next h1 =>
      have hq : n / 4 < n := by omega
      have ih1 := ih (n / 4).unpair.1 (lt_of_le_of_lt (n / 4).unpair_left_le hq)
      have ih2 := ih (n / 4).unpair.2 (lt_of_le_of_lt (n / 4).unpair_right_le hq)
      simp only [encodeStmt, ih1, ih2, Nat.pair_unpair]
      omega
    · next h2 =>
      have hq : n / 4 < n := by omega
      have ih2 := ih (n / 4).unpair.2 (lt_of_le_of_lt (n / 4).unpair_right_le hq)
      simp only [encodeStmt, encodeBExp_decodeBExp, ih2, Nat.pair_unpair]
      omega
    · next r h3 =>
      have h3' : n % 4 = 3 := by omega
      have hq : n / 4 < n := by omega
      have ih2 := ih (n / 4).unpair.2 (lt_of_le_of_lt (n / 4).unpair_right_le hq)
      simp only [encodeStmt, encodeBExp_decodeBExp, ih2, Nat.pair_unpair]
      omega

/-- Denumerable (and hence primitive-codable) instance for `Stmt`. -/
instance instDenumerableStmt : Denumerable Stmt :=
  Denumerable.mk'
    { toFun := encodeStmt
      invFun := decodeStmt
      left_inv := decodeStmt_encodeStmt
      right_inv := encodeStmt_decodeStmt }

/-- Primitive recursiveness of `AExp.var`. -/
theorem primrec_aexp_var : Primrec AExp.var := by
  refine (Primrec.ofNat (α := AExp)).comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) Primrec.id)
      (Primrec.const 2)) |>.of_eq fun v ↦ ?_
  exact decodeAExp_encodeAExp (.var v)

private theorem primrec_aexp_binop (op : AExp → AExp → AExp) (offset : ℕ)
    (h : ∀ e₁ e₂, encodeAExp (op e₁ e₂) =
      5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + offset) :
    Primrec₂ op := by
  refine ((Primrec.ofNat (α := AExp)).comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 5)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const offset))).of_eq fun p ↦ ?_
  change decodeAExp (5 * Nat.pair (encodeAExp p.1) (encodeAExp p.2) + offset) = op p.1 p.2
  rw [← h p.1 p.2, decodeAExp_encodeAExp]

/-- Primitive recursiveness of `AExp.add`. -/
theorem primrec_aexp_add : Primrec₂ AExp.add :=
  primrec_aexp_binop AExp.add 3 fun _ _ ↦ rfl

/-- Primitive recursiveness of `AExp.sub`. -/
theorem primrec_aexp_sub : Primrec₂ AExp.sub :=
  primrec_aexp_binop AExp.sub 4 fun _ _ ↦ rfl

/-- Primitive recursiveness of `AExp.mul`. -/
theorem primrec_aexp_mul : Primrec₂ AExp.mul :=
  primrec_aexp_binop AExp.mul 5 fun _ _ ↦ rfl

/-- Primitive recursiveness of `AExp.div`. -/
theorem primrec_aexp_div : Primrec₂ AExp.div :=
  primrec_aexp_binop AExp.div 6 fun _ _ ↦ rfl

/-- Primitive recursiveness of `AExp.ofNat`. -/
theorem primrec_aexp_ofNat : Primrec AExp.ofNat := by
  have hstep : Primrec₂ (fun (_ : ℕ) (p : ℕ × AExp) ↦
      if p.1 = 0 then AExp.one else AExp.add p.2 AExp.one) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
      (Primrec.const AExp.one)
      (primrec_aexp_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const AExp.one))
  refine ((Primrec.nat_rec (Primrec.const AExp.zero) hstep).comp Primrec.id Primrec.id).of_eq
    fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      simpa [AExp.ofNat] using congrArg (fun e ↦ AExp.add e AExp.one) ih

/-- Primitive recursiveness of `BExp.not`. -/
theorem primrec_bexp_not : Primrec BExp.not := by
  refine ((Primrec.ofNat (α := BExp)).comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.encode)
      (Primrec.const 2))).of_eq fun b ↦ ?_
  exact decodeBExp_encodeBExp (.not b)

private theorem primrec_bexp_binop {α β : Type*} [Primcodable α] [Primcodable β]
    (op : α → β → BExp) (k : ℕ)
    (h : ∀ a b, encodeBExp (op a b) = 4 * Nat.pair (encode a) (encode b) + k) :
    Primrec₂ op := by
  refine ((Primrec.ofNat (α := BExp)).comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const k))).of_eq fun p ↦ ?_
  rw [← h p.1 p.2]
  exact decodeBExp_encodeBExp (op p.1 p.2)

/-- Primitive recursiveness of `BExp.and`. -/
theorem primrec_bexp_and : Primrec₂ BExp.and :=
  primrec_bexp_binop BExp.and 3 fun _ _ ↦ rfl

/-- Primitive recursiveness of `BExp.lt`. -/
theorem primrec_bexp_lt : Primrec₂ BExp.lt :=
  primrec_bexp_binop BExp.lt 4 fun _ _ ↦ rfl

/-- Primitive recursiveness of `BExp.eq`. -/
theorem primrec_bexp_eq : Primrec₂ BExp.eq :=
  primrec_bexp_binop BExp.eq 5 fun _ _ ↦ rfl

private theorem primrec_stmt_binop {α β : Type*} [Primcodable α] [Primcodable β]
    (op : α → β → Stmt) (k : ℕ)
    (h : ∀ a b, encodeStmt (op a b) = 4 * Nat.pair (encode a) (encode b) + k) :
    Primrec₂ op := by
  refine ((Primrec.ofNat (α := Stmt)).comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const k))).of_eq fun p ↦ ?_
  rw [← h p.1 p.2]
  exact decodeStmt_encodeStmt (op p.1 p.2)

/-- Primitive recursiveness of `Stmt.assign`. -/
theorem primrec_stmt_assign : Primrec₂ Stmt.assign := by
  refine ((Primrec.ofNat (α := Stmt)).comp
    (Primrec.nat_mul.comp (Primrec.const 4)
      (Primrec₂.natPair.comp Primrec.fst (Primrec.encode.comp Primrec.snd)))).of_eq fun p ↦ ?_
  exact decodeStmt_encodeStmt (.assign p.1 p.2)

/-- Primitive recursiveness of `Stmt.seq`. -/
theorem primrec_stmt_seq : Primrec₂ Stmt.seq :=
  primrec_stmt_binop Stmt.seq 1 fun _ _ ↦ rfl

/-- Primitive recursiveness of `Stmt.ifThen`. -/
theorem primrec_stmt_ifThen : Primrec₂ Stmt.ifThen :=
  primrec_stmt_binop Stmt.ifThen 2 fun _ _ ↦ rfl

/-- Primitive recursiveness of `Stmt.whileDo`. -/
theorem primrec_stmt_whileDo : Primrec₂ Stmt.whileDo :=
  primrec_stmt_binop Stmt.whileDo 3 fun _ _ ↦ rfl

end Papers.arxiv_2405_16997
