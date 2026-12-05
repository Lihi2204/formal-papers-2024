module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Andrews, Steffen Lempp, Alberto
   Marcone, Joseph S. Miller, Manlio Valenti, "A jump operator on the Weihrauch degrees",
   arXiv:2402.13163, https://arxiv.org/abs/2402.13163v2, DOI:
   https://doi.org/10.1177/22113568241309768. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.WellFoundedSet

import Mathlib.Data.Nat.Pairing
import Mathlib.SetTheory.Cardinal.Order

/-!
# Abstract Jump Operators, Semilattices, and Countable Directed Partial Orders

This module develops the foundational theory of abstract jump operators, jump partial orders,
upper semilattices without maximum, and countable upper-directed partial orders without maximum
under standard Lean axioms for the formalization of Andrews, Lempp, Marcone, Miller, and Valenti,
*A jump operator on the Weihrauch degrees* (`arXiv:2402.13163v2`):

- Abstract jump operators `IsJumpOperator` and jump partial orders `JumpPartialOrder`, invariance
  under order isomorphisms (`IsJumpOperator.conj_orderIso`,
  `exists_isJumpOperator_iff_of_orderIso`), induced `NoMaxOrder`, and positive and negative
  examples on `ℕ` (`isJumpOperator_succ`, `not_isJumpOperator_id`,
  `nonempty_jumpPartialOrder_nat`).
- Choice-based existence of a jump operator on every upper semilattice without maximum
  (`exists_isJumpOperator_of_semilatticeSup`) via minimal well-order witnesses $q(p) \not\le p$
  and $j(p) = p \sqcup q(p)$.
- Existence of jump operators from strictly increasing cofinal $\omega$-chains
  (`exists_isJumpOperator_of_strictMono_cofinal`), construction of strictly increasing cofinal
  chains in nonempty countable upper-directed partial orders without maximum
  (`exists_strictMono_cofinal_of_countable_isDirected`), and existence of jump operators on
  countable upper-directed partial orders without maximum
  (`exists_isJumpOperator_of_countable_isDirected`).

## Main declarations

- `Papers.arxiv_2402_13163.IsJumpOperator`, `Papers.arxiv_2402_13163.JumpPartialOrder`,
  `Papers.arxiv_2402_13163.isJumpOperator_succ`,
  `Papers.arxiv_2402_13163.not_isJumpOperator_id`.
- `Papers.arxiv_2402_13163.exists_isJumpOperator_of_semilatticeSup`.
- `Papers.arxiv_2402_13163.exists_isJumpOperator_of_strictMono_cofinal`,
  `Papers.arxiv_2402_13163.exists_strictMono_cofinal_of_countable_isDirected`,
  `Papers.arxiv_2402_13163.exists_isJumpOperator_of_countable_isDirected`.
- `Papers.arxiv_2402_13163.leastGtStepChain`,
  `Papers.arxiv_2402_13163.exists_bijective_least_gt_step_not_cofinal`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`):
  - Section 1, Definition 1.1 (`\thlabel{def:jump}`, lines 112–124): `IsJumpOperator`,
    `JumpPartialOrder`, `JumpPartialOrder.isJumpOperator`.
  - Section 1 (lines 134–141) and Section 5 (lines 1917–1919):
    `exists_isJumpOperator_of_semilatticeSup`.
  - Section 5 (`\label{sec:conclusions}`, lines 1919–1929):
    `exists_isJumpOperator_of_strictMono_cofinal`,
    `exists_strictMono_cofinal_of_countable_isDirected`,
    `exists_isJumpOperator_of_countable_isDirected`.

## Formalization Notes

- In Section 5 (`jump.tex`, lines 1923–1925, `arXiv:2402.13163v2`), the parenthetical proof
  sketch for constructing a strictly increasing cofinal chain in a countable upper-directed
  partial order without maximum defines $q_0 := p_0$ and $q_{n+1} := p_m$ for the least $m$ with
  $q_n < p_m$. Without also requiring $p_{n+1} \le p_m$ via upper-directedness, the resulting
  strictly increasing sequence (`leastGtStepChain`) need not be cofinal:
  `exists_bijective_least_gt_step_not_cofinal` exhibits a bijective enumeration of
  $\mathbb{N} \times \mathbb{N}$ for which this recursion stays inside $\{0\} \times \mathbb{N}$.
  Requiring $q_n < p_m$ and $p_{n+1} \le p_m$ establishes the stated cofinal-chain result
  (`exists_strictMono_cofinal_of_countable_isDirected`).
-/

public section

namespace Papers.arxiv_2402_13163

/-! ### Abstract jump operators and jump partial orders -/

section Defs

/-- A jump operator on a preordered type `P` is a weakly monotone self-map `j : P → P` that is
strictly increasing at every element (`∀ p, p < j p`). -/
def IsJumpOperator {P : Type*} [Preorder P] (j : P → P) : Prop :=
  (∀ p : P, p < j p) ∧ Monotone j

/-- Definitional equality for `IsJumpOperator`. -/
theorem isJumpOperator_def {P : Type*} [Preorder P] (j : P → P) :
    IsJumpOperator j = ((∀ p : P, p < j p) ∧ Monotone j) := by rfl

/-- Characterization of `IsJumpOperator` as strict inflationarity together with weak
monotonicity. -/
@[simp, grind =] theorem isJumpOperator_iff {P : Type*} [Preorder P] {j : P → P} :
    IsJumpOperator j ↔ (∀ p : P, p < j p) ∧ Monotone j := by rfl

/-- A jump operator strictly increases every element. -/
theorem IsJumpOperator.lt {P : Type*} [Preorder P] {j : P → P}
    (hj : IsJumpOperator j) (p : P) : p < j p := hj.1 p

/-- A jump operator is weakly monotone. -/
theorem IsJumpOperator.monotone {P : Type*} [Preorder P] {j : P → P}
    (hj : IsJumpOperator j) : Monotone j := hj.2

/-- Any preordered type admitting a jump operator has no maximum element. -/
theorem IsJumpOperator.noMaxOrder {P : Type*} [Preorder P] {j : P → P}
    (hj : IsJumpOperator j) : NoMaxOrder P := ⟨fun p ↦ ⟨j p, hj.lt p⟩⟩

/-- Conjugating a jump operator by an order isomorphism yields a jump operator. -/
theorem IsJumpOperator.conj_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) {j : P → P} (hj : IsJumpOperator j) :
    IsJumpOperator (fun q ↦ e (j (e.symm q))) where
  left q := by simpa only [OrderIso.apply_symm_apply] using e.lt_iff_lt.mpr (hj.lt (e.symm q))
  right _ _ hq := e.le_iff_le.mpr (hj.monotone (e.symm.le_iff_le.mpr hq))

/-- Order-isomorphic preorders admit jump operators simultaneously. -/
theorem exists_isJumpOperator_iff_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) :
    (∃ j : P → P, IsJumpOperator j) ↔ (∃ j : Q → Q, IsJumpOperator j) :=
  ⟨fun ⟨_, hj⟩ ↦ ⟨_, hj.conj_orderIso e⟩, fun ⟨_, hj⟩ ↦ ⟨_, hj.conj_orderIso e.symm⟩⟩

/-- Positive example: the successor function on `ℕ` is a jump operator. -/
theorem isJumpOperator_succ : IsJumpOperator Nat.succ :=
  ⟨Nat.lt_succ_self, fun _ _ h ↦ Nat.succ_le_succ h⟩

/-- Negative example: the identity function on `ℕ` is not a jump operator. -/
theorem not_isJumpOperator_id : ¬ IsJumpOperator (id : ℕ → ℕ) :=
  fun h ↦ lt_irrefl 0 (h.lt 0)

/-- A jump partial order `(P, ≤, jump)` is a partial order equipped with a distinguished jump
operator `jump : P → P`. -/
class JumpPartialOrder (P : Type*) extends PartialOrder P where
  /-- The distinguished jump operator on `P`. -/
  jump : P → P
  /-- Every element of `P` is strictly below its jump. -/
  lt_jump : ∀ p : P, p < jump p
  /-- The distinguished jump operator is weakly monotone. -/
  jump_mono : Monotone jump

/-- The distinguished `jump` operation of a `JumpPartialOrder` satisfies `IsJumpOperator`. -/
theorem JumpPartialOrder.isJumpOperator (P : Type*) [JumpPartialOrder P] :
    IsJumpOperator (JumpPartialOrder.jump (P := P)) :=
  ⟨JumpPartialOrder.lt_jump, JumpPartialOrder.jump_mono⟩

/-- Every `JumpPartialOrder` has no maximum element. -/
instance JumpPartialOrder.toNoMaxOrder (P : Type*) [JumpPartialOrder P] : NoMaxOrder P :=
  (JumpPartialOrder.isJumpOperator P).noMaxOrder

/-- Package a `PartialOrder` together with an `IsJumpOperator` witness into a
`JumpPartialOrder`. -/
@[instance_reducible]
def JumpPartialOrder.ofIsJumpOperator {P : Type*} [PartialOrder P] (j : P → P)
    (hj : IsJumpOperator j) : JumpPartialOrder P :=
  { ‹PartialOrder P› with jump := j, lt_jump := hj.lt, jump_mono := hj.monotone }

/-- `ℕ` admits a `JumpPartialOrder` structure extending its standard order via `Nat.succ`. -/
theorem nonempty_jumpPartialOrder_nat : Nonempty (JumpPartialOrder ℕ) :=
  ⟨JumpPartialOrder.ofIsJumpOperator Nat.succ isJumpOperator_succ⟩

end Defs

/-! ### Jump operators on upper semilattices without maximum -/

section SemilatticeSup

/-- Every upper semilattice without a maximum element admits a jump operator. -/
theorem exists_isJumpOperator_of_semilatticeSup {P : Type*} [SemilatticeSup P] [NoMaxOrder P] :
    ∃ j : P → P, IsJumpOperator j := by
  by_cases hne : Nonempty P
  · classical
    let wf : WellFounded (WellOrderingRel (α := P)) := WellOrderingRel.isWellOrder.wf
    have hS : ∀ p : P, ({x : P | ¬ x ≤ p}).Nonempty := fun p ↦
      let ⟨y, hy⟩ := exists_gt p; ⟨y, not_le_of_gt hy⟩
    let q : P → P := fun p ↦ wf.min {x : P | ¬ x ≤ p} (hS p)
    refine ⟨fun p ↦ p ⊔ q p, ⟨fun p ↦ ?_, fun p₁ p₂ hp ↦ ?_⟩⟩
    · refine lt_of_le_of_ne le_sup_left fun heq ↦ ?_
      exact wf.min_mem {x : P | ¬ x ≤ p} (hS p) (le_sup_right.trans_eq heq.symm)
    · refine sup_le (hp.trans le_sup_left) ?_
      have hqp₂_mem : q p₂ ∈ {x : P | ¬ x ≤ p₁} := fun hle ↦
        wf.min_mem {x : P | ¬ x ≤ p₂} (hS p₂) (hle.trans hp)
      rcases trichotomous_of WellOrderingRel (q p₁) (q p₂) with hlt | heq | hgt
      · by_cases hmem : q p₁ ∈ {x : P | ¬ x ≤ p₂}
        · exact False.elim (wf.not_lt_min {x : P | ¬ x ≤ p₂} hmem hlt)
        · exact (not_not.mp hmem).trans le_sup_left
      · exact heq ▸ le_sup_right
      · exact False.elim (wf.not_lt_min {x : P | ¬ x ≤ p₁} hqp₂_mem hgt)
  · have hempty : IsEmpty P := not_nonempty_iff.mp hne
    exact ⟨id, ⟨fun p ↦ hempty.elim p, monotone_id⟩⟩

end SemilatticeSup

/-! ### Strictly increasing cofinal $\omega$-chains and countable upper-directed posets -/

section CofinalAndCountableDirected

/-- Every partial order admitting a strictly increasing cofinal sequence `q : ℕ → P` admits a jump
operator, mapping each `p : P` to `q n` for the least `n : ℕ` with `p < q n`. -/
theorem exists_isJumpOperator_of_strictMono_cofinal {P : Type*} [PartialOrder P] {q : ℕ → P}
    (hq_mono : StrictMono q) (hq_cof : ∀ p : P, ∃ n : ℕ, p ≤ q n) :
    ∃ j : P → P, IsJumpOperator j := by
  classical
  have hex : ∀ p : P, ∃ n : ℕ, p < q n := fun p ↦
    let ⟨n, hn⟩ := hq_cof p; ⟨n + 1, hn.trans_lt (hq_mono (Nat.lt_succ_self n))⟩
  refine ⟨fun p ↦ q (Nat.find (hex p)), ⟨fun p ↦ Nat.find_spec (hex p), fun p₁ p₂ hp ↦ ?_⟩⟩
  exact hq_mono.monotone (Nat.find_min' (hex p₁) (hp.trans_lt (Nat.find_spec (hex p₂))))

/-- Every nonempty countable upper-directed partial order without a maximum element admits a
strictly increasing cofinal sequence `ℕ → P`. -/
theorem exists_strictMono_cofinal_of_countable_isDirected {P : Type*} [PartialOrder P]
    [Countable P] [Nonempty P] [IsDirected P (· ≤ ·)] [NoMaxOrder P] :
    ∃ q : ℕ → P, StrictMono q ∧ ∀ p : P, ∃ n : ℕ, p ≤ q n := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat P
  have hstep : ∀ x y : P, ∃ m : ℕ, x < e m ∧ y ≤ e m := fun x y ↦ by
    obtain ⟨u, hxu, hyu⟩ := directed_of (· ≤ ·) x y
    obtain ⟨v, huv⟩ := exists_gt u
    obtain ⟨m, rfl⟩ := he v
    exact ⟨m, hxu.trans_lt huv, hyu.trans huv.le⟩
  let q : ℕ → P := Nat.rec (e 0) fun n qn ↦ e (hstep qn (e (n + 1))).choose
  have hq_succ : ∀ n : ℕ, q n < q (n + 1) ∧ e (n + 1) ≤ q (n + 1) :=
    fun n ↦ (hstep (q n) (e (n + 1))).choose_spec
  refine ⟨q, strictMono_nat_of_lt_succ fun n ↦ (hq_succ n).1, fun p ↦ ?_⟩
  obtain ⟨k, rfl⟩ := he p
  rcases k with _ | n <;> [exact ⟨0, le_rfl⟩; exact ⟨n + 1, (hq_succ n).2⟩]

/-- Every countable upper-directed partial order without a maximum element admits a jump
operator. -/
theorem exists_isJumpOperator_of_countable_isDirected {P : Type*} [PartialOrder P]
    [Countable P] [IsDirected P (· ≤ ·)] [NoMaxOrder P] :
    ∃ j : P → P, IsJumpOperator j := by
  by_cases hne : Nonempty P
  · obtain ⟨q, hq_mono, hq_cof⟩ := exists_strictMono_cofinal_of_countable_isDirected (P := P)
    exact exists_isJumpOperator_of_strictMono_cofinal hq_mono hq_cof
  · have hempty : IsEmpty P := not_nonempty_iff.mp hne
    exact ⟨id, ⟨fun p ↦ hempty.elim p, monotone_id⟩⟩

private def natProdInterleave : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | 1 => (0, 0)
  | n + 2 =>
    if n % 2 = 0 then (0, n / 2 + 2)
    else ((Nat.unpair (n / 2)).1 + 1, (Nat.unpair (n / 2)).2)

private def natProdInterleaveInv : ℕ × ℕ → ℕ
  | (0, 0) => 1
  | (0, 1) => 0
  | (0, b + 2) => 2 * b + 2
  | (a + 1, b) => 2 * Nat.pair a b + 3

private lemma bijective_natProdInterleave : Function.Bijective natProdInterleave := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨natProdInterleaveInv, fun i ↦ ?_, fun ⟨a, b⟩ ↦ ?_⟩
  · match i with
    | 0 | 1 => rfl
    | n + 2 =>
      simp only [natProdInterleave]
      split_ifs with hn
      · simp only [natProdInterleaveInv]; omega
      · simp only [natProdInterleaveInv]; rw [Nat.pair_unpair]; omega
  · rcases a with _ | a
    · rcases b with _ | _ | b
      · rfl
      · rfl
      · have hm : (2 * b) % 2 = 0 := by omega
        have hd : (2 * b) / 2 = b := by omega
        simp [natProdInterleaveInv, natProdInterleave, hm, hd]
    · have hm : (2 * Nat.pair a b + 1) % 2 = 1 := by omega
      have hd : (2 * Nat.pair a b + 1) / 2 = Nat.pair a b := by omega
      simp [natProdInterleaveInv, natProdInterleave, hm, hd]

/-- Unrefined least-greater step sequence $q_0 = p_0$, $q_{n+1} = p_m$ with $m$ least satisfying
$q_n < p_m$. -/
noncomputable def leastGtStepChain {P : Type*} [LT P] (p : ℕ → P)
    (hgt : ∀ x : P, ∃ m : ℕ, x < p m) : ℕ → P := by
  classical
  exact Nat.rec (p 0) fun _ qn ↦ p (Nat.find (hgt qn))

/-- There exists a bijective enumeration `p : ℕ → ℕ × ℕ` of the upper-directed, maximum-free
partial order `ℕ × ℕ` for which `leastGtStepChain p hgt` is strictly increasing yet not cofinal in
`ℕ × ℕ`. -/
theorem exists_bijective_least_gt_step_not_cofinal :
    ∃ (p : ℕ → ℕ × ℕ) (hgt : ∀ x : ℕ × ℕ, ∃ m : ℕ, x < p m),
      Function.Bijective p ∧
      StrictMono (leastGtStepChain p hgt) ∧
      ¬ ∀ x : ℕ × ℕ, ∃ n : ℕ, x ≤ leastGtStepChain p hgt n := by
  classical
  have hgt : ∀ x : ℕ × ℕ, ∃ m : ℕ, x < natProdInterleave m := fun x ↦ by
    obtain ⟨m, hm⟩ := bijective_natProdInterleave.surjective (x.1 + 1, x.2 + 1)
    exact ⟨m, hm ▸ Prod.lt_iff.mpr (Or.inl ⟨by omega, by omega⟩)⟩
  refine ⟨natProdInterleave, hgt, bijective_natProdInterleave, ?_⟩
  have hq_eq : ∀ n : ℕ, leastGtStepChain natProdInterleave hgt n = (0, n + 1) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      have hcand : (0, n + 1) < natProdInterleave (2 * n + 2) := by
        have hm : (2 * n) % 2 = 0 := by omega
        have hd : (2 * n) / 2 = n := by omega
        simp only [natProdInterleave, hm, ↓reduceIte, hd, Prod.lt_iff]; omega
      have hmin : ∀ j < 2 * n + 2, ¬ (0, n + 1) < natProdInterleave j := by
        intro j hj hlt
        have hle := hlt.le
        match j with
        | 0 => simp [natProdInterleave] at hlt
        | 1 => simp [natProdInterleave] at hle
        | k + 2 =>
          simp only [natProdInterleave] at hle hlt
          split_ifs at hle hlt with hk
          · rw [Prod.lt_iff] at hlt; omega
          · simp only [Prod.mk_le_mk] at hle
            have hunp := Nat.unpair_right_le (k / 2); omega
      have hsucc : leastGtStepChain natProdInterleave hgt (n + 1) =
          natProdInterleave (Nat.find (hgt (leastGtStepChain natProdInterleave hgt n))) := by
        simp [leastGtStepChain]
      have hfind : Nat.find (hgt (leastGtStepChain natProdInterleave hgt n)) = 2 * n + 2 :=
        (Nat.find_eq_iff _).mpr ⟨ih ▸ hcand, fun j hj ↦ ih ▸ hmin j hj⟩
      rw [hsucc, hfind]
      have hm : (2 * n) % 2 = 0 := by omega
      have hd : (2 * n) / 2 = n := by omega
      simp [natProdInterleave, hm, hd]
  refine ⟨fun a b hab ↦ ?_, fun hcof ↦ ?_⟩
  · rw [hq_eq a, hq_eq b, Prod.lt_iff]; omega
  · obtain ⟨n, hn⟩ := hcof (1, 0); rw [hq_eq n, Prod.mk_le_mk] at hn; omega

end CofinalAndCountableDirected

end Papers.arxiv_2402_13163
