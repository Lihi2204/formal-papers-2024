module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Alexis de Colnet, Friedrich
   Slivovsky, Stefan Szeider, "Hardness of Random Reordered Encodings of Parity for Resolution
   and CDCL", arXiv:2402.00542, https://arxiv.org/abs/2402.00542. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00542.DRATTreeOps
public import Papers.arxiv_2402_00542.ParityFormulas
public import Papers.arxiv_2402_00542.ProofSystems
public import Papers.arxiv_2402_00542.XorClauses
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Linear Resolution Refutations of Aligned Parity Systems & Proof-System Bridges

This module supplies the resolution-refutation backends used in Section *Sorting and Upper Bounds*
(lines 1020–1177) of `arXiv:2402.00542`:

* **Bridge lemmas**: `ERProof.comp_isProof_clauseEquiv`, `erRefutesInSize_of_covered_refutable`,
  and `dratMinusRefutesInSize_of_dratPerm_refutable`.
* **Unified prefix-frontier engine** (`flipOptLit`, `incOrder`, `chainFrontier`,
  `chain_prefix_delta`): tracks a `≤ 2`-variable frontier for each ordered parity chain as input
  variables are absorbed in increasing order.
* **Aligned `rPar` resolution refutation** (`aligned_rPar_refutableInSize`): `≤ 512 * n + 16`
  resolution lines for any aligned contradictory pair of parity chains.
* **Aligned `rAddPar` resolution refutation** (`aligned_rAddPar_refutableInSize`): `≤ 2048 * n + 32`
  resolution lines for any aligned 3-chain parity addition system (for arbitrary flip position
  `k₀` in the third chain `A ∆ B` when `#(A ∆ B) ≥ 1`).
-/

public section

namespace Papers.arxiv_2402_00542

open Cslib Cslib.Logic.PL Finset

/-! ### Bridge Lemmas: Replaying Resolution on DRAT⁻ and ER Proofs -/

section Bridges

private theorem clauseEquiv_nil_iff {V : Type*} {d : Clause V} : ClauseEquiv [] d ↔ d = [] := by
  constructor
  · intro h
    cases d with
    | nil => rfl
    | cons l _ => exact absurd ((h.mem_iff l).2 List.mem_cons_self) (by simp)
  · rintro rfl; exact ClauseEquiv.refl []

variable {V : Type*} [DecidableEq V]

private theorem isProof_of_forall_mem {φ : CNF V} :
    ∀ {ks : CNF V}, (∀ c ∈ ks, c ∈ φ) → φ.IsProof ks
  | [], _ => .nil
  | c :: _, h =>
    (isProof_of_forall_mem fun d hd => h d (List.mem_cons_of_mem _ hd)).mem
      (h c List.mem_cons_self)

/-- Replay any resolution proof `ks` from `ψ` on top of an Extended Resolution proof `ERProof φ ls`
whenever every clause of `ψ` has a `ClauseEquiv` counterpart in `ls`, adding at most `ks.length`
new resolution lines and preserving `ClauseEquiv` coverage of all lines in `ks`. -/
theorem ERProof.comp_isProof_clauseEquiv {φ ψ ls ks : CNF V}
    (hp : ERProof φ ls) (hψ : ψ.IsProof ks)
    (hcov : ∀ c ∈ ψ, ∃ d ∈ ls, ClauseEquiv c d) :
    ∃ ext : CNF V, ERProof φ (ext ++ ls) ∧ ext.length ≤ ks.length ∧
      ∀ c ∈ ks, ∃ d ∈ ext ++ ls, ClauseEquiv c d := by
  induction hψ with
  | nil => exact ⟨[], hp, le_rfl, fun _ h => by simp at h⟩
  | @mem ks c _ hc ih =>
    obtain ⟨ext, hp', hlen, hcov'⟩ := ih
    refine ⟨ext, hp', hlen.trans (Nat.le_succ _), fun cl hcl => ?_⟩
    rcases List.mem_cons.1 hcl with rfl | hcl'
    · obtain ⟨d, hd, heq⟩ := hcov cl hc
      exact ⟨d, List.mem_append_right _ hd, heq⟩
    · exact hcov' cl hcl'
  | @resolvent ks c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
    obtain ⟨ext, hp', hlen, hcov'⟩ := ih
    obtain ⟨d₁, hd₁, heq₁⟩ := hcov' c₁ h₁
    obtain ⟨d₂, hd₂, heq₂⟩ := hcov' c₂ h₂
    have hdv₁ : (v, true) ∈ d₁ := (heq₁.mem_iff _).1 hv₁
    have hdv₂ : (v, false) ∈ d₂ := (heq₂.mem_iff _).1 hv₂
    refine ⟨d₁.resolvent d₂ v :: ext, hp'.resolvent v hd₁ hd₂ hdv₁ hdv₂,
      Nat.succ_le_succ hlen, fun cl hcl => ?_⟩
    rcases List.mem_cons.1 hcl with rfl | hcl'
    · exact ⟨d₁.resolvent d₂ v, List.mem_cons_self, heq₁.resolvent heq₂⟩
    · obtain ⟨d, hd, heq⟩ := hcov' cl hcl'
      exact ⟨d, List.mem_cons_of_mem _ hd, heq⟩

/-- If an ER proof `ls` from `φ.relabel Sum.inl` covers (up to `ClauseEquiv`) a formula `ψ` with
a resolution refutation of size `s`, then `φ` has an ER refutation of size `ls.length + s`. -/
theorem erRefutesInSize_of_covered_refutable {φ : CNF V} {ψ ls : CNF (V ⊕ ℕ)} {s : ℕ}
    (hp : ERProof (φ.relabel Sum.inl) ls) (hψ : ψ.RefutableInSize s)
    (hcov : ∀ c ∈ ψ, ∃ d ∈ ls, ClauseEquiv c d) :
    ERRefutesInSize φ (ls.length + s) := by
  obtain ⟨ks, hks, hnil, hlen⟩ := hψ
  obtain ⟨ext, hp', hext_len, hcov'⟩ := hp.comp_isProof_clauseEquiv hks hcov
  obtain ⟨d, hd, heq⟩ := hcov' [] hnil
  have hdnil : d = [] := clauseEquiv_nil_iff.1 heq
  exact ⟨ext ++ ls, hp', hdnil ▸ hd, by rw [List.length_append]; omega⟩

private theorem dratMinusDerives_vars_target {allowed : Finset V} {φ ψ : CNF V} {k : ℕ}
    (hd : DRATMinusDerives allowed φ ψ k)
    (hφ : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ allowed) :
    ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ allowed := by
  induction hd with
  | refl => exact hφ
  | step _ hvars _ ih => exact ih hvars

/-- Composing a `DRATPerm` derivation from `φ` to `ψ` (using only variables of `φ`) with a
resolution refutation of `ψ` yields a DRAT⁻ refutation of `φ`. -/
theorem dratMinusRefutesInSize_of_dratPerm_refutable {φ ψ : CNF V} {k s : ℕ}
    (hder : DRATPerm φ.vars.toFinset φ ψ k) (hψ : ψ.RefutableInSize s) :
    DRATMinusRefutesInSize φ (k + s) := by
  obtain ⟨ψ', m, hm, hperm, hd⟩ := hder
  have hψ' : CNF.RefutableInSize ψ' s :=
    refutableInSize_of_forall_clauseEquiv
      (fun c hc => ⟨c, hperm.subset hc, ClauseEquiv.refl c⟩) hψ
  obtain ⟨ls, hls, hnil, hlen⟩ := hψ'
  have hφ_vars : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ φ.vars.toFinset := fun c hc l hl =>
    List.mem_toFinset.2 (CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩)
  have hψ'_vars := dratMinusDerives_vars_target hd hφ_vars
  have hd2 := dratMinusDerives_of_isProof hψ'_vars hls
  exact ⟨ls ++ ψ', m + ls.length, by omega, hd.trans hd2, List.mem_append_left _ hnil⟩

end Bridges

/-! ### Unified Single-Chain Prefix Frontier Engine for Linear Resolution Refutations -/

section AlignedResolution

/-- Literal tuple `Y : Fin m → V` with positive polarities everywhere except optionally flipping
position `k₀` when `flip = some k₀`. -/
@[expose] def flipOptLit {V : Type*} (m : ℕ) (flip : Option (Fin m)) (Y : Fin m → V) :
    Fin m → Literal V :=
  fun k => (Y k, decide (flip ≠ some k))

@[simp] theorem flipOptLit_fst {V : Type*} (m : ℕ) (flip : Option (Fin m)) (Y : Fin m → V)
    (k : Fin m) : (flipOptLit m flip Y k).1 = Y k := rfl

theorem flipOptLit_snd {V : Type*} (m : ℕ) (flip : Option (Fin m)) (Y : Fin m → V)
    (k : Fin m) : (flipOptLit m flip Y k).2 = decide (flip ≠ some k) := rfl

/-- Strictly increasing enumeration `Fin #S ≃ S` of a finite subset `S ⊆ Fin n`. -/
def incOrder {n : ℕ} (S : Finset (Fin n)) : Fin #S ≃ S :=
  (S.orderIsoOfFin rfl).toEquiv

/-- `incOrder S` is strictly monotone in `Fin n`. -/
theorem incOrder_strictMono {n : ℕ} (S : Finset (Fin n)) :
    StrictMono (fun k : Fin #S => (incOrder S k).1) :=
  fun _ _ h => (S.orderIsoOfFin rfl).strictMono h

/-- Clause count upper bound for any standard linear parity chain: `≤ 4 * m + 4`. -/
theorem length_parityChain_le {V : Type*} (m : ℕ) (X : Fin m → Literal V) (T : Fin (m - 3) → V) :
    (parityChain m X T).length ≤ 4 * m + 4 := by
  match m with
  | 0 => simp [parityChain_zero]
  | 1 => simp [parityChain_one]
  | 2 => simp [parityChain_two, xor2_eq]
  | 3 => simp [parityChain_three, xor3_eq]
  | k + 4 =>
    simp only [parityChain_add_four, List.length_append, List.length_flatMap]
    have h4 : ∀ a b c : Literal V, (xor3 a b c).length = 4 := fun a b c => by simp [xor3_eq]
    have hsum : ((List.finRange k).map fun j =>
        (xor3 (T ⟨j.val, by omega⟩, true) (X ⟨j.val + 2, by omega⟩)
          (T ⟨j.val + 1, by omega⟩, true)).length).sum = 4 * k := by
      have hconst : ∀ j ∈ List.finRange k,
          (xor3 (T ⟨j.val, by omega⟩, true) (X ⟨j.val + 2, by omega⟩)
            (T ⟨j.val + 1, by omega⟩, true)).length = 4 := fun j _ => h4 _ _ _
      rw [List.map_congr_left hconst, List.map_const', List.sum_replicate,
        List.length_finRange, smul_eq_mul]
      ring
    rw [hsum, h4, h4]
    omega

private theorem coversParity_of_unit {V : Type*} {ls : CNF V} {a : V} {b : Bool}
    (hmem : [(a, b)] ∈ ls) : CoversParity ls {a} b := by
  classical
  intro y hy
  refine ⟨[(a, b)], hmem, fun l hl => ?_⟩
  simp only [List.mem_singleton] at hl
  subst hl
  rw [Clause.mem_exclude]
  have hpa : parityOn ({a} : Finset V) y = y a := by simp [parityOn_eq_sum]
  rw [hpa] at hy
  exact ⟨Finset.mem_singleton_self a, by cases h : y a <;> cases b <;> simp_all⟩

variable {V : Type*} [DecidableEq V]

private theorem coversParity_of_xor2 {ls : CNF V} {a b : V} (hab : a ≠ b) {sa sb : Bool}
    (hsub : ∀ cl ∈ xor2 (a, sa) (b, sb), cl ∈ ls) :
    CoversParity ls {a, b} (!sa ^^ !sb) := by
  intro y hy
  have hpar : parityOn ({a, b} : Finset V) y = (y a ^^ y b) := by
    have ha : a ∉ ({b} : Finset V) := by simp [hab]
    simp only [parityOn_eq_sum, Finset.sum_insert ha, Finset.sum_singleton]
    cases y a <;> cases y b <;> decide
  rw [hpar] at hy
  have hcases : (y a = sa ∧ y b = !sb) ∨ (y a = !sa ∧ y b = sb) := by
    cases sa <;> cases sb <;> cases h1 : y a <;> cases h2 : y b <;> simp_all
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine ⟨[(a, !sa), (b, sb)], hsub _ (by simp [xor2_eq, Std.Sat.Literal.negate]), fun l hl => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rw [Clause.mem_exclude]
    rcases hl with rfl | rfl
    · exact ⟨by simp, by simp [ha]⟩
    · exact ⟨by simp, by simp [hb]⟩
  · refine ⟨[(a, sa), (b, !sb)], hsub _ (by simp [xor2_eq, Std.Sat.Literal.negate]), fun l hl => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rw [Clause.mem_exclude]
    rcases hl with rfl | rfl
    · exact ⟨by simp, by simp [ha]⟩
    · exact ⟨by simp, by simp [hb]⟩

private theorem coversParity_of_xor3 {ls : CNF V} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {sa sb sc : Bool}
    (hsub : ∀ cl ∈ xor3 (a, sa) (b, sb) (c, sc), cl ∈ ls) :
    CoversParity ls {a, b, c} (!sa ^^ !sb ^^ !sc) := by
  refine coversParity_of_parityOnEq fun d hd => ?_
  obtain ⟨cl, hcl, heq⟩ := (xor3_clauseEquiv_parityOnEq hab hac hbc sa sb sc).2 d hd
  exact ⟨cl, hsub cl hcl, fun l hl => (heq.mem_iff l).2 hl⟩

/-- Prefix frontier of a parity chain of length `m` after absorbing the first `r` input variables.
Always has cardinality at most `2`. -/
private def chainFrontier (m : ℕ) (Y : Fin m → V) (T : Fin (m - 3) → V) (r : ℕ) : Finset V :=
  if h0 : r = 0 ∨ m ≤ r then ∅
  else if h1 : r = 1 then {Y ⟨0, by omega⟩}
  else if hm : m = 3 then {Y ⟨0, by omega⟩, Y ⟨1, by omega⟩}
  else if hr : r ≤ m - 2 then {T ⟨r - 2, by omega⟩}
  else {T ⟨m - 4, by omega⟩, Y ⟨m - 2, by omega⟩}

private theorem card_chainFrontier_le_two (m : ℕ) (Y : Fin m → V) (T : Fin (m - 3) → V) (r : ℕ) :
    #(chainFrontier m Y T r) ≤ 2 := by
  unfold chainFrontier
  split_ifs
  · simp
  · simp
  · exact Finset.card_le_two
  · simp
  · exact Finset.card_le_two

private theorem chainFrontier_zero (m : ℕ) (Y : Fin m → V) (T : Fin (m - 3) → V) :
    chainFrontier m Y T 0 = ∅ := by
  simp [chainFrontier]

private theorem chainFrontier_of_ge (m : ℕ) (Y : Fin m → V) (T : Fin (m - 3) → V) {r : ℕ}
    (hr : m ≤ r) : chainFrontier m Y T r = ∅ := by
  simp [chainFrontier, hr]

/-- The step index `r < m` at which the gate containing `k₀` is absorbed into the frontier. -/
private def flipStepIndex (m : ℕ) (k₀ : Fin m) : ℕ :=
  if m ≤ 3 then m - 1
  else if k₀.val ≤ 1 then 1
  else if k₀.val ≤ m - 3 then k₀.val
  else m - 1

private theorem flipStepIndex_lt {m : ℕ} (k₀ : Fin m) : flipStepIndex m k₀ < m := by
  unfold flipStepIndex
  have := k₀.isLt
  split_ifs <;> omega

/-- Parity accumulated by the chain after `r` steps: flips from `false` to `true` at
`r = flipStepIndex m k₀ + 1` when `flip = some k₀`, and stays `false` when `flip = none`. -/
private def chainPrefixParity (m : ℕ) (flip : Option (Fin m)) (r : ℕ) : Bool :=
  match flip with
  | none => false
  | some k₀ => decide (flipStepIndex m k₀ < r)

private theorem chainPrefixParity_zero (m : ℕ) (flip : Option (Fin m)) :
    chainPrefixParity m flip 0 = false := by
  cases flip <;> simp [chainPrefixParity]

private theorem chainPrefixParity_of_some_ge {m : ℕ} (k₀ : Fin m) {r : ℕ} (hr : m ≤ r) :
    chainPrefixParity m (some k₀) r = true := by
  simp only [chainPrefixParity, decide_eq_true_eq]
  exact lt_of_lt_of_le (flipStepIndex_lt k₀) hr

private theorem chainPrefixParity_step_eq (m : ℕ) (flip : Option (Fin m)) (r : ℕ) :
    (chainPrefixParity m flip r ^^ chainPrefixParity m flip (r + 1)) =
      match flip with
      | none => false
      | some k₀ => decide (r = flipStepIndex m k₀) := by
  cases flip with
  | none => rfl
  | some k₀ =>
    simp only [chainPrefixParity]
    by_cases h1 : flipStepIndex m k₀ < r
    · have h2 : flipStepIndex m k₀ < r + 1 := by omega
      have h3 : r ≠ flipStepIndex m k₀ := by omega
      simp [h1, h2, h3]
    · by_cases h2 : r = flipStepIndex m k₀
      · subst h2; simp
      · have h3 : ¬ flipStepIndex m k₀ < r + 1 := by omega
        simp [h1, h2, h3]

private theorem symmDiff_2_eq (a b : V) (hab : a ≠ b) :
    symmDiff ({a} : Finset V) (symmDiff ∅ {b}) = {a, b} := by
  ext v; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.notMem_empty,
    Finset.mem_insert]
  by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all

private theorem symmDiff_3_eq_a (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    symmDiff ({a} : Finset V) (symmDiff ({c} : Finset V) {b}) = {a, b, c} := by
  ext v; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  by_cases h1 : v = a <;> by_cases h2 : v = b <;> by_cases h3 : v = c <;> simp_all

private theorem symmDiff_3_eq_b (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    symmDiff ({a, b} : Finset V) (symmDiff ∅ {c}) = {a, b, c} := by
  ext v; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.notMem_empty,
    Finset.mem_insert]
  by_cases h1 : v = a <;> by_cases h2 : v = b <;> by_cases h3 : v = c <;> simp_all

private theorem symmDiff_pair_cancel (a b : V) (hab : a ≠ b) :
    symmDiff ({a} : Finset V) (symmDiff ({a, b} : Finset V) {b}) = ∅ := by
  ext v; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert,
    Finset.notMem_empty]
  by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all

private theorem symmDiff_step1 {α : Type*} [DecidableEq α] (A A' B C X : Finset α) :
    symmDiff (symmDiff A (symmDiff B C)) (symmDiff A (symmDiff A' X)) =
      symmDiff (symmDiff A' X) (symmDiff B C) := by
  rw [symmDiff_comm A (symmDiff B C), symmDiff_assoc, ← symmDiff_assoc A A, symmDiff_self,
    bot_symmDiff, symmDiff_comm]

private theorem symmDiff_step2 {α : Type*} [DecidableEq α] (A' B B' C X : Finset α) :
    symmDiff (symmDiff (symmDiff A' X) (symmDiff B C)) (symmDiff B (symmDiff B' X)) =
      symmDiff A' (symmDiff B' C) := by
  have h1 : symmDiff (symmDiff A' X) (symmDiff B C) =
      symmDiff B (symmDiff (symmDiff A' X) C) := by
    rw [symmDiff_comm B C, ← symmDiff_assoc, symmDiff_comm _ B, symmDiff_assoc]
  rw [h1, symmDiff_comm B _, symmDiff_assoc, ← symmDiff_assoc B B, symmDiff_self, bot_symmDiff]
  have h2 : symmDiff (symmDiff (symmDiff A' X) C) (symmDiff B' X) =
      symmDiff A' (symmDiff B' C) := by
    calc symmDiff (symmDiff (symmDiff A' X) C) (symmDiff B' X)
        = symmDiff (symmDiff A' C) (symmDiff X (symmDiff B' X)) := by
          rw [symmDiff_assoc A' X C, symmDiff_comm X C, ← symmDiff_assoc A' C X, symmDiff_assoc]
      _ = symmDiff (symmDiff A' C) B' := by
          rw [symmDiff_comm B' X, ← symmDiff_assoc X X B', symmDiff_self, bot_symmDiff]
      _ = symmDiff A' (symmDiff B' C) := by
          rw [symmDiff_assoc, symmDiff_comm C B']
  exact h2

private theorem symmDiff_two_step1 {α : Type*} [DecidableEq α] (A A' B X : Finset α) :
    symmDiff (symmDiff A B) (symmDiff A (symmDiff A' X)) = symmDiff (symmDiff A' X) B := by
  rw [symmDiff_comm A B, symmDiff_assoc, ← symmDiff_assoc A A, symmDiff_self, bot_symmDiff,
    symmDiff_comm]

private theorem symmDiff_two_step2 {α : Type*} [DecidableEq α] (A' B B' X : Finset α) :
    symmDiff (symmDiff (symmDiff A' X) B) (symmDiff B (symmDiff B' X)) = symmDiff A' B' := by
  rw [symmDiff_assoc, ← symmDiff_assoc B B, symmDiff_self, bot_symmDiff, symmDiff_assoc,
    symmDiff_comm B' X, ← symmDiff_assoc X X B', symmDiff_self, bot_symmDiff]

private theorem symmDiff_rearr_ac {α : Type*} [DecidableEq α] (A B C : Finset α) :
    symmDiff A (symmDiff B C) = symmDiff A (symmDiff C B) := by
  rw [symmDiff_comm B C]

private theorem symmDiff_rearr_bc {α : Type*} [DecidableEq α] (A B C : Finset α) :
    symmDiff A (symmDiff B C) = symmDiff B (symmDiff C A) := by
  rw [symmDiff_comm A _, symmDiff_assoc]

/-- **Core single-chain frontier delta lemma**: advancing one input position `r → r + 1` in any
parity chain `parityChain m (flipOptLit m flip Y) T` (for any `m ≥ 1`, any `flip : Option (Fin m)`)
corresponds to XOR-adding a delta set `Δ` of size `≤ 3` whose parity `b_Δ` is already covered
directly by a single gate (or vacuously `∅, false`) in `ls`. -/
private theorem chain_prefix_delta {m : ℕ} {Y : Fin m → V} {T : Fin (m - 3) → V}
    (hY : Function.Injective Y) (hT : Function.Injective T) (hYT : ∀ i j, Y i ≠ T j)
    (flip : Option (Fin m)) {ls : CNF V}
    (hsub : ∀ c ∈ parityChain m (flipOptLit m flip Y) T, c ∈ ls)
    (r : ℕ) (hr : r < m) :
    #(symmDiff (chainFrontier m Y T r) (symmDiff (chainFrontier m Y T (r + 1)) {Y ⟨r, hr⟩})) ≤ 3 ∧
    CoversParity ls
      (symmDiff (chainFrontier m Y T r) (symmDiff (chainFrontier m Y T (r + 1)) {Y ⟨r, hr⟩}))
      (chainPrefixParity m flip r ^^ chainPrefixParity m flip (r + 1)) := by
  match m, Y, T, hY, hT, hYT, flip, hsub, r, hr with
  | 0, _, _, _, _, _, _, _, _, hr => omega
  | 1, Y, T, _, _, _, flip, hsub, r, hr =>
    have hr0 : r = 0 := by omega
    subst hr0
    have hD : symmDiff (chainFrontier 1 Y T 0) (symmDiff (chainFrontier 1 Y T 1) {Y ⟨0, hr⟩}) =
        {Y 0} := by
      rw [chainFrontier_zero, chainFrontier_of_ge 1 Y T le_rfl, bot_eq_empty.symm,
        bot_symmDiff, bot_symmDiff]
      rfl
    have hb : (chainPrefixParity 1 flip 0 ^^ chainPrefixParity 1 flip 1) =
        !decide (flip ≠ some 0) := by
      rw [chainPrefixParity_step_eq]
      cases flip with
      | none => rfl
      | some k₀ =>
        have hk0 : k₀ = 0 := Subsingleton.elim _ _
        subst hk0; simp [flipStepIndex]
    rw [hD, hb]
    have hmem : [(Y 0, !decide (flip ≠ some 0))] ∈ ls :=
      hsub _ (by simp [parityChain_one, flipOptLit, Std.Sat.Literal.negate])
    exact ⟨by simp, coversParity_of_unit hmem⟩
  | 2, Y, T, hY, _, _, flip, hsub, r, hr =>
    have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with rfl | rfl
    · have hD : symmDiff (chainFrontier 2 Y T 0) (symmDiff (chainFrontier 2 Y T 1) {Y ⟨0, hr⟩}) =
          ∅ := by
        have hf1 : chainFrontier 2 Y T 1 = {Y 0} := by simp [chainFrontier]
        rw [chainFrontier_zero, hf1, show (⟨0, hr⟩ : Fin 2) = 0 from rfl, symmDiff_self,
          bot_eq_empty, symmDiff_self, bot_eq_empty]
      have hb : (chainPrefixParity 2 flip 0 ^^ chainPrefixParity 2 flip 1) = false := by
        rw [chainPrefixParity_step_eq]; cases flip with
        | none => rfl
        | some k₀ => simp [flipStepIndex]
      rw [hD, hb]
      exact ⟨by simp, coversParity_empty_false ls⟩
    · have hD : symmDiff (chainFrontier 2 Y T 1) (symmDiff (chainFrontier 2 Y T 2) {Y ⟨1, hr⟩}) =
          {Y 0, Y 1} := by
        have hf1 : chainFrontier 2 Y T 1 = {Y 0} := by simp [chainFrontier]
        rw [hf1, chainFrontier_of_ge 2 Y T le_rfl, show (⟨1, hr⟩ : Fin 2) = 1 from rfl]
        exact symmDiff_2_eq (Y 0) (Y 1) (hY.ne (by decide))
      have hb : (chainPrefixParity 2 flip 1 ^^ chainPrefixParity 2 flip 2) =
          (!decide (flip ≠ some 0) ^^ !decide (flip ≠ some 1)) := by
        rw [chainPrefixParity_step_eq]; cases flip with
        | none => rfl
        | some k₀ => fin_cases k₀ <;> simp [flipStepIndex]
      rw [hD, hb]
      exact ⟨Finset.card_le_two.trans (by omega),
        coversParity_of_xor2 (hY.ne (by decide : (0 : Fin 2) ≠ 1))
          (fun cl hcl => hsub cl (by simpa [parityChain_two, flipOptLit] using hcl))⟩
  | 3, Y, T, hY, _, _, flip, hsub, r, hr =>
    have hr012 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr012 with rfl | rfl | rfl
    · have hD : symmDiff (chainFrontier 3 Y T 0) (symmDiff (chainFrontier 3 Y T 1) {Y ⟨0, hr⟩}) =
          ∅ := by
        have hf1 : chainFrontier 3 Y T 1 = {Y 0} := by simp [chainFrontier]
        rw [chainFrontier_zero, hf1, show (⟨0, hr⟩ : Fin 3) = 0 from rfl, symmDiff_self,
          bot_eq_empty, symmDiff_self, bot_eq_empty]
      have hb : (chainPrefixParity 3 flip 0 ^^ chainPrefixParity 3 flip 1) = false := by
        rw [chainPrefixParity_step_eq]; cases flip with
        | none => rfl
        | some k₀ => simp [flipStepIndex]
      rw [hD, hb]; exact ⟨by simp, coversParity_empty_false ls⟩
    · have hD : symmDiff (chainFrontier 3 Y T 1) (symmDiff (chainFrontier 3 Y T 2) {Y ⟨1, hr⟩}) =
          ∅ := by
        have hf1 : chainFrontier 3 Y T 1 = {Y 0} := by simp [chainFrontier]
        have hf2 : chainFrontier 3 Y T 2 = {Y 0, Y 1} := by simp [chainFrontier]
        rw [hf1, hf2, show (⟨1, hr⟩ : Fin 3) = 1 from rfl]
        exact symmDiff_pair_cancel (Y 0) (Y 1) (hY.ne (by decide))
      have hb : (chainPrefixParity 3 flip 1 ^^ chainPrefixParity 3 flip 2) = false := by
        rw [chainPrefixParity_step_eq]; cases flip with
        | none => rfl
        | some k₀ => simp [flipStepIndex]
      rw [hD, hb]; exact ⟨by simp, coversParity_empty_false ls⟩
    · have hD : symmDiff (chainFrontier 3 Y T 2) (symmDiff (chainFrontier 3 Y T 3) {Y ⟨2, hr⟩}) =
          {Y 0, Y 1, Y 2} := by
        have hf2 : chainFrontier 3 Y T 2 = {Y 0, Y 1} := by simp [chainFrontier]
        rw [hf2, chainFrontier_of_ge 3 Y T le_rfl, show (⟨2, hr⟩ : Fin 3) = 2 from rfl]
        exact symmDiff_3_eq_b (Y 0) (Y 1) (Y 2) (hY.ne (by decide))
          (hY.ne (by decide)) (hY.ne (by decide))
      have hb : (chainPrefixParity 3 flip 2 ^^ chainPrefixParity 3 flip 3) =
          (!decide (flip ≠ some 0) ^^ !decide (flip ≠ some 1) ^^ !decide (flip ≠ some 2)) := by
        rw [chainPrefixParity_step_eq]; cases flip with
        | none => rfl
        | some k₀ => fin_cases k₀ <;> simp [flipStepIndex]
      rw [hD, hb]
      exact ⟨Finset.card_le_three,
        coversParity_of_xor3 (hY.ne (by decide : (0 : Fin 3) ≠ 1))
          (hY.ne (by decide : (0 : Fin 3) ≠ 2)) (hY.ne (by decide : (1 : Fin 3) ≠ 2))
          (fun cl hcl => hsub cl (by simpa [parityChain_three, flipOptLit] using hcl))⟩
  | k + 4, Y, T, hY, hT, hYT, flip, hsub, r, hr =>
    have hneq_Y : ∀ a b : Fin (k + 4), a.val ≠ b.val → Y a ≠ Y b :=
      fun _ _ h => hY.ne fun heq => h (congrArg Fin.val heq)
    have hneq_T : ∀ a b : Fin (k + 1), a.val ≠ b.val → T a ≠ T b :=
      fun _ _ h => hT.ne fun heq => h (congrArg Fin.val heq)
    by_cases hr0 : r = 0
    · subst hr0
      have hf1 : chainFrontier (k + 4) Y T 1 = {Y ⟨0, by omega⟩} := by simp [chainFrontier]
      have hD : symmDiff (chainFrontier (k + 4) Y T 0)
          (symmDiff (chainFrontier (k + 4) Y T 1) {Y ⟨0, hr⟩}) = ∅ := by
        rw [chainFrontier_zero, hf1, symmDiff_self, bot_eq_empty, symmDiff_self, bot_eq_empty]
      have hb : (chainPrefixParity (k + 4) flip 0 ^^ chainPrefixParity (k + 4) flip 1) = false := by
        rw [chainPrefixParity_step_eq]; cases flip with
        | none => rfl
        | some k₀ =>
          have hpos : 0 ≠ flipStepIndex (k + 4) k₀ := by
            unfold flipStepIndex; split_ifs <;> omega
          simp [hpos]
      rw [hD, hb]; exact ⟨by simp, coversParity_empty_false ls⟩
    · by_cases hr1 : r = 1
      · subst hr1
        have hf1 : chainFrontier (k + 4) Y T 1 = {Y ⟨0, by omega⟩} := by simp [chainFrontier]
        have hf2 : chainFrontier (k + 4) Y T 2 = {T ⟨0, by omega⟩} := by
          unfold chainFrontier
          simp only [show ¬(2 = 0 ∨ k + 4 ≤ 2) by omega, show (2 : ℕ) ≠ 1 by omega,
            show k + 4 ≠ 3 by omega, show 2 ≤ k + 4 - 2 by omega, ↓reduceDIte]
        have hD : symmDiff (chainFrontier (k + 4) Y T 1)
            (symmDiff (chainFrontier (k + 4) Y T 2) {Y ⟨1, hr⟩}) =
            {Y 0, Y 1, T ⟨0, by omega⟩} := by
          rw [hf1, hf2]
          exact symmDiff_3_eq_a _ _ _ (hneq_Y 0 1 (by simp))
            (hYT 0 ⟨0, by omega⟩) (hYT 1 ⟨0, by omega⟩)
        have hb : (chainPrefixParity (k + 4) flip 1 ^^ chainPrefixParity (k + 4) flip 2) =
            (!decide (flip ≠ some 0) ^^ !decide (flip ≠ some 1) ^^ !true) := by
          rw [chainPrefixParity_step_eq]; cases flip with
          | none => rfl
          | some k₀ =>
            by_cases hk0 : k₀.val = 0
            · have hk_eq : k₀ = 0 := Fin.ext hk0
              rw [hk_eq]
              have hfs : flipStepIndex (k + 4) 0 = 1 := by
                unfold flipStepIndex; simp [show ¬(k + 4 ≤ 3) by omega]
              have hne01 : (0 : Fin (k + 4)) ≠ 1 := by
                intro h; have := congrArg Fin.val h; simp at this
              simp [hfs, hne01]
            · by_cases hk1 : k₀.val = 1
              · have hk_eq : k₀ = 1 := Fin.ext hk1
                rw [hk_eq]
                have hfs : flipStepIndex (k + 4) 1 = 1 := by
                  unfold flipStepIndex; simp [show ¬(k + 4 ≤ 3) by omega]
                have hne10 : (1 : Fin (k + 4)) ≠ 0 := by
                  intro h; have := congrArg Fin.val h; simp at this
                simp [hfs, hne10]
              · have hne0 : k₀ ≠ 0 := fun h => hk0 (by rw [h]; rfl)
                have hne1 : k₀ ≠ 1 := fun h => hk1 (by rw [h]; simp)
                have hfs : 1 ≠ flipStepIndex (k + 4) k₀ := by
                  unfold flipStepIndex; split_ifs <;> omega
                simp [hne0, hne1, hfs]
        rw [hD, hb]
        have hgate : ∀ cl ∈ xor3 (Y 0, decide (flip ≠ some 0))
            (Y 1, decide (flip ≠ some 1))
            (T ⟨0, by omega⟩, true), cl ∈ ls := fun cl hcl =>
          hsub cl (List.mem_append_left _ (List.mem_append_left _ hcl))
        exact ⟨Finset.card_le_three,
          coversParity_of_xor3 (hneq_Y 0 1 (by simp))
            (hYT 0 ⟨0, by omega⟩) (hYT 1 ⟨0, by omega⟩) hgate⟩
      · by_cases hmid : r ≤ k + 1
        · have hfr : chainFrontier (k + 4) Y T r = {T ⟨r - 2, by omega⟩} := by
            unfold chainFrontier
            simp only [show ¬(r = 0 ∨ k + 4 ≤ r) by omega, hr1, show k + 4 ≠ 3 by omega,
              show r ≤ k + 4 - 2 by omega, ↓reduceDIte]
          have hfr1 : chainFrontier (k + 4) Y T (r + 1) = {T ⟨r - 1, by omega⟩} := by
            unfold chainFrontier
            simp only [show ¬(r + 1 = 0 ∨ k + 4 ≤ r + 1) by omega, show r + 1 ≠ 1 by omega,
              show k + 4 ≠ 3 by omega, show r + 1 ≤ k + 4 - 2 by omega, ↓reduceDIte]
            exact congrArg (fun x => ({T x} : Finset V)) (Fin.ext (by dsimp; omega))
          have hD : symmDiff (chainFrontier (k + 4) Y T r)
              (symmDiff (chainFrontier (k + 4) Y T (r + 1)) {Y ⟨r, hr⟩}) =
              {T ⟨r - 2, by omega⟩, Y ⟨r, hr⟩, T ⟨r - 1, by omega⟩} := by
            rw [hfr, hfr1]
            exact symmDiff_3_eq_a _ _ _ (hYT ⟨r, hr⟩ ⟨r - 2, by omega⟩).symm
              (hneq_T ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩ (by dsimp; omega))
              (hYT ⟨r, hr⟩ ⟨r - 1, by omega⟩)
          have hb : (chainPrefixParity (k + 4) flip r ^^ chainPrefixParity (k + 4) flip (r + 1)) =
              (!true ^^ !decide (flip ≠ some ⟨r, hr⟩) ^^ !true) := by
            rw [chainPrefixParity_step_eq]; cases flip with
            | none => rfl
            | some k₀ =>
              by_cases hkr : k₀ = ⟨r, hr⟩
              · rw [hkr]
                have hfs : flipStepIndex (k + 4) ⟨r, hr⟩ = r := by
                  unfold flipStepIndex
                  simp [show ¬(k + 4 ≤ 3) by omega, show ¬(r ≤ 1) by omega, hmid]
                simp [hfs]
              · have hne : k₀.val ≠ r := fun h => hkr (Fin.ext h)
                have hfs : r ≠ flipStepIndex (k + 4) k₀ := by
                  unfold flipStepIndex; split_ifs <;> omega
                simp [hkr, hfs]
          rw [hD, hb]
          have hgate : ∀ cl ∈ xor3 (T ⟨r - 2, by omega⟩, true)
              (Y ⟨r, hr⟩, decide (flip ≠ some ⟨r, hr⟩))
              (T ⟨r - 1, by omega⟩, true), cl ∈ ls := fun cl hcl => by
            refine hsub cl (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.2 ⟨⟨r - 2, by omega⟩, List.mem_finRange _, ?_⟩)))
            have heq1 : (⟨r - 2 + 2, by omega⟩ : Fin (k + 4)) = ⟨r, hr⟩ :=
              Fin.ext (by dsimp; omega)
            have heq2 : (⟨r - 2 + 1, by omega⟩ : Fin (k + 1)) = ⟨r - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            simpa only [flipOptLit, heq1, heq2] using hcl
          exact ⟨Finset.card_le_three,
            coversParity_of_xor3 (hYT ⟨r, hr⟩ ⟨r - 2, by omega⟩).symm
              (hneq_T ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩ (by dsimp; omega))
              (hYT ⟨r, hr⟩ ⟨r - 1, by omega⟩) hgate⟩
        · by_cases hr2 : r = k + 2
          · subst hr2
            have hf1 : chainFrontier (k + 4) Y T (k + 2) = {T ⟨k, by omega⟩} := by
              unfold chainFrontier
              simp only [show ¬(k + 2 = 0 ∨ k + 4 ≤ k + 2) by omega,
                show k + 2 ≠ 1 by omega, show k + 4 ≠ 3 by omega,
                show k + 2 ≤ k + 4 - 2 by omega, ↓reduceDIte]
              rfl
            have hf2 : chainFrontier (k + 4) Y T (k + 3) =
                {T ⟨k, by omega⟩, Y ⟨k + 2, by omega⟩} := by
              unfold chainFrontier
              simp only [show ¬(k + 3 = 0 ∨ k + 4 ≤ k + 3) by omega,
                show k + 3 ≠ 1 by omega, show k + 4 ≠ 3 by omega,
                show ¬(k + 3 ≤ k + 4 - 2) by omega, ↓reduceDIte]
              rfl
            have hD : symmDiff (chainFrontier (k + 4) Y T (k + 2))
                (symmDiff (chainFrontier (k + 4) Y T (k + 3)) {Y ⟨k + 2, hr⟩}) = ∅ := by
              rw [hf1, hf2]
              exact symmDiff_pair_cancel _ _ (hYT ⟨k + 2, by omega⟩ ⟨k, by omega⟩).symm
            have hb : (chainPrefixParity (k + 4) flip (k + 2) ^^
                chainPrefixParity (k + 4) flip (k + 3)) = false := by
              rw [chainPrefixParity_step_eq]; cases flip with
              | none => rfl
              | some k₀ =>
                have hfs : k + 2 ≠ flipStepIndex (k + 4) k₀ := by
                  unfold flipStepIndex; split_ifs <;> omega
                simp [hfs]
            rw [hD, hb]; exact ⟨by simp, coversParity_empty_false ls⟩
          · have hr3 : r = k + 3 := by omega
            subst hr3
            have hf1 : chainFrontier (k + 4) Y T (k + 3) =
                {T ⟨k, by omega⟩, Y ⟨k + 2, by omega⟩} := by
              unfold chainFrontier
              simp only [show ¬(k + 3 = 0 ∨ k + 4 ≤ k + 3) by omega,
                show k + 3 ≠ 1 by omega, show k + 4 ≠ 3 by omega,
                show ¬(k + 3 ≤ k + 4 - 2) by omega, ↓reduceDIte]
              rfl
            have hD : symmDiff (chainFrontier (k + 4) Y T (k + 3))
                (symmDiff (chainFrontier (k + 4) Y T (k + 4)) {Y ⟨k + 3, hr⟩}) =
                {T ⟨k, by omega⟩, Y ⟨k + 2, by omega⟩, Y ⟨k + 3, by omega⟩} := by
              rw [hf1, chainFrontier_of_ge (k + 4) Y T le_rfl]
              exact symmDiff_3_eq_b _ _ _ (hYT ⟨k + 2, by omega⟩ ⟨k, by omega⟩).symm
                (hYT ⟨k + 3, by omega⟩ ⟨k, by omega⟩).symm
                (hneq_Y ⟨k + 2, by omega⟩ ⟨k + 3, by omega⟩ (by dsimp; omega))
            have hb : (chainPrefixParity (k + 4) flip (k + 3) ^^
                chainPrefixParity (k + 4) flip (k + 4)) =
                (!true ^^ !decide (flip ≠ some ⟨k + 2, by omega⟩) ^^
                  !decide (flip ≠ some ⟨k + 3, by omega⟩)) := by
              rw [chainPrefixParity_step_eq]; cases flip with
              | none => rfl
              | some k₀ =>
                by_cases hk2 : k₀.val = k + 2
                · have hk_eq : k₀ = ⟨k + 2, by omega⟩ := Fin.ext hk2
                  rw [hk_eq]
                  have hne : (⟨k + 2, by omega⟩ : Fin (k + 4)) ≠ ⟨k + 3, by omega⟩ := by
                    intro h; have := congrArg Fin.val h; dsimp at this; omega
                  have hfs : flipStepIndex (k + 4) ⟨k + 2, by omega⟩ = k + 3 := by
                    unfold flipStepIndex
                    simp [show ¬(k + 4 ≤ 3) by omega, show ¬(k + 2 ≤ 1) by omega]
                  simp [hne, hfs]
                · by_cases hk3 : k₀.val = k + 3
                  · have hk_eq : k₀ = ⟨k + 3, by omega⟩ := Fin.ext hk3
                    rw [hk_eq]
                    have hne : (⟨k + 3, by omega⟩ : Fin (k + 4)) ≠ ⟨k + 2, by omega⟩ := by
                      intro h; have := congrArg Fin.val h; dsimp at this; omega
                    have hfs : flipStepIndex (k + 4) ⟨k + 3, by omega⟩ = k + 3 := by
                      unfold flipStepIndex
                      simp [show ¬(k + 4 ≤ 3) by omega, show ¬(k + 3 ≤ 1) by omega]
                    simp [hne, hfs]
                  · have hne2 : k₀ ≠ ⟨k + 2, by omega⟩ := fun h => hk2 (congrArg Fin.val h)
                    have hne3 : k₀ ≠ ⟨k + 3, by omega⟩ := fun h => hk3 (congrArg Fin.val h)
                    have hfs : k + 3 ≠ flipStepIndex (k + 4) k₀ := by
                      unfold flipStepIndex; have := k₀.isLt; split_ifs <;> omega
                    simp [hne2, hne3, hfs]
            rw [hD, hb]
            have hgate : ∀ cl ∈ xor3 (T ⟨k, by omega⟩, true)
                (Y ⟨k + 2, by omega⟩, decide (flip ≠ some ⟨k + 2, by omega⟩))
                (Y ⟨k + 3, by omega⟩, decide (flip ≠ some ⟨k + 3, by omega⟩)), cl ∈ ls :=
              fun cl hcl => hsub cl (List.mem_append_right _ hcl)
            exact ⟨Finset.card_le_three,
              coversParity_of_xor3 (hYT ⟨k + 2, by omega⟩ ⟨k, by omega⟩).symm
                (hYT ⟨k + 3, by omega⟩ ⟨k, by omega⟩).symm
                (hneq_Y ⟨k + 2, by omega⟩ ⟨k + 3, by omega⟩ (by dsimp; omega)) hgate⟩

/-- **Linear Resolution Refutation of Aligned `rPar`**:
for every `n ≥ 1`, injective `X : Fin n → V`, and injective `S, T : Fin (n - 3) → V` disjoint from
`X`, the aligned contradictory pair `parityChain n X S ++ parityChainOdd n X T` has a resolution
refutation of size at most `512 * n + 16`. -/
theorem aligned_rPar_refutableInSize {n : ℕ} (hn : 1 ≤ n)
    (X : Fin n → V) (S T : Fin (n - 3) → V)
    (hX : Function.Injective X) (hS : Function.Injective S) (hT : Function.Injective T)
    (hXS : ∀ i j, X i ≠ S j) (hXT : ∀ i j, X i ≠ T j) :
    (parityChain n (fun i => (X i, true)) S ++
      parityChainOdd n (fun i => (X i, true)) T).RefutableInSize (512 * n + 16) := by
  cases n with
  | zero => omega
  | succ m =>
    let k₀ : Fin (m + 1) := Fin.last m
    let φ := parityChain (m + 1) (fun i => (X i, true)) S ++
      parityChainOdd (m + 1) (fun i => (X i, true)) T
    have hflip_eq : parityChainOdd (m + 1) (fun i => (X i, true)) T =
        parityChain (m + 1) (flipOptLit (m + 1) (some k₀) X) T := by
      rw [parityChainOdd_eq_flipLastLit (Nat.succ_pos m)]
      congr 1; funext i
      simp only [flipLastLit_succ, flipOptLit, k₀]
      by_cases hi : i = Fin.last m
      · subst hi; simp [Std.Sat.Literal.negate]
      · simp [hi, Ne.symm hi]
    have hinv : ∀ (r : ℕ) (hr : r ≤ m + 1),
        ∃ ext : CNF V, φ.IsProof (ext ++ φ) ∧ ext.length ≤ 384 * r ∧
          CoversParity (ext ++ φ)
            (symmDiff (chainFrontier (m + 1) X S r) (chainFrontier (m + 1) X T r))
            (chainPrefixParity (m + 1) (some k₀) r) := by
      intro r
      induction r with
      | zero =>
        intro _
        refine ⟨[], isProof_of_forall_mem fun _ h => h, Nat.zero_le _, ?_⟩
        rw [chainFrontier_zero, chainFrontier_zero, symmDiff_self, bot_eq_empty,
          chainPrefixParity_zero]
        exact coversParity_empty_false _
      | succ r ih =>
        intro hr
        obtain ⟨ext, hp, hlen, hcov⟩ := ih (by omega)
        have hsubL : ∀ c ∈ parityChain (m + 1) (flipOptLit (m + 1) none X) S, c ∈ ext ++ φ :=
          fun c hc => List.mem_append_right _ (List.mem_append_left _ hc)
        have hsubR : ∀ c ∈ parityChain (m + 1) (flipOptLit (m + 1) (some k₀) X) T, c ∈ ext ++ φ :=
          fun c hc => List.mem_append_right _ (List.mem_append_right _ (by rw [hflip_eq]; exact hc))
        obtain ⟨hcardL, hcovL⟩ := chain_prefix_delta hX hS hXS none hsubL r (by omega)
        obtain ⟨hcardR, hcovR⟩ := chain_prefix_delta hX hT hXT (some k₀) hsubR r (by omega)
        set FL := chainFrontier (m + 1) X S r
        set FL' := chainFrontier (m + 1) X S (r + 1)
        set FR := chainFrontier (m + 1) X T r
        set FR' := chainFrontier (m + 1) X T (r + 1)
        set x := X ⟨r, by omega⟩
        set ΔL := symmDiff FL (symmDiff FL' {x})
        set ΔR := symmDiff FR (symmDiff FR' {x})
        set bR := chainPrefixParity (m + 1) (some k₀) r
        set bΔR := bR ^^ chainPrefixParity (m + 1) (some k₀) (r + 1)
        obtain ⟨ext1, hp1, hlen1, hcov1⟩ := xorAdd_coversParity hp hcov hcovL
        have hF1_eq : symmDiff (symmDiff FL FR) ΔL = symmDiff (symmDiff FL' {x}) FR :=
          symmDiff_two_step1 FL FL' FR {x}
        have hb1_eq : (bR ^^ (chainPrefixParity (m + 1) none r ^^
            chainPrefixParity (m + 1) none (r + 1))) = bR := by simp [chainPrefixParity]
        rw [hF1_eq, hb1_eq] at hcov1
        obtain ⟨ext2, hp2, hlen2, hcov2⟩ := xorAdd_coversParity hp1 hcov1
          (hcovR.mono fun _ h => List.mem_append_right _ h)
        have hF2_eq : symmDiff (symmDiff (symmDiff FL' {x}) FR) ΔR = symmDiff FL' FR' :=
          symmDiff_two_step2 FL' FR FR' {x}
        have hb2_eq : (bR ^^ bΔR) = chainPrefixParity (m + 1) (some k₀) (r + 1) := by
          dsimp only [bΔR]
          cases bR <;> cases chainPrefixParity (m + 1) (some k₀) (r + 1) <;> decide
        rw [hF2_eq, hb2_eq] at hcov2
        have hcard_u1 : #(symmDiff FL FR ∪ ΔL) ≤ 7 := by
          have h1 : #(symmDiff FL FR) ≤ #FL + #FR :=
            (Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le FL FR)
          have h2 := Finset.card_union_le (symmDiff FL FR) ΔL
          have h3 : #FL ≤ 2 := card_chainFrontier_le_two (m + 1) X S r
          have h4 : #FR ≤ 2 := card_chainFrontier_le_two (m + 1) X T r
          omega
        have hcard_u2 : #(symmDiff (symmDiff FL' {x}) FR ∪ ΔR) ≤ 8 := by
          have h0 : #(symmDiff FL' {x}) ≤ #FL' + 1 := by
            have := (Finset.card_le_card Finset.symmDiff_subset_union).trans
              (Finset.card_union_le FL' {x})
            simpa using this
          have h1 : #(symmDiff (symmDiff FL' {x}) FR) ≤ #(symmDiff FL' {x}) + #FR :=
            (Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le _ FR)
          have h2 := Finset.card_union_le (symmDiff (symmDiff FL' {x}) FR) ΔR
          have h3 : #FL' ≤ 2 := card_chainFrontier_le_two (m + 1) X S (r + 1)
          have h4 : #FR ≤ 2 := card_chainFrontier_le_two (m + 1) X T r
          omega
        have he1 : ext1.length ≤ 128 :=
          hlen1.trans ((Nat.pow_le_pow_right (by decide) hcard_u1).trans (by decide))
        have he2 : ext2.length ≤ 256 :=
          hlen2.trans ((Nat.pow_le_pow_right (by decide) hcard_u2).trans (by decide))
        refine ⟨ext2 ++ ext1 ++ ext, by simpa only [List.append_assoc] using hp2,
          by simp only [List.length_append]; omega,
          by simpa only [List.append_assoc] using hcov2⟩
    obtain ⟨ext, hp, hlen, hcov⟩ := hinv (m + 1) le_rfl
    rw [chainFrontier_of_ge (m + 1) X S le_rfl, chainFrontier_of_ge (m + 1) X T le_rfl,
      symmDiff_self, bot_eq_empty, chainPrefixParity_of_some_ge k₀ le_rfl] at hcov
    have hnil : [] ∈ ext ++ φ := nil_mem_of_coversParity_empty_true hcov
    have hφ_len : φ.length ≤ 8 * (m + 1) + 8 := by
      dsimp only [φ]
      rw [List.length_append, hflip_eq]
      have h1 := length_parityChain_le (m + 1) (fun i => (X i, true)) S
      have h2 := length_parityChain_le (m + 1) (flipOptLit (m + 1) (some k₀) X) T
      omega
    exact ⟨ext ++ φ, hp, hnil, by rw [List.length_append]; omega⟩

private def prefixCount {n : ℕ} (S : Finset (Fin n)) (i : ℕ) : ℕ :=
  #(S.filter fun j : Fin n => j.val < i)

private theorem prefixCount_zero {n : ℕ} (S : Finset (Fin n)) : prefixCount S 0 = 0 := by
  simp [prefixCount]

private theorem prefixCount_self {n : ℕ} (S : Finset (Fin n)) : prefixCount S n = #S := by
  simp only [prefixCount]
  congr 1; ext j; simp

private theorem prefixCount_succ_notMem {n : ℕ} {S : Finset (Fin n)} {i : ℕ} (hi : i < n)
    (hnot : (⟨i, hi⟩ : Fin n) ∉ S) : prefixCount S (i + 1) = prefixCount S i := by
  simp only [prefixCount]
  congr 1; ext j
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro hj
  constructor
  · intro hlt
    have hne : j.val ≠ i := fun h => hnot ((Fin.ext h : j = ⟨i, hi⟩) ▸ hj)
    omega
  · intro hlt; omega

private theorem prefixCount_succ_mem {n : ℕ} {S : Finset (Fin n)} {i : ℕ} (hi : i < n)
    (hmem : (⟨i, hi⟩ : Fin n) ∈ S) :
    prefixCount S (i + 1) = prefixCount S i + 1 ∧
    ∃ (hlt : prefixCount S i < #S), (incOrder S ⟨prefixCount S i, hlt⟩).1 = ⟨i, hi⟩ := by
  let k : Fin #S := (incOrder S).symm ⟨⟨i, hi⟩, hmem⟩
  have hk_eq : (incOrder S k).1 = ⟨i, hi⟩ := by simp [k]
  have hmono := incOrder_strictMono S
  have hfilt : S.filter (fun j : Fin n => j.val < i) =
      (Finset.univ.filter fun m : Fin #S => m.val < k.val).image (fun m => (incOrder S m).1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hjS, hjlt⟩
      refine ⟨(incOrder S).symm ⟨j, hjS⟩, ?_, by simp⟩
      by_contra hge
      push Not at hge
      have hle : k ≤ (incOrder S).symm ⟨j, hjS⟩ := hge
      have hval : (incOrder S k).1 ≤ (incOrder S ((incOrder S).symm ⟨j, hjS⟩)).1 :=
        hmono.monotone hle
      simp only [hk_eq, Equiv.apply_symm_apply] at hval
      exact absurd hjlt (not_lt.2 hval)
    · rintro ⟨m, hmlt, rfl⟩
      refine ⟨(incOrder S m).2, ?_⟩
      have hlt : (incOrder S m).1 < (incOrder S k).1 := hmono (Fin.lt_def.2 hmlt)
      rwa [hk_eq] at hlt
  have hcnt : prefixCount S i = k.val := by
    rw [prefixCount, hfilt, Finset.card_image_of_injective]
    · have hbij : (Finset.univ.filter fun m : Fin #S => m.val < k.val) =
          Finset.univ.image (fun m : Fin k.val => (⟨m.val, lt_trans m.isLt k.isLt⟩ : Fin #S)) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨⟨m.val, h⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ => by rw [← hr]; exact r.isLt⟩
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Fin.ext (congrArg (Fin.val (n := #S)) hab)
    · intro a b hab; exact (incOrder S).injective (Subtype.ext hab)
  have hsucc : S.filter (fun j : Fin n => j.val < i + 1) =
      insert ⟨i, hi⟩ (S.filter fun j : Fin n => j.val < i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hjS, hjlt⟩
      by_cases heq : j.val = i
      · exact Or.inl (Fin.ext heq)
      · exact Or.inr ⟨hjS, by omega⟩
    · rintro (rfl | ⟨hjS, hjlt⟩)
      · exact ⟨hmem, Nat.lt_succ_self i⟩
      · exact ⟨hjS, by omega⟩
  have hnot_in : (⟨i, hi⟩ : Fin n) ∉ S.filter (fun j : Fin n => j.val < i) := by simp
  refine ⟨by rw [prefixCount, hsucc, Finset.card_insert_of_notMem hnot_in]; rfl,
    by rw [hcnt]; exact k.isLt, ?_⟩
  have hfin : (⟨prefixCount S i, by rw [hcnt]; exact k.isLt⟩ : Fin #S) = k := Fin.ext hcnt
  rw [hfin, hk_eq]

/-- Helper: apply two chain deltas whose shared input variable `x` cancels, maintaining
`CoversParity` in at most `1536` new resolution lines. -/
private theorem twoChain_sweep_step {φ ls : CNF V} (hp : φ.IsProof ls)
    {A1 A1' B1 B1' C1 : Finset V} {x : V} {b bΔ1 bΔ2 : Bool}
    (hcov : CoversParity ls (symmDiff A1 (symmDiff B1 C1)) b)
    (hcardA : #A1 ≤ 2) (hcardA' : #A1' ≤ 2) (hcardB : #B1 ≤ 2) (hcardC : #C1 ≤ 2)
    (hΔ1 : #(symmDiff A1 (symmDiff A1' {x})) ≤ 3 ∧
      CoversParity ls (symmDiff A1 (symmDiff A1' {x})) bΔ1)
    (hΔ2 : #(symmDiff B1 (symmDiff B1' {x})) ≤ 3 ∧
      CoversParity ls (symmDiff B1 (symmDiff B1' {x})) bΔ2) :
    ∃ ext : CNF V, φ.IsProof (ext ++ ls) ∧ ext.length ≤ 1536 ∧
      CoversParity (ext ++ ls) (symmDiff A1' (symmDiff B1' C1)) (b ^^ bΔ1 ^^ bΔ2) := by
  set Δ1 := symmDiff A1 (symmDiff A1' {x})
  set Δ2 := symmDiff B1 (symmDiff B1' {x})
  obtain ⟨ext1, hp1, hlen1, hcov1⟩ := xorAdd_coversParity hp hcov hΔ1.2
  rw [symmDiff_step1 A1 A1' B1 C1 {x}] at hcov1
  obtain ⟨ext2, hp2, hlen2, hcov2⟩ := xorAdd_coversParity hp1 hcov1
    (hΔ2.2.mono fun _ h => List.mem_append_right _ h)
  rw [symmDiff_step2 A1' B1 B1' C1 {x}] at hcov2
  have hsd_le : ∀ S T : Finset V, #(symmDiff S T) ≤ #S + #T := fun S T =>
    (Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le S T)
  have hu1 : #(symmDiff A1 (symmDiff B1 C1) ∪ Δ1) ≤ 9 := by
    have h1 := Finset.card_union_le (symmDiff A1 (symmDiff B1 C1)) Δ1
    have h2 := hsd_le A1 (symmDiff B1 C1)
    have h3 := hsd_le B1 C1
    omega
  have hu2 : #(symmDiff (symmDiff A1' {x}) (symmDiff B1 C1) ∪ Δ2) ≤ 10 := by
    have h1 := Finset.card_union_le (symmDiff (symmDiff A1' {x}) (symmDiff B1 C1)) Δ2
    have h2 := hsd_le (symmDiff A1' {x}) (symmDiff B1 C1)
    have h3 := hsd_le A1' {x}
    have h4 := hsd_le B1 C1
    have h5 : #({x} : Finset V) = 1 := Finset.card_singleton x
    omega
  have he1 : ext1.length ≤ 512 :=
    hlen1.trans ((Nat.pow_le_pow_right (by decide) hu1).trans (by decide))
  have he2 : ext2.length ≤ 1024 :=
    hlen2.trans ((Nat.pow_le_pow_right (by decide) hu2).trans (by decide))
  exact ⟨ext2 ++ ext1, by simpa only [List.append_assoc] using hp2,
    by rw [List.length_append]; omega, by simpa only [List.append_assoc] using hcov2⟩

/-- **Linear Resolution Refutation of Aligned `rAddPar`** (arbitrary flipped position `k₀` in the
third chain `C = A ∆ B`, when `#C ≥ 1`):
given injective `X : Fin n → V` and injective `T_a, T_b, T_c` disjoint from `X`, the aligned
3-chain parity addition formula has a resolution refutation of size at most `2048 * n + 32`. -/
theorem aligned_rAddPar_refutableInSize {n : ℕ} (A B : Finset (Fin n))
    (k₀ : Fin #(symmDiff A B))
    (X : Fin n → V)
    (T_a : Fin (#A - 3) → V) (T_b : Fin (#B - 3) → V) (T_c : Fin (#(symmDiff A B) - 3) → V)
    (hX : Function.Injective X)
    (hTa : Function.Injective T_a) (hTb : Function.Injective T_b) (hTc : Function.Injective T_c)
    (hXTa : ∀ i j, X i ≠ T_a j) (hXTb : ∀ i j, X i ≠ T_b j) (hXTc : ∀ i j, X i ≠ T_c j) :
    let C := symmDiff A B
    let XA : Fin #A → V := fun k => X (incOrder A k).1
    let XB : Fin #B → V := fun k => X (incOrder B k).1
    let XC : Fin #C → V := fun k => X (incOrder C k).1
    (parityChain #A (fun k => (XA k, true)) T_a ++
      parityChain #B (fun k => (XB k, true)) T_b ++
      parityChain #C (flipOptLit #C (some k₀) XC) T_c).RefutableInSize (2048 * n + 32) := by
  intro C XA XB XC
  let φ := parityChain #A (fun k => (XA k, true)) T_a ++
    parityChain #B (fun k => (XB k, true)) T_b ++
    parityChain #C (flipOptLit #C (some k₀) XC) T_c
  have hXA : Function.Injective XA := fun i j h =>
    (incOrder A).injective (Subtype.ext (hX (by simpa [XA] using h)))
  have hXB : Function.Injective XB := fun i j h =>
    (incOrder B).injective (Subtype.ext (hX (by simpa [XB] using h)))
  have hXC : Function.Injective XC := fun i j h =>
    (incOrder C).injective (Subtype.ext (hX (by simpa [XC] using h)))
  have hinv : ∀ (i : ℕ) (hi : i ≤ n),
      ∃ ext : CNF V, φ.IsProof (ext ++ φ) ∧ ext.length ≤ 1536 * i ∧
        CoversParity (ext ++ φ)
          (symmDiff (chainFrontier #A XA T_a (prefixCount A i))
            (symmDiff (chainFrontier #B XB T_b (prefixCount B i))
              (chainFrontier #C XC T_c (prefixCount C i))))
          (chainPrefixParity #C (some k₀) (prefixCount C i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨[], isProof_of_forall_mem fun _ h => h, Nat.zero_le _, ?_⟩
      simp only [prefixCount_zero, chainFrontier_zero, chainPrefixParity_zero, symmDiff_self,
        bot_eq_empty]
      exact coversParity_empty_false _
    | succ i ih =>
      intro hi
      obtain ⟨ext, hp, hlen, hcov⟩ := ih (by omega)
      have hi' : i < n := by omega
      let vi : Fin n := ⟨i, hi'⟩
      have hsubA : ∀ c ∈ parityChain #A (flipOptLit #A none XA) T_a, c ∈ ext ++ φ := fun c hc =>
        List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hc))
      have hsubB : ∀ c ∈ parityChain #B (flipOptLit #B none XB) T_b, c ∈ ext ++ φ := fun c hc =>
        List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hc))
      have hsubC : ∀ c ∈ parityChain #C (flipOptLit #C (some k₀) XC) T_c, c ∈ ext ++ φ :=
        fun c hc => List.mem_append_right _ (List.mem_append_right _ hc)
      by_cases hA : vi ∈ A <;> by_cases hB : vi ∈ B
      · have hnotC : vi ∉ C := by rw [Finset.mem_symmDiff]; tauto
        obtain ⟨hcA, hltA, hposA⟩ := prefixCount_succ_mem hi' hA
        obtain ⟨hcB, hltB, hposB⟩ := prefixCount_succ_mem hi' hB
        have hcC := prefixCount_succ_notMem hi' hnotC
        have hdA := chain_prefix_delta hXA hTa (fun _ _ => hXTa _ _) none hsubA _ hltA
        have hdB := chain_prefix_delta hXB hTb (fun _ _ => hXTb _ _) none hsubB _ hltB
        have hXA_eq : XA ⟨prefixCount A i, hltA⟩ = X vi := congrArg X hposA
        have hXB_eq : XB ⟨prefixCount B i, hltB⟩ = X vi := congrArg X hposB
        rw [hXA_eq] at hdA; rw [hXB_eq] at hdB
        obtain ⟨ext', hp', hlen', hcov'⟩ := twoChain_sweep_step hp hcov
          (card_chainFrontier_le_two _ _ _ _) (card_chainFrontier_le_two _ _ _ _)
          (card_chainFrontier_le_two _ _ _ _) (card_chainFrontier_le_two _ _ _ _) hdA hdB
        rw [hcA, hcB, hcC]
        have hb_eq : (chainPrefixParity #C (some k₀) (prefixCount C i) ^^
            (chainPrefixParity #A none (prefixCount A i) ^^
              chainPrefixParity #A none (prefixCount A i + 1)) ^^
            (chainPrefixParity #B none (prefixCount B i) ^^
              chainPrefixParity #B none (prefixCount B i + 1))) =
            chainPrefixParity #C (some k₀) (prefixCount C i) := by
          simp [chainPrefixParity]
        rw [hb_eq] at hcov'
        exact ⟨ext' ++ ext, by simpa only [List.append_assoc] using hp',
          by rw [List.length_append]; omega, by simpa only [List.append_assoc] using hcov'⟩
      · have hC : vi ∈ C := by rw [Finset.mem_symmDiff]; exact Or.inl ⟨hA, hB⟩
        obtain ⟨hcA, hltA, hposA⟩ := prefixCount_succ_mem hi' hA
        have hcB := prefixCount_succ_notMem hi' hB
        obtain ⟨hcC, hltC, hposC⟩ := prefixCount_succ_mem hi' hC
        have hdA := chain_prefix_delta hXA hTa (fun _ _ => hXTa _ _) none hsubA _ hltA
        have hdC := chain_prefix_delta hXC hTc (fun _ _ => hXTc _ _) (some k₀) hsubC _ hltC
        have hXA_eq : XA ⟨prefixCount A i, hltA⟩ = X vi := congrArg X hposA
        have hXC_eq : XC ⟨prefixCount C i, hltC⟩ = X vi := congrArg X hposC
        rw [hXA_eq] at hdA; rw [hXC_eq] at hdC
        rw [symmDiff_rearr_ac] at hcov
        obtain ⟨ext', hp', hlen', hcov'⟩ := twoChain_sweep_step hp hcov
          (card_chainFrontier_le_two _ _ _ _) (card_chainFrontier_le_two _ _ _ _)
          (card_chainFrontier_le_two _ _ _ _) (card_chainFrontier_le_two _ _ _ _) hdA hdC
        rw [hcA, hcB, hcC]
        have hb_eq : (chainPrefixParity #C (some k₀) (prefixCount C i) ^^
            (chainPrefixParity #A none (prefixCount A i) ^^
              chainPrefixParity #A none (prefixCount A i + 1)) ^^
            (chainPrefixParity #C (some k₀) (prefixCount C i) ^^
              chainPrefixParity #C (some k₀) (prefixCount C i + 1))) =
            chainPrefixParity #C (some k₀) (prefixCount C i + 1) := by
          simp only [chainPrefixParity]
          cases decide (flipStepIndex #C k₀ < prefixCount C i) <;>
            cases decide (flipStepIndex #C k₀ < prefixCount C i + 1) <;> decide
        rw [hb_eq, symmDiff_rearr_ac] at hcov'
        exact ⟨ext' ++ ext, by simpa only [List.append_assoc] using hp',
          by rw [List.length_append]; omega, by simpa only [List.append_assoc] using hcov'⟩
      · have hC : vi ∈ C := by rw [Finset.mem_symmDiff]; exact Or.inr ⟨hB, hA⟩
        have hcA := prefixCount_succ_notMem hi' hA
        obtain ⟨hcB, hltB, hposB⟩ := prefixCount_succ_mem hi' hB
        obtain ⟨hcC, hltC, hposC⟩ := prefixCount_succ_mem hi' hC
        have hdB := chain_prefix_delta hXB hTb (fun _ _ => hXTb _ _) none hsubB _ hltB
        have hdC := chain_prefix_delta hXC hTc (fun _ _ => hXTc _ _) (some k₀) hsubC _ hltC
        have hXB_eq : XB ⟨prefixCount B i, hltB⟩ = X vi := congrArg X hposB
        have hXC_eq : XC ⟨prefixCount C i, hltC⟩ = X vi := congrArg X hposC
        rw [hXB_eq] at hdB; rw [hXC_eq] at hdC
        rw [symmDiff_rearr_bc] at hcov
        obtain ⟨ext', hp', hlen', hcov'⟩ := twoChain_sweep_step hp hcov
          (card_chainFrontier_le_two _ _ _ _) (card_chainFrontier_le_two _ _ _ _)
          (card_chainFrontier_le_two _ _ _ _) (card_chainFrontier_le_two _ _ _ _) hdB hdC
        rw [hcA, hcB, hcC]
        have hb_eq : (chainPrefixParity #C (some k₀) (prefixCount C i) ^^
            (chainPrefixParity #B none (prefixCount B i) ^^
              chainPrefixParity #B none (prefixCount B i + 1)) ^^
            (chainPrefixParity #C (some k₀) (prefixCount C i) ^^
              chainPrefixParity #C (some k₀) (prefixCount C i + 1))) =
            chainPrefixParity #C (some k₀) (prefixCount C i + 1) := by
          simp only [chainPrefixParity]
          cases decide (flipStepIndex #C k₀ < prefixCount C i) <;>
            cases decide (flipStepIndex #C k₀ < prefixCount C i + 1) <;> decide
        rw [hb_eq, ← symmDiff_rearr_bc] at hcov'
        exact ⟨ext' ++ ext, by simpa only [List.append_assoc] using hp',
          by rw [List.length_append]; omega, by simpa only [List.append_assoc] using hcov'⟩
      · have hnotC : vi ∉ C := by rw [Finset.mem_symmDiff]; tauto
        rw [prefixCount_succ_notMem hi' hA, prefixCount_succ_notMem hi' hB,
          prefixCount_succ_notMem hi' hnotC]
        exact ⟨ext, hp, by omega, hcov⟩
  obtain ⟨ext, hp, hlen, hcov⟩ := hinv n le_rfl
  rw [prefixCount_self, prefixCount_self, prefixCount_self,
    chainFrontier_of_ge #A XA T_a le_rfl, chainFrontier_of_ge #B XB T_b le_rfl,
    chainFrontier_of_ge #C XC T_c le_rfl, symmDiff_self, bot_eq_empty, symmDiff_self,
    bot_eq_empty, chainPrefixParity_of_some_ge k₀ le_rfl] at hcov
  have hnil : [] ∈ ext ++ φ := nil_mem_of_coversParity_empty_true hcov
  have hcardA : #A ≤ n := by simpa using Finset.card_le_univ A
  have hcardB : #B ≤ n := by simpa using Finset.card_le_univ B
  have hcardC : #C ≤ n := by simpa using Finset.card_le_univ C
  have hφ_len : φ.length ≤ 12 * n + 12 := by
    dsimp only [φ]
    rw [List.length_append, List.length_append]
    have h1 := length_parityChain_le #A (fun k => (XA k, true)) T_a
    have h2 := length_parityChain_le #B (fun k => (XB k, true)) T_b
    have h3 := length_parityChain_le #C (flipOptLit #C (some k₀) XC) T_c
    omega
  exact ⟨ext ++ φ, hp, hnil, by rw [List.length_append]; omega⟩

end AlignedResolution

end Papers.arxiv_2402_00542
