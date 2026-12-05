module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Istrate, "A Language-Theoretic
   Approach to the Heapability of Signed Permutations", arXiv:2405.14275,
   https://arxiv.org/abs/2405.14275v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Automata.OneCounter
public import Papers.arxiv_2405_14275.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characterization and One-Counter Decomposition of the Signed Hammersley Language

This module formalizes Section 3 (with Theorem 1 and Corollary 1 from Section 1) of Gabriel
Istrate, *"A Language-Theoretic Approach to the Heapability of Signed Permutations"*,
`arXiv:2405.14275v1`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `starts_with_top_of_mem_signedHammersleyLanguage`, `prefix_mem_signedHammersleyLanguage`,
  `exists_particle_balances_of_mem_signedHammersleyLanguage`, `IsWeakKDominant`,
  `IsPrefixWeakKDominant`, `isWeakKDominant_of_mem_signedHammersleyLanguage`,
  `first_letter_strict_counterexample`, `fig2_pos2_neg1_counterexample`: prefix closure,
  particle-balance identities, weak $k$-dominance, and counterexamples separating
  $L(H_k^{\mathrm{sign}})$ from `IsKDominant` for $k \ge 1$.
* `posBalance_prune_inc_eq`, `negBalance_prune_inc_eq`,
  `mem_signedHammersleyLanguage_of_isPrefixWeakKDominant`,
  `mem_signedHammersleyLanguage_of_isPrefixKDominant`,
  `mem_signedHammersleyLanguage_iff_isPrefixWeakKDominant`, `thm_main_nonvacuity_witness`:
  preimage balance invariance and exact characterization of $L(H_k^{\mathrm{sign}})$.
* `DominanceDOCAState`, `posDominanceDOCA`, `negDominanceDOCA`,
  `posDominanceDOCA_inter_negDominanceDOCA_eq`, `exists_doca_inter_eq_signedHammersleyLanguage`,
  `exists_dcfl_inter_eq_signedHammersleyLanguage`: deterministic one-counter decomposition.

## Source correspondence

* `combheap.tex:243-288`:
  `starts_with_top_of_mem_signedHammersleyLanguage`, `prefix_mem_signedHammersleyLanguage`,
  `exists_particle_balances_of_mem_signedHammersleyLanguage`,
  `isWeakKDominant_of_mem_signedHammersleyLanguage`, `first_letter_strict_counterexample`.
* `combheap.tex:171-178, 325-390`: `posBalance_prune_inc_eq`,
  `negBalance_prune_inc_eq`, `mem_signedHammersleyLanguage_iff_isPrefixWeakKDominant`,
  `thm_main_nonvacuity_witness`, `posDominanceDOCA`, `negDominanceDOCA`,
  `posDominanceDOCA_inter_negDominanceDOCA_eq`, `exists_doca_inter_eq_signedHammersleyLanguage`,
  `exists_dcfl_inter_eq_signedHammersleyLanguage`.

## Formalization Notes

* In `arXiv:2405.14275v1`, Definition 1 (`\label{def-1}`, `combheap.tex:214`), Lemma 6
  (`\label{claim:hasMore2}`, `combheap.tex:287`), and Corollary 2's proof (`\label{cor-1}`,
  `combheap.tex:366-367`), requiring strict balance positivity for the spatially *first* letter of
  $z$ conflates the chronologically first inserted particle ($\lambda^+ + \lambda^- > 0$) with the
  leftmost letter of $z$: for $k \ge 1$, $k^+(k-1)^- \in L(H_k^{\mathrm{sign}})$ (Figure 2,
  `combheap.tex:160`) starts with $k^+$ yet has positive balance $0$ and negative balance $1$
  (`first_letter_strict_counterexample`, `fig2_pos2_neg1_counterexample`). Dropping only that
  clause (`IsWeakKDominant`, `IsPrefixWeakKDominant`) repairs Lemma `\ref{claim:hasMore2}`, Theorem
  `\ref{thm-main}`, and the initial transition of `posDominanceDOCA`/`negDominanceDOCA` while
  preserving Corollary `\ref{cor-1}` verbatim; `mem_signedHammersleyLanguage_of_isPrefixKDominant`
  also holds unconditionally.
-/

public section
namespace Papers.arxiv_2405_14275
open Computability

/-! ### Initial letter and prefix closure of $L(H_k^{\mathrm{sign}})$ -/

private theorem head?_take_one {α : Type*} (u : List α) : (u.take 1).head? = u.head? := by
  cases u <;> rfl

/-- Every word in $L(H_k^{\mathrm{sign}})$ starts with $k^+$ or $k^-$. -/
theorem starts_with_top_of_mem_signedHammersleyLanguage (k : ℕ) {w : List (SignedLetter k)}
    (hw : w ∈ signedHammersleyLanguage k) :
    w.head? = some (topPos k) ∨ w.head? = some (topNeg k) := by
  rw [mem_signedHammersleyLanguage_iff] at hw; induction hw with
  | single pol => cases pol <;> simp
  | @step w _ pos pol ih =>
    by_cases hpos : pos.val = 0
    · rw [signedHammersleyStep_apply, hpos]; cases pol <;> simp
    · rw [← head?_take_one (signedHammersleyStep k w pos pol),
        take_signedHammersleyStep_of_le k w pos pol (by omega), head?_take_one]; exact ih

private theorem take_mem_inSignedHammersleyProcess (k : ℕ) {w : List (SignedLetter k)}
    (hw : InSignedHammersleyProcess k w) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ w.length) :
    InSignedHammersleyProcess k (w.take m) := by
  induction hw generalizing m with
  | single pol =>
    obtain rfl : m = 1 := by simp at hm2; omega
    simpa using InSignedHammersleyProcess.single pol
  | @step w _ pos pol ih =>
    rw [length_signedHammersleyStep] at hm2; by_cases hle : m ≤ pos.val
    · rw [take_signedHammersleyStep_of_le k w pos pol hle]; exact ih hm1 (by omega)
    · by_cases hm_eq : m = 1
      · subst hm_eq; rw [take_signedHammersleyStep_of_gt k w pos pol (by omega),
          signedHammersleyStep_apply, show pos.val = 0 by omega]
        simpa using InSignedHammersleyProcess.single pol
      · rw [take_signedHammersleyStep_of_gt k w pos pol (by omega)]
        exact InSignedHammersleyProcess.step (ih (by omega) (by omega)) _ pol

/-- The signed Hammersley language $L(H_k^{\mathrm{sign}})$ is closed under nonempty prefixes. -/
theorem prefix_mem_signedHammersleyLanguage (k : ℕ) {p w : List (SignedLetter k)}
    (hw : w ∈ signedHammersleyLanguage k) (hpne : p ≠ []) (hp : p <+: w) :
    p ∈ signedHammersleyLanguage k := by
  rw [mem_signedHammersleyLanguage_iff] at hw ⊢; rcases hp with ⟨r, rfl⟩
  rw [← show (p ++ r).take p.length = p by simp]
  exact take_mem_inSignedHammersleyProcess k hw (List.length_pos_iff.mpr hpne) (by simp)

/-! ### Particle-balance equations and weak $k$-dominance -/

private def balanceOfPol (k : ℕ) (pol : Bool) (z : List (SignedLetter k)) : ℤ :=
  if pol then negBalance k z else posBalance k z
private theorem balanceOfPol_nil (k : ℕ) (pol : Bool) : balanceOfPol k pol [] = 0 := by
  cases pol <;> simp [balanceOfPol]
private theorem balanceOfPol_append (k : ℕ) (pol : Bool) (z₁ z₂ : List (SignedLetter k)) :
    balanceOfPol k pol (z₁ ++ z₂) = balanceOfPol k pol z₁ + balanceOfPol k pol z₂ := by
  cases pol <;> simp [balanceOfPol]
private theorem balanceOfPol_singleton (k : ℕ) (pol : Bool) (a : SignedLetter k) :
    balanceOfPol k pol [a] = signedLetterWeight k pol a := by
  cases pol; exacts [posBalance_singleton k a, negBalance_singleton k a]
private theorem balanceOfPol_cons (k : ℕ) (pol : Bool) (a : SignedLetter k)
    (z : List (SignedLetter k)) :
    balanceOfPol k pol (a :: z) = signedLetterWeight k pol a + balanceOfPol k pol z := by
  cases pol <;> simp [balanceOfPol]
private theorem balanceOfPol_nonneg_iff (k : ℕ) (pol : Bool) (z : List (SignedLetter k)) :
    (0 ≤ posBalance k z ∧ 0 ≤ negBalance k z) ↔
      (0 ≤ balanceOfPol k pol z ∧ 0 ≤ balanceOfPol k (!pol) z) := by
  cases pol <;> simp [balanceOfPol, and_comm]
private theorem balanceOfPol_decFirstOfPol (k : ℕ) (pol : Bool) (v : List (SignedLetter k)) :
    balanceOfPol k pol (decFirstOfPol k pol v) = balanceOfPol k pol v ∧
      (balanceOfPol k (!pol) (decFirstOfPol k pol v) = balanceOfPol k (!pol) v ∨
        balanceOfPol k (!pol) (decFirstOfPol k pol v) = balanceOfPol k (!pol) v - 1) := by
  rcases decFirstOfPol_cases k pol v with ⟨_, heq⟩ | ⟨v₁, v₂, j, hj, _, rfl, hdec⟩
  · rw [heq]; exact ⟨rfl, Or.inl rfl⟩
  · rw [hdec]; have hne : pol ≠ !pol := by cases pol <;> decide
    refine ⟨by simp only [balanceOfPol_append, balanceOfPol_cons, signedLetterWeight_same],
      Or.inr ?_⟩
    simp only [balanceOfPol_append, balanceOfPol_cons, signedLetterWeight_of_ne k hne]; omega
private theorem balances_signedHammersleyStep (k : ℕ) (w : List (SignedLetter k))
    (pos : Fin (w.length + 1)) (pol : Bool) :
    (balanceOfPol k pol (signedHammersleyStep k w pos pol) = balanceOfPol k pol w ∨
      balanceOfPol k pol (signedHammersleyStep k w pos pol) = balanceOfPol k pol w + 1) ∧
      balanceOfPol k (!pol) (signedHammersleyStep k w pos pol) = balanceOfPol k (!pol) w := by
  have hsplit (b : Bool) : balanceOfPol k b w =
      balanceOfPol k b (w.take pos.val) + balanceOfPol k b (w.drop pos.val) := by
    conv_lhs => rw [(List.take_append_drop pos.val w).symm]; exact balanceOfPol_append k b _ _
  rcases balanceOfPol_decFirstOfPol k (!pol) (w.drop pos.val) with ⟨hopp_dec, hpol_dec⟩
  rw [Bool.not_not] at hpol_dec
  have htop_same : balanceOfPol k pol [topLetter k pol] = 1 := by
    rw [balanceOfPol_singleton, signedLetterWeight_same]
  have htop_opp : balanceOfPol k (!pol) [topLetter k pol] = 0 := by
    rw [balanceOfPol_singleton, signedLetterWeight_of_ne k (by cases pol <;> decide)]; simp
  rw [signedHammersleyStep_apply]
  refine ⟨?_, by simp only [balanceOfPol_append, htop_opp, hopp_dec]; linarith [hsplit (!pol)]⟩
  simp only [balanceOfPol_append, htop_same]; have := hsplit pol
  rcases hpol_dec with h1 | h2; exacts [Or.inr (by linarith), Or.inl (by linarith)]

private theorem balances_nonneg_and_pos_of_mem_process (k : ℕ) {w : List (SignedLetter k)}
    (hw : InSignedHammersleyProcess k w) :
    0 ≤ posBalance k w ∧ 0 ≤ negBalance k w ∧ (0 < posBalance k w ∨ 0 < negBalance k w) := by
  induction hw with
  | single pol => cases pol <;> simp [signedLetterWeight_same,
      signedLetterWeight_of_ne k (by decide : false ≠ true),
      signedLetterWeight_of_ne k (by decide : true ≠ false)]
  | @step w _ pos pol ih =>
    rcases ih with ⟨hp0, hn0, _⟩; cases pol
    · have h := balances_signedHammersleyStep k w pos false
      dsimp [balanceOfPol] at h; rcases h with ⟨hp | hp, hn⟩ <;> rw [hn, hp] <;> omega
    · have h := balances_signedHammersleyStep k w pos true
      dsimp [balanceOfPol] at h; rcases h with ⟨hn | hn, hp⟩ <;> rw [hp, hn] <;> omega

/-- Particle-balance decomposition for words in $L(H_k^{\mathrm{sign}})$: non-killing top-letter
insertion counts $\lambda^+, \lambda^- \in \mathbb{N}$ satisfy $\lambda^+ > 0 \lor \lambda^- > 0$
together with the positive and negative particle-balance identities. -/
theorem exists_particle_balances_of_mem_signedHammersleyLanguage (k : ℕ)
    {w : List (SignedLetter k)} (hw : w ∈ signedHammersleyLanguage k) :
    ∃ lamPos lamNeg : ℕ, (0 < lamPos ∨ 0 < lamNeg) ∧
      (letterCount w (topPos k) : ℤ) = (lamPos : ℤ) +
        (∑ i ∈ Finset.Icc 1 k, (i : ℤ) * ↑(w.countP fun a ↦ a.1.val == k - i && a.2 == true)) -
        ∑ i ∈ Finset.range k, ↑(w.countP fun a ↦ a.1.val == i && a.2 == false) ∧
      (letterCount w (topNeg k) : ℤ) = (lamNeg : ℤ) +
        (∑ i ∈ Finset.Icc 1 k, (i : ℤ) * ↑(w.countP fun a ↦ a.1.val == k - i && a.2 == false)) -
        ∑ i ∈ Finset.range k, ↑(w.countP fun a ↦ a.1.val == i && a.2 == true) := by
  rcases balances_nonneg_and_pos_of_mem_process k ((mem_signedHammersleyLanguage_iff k w).mp hw)
    with ⟨hp0, hn0, _⟩
  exact ⟨(posBalance k w).toNat, (negBalance k w).toNat, by omega,
    by linarith [Int.toNat_of_nonneg hp0, posBalance_apply k w],
    by linarith [Int.toNat_of_nonneg hn0, negBalance_apply k w]⟩

/-- A signed word `z` is weakly $k$-dominant if it starts with $k^+$ or $k^-$, both signed
balances are nonnegative, and at least one signed balance is strictly positive. -/
def IsWeakKDominant (k : ℕ) (z : List (SignedLetter k)) : Prop :=
  (z.head? = some (topPos k) ∨ z.head? = some (topNeg k)) ∧
    0 ≤ posBalance k z ∧ 0 ≤ negBalance k z ∧ (0 < posBalance k z ∨ 0 < negBalance k z)
theorem isWeakKDominant_def (k : ℕ) : IsWeakKDominant k = fun z ↦
    (z.head? = some (topPos k) ∨ z.head? = some (topNeg k)) ∧
      0 ≤ posBalance k z ∧ 0 ≤ negBalance k z ∧ (0 < posBalance k z ∨ 0 < negBalance k z) := by rfl
@[simp, grind =] theorem isWeakKDominant_iff (k : ℕ) (z : List (SignedLetter k)) :
    IsWeakKDominant k z ↔ (z.head? = some (topPos k) ∨ z.head? = some (topNeg k)) ∧
      0 ≤ posBalance k z ∧ 0 ≤ negBalance k z ∧ (0 < posBalance k z ∨ 0 < negBalance k z) := by rfl
instance instDecidableIsWeakKDominant (k : ℕ) (z : List (SignedLetter k)) :
    Decidable (IsWeakKDominant k z) := decidable_of_iff _ (isWeakKDominant_iff k z).symm

theorem IsKDominant.isWeakKDominant {k : ℕ} {z : List (SignedLetter k)}
    (hz : IsKDominant k z) : IsWeakKDominant k z := by
  rcases (isKDominant_iff k z).mp hz with ⟨hhd, hp, hn⟩ | ⟨hhd, hp, hn⟩
  exacts [⟨Or.inl hhd, by omega, hn, Or.inl hp⟩, ⟨Or.inr hhd, hp, by omega, Or.inr hn⟩]

/-- A signed word `z` is prefix-weakly-$k$-dominant if `z` and all nonempty prefixes of `z` are
weakly $k$-dominant. -/
def IsPrefixWeakKDominant (k : ℕ) (z : List (SignedLetter k)) : Prop :=
  IsWeakKDominant k z ∧ ∀ p : List (SignedLetter k), p ≠ [] → p <+: z → IsWeakKDominant k p
theorem isPrefixWeakKDominant_def (k : ℕ) : IsPrefixWeakKDominant k = fun z ↦
    IsWeakKDominant k z ∧
      ∀ p : List (SignedLetter k), p ≠ [] → p <+: z → IsWeakKDominant k p := by rfl
@[simp, grind =] theorem isPrefixWeakKDominant_iff (k : ℕ) (z : List (SignedLetter k)) :
    IsPrefixWeakKDominant k z ↔ IsWeakKDominant k z ∧
      ∀ p : List (SignedLetter k), p ≠ [] → p <+: z → IsWeakKDominant k p := by rfl
instance instDecidableIsPrefixWeakKDominant (k : ℕ) (z : List (SignedLetter k)) :
    Decidable (IsPrefixWeakKDominant k z) :=
  decidable_of_iff (IsWeakKDominant k z ∧ ∀ p ∈ z.inits, p ≠ [] → IsWeakKDominant k p) <| by
    rw [isPrefixWeakKDominant_iff]
    exact ⟨fun ⟨hz, hp⟩ ↦ ⟨hz, fun p hne hpre ↦ hp p ((List.mem_inits p z).mpr hpre) hne⟩,
      fun ⟨hz, hp⟩ ↦ ⟨hz, fun p hmem hne ↦ hp p hne ((List.mem_inits p z).mp hmem)⟩⟩

theorem IsPrefixKDominant.isPrefixWeakKDominant {k : ℕ} {z : List (SignedLetter k)}
    (hz : IsPrefixKDominant k z) : IsPrefixWeakKDominant k z := by
  rcases (isPrefixKDominant_iff k z).mp hz with ⟨hz0, hall⟩
  exact ⟨hz0.isWeakKDominant, fun p hpne hp ↦ (hall p hpne hp).isWeakKDominant⟩

/-- Every word in $L(H_k^{\mathrm{sign}})$ is weakly $k$-dominant. -/
theorem isWeakKDominant_of_mem_signedHammersleyLanguage (k : ℕ) {w : List (SignedLetter k)}
    (hw : w ∈ signedHammersleyLanguage k) : IsWeakKDominant k w := by
  rcases balances_nonneg_and_pos_of_mem_process k ((mem_signedHammersleyLanguage_iff k w).mp hw)
    with ⟨hp0, hn0, hstrict⟩
  exact ⟨starts_with_top_of_mem_signedHammersleyLanguage k hw, hp0, hn0, hstrict⟩

/-- Every word in $L(H_k^{\mathrm{sign}})$ has all nonempty prefixes weakly $k$-dominant. -/
theorem isPrefixWeakKDominant_of_mem_signedHammersleyLanguage (k : ℕ) {w : List (SignedLetter k)}
    (hw : w ∈ signedHammersleyLanguage k) : IsPrefixWeakKDominant k w :=
  ⟨isWeakKDominant_of_mem_signedHammersleyLanguage k hw, fun _ hpne hp ↦
    isWeakKDominant_of_mem_signedHammersleyLanguage k
      (prefix_mem_signedHammersleyLanguage k hw hpne hp)⟩

/-- For every $k \ge 1$, $k^+(k-1)^- \in L(H_k^{\mathrm{sign}})$ is weakly $k$-dominant yet starts
with $k^+$ while having positive balance $0$, refuting `IsKDominant` and `IsPrefixKDominant`. -/
theorem first_letter_strict_counterexample {k : ℕ} (hk : 1 ≤ k) :
    let w : List (SignedLetter k) := [topPos k, (⟨k - 1, by omega⟩, true)]
    w ∈ signedHammersleyLanguage k ∧ w.head? = some (topPos k) ∧ posBalance k w = 0 ∧
      negBalance k w = 1 ∧ IsWeakKDominant k w ∧ ¬ IsKDominant k w ∧ ¬ IsPrefixKDominant k w := by
  intro w
  have hstep : signedHammersleyStep k [topNeg k] 0 false = w := by
    rw [signedHammersleyStep_apply]
    simp only [Fin.val_zero, List.take_zero, List.drop_zero, List.nil_append, List.singleton_append]
    exact congrArg (topPos k :: ·)
      (decFirstOfPol_cons_pos_match true (j := Fin.last k) (by simp; omega) [])
  have hmem : w ∈ signedHammersleyLanguage k := by
    rw [mem_signedHammersleyLanguage_iff, ← hstep]
    exact InSignedHammersleyProcess.step (InSignedHammersleyProcess.single true) 0 false
  have hpbal : posBalance k w = 0 := by
    simp only [w, posBalance_cons, posBalance_nil, signedLetterWeight_same,
      signedLetterWeight_of_ne k (by decide : true ≠ false)]; omega
  have hnbal : negBalance k w = 1 := by
    simp [w, signedLetterWeight_same, signedLetterWeight_of_ne k (by decide : false ≠ true)]
  have hnot_dom : ¬ IsKDominant k w := by
    rw [isKDominant_iff]; rintro (⟨_, hp, _⟩ | ⟨hhd, _, _⟩); exacts [by omega, by simp [w] at hhd]
  exact ⟨hmem, rfl, hpbal, hnbal, isWeakKDominant_of_mem_signedHammersleyLanguage k hmem,
    hnot_dom, fun h ↦ hnot_dom ((isPrefixKDominant_iff k w).mp h).1⟩

/-- Concrete $k = 2$ counterexample $[2^+, 1^-]$ separating $L(H_2^{\mathrm{sign}})$ from
`IsKDominant 2` and `IsPrefixKDominant 2`. -/
theorem fig2_pos2_neg1_counterexample :
    [posLetter 2 2, negLetter 2 1] ∈ signedHammersleyLanguage 2 ∧
      posBalance 2 [posLetter 2 2, negLetter 2 1] = 0 ∧
      negBalance 2 [posLetter 2 2, negLetter 2 1] = 1 ∧
      ¬ IsKDominant 2 [posLetter 2 2, negLetter 2 1] ∧
      ¬ IsPrefixKDominant 2 [posLetter 2 2, negLetter 2 1] := by
  rcases first_letter_strict_counterexample (k := 2) (by decide) with ⟨h1, _, h3, h4, _, h6, h7⟩
  exact ⟨h1, h3, h4, h6, h7⟩

/-! ### Preimage balance invariance and characterization of $L(H_k^{\mathrm{sign}})$ -/

private theorem balanceOfPol_nonneg_of_forall_pol {k : ℕ} {pol : Bool}
    {u : List (SignedLetter k)} (hu : ∀ a ∈ u, a.2 = pol) : 0 ≤ balanceOfPol k pol u := by
  induction u with
  | nil => simp [balanceOfPol_nil]
  | cons a u ih =>
    rw [balanceOfPol_cons]; rcases a with ⟨j, b⟩; obtain rfl : b = pol := hu _ List.mem_cons_self
    have := ih fun x hx ↦ hu x (List.mem_cons_of_mem (j, b) hx)
    rw [signedLetterWeight_same]; omega

private theorem balanceOfPol_prune_inc_eq {k : ℕ} (b pol : Bool)
    (w₀ u₁ u₂ : List (SignedLetter k)) {j : Fin (k + 1)} (hj : j.val < k) :
    balanceOfPol k b (w₀ ++ u₁ ++ [(⟨j.val + 1, by omega⟩, !pol)] ++ u₂) =
      balanceOfPol k b (w₀ ++ [topLetter k pol] ++ u₁ ++ [(j, !pol)] ++ u₂) := by
  simp only [balanceOfPol_append, balanceOfPol_singleton]; by_cases hb : b = pol
  · subst hb; simp only [signedLetterWeight_same,
      signedLetterWeight_of_ne k (by cases b <;> decide : (!b) ≠ b)]; omega
  · obtain rfl : b = !pol := by cases b <;> cases pol <;> simp_all
    simp only [signedLetterWeight_same,
      signedLetterWeight_of_ne k (by cases pol <;> decide : pol ≠ !pol)]; simp

/-- Removing `topLetter k pol` while incrementing `(j, !pol)` (`j < k`) preserves `posBalance`. -/
theorem posBalance_prune_inc_eq {k : ℕ} (pol : Bool) (w₀ u₁ u₂ : List (SignedLetter k))
    {j : Fin (k + 1)} (hj : j.val < k) :
    posBalance k (w₀ ++ u₁ ++ [(⟨j.val + 1, by omega⟩, !pol)] ++ u₂) =
      posBalance k (w₀ ++ [topLetter k pol] ++ u₁ ++ [(j, !pol)] ++ u₂) :=
  balanceOfPol_prune_inc_eq false pol w₀ u₁ u₂ hj

/-- Removing `topLetter k pol` while incrementing `(j, !pol)` (`j < k`) preserves `negBalance`. -/
theorem negBalance_prune_inc_eq {k : ℕ} (pol : Bool) (w₀ u₁ u₂ : List (SignedLetter k))
    {j : Fin (k + 1)} (hj : j.val < k) :
    negBalance k (w₀ ++ u₁ ++ [(⟨j.val + 1, by omega⟩, !pol)] ++ u₂) =
      negBalance k (w₀ ++ [topLetter k pol] ++ u₁ ++ [(j, !pol)] ++ u₂) :=
  balanceOfPol_prune_inc_eq true pol w₀ u₁ u₂ hj

private theorem strict_balance_of_prefix_nonneg (k : ℕ) {z : List (SignedLetter k)}
    (hhead : z.head? = some (topPos k) ∨ z.head? = some (topNeg k))
    (hall : ∀ p : List (SignedLetter k), p ≠ [] → p <+: z →
      0 ≤ posBalance k p ∧ 0 ≤ negBalance k p) : 0 < posBalance k z ∨ 0 < negBalance k z := by
  have hzne : z ≠ [] := by rintro rfl; simp at hhead
  have hsplit : z = z.dropLast ++ [z.getLast hzne] := (List.dropLast_append_getLast hzne).symm
  by_cases hdl : z.dropLast = []
  · rw [hsplit, hdl, List.nil_append] at hhead ⊢
    rcases hhead with h | h <;> simp only [List.head?_cons, Option.some.injEq] at h <;> rw [h]
    exacts [Or.inl (by simp [signedLetterWeight_same]), Or.inr (by simp [signedLetterWeight_same])]
  · rcases hall z.dropLast hdl ⟨[z.getLast hzne], hsplit.symm⟩ with ⟨hp0, hn0⟩
    rw [hsplit]; rcases z.getLast hzne with ⟨_, _ | _⟩
    · exact Or.inl (by simp only [posBalance_append, posBalance_cons, posBalance_nil,
        signedLetterWeight_same]; omega)
    · exact Or.inr (by simp only [negBalance_append, negBalance_cons, negBalance_nil,
        signedLetterWeight_same]; omega)

/-- Prefix weak $k$-dominance is equivalent to starting with $\{k^+, k^-\}$ and having both signed
balances nonnegative on every nonempty prefix. -/
theorem isPrefixWeakKDominant_iff_prefix_balances_nonneg (k : ℕ) (z : List (SignedLetter k)) :
    IsPrefixWeakKDominant k z ↔ (z.head? = some (topPos k) ∨ z.head? = some (topNeg k)) ∧
      ∀ p : List (SignedLetter k), p ≠ [] → p <+: z → 0 ≤ posBalance k p ∧ 0 ≤ negBalance k p := by
  refine ⟨fun ⟨hx, hall⟩ ↦ ⟨((isWeakKDominant_iff k z).mp hx).1, fun p hpne hp ↦
      let hwp := (isWeakKDominant_iff k p).mp (hall p hpne hp); ⟨hwp.2.1, hwp.2.2.1⟩⟩,
    fun ⟨hhead, hall⟩ ↦ ?_⟩
  have hzne : z ≠ [] := by rintro rfl; simp at hhead
  have hweak (p : List (SignedLetter k)) (hpne : p ≠ []) (hp : p <+: z) : IsWeakKDominant k p := by
    have hphead : p.head? = z.head? := by
      rcases hp with ⟨_, rfl⟩; cases p with | nil => exact absurd rfl hpne | cons _ _ => rfl
    rcases hall p hpne hp with ⟨hp0, hn0⟩
    exact (isWeakKDominant_iff k p).mpr ⟨hphead ▸ hhead, hp0, hn0,
      strict_balance_of_prefix_nonneg k (hphead ▸ hhead)
        fun q hqne hqp ↦ hall q hqne (hqp.trans hp)⟩
  exact (isPrefixWeakKDominant_iff k z).mpr ⟨hweak z hzne List.prefix_rfl, hweak⟩

private theorem exists_last_topLetter_split {k : ℕ} {z : List (SignedLetter k)}
    (h : ∃ a ∈ z, a.1 = Fin.last k) : ∃ (w₀ u : List (SignedLetter k)) (pol : Bool),
      z = w₀ ++ [topLetter k pol] ++ u ∧ ∀ a ∈ u, a.1.val < k := by
  induction z with
  | nil => simp at h
  | cons x z' ih =>
    by_cases hz' : ∃ a ∈ z', a.1 = Fin.last k
    · rcases ih hz' with ⟨w₀, u, pol, rfl, hu⟩; exact ⟨x :: w₀, u, pol, rfl, hu⟩
    · refine ⟨[], z', x.2, ?_, fun a ha ↦ ?_⟩
      · rcases h with ⟨a, ha, hlast⟩; rcases List.mem_cons.mp ha with rfl | haz'
        · rcases a with ⟨_, _⟩; dsimp at hlast; subst hlast; rfl
        · exact absurd ⟨a, haz', hlast⟩ hz'
      · exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.1.isLt) fun hv ↦ hz' ⟨a, ha, Fin.ext hv⟩

private theorem split_first_opp_pol {k : ℕ} (pol : Bool) (u : List (SignedLetter k)) :
    (∀ a ∈ u, a.2 = pol) ∨ ∃ (u₁ u₂ : List (SignedLetter k)) (j : Fin (k + 1)),
      (∀ a ∈ u₁, a.2 = pol) ∧ u = u₁ ++ [(j, !pol)] ++ u₂ := by
  induction u with
  | nil => exact Or.inl (by simp)
  | cons a u' ih =>
    rcases a with ⟨j, b⟩; by_cases hb : b = pol
    · subst hb; rcases ih with hall | ⟨u₁, u₂, j', hu₁, rfl⟩
      · exact Or.inl fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hxu'; exacts [rfl, hall x hxu']
      · refine Or.inr ⟨(j, b) :: u₁, u₂, j', fun x hx ↦ ?_, rfl⟩
        rcases List.mem_cons.mp hx with rfl | hxu₁; exacts [rfl, hu₁ x hxu₁]
    · obtain rfl : b = !pol := by cases b <;> cases pol <;> simp_all
      exact Or.inr ⟨[], u', j, by simp, rfl⟩
private theorem prefix_append_cases {α : Type*} {p xs ys : List α} (h : p <+: xs ++ ys) :
    p <+: xs ∨ ∃ y₁ : List α, y₁ ≠ [] ∧ y₁ <+: ys ∧ p = xs ++ y₁ := by
  induction xs generalizing p with
  | nil => by_cases hp : p = []; exacts [Or.inl ⟨[], by simp [hp]⟩, Or.inr ⟨p, hp, h, rfl⟩]
  | cons _ xs ih => cases p with | nil => exact Or.inl List.nil_prefix | cons _ p' =>
      rcases List.cons_prefix_cons.mp (by simpa using h) with ⟨rfl, hp'⟩
      rcases ih hp' with h1 | ⟨y₁, hy₁ne, hy₁, rfl⟩
      exacts [Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h1⟩), Or.inr ⟨y₁, hy₁ne, hy₁, rfl⟩]
private theorem first_after_leading_top {k : ℕ} {pol : Bool} {a : SignedLetter k}
    {u' : List (SignedLetter k)} (ha : a.1.val < k)
    (hall : ∀ p : List (SignedLetter k), p ≠ [] → p <+: topLetter k pol :: a :: u' →
      0 ≤ posBalance k p ∧ 0 ≤ negBalance k p) : a.2 = !pol ∧ a.1.val = k - 1 := by
  have hbal := (balanceOfPol_nonneg_iff k pol [topLetter k pol, a]).mp
    (hall [topLetter k pol, a] (by simp) ⟨u', rfl⟩)
  rcases a with ⟨j, b⟩; dsimp at ha ⊢; by_cases hb : b = pol
  · subst hb; exfalso; have : balanceOfPol k (!b) [topLetter k b, (j, b)] < 0 := by
      rw [balanceOfPol_cons, balanceOfPol_singleton, signedLetterWeight_of_ne k (by simp),
        signedLetterWeight_of_ne k (by simp)]; simp; omega
    omega
  · obtain rfl : b = !pol := by cases b <;> cases pol <;> simp_all
    have : balanceOfPol k pol [topLetter k pol, (j, !pol)] = 1 - ((k : ℤ) - (j.val : ℤ)) := by
      rw [balanceOfPol_cons, balanceOfPol_singleton, signedLetterWeight_same,
        signedLetterWeight_of_ne k (by simp)]; ring
    exact ⟨rfl, by omega⟩

/-- Every prefix-weakly-$k$-dominant word over $\Gamma_k$ is generated by $H_k^{\mathrm{sign}}$. -/
theorem mem_signedHammersleyLanguage_of_isPrefixWeakKDominant (k : ℕ)
    {z : List (SignedLetter k)} (hz : IsPrefixWeakKDominant k z) :
    z ∈ signedHammersleyLanguage k := by
  suffices ∀ n : ℕ, ∀ z : List (SignedLetter k), z.length = n →
      IsPrefixWeakKDominant k z → z ∈ signedHammersleyLanguage k from this z.length z rfl hz
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z hlen hz
    rcases (isPrefixWeakKDominant_iff_prefix_balances_nonneg k z).mp hz with ⟨hhead, hall⟩
    have hzne : z ≠ [] := by rintro rfl; simp at hhead
    by_cases hlen1 : z.length = 1
    · rcases List.length_eq_one_iff.mp hlen1 with ⟨a, rfl⟩; rw [mem_signedHammersleyLanguage_iff]
      rcases hhead with h | h <;> simp only [List.head?_cons, Option.some.injEq] at h <;> rw [h]
      exacts [InSignedHammersleyProcess.single false, InSignedHammersleyProcess.single true]
    · have hlen2 : 2 ≤ z.length := by have := List.length_pos_iff.mpr hzne; omega
      have hex_top : ∃ a ∈ z, a.1 = Fin.last k := by
        cases z with | nil => exact absurd rfl hzne | cons _ _ =>
          rcases hhead with h | h <;> simp only [List.head?_cons, Option.some.injEq] at h <;>
            subst h <;> exact ⟨_, List.mem_cons_self, rfl⟩
      rcases exists_last_topLetter_split hex_top with ⟨w₀, u, pol, rfl, hu_lt⟩
      have hsame_bal (w₀_ne : w₀ ≠ []) (v₁ : List (SignedLetter k)) (hv₁_pol : ∀ a ∈ v₁, a.2 = pol)
          (hv₁_pre : w₀ ++ [topLetter k pol] ++ v₁ <+: w₀ ++ [topLetter k pol] ++ u) :
          0 ≤ posBalance k (w₀ ++ v₁) ∧ 0 ≤ negBalance k (w₀ ++ v₁) := by
        rw [balanceOfPol_nonneg_iff k pol]
        have hw₀_bal := (balanceOfPol_nonneg_iff k pol w₀).mp
          (hall w₀ w₀_ne (by rw [List.append_assoc]; exact List.prefix_append w₀ _))
        have hv₁_nonneg := balanceOfPol_nonneg_of_forall_pol hv₁_pol
        have htop0 : balanceOfPol k (!pol) [topLetter k pol] = 0 := by
          rw [balanceOfPol_singleton, signedLetterWeight_of_ne k (by simp)]; simp
        have h2 := ((balanceOfPol_nonneg_iff k pol _).mp (hall _ (by simp [w₀_ne]) hv₁_pre)).2
        simp only [balanceOfPol_append, htop0, add_zero] at h2 ⊢; exact ⟨by omega, h2⟩
      rcases split_first_opp_pol pol u with hu_all_pol | ⟨u₁, u₂, j, hu₁_pol, rfl⟩
      · have hw₀_ne : w₀ ≠ [] := by
          rintro rfl; cases u with | nil => simp at hlen2 | cons a _ =>
            have h1 := (first_after_leading_top (hu_lt a List.mem_cons_self) hall).1
            rw [hu_all_pol a List.mem_cons_self] at h1; cases pol <;> simp at h1
        let w₁ := w₀ ++ u
        have hw₁_head : w₁.head? = some (topPos k) ∨ w₁.head? = some (topNeg k) :=
          (show w₁.head? = (w₀ ++ [topLetter k pol] ++ u).head? by
            cases w₀ with | nil => exact absurd rfl hw₀_ne | cons _ _ => rfl) ▸ hhead
        have hw₁_dom : IsPrefixWeakKDominant k w₁ := by
          rw [isPrefixWeakKDominant_iff_prefix_balances_nonneg]
          refine ⟨hw₁_head, fun p hpne hp ↦ ?_⟩
          rcases prefix_append_cases hp with hp_w₀ | ⟨v₁, _, hv₁_u, rfl⟩
          · exact hall p hpne
              (hp_w₀.trans (by rw [List.append_assoc]; exact List.prefix_append _ _))
          · refine hsame_bal hw₀_ne v₁ (fun a ha ↦ hu_all_pol a (hv₁_u.subset ha)) ?_
            rcases hv₁_u with ⟨r, rfl⟩; exact ⟨r, by simp [List.append_assoc]⟩
        have hw₁_mem := (mem_signedHammersleyLanguage_iff k w₁).mp
          (ih w₁.length (by subst hlen; simp [w₁]) w₁ rfl hw₁_dom)
        have hstep : signedHammersleyStep k w₁ ⟨w₀.length, by simp [w₁]; omega⟩ pol =
            w₀ ++ [topLetter k pol] ++ u := by
          rw [signedHammersleyStep_apply]
          have hdec : decFirstOfPol k (!pol) u = u := decFirstOfPol_eq_self_iff.mpr fun a ha h' ↦ by
            rw [hu_all_pol a ha] at h'; cases pol <;> simp at h'
          simp [w₁, hdec]
        rw [mem_signedHammersleyLanguage_iff, ← hstep]
        exact InSignedHammersleyProcess.step hw₁_mem _ pol
      · have hj_lt : j.val < k := hu_lt (j, !pol) (by simp)
        let s' : SignedLetter k := (⟨j.val + 1, by omega⟩, !pol)
        let w₂ := w₀ ++ u₁ ++ [s'] ++ u₂
        have hw₀_nil_u₁ : w₀ = [] → u₁ = [] := by
          rintro rfl; cases u₁ with | nil => rfl | cons a _ =>
            have h1 := (first_after_leading_top (hu_lt a (by simp)) hall).1
            rw [hu₁_pol a List.mem_cons_self] at h1; cases pol <;> simp at h1
        have hw₂_head : w₂.head? = some (topPos k) ∨ w₂.head? = some (topNeg k) := by
          by_cases hw₀_eq : w₀ = []
          · have hu₁_nil := hw₀_nil_u₁ hw₀_eq; subst hw₀_eq hu₁_nil
            have hj_eq := (first_after_leading_top (u' := u₂) hj_lt (by simpa using hall)).2
            have hs'_top : s' = topLetter k (!pol) :=
              Prod.ext (Fin.ext (by dsimp [s'] at hj_eq ⊢; omega)) rfl
            simp only [w₂, List.nil_append, List.singleton_append, List.head?_cons, hs'_top]
            cases pol <;> simp
          · exact (show w₂.head? = (w₀ ++ [topLetter k pol] ++ (u₁ ++ [(j, !pol)] ++ u₂)).head? by
              cases w₀ with | nil => exact absurd rfl hw₀_eq | cons _ _ => rfl) ▸ hhead
        have hw₂_dom : IsPrefixWeakKDominant k w₂ := by
          rw [isPrefixWeakKDominant_iff_prefix_balances_nonneg]
          refine ⟨hw₂_head, fun p hpne hp ↦ ?_⟩
          rw [show w₂ = (w₀ ++ u₁) ++ ([s'] ++ u₂) by simp [w₂, List.append_assoc]] at hp
          rcases prefix_append_cases hp with hp_left | ⟨q, hqne, hq_right, rfl⟩
          · rcases prefix_append_cases hp_left with hp_w₀ | ⟨v₁, hv₁ne, hv₁_u₁, rfl⟩
            · exact hall p hpne
                (hp_w₀.trans (by rw [List.append_assoc]; exact List.prefix_append _ _))
            · refine hsame_bal (fun h0 ↦ hv₁ne (List.prefix_nil.mp (hw₀_nil_u₁ h0 ▸ hv₁_u₁)))
                v₁ (fun a ha ↦ hu₁_pol a (hv₁_u₁.subset ha)) ?_
              rcases hv₁_u₁ with ⟨r, rfl⟩
              exact ⟨r ++ [(j, !pol)] ++ u₂, by simp [List.append_assoc]⟩
          · cases q with | nil => exact absurd rfl hqne | cons _ r₁ =>
              rcases List.cons_prefix_cons.mp (by simpa using hq_right) with ⟨rfl, hr₁⟩
              have hz_pre : w₀ ++ [topLetter k pol] ++ u₁ ++ [(j, !pol)] ++ r₁ <+:
                  w₀ ++ [topLetter k pol] ++ (u₁ ++ [(j, !pol)] ++ u₂) := by
                rcases hr₁ with ⟨t, rfl⟩; exact ⟨t, by simp [List.append_assoc]⟩
              rw [show w₀ ++ u₁ ++ (s' :: r₁) = w₀ ++ u₁ ++ [s'] ++ r₁ by simp [List.append_assoc],
                posBalance_prune_inc_eq pol w₀ u₁ r₁ hj_lt,
                negBalance_prune_inc_eq pol w₀ u₁ r₁ hj_lt]
              exact hall _ (by simp) hz_pre
        have hw₂_mem := (mem_signedHammersleyLanguage_iff k w₂).mp
          (ih w₂.length (by subst hlen; simp [w₂]) w₂ rfl hw₂_dom)
        have hstep : signedHammersleyStep k w₂ ⟨w₀.length, by simp [w₂]; omega⟩ pol =
            w₀ ++ [topLetter k pol] ++ (u₁ ++ [(j, !pol)] ++ u₂) := by
          have hw₂_split : w₂ = w₀ ++ (u₁ ++ s' :: u₂) := by simp [w₂, List.append_assoc]
          rw [signedHammersleyStep_apply, show w₂.take w₀.length = w₀ by rw [hw₂_split]; simp,
            show w₂.drop w₀.length = u₁ ++ s' :: u₂ by rw [hw₂_split]; simp]
          have hdec : decFirstOfPol k (!pol) (u₁ ++ s' :: u₂) = u₁ ++ (j, !pol) :: u₂ := by
            simpa [s'] using decFirstOfPol_append_cons_of_forall (pol := !pol) (v₂ := u₂)
              (fun a ha h' ↦ by rw [hu₁_pol a ha] at h'; cases pol <;> simp at h')
              (show 0 < (⟨j.val + 1, by omega⟩ : Fin (k + 1)).val by simp)
          rw [hdec]; simp [List.append_assoc]
        rw [mem_signedHammersleyLanguage_iff, ← hstep]
        exact InSignedHammersleyProcess.step hw₂_mem _ pol

/-- Every prefix-$k$-dominant word over $\Gamma_k$ is generated by $H_k^{\mathrm{sign}}$. -/
theorem mem_signedHammersleyLanguage_of_isPrefixKDominant (k : ℕ)
    {z : List (SignedLetter k)} (hz : IsPrefixKDominant k z) :
    z ∈ signedHammersleyLanguage k :=
  mem_signedHammersleyLanguage_of_isPrefixWeakKDominant k hz.isPrefixWeakKDominant

/-- Exact characterization of $L(H_k^{\mathrm{sign}})$ via prefix weak $k$-dominance. -/
theorem mem_signedHammersleyLanguage_iff_isPrefixWeakKDominant (k : ℕ)
    (z : List (SignedLetter k)) : z ∈ signedHammersleyLanguage k ↔ IsPrefixWeakKDominant k z :=
  ⟨isPrefixWeakKDominant_of_mem_signedHammersleyLanguage k,
    mem_signedHammersleyLanguage_of_isPrefixWeakKDominant k⟩

/-- Prefix-balance characterization of $L(H_k^{\mathrm{sign}})$: $z \in L(H_k^{\mathrm{sign}})$
iff $z$ starts with $k^+$ or $k^-$ and all nonempty prefixes have nonnegative signed balances. -/
theorem mem_signedHammersleyLanguage_iff_prefix_balances_nonneg (k : ℕ)
    (z : List (SignedLetter k)) : z ∈ signedHammersleyLanguage k ↔
      (z.head? = some (topPos k) ∨ z.head? = some (topNeg k)) ∧
        ∀ p : List (SignedLetter k), p ≠ [] → p <+: z →
          0 ≤ posBalance k p ∧ 0 ≤ negBalance k p := by
  rw [mem_signedHammersleyLanguage_iff_isPrefixWeakKDominant k,
    isPrefixWeakKDominant_iff_prefix_balances_nonneg]

private theorem prefix_len3_cases {α : Type*} {p : List α} {a b c : α} (h : p <+: [a, b, c]) :
    p = [] ∨ p = [a] ∨ p = [a, b] ∨ p = [a, b, c] := by
  rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩; · exact Or.inl rfl
  · obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp h; exact Or.inr (Or.inl rfl)
  · obtain ⟨rfl, h1⟩ := List.cons_prefix_cons.mp h
    obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp h1; exact Or.inr (Or.inr (Or.inl rfl))
  · obtain ⟨rfl, h1⟩ := List.cons_prefix_cons.mp h; obtain ⟨rfl, h2⟩ := List.cons_prefix_cons.mp h1
    obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp h2; exact Or.inr (Or.inr (Or.inr rfl))
  · exfalso; have := h.length_le; simp at this

/-- Intended-domain witness for $k = 2$ exhibiting length-$3$ words inside and outside
$L(H_2^{\mathrm{sign}})$. -/
theorem thm_main_nonvacuity_witness :
    [posLetter 2 2, posLetter 2 2, negLetter 2 1] ∈ signedHammersleyLanguage 2 ∧
      [posLetter 2 2, negLetter 2 1, posLetter 2 1] ∈ signedHammersleyLanguage 2 ∧
      [posLetter 2 2, negLetter 2 2, posLetter 2 0] ∉ signedHammersleyLanguage 2 ∧
      [posLetter 2 1, posLetter 2 2, negLetter 2 2] ∉ signedHammersleyLanguage 2 := by
  simp only [mem_signedHammersleyLanguage_iff_prefix_balances_nonneg 2]
  refine ⟨⟨Or.inl rfl, fun p hpne hp ↦ ?_⟩, ⟨Or.inl rfl, fun p hpne hp ↦ ?_⟩,
    fun ⟨_, hall⟩ ↦ ?_, fun ⟨hhd, _⟩ ↦ by simp at hhd⟩
  · rcases prefix_len3_cases hp with rfl | rfl | rfl | rfl; · exact absurd rfl hpne
    all_goals simp [signedLetterWeight_apply]
  · rcases prefix_len3_cases hp with rfl | rfl | rfl | rfl; · exact absurd rfl hpne
    all_goals simp [signedLetterWeight_apply]
  · have h := (hall [posLetter 2 2, negLetter 2 2, posLetter 2 0] (by simp) List.prefix_rfl).2
    simp [signedLetterWeight_apply] at h

/-! ### Deterministic one-counter decomposition of $L(H_k^{\mathrm{sign}})$ -/

/-- Control state space for the deterministic one-counter automata enforcing nonnegativity of
`posBalance` and `negBalance` across all nonempty prefixes. -/
inductive DominanceDOCAState (k : ℕ)
  /-- Initial control state before reading the first input symbol. -/
  | start
  /-- Active accepting state whose counter value records the current prefix balance. -/
  | run
  /-- Intermediate `ε`-decrement state performing `rem.val + 1` remaining counter decrements. -/
  | pop (rem : Fin k)
  /-- Non-accepting sink state entered upon an invalid initial letter or negative balance. -/
  | dead
  deriving DecidableEq, Repr
instance instFintypeDominanceDOCAState (k : ℕ) : Fintype (DominanceDOCAState k) :=
  Fintype.ofEquiv (Fin 3 ⊕ Fin k)
    { toFun := fun | .inl 0 => .start | .inl 1 => .run | .inl _ => .dead | .inr rem => .pop rem
      invFun := fun | .start => .inl 0 | .run => .inl 1 | .dead => .inl 2 | .pop rem => .inr rem
      left_inv := fun | .inl ⟨0, _⟩ | .inl ⟨1, _⟩ | .inl ⟨2, _⟩ | .inr _ => by rfl
      right_inv := fun q ↦ by cases q <;> rfl }
private def polDominanceReadRun (k : ℕ) (pol posFlag : Bool)
    (a : SignedLetter k) : DominanceDOCAState k × CounterOp :=
  if a.2 = pol then (.run, .inc) else if _ : a.1.val < k then
    if !posFlag then (.dead, .stay) else if k - a.1.val = 1 then (.run, .dec)
    else (.pop ⟨k - a.1.val - 2, by omega⟩, .dec) else (.run, .stay)
private def polDominanceDOCA (k : ℕ) (pol : Bool) :
    DeterministicOneCounterAutomaton (SignedLetter k) (DominanceDOCAState k) where
  start := .start
  accept q := q == .run
  step q posFlag := match q with
    | .start => .inr fun a ↦ if a = topLetter k pol then (.run, .inc)
        else if a = topLetter k (!pol) then (.run, .stay) else (.dead, .stay)
    | .run => .inr (polDominanceReadRun k pol posFlag)
    | .pop rem => .inl <| if !posFlag then (.dead, .stay)
        else if rem.val = 0 then (.run, .dec) else (.pop ⟨rem.val - 1, by omega⟩, .dec)
    | .dead => .inr fun _ ↦ (.dead, .stay)

/-- Deterministic one-counter automaton accepting words starting with $k^+$ or $k^-$ whose
nonempty prefixes all satisfy `0 ≤ posBalance k p`. -/
def posDominanceDOCA (k : ℕ) :
    DeterministicOneCounterAutomaton (SignedLetter k) (DominanceDOCAState k) :=
  polDominanceDOCA k false
@[simp, grind =] theorem posDominanceDOCA_start (k : ℕ) :
    (posDominanceDOCA k).start = .start := by rfl
@[simp, grind =] theorem posDominanceDOCA_accept (k : ℕ) (q : DominanceDOCAState k) :
    (posDominanceDOCA k).accept q = (q == .run) := by rfl

/-- Deterministic one-counter automaton accepting words starting with $k^+$ or $k^-$ whose
nonempty prefixes all satisfy `0 ≤ negBalance k p`. -/
def negDominanceDOCA (k : ℕ) :
    DeterministicOneCounterAutomaton (SignedLetter k) (DominanceDOCAState k) :=
  polDominanceDOCA k true
@[simp, grind =] theorem negDominanceDOCA_start (k : ℕ) :
    (negDominanceDOCA k).start = .start := by rfl
@[simp, grind =] theorem negDominanceDOCA_accept (k : ℕ) (q : DominanceDOCAState k) :
    (negDominanceDOCA k).accept q = (q == .run) := by rfl

private def docaReachesAccept {α Q : Type*} (C : DeterministicOneCounterAutomaton α Q)
    (cfg : DeterministicOneCounterAutomaton.Cfg α Q) : Prop :=
  ∃ q : Q, ∃ c' : ℕ, C.Steps cfg (q, [], c') ∧ C.accept q = true
private theorem step_eps_eq {α Q : Type*} {C : DeterministicOneCounterAutomaton α Q}
    {q q' : Q} {w : List α} {c c' : ℕ} {op : CounterOp}
    (hstep : C.step q (decide (0 < c)) = .inl (q', op)) (hc : op.apply c = c') :
    C.Step (q, w, c) (q', w, c') := hc ▸ DeterministicOneCounterAutomaton.Step.eps hstep
private theorem step_read_eq {α Q : Type*} {C : DeterministicOneCounterAutomaton α Q}
    {q q' : Q} {a : α} {w : List α} {c c' : ℕ} {f : α → Q × CounterOp} {op : CounterOp}
    (hstep : C.step q (decide (0 < c)) = .inr f) (ha : f a = (q', op)) (hc : op.apply c = c') :
    C.Step (q, a :: w, c) (q', w, c') := hc ▸ DeterministicOneCounterAutomaton.Step.of_read hstep ha
private theorem docaReachesAccept_step_iff {α Q : Type*}
    {C : DeterministicOneCounterAutomaton α Q}
    {cfg₁ cfg₂ : DeterministicOneCounterAutomaton.Cfg α Q}
    (hstep : C.Step cfg₁ cfg₂) (hnot : ¬ (cfg₁.2.1 = [] ∧ C.accept cfg₁.1 = true)) :
    docaReachesAccept C cfg₁ ↔ docaReachesAccept C cfg₂ := by
  refine ⟨?_, fun ⟨q, c', hsteps, hacc⟩ ↦ ⟨q, c', Relation.ReflTransGen.head hstep hsteps, hacc⟩⟩
  rintro ⟨q, c', hsteps, hacc⟩
  rcases Relation.ReflTransGen.cases_head hsteps with hEq | ⟨_, hstep', hrest⟩
  · subst hEq; exact absurd ⟨rfl, hacc⟩ hnot
  · rw [← C.step_deterministic hstep hstep'] at hrest; exact ⟨q, c', hrest, hacc⟩
private theorem docaReachesAccept_nil_of_inr {α Q : Type*}
    {C : DeterministicOneCounterAutomaton α Q} {q : Q} {c : ℕ} {f : α → Q × CounterOp}
    (hstep : C.step q (decide (0 < c)) = .inr f) :
    docaReachesAccept C (q, [], c) ↔ C.accept q = true := by
  refine ⟨?_, fun hacc ↦ ⟨q, c, Relation.ReflTransGen.refl, hacc⟩⟩
  rintro ⟨_, _, hsteps, hacc⟩
  rcases Relation.ReflTransGen.cases_head hsteps with hEq | ⟨_, hst, _⟩
  · exact (Prod.mk.inj hEq).1 ▸ hacc
  · cases hst with | eps heps => rw [hstep] at heps; exact absurd heps Sum.inr_ne_inl
private theorem not_polDominanceDOCA_reachesAccept_dead (k : ℕ) (pol : Bool) :
    ∀ (u : List (SignedLetter k)) (c : ℕ),
      ¬ docaReachesAccept (polDominanceDOCA k pol) (.dead, u, c)
  | [], c => by
    rw [docaReachesAccept_nil_of_inr (C := polDominanceDOCA k pol)
      (f := fun _ ↦ (DominanceDOCAState.dead, CounterOp.stay)) rfl]; simp [polDominanceDOCA]
  | a :: u, c => by
    rw [docaReachesAccept_step_iff (step_read_eq (C := polDominanceDOCA k pol) (op := .stay)
      rfl rfl rfl) (by simp [polDominanceDOCA])]
    exact not_polDominanceDOCA_reachesAccept_dead k pol u c
private theorem polDominanceDOCA_reachesAccept_pop_iff (k : ℕ) (pol : Bool)
    (u : List (SignedLetter k)) : ∀ (n : ℕ) (hn : n < k) (c : ℕ),
      docaReachesAccept (polDominanceDOCA k pol) (.pop ⟨n, hn⟩, u, c) ↔
        n + 1 ≤ c ∧ docaReachesAccept (polDominanceDOCA k pol) (.run, u, c - (n + 1))
  | _, hn, 0 => by
    rw [docaReachesAccept_step_iff (step_eps_eq (C := polDominanceDOCA k pol) (op := .stay) rfl rfl)
      (by simp [polDominanceDOCA])]; simp [not_polDominanceDOCA_reachesAccept_dead]
  | 0, hn, c + 1 => by
    rw [docaReachesAccept_step_iff (step_eps_eq (C := polDominanceDOCA k pol) (op := .dec) rfl
      (Nat.add_sub_cancel c 1)) (by simp [polDominanceDOCA])]; simp
  | n + 1, hn, c + 1 => by
    have heps : (polDominanceDOCA k pol).step (.pop ⟨n + 1, hn⟩) (decide (0 < c + 1)) =
        .inl (.pop ⟨n, by omega⟩, .dec) := by simp [polDominanceDOCA]
    rw [docaReachesAccept_step_iff (step_eps_eq heps (Nat.add_sub_cancel c 1))
      (by simp [polDominanceDOCA]), polDominanceDOCA_reachesAccept_pop_iff k pol u n (by omega) c,
      show c - (n + 1) = c + 1 - (n + 1 + 1) by omega]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
private theorem polDominanceDOCA_reachesAccept_run_iff (k : ℕ) (pol : Bool) :
    ∀ (u : List (SignedLetter k)) (c : ℕ),
      docaReachesAccept (polDominanceDOCA k pol) (.run, u, c) ↔
        ∀ p : List (SignedLetter k), p <+: u → 0 ≤ (c : ℤ) + balanceOfPol k pol p
  | [], c => by
    rw [docaReachesAccept_nil_of_inr (C := polDominanceDOCA k pol)
      (f := polDominanceReadRun k pol (decide (0 < c))) rfl]
    simp only [polDominanceDOCA, beq_self_eq_true, true_iff, List.prefix_nil]
    rintro p rfl; simp [balanceOfPol_nil]
  | a :: u, c => by
    have hrhs_iff : (∀ p : List (SignedLetter k), p <+: a :: u →
          0 ≤ (c : ℤ) + balanceOfPol k pol p) ↔ 0 ≤ (c : ℤ) + signedLetterWeight k pol a ∧
          ∀ p' : List (SignedLetter k), p' <+: u →
            0 ≤ (c : ℤ) + signedLetterWeight k pol a + balanceOfPol k pol p' := by
      refine ⟨fun hall ↦ ⟨by simpa [balanceOfPol_singleton] using hall [a] ⟨u, rfl⟩, fun p' hp' ↦
          by have h := hall (a :: p') (List.cons_prefix_cons.mpr ⟨rfl, hp'⟩)
             rw [balanceOfPol_cons] at h; linarith⟩,
        fun ⟨_, hall'⟩ p hp ↦ ?_⟩
      cases p with
      | nil => simp [balanceOfPol_nil]
      | cons _ p' =>
        rcases List.cons_prefix_cons.mp hp with ⟨rfl, hp'⟩
        rw [balanceOfPol_cons]; linarith [hall' p' hp']
    rw [hrhs_iff]; rcases a with ⟨j, b⟩; by_cases hb : b = pol
    · subst hb
      rw [docaReachesAccept_step_iff (step_read_eq (C := polDominanceDOCA k b) (q' := .run)
        (op := .inc) rfl (by simp [polDominanceReadRun]) rfl) (by simp), CounterOp.apply_inc,
        polDominanceDOCA_reachesAccept_run_iff k b u (c + 1), signedLetterWeight_same,
        Nat.cast_add, Nat.cast_one]
      exact ⟨fun h ↦ ⟨by omega, h⟩, And.right⟩
    · obtain rfl : b = !pol := by cases b <;> cases pol <;> simp_all
      have hne : (!pol) ≠ pol := by cases pol <;> decide
      rw [signedLetterWeight_of_ne k hne]; by_cases hj : j.val < k
      · cases c with
        | zero =>
          rw [docaReachesAccept_step_iff (step_read_eq (C := polDominanceDOCA k pol) (q' := .dead)
            (op := .stay) rfl (by simp [polDominanceReadRun, hne, hj]) rfl) (by simp)]
          simp only [not_polDominanceDOCA_reachesAccept_dead, false_iff, not_and]; omega
        | succ c' =>
          by_cases hd1 : k - j.val = 1
          · rw [docaReachesAccept_step_iff (step_read_eq (C := polDominanceDOCA k pol) (q' := .run)
              (op := .dec) rfl (by simp [polDominanceReadRun, hne, hj, hd1])
              (Nat.add_sub_cancel c' 1)) (by simp),
              polDominanceDOCA_reachesAccept_run_iff k pol u c',
              show (k : ℤ) - (j.val : ℤ) = 1 by omega, Nat.cast_add, Nat.cast_one]
            exact ⟨fun h ↦ ⟨by omega, fun p' hp' ↦ by linarith [h p' hp']⟩,
              fun ⟨_, h⟩ p' hp' ↦ by linarith [h p' hp']⟩
          · rw [docaReachesAccept_step_iff (step_read_eq (C := polDominanceDOCA k pol)
              (q' := .pop ⟨k - j.val - 2, by omega⟩) (op := .dec) rfl
              (by simp [polDominanceReadRun, hne, hj, hd1]) (Nat.add_sub_cancel c' 1)) (by simp),
              polDominanceDOCA_reachesAccept_pop_iff k pol u (k - j.val - 2) (by omega) c',
              polDominanceDOCA_reachesAccept_run_iff k pol u (c' - (k - j.val - 2 + 1))]
            have hcast (hle : k - j.val - 2 + 1 ≤ c') : ((c' - (k - j.val - 2 + 1) : ℕ) : ℤ) =
                ((c' + 1 : ℕ) : ℤ) - ((k : ℤ) - (j.val : ℤ)) := by omega
            exact ⟨fun ⟨hle, hall'⟩ ↦
                ⟨by omega, fun p' hp' ↦ by linarith [hall' p' hp', hcast hle]⟩,
              fun ⟨_, hall'⟩ ↦
                ⟨by omega, fun p' hp' ↦ by linarith [hall' p' hp', hcast (by omega)]⟩⟩
      · rw [docaReachesAccept_step_iff (step_read_eq (C := polDominanceDOCA k pol) (q' := .run)
          (op := .stay) rfl (by simp [polDominanceReadRun, hne, hj]) rfl) (by simp),
          CounterOp.apply_stay, polDominanceDOCA_reachesAccept_run_iff k pol u c,
          show (k : ℤ) - (j.val : ℤ) = 0 by omega, neg_zero, add_zero]
        exact ⟨fun h ↦ ⟨by omega, h⟩, And.right⟩
private theorem mem_polDominanceDOCA_language_iff (k : ℕ) (pol : Bool)
    (w : List (SignedLetter k)) : w ∈ (polDominanceDOCA k pol).language ↔
      (w.head? = some (topPos k) ∨ w.head? = some (topNeg k)) ∧
        ∀ p : List (SignedLetter k), p ≠ [] → p <+: w → 0 ≤ balanceOfPol k pol p := by
  rw [DeterministicOneCounterAutomaton.mem_language_iff,
    DeterministicOneCounterAutomaton.accepts_iff]
  change docaReachesAccept (polDominanceDOCA k pol) (.start, w, 0) ↔ _
  let fStart : SignedLetter k → DominanceDOCAState k × CounterOp := fun x ↦
    if x = topLetter k pol then (.run, .inc)
    else if x = topLetter k (!pol) then (.run, .stay) else (.dead, .stay)
  cases w with
  | nil =>
    rw [docaReachesAccept_nil_of_inr (C := polDominanceDOCA k pol) (f := fStart) rfl]
    simp [polDominanceDOCA]
  | cons a u =>
    have htop_iff : (a = topPos k ∨ a = topNeg k) ↔
        (a = topLetter k pol ∨ a = topLetter k (!pol)) := by cases pol <;> simp [or_comm]
    have hcons_bal (c : ℕ) (hc : (c : ℤ) = signedLetterWeight k pol a) :
        (∀ p' : List (SignedLetter k), p' <+: u → 0 ≤ (c : ℤ) + balanceOfPol k pol p') ↔
          ∀ p : List (SignedLetter k), p ≠ [] → p <+: a :: u → 0 ≤ balanceOfPol k pol p := by
      refine ⟨fun hall p hpne hp ↦ ?_, fun hall p' hp' ↦ ?_⟩
      · cases p with | nil => exact absurd rfl hpne | cons _ p' =>
          rcases List.cons_prefix_cons.mp hp with ⟨rfl, hp'⟩
          simpa [balanceOfPol_cons, ← hc] using hall p' hp'
      · simpa [balanceOfPol_cons, ← hc] using
          hall (a :: p') (by simp) (List.cons_prefix_cons.mpr ⟨rfl, hp'⟩)
    simp only [List.head?_cons, Option.some.injEq, htop_iff]
    by_cases ha_same : a = topLetter k pol
    · subst ha_same
      rw [docaReachesAccept_step_iff (step_read_eq (C := polDominanceDOCA k pol) (f := fStart)
        (q' := .run) (op := .inc) rfl (by simp [fStart]) rfl) (by simp [polDominanceDOCA]),
        CounterOp.apply_inc, polDominanceDOCA_reachesAccept_run_iff k pol u 1,
        hcons_bal 1 (by simp [signedLetterWeight_same])]; simp
    · by_cases ha_opp : a = topLetter k (!pol)
      · subst ha_opp
        have h0 : (0 : ℤ) = signedLetterWeight k pol (topLetter k (!pol)) := by
          rw [signedLetterWeight_of_ne k (by cases pol <;> decide)]; simp
        rw [docaReachesAccept_step_iff (step_read_eq (C := polDominanceDOCA k pol) (f := fStart)
          (q' := .run) (op := .stay) rfl (by simp [fStart, ha_same]) rfl)
          (by simp [polDominanceDOCA]), CounterOp.apply_stay,
          polDominanceDOCA_reachesAccept_run_iff k pol u 0, hcons_bal 0 h0]; simp
      · rw [docaReachesAccept_step_iff (step_read_eq (C := polDominanceDOCA k pol) (f := fStart)
          (q' := .dead) (op := .stay) rfl (by simp [fStart, ha_same, ha_opp]) rfl)
          (by simp [polDominanceDOCA])]
        simp [ha_same, ha_opp, not_polDominanceDOCA_reachesAccept_dead]

/-- Exact language recognized by `posDominanceDOCA k`: nonempty words starting with $k^+$ or $k^-$
whose nonempty prefixes all satisfy `0 ≤ posBalance k p`. -/
theorem mem_posDominanceDOCA_language_iff (k : ℕ) (w : List (SignedLetter k)) :
    w ∈ (posDominanceDOCA k).language ↔
      (w.head? = some (topPos k) ∨ w.head? = some (topNeg k)) ∧
        ∀ p : List (SignedLetter k), p ≠ [] → p <+: w → 0 ≤ posBalance k p :=
  mem_polDominanceDOCA_language_iff k false w

/-- Exact language recognized by `negDominanceDOCA k`: nonempty words starting with $k^+$ or $k^-$
whose nonempty prefixes all satisfy `0 ≤ negBalance k p`. -/
theorem mem_negDominanceDOCA_language_iff (k : ℕ) (w : List (SignedLetter k)) :
    w ∈ (negDominanceDOCA k).language ↔
      (w.head? = some (topPos k) ∨ w.head? = some (topNeg k)) ∧
        ∀ p : List (SignedLetter k), p ≠ [] → p <+: w → 0 ≤ negBalance k p :=
  mem_polDominanceDOCA_language_iff k true w

/-- The meet (intersection) of the languages of `posDominanceDOCA k` and `negDominanceDOCA k`
equals `signedHammersleyLanguage k`. -/
theorem posDominanceDOCA_inter_negDominanceDOCA_eq (k : ℕ) :
    (posDominanceDOCA k).language ⊓ (negDominanceDOCA k).language = signedHammersleyLanguage k := by
  ext w
  rw [Language.mem_inf, mem_posDominanceDOCA_language_iff, mem_negDominanceDOCA_language_iff,
    mem_signedHammersleyLanguage_iff_prefix_balances_nonneg k]
  exact ⟨fun ⟨⟨hhd, hp⟩, ⟨_, hn⟩⟩ ↦ ⟨hhd, fun p hpne hpre ↦ ⟨hp p hpne hpre, hn p hpne hpre⟩⟩,
    fun ⟨hhd, hpn⟩ ↦ ⟨⟨hhd, fun p hpne hpre ↦ (hpn p hpne hpre).1⟩,
      ⟨hhd, fun p hpne hpre ↦ (hpn p hpne hpre).2⟩⟩⟩

/-- The signed Hammersley language $L(H_k^{\mathrm{sign}})$ is the intersection of two
deterministic one-counter languages. -/
theorem exists_doca_inter_eq_signedHammersleyLanguage (k : ℕ) :
    ∃ L₁ L₂ : Language (SignedLetter k),
      L₁.IsDeterministicOneCounter ∧ L₂.IsDeterministicOneCounter ∧
        signedHammersleyLanguage k = L₁ ⊓ L₂ :=
  ⟨(posDominanceDOCA k).language, (negDominanceDOCA k).language,
    Language.IsDeterministicOneCounter.of_doca (posDominanceDOCA k),
    Language.IsDeterministicOneCounter.of_doca (negDominanceDOCA k),
    (posDominanceDOCA_inter_negDominanceDOCA_eq k).symm⟩

/-- The signed Hammersley language $L(H_k^{\mathrm{sign}})$ is the intersection of two
deterministic context-free languages. -/
theorem exists_dcfl_inter_eq_signedHammersleyLanguage (k : ℕ) :
    ∃ L₁ L₂ : Language (SignedLetter k),
      L₁.IsDeterministicContextFree ∧ L₂.IsDeterministicContextFree ∧
        signedHammersleyLanguage k = L₁ ⊓ L₂ := by
  rcases exists_doca_inter_eq_signedHammersleyLanguage k with ⟨L₁, L₂, h₁, h₂, hEq⟩
  exact ⟨L₁, L₂, h₁.isDeterministicContextFree, h₂.isDeterministicContextFree, hEq⟩

end Papers.arxiv_2405_14275
