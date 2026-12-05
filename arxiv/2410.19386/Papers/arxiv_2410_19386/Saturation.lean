module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Esparza, Peter Rossmanith, Stefan
   Schwoon, "A Uniform Framework for Problems on Context-Free Grammars", arXiv:2410.19386,
   https://arxiv.org/abs/2410.19386. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Papers.arxiv_2410_19386.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Saturation Procedure for `pre*(L)` (`arXiv:2410.19386`, Section 3)

Formalization of Section 3 (`s:prestar`, `main.tex:248-373`) of Javier Esparza, Peter Rossmanith,
and Stefan Schwoon, "A Uniform Framework for Problems on Context-Free Grammars"
(`arXiv:2410.19386`).

## Main definitions

* `Papers.arxiv_2410_19386.SatChain`: sequence of `i` single-transition saturation additions
  starting from an initial automaton `A`.
* `Papers.arxiv_2410_19386.exampleGrammar`, `Papers.arxiv_2410_19386.exampleNFA`: the
  running example grammar and 3-state automaton from Figure 1 (`f:example`, `main.tex:267-310`).

## Main results

* `Papers.arxiv_2410_19386.satChain_length_le`: termination bound for single-transition
  saturation on finite state sets (`main.tex:316-318`).
* `Papers.arxiv_2410_19386.exists_satChain_saturated`: every finite-state automaton terminates
  in a saturated automaton equal to `prestarNFA g A`.
* `Papers.arxiv_2410_19386.prestarNFA_accepts_subset` (Lemma 1, `l:pre1`, `main.tex:320-348`):
  `L(A_{pre*}) ⊆ pre*(L(A))`.
* `Papers.arxiv_2410_19386.prestar_subset_prestarNFA_accepts` (Lemma 2, `l:pre2`,
  `main.tex:350-372`): `pre*(L(A)) ⊆ L(A_{pre*})`.
* `Papers.arxiv_2410_19386.prestarNFA_accepts_eq`: `L(A_{pre*}) = pre*(L(A))`.
* `Papers.arxiv_2410_19386.isRegular_prestar`: Book–Otto regularity preservation for `pre*(L)`
  (`main.tex:251-254`).
* `Papers.arxiv_2410_19386.exampleNFA_prestarStep_iff`: exact transition characterization for
  Figure 1 (`f:example`).
-/

public section

namespace Papers.arxiv_2410_19386

open Set

section Correctness

variable {T Q : Type*}

/-- Every transition `(q, x, q')` in `prestarNFA g A` is witnessed by a derivation
`[x] ⇒* β` and a path `q --β--> q'` in the original automaton `A`, and similarly for paths. -/
theorem prestarStep_and_path_exists_derives (g : ContextFreeGrammar T)
    (A : NFA (Symbol T g.NT) Q) :
    (∀ q a q', PrestarStep g A q a q' →
      ∃ β, g.Derives [a] β ∧ nfaReaches A q β q') ∧
    (∀ q α q', PrestarPath g A q α q' →
      ∃ β, g.Derives α β ∧ nfaReaches A q β q') := by
  refine ⟨fun q a q' h => ?_, fun q α q' h => ?_⟩
  · exact @PrestarStep.rec T Q g A
      (fun q a q' _ => ∃ β, g.Derives [a] β ∧ nfaReaches A q β q')
      (fun q α q' _ => ∃ β, g.Derives α β ∧ nfaReaches A q β q')
      (fun hb => ⟨[_], ContextFreeGrammar.Derives.refl _, nfaReaches_singleton_iff.mpr hb⟩)
      (fun hr _ ih => by
        obtain ⟨β, hβ, hreach⟩ := ih
        exact ⟨β, (ContextFreeGrammar.Produces.single
          ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩).trans hβ, hreach⟩)
      (fun q => ⟨[], ContextFreeGrammar.Derives.refl _, nfaReaches_refl A q⟩)
      (fun _ _ ihs ihp => by
        obtain ⟨β₁, hd₁, hr₁⟩ := ihs
        obtain ⟨β₂, hd₂, hr₂⟩ := ihp
        exact ⟨β₁ ++ β₂, ContextFreeGrammar.Derives.append (u := [_]) hd₁ hd₂,
          nfaReaches_append_iff.mpr ⟨_, hr₁, hr₂⟩⟩)
      q a q' h
  · exact @PrestarPath.rec T Q g A
      (fun q a q' _ => ∃ β, g.Derives [a] β ∧ nfaReaches A q β q')
      (fun q α q' _ => ∃ β, g.Derives α β ∧ nfaReaches A q β q')
      (fun hb => ⟨[_], ContextFreeGrammar.Derives.refl _, nfaReaches_singleton_iff.mpr hb⟩)
      (fun hr _ ih => by
        obtain ⟨β, hβ, hreach⟩ := ih
        exact ⟨β, (ContextFreeGrammar.Produces.single
          ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩).trans hβ, hreach⟩)
      (fun q => ⟨[], ContextFreeGrammar.Derives.refl _, nfaReaches_refl A q⟩)
      (fun _ _ ihs ihp => by
        obtain ⟨β₁, hd₁, hr₁⟩ := ihs
        obtain ⟨β₂, hd₂, hr₂⟩ := ihp
        exact ⟨β₁ ++ β₂, ContextFreeGrammar.Derives.append (u := [_]) hd₁ hd₂,
          nfaReaches_append_iff.mpr ⟨_, hr₁, hr₂⟩⟩)
      q α q' h

/-- Every single transition `(q, x, q')` in `prestarNFA g A` derives some word `β` taking
`q` to `q'` in `A`. -/
theorem prestarStep_exists_derives {g : ContextFreeGrammar T} {A : NFA (Symbol T g.NT) Q}
    {q q' : Q} {a : Symbol T g.NT} (h : PrestarStep g A q a q') :
    ∃ β, g.Derives [a] β ∧ nfaReaches A q β q' :=
  (prestarStep_and_path_exists_derives g A).1 q a q' h

/-- Every path `q --α--> q'` in `prestarNFA g A` derives some word `β` taking `q` to `q'`
in `A`. -/
theorem prestarNFA_reaches_exists_derives {g : ContextFreeGrammar T}
    {A : NFA (Symbol T g.NT) Q} {q q' : Q} {α : List (Symbol T g.NT)}
    (h : nfaReaches (prestarNFA g A) q α q') :
    ∃ β, g.Derives α β ∧ nfaReaches A q β q' :=
  (prestarStep_and_path_exists_derives g A).2 q α q' (prestarPath_iff_nfaReaches.mpr h)

/-- Lemma 1 (`l:pre1`, `main.tex:320-348`): `L(A_{pre*}) ⊆ pre*(L(A))`. -/
theorem prestarNFA_accepts_subset (g : ContextFreeGrammar T) (A : NFA (Symbol T g.NT) Q) :
    (prestarNFA g A).accepts ≤ prestar g A.accepts := by
  intro α hα
  obtain ⟨q₀, hq₀, qf, hqf, hpath⟩ := mem_accepts_iff_nfaReaches.mp hα
  rw [prestarNFA_start] at hq₀
  rw [prestarNFA_accept] at hqf
  obtain ⟨β, hder, hreach⟩ := prestarNFA_reaches_exists_derives hpath
  exact mem_prestar_iff.mpr ⟨β, mem_accepts_iff_nfaReaches.mpr ⟨q₀, hq₀, qf, hqf, hreach⟩, hder⟩

/-- Lemma 2 (`l:pre2`, `main.tex:350-372`): `pre*(L(A)) ⊆ L(A_{pre*})`. -/
theorem prestar_subset_prestarNFA_accepts (g : ContextFreeGrammar T)
    (A : NFA (Symbol T g.NT) Q) :
    prestar g A.accepts ≤ (prestarNFA g A).accepts := by
  intro α hα
  obtain ⟨β, hβ, hder⟩ := mem_prestar_iff.mp hα
  clear hα
  induction hder using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact nfa_accepts_mono (by rw [prestarNFA_start]) (by rw [prestarNFA_accept])
      (fun _ _ _ h => step_subset_prestarNFA g A h) hβ
  | head hp _ ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨α₁, α₃, rfl, rfl⟩ := hrw.exists_parts
    obtain ⟨q₀, hq₀, qf, hqf, hpath⟩ := mem_accepts_iff_nfaReaches.mp ih
    rw [List.append_assoc, nfaReaches_append_iff] at hpath
    obtain ⟨q, hq, hrest⟩ := hpath
    rw [nfaReaches_append_iff] at hrest
    obtain ⟨q', hq', htail⟩ := hrest
    have hsat : q' ∈ (prestarNFA g A).step q (.nonterminal r.input) := by
      rw [prestarNFA_step]
      exact PrestarStep.saturate hr (prestarPath_iff_nfaReaches.mpr hq')
    refine mem_accepts_iff_nfaReaches.mpr ⟨q₀, hq₀, qf, hqf, ?_⟩
    rw [List.append_assoc, nfaReaches_append_iff]
    refine ⟨q, hq, nfaReaches_append_iff.mpr ⟨q', ?_, htail⟩⟩
    exact nfaReaches_singleton_iff.mpr hsat

/-- Main correctness theorem of Section 3 (`s:prestar`, `main.tex:256-372`):
`L(A_{pre*}) = pre*(L(A))`. -/
theorem prestarNFA_accepts_eq (g : ContextFreeGrammar T) (A : NFA (Symbol T g.NT) Q) :
    (prestarNFA g A).accepts = prestar g A.accepts :=
  le_antisymm (prestarNFA_accepts_subset g A) (prestar_subset_prestarNFA_accepts g A)

/-- Book–Otto regularity theorem (`main.tex:251-254`): for any context-free grammar `g` and
regular language `L` over `V ∪ T`, the predecessor language `pre*(L)` is regular. -/
theorem isRegular_prestar (g : ContextFreeGrammar T) {L : Language (Symbol T g.NT)}
    (hL : L.IsRegular) : (prestar g L).IsRegular := by
  obtain ⟨Q, hQ, M, rfl⟩ := hL
  refine ⟨Set Q, inferInstance, (prestarNFA g M.toNFA).toDFA, ?_⟩
  rw [NFA.toDFA_correct, prestarNFA_accepts_eq, DFA.toNFA_correct]

end Correctness

section Termination

variable {T Q : Type*}

/-- A finite sequence of `i` single-transition saturation additions starting from `A.step`,
mirroring the indexed transition relations in Section 3 (`main.tex:316-348`). -/
inductive SatChain (g : ContextFreeGrammar T) (A : NFA (Symbol T g.NT) Q) :
    ℕ → (Q → Symbol T g.NT → Set Q) → Prop
  | zero : SatChain g A 0 A.step
  | step {n : ℕ} {δ₁ δ₂ : Q → Symbol T g.NT → Set Q} :
      SatChain g A n δ₁ → SingleSatAddition g A δ₁ δ₂ → SatChain g A (n + 1) δ₂

/-- Every relation reachable by a saturation chain lies between `A.step` and `prestarNFA`. -/
theorem satChain_bounds {g : ContextFreeGrammar T} {A : NFA (Symbol T g.NT) Q}
    {n : ℕ} {δ : Q → Symbol T g.NT → Set Q} (hc : SatChain g A n δ) :
    (∀ q a q', q' ∈ A.step q a → q' ∈ δ q a) ∧
    (∀ q a q', q' ∈ δ q a → PrestarStep g A q a q') := by
  induction hc with
  | zero =>
    exact ⟨fun _ _ _ h => h, fun _ _ _ h => PrestarStep.base h⟩
  | step _ hadd ih =>
    obtain ⟨r, hr, q₀, q₁, hreach, _, hiff⟩ := singleSatAddition_iff.mp hadd
    refine ⟨fun s x t ht => (hiff s x t).mpr (Or.inl (ih.1 s x t ht)), fun s x t ht => ?_⟩
    rcases (hiff s x t).mp ht with hprev | ⟨rfl, rfl, rfl⟩
    · exact ih.2 s x t hprev
    · have hreach' : nfaReaches (prestarNFA g A) s r.output t :=
        nfaReaches_mono (fun a b c hc' => by
          rw [mkNFAWithStep_step] at hc'
          rw [prestarNFA_step]
          exact ih.2 a b c hc') hreach
      exact PrestarStep.saturate hr (prestarPath_iff_nfaReaches.mpr hreach')

/-- Step-by-step invariant for Lemma 1 (`main.tex:325-348`): after any `i` single-transition
additions, `L(A_i) ⊆ pre*(L(A))`. -/
theorem satChain_accepts_subset {g : ContextFreeGrammar T} {A : NFA (Symbol T g.NT) Q}
    {n : ℕ} {δ : Q → Symbol T g.NT → Set Q} (hc : SatChain g A n δ) :
    (mkNFAWithStep A δ).accepts ≤ prestar g A.accepts := by
  have hsub : (mkNFAWithStep A δ).accepts ≤ (prestarNFA g A).accepts :=
    nfa_accepts_mono
      (by rw [mkNFAWithStep_start, prestarNFA_start])
      (by rw [mkNFAWithStep_accept, prestarNFA_accept])
      (fun q a q' h => by
        rw [mkNFAWithStep_step] at h
        rw [prestarNFA_step]
        exact (satChain_bounds hc).2 q a q' h)
  exact hsub.trans (prestarNFA_accepts_subset g A)

/-- Finite set of nonterminal transitions added beyond `A.step` in `δ`. -/
private noncomputable def addedTrans (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (A : NFA (Symbol T g.NT) Q) [Fintype Q] (δ : Q → Symbol T g.NT → Set Q) :
    Finset (Q × g.NT × Q) := by
  classical
  exact (Finset.univ ×ˢ ((g.rules.image ContextFreeRule.input) ×ˢ Finset.univ)).filter
    fun t => t.2.2 ∈ δ t.1 (.nonterminal t.2.1) ∧ t.2.2 ∉ A.step t.1 (.nonterminal t.2.1)

private theorem card_addedTrans_zero (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (A : NFA (Symbol T g.NT) Q) [Fintype Q] : (addedTrans g A A.step).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro t ht
  simp only [addedTrans, Finset.mem_filter] at ht
  exact ht.2.2 ht.2.1

private theorem card_addedTrans_step {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {A : NFA (Symbol T g.NT) Q} [Fintype Q] {δ₁ δ₂ : Q → Symbol T g.NT → Set Q}
    (hbase : ∀ q a q', q' ∈ A.step q a → q' ∈ δ₁ q a)
    (hadd : SingleSatAddition g A δ₁ δ₂) :
    (addedTrans g A δ₂).card = (addedTrans g A δ₁).card + 1 := by
  classical
  obtain ⟨r, hr, q₀, q₁, _, hnotmem, hiff⟩ := singleSatAddition_iff.mp hadd
  have hnotA : q₁ ∉ A.step q₀ (.nonterminal r.input) :=
    fun h => hnotmem (hbase q₀ (.nonterminal r.input) q₁ h)
  have heq : addedTrans g A δ₂ = insert (q₀, r.input, q₁) (addedTrans g A δ₁) := by
    ext ⟨s, B, t⟩
    simp only [addedTrans, Finset.mem_insert, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, Finset.mem_image, true_and, and_true, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨r', hr', rfl⟩, ht₂, htA⟩
      rcases (hiff s (.nonterminal r'.input) t).mp ht₂ with ht₁ | ⟨rfl, hB, rfl⟩
      · exact Or.inr ⟨⟨r', hr', rfl⟩, ht₁, htA⟩
      · exact Or.inl ⟨rfl, Symbol.nonterminal.inj hB, rfl⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨hB, ht₁, htA⟩)
      · exact ⟨⟨r, hr, rfl⟩, (hiff s (.nonterminal r.input) t).mpr (Or.inr ⟨rfl, rfl, rfl⟩), hnotA⟩
      · exact ⟨hB, (hiff s (.nonterminal B) t).mpr (Or.inl ht₁), htA⟩
  have hnotin : (q₀, r.input, q₁) ∉ addedTrans g A δ₁ := by
    simp only [addedTrans, Finset.mem_filter]
    intro h
    exact hnotmem h.2.1
  rw [heq, Finset.card_insert_of_notMem hnotin]

/-- Termination bound for Section 3 (`main.tex:316-318`): every chain of single-transition
saturation additions on a finite state set `Q` has length at most
`|Q| · |{r.input | r ∈ P}| · |Q|`. -/
theorem satChain_length_le [Fintype Q] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {A : NFA (Symbol T g.NT) Q} {n : ℕ} {δ : Q → Symbol T g.NT → Set Q}
    (hc : SatChain g A n δ) :
    n ≤ Fintype.card Q * (g.rules.image ContextFreeRule.input).card * Fintype.card Q := by
  have hcard : (addedTrans g A δ).card = n := by
    induction hc with
    | zero => exact card_addedTrans_zero g A
    | step hprev hadd ih =>
      rw [card_addedTrans_step (satChain_bounds hprev).1 hadd, ih]
  rw [← hcard]
  have hsub : addedTrans g A δ ⊆
      Finset.univ ×ˢ ((g.rules.image ContextFreeRule.input) ×ˢ Finset.univ) := by
    classical
    exact Finset.filter_subset _ _
  calc (addedTrans g A δ).card
      ≤ (Finset.univ ×ˢ ((g.rules.image ContextFreeRule.input) ×ˢ (Finset.univ : Finset Q))).card :=
        Finset.card_le_card hsub
    _ = Fintype.card Q * ((g.rules.image ContextFreeRule.input).card * Fintype.card Q) := by
        simp [Finset.card_product]
    _ = Fintype.card Q * (g.rules.image ContextFreeRule.input).card * Fintype.card Q := by
        rw [Nat.mul_assoc]

/-- Termination and convergence of Section 3 (`main.tex:316-318`, `440-442`): for any finite
state set `Q`, single-transition saturation terminates in at most
`|Q| · |{r.input | r ∈ P}| · |Q|` additions at a saturated transition relation equal to
`prestarNFA g A`. -/
theorem exists_satChain_saturated [Fintype Q] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (A : NFA (Symbol T g.NT) Q) :
    ∃ n ≤ Fintype.card Q * (g.rules.image ContextFreeRule.input).card * Fintype.card Q,
      ∃ δ : Q → Symbol T g.NT → Set Q,
        SatChain g A n δ ∧ IsSaturated g A δ ∧
        ∀ q a q', q' ∈ δ q a ↔ PrestarStep g A q a q' := by
  classical
  let B := Fintype.card Q * (g.rules.image ContextFreeRule.input).card * Fintype.card Q
  have haux : ∀ k, ∀ n δ, SatChain g A n δ → B - n ≤ k →
      ∃ m ≤ B, ∃ δ', SatChain g A m δ' ∧ IsSaturated g A δ' := by
    intro k
    induction k with
    | zero =>
      intro n δ hc hle
      have hnb : n ≤ B := satChain_length_le g hc
      refine ⟨n, hnb, δ, hc, isSaturated_iff.mpr ?_⟩
      intro r hr q q' hreach
      by_contra hnot
      let δ' : Q → Symbol T g.NT → Set Q := fun s x =>
        { t | t ∈ δ s x ∨ (s = q ∧ x = .nonterminal r.input ∧ t = q') }
      have hadd : SingleSatAddition g A δ δ' :=
        singleSatAddition_iff.mpr ⟨r, hr, q, q', hreach, hnot, fun _ _ _ => Iff.rfl⟩
      have hnext := satChain_length_le g (SatChain.step hc hadd)
      omega
    | succ k ih =>
      intro n δ hc hle
      by_cases hsat : IsSaturated g A δ
      · exact ⟨n, satChain_length_le g hc, δ, hc, hsat⟩
      · rw [isSaturated_iff] at hsat
        push Not at hsat
        obtain ⟨r, hr, q, q', hreach, hnot⟩ := hsat
        let δ' : Q → Symbol T g.NT → Set Q := fun s x =>
          { t | t ∈ δ s x ∨ (s = q ∧ x = .nonterminal r.input ∧ t = q') }
        have hadd : SingleSatAddition g A δ δ' :=
          singleSatAddition_iff.mpr ⟨r, hr, q, q', hreach, hnot, fun _ _ _ => Iff.rfl⟩
        have hc' := SatChain.step hc hadd
        have hnb' : n + 1 ≤ B := satChain_length_le g hc'
        exact ih (n + 1) δ' hc' (by omega)
  obtain ⟨m, hm, δ, hc, hsat⟩ := haux B 0 A.step SatChain.zero (by omega)
  refine ⟨m, hm, δ, hc, hsat, fun q a q' => ?_⟩
  have hb := satChain_bounds hc
  exact ⟨hb.2 q a q', (prestarStep_minimal hb.1 hsat).1 q a q'⟩

end Termination

section FigureOneExample

/-- Rule set of the running example grammar from Figure 1 (`f:example`, `main.tex:267-310`). -/
@[expose] def exampleGrammarRules : Finset (ContextFreeRule Bool Bool) :=
  { ⟨false, [.terminal false]⟩,
    ⟨false, [.nonterminal true, .nonterminal true]⟩,
    ⟨true, [.nonterminal false, .nonterminal true]⟩,
    ⟨true, [.terminal true]⟩ }

/-- Running example grammar from Figure 1 (`f:example`, `main.tex:267-310`):
terminals `a = false`, `b = true`, variables `A = false`, `B = true`,
productions `A → a | BB` and `B → AB | b`, start symbol `A`. -/
abbrev exampleGrammar : ContextFreeGrammar Bool where
  NT := Bool
  initial := false
  rules := exampleGrammarRules

/-- Initial 3-state automaton from the left half of Figure 1 (`f:example`, `main.tex:283-292`):
states `{0, 1, 2}`, initial `0`, accepting `{2}`, transitions `(0, a, 1)`, `(1, b, 2)`,
`(2, a, 1)`. -/
@[expose] def exampleNFA : NFA (Symbol Bool Bool) (Fin 3) where
  step q s := match q, s with
    | 0, .terminal false => {1}
    | 1, .terminal true => {2}
    | 2, .terminal false => {1}
    | _, _ => ∅
  start := {0}
  accept := {2}

/-- Transition predicate depicted in the right half of Figure 1 (`f:example`,
`main.tex:300-306`). -/
@[expose] def exampleSaturatedStep (q : Fin 3) (s : Symbol Bool Bool) (q' : Fin 3) : Prop :=
  match s with
  | .terminal false => (q = 0 ∧ q' = 1) ∨ (q = 2 ∧ q' = 1)
  | .terminal true => q = 1 ∧ q' = 2
  | .nonterminal false =>
      (q = 0 ∧ q' = 1) ∨ (q = 2 ∧ q' = 1) ∨
      (q = 0 ∧ q' = 2) ∨ (q = 1 ∧ q' = 2) ∨ (q = 2 ∧ q' = 2)
  | .nonterminal true => (q = 0 ∧ q' = 2) ∨ (q = 1 ∧ q' = 2) ∨ (q = 2 ∧ q' = 2)

/-- Exact verification of Figure 1 (`f:example`, `main.tex:267-310`): the saturated automaton
`prestarNFA exampleGrammar exampleNFA` has precisely the transitions depicted in the right
half of Figure 1. -/
theorem exampleNFA_prestarStep_iff (q : Fin 3) (s : Symbol Bool Bool) (q' : Fin 3) :
    PrestarStep exampleGrammar exampleNFA q s q' ↔ exampleSaturatedStep q s q' := by
  have h0a1 : PrestarStep exampleGrammar exampleNFA 0 (.terminal false) 1 :=
    PrestarStep.base (by simp [exampleNFA])
  have h1b2 : PrestarStep exampleGrammar exampleNFA 1 (.terminal true) 2 :=
    PrestarStep.base (by simp [exampleNFA])
  have h2a1 : PrestarStep exampleGrammar exampleNFA 2 (.terminal false) 1 :=
    PrestarStep.base (by simp [exampleNFA])
  have hrAa : (⟨false, [.terminal false]⟩ : ContextFreeRule Bool Bool) ∈ exampleGrammar.rules := by
    simp [exampleGrammarRules]
  have hrABB : (⟨false, [.nonterminal true, .nonterminal true]⟩ :
      ContextFreeRule Bool Bool) ∈ exampleGrammar.rules := by
    simp [exampleGrammarRules]
  have hrBAB : (⟨true, [.nonterminal false, .nonterminal true]⟩ :
      ContextFreeRule Bool Bool) ∈ exampleGrammar.rules := by
    simp [exampleGrammarRules]
  have hrBb : (⟨true, [.terminal true]⟩ : ContextFreeRule Bool Bool) ∈ exampleGrammar.rules := by
    simp [exampleGrammarRules]
  have h0A1 : PrestarStep exampleGrammar exampleNFA 0 (.nonterminal false) 1 :=
    PrestarStep.saturate hrAa (PrestarPath.cons h0a1 (PrestarPath.nil 1))
  have h1B2 : PrestarStep exampleGrammar exampleNFA 1 (.nonterminal true) 2 :=
    PrestarStep.saturate hrBb (PrestarPath.cons h1b2 (PrestarPath.nil 2))
  have h2A1 : PrestarStep exampleGrammar exampleNFA 2 (.nonterminal false) 1 :=
    PrestarStep.saturate hrAa (PrestarPath.cons h2a1 (PrestarPath.nil 1))
  have h0B2 : PrestarStep exampleGrammar exampleNFA 0 (.nonterminal true) 2 :=
    PrestarStep.saturate hrBAB (PrestarPath.cons h0A1 (PrestarPath.cons h1B2 (PrestarPath.nil 2)))
  have h2B2 : PrestarStep exampleGrammar exampleNFA 2 (.nonterminal true) 2 :=
    PrestarStep.saturate hrBAB (PrestarPath.cons h2A1 (PrestarPath.cons h1B2 (PrestarPath.nil 2)))
  have h0A2 : PrestarStep exampleGrammar exampleNFA 0 (.nonterminal false) 2 :=
    PrestarStep.saturate hrABB (PrestarPath.cons h0B2 (PrestarPath.cons h2B2 (PrestarPath.nil 2)))
  have h1A2 : PrestarStep exampleGrammar exampleNFA 1 (.nonterminal false) 2 :=
    PrestarStep.saturate hrABB (PrestarPath.cons h1B2 (PrestarPath.cons h2B2 (PrestarPath.nil 2)))
  have h2A2 : PrestarStep exampleGrammar exampleNFA 2 (.nonterminal false) 2 :=
    PrestarStep.saturate hrABB (PrestarPath.cons h2B2 (PrestarPath.cons h2B2 (PrestarPath.nil 2)))
  constructor
  · intro h
    refine (prestarStep_minimal (g := exampleGrammar) (A := exampleNFA)
      (δ := fun x y => { z | exampleSaturatedStep x y z }) ?_ ?_).1 q s q' h
    · intro x y z hz
      fin_cases x
      · cases y with
        | terminal b =>
          cases b
          · simp only [exampleNFA] at hz
            subst hz; simp [exampleSaturatedStep]
          · simp [exampleNFA] at hz
        | nonterminal b => cases b <;> simp [exampleNFA] at hz
      · cases y with
        | terminal b =>
          cases b
          · simp [exampleNFA] at hz
          · simp only [exampleNFA] at hz
            subst hz; simp [exampleSaturatedStep]
        | nonterminal b => cases b <;> simp [exampleNFA] at hz
      · cases y with
        | terminal b =>
          cases b
          · simp only [exampleNFA] at hz
            subst hz; simp [exampleSaturatedStep]
          · simp [exampleNFA] at hz
        | nonterminal b => cases b <;> simp [exampleNFA] at hz
    · rw [isSaturated_iff]
      intro r hr x z hreach
      simp only [exampleGrammarRules, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [nfaReaches_singleton_iff] at hreach
        simp only [mkNFAWithStep_step, Set.mem_ofPred_eq, exampleSaturatedStep] at hreach ⊢
        rcases hreach with h | h <;> simp [h]
      · rw [nfaReaches_pair_iff] at hreach
        obtain ⟨y, hy₁, hy₂⟩ := hreach
        simp only [mkNFAWithStep_step, Set.mem_ofPred_eq, exampleSaturatedStep] at hy₁ hy₂ ⊢
        rcases hy₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hy₂ with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp at h1 ⊢
      · rw [nfaReaches_pair_iff] at hreach
        obtain ⟨y, hy₁, hy₂⟩ := hreach
        simp only [mkNFAWithStep_step, Set.mem_ofPred_eq, exampleSaturatedStep] at hy₁ hy₂ ⊢
        rcases hy₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hy₂ with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp at h1 ⊢
      · rw [nfaReaches_singleton_iff] at hreach
        simp only [mkNFAWithStep_step, Set.mem_ofPred_eq, exampleSaturatedStep] at hreach ⊢
        simp [hreach]
  · intro h
    cases s with
    | terminal b =>
      cases b
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h0a1
        · exact h2a1
      · rcases h with ⟨rfl, rfl⟩
        exact h1b2
    | nonterminal b =>
      cases b
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h0A1
        · exact h2A1
        · exact h0A2
        · exact h1A2
        · exact h2A2
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h0B2
        · exact h1B2
        · exact h2B2

/-- Non-vacuity witness on Figure 1: `[A] ∈ pre*(L(exampleNFA))` and `[B] ∈ pre*(L(exampleNFA))`,
while `[] ∉ pre*(L(exampleNFA))`. -/
theorem exampleNFA_nonvacuity :
    [.nonterminal false] ∈ prestar exampleGrammar exampleNFA.accepts ∧
    [.nonterminal true] ∈ prestar exampleGrammar exampleNFA.accepts ∧
    [] ∉ prestar exampleGrammar exampleNFA.accepts := by
  rw [← prestarNFA_accepts_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_accepts_iff_nfaReaches]
    refine ⟨0, ?_, 2, ?_, nfaReaches_singleton_iff.mpr ?_⟩
    · rw [prestarNFA_start]; simp [exampleNFA]
    · rw [prestarNFA_accept]; simp [exampleNFA]
    · rw [prestarNFA_step]
      exact (exampleNFA_prestarStep_iff 0 (.nonterminal false) 2).mpr
        (by simp [exampleSaturatedStep])
  · rw [mem_accepts_iff_nfaReaches]
    refine ⟨0, ?_, 2, ?_, nfaReaches_singleton_iff.mpr ?_⟩
    · rw [prestarNFA_start]; simp [exampleNFA]
    · rw [prestarNFA_accept]; simp [exampleNFA]
    · rw [prestarNFA_step]
      exact (exampleNFA_prestarStep_iff 0 (.nonterminal true) 2).mpr
        (by simp [exampleSaturatedStep])
  · rw [mem_accepts_iff_nfaReaches]
    rintro ⟨q₀, hq₀, qf, hqf, hpath⟩
    rw [prestarNFA_start] at hq₀
    rw [prestarNFA_accept] at hqf
    simp only [exampleNFA, Set.mem_singleton_iff] at hq₀ hqf
    rw [nfaReaches_nil_iff] at hpath
    subst hq₀; subst hqf
    exact absurd hpath (by decide)

end FigureOneExample

end Papers.arxiv_2410_19386
