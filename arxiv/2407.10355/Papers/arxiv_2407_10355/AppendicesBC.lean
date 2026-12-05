module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Guyot, "On state complexity for
   subword-closed languages", arXiv:2407.10355, https://arxiv.org/abs/2407.10355. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.EpsilonNA.Basic
public import Cslib.Computability.Automata.NA.Basic
public import Papers.arxiv_2407_10355.Defs
public import Papers.arxiv_2407_10355.RootDownwardMax
public import Papers.arxiv_2407_10355.Substitution
public import Papers.arxiv_2407_10355.SRE
public import Papers.arxiv_2407_10355.SubstitutionBounds
public import Papers.arxiv_2407_10355.SubstitutionComm
import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.List.Count
import Mathlib.Data.List.ReduceOption
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Appendices B and C: Substitution Automaton, Upward-Closed Powers, and Witnesses

Formalization of Appendix B (`main.tex:1263-1291`) and Appendix C (`main.tex:1293-1308`) of
Jérôme Guyot, *On state complexity for subword-closed languages* (`arXiv:2407.10355`), together
with concrete non-degenerate joint-hypothesis witnesses for the main conditional theorems.

## Main definitions

- `substENFA`: the classical `ε`-NFA recognizing `L^{a ← K}` from NFAs for `L` and `K`
  (`main.tex:1274-1280`)
- `atLeastCountLang`: the upward-closed witness family `L_n = { w | n - 1 ≤ w.count a }`
  (`main.tex:1304`)

## Main results

- `language_substENFA`: exact language recognition `L(substENFA A_L A_K a) = L(A_L)^{a ← L(A_K)}`
  (`main.tex:1282-1290`)
- `isRegular_singleSubst`, `isRegular_subst`: Proposition `substitution_automaton`
  (`main.tex:1265-1269`), regularity preservation under singular and general substitutions
- `quotientComplexity_mul_le_of_isUpwardClosed`: `κ(L₁ * L₂) ≤ κ(L₁) + κ(L₂) - 1` for upward-closed
  languages
- `quotientComplexity_pow_le_of_isUpwardClosed`: `κ(L^k) ≤ k * (κ(L) - 1) + 1` for upward-closed `L`
  and `k ≥ 1` (`main.tex:1295-1302`)
- `exists_upwardClosed_pow_tight`: Proposition `borne_L_k` (`main.tex:1295-1308`), tightness of the
  `k(n - 1) + 1` bound for all `n ≥ 1`, `k ≥ 1`, and nonempty alphabets
- `witness_upwardClosed_pow`, `witness_singleSubst_disjoint`,
  `witness_singleSubst_atomProduct_and_comm`, `witness_rootDownwardMax`: non-degenerate witnesses
  for the paper's main conditional results
-/

public section

namespace Papers.arxiv_2407_10355

open scoped List

variable {α β : Type*}

/-! ### Appendix B: Classical `ε`-NFA for singular substitution (`main.tex:1265-1291`) -/

/-- The classical `ε`-NFA recognizing `L(A_L)^{a ← L(A_K)}` (`main.tex:1274-1280`):
for every `a`-transition `q → q'` in `A_L`, splice a fresh copy `(q, q', ·)` of `A_K` via
`ε`-transitions from `q` to `A_K.start` and from `A_K.accept` to `q'`, removing original
`a`-transitions. -/
def substENFA {Q₁ Q₂ : Type*}
    (A_L : Cslib.Automata.NA.FinAcc Q₁ α) (A_K : Cslib.Automata.NA.FinAcc Q₂ α) (a : α) :
    Cslib.Automata.εNA.FinAcc (Q₁ ⊕ (Q₁ × Q₁ × Q₂)) α where
  Tr
    | .inl q, some c, .inl q' => c ≠ a ∧ A_L.Tr q c q'
    | .inl q, none, .inr (q₁, q₂, s) => q₁ = q ∧ A_L.Tr q a q₂ ∧ s ∈ A_K.start
    | .inr (q₁, q₂, p), some c, .inr (q₁', q₂', p') => q₁' = q₁ ∧ q₂' = q₂ ∧ A_K.Tr p c p'
    | .inr (_, q₂, t), none, .inl q' => q' = q₂ ∧ t ∈ A_K.accept
    | _, _, _ => False
  start := Sum.inl '' A_L.start
  accept := Sum.inl '' A_L.accept

/-- `reduceOption` is left inverse to `List.map some`. -/
private theorem reduceOption_map_some (ys : List α) : (ys.map some).reduceOption = ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [ih]

/-- Lifting a multistep run in `A_K` into the copy `(q₁, q₂, ·)` inside `substENFA A_L A_K a`. -/
private theorem substENFA_mtr_inr {Q₁ Q₂ : Type*}
    (A_L : Cslib.Automata.NA.FinAcc Q₁ α) (A_K : Cslib.Automata.NA.FinAcc Q₂ α) (a : α)
    (q₁ q₂ : Q₁) {p t : Q₂} {ys : List α} (h : A_K.MTr p ys t) :
    (substENFA A_L A_K a).MTr (.inr (q₁, q₂, p)) (ys.map some) (.inr (q₁, q₂, t)) := by
  induction h with
  | refl => exact .refl
  | stepL htr _ ih =>
    exact .stepL
      (show (substENFA A_L A_K a).Tr (.inr (q₁, q₂, _)) (some _) (.inr (q₁, q₂, _)) from
        ⟨rfl, rfl, htr⟩) ih

/-- Forward simulation: any word in `substWord` of an `A_L`-run from `q` to `q'` is realized by a
run in `substENFA A_L A_K a` from `.inl q` to `.inl q'`. -/
private theorem substENFA_mtr_of_substWord [DecidableEq α] {Q₁ Q₂ : Type*}
    (A_L : Cslib.Automata.NA.FinAcc Q₁ α) (A_K : Cslib.Automata.NA.FinAcc Q₂ α) (a : α) :
    ∀ (w : List α) {q q' : Q₁}, A_L.MTr q w q' →
      ∀ {z : List α},
        z ∈ substWord (fun c ↦ if c = a then Cslib.Automata.Acceptor.language A_K else {[c]}) w →
        ∃ μs : List (Option α), μs.reduceOption = z ∧
          (substENFA A_L A_K a).MTr (.inl q) μs (.inl q') := by
  intro w
  induction w with
  | nil =>
    intro q q' hmtr z hz
    have hqq' : q = q' := hmtr.nil_eq
    subst hqq'
    rw [substWord_nil, Language.mem_one] at hz
    subst hz
    exact ⟨[], rfl, .refl⟩
  | cons c ws ih =>
    intro q q' hmtr z hz
    rcases Cslib.LTS.MTr.cons_iff.mp hmtr with ⟨q₁, htr, hmtr'⟩
    rw [substWord_cons, Language.mem_mul] at hz
    rcases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    rcases ih hmtr' hz₂ with ⟨μs₂, hred₂, hrun₂⟩
    by_cases hca : c = a
    · subst hca
      simp only [↓reduceIte] at hz₁
      rcases hz₁ with ⟨s, hs, t, ht, hKrun⟩
      have h1 : (substENFA A_L A_K c).Tr (.inl q) none (.inr (q, q₁, s)) := ⟨rfl, htr, hs⟩
      have h2 : (substENFA A_L A_K c).MTr (.inr (q, q₁, s)) (z₁.map some) (.inr (q, q₁, t)) :=
        substENFA_mtr_inr A_L A_K c q q₁ hKrun
      have h3 : (substENFA A_L A_K c).Tr (.inr (q, q₁, t)) none (.inl q₁) := ⟨rfl, ht⟩
      have hseg : (substENFA A_L A_K c).MTr (.inl q) (none :: (z₁.map some ++ [none])) (.inl q₁) :=
        .stepL h1 (Cslib.LTS.MTr.stepR _ h2 h3)
      refine ⟨(none :: (z₁.map some ++ [none])) ++ μs₂, ?_,
        Cslib.LTS.MTr.comp _ hseg hrun₂⟩
      simp [List.reduceOption_append, reduceOption_map_some, hred₂]
    · simp only [hca, ↓reduceIte] at hz₁
      have hz₁' : z₁ = [c] := hz₁
      subst hz₁'
      have h1 : (substENFA A_L A_K a).Tr (.inl q) (some c) (.inl q₁) := ⟨hca, htr⟩
      exact ⟨some c :: μs₂, by simp [hred₂], .stepL h1 hrun₂⟩

/-- Exiting a spliced copy `(q₁, q₂, p)` in `substENFA A_L A_K a` to an `A_L`-state must read a
word `ys` along `A_K` to some accepting state `t ∈ A_K.accept`, followed by `none` into `.inl q₂`.
-/
private theorem substENFA_mtr_inr_to_inl {Q₁ Q₂ : Type*}
    (A_L : Cslib.Automata.NA.FinAcc Q₁ α) (A_K : Cslib.Automata.NA.FinAcc Q₂ α) (a : α) :
    ∀ (μs : List (Option α)) (q₁ q₂ q' : Q₁) (p : Q₂),
      (substENFA A_L A_K a).MTr (.inr (q₁, q₂, p)) μs (.inl q') →
      ∃ (ys : List α) (t : Q₂) (rest : List (Option α)),
        μs = ys.map some ++ none :: rest ∧ A_K.MTr p ys t ∧ t ∈ A_K.accept ∧
          (substENFA A_L A_K a).MTr (.inl q₂) rest (.inl q') := by
  intro μs
  induction μs with
  | nil =>
    intro q₁ q₂ q' p h
    exact nomatch h.nil_eq
  | cons μ tail ih =>
    intro q₁ q₂ q' p h
    rcases Cslib.LTS.MTr.cons_iff.mp h with ⟨s, htr, htail⟩
    cases μ with
    | none =>
      cases s with
      | inl q'' =>
        rcases htr with ⟨rfl, ht⟩
        exact ⟨[], p, tail, rfl, .refl, ht, htail⟩
      | inr _ => exact False.elim htr
    | some c =>
      cases s with
      | inl _ => exact False.elim htr
      | inr triple =>
        rcases triple with ⟨q₁', q₂', p'⟩
        rcases htr with ⟨rfl, rfl, hKtr⟩
        rcases ih q₁' q₂' q' p' htail with ⟨ys, t, rest, rfl, hKrun, ht, hrest⟩
        exact ⟨c :: ys, t, rest, rfl, .stepL hKtr hKrun, ht, hrest⟩

/-- Backward simulation: any run in `substENFA A_L A_K a` between `A_L`-states factors as a run in
`A_L` whose substituted word contains `μs.reduceOption`. -/
private theorem substENFA_substWord_of_mtr [DecidableEq α] {Q₁ Q₂ : Type*}
    (A_L : Cslib.Automata.NA.FinAcc Q₁ α) (A_K : Cslib.Automata.NA.FinAcc Q₂ α) (a : α) :
    ∀ (n : ℕ) (μs : List (Option α)), μs.length ≤ n →
      ∀ (q q' : Q₁), (substENFA A_L A_K a).MTr (.inl q) μs (.inl q') →
      ∃ w : List α, A_L.MTr q w q' ∧
        μs.reduceOption ∈
          substWord (fun c ↦ if c = a then Cslib.Automata.Acceptor.language A_K else {[c]}) w := by
  intro n
  induction n with
  | zero =>
    intro μs hlen q q' hmtr
    have hnil : μs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    have hqq' : q = q' := Sum.inl.inj hmtr.nil_eq
    subst hqq'
    exact ⟨[], .refl, by rw [substWord_nil, Language.mem_one]; rfl⟩
  | succ m ih =>
    intro μs hlen q q' hmtr
    cases μs with
    | nil =>
      have hqq' : q = q' := Sum.inl.inj hmtr.nil_eq
      subst hqq'
      exact ⟨[], .refl, by rw [substWord_nil, Language.mem_one]; rfl⟩
    | cons μ tail =>
      rcases Cslib.LTS.MTr.cons_iff.mp hmtr with ⟨s, htr, htail⟩
      cases μ with
      | some c =>
        cases s with
        | inl q₁ =>
          rcases htr with ⟨hca, hLtr⟩
          have htlen : tail.length ≤ m := by simp at hlen; omega
          rcases ih tail htlen q₁ q' htail with ⟨w, hLrun, hw⟩
          refine ⟨c :: w, .stepL hLtr hLrun, ?_⟩
          rw [substWord_cons, Language.mem_mul]
          exact ⟨[c], by simp [hca], tail.reduceOption, hw, rfl⟩
        | inr _ => exact False.elim htr
      | none =>
        cases s with
        | inl _ => exact False.elim htr
        | inr triple =>
          rcases triple with ⟨q₁, q₂, p₀⟩
          rcases htr with ⟨rfl, hLtr, hp₀⟩
          rcases substENFA_mtr_inr_to_inl A_L A_K a tail q₁ q₂ q' p₀ htail with
            ⟨ys, t, rest, rfl, hKrun, ht, hrest⟩
          have hrlen : rest.length ≤ m := by
            simp only [List.length_cons, List.length_append, List.length_map] at hlen
            omega
          rcases ih rest hrlen q₂ q' hrest with ⟨w, hLrun, hw⟩
          refine ⟨a :: w, .stepL hLtr hLrun, ?_⟩
          rw [substWord_cons, Language.mem_mul]
          have hysK : ys ∈ Cslib.Automata.Acceptor.language A_K := ⟨p₀, hp₀, t, ht, hKrun⟩
          refine ⟨ys, by simp [hysK], rest.reduceOption, hw, ?_⟩
          simp [List.reduceOption_append, reduceOption_map_some]

/-- Correctness of the classical substitution `ε`-NFA (`main.tex:1282-1290`):
`L(substENFA A_L A_K a) = L(A_L)^{a ← L(A_K)}`. -/
theorem language_substENFA [DecidableEq α] {Q₁ Q₂ : Type*}
    (A_L : Cslib.Automata.NA.FinAcc Q₁ α) (A_K : Cslib.Automata.NA.FinAcc Q₂ α) (a : α) :
    Cslib.Automata.Acceptor.language (substENFA A_L A_K a) =
      singleSubst a (Cslib.Automata.Acceptor.language A_K)
        (Cslib.Automata.Acceptor.language A_L) := by
  ext z
  rw [Cslib.Automata.εNA.FinAcc.mem_language_iff, mem_singleSubst]
  constructor
  · rintro ⟨s, hs, t, ht, μs, rfl, hmtr⟩
    rcases hs with ⟨q, hq, rfl⟩
    rcases ht with ⟨q', hq', rfl⟩
    rcases substENFA_substWord_of_mtr A_L A_K a μs.length μs le_rfl q q' hmtr with ⟨w, hrun, hw⟩
    exact ⟨w, ⟨q, hq, q', hq', hrun⟩, hw⟩
  · rintro ⟨w, ⟨q, hq, q', hq', hrun⟩, hz⟩
    rcases substENFA_mtr_of_substWord A_L A_K a w hrun hz with ⟨μs, hred, hmtr⟩
    exact ⟨.inl q, ⟨q, hq, rfl⟩, .inl q', ⟨q', hq', rfl⟩, μs, hred, hmtr⟩

/-- Proposition `substitution_automaton` (`main.tex:1265-1269`): singular substitution of regular
languages preserves regularity, proved via the explicit `ε`-NFA `substENFA`. -/
theorem isRegular_singleSubst [DecidableEq α] {L K : Language α}
    (hL : L.IsRegular) (hK : K.IsRegular) (a : α) :
    (singleSubst a K L).IsRegular := by
  rcases Cslib.Language.IsRegular.iff_nfa.mp hL with ⟨Q₁, _, A_L, hAL⟩
  rcases Cslib.Language.IsRegular.iff_nfa.mp hK with ⟨Q₂, _, A_K, hAK⟩
  refine Cslib.Language.IsRegular.iff_epsilon_nfa.mpr
    ⟨Q₁ ⊕ (Q₁ × Q₁ × Q₂), inferInstance, substENFA A_L A_K a, ?_⟩
  rw [language_substENFA, hAL, hAK]

/-- General Proposition `substitution_automaton` (`main.tex:1265-1269`): substituting regular
languages `K a` for every letter `a` of a regular language `L` over a finite alphabet preserves
regularity. -/
theorem isRegular_subst [Finite α] {K : α → Language β} {L : Language α}
    (hL : L.IsRegular) (hK : ∀ a, (K a).IsRegular) :
    (subst K L).IsRegular := by
  rcases Cslib.Language.IsRegular.iff_regex.mp hL with ⟨r, rfl⟩
  clear hL
  induction r with
  | zero =>
    change (subst K 0).IsRegular
    rw [subst_zero]; exact Cslib.Language.IsRegular.zero
  | epsilon =>
    change (subst K 1).IsRegular
    rw [subst_one]; exact Cslib.Language.IsRegular.one
  | char a =>
    change (subst K {[a]}).IsRegular
    rw [subst_singleton, substWord_singleton]; exact hK a
  | plus r₁ r₂ ih₁ ih₂ =>
    change (subst K (r₁.matches' + r₂.matches')).IsRegular
    rw [subst_add]; exact Cslib.Language.IsRegular.add ih₁ ih₂
  | comp r₁ r₂ ih₁ ih₂ =>
    change (subst K (r₁.matches' * r₂.matches')).IsRegular
    rw [subst_mul]; exact Cslib.Language.IsRegular.mul ih₁ ih₂
  | star r ih =>
    change (subst K (KStar.kstar r.matches')).IsRegular
    rw [subst_kstar]; exact Cslib.Language.IsRegular.kstar ih

/-! ### Appendix C: Tight `k(n - 1) + 1` bound for powers of upward-closed languages
(`main.tex:1295-1308`) -/

/-- Concatenation of two upward-closed languages is upward closed. -/
theorem isUpwardClosed_mul {L₁ L₂ : Language α}
    (hL₁ : IsUpwardClosed L₁) (hL₂ : IsUpwardClosed L₂) :
    IsUpwardClosed (L₁ * L₂) := by
  rw [isUpwardClosed_iff]
  intro x y hxy hx
  rcases Language.mem_mul.mp hx with ⟨u, hu, v, hv, rfl⟩
  rcases List.append_sublist_iff.mp hxy with ⟨y₁, y₂, rfl, huy₁, hvy₂⟩
  exact ⟨y₁, isUpwardClosed_iff.mp hL₁ huy₁ hu, y₂, isUpwardClosed_iff.mp hL₂ hvy₂ hv, rfl⟩

/-- Any positive power `L ^ k` (`k ≥ 1`) of an upward-closed language is upward closed. -/
theorem isUpwardClosed_pow {L : Language α} (hL : IsUpwardClosed L) {k : ℕ} (hk : 1 ≤ k) :
    IsUpwardClosed (L ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => simpa using hL
  | succ m ih =>
    rw [pow_succ]
    exact isUpwardClosed_mul ih hL

/-- Concatenation upper bound for upward-closed languages (`main.tex:1302`):
for upward-closed `L₁, L₂` with finite quotient sets, `quotientSet (L₁ * L₂)` is finite and
`κ(L₁ * L₂) ≤ κ(L₁) + κ(L₂) - 1`. -/
theorem finite_and_quotientComplexity_mul_le_of_isUpwardClosed {L₁ L₂ : Language α}
    (hL₁ : IsUpwardClosed L₁) (hL₂ : IsUpwardClosed L₂)
    (hfin₁ : (quotientSet L₁).Finite) (hfin₂ : (quotientSet L₂).Finite) :
    (quotientSet (L₁ * L₂)).Finite ∧
      quotientComplexity (L₁ * L₂) ≤ quotientComplexity L₁ + quotientComplexity L₂ - 1 := by
  classical
  have h1pos : 1 ≤ quotientComplexity L₁ := by
    rw [quotientComplexity_eq_ncard]
    exact Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos hfin₁).mpr ⟨_, self_mem_quotientSet _⟩).ne'
  have h2pos : 1 ≤ quotientComplexity L₂ := by
    rw [quotientComplexity_eq_ncard]
    exact Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos hfin₂).mpr ⟨_, self_mem_quotientSet _⟩).ne'
  by_cases hL₁0 : L₁ = 0
  · subst hL₁0
    rw [zero_mul]
    have hQ0 : quotientSet (0 : Language α) = {0} := by
      ext R; simp only [mem_quotientSet, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx]; ext y; simp [Language.mem_leftQuotient],
        fun h ↦ ⟨[], by simp [h]⟩⟩
    refine ⟨by rw [hQ0]; exact Set.finite_singleton 0, ?_⟩
    rw [quotientComplexity_eq_ncard, hQ0, Set.ncard_singleton]
    omega
  · have hL₁ne : ∃ w, w ∈ L₁ := by
      by_contra hE; push Not at hE; apply hL₁0; ext w; simp [hE w]
    have htop₁ : (⊤ : Language α) ∈ quotientSet L₁ := by
      rcases hL₁ne with ⟨w, hw⟩
      refine mem_quotientSet.mpr ⟨w, ?_⟩
      ext y
      rw [Language.mem_leftQuotient]
      exact iff_of_true (isUpwardClosed_iff.mp hL₁ (List.sublist_append_left w y) hw) trivial
    let S₁ : Set (Language α) := (· * L₂) '' (quotientSet L₁ \ {⊤})
    have hsub : quotientSet (L₁ * L₂) ⊆ S₁ ∪ quotientSet L₂ := by
      rintro _ hR
      rcases mem_quotientSet.mp hR with ⟨x, rfl⟩
      by_cases hx : x ∈ L₁
      · right
        have hex : ∃ k, k ≤ x.length ∧ x.take k ∈ L₁ := ⟨x.length, le_rfl, by simpa using hx⟩
        let m := Nat.find hex
        have hm_spec : m ≤ x.length ∧ x.take m ∈ L₁ := Nat.find_spec hex
        have hm_min : ∀ k < m, x.take k ∉ L₁ := fun k hk htk ↦
          Nat.find_min hex hk ⟨hk.le.trans hm_spec.1, htk⟩
        refine mem_quotientSet.mpr ⟨x.drop m, ?_⟩
        ext y
        rw [Language.mem_leftQuotient, Language.mem_leftQuotient, Language.mem_mul]
        constructor
        · intro hy
          exact ⟨x.take m, hm_spec.2, x.drop m ++ y, hy, by
            rw [← List.append_assoc, List.take_append_drop]⟩
        · rintro ⟨u, hu, v, hv, huv⟩
          have hmu : m ≤ u.length := by
            by_contra hlt
            push Not at hlt
            have hux : u = x.take u.length := by
              have htake := congrArg (List.take u.length) huv
              rw [List.take_left, List.take_append_of_le_length (hlt.le.trans hm_spec.1)] at htake
              exact htake
            exact hm_min u.length hlt (hux ▸ hu)
          have hdrop := congrArg (List.drop m) huv
          rw [List.drop_append_of_le_length hmu, List.drop_append_of_le_length hm_spec.1] at hdrop
          have hvsub : v <+ x.drop m ++ y := hdrop ▸ List.sublist_append_right (u.drop m) v
          exact isUpwardClosed_iff.mp hL₂ hvsub hv
      · left
        have hne_top : L₁.leftQuotient x ≠ ⊤ := by
          intro htop
          have hnil : ([] : List α) ∈ L₁.leftQuotient x := htop ▸ trivial
          rw [Language.mem_leftQuotient, List.append_nil] at hnil
          exact hx hnil
        refine ⟨L₁.leftQuotient x, ⟨mem_quotientSet.mpr ⟨x, rfl⟩, hne_top⟩, ?_⟩
        ext y
        rw [Language.mem_mul, Language.mem_leftQuotient, Language.mem_mul]
        constructor
        · rintro ⟨u, hu, v, hv, rfl⟩
          rw [Language.mem_leftQuotient] at hu
          exact ⟨x ++ u, hu, v, hv, by rw [List.append_assoc]⟩
        · rintro ⟨u, hu, v, hv, huv⟩
          have hxle : x.length ≤ u.length := by
            by_contra hlt
            push Not at hlt
            have hux : u = x.take u.length := by
              have htake := congrArg (List.take u.length) huv
              rw [List.take_left, List.take_append_of_le_length (Nat.le_of_lt hlt)] at htake
              exact htake
            have husub : u <+ x := hux ▸ List.take_sublist u.length x
            exact hx (isUpwardClosed_iff.mp hL₁ husub hu)
          have hdrop := congrArg (List.drop x.length) huv
          rw [List.drop_left, List.drop_append_of_le_length hxle] at hdrop
          have htake := congrArg (List.take x.length) huv
          rw [List.take_left, List.take_append_of_le_length hxle] at htake
          have hu_eq : x ++ u.drop x.length = u := by
            nth_rw 1 [← htake]
            exact List.take_append_drop x.length u
          refine ⟨u.drop x.length, ?_, v, hv, hdrop⟩
          rw [Language.mem_leftQuotient, hu_eq]
          exact hu
    have hS₁_fin : S₁.Finite := hfin₁.sdiff.image _
    refine ⟨(hS₁_fin.union hfin₂).subset hsub, ?_⟩
    have hdiff : (quotientSet L₁ \ {⊤}).ncard + 1 = (quotientSet L₁).ncard :=
      Set.ncard_sdiff_singleton_add_one htop₁ hfin₁
    have hS₁_card : S₁.ncard ≤ (quotientSet L₁ \ {⊤}).ncard := Set.ncard_image_le hfin₁.sdiff
    have hunion : (quotientSet (L₁ * L₂)).ncard ≤ S₁.ncard + (quotientSet L₂).ncard :=
      (Set.ncard_le_ncard hsub (hS₁_fin.union hfin₂)).trans (Set.ncard_union_le S₁ (quotientSet L₂))
    rw [quotientComplexity_eq_ncard, quotientComplexity_eq_ncard, quotientComplexity_eq_ncard]
    omega

/-- Concatenation upper bound `κ(L₁ * L₂) ≤ κ(L₁) + κ(L₂) - 1` for upward-closed languages. -/
theorem quotientComplexity_mul_le_of_isUpwardClosed {L₁ L₂ : Language α}
    (hL₁ : IsUpwardClosed L₁) (hL₂ : IsUpwardClosed L₂)
    (hfin₁ : (quotientSet L₁).Finite) (hfin₂ : (quotientSet L₂).Finite) :
    quotientComplexity (L₁ * L₂) ≤ quotientComplexity L₁ + quotientComplexity L₂ - 1 :=
  (finite_and_quotientComplexity_mul_le_of_isUpwardClosed hL₁ hL₂ hfin₁ hfin₂).2

/-- Upper bound part of Proposition `borne_L_k` (`main.tex:1295-1302`): for any upward-closed `L`
with finite quotient set and any `k ≥ 1`, `κ(L^k) ≤ k * (κ(L) - 1) + 1`. -/
theorem quotientComplexity_pow_le_of_isUpwardClosed {L : Language α}
    (hL : IsUpwardClosed L) (hfin : (quotientSet L).Finite) {k : ℕ} (hk : 1 ≤ k) :
    quotientComplexity (L ^ k) ≤ k * (quotientComplexity L - 1) + 1 := by
  have h1pos : 1 ≤ quotientComplexity L := by
    rw [quotientComplexity_eq_ncard]
    exact Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos hfin).mpr ⟨_, self_mem_quotientSet _⟩).ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  have hmain : (quotientSet (L ^ (m + 1))).Finite ∧
      quotientComplexity (L ^ (m + 1)) ≤ (m + 1) * (quotientComplexity L - 1) + 1 := by
    induction m with
    | zero =>
      refine ⟨by simpa using hfin, ?_⟩
      simp only [zero_add, pow_one, one_mul]
      omega
    | succ m ih =>
      rw [pow_succ]
      have hstep := finite_and_quotientComplexity_mul_le_of_isUpwardClosed
        (isUpwardClosed_pow hL (Nat.succ_pos m)) hL ih.1 hfin
      refine ⟨hstep.1, ?_⟩
      have hle : quotientComplexity (L ^ (m + 1) * L) ≤
          quotientComplexity (L ^ (m + 1)) + quotientComplexity L - 1 := hstep.2
      have hih : quotientComplexity (L ^ (m + 1)) ≤
          (m + 1) * (quotientComplexity L - 1) + 1 := ih.2
      have hring : (m + 1 + 1) * (quotientComplexity L - 1) + 1 =
          ((m + 1) * (quotientComplexity L - 1) + 1) + quotientComplexity L - 1 := by
        have : (m + 1 + 1) * (quotientComplexity L - 1) =
            (m + 1) * (quotientComplexity L - 1) + (quotientComplexity L - 1) := by ring
        omega
      omega
  exact hmain.2

/-- Upward-closed witness family `L = { w | m ≤ w.count a }` (`main.tex:1304`). -/
def atLeastCountLang [DecidableEq α] (a : α) (m : ℕ) : Language α :=
  { w | m ≤ w.count a }

/-- Membership in `atLeastCountLang a m`. -/
@[simp]
theorem mem_atLeastCountLang [DecidableEq α] {a : α} {m : ℕ} {w : List α} :
    w ∈ atLeastCountLang a m ↔ m ≤ w.count a := by
  unfold atLeastCountLang; rfl

/-- `atLeastCountLang a m` is upward closed (`main.tex:1304`). -/
theorem isUpwardClosed_atLeastCountLang [DecidableEq α] (a : α) (m : ℕ) :
    IsUpwardClosed (atLeastCountLang a m) := by
  rw [isUpwardClosed_iff]
  intro x y hxy hx
  exact (mem_atLeastCountLang.mp hx).trans (hxy.count_le a)

/-- Splitting a word with at least `m` occurrences of `a` into a prefix with exactly `m`
occurrences of `a` and a suffix. -/
private theorem exists_append_count_eq [DecidableEq α] (a : α) :
    ∀ (w : List α) (m : ℕ), m ≤ w.count a → ∃ u v, w = u ++ v ∧ u.count a = m := by
  intro w
  induction w with
  | nil =>
    intro m hm
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero (by simpa using hm)
    exact ⟨[], [], rfl, by simp [hm0]⟩
  | cons c ws ih =>
    intro m hm
    by_cases hm0 : m = 0
    · exact ⟨[], c :: ws, rfl, by simp [hm0]⟩
    · by_cases hca : c = a
      · subst hca
        have hws : m - 1 ≤ ws.count c := by
          simp only [List.count_cons_self] at hm; omega
        rcases ih (m - 1) hws with ⟨u, v, rfl, hu⟩
        refine ⟨c :: u, v, rfl, ?_⟩
        simp only [List.count_cons_self, hu]; omega
      · have hws : m ≤ ws.count a := by
          simpa [List.count_cons, beq_iff_eq, hca] using hm
        rcases ih m hws with ⟨u, v, rfl, hu⟩
        refine ⟨c :: u, v, rfl, ?_⟩
        simpa [List.count_cons, beq_iff_eq, hca] using hu

/-- `(atLeastCountLang a m) ^ k = atLeastCountLang a (k * m)` for every `k ≥ 1`
(`main.tex:1304`). -/
theorem atLeastCountLang_pow [DecidableEq α] (a : α) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (atLeastCountLang a m) ^ k = atLeastCountLang a (k * m) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ih]
    ext w
    rw [Language.mem_mul, mem_atLeastCountLang]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      rw [mem_atLeastCountLang] at hu hv
      rw [List.count_append]
      have hring : (r + 1 + 1) * m = (r + 1) * m + m := by ring
      omega
    · intro hw
      have hring : (r + 1 + 1) * m = (r + 1) * m + m := by ring
      have hle : (r + 1) * m ≤ w.count a := by omega
      rcases exists_append_count_eq a w ((r + 1) * m) hle with ⟨u, v, rfl, hu⟩
      rw [List.count_append, hu] at hw
      refine ⟨u, mem_atLeastCountLang.mpr (by omega), v, mem_atLeastCountLang.mpr (by omega), rfl⟩

/-- Exact quotient set and quotient complexity of `atLeastCountLang a m`:
`κ(atLeastCountLang a m) = m + 1` (`main.tex:1305`). -/
theorem finite_and_quotientComplexity_atLeastCountLang [DecidableEq α] (a : α) (m : ℕ) :
    (quotientSet (atLeastCountLang a m)).Finite ∧
      quotientComplexity (atLeastCountLang a m) = m + 1 := by
  let f : Fin (m + 1) → Language α := fun i ↦ atLeastCountLang a i.1
  have hQ : quotientSet (atLeastCountLang a m) = Set.range f := by
    ext R
    simp only [mem_quotientSet, Set.mem_range, f]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨m - x.count a, Nat.lt_succ_of_le (Nat.sub_le m _)⟩, ?_⟩
      ext y
      rw [Language.mem_leftQuotient, mem_atLeastCountLang, mem_atLeastCountLang, List.count_append]
      dsimp only
      omega
    · rintro ⟨i, rfl⟩
      refine ⟨List.replicate (m - i.1) a, ?_⟩
      ext y
      rw [Language.mem_leftQuotient, mem_atLeastCountLang, mem_atLeastCountLang, List.count_append,
        List.count_replicate_self]
      have hi : i.1 ≤ m := Nat.lt_succ_iff.mp i.2
      omega
  have hinj : Function.Injective f := by
    intro i j hij
    ext
    have hi : List.replicate i.1 a ∈ f j := by
      rw [← hij, mem_atLeastCountLang, List.count_replicate_self]
    have hj : List.replicate j.1 a ∈ f i := by
      rw [hij, mem_atLeastCountLang, List.count_replicate_self]
    rw [mem_atLeastCountLang, List.count_replicate_self] at hi hj
    omega
  refine ⟨by rw [hQ]; exact Set.finite_range f, ?_⟩
  rw [quotientComplexity_eq_ncard, hQ, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Proposition `borne_L_k` (`main.tex:1295-1308`): for any nonempty alphabet `α` and any `n ≥ 1`,
`k ≥ 1`, there exists an upward-closed language `L` over `α` with finite quotient set, `κ(L) = n`,
and `κ(L^k) = k * (n - 1) + 1`, showing that the upper bound in
`quotientComplexity_pow_le_of_isUpwardClosed` is tight. -/
theorem exists_upwardClosed_pow_tight [Nonempty α] {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ L : Language α, IsUpwardClosed L ∧ (quotientSet L).Finite ∧
      quotientComplexity L = n ∧ quotientComplexity (L ^ k) = k * (n - 1) + 1 := by
  classical
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨atLeastCountLang a (n - 1), isUpwardClosed_atLeastCountLang a (n - 1),
    (finite_and_quotientComplexity_atLeastCountLang a (n - 1)).1, ?_, ?_⟩
  · have h := (finite_and_quotientComplexity_atLeastCountLang a (n - 1)).2
    omega
  · rw [atLeastCountLang_pow a (n - 1) hk]
    exact (finite_and_quotientComplexity_atLeastCountLang a (k * (n - 1))).2

/-! ### Non-degenerate joint-hypothesis witnesses for headline theorems -/

/-- Non-degenerate witness for `quotientComplexity_pow_le_of_isUpwardClosed` and
`exists_upwardClosed_pow_tight` on `Fin 2` (`n = 3`, `k = 2`). -/
theorem witness_upwardClosed_pow :
    let L : Language (Fin 2) := atLeastCountLang 0 2
    IsUpwardClosed L ∧ (quotientSet L).Finite ∧ L ≠ 0 ∧ L ≠ ⊤ ∧
      quotientComplexity L = 3 ∧ quotientComplexity (L ^ 2) = 5 := by
  intro L
  have hfin := finite_and_quotientComplexity_atLeastCountLang (0 : Fin 2) 2
  have hpow : L ^ 2 = atLeastCountLang (0 : Fin 2) 4 :=
    atLeastCountLang_pow (0 : Fin 2) 2 (by decide : 1 ≤ 2)
  refine ⟨isUpwardClosed_atLeastCountLang 0 2, hfin.1, ?_, ?_, hfin.2, ?_⟩
  · intro h0
    have : ([0, 0] : List (Fin 2)) ∈ (0 : Language (Fin 2)) :=
      h0 ▸ (mem_atLeastCountLang.mpr (by decide) : ([0, 0] : List (Fin 2)) ∈ L)
    exact this
  · intro htop
    have : ([] : List (Fin 2)) ∈ L := htop ▸ trivial
    rw [mem_atLeastCountLang] at this
    simp at this
  · rw [hpow]
    exact (finite_and_quotientComplexity_atLeastCountLang (0 : Fin 2) 4).2

/-- Non-degenerate witness for `quotientComplexity_singleSubst_le_of_disjoint` on `Fin 3` with
non-trivial downward-closed `L = ↓(01)` and `K = ↓(2)`. -/
theorem witness_singleSubst_disjoint :
    let L : Language (Fin 3) := downClosure ({[0, 1]} : Language (Fin 3))
    let K : Language (Fin 3) := downClosure ({[2]} : Language (Fin 3))
    IsDownwardClosed L ∧ IsDownwardClosed K ∧
      (quotientSet L).Finite ∧ (quotientSet K).Finite ∧
      Disjoint (langAlphabet L) (langAlphabet K) ∧
      (∃ w, w ∈ K) ∧ L ≠ 0 ∧ L ≠ ⊤ ∧ K ≠ 1 ∧
      quotientComplexity (singleSubst 0 K L) ≤ quotientComplexity L * quotientComplexity K := by
  intro L K
  have hL : IsDownwardClosed L := isDownwardClosed_downClosure _
  have hK : IsDownwardClosed K := isDownwardClosed_downClosure _
  have hLfin : (quotientSet L).Finite :=
    finite_quotientSet_of_isRegular (isRegular_downClosure_singleton _)
  have hKfin : (quotientSet K).Finite :=
    finite_quotientSet_of_isRegular (isRegular_downClosure_singleton _)
  have hdisj : Disjoint (langAlphabet L) (langAlphabet K) := by
    rw [Set.disjoint_left]
    intro c hcL hcK
    rcases mem_langAlphabet.mp hcL with ⟨w, hw, hcw⟩
    rcases mem_langAlphabet.mp hcK with ⟨u, hu, hcu⟩
    have h1 := (mem_downClosure_singleton.mp hw).subset hcw
    have h2 := (mem_downClosure_singleton.mp hu).subset hcu
    fin_cases c <;> simp at h1 h2
  have hKne : ∃ w, w ∈ K := ⟨[2], mem_downClosure_singleton.mpr (List.Sublist.refl _)⟩
  refine ⟨hL, hK, hLfin, hKfin, hdisj, hKne, ?_, ?_, ?_,
    quotientComplexity_singleSubst_le_of_disjoint hL hK hLfin hKfin hdisj 0 (Or.inl hKne)⟩
  · intro h0
    have : ([0, 1] : List (Fin 3)) ∈ (0 : Language (Fin 3)) :=
      h0 ▸ mem_downClosure_singleton.mpr (List.Sublist.refl _)
    exact this
  · intro htop
    have : ([2] : List (Fin 3)) ∈ L := htop ▸ trivial
    exact absurd (mem_downClosure_singleton.mp this) (by decide)
  · intro h1
    have : ([2] : List (Fin 3)) ∈ (1 : Language (Fin 3)) :=
      h1 ▸ mem_downClosure_singleton.mpr (List.Sublist.refl _)
    cases this

/-- Non-degenerate witness for `quotientSet_singleSubst_comm` and
`quotientComplexity_singleSubst_atomProduct_le` on a mixed letter-and-star product
`I = (0 + ε) {1}^* (2 + ε)` over `Fin 3`. -/
theorem witness_singleSubst_atomProduct_and_comm :
    let a : Fin 3 := 0
    let I : AtomProduct (Fin 3) := [.letter 0, .star {1}, .letter 2]
    let K := alphabetPlusEps (AtomProduct.eval I)
    HasNoStarContaining a I ∧ AtomProduct.eval I ≠ 1 ∧ AtomProduct.eval I ≠ ⊤ ∧
      quotientSet (singleSubst a K (AtomProduct.eval I)) =
        (singleSubst a K) '' quotientSet (AtomProduct.eval I) := by
  intro a I K
  have hno : HasNoStarContaining a I := by
    rw [hasNoStarContaining_iff]
    intro B hB
    simp only [I, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with h | h | h
    · cases h
    · cases h; intro h0; dsimp only [a] at h0; cases h0
    · cases h
  refine ⟨hno, ?_, ?_, quotientSet_singleSubst_comm hno⟩
  · intro h1
    have h0_mem : ([0] : List (Fin 3)) ∈ AtomProduct.eval I := by
      simp only [I, AtomProduct.eval_cons, AtomProduct.eval_nil, mul_one, Atom.eval_letter,
        Language.mem_mul, Language.mem_add]
      exact ⟨[0], Or.inl rfl, [], ⟨[], Atom.nil_mem_eval _, [], Or.inr rfl, rfl⟩, rfl⟩
    rw [h1] at h0_mem
    cases h0_mem
  · intro htop
    have h00_mem : ([0, 0] : List (Fin 3)) ∈ AtomProduct.eval I := htop ▸ trivial
    simp only [I, AtomProduct.eval_cons, AtomProduct.eval_nil, mul_one, Atom.eval_letter,
      Atom.mem_eval_star, Language.mem_mul, Language.mem_add, Language.mem_one] at h00_mem
    rcases h00_mem with ⟨u, hu, _, ⟨v, hv, w, hw, rfl⟩, huv⟩
    have hcnt : ([0, 0] : List (Fin 3)).count 0 = (u ++ (v ++ w)).count 0 := by rw [huv]
    rw [List.count_append, List.count_append] at hcnt
    have hu0 : u.count (0 : Fin 3) ≤ 1 := by
      rcases hu with h | rfl
      · have h' : u = [0] := h; subst h'; decide
      · decide
    have hv0 : v.count (0 : Fin 3) = 0 := List.count_eq_zero.mpr fun h ↦ by
      have := hv 0 h; cases this
    have hw0 : w.count (0 : Fin 3) = 0 := by
      rcases hw with h | rfl
      · have h' : w = [2] := h; subst h'; decide
      · decide
    have h2 : ([0, 0] : List (Fin 3)).count 0 = 2 := by decide
    omega

/-- Non-degenerate witness for `quotientComplexity_sqrt_lt_alpha_of_two_unique` on `Fin 3` with
`w = [0, 1, 2, 0]` (having two letters `1` and `2` of count `1`). -/
theorem witness_rootDownwardMax :
    let w : List (Fin 3) := [0, 1, 2, 0]
    ∃ a b : Fin 3, a ≠ b ∧ w.count a = 1 ∧ w.count b = 1 ∧
      quotientComplexity (sqrtLang (downClosure ({w} : Language (Fin 3)))) < alpha w.length := by
  refine ⟨1, 2, by decide, by decide, by decide, ?_⟩
  exact quotientComplexity_sqrt_lt_alpha_of_two_unique (w := [0, 1, 2, 0]) (n := 2)
    (by decide) (a := 1) (b := 2) (by decide) (by decide) (by decide)

end Papers.arxiv_2407_10355

end
