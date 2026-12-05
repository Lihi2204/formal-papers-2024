module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, "5' -> 3' Watson-Crick
   Automata accepting Necklaces", arXiv:2409.06976, https://arxiv.org/abs/2409.06976, DOI:
   https://doi.org/10.4204/EPTCS.407.12. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06976.WeakHierarchyTop

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Hierarchy of Strongly Accepted Necklace Language Classes

This module formalizes the strong acceptance theory and hierarchy from Section 4
(`main.tex:438-587`) and the open-properness inclusions summarized in Section 5
(`main.tex:615-622`) of Benedek Nagy, *"5' -> 3' Watson-Crick Automata accepting Necklaces"*
(`arXiv:2409.06976`).

## Main results

* `Papers.arxiv_2409_06976.proposition5_strong_linear_exists` and
  `proposition5_strongLanguage_isGreatest`: Proposition 5 (`main.tex:445-451`), relating strong
  acceptance to the maximal necklace language contained in a linear language.
* `Papers.arxiv_2409_06976.proposition6_initPatterns_fit` and
  `proposition6_locally_testable`: Proposition 6 (`pro-pat`, `main.tex:465-475`), the finite
  locally testable pattern-fitting property for $\mathcal{S}_*$.
* `Papers.arxiv_2409_06976.theorem7_strong_N1_iff`: Theorem (`prop:sN1`, `main.tex:486-508`),
  characterizing $\mathcal{S}_{N1}$ as $\{T_1^* \cup T_2^* \mid T_1, T_2 \text{ finite}\}$.
* `Papers.arxiv_2409_06976.theorem8_strong_N1_ssubset_NS`: Theorem (`main.tex:512-520`):
  $\mathcal{S}_{N1} \subsetneq \mathcal{S}_{NS}$.
* `Papers.arxiv_2409_06976.lemma1_strong_NS_unary_repeat`: Lemma (`prop:s-NS`,
  `main.tex:522-528`), unary repetition closure for $\mathcal{S}_{NS}$.
* `Papers.arxiv_2409_06976.lemma2_strong_F1_exists_singleton`: Lemma (`prop:sF1`,
  `main.tex:532-537`), existence of a one-letter word in any language in $\mathcal{S}_{F1}$
  containing a nonempty word.
* `Papers.arxiv_2409_06976.theorem9_strong_N1_ssubset_F1`: Theorem (`main.tex:539-548`):
  $\mathcal{S}_{N1} \subsetneq \mathcal{S}_{F1}$.
* `Papers.arxiv_2409_06976.theorem10_strong_F1_ssubset_FS` and
  `theorem10_strong_NS_ssubset_FS`: Theorem (`main.tex:550-561`):
  $\mathcal{S}_{F1} \subsetneq \mathcal{S}_{FS}$ and
  $\mathcal{S}_{NS} \subsetneq \mathcal{S}_{FS}$.
* `Papers.arxiv_2409_06976.proposition7_strong_top`: Proposition 7 (`main.tex:582-585`):
  $\mathcal{S}_* = \mathcal{S}_S = \mathcal{S}_1 \supseteq \mathcal{S}_F$, together with the
  remaining weak inclusions of Figure `Hasse-s` (`main.tex:615-622`).
-/

public section

namespace Papers.arxiv_2409_06976

open scoped Computability

universe u v

variable {T : Type u}

/-! ### Proposition 5 (`main.tex:445-451`) -/

/-- **Proposition 5, Part 1** (`main.tex:445-447`): for every linear language
$L \in \mathcal{L}_{LIN}$, there is a sensing $5' \to 3'$ WK automaton $M$ with $L(M) = L$ and
$L_s(M) = \mathrm{cyclicInterior}(L)$ (the maximal necklace language contained in $L$). -/
theorem proposition5_strong_linear_exists {L : Language T} (hL : L ∈ linearLanguages T) :
    ∃ (Q : Type) (_ : Finite Q) (M : SensingWKAutomaton T Q),
      M.language = L ∧ M.strongLanguage = cyclicInterior L := by
  rw [linearLanguages_eq_wkLanguages_star, mem_wkLanguages_iff] at hL
  obtain ⟨Q, hfin, M, -, hlang⟩ := hL
  refine ⟨Q, hfin, M, hlang, ?_⟩
  rw [M.strongLanguage_eq_cyclicInterior, hlang]

/-- **Proposition 5, Part 2** (`main.tex:448-451`): for every sensing $5' \to 3'$ WK automaton
$M'$, its strongly accepted language $L_s(M')$ is the maximal necklace language contained in
$L(M')$. -/
theorem proposition5_strongLanguage_isGreatest {Q : Type v} (M' : SensingWKAutomaton T Q) :
    IsNecklaceLanguage M'.strongLanguage ∧
      M'.strongLanguage ≤ M'.language ∧
      ∀ L : Language T, IsNecklaceLanguage L → L ≤ M'.language → L ≤ M'.strongLanguage := by
  refine ⟨M'.isNecklaceLanguage_strongLanguage, M'.strongLanguage_le_language, ?_⟩
  intro L hneck hle
  rw [M'.strongLanguage_eq_cyclicInterior]
  exact le_cyclicInterior_of_isNecklaceLanguage hneck hle

/-! ### Proposition 7 (`main.tex:582-585`) & Weak Inclusions of Figure `Hasse-s` -/

/-- Helper: equal ordinary WK language classes imply equal strong WK language classes. -/
private theorem strongWKLanguages_eq_of_wkLanguages_eq
    {r₁ r₂ : SensingWKAutomaton.WKRestriction}
    (heq : wkLanguages T r₁ = wkLanguages T r₂) :
    strongWKLanguages T r₁ = strongWKLanguages T r₂ := by
  ext L
  simp only [mem_strongWKLanguages_iff]
  constructor
  · rintro ⟨Q, hfin, M, hr₁, rfl⟩
    have hmem : M.language ∈ wkLanguages T r₂ :=
      heq ▸ mem_wkLanguages_iff.mpr ⟨Q, hfin, M, hr₁, rfl⟩
    obtain ⟨Q', hfin', M', hr₂, hlang⟩ := mem_wkLanguages_iff.mp hmem
    refine ⟨Q', hfin', M', hr₂, ?_⟩
    rw [M'.strongLanguage_eq_cyclicInterior, hlang, M.strongLanguage_eq_cyclicInterior]
  · rintro ⟨Q, hfin, M, hr₂, rfl⟩
    have hmem : M.language ∈ wkLanguages T r₁ :=
      heq.symm ▸ mem_wkLanguages_iff.mpr ⟨Q, hfin, M, hr₂, rfl⟩
    obtain ⟨Q', hfin', M', hr₁, hlang⟩ := mem_wkLanguages_iff.mp hmem
    refine ⟨Q', hfin', M', hr₁, ?_⟩
    rw [M'.strongLanguage_eq_cyclicInterior, hlang, M.strongLanguage_eq_cyclicInterior]

/-- **Proposition 7** (`main.tex:582-585`):
$\mathcal{S}_* = \mathcal{S}_S = \mathcal{S}_1 \supseteq \mathcal{S}_F$. -/
theorem proposition7_strong_top (T : Type u) :
    strongWKLanguages T .star = strongWKLanguages T .simple ∧
      strongWKLanguages T .simple = strongWKLanguages T .oneLimited ∧
      strongWKLanguages T .allFinal ⊆ strongWKLanguages T .star := by
  refine ⟨strongWKLanguages_eq_of_wkLanguages_eq (wkLanguages_star_eq_simple T),
    strongWKLanguages_eq_of_wkLanguages_eq (wkLanguages_simple_eq_oneLimited T), ?_⟩
  intro L hL
  obtain ⟨Q, hfin, M, -, rfl⟩ := mem_strongWKLanguages_iff.mp hL
  exact mem_strongWKLanguages_iff.mpr ⟨Q, hfin, M, M.satisfies_star_iff.mpr trivial, rfl⟩

/-- Weak inclusion $\mathcal{S}_{NS} \subseteq \mathcal{S}_N$ from Figure `Hasse-s`
(`main.tex:618`). -/
theorem strongWKLanguages_statelessSimple_subset_stateless (T : Type u) :
    strongWKLanguages T .statelessSimple ⊆ strongWKLanguages T .stateless := by
  intro L hL
  obtain ⟨Q, hfin, M, hNS, rfl⟩ := mem_strongWKLanguages_iff.mp hL
  exact mem_strongWKLanguages_iff.mpr
    ⟨Q, hfin, M, M.satisfies_stateless_iff.mpr (M.satisfies_statelessSimple_iff.mp hNS).1, rfl⟩

/-- Weak inclusion $\mathcal{S}_{FS} \subseteq \mathcal{S}_F$ from Figure `Hasse-s`
(`main.tex:619`). -/
theorem strongWKLanguages_allFinalSimple_subset_allFinal (T : Type u) :
    strongWKLanguages T .allFinalSimple ⊆ strongWKLanguages T .allFinal := by
  intro L hL
  obtain ⟨Q, hfin, M, hFS, rfl⟩ := mem_strongWKLanguages_iff.mp hL
  exact mem_strongWKLanguages_iff.mpr
    ⟨Q, hfin, M, M.satisfies_allFinal_iff.mpr (M.satisfies_allFinalSimple_iff.mp hFS).1, rfl⟩

/-- Weak inclusion $\mathcal{S}_N \subseteq \mathcal{S}_F$ from Figure `Hasse-s`
(`main.tex:620`). -/
theorem strongWKLanguages_stateless_subset_allFinal (T : Type u) :
    strongWKLanguages T .stateless ⊆ strongWKLanguages T .allFinal := by
  intro L hL
  obtain ⟨Q, hfin, M, hN, rfl⟩ := mem_strongWKLanguages_iff.mp hL
  exact mem_strongWKLanguages_iff.mpr
    ⟨Q, hfin, M,
      M.satisfies_allFinal_iff.mpr (M.satisfies_stateless_iff.mp hN).isAllFinal, rfl⟩

/-! ### Proposition 6 (`pro-pat`, `main.tex:465-475`) -/

/-- **Proposition 6, automaton form** (`pro-pat`, `main.tex:465-475`): for any sensing $5' \to 3'$
WK automaton $M$, the set `M.initPatterns` of initial-state transition patterns is finite, and for
every word $w \in L_s(M)$ and every cut position $i$ of $w$, at least one pattern in
`M.initPatterns` fits $w$ at position $i$. -/
theorem proposition6_initPatterns_fit {Q : Type v} (M : SensingWKAutomaton T Q) :
    M.initPatterns.Finite ∧
      ∀ w ∈ M.strongLanguage, ∀ i : Fin w.length,
        ∃ p ∈ M.initPatterns, PatternFitsAt p.1 p.2 w i := by
  refine ⟨M.initPatterns_finite, ?_⟩
  intro w hw i
  have hrot : w ~r w.rotate i := (List.IsRotated.forall w i).symm
  have hw' : M.Accepts (w.rotate i) :=
    (M.mem_strongLanguage_iff.mp hw) (w.rotate i) hrot
  rw [SensingWKAutomaton.accepts_iff_exists_consumes] at hw'
  obtain ⟨qf, -, p, s, hps, hcons⟩ := hw'
  cases hcons with
  | refl =>
    have hlen := congrArg List.length hps
    simp only [List.length_rotate, List.nil_append, List.length_nil] at hlen
    exact absurd hlen (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  | @step _ q₂ _ x y p' s' hδ _ =>
    refine ⟨(y, x), (M.mem_initPatterns_iff).mpr ⟨q₂, hδ⟩, ?_⟩
    rw [patternFitsAt_iff, patternFitsConjugate_iff]
    exact ⟨p' ++ s', by simpa [List.append_assoc] using hps⟩

/-- **Proposition 6, language-class form** (`pro-pat`, `main.tex:465-475`): for every necklace
language $L \in \mathcal{S}_*$, there is a finite set $P$ of nonempty split patterns (in fact of
unit length via $\mathcal{S}_* = \mathcal{S}_1$) such that for every word $w \in L$ and every cut
position $i$ of $w$, at least one pattern in $P$ fits $w$ at position $i$. -/
theorem proposition6_locally_testable {L : Language T} (hL : L ∈ strongWKLanguages T .star) :
    ∃ P : Set (List T × List T), P.Finite ∧
      (∀ p ∈ P, p.1 ≠ [] ∨ p.2 ≠ []) ∧
      ∀ w ∈ L, ∀ i : Fin w.length, ∃ p ∈ P, PatternFitsAt p.1 p.2 w i := by
  have htop := proposition7_strong_top T
  have hL1 : L ∈ strongWKLanguages T .oneLimited := by
    rw [← htop.2.1, ← htop.1]
    exact hL
  obtain ⟨Q, _, M, h1, rfl⟩ := mem_strongWKLanguages_iff.mp hL1
  have h1' : M.IsOneLimited := M.satisfies_oneLimited_iff.mp h1
  obtain ⟨hfin, hfit⟩ := proposition6_initPatterns_fit M
  refine ⟨M.initPatterns, hfin, ?_, hfit⟩
  rintro ⟨u', v'⟩ hp
  have hne : (M.delta M.init v' u').Nonempty := M.mem_initPatterns_iff.mp hp
  rcases SensingWKAutomaton.isOneLimited_iff.mp h1' M.init v' u' hne with
    ⟨hv, -⟩ | ⟨-, hu⟩
  · exact Or.inr (List.ne_nil_of_length_eq_add_one hv)
  · exact Or.inl (List.ne_nil_of_length_eq_add_one hu)

/-! ### Theorem 7 (`prop:sN1`, `main.tex:486-508`): Characterization of $\mathcal{S}_{N1}$ -/

/-- The canonical 1-state **N1** automaton associated with two finite alphabets `T₁, T₂ : Finset T`
(`main.tex:493-495`): `δ(q, x, λ) = {q}` for `x ∈ T₁` and `δ(q, λ, y) = {q}` for `y ∈ T₂`. -/
def n1StrongAutomaton (T₁ T₂ : Finset T) : SensingWKAutomaton T Unit where
  init := ()
  accept := Set.univ
  delta _ u v :=
    {q | q = () ∧ ((∃ x ∈ T₁, u = [x] ∧ v = []) ∨ (∃ y ∈ T₂, u = [] ∧ v = [y]))}
  finite_support := by
    let f₁ : T → Unit × List T × List T := fun x ↦ ((), [x], [])
    let f₂ : T → Unit × List T × List T := fun y ↦ ((), [], [y])
    refine ((T₁.finite_toSet.image f₁).union (T₂.finite_toSet.image f₂)).subset ?_
    rintro ⟨q, u, v⟩ ⟨q', -, ⟨x, hx, rfl, rfl⟩ | ⟨y, hy, rfl, rfl⟩⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨y, hy, rfl⟩

/-- `n1StrongAutomaton T₁ T₂` is **N1** and strongly accepts `starOfFinset T₁ + starOfFinset T₂`. -/
theorem n1StrongAutomaton_spec (T₁ T₂ : Finset T) :
    (n1StrongAutomaton T₁ T₂).Satisfies .statelessOneLimited ∧
      (n1StrongAutomaton T₁ T₂).language =
        {w | ∃ p s : List T, w = p ++ s ∧ (∀ c ∈ p, c ∈ T₁) ∧ (∀ c ∈ s, c ∈ T₂)} ∧
      (n1StrongAutomaton T₁ T₂).strongLanguage = starOfFinset T₁ + starOfFinset T₂ := by
  let M := n1StrongAutomaton T₁ T₂
  have hN1 : M.Satisfies .statelessOneLimited := by
    rw [SensingWKAutomaton.satisfies_statelessOneLimited_iff,
      SensingWKAutomaton.isStateless_iff, SensingWKAutomaton.isOneLimited_iff]
    refine ⟨⟨fun _ ↦ rfl, rfl⟩, ?_⟩
    rintro _ u v ⟨_, -, ⟨x, -, rfl, rfl⟩ | ⟨y, -, rfl, rfl⟩⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hlang : M.language =
      {w | ∃ p s : List T, w = p ++ s ∧ (∀ c ∈ p, c ∈ T₁) ∧ (∀ c ∈ s, c ∈ T₂)} := by
    ext w
    rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes]
    constructor
    · rintro ⟨qf, -, p, s, rfl, hcons⟩
      suffices ∀ {q₁ q₂ : Unit} {p s : List T}, M.Consumes q₁ p s q₂ →
          (∀ c ∈ p, c ∈ T₁) ∧ (∀ c ∈ s, c ∈ T₂) by
        obtain ⟨hp, hs⟩ := this hcons
        exact ⟨p, s, rfl, hp, hs⟩
      intro q₁ q₂ p s hcons
      induction hcons with
      | refl => exact ⟨by simp, by simp⟩
      | @step _ _ _ x y p' s' hδ _ ih =>
        obtain ⟨hp, hs⟩ := ih
        rcases hδ.2 with ⟨a, ha, rfl, rfl⟩ | ⟨b, hb, rfl, rfl⟩
        · refine ⟨fun c hc ↦ ?_, by simpa using hs⟩
          simp only [List.singleton_append, List.mem_cons] at hc
          rcases hc with rfl | hc'
          · exact ha
          · exact hp c hc'
        · refine ⟨by simpa using hp, fun c hc ↦ ?_⟩
          simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with hc' | rfl
          · exact hs c hc'
          · exact hb
    · rintro ⟨p, s, rfl, hp, hs⟩
      refine ⟨(), Set.mem_univ _, p, s, rfl, ?_⟩
      have hL : M.Consumes () p [] () := by
        induction p with
        | nil => exact .refl ()
        | cons a p ih =>
          have ha : a ∈ T₁ := hp a (by simp)
          have hδ : () ∈ M.delta () [a] [] := ⟨rfl, Or.inl ⟨a, ha, rfl, rfl⟩⟩
          have hstep := SensingWKAutomaton.Consumes.step hδ (ih (fun c hc ↦ hp c (by simp [hc])))
          simpa using hstep
      have hR : M.Consumes () [] s () := by
        induction s using List.reverseRecOn with
        | nil => exact .refl ()
        | append_singleton s b ih =>
          have hb : b ∈ T₂ := hs b (by simp)
          have hδ : () ∈ M.delta () [] [b] := ⟨rfl, Or.inr ⟨b, hb, rfl, rfl⟩⟩
          have hstep := SensingWKAutomaton.Consumes.step hδ (ih (fun c hc ↦ hs c (by simp [hc])))
          simpa using hstep
      simpa using hL.trans hR
  have hstrong : M.strongLanguage = starOfFinset T₁ + starOfFinset T₂ := by
    ext w
    rw [M.mem_strongLanguage_iff, Language.mem_add, mem_starOfFinset_iff, mem_starOfFinset_iff]
    constructor
    · intro hw
      by_contra hnot
      push Not at hnot
      obtain ⟨⟨b, hb_mem, hb_nT₁⟩, ⟨a, ha_mem, ha_nT₂⟩⟩ := hnot
      obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem hb_mem
      have hrot : u₁ ++ b :: u₂ ~r (b :: u₂) ++ u₁ := List.isRotated_append
      have hacc : (b :: u₂) ++ u₁ ∈ M.language := M.mem_language_iff.mpr (hw _ hrot)
      rw [hlang] at hacc
      obtain ⟨p, s, hps, hp, hs⟩ := hacc
      cases p with
      | nil =>
        simp only [List.nil_append] at hps
        have ha_in_s : a ∈ s := by
          rw [← hps]
          exact hrot.mem_iff.mp ha_mem
        exact ha_nT₂ (hs a ha_in_s)
      | cons c p' =>
        simp only [List.cons_append, List.cons.injEq] at hps
        have hb_eq : b = c := hps.1
        subst hb_eq
        exact hb_nT₁ (hp b (by simp))
    · rintro (hT₁ | hT₂) w' hrot
      · rw [← M.mem_language_iff, hlang]
        refine ⟨w', [], by simp, fun c hc ↦ hT₁ c (hrot.mem_iff.mpr hc), by simp⟩
      · rw [← M.mem_language_iff, hlang]
        refine ⟨[], w', by simp, by simp, fun c hc ↦ hT₂ c (hrot.mem_iff.mpr hc)⟩
  exact ⟨hN1, hlang, hstrong⟩

/-- **Theorem 7** (`prop:sN1`, `main.tex:486-508`): a language $L$ is in $\mathcal{S}_{N1}$ if and
only if $L = T_1^* \cup T_2^*$ for two finite alphabets $T_1, T_2$. -/
theorem theorem7_strong_N1_iff {L : Language T} :
    L ∈ strongWKLanguages T .statelessOneLimited ↔
      ∃ T₁ T₂ : Finset T, L = starOfFinset T₁ + starOfFinset T₂ := by
  constructor
  · intro hL
    obtain ⟨Q, _, M, hN1, rfl⟩ := mem_strongWKLanguages_iff.mp hL
    have ⟨hN, h1⟩ := M.satisfies_statelessOneLimited_iff.mp hN1
    let S₁ : Set T := {x | (M.delta M.init [x] []).Nonempty}
    let S₂ : Set T := {y | (M.delta M.init [] [y]).Nonempty}
    have hS₁ : S₁.Finite := by
      have hsub : (fun x : T ↦ (M.init, [x], ([] : List T))) '' S₁ ⊆
          {t : Q × List T × List T | (M.delta t.1 t.2.1 t.2.2).Nonempty} := by
        rintro _ ⟨x, hx, rfl⟩
        exact hx
      have hinj : Function.Injective (fun x : T ↦ (M.init, [x], ([] : List T))) := by
        intro x₁ x₂ h
        simpa using h
      exact Set.Finite.of_finite_image (M.finite_support.subset hsub) hinj.injOn
    have hS₂ : S₂.Finite := by
      have hsub : (fun y : T ↦ (M.init, ([] : List T), [y])) '' S₂ ⊆
          {t : Q × List T × List T | (M.delta t.1 t.2.1 t.2.2).Nonempty} := by
        rintro _ ⟨y, hy, rfl⟩
        exact hy
      have hinj : Function.Injective (fun y : T ↦ (M.init, ([] : List T), [y])) := by
        intro y₁ y₂ h
        simpa using h
      exact Set.Finite.of_finite_image (M.finite_support.subset hsub) hinj.injOn
    let T₁ : Finset T := hS₁.toFinset
    let T₂ : Finset T := hS₂.toFinset
    have hlang_eq : M.language = (n1StrongAutomaton T₁ T₂).language := by
      ext w
      rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes,
        SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes]
      constructor
      · rintro ⟨qf, -, p, s, rfl, hcons⟩
        suffices ∀ {q₁ q₂ : Q} {p s : List T}, M.Consumes q₁ p s q₂ →
            (n1StrongAutomaton T₁ T₂).Consumes () p s () by
          exact ⟨(), Set.mem_univ _, p, s, rfl, this hcons⟩
        intro q₁ q₂ p s hcons
        induction hcons with
        | refl => exact .refl ()
        | @step qa qb qc x y p' s' hδ _ ih =>
          have hqa : qa = M.init := (SensingWKAutomaton.isStateless_iff.mp hN).1 qa
          subst hqa
          rcases SensingWKAutomaton.isOneLimited_iff.mp h1 M.init x y ⟨qb, hδ⟩ with
            ⟨hx, rfl⟩ | ⟨rfl, hy⟩
          · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hx
            have ha : a ∈ T₁ := hS₁.mem_toFinset.mpr ⟨qb, hδ⟩
            exact SensingWKAutomaton.Consumes.step ⟨rfl, Or.inl ⟨a, ha, rfl, rfl⟩⟩ ih
          · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hy
            have hb : b ∈ T₂ := hS₂.mem_toFinset.mpr ⟨qb, hδ⟩
            exact SensingWKAutomaton.Consumes.step ⟨rfl, Or.inr ⟨b, hb, rfl, rfl⟩⟩ ih
      · rintro ⟨qf, -, p, s, rfl, hcons⟩
        suffices ∀ {q₁ q₂ : Unit} {p s : List T},
            (n1StrongAutomaton T₁ T₂).Consumes q₁ p s q₂ →
            M.Consumes M.init p s M.init by
          exact ⟨M.init, (SensingWKAutomaton.isStateless_iff.mp hN).2 ▸ Set.mem_univ _,
            p, s, rfl, this hcons⟩
        intro q₁ q₂ p s hcons
        induction hcons with
        | refl => exact .refl M.init
        | @step _ _ _ x y p' s' hδ _ ih =>
          rcases hδ.2 with ⟨a, ha, rfl, rfl⟩ | ⟨b, hb, rfl, rfl⟩
          · obtain ⟨q', hq'⟩ := hS₁.mem_toFinset.mp ha
            have hq'_eq : q' = M.init := (SensingWKAutomaton.isStateless_iff.mp hN).1 q'
            subst hq'_eq
            exact SensingWKAutomaton.Consumes.step hq' ih
          · obtain ⟨q', hq'⟩ := hS₂.mem_toFinset.mp hb
            have hq'_eq : q' = M.init := (SensingWKAutomaton.isStateless_iff.mp hN).1 q'
            subst hq'_eq
            exact SensingWKAutomaton.Consumes.step hq' ih
    refine ⟨T₁, T₂, ?_⟩
    rw [M.strongLanguage_eq_cyclicInterior, hlang_eq,
      ← (n1StrongAutomaton T₁ T₂).strongLanguage_eq_cyclicInterior,
      (n1StrongAutomaton_spec T₁ T₂).2.2]
  · rintro ⟨T₁, T₂, rfl⟩
    obtain ⟨hN1, -, hstrong⟩ := n1StrongAutomaton_spec T₁ T₂
    exact hstrong ▸ mem_strongWKLanguages_of_finite (n1StrongAutomaton T₁ T₂) hN1

/-! ### Theorem 8 (`main.tex:512-520`): $\mathcal{S}_{N1} \subsetneq \mathcal{S}_{NS}$ -/

/-- **Theorem 8** (`main.tex:512-520`): $\mathcal{S}_{N1} \subsetneq \mathcal{S}_{NS}$. -/
theorem theorem8_strong_N1_ssubset_NS (T : Type u) [Nonempty T] :
    strongWKLanguages T .statelessOneLimited ⊂ strongWKLanguages T .statelessSimple := by
  refine ⟨?_, ?_⟩
  · intro L hL
    obtain ⟨Q, hfin, M, hN1, rfl⟩ := mem_strongWKLanguages_iff.mp hL
    have ⟨hN, h1⟩ := M.satisfies_statelessOneLimited_iff.mp hN1
    exact mem_strongWKLanguages_iff.mpr
      ⟨Q, hfin, M, M.satisfies_statelessSimple_iff.mpr ⟨hN, h1.isSimple⟩, rfl⟩
  · intro hsub
    obtain ⟨a⟩ := ‹Nonempty T›
    obtain ⟨hNS, -, -, hstrong⟩ := evenUnaryAutomaton_spec a
    have hmemNS : evenUnaryLang a ∈ strongWKLanguages T .statelessSimple :=
      hstrong ▸ mem_strongWKLanguages_of_finite (evenUnaryAutomaton a) hNS
    obtain ⟨T₁, T₂, hEq⟩ := theorem7_strong_N1_iff.mp (hsub hmemNS)
    have haa : [a, a] ∈ starOfFinset T₁ + starOfFinset T₂ := by
      rw [← hEq, mem_evenUnaryLang_iff]
      exact ⟨1, rfl⟩
    have ha : [a] ∈ starOfFinset T₁ + starOfFinset T₂ := by
      rw [Language.mem_add, mem_starOfFinset_iff, mem_starOfFinset_iff] at haa ⊢
      rcases haa with h1 | h2
      · exact Or.inl (fun c hc ↦ h1 c (by simpa using hc))
      · exact Or.inr (fun c hc ↦ h2 c (by simpa using hc))
    rw [← hEq, mem_evenUnaryLang_iff] at ha
    rcases ha with ⟨n, hn⟩
    have hlen := congrArg List.length hn
    simp only [List.length_cons, List.length_nil, List.length_replicate] at hlen
    omega

/-! ### Lemma 1 (`prop:s-NS`, `main.tex:522-528`) -/

/-- **Lemma 1** (`prop:s-NS`, `main.tex:522-528`): if a language $L \in \mathcal{S}_{NS}$ contains
a unary word $a^n$, then $L$ contains $(a^n)^*$, i.e., $a^{kn} \in L$ for all
$k \in \mathbb{N}_0$. -/
theorem lemma1_strong_NS_unary_repeat {L : Language T}
    (hL : L ∈ strongWKLanguages T .statelessSimple) {a : T} {n : ℕ}
    (hmem : List.replicate n a ∈ L) :
    ∀ k : ℕ, List.replicate (k * n) a ∈ L := by
  obtain ⟨Q, _, M, hNS, rfl⟩ := mem_strongWKLanguages_iff.mp hL
  have hN : M.IsStateless := (M.satisfies_statelessSimple_iff.mp hNS).1
  have hacc : List.replicate n a ∈ M.language := M.mem_language_of_mem_strongLanguage hmem
  rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes] at hacc
  obtain ⟨qf, -, p, s, hps, hcons⟩ := hacc
  have hqf : qf = M.init := (SensingWKAutomaton.isStateless_iff.mp hN).1 qf
  subst hqf
  have hp_eq : p = List.replicate p.length a := List.eq_replicate_iff.mpr ⟨rfl, fun c hc ↦
    List.eq_of_mem_replicate (by rw [hps]; exact List.mem_append_left s hc)⟩
  have hs_eq : s = List.replicate s.length a := List.eq_replicate_iff.mpr ⟨rfl, fun c hc ↦
    List.eq_of_mem_replicate (by rw [hps]; exact List.mem_append_right p hc)⟩
  have hlen : p.length + s.length = n := by
    have h := congrArg List.length hps
    simp only [List.length_replicate, List.length_append] at h
    exact h.symm
  have hiter : ∀ k : ℕ,
      M.Consumes M.init (List.replicate (k * p.length) a)
        (List.replicate (k * s.length) a) M.init := by
    intro k
    induction k with
    | zero => simpa using SensingWKAutomaton.Consumes.refl (M := M) M.init
    | succ k ih =>
      have hcomb := hcons.trans ih
      have hp' : p ++ List.replicate (k * p.length) a =
          List.replicate ((k + 1) * p.length) a := by
        calc p ++ List.replicate (k * p.length) a
            = List.replicate p.length a ++ List.replicate (k * p.length) a :=
                congrArg (· ++ _) hp_eq
          _ = List.replicate ((k + 1) * p.length) a := by
                rw [← List.replicate_add, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have hs' : List.replicate (k * s.length) a ++ s =
          List.replicate ((k + 1) * s.length) a := by
        calc List.replicate (k * s.length) a ++ s
            = List.replicate (k * s.length) a ++ List.replicate s.length a :=
                congrArg (_ ++ ·) hs_eq
          _ = List.replicate ((k + 1) * s.length) a := by
                rw [← List.replicate_add, Nat.add_mul, Nat.one_mul]
      rw [hp', hs'] at hcomb
      exact hcomb
  intro k
  have hk_lang : List.replicate (k * n) a ∈ M.language := by
    have h1 := hN.isAllFinal.consumes_mem_language (hiter k)
    have hcat : List.replicate (k * p.length) a ++ List.replicate (k * s.length) a =
        List.replicate (k * n) a := by
      rw [← List.replicate_add, ← Nat.mul_add, hlen]
    rwa [hcat] at h1
  rw [M.mem_strongLanguage_iff]
  intro w' hrot
  obtain ⟨r, -, rfl⟩ := List.isRotated_iff_mod.mp hrot
  rw [List.rotate_replicate]
  exact M.mem_language_iff.mp hk_lang

/-- Equivalent Kleene-star phrasing of Lemma 1 (`prop:s-NS`, `main.tex:524`):
$\{a^n\}^* \le L$. -/
theorem lemma1_strong_NS_kstar_le {L : Language T}
    (hL : L ∈ strongWKLanguages T .statelessSimple) {a : T} {n : ℕ}
    (hmem : List.replicate n a ∈ L) :
    ({List.replicate n a} : Language T)∗ ≤ L := by
  intro w hw
  have hw' : w ∈ ({List.replicate n a} : Language T)∗ := hw
  rw [Language.mem_kstar] at hw'
  obtain ⟨l, rfl, hl⟩ := hw'
  clear hw
  have hflat : l.flatten = List.replicate (l.length * n) a := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      have hx : x = List.replicate n a := hl x (by simp)
      rw [List.flatten_cons, hx, ih (fun y hy ↦ hl y (by simp [hy])), ← List.replicate_add]
      congr 1
      simp [Nat.add_mul, Nat.add_comm]
  rw [hflat]
  exact lemma1_strong_NS_unary_repeat hL hmem l.length

/-- Consequence noted in the proof of Lemma 1 (`prop:s-NS`, `main.tex:527`): if
$L \in \mathcal{S}_{NS}$ contains a nonempty unary word $a^n$ ($n > 0$), then $L$ is infinite. -/
theorem lemma1_strong_NS_infinite {L : Language T}
    (hL : L ∈ strongWKLanguages T .statelessSimple) {a : T} {n : ℕ} (hn : 0 < n)
    (hmem : List.replicate n a ∈ L) :
    (L : Set (List T)).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ List.replicate (k * n) a) ?_ ?_
  · intro k₁ k₂ h
    have hlen := congrArg List.length h
    simp only [List.length_replicate] at hlen
    exact Nat.eq_of_mul_eq_mul_right hn hlen
  · intro k
    exact lemma1_strong_NS_unary_repeat hL hmem k

/-! ### Lemma 2 (`prop:sF1`, `main.tex:532-537`) -/

/-- **Lemma 2** (`prop:sF1`, `main.tex:532-537`): if a language $L \in \mathcal{S}_{F1}$ contains a
nonempty word, then $L$ contains a one-letter word. -/
theorem lemma2_strong_F1_exists_singleton {L : Language T}
    (hL : L ∈ strongWKLanguages T .allFinalOneLimited)
    (hne : ∃ w ∈ L, w ≠ []) :
    ∃ a : T, [a] ∈ L := by
  obtain ⟨Q, _, M, hF1, rfl⟩ := mem_strongWKLanguages_iff.mp hL
  have ⟨hF, h1⟩ := M.satisfies_allFinalOneLimited_iff.mp hF1
  obtain ⟨w, hw, hw_ne⟩ := hne
  have hacc : w ∈ M.language := M.mem_language_of_mem_strongLanguage hw
  rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes] at hacc
  obtain ⟨qf, -, p, s, hps, hcons⟩ := hacc
  cases hcons with
  | refl =>
    exact absurd (by simpa using hps) hw_ne
  | @step _ q₂ _ x y p' s' hδ _ =>
    have hxy_lang : x ++ y ∈ M.language := hF.consumes_mem_language (.single hδ)
    rcases SensingWKAutomaton.isOneLimited_iff.mp h1 M.init x y ⟨q₂, hδ⟩ with
      ⟨hx, rfl⟩ | ⟨rfl, hy⟩
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hx
      refine ⟨a, M.mem_strongLanguage_iff.mpr fun w' hrot ↦ ?_⟩
      obtain ⟨k, -, rfl⟩ := List.isRotated_iff_mod.mp hrot
      simpa using M.mem_language_iff.mp hxy_lang
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hy
      refine ⟨a, M.mem_strongLanguage_iff.mpr fun w' hrot ↦ ?_⟩
      obtain ⟨k, -, rfl⟩ := List.isRotated_iff_mod.mp hrot
      simpa using M.mem_language_iff.mp hxy_lang

/-! ### Theorem 9 (`main.tex:539-548`): $\mathcal{S}_{N1} \subsetneq \mathcal{S}_{F1}$ -/

/-- The finite necklace language $\{\lambda, a, b\}$ from Theorem 9 (`main.tex:547`). -/
def thm9WitnessLang (a b : T) : Language T :=
  {w | w = [] ∨ w = [a] ∨ w = [b]}

/-- The 3-state **F1** automaton from Theorem 9 (`main.tex:544-546`) with transitions
`δ(q, a, λ) = {p}` and `δ(q, b, λ) = {r}`. -/
def thm9WitnessAutomaton (a b : T) : SensingWKAutomaton T (Fin 3) where
  init := 0
  accept := Set.univ
  delta q u v :=
    {q' | (q = 0 ∧ q' = 1 ∧ u = [a] ∧ v = []) ∨
          (q = 0 ∧ q' = 2 ∧ u = [b] ∧ v = [])}
  finite_support := by
    refine ((Set.finite_singleton ((0 : Fin 3), [a], [])).union
      (Set.finite_singleton ((0 : Fin 3), [b], []))).subset ?_
    rintro ⟨q, u, v⟩ ⟨q', ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- `thm9WitnessAutomaton a b` is **F1**, accepts `thm9WitnessLang a b` in both ordinary and strong
modes, and `thm9WitnessLang a b ∉ strongWKLanguages T .statelessOneLimited`. -/
theorem thm9WitnessAutomaton_spec (a b : T) :
    (thm9WitnessAutomaton a b).Satisfies .allFinalOneLimited ∧
      (thm9WitnessAutomaton a b).language = thm9WitnessLang a b ∧
      (thm9WitnessAutomaton a b).strongLanguage = thm9WitnessLang a b ∧
      thm9WitnessLang a b ∉ strongWKLanguages T .statelessOneLimited := by
  let M := thm9WitnessAutomaton a b
  have hF1 : M.Satisfies .allFinalOneLimited := by
    rw [SensingWKAutomaton.satisfies_allFinalOneLimited_iff,
      SensingWKAutomaton.isAllFinal_iff, SensingWKAutomaton.isOneLimited_iff]
    refine ⟨rfl, ?_⟩
    rintro q u v ⟨q', ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  have hlang : M.language = thm9WitnessLang a b := by
    ext w
    rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes]
    constructor
    · rintro ⟨qf, -, p, s, rfl, hcons⟩
      cases hcons with
      | refl => exact Or.inl rfl
      | @step _ qb _ x y p' s' hδ hrest =>
        rcases hδ with ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩
        · cases hrest with
          | refl => exact Or.inr (Or.inl rfl)
          | step hδ' _ => rcases hδ' with ⟨h, -⟩ | ⟨h, -⟩ <;> simp at h
        · cases hrest with
          | refl => exact Or.inr (Or.inr rfl)
          | step hδ' _ => rcases hδ' with ⟨h, -⟩ | ⟨h, -⟩ <;> simp at h
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Set.mem_univ _, [], [], rfl, .refl 0⟩
      · exact ⟨1, Set.mem_univ _, [a], [], rfl, .single (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
      · exact ⟨2, Set.mem_univ _, [b], [], rfl, .single (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
  have hneck : IsNecklaceLanguage (thm9WitnessLang a b) := by
    rw [isNecklaceLanguage_iff]
    rintro w w' (rfl | rfl | rfl) hrot
    · obtain ⟨k, -, rfl⟩ := List.isRotated_iff_mod.mp hrot
      exact Or.inl (by simp)
    · obtain ⟨k, -, rfl⟩ := List.isRotated_iff_mod.mp hrot
      exact Or.inr (Or.inl (by simp))
    · obtain ⟨k, -, rfl⟩ := List.isRotated_iff_mod.mp hrot
      exact Or.inr (Or.inr (by simp))
  have hstrong : M.strongLanguage = thm9WitnessLang a b := by
    rw [M.strongLanguage_eq_cyclicInterior, hlang]
    exact isNecklaceLanguage_iff_cyclicInterior_eq.mp hneck
  have hnotN1 : thm9WitnessLang a b ∉ strongWKLanguages T .statelessOneLimited := by
    intro hN1
    obtain ⟨T₁, T₂, hEq⟩ := theorem7_strong_N1_iff.mp hN1
    have ha : [a] ∈ starOfFinset T₁ + starOfFinset T₂ := by
      rw [← hEq]
      exact Or.inr (Or.inl rfl)
    have haa : [a, a] ∈ starOfFinset T₁ + starOfFinset T₂ := by
      rw [Language.mem_add, mem_starOfFinset_iff, mem_starOfFinset_iff] at ha ⊢
      rcases ha with h1 | h2
      · exact Or.inl (fun c hc ↦ h1 c (by simpa using hc))
      · exact Or.inr (fun c hc ↦ h2 c (by simpa using hc))
    rw [← hEq] at haa
    rcases haa with h | h | h <;> simp at h
  exact ⟨hF1, hlang, hstrong, hnotN1⟩

/-- **Theorem 9** (`main.tex:539-548`): $\mathcal{S}_{N1} \subsetneq \mathcal{S}_{F1}$. -/
theorem theorem9_strong_N1_ssubset_F1 (T : Type u) [Nonempty T] :
    strongWKLanguages T .statelessOneLimited ⊂ strongWKLanguages T .allFinalOneLimited := by
  refine ⟨?_, ?_⟩
  · intro L hL
    obtain ⟨Q, hfin, M, hN1, rfl⟩ := mem_strongWKLanguages_iff.mp hL
    have ⟨hN, h1⟩ := M.satisfies_statelessOneLimited_iff.mp hN1
    exact mem_strongWKLanguages_iff.mpr
      ⟨Q, hfin, M, M.satisfies_allFinalOneLimited_iff.mpr ⟨hN.isAllFinal, h1⟩, rfl⟩
  · intro hsub
    obtain ⟨a⟩ := ‹Nonempty T›
    obtain ⟨hF1, -, hstrong, hnotN1⟩ := thm9WitnessAutomaton_spec a a
    have hmemF1 : thm9WitnessLang a a ∈ strongWKLanguages T .allFinalOneLimited :=
      hstrong ▸ mem_strongWKLanguages_of_finite (thm9WitnessAutomaton a a) hF1
    exact hnotN1 (hsub hmemF1)

/-! ### Theorem 10 (`main.tex:550-561`): $\mathcal{S}_{F1} \subsetneq \mathcal{S}_{FS}$ and
$\mathcal{S}_{NS} \subsetneq \mathcal{S}_{FS}$ -/

/-- The finite necklace language $\{\lambda, aa, ab, ba\}$ from Theorem 10 (`main.tex:560`). -/
def thm10WitnessLang (a b : T) : Language T :=
  {w | w = [] ∨ w = [a, a] ∨ w = [a, b] ∨ w = [b, a]}

/-- The 2-state **FS** automaton from Theorem 10 (`main.tex:557-559`) with transitions
`δ(q, aa, λ) = δ(q, ab, λ) = δ(q, ba, λ) = {p}`. -/
def thm10WitnessAutomaton (a b : T) : SensingWKAutomaton T Bool where
  init := false
  accept := Set.univ
  delta q u v :=
    {q' | q = false ∧ q' = true ∧ (u = [a, a] ∨ u = [a, b] ∨ u = [b, a]) ∧ v = []}
  finite_support := by
    refine (((Set.finite_singleton (false, [a, a], [])).union
      (Set.finite_singleton (false, [a, b], []))).union
      (Set.finite_singleton (false, [b, a], []))).subset ?_
    rintro ⟨q, u, v⟩ ⟨q', rfl, -, rfl | rfl | rfl, rfl⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl

/-- `thm10WitnessAutomaton a b` is **FS**, accepts `thm10WitnessLang a b` in both ordinary and
strong modes, and `thm10WitnessLang a b` lies outside both $\mathcal{S}_{F1}$ and
$\mathcal{S}_{NS}$. -/
theorem thm10WitnessAutomaton_spec (a b : T) :
    (thm10WitnessAutomaton a b).Satisfies .allFinalSimple ∧
      (thm10WitnessAutomaton a b).language = thm10WitnessLang a b ∧
      (thm10WitnessAutomaton a b).strongLanguage = thm10WitnessLang a b ∧
      thm10WitnessLang a b ∉ strongWKLanguages T .allFinalOneLimited ∧
      thm10WitnessLang a b ∉ strongWKLanguages T .statelessSimple := by
  let M := thm10WitnessAutomaton a b
  have hFS : M.Satisfies .allFinalSimple := by
    rw [SensingWKAutomaton.satisfies_allFinalSimple_iff,
      SensingWKAutomaton.isAllFinal_iff, SensingWKAutomaton.isSimple_iff]
    refine ⟨rfl, ?_⟩
    rintro q u v ⟨q', -, -, -, rfl⟩
    exact Or.inr rfl
  have hlang : M.language = thm10WitnessLang a b := by
    ext w
    rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes]
    constructor
    · rintro ⟨qf, -, p, s, rfl, hcons⟩
      cases hcons with
      | refl => exact Or.inl rfl
      | @step _ qb _ x y p' s' hδ hrest =>
        rcases hδ with ⟨-, rfl, rfl | rfl | rfl, rfl⟩
        · cases hrest with
          | refl => exact Or.inr (Or.inl rfl)
          | step hδ' _ => exact absurd hδ'.1 (by decide)
        · cases hrest with
          | refl => exact Or.inr (Or.inr (Or.inl rfl))
          | step hδ' _ => exact absurd hδ'.1 (by decide)
        · cases hrest with
          | refl => exact Or.inr (Or.inr (Or.inr rfl))
          | step hδ' _ => exact absurd hδ'.1 (by decide)
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨false, Set.mem_univ _, [], [], rfl, .refl false⟩
      · exact ⟨true, Set.mem_univ _, [a, a], [], rfl,
          .single ⟨rfl, rfl, Or.inl rfl, rfl⟩⟩
      · exact ⟨true, Set.mem_univ _, [a, b], [], rfl,
          .single ⟨rfl, rfl, Or.inr (Or.inl rfl), rfl⟩⟩
      · exact ⟨true, Set.mem_univ _, [b, a], [], rfl,
          .single ⟨rfl, rfl, Or.inr (Or.inr rfl), rfl⟩⟩
  have hneck : IsNecklaceLanguage (thm10WitnessLang a b) := by
    rw [isNecklaceLanguage_iff]
    rintro w w' (rfl | rfl | rfl | rfl) hrot
    · obtain ⟨k, -, rfl⟩ := List.isRotated_iff_mod.mp hrot
      exact Or.inl (by simp)
    · obtain ⟨k, -, rfl⟩ := List.isRotated_iff_mod.mp hrot
      exact Or.inr (Or.inl (List.rotate_replicate a 2 k))
    · obtain ⟨k, hk, rfl⟩ := List.isRotated_iff_mod.mp hrot
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by simp at hk; omega
      rcases hk' with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (by simp [List.rotate_cons_succ])))
      · exact Or.inr (Or.inr (Or.inl (by simp [List.rotate_cons_succ])))
    · obtain ⟨k, hk, rfl⟩ := List.isRotated_iff_mod.mp hrot
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by simp at hk; omega
      rcases hk' with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl (by simp [List.rotate_cons_succ])))
      · exact Or.inr (Or.inr (Or.inr (by simp [List.rotate_cons_succ])))
  have hstrong : M.strongLanguage = thm10WitnessLang a b := by
    rw [M.strongLanguage_eq_cyclicInterior, hlang]
    exact isNecklaceLanguage_iff_cyclicInterior_eq.mp hneck
  have hnotF1 : thm10WitnessLang a b ∉ strongWKLanguages T .allFinalOneLimited := by
    intro hF1
    obtain ⟨c, hc⟩ := lemma2_strong_F1_exists_singleton hF1
      ⟨[a, a], Or.inr (Or.inl rfl), by simp⟩
    rcases hc with h | h | h | h <;> simp at h
  have hnotNS : thm10WitnessLang a b ∉ strongWKLanguages T .statelessSimple := by
    intro hNS
    have h4 := lemma1_strong_NS_unary_repeat hNS
      (show List.replicate 2 a ∈ thm10WitnessLang a b from Or.inr (Or.inl rfl)) 2
    rcases h4 with h | h | h | h <;> simp at h
  exact ⟨hFS, hlang, hstrong, hnotF1, hnotNS⟩

/-- **Theorem 10, Part 1** (`main.tex:550-561`):
$\mathcal{S}_{F1} \subsetneq \mathcal{S}_{FS}$. -/
theorem theorem10_strong_F1_ssubset_FS (T : Type u) [Nonempty T] :
    strongWKLanguages T .allFinalOneLimited ⊂ strongWKLanguages T .allFinalSimple := by
  refine ⟨?_, ?_⟩
  · intro L hL
    obtain ⟨Q, hfin, M, hF1, rfl⟩ := mem_strongWKLanguages_iff.mp hL
    have ⟨hF, h1⟩ := M.satisfies_allFinalOneLimited_iff.mp hF1
    exact mem_strongWKLanguages_iff.mpr
      ⟨Q, hfin, M, M.satisfies_allFinalSimple_iff.mpr ⟨hF, h1.isSimple⟩, rfl⟩
  · intro hsub
    obtain ⟨a⟩ := ‹Nonempty T›
    obtain ⟨hFS, -, hstrong, hnotF1, -⟩ := thm10WitnessAutomaton_spec a a
    have hmemFS : thm10WitnessLang a a ∈ strongWKLanguages T .allFinalSimple :=
      hstrong ▸ mem_strongWKLanguages_of_finite (thm10WitnessAutomaton a a) hFS
    exact hnotF1 (hsub hmemFS)

/-- **Theorem 10, Part 2** (`main.tex:550-561`):
$\mathcal{S}_{NS} \subsetneq \mathcal{S}_{FS}$. -/
theorem theorem10_strong_NS_ssubset_FS (T : Type u) [Nonempty T] :
    strongWKLanguages T .statelessSimple ⊂ strongWKLanguages T .allFinalSimple := by
  refine ⟨?_, ?_⟩
  · intro L hL
    obtain ⟨Q, hfin, M, hNS, rfl⟩ := mem_strongWKLanguages_iff.mp hL
    have ⟨hN, hS⟩ := M.satisfies_statelessSimple_iff.mp hNS
    exact mem_strongWKLanguages_iff.mpr
      ⟨Q, hfin, M, M.satisfies_allFinalSimple_iff.mpr ⟨hN.isAllFinal, hS⟩, rfl⟩
  · intro hsub
    obtain ⟨a⟩ := ‹Nonempty T›
    obtain ⟨hFS, -, hstrong, -, hnotNS⟩ := thm10WitnessAutomaton_spec a a
    have hmemFS : thm10WitnessLang a a ∈ strongWKLanguages T .allFinalSimple :=
      hstrong ▸ mem_strongWKLanguages_of_finite (thm10WitnessAutomaton a a) hFS
    exact hnotNS (hsub hmemFS)

end Papers.arxiv_2409_06976
