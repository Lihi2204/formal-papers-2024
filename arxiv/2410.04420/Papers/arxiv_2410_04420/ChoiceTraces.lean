module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharat Adsul, Nehul Jain,
   "Non-deterministic asynchronous automata games and their undecidability", arXiv:2410.04420,
   https://arxiv.org/abs/2410.04420. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2410_04420.AsynGame

import Mathlib.Tactic.Basic

/-!
# Choice-Interleaved Mazurkiewicz Traces for `Asyn < ATS`

Trace-level infrastructure for the `Asyn < ATS` construction (`main.tex:747-778`) of Bharat Adsul
and Nehul Jain, "Non-deterministic asynchronous automata games and their undecidability"
(`arXiv:2410.04420`).

## Main definitions

* `Papers.arxiv_2410_04420.ChoiceAct`, `choiceAlpha`: extended distributed alphabet
  `Π = Σ ⊕ P` with `loc(c_i) = {i}` (`main.tex:756-760`).
* `Papers.arxiv_2410_04420.AugState`, `baseState`: pure and augmented local states
  `Q_i = S_i ⊕ (S_i × Set Σ)` (`main.tex:751-754`).
* `Papers.arxiv_2410_04420.eraseTrace`, `liftTrace`, `WellAlternating`, `EndsInChoice`,
  `fullLiftIdeal`, `eraseIdeal`: trace homomorphisms and play correspondence between `Tr*(Σ̃)`
  and `Tr*(Π̃)` (`main.tex:774`).

## Main results

* `Papers.arxiv_2410_04420.eraseTrace_liftTrace`: `eraseTrace (liftTrace t) = t`.
* `Papers.arxiv_2410_04420.view_of_wellAlternating_not_endsInChoice`: causal-view lifting
  `↓ⁱ(u') = liftTrace (↓ⁱ(eraseTrace u'))` whenever `u'` is well-alternating and not ending
  in `c_i`.
* `Papers.arxiv_2410_04420.eraseIdeal_fullLiftIdeal`: `eraseIdeal (fullLiftIdeal T) = T`.
-/

public section

namespace Papers.arxiv_2410_04420

universe u v w

/-! ### Extended Alphabet `Π = Σ ⊕ P` and Augmented States `Q_i = S_i ⊕ (S_i × Set Σ)` -/

/-- Extended action alphabet `Π = Σ ⊕ P`: `inl a` is a regular action `a ∈ Σ`, and `inr i` is
the local choice action `c_i` of process `i ∈ P` (`main.tex:756-760`). -/
abbrev ChoiceAct (P : Type u) (Act : Type v) : Type (max u v) :=
  Act ⊕ P

/-- Distributed alphabet `Π̃` over `P` with `loc(inl a) = loc(a)` and `loc(inr i) = {i}`
(`main.tex:760`). -/
@[expose] def choiceAlpha {P : Type u} {Act : Type v} (L : DistAlphabet P Act) :
    DistAlphabet P (ChoiceAct P Act) where
  loc
    | .inl a => L.loc a
    | .inr i => {i}
  loc_nonempty
    | .inl a => L.loc_nonempty a
    | .inr i => ⟨i, Set.mem_singleton i⟩

/-- Augmented local states `Q_i = S_i ⊕ (S_i × Set Σ)` (`main.tex:751-754`): `inl s` is a pure
state and `inr (s, X)` is an augmented state storing the chosen action set `X ⊆ Σ_i`. -/
abbrev AugState (S : Type w) (Act : Type v) : Type (max v w) :=
  S ⊕ (S × Set Act)

/-- Underlying pure local state extracted from an augmented state. -/
def baseState {S : Type w} {Act : Type v} : AugState S Act → S
  | .inl s => s
  | .inr (s, _) => s

@[simp]
theorem baseState_inl {S : Type w} {Act : Type v} (s : S) :
    baseState (Act := Act) (.inl s) = s := by
  rfl

@[simp]
theorem baseState_inr {S : Type w} {Act : Type v} (s : S) (X : Set Act) :
    baseState (.inr (s, X)) = s := by
  rfl

/-- Exact action count of `choiceAlpha L`: `|Π| = |Σ| + |P|` (`main.tex:734`). -/
theorem card_choiceAct (P : Type u) (Act : Type v) [Fintype P] [Fintype Act] :
    Fintype.card (ChoiceAct P Act) = Fintype.card Act + Fintype.card P :=
  Fintype.card_sum

/-! ### Erasure and Interleaving on Words and Finite Traces -/

section EraseAndAlt

variable {P : Type u} {Act : Type v} {L : DistAlphabet P Act}

/-- Erase all choice actions `inr i` from a word over `Π = Σ ⊕ P`. -/
def eraseWord : List (ChoiceAct P Act) → List Act
  | [] => []
  | .inl a :: w => a :: eraseWord w
  | .inr _ :: w => eraseWord w

@[simp]
theorem eraseWord_nil : eraseWord (P := P) (Act := Act) [] = [] := by
  rfl

@[simp]
theorem eraseWord_cons_inl (a : Act) (w : List (ChoiceAct P Act)) :
    eraseWord (.inl a :: w) = a :: eraseWord w := by
  rfl

@[simp]
theorem eraseWord_cons_inr (i : P) (w : List (ChoiceAct P Act)) :
    eraseWord (.inr i :: w) = eraseWord w := by
  rfl

@[simp]
theorem eraseWord_append (w₁ w₂ : List (ChoiceAct P Act)) :
    eraseWord (w₁ ++ w₂) = eraseWord w₁ ++ eraseWord w₂ := by
  induction w₁ with
  | nil => rfl
  | cons x w₁ ih =>
    cases x with
    | inl a => simp only [List.cons_append, eraseWord_cons_inl, ih]
    | inr i => simp only [List.cons_append, eraseWord_cons_inr, ih]

private theorem eraseWord_swap (u v : List (ChoiceAct P Act)) {x y : ChoiceAct P Act}
    (hxy : (choiceAlpha L).Indep x y) :
    FinTrace.ofList (L := L) (eraseWord (u ++ x :: y :: v)) =
      FinTrace.ofList (L := L) (eraseWord (u ++ y :: x :: v)) := by
  simp only [eraseWord_append]
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      simp only [eraseWord_cons_inl, FinTrace.ofList_append, FinTrace.ofList_cons]
      have hab : L.Indep a b :=
        (L.indep_iff a b).2 (((choiceAlpha L).indep_iff (.inl a) (.inl b)).1 hxy)
      rw [← mul_assoc (FinTrace.of a), FinTrace.of_mul_of_comm hab, mul_assoc]
    | inr j =>
      simp only [eraseWord_cons_inl, eraseWord_cons_inr]
  | inr i =>
    cases y with
    | inl b => simp only [eraseWord_cons_inl, eraseWord_cons_inr]
    | inr j => simp only [eraseWord_cons_inr]

/-- Erasure homomorphism `eraseTrace : Tr*(Π̃) → Tr*(Σ̃)` removing all choice actions `c_i`. -/
def eraseTrace (u' : FinTrace (choiceAlpha L)) : FinTrace L :=
  FinTrace.liftOnSwap (fun w => FinTrace.ofList (L := L) (eraseWord w))
    (fun u v _ _ hxy => eraseWord_swap u v hxy) u'

@[simp]
theorem eraseTrace_ofList (w : List (ChoiceAct P Act)) :
    eraseTrace (L := L) (FinTrace.ofList w) = FinTrace.ofList (eraseWord w) := by
  rw [eraseTrace, FinTrace.liftOnSwap_ofList]

@[simp]
theorem eraseTrace_one : eraseTrace (L := L) 1 = 1 := by
  rw [← FinTrace.ofList_nil, eraseTrace_ofList, eraseWord_nil, FinTrace.ofList_nil]

@[simp]
theorem eraseTrace_mul (u' v' : FinTrace (choiceAlpha L)) :
    eraseTrace (u' * v') = eraseTrace u' * eraseTrace v' := by
  obtain ⟨w₁, rfl⟩ := FinTrace.exists_ofList u'
  obtain ⟨w₂, rfl⟩ := FinTrace.exists_ofList v'
  rw [← FinTrace.ofList_append, eraseTrace_ofList, eraseTrace_ofList, eraseTrace_ofList,
    eraseWord_append, FinTrace.ofList_append]

@[simp]
theorem eraseTrace_of_inl (a : Act) :
    eraseTrace (L := L) (FinTrace.of (.inl a)) = FinTrace.of a := by
  rw [← FinTrace.ofList_singleton, eraseTrace_ofList, eraseWord_cons_inl, eraseWord_nil,
    FinTrace.ofList_singleton]

@[simp]
theorem eraseTrace_of_inr (i : P) :
    eraseTrace (L := L) (FinTrace.of (.inr i)) = 1 := by
  rw [← FinTrace.ofList_singleton, eraseTrace_ofList, eraseWord_cons_inr, eraseWord_nil,
    FinTrace.ofList_nil]

theorem proj_eraseTrace (i : P) (u' : FinTrace (choiceAlpha L)) :
    FinTrace.proj i (eraseTrace u') = eraseWord (FinTrace.proj i u') := by
  obtain ⟨w, rfl⟩ := FinTrace.exists_ofList u'
  rw [eraseTrace_ofList, FinTrace.proj_ofList, FinTrace.proj_ofList]
  induction w with
  | nil => rw [eraseWord_nil, FinTrace.projList_nil, FinTrace.projList_nil, eraseWord_nil]
  | cons x w ih =>
    cases x with
    | inl a =>
      rw [eraseWord_cons_inl]
      by_cases hia : i ∈ L.loc a
      · have hia' : i ∈ (choiceAlpha L).loc (.inl a) := hia
        rw [FinTrace.projList_cons_mem hia, FinTrace.projList_cons_mem hia',
          eraseWord_cons_inl, ih]
      · have hia' : i ∉ (choiceAlpha L).loc (.inl a) := hia
        rw [FinTrace.projList_cons_not_mem hia, FinTrace.projList_cons_not_mem hia', ih]
    | inr j =>
      rw [eraseWord_cons_inr]
      by_cases hij : i = j
      · subst hij
        rw [FinTrace.projList_cons_mem (Set.mem_singleton i), eraseWord_cons_inr, ih]
      · rw [FinTrace.projList_cons_not_mem (show i ∉ (choiceAlpha L).loc (.inr j) from hij), ih]

theorem eraseTrace_mono {u' v' : FinTrace (choiceAlpha L)} (h : u' ≤ v') :
    eraseTrace u' ≤ eraseTrace v' := by
  obtain ⟨r', rfl⟩ := h
  rw [eraseTrace_mul]
  exact FinTrace.le_mul_right _ _

/-- Interleave one `inr i` choice action immediately before each regular action in `l`. -/
def interleaveChoice (i : P) : List Act → List (ChoiceAct P Act)
  | [] => []
  | a :: l => .inr i :: .inl a :: interleaveChoice i l

@[simp]
theorem interleaveChoice_nil (i : P) : interleaveChoice (Act := Act) i [] = [] := by
  rfl

@[simp]
theorem interleaveChoice_cons (i : P) (a : Act) (l : List Act) :
    interleaveChoice i (a :: l) = .inr i :: .inl a :: interleaveChoice i l := by
  rfl

@[simp]
theorem interleaveChoice_append (i : P) (l₁ l₂ : List Act) :
    interleaveChoice i (l₁ ++ l₂) = interleaveChoice i l₁ ++ interleaveChoice i l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a l₁ ih => simp only [List.cons_append, interleaveChoice_cons, ih]

@[simp]
theorem eraseWord_interleaveChoice (i : P) (l : List Act) :
    eraseWord (interleaveChoice i l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [interleaveChoice_cons, eraseWord_cons_inr, eraseWord_cons_inl, ih]

theorem interleaveChoice_prefix_of_prefix {i : P} {l₁ l₂ : List Act} (h : l₁ <+: l₂) :
    interleaveChoice i l₁ <+: interleaveChoice i l₂ := by
  obtain ⟨r, rfl⟩ := h
  rw [interleaveChoice_append]
  exact List.prefix_append _ _

theorem interleaveChoice_snoc_prefix_of_prefix {i : P} {l₁ l₂ : List Act} (h : l₁ <+: l₂) :
    interleaveChoice i l₁ ++ [.inr i] <+: interleaveChoice i l₂ ++ [.inr i] := by
  obtain ⟨r, rfl⟩ := h
  rw [interleaveChoice_append]
  cases r with
  | nil =>
    rw [interleaveChoice_nil, List.append_nil]
  | cons b r' =>
    refine ⟨.inl b :: interleaveChoice i r' ++ [.inr i], ?_⟩
    simp only [interleaveChoice_cons, List.append_assoc, List.cons_append, List.nil_append]

/-- A finite trace `u' : Tr*(Π̃)` is well-alternating iff on every process `i`, its projection
strictly alternates `c_i, a_1, c_i, a_2, ...` starting with `c_i`. -/
def WellAlternating (u' : FinTrace (choiceAlpha L)) : Prop :=
  ∀ i : P,
    FinTrace.proj i u' = interleaveChoice i (FinTrace.proj i (eraseTrace u')) ∨
    FinTrace.proj i u' = interleaveChoice i (FinTrace.proj i (eraseTrace u')) ++ [.inr i]

theorem wellAlternating_iff (u' : FinTrace (choiceAlpha L)) :
    WellAlternating u' ↔
      ∀ i : P,
        FinTrace.proj i u' = interleaveChoice i (FinTrace.proj i (eraseTrace u')) ∨
        FinTrace.proj i u' = interleaveChoice i (FinTrace.proj i (eraseTrace u')) ++ [.inr i] :=
  Iff.rfl

/-- Process `i` currently ends with a trailing choice action `c_i` in `u'` (meaning process `i`
is in an augmented state `(s_i, X_i)`). -/
def EndsInChoice (i : P) (u' : FinTrace (choiceAlpha L)) : Prop :=
  FinTrace.proj i u' = interleaveChoice i (FinTrace.proj i (eraseTrace u')) ++ [.inr i]

theorem endsInChoice_iff (i : P) (u' : FinTrace (choiceAlpha L)) :
    EndsInChoice i u' ↔
      FinTrace.proj i u' = interleaveChoice i (FinTrace.proj i (eraseTrace u')) ++ [.inr i] :=
  Iff.rfl

theorem not_endsInChoice_iff {u' : FinTrace (choiceAlpha L)} (hw : WellAlternating u') (i : P) :
    ¬ EndsInChoice i u' ↔
      FinTrace.proj i u' = interleaveChoice i (FinTrace.proj i (eraseTrace u')) := by
  rcases hw i with heven | hodd
  · constructor
    · intro _; exact heven
    · intro _ h
      have h' : FinTrace.proj i u' =
          interleaveChoice i (FinTrace.proj i (eraseTrace u')) ++ [.inr i] := h
      rw [heven] at h'
      have hlen := congrArg List.length h'
      simp only [List.length_append, List.length_singleton] at hlen
      omega
  · constructor
    · intro hne; exact absurd hodd hne
    · intro heven
      rw [heven] at hodd
      have hlen := congrArg List.length hodd
      simp only [List.length_append, List.length_singleton] at hlen
      omega

theorem wellAlternating_one : WellAlternating (L := L) 1 := by
  intro i
  left
  simp only [FinTrace.proj_one, eraseTrace_one, interleaveChoice_nil]

private theorem prefix_of_interleave_cases {i : P} {p : List (ChoiceAct P Act)} :
    ∀ {l : List Act}, p <+: interleaveChoice i l →
      p = interleaveChoice i (eraseWord p) ∨ p = interleaveChoice i (eraseWord p) ++ [.inr i]
  | [], h => by
    have hp := List.prefix_nil.1 h
    subst hp
    exact Or.inl rfl
  | a :: l, h => by
    cases p with
    | nil => exact Or.inl rfl
    | cons x p' =>
      rcases List.cons_prefix_cons.1 h with ⟨rfl, hp'⟩
      cases p' with
      | nil => exact Or.inr rfl
      | cons y p'' =>
        rcases List.cons_prefix_cons.1 hp' with ⟨rfl, hp''⟩
        rcases prefix_of_interleave_cases hp'' with heven | hodd
        · left
          simp only [eraseWord_cons_inr, eraseWord_cons_inl, interleaveChoice_cons]
          exact congrArg (.inr i :: .inl a :: ·) heven
        · right
          simp only [eraseWord_cons_inr, eraseWord_cons_inl, interleaveChoice_cons,
            List.cons_append]
          exact congrArg (.inr i :: .inl a :: ·) hodd

private theorem prefix_of_interleave_snoc_cases {i : P} {p : List (ChoiceAct P Act)} {l : List Act}
    (h : p <+: interleaveChoice i l ++ [.inr i]) :
    p = interleaveChoice i (eraseWord p) ∨ p = interleaveChoice i (eraseWord p) ++ [.inr i] := by
  obtain ⟨r, hr⟩ := h
  cases r using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at hr
    subst hr
    right
    rw [eraseWord_append, eraseWord_interleaveChoice, eraseWord_cons_inr, eraseWord_nil,
      List.append_nil]
  | append_singleton r' z =>
    rw [← List.append_assoc] at hr
    have h1 := List.append_inj_left' hr rfl
    exact prefix_of_interleave_cases ⟨r', h1⟩

/-- `WellAlternating` is downward-closed under the trace prefix order. -/
theorem wellAlternating_down_closed {u' v' : FinTrace (choiceAlpha L)}
    (hv : WellAlternating v') (huv : u' ≤ v') : WellAlternating u' := by
  intro i
  have hproj : FinTrace.proj i u' <+: FinTrace.proj i v' := FinTrace.le_iff_proj.1 huv i
  rw [proj_eraseTrace]
  rcases hv i with heven | hodd
  · rw [heven] at hproj
    exact prefix_of_interleave_cases hproj
  · rw [hodd] at hproj
    exact prefix_of_interleave_snoc_cases hproj

theorem wellAlternating_mul_inr_iff {u' : FinTrace (choiceAlpha L)}
    (hw : WellAlternating u') (i : P) :
    WellAlternating (u' * FinTrace.of (.inr i)) ↔ ¬ EndsInChoice i u' := by
  constructor
  · intro hmul hodd
    have hodd' : FinTrace.proj i u' =
        interleaveChoice i (FinTrace.proj i (eraseTrace u')) ++ [.inr i] := hodd
    have hproj : FinTrace.proj i (u' * FinTrace.of (.inr i)) =
        interleaveChoice i (FinTrace.proj i (eraseTrace u')) ++ [.inr i, .inr i] := by
      rw [FinTrace.proj_mul, FinTrace.proj_of_mem (Set.mem_singleton i), hodd', List.append_assoc]
      rfl
    have he := hmul i
    rw [eraseTrace_mul, eraseTrace_of_inr, mul_one, hproj] at he
    rcases he with h1 | h2
    · have hlen := congrArg List.length h1
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
    · have hlen := congrArg List.length h2
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
  · intro hnot j
    rw [eraseTrace_mul, eraseTrace_of_inr, mul_one]
    by_cases hji : j = i
    · subst hji
      right
      rw [FinTrace.proj_mul, FinTrace.proj_of_mem (Set.mem_singleton j),
        (not_endsInChoice_iff hw j).1 hnot]
    · rw [FinTrace.proj_mul,
        FinTrace.proj_of_not_mem (show j ∉ (choiceAlpha L).loc (.inr i) from hji),
        List.append_nil]
      exact hw j

theorem wellAlternating_mul_inl_iff {u' : FinTrace (choiceAlpha L)}
    (hw : WellAlternating u') (a : Act) :
    WellAlternating (u' * FinTrace.of (.inl a)) ↔ ∀ i : P, i ∈ L.loc a → EndsInChoice i u' := by
  constructor
  · intro hmul i hi
    by_contra hnot
    have heven := (not_endsInChoice_iff hw i).1 hnot
    have hproj : FinTrace.proj i (u' * FinTrace.of (.inl a)) =
        interleaveChoice i (FinTrace.proj i (eraseTrace u')) ++ [.inl a] := by
      rw [FinTrace.proj_mul, FinTrace.proj_of_mem (show i ∈ (choiceAlpha L).loc (.inl a) from hi),
        heven]
    have hstep := hmul i
    rw [hproj, eraseTrace_mul, eraseTrace_of_inl, FinTrace.proj_mul, FinTrace.proj_of_mem hi,
      interleaveChoice_append, interleaveChoice_cons, interleaveChoice_nil] at hstep
    rcases hstep with h1 | h2
    · have hlen := congrArg List.length h1
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
    · have hlen := congrArg List.length h2
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
  · intro hall j
    rw [eraseTrace_mul, eraseTrace_of_inl]
    by_cases hja : j ∈ L.loc a
    · left
      have hodd' : FinTrace.proj j u' =
          interleaveChoice j (FinTrace.proj j (eraseTrace u')) ++ [.inr j] := hall j hja
      rw [FinTrace.proj_mul, FinTrace.proj_of_mem (show j ∈ (choiceAlpha L).loc (.inl a) from hja),
        hodd', FinTrace.proj_mul, FinTrace.proj_of_mem hja, interleaveChoice_append,
        interleaveChoice_cons, interleaveChoice_nil, List.append_assoc]
      rfl
    · rw [FinTrace.proj_mul,
        FinTrace.proj_of_not_mem (show j ∉ (choiceAlpha L).loc (.inl a) from hja),
        List.append_nil, FinTrace.proj_mul, FinTrace.proj_of_not_mem hja, List.append_nil]
      exact hw j

private theorem projList_map_inr_mem {i : P} :
    ∀ {l : List P}, l.Nodup → i ∈ l →
      FinTrace.projList (choiceAlpha L) i (l.map Sum.inr) = [.inr i]
  | [], _, h => by simp at h
  | p :: l, hnd, hmem => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons]
    by_cases hip : i = p
    · subst hip
      rw [FinTrace.projList_cons_mem (Set.mem_singleton i)]
      congr 1
      have hnil : ∀ {l' : List P}, i ∉ l' →
          FinTrace.projList (choiceAlpha L) i (l'.map Sum.inr) = [] := by
        intro l'
        induction l' with
        | nil => intro _; exact FinTrace.projList_nil i
        | cons q l' ih =>
          intro hni
          have hiq : i ≠ q := fun h => hni (h ▸ List.mem_cons_self)
          rw [List.map_cons,
            FinTrace.projList_cons_not_mem (show i ∉ (choiceAlpha L).loc (.inr q) from hiq)]
          exact ih fun h => hni (List.mem_cons_of_mem q h)
      exact hnil hnd.1
    · rw [FinTrace.projList_cons_not_mem (show i ∉ (choiceAlpha L).loc (.inr p) from hip)]
      rcases List.mem_cons.1 hmem with rfl | hm
      · exact absurd rfl hip
      · exact projList_map_inr_mem hnd.2 hm

private theorem projList_map_inr_not_mem {i : P} :
    ∀ {l : List P}, i ∉ l →
      FinTrace.projList (choiceAlpha L) i (l.map Sum.inr) = []
  | [], _ => FinTrace.projList_nil i
  | p :: l, hni => by
    have hip : i ≠ p := fun h => hni (h ▸ List.mem_cons_self)
    rw [List.map_cons,
      FinTrace.projList_cons_not_mem (show i ∉ (choiceAlpha L).loc (.inr p) from hip)]
    exact projList_map_inr_not_mem fun h => hni (List.mem_cons_of_mem p h)

end EraseAndAlt

/-! ### Lifting Homomorphism `liftTrace` and Play Correspondence (Finite `P`) -/

section FiniteProcs

variable {P : Type u} {Act : Type v} {L : DistAlphabet P Act} [Fintype P]

/-- Product of pairwise-independent choice actions `{c_i | i ∈ S}` in a fixed order. -/
noncomputable def choiceBlock (L : DistAlphabet P Act) (S : Set P) : FinTrace (choiceAlpha L) := by
  classical
  exact FinTrace.ofList ((Finset.univ.toList.filter (fun p : P => decide (p ∈ S))).map Sum.inr)

theorem proj_choiceBlock_mem (S : Set P) {i : P} (hi : i ∈ S) :
    FinTrace.proj i (choiceBlock L S) = [.inr i] := by
  classical
  rw [choiceBlock, FinTrace.proj_ofList]
  have hnd : (Finset.univ.toList.filter (fun p : P => decide (p ∈ S))).Nodup :=
    (Finset.nodup_toList Finset.univ).filter _
  have hmem : i ∈ Finset.univ.toList.filter (fun p : P => decide (p ∈ S)) :=
    List.mem_filter.2 ⟨Finset.mem_toList.2 (Finset.mem_univ i), decide_eq_true hi⟩
  exact projList_map_inr_mem hnd hmem

theorem proj_choiceBlock_not_mem (S : Set P) {i : P} (hi : i ∉ S) :
    FinTrace.proj i (choiceBlock L S) = [] := by
  classical
  rw [choiceBlock, FinTrace.proj_ofList]
  have hni : i ∉ Finset.univ.toList.filter (fun p : P => decide (p ∈ S)) := by
    intro h
    exact hi (of_decide_eq_true (List.mem_filter.1 h).2)
  exact projList_map_inr_not_mem hni

theorem eraseTrace_choiceBlock (S : Set P) : eraseTrace (choiceBlock L S) = 1 := by
  rw [FinTrace.eq_iff_proj]
  intro i
  rw [proj_eraseTrace, FinTrace.proj_one]
  by_cases hi : i ∈ S
  · rw [proj_choiceBlock_mem S hi, eraseWord_cons_inr, eraseWord_nil]
  · rw [proj_choiceBlock_not_mem S hi, eraseWord_nil]

/-- Lift a single regular action `a ∈ Σ` to `c_{loc(a)} · a` (`main.tex:774`). -/
noncomputable def liftAct (L : DistAlphabet P Act) (a : Act) : FinTrace (choiceAlpha L) :=
  choiceBlock L (L.loc a) * FinTrace.of (.inl a)

theorem proj_liftAct_mem {i : P} {a : Act} (hi : i ∈ L.loc a) :
    FinTrace.proj i (liftAct L a) = [.inr i, .inl a] := by
  rw [liftAct, FinTrace.proj_mul, proj_choiceBlock_mem (L.loc a) hi,
    FinTrace.proj_of_mem (show i ∈ (choiceAlpha L).loc (.inl a) from hi)]
  rfl

theorem proj_liftAct_not_mem {i : P} {a : Act} (hi : i ∉ L.loc a) :
    FinTrace.proj i (liftAct L a) = [] := by
  rw [liftAct, FinTrace.proj_mul, proj_choiceBlock_not_mem (L.loc a) hi,
    FinTrace.proj_of_not_mem (show i ∉ (choiceAlpha L).loc (.inl a) from hi), List.append_nil]

theorem liftAct_comm {a b : Act} (hab : L.Indep a b) :
    liftAct L a * liftAct L b = liftAct L b * liftAct L a := by
  rw [FinTrace.eq_iff_proj]
  intro i
  rw [FinTrace.proj_mul, FinTrace.proj_mul]
  by_cases ha : i ∈ L.loc a
  · have hb : i ∉ L.loc b := (L.indep_iff a b).1 hab i ha
    rw [proj_liftAct_mem ha, proj_liftAct_not_mem hb, List.append_nil, List.nil_append]
  · by_cases hb : i ∈ L.loc b
    · rw [proj_liftAct_not_mem ha, proj_liftAct_mem hb, List.append_nil, List.nil_append]
    · rw [proj_liftAct_not_mem ha, proj_liftAct_not_mem hb]

/-- Lift a word of regular actions to a finite trace over `Π`. -/
noncomputable def liftWord (L : DistAlphabet P Act) : List Act → FinTrace (choiceAlpha L)
  | [] => 1
  | a :: w => liftAct L a * liftWord L w

private theorem liftWord_append (w₁ w₂ : List Act) :
    liftWord L (w₁ ++ w₂) = liftWord L w₁ * liftWord L w₂ := by
  induction w₁ with
  | nil => rw [List.nil_append, liftWord, one_mul]
  | cons a w₁ ih => rw [List.cons_append, liftWord, liftWord, ih, mul_assoc]

private theorem liftWord_swap (u v : List Act) {a b : Act} (hab : L.Indep a b) :
    liftWord L (u ++ a :: b :: v) = liftWord L (u ++ b :: a :: v) := by
  rw [liftWord_append, liftWord_append]
  simp only [liftWord, ← mul_assoc]
  rw [mul_assoc (liftWord L u), liftAct_comm hab, ← mul_assoc]

/-- Trace homomorphism `liftTrace : Tr*(Σ̃) → Tr*(Π̃)` inserting `c_{loc(a)}` before every action
`a` (`main.tex:774`). -/
noncomputable def liftTrace (t : FinTrace L) : FinTrace (choiceAlpha L) :=
  FinTrace.liftOnSwap (liftWord L) (fun u v _ _ hab => liftWord_swap u v hab) t

@[simp]
theorem liftTrace_ofList (w : List Act) :
    liftTrace (L := L) (FinTrace.ofList w) = liftWord L w := by
  rw [liftTrace, FinTrace.liftOnSwap_ofList]

@[simp]
theorem liftTrace_one : liftTrace (L := L) 1 = 1 := by
  rw [← FinTrace.ofList_nil, liftTrace_ofList, liftWord]

@[simp]
theorem liftTrace_mul (t₁ t₂ : FinTrace L) :
    liftTrace (t₁ * t₂) = liftTrace t₁ * liftTrace t₂ := by
  obtain ⟨w₁, rfl⟩ := FinTrace.exists_ofList t₁
  obtain ⟨w₂, rfl⟩ := FinTrace.exists_ofList t₂
  rw [← FinTrace.ofList_append, liftTrace_ofList, liftTrace_ofList, liftTrace_ofList,
    liftWord_append]

@[simp]
theorem liftTrace_of (a : Act) : liftTrace (FinTrace.of (L := L) a) = liftAct L a := by
  rw [← FinTrace.ofList_singleton, liftTrace_ofList, liftWord, liftWord, mul_one]

theorem proj_liftTrace (i : P) (t : FinTrace L) :
    FinTrace.proj i (liftTrace t) = interleaveChoice i (FinTrace.proj i t) := by
  obtain ⟨w, rfl⟩ := FinTrace.exists_ofList t
  rw [liftTrace_ofList, FinTrace.proj_ofList]
  induction w with
  | nil => rw [liftWord, FinTrace.proj_one, FinTrace.projList_nil, interleaveChoice_nil]
  | cons a w ih =>
    rw [liftWord, FinTrace.proj_mul, ih]
    by_cases ha : i ∈ L.loc a
    · rw [proj_liftAct_mem ha, FinTrace.projList_cons_mem ha, interleaveChoice_cons]
      rfl
    · rw [proj_liftAct_not_mem ha, FinTrace.projList_cons_not_mem ha, List.nil_append]

@[simp]
theorem eraseTrace_liftTrace (t : FinTrace L) : eraseTrace (liftTrace t) = t := by
  rw [FinTrace.eq_iff_proj]
  intro i
  rw [proj_eraseTrace, proj_liftTrace, eraseWord_interleaveChoice]

theorem liftTrace_mono {t₁ t₂ : FinTrace L} (h : t₁ ≤ t₂) :
    liftTrace t₁ ≤ liftTrace t₂ := by
  obtain ⟨r, rfl⟩ := h
  rw [liftTrace_mul]
  exact FinTrace.le_mul_right _ _

theorem wellAlternating_liftTrace (t : FinTrace L) : WellAlternating (liftTrace t) := by
  intro i
  left
  rw [proj_liftTrace, eraseTrace_liftTrace]

theorem liftTrace_erase_le {u' : FinTrace (choiceAlpha L)} (hw : WellAlternating u') :
    liftTrace (eraseTrace u') ≤ u' := by
  rw [FinTrace.le_iff_proj]
  intro i
  rw [proj_liftTrace]
  rcases hw i with heven | hodd
  · rw [heven]
  · rw [hodd]; exact List.prefix_append _ _

/-- Key view-lifting lemma: if `u'` is well-alternating and process `i` is not currently in a
trailing choice state, then `↓ⁱ(u') = liftTrace (↓ⁱ(eraseTrace u'))`. -/
theorem view_of_wellAlternating_not_endsInChoice {u' : FinTrace (choiceAlpha L)}
    (hw : WellAlternating u') {i : P} (hnot : ¬ EndsInChoice i u') :
    u'.view {i} = liftTrace ((eraseTrace u').view {i}) := by
  set t₀ : FinTrace L := (eraseTrace u').view {i}
  have ht₀_le : liftTrace t₀ ≤ u' :=
    le_trans (liftTrace_mono (FinTrace.view_le {i} (eraseTrace u'))) (liftTrace_erase_le hw)
  have hproj_t₀ : FinTrace.proj i (liftTrace t₀) = FinTrace.proj i u' := by
    rw [proj_liftTrace, FinTrace.proj_view_eq (Set.mem_singleton i) (eraseTrace u'),
      (not_endsInChoice_iff hw i).1 hnot]
  obtain ⟨r', hr'⟩ := ht₀_le
  have hr'_proj : FinTrace.proj i r' = [] := by
    have h1 := congrArg (FinTrace.proj i) hr'
    rw [FinTrace.proj_mul, hproj_t₀] at h1
    exact List.append_right_eq_self.1 h1
  have hview_le : u'.view {i} ≤ liftTrace t₀ := by
    rw [← hr', FinTrace.view_mul_of_disjoint (liftTrace t₀) r' (fun p hp => by
      rw [Set.mem_singleton_iff.1 hp]; exact hr'_proj)]
    exact FinTrace.view_le {i} (liftTrace t₀)
  have herase_le : eraseTrace (u'.view {i}) ≤ t₀ := by
    have h := eraseTrace_mono hview_le
    rwa [eraseTrace_liftTrace] at h
  have herase_ge : t₀ ≤ eraseTrace (u'.view {i}) := by
    have hle_eu : eraseTrace (u'.view {i}) ≤ eraseTrace u' :=
      eraseTrace_mono (FinTrace.view_le {i} u')
    obtain ⟨r, hr⟩ := hle_eu
    have hproj_eq :
        FinTrace.proj i (eraseTrace (u'.view {i})) = FinTrace.proj i (eraseTrace u') := by
      rw [proj_eraseTrace, proj_eraseTrace, FinTrace.proj_view_eq (Set.mem_singleton i) u']
    have hr_proj : FinTrace.proj i r = [] := by
      have h1 := congrArg (FinTrace.proj i) hr
      rw [FinTrace.proj_mul, hproj_eq] at h1
      exact List.append_right_eq_self.1 h1
    have hveq : t₀ = (eraseTrace (u'.view {i})).view {i} := by
      change (eraseTrace u').view {i} = _
      rw [← hr, FinTrace.view_mul_of_disjoint _ r (fun p hp => by
        rw [Set.mem_singleton_iff.1 hp]; exact hr_proj)]
    rw [hveq]
    exact FinTrace.view_le {i} _
  have herase_eq : eraseTrace (u'.view {i}) = t₀ := le_antisymm herase_le herase_ge
  have hview_ge : liftTrace t₀ ≤ u'.view {i} := by
    rw [← herase_eq]
    exact liftTrace_erase_le (wellAlternating_down_closed hw (FinTrace.view_le {i} u'))
  exact le_antisymm hview_le hview_ge

/-- Lift a play `T` of `G` to the unique maximal well-alternating play `fullLiftIdeal T` of
`asynToATS G` whose erasure is `T` (`main.tex:774`). -/
noncomputable def fullLiftIdeal (T : TraceIdeal L) : TraceIdeal (choiceAlpha L) where
  mem := {u' : FinTrace (choiceAlpha L) | WellAlternating u' ∧ eraseTrace u' ∈ T.mem}
  one_mem := ⟨wellAlternating_one, by rw [eraseTrace_one]; exact T.one_mem⟩
  down_closed := fun ⟨hw, he⟩ hle =>
    ⟨wellAlternating_down_closed hw hle, T.down_closed he (eraseTrace_mono hle)⟩
  directed := fun ⟨hw₁, he₁⟩ ⟨hw₂, he₂⟩ => by
    obtain ⟨w, hwT, h1w, h2w⟩ := T.directed he₁ he₂
    let w' : FinTrace (choiceAlpha L) := liftTrace w * choiceBlock L Set.univ
    have hw'_alt : WellAlternating w' := by
      intro i
      right
      rw [FinTrace.proj_mul, proj_liftTrace, proj_choiceBlock_mem Set.univ (Set.mem_univ i),
        eraseTrace_mul, eraseTrace_liftTrace, eraseTrace_choiceBlock, mul_one]
    have hw'_erase : eraseTrace w' = w := by
      rw [eraseTrace_mul, eraseTrace_liftTrace, eraseTrace_choiceBlock, mul_one]
    have hle_of : ∀ u' : FinTrace (choiceAlpha L), WellAlternating u' → eraseTrace u' ≤ w →
        u' ≤ w' := by
      intro u' hu' hle
      rw [FinTrace.le_iff_proj]
      intro i
      have hproj_le : FinTrace.proj i (eraseTrace u') <+: FinTrace.proj i w :=
        FinTrace.le_iff_proj.1 hle i
      rw [FinTrace.proj_mul, proj_liftTrace, proj_choiceBlock_mem Set.univ (Set.mem_univ i)]
      rcases hu' i with heven | hodd
      · rw [heven]
        exact (interleaveChoice_prefix_of_prefix hproj_le).trans (List.prefix_append _ _)
      · rw [hodd]
        exact interleaveChoice_snoc_prefix_of_prefix hproj_le
    exact ⟨w', ⟨hw'_alt, hw'_erase ▸ hwT⟩, hle_of _ hw₁ h1w, hle_of _ hw₂ h2w⟩

theorem mem_fullLiftIdeal_iff (T : TraceIdeal L) (u' : FinTrace (choiceAlpha L)) :
    u' ∈ (fullLiftIdeal T).mem ↔ WellAlternating u' ∧ eraseTrace u' ∈ T.mem :=
  Iff.rfl

/-- Erase choice actions from a well-alternating play `T'` of `asynToATS G` (`main.tex:774`). -/
def eraseIdeal (T' : TraceIdeal (choiceAlpha L))
    (hT' : ∀ u' ∈ T'.mem, WellAlternating u') : TraceIdeal L where
  mem := {t : FinTrace L | ∃ u' ∈ T'.mem, eraseTrace u' = t}
  one_mem := ⟨1, T'.one_mem, eraseTrace_one⟩
  down_closed := fun ⟨u', hu', heq⟩ htu => by
    subst heq
    have hle : liftTrace _ ≤ u' :=
      le_trans (liftTrace_mono htu) (liftTrace_erase_le (hT' u' hu'))
    exact ⟨liftTrace _, T'.down_closed hu' hle, eraseTrace_liftTrace _⟩
  directed := fun ⟨u₁', hu₁', h1⟩ ⟨u₂', hu₂', h2⟩ => by
    obtain ⟨w', hw', h1w, h2w⟩ := T'.directed hu₁' hu₂'
    exact ⟨eraseTrace w', ⟨w', hw', rfl⟩, h1 ▸ eraseTrace_mono h1w, h2 ▸ eraseTrace_mono h2w⟩

theorem mem_eraseIdeal_iff (T' : TraceIdeal (choiceAlpha L))
    (hT' : ∀ u' ∈ T'.mem, WellAlternating u') (t : FinTrace L) :
    t ∈ (eraseIdeal T' hT').mem ↔ ∃ u' ∈ T'.mem, eraseTrace u' = t :=
  Iff.rfl

theorem eraseIdeal_fullLiftIdeal (T : TraceIdeal L) :
    eraseIdeal (fullLiftIdeal T) (fun _ h => (mem_fullLiftIdeal_iff T _).1 h |>.1) = T := by
  ext t
  rw [mem_eraseIdeal_iff]
  constructor
  · rintro ⟨u', hu', rfl⟩
    exact ((mem_fullLiftIdeal_iff T u').1 hu').2
  · intro ht
    exact ⟨liftTrace t,
      (mem_fullLiftIdeal_iff T _).2 ⟨wellAlternating_liftTrace t, by rwa [eraseTrace_liftTrace]⟩,
      eraseTrace_liftTrace t⟩

end FiniteProcs

end Papers.arxiv_2410_04420
