module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Dell'Erba, Yong Li, Sven Schewe,
   "DFAMiner: Mining minimal separating DFAs from labelled samples", arXiv:2405.18871,
   https://arxiv.org/abs/2405.18871. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18871.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Quotient

/-!
# Myhill–Nerode Finiteness, APTA, and Minimal 3DFAs (`arXiv:2405.18871`)

Formalizes Section 2 (Fact 1) and Section 3.1 (APTA construction, Rules 1–2 state equivalence,
and Myhill–Nerode minimality criterion for partial 3DFAs) of Dell'Erba, Li, and Schewe,
*DFAMiner: Mining minimal separating DFAs from labelled samples* (`arXiv:2405.18871`).

## Main results

- `finite_sampleEquiv_quotient` (**Fact 1**, `main.tex:213-215`): the index of `∼_S` is finite.
- `natCard_sampleEquiv_le`: sharp bound `Nat.card (Quotient S.sampleEquiv) ≤ S.prefixes.card + 1`,
  paired with `sampleEquiv_index_exceeds_prefixes_example` showing the `+ 1` dead class is sharp.
- `card_prefixEquiv_le_of_recognises` and `isMinimal3DFA_of_reachable_nonDead_reduced`:
  Myhill–Nerode lower bound and exact minimality characterization for finite partial 3DFAs.
- `apta`, `apta_recognises`, `stateEquiv_iff_rules_1_2`, and `aptaMinimal_isMinimal3DFA`:
  APTA construction (`main.tex:233`), Rules 1–2 equivalence (`main.tex:261-265`), and
  minimisation of the APTA (`main.tex:271-277`).
-/

public section

namespace Papers.arxiv_2405_18871

universe u v

variable {α : Type u}

section Fact1

/-- Restriction of `∼_S` to `prefixes(S)`, giving the non-dead Myhill–Nerode classes. -/
@[expose] def LabelledSample.prefixEquiv [DecidableEq α] (S : LabelledSample α) :
    Setoid S.prefixes where
  r u v := S.sampleEquiv.r u.1 v.1
  iseqv :=
    { refl := fun u ↦ S.sampleEquiv.refl u.1
      symm := fun h ↦ S.sampleEquiv.symm h
      trans := fun h₁ h₂ ↦ S.sampleEquiv.trans h₁ h₂ }

theorem finite_prefixEquiv_quotient [DecidableEq α] (S : LabelledSample α) :
    Finite (Quotient S.prefixEquiv) :=
  Finite.of_surjective Quotient.mk'' Quotient.mk''_surjective

theorem natCard_prefixEquiv_le [DecidableEq α] (S : LabelledSample α) :
    Nat.card (Quotient S.prefixEquiv) ≤ S.prefixes.card := by
  have hle : Nat.card (Quotient S.prefixEquiv) ≤ Nat.card S.prefixes :=
    Nat.card_le_card_of_surjective Quotient.mk'' Quotient.mk''_surjective
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hle

/-- **Fact 1** (`main.tex:213-215`): Let `S` be a finite set of labelled samples. Then the index
of `∼_S` is finite. -/
theorem finite_sampleEquiv_quotient [DecidableEq α] (S : LabelledSample α) :
    Finite (Quotient S.sampleEquiv) := by
  classical
  by_cases hdead : ∃ w₀ : List α, w₀ ∉ S.prefixes
  · rcases hdead with ⟨w₀, hw₀⟩
    let f : Option S.prefixes → Quotient S.sampleEquiv :=
      Option.elim' ⟦w₀⟧ (fun u ↦ ⟦u.1⟧)
    refine Finite.of_surjective f (fun q ↦ ?_)
    refine Quotient.inductionOn q (fun x ↦ ?_)
    by_cases hx : x ∈ S.prefixes
    · exact ⟨some ⟨x, hx⟩, rfl⟩
    · refine ⟨none, Quotient.sound ?_⟩
      exact LabelledSample.sampleEquiv_of_not_mem_prefixes S hw₀ hx
  · push Not at hdead
    let f : S.prefixes → Quotient S.sampleEquiv := fun u ↦ ⟦u.1⟧
    refine Finite.of_surjective f (fun q ↦ ?_)
    refine Quotient.inductionOn q (fun x ↦ ⟨⟨x, hdead x⟩, rfl⟩)

/-- Sharp cardinality bound on the index of `∼_S`: at most `|prefixes(S)| + 1` (one extra class
for words outside `prefixes(S)`, all of which have constant don't-care suffix classification). -/
theorem natCard_sampleEquiv_le [DecidableEq α] (S : LabelledSample α) :
    Nat.card (Quotient S.sampleEquiv) ≤ S.prefixes.card + 1 := by
  classical
  have : Finite (Quotient S.sampleEquiv) := finite_sampleEquiv_quotient S
  by_cases hdead : ∃ w₀ : List α, w₀ ∉ S.prefixes
  · rcases hdead with ⟨w₀, hw₀⟩
    let f : Option S.prefixes → Quotient S.sampleEquiv :=
      Option.elim' ⟦w₀⟧ (fun u ↦ ⟦u.1⟧)
    have hsurj : Function.Surjective f := by
      intro q
      refine Quotient.inductionOn q (fun x ↦ ?_)
      by_cases hx : x ∈ S.prefixes
      · exact ⟨some ⟨x, hx⟩, rfl⟩
      · exact ⟨none, Quotient.sound (LabelledSample.sampleEquiv_of_not_mem_prefixes S hw₀ hx)⟩
    have hle := Nat.card_le_card_of_surjective f hsurj
    simpa only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe] using hle
  · push Not at hdead
    let f : S.prefixes → Quotient S.sampleEquiv := fun u ↦ ⟦u.1⟧
    have hsurj : Function.Surjective f := fun q ↦
      Quotient.inductionOn q (fun x ↦ ⟨⟨x, hdead x⟩, rfl⟩)
    have hle := Nat.card_le_card_of_surjective f hsurj
    have hcard : Nat.card S.prefixes = S.prefixes.card := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
    omega

/-- Sharpness witness for the prose remark at `main.tex:212`: for `S = ({[0]}, ∅)` over `Fin 1`,
`|prefixes(S)| = 2` while `|∼_S| = 3 = |prefixes(S)| + 1` due to the dead class `⟦[0, 0]⟧`. -/
theorem sampleEquiv_index_exceeds_prefixes_example :
    ∃ S : LabelledSample (Fin 1),
      S.prefixes.card = 2 ∧ Nat.card (Quotient S.sampleEquiv) = 3 := by
  let S : LabelledSample (Fin 1) :=
    { pos := {[(0 : Fin 1)]}
      neg := ∅
      disjoint := Finset.disjoint_empty_right _ }
  have hpref : S.prefixes = {[], [(0 : Fin 1)]} := by
    ext w
    rw [LabelledSample.mem_prefixes]
    simp only [LabelledSample.mem_words, S, Finset.notMem_empty, or_false, Finset.mem_singleton,
      Finset.mem_insert]
    constructor
    · rintro ⟨_, rfl, hpre⟩
      cases w with
      | nil => exact Or.inl rfl
      | cons a t =>
        rcases hpre with ⟨r, hr⟩
        simp only [List.cons_append, List.cons.injEq] at hr
        rcases hr with ⟨rfl, ht⟩
        have ht0 : t = [] := (List.append_eq_nil_iff.mp ht).1
        subst ht0
        exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨[0], rfl, List.nil_prefix⟩
      · exact ⟨[0], rfl, List.prefix_refl _⟩
  have hcardPref : S.prefixes.card = 2 := by
    rw [hpref]
    decide
  have hle : Nat.card (Quotient S.sampleEquiv) ≤ 3 := by
    have := natCard_sampleEquiv_le S
    omega
  let c0 : Quotient S.sampleEquiv := ⟦[]⟧
  let c1 : Quotient S.sampleEquiv := ⟦[(0 : Fin 1)]⟧
  let c2 : Quotient S.sampleEquiv := ⟦[(0 : Fin 1), 0]⟧
  have h01 : c0 ≠ c1 := by
    intro h
    have hr := Quotient.exact h []
    have h1 : S.classify ([(0 : Fin 1)] ++ []) = .accept :=
      (LabelledSample.classify_eq_accept_iff S _).mpr (by simp [S])
    have h0 : S.classify ([] ++ []) = .dontCare :=
      (LabelledSample.classify_eq_dontCare_iff S _).mpr (by simp [S])
    rw [h0, h1] at hr
    cases hr
  have h02 : c0 ≠ c2 := by
    intro h
    have hr := Quotient.exact h [(0 : Fin 1)]
    have h0 : S.classify ([] ++ [(0 : Fin 1)]) = .accept :=
      (LabelledSample.classify_eq_accept_iff S _).mpr (by simp [S])
    have h2 : S.classify ([(0 : Fin 1), 0] ++ [(0 : Fin 1)]) = .dontCare :=
      (LabelledSample.classify_eq_dontCare_iff S _).mpr (by simp [S])
    rw [h0, h2] at hr
    cases hr
  have h12 : c1 ≠ c2 := by
    intro h
    have hr := Quotient.exact h []
    have h1 : S.classify ([(0 : Fin 1)] ++ []) = .accept :=
      (LabelledSample.classify_eq_accept_iff S _).mpr (by simp [S])
    have h2 : S.classify ([(0 : Fin 1), 0] ++ []) = .dontCare :=
      (LabelledSample.classify_eq_dontCare_iff S _).mpr (by simp [S])
    rw [h1, h2] at hr
    cases hr
  let g : Fin 3 → Quotient S.sampleEquiv := fun i ↦
    match i with
    | ⟨0, _⟩ => c0
    | ⟨1, _⟩ => c1
    | ⟨2, _⟩ => c2
  have hginj : Function.Injective g := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    match i, j, hi, hj with
    | 0, 0, _, _ => rfl
    | 0, 1, _, _ => exact absurd hij h01
    | 0, 2, _, _ => exact absurd hij h02
    | 1, 0, _, _ => exact absurd hij.symm h01
    | 1, 1, _, _ => rfl
    | 1, 2, _, _ => exact absurd hij h12
    | 2, 0, _, _ => exact absurd hij.symm h02
    | 2, 1, _, _ => exact absurd hij.symm h12
    | 2, 2, _, _ => rfl
  have : Finite (Quotient S.sampleEquiv) := finite_sampleEquiv_quotient S
  have hge : 3 ≤ Nat.card (Quotient S.sampleEquiv) := by
    have := Nat.card_le_card_of_injective g hginj
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using this
  exact ⟨S, hcardPref, le_antisymm hle hge⟩

end Fact1

section Minimality

variable {Q : Type v}

/-- State `q` is reachable from `M.start`. -/
@[expose] def Partial3DFA.IsReachable (M : Partial3DFA α Q) (q : Q) : Prop :=
  ∃ w : List α, M.eval? w = some q

/-- State `q` is non-dead: some suffix leads to a classified (`+` or `-`) state. -/
@[expose] def Partial3DFA.IsNonDead (M : Partial3DFA α Q) (q : Q) : Prop :=
  ∃ v : List α, M.classifyFrom q v ≠ .dontCare

/-- Two states of `M` are language-equivalent if they induce the same suffix classification. -/
@[expose] def Partial3DFA.StateEquiv (M : Partial3DFA α Q) (p q : Q) : Prop :=
  ∀ v : List α, M.classifyFrom p v = M.classifyFrom q v

theorem Partial3DFA.eval?_ne_none_of_mem_prefixes [DecidableEq α] {M : Partial3DFA α Q}
    {S : LabelledSample α} (hM : M.Recognises S) {u : List α} (hu : u ∈ S.prefixes) :
    M.eval? u ≠ none := by
  rw [LabelledSample.mem_prefixes] at hu
  rcases hu with ⟨w, hw, ⟨v, rfl⟩⟩
  intro hnone
  have hcl : M.classify (u ++ v) = .dontCare := by
    rw [Partial3DFA.classify_append, hnone]
  rw [hM (u ++ v)] at hcl
  exact (LabelledSample.classify_ne_dontCare_iff S (u ++ v)).mpr hw hcl

theorem Partial3DFA.mem_prefixes_of_eval?_eq_some_nonDead [DecidableEq α] {M : Partial3DFA α Q}
    {S : LabelledSample α} (hM : M.Recognises S) {u : List α} {q : Q}
    (hu : M.eval? u = some q) (hq : M.IsNonDead q) :
    u ∈ S.prefixes := by
  rcases hq with ⟨v, hv⟩
  have hcl : S.classify (u ++ v) ≠ .dontCare := by
    rw [← hM (u ++ v), Partial3DFA.classify_append, hu]
    exact hv
  rw [LabelledSample.classify_ne_dontCare_iff] at hcl
  exact (LabelledSample.mem_prefixes S u).mpr ⟨u ++ v, hcl, List.prefix_append u v⟩

theorem Partial3DFA.sampleEquiv_of_eval?_eq [DecidableEq α] {M : Partial3DFA α Q}
    {S : LabelledSample α} (hM : M.Recognises S) {u v : List α} {q : Q}
    (hu : M.eval? u = some q) (hv : M.eval? v = some q) :
    S.sampleEquiv.r u v := by
  intro z
  rw [← hM (u ++ z), ← hM (v ++ z), Partial3DFA.classify_append, Partial3DFA.classify_append,
    hu, hv]

/-- Myhill–Nerode lower bound: every finite partial 3DFA recognising `S` has at least as many
states as the number of non-dead `∼_S`-classes. -/
theorem card_prefixEquiv_le_of_recognises [DecidableEq α] [Fintype Q] {M : Partial3DFA α Q}
    {S : LabelledSample α} (hM : M.Recognises S) :
    Nat.card (Quotient S.prefixEquiv) ≤ Fintype.card Q := by
  classical
  have hex : ∀ u : S.prefixes, ∃ q : Q, M.eval? u.1 = some q := fun u ↦
    Option.ne_none_iff_exists'.mp (Partial3DFA.eval?_ne_none_of_mem_prefixes hM u.2)
  let pick : Quotient S.prefixEquiv → Q := fun c ↦
    (hex (Quotient.out c)).choose
  have hpick_spec : ∀ c : Quotient S.prefixEquiv,
      M.eval? (Quotient.out c).1 = some (pick c) := fun c ↦
    (hex (Quotient.out c)).choose_spec
  have hinj : Function.Injective pick := by
    intro c₁ c₂ hEq
    have h1 := hpick_spec c₁
    have h2 := hpick_spec c₂
    rw [hEq] at h1
    have hrel : S.sampleEquiv.r (Quotient.out c₁).1 (Quotient.out c₂).1 :=
      Partial3DFA.sampleEquiv_of_eval?_eq hM h1 h2
    have hq : (⟦Quotient.out c₁⟧ : Quotient S.prefixEquiv) = ⟦Quotient.out c₂⟧ :=
      Quotient.sound hrel
    simpa only [Quotient.out_eq] using hq
  have := Nat.card_le_card_of_injective pick hinj
  simpa only [Nat.card_eq_fintype_card] using this

/-- Exact minimality criterion for partial 3DFAs: for a nonempty sample set `S`, any finite
partial 3DFA recognising `S` whose states are all reachable, non-dead, and pairwise inequivalent
under suffix classification achieves the Myhill–Nerode lower bound and is minimal. -/
theorem isMinimal3DFA_of_reachable_nonDead_reduced [DecidableEq α] [Fintype Q]
    {M : Partial3DFA α Q} {S : LabelledSample α}
    (hrec : M.Recognises S)
    (hreach : ∀ q : Q, M.IsReachable q)
    (hnondead : ∀ q : Q, M.IsNonDead q)
    (hred : ∀ p q : Q, M.StateEquiv p q → p = q) :
    Fintype.card Q = Nat.card (Quotient S.prefixEquiv) ∧ M.IsMinimal3DFA S := by
  classical
  have hle_lower : Nat.card (Quotient S.prefixEquiv) ≤ Fintype.card Q :=
    card_prefixEquiv_le_of_recognises hrec
  let toQuot : Q → Quotient S.prefixEquiv := fun q ↦
    ⟦⟨(hreach q).choose,
      Partial3DFA.mem_prefixes_of_eval?_eq_some_nonDead hrec (hreach q).choose_spec
        (hnondead q)⟩⟧
  have hinj : Function.Injective toQuot := by
    intro p q hEq
    dsimp only [toQuot] at hEq
    have hr' := Quotient.exact hEq
    have hr : S.sampleEquiv.r (hreach p).choose (hreach q).choose := hr'
    apply hred p q
    intro v
    have hp := (hreach p).choose_spec
    have hq := (hreach q).choose_spec
    have hv := hr v
    rw [← hrec ((hreach p).choose ++ v), ← hrec ((hreach q).choose ++ v),
      Partial3DFA.classify_append, Partial3DFA.classify_append, hp, hq] at hv
    exact hv
  have : Finite (Quotient S.prefixEquiv) := finite_prefixEquiv_quotient S
  have hle_upper : Fintype.card Q ≤ Nat.card (Quotient S.prefixEquiv) := by
    have := Nat.card_le_card_of_injective toQuot hinj
    simpa only [Nat.card_eq_fintype_card] using this
  have hcard : Fintype.card Q = Nat.card (Quotient S.prefixEquiv) :=
    le_antisymm hle_upper hle_lower
  refine ⟨hcard, hrec, fun n M' hM' ↦ ?_⟩
  rw [hcard]
  simpa only [Fintype.card_fin] using card_prefixEquiv_le_of_recognises hM'

/-- For an empty sample set `S` (`S⁺ = S⁻ = ∅`), any 1-state partial 3DFA recognising `S` is
minimal since every partial 3DFA has at least its initial state. -/
theorem isMinimal3DFA_of_card_eq_one [DecidableEq α] [Fintype Q] {M : Partial3DFA α Q}
    {S : LabelledSample α} (hrec : M.Recognises S) (hcard : Fintype.card Q = 1) :
    M.IsMinimal3DFA S := by
  refine ⟨hrec, fun n M' _ ↦ ?_⟩
  rw [hcard]
  have hpos : 0 < n := by
    have hne : Nonempty (Fin n) := ⟨M'.start⟩
    simpa only [Fintype.card_fin] using Fintype.card_pos_iff.mpr hne
  exact Nat.succ_le_of_lt hpos

/-- Rules 1 and 2 of Section 3.1 (`main.tex:261-265`): on a partial 3DFA with no dead states,
suffix-classification equivalence `StateEquiv` holds iff two states have the same acceptance
status and, for every letter `a`, either both lack a successor or their successors are equivalent.
-/
theorem Partial3DFA.stateEquiv_iff_rules_1_2 {M : Partial3DFA α Q}
    (hnondead : ∀ q : Q, M.IsNonDead q) (p q : Q) :
    M.StateEquiv p q ↔
      M.output p = M.output q ∧
      ∀ a : α, match M.step p a, M.step q a with
        | none, none => True
        | some p', some q' => M.StateEquiv p' q'
        | _, _ => False := by
  constructor
  · intro heq
    refine ⟨heq [], fun a ↦ ?_⟩
    cases hp : M.step p a with
    | none =>
      cases hq : M.step q a with
      | none => trivial
      | some q' =>
        rcases hnondead q' with ⟨v, hv⟩
        have h1 := heq (a :: v)
        rw [Partial3DFA.classifyFrom_cons, Partial3DFA.classifyFrom_cons, hp, hq] at h1
        exact hv h1.symm
    | some p' =>
      cases hq : M.step q a with
      | none =>
        rcases hnondead p' with ⟨v, hv⟩
        have h1 := heq (a :: v)
        rw [Partial3DFA.classifyFrom_cons, Partial3DFA.classifyFrom_cons, hp, hq] at h1
        exact hv h1
      | some q' =>
        intro v
        have h1 := heq (a :: v)
        rw [Partial3DFA.classifyFrom_cons, Partial3DFA.classifyFrom_cons, hp, hq] at h1
        exact h1
  · rintro ⟨hout, hstep⟩ v
    cases v with
    | nil => exact hout
    | cons a v =>
      rw [Partial3DFA.classifyFrom_cons, Partial3DFA.classifyFrom_cons]
      have ha := hstep a
      cases hp : M.step p a with
      | none =>
        cases hq : M.step q a with
        | none => rfl
        | some q' => simp [hp, hq] at ha
      | some p' =>
        cases hq : M.step q a with
        | none => simp [hp, hq] at ha
        | some q' =>
          simp only [hp, hq] at ha
          exact ha v

end Minimality

section APTA

/-- The Augmented Prefix Tree Acceptor (APTA) `P = (prefixes(S), ε, δ, S⁺, S⁻)` for a nonempty
labelled sample set `S` (Section 3.1, `main.tex:233`). -/
@[expose] def apta [DecidableEq α] (S : LabelledSample α) (hS : S.words.Nonempty) :
    Partial3DFA α S.prefixes where
  start := ⟨[], S.nil_mem_prefixes hS⟩
  step u a := if h : u.1 ++ [a] ∈ S.prefixes then some ⟨u.1 ++ [a], h⟩ else none
  output u := S.classify u.1

theorem apta_evalFrom? [DecidableEq α] (S : LabelledSample α) (hS : S.words.Nonempty)
    (u : S.prefixes) (w : List α) :
    (apta S hS).evalFrom? u w =
      if h : u.1 ++ w ∈ S.prefixes then some ⟨u.1 ++ w, h⟩ else none := by
  induction w generalizing u with
  | nil =>
    simp only [Partial3DFA.evalFrom?_nil, List.append_nil, u.2, ↓reduceDIte]
  | cons a w ih =>
    rw [Partial3DFA.evalFrom?_cons]
    change (if h : u.1 ++ [a] ∈ S.prefixes then some ⟨u.1 ++ [a], h⟩ else none).bind
        (fun q' ↦ (apta S hS).evalFrom? q' w) = _
    by_cases ha : u.1 ++ [a] ∈ S.prefixes
    · simp only [ha, ↓reduceDIte, Option.bind_some]
      rw [ih ⟨u.1 ++ [a], ha⟩]
      simp only [List.append_assoc, List.singleton_append]
    · simp only [ha, ↓reduceDIte, Option.bind_none]
      have hnot : u.1 ++ (a :: w) ∉ S.prefixes := by
        intro hmem
        apply ha
        refine LabelledSample.prefixes_prefix_closed S hmem ?_
        exact ⟨w, by simp only [List.append_assoc, List.singleton_append]⟩
      simp only [hnot, ↓reduceDIte]

theorem apta_eval? [DecidableEq α] (S : LabelledSample α) (hS : S.words.Nonempty) (w : List α) :
    (apta S hS).eval? w = if h : w ∈ S.prefixes then some ⟨w, h⟩ else none := by
  rw [Partial3DFA.eval?_eq_evalFrom?]
  simpa only [apta, List.nil_append] using apta_evalFrom? S hS ⟨[], S.nil_mem_prefixes hS⟩ w

/-- The APTA recognises `S` exactly (`main.tex:233`). -/
theorem apta_recognises [DecidableEq α] (S : LabelledSample α) (hS : S.words.Nonempty) :
    (apta S hS).Recognises S := by
  intro w
  rw [Partial3DFA.classify_eq_classifyFrom, Partial3DFA.classifyFrom_eq_elim,
    ← Partial3DFA.eval?_eq_evalFrom?, apta_eval?]
  split_ifs with hw
  · rfl
  · simp only [Option.elim_none]
    symm
    simpa only [List.append_nil] using
      LabelledSample.classify_append_eq_dontCare_of_not_mem_prefixes S hw []

theorem apta_stateEquiv_iff [DecidableEq α] (S : LabelledSample α) (hS : S.words.Nonempty)
    (u v : S.prefixes) :
    (apta S hS).StateEquiv u v ↔ S.sampleEquiv.r u.1 v.1 := by
  have heval : ∀ (x : S.prefixes) (z : List α),
      (apta S hS).classifyFrom x z = S.classify (x.1 ++ z) := by
    intro x z
    rw [Partial3DFA.classifyFrom_eq_elim, apta_evalFrom?]
    split_ifs with hx
    · rfl
    · simp only [Option.elim_none]
      symm
      simpa only [List.append_nil] using
        LabelledSample.classify_append_eq_dontCare_of_not_mem_prefixes S hx []
  constructor
  · intro heq z
    rw [← heval u z, ← heval v z]
    exact heq z
  · intro hrel z
    rw [heval u z, heval v z]
    exact hrel z

/-- Quotient of the APTA by state equivalence `≡` / `∼_S` (Section 3.1, `main.tex:271-277`). -/
noncomputable def aptaMinimal [DecidableEq α] (S : LabelledSample α) (hS : S.words.Nonempty) :
    Partial3DFA α (Quotient S.prefixEquiv) where
  start := ⟦⟨[], S.nil_mem_prefixes hS⟩⟧
  step := Quotient.lift (fun (u : S.prefixes) (a : α) ↦
      if h : u.1 ++ [a] ∈ S.prefixes then some (⟦⟨u.1 ++ [a], h⟩⟧ : Quotient S.prefixEquiv)
      else none) (by
    intro u v huv
    funext a
    have hstep : S.sampleEquiv.r (u.1 ++ [a]) (v.1 ++ [a]) :=
      LabelledSample.sampleEquiv_append_right S huv [a]
    by_cases hu : u.1 ++ [a] ∈ S.prefixes
    · have hv : v.1 ++ [a] ∈ S.prefixes := by
        rw [LabelledSample.mem_prefixes] at hu
        rcases hu with ⟨w, hw, ⟨z, hz⟩⟩
        have hcl : S.classify (v.1 ++ [a] ++ z) ≠ .dontCare := by
          rw [← hstep z, hz, LabelledSample.classify_ne_dontCare_iff]
          exact hw
        rw [LabelledSample.classify_ne_dontCare_iff] at hcl
        exact (LabelledSample.mem_prefixes S (v.1 ++ [a])).mpr
          ⟨v.1 ++ [a] ++ z, hcl, List.prefix_append _ _⟩
      simp only [hu, hv, ↓reduceDIte, Option.some.injEq]
      exact Quotient.sound hstep
    · have hv : v.1 ++ [a] ∉ S.prefixes := by
        intro hv
        rw [LabelledSample.mem_prefixes] at hv
        rcases hv with ⟨w, hw, ⟨z, hz⟩⟩
        have hcl : S.classify (u.1 ++ [a] ++ z) ≠ .dontCare := by
          rw [hstep z, hz, LabelledSample.classify_ne_dontCare_iff]
          exact hw
        rw [LabelledSample.classify_ne_dontCare_iff] at hcl
        exact hu ((LabelledSample.mem_prefixes S (u.1 ++ [a])).mpr
          ⟨u.1 ++ [a] ++ z, hcl, List.prefix_append _ _⟩)
      simp only [hu, hv, ↓reduceDIte])
  output := Quotient.lift (fun u : S.prefixes ↦ S.classify u.1) (by
    intro u v huv
    simpa only [List.append_nil] using huv [])

theorem aptaMinimal_evalFrom? [DecidableEq α] (S : LabelledSample α) (hS : S.words.Nonempty)
    (u : S.prefixes) (w : List α) :
    (aptaMinimal S hS).evalFrom? ⟦u⟧ w =
      if h : u.1 ++ w ∈ S.prefixes then some ⟦⟨u.1 ++ w, h⟩⟧ else none := by
  induction w generalizing u with
  | nil =>
    simp only [Partial3DFA.evalFrom?_nil, List.append_nil, u.2, ↓reduceDIte]
  | cons a w ih =>
    rw [Partial3DFA.evalFrom?_cons]
    change (if h : u.1 ++ [a] ∈ S.prefixes then some (⟦⟨u.1 ++ [a], h⟩⟧ : Quotient S.prefixEquiv)
        else none).bind (fun q' ↦ (aptaMinimal S hS).evalFrom? q' w) = _
    by_cases ha : u.1 ++ [a] ∈ S.prefixes
    · simp only [ha, ↓reduceDIte, Option.bind_some]
      rw [ih ⟨u.1 ++ [a], ha⟩]
      simp only [List.append_assoc, List.singleton_append]
    · simp only [ha, ↓reduceDIte, Option.bind_none]
      have hnot : u.1 ++ (a :: w) ∉ S.prefixes := by
        intro hmem
        apply ha
        refine LabelledSample.prefixes_prefix_closed S hmem ?_
        exact ⟨w, by simp only [List.append_assoc, List.singleton_append]⟩
      simp only [hnot, ↓reduceDIte]

/-- Section 3.1 (`main.tex:277`): Minimising the APTA via `∼_S` produces a minimal 3DFA recognising
`S`. -/
theorem aptaMinimal_isMinimal3DFA [DecidableEq α] (S : LabelledSample α) (hS : S.words.Nonempty)
    [Fintype (Quotient S.prefixEquiv)] :
    (aptaMinimal S hS).IsMinimal3DFA S := by
  have heval : ∀ (u : S.prefixes) (z : List α),
      (aptaMinimal S hS).classifyFrom ⟦u⟧ z = S.classify (u.1 ++ z) := by
    intro u z
    rw [Partial3DFA.classifyFrom_eq_elim, aptaMinimal_evalFrom?]
    split_ifs with hu
    · rfl
    · simp only [Option.elim_none]
      symm
      simpa only [List.append_nil] using
        LabelledSample.classify_append_eq_dontCare_of_not_mem_prefixes S hu []
  have hrec : (aptaMinimal S hS).Recognises S := by
    intro w
    change (aptaMinimal S hS).classifyFrom ⟦⟨[], S.nil_mem_prefixes hS⟩⟧ w = S.classify w
    simpa only [List.nil_append] using heval ⟨[], S.nil_mem_prefixes hS⟩ w
  refine (isMinimal3DFA_of_reachable_nonDead_reduced hrec ?_ ?_ ?_).2
  · intro q
    refine Quotient.inductionOn q (fun u ↦ ⟨u.1, ?_⟩)
    rw [Partial3DFA.eval?_eq_evalFrom?]
    change (aptaMinimal S hS).evalFrom? ⟦⟨[], S.nil_mem_prefixes hS⟩⟧ u.1 = some ⟦u⟧
    rw [aptaMinimal_evalFrom?]
    simp only [List.nil_append, u.2, ↓reduceDIte]
  · intro q
    refine Quotient.inductionOn q (fun u ↦ ?_)
    have hu := (LabelledSample.mem_prefixes S u.1).mp u.2
    rcases hu with ⟨w, hw, ⟨v, rfl⟩⟩
    refine ⟨v, ?_⟩
    rw [heval u v]
    exact (LabelledSample.classify_ne_dontCare_iff S (u.1 ++ v)).mpr hw
  · intro p q heq
    refine Quotient.inductionOn₂ p q (fun u v heq ↦ Quotient.sound (fun z ↦ ?_)) heq
    rw [← heval u z, ← heval v z]
    exact heq z

end APTA

end Papers.arxiv_2405_18871
