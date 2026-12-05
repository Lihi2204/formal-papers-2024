module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lairez, Aleksandr Storozhenko,
   "Conway's cosmological theorem and automata theory", arXiv:2409.20341,
   https://arxiv.org/abs/2409.20341, DOI: https://doi.org/10.1080/00029890.2025.2549225.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20341.Audioactive

/-!
# The Audioactive Transducers `Audio` and `Audio_+` and Lemma 2

Formalizes the 28-state audioactive transducer `Audio` (Figure 6, Section 3.1), the 28-state
augmented audioactive transducer `Audio_+` (Figure 7, Section 3.2), their exact transduction
characterizations, and Lemma 2 (`lem:splitting`) of
*Conway's cosmological theorem and automata theory* (`arXiv:2409.20341`) by Pierre Lairez and
Aleksandr Storozhenko.

## Main definitions

- `AudioState`: the 28 states of `Audio` and `Audio_+` (`card_audioState : Fintype.card = 28`).
- `audioTransducer`: the 28-state transducer `Audio` (Figure 6).
- `audioPlusTransducer`: the 28-state augmented transducer `Audio_+` (Figure 7).
- `ValidPlus`: validity predicate for one step of `Audio_+`.

## Main results

- `translates_audio_iff`: `u →_Audio v ↔ u ∈ W_day-one ∧ v = C(u)`.
- `translates_audioPlus_iff`: `u →_{Audio_+} v ↔ ValidPlus u ∧ v = C_+(u)`.
- `inputLang_audioPlus_iff`: `L_in(Audio_+)` is the set of words over `B` with no `aaaa` and no
  `a ◇^+ a` subwords (main.tex:513).
- `isSplitting_iff_mem_inputLang_pow` (Lemma 2, `lem:splitting`, main.tex:587–595): a word
  `x ∈ B^*` is a splitting iff `Audio_+^n` accepts `x` for all `n ≥ 0`.
-/

public section

namespace Papers.arxiv_2409_20341

/-- State type of the audioactive transducer `Audio` (Figure 6) and augmented transducer `Audio_+`
(Figure 7): exactly `28` states (`4` accept states, `4` post-counter states, `2` bridge states,
`2` initial states, and `4 × 4 = 16` internal bounded-counter states). -/
inductive AudioState : Type
  | accept (a : Sym)
  | after (a : Sym)
  | n12
  | n3d
  | p12
  | p3d
  | cnt11 (a : Sym)
  | cnt21 (a : Sym)
  | cnt31 (a : Sym)
  | cnt32 (a : Sym)
  deriving DecidableEq, Repr

instance instFintypeAudioState : Fintype AudioState where
  elems :=
    {.accept .one, .accept .two, .accept .three, .accept .d,
     .after .one, .after .two, .after .three, .after .d,
     .n12, .n3d, .p12, .p3d,
     .cnt11 .one, .cnt11 .two, .cnt11 .three, .cnt11 .d,
     .cnt21 .one, .cnt21 .two, .cnt21 .three, .cnt21 .d,
     .cnt31 .one, .cnt31 .two, .cnt31 .three, .cnt31 .d,
     .cnt32 .one, .cnt32 .two, .cnt32 .three, .cnt32 .d}
  complete q := by
    cases q with
    | accept a | after a | cnt11 a | cnt21 a | cnt31 a | cnt32 a => cases a <;> decide
    | n12 | n3d | p12 | p3d => decide

/-- `Audio` and `Audio_+` have exactly 28 states (Figure 6, main.tex:473). -/
theorem card_audioState : Fintype.card AudioState = 28 := by decide

/-- The ε-transitions shared by `Audio` (Figure 6) and `Audio_+` (Figure 7). -/
private def audioEpsStep (q₁ q₂ : AudioState) : Prop :=
  (q₁ = .p12 ∧ (q₂ = .accept .one ∨ q₂ = .accept .two)) ∨
  (q₁ = .p3d ∧ (q₂ = .accept .three ∨ q₂ = .accept .d)) ∨
  (q₁ = .after .one ∧ (q₂ = .accept .two ∨ q₂ = .n12)) ∨
  (q₁ = .after .two ∧ (q₂ = .accept .one ∨ q₂ = .n12)) ∨
  (q₁ = .after .three ∧ (q₂ = .accept .d ∨ q₂ = .n3d)) ∨
  (q₁ = .after .d ∧ (q₂ = .accept .three ∨ q₂ = .n3d)) ∨
  (q₁ = .n12 ∧ q₂ = .p3d) ∨
  (q₁ = .n3d ∧ q₂ = .p12)

/-- The bounded-counter transitions for symbol `a` (identifying `init` with `.accept a` and `final`
with `.after a`), parameterized by an embedding `emb : Sym → X`. -/
private def audioCounterStep {X : Type} (emb : Sym → X)
    (q₁ : AudioState) (x y : Option X) (q₂ : AudioState) : Prop :=
  ∃ a : Sym,
    (q₁ = .accept a ∧ q₂ = .cnt11 a ∧ x = some (emb a) ∧ y = some (emb .one)) ∨
    (q₁ = .accept a ∧ q₂ = .cnt21 a ∧ x = some (emb a) ∧ y = some (emb .two)) ∨
    (q₁ = .accept a ∧ q₂ = .cnt31 a ∧ x = some (emb a) ∧ y = some (emb .three)) ∨
    (q₁ = .cnt11 a ∧ q₂ = .after a ∧ x = none ∧ y = some (emb a)) ∨
    (q₁ = .cnt21 a ∧ q₂ = .after a ∧ x = some (emb a) ∧ y = some (emb a)) ∨
    (q₁ = .cnt31 a ∧ q₂ = .cnt32 a ∧ x = some (emb a) ∧ y = some (emb a)) ∨
    (q₁ = .cnt32 a ∧ q₂ = .after a ∧ x = some (emb a) ∧ y = none)

/-- The 28-state "audioactive" transducer `Audio` (Figure 6, Section 3.1). -/
def audioTransducer : FST AudioState Sym Sym where
  step q₁ x y q₂ :=
    (x = none ∧ y = none ∧ audioEpsStep q₁ q₂) ∨ audioCounterStep id q₁ x y q₂
  initial := {.p12, .p3d}
  final := { q | ∃ a : Sym, q = .accept a }

/-- The 28-state "augmented audioactive" transducer `Audio_+` (Figure 7, Section 3.2), extending
`Audio` with `◇ | ◇` self-loops on the four accepting states. -/
def audioPlusTransducer : FST AudioState AugSym AugSym where
  step q₁ x y q₂ :=
    (x = none ∧ y = none ∧ audioEpsStep q₁ q₂) ∨
    audioCounterStep WithMark.sym q₁ x y q₂ ∨
    (∃ a : Sym, q₁ = .accept a ∧ q₂ = .accept a ∧ x = some .mark ∧ y = some .mark)
  initial := {.p12, .p3d}
  final := { q | ∃ a : Sym, q = .accept a }

/-- A word `w ∈ B^*` is valid for one step of `Audio_+` iff its stripped word lies in `W_day-one`
and `C` distributes over its `◇`-delimited blocks. -/
def ValidPlus (w : List AugSym) : Prop :=
  WithMark.strip w ∈ DayOne ∧
    audioactive (WithMark.strip w) = ((splitBlocks w).map audioactive).flatten

theorem validPlus_iff {w : List AugSym} :
    ValidPlus w ↔ WithMark.strip w ∈ DayOne ∧
      audioactive (WithMark.strip w) = ((splitBlocks w).map audioactive).flatten := Iff.rfl

private theorem eps_after_to_accept_gen {X : Type} {T : FST AudioState X X}
    (heps : ∀ q₁ q₂, audioEpsStep q₁ q₂ → T.Path q₁ [] [] q₂)
    (a b : Sym) (hab : a ≠ b) :
    T.Path (AudioState.after a) [] [] (AudioState.accept b) := by
  have h12 : T.Path .n12 [] [] .p3d := heps _ _ (by simp [audioEpsStep])
  have h3d : T.Path .n3d [] [] .p12 := heps _ _ (by simp [audioEpsStep])
  cases a <;> cases b
  · exact absurd rfl hab
  · exact heps _ _ (by simp [audioEpsStep])
  · exact (heps _ _ (by simp [audioEpsStep])).trans
      (h12.trans (heps _ _ (by simp [audioEpsStep])))
  · exact (heps _ _ (by simp [audioEpsStep])).trans
      (h12.trans (heps _ _ (by simp [audioEpsStep])))
  · exact heps _ _ (by simp [audioEpsStep])
  · exact absurd rfl hab
  · exact (heps _ _ (by simp [audioEpsStep])).trans
      (h12.trans (heps _ _ (by simp [audioEpsStep])))
  · exact (heps _ _ (by simp [audioEpsStep])).trans
      (h12.trans (heps _ _ (by simp [audioEpsStep])))
  · exact (heps _ _ (by simp [audioEpsStep])).trans
      (h3d.trans (heps _ _ (by simp [audioEpsStep])))
  · exact (heps _ _ (by simp [audioEpsStep])).trans
      (h3d.trans (heps _ _ (by simp [audioEpsStep])))
  · exact absurd rfl hab
  · exact heps _ _ (by simp [audioEpsStep])
  · exact (heps _ _ (by simp [audioEpsStep])).trans
      (h3d.trans (heps _ _ (by simp [audioEpsStep])))
  · exact (heps _ _ (by simp [audioEpsStep])).trans
      (h3d.trans (heps _ _ (by simp [audioEpsStep])))
  · exact heps _ _ (by simp [audioEpsStep])
  · exact absurd rfl hab

private theorem audioEps_after_to_accept (a b : Sym) (hab : a ≠ b) :
    audioTransducer.Path (AudioState.after a) [] [] (AudioState.accept b) :=
  eps_after_to_accept_gen
    (fun _ _ h ↦ FST.Path.single (a := none) (b := none) (Or.inl ⟨rfl, rfl, h⟩)) a b hab

private theorem audioPlusEps_after_to_accept (a b : Sym) (hab : a ≠ b) :
    audioPlusTransducer.Path (AudioState.after a) [] [] (AudioState.accept b) :=
  eps_after_to_accept_gen
    (fun _ _ h ↦ FST.Path.single (a := none) (b := none) (Or.inl ⟨rfl, rfl, h⟩)) a b hab

private theorem audioEps_init_to_accept (a : Sym) :
    ∃ q₀ ∈ ({AudioState.p12, AudioState.p3d} : Set AudioState), audioEpsStep q₀ (.accept a) := by
  cases a with
  | one => exact ⟨.p12, Or.inl rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩
  | two => exact ⟨.p12, Or.inl rfl, Or.inl ⟨rfl, Or.inr rfl⟩⟩
  | three => exact ⟨.p3d, Or.inr rfl, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
  | d => exact ⟨.p3d, Or.inr rfl, Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩

private theorem audioPlus_counter_path (a : Sym) (k : ℕ+) (hk : k.val ≤ 3) :
    audioPlusTransducer.Path (AudioState.accept a) (List.replicate k.val (.sym a))
      [.sym (projSym k), .sym a] (AudioState.after a) := by
  have hpos := k.pos
  have hcases : k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · rw [h1, projSym_eq_one_of_val h1]
    have s1 : audioPlusTransducer.step (.accept a) (some (.sym a)) (some (.sym .one)) (.cnt11 a) :=
      Or.inr (Or.inl ⟨a, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩)
    have s2 : audioPlusTransducer.step (.cnt11 a) none (some (.sym a)) (.after a) :=
      Or.inr (Or.inl ⟨a, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))⟩)
    exact FST.Path.cons s1 (FST.Path.cons s2 (FST.Path.nil (AudioState.after a)))
  · rw [h2, projSym_eq_two_of_val h2]
    have s1 : audioPlusTransducer.step (.accept a) (some (.sym a)) (some (.sym .two)) (.cnt21 a) :=
      Or.inr (Or.inl ⟨a, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩)
    have s2 : audioPlusTransducer.step (.cnt21 a) (some (.sym a)) (some (.sym a)) (.after a) :=
      Or.inr (Or.inl ⟨a, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))⟩)
    exact FST.Path.cons s1 (FST.Path.cons s2 (FST.Path.nil (AudioState.after a)))
  · rw [h3, projSym_eq_three_of_val h3]
    have s1 : audioPlusTransducer.step (.accept a) (some (.sym a)) (some (.sym .three))
        (.cnt31 a) := Or.inr (Or.inl ⟨a, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))⟩)
    have s2 : audioPlusTransducer.step (.cnt31 a) (some (.sym a)) (some (.sym a)) (.cnt32 a) :=
      Or.inr (Or.inl ⟨a, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))⟩)
    have s3 : audioPlusTransducer.step (.cnt32 a) (some (.sym a)) none (.after a) :=
      Or.inr (Or.inl ⟨a, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))))⟩)
    exact FST.Path.cons s1 (FST.Path.cons s2 (FST.Path.cons s3 (FST.Path.nil (AudioState.after a))))

private theorem audio_counter_path (a : Sym) (k : ℕ+) (hk : k.val ≤ 3) :
    audioTransducer.Path (AudioState.accept a) (List.replicate k.val a)
      [projSym k, a] (AudioState.after a) := by
  have hpos := k.pos
  have hcases : k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · rw [h1, projSym_eq_one_of_val h1]
    have s1 : audioTransducer.step (.accept a) (some a) (some .one) (.cnt11 a) :=
      Or.inr ⟨a, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    have s2 : audioTransducer.step (.cnt11 a) none (some a) (.after a) :=
      Or.inr ⟨a, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))⟩
    exact FST.Path.cons s1 (FST.Path.cons s2 (FST.Path.nil (AudioState.after a)))
  · rw [h2, projSym_eq_two_of_val h2]
    have s1 : audioTransducer.step (.accept a) (some a) (some .two) (.cnt21 a) :=
      Or.inr ⟨a, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
    have s2 : audioTransducer.step (.cnt21 a) (some a) (some a) (.after a) :=
      Or.inr ⟨a, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))⟩
    exact FST.Path.cons s1 (FST.Path.cons s2 (FST.Path.nil (AudioState.after a)))
  · rw [h3, projSym_eq_three_of_val h3]
    have s1 : audioTransducer.step (.accept a) (some a) (some .three) (.cnt31 a) :=
      Or.inr ⟨a, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))⟩
    have s2 : audioTransducer.step (.cnt31 a) (some a) (some a) (.cnt32 a) :=
      Or.inr ⟨a, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))⟩
    have s3 : audioTransducer.step (.cnt32 a) (some a) none (.after a) :=
      Or.inr ⟨a, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))))⟩
    exact FST.Path.cons s1 (FST.Path.cons s2 (FST.Path.cons s3 (FST.Path.nil (AudioState.after a))))

/-- Exact invariant for every suffix path in `Audio_+` ending at an accepting state. -/
private def audioPlusStateInv : AudioState → List AugSym → List AugSym → Prop
  | .accept a, u, v =>
      (WithMark.strip u = [] ∨ (WithMark.strip u).head? = some a) ∧
      ValidPlus u ∧ v = audioactivePlus u
  | .after a, u, v =>
      (WithMark.strip u = [] ∨ (WithMark.strip u).head? ≠ some a) ∧
      ValidPlus u ∧ v = audioactivePlus u
  | .n12, u, v =>
      (WithMark.strip u = [] ∨ (WithMark.strip u).head? = some .three ∨
        (WithMark.strip u).head? = some .d) ∧
      ValidPlus u ∧ v = audioactivePlus u
  | .n3d, u, v =>
      (WithMark.strip u = [] ∨ (WithMark.strip u).head? = some .one ∨
        (WithMark.strip u).head? = some .two) ∧
      ValidPlus u ∧ v = audioactivePlus u
  | .p12, u, v =>
      (WithMark.strip u = [] ∨ (WithMark.strip u).head? = some .one ∨
        (WithMark.strip u).head? = some .two) ∧
      ValidPlus u ∧ v = audioactivePlus u
  | .p3d, u, v =>
      (WithMark.strip u = [] ∨ (WithMark.strip u).head? = some .three ∨
        (WithMark.strip u).head? = some .d) ∧
      ValidPlus u ∧ v = audioactivePlus u
  | .cnt11 a, u, v =>
      ∃ v', v = .sym a :: v' ∧
        (WithMark.strip u = [] ∨ (WithMark.strip u).head? ≠ some a) ∧
        ValidPlus u ∧ v' = audioactivePlus u
  | .cnt21 a, u, v =>
      ∃ u' v', u = .sym a :: u' ∧ v = .sym a :: v' ∧
        (WithMark.strip u' = [] ∨ (WithMark.strip u').head? ≠ some a) ∧
        ValidPlus u' ∧ v' = audioactivePlus u'
  | .cnt31 a, u, v =>
      ∃ u' v', u = .sym a :: .sym a :: u' ∧ v = .sym a :: v' ∧
        (WithMark.strip u' = [] ∨ (WithMark.strip u').head? ≠ some a) ∧
        ValidPlus u' ∧ v' = audioactivePlus u'
  | .cnt32 a, u, v =>
      ∃ u', u = .sym a :: u' ∧
        (WithMark.strip u' = [] ∨ (WithMark.strip u').head? ≠ some a) ∧
        ValidPlus u' ∧ v = audioactivePlus u'

theorem validPlus_mark_cons (u : List AugSym) :
    ValidPlus (.mark :: u) ↔ ValidPlus u := by
  simp only [ValidPlus, WithMark.strip_mark, splitBlocks_mark, List.map_cons, audioactive_nil,
    List.flatten_cons, List.nil_append]

theorem audioactivePlus_mark_cons (u : List AugSym) :
    audioactivePlus (.mark :: u) = .mark :: audioactivePlus u := by
  rw [audioactivePlus_eq_joinBlocks, splitBlocks_mark, List.map_cons, audioactive_nil]
  cases h : splitBlocks u with
  | nil => exact absurd h (splitBlocks_ne_nil u)
  | cons b bs =>
    rw [List.map_cons, joinBlocks_cons_cons, audioactivePlus_eq_joinBlocks, h, List.map_cons]
    rfl

theorem validPlus_nil : ValidPlus [] := by
  refine ⟨?_, by simp [splitBlocks_nil]⟩
  rw [mem_dayOne_iff]
  intro a ⟨_, _, h⟩
  have := congrArg List.length h
  simp at this

private theorem runs_replicate_eq (a : Sym) (k : ℕ+) :
    runs (List.replicate k.val a) = [(k, a)] := by
  have haux : ∀ (m : ℕ) (j : ℕ+),
      runsAux a j (List.replicate m a) = [(⟨j.val + m, Nat.add_pos_left j.pos m⟩, a)] := by
    intro m
    induction m with
    | zero => intro j; rfl
    | succ m ih =>
      intro j
      simp only [List.replicate_succ, runsAux_cons, ↓reduceIte, ih (j + 1)]
      congr 2
      apply PNat.eq
      change j.val + 1 + m = j.val + (m + 1)
      omega
  have hpos := k.pos
  cases hn : k.val with
  | zero => omega
  | succ m =>
    rw [List.replicate_succ, runs_cons, haux m 1]
    congr 2
    apply PNat.eq
    change 1 + m = k.val
    omega

private theorem splitBlocks_replicate_append (n : ℕ) (x : Sym) (w : List AugSym) :
    splitBlocks (List.replicate n (.sym x) ++ w) =
      match splitBlocks w with
      | [] => [List.replicate n x]
      | b :: bs => (List.replicate n x ++ b) :: bs := by
  induction n with
  | zero =>
    cases h : splitBlocks w with
    | nil => exact absurd h (splitBlocks_ne_nil w)
    | cons b bs => simpa using h
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, splitBlocks_sym, ih]
    cases splitBlocks w with
    | nil => simp [List.replicate_succ]
    | cons b bs => simp [List.replicate_succ]

theorem validPlus_run_append (a : Sym) (k : ℕ+) (hk : k.val ≤ 3) (u : List AugSym)
    (hhead : WithMark.strip u = [] ∨ (WithMark.strip u).head? ≠ some a)
    (hval : ValidPlus u) :
    ValidPlus (List.replicate k.val (.sym a) ++ u) ∧
      audioactivePlus (List.replicate k.val (.sym a) ++ u) =
        [.sym (projSym k), .sym a] ++ audioactivePlus u := by
  have hstrip_rep : WithMark.strip (List.replicate k.val (.sym a)) = List.replicate k.val a := by
    induction k.val with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  have hlast_rep : (List.replicate k.val a).getLast? = some a := by
    have := k.pos
    cases hn : k.val with
    | zero => omega
    | succ m => simp [List.replicate_succ']
  have hne_pair : List.replicate k.val a = [] ∨ WithMark.strip u = [] ∨
      (List.replicate k.val a).getLast? ≠ (WithMark.strip u).head? := by
    rcases hhead with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by rw [hlast_rep]; exact Ne.symm h))
  have hruns_rep : runs (List.replicate k.val a) = [(k, a)] := runs_replicate_eq a k
  have haudio_rep : audioactive (List.replicate k.val a) = [projSym k, a] := by
    simp [audioactive_eq_flatMap_runs, hruns_rep]
  cases hsb : splitBlocks u with
  | nil => exact absurd hsb (splitBlocks_ne_nil u)
  | cons b bs =>
    have hb_ne : b = [] ∨ b.head? ≠ some a := by
      cases hb : b with
      | nil => exact Or.inl rfl
      | cons c b' =>
        right
        have hst : WithMark.strip u = (c :: b') ++ bs.flatten := by
          rw [← splitBlocks_flatten, hsb, hb]; simp
        rcases hhead with h0 | hne
        · rw [hst] at h0; simp at h0
        · rw [hst] at hne; simpa using hne
    have hrep_b : audioactive (List.replicate k.val a ++ b) =
        [projSym k, a] ++ audioactive b := by
      rw [audioactive_append_of_ne (List.replicate k.val a) b]
      · rw [haudio_rep]
      · rcases hb_ne with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by rw [hlast_rep]; exact Ne.symm h))
    have hsb_app : splitBlocks (List.replicate k.val (.sym a) ++ u) =
        (List.replicate k.val a ++ b) :: bs := by
      rw [splitBlocks_replicate_append, hsb]
    constructor
    · refine ⟨?_, ?_⟩
      · rw [mem_dayOne_iff_runs_le_three, WithMark.strip_append, hstrip_rep,
          runs_append_of_ne _ _ hne_pair, hruns_rep]
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hk
        · exact (mem_dayOne_iff_runs_le_three.mp hval.1) p hp'
      · rw [WithMark.strip_append, hstrip_rep, audioactive_append_of_ne _ _ hne_pair,
          haudio_rep, hsb_app, List.map_cons, List.flatten_cons, hrep_b, List.append_assoc]
        congr 1
        have h2 := hval.2
        rw [hsb, List.map_cons, List.flatten_cons] at h2
        exact h2
    · rw [audioactivePlus_eq_joinBlocks, audioactivePlus_eq_joinBlocks, hsb_app, hsb,
        List.map_cons, List.map_cons, hrep_b]
      cases bs with
      | nil => simp [joinBlocks_singleton]
      | cons b' bs' => simp [joinBlocks_cons_cons, List.append_assoc]

private theorem audioPlus_path_sound {q₁ q₂ : AudioState} {u v : List AugSym}
    (hp : audioPlusTransducer.Path q₁ u v q₂) (hq₂ : q₂ ∈ audioPlusTransducer.final) :
    audioPlusStateInv q₁ u v := by
  induction hp with
  | nil q =>
    rcases hq₂ with ⟨a, rfl⟩
    exact ⟨Or.inl rfl, validPlus_nil, rfl⟩
  | @cons q₁ q₂ q₃ x y u v hs _ ih =>
    have hinv := ih hq₂
    rcases hs with ⟨rfl, rfl, heps⟩ | ⟨a, hcnt⟩ | ⟨a, rfl, rfl, rfl, rfl⟩
    · simp only [Option.toList_none, List.nil_append]
      rcases heps with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hinv.1.imp_right Or.inl, hinv.2⟩
      · exact ⟨hinv.1.imp_right Or.inr, hinv.2⟩
      · exact ⟨hinv.1.imp_right Or.inl, hinv.2⟩
      · exact ⟨hinv.1.imp_right Or.inr, hinv.2⟩
      · exact ⟨hinv.1.imp_right (fun h ↦ by simp [h]), hinv.2⟩
      · exact ⟨hinv.1.imp_right (fun h ↦ by rcases h with h | h <;> simp [h]), hinv.2⟩
      · exact ⟨hinv.1.imp_right (fun h ↦ by simp [h]), hinv.2⟩
      · exact ⟨hinv.1.imp_right (fun h ↦ by rcases h with h | h <;> simp [h]), hinv.2⟩
      · exact ⟨hinv.1.imp_right (fun h ↦ by simp [h]), hinv.2⟩
      · exact ⟨hinv.1.imp_right (fun h ↦ by rcases h with h | h <;> simp [h]), hinv.2⟩
      · exact ⟨hinv.1.imp_right (fun h ↦ by simp [h]), hinv.2⟩
      · exact ⟨hinv.1.imp_right (fun h ↦ by rcases h with h | h <;> simp [h]), hinv.2⟩
      · exact hinv
      · exact hinv
    · rcases hcnt with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨v', rfl, hhead, hval, rfl⟩ := hinv
        have ⟨hv1, hv2⟩ := validPlus_run_append a 1 (by decide) u hhead hval
        exact ⟨Or.inr rfl, by simpa using hv1, by simpa [projSym_one] using hv2.symm⟩
      · obtain ⟨u', v', rfl, rfl, hhead, hval, rfl⟩ := hinv
        have ⟨hv1, hv2⟩ := validPlus_run_append a 2 (by decide) u' hhead hval
        exact ⟨Or.inr rfl, by simpa using hv1, by simpa [projSym_two] using hv2.symm⟩
      · obtain ⟨u', v', rfl, rfl, hhead, hval, rfl⟩ := hinv
        have ⟨hv1, hv2⟩ := validPlus_run_append a 3 (by decide) u' hhead hval
        exact ⟨Or.inr rfl, by simpa using hv1, by simpa [projSym_three] using hv2.symm⟩
      · exact ⟨v, rfl, hinv.1, hinv.2.1, hinv.2.2⟩
      · exact ⟨u, v, rfl, rfl, hinv.1, hinv.2.1, hinv.2.2⟩
      · obtain ⟨u', rfl, hhead, hval, hv_eq⟩ := hinv
        exact ⟨u', v, rfl, rfl, hhead, hval, hv_eq⟩
      · exact ⟨u, rfl, hinv.1, hinv.2.1, hinv.2.2⟩
    · simp only [Option.toList_some, List.singleton_append, audioPlusStateInv] at hinv ⊢
      exact ⟨by simpa using hinv.1, (validPlus_mark_cons u).mpr hinv.2.1,
        by rw [audioactivePlus_mark_cons, hinv.2.2]⟩

/-- Peel off the maximal leading run of `.sym a` from a marked word `u`. -/
@[expose] def peelLeading (a : Sym) : List AugSym → ℕ × List AugSym
  | .sym b :: rest =>
    if b = a then
      let p := peelLeading a rest
      (p.1 + 1, p.2)
    else (0, .sym b :: rest)
  | rest => (0, rest)

theorem peelLeading_spec (a : Sym) (u : List AugSym) :
    let p := peelLeading a u
    u = List.replicate p.1 (.sym a) ++ p.2 ∧
      ∀ rest, p.2 ≠ .sym a :: rest := by
  induction u with
  | nil => exact ⟨rfl, fun _ h ↦ by cases h⟩
  | cons x rest ih =>
    cases x with
    | mark => exact ⟨rfl, fun _ h ↦ by cases h⟩
    | sym b =>
      simp only [peelLeading]
      split_ifs with hba
      · subst hba
        obtain ⟨heq, hne⟩ := ih
        exact ⟨by rw [List.replicate_succ, List.cons_append, ← heq], hne⟩
      · exact ⟨rfl, fun _ h ↦ hba (WithMark.sym.inj (List.cons.inj h).1)⟩

theorem validPlus_peelLeading (a : Sym) (u : List AugSym) (hval : ValidPlus u)
    (hhead : u.head? = some (.sym a)) :
    let p := peelLeading a u
    1 ≤ p.1 ∧ p.1 ≤ 3 ∧
      (WithMark.strip p.2 = [] ∨ (WithMark.strip p.2).head? ≠ some a) ∧
      ValidPlus p.2 := by
  cases u with
  | nil => simp at hhead
  | cons x rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    obtain ⟨heq, hne_sym⟩ := peelLeading_spec a (.sym a :: rest)
    set p := peelLeading a (.sym a :: rest)
    have hp1_pos : 1 ≤ p.1 := by simp only [p, peelLeading, ↓reduceIte]; omega
    have hstrip_rep : WithMark.strip (List.replicate p.1 (.sym a)) = List.replicate p.1 a := by
      induction p.1 with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ih]
    have hblocks_eq : splitBlocks (.sym a :: rest) =
        match splitBlocks p.2 with
        | [] => [List.replicate p.1 a]
        | b :: bs => (List.replicate p.1 a ++ b) :: bs := by
      rw [heq, splitBlocks_replicate_append]
    have hhead_p2 : WithMark.strip p.2 = [] ∨ (WithMark.strip p.2).head? ≠ some a := by
      cases hp2 : p.2 with
      | nil => exact Or.inl rfl
      | cons y ys =>
        cases y with
        | sym c =>
          have hca : c ≠ a := fun h ↦ hne_sym ys (by rw [hp2, h])
          right; simp [hca]
        | mark =>
          by_cases hst : WithMark.strip ys = []
          · left; simpa using hst
          · right
            intro hst_a
            have hsb_p2 : splitBlocks (.mark :: ys) = [] :: splitBlocks ys := rfl
            rw [hp2, hsb_p2] at hblocks_eq
            have hlen := congrArg List.length hval.2
            rw [hblocks_eq, List.map_cons, List.flatten_cons, List.append_nil,
              List.length_append] at hlen
            have hst_all : WithMark.strip (.sym a :: rest) =
                List.replicate p.1 a ++ WithMark.strip ys := by
              rw [heq, WithMark.strip_append, hstrip_rep, hp2, WithMark.strip_mark]
            rw [hst_all] at hlen
            have hlast_rep : (List.replicate p.1 a).getLast? = some a := by
              cases hn : p.1 with
              | zero => omega
              | succ m => simp [List.replicate_succ']
            have hhead_ys : (WithMark.strip ys).head? = some a := by simpa using hst_a
            have hr := runs_append_same_length hlast_rep hhead_ys
            have hle_ys := audioactive_flatten_len_le (splitBlocks ys)
            rw [splitBlocks_flatten] at hle_ys
            rw [audioactive_length, audioactive_length] at hlen
            rw [audioactive_length] at hle_ys
            omega
    have hlast_rep : (List.replicate p.1 a).getLast? = some a := by
      cases hn : p.1 with
      | zero => omega
      | succ m => simp [List.replicate_succ']
    have hne_pair : List.replicate p.1 a = [] ∨ WithMark.strip p.2 = [] ∨
        (List.replicate p.1 a).getLast? ≠ (WithMark.strip p.2).head? := by
      rcases hhead_p2 with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by rw [hlast_rep]; exact Ne.symm h))
    let kp : ℕ+ := ⟨p.1, by omega⟩
    have hruns_rep : runs (List.replicate p.1 a) = [(kp, a)] := runs_replicate_eq a kp
    have hst_all : WithMark.strip (.sym a :: rest) =
        List.replicate p.1 a ++ WithMark.strip p.2 := by
      rw [heq, WithMark.strip_append, hstrip_rep]
    have hruns_all : runs (WithMark.strip (.sym a :: rest)) =
        (kp, a) :: runs (WithMark.strip p.2) := by
      rw [hst_all, runs_append_of_ne _ _ hne_pair, hruns_rep, List.singleton_append]
    have hp1_le : p.1 ≤ 3 := by
      have hday := mem_dayOne_iff_runs_le_three.mp hval.1
      exact hday _ (by rw [hruns_all]; exact List.mem_cons_self)
    have hday_p2 : WithMark.strip p.2 ∈ DayOne := by
      rw [mem_dayOne_iff_runs_le_three]
      intro q hq
      exact (mem_dayOne_iff_runs_le_three.mp hval.1) q
        (by rw [hruns_all]; exact List.mem_cons_of_mem _ hq)
    have hval_p2 : ValidPlus p.2 := by
      refine ⟨hday_p2, ?_⟩
      cases hsb : splitBlocks p.2 with
      | nil => exact absurd hsb (splitBlocks_ne_nil p.2)
      | cons b bs =>
        have hb_ne : b = [] ∨ b.head? ≠ some a := by
          cases hb : b with
          | nil => exact Or.inl rfl
          | cons c b' =>
            right
            have hst : WithMark.strip p.2 = (c :: b') ++ bs.flatten := by
              rw [← splitBlocks_flatten, hsb, hb]; simp
            rcases hhead_p2 with h0 | hne
            · rw [hst] at h0; simp at h0
            · rw [hst] at hne; simpa using hne
        have hrep_b : audioactive (List.replicate p.1 a ++ b) =
            audioactive (List.replicate p.1 a) ++ audioactive b := by
          apply audioactive_append_of_ne
          rcases hb_ne with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (by rw [hlast_rep]; exact Ne.symm h))
        have h2 := hval.2
        rw [hst_all, audioactive_append_of_ne _ _ hne_pair, hblocks_eq, hsb, List.map_cons,
          List.flatten_cons, hrep_b, List.append_assoc] at h2
        simpa [hsb] using List.append_cancel_left h2
    exact ⟨hp1_pos, hp1_le, hhead_p2, hval_p2⟩

private theorem audioPlus_path_complete (u : List AugSym) :
    ValidPlus u → ∀ a : Sym,
      (WithMark.strip u = [] ∨ (WithMark.strip u).head? = some a) →
      ∃ q₂ ∈ audioPlusTransducer.final,
        audioPlusTransducer.Path (AudioState.accept a) u (audioactivePlus u) q₂ := by
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    intro hval a hhead
    cases u with
    | nil =>
      exact ⟨AudioState.accept a, ⟨a, rfl⟩, FST.Path.nil (AudioState.accept a)⟩
    | cons x rest =>
      cases x with
      | mark =>
        have hval' : ValidPlus rest := (validPlus_mark_cons rest).mp hval
        have hhead' : WithMark.strip rest = [] ∨ (WithMark.strip rest).head? = some a := by
          simpa using hhead
        obtain ⟨q₂, hq₂, hp⟩ := ih rest.length (by simp [← hn]) rest rfl hval' a hhead'
        have hs : audioPlusTransducer.step (.accept a) (some .mark) (some .mark) (.accept a) :=
          Or.inr (Or.inr ⟨a, rfl, rfl, rfl, rfl⟩)
        refine ⟨q₂, hq₂, ?_⟩
        rw [audioactivePlus_mark_cons]
        exact FST.Path.cons hs hp
      | sym c =>
        have hca : c = a := by
          rcases hhead with h0 | h1
          · simp at h0
          · simpa using h1
        subst c
        obtain ⟨heq, _⟩ := peelLeading_spec a (.sym a :: rest)
        have hpeel := validPlus_peelLeading a (.sym a :: rest) hval rfl
        set p := peelLeading a (.sym a :: rest)
        obtain ⟨hp1_pos, hp1_le, hhead_p2, hval_p2⟩ := hpeel
        let k : ℕ+ := ⟨p.1, by omega⟩
        have hlt : p.2.length < n := by
          have := congrArg List.length heq
          simp only [List.length_cons, List.length_append, List.length_replicate] at this
          simp only [List.length_cons] at hn
          omega
        have hex_b : ∃ b : Sym, b ≠ a ∧
            (WithMark.strip p.2 = [] ∨ (WithMark.strip p.2).head? = some b) := by
          cases hst : WithMark.strip p.2 with
          | nil =>
            cases a with
            | one => exact ⟨.two, by decide, Or.inl rfl⟩
            | two => exact ⟨.one, by decide, Or.inl rfl⟩
            | three => exact ⟨.d, by decide, Or.inl rfl⟩
            | d => exact ⟨.three, by decide, Or.inl rfl⟩
          | cons b bs =>
            rcases hhead_p2 with h0 | hne
            · rw [hst] at h0; simp at h0
            · rw [hst] at hne
              exact ⟨b, fun hba ↦ hne (by simp [hba]), Or.inr (by simp)⟩
        obtain ⟨b, hba, hhead_b⟩ := hex_b
        obtain ⟨q₂, hq₂, hp_tail⟩ := ih p.2.length hlt p.2 rfl hval_p2 b hhead_b
        have hp_run := audioPlus_counter_path a k hp1_le
        have hp_eps := audioPlusEps_after_to_accept a b (Ne.symm hba)
        have hout : audioactivePlus (List.replicate p.1 (.sym a) ++ p.2) =
            [.sym (projSym k), .sym a] ++ audioactivePlus p.2 :=
          (validPlus_run_append a k hp1_le p.2 hhead_p2 hval_p2).2
        refine ⟨q₂, hq₂, ?_⟩
        rw [heq, hout]
        simpa [k] using (hp_run.trans hp_eps).trans hp_tail

/-- Exact characterization of `Audio_+` (Section 3.2): `u →_{Audio_+} v` iff `ValidPlus u` and
`v = C_+(u)`. -/
theorem translates_audioPlus_iff (u v : List AugSym) :
    audioPlusTransducer.Translates u v ↔ ValidPlus u ∧ v = audioactivePlus u := by
  rw [FST.translates_iff]
  constructor
  · rintro ⟨q₁, hq₁, q₂, hq₂, hp⟩
    have hinv := audioPlus_path_sound hp hq₂
    rcases hq₁ with rfl | rfl
    · exact hinv.2
    · exact hinv.2
  · rintro ⟨hval, rfl⟩
    have hex_a : ∃ a : Sym, WithMark.strip u = [] ∨ (WithMark.strip u).head? = some a := by
      cases WithMark.strip u with
      | nil => exact ⟨.one, Or.inl rfl⟩
      | cons a _ => exact ⟨a, Or.inr rfl⟩
    obtain ⟨a, ha⟩ := hex_a
    obtain ⟨q₀, hq₀, heps⟩ := audioEps_init_to_accept a
    obtain ⟨q₂, hq₂, hp⟩ := audioPlus_path_complete u hval a ha
    have hs : audioPlusTransducer.step q₀ none none (AudioState.accept a) :=
      Or.inl ⟨rfl, rfl, heps⟩
    have hinit : audioPlusTransducer.Path q₀ [] [] (AudioState.accept a) := FST.Path.single hs
    exact ⟨q₀, hq₀, q₂, hq₂, by simpa using hinit.trans hp⟩

theorem isPartialFunc_audioPlus : audioPlusTransducer.IsPartialFunc := by
  rw [FST.isPartialFunc_iff]
  intro u v₁ v₂ h₁ h₂
  rw [translates_audioPlus_iff] at h₁ h₂
  exact h₁.2.trans h₂.2.symm

/-- Exact characterization of `Audio_+^n`: `u →_{Audio_+^n} v` iff `u` stays valid for `n` steps
and `v = C_+^n(u)`. -/
theorem translates_audioPlus_pow_iff (n : ℕ) (u v : List AugSym) :
    (audioPlusTransducer.pow n).Translates u v ↔
      (∀ k < n, ValidPlus (audioactivePlus^[k] u)) ∧ v = audioactivePlus^[n] u := by
  induction n generalizing v with
  | zero =>
    simp [FST.translates_pow_zero, eq_comm]
  | succ n ih =>
    rw [FST.translates_pow_succ]
    constructor
    · rintro ⟨z, hz, hv⟩
      obtain ⟨hprev, rfl⟩ := (ih z).mp hz
      obtain ⟨hlast, rfl⟩ := (translates_audioPlus_iff _ v).mp hv
      refine ⟨fun k hk ↦ ?_, (Function.iterate_succ_apply' audioactivePlus n u).symm⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact hprev k hlt
      · exact hlast
    · rintro ⟨hall, rfl⟩
      refine ⟨audioactivePlus^[n] u, (ih _).mpr ⟨fun k hk ↦ hall k (Nat.lt_succ_of_lt hk), rfl⟩, ?_⟩
      rw [translates_audioPlus_iff, Function.iterate_succ_apply']
      exact ⟨hall n (Nat.lt_succ_self n), rfl⟩

theorem mem_inputLang_audioPlus_pow_iff (n : ℕ) (u : List AugSym) :
    u ∈ (audioPlusTransducer.pow n).inputLang ↔ ∀ k < n, ValidPlus (audioactivePlus^[k] u) := by
  simp only [FST.mem_inputLang_iff, translates_audioPlus_pow_iff, exists_eq_right]

/-- `C_+^n(w)` maps `splitBlocks w` componentwise by `C^n`. -/
theorem splitBlocks_audioactivePlus_iterate (n : ℕ) (w : List AugSym) :
    splitBlocks (audioactivePlus^[n] w) = (splitBlocks w).map (audioactive^[n]) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', splitBlocks_audioactivePlus, ih, List.map_map]
    exact List.map_congr_left fun _ _ ↦ (Function.iterate_succ_apply' audioactive n _).symm

/-- **Lemma 2 (`lem:splitting`, main.tex:587–595)**:
A word `x ∈ B^*` is a splitting if and only if `Audio_+^n` accepts `x` for all `n ≥ 0`. -/
theorem isSplitting_iff_mem_inputLang_pow (x : List AugSym) :
    IsSplitting x ↔ ∀ n : ℕ, x ∈ (audioPlusTransducer.pow n).inputLang := by
  rw [isSplitting_iff, splitsInto_iff]
  simp only [mem_inputLang_audioPlus_pow_iff]
  constructor
  · rintro ⟨hday, _, hsp⟩ n k _
    have hstrip_k : WithMark.strip (audioactivePlus^[k] x) =
        audioactive^[k] (WithMark.strip x) := by
      rw [← splitBlocks_flatten, splitBlocks_audioactivePlus_iterate, ← hsp k]
    refine ⟨?_, ?_⟩
    · rw [hstrip_k]
      cases k with
      | zero => exact hday
      | succ m => exact audioactive_iterate_mem_dayOne _ (m + 1) (by omega)
    · rw [hstrip_k, splitBlocks_audioactivePlus_iterate, List.map_map]
      have h1 := hsp (k + 1)
      rw [Function.iterate_succ_apply'] at h1
      have hmap : (splitBlocks x).map (audioactive ∘ audioactive^[k]) =
          (splitBlocks x).map (audioactive^[k + 1]) :=
        List.map_congr_left fun _ _ ↦ (Function.iterate_succ_apply' audioactive k _).symm
      rw [hmap]
      exact h1
  · intro hall
    have hvalid : ∀ k : ℕ, ValidPlus (audioactivePlus^[k] x) :=
      fun k ↦ hall (k + 1) k (Nat.lt_succ_self k)
    refine ⟨(hvalid 0).1, (splitBlocks_flatten x).symm, fun n ↦ ?_⟩
    induction n with
    | zero => simp
    | succ n ih =>
      have hstrip_n : WithMark.strip (audioactivePlus^[n] x) =
          audioactive^[n] (WithMark.strip x) := by
        rw [← splitBlocks_flatten, splitBlocks_audioactivePlus_iterate, ← ih]
      have hvn := (hvalid n).2
      rw [hstrip_n, splitBlocks_audioactivePlus_iterate, List.map_map] at hvn
      have hmap : (splitBlocks x).map (audioactive ∘ audioactive^[n]) =
          (splitBlocks x).map (audioactive^[n + 1]) :=
        List.map_congr_left fun _ _ ↦ (Function.iterate_succ_apply' audioactive n _).symm
      rw [Function.iterate_succ_apply', hvn, hmap]

/-- Exact characterization of `Audio` (Figure 6, Section 3.1): `u →_Audio v` iff
`u ∈ W_day-one` and `v = C(u)`. -/
theorem translates_audio_iff (u v : List Sym) :
    audioTransducer.Translates u v ↔ u ∈ DayOne ∧ v = audioactive u := by
  have hpath_to_plus : ∀ {q₁ q₂ : AudioState} {u' v' : List Sym},
      audioTransducer.Path q₁ u' v' q₂ →
      audioPlusTransducer.Path q₁ (WithMark.embed u') (WithMark.embed v') q₂ := by
    intro q₁ q₂ u' v' hp
    induction hp with
    | nil q => exact FST.Path.nil q
    | @cons s₁ s₂ s₃ a b u₁ v₁ hs _ ih =>
      have hs' : audioPlusTransducer.step s₁ (a.map WithMark.sym) (b.map WithMark.sym) s₂ := by
        rcases hs with ⟨rfl, rfl, heps⟩ | ⟨c, hcnt⟩
        · exact Or.inl ⟨rfl, rfl, heps⟩
        · rcases hcnt with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨c, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩)
          · exact Or.inr (Or.inl ⟨c, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩)
          · exact Or.inr (Or.inl ⟨c, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))⟩)
          · exact Or.inr (Or.inl ⟨c, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))⟩)
          · exact Or.inr (Or.inl ⟨c, Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))⟩)
          · exact Or.inr (Or.inl ⟨c, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))⟩)
          · exact Or.inr (Or.inl ⟨c, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))))⟩)
      have hp' := FST.Path.cons hs' ih
      cases a <;> cases b <;> simpa using hp'
  rw [FST.translates_iff]
  constructor
  · rintro ⟨q₁, hq₁, q₂, hq₂, hp⟩
    have htr : audioPlusTransducer.Translates (WithMark.embed u) (WithMark.embed v) :=
      (FST.translates_iff _).mpr ⟨q₁, hq₁, q₂, hq₂, hpath_to_plus hp⟩
    obtain ⟨hval, hv⟩ := (translates_audioPlus_iff _ _).mp htr
    have hday : u ∈ DayOne := by simpa using hval.1
    have hv' : WithMark.embed v = WithMark.embed (audioactive u) := by
      simpa [audioactivePlus_embed] using hv
    exact ⟨hday, WithMark.embed_injective hv'⟩
  · rintro ⟨hday, rfl⟩
    have hbuild : ∀ (rs : List (ℕ+ × Sym)),
        (∀ p ∈ rs, p.1.val ≤ 3) →
        (∀ i (hi : i + 1 < rs.length), (rs[i]'(Nat.lt_of_succ_lt hi)).2 ≠ (rs[i + 1]'hi).2) →
        ∀ (a : Sym), (rs = [] ∨ rs.head?.map Prod.snd = some a) →
        ∃ q₂ ∈ audioTransducer.final,
          audioTransducer.Path (AudioState.accept a) (expandRuns rs)
            (rs.flatMap fun p ↦ [projSym p.1, p.2]) q₂ := by
      intro rs
      induction rs with
      | nil =>
        intro _ _ a _
        exact ⟨AudioState.accept a, ⟨a, rfl⟩, FST.Path.nil (AudioState.accept a)⟩
      | cons p rest ih =>
        intro hle hadj a ha
        have hpa : p.2 = a := by
          rcases ha with h0 | h1
          · cases h0
          · simpa using h1
        subst hpa
        have hp_le : p.1.val ≤ 3 := hle p List.mem_cons_self
        have hrest_le : ∀ q ∈ rest, q.1.val ≤ 3 := fun q hq ↦ hle q (List.mem_cons_of_mem _ hq)
        have hrest_adj : ∀ i (hi : i + 1 < rest.length),
            (rest[i]'(Nat.lt_of_succ_lt hi)).2 ≠ (rest[i + 1]'hi).2 := by
          intro i hi
          have := hadj (i + 1) (by simpa using hi)
          simpa only [List.getElem_cons_succ] using this
        have hex_b : ∃ b : Sym, b ≠ p.2 ∧ (rest = [] ∨ rest.head?.map Prod.snd = some b) := by
          cases rest with
          | nil =>
            cases p.2 with
            | one => exact ⟨.two, by decide, Or.inl rfl⟩
            | two => exact ⟨.one, by decide, Or.inl rfl⟩
            | three => exact ⟨.d, by decide, Or.inl rfl⟩
            | d => exact ⟨.three, by decide, Or.inl rfl⟩
          | cons q rest' =>
            have hne := hadj 0 (by simp)
            exact ⟨q.2, Ne.symm (by simpa using hne), Or.inr rfl⟩
        obtain ⟨b, hba, hb⟩ := hex_b
        obtain ⟨q₂, hq₂, hp_tail⟩ := ih hrest_le hrest_adj b hb
        have hp_run := audio_counter_path p.2 p.1 hp_le
        have hp_eps := audioEps_after_to_accept p.2 b (Ne.symm hba)
        refine ⟨q₂, hq₂, ?_⟩
        simpa [expandRuns_cons] using (hp_run.trans hp_eps).trans hp_tail
    have hle := mem_dayOne_iff_runs_le_three.mp hday
    have hadj := runs_adj_ne u
    have hex_a : ∃ a : Sym, runs u = [] ∨ (runs u).head?.map Prod.snd = some a := by
      cases runs u with
      | nil => exact ⟨.one, Or.inl rfl⟩
      | cons p _ => exact ⟨p.2, Or.inr rfl⟩
    obtain ⟨a, ha⟩ := hex_a
    obtain ⟨q₀, hq₀, heps⟩ := audioEps_init_to_accept a
    obtain ⟨q₂, hq₂, hp⟩ := hbuild (runs u) hle hadj a ha
    rw [expandRuns_runs u] at hp
    have hs : audioTransducer.step q₀ none none (AudioState.accept a) := Or.inl ⟨rfl, rfl, heps⟩
    have hinit : audioTransducer.Path q₀ [] [] (AudioState.accept a) := FST.Path.single hs
    exact ⟨q₀, hq₀, q₂, hq₂, by simpa [audioactive_eq_flatMap_runs] using hinit.trans hp⟩

theorem inputLang_audio : audioTransducer.inputLang = DayOne := by
  ext u
  simp only [FST.mem_inputLang_iff, translates_audio_iff, exists_eq_right]

theorem translates_audio_pow_iff (n : ℕ) (u v : List Sym) :
    (audioTransducer.pow n).Translates u v ↔
      (n = 0 ∨ u ∈ DayOne) ∧ v = audioactive^[n] u := by
  induction n generalizing v with
  | zero =>
    simp [FST.translates_pow_zero, eq_comm]
  | succ n ih =>
    rw [FST.translates_pow_succ]
    constructor
    · rintro ⟨z, hz, hv⟩
      obtain ⟨hprev, rfl⟩ := (ih z).mp hz
      obtain ⟨hday, rfl⟩ := (translates_audio_iff _ v).mp hv
      refine ⟨Or.inr ?_, (Function.iterate_succ_apply' audioactive n u).symm⟩
      rcases hprev with rfl | hu
      · exact hday
      · exact hu
    · rintro ⟨hday, rfl⟩
      have hu : u ∈ DayOne := by
        rcases hday with h | h
        · cases h
        · exact h
      refine ⟨audioactive^[n] u, (ih _).mpr ⟨Or.inr hu, rfl⟩, ?_⟩
      rw [translates_audio_iff, Function.iterate_succ_apply']
      refine ⟨?_, rfl⟩
      cases n with
      | zero => exact hu
      | succ m => exact audioactive_iterate_mem_dayOne u (m + 1) (by omega)

private theorem strip_replicate_mark (m : ℕ) :
    WithMark.strip (List.replicate m (WithMark.mark : AugSym)) = [] := by
  induction m with
  | zero => rfl
  | succ j ih => simpa [List.replicate_succ] using ih

/-- Characterization of `L_in(Audio_+)` (Section 3.2, main.tex:513): words over `B` with no
`aaaa` subword and no `a ◇^+ a` subword. -/
theorem inputLang_audioPlus_iff (w : List AugSym) :
    w ∈ audioPlusTransducer.inputLang ↔
      (∀ a : Sym, ¬ ([WithMark.sym a, .sym a, .sym a, .sym a] <:+: w)) ∧
      (∀ a : Sym, ∀ k : ℕ, 1 ≤ k →
        ¬ ([WithMark.sym a] ++ List.replicate k .mark ++ [.sym a] <:+: w)) := by
  rw [FST.mem_inputLang_iff]
  simp only [translates_audioPlus_iff, exists_eq_right]
  constructor
  · intro hval
    constructor
    · intro a ⟨p, s, heq⟩
      have hst : [a, a, a, a] <:+: WithMark.strip w := by
        refine ⟨WithMark.strip p, WithMark.strip s, ?_⟩
        rw [← heq]
        simp
      exact (mem_dayOne_iff.mp hval.1) a hst
    · intro a k hk ⟨p, s, heq⟩
      cases hk' : k with
      | zero => omega
      | succ m =>
        have hw_eq : w = (p ++ [WithMark.sym a]) ++ [.mark] ++
            (List.replicate m .mark ++ [.sym a] ++ s) := by
          rw [← heq, hk', List.replicate_succ]
          simp [List.append_assoc]
        have hsb := splitBlocks_append_mark (p ++ [.sym a])
          (List.replicate m .mark ++ [.sym a] ++ s)
        rw [← hw_eq] at hsb
        set L₁ := splitBlocks (p ++ [.sym a])
        set L₂ := splitBlocks (List.replicate m .mark ++ [.sym a] ++ s)
        have hlen_eq := congrArg List.length hval.2
        rw [hsb, List.map_append, List.flatten_append, List.length_append] at hlen_eq
        have hst_eq : WithMark.strip w = L₁.flatten ++ L₂.flatten := by
          rw [← splitBlocks_flatten, hsb, List.flatten_append]
        have hL1_last : L₁.flatten.getLast? = some a := by
          rw [splitBlocks_flatten, WithMark.strip_append]; simp
        have hL2_head : L₂.flatten.head? = some a := by
          rw [splitBlocks_flatten, WithMark.strip_append, WithMark.strip_append]
          simp [strip_replicate_mark]
        have hle1 := audioactive_flatten_len_le L₁
        have hle2 := audioactive_flatten_len_le L₂
        have hr := runs_append_same_length hL1_last hL2_head
        rw [hst_eq, audioactive_length] at hlen_eq
        rw [audioactive_length] at hle1 hle2
        omega
  · rintro ⟨hno4, hnomark⟩
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | _ n ih =>
      cases w with
      | nil => exact validPlus_nil
      | cons x rest =>
        cases x with
        | mark =>
          rw [validPlus_mark_cons]
          exact ih rest.length (by simp [← hn]) rest
            (fun a h ↦ hno4 a (List.infix_cons h))
            (fun a k hk h ↦ hnomark a k hk (List.infix_cons h)) rfl
        | sym a =>
          obtain ⟨heq, hne_sym⟩ := peelLeading_spec a (.sym a :: rest)
          set p := peelLeading a (.sym a :: rest)
          have hp1_pos : 1 ≤ p.1 := by simp only [p, peelLeading, ↓reduceIte]; omega
          have hp1_le : p.1 ≤ 3 := by
            by_contra hgt
            have hrep : List.replicate p.1 (WithMark.sym a) =
                [WithMark.sym a, .sym a, .sym a, .sym a] ++
                  List.replicate (p.1 - 4) (WithMark.sym a) := by
              rw [show [WithMark.sym a, .sym a, .sym a, .sym a] =
                List.replicate 4 (WithMark.sym a) from rfl, ← List.replicate_add]
              congr 1; omega
            rw [hrep, List.append_assoc] at heq
            exact hno4 a ⟨[], List.replicate (p.1 - 4) (.sym a) ++ p.2, heq.symm⟩
          have hlt : p.2.length < n := by
            have := congrArg List.length heq
            simp only [List.length_cons, List.length_append, List.length_replicate] at this
            simp only [List.length_cons] at hn
            omega
          have hp2_inf : p.2 <:+: WithMark.sym a :: rest :=
            ⟨List.replicate p.1 (.sym a), [], by simpa using heq.symm⟩
          have hval_p2 : ValidPlus p.2 :=
            ih p.2.length hlt p.2
              (fun b h ↦ hno4 b (List.IsInfix.trans h hp2_inf))
              (fun b k hk h ↦ hnomark b k hk (List.IsInfix.trans h hp2_inf)) rfl
          have hhead_p2 : WithMark.strip p.2 = [] ∨ (WithMark.strip p.2).head? ≠ some a := by
            cases hp2 : p.2 with
            | nil => exact Or.inl rfl
            | cons y ys =>
              cases y with
              | sym b =>
                have hba : b ≠ a := fun h ↦ hne_sym ys (by rw [hp2, h])
                right; simp [hba]
              | mark =>
                have hmarks : ∀ (zs : List AugSym),
                    ∃ m zs', zs = List.replicate m .mark ++ zs' ∧ ∀ r, zs' ≠ .mark :: r := by
                  intro zs
                  induction zs with
                  | nil => exact ⟨0, [], rfl, fun _ h ↦ by cases h⟩
                  | cons c zs' ihz =>
                    cases c with
                    | mark =>
                      obtain ⟨m, r, hr, hne⟩ := ihz
                      exact ⟨m + 1, r, by rw [List.replicate_succ, List.cons_append, ← hr], hne⟩
                    | sym b =>
                      exact ⟨0, .sym b :: zs', rfl, fun _ h ↦ by cases h⟩
                obtain ⟨m, zs', hzs, hne_m⟩ := hmarks ys
                cases zs' with
                | nil =>
                  left
                  simp [hzs, strip_replicate_mark]
                | cons z zs'' =>
                  cases z with
                  | mark => exact absurd rfl (hne_m zs'')
                  | sym b =>
                    right
                    intro hba
                    simp only [WithMark.strip_mark, hzs, WithMark.strip_append,
                      strip_replicate_mark, List.nil_append, WithMark.strip_sym, List.head?_cons,
                      Option.some.injEq] at hba
                    subst b
                    have hrep_split : List.replicate p.1 (WithMark.sym a) =
                        List.replicate (p.1 - 1) (WithMark.sym a) ++ [.sym a] := by
                      cases hn1 : p.1 with
                      | zero => omega
                      | succ j => simp [List.replicate_succ']
                    rw [hrep_split, hp2, hzs] at heq
                    refine hnomark a (m + 1) (by omega)
                      ⟨List.replicate (p.1 - 1) (.sym a), zs'', ?_⟩
                    rw [List.replicate_succ]
                    simpa [List.append_assoc] using heq.symm
          have hfin := (validPlus_run_append a ⟨p.1, by omega⟩ hp1_le p.2 hhead_p2 hval_p2).1
          simpa [← heq] using hfin

end Papers.arxiv_2409_20341
