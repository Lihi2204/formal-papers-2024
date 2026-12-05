module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tithi Dwary, K. V. Krishna,
   "Word-Representability of Graphs with respect to Split Recomposition", arXiv:2401.01954 (v1),
   https://arxiv.org/abs/2401.01954. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Words, Alternation, and Cyclic Uniform Word-Representability

This module formalizes words over a vertex set, subword projections $w_B$, strict alternation of
pairs of letters, $k$-uniform words, and cyclic rotation invariance of $k$-uniform alternation
(Kitaev–Pyatkin 2008, Proposition 5), following Section 2 of Tithi Dwary and K. V. Krishna,
*Word-Representability of Graphs with respect to Split Recomposition* (`arXiv:2401.01954v1`).

## Main declarations

- `Papers.arxiv_2401_01954.subword`: subword projection $w_B$.
- `Papers.arxiv_2401_01954.Alternates`: alternation predicate for two distinct letters in a word.
- `Papers.arxiv_2401_01954.IsWordRepresentedBy`,
  `Papers.arxiv_2401_01954.IsWordRepresentable`,
  `Papers.arxiv_2401_01954.IsKUniform`,
  `Papers.arxiv_2401_01954.IsKWordRepresentable`: word-representability and $k$-uniform
  word-representability.
- `Papers.arxiv_2401_01954.IsKUniform.alternates_append_rotate`: cyclic rotation invariance of
  alternation in $k$-uniform words (Kitaev–Pyatkin 2008, Proposition 5).

## Source correspondence

- Section 2 (`paper.tex`, lines 83–88): `subword`, `Alternates`,
  `IsWordRepresentedBy`, `IsWordRepresentable`, `IsKUniform`, `IsKWordRepresentable`, and
  cyclic invariance of uniform representations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

section SubwordAndAlternation

variable {V : Type*}

/-- The subword $w_B$ of a word $w$ over $V$ consisting of all occurrences of letters in $B$. -/
noncomputable def subword (w : List V) (B : Set V) : List V := by
  classical exact w.filter (fun x ↦ decide (x ∈ B))

lemma subword_def (w : List V) (B : Set V) :
    subword w B = @List.filter V (fun x ↦ @decide (x ∈ B) (Classical.propDecidable _)) w :=
  rfl

@[simp] theorem subword_nil (B : Set V) : subword ([] : List V) B = [] := by
  simp [subword_def]

theorem subword_cons_of_mem {x : V} (w : List V) {B : Set V} (hx : x ∈ B) :
    subword (x :: w) B = x :: subword w B := by
  simp [subword_def, hx]

theorem subword_cons_of_notMem {x : V} (w : List V) {B : Set V} (hx : x ∉ B) :
    subword (x :: w) B = subword w B := by
  simp [subword_def, hx]

@[simp] theorem subword_append (w₁ w₂ : List V) (B : Set V) :
    subword (w₁ ++ w₂) B = subword w₁ B ++ subword w₂ B := by
  simp [subword_def, List.filter_append]

@[simp] theorem subword_flatten (ws : List (List V)) (B : Set V) :
    subword ws.flatten B = (ws.map (fun w ↦ subword w B)).flatten := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [ih]

theorem subword_subword (w : List V) (A B : Set V) :
    subword (subword w A) B = subword w (A ∩ B) := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
    · rw [subword_cons_of_mem _ hxA, subword_cons_of_mem _ hxB,
        subword_cons_of_mem (B := A ∩ B) _ ⟨hxA, hxB⟩, ih]
    · rw [subword_cons_of_mem _ hxA, subword_cons_of_notMem _ hxB,
        subword_cons_of_notMem (B := A ∩ B) _ (fun h ↦ hxB h.2), ih]
    · rw [subword_cons_of_notMem _ hxA,
        subword_cons_of_notMem (B := A ∩ B) _ (fun h ↦ hxA h.1), ih]
    · rw [subword_cons_of_notMem _ hxA,
        subword_cons_of_notMem (B := A ∩ B) _ (fun h ↦ hxA h.1), ih]

@[simp] theorem mem_subword_iff {x : V} {w : List V} {B : Set V} :
    x ∈ subword w B ↔ x ∈ w ∧ x ∈ B := by
  simp [subword_def]

theorem subword_sublist (w : List V) (B : Set V) : List.Sublist (subword w B) w := by
  simp [subword_def, List.filter_sublist]

theorem count_subword_of_mem [DecidableEq V] {x : V} (w : List V) {B : Set V} (hx : x ∈ B) :
    (subword w B).count x = w.count x := by
  induction w with
  | nil => simp
  | cons y ys ih =>
    by_cases hy : y ∈ B
    · rw [subword_cons_of_mem _ hy]
      simp [List.count_cons, ih]
    · rw [subword_cons_of_notMem _ hy]
      have hxy : y ≠ x := fun h ↦ hy (h ▸ hx)
      simp [List.count_cons, beq_eq_false_iff_ne.mpr hxy, ih]

theorem count_subword_of_notMem [DecidableEq V] {x : V} (w : List V) {B : Set V} (hx : x ∉ B) :
    (subword w B).count x = 0 := by
  rw [List.count_eq_zero]
  intro hmem
  exact hx (mem_subword_iff.mp hmem).2

@[simp] theorem subword_univ (w : List V) : subword w Set.univ = w := by
  simp [subword_def]

@[simp] theorem subword_empty (w : List V) : subword w ∅ = [] := by
  simp [subword_def]

theorem subword_map {W : Type*} (f : V → W) (w : List V) (B : Set W) :
    subword (w.map f) B = (subword w (f ⁻¹' B)).map f := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : f x ∈ B
    · rw [List.map_cons, subword_cons_of_mem _ hx,
        subword_cons_of_mem _ (show x ∈ f ⁻¹' B from hx), List.map_cons, ih]
    · rw [List.map_cons, subword_cons_of_notMem _ hx,
        subword_cons_of_notMem _ (show x ∉ f ⁻¹' B from hx), ih]

/-- Two distinct letters $a$ and $b$ *alternate* in a word $w$ if both appear in $w$ and the
projected subword $w_{\{a, b\}}$ has no two consecutive identical letters (so it is of the form
$abab\cdots$ or $baba\cdots$ of length at least $2$). -/
def Alternates (w : List V) (a b : V) : Prop :=
  a ≠ b ∧ a ∈ w ∧ b ∈ w ∧ (subword w {a, b}).IsChain (· ≠ ·)

lemma alternates_def (w : List V) (a b : V) :
    Alternates w a b = (a ≠ b ∧ a ∈ w ∧ b ∈ w ∧ (subword w {a, b}).IsChain (· ≠ ·)) :=
  rfl

theorem Alternates.ne {w : List V} {a b : V} (h : Alternates w a b) : a ≠ b := h.1

theorem Alternates.mem_left {w : List V} {a b : V} (h : Alternates w a b) : a ∈ w := h.2.1

theorem Alternates.mem_right {w : List V} {a b : V} (h : Alternates w a b) : b ∈ w := h.2.2.1

theorem Alternates.isChain {w : List V} {a b : V} (h : Alternates w a b) :
    (subword w {a, b}).IsChain (· ≠ ·) := h.2.2.2

theorem Alternates.symm {w : List V} {a b : V} (h : Alternates w a b) : Alternates w b a := by
  refine ⟨h.1.symm, h.2.2.1, h.2.1, ?_⟩
  simpa only [Set.pair_comm] using h.2.2.2

theorem alternates_comm {w : List V} {a b : V} : Alternates w a b ↔ Alternates w b a :=
  ⟨Alternates.symm, Alternates.symm⟩

theorem alternates_iff_of_subword_eq {w w' : List V} {a b : V}
    (hsub : subword w {a, b} = subword w' {a, b}) :
    Alternates w a b ↔ Alternates w' a b := by
  have ha : a ∈ w ↔ a ∈ w' := by
    have h := congrArg (a ∈ ·) hsub
    simpa [mem_subword_iff] using h
  have hb : b ∈ w ↔ b ∈ w' := by
    have h := congrArg (b ∈ ·) hsub
    simpa [mem_subword_iff] using h
  simp only [Alternates, ha, hb, hsub]

theorem not_alternates_of_infix_pair {w : List V} {a b x : V}
    (hinf : [x, x] <:+: subword w {a, b}) : ¬ Alternates w a b := by
  intro halt
  have hc := halt.isChain.infix hinf
  rw [List.isChain_cons_cons] at hc
  exact hc.1 rfl

theorem alternates_map_iff {W : Type*} {f : V → W} (hf : Function.Injective f)
    {w : List V} {a b : V} :
    Alternates (w.map f) (f a) (f b) ↔ Alternates w a b := by
  have hpre : f ⁻¹' {f a, f b} = {a, b} := by
    ext x
    simp [hf.eq_iff]
  simp only [Alternates, hf.ne_iff, List.mem_map, subword_map, hpre, List.isChain_map]
  constructor
  · rintro ⟨hne, ⟨a', ha', hfa⟩, ⟨b', hb', hfb⟩, hch⟩
    exact ⟨hne, hf hfa ▸ ha', hf hfb ▸ hb', hch⟩
  · rintro ⟨hne, ha, hb, hch⟩
    exact ⟨hne, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hch⟩

/-- Canonical $k$-fold alternating word $ab\cdots ab$ of length $2k$. -/
def altPairList (a b : V) : ℕ → List V
  | 0 => []
  | k + 1 => a :: b :: altPairList a b k

@[simp] theorem altPairList_zero (a b : V) : altPairList a b 0 = [] := rfl

@[simp] theorem altPairList_succ (a b : V) (k : ℕ) :
    altPairList a b (k + 1) = a :: b :: altPairList a b k := rfl

theorem altPairList_length (a b : V) (k : ℕ) : (altPairList a b k).length = 2 * k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]; omega

theorem altPairList_isChain {a b : V} (hab : a ≠ b) (k : ℕ) :
    (altPairList a b k).IsChain (· ≠ ·) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp [hab]
    | succ k =>
      simp only [altPairList_succ] at ih ⊢
      exact List.isChain_cons_cons.mpr ⟨hab, List.isChain_cons_cons.mpr ⟨hab.symm, ih⟩⟩

theorem mem_altPairList_left {a b : V} {k : ℕ} (hk : 1 ≤ k) : a ∈ altPairList a b k := by
  cases k with
  | zero => omega
  | succ k => simp

theorem mem_altPairList_right {a b : V} {k : ℕ} (hk : 1 ≤ k) : b ∈ altPairList a b k := by
  cases k with
  | zero => omega
  | succ k => simp

theorem alternates_of_subword_eq_altPairList {w : List V} {a b : V} (hab : a ≠ b) {k : ℕ}
    (hk : 1 ≤ k) (hsub : subword w {a, b} = altPairList a b k) :
    Alternates w a b := by
  refine ⟨hab, ?_, ?_, ?_⟩
  · have hm : a ∈ subword w {a, b} := hsub ▸ mem_altPairList_left hk
    exact (mem_subword_iff.mp hm).1
  · have hm : b ∈ subword w {a, b} := hsub ▸ mem_altPairList_right hk
    exact (mem_subword_iff.mp hm).1
  · rw [hsub]
    exact altPairList_isChain hab k

end SubwordAndAlternation

section WordRepresentability

variable {V : Type*}

/-- A word $w$ over $V$ *represents* a simple graph $G$ if every vertex of $V$ occurs in $w$ and
for all distinct vertices $a, b \in V$, $a$ and $b$ are adjacent in $G$ if and only if they
alternate in $w$. -/
def IsWordRepresentedBy (G : SimpleGraph V) (w : List V) : Prop :=
  (∀ v : V, v ∈ w) ∧ ∀ a b : V, a ≠ b → (G.Adj a b ↔ Alternates w a b)

/-- A simple graph $G$ is *word-representable* if there exists a word over its vertices
representing $G$. -/
def IsWordRepresentable (G : SimpleGraph V) : Prop :=
  ∃ w : List V, IsWordRepresentedBy G w

/-- A word $w$ over $V$ is *$k$-uniform* if every letter $v \in V$ appears in $w$ exactly $k$
times. -/
noncomputable def IsKUniform (w : List V) (k : ℕ) : Prop := by
  classical exact ∀ v : V, w.count v = k

/-- A simple graph $G$ is *$k$-word-representable* ($k \ge 1$) if it is represented by some
$k$-uniform word over its vertices. -/
def IsKWordRepresentable (G : SimpleGraph V) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ w : List V, IsKUniform w k ∧ IsWordRepresentedBy G w

lemma isKUniform_iff [DecidableEq V] {w : List V} {k : ℕ} :
    IsKUniform w k ↔ ∀ v : V, w.count v = k := by
  simp only [IsKUniform]
  convert Iff.rfl

theorem IsKUniform.mem {w : List V} {k : ℕ} (hw : IsKUniform w k) (hk : 1 ≤ k) (v : V) :
    v ∈ w := by
  classical
  have hc : w.count v = k := isKUniform_iff.mp hw v
  exact List.count_pos_iff.mp (by omega)

theorem IsKUniform.append {w₁ w₂ : List V} {k₁ k₂ : ℕ}
    (h₁ : IsKUniform w₁ k₁) (h₂ : IsKUniform w₂ k₂) :
    IsKUniform (w₁ ++ w₂) (k₁ + k₂) := by
  classical
  rw [isKUniform_iff] at h₁ h₂ ⊢
  intro v
  simp [List.count_append, h₁ v, h₂ v]

theorem IsKWordRepresentable.isWordRepresentable {G : SimpleGraph V} {k : ℕ}
    (h : IsKWordRepresentable G k) : IsWordRepresentable G :=
  let ⟨_, w, _, hw⟩ := h
  ⟨w, hw⟩

private noncomputable def pullbackWord {W : Type*} (f : V → W) (w : List W) : List V := by
  classical exact w.filterMap (fun x ↦ if h : ∃ v : V, f v = x then some h.choose else none)

private lemma mem_pullbackWord_iff {W : Type*} {f : V → W} (hf : Function.Injective f)
    {w : List W} {v : V} : v ∈ pullbackWord f w ↔ f v ∈ w := by
  classical
  simp only [pullbackWord, List.mem_filterMap]
  constructor
  · rintro ⟨x, hxw, hx⟩
    split_ifs at hx with hex
    cases hx
    exact hex.choose_spec.symm ▸ hxw
  · intro hfv
    refine ⟨f v, hfv, ?_⟩
    split_ifs with hex
    · exact congrArg some (hf hex.choose_spec)
    · exact absurd ⟨v, rfl⟩ hex

private lemma count_pullbackWord {W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) (w : List W) (v : V) :
    (pullbackWord f w).count v = w.count (f v) := by
  classical
  induction w with
  | nil => simp [pullbackWord]
  | cons x xs ih =>
    simp only [pullbackWord, List.filterMap_cons] at ih ⊢
    split_ifs with hex
    · obtain ⟨u, rfl⟩ := hex
      have hch : (⟨u, rfl⟩ : ∃ w : V, f w = f u).choose = u :=
        hf (⟨u, rfl⟩ : ∃ w : V, f w = f u).choose_spec
      rw [hch]
      simp [List.count_cons, hf.eq_iff, ih]
    · have hne : x ≠ f v := fun h ↦ hex ⟨v, h.symm⟩
      simp [List.count_cons, beq_eq_false_iff_ne.mpr hne, ih]

private lemma map_subword_pullbackWord {W : Type*} {f : V → W} (hf : Function.Injective f)
    (w : List W) (B : Set V) :
    (subword (pullbackWord f w) B).map f = subword w (f '' B) := by
  classical
  induction w with
  | nil => simp [pullbackWord]
  | cons x xs ih =>
    simp only [pullbackWord, List.filterMap_cons] at ih ⊢
    split_ifs with hex
    · obtain ⟨u, rfl⟩ := hex
      have hch : (⟨u, rfl⟩ : ∃ w : V, f w = f u).choose = u :=
        hf (⟨u, rfl⟩ : ∃ w : V, f w = f u).choose_spec
      rw [hch]
      by_cases huB : u ∈ B
      · have hfuB : f u ∈ f '' B := ⟨u, huB, rfl⟩
        simp [subword_cons_of_mem _ huB, subword_cons_of_mem _ hfuB, ih]
      · have hfuB : f u ∉ f '' B := by
          rintro ⟨y, hyB, hy⟩
          exact huB (hf hy ▸ hyB)
        simp [subword_cons_of_notMem _ huB, subword_cons_of_notMem _ hfuB, ih]
    · have hx_not : x ∉ f '' B := by
        rintro ⟨v, _, rfl⟩
        exact hex ⟨v, rfl⟩
      simp [subword_cons_of_notMem _ hx_not, ih]

theorem IsWordRepresentable.of_embedding {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (hH : IsWordRepresentable H) : IsWordRepresentable G := by
  obtain ⟨w, hw_mem, hw_alt⟩ := hH
  refine ⟨pullbackWord f w, fun v ↦ (mem_pullbackWord_iff f.injective).mpr (hw_mem (f v)), ?_⟩
  intro a b hab
  rw [← f.map_rel_iff, hw_alt (f a) (f b) (f.injective.ne hab)]
  have hpre : f ⁻¹' {f a, f b} = {a, b} := by
    ext x
    simp [f.injective.eq_iff]
  have hsub : subword w {f a, f b} = subword ((pullbackWord f w).map f) {f a, f b} := by
    rw [subword_map, hpre, map_subword_pullbackWord f.injective, Set.image_pair]
  rw [alternates_iff_of_subword_eq hsub, alternates_map_iff f.injective]

theorem IsKWordRepresentable.of_embedding {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {k : ℕ} (hH : IsKWordRepresentable H k) : IsKWordRepresentable G k := by
  classical
  obtain ⟨hk, w, hw_unif, hw_mem, hw_alt⟩ := hH
  refine ⟨hk, pullbackWord f w, ?_,
    fun v ↦ (mem_pullbackWord_iff f.injective).mpr (hw_mem (f v)), ?_⟩
  · rw [isKUniform_iff] at hw_unif ⊢
    intro v
    rw [count_pullbackWord f.injective]
    exact hw_unif (f v)
  · intro a b hab
    rw [← f.map_rel_iff, hw_alt (f a) (f b) (f.injective.ne hab)]
    have hpre : f ⁻¹' {f a, f b} = {a, b} := by
      ext x
      simp [f.injective.eq_iff]
    have hsub : subword w {f a, f b} = subword ((pullbackWord f w).map f) {f a, f b} := by
      rw [subword_map, hpre, map_subword_pullbackWord f.injective, Set.image_pair]
    rw [alternates_iff_of_subword_eq hsub, alternates_map_iff f.injective]

lemma chain_two_letters_of_even_length {a b : V} (hab : a ≠ b) :
    ∀ (k : ℕ) (l : List V),
      (∀ x ∈ l, x = a ∨ x = b) →
      l.length = 2 * k →
      l.IsChain (· ≠ ·) →
      l = altPairList a b k ∨ l = altPairList b a k
  | 0, [], _, _, _ => Or.inl rfl
  | 0, _ :: _, _, hlen, _ => by simp at hlen
  | k + 1, [], _, hlen, _ => by simp at hlen
  | k + 1, [_], _, hlen, _ => by simp at hlen; omega
  | k + 1, x :: y :: zs, hmem, hlen, hchain => by
    have hxy : x ≠ y := (List.isChain_cons_cons.mp hchain).1
    have hchain' : (y :: zs).IsChain (· ≠ ·) := (List.isChain_cons_cons.mp hchain).2
    have hlen' : zs.length = 2 * k := by simp at hlen; omega
    rcases hmem x (by simp) with hxa | hxb <;> rcases hmem y (by simp) with hya | hyb
    · exact absurd (hxa.trans hya.symm) hxy
    · rw [hyb] at hchain'
      cases k with
      | zero =>
        cases zs with
        | nil => exact Or.inl (by simp [hxa, hyb])
        | cons _ _ => simp at hlen'
      | succ k =>
        cases zs with
        | nil => simp at hlen'
        | cons z zs' =>
          have hyz : b ≠ z := (List.isChain_cons_cons.mp hchain').1
          have hza : z = a := (hmem z (by simp)).resolve_right hyz.symm
          have hmem' : ∀ u ∈ a :: zs', u = a ∨ u = b := by
            intro u hu
            rcases List.mem_cons.mp hu with rfl | huz
            · exact Or.inl rfl
            · exact hmem u (by simp [huz])
          rw [hza] at hchain'
          have hchain'' : (a :: zs').IsChain (· ≠ ·) := (List.isChain_cons_cons.mp hchain').2
          rcases chain_two_letters_of_even_length hab (k + 1) (a :: zs')
            hmem' (by simp at hlen'; omega) hchain'' with h | h
          · exact Or.inl (by simp [hxa, hyb, hza, h])
          · exact absurd (List.cons.inj h).1 hab
    · rw [hya] at hchain'
      cases k with
      | zero =>
        cases zs with
        | nil => exact Or.inr (by simp [hxb, hya])
        | cons _ _ => simp at hlen'
      | succ k =>
        cases zs with
        | nil => simp at hlen'
        | cons z zs' =>
          have hyz : a ≠ z := (List.isChain_cons_cons.mp hchain').1
          have hzb : z = b := (hmem z (by simp)).resolve_left hyz.symm
          have hmem' : ∀ u ∈ b :: zs', u = a ∨ u = b := by
            intro u hu
            rcases List.mem_cons.mp hu with rfl | huz
            · exact Or.inr rfl
            · exact hmem u (by simp [huz])
          rw [hzb] at hchain'
          have hchain'' : (b :: zs').IsChain (· ≠ ·) := (List.isChain_cons_cons.mp hchain').2
          rcases chain_two_letters_of_even_length hab (k + 1) (b :: zs')
            hmem' (by simp at hlen'; omega) hchain'' with h | h
          · exact absurd (List.cons.inj h).1 hab.symm
          · exact Or.inr (by simp [hxb, hya, hzb, h])
    · exact absurd (hxb.trans hyb.symm) hxy

private lemma altPairList_step_rotate (a b : V) (k : ℕ) :
    (b :: altPairList a b k) ++ [a] = altPairList b a (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc (b :: altPairList a b (k + 1)) ++ [a]
        = b :: a :: ((b :: altPairList a b k) ++ [a]) := rfl
      _ = b :: a :: altPairList b a (k + 1) := by rw [ih]
      _ = altPairList b a (k + 2) := rfl

private lemma altPairList_rotate_cases {a b : V} :
    ∀ (l₁ l₂ : List V) (k : ℕ),
      l₁ ++ l₂ = altPairList a b k →
      l₂ ++ l₁ = altPairList a b k ∨ l₂ ++ l₁ = altPairList b a k
  | [], l₂, k, h => by
    simp only [List.nil_append] at h
    exact Or.inl (by simp [h])
  | _ :: _, _, 0, h => by simp at h
  | z :: l₁', l₂, k + 1, h => by
    simp only [altPairList_succ, List.cons_append, List.cons.injEq] at h
    obtain ⟨hza, htail⟩ := h
    subst hza
    have hrot : l₁' ++ (l₂ ++ [z]) = altPairList b z (k + 1) := by
      rw [← List.append_assoc, htail, altPairList_step_rotate]
    have ih := altPairList_rotate_cases l₁' (l₂ ++ [z]) (k + 1) hrot
    simpa only [List.append_assoc, List.singleton_append, or_comm] using ih

lemma length_two_letter_eq_add_count [DecidableEq V] {a b : V} (hab : a ≠ b) :
    ∀ (l : List V), (∀ x ∈ l, x = a ∨ x = b) → l.length = l.count a + l.count b
  | [], _ => rfl
  | x :: xs, hmem => by
    have ih := length_two_letter_eq_add_count hab xs (fun u hu ↦ hmem u (by simp [hu]))
    rcases hmem x (by simp) with rfl | rfl
    · simp [hab, ih]; omega
    · simp [hab.symm, ih]; omega

lemma subword_pair_length_of_isKUniform {w : List V} {k : ℕ}
    (hw : IsKUniform w k) {a b : V} (hab : a ≠ b) :
    (subword w {a, b}).length = 2 * k := by
  classical
  rw [isKUniform_iff] at hw
  have hlen := length_two_letter_eq_add_count hab (subword w {a, b})
    (fun z hz ↦ (mem_subword_iff.mp hz).2)
  rw [count_subword_of_mem w (by simp), count_subword_of_mem w (by simp), hw a, hw b] at hlen
  omega

/-- **Kitaev–Pyatkin (2008), Proposition 5**: cyclic rotation of a $k$-uniform word preserves
letter alternation. -/
theorem IsKUniform.alternates_append_rotate {x y : List V} {k : ℕ}
    (hunif : IsKUniform (x ++ y) k) {a b : V} :
    Alternates (y ++ x) a b ↔ Alternates (x ++ y) a b := by
  classical
  suffices hfwd : ∀ u v : List V, IsKUniform (u ++ v) k → Alternates (u ++ v) a b →
      Alternates (v ++ u) a b by
    refine ⟨hfwd y x ?_, hfwd x y hunif⟩
    rw [isKUniform_iff] at hunif ⊢
    intro z
    simpa [List.count_append, Nat.add_comm] using hunif z
  intro u v huv halt
  obtain ⟨hab, ha, hb, hchain⟩ := halt
  have hlen : (subword (u ++ v) {a, b}).length = 2 * k :=
    subword_pair_length_of_isKUniform huv hab
  have hmem : ∀ z ∈ subword (u ++ v) {a, b}, z = a ∨ z = b :=
    fun z hz ↦ (mem_subword_iff.mp hz).2
  rcases chain_two_letters_of_even_length hab k (subword (u ++ v) {a, b}) hmem hlen hchain with
    heq | heq
  · rw [subword_append] at heq
    rcases altPairList_rotate_cases (subword u {a, b}) (subword v {a, b}) k heq with h | h
    · refine ⟨hab, by simpa [or_comm] using ha, by simpa [or_comm] using hb, ?_⟩
      rw [subword_append, h]
      exact altPairList_isChain hab k
    · refine ⟨hab, by simpa [or_comm] using ha, by simpa [or_comm] using hb, ?_⟩
      rw [subword_append, h]
      exact altPairList_isChain hab.symm k
  · rw [subword_append] at heq
    rcases altPairList_rotate_cases (subword u {a, b}) (subword v {a, b}) k heq with h | h
    · refine ⟨hab, by simpa [or_comm] using ha, by simpa [or_comm] using hb, ?_⟩
      rw [subword_append, h]
      exact altPairList_isChain hab.symm k
    · refine ⟨hab, by simpa [or_comm] using ha, by simpa [or_comm] using hb, ?_⟩
      rw [subword_append, h]
      exact altPairList_isChain hab k

end WordRepresentability

end Papers.arxiv_2401_01954
