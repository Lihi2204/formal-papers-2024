module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reijo Jaakkola, Antti Kuusisto, Miikka
   Vilander, "Description Complexity of Unary Structures in First-Order Logic with Links to
   Entropy", arXiv:2406.02108v1, https://arxiv.org/abs/2406.02108v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02108.TypesAndEntropy

/-!
# Prenex Formula Size Games and Lower Bounds

Formalizes Section 4 (`sec:lower-bounds`) of Jaakkola, Kuusisto, and Vilander,
*Description Complexity of Unary Structures in First-Order Logic with Links to Entropy*
(`arXiv:2406.02108`), establishing the prenex formula size game characterization and linear lower
bounds on description complexity for unary models and `≡_d`-equivalence classes.

## Main declarations

- `UnaryFormula.IsAtom`, `ModelInterp`, `SatSet`, `RefuteSet`, `interpChoice`, `interpAll`:
  atomic formulas (in negation normal form) and model-set evaluation / substitution operations.
- `SamsonStrategy`, `SamsonWins`, `DelilahWins`: the two-phase prenex formula size game
  `FS^τ(r₀, q₀, A₀, B₀)`.
- `game_characterizes_separation`, `samsonWins_iff_exists_prenex`,
  `samsonWins_iff_exists_formula`: equivalence between winning strategies for Samson and separation
  by prenex or arbitrary formulas of bounded size and quantifier count.
- `exists_shifted_model`, `quantifiers_ge_of_one_point_shift`: quantifier lower bound for a pair of
  models differing by shifting one point from a smaller type class to a larger one.
- `SeparatesAtoms`, `delilahWins_atomicPhase_of_lt_two_mul_atomSet`: atomic-phase winning
  condition for Delilah from the minimum size of an atomic separating set.
- `SameComp`, `card_compSpan_le_card_add_one`: connected-component bound for the variable graph
  of an atomic set.
- `descriptionComplexity_ge_of_one_point_shift`, `secondLargestCount`,
  `three_mul_secondLargestTypeCount_sub_three_le_descriptionComplexity`,
  `three_mul_secondLargestTruncated_sub_three_le_classDescriptionComplexity`,
  `three_mul_secondLargestTruncated_sub_three_le_dDescriptionComplexity`: main lower bounds for
  `C(M)` and `C_d(M)`.

## Source correspondence

- Source preprint `uusi_arxiv.tex`, Section 4 (`sec:lower-bounds`):
  - Prenex formula size game `FS^τ`: `SamsonStrategy`, `SamsonWins`, `DelilahWins`.
  - Game characterization (`thm:gameworks`): `game_characterizes_separation`.
  - Quantifier lower bound (`lem:quantifiers`): `quantifiers_ge_of_one_point_shift`.
  - Atomic-phase lower bound (`lem:qfreephase`):
    `delilahWins_atomicPhase_of_lt_two_mul_atomSet`.
  - Main FO lower bound (`thm:lower-bound`):
    `three_mul_secondLargestTypeCount_sub_three_le_descriptionComplexity`.
  - Bounded-rank `FO_d` corollary (`cor:d-lower-bound`):
    `three_mul_secondLargestTruncated_sub_three_le_classDescriptionComplexity` and
    `three_mul_secondLargestTruncated_sub_three_le_dDescriptionComplexity`.
-/

@[expose] public section

namespace Papers.arxiv_2406_02108

section AtomicAndSetSemantics

namespace UnaryFormula

variable {τ : Type*}

/-- Predicate identifying atomic NNF formulas (`x = y`, `x ≠ y`, `P(x)`, `¬P(x)`). -/
@[simp]
def IsAtom : UnaryFormula τ → Prop
  | .eq _ _ | .neq _ _ | .pred _ _ | .npred _ _ => True
  | .or _ _ | .and _ _ | .ex _ _ | .all _ _ => False

theorem IsAtom.isQF {φ : UnaryFormula τ} (h : φ.IsAtom) : φ.IsQF := by
  cases φ <;> simp_all

theorem IsAtom.size_eq_one {φ : UnaryFormula τ} (h : φ.IsAtom) : φ.size = 1 := by
  cases φ <;> simp_all

theorem IsAtom.quantifierCount_eq_zero {φ : UnaryFormula τ} (h : φ.IsAtom) :
    φ.quantifierCount = 0 := by
  cases φ <;> simp_all

theorem IsAtom.neg {φ : UnaryFormula τ} (h : φ.IsAtom) : φ.neg.IsAtom := by
  cases φ <;> simp_all

theorem IsQF.destruct {φ : UnaryFormula τ} (h : φ.IsQF) :
    φ.IsAtom ∨ (∃ ψ χ, φ = .or ψ χ ∧ ψ.IsQF ∧ χ.IsQF) ∨
      (∃ ψ χ, φ = .and ψ χ ∧ ψ.IsQF ∧ χ.IsQF) := by
  cases φ with
  | eq | neq | pred | npred => exact Or.inl trivial
  | or ψ χ => exact Or.inr (Or.inl ⟨ψ, χ, rfl, h.1, h.2⟩)
  | and ψ χ => exact Or.inr (Or.inr ⟨ψ, χ, rfl, h.1, h.2⟩)
  | ex | all => exact False.elim h

end UnaryFormula

/-- A pair `(M, s)` consisting of a `τ`-model of size `n` and a partial interpretation. -/
abbrev ModelInterp (τ : Type*) (n : ℕ) : Type _ :=
  UnaryModel τ n × Interp (Fin n)

/-- Set satisfaction `A ⊨ φ`: every `(M, s) ∈ A` satisfies `φ`. -/
def SatSet {τ : Type*} {n : ℕ} (A : Set (ModelInterp τ n)) (φ : UnaryFormula τ) : Prop :=
  ∀ p ∈ A, Realize p.1 p.2 φ

lemma satSet_def {τ : Type*} {n : ℕ} (A : Set (ModelInterp τ n)) (φ : UnaryFormula τ) :
    SatSet A φ ↔ ∀ p ∈ A, Realize p.1 p.2 φ := Iff.rfl

/-- Set refutation `B ⊨ ¬φ`: no `(M, s) ∈ B` satisfies `φ`. -/
def RefuteSet {τ : Type*} {n : ℕ} (B : Set (ModelInterp τ n)) (φ : UnaryFormula τ) : Prop :=
  ∀ q ∈ B, ¬ Realize q.1 q.2 φ

lemma refuteSet_def {τ : Type*} {n : ℕ} (B : Set (ModelInterp τ n)) (φ : UnaryFormula τ) :
    RefuteSet B φ ↔ ∀ q ∈ B, ¬ Realize q.1 q.2 φ := Iff.rfl

theorem satSet_mono {τ : Type*} {n : ℕ} {A A' : Set (ModelInterp τ n)}
    (h : A' ⊆ A) {φ : UnaryFormula τ} (hA : SatSet A φ) : SatSet A' φ :=
  fun p hp ↦ hA p (h hp)

theorem refuteSet_mono {τ : Type*} {n : ℕ} {B B' : Set (ModelInterp τ n)}
    (h : B' ⊆ B) {φ : UnaryFormula τ} (hB : RefuteSet B φ) : RefuteSet B' φ :=
  fun q hq ↦ hB q (h hq)

theorem satSet_and {τ : Type*} {n : ℕ} {A : Set (ModelInterp τ n)} {φ ψ : UnaryFormula τ} :
    SatSet A (.and φ ψ) ↔ SatSet A φ ∧ SatSet A ψ :=
  ⟨fun h ↦ ⟨fun p hp ↦ (h p hp).1, fun p hp ↦ (h p hp).2⟩, fun ⟨h₁, h₂⟩ p hp ↦ ⟨h₁ p hp, h₂ p hp⟩⟩

theorem refuteSet_or {τ : Type*} {n : ℕ} {B : Set (ModelInterp τ n)} {φ ψ : UnaryFormula τ} :
    RefuteSet B (.or φ ψ) ↔ RefuteSet B φ ∧ RefuteSet B ψ :=
  ⟨fun h ↦ ⟨fun q hq hφ ↦ h q hq (Or.inl hφ), fun q hq hψ ↦ h q hq (Or.inr hψ)⟩,
    fun ⟨h₁, h₂⟩ q hq h ↦ h.elim (h₁ q hq) (h₂ q hq)⟩

/-- Substitution `A[f/x]` assigning `f (M, s)` to `x` in each `(M, s) ∈ A`. -/
def interpChoice {τ : Type*} {n : ℕ} (A : Set (ModelInterp τ n))
    (f : ModelInterp τ n → Fin n) (x : ℕ) : Set (ModelInterp τ n) :=
  { q | ∃ p ∈ A, q = (p.1, p.2.update x (f p)) }

lemma mem_interpChoice_iff {τ : Type*} {n : ℕ} (A : Set (ModelInterp τ n))
    (f : ModelInterp τ n → Fin n) (x : ℕ) (q : ModelInterp τ n) :
    q ∈ interpChoice A f x ↔ ∃ p ∈ A, q = (p.1, p.2.update x (f p)) := Iff.rfl

/-- Universal expansion `A[M/x]` extending each `(M, s) ∈ A` with every `a : Fin n`. -/
def interpAll {τ : Type*} {n : ℕ} (A : Set (ModelInterp τ n)) (x : ℕ) :
    Set (ModelInterp τ n) :=
  { q | ∃ p ∈ A, ∃ a : Fin n, q = (p.1, p.2.update x a) }

lemma mem_interpAll_iff {τ : Type*} {n : ℕ} (A : Set (ModelInterp τ n))
    (x : ℕ) (q : ModelInterp τ n) :
    q ∈ interpAll A x ↔ ∃ p ∈ A, ∃ a : Fin n, q = (p.1, p.2.update x a) := Iff.rfl

theorem satSet_ex_iff {τ : Type*} {n : ℕ} (hn : 0 < n) {A : Set (ModelInterp τ n)}
    {x : ℕ} {φ : UnaryFormula τ} :
    SatSet A (.ex x φ) ↔ ∃ f : ModelInterp τ n → Fin n, SatSet (interpChoice A f x) φ := by
  classical
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · intro h
    let f : ModelInterp τ n → Fin n := fun p ↦
      if hp : p ∈ A then Classical.choose (h p hp) else Classical.arbitrary (Fin n)
    refine ⟨f, fun q hq ↦ ?_⟩
    rcases hq with ⟨p, hp, rfl⟩
    simpa [f, hp] using Classical.choose_spec (h p hp)
  · rintro ⟨f, hf⟩ p hp
    exact ⟨f p, hf (p.1, p.2.update x (f p)) ⟨p, hp, rfl⟩⟩

theorem satSet_all_iff {τ : Type*} {n : ℕ} {A : Set (ModelInterp τ n)}
    {x : ℕ} {φ : UnaryFormula τ} :
    SatSet A (.all x φ) ↔ SatSet (interpAll A x) φ :=
  ⟨fun h _ ⟨p, hp, a, hq⟩ ↦ by subst hq; exact h p hp a,
    fun h p hp a ↦ h (p.1, p.2.update x a) ⟨p, hp, a, rfl⟩⟩

theorem refuteSet_ex_iff {τ : Type*} {n : ℕ} {B : Set (ModelInterp τ n)}
    {x : ℕ} {φ : UnaryFormula τ} :
    RefuteSet B (.ex x φ) ↔ RefuteSet (interpAll B x) φ :=
  ⟨fun h _ ⟨p, hp, a, hq⟩ hφ ↦ by subst hq; exact h p hp ⟨a, hφ⟩,
    fun h p hp ⟨a, hφ⟩ ↦ h (p.1, p.2.update x a) ⟨p, hp, a, rfl⟩ hφ⟩

theorem refuteSet_all_iff {τ : Type*} {n : ℕ} (hn : 0 < n) {B : Set (ModelInterp τ n)}
    {x : ℕ} {φ : UnaryFormula τ} :
    RefuteSet B (.all x φ) ↔ ∃ f : ModelInterp τ n → Fin n, RefuteSet (interpChoice B f x) φ := by
  classical
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · intro h
    have hex : ∀ q ∈ B, ∃ a : Fin n, ¬ Realize q.1 (q.2.update x a) φ := fun q hq ↦ by
      by_contra hnone; push Not at hnone; exact h q hq hnone
    let f : ModelInterp τ n → Fin n := fun q ↦
      if hq : q ∈ B then Classical.choose (hex q hq) else Classical.arbitrary (Fin n)
    refine ⟨f, fun r hr ↦ ?_⟩
    rcases hr with ⟨q, hq, rfl⟩
    simpa [f, hq] using Classical.choose_spec (hex q hq)
  · rintro ⟨f, hf⟩ q hq hall
    exact hf (q.1, q.2.update x (f q)) ⟨q, hq, rfl⟩ (hall (f q))

end AtomicAndSetSemantics

section FormulaSizeGame

/-- Winning strategy trees for Samson (player S) in the two-phase prenex formula size game
`FS^τ(r, q, A, B)`. -/
inductive SamsonStrategy {τ : Type*} {n : ℕ} :
    ℕ → ℕ → Set (ModelInterp τ n) → Set (ModelInterp τ n) → Type _ where
  | ex {r q : ℕ} {A B : Set (ModelInterp τ n)} (f : ModelInterp τ n → Fin n) (x : ℕ) :
      SamsonStrategy r q (interpChoice A f x) (interpAll B x) → SamsonStrategy (r + 1) (q + 1) A B
  | all {r q : ℕ} {A B : Set (ModelInterp τ n)} (f : ModelInterp τ n → Fin n) (x : ℕ) :
      SamsonStrategy r q (interpAll A x) (interpChoice B f x) → SamsonStrategy (r + 1) (q + 1) A B
  | phaseChange {r q : ℕ} {A B : Set (ModelInterp τ n)} :
      SamsonStrategy (r + 1) 0 A B → SamsonStrategy (r + 1) (q + 1) A B
  | andSplit {r₁ r₂ : ℕ} {A B : Set (ModelInterp τ n)} (B₁ B₂ : Set (ModelInterp τ n))
      (hsub₁ : B₁ ⊆ B) (hsub₂ : B₂ ⊆ B) (hun : B₁ ∪ B₂ = B) :
      SamsonStrategy r₁ 0 A B₁ → SamsonStrategy r₂ 0 A B₂ → SamsonStrategy (r₁ + r₂ + 1) 0 A B
  | orSplit {r₁ r₂ : ℕ} {A B : Set (ModelInterp τ n)} (A₁ A₂ : Set (ModelInterp τ n))
      (hsub₁ : A₁ ⊆ A) (hsub₂ : A₂ ⊆ A) (hun : A₁ ∪ A₂ = A) :
      SamsonStrategy r₁ 0 A₁ B → SamsonStrategy r₂ 0 A₂ B → SamsonStrategy (r₁ + r₂ + 1) 0 A B
  | atom {r : ℕ} {A B : Set (ModelInterp τ n)} (α : UnaryFormula τ)
      (hα : α.IsAtom) (hA : SatSet A α) (hB : RefuteSet B α) : SamsonStrategy (r + 1) 0 A B

/-- Samson has a winning strategy from position `(r, q, A, B)`. -/
def SamsonWins {τ : Type*} {n : ℕ} (r q : ℕ) (A B : Set (ModelInterp τ n)) : Prop :=
  Nonempty (SamsonStrategy r q A B)

lemma samsonWins_def {τ : Type*} {n : ℕ} (r q : ℕ) (A B : Set (ModelInterp τ n)) :
    SamsonWins r q A B ↔ Nonempty (SamsonStrategy r q A B) := Iff.rfl

/-- Delilah wins from position `(r, q, A, B)` when Samson has no winning strategy. -/
def DelilahWins {τ : Type*} {n : ℕ} (r q : ℕ) (A B : Set (ModelInterp τ n)) : Prop :=
  ¬ SamsonWins r q A B

lemma delilahWins_def {τ : Type*} {n : ℕ} (r q : ℕ) (A B : Set (ModelInterp τ n)) :
    DelilahWins r q A B ↔ ¬ SamsonWins r q A B := Iff.rfl

/-- Adding extra formula-size budget preserves a `SamsonStrategy`. -/
def SamsonStrategy.addR {τ : Type*} {n : ℕ} (k : ℕ) :
    ∀ {r q : ℕ} {A B : Set (ModelInterp τ n)},
      SamsonStrategy r q A B → SamsonStrategy (r + k) q A B
  | _, _, _, _, .ex f x s => by rw [Nat.add_right_comm]; exact .ex f x (s.addR k)
  | _, _, _, _, .all f x s => by rw [Nat.add_right_comm]; exact .all f x (s.addR k)
  | _, _, _, _, .phaseChange s => by
    rw [Nat.add_right_comm]; exact .phaseChange (by rw [← Nat.add_right_comm]; exact s.addR k)
  | _, _, _, _, .andSplit (r₁ := r₁) (r₂ := r₂) B₁ B₂ h₁ h₂ hun s₁ s₂ => by
    rw [show r₁ + r₂ + 1 + k = (r₁ + k) + r₂ + 1 by omega]
    exact .andSplit B₁ B₂ h₁ h₂ hun (s₁.addR k) s₂
  | _, _, _, _, .orSplit (r₁ := r₁) (r₂ := r₂) A₁ A₂ h₁ h₂ hun s₁ s₂ => by
    rw [show r₁ + r₂ + 1 + k = (r₁ + k) + r₂ + 1 by omega]
    exact .orSplit A₁ A₂ h₁ h₂ hun (s₁.addR k) s₂
  | _, _, _, _, .atom α hα hA hB => by rw [Nat.add_right_comm]; exact .atom α hα hA hB

/-- Increasing the formula-size budget preserves a `SamsonStrategy`. -/
def SamsonStrategy.mono_r {τ : Type*} {n : ℕ} {r r' q : ℕ} {A B : Set (ModelInterp τ n)}
    (hr : r ≤ r') (s : SamsonStrategy r q A B) : SamsonStrategy r' q A B := by
  rw [← Nat.add_sub_of_le hr]; exact s.addR (r' - r)

/-- Adding extra quantifier budget preserves a `SamsonStrategy`. -/
def SamsonStrategy.addQ {τ : Type*} {n : ℕ} (k : ℕ) :
    ∀ {r q : ℕ} {A B : Set (ModelInterp τ n)},
      SamsonStrategy r q A B → SamsonStrategy r (q + k) A B
  | _, _, _, _, .ex f x s => by rw [Nat.add_right_comm]; exact .ex f x (s.addQ k)
  | _, _, _, _, .all f x s => by rw [Nat.add_right_comm]; exact .all f x (s.addQ k)
  | _, _, _, _, .phaseChange s => by rw [Nat.add_right_comm]; exact .phaseChange s
  | _, 0, _, _, .andSplit B₁ B₂ h₁ h₂ hun s₁ s₂ => by
    cases k with
    | zero => exact .andSplit B₁ B₂ h₁ h₂ hun s₁ s₂
    | succ _ => rw [Nat.zero_add]; exact .phaseChange (.andSplit B₁ B₂ h₁ h₂ hun s₁ s₂)
  | _, 0, _, _, .orSplit A₁ A₂ h₁ h₂ hun s₁ s₂ => by
    cases k with
    | zero => exact .orSplit A₁ A₂ h₁ h₂ hun s₁ s₂
    | succ _ => rw [Nat.zero_add]; exact .phaseChange (.orSplit A₁ A₂ h₁ h₂ hun s₁ s₂)
  | _, 0, _, _, .atom α hα hA hB => by
    cases k with
    | zero => exact .atom α hα hA hB
    | succ _ => rw [Nat.zero_add]; exact .phaseChange (.atom α hα hA hB)

/-- Increasing the quantifier budget preserves a `SamsonStrategy`. -/
def SamsonStrategy.mono_q {τ : Type*} {n : ℕ} {r q q' : ℕ} {A B : Set (ModelInterp τ n)}
    (hq : q ≤ q') (s : SamsonStrategy r q A B) : SamsonStrategy r q' A B := by
  rw [← Nat.add_sub_of_le hq]; exact s.addQ (q' - q)

theorem SamsonWins.mono {τ : Type*} {n : ℕ} {r r' q q' : ℕ} {A B : Set (ModelInterp τ n)}
    (hr : r ≤ r') (hq : q ≤ q') (h : SamsonWins r q A B) : SamsonWins r' q' A B :=
  let ⟨s⟩ := h; ⟨(s.mono_r hr).mono_q hq⟩

theorem delilahWins_zero_r {τ : Type*} {n : ℕ} (q : ℕ) (A B : Set (ModelInterp τ n)) :
    DelilahWins 0 q A B := by
  rintro ⟨s⟩; cases s

theorem samsonWins_quant_iff {τ : Type*} {n r q : ℕ} {A B : Set (ModelInterp τ n)} :
    SamsonWins (r + 1) (q + 1) A B ↔
      (∃ (f : ModelInterp τ n → Fin n) (x : ℕ),
        SamsonWins r q (interpChoice A f x) (interpAll B x)) ∨
      (∃ (f : ModelInterp τ n → Fin n) (x : ℕ),
        SamsonWins r q (interpAll A x) (interpChoice B f x)) ∨
      SamsonWins (r + 1) 0 A B := by
  constructor
  · rintro ⟨s⟩
    cases s with
    | ex f x s' => exact Or.inl ⟨f, x, ⟨s'⟩⟩
    | all f x s' => exact Or.inr (Or.inl ⟨f, x, ⟨s'⟩⟩)
    | phaseChange s' => exact Or.inr (Or.inr ⟨s'⟩)
  · rintro (⟨f, x, ⟨s'⟩⟩ | ⟨f, x, ⟨s'⟩⟩ | ⟨⟨s'⟩⟩)
    · exact ⟨.ex f x s'⟩
    · exact ⟨.all f x s'⟩
    · exact ⟨.phaseChange s'⟩

theorem delilahWins_quant_iff {τ : Type*} {n r q : ℕ} {A B : Set (ModelInterp τ n)} :
    DelilahWins (r + 1) (q + 1) A B ↔
      (∀ (f : ModelInterp τ n → Fin n) (x : ℕ),
        DelilahWins r q (interpChoice A f x) (interpAll B x)) ∧
      (∀ (f : ModelInterp τ n → Fin n) (x : ℕ),
        DelilahWins r q (interpAll A x) (interpChoice B f x)) ∧
      DelilahWins (r + 1) 0 A B := by
  rw [delilahWins_def, samsonWins_quant_iff]; simp only [delilahWins_def, not_or, not_exists]

private theorem samsonWins_atomic_iff_aux {τ : Type*} {n r q : ℕ} {A B : Set (ModelInterp τ n)}
    (hq : q = 0) (s : SamsonStrategy r q A B) :
    (∃ r₁ r₂ B₁ B₂, r₁ + r₂ + 1 = r ∧ B₁ ⊆ B ∧ B₂ ⊆ B ∧ B₁ ∪ B₂ = B ∧
      SamsonWins r₁ 0 A B₁ ∧ SamsonWins r₂ 0 A B₂) ∨
    (∃ r₁ r₂ A₁ A₂, r₁ + r₂ + 1 = r ∧ A₁ ⊆ A ∧ A₂ ⊆ A ∧ A₁ ∪ A₂ = A ∧
      SamsonWins r₁ 0 A₁ B ∧ SamsonWins r₂ 0 A₂ B) ∨
    (1 ≤ r ∧ ∃ α : UnaryFormula τ, α.IsAtom ∧ SatSet A α ∧ RefuteSet B α) := by
  cases s with
  | ex | all | phaseChange => exact absurd hq (Nat.succ_ne_zero _)
  | andSplit B₁ B₂ h₁ h₂ hun s₁ s₂ => exact Or.inl ⟨_, _, B₁, B₂, rfl, h₁, h₂, hun, ⟨s₁⟩, ⟨s₂⟩⟩
  | orSplit A₁ A₂ h₁ h₂ hun s₁ s₂ =>
    exact Or.inr (Or.inl ⟨_, _, A₁, A₂, rfl, h₁, h₂, hun, ⟨s₁⟩, ⟨s₂⟩⟩)
  | atom α hα hA hB => exact Or.inr (Or.inr ⟨Nat.le_add_left 1 _, α, hα, hA, hB⟩)

theorem samsonWins_atomic_iff {τ : Type*} {n r : ℕ} {A B : Set (ModelInterp τ n)} :
    SamsonWins r 0 A B ↔
      (∃ r₁ r₂ B₁ B₂, r₁ + r₂ + 1 = r ∧ B₁ ⊆ B ∧ B₂ ⊆ B ∧ B₁ ∪ B₂ = B ∧
        SamsonWins r₁ 0 A B₁ ∧ SamsonWins r₂ 0 A B₂) ∨
      (∃ r₁ r₂ A₁ A₂, r₁ + r₂ + 1 = r ∧ A₁ ⊆ A ∧ A₂ ⊆ A ∧ A₁ ∪ A₂ = A ∧
        SamsonWins r₁ 0 A₁ B ∧ SamsonWins r₂ 0 A₂ B) ∨
      (1 ≤ r ∧ ∃ α : UnaryFormula τ, α.IsAtom ∧ SatSet A α ∧ RefuteSet B α) := by
  constructor
  · rintro ⟨s⟩; exact samsonWins_atomic_iff_aux rfl s
  · rintro (⟨r₁, r₂, B₁, B₂, rfl, h₁, h₂, hun, ⟨s₁⟩, ⟨s₂⟩⟩ |
      ⟨r₁, r₂, A₁, A₂, rfl, h₁, h₂, hun, ⟨s₁⟩, ⟨s₂⟩⟩ | ⟨hr, α, hα, hA, hB⟩)
    · exact ⟨.andSplit B₁ B₂ h₁ h₂ hun s₁ s₂⟩
    · exact ⟨.orSplit A₁ A₂ h₁ h₂ hun s₁ s₂⟩
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr; exact ⟨.atom α hα hA hB⟩

theorem delilahWins_atomic_iff {τ : Type*} {n r : ℕ} {A B : Set (ModelInterp τ n)} :
    DelilahWins r 0 A B ↔
      (∀ r₁ r₂ B₁ B₂, r₁ + r₂ + 1 = r → B₁ ⊆ B → B₂ ⊆ B → B₁ ∪ B₂ = B →
        DelilahWins r₁ 0 A B₁ ∨ DelilahWins r₂ 0 A B₂) ∧
      (∀ r₁ r₂ A₁ A₂, r₁ + r₂ + 1 = r → A₁ ⊆ A → A₂ ⊆ A → A₁ ∪ A₂ = A →
        DelilahWins r₁ 0 A₁ B ∨ DelilahWins r₂ 0 A₂ B) ∧
      (1 ≤ r → ∀ α : UnaryFormula τ, α.IsAtom → SatSet A α → ¬ RefuteSet B α) := by
  rw [delilahWins_def, samsonWins_atomic_iff]
  simp only [delilahWins_def, not_or, not_exists, not_and]
  refine ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨fun r₁ r₂ B₁ B₂ hr hs₁ hs₂ hun ↦
    (Classical.em _).elim (fun hw ↦ Or.inr (h₁ r₁ r₂ B₁ B₂ hr hs₁ hs₂ hun hw)) Or.inl,
    fun r₁ r₂ A₁ A₂ hr hs₁ hs₂ hun ↦
      (Classical.em _).elim (fun hw ↦ Or.inr (h₂ r₁ r₂ A₁ A₂ hr hs₁ hs₂ hun hw)) Or.inl,
    h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨fun r₁ r₂ B₁ B₂ hr hs₁ hs₂ hun hw₁ hw₂ ↦
    (h₁ r₁ r₂ B₁ B₂ hr hs₁ hs₂ hun).elim (fun h ↦ h hw₁) (fun h ↦ h hw₂),
    fun r₁ r₂ A₁ A₂ hr hs₁ hs₂ hun hw₁ hw₂ ↦
      (h₂ r₁ r₂ A₁ A₂ hr hs₁ hs₂ hun).elim (fun h ↦ h hw₁) (fun h ↦ h hw₂), h₃⟩⟩

end FormulaSizeGame

section GameCharacterization

private theorem exists_prenex_of_samsonStrategy {τ : Type*} {n : ℕ} :
    ∀ {r q : ℕ} {A B : Set (ModelInterp τ n)},
      SamsonStrategy r q A B →
      ∃ φ : UnaryFormula τ,
        φ.IsPrenex ∧ φ.size ≤ r ∧ φ.quantifierCount ≤ q ∧ SatSet A φ ∧ RefuteSet B φ
  | _, _, _, _, .ex f x s => by
    obtain ⟨φ, hp, hsz, hq, hA, hB⟩ := exists_prenex_of_samsonStrategy s
    refine ⟨.ex x φ, hp, Nat.succ_le_succ hsz, Nat.succ_le_succ hq, ?_, ?_⟩
    · intro p hpA; exact ⟨f p, hA (p.1, p.2.update x (f p)) ⟨p, hpA, rfl⟩⟩
    · intro q hqB ⟨a, ha⟩; exact hB (q.1, q.2.update x a) ⟨q, hqB, a, rfl⟩ ha
  | _, _, _, _, .all f x s => by
    obtain ⟨φ, hp, hsz, hq, hA, hB⟩ := exists_prenex_of_samsonStrategy s
    refine ⟨.all x φ, hp, Nat.succ_le_succ hsz, Nat.succ_le_succ hq, ?_, ?_⟩
    · intro p hpA a; exact hA (p.1, p.2.update x a) ⟨p, hpA, a, rfl⟩
    · intro q hqB hall; exact hB (q.1, q.2.update x (f q)) ⟨q, hqB, rfl⟩ (hall (f q))
  | _, _, _, _, .phaseChange s => by
    obtain ⟨φ, hp, hsz, hq, hA, hB⟩ := exists_prenex_of_samsonStrategy s
    exact ⟨φ, hp, hsz, le_trans hq (Nat.zero_le _), hA, hB⟩
  | _, _, _, _, .andSplit B₁ B₂ _ _ hun s₁ s₂ => by
    obtain ⟨φ₁, _, hsz₁, hq₁, hA₁, hB₁⟩ := exists_prenex_of_samsonStrategy s₁
    obtain ⟨φ₂, _, hsz₂, hq₂, hA₂, hB₂⟩ := exists_prenex_of_samsonStrategy s₂
    have hqf₁ : φ₁.IsQF :=
      (UnaryFormula.isQF_iff_quantifierCount_eq_zero φ₁).2 (Nat.eq_zero_of_le_zero hq₁)
    have hqf₂ : φ₂.IsQF :=
      (UnaryFormula.isQF_iff_quantifierCount_eq_zero φ₂).2 (Nat.eq_zero_of_le_zero hq₂)
    refine ⟨.and φ₁ φ₂, ⟨hqf₁, hqf₂⟩, by simp; omega, by simp [Nat.eq_zero_of_le_zero hq₁,
      Nat.eq_zero_of_le_zero hq₂], satSet_and.2 ⟨hA₁, hA₂⟩, fun q hqB h ↦ ?_⟩
    rw [← hun] at hqB
    rcases hqB with hq₁' | hq₂'
    · exact hB₁ q hq₁' h.1
    · exact hB₂ q hq₂' h.2
  | _, _, _, _, .orSplit A₁ A₂ _ _ hun s₁ s₂ => by
    obtain ⟨φ₁, _, hsz₁, hq₁, hA₁, hB₁⟩ := exists_prenex_of_samsonStrategy s₁
    obtain ⟨φ₂, _, hsz₂, hq₂, hA₂, hB₂⟩ := exists_prenex_of_samsonStrategy s₂
    have hqf₁ : φ₁.IsQF :=
      (UnaryFormula.isQF_iff_quantifierCount_eq_zero φ₁).2 (Nat.eq_zero_of_le_zero hq₁)
    have hqf₂ : φ₂.IsQF :=
      (UnaryFormula.isQF_iff_quantifierCount_eq_zero φ₂).2 (Nat.eq_zero_of_le_zero hq₂)
    refine ⟨.or φ₁ φ₂, ⟨hqf₁, hqf₂⟩, by simp; omega, by simp [Nat.eq_zero_of_le_zero hq₁,
      Nat.eq_zero_of_le_zero hq₂], fun p hpA ↦ ?_, refuteSet_or.2 ⟨hB₁, hB₂⟩⟩
    rw [← hun] at hpA
    rcases hpA with hp₁' | hp₂'
    · exact Or.inl (hA₁ p hp₁')
    · exact Or.inr (hA₂ p hp₂')
  | _, _, _, _, .atom α hα hA hB =>
    ⟨α, hα.isQF.isPrenex, by simp [hα.size_eq_one], by simp [hα.quantifierCount_eq_zero], hA, hB⟩

private theorem samsonWins_of_atom {τ : Type*} {n : ℕ} {α : UnaryFormula τ} (hα : α.IsAtom)
    {r : ℕ} {A B : Set (ModelInterp τ n)} (hsz : α.size ≤ r) (hA : SatSet A α)
    (hB : RefuteSet B α) : SamsonWins r 0 A B := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' (by simpa [hα.size_eq_one] using hsz)
  exact ⟨.atom α hα hA hB⟩

private theorem samsonWins_of_isQF {τ : Type*} {n : ℕ} :
    ∀ {φ : UnaryFormula τ} {r : ℕ} {A B : Set (ModelInterp τ n)},
      φ.IsQF → φ.size ≤ r → SatSet A φ → RefuteSet B φ → SamsonWins r 0 A B
  | .eq x y, _, _, _, _, hsz, hA, hB => samsonWins_of_atom (α := .eq x y) trivial hsz hA hB
  | .neq x y, _, _, _, _, hsz, hA, hB => samsonWins_of_atom (α := .neq x y) trivial hsz hA hB
  | .pred P x, _, _, _, _, hsz, hA, hB => samsonWins_of_atom (α := .pred P x) trivial hsz hA hB
  | .npred P x, _, _, _, _, hsz, hA, hB => samsonWins_of_atom (α := .npred P x) trivial hsz hA hB
  | .or φ ψ, r, A, B, hqf, hsz, hA, hB => by
    let A₁ : Set (ModelInterp τ n) := { p ∈ A | Realize p.1 p.2 φ }
    let A₂ : Set (ModelInterp τ n) := { p ∈ A | Realize p.1 p.2 ψ }
    have hun : A₁ ∪ A₂ = A := by
      ext p; refine ⟨fun h ↦ h.elim (fun h₁ ↦ h₁.1) (fun h₂ ↦ h₂.1), fun hpA ↦ ?_⟩
      rcases hA p hpA with hφ | hψ
      · exact Or.inl ⟨hpA, hφ⟩
      · exact Or.inr ⟨hpA, hψ⟩
    have hB' := refuteSet_or.1 hB
    obtain ⟨s₁⟩ := samsonWins_of_isQF (φ := φ) (r := φ.size) hqf.1 le_rfl
      (fun _ hp ↦ (Set.mem_sep_iff.1 hp).2) hB'.1
    obtain ⟨s₂⟩ := samsonWins_of_isQF (φ := ψ) (r := ψ.size) hqf.2 le_rfl
      (fun _ hp ↦ (Set.mem_sep_iff.1 hp).2) hB'.2
    exact SamsonWins.mono (by simpa using hsz) le_rfl
      ⟨.orSplit A₁ A₂ (fun _ h ↦ h.1) (fun _ h ↦ h.1) hun s₁ s₂⟩
  | .and φ ψ, r, A, B, hqf, hsz, hA, hB => by
    let B₁ : Set (ModelInterp τ n) := { q ∈ B | ¬ Realize q.1 q.2 φ }
    let B₂ : Set (ModelInterp τ n) := { q ∈ B | ¬ Realize q.1 q.2 ψ }
    have hun : B₁ ∪ B₂ = B := by
      ext q; refine ⟨fun h ↦ h.elim (fun h₁ ↦ h₁.1) (fun h₂ ↦ h₂.1), fun hqB ↦ ?_⟩
      by_cases hφ : Realize q.1 q.2 φ
      · exact Or.inr ⟨hqB, fun hψ ↦ hB q hqB ⟨hφ, hψ⟩⟩
      · exact Or.inl ⟨hqB, hφ⟩
    have hA' := satSet_and.1 hA
    obtain ⟨s₁⟩ := samsonWins_of_isQF (φ := φ) (r := φ.size) hqf.1 le_rfl hA'.1
      (fun _ hq ↦ (Set.mem_sep_iff.1 hq).2)
    obtain ⟨s₂⟩ := samsonWins_of_isQF (φ := ψ) (r := ψ.size) hqf.2 le_rfl hA'.2
      (fun _ hq ↦ (Set.mem_sep_iff.1 hq).2)
    exact SamsonWins.mono (by simpa using hsz) le_rfl
      ⟨.andSplit B₁ B₂ (fun _ h ↦ h.1) (fun _ h ↦ h.1) hun s₁ s₂⟩
  | .ex _ _, _, _, _, hqf, _, _, _ => False.elim hqf
  | .all _ _, _, _, _, hqf, _, _, _ => False.elim hqf

private theorem samsonWins_of_isPrenex {τ : Type*} {n : ℕ} (hn : 0 < n) :
    ∀ {φ : UnaryFormula τ} {r q : ℕ} {A B : Set (ModelInterp τ n)},
      φ.IsPrenex → φ.size ≤ r → φ.quantifierCount ≤ q → SatSet A φ → RefuteSet B φ →
      SamsonWins r q A B
  | .ex x φ, r, q, A, B, hp, hsz, hq, hA, hB => by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.succ_le_succ (Nat.zero_le _))
      (by simpa using hsz))
    obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.succ_le_succ (Nat.zero_le _))
      (by simpa using hq))
    obtain ⟨f, hf⟩ := (satSet_ex_iff hn).1 hA
    obtain ⟨s⟩ := samsonWins_of_isPrenex (φ := φ) hn hp
      (Nat.le_of_succ_le_succ (by simpa using hsz)) (Nat.le_of_succ_le_succ (by simpa using hq))
      hf (refuteSet_ex_iff.1 hB)
    exact ⟨.ex f x s⟩
  | .all x φ, r, q, A, B, hp, hsz, hq, hA, hB => by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.succ_le_succ (Nat.zero_le _))
      (by simpa using hsz))
    obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.succ_le_succ (Nat.zero_le _))
      (by simpa using hq))
    obtain ⟨f, hf⟩ := (refuteSet_all_iff hn).1 hB
    obtain ⟨s⟩ := samsonWins_of_isPrenex (φ := φ) hn hp
      (Nat.le_of_succ_le_succ (by simpa using hsz)) (Nat.le_of_succ_le_succ (by simpa using hq))
      (satSet_all_iff.1 hA) hf
    exact ⟨.all f x s⟩
  | .eq _ _, _, q, _, _, hp, hsz, _, hA, hB
  | .neq _ _, _, q, _, _, hp, hsz, _, hA, hB
  | .pred _ _, _, q, _, _, hp, hsz, _, hA, hB
  | .npred _ _, _, q, _, _, hp, hsz, _, hA, hB
  | .or _ _, _, q, _, _, hp, hsz, _, hA, hB
  | .and _ _, _, q, _, _, hp, hsz, _, hA, hB =>
    (samsonWins_of_isQF hp hsz hA hB).mono le_rfl (Nat.zero_le q)

/-- Game characterization theorem (`thm:gameworks`): for `0 < n`, Samson wins
`FS^τ(r₀, q₀, A₀, B₀)` iff there is a prenex (equivalently, arbitrary) `FO[τ]`-formula of size
at most `r₀` and at most `q₀` quantifiers separating `A₀` from `B₀`. -/
theorem game_characterizes_separation {τ : Type*} {n : ℕ} (hn : 0 < n)
    (A₀ B₀ : Set (ModelInterp τ n)) (r₀ q₀ : ℕ) :
    List.TFAE
      [SamsonWins r₀ q₀ A₀ B₀,
       ∃ φ : UnaryFormula τ, φ.IsPrenex ∧ φ.size ≤ r₀ ∧ φ.quantifierCount ≤ q₀ ∧
         SatSet A₀ φ ∧ RefuteSet B₀ φ,
       ∃ φ : UnaryFormula τ, φ.size ≤ r₀ ∧ φ.quantifierCount ≤ q₀ ∧
         SatSet A₀ φ ∧ RefuteSet B₀ φ] := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  tfae_have 1 → 2 := fun ⟨s⟩ ↦ exists_prenex_of_samsonStrategy s
  tfae_have 2 → 3 := fun ⟨φ, _, hsz, hq, hA, hB⟩ ↦ ⟨φ, hsz, hq, hA, hB⟩
  tfae_have 3 → 2 := by
    rintro ⟨φ, hsz, hq, hA, hB⟩
    refine ⟨φ.toPrenex, φ.isPrenex_toPrenex, ?_, ?_, ?_, ?_⟩
    · simpa using hsz
    · simpa using hq
    · intro p hp; exact (UnaryFormula.realize_toPrenex p.1 φ p.2).2 (hA p hp)
    · intro q hqB hsat; exact hB q hqB ((UnaryFormula.realize_toPrenex q.1 φ q.2).1 hsat)
  tfae_have 2 → 1 := by
    rintro ⟨φ, hp, hsz, hq, hA, hB⟩
    exact samsonWins_of_isPrenex hn hp hsz hq hA hB
  tfae_finish

theorem samsonWins_iff_exists_prenex {τ : Type*} {n : ℕ} (hn : 0 < n)
    (A₀ B₀ : Set (ModelInterp τ n)) (r₀ q₀ : ℕ) :
    SamsonWins r₀ q₀ A₀ B₀ ↔
      ∃ φ : UnaryFormula τ, φ.IsPrenex ∧ φ.size ≤ r₀ ∧ φ.quantifierCount ≤ q₀ ∧
        SatSet A₀ φ ∧ RefuteSet B₀ φ :=
  (game_characterizes_separation hn A₀ B₀ r₀ q₀).out 1 2

theorem samsonWins_iff_exists_formula {τ : Type*} {n : ℕ} (hn : 0 < n)
    (A₀ B₀ : Set (ModelInterp τ n)) (r₀ q₀ : ℕ) :
    SamsonWins r₀ q₀ A₀ B₀ ↔
      ∃ φ : UnaryFormula τ, φ.size ≤ r₀ ∧ φ.quantifierCount ≤ q₀ ∧
        SatSet A₀ φ ∧ RefuteSet B₀ φ :=
  (game_characterizes_separation hn A₀ B₀ r₀ q₀).out 1 3

end GameCharacterization

section ModelShiftAndQuantifiers

/-- Shifting one element of type `π₁` in `M` to a distinct type `π₂` changes only the counts of
`π₁` and `π₂` by `-1` and `+1`. -/
theorem exists_shifted_model {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) {π₁ π₂ : UnaryType τ} (hπ : π₁ ≠ π₂) (hpos : 0 < typeCount M π₁) :
    ∃ M' : UnaryModel τ n, typeCount M' π₁ = typeCount M π₁ - 1 ∧
      typeCount M' π₂ = typeCount M π₂ + 1 ∧
      (∀ π : UnaryType τ, π ≠ π₁ → π ≠ π₂ → typeCount M' π = typeCount M π) := by
  classical
  obtain ⟨a₀, ha₀⟩ := (typeCount_pos_iff M π₁).1 hpos
  let f : Fin n → UnaryType τ := fun a ↦ if a = a₀ then π₂ else typeOf M a
  refine ⟨modelOfTypeAssignment f, ?_, ?_, fun π h₁ h₂ ↦ ?_⟩
  · have hf : Finset.univ.filter (fun a : Fin n ↦ f a = π₁) =
        (Finset.univ.filter (fun a : Fin n ↦ typeOf M a = π₁)).erase a₀ := by
      ext a; by_cases ha : a = a₀ <;> simp [f, ha, hπ.symm]
    rw [typeCount_modelOfTypeAssignment, hf, Finset.card_erase_of_mem
      (Finset.mem_filter.2 ⟨Finset.mem_univ a₀, ha₀⟩), typeCount_def]
  · have hf : Finset.univ.filter (fun a : Fin n ↦ f a = π₂) =
        insert a₀ (Finset.univ.filter (fun a : Fin n ↦ typeOf M a = π₂)) := by
      ext a; by_cases ha : a = a₀ <;> simp [f, ha]
    rw [typeCount_modelOfTypeAssignment, hf, Finset.card_insert_of_notMem (by simp [ha₀, hπ]),
      typeCount_def]
  · have hf : Finset.univ.filter (fun a : Fin n ↦ f a = π) =
        Finset.univ.filter (fun a : Fin n ↦ typeOf M a = π) := by
      ext a; by_cases ha : a = a₀ <;> simp [f, ha, ha₀, h₁.symm, h₂.symm]
    rw [typeCount_modelOfTypeAssignment, hf, typeCount_def]

private noncomputable def ptsOf {n : ℕ} (s : Interp (Fin n)) (W : Finset ℕ)
    (P : Fin n → Prop) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun z : Fin n ↦ P z ∧ ∃ y ∈ W, s y = some z

private lemma mem_ptsOf_iff {n : ℕ} (s : Interp (Fin n)) (W : Finset ℕ) (P : Fin n → Prop)
    (z : Fin n) : z ∈ ptsOf s W P ↔ P z ∧ ∃ y ∈ W, s y = some z := by
  classical
  simp [ptsOf]

private lemma card_ptsOf_le_card {n : ℕ} (s : Interp (Fin n)) (W : Finset ℕ)
    (P : Fin n → Prop) : (ptsOf s W P).card ≤ W.card := by
  classical
  have hmem : ∀ z ∈ ptsOf s W P, ∃ y ∈ W, s y = some z :=
    fun z hz ↦ ((mem_ptsOf_iff s W P z).1 hz).2
  let g : { z : Fin n // z ∈ ptsOf s W P } → { y : ℕ // y ∈ W } := fun z ↦
    ⟨Classical.choose (hmem z.1 z.2), (Classical.choose_spec (hmem z.1 z.2)).1⟩
  have hginj : Function.Injective g := fun z₁ z₂ hg ↦ by
    have hs₁ := (Classical.choose_spec (hmem z₁.1 z₁.2)).2
    have hs₂ := (Classical.choose_spec (hmem z₂.1 z₂.2)).2
    have heq : (g z₁).1 = (g z₂).1 := congr_arg Subtype.val hg
    dsimp [g] at heq; rw [heq] at hs₁
    exact Subtype.ext (Option.some.inj (hs₁.symm.trans hs₂))
  rw [← Fintype.card_coe (ptsOf s W P), ← Fintype.card_coe W]
  exact Fintype.card_le_of_injective g hginj

private lemma card_ptsOf_le_of_partial {τ : Type*} [Fintype τ] {n : ℕ}
    {M₁ M₂ : UnaryModel τ n} {W : Finset ℕ} {s₁ s₂ : Interp (Fin n)} (π : UnaryType τ)
    (htype : ∀ y ∈ W, ∀ b, s₂ y = some b → ∃ a, s₁ y = some a ∧ typeOf M₁ a = typeOf M₂ b)
    (heq : ∀ y ∈ W, ∀ z ∈ W, s₁ y = s₁ z ↔ s₂ y = s₂ z) :
    (ptsOf s₂ W (fun z ↦ typeOf M₂ z = π)).card ≤
      (ptsOf s₁ W (fun z ↦ typeOf M₁ z = π)).card := by
  classical
  let B := ptsOf s₂ W (fun z ↦ typeOf M₂ z = π)
  let A := ptsOf s₁ W (fun z ↦ typeOf M₁ z = π)
  have hmem : ∀ z ∈ B, ∃ y ∈ W, s₂ y = some z := fun z hz ↦ ((mem_ptsOf_iff _ _ _ _).1 hz).2
  let g : { z : Fin n // z ∈ B } → { w : Fin n // w ∈ A } := fun z ↦
    let hy := Classical.choose_spec (hmem z.1 z.2)
    let ha := Classical.choose_spec (htype _ hy.1 z.1 hy.2)
    ⟨Classical.choose (htype _ hy.1 z.1 hy.2),
      (mem_ptsOf_iff _ _ _ _).2 ⟨ha.2.trans ((mem_ptsOf_iff _ _ _ _).1 z.2).1, _, hy.1, ha.1⟩⟩
  have hginj : Function.Injective g := fun z₁ z₂ hg ↦ by
    have h₁ := Classical.choose_spec (hmem z₁.1 z₁.2)
    have h₂ := Classical.choose_spec (hmem z₂.1 z₂.2)
    have hs₁ := (Classical.choose_spec (htype _ h₁.1 z₁.1 h₁.2)).1
    have hs₂ := (Classical.choose_spec (htype _ h₂.1 z₂.1 h₂.2)).1
    have heqval : (g z₁).1 = (g z₂).1 := congr_arg Subtype.val hg; dsimp [g] at heqval
    have hs'_eq := (heq _ h₁.1 _ h₂.1).1 (by rw [hs₁, hs₂, heqval])
    rw [h₁.2, h₂.2] at hs'_eq; exact Subtype.ext (Option.some.inj hs'_eq)
  rw [← Fintype.card_coe B, ← Fintype.card_coe A]; exact Fintype.card_le_of_injective g hginj

private lemma card_ptsOf_lt_typeCount_of_miss {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) (W : Finset ℕ) (s : Interp (Fin n)) (a : Fin n)
    (hhit : ∀ y ∈ W, s y ≠ some a) :
    (ptsOf s W (fun z ↦ typeOf M z = typeOf M a)).card < typeCount M (typeOf M a) := by
  classical
  let π := typeOf M a; let A := ptsOf s W (fun z ↦ typeOf M z = π)
  have haA : a ∉ A := fun hm ↦
    let ⟨y, hy, hsy⟩ := ((mem_ptsOf_iff s W _ a).1 hm).2; hhit y hy hsy
  have hsub : insert a A ⊆ Finset.univ.filter fun z : Fin n ↦ typeOf M z = π :=
    Finset.insert_subset_iff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ a, rfl⟩,
      fun z hz ↦ Finset.mem_filter.2 ⟨Finset.mem_univ z, ((mem_ptsOf_iff s W _ z).1 hz).1⟩⟩
  have hc := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem haA] at hc
  simpa [typeCount_def] using hc

private lemma exists_match_of_bound_left {τ : Type*} [Fintype τ] [DecidableEq τ] {n m : ℕ}
    {M M' : UnaryModel τ n} {π₁ π₂ : UnaryType τ}
    (hm₁ : typeCount M π₁ = m) (hm₂ : m ≤ typeCount M π₂)
    (hm₁' : typeCount M' π₁ = m - 1) (hm₂' : typeCount M' π₂ = typeCount M π₂ + 1)
    (hother : ∀ π, π ≠ π₁ → π ≠ π₂ → typeCount M' π = typeCount M π)
    {W : Finset ℕ} (hW : W.card + 1 < m) {s s' : Interp (Fin n)}
    (htype : ∀ y ∈ W, ∀ a, s y = some a → ∃ b, s' y = some b ∧ typeOf M a = typeOf M' b)
    (htype' : ∀ y ∈ W, ∀ b, s' y = some b → ∃ a, s y = some a ∧ typeOf M a = typeOf M' b)
    (heq : ∀ y ∈ W, ∀ z ∈ W, s y = s z ↔ s' y = s' z) (a : Fin n) :
    ∃ b : Fin n, typeOf M a = typeOf M' b ∧ ∀ y ∈ W, s y = some a ↔ s' y = some b := by
  classical
  by_cases hhit : ∃ y ∈ W, s y = some a
  · obtain ⟨y₀, hy₀, hsy₀⟩ := hhit; obtain ⟨b, hsy₀', hty⟩ := htype y₀ hy₀ a hsy₀
    refine ⟨b, hty, fun y hy ↦ ?_⟩
    have := heq y₀ hy₀ y hy; rw [hsy₀, hsy₀'] at this; simpa [eq_comm] using this
  · push Not at hhit
    let π := typeOf M a; let S' := Finset.univ.filter fun z : Fin n ↦ typeOf M' z = π
    let B := ptsOf s' W (fun z ↦ typeOf M' z = π)
    have hBS : B.card < S'.card := by
      have hBW : B.card ≤ W.card := card_ptsOf_le_card s' W (fun z ↦ typeOf M' z = π)
      by_cases h1 : π = π₁
      · have : S'.card = m - 1 := by rw [← typeCount_def M' π, h1]; exact hm₁'
        omega
      · by_cases h2 : π = π₂
        · have : S'.card = typeCount M π₂ + 1 := by rw [← typeCount_def M' π, h2]; exact hm₂'
          omega
        · have hS' : S'.card = typeCount M π := by
            rw [← typeCount_def M' π]; exact hother π h1 h2
          have hAS : (ptsOf s W (fun z ↦ typeOf M z = π)).card < typeCount M π :=
            card_ptsOf_lt_typeCount_of_miss M W s a hhit
          have hBA : B.card ≤ (ptsOf s W (fun z ↦ typeOf M z = π)).card :=
            card_ptsOf_le_of_partial π htype' heq
          omega
    obtain ⟨b, hb⟩ := Finset.sdiff_nonempty.2 fun hsub ↦
      absurd (Finset.card_le_card hsub) (not_le_of_gt hBS)
    rw [Finset.mem_sdiff] at hb
    have htyb : typeOf M' b = π := (Finset.mem_filter.1 hb.1).2
    refine ⟨b, htyb.symm, fun y hy ↦ ?_⟩
    have hne_b : s' y ≠ some b := fun hsy' ↦ hb.2 ((mem_ptsOf_iff s' W _ b).2 ⟨htyb, y, hy, hsy'⟩)
    simp [hhit y hy, hne_b]

private lemma exists_match_of_bound_right {τ : Type*} [Fintype τ] [DecidableEq τ] {n m : ℕ}
    {M M' : UnaryModel τ n} {π₁ π₂ : UnaryType τ}
    (hm₁ : typeCount M π₁ = m) (hm₂ : m ≤ typeCount M π₂)
    (hother : ∀ π, π ≠ π₁ → π ≠ π₂ → typeCount M' π = typeCount M π)
    {W : Finset ℕ} (hW : W.card + 1 < m) {s s' : Interp (Fin n)}
    (htype : ∀ y ∈ W, ∀ a, s y = some a → ∃ b, s' y = some b ∧ typeOf M a = typeOf M' b)
    (htype' : ∀ y ∈ W, ∀ b, s' y = some b → ∃ a, s y = some a ∧ typeOf M a = typeOf M' b)
    (heq : ∀ y ∈ W, ∀ z ∈ W, s y = s z ↔ s' y = s' z) (b : Fin n) :
    ∃ a : Fin n, typeOf M a = typeOf M' b ∧ ∀ y ∈ W, s y = some a ↔ s' y = some b := by
  classical
  by_cases hhit : ∃ y ∈ W, s' y = some b
  · obtain ⟨y₀, hy₀, hsy₀'⟩ := hhit; obtain ⟨a, hsy₀, hty⟩ := htype' y₀ hy₀ b hsy₀'
    refine ⟨a, hty, fun y hy ↦ ?_⟩
    have := heq y₀ hy₀ y hy; rw [hsy₀, hsy₀'] at this; simpa [eq_comm] using this
  · push Not at hhit
    let π := typeOf M' b; let S := Finset.univ.filter fun z : Fin n ↦ typeOf M z = π
    let A := ptsOf s W (fun z ↦ typeOf M z = π)
    have hAS : A.card < S.card := by
      have hAW : A.card ≤ W.card := card_ptsOf_le_card s W (fun z ↦ typeOf M z = π)
      by_cases h1 : π = π₁
      · have : S.card = m := by rw [← typeCount_def M π, h1]; exact hm₁
        omega
      · by_cases h2 : π = π₂
        · have : S.card = typeCount M π₂ := by rw [← typeCount_def M π, h2]
          omega
        · have hS : S.card = typeCount M' π := by
            rw [← typeCount_def M π]; exact (hother π h1 h2).symm
          have hBS' : (ptsOf s' W (fun z ↦ typeOf M' z = π)).card < typeCount M' π :=
            card_ptsOf_lt_typeCount_of_miss M' W s' b hhit
          have hAB : A.card ≤ (ptsOf s' W (fun z ↦ typeOf M' z = π)).card :=
            card_ptsOf_le_of_partial π
              (fun y hy a ha ↦ let ⟨c, hc, htc⟩ := htype y hy a ha; ⟨c, hc, htc.symm⟩)
              (fun y hy z hz ↦ (heq y hy z hz).symm)
          omega
    obtain ⟨a, ha⟩ := Finset.sdiff_nonempty.2 fun hsub ↦
      absurd (Finset.card_le_card hsub) (not_le_of_gt hAS)
    rw [Finset.mem_sdiff] at ha
    have htya : typeOf M a = π := (Finset.mem_filter.1 ha.1).2
    refine ⟨a, htya, fun y hy ↦ ?_⟩
    have hne_a : s y ≠ some a := fun hsy ↦ ha.2 ((mem_ptsOf_iff s W _ a).2 ⟨htya, y, hy, hsy⟩)
    simp [hne_a, hhit y hy]

private structure PartialIsoRel {τ : Type*} [Fintype τ] {n : ℕ}
    (M M' : UnaryModel τ n) (R : ℕ → ℕ → Prop) (V : Finset ℕ) (s s' : Interp (Fin n)) : Prop where
  eq_iff : ∀ x ∈ V, ∀ y ∈ V, R x y → (s x = s y ↔ s' x = s' y)
  type_left : ∀ x ∈ V, ∀ a, s x = some a → ∃ b, s' x = some b ∧ typeOf M a = typeOf M' b
  type_right : ∀ x ∈ V, ∀ b, s' x = some b → ∃ a, s x = some a ∧ typeOf M a = typeOf M' b
  undef_left : ∀ x ∉ V, s x = none
  undef_right : ∀ x ∉ V, s' x = none

private lemma PartialIsoRel.empty {τ : Type*} [Fintype τ] {n : ℕ}
    (M M' : UnaryModel τ n) (R : ℕ → ℕ → Prop) :
    PartialIsoRel M M' R ∅ emptyInterp emptyInterp :=
  ⟨fun _ hx ↦ False.elim (Finset.notMem_empty _ hx),
   fun _ hx ↦ False.elim (Finset.notMem_empty _ hx),
   fun _ hx ↦ False.elim (Finset.notMem_empty _ hx), fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private lemma PartialIsoRel.symm {τ : Type*} [Fintype τ] {n : ℕ}
    {M M' : UnaryModel τ n} {R : ℕ → ℕ → Prop} {V : Finset ℕ} {s s' : Interp (Fin n)}
    (h : PartialIsoRel M M' R V s s') : PartialIsoRel M' M R V s' s where
  eq_iff x hx y hy hR := (h.eq_iff x hx y hy hR).symm
  type_left x hx b hb := let ⟨a, ha, ht⟩ := h.type_right x hx b hb; ⟨a, ha, ht.symm⟩
  type_right x hx a ha := let ⟨b, hb, ht⟩ := h.type_left x hx a ha; ⟨b, hb, ht.symm⟩
  undef_left := h.undef_right; undef_right := h.undef_left

private lemma PartialIsoRel.update {τ : Type*} [Fintype τ] {n : ℕ}
    {M M' : UnaryModel τ n} {R : ℕ → ℕ → Prop} (hR : ∀ {u v}, R u v → R v u)
    {V : Finset ℕ} {s s' : Interp (Fin n)} (h : PartialIsoRel M M' R V s s')
    (x : ℕ) (a b : Fin n) (ht : typeOf M a = typeOf M' b)
    (heqx : ∀ y ∈ V.erase x, R x y → (s y = some a ↔ s' y = some b)) :
    PartialIsoRel M M' R (insert x V) (s.update x a) (s'.update x b) where
  eq_iff u hu v hv hRuv := by
    by_cases hux : u = x <;> by_cases hvx : v = x
    · subst hux; subst hvx; simp
    · subst hux; have hvV := (Finset.mem_insert.1 hv).resolve_left hvx
      simp only [Interp.update_self, Interp.update_of_ne _ hvx]
      simpa [eq_comm] using heqx v (Finset.mem_erase.2 ⟨hvx, hvV⟩) hRuv
    · subst hvx; have huV := (Finset.mem_insert.1 hu).resolve_left hux
      simp only [Interp.update_self, Interp.update_of_ne _ hux]
      exact heqx u (Finset.mem_erase.2 ⟨hux, huV⟩) (hR hRuv)
    · simp only [Interp.update_of_ne _ hux, Interp.update_of_ne _ hvx]
      exact h.eq_iff u ((Finset.mem_insert.1 hu).resolve_left hux)
        v ((Finset.mem_insert.1 hv).resolve_left hvx) hRuv
  type_left u hu c huc := by
    by_cases hux : u = x
    · subst hux; rw [Interp.update_self, Option.some.injEq] at huc; subst huc
      exact ⟨b, Interp.update_self _ _ _, ht⟩
    · rw [Interp.update_of_ne _ hux] at huc ⊢
      exact h.type_left u ((Finset.mem_insert.1 hu).resolve_left hux) c huc
  type_right u hu c huc := by
    by_cases hux : u = x
    · subst hux; rw [Interp.update_self, Option.some.injEq] at huc; subst huc
      exact ⟨a, Interp.update_self _ _ _, ht⟩
    · rw [Interp.update_of_ne _ hux] at huc ⊢
      exact h.type_right u ((Finset.mem_insert.1 hu).resolve_left hux) c huc
  undef_left u hu := by
    have hux : u ≠ x := fun hEq ↦ hu (hEq ▸ Finset.mem_insert_self x V)
    rw [Interp.update_of_ne _ hux]
    exact h.undef_left u (fun hm ↦ hu (Finset.mem_insert_of_mem hm))
  undef_right u hu := by
    have hux : u ≠ x := fun hEq ↦ hu (hEq ▸ Finset.mem_insert_self x V)
    rw [Interp.update_of_ne _ hux]
    exact h.undef_right u (fun hm ↦ hu (Finset.mem_insert_of_mem hm))

private lemma PartialIsoRel.realize_atom_mp {τ : Type*} [Fintype τ] {n : ℕ}
    {M M' : UnaryModel τ n} {R : ℕ → ℕ → Prop} {V : Finset ℕ} {s s' : Interp (Fin n)}
    (h : PartialIsoRel M M' R V s s') {α : UnaryFormula τ} (hα : α.IsAtom)
    (hR : ∀ x y, α = .eq x y ∨ α = .neq x y → R x y) :
    Realize M s α → Realize M' s' α := by
  cases α with
  | eq x y =>
    rintro ⟨a, b, hxa, hyb, rfl⟩
    by_cases hx : x ∈ V <;> by_cases hy : y ∈ V
    · obtain ⟨a', hxa', _⟩ := h.type_left x hx a hxa; obtain ⟨b', hyb', _⟩ := h.type_left y hy a hyb
      have hss := (h.eq_iff x hx y hy (hR x y (Or.inl rfl))).1 (hxa.trans hyb.symm)
      rw [hxa', hyb', Option.some.injEq] at hss; exact ⟨a', b', hxa', hyb', hss⟩
    · simp [h.undef_left y hy] at hyb
    · simp [h.undef_left x hx] at hxa
    · simp [h.undef_left x hx] at hxa
  | neq x y =>
    rintro ⟨a, b, hxa, hyb, hne⟩
    by_cases hx : x ∈ V <;> by_cases hy : y ∈ V
    · obtain ⟨a', hxa', _⟩ := h.type_left x hx a hxa; obtain ⟨b', hyb', _⟩ := h.type_left y hy b hyb
      refine ⟨a', b', hxa', hyb', fun hEq ↦ hne ?_⟩
      have hss := (h.eq_iff x hx y hy (hR x y (Or.inr rfl))).2 (by rw [hxa', hyb', hEq])
      rw [hxa, hyb, Option.some.injEq] at hss; exact hss
    · simp [h.undef_left y hy] at hyb
    · simp [h.undef_left x hx] at hxa
    · simp [h.undef_left x hx] at hxa
  | pred P x =>
    rintro ⟨a, hxa, hP⟩
    by_cases hx : x ∈ V
    · obtain ⟨b, hxb, hty⟩ := h.type_left x hx a hxa
      exact ⟨b, hxb, (mem_typeOf_iff M' b P).1 (hty ▸ (mem_typeOf_iff M a P).2 hP)⟩
    · simp [h.undef_left x hx] at hxa
  | npred P x =>
    rintro ⟨a, hxa, hP⟩
    by_cases hx : x ∈ V
    · obtain ⟨b, hxb, hty⟩ := h.type_left x hx a hxa
      exact ⟨b, hxb, fun hP' ↦ hP ((mem_typeOf_iff M a P).1
        (hty.symm ▸ (mem_typeOf_iff M' b P).2 hP'))⟩
    · simp [h.undef_left x hx] at hxa
  | or | and | ex | all => exact False.elim hα

private lemma PartialIsoRel.realize_atom_iff {τ : Type*} [Fintype τ] {n : ℕ}
    {M M' : UnaryModel τ n} {R : ℕ → ℕ → Prop} {V : Finset ℕ} {s s' : Interp (Fin n)}
    (h : PartialIsoRel M M' R V s s') {α : UnaryFormula τ} (hα : α.IsAtom)
    (hR : ∀ x y, α = .eq x y ∨ α = .neq x y → R x y) :
    Realize M s α ↔ Realize M' s' α :=
  ⟨h.realize_atom_mp hα hR, h.symm.realize_atom_mp hα hR⟩

private lemma no_samsonStrategy_of_partialIsoRel {τ : Type*} [Fintype τ] [DecidableEq τ] {n m : ℕ}
    {M M' : UnaryModel τ n} {π₁ π₂ : UnaryType τ}
    (hm₁ : typeCount M π₁ = m) (hm₂ : m ≤ typeCount M π₂)
    (hm₁' : typeCount M' π₁ = m - 1) (hm₂' : typeCount M' π₂ = typeCount M π₂ + 1)
    (hother : ∀ π, π ≠ π₁ → π ≠ π₂ → typeCount M' π = typeCount M π) :
    ∀ {r q : ℕ} {A B : Set (ModelInterp τ n)}, SamsonStrategy r q A B →
      ∀ {V : Finset ℕ} {s s' : Interp (Fin n)}, PartialIsoRel M M' (fun _ _ ↦ True) V s s' →
        (M, s) ∈ A → (M', s') ∈ B → V.card + q < m → False
  | _, _, _, _, .ex (q := q) f x t, V, s, s', hp, hsA, hsB, hcard => by
    classical
    have hW : (V.erase x).card + 1 < m :=
      lt_of_le_of_lt (Nat.add_le_add_right Finset.card_erase_le 1) (by omega)
    have hm : ∀ {y}, y ∈ V.erase x → y ∈ V := fun hy ↦ (Finset.mem_erase.1 hy).2
    obtain ⟨b, hty, heqx⟩ := exists_match_of_bound_left hm₁ hm₂ hm₁' hm₂' hother hW
      (fun y hy ↦ hp.type_left y (hm hy)) (fun y hy ↦ hp.type_right y (hm hy))
      (fun y hy z hz ↦ hp.eq_iff y (hm hy) z (hm hz) trivial) (f (M, s))
    have hcard' : (insert x V).card + q < m :=
      lt_of_le_of_lt (Nat.add_le_add_right (Finset.card_insert_le _ _) q) (by omega)
    exact no_samsonStrategy_of_partialIsoRel hm₁ hm₂ hm₁' hm₂' hother t
      (hp.update (fun h ↦ h) x (f (M, s)) b hty fun y hy _ ↦ heqx y hy)
      ⟨(M, s), hsA, rfl⟩ ⟨(M', s'), hsB, b, rfl⟩ hcard'
  | _, _, _, _, .all (q := q) f x t, V, s, s', hp, hsA, hsB, hcard => by
    classical
    have hW : (V.erase x).card + 1 < m :=
      lt_of_le_of_lt (Nat.add_le_add_right Finset.card_erase_le 1) (by omega)
    have hm : ∀ {y}, y ∈ V.erase x → y ∈ V := fun hy ↦ (Finset.mem_erase.1 hy).2
    obtain ⟨a, hty, heqx⟩ := exists_match_of_bound_right hm₁ hm₂ hother hW
      (fun y hy ↦ hp.type_left y (hm hy)) (fun y hy ↦ hp.type_right y (hm hy))
      (fun y hy z hz ↦ hp.eq_iff y (hm hy) z (hm hz) trivial) (f (M', s'))
    have hcard' : (insert x V).card + q < m :=
      lt_of_le_of_lt (Nat.add_le_add_right (Finset.card_insert_le _ _) q) (by omega)
    exact no_samsonStrategy_of_partialIsoRel hm₁ hm₂ hm₁' hm₂' hother t
      (hp.update (fun h ↦ h) x a (f (M', s')) hty fun y hy _ ↦ heqx y hy)
      ⟨(M, s), hsA, a, rfl⟩ ⟨(M', s'), hsB, rfl⟩ hcard'
  | _, _, _, _, .phaseChange t, V, s, s', hp, hsA, hsB, hcard =>
    no_samsonStrategy_of_partialIsoRel hm₁ hm₂ hm₁' hm₂' hother t hp hsA hsB (by omega)
  | _, _, _, _, .andSplit _ _ _ _ hun t₁ t₂, V, s, s', hp, hsA, hsB, hcard => by
    rw [← hun] at hsB; rcases hsB with h₁ | h₂
    · exact no_samsonStrategy_of_partialIsoRel hm₁ hm₂ hm₁' hm₂' hother t₁ hp hsA h₁ hcard
    · exact no_samsonStrategy_of_partialIsoRel hm₁ hm₂ hm₁' hm₂' hother t₂ hp hsA h₂ hcard
  | _, _, _, _, .orSplit _ _ _ _ hun t₁ t₂, V, s, s', hp, hsA, hsB, hcard => by
    rw [← hun] at hsA; rcases hsA with h₁ | h₂
    · exact no_samsonStrategy_of_partialIsoRel hm₁ hm₂ hm₁' hm₂' hother t₁ hp h₁ hsB hcard
    · exact no_samsonStrategy_of_partialIsoRel hm₁ hm₂ hm₁' hm₂' hother t₂ hp h₂ hsB hcard
  | _, _, _, _, .atom α hα hA hB, _, _, _, hp, hsA, hsB, _ =>
    hB _ hsB ((hp.realize_atom_iff hα fun _ _ _ ↦ trivial).1 (hA _ hsA))

/-- Quantifier lower bound (`lem:quantifiers`): any formula separating `M` from a model `M'`
obtained by shifting one point from a type `π₁` of count `m` to a distinct type `π₂` of count
`≥ m` has at least `m` quantifiers. -/
theorem quantifiers_ge_of_one_point_shift {τ : Type*} [Fintype τ] [DecidableEq τ] {n m : ℕ}
    {M M' : UnaryModel τ n} {π₁ π₂ : UnaryType τ}
    (hm₁ : typeCount M π₁ = m) (hm₂ : m ≤ typeCount M π₂)
    (hm₁' : typeCount M' π₁ = m - 1) (hm₂' : typeCount M' π₂ = typeCount M π₂ + 1)
    (hother : ∀ π, π ≠ π₁ → π ≠ π₂ → typeCount M' π = typeCount M π)
    {φ : UnaryFormula τ}
    (hA : SatSet {(M, emptyInterp)} φ) (hB : RefuteSet {(M', emptyInterp)} φ) :
    m ≤ φ.quantifierCount := by
  by_cases hm : m = 0
  · subst hm; exact Nat.zero_le _
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    obtain ⟨a₀, _⟩ := (typeCount_pos_iff M π₁).1 (hm₁ ▸ hmpos)
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) a₀.isLt
    by_contra hlt
    have hq : φ.quantifierCount ≤ m - 1 := by omega
    obtain ⟨s⟩ := (samsonWins_iff_exists_formula hn {(M, emptyInterp)} {(M', emptyInterp)}
      (φ.size + m) (m - 1)).2 ⟨φ, Nat.le_add_right _ _, hq, hA, hB⟩
    exact no_samsonStrategy_of_partialIsoRel hm₁ hm₂ hm₁' hm₂' hother s
      (PartialIsoRel.empty M M' _) rfl rfl (by simp; omega)

end ModelShiftAndQuantifiers

section AtomicPhaseAndComponents

/-- A finite set of atomic formulas `Γ` separates `A` from `B` if for every pair
`(p, q) ∈ A × B` there is `α ∈ Γ` true at `p` and false at `q`. -/
def SeparatesAtoms {τ : Type*} {n : ℕ} (Γ : Finset (UnaryFormula τ))
    (A B : Set (ModelInterp τ n)) : Prop :=
  (∀ α ∈ Γ, α.IsAtom) ∧
    ∀ p ∈ A, ∀ q ∈ B, ∃ α ∈ Γ, Realize p.1 p.2 α ∧ ¬ Realize q.1 q.2 α

lemma separatesAtoms_def {τ : Type*} {n : ℕ} (Γ : Finset (UnaryFormula τ))
    (A B : Set (ModelInterp τ n)) :
    SeparatesAtoms Γ A B ↔
      (∀ α ∈ Γ, α.IsAtom) ∧
        ∀ p ∈ A, ∀ q ∈ B, ∃ α ∈ Γ, Realize p.1 p.2 α ∧ ¬ Realize q.1 q.2 α := Iff.rfl

private theorem exists_separatesAtoms_of_samsonStrategy_aux {τ : Type*} {n : ℕ} :
    ∀ {r q : ℕ} {A B : Set (ModelInterp τ n)}, SamsonStrategy r q A B → q = 0 →
      ∃ Γ : Finset (UnaryFormula τ), SeparatesAtoms Γ A B ∧ 2 * Γ.card ≤ r + 1
  | _, _, _, _, .ex _ _ _, hq | _, _, _, _, .all _ _ _, hq
  | _, _, _, _, .phaseChange _, hq => absurd hq (Nat.succ_ne_zero _)
  | _, _, _, _, .andSplit B₁ B₂ _ _ hun s₁ s₂, _ => by
    classical
    obtain ⟨Γ₁, ⟨hAt₁, hSep₁⟩, _⟩ := exists_separatesAtoms_of_samsonStrategy_aux s₁ rfl
    obtain ⟨Γ₂, ⟨hAt₂, hSep₂⟩, _⟩ := exists_separatesAtoms_of_samsonStrategy_aux s₂ rfl
    refine ⟨Γ₁ ∪ Γ₂, ⟨fun α hα ↦ (Finset.mem_union.1 hα).elim (hAt₁ α) (hAt₂ α),
      fun p hp q hq ↦ ?_⟩, (Nat.mul_le_mul_left 2 (Finset.card_union_le Γ₁ Γ₂)).trans (by omega)⟩
    rw [← hun] at hq
    rcases hq with h₁ | h₂
    · obtain ⟨α, hα, hpα, hqα⟩ := hSep₁ p hp q h₁; exact ⟨α, Finset.mem_union_left _ hα, hpα, hqα⟩
    · obtain ⟨α, hα, hpα, hqα⟩ := hSep₂ p hp q h₂; exact ⟨α, Finset.mem_union_right _ hα, hpα, hqα⟩
  | _, _, _, _, .orSplit A₁ A₂ _ _ hun s₁ s₂, _ => by
    classical
    obtain ⟨Γ₁, ⟨hAt₁, hSep₁⟩, _⟩ := exists_separatesAtoms_of_samsonStrategy_aux s₁ rfl
    obtain ⟨Γ₂, ⟨hAt₂, hSep₂⟩, _⟩ := exists_separatesAtoms_of_samsonStrategy_aux s₂ rfl
    refine ⟨Γ₁ ∪ Γ₂, ⟨fun α hα ↦ (Finset.mem_union.1 hα).elim (hAt₁ α) (hAt₂ α),
      fun p hp q hq ↦ ?_⟩, (Nat.mul_le_mul_left 2 (Finset.card_union_le Γ₁ Γ₂)).trans (by omega)⟩
    rw [← hun] at hp
    rcases hp with h₁ | h₂
    · obtain ⟨α, hα, hpα, hqα⟩ := hSep₁ p h₁ q hq; exact ⟨α, Finset.mem_union_left _ hα, hpα, hqα⟩
    · obtain ⟨α, hα, hpα, hqα⟩ := hSep₂ p h₂ q hq; exact ⟨α, Finset.mem_union_right _ hα, hpα, hqα⟩
  | _, _, _, _, .atom α hα hA hB, _ => by
    classical
    exact ⟨{α}, ⟨fun β hβ ↦ (Finset.mem_singleton.1 hβ) ▸ hα,
      fun p hp q hq ↦ ⟨α, Finset.mem_singleton_self α, hA p hp, hB q hq⟩⟩, by simp⟩

/-- Every atomic-phase winning strategy extracts a separating set `Γ` of atoms with
`2 * Γ.card ≤ r + 1`. -/
theorem exists_separatesAtoms_of_samsonStrategy {τ : Type*} {n r : ℕ}
    {A B : Set (ModelInterp τ n)} (s : SamsonStrategy r 0 A B) :
    ∃ Γ : Finset (UnaryFormula τ), SeparatesAtoms Γ A B ∧ 2 * Γ.card ≤ r + 1 :=
  exists_separatesAtoms_of_samsonStrategy_aux s rfl

/-- Atomic-phase lower bound (`lem:qfreephase`): if every atomic separating set `Γ` for `(A, B)`
satisfies `r + 1 < 2 * Γ.card`, then Delilah wins from `(r, 0, A, B)`. -/
theorem delilahWins_atomicPhase_of_lt_two_mul_atomSet {τ : Type*} {n r : ℕ}
    {A B : Set (ModelInterp τ n)}
    (h : ∀ Γ : Finset (UnaryFormula τ), SeparatesAtoms Γ A B → r + 1 < 2 * Γ.card) :
    DelilahWins r 0 A B := by
  rintro ⟨s⟩; obtain ⟨Γ, hsep, hle⟩ := exists_separatesAtoms_of_samsonStrategy s
  exact absurd hle (not_le_of_gt (h Γ hsep))

theorem delilahWins_atomicPhase_of_nonempty {τ : Type*} {n r : ℕ}
    {A B : Set (ModelInterp τ n)} (hA : A.Nonempty) (hB : B.Nonempty)
    (h : ∀ Γ : Finset (UnaryFormula τ), SeparatesAtoms Γ A B → r < 2 * Γ.card - 1) :
    DelilahWins r 0 A B := by
  refine delilahWins_atomicPhase_of_lt_two_mul_atomSet fun Γ hsep ↦ ?_
  obtain ⟨p, hp⟩ := hA; obtain ⟨q, hq⟩ := hB; obtain ⟨α, hα, _⟩ := hsep.2 p hp q hq
  have hpos : 0 < Γ.card := Finset.card_pos.2 ⟨α, hα⟩; have hlt := h Γ hsep; omega

/-- Finset of all atomic formulas occurring in a `UnaryFormula`. -/
def atomsOf {τ : Type*} [DecidableEq τ] : UnaryFormula τ → Finset (UnaryFormula τ)
  | .eq x y => {.eq x y}
  | .neq x y => {.neq x y}
  | .pred P x => {.pred P x}
  | .npred P x => {.npred P x}
  | .or φ ψ | .and φ ψ => atomsOf φ ∪ atomsOf ψ
  | .ex _ φ | .all _ φ => atomsOf φ

theorem atomsOf_isAtom {τ : Type*} [DecidableEq τ] :
    ∀ (φ : UnaryFormula τ) {α : UnaryFormula τ}, α ∈ atomsOf φ → α.IsAtom
  | .eq _ _, _, h | .neq _ _, _, h | .pred _ _, _, h | .npred _ _, _, h => by
    simp only [atomsOf, Finset.mem_singleton] at h; subst h; trivial
  | .or φ ψ, _, h | .and φ ψ, _, h =>
    (Finset.mem_union.1 h).elim (atomsOf_isAtom φ) (atomsOf_isAtom ψ)
  | .ex _ φ, _, h | .all _ φ, _, h => atomsOf_isAtom φ h

theorem card_atomsOf_le_atomCount {τ : Type*} [DecidableEq τ] :
    ∀ φ : UnaryFormula τ, (atomsOf φ).card ≤ φ.atomCount
  | .eq _ _ | .neq _ _ | .pred _ _ | .npred _ _ => by simp [atomsOf]
  | .or φ ψ | .and φ ψ => by
    simp only [atomsOf, UnaryFormula.atomCount]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      (card_atomsOf_le_atomCount φ) (card_atomsOf_le_atomCount ψ))
  | .ex _ φ | .all _ φ => card_atomsOf_le_atomCount φ

/-- Variables occurring in an atomic formula (`∅` for non-atomic formulas). -/
@[simp] def atomVars {τ : Type*} : UnaryFormula τ → Finset ℕ
  | .eq x y | .neq x y => {x, y}
  | .pred _ x | .npred _ x => {x}
  | _ => ∅

/-- Variables occurring in a finset of formulas `Γ`. -/
def varsOf {τ : Type*} (Γ : Finset (UnaryFormula τ)) : Finset ℕ := Γ.biUnion atomVars

/-- Variable-graph connected-component equivalence relation generated by equality and inequality
atoms in `Γ`. -/
def SameComp {τ : Type*} (Γ : Finset (UnaryFormula τ)) : ℕ → ℕ → Prop :=
  Relation.EqvGen fun x y ↦ ∃ α ∈ Γ, α = .eq x y ∨ α = .neq x y

lemma sameComp_refl {τ : Type*} (Γ : Finset (UnaryFormula τ)) (x : ℕ) : SameComp Γ x x :=
  Relation.EqvGen.refl x

lemma sameComp_symm {τ : Type*} {Γ : Finset (UnaryFormula τ)} {x y : ℕ}
    (h : SameComp Γ x y) : SameComp Γ y x := Relation.EqvGen.symm x y h

lemma sameComp_trans {τ : Type*} {Γ : Finset (UnaryFormula τ)} {x y z : ℕ}
    (h₁ : SameComp Γ x y) (h₂ : SameComp Γ y z) : SameComp Γ x z :=
  Relation.EqvGen.trans x y z h₁ h₂

lemma sameComp_mono {τ : Type*} {Γ Γ' : Finset (UnaryFormula τ)} (hsub : Γ ⊆ Γ')
    {x y : ℕ} (h : SameComp Γ x y) : SameComp Γ' x y := by
  induction h with
  | rel _ _ hr => obtain ⟨α, hα, hEq⟩ := hr; exact Relation.EqvGen.rel _ _ ⟨α, hsub hα, hEq⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Connected component of `v` inside `insert v (varsOf Γ)`. -/
noncomputable def compSpan {τ : Type*} (Γ : Finset (UnaryFormula τ)) (v : ℕ) : Finset ℕ := by
  classical
  exact (insert v (varsOf Γ)).filter (SameComp Γ v)

lemma mem_compSpan_iff {τ : Type*} (Γ : Finset (UnaryFormula τ)) (v w : ℕ) :
    w ∈ compSpan Γ v ↔ (w = v ∨ w ∈ varsOf Γ) ∧ SameComp Γ v w := by
  classical
  simp [compSpan]

private def isEdgeAtom {τ : Type*} : UnaryFormula τ → Bool
  | .eq _ _ | .neq _ _ => true
  | _ => false

/-- Equality and inequality atoms of `Γ` whose variables lie in the connected component of `v`. -/
noncomputable def compEdges {τ : Type*} (Γ : Finset (UnaryFormula τ)) (v : ℕ) :
    Finset (UnaryFormula τ) := by
  classical
  exact Γ.filter fun α ↦ ∃ x y, (α = .eq x y ∨ α = .neq x y) ∧ SameComp Γ v x

lemma mem_compEdges_iff {τ : Type*} (Γ : Finset (UnaryFormula τ)) (v : ℕ) (α : UnaryFormula τ) :
    α ∈ compEdges Γ v ↔ α ∈ Γ ∧ ∃ x y, (α = .eq x y ∨ α = .neq x y) ∧ SameComp Γ v x := by
  classical
  simp [compEdges]

lemma compEdges_subset {τ : Type*} (Γ : Finset (UnaryFormula τ)) (v : ℕ) :
    compEdges Γ v ⊆ Γ := by
  classical
  exact Finset.filter_subset _ _

private lemma sameComp_insert_eq {τ : Type*} [DecidableEq (UnaryFormula τ)]
    (Γ : Finset (UnaryFormula τ)) {α : UnaryFormula τ} {x y : ℕ}
    (hα : α = .eq x y ∨ α = .neq x y) {v w : ℕ} (h : SameComp (insert α Γ) v w) :
    SameComp Γ v w ∨ (SameComp Γ v x ∧ SameComp Γ y w) ∨ (SameComp Γ v y ∧ SameComp Γ x w) := by
  induction h with
  | rel a b hr =>
    obtain ⟨β, hβ, hβeq⟩ := hr
    rcases Finset.mem_insert.1 hβ with rfl | hβΓ
    · rcases hα with rfl | rfl <;> rcases hβeq with hEq | hEq <;> cases hEq <;>
        exact Or.inr (Or.inl ⟨Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩)
    · exact Or.inl (Relation.EqvGen.rel a b ⟨β, hβΓ, hβeq⟩)
  | refl => exact Or.inl (Relation.EqvGen.refl _)
  | symm _ _ _ ih =>
    rcases ih with h₁ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl (sameComp_symm h₁)
    · exact Or.inr (Or.inr ⟨sameComp_symm h₂, sameComp_symm h₁⟩)
    · exact Or.inr (Or.inl ⟨sameComp_symm h₂, sameComp_symm h₁⟩)
  | trans _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ha | ⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂⟩ <;> rcases ih₂ with hb | ⟨hb₁, hb₂⟩ | ⟨hb₁, hb₂⟩
    · exact Or.inl (sameComp_trans ha hb)
    · exact Or.inr (Or.inl ⟨sameComp_trans ha hb₁, hb₂⟩)
    · exact Or.inr (Or.inr ⟨sameComp_trans ha hb₁, hb₂⟩)
    · exact Or.inr (Or.inl ⟨ha₁, sameComp_trans ha₂ hb⟩)
    · exact Or.inr (Or.inl ⟨ha₁, hb₂⟩)
    · exact Or.inl (sameComp_trans ha₁ hb₂)
    · exact Or.inr (Or.inr ⟨ha₁, sameComp_trans ha₂ hb⟩)
    · exact Or.inl (sameComp_trans ha₁ hb₂)
    · exact Or.inr (Or.inr ⟨ha₁, hb₂⟩)

private lemma sameComp_mem_varsOf_of_ne {τ : Type*} {Γ : Finset (UnaryFormula τ)}
    {u v : ℕ} (h : SameComp Γ u v) (hne : u ≠ v) : u ∈ varsOf Γ ∧ v ∈ varsOf Γ := by
  induction h with
  | rel _ _ hr =>
    obtain ⟨α, hα, hEq⟩ := hr
    rcases hEq with hEq | hEq <;> rw [hEq] at hα <;>
      exact ⟨Finset.mem_biUnion.2 ⟨_, hα, by simp⟩, Finset.mem_biUnion.2 ⟨_, hα, by simp⟩⟩
  | refl => exact absurd rfl hne
  | symm _ _ _ ih => have := ih hne.symm; exact ⟨this.2, this.1⟩
  | trans a b c _ _ ih₁ ih₂ =>
    by_cases hab : a = b; · subst hab; exact ih₂ hne
    · by_cases hbc : b = c; · subst hbc; exact ih₁ hne
      · exact ⟨(ih₁ hab).1, (ih₂ hbc).2⟩

private lemma sameComp_insert_nonEdge {τ : Type*} [DecidableEq (UnaryFormula τ)]
    (Γ : Finset (UnaryFormula τ)) {α : UnaryFormula τ} (hα : isEdgeAtom α = false) {u v : ℕ} :
    SameComp (insert α Γ) u v ↔ SameComp Γ u v := by
  refine ⟨fun h ↦ ?_, sameComp_mono (Finset.subset_insert α Γ)⟩
  induction h with
  | rel a b hr =>
    obtain ⟨β, hβ, hEq⟩ := hr
    rcases Finset.mem_insert.1 hβ with rfl | hβΓ
    · rcases hEq with rfl | rfl <;> simp [isEdgeAtom] at hα
    · exact Relation.EqvGen.rel a b ⟨β, hβΓ, hEq⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact sameComp_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact sameComp_trans ih₁ ih₂

private lemma mem_compSpan_of_sameComp {τ : Type*} {Γ : Finset (UnaryFormula τ)} {u w : ℕ}
    (h : SameComp Γ u w) : w ∈ compSpan Γ u := by
  refine (mem_compSpan_iff Γ u w).2 ⟨?_, h⟩
  by_cases huw : u = w; · exact Or.inl huw.symm
  · exact Or.inr (sameComp_mem_varsOf_of_ne h huw).2

private lemma card_compSpan_le_of_sameComp_imp {τ : Type*} [DecidableEq (UnaryFormula τ)]
    (Γ : Finset (UnaryFormula τ)) (α : UnaryFormula τ) (v : ℕ)
    (himp : ∀ w, SameComp (insert α Γ) v w → SameComp Γ v w)
    (ih : (compSpan Γ v).card ≤ (compEdges Γ v).card + 1) :
    (compSpan (insert α Γ) v).card ≤ (compEdges (insert α Γ) v).card + 1 := by
  classical
  have hsub : compSpan (insert α Γ) v ⊆ compSpan Γ v :=
    fun w hw ↦ mem_compSpan_of_sameComp (himp w ((mem_compSpan_iff _ _ _).1 hw).2)
  have hedges : compEdges Γ v ⊆ compEdges (insert α Γ) v := fun β hβ ↦ by
    rw [mem_compEdges_iff] at hβ ⊢
    exact ⟨Finset.mem_insert_of_mem hβ.1, let ⟨x₁, y₁, he, hs⟩ := hβ.2
      ⟨x₁, y₁, he, sameComp_mono (Finset.subset_insert α Γ) hs⟩⟩
  exact (Finset.card_le_card hsub).trans (ih.trans
    (Nat.add_le_add_right (Finset.card_le_card hedges) 1))

private lemma card_compSpan_insert_edge {τ : Type*} [DecidableEq (UnaryFormula τ)]
    (Γ : Finset (UnaryFormula τ)) {α : UnaryFormula τ} {x y : ℕ}
    (hα_edge : α = .eq x y ∨ α = .neq x y) (hnotmem : α ∉ Γ) (v : ℕ)
    (ihv : (compSpan Γ v).card ≤ (compEdges Γ v).card + 1)
    (ihx : (compSpan Γ x).card ≤ (compEdges Γ x).card + 1)
    (ihy : (compSpan Γ y).card ≤ (compEdges Γ y).card + 1) :
    (compSpan (insert α Γ) v).card ≤ (compEdges (insert α Γ) v).card + 1 := by
  classical
  have hα_sc : SameComp (insert α Γ) x y :=
    Relation.EqvGen.rel x y ⟨α, Finset.mem_insert_self α Γ, hα_edge⟩
  by_cases hvx : SameComp (insert α Γ) v x
  · by_cases hxy : SameComp Γ x y
    · refine card_compSpan_le_of_sameComp_imp Γ α v (fun w hw ↦ ?_) ihv
      rcases sameComp_insert_eq Γ hα_edge hw with h₁ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact h₁
      · exact sameComp_trans h₁ (sameComp_trans hxy h₂)
      · exact sameComp_trans h₁ (sameComp_trans (sameComp_symm hxy) h₂)
    · have hsub : compSpan (insert α Γ) v ⊆ compSpan Γ x ∪ compSpan Γ y := by
        intro w hw
        have hxw := sameComp_trans (sameComp_symm hvx) ((mem_compSpan_iff _ _ _).1 hw).2
        rcases sameComp_insert_eq Γ hα_edge hxw with hxw' | ⟨_, hyw'⟩ | ⟨_, hyw'⟩
        · exact Finset.mem_union_left _ (mem_compSpan_of_sameComp hxw')
        · exact Finset.mem_union_right _ (mem_compSpan_of_sameComp hyw')
        · exact Finset.mem_union_left _ (mem_compSpan_of_sameComp hyw')
      have hdisj : Disjoint (compEdges Γ x) (compEdges Γ y) := by
        rw [Finset.disjoint_left]; intro β hβx hβy
        obtain ⟨x₁, y₁, he₁, hs₁⟩ := ((mem_compEdges_iff _ _ _).1 hβx).2
        obtain ⟨x₂, y₂, he₂, hs₂⟩ := ((mem_compEdges_iff _ _ _).1 hβy).2
        have hxeq : x₁ = x₂ := by
          rcases he₁ with rfl | rfl <;> rcases he₂ with h₂ | h₂ <;> cases h₂ <;> rfl
        subst hxeq; exact hxy (sameComp_trans hs₁ (sameComp_symm hs₂))
      have hα_mem : α ∈ compEdges (insert α Γ) v :=
        (mem_compEdges_iff _ v α).2 ⟨Finset.mem_insert_self α Γ, x, y, hα_edge, hvx⟩
      have hedges_sub : compEdges Γ x ∪ compEdges Γ y ⊆ (compEdges (insert α Γ) v).erase α := by
        intro β hβ
        have hβΓ : β ∈ Γ := (Finset.mem_union.1 hβ).elim
          (fun h ↦ ((mem_compEdges_iff _ _ _).1 h).1) (fun h ↦ ((mem_compEdges_iff _ _ _).1 h).1)
        refine Finset.mem_erase.2 ⟨fun hEq ↦ hnotmem (hEq ▸ hβΓ),
          (mem_compEdges_iff _ v β).2 ⟨Finset.mem_insert_of_mem hβΓ, ?_⟩⟩
        rcases Finset.mem_union.1 hβ with h₁ | h₂
        · obtain ⟨_, u₁, v₁, he, hs⟩ := (mem_compEdges_iff _ x β).1 h₁
          exact ⟨u₁, v₁, he, sameComp_trans hvx (sameComp_mono (Finset.subset_insert α Γ) hs)⟩
        · obtain ⟨_, u₁, v₁, he, hs⟩ := (mem_compEdges_iff _ y β).1 h₂
          exact ⟨u₁, v₁, he, sameComp_trans (sameComp_trans hvx hα_sc)
            (sameComp_mono (Finset.subset_insert α Γ) hs)⟩
      have hc_edges : (compEdges Γ x).card + (compEdges Γ y).card + 1 ≤
          (compEdges (insert α Γ) v).card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        have hcard_le := Finset.card_le_card hedges_sub
        rw [Finset.card_erase_of_mem hα_mem] at hcard_le
        have hpos_e : 0 < (compEdges (insert α Γ) v).card := Finset.card_pos.2 ⟨α, hα_mem⟩; omega
      have hc_span := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
  · refine card_compSpan_le_of_sameComp_imp Γ α v (fun w hw ↦ ?_) ihv
    rcases sameComp_insert_eq Γ hα_edge hw with h₁ | ⟨h₁, _⟩ | ⟨h₁, _⟩
    · exact h₁
    · exact absurd (sameComp_mono (Finset.subset_insert α Γ) h₁) hvx
    · exact absurd (sameComp_trans (sameComp_mono (Finset.subset_insert α Γ) h₁)
        (sameComp_symm hα_sc)) hvx

/-- Every connected component of the variable graph of `Γ` has cardinality at most
`(# edges in component) + 1 ≤ Γ.card + 1`. -/
theorem card_compSpan_le_card_compEdges_add_one {τ : Type*} :
    ∀ (Γ : Finset (UnaryFormula τ)) (v : ℕ), (compSpan Γ v).card ≤ (compEdges Γ v).card + 1 := by
  classical
  intro Γ; induction Γ using Finset.induction_on with
  | empty =>
    intro v
    have hsub : compSpan (∅ : Finset (UnaryFormula τ)) v ⊆ {v} := by
      intro w hw; rw [mem_compSpan_iff] at hw
      rcases hw.1 with rfl | hmem
      · exact Finset.mem_singleton_self _
      · simp [varsOf] at hmem
    exact (Finset.card_le_card hsub).trans (by simp)
  | @insert α Γ hnotmem ih =>
    intro v; by_cases hedge : isEdgeAtom α = true
    · cases α with
      | eq x y => exact card_compSpan_insert_edge Γ (Or.inl rfl) hnotmem v (ih v) (ih x) (ih y)
      | neq x y => exact card_compSpan_insert_edge Γ (Or.inr rfl) hnotmem v (ih v) (ih x) (ih y)
      | _ => simp [isEdgeAtom] at hedge
    · exact card_compSpan_le_of_sameComp_imp Γ α v
        (fun _ hw ↦ (sameComp_insert_nonEdge Γ (Bool.eq_false_iff.2 hedge)).1 hw) (ih v)

theorem card_compSpan_le_card_add_one {τ : Type*}
    (Γ : Finset (UnaryFormula τ)) (v : ℕ) : (compSpan Γ v).card ≤ Γ.card + 1 :=
  (card_compSpan_le_card_compEdges_add_one Γ v).trans
    (Nat.add_le_add_right (Finset.card_le_card (compEdges_subset Γ v)) 1)

end AtomicPhaseAndComponents

section LowerBounds

/-- Quantifier-free matrix obtained by stripping the leading prenex quantifiers. -/
def stripQuantifiers {τ : Type*} : UnaryFormula τ → UnaryFormula τ
  | .ex _ φ | .all _ φ => stripQuantifiers φ
  | φ => φ

theorem isQF_stripQuantifiers {τ : Type*} :
    ∀ (φ : UnaryFormula τ), φ.IsPrenex → (stripQuantifiers φ).IsQF
  | .ex _ φ, hp | .all _ φ, hp => isQF_stripQuantifiers φ hp
  | .eq _ _, hp | .neq _ _, hp | .pred _ _, hp | .npred _ _, hp
  | .or _ _, hp | .and _ _, hp => hp

theorem size_eq_quantifierCount_add_stripQuantifiers {τ : Type*} :
    ∀ (φ : UnaryFormula τ), φ.IsPrenex → φ.size = φ.quantifierCount + (stripQuantifiers φ).size
  | .ex _ φ, hp | .all _ φ, hp => by
    have ih := size_eq_quantifierCount_add_stripQuantifiers φ hp
    simp [stripQuantifiers] at ih ⊢; omega
  | .eq _ _, _ | .neq _ _, _ | .pred _ _, _ | .npred _ _, _ => by simp [stripQuantifiers]
  | .or _ _, hp | .and _ _, hp => by
    simp [stripQuantifiers, (UnaryFormula.isQF_iff_quantifierCount_eq_zero _).1 hp.1,
      (UnaryFormula.isQF_iff_quantifierCount_eq_zero _).1 hp.2]

private lemma PartialIsoRel.realize_qf_iff {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    {M M' : UnaryModel τ n} {Γ : Finset (UnaryFormula τ)} {V : Finset ℕ} {s s' : Interp (Fin n)}
    (h : PartialIsoRel M M' (SameComp Γ) V s s') :
    ∀ {φ : UnaryFormula τ}, φ.IsQF → atomsOf φ ⊆ Γ → (Realize M s φ ↔ Realize M' s' φ)
  | .eq x y, _, hsub => h.realize_atom_iff trivial fun _ _ hEq ↦ by
    rcases hEq with hE | hE <;> cases hE
    exact Relation.EqvGen.rel _ _ ⟨_, hsub (Finset.mem_singleton_self _), Or.inl rfl⟩
  | .neq x y, _, hsub => h.realize_atom_iff trivial fun _ _ hEq ↦ by
    rcases hEq with hE | hE <;> cases hE
    exact Relation.EqvGen.rel _ _ ⟨_, hsub (Finset.mem_singleton_self _), Or.inr rfl⟩
  | .pred P x, _, _ => h.realize_atom_iff (α := .pred P x) trivial (by simp)
  | .npred P x, _, _ => h.realize_atom_iff (α := .npred P x) trivial (by simp)
  | .or _ _, hqf, hsub => by
    rw [realize_or, realize_or]
    simp only [atomsOf, Finset.union_subset_iff] at hsub
    exact or_congr (h.realize_qf_iff hqf.1 hsub.1) (h.realize_qf_iff hqf.2 hsub.2)
  | .and _ _, hqf, hsub => by
    rw [realize_and, realize_and]
    simp only [atomsOf, Finset.union_subset_iff] at hsub
    exact and_congr (h.realize_qf_iff hqf.1 hsub.1) (h.realize_qf_iff hqf.2 hsub.2)
  | .ex _ _, hqf, _ | .all _ _, hqf, _ => False.elim hqf

private lemma card_filter_sameComp_lt {τ : Type*} (Γ : Finset (UnaryFormula τ)) (V : Finset ℕ)
    (x m : ℕ) [DecidablePred (SameComp Γ x)] (hΓ : Γ.card + 1 < m) :
    ((V.erase x).filter (SameComp Γ x)).card + 1 < m := by
  classical
  have hsub : (V.erase x).filter (SameComp Γ x) ⊆ (compSpan Γ x).erase x := fun y hy ↦ by
    rcases Finset.mem_filter.1 hy with ⟨hyV, hsc⟩
    exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hyV).1, mem_compSpan_of_sameComp hsc⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (mem_compSpan_of_sameComp (sameComp_refl Γ x))] at hle
  have hspan := card_compSpan_le_card_add_one Γ x; omega

private lemma no_realize_prenex_of_partialIsoRel {τ : Type*} [Fintype τ] [DecidableEq τ] {n m : ℕ}
    {M M' : UnaryModel τ n} {π₁ π₂ : UnaryType τ}
    (hm₁ : typeCount M π₁ = m) (hm₂ : m ≤ typeCount M π₂)
    (hm₁' : typeCount M' π₁ = m - 1) (hm₂' : typeCount M' π₂ = typeCount M π₂ + 1)
    (hother : ∀ π, π ≠ π₁ → π ≠ π₂ → typeCount M' π = typeCount M π)
    {Γ : Finset (UnaryFormula τ)} (hΓ : Γ.card + 1 < m) :
    ∀ (ψ : UnaryFormula τ), ψ.IsPrenex → atomsOf (stripQuantifiers ψ) ⊆ Γ →
      ∀ {V : Finset ℕ} {s s' : Interp (Fin n)},
        PartialIsoRel M M' (SameComp Γ) V s s' → Realize M s ψ → ¬ Realize M' s' ψ → False
  | .ex x χ, hp, hsub, V, s, s', hIso, hs, hs' => by
    classical
    obtain ⟨a, ha⟩ := hs; let W := (V.erase x).filter (SameComp Γ x)
    have hm : ∀ {y}, y ∈ W → y ∈ V := fun hy ↦ (Finset.mem_erase.1 (Finset.mem_filter.1 hy).1).2
    obtain ⟨b, hty, heqx⟩ := exists_match_of_bound_left hm₁ hm₂ hm₁' hm₂' hother
      (card_filter_sameComp_lt Γ V x m hΓ) (fun y hy ↦ hIso.type_left y (hm hy))
      (fun y hy ↦ hIso.type_right y (hm hy)) (fun y hy z hz ↦ hIso.eq_iff y (hm hy) z (hm hz)
        (sameComp_trans (sameComp_symm (Finset.mem_filter.1 hy).2) (Finset.mem_filter.1 hz).2)) a
    exact no_realize_prenex_of_partialIsoRel hm₁ hm₂ hm₁' hm₂' hother hΓ χ hp hsub
      (hIso.update (fun h ↦ sameComp_symm h) x a b hty
        fun y hy hsc ↦ heqx y (Finset.mem_filter.2 ⟨hy, hsc⟩)) ha (fun hb ↦ hs' ⟨b, hb⟩)
  | .all x χ, hp, hsub, V, s, s', hIso, hs, hs' => by
    classical
    have hex : ∃ b : Fin n, ¬ Realize M' (s'.update x b) χ := by
      by_contra hall; push Not at hall; exact hs' hall
    obtain ⟨b, hb⟩ := hex; let W := (V.erase x).filter (SameComp Γ x)
    have hm : ∀ {y}, y ∈ W → y ∈ V := fun hy ↦ (Finset.mem_erase.1 (Finset.mem_filter.1 hy).1).2
    obtain ⟨a, hty, heqx⟩ := exists_match_of_bound_right hm₁ hm₂ hother
      (card_filter_sameComp_lt Γ V x m hΓ) (fun y hy ↦ hIso.type_left y (hm hy))
      (fun y hy ↦ hIso.type_right y (hm hy)) (fun y hy z hz ↦ hIso.eq_iff y (hm hy) z (hm hz)
        (sameComp_trans (sameComp_symm (Finset.mem_filter.1 hy).2) (Finset.mem_filter.1 hz).2)) b
    exact no_realize_prenex_of_partialIsoRel hm₁ hm₂ hm₁' hm₂' hother hΓ χ hp hsub
      (hIso.update (fun h ↦ sameComp_symm h) x a b hty
        fun y hy hsc ↦ heqx y (Finset.mem_filter.2 ⟨hy, hsc⟩)) (hs a) hb
  | .eq _ _, hp, hsub, _, _, _, hIso, hs, hs' | .neq _ _, hp, hsub, _, _, _, hIso, hs, hs'
  | .pred _ _, hp, hsub, _, _, _, hIso, hs, hs' | .npred _ _, hp, hsub, _, _, _, hIso, hs, hs'
  | .or _ _, hp, hsub, _, _, _, hIso, hs, hs'
  | .and _ _, hp, hsub, _, _, _, hIso, hs, hs' => hs' ((hIso.realize_qf_iff hp hsub).1 hs)

/-- Lower bound for a single one-point shift: any formula separating `M` from `M'` has size at
least `3 * m - 3`. -/
theorem descriptionComplexity_ge_of_one_point_shift {τ : Type*} [Fintype τ] [DecidableEq τ]
    {n m : ℕ} {M M' : UnaryModel τ n} {π₁ π₂ : UnaryType τ}
    (hm₁ : typeCount M π₁ = m) (hm₂ : m ≤ typeCount M π₂)
    (hm₁' : typeCount M' π₁ = m - 1) (hm₂' : typeCount M' π₂ = typeCount M π₂ + 1)
    (hother : ∀ π, π ≠ π₁ → π ≠ π₂ → typeCount M' π = typeCount M π)
    {φ : UnaryFormula τ}
    (hA : SatSet {(M, emptyInterp)} φ) (hB : RefuteSet {(M', emptyInterp)} φ) :
    (3 : ℤ) * m - 3 ≤ φ.size := by
  by_cases hm : m ≤ 1
  · omega
  · obtain ⟨a₀, _⟩ := (typeCount_pos_iff M π₁).1 (by omega)
    have _ : Nonempty (Fin n) := ⟨a₀⟩; by_contra hlt
    have hsz : φ.size ≤ 3 * m - 4 := by omega
    let ψ := φ.toPrenex; have hp : ψ.IsPrenex := φ.isPrenex_toPrenex
    have hψA : SatSet {(M, emptyInterp)} ψ := fun p hp' ↦
      (UnaryFormula.realize_toPrenex p.1 φ p.2).2 (hA p hp')
    have hψB : RefuteSet {(M', emptyInterp)} ψ := fun q hq' hsat ↦
      hB q hq' ((UnaryFormula.realize_toPrenex q.1 φ q.2).1 hsat)
    have hquant := quantifiers_ge_of_one_point_shift hm₁ hm₂ hm₁' hm₂' hother hψA hψB
    let ψ₀ := stripQuantifiers ψ; have hqf : ψ₀.IsQF := isQF_stripQuantifiers ψ hp
    have hsplit := size_eq_quantifierCount_add_stripQuantifiers ψ hp
    have hψ_sz : ψ.size = φ.size := φ.size_toPrenex
    have hψ₀_le : ψ₀.size ≤ 2 * m - 4 := by dsimp [ψ₀]; rw [hψ_sz] at hsplit; omega
    have hψ₀_sz : ψ₀.size = 2 * ψ₀.atomCount - 1 := hqf.size_eq_two_mul_atomCount_sub_one
    have hcard : (atomsOf ψ₀).card ≤ ψ₀.atomCount := card_atomsOf_le_atomCount ψ₀
    have hΓ : (atomsOf ψ₀).card + 1 < m := by omega
    exact no_realize_prenex_of_partialIsoRel hm₁ hm₂ hm₁' hm₂' hother hΓ ψ hp
      Finset.Subset.rfl (PartialIsoRel.empty M M' _) (hψA _ rfl) (hψB _ rfl)

/-- Second largest value of `f : α → ℕ` (with multiplicity; `0` if `Fintype.card α ≤ 1`). -/
def secondLargestCount {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℕ) : ℕ :=
  Finset.univ.sup fun a ↦ (Finset.univ.erase a).sup fun b ↦ min (f a) (f b)

lemma secondLargestCount_def {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℕ) :
    secondLargestCount f =
      Finset.univ.sup fun a ↦ (Finset.univ.erase a).sup fun b ↦ min (f a) (f b) := rfl

private lemma two_le_card_of_one_lt_secondLargestCount {α : Type*} [Fintype α] [DecidableEq α]
    {f : α → ℕ} (hm : ¬ secondLargestCount f ≤ 1) : 2 ≤ Fintype.card α := by
  by_contra hlt
  have hzero : secondLargestCount f = 0 := by
    simp only [secondLargestCount, Finset.sup_eq_zero]; intro a _
    have hem : Finset.univ.erase a = ∅ := Finset.card_eq_zero.1 (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]; omega)
    simp [hem]
  omega

theorem exists_pair_secondLargestCount {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (f : α → ℕ) :
    ∃ a₁ a₂ : α, a₁ ≠ a₂ ∧ f a₁ = secondLargestCount f ∧ f a₁ ≤ f a₂ ∧ ∀ a, f a ≤ f a₂ := by
  have hne : (Finset.univ : Finset α).Nonempty :=
    Finset.card_pos.1 (by simpa using Nat.lt_of_lt_of_le (by omega) hcard)
  obtain ⟨a₂, _, ha₂⟩ := Finset.exists_max_image (Finset.univ : Finset α) f hne
  have hne₂ : (Finset.univ.erase a₂ : Finset α).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ a₂), Finset.card_univ]; omega
  obtain ⟨a₁, ha₁mem, ha₁⟩ := Finset.exists_max_image (Finset.univ.erase a₂) f hne₂
  have hne12 : a₁ ≠ a₂ := (Finset.mem_erase.1 ha₁mem).1
  have hle12 : f a₁ ≤ f a₂ := ha₂ a₁ (Finset.mem_univ a₁)
  refine ⟨a₁, a₂, hne12, ?_, hle12, fun a ↦ ha₂ a (Finset.mem_univ a)⟩
  apply le_antisymm
  · have hmem : a₂ ∈ Finset.univ.erase a₁ := Finset.mem_erase.2 ⟨hne12.symm, Finset.mem_univ a₂⟩
    have hmin : min (f a₁) (f a₂) ≤ secondLargestCount f :=
      le_trans (Finset.le_sup (f := fun b ↦ min (f a₁) (f b)) hmem)
        (Finset.le_sup (f := fun a ↦ (Finset.univ.erase a).sup fun b ↦ min (f a) (f b))
          (Finset.mem_univ a₁))
    rwa [min_eq_left hle12] at hmin
  · refine Finset.sup_le fun a _ ↦ Finset.sup_le fun b hb ↦ ?_
    have hab : b ≠ a := (Finset.mem_erase.1 hb).1
    by_cases ha : a = a₂
    · exact le_trans (min_le_right _ _) (ha₁ b (Finset.mem_erase.2 ⟨ha ▸ hab, Finset.mem_univ b⟩))
    · exact le_trans (min_le_left _ _) (ha₁ a (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩))

/-- Main FO lower bound (`thm:lower-bound`): `C(M) ≥ 3 * m_{ℓ-1} - 3` where `m_{ℓ-1}` is the
second largest unary-type count of `M`. -/
theorem three_mul_secondLargestTypeCount_sub_three_le_descriptionComplexity
    {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (M : UnaryModel τ n) :
    (3 : ℤ) * secondLargestCount (typeCount M) - 3 ≤ descriptionComplexity M := by
  by_cases hm : secondLargestCount (typeCount M) ≤ 1
  · omega
  · obtain ⟨π₁, π₂, hπ, hm₁, hm₂, _⟩ :=
      exists_pair_secondLargestCount (two_le_card_of_one_lt_secondLargestCount hm) (typeCount M)
    obtain ⟨M', hm₁', hm₂', hother⟩ := exists_shifted_model M hπ (by omega)
    have hnot : ¬ Isomorphic M' M := fun h ↦ by have := h.typeCount_eq π₁; omega
    obtain ⟨φ, hdef, hsz⟩ := exists_formula_descriptionComplexity M
    have hA : SatSet {(M, emptyInterp)} φ := fun p hp ↦ by
      rcases hp with rfl; exact (satSentence_def M φ).1 ((hdef.2 M).2 (Isomorphic.refl M))
    have hB : RefuteSet {(M', emptyInterp)} φ := fun q hq hsat ↦ by
      rcases hq with rfl; exact hnot ((hdef.2 M').1 ((satSentence_def M' φ).2 hsat))
    rw [← hsz]
    exact descriptionComplexity_ge_of_one_point_shift hm₁ (hm₁ ▸ hm₂) (hm₁ ▸ hm₁')
      hm₂' hother hA hB

/-- Bounded-rank class lower bound (`cor:d-lower-bound`, full `FO`): `C(M_{≡_d}) ≥ 3 * m_{t-1} - 3`
where `m_{t-1}` is the second largest coordinate of `equivDTuple d M`. -/
theorem three_mul_secondLargestTruncated_sub_three_le_classDescriptionComplexity
    {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ} (M : UnaryModel τ n) :
    (3 : ℤ) * secondLargestCount (equivDTuple d M) - 3 ≤ classDescriptionComplexity d M := by
  by_cases hm : secondLargestCount (equivDTuple d M) ≤ 1
  · omega
  · have hd : 1 ≤ d := by
      by_contra hlt
      have hzero : equivDTuple d M = 0 := by ext π; simp [equivDTuple_def, show d = 0 by omega]
      simp [secondLargestCount, hzero] at hm
    obtain ⟨π₁, π₂, hπ, hm₁, hm₂, hmax⟩ :=
      exists_pair_secondLargestCount (two_le_card_of_one_lt_secondLargestCount hm) (equivDTuple d M)
    have hval := (isValidEquivDTuple_iff (equivDTuple d M)).1 ⟨M, fun _ ↦ rfl⟩
    let rem := n - ∑ π : UnaryType τ, equivDTuple d M π
    let c : UnaryType τ → ℕ := fun π ↦
      if π = π₂ then equivDTuple d M π₂ + rem else equivDTuple d M π
    have hsum_c : ∑ π : UnaryType τ, c π = n := by
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (UnaryType τ))
        (fun π ↦ equivDTuple d M π) (Finset.mem_univ π₂)
      have hc2 : ∑ π ∈ Finset.univ.erase π₂, c π =
          ∑ π ∈ Finset.univ.erase π₂, equivDTuple d M π :=
        Finset.sum_congr rfl fun π hπ ↦ ite_eq_right (fun h ↦ absurd h (Finset.mem_erase.1 hπ).1)
      have hle_n := hval.2.1
      rw [← Finset.add_sum_erase _ c (Finset.mem_univ π₂), hc2]
      simp only [c, ↓reduceIte, rem]; omega
    obtain ⟨M₀, hM₀⟩ := exists_unaryModel_of_counts c hsum_c
    have heqv₀ : equivD d M₀ M := (equivD_iff_equivDTuple_eq d M₀ M).2 <| funext fun π ↦ by
      rw [equivDTuple_def, hM₀ π]
      by_cases hpi : π = π₂
      · subst hpi; simp only [c, ↓reduceIte]
        by_cases hrem : rem = 0
        · simp [hrem, min_eq_left (hval.1 π)]
        · obtain ⟨π₀, hπ₀⟩ := hval.2.2 (by omega)
          have hπ₂d : equivDTuple d M π = d := le_antisymm (hval.1 π) (calc
            d = equivDTuple d M π₀ := hπ₀.symm
            _ ≤ equivDTuple d M π := hmax π₀)
          simp [hπ₂d]
      · simp [c, hpi, min_eq_left (hval.1 π)]
    have hM₀π₁ : typeCount M₀ π₁ = secondLargestCount (equivDTuple d M) := by
      rw [hM₀ π₁]; simp [c, hπ, hm₁]
    have hM₀π₂ : secondLargestCount (equivDTuple d M) ≤ typeCount M₀ π₂ := by
      rw [hM₀ π₂]; simp only [c, ↓reduceIte]; omega
    obtain ⟨M', hm₁', hm₂', hother⟩ := exists_shifted_model M₀ hπ (by omega)
    rw [hM₀π₁] at hm₁'
    have hnot_eq : ¬ equivD d M' M := fun h ↦ by
      have heq1 := (equivD_iff_symm d M' M).1 h π₁
      have h1d : secondLargestCount (equivDTuple d M) ≤ d := by
        rw [← hm₁, equivDTuple_def]; exact min_le_right _ _
      have hlt : typeCount M' π₁ < d := by omega
      have : min (typeCount M' π₁) d = min (typeCount M π₁) d := heq1
      rw [min_eq_left hlt.le, ← equivDTuple_def, hm₁] at this
      omega
    obtain ⟨φ, hdef, hsz⟩ := exists_formula_classDescriptionComplexity d M
    have hA : SatSet {(M₀, emptyInterp)} φ := fun p hp ↦ by
      rcases hp with rfl; exact (satSentence_def M₀ φ).1 ((hdef.2 M₀).2 heqv₀)
    have hB : RefuteSet {(M', emptyInterp)} φ := fun q hq hsat ↦ by
      rcases hq with rfl; exact hnot_eq ((hdef.2 M').1 ((satSentence_def M' φ).2 hsat))
    rw [← hsz]
    exact descriptionComplexity_ge_of_one_point_shift hM₀π₁ hM₀π₂ hm₁' hm₂' hother hA hB

/-- Bounded-rank `FO_d` lower bound (`cor:d-lower-bound`, `FO_d`): `C_d(M) ≥ 3 * m_{t-1} - 3`. -/
theorem three_mul_secondLargestTruncated_sub_three_le_dDescriptionComplexity
    {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ} (hd : 1 ≤ d) (M : UnaryModel τ n) :
    (3 : ℤ) * secondLargestCount (equivDTuple d M) - 3 ≤ dDescriptionComplexity d M :=
  le_trans (three_mul_secondLargestTruncated_sub_three_le_classDescriptionComplexity M)
    (Int.ofNat_le.2 (classDescriptionComplexity_le_dDescriptionComplexity hd M))

end LowerBounds

end Papers.arxiv_2406_02108
