module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Engström, "Generalized quantifiers
   using team semantics", arXiv:2404.17295, https://arxiv.org/abs/2404.17295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17295.Teams
public import Papers.arxiv_2404_17295.FOFormula
public import Papers.arxiv_2404_17295.DependenceLogic
public import Papers.arxiv_2404_17295.MtLogic
public import Papers.arxiv_2404_17295.GeneralizedQuantifiers

/-!
# Branching Quantifiers in Maximal Team Logic

Formalization of Section 4 (*Branching quantifiers*) of Engström's *"Generalized quantifiers
using team semantics"* (`quantifiers_by_teams_arxiv.tex`, lines 968–1031):

1. Continuous (convex) generalized quantifiers `GeneralizedQuantifier.IsContinuous`, Barwise's
   monotone branching quantifier `GQ.branchingMonotone`, Westerståhl's branching quantifier
   `GQ.branching`, and their equivalence `GQ.branching_iff_branchingMonotone_of_monotone` for
   monotone increasing quantifiers with nonempty `Q₁_M, Q₂_M`.
2. Maximal team logic extended with generalized quantifiers and conditional independence atoms
   `MtIndepQFormula` and `MtIndepQModels` (`mt(Q₁, Q₂, ⊥)`).
3. The branching independence team characterization `mtIndepQModels_branching_indep`
   (`Y = {ε}[A/x][B/y][C/z][D/w]` for `Q₁ x Q₂ y Q₁ z Q₂ w (x ⊥ y ∧ xy ⊥ z ∧ xyz ⊥ w)`
   when `¬ Q₁.mem M ∅` and `¬ Q₂.mem M ∅`).
4. Repaired Proposition `\label{branchingformula}` (`mtIndepQModels_branching_iff`), expressing
   `Br(Q₁, Q₂) x y φ(x, y)` in `mt(Q₁, Q₂, ⊥)` via outer external conjunctions,
   `φ(x, y) ⩟ ⊤_{xyzw}`, and `∃ x ∃ y (φ(z, w) ⩣ ⊤_{zw})` when `¬ Q₁.mem M ∅` and
   `¬ Q₂.mem M ∅` (which holds even without continuity in the Westerståhl formulation).

## Source correspondence

- `quantifiers_by_teams_arxiv.tex` Section 4 (lines 968–1031): Barwise's monotone branching
  (lines 980–985), Definition of continuous quantifiers and `Br(Q₁, Q₂)` (lines 995–1004),
  and Proposition `\label{branchingformula}` (lines 1008–1031).
-/

namespace Papers.arxiv_2404_17295

open FirstOrder FirstOrder.Language

universe u w uq u' v

/-! ## Section 1: Continuous Quantifiers and Branching Quantifiers -/

section BranchingDefinitions

public section

/-- Continuous (convex) generalized quantifier (`quantifiers_by_teams_arxiv.tex`, lines 997–998):
if `R₁ ⊆ R₂ ⊆ R₃` and `R₁, R₃ ∈ Q_M`, then `R₂ ∈ Q_M`. -/
@[expose] def GeneralizedQuantifier.IsContinuous {n : ℕ} (Q : GeneralizedQuantifier.{v} n) : Prop :=
  ∀ (M : Type v) {R₁ R₂ R₃ : Set (Fin n → M)},
    R₁ ⊆ R₂ → R₂ ⊆ R₃ → Q.mem M R₁ → Q.mem M R₃ → Q.mem M R₂

/-- Tuple Cartesian product `{ g : Fin 2 → M | (fun _ ↦ g 0) ∈ A ∧ (fun _ ↦ g 1) ∈ B }`. -/
def tupleProd2 {M : Type v} (A B : Set (Fin 1 → M)) : Set (Fin 2 → M) :=
  { g : Fin 2 → M | (fun _ : Fin 1 ↦ g 0) ∈ A ∧ (fun _ : Fin 1 ↦ g 1) ∈ B }

lemma mem_tupleProd2_iff {M : Type v} {A B : Set (Fin 1 → M)} {g : Fin 2 → M} :
    g ∈ tupleProd2 A B ↔ (fun _ : Fin 1 ↦ g 0) ∈ A ∧ (fun _ : Fin 1 ↦ g 1) ∈ B := Iff.rfl

private lemma image_tupleProd2 {M N : Type v} (e : M ≃ N) (A B : Set (Fin 1 → M)) :
    (fun g : Fin 2 → M ↦ e ∘ g) '' tupleProd2 A B =
      tupleProd2 ((fun g : Fin 1 → M ↦ e ∘ g) '' A) ((fun g : Fin 1 → M ↦ e ∘ g) '' B) := by
  ext h; simp only [Set.mem_image, mem_tupleProd2_iff]; constructor
  · rintro ⟨g, ⟨hg0, hg1⟩, rfl⟩
    exact ⟨⟨fun _ ↦ g 0, hg0, rfl⟩, ⟨fun _ ↦ g 1, hg1, rfl⟩⟩
  · rintro ⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩
    refine ⟨![a 0, b 0], ⟨?_, ?_⟩, funext fun i ↦ ?_⟩
    · convert ha using 1; ext j; rw [Fin.eq_zero j]; rfl
    · convert hb using 1; ext j; rw [Fin.eq_zero j]; rfl
    · cases i using Fin.cases with
      | zero => simpa using congrFun hae 0
      | succ j => rw [Fin.eq_zero j]; simpa using congrFun hbe 0

namespace GQ

/-- Barwise's monotone branching quantifier `Br(Q₁, Q₂)` of type `⟨2⟩` (lines 983–985):
`R ∈ BrMon(Q₁, Q₂)_M` iff `∃ A ∈ Q₁_M, ∃ B ∈ Q₂_M, A × B ⊆ R`. -/
def branchingMonotone (Q₁ Q₂ : GeneralizedQuantifier.{v} 1) : GeneralizedQuantifier.{v} 2 where
  mem M R := ∃ A : Set (Fin 1 → M), Q₁.mem M A ∧
    ∃ B : Set (Fin 1 → M), Q₂.mem M B ∧ tupleProd2 A B ⊆ R
  iso_inv {M N} e R := by
    rintro ⟨A, hA, B, hB, hsub⟩
    refine ⟨(fun g ↦ e ∘ g) '' A, Q₁.iso_inv e hA, (fun g ↦ e ∘ g) '' B, Q₂.iso_inv e hB, ?_⟩
    rw [← image_tupleProd2]; exact Set.image_mono hsub

/-- Westerståhl's branching quantifier `Br(Q₁, Q₂)` of type `⟨2⟩` (lines 999–1003):
`R ∈ Br(Q₁, Q₂)_M` iff `∃ S₁ S₁' ∈ Q₁_M, ∃ S₂ S₂' ∈ Q₂_M, S₁ × S₂ ⊆ R ⊆ S₁' × S₂'`. -/
def branching (Q₁ Q₂ : GeneralizedQuantifier.{v} 1) : GeneralizedQuantifier.{v} 2 where
  mem M R :=
    ∃ S₁ S₁' : Set (Fin 1 → M), ∃ S₂ S₂' : Set (Fin 1 → M),
      Q₁.mem M S₁ ∧ Q₁.mem M S₁' ∧ Q₂.mem M S₂ ∧ Q₂.mem M S₂' ∧
      tupleProd2 S₁ S₂ ⊆ R ∧ R ⊆ tupleProd2 S₁' S₂'
  iso_inv {M N} e R := by
    rintro ⟨S₁, S₁', S₂, S₂', h₁, h₁', h₂, h₂', hsub₁, hsub₂⟩
    refine ⟨(fun g ↦ e ∘ g) '' S₁, (fun g ↦ e ∘ g) '' S₁',
      (fun g ↦ e ∘ g) '' S₂, (fun g ↦ e ∘ g) '' S₂',
      Q₁.iso_inv e h₁, Q₁.iso_inv e h₁', Q₂.iso_inv e h₂, Q₂.iso_inv e h₂', ?_, ?_⟩
    · rw [← image_tupleProd2]; exact Set.image_mono hsub₁
    · rw [← image_tupleProd2]; exact Set.image_mono hsub₂

@[simp] lemma mem_branchingMonotone_iff (Q₁ Q₂ : GeneralizedQuantifier.{v} 1) (M : Type v)
    (R : Set (Fin 2 → M)) :
    (branchingMonotone Q₁ Q₂).mem M R ↔
      ∃ A : Set (Fin 1 → M), Q₁.mem M A ∧
        ∃ B : Set (Fin 1 → M), Q₂.mem M B ∧ tupleProd2 A B ⊆ R := Iff.rfl

@[simp] lemma mem_branching_iff (Q₁ Q₂ : GeneralizedQuantifier.{v} 1) (M : Type v)
    (R : Set (Fin 2 → M)) :
    (branching Q₁ Q₂).mem M R ↔
      ∃ S₁ S₁' : Set (Fin 1 → M), ∃ S₂ S₂' : Set (Fin 1 → M),
        Q₁.mem M S₁ ∧ Q₁.mem M S₁' ∧ Q₂.mem M S₂ ∧ Q₂.mem M S₂' ∧
        tupleProd2 S₁ S₂ ⊆ R ∧ R ⊆ tupleProd2 S₁' S₂' := Iff.rfl

/-- Equivalence of Barwise's and Westerståhl's branching quantifiers whenever
`Set.univ ∈ Q₁_M ∩ Q₂_M`. -/
theorem branching_iff_branchingMonotone_of_univ {Q₁ Q₂ : GeneralizedQuantifier.{v} 1}
    {M : Type v} (hu₁ : Q₁.mem M Set.univ) (hu₂ : Q₂.mem M Set.univ) (R : Set (Fin 2 → M)) :
    (branching Q₁ Q₂).mem M R ↔ (branchingMonotone Q₁ Q₂).mem M R := by
  constructor
  · rintro ⟨S₁, _, S₂, _, hS₁, _, hS₂, _, hsub, _⟩; exact ⟨S₁, hS₁, S₂, hS₂, hsub⟩
  · rintro ⟨A, hA, B, hB, hsub⟩
    exact ⟨A, Set.univ, B, Set.univ, hA, hu₁, hB, hu₂, hsub, fun _ _ ↦ ⟨trivial, trivial⟩⟩

/-- Equivalence of Barwise's and Westerståhl's branching quantifiers when `Q₁, Q₂` are monotone
increasing and `Q₁_M, Q₂_M` are nonempty (`∃ A₀, Q₁.mem M A₀` and `∃ B₀, Q₂.mem M B₀`). -/
theorem branching_iff_branchingMonotone_of_monotone {Q₁ Q₂ : GeneralizedQuantifier.{v} 1}
    {M : Type v} (h₁ : Q₁.IsMonotoneIncreasing) (h₂ : Q₂.IsMonotoneIncreasing)
    (hne₁ : ∃ A₀, Q₁.mem M A₀) (hne₂ : ∃ B₀, Q₂.mem M B₀) (R : Set (Fin 2 → M)) :
    (branching Q₁ Q₂).mem M R ↔ (branchingMonotone Q₁ Q₂).mem M R :=
  let ⟨_, hA₀⟩ := hne₁
  let ⟨_, hB₀⟩ := hne₂
  branching_iff_branchingMonotone_of_univ
    (h₁ M (Set.subset_univ _) hA₀) (h₂ M (Set.subset_univ _) hB₀) R

/-- Every monotone increasing generalized quantifier is continuous. -/
lemma isContinuous_of_isMonotoneIncreasing {n : ℕ} {Q : GeneralizedQuantifier.{v} n}
    (hm : Q.IsMonotoneIncreasing) : Q.IsContinuous :=
  fun M _ _ _ h₁₂ _ hR₁ _ ↦ hm M h₁₂ hR₁

end GQ

end

end BranchingDefinitions

/-! ## Section 2: `mt(Q, ⊥)` Logic and Branching Quantifier Translation -/

section MtIndepQ

public section

variable {L : Language.{u, w}} {ι : Type uq} {arity : ι → ℕ} {V : Type u'} {M : Type v}

/-- Maximal team logic extended with generalized quantifiers `Q_i` and conditional independence
atoms `y ⊥_x z` (`mt(Q, ⊥)`). -/
inductive MtIndepQFormula (L : Language.{u, w}) {ι : Type uq} (arity : ι → ℕ)
    (V : Type u') : Type max u w uq u' where
  /-- First-order literal. -/ | lit (ℓ : Literal L V) : MtIndepQFormula L arity V
  /-- Conditional independence atom `y ⊥_x z`. -/ | indep (x y z : List V) :
      MtIndepQFormula L arity V
  /-- Internal conjunction `⩟`. -/ | and (φ ψ : MtIndepQFormula L arity V) :
      MtIndepQFormula L arity V
  /-- Internal disjunction `⩣`. -/ | or (φ ψ : MtIndepQFormula L arity V) :
      MtIndepQFormula L arity V
  /-- External conjunction `∧`. -/ | extAnd (φ ψ : MtIndepQFormula L arity V) :
      MtIndepQFormula L arity V
  /-- External disjunction `∨`. -/ | extOr (φ ψ : MtIndepQFormula L arity V) :
      MtIndepQFormula L arity V
  /-- Existential `∃ x φ`. -/ | ex (x : V) (φ : MtIndepQFormula L arity V) :
      MtIndepQFormula L arity V
  /-- Universal `∀ x φ`. -/ | all (x : V) (φ : MtIndepQFormula L arity V) :
      MtIndepQFormula L arity V
  /-- Generalized quantifier `Q_i x̄ φ`. -/ | gq (i : ι) (xs : Fin (arity i) → V)
      (φ : MtIndepQFormula L arity V) : MtIndepQFormula L arity V

/-- Embedding of `MtQFormula` into `MtIndepQFormula`. -/
@[expose] def MtIndepQFormula.ofMtQFormula : MtQFormula L arity V → MtIndepQFormula L arity V
  | .lit ℓ => .lit ℓ
  | .and φ ψ => .and (ofMtQFormula φ) (ofMtQFormula ψ)
  | .or φ ψ => .or (ofMtQFormula φ) (ofMtQFormula ψ)
  | .extAnd φ ψ => .extAnd (ofMtQFormula φ) (ofMtQFormula ψ)
  | .extOr φ ψ => .extOr (ofMtQFormula φ) (ofMtQFormula ψ)
  | .ex x φ => .ex x (ofMtQFormula φ)
  | .all x φ => .all x (ofMtQFormula φ)
  | .gq i xs φ => .gq i xs (ofMtQFormula φ)

/-- Embedding of `MtFormula` into `MtIndepQFormula`. -/
@[expose] def MtIndepQFormula.ofMtFormula (φ : MtFormula L V) : MtIndepQFormula L arity V :=
  .ofMtQFormula (.ofMtFormula φ)

/-- Embedding of `FOFormula` into `MtIndepQFormula`. -/
@[expose] def MtIndepQFormula.ofFOFormula (φ : FOFormula L V) : MtIndepQFormula L arity V :=
  .ofMtFormula (.ofFOFormula φ)

/-- Satisfaction relation `M, X ⊨_mt φ` for `mt(Q, ⊥)`. -/
@[expose] def MtIndepQModels [L.Structure M] [Nonempty M] [DecidableEq V]
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)) (X : DomTeam V M) :
    MtIndepQFormula L arity V → Prop
  | .lit ℓ => ∀ s, HasDom s X.dom → (s ∈ X ↔ ℓ.Realize (toTotal s))
  | .indep x y z => ModelsCondIndep X x y z
  | .and φ ψ => ∃ Y Z : DomTeam V M, X.IsInter Y Z ∧
      MtIndepQModels Q Y φ ∧ MtIndepQModels Q Z ψ
  | .or φ ψ => ∃ Y Z : DomTeam V M, X.IsUnion Y Z ∧
      MtIndepQModels Q Y φ ∧ MtIndepQModels Q Z ψ
  | .extAnd φ ψ => MtIndepQModels Q X φ ∧ MtIndepQModels Q X ψ
  | .extOr φ ψ => MtIndepQModels Q X φ ∨ MtIndepQModels Q X ψ
  | .ex x φ => ∃ Y : DomTeam V M, x ∈ Y.dom ∧ Y.teamEx x = X.teamEx x ∧ MtIndepQModels Q Y φ
  | .all x φ => ∃ Y : DomTeam V M, x ∈ Y.dom ∧ Y.teamAll x = X.teamEx x ∧ MtIndepQModels Q Y φ
  | .gq i xs φ => ∃ Y : DomTeam V M,
      (∀ j, xs j ∈ Y.dom) ∧ Y.teamGQ (Q i) xs = X.teamExList (tupleList xs) ∧
      MtIndepQModels Q Y φ

/-- Agreement of `MtIndepQModels` and `MtQModels` on `MtQFormula`. -/
lemma mtIndepQModels_ofMtQFormula_iff [L.Structure M] [Nonempty M] [DecidableEq V]
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)) (X : DomTeam V M)
    (φ : MtQFormula L arity V) :
    MtIndepQModels Q X (.ofMtQFormula φ) ↔ MtQModels Q X φ := by
  induction φ generalizing X with
  | lit _ => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr Iff.rfl (and_congr (ih₁ _) (ih₂ _))
  | extAnd _ _ ih₁ ih₂ => exact and_congr (ih₁ _) (ih₂ _)
  | extOr _ _ ih₁ ih₂ => exact or_congr (ih₁ _) (ih₂ _)
  | ex _ _ ih | all _ _ ih =>
    exact exists_congr fun _ ↦ and_congr Iff.rfl (and_congr Iff.rfl (ih _))
  | gq _ _ _ ih =>
    exact exists_congr fun _ ↦ and_congr Iff.rfl (and_congr Iff.rfl (ih _))

/-- Agreement of `MtIndepQModels` and `MtModels` on `MtFormula`. -/
lemma mtIndepQModels_ofMtFormula_iff [L.Structure M] [Nonempty M] [DecidableEq V]
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)) (X : DomTeam V M) (φ : MtFormula L V) :
    MtIndepQModels Q X (.ofMtFormula φ) ↔ MtModels X φ :=
  (mtIndepQModels_ofMtQFormula_iff Q X (.ofMtFormula φ)).trans (mtQModels_ofMtFormula_iff Q X φ)

/-- Arity signature extending `arity` with `Q₁`, `Q₂`, and `Br(Q₁, Q₂)`. -/
@[expose] def branchingArity (arity : ι → ℕ) : ι ⊕ Fin 3 → ℕ
  | .inl i => arity i | .inr 0 => 1 | .inr 1 => 1 | .inr 2 => 2

/-- Quantifier family interpreting `inr 0 ↦ Q₁`, `inr 1 ↦ Q₂`, and `inr 2 ↦ Br(Q₁, Q₂)`. -/
@[expose] def branchingFamily (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    (Q₁ Q₂ : GeneralizedQuantifier.{v} 1) :
    ∀ i : ι ⊕ Fin 3, GeneralizedQuantifier.{v} (branchingArity arity i)
  | .inl i => Q i | .inr 0 => Q₁ | .inr 1 => Q₂ | .inr 2 => GQ.branching Q₁ Q₂

/-- Box product team `{ε}[A/x][B/y][C/z][D/w]` on four distinct variables `x, y, z, w`. -/
@[expose] def boxTeam4 [DecidableEq V] {M : Type v} (x y z w : V)
    (A B C D : Set (Fin 1 → M)) : DomTeam V M where
  dom := {x, y, z, w}
  carrier := { s | HasDom s {x, y, z, w} ∧
    (∀ a, s x = some a → (fun _ : Fin 1 ↦ a) ∈ A) ∧
    (∀ b, s y = some b → (fun _ : Fin 1 ↦ b) ∈ B) ∧
    (∀ c, s z = some c → (fun _ : Fin 1 ↦ c) ∈ C) ∧
    (∀ d, s w = some d → (fun _ : Fin 1 ↦ d) ∈ D) }
  mem_dom _ h := h.1

@[simp] lemma boxTeam4_dom [DecidableEq V] {x y z w : V} {A B C D : Set (Fin 1 → M)} :
    (boxTeam4 x y z w A B C D).dom = {x, y, z, w} := rfl

lemma mem_boxTeam4_iff [DecidableEq V] {x y z w : V} {A B C D : Set (Fin 1 → M)}
    {s : V → Option M} :
    s ∈ boxTeam4 x y z w A B C D ↔
      HasDom s {x, y, z, w} ∧
      (∀ a, s x = some a → (fun _ : Fin 1 ↦ a) ∈ A) ∧
      (∀ b, s y = some b → (fun _ : Fin 1 ↦ b) ∈ B) ∧
      (∀ c, s z = some c → (fun _ : Fin 1 ↦ c) ∈ C) ∧
      (∀ d, s w = some d → (fun _ : Fin 1 ↦ d) ∈ D) := Iff.rfl

private def mk1 [DecidableEq V] (x : V) (a : M) : V → Option M :=
  fun v ↦ if v = x then some a else none

private def mk2 [DecidableEq V] (x y : V) (a b : M) : V → Option M :=
  Function.update (mk1 x a) y (some b)

private def mk3 [DecidableEq V] (x y z : V) (a b c : M) : V → Option M :=
  Function.update (mk2 x y a b) z (some c)

private def mk4 [DecidableEq V] (x y z w : V) (a b c d : M) : V → Option M :=
  Function.update (mk3 x y z a b c) w (some d)

private lemma hasDom_mk1 [DecidableEq V] (x : V) (a : M) : HasDom (mk1 x a) {x} := fun v ↦ by
  by_cases hv : v = x <;> simp [mk1, hv]

private lemma hasDom_mk2 [DecidableEq V] (x y : V) (a b : M) : HasDom (mk2 x y a b) {x, y} :=
  fun v ↦ by
    by_cases hvy : v = y; · subst hvy; simp [mk2]
    · simp [mk2, hasDom_mk1 x a v, hvy]

private lemma hasDom_mk3 [DecidableEq V] (x y z : V) (a b c : M) :
    HasDom (mk3 x y z a b c) {x, y, z} := fun v ↦ by
  by_cases hvz : v = z; · subst hvz; simp [mk3]
  · simp [mk3, hasDom_mk2 x y a b v, hvz]

private lemma hasDom_mk4 [DecidableEq V] (x y z w : V) (a b c d : M) :
    HasDom (mk4 x y z w a b c d) {x, y, z, w} := fun v ↦ by
  by_cases hvw : v = w; · subst hvw; simp [mk4]
  · simp [mk4, hasDom_mk3 x y z a b c v, hvw]

private lemma mk1_eval [DecidableEq V] (x : V) (a : M) : mk1 x a x = some a := by simp [mk1]

private lemma mk2_eval [DecidableEq V] {x y : V} (hxy : x ≠ y) (a b : M) :
    mk2 x y a b x = some a ∧ mk2 x y a b y = some b := by
  simp [mk2, mk1, Function.update_of_ne hxy]

private lemma mk3_eval [DecidableEq V] {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (a b c : M) :
    mk3 x y z a b c x = some a ∧ mk3 x y z a b c y = some b ∧ mk3 x y z a b c z = some c := by
  simp [mk3, mk2, mk1, Function.update_of_ne hxy, Function.update_of_ne hxz,
    Function.update_of_ne hyz]

private lemma mk4_eval [DecidableEq V] {x y z w : V} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) (a b c d : M) :
    mk4 x y z w a b c d x = some a ∧ mk4 x y z w a b c d y = some b ∧
    mk4 x y z w a b c d z = some c ∧ mk4 x y z w a b c d w = some d := by
  simp [mk4, mk3, mk2, mk1, Function.update_of_ne hxy, Function.update_of_ne hxz,
    Function.update_of_ne hxw, Function.update_of_ne hyz, Function.update_of_ne hyw,
    Function.update_of_ne hzw]

private lemma update_none_x [DecidableEq V] (x : V) (a : M) :
    Function.update (fun _ : V ↦ (none : Option M)) x (some a) = mk1 x a := by
  funext v; by_cases hv : v = x <;> simp [mk1, hv]

private lemma mk4_mem_boxTeam4_iff [DecidableEq V] {x y z w : V} (hxy : x ≠ y) (hxz : x ≠ z)
    (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    {A B C D : Set (Fin 1 → M)} {a b c d : M} :
    mk4 x y z w a b c d ∈ boxTeam4 x y z w A B C D ↔
      (fun _ : Fin 1 ↦ a) ∈ A ∧ (fun _ : Fin 1 ↦ b) ∈ B ∧
      (fun _ : Fin 1 ↦ c) ∈ C ∧ (fun _ : Fin 1 ↦ d) ∈ D := by
  obtain ⟨hx, hy, hz, hw⟩ := mk4_eval hxy hxz hxw hyz hyw hzw a b c d
  rw [mem_boxTeam4_iff]
  refine ⟨fun h ↦ ⟨h.2.1 a hx, h.2.2.1 b hy, h.2.2.2.1 c hz, h.2.2.2.2 d hw⟩, fun h ↦
    ⟨hasDom_mk4 x y z w a b c d, fun _ e ↦ ?_, fun _ e ↦ ?_, fun _ e ↦ ?_, fun _ e ↦ ?_⟩⟩
  · rw [hx] at e; cases Option.some.inj e; exact h.1
  · rw [hy] at e; cases Option.some.inj e; exact h.2.1
  · rw [hz] at e; cases Option.some.inj e; exact h.2.2.1
  · rw [hw] at e; cases Option.some.inj e; exact h.2.2.2

private lemma eq_mk4_of_hasDom [DecidableEq V] {x y z w : V}
    {s : V → Option M} (hs : HasDom s {x, y, z, w}) :
    ∃ a b c d : M, s = mk4 x y z w a b c d := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((hs x).mpr (by simp))
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((hs y).mpr (by simp))
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((hs z).mpr (by simp))
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp ((hs w).mpr (by simp))
  refine ⟨a, b, c, d, funext fun v ↦ ?_⟩
  by_cases hvw : v = w; · subst hvw; simpa [mk4] using hd
  by_cases hvz : v = z; · subst hvz; simp [mk4, mk3, Function.update_of_ne hvw, hc]
  by_cases hvy : v = y
  · subst hvy; simp [mk4, mk3, mk2, Function.update_of_ne hvw, Function.update_of_ne hvz, hb]
  by_cases hvx : v = x
  · subst hvx; simp [mk4, mk3, mk2, mk1, Function.update_of_ne hvw, Function.update_of_ne hvz,
      Function.update_of_ne hvy, ha]
  · simp only [mk4, mk3, mk2, mk1, Function.update_of_ne hvw, Function.update_of_ne hvz,
      Function.update_of_ne hvy]
    rw [ite_eq_right_iff.mpr fun hvx' ↦ False.elim (hvx hvx')]
    exact Option.not_isSome_iff_eq_none.mp (mt (hs v).mp (by simp [hvx, hvy, hvz, hvw]))

private lemma mk4_eq_of_eq_on [DecidableEq V] {x y z w : V}
    {s : V → Option M} (hs : HasDom s {x, y, z, w}) {a b c d : M}
    (hx : s x = some a) (hy : s y = some b) (hz : s z = some c) (hw : s w = some d) :
    s = mk4 x y z w a b c d := by
  obtain ⟨a', b', c', d', rfl⟩ := eq_mk4_of_hasDom hs
  funext v
  by_cases hvw : v = w; · subst hvw; rw [hw, mk4, Function.update_self]
  by_cases hvz : v = z
  · subst hvz; rw [hz, mk4, Function.update_of_ne hvw, mk3, Function.update_self]
  by_cases hvy : v = y
  · subst hvy; rw [hy, mk4, Function.update_of_ne hvw, mk3, Function.update_of_ne hvz, mk2,
      Function.update_self]
  by_cases hvx : v = x
  · subst hvx; rw [hx, mk4, Function.update_of_ne hvw, mk3, Function.update_of_ne hvz, mk2,
      Function.update_of_ne hvy, mk1, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · simp only [mk4, mk3, mk2, mk1, Function.update_of_ne hvw, Function.update_of_ne hvz,
      Function.update_of_ne hvy]
    simp [hvx]

private lemma dom_mem_of_teamGQ_eq [DecidableEq V] {Y X : DomTeam V M}
    {Q : GeneralizedQuantifier.{v} 1} {v : V} (hvY : v ∈ Y.dom)
    (hYeq : Y.teamGQ Q ![v] = X.teamExList [v]) : Y.dom = insert v X.dom := by
  have h1 := congrArg DomTeam.dom hYeq
  rw [DomTeam.teamGQ_dom, tupleFinset_one, DomTeam.teamExList_cons, DomTeam.teamExList_nil,
    DomTeam.teamEx_dom, Finset.sdiff_singleton_eq_erase] at h1
  ext u; by_cases huv : u = v; · subst huv; simp [hvY]
  · simpa [huv] using Finset.ext_iff.mp h1 u

private lemma nonempty_of_not_mem_empty {Q : GeneralizedQuantifier.{v} 1}
    (hQ : ¬ Q.mem M ∅) {A : Set (Fin 1 → M)} (hA : Q.mem M A) : A.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun h ↦ hQ (h ▸ hA)

private lemma mem_fiberTuple_one_iff [DecidableEq V] {Y : DomTeam V M} {v : V} (hvY : v ∈ Y.dom)
    {s : V → Option M} (hs : HasDom s (Y.dom \ {v})) {g : Fin 1 → M} :
    g ∈ Y.fiberTuple ![v] s ↔ Function.update s v (some (g 0)) ∈ Y := by
  have hinj : Function.Injective (![v] : Fin 1 → V) := fun i j _ ↦ Subsingleton.elim i j
  have hvY' : ∀ i : Fin 1, (![v] : Fin 1 → V) i ∈ Y.dom :=
    fun i ↦ by rw [Fin.eq_zero i]; exact hvY
  have hs' : HasDom s (Y.dom \ tupleFinset ![v]) := by simpa [tupleFinset_one] using hs
  rw [DomTeam.mem_fiberTuple_iff_of_inj hinj hvY' hs', updateTupleOpt_one]

private lemma teamExList_one_of_notMem [DecidableEq V] {v : V} {X : DomTeam V M}
    (hv : v ∉ X.dom) : X.teamExList [v] = X := by
  rw [DomTeam.teamExList_cons, DomTeam.teamExList_nil, DomTeam.teamEx_of_notMem hv]

private lemma teamGQ_lift_step [DecidableEq V] {Q : GeneralizedQuantifier.{v} 1}
    (hQ : ¬ Q.mem M ∅) {Y X : DomTeam V M} {v : V} (hvY : v ∈ Y.dom) (hvX : v ∉ X.dom)
    (hYeq : Y.teamGQ Q ![v] = X.teamExList [v]) {s : V → Option M} (hs : s ∈ X) :
    Q.mem M (Y.fiberTuple ![v] s) ∧ ∃ a : M, Function.update s v (some a) ∈ Y := by
  have hm : s ∈ Y.teamGQ Q ![v] := by rwa [hYeq, teamExList_one_of_notMem hvX]
  rw [DomTeam.mem_teamGQ_iff, tupleFinset_one] at hm
  obtain ⟨g, hg⟩ := nonempty_of_not_mem_empty hQ hm.2
  exact ⟨hm.2, g 0, (mem_fiberTuple_one_iff hvY hm.1).mp hg⟩

private lemma teamGQ_boxTeam4_step [DecidableEq V]
    {Q : GeneralizedQuantifier.{v} 1} (hQ : ¬ Q.mem M ∅) {Y : DomTeam V M} {v : V}
    {P : (V → Option M) → Prop} {C : Set (Fin 1 → M)} (hC : Q.mem M C)
    (hfib : ∀ {s : V → Option M}, HasDom s (Y.dom \ {v}) →
      ((P s → Y.fiberTuple ![v] s = C) ∧ (¬ P s → Y.fiberTuple ![v] s = ∅))) :
    Y.teamGQ Q ![v] =
      { dom := Y.dom \ {v}
        carrier := { s | HasDom s (Y.dom \ {v}) ∧ P s }
        mem_dom := fun _ h ↦ h.1 } := by
  refine DomTeam.ext (by simp [DomTeam.teamGQ_dom, tupleFinset_one]) fun s ↦ ?_
  rw [DomTeam.mem_teamGQ_iff, tupleFinset_one]
  refine and_congr_right fun hds ↦ ⟨fun hQs ↦ by_contra fun hnot ↦ hQ ((hfib hds).2 hnot ▸ hQs),
    fun hPs ↦ by rwa [(hfib hds).1 hPs]⟩

private lemma fiberTuple_empty_of_dom_ne [DecidableEq V] {Y : DomTeam V M} {v : V}
    (hvY : v ∈ Y.dom) {s : V → Option M} (hs : HasDom s (Y.dom \ {v}))
    (P : (V → Option M) → Prop)
    (honly : ∀ {a : M}, Function.update s v (some a) ∈ Y → P s) (hnot : ¬ P s) :
    Y.fiberTuple ![v] s = ∅ := by
  ext g; simp only [Set.mem_empty_iff_false, iff_false, mem_fiberTuple_one_iff hvY hs]
  exact fun hg ↦ hnot (honly hg)

private lemma sdiff_four_w [DecidableEq V] {x y z w : V} (hxw : x ≠ w) (hyw : y ≠ w)
    (hzw : z ≠ w) : ({x, y, z, w} : Finset V) \ {w} = {x, y, z} := by
  ext u; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨h, _⟩ ↦ by rcases h with rfl | rfl | rfl | rfl <;> tauto,
    fun h ↦ ⟨by rcases h with rfl | rfl | rfl <;> tauto,
      by rcases h with rfl | rfl | rfl <;> [exact hxw; exact hyw; exact hzw]⟩⟩

private lemma sdiff_three_z [DecidableEq V] {x y z : V} (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset V) \ {z} = {x, y} := by
  ext u; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨h, _⟩ ↦ by rcases h with rfl | rfl | rfl <;> tauto,
    fun h ↦ ⟨by rcases h with rfl | rfl <;> tauto,
      by rcases h with rfl | rfl <;> [exact hxz; exact hyz]⟩⟩

private lemma sdiff_two_y [DecidableEq V] {x y : V} (hxy : x ≠ y) :
    ({x, y} : Finset V) \ {y} = {x} := by
  ext u; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨h, _⟩ ↦ by rcases h with rfl | rfl <;> tauto, fun h ↦ ⟨by subst h; tauto, h ▸ hxy⟩⟩

private lemma fin1_eq_const (g : Fin 1 → M) : (fun _ : Fin 1 ↦ g 0) = g :=
  funext fun i ↦ by rw [Fin.eq_zero i]

private lemma insert_pair_comm [DecidableEq V] (x y : V) :
    (insert y ({x} : Finset V)) = {x, y} := by ext u; simp [or_comm]

private lemma hasDom_update_of_sdiff_singleton [DecidableEq V] {s : V → Option M}
    {d d' : Finset V} {v : V} (hds : HasDom s (d \ {v})) (hsd : d \ {v} = d') (a : M) :
    HasDom (Function.update s v (some a)) (insert v d') := fun u ↦ by
  by_cases huv : u = v; · subst huv; simp
  · rw [Function.update_of_ne huv, hds u, hsd]; simp [huv]

private lemma boxTeam4_ci_core [DecidableEq V] {x y z w : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    {A B C D : Set (Fin 1 → M)} {s s' : V → Option M}
    (hs : s ∈ boxTeam4 x y z w A B C D) (hs' : s' ∈ boxTeam4 x y z w A B C D) :
    ∃ a b c d a' b' c' d' : M,
      s = mk4 x y z w a b c d ∧ s' = mk4 x y z w a' b' c' d' ∧
      (fun _ : Fin 1 ↦ a) ∈ A ∧ (fun _ : Fin 1 ↦ b) ∈ B ∧
      (fun _ : Fin 1 ↦ c) ∈ C ∧ (fun _ : Fin 1 ↦ d) ∈ D ∧
      (fun _ : Fin 1 ↦ a') ∈ A ∧ (fun _ : Fin 1 ↦ b') ∈ B ∧
      (fun _ : Fin 1 ↦ c') ∈ C ∧ (fun _ : Fin 1 ↦ d') ∈ D := by
  obtain ⟨a, b, c, d, rfl⟩ := eq_mk4_of_hasDom ((boxTeam4 x y z w A B C D).mem_dom s hs)
  obtain ⟨a', b', c', d', rfl⟩ := eq_mk4_of_hasDom ((boxTeam4 x y z w A B C D).mem_dom s' hs')
  have h1 := (mk4_mem_boxTeam4_iff hxy hxz hxw hyz hyw hzw).mp hs
  have h2 := (mk4_mem_boxTeam4_iff hxy hxz hxw hyz hyw hzw).mp hs'
  exact ⟨a, b, c, d, a', b', c', d', rfl, rfl,
    h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩

private lemma boxTeam4_ci₁ [DecidableEq V] {x y z w : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    {A B C D : Set (Fin 1 → M)} :
    ModelsCondIndep (boxTeam4 x y z w A B C D) [] [x] [y] := fun _ hs _ hs' _ ↦ by
  obtain ⟨a, b, c, d, a', b', c', d', rfl, rfl, _, hb, _, _, ha', _, hc', hd'⟩ :=
    boxTeam4_ci_core hxy hxz hxw hyz hyw hzw hs hs'
  have he := mk4_eval hxy hxz hxw hyz hyw hzw a' b c' d'
  have h1 := mk4_eval hxy hxz hxw hyz hyw hzw a b c d
  have h2 := mk4_eval hxy hxz hxw hyz hyw hzw a' b' c' d'
  exact ⟨mk4 x y z w a' b c' d',
    (mk4_mem_boxTeam4_iff hxy hxz hxw hyz hyw hzw).mpr ⟨ha', hb, hc', hd'⟩,
    fun v hv ↦ by rw [List.nil_append, List.mem_singleton] at hv; rw [hv, he.2.1, h1.2.1],
    fun v hv ↦ by rw [List.nil_append, List.mem_singleton] at hv; rw [hv, he.1, h2.1]⟩

private lemma boxTeam4_ci₂ [DecidableEq V] {x y z w : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    {A B C D : Set (Fin 1 → M)} :
    ModelsCondIndep (boxTeam4 x y z w A B C D) [] [x, y] [z] := fun _ hs _ hs' _ ↦ by
  obtain ⟨a, b, c, d, a', b', c', d', rfl, rfl, _, _, hc, _, ha', hb', _, hd'⟩ :=
    boxTeam4_ci_core hxy hxz hxw hyz hyw hzw hs hs'
  have he := mk4_eval hxy hxz hxw hyz hyw hzw a' b' c d'
  have h1 := mk4_eval hxy hxz hxw hyz hyw hzw a b c d
  have h2 := mk4_eval hxy hxz hxw hyz hyw hzw a' b' c' d'
  exact ⟨mk4 x y z w a' b' c d',
    (mk4_mem_boxTeam4_iff hxy hxz hxw hyz hyw hzw).mpr ⟨ha', hb', hc, hd'⟩,
    fun v hv ↦ by rw [List.nil_append, List.mem_singleton] at hv; rw [hv, he.2.2.1, h1.2.2.1],
    fun v hv ↦ by
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> [exact he.1.trans h2.1.symm; exact he.2.1.trans h2.2.1.symm]⟩

private lemma boxTeam4_ci₃ [DecidableEq V] {x y z w : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    {A B C D : Set (Fin 1 → M)} :
    ModelsCondIndep (boxTeam4 x y z w A B C D) [] [x, y, z] [w] := fun _ hs _ hs' _ ↦ by
  obtain ⟨a, b, c, d, a', b', c', d', rfl, rfl, _, _, _, hd, ha', hb', hc', _⟩ :=
    boxTeam4_ci_core hxy hxz hxw hyz hyw hzw hs hs'
  have he := mk4_eval hxy hxz hxw hyz hyw hzw a' b' c' d
  have h1 := mk4_eval hxy hxz hxw hyz hyw hzw a b c d
  have h2 := mk4_eval hxy hxz hxw hyz hyw hzw a' b' c' d'
  exact ⟨mk4 x y z w a' b' c' d,
    (mk4_mem_boxTeam4_iff hxy hxz hxw hyz hyw hzw).mpr ⟨ha', hb', hc', hd⟩,
    fun v hv ↦ by rw [List.nil_append, List.mem_singleton] at hv; rw [hv, he.2.2.2, h1.2.2.2],
    fun v hv ↦ by
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;>
        [exact he.1.trans h2.1.symm; exact he.2.1.trans h2.2.1.symm;
         exact he.2.2.1.trans h2.2.2.1.symm]⟩

private lemma boxTeam4_witness [DecidableEq V]
    {Q₁ Q₂ : GeneralizedQuantifier.{v} 1} (hQ₁ : ¬ Q₁.mem M ∅) (hQ₂ : ¬ Q₂.mem M ∅)
    {x y z w : V} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    {A B C D : Set (Fin 1 → M)} (hA : Q₁.mem M A) (hB : Q₂.mem M B) (hC : Q₁.mem M C)
    (hD : Q₂.mem M D) :
    ∃ Y₁ Y₂ Y₃ : DomTeam V M,
      (∀ j : Fin 1, (![x] : Fin 1 → V) j ∈ Y₁.dom) ∧
      Y₁.teamGQ Q₁ ![x] = DomTeam.singletonEmpty.teamExList [x] ∧
      (∀ j : Fin 1, (![y] : Fin 1 → V) j ∈ Y₂.dom) ∧
      Y₂.teamGQ Q₂ ![y] = Y₁.teamExList [y] ∧
      (∀ j : Fin 1, (![z] : Fin 1 → V) j ∈ Y₃.dom) ∧
      Y₃.teamGQ Q₁ ![z] = Y₂.teamExList [z] ∧
      (∀ j : Fin 1, (![w] : Fin 1 → V) j ∈ (boxTeam4 x y z w A B C D).dom) ∧
      (boxTeam4 x y z w A B C D).teamGQ Q₂ ![w] = Y₃.teamExList [w] ∧
      ModelsCondIndep (boxTeam4 x y z w A B C D) [] [x] [y] ∧
      ModelsCondIndep (boxTeam4 x y z w A B C D) [] [x, y] [z] ∧
      ModelsCondIndep (boxTeam4 x y z w A B C D) [] [x, y, z] [w] := by
  have hDom4 := sdiff_four_w hxw hyw hzw; have hDom3 := sdiff_three_z hxz hyz
  have hDom2 := sdiff_two_y hxy; have hDom1 : ({x} : Finset V) \ {x} = ∅ := by simp
  let Y₄ := boxTeam4 x y z w A B C D
  let Y₃ : DomTeam V M :=
    { dom := {x, y, z}
      carrier := { s | HasDom s {x, y, z} ∧ (∀ a, s x = some a → (fun _ : Fin 1 ↦ a) ∈ A) ∧
        (∀ b, s y = some b → (fun _ : Fin 1 ↦ b) ∈ B) ∧
        (∀ c, s z = some c → (fun _ : Fin 1 ↦ c) ∈ C) }
      mem_dom := fun _ h ↦ h.1 }
  let Y₂ : DomTeam V M :=
    { dom := {x, y}
      carrier := { s | HasDom s {x, y} ∧ (∀ a, s x = some a → (fun _ : Fin 1 ↦ a) ∈ A) ∧
        (∀ b, s y = some b → (fun _ : Fin 1 ↦ b) ∈ B) }
      mem_dom := fun _ h ↦ h.1 }
  let Y₁ : DomTeam V M :=
    { dom := {x}
      carrier := { s | HasDom s {x} ∧ (∀ a, s x = some a → (fun _ : Fin 1 ↦ a) ∈ A) }
      mem_dom := fun _ h ↦ h.1 }
  have hwY₄0 : w ∈ Y₄.dom := by simp [Y₄]
  have hzY₃0 : z ∈ Y₃.dom := by simp [Y₃]
  have hyY₂0 : y ∈ Y₂.dom := by simp [Y₂]
  have hxY₁0 : x ∈ Y₁.dom := by simp [Y₁]
  have hY₄eq : Y₄.teamGQ Q₂ ![w] = Y₃.teamExList [w] := by
    rw [teamExList_one_of_notMem (by simp [Y₃, hxw.symm, hyw.symm, hzw.symm])]
    let P₄ : (V → Option M) → Prop := fun s ↦ (∀ a, s x = some a → (fun _ : Fin 1 ↦ a) ∈ A) ∧
      (∀ b, s y = some b → (fun _ : Fin 1 ↦ b) ∈ B) ∧
      (∀ c, s z = some c → (fun _ : Fin 1 ↦ c) ∈ C)
    have h4 := teamGQ_boxTeam4_step hQ₂ hD (Y := Y₄) (v := w) (P := P₄)
      (fun {s} hds ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ by
          ext g; rw [mem_fiberTuple_one_iff hwY₄0 hds]
          have hds' : HasDom (Function.update s w (some (g 0))) {x, y, z, w} := by
            simpa [show insert w ({x, y, z} : Finset V) = {x, y, z, w} from by ext; simp; tauto]
              using hasDom_update_of_sdiff_singleton hds hDom4 (g 0)
          simp only [Y₄, mem_boxTeam4_iff, Function.update_self, Function.update_of_ne hxw,
            Function.update_of_ne hyw, Function.update_of_ne hzw]
          refine ⟨fun h ↦ by simpa [fin1_eq_const] using h.2.2.2.2 (g 0) rfl, fun hg ↦
            ⟨hds', h1, h2, h3, fun d hd ↦ by cases Option.some.inj hd; rwa [fin1_eq_const]⟩⟩,
        fun hnot ↦ fiberTuple_empty_of_dom_ne hwY₄0 hds P₄ (fun {d} hd ↦ by
          simp only [Y₄, mem_boxTeam4_iff] at hd
          refine ⟨fun a ha ↦ hd.2.1 a ?_, fun b hb ↦ hd.2.2.1 b ?_,
            fun c hc ↦ hd.2.2.2.1 c ?_⟩ <;> rwa [Function.update_of_ne]) hnot⟩)
    rw [h4]; refine DomTeam.ext (by simp [Y₄, Y₃, hDom4]) fun s ↦ ?_
    simp [Y₄, Y₃, P₄, mem_domTeam_iff, hDom4]
  have hY₃eq : Y₃.teamGQ Q₁ ![z] = Y₂.teamExList [z] := by
    rw [teamExList_one_of_notMem (by simp [Y₂, hxz.symm, hyz.symm])]
    let P₃ : (V → Option M) → Prop := fun s ↦ (∀ a, s x = some a → (fun _ : Fin 1 ↦ a) ∈ A) ∧
      (∀ b, s y = some b → (fun _ : Fin 1 ↦ b) ∈ B)
    have h3 := teamGQ_boxTeam4_step hQ₁ hC (Y := Y₃) (v := z) (P := P₃)
      (fun {s} hds ↦ ⟨fun ⟨h1, h2⟩ ↦ by
          ext g; rw [mem_fiberTuple_one_iff hzY₃0 hds]
          have hds' : HasDom (Function.update s z (some (g 0))) {x, y, z} := by
            simpa [show insert z ({x, y} : Finset V) = {x, y, z} from by ext; simp; tauto]
              using hasDom_update_of_sdiff_singleton hds hDom3 (g 0)
          simp only [Y₃, mem_domTeam_iff, Set.mem_ofPred_eq, Function.update_self,
            Function.update_of_ne hxz, Function.update_of_ne hyz]
          refine ⟨fun h ↦ by simpa [fin1_eq_const] using h.2.2.2 (g 0) rfl, fun hg ↦
            ⟨hds', h1, h2, fun c hc ↦ by cases Option.some.inj hc; rwa [fin1_eq_const]⟩⟩,
        fun hnot ↦ fiberTuple_empty_of_dom_ne hzY₃0 hds P₃ (fun {c} hc ↦ by
          simp only [Y₃, mem_domTeam_iff, Set.mem_ofPred_eq] at hc
          refine ⟨fun a ha ↦ hc.2.1 a ?_, fun b hb ↦ hc.2.2.1 b ?_⟩ <;>
            rwa [Function.update_of_ne]) hnot⟩)
    rw [h3]; refine DomTeam.ext (by simp [Y₃, Y₂, hDom3]) fun s ↦ ?_
    simp [Y₃, Y₂, P₃, mem_domTeam_iff, hDom3]
  have hY₂eq : Y₂.teamGQ Q₂ ![y] = Y₁.teamExList [y] := by
    rw [teamExList_one_of_notMem (by simp [Y₁, hxy.symm])]
    let P₂ : (V → Option M) → Prop := fun s ↦ ∀ a, s x = some a → (fun _ : Fin 1 ↦ a) ∈ A
    have h2 := teamGQ_boxTeam4_step hQ₂ hB (Y := Y₂) (v := y) (P := P₂)
      (fun {s} hds ↦ ⟨fun h1 ↦ by
          ext g; rw [mem_fiberTuple_one_iff hyY₂0 hds]
          have hds' : HasDom (Function.update s y (some (g 0))) {x, y} := by
            simpa [insert_pair_comm] using hasDom_update_of_sdiff_singleton hds hDom2 (g 0)
          simp only [Y₂, mem_domTeam_iff, Set.mem_ofPred_eq, Function.update_self,
            Function.update_of_ne hxy]
          refine ⟨fun h ↦ by simpa [fin1_eq_const] using h.2.2 (g 0) rfl, fun hg ↦
            ⟨hds', h1, fun b hb ↦ by cases Option.some.inj hb; rwa [fin1_eq_const]⟩⟩,
        fun hnot ↦ fiberTuple_empty_of_dom_ne hyY₂0 hds P₂ (fun {b} hb ↦ by
          simp only [Y₂, mem_domTeam_iff, Set.mem_ofPred_eq] at hb
          exact fun a ha ↦ hb.2.1 a (by rwa [Function.update_of_ne hxy])) hnot⟩)
    rw [h2]; refine DomTeam.ext (by simp [Y₂, Y₁, hDom2]) fun s ↦ ?_
    simp [Y₂, Y₁, P₂, mem_domTeam_iff, hDom2]
  have hY₁eq : Y₁.teamGQ Q₁ ![x] = DomTeam.singletonEmpty.teamExList [x] := by
    rw [teamExList_one_of_notMem (by simp)]
    have h1 := teamGQ_boxTeam4_step hQ₁ hA (Y := Y₁) (v := x) (P := fun _ ↦ True)
      (fun {s} hds ↦ ⟨fun _ ↦ by
        ext g; rw [mem_fiberTuple_one_iff hxY₁0 hds]
        have hds' : HasDom (Function.update s x (some (g 0))) {x} := by
          simpa using hasDom_update_of_sdiff_singleton hds hDom1 (g 0)
        simp only [Y₁, mem_domTeam_iff, Set.mem_ofPred_eq, Function.update_self]
        refine ⟨fun h ↦ by simpa [fin1_eq_const] using h.2 (g 0) rfl, fun hg ↦
          ⟨hds', fun a ha ↦ by cases Option.some.inj ha; rwa [fin1_eq_const]⟩⟩,
        fun hnot ↦ False.elim (hnot trivial)⟩)
    rw [h1]; refine DomTeam.ext (by simp [Y₁]) fun s ↦ ?_
    simp only [Y₁, mem_domTeam_iff, Set.mem_ofPred_eq, hDom1, and_true]
    exact ⟨fun hds ↦ funext fun v ↦ Option.not_isSome_iff_eq_none.mp (mt (hds v).mp (by simp)),
      fun hs ↦ by subst hs; intro v; simp⟩
  exact ⟨Y₁, Y₂, Y₃,
    fun j ↦ by rw [Fin.eq_zero j]; exact hxY₁0, hY₁eq,
    fun j ↦ by rw [Fin.eq_zero j]; exact hyY₂0, hY₂eq,
    fun j ↦ by rw [Fin.eq_zero j]; exact hzY₃0, hY₃eq,
    fun j ↦ by rw [Fin.eq_zero j]; exact hwY₄0, hY₄eq,
    boxTeam4_ci₁ hxy hxz hxw hyz hyw hzw, boxTeam4_ci₂ hxy hxz hxw hyz hyw hzw,
    boxTeam4_ci₃ hxy hxz hxw hyz hyw hzw⟩

/-- Characterization of teams satisfying the branching conditional-independence pattern
`Q₁ x Q₂ y Q₁ z Q₂ w (x ⊥ y ∧ xy ⊥ z ∧ xyz ⊥ w)` when `∅ ∉ Q₁_M, Q₂_M`. -/
theorem mtIndepQModels_branching_indep [L.Structure M] [Nonempty M] [DecidableEq V]
    {Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)}
    {Q₁ Q₂ : GeneralizedQuantifier.{v} 1} (hQ₁ : ¬ Q₁.mem M ∅) (hQ₂ : ¬ Q₂.mem M ∅)
    {x y z w : V} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    MtIndepQModels (L := L) (branchingFamily Q Q₁ Q₂) (DomTeam.singletonEmpty : DomTeam V M)
      (.gq (.inr 0) ![x] (.gq (.inr 1) ![y] (.gq (.inr 0) ![z] (.gq (.inr 1) ![w]
        (.extAnd (.indep [] [x] [y])
          (.extAnd (.indep [] [x, y] [z]) (.indep [] [x, y, z] [w]))))))) ↔
    ∃ A C : Set (Fin 1 → M), ∃ B D : Set (Fin 1 → M),
      Q₁.mem M A ∧ Q₂.mem M B ∧ Q₁.mem M C ∧ Q₂.mem M D := by
  constructor
  · rintro ⟨Y₁, hxY₁, hY₁eq, Y₂, hyY₂, hY₂eq, Y₃, hzY₃, hY₃eq, Y₄, hwY₄, hY₄eq, _⟩
    have hxY₁0 : x ∈ Y₁.dom := hxY₁ ⟨0, Nat.zero_lt_one⟩
    have hyY₂0 : y ∈ Y₂.dom := hyY₂ ⟨0, Nat.zero_lt_one⟩
    have hzY₃0 : z ∈ Y₃.dom := hzY₃ ⟨0, Nat.zero_lt_one⟩
    have hwY₄0 : w ∈ Y₄.dom := hwY₄ ⟨0, Nat.zero_lt_one⟩
    have hY₁d : Y₁.dom = {x} := by simpa using dom_mem_of_teamGQ_eq hxY₁0 hY₁eq
    have hY₂d : Y₂.dom = {x, y} := by
      have h := dom_mem_of_teamGQ_eq hyY₂0 hY₂eq
      change Y₂.dom = insert y Y₁.dom at h; rw [hY₁d, insert_pair_comm] at h; exact h
    have hY₃d : Y₃.dom = {x, y, z} := by
      have h := dom_mem_of_teamGQ_eq hzY₃0 hY₃eq
      change Y₃.dom = insert z Y₂.dom at h
      rw [hY₂d] at h; rw [h]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    obtain ⟨hA, a₁, hs₁⟩ := teamGQ_lift_step hQ₁ hxY₁0 (by simp) hY₁eq (s := fun _ ↦ none) rfl
    obtain ⟨hB, a₂, hs₂⟩ := teamGQ_lift_step hQ₂ hyY₂0 (by rw [hY₁d]; simp [hxy.symm]) hY₂eq hs₁
    obtain ⟨hC, a₃, hs₃⟩ := teamGQ_lift_step hQ₁ hzY₃0
      (by rw [hY₂d]; simp [hxz.symm, hyz.symm]) hY₃eq hs₂
    obtain ⟨hD, _⟩ := teamGQ_lift_step hQ₂ hwY₄0
      (by rw [hY₃d]; simp [hxw.symm, hyw.symm, hzw.symm]) hY₄eq hs₃
    exact ⟨_, _, _, _, hA, hB, hC, hD⟩
  · rintro ⟨A, C, B, D, hA, hB, hC, hD⟩
    obtain ⟨Y₁, Y₂, Y₃, hxY₁, hY₁eq, hyY₂, hY₂eq, hzY₃, hY₃eq, hwY₄, hY₄eq,
        hci₁, hci₂, hci₃⟩ := boxTeam4_witness hQ₁ hQ₂ hxy hxz hxw hyz hyw hzw hA hB hC hD
    exact ⟨Y₁, hxY₁, hY₁eq, Y₂, hyY₂, hY₂eq, Y₃, hzY₃, hY₃eq, boxTeam4 x y z w A B C D,
      hwY₄, hY₄eq, hci₁, hci₂, hci₃⟩

private lemma ci_swap [DecidableEq V] {x y z w : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    {Y : DomTeam V M} (hYd : Y.dom = {x, y, z, w})
    (hci₁ : ModelsCondIndep Y [] [x] [y]) (hci₂ : ModelsCondIndep Y [] [x, y] [z])
    (hci₃ : ModelsCondIndep Y [] [x, y, z] [w]) {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : M}
    (h₁ : mk4 x y z w a₁ b₁ c₁ d₁ ∈ Y) (h₂ : mk4 x y z w a₂ b₂ c₂ d₂ ∈ Y) :
    mk4 x y z w a₁ b₁ c₁ d₂ ∈ Y ∧
    (∃ d' : M, mk4 x y z w a₁ b₁ c₂ d' ∈ Y) ∧
    (∃ c' d' : M, mk4 x y z w a₁ b₂ c' d' ∈ Y) := by
  have hmk1 := mk4_eval hxy hxz hxw hyz hyw hzw a₁ b₁ c₁ d₁
  have hmk2 := mk4_eval hxy hxz hxw hyz hyw hzw a₂ b₂ c₂ d₂
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t, ht, htz, hty⟩ := hci₃ _ h₂ _ h₁ (fun _ h ↦ False.elim (by simp at h))
    exact (mk4_eq_of_eq_on (hYd ▸ Y.mem_dom t ht)
      (by simpa [hmk1.1] using hty x (by simp)) (by simpa [hmk1.2.1] using hty y (by simp))
      (by simpa [hmk1.2.2.1] using hty z (by simp))
      (by simpa [hmk2.2.2.2] using htz w (by simp))) ▸ ht
  · obtain ⟨t, ht, htz, hty⟩ := hci₂ _ h₂ _ h₁ (fun _ h ↦ False.elim (by simp at h))
    obtain ⟨a', b', c'', d'', rfl⟩ := eq_mk4_of_hasDom (hYd ▸ Y.mem_dom t ht)
    have hmk := mk4_eval hxy hxz hxw hyz hyw hzw a' b' c'' d''
    have ha' : a' = a₁ := Option.some.inj (by simpa [hmk.1, hmk1.1] using hty x (by simp))
    have hb' : b' = b₁ := Option.some.inj (by simpa [hmk.2.1, hmk1.2.1] using hty y (by simp))
    have hc'' : c'' = c₂ :=
      Option.some.inj (by simpa [hmk.2.2.1, hmk2.2.2.1] using htz z (by simp))
    subst ha'; subst hb'; subst hc''; exact ⟨d'', ht⟩
  · obtain ⟨t, ht, htz, hty⟩ := hci₁ _ h₂ _ h₁ (fun _ h ↦ False.elim (by simp at h))
    obtain ⟨a', b'', c'', d'', rfl⟩ := eq_mk4_of_hasDom (hYd ▸ Y.mem_dom t ht)
    have hmk := mk4_eval hxy hxz hxw hyz hyw hzw a' b'' c'' d''
    have ha' : a' = a₁ := Option.some.inj (by simpa [hmk.1, hmk1.1] using hty x (by simp))
    have hb'' : b'' = b₂ := Option.some.inj (by simpa [hmk.2.1, hmk2.2.1] using htz y (by simp))
    subst ha'; subst hb''; exact ⟨c'', d'', ht⟩

private lemma boxTeam4_models_branching_indep [DecidableEq V]
    {Q₁ Q₂ : GeneralizedQuantifier.{v} 1} (hQ₁ : ¬ Q₁.mem M ∅) (hQ₂ : ¬ Q₂.mem M ∅)
    {x y z w : V} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    {Y₁ Y₂ Y₃ Y₄ : DomTeam V M}
    (hxY₁ : ∀ j : Fin 1, (![x] : Fin 1 → V) j ∈ Y₁.dom)
    (hY₁eq : Y₁.teamGQ Q₁ ![x] = DomTeam.singletonEmpty.teamExList [x])
    (hyY₂ : ∀ j : Fin 1, (![y] : Fin 1 → V) j ∈ Y₂.dom)
    (hY₂eq : Y₂.teamGQ Q₂ ![y] = Y₁.teamExList [y])
    (hzY₃ : ∀ j : Fin 1, (![z] : Fin 1 → V) j ∈ Y₃.dom)
    (hY₃eq : Y₃.teamGQ Q₁ ![z] = Y₂.teamExList [z])
    (hwY₄ : ∀ j : Fin 1, (![w] : Fin 1 → V) j ∈ Y₄.dom)
    (hY₄eq : Y₄.teamGQ Q₂ ![w] = Y₃.teamExList [w])
    (hci₁ : ModelsCondIndep Y₄ [] [x] [y]) (hci₂ : ModelsCondIndep Y₄ [] [x, y] [z])
    (hci₃ : ModelsCondIndep Y₄ [] [x, y, z] [w]) :
    ∃ A C : Set (Fin 1 → M), ∃ B D : Set (Fin 1 → M),
      Q₁.mem M A ∧ Q₂.mem M B ∧ Q₁.mem M C ∧ Q₂.mem M D ∧
      Y₄ = boxTeam4 x y z w A B C D := by
  have hxY₁0 : x ∈ Y₁.dom := hxY₁ 0; have hyY₂0 : y ∈ Y₂.dom := hyY₂ 0
  have hzY₃0 : z ∈ Y₃.dom := hzY₃ 0; have hwY₄0 : w ∈ Y₄.dom := hwY₄ 0
  have hY₁d : Y₁.dom = {x} := by simpa using dom_mem_of_teamGQ_eq hxY₁0 hY₁eq
  have hY₂d : Y₂.dom = {x, y} := by
    have h := dom_mem_of_teamGQ_eq hyY₂0 hY₂eq; rw [hY₁d, insert_pair_comm] at h; exact h
  have hY₃d : Y₃.dom = {x, y, z} := by
    have h := dom_mem_of_teamGQ_eq hzY₃0 hY₃eq
    rw [hY₂d] at h; rw [h]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hY₄d : Y₄.dom = {x, y, z, w} := by
    have h := dom_mem_of_teamGQ_eq hwY₄0 hY₄eq
    rw [hY₃d] at h; rw [h]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hDom4w : Y₄.dom \ {w} = {x, y, z} := hY₄d ▸ sdiff_four_w hxw hyw hzw
  have hDom3z : Y₃.dom \ {z} = {x, y} := hY₃d ▸ sdiff_three_z hxz hyz
  have hDom2y : Y₂.dom \ {y} = {x} := hY₂d ▸ sdiff_two_y hxy
  have hY₃_lift : ∀ s₃ ∈ Y₃, ∃ d : M, Function.update s₃ w (some d) ∈ Y₄ := fun _ hs₃ ↦
    (teamGQ_lift_step hQ₂ hwY₄0 (by rw [hY₃d]; simp [hxw.symm, hyw.symm, hzw.symm])
      hY₄eq hs₃).2
  have hY₂_lift : ∀ s₂ ∈ Y₂, ∃ c : M, Function.update s₂ z (some c) ∈ Y₃ := fun _ hs₂ ↦
    (teamGQ_lift_step hQ₁ hzY₃0 (by rw [hY₂d]; simp [hxz.symm, hyz.symm]) hY₃eq hs₂).2
  have hY₁_lift : ∀ s₁ ∈ Y₁, ∃ b : M, Function.update s₁ y (some b) ∈ Y₂ := fun _ hs₁ ↦
    (teamGQ_lift_step hQ₂ hyY₂0 (by rw [hY₁d]; simp [hxy.symm]) hY₂eq hs₁).2
  let A : Set (Fin 1 → M) := Y₁.fiberTuple ![x] (fun _ ↦ none)
  obtain ⟨hA, a₀, hs₁₀Y₁⟩ := teamGQ_lift_step hQ₁ hxY₁0 (by simp) hY₁eq (s := fun _ ↦ none) rfl
  change Function.update (fun _ : V ↦ (none : Option M)) x (some a₀) ∈ Y₁ at hs₁₀Y₁
  rw [update_none_x x a₀] at hs₁₀Y₁
  let B : Set (Fin 1 → M) := Y₂.fiberTuple ![y] (mk1 x a₀)
  obtain ⟨hB, b₀, hs₂₀Y₂⟩ := teamGQ_lift_step hQ₂ hyY₂0 (by rw [hY₁d]; simp [hxy.symm])
    hY₂eq hs₁₀Y₁
  change mk2 x y a₀ b₀ ∈ Y₂ at hs₂₀Y₂
  let C : Set (Fin 1 → M) := Y₃.fiberTuple ![z] (mk2 x y a₀ b₀)
  obtain ⟨hC, c₀, hs₃₀Y₃⟩ := teamGQ_lift_step hQ₁ hzY₃0
    (by rw [hY₂d]; simp [hxz.symm, hyz.symm]) hY₃eq hs₂₀Y₂
  change mk3 x y z a₀ b₀ c₀ ∈ Y₃ at hs₃₀Y₃
  let D : Set (Fin 1 → M) := Y₄.fiberTuple ![w] (mk3 x y z a₀ b₀ c₀)
  obtain ⟨hD, d₀, hs₄₀Y₄⟩ := teamGQ_lift_step hQ₂ hwY₄0
    (by rw [hY₃d]; simp [hxw.symm, hyw.symm, hzw.symm]) hY₄eq hs₃₀Y₃
  change mk4 x y z w a₀ b₀ c₀ d₀ ∈ Y₄ at hs₄₀Y₄
  have hsw : ∀ {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : M},
      mk4 x y z w a₁ b₁ c₁ d₁ ∈ Y₄ → mk4 x y z w a₂ b₂ c₂ d₂ ∈ Y₄ →
      mk4 x y z w a₁ b₁ c₁ d₂ ∈ Y₄ ∧
      (∃ d' : M, mk4 x y z w a₁ b₁ c₂ d' ∈ Y₄) ∧
      (∃ c' d' : M, mk4 x y z w a₁ b₂ c' d' ∈ Y₄) :=
    fun h₁ h₂ ↦ ci_swap hxy hxz hxw hyz hyw hzw hY₄d hci₁ hci₂ hci₃ h₁ h₂
  have hD_mem : ∀ {d : M}, (fun _ : Fin 1 ↦ d) ∈ D ↔ mk4 x y z w a₀ b₀ c₀ d ∈ Y₄ := fun {d} ↦
    (mem_fiberTuple_one_iff hwY₄0 (hDom4w.symm ▸ hasDom_mk3 x y z a₀ b₀ c₀)
      (g := fun _ : Fin 1 ↦ d))
  have hY₄_of_w : ∀ {a b c d' : M},
      mk4 x y z w a b c d' ∈ Y₄ → mk3 x y z a b c ∈ Y₃ := fun {a b c d'} h ↦ by
    have hds₃ : HasDom (mk3 x y z a b c) (Y₄.dom \ {w}) := hDom4w.symm ▸ hasDom_mk3 x y z a b c
    have hfib : Y₄.fiberTuple ![w] (mk3 x y z a b c) = D := by
      ext g; rw [mem_fiberTuple_one_iff hwY₄0 hds₃]
      change mk4 x y z w a b c (g 0) ∈ Y₄ ↔ _
      exact ⟨fun hg ↦ by convert hD_mem.mpr (hsw hs₄₀Y₄ hg).1,
        fun hg ↦ (hsw h (hD_mem.mp (by convert hg))).1⟩
    have hm : mk3 x y z a b c ∈ Y₄.teamGQ Q₂ ![w] := by
      rw [DomTeam.mem_teamGQ_iff, tupleFinset_one, hfib]; exact ⟨hds₃, hD⟩
    rwa [hY₄eq, teamExList_one_of_notMem (by rw [hY₃d]; simp [hxw.symm, hyw.symm, hzw.symm])]
      at hm
  have hC_mem : ∀ {c : M},
      (fun _ : Fin 1 ↦ c) ∈ C ↔ ∃ d' : M, mk4 x y z w a₀ b₀ c d' ∈ Y₄ := fun {c} ↦ by
    have hm := (mem_fiberTuple_one_iff hzY₃0 (hDom3z.symm ▸ hasDom_mk2 x y a₀ b₀)
      (g := fun _ : Fin 1 ↦ c)).symm
    exact ⟨fun hc ↦ hY₃_lift _ (hm.mpr hc), fun ⟨d', hd'⟩ ↦ hm.mp (hY₄_of_w hd')⟩
  have hY₄_of_zw : ∀ {a b : M},
      (∃ c' d' : M, mk4 x y z w a b c' d' ∈ Y₄) → mk2 x y a b ∈ Y₂ := by
    rintro a b ⟨c', d', h⟩
    have hds₂ : HasDom (mk2 x y a b) (Y₃.dom \ {z}) := hDom3z.symm ▸ hasDom_mk2 x y a b
    have hfib : Y₃.fiberTuple ![z] (mk2 x y a b) = C := by
      ext g; rw [mem_fiberTuple_one_iff hzY₃0 hds₂]
      change mk3 x y z a b (g 0) ∈ Y₃ ↔ _
      exact ⟨fun h3 ↦ let ⟨d'', hd''⟩ := hY₃_lift _ h3
          let ⟨d₀', hd₀'⟩ := (hsw hs₄₀Y₄ hd'').2.1; by convert hC_mem.mpr ⟨d₀', hd₀'⟩,
        fun hg ↦ let ⟨d₁, hd₁⟩ := hC_mem.mp (by convert hg)
          let ⟨d₂, hd₂⟩ := (hsw h hd₁).2.1; hY₄_of_w hd₂⟩
    have hm : mk2 x y a b ∈ Y₃.teamGQ Q₁ ![z] := by
      rw [DomTeam.mem_teamGQ_iff, tupleFinset_one, hfib]; exact ⟨hds₂, hC⟩
    rwa [hY₃eq, teamExList_one_of_notMem (by rw [hY₂d]; simp [hxz.symm, hyz.symm])] at hm
  have hB_mem : ∀ {b : M},
      (fun _ : Fin 1 ↦ b) ∈ B ↔ ∃ c' d' : M, mk4 x y z w a₀ b c' d' ∈ Y₄ := fun {b} ↦ by
    have hm := (mem_fiberTuple_one_iff hyY₂0 (hDom2y.symm ▸ hasDom_mk1 x a₀)
      (g := fun _ : Fin 1 ↦ b)).symm
    exact ⟨fun hb ↦ let ⟨c', hc'⟩ := hY₂_lift _ (hm.mpr hb)
        let ⟨d', hd'⟩ := hY₃_lift _ hc'; ⟨c', d', hd'⟩,
      fun h4 ↦ hm.mp (hY₄_of_zw h4)⟩
  have hY₄_of_yzw : ∀ {a : M},
      (∃ b' c' d' : M, mk4 x y z w a b' c' d' ∈ Y₄) → mk1 x a ∈ Y₁ := by
    rintro a ⟨b', c', d', h⟩
    have hds₁ : HasDom (mk1 x a) (Y₂.dom \ {y}) := hDom2y.symm ▸ hasDom_mk1 x a
    have hfib : Y₂.fiberTuple ![y] (mk1 x a) = B := by
      ext g; rw [mem_fiberTuple_one_iff hyY₂0 hds₁]
      change mk2 x y a (g 0) ∈ Y₂ ↔ _
      exact ⟨fun h2 ↦ let ⟨c', hc'⟩ := hY₂_lift _ h2
          let ⟨d', hd'⟩ := hY₃_lift _ hc'
          let ⟨c'', d'', h''⟩ := (hsw hs₄₀Y₄ hd').2.2; by convert hB_mem.mpr ⟨c'', d'', h''⟩,
        fun hg ↦ let ⟨c₁, d₁, hd₁⟩ := hB_mem.mp (by convert hg)
          let ⟨c₂, d₂, hd₂⟩ := (hsw h hd₁).2.2; hY₄_of_zw ⟨c₂, d₂, hd₂⟩⟩
    have hm : mk1 x a ∈ Y₂.teamGQ Q₂ ![y] := by
      rw [DomTeam.mem_teamGQ_iff, tupleFinset_one, hfib]; exact ⟨hds₁, hB⟩
    rwa [hY₂eq, teamExList_one_of_notMem (by rw [hY₁d]; simp [hxy.symm])] at hm
  have hA_mem : ∀ {a : M},
      (fun _ : Fin 1 ↦ a) ∈ A ↔ ∃ b' c' d' : M, mk4 x y z w a b' c' d' ∈ Y₄ := fun {a} ↦ by
    have hm := (mem_fiberTuple_one_iff hxY₁0 (s := fun _ ↦ none) (fun v ↦ by simp [hY₁d])
      (g := fun _ : Fin 1 ↦ a)).symm
    rw [update_none_x] at hm
    exact ⟨fun ha ↦ let ⟨b', hb'⟩ := hY₁_lift _ (hm.mpr ha)
        let ⟨c', hc'⟩ := hY₂_lift _ hb'; let ⟨d', hd'⟩ := hY₃_lift _ hc'; ⟨b', c', d', hd'⟩,
      fun h4 ↦ hm.mp (hY₄_of_yzw h4)⟩
  refine ⟨A, C, B, D, hA, hB, hC, hD, DomTeam.ext (by simp [hY₄d]) fun s ↦ ?_⟩
  constructor
  · intro hs; obtain ⟨a, b, c, d, rfl⟩ := eq_mk4_of_hasDom (hY₄d ▸ Y₄.mem_dom s hs)
    rw [mk4_mem_boxTeam4_iff hxy hxz hxw hyz hyw hzw]
    exact ⟨hA_mem.mpr ⟨b, c, d, hs⟩,
      let ⟨c', d', h'⟩ := (hsw hs₄₀Y₄ hs).2.2; hB_mem.mpr ⟨c', d', h'⟩,
      let ⟨d', h'⟩ := (hsw hs₄₀Y₄ hs).2.1; hC_mem.mpr ⟨d', h'⟩,
      hD_mem.mpr (hsw hs₄₀Y₄ hs).1⟩
  · intro hs; obtain ⟨a, b, c, d, rfl⟩ := eq_mk4_of_hasDom hs.1
    rw [mk4_mem_boxTeam4_iff hxy hxz hxw hyz hyw hzw] at hs
    obtain ⟨b₁, c₁, d₁, h₁⟩ := hA_mem.mp hs.1; obtain ⟨c₂, d₂, h₂⟩ := hB_mem.mp hs.2.1
    obtain ⟨c₃, d₃, h₃⟩ := (hsw h₁ h₂).2.2; obtain ⟨d₄, h₄⟩ := hC_mem.mp hs.2.2.1
    obtain ⟨d₅, h₅⟩ := (hsw h₃ h₄).2.1; exact (hsw h₅ (hD_mem.mp hs.2.2.2)).1

private lemma mk4_toTotal [Nonempty M] [DecidableEq V] {x y z w : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (a b c d : M) :
    toTotal (mk4 x y z w a b c d) x = a ∧ toTotal (mk4 x y z w a b c d) y = b ∧
    toTotal (mk4 x y z w a b c d) z = c ∧ toTotal (mk4 x y z w a b c d) w = d := by
  obtain ⟨hx, hy, hz, hw⟩ := mk4_eval hxy hxz hxw hyz hyw hzw a b c d
  exact ⟨toTotal_apply_eq_of_eq_some hx, toTotal_apply_eq_of_eq_some hy,
    toTotal_apply_eq_of_eq_some hz, toTotal_apply_eq_of_eq_some hw⟩

end

end MtIndepQ

/-! ## Section 3: Repaired Proposition `\label{branchingformula}` -/

section BranchingFormula

public section

variable {L : Language.{u, w}} {ι : Type uq} {arity : ι → ℕ} {V : Type u'} {M : Type v}

/-- Variable swapping `x ↔ z` and `y ↔ w` as an `Equiv`, used to define `φ(z, w)`. -/
@[expose] def swapVars2 [DecidableEq V] (x y z w : V) : V ≃ V :=
  (Equiv.swap x z).trans (Equiv.swap y w)

lemma swapVars2_apply_left [DecidableEq V] {x y z w : V} (hyz : y ≠ z) (hwz : w ≠ z) :
    swapVars2 x y z w x = z := by
  simp [swapVars2, Equiv.swap_apply_of_ne_of_ne hyz.symm hwz.symm]

lemma swapVars2_apply_right [DecidableEq V] {x y z w : V} (hxy : x ≠ y) (hzy : z ≠ y) :
    swapVars2 x y z w y = w := by
  simp [swapVars2, Equiv.swap_apply_of_ne_of_ne hxy.symm hzy.symm]

private lemma realize_relabel_swapVars2 [L.Structure M] [Nonempty M] [DecidableEq V]
    {x y z w : V} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    {φ : FOFormula L V} (hfv : φ.fv ⊆ {x, y}) (a b c d : M) :
    φ.Realize (toTotal (mk4 x y z w a b c d)) ↔
      (φ.relabel (swapVars2 x y z w)).Realize (toTotal (mk4 x y z w c d a b)) := by
  rw [FOFormula.realize_relabel_inj (swapVars2 x y z w).injective]
  refine FOFormula.realize_congr fun v hv ↦ ?_
  have h1 := mk4_toTotal hxy hxz hxw hyz hyw hzw a b c d
  have h2 := mk4_toTotal hxy hxz hxw hyz hyw hzw c d a b
  rcases Finset.mem_insert.mp (hfv hv) with rfl | hv'
  · rw [Function.comp_apply, swapVars2_apply_left hyz hzw.symm, h1.1, h2.2.2.1]
  · rw [Finset.mem_singleton.mp hv']
    rw [Function.comp_apply, swapVars2_apply_right hxy hyz.symm, h1.2.1, h2.2.2.2]

private lemma realize_mk4_pair_congr [L.Structure M] [Nonempty M] [DecidableEq V]
    {x y z w : V} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    {φ : FOFormula L V} (hfv : φ.fv ⊆ {x, y}) (a b c₁ d₁ c₂ d₂ : M) :
    φ.Realize (toTotal (mk4 x y z w a b c₁ d₁)) ↔
      φ.Realize (toTotal (mk4 x y z w a b c₂ d₂)) :=
  FOFormula.realize_congr fun v hv ↦ by
    have h1 := mk4_toTotal hxy hxz hxw hyz hyw hzw a b c₁ d₁
    have h2 := mk4_toTotal hxy hxz hxw hyz hyw hzw a b c₂ d₂
    rcases Finset.mem_insert.mp (hfv hv) with rfl | hv'
    · rw [h1.1, h2.1]
    · rw [Finset.mem_singleton.mp hv', h1.2.1, h2.2.1]

private lemma boxTeam4_and_top_iff [L.Structure M] [Nonempty M] [DecidableEq V]
    {Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)}
    {Q₁ Q₂ : GeneralizedQuantifier.{v} 1}
    {x y z w : V} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    {φ : FOFormula L V} (hfv : φ.fv ⊆ {x, y})
    {A B C D : Set (Fin 1 → M)} (hCne : C.Nonempty) (hDne : D.Nonempty) :
    MtIndepQModels (L := L) (branchingFamily Q Q₁ Q₂) (boxTeam4 x y z w A B C D)
      (.and (.ofFOFormula φ) (.ofMtFormula (topFormula x [x, y, z, w]))) ↔
    tupleProd2 A B ⊆
      { g : Fin 2 → M | φ.Realize (toTotal (mk4 x y z w (g 0) (g 1) (g 0) (g 1))) } := by
  have hsub : φ.fv ⊆ (boxTeam4 x y z w A B C D).dom := fun v hv ↦ by
    rcases Finset.mem_insert.mp (hfv hv) with rfl | hv' <;> simp_all
  have hws : ([x, y, z, w] : List V).toFinset = (boxTeam4 x y z w A B C D).dom := by
    simp [List.toFinset_cons]
  have hiff : MtIndepQModels (L := L) (branchingFamily Q Q₁ Q₂) (boxTeam4 x y z w A B C D)
      (.and (.ofFOFormula φ) (.ofMtFormula (topFormula x [x, y, z, w]))) ↔
      boxTeam4 x y z w A B C D ⊆ φ.denot (M := M) (boxTeam4 x y z w A B C D).dom :=
    (mtIndepQModels_ofMtFormula_iff _ _
      ((MtFormula.ofFOFormula φ).and (topFormula x [x, y, z, w]))).trans
      (mtModels_ofFOFormula_and_topFormula_iff x hsub hws)
  rw [hiff]; constructor
  · intro hsub' g hg; obtain ⟨c_f, hc⟩ := hCne; obtain ⟨d_f, hd⟩ := hDne
    have hm : mk4 x y z w (g 0) (g 1) (c_f 0) (d_f 0) ∈ boxTeam4 x y z w A B C D :=
      (mk4_mem_boxTeam4_iff hxy hxz hxw hyz hyw hzw).mpr
        ⟨by convert hg.1, by convert hg.2, by convert hc, by convert hd⟩
    exact (realize_mk4_pair_congr hxy hxz hxw hyz hyw hzw hfv (g 0) (g 1) (c_f 0) (d_f 0)
      (g 0) (g 1)).mp (FOFormula.mem_denot_iff.mp (hsub'.2 _ hm)).2
  · intro hprod
    refine ⟨rfl, fun s hs ↦ ⟨(boxTeam4 x y z w A B C D).mem_dom s hs, ?_⟩⟩
    obtain ⟨a, b, c, d, rfl⟩ := eq_mk4_of_hasDom ((boxTeam4 x y z w A B C D).mem_dom s hs)
    have hmem := (mk4_mem_boxTeam4_iff hxy hxz hxw hyz hyw hzw).mp hs
    exact (realize_mk4_pair_congr hxy hxz hxw hyz hyw hzw hfv a b a b c d).mp
      (hprod (show ![a, b] ∈ tupleProd2 A B from
        ⟨by simpa using hmem.1, by simpa using hmem.2.1⟩))

private lemma term_varFinset_relabel [DecidableEq V] {V' : Type u'} [DecidableEq V']
    (f : V → V') (t : L.Term V) : (t.relabel f).varFinset = t.varFinset.image f := by
  induction t with
  | var _ => simp
  | func _ ts ih =>
    ext u; simp only [Term.relabel, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_image]
    exact ⟨fun ⟨k, hk⟩ ↦ let ⟨v, hv, he⟩ := Finset.mem_image.mp (ih k ▸ hk); ⟨v, ⟨k, hv⟩, he⟩,
      fun ⟨v, ⟨k, hv⟩, he⟩ ↦ ⟨k, ih k ▸ Finset.mem_image.mpr ⟨v, hv, he⟩⟩⟩

private lemma relabel_bv_eq [DecidableEq V] {V' : Type u'} [DecidableEq V']
    (f : V → V') (φ : FOFormula L V) : (φ.relabel f).bv = φ.bv.image f := by
  induction φ with
  | lit _ => rfl
  | and φ₁ φ₂ ih₁ ih₂ => exact (congrArg₂ (· ∪ ·) ih₁ ih₂).trans (Finset.image_union _ _).symm
  | or φ₁ φ₂ ih₁ ih₂ => exact (congrArg₂ (· ∪ ·) ih₁ ih₂).trans (Finset.image_union _ _).symm
  | ex x φ ih => exact (congrArg (insert (f x)) ih).trans (Finset.image_insert _ _ _).symm
  | all x φ ih => exact (congrArg (insert (f x)) ih).trans (Finset.image_insert _ _ _).symm

private lemma atom_fv_relabel_subset [DecidableEq V] {V' : Type u'} [DecidableEq V']
    (f : V → V') (a : Atom L V) : (a.relabel f).fv ⊆ a.fv.image f := by
  cases a with
  | eq t₁ t₂ =>
    intro u hu; change u ∈ (t₁.relabel f).varFinset ∪ (t₂.relabel f).varFinset at hu
    change u ∈ (t₁.varFinset ∪ t₂.varFinset).image f
    rcases Finset.mem_union.mp hu with h1 | h2
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (term_varFinset_relabel f t₁ ▸ h1)
      exact Finset.mem_image.mpr ⟨v, Finset.mem_union_left _ hv, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (term_varFinset_relabel f t₂ ▸ h2)
      exact Finset.mem_image.mpr ⟨v, Finset.mem_union_right _ hv, rfl⟩
  | rel R ts =>
    intro u hu
    change u ∈ Finset.univ.biUnion (fun i ↦ (ts i).relabel f |>.varFinset) at hu
    change u ∈ (Finset.univ.biUnion fun i ↦ (ts i).varFinset).image f
    rcases Finset.mem_biUnion.mp hu with ⟨k, _, hk⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (term_varFinset_relabel f (ts k) ▸ hk)
    exact Finset.mem_image.mpr ⟨v, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hv⟩, rfl⟩

private lemma relabel_fv_subset [DecidableEq V] {V' : Type u'} [DecidableEq V']
    (f : V → V') (φ : FOFormula L V) : (φ.relabel f).fv ⊆ φ.fv.image f := by
  induction φ with
  | lit ℓ => cases ℓ with | pos a | neg a => exact atom_fv_relabel_subset f a
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro u hu
    have hu' : u ∈ (φ₁.relabel f).fv ∪ (φ₂.relabel f).fv := hu
    change u ∈ (φ₁.fv ∪ φ₂.fv).image f
    rw [Finset.image_union, Finset.mem_union]
    exact (Finset.mem_union.mp hu').imp (fun h ↦ ih₁ h) (fun h ↦ ih₂ h)
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro u hu
    have hu' : u ∈ (φ₁.relabel f).fv ∪ (φ₂.relabel f).fv := hu
    change u ∈ (φ₁.fv ∪ φ₂.fv).image f
    rw [Finset.image_union, Finset.mem_union]
    exact (Finset.mem_union.mp hu').imp (fun h ↦ ih₁ h) (fun h ↦ ih₂ h)
  | ex x φ ih | all x φ ih =>
    intro u hu
    have hu' : u ∈ (φ.relabel f).fv.erase (f x) := hu
    change u ∈ (φ.fv.erase x).image f
    obtain ⟨hux, hu''⟩ := Finset.mem_erase.mp hu'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (ih hu'')
    exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨fun h ↦ hux (congrArg f h), hv⟩, rfl⟩

private lemma relabel_untangled_inj [DecidableEq V] {V' : Type u'} [DecidableEq V']
    {f : V → V'} (hf : Function.Injective f) {φ : FOFormula L V}
    (hunt : φ.Untangled) : (φ.relabel f).Untangled := by
  have hnr : ∀ ψ : FOFormula L V, ψ.NoNestedRebinding → (ψ.relabel f).NoNestedRebinding := by
    intro ψ h; induction ψ with
    | lit _ => trivial
    | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
    | ex _ _ ih | all _ _ ih =>
      refine ⟨?_, ih h.2⟩
      rw [relabel_bv_eq]; intro hm
      obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hm; exact h.1 (hf heq ▸ hv)
  refine ⟨hnr φ hunt.1, ?_⟩
  rw [relabel_bv_eq]
  exact Finset.disjoint_left.mpr fun u hu hb ↦ by
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp (relabel_fv_subset f φ hu)
    obtain ⟨v₂, hv₂, heq⟩ := Finset.mem_image.mp hb
    exact Finset.disjoint_left.mp hunt.2 hv₁ (hf heq ▸ hv₂)

private lemma teamEx2_comm [DecidableEq V] (x y : V) (X : DomTeam V M) :
    (X.teamEx x).teamEx y = (X.teamEx y).teamEx x := by
  by_cases hxy : x = y; · subst hxy; rfl
  by_cases hx : x ∈ X.dom <;> by_cases hy : y ∈ X.dom
  · have step : ∀ {u v : V} (huv : u ≠ v) (hu : u ∈ X.dom) (hv : v ∈ X.dom) {s : V → Option M},
        s ∈ (X.teamEx u).teamEx v → s ∈ (X.teamEx v).teamEx u := by
      intro u v huv hu hv s hs
      have hvu : v ∈ (X.teamEx u).dom := by simp [hv, huv.symm]
      have huv' : u ∈ (X.teamEx v).dom := by simp [hu, huv]
      rw [DomTeam.mem_teamEx_iff_of_mem hvu] at hs
      obtain ⟨hd, b, hbu⟩ := hs
      rw [DomTeam.mem_teamEx_iff_of_mem hu] at hbu
      obtain ⟨_, a, ha⟩ := hbu
      rw [DomTeam.mem_teamEx_iff_of_mem huv', DomTeam.teamEx_dom]
      refine ⟨fun t ↦ ?_, a, ?_⟩
      · rw [hd t, DomTeam.teamEx_dom]; simp only [Finset.mem_erase, ne_eq]; tauto
      · rw [DomTeam.mem_teamEx_iff_of_mem hv]
        refine ⟨fun t ↦ ?_, b, by rwa [Function.update_comm huv]⟩
        by_cases ht : t = u
        · subst ht; simp [hu, huv]
        · rw [Function.update_of_ne ht, hd t, DomTeam.teamEx_dom]
          simp only [Finset.mem_erase, ne_eq]; tauto
    exact DomTeam.ext (by simp [Finset.erase_right_comm]) fun s ↦
      ⟨step hxy hx hy, step (Ne.symm hxy) hy hx⟩
  all_goals simp [DomTeam.teamEx_of_notMem, hx, hy]

private lemma sdiff_four_zw [DecidableEq V] {x y z w : V}
    (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) :
    ({x, y, z, w} : Finset V) \ ([z, w] : List V).toFinset = {x, y} := by
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, hne⟩ <;> [exact Or.inl rfl; exact Or.inr rfl;
      exact False.elim (hne (Or.inl rfl)); exact False.elim (hne (Or.inr rfl))]
  · rintro (rfl | rfl) <;> [exact ⟨Or.inl rfl, fun h ↦ h.elim hxz hxw⟩;
      exact ⟨Or.inr (Or.inl rfl), fun h ↦ h.elim hyz hyw⟩]

private lemma erase_four_wz [DecidableEq V] {x y z w : V}
    (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) :
    (({x, y, z, w} : Finset V).erase w).erase z = {x, y} := by
  ext u; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨huz, huw, rfl | rfl | rfl | rfl⟩ <;>
      [exact Or.inl rfl; exact Or.inr rfl; exact False.elim (huz rfl); exact False.elim (huw rfl)]
  · rintro (rfl | rfl) <;> [exact ⟨hxz, hxw, Or.inl rfl⟩; exact ⟨hyz, hyw, Or.inr (Or.inl rfl)⟩]

private lemma boxTeam4_ex_or_top_iff [L.Structure M] [Nonempty M] [DecidableEq V]
    {Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)}
    {Q₁ Q₂ : GeneralizedQuantifier.{v} 1}
    {x y z w : V} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    {φ : FOFormula L V} (hfv : φ.fv ⊆ {x, y})
    (hunt : φ.Untangled) (hbv : Disjoint {x, y, z, w} φ.bv)
    {A B C D : Set (Fin 1 → M)} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hCne : C.Nonempty) (hDne : D.Nonempty) :
    MtIndepQModels (L := L) (branchingFamily Q Q₁ Q₂) (boxTeam4 x y z w A B C D)
      (.ex x (.ex y (.or (.ofFOFormula (φ.relabel (swapVars2 x y z w)))
        (.ofMtFormula (topFormula z [z, w]))))) ↔
    { g : Fin 2 → M | φ.Realize (toTotal (mk4 x y z w (g 0) (g 1) (g 0) (g 1))) } ⊆
      tupleProd2 C D := by
  let φzw : FOFormula L V := φ.relabel (swapVars2 x y z w)
  have hφzw_fv : φzw.fv ⊆ {z, w} := fun u hu ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (relabel_fv_subset (swapVars2 x y z w) φ hu)
    rcases Finset.mem_insert.mp (hfv hv) with rfl | hv'
    · rw [swapVars2_apply_left hyz hzw.symm]; simp
    · rw [Finset.mem_singleton.mp hv', swapVars2_apply_right hxy hyz.symm]; simp
  have hφzw_unt : φzw.Untangled := relabel_untangled_inj (swapVars2 x y z w).injective hunt
  have hφzw_bv : Disjoint ({x, y, z, w} : Finset V) φzw.bv := by
    rw [Finset.disjoint_left]; intro u hu hbu; rw [relabel_bv_eq] at hbu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hbu
    have hv_not : v ∉ ({x, y, z, w} : Finset V) := fun hm ↦ Finset.disjoint_left.mp hbv hm hv
    have hvx : v ≠ x := fun h ↦ hv_not (by simp [h])
    have hvy : v ≠ y := fun h ↦ hv_not (by simp [h])
    have hvz : v ≠ z := fun h ↦ hv_not (by simp [h])
    have hvw : v ≠ w := fun h ↦ hv_not (by simp [h])
    have hsw : swapVars2 x y z w v = v := by
      simp [swapVars2, Equiv.swap_apply_of_ne_of_ne hvx hvz, Equiv.swap_apply_of_ne_of_ne hvy hvw]
    exact hv_not (hsw ▸ hu)
  have hmt_iff : MtIndepQModels (L := L) (branchingFamily Q Q₁ Q₂) (boxTeam4 x y z w A B C D)
      (.ex x (.ex y (.or (.ofFOFormula φzw) (.ofMtFormula (topFormula z [z, w]))))) ↔
      MtModels (boxTeam4 x y z w A B C D)
        (.ex x (.ex y (.or (.ofFOFormula φzw) (topFormula z [z, w])))) :=
    mtIndepQModels_ofMtFormula_iff _ _
      (.ex x (.ex y (.or (.ofFOFormula φzw) (topFormula z [z, w]))))
  rw [hmt_iff]; constructor
  · rintro ⟨Y₁, hxY₁, hY₁eq, Y₂, hyY₂, hY₂eq, U₁, U₂, ⟨hU₁d, _, hU⟩, hU₁, _⟩
    have hY₁dom : Y₁.dom = {x, y, z, w} := by
      have h1 := congrArg DomTeam.dom hY₁eq; rw [DomTeam.teamEx_dom, DomTeam.teamEx_dom] at h1
      ext u; by_cases hux : u = x
      · subst hux; simp [hxY₁]
      · simpa [hux] using Finset.ext_iff.mp h1 u
    have hY₂dom : Y₂.dom = {x, y, z, w} := by
      have h1 := congrArg DomTeam.dom hY₂eq
      rw [DomTeam.teamEx_dom, DomTeam.teamEx_dom, hY₁dom] at h1
      ext u; by_cases huy : u = y
      · subst huy; simp [hyY₂]
      · simpa [huy] using Finset.ext_iff.mp h1 u
    have hU₁dom : U₁.dom = {x, y, z, w} := hU₁d.trans hY₂dom
    have hU₁_denot : U₁ = φzw.denot (M := M) {x, y, z, w} := by
      have hm := (mtModels_ofFOFormula_iff hφzw_unt (Finset.Subset.trans hφzw_fv
        (hU₁dom ▸ fun u hu ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> simp))
        (hU₁dom ▸ hφzw_bv)).mp hU₁
      rwa [hU₁dom] at hm
    have hY₂ex : (Y₂.teamEx y).teamEx x = ((boxTeam4 x y z w A B C D).teamEx x).teamEx y := by
      rw [hY₂eq, teamEx2_comm, hY₁eq]
    intro g hg
    obtain ⟨a_f, _⟩ := hAne; obtain ⟨b_f, _⟩ := hBne
    let s : V → Option M := mk4 x y z w (a_f 0) (b_f 0) (g 0) (g 1)
    have hsU₁ : s ∈ U₁ := by
      rw [hU₁_denot, FOFormula.mem_denot_iff]
      refine ⟨hasDom_mk4 x y z w (a_f 0) (b_f 0) (g 0) (g 1), ?_⟩
      change φzw.Realize (toTotal (mk4 x y z w (a_f 0) (b_f 0) (g 0) (g 1)))
      exact (realize_relabel_swapVars2 hxy hxz hxw hyz hyw hzw hfv (g 0) (g 1)
        (a_f 0) (b_f 0)).mp ((realize_mk4_pair_congr hxy hxz hxw hyz hyw hzw hfv
          (g 0) (g 1) (g 0) (g 1) (a_f 0) (b_f 0)).mp hg)
    have hsY₂ : s ∈ Y₂ := (hU s).mpr (Or.inl hsU₁)
    have hx4 : x ∈ (boxTeam4 x y z w A B C D).dom := by simp
    have hy4 : y ∈ ((boxTeam4 x y z w A B C D).teamEx x).dom := by simp [hxy.symm]
    let s_zw : V → Option M := mk2 z w (g 0) (g 1)
    have hs_zw_dom : HasDom s_zw ((Y₂.dom.erase y).erase x) := fun v ↦ by
      rw [hY₂dom, hasDom_mk2 z w (g 0) (g 1) v]
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨hxz.symm, hyz.symm, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨hxw.symm, hyw.symm, Or.inr (Or.inr (Or.inr rfl))⟩
      · rintro ⟨hvx, hvy, rfl | rfl | rfl | rfl⟩
        · exact absurd rfl hvx
        · exact absurd rfl hvy
        · exact Or.inl rfl
        · exact Or.inr rfl
    have hmk_upd_s : Function.update (Function.update s_zw x (some (a_f 0))) y (some (b_f 0)) =
        s := funext fun v ↦ by
      by_cases hvw : v = w; · subst hvw; simp [Function.update_of_ne hyw.symm,
        Function.update_of_ne hxw.symm, s, s_zw, mk4, mk2]
      by_cases hvz : v = z; · subst hvz; simp [Function.update_of_ne hyz.symm,
        Function.update_of_ne hxz.symm, s, s_zw, mk4, mk3, mk2, mk1, Function.update_of_ne hvw]
      by_cases hvy : v = y; · subst hvy; simp [s, mk4, mk3, mk2, Function.update_of_ne hvw,
        Function.update_of_ne hvz]
      by_cases hvx : v = x
      · subst hvx; simp [Function.update_of_ne hxy, s, mk4, mk3, mk2, mk1,
          Function.update_of_ne hvw, Function.update_of_ne hvz]
      · simp [Function.update_of_ne hvy, s, s_zw, mk4, mk3, mk2, mk1,
          Function.update_of_ne hvw, hvx, hvz]
    have hs_zw_Y₂ : s_zw ∈ (Y₂.teamEx y).teamEx x := by
      have hxY₂ : x ∈ (Y₂.teamEx y).dom := by rw [DomTeam.teamEx_dom, hY₂dom]; simp [hxy]
      rw [DomTeam.mem_teamEx_iff_of_mem hxY₂]
      refine ⟨by simpa [DomTeam.teamEx_dom] using hs_zw_dom, a_f 0, ?_⟩
      rw [DomTeam.mem_teamEx_iff_of_mem hyY₂]
      refine ⟨fun v ↦ ?_, b_f 0, hmk_upd_s.symm ▸ hsY₂⟩
      rw [hY₂dom, Function.update_apply]; split_ifs with hux
      · subst hux; simp [hxy]
      · rw [hasDom_mk2 z w (g 0) (g 1) v]
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨hyz.symm, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨hyw.symm, Or.inr (Or.inr (Or.inr rfl))⟩
        · rintro ⟨hvy, rfl | rfl | rfl | rfl⟩ <;>
            [exact absurd rfl hux; exact absurd rfl hvy; exact Or.inl rfl; exact Or.inr rfl]
    rw [hY₂ex, DomTeam.mem_teamEx_iff_of_mem hy4] at hs_zw_Y₂
    obtain ⟨_, b', hb'⟩ := hs_zw_Y₂; rw [DomTeam.mem_teamEx_iff_of_mem hx4] at hb'
    obtain ⟨_, a', ha'⟩ := hb'
    obtain ⟨a'', b'', c', d', heq'⟩ := eq_mk4_of_hasDom ((boxTeam4 x y z w A B C D).mem_dom _ ha')
    have hm' := (mk4_mem_boxTeam4_iff hxy hxz hxw hyz hyw hzw).mp (heq' ▸ ha')
    have hmk' := mk4_eval hxy hxz hxw hyz hyw hzw a'' b'' c' d'
    have hmk_zw := mk2_eval hzw (g 0) (g 1)
    have hcg : c' = g 0 := Option.some.inj (by
      have h1 := congrFun heq' z
      rw [Function.update_of_ne hxz.symm, Function.update_of_ne hyz.symm, hmk'.2.2.1] at h1
      exact h1.symm.trans hmk_zw.1)
    have hdg : d' = g 1 := Option.some.inj (by
      have h1 := congrFun heq' w
      rw [Function.update_of_ne hxw.symm, Function.update_of_ne hyw.symm, hmk'.2.2.2] at h1
      exact h1.symm.trans hmk_zw.2)
    rw [mem_tupleProd2_iff, ← hcg, ← hdg]; exact ⟨hm'.2.2.1, hm'.2.2.2⟩
  · intro hR
    let U₁ : DomTeam V M := φzw.denot (M := M) {x, y, z, w}
    let U₂ : DomTeam V M :=
      { dom := {x, y, z, w}
        carrier := { s | HasDom s {x, y, z, w} ∧ ∃ c d : M, s z = some c ∧ s w = some d ∧
          (fun _ : Fin 1 ↦ c) ∈ C ∧ (fun _ : Fin 1 ↦ d) ∈ D }
        mem_dom _ h := h.1 }
    have hUdom : U₁.dom = U₂.dom := rfl
    let Y₂ : DomTeam V M := DomTeam.union U₁ U₂ hUdom
    have hU₁_mod : MtModels U₁ (.ofFOFormula φzw) :=
      (mtModels_ofFOFormula_iff hφzw_unt (Finset.Subset.trans hφzw_fv
        fun u hu ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> simp [U₁]) hφzw_bv).mpr rfl
    have hU₂_mod : MtModels U₂ (topFormula (L := L) z [z, w]) := by
      rw [mtModels_topFormula_iff]; right
      have hw2 : w ∈ U₂.dom := by simp [U₂]
      have hz2 : z ∈ (U₂.teamEx w).dom := by rw [DomTeam.teamEx_dom]; simp [U₂, hzw]
      have hU₂d : U₂.dom = {x, y, z, w} := rfl
      have hsd : U₂.dom \ ([z, w] : List V).toFinset = {x, y} :=
        hU₂d ▸ sdiff_four_zw hxz hxw hyz hyw
      have hew : (U₂.dom.erase w).erase z = {x, y} := hU₂d ▸ erase_four_wz hxz hxw hyz hyw
      have hdt : (U₂.teamExList [z, w]).dom = {x, y} := by rw [DomTeam.teamExList_dom_eq, hsd]
      refine DomTeam.ext (by rw [hdt, hsd, DomTeam.full_dom]) fun s ↦ ?_
      rw [DomTeam.teamExList_cons, DomTeam.teamExList_cons, DomTeam.teamExList_nil,
        DomTeam.mem_teamEx_iff_of_mem hz2, DomTeam.mem_full_iff, hsd, DomTeam.teamEx_dom, hew]
      refine ⟨fun ⟨hds, _⟩ ↦ hds, fun hds ↦ ?_⟩
      obtain ⟨c_f, hc⟩ := hCne; obtain ⟨d_f, hd⟩ := hDne
      refine ⟨hds, c_f 0, ?_⟩
      rw [DomTeam.mem_teamEx_iff_of_mem hw2]
      refine ⟨?_, d_f 0, ?_, c_f 0, d_f 0, ?_, ?_, ?_, ?_⟩
      · intro v; by_cases hvz : v = z; · subst hvz; simp [U₂, hzw]
        by_cases hvw : v = w
        · subst hvw
          have hsnone : s v = none :=
            Option.not_isSome_iff_eq_none.mp (mt (hds v).mp (by simp [hxw.symm, hyw.symm]))
          rw [Function.update_of_ne hvz, hsnone]; simp [U₂]
        · simp [U₂, hds v, hvz, hvw]
      · intro v; by_cases hvw : v = w; · subst hvw; simp
        by_cases hvz : v = z; · subst hvz; simp [hvw]
        simp [hds v, hvz, hvw]
      · rw [Function.update_of_ne hzw, Function.update_self]
      · rw [Function.update_self]
      · convert hc
      · convert hd
    let Y₁ := boxTeam4 x y z w Set.univ B C D
    have hY₁_ex : Y₁.teamEx x = (boxTeam4 x y z w A B C D).teamEx x := by
      refine DomTeam.ext (by simp [Y₁]) fun s ↦ ?_
      rw [DomTeam.mem_teamEx_iff_of_mem (by simp [Y₁] : x ∈ Y₁.dom),
        DomTeam.mem_teamEx_iff_of_mem (by simp : x ∈ (boxTeam4 x y z w A B C D).dom)]
      simp only [Y₁, boxTeam4_dom, mem_boxTeam4_iff]
      constructor
      · rintro ⟨hds, _, ha'⟩; obtain ⟨a₀_f, ha₀⟩ := hAne
        refine ⟨hds, a₀_f 0, ?_, ?_, ?_, ?_, ?_⟩
        · intro v; by_cases hvx : v = x
          · subst hvx; simp
          · simpa [Function.update_of_ne hvx] using ha'.1 v
        · intro a ha_eq; rw [Function.update_self] at ha_eq; cases Option.some.inj ha_eq
          convert ha₀
        · intro b hb_eq; exact ha'.2.2.1 b (by rw [Function.update_of_ne hxy.symm] at hb_eq ⊢
                                               exact hb_eq)
        · intro c hc_eq; exact ha'.2.2.2.1 c (by rw [Function.update_of_ne hxz.symm] at hc_eq ⊢
                                                 exact hc_eq)
        · intro d hd_eq; exact ha'.2.2.2.2 d (by rw [Function.update_of_ne hxw.symm] at hd_eq ⊢
                                                 exact hd_eq)
      · rintro ⟨hds, a', ha'⟩
        exact ⟨hds, a', ha'.1, fun _ _ ↦ trivial, ha'.2.2.1, ha'.2.2.2.1, ha'.2.2.2.2⟩
    have hU₁_sub_U₂ : U₁ ⊆ U₂ := ⟨rfl, fun s hs ↦ by
      have hds : HasDom s {x, y, z, w} := (FOFormula.mem_denot_iff.mp hs).1
      obtain ⟨a, b, c, d, rfl⟩ := eq_mk4_of_hasDom hds
      have hmk := mk4_eval hxy hxz hxw hyz hyw hzw a b c d
      have hr : φ.Realize (toTotal (mk4 x y z w c d c d)) :=
        (realize_mk4_pair_congr hxy hxz hxw hyz hyw hzw hfv c d a b c d).mp
          ((realize_relabel_swapVars2 hxy hxz hxw hyz hyw hzw hfv c d a b).mpr
            (FOFormula.mem_denot_iff.mp hs).2)
      have hcd := hR (show ![c, d] ∈ _ from hr)
      rw [mem_tupleProd2_iff] at hcd
      exact ⟨hds, c, d, hmk.2.2.1, hmk.2.2.2, hcd.1, hcd.2⟩⟩
    have hY₂_eq_U₂ : Y₂ = U₂ := DomTeam.ext rfl fun s ↦
      ⟨fun hs ↦ hs.elim (fun h ↦ hU₁_sub_U₂.2 s h) id, fun hs ↦ Or.inr hs⟩
    have hy₂ : y ∈ Y₂.dom := by rw [hY₂_eq_U₂]; simp [U₂]
    have hY₂_ex : Y₂.teamEx y = Y₁.teamEx y := by
      rw [hY₂_eq_U₂]; refine DomTeam.ext (by simp [U₂, Y₁]) fun s ↦ ?_
      rw [DomTeam.mem_teamEx_iff_of_mem (by simp [U₂] : y ∈ U₂.dom),
        DomTeam.mem_teamEx_iff_of_mem (by simp [Y₁] : y ∈ Y₁.dom)]
      constructor
      · rintro ⟨hds, b', hb'⟩; obtain ⟨b₀_f, hb₀⟩ := hBne
        obtain ⟨c, d, hcz, hdw, hc, hd⟩ := hb'.2
        refine ⟨hds, b₀_f 0, ?_, fun _ _ ↦ trivial, ?_, ?_, ?_⟩
        · intro v; by_cases hvy : v = y
          · subst hvy; simp
          · simpa [Function.update_of_ne hvy] using hb'.1 v
        · intro b hb_eq; rw [Function.update_self] at hb_eq; cases Option.some.inj hb_eq
          convert hb₀
        · intro c' hc'; rw [Function.update_of_ne hyz.symm] at hcz hc'
          rw [hcz] at hc'; cases Option.some.inj hc'; exact hc
        · intro d' hd'; rw [Function.update_of_ne hyw.symm] at hdw hd'
          rw [hdw] at hd'; cases Option.some.inj hd'; exact hd
      · rintro ⟨hds, b', hb'⟩
        obtain ⟨a, b'', c, d, heq⟩ := eq_mk4_of_hasDom hb'.1
        have hm := (mk4_mem_boxTeam4_iff hxy hxz hxw hyz hyw hzw).mp (heq ▸ hb')
        have hmk := mk4_eval hxy hxz hxw hyz hyw hzw a b'' c d
        exact ⟨hds, b', hb'.1, c, d, by rw [heq]; exact hmk.2.2.1,
          by rw [heq]; exact hmk.2.2.2, hm.2.2.1, hm.2.2.2⟩
    exact ⟨Y₁, by simp [Y₁], hY₁_ex, Y₂, hy₂, hY₂_ex,
      U₁, U₂, DomTeam.isUnion_union hUdom, hU₁_mod, hU₂_mod⟩

/-- Repaired Proposition `\label{branchingformula}` (`quantifiers_by_teams_arxiv.tex`,
lines 1008–1031): for quantifiers `Q₁, Q₂` with `∅ ∉ Q₁_M, Q₂_M`, pairwise distinct variables
`x, y, z, w`, and an untangled first-order formula `φ` with `fv(φ) ⊆ {x, y}` and `bv(φ)` disjoint
from `{x, y, z, w}`:
`M, {ε} ⊨_mt Br(Q₁, Q₂) x y φ` iff
`M, {ε} ⊨_mt Q₁ x Q₂ y Q₁ z Q₂ w (x ⊥ y ∧ xy ⊥ z ∧ xyz ⊥ w ∧ (φ(x,y) ⩟ ⊤_{xyzw}) ∧`
`∃ x ∃ y (φ(z,w) ⩣ ⊤_{zw}))`. -/
theorem mtIndepQModels_branching_iff [L.Structure M] [Nonempty M] [DecidableEq V]
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    {Q₁ Q₂ : GeneralizedQuantifier.{v} 1}
    (hQ₁ : ¬ Q₁.mem M ∅) (hQ₂ : ¬ Q₂.mem M ∅)
    {x y z w : V} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    {φ : FOFormula L V} (hfv : φ.fv ⊆ {x, y})
    (hunt : φ.Untangled) (hbv : Disjoint {x, y, z, w} φ.bv) :
    MtIndepQModels (L := L) (branchingFamily Q Q₁ Q₂) (DomTeam.singletonEmpty : DomTeam V M)
      (.gq (.inr 2) ![x, y] (.ofFOFormula φ)) ↔
    MtIndepQModels (L := L) (branchingFamily Q Q₁ Q₂) (DomTeam.singletonEmpty : DomTeam V M)
      (.gq (.inr 0) ![x] (.gq (.inr 1) ![y] (.gq (.inr 0) ![z] (.gq (.inr 1) ![w]
        (.extAnd (.indep [] [x] [y])
          (.extAnd (.indep [] [x, y] [z])
            (.extAnd (.indep [] [x, y, z] [w])
              (.extAnd (.and (.ofFOFormula φ) (.ofMtFormula (topFormula x [x, y, z, w])))
                (.ex x (.ex y (.or (.ofFOFormula (φ.relabel (swapVars2 x y z w)))
                  (.ofMtFormula (topFormula z [z, w]))))))))))))) := by
  let R : Set (Fin 2 → M) :=
    { g : Fin 2 → M | φ.Realize (toTotal (mk4 x y z w (g 0) (g 1) (g 0) (g 1))) }
  have hinj : Function.Injective (![x, y] : Fin 2 → V) := fun i j h ↦ by
    cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => rfl | succ j' => rw [Fin.eq_zero j'] at h; exact absurd h hxy
    | succ i' => rw [Fin.eq_zero i'] at h; cases j using Fin.cases with
      | zero => exact absurd h.symm hxy | succ j' => rw [Fin.eq_zero i', Fin.eq_zero j']
  have hdisj_φ : Disjoint ({x, y} : Finset V) φ.bv :=
    hbv.mono_left fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
  have hlhs : MtIndepQModels (L := L) (branchingFamily Q Q₁ Q₂)
      (DomTeam.singletonEmpty : DomTeam V M) (.gq (.inr 2) ![x, y] (.ofFOFormula φ)) ↔
      (GQ.branching Q₁ Q₂).mem M R := by
    change MtIndepQModels (L := L) (branchingFamily Q Q₁ Q₂)
      (DomTeam.singletonEmpty : DomTeam V M)
      (.ofMtQFormula (.gq (.inr 2) ![x, y] (.ofMtFormula (.ofFOFormula φ)))) ↔ _
    rw [mtIndepQModels_ofMtQFormula_iff]
    change (∃ Y : DomTeam V M,
      (∀ j : Fin 2, (![x, y] : Fin 2 → V) j ∈ Y.dom) ∧
      Y.teamGQ (GQ.branching Q₁ Q₂) ![x, y] =
        (DomTeam.singletonEmpty : DomTeam V M).teamExList (tupleList ![x, y]) ∧
      MtQModels (branchingFamily Q Q₁ Q₂) Y (.ofMtFormula (.ofFOFormula φ))) ↔ _
    have hupd_pair : ∀ (g : Fin 2 → M),
        updateTupleOpt (fun _ : V ↦ (none : Option M)) ![x, y] g = mk2 x y (g 0) (g 1) := by
      intro g; funext v
      by_cases hvy : v = y
      · subst hvy; have h1 := updateTuple_apply_of_inj (fun _ : V ↦ (none : Option M)) hinj
          (fun i ↦ some (g i)) 1
        exact h1.trans (by simp [mk2])
      · by_cases hvx : v = x
        · subst hvx; have h0 := updateTuple_apply_of_inj (fun _ : V ↦ (none : Option M)) hinj
            (fun i ↦ some (g i)) 0
          exact h0.trans (by rw [mk2, Function.update_of_ne hvy, mk1,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h])
        · have hnm : v ∉ tupleFinset (![x, y] : Fin 2 → V) := by simp [hvx, hvy]
          change updateTuple (fun _ : V ↦ (none : Option M)) ![x, y] (fun i ↦ some (g i)) v = _
          rw [updateTuple_apply_of_notMem _ _ hnm, mk2,
            Function.update_of_ne hvy, mk1, ite_eq_right_iff.mpr fun h ↦ absurd h hvx]
    have hfib_eq : ∀ Y : DomTeam V M, Y = φ.denot (M := M) {x, y} →
        ∀ hxyY : ∀ j : Fin 2, (![x, y] : Fin 2 → V) j ∈ Y.dom,
        Y.fiberTuple ![x, y] (fun _ ↦ none) = R := fun Y hYden hxyY ↦ by
      ext g
      have hds : HasDom (fun _ : V ↦ (none : Option M)) (Y.dom \ tupleFinset ![x, y]) := by
        rw [hYden, FOFormula.denot_dom, tupleFinset_two, Finset.sdiff_self]; intro v; simp
      rw [DomTeam.mem_fiberTuple_iff_of_inj hinj hxyY hds, hYden, FOFormula.mem_denot_iff]
      have hreal : φ.Realize (toTotal (mk2 x y (g 0) (g 1))) ↔
          φ.Realize (toTotal (mk4 x y z w (g 0) (g 1) (g 0) (g 1))) :=
        FOFormula.realize_congr fun v hv ↦ by
          have h1 := mk4_toTotal hxy hxz hxw hyz hyw hzw (g 0) (g 1) (g 0) (g 1)
          have h2 := mk2_eval hxy (g 0) (g 1)
          rcases Finset.mem_insert.mp (hfv hv) with rfl | hv'
          · rw [toTotal_apply_eq_of_eq_some h2.1, h1.1]
          · rw [Finset.mem_singleton.mp hv', toTotal_apply_eq_of_eq_some h2.2, h1.2.1]
      rw [hupd_pair g]
      exact ⟨fun ⟨_, hr⟩ ↦ hreal.mp hr, fun hr ↦ ⟨hasDom_mk2 x y _ _, hreal.mpr hr⟩⟩
    constructor
    · rintro ⟨Y, hxyY, hYeq, hY⟩
      rw [mtQModels_ofMtFormula_iff] at hY
      have hYdom : Y.dom = {x, y} := by
        have hsd : Y.dom \ {x, y} = ∅ := by
          have h1 := congrArg DomTeam.dom hYeq
          rw [DomTeam.teamGQ_dom, tupleFinset_two] at h1; simpa using h1
        ext u; constructor
        · intro hu; by_contra hnot
          have : u ∈ Y.dom \ {x, y} := Finset.mem_sdiff.mpr ⟨hu, hnot⟩
          rw [hsd] at this; exact Finset.notMem_empty u this
        · intro hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> [exact hxyY 0; exact hxyY 1]
      have hYden : Y = φ.denot (M := M) {x, y} := by
        have hm := (mtModels_ofFOFormula_iff hunt (hYdom ▸ hfv) (hYdom ▸ hdisj_φ)).mp hY
        rwa [hYdom] at hm
      have hm0 : (fun _ : V ↦ (none : Option M)) ∈ Y.teamGQ (GQ.branching Q₁ Q₂) ![x, y] := by
        rw [hYeq, tupleList_two, DomTeam.teamExList_cons, DomTeam.teamExList_cons,
          DomTeam.teamExList_nil, DomTeam.teamEx_of_notMem (by simp),
          DomTeam.teamEx_of_notMem (by simp)]
        exact rfl
      rw [← hfib_eq Y hYden hxyY]
      exact ((DomTeam.mem_teamGQ_iff (GQ.branching Q₁ Q₂) ![x, y] Y).mp hm0).2
    · intro hR
      let Y := φ.denot (M := M) {x, y}
      have hxyY : ∀ j : Fin 2, (![x, y] : Fin 2 → V) j ∈ Y.dom := fun j ↦ by
        cases j using Fin.cases with
        | zero => simp [Y] | succ j' => rw [Fin.eq_zero j']; simp [Y]
      have hY_mod : MtQModels (branchingFamily Q Q₁ Q₂) Y (.ofMtFormula (.ofFOFormula φ)) := by
        rw [mtQModels_ofMtFormula_iff]
        exact (mtModels_ofFOFormula_iff hunt
          (by simpa [Y] using hfv) (by simpa [Y] using hdisj_φ)).mpr rfl
      refine ⟨Y, hxyY, ?_, hY_mod⟩
      refine DomTeam.ext (by simp [Y, tupleFinset_two, tupleList_two]) fun s ↦ ?_
      change s ∈ Y.teamGQ (GQ.branching Q₁ Q₂) ![x, y] ↔ _
      rw [DomTeam.mem_teamGQ_iff, tupleFinset_two]
      have hsd : Y.dom \ {x, y} = ∅ := by simp [Y]
      rw [hsd, tupleList_two, DomTeam.teamExList_cons, DomTeam.teamExList_cons,
        DomTeam.teamExList_nil, DomTeam.teamEx_of_notMem (by simp),
        DomTeam.teamEx_of_notMem (by simp), DomTeam.mem_singletonEmpty_iff]
      exact ⟨fun ⟨hds, _⟩ ↦ funext fun v ↦
          Option.not_isSome_iff_eq_none.mp (mt (hds v).mp (by simp)),
        fun h ↦ h ▸ ⟨fun v ↦ by simp, by rwa [hfib_eq Y rfl hxyY]⟩⟩
  rw [hlhs]; constructor
  · rintro ⟨S₁, S₁', S₂, S₂', hS₁, hS₁', hS₂, hS₂', hsub₁, hsub₂⟩
    obtain ⟨Y₁, Y₂, Y₃, hxY₁, hY₁eq, hyY₂, hY₂eq, hzY₃, hY₃eq, hwY₄, hY₄eq,
        hci₁, hci₂, hci₃⟩ :=
      boxTeam4_witness hQ₁ hQ₂ hxy hxz hxw hyz hyw hzw hS₁ hS₂ hS₁' hS₂'
    have h1ne := nonempty_of_not_mem_empty hQ₁ hS₁
    have h2ne := nonempty_of_not_mem_empty hQ₂ hS₂
    have h1'ne := nonempty_of_not_mem_empty hQ₁ hS₁'
    have h2'ne := nonempty_of_not_mem_empty hQ₂ hS₂'
    exact ⟨Y₁, hxY₁, hY₁eq, Y₂, hyY₂, hY₂eq, Y₃, hzY₃, hY₃eq, boxTeam4 x y z w S₁ S₂ S₁' S₂',
      hwY₄, hY₄eq, hci₁, hci₂, hci₃,
      (boxTeam4_and_top_iff hxy hxz hxw hyz hyw hzw hfv h1'ne h2'ne).mpr hsub₁,
      (boxTeam4_ex_or_top_iff hxy hxz hxw hyz hyw hzw hfv hunt hbv h1ne h2ne h1'ne h2'ne).mpr
        hsub₂⟩
  · rintro ⟨Y₁, hxY₁, hY₁eq, Y₂, hyY₂, hY₂eq, Y₃, hzY₃, hY₃eq, Y₄, hwY₄, hY₄eq,
        hci₁, hci₂, hci₃, hand, hex⟩
    obtain ⟨A, C, B, D, hA, hB, hC, hD, hY₄_eq⟩ :=
      boxTeam4_models_branching_indep hQ₁ hQ₂ hxy hxz hxw hyz hyw hzw
        hxY₁ hY₁eq hyY₂ hY₂eq hzY₃ hY₃eq hwY₄ hY₄eq hci₁ hci₂ hci₃
    rw [hY₄_eq] at hand hex
    have hAne := nonempty_of_not_mem_empty hQ₁ hA; have hBne := nonempty_of_not_mem_empty hQ₂ hB
    have hCne := nonempty_of_not_mem_empty hQ₁ hC; have hDne := nonempty_of_not_mem_empty hQ₂ hD
    exact ⟨A, C, B, D, hA, hC, hB, hD,
      (boxTeam4_and_top_iff hxy hxz hxw hyz hyw hzw hfv hCne hDne).mp hand,
      (boxTeam4_ex_or_top_iff hxy hxz hxw hyz hyw hzw hfv hunt hbv hAne hBne hCne hDne).mp hex⟩

end

end BranchingFormula

end Papers.arxiv_2404_17295
