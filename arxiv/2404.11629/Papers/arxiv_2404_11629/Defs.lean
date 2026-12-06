module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Zhou, "Rules and Algorithms for
   Objective Construction of Fuzzy Sets", arXiv:2404.11629 (v1),
   https://arxiv.org/abs/2404.11629. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.CompositionalInference
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions, Superstructure Rules, and Binary Sequences for Objective Fuzzy Set Construction

Core definitions and structural identities for `arXiv:2404.11629v1` (*Rules and Algorithms for
Objective Construction of Fuzzy Sets* by Lei Zhou), built on canonical `unitInterval`-valued fuzzy
sets `U → unitInterval` and `FuzzySet.LFuzzySet unitInterval U`:

1. **Scalar cardinality**: `scalarCard` summing membership degrees over a finite universe.
2. **Superstructure and construction rules (Rules 1–4)**: set-extensional `Superstructure X`,
   `superstructureRank`, `superstructureMem`, `constructFuzzySet`, `powerSetFuzzySet`, Rule 4
   product characterizations (`powerSetFuzzySet_eq_one_iff`, `superstructureMem_set_eq_one_iff`),
   and the fuzzy ZFC pairing, power-set, union, and classical `{0, 1}` consistency identities.
3. **Nested-brace iteration and binary sequences (Rules 5–6)**: `expTwoSubOne`, `logTwoAddOne`,
   `nestedBraceMem`, `BinarySeq`, and the scalar-cardinality series `cardSeries`.

## Main declarations

- `Papers.arxiv_2404_11629.scalarCard`: scalar cardinality $\mathrm{card}(\tilde{A})$.
- `Papers.arxiv_2404_11629.Superstructure`: set-extensional hereditarily finite superstructure
  $S(X)$ over $X$.
- `Papers.arxiv_2404_11629.superstructureMem`, `Papers.arxiv_2404_11629.powerSetFuzzySet`:
  recursive superstructure and power-set fuzzy membership rules.
- `Papers.arxiv_2404_11629.nestedBraceMem`: forward/backward exponential-logarithmic iteration
  $u_k(t)$ indexed by $k \in \mathbb{Z}$.
- `Papers.arxiv_2404_11629.BinarySeq`, `Papers.arxiv_2404_11629.cardSeries`: binary sequences
  $\mathbf{a} = (a_{m^*}, a_{m^*+1}, \dots)$ with $m^* \le 0$, $a_{m^*} = a_0 = 1$, and their
  scalar-cardinality series $G_{\mathbf{a}}(t)$.

## Source correspondence

- Section 1 (`arXiv:2404.11629v1`, eqs. (2)–(3)): `scalarCard`, `Superstructure`,
  `superstructureRank`.
- Section 2 (`arXiv:2404.11629v1`, eqs. (4)–(7), Rules 1–4): `superstructureMem`,
  `constructFuzzySet`, `powerSetFuzzySet`, `powerSetFuzzySet_eq_one_iff`,
  `superstructureMem_set_eq_one_iff`, `fuzzy_pairing_axiom`, `fuzzy_power_set_axiom`,
  `fuzzy_union_axiom`, `fuzzy_union_axiom_iff`, `superstructure_union_axiom`,
  `superstructureMem_eq_one_of_all_one`, `superstructureMem_set_eq_zero_of_mem_zero`.
- Section 3 (`arXiv:2404.11629v1`, eqs. (18)–(23), Rules 5–6): `expTwoSubOne`, `logTwoAddOne`,
  `nestedBraceMem`, `BinarySeq`, `cardSeries`.

## Formalization Notes

None in definitions; see `README.md#formalization-notes` for minor notation notes in Section 3.
-/

public section

namespace Papers.arxiv_2404_11629

open unitInterval

section ScalarCardinality

variable {U : Type*}

/-- The scalar cardinality $\mathrm{card}(\tilde{A}) = \sum_{x \in U} \mu_{\tilde{A}}(x)$ of a
unit-interval fuzzy set $\tilde{A} : U \to [0, 1]$ on a finite universe `U`. -/
@[expose] def scalarCard [Fintype U] (A : U → I) : ℝ :=
  ∑ x : U, (A x : ℝ)

/-- Definitional unfolding of `scalarCard`. -/
lemma scalarCard_def [Fintype U] (A : U → I) :
    scalarCard A = ∑ x : U, (A x : ℝ) := rfl

/-- Scalar cardinality of an `LFuzzySet unitInterval U` via `fuzzySetOrderIsoLFuzzySet`. -/
@[expose] noncomputable def scalarCardLFuzzy [Fintype U] (μ : FuzzySet.LFuzzySet I U) : ℝ :=
  scalarCard ((fuzzySetOrderIsoLFuzzySet U).symm μ)

/-- Definitional unfolding of `scalarCardLFuzzy`. -/
lemma scalarCardLFuzzy_def [Fintype U] (μ : FuzzySet.LFuzzySet I U) :
    scalarCardLFuzzy μ = scalarCard ((fuzzySetOrderIsoLFuzzySet U).symm μ) := rfl

/-- Scalar cardinality is nonnegative. -/
theorem scalarCard_nonneg [Fintype U] (A : U → I) : 0 ≤ scalarCard A :=
  Finset.sum_nonneg fun x _ ↦ (A x).2.1

/-- Scalar cardinality is bounded above by the cardinality of the universe `U`. -/
theorem scalarCard_le_card [Fintype U] (A : U → I) :
    scalarCard A ≤ (Fintype.card U : ℝ) := by
  calc
    scalarCard A = ∑ x : U, (A x : ℝ) := rfl
    _ ≤ ∑ _x : U, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ (A x).2.2
    _ = (Fintype.card U : ℝ) := by simp

/-- The empty fuzzy set `⊥` has scalar cardinality `0`. -/
@[simp] theorem scalarCard_bot [Fintype U] : scalarCard (⊥ : U → I) = 0 := by
  simp [scalarCard_def]

/-- The universal fuzzy set `⊤` has scalar cardinality equal to `Fintype.card U`. -/
@[simp] theorem scalarCard_top [Fintype U] :
    scalarCard (⊤ : U → I) = (Fintype.card U : ℝ) := by
  simp [scalarCard_def]

/-- The scalar cardinality of a crisp indicator fuzzy set `crispFuzzySet s` equals `s.card`. -/
theorem scalarCard_crispFuzzySet [Fintype U] (s : Finset U) :
    scalarCard (crispFuzzySet (s : Set U)) = (s.card : ℝ) := by
  classical
  have hsum : (∑ x : U, (crispFuzzySet (s : Set U) x : ℝ)) =
      ∑ x : U, if x ∈ s then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [crispFuzzySet_apply, Finset.mem_coe]
    split_ifs <;> simp
  rw [scalarCard_def, hsum, Finset.sum_boole]
  simp

end ScalarCardinality

section SuperstructureRules

private inductive SuperstructureRaw (X : Type*) : Type _ where
  | atom : X → SuperstructureRaw X
  | set : List (SuperstructureRaw X) → SuperstructureRaw X

mutual
private def rawRank {X : Type*} : SuperstructureRaw X → ℕ
  | .atom _ => 0
  | .set l => rawRankList l + 1

private def rawRankList {X : Type*} : List (SuperstructureRaw X) → ℕ
  | [] => 0
  | y :: ys => max (rawRank y) (rawRankList ys)
end

private lemma rawRank_le_rawRankList_of_mem {X : Type*} {y : SuperstructureRaw X} :
    ∀ {l : List (SuperstructureRaw X)}, y ∈ l → rawRank y ≤ rawRankList l
  | [], h => by cases h
  | z :: zs, h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact le_max_left _ _
      · exact le_trans (rawRank_le_rawRankList_of_mem h) (le_max_right _ _)

private def rawEquiv {X : Type*} : SuperstructureRaw X → SuperstructureRaw X → Prop
  | .atom x, .atom y => x = y
  | .set l₁, .set l₂ =>
      (∀ a : {z // z ∈ l₁}, ∃ b ∈ l₂, rawEquiv a.1 b) ∧
      (∀ b ∈ l₂, ∃ a : {z // z ∈ l₁}, rawEquiv a.1 b)
  | _, _ => False
termination_by x => sizeOf x
decreasing_by
  all_goals
    have hmem := List.sizeOf_lt_of_mem a.2
    simp only [SuperstructureRaw.set.sizeOf_spec]
    omega

private lemma rawEquiv_refl {X : Type*} : ∀ a : SuperstructureRaw X, rawEquiv a a
  | .atom _ => by simp [rawEquiv]
  | .set l => by
      simp only [rawEquiv]
      exact ⟨fun a ↦ ⟨a.1, a.2, rawEquiv_refl a.1⟩, fun b hb ↦ ⟨⟨b, hb⟩, rawEquiv_refl b⟩⟩
termination_by a => sizeOf a
decreasing_by
  · have hmem := List.sizeOf_lt_of_mem a.2
    simp only [SuperstructureRaw.set.sizeOf_spec]
    omega
  · have hmem := List.sizeOf_lt_of_mem hb
    simp only [SuperstructureRaw.set.sizeOf_spec]
    omega

private lemma rawEquiv_symm {X : Type*} :
    ∀ {a b : SuperstructureRaw X}, rawEquiv a b → rawEquiv b a
  | .atom _, .atom _, h => by
      simp only [rawEquiv] at h ⊢
      exact h.symm
  | .set l₁, .set l₂, h => by
      simp only [rawEquiv] at h ⊢
      exact ⟨fun b ↦ let ⟨a, hab⟩ := h.2 b.1 b.2; ⟨a.1, a.2, rawEquiv_symm hab⟩,
        fun a ha ↦ let ⟨b, hb, hab⟩ := h.1 ⟨a, ha⟩; ⟨⟨b, hb⟩, rawEquiv_symm hab⟩⟩
  | .atom _, .set _, h => by simp [rawEquiv] at h
  | .set _, .atom _, h => by simp [rawEquiv] at h
termination_by a => sizeOf a
decreasing_by
  · have hmem := List.sizeOf_lt_of_mem a.2
    simp only [SuperstructureRaw.set.sizeOf_spec]
    omega
  · have hmem := List.sizeOf_lt_of_mem ha
    simp only [SuperstructureRaw.set.sizeOf_spec]
    omega

private lemma rawEquiv_trans {X : Type*} :
    ∀ {a b c : SuperstructureRaw X}, rawEquiv a b → rawEquiv b c → rawEquiv a c
  | .atom _, .atom _, .atom _, h1, h2 => by
      simp only [rawEquiv] at h1 h2 ⊢
      exact h1.trans h2
  | .set l₁, .set l₂, .set l₃, h1, h2 => by
      simp only [rawEquiv] at h1 h2 ⊢
      exact ⟨fun a ↦
          let ⟨b, hb, hab⟩ := h1.1 a
          let ⟨c, hc, hbc⟩ := h2.1 ⟨b, hb⟩
          ⟨c, hc, rawEquiv_trans hab hbc⟩,
        fun c hc ↦
          let ⟨b, hbc⟩ := h2.2 c hc
          let ⟨a, hab⟩ := h1.2 b.1 b.2
          ⟨a, rawEquiv_trans hab hbc⟩⟩
  | .atom _, .atom _, .set _, _, h2 => by simp [rawEquiv] at h2
  | .atom _, .set _, _, h1, _ => by simp [rawEquiv] at h1
  | .set _, .atom _, _, h1, _ => by simp [rawEquiv] at h1
  | .set _, .set _, .atom _, _, h2 => by simp [rawEquiv] at h2
termination_by a => sizeOf a
decreasing_by
  all_goals
    have hmem := List.sizeOf_lt_of_mem a.2
    simp only [SuperstructureRaw.set.sizeOf_spec]
    omega

private lemma rawRankList_le_of_forall {X : Type*} {l₁ l₂ : List (SuperstructureRaw X)}
    (h : ∀ a ∈ l₁, ∃ b ∈ l₂, rawRank a = rawRank b) :
    rawRankList l₁ ≤ rawRankList l₂ := by
  induction l₁ with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
      obtain ⟨b, hb, hxb⟩ := h x (List.mem_cons_self ..)
      exact max_le (hxb ▸ rawRank_le_rawRankList_of_mem hb)
        (ih fun a ha ↦ h a (List.mem_cons_of_mem _ ha))

private lemma rawRank_eq_of_rawEquiv {X : Type*} :
    ∀ {a b : SuperstructureRaw X}, rawEquiv a b → rawRank a = rawRank b
  | .atom _, .atom _, _ => rfl
  | .set l₁, .set l₂, h => by
      simp only [rawEquiv] at h
      have h12 : rawRankList l₁ ≤ rawRankList l₂ :=
        rawRankList_le_of_forall fun a ha ↦
          let ⟨b, hb, hab⟩ := h.1 ⟨a, ha⟩
          ⟨b, hb, rawRank_eq_of_rawEquiv hab⟩
      have h21 : rawRankList l₂ ≤ rawRankList l₁ :=
        rawRankList_le_of_forall fun b hb ↦
          let ⟨a, hab⟩ := h.2 b hb
          ⟨a.1, a.2, (rawRank_eq_of_rawEquiv hab).symm⟩
      simp only [rawRank]
      omega
  | .atom _, .set _, h => by simp [rawEquiv] at h
  | .set _, .atom _, h => by simp [rawEquiv] at h
termination_by a => sizeOf a
decreasing_by
  · have hmem := List.sizeOf_lt_of_mem ha
    simp only [SuperstructureRaw.set.sizeOf_spec]
    omega
  · have hmem := List.sizeOf_lt_of_mem a.2
    simp only [SuperstructureRaw.set.sizeOf_spec]
    omega

private def rawSetoid (X : Type*) : Setoid (SuperstructureRaw X) where
  r := rawEquiv
  iseqv := ⟨rawEquiv_refl, rawEquiv_symm, rawEquiv_trans⟩

/-- Hereditarily finite sets in the superstructure $S(X) = \bigcup_{j=0}^\infty S_j(X)$ over a
universe `X` of atoms (`atom x` lies in $S_0(X)$, and `set s` represents a finite collection of
lower-rank superstructure elements modulo hereditary set extensionality). -/
def Superstructure (X : Type*) : Type _ :=
  Quotient (rawSetoid X)

private def mkRaw {X : Type*} : SuperstructureRaw X → Superstructure X :=
  Quotient.mk (rawSetoid X)

private noncomputable def outRaw {X : Type*} : Superstructure X → SuperstructureRaw X :=
  Quotient.out (s := rawSetoid X)

private lemma mkRaw_outRaw {X : Type*} (y : Superstructure X) : mkRaw (outRaw y) = y :=
  Quotient.out_eq (s := rawSetoid X) y

private lemma mkRaw_eq_iff {X : Type*} {a b : SuperstructureRaw X} :
    mkRaw a = mkRaw b ↔ rawEquiv a b :=
  Quotient.eq (r := rawSetoid X)

private lemma mkRaw_ind {X : Type*} {P : Superstructure X → Prop}
    (h : ∀ a : SuperstructureRaw X, P (mkRaw a)) : ∀ y : Superstructure X, P y :=
  Quotient.ind h

/-- Embed an atom `x : X` into stage $S_0(X)$ of `Superstructure X`. -/
def Superstructure.atom {X : Type*} (x : X) : Superstructure X :=
  mkRaw (.atom x)

/-- Form a hereditarily finite set $\{z \mid z \in s\}$ in `Superstructure X` from a `Finset`. -/
noncomputable def Superstructure.set {X : Type*} (s : Finset (Superstructure X)) :
    Superstructure X :=
  mkRaw (.set (s.toList.map outRaw))

private noncomputable def rawUnpack {X : Type*} :
    SuperstructureRaw X → X ⊕ Finset (Superstructure X)
  | .atom x => Sum.inl x
  | .set l => by
      classical
      exact Sum.inr (l.map mkRaw).toFinset

private lemma rawUnpack_eq_of_rawEquiv {X : Type*} :
    ∀ {a b : SuperstructureRaw X}, rawEquiv a b → rawUnpack a = rawUnpack b
  | .atom _, .atom _, h => by
      simp only [rawEquiv] at h
      simp only [rawUnpack, h]
  | .set l₁, .set l₂, h => by
      classical
      simp only [rawEquiv] at h
      simp only [rawUnpack, Sum.inr.injEq]
      ext z
      simp only [List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨b, hb, hab⟩ := h.1 ⟨a, ha⟩
        exact ⟨b, hb, (mkRaw_eq_iff.mpr hab).symm⟩
      · rintro ⟨b, hb, rfl⟩
        obtain ⟨a, hab⟩ := h.2 b hb
        exact ⟨a.1, a.2, mkRaw_eq_iff.mpr hab⟩
  | .atom _, .set _, h => by simp [rawEquiv] at h
  | .set _, .atom _, h => by simp [rawEquiv] at h

private noncomputable def Superstructure.unpack {X : Type*} :
    Superstructure X → X ⊕ Finset (Superstructure X) :=
  Quotient.lift (s := rawSetoid X) rawUnpack fun _ _ h ↦ rawUnpack_eq_of_rawEquiv h

private lemma unpack_atom {X : Type*} (x : X) :
    Superstructure.unpack (.atom x) = Sum.inl x := rfl

private lemma unpack_set {X : Type*} (s : Finset (Superstructure X)) :
    Superstructure.unpack (.set s) = Sum.inr s := by
  classical
  change rawUnpack (.set (s.toList.map outRaw)) = Sum.inr s
  simp only [rawUnpack, Sum.inr.injEq]
  ext z
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
    simpa [mkRaw_outRaw] using hy
  · intro hz
    exact ⟨outRaw z, ⟨z, hz, rfl⟩, mkRaw_outRaw z⟩

private lemma unpack_injective {X : Type*} :
    Function.Injective (Superstructure.unpack (X := X)) := by
  classical
  intro y₁ y₂ h
  induction y₁ using mkRaw_ind with
  | h a =>
    induction y₂ using mkRaw_ind with
    | h b =>
      rw [mkRaw_eq_iff]
      cases a with
      | atom x₁ =>
        cases b with
        | atom x₂ =>
          change rawUnpack (.atom x₁) = rawUnpack (.atom x₂) at h
          simp only [rawUnpack, Sum.inl.injEq] at h
          simp only [rawEquiv, h]
        | set l₂ =>
          change rawUnpack (.atom x₁) = rawUnpack (.set l₂) at h
          simp only [rawUnpack] at h
          cases h
      | set l₁ =>
        cases b with
        | atom x₂ =>
          change rawUnpack (.set l₁) = rawUnpack (.atom x₂) at h
          simp only [rawUnpack] at h
          cases h
        | set l₂ =>
          change rawUnpack (.set l₁) = rawUnpack (.set l₂) at h
          simp only [rawUnpack, Sum.inr.injEq] at h
          simp only [rawEquiv]
          constructor
          · intro a
            have ha_mem : mkRaw a.1 ∈ (l₁.map mkRaw).toFinset := by
              rw [List.mem_toFinset, List.mem_map]
              exact ⟨a.1, a.2, rfl⟩
            have ha_mem' : mkRaw a.1 ∈ (l₂.map mkRaw).toFinset := by
              convert ha_mem using 1
              exact h.symm
            rw [List.mem_toFinset, List.mem_map] at ha_mem'
            obtain ⟨b, hb, hab⟩ := ha_mem'
            exact ⟨b, hb, mkRaw_eq_iff.mp hab.symm⟩
          · intro b hb
            have hb_mem : mkRaw b ∈ (l₂.map mkRaw).toFinset := by
              rw [List.mem_toFinset, List.mem_map]
              exact ⟨b, hb, rfl⟩
            have hb_mem' : mkRaw b ∈ (l₁.map mkRaw).toFinset := by
              convert hb_mem using 1
            rw [List.mem_toFinset, List.mem_map] at hb_mem'
            obtain ⟨a, ha, hab⟩ := hb_mem'
            exact ⟨⟨a, ha⟩, mkRaw_eq_iff.mp hab⟩

/-- Atoms are injective in `Superstructure X`. -/
theorem Superstructure.atom_injective {X : Type*} :
    Function.Injective (Superstructure.atom (X := X)) := by
  intro x₁ x₂ h
  have h' := congrArg (Superstructure.unpack (X := X)) h
  simpa [unpack_atom] using h'

/-- `Superstructure.atom` equality reduces to equality in `X`. -/
@[simp] theorem Superstructure.atom_eq_iff {X : Type*} (x₁ x₂ : X) :
    Superstructure.atom x₁ = Superstructure.atom x₂ ↔ x₁ = x₂ :=
  Superstructure.atom_injective.eq_iff

/-- Sets are injective modulo `Finset` extensionality in `Superstructure X`. -/
theorem Superstructure.set_injective {X : Type*} :
    Function.Injective (Superstructure.set (X := X)) := by
  intro s₁ s₂ h
  have h' := congrArg (Superstructure.unpack (X := X)) h
  simpa [unpack_set] using h'

/-- `Superstructure.set` equality reduces to `Finset` equality. -/
@[simp] theorem Superstructure.set_eq_iff {X : Type*} (s₁ s₂ : Finset (Superstructure X)) :
    Superstructure.set s₁ = Superstructure.set s₂ ↔ s₁ = s₂ :=
  Superstructure.set_injective.eq_iff

/-- An atom is never equal to a set in `Superstructure X`. -/
@[simp] theorem Superstructure.atom_ne_set {X : Type*} (x : X)
    (s : Finset (Superstructure X)) :
    Superstructure.atom x ≠ Superstructure.set s := by
  intro h
  have h' := congrArg (Superstructure.unpack (X := X)) h
  simp [unpack_atom, unpack_set] at h'

/-- A set is never equal to an atom in `Superstructure X`. -/
@[simp] theorem Superstructure.set_ne_atom {X : Type*} (s : Finset (Superstructure X))
    (x : X) :
    Superstructure.set s ≠ Superstructure.atom x :=
  (Superstructure.atom_ne_set x s).symm

/-- Set membership $z \in y$ in `Superstructure X` ($y$ is a set containing $z$). -/
def Superstructure.mem {X : Type*} (z y : Superstructure X) : Prop :=
  ∃ s : Finset (Superstructure X), y = .set s ∧ z ∈ s

instance {X : Type*} : Membership (Superstructure X) (Superstructure X) where
  mem y z := Superstructure.mem z y

/-- Membership in `Superstructure.set s` coincides with membership in `s`. -/
@[simp] theorem Superstructure.mem_set_iff {X : Type*} (z : Superstructure X)
    (s : Finset (Superstructure X)) :
    z ∈ Superstructure.set s ↔ z ∈ s := by
  change (∃ s' : Finset (Superstructure X), Superstructure.set s = .set s' ∧ z ∈ s') ↔ z ∈ s
  constructor
  · rintro ⟨s', hs', hz⟩
    rw [Superstructure.set_eq_iff] at hs'
    rwa [hs']
  · intro hz
    exact ⟨s, rfl, hz⟩

/-- Atoms have no set members in `Superstructure X`. -/
@[simp] theorem Superstructure.not_mem_atom {X : Type*} (z : Superstructure X) (x : X) :
    z ∉ Superstructure.atom x := by
  rintro ⟨s, hs, _⟩
  exact Superstructure.atom_ne_set x s hs

/-- Set extensionality in `Superstructure X`: two sets are equal iff they have the same elements.
-/
theorem Superstructure.set_ext {X : Type*} {s₁ s₂ : Finset (Superstructure X)} :
    Superstructure.set s₁ = Superstructure.set s₂ ↔
      ∀ z : Superstructure X, z ∈ Superstructure.set s₁ ↔ z ∈ Superstructure.set s₂ := by
  simp only [Superstructure.set_eq_iff, Superstructure.mem_set_iff, Finset.ext_iff]

/-- Cumulative stage rank $j$ such that $y \in S_j(X)$, where $S_0(X) = X$ and
$S_{j+1}(X) = S_j(X) \cup \mathcal{P}(S_j(X))$. -/
def superstructureRank {X : Type*} : Superstructure X → ℕ :=
  Quotient.lift (s := rawSetoid X) rawRank fun _ _ h ↦ rawRank_eq_of_rawEquiv h

/-- Definitional unfolding of `superstructureRank` on an atom. -/
@[simp] lemma superstructureRank_atom {X : Type*} (x : X) :
    superstructureRank (Superstructure.atom x) = 0 := by
  change rawRank (.atom x) = 0
  rfl

private lemma rawRankList_map_out_le {X : Type*} {s : Finset (Superstructure X)} :
    ∀ {l : List (Superstructure X)}, (∀ z ∈ l, z ∈ s) →
      rawRankList (l.map outRaw) ≤ s.sup superstructureRank := by
  intro l hl
  induction l with
  | nil => exact Nat.zero_le _
  | cons z zs ih =>
      have hz : rawRank (outRaw z) = superstructureRank z := by
        change superstructureRank (mkRaw (outRaw z)) = superstructureRank z
        rw [mkRaw_outRaw]
      simp only [List.map_cons, rawRankList]
      refine max_le ?_ (ih fun w hw ↦ hl w (List.mem_cons_of_mem _ hw))
      rw [hz]
      exact Finset.le_sup (hl z (List.mem_cons_self ..))

/-- Stage rank of a set `Superstructure.set s`. -/
@[simp] lemma superstructureRank_set {X : Type*} (s : Finset (Superstructure X)) :
    superstructureRank (Superstructure.set s) = s.sup superstructureRank + 1 := by
  change rawRankList (s.toList.map outRaw) + 1 = s.sup superstructureRank + 1
  congr 1
  apply le_antisymm
  · exact rawRankList_map_out_le fun z hz ↦ Finset.mem_toList.mp hz
  · refine Finset.sup_le fun z hz ↦ ?_
    have hmem : outRaw z ∈ s.toList.map outRaw :=
      List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz, rfl⟩
    have hz_eq : superstructureRank z = rawRank (outRaw z) := by
      change superstructureRank z = superstructureRank (mkRaw (outRaw z))
      rw [mkRaw_outRaw]
    rw [hz_eq]
    exact rawRank_le_rawRankList_of_mem hmem

private lemma superstructureRank_lt_of_unpack_inr {X : Type*} {y : Superstructure X}
    {s : Finset (Superstructure X)} (hy : Superstructure.unpack y = Sum.inr s)
    {z : Superstructure X} (hz : z ∈ s) :
    superstructureRank z < superstructureRank y := by
  have hy_eq : y = .set s := unpack_injective (hy.trans (unpack_set s).symm)
  subst hy_eq
  rw [superstructureRank_set]
  exact Nat.lt_succ_of_le (Finset.le_sup hz)

/-- Well-founded structural induction principle on `Superstructure X`. -/
@[elab_as_elim]
theorem Superstructure.induction {X : Type*} {P : Superstructure X → Prop}
    (atom : ∀ x, P (.atom x))
    (set : ∀ s : Finset (Superstructure X), (∀ z ∈ s, P z) → P (.set s)) :
    ∀ y, P y := by
  intro y
  induction h : superstructureRank y using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    cases hu : Superstructure.unpack y with
    | inl x =>
      have hy : y = .atom x := unpack_injective (hu.trans (unpack_atom x).symm)
      subst hy
      exact atom x
    | inr s =>
      have hy : y = .set s := unpack_injective (hu.trans (unpack_set s).symm)
      subst hy
      refine set s fun z hz ↦ ih (superstructureRank z) ?_ z rfl
      rw [← h]
      exact superstructureRank_lt_of_unpack_inr hu hz

/-- Predicate asserting that `y : Superstructure X` belongs to stage $S_j(X)$ of the
superstructure over `X`. -/
@[expose] def InSuperstructureStage {X : Type*} (j : ℕ) (y : Superstructure X) : Prop :=
  superstructureRank y ≤ j

/-- Definitional unfolding of `InSuperstructureStage`. -/
@[simp] lemma inSuperstructureStage_iff {X : Type*} (j : ℕ) (y : Superstructure X) :
    InSuperstructureStage j y ↔ superstructureRank y ≤ j := Iff.rfl

/-- Every element of `Superstructure X` lies in some finite stage $S_j(X)$. -/
theorem exists_inSuperstructureStage {X : Type*} (y : Superstructure X) :
    ∃ j : ℕ, InSuperstructureStage j y :=
  ⟨superstructureRank y, le_rfl⟩

/-- The elementary membership transformation $t \mapsto 2^t - 1$ on $\mathbb{R}$. -/
@[expose] noncomputable def expTwoSubOne (t : ℝ) : ℝ :=
  (2 : ℝ) ^ t - 1

/-- Definitional unfolding of `expTwoSubOne`. -/
lemma expTwoSubOne_def (t : ℝ) : expTwoSubOne t = (2 : ℝ) ^ t - 1 := rfl

/-- `expTwoSubOne 0 = 0`. -/
@[simp] lemma expTwoSubOne_zero : expTwoSubOne 0 = 0 := by
  simp [expTwoSubOne_def]

/-- `expTwoSubOne 1 = 1`. -/
@[simp] lemma expTwoSubOne_one : expTwoSubOne 1 = 1 := by
  norm_num [expTwoSubOne_def]

/-- `expTwoSubOne` maps `[0, 1]` into `[0, 1]`. -/
lemma expTwoSubOne_mem_unitInterval {t : ℝ} (ht : t ∈ I) :
    expTwoSubOne t ∈ I := by
  refine ⟨?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ t :=
      Real.one_le_rpow (by norm_num) ht.1
    linarith [expTwoSubOne_def t]
  · have h2 : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.2
    norm_num at h2
    linarith [expTwoSubOne_def t]

/-- `expTwoSubOne` as an endomap on `unitInterval`. -/
@[expose] noncomputable def expTwoSubOneI (t : I) : I :=
  ⟨expTwoSubOne (t : ℝ), expTwoSubOne_mem_unitInterval t.2⟩

/-- Real coercion of `expTwoSubOneI`. -/
@[simp] lemma coe_expTwoSubOneI (t : I) :
    (expTwoSubOneI t : ℝ) = expTwoSubOne (t : ℝ) := rfl

/-- Recursive superstructure membership degree $\mu^*(y) \in [0, 1]$ induced by a fuzzy set
$\tilde{A} : X \to [0, 1]$ via Rules 2, 3, and 4:
- $\mu^*(\mathrm{atom}(x)) = \mu_{\tilde{A}}(x)$ (Rule 2);
- $\mu^*(\mathrm{set}(s)) = \prod_{z \in s} \left(2^{\mu^*(z)} - 1\right)$ (Rules 3 and 4). -/
noncomputable def superstructureMem {X : Type*} (A : X → I) (y : Superstructure X) : I :=
  match _h : Superstructure.unpack y with
  | Sum.inl x => A x
  | Sum.inr s =>
      let f : {z : Superstructure X // z ∈ s} → I := fun z ↦
        expTwoSubOneI (superstructureMem A z.1)
      ⟨∏ z ∈ s.attach, (f z : ℝ),
        ⟨Finset.prod_nonneg fun z _ ↦ (f z).2.1,
         Finset.prod_le_one₀ (fun z _ ↦ (f z).2.1) (fun z _ ↦ (f z).2.2)⟩⟩
termination_by superstructureRank y
decreasing_by
  exact superstructureRank_lt_of_unpack_inr _h z.2

/-- Rule 2: on an atom `x : X`, `superstructureMem A (.atom x)` equals `A x`. -/
@[simp] lemma superstructureMem_atom {X : Type*} (A : X → I) (x : X) :
    superstructureMem A (.atom x) = A x := by
  rw [superstructureMem]
  split
  · rename_i x' hx
    rw [unpack_atom, Sum.inl.injEq] at hx
    subst hx
    rfl
  · rename_i s hs
    rw [unpack_atom] at hs
    cases hs

/-- Rule 4: on a set `s : Finset (Superstructure X)`, the real membership value of
`superstructureMem A (.set s)` is $\prod_{z \in s} (2^{\mu^*(z)} - 1)$. -/
@[simp] theorem coe_superstructureMem_set {X : Type*} (A : X → I)
    (s : Finset (Superstructure X)) :
    (superstructureMem A (.set s) : ℝ) =
      ∏ z ∈ s, ((2 : ℝ) ^ (superstructureMem A z : ℝ) - 1) := by
  rw [superstructureMem]
  split
  · rename_i x hx
    rw [unpack_set] at hx
    cases hx
  · rename_i s' hs'
    rw [unpack_set, Sum.inr.injEq] at hs'
    subst hs'
    simp only [coe_expTwoSubOneI, expTwoSubOne_def]
    exact Finset.prod_attach s fun z ↦ (2 : ℝ) ^ (superstructureMem A z : ℝ) - 1

/-- Rule 3: the empty set in `Superstructure X` always has membership degree `1`. -/
@[simp] theorem superstructureMem_empty {X : Type*} (A : X → I) :
    superstructureMem A (.set ∅) = 1 := by
  ext
  simp

/-- Constructing a new fuzzy set $\tilde{B} : Y \to [0, 1]$ from $\tilde{A} : X \to [0, 1]$ on
any universe `Y` embedded into the superstructure $S(X)$ (Rule 1). -/
@[expose] noncomputable def constructFuzzySet {X Y : Type*} (A : X → I)
    (embed : Y → Superstructure X) : Y → I :=
  fun y ↦ superstructureMem A (embed y)

/-- Pointwise evaluation of `constructFuzzySet`. -/
@[simp] lemma constructFuzzySet_apply {X Y : Type*} (A : X → I)
    (embed : Y → Superstructure X) (y : Y) :
    constructFuzzySet A embed y = superstructureMem A (embed y) := rfl

/-- The fuzzy set $\tilde{B}$ induced on the power set $\mathcal{P}(X)$ (`Finset X`) of a
universe `X` by Rules 3 and 4:
$\mu_{\tilde{B}}(s) = \prod_{x \in s} (2^{\mu_{\tilde{A}}(x)} - 1)$. -/
@[expose] noncomputable def powerSetFuzzySet (X : Type*) (A : X → I) : Finset X → I :=
  fun s ↦
    ⟨∏ x ∈ s, (expTwoSubOneI (A x) : ℝ),
      ⟨Finset.prod_nonneg fun x _ ↦ (expTwoSubOneI (A x)).2.1,
       Finset.prod_le_one₀ (fun x _ ↦ (expTwoSubOneI (A x)).2.1)
         (fun x _ ↦ (expTwoSubOneI (A x)).2.2)⟩⟩

/-- Pointwise real value of `powerSetFuzzySet X A s`. -/
@[simp] theorem coe_powerSetFuzzySet_apply {X : Type*} (A : X → I) (s : Finset X) :
    (powerSetFuzzySet X A s : ℝ) = ∏ x ∈ s, ((2 : ℝ) ^ (A x : ℝ) - 1) := by
  simp [powerSetFuzzySet, expTwoSubOne_def]

/-- On `∅`, `powerSetFuzzySet X A ∅ = 1` (Rule 3). -/
@[simp] theorem powerSetFuzzySet_empty {X : Type*} (A : X → I) :
    powerSetFuzzySet X A ∅ = 1 := by
  ext; simp

private lemma prod_expTwoSubOne_eq_one_iff {ι : Type*} (s : Finset ι) (f : ι → I) :
    (∏ y ∈ s, ((2 : ℝ) ^ (f y : ℝ) - 1)) = 1 ↔ ∀ y ∈ s, f y = 1 := by
  have hmem : ∀ y ∈ s, ((2 : ℝ) ^ (f y : ℝ) - 1) ∈ I := fun y _ ↦
    expTwoSubOne_mem_unitInterval (f y).2
  constructor
  · intro hprod y hy
    have hy1 : (2 : ℝ) ^ (f y : ℝ) - 1 = 1 := by
      classical
      have hsplit := Finset.mul_prod_erase s (fun z ↦ (2 : ℝ) ^ (f z : ℝ) - 1) hy
      rw [hprod] at hsplit
      have hrem_nonneg : 0 ≤ ∏ z ∈ s.erase y, ((2 : ℝ) ^ (f z : ℝ) - 1) :=
        Finset.prod_nonneg fun z hz ↦ (hmem z (Finset.mem_of_mem_erase hz)).1
      have hrem_le : ∏ z ∈ s.erase y, ((2 : ℝ) ^ (f z : ℝ) - 1) ≤ 1 :=
        Finset.prod_le_one₀ (fun z hz ↦ (hmem z (Finset.mem_of_mem_erase hz)).1)
          (fun z hz ↦ (hmem z (Finset.mem_of_mem_erase hz)).2)
      have hy_nonneg : 0 ≤ (2 : ℝ) ^ (f y : ℝ) - 1 := (hmem y hy).1
      have hy_le : (2 : ℝ) ^ (f y : ℝ) - 1 ≤ 1 := (hmem y hy).2
      nlinarith
    have h2 : (2 : ℝ) ^ (f y : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by linarith
    have hcoe : (f y : ℝ) = 1 :=
      (Real.strictMono_rpow_of_base_gt_one (by norm_num)).injective h2
    exact Subtype.ext hcoe
  · intro hall
    refine Finset.prod_eq_one fun y hy ↦ ?_
    simp [hall y hy]
    norm_num

/-- Product characterization for Rule 4 (`arXiv:2404.11629v1`, Section 2, line 217):
$\mu_{\tilde{A}}(x) = \prod_{y \in x} (2^{\mu_{\tilde{B}}(y)} - 1) = 1$ if and only if
$\mu_{\tilde{B}}(y) = 1$ for every $y \in x$. -/
theorem powerSetFuzzySet_eq_one_iff {U : Type*} (B : U → I) (x : Finset U) :
    powerSetFuzzySet U B x = 1 ↔ ∀ y ∈ x, B y = 1 := by
  rw [← Subtype.coe_inj, Set.Icc.coe_one, coe_powerSetFuzzySet_apply]
  exact prod_expTwoSubOne_eq_one_iff x B

/-- Superstructure product characterization for Rule 4:
$\mu^*(s) = 1$ if and only if $\mu^*(y) = 1$ for every $y \in s$. -/
theorem superstructureMem_set_eq_one_iff {U : Type*} (C : U → I)
    (s : Finset (Superstructure U)) :
    superstructureMem C (.set s) = 1 ↔ ∀ y ∈ s, superstructureMem C y = 1 := by
  rw [← Subtype.coe_inj, Set.Icc.coe_one, coe_superstructureMem_set]
  exact prod_expTwoSubOne_eq_one_iff s (superstructureMem C)

/-- Fuzzy Axiom of Pairing (eq. (4)): if $\mu_{\tilde{A}}(x) = 1$ for all $x \in X$ and
$\mu_{\tilde{B}}(y) = 1$ for all $y \in Y$, then the induced membership degrees at $X$ and $Y$
both equal `1`. -/
theorem fuzzy_pairing_axiom {X Y : Type*} [Fintype X] [Fintype Y]
    {A : X → I} {B : Y → I} (hA : ∀ x, A x = 1) (hB : ∀ y, B y = 1) :
    powerSetFuzzySet X A Finset.univ = 1 ∧ powerSetFuzzySet Y B Finset.univ = 1 := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩ <;>
  · simp only [coe_powerSetFuzzySet_apply, hA, hB, Set.Icc.coe_one, Real.rpow_one,
      Finset.prod_const, Finset.card_univ]
    norm_num

/-- Fuzzy Axiom of Power Set (eq. (6)): if $\mu_{\tilde{A}}(x) = 1$ for all $x \in X$, then
$\mu_{\tilde{B}}(y) = 1$ for every $y \in \mathcal{P}(X)$. -/
theorem fuzzy_power_set_axiom {X : Type*} {A : X → I} (hA : ∀ x, A x = 1)
    (y : Finset X) : powerSetFuzzySet X A y = 1 := by
  ext
  simp only [coe_powerSetFuzzySet_apply, hA, Set.Icc.coe_one, Real.rpow_one, Finset.prod_const]
  norm_num

/-- Fuzzy Axiom of Union, equivalence form (eq. (5) and Section 2): for a family `X` of sets
with union $Y = \bigcup X$ (`X.biUnion id`), $\mu_{\tilde{A}}(x) = 1$ for all $x \in X$ (where
$\tilde{A}$ is derived from $\tilde{B}$ via Rule 4) if and only if $\mu_{\tilde{B}}(y) = 1$ for
every $y \in Y$. -/
theorem fuzzy_union_axiom_iff {U : Type*} [DecidableEq U] (X : Finset (Finset U)) (B : U → I) :
    (∀ x ∈ X, powerSetFuzzySet U B x = 1) ↔ ∀ y ∈ X.biUnion id, B y = 1 := by
  simp only [powerSetFuzzySet_eq_one_iff, Finset.mem_biUnion, id_eq]
  exact ⟨fun h y ⟨x, hx, hy⟩ ↦ h x hx y hy, fun h x hx y hy ↦ h y ⟨x, hx, hy⟩⟩

/-- Fuzzy Axiom of Union (eq. (5)): given a family `X` of sets with union $Y = \bigcup X$
(`X.biUnion id`), a fuzzy set $\tilde{A}$ on `X` compatible with $\tilde{B}$ on $Y$ via Rule 4,
and $\mu_{\tilde{A}}(x) = 1$ for every $x \in X$, we have $\mu_{\tilde{B}}(y) = 1$ for every
$y \in Y$. -/
theorem fuzzy_union_axiom {U : Type*} [DecidableEq U] (X : Finset (Finset U))
    {A : Finset U → I} {B : U → I}
    (hRule : ∀ x ∈ X, A x = powerSetFuzzySet U B x)
    (hA : ∀ x ∈ X, A x = 1) :
    ∀ y ∈ X.biUnion id, B y = 1 := by
  refine (fuzzy_union_axiom_iff X B).mp fun x hx ↦ ?_
  rw [← hRule x hx]
  exact hA x hx

/-- Superstructure form of the Fuzzy Axiom of Union (eq. (5)): for a finite family `X` of sets
in `Superstructure U` with union $Y = \bigcup X$, if $\mu^*(x) = 1$ for every $x \in X$, then
$\mu^*(y) = 1$ for every $y \in Y$. -/
theorem superstructure_union_axiom {U : Type*} (C : U → I)
    (X : Finset (Finset (Superstructure U)))
    (hA : ∀ x ∈ X, superstructureMem C (.set x) = 1) :
    ∀ y ∈ ⋃ x ∈ X, (x : Set (Superstructure U)), superstructureMem C y = 1 := by
  intro y hy
  simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at hy
  obtain ⟨x, hx, hyx⟩ := hy
  exact (superstructureMem_set_eq_one_iff C x).mp (hA x hx) y hyx

/-- Classical set consistency (Section 2): if every atom in `X` has membership `1`, then every
element in `Superstructure X` has membership `1`. -/
theorem superstructureMem_eq_one_of_all_one {X : Type*} {A : X → I} (hA : ∀ x, A x = 1) :
    ∀ y : Superstructure X, superstructureMem A y = 1 := by
  intro y
  induction y using Superstructure.induction with
  | atom x => simp [hA x]
  | set s ih =>
      exact (superstructureMem_set_eq_one_iff A s).mpr ih

/-- Classical set consistency (Section 2): if a set `s` in `Superstructure X` contains an element
`z` with membership `0`, then `superstructureMem A (.set s) = 0`. -/
theorem superstructureMem_set_eq_zero_of_mem_zero {X : Type*} (A : X → I)
    {s : Finset (Superstructure X)} {z : Superstructure X}
    (hz : z ∈ s) (hz0 : superstructureMem A z = 0) :
    superstructureMem A (.set s) = 0 := by
  ext
  rw [coe_superstructureMem_set]
  refine Finset.prod_eq_zero hz ?_
  simp [hz0]

end SuperstructureRules

section NestedBracesAndBinarySeq

/-- The inverse elementary membership transformation $t \mapsto \log_2(t + 1)$ on $\mathbb{R}$. -/
@[expose] noncomputable def logTwoAddOne (t : ℝ) : ℝ :=
  Real.logb 2 (t + 1)

/-- Definitional unfolding of `logTwoAddOne`. -/
lemma logTwoAddOne_def (t : ℝ) : logTwoAddOne t = Real.logb 2 (t + 1) := rfl

/-- `logTwoAddOne 0 = 0`. -/
@[simp] lemma logTwoAddOne_zero : logTwoAddOne 0 = 0 := by
  simp [logTwoAddOne_def]

/-- `logTwoAddOne 1 = 1`. -/
@[simp] lemma logTwoAddOne_one : logTwoAddOne 1 = 1 := by
  rw [logTwoAddOne_def]
  norm_num

/-- `logTwoAddOne` is a left inverse to `expTwoSubOne` on all of $\mathbb{R}$. -/
@[simp] theorem logTwoAddOne_expTwoSubOne (t : ℝ) :
    logTwoAddOne (expTwoSubOne t) = t := by
  rw [logTwoAddOne_def, expTwoSubOne_def, sub_add_cancel]
  exact Real.logb_rpow (by norm_num) (by norm_num)

/-- `expTwoSubOne` is a left inverse to `logTwoAddOne` whenever `t > -1`. -/
@[simp] theorem expTwoSubOne_logTwoAddOne {t : ℝ} (ht : -1 < t) :
    expTwoSubOne (logTwoAddOne t) = t := by
  rw [expTwoSubOne_def, logTwoAddOne_def, Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
  ring

/-- `logTwoAddOne` maps `[0, 1]` into `[0, 1]`. -/
lemma logTwoAddOne_mem_unitInterval {t : ℝ} (ht : t ∈ I) :
    logTwoAddOne t ∈ I := by
  refine ⟨?_, ?_⟩
  · rw [logTwoAddOne_def]
    exact Real.logb_nonneg (by norm_num) (by linarith [ht.1])
  · rw [logTwoAddOne_def, Real.logb_le_iff_le_rpow (by norm_num) (by linarith [ht.1])]
    norm_num
    linarith [ht.2]

/-- Integer-indexed nested-brace membership iteration $u_k(t)$ (eqs. (20)–(21), Rule 6):
- $u_0(t) = t$;
- $u_{k+1}(t) = 2^{u_k(t)} - 1$ for $k \ge 0$ (and in fact all $k \in \mathbb{Z}$);
- $u_{k-1}(t) = \log_2(u_k(t) + 1)$ for $k \le 0$ (and in fact all $k \in \mathbb{Z}$). -/
@[expose] noncomputable def nestedBraceMem : ℤ → ℝ → ℝ
  | (n : ℕ), t => expTwoSubOne^[n] t
  | Int.negSucc n, t => logTwoAddOne^[n + 1] t

/-- At $k = 0$, $u_0(t) = t$. -/
@[simp] lemma nestedBraceMem_zero (t : ℝ) : nestedBraceMem 0 t = t := rfl

/-- At $k = 1$, $u_1(t) = 2^t - 1$. -/
@[simp] lemma nestedBraceMem_one (t : ℝ) : nestedBraceMem 1 t = expTwoSubOne t := rfl

/-- At $k = -1$, $u_{-1}(t) = \log_2(t + 1)$. -/
@[simp] lemma nestedBraceMem_neg_one (t : ℝ) : nestedBraceMem (-1) t = logTwoAddOne t := rfl

/-- For nonnegative $n : \mathbb{N}$, `nestedBraceMem n t = expTwoSubOne^[n] t`. -/
lemma nestedBraceMem_natCast (n : ℕ) (t : ℝ) :
    nestedBraceMem (n : ℤ) t = expTwoSubOne^[n] t := rfl

/-- For `Int.negSucc n`, `nestedBraceMem (Int.negSucc n) t = logTwoAddOne^[n + 1] t`. -/
lemma nestedBraceMem_negSucc (n : ℕ) (t : ℝ) :
    nestedBraceMem (Int.negSucc n) t = logTwoAddOne^[n + 1] t := rfl

/-- A binary sequence $\mathbf{a} = (a_{m^*}, a_{m^*+1}, \dots)$ with $m^* \le 0$,
$a_{m^*} = 1$, $a_0 = 1$, and $a_k \in \{0, 1\}$ for all $k \ge m^*$ (eq. (18)). -/
@[ext]
structure BinarySeq where
  /-- Starting index $m^* \le 0$ of the sequence. -/
  mStar : ℤ
  /-- Proof that $m^* \le 0$. -/
  mStar_le_zero : mStar ≤ 0
  /-- Indicator coefficient $a_k \in \{\mathrm{false}, \mathrm{true}\}$ for $k \in \mathbb{Z}$. -/
  coeff : ℤ → Bool
  /-- The leading coefficient at $m^*$ is $1$: $a_{m^*} = 1$. -/
  coeff_mStar : coeff mStar = true
  /-- The anchor coefficient at $0$ is $1$: $a_0 = 1$. -/
  coeff_zero : coeff 0 = true
  /-- All entries strictly before $m^*$ vanish: $a_k = 0$ for $k < m^*$. -/
  coeff_of_lt : ∀ {k : ℤ}, k < mStar → coeff k = false

/-- The canonical trivial binary sequence $\mathbf{a} = (|)$ having $m^* = 0$ and $a_0 = 1$ as its
sole nonzero entry. -/
@[expose] def BinarySeq.trivial : BinarySeq where
  mStar := 0
  mStar_le_zero := le_rfl
  coeff k := decide (k = 0)
  coeff_mStar := rfl
  coeff_zero := rfl
  coeff_of_lt hk := by simp [ne_of_lt hk]

/-- A binary sequence is finite if only finitely many indices have `coeff k = true`. -/
@[expose] def BinarySeq.IsFinite (a : BinarySeq) : Prop :=
  Set.Finite {k : ℤ | a.coeff k = true}

/-- Definitional unfolding of `BinarySeq.IsFinite`. -/
lemma BinarySeq.isFinite_iff (a : BinarySeq) :
    a.IsFinite ↔ Set.Finite {k : ℤ | a.coeff k = true} := by rfl

/-- `BinarySeq.trivial` is finite. -/
theorem BinarySeq.isFinite_trivial : BinarySeq.trivial.IsFinite := by
  rw [BinarySeq.isFinite_iff]
  have hsub : {k : ℤ | BinarySeq.trivial.coeff k = true} ⊆ ({0} : Set ℤ) := by
    intro k hk
    simp only [Set.mem_ofPred_eq, BinarySeq.trivial, decide_eq_true_eq] at hk
    exact hk
  exact (Set.finite_singleton 0).subset hsub

/-- The scalar-cardinality series $G_{\mathbf{a}}(t) = \sum_{k=m^*}^\infty a_k u_k(t)$
associated to a binary sequence $\mathbf{a}$ and $t \in \mathbb{R}$ (eq. (23)). -/
@[expose] noncomputable def cardSeries (a : BinarySeq) (t : ℝ) : ℝ :=
  ∑' k : ℤ, if a.coeff k then nestedBraceMem k t else 0

/-- Definitional unfolding of `cardSeries`. -/
lemma cardSeries_def (a : BinarySeq) (t : ℝ) :
    cardSeries a t = ∑' k : ℤ, if a.coeff k then nestedBraceMem k t else 0 := rfl

/-- For the trivial binary sequence $\mathbf{a} = (|)$, $G_{(|)}(t) = t$ for all $t \in \mathbb{R}$.
-/
@[simp] theorem cardSeries_trivial (t : ℝ) :
    cardSeries BinarySeq.trivial t = t := by
  rw [cardSeries_def, tsum_eq_single (0 : ℤ)]
  · simp [BinarySeq.trivial]
  · intro k hk
    simp [BinarySeq.trivial, hk]

end NestedBracesAndBinarySeq

end Papers.arxiv_2404_11629
