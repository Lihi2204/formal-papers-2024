module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Piotr Koszmider,
   "Products of C*-algebras that do not embed into the Calkin algebra", arXiv:2412.11191,
   https://arxiv.org/abs/2412.11191, DOI: https://doi.org/10.4064/fm250516-22-9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.GroupTheory.Perm.Basic

/-!
# The Cohen Forcing Poset and Symmetric Conditions

This module formalizes the combinatorial Cohen forcing poset and symmetric conditions from
Section 2.5 ("The Cohen model") of Damian Głodkowski and Piotr Koszmider,
*Products of C*-algebras that do not embed into the Calkin algebra* (`arXiv:2412.11191`), under
standard Lean axioms:

1. **Cohen forcing conditions and permutation lifts**: `CohenCond I` (finite partial functions
   `p : dom(p) → {0, 1}` ordered by reverse inclusion `q ≤ p ↔ q ⊇ p`) and the induced
   automorphism `permLiftCond σ` ($\sigma^{\mathbb{P}}$) for any permutation `σ : Equiv.Perm I`.
2. **Symmetric conditions**: `IsSymmetricCond σ S₁ S₂ p`
   ($\sigma^{\mathbb{P}}(p \upharpoonright S_1) = p \upharpoonright S_2$), symmetry swap
   `IsSymmetricCond.symm`, and symmetric extension
   `exists_symmetric_extension`.
-/

public section

open Set

namespace Papers.arxiv_2412_11191

/-! ### 1. Cohen Forcing Conditions and Permutation Lift $\sigma^{\mathbb{P}}$ -/

section CohenConditions

universe u

/-- A finite Cohen forcing condition $p : \mathrm{dom}(p) \to \{0, 1\}$ on an index type `I`,
represented by its finite single-valued graph `graph : Finset (I × Bool)`. -/
@[ext]
structure CohenCond (I : Type u) where
  /-- Finite set of `(index, bit)` pairs belonging to the partial function `p`. -/
  graph : Finset (I × Bool)
  /-- Single-valuedness (functionality) of `graph`. -/
  singleVal : ∀ a ∈ graph, ∀ b ∈ graph, a.1 = b.1 → a.2 = b.2

namespace CohenCond

variable {I : Type u}

/-- The finite domain $\mathrm{dom}(p)$ of a Cohen condition `p`. -/
noncomputable def dom (p : CohenCond I) : Finset I := by
  classical exact p.graph.image Prod.fst

theorem mem_dom_iff {p : CohenCond I} {α : I} :
    α ∈ p.dom ↔ ∃ b : Bool, (α, b) ∈ p.graph := by
  classical
  simp [dom]

/-- Restriction $p \upharpoonright S$ of a Cohen condition `p` to a subset `S : Set I`. -/
noncomputable def restrict (p : CohenCond I) (S : Set I) : CohenCond I where
  graph := by classical exact p.graph.filter (fun x ↦ x.1 ∈ S)
  singleVal := by
    classical
    intro a ha b hb hab
    exact p.singleVal a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab

@[simp]
theorem mem_restrict_graph {p : CohenCond I} {S : Set I} {x : I × Bool} :
    x ∈ (p.restrict S).graph ↔ x ∈ p.graph ∧ x.1 ∈ S := by
  classical
  simp [restrict]

/-- Reverse-extension ordering on `CohenCond I`: `q ≤ p` iff `q ⊇ p` (`p.graph ⊆ q.graph`). -/
instance instPartialOrder : PartialOrder (CohenCond I) where
  le q p := p.graph ⊆ q.graph
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ hrq hqp := Finset.Subset.trans hqp hrq
  le_antisymm _ _ hqp hpq := CohenCond.ext (Finset.Subset.antisymm hpq hqp)

theorem le_def {p q : CohenCond I} : (q ≤ p) ↔ p.graph ⊆ q.graph := Iff.rfl

theorem dom_subset_of_le {p q : CohenCond I} (hqp : q ≤ p) : p.dom ⊆ q.dom := by
  intro α hα
  obtain ⟨b, hb⟩ := mem_dom_iff.mp hα
  exact mem_dom_iff.mpr ⟨b, hqp hb⟩

theorem restrict_le (p : CohenCond I) (S : Set I) : p ≤ p.restrict S := by
  intro x hx
  exact (mem_restrict_graph.mp hx).1

theorem restrict_mono {p q : CohenCond I} (hqp : q ≤ p) (S : Set I) :
    q.restrict S ≤ p.restrict S := by
  intro x hx
  obtain ⟨hxp, hxS⟩ := mem_restrict_graph.mp hx
  exact mem_restrict_graph.mpr ⟨hqp hxp, hxS⟩

/-- The empty Cohen condition `∅` (greatest element of `CohenCond I`). -/
@[expose]
def empty : CohenCond I where
  graph := ∅
  singleVal _ h := (Finset.notMem_empty _ h).elim

@[simp]
theorem empty_graph : (empty : CohenCond I).graph = ∅ := rfl

instance : OrderTop (CohenCond I) where
  top := empty
  le_top _ _ h := (Finset.notMem_empty _ h).elim

/-- Two Cohen conditions are compatible if they agree on overlapping coordinates. -/
@[expose]
def compat (p q : CohenCond I) : Prop :=
  ∀ a ∈ p.graph, ∀ b ∈ q.graph, a.1 = b.1 → a.2 = b.2

theorem compat_symm {p q : CohenCond I} (h : p.compat q) : q.compat p :=
  fun a ha b hb hab ↦ (h b hb a ha hab.symm).symm

/-- Common extension `p ∪ q` of two compatible Cohen conditions. -/
noncomputable def union (p q : CohenCond I) (h : p.compat q) : CohenCond I where
  graph := by classical exact p.graph ∪ q.graph
  singleVal := by
    classical
    intro a ha b hb hab
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact p.singleVal a ha b hb hab
    · exact h a ha b hb hab
    · exact (h b hb a ha hab.symm).symm
    · exact q.singleVal a ha b hb hab

@[simp]
theorem mem_union_graph {p q : CohenCond I} {h : p.compat q} {x : I × Bool} :
    x ∈ (p.union q h).graph ↔ x ∈ p.graph ∨ x ∈ q.graph := by
  classical
  simp [union]

theorem union_le_left (p q : CohenCond I) (h : p.compat q) : p.union q h ≤ p :=
  fun _ hx ↦ mem_union_graph.mpr (.inl hx)

theorem union_le_right (p q : CohenCond I) (h : p.compat q) : p.union q h ≤ q :=
  fun _ hx ↦ mem_union_graph.mpr (.inr hx)

/-- The permutation lift $\sigma^{\mathbb{P}}(p)$ defined by
$\sigma^{\mathbb{P}}(p)(\sigma(\alpha)) = p(\alpha)$. -/
noncomputable def permLiftCond (σ : Equiv.Perm I) (p : CohenCond I) : CohenCond I where
  graph := by classical exact p.graph.image (fun x ↦ (σ x.1, x.2))
  singleVal := by
    classical
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact p.singleVal x hx y hy (σ.injective hab)

@[simp]
theorem mem_permLiftCond_graph {σ : Equiv.Perm I} {p : CohenCond I} {x : I × Bool} :
    x ∈ (permLiftCond σ p).graph ↔ (σ.symm x.1, x.2) ∈ p.graph := by
  classical
  simp only [permLiftCond, Finset.mem_image]
  constructor
  · rintro ⟨⟨α, b⟩, hmem, hEq⟩
    cases hEq
    simpa using hmem
  · intro hmem
    exact ⟨(σ.symm x.1, x.2), hmem, by simp⟩

@[simp]
theorem permLiftCond_empty (σ : Equiv.Perm I) :
    permLiftCond σ (empty : CohenCond I) = empty := by
  ext x; simp [empty_graph]

@[simp]
theorem permLiftCond_one (p : CohenCond I) : permLiftCond 1 p = p := by
  ext x; simp only [mem_permLiftCond_graph]; rfl

theorem permLiftCond_mul (σ τ : Equiv.Perm I) (p : CohenCond I) :
    permLiftCond (σ * τ) p = permLiftCond σ (permLiftCond τ p) := by
  ext x; simp only [mem_permLiftCond_graph]; rfl

theorem permLiftCond_involutive {σ : Equiv.Perm I} (hσ : ∀ α, σ (σ α) = α) (p : CohenCond I) :
    permLiftCond σ (permLiftCond σ p) = p := by
  ext ⟨α, b⟩
  have hsymm : σ.symm (σ.symm α) = α := σ.injective (σ.injective (by simp [hσ α]))
  simp [hsymm]

theorem permLiftCond_le_iff {σ : Equiv.Perm I} {p q : CohenCond I} :
    permLiftCond σ q ≤ permLiftCond σ p ↔ q ≤ p := by
  simp only [le_def]
  constructor
  · intro h x hmem
    have h1 : (σ x.1, x.2) ∈ (permLiftCond σ p).graph := by
      rw [mem_permLiftCond_graph]; simpa using hmem
    have h2 := h h1
    rw [mem_permLiftCond_graph] at h2
    simpa using h2
  · intro h x hx
    rw [mem_permLiftCond_graph] at hx ⊢
    exact h hx

theorem permLiftCond_restrict (σ : Equiv.Perm I) (S : Set I) (p : CohenCond I) :
    permLiftCond σ (p.restrict S) = (permLiftCond σ p).restrict (σ '' S) := by
  ext ⟨α, b⟩
  simp only [mem_permLiftCond_graph, mem_restrict_graph, Set.mem_image]
  constructor
  · rintro ⟨hmem, hS⟩
    exact ⟨hmem, σ.symm α, hS, σ.apply_symm_apply α⟩
  · rintro ⟨hmem, β, hβS, hEq⟩
    have hsymm : σ.symm α = β := σ.injective (by simp [hEq])
    exact ⟨hmem, hsymm ▸ hβS⟩

/-! ### 2. $(\sigma, S_1, S_2)$-Symmetric Conditions -/

/-- Definition (`\label{symmetric-symmetric}` context): `p` is $(\sigma, S_1, S_2)$-symmetric if
$\sigma^{\mathbb{P}}(p \upharpoonright S_1) = p \upharpoonright S_2$. -/
@[expose]
def IsSymmetricCond (σ : Equiv.Perm I) (S₁ S₂ : Set I) (p : CohenCond I) : Prop :=
  permLiftCond σ (p.restrict S₁) = p.restrict S₂

/-- Lemma `\label{symmetric-symmetric}`: when $\sigma = \sigma^{-1}$, `p` is
$(\sigma, S_1, S_2)$-symmetric iff `p` is $(\sigma, S_2, S_1)$-symmetric. -/
theorem IsSymmetricCond.symm {σ : Equiv.Perm I} (hσ : ∀ α, σ (σ α) = α)
    {S₁ S₂ : Set I} {p : CohenCond I} :
    IsSymmetricCond σ S₁ S₂ p ↔ IsSymmetricCond σ S₂ S₁ p := by
  unfold IsSymmetricCond
  constructor
  · intro h
    calc permLiftCond σ (p.restrict S₂)
        = permLiftCond σ (permLiftCond σ (p.restrict S₁)) := by rw [h]
      _ = p.restrict S₁ := permLiftCond_involutive hσ _
  · intro h
    calc permLiftCond σ (p.restrict S₁)
        = permLiftCond σ (permLiftCond σ (p.restrict S₂)) := by rw [h]
      _ = p.restrict S₂ := permLiftCond_involutive hσ _

/-- Lemma `\label{symmetric-condition}`: if `p` is $(\sigma, S_1, S_2)$-symmetric, `q ≤ p`
satisfies $(\mathrm{dom}(q) \setminus \mathrm{dom}(p)) \cap S_2 \subseteq S_1$, and
$\sigma \upharpoonright (S_1 \cap S_2) = \mathrm{Id}_{S_1 \cap S_2}$, then
$r = q \cup \sigma^{\mathbb{P}}(q \upharpoonright S_1)$ is a well-defined
$(\sigma, S_1, S_2)$-symmetric extension of `q`. -/
theorem exists_symmetric_extension {σ : Equiv.Perm I} (hσ : ∀ α, σ (σ α) = α)
    {S₁ S₂ : Set I} (hS : σ '' S₁ = S₂) (hid : ∀ α ∈ S₁ ∩ S₂, σ α = α)
    {p q : CohenCond I} (hp : IsSymmetricCond σ S₁ S₂ p) (hqp : q ≤ p)
    (hdom : ((q.dom : Set I) \ (p.dom : Set I)) ∩ S₂ ⊆ S₁) :
    ∃ r : CohenCond I, r ≤ q ∧ IsSymmetricCond σ S₁ S₂ r := by
  have hsymm_eq : σ.symm = σ := Equiv.ext fun α ↦ σ.injective (by simp [hσ α])
  have hcompat : q.compat (permLiftCond σ (q.restrict S₁)) := by
    rintro ⟨α, b₁⟩ hq₁ ⟨α', b₂⟩ hlift hαEq
    dsimp only at hαEq
    subst hαEq
    rw [mem_permLiftCond_graph, mem_restrict_graph, hsymm_eq] at hlift
    obtain ⟨hq₂, hσαS₁⟩ := hlift
    have hαS₂ : α ∈ S₂ := hS ▸ ⟨σ α, hσαS₁, hσ α⟩
    by_cases hαp : α ∈ p.dom
    · obtain ⟨b', hbp⟩ := mem_dom_iff.mp hαp
      have hbpS₂ : (α, b') ∈ (p.restrict S₂).graph := mem_restrict_graph.mpr ⟨hbp, hαS₂⟩
      rw [← hp, mem_permLiftCond_graph, mem_restrict_graph, hsymm_eq] at hbpS₂
      have hb₁_eq : b₁ = b' := q.singleVal (α, b₁) hq₁ (α, b') (hqp hbp) rfl
      have hb₂_eq : b₂ = b' := q.singleVal (σ α, b₂) hq₂ (σ α, b') (hqp hbpS₂.1) rfl
      exact hb₁_eq.trans hb₂_eq.symm
    · have hα_diff : α ∈ ((q.dom : Set I) \ (p.dom : Set I)) ∩ S₂ :=
        ⟨⟨mem_dom_iff.mpr ⟨b₁, hq₁⟩, hαp⟩, hαS₂⟩
      have hαS₁ : α ∈ S₁ := hdom hα_diff
      have hfix : σ α = α := hid α ⟨hαS₁, hαS₂⟩
      rw [hfix] at hq₂
      exact q.singleVal (α, b₁) hq₁ (α, b₂) hq₂ rfl
  let r : CohenCond I := q.union (permLiftCond σ (q.restrict S₁)) hcompat
  refine ⟨r, union_le_left _ _ _, ?_⟩
  ext ⟨α, b⟩
  simp only [r, mem_permLiftCond_graph, mem_restrict_graph, mem_union_graph, hsymm_eq]
  have hS_iff : σ α ∈ S₁ ↔ α ∈ S₂ := by
    constructor
    · intro h; exact hS ▸ ⟨σ α, h, hσ α⟩
    · intro h
      obtain ⟨β, hβS₁, hβEq⟩ := hS ▸ h
      have hEq : σ α = β := by rw [← hβEq, hσ β]
      exact hEq ▸ hβS₁
  constructor
  · rintro ⟨hq | ⟨hq', hαS₁⟩, hσαS₁⟩
    · exact ⟨.inr ⟨hq, hσαS₁⟩, hS_iff.mp hσαS₁⟩
    · exact ⟨.inl (by simpa [hσ α] using hq'), hS_iff.mp hσαS₁⟩
  · rintro ⟨hq | ⟨hq', hσαS₁⟩, hαS₂⟩
    · have hσαS₁ : σ α ∈ S₁ := hS_iff.mpr hαS₂
      by_cases hαp : α ∈ p.dom
      · obtain ⟨b', hbp⟩ := mem_dom_iff.mp hαp
        have hbEq : b = b' := q.singleVal (α, b) hq (α, b') (hqp hbp) rfl
        subst hbEq
        have hbpS₂ : (α, b) ∈ (p.restrict S₂).graph := mem_restrict_graph.mpr ⟨hbp, hαS₂⟩
        rw [← hp, mem_permLiftCond_graph, mem_restrict_graph, hsymm_eq] at hbpS₂
        exact ⟨.inl (hqp hbpS₂.1), hσαS₁⟩
      · have hα_diff : α ∈ ((q.dom : Set I) \ (p.dom : Set I)) ∩ S₂ :=
          ⟨⟨mem_dom_iff.mpr ⟨b, hq⟩, hαp⟩, hαS₂⟩
        have hαS₁ : α ∈ S₁ := hdom hα_diff
        have hfix : σ α = α := hid α ⟨hαS₁, hαS₂⟩
        rw [hσ α, hfix]; exact ⟨.inl hq, hαS₁⟩
    · exact ⟨.inl hq', hσαS₁⟩

end CohenCond

end CohenConditions

end Papers.arxiv_2412_11191

end
