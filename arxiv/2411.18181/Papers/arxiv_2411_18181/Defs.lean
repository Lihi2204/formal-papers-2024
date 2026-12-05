module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Semenov, S. F. Soprunov, "On a
   lattice of relational spaces (reducts) for the order of integers", arXiv:2411.18181,
   https://arxiv.org/abs/2411.18181. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Circular.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Topology.Algebra.Group.Subgroup
public import TauCeti.Topology.Algebra.Group.Perm

/-!
# Core Definitions: Pointwise Topology, Order Relations, and `ℚ ×ₗ ℤ`

Defines the discrete pointwise-convergence topology on permutation groups, the Huntington and
equipollence relations on linear orders, the lexicographic model `ℚ ×ₗ ℤ`, and the discrete
successor, neighborhood, and 1-codirection relations on `ℤ` and `ℚ ×ₗ ℤ` from Semenov and
Soprunov (*On a lattice of relational spaces (reducts) for the order of integers*,
`arXiv:2411.18181`).

## Main declarations

- `pointwisePermTopology`, `IsPointwiseClosed`, `pointwiseClosure`: discrete pointwise topology
  on `Equiv.Perm α`, avoiding conflicts with the metric topology on `ℚ`.
- `betweenRel`, `cycleRel`, `sepRel`, `equipollenceRel`, `relAutSubgroup`, `autOrder`, `autB`,
  `autC`, `autS`, `autE`: order-definable relations and their automorphism groups.
- `qzMk`, `qzFst`, `qzSnd`, `succQZSet`, `neighQZSet`, `codirQZSet`, `autSuccQZ`, `autNeighQZ`,
  `autCodir1QZ`, `succIntSet`, `neighIntSet`, `codirIntSet`: coordinates and discrete relations.

## Source correspondence

- `main.tex:90-132`: definitions of $B$, $C$, $S$, $E$, successor, neighborhood, $A_{1,n}$.
- `main.tex:133-165`: pointwise convergence topology and $\mathbb{Q} \times \mathbb{Z}$.

## Formalization Notes

- None in this module (see `SystemicDefs.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2411_18181

open Set Filter Topology

/-! ### 1. Pointwise Convergence Topology on Permutation Groups -/

section PointwiseTopology

/-- The topology of pointwise convergence on `Equiv.Perm α` induced by the discrete topology
`⊥` on `α`, avoiding interference with any metric/order topology on `ℚ`. -/
@[expose, instance_reducible]
def pointwisePermTopology (α : Type*) : TopologicalSpace (Equiv.Perm α) :=
  @Equiv.Perm.instTopologicalSpace α ⊥

/-- Unfolding lemma for `pointwisePermTopology`. -/
lemma pointwisePermTopology_def (α : Type*) :
    pointwisePermTopology α = @Equiv.Perm.instTopologicalSpace α ⊥ := rfl

/-- A subgroup of `Equiv.Perm α` is closed in the discrete pointwise-convergence topology. -/
def IsPointwiseClosed {α : Type*} (H : Subgroup (Equiv.Perm α)) : Prop :=
  @IsClosed (Equiv.Perm α) (pointwisePermTopology α) (H : Set (Equiv.Perm α))

/-- Unfolding lemma for `IsPointwiseClosed`. -/
lemma isPointwiseClosed_def {α : Type*} (H : Subgroup (Equiv.Perm α)) :
    IsPointwiseClosed H =
      @IsClosed (Equiv.Perm α) (pointwisePermTopology α) (H : Set (Equiv.Perm α)) := by
  rw [IsPointwiseClosed]

/-- The pointwise topological closure of a subgroup of `Equiv.Perm α`. -/
def pointwiseClosure {α : Type*} (H : Subgroup (Equiv.Perm α)) : Subgroup (Equiv.Perm α) :=
  let _ : TopologicalSpace α := ⊥
  have _ : DiscreteTopology α := ⟨rfl⟩
  @Subgroup.topologicalClosure (Equiv.Perm α) (pointwisePermTopology α) _
    Equiv.Perm.instIsTopologicalGroup H

/-- Unfolding lemma for `pointwiseClosure`. -/
lemma pointwiseClosure_def {α : Type*} (H : Subgroup (Equiv.Perm α)) :
    pointwiseClosure H =
      let _ : TopologicalSpace α := ⊥
      have _ : DiscreteTopology α := ⟨rfl⟩
      @Subgroup.topologicalClosure (Equiv.Perm α) (pointwisePermTopology α) _
        Equiv.Perm.instIsTopologicalGroup H := by
  rw [pointwiseClosure]

/-- Membership in `pointwiseClosure H` is equivalent to local approximation on every `Finset`. -/
@[simp]
theorem mem_pointwiseClosure_iff {α : Type*} {H : Subgroup (Equiv.Perm α)}
    {σ : Equiv.Perm α} :
    σ ∈ pointwiseClosure H ↔ ∀ F : Finset α, ∃ g ∈ H, Set.EqOn g σ F := by
  let _ : TopologicalSpace α := ⊥
  have _ : DiscreteTopology α := ⟨rfl⟩
  let _ : TopologicalSpace (Equiv.Perm α) := pointwisePermTopology α
  have _ : @IsTopologicalGroup (Equiv.Perm α) (pointwisePermTopology α) _ :=
    Equiv.Perm.instIsTopologicalGroup
  change σ ∈ (@Subgroup.topologicalClosure (Equiv.Perm α) (pointwisePermTopology α) _ _ H :
    Set (Equiv.Perm α)) ↔ _
  have hbas : (𝓝 σ).HasBasis (fun s : Set α ↦ s.Finite)
      (fun s ↦ (fun τ : Equiv.Perm α ↦ σ * τ) ''
        (fixingSubgroup (Equiv.Perm α) s : Set (Equiv.Perm α))) := by
    have h0 := Equiv.Perm.hasBasis_nhds_one_fixingSubgroup (α := α)
    have hmap : Filter.map (fun τ : Equiv.Perm α ↦ σ * τ) (𝓝 1) = 𝓝 σ := by
      have hm := (Homeomorph.mulLeft σ).map_nhds_eq 1
      change Filter.map (fun τ : Equiv.Perm α ↦ σ * τ) (𝓝 1) = 𝓝 (σ * 1) at hm
      rwa [mul_one] at hm
    rw [← hmap]
    exact h0.map (fun τ ↦ σ * τ)
  rw [Subgroup.topologicalClosure_coe, mem_closure_iff_nhds_basis hbas]
  constructor
  · intro h F
    obtain ⟨g, hgH, τ, hτ, hEq⟩ := h (F : Set α) F.finite_toSet
    refine ⟨g, hgH, fun a ha ↦ ?_⟩
    have hτa : τ a = a := (mem_fixingSubgroup_iff (Equiv.Perm α)).mp hτ a ha
    rw [← hEq, Equiv.Perm.mul_apply, hτa]
  · intro h s hs
    obtain ⟨g, hgH, hgEq⟩ := h hs.toFinset
    refine ⟨g, hgH, σ⁻¹ * g, (mem_fixingSubgroup_iff (Equiv.Perm α)).mpr fun a ha ↦ ?_, by simp⟩
    change σ⁻¹ (g a) = a
    rw [hgEq (hs.mem_toFinset.mpr ha)]
    exact σ.symm_apply_apply a

/-- `H ≤ pointwiseClosure H`. -/
theorem le_pointwiseClosure {α : Type*} (H : Subgroup (Equiv.Perm α)) :
    H ≤ pointwiseClosure H := by
  let _ : TopologicalSpace α := ⊥
  have _ : DiscreteTopology α := ⟨rfl⟩
  exact @Subgroup.le_topologicalClosure (Equiv.Perm α) (pointwisePermTopology α) _
    Equiv.Perm.instIsTopologicalGroup H

/-- `pointwiseClosure H` is pointwise closed. -/
theorem isPointwiseClosed_pointwiseClosure {α : Type*} (H : Subgroup (Equiv.Perm α)) :
    IsPointwiseClosed (pointwiseClosure H) := by
  let _ : TopologicalSpace α := ⊥
  have _ : DiscreteTopology α := ⟨rfl⟩
  exact @Subgroup.isClosed_topologicalClosure (Equiv.Perm α) (pointwisePermTopology α) _
    Equiv.Perm.instIsTopologicalGroup H

/-- A subgroup is pointwise closed iff it contains every permutation locally approximated on all
finite subsets. -/
@[simp]
theorem isPointwiseClosed_iff_forall_finset {α : Type*} {H : Subgroup (Equiv.Perm α)} :
    IsPointwiseClosed H ↔
      ∀ σ : Equiv.Perm α, (∀ F : Finset α, ∃ g ∈ H, Set.EqOn g σ F) → σ ∈ H := by
  constructor
  · intro hH σ hσ
    have hmem : σ ∈ pointwiseClosure H := mem_pointwiseClosure_iff.mpr hσ
    let _ : TopologicalSpace α := ⊥
    have _ : DiscreteTopology α := ⟨rfl⟩
    let _ : TopologicalSpace (Equiv.Perm α) := pointwisePermTopology α
    have _ : @IsTopologicalGroup (Equiv.Perm α) (pointwisePermTopology α) _ :=
      Equiv.Perm.instIsTopologicalGroup
    have hcl : (H.topologicalClosure : Set (Equiv.Perm α)) = H := by
      rw [Subgroup.topologicalClosure_coe]
      exact hH.closure_eq
    have hmem' : σ ∈ (H.topologicalClosure : Set (Equiv.Perm α)) := hmem
    rwa [hcl] at hmem'
  · intro h
    have heq : pointwiseClosure H = H := le_antisymm
      (fun σ hσ ↦ h σ (mem_pointwiseClosure_iff.mp hσ)) (le_pointwiseClosure H)
    rw [← heq]
    exact isPointwiseClosed_pointwiseClosure H

/-- `pointwiseClosure H` is the least pointwise closed subgroup containing `H`. -/
theorem pointwiseClosure_le {α : Type*} {H K : Subgroup (Equiv.Perm α)}
    (hHK : H ≤ K) (hK : IsPointwiseClosed K) : pointwiseClosure H ≤ K :=
  fun _ hσ ↦ (isPointwiseClosed_iff_forall_finset.mp hK) _ fun F ↦
    let ⟨g, hgH, hg⟩ := mem_pointwiseClosure_iff.mp hσ F
    ⟨g, hHK hgH, hg⟩

/-- Intersection of pointwise closed subgroups is pointwise closed. -/
theorem isPointwiseClosed_inf {α : Type*} {H K : Subgroup (Equiv.Perm α)}
    (hH : IsPointwiseClosed H) (hK : IsPointwiseClosed K) :
    IsPointwiseClosed (H ⊓ K) := by
  let _ : TopologicalSpace (Equiv.Perm α) := pointwisePermTopology α
  exact hH.inter hK

/-- Top subgroup `⊤` is pointwise closed. -/
theorem isPointwiseClosed_top (α : Type*) :
    IsPointwiseClosed (⊤ : Subgroup (Equiv.Perm α)) := by
  rw [isPointwiseClosed_iff_forall_finset]
  intro _ _; exact Subgroup.mem_top _

end PointwiseTopology

/-! ### 2. Huntington Relations, Equipollence, and Automorphism Groups -/

section OrderRelations

variable {α : Type*} [LinearOrder α]

/-- The Huntington betweenness relation $B(a, b, c) \iff (a < b < c) \lor (c < b < a)$. -/
def betweenRel (a b c : α) : Prop := (a < b ∧ b < c) ∨ (c < b ∧ b < a)

/-- Unfolding lemma for `betweenRel`. -/
@[simp] theorem betweenRel_iff {a b c : α} :
    betweenRel a b c ↔ (a < b ∧ b < c) ∨ (c < b ∧ b < a) := Iff.rfl

/-- Symmetry of betweenness in its outer arguments. -/
theorem betweenRel_comm {a b c : α} : betweenRel a b c ↔ betweenRel c b a := by
  simp only [betweenRel_iff]; tauto

/-- The Huntington cyclic relation
$C(a, b, c) \iff (a < b < c) \lor (b < c < a) \lor (c < a < b)$. -/
def cycleRel (a b c : α) : Prop :=
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

/-- Unfolding lemma for `cycleRel`. -/
@[simp] theorem cycleRel_iff {a b c : α} :
    cycleRel a b c ↔ (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) := Iff.rfl

/-- Cyclic shift invariance of `cycleRel`. -/
theorem cycleRel_rot {a b c : α} : cycleRel a b c ↔ cycleRel b c a := by
  simp only [cycleRel_iff]; tauto

/-- Equivalence between `cycleRel` and `Order.Circular.linearToCyclicRel` on distinct triples. -/
theorem cycleRel_iff_linearToCyclicRel {a b c : α} :
    cycleRel a b c ↔
      Order.Circular.linearToCyclicRel a b c ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  rw [cycleRel_iff, Order.Circular.linearToCyclicRel_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inl ⟨h1.le, h2.le⟩, h1.ne, h2.ne, (h1.trans h2).ne'⟩
    · exact ⟨Or.inr (Or.inl ⟨h1.le, h2.le⟩), (h1.trans h2).ne', h1.ne, h2.ne⟩
    · exact ⟨Or.inr (Or.inr ⟨h1.le, h2.le⟩), h2.ne, (h1.trans h2).ne', h1.ne⟩
  · rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩, hab, hbc, hca⟩
    · exact Or.inl ⟨lt_of_le_of_ne h1 hab, lt_of_le_of_ne h2 hbc⟩
    · exact Or.inr (Or.inl ⟨lt_of_le_of_ne h1 hbc, lt_of_le_of_ne h2 hca⟩)
    · exact Or.inr (Or.inr ⟨lt_of_le_of_ne h1 hca, lt_of_le_of_ne h2 hab⟩)

/-- The Huntington separation relation $S(a, b, c, d)$. -/
def sepRel (a b c d : α) : Prop :=
  (betweenRel a b c ∨ betweenRel a d c) ∧ (betweenRel b a d ∨ betweenRel b c d)

/-- Unfolding lemma for `sepRel`. -/
@[simp] theorem sepRel_iff {a b c d : α} :
    sepRel a b c d ↔
      (betweenRel a b c ∨ betweenRel a d c) ∧ (betweenRel b a d ∨ betweenRel b c d) := Iff.rfl

/-- Characterization of `sepRel` in terms of `cycleRel` on any linear order. -/
theorem sepRel_iff_cycleRel {a b c d : α} :
    sepRel a b c d ↔
      (cycleRel a b c ∧ cycleRel a c d) ∨ (cycleRel a d c ∧ cycleRel a c b) := by
  classical
  let f : α → ℕ := fun x ↦
    (if a < x then 1 else 0) + (if b < x then 1 else 0) +
      (if c < x then 1 else 0) + (if d < x then 1 else 0)
  have hlt : ∀ {x y : α},
      (x = a ∨ x = b ∨ x = c ∨ x = d) → (y = a ∨ y = b ∨ y = c ∨ y = d) →
      (x < y ↔ f x < f y) := by
    intro x y hx hy
    constructor
    · intro hxy
      have h1 : (if a < x then 1 else 0) ≤ if a < y then 1 else 0 := by
        split_ifs with h1 h2 <;> [omega; exact absurd (h1.trans hxy) h2; omega; omega]
      have h2 : (if b < x then 1 else 0) ≤ if b < y then 1 else 0 := by
        split_ifs with h1 h2 <;> [omega; exact absurd (h1.trans hxy) h2; omega; omega]
      have h3 : (if c < x then 1 else 0) ≤ if c < y then 1 else 0 := by
        split_ifs with h1 h2 <;> [omega; exact absurd (h1.trans hxy) h2; omega; omega]
      have h4 : (if d < x then 1 else 0) ≤ if d < y then 1 else 0 := by
        split_ifs with h1 h2 <;> [omega; exact absurd (h1.trans hxy) h2; omega; omega]
      rcases hx with hxa | hxb | hxc | hxd
      · have hs : (if a < x then 1 else 0) < if a < y then 1 else 0 := by
          rw [hxa, ite_eq_right (lt_irrefl a), ite_eq_left (hxa ▸ hxy)]; omega
        dsimp [f]; omega
      · have hs : (if b < x then 1 else 0) < if b < y then 1 else 0 := by
          rw [hxb, ite_eq_right (lt_irrefl b), ite_eq_left (hxb ▸ hxy)]; omega
        dsimp [f]; omega
      · have hs : (if c < x then 1 else 0) < if c < y then 1 else 0 := by
          rw [hxc, ite_eq_right (lt_irrefl c), ite_eq_left (hxc ▸ hxy)]; omega
        dsimp [f]; omega
      · have hs : (if d < x then 1 else 0) < if d < y then 1 else 0 := by
          rw [hxd, ite_eq_right (lt_irrefl d), ite_eq_left (hxd ▸ hxy)]; omega
        dsimp [f]; omega
    · intro hfx
      rcases lt_trichotomy x y with h | rfl | h
      · exact h
      · exact absurd hfx (lt_irrefl _)
      · have hrev : f y < f x := by
          have h1 : (if a < y then 1 else 0) ≤ if a < x then 1 else 0 := by
            split_ifs with h1 h2 <;> [omega; exact absurd (h1.trans h) h2; omega; omega]
          have h2 : (if b < y then 1 else 0) ≤ if b < x then 1 else 0 := by
            split_ifs with h1 h2 <;> [omega; exact absurd (h1.trans h) h2; omega; omega]
          have h3 : (if c < y then 1 else 0) ≤ if c < x then 1 else 0 := by
            split_ifs with h1 h2 <;> [omega; exact absurd (h1.trans h) h2; omega; omega]
          have h4 : (if d < y then 1 else 0) ≤ if d < x then 1 else 0 := by
            split_ifs with h1 h2 <;> [omega; exact absurd (h1.trans h) h2; omega; omega]
          rcases hy with hya | hyb | hyc | hyd
          · have hs : (if a < y then 1 else 0) < if a < x then 1 else 0 := by
              rw [hya, ite_eq_right (lt_irrefl a), ite_eq_left (hya ▸ h)]; omega
            dsimp [f]; omega
          · have hs : (if b < y then 1 else 0) < if b < x then 1 else 0 := by
              rw [hyb, ite_eq_right (lt_irrefl b), ite_eq_left (hyb ▸ h)]; omega
            dsimp [f]; omega
          · have hs : (if c < y then 1 else 0) < if c < x then 1 else 0 := by
              rw [hyc, ite_eq_right (lt_irrefl c), ite_eq_left (hyc ▸ h)]; omega
            dsimp [f]; omega
          · have hs : (if d < y then 1 else 0) < if d < x then 1 else 0 := by
              rw [hyd, ite_eq_right (lt_irrefl d), ite_eq_left (hyd ▸ h)]; omega
            dsimp [f]; omega
        exact absurd (hfx.trans hrev) (lt_irrefl _)
  have ha : a = a ∨ a = b ∨ a = c ∨ a = d := Or.inl rfl
  have hb : b = a ∨ b = b ∨ b = c ∨ b = d := Or.inr (Or.inl rfl)
  have hc : c = a ∨ c = b ∨ c = c ∨ c = d := Or.inr (Or.inr (Or.inl rfl))
  have hd : d = a ∨ d = b ∨ d = c ∨ d = d := Or.inr (Or.inr (Or.inr rfl))
  simp only [sepRel_iff, betweenRel_iff, cycleRel_iff,
    hlt ha hb, hlt hb ha, hlt ha hc, hlt hc ha, hlt ha hd, hlt hd ha,
    hlt hb hc, hlt hc hb, hlt hc hd, hlt hd hc]
  generalize f a = na; generalize f b = nb; generalize f c = nc; generalize f d = nd
  omega

/-- The segment equipollence (codirection) relation $E(a, b, c, d)$. -/
def equipollenceRel (a b c d : α) : Prop := (a < b ∧ c < d) ∨ (b < a ∧ d < c)

/-- Unfolding lemma for `equipollenceRel`. -/
@[simp] theorem equipollenceRel_iff {a b c d : α} :
    equipollenceRel a b c d ↔ (a < b ∧ c < d) ∨ (b < a ∧ d < c) := Iff.rfl

end OrderRelations

section RelAutomorphisms

/-- A permutation `g : Equiv.Perm α` preserves an `n`-ary relation `R : Set (Fin n → α)`. -/
def preservesRel {α : Type*} {n : ℕ} (R : Set (Fin n → α)) (g : Equiv.Perm α) : Prop :=
  ∀ x : Fin n → α, g ∘ x ∈ R ↔ x ∈ R

/-- Unfolding lemma for `preservesRel`. -/
@[simp] theorem preservesRel_iff {α : Type*} {n : ℕ} {R : Set (Fin n → α)}
    {g : Equiv.Perm α} :
    preservesRel R g ↔ ∀ x : Fin n → α, g ∘ x ∈ R ↔ x ∈ R := Iff.rfl

/-- The subgroup of permutations preserving a given `n`-ary relation `R`. -/
def relAutSubgroup {α : Type*} {n : ℕ} (R : Set (Fin n → α)) : Subgroup (Equiv.Perm α) where
  carrier := { g | preservesRel R g }
  one_mem' x := by simp
  mul_mem' {g₁ g₂} h₁ h₂ x := by
    change (g₁ * g₂) ∘ x ∈ R ↔ x ∈ R
    have hcomp : ((g₁ * g₂ : Equiv.Perm α) ∘ x) = g₁ ∘ (g₂ ∘ x) := rfl
    rw [hcomp, h₁ (g₂ ∘ x), h₂ x]
  inv_mem' {g} hg x := by
    have h := hg (⇑g⁻¹ ∘ x)
    have hcomp : ⇑g ∘ (⇑g⁻¹ ∘ x) = x := by ext i; simp
    rw [hcomp] at h
    exact h.symm

/-- Membership in `relAutSubgroup R`. -/
@[simp] theorem mem_relAutSubgroup_iff {α : Type*} {n : ℕ} {R : Set (Fin n → α)}
    {g : Equiv.Perm α} :
    g ∈ relAutSubgroup R ↔ ∀ x : Fin n → α, g ∘ x ∈ R ↔ x ∈ R := Iff.rfl

/-- Every relation automorphism group `relAutSubgroup R` is pointwise closed. -/
theorem isPointwiseClosed_relAutSubgroup {α : Type*} {n : ℕ} (R : Set (Fin n → α)) :
    IsPointwiseClosed (relAutSubgroup R) := by
  classical
  rw [isPointwiseClosed_iff_forall_finset]
  intro σ hσ x
  obtain ⟨g, hg, hEq⟩ := hσ (Finset.univ.image x)
  have hgx : g ∘ x = σ ∘ x := by
    ext i
    exact hEq (Finset.mem_image_of_mem x (Finset.mem_univ i))
  rw [← hgx]
  exact hg x

/-- Binary strict-order set on `α`. -/
def ltRelSet (α : Type*) [LinearOrder α] : Set (Fin 2 → α) := { x | x 0 < x 1 }

/-- Ternary betweenness relation set on `α`. -/
def betweenRelSet (α : Type*) [LinearOrder α] : Set (Fin 3 → α) :=
  { x | betweenRel (x 0) (x 1) (x 2) }

/-- Ternary cycle relation set on `α`. -/
def cycleRelSet (α : Type*) [LinearOrder α] : Set (Fin 3 → α) :=
  { x | cycleRel (x 0) (x 1) (x 2) }

/-- Quaternary separation relation set on `α`. -/
def sepRelSet (α : Type*) [LinearOrder α] : Set (Fin 4 → α) :=
  { x | sepRel (x 0) (x 1) (x 2) (x 3) }

/-- Quaternary equipollence relation set on `α`. -/
def equipollenceRelSet (α : Type*) [LinearOrder α] : Set (Fin 4 → α) :=
  { x | equipollenceRel (x 0) (x 1) (x 2) (x 3) }

@[simp] theorem mem_ltRelSet_iff {α : Type*} [LinearOrder α] {x : Fin 2 → α} :
    x ∈ ltRelSet α ↔ x 0 < x 1 := Iff.rfl

@[simp] theorem mem_betweenRelSet_iff {α : Type*} [LinearOrder α] {x : Fin 3 → α} :
    x ∈ betweenRelSet α ↔ betweenRel (x 0) (x 1) (x 2) := Iff.rfl

@[simp] theorem mem_cycleRelSet_iff {α : Type*} [LinearOrder α] {x : Fin 3 → α} :
    x ∈ cycleRelSet α ↔ cycleRel (x 0) (x 1) (x 2) := Iff.rfl

@[simp] theorem mem_sepRelSet_iff {α : Type*} [LinearOrder α] {x : Fin 4 → α} :
    x ∈ sepRelSet α ↔ sepRel (x 0) (x 1) (x 2) (x 3) := Iff.rfl

@[simp] theorem mem_equipollenceRelSet_iff {α : Type*} [LinearOrder α] {x : Fin 4 → α} :
    x ∈ equipollenceRelSet α ↔ equipollenceRel (x 0) (x 1) (x 2) (x 3) := Iff.rfl

/-- Automorphism group $\Gamma(\alpha, <)$ of the strict order on `α`. -/
def autOrder (α : Type*) [LinearOrder α] : Subgroup (Equiv.Perm α) :=
  relAutSubgroup (ltRelSet α)

/-- Automorphism group $\Gamma(\alpha, B)$ of betweenness on `α`. -/
def autB (α : Type*) [LinearOrder α] : Subgroup (Equiv.Perm α) :=
  relAutSubgroup (betweenRelSet α)

/-- Automorphism group $\Gamma(\alpha, C)$ of cyclic order on `α`. -/
def autC (α : Type*) [LinearOrder α] : Subgroup (Equiv.Perm α) :=
  relAutSubgroup (cycleRelSet α)

/-- Automorphism group $\Gamma(\alpha, S)$ of separation on `α`. -/
def autS (α : Type*) [LinearOrder α] : Subgroup (Equiv.Perm α) :=
  relAutSubgroup (sepRelSet α)

/-- Automorphism group $\Gamma(\alpha, E)$ of equipollence on `α`. -/
def autE (α : Type*) [LinearOrder α] : Subgroup (Equiv.Perm α) :=
  relAutSubgroup (equipollenceRelSet α)

@[simp] theorem mem_autOrder_iff {α : Type*} [LinearOrder α] {g : Equiv.Perm α} :
    g ∈ autOrder α ↔ ∀ a b : α, a < b → g a < g b := by
  rw [autOrder, mem_relAutSubgroup_iff]
  constructor
  · intro h a b hab
    exact (h ![a, b]).mpr hab
  · intro h x
    have hsm : StrictMono g := h
    exact hsm.lt_iff_lt

@[simp] theorem mem_autB_iff {α : Type*} [LinearOrder α] {g : Equiv.Perm α} :
    g ∈ autB α ↔ ∀ a b c : α, betweenRel (g a) (g b) (g c) ↔ betweenRel a b c := by
  rw [autB, mem_relAutSubgroup_iff]
  exact ⟨fun h a b c ↦ h ![a, b, c], fun h x ↦ h (x 0) (x 1) (x 2)⟩

@[simp] theorem mem_autC_iff {α : Type*} [LinearOrder α] {g : Equiv.Perm α} :
    g ∈ autC α ↔ ∀ a b c : α, cycleRel (g a) (g b) (g c) ↔ cycleRel a b c := by
  rw [autC, mem_relAutSubgroup_iff]
  exact ⟨fun h a b c ↦ h ![a, b, c], fun h x ↦ h (x 0) (x 1) (x 2)⟩

@[simp] theorem mem_autS_iff {α : Type*} [LinearOrder α] {g : Equiv.Perm α} :
    g ∈ autS α ↔ ∀ a b c d : α, sepRel (g a) (g b) (g c) (g d) ↔ sepRel a b c d := by
  rw [autS, mem_relAutSubgroup_iff]
  exact ⟨fun h a b c d ↦ h ![a, b, c, d], fun h x ↦ h (x 0) (x 1) (x 2) (x 3)⟩

@[simp] theorem mem_autE_iff {α : Type*} [LinearOrder α] {g : Equiv.Perm α} :
    g ∈ autE α ↔
      ∀ a b c d : α, equipollenceRel (g a) (g b) (g c) (g d) ↔ equipollenceRel a b c d := by
  rw [autE, mem_relAutSubgroup_iff]
  exact ⟨fun h a b c d ↦ h ![a, b, c, d], fun h x ↦ h (x 0) (x 1) (x 2) (x 3)⟩

/-- `autOrder α` is pointwise closed. -/
theorem isPointwiseClosed_autOrder {α : Type*} [LinearOrder α] :
    IsPointwiseClosed (autOrder α) := isPointwiseClosed_relAutSubgroup _

/-- `autB α` is pointwise closed. -/
theorem isPointwiseClosed_autB {α : Type*} [LinearOrder α] :
    IsPointwiseClosed (autB α) := isPointwiseClosed_relAutSubgroup _

/-- `autC α` is pointwise closed. -/
theorem isPointwiseClosed_autC {α : Type*} [LinearOrder α] :
    IsPointwiseClosed (autC α) := isPointwiseClosed_relAutSubgroup _

/-- `autS α` is pointwise closed. -/
theorem isPointwiseClosed_autS {α : Type*} [LinearOrder α] :
    IsPointwiseClosed (autS α) := isPointwiseClosed_relAutSubgroup _

/-- `autE α` is pointwise closed. -/
theorem isPointwiseClosed_autE {α : Type*} [LinearOrder α] :
    IsPointwiseClosed (autE α) := isPointwiseClosed_relAutSubgroup _

end RelAutomorphisms

/-! ### 3. The Structure `ℚ ×ₗ ℤ` and Discrete Relations -/

section LexProductQZ

/-- Construct an element of `ℚ ×ₗ ℤ` from horizontal coordinate `q : ℚ` and vertical coordinate
`z : ℤ`. -/
def qzMk (q : ℚ) (z : ℤ) : ℚ ×ₗ ℤ := toLex (q, z)

/-- Horizontal rational coordinate of `x : ℚ ×ₗ ℤ`. -/
def qzFst (x : ℚ ×ₗ ℤ) : ℚ := (ofLex x).1

/-- Vertical integer coordinate of `x : ℚ ×ₗ ℤ`. -/
def qzSnd (x : ℚ ×ₗ ℤ) : ℤ := (ofLex x).2

@[simp] theorem qzFst_qzMk (q : ℚ) (z : ℤ) : qzFst (qzMk q z) = q := by rw [qzFst, qzMk]; rfl
@[simp] theorem qzSnd_qzMk (q : ℚ) (z : ℤ) : qzSnd (qzMk q z) = z := by rw [qzSnd, qzMk]; rfl
@[simp] theorem qzMk_eta (x : ℚ ×ₗ ℤ) : qzMk (qzFst x) (qzSnd x) = x := by
  rw [qzMk, qzFst, qzSnd]; rfl

@[simp] theorem qzMk_inj {q₁ q₂ : ℚ} {z₁ z₂ : ℤ} :
    qzMk q₁ z₁ = qzMk q₂ z₂ ↔ q₁ = q₂ ∧ z₁ = z₂ := by
  simp [qzMk, Prod.ext_iff]

@[simp] theorem qzMk_lt_iff {q₁ q₂ : ℚ} {z₁ z₂ : ℤ} :
    qzMk q₁ z₁ < qzMk q₂ z₂ ↔ q₁ < q₂ ∨ (q₁ = q₂ ∧ z₁ < z₂) := by
  simp [qzMk, Prod.Lex.lt_iff]

/-- Order characterization on `ℚ ×ₗ ℤ` via `qzFst` and `qzSnd`. -/
theorem qz_lt_iff {x y : ℚ ×ₗ ℤ} :
    x < y ↔ qzFst x < qzFst y ∨ (qzFst x = qzFst y ∧ qzSnd x < qzSnd y) := by
  rw [← qzMk_eta x, ← qzMk_eta y, qzMk_lt_iff]
  simp

/-- Successor relation $+1$ on `ℚ ×ₗ ℤ`: `x 1` is the immediate successor of `x 0`. -/
def succQZSet : Set (Fin 2 → ℚ ×ₗ ℤ) :=
  { x | qzFst (x 0) = qzFst (x 1) ∧ qzSnd (x 1) = qzSnd (x 0) + 1 }

/-- Neighborhood relation on `ℚ ×ₗ ℤ`: `|x 0 - x 1| = 1` on the same vertical. -/
def neighQZSet : Set (Fin 2 → ℚ ×ₗ ℤ) :=
  { x | qzFst (x 0) = qzFst (x 1) ∧ Int.natAbs (qzSnd (x 0) - qzSnd (x 1)) = 1 }

/-- $n$-codirection relation $A_{1,n}(x_0, x_1, x_2, x_3)$ on `ℚ ×ₗ ℤ`. -/
def codirQZSet (n : ℕ) : Set (Fin 4 → ℚ ×ₗ ℤ) :=
  { x | qzFst (x 0) = qzFst (x 1) ∧ qzFst (x 2) = qzFst (x 3) ∧
    qzSnd (x 0) - qzSnd (x 1) = qzSnd (x 2) - qzSnd (x 3) ∧
    Int.natAbs (qzSnd (x 0) - qzSnd (x 1)) = n }

@[simp] theorem mem_succQZSet_iff {x : Fin 2 → ℚ ×ₗ ℤ} :
    x ∈ succQZSet ↔ qzFst (x 0) = qzFst (x 1) ∧ qzSnd (x 1) = qzSnd (x 0) + 1 := Iff.rfl

@[simp] theorem mem_neighQZSet_iff {x : Fin 2 → ℚ ×ₗ ℤ} :
    x ∈ neighQZSet ↔
      qzFst (x 0) = qzFst (x 1) ∧ Int.natAbs (qzSnd (x 0) - qzSnd (x 1)) = 1 := Iff.rfl

@[simp] theorem mem_codirQZSet_iff {n : ℕ} {x : Fin 4 → ℚ ×ₗ ℤ} :
    x ∈ codirQZSet n ↔
      qzFst (x 0) = qzFst (x 1) ∧ qzFst (x 2) = qzFst (x 3) ∧
        qzSnd (x 0) - qzSnd (x 1) = qzSnd (x 2) - qzSnd (x 3) ∧
        Int.natAbs (qzSnd (x 0) - qzSnd (x 1)) = n := Iff.rfl

/-- Automorphism group $\Gamma(+1)$ on `ℚ ×ₗ ℤ`. -/
def autSuccQZ : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ)) := relAutSubgroup succQZSet

/-- Automorphism group $\Gamma(\text{neighborhood})$ on `ℚ ×ₗ ℤ`. -/
def autNeighQZ : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ)) := relAutSubgroup neighQZSet

/-- Automorphism group $\Gamma(A_{1,1})$ on `ℚ ×ₗ ℤ`. -/
def autCodir1QZ : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ)) := relAutSubgroup (codirQZSet 1)

@[simp] theorem mem_autSuccQZ_iff {g : Equiv.Perm (ℚ ×ₗ ℤ)} :
    g ∈ autSuccQZ ↔ ∀ x y : ℚ ×ₗ ℤ,
      (qzFst (g x) = qzFst (g y) ∧ qzSnd (g y) = qzSnd (g x) + 1) ↔
        (qzFst x = qzFst y ∧ qzSnd y = qzSnd x + 1) := by
  rw [autSuccQZ, mem_relAutSubgroup_iff]
  exact ⟨fun h x y ↦ h ![x, y], fun h v ↦ h (v 0) (v 1)⟩

@[simp] theorem mem_autNeighQZ_iff {g : Equiv.Perm (ℚ ×ₗ ℤ)} :
    g ∈ autNeighQZ ↔ ∀ x y : ℚ ×ₗ ℤ,
      (qzFst (g x) = qzFst (g y) ∧ Int.natAbs (qzSnd (g x) - qzSnd (g y)) = 1) ↔
        (qzFst x = qzFst y ∧ Int.natAbs (qzSnd x - qzSnd y) = 1) := by
  rw [autNeighQZ, mem_relAutSubgroup_iff]
  exact ⟨fun h x y ↦ h ![x, y], fun h v ↦ h (v 0) (v 1)⟩

@[simp] theorem mem_autCodir1QZ_iff {g : Equiv.Perm (ℚ ×ₗ ℤ)} :
    g ∈ autCodir1QZ ↔ ∀ x y z t : ℚ ×ₗ ℤ,
      ![g x, g y, g z, g t] ∈ codirQZSet 1 ↔ ![x, y, z, t] ∈ codirQZSet 1 := by
  rw [autCodir1QZ, mem_relAutSubgroup_iff]
  exact ⟨fun h x y z t ↦ h ![x, y, z, t], fun h v ↦ h (v 0) (v 1) (v 2) (v 3)⟩

/-- `autSuccQZ` is pointwise closed. -/
theorem isPointwiseClosed_autSuccQZ : IsPointwiseClosed autSuccQZ :=
  isPointwiseClosed_relAutSubgroup _

/-- `autNeighQZ` is pointwise closed. -/
theorem isPointwiseClosed_autNeighQZ : IsPointwiseClosed autNeighQZ :=
  isPointwiseClosed_relAutSubgroup _

/-- `autCodir1QZ` is pointwise closed. -/
theorem isPointwiseClosed_autCodir1QZ : IsPointwiseClosed autCodir1QZ :=
  isPointwiseClosed_relAutSubgroup _

/-- Successor relation $+1$ on `ℤ`. -/
def succIntSet : Set (Fin 2 → ℤ) := { x | x 1 = x 0 + 1 }

/-- Neighborhood relation on `ℤ`. -/
def neighIntSet : Set (Fin 2 → ℤ) := { x | Int.natAbs (x 0 - x 1) = 1 }

/-- $n$-codirection relation $A_{1,n}$ on `ℤ`. -/
def codirIntSet (n : ℕ) : Set (Fin 4 → ℤ) :=
  { x | x 0 - x 1 = x 2 - x 3 ∧ Int.natAbs (x 0 - x 1) = n }

@[simp] theorem mem_succIntSet_iff {x : Fin 2 → ℤ} : x ∈ succIntSet ↔ x 1 = x 0 + 1 := Iff.rfl
@[simp] theorem mem_neighIntSet_iff {x : Fin 2 → ℤ} :
    x ∈ neighIntSet ↔ Int.natAbs (x 0 - x 1) = 1 := Iff.rfl
@[simp] theorem mem_codirIntSet_iff {n : ℕ} {x : Fin 4 → ℤ} :
    x ∈ codirIntSet n ↔ x 0 - x 1 = x 2 - x 3 ∧ Int.natAbs (x 0 - x 1) = n := Iff.rfl

end LexProductQZ

end Papers.arxiv_2411_18181
