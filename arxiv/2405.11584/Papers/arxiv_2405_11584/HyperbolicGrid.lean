module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "On the treewidth of
   generalized q-Kneser graphs", arXiv:2405.11584 (v1), https://arxiv.org/abs/2405.11584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.HyperbolicQuadric
public import PaperLib.LinearAlgebra.QuadraticForm.KleinQuadricSegre

import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FinCases

/-!
# Metsch's Hyperbolic Quadric $Q^+(3, q)$ Grid Lemma

This module formalizes projective line/representative helper lemmas and Metsch's combinatorial
characterization (Lemma 4.1) of subsets of a three-dimensional hyperbolic quadric $Q^+(3, q)$
without three pairwise non-collinear points:

1. **Projective line cardinality and subspace/representative utilities**:
   `natCard_proj_eq_add_one`, `submodule_eq_span_rep`, `submodule_inf_eq_bot_of_ne`, and
   `rep_map_eq`.
2. **Coordinate and coordinate-free $Q^+(3, q)$ grid bounds**:
   `ncard_kleinQuadric_three_le_of_no_three_pairwise_adj`,
   `ncard_kleinQuadric_three_eq_iff_of_no_three_pairwise_adj`,
   `isHyperbolicQuadric_ncard_le_of_no_three_noncollinear`, and
   `isHyperbolicQuadric_ncard_eq_iff_of_no_three_noncollinear`.

## Main declarations

- `Papers.«arxiv-2405.11584».natCard_proj_eq_add_one`
- `Papers.«arxiv-2405.11584».ncard_kleinQuadric_three_le_of_no_three_pairwise_adj`
- `Papers.«arxiv-2405.11584».ncard_kleinQuadric_three_eq_iff_of_no_three_pairwise_adj`
- `Papers.«arxiv-2405.11584».isHyperbolicQuadric_ncard_le_of_no_three_noncollinear`
- `Papers.«arxiv-2405.11584».isHyperbolicQuadric_ncard_eq_iff_of_no_three_noncollinear`

## Source correspondence

- `main.tex` (Section 4):
  - Lemma `\label{hyperbolicquadric}`:
    `ncard_kleinQuadric_three_le_of_no_three_pairwise_adj`,
    `ncard_kleinQuadric_three_eq_iff_of_no_three_pairwise_adj`,
    `isHyperbolicQuadric_ncard_le_of_no_three_noncollinear`,
    `isHyperbolicQuadric_ncard_eq_iff_of_no_three_noncollinear`.
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_2405_11584

section ProjectiveUtilities

variable {F : Type*} [Field F]

variable (F) in
/-- Point cardinality of a projective line `ℙ F V` (`finrank F V = 2`) over a finite field `F`. -/
theorem natCard_proj_eq_add_one [Fintype F]
    (V : Type*) [AddCommGroup V] [Module F V] (hdim : Module.finrank F V = 2) :
    Nat.card (ℙ F V) = Fintype.card F + 1 := by
  rw [Projectivization.card_of_finrank_two F V hdim, Nat.card_eq_fintype_card]

/-- Submodule of a projective point as the scalar span of its chosen representative. -/
theorem submodule_eq_span_rep {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (p : ℙ K V) : p.submodule = K ∙ p.rep := by
  conv_lhs => rw [← p.mk_rep, Projectivization.submodule_mk]

/-- Distinct projective points have trivial intersection of their underlying `1`-subspaces. -/
theorem submodule_inf_eq_bot_of_ne {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {p r : ℙ K V} (hne : p ≠ r) : p.submodule ⊓ r.submodule = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x ⟨hxp, hxr⟩
  by_contra hx0
  rw [submodule_eq_span_rep p] at hxp
  rw [submodule_eq_span_rep r] at hxr
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton] at hxp hxr
  obtain ⟨a, rfl⟩ := hxp
  obtain ⟨b, hab⟩ := hxr
  have ha : a ≠ 0 := fun ha0 ↦ hx0 (by simp [ha0])
  have hpr : p = r := by
    rw [← p.mk_rep, ← r.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨a⁻¹ * b, ?_⟩
    rw [mul_smul, hab, smul_smul, inv_mul_cancel₀ ha, one_smul]
  exact hne hpr

/-- Proportionality between `(Projectivization.map f hf p).rep` and `f p.rep`. -/
theorem rep_map_eq {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂] (f : V₁ →ₗ[F] V₂) (hf : Function.Injective f)
    (p : ℙ F V₁) :
    ∃ c : Fˣ, (Projectivization.map f hf p).rep = c • f p.rep := by
  have h : Projectivization.mk F (f p.rep) ((map_ne_zero_iff f hf).mpr p.rep_ne_zero) =
      Projectivization.mk F (Projectivization.map f hf p).rep
        (Projectivization.rep_ne_zero _) := by
    rw [← Projectivization.map_mk f hf p.rep p.rep_ne_zero, p.mk_rep,
      (Projectivization.map f hf p).mk_rep]
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp h
  refine ⟨c⁻¹, ?_⟩
  rw [← hc, smul_smul, inv_mul_cancel c, one_smul]

end ProjectiveUtilities

section GridLemma

variable {F : Type*} [Field F]

private lemma grid_no_three_matching {α β : Type*} [Finite α] [Finite β]
    (n : ℕ) (hα : Nat.card α = n + 1) (hβ : Nat.card β = n + 1) (S : Finset (α × β))
    (hno : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ x₃ ∈ S,
      (x₁.1 = x₂.1 ∨ x₁.2 = x₂.2) ∨ (x₁.1 = x₃.1 ∨ x₁.2 = x₃.2) ∨
        (x₂.1 = x₃.1 ∨ x₂.2 = x₃.2)) :
    S.card ≤ 2 * (n + 1) ∧
      (S.card = 2 * (n + 1) →
        (∃ a₁ a₂ : α, a₁ ≠ a₂ ∧ ∀ x, x ∈ S ↔ x.1 = a₁ ∨ x.1 = a₂) ∨
        (∃ b₁ b₂ : β, b₁ ≠ b₂ ∧ ∀ x, x ∈ S ↔ x.2 = b₁ ∨ x.2 = b₂)) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  have hα' : Fintype.card α = n + 1 := Nat.card_eq_fintype_card.symm.trans hα
  have hβ' : Fintype.card β = n + 1 := Nat.card_eq_fintype_card.symm.trans hβ
  let row : α → Finset β := fun a ↦ (S.filter fun x ↦ x.1 = a).image Prod.snd
  have hmem_row : ∀ a b, b ∈ row a ↔ (a, b) ∈ S := fun a b ↦ by
    simp only [row, Finset.mem_image, Finset.mem_filter, Prod.exists]
    exact ⟨fun ⟨_, _, ⟨hm, h1⟩, h2⟩ ↦ h1 ▸ h2 ▸ hm, fun h ↦ ⟨a, b, ⟨h, rfl⟩, rfl⟩⟩
  have hcard_row : ∀ a, (row a).card ≤ n + 1 := fun a ↦ (Finset.card_le_univ _).trans_eq hβ'
  have hcard_S : S.card = ∑ a : α, (row a).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun x _ ↦ Finset.mem_univ x.1)]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.card_bij (fun x _ ↦ x.2) ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_filter] at hx; rw [hmem_row, ← hx.2]; exact hx.1
    · intro x₁ hx₁ x₂ hx₂ h; rw [Finset.mem_filter] at hx₁ hx₂
      exact Prod.ext (hx₁.2.trans hx₂.2.symm) h
    · intro b hb; exact ⟨(a, b), Finset.mem_filter.mpr ⟨(hmem_row a b).mp hb, rfl⟩, rfl⟩
  let R1 : Finset α := Finset.univ.filter fun a ↦ 2 ≤ (row a).card
  let R0 : Finset α := Finset.univ.filter fun a ↦ (row a).card = 1
  have hR_disj : Disjoint R1 R0 := Finset.disjoint_filter.mpr fun _ _ h1 h0 ↦ by omega
  have hR_sum : R1.card + R0.card ≤ n + 1 :=
    (Finset.card_union_of_disjoint hR_disj).symm ▸ (Finset.card_le_univ _).trans_eq hα'
  have hS_split : S.card = (∑ a ∈ R1, (row a).card) + R0.card := by
    rw [hcard_S, ← Finset.union_sdiff_of_subset (Finset.subset_univ (R1 ∪ R0)),
      Finset.sum_union disjoint_sdiff_self_right, Finset.sum_union hR_disj]
    have hzero : ∑ a ∈ Finset.univ \ (R1 ∪ R0), (row a).card = 0 := Finset.sum_eq_zero fun a ha ↦ by
      simp only [R1, R0, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at ha; omega
    have hone : ∑ a ∈ R0, (row a).card = R0.card := by
      rw [Finset.sum_congr rfl fun a ha ↦ (Finset.mem_filter.mp ha).2,
        Finset.sum_const, smul_eq_mul, mul_one]
    rw [hzero, add_zero, hone]
  have hno_match : ∀ a₁ a₂ a₃ : α, ∀ b₁ b₂ b₃ : β,
      (a₁, b₁) ∈ S → (a₂, b₂) ∈ S → (a₃, b₃) ∈ S →
      a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃ := by
    intro a₁ a₂ a₃ b₁ b₂ b₃ h1 h2 h3 ha12 ha13 ha23
    rcases hno (a₁, b₁) h1 (a₂, b₂) h2 (a₃, b₃) h3 with (h | h) | (h | h) | (h | h)
    · exact absurd h ha12
    · exact Or.inl h
    · exact absurd h ha13
    · exact Or.inr (Or.inl h)
    · exact absurd h ha23
    · exact Or.inr (Or.inr h)
  rcases lt_trichotomy R1.card 2 with hR1_lt | hR1_eq | hR1_gt
  · have hle1 : R1.card ≤ 1 := by omega
    have hsum1 : ∑ a ∈ R1, (row a).card ≤ R1.card * (n + 1) :=
      (Finset.sum_le_sum fun a _ ↦ hcard_row a).trans (by rw [Finset.sum_const, smul_eq_mul])
    have hlt : S.card < 2 * (n + 1) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · rw [h0, zero_mul] at hsum1; omega
      · rw [h1, one_mul] at hsum1; omega
    exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩
  · obtain ⟨a₁, a₂, ha12, hR1_set⟩ := Finset.card_eq_two.mp hR1_eq
    have ha1_mem : a₁ ∈ R1 := hR1_set ▸ Finset.mem_insert_self a₁ {a₂}
    have ha2_mem : a₂ ∈ R1 := hR1_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
    have hcard1 : 2 ≤ (row a₁).card := (Finset.mem_filter.mp ha1_mem).2
    have hcard2 : 2 ≤ (row a₂).card := (Finset.mem_filter.mp ha2_mem).2
    by_cases hR0_empty : R0 = ∅
    · have hsum2 : ∑ a ∈ R1, (row a).card ≤ 2 * (n + 1) := by
        rw [hR1_set, Finset.sum_pair ha12]; have := hcard_row a₁; have := hcard_row a₂; omega
      rw [hS_split, hR0_empty, Finset.card_empty, add_zero]
      refine ⟨hsum2, fun heq ↦ Or.inl ⟨a₁, a₂, ha12, fun x ↦ ?_⟩⟩
      rw [hR1_set, Finset.sum_pair ha12] at heq
      have hfull1 : row a₁ = Finset.univ :=
        Finset.eq_univ_of_card _ (by have := hcard_row a₁; have := hcard_row a₂; omega)
      have hfull2 : row a₂ = Finset.univ :=
        Finset.eq_univ_of_card _ (by have := hcard_row a₁; have := hcard_row a₂; omega)
      refine ⟨fun hx ↦ ?_, ?_⟩
      · by_contra hnot; push Not at hnot
        have hnot1 : x.1 ∉ R1 := by rw [hR1_set]; simp [hnot.1, hnot.2]
        have hnot0 : x.1 ∉ R0 := by rw [hR0_empty]; simp
        simp only [R1, R0, Finset.mem_filter, Finset.mem_univ, true_and] at hnot1 hnot0
        have hpos : 0 < (row x.1).card := Finset.card_pos.mpr ⟨x.2, (hmem_row x.1 x.2).mpr hx⟩
        omega
      · rintro (h | h)
        · rw [← hmem_row, h, hfull1]; exact Finset.mem_univ _
        · rw [← hmem_row, h, hfull2]; exact Finset.mem_univ _
    · obtain ⟨a₃, ha₃⟩ := Finset.nonempty_iff_ne_empty.mpr hR0_empty
      have ha13 : a₁ ≠ a₃ := fun h ↦ Finset.disjoint_left.mp hR_disj ha1_mem (h ▸ ha₃)
      have ha23 : a₂ ≠ a₃ := fun h ↦ Finset.disjoint_left.mp hR_disj ha2_mem (h ▸ ha₃)
      obtain ⟨b₃, hb₃_eq⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp ha₃).2
      have hb₃ : (a₃, b₃) ∈ S := (hmem_row a₃ b₃).mp (hb₃_eq ▸ Finset.mem_singleton_self b₃)
      obtain ⟨b₁, hb₁, hb₁_ne⟩ := Finset.exists_mem_ne hcard1 b₃
      obtain ⟨b₂, hb₂, hb₂_ne⟩ := Finset.exists_mem_ne hcard2 b₃
      have hsub1 : row a₁ ⊆ {b₂, b₃} := fun b hb ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]; by_contra hnot; push Not at hnot
        rcases hno_match a₁ a₂ a₃ b b₂ b₃ ((hmem_row a₁ b).mp hb)
          ((hmem_row a₂ b₂).mp hb₂) hb₃ ha12 ha13 ha23 with h | h | h
        · exact hnot.1 h
        · exact hnot.2 h
        · exact hb₂_ne h
      have hsub2 : row a₂ ⊆ {b₁, b₃} := fun b hb ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]; by_contra hnot; push Not at hnot
        rcases hno_match a₁ a₂ a₃ b₁ b b₃ ((hmem_row a₁ b₁).mp hb₁)
          ((hmem_row a₂ b).mp hb) hb₃ ha12 ha13 ha23 with h | h | h
        · exact hnot.1 h.symm
        · exact hb₁_ne h
        · exact hnot.2 h
      have hle_row1 := (Finset.card_le_card hsub1).trans Finset.card_le_two
      have hle_row2 := (Finset.card_le_card hsub2).trans Finset.card_le_two
      have hsum2 : ∑ a ∈ R1, (row a).card ≤ 4 := by rw [hR1_set, Finset.sum_pair ha12]; omega
      have hR0_pos : 1 ≤ R0.card := Finset.card_pos.mpr ⟨a₃, ha₃⟩
      have hlt : S.card < 2 * (n + 1) := by omega
      exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩
  · obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, ha12, ha13, ha23⟩ := Finset.two_lt_card.mp hR1_gt
    have hcard1 : 2 ≤ (row a₁).card := (Finset.mem_filter.mp ha₁).2
    have hcard2 : 2 ≤ (row a₂).card := (Finset.mem_filter.mp ha₂).2
    obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp (by omega : 0 < (row a₁).card)
    obtain ⟨b₂, hb₂, hb21⟩ := Finset.exists_mem_ne hcard2 b₁
    have hsub_all : ∀ a ∈ R1, row a ⊆ {b₁, b₂} := by
      intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton]; by_contra hnot; push Not at hnot
      have hpair_avoid : ∀ x ∈ R1, ∀ y ∈ R1, a ≠ x → x ≠ y → a ≠ y →
          ∀ u ∈ row x, ∀ v ∈ row y, b = u ∨ b = v ∨ u = v := fun x _ y _ hax hxy hay u hu v hv ↦
        hno_match a x y b u v ((hmem_row a b).mp hb) ((hmem_row x u).mp hu)
          ((hmem_row y v).mp hv) hax hay hxy
      by_cases ha1 : a = a₁
      · subst ha1
        obtain ⟨b₃, hb₃, hb32⟩ := Finset.exists_mem_ne (Finset.mem_filter.mp ha₃).2 b₂
        have hb1_in3 : b₁ ∈ row a₃ := by
          by_contra hb13
          rcases hno_match a a₂ a₃ b₁ b₂ b₃ ((hmem_row a b₁).mp hb₁)
            ((hmem_row a₂ b₂).mp hb₂) ((hmem_row a₃ b₃).mp hb₃) ha12 ha13 ha23 with h | h | h
          · exact hb21 h.symm
          · exact hb13 (h ▸ hb₃)
          · exact hb32 h.symm
        rcases hpair_avoid a₂ ha₂ a₃ ha₃ ha12 ha23 ha13 b₂ hb₂ b₁ hb1_in3 with h | h | h
        · exact hnot.2 h
        · exact hnot.1 h
        · exact hb21 h
      · by_cases ha2 : a = a₂
        · subst ha2
          obtain ⟨b₃, hb₃, hb31⟩ := Finset.exists_mem_ne (Finset.mem_filter.mp ha₃).2 b₁
          have hb2_in3 : b₂ ∈ row a₃ := by
            by_contra hb23
            rcases hno_match a₁ a a₃ b₁ b₂ b₃ ((hmem_row a₁ b₁).mp hb₁)
              ((hmem_row a b₂).mp hb₂) ((hmem_row a₃ b₃).mp hb₃) ha12 ha13 ha23 with
                h | h | h
            · exact hb21 h.symm
            · exact hb31 h.symm
            · exact hb23 (h ▸ hb₃)
          rcases hpair_avoid a₁ ha₁ a₃ ha₃ ha12.symm ha13 ha23 b₁ hb₁ b₂ hb2_in3 with h | h | h
          · exact hnot.1 h
          · exact hnot.2 h
          · exact hb21 h.symm
        · rcases hpair_avoid a₁ ha₁ a₂ ha₂ ha1 ha12 ha2 b₁ hb₁ b₂ hb₂ with h | h | h
          · exact hnot.1 h
          · exact hnot.2 h
          · exact hb21 h.symm
    have hrow_eq : ∀ a ∈ R1, row a = {b₁, b₂} := fun a ha ↦
      Finset.eq_of_subset_of_card_le (hsub_all a ha)
        (by rw [Finset.card_pair hb21.symm]; exact (Finset.mem_filter.mp ha).2)
    have hsum_R1 : ∑ a ∈ R1, (row a).card = 2 * R1.card := by
      rw [Finset.sum_congr rfl fun a ha ↦ by rw [hrow_eq a ha, Finset.card_pair hb21.symm],
        Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hS_split, hsum_R1]
    refine ⟨by omega, fun heq ↦ Or.inr ⟨b₁, b₂, hb21.symm, fun x ↦ ?_⟩⟩
    have hR1_full : R1 = Finset.univ := Finset.eq_univ_of_card _ (by omega)
    rw [← hmem_row, hrow_eq x.1 (hR1_full ▸ Finset.mem_univ x.1),
      Finset.mem_insert, Finset.mem_singleton]

private lemma segre_image_no_three_matching
    [DecidableEq (ℙ F (Fin 2 → F) × ℙ F (Fin 2 → F))]
    {S : Set (Projectivization.projectiveQuadric (QuadraticForm.kleinQuadric F))} (hSfin : S.Finite)
    (hno : ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ p₃ ∈ S,
      Projectivization.ArePolarOrthogonal (QuadraticForm.kleinQuadric F) p₁.1 p₂.1 ∨
      Projectivization.ArePolarOrthogonal (QuadraticForm.kleinQuadric F) p₁.1 p₃.1 ∨
      Projectivization.ArePolarOrthogonal (QuadraticForm.kleinQuadric F) p₂.1 p₃.1) :
    ∀ x₁ ∈ hSfin.toFinset.image (QuadraticForm.kleinSegreEquiv F).symm,
      ∀ x₂ ∈ hSfin.toFinset.image (QuadraticForm.kleinSegreEquiv F).symm,
        ∀ x₃ ∈ hSfin.toFinset.image (QuadraticForm.kleinSegreEquiv F).symm,
          (x₁.1 = x₂.1 ∨ x₁.2 = x₂.2) ∨ (x₁.1 = x₃.1 ∨ x₁.2 = x₃.2) ∨
            (x₂.1 = x₃.1 ∨ x₂.2 = x₃.2) := by
  intro x₁ hx₁ x₂ hx₂ x₃ hx₃
  simp only [Finset.mem_image, Set.Finite.mem_toFinset] at hx₁ hx₂ hx₃
  obtain ⟨p₁, hp₁, rfl⟩ := hx₁; obtain ⟨p₂, hp₂, rfl⟩ := hx₂; obtain ⟨p₃, hp₃, rfl⟩ := hx₃
  have h := hno p₁ hp₁ p₂ hp₂ p₃ hp₃
  rwa [← QuadraticForm.kleinSegreEmbedding_kleinSegreEquiv_symm p₁,
    ← QuadraticForm.kleinSegreEmbedding_kleinSegreEquiv_symm p₂,
    ← QuadraticForm.kleinSegreEmbedding_kleinSegreEquiv_symm p₃,
    ← Prod.eta ((QuadraticForm.kleinSegreEquiv F).symm p₁),
    ← Prod.eta ((QuadraticForm.kleinSegreEquiv F).symm p₂),
    ← Prod.eta ((QuadraticForm.kleinSegreEquiv F).symm p₃),
    QuadraticForm.arePolarOrthogonal_kleinSegreEmbedding_iff,
    QuadraticForm.arePolarOrthogonal_kleinSegreEmbedding_iff,
    QuadraticForm.arePolarOrthogonal_kleinSegreEmbedding_iff] at h

/-- **Metsch's $Q^+(3, q)$ lemma**: any subset of
`Projectivization.projectiveQuadric (kleinQuadric F)` with no three pairwise non-collinear points
has at most `2 * (q + 1)` points. -/
theorem ncard_kleinQuadric_three_le_of_no_three_pairwise_adj [Finite F]
    {S : Set (Projectivization.projectiveQuadric (QuadraticForm.kleinQuadric F))}
    (hno : ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ p₃ ∈ S,
      Projectivization.ArePolarOrthogonal (QuadraticForm.kleinQuadric F) p₁.1 p₂.1 ∨
      Projectivization.ArePolarOrthogonal (QuadraticForm.kleinQuadric F) p₁.1 p₃.1 ∨
      Projectivization.ArePolarOrthogonal (QuadraticForm.kleinQuadric F) p₂.1 p₃.1) :
    S.ncard ≤ 2 * (Nat.card F + 1) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hSfin : S.Finite := Set.toFinite S
  let e := QuadraticForm.kleinSegreEquiv F
  rw [Set.ncard_eq_toFinset_card S hSfin,
    ← Finset.card_image_of_injective hSfin.toFinset e.symm.injective, Nat.card_eq_fintype_card]
  exact (grid_no_three_matching (Fintype.card F)
    (natCard_proj_eq_add_one F (Fin 2 → F) (Module.finrank_fin_fun F))
    (natCard_proj_eq_add_one F (Fin 2 → F) (Module.finrank_fin_fun F)) _
    (segre_image_no_three_matching hSfin hno)).1

/-- **Equality characterization in Metsch's $Q^+(3, q)$ lemma**: a subset of
`Projectivization.projectiveQuadric (QuadraticForm.kleinQuadric F)` with no three pairwise
non-collinear points achieves `2 * (q + 1)` points if and only if it is the union of two skew
lines of one of the two rulings. -/
theorem ncard_kleinQuadric_three_eq_iff_of_no_three_pairwise_adj [Finite F]
    {S : Set (Projectivization.projectiveQuadric (QuadraticForm.kleinQuadric F))}
    (hno : ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ p₃ ∈ S,
      Projectivization.ArePolarOrthogonal (QuadraticForm.kleinQuadric F) p₁.1 p₂.1 ∨
      Projectivization.ArePolarOrthogonal (QuadraticForm.kleinQuadric F) p₁.1 p₃.1 ∨
      Projectivization.ArePolarOrthogonal (QuadraticForm.kleinQuadric F) p₂.1 p₃.1) :
    S.ncard = 2 * (Nat.card F + 1) ↔
      (∃ a₁ a₂ : ℙ F (Fin 2 → F), a₁ ≠ a₂ ∧
        ∀ p, p ∈ S ↔ ((QuadraticForm.kleinSegreEquiv F).symm p).1 = a₁ ∨
          ((QuadraticForm.kleinSegreEquiv F).symm p).1 = a₂) ∨
      (∃ b₁ b₂ : ℙ F (Fin 2 → F), b₁ ≠ b₂ ∧
        ∀ p, p ∈ S ↔ ((QuadraticForm.kleinSegreEquiv F).symm p).2 = b₁ ∨
          ((QuadraticForm.kleinSegreEquiv F).symm p).2 = b₂) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have : Fintype (ℙ F (Fin 2 → F)) := Fintype.ofFinite _
  have hSfin : S.Finite := Set.toFinite S
  let e := QuadraticForm.kleinSegreEquiv F
  let S' : Finset (ℙ F (Fin 2 → F) × ℙ F (Fin 2 → F)) := hSfin.toFinset.image e.symm
  have hcard : S.ncard = S'.card :=
    (Set.ncard_eq_toFinset_card S hSfin).trans
      (Finset.card_image_of_injective _ e.symm.injective).symm
  have hmem_S' : ∀ p, p ∈ S ↔ e.symm p ∈ S' := fun p ↦ by
    simp only [S', Finset.mem_image, Set.Finite.mem_toFinset, e.symm.injective.eq_iff,
      exists_eq_right]
  rw [Nat.card_eq_fintype_card]
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases (grid_no_three_matching (Fintype.card F)
      (natCard_proj_eq_add_one F (Fin 2 → F) (Module.finrank_fin_fun F))
      (natCard_proj_eq_add_one F (Fin 2 → F) (Module.finrank_fin_fun F))
      S' (segre_image_no_three_matching hSfin hno)).2 (hcard ▸ heq) with
      ⟨a₁, a₂, ha12, hiff⟩ | ⟨b₁, b₂, hb12, hiff⟩
    · exact Or.inl ⟨a₁, a₂, ha12, fun p ↦ (hmem_S' p).trans (hiff (e.symm p))⟩
    · exact Or.inr ⟨b₁, b₂, hb12, fun p ↦ (hmem_S' p).trans (hiff (e.symm p))⟩
  · rintro (⟨a₁, a₂, ha12, hiff⟩ | ⟨b₁, b₂, hb12, hiff⟩)
    · have hS'_eq : S' = ({a₁, a₂} : Finset (ℙ F (Fin 2 → F))) ×ˢ Finset.univ := by
        ext ⟨a, b⟩
        have heab : (QuadraticForm.kleinSegreEquiv F).symm (e (a, b)) = (a, b) :=
          (QuadraticForm.kleinSegreEquiv F).symm_apply_apply (a, b)
        simp only [S', Finset.mem_image, Set.Finite.mem_toFinset, e.symm_apply_eq,
          exists_eq_right, hiff, heab, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_univ, and_true]
      rw [hcard, hS'_eq, Finset.card_product, Finset.card_pair ha12, Finset.card_univ,
        ← Nat.card_eq_fintype_card,
        natCard_proj_eq_add_one F (Fin 2 → F) (Module.finrank_fin_fun F)]
    · have hS'_eq : S' = Finset.univ ×ˢ ({b₁, b₂} : Finset (ℙ F (Fin 2 → F))) := by
        ext ⟨a, b⟩
        have heab : (QuadraticForm.kleinSegreEquiv F).symm (e (a, b)) = (a, b) :=
          (QuadraticForm.kleinSegreEquiv F).symm_apply_apply (a, b)
        simp only [S', Finset.mem_image, Set.Finite.mem_toFinset, e.symm_apply_eq,
          exists_eq_right, hiff, heab, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
      rw [hcard, hS'_eq, Finset.card_product, Finset.card_univ, ← Nat.card_eq_fintype_card,
        natCard_proj_eq_add_one F (Fin 2 → F) (Module.finrank_fin_fun F),
        Finset.card_pair hb12, mul_comm]

private lemma coe_joinLine_mapEquiv {K M₁ M₂ : Type*} [Field K]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (e : M₁ ≃ₗ[K] M₂) (p r : ℙ K M₁) :
    (Projectivization.joinLine (Projectivization.mapEquiv e p)
      (Projectivization.mapEquiv e r) : Set (ℙ K M₂)) =
      Projectivization.mapEquiv e '' (Projectivization.joinLine p r : Set (ℙ K M₁)) := by
  ext q; obtain ⟨q₀, rfl⟩ := (Projectivization.mapEquiv e).surjective q
  rw [Set.mem_image_equiv, Equiv.symm_apply_apply, SetLike.mem_coe, SetLike.mem_coe]
  induction p using Projectivization.ind with | h u hu =>
  induction r using Projectivization.ind with | h v hv =>
  induction q₀ using Projectivization.ind with | h w hw =>
  simp only [Projectivization.mapEquiv_mk, ← Projectivization.Subspace.mem_submodule_iff,
    Projectivization.submodule_joinLine, Projectivization.submodule_mk, ← Submodule.span_insert,
    Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, hab⟩ ↦ ⟨a, b, e.injective (by rw [map_add, map_smul, map_smul, hab])⟩,
    fun ⟨a, b, hab⟩ ↦ ⟨a, b, by rw [← map_smul, ← map_smul, ← map_add, hab]⟩⟩

private lemma joinLine_mapEquiv_subset_image_iff {K M₁ M₂ : Type*} [Field K]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (e : M₁ ≃ₗ[K] M₂) {Q : QuadraticForm K M₁}
    {z₁ z₂ : Projectivization.projectiveQuadric Q} :
    (Projectivization.joinLine (Projectivization.mapEquiv e z₁.1)
        (Projectivization.mapEquiv e z₂.1) : Set (ℙ K M₂)) ⊆
      Projectivization.mapEquiv e '' Projectivization.projectiveQuadric Q ↔
      Projectivization.ArePolarOrthogonal Q z₁.1 z₂.1 := by
  rw [coe_joinLine_mapEquiv, Set.image_subset_image_iff (Projectivization.mapEquiv e).injective,
    Projectivization.joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal z₁.2 z₂.2]

private lemma mem_kleinLeftRuling_iff_kleinSegreEquiv_fst {K : Type*} [Field K]
    (z : Projectivization.projectiveQuadric (QuadraticForm.kleinQuadric K))
    (a : ℙ K (Fin 2 → K)) :
    z.1 ∈ (Projectivization.kleinLeftRuling a : Set (ℙ K (Fin 4 → K))) ↔
      ((QuadraticForm.kleinSegreEquiv K).symm z).1 = a := by
  rw [Projectivization.coe_kleinLeftRuling, Set.mem_range]
  refine ⟨fun ⟨b, hb⟩ ↦ congrArg Prod.fst
      ((QuadraticForm.kleinSegreEquiv K).symm_apply_eq.mpr (Subtype.ext hb.symm)),
    fun h ↦ ⟨((QuadraticForm.kleinSegreEquiv K).symm z).2, ?_⟩⟩
  conv_lhs => rw [← h, Prod.mk.eta]
  exact QuadraticForm.kleinSegreEmbedding_kleinSegreEquiv_symm z

private lemma mem_kleinRightRuling_iff_kleinSegreEquiv_snd {K : Type*} [Field K]
    (z : Projectivization.projectiveQuadric (QuadraticForm.kleinQuadric K))
    (b : ℙ K (Fin 2 → K)) :
    z.1 ∈ (Projectivization.kleinRightRuling b : Set (ℙ K (Fin 4 → K))) ↔
      ((QuadraticForm.kleinSegreEquiv K).symm z).2 = b := by
  rw [Projectivization.coe_kleinRightRuling, Set.mem_range]
  refine ⟨fun ⟨a, ha⟩ ↦ congrArg Prod.snd
      ((QuadraticForm.kleinSegreEquiv K).symm_apply_eq.mpr (Subtype.ext ha.symm)),
    fun h ↦ ⟨((QuadraticForm.kleinSegreEquiv K).symm z).1, ?_⟩⟩
  conv_lhs => rw [← h, Prod.mk.eta]
  exact QuadraticForm.kleinSegreEmbedding_kleinSegreEquiv_symm z

private lemma pull_hyperbolic_props {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (e : M ≃ₗ[K] (Fin 4 → K)) {ℋ S : Set (ℙ K M)}
    (he : ℋ = Projectivization.mapEquiv e.symm ''
      Projectivization.projectiveQuadric (QuadraticForm.kleinQuadric K))
    (hS : S ⊆ ℋ)
    (hno : ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ p₃ ∈ S,
      (Projectivization.joinLine p₁ p₂ : Set (ℙ K M)) ⊆ ℋ ∨
      (Projectivization.joinLine p₁ p₃ : Set (ℙ K M)) ⊆ ℋ ∨
      (Projectivization.joinLine p₂ p₃ : Set (ℙ K M)) ⊆ ℋ) :
    let S₀ : Set (Projectivization.projectiveQuadric (QuadraticForm.kleinQuadric K)) :=
      {z | Projectivization.mapEquiv e.symm z.1 ∈ S}
    S = (fun z : Projectivization.projectiveQuadric (QuadraticForm.kleinQuadric K) ↦
        Projectivization.mapEquiv e.symm z.1) '' S₀ ∧
      S.ncard = S₀.ncard ∧
      (∀ z₁ ∈ S₀, ∀ z₂ ∈ S₀, ∀ z₃ ∈ S₀,
        Projectivization.ArePolarOrthogonal (QuadraticForm.kleinQuadric K) z₁.1 z₂.1 ∨
        Projectivization.ArePolarOrthogonal (QuadraticForm.kleinQuadric K) z₁.1 z₃.1 ∨
        Projectivization.ArePolarOrthogonal (QuadraticForm.kleinQuadric K) z₂.1 z₃.1) := by
  intro S₀
  have hS_img : S = (fun z : Projectivization.projectiveQuadric (QuadraticForm.kleinQuadric K) ↦
      Projectivization.mapEquiv e.symm z.1) '' S₀ := by
    ext p; refine ⟨fun hp ↦ ?_, fun ⟨z, hz, hpz⟩ ↦ hpz ▸ hz⟩
    have hp' := hS hp; rw [he] at hp'; obtain ⟨q, hq, rfl⟩ := hp'; exact ⟨⟨q, hq⟩, hp, rfl⟩
  have hinj : Function.Injective
      (fun z : Projectivization.projectiveQuadric (QuadraticForm.kleinQuadric K) ↦
        Projectivization.mapEquiv e.symm z.1) :=
    (Projectivization.mapEquiv e.symm).injective.comp Subtype.val_injective
  refine ⟨hS_img, ?_, fun z₁ hz₁ z₂ hz₂ z₃ hz₃ ↦ ?_⟩
  · conv_lhs => rw [hS_img]
    exact Set.ncard_image_of_injective _ hinj
  · have h := hno _ hz₁ _ hz₂ _ hz₃
    rwa [he, joinLine_mapEquiv_subset_image_iff e.symm,
      joinLine_mapEquiv_subset_image_iff e.symm,
      joinLine_mapEquiv_subset_image_iff e.symm] at h

private lemma pull_eq_ruling_union_iff {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (e : M ≃ₗ[K] (Fin 4 → K))
    (S₀ : Set (Projectivization.projectiveQuadric (QuadraticForm.kleinQuadric K)))
    (proj : Projectivization.projectiveQuadric (QuadraticForm.kleinQuadric K) → ℙ K (Fin 2 → K))
    (R : ℙ K (Fin 2 → K) → Set (ℙ K (Fin 4 → K)))
    (hR : ∀ r z, z.1 ∈ R r ↔ proj z = r)
    (hR_quad : ∀ r, R r ⊆ Projectivization.projectiveQuadric (QuadraticForm.kleinQuadric K))
    (r₁ r₂ : ℙ K (Fin 2 → K)) :
    (∀ z, z ∈ S₀ ↔ proj z = r₁ ∨ proj z = r₂) ↔
      (fun z : Projectivization.projectiveQuadric (QuadraticForm.kleinQuadric K) ↦
        Projectivization.mapEquiv e.symm z.1) '' S₀ =
        Projectivization.mapEquiv e.symm '' (R r₁ ∪ R r₂) := by
  have hset : (fun z : Projectivization.projectiveQuadric (QuadraticForm.kleinQuadric K) ↦
        Projectivization.mapEquiv e.symm z.1) '' S₀ =
      Projectivization.mapEquiv e.symm '' (Subtype.val '' S₀) := by rw [Set.image_image]
  rw [hset, Set.image_eq_image (Projectivization.mapEquiv e.symm).injective]
  refine ⟨fun hiff ↦ ?_, fun heq z ↦ ?_⟩
  · ext q
    simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right, Set.mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨hq, hz⟩
      rcases (hiff ⟨q, hq⟩).mp hz with h1 | h2
      · exact Or.inl ((hR r₁ ⟨q, hq⟩).mpr h1)
      · exact Or.inr ((hR r₂ ⟨q, hq⟩).mpr h2)
    · rintro (h1 | h2)
      · exact ⟨hR_quad r₁ h1, (hiff ⟨q, hR_quad r₁ h1⟩).mpr (Or.inl ((hR r₁ _).mp h1))⟩
      · exact ⟨hR_quad r₂ h2, (hiff ⟨q, hR_quad r₂ h2⟩).mpr (Or.inr ((hR r₂ _).mp h2))⟩
  · rw [← Subtype.val_injective.mem_set_image, heq, Set.mem_union, hR r₁ z, hR r₂ z]

/-- **Coordinate-free Metsch $Q^+(3, q)$ upper bound (Lemma 4.1)**: any subset `S` of a
hyperbolic quadric `ℋ ⊆ ℙ F V` with no three pairwise non-collinear points has at most
`2 * (Nat.card F + 1)` points. -/
theorem isHyperbolicQuadric_ncard_le_of_no_three_noncollinear [Finite F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {ℋ : Set (ℙ F V)} (hℋ : Projectivization.IsHyperbolicQuadric ℋ)
    {S : Set (ℙ F V)} (hS : S ⊆ ℋ)
    (hno : ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ p₃ ∈ S,
      (Projectivization.joinLine p₁ p₂ : Set (ℙ F V)) ⊆ ℋ ∨
      (Projectivization.joinLine p₁ p₃ : Set (ℙ F V)) ⊆ ℋ ∨
      (Projectivization.joinLine p₂ p₃ : Set (ℙ F V)) ⊆ ℋ) :
    S.ncard ≤ 2 * (Nat.card F + 1) := by
  obtain ⟨e, he⟩ := Projectivization.isHyperbolicQuadric_iff_exists_linearEquiv_kleinQuadric.mp hℋ
  obtain ⟨_, hcard, hno₀⟩ := pull_hyperbolic_props e he hS hno
  rw [hcard]
  exact ncard_kleinQuadric_three_le_of_no_three_pairwise_adj hno₀

/-- **Coordinate-free Metsch $Q^+(3, q)$ equality characterization (Lemma 4.1)**: a subset `S`
of a hyperbolic quadric `ℋ ⊆ ℙ F V` with no three pairwise non-collinear points achieves
`2 * (Nat.card F + 1)` points if and only if, under a Segre identification with `Q^+(3, F)`, `S`
is the union of two distinct lines of either `Projectivization.kleinLeftRuling` or
`Projectivization.kleinRightRuling`. -/
theorem isHyperbolicQuadric_ncard_eq_iff_of_no_three_noncollinear [Finite F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {ℋ : Set (ℙ F V)} (hℋ : Projectivization.IsHyperbolicQuadric ℋ)
    {S : Set (ℙ F V)} (hS : S ⊆ ℋ)
    (hno : ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ p₃ ∈ S,
      (Projectivization.joinLine p₁ p₂ : Set (ℙ F V)) ⊆ ℋ ∨
      (Projectivization.joinLine p₁ p₃ : Set (ℙ F V)) ⊆ ℋ ∨
      (Projectivization.joinLine p₂ p₃ : Set (ℙ F V)) ⊆ ℋ) :
    S.ncard = 2 * (Nat.card F + 1) ↔
      ∃ e : V ≃ₗ[F] (Fin 4 → F),
        ℋ = Projectivization.mapEquiv e.symm ''
          Projectivization.projectiveQuadric (QuadraticForm.kleinQuadric F) ∧
        ((∃ a₁ a₂ : ℙ F (Fin 2 → F), a₁ ≠ a₂ ∧
            S = Projectivization.mapEquiv e.symm ''
              ((Projectivization.kleinLeftRuling a₁ : Set (ℙ F (Fin 4 → F))) ∪
                (Projectivization.kleinLeftRuling a₂ : Set (ℙ F (Fin 4 → F))))) ∨
         (∃ b₁ b₂ : ℙ F (Fin 2 → F), b₁ ≠ b₂ ∧
            S = Projectivization.mapEquiv e.symm ''
              ((Projectivization.kleinRightRuling b₁ : Set (ℙ F (Fin 4 → F))) ∪
                (Projectivization.kleinRightRuling b₂ : Set (ℙ F (Fin 4 → F)))))) := by
  obtain ⟨e₀, he₀⟩ :=
    Projectivization.isHyperbolicQuadric_iff_exists_linearEquiv_kleinQuadric.mp hℋ
  have hL_quad : ∀ a : ℙ F (Fin 2 → F),
      (Projectivization.kleinLeftRuling a : Set (ℙ F (Fin 4 → F))) ⊆
        Projectivization.projectiveQuadric (QuadraticForm.kleinQuadric F) := by
    intro a q hq; rw [Projectivization.coe_kleinLeftRuling] at hq
    obtain ⟨b, rfl⟩ := hq; exact QuadraticForm.kleinSegreEmbedding_mem_projectiveQuadric _
  have hR_quad : ∀ b : ℙ F (Fin 2 → F),
      (Projectivization.kleinRightRuling b : Set (ℙ F (Fin 4 → F))) ⊆
        Projectivization.projectiveQuadric (QuadraticForm.kleinQuadric F) := by
    intro b q hq; rw [Projectivization.coe_kleinRightRuling] at hq
    obtain ⟨a, rfl⟩ := hq; exact QuadraticForm.kleinSegreEmbedding_mem_projectiveQuadric _
  have hleft := fun (e : V ≃ₗ[F] (Fin 4 → F)) a₁ a₂ ↦
    pull_eq_ruling_union_iff e {z | Projectivization.mapEquiv e.symm z.1 ∈ S}
      (fun z ↦ ((QuadraticForm.kleinSegreEquiv F).symm z).1)
      (fun a ↦ (Projectivization.kleinLeftRuling a : Set (ℙ F (Fin 4 → F))))
      (fun a z ↦ mem_kleinLeftRuling_iff_kleinSegreEquiv_fst z a) hL_quad a₁ a₂
  have hright := fun (e : V ≃ₗ[F] (Fin 4 → F)) b₁ b₂ ↦
    pull_eq_ruling_union_iff e {z | Projectivization.mapEquiv e.symm z.1 ∈ S}
      (fun z ↦ ((QuadraticForm.kleinSegreEquiv F).symm z).2)
      (fun b ↦ (Projectivization.kleinRightRuling b : Set (ℙ F (Fin 4 → F))))
      (fun b z ↦ mem_kleinRightRuling_iff_kleinSegreEquiv_snd z b) hR_quad b₁ b₂
  refine ⟨fun hcard ↦ ?_, ?_⟩
  · obtain ⟨hS_img, hcard₀, hno₀⟩ := pull_hyperbolic_props e₀ he₀ hS hno
    rcases (ncard_kleinQuadric_three_eq_iff_of_no_three_pairwise_adj hno₀).mp
      (hcard₀ ▸ hcard) with ⟨a₁, a₂, ha12, hiff⟩ | ⟨b₁, b₂, hb12, hiff⟩
    · exact ⟨e₀, he₀, Or.inl ⟨a₁, a₂, ha12, hS_img.trans ((hleft e₀ a₁ a₂).mp hiff)⟩⟩
    · exact ⟨e₀, he₀, Or.inr ⟨b₁, b₂, hb12, hS_img.trans ((hright e₀ b₁ b₂).mp hiff)⟩⟩
  · rintro ⟨e, he, (⟨a₁, a₂, ha12, hS_eq⟩ | ⟨b₁, b₂, hb12, hS_eq⟩)⟩
    · obtain ⟨hS_img, hcard₀, hno₀⟩ := pull_hyperbolic_props e he hS hno
      rw [hcard₀]
      exact (ncard_kleinQuadric_three_eq_iff_of_no_three_pairwise_adj hno₀).mpr
        (Or.inl ⟨a₁, a₂, ha12, (hleft e a₁ a₂).mpr (hS_img.symm.trans hS_eq)⟩)
    · obtain ⟨hS_img, hcard₀, hno₀⟩ := pull_hyperbolic_props e he hS hno
      rw [hcard₀]
      exact (ncard_kleinQuadric_three_eq_iff_of_no_three_pairwise_adj hno₀).mpr
        (Or.inr ⟨b₁, b₂, hb12, (hright e b₁ b₂).mpr (hS_img.symm.trans hS_eq)⟩)

end GridLemma

end Papers.arxiv_2405_11584
