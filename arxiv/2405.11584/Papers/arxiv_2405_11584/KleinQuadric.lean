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

public import Papers.arxiv_2405_11584.HyperbolicSection

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Klein Quadric Intersection Bounds

This module formalizes the geometric intersection bounds on the hyperbolic Klein quadric
$Q^+(5, F) \subset \mathbb{P}^5(F)$ over arbitrary fields $F$ (including characteristic $2$ and
$\mathbb{F}_2$), building on `HyperbolicSection`:

1. **Conic plane bound and three-point common perpendicular bound (Case 1)**:
   `ncard_projectiveQuadric_le_of_no_isotropic_plane`, `finrank_span_three_of_pairwise_adj`, and
   `ncard_common_perp_le_of_three_pairwise_adj`.
2. **Secant-line orthogonal section bound (Case 2.1)**:
   `ncard_secantPerp_le_of_no_three_pairwise_adj`.

## Main declarations

- `Papers.«arxiv-2405.11584».ncard_projectiveQuadric_le_of_no_isotropic_plane`
- `Papers.«arxiv-2405.11584».finrank_span_three_of_pairwise_adj`,
  `Papers.«arxiv-2405.11584».ncard_common_perp_le_of_three_pairwise_adj`
- `Papers.«arxiv-2405.11584».ncard_secantPerp_le_of_no_three_pairwise_adj`

## Source correspondence

- `main.tex` (Section 4):
  - Case 1 and Case 2.1 in the proof of the treewidth theorem for $K_q(4, 2, 1)$:
    `ncard_projectiveQuadric_le_of_no_isotropic_plane`,
    `ncard_common_perp_le_of_three_pairwise_adj`,
    `ncard_secantPerp_le_of_no_three_pairwise_adj`.

## Formalization Notes

None.
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_2405_11584

/-! ### 1. Conic plane bound and three-point common perpendicular bound -/

section ConicAndCommonPerp

variable {F : Type*} [Field F]

private lemma quadric_span_pair_isotropic {v₁ v₂ : Fin 6 → F}
    (hv₁ : kleinSixForm F v₁ = 0) (hv₂ : kleinSixForm F v₂ = 0)
    (hpol : QuadraticMap.polar (kleinSixForm F) v₁ v₂ = 0) :
    ∀ x ∈ Submodule.span F {v₁, v₂}, kleinSixForm F x = 0 := by
  intro x hx
  rw [Submodule.mem_span_pair] at hx
  obtain ⟨a, b, rfl⟩ := hx
  rw [QuadraticMap.map_add (kleinSixForm F), QuadraticMap.map_smul, QuadraticMap.map_smul,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hv₁, hv₂, hpol]
  simp

private lemma not_arePolarOrthogonal_of_no_isotropic_plane
    {W : Submodule F (Fin 6 → F)}
    (hno : ∀ M ≤ W, Module.finrank F M = 2 → ∃ x ∈ M, kleinSixForm F x ≠ 0)
    {p r : Projectivization.projectiveQuadric (kleinSixForm F)}
    (hp : p.1.submodule ≤ W) (hr : r.1.submodule ≤ W) (hne : p ≠ r) :
    ¬ Projectivization.ArePolarOrthogonal (kleinSixForm F) p.1 r.1 := by
  intro hpol
  have hne1 : p.1 ≠ r.1 := fun h ↦ hne (Subtype.ext h)
  have hdisj : p.1.submodule ⊓ r.1.submodule = ⊥ := submodule_inf_eq_bot_of_ne hne1
  have hdimM : Module.finrank F ↥(p.1.submodule ⊔ r.1.submodule) = 2 := by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq p.1.submodule r.1.submodule
    rw [p.1.finrank_submodule, r.1.finrank_submodule, hdisj, finrank_bot, add_zero] at hgr
    exact hgr
  have hMW : p.1.submodule ⊔ r.1.submodule ≤ W := sup_le hp hr
  obtain ⟨x, hxM, hx0⟩ := hno (p.1.submodule ⊔ r.1.submodule) hMW hdimM
  have hsp : p.1.submodule ⊔ r.1.submodule = Submodule.span F {p.1.rep, r.1.rep} := by
    rw [submodule_eq_span_rep p.1, submodule_eq_span_rep r.1, ← Submodule.span_insert]
  rw [hsp] at hxM
  exact hx0 (quadric_span_pair_isotropic
    ((Projectivization.mem_projectiveQuadric_iff_rep).mp p.2)
    ((Projectivization.mem_projectiveQuadric_iff_rep).mp r.2)
    ((Projectivization.arePolarOrthogonal_iff_rep).mp hpol) x hxM)

/-- **Conic plane bound**: a `3`-dimensional subspace `W ≤ Fin 6 → F` containing no
`2`-dimensional totally isotropic subspace contains at most `q + 1` points of `Q^+(5, q)`. -/
theorem ncard_projectiveQuadric_le_of_no_isotropic_plane [Fintype F]
    {W : Submodule F (Fin 6 → F)} (hdim : Module.finrank F W = 3)
    (hno : ∀ M ≤ W, Module.finrank F M = 2 → ∃ x ∈ M, kleinSixForm F x ≠ 0) :
    {p : Projectivization.projectiveQuadric (kleinSixForm F) | p.1.submodule ≤ W}.ncard ≤
      Fintype.card F + 1 := by
  classical
  let S : Set (Projectivization.projectiveQuadric (kleinSixForm F)) := {p | p.1.submodule ≤ W}
  change S.ncard ≤ Fintype.card F + 1
  by_cases hS : S = ∅
  · simp [hS]
  obtain ⟨p₀, hp₀⟩ := Set.nonempty_iff_ne_empty.mpr hS
  have hp₀_rep : p₀.1.rep ∈ W := by
    have hle : F ∙ p₀.1.rep ≤ W := submodule_eq_span_rep p₀.1 ▸ (hp₀ : p₀.1.submodule ≤ W)
    exact hle (Submodule.mem_span_singleton_self _)
  let φ : W →ₗ[F] F :=
    { toFun := fun w ↦ QuadraticMap.polar (kleinSixForm F) p₀.1.rep w.1
      map_add' := fun x y ↦ QuadraticMap.polar_add_right _ _ _ _
      map_smul' := fun c x ↦ QuadraticMap.polar_smul_right _ _ _ _ }
  by_cases hφ : φ = 0
  · have hsub_sing : S ⊆ {p₀} := by
      intro p hp
      by_contra hne
      have hp_rep : p.1.rep ∈ W := by
        have hle : F ∙ p.1.rep ≤ W := submodule_eq_span_rep p.1 ▸ (hp : p.1.submodule ≤ W)
        exact hle (Submodule.mem_span_singleton_self _)
      have hpol : Projectivization.ArePolarOrthogonal (kleinSixForm F) p₀.1 p.1 := by
        rw [Projectivization.arePolarOrthogonal_iff_rep]
        exact LinearMap.congr_fun hφ ⟨p.1.rep, hp_rep⟩
      exact not_arePolarOrthogonal_of_no_isotropic_plane hno hp₀ hp (Ne.symm hne) hpol
    exact (Set.ncard_le_ncard hsub_sing (Set.toFinite _)).trans
      (by rw [Set.ncard_singleton]; omega)
  · let T : Submodule F (Fin 6 → F) := (LinearMap.ker φ).map W.subtype
    have hTW : T ≤ W := Submodule.map_subtype_le _ _
    have hdimT : Module.finrank F T = 2 := by
      rw [Submodule.finrank_map_subtype_eq]
      have hrange : LinearMap.range φ = ⊤ := by
        have hex : ∃ w, φ w ≠ 0 := by
          by_contra h; push Not at h; exact hφ (LinearMap.ext h)
        obtain ⟨w, hw⟩ := hex
        rw [Submodule.eq_top_iff']
        intro c
        refine ⟨(c * (φ w)⁻¹) • w, ?_⟩
        rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw, mul_one]
      have hrk := LinearMap.finrank_range_add_finrank_ker φ
      rw [hrange, finrank_top, Module.finrank_self, hdim] at hrk
      omega
    have hp₀T : p₀.1.submodule ≤ T := by
      rw [submodule_eq_span_rep p₀.1, Submodule.span_singleton_le_iff_mem]
      refine ⟨⟨p₀.1.rep, hp₀_rep⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      change QuadraticMap.polar (kleinSixForm F) p₀.1.rep p₀.1.rep = 0
      rw [QuadraticMap.polar_self, (Projectivization.mem_projectiveQuadric_iff_rep).mp p₀.2,
        smul_zero]
    let S' : Set (Projectivization.projectiveQuadric (kleinSixForm F)) := S \ {p₀}
    have hnot_T : ∀ p ∈ S', ¬ (p.1.submodule ≤ T) := by
      rintro p ⟨hpS, hp_ne⟩ hpT
      have hne : p ≠ p₀ := hp_ne
      obtain ⟨⟨w, hw⟩, hker, hw_rep⟩ := hpT (by
        rw [submodule_eq_span_rep p.1]
        exact Submodule.mem_span_singleton_self _)
      have hpol : Projectivization.ArePolarOrthogonal (kleinSixForm F) p₀.1 p.1 := by
        rw [Projectivization.arePolarOrthogonal_iff_rep]
        change QuadraticMap.polar (kleinSixForm F) p₀.1.rep p.1.rep = 0
        rw [← hw_rep]
        exact LinearMap.mem_ker.mp hker
      exact not_arePolarOrthogonal_of_no_isotropic_plane hno hp₀ hpS hne.symm hpol
    have hjoin_mem : ∀ p ∈ S', p₀.1.submodule ≤ p₀.1.submodule ⊔ p.1.submodule ∧
        p₀.1.submodule ⊔ p.1.submodule ≤ W ∧
        Module.finrank F ↥(p₀.1.submodule ⊔ p.1.submodule) =
          Module.finrank F p₀.1.submodule + 1 := by
      rintro p ⟨hpS, hp_ne⟩
      have hne1 : p₀.1 ≠ p.1 := fun h ↦ hp_ne (Subtype.ext h.symm)
      have hdisj : p₀.1.submodule ⊓ p.1.submodule = ⊥ := submodule_inf_eq_bot_of_ne hne1
      refine ⟨le_sup_left, sup_le hp₀ hpS, ?_⟩
      have hgr := Submodule.finrank_sup_add_finrank_inf_eq p₀.1.submodule p.1.submodule
      rwa [p.1.finrank_submodule, hdisj, finrank_bot, add_zero] at hgr
    let lineFinset : Finset (Submodule F (Fin 6 → F)) :=
      (Finset.univ.filter fun L : Submodule F (Fin 6 → F) ↦
        p₀.1.submodule ≤ L ∧ L ≤ W ∧ Module.finrank F L = Module.finrank F p₀.1.submodule + 1).erase
        T
    have hcard_lineFinset : lineFinset.card = Fintype.card F := by
      have hmemT : T ∈ Finset.univ.filter fun L : Submodule F (Fin 6 → F) ↦
          p₀.1.submodule ≤ L ∧ L ≤ W ∧
            Module.finrank F L = Module.finrank F p₀.1.submodule + 1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hp₀T, hTW, by rw [hdimT, p₀.1.finrank_submodule]⟩
      rw [Finset.card_erase_of_mem hmemT, Submodule.card_le_and_le_and_finrank_eq hp₀ 1,
        hdim, p₀.1.finrank_submodule]
      set q := Fintype.card F
      have hq : qBinom q (3 - 1) 1 = q + 1 := by
        rw [show (3 - 1 : ℕ) = 2 by rfl, qBinom_one_right q 2, Finset.sum_range_succ,
          Finset.sum_range_one]
        ring
      omega
    have hSfin : S.Finite := Set.toFinite S
    let SAll : Finset (Projectivization.projectiveQuadric (kleinSixForm F)) := hSfin.toFinset
    let SFinset : Finset (Projectivization.projectiveQuadric (kleinSixForm F)) := SAll.erase p₀
    have hcard_SFinset : SFinset.card ≤ lineFinset.card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ p₀.1.submodule ⊔ p.1.submodule) ?_ ?_
      · intro p hp
        simp only [SFinset, SAll, Finset.mem_coe, Finset.mem_erase, Set.Finite.mem_toFinset] at hp
        have hpS' : p ∈ S' := ⟨hp.2, hp.1⟩
        simp only [lineFinset, Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
          true_and]
        refine ⟨fun heq ↦ hnot_T p hpS' (heq ▸ le_sup_right), hjoin_mem p hpS'⟩
      · intro p₁ hp₁ p₂ hp₂ hsup_eq
        dsimp only at hsup_eq
        simp only [SFinset, SAll, Finset.mem_coe, Finset.mem_erase,
          Set.Finite.mem_toFinset] at hp₁ hp₂
        by_contra hne12
        have hp₂_le : p₂.1.submodule ≤ p₀.1.submodule ⊔ p₁.1.submodule := hsup_eq ▸ le_sup_right
        have hsp : p₀.1.submodule ⊔ p₁.1.submodule = Submodule.span F {p₀.1.rep, p₁.1.rep} := by
          rw [submodule_eq_span_rep p₀.1, submodule_eq_span_rep p₁.1, ← Submodule.span_insert]
        have hp₂_mem : p₂.1.rep ∈ Submodule.span F {p₀.1.rep, p₁.1.rep} := by
          rw [← hsp]
          exact hp₂_le
            (by rw [submodule_eq_span_rep p₂.1]; exact Submodule.mem_span_singleton_self _)
        obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hp₂_mem
        have ha : a ≠ 0 := by
          rintro rfl
          rw [zero_smul, zero_add] at hab
          have hmk : p₂.1 = p₁.1 := by
            rw [← p₂.1.mk_rep, ← p₁.1.mk_rep, Projectivization.mk_eq_mk_iff']
            exact ⟨b, hab⟩
          exact hne12 (Subtype.ext hmk.symm)
        have hb : b ≠ 0 := by
          rintro rfl
          rw [zero_smul, add_zero] at hab
          have hmk : p₂.1 = p₀.1 := by
            rw [← p₂.1.mk_rep, ← p₀.1.mk_rep, Projectivization.mk_eq_mk_iff']
            exact ⟨a, hab⟩
          exact hp₂.1 (Subtype.ext hmk)
        have hQ2 : kleinSixForm F p₂.1.rep = 0 :=
          (Projectivization.mem_projectiveQuadric_iff_rep).mp p₂.2
        rw [← hab, QuadraticMap.map_add (kleinSixForm F), QuadraticMap.map_smul,
          QuadraticMap.map_smul, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
          (Projectivization.mem_projectiveQuadric_iff_rep).mp p₀.2,
          (Projectivization.mem_projectiveQuadric_iff_rep).mp p₁.2] at hQ2
        simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at hQ2
        have hpol0 : QuadraticMap.polar (kleinSixForm F) p₀.1.rep p₁.1.rep = 0 := by
          have hmul : (a * b) * QuadraticMap.polar (kleinSixForm F) p₀.1.rep p₁.1.rep = 0 := by
            linear_combination hQ2
          exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero ha hb)
        exact not_arePolarOrthogonal_of_no_isotropic_plane hno hp₀ hp₁.2 (Ne.symm hp₁.1)
          ((Projectivization.arePolarOrthogonal_iff_rep).mpr hpol0)
    have hp₀_mem : p₀ ∈ SAll := hSfin.mem_toFinset.mpr hp₀
    have hcard_erase := Finset.card_erase_add_one hp₀_mem
    change SFinset.card + 1 = SAll.card at hcard_erase
    dsimp only [SAll] at hcard_erase
    rw [Set.ncard_eq_toFinset_card S hSfin]
    omega

private lemma coeffs_eq_zero_of_pairwise_adj_perp
    {p₁ p₂ p₃ : Projectivization.projectiveQuadric (kleinSixForm F)}
    (h₁₂ : (kleinQuadricGraph F).Adj p₁ p₂) (h₁₃ : (kleinQuadricGraph F).Adj p₁ p₃)
    (h₂₃ : (kleinQuadricGraph F).Adj p₂ p₃) {c₀ c₁ c₂ : F}
    (hp₁ : QuadraticMap.polar (kleinSixForm F) p₁.1.rep
      (c₀ • p₁.1.rep + c₁ • p₂.1.rep + c₂ • p₃.1.rep) = 0)
    (hp₂ : QuadraticMap.polar (kleinSixForm F) p₂.1.rep
      (c₀ • p₁.1.rep + c₁ • p₂.1.rep + c₂ • p₃.1.rep) = 0)
    (hQ : kleinSixForm F (c₀ • p₁.1.rep + c₁ • p₂.1.rep + c₂ • p₃.1.rep) = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have ha : QuadraticMap.polar (kleinSixForm F) p₁.1.rep p₂.1.rep ≠ 0 := by
    simpa [kleinQuadricGraph_adj, Projectivization.arePolarOrthogonal_iff_rep] using h₁₂
  have hb : QuadraticMap.polar (kleinSixForm F) p₁.1.rep p₃.1.rep ≠ 0 := by
    simpa [kleinQuadricGraph_adj, Projectivization.arePolarOrthogonal_iff_rep] using h₁₃
  have hc : QuadraticMap.polar (kleinSixForm F) p₂.1.rep p₃.1.rep ≠ 0 := by
    simpa [kleinQuadricGraph_adj, Projectivization.arePolarOrthogonal_iff_rep] using h₂₃
  have hQ₁ : kleinSixForm F p₁.1.rep = 0 :=
    (Projectivization.mem_projectiveQuadric_iff_rep).mp p₁.2
  have hQ₂ : kleinSixForm F p₂.1.rep = 0 :=
    (Projectivization.mem_projectiveQuadric_iff_rep).mp p₂.2
  have hQ₃ : kleinSixForm F p₃.1.rep = 0 :=
    (Projectivization.mem_projectiveQuadric_iff_rep).mp p₃.2
  simp only [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
    QuadraticMap.polar_self, hQ₁, smul_zero, smul_eq_mul, mul_zero, zero_add] at hp₁
  simp only [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
    QuadraticMap.polar_self, hQ₂, smul_zero, smul_eq_mul, mul_zero, add_zero] at hp₂
  rw [QuadraticMap.polar_comm (kleinSixForm F) p₂.1.rep p₁.1.rep] at hp₂
  simp only [QuadraticMap.map_add (kleinSixForm F), QuadraticMap.map_smul, hQ₁, hQ₂, hQ₃,
    QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, smul_eq_mul, mul_zero, zero_add, add_zero] at hQ
  have h12 : c₁ * c₂ * QuadraticMap.polar (kleinSixForm F) p₂.1.rep p₃.1.rep = 0 := by
    linear_combination hQ - c₀ * hp₁
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h12).resolve_right hc) with rfl | rfl
  · rw [zero_mul, zero_add] at hp₁
    have hc₂ : c₂ = 0 := (mul_eq_zero.mp hp₁).resolve_right hb
    rw [hc₂, zero_mul, add_zero] at hp₂
    exact ⟨(mul_eq_zero.mp hp₂).resolve_right ha, rfl, hc₂⟩
  · rw [zero_mul, add_zero] at hp₁ hp₂
    exact ⟨(mul_eq_zero.mp hp₂).resolve_right ha, (mul_eq_zero.mp hp₁).resolve_right ha, rfl⟩

/-- For three pairwise adjacent vertices `p₁, p₂, p₃` in `kleinQuadricGraph F`, the span
`p₁.1.submodule ⊔ p₂.1.submodule ⊔ p₃.1.submodule` has dimension `3`. -/
theorem finrank_span_three_of_pairwise_adj
    {p₁ p₂ p₃ : Projectivization.projectiveQuadric (kleinSixForm F)}
    (h₁₂ : (kleinQuadricGraph F).Adj p₁ p₂) (h₁₃ : (kleinQuadricGraph F).Adj p₁ p₃)
    (h₂₃ : (kleinQuadricGraph F).Adj p₂ p₃) :
    Module.finrank F ↥(p₁.1.submodule ⊔ p₂.1.submodule ⊔ p₃.1.submodule) = 3 := by
  have hli : LinearIndependent F ![p₁.1.rep, p₂.1.rep, p₃.1.rep] := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    have hz : c 0 • p₁.1.rep + c 1 • p₂.1.rep + c 2 • p₃.1.rep = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hsum
    obtain ⟨hc0, hc1, hc2⟩ := coeffs_eq_zero_of_pairwise_adj_perp h₁₂ h₁₃ h₂₃
      (by rw [hz, QuadraticMap.polar_zero_right])
      (by rw [hz, QuadraticMap.polar_zero_right])
      (by rw [hz, map_zero])
    intro i; fin_cases i <;> assumption
  have hsp : p₁.1.submodule ⊔ p₂.1.submodule ⊔ p₃.1.submodule =
      Submodule.span F (Set.range ![p₁.1.rep, p₂.1.rep, p₃.1.rep]) := by
    rw [submodule_eq_span_rep p₁.1, submodule_eq_span_rep p₂.1, submodule_eq_span_rep p₃.1,
      Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Set.singleton_union, sup_assoc, ← Submodule.span_insert,
      ← Submodule.span_insert]
  rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]

/-- If `p₁, p₂, p₃` are pairwise adjacent in `kleinQuadricGraph F`, their common polar
orthogonal contains at most `q + 1` points of `Q^+(5, q)`. -/
theorem ncard_common_perp_le_of_three_pairwise_adj [Fintype F]
    {p₁ p₂ p₃ : Projectivization.projectiveQuadric (kleinSixForm F)}
    (h₁₂ : (kleinQuadricGraph F).Adj p₁ p₂) (h₁₃ : (kleinQuadricGraph F).Adj p₁ p₃)
    (h₂₃ : (kleinQuadricGraph F).Adj p₂ p₃) :
    {p : Projectivization.projectiveQuadric (kleinSixForm F) |
      p.1.submodule ≤ kleinSixPerp F (p₁.1.submodule ⊔ p₂.1.submodule ⊔ p₃.1.submodule)}.ncard ≤
      Fintype.card F + 1 := by
  let π := p₁.1.submodule ⊔ p₂.1.submodule ⊔ p₃.1.submodule
  have hdimπ : Module.finrank F π = 3 := finrank_span_three_of_pairwise_adj h₁₂ h₁₃ h₂₃
  have hdim_perp : Module.finrank F (kleinSixPerp F π) = 3 := by
    have h := finrank_kleinSixPerp_add_finrank π
    omega
  refine ncard_projectiveQuadric_le_of_no_isotropic_plane hdim_perp ?_
  intro M hMperp hdimM
  by_contra hiso
  push Not at hiso
  have hdisj : M ⊓ π = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z ⟨hzM, hzπ⟩
    have hzperp : z ∈ kleinSixPerp F π := hMperp hzM
    have hzQ : kleinSixForm F z = 0 := hiso z hzM
    have hsp : π = Submodule.span F {p₁.1.rep, p₂.1.rep, p₃.1.rep} := by
      dsimp only [π]
      rw [submodule_eq_span_rep p₁.1, submodule_eq_span_rep p₂.1, submodule_eq_span_rep p₃.1,
        sup_assoc, ← Submodule.span_insert, ← Submodule.span_insert]
    have hzπ' : z ∈ Submodule.span F (insert p₁.1.rep {p₂.1.rep, p₃.1.rep}) := hsp ▸ hzπ
    rw [Submodule.mem_span_insert] at hzπ'
    obtain ⟨c₀, y, hy, rfl⟩ := hzπ'
    rw [Submodule.mem_span_pair] at hy
    obtain ⟨c₁, c₂, rfl⟩ := hy
    have hp₁ : QuadraticMap.polar (kleinSixForm F) p₁.1.rep
        (c₀ • p₁.1.rep + c₁ • p₂.1.rep + c₂ • p₃.1.rep) = 0 := by
      rw [add_assoc, QuadraticMap.polar_comm]
      exact (mem_kleinSixPerp_iff.mp hzperp) p₁.1.rep
        ((le_sup_left : p₁.1.submodule ≤ p₁.1.submodule ⊔ p₂.1.submodule).trans le_sup_left (by
          rw [submodule_eq_span_rep p₁.1]; exact Submodule.mem_span_singleton_self _))
    have hp₂ : QuadraticMap.polar (kleinSixForm F) p₂.1.rep
        (c₀ • p₁.1.rep + c₁ • p₂.1.rep + c₂ • p₃.1.rep) = 0 := by
      rw [add_assoc, QuadraticMap.polar_comm]
      exact (mem_kleinSixPerp_iff.mp hzperp) p₂.1.rep
        ((le_sup_right : p₂.1.submodule ≤ p₁.1.submodule ⊔ p₂.1.submodule).trans le_sup_left (by
          rw [submodule_eq_span_rep p₂.1]; exact Submodule.mem_span_singleton_self _))
    obtain ⟨rfl, rfl, rfl⟩ := coeffs_eq_zero_of_pairwise_adj_perp h₁₂ h₁₃ h₂₃ hp₁ hp₂
      (by simpa [add_assoc] using hzQ)
    simp
  have hdim_sup : Module.finrank F ↥(M ⊔ π) = 5 := by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq M π
    rw [hdimM, hdimπ, hdisj, finrank_bot, add_zero] at hgr
    exact hgr
  have hdim_perp2 : Module.finrank F (kleinSixPerp F (M ⊔ π)) = 1 := by
    have h := finrank_kleinSixPerp_add_finrank (M ⊔ π)
    omega
  have hM_le : M ≤ kleinSixPerp F (M ⊔ π) := by
    rw [kleinSixPerp_sup]
    refine le_inf (fun u hu v hv ↦ ?_) hMperp
    have huv := hiso (u + v) (M.add_mem hu hv)
    rw [QuadraticMap.polar, huv, hiso u hu, hiso v hv, sub_zero, sub_zero]
  have hle2 : Module.finrank F M ≤ Module.finrank F (kleinSixPerp F (M ⊔ π)) :=
    Submodule.finrank_mono hM_le
  omega

end ConicAndCommonPerp

/-! ### 2. Secant-line orthogonal section bound -/

section SecantSectionBound

variable {F : Type*} [Field F]

/-- Any subset `Y` of the hyperbolic `3`-space section
`kleinSixPerp F (p₁.1.submodule ⊔ p₂.1.submodule)` with no three pairwise adjacent vertices in
`kleinQuadricGraph F` has at most `2 * (q + 1)` vertices. -/
theorem ncard_secantPerp_le_of_no_three_pairwise_adj [Fintype F]
    {p₁ p₂ : Projectivization.projectiveQuadric (kleinSixForm F)}
    (hadj : (kleinQuadricGraph F).Adj p₁ p₂)
    {Y : Set (Projectivization.projectiveQuadric (kleinSixForm F))}
    (hY_perp : ∀ p ∈ Y, p.1.submodule ≤ kleinSixPerp F (p₁.1.submodule ⊔ p₂.1.submodule))
    (hno : ∀ u ∈ Y, ∀ v ∈ Y, ∀ w ∈ Y,
      ¬ ((kleinQuadricGraph F).Adj u v ∧ (kleinQuadricGraph F).Adj u w ∧
         (kleinQuadricGraph F).Adj v w)) :
    Y.ncard ≤ 2 * (Fintype.card F + 1) := by
  classical
  let e := secantPerpSegreEquiv hadj
  let Ysub : Set {p : Projectivization.projectiveQuadric (kleinSixForm F) |
      p.1.submodule ≤ kleinSixPerp F (p₁.1.submodule ⊔ p₂.1.submodule)} :=
    {p | p.1 ∈ Y}
  have hcard1 : Y.ncard = Ysub.ncard := by
    refine Set.ncard_congr (fun p hp ↦ ⟨p, hY_perp p hp⟩) (fun _ hp ↦ hp)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun q hq ↦ ⟨q.1, hq, Subtype.ext rfl⟩)
  let S : Set (Projectivization.projectiveQuadric (QuadraticForm.kleinQuadric F)) :=
    (QuadraticForm.kleinSegreEquiv F) '' (e.symm '' Ysub)
  have hcard2 : Ysub.ncard = S.ncard := by
    rw [← Set.ncard_image_of_injective Ysub e.symm.injective,
      ← Set.ncard_image_of_injective (e.symm '' Ysub) (QuadraticForm.kleinSegreEquiv F).injective]
  rw [hcard1, hcard2, ← Nat.card_eq_fintype_card]
  refine ncard_kleinQuadric_three_le_of_no_three_pairwise_adj ?_
  rintro u ⟨x, ⟨px, hpx, rfl⟩, rfl⟩ v ⟨y, ⟨py, hpy, rfl⟩, rfl⟩ w ⟨z, ⟨pz, hpz, rfl⟩, rfl⟩
  have h := hno px.1 hpx py.1 hpy pz.1 hpz
  have hpx' : e (e.symm px) = px := e.apply_symm_apply px
  have hpy' : e (e.symm py) = py := e.apply_symm_apply py
  have hpz' : e (e.symm pz) = pz := e.apply_symm_apply pz
  rw [← hpx', ← hpy', ← hpz'] at h
  dsimp only [e] at h
  simp only [secantPerpSegreEquiv_adj_iff] at h
  rw [← QuadraticForm.kleinSegreEmbedding_kleinSegreEquiv_symm _,
    ← QuadraticForm.kleinSegreEmbedding_kleinSegreEquiv_symm _,
    ← QuadraticForm.kleinSegreEmbedding_kleinSegreEquiv_symm _,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    ← Prod.eta (e.symm px), ← Prod.eta (e.symm py), ← Prod.eta (e.symm pz),
    QuadraticForm.arePolarOrthogonal_kleinSegreEmbedding_iff,
    QuadraticForm.arePolarOrthogonal_kleinSegreEmbedding_iff,
    QuadraticForm.arePolarOrthogonal_kleinSegreEmbedding_iff]
  tauto

end SecantSectionBound

end Papers.arxiv_2405_11584
