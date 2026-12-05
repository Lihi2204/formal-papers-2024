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

public import Mathlib.LinearAlgebra.Dual.Defs
public import Papers.arxiv_2405_11584.HyperbolicSection

import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Secant Plane Pairs on the Klein Quadric and Segre Hyperplane Factorization

This module defines the `IsSecantPlanePair` predicate for a `3`-dimensional subspace meeting the
hyperbolic Klein quadric $Q^+(5, F)$ in two intersecting isotropic lines, proves its cardinality,
adjacency, and spanning/Property (E) consequences, and establishes the Segre hyperplane determinant
and bilinear factorization lemmas used in `SecantPlaneExistence`.

## Main declarations

- `Papers.«arxiv-2405.11584».IsSecantPlanePair`
- `Papers.«arxiv-2405.11584».IsSecantPlanePair.ncard_eq`,
  `Papers.«arxiv-2405.11584».IsSecantPlanePair.adj_between_lines`,
  `Papers.«arxiv-2405.11584».IsSecantPlanePair.not_adj_same_line`,
  `Papers.«arxiv-2405.11584».IsSecantPlanePair.span_three_and_property_E`
- `Papers.«arxiv-2405.11584».det_eq_zero_of_ncard_segre_gt`,
  `Papers.«arxiv-2405.11584».exists_bilinear_factor_of_det_eq_zero`,
  `Papers.«arxiv-2405.11584».linearIndependent_segre_triple`

## Source correspondence

- `main.tex` (Section 4):
  - Case 2.2 secant plane-pair geometry and Property (E) in the proof of the treewidth theorem
    for $K_q(4, 2, 1)$.

## Formalization Notes

None.
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_2405_11584

/-! ### 1. Secant plane pairs and Property (E) -/

section SecantPlanePairAPI

variable {F : Type*} [Field F]

private lemma eq_of_submodule_le {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {p r : ℙ K V} (hle : p.submodule ≤ r.submodule) : p = r := by
  by_contra hne
  have hbot := submodule_inf_eq_bot_of_ne hne
  rw [inf_eq_left.mpr hle] at hbot
  have h1 := p.finrank_submodule
  rw [hbot, finrank_bot] at h1
  omega

variable (F) in
/-- Predicate recording that a `3`-dimensional subspace `π ≤ Fin 6 → F` meets `Q^+(5, F)` in the
union of two `2`-dimensional totally isotropic subspaces `L₁` and `L₂` intersecting in `z`. -/
@[expose] def IsSecantPlanePair
    (π L₁ L₂ : Submodule F (Fin 6 → F))
    (z : Projectivization.projectiveQuadric (kleinSixForm F)) : Prop :=
  Module.finrank F π = 3 ∧
  Module.finrank F L₁ = 2 ∧ Module.finrank F L₂ = 2 ∧
  L₁ ⊔ L₂ = π ∧ L₁ ⊓ L₂ = z.1.submodule ∧
  (∀ x ∈ L₁, kleinSixForm F x = 0) ∧
  (∀ x ∈ L₂, kleinSixForm F x = 0) ∧
  {p : Projectivization.projectiveQuadric (kleinSixForm F) | p.1.submodule ≤ π} =
    {p | p.1.submodule ≤ L₁ ∨ p.1.submodule ≤ L₂}

private lemma ncard_quadric_of_isotropic_line [Fintype F]
    {L : Submodule F (Fin 6 → F)} (hdim : Module.finrank F L = 2)
    (hiso : ∀ x ∈ L, kleinSixForm F x = 0) :
    {p : Projectivization.projectiveQuadric (kleinSixForm F) | p.1.submodule ≤ L}.ncard =
      Fintype.card F + 1 := by
  let e : ℙ F L ≃ {p : Projectivization.projectiveQuadric (kleinSixForm F) | p.1.submodule ≤ L} :=
    (Equiv.subtypeUnivEquiv (fun q : ℙ F L ↦ hiso q.rep.1 q.rep.2)).symm.trans
      (submoduleQuadricEquiv L)
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, natCard_proj_eq_add_one F L hdim]

/-- A secant plane meeting `Q^+(5, q)` in two intersecting lines contains `2 * q + 1` points of
`Q^+(5, q)`. -/
theorem IsSecantPlanePair.ncard_eq [Fintype F]
    {π L₁ L₂ : Submodule F (Fin 6 → F)}
    {z : Projectivization.projectiveQuadric (kleinSixForm F)}
    (h : IsSecantPlanePair F π L₁ L₂ z) :
    {p : Projectivization.projectiveQuadric (kleinSixForm F) | p.1.submodule ≤ π}.ncard =
      2 * Fintype.card F + 1 := by
  rcases h with ⟨_, hdim1, hdim2, _, hinter, hiso1, hiso2, hset⟩
  let A₁ : Set (Projectivization.projectiveQuadric (kleinSixForm F)) :=
    {p | p.1.submodule ≤ L₁}
  let A₂ : Set (Projectivization.projectiveQuadric (kleinSixForm F)) :=
    {p | p.1.submodule ≤ L₂}
  have hA1 : A₁.ncard = Fintype.card F + 1 := ncard_quadric_of_isotropic_line hdim1 hiso1
  have hA2 : A₂.ncard = Fintype.card F + 1 := ncard_quadric_of_isotropic_line hdim2 hiso2
  have hinter_eq : A₁ ∩ A₂ = {z} := by
    ext p
    simp only [A₁, A₂, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, ← le_inf_iff,
      hinter]
    refine ⟨fun hle ↦ Subtype.ext (eq_of_submodule_le hle), ?_⟩
    rintro rfl
    exact le_rfl
  have hunion : {p : Projectivization.projectiveQuadric (kleinSixForm F) | p.1.submodule ≤ π} =
      A₁ ∪ A₂ := hset
  have hadd := Set.ncard_union_add_ncard_inter A₁ A₂ (Set.toFinite A₁) (Set.toFinite A₂)
  rw [← hunion, hinter_eq, Set.ncard_singleton, hA1, hA2] at hadd
  omega

/-- Any two points on different lines of `IsSecantPlanePair` away from the intersection `z` are
adjacent in `kleinQuadricGraph F`. -/
theorem IsSecantPlanePair.adj_between_lines
    {π L₁ L₂ : Submodule F (Fin 6 → F)}
    {z : Projectivization.projectiveQuadric (kleinSixForm F)}
    (h : IsSecantPlanePair F π L₁ L₂ z)
    {u v : Projectivization.projectiveQuadric (kleinSixForm F)}
    (hu : u.1.submodule ≤ L₁) (huz : u ≠ z)
    (hv : v.1.submodule ≤ L₂) (hvz : v ≠ z) :
    (kleinQuadricGraph F).Adj u v := by
  rcases h with ⟨_, _, _, hsup, hinter, _, _, hset⟩
  rw [kleinQuadricGraph_adj, Projectivization.arePolarOrthogonal_iff_rep]
  intro hpol
  have hu_rep : u.1.rep ∈ L₁ :=
    (submodule_eq_span_rep u.1 ▸ hu) (Submodule.mem_span_singleton_self _)
  have hv_rep : v.1.rep ∈ L₂ :=
    (submodule_eq_span_rep v.1 ▸ hv) (Submodule.mem_span_singleton_self _)
  have hQ_add : kleinSixForm F (u.1.rep + v.1.rep) = 0 := by
    rw [QuadraticMap.map_add (kleinSixForm F),
      (Projectivization.mem_projectiveQuadric_iff_rep).mp u.2,
      (Projectivization.mem_projectiveQuadric_iff_rep).mp v.2, hpol, add_zero, add_zero]
  have huv_ne : u.1.rep + v.1.rep ≠ 0 := by
    intro h0
    have hu_eq : u.1.rep = (-1 : F) • v.1.rep := by
      rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left h0
    have hvu : u.1.submodule ≤ L₂ := by
      rw [submodule_eq_span_rep u.1, Submodule.span_singleton_le_iff_mem, hu_eq]
      exact L₂.smul_mem (-1) hv_rep
    exact huz (Subtype.ext (eq_of_submodule_le (hinter ▸ le_inf hu hvu)))
  let w : Projectivization.projectiveQuadric (kleinSixForm F) :=
    ⟨Projectivization.mk F (u.1.rep + v.1.rep) huv_ne,
      (Projectivization.mk_mem_projectiveQuadric_iff huv_ne).mpr hQ_add⟩
  have hw_π : w.1.submodule ≤ π := by
    rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem, ← hsup]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hu_rep) (Submodule.mem_sup_right hv_rep)
  have hw_mem : w ∈ {p : Projectivization.projectiveQuadric (kleinSixForm F) | p.1.submodule ≤ π} :=
    hw_π
  rw [hset] at hw_mem
  rcases hw_mem with hw1 | hw2
  · have hw_rep : u.1.rep + v.1.rep ∈ L₁ :=
      (Submodule.span_singleton_le_iff_mem _ _).mp
        (by simpa [w, Projectivization.submodule_mk] using hw1)
    have hv_le1 : v.1.submodule ≤ L₁ := by
      rw [submodule_eq_span_rep v.1, Submodule.span_singleton_le_iff_mem,
        show v.1.rep = (u.1.rep + v.1.rep) - u.1.rep from (add_sub_cancel_left _ _).symm]
      exact L₁.sub_mem hw_rep hu_rep
    exact hvz (Subtype.ext (eq_of_submodule_le (hinter ▸ le_inf hv_le1 hv)))
  · have hw_rep : u.1.rep + v.1.rep ∈ L₂ :=
      (Submodule.span_singleton_le_iff_mem _ _).mp
        (by simpa [w, Projectivization.submodule_mk] using hw2)
    have hu_le2 : u.1.submodule ≤ L₂ := by
      rw [submodule_eq_span_rep u.1, Submodule.span_singleton_le_iff_mem,
        show u.1.rep = (u.1.rep + v.1.rep) - v.1.rep from (add_sub_cancel_right _ _).symm]
      exact L₂.sub_mem hw_rep hv_rep
    exact huz (Subtype.ext (eq_of_submodule_le (hinter ▸ le_inf hu hu_le2)))

/-- Points on the same line of `IsSecantPlanePair` are non-adjacent. -/
theorem IsSecantPlanePair.not_adj_same_line
    {L : Submodule F (Fin 6 → F)} (hiso : ∀ x ∈ L, kleinSixForm F x = 0)
    {u v : Projectivization.projectiveQuadric (kleinSixForm F)}
    (hu : u.1.submodule ≤ L) (hv : v.1.submodule ≤ L) :
    ¬ (kleinQuadricGraph F).Adj u v := by
  rw [kleinQuadricGraph_adj, not_not, Projectivization.arePolarOrthogonal_iff_rep]
  have hu_rep : u.1.rep ∈ L :=
    (submodule_eq_span_rep u.1 ▸ hu) (Submodule.mem_span_singleton_self _)
  have hv_rep : v.1.rep ∈ L :=
    (submodule_eq_span_rep v.1 ▸ hv) (Submodule.mem_span_singleton_self _)
  rw [QuadraticMap.polar, hiso _ (L.add_mem hu_rep hv_rep), hiso _ hu_rep, hiso _ hv_rep,
    sub_zero, sub_zero]

private lemma sup_three_of_line_pair
    {π L₁ L₂ Z A B C : Submodule F (Fin 6 → F)}
    (hsup : L₁ ⊔ L₂ = π) (hz1 : Z ≤ L₁)
    (hAB : A ⊔ B = L₁) (hC : Z ⊔ C = L₂) :
    A ⊔ B ⊔ C = π := by
  rw [hAB, ← hsup]
  refine le_antisymm
    (sup_le le_sup_left ((le_sup_right : C ≤ Z ⊔ C).trans (hC.symm ▸ le_sup_right)))
    (sup_le le_sup_left ?_)
  calc L₂ = Z ⊔ C := hC.symm
    _ ≤ L₁ ⊔ C := sup_le (hz1.trans le_sup_left) le_sup_right

/-- Three distinct vertices in `IsSecantPlanePair` not all on `L₁` and not all on `L₂` span `π`,
and hence their common non-neighbors in `Q^+(5, F)` are precisely the points of
`kleinSixPerp F π`. -/
theorem IsSecantPlanePair.span_three_and_property_E
    {π L₁ L₂ : Submodule F (Fin 6 → F)}
    {z : Projectivization.projectiveQuadric (kleinSixForm F)}
    (h : IsSecantPlanePair F π L₁ L₂ z)
    {q₁ q₂ q₃ : Projectivization.projectiveQuadric (kleinSixForm F)}
    (hq₁ : q₁.1.submodule ≤ π) (hq₂ : q₂.1.submodule ≤ π) (hq₃ : q₃.1.submodule ≤ π)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (hnot1 : ¬ (q₁.1.submodule ≤ L₁ ∧ q₂.1.submodule ≤ L₁ ∧ q₃.1.submodule ≤ L₁))
    (hnot2 : ¬ (q₁.1.submodule ≤ L₂ ∧ q₂.1.submodule ≤ L₂ ∧ q₃.1.submodule ≤ L₂)) :
    q₁.1.submodule ⊔ q₂.1.submodule ⊔ q₃.1.submodule = π ∧
      ∀ r : Projectivization.projectiveQuadric (kleinSixForm F),
        (¬ (kleinQuadricGraph F).Adj r q₁ ∧ ¬ (kleinQuadricGraph F).Adj r q₂ ∧
          ¬ (kleinQuadricGraph F).Adj r q₃) ↔ r.1.submodule ≤ kleinSixPerp F π := by
  rcases h with ⟨_, hdim1, hdim2, hsup, hinter, _, _, hset⟩
  have hmem : ∀ q : Projectivization.projectiveQuadric (kleinSixForm F),
      q.1.submodule ≤ π → q.1.submodule ≤ L₁ ∨ q.1.submodule ≤ L₂ := fun q hq ↦ by
    have : q ∈ {p : Projectivization.projectiveQuadric (kleinSixForm F) | p.1.submodule ≤ π} := hq
    rwa [hset] at this
  have hline_of_two : ∀ {a b : Projectivization.projectiveQuadric (kleinSixForm F)}
      {L : Submodule F (Fin 6 → F)},
      Module.finrank F L = 2 → a.1.submodule ≤ L → b.1.submodule ≤ L → a ≠ b →
      a.1.submodule ⊔ b.1.submodule = L := by
    intro a b L hdimL ha hb hab
    have hdisj : a.1.submodule ⊓ b.1.submodule = ⊥ :=
      submodule_inf_eq_bot_of_ne (fun h ↦ hab (Subtype.ext h))
    have hdim_sup : Module.finrank F ↥(a.1.submodule ⊔ b.1.submodule) = 2 := by
      have hgr := Submodule.finrank_sup_add_finrank_inf_eq a.1.submodule b.1.submodule
      rwa [a.1.finrank_submodule, b.1.finrank_submodule, hdisj, finrank_bot, add_zero] at hgr
    exact Submodule.eq_of_le_of_finrank_eq (sup_le ha hb) (by rw [hdim_sup, hdimL])
  have hne_z : ∀ {q : Projectivization.projectiveQuadric (kleinSixForm F)}
      {L : Submodule F (Fin 6 → F)},
      z.1.submodule ≤ L → ¬ (q.1.submodule ≤ L) → z ≠ q := fun hz hnot h ↦
    hnot (h ▸ hz)
  have hspan_eq : q₁.1.submodule ⊔ q₂.1.submodule ⊔ q₃.1.submodule = π := by
    have hz1 : z.1.submodule ≤ L₁ := hinter ▸ inf_le_left
    have hz2 : z.1.submodule ≤ L₂ := hinter ▸ inf_le_right
    have hsup' : L₂ ⊔ L₁ = π := sup_comm L₁ L₂ ▸ hsup
    rcases hmem q₁ hq₁ with h1 | h1 <;>
      rcases hmem q₂ hq₂ with h2 | h2 <;>
      rcases hmem q₃ hq₃ with h3 | h3
    · exact absurd ⟨h1, h2, h3⟩ hnot1
    · exact sup_three_of_line_pair hsup hz1
        (hline_of_two hdim1 h1 h2 h12)
        (hline_of_two hdim2 hz2 h3 (hne_z hz1 (fun h ↦ hnot1 ⟨h1, h2, h⟩)))
    · rw [sup_right_comm]
      exact sup_three_of_line_pair hsup hz1
        (hline_of_two hdim1 h1 h3 h13)
        (hline_of_two hdim2 hz2 h2 (hne_z hz1 (fun h ↦ hnot1 ⟨h1, h, h3⟩)))
    · rw [sup_assoc, sup_comm q₁.1.submodule]
      exact sup_three_of_line_pair hsup' hz2
        (hline_of_two hdim2 h2 h3 h23)
        (hline_of_two hdim1 hz1 h1 (hne_z hz2 (fun h ↦ hnot2 ⟨h, h2, h3⟩)))
    · rw [sup_assoc, sup_comm q₁.1.submodule]
      exact sup_three_of_line_pair hsup hz1
        (hline_of_two hdim1 h2 h3 h23)
        (hline_of_two hdim2 hz2 h1 (hne_z hz1 (fun h ↦ hnot1 ⟨h, h2, h3⟩)))
    · rw [sup_right_comm]
      exact sup_three_of_line_pair hsup' hz2
        (hline_of_two hdim2 h1 h3 h13)
        (hline_of_two hdim1 hz1 h2 (hne_z hz2 (fun h ↦ hnot2 ⟨h1, h, h3⟩)))
    · exact sup_three_of_line_pair hsup' hz2
        (hline_of_two hdim2 h1 h2 h12)
        (hline_of_two hdim1 hz1 h3 (hne_z hz2 (fun h ↦ hnot2 ⟨h1, h2, h⟩)))
    · exact absurd ⟨h1, h2, h3⟩ hnot2
  refine ⟨hspan_eq, fun r ↦ ?_⟩
  have hnot_adj : ∀ q : Projectivization.projectiveQuadric (kleinSixForm F),
      ¬ (kleinQuadricGraph F).Adj r q ↔ r.1.submodule ≤ kleinSixPerp F q.1.submodule := by
    intro q
    rw [kleinQuadricGraph_adj, not_not]
    exact ⟨fun h ↦ (arePolarOrthogonal_kleinSixForm_iff_le_kleinSixPerp q.1 r.1).mp
        (Projectivization.arePolarOrthogonal_symm h),
      fun h ↦ Projectivization.arePolarOrthogonal_symm
        ((arePolarOrthogonal_kleinSixForm_iff_le_kleinSixPerp q.1 r.1).mpr h)⟩
  simp only [hnot_adj q₁, hnot_adj q₂, hnot_adj q₃, ← hspan_eq, kleinSixPerp_sup, le_inf_iff,
    and_assoc]

end SecantPlanePairAPI

/-! ### 2. Segre hyperplane determinant and bilinear factorization -/

section SegreHyperplaneFactorization

variable {F : Type*} [Field F]

/-- Two vectors in `Fin 2 → F` with nonzero determinant span the whole space `⊤`. -/
theorem span_fin_two_eq_top {u v : Fin 2 → F}
    (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0) : Submodule.span F {u, v} = ⊤ := by
  have hli : LinearIndependent F ![u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro d hd
    have d0 : d 0 * u 0 + d 1 * v 0 = 0 := by simpa [Fin.sum_univ_two] using congrFun hd 0
    have d1 : d 0 * u 1 + d 1 * v 1 = 0 := by simpa [Fin.sum_univ_two] using congrFun hd 1
    have hd0 : d 0 * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 1 * d0 - v 0 * d1
    have hd1 : d 1 * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination u 0 * d1 - u 1 * d0
    intro i; fin_cases i
    · exact (mul_eq_zero.mp hd0).resolve_right hdet
    · exact (mul_eq_zero.mp hd1).resolve_right hdet
  have hsp : Submodule.span F (Set.range ![u, v]) = Submodule.span F {u, v} := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  exact Submodule.eq_top_of_finrank_eq
    (by rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun])

/-- A vector `u : Fin 2 → F` collinear with a nonzero vector `d : Fin 2 → F` is a scalar multiple
of `d`. -/
theorem exists_smul_eq_of_det_eq_zero {u d : Fin 2 → F} (hd : d ≠ 0)
    (hcol : u 0 * d 1 = u 1 * d 0) : ∃ s : F, u = s • d := by
  by_cases h0 : d 0 = 0
  · have h1 : d 1 ≠ 0 := fun h1 ↦ hd (by ext i; fin_cases i <;> assumption)
    rw [h0, mul_zero, mul_eq_zero] at hcol
    refine ⟨u 1 / d 1, ?_⟩
    ext i; fin_cases i
    · simp [h0, hcol.resolve_right h1]
    · simp [div_mul_cancel₀ _ h1]
  · refine ⟨u 0 / d 0, ?_⟩
    ext i; fin_cases i
    · simp [div_mul_cancel₀ _ h0]
    · change u 1 = (u 0 / d 0) * d 1
      rw [div_mul_eq_mul_div, eq_div_iff h0]
      linear_combination -hcol

/-- If a bilinear form on `(Fin 2 → F) × (Fin 2 → F)` vanishes on more than `q + 1` points of
`ℙ F (Fin 2 → F) × ℙ F (Fin 2 → F)`, then its `2 × 2` coefficient determinant vanishes. -/
theorem det_eq_zero_of_ncard_segre_gt [Fintype F] (c : Fin 4 → F)
    {Qπ : Set (ℙ F (Fin 2 → F) × ℙ F (Fin 2 → F))}
    (hQπ : ∀ x ∈ Qπ, ∀ u v : Fin 2 → F, ∀ hu : u ≠ 0, ∀ hv : v ≠ 0,
      x = (Projectivization.mk F u hu, Projectivization.mk F v hv) →
      c 0 * u 0 * v 0 + c 1 * u 0 * v 1 + c 2 * u 1 * v 0 + c 3 * u 1 * v 1 = 0)
    (hgt : Fintype.card F + 1 < Qπ.ncard) :
    c 0 * c 3 - c 1 * c 2 = 0 := by
  by_contra hdet
  let f : ℙ F (Fin 2 → F) → ℙ F (Fin 2 → F) := fun p ↦
    Projectivization.mk F
      ![-(c 1 * p.rep 0 + c 3 * p.rep 1), c 0 * p.rep 0 + c 2 * p.rep 1] (by
        intro h0
        have hA : -(c 1 * p.rep 0 + c 3 * p.rep 1) = 0 := by simpa using congrFun h0 0
        have hB : c 0 * p.rep 0 + c 2 * p.rep 1 = 0 := by simpa using congrFun h0 1
        have hp0 : p.rep 0 = 0 :=
          (mul_eq_zero.mp (by linear_combination c 3 * hB + c 2 * hA)).resolve_left hdet
        have hp1 : p.rep 1 = 0 :=
          (mul_eq_zero.mp (by linear_combination -c 1 * hB - c 0 * hA)).resolve_left hdet
        apply p.rep_ne_zero
        ext i; fin_cases i
        · exact hp0
        · exact hp1)
  have hf_sub : Qπ ⊆ Set.range (fun p ↦ (p, f p)) := by
    rintro ⟨p, q⟩ hpx
    induction p using Projectivization.ind with | h u hu =>
    induction q using Projectivization.ind with | h v hv =>
    have hmem_H := hQπ _ hpx u v hu hv rfl
    refine ⟨Projectivization.mk F u hu, Prod.ext rfl ?_⟩
    symm
    rw [Projectivization.mk_eq_mk_iff']
    set r := (Projectivization.mk F u hu).rep
    obtain ⟨s, hs⟩ := (Projectivization.mk_eq_mk_iff' F r u
      (Projectivization.rep_ne_zero _) hu).mp
      (Projectivization.mk_rep (Projectivization.mk F u hu))
    have hmem_r :
        c 0 * r 0 * v 0 + c 1 * r 0 * v 1 + c 2 * r 1 * v 0 + c 3 * r 1 * v 1 = 0 := by
      have h0' : r 0 = s * u 0 := by simpa using (congrFun hs 0).symm
      have h1' : r 1 = s * u 1 := by simpa using (congrFun hs 1).symm
      rw [h0', h1']
      linear_combination s * hmem_H
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> assumption)
      rw [hv0] at hmem_r
      have hzero1 : c 1 * r 0 + c 3 * r 1 = 0 := by
        have : (c 1 * r 0 + c 3 * r 1) * v 1 = 0 := by linear_combination hmem_r
        exact (mul_eq_zero.mp this).resolve_right hv1
      have hB_ne : c 0 * r 0 + c 2 * r 1 ≠ 0 := by
        intro hB
        have hr0 : r 0 = 0 :=
          (mul_eq_zero.mp (by linear_combination c 3 * hB - c 2 * hzero1)).resolve_left hdet
        have hr1 : r 1 = 0 :=
          (mul_eq_zero.mp (by linear_combination -c 1 * hB + c 0 * hzero1)).resolve_left hdet
        apply (Projectivization.mk F u hu).rep_ne_zero
        change r = 0
        ext i; fin_cases i
        · exact hr0
        · exact hr1
      refine ⟨v 1 / (c 0 * r 0 + c 2 * r 1), ?_⟩
      ext i; fin_cases i
      · simp [hzero1, hv0]
      · simp [div_mul_cancel₀ _ hB_ne]
    · have hA_ne : -(c 1 * r 0 + c 3 * r 1) ≠ 0 := by
        intro hA
        have hA' : c 1 * r 0 + c 3 * r 1 = 0 := neg_eq_zero.mp hA
        have hB : c 0 * r 0 + c 2 * r 1 = 0 := by
          have : (c 0 * r 0 + c 2 * r 1) * v 0 = 0 := by
            linear_combination hmem_r - v 1 * hA'
          exact (mul_eq_zero.mp this).resolve_right hv0
        have hr0 : r 0 = 0 :=
          (mul_eq_zero.mp (by linear_combination c 3 * hB - c 2 * hA')).resolve_left hdet
        have hr1 : r 1 = 0 :=
          (mul_eq_zero.mp (by linear_combination -c 1 * hB + c 0 * hA')).resolve_left hdet
        apply (Projectivization.mk F u hu).rep_ne_zero
        change r = 0
        ext i; fin_cases i
        · exact hr0
        · exact hr1
      refine ⟨v 0 / (-(c 1 * r 0 + c 3 * r 1)), ?_⟩
      ext i; fin_cases i
      · change (v 0 / (-(c 1 * r 0 + c 3 * r 1))) * (-(c 1 * r 0 + c 3 * r 1)) = v 0
        exact div_mul_cancel₀ _ hA_ne
      · change (v 0 / (-(c 1 * r 0 + c 3 * r 1))) * (c 0 * r 0 + c 2 * r 1) = v 1
        rw [div_mul_eq_mul_div, div_eq_iff hA_ne]
        linear_combination hmem_r
  have hle_card : Qπ.ncard ≤ Fintype.card F + 1 := by
    calc Qπ.ncard
        ≤ (Set.range (fun p ↦ (p, f p))).ncard := Set.ncard_le_ncard hf_sub (Set.toFinite _)
      _ = ((fun p ↦ (p, f p)) '' (Set.univ : Set (ℙ F (Fin 2 → F)))).ncard := by
          rw [Set.image_univ]
      _ ≤ (Set.univ : Set (ℙ F (Fin 2 → F))).ncard :=
          Set.ncard_image_le (f := fun p ↦ (p, f p)) (Set.toFinite _)
      _ = Fintype.card F + 1 := by
          rw [Set.ncard_univ, natCard_proj_eq_add_one F (Fin 2 → F) (Module.finrank_fin_fun F)]
  omega

/-- Coordinate expansion of a dual functional on `Fin 4 → F` in the standard basis. -/
theorem dual_fin4_apply (α : Module.Dual F (Fin 4 → F)) (x : Fin 4 → F) :
    α x = α (Pi.single 0 1) * x 0 + α (Pi.single 1 1) * x 1 +
      α (Pi.single 2 1) * x 2 + α (Pi.single 3 1) * x 3 := by
  have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 +
      x 2 • Pi.single 2 1 + x 3 • Pi.single 3 1 := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

/-- Identification of the four standard basis values of a dual functional on `Fin 4 → F` with its
values on the four standard basis Segre vectors. -/
theorem dual_kleinSegreVec_basis (α : Module.Dual F (Fin 4 → F)) :
    α (Pi.single 0 1) = α (QuadraticForm.kleinSegreVec ![1, 0] ![1, 0]) ∧
    α (Pi.single 1 1) = α (QuadraticForm.kleinSegreVec ![1, 0] ![0, 1]) ∧
    α (Pi.single 2 1) = α (QuadraticForm.kleinSegreVec ![0, 1] ![1, 0]) ∧
    α (Pi.single 3 1) = α (QuadraticForm.kleinSegreVec ![0, 1] ![0, 1]) := by
  refine ⟨congrArg α ?_, congrArg α ?_, congrArg α ?_, congrArg α ?_⟩ <;>
    (ext i; fin_cases i <;> simp)

/-- A nonzero dual functional on `Fin 4 → F` whose `2 × 2` Segre coefficient determinant vanishes
factors as a product of two nonzero linear forms on `Fin 2 → F`. -/
theorem exists_bilinear_factor_of_det_eq_zero
    {α : Module.Dual F (Fin 4 → F)} (hα0 : α ≠ 0)
    (hdet0 : α (Pi.single 0 1) * α (Pi.single 3 1) -
      α (Pi.single 1 1) * α (Pi.single 2 1) = 0) :
    ∃ a b : Fin 2 → F, a ≠ 0 ∧ b ≠ 0 ∧
      ∀ u v : Fin 2 → F,
        α (Pi.single 0 1) * u 0 * v 0 + α (Pi.single 1 1) * u 0 * v 1 +
          α (Pi.single 2 1) * u 1 * v 0 + α (Pi.single 3 1) * u 1 * v 1 =
            (a 0 * u 0 + a 1 * u 1) * (b 0 * v 0 + b 1 * v 1) := by
  set c0 := α (Pi.single 0 1)
  set c1 := α (Pi.single 1 1)
  set c2 := α (Pi.single 2 1)
  set c3 := α (Pi.single 3 1)
  by_cases hc0 : c0 ≠ 0
  · refine ⟨![1, c2 / c0], ![c0, c1],
      fun h ↦ (one_ne_zero (α := F)) (by simpa using congrFun h 0),
      fun h ↦ hc0 (by simpa using congrFun h 0), fun u v ↦ ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hc0]
    linear_combination u 1 * v 1 * hdet0
  · push Not at hc0
    rw [hc0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hdet0
    by_cases hc1 : c1 ≠ 0
    · have hc2 : c2 = 0 := hdet0.resolve_left hc1
      refine ⟨![c1, c3], ![0, 1], fun h ↦ hc1 (by simpa using congrFun h 0),
        fun h ↦ (one_ne_zero (α := F)) (by simpa using congrFun h 1), fun u v ↦ ?_⟩
      simp [hc0, hc2]; ring
    · push Not at hc1
      have hc23 : ![c2, c3] ≠ 0 := by
        intro h
        apply hα0
        refine LinearMap.ext fun x ↦ ?_
        have hc0' : α (Pi.single 0 1) = 0 := hc0
        have hc1' : α (Pi.single 1 1) = 0 := hc1
        have hc2' : α (Pi.single 2 1) = 0 := congrFun h 0
        have hc3' : α (Pi.single 3 1) = 0 := congrFun h 1
        rw [dual_fin4_apply α, hc0', hc1', hc2', hc3']
        simp
      refine ⟨![0, 1], ![c2, c3],
        fun h ↦ (one_ne_zero (α := F)) (by simpa using congrFun h 1),
        hc23, fun u v ↦ ?_⟩
      simp [hc0, hc1]; ring

/-- Linear independence of the Segre triple `(u_dir ⊗ v_dir, u_dir ⊗ v', u' ⊗ v_dir)` when
`(u_dir, u')` and `(v_dir, v')` each have nonzero determinant. -/
theorem linearIndependent_segre_triple {u_dir v_dir u' v' : Fin 2 → F}
    (hu_dir : u_dir ≠ 0) (hv_dir : v_dir ≠ 0)
    (hu_det : u_dir 0 * u' 1 - u_dir 1 * u' 0 ≠ 0)
    (hv_det : v_dir 0 * v' 1 - v_dir 1 * v' 0 ≠ 0) :
    LinearIndependent F
      ![QuadraticForm.kleinSegreVec u_dir v_dir,
        QuadraticForm.kleinSegreVec u_dir v',
        QuadraticForm.kleinSegreVec u' v_dir] := by
  rw [Fintype.linearIndependent_iff]
  intro r hr
  have h0 : r 0 * (u_dir 0 * v_dir 0) + r 1 * (u_dir 0 * v' 0) + r 2 * (u' 0 * v_dir 0) = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using congrFun hr 0
  have h1 : r 0 * (u_dir 0 * v_dir 1) + r 1 * (u_dir 0 * v' 1) + r 2 * (u' 0 * v_dir 1) = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using congrFun hr 1
  have h2 : r 0 * (u_dir 1 * v_dir 0) + r 1 * (u_dir 1 * v' 0) + r 2 * (u' 1 * v_dir 0) = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using congrFun hr 2
  have h3 : r 0 * (u_dir 1 * v_dir 1) + r 1 * (u_dir 1 * v' 1) + r 2 * (u' 1 * v_dir 1) = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using congrFun hr 3
  have hr2_0 : r 2 * (u_dir 0 * u' 1 - u_dir 1 * u' 0) * v_dir 0 = 0 := by
    linear_combination u_dir 0 * h2 - u_dir 1 * h0
  have hr2_1 : r 2 * (u_dir 0 * u' 1 - u_dir 1 * u' 0) * v_dir 1 = 0 := by
    linear_combination u_dir 0 * h3 - u_dir 1 * h1
  have hr2 : r 2 = 0 := by
    by_contra h
    apply hv_dir
    ext i; fin_cases i
    · exact (mul_eq_zero.mp hr2_0).resolve_left (mul_ne_zero h hu_det)
    · exact (mul_eq_zero.mp hr2_1).resolve_left (mul_ne_zero h hu_det)
  rw [hr2, zero_mul, add_zero] at h0 h1 h2 h3
  have hr1_0 : r 1 * u_dir 0 * (v_dir 0 * v' 1 - v_dir 1 * v' 0) = 0 := by
    linear_combination v_dir 0 * h1 - v_dir 1 * h0
  have hr1_1 : r 1 * u_dir 1 * (v_dir 0 * v' 1 - v_dir 1 * v' 0) = 0 := by
    linear_combination v_dir 0 * h3 - v_dir 1 * h2
  have hr1 : r 1 = 0 := by
    by_contra h
    apply hu_dir
    ext i; fin_cases i
    · exact (mul_eq_zero.mp ((mul_eq_zero.mp hr1_0).resolve_right hv_det)).resolve_left h
    · exact (mul_eq_zero.mp ((mul_eq_zero.mp hr1_1).resolve_right hv_det)).resolve_left h
  rw [hr1, zero_mul, add_zero] at h0 h1 h2 h3
  have hr0 : r 0 = 0 := by
    by_contra h
    apply hu_dir
    ext i; fin_cases i
    · by_contra hu0
      apply hv_dir
      ext j; fin_cases j
      · exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h)).resolve_left hu0
      · exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h)).resolve_left hu0
    · by_contra hu1
      apply hv_dir
      ext j; fin_cases j
      · exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h)).resolve_left hu1
      · exact (mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left h)).resolve_left hu1
  intro i; fin_cases i <;> assumption

end SegreHyperplaneFactorization

end Papers.arxiv_2405_11584
