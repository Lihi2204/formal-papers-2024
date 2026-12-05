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

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Papers.arxiv_2405_11584.KleinPlucker

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Plücker Correspondence on the Klein Quadric

This module establishes the characteristic-free Plücker bijection between `2`-dimensional
subspaces of `Fin 4 → F` and points of the hyperbolic Klein quadric
`Projectivization.projectiveQuadric (kleinSixForm F)`, together with its orthogonality
characterization and point count over finite fields, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2405.11584».linearIndependent_finBasis_pair`
- `Papers.«arxiv-2405.11584».span_finBasis_pair`
- `Papers.«arxiv-2405.11584».pluckerQuadricEquiv`
- `Papers.«arxiv-2405.11584».pluckerQuadricEquiv_eq_mk`
- `Papers.«arxiv-2405.11584».arePolarOrthogonal_pluckerQuadricEquiv_iff`
- `Papers.«arxiv-2405.11584».card_projectiveQuadric_kleinSixForm`

## Source correspondence

- `main.tex` (Section 4):
  - Klein correspondence identifying the line Grassmannian $G(2, 4; q)$ with $Q^+(5, q)$ and
    intersecting lines with polar-orthogonal points: `pluckerQuadricEquiv`,
    `arePolarOrthogonal_pluckerQuadricEquiv_iff`, `card_projectiveQuadric_kleinSixForm`.
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_2405_11584

section PluckerBijection

variable {F : Type*} [Field F]

/-- Canonical basis pair of a `2`-dimensional subspace of `Fin 4 → F` is linearly independent. -/
theorem linearIndependent_finBasis_pair
    (W : {W : Submodule F (Fin 4 → F) // Module.finrank F W = 2}) :
    let b := (Module.finBasis F W.1).reindex (finCongr W.2)
    LinearIndependent F ![(b 0 : Fin 4 → F), (b 1 : Fin 4 → F)] := by
  intro b
  have hli : LinearIndependent F (fun i : Fin 2 ↦ (b i : Fin 4 → F)) :=
    b.linearIndependent.map' W.1.subtype (Submodule.ker_subtype W.1)
  convert hli using 1
  ext i j; fin_cases i <;> rfl

/-- Canonical basis pair of a `2`-dimensional subspace of `Fin 4 → F` spans `W.1`. -/
theorem span_finBasis_pair
    (W : {W : Submodule F (Fin 4 → F) // Module.finrank F W = 2}) :
    let b := (Module.finBasis F W.1).reindex (finCongr W.2)
    Submodule.span F {(b 0 : Fin 4 → F), (b 1 : Fin 4 → F)} = W.1 := by
  intro b
  have hmap := congrArg (Submodule.map W.1.subtype) b.span_eq
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at hmap
  have hr : Set.range (W.1.subtype ∘ b) = {(b 0 : Fin 4 → F), (b 1 : Fin 4 → F)} := by
    ext x
    simp only [Set.mem_range, Function.comp_apply, Submodule.coe_subtype, Fin.exists_fin_two,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  rwa [hr] at hmap

variable (F) in
/-- **Plücker correspondence**: bijection between `2`-dimensional subspaces of `Fin 4 → F` and
points of the Klein quadric `Projectivization.projectiveQuadric (kleinSixForm F)`. -/
@[expose] noncomputable def pluckerQuadricEquiv :
    {W : Submodule F (Fin 4 → F) // Module.finrank F W = 2} ≃
      Projectivization.projectiveQuadric (kleinSixForm F) where
  toFun W :=
    let b := (Module.finBasis F W.1).reindex (finCongr W.2)
    ⟨Projectivization.mk F (pluckerVec (b 0 : Fin 4 → F) (b 1 : Fin 4 → F))
      (pluckerVec_ne_zero_iff.mpr (linearIndependent_finBasis_pair W)),
      (Projectivization.mk_mem_projectiveQuadric_iff _).mpr (kleinSixForm_pluckerVec _ _)⟩
  invFun p :=
    let h := exists_linearIndependent_pluckerVec_of_kleinSixForm_eq_zero p.1.rep_ne_zero
      ((Projectivization.mem_projectiveQuadric_iff_rep).mp p.2)
    let u := h.choose
    let v := h.choose_spec.choose
    let hli := h.choose_spec.choose_spec.1
    ⟨Submodule.span F {u, v}, by
      have hsp : Submodule.span F (Set.range ![u, v]) = Submodule.span F {u, v} := by
        rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
          Set.singleton_union]
      rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]⟩
  left_inv W := by
    apply Subtype.ext
    dsimp only
    let b := (Module.finBasis F W.1).reindex (finCongr W.2)
    set p : Projectivization.projectiveQuadric (kleinSixForm F) :=
      ⟨Projectivization.mk F (pluckerVec (b 0 : Fin 4 → F) (b 1 : Fin 4 → F))
        (pluckerVec_ne_zero_iff.mpr (linearIndependent_finBasis_pair W)),
        (Projectivization.mk_mem_projectiveQuadric_iff _).mpr (kleinSixForm_pluckerVec _ _)⟩
    have h := exists_linearIndependent_pluckerVec_of_kleinSixForm_eq_zero p.1.rep_ne_zero
      ((Projectivization.mem_projectiveQuadric_iff_rep).mp p.2)
    set u := h.choose
    set v := h.choose_spec.choose
    have hli : LinearIndependent F ![u, v] := h.choose_spec.choose_spec.1
    have huv : pluckerVec u v = p.1.rep := h.choose_spec.choose_spec.2
    have hmk : Projectivization.mk F (pluckerVec u v) (pluckerVec_ne_zero_iff.mpr hli) = p.1 := by
      conv_rhs => rw [← p.1.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, by rw [one_smul, huv]⟩
    exact ((mk_pluckerVec_eq_mk_pluckerVec_iff hli (linearIndependent_finBasis_pair W)).mp
      hmk).trans (span_finBasis_pair W)
  right_inv p := by
    apply Subtype.ext
    dsimp only
    have h := exists_linearIndependent_pluckerVec_of_kleinSixForm_eq_zero p.1.rep_ne_zero
      ((Projectivization.mem_projectiveQuadric_iff_rep).mp p.2)
    set u := h.choose
    set v := h.choose_spec.choose
    have hli : LinearIndependent F ![u, v] := h.choose_spec.choose_spec.1
    have huv : pluckerVec u v = p.1.rep := h.choose_spec.choose_spec.2
    set W : {W : Submodule F (Fin 4 → F) // Module.finrank F W = 2} :=
      ⟨Submodule.span F {u, v}, by
        have hsp : Submodule.span F (Set.range ![u, v]) = Submodule.span F {u, v} := by
          rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
            Set.singleton_union]
        rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]⟩
    let b := (Module.finBasis F W.1).reindex (finCongr W.2)
    have hmk1 : Projectivization.mk F (pluckerVec (b 0 : Fin 4 → F) (b 1 : Fin 4 → F))
        (pluckerVec_ne_zero_iff.mpr (linearIndependent_finBasis_pair W)) =
        Projectivization.mk F (pluckerVec u v) (pluckerVec_ne_zero_iff.mpr hli) :=
      (mk_pluckerVec_eq_mk_pluckerVec_iff (linearIndependent_finBasis_pair W) hli).mpr
        (span_finBasis_pair W)
    rw [hmk1]
    conv_rhs => rw [← p.1.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, by rw [one_smul, huv]⟩

/-- Evaluating `pluckerQuadricEquiv F` using any basis `(u, v)` of `W`. -/
theorem pluckerQuadricEquiv_eq_mk {W : {W : Submodule F (Fin 4 → F) // Module.finrank F W = 2}}
    {u v : Fin 4 → F} (hli : LinearIndependent F ![u, v])
    (hspan : Submodule.span F {u, v} = W.1) :
    (pluckerQuadricEquiv F W).1 =
      Projectivization.mk F (pluckerVec u v) (pluckerVec_ne_zero_iff.mpr hli) :=
  (mk_pluckerVec_eq_mk_pluckerVec_iff (linearIndependent_finBasis_pair W) hli).mpr
    ((span_finBasis_pair W).trans hspan.symm)

/-- Two points on the Klein quadric are polar-orthogonal if and only if their corresponding
`2`-subspaces of `Fin 4 → F` have nontrivial intersection (`¬ Disjoint W₁.1 W₂.1`). -/
theorem arePolarOrthogonal_pluckerQuadricEquiv_iff
    (W₁ W₂ : {W : Submodule F (Fin 4 → F) // Module.finrank F W = 2}) :
    Projectivization.ArePolarOrthogonal (kleinSixForm F)
        (pluckerQuadricEquiv F W₁).1 (pluckerQuadricEquiv F W₂).1 ↔
      ¬ Disjoint W₁.1 W₂.1 := by
  let b₁ := (Module.finBasis F W₁.1).reindex (finCongr W₁.2)
  let b₂ := (Module.finBasis F W₂.1).reindex (finCongr W₂.2)
  let u₁ : Fin 4 → F := b₁ 0
  let v₁ : Fin 4 → F := b₁ 1
  let u₂ : Fin 4 → F := b₂ 0
  let v₂ : Fin 4 → F := b₂ 1
  have hli₁ : LinearIndependent F ![u₁, v₁] := linearIndependent_finBasis_pair W₁
  have hli₂ : LinearIndependent F ![u₂, v₂] := linearIndependent_finBasis_pair W₂
  have hsp₁ : Submodule.span F {u₁, v₁} = W₁.1 := span_finBasis_pair W₁
  have hsp₂ : Submodule.span F {u₂, v₂} = W₂.1 := span_finBasis_pair W₂
  rw [pluckerQuadricEquiv_eq_mk hli₁ hsp₁, pluckerQuadricEquiv_eq_mk hli₂ hsp₂,
    Projectivization.arePolarOrthogonal_mk_iff, polar_kleinSixForm_pluckerVec_eq_det,
    Submodule.disjoint_def]
  push Not
  refine ⟨fun hdet ↦ ?_, ?_⟩
  · have hdep : ¬ LinearIndependent F ![u₁, v₁, u₂, v₂] :=
      fun hli ↦ det_ne_zero_of_linearIndependent_four hli hdet
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨c, hc, i₀, hi₀⟩ := hdep
    have hsum : c 0 • u₁ + c 1 • v₁ + c 2 • u₂ + c 3 • v₂ = 0 := by
      simpa [Fin.sum_univ_four, add_assoc] using hc
    let w : Fin 4 → F := c 0 • u₁ + c 1 • v₁
    have hw₁ : w ∈ W₁.1 := by
      rw [← hsp₁]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert u₁ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem u₁ rfl)))
    have hw₂ : w ∈ W₂.1 := by
      have hsum' : w + (c 2 • u₂ + c 3 • v₂) = 0 := by simpa [w, add_assoc] using hsum
      have hw_eq : w = (-c 2) • u₂ + (-c 3) • v₂ := by
        rw [eq_neg_of_add_eq_zero_left hsum', neg_add, neg_smul, neg_smul]
      rw [← hsp₂, hw_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert u₂ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem u₂ rfl)))
    have hw0 : w ≠ 0 := by
      intro hw_zero
      have h01 := (Fintype.linearIndependent_iff.mp hli₁) ![c 0, c 1]
        (by simpa [Fin.sum_univ_two] using hw_zero)
      have h23 := (Fintype.linearIndependent_iff.mp hli₂) ![c 2, c 3] (by
        have h' : c 2 • u₂ + c 3 • v₂ = 0 := by
          have : w + (c 2 • u₂ + c 3 • v₂) = 0 := by simpa [w, add_assoc] using hsum
          simpa [hw_zero] using this
        simpa [Fin.sum_univ_two] using h')
      fin_cases i₀
      · exact hi₀ (h01 0)
      · exact hi₀ (h01 1)
      · exact hi₀ (h23 0)
      · exact hi₀ (h23 1)
    exact ⟨w, hw₁, hw₂, hw0⟩
  · rintro ⟨w, hw₁, hw₂, hw0⟩
    rw [← hsp₁] at hw₁
    rw [← hsp₂] at hw₂
    obtain ⟨a₁, b₁, rfl⟩ := Submodule.mem_span_pair.mp hw₁
    obtain ⟨a₂, b₂, hw_eq⟩ := Submodule.mem_span_pair.mp hw₂
    have ha₂ : a₂ • u₂ + b₂ • v₂ = a₁ • u₁ + b₁ • v₁ := hw_eq
    by_cases hb₂ : b₂ = 0
    · have ha₂_ne : a₂ ≠ 0 := fun h ↦ hw0 (by simp [h, hb₂] at hw_eq; exact hw_eq.symm)
      have hu₂_eq : u₂ = (a₂⁻¹ * a₁) • u₁ + (a₂⁻¹ * b₁) • v₁ := by
        have h1 := congrArg (a₂⁻¹ • ·) ha₂
        simp only [hb₂, zero_smul, add_zero, smul_add, smul_smul, inv_mul_cancel₀ ha₂_ne,
          one_smul] at h1
        exact h1
      rw [hu₂_eq, det_matrix_of_fin_four]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have hv₂_eq : v₂ = (b₂⁻¹ * a₁) • u₁ + (b₂⁻¹ * b₁) • v₁ - (b₂⁻¹ * a₂) • u₂ := by
        have h1 : b₂⁻¹ • (a₂ • u₂ + b₂ • v₂) = b₂⁻¹ • (a₁ • u₁ + b₁ • v₁) := congrArg _ ha₂
        rw [smul_add, smul_smul, smul_smul, smul_add, smul_smul, smul_smul,
          inv_mul_cancel₀ hb₂, one_smul] at h1
        exact eq_sub_of_add_eq' h1
      rw [hv₂_eq, det_matrix_of_fin_four]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

variable (F) in
/-- Cardinality of the Klein quadric `Q^+(5, q)`: `(q ^ 2 + 1) * (q ^ 2 + q + 1)`. -/
theorem card_projectiveQuadric_kleinSixForm [Fintype F] :
    (Projectivization.projectiveQuadric (kleinSixForm F)).ncard =
      (Fintype.card F ^ 2 + 1) * (Fintype.card F ^ 2 + Fintype.card F + 1) := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (pluckerQuadricEquiv F),
    Submodule.natCard_finrank_eq (F := F) (V := Fin 4 → F) 2, Nat.card_eq_fintype_card,
    Module.finrank_fin_fun]
  set q := Fintype.card F
  rw [qBinom_succ_succ q 3 1, qBinom_succ_succ q 2 1, qBinom_self q 2,
    qBinom_one_right q 3, qBinom_one_right q 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  ring

end PluckerBijection

end Papers.arxiv_2405_11584
