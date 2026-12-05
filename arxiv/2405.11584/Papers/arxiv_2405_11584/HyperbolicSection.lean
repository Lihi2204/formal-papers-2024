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

public import PaperLib.LinearAlgebra.QuadraticForm.KleinQuadricSegre
public import Papers.arxiv_2405_11584.HyperbolicGrid
public import Papers.arxiv_2405_11584.PluckerCorrespondence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hyperbolic Three-Space Sections of the Klein Quadric

This module formalizes the Segre equivalence identifying the common polar orthogonal of any
secant line in $Q^+(5, F)$ with the three-dimensional hyperbolic quadric
$Q^+(3, F) \simeq \mathbb{P}^1(F) \times \mathbb{P}^1(F)$, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2405.11584».polar_plucker_rep_row`
- `Papers.«arxiv-2405.11584».polar_plucker_rep_col`
- `Papers.«arxiv-2405.11584».kleinSixForm_add4`
- `Papers.«arxiv-2405.11584».secantPerpLinearEquiv`
- `Papers.«arxiv-2405.11584».submoduleQuadricEquiv`
- `Papers.«arxiv-2405.11584».secantPerpSegreEquiv`
- `Papers.«arxiv-2405.11584».arePolarOrthogonal_secantPerpSegreEquiv_iff`
- `Papers.«arxiv-2405.11584».secantPerpSegreEquiv_adj_iff`

## Source correspondence

- `main.tex` (Section 4):
  - Case 2 hyperbolic $3$-space section $\ell^\perp \cap Q^+(5, q) \simeq Q^+(3, q)$:
    `secantPerpLinearEquiv`, `secantPerpSegreEquiv`,
    `arePolarOrthogonal_secantPerpSegreEquiv_iff`, `secantPerpSegreEquiv_adj_iff`.
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_2405_11584

section HyperbolicThreeSpace

variable {F : Type*} [Field F]

/-- Plücker vectors sharing their first vector are polar-orthogonal under `kleinSixForm F`. -/
theorem polar_plucker_rep_row {u v w : Fin 4 → F} :
    QuadraticMap.polar (kleinSixForm F) (pluckerVec u v) (pluckerVec u w) = 0 := by
  rw [polar_kleinSixForm_pluckerVec_eq_det, det_matrix_of_fin_four]; ring

/-- Plücker vectors sharing their second vector are polar-orthogonal under `kleinSixForm F`. -/
theorem polar_plucker_rep_col {u v w : Fin 4 → F} :
    QuadraticMap.polar (kleinSixForm F) (pluckerVec u v) (pluckerVec w v) = 0 := by
  rw [polar_kleinSixForm_pluckerVec_eq_det, det_matrix_of_fin_four]; ring

/-- Four-term quadratic expansion of `kleinSixForm F`. -/
theorem kleinSixForm_add4 (x₀ x₁ x₂ x₃ : Fin 6 → F) :
    kleinSixForm F (x₀ + x₁ + x₂ + x₃) =
      kleinSixForm F x₀ + kleinSixForm F x₁ + kleinSixForm F x₂ + kleinSixForm F x₃ +
        QuadraticMap.polar (kleinSixForm F) x₀ x₁ +
        QuadraticMap.polar (kleinSixForm F) x₀ x₂ +
        QuadraticMap.polar (kleinSixForm F) x₀ x₃ +
        QuadraticMap.polar (kleinSixForm F) x₁ x₂ +
        QuadraticMap.polar (kleinSixForm F) x₁ x₃ +
        QuadraticMap.polar (kleinSixForm F) x₂ x₃ := by
  simp only [kleinSixForm_apply, polar_kleinSixForm_apply, Pi.add_apply]; ring

/-- Isometric linear equivalence from `(Fin 4 → F, kleinQuadric F)` onto the polar orthogonal of a
secant line `p₁.1.submodule ⊔ p₂.1.submodule` in `Fin 6 → F`. -/
@[expose] noncomputable def secantPerpLinearEquiv
    {p₁ p₂ : Projectivization.projectiveQuadric (kleinSixForm F)}
    (hadj : (kleinQuadricGraph F).Adj p₁ p₂) :
    {e : (Fin 4 → F) ≃ₗ[F] kleinSixPerp F (p₁.1.submodule ⊔ p₂.1.submodule) //
      ∀ a, kleinSixForm F (e a).1 = QuadraticForm.kleinQuadric F a} := by
  classical
  let W₁ := (pluckerQuadricEquiv F).symm p₁
  let W₂ := (pluckerQuadricEquiv F).symm p₂
  have hdisj : Disjoint W₁.1 W₂.1 := by
    have hpol := (arePolarOrthogonal_pluckerQuadricEquiv_iff W₁ W₂).not.mp
      (by simpa [W₁, W₂, kleinQuadricGraph_adj] using hadj)
    exact not_not.mp hpol
  let b₁ := (Module.finBasis F W₁.1).reindex (finCongr W₁.2)
  let b₂ := (Module.finBasis F W₂.1).reindex (finCongr W₂.2)
  let e₀ : Fin 4 → F := b₁ 0
  let e₁ : Fin 4 → F := b₁ 1
  let e₂ : Fin 4 → F := b₂ 0
  let e₃ : Fin 4 → F := b₂ 1
  have hli₁ : LinearIndependent F ![e₀, e₁] := linearIndependent_finBasis_pair W₁
  have hli₂ : LinearIndependent F ![e₂, e₃] := linearIndependent_finBasis_pair W₂
  have hsp₁ : Submodule.span F {e₀, e₁} = W₁.1 := span_finBasis_pair W₁
  have hsp₂ : Submodule.span F {e₂, e₃} = W₂.1 := span_finBasis_pair W₂
  have hli4 : LinearIndependent F ![e₀, e₁, e₂, e₃] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • e₀ + c 1 • e₁ + c 2 • e₂ + c 3 • e₃ = 0 := by
      simpa [Fin.sum_univ_four, add_assoc] using hc
    have hmem1 : c 0 • e₀ + c 1 • e₁ ∈ W₁.1 := by
      rw [← hsp₁]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert e₀ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem e₀ rfl)))
    have hmem2 : c 0 • e₀ + c 1 • e₁ ∈ W₂.1 := by
      have heq : c 0 • e₀ + c 1 • e₁ = (-c 2) • e₂ + (-c 3) • e₃ := by
        have hsum' : (c 0 • e₀ + c 1 • e₁) + (c 2 • e₂ + c 3 • e₃) = 0 := by
          rw [← add_assoc]; exact hsum
        rw [eq_neg_of_add_eq_zero_left hsum', neg_add, neg_smul, neg_smul]
      rw [← hsp₂, heq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert e₂ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem e₂ rfl)))
    have hz12 : c 0 • e₀ + c 1 • e₁ = 0 :=
      (Submodule.disjoint_def.mp hdisj) _ hmem1 hmem2
    have hz34 : c 2 • e₂ + c 3 • e₃ = 0 := by
      have : (c 0 • e₀ + c 1 • e₁) + (c 2 • e₂ + c 3 • e₃) = 0 := by
        rw [← add_assoc]; exact hsum
      simpa [hz12] using this
    have h01 := (Fintype.linearIndependent_iff.mp hli₁) ![c 0, c 1]
      (by simpa [Fin.sum_univ_two] using hz12)
    have h23 := (Fintype.linearIndependent_iff.mp hli₂) ![c 2, c 3]
      (by simpa [Fin.sum_univ_two] using hz34)
    intro i; fin_cases i
    · exact h01 0
    · exact h01 1
    · exact h23 0
    · exact h23 1
  let Δ := Matrix.det (Matrix.of ![e₀, e₁, e₂, e₃])
  have hΔ : Δ ≠ 0 := det_ne_zero_of_linearIndependent_four hli4
  let w₀ := (-Δ)⁻¹ • pluckerVec e₀ e₂
  let w₁ := (-Δ)⁻¹ • pluckerVec e₀ e₃
  let w₂ := pluckerVec e₁ e₂
  let w₃ := pluckerVec e₁ e₃
  have hp1_eq : p₁.1 = Projectivization.mk F (pluckerVec e₀ e₁)
      (pluckerVec_ne_zero_iff.mpr hli₁) := by
    have h := pluckerQuadricEquiv_eq_mk hli₁ hsp₁
    simpa [W₁] using h
  have hp2_eq : p₂.1 = Projectivization.mk F (pluckerVec e₂ e₃)
      (pluckerVec_ne_zero_iff.mpr hli₂) := by
    have h := pluckerQuadricEquiv_eq_mk hli₂ hsp₂
    simpa [W₂] using h
  have hspan_ell : p₁.1.submodule ⊔ p₂.1.submodule =
      Submodule.span F {pluckerVec e₀ e₁, pluckerVec e₂ e₃} := by
    rw [hp1_eq, hp2_eq, Projectivization.submodule_mk, Projectivization.submodule_mk,
      ← Submodule.span_insert]
  have hw_perp : ∀ w ∈ ({w₀, w₁, w₂, w₃} : Set (Fin 6 → F)),
      w ∈ kleinSixPerp F (p₁.1.submodule ⊔ p₂.1.submodule) := by
    intro w hw
    dsimp only [w₀, w₁, w₂, w₃] at hw
    rw [hspan_ell, mem_kleinSixPerp_iff]
    intro y hy
    rw [Submodule.mem_span_pair] at hy
    obtain ⟨a, b, rfl⟩ := hy
    rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_smul_right]
    rcases hw with rfl | rfl | rfl | rfl <;>
      simp only [QuadraticMap.polar_smul_left, polar_kleinSixForm_pluckerVec_eq_det,
        det_matrix_of_fin_four] <;>
      ring
  let φ : (Fin 4 → F) →ₗ[F] (Fin 6 → F) :=
    { toFun := fun a ↦ a 0 • w₀ + a 1 • w₁ + a 2 • w₂ + a 3 • w₃
      map_add' := fun a b ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun c a ↦ by simp only [Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]; rfl }
  have hQφ : ∀ a : Fin 4 → F, kleinSixForm F (φ a) = QuadraticForm.kleinQuadric F a := by
    intro a
    have hΔ' : Δ = Matrix.det (Matrix.of ![e₀, e₁, e₂, e₃]) := rfl
    rw [det_matrix_of_fin_four] at hΔ'
    have h03 : QuadraticMap.polar (kleinSixForm F) (pluckerVec e₀ e₂) (pluckerVec e₁ e₃) =
        -Δ := by
      rw [polar_kleinSixForm_pluckerVec_eq_det, det_matrix_of_fin_four, hΔ']; ring
    have h12 : QuadraticMap.polar (kleinSixForm F) (pluckerVec e₀ e₃) (pluckerVec e₁ e₂) =
        Δ := by
      rw [polar_kleinSixForm_pluckerVec_eq_det, det_matrix_of_fin_four, hΔ']; ring
    have h01 : QuadraticMap.polar (kleinSixForm F) (pluckerVec e₀ e₂) (pluckerVec e₀ e₃) = 0 :=
      polar_plucker_rep_row
    have h02 : QuadraticMap.polar (kleinSixForm F) (pluckerVec e₀ e₂) (pluckerVec e₁ e₂) = 0 :=
      polar_plucker_rep_col
    have h13 : QuadraticMap.polar (kleinSixForm F) (pluckerVec e₀ e₃) (pluckerVec e₁ e₃) = 0 :=
      polar_plucker_rep_col
    have h23 : QuadraticMap.polar (kleinSixForm F) (pluckerVec e₁ e₂) (pluckerVec e₁ e₃) = 0 :=
      polar_plucker_rep_row
    change kleinSixForm F (a 0 • w₀ + a 1 • w₁ + a 2 • w₂ + a 3 • w₃) =
      QuadraticForm.kleinQuadric F a
    dsimp only [w₀, w₁, w₂, w₃]
    rw [kleinSixForm_add4]
    simp only [QuadraticMap.map_smul, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      kleinSixForm_pluckerVec, h01, h02, h03, h12, h13, h23, smul_eq_mul,
      QuadraticForm.kleinQuadric_apply]
    field_simp [hΔ]
    ring
  have hpolφ : ∀ a b : Fin 4 → F,
      QuadraticMap.polar (kleinSixForm F) (φ a) (φ b) =
        QuadraticMap.polar (QuadraticForm.kleinQuadric F) a b := by
    intro a b
    rw [QuadraticMap.polar, ← map_add φ, hQφ (a + b), hQφ a, hQφ b, QuadraticMap.polar]
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    refine QuadraticForm.eq_zero_of_forall_polarBilin_kleinQuadric_eq_zero fun b ↦ ?_
    rw [QuadraticMap.polarBilin_apply_apply, ← hpolφ a b, ha, QuadraticMap.polar_zero_left]
  have hle_perp : LinearMap.range φ ≤ kleinSixPerp F (p₁.1.submodule ⊔ p₂.1.submodule) := by
    rintro _ ⟨a, rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (hw_perp w₀ (Set.mem_insert w₀ _)))
      (Submodule.smul_mem _ _ (hw_perp w₁ (Set.mem_insert_of_mem w₀ (Set.mem_insert w₁ _)))))
      (Submodule.smul_mem _ _ (hw_perp w₂
        (Set.mem_insert_of_mem w₀ (Set.mem_insert_of_mem w₁ (Set.mem_insert w₂ _))))))
      (Submodule.smul_mem _ _ (hw_perp w₃
        (Set.mem_insert_of_mem w₀ (Set.mem_insert_of_mem w₁
          (Set.mem_insert_of_mem w₂ rfl)))))
  have hdim_ell : Module.finrank F ↥(p₁.1.submodule ⊔ p₂.1.submodule) = 2 := by
    have hdisj_ell : p₁.1.submodule ⊓ p₂.1.submodule = ⊥ :=
      submodule_inf_eq_bot_of_ne (fun h ↦ hadj.ne (Subtype.ext h))
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq p₁.1.submodule p₂.1.submodule
    rwa [p₁.1.finrank_submodule, p₂.1.finrank_submodule, hdisj_ell, finrank_bot, add_zero] at hgr
  have hdim_perp : Module.finrank F (kleinSixPerp F (p₁.1.submodule ⊔ p₂.1.submodule)) = 4 := by
    have h := finrank_kleinSixPerp_add_finrank (p₁.1.submodule ⊔ p₂.1.submodule)
    omega
  have hrange_eq : LinearMap.range φ = kleinSixPerp F (p₁.1.submodule ⊔ p₂.1.submodule) :=
    Submodule.eq_of_le_of_finrank_eq hle_perp
      (by rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun, hdim_perp])
  exact ⟨(LinearEquiv.ofInjective φ hinj).trans (LinearEquiv.ofEq _ _ hrange_eq), hQφ⟩

/-- Equivalence between isotropic points of `ℙ F W` and points of
`Projectivization.projectiveQuadric (kleinSixForm F)` contained in `W`. -/
@[expose] noncomputable def submoduleQuadricEquiv (W : Submodule F (Fin 6 → F)) :
    {q : ℙ F W // kleinSixForm F q.rep.1 = 0} ≃
      {p : Projectivization.projectiveQuadric (kleinSixForm F) | p.1.submodule ≤ W} where
  toFun q :=
    ⟨⟨Projectivization.map W.subtype W.injective_subtype q.1, by
      rw [Projectivization.mem_projectiveQuadric_iff_rep]
      obtain ⟨c, hc⟩ := rep_map_eq W.subtype W.injective_subtype q.1
      have hc' : (Projectivization.map W.subtype W.injective_subtype q.1).rep =
          (c : F) • (q.1.rep : Fin 6 → F) := hc
      rw [hc', QuadraticMap.map_smul, q.2, smul_zero]⟩, by
      change (Projectivization.map W.subtype W.injective_subtype q.1).submodule ≤ W
      conv_lhs => rw [← q.1.mk_rep, Projectivization.map_mk, Projectivization.submodule_mk]
      rw [Submodule.span_singleton_le_iff_mem]
      exact q.1.rep.2⟩
  invFun p :=
    have hpW' : p.1.1.rep ∈ p.1.1.submodule := by
      rw [submodule_eq_span_rep p.1.1]
      exact Submodule.mem_span_singleton_self _
    have hpW : p.1.1.rep ∈ W := p.2 hpW'
    have hne : (⟨p.1.1.rep, hpW⟩ : W) ≠ 0 :=
      fun h ↦ p.1.1.rep_ne_zero (congrArg Subtype.val h)
    let q : ℙ F W := Projectivization.mk F ⟨p.1.1.rep, hpW⟩ hne
    ⟨q, by
      obtain ⟨c, hc⟩ := rep_map_eq W.subtype W.injective_subtype q
      have hmap : Projectivization.map W.subtype W.injective_subtype q = p.1.1 := by
        rw [Projectivization.map_mk]; exact p.1.1.mk_rep
      rw [hmap] at hc
      have hc' : (c : F) • q.rep.1 = p.1.1.rep := by
        simpa [Units.smul_def] using hc.symm
      have hQ : kleinSixForm F p.1.1.rep = 0 :=
        (Projectivization.mem_projectiveQuadric_iff_rep).mp p.1.2
      rw [← hc', QuadraticMap.map_smul, smul_eq_mul, mul_eq_zero] at hQ
      exact hQ.resolve_left (mul_ne_zero (Units.ne_zero c) (Units.ne_zero c))⟩
  left_inv q := by
    apply Subtype.ext
    apply Projectivization.map_injective W.subtype W.injective_subtype
    dsimp only
    rw [Projectivization.map_mk]
    exact Projectivization.mk_rep (Projectivization.map W.subtype W.injective_subtype q.1)
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    dsimp only
    rw [Projectivization.map_mk]
    exact p.1.1.mk_rep

/-- Identifying the hyperbolic `3`-space section `kleinSixPerp F (p₁.1.submodule ⊔ p₂.1.submodule)`
of a secant line `p₁ p₂` with `ℙ F (Fin 2 → F) × ℙ F (Fin 2 → F)` (`Q^+(3, F)`). -/
@[expose] noncomputable def secantPerpSegreEquiv
    {p₁ p₂ : Projectivization.projectiveQuadric (kleinSixForm F)}
    (hadj : (kleinQuadricGraph F).Adj p₁ p₂) :
    ℙ F (Fin 2 → F) × ℙ F (Fin 2 → F) ≃
      {p : Projectivization.projectiveQuadric (kleinSixForm F) |
        p.1.submodule ≤ kleinSixPerp F (p₁.1.submodule ⊔ p₂.1.submodule)} :=
  let eL := secantPerpLinearEquiv hadj
  let W := kleinSixPerp F (p₁.1.submodule ⊔ p₂.1.submodule)
  let eQ4 : ↥(Projectivization.projectiveQuadric (QuadraticForm.kleinQuadric F)) ≃
      {q : ℙ F W // kleinSixForm F q.rep.1 = 0} :=
    { toFun := fun z ↦
        ⟨Projectivization.mapEquiv eL.1 z.1, by
          obtain ⟨c, hc⟩ := rep_map_eq eL.1.toLinearMap eL.1.injective z.1
          have hc' : (Projectivization.mapEquiv eL.1 z.1).rep = (c : F) • eL.1 z.1.rep := hc
          rw [hc', Submodule.coe_smul, QuadraticMap.map_smul, eL.2,
            (Projectivization.mem_projectiveQuadric_iff_rep).mp z.2, smul_zero]⟩
      invFun := fun q ↦
        ⟨(Projectivization.mapEquiv eL.1).symm q.1, by
          rw [Projectivization.mem_projectiveQuadric_iff_rep]
          obtain ⟨c, hc⟩ := rep_map_eq eL.1.symm.toLinearMap eL.1.symm.injective q.1
          have hc' : ((Projectivization.mapEquiv eL.1).symm q.1).rep =
              (c : F) • eL.1.symm q.1.rep := hc
          have h1 : eL.1 ((Projectivization.mapEquiv eL.1).symm q.1).rep =
              (c : F) • q.1.rep := by
            rw [hc', map_smul, eL.1.apply_symm_apply q.1.rep]
          have h2 :
              kleinSixForm F (eL.1 ((Projectivization.mapEquiv eL.1).symm q.1).rep).1 = 0 := by
            rw [h1, Submodule.coe_smul, QuadraticMap.map_smul, q.2, smul_zero]
          rwa [eL.2] at h2⟩
      left_inv := fun z ↦ Subtype.ext ((Projectivization.mapEquiv eL.1).symm_apply_apply z.1)
      right_inv := fun q ↦ Subtype.ext ((Projectivization.mapEquiv eL.1).apply_symm_apply q.1) }
  (QuadraticForm.kleinSegreEquiv F).trans (eQ4.trans (submoduleQuadricEquiv W))

/-- `secantPerpSegreEquiv` identifies polar orthogonality in `Q^+(5, F)` with ruling incidence
`x.1 = y.1 ∨ x.2 = y.2` in `ℙ F (Fin 2 → F) × ℙ F (Fin 2 → F)`. -/
@[simp]
theorem arePolarOrthogonal_secantPerpSegreEquiv_iff
    {p₁ p₂ : Projectivization.projectiveQuadric (kleinSixForm F)}
    (hadj : (kleinQuadricGraph F).Adj p₁ p₂)
    (x y : ℙ F (Fin 2 → F) × ℙ F (Fin 2 → F)) :
    Projectivization.ArePolarOrthogonal (kleinSixForm F)
        (secantPerpSegreEquiv hadj x).1.1 (secantPerpSegreEquiv hadj y).1.1 ↔
      x.1 = y.1 ∨ x.2 = y.2 := by
  let eL := secantPerpLinearEquiv hadj
  let W := kleinSixPerp F (p₁.1.submodule ⊔ p₂.1.submodule)
  let ιW : (Fin 4 → F) →ₗ[F] (Fin 6 → F) := W.subtype.comp eL.1.toLinearMap
  have hιW_inj : Function.Injective ιW := W.injective_subtype.comp eL.1.injective
  let zx := QuadraticForm.kleinSegreEquiv F x
  let zy := QuadraticForm.kleinSegreEquiv F y
  have hpol_eL : ∀ a b : Fin 4 → F,
      QuadraticMap.polar (kleinSixForm F) (ιW a) (ιW b) =
        QuadraticMap.polar (QuadraticForm.kleinQuadric F) a b := by
    intro a b
    rw [QuadraticMap.polar, ← map_add ιW,
      show kleinSixForm F (ιW (a + b)) = QuadraticForm.kleinQuadric F (a + b) from eL.2 (a + b),
      show kleinSixForm F (ιW a) = QuadraticForm.kleinQuadric F a from eL.2 a,
      show kleinSixForm F (ιW b) = QuadraticForm.kleinQuadric F b from eL.2 b,
      QuadraticMap.polar]
  have hzx : (secantPerpSegreEquiv hadj x).1.1 = Projectivization.map ιW hιW_inj zx.1 := by
    change Projectivization.map W.subtype W.injective_subtype
      (Projectivization.mapEquiv eL.1 zx.1) = Projectivization.map ιW hιW_inj zx.1
    conv_lhs => rw [← zx.1.mk_rep]
    rw [Projectivization.mapEquiv_mk, Projectivization.map_mk]
    conv_rhs => rw [← zx.1.mk_rep, Projectivization.map_mk]
    rfl
  have hzy : (secantPerpSegreEquiv hadj y).1.1 = Projectivization.map ιW hιW_inj zy.1 := by
    change Projectivization.map W.subtype W.injective_subtype
      (Projectivization.mapEquiv eL.1 zy.1) = Projectivization.map ιW hιW_inj zy.1
    conv_lhs => rw [← zy.1.mk_rep]
    rw [Projectivization.mapEquiv_mk, Projectivization.map_mk]
    conv_rhs => rw [← zy.1.mk_rep, Projectivization.map_mk]
    rfl
  rw [hzx, hzy, Projectivization.arePolarOrthogonal_iff_rep]
  obtain ⟨cx, hcx⟩ := rep_map_eq ιW hιW_inj zx.1
  obtain ⟨cy, hcy⟩ := rep_map_eq ιW hιW_inj zy.1
  rw [hcx, hcy, Units.smul_def, Units.smul_def, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul, mul_eq_zero, mul_eq_zero,
    or_iff_right cx.ne_zero, or_iff_right cy.ne_zero, hpol_eL,
    ← Projectivization.arePolarOrthogonal_iff_rep]
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  simpa only [zx, zy, QuadraticForm.coe_kleinSegreEquiv_apply] using
    QuadraticForm.arePolarOrthogonal_kleinSegreEmbedding_iff x₁ x₂ y₁ y₂

/-- `secantPerpSegreEquiv` identifies graph adjacency in `kleinQuadricGraph F` with
`x.1 ≠ y.1 ∧ x.2 ≠ y.2`. -/
theorem secantPerpSegreEquiv_adj_iff
    {p₁ p₂ : Projectivization.projectiveQuadric (kleinSixForm F)}
    (hadj : (kleinQuadricGraph F).Adj p₁ p₂)
    (x y : ℙ F (Fin 2 → F) × ℙ F (Fin 2 → F)) :
    (kleinQuadricGraph F).Adj (secantPerpSegreEquiv hadj x).1
        (secantPerpSegreEquiv hadj y).1 ↔
      x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
  rw [kleinQuadricGraph_adj, arePolarOrthogonal_secantPerpSegreEquiv_iff]
  push Not
  rfl

end HyperbolicThreeSpace

end Papers.arxiv_2405_11584
