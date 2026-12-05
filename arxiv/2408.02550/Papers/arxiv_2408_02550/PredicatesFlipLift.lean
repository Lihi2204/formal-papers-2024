module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.PredicatesFlip

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Witness Lift for the Flip Predicate

Constructive witness completeness ("if" direction) of Lemma `\label{lemma:flip1}` from Section 4.3
(`Vertex labels`) of Michał Makowski's paper *On the Complexity of the Conditional Independence
Implication Problem With Bounded Cardinalities* (`arXiv:2408.02550v1`).

## Main declarations

- `predFlip_lift`: any triple `(F, G₁, G₂)` satisfying `IsFlipDist p F G₁ G₂` lifts to satisfy
  `predFlip` on a finite uniform product extension `Ω × Aux`.

## Source correspondence

- `ci-conexptime.tex`, Section 4.3:
  "if" direction of Lemma `\label{lemma:flip1}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

section FlipLiftHelpers

private def flipToIdx : Fin 2 × Fin 2 × Fin 2 → Fin 4
  | (0, 0, 0) => 0
  | (0, 1, 0) => 1
  | (1, 0, 0) => 2
  | (1, 0, 1) => 3
  | _ => 0

private lemma flipToIdx_flipElem (i : Fin 4) : flipToIdx (flipElem i) = i := by
  rw [flipElem_def]
  fin_cases i <;> rfl

private def mkFlipZ1 (g : Fin 2) (u : Fin 4) (a1 : Fin 3) : Fin 3 :=
  if g = 1 then a1
  else match u with | 0 => 0 | 2 => 1 | 3 => 2 | _ => 0

private def mkFlipZ2 (g : Fin 2) (u : Fin 4) (a2 : Fin 3) : Fin 3 :=
  if g = 1 then a2
  else match u with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 0

private def flipZ1 : Fin 4 × Fin 3 × Fin 3 → Fin 3
  | (0, _, _) => 0
  | (1, a1, _) => a1
  | (2, _, _) => 1
  | (3, _, _) => 2

private def flipZ2 : Fin 4 × Fin 3 × Fin 3 → Fin 3
  | (0, _, _) => 0
  | (1, _, _) => 1
  | (2, _, _) => 2
  | (3, _, a2) => a2

private def flipG1 (i : Fin 4) : Fin 2 := (flipElem i).2.1

private def flipG2 (i : Fin 4) : Fin 2 := (flipElem i).2.2

private lemma mkFlipZ1_eq (u : Fin 4) (a : Fin 3 × Fin 3) :
    mkFlipZ1 (flipElem u).2.1 u a.1 = flipZ1 (u, a) := by
  fin_cases u <;> simp [mkFlipZ1, flipZ1]

private lemma mkFlipZ2_eq (u : Fin 4) (a : Fin 3 × Fin 3) :
    mkFlipZ2 (flipElem u).2.2 u a.2 = flipZ2 (u, a) := by
  fin_cases u <;> simp [mkFlipZ2, flipZ2]

private def recFlipU1 (g1 : Fin 2) (j : Fin 3) : Fin 4 :=
  if g1 = 1 then 1 else match j with | 0 => 0 | 1 => 2 | 2 => 3

private def recFlipU2 (g2 : Fin 2) (j : Fin 3) : Fin 4 :=
  if g2 = 1 then 3 else match j with | 0 => 0 | 1 => 1 | 2 => 2

private lemma recFlipU1_eq (u : Fin 4) (a : Fin 3 × Fin 3) :
    recFlipU1 (flipG1 u) (flipZ1 (u, a)) = u := by
  fin_cases u <;> simp [recFlipU1, flipG1, flipZ1]

private lemma recFlipU2_eq (u : Fin 4) (a : Fin 3 × Fin 3) :
    recFlipU2 (flipG2 u) (flipZ2 (u, a)) = u := by
  fin_cases u <;> simp [recFlipU2, flipG2, flipZ2]

private noncomputable def rvSuppLift {Ω α : Type*} [Fintype α]
    (p : PMF Ω) (X : Ω → α) : Finset α :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun x ↦ p.map X x ≠ 0

private lemma mem_rvSuppLift {Ω α : Type*} [Fintype α] {p : PMF Ω} {X : Ω → α} {x : α} :
    x ∈ rvSuppLift p X ↔ p.map X x ≠ 0 := by
  classical
  dsimp only [rvSuppLift]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma rvSuppLift_card {Ω α : Type*} [Fintype Ω] [Fintype α]
    (p : PMF Ω) (X : Ω → α) :
    (rvSuppLift p X).card = supportCardRV p X := by
  classical
  rw [supportCardRV_def]
  congr 1
  ext x
  simp only [mem_rvSuppLift, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hx ↦ ?_, fun ⟨ω, hω, hx⟩ ↦ ?_⟩
  · obtain ⟨ω, hω, hx⟩ := (PMF.mem_support_map_iff X p x).1 (((p.map X).mem_support_iff x).2 hx)
    exact ⟨ω, (p.mem_support_iff ω).1 hω, hx⟩
  · subst hx
    exact ((p.map X).mem_support_iff (X ω)).1
      ((PMF.mem_support_map_iff X p (X ω)).2 ⟨ω, (p.mem_support_iff ω).2 hω, rfl⟩)

private lemma rvSuppLift_eq_univ_of_law {Ω : Type*} [Fintype Ω] {m : ℕ} [NeZero m]
    {p : PMF Ω} {X : Ω → Fin m} (h : p.map X = PMF.uniformFintype (Fin m)) :
    supportCardRV p X = m := by
  rw [← rvSuppLift_card p X]
  have heq : rvSuppLift p X = Finset.univ := by
    ext x
    rw [mem_rvSuppLift, h, PMF.uniformFintype_apply, Fintype.card_fin]
    simp
  rw [heq, Finset.card_univ, Fintype.card_fin]

private lemma flip_supportCardRV_le_card_dom {Ω α : Type*} [Fintype Ω]
    (p : PMF Ω) (X : Ω → α) : supportCardRV p X ≤ Fintype.card Ω := by
  classical
  rw [supportCardRV_def]
  exact Finset.card_image_le.trans (Finset.card_le_univ _ |>.trans (by simp))

private lemma pmf_map_congr_support {Ω α : Type*} (p : PMF Ω) {X Y : Ω → α}
    (h : ∀ ω ∈ p.support, X ω = Y ω) : p.map X = p.map Y := by
  ext a
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun ω ↦ ?_
  by_cases hω : p ω = 0
  · simp [hω]
  · rw [h ω ((p.mem_support_iff ω).2 hω)]

private lemma flipUnifPMF_fst : flipUnifPMF.map Prod.fst = PMF.uniformFintype (Fin 2) := by
  ext b
  rw [flipUnifPMF_def, PMF.map_comp, PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply,
    Fintype.card_fin]
  have h12 : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by left; simp) (by left; simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  rw [Fin.sum_univ_four]
  dsimp only [Function.comp_apply]
  simp only [flipElem_zero, flipElem_one, flipElem_two, flipElem_three]
  fin_cases b
  · simpa [PMF.uniformFintype_apply] using h12
  · simpa [PMF.uniformFintype_apply] using h12

private lemma unif36_map_apply {α : Type*} [DecidableEq α]
    (f : Fin 4 × Fin 3 × Fin 3 → α) (a : α) :
    (PMF.uniformFintype (Fin 4 × Fin 3 × Fin 3)).map f a =
      ((Finset.univ.filter fun t : Fin 4 × Fin 3 × Fin 3 ↦ f t = a).card : ℝ≥0∞) *
        (36 : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply, tsum_fintype]
  have hcard : Fintype.card (Fin 4 × Fin 3 × Fin 3) = 36 := by decide
  simp only [PMF.uniformFintype_apply, hcard, Nat.cast_ofNat]
  calc
    (∑ t : Fin 4 × Fin 3 × Fin 3, @ite _ (a = f t) (Classical.propDecidable _) (36 : ℝ≥0∞)⁻¹ 0)
      = ∑ t : Fin 4 × Fin 3 × Fin 3, if f t = a then (36 : ℝ≥0∞)⁻¹ else 0 :=
          Finset.sum_congr rfl fun t _ ↦ by
            by_cases h : f t = a
            · rw [ite_eq_left h.symm, ite_eq_left h]
            · rw [ite_eq_right (fun ha ↦ h ha.symm), ite_eq_right h]
    _ = ∑ _ ∈ Finset.univ.filter (fun t : Fin 4 × Fin 3 × Fin 3 ↦ f t = a), (36 : ℝ≥0∞)⁻¹ :=
          (Finset.sum_filter _ _).symm
    _ = ((Finset.univ.filter fun t : Fin 4 × Fin 3 × Fin 3 ↦ f t = a).card : ℝ≥0∞) *
          (36 : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]

private lemma flipZ1_unif :
    (PMF.uniformFintype (Fin 4 × Fin 3 × Fin 3)).map flipZ1 = PMF.uniformFintype (Fin 3) := by
  ext j
  rw [unif36_map_apply, PMF.uniformFintype_apply, Fintype.card_fin]
  have hcnt : (Finset.univ.filter fun t : Fin 4 × Fin 3 × Fin 3 ↦ flipZ1 t = j).card = 12 := by
    fin_cases j <;> decide
  rw [hcnt, show ((12 : ℕ) : ℝ≥0∞) = 12 by rfl, show (36 : ℝ≥0∞) = 12 * 3 by norm_num,
    ENNReal.mul_inv (by left; simp) (by left; simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  rfl

private lemma flipZ2_unif :
    (PMF.uniformFintype (Fin 4 × Fin 3 × Fin 3)).map flipZ2 = PMF.uniformFintype (Fin 3) := by
  ext j
  rw [unif36_map_apply, PMF.uniformFintype_apply, Fintype.card_fin]
  have hcnt : (Finset.univ.filter fun t : Fin 4 × Fin 3 × Fin 3 ↦ flipZ2 t = j).card = 12 := by
    fin_cases j <;> decide
  rw [hcnt, show ((12 : ℕ) : ℝ≥0∞) = 12 by rfl, show (36 : ℝ≥0∞) = 12 * 3 by norm_num,
    ENNReal.mul_inv (by left; simp) (by left; simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  rfl

private lemma flipZ1_indep (j : Fin 3) (b : Fin 2) :
    (PMF.uniformFintype (Fin 4 × Fin 3 × Fin 3)).map (fun t ↦ (flipZ1 t, flipG1 t.1)) (j, b) =
      (PMF.uniformFintype (Fin 3)) j *
        ((PMF.uniformFintype (Fin 4 × Fin 3 × Fin 3)).map (fun t ↦ flipG1 t.1)) b := by
  rw [unif36_map_apply, unif36_map_apply, PMF.uniformFintype_apply, Fintype.card_fin]
  have hcnt :
      3 * (Finset.univ.filter fun t : Fin 4 × Fin 3 × Fin 3 ↦
        (flipZ1 t, flipG1 t.1) = (j, b)).card =
        (Finset.univ.filter fun t : Fin 4 × Fin 3 × Fin 3 ↦ flipG1 t.1 = b).card := by
    fin_cases j <;> fin_cases b <;> decide
  rw [← hcnt, Nat.cast_mul, Nat.cast_ofNat]
  calc
    ((Finset.univ.filter fun t : Fin 4 × Fin 3 × Fin 3 ↦
        (flipZ1 t, flipG1 t.1) = (j, b)).card : ℝ≥0∞) * (36 : ℝ≥0∞)⁻¹
      = ((3 : ℝ≥0∞)⁻¹ * (3 : ℝ≥0∞)) * (((Finset.univ.filter fun t : Fin 4 × Fin 3 × Fin 3 ↦
          (flipZ1 t, flipG1 t.1) = (j, b)).card : ℝ≥0∞) * (36 : ℝ≥0∞)⁻¹) := by
          rw [ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
    _ = ((3 : ℕ) : ℝ≥0∞)⁻¹ * ((3 * ((Finset.univ.filter fun t : Fin 4 × Fin 3 × Fin 3 ↦
          (flipZ1 t, flipG1 t.1) = (j, b)).card : ℝ≥0∞)) * (36 : ℝ≥0∞)⁻¹) := by
          simp; ring

private lemma flipZ2_indep (j : Fin 3) (b : Fin 2) :
    (PMF.uniformFintype (Fin 4 × Fin 3 × Fin 3)).map (fun t ↦ (flipZ2 t, flipG2 t.1)) (j, b) =
      (PMF.uniformFintype (Fin 3)) j *
        ((PMF.uniformFintype (Fin 4 × Fin 3 × Fin 3)).map (fun t ↦ flipG2 t.1)) b := by
  rw [unif36_map_apply, unif36_map_apply, PMF.uniformFintype_apply, Fintype.card_fin]
  have hcnt :
      3 * (Finset.univ.filter fun t : Fin 4 × Fin 3 × Fin 3 ↦
        (flipZ2 t, flipG2 t.1) = (j, b)).card =
        (Finset.univ.filter fun t : Fin 4 × Fin 3 × Fin 3 ↦ flipG2 t.1 = b).card := by
    fin_cases j <;> fin_cases b <;> decide
  rw [← hcnt, Nat.cast_mul, Nat.cast_ofNat]
  calc
    ((Finset.univ.filter fun t : Fin 4 × Fin 3 × Fin 3 ↦
        (flipZ2 t, flipG2 t.1) = (j, b)).card : ℝ≥0∞) * (36 : ℝ≥0∞)⁻¹
      = ((3 : ℝ≥0∞)⁻¹ * (3 : ℝ≥0∞)) * (((Finset.univ.filter fun t : Fin 4 × Fin 3 × Fin 3 ↦
          (flipZ2 t, flipG2 t.1) = (j, b)).card : ℝ≥0∞) * (36 : ℝ≥0∞)⁻¹) := by
          rw [ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
    _ = ((3 : ℕ) : ℝ≥0∞)⁻¹ * ((3 * ((Finset.univ.filter fun t : Fin 4 × Fin 3 × Fin 3 ↦
          (flipZ2 t, flipG2 t.1) = (j, b)).card : ℝ≥0∞)) * (36 : ℝ≥0∞)⁻¹) := by
          simp; ring

private lemma flip_proj_fst {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    (PMF.uniformFintype (A × B)).map Prod.fst = PMF.uniformFintype A := by
  rw [← prodPMF_uniformFintype (α := A) (β := B), prodPMF_map_fst]

private lemma flip_proj_snd {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    (PMF.uniformFintype (A × B)).map Prod.snd = PMF.uniformFintype B := by
  rw [← prodPMF_uniformFintype (α := A) (β := B), prodPMF_map_snd]

private lemma flip_mkProdProj {Ω : Type*} {Aux₁ Aux₂ C : Type} [Fintype Ω] [Fintype Aux₁]
    [Nonempty Aux₁] [Fintype Aux₂] [Nonempty Aux₂] [Fintype C] [Nonempty C] (p : PMF Ω)
    (proj : Aux₂ → C)
    (hproj : (PMF.uniformFintype Aux₂).map proj = PMF.uniformFintype C) :
    let p₁ := prodPMF p (PMF.uniformFintype Aux₁)
    let p' := prodPMF p (PMF.uniformFintype (Aux₁ × Aux₂))
    let π : Ω × (Aux₁ × Aux₂) → (Ω × Aux₁) × C := fun z ↦ ((z.1, z.2.1), proj z.2.2)
    p'.map π = prodPMF p₁ (PMF.uniformFintype C) ∧
    Fintype.card ((Ω × Aux₁) × C) ≤ Fintype.card (Ω × (Aux₁ × Aux₂)) := by
  intro p₁ p' π
  have hcardC : Fintype.card C ≤ Fintype.card Aux₂ := by
    refine Fintype.card_le_of_surjective proj fun c ↦ ?_
    have hc : (PMF.uniformFintype C) c ≠ 0 := by simp [PMF.uniformFintype_apply]
    have hmem : c ∈ ((PMF.uniformFintype Aux₂).map proj).support := by
      rw [hproj]; exact (PMF.mem_support_iff _ c).2 hc
    obtain ⟨a, _, ha⟩ := (PMF.mem_support_map_iff proj (PMF.uniformFintype Aux₂) c).1 hmem
    exact ⟨a, ha⟩
  have hle : Fintype.card ((Ω × Aux₁) × C) ≤ Fintype.card (Ω × (Aux₁ × Aux₂)) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcardC)
  refine ⟨?_, hle⟩
  have hassoc : p'.map (fun z : Ω × (Aux₁ × Aux₂) ↦ ((z.1, z.2.1), z.2.2)) =
      prodPMF p₁ (PMF.uniformFintype Aux₂) := by
    ext ⟨⟨ω, a⟩, b⟩
    rw [PMF.map_apply, tsum_eq_single (ω, (a, b))]
    · rw [ite_eq_left rfl, prodPMF_apply, prodPMF_apply, prodPMF_apply,
        PMF.uniformFintype_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
        Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (by left; simp) (by left; simp), mul_assoc]
    · intro ⟨ω', a', b'⟩ hne
      have hne' : ((ω, a), b) ≠ ((ω', a'), b') := fun h ↦ hne <| by
        obtain ⟨h1, rfl⟩ := Prod.mk.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        rfl
      simp [hne']
  rw [show π = (fun z ↦ (z.1, proj z.2)) ∘ (fun z : Ω × (Aux₁ × Aux₂) ↦ ((z.1, z.2.1), z.2.2))
    from rfl, ← PMF.map_comp, hassoc,
    show (fun z : (Ω × Aux₁) × Aux₂ ↦ (z.1, proj z.2)) = (fun z ↦ (id z.1, proj z.2)) from rfl,
    prodPMF_map_prod, PMF.map_id, hproj]

end FlipLiftHelpers

/-- Witness lift for `predFlip` (Lemma `\label{lemma:flip1}`, "if" direction): any triple with
`IsFlipDist p F G₁ G₂` lifts to satisfy `predFlip` on a finite product extension. -/
theorem predFlip_lift {Ω αB αF α₁ α₂ : Type*} [Fintype Ω] [Fintype αB] [Fintype αF]
    [Fintype α₁] [Fintype α₂] {p : PMF Ω} {B : Ω → αB} (hB : IsUniformOnSupport p B)
    (hBc : supportCardRV p B = 2) {F : Ω → αF} {G₁ : Ω → α₁} {G₂ : Ω → α₂}
    (h : IsFlipDist p F G₁ G₂) :
    ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predFlip (prodPMF p (PMF.uniformFintype Aux)) (B ∘ Prod.fst)
        (F ∘ Prod.fst) (G₁ ∘ Prod.fst) (G₂ ∘ Prod.fst) := by
  classical
  rw [isFlipDist_def] at h
  rcases h with ⟨φF, φ₁, φ₂, iF, i1, i2, hm⟩
  let Aux₁ := Fin 3 × Fin 3
  let Ω₁ := Ω × Aux₁
  let p₁ := prodPMF p (PMF.uniformFintype Aux₁)
  let u₀ : Ω → Fin 4 := fun ω ↦ flipToIdx (φF (F ω), φ₁ (G₁ ω), φ₂ (G₂ ω))
  have hp_U0 : p.map u₀ = PMF.uniformFintype (Fin 4) := by
    rw [show u₀ = flipToIdx ∘ (fun ω ↦ (φF (F ω), φ₁ (G₁ ω), φ₂ (G₂ ω))) from rfl,
      ← PMF.map_comp, hm, flipUnifPMF_def, PMF.map_comp]
    have hid : flipToIdx ∘ flipElem = id := funext flipToIdx_flipElem
    rw [hid, PMF.map_id]
  have hcard_ge : 4 ≤ Fintype.card Ω := by
    have hc4 : supportCardRV p u₀ = 4 := rvSuppLift_eq_univ_of_law hp_U0
    exact hc4.symm.trans_le (flip_supportCardRV_le_card_dom p u₀)
  have hle_dom : 4 ≤ Fintype.card Ω₁ := by
    have hc9 : 0 < Fintype.card Aux₁ := Fintype.card_pos
    rw [Fintype.card_prod]
    exact hcard_ge.trans (Nat.le_mul_of_pos_right _ hc9)
  let U₀ : Ω₁ → Fin 4 := fun z ↦ u₀ z.1
  let Z₁₀ : Ω₁ → Fin 3 := fun z ↦ mkFlipZ1 (φ₁ (G₁ z.1)) (U₀ z) z.2.1
  let Z₂₀ : Ω₁ → Fin 3 := fun z ↦ mkFlipZ2 (φ₂ (G₂ z.1)) (U₀ z) z.2.2
  have hU₀_law : p₁.map U₀ = PMF.uniformFintype (Fin 4) := by
    rw [show U₀ = u₀ ∘ Prod.fst from rfl, ← PMF.map_comp, prodPMF_map_fst, hp_U0]
  have hU₀_unif : IsUniformOnSupport p₁ U₀ := by
    rw [isUniformOnSupport_def]
    exact ⟨(4 : ℝ≥0∞)⁻¹, fun x _ ↦ by rw [hU₀_law, PMF.uniformFintype_apply, Fintype.card_fin]; rfl⟩
  have hU₀_card : supportCardRV p₁ U₀ = 4 := rvSuppLift_eq_univ_of_law hU₀_law
  have hphi_flip : ∀ ω ∈ p.support, ∃ i : Fin 4,
      (φF (F ω), φ₁ (G₁ ω), φ₂ (G₂ ω)) = flipElem i := fun ω hω ↦ by
    have hnz : flipUnifPMF (φF (F ω), φ₁ (G₁ ω), φ₂ (G₂ ω)) ≠ 0 := by
      rw [← hm]
      exact ((p.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ p _).2 ⟨ω, hω, rfl⟩)
    rw [flipUnifPMF_ne_zero] at hnz
    rcases hnz with h0 | h1 | h2 | h3
    · exact ⟨0, h0.trans flipElem_zero.symm⟩
    · exact ⟨1, h1.trans flipElem_one.symm⟩
    · exact ⟨2, h2.trans flipElem_two.symm⟩
    · exact ⟨3, h3.trans flipElem_three.symm⟩
  have hphi_eq_flip : ∀ ω ∈ p.support, (φF (F ω), φ₁ (G₁ ω), φ₂ (G₂ ω)) =
      flipElem (u₀ ω) := fun ω hω ↦ by
    obtain ⟨i, hi⟩ := hphi_flip ω hω
    dsimp only [u₀]; rw [hi, flipToIdx_flipElem]
  have hp1_supp : ∀ z : Ω₁, z ∈ p₁.support → z.1 ∈ p.support := fun z hz ↦ by
    have hnz : p₁ z ≠ 0 := (p₁.mem_support_iff z).1 hz
    rw [prodPMF_apply] at hnz
    exact (p.mem_support_iff z.1).2 (left_ne_zero_of_mul hnz)
  have hφF_law : p.map (φF ∘ F) = PMF.uniformFintype (Fin 2) := by
    have : p.map (φF ∘ F) = flipUnifPMF.map Prod.fst := by
      rw [← hm, PMF.map_comp]; rfl
    rw [this, flipUnifPMF_fst]
  have hmap_F_eq : ∀ ω ∈ p.support, p.map F (F ω) = p.map (φF ∘ F) (φF (F ω)) := fun ω hω ↦ by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω' ↦ ?_
    by_cases hω' : p ω' = 0
    · simp [hω']
    · have hsupp : ω' ∈ p.support := (p.mem_support_iff ω').2 hω'
      have hF1 : F ω' ∈ (p.map F).support := (PMF.mem_support_map_iff F p _).2 ⟨ω', hsupp, rfl⟩
      have hF0 : F ω ∈ (p.map F).support := (PMF.mem_support_map_iff F p _).2 ⟨ω, hω, rfl⟩
      by_cases heq : F ω = F ω'
      · simp [heq]
      · have hne : φF (F ω) ≠ φF (F ω') := fun h ↦ heq (iF hF0 hF1 h)
        simp [heq, hne]
  have hF_unif : IsUniformOnSupport p₁ (F ∘ Prod.fst) := by
    refine (isUniformOnSupport_comp_map (prodPMF_map_fst p _) F).2 ?_
    rw [isUniformOnSupport_def]
    refine ⟨(2 : ℝ≥0∞)⁻¹, fun x hx ↦ ?_⟩
    obtain ⟨ω, hω, rfl⟩ := (PMF.mem_support_map_iff F p x).1 (((p.map F).mem_support_iff x).2 hx)
    rw [hmap_F_eq ω hω, hφF_law, PMF.uniformFintype_apply, Fintype.card_fin]
    rfl
  have hF_card : supportCardRV p₁ (F ∘ Prod.fst) = 2 := by
    rw [supportCardRV_comp_map (prodPMF_map_fst p _) F, ← rvSuppLift_card p F]
    have hcard_bij : (rvSuppLift p F).card = (Finset.univ : Finset (Fin 2)).card := by
      refine Finset.card_bij (fun f _ ↦ φF f) (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb hab ↦ iF
          ((p.map F).mem_support_iff a |>.2 (mem_rvSuppLift.1 ha))
          ((p.map F).mem_support_iff b |>.2 (mem_rvSuppLift.1 hb)) hab)
        (fun y _ ↦ ?_)
      have hnz : p.map (φF ∘ F) y ≠ 0 := by
        rw [hφF_law]; simp [PMF.uniformFintype_apply]
      obtain ⟨ω, hω, hωy⟩ := (PMF.mem_support_map_iff (φF ∘ F) p y).1
        (((p.map (φF ∘ F)).mem_support_iff y).2 hnz)
      refine ⟨F ω, mem_rvSuppLift.2
        (((p.map F).mem_support_iff _).1 ((PMF.mem_support_map_iff F p _).2 ⟨ω, hω, rfl⟩)), hωy⟩
    simpa only [Finset.card_univ, Fintype.card_fin] using hcard_bij
  have hq : p₁.map (fun z ↦ (U₀ z, z.2)) = PMF.uniformFintype (Fin 4 × Fin 3 × Fin 3) := by
    have h1 : (fun z : Ω₁ ↦ (U₀ z, z.2)) = (fun z ↦ (u₀ z.1, id z.2)) := rfl
    rw [h1, prodPMF_map_prod, hp_U0, PMF.map_id, prodPMF_uniformFintype]
  have hZ1_agree : ∀ z ∈ p₁.support, Z₁₀ z = flipZ1 (U₀ z, z.2) := fun z hz ↦ by
    have hfl := hphi_eq_flip z.1 (hp1_supp z hz)
    have hG1 : φ₁ (G₁ z.1) = (flipElem (U₀ z)).2.1 := congrArg (fun t ↦ t.2.1) hfl
    dsimp only [Z₁₀]
    rw [hG1]
    exact mkFlipZ1_eq (U₀ z) z.2
  have hZ2_agree : ∀ z ∈ p₁.support, Z₂₀ z = flipZ2 (U₀ z, z.2) := fun z hz ↦ by
    have hfl := hphi_eq_flip z.1 (hp1_supp z hz)
    have hG2 : φ₂ (G₂ z.1) = (flipElem (U₀ z)).2.2 := congrArg (fun t ↦ t.2.2) hfl
    dsimp only [Z₂₀]
    rw [hG2]
    exact mkFlipZ2_eq (U₀ z) z.2
  have hG1_agree : ∀ z ∈ p₁.support, φ₁ (G₁ z.1) = flipG1 (U₀ z) := fun z hz ↦
    congrArg (fun t ↦ t.2.1) (hphi_eq_flip z.1 (hp1_supp z hz))
  have hG2_agree : ∀ z ∈ p₁.support, φ₂ (G₂ z.1) = flipG2 (U₀ z) := fun z hz ↦
    congrArg (fun t ↦ t.2.2) (hphi_eq_flip z.1 (hp1_supp z hz))
  have hZ1_law : p₁.map Z₁₀ = PMF.uniformFintype (Fin 3) := by
    rw [pmf_map_congr_support p₁ hZ1_agree,
      show (fun z : Ω₁ ↦ flipZ1 (U₀ z, z.2)) = flipZ1 ∘ (fun z ↦ (U₀ z, z.2)) from rfl,
      ← PMF.map_comp, hq, flipZ1_unif]
  have hZ2_law : p₁.map Z₂₀ = PMF.uniformFintype (Fin 3) := by
    rw [pmf_map_congr_support p₁ hZ2_agree,
      show (fun z : Ω₁ ↦ flipZ2 (U₀ z, z.2)) = flipZ2 ∘ (fun z ↦ (U₀ z, z.2)) from rfl,
      ← PMF.map_comp, hq, flipZ2_unif]
  have hZ1_unif : IsUniformOnSupport p₁ Z₁₀ := by
    rw [isUniformOnSupport_def]
    exact ⟨(3 : ℝ≥0∞)⁻¹, fun x _ ↦ by rw [hZ1_law, PMF.uniformFintype_apply, Fintype.card_fin]; rfl⟩
  have hZ1_card : supportCardRV p₁ Z₁₀ = 3 := rvSuppLift_eq_univ_of_law hZ1_law
  have hZ2_unif : IsUniformOnSupport p₁ Z₂₀ := by
    rw [isUniformOnSupport_def]
    exact ⟨(3 : ℝ≥0∞)⁻¹, fun x _ ↦ by rw [hZ2_law, PMF.uniformFintype_apply, Fintype.card_fin]; rfl⟩
  have hZ2_card : supportCardRV p₁ Z₂₀ = 3 := rvSuppLift_eq_univ_of_law hZ2_law
  have hZ1_ind : mutualInfoBits p₁ Z₁₀ (G₁ ∘ Prod.fst) = 0 := by
    rw [mutualInfoBits_eq_zero_iff]
    intro j g
    by_cases hg : p.map G₁ g = 0
    · have hg1 : p₁.map (G₁ ∘ Prod.fst) g = 0 := by
        rw [← PMF.map_comp, prodPMF_map_fst]; exact hg
      have hLHS : p₁.map (fun z ↦ (Z₁₀ z, (G₁ ∘ Prod.fst) z)) (j, g) = 0 := by
        by_contra hne
        obtain ⟨z, hz, hzeq⟩ := (PMF.mem_support_map_iff _ p₁ _).1
          (((p₁.map _).mem_support_iff _).2 hne)
        have hnz : p₁.map (G₁ ∘ Prod.fst) g ≠ 0 := by
          rw [← (Prod.mk.inj hzeq).2]
          exact ((p₁.map _).mem_support_iff _).1
            ((PMF.mem_support_map_iff _ p₁ _).2 ⟨z, hz, rfl⟩)
        exact hnz hg1
      rw [hLHS, hg1, mul_zero]
    · have hg_supp : g ∈ (p.map G₁).support := (p.map G₁).mem_support_iff g |>.2 hg
      have hLHS : p₁.map (fun z ↦ (Z₁₀ z, (G₁ ∘ Prod.fst) z)) (j, g) =
          (PMF.uniformFintype (Fin 4 × Fin 3 × Fin 3)).map
            (fun t ↦ (flipZ1 t, flipG1 t.1)) (j, φ₁ g) := by
        rw [← hq, PMF.map_comp, PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun z ↦ ?_
        by_cases hz0 : p₁ z = 0
        · simp [hz0]
        · have hz : z ∈ p₁.support := (p₁.mem_support_iff z).2 hz0
          have hgz_supp : G₁ z.1 ∈ (p.map G₁).support :=
            (PMF.mem_support_map_iff G₁ p _).2 ⟨z.1, hp1_supp z hz, rfl⟩
          have hiff : G₁ z.1 = g ↔ flipG1 (U₀ z) = φ₁ g := by
            rw [← hG1_agree z hz]
            exact ⟨congrArg φ₁, fun heq ↦ i1 hgz_supp hg_supp heq⟩
          dsimp only [Function.comp_apply]
          rw [hZ1_agree z hz]
          by_cases h1 : flipZ1 (U₀ z, z.2) = j <;> by_cases h2 : G₁ z.1 = g
          · have h2' := hiff.1 h2; simp [h1, h2, h2']
          · have h2' : flipG1 (U₀ z) ≠ φ₁ g := fun hh ↦ h2 (hiff.2 hh)
            have ha : (j, g) ≠ (flipZ1 (U₀ z, z.2), G₁ z.1) := fun h ↦ h2 (Prod.mk.inj h).2.symm
            have hb : (j, φ₁ g) ≠ (flipZ1 (U₀ z, z.2), flipG1 (U₀ z)) :=
              fun h ↦ h2' (Prod.mk.inj h).2.symm
            simp [ha, hb]
          · have ha : (j, g) ≠ (flipZ1 (U₀ z, z.2), G₁ z.1) := fun h ↦ h1 (Prod.mk.inj h).1.symm
            have hb : (j, φ₁ g) ≠ (flipZ1 (U₀ z, z.2), flipG1 (U₀ z)) :=
              fun h ↦ h1 (Prod.mk.inj h).1.symm
            simp [ha, hb]
          · have ha : (j, g) ≠ (flipZ1 (U₀ z, z.2), G₁ z.1) := fun h ↦ h1 (Prod.mk.inj h).1.symm
            have hb : (j, φ₁ g) ≠ (flipZ1 (U₀ z, z.2), flipG1 (U₀ z)) :=
              fun h ↦ h1 (Prod.mk.inj h).1.symm
            simp [ha, hb]
      have hG_eq : p₁.map (G₁ ∘ Prod.fst) g =
          (PMF.uniformFintype (Fin 4 × Fin 3 × Fin 3)).map (fun t ↦ flipG1 t.1) (φ₁ g) := by
        rw [← hq, PMF.map_comp, PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun z ↦ ?_
        by_cases hz0 : p₁ z = 0
        · simp [hz0]
        · have hz : z ∈ p₁.support := (p₁.mem_support_iff z).2 hz0
          have hgz_supp : G₁ z.1 ∈ (p.map G₁).support :=
            (PMF.mem_support_map_iff G₁ p _).2 ⟨z.1, hp1_supp z hz, rfl⟩
          have hiff : g = G₁ z.1 ↔ φ₁ g = flipG1 (U₀ z) := by
            rw [← hG1_agree z hz]
            exact ⟨congrArg φ₁, fun heq ↦ i1 hg_supp hgz_supp heq⟩
          dsimp only [Function.comp_apply]
          by_cases h2 : g = G₁ z.1
          · rw [ite_eq_left h2, ite_eq_left (hiff.1 h2)]
          · rw [ite_eq_right h2, ite_eq_right (fun hh ↦ h2 (hiff.2 hh))]
      rw [hLHS, hG_eq, hZ1_law, flipZ1_indep]
  have hZ2_ind : mutualInfoBits p₁ Z₂₀ (G₂ ∘ Prod.fst) = 0 := by
    rw [mutualInfoBits_eq_zero_iff]
    intro j g
    by_cases hg : p.map G₂ g = 0
    · have hg2 : p₁.map (G₂ ∘ Prod.fst) g = 0 := by
        rw [← PMF.map_comp, prodPMF_map_fst]; exact hg
      have hLHS : p₁.map (fun z ↦ (Z₂₀ z, (G₂ ∘ Prod.fst) z)) (j, g) = 0 := by
        by_contra hne
        obtain ⟨z, hz, hzeq⟩ := (PMF.mem_support_map_iff _ p₁ _).1
          (((p₁.map _).mem_support_iff _).2 hne)
        have hnz : p₁.map (G₂ ∘ Prod.fst) g ≠ 0 := by
          rw [← (Prod.mk.inj hzeq).2]
          exact ((p₁.map _).mem_support_iff _).1
            ((PMF.mem_support_map_iff _ p₁ _).2 ⟨z, hz, rfl⟩)
        exact hnz hg2
      rw [hLHS, hg2, mul_zero]
    · have hg_supp : g ∈ (p.map G₂).support := (p.map G₂).mem_support_iff g |>.2 hg
      have hLHS : p₁.map (fun z ↦ (Z₂₀ z, (G₂ ∘ Prod.fst) z)) (j, g) =
          (PMF.uniformFintype (Fin 4 × Fin 3 × Fin 3)).map
            (fun t ↦ (flipZ2 t, flipG2 t.1)) (j, φ₂ g) := by
        rw [← hq, PMF.map_comp, PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun z ↦ ?_
        by_cases hz0 : p₁ z = 0
        · simp [hz0]
        · have hz : z ∈ p₁.support := (p₁.mem_support_iff z).2 hz0
          have hgz_supp : G₂ z.1 ∈ (p.map G₂).support :=
            (PMF.mem_support_map_iff G₂ p _).2 ⟨z.1, hp1_supp z hz, rfl⟩
          have hiff : G₂ z.1 = g ↔ flipG2 (U₀ z) = φ₂ g := by
            rw [← hG2_agree z hz]
            exact ⟨congrArg φ₂, fun heq ↦ i2 hgz_supp hg_supp heq⟩
          dsimp only [Function.comp_apply]
          rw [hZ2_agree z hz]
          by_cases h1 : flipZ2 (U₀ z, z.2) = j <;> by_cases h2 : G₂ z.1 = g
          · have h2' := hiff.1 h2; simp [h1, h2, h2']
          · have h2' : flipG2 (U₀ z) ≠ φ₂ g := fun hh ↦ h2 (hiff.2 hh)
            have ha : (j, g) ≠ (flipZ2 (U₀ z, z.2), G₂ z.1) := fun h ↦ h2 (Prod.mk.inj h).2.symm
            have hb : (j, φ₂ g) ≠ (flipZ2 (U₀ z, z.2), flipG2 (U₀ z)) :=
              fun h ↦ h2' (Prod.mk.inj h).2.symm
            simp [ha, hb]
          · have ha : (j, g) ≠ (flipZ2 (U₀ z, z.2), G₂ z.1) := fun h ↦ h1 (Prod.mk.inj h).1.symm
            have hb : (j, φ₂ g) ≠ (flipZ2 (U₀ z, z.2), flipG2 (U₀ z)) :=
              fun h ↦ h1 (Prod.mk.inj h).1.symm
            simp [ha, hb]
          · have ha : (j, g) ≠ (flipZ2 (U₀ z, z.2), G₂ z.1) := fun h ↦ h1 (Prod.mk.inj h).1.symm
            have hb : (j, φ₂ g) ≠ (flipZ2 (U₀ z, z.2), flipG2 (U₀ z)) :=
              fun h ↦ h1 (Prod.mk.inj h).1.symm
            simp [ha, hb]
      have hG_eq : p₁.map (G₂ ∘ Prod.fst) g =
          (PMF.uniformFintype (Fin 4 × Fin 3 × Fin 3)).map (fun t ↦ flipG2 t.1) (φ₂ g) := by
        rw [← hq, PMF.map_comp, PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun z ↦ ?_
        by_cases hz0 : p₁ z = 0
        · simp [hz0]
        · have hz : z ∈ p₁.support := (p₁.mem_support_iff z).2 hz0
          have hgz_supp : G₂ z.1 ∈ (p.map G₂).support :=
            (PMF.mem_support_map_iff G₂ p _).2 ⟨z.1, hp1_supp z hz, rfl⟩
          have hiff : g = G₂ z.1 ↔ φ₂ g = flipG2 (U₀ z) := by
            rw [← hG2_agree z hz]
            exact ⟨congrArg φ₂, fun heq ↦ i2 hg_supp hgz_supp heq⟩
          dsimp only [Function.comp_apply]
          by_cases h2 : g = G₂ z.1
          · rw [ite_eq_left h2, ite_eq_left (hiff.1 h2)]
          · rw [ite_eq_right h2, ite_eq_right (fun hh ↦ h2 (hiff.2 hh))]
      rw [hLHS, hG_eq, hZ2_law, flipZ2_indep]
  have hU_G1Z1 : condEntropyBits p₁ U₀ (fun z ↦ (G₁ z.1, Z₁₀ z)) = 0 := by
    refine (condEntropyBits_eq_zero_iff_exists_fun p₁ U₀ _).2
      ⟨fun ⟨g, j⟩ ↦ recFlipU1 (φ₁ g) j, fun z hz ↦ ?_⟩
    dsimp only
    rw [hZ1_agree z hz, hG1_agree z hz]
    exact (recFlipU1_eq (U₀ z) z.2).symm
  have hU_G2Z2 : condEntropyBits p₁ U₀ (fun z ↦ (G₂ z.1, Z₂₀ z)) = 0 := by
    refine (condEntropyBits_eq_zero_iff_exists_fun p₁ U₀ _).2
      ⟨fun ⟨g, j⟩ ↦ recFlipU2 (φ₂ g) j, fun z hz ↦ ?_⟩
    dsimp only
    rw [hZ2_agree z hz, hG2_agree z hz]
    exact (recFlipU2_eq (U₀ z) z.2).symm
  obtain ⟨ω₀, _⟩ := p.support_nonempty
  let invF : Fin 2 → αF := fun b ↦
    if h : ∃ f ∈ (p.map F).support, φF f = b then Classical.choose h else F ω₀
  let inv₁ : Fin 2 → α₁ := fun b ↦
    if h : ∃ g ∈ (p.map G₁).support, φ₁ g = b then Classical.choose h else G₁ ω₀
  let inv₂ : Fin 2 → α₂ := fun b ↦
    if h : ∃ g ∈ (p.map G₂).support, φ₂ g = b then Classical.choose h else G₂ ω₀
  have hinvF : ∀ ω ∈ p.support, invF (φF (F ω)) = F ω := fun ω hω ↦ by
    have hmF : F ω ∈ (p.map F).support := (PMF.mem_support_map_iff F p _).2 ⟨ω, hω, rfl⟩
    have hex : ∃ f ∈ (p.map F).support, φF f = φF (F ω) := ⟨F ω, hmF, rfl⟩
    dsimp only [invF]; rw [dite_eq_left hex]
    have hsp := Classical.choose_spec hex
    exact iF hsp.1 hmF hsp.2
  have hinv₁ : ∀ ω ∈ p.support, inv₁ (φ₁ (G₁ ω)) = G₁ ω := fun ω hω ↦ by
    have hm1 : G₁ ω ∈ (p.map G₁).support := (PMF.mem_support_map_iff G₁ p _).2 ⟨ω, hω, rfl⟩
    have hex : ∃ g ∈ (p.map G₁).support, φ₁ g = φ₁ (G₁ ω) := ⟨G₁ ω, hm1, rfl⟩
    dsimp only [inv₁]; rw [dite_eq_left hex]
    have hsp := Classical.choose_spec hex
    exact i1 hsp.1 hm1 hsp.2
  have hinv₂ : ∀ ω ∈ p.support, inv₂ (φ₂ (G₂ ω)) = G₂ ω := fun ω hω ↦ by
    have hm2 : G₂ ω ∈ (p.map G₂).support := (PMF.mem_support_map_iff G₂ p _).2 ⟨ω, hω, rfl⟩
    have hex : ∃ g ∈ (p.map G₂).support, φ₂ g = φ₂ (G₂ ω) := ⟨G₂ ω, hm2, rfl⟩
    dsimp only [inv₂]; rw [dite_eq_left hex]
    have hsp := Classical.choose_spec hex
    exact i2 hsp.1 hm2 hsp.2
  have hFG_U : condEntropyBits p₁ (fun z ↦ (F z.1, G₁ z.1, G₂ z.1)) U₀ = 0 := by
    refine (condEntropyBits_eq_zero_iff_exists_fun p₁ _ U₀).2
      ⟨fun i ↦ (invF (flipElem i).1, inv₁ (flipElem i).2.1, inv₂ (flipElem i).2.2), fun z hz ↦ ?_⟩
    have hsupp := hp1_supp z hz
    have hfl := hphi_eq_flip z.1 hsupp
    have h1 : (flipElem (U₀ z)).1 = φF (F z.1) := (congrArg Prod.fst hfl).symm
    have h2 : (flipElem (U₀ z)).2.1 = φ₁ (G₁ z.1) := (congrArg (fun t ↦ t.2.1) hfl).symm
    have h3 : (flipElem (U₀ z)).2.2 = φ₂ (G₂ z.1) := (congrArg (fun t ↦ t.2.2) hfl).symm
    dsimp only
    rw [h1, h2, h3, hinvF z.1 hsupp, hinv₁ z.1 hsupp, hinv₂ z.1 hsupp]
  have hcmi : condMutualInfoBits p G₁ G₂ F = 0 := by
    rw [condMutualInfoBits_eq_zero_iff]
    intro g₁ g₂ f
    by_cases h1 : g₁ ∈ (p.map G₁).support
    swap
    · have ha : p.map (fun ω ↦ (G₁ ω, G₂ ω, F ω)) (g₁, g₂, f) = 0 := by
        by_contra hne
        obtain ⟨ω, hω, hωeq⟩ := (PMF.mem_support_map_iff _ p _).1
          (((p.map _).mem_support_iff _).2 hne)
        exact h1 ((Prod.mk.inj hωeq).1 ▸ (PMF.mem_support_map_iff G₁ p _).2 ⟨ω, hω, rfl⟩)
      have hb : p.map (fun ω ↦ (G₁ ω, F ω)) (g₁, f) = 0 := by
        by_contra hne
        obtain ⟨ω, hω, hωeq⟩ := (PMF.mem_support_map_iff _ p _).1
          (((p.map _).mem_support_iff _).2 hne)
        exact h1 ((Prod.mk.inj hωeq).1 ▸ (PMF.mem_support_map_iff G₁ p _).2 ⟨ω, hω, rfl⟩)
      rw [ha, hb, zero_mul, zero_mul]
    by_cases h2 : g₂ ∈ (p.map G₂).support
    swap
    · have ha : p.map (fun ω ↦ (G₁ ω, G₂ ω, F ω)) (g₁, g₂, f) = 0 := by
        by_contra hne
        obtain ⟨ω, hω, hωeq⟩ := (PMF.mem_support_map_iff _ p _).1
          (((p.map _).mem_support_iff _).2 hne)
        exact h2 ((Prod.mk.inj (Prod.mk.inj hωeq).2).1 ▸
          (PMF.mem_support_map_iff G₂ p _).2 ⟨ω, hω, rfl⟩)
      have hb : p.map (fun ω ↦ (G₂ ω, F ω)) (g₂, f) = 0 := by
        by_contra hne
        obtain ⟨ω, hω, hωeq⟩ := (PMF.mem_support_map_iff _ p _).1
          (((p.map _).mem_support_iff _).2 hne)
        exact h2 ((Prod.mk.inj hωeq).1 ▸ (PMF.mem_support_map_iff G₂ p _).2 ⟨ω, hω, rfl⟩)
      rw [ha, hb, zero_mul, mul_zero]
    by_cases hf : f ∈ (p.map F).support
    swap
    · have ha : p.map (fun ω ↦ (G₁ ω, G₂ ω, F ω)) (g₁, g₂, f) = 0 := by
        by_contra hne
        obtain ⟨ω, hω, hωeq⟩ := (PMF.mem_support_map_iff _ p _).1
          (((p.map _).mem_support_iff _).2 hne)
        exact hf ((Prod.mk.inj (Prod.mk.inj hωeq).2).2 ▸
          (PMF.mem_support_map_iff F p _).2 ⟨ω, hω, rfl⟩)
      have hb : p.map (fun ω ↦ (G₁ ω, F ω)) (g₁, f) = 0 := by
        by_contra hne
        obtain ⟨ω, hω, hωeq⟩ := (PMF.mem_support_map_iff _ p _).1
          (((p.map _).mem_support_iff _).2 hne)
        exact hf ((Prod.mk.inj hωeq).2 ▸ (PMF.mem_support_map_iff F p _).2 ⟨ω, hω, rfl⟩)
      rw [ha, hb, zero_mul, zero_mul]
    have h12F : p.map (fun ω ↦ (G₁ ω, G₂ ω, F ω)) (g₁, g₂, f) =
        flipUnifPMF (φF f, φ₁ g₁, φ₂ g₂) := by
      rw [← hm, PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      by_cases hω0 : p ω = 0
      · simp [hω0]
      · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
        have hFω : F ω ∈ (p.map F).support := (PMF.mem_support_map_iff F p _).2 ⟨ω, hω, rfl⟩
        have h1ω : G₁ ω ∈ (p.map G₁).support := (PMF.mem_support_map_iff G₁ p _).2 ⟨ω, hω, rfl⟩
        have h2ω : G₂ ω ∈ (p.map G₂).support := (PMF.mem_support_map_iff G₂ p _).2 ⟨ω, hω, rfl⟩
        by_cases heq : (g₁, g₂, f) = (G₁ ω, G₂ ω, F ω)
        · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
          simp
        · have hne : (φF f, φ₁ g₁, φ₂ g₂) ≠ (φF (F ω), φ₁ (G₁ ω), φ₂ (G₂ ω)) := fun h' ↦ heq <| by
            obtain ⟨ha, hbc⟩ := Prod.mk.inj h'
            obtain ⟨hb, hc⟩ := Prod.mk.inj hbc
            exact Prod.ext (i1 h1 h1ω hb) (Prod.ext (i2 h2 h2ω hc) (iF hf hFω ha))
          simp [heq, hne]
    have h1F : p.map (fun ω ↦ (G₁ ω, F ω)) (g₁, f) =
        flipUnifPMF.map (fun t ↦ (t.2.1, t.1)) (φ₁ g₁, φF f) := by
      rw [← hm, PMF.map_comp, PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      by_cases hω0 : p ω = 0
      · simp [hω0]
      · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
        have hFω : F ω ∈ (p.map F).support := (PMF.mem_support_map_iff F p _).2 ⟨ω, hω, rfl⟩
        have h1ω : G₁ ω ∈ (p.map G₁).support := (PMF.mem_support_map_iff G₁ p _).2 ⟨ω, hω, rfl⟩
        by_cases heq : (g₁, f) = (G₁ ω, F ω)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          simp
        · have hne : (φ₁ g₁, φF f) ≠ (φ₁ (G₁ ω), φF (F ω)) := fun h' ↦ heq <| by
            obtain ⟨hb, ha⟩ := Prod.mk.inj h'
            exact Prod.ext (i1 h1 h1ω hb) (iF hf hFω ha)
          simp [heq, hne]
    have h2F : p.map (fun ω ↦ (G₂ ω, F ω)) (g₂, f) =
        flipUnifPMF.map (fun t ↦ (t.2.2, t.1)) (φ₂ g₂, φF f) := by
      rw [← hm, PMF.map_comp, PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      by_cases hω0 : p ω = 0
      · simp [hω0]
      · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
        have hFω : F ω ∈ (p.map F).support := (PMF.mem_support_map_iff F p _).2 ⟨ω, hω, rfl⟩
        have h2ω : G₂ ω ∈ (p.map G₂).support := (PMF.mem_support_map_iff G₂ p _).2 ⟨ω, hω, rfl⟩
        by_cases heq : (g₂, f) = (G₂ ω, F ω)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          simp
        · have hne : (φ₂ g₂, φF f) ≠ (φ₂ (G₂ ω), φF (F ω)) := fun h' ↦ heq <| by
            obtain ⟨hc, ha⟩ := Prod.mk.inj h'
            exact Prod.ext (i2 h2 h2ω hc) (iF hf hFω ha)
          simp [heq, hne]
    have hF_val : p.map F f = (2 : ℝ≥0∞)⁻¹ := by
      obtain ⟨ω, hω, rfl⟩ := (PMF.mem_support_map_iff F p f).1 hf
      rw [hmap_F_eq ω hω, hφF_law, PMF.uniformFintype_apply, Fintype.card_fin]
      rfl
    have h44 : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (by left; simp) (by left; simp), ← mul_assoc,
        ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    rw [h12F, h1F, h2F, hF_val, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    generalize ha : φF f = a
    generalize hb : φ₁ g₁ = b
    generalize hc : φ₂ g₂ = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
    · simp [flipUnifPMF_eval, Fintype.sum_prod_type, Fin.sum_univ_two, h44, mul_comm]
  have hB₁_u : IsUniformOnSupport p₁ (B ∘ Prod.fst) :=
    (isUniformOnSupport_comp_map (prodPMF_map_fst p _) B).2 hB
  have hB₁_c : supportCardRV p₁ (B ∘ Prod.fst) = 2 := by
    rw [supportCardRV_comp_map (prodPMF_map_fst p _) B, hBc]
  have gU := predUnifK_lift hB₁_u hB₁_c 4 unifRat4 unifRat5 hU₀_unif hU₀_card
  have gF := predUnifK_lift hB₁_u hB₁_c 2 unifRat2 unifRat3 hF_unif hF_card
  have gZ1 := predUnifK_lift hB₁_u hB₁_c 3 unifRat3 unifRat4 hZ1_unif hZ1_card
  have gZ2 := predUnifK_lift hB₁_u hB₁_c 3 unifRat3 unifRat4 hZ2_unif hZ2_card
  let AU := Classical.choose gU
  let _ : Fintype AU := Classical.choose (Classical.choose_spec gU)
  let _ : Nonempty AU := Classical.choose (Classical.choose_spec (Classical.choose_spec gU))
  have sU := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec gU))
  let AF := Classical.choose gF
  let _ : Fintype AF := Classical.choose (Classical.choose_spec gF)
  let _ : Nonempty AF := Classical.choose (Classical.choose_spec (Classical.choose_spec gF))
  have sF := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec gF))
  let AZ1 := Classical.choose gZ1
  let _ : Fintype AZ1 := Classical.choose (Classical.choose_spec gZ1)
  let _ : Nonempty AZ1 := Classical.choose (Classical.choose_spec (Classical.choose_spec gZ1))
  have sZ1 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec gZ1))
  let AZ2 := Classical.choose gZ2
  let _ : Fintype AZ2 := Classical.choose (Classical.choose_spec gZ2)
  let _ : Nonempty AZ2 := Classical.choose (Classical.choose_spec (Classical.choose_spec gZ2))
  have sZ2 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec gZ2))
  let Aux₂ := AU × AF × AZ1 × AZ2
  let Aux := Aux₁ × Aux₂
  let p' := prodPMF p (PMF.uniformFintype Aux)
  let π₁ : Ω × Aux → Ω₁ := fun z ↦ (z.1, z.2.1)
  have hπ₁ : p'.map π₁ = p₁ := by
    rw [show π₁ = (fun z ↦ (id z.1, Prod.fst z.2)) from rfl, prodPMF_map_prod, PMF.map_id,
      flip_proj_fst]
  let πU : Ω × Aux → Ω₁ × AU := fun z ↦ ((z.1, z.2.1), z.2.2.1)
  have ⟨hπU, hcU⟩ := flip_mkProdProj (Aux₁ := Aux₁) (Aux₂ := Aux₂) p Prod.fst flip_proj_fst
  let πF : Ω × Aux → Ω₁ × AF := fun z ↦ ((z.1, z.2.1), z.2.2.2.1)
  have ⟨hπF, hcF⟩ := flip_mkProdProj (Aux₁ := Aux₁) (Aux₂ := Aux₂) p (fun a : Aux₂ ↦ a.2.1) (by
    rw [show (fun a : Aux₂ ↦ a.2.1) = Prod.fst ∘ Prod.snd from rfl, ← PMF.map_comp,
      flip_proj_snd, flip_proj_fst])
  let πZ1 : Ω × Aux → Ω₁ × AZ1 := fun z ↦ ((z.1, z.2.1), z.2.2.2.2.1)
  have ⟨hπZ1, hcZ1⟩ := flip_mkProdProj (Aux₁ := Aux₁) (Aux₂ := Aux₂) p
    (fun a : Aux₂ ↦ a.2.2.1) (by
      rw [show (fun a : Aux₂ ↦ a.2.2.1) = Prod.fst ∘ Prod.snd ∘ Prod.snd from rfl,
        ← PMF.map_comp, ← PMF.map_comp, flip_proj_snd, flip_proj_snd, flip_proj_fst])
  let πZ2 : Ω × Aux → Ω₁ × AZ2 := fun z ↦ ((z.1, z.2.1), z.2.2.2.2.2)
  have ⟨hπZ2, hcZ2⟩ := flip_mkProdProj (Aux₁ := Aux₁) (Aux₂ := Aux₂) p
    (fun a : Aux₂ ↦ a.2.2.2) (by
      rw [show (fun a : Aux₂ ↦ a.2.2.2) = Prod.snd ∘ Prod.snd ∘ Prod.snd from rfl,
        ← PMF.map_comp, ← PMF.map_comp, flip_proj_snd, flip_proj_snd, flip_proj_snd])
  have hcard₁ : Fintype.card Ω₁ ≤ Fintype.card (Ω × Aux) := by
    rw [Fintype.card_prod (α := Ω) (β := Aux₁), Fintype.card_prod (α := Ω) (β := Aux)]
    refine Nat.mul_le_mul_left _ ?_
    rw [Fintype.card_prod (α := Aux₁) (β := Aux₂)]
    exact Nat.le_mul_of_pos_right _ (Fintype.card_pos (α := Aux₂))
  have hle_U : 4 ≤ Fintype.card (Ω × Aux) := hle_dom.trans hcard₁
  have hle_Z : 3 ≤ Fintype.card (Ω × Aux) := (by decide : 3 ≤ 4).trans hle_U
  let eU : Fin 4 → Fin (Fintype.card (Ω × Aux)) := Fin.castLE hle_U
  let eZ : Fin 3 → Fin (Fintype.card (Ω × Aux)) := Fin.castLE hle_Z
  have heU : Function.Injective eU := Fin.castLE_injective hle_U
  have heZ : Function.Injective eZ := Fin.castLE_injective hle_Z
  refine ⟨Aux, inferInstance, inferInstance, ?_⟩
  rw [predFlip_def]
  refine ⟨eU ∘ U₀ ∘ π₁, eZ ∘ Z₁₀ ∘ π₁, eZ ∘ Z₂₀ ∘ π₁, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [supportCardRV_comp_inj_map p' _ heU, supportCardRV_comp_map hπ₁, hU₀_card]
  · rw [supportCardRV_comp_inj_map p' _ heZ, supportCardRV_comp_map hπ₁, hZ1_card]
  · rw [supportCardRV_comp_inj_map p' _ heZ, supportCardRV_comp_map hπ₁, hZ2_card]
  · have hKU := predUnifK_comp_inj (predUnifK_comp_map hπU hcU sU)
      (Function.injective_id : Function.Injective id) heU
    change predUnifK p' (B ∘ Prod.fst) 4 unifRat4 unifRat5 (eU ∘ U₀ ∘ π₁) at hKU
    exact hKU
  · have hKF := predUnifK_comp_map hπF hcF sF
    change predUnifK p' (B ∘ Prod.fst) 2 unifRat2 unifRat3 (F ∘ Prod.fst) at hKF
    exact hKF
  · change condEntropyBits p' ((fun z : Ω₁ ↦ (F z.1, G₁ z.1, G₂ z.1)) ∘ π₁)
      (eU ∘ (U₀ ∘ π₁)) = 0
    rw [condEntropyBits_comp_inj_right p' _ (U₀ ∘ π₁) heU]
    exact (condEntropyBits_comp_map_eq_zero hπ₁ _ U₀).2 hFG_U
  · have hfst : p'.map Prod.fst = p := prodPMF_map_fst p _
    exact (condMutualInfoBits_comp_map_eq_zero hfst G₁ G₂ F).2 hcmi
  · have hKZ1 := predUnifK_comp_inj (predUnifK_comp_map hπZ1 hcZ1 sZ1)
      (Function.injective_id : Function.Injective id) heZ
    change predUnifK p' (B ∘ Prod.fst) 3 unifRat3 unifRat4 (eZ ∘ Z₁₀ ∘ π₁) at hKZ1
    exact hKZ1
  · change mutualInfoBits p' (eZ ∘ (Z₁₀ ∘ π₁)) ((G₁ ∘ Prod.fst) ∘ π₁) = 0
    rw [mutualInfoBits_def, condMutualInfoBits_comp_inj_left p' (Z₁₀ ∘ π₁) _ _ heZ,
      ← mutualInfoBits_def]
    exact (mutualInfoBits_comp_map_eq_zero hπ₁ Z₁₀ (G₁ ∘ Prod.fst)).2 hZ1_ind
  · have hπ_eq : (fun z : Ω × Aux ↦ ((G₁ ∘ Prod.fst) z, (eZ ∘ Z₁₀ ∘ π₁) z)) =
        (Prod.map id eZ) ∘ ((fun z : Ω₁ ↦ (G₁ z.1, Z₁₀ z)) ∘ π₁) := rfl
    rw [hπ_eq, condEntropyBits_comp_inj_right p' (eU ∘ U₀ ∘ π₁) _
      (Function.injective_id.prodMap heZ),
      show eU ∘ U₀ ∘ π₁ = eU ∘ (U₀ ∘ π₁) from rfl,
      condEntropyBits_comp_inj_left p' (U₀ ∘ π₁) _ heU]
    exact (condEntropyBits_comp_map_eq_zero hπ₁ U₀ _).2 hU_G1Z1
  · have hKZ2 := predUnifK_comp_inj (predUnifK_comp_map hπZ2 hcZ2 sZ2)
      (Function.injective_id : Function.Injective id) heZ
    change predUnifK p' (B ∘ Prod.fst) 3 unifRat3 unifRat4 (eZ ∘ Z₂₀ ∘ π₁) at hKZ2
    exact hKZ2
  · change mutualInfoBits p' (eZ ∘ (Z₂₀ ∘ π₁)) ((G₂ ∘ Prod.fst) ∘ π₁) = 0
    rw [mutualInfoBits_def, condMutualInfoBits_comp_inj_left p' (Z₂₀ ∘ π₁) _ _ heZ,
      ← mutualInfoBits_def]
    exact (mutualInfoBits_comp_map_eq_zero hπ₁ Z₂₀ (G₂ ∘ Prod.fst)).2 hZ2_ind
  · have hπ_eq : (fun z : Ω × Aux ↦ ((G₂ ∘ Prod.fst) z, (eZ ∘ Z₂₀ ∘ π₁) z)) =
        (Prod.map id eZ) ∘ ((fun z : Ω₁ ↦ (G₂ z.1, Z₂₀ z)) ∘ π₁) := rfl
    rw [hπ_eq, condEntropyBits_comp_inj_right p' (eU ∘ U₀ ∘ π₁) _
      (Function.injective_id.prodMap heZ),
      show eU ∘ U₀ ∘ π₁ = eU ∘ (U₀ ∘ π₁) from rfl,
      condEntropyBits_comp_inj_left p' (U₀ ∘ π₁) _ heU]
    exact (condEntropyBits_comp_map_eq_zero hπ₁ U₀ _).2 hU_G2Z2

end Papers.arxiv_2408_02550
