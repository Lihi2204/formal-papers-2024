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

public import Papers.arxiv_2408_02550.PredicatesLabelsSat
public import Papers.arxiv_2408_02550.PredicatesFlipLift

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Witness Lifts for $\mathrm{Sw}$ and $\mathrm{Col}'$

Constructive product-space witness lifts ("if" / satisfiability direction) for the bit-switch
predicate $\mathrm{Sw}(W^k, V^k, \bar{V}^k, F)$ and polynomial-size color predicate
$\mathrm{Col}'(W^{k+1}, V^{k+1}, \bar{V}^{k+1}, F)$ from Section 4.3 of
Michał Makowski's paper *On the Complexity of the Conditional Independence Implication Problem With
Bounded Cardinalities* (`arXiv:2408.02550v1`).

## Main declarations

- `predSw_lift`: any `F ~ Unif(2)` and `W : Ω → Fin k → Fin 2` with each `W · i ~ Unif(2)` and
  `I(W; F) = 0` lift on a finite uniform product extension to satisfy `predSw` with
  `V ω i = (1 - W ω i) * F ω` and `Vb ω i = W ω i * F ω`.
- `predCol'_lift`: adding `∀ ω ∈ p.support, IsValidLabelBitVec (W ω)` lifts to `predCol'`.

## Source correspondence

- `ci-conexptime.tex`, Section 4.3 (`\label{section:labels}`,
  lines 695–696 and 741–766): satisfiability of $\mathrm{Sw}$ and $\mathrm{Col}'$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

section LabelsLiftHelpers

private lemma uniformFintype_prod_fst_lbl {A B : Type*} [Fintype A] [Nonempty A] [Fintype B]
    [Nonempty B] :
    (PMF.uniformFintype (A × B)).map Prod.fst = PMF.uniformFintype A := by
  rw [← prodPMF_uniformFintype (α := A) (β := B), prodPMF_map_fst]

private lemma uniformFintype_prod_snd_lbl {A B : Type*} [Fintype A] [Nonempty A] [Fintype B]
    [Nonempty B] :
    (PMF.uniformFintype (A × B)).map Prod.snd = PMF.uniformFintype B := by
  rw [← prodPMF_uniformFintype (α := A) (β := B), prodPMF_map_snd]

private lemma prodPMF_map_snd_proj_lbl {Ω α α' : Type*} (p : PMF Ω) {q : PMF α} {q' : PMF α'}
    {π : α' → α} (hπ : q'.map π = q) :
    (prodPMF p q').map (fun z ↦ (z.1, π z.2)) = prodPMF p q := by
  rw [show (fun z : Ω × α' ↦ (z.1, π z.2)) = (fun z ↦ (id z.1, π z.2)) from rfl,
    prodPMF_map_prod, PMF.map_id, hπ]

private lemma card_le_of_uniform_map_lbl {A C : Type*} [Fintype A] [Nonempty A] [Fintype C]
    [Nonempty C] {proj : A → C} (h : (PMF.uniformFintype A).map proj = PMF.uniformFintype C) :
    Fintype.card C ≤ Fintype.card A := by
  refine Fintype.card_le_of_surjective proj fun c ↦ ?_
  have hc : (PMF.uniformFintype C) c ≠ 0 := by simp [PMF.uniformFintype_apply]
  have hmem : c ∈ ((PMF.uniformFintype A).map proj).support := by
    rw [h]; exact (PMF.mem_support_iff _ c).2 hc
  obtain ⟨a, _, ha⟩ := (PMF.mem_support_map_iff proj (PMF.uniformFintype A) c).1 hmem
  exact ⟨a, ha⟩

private lemma lbl_supportCardRV_le_card_dom {Ω α : Type*} [Fintype Ω]
    (p : PMF Ω) (X : Ω → α) : supportCardRV p X ≤ Fintype.card Ω := by
  classical
  rw [supportCardRV_def]
  exact Finset.card_image_le.trans (Finset.card_le_univ _ |>.trans (by simp))

private lemma lbl_supportCardRV_eq_card_of_law {Ω : Type*} [Fintype Ω] {m : ℕ} [NeZero m]
    {p : PMF Ω} {X : Ω → Fin m} (h : p.map X = PMF.uniformFintype (Fin m)) :
    supportCardRV p X = m := by
  classical
  rw [supportCardRV_def]
  have heq : (@Finset.image Ω (Fin m) (Classical.decEq (Fin m)) X
      (@Finset.filter Ω (fun ω ↦ p ω ≠ 0) (fun ω ↦ Classical.propDecidable (p ω ≠ 0))
        Finset.univ)) = Finset.univ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hx : p.map X x ≠ 0 := by rw [h, PMF.uniformFintype_apply]; simp
    obtain ⟨ω, hω, hxeq⟩ := (PMF.mem_support_map_iff X p x).1 (((p.map X).mem_support_iff x).2 hx)
    exact ⟨ω, (p.mem_support_iff ω).1 hω, hxeq⟩
  rw [heq, Finset.card_univ, Fintype.card_fin]

private lemma condMutualInfoBits_eq_zero_of_fiber_const {Ω α β γ : Type*} [Fintype α]
    [Fintype β] [Fintype γ] {p : PMF Ω} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (h : ∀ z ∈ (p.map Z).support,
      (∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support, Z ω₁ = z → Z ω₂ = z → X ω₁ = X ω₂) ∨
      (∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support, Z ω₁ = z → Z ω₂ = z → Y ω₁ = Y ω₂)) :
    condMutualInfoBits p X Y Z = 0 := by
  rw [condMutualInfoBits_eq_zero_iff]
  intro x y z
  by_cases hz : z ∈ (p.map Z).support
  swap
  · have h1 : p.map (fun ω ↦ (X ω, Y ω, Z ω)) (x, y, z) = 0 := by
      by_contra hne
      obtain ⟨ω, hω, hωeq⟩ := (PMF.mem_support_map_iff _ p _).1
        (((p.map _).mem_support_iff _).2 hne)
      exact hz ((Prod.mk.inj (Prod.mk.inj hωeq).2).2 ▸
        (PMF.mem_support_map_iff Z p _).2 ⟨ω, hω, rfl⟩)
    have h2 : p.map Z z = 0 := by
      by_contra hne; exact hz ((p.map Z).mem_support_iff z |>.2 hne)
    have h3 : p.map (fun ω ↦ (X ω, Z ω)) (x, z) = 0 := by
      by_contra hne
      obtain ⟨ω, hω, hωeq⟩ := (PMF.mem_support_map_iff _ p _).1
        (((p.map _).mem_support_iff _).2 hne)
      exact hz ((Prod.mk.inj hωeq).2 ▸ (PMF.mem_support_map_iff Z p _).2 ⟨ω, hω, rfl⟩)
    rw [h1, h2, h3, zero_mul, zero_mul]
  · rcases h z hz with hX | hY
    · by_cases hx : ∃ ω ∈ p.support, X ω = x ∧ Z ω = z
      · obtain ⟨ω₀, hω₀, rfl, rfl⟩ := hx
        have heq1 : p.map (fun ω ↦ (X ω, Y ω, Z ω)) (X ω₀, y, Z ω₀) =
            p.map (fun ω ↦ (Y ω, Z ω)) (y, Z ω₀) := by
          rw [PMF.map_apply, PMF.map_apply]
          refine tsum_congr fun ω ↦ ?_
          by_cases hω0 : p ω = 0
          · simp [hω0]
          · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
            by_cases hyz : (y, Z ω₀) = (Y ω, Z ω)
            · have hzω : Z ω = Z ω₀ := (Prod.mk.inj hyz).2.symm
              have hxω : X ω = X ω₀ := hX ω hω ω₀ hω₀ hzω rfl
              simp [hyz, hxω, hzω]
            · have hne : (X ω₀, y, Z ω₀) ≠ (X ω, Y ω, Z ω) := fun heq ↦ hyz
                (Prod.ext (Prod.mk.inj (Prod.mk.inj heq).2).1 (Prod.mk.inj (Prod.mk.inj heq).2).2)
              simp [hyz, hne]
        have heq2 : p.map (fun ω ↦ (X ω, Z ω)) (X ω₀, Z ω₀) = p.map Z (Z ω₀) := by
          rw [PMF.map_apply, PMF.map_apply]
          refine tsum_congr fun ω ↦ ?_
          by_cases hω0 : p ω = 0
          · simp [hω0]
          · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
            by_cases hzω : Z ω₀ = Z ω
            · have hxω : X ω = X ω₀ := hX ω hω ω₀ hω₀ hzω.symm rfl
              simp [hzω, hxω]
            · have hne : (X ω₀, Z ω₀) ≠ (X ω, Z ω) := fun heq ↦ hzω (Prod.mk.inj heq).2
              simp [hzω, hne]
        rw [heq1, heq2, mul_comm]
      · have h1 : p.map (fun ω ↦ (X ω, Y ω, Z ω)) (x, y, z) = 0 := by
          by_contra hne
          obtain ⟨ω, hω, hωeq⟩ := (PMF.mem_support_map_iff _ p _).1
            (((p.map _).mem_support_iff _).2 hne)
          exact hx ⟨ω, hω, (Prod.mk.inj hωeq).1, (Prod.mk.inj (Prod.mk.inj hωeq).2).2⟩
        have h2 : p.map (fun ω ↦ (X ω, Z ω)) (x, z) = 0 := by
          by_contra hne
          obtain ⟨ω, hω, hωeq⟩ := (PMF.mem_support_map_iff _ p _).1
            (((p.map _).mem_support_iff _).2 hne)
          exact hx ⟨ω, hω, (Prod.mk.inj hωeq).1, (Prod.mk.inj hωeq).2⟩
        rw [h1, h2, zero_mul, zero_mul]
    · by_cases hy : ∃ ω ∈ p.support, Y ω = y ∧ Z ω = z
      · obtain ⟨ω₀, hω₀, rfl, rfl⟩ := hy
        have heq1 : p.map (fun ω ↦ (X ω, Y ω, Z ω)) (x, Y ω₀, Z ω₀) =
            p.map (fun ω ↦ (X ω, Z ω)) (x, Z ω₀) := by
          rw [PMF.map_apply, PMF.map_apply]
          refine tsum_congr fun ω ↦ ?_
          by_cases hω0 : p ω = 0
          · simp [hω0]
          · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
            by_cases hxz : (x, Z ω₀) = (X ω, Z ω)
            · have hzω : Z ω = Z ω₀ := (Prod.mk.inj hxz).2.symm
              have hxω : X ω = x := (Prod.mk.inj hxz).1.symm
              have hyω : Y ω = Y ω₀ := hY ω hω ω₀ hω₀ hzω rfl
              simp [hxω, hyω, hzω]
            · have hne : (x, Y ω₀, Z ω₀) ≠ (X ω, Y ω, Z ω) := fun heq ↦ hxz
                (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).2)
              simp [hxz, hne]
        have heq2 : p.map (fun ω ↦ (Y ω, Z ω)) (Y ω₀, Z ω₀) = p.map Z (Z ω₀) := by
          rw [PMF.map_apply, PMF.map_apply]
          refine tsum_congr fun ω ↦ ?_
          by_cases hω0 : p ω = 0
          · simp [hω0]
          · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
            by_cases hzω : Z ω₀ = Z ω
            · have hyω : Y ω = Y ω₀ := hY ω hω ω₀ hω₀ hzω.symm rfl
              simp [hzω, hyω]
            · have hne : (Y ω₀, Z ω₀) ≠ (Y ω, Z ω) := fun heq ↦ hzω (Prod.mk.inj heq).2
              simp [hzω, hne]
        rw [heq1, heq2]
      · have h1 : p.map (fun ω ↦ (X ω, Y ω, Z ω)) (x, y, z) = 0 := by
          by_contra hne
          obtain ⟨ω, hω, hωeq⟩ := (PMF.mem_support_map_iff _ p _).1
            (((p.map _).mem_support_iff _).2 hne)
          exact hy ⟨ω, hω, (Prod.mk.inj (Prod.mk.inj hωeq).2).1,
            (Prod.mk.inj (Prod.mk.inj hωeq).2).2⟩
        have h2 : p.map (fun ω ↦ (Y ω, Z ω)) (y, z) = 0 := by
          by_contra hne
          obtain ⟨ω, hω, hωeq⟩ := (PMF.mem_support_map_iff _ p _).1
            (((p.map _).mem_support_iff _).2 hne)
          exact hy ⟨ω, hω, (Prod.mk.inj hωeq).1, (Prod.mk.inj hωeq).2⟩
        rw [h1, h2, zero_mul, mul_zero]

private lemma fin_two_cases_lift (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma flipDist_from_uniform_coord {Ω : Type*} [Finite Ω] {p : PMF Ω}
    {W : Ω → Fin 2} {F : Ω → Fin 2}
    (hW : p.map W = PMF.uniformFintype (Fin 2))
    (hF : p.map F = PMF.uniformFintype (Fin 2))
    (hMI : mutualInfoBits p W F = 0)
    (bFlip : Bool) :
    let p₀ := prodPMF p (PMF.uniformFintype (Fin 2))
    let G₀ : Ω × Fin 2 → Fin 2 := fun z ↦ if F z.1 = 0 then z.2 else 0
    let V₀ : Ω × Fin 2 → Fin 2 := fun z ↦ (if bFlip then W z.1 else 1 - W z.1) * F z.1
    IsFlipDist p₀ (F ∘ Prod.fst) G₀ V₀ := by
  have := Fintype.ofFinite Ω
  intro p₀ G₀ V₀
  rw [isFlipDist_def]
  refine ⟨id, id, id, fun _ _ _ _ h ↦ h, fun _ _ _ _ h ↦ h, fun _ _ _ _ h ↦ h, ?_⟩
  have hWF : ∀ w f : Fin 2, p.map (fun ω ↦ (W ω, F ω)) (w, f) = (4 : ℝ≥0∞)⁻¹ := fun w f ↦ by
    rw [(mutualInfoBits_eq_zero_iff p W F).1 hMI w f, hW, hF,
      PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat,
      ← ENNReal.mul_inv (by left; simp) (by left; simp)]
    norm_num
  have hWFc : ∀ w f c : Fin 2, p₀.map (fun z ↦ (W z.1, F z.1, z.2)) (w, f, c) =
      (8 : ℝ≥0∞)⁻¹ := fun w f c ↦ by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    have hsplit : (∑ ω : Ω, ∑ c' : Fin 2,
        @ite _ ((w, f, c) = (W ω, F ω, c')) (Classical.propDecidable _) (p₀ (ω, c')) 0) =
        ∑ ω : Ω, @ite _ ((w, f) = (W ω, F ω)) (Classical.propDecidable _)
          (p ω * (2 : ℝ≥0∞)⁻¹) 0 := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [Finset.sum_eq_single c]
      · by_cases hwf : (w, f) = (W ω, F ω)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hwf
          simp [p₀, prodPMF_apply, PMF.uniformFintype_apply]
        · have hne : (w, f, c) ≠ (W ω, F ω, c) := fun heq ↦
            hwf (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).1)
          simp [hwf, hne]
      · intro c' _ hne
        have : (w, f, c) ≠ (W ω, F ω, c') := fun heq ↦
          hne (Prod.mk.inj (Prod.mk.inj heq).2).2.symm
        simp [this]
      · intro hmem; exact absurd (Finset.mem_univ c) hmem
    have hpWF : (∑ ω : Ω, @ite _ ((w, f) = (W ω, F ω)) (Classical.propDecidable _) (p ω) 0) =
        p.map (fun ω ↦ (W ω, F ω)) (w, f) := by
      rw [PMF.map_apply, tsum_fintype]
    have hite : (∑ ω : Ω, @ite _ ((w, f) = (W ω, F ω)) (Classical.propDecidable _)
          (p ω * (2 : ℝ≥0∞)⁻¹) 0) =
        (∑ ω : Ω, @ite _ ((w, f) = (W ω, F ω)) (Classical.propDecidable _) (p ω) 0) *
          (2 : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ ↦ by by_cases h : (w, f) = (W ω, F ω) <;> simp [h]
    rw [hsplit, hite, hpWF, hWF w f, ← ENNReal.mul_inv (by left; simp) (by left; simp)]
    norm_num
  let fMap : Fin 2 × Fin 2 × Fin 2 → Fin 2 × Fin 2 × Fin 2 :=
    fun t ↦ (t.2.1, (if t.2.1 = 0 then t.2.2 else 0), (if bFlip then t.1 else 1 - t.1) * t.2.1)
  have hpush : p₀.map (fun z ↦ (id ((F ∘ Prod.fst) z), id (G₀ z), id (V₀ z))) =
      (p₀.map (fun z ↦ (W z.1, F z.1, z.2))).map fMap := by
    rw [PMF.map_comp]; rfl
  have hlaw : p₀.map (fun z ↦ (W z.1, F z.1, z.2)) =
      PMF.uniformFintype (Fin 2 × Fin 2 × Fin 2) := by
    ext ⟨w, f, c⟩
    rw [hWFc w f c, PMF.uniformFintype_apply]
    have hc : Fintype.card (Fin 2 × Fin 2 × Fin 2) = 8 := by decide
    rw [hc]; norm_num
  rw [hpush, hlaw]
  ext ⟨a, b, d⟩
  rw [PMF.map_apply, tsum_fintype, flipUnifPMF_eval]
  have h48 : (8 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
    rw [← two_mul, show (8 : ℝ≥0∞) = 2 * 4 by norm_num,
      ENNReal.mul_inv (by left; simp) (by left; simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have hcard8 : Fintype.card (Fin 2 × Fin 2 × Fin 2) = 8 := by decide
  simp only [PMF.uniformFintype_apply, hcard8, Nat.cast_ofNat, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  cases bFlip <;> fin_cases a <;> fin_cases b <;> fin_cases d <;>
    simp [fMap, h48]

end LabelsLiftHelpers

section SwAndColLifts

/-- Constructive witness lift for `predSw` (`Section 4.3`, lines 695–696): any fair coin `F` and
tuple `W : Ω → Fin k → Fin 2` with `W · i ~ Unif(2)` and `I(W; F) = 0` lift on a uniform
product extension to satisfy `predSw` with `V ω i = (1 - W ω i) * F ω` and
`Vb ω i = W ω i * F ω`. -/
theorem predSw_lift {Ω β : Type*} [Fintype Ω] [Fintype β] {k : ℕ} {p : PMF Ω}
    {B : Ω → β} (hB : IsUniformOnSupport p B) (hBc : supportCardRV p B = 2)
    (W : Ω → Fin k → Fin 2)
    (hW : ∀ i : Fin k, p.map (fun ω ↦ W ω i) = PMF.uniformFintype (Fin 2))
    (F : Ω → Fin 2) (hF : p.map F = PMF.uniformFintype (Fin 2))
    (hMI : mutualInfoBits p W F = 0) :
    ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predSw (prodPMF p (PMF.uniformFintype Aux)) (B ∘ Prod.fst) (W ∘ Prod.fst)
        ((fun ω i ↦ (1 - W ω i) * F ω) ∘ Prod.fst)
        ((fun ω i ↦ W ω i * F ω) ∘ Prod.fst) (F ∘ Prod.fst) := by
  classical
  let _ : Nonempty (Fin 2) := ⟨0⟩
  let p₀ : PMF (Ω × Fin 2) := prodPMF p (PMF.uniformFintype (Fin 2))
  let G₀ : Ω × Fin 2 → Fin 2 := fun z ↦ if F z.1 = 0 then z.2 else 0
  let V₀ : Ω → Fin k → Fin 2 := fun ω i ↦ (1 - W ω i) * F ω
  let Vb₀ : Ω → Fin k → Fin 2 := fun ω i ↦ W ω i * F ω
  have hB₀ : IsUniformOnSupport p₀ (B ∘ Prod.fst) :=
    (isUniformOnSupport_comp_map (prodPMF_map_fst p _) B).2 hB
  have hB₀c : supportCardRV p₀ (B ∘ Prod.fst) = 2 := by
    rw [supportCardRV_comp_map (prodPMF_map_fst p _) B, hBc]
  have hmi_WiF : ∀ i : Fin k, mutualInfoBits p (fun ω ↦ W ω i) F = 0 := fun i ↦ by
    have h1 : condEntropyBits p (fun ω ↦ (W ω i, W ω)) W = 0 :=
      (condEntropyBits_eq_zero_iff_exists_fun p _ W).2 ⟨fun w ↦ (w i, w), fun _ _ ↦ rfl⟩
    have h2 : condEntropyBits p W (fun ω ↦ (W ω i, W ω)) = 0 :=
      (condEntropyBits_eq_zero_iff_exists_fun p W _).2 ⟨Prod.snd, fun _ _ ↦ rfl⟩
    have hle := condMutualInfoBits_mono_right p F (fun ω ↦ W ω i) W (fun _ ↦ ())
    have h0 := condMutualInfoBits_nonneg p F (fun ω ↦ W ω i) (fun _ ↦ ())
    have heq : condMutualInfoBits p F (fun ω ↦ (W ω i, W ω)) (fun _ ↦ ()) =
        mutualInfoBits p W F := by
      rw [condMutualInfoBits_comm p F, condMutualInfoBits_congr_func_left h1 h2,
        ← mutualInfoBits_def]
    rw [heq, hMI] at hle
    rw [mutualInfoBits_def, condMutualInfoBits_comm]
    linarith
  have hW_u : ∀ i : Fin k, IsUniformOnSupport p₀ (fun z ↦ W z.1 i) := fun i ↦ by
    have hm : p₀.map (fun z ↦ W z.1 i) = PMF.uniformFintype (Fin 2) := by
      rw [show (fun z : Ω × Fin 2 ↦ W z.1 i) = (fun ω ↦ W ω i) ∘ Prod.fst from rfl,
        ← PMF.map_comp, prodPMF_map_fst, hW i]
    rw [isUniformOnSupport_def]
    refine ⟨(2 : ℝ≥0∞)⁻¹, fun x _ ↦ ?_⟩
    rw [hm, PMF.uniformFintype_apply, Fintype.card_fin]; rfl
  have hW_c : ∀ i : Fin k, supportCardRV p₀ (fun z ↦ W z.1 i) = 2 := fun i ↦
    lbl_supportCardRV_eq_card_of_law <| by
      rw [show (fun z : Ω × Fin 2 ↦ W z.1 i) = (fun ω ↦ W ω i) ∘ Prod.fst from rfl,
        ← PMF.map_comp, prodPMF_map_fst, hW i]
  have gK := fun i : Fin k ↦ predUnifK_lift hB₀ hB₀c 2 unifRat2 unifRat3 (hW_u i) (hW_c i)
  have gFl := fun i : Fin k ↦ predFlip_lift hB₀ hB₀c
    (flipDist_from_uniform_coord (hW i) hF (hmi_WiF i) false)
  have gFlb := fun i : Fin k ↦ predFlip_lift hB₀ hB₀c
    (flipDist_from_uniform_coord (hW i) hF (hmi_WiF i) true)
  let AK := fun i ↦ Classical.choose (gK i)
  let _ : ∀ i, Fintype (AK i) := fun i ↦ Classical.choose (Classical.choose_spec (gK i))
  let _ : ∀ i, Nonempty (AK i) := fun i ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (gK i)))
  have sK : ∀ i, predUnifK (prodPMF p₀ (PMF.uniformFintype (AK i))) _ 2 unifRat2 unifRat3 _ :=
    fun i ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (gK i)))
  let AFl := fun i ↦ Classical.choose (gFl i)
  let _ : ∀ i, Fintype (AFl i) := fun i ↦ Classical.choose (Classical.choose_spec (gFl i))
  let _ : ∀ i, Nonempty (AFl i) := fun i ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (gFl i)))
  have sFl : ∀ i, predFlip (prodPMF p₀ (PMF.uniformFintype (AFl i))) _ _ _ _ :=
    fun i ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (gFl i)))
  let AFlb := fun i ↦ Classical.choose (gFlb i)
  let _ : ∀ i, Fintype (AFlb i) := fun i ↦ Classical.choose (Classical.choose_spec (gFlb i))
  let _ : ∀ i, Nonempty (AFlb i) := fun i ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (gFlb i)))
  have sFlb : ∀ i, predFlip (prodPMF p₀ (PMF.uniformFintype (AFlb i))) _ _ _ _ :=
    fun i ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (gFlb i)))
  let AuxW := ∀ i : Fin k, AK i
  let AuxV := ∀ i : Fin k, AFl i
  let AuxVb := ∀ i : Fin k, AFlb i
  let Aux₁ := AuxW × AuxV × AuxVb
  let Aux := Fin 2 × Aux₁
  let p' := prodPMF p (PMF.uniformFintype Aux)
  let π₀ : Ω × Aux → Ω × Fin 2 := fun z ↦ (z.1, z.2.1)
  have hπ₀ : p'.map π₀ = p₀ :=
    prodPMF_map_snd_proj_lbl p uniformFintype_prod_fst_lbl
  have hc_π₀ : Fintype.card (Ω × Fin 2) ≤ Fintype.card (Ω × Aux) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod (α := Fin 2)]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  let πK : ∀ i : Fin k, Ω × Aux → (Ω × Fin 2) × AK i := fun i z ↦ ((z.1, z.2.1), z.2.2.1 i)
  have hπK_q : ∀ i : Fin k, (PMF.uniformFintype Aux).map (fun a : Aux ↦ (a.1, a.2.1 i)) =
      PMF.uniformFintype (Fin 2 × AK i) := fun i ↦ by
    have hmap : (PMF.uniformFintype Aux₁).map (fun a : Aux₁ ↦ a.1 i) =
        PMF.uniformFintype (AK i) := by
      rw [show (fun a : Aux₁ ↦ a.1 i) = (fun f : AuxW ↦ f i) ∘ Prod.fst from rfl,
        ← PMF.map_comp, uniformFintype_prod_fst_lbl, uniformFintype_pi_map_eval]
    have hprod := prodPMF_map_prod (PMF.uniformFintype (Fin 2)) (PMF.uniformFintype Aux₁)
      id (fun a : Aux₁ ↦ a.1 i)
    rw [prodPMF_uniformFintype, PMF.map_id, hmap, prodPMF_uniformFintype] at hprod
    exact hprod
  have hπK : ∀ i : Fin k, p'.map (πK i) = prodPMF p₀ (PMF.uniformFintype (AK i)) := fun i ↦ by
    have h1 : p'.map (fun z : Ω × Aux ↦ (z.1, (z.2.1, z.2.2.1 i))) =
        prodPMF p (PMF.uniformFintype (Fin 2 × AK i)) :=
      prodPMF_map_snd_proj_lbl p (hπK_q i)
    rw [show πK i = (fun z : Ω × Fin 2 × AK i ↦ ((z.1, z.2.1), z.2.2)) ∘
        (fun z : Ω × Aux ↦ (z.1, (z.2.1, z.2.2.1 i))) from rfl, ← PMF.map_comp, h1]
    ext ⟨⟨ω, c⟩, a⟩
    rw [PMF.map_apply, tsum_eq_single (ω, (c, a))]
    · rw [ite_eq_left rfl, prodPMF_apply, prodPMF_apply, prodPMF_apply,
        PMF.uniformFintype_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
        Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (by left; simp) (by left; simp),
        mul_assoc]
    · intro ⟨ω', c', a'⟩ hne
      have : ((ω, c), a) ≠ ((ω', c'), a') := fun h ↦ hne <| by
        obtain ⟨h1', rfl⟩ := Prod.mk.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1'
        rfl
      simp [this]
  have hcK : ∀ i : Fin k, Fintype.card ((Ω × Fin 2) × AK i) ≤ Fintype.card (Ω × Aux) :=
    fun i ↦ by
      have hcard := card_le_of_uniform_map_lbl (hπK_q i)
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, mul_assoc]
      exact Nat.mul_le_mul_left _ (by rwa [← Fintype.card_prod (Fin 2) (AK i)])
  let πFl : ∀ i : Fin k, Ω × Aux → (Ω × Fin 2) × AFl i := fun i z ↦ ((z.1, z.2.1), z.2.2.2.1 i)
  have hπFl_q : ∀ i : Fin k, (PMF.uniformFintype Aux).map (fun a : Aux ↦ (a.1, a.2.2.1 i)) =
      PMF.uniformFintype (Fin 2 × AFl i) := fun i ↦ by
    have hmap : (PMF.uniformFintype Aux₁).map (fun a : Aux₁ ↦ a.2.1 i) =
        PMF.uniformFintype (AFl i) := by
      rw [show (fun a : Aux₁ ↦ a.2.1 i) = (fun f : AuxV ↦ f i) ∘ Prod.fst ∘ Prod.snd from rfl,
        ← PMF.map_comp, ← PMF.map_comp, uniformFintype_prod_snd_lbl,
        uniformFintype_prod_fst_lbl, uniformFintype_pi_map_eval]
    have hprod := prodPMF_map_prod (PMF.uniformFintype (Fin 2)) (PMF.uniformFintype Aux₁)
      id (fun a : Aux₁ ↦ a.2.1 i)
    rw [prodPMF_uniformFintype, PMF.map_id, hmap, prodPMF_uniformFintype] at hprod
    exact hprod
  have hπFl : ∀ i : Fin k, p'.map (πFl i) = prodPMF p₀ (PMF.uniformFintype (AFl i)) := fun i ↦ by
    have h1 : p'.map (fun z : Ω × Aux ↦ (z.1, (z.2.1, z.2.2.2.1 i))) =
        prodPMF p (PMF.uniformFintype (Fin 2 × AFl i)) :=
      prodPMF_map_snd_proj_lbl p (hπFl_q i)
    rw [show πFl i = (fun z : Ω × Fin 2 × AFl i ↦ ((z.1, z.2.1), z.2.2)) ∘
        (fun z : Ω × Aux ↦ (z.1, (z.2.1, z.2.2.2.1 i))) from rfl, ← PMF.map_comp, h1]
    ext ⟨⟨ω, c⟩, a⟩
    rw [PMF.map_apply, tsum_eq_single (ω, (c, a))]
    · rw [ite_eq_left rfl, prodPMF_apply, prodPMF_apply, prodPMF_apply,
        PMF.uniformFintype_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
        Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (by left; simp) (by left; simp),
        mul_assoc]
    · intro ⟨ω', c', a'⟩ hne
      have : ((ω, c), a) ≠ ((ω', c'), a') := fun h ↦ hne <| by
        obtain ⟨h1', rfl⟩ := Prod.mk.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1'
        rfl
      simp [this]
  have hcFl : ∀ i : Fin k, Fintype.card ((Ω × Fin 2) × AFl i) ≤ Fintype.card (Ω × Aux) :=
    fun i ↦ by
      have hcard := card_le_of_uniform_map_lbl (hπFl_q i)
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, mul_assoc]
      exact Nat.mul_le_mul_left _ (by rwa [← Fintype.card_prod (Fin 2) (AFl i)])
  let πFlb : ∀ i : Fin k, Ω × Aux → (Ω × Fin 2) × AFlb i := fun i z ↦ ((z.1, z.2.1), z.2.2.2.2 i)
  have hπFlb_q : ∀ i : Fin k, (PMF.uniformFintype Aux).map (fun a : Aux ↦ (a.1, a.2.2.2 i)) =
      PMF.uniformFintype (Fin 2 × AFlb i) := fun i ↦ by
    have hmap : (PMF.uniformFintype Aux₁).map (fun a : Aux₁ ↦ a.2.2 i) =
        PMF.uniformFintype (AFlb i) := by
      rw [show (fun a : Aux₁ ↦ a.2.2 i) = (fun f : AuxVb ↦ f i) ∘ Prod.snd ∘ Prod.snd from rfl,
        ← PMF.map_comp, ← PMF.map_comp, uniformFintype_prod_snd_lbl,
        uniformFintype_prod_snd_lbl, uniformFintype_pi_map_eval]
    have hprod := prodPMF_map_prod (PMF.uniformFintype (Fin 2)) (PMF.uniformFintype Aux₁)
      id (fun a : Aux₁ ↦ a.2.2 i)
    rw [prodPMF_uniformFintype, PMF.map_id, hmap, prodPMF_uniformFintype] at hprod
    exact hprod
  have hπFlb : ∀ i : Fin k, p'.map (πFlb i) = prodPMF p₀ (PMF.uniformFintype (AFlb i)) :=
    fun i ↦ by
      have h1 : p'.map (fun z : Ω × Aux ↦ (z.1, (z.2.1, z.2.2.2.2 i))) =
          prodPMF p (PMF.uniformFintype (Fin 2 × AFlb i)) :=
        prodPMF_map_snd_proj_lbl p (hπFlb_q i)
      rw [show πFlb i = (fun z : Ω × Fin 2 × AFlb i ↦ ((z.1, z.2.1), z.2.2)) ∘
          (fun z : Ω × Aux ↦ (z.1, (z.2.1, z.2.2.2.2 i))) from rfl, ← PMF.map_comp, h1]
      ext ⟨⟨ω, c⟩, a⟩
      rw [PMF.map_apply, tsum_eq_single (ω, (c, a))]
      · rw [ite_eq_left rfl, prodPMF_apply, prodPMF_apply, prodPMF_apply,
          PMF.uniformFintype_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
          Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (by left; simp) (by left; simp),
          mul_assoc]
      · intro ⟨ω', c', a'⟩ hne
        have : ((ω, c), a) ≠ ((ω', c'), a') := fun h ↦ hne <| by
          obtain ⟨h1', rfl⟩ := Prod.mk.inj h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1'
          rfl
        simp [this]
  have hcFlb : ∀ i : Fin k, Fintype.card ((Ω × Fin 2) × AFlb i) ≤ Fintype.card (Ω × Aux) :=
    fun i ↦ by
      have hcard := card_le_of_uniform_map_lbl (hπFlb_q i)
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, mul_assoc]
      exact Nat.mul_le_mul_left _ (by rwa [← Fintype.card_prod (Fin 2) (AFlb i)])
  have h2_le : 2 ≤ Fintype.card (Ω × Aux) := by
    obtain ⟨ω₀, _⟩ := p.support_nonempty
    have hω : 0 < Fintype.card Ω := Fintype.card_pos_iff.2 ⟨ω₀⟩
    have hc2 : 2 ≤ Fintype.card (Ω × Fin 2) := by
      rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.le_mul_of_pos_left 2 hω
    exact hc2.trans hc_π₀
  let eG : Fin 2 → Fin (Fintype.card (Ω × Aux)) := Fin.castLE h2_le
  have heG : Function.Injective eG := Fin.castLE_injective h2_le
  have hMI₀ : mutualInfoBits p₀ (W ∘ Prod.fst) (fun z ↦ (F z.1, G₀ z)) = 0 := by
    rw [mutualInfoBits_eq_zero_iff]
    intro w ⟨f, g⟩
    have hwf : ∀ c : Fin 2,
        p₀.map (fun z ↦ (W z.1, F z.1, z.2)) (w, f, c) =
          p.map W w * p.map F f * (2 : ℝ≥0∞)⁻¹ := fun c ↦ by
      have hswap : p₀.map (fun z ↦ (W z.1, F z.1, z.2)) (w, f, c) =
          p.map (fun ω ↦ (W ω, F ω)) (w, f) * (2 : ℝ≥0∞)⁻¹ := by
        rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
        have hsplit : (∑ ω : Ω, ∑ c' : Fin 2,
            @ite _ ((w, f, c) = (W ω, F ω, c')) (Classical.propDecidable _) (p₀ (ω, c')) 0) =
            ∑ ω : Ω, @ite _ ((w, f) = (W ω, F ω)) (Classical.propDecidable _)
              (p ω * (2 : ℝ≥0∞)⁻¹) 0 := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [Finset.sum_eq_single c]
          · by_cases hwf' : (w, f) = (W ω, F ω)
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hwf'
              simp [p₀, prodPMF_apply, PMF.uniformFintype_apply]
            · have hne : (w, f, c) ≠ (W ω, F ω, c) := fun heq ↦
                hwf' (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).1)
              simp [hwf', hne]
          · intro c' _ hne
            have : (w, f, c) ≠ (W ω, F ω, c') := fun heq ↦
              hne (Prod.mk.inj (Prod.mk.inj heq).2).2.symm
            simp [this]
          · intro hmem; exact absurd (Finset.mem_univ c) hmem
        rw [hsplit, show (∑ ω : Ω, @ite _ ((w, f) = (W ω, F ω)) (Classical.propDecidable _)
            (p ω * (2 : ℝ≥0∞)⁻¹) 0) =
            (∑ ω : Ω, @ite _ ((w, f) = (W ω, F ω)) (Classical.propDecidable _) (p ω) 0) *
              (2 : ℝ≥0∞)⁻¹ by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ω _ ↦ by
            by_cases h : (w, f) = (W ω, F ω) <;> simp [h]]
        rw [PMF.map_apply, tsum_fintype]
      rw [hswap, (mutualInfoBits_eq_zero_iff p W F).1 hMI w f]
    have hW_p0 : p₀.map (W ∘ Prod.fst) w = p.map W w := by
      rw [← PMF.map_comp, prodPMF_map_fst]
    by_cases hf0 : f = 0
    · have hL : p₀.map (fun z ↦ (W z.1, (F z.1, G₀ z))) (w, (f, g)) =
          p₀.map (fun z ↦ (W z.1, F z.1, z.2)) (w, f, g) := by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun z ↦ ?_
        by_cases hz : F z.1 = f
        · have hz0 : F z.1 = 0 := hz.trans hf0
          simp [G₀, hz0]
        · have hne1 : (w, (f, g)) ≠ (W z.1, (F z.1, G₀ z)) := fun h ↦
            hz (Prod.mk.inj (Prod.mk.inj h).2).1.symm
          have hne2 : (w, f, g) ≠ (W z.1, F z.1, z.2) := fun h ↦
            hz (Prod.mk.inj (Prod.mk.inj h).2).1.symm
          simp [hne1, hne2]
      have hR : p₀.map (fun z ↦ (F z.1, G₀ z)) (f, g) =
          p.map F f * (2 : ℝ≥0∞)⁻¹ := by
        rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
        have hs : (∑ ω : Ω, ∑ c' : Fin 2,
            @ite _ ((f, g) = (F ω, G₀ (ω, c'))) (Classical.propDecidable _) (p₀ (ω, c')) 0) =
            ∑ ω : Ω, @ite _ (f = F ω) (Classical.propDecidable _) (p ω * (2 : ℝ≥0∞)⁻¹) 0 := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          by_cases hfω : f = F ω
          · have hfω0 : F ω = 0 := hfω.symm.trans hf0
            rw [Finset.sum_eq_single g]
            · simp [G₀, hfω0, hfω, p₀, prodPMF_apply, PMF.uniformFintype_apply]
            · intro c' _ hc'; simp [G₀, hfω0, hfω, hc'.symm]
            · intro hm; exact absurd (Finset.mem_univ g) hm
          · simp [hfω]
        rw [hs, show (∑ ω : Ω, @ite _ (f = F ω) (Classical.propDecidable _)
            (p ω * (2 : ℝ≥0∞)⁻¹) 0) =
            (∑ ω : Ω, @ite _ (f = F ω) (Classical.propDecidable _) (p ω) 0) *
              (2 : ℝ≥0∞)⁻¹ by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ω _ ↦ by
            by_cases h : f = F ω <;> simp [h]]
        rw [PMF.map_apply, tsum_fintype]
      change p₀.map (fun z ↦ (W z.1, (F z.1, G₀ z))) (w, (f, g)) =
        p₀.map (W ∘ Prod.fst) w * p₀.map (fun z ↦ (F z.1, G₀ z)) (f, g)
      rw [hL, hwf g, hW_p0, hR, mul_assoc]
    · have hf1 : f = 1 := by
        rcases fin_two_cases_lift f with hz | ho
        · exact absurd hz hf0
        · exact ho
      by_cases hg0 : g = 0
      · have hL : p₀.map (fun z ↦ (W z.1, (F z.1, G₀ z))) (w, (f, g)) =
            p.map (fun ω ↦ (W ω, F ω)) (w, f) := by
          rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
          have hs : (∑ ω : Ω, ∑ c' : Fin 2,
              @ite _ ((w, (f, g)) = (W ω, (F ω, G₀ (ω, c')))) (Classical.propDecidable _)
                (p₀ (ω, c')) 0) =
              ∑ ω : Ω, @ite _ ((w, f) = (W ω, F ω)) (Classical.propDecidable _) (p ω) 0 := by
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            by_cases hwf' : (w, f) = (W ω, F ω)
            · have hfω1 : F ω = 1 := (Prod.mk.inj hwf').2.symm.trans hf1
              have hfω0 : F ω ≠ 0 := by rw [hfω1]; decide
              have heqc : ∀ c' : Fin 2, (w, (f, g)) = (W ω, (F ω, G₀ (ω, c'))) := fun c' ↦
                Prod.ext (Prod.mk.inj hwf').1 (Prod.ext (Prod.mk.inj hwf').2 <| by
                  dsimp only [G₀]; rw [ite_eq_right hfω0, hg0])
              rw [Fin.sum_univ_two, ite_eq_left (heqc 0), ite_eq_left (heqc 1), ite_eq_left hwf']
              simp only [p₀, prodPMF_apply, PMF.uniformFintype_apply, Fintype.card_fin,
                Nat.cast_ofNat]
              rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
            · have hne : ∀ c' : Fin 2, (w, (f, g)) ≠ (W ω, (F ω, G₀ (ω, c'))) := fun c' heq ↦
                hwf' (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).1)
              simp [hwf', hne]
          rw [hs, PMF.map_apply, tsum_fintype]
        have hR : p₀.map (fun z ↦ (F z.1, G₀ z)) (f, g) = p.map F f := by
          rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
          have hs : (∑ ω : Ω, ∑ c' : Fin 2,
              @ite _ ((f, g) = (F ω, G₀ (ω, c'))) (Classical.propDecidable _) (p₀ (ω, c')) 0) =
              ∑ ω : Ω, @ite _ (f = F ω) (Classical.propDecidable _) (p ω) 0 := by
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            by_cases hfω : f = F ω
            · have hfω1 : F ω = 1 := hfω.symm.trans hf1
              have hfω0 : F ω ≠ 0 := by rw [hfω1]; decide
              have heqc : ∀ c' : Fin 2, (f, g) = (F ω, G₀ (ω, c')) := fun c' ↦
                Prod.ext hfω (by dsimp only [G₀]; rw [ite_eq_right hfω0, hg0])
              rw [Fin.sum_univ_two, ite_eq_left (heqc 0), ite_eq_left (heqc 1), ite_eq_left hfω]
              simp only [p₀, prodPMF_apply, PMF.uniformFintype_apply, Fintype.card_fin,
                Nat.cast_ofNat]
              rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
            · have hne : ∀ c' : Fin 2, (f, g) ≠ (F ω, G₀ (ω, c')) := fun c' heq ↦
                hfω (Prod.mk.inj heq).1
              simp [hfω, hne]
          rw [hs, PMF.map_apply, tsum_fintype]
        change p₀.map (fun z ↦ (W z.1, (F z.1, G₀ z))) (w, (f, g)) =
          p₀.map (W ∘ Prod.fst) w * p₀.map (fun z ↦ (F z.1, G₀ z)) (f, g)
        rw [hL, hR, hW_p0, (mutualInfoBits_eq_zero_iff p W F).1 hMI w f]
      · have hL : p₀.map (fun z ↦ (W z.1, (F z.1, G₀ z))) (w, (f, g)) = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          have hne : (w, (f, g)) ≠ (W z.1, (F z.1, G₀ z)) := fun heq ↦ by
            have hfz : F z.1 = f := (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
            have hfz0 : F z.1 ≠ 0 := by rw [hfz, hf1]; decide
            have hgz : G₀ z = 0 := by dsimp only [G₀]; rw [ite_eq_right hfz0]
            exact hg0 ((Prod.mk.inj (Prod.mk.inj heq).2).2.trans hgz)
          simp [hne]
        have hR : p₀.map (fun z ↦ (F z.1, G₀ z)) (f, g) = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          have hne : (f, g) ≠ (F z.1, G₀ z) := fun heq ↦ by
            have hfz : F z.1 = f := (Prod.mk.inj heq).1.symm
            have hfz0 : F z.1 ≠ 0 := by rw [hfz, hf1]; decide
            have hgz : G₀ z = 0 := by dsimp only [G₀]; rw [ite_eq_right hfz0]
            exact hg0 ((Prod.mk.inj heq).2.trans hgz)
          simp [hne]
        change p₀.map (fun z ↦ (W z.1, (F z.1, G₀ z))) (w, (f, g)) =
          p₀.map (W ∘ Prod.fst) w * p₀.map (fun z ↦ (F z.1, G₀ z)) (f, g)
        rw [hL, hR, mul_zero]
  refine ⟨Aux, inferInstance, inferInstance, ?_⟩
  rw [predSw_def]
  refine ⟨eG ∘ G₀ ∘ π₀, ?_, ?_, fun i ↦ ?_⟩
  · rw [show eG ∘ G₀ ∘ π₀ = eG ∘ (G₀ ∘ π₀) from rfl,
      supportCardRV_comp_inj_map p' (G₀ ∘ π₀) heG,
      supportCardRV_comp_map hπ₀ G₀, supportCardRV_def]
    exact (Finset.card_le_univ _).trans (by simp)
  · rw [mutualInfoBits_def,
      show (fun ω : Ω × Aux ↦ ((F ∘ Prod.fst) ω, (eG ∘ G₀ ∘ π₀) ω)) =
        (Prod.map id eG) ∘ ((fun z₀ : Ω × Fin 2 ↦ (F z₀.1, G₀ z₀)) ∘ π₀) from rfl,
      condMutualInfoBits_comp_inj_right p' (W ∘ Prod.fst) _ _ (Function.injective_id.prodMap heG),
      show (W ∘ Prod.fst : Ω × Aux → Fin k → Fin 2) =
        (fun z₀ : Ω × Fin 2 ↦ W z₀.1) ∘ π₀ from rfl,
      ← mutualInfoBits_def]
    exact (mutualInfoBits_comp_map_eq_zero hπ₀
      (fun z₀ : Ω × Fin 2 ↦ W z₀.1) (fun z₀ : Ω × Fin 2 ↦ (F z₀.1, G₀ z₀))).2 hMI₀
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h1 := predUnifK_comp_map (hπK i) (hcK i) (sK i)
      exact h1
    · exact (condEntropyBits_eq_zero_iff_exists_fun p' _ _).2
        ⟨fun t ↦ ((1 - t.1) * t.2, t.1 * t.2), fun _ _ ↦ rfl⟩
    · refine condMutualInfoBits_eq_zero_of_fiber_const fun w _ ↦ ?_
      rcases fin_two_cases_lift w with rfl | rfl
      · right; intro z₁ _ z₂ _ hz1 hz2
        dsimp only [Function.comp_apply] at hz1 hz2 ⊢
        rw [hz1, hz2]; simp
      · left; intro z₁ _ z₂ _ hz1 hz2
        dsimp only [Function.comp_apply] at hz1 hz2 ⊢
        rw [hz1, hz2]; simp
    · have h1 := predFlip_comp_map (hπFl i) (hcFl i) (sFl i)
      exact predFlip_comp_inj h1 Function.injective_id Function.injective_id heG
        Function.injective_id
    · have h1 := predFlip_comp_map (hπFlb i) (hcFlb i) (sFlb i)
      exact predFlip_comp_inj h1 Function.injective_id Function.injective_id heG
        Function.injective_id

/-- Constructive witness lift for `predCol'` (`Section 4.3`, lines 741–766): any fair coin `F` and
valid label tuple `W : Ω → Fin (k + 1) → Fin 2` (`W · i ~ Unif(2)`, `I(W; F) = 0`, and
`IsValidLabelBitVec (W ω)` on `p.support`) lift on a finite uniform product extension to satisfy
`predCol'` with `V ω i = (1 - W ω i) * F ω` and `Vb ω i = W ω i * F ω`. -/
theorem predCol'_lift {Ω β : Type*} [Fintype Ω] [Fintype β] {k : ℕ} {p : PMF Ω}
    {B : Ω → β} (hB : IsUniformOnSupport p B) (hBc : supportCardRV p B = 2)
    (W : Ω → Fin (k + 1) → Fin 2)
    (hW : ∀ i : Fin (k + 1), p.map (fun ω ↦ W ω i) = PMF.uniformFintype (Fin 2))
    (hVal : ∀ ω ∈ p.support, IsValidLabelBitVec (W ω))
    (F : Ω → Fin 2) (hF : p.map F = PMF.uniformFintype (Fin 2))
    (hMI : mutualInfoBits p W F = 0) :
    ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predCol' (prodPMF p (PMF.uniformFintype Aux)) (B ∘ Prod.fst) (W ∘ Prod.fst)
        ((fun ω i ↦ (1 - W ω i) * F ω) ∘ Prod.fst)
        ((fun ω i ↦ W ω i * F ω) ∘ Prod.fst) (F ∘ Prod.fst) := by
  classical
  obtain ⟨Aux, hFin, hNE, hSw⟩ := predSw_lift hB hBc W hW F hF hMI
  let p' := prodPMF p (PMF.uniformFintype Aux)
  have hB'c : supportCardRV p' (B ∘ Prod.fst) = 2 := by
    rw [supportCardRV_comp_map (prodPMF_map_fst p _) B, hBc]
  refine ⟨Aux, hFin, hNE, (predCol'_iff_predCol hB'c).2 ?_⟩
  rw [predCol_def]
  refine ⟨hSw, fun w hw ↦ ?_⟩
  have hF' : p'.map (id ∘ (F ∘ Prod.fst)) = PMF.uniformFintype (Fin 2) := by
    rw [Function.id_comp, ← PMF.map_comp, prodPMF_map_fst, hF]
  have hMI' : mutualInfoBits p' (W ∘ Prod.fst) (F ∘ Prod.fst) = 0 :=
    (mutualInfoBits_comp_map_eq_zero (prodPMF_map_fst p _) W F).2 hMI
  have hcor := cor_sat (φF := id) (φW := fun _ ↦ id) (φV := fun _ ↦ id) (φVb := fun _ ↦ id)
    (fun _ _ _ _ h ↦ h) (fun _ _ _ _ _ h ↦ h) (fun _ _ _ _ _ h ↦ h) (fun _ _ _ _ _ h ↦ h)
    hF' hMI' (fun _ _ _ ↦ ⟨rfl, rfl⟩) w
  have hzero : p'.map (fun ω i ↦ id ((W ∘ Prod.fst) ω i)) w = 0 := by
    have hmap : p'.map (fun ω i ↦ id ((W ∘ Prod.fst) ω i)) = p.map W := by
      change p'.map (W ∘ Prod.fst) = p.map W
      rw [← PMF.map_comp, prodPMF_map_fst]
    rw [hmap]
    by_contra hne
    obtain ⟨ω, hω, hωeq⟩ := (PMF.mem_support_map_iff W p w).1
      (((p.map W).mem_support_iff w).2 hne)
    exact hw (hωeq ▸ hVal ω hω)
  rw [hzero, ENNReal.toReal_zero] at hcor
  convert hcor <;> simp [Function.comp_apply]

end SwAndColLifts

end Papers.arxiv_2408_02550
