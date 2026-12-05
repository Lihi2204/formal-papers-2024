module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Needham, Ethan Semrad, "Stability of
   Hypergraph Invariants and Transformations", arXiv:2412.02020v1,
   https://arxiv.org/abs/2412.02020. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.02020/README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityHomology
public import PaperLib.AlgebraicTopology.PersistentHomology.IntervalModule
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts

import Mathlib.Tactic.Linarith

/-!
# Dowker Degree-0 Barcode and Interleaving Helpers

Helper infrastructure for computing degree-$0$ interval barcode decompositions of contravariant
simplicial filtrations and upper-bounding $1$-parameter interleaving distances between direct sums
of interval modules.

## Main declarations

- **Interleaving upper bounds**: `realInterleavingDist_congr_iso`,
  `realInterleavingDist_intervalModule_Ici_le`, `realInterleavingDist_intervalModule_Ico_le`,
  `realInterleavingDist_biprod_le`.
- **Degree-$0$ homology barcode decomposition**: `h0Single`, `h0Single_def`,
  `h0Single_eq_of_edge`, `h0Single_eq_of_reflTransGen`, `h0ThreeIntervalIso`.

## Source correspondence

Supports Section 4.2 (`\label{sec:persistent_homology}`), Example `\label{ex:dowker}`
(`main_body.tex:859–861`) of `main_body.tex`
(`arXiv:2412.02020v1`).
-/

public section

open CategoryTheory PaperLib.CategoryTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2412_02020

universe u v

section InterleavingHelpers

private noncomputable def intervalModule_stalkHom (R : Type v) [Ring R]
    {I J : Set ℝ} [I.OrdConnected] [J.OrdConnected] {p q : ℝ} (hp : p ∈ I) (hq : q ∈ J) :
    (intervalModule R I).obj p ⟶ (intervalModule R J).obj q :=
  (intervalModuleObjLinearEquiv R hp).toModuleIso.hom ≫
    (intervalModuleObjLinearEquiv R hq).toModuleIso.inv

private lemma intervalModule_stalkHom_naturality (R : Type v) [Ring R]
    {I J : Set ℝ} [I.OrdConnected] [J.OrdConnected]
    {p₁ p₂ q₁ q₂ : ℝ} (f : p₁ ⟶ p₂) (g : q₁ ⟶ q₂)
    (hp₁ : p₁ ∈ I) (hp₂ : p₂ ∈ I) (hq₁ : q₁ ∈ J) (hq₂ : q₂ ∈ J) :
    (intervalModule R I).map f ≫ intervalModule_stalkHom R hp₂ hq₂ =
      intervalModule_stalkHom R hp₁ hq₁ ≫ (intervalModule R J).map g := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (intervalModuleObjLinearEquiv R hq₂).injective ?_
  change intervalModuleObjLinearEquiv R hq₂
      ((intervalModuleObjLinearEquiv R hq₂).symm
        (intervalModuleObjLinearEquiv R hp₂ ((intervalModule R I).map f x))) =
    intervalModuleObjLinearEquiv R hq₂
      ((intervalModule R J).map g
        ((intervalModuleObjLinearEquiv R hq₁).symm (intervalModuleObjLinearEquiv R hp₁ x)))
  rw [LinearEquiv.apply_symm_apply, intervalModuleObjLinearEquiv_map_apply R f hp₁ hp₂ x,
    intervalModuleObjLinearEquiv_map_apply R g hq₁ hq₂, LinearEquiv.apply_symm_apply]

private lemma intervalModule_stalkHom_triangle (R : Type v) [Ring R]
    {I J : Set ℝ} [I.OrdConnected] [J.OrdConnected]
    {p q p' : ℝ} (f : p ⟶ p') (hp : p ∈ I) (hq : q ∈ J) (hp' : p' ∈ I) :
    intervalModule_stalkHom R hp hq ≫ intervalModule_stalkHom R hq hp' =
      (intervalModule R I).map f := by
  dsimp only [intervalModule_stalkHom]
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (intervalModuleObjLinearEquiv R hp').injective ?_
  change intervalModuleObjLinearEquiv R hp'
      ((intervalModuleObjLinearEquiv R hp').symm (intervalModuleObjLinearEquiv R hp x)) =
    intervalModuleObjLinearEquiv R hp' ((intervalModule R I).map f x)
  rw [LinearEquiv.apply_symm_apply, intervalModuleObjLinearEquiv_map_apply R f hp hp' x]

/-- Interleaving upper bound between two right-unbounded ray interval modules `[a, ∞)` and
`[b, ∞)`. -/
theorem realInterleavingDist_intervalModule_Ici_le (R : Type v) [Ring R] (a b : ℝ) :
    realInterleavingDist (intervalModule R (Set.Ici a)) (intervalModule R (Set.Ici b)) ≤
      ENNReal.ofReal |a - b| := by
  classical
  let δ : ℝ≥0 := ⟨|a - b|, abs_nonneg _⟩
  have hδ : (δ : ℝ) = |a - b| := rfl
  rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _), realInterleavingDist_def]
  refine interleavingDist_le_of_interleaving (hσ := Preorder.monotone_realShiftRay) (δ := δ) ?_
  have hab : b ≤ a + Preorder.realShiftRay δ := by
    rw [Preorder.realShiftRay_apply, hδ]; linarith [neg_le_abs (a - b)]
  have hba : a ≤ b + Preorder.realShiftRay δ := by
    rw [Preorder.realShiftRay_apply, hδ]; linarith [le_abs_self (a - b)]
  refine
    { φ := fun p ↦ if hp : a ≤ p then
          intervalModule_stalkHom R (I := Set.Ici a) (J := Set.Ici b) hp
            (hab.trans (add_le_add_left hp (Preorder.realShiftRay δ)))
        else 0
      ψ := fun p ↦ if hp : b ≤ p then
          intervalModule_stalkHom R (I := Set.Ici b) (J := Set.Ici a) hp
            (hba.trans (add_le_add_left hp (Preorder.realShiftRay δ)))
        else 0
      naturality_φ := fun {p q} h ↦ ?_
      naturality_ψ := fun {p q} h ↦ ?_
      φ_ψ := fun p ↦ ?_
      ψ_φ := fun p ↦ ?_ }
  · by_cases hp : a ≤ p
    · have hq : a ≤ q := hp.trans h
      simp only [hp, hq, ↓reduceDIte]
      exact intervalModule_stalkHom_naturality R (homOfLE h) (homOfLE _) hp hq _ _
    · exact (isZero_intervalModule_obj_of_notMem R (I := Set.Ici a) hp).eq_of_src _ _
  · by_cases hp : b ≤ p
    · have hq : b ≤ q := hp.trans h
      simp only [hp, hq, ↓reduceDIte]
      exact intervalModule_stalkHom_naturality R (homOfLE h) (homOfLE _) hp hq _ _
    · exact (isZero_intervalModule_obj_of_notMem R (I := Set.Ici b) hp).eq_of_src _ _
  · by_cases hp : a ≤ p
    · have hq : b ≤ p + Preorder.realShiftRay δ :=
        hab.trans (add_le_add_left hp (Preorder.realShiftRay δ))
      have h2 : a ≤ p + Preorder.realShiftRay δ + Preorder.realShiftRay δ :=
        hp.trans (by rw [Preorder.realShiftRay_apply]; linarith [δ.2])
      simp only [hp, hq, ↓reduceDIte]
      exact intervalModule_stalkHom_triangle R (homOfLE _) hp hq h2
    · exact (isZero_intervalModule_obj_of_notMem R (I := Set.Ici a) hp).eq_of_src _ _
  · by_cases hp : b ≤ p
    · have hq : a ≤ p + Preorder.realShiftRay δ :=
        hba.trans (add_le_add_left hp (Preorder.realShiftRay δ))
      have h2 : b ≤ p + Preorder.realShiftRay δ + Preorder.realShiftRay δ :=
        hp.trans (by rw [Preorder.realShiftRay_apply]; linarith [δ.2])
      simp only [hp, hq, ↓reduceDIte]
      exact intervalModule_stalkHom_triangle R (homOfLE _) hp hq h2
    · exact (isZero_intervalModule_obj_of_notMem R (I := Set.Ici b) hp).eq_of_src _ _

/-- Interleaving upper bound between two half-open interval modules `[a₁, b₁)` and `[a₂, b₂)`
whose endpoints differ by at most `δ`. -/
theorem realInterleavingDist_intervalModule_Ico_le (R : Type v) [Ring R]
    {a₁ b₁ a₂ b₂ δ : ℝ} (hδ : 0 ≤ δ)
    (ha₁₂ : a₂ ≤ a₁ + δ) (ha₂₁ : a₁ ≤ a₂ + δ)
    (hb₁₂ : b₁ ≤ b₂ + δ) (hb₂₁ : b₂ ≤ b₁ + δ) :
    realInterleavingDist (intervalModule R (Set.Ico a₁ b₁))
      (intervalModule R (Set.Ico a₂ b₂)) ≤ ENNReal.ofReal δ := by
  classical
  let δ₀ : ℝ≥0 := ⟨δ, hδ⟩
  have hδ₀ : (δ₀ : ℝ) = δ := rfl
  rw [ENNReal.ofReal_eq_coe_nnreal hδ, realInterleavingDist_def]
  refine interleavingDist_le_of_interleaving (hσ := Preorder.monotone_realShiftRay) (δ := δ₀) ?_
  let φ : ∀ p : ℝ, (intervalModule R (Set.Ico a₁ b₁)).obj p ⟶
      (intervalModule R (Set.Ico a₂ b₂)).obj (p + Preorder.realShiftRay δ₀) := fun p ↦
    if hp : p ∈ Set.Ico a₁ b₁ then
      if hq : p + Preorder.realShiftRay δ₀ ∈ Set.Ico a₂ b₂ then
        intervalModule_stalkHom R hp hq
      else 0
    else 0
  let ψ : ∀ p : ℝ, (intervalModule R (Set.Ico a₂ b₂)).obj p ⟶
      (intervalModule R (Set.Ico a₁ b₁)).obj (p + Preorder.realShiftRay δ₀) := fun p ↦
    if hp : p ∈ Set.Ico a₂ b₂ then
      if hq : p + Preorder.realShiftRay δ₀ ∈ Set.Ico a₁ b₁ then
        intervalModule_stalkHom R hp hq
      else 0
    else 0
  refine ⟨φ, ψ, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    by_cases hp : p ∈ Set.Ico a₁ b₁
    · by_cases hq : q ∈ Set.Ico a₁ b₁
      · by_cases hq' : q + Preorder.realShiftRay δ₀ ∈ Set.Ico a₂ b₂
        · have hp' : p + Preorder.realShiftRay δ₀ ∈ Set.Ico a₂ b₂ :=
            ⟨by rw [Preorder.realShiftRay_apply, hδ₀]; linarith [hp.1],
             lt_of_le_of_lt (add_le_add_left hpq (Preorder.realShiftRay δ₀)) hq'.2⟩
          simp only [φ, hp, hq, hp', hq', ↓reduceDIte]
          exact intervalModule_stalkHom_naturality R (homOfLE hpq) (homOfLE _) hp hq hp' hq'
        · exact (isZero_intervalModule_obj_of_notMem R hq').eq_of_tgt _ _
      · have hm : (intervalModule R (Set.Ico a₁ b₁)).map (homOfLE hpq) = 0 :=
          intervalModule_map_eq_zero_of_notMem_right R _ hq
        rw [hm, Limits.zero_comp]
        by_cases hp' : p + Preorder.realShiftRay δ₀ ∈ Set.Ico a₂ b₂
        · have hnot : q + Preorder.realShiftRay δ₀ ∉ Set.Ico a₂ b₂ := fun hq' ↦ by
            have hqb : b₁ ≤ q := not_lt.mp fun hlt ↦ hq ⟨hp.1.trans hpq, hlt⟩
            rw [Preorder.realShiftRay_apply, hδ₀] at hq'
            linarith [hq'.2]
          rw [intervalModule_map_eq_zero_of_notMem_right R _ hnot, Limits.comp_zero]
        · simp only [φ, hp, hp', ↓reduceDIte, Limits.zero_comp]
    · exact (isZero_intervalModule_obj_of_notMem R hp).eq_of_src _ _
  · intro p q hpq
    by_cases hp : p ∈ Set.Ico a₂ b₂
    · by_cases hq : q ∈ Set.Ico a₂ b₂
      · by_cases hq' : q + Preorder.realShiftRay δ₀ ∈ Set.Ico a₁ b₁
        · have hp' : p + Preorder.realShiftRay δ₀ ∈ Set.Ico a₁ b₁ :=
            ⟨by rw [Preorder.realShiftRay_apply, hδ₀]; linarith [hp.1],
             lt_of_le_of_lt (add_le_add_left hpq (Preorder.realShiftRay δ₀)) hq'.2⟩
          simp only [ψ, hp, hq, hp', hq', ↓reduceDIte]
          exact intervalModule_stalkHom_naturality R (homOfLE hpq) (homOfLE _) hp hq hp' hq'
        · exact (isZero_intervalModule_obj_of_notMem R hq').eq_of_tgt _ _
      · have hm : (intervalModule R (Set.Ico a₂ b₂)).map (homOfLE hpq) = 0 :=
          intervalModule_map_eq_zero_of_notMem_right R _ hq
        rw [hm, Limits.zero_comp]
        by_cases hp' : p + Preorder.realShiftRay δ₀ ∈ Set.Ico a₁ b₁
        · have hnot : q + Preorder.realShiftRay δ₀ ∉ Set.Ico a₁ b₁ := fun hq' ↦ by
            have hqb : b₂ ≤ q := not_lt.mp fun hlt ↦ hq ⟨hp.1.trans hpq, hlt⟩
            rw [Preorder.realShiftRay_apply, hδ₀] at hq'
            linarith [hq'.2]
          rw [intervalModule_map_eq_zero_of_notMem_right R _ hnot, Limits.comp_zero]
        · simp only [ψ, hp, hp', ↓reduceDIte, Limits.zero_comp]
    · exact (isZero_intervalModule_obj_of_notMem R hp).eq_of_src _ _
  · intro p
    by_cases hp : p ∈ Set.Ico a₁ b₁
    · by_cases h2 : p + Preorder.realShiftRay δ₀ + Preorder.realShiftRay δ₀ ∈ Set.Ico a₁ b₁
      · have hp' : p + Preorder.realShiftRay δ₀ ∈ Set.Ico a₂ b₂ := by
          rw [Preorder.realShiftRay_apply, hδ₀] at h2 ⊢
          exact ⟨by linarith [hp.1], by linarith [h2.2]⟩
        simp only [φ, ψ, hp, hp', h2, ↓reduceDIte]
        exact intervalModule_stalkHom_triangle R (homOfLE _) hp hp' h2
      · rw [intervalModule_map_eq_zero_of_notMem_right R _ h2]
        exact (isZero_intervalModule_obj_of_notMem R h2).eq_of_tgt _ _
    · exact (isZero_intervalModule_obj_of_notMem R hp).eq_of_src _ _
  · intro p
    by_cases hp : p ∈ Set.Ico a₂ b₂
    · by_cases h2 : p + Preorder.realShiftRay δ₀ + Preorder.realShiftRay δ₀ ∈ Set.Ico a₂ b₂
      · have hp' : p + Preorder.realShiftRay δ₀ ∈ Set.Ico a₁ b₁ := by
          rw [Preorder.realShiftRay_apply, hδ₀] at h2 ⊢
          exact ⟨by linarith [hp.1], by linarith [h2.2]⟩
        simp only [φ, ψ, hp, hp', h2, ↓reduceDIte]
        exact intervalModule_stalkHom_triangle R (homOfLE _) hp hp' h2
      · rw [intervalModule_map_eq_zero_of_notMem_right R _ h2]
        exact (isZero_intervalModule_obj_of_notMem R h2).eq_of_tgt _ _
    · exact (isZero_intervalModule_obj_of_notMem R hp).eq_of_src _ _

private lemma interleavingBiprod_naturality {P : Type*} [AddCommMonoid P] [Preorder P]
    [IsOrderedAddMonoid P] {C : Type*} [Category* C] [Preadditive C] [Limits.HasBinaryBiproducts C]
    {A₁ A₂ B₁ B₂ : P ⥤ C} {v : P} {p q : P} (h : p ≤ q)
    (φ₁ : ∀ r, A₁.obj r ⟶ B₁.obj (r + v)) (φ₂ : ∀ r, A₂.obj r ⟶ B₂.obj (r + v))
    (hnat₁ : A₁.map (homOfLE h) ≫ φ₁ q = φ₁ p ≫ B₁.map (homOfLE (add_le_add_left h v)))
    (hnat₂ : A₂.map (homOfLE h) ≫ φ₂ q = φ₂ p ≫ B₂.map (homOfLE (add_le_add_left h v))) :
    (A₁ ⊞ A₂).map (homOfLE h) ≫
        ((Limits.biprod.fst : A₁ ⊞ A₂ ⟶ A₁).app q ≫ φ₁ q ≫
            (Limits.biprod.inl : B₁ ⟶ B₁ ⊞ B₂).app (q + v) +
          (Limits.biprod.snd : A₁ ⊞ A₂ ⟶ A₂).app q ≫ φ₂ q ≫
            (Limits.biprod.inr : B₂ ⟶ B₁ ⊞ B₂).app (q + v)) =
      ((Limits.biprod.fst : A₁ ⊞ A₂ ⟶ A₁).app p ≫ φ₁ p ≫
            (Limits.biprod.inl : B₁ ⟶ B₁ ⊞ B₂).app (p + v) +
          (Limits.biprod.snd : A₁ ⊞ A₂ ⟶ A₂).app p ≫ φ₂ p ≫
            (Limits.biprod.inr : B₂ ⟶ B₁ ⊞ B₂).app (p + v)) ≫
        (B₁ ⊞ B₂).map (homOfLE (add_le_add_left h v)) := by
  have hfst : (A₁ ⊞ A₂).map (homOfLE h) ≫ (Limits.biprod.fst : A₁ ⊞ A₂ ⟶ A₁).app q =
      (Limits.biprod.fst : A₁ ⊞ A₂ ⟶ A₁).app p ≫ A₁.map (homOfLE h) :=
    (Limits.biprod.fst : A₁ ⊞ A₂ ⟶ A₁).naturality (homOfLE h)
  have hsnd : (A₁ ⊞ A₂).map (homOfLE h) ≫ (Limits.biprod.snd : A₁ ⊞ A₂ ⟶ A₂).app q =
      (Limits.biprod.snd : A₁ ⊞ A₂ ⟶ A₂).app p ≫ A₂.map (homOfLE h) :=
    (Limits.biprod.snd : A₁ ⊞ A₂ ⟶ A₂).naturality (homOfLE h)
  have hinl : B₁.map (homOfLE (add_le_add_left h v)) ≫
        (Limits.biprod.inl : B₁ ⟶ B₁ ⊞ B₂).app (q + v) =
      (Limits.biprod.inl : B₁ ⟶ B₁ ⊞ B₂).app (p + v) ≫
        (B₁ ⊞ B₂).map (homOfLE (add_le_add_left h v)) :=
    (Limits.biprod.inl : B₁ ⟶ B₁ ⊞ B₂).naturality (homOfLE (add_le_add_left h v))
  have hinr : B₂.map (homOfLE (add_le_add_left h v)) ≫
        (Limits.biprod.inr : B₂ ⟶ B₁ ⊞ B₂).app (q + v) =
      (Limits.biprod.inr : B₂ ⟶ B₁ ⊞ B₂).app (p + v) ≫
        (B₁ ⊞ B₂).map (homOfLE (add_le_add_left h v)) :=
    (Limits.biprod.inr : B₂ ⟶ B₁ ⊞ B₂).naturality (homOfLE (add_le_add_left h v))
  rw [Preadditive.comp_add, Preadditive.add_comp]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← Category.assoc, hfst, Category.assoc, ← Category.assoc (A₁.map _), hnat₁, Category.assoc,
      Category.assoc, hinl]
    simp only [Category.assoc]
  · rw [← Category.assoc, hsnd, Category.assoc, ← Category.assoc (A₂.map _), hnat₂, Category.assoc,
      Category.assoc, hinr]
    simp only [Category.assoc]

private lemma interleavingBiprod_round {P : Type*} [AddCommMonoid P] [Preorder P]
    [IsOrderedAddMonoid P] {C : Type*} [Category* C] [Preadditive C] [Limits.HasBinaryBiproducts C]
    {A₁ A₂ B₁ B₂ : P ⥤ C} {v : P} (hv : 0 ≤ v) (p : P)
    (φ₁ : ∀ r, A₁.obj r ⟶ B₁.obj (r + v)) (φ₂ : ∀ r, A₂.obj r ⟶ B₂.obj (r + v))
    (ψ₁ : ∀ r, B₁.obj r ⟶ A₁.obj (r + v)) (ψ₂ : ∀ r, B₂.obj r ⟶ A₂.obj (r + v))
    (h₁ : φ₁ p ≫ ψ₁ (p + v) =
      A₁.map (homOfLE ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv))))
    (h₂ : φ₂ p ≫ ψ₂ (p + v) =
      A₂.map (homOfLE ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv)))) :
    ((Limits.biprod.fst : A₁ ⊞ A₂ ⟶ A₁).app p ≫ φ₁ p ≫
          (Limits.biprod.inl : B₁ ⟶ B₁ ⊞ B₂).app (p + v) +
        (Limits.biprod.snd : A₁ ⊞ A₂ ⟶ A₂).app p ≫ φ₂ p ≫
          (Limits.biprod.inr : B₂ ⟶ B₁ ⊞ B₂).app (p + v)) ≫
      ((Limits.biprod.fst : B₁ ⊞ B₂ ⟶ B₁).app (p + v) ≫ ψ₁ (p + v) ≫
          (Limits.biprod.inl : A₁ ⟶ A₁ ⊞ A₂).app (p + v + v) +
        (Limits.biprod.snd : B₁ ⊞ B₂ ⟶ B₂).app (p + v) ≫ ψ₂ (p + v) ≫
          (Limits.biprod.inr : A₂ ⟶ A₁ ⊞ A₂).app (p + v + v)) =
      (A₁ ⊞ A₂).map (homOfLE ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv))) := by
  have hle : p ≤ p + v + v := (le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv)
  have hinl_fst : (Limits.biprod.inl : B₁ ⟶ B₁ ⊞ B₂).app (p + v) ≫
      (Limits.biprod.fst : B₁ ⊞ B₂ ⟶ B₁).app (p + v) = 𝟙 _ :=
    congrArg (fun η : B₁ ⟶ B₁ ↦ η.app (p + v)) Limits.biprod.inl_fst
  have hinl_snd : (Limits.biprod.inl : B₁ ⟶ B₁ ⊞ B₂).app (p + v) ≫
      (Limits.biprod.snd : B₁ ⊞ B₂ ⟶ B₂).app (p + v) = 0 :=
    congrArg (fun η : B₁ ⟶ B₂ ↦ η.app (p + v)) Limits.biprod.inl_snd
  have hinr_fst : (Limits.biprod.inr : B₂ ⟶ B₁ ⊞ B₂).app (p + v) ≫
      (Limits.biprod.fst : B₁ ⊞ B₂ ⟶ B₁).app (p + v) = 0 :=
    congrArg (fun η : B₂ ⟶ B₁ ↦ η.app (p + v)) Limits.biprod.inr_fst
  have hinr_snd : (Limits.biprod.inr : B₂ ⟶ B₁ ⊞ B₂).app (p + v) ≫
      (Limits.biprod.snd : B₁ ⊞ B₂ ⟶ B₂).app (p + v) = 𝟙 _ :=
    congrArg (fun η : B₂ ⟶ B₂ ↦ η.app (p + v)) Limits.biprod.inr_snd
  have htot : (Limits.biprod.fst : A₁ ⊞ A₂ ⟶ A₁).app p ≫
        (Limits.biprod.inl : A₁ ⟶ A₁ ⊞ A₂).app p +
      (Limits.biprod.snd : A₁ ⊞ A₂ ⟶ A₂).app p ≫
        (Limits.biprod.inr : A₂ ⟶ A₁ ⊞ A₂).app p = 𝟙 _ :=
    congrArg (fun η : A₁ ⊞ A₂ ⟶ A₁ ⊞ A₂ ↦ η.app p) Limits.biprod.total
  have hinl_nat : A₁.map (homOfLE hle) ≫ (Limits.biprod.inl : A₁ ⟶ A₁ ⊞ A₂).app (p + v + v) =
      (Limits.biprod.inl : A₁ ⟶ A₁ ⊞ A₂).app p ≫ (A₁ ⊞ A₂).map (homOfLE hle) :=
    (Limits.biprod.inl : A₁ ⟶ A₁ ⊞ A₂).naturality (homOfLE hle)
  have hinr_nat : A₂.map (homOfLE hle) ≫ (Limits.biprod.inr : A₂ ⟶ A₁ ⊞ A₂).app (p + v + v) =
      (Limits.biprod.inr : A₂ ⟶ A₁ ⊞ A₂).app p ≫ (A₁ ⊞ A₂).map (homOfLE hle) :=
    (Limits.biprod.inr : A₂ ⟶ A₁ ⊞ A₂).naturality (homOfLE hle)
  rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add]
  simp only [Category.assoc]
  rw [← Category.assoc ((Limits.biprod.inl : B₁ ⟶ B₁ ⊞ B₂).app (p + v)), hinl_fst,
    Category.id_comp, ← Category.assoc ((Limits.biprod.inl : B₁ ⟶ B₁ ⊞ B₂).app (p + v)),
    hinl_snd, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero, add_zero,
    ← Category.assoc ((Limits.biprod.inr : B₂ ⟶ B₁ ⊞ B₂).app (p + v)), hinr_fst,
    Limits.zero_comp, Limits.comp_zero, Limits.comp_zero, zero_add,
    ← Category.assoc ((Limits.biprod.inr : B₂ ⟶ B₁ ⊞ B₂).app (p + v)), hinr_snd,
    Category.id_comp, ← Category.assoc (φ₁ p), h₁, ← Category.assoc (φ₂ p), h₂,
    hinl_nat, hinr_nat, ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, htot,
    Category.id_comp]

private noncomputable def interleavingBiprod {P : Type*} [AddCommMonoid P] [Preorder P]
    [IsOrderedAddMonoid P] {C : Type*} [Category* C] [Preadditive C] [Limits.HasBinaryBiproducts C]
    {F₁ F₂ G₁ G₂ : P ⥤ C} {v : P} {hv : 0 ≤ v}
    (I₁ : Interleaving F₁ G₁ hv) (I₂ : Interleaving F₂ G₂ hv) :
    Interleaving (F₁ ⊞ F₂) (G₁ ⊞ G₂) hv where
  φ p :=
    (Limits.biprod.fst : F₁ ⊞ F₂ ⟶ F₁).app p ≫ I₁.φ p ≫
        (Limits.biprod.inl : G₁ ⟶ G₁ ⊞ G₂).app (p + v) +
      (Limits.biprod.snd : F₁ ⊞ F₂ ⟶ F₂).app p ≫ I₂.φ p ≫
        (Limits.biprod.inr : G₂ ⟶ G₁ ⊞ G₂).app (p + v)
  ψ p :=
    (Limits.biprod.fst : G₁ ⊞ G₂ ⟶ G₁).app p ≫ I₁.ψ p ≫
        (Limits.biprod.inl : F₁ ⟶ F₁ ⊞ F₂).app (p + v) +
      (Limits.biprod.snd : G₁ ⊞ G₂ ⟶ G₂).app p ≫ I₂.ψ p ≫
        (Limits.biprod.inr : F₂ ⟶ F₁ ⊞ F₂).app (p + v)
  naturality_φ h := interleavingBiprod_naturality h I₁.φ I₂.φ (I₁.naturality_φ h)
    (I₂.naturality_φ h)
  naturality_ψ h := interleavingBiprod_naturality h I₁.ψ I₂.ψ (I₁.naturality_ψ h)
    (I₂.naturality_ψ h)
  φ_ψ p := interleavingBiprod_round hv p I₁.φ I₂.φ I₁.ψ I₂.ψ (I₁.φ_ψ p) (I₂.φ_ψ p)
  ψ_φ p := interleavingBiprod_round hv p I₁.ψ I₂.ψ I₁.φ I₂.φ (I₁.ψ_φ p) (I₂.ψ_φ p)

/-- Binary biproduct upper bound for `realInterleavingDist` on persistence diagrams. -/
theorem realInterleavingDist_biprod_le {C : Type*} [Category* C]
    [Preadditive C] [Limits.HasBinaryBiproducts C]
    {F₁ F₂ G₁ G₂ : ℝ ⥤ C} {r : ℝ≥0∞}
    (h₁ : realInterleavingDist F₁ G₁ ≤ r) (h₂ : realInterleavingDist F₂ G₂ ≤ r) :
    realInterleavingDist (F₁ ⊞ F₂) (G₁ ⊞ G₂) ≤ r := by
  by_cases hr : r = ⊤
  · subst hr; exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hlt : r < ((r.toNNReal + ε : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_add, ENNReal.coe_toNNReal hr]
      exact ENNReal.lt_add_right hr (ENNReal.coe_ne_zero.mpr hε.ne')
    obtain ⟨δ₁, hδ₁_lt, ⟨I₁⟩⟩ :=
      PaperLib.CategoryTheory.exists_lt_interleaving_of_interleavingDist_lt (h₁.trans_lt hlt)
    obtain ⟨δ₂, hδ₂_lt, ⟨I₂⟩⟩ :=
      PaperLib.CategoryTheory.exists_lt_interleaving_of_interleavingDist_lt (h₂.trans_lt hlt)
    let δ : ℝ≥0 := r.toNNReal + ε
    let J₁ := I₁.mono (Preorder.monotone_realShiftRay hδ₁_lt.le)
    let J₂ := I₂.mono (Preorder.monotone_realShiftRay hδ₂_lt.le)
    exact (interleavingDist_le_of_interleaving (hσ := Preorder.monotone_realShiftRay)
      (δ := δ) (interleavingBiprod J₁ J₂)).trans_eq
      (by rw [ENNReal.coe_add, ENNReal.coe_toNNReal hr])

/-- Congruence of `realInterleavingDist` under diagram natural isomorphism. -/
theorem realInterleavingDist_congr_iso {C : Type*} [Category* C]
    {F₁ F₂ G₁ G₂ : ℝ ⥤ C} (eF : F₁ ≅ F₂) (eG : G₁ ≅ G₂) :
    realInterleavingDist F₁ G₁ = realInterleavingDist F₂ G₂ := by
  refine le_antisymm ?_ ?_
  · calc
      realInterleavingDist F₁ G₁
        ≤ realInterleavingDist F₁ F₂ + realInterleavingDist F₂ G₁ :=
          realInterleavingDist_triangle _ _ _
      _ = realInterleavingDist F₂ G₁ := by rw [realInterleavingDist_eq_zero_of_iso eF, zero_add]
      _ ≤ realInterleavingDist F₂ G₂ + realInterleavingDist G₂ G₁ :=
          realInterleavingDist_triangle _ _ _
      _ = realInterleavingDist F₂ G₂ := by
          rw [realInterleavingDist_eq_zero_of_iso eG.symm, add_zero]
  · calc
      realInterleavingDist F₂ G₂
        ≤ realInterleavingDist F₂ F₁ + realInterleavingDist F₁ G₂ :=
          realInterleavingDist_triangle _ _ _
      _ = realInterleavingDist F₁ G₂ := by
          rw [realInterleavingDist_eq_zero_of_iso eF.symm, zero_add]
      _ ≤ realInterleavingDist F₁ G₁ + realInterleavingDist G₁ G₂ :=
          realInterleavingDist_triangle _ _ _
      _ = realInterleavingDist F₁ G₁ := by rw [realInterleavingDist_eq_zero_of_iso eG, add_zero]

end InterleavingHelpers

section H0BarcodeInfrastructure

/-- Order-free degree-`0` simplicial homology class represented by a vertex `v` of `K`. -/
@[expose] noncomputable def h0Single {V : Type u}
    (K : PreAbstractSimplicialComplex V) (R : Type v) [Ring R]
    (v : K.vertices) :
    PreAbstractSimplicialComplex.precomplexHomologyOrderFree R K 0 :=
  let _ := PreAbstractSimplicialComplex.wellOrderLinearOrder V
  let C := TauCeti.orderedSimplicialChainComplex K.vertexComplex R
  let e0 : TauCeti.OrderedSimplicialChain K.vertexComplex R 0 ≃ₗ[R] (C.sc 0).X₂ :=
    (CategoryTheory.eqToIso
      (TauCeti.orderedSimplicialChainComplex_X (K := K.vertexComplex) R 0)).symm.toLinearEquiv
  let c : AbstractSimplicialComplex.RealizationCell K.vertexComplex 0 :=
    AbstractSimplicialComplex.RealizationCell.vertex K.vertexComplex v
  have hg0 : (C.sc 0).g = 0 := C.shape 0 ((ComplexShape.down ℕ).next 0)
    (by simp [ComplexShape.down_Rel])
  have hcyc : (C.sc 0).g.hom (e0 (Finsupp.single c (1 : R))) = 0 := by
    rw [hg0]; simp
  (C.sc 0).moduleCatHomologyIso.inv.hom
    (Submodule.Quotient.mk ⟨e0 (Finsupp.single c (1 : R)), LinearMap.mem_ker.mpr hcyc⟩)

/-- Definitional unfolding of `h0Single`. -/
theorem h0Single_def {V : Type u}
    (K : PreAbstractSimplicialComplex V) (R : Type v) [Ring R]
    (v : K.vertices) :
    h0Single K R v =
      (let _ := PreAbstractSimplicialComplex.wellOrderLinearOrder V
      let C := TauCeti.orderedSimplicialChainComplex K.vertexComplex R
      let e0 : TauCeti.OrderedSimplicialChain K.vertexComplex R 0 ≃ₗ[R] (C.sc 0).X₂ :=
        (CategoryTheory.eqToIso
          (TauCeti.orderedSimplicialChainComplex_X (K := K.vertexComplex) R 0)).symm.toLinearEquiv
      let c : AbstractSimplicialComplex.RealizationCell K.vertexComplex 0 :=
        AbstractSimplicialComplex.RealizationCell.vertex K.vertexComplex v
      have hg0 : (C.sc 0).g = 0 := C.shape 0 ((ComplexShape.down ℕ).next 0)
        (by simp [ComplexShape.down_Rel])
      have hcyc : (C.sc 0).g.hom (e0 (Finsupp.single c (1 : R))) = 0 := by
        rw [hg0]; simp
      (C.sc 0).moduleCatHomologyIso.inv.hom
        (Submodule.Quotient.mk ⟨e0 (Finsupp.single c (1 : R)), LinearMap.mem_ker.mpr hcyc⟩)) :=
  rfl

private lemma complexShape_down_prev_zero : (ComplexShape.down ℕ).prev 0 = 1 :=
  ComplexShape.prev_eq' (ComplexShape.down ℕ) (ComplexShape.down_mk 1 0 rfl)

private lemma sc0_f_eq_orderedBoundary {V : Type u} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (R : Type v) [Ring R] :
    let C := TauCeti.orderedSimplicialChainComplex K.vertexComplex R
    (C.sc 0).f =
      eqToHom (show (C.sc 0).X₁ =
          ModuleCat.of R (TauCeti.OrderedSimplicialChain K.vertexComplex R 1) from
        show C.X ((ComplexShape.down ℕ).prev 0) = _ from
          complexShape_down_prev_zero ▸
            TauCeti.orderedSimplicialChainComplex_X (K := K.vertexComplex) R 1) ≫
        ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.boundary R 0) ≫
        eqToHom (show ModuleCat.of R (TauCeti.OrderedSimplicialChain K.vertexComplex R 0) =
            (C.sc 0).X₂ from
          (TauCeti.orderedSimplicialChainComplex_X (K := K.vertexComplex) R 0).symm) := by
  intro C
  have hd : ∀ {i : ℕ} (hi : i = 1),
      (C.d i 0 : C.X i ⟶ C.X 0) = eqToHom (congrArg C.X hi) ≫ C.d 1 0 := by
    rintro _ rfl; simp
  have hf : (C.sc 0).f = eqToHom (congrArg C.X complexShape_down_prev_zero) ≫ C.d 1 0 :=
    hd complexShape_down_prev_zero
  rw [hf, TauCeti.orderedSimplicialChainComplex_d (K := K.vertexComplex) R 0]
  simp only [← Category.assoc, eqToHom_trans]

/-- Vertices connected by a `1`-simplex in `K` represent the same degree-`0` homology class. -/
theorem h0Single_eq_of_edge {V : Type u} [dV : DecidableEq V]
    (K : PreAbstractSimplicialComplex V) (R : Type v) [Ring R]
    {u v : K.vertices} (huv : ({u.1, v.1} : Finset V) ∈ K) :
    h0Single K R u = h0Single K R v := by
  let instV := PreAbstractSimplicialComplex.wellOrderLinearOrder V
  obtain rfl := Subsingleton.elim dV instV.toDecidableEq
  let _ := instV
  by_cases heq : u = v
  · subst heq; rfl
  · let C := TauCeti.orderedSimplicialChainComplex K.vertexComplex R
    let e0 : TauCeti.OrderedSimplicialChain K.vertexComplex R 0 ≃ₗ[R] (C.sc 0).X₂ :=
      (CategoryTheory.eqToIso
        (TauCeti.orderedSimplicialChainComplex_X (K := K.vertexComplex) R 0)).symm.toLinearEquiv
    have hX1 :
        (C.sc 0).X₁ = ModuleCat.of R (TauCeti.OrderedSimplicialChain K.vertexComplex R 1) :=
      show C.X ((ComplexShape.down ℕ).prev 0) = _ from
        complexShape_down_prev_zero ▸
          TauCeti.orderedSimplicialChainComplex_X (K := K.vertexComplex) R 1
    let e1 : TauCeti.OrderedSimplicialChain K.vertexComplex R 1 ≃ₗ[R] (C.sc 0).X₁ :=
      (CategoryTheory.eqToIso hX1).symm.toLinearEquiv
    have huv' : ({u, v} : Finset K.vertices) ∈ K.vertexComplex := by
      rw [PreAbstractSimplicialComplex.mem_vertexComplex]
      simpa [Finset.image_insert, Finset.image_singleton] using huv
    let e : AbstractSimplicialComplex.RealizationCell K.vertexComplex 1 :=
      ⟨⟨{u, v}, huv'⟩, Finset.card_pair heq⟩
    have hg0 : (C.sc 0).g = 0 := C.shape 0 _ (by simp [ComplexShape.down_Rel])
    have hcyc0 (c : AbstractSimplicialComplex.RealizationCell K.vertexComplex 0) :
        (C.sc 0).g.hom (e0 (Finsupp.single c (1 : R))) = 0 := by
      rw [hg0]; simp
    have hX0 : ModuleCat.of R (TauCeti.OrderedSimplicialChain K.vertexComplex R 0) = (C.sc 0).X₂ :=
      (TauCeti.orderedSimplicialChainComplex_X (K := K.vertexComplex) R 0).symm
    have hsc_f : (C.sc 0).f =
        eqToHom hX1 ≫
          ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.boundary R 0) ≫
          eqToHom hX0 :=
      sc0_f_eq_orderedBoundary K R
    have hdiff : ((C.sc 0).moduleCatToCycles (e1 (Finsupp.single e (1 : R)))).1 =
        e0 (Finsupp.single (e.face 0) (1 : R)) - e0 (Finsupp.single (e.face 1) (1 : R)) := by
      have hact := congrArg
        (fun m : (C.sc 0).X₁ ⟶ (C.sc 0).X₂ ↦ m.hom (e1 (Finsupp.single e (1 : R)))) hsc_f
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hact
      have hid1 : (eqToHom hX1).hom (e1 (Finsupp.single e (1 : R))) = Finsupp.single e (1 : R) := by
        change ((eqToIso hX1).inv ≫ (eqToIso hX1).hom).hom _ = _
        rw [Iso.inv_hom_id, ModuleCat.hom_id, LinearMap.id_apply]
      have hid0 (z : TauCeti.OrderedSimplicialChain K.vertexComplex R 0) :
          (eqToHom hX0).hom z = e0 z := rfl
      change (C.sc 0).f.hom (e1 (Finsupp.single e (1 : R))) = _
      rw [hact, hid1, TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two]
      simp [hid0, sub_eq_add_neg]
    have hmem :
        (⟨e0 (Finsupp.single (e.face 0) (1 : R)), LinearMap.mem_ker.mpr (hcyc0 (e.face 0))⟩ -
          ⟨e0 (Finsupp.single (e.face 1) (1 : R)), LinearMap.mem_ker.mpr (hcyc0 (e.face 1))⟩ :
            LinearMap.ker (C.sc 0).g.hom) ∈
          LinearMap.range (C.sc 0).moduleCatToCycles :=
      ⟨e1 (Finsupp.single e (1 : R)), Subtype.ext hdiff⟩
    have hq :
        (Submodule.Quotient.mk ⟨e0 (Finsupp.single (e.face 0) (1 : R)),
          LinearMap.mem_ker.mpr (hcyc0 (e.face 0))⟩ :
          (C.sc 0).moduleCatLeftHomologyData.H) =
        Submodule.Quotient.mk ⟨e0 (Finsupp.single (e.face 1) (1 : R)),
          LinearMap.mem_ker.mpr (hcyc0 (e.face 1))⟩ :=
      (Submodule.Quotient.eq (LinearMap.range (C.sc 0).moduleCatToCycles)).mpr hmem
    have hinv := congrArg (C.sc 0).moduleCatHomologyIso.inv.hom hq
    have hmem0 : e.vertexEmbedding 0 ∈ ({u, v} : Finset K.vertices) := by
      simpa [e] using e.vertexEmbedding_mem 0
    have hmem1 : e.vertexEmbedding 1 ∈ ({u, v} : Finset K.vertices) := by
      simpa [e] using e.vertexEmbedding_mem 1
    have hne01 : e.vertexEmbedding 0 ≠ e.vertexEmbedding 1 :=
      fun h ↦ absurd (e.vertexEmbedding.injective h) (by decide)
    have heset : e.1.1 =
        ({e.vertexEmbedding 0, e.vertexEmbedding 1} : Finset K.vertices) := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact e.vertexEmbedding_mem 0
        · rw [Finset.mem_singleton.mp hw']; exact e.vertexEmbedding_mem 1
      · rw [Finset.card_pair hne01, e.2]
    have hface0 : e.face 0 =
        AbstractSimplicialComplex.RealizationCell.vertex K.vertexComplex (e.vertexEmbedding 1) := by
      apply AbstractSimplicialComplex.RealizationCell.ext
      rw [AbstractSimplicialComplex.RealizationCell.face_val,
        AbstractSimplicialComplex.RealizationCell.vertex_val]
      have hd : (Subtype.instDecidableEq : DecidableEq K.vertices) = LinearOrder.toDecidableEq :=
        Subsingleton.elim _ _
      rw [← hd, heset, Finset.erase_insert (by simp [hne01])]
    have hface1 : e.face 1 =
        AbstractSimplicialComplex.RealizationCell.vertex K.vertexComplex (e.vertexEmbedding 0) := by
      apply AbstractSimplicialComplex.RealizationCell.ext
      rw [AbstractSimplicialComplex.RealizationCell.face_val,
        AbstractSimplicialComplex.RealizationCell.vertex_val]
      have hd : (Subtype.instDecidableEq : DecidableEq K.vertices) = LinearOrder.toDecidableEq :=
        Subsingleton.elim _ _
      rw [← hd, heset, Finset.pair_comm, Finset.erase_insert (by simp [hne01.symm])]
    have h0eq : h0Single K R (e.vertexEmbedding 1) = h0Single K R (e.vertexEmbedding 0) := by
      dsimp only [h0Single]
      rw [hface0, hface1] at hinv
      exact hinv
    rcases Finset.mem_insert.mp hmem0 with h0u | h0v
    · have h1v : e.vertexEmbedding 1 = v := by
        rcases Finset.mem_insert.mp hmem1 with h1u | h1v
        · exact False.elim (hne01 (h0u.trans h1u.symm))
        · exact Finset.mem_singleton.mp h1v
      rw [h0u, h1v] at h0eq
      exact h0eq.symm
    · have h0v' : e.vertexEmbedding 0 = v := Finset.mem_singleton.mp h0v
      have h1u : e.vertexEmbedding 1 = u := by
        rcases Finset.mem_insert.mp hmem1 with h1u | h1v
        · exact h1u
        · exact False.elim (hne01 (h0v'.trans (Finset.mem_singleton.mp h1v).symm))
      rw [h0v', h1u] at h0eq
      exact h0eq

/-- Vertices in the same path component of `K` represent the same degree-`0` homology class. -/
theorem h0Single_eq_of_reflTransGen {V : Type u} [dV : DecidableEq V]
    (K : PreAbstractSimplicialComplex V) (R : Type v) [Ring R]
    {a b : V} (ha : a ∈ K.vertices) (h : Relation.ReflTransGen K.Adj a b)
    (hb : b ∈ K.vertices) :
    h0Single K R ⟨a, ha⟩ = h0Single K R ⟨b, hb⟩ := by
  induction h with
  | refl => rfl
  | @tail c d _ hcd ih =>
    exact (ih hcd.left_mem_vertices).trans
      (h0Single_eq_of_edge K R (u := ⟨c, hcd.left_mem_vertices⟩) (v := ⟨d, hb⟩) hcd)

private lemma precomplexHomologyMapOrderFree_inclusion_h0Single {V : Type u} [dV : DecidableEq V]
    {K L : PreAbstractSimplicialComplex V} (hKL : K ≤ L) (R : Type v) [Ring R]
    (v : K.vertices) :
    (PreAbstractSimplicialComplex.precomplexHomologyMapOrderFree R
        (PreAbstractSimplicialComplex.SimplicialMap.inclusion hKL) 0).hom (h0Single K R v) =
      h0Single L R ⟨v.1, PreAbstractSimplicialComplex.vertices_mono hKL v.2⟩ := by
  let instV := PreAbstractSimplicialComplex.wellOrderLinearOrder V
  obtain rfl := Subsingleton.elim dV instV.toDecidableEq
  let _ := instV
  let f : PreAbstractSimplicialComplex.SimplicialMap K L :=
    PreAbstractSimplicialComplex.SimplicialMap.inclusion hKL
  let CK := TauCeti.orderedSimplicialChainComplex K.vertexComplex R
  let CL := TauCeti.orderedSimplicialChainComplex L.vertexComplex R
  let f'' : @PreAbstractSimplicialComplex.SimplicialMap K.vertices L.vertices
      LinearOrder.toDecidableEq K.vertexComplex.toPreAbstractSimplicialComplex
      L.vertexComplex.toPreAbstractSimplicialComplex :=
    @PreAbstractSimplicialComplex.castSimplicialMap K.vertices L.vertices
      Subtype.instDecidableEq LinearOrder.toDecidableEq
      K.vertexComplex.toPreAbstractSimplicialComplex
      L.vertexComplex.toPreAbstractSimplicialComplex f.onVertexComplex
  let cm := TauCeti.orderedSimplicialChainComplexMap R f''
  have hf'' :
      PreAbstractSimplicialComplex.castSimplicialMap
        (PreAbstractSimplicialComplex.castSimplicialMap f).onVertexComplex = f'' :=
    DFunLike.ext _ _ fun _ ↦ by simp [f'', f]
  have hmap : PreAbstractSimplicialComplex.precomplexHomologyMapOrderFree R f 0 =
      HomologicalComplex.homologyMap cm 0 := by
    rw [PreAbstractSimplicialComplex.precomplexHomologyMapOrderFree_def,
      PreAbstractSimplicialComplex.precomplexHomologyMap_def, hf'']
  have hgoal_eq :
      (PreAbstractSimplicialComplex.precomplexHomologyMapOrderFree R f 0).hom (h0Single K R v) =
        (HomologicalComplex.homologyMap cm 0).hom (h0Single K R v) :=
    congrArg (fun m ↦ m.hom (h0Single K R v)) hmap
  rw [hgoal_eq]
  have hgK : (CK.sc 0).g = 0 := CK.shape 0 _ (by simp [ComplexShape.down_Rel])
  have hgL : (CL.sc 0).g = 0 := CL.shape 0 _ (by simp [ComplexShape.down_Rel])
  let e0K : TauCeti.OrderedSimplicialChain K.vertexComplex R 0 ≃ₗ[R] (CK.sc 0).X₂ :=
    (CategoryTheory.eqToIso
      (TauCeti.orderedSimplicialChainComplex_X (K := K.vertexComplex) R 0)).symm.toLinearEquiv
  let e0L : TauCeti.OrderedSimplicialChain L.vertexComplex R 0 ≃ₗ[R] (CL.sc 0).X₂ :=
    (CategoryTheory.eqToIso
      (TauCeti.orderedSimplicialChainComplex_X (K := L.vertexComplex) R 0)).symm.toLinearEquiv
  let cK := AbstractSimplicialComplex.RealizationCell.vertex K.vertexComplex v
  let cL := AbstractSimplicialComplex.RealizationCell.vertex L.vertexComplex
    ⟨v.1, PreAbstractSimplicialComplex.vertices_mono hKL v.2⟩
  have hcycK : (CK.sc 0).g.hom (e0K (Finsupp.single cK (1 : R))) = 0 := by rw [hgK]; simp
  have hcycL : (CL.sc 0).g.hom (e0L (Finsupp.single cL (1 : R))) = 0 := by rw [hgL]; simp
  have hmap_cK : (cm.f 0).hom (e0K (Finsupp.single cK (1 : R))) =
      e0L (Finsupp.single cL (1 : R)) := by
    have hcomp_f : cm.f 0 =
        eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K.vertexComplex) R 0) ≫
          ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.map R f'' 0) ≫
          eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := L.vertexComplex) R 0).symm :=
      TauCeti.orderedSimplicialChainComplexMap_f R f'' 0
    have hf_emb : f'' ∘ cK.vertexEmbedding = cL.vertexEmbedding := by
      ext i
      simp [f'', f, cK, cL, AbstractSimplicialComplex.RealizationCell.vertexEmbedding_vertex]
    have hact := congrArg
      (fun m : CK.X 0 ⟶ CL.X 0 ↦
        m.hom ((eqToHom
          (TauCeti.orderedSimplicialChainComplex_X (K := K.vertexComplex) R 0).symm).hom
          (Finsupp.single cK (1 : R)))) hcomp_f
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hact
    have hidK :
        (eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K.vertexComplex) R 0)).hom
          ((eqToHom
            (TauCeti.orderedSimplicialChainComplex_X (K := K.vertexComplex) R 0).symm).hom
            (Finsupp.single cK (1 : R))) = Finsupp.single cK (1 : R) := by
      change (eqToHom
          (TauCeti.orderedSimplicialChainComplex_X (K := K.vertexComplex) R 0).symm ≫
        eqToHom
          (TauCeti.orderedSimplicialChainComplex_X (K := K.vertexComplex) R 0)).hom
          (Finsupp.single cK (1 : R)) = Finsupp.single cK (1 : R)
      rw [eqToHom_trans, eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]
    rw [hidK, TauCeti.OrderedSimplicialChain.map_single, one_smul, hf_emb,
      TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding] at hact
    exact hact
  let zK : CK.cycles 0 :=
    (CK.sc 0).moduleCatCyclesIso.inv.hom ⟨e0K (Finsupp.single cK (1 : R)), hcycK⟩
  let zL : CL.cycles 0 :=
    (CL.sc 0).moduleCatCyclesIso.inv.hom ⟨e0L (Finsupp.single cL (1 : R)), hcycL⟩
  have hiK : (CK.iCycles 0).hom zK = e0K (Finsupp.single cK (1 : R)) := by
    change ((CK.sc 0).moduleCatCyclesIso.inv ≫ (CK.sc 0).iCycles).hom _ = _
    rw [ShortComplex.moduleCatCyclesIso_inv_iCycles]; rfl
  have hiL : (CL.iCycles 0).hom zL = e0L (Finsupp.single cL (1 : R)) := by
    change ((CL.sc 0).moduleCatCyclesIso.inv ≫ (CL.sc 0).iCycles).hom _ = _
    rw [ShortComplex.moduleCatCyclesIso_inv_iCycles]; rfl
  have hnat : (HomologicalComplex.cyclesMap cm 0).hom zK = zL := by
    refine (ModuleCat.mono_iff_injective (CL.iCycles 0)).mp inferInstance ?_
    have hci := congrArg
      (fun m : CK.cycles 0 ⟶ CL.X 0 ↦ m.hom zK) (HomologicalComplex.cyclesMap_i cm 0)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hci
    rw [hci, hiK, hmap_cK, hiL]
  have hpiK : (CK.homologyπ 0).hom zK =
      (CK.sc 0).moduleCatHomologyIso.inv.hom
        (Submodule.Quotient.mk ⟨e0K (Finsupp.single cK (1 : R)), hcycK⟩) := by
    change ((CK.sc 0).moduleCatCyclesIso.inv ≫ (CK.sc 0).homologyπ).hom _ = _
    rw [ShortComplex.moduleCatCyclesIso_inv_π]; rfl
  have hpiL : (CL.homologyπ 0).hom zL =
      (CL.sc 0).moduleCatHomologyIso.inv.hom
        (Submodule.Quotient.mk ⟨e0L (Finsupp.single cL (1 : R)), hcycL⟩) := by
    change ((CL.sc 0).moduleCatCyclesIso.inv ≫ (CL.sc 0).homologyπ).hom _ = _
    rw [ShortComplex.moduleCatCyclesIso_inv_π]; rfl
  dsimp only [h0Single]
  rw [← hpiK, ← hpiL]
  have hhom_nat := congrArg
    (fun m : CK.cycles 0 ⟶ CL.homology 0 ↦ m.hom zK) (HomologicalComplex.homologyπ_naturality cm 0)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hhom_nat
  rw [hhom_nat, hnat]

private lemma h0_hom_ext {V : Type u}
    (K : PreAbstractSimplicialComplex V) (R : Type v) [Ring R]
    {M : ModuleCat.{max u v} R}
    {f g : PreAbstractSimplicialComplex.precomplexHomologyOrderFree R K 0 ⟶ M}
    (h : ∀ v : K.vertices, f.hom (h0Single K R v) = g.hom (h0Single K R v)) :
    f = g := by
  let _ := PreAbstractSimplicialComplex.wellOrderLinearOrder V
  let C := TauCeti.orderedSimplicialChainComplex K.vertexComplex R
  have hg0 : (C.sc 0).g = 0 := C.shape 0 _ (by simp [ComplexShape.down_Rel])
  let e0 : (C.sc 0).X₂ ≃ₗ[R] TauCeti.OrderedSimplicialChain K.vertexComplex R 0 :=
    (CategoryTheory.eqToIso
      (TauCeti.orderedSimplicialChainComplex_X (K := K.vertexComplex) R 0)).toLinearEquiv
  have hker_top : LinearMap.ker (C.sc 0).g.hom = ⊤ := by
    ext x; simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]; rw [hg0]; simp
  let kerEquiv : LinearMap.ker (C.sc 0).g.hom ≃ₗ[R]
      TauCeti.OrderedSimplicialChain K.vertexComplex R 0 :=
    (LinearEquiv.ofTop _ hker_top).trans e0
  let Hiso : PreAbstractSimplicialComplex.precomplexHomologyOrderFree R K 0 ≃ₗ[R]
      (C.sc 0).moduleCatLeftHomologyData.H :=
    (C.sc 0).moduleCatHomologyIso.toLinearEquiv
  let qK : LinearMap.ker (C.sc 0).g.hom →ₗ[R] (C.sc 0).moduleCatLeftHomologyData.H :=
    (LinearMap.range (C.sc 0).moduleCatToCycles).mkQ
  let toH : TauCeti.OrderedSimplicialChain K.vertexComplex R 0 →ₗ[R]
      PreAbstractSimplicialComplex.precomplexHomologyOrderFree R K 0 :=
    Hiso.symm.toLinearMap.comp (qK.comp kerEquiv.symm.toLinearMap)
  have htoH_single (c : AbstractSimplicialComplex.RealizationCell K.vertexComplex 0) :
      toH (Finsupp.single c (1 : R)) = h0Single K R (c.vertexEmbedding 0) := by
    have hc : c = AbstractSimplicialComplex.RealizationCell.vertex K.vertexComplex
        (c.vertexEmbedding 0) := c.eq_vertex
    dsimp only [toH, h0Single, Hiso, qK, kerEquiv, e0]
    conv_lhs => rw [hc]
    rfl
  have hcomp : f.hom.comp toH = g.hom.comp toH := by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, htoH_single]
    exact h (c.vertexEmbedding 0)
  refine ModuleCat.hom_ext <| LinearMap.ext fun z ↦ ?_
  obtain ⟨q, rfl⟩ := Hiso.symm.surjective z
  obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hk : toH (kerEquiv k) = Hiso.symm (Submodule.Quotient.mk k) := by
    change Hiso.symm
        ((LinearMap.range (C.sc 0).moduleCatToCycles).mkQ (kerEquiv.symm (kerEquiv k))) =
      Hiso.symm (Submodule.Quotient.mk k)
    rw [LinearEquiv.symm_apply_apply]
    rfl
  rw [← hk]
  exact LinearMap.congr_fun hcomp (kerEquiv k)

private noncomputable def h0ClusterSumAux {V : Type u}
    (K : PreAbstractSimplicialComplex V) (R : Type v) [Ring R]
    (S : Set V) (hS : ∀ σ ∈ K, ∀ u ∈ σ, ∀ w ∈ σ, (u ∈ S ↔ w ∈ S)) :
    { f : PreAbstractSimplicialComplex.precomplexHomologyOrderFree R K 0 →ₗ[R] R //
      ∀ v : K.vertices, f (h0Single K R v) =
        have := Classical.decPred (· ∈ S)
        if v.1 ∈ S then (1 : R) else 0 } := by
  classical
  let _ := PreAbstractSimplicialComplex.wellOrderLinearOrder V
  let C := TauCeti.orderedSimplicialChainComplex K.vertexComplex R
  have hg0 : (C.sc 0).g = 0 := C.shape 0 _ (by simp [ComplexShape.down_Rel])
  let e0 : (C.sc 0).X₂ ≃ₗ[R] TauCeti.OrderedSimplicialChain K.vertexComplex R 0 :=
    (CategoryTheory.eqToIso
      (TauCeti.orderedSimplicialChainComplex_X (K := K.vertexComplex) R 0)).toLinearEquiv
  let hX1 : (C.sc 0).X₁ = ModuleCat.of R (TauCeti.OrderedSimplicialChain K.vertexComplex R 1) :=
    show C.X ((ComplexShape.down ℕ).prev 0) = _ from
      complexShape_down_prev_zero ▸
        TauCeti.orderedSimplicialChainComplex_X (K := K.vertexComplex) R 1
  let e1 : (C.sc 0).X₁ ≃ₗ[R] TauCeti.OrderedSimplicialChain K.vertexComplex R 1 :=
    (CategoryTheory.eqToIso hX1).toLinearEquiv
  let agg : TauCeti.OrderedSimplicialChain K.vertexComplex R 0 →ₗ[R] R :=
    Finsupp.linearCombination R fun c ↦ if (c.vertexEmbedding 0).1 ∈ S then (1 : R) else 0
  have hagg_single (c : AbstractSimplicialComplex.RealizationCell K.vertexComplex 0) (r : R) :
      agg (Finsupp.single c r) = if (c.vertexEmbedding 0).1 ∈ S then r else 0 := by
    simp [agg, Finsupp.linearCombination_single]
  have hagg_bd' (y' : TauCeti.OrderedSimplicialChain K.vertexComplex R 1) :
      agg (TauCeti.OrderedSimplicialChain.boundary R 0 y') = 0 := by
    induction y' using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | single e r =>
      rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
        map_add, map_neg, hagg_single]
      have hmem0 : (e.vertexEmbedding 0).1 ∈ e.1.1.image Subtype.val :=
        Finset.mem_image_of_mem _ (e.vertexEmbedding_mem 0)
      have hmem1 : (e.vertexEmbedding 1).1 ∈ e.1.1.image Subtype.val :=
        Finset.mem_image_of_mem _ (e.vertexEmbedding_mem 1)
      have he : (e.vertexEmbedding 0).1 ∈ S ↔ (e.vertexEmbedding 1).1 ∈ S :=
        hS _ e.1.2 _ hmem0 _ hmem1
      have hv0 : ((e.face 0).vertexEmbedding 0).1 = (e.vertexEmbedding 1).1 :=
        congrArg Subtype.val (congrFun (e.vertexEmbedding_face 0) 0)
      have hv1 : ((e.face 1).vertexEmbedding 0).1 = (e.vertexEmbedding 0).1 :=
        congrArg Subtype.val (congrFun (e.vertexEmbedding_face 1) 0)
      rw [hv0, hv1]
      by_cases h1 : (e.vertexEmbedding 1).1 ∈ S
      · have h0 : (e.vertexEmbedding 0).1 ∈ S := he.mpr h1
        simp [h1, h0]
      · have h0 : (e.vertexEmbedding 0).1 ∉ S := fun h ↦ h1 (he.mp h)
        simp [h1, h0]
  have hagg_bd (y : (C.sc 0).X₁) : agg (e0 ((C.sc 0).f.hom y)) = 0 := by
    have hX0 : ModuleCat.of R (TauCeti.OrderedSimplicialChain K.vertexComplex R 0) = (C.sc 0).X₂ :=
      (TauCeti.orderedSimplicialChainComplex_X (K := K.vertexComplex) R 0).symm
    have hsc_f : (C.sc 0).f =
        eqToHom hX1 ≫
          ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.boundary R 0) ≫
          eqToHom hX0 :=
      sc0_f_eq_orderedBoundary K R
    have hact := congrArg (fun m : (C.sc 0).X₁ ⟶ (C.sc 0).X₂ ↦ m.hom y) hsc_f
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hact
    have hid1 : (eqToHom hX1).hom y = e1 y := rfl
    have hid0 (z : TauCeti.OrderedSimplicialChain K.vertexComplex R 0) :
        e0 ((eqToHom hX0).hom z) = z := by
      change e0 (e0.symm z) = z
      exact e0.apply_symm_apply z
    rw [hact, hid1, hid0]
    exact hagg_bd' (e1 y)
  have hker_top : LinearMap.ker (C.sc 0).g.hom = ⊤ := by
    ext x; simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]; rw [hg0]; simp
  let kerEquiv : LinearMap.ker (C.sc 0).g.hom ≃ₗ[R]
      TauCeti.OrderedSimplicialChain K.vertexComplex R 0 :=
    (LinearEquiv.ofTop _ hker_top).trans e0
  let aggKer : LinearMap.ker (C.sc 0).g.hom →ₗ[R] R := agg.comp kerEquiv.toLinearMap
  have haggKer_range : LinearMap.range (C.sc 0).moduleCatToCycles ≤ LinearMap.ker aggKer := by
    rintro _ ⟨y, rfl⟩
    change agg (e0 ((C.sc 0).moduleCatToCycles y).1) = 0
    exact hagg_bd y
  let toFun0 : (C.sc 0).moduleCatLeftHomologyData.H →ₗ[R] R :=
    Submodule.liftQ _ aggKer haggKer_range
  let Hiso : PreAbstractSimplicialComplex.precomplexHomologyOrderFree R K 0 ≃ₗ[R]
      (C.sc 0).moduleCatLeftHomologyData.H :=
    (C.sc 0).moduleCatHomologyIso.toLinearEquiv
  refine ⟨toFun0.comp Hiso.toLinearMap, fun v ↦ ?_⟩
  let c := AbstractSimplicialComplex.RealizationCell.vertex K.vertexComplex v
  have hcyc : (C.sc 0).g.hom (e0.symm (Finsupp.single c (1 : R))) = 0 := by rw [hg0]; simp
  have hcancel :
      Hiso ((C.sc 0).moduleCatHomologyIso.inv.hom
          (Submodule.Quotient.mk ⟨e0.symm (Finsupp.single c (1 : R)),
            LinearMap.mem_ker.mpr hcyc⟩)) =
        Submodule.Quotient.mk ⟨e0.symm (Finsupp.single c (1 : R)),
          LinearMap.mem_ker.mpr hcyc⟩ := by
    change ((C.sc 0).moduleCatHomologyIso.inv ≫ (C.sc 0).moduleCatHomologyIso.hom).hom _ = _
    rw [Iso.inv_hom_id, ModuleCat.hom_id]
    rfl
  change toFun0 (Hiso (h0Single K R v)) = _
  have hh0 : Hiso (h0Single K R v) =
      Submodule.Quotient.mk ⟨e0.symm (Finsupp.single c (1 : R)), LinearMap.mem_ker.mpr hcyc⟩ :=
    hcancel
  have hval : toFun0
      (Submodule.Quotient.mk ⟨e0.symm (Finsupp.single c (1 : R)), LinearMap.mem_ker.mpr hcyc⟩) =
      aggKer ⟨e0.symm (Finsupp.single c (1 : R)), LinearMap.mem_ker.mpr hcyc⟩ :=
    rfl
  rw [hh0, hval]
  change agg (e0 (e0.symm (Finsupp.single c (1 : R)))) = _
  rw [e0.apply_symm_apply, hagg_single,
    AbstractSimplicialComplex.RealizationCell.vertexEmbedding_vertex]

private noncomputable def h0ClusterSum {V : Type u}
    (K : PreAbstractSimplicialComplex V) (R : Type v) [Ring R]
    (S : Set V) (hS : ∀ σ ∈ K, ∀ u ∈ σ, ∀ w ∈ σ, (u ∈ S ↔ w ∈ S)) :
    PreAbstractSimplicialComplex.precomplexHomologyOrderFree R K 0 →ₗ[R] R :=
  (h0ClusterSumAux K R S hS).1

private lemma h0ClusterSum_h0Single {V : Type u}
    (K : PreAbstractSimplicialComplex V) (R : Type v) [Ring R]
    (S : Set V) (hS : ∀ σ ∈ K, ∀ u ∈ σ, ∀ w ∈ σ, (u ∈ S ↔ w ∈ S))
    (v : K.vertices) :
    h0ClusterSum K R S hS (h0Single K R v) =
      have := Classical.decPred (· ∈ S)
      if v.1 ∈ S then (1 : R) else 0 :=
  (h0ClusterSumAux K R S hS).2 v

private lemma h0ClusterSum_h0Single_of_mem {V : Type u}
    (K : PreAbstractSimplicialComplex V) (R : Type v) [Ring R]
    (S : Set V) (hS : ∀ σ ∈ K, ∀ u ∈ σ, ∀ w ∈ σ, (u ∈ S ↔ w ∈ S))
    {v : K.vertices} (hv : v.1 ∈ S) :
    h0ClusterSum K R S hS (h0Single K R v) = 1 := by
  rw [h0ClusterSum_h0Single, ite_eq_left hv]

private lemma h0ClusterSum_h0Single_of_notMem {V : Type u}
    (K : PreAbstractSimplicialComplex V) (R : Type v) [Ring R]
    (S : Set V) (hS : ∀ σ ∈ K, ∀ u ∈ σ, ∀ w ∈ σ, (u ∈ S ↔ w ∈ S))
    {v : K.vertices} (hv : v.1 ∉ S) :
    h0ClusterSum K R S hS (h0Single K R v) = 0 := by
  rw [h0ClusterSum_h0Single, ite_eq_right hv]

private lemma h0ClusterSum_univ_h0Single {V : Type u}
    (K : PreAbstractSimplicialComplex V) (R : Type v) [Ring R] (v : K.vertices) :
    h0ClusterSum K R Set.univ (fun _ _ _ _ _ _ ↦ iff_of_true trivial trivial) (h0Single K R v) =
      1 :=
  h0ClusterSum_h0Single_of_mem K R Set.univ _ (Set.mem_univ v.1)

private noncomputable def intervalGenHom (R : Type v) [Ring R] {I : Set ℝ} [I.OrdConnected]
    {t : ℝ} (ht : t ∈ I) {M : ModuleCat.{v} R} (x : M) :
    (intervalModule R I).obj t ⟶ M :=
  ModuleCat.ofHom
    ((LinearMap.toSpanSingleton R M x).comp (intervalModuleObjLinearEquiv R ht).toLinearMap)

private lemma intervalGenHom_apply (R : Type v) [Ring R] {I : Set ℝ} [I.OrdConnected]
    {t : ℝ} (ht : t ∈ I) {M : ModuleCat.{v} R} (x : M) (g : (intervalModule R I).obj t) :
    (intervalGenHom R ht x).hom g = (intervalModuleObjLinearEquiv R ht g) • x :=
  rfl

private noncomputable def clusterRetractHom (R : Type (max u v)) [Ring R] {I : Set ℝ}
    [I.OrdConnected] {t : ℝ} (ht : t ∈ I) {V : Type u} (K : PreAbstractSimplicialComplex V)
    (S : Set V) (hS : ∀ σ ∈ K, ∀ u ∈ σ, ∀ w ∈ σ, (u ∈ S ↔ w ∈ S)) :
    PreAbstractSimplicialComplex.precomplexHomologyOrderFree R K 0 ⟶
      (intervalModule R I).obj t :=
  ModuleCat.ofHom
    ((intervalModuleObjLinearEquiv R ht).symm.toLinearMap.comp (h0ClusterSum K R S hS))

private lemma clusterRetractHom_apply (R : Type (max u v)) [Ring R] {I : Set ℝ} [I.OrdConnected]
    {t : ℝ} (ht : t ∈ I) {V : Type u} (K : PreAbstractSimplicialComplex V)
    (S : Set V) (hS : ∀ σ ∈ K, ∀ u ∈ σ, ∀ w ∈ σ, (u ∈ S ↔ w ∈ S))
    (z : PreAbstractSimplicialComplex.precomplexHomologyOrderFree R K 0) :
    (clusterRetractHom R ht K S hS).hom z =
      (intervalModuleObjLinearEquiv R ht).symm (h0ClusterSum K R S hS z) :=
  rfl

private lemma intervalGenHom_comp_clusterRetractHom_of_eq_one (R : Type (max u v)) [Ring R]
    {I : Set ℝ} [I.OrdConnected] {t : ℝ} (ht : t ∈ I)
    {V : Type u} (K : PreAbstractSimplicialComplex V)
    (S : Set V) (hS : ∀ σ ∈ K, ∀ u ∈ σ, ∀ w ∈ σ, (u ∈ S ↔ w ∈ S))
    {x : PreAbstractSimplicialComplex.precomplexHomologyOrderFree R K 0}
    (hx : h0ClusterSum K R S hS x = 1) :
    intervalGenHom R ht x ≫ clusterRetractHom R ht K S hS = 𝟙 ((intervalModule R I).obj t) := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ (intervalModuleObjLinearEquiv R ht).injective ?_
  change intervalModuleObjLinearEquiv R ht
      ((clusterRetractHom R ht K S hS).hom ((intervalGenHom R ht x).hom g)) =
    intervalModuleObjLinearEquiv R ht g
  rw [intervalGenHom_apply, clusterRetractHom_apply, map_smul, hx, smul_eq_mul, mul_one,
    LinearEquiv.apply_symm_apply]

private lemma intervalGenHom_comp_clusterRetractHom_of_eq_zero (R : Type (max u v)) [Ring R]
    {I J : Set ℝ} [I.OrdConnected] [J.OrdConnected] {t : ℝ} (htI : t ∈ I) (htJ : t ∈ J)
    {V : Type u} (K : PreAbstractSimplicialComplex V)
    (S : Set V) (hS : ∀ σ ∈ K, ∀ u ∈ σ, ∀ w ∈ σ, (u ∈ S ↔ w ∈ S))
    {x : PreAbstractSimplicialComplex.precomplexHomologyOrderFree R K 0}
    (hx : h0ClusterSum K R S hS x = 0) :
    intervalGenHom R htI x ≫ clusterRetractHom R htJ K S hS = 0 := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦
    (intervalModuleObjLinearEquiv R htJ).injective ?_
  change intervalModuleObjLinearEquiv R htJ
      ((clusterRetractHom R htJ K S hS).hom ((intervalGenHom R htI x).hom g)) =
    intervalModuleObjLinearEquiv R htJ 0
  rw [intervalGenHom_apply, clusterRetractHom_apply, map_smul, hx, smul_zero,
    LinearEquiv.apply_symm_apply, map_zero]

private lemma clusterRetract_comp_intervalGen_apply (R : Type (max u v)) [Ring R]
    {I : Set ℝ} [I.OrdConnected] {V : Type u} (K : PreAbstractSimplicialComplex V)
    (S : Set V) (hS : ∀ σ ∈ K, ∀ u ∈ σ, ∀ w ∈ σ, (u ∈ S ↔ w ∈ S))
    {t : ℝ} (ht : t ∈ I)
    (x v' : PreAbstractSimplicialComplex.precomplexHomologyOrderFree R K 0) :
    ((clusterRetractHom R ht K S hS ≫ intervalGenHom R ht x).hom v') =
      h0ClusterSum K R S hS v' • x := by
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, clusterRetractHom_apply,
    intervalGenHom_apply, LinearEquiv.apply_symm_apply]

private lemma contravariantDiagram_map_hom {V : Type u} [DecidableEq V]
    (R : Type v) [Ring R] {K : ℝ → PreAbstractSimplicialComplex V}
    (hK : ∀ {δ' δ : ℝ}, δ' ≤ δ → K δ ≤ K δ')
    {t₁ t₂ : ℝ} (f : t₁ ⟶ t₂)
    (x : PreAbstractSimplicialComplex.precomplexHomologyOrderFree R (K (-t₁)) 0) :
    ((PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram R hK 0).map f).hom x =
      (PreAbstractSimplicialComplex.precomplexHomologyMapOrderFree R
        (PreAbstractSimplicialComplex.SimplicialMap.inclusion
          (hK (neg_le_neg f.le))) 0).hom x := by
  have hf : f = homOfLE f.le := Subsingleton.elim _ _
  rw [hf]
  exact congrArg
    (fun m : PreAbstractSimplicialComplex.precomplexHomologyOrderFree R (K (-t₁)) 0 ⟶
        PreAbstractSimplicialComplex.precomplexHomologyOrderFree R (K (-t₂)) 0 ↦ m.hom x)
    (PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram_map R hK 0 f.le)

private lemma contravariantDiagram_map_h0Single {V : Type u}
    (R : Type v) [Ring R] {K : ℝ → PreAbstractSimplicialComplex V}
    (hK : ∀ {δ' δ : ℝ}, δ' ≤ δ → K δ ≤ K δ')
    {t₁ t₂ : ℝ} (f : t₁ ⟶ t₂) (v : (K (-t₁)).vertices) :
    ((PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram R hK 0).map f).hom
        (h0Single (K (-t₁)) R v) =
      h0Single (K (-t₂)) R
        ⟨v.1, PreAbstractSimplicialComplex.vertices_mono (hK (neg_le_neg f.le)) v.2⟩ :=
  let _ := PreAbstractSimplicialComplex.wellOrderLinearOrder V
  (contravariantDiagram_map_hom R hK f (h0Single (K (-t₁)) R v)).trans
    (precomplexHomologyMapOrderFree_inclusion_h0Single (hK (neg_le_neg f.le)) R v)

private lemma intervalGenHom_naturality_mem (R : Type (max u v)) [Ring R]
    {I : Set ℝ} [I.OrdConnected] {V : Type u}
    {K : ℝ → PreAbstractSimplicialComplex V} (hK : ∀ {δ' δ : ℝ}, δ' ≤ δ → K δ ≤ K δ')
    {t₁ t₂ : ℝ} (f : t₁ ⟶ t₂) (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I)
    (x₁ : PreAbstractSimplicialComplex.precomplexHomologyOrderFree R (K (-t₁)) 0)
    (x₂ : PreAbstractSimplicialComplex.precomplexHomologyOrderFree R (K (-t₂)) 0)
    (hx : ((PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram R hK 0).map f).hom
      x₁ = x₂) :
    (intervalModule R I).map f ≫ intervalGenHom R ht₂ x₂ =
      intervalGenHom R ht₁ x₁ ≫
        (PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram R hK 0).map f := by
  classical
  refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ ?_
  change (intervalGenHom R ht₂ x₂).hom ((intervalModule R I).map f g) =
    ((PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram R hK 0).map f).hom
      ((intervalGenHom R ht₁ x₁).hom g)
  rw [intervalGenHom_apply, intervalGenHom_apply,
    intervalModuleObjLinearEquiv_map_apply R f ht₁ ht₂ g,
    contravariantDiagram_map_hom R hK f, map_smul, ← contravariantDiagram_map_hom R hK f, hx]

private lemma clusterRetractHom_naturality_mem (R : Type (max u v)) [Ring R]
    {I : Set ℝ} [I.OrdConnected] {V : Type u}
    {K : ℝ → PreAbstractSimplicialComplex V} (hK : ∀ {δ' δ : ℝ}, δ' ≤ δ → K δ ≤ K δ')
    {t₁ t₂ : ℝ} (f : t₁ ⟶ t₂) (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I)
    (S : Set V)
    (hS₁ : ∀ σ ∈ K (-t₁), ∀ u ∈ σ, ∀ w ∈ σ, (u ∈ S ↔ w ∈ S))
    (hS₂ : ∀ σ ∈ K (-t₂), ∀ u ∈ σ, ∀ w ∈ σ, (u ∈ S ↔ w ∈ S)) :
    (PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram R hK 0).map f ≫
        clusterRetractHom R ht₂ (K (-t₂)) S hS₂ =
      clusterRetractHom R ht₁ (K (-t₁)) S hS₁ ≫ (intervalModule R I).map f := by
  have hf : f = homOfLE f.le := Subsingleton.elim _ _
  refine h0_hom_ext (K (-t₁)) R fun v ↦ ?_
  change (clusterRetractHom R ht₂ (K (-t₂)) S hS₂).hom
      (((PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram R hK 0).map f).hom
        (h0Single (K (-t₁)) R v)) =
    ((intervalModule R I).map f).hom
      ((clusterRetractHom R ht₁ (K (-t₁)) S hS₁).hom (h0Single (K (-t₁)) R v))
  rw [contravariantDiagram_map_h0Single, clusterRetractHom_apply, clusterRetractHom_apply]
  by_cases hv : v.1 ∈ S
  · rw [h0ClusterSum_h0Single_of_mem (K (-t₂)) R S _ (v := ⟨v.1, _⟩) hv,
      h0ClusterSum_h0Single_of_mem (K (-t₁)) R S _ hv, hf,
      intervalModule_map_symm_apply R (homOfLE f.le) ht₁ ht₂ 1]
  · rw [h0ClusterSum_h0Single_of_notMem (K (-t₂)) R S _ (v := ⟨v.1, _⟩) hv,
      h0ClusterSum_h0Single_of_notMem (K (-t₁)) R S _ hv]
    simp only [map_zero]

private lemma clusterRetractHom_naturality_birth (R : Type (max u v)) [Ring R]
    {I : Set ℝ} [I.OrdConnected] {V : Type u}
    {K : ℝ → PreAbstractSimplicialComplex V} (hK : ∀ {δ' δ : ℝ}, δ' ≤ δ → K δ ≤ K δ')
    {t₁ t₂ : ℝ} (f : t₁ ⟶ t₂) (ht₂ : t₂ ∈ I) (S : Set V)
    (hS₂ : ∀ σ ∈ K (-t₂), ∀ u ∈ σ, ∀ w ∈ σ, (u ∈ S ↔ w ∈ S))
    (hdisj : ∀ v ∈ (K (-t₁)).vertices, v ∉ S) :
    (PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram R hK 0).map f ≫
        clusterRetractHom R ht₂ (K (-t₂)) S hS₂ = 0 := by
  refine h0_hom_ext (K (-t₁)) R fun v ↦ ?_
  change (clusterRetractHom R ht₂ (K (-t₂)) S hS₂).hom
      (((PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram R hK 0).map f).hom
        (h0Single (K (-t₁)) R v)) = 0
  rw [contravariantDiagram_map_h0Single, clusterRetractHom_apply,
    h0ClusterSum_h0Single_of_notMem (K (-t₂)) R S _ (v := ⟨v.1, _⟩) (hdisj v.1 v.2), map_zero]

/-- Explicit barcode decomposition isomorphism of the degree-`0` contravariant persistence
diagram of `K` into one infinite bar `[b₀, ∞)` and two half-open bars `[b₁, e₁)`, `[b₂, e₂)`
associated with isolated cluster subsets `S₁`, `S₂` merging into `rep₀`. -/
noncomputable def h0ThreeIntervalIso {V : Type u} [dV : DecidableEq V]
    {K : ℝ → PreAbstractSimplicialComplex V}
    (hK : ∀ {δ' δ : ℝ}, δ' ≤ δ → K δ ≤ K δ')
    (R : Type (max u v)) [Ring R]
    {b₀ b₁ e₁ b₂ e₂ : ℝ} (hb₀₁ : b₀ ≤ b₁) (hb₀₂ : b₀ ≤ b₂)
    (rep₀ rep₁ rep₂ : V) (S₁ S₂ : Set V)
    (hb₀_empty : ∀ t : ℝ, t < b₀ → ∀ v : V, ({v} : Finset V) ∉ K (-t))
    (hrep₀_mem : ∀ t : ℝ, b₀ ≤ t → ({rep₀} : Finset V) ∈ K (-t))
    (hrep₁_mem : ∀ t : ℝ, t ∈ Set.Ico b₁ e₁ → ({rep₁} : Finset V) ∈ K (-t))
    (hrep₁_merge : ∀ t : ℝ, e₁ ≤ t → Relation.ReflTransGen (K (-t)).Adj rep₁ rep₀)
    (hrep₂_mem : ∀ t : ℝ, t ∈ Set.Ico b₂ e₂ → ({rep₂} : Finset V) ∈ K (-t))
    (hrep₂_merge : ∀ t : ℝ, e₂ ≤ t → Relation.ReflTransGen (K (-t)).Adj rep₂ rep₀)
    (hrep₀_not_S₁ : rep₀ ∉ S₁) (hrep₀_not_S₂ : rep₀ ∉ S₂)
    (hrep₁_in_S₁ : rep₁ ∈ S₁) (hrep₂_in_S₂ : rep₂ ∈ S₂) (hdisj : Disjoint S₁ S₂)
    (hS₁_closed : ∀ t : ℝ, t ∈ Set.Ico b₁ e₁ →
      ∀ σ ∈ K (-t), ∀ u ∈ σ, ∀ w ∈ σ, (u ∈ S₁ ↔ w ∈ S₁))
    (hS₁_birth : ∀ t : ℝ, t < b₁ → ∀ v ∈ (K (-t)).vertices, v ∉ S₁)
    (hS₂_closed : ∀ t : ℝ, t ∈ Set.Ico b₂ e₂ →
      ∀ σ ∈ K (-t), ∀ u ∈ σ, ∀ w ∈ σ, (u ∈ S₂ ↔ w ∈ S₂))
    (hS₂_birth : ∀ t : ℝ, t < b₂ → ∀ v ∈ (K (-t)).vertices, v ∉ S₂)
    (hconn : ∀ t : ℝ, b₀ ≤ t → ∀ v ∈ (K (-t)).vertices,
      (t ∈ Set.Ico b₁ e₁ → v ∈ S₁ → Relation.ReflTransGen (K (-t)).Adj v rep₁) ∧
      (t ∈ Set.Ico b₂ e₂ → v ∈ S₂ → Relation.ReflTransGen (K (-t)).Adj v rep₂) ∧
      (¬ (t ∈ Set.Ico b₁ e₁ ∧ v ∈ S₁) → ¬ (t ∈ Set.Ico b₂ e₂ ∧ v ∈ S₂) →
        Relation.ReflTransGen (K (-t)).Adj v rep₀)) :
    PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram R hK 0 ≅
      (intervalModule R (Set.Ici b₀) ⊞ intervalModule R (Set.Ico b₁ e₁)) ⊞
        intervalModule R (Set.Ico b₂ e₂) := by
  let instV := PreAbstractSimplicialComplex.wellOrderLinearOrder V
  obtain rfl := Subsingleton.elim dV instV.toDecidableEq
  let _ := instV
  classical
  let F := PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram R hK 0
  let I₀ : Set ℝ := Set.Ici b₀
  let I₁ : Set ℝ := Set.Ico b₁ e₁
  let I₂ : Set ℝ := Set.Ico b₂ e₂
  let M₀ := intervalModule R I₀
  let M₁ := intervalModule R I₁
  let M₂ := intervalModule R I₂
  let hU : ∀ (t : ℝ) σ (_ : σ ∈ K (-t)) u (_ : u ∈ σ) w (_ : w ∈ σ),
      u ∈ (Set.univ : Set V) ↔ w ∈ Set.univ := fun _ _ _ _ _ _ _ ↦ iff_of_true trivial trivial
  let g₀ (t : ℝ) (ht : t ∈ I₀) :
      PreAbstractSimplicialComplex.precomplexHomologyOrderFree R (K (-t)) 0 :=
    h0Single (K (-t)) R ⟨rep₀, hrep₀_mem t ht⟩
  let g₁ (t : ℝ) (ht : t ∈ I₁) :
      PreAbstractSimplicialComplex.precomplexHomologyOrderFree R (K (-t)) 0 :=
    h0Single (K (-t)) R ⟨rep₁, hrep₁_mem t ht⟩ -
      h0Single (K (-t)) R ⟨rep₀, hrep₀_mem t (hb₀₁.trans ht.1)⟩
  let g₂ (t : ℝ) (ht : t ∈ I₂) :
      PreAbstractSimplicialComplex.precomplexHomologyOrderFree R (K (-t)) 0 :=
    h0Single (K (-t)) R ⟨rep₂, hrep₂_mem t ht⟩ -
      h0Single (K (-t)) R ⟨rep₀, hrep₀_mem t (hb₀₂.trans ht.1)⟩
  have hg₀_map {t₁ t₂ : ℝ} (f : t₁ ⟶ t₂) (ht₁ : t₁ ∈ I₀) (ht₂ : t₂ ∈ I₀) :
      (F.map f).hom (g₀ t₁ ht₁) = g₀ t₂ ht₂ :=
    contravariantDiagram_map_h0Single R hK f _
  have hg₁_map {t₁ t₂ : ℝ} (f : t₁ ⟶ t₂) (ht₁ : t₁ ∈ I₁) (ht₂ : t₂ ∈ I₁) :
      (F.map f).hom (g₁ t₁ ht₁) = g₁ t₂ ht₂ := by
    rw [contravariantDiagram_map_hom R hK f]
    dsimp only [g₁]
    rw [map_sub, precomplexHomologyMapOrderFree_inclusion_h0Single,
      precomplexHomologyMapOrderFree_inclusion_h0Single]
  have hg₂_map {t₁ t₂ : ℝ} (f : t₁ ⟶ t₂) (ht₁ : t₁ ∈ I₂) (ht₂ : t₂ ∈ I₂) :
      (F.map f).hom (g₂ t₁ ht₁) = g₂ t₂ ht₂ := by
    rw [contravariantDiagram_map_hom R hK f]
    dsimp only [g₂]
    rw [map_sub, precomplexHomologyMapOrderFree_inclusion_h0Single,
      precomplexHomologyMapOrderFree_inclusion_h0Single]
  let i₀ : M₀ ⟶ F :=
    { app := fun t ↦ if ht : t ∈ I₀ then intervalGenHom R ht (g₀ t ht) else 0
      naturality := fun {t₁ t₂} f ↦ by
        by_cases ht₁ : t₁ ∈ I₀
        · have ht₂ : t₂ ∈ I₀ := le_trans ht₁ f.le
          simp only [ht₁, ht₂, ↓reduceDIte]
          exact intervalGenHom_naturality_mem R hK f ht₁ ht₂ _ _ (hg₀_map f ht₁ ht₂)
        · exact (isZero_intervalModule_obj_of_notMem R ht₁).eq_of_src _ _ }
  let r₀ : F ⟶ M₀ :=
    { app := fun t ↦ if ht : t ∈ I₀ then clusterRetractHom R ht (K (-t)) Set.univ (hU t) else 0
      naturality := fun {t₁ t₂} f ↦ by
        by_cases ht₂ : t₂ ∈ I₀
        · by_cases ht₁ : t₁ ∈ I₀
          · simp only [ht₁, ht₂, ↓reduceDIte]
            exact clusterRetractHom_naturality_mem R hK f ht₁ ht₂ Set.univ (hU t₁) (hU t₂)
          · simp only [ht₁, ht₂, ↓reduceDIte, Limits.zero_comp]
            exact clusterRetractHom_naturality_birth R hK f ht₂ Set.univ (hU t₂)
              fun v hv _ ↦ hb₀_empty t₁ (not_le.mp ht₁) v hv
        · exact (isZero_intervalModule_obj_of_notMem R ht₂).eq_of_tgt _ _ }
  let i₁ : M₁ ⟶ F :=
    { app := fun t ↦ if ht : t ∈ I₁ then intervalGenHom R ht (g₁ t ht) else 0
      naturality := fun {t₁ t₂} f ↦ by
        by_cases ht₁ : t₁ ∈ I₁
        · by_cases ht₂ : t₂ ∈ I₁
          · simp only [ht₁, ht₂, ↓reduceDIte]
            exact intervalGenHom_naturality_mem R hK f ht₁ ht₂ _ _ (hg₁_map f ht₁ ht₂)
          · have he₁ : e₁ ≤ t₂ := by
              by_contra hlt
              exact ht₂ ⟨ht₁.1.trans f.le, not_le.mp hlt⟩
            rw [intervalModule_map_eq_zero_of_notMem_right R f ht₂]
            simp only [ht₁, ↓reduceDIte, Limits.zero_comp]
            refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ ?_
            rw [ModuleCat.hom_zero, LinearMap.zero_apply]
            symm
            change (F.map f).hom ((intervalGenHom R ht₁ (g₁ t₁ ht₁)).hom g) = 0
            rw [contravariantDiagram_map_hom R hK f, intervalGenHom_apply, map_smul]
            dsimp only [g₁]
            rw [map_sub, precomplexHomologyMapOrderFree_inclusion_h0Single,
              precomplexHomologyMapOrderFree_inclusion_h0Single]
            have h1_mem : ({rep₁} : Finset V) ∈ K (-t₂) :=
              PreAbstractSimplicialComplex.vertices_mono (hK (neg_le_neg f.le)) (hrep₁_mem t₁ ht₁)
            have h0_mem : ({rep₀} : Finset V) ∈ K (-t₂) :=
              hrep₀_mem t₂ (hb₀₁.trans (ht₁.1.trans f.le))
            rw [h0Single_eq_of_reflTransGen (K (-t₂)) R h1_mem (hrep₁_merge t₂ he₁) h0_mem,
              sub_self, smul_zero]
            rfl
        · exact (isZero_intervalModule_obj_of_notMem R ht₁).eq_of_src _ _ }
  let r₁ : F ⟶ M₁ :=
    { app := fun t ↦ if ht : t ∈ I₁ then clusterRetractHom R ht (K (-t)) S₁ (hS₁_closed t ht)
        else 0
      naturality := fun {t₁ t₂} f ↦ by
        by_cases ht₂ : t₂ ∈ I₁
        · by_cases ht₁ : t₁ ∈ I₁
          · simp only [ht₁, ht₂, ↓reduceDIte]
            exact clusterRetractHom_naturality_mem R hK f ht₁ ht₂ S₁
              (hS₁_closed t₁ ht₁) (hS₁_closed t₂ ht₂)
          · have hb₁ : t₁ < b₁ := by
              by_contra hge
              exact ht₁ ⟨not_lt.mp hge, lt_of_le_of_lt f.le ht₂.2⟩
            simp only [ht₁, ht₂, ↓reduceDIte, Limits.zero_comp]
            exact clusterRetractHom_naturality_birth R hK f ht₂ S₁ (hS₁_closed t₂ ht₂)
              (hS₁_birth t₁ hb₁)
        · exact (isZero_intervalModule_obj_of_notMem R ht₂).eq_of_tgt _ _ }
  let i₂ : M₂ ⟶ F :=
    { app := fun t ↦ if ht : t ∈ I₂ then intervalGenHom R ht (g₂ t ht) else 0
      naturality := fun {t₁ t₂} f ↦ by
        by_cases ht₁ : t₁ ∈ I₂
        · by_cases ht₂ : t₂ ∈ I₂
          · simp only [ht₁, ht₂, ↓reduceDIte]
            exact intervalGenHom_naturality_mem R hK f ht₁ ht₂ _ _ (hg₂_map f ht₁ ht₂)
          · have he₂ : e₂ ≤ t₂ := by
              by_contra hlt
              exact ht₂ ⟨ht₁.1.trans f.le, not_le.mp hlt⟩
            rw [intervalModule_map_eq_zero_of_notMem_right R f ht₂]
            simp only [ht₁, ↓reduceDIte, Limits.zero_comp]
            refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ ?_
            rw [ModuleCat.hom_zero, LinearMap.zero_apply]
            symm
            change (F.map f).hom ((intervalGenHom R ht₁ (g₂ t₁ ht₁)).hom g) = 0
            rw [contravariantDiagram_map_hom R hK f, intervalGenHom_apply, map_smul]
            dsimp only [g₂]
            rw [map_sub, precomplexHomologyMapOrderFree_inclusion_h0Single,
              precomplexHomologyMapOrderFree_inclusion_h0Single]
            have h2_mem : ({rep₂} : Finset V) ∈ K (-t₂) :=
              PreAbstractSimplicialComplex.vertices_mono (hK (neg_le_neg f.le)) (hrep₂_mem t₁ ht₁)
            have h0_mem : ({rep₀} : Finset V) ∈ K (-t₂) :=
              hrep₀_mem t₂ (hb₀₂.trans (ht₁.1.trans f.le))
            rw [h0Single_eq_of_reflTransGen (K (-t₂)) R h2_mem (hrep₂_merge t₂ he₂) h0_mem,
              sub_self, smul_zero]
            rfl
        · exact (isZero_intervalModule_obj_of_notMem R ht₁).eq_of_src _ _ }
  let r₂ : F ⟶ M₂ :=
    { app := fun t ↦ if ht : t ∈ I₂ then clusterRetractHom R ht (K (-t)) S₂ (hS₂_closed t ht)
        else 0
      naturality := fun {t₁ t₂} f ↦ by
        by_cases ht₂ : t₂ ∈ I₂
        · by_cases ht₁ : t₁ ∈ I₂
          · simp only [ht₁, ht₂, ↓reduceDIte]
            exact clusterRetractHom_naturality_mem R hK f ht₁ ht₂ S₂
              (hS₂_closed t₁ ht₁) (hS₂_closed t₂ ht₂)
          · have hb₂ : t₁ < b₂ := by
              by_contra hge
              exact ht₁ ⟨not_lt.mp hge, lt_of_le_of_lt f.le ht₂.2⟩
            simp only [ht₁, ht₂, ↓reduceDIte, Limits.zero_comp]
            exact clusterRetractHom_naturality_birth R hK f ht₂ S₂ (hS₂_closed t₂ ht₂)
              (hS₂_birth t₁ hb₂)
        · exact (isZero_intervalModule_obj_of_notMem R ht₂).eq_of_tgt _ _ }
  have hi00 : i₀ ≫ r₀ = 𝟙 M₀ := by
    ext t : 2
    by_cases ht : t ∈ I₀
    · simp only [NatTrans.comp_app, NatTrans.id_app, i₀, r₀, ht, ↓reduceDIte]
      exact intervalGenHom_comp_clusterRetractHom_of_eq_one R ht (K (-t)) Set.univ (hU t)
        (h0ClusterSum_univ_h0Single (K (-t)) R _)
    · exact (isZero_intervalModule_obj_of_notMem R ht).eq_of_src _ _
  have hi11 : i₁ ≫ r₁ = 𝟙 M₁ := by
    ext t : 2
    by_cases ht : t ∈ I₁
    · simp only [NatTrans.comp_app, NatTrans.id_app, i₁, r₁, ht, ↓reduceDIte]
      refine intervalGenHom_comp_clusterRetractHom_of_eq_one R ht (K (-t)) S₁ (hS₁_closed t ht) ?_
      dsimp only [g₁]
      rw [map_sub, h0ClusterSum_h0Single_of_mem _ R S₁ _ hrep₁_in_S₁,
        h0ClusterSum_h0Single_of_notMem _ R S₁ _ hrep₀_not_S₁, sub_zero]
    · exact (isZero_intervalModule_obj_of_notMem R ht).eq_of_src _ _
  have hi01 : i₀ ≫ r₁ = 0 := by
    ext t : 2
    by_cases ht : t ∈ I₁
    · have ht₀ : t ∈ I₀ := hb₀₁.trans ht.1
      simp only [NatTrans.comp_app, NatTrans.app_zero, i₀, r₁, ht, ht₀, ↓reduceDIte]
      exact intervalGenHom_comp_clusterRetractHom_of_eq_zero R ht₀ ht (K (-t)) S₁ (hS₁_closed t ht)
        (h0ClusterSum_h0Single_of_notMem _ R S₁ _ (v := ⟨rep₀, hrep₀_mem t ht₀⟩) hrep₀_not_S₁)
    · exact (isZero_intervalModule_obj_of_notMem R ht).eq_of_tgt _ _
  have hi10 : i₁ ≫ r₀ = 0 := by
    ext t : 2
    by_cases ht : t ∈ I₁
    · have ht₀ : t ∈ I₀ := hb₀₁.trans ht.1
      simp only [NatTrans.comp_app, NatTrans.app_zero, i₁, r₀, ht, ht₀, ↓reduceDIte]
      refine intervalGenHom_comp_clusterRetractHom_of_eq_zero R ht ht₀ (K (-t)) Set.univ
        (hU t) ?_
      dsimp only [g₁]
      rw [map_sub, h0ClusterSum_univ_h0Single, h0ClusterSum_univ_h0Single, sub_self]
    · exact (isZero_intervalModule_obj_of_notMem R ht).eq_of_src _ _
  have hi22 : i₂ ≫ r₂ = 𝟙 M₂ := by
    ext t : 2
    by_cases ht : t ∈ I₂
    · simp only [NatTrans.comp_app, NatTrans.id_app, i₂, r₂, ht, ↓reduceDIte]
      refine intervalGenHom_comp_clusterRetractHom_of_eq_one R ht (K (-t)) S₂ (hS₂_closed t ht) ?_
      dsimp only [g₂]
      rw [map_sub, h0ClusterSum_h0Single_of_mem _ R S₂ _ hrep₂_in_S₂,
        h0ClusterSum_h0Single_of_notMem _ R S₂ _ hrep₀_not_S₂, sub_zero]
    · exact (isZero_intervalModule_obj_of_notMem R ht).eq_of_src _ _
  let i₀₁ : M₀ ⊞ M₁ ⟶ F := Limits.biprod.desc i₀ i₁
  let r₀₁ : F ⟶ M₀ ⊞ M₁ := Limits.biprod.lift r₀ r₁
  have hret01 : i₀₁ ≫ r₀₁ = 𝟙 (M₀ ⊞ M₁) := by
    refine Limits.biprod.hom_ext' _ _ (Limits.biprod.hom_ext _ _ ?_ ?_)
      (Limits.biprod.hom_ext _ _ ?_ ?_)
    · simp [i₀₁, r₀₁, hi00]
    · simp [i₀₁, r₀₁, hi01]
    · simp [i₀₁, r₀₁, hi10]
    · simp [i₀₁, r₀₁, hi11]
  have hsum : r₀₁ ≫ i₀₁ + r₂ ≫ i₂ = 𝟙 F := by
    have hcomp01 : r₀₁ ≫ i₀₁ = r₀ ≫ i₀ + r₁ ≫ i₁ := by
      simp [r₀₁, i₀₁]
    rw [hcomp01]
    ext t : 2
    let f₀ : PreAbstractSimplicialComplex.precomplexHomologyOrderFree R (K (-t)) 0 ⟶
        PreAbstractSimplicialComplex.precomplexHomologyOrderFree R (K (-t)) 0 :=
      r₀.app t ≫ i₀.app t
    let f₁ : PreAbstractSimplicialComplex.precomplexHomologyOrderFree R (K (-t)) 0 ⟶
        PreAbstractSimplicialComplex.precomplexHomologyOrderFree R (K (-t)) 0 :=
      r₁.app t ≫ i₁.app t
    let f₂ : PreAbstractSimplicialComplex.precomplexHomologyOrderFree R (K (-t)) 0 ⟶
        PreAbstractSimplicialComplex.precomplexHomologyOrderFree R (K (-t)) 0 :=
      r₂.app t ≫ i₂.app t
    change f₀ + f₁ + f₂ =
      𝟙 (PreAbstractSimplicialComplex.precomplexHomologyOrderFree R (K (-t)) 0)
    refine h0_hom_ext (K (-t)) R fun v ↦ ?_
    rw [ModuleCat.hom_add, ModuleCat.hom_add, LinearMap.add_apply, LinearMap.add_apply,
      ModuleCat.hom_id, LinearMap.id_apply]
    by_cases ht₀ : t ∈ I₀
    · have ht0_val : f₀.hom (h0Single (K (-t)) R v) = g₀ t ht₀ := by
        have happly : f₀.hom (h0Single (K (-t)) R v) =
            (clusterRetractHom R ht₀ (K (-t)) Set.univ (hU t) ≫
              intervalGenHom R ht₀ (g₀ t ht₀)).hom (h0Single (K (-t)) R v) := by
          change (i₀.app t).hom ((r₀.app t).hom (h0Single (K (-t)) R v)) =
            (intervalGenHom R ht₀ (g₀ t ht₀)).hom
              ((clusterRetractHom R ht₀ (K (-t)) Set.univ (hU t)).hom (h0Single (K (-t)) R v))
          simp only [i₀, r₀, ht₀, ↓reduceDIte]; rfl
        rw [happly, clusterRetract_comp_intervalGen_apply, h0ClusterSum_univ_h0Single, one_smul]
      have ht1_val : f₁.hom (h0Single (K (-t)) R v) =
          if ht₁ : t ∈ I₁ then if v.1 ∈ S₁ then g₁ t ht₁ else 0 else 0 := by
        by_cases ht₁ : t ∈ I₁
        · have happly : f₁.hom (h0Single (K (-t)) R v) =
              (clusterRetractHom R ht₁ (K (-t)) S₁ (hS₁_closed t ht₁) ≫
                intervalGenHom R ht₁ (g₁ t ht₁)).hom (h0Single (K (-t)) R v) := by
            change (i₁.app t).hom ((r₁.app t).hom (h0Single (K (-t)) R v)) =
              (intervalGenHom R ht₁ (g₁ t ht₁)).hom
                ((clusterRetractHom R ht₁ (K (-t)) S₁ (hS₁_closed t ht₁)).hom
                  (h0Single (K (-t)) R v))
            simp only [i₁, r₁, ht₁, ↓reduceDIte]; rfl
          rw [happly, clusterRetract_comp_intervalGen_apply, dite_eq_left ht₁]
          by_cases hv : v.1 ∈ S₁
          · rw [ite_eq_left hv, h0ClusterSum_h0Single_of_mem _ R S₁ _ hv, one_smul]
          · rw [ite_eq_right hv, h0ClusterSum_h0Single_of_notMem _ R S₁ _ hv, zero_smul]
        · have happly : f₁.hom (h0Single (K (-t)) R v) = 0 := by
            change (i₁.app t).hom ((r₁.app t).hom (h0Single (K (-t)) R v)) = 0
            simp only [i₁, ht₁, ↓reduceDIte, ModuleCat.hom_zero, LinearMap.zero_apply]
          rw [happly, dite_eq_right ht₁]
      have ht2_val : f₂.hom (h0Single (K (-t)) R v) =
          if ht₂ : t ∈ I₂ then if v.1 ∈ S₂ then g₂ t ht₂ else 0 else 0 := by
        by_cases ht₂ : t ∈ I₂
        · have happly : f₂.hom (h0Single (K (-t)) R v) =
              (clusterRetractHom R ht₂ (K (-t)) S₂ (hS₂_closed t ht₂) ≫
                intervalGenHom R ht₂ (g₂ t ht₂)).hom (h0Single (K (-t)) R v) := by
            change (i₂.app t).hom ((r₂.app t).hom (h0Single (K (-t)) R v)) =
              (intervalGenHom R ht₂ (g₂ t ht₂)).hom
                ((clusterRetractHom R ht₂ (K (-t)) S₂ (hS₂_closed t ht₂)).hom
                  (h0Single (K (-t)) R v))
            simp only [i₂, r₂, ht₂, ↓reduceDIte]; rfl
          rw [happly, clusterRetract_comp_intervalGen_apply, dite_eq_left ht₂]
          by_cases hv : v.1 ∈ S₂
          · rw [ite_eq_left hv, h0ClusterSum_h0Single_of_mem _ R S₂ _ hv, one_smul]
          · rw [ite_eq_right hv, h0ClusterSum_h0Single_of_notMem _ R S₂ _ hv, zero_smul]
        · have happly : f₂.hom (h0Single (K (-t)) R v) = 0 := by
            change (i₂.app t).hom ((r₂.app t).hom (h0Single (K (-t)) R v)) = 0
            simp only [i₂, ht₂, ↓reduceDIte, ModuleCat.hom_zero, LinearMap.zero_apply]
          rw [happly, dite_eq_right ht₂]
      rw [ht0_val, ht1_val, ht2_val]
      have hc := hconn t ht₀ v.1 v.2
      by_cases h1 : t ∈ I₁ ∧ v.1 ∈ S₁
      · have hv₂ : v.1 ∉ S₂ := Set.disjoint_left.mp hdisj h1.2
        rw [dite_eq_left h1.1, ite_eq_left h1.2]
        have ht2z : (if ht₂ : t ∈ I₂ then if v.1 ∈ S₂ then g₂ t ht₂ else 0 else 0) = 0 := by
          split_ifs <;> simp_all
        rw [ht2z, add_zero]
        have hg0_eq : g₀ t ht₀ = h0Single (K (-t)) R ⟨rep₀, hrep₀_mem t (hb₀₁.trans h1.1.1)⟩ := rfl
        rw [hg0_eq]
        dsimp only [g₁]
        rw [add_sub_cancel]
        exact (h0Single_eq_of_reflTransGen (K (-t)) R v.2 (hc.1 h1.1 h1.2)
          (hrep₁_mem t h1.1)).symm
      · by_cases h2 : t ∈ I₂ ∧ v.1 ∈ S₂
        · have ht1z : (if ht₁ : t ∈ I₁ then if v.1 ∈ S₁ then g₁ t ht₁ else 0 else 0) = 0 := by
            split_ifs with ht₁ hv₁
            · exact False.elim (h1 ⟨ht₁, hv₁⟩)
            · rfl
            · rfl
          rw [ht1z, add_zero, dite_eq_left h2.1, ite_eq_left h2.2]
          have hg0_eq :
              g₀ t ht₀ = h0Single (K (-t)) R ⟨rep₀, hrep₀_mem t (hb₀₂.trans h2.1.1)⟩ := rfl
          rw [hg0_eq]
          dsimp only [g₂]
          rw [add_sub_cancel]
          exact (h0Single_eq_of_reflTransGen (K (-t)) R v.2 (hc.2.1 h2.1 h2.2)
            (hrep₂_mem t h2.1)).symm
        · have ht1z : (if ht₁ : t ∈ I₁ then if v.1 ∈ S₁ then g₁ t ht₁ else 0 else 0) = 0 := by
            split_ifs with ht₁ hv₁ <;> [exact False.elim (h1 ⟨ht₁, hv₁⟩); rfl; rfl]
          have ht2z : (if ht₂ : t ∈ I₂ then if v.1 ∈ S₂ then g₂ t ht₂ else 0 else 0) = 0 := by
            split_ifs with ht₂ hv₂ <;> [exact False.elim (h2 ⟨ht₂, hv₂⟩); rfl; rfl]
          rw [ht1z, ht2z, add_zero, add_zero]
          exact (h0Single_eq_of_reflTransGen (K (-t)) R v.2 (hc.2.2 h1 h2)
            (hrep₀_mem t ht₀)).symm
    · exact False.elim (hb₀_empty t (not_le.mp ht₀) v.1 v.2)
  exact TauCeti.isoBiprodOfRetracts i₀₁ r₀₁ i₂ r₂ hret01 hi22 hsum

end H0BarcodeInfrastructure

end Papers.arxiv_2412_02020
