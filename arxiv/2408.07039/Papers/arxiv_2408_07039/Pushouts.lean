module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Abbadini, Dirk Hofmann,
   "Barr-coexactness for metric compact Hausdorff spaces", arXiv:2408.07039,
   https://arxiv.org/abs/2408.07039, DOI: https://doi.org/10.70930/tac/9suljz7r. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07039.Defs
public import Papers.arxiv_2408_07039.CategoryStructure
public import Papers.arxiv_2408_07039.QuotientSubmetric
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Pushouts Along Embeddings in `MetCHSep`

This module formalizes the pushout results in Section 4 of Abbadini–Hofmann
(*Barr-coexactness for metric compact Hausdorff spaces*, arXiv:2408.07039) under standard Lean
axioms:

* Proposition 4.1 (`p:itisametric`): explicit description of the pushout of `f : A ⟶ B` along an
  embedding `i : A ⟶ X` as the separation-reflection quotient `pushoutObj i hi f` of
  `MetCHSep.coprodObj B X` with respect to the continuous submetric `pushoutSubmetric i hi f`
  (`isPushout_pushoutObj`).
* Corollary 4.2 (`c:pushout-of-emb-is-emb`): pushouts of embeddings along arbitrary morphisms in
  `MetCHSep` are embeddings (`isEmbedding_pushoutInl`, `isEmbedding_of_isPushout`,
  `isEmbedding_of_isPushout_right`).
* Corollary 4.3 (`l:pushout-mono`): explicit distance formulas in a pushout of two embeddings
  (`isPushout_emb_dist_left`, `isPushout_emb_dist_right`, `isPushout_emb_dist_left_right`,
  `isPushout_emb_dist_right_left`).
* Lemma 4.4 (`l:pushout-of-emb-is-pullback`): every pushout square of embeddings in `MetCHSep` is
  also a pullback square (`isPullback_of_isPushout_embeddings`).
-/

public section

namespace Papers.arxiv_2408_07039

open CategoryTheory CategoryTheory.Limits Topology Set
open scoped ENNReal

universe u

/-! ### Private helper lemmas for `ℝ≥0∞` infima, embeddings, and isomorphisms -/

private theorem injective_of_isEmbedding {X Y : MetCHSep.{u}} {f : X ⟶ Y}
    (hf : MetCHSep.IsEmbedding f) : Function.Injective f := fun x y h =>
  X.separated x y
    (by rw [← MetCHSep.isEmbedding_iff_dist_eq.mp hf x y, h, Y.dist_self])
    (by rw [← MetCHSep.isEmbedding_iff_dist_eq.mp hf y x, h, Y.dist_self])

private theorem dist_eq_of_isIso {X Y : MetCHSep.{u}} (e : X ≅ Y) (x y : X) :
    Y.dist (e.hom x) (e.hom y) = X.dist x y := by
  refine le_antisymm (e.hom.dist_le x y) ?_
  have hinv := e.inv.dist_le (e.hom x) (e.hom y)
  have hx : e.inv (e.hom x) = x := by
    have h := congrArg (fun k : X ⟶ X => k x) e.hom_inv_id
    simp only [MetCHSep.comp_apply, MetCHSep.id_apply] at h
    exact h
  have hy : e.inv (e.hom y) = y := by
    have h := congrArg (fun k : X ⟶ X => k y) e.hom_inv_id
    simp only [MetCHSep.comp_apply, MetCHSep.id_apply] at h
    exact h
  rwa [hx, hy] at hinv

private theorem le_iInf_add_iInf {α β : Type*}
    {g : α → ℝ≥0∞} {h : β → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : ∀ a b, c ≤ g a + h b) : c ≤ (⨅ a, g a) + (⨅ b, h b) := by
  rw [ENNReal.iInf_add]
  refine le_iInf fun a => ?_
  rw [ENNReal.add_iInf]
  exact le_iInf fun b => hc a b

private theorem le_iInf₂_add_iInf {α β γ : Type*}
    {g : α → β → ℝ≥0∞} {h : γ → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : ∀ a b d, c ≤ g a b + h d) : c ≤ (⨅ a, ⨅ b, g a b) + (⨅ d, h d) := by
  rw [ENNReal.iInf_add]
  refine le_iInf fun a => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun b => ?_
  rw [ENNReal.add_iInf]
  exact le_iInf fun d => hc a b d

private theorem le_iInf_add_iInf₂ {α β γ : Type*}
    {g : α → ℝ≥0∞} {h : β → γ → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : ∀ a b d, c ≤ g a + h b d) : c ≤ (⨅ a, g a) + (⨅ b, ⨅ d, h b d) := by
  rw [ENNReal.iInf_add]
  refine le_iInf fun a => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun b => ?_
  rw [ENNReal.add_iInf]
  exact le_iInf fun d => hc a b d

private theorem le_iInf₂_add_iInf₂ {α β γ δ : Type*}
    {g : α → β → ℝ≥0∞} {h : γ → δ → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : ∀ a b d e, c ≤ g a b + h d e) :
    c ≤ (⨅ a, ⨅ b, g a b) + (⨅ d, ⨅ e, h d e) := by
  rw [ENNReal.iInf_add]
  refine le_iInf fun a => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun b => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun d => ?_
  rw [ENNReal.add_iInf]
  exact le_iInf fun e => hc a b d e

/-! ### Proposition 4.1 (`p:itisametric`): Continuous submetric for a pushout along an embedding -/

/-- The candidate distance function on `MetCHSep.coprodObj B X` defining the pushout of
`f : A ⟶ B` along an embedding `i : A ⟶ X` (Proposition 4.1). -/
noncomputable def pushoutDist {A X B : MetCHSep.{u}} (i : A ⟶ X) (f : A ⟶ B) :
    MetCHSep.coprodObj B X → MetCHSep.coprodObj B X → ℝ≥0∞
  | Sum.inl b, Sum.inl b' => B.dist b b'
  | Sum.inr x, Sum.inr x' =>
      min (X.dist x x')
        (⨅ a : A, ⨅ a' : A, (X.dist x (i a) + B.dist (f a) (f a') + X.dist (i a') x'))
  | Sum.inl b, Sum.inr x => ⨅ a : A, (B.dist b (f a) + X.dist (i a) x)
  | Sum.inr x, Sum.inl b => ⨅ a : A, (X.dist x (i a) + B.dist (f a) b)

/-- Evaluation of `pushoutDist` on `(Sum.inl b, Sum.inl b')`. -/
@[simp]
theorem pushoutDist_inl_inl {A X B : MetCHSep.{u}} (i : A ⟶ X) (f : A ⟶ B) (b b' : B) :
    pushoutDist i f (Sum.inl b) (Sum.inl b') = B.dist b b' := by rfl

/-- Evaluation of `pushoutDist` on `(Sum.inr x, Sum.inr x')`. -/
@[simp]
theorem pushoutDist_inr_inr {A X B : MetCHSep.{u}} (i : A ⟶ X) (f : A ⟶ B) (x x' : X) :
    pushoutDist i f (Sum.inr x) (Sum.inr x') =
      min (X.dist x x')
        (⨅ a : A, ⨅ a' : A, (X.dist x (i a) + B.dist (f a) (f a') + X.dist (i a') x')) := by
  rfl

/-- Evaluation of `pushoutDist` on `(Sum.inl b, Sum.inr x)`. -/
@[simp]
theorem pushoutDist_inl_inr {A X B : MetCHSep.{u}} (i : A ⟶ X) (f : A ⟶ B) (b : B) (x : X) :
    pushoutDist i f (Sum.inl b) (Sum.inr x) = ⨅ a : A, (B.dist b (f a) + X.dist (i a) x) := by
  rfl

/-- Evaluation of `pushoutDist` on `(Sum.inr x, Sum.inl b)`. -/
@[simp]
theorem pushoutDist_inr_inl {A X B : MetCHSep.{u}} (i : A ⟶ X) (f : A ⟶ B) (x : X) (b : B) :
    pushoutDist i f (Sum.inr x) (Sum.inl b) = ⨅ a : A, (X.dist x (i a) + B.dist (f a) b) := by
  rfl

private theorem lowerSemicontinuous_pushoutDist_inl_inr {A X B : MetCHSep.{u}}
    (i : A ⟶ X) (f : A ⟶ B) :
    LowerSemicontinuous (fun p : B × X => pushoutDist i f (Sum.inl p.1) (Sum.inr p.2)) := by
  refine lowerSemicontinuous_iInf_compact (A := A) (Y := B × X) ?_
  refine lowerSemicontinuous_add_ennreal ?_ ?_
  · exact B.lowerSemicontinuous_dist.comp
      ((continuous_fst.comp continuous_snd).prodMk (f.continuous.comp continuous_fst))
  · exact X.lowerSemicontinuous_dist.comp
      ((i.continuous.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))

private theorem lowerSemicontinuous_pushoutDist_inr_inl {A X B : MetCHSep.{u}}
    (i : A ⟶ X) (f : A ⟶ B) :
    LowerSemicontinuous (fun p : X × B => pushoutDist i f (Sum.inr p.1) (Sum.inl p.2)) := by
  refine lowerSemicontinuous_iInf_compact (A := A) (Y := X × B) ?_
  refine lowerSemicontinuous_add_ennreal ?_ ?_
  · exact X.lowerSemicontinuous_dist.comp
      ((continuous_fst.comp continuous_snd).prodMk (i.continuous.comp continuous_fst))
  · exact B.lowerSemicontinuous_dist.comp
      ((f.continuous.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))

private theorem lowerSemicontinuous_pushoutDist_inr_inr {A X B : MetCHSep.{u}}
    (i : A ⟶ X) (f : A ⟶ B) :
    LowerSemicontinuous (fun p : X × X => pushoutDist i f (Sum.inr p.1) (Sum.inr p.2)) := by
  have hfun : (fun p : X × X => pushoutDist i f (Sum.inr p.1) (Sum.inr p.2)) =
      fun p : X × X => min (X.dist p.1 p.2)
        (⨅ aa : A × A, (X.dist p.1 (i aa.1) + B.dist (f aa.1) (f aa.2) + X.dist (i aa.2) p.2)) := by
    funext p
    simp only [pushoutDist_inr_inr, iInf_prod]
  rw [hfun]
  have hinf : LowerSemicontinuous (fun p : X × X =>
      ⨅ aa : A × A, (X.dist p.1 (i aa.1) + B.dist (f aa.1) (f aa.2) + X.dist (i aa.2) p.2)) := by
    refine lowerSemicontinuous_iInf_compact (A := A × A) (Y := X × X) ?_
    refine lowerSemicontinuous_add_ennreal (lowerSemicontinuous_add_ennreal ?_ ?_) ?_
    · exact X.lowerSemicontinuous_dist.comp
        ((continuous_fst.comp continuous_snd).prodMk
          (i.continuous.comp (continuous_fst.comp continuous_fst)))
    · exact B.lowerSemicontinuous_dist.comp
        ((f.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
          (f.continuous.comp (continuous_snd.comp continuous_fst)))
    · exact X.lowerSemicontinuous_dist.comp
        ((i.continuous.comp (continuous_snd.comp continuous_fst)).prodMk
          (continuous_snd.comp continuous_snd))
  rw [lowerSemicontinuous_iff_isClosed_sublevel]
  intro u
  have heq : {p : X × X | min (X.dist p.1 p.2)
      (⨅ aa : A × A, (X.dist p.1 (i aa.1) + B.dist (f aa.1) (f aa.2) +
        X.dist (i aa.2) p.2)) ≤ u} =
      {p : X × X | X.dist p.1 p.2 ≤ u} ∪
      {p : X × X | (⨅ aa : A × A, (X.dist p.1 (i aa.1) + B.dist (f aa.1) (f aa.2) +
        X.dist (i aa.2) p.2)) ≤ u} := by
    ext p
    simp [min_le_iff]
  rw [heq]
  exact (X.isClosed_dist_le u).union (lowerSemicontinuous_iff_isClosed_sublevel.mp hinf u)

private theorem continuous_pushoutDist {A X B : MetCHSep.{u}} (i : A ⟶ X) (f : A ⟶ B) :
    Continuous (fun p : MetCHSep.coprodObj B X × MetCHSep.coprodObj B X =>
      WithUpper.toUpper (pushoutDist i f p.1 p.2)) := by
  rw [continuous_toUpper_iff_isClosed_sublevel]
  intro v
  have h₁₁ : IsClosed ((Prod.map Sum.inl Sum.inl : B × B → (B ⊕ X) × (B ⊕ X)) ''
      {p : B × B | B.dist p.1 p.2 ≤ v}) :=
    ((B.isClosed_dist_le v).isCompact.image (continuous_inl.prodMap continuous_inl)).isClosed
  have h₂₂ : IsClosed ((Prod.map Sum.inr Sum.inr : X × X → (B ⊕ X) × (B ⊕ X)) ''
      {p : X × X | pushoutDist i f (Sum.inr p.1) (Sum.inr p.2) ≤ v}) :=
    (((lowerSemicontinuous_iff_isClosed_sublevel.mp
      (lowerSemicontinuous_pushoutDist_inr_inr i f) v).isCompact).image
      (continuous_inr.prodMap continuous_inr)).isClosed
  have h₁₂ : IsClosed ((Prod.map Sum.inl Sum.inr : B × X → (B ⊕ X) × (B ⊕ X)) ''
      {p : B × X | pushoutDist i f (Sum.inl p.1) (Sum.inr p.2) ≤ v}) :=
    (((lowerSemicontinuous_iff_isClosed_sublevel.mp
      (lowerSemicontinuous_pushoutDist_inl_inr i f) v).isCompact).image
      (continuous_inl.prodMap continuous_inr)).isClosed
  have h₂₁ : IsClosed ((Prod.map Sum.inr Sum.inl : X × B → (B ⊕ X) × (B ⊕ X)) ''
      {p : X × B | pushoutDist i f (Sum.inr p.1) (Sum.inl p.2) ≤ v}) :=
    (((lowerSemicontinuous_iff_isClosed_sublevel.mp
      (lowerSemicontinuous_pushoutDist_inr_inl i f) v).isCompact).image
      (continuous_inr.prodMap continuous_inl)).isClosed
  have heq : {p : (B ⊕ X) × (B ⊕ X) | pushoutDist i f p.1 p.2 ≤ v} =
      ((Prod.map Sum.inl Sum.inl '' {p : B × B | B.dist p.1 p.2 ≤ v}) ∪
       (Prod.map Sum.inr Sum.inr ''
         {p : X × X | pushoutDist i f (Sum.inr p.1) (Sum.inr p.2) ≤ v})) ∪
      ((Prod.map Sum.inl Sum.inr ''
         {p : B × X | pushoutDist i f (Sum.inl p.1) (Sum.inr p.2) ≤ v}) ∪
       (Prod.map Sum.inr Sum.inl ''
         {p : X × B | pushoutDist i f (Sum.inr p.1) (Sum.inl p.2) ≤ v})) := by
    ext ⟨z₁, z₂⟩
    cases z₁ <;> cases z₂ <;> simp
  change IsClosed {p : (B ⊕ X) × (B ⊕ X) | pushoutDist i f p.1 p.2 ≤ v}
  rw [heq]
  exact (h₁₁.union h₂₂).union (h₁₂.union h₂₁)

private theorem pushoutDist_triangle_inr_inr_inr {A X B : MetCHSep.{u}}
    (i : A ⟶ X) (f : A ⟶ B)
    (hfi : ∀ a₁ a₂ : A, B.dist (f a₁) (f a₂) ≤ X.dist (i a₁) (i a₂)) (x x' x'' : X) :
    pushoutDist i f (Sum.inr x) (Sum.inr x'') ≤
      pushoutDist i f (Sum.inr x) (Sum.inr x') + pushoutDist i f (Sum.inr x') (Sum.inr x'') := by
  simp only [pushoutDist_inr_inr]
  set p₁ := ⨅ a : A, ⨅ a' : A, (X.dist x (i a) + B.dist (f a) (f a') + X.dist (i a') x')
  set p₂ := ⨅ a : A, ⨅ a' : A, (X.dist x' (i a) + B.dist (f a) (f a') + X.dist (i a') x'')
  rcases le_total (X.dist x x') p₁ with h₁ | h₁ <;>
    rcases le_total (X.dist x' x'') p₂ with h₂ | h₂
  · rw [min_eq_left h₁, min_eq_left h₂]
    exact (min_le_left _ _).trans (X.dist_triangle x x' x'')
  · rw [min_eq_left h₁, min_eq_right h₂]
    refine (min_le_right _ _).trans ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun a₁ => ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun a₁' => (iInf₂_le a₁ a₁').trans ?_
    calc X.dist x (i a₁) + B.dist (f a₁) (f a₁') + X.dist (i a₁') x''
        ≤ (X.dist x x' + X.dist x' (i a₁)) + B.dist (f a₁) (f a₁') + X.dist (i a₁') x'' := by
          gcongr; exact X.dist_triangle x x' (i a₁)
      _ = X.dist x x' + (X.dist x' (i a₁) + B.dist (f a₁) (f a₁') + X.dist (i a₁') x'') := by
          simp only [add_assoc]
  · rw [min_eq_right h₁, min_eq_left h₂]
    refine (min_le_right _ _).trans ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun a₀ => ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun a₀' => (iInf₂_le a₀ a₀').trans ?_
    calc X.dist x (i a₀) + B.dist (f a₀) (f a₀') + X.dist (i a₀') x''
        ≤ X.dist x (i a₀) + B.dist (f a₀) (f a₀') + (X.dist (i a₀') x' + X.dist x' x'') := by
          gcongr; exact X.dist_triangle (i a₀') x' x''
      _ = X.dist x (i a₀) + B.dist (f a₀) (f a₀') + X.dist (i a₀') x' + X.dist x' x'' := by
          simp only [add_assoc]
  · rw [min_eq_right h₁, min_eq_right h₂]
    refine (min_le_right _ _).trans ?_
    refine le_iInf₂_add_iInf₂ fun a₀ a₀' a₁ a₁' => (iInf₂_le a₀ a₁').trans ?_
    have hB : B.dist (f a₀) (f a₁') ≤
        B.dist (f a₀) (f a₀') + (X.dist (i a₀') x' + X.dist x' (i a₁)) +
          B.dist (f a₁) (f a₁') :=
      calc B.dist (f a₀) (f a₁')
          ≤ B.dist (f a₀) (f a₁) + B.dist (f a₁) (f a₁') := B.dist_triangle _ _ _
        _ ≤ B.dist (f a₀) (f a₀') + B.dist (f a₀') (f a₁) + B.dist (f a₁) (f a₁') := by
            gcongr; exact B.dist_triangle _ _ _
        _ ≤ B.dist (f a₀) (f a₀') + (X.dist (i a₀') x' + X.dist x' (i a₁)) +
              B.dist (f a₁) (f a₁') := by
            gcongr; exact (hfi a₀' a₁).trans (X.dist_triangle (i a₀') x' (i a₁))
    calc X.dist x (i a₀) + B.dist (f a₀) (f a₁') + X.dist (i a₁') x''
        ≤ X.dist x (i a₀) + (B.dist (f a₀) (f a₀') + (X.dist (i a₀') x' + X.dist x' (i a₁)) +
            B.dist (f a₁) (f a₁')) + X.dist (i a₁') x'' := by gcongr
      _ = (X.dist x (i a₀) + B.dist (f a₀) (f a₀') + X.dist (i a₀') x') +
            (X.dist x' (i a₁) + B.dist (f a₁) (f a₁') + X.dist (i a₁') x'') := by
          simp only [add_assoc]

private theorem pushoutDist_triangle_inr_inr_inl {A X B : MetCHSep.{u}}
    (i : A ⟶ X) (f : A ⟶ B)
    (hfi : ∀ a₁ a₂ : A, B.dist (f a₁) (f a₂) ≤ X.dist (i a₁) (i a₂)) (x x' : X) (b : B) :
    pushoutDist i f (Sum.inr x) (Sum.inl b) ≤
      pushoutDist i f (Sum.inr x) (Sum.inr x') + pushoutDist i f (Sum.inr x') (Sum.inl b) := by
  simp only [pushoutDist_inr_inl, pushoutDist_inr_inr]
  set p := ⨅ a : A, ⨅ a' : A, (X.dist x (i a) + B.dist (f a) (f a') + X.dist (i a') x')
  rcases le_total (X.dist x x') p with h | h
  · rw [min_eq_left h, ENNReal.add_iInf]
    refine le_iInf fun a₁ => (iInf_le _ a₁).trans ?_
    calc X.dist x (i a₁) + B.dist (f a₁) b
        ≤ (X.dist x x' + X.dist x' (i a₁)) + B.dist (f a₁) b := by
          gcongr; exact X.dist_triangle x x' (i a₁)
      _ = X.dist x x' + (X.dist x' (i a₁) + B.dist (f a₁) b) := by simp only [add_assoc]
  · rw [min_eq_right h]
    refine le_iInf₂_add_iInf fun a₀ a₀' a₁ => (iInf_le _ a₀).trans ?_
    have hB : B.dist (f a₀) b ≤
        B.dist (f a₀) (f a₀') + (X.dist (i a₀') x' + X.dist x' (i a₁)) + B.dist (f a₁) b :=
      calc B.dist (f a₀) b
          ≤ B.dist (f a₀) (f a₁) + B.dist (f a₁) b := B.dist_triangle _ _ _
        _ ≤ B.dist (f a₀) (f a₀') + B.dist (f a₀') (f a₁) + B.dist (f a₁) b := by
            gcongr; exact B.dist_triangle _ _ _
        _ ≤ B.dist (f a₀) (f a₀') + (X.dist (i a₀') x' + X.dist x' (i a₁)) + B.dist (f a₁) b := by
            gcongr; exact (hfi a₀' a₁).trans (X.dist_triangle (i a₀') x' (i a₁))
    calc X.dist x (i a₀) + B.dist (f a₀) b
        ≤ X.dist x (i a₀) + (B.dist (f a₀) (f a₀') + (X.dist (i a₀') x' + X.dist x' (i a₁)) +
            B.dist (f a₁) b) := by gcongr
      _ = (X.dist x (i a₀) + B.dist (f a₀) (f a₀') + X.dist (i a₀') x') +
            (X.dist x' (i a₁) + B.dist (f a₁) b) := by simp only [add_assoc]

private theorem pushoutDist_triangle_inl_inr_inr {A X B : MetCHSep.{u}}
    (i : A ⟶ X) (f : A ⟶ B)
    (hfi : ∀ a₁ a₂ : A, B.dist (f a₁) (f a₂) ≤ X.dist (i a₁) (i a₂)) (b : B) (x' x : X) :
    pushoutDist i f (Sum.inl b) (Sum.inr x) ≤
      pushoutDist i f (Sum.inl b) (Sum.inr x') + pushoutDist i f (Sum.inr x') (Sum.inr x) := by
  simp only [pushoutDist_inl_inr, pushoutDist_inr_inr]
  set p := ⨅ a : A, ⨅ a' : A, (X.dist x' (i a) + B.dist (f a) (f a') + X.dist (i a') x)
  rcases le_total (X.dist x' x) p with h | h
  · rw [min_eq_left h, ENNReal.iInf_add]
    refine le_iInf fun a₀ => (iInf_le _ a₀).trans ?_
    calc B.dist b (f a₀) + X.dist (i a₀) x
        ≤ B.dist b (f a₀) + (X.dist (i a₀) x' + X.dist x' x) := by
          gcongr; exact X.dist_triangle (i a₀) x' x
      _ = B.dist b (f a₀) + X.dist (i a₀) x' + X.dist x' x := by simp only [add_assoc]
  · rw [min_eq_right h]
    refine le_iInf_add_iInf₂ fun a₀ a₁ a₁' => (iInf_le _ a₁').trans ?_
    have hB : B.dist b (f a₁') ≤
        B.dist b (f a₀) + (X.dist (i a₀) x' + X.dist x' (i a₁)) + B.dist (f a₁) (f a₁') :=
      calc B.dist b (f a₁')
          ≤ B.dist b (f a₁) + B.dist (f a₁) (f a₁') := B.dist_triangle _ _ _
        _ ≤ B.dist b (f a₀) + B.dist (f a₀) (f a₁) + B.dist (f a₁) (f a₁') := by
            gcongr; exact B.dist_triangle _ _ _
        _ ≤ B.dist b (f a₀) + (X.dist (i a₀) x' + X.dist x' (i a₁)) +
              B.dist (f a₁) (f a₁') := by
            gcongr; exact (hfi a₀ a₁).trans (X.dist_triangle (i a₀) x' (i a₁))
    calc B.dist b (f a₁') + X.dist (i a₁') x
        ≤ (B.dist b (f a₀) + (X.dist (i a₀) x' + X.dist x' (i a₁)) +
            B.dist (f a₁) (f a₁')) + X.dist (i a₁') x := by gcongr
      _ = (B.dist b (f a₀) + X.dist (i a₀) x') +
            (X.dist x' (i a₁) + B.dist (f a₁) (f a₁') + X.dist (i a₁') x) := by
          simp only [add_assoc]

private theorem pushoutDist_triangle {A X B : MetCHSep.{u}} (i : A ⟶ X)
    (hi : MetCHSep.IsEmbedding i) (f : A ⟶ B) (z₁ z₂ z₃ : MetCHSep.coprodObj B X) :
    pushoutDist i f z₁ z₃ ≤ pushoutDist i f z₁ z₂ + pushoutDist i f z₂ z₃ := by
  by_cases hA : IsEmpty A
  · have heq : ∀ u v : MetCHSep.coprodObj B X,
        pushoutDist i f u v = (MetCHSep.coprodObj B X).dist u v := fun u v => by
      cases u <;> cases v <;> simp [pushoutDist]
    rw [heq, heq, heq]
    exact (MetCHSep.coprodObj B X).dist_triangle z₁ z₂ z₃
  · rw [not_isEmpty_iff] at hA
    have hi_dist : ∀ a₁ a₂ : A, X.dist (i a₁) (i a₂) = A.dist a₁ a₂ :=
      MetCHSep.isEmbedding_iff_dist_eq.mp hi
    have hfi : ∀ a₁ a₂ : A, B.dist (f a₁) (f a₂) ≤ X.dist (i a₁) (i a₂) :=
      fun a₁ a₂ => (f.dist_le a₁ a₂).trans (hi_dist a₁ a₂).symm.le
    cases z₁ with
    | inl b₁ =>
      cases z₂ with
      | inl b₂ =>
        cases z₃ with
        | inl b₃ => exact B.dist_triangle b₁ b₂ b₃
        | inr x₃ =>
          simp only [pushoutDist_inl_inr, pushoutDist_inl_inl]
          rw [ENNReal.add_iInf]
          refine le_iInf fun a => (iInf_le _ a).trans ?_
          calc B.dist b₁ (f a) + X.dist (i a) x₃
              ≤ (B.dist b₁ b₂ + B.dist b₂ (f a)) + X.dist (i a) x₃ := by
                gcongr; exact B.dist_triangle b₁ b₂ (f a)
            _ = B.dist b₁ b₂ + (B.dist b₂ (f a) + X.dist (i a) x₃) := by simp only [add_assoc]
      | inr x₂ =>
        cases z₃ with
        | inl b₃ =>
          simp only [pushoutDist_inl_inl, pushoutDist_inl_inr, pushoutDist_inr_inl]
          refine le_iInf_add_iInf fun a₀ a₁ => ?_
          calc B.dist b₁ b₃
              ≤ B.dist b₁ (f a₁) + B.dist (f a₁) b₃ := B.dist_triangle _ _ _
            _ ≤ B.dist b₁ (f a₀) + B.dist (f a₀) (f a₁) + B.dist (f a₁) b₃ := by
                gcongr; exact B.dist_triangle _ _ _
            _ ≤ B.dist b₁ (f a₀) + (X.dist (i a₀) x₂ + X.dist x₂ (i a₁)) + B.dist (f a₁) b₃ := by
                gcongr; exact (hfi a₀ a₁).trans (X.dist_triangle (i a₀) x₂ (i a₁))
            _ = (B.dist b₁ (f a₀) + X.dist (i a₀) x₂) +
                  (X.dist x₂ (i a₁) + B.dist (f a₁) b₃) := by simp only [add_assoc]
        | inr x₃ => exact pushoutDist_triangle_inl_inr_inr i f hfi b₁ x₂ x₃
    | inr x₁ =>
      cases z₂ with
      | inl b₂ =>
        cases z₃ with
        | inl b₃ =>
          simp only [pushoutDist_inr_inl, pushoutDist_inl_inl]
          rw [ENNReal.iInf_add]
          refine le_iInf fun a => (iInf_le _ a).trans ?_
          calc X.dist x₁ (i a) + B.dist (f a) b₃
              ≤ X.dist x₁ (i a) + (B.dist (f a) b₂ + B.dist b₂ b₃) := by
                gcongr; exact B.dist_triangle (f a) b₂ b₃
            _ = X.dist x₁ (i a) + B.dist (f a) b₂ + B.dist b₂ b₃ := by simp only [add_assoc]
        | inr x₃ =>
          simp only [pushoutDist_inr_inr, pushoutDist_inr_inl, pushoutDist_inl_inr]
          refine (min_le_right _ _).trans ?_
          refine le_iInf_add_iInf fun a₀ a₁ => (iInf₂_le a₀ a₁).trans ?_
          calc X.dist x₁ (i a₀) + B.dist (f a₀) (f a₁) + X.dist (i a₁) x₃
              ≤ X.dist x₁ (i a₀) + (B.dist (f a₀) b₂ + B.dist b₂ (f a₁)) + X.dist (i a₁) x₃ := by
                gcongr; exact B.dist_triangle (f a₀) b₂ (f a₁)
            _ = (X.dist x₁ (i a₀) + B.dist (f a₀) b₂) +
                  (B.dist b₂ (f a₁) + X.dist (i a₁) x₃) := by simp only [add_assoc]
      | inr x₂ =>
        cases z₃ with
        | inl b₃ => exact pushoutDist_triangle_inr_inr_inl i f hfi x₁ x₂ b₃
        | inr x₃ => exact pushoutDist_triangle_inr_inr_inr i f hfi x₁ x₂ x₃

/-- Proposition 4.1 (`p:itisametric`): `pushoutDist i f` defines a continuous submetric on
`MetCHSep.coprodObj B X` whenever `i : A ⟶ X` is an embedding. -/
noncomputable def pushoutSubmetric {A X B : MetCHSep.{u}} (i : A ⟶ X)
    (hi : MetCHSep.IsEmbedding i) (f : A ⟶ B) :
    ContinuousSubmetric (MetCHSep.coprodObj B X) where
  dist := pushoutDist i f
  dist_self
    | Sum.inl b => B.dist_self b
    | Sum.inr x => by simp [pushoutDist_inr_inr, X.dist_self x]
  dist_triangle := pushoutDist_triangle i hi f
  continuous_dist := continuous_pushoutDist i f
  le_dist
    | Sum.inl b, Sum.inl b' => le_rfl
    | Sum.inr x, Sum.inr x' => min_le_left _ _
    | Sum.inl _, Sum.inr _ => le_top
    | Sum.inr _, Sum.inl _ => le_top

/-- Evaluation of `(pushoutSubmetric i hi f).dist`. -/
@[simp]
theorem pushoutSubmetric_dist {A X B : MetCHSep.{u}} (i : A ⟶ X)
    (hi : MetCHSep.IsEmbedding i) (f : A ⟶ B) (u v : MetCHSep.coprodObj B X) :
    (pushoutSubmetric i hi f).dist u v = pushoutDist i f u v := by rfl

/-- The pushout object `(B + X) / ~_γ` of `f : A ⟶ B` along an embedding `i : A ⟶ X`
(Proposition 4.1). -/
noncomputable abbrev pushoutObj {A X B : MetCHSep.{u}} (i : A ⟶ X)
    (hi : MetCHSep.IsEmbedding i) (f : A ⟶ B) : MetCHSep.{u} :=
  (pushoutSubmetric i hi f).quot

/-- The left pushout injection `B ⟶ pushoutObj i hi f`. -/
noncomputable def pushoutInl {A X B : MetCHSep.{u}} (i : A ⟶ X)
    (hi : MetCHSep.IsEmbedding i) (f : A ⟶ B) : B ⟶ pushoutObj i hi f :=
  MetCHSep.coprodInl B X ≫ (pushoutSubmetric i hi f).proj

/-- The right pushout injection `X ⟶ pushoutObj i hi f`. -/
noncomputable def pushoutInr {A X B : MetCHSep.{u}} (i : A ⟶ X)
    (hi : MetCHSep.IsEmbedding i) (f : A ⟶ B) : X ⟶ pushoutObj i hi f :=
  MetCHSep.coprodInr B X ≫ (pushoutSubmetric i hi f).proj

/-- Evaluation of `pushoutInl i hi f` on `b : B`. -/
@[simp]
theorem pushoutInl_apply {A X B : MetCHSep.{u}} (i : A ⟶ X)
    (hi : MetCHSep.IsEmbedding i) (f : A ⟶ B) (b : B) :
    pushoutInl i hi f b = (pushoutSubmetric i hi f).proj (Sum.inl b) := by
  dsimp only [pushoutInl, pushoutObj]
  rw [MetCHSep.comp_apply, MetCHSep.coprodInl_apply]

/-- Evaluation of `pushoutInr i hi f` on `x : X`. -/
@[simp]
theorem pushoutInr_apply {A X B : MetCHSep.{u}} (i : A ⟶ X)
    (hi : MetCHSep.IsEmbedding i) (f : A ⟶ B) (x : X) :
    pushoutInr i hi f x = (pushoutSubmetric i hi f).proj (Sum.inr x) := by
  dsimp only [pushoutInr, pushoutObj]
  rw [MetCHSep.comp_apply, MetCHSep.coprodInr_apply]

/-- Distance between two `pushoutInl` points in `pushoutObj i hi f`. -/
theorem pushoutObj_dist_inl_inl {A X B : MetCHSep.{u}} (i : A ⟶ X)
    (hi : MetCHSep.IsEmbedding i) (f : A ⟶ B) (b b' : B) :
    (pushoutObj i hi f).dist (pushoutInl i hi f b) (pushoutInl i hi f b') = B.dist b b' := by
  rw [pushoutInl_apply, pushoutInl_apply]
  exact (ContinuousSubmetric.quot_dist_proj (pushoutSubmetric i hi f)
    (Sum.inl b) (Sum.inl b')).trans (pushoutDist_inl_inl i f b b')

/-- Distance between two `pushoutInr` points in `pushoutObj i hi f`. -/
theorem pushoutObj_dist_inr_inr {A X B : MetCHSep.{u}} (i : A ⟶ X)
    (hi : MetCHSep.IsEmbedding i) (f : A ⟶ B) (x x' : X) :
    (pushoutObj i hi f).dist (pushoutInr i hi f x) (pushoutInr i hi f x') =
      min (X.dist x x')
        (⨅ a : A, ⨅ a' : A, (X.dist x (i a) + B.dist (f a) (f a') + X.dist (i a') x')) := by
  rw [pushoutInr_apply, pushoutInr_apply]
  exact (ContinuousSubmetric.quot_dist_proj (pushoutSubmetric i hi f)
    (Sum.inr x) (Sum.inr x')).trans (pushoutDist_inr_inr i f x x')

/-- Distance from a `pushoutInl` point to a `pushoutInr` point in `pushoutObj i hi f`. -/
theorem pushoutObj_dist_inl_inr {A X B : MetCHSep.{u}} (i : A ⟶ X)
    (hi : MetCHSep.IsEmbedding i) (f : A ⟶ B) (b : B) (x : X) :
    (pushoutObj i hi f).dist (pushoutInl i hi f b) (pushoutInr i hi f x) =
      ⨅ a : A, (B.dist b (f a) + X.dist (i a) x) := by
  rw [pushoutInl_apply, pushoutInr_apply]
  exact (ContinuousSubmetric.quot_dist_proj (pushoutSubmetric i hi f)
    (Sum.inl b) (Sum.inr x)).trans (pushoutDist_inl_inr i f b x)

/-- Distance from a `pushoutInr` point to a `pushoutInl` point in `pushoutObj i hi f`. -/
theorem pushoutObj_dist_inr_inl {A X B : MetCHSep.{u}} (i : A ⟶ X)
    (hi : MetCHSep.IsEmbedding i) (f : A ⟶ B) (x : X) (b : B) :
    (pushoutObj i hi f).dist (pushoutInr i hi f x) (pushoutInl i hi f b) =
      ⨅ a : A, (X.dist x (i a) + B.dist (f a) b) := by
  rw [pushoutInr_apply, pushoutInl_apply]
  exact (ContinuousSubmetric.quot_dist_proj (pushoutSubmetric i hi f)
    (Sum.inr x) (Sum.inl b)).trans (pushoutDist_inr_inl i f x b)

/-- The pushout square for `pushoutObj i hi f` commutes. -/
theorem pushout_comm {A X B : MetCHSep.{u}} (i : A ⟶ X)
    (hi : MetCHSep.IsEmbedding i) (f : A ⟶ B) :
    f ≫ pushoutInl i hi f = i ≫ pushoutInr i hi f :=
  MetCHSep.Hom.ext fun a => by
    refine (pushoutObj i hi f).separated _ _ ?_ ?_
    · rw [MetCHSep.comp_apply, MetCHSep.comp_apply, pushoutObj_dist_inl_inr]
      exact le_antisymm
        (iInf_le_of_le a (by rw [B.dist_self, X.dist_self, add_zero])) bot_le
    · rw [MetCHSep.comp_apply, MetCHSep.comp_apply, pushoutObj_dist_inr_inl]
      exact le_antisymm
        (iInf_le_of_le a (by rw [X.dist_self, B.dist_self, add_zero])) bot_le

private theorem kernelMetric_coprodDesc_le_pushoutSubmetric {A X B Y : MetCHSep.{u}}
    (i : A ⟶ X) (hi : MetCHSep.IsEmbedding i) (f : A ⟶ B)
    (j : B ⟶ Y) (g : X ⟶ Y) (hcomm : f ≫ j = i ≫ g) :
    kernelMetric (MetCHSep.coprodDesc j g) ≤ pushoutSubmetric i hi f := by
  have hpt : ∀ a : A, j (f a) = g (i a) := fun a => by
    have h := congrArg (fun k : A ⟶ Y => k a) hcomm
    simpa using h
  intro u v
  rw [kernelMetric_apply, pushoutSubmetric_dist]
  cases u with
  | inl b =>
    cases v with
    | inl b' =>
      rw [MetCHSep.coprodDesc_apply_inl, MetCHSep.coprodDesc_apply_inl, pushoutDist_inl_inl]
      exact j.dist_le b b'
    | inr x =>
      rw [MetCHSep.coprodDesc_apply_inl, MetCHSep.coprodDesc_apply_inr, pushoutDist_inl_inr]
      refine le_iInf fun a => ?_
      calc Y.dist (j b) (g x)
          ≤ Y.dist (j b) (j (f a)) + Y.dist (j (f a)) (g x) := Y.dist_triangle _ _ _
        _ = Y.dist (j b) (j (f a)) + Y.dist (g (i a)) (g x) := by rw [hpt a]
        _ ≤ B.dist b (f a) + X.dist (i a) x := add_le_add (j.dist_le _ _) (g.dist_le _ _)
  | inr x =>
    cases v with
    | inl b =>
      rw [MetCHSep.coprodDesc_apply_inr, MetCHSep.coprodDesc_apply_inl, pushoutDist_inr_inl]
      refine le_iInf fun a => ?_
      calc Y.dist (g x) (j b)
          ≤ Y.dist (g x) (g (i a)) + Y.dist (g (i a)) (j b) := Y.dist_triangle _ _ _
        _ = Y.dist (g x) (g (i a)) + Y.dist (j (f a)) (j b) := by rw [← hpt a]
        _ ≤ X.dist x (i a) + B.dist (f a) b := add_le_add (g.dist_le _ _) (j.dist_le _ _)
    | inr x' =>
      rw [MetCHSep.coprodDesc_apply_inr, MetCHSep.coprodDesc_apply_inr, pushoutDist_inr_inr]
      refine le_min (g.dist_le x x') (le_iInf fun a => le_iInf fun a' => ?_)
      calc Y.dist (g x) (g x')
          ≤ Y.dist (g x) (j (f a')) + Y.dist (j (f a')) (g x') := Y.dist_triangle _ _ _
        _ ≤ (Y.dist (g x) (j (f a)) + Y.dist (j (f a)) (j (f a'))) +
              Y.dist (j (f a')) (g x') := by gcongr; exact Y.dist_triangle _ _ _
        _ = Y.dist (g x) (g (i a)) + Y.dist (j (f a)) (j (f a')) +
              Y.dist (g (i a')) (g x') := by rw [hpt a, hpt a']
        _ ≤ X.dist x (i a) + B.dist (f a) (f a') + X.dist (i a') x' :=
            add_le_add (add_le_add (g.dist_le _ _) (j.dist_le _ _)) (g.dist_le _ _)

/-- Proposition 4.1 (`p:itisametric`): `pushoutObj i hi f` together with `pushoutInl i hi f` and
`pushoutInr i hi f` is a pushout of `f : A ⟶ B` along the embedding `i : A ⟶ X` in `MetCHSep`. -/
theorem isPushout_pushoutObj {A X B : MetCHSep.{u}} (i : A ⟶ X)
    (hi : MetCHSep.IsEmbedding i) (f : A ⟶ B) :
    IsPushout f i (pushoutInl i hi f) (pushoutInr i hi f) := by
  refine ⟨⟨pushout_comm i hi f⟩, ⟨PushoutCocone.IsColimit.mk (pushout_comm i hi f)
    (fun s => (pushoutSubmetric i hi f).liftOfKernelMetricLe
      (MetCHSep.coprodDesc s.inl s.inr)
      (kernelMetric_coprodDesc_le_pushoutSubmetric i hi f s.inl s.inr s.condition))
    (fun s => ?_) (fun s => ?_) (fun s m hm₁ hm₂ => ?_)⟩⟩
  · change (MetCHSep.coprodInl B X ≫ (pushoutSubmetric i hi f).proj) ≫ _ = s.inl
    rw [Category.assoc, ContinuousSubmetric.proj_comp_liftOfKernelMetricLe, MetCHSep.coprodDesc_inl]
  · change (MetCHSep.coprodInr B X ≫ (pushoutSubmetric i hi f).proj) ≫ _ = s.inr
    rw [Category.assoc, ContinuousSubmetric.proj_comp_liftOfKernelMetricLe, MetCHSep.coprodDesc_inr]
  · refine (pushoutSubmetric i hi f).liftOfKernelMetricLe_unique _ _ m
      (MetCHSep.Hom.ext fun z => ?_)
    rw [MetCHSep.comp_apply]
    cases z with
    | inl b =>
      have h := congrArg (fun k : B ⟶ s.pt => k b) hm₁
      rw [MetCHSep.comp_apply, pushoutInl_apply] at h
      rw [MetCHSep.coprodDesc_apply_inl]
      exact h
    | inr x =>
      have h := congrArg (fun k : X ⟶ s.pt => k x) hm₂
      rw [MetCHSep.comp_apply, pushoutInr_apply] at h
      rw [MetCHSep.coprodDesc_apply_inr]
      exact h

/-! ### Corollary 4.2 (`c:pushout-of-emb-is-emb`): Pushouts of embeddings are embeddings -/

/-- The canonical left pushout injection `pushoutInl i hi f : B ⟶ pushoutObj i hi f` is an
embedding (Corollary 4.2). -/
theorem isEmbedding_pushoutInl {A X B : MetCHSep.{u}} (i : A ⟶ X)
    (hi : MetCHSep.IsEmbedding i) (f : A ⟶ B) :
    MetCHSep.IsEmbedding (pushoutInl i hi f) :=
  MetCHSep.isEmbedding_of_dist_eq fun b b' => pushoutObj_dist_inl_inl i hi f b b'

/-- Corollary 4.2 (`c:pushout-of-emb-is-emb`): in `MetCHSep`, the pushout `j : B ⟶ P` of an
embedding `i : A ⟶ X` along any morphism `f : A ⟶ B` is an embedding. -/
theorem isEmbedding_of_isPushout {A X B P : MetCHSep.{u}} {i : A ⟶ X} {f : A ⟶ B}
    {j : B ⟶ P} {g : X ⟶ P} (hi : MetCHSep.IsEmbedding i) (hP : IsPushout f i j g) :
    MetCHSep.IsEmbedding j := by
  let e : pushoutObj i hi f ≅ P :=
    (isPushout_pushoutObj i hi f).isColimit.coconePointUniqueUpToIso hP.isColimit
  have he : pushoutInl i hi f ≫ e.hom = j :=
    (isPushout_pushoutObj i hi f).isColimit.comp_coconePointUniqueUpToIso_hom hP.isColimit
      WalkingSpan.left
  refine MetCHSep.isEmbedding_of_dist_eq fun b₁ b₂ => ?_
  have h1 : j b₁ = e.hom (pushoutInl i hi f b₁) := (congrArg (fun k : B ⟶ P => k b₁) he).symm
  have h2 : j b₂ = e.hom (pushoutInl i hi f b₂) := (congrArg (fun k : B ⟶ P => k b₂) he).symm
  rw [h1, h2, dist_eq_of_isIso e, pushoutObj_dist_inl_inl]

/-- Symmetric form of Corollary 4.2 (`c:pushout-of-emb-is-emb`): in a pushout square
`IsPushout i f g j`, if `i` is an embedding then `j` is an embedding. -/
theorem isEmbedding_of_isPushout_right {A X B P : MetCHSep.{u}} {i : A ⟶ X} {f : A ⟶ B}
    {g : X ⟶ P} {j : B ⟶ P} (hi : MetCHSep.IsEmbedding i) (hP : IsPushout i f g j) :
    MetCHSep.IsEmbedding j :=
  isEmbedding_of_isPushout hi hP.flip

/-! ### Corollary 4.3 (`l:pushout-mono`): Distance formulas in a pushout of two embeddings -/

/-- Corollary 4.3 (`l:pushout-mono`, `i = j = 0`): distance between two `l₀`-images in a pushout
along an embedding `f₁`. -/
theorem isPushout_emb_dist_left {X Y₀ Y₁ P : MetCHSep.{u}}
    {f₀ : X ⟶ Y₀} {f₁ : X ⟶ Y₁} {l₀ : Y₀ ⟶ P} {l₁ : Y₁ ⟶ P}
    (hf₁ : MetCHSep.IsEmbedding f₁) (hP : IsPushout f₀ f₁ l₀ l₁) (u v : Y₀) :
    P.dist (l₀ u) (l₀ v) = Y₀.dist u v :=
  MetCHSep.isEmbedding_iff_dist_eq.mp (isEmbedding_of_isPushout hf₁ hP) u v

/-- Corollary 4.3 (`l:pushout-mono`, `i = j = 1`): distance between two `l₁`-images in a pushout
along an embedding `f₀`. -/
theorem isPushout_emb_dist_right {X Y₀ Y₁ P : MetCHSep.{u}}
    {f₀ : X ⟶ Y₀} {f₁ : X ⟶ Y₁} {l₀ : Y₀ ⟶ P} {l₁ : Y₁ ⟶ P}
    (hf₀ : MetCHSep.IsEmbedding f₀) (hP : IsPushout f₀ f₁ l₀ l₁) (u v : Y₁) :
    P.dist (l₁ u) (l₁ v) = Y₁.dist u v :=
  MetCHSep.isEmbedding_iff_dist_eq.mp (isEmbedding_of_isPushout_right hf₀ hP) u v

/-- Corollary 4.3 (`l:pushout-mono`, `i = 0, j = 1`): cross-distance `d_P(l₀ u, l₁ v)` in a pushout
along an embedding `f₁`. -/
theorem isPushout_emb_dist_left_right {X Y₀ Y₁ P : MetCHSep.{u}}
    {f₀ : X ⟶ Y₀} {f₁ : X ⟶ Y₁} {l₀ : Y₀ ⟶ P} {l₁ : Y₁ ⟶ P}
    (hf₁ : MetCHSep.IsEmbedding f₁) (hP : IsPushout f₀ f₁ l₀ l₁) (u : Y₀) (v : Y₁) :
    P.dist (l₀ u) (l₁ v) = ⨅ x : X, (Y₀.dist u (f₀ x) + Y₁.dist (f₁ x) v) := by
  let e : pushoutObj f₁ hf₁ f₀ ≅ P :=
    (isPushout_pushoutObj f₁ hf₁ f₀).isColimit.coconePointUniqueUpToIso hP.isColimit
  have he₀ : pushoutInl f₁ hf₁ f₀ ≫ e.hom = l₀ :=
    (isPushout_pushoutObj f₁ hf₁ f₀).isColimit.comp_coconePointUniqueUpToIso_hom hP.isColimit
      WalkingSpan.left
  have he₁ : pushoutInr f₁ hf₁ f₀ ≫ e.hom = l₁ :=
    (isPushout_pushoutObj f₁ hf₁ f₀).isColimit.comp_coconePointUniqueUpToIso_hom hP.isColimit
      WalkingSpan.right
  have hu : l₀ u = e.hom (pushoutInl f₁ hf₁ f₀ u) :=
    (congrArg (fun k : Y₀ ⟶ P => k u) he₀).symm
  have hv : l₁ v = e.hom (pushoutInr f₁ hf₁ f₀ v) :=
    (congrArg (fun k : Y₁ ⟶ P => k v) he₁).symm
  rw [hu, hv, dist_eq_of_isIso e, pushoutObj_dist_inl_inr]

/-- Corollary 4.3 (`l:pushout-mono`, `i = 1, j = 0`): cross-distance `d_P(l₁ u, l₀ v)` in a pushout
along an embedding `f₁`. -/
theorem isPushout_emb_dist_right_left {X Y₀ Y₁ P : MetCHSep.{u}}
    {f₀ : X ⟶ Y₀} {f₁ : X ⟶ Y₁} {l₀ : Y₀ ⟶ P} {l₁ : Y₁ ⟶ P}
    (hf₁ : MetCHSep.IsEmbedding f₁) (hP : IsPushout f₀ f₁ l₀ l₁) (u : Y₁) (v : Y₀) :
    P.dist (l₁ u) (l₀ v) = ⨅ x : X, (Y₁.dist u (f₁ x) + Y₀.dist (f₀ x) v) := by
  let e : pushoutObj f₁ hf₁ f₀ ≅ P :=
    (isPushout_pushoutObj f₁ hf₁ f₀).isColimit.coconePointUniqueUpToIso hP.isColimit
  have he₀ : pushoutInl f₁ hf₁ f₀ ≫ e.hom = l₀ :=
    (isPushout_pushoutObj f₁ hf₁ f₀).isColimit.comp_coconePointUniqueUpToIso_hom hP.isColimit
      WalkingSpan.left
  have he₁ : pushoutInr f₁ hf₁ f₀ ≫ e.hom = l₁ :=
    (isPushout_pushoutObj f₁ hf₁ f₀).isColimit.comp_coconePointUniqueUpToIso_hom hP.isColimit
      WalkingSpan.right
  have hu : l₁ u = e.hom (pushoutInr f₁ hf₁ f₀ u) :=
    (congrArg (fun k : Y₁ ⟶ P => k u) he₁).symm
  have hv : l₀ v = e.hom (pushoutInl f₁ hf₁ f₀ v) :=
    (congrArg (fun k : Y₀ ⟶ P => k v) he₀).symm
  rw [hu, hv, dist_eq_of_isIso e, pushoutObj_dist_inr_inl]

/-- Corollary 4.3 (`l:pushout-mono`): combined distance formulas for a pushout of two embeddings
`f₀ : X ⟶ Y₀` and `f₁ : X ⟶ Y₁`. -/
theorem isPushout_emb_dist {X Y₀ Y₁ P : MetCHSep.{u}}
    {f₀ : X ⟶ Y₀} {f₁ : X ⟶ Y₁} {l₀ : Y₀ ⟶ P} {l₁ : Y₁ ⟶ P}
    (hf₀ : MetCHSep.IsEmbedding f₀) (hf₁ : MetCHSep.IsEmbedding f₁)
    (hP : IsPushout f₀ f₁ l₀ l₁) :
    (∀ u v : Y₀, P.dist (l₀ u) (l₀ v) = Y₀.dist u v) ∧
    (∀ u v : Y₁, P.dist (l₁ u) (l₁ v) = Y₁.dist u v) ∧
    (∀ u : Y₀, ∀ v : Y₁,
      P.dist (l₀ u) (l₁ v) = ⨅ x : X, (Y₀.dist u (f₀ x) + Y₁.dist (f₁ x) v)) ∧
    (∀ u : Y₁, ∀ v : Y₀,
      P.dist (l₁ u) (l₀ v) = ⨅ x : X, (Y₁.dist u (f₁ x) + Y₀.dist (f₀ x) v)) :=
  ⟨isPushout_emb_dist_left hf₁ hP, isPushout_emb_dist_right hf₀ hP,
    isPushout_emb_dist_left_right hf₁ hP, isPushout_emb_dist_right_left hf₁ hP⟩

/-! ### Lemma 4.4 (`l:pushout-of-emb-is-pullback`): Pushout of embeddings is a pullback -/

private theorem exists_of_pushout_emb_eq {X Y₀ Y₁ P : MetCHSep.{u}}
    {f₀ : X ⟶ Y₀} {f₁ : X ⟶ Y₁} {l₀ : Y₀ ⟶ P} {l₁ : Y₁ ⟶ P}
    (hf₀ : MetCHSep.IsEmbedding f₀) (hf₁ : MetCHSep.IsEmbedding f₁)
    (hP : IsPushout f₀ f₁ l₀ l₁) {y₀ : Y₀} {y₁ : Y₁} (heq : l₀ y₀ = l₁ y₁) :
    ∃ x : X, f₀ x = y₀ ∧ f₁ x = y₁ := by
  have h01 : (⨅ x : X, (Y₀.dist y₀ (f₀ x) + Y₁.dist (f₁ x) y₁)) = 0 := by
    rw [← isPushout_emb_dist_left_right hf₁ hP y₀ y₁, heq, P.dist_self]
  have h10 : (⨅ x : X, (Y₁.dist y₁ (f₁ x) + Y₀.dist (f₀ x) y₀)) = 0 := by
    rw [← isPushout_emb_dist_right_left hf₁ hP y₁ y₀, heq, P.dist_self]
  by_cases hX : IsEmpty X
  · rw [iInf_of_empty] at h01
    exact absurd h01 ENNReal.top_ne_zero
  · rw [not_isEmpty_iff] at hX
    have hlsc01 : LowerSemicontinuous (fun x : X => Y₀.dist y₀ (f₀ x) + Y₁.dist (f₁ x) y₁) :=
      lowerSemicontinuous_add_ennreal
        (Y₀.lowerSemicontinuous_dist.comp (continuous_const.prodMk f₀.continuous))
        (Y₁.lowerSemicontinuous_dist.comp (f₁.continuous.prodMk continuous_const))
    have hlsc10 : LowerSemicontinuous (fun x : X => Y₁.dist y₁ (f₁ x) + Y₀.dist (f₀ x) y₀) :=
      lowerSemicontinuous_add_ennreal
        (Y₁.lowerSemicontinuous_dist.comp (continuous_const.prodMk f₁.continuous))
        (Y₀.lowerSemicontinuous_dist.comp (f₀.continuous.prodMk continuous_const))
    obtain ⟨x, hx⟩ := exists_eq_iInf_of_lowerSemicontinuous hlsc01
    obtain ⟨x', hx'⟩ := exists_eq_iInf_of_lowerSemicontinuous hlsc10
    rw [h01] at hx
    rw [h10] at hx'
    have hx_left : Y₀.dist y₀ (f₀ x) = 0 := (add_eq_zero.mp hx).1
    have hx_right : Y₁.dist (f₁ x) y₁ = 0 := (add_eq_zero.mp hx).2
    have hx'_left : Y₁.dist y₁ (f₁ x') = 0 := (add_eq_zero.mp hx').1
    have hx'_right : Y₀.dist (f₀ x') y₀ = 0 := (add_eq_zero.mp hx').2
    have hdx'x : X.dist x' x = 0 := by
      rw [← MetCHSep.isEmbedding_iff_dist_eq.mp hf₀ x' x]
      refine le_antisymm ?_ bot_le
      calc Y₀.dist (f₀ x') (f₀ x)
          ≤ Y₀.dist (f₀ x') y₀ + Y₀.dist y₀ (f₀ x) := Y₀.dist_triangle _ _ _
        _ = 0 := by rw [hx'_right, hx_left, add_zero]
    have hdxx' : X.dist x x' = 0 := by
      rw [← MetCHSep.isEmbedding_iff_dist_eq.mp hf₁ x x']
      refine le_antisymm ?_ bot_le
      calc Y₁.dist (f₁ x) (f₁ x')
          ≤ Y₁.dist (f₁ x) y₁ + Y₁.dist y₁ (f₁ x') := Y₁.dist_triangle _ _ _
        _ = 0 := by rw [hx_right, hx'_left, add_zero]
    have hxx' : x' = x := X.separated x' x hdx'x hdxx'
    rw [hxx'] at hx'_left hx'_right
    exact ⟨x, Y₀.separated (f₀ x) y₀ hx'_right hx_left, Y₁.separated (f₁ x) y₁ hx_right hx'_left⟩

/-- Lemma 4.4 (`l:pushout-of-emb-is-pullback`): a pushout square in `MetCHSep` of two embeddings
(hence consisting entirely of embeddings by Corollary 4.2) is also a pullback square. -/
theorem isPullback_of_isPushout_embeddings {X Y₀ Y₁ P : MetCHSep.{u}}
    {f₀ : X ⟶ Y₀} {f₁ : X ⟶ Y₁} {l₀ : Y₀ ⟶ P} {l₁ : Y₁ ⟶ P}
    (hf₀ : MetCHSep.IsEmbedding f₀) (hf₁ : MetCHSep.IsEmbedding f₁)
    (hP : IsPushout f₀ f₁ l₀ l₁) :
    IsPullback f₀ f₁ l₀ l₁ := by
  have hf₀_inj : Function.Injective f₀ := injective_of_isEmbedding hf₀
  have hf₀_dist : ∀ x₁ x₂ : X, Y₀.dist (f₀ x₁) (f₀ x₂) = X.dist x₁ x₂ :=
    MetCHSep.isEmbedding_iff_dist_eq.mp hf₀
  refine ⟨⟨hP.w⟩, ⟨PullbackCone.IsLimit.mk hP.w (fun s => ?_) (fun s => ?_) (fun s => ?_)
    (fun s m hm₁ _ => ?_)⟩⟩
  · have hex : ∀ w : s.pt, ∃ x : X, f₀ x = s.fst w ∧ f₁ x = s.snd w := fun w => by
      apply exists_of_pushout_emb_eq hf₀ hf₁ hP
      have hw := congrArg (fun k : s.pt ⟶ P => k w) s.condition
      simpa using hw
    let liftFun : s.pt → X := fun w => (hex w).choose
    have hf₀_lift : ∀ w : s.pt, f₀ (liftFun w) = s.fst w := fun w => (hex w).choose_spec.1
    have hf₀_ind : IsInducing f₀ := (f₀.continuous.isClosedEmbedding hf₀_inj).isInducing
    have hcont : Continuous liftFun := by
      rw [hf₀_ind.continuous_iff]
      have hcomp : (f₀ : X → Y₀) ∘ liftFun = s.fst := funext hf₀_lift
      rw [hcomp]
      exact s.fst.continuous
    have hne : ∀ w₁ w₂ : s.pt, X.dist (liftFun w₁) (liftFun w₂) ≤ s.pt.dist w₁ w₂ :=
      fun w₁ w₂ => by
        rw [← hf₀_dist (liftFun w₁) (liftFun w₂), hf₀_lift w₁, hf₀_lift w₂]
        exact s.fst.dist_le w₁ w₂
    exact ⟨liftFun, hcont, hne⟩
  · refine MetCHSep.Hom.ext fun w => ?_
    exact (exists_of_pushout_emb_eq hf₀ hf₁ hP
      (by simpa using congrArg (fun k : s.pt ⟶ P => k w) s.condition)).choose_spec.1
  · refine MetCHSep.Hom.ext fun w => ?_
    exact (exists_of_pushout_emb_eq hf₀ hf₁ hP
      (by simpa using congrArg (fun k : s.pt ⟶ P => k w) s.condition)).choose_spec.2
  · refine MetCHSep.Hom.ext fun w => hf₀_inj ?_
    have h1 : f₀ (m w) = s.fst w := by
      simpa using congrArg (fun k : s.pt ⟶ Y₀ => k w) hm₁
    have h2 : f₀ ((exists_of_pushout_emb_eq hf₀ hf₁ hP
      (by simpa using congrArg (fun k : s.pt ⟶ P => k w) s.condition)).choose) = s.fst w :=
      (exists_of_pushout_emb_eq hf₀ hf₁ hP
        (by simpa using congrArg (fun k : s.pt ⟶ P => k w) s.condition)).choose_spec.1
    exact h1.trans h2.symm

end Papers.arxiv_2408_07039
