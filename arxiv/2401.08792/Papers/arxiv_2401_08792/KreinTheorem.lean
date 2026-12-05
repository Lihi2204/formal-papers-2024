module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, Nazife Erkurşun-Özcan,
   Svetlana Gorokhova, "d-Operators in Banach Lattices", arXiv:2401.08792,
   https://arxiv.org/abs/2401.08792. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08792.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakDual.Metric
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Krein's Theorem and Operations on Relatively Weakly Compact Sets

Supporting functional-analytic results used in Emelyanov, Erkurşun-Özcan, and Gorokhova,
*d-Operators in Banach Lattices* (`arXiv:2401.08792`), formalized under standard Lean axioms:

1. **Relatively weakly compact set operations**: closure under subsets, finite unions, negation,
   Minkowski sum, scalar multiples, and norm closure in real normed spaces.
2. **Krein's theorem**: weak compactness of the closed convex hull and symmetric closed convex
   hull of any relatively weakly compact subset of a real Banach space (used in Proposition 3).

## Main declarations

- `Papers.arxiv_2401_08792.isCompact_closure_toWeakSpace_of_isCompact`,
  `Papers.arxiv_2401_08792.isCompact_closure_toWeakSpace_subset`,
  `Papers.arxiv_2401_08792.isCompact_closure_toWeakSpace_union`,
  `Papers.arxiv_2401_08792.isCompact_closure_toWeakSpace_neg`,
  `Papers.arxiv_2401_08792.isCompact_closure_toWeakSpace_add`,
  `Papers.arxiv_2401_08792.isCompact_closure_toWeakSpace_smul`,
  `Papers.arxiv_2401_08792.isCompact_closure_toWeakSpace_closure`
- `Papers.arxiv_2401_08792.isCompact_closure_toWeakSpace_convexHull`
- `Papers.arxiv_2401_08792.isCompact_closure_toWeakSpace_convexHull_symm`

## Source correspondence (`main.tex`)

- Proposition 3: Krein's theorem on symmetric closed convex hulls

## Formalization Notes

None.
-/

public section

open Filter Set Topology MeasureTheory
open scoped Pointwise ENNReal BigOperators CompactlySupported

namespace Papers.arxiv_2401_08792

/-! ### Relatively Weakly Compact Set Operations -/

section WeakCompactOps

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Every norm relatively compact set is relatively weakly compact. -/
theorem isCompact_closure_toWeakSpace_of_isCompact {A : Set Y} (hA : IsCompact (closure A)) :
    IsCompact (closure (toWeakSpace ℝ Y '' A)) := by
  have hcl : IsCompact (toWeakSpace ℝ Y '' closure A) := by
    simpa only [toWeakSpaceCLM_eq_toWeakSpace] using hA.image (toWeakSpaceCLM ℝ Y).continuous
  exact hcl.of_isClosed_subset isClosed_closure
    (closure_minimal (image_mono subset_closure) hcl.isClosed)

/-- Subsets of relatively weakly compact sets are relatively weakly compact. -/
theorem isCompact_closure_toWeakSpace_subset {A₁ A₂ : Set Y} (hsub : A₁ ⊆ A₂)
    (hA₂ : IsCompact (closure (toWeakSpace ℝ Y '' A₂))) :
    IsCompact (closure (toWeakSpace ℝ Y '' A₁)) :=
  hA₂.of_isClosed_subset isClosed_closure (closure_mono (image_mono hsub))

/-- Finite unions of relatively weakly compact sets are relatively weakly compact. -/
theorem isCompact_closure_toWeakSpace_union {A₁ A₂ : Set Y}
    (hA₁ : IsCompact (closure (toWeakSpace ℝ Y '' A₁)))
    (hA₂ : IsCompact (closure (toWeakSpace ℝ Y '' A₂))) :
    IsCompact (closure (toWeakSpace ℝ Y '' (A₁ ∪ A₂))) := by
  rw [image_union, closure_union]
  exact hA₁.union hA₂

/-- Negatives of relatively weakly compact sets are relatively weakly compact. -/
theorem isCompact_closure_toWeakSpace_neg {A : Set Y}
    (hA : IsCompact (closure (toWeakSpace ℝ Y '' A))) :
    IsCompact (closure (toWeakSpace ℝ Y '' (-A))) := by
  have himg : toWeakSpace ℝ Y '' (-A) = -(toWeakSpace ℝ Y '' A) := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨-x, hx, by simp⟩
    · rintro ⟨x, hx, hxz⟩; exact ⟨-x, by simpa using hx, by rw [map_neg, hxz, neg_neg]⟩
  have hneg : closure (-(toWeakSpace ℝ Y '' A)) = -closure (toWeakSpace ℝ Y '' A) := by
    have hcl := (Homeomorph.neg (WeakSpace ℝ Y)).image_closure (toWeakSpace ℝ Y '' A)
    have hcoe : (Homeomorph.neg (WeakSpace ℝ Y) : WeakSpace ℝ Y → WeakSpace ℝ Y) = Neg.neg := rfl
    rw [hcoe, Set.image_neg_eq_neg, Set.image_neg_eq_neg] at hcl
    exact hcl.symm
  rw [himg, hneg, ← Set.image_neg_eq_neg]
  exact hA.image continuous_neg

/-- Minkowski sums of relatively weakly compact sets are relatively weakly compact. -/
theorem isCompact_closure_toWeakSpace_add {A B : Set Y}
    (hA : IsCompact (closure (toWeakSpace ℝ Y '' A)))
    (hB : IsCompact (closure (toWeakSpace ℝ Y '' B))) :
    IsCompact (closure (toWeakSpace ℝ Y '' (A + B))) := by
  have hsum : IsCompact (closure (toWeakSpace ℝ Y '' A) + closure (toWeakSpace ℝ Y '' B)) := by
    have himg : (fun p : WeakSpace ℝ Y × WeakSpace ℝ Y ↦ p.1 + p.2) ''
        (closure (toWeakSpace ℝ Y '' A) ×ˢ closure (toWeakSpace ℝ Y '' B)) =
        closure (toWeakSpace ℝ Y '' A) + closure (toWeakSpace ℝ Y '' B) := by
      ext z; simp [Set.mem_add]
    rw [← himg]
    exact (hA.prod hB).image continuous_add
  refine hsum.of_isClosed_subset isClosed_closure (closure_minimal ?_ hsum.isClosed)
  rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
  rw [map_add]
  exact add_mem_add (subset_closure (mem_image_of_mem _ ha))
    (subset_closure (mem_image_of_mem _ hb))

/-- Real scalar multiples of relatively weakly compact sets are relatively weakly compact. -/
theorem isCompact_closure_toWeakSpace_smul {A : Set Y}
    (hA : IsCompact (closure (toWeakSpace ℝ Y '' A))) (c : ℝ) :
    IsCompact (closure (toWeakSpace ℝ Y '' (c • A))) := by
  have hsmul : IsCompact (c • closure (toWeakSpace ℝ Y '' A)) :=
    hA.image (continuous_const_smul c)
  refine hsmul.of_isClosed_subset isClosed_closure (closure_minimal ?_ hsmul.isClosed)
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  rw [map_smul]
  exact smul_mem_smul_set (subset_closure (mem_image_of_mem _ ha))

/-- Norm closures of relatively weakly compact sets are relatively weakly compact. -/
theorem isCompact_closure_toWeakSpace_closure {A : Set Y}
    (hA : IsCompact (closure (toWeakSpace ℝ Y '' A))) :
    IsCompact (closure (toWeakSpace ℝ Y '' _root_.closure A)) := by
  have hsub : toWeakSpace ℝ Y '' _root_.closure A ⊆ closure (toWeakSpace ℝ Y '' A) := by
    simpa only [toWeakSpaceCLM_eq_toWeakSpace] using
      image_closure_subset_closure_image (toWeakSpaceCLM ℝ Y).continuous
  exact hA.of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_closure)

end WeakCompactOps

/-! ### Simons's Lemma and Banach–Dieudonné Sequence Extraction -/

section KreinHelpers

private lemma le_apply_of_le_of_nonneg {L : Type*} [TopologicalSpace L] [CompactSpace L]
    (Λ : StrongDual ℝ C(L, ℝ)) {u f : C(L, ℝ)} (hu0 : 0 ≤ u) (huf : u ≤ f) :
    Λ u ≤ ‖Λ‖ * ‖f‖ := by
  have hunorm : ‖u‖ ≤ ‖f‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun x ↦ by
      have hux : ‖u x‖ ≤ f x := by
        rw [Real.norm_eq_abs]
        exact (abs_of_nonneg (hu0 x)).trans_le (huf x)
      exact hux.trans ((le_abs_self (f x)).trans (ContinuousMap.norm_coe_le_norm f x))
  exact (le_abs_self (Λ u)).trans
    ((Λ.le_opNorm u).trans (mul_le_mul_of_nonneg_left hunorm (norm_nonneg Λ)))

/-- Jordan positive part of a bounded linear functional on `C(L, ℝ)` for a compact space `L`. -/
private noncomputable def posPartCLM {L : Type*} [TopologicalSpace L] [CompactSpace L]
    (Λ : StrongDual ℝ C(L, ℝ)) : C(L, ℝ) →ₚ[ℝ] ℝ := by
  classical
  let p (f : C(L, ℝ)) : ℝ := sSup {r : ℝ | ∃ u : C(L, ℝ), 0 ≤ u ∧ u ≤ f ∧ Λ u = r}
  have hp_bdd (f : C(L, ℝ)) :
      BddAbove {r : ℝ | ∃ u : C(L, ℝ), 0 ≤ u ∧ u ≤ f ∧ Λ u = r} := by
    refine ⟨‖Λ‖ * ‖f‖, ?_⟩
    rintro _ ⟨u, hu0, huf, rfl⟩
    exact le_apply_of_le_of_nonneg Λ hu0 huf
  have hp_nonneg (f : C(L, ℝ)) (hf : 0 ≤ f) : 0 ≤ p f :=
    le_csSup (hp_bdd f) ⟨0, le_rfl, hf, map_zero Λ⟩
  have hp_add (f₁ f₂ : C(L, ℝ)) (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) :
      p (f₁ + f₂) = p f₁ + p f₂ := by
    apply le_antisymm
    · refine csSup_le ⟨Λ 0, ⟨0, le_rfl, fun x ↦ add_nonneg (hf₁ x) (hf₂ x), rfl⟩⟩ ?_
      rintro _ ⟨u, hu0, huf, rfl⟩
      let u₁ : C(L, ℝ) := u ⊓ f₁
      let u₂ : C(L, ℝ) := u - u₁
      have hu₁0 : 0 ≤ u₁ := le_inf hu0 hf₁
      have hu₁f : u₁ ≤ f₁ := inf_le_right
      have hu₂0 : 0 ≤ u₂ := fun x ↦ sub_nonneg.mpr (inf_le_left (a := u) (b := f₁) x)
      have hu₂f : u₂ ≤ f₂ := fun x ↦ by
        change u x - min (u x) (f₁ x) ≤ f₂ x
        have hx : u x ≤ f₁ x + f₂ x := huf x
        cases le_total (u x) (f₁ x) with
        | inl h => rw [min_eq_left h, sub_self]; exact hf₂ x
        | inr h => rw [min_eq_right h]; linarith
      have hu12 : Λ u = Λ u₁ + Λ u₂ := by
        rw [← map_add]; congr 1; ext x; simp [u₂]
      rw [hu12]
      exact add_le_add (le_csSup (hp_bdd f₁) ⟨u₁, hu₁0, hu₁f, rfl⟩)
        (le_csSup (hp_bdd f₂) ⟨u₂, hu₂0, hu₂f, rfl⟩)
    · have hne1 : {r : ℝ | ∃ u : C(L, ℝ), 0 ≤ u ∧ u ≤ f₁ ∧ Λ u = r}.Nonempty :=
        ⟨Λ 0, 0, le_rfl, hf₁, rfl⟩
      have hne2 : {r : ℝ | ∃ u : C(L, ℝ), 0 ≤ u ∧ u ≤ f₂ ∧ Λ u = r}.Nonempty :=
        ⟨Λ 0, 0, le_rfl, hf₂, rfl⟩
      refine add_le_of_le_sub_right (csSup_le hne1 ?_)
      rintro _ ⟨u₁, hu₁0, hu₁f, rfl⟩
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
      refine csSup_le hne2 ?_
      rintro _ ⟨u₂, hu₂0, hu₂f, rfl⟩
      rw [le_sub_iff_add_le', ← map_add]
      exact le_csSup (hp_bdd (f₁ + f₂))
        ⟨u₁ + u₂, fun x ↦ add_nonneg (hu₁0 x) (hu₂0 x),
         fun x ↦ add_le_add (hu₁f x) (hu₂f x), rfl⟩
  have hp_smul (c : ℝ) (hc : 0 ≤ c) (f : C(L, ℝ)) (hf : 0 ≤ f) : p (c • f) = c * p f := by
    rcases eq_or_lt_of_le hc with rfl | hcp
    · simp only [zero_smul, zero_mul]
      refine le_antisymm (csSup_le ⟨Λ 0, ⟨0, le_rfl, le_rfl, rfl⟩⟩ ?_) (hp_nonneg 0 le_rfl)
      rintro _ ⟨u, hu0, hu0', rfl⟩
      have : u = 0 := le_antisymm hu0' hu0
      simp [this]
    · apply le_antisymm
      · refine csSup_le ⟨Λ 0, ⟨0, le_rfl, fun x ↦ mul_nonneg hc (hf x), rfl⟩⟩ ?_
        rintro _ ⟨u, hu0, huf, rfl⟩
        have hv0 : 0 ≤ c⁻¹ • u := fun x ↦ mul_nonneg (inv_nonneg.mpr hc) (hu0 x)
        have hvf : c⁻¹ • u ≤ f := fun x ↦ by
          have hx : u x ≤ c * f x := huf x
          change c⁻¹ * u x ≤ f x
          rw [inv_mul_le_iff₀ hcp]; exact hx
        have hΛ : Λ u = c * Λ (c⁻¹ • u) := by
          rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcp.ne', one_mul]
        rw [hΛ]
        exact mul_le_mul_of_nonneg_left (le_csSup (hp_bdd f) ⟨c⁻¹ • u, hv0, hvf, rfl⟩) hc
      · refine (le_div_iff₀' hcp).mp (csSup_le ⟨Λ 0, ⟨0, le_rfl, hf, rfl⟩⟩ ?_)
        rintro _ ⟨u, hu0, huf, rfl⟩
        rw [le_div_iff₀' hcp, ← smul_eq_mul, ← map_smul]
        exact le_csSup (hp_bdd (c • f))
          ⟨c • u, fun x ↦ mul_nonneg hc (hu0 x),
           fun x ↦ mul_le_mul_of_nonneg_left (huf x) hc, rfl⟩
  have hpos (g : C(L, ℝ)) : 0 ≤ g ⊔ 0 := le_sup_right
  have hadd_pos {a b : C(L, ℝ)} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b :=
    fun x ↦ add_nonneg (ha x) (hb x)
  have hp_mono {a b : C(L, ℝ)} (ha : 0 ≤ a) (hab : a ≤ b) : p a ≤ p b := by
    have hdiff : b = a + (b - a) := by ext x; exact (add_sub_cancel (a x) (b x)).symm
    have hba : 0 ≤ b - a := fun x ↦ sub_nonneg.mpr (hab x)
    conv_rhs => rw [hdiff]
    rw [hp_add a (b - a) ha hba]
    linarith [hp_nonneg (b - a) hba]
  refine
    { toFun := fun f ↦ p (f ⊔ 0) - p ((-f) ⊔ 0)
      map_add' := fun f₁ f₂ ↦ by
        have heq : ((f₁ + f₂) ⊔ 0) + ((-f₁) ⊔ 0) + ((-f₂) ⊔ 0) =
            ((-(f₁ + f₂)) ⊔ 0) + (f₁ ⊔ 0) + (f₂ ⊔ 0) := by
          ext x
          change max (f₁ x + f₂ x) 0 + max (-f₁ x) 0 + max (-f₂ x) 0 =
            max (-(f₁ x + f₂ x)) 0 + max (f₁ x) 0 + max (f₂ x) 0
          cases le_total 0 (f₁ x) with
          | inl h1 =>
            cases le_total 0 (f₂ x) with
            | inl h2 =>
              rw [max_eq_left (add_nonneg h1 h2), max_eq_right (by linarith),
                max_eq_right (by linarith), max_eq_right (by linarith),
                max_eq_left h1, max_eq_left h2]; ring
            | inr h2 =>
              rw [max_eq_right (by linarith : -f₁ x ≤ 0), max_eq_left (by linarith : 0 ≤ -f₂ x),
                max_eq_left h1, max_eq_right h2]
              cases le_total 0 (f₁ x + f₂ x) with
              | inl h12 => rw [max_eq_left h12, max_eq_right (by linarith)]; ring
              | inr h12 => rw [max_eq_right h12, max_eq_left (by linarith)]; ring
          | inr h1 =>
            cases le_total 0 (f₂ x) with
            | inl h2 =>
              rw [max_eq_left (by linarith : 0 ≤ -f₁ x), max_eq_right (by linarith : -f₂ x ≤ 0),
                max_eq_right h1, max_eq_left h2]
              cases le_total 0 (f₁ x + f₂ x) with
              | inl h12 => rw [max_eq_left h12, max_eq_right (by linarith)]; ring
              | inr h12 => rw [max_eq_right h12, max_eq_left (by linarith)]; ring
            | inr h2 =>
              rw [max_eq_right (by linarith : f₁ x + f₂ x ≤ 0), max_eq_left (by linarith),
                max_eq_left (by linarith), max_eq_left (by linarith),
                max_eq_right h1, max_eq_right h2]; ring
        have hL1 : p (((f₁ + f₂) ⊔ 0) + ((-f₁) ⊔ 0) + ((-f₂) ⊔ 0)) =
            p ((f₁ + f₂) ⊔ 0) + p ((-f₁) ⊔ 0) + p ((-f₂) ⊔ 0) := by
          rw [hp_add _ _ (hadd_pos (hpos (f₁ + f₂)) (hpos (-f₁))) (hpos (-f₂)),
              hp_add _ _ (hpos (f₁ + f₂)) (hpos (-f₁))]
        have hL2 : p (((-(f₁ + f₂)) ⊔ 0) + (f₁ ⊔ 0) + (f₂ ⊔ 0)) =
            p ((-(f₁ + f₂)) ⊔ 0) + p (f₁ ⊔ 0) + p (f₂ ⊔ 0) := by
          rw [hp_add _ _ (hadd_pos (hpos (-(f₁ + f₂))) (hpos f₁)) (hpos f₂),
              hp_add _ _ (hpos (-(f₁ + f₂))) (hpos f₁)]
        have hL := congrArg p heq
        linarith
      map_smul' := fun c f ↦ by
        rcases le_total 0 c with hc | hc
        · have h1 : (c • f) ⊔ 0 = c • (f ⊔ 0) := by
            ext x
            change max (c * f x) 0 = c * max (f x) 0
            rw [mul_max_of_nonneg (f x) 0 hc, mul_zero]
          have h2 : (-(c • f)) ⊔ 0 = c • ((-f) ⊔ 0) := by
            ext x
            have : -(c * f x) = c * (-f x) := by ring
            change max (-(c * f x)) 0 = c * max (-f x) 0
            rw [this, mul_max_of_nonneg (-f x) 0 hc, mul_zero]
          simp only [RingHom.id_apply, smul_eq_mul, h1, h2, hp_smul c hc _ (hpos _)]
          ring
        · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
          have h1 : (c • f) ⊔ 0 = (-c) • ((-f) ⊔ 0) := by
            ext x
            have : c * f x = (-c) * (-f x) := by ring
            change max (c * f x) 0 = (-c) * max (-f x) 0
            rw [this, mul_max_of_nonneg (-f x) 0 hnc, mul_zero]
          have h2 : (-(c • f)) ⊔ 0 = (-c) • (f ⊔ 0) := by
            ext x
            have : -(c * f x) = (-c) * f x := by ring
            change max (-(c * f x)) 0 = (-c) * max (f x) 0
            rw [this, mul_max_of_nonneg (f x) 0 hnc, mul_zero]
          simp only [RingHom.id_apply, smul_eq_mul, h1, h2, hp_smul (-c) hnc _ (hpos _)]
          ring
      monotone' := fun f₁ f₂ h12 ↦ by
        have ha : f₁ ⊔ 0 ≤ f₂ ⊔ 0 := sup_le_sup_right h12 0
        have hb : (-f₂) ⊔ 0 ≤ (-f₁) ⊔ 0 := sup_le_sup_right (fun x ↦ neg_le_neg (h12 x)) 0
        linarith [hp_mono (hpos _) ha, hp_mono (hpos _) hb] }

private lemma le_posPartCLM_of_nonneg {L : Type*} [TopologicalSpace L] [CompactSpace L]
    (Λ : StrongDual ℝ C(L, ℝ)) {f : C(L, ℝ)} (hf : 0 ≤ f) : Λ f ≤ posPartCLM Λ f := by
  have h1 : f ⊔ 0 = f := sup_eq_left.mpr hf
  have h2 : (-f) ⊔ 0 = 0 := sup_eq_right.mpr fun x ↦ neg_nonpos.mpr (hf x)
  change sSup {r : ℝ | ∃ u : C(L, ℝ), 0 ≤ u ∧ u ≤ f ⊔ 0 ∧ Λ u = r} -
    sSup {r : ℝ | ∃ u : C(L, ℝ), 0 ≤ u ∧ u ≤ (-f) ⊔ 0 ∧ Λ u = r} ≥ Λ f
  rw [h1, h2]
  have hzero : sSup {r : ℝ | ∃ u : C(L, ℝ), 0 ≤ u ∧ u ≤ (0 : C(L, ℝ)) ∧ Λ u = r} = 0 := by
    refine le_antisymm (csSup_le ⟨0, ⟨0, le_rfl, le_rfl, map_zero Λ⟩⟩ ?_)
      (le_csSup ⟨0, by rintro _ ⟨u, hu0, hu0', rfl⟩; rw [le_antisymm hu0' hu0, map_zero]⟩
        ⟨0, le_rfl, le_rfl, map_zero Λ⟩)
    rintro _ ⟨u, hu0, hu0', rfl⟩; rw [le_antisymm hu0' hu0, map_zero]
  rw [hzero, sub_zero]
  have hbdd : BddAbove {r : ℝ | ∃ u : C(L, ℝ), 0 ≤ u ∧ u ≤ f ∧ Λ u = r} :=
    ⟨‖Λ‖ * ‖f‖, fun _ ⟨u, hu0, huf, hΛu⟩ ↦ hΛu ▸ le_apply_of_le_of_nonneg Λ hu0 huf⟩
  have hmem : Λ f ∈ {r : ℝ | ∃ u : C(L, ℝ), 0 ≤ u ∧ u ≤ f ∧ Λ u = r} := ⟨f, hf, le_rfl, rfl⟩
  exact le_csSup hbdd hmem

private noncomputable def negPartCLM {L : Type*} [TopologicalSpace L] [CompactSpace L]
    (Λ : StrongDual ℝ C(L, ℝ)) : C(L, ℝ) →ₚ[ℝ] ℝ where
  toFun f := posPartCLM Λ f - Λ f
  map_add' f₁ f₂ := by simp only [map_add]; ring
  map_smul' c f := by simp only [map_smul, RingHom.id_apply, smul_eq_mul]; ring
  monotone' f₁ f₂ h12 := by
    have hsub : 0 ≤ f₂ - f₁ := fun x ↦ sub_nonneg.mpr (h12 x)
    have hle := le_posPartCLM_of_nonneg Λ hsub
    simp only [map_sub] at hle
    linarith

/-- **Simons's lemma** (bounded pointwise-null continuous functions on a compact Hausdorff space
admit arbitrarily small uniform convex combinations). -/
private lemma exists_convex_sup_lt_of_pointwise_tendsto_zero {L : Type*}
    [TopologicalSpace L] [CompactSpace L] [T2Space L] {g : ℕ → C(L, ℝ)} {M : ℝ}
    (hbdd : ∀ n x, |g n x| ≤ M)
    (hpt : ∀ x : L, Filter.Tendsto (fun n ↦ g n x) Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℕ) (w : ℕ → ℝ), (∀ k ∈ s, 0 ≤ w k) ∧ (∑ k ∈ s, w k) = 1 ∧
      ∀ x : L, |∑ k ∈ s, w k * g k x| < ε := by
  classical
  by_cases hL : IsEmpty L
  · exact ⟨{0}, fun _ ↦ 1, fun _ _ ↦ zero_le_one, by simp, fun x ↦ hL.elim x⟩
  rw [not_isEmpty_iff] at hL
  let C : Set C(L, ℝ) := closure (convexHull ℝ (Set.range g))
  have h0C : (0 : C(L, ℝ)) ∈ C := by
    by_contra hnot
    obtain ⟨Λ, α, hΛ0, hΛC⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _).closure
      isClosed_closure hnot
    rw [map_zero] at hΛ0
    let _ : MeasurableSpace L := borel L
    have _ : BorelSpace L := ⟨rfl⟩
    let toCc (f : C(L, ℝ)) : C_c(L, ℝ) := ⟨f, HasCompactSupport.of_compactSpace f⟩
    let Λ₁ : C_c(L, ℝ) →ₚ[ℝ] ℝ :=
      { toFun := fun f ↦ posPartCLM Λ ⟨f, f.continuous⟩
        map_add' := fun f₁ f₂ ↦ (posPartCLM Λ).map_add _ _
        map_smul' := fun c f ↦ (posPartCLM Λ).map_smul c _
        monotone' := fun f₁ f₂ h ↦ (posPartCLM Λ).monotone h }
    let Λ₂ : C_c(L, ℝ) →ₚ[ℝ] ℝ :=
      { toFun := fun f ↦ negPartCLM Λ ⟨f, f.continuous⟩
        map_add' := fun f₁ f₂ ↦ (negPartCLM Λ).map_add _ _
        map_smul' := fun c f ↦ (negPartCLM Λ).map_smul c _
        monotone' := fun f₁ f₂ h ↦ (negPartCLM Λ).monotone h }
    let μ₁ : Measure L := RealRMK.rieszMeasure Λ₁
    let μ₂ : Measure L := RealRMK.rieszMeasure Λ₂
    have htend (μ : Measure L) [IsFiniteMeasure μ] :
        Filter.Tendsto (fun n ↦ ∫ x, g n x ∂μ) Filter.atTop (nhds 0) := by
      simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ M)
        (fun n ↦ (g n).continuous.aestronglyMeasurable) (integrable_const M)
        (fun n ↦ Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hbdd n x)
        (Eventually.of_forall hpt)
    have hΛ_eq (f : C(L, ℝ)) : Λ f = (∫ x, f x ∂μ₁) - (∫ x, f x ∂μ₂) := by
      have h1 : ∫ x, f x ∂μ₁ = posPartCLM Λ f := RealRMK.integral_rieszMeasure Λ₁ (toCc f)
      have h2 : ∫ x, f x ∂μ₂ = posPartCLM Λ f - Λ f := RealRMK.integral_rieszMeasure Λ₂ (toCc f)
      linarith
    have hΛg : Filter.Tendsto (fun n ↦ Λ (g n)) Filter.atTop (nhds 0) := by
      simp_rw [hΛ_eq]
      simpa using (htend μ₁).sub (htend μ₂)
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hΛg α hΛ0
    have hn' := hn n le_rfl
    have hpos_n := hΛ0.trans (hΛC _ (subset_closure (subset_convexHull ℝ _ (mem_range_self n))))
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos_n] at hn'
    linarith [hΛC _ (subset_closure (subset_convexHull ℝ _ (mem_range_self n)))]
  obtain ⟨h, hh, hdist⟩ := Metric.mem_closure_iff.mp h0C ε hε
  rw [convexHull_range_eq_exists_affineCombination] at hh
  obtain ⟨s, w, hw, hsum, rfl⟩ := hh
  refine ⟨s, w, hw, hsum, fun x ↦ ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum, dist_comm, dist_zero_right]
    at hdist
  have hx := (ContinuousMap.norm_coe_le_norm _ x).trans_lt hdist
  simpa [ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul] using hx

/-- Banach–Dieudonné sequence extraction for a functional on `StrongDual` that is weak*-sequentially
continuous on bounded sets. -/
private lemma exists_null_seq_bound_of_weakStar_seqContinuous {X₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [TopologicalSpace.SeparableSpace X₀]
    (Φ : StrongDual ℝ (StrongDual ℝ X₀))
    (hseq : ∀ f : ℕ → StrongDual ℝ X₀, Bornology.IsBounded (Set.range f) →
      Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n ↦ Φ (f n)) Filter.atTop (nhds 0)) :
    ∃ (z : ℕ → X₀) (M : ℝ), 0 < M ∧ (∀ k, ‖z k‖ ≤ M) ∧
      Filter.Tendsto (fun k ↦ ‖z k‖) Filter.atTop (nhds 0) ∧
      ∀ f : StrongDual ℝ X₀, (∀ k, |f (z k)| ≤ 1) → |Φ f| ≤ 1 := by
  classical
  let B (r : ℝ) : Set (WeakDual ℝ X₀) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X₀) r
  have hΦ_cont (n : ℕ) :
      Continuous (fun g : B (n : ℝ) ↦ Φ (WeakDual.toStrongDual (g : WeakDual ℝ X₀))) := by
    have _ : Nonempty (Metric.closedBall (0 : X₀) 1) :=
      ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
    obtain ⟨u_ball, hu_ball⟩ :=
      TopologicalSpace.exists_dense_seq (Metric.closedBall (0 : X₀) 1)
    let mB : MetricSpace (B (n : ℝ)) :=
      WeakDual.metricSpaceOfDenseSeq (WeakDual.isCompact_closedBall 0 (n : ℝ)) hu_ball
    have htop : mB.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (B (n : ℝ))) :=
      WeakDual.metricSpaceOfDenseSeq_toTopologicalSpace
        (WeakDual.isCompact_closedBall 0 (n : ℝ)) hu_ball
    have _ : FirstCountableTopology (B (n : ℝ)) := by
      have hfc := @UniformSpace.firstCountableTopology (B (n : ℝ)) mB.toUniformSpace
      rw [htop] at hfc
      exact hfc
    rw [continuous_iff_seqContinuous]
    intro u g hlim
    have hbdd : Bornology.IsBounded (Set.range fun k ↦
        WeakDual.toStrongDual (u k : WeakDual ℝ X₀) -
          WeakDual.toStrongDual (g : WeakDual ℝ X₀)) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨2 * (n : ℝ), ?_⟩
      rintro _ ⟨k, rfl⟩
      have hu_n : ‖WeakDual.toStrongDual (u k : WeakDual ℝ X₀)‖ ≤ n := by
        have hmem : WeakDual.toStrongDual (u k : WeakDual ℝ X₀) ∈
            Metric.closedBall (0 : StrongDual ℝ X₀) (n : ℝ) := (u k).2
        rwa [Metric.mem_closedBall, dist_zero_right] at hmem
      have hg_n : ‖WeakDual.toStrongDual (g : WeakDual ℝ X₀)‖ ≤ n := by
        have hmem : WeakDual.toStrongDual (g : WeakDual ℝ X₀) ∈
            Metric.closedBall (0 : StrongDual ℝ X₀) (n : ℝ) := g.2
        rwa [Metric.mem_closedBall, dist_zero_right] at hmem
      calc ‖WeakDual.toStrongDual (u k : WeakDual ℝ X₀) -
              WeakDual.toStrongDual (g : WeakDual ℝ X₀)‖
          ≤ ‖WeakDual.toStrongDual (u k : WeakDual ℝ X₀)‖ +
              ‖WeakDual.toStrongDual (g : WeakDual ℝ X₀)‖ := norm_sub_le _ _
        _ ≤ (n : ℝ) + (n : ℝ) := add_le_add hu_n hg_n
        _ = 2 * (n : ℝ) := by ring
    have hw0 : Filter.Tendsto (fun k ↦ StrongDual.toWeakDual
        (WeakDual.toStrongDual (u k : WeakDual ℝ X₀) - WeakDual.toStrongDual (g : WeakDual ℝ X₀)))
        Filter.atTop (nhds 0) := by
      have hsub := ((continuous_subtype_val.tendsto g).comp hlim).sub_const (g : WeakDual ℝ X₀)
      rw [sub_self] at hsub
      exact hsub.congr fun k ↦ by simp [WeakDual.toWeakDual_toStrongDual]
    have h0 := hseq _ hbdd hw0
    simpa [Function.comp_def, map_sub, sub_eq_zero] using
      h0.add_const (Φ (WeakDual.toStrongDual (g : WeakDual ℝ X₀)))
  have hstep (n : ℕ) (G : Finset X₀)
      (hG : ∀ g ∈ B (n : ℝ), (∀ x ∈ G, |g x| ≤ 1) → |Φ (WeakDual.toStrongDual g)| < 1) :
      ∃ F : Finset X₀, (∀ x ∈ F, 1 ≤ n → ‖x‖ ≤ (n : ℝ)⁻¹) ∧
        ∀ g ∈ B ((n + 1 : ℕ) : ℝ), (∀ x ∈ G ∪ F, |g x| ≤ 1) →
          |Φ (WeakDual.toStrongDual g)| < 1 := by
    let B1 := B ((n + 1 : ℕ) : ℝ)
    have hB1 : IsCompact B1 := WeakDual.isCompact_closedBall 0 ((n + 1 : ℕ) : ℝ)
    have _ : CompactSpace B1 := isCompact_iff_compactSpace.mp hB1
    have h2 : IsClosed {g : WeakDual ℝ X₀ | ∀ x ∈ G, |g x| ≤ 1} := by
      have heq : {g : WeakDual ℝ X₀ | ∀ x ∈ G, |g x| ≤ 1} =
          ⋂ x ∈ G, (fun g : WeakDual ℝ X₀ ↦ ‖g x‖) ⁻¹' Iic 1 := by
        ext g; simp [Real.norm_eq_abs]
      rw [heq]
      exact isClosed_biInter fun x _ ↦ isClosed_Iic.preimage (WeakDual.eval_continuous x).norm
    have h3 : IsClosed {g : B1 | 1 ≤ |Φ (WeakDual.toStrongDual (g : WeakDual ℝ X₀))|} :=
      isClosed_Ici.preimage (hΦ_cont (n + 1)).norm
    let C : Set (WeakDual ℝ X₀) :=
      ((↑) '' {g : B1 | 1 ≤ |Φ (WeakDual.toStrongDual (g : WeakDual ℝ X₀))|}) ∩
        {g : WeakDual ℝ X₀ | ∀ x ∈ G, |g x| ≤ 1}
    have hC_comp : IsCompact C :=
      (h3.isCompact.image continuous_subtype_val).inter_right h2
    have hex_x (g : WeakDual ℝ X₀) (hg : g ∈ C) :
        ∃ x : X₀, (1 ≤ n → ‖x‖ ≤ (n : ℝ)⁻¹) ∧ 1 < |g x| := by
      obtain ⟨⟨⟨g', hgB1⟩, hgΦ, rfl⟩, hgG⟩ := hg
      have hnotBn : g' ∉ B (n : ℝ) := fun hgBn ↦ (hG g' hgBn hgG).not_ge hgΦ
      simp only [B, mem_preimage, Metric.mem_closedBall, dist_zero_right, not_le] at hnotBn
      by_cases hn0 : n = 0
      · subst hn0
        have hne : WeakDual.toStrongDual g' ≠ 0 := fun h0 ↦ by simp [h0] at hnotBn
        obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero hne
        have hvpos : 0 < |g' v| := abs_pos.mpr hv
        refine ⟨(2 * |g' v|⁻¹) • v, fun h ↦ by omega, ?_⟩
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (by positivity), mul_assoc,
          inv_mul_cancel₀ hvpos.ne', mul_one]
        norm_num
      · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hex_u : ∃ u : X₀, ‖u‖ ≤ 1 ∧ (n : ℝ) < |g' u| := by
          by_contra! hall
          refine hnotBn.not_ge (ContinuousLinearMap.opNorm_le_bound _ hnpos.le fun u ↦ ?_)
          by_cases hu0 : ‖u‖ = 0
          · have hu : u = 0 := norm_eq_zero.mp hu0
            simp [hu]
          · have hupos : 0 < ‖u‖ := (norm_nonneg u).lt_of_ne' hu0
            have h1 : ‖‖u‖⁻¹ • u‖ ≤ 1 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hupos),
                inv_mul_cancel₀ hu0]
            have h2 := hall (‖u‖⁻¹ • u) h1
            rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hupos),
              inv_mul_le_iff₀ hupos] at h2
            simpa [Real.norm_eq_abs, mul_comm] using h2
        obtain ⟨u, hu1, hug⟩ := hex_u
        refine ⟨((n : ℝ)⁻¹) • u, fun _ ↦ ?_, ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnpos)]
          exact (mul_le_mul_of_nonneg_left hu1 (inv_nonneg.mpr hnpos.le)).trans_eq (mul_one _)
        · rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hnpos)]
          calc (1 : ℝ) = (n : ℝ)⁻¹ * (n : ℝ) := (inv_mul_cancel₀ hnpos.ne').symm
            _ < (n : ℝ)⁻¹ * |g' u| := mul_lt_mul_of_pos_left hug (inv_pos.mpr hnpos)
    choose x hx_norm hx_gt using fun g : C ↦ hex_x g.1 g.2
    obtain ⟨t, ht⟩ := hC_comp.elim_finite_subcover
      (fun g : C ↦ {f : WeakDual ℝ X₀ | 1 < |f (x g)|})
      (fun g ↦ isOpen_lt continuous_const (WeakDual.eval_continuous (x g)).norm)
      (fun g hg ↦ mem_iUnion.mpr ⟨⟨g, hg⟩, hx_gt ⟨g, hg⟩⟩)
    refine ⟨t.image x, ?_, ?_⟩
    · intro y hy hn
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hy
      exact hx_norm g hn
    · intro g hgB hgGF
      by_contra! hge
      have hgC : g ∈ C :=
        ⟨⟨⟨g, hgB⟩, hge, rfl⟩, fun z hz ↦ hgGF z (Finset.mem_union_left _ hz)⟩
      obtain ⟨i, hit, hi⟩ := mem_iUnion₂.mp (ht hgC)
      exact (hgGF (x i) (Finset.mem_union_right _ (Finset.mem_image_of_mem x hit))).not_gt hi
  let Inv (n : ℕ) :=
    {G : Finset X₀ // ∀ g ∈ B (n : ℝ), (∀ x ∈ G, |g x| ≤ 1) → |Φ (WeakDual.toStrongDual g)| < 1}
  let seqInv : ∀ n : ℕ, Inv n :=
    Nat.rec
      ⟨∅, fun g hgB _ ↦ by
        have hg0 : WeakDual.toStrongDual g = 0 := by
          rw [← norm_le_zero_iff]; simpa [B] using hgB
        simp [hg0]⟩
      fun n p ↦ ⟨p.1 ∪ Classical.choose (hstep n p.1 p.2),
        (Classical.choose_spec (hstep n p.1 p.2)).2⟩
  let F (n : ℕ) : Finset X₀ := Classical.choose (hstep n (seqInv n).1 (seqInv n).2)
  have hF_norm (n : ℕ) (hn : 1 ≤ n) {x : X₀} (hx : x ∈ F n) : ‖x‖ ≤ (n : ℝ)⁻¹ :=
    (Classical.choose_spec (hstep n (seqInv n).1 (seqInv n).2)).1 x hx hn
  let eF (n : ℕ) : Fin (F n).card ≃ F n := (F n).equivFin.symm
  let z : ℕ → X₀ := fun k ↦ match Encodable.decode₂ (Σ n : ℕ, Fin (F n).card) k with
    | none => 0
    | some p => (eF p.1 p.2).1
  have hz_all (n : ℕ) {x : X₀} (hx : x ∈ (seqInv n).1) : ∃ k : ℕ, z k = x := by
    induction n with
    | zero => simp [seqInv] at hx
    | succ m ih =>
      rcases Finset.mem_union.mp hx with hxm | hxF
      · exact ih hxm
      · let p : Σ n : ℕ, Fin (F n).card := ⟨m, (eF m).symm ⟨x, hxF⟩⟩
        refine ⟨Encodable.encode p, ?_⟩
        have hdec : z (Encodable.encode p) = (eF p.1 p.2).1 := by
          simp only [z, Encodable.decode₂_encode]
        rw [hdec]
        simp [p]
  have hz_tendsto : Filter.Tendsto (fun k ↦ ‖z k‖) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ε⁻¹)
    let S : Finset (Σ n : ℕ, Fin (F n).card) := (Finset.Iic N).sigma fun n ↦ Finset.univ
    let K : Finset ℕ := S.image Encodable.encode
    refine ⟨K.sup id + 1, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    cases hdec : Encodable.decode₂ (Σ n : ℕ, Fin (F n).card) k with
    | none => simp [z, hdec, hε]
    | some p =>
      simp only [z, hdec]
      have hp_not_S : p ∉ S := by
        intro hpS
        have henc : Encodable.encode p = k := Encodable.decode₂_eq_some.mp hdec
        have hle : k ≤ K.sup id := Finset.le_sup (f := id) (henc ▸ Finset.mem_image_of_mem _ hpS)
        omega
      have hp1 : N < p.1 := by
        by_contra! hle
        exact hp_not_S (Finset.mem_sigma.mpr ⟨Finset.mem_Iic.mpr hle, Finset.mem_univ _⟩)
      have hNpos : (0 : ℝ) < N := lt_trans zero_lt_one ((le_max_left 1 ε⁻¹).trans_lt hN)
      have hp1_ge1 : 1 ≤ p.1 := by
        have : (1 : ℝ) < N := (le_max_left 1 ε⁻¹).trans_lt hN
        have : 1 < N := by exact_mod_cast this
        omega
      have hnpos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (by omega)
      calc ‖(eF p.1 p.2 : X₀)‖ ≤ (p.1 : ℝ)⁻¹ := hF_norm p.1 hp1_ge1 (eF p.1 p.2).2
        _ ≤ (N : ℝ)⁻¹ := inv_anti₀ hNpos (by exact_mod_cast hp1.le)
        _ < ε := (inv_lt_comm₀ hNpos hε).mpr ((le_max_right 1 ε⁻¹).trans_lt hN)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hz_tendsto 1 zero_lt_one
  let M : ℝ := max 1 ((Finset.range (N₀ + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩ fun k ↦ ‖z k‖)
  have hzM (k : ℕ) : ‖z k‖ ≤ M := by
    by_cases hk : k ≤ N₀
    · exact (Finset.le_sup' (fun k ↦ ‖z k‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
        (le_max_right _ _)
    · have hlt := hN₀ k (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
      exact hlt.le.trans (le_max_left _ _)
  refine ⟨z, M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hzM, hz_tendsto, fun g hg ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ‖g‖
  have hgB : StrongDual.toWeakDual g ∈ B (n : ℝ) := by
    simp only [B, mem_preimage, StrongDual.toStrongDual_toWeakDual, Metric.mem_closedBall,
      dist_zero_right]
    exact hn
  refine ((seqInv n).2 (StrongDual.toWeakDual g) hgB fun x hx ↦ ?_).le
  obtain ⟨idx, rfl⟩ := hz_all n hx
  exact hg idx

private def nullSeqSubmodule : Submodule ℝ (BoundedContinuousFunction ℕ ℝ) where
  carrier := {y | Filter.Tendsto y Filter.atTop (nhds 0)}
  add_mem' {a b} ha hb := by
    change Filter.Tendsto (fun n ↦ a n + b n) Filter.atTop (nhds 0)
    simpa [add_zero] using ha.add hb
  zero_mem' := tendsto_const_nhds
  smul_mem' c {a} ha := by
    change Filter.Tendsto (fun n ↦ c * a n) Filter.atTop (nhds 0)
    simpa [mul_zero] using ha.const_mul c

private lemma nullSeq_sum_apply {ι : Type*} (s : Finset ι) (g : ι → nullSeqSubmodule) (j : ℕ) :
    ((∑ i ∈ s, g i : nullSeqSubmodule) : BoundedContinuousFunction ℕ ℝ) j =
      ∑ i ∈ s, (g i).1 j := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((g a).1 j + ·) ih

/-- In a separable Banach space, any bounded linear functional on `StrongDual` that vanishes
along weak*-null sequences on bounded sets is represented by a vector in the space. -/
private lemma exists_apply_eq_of_weakStar_seqContinuous {X₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
    [TopologicalSpace.SeparableSpace X₀]
    (Φ : StrongDual ℝ (StrongDual ℝ X₀))
    (hseq : ∀ f : ℕ → StrongDual ℝ X₀, Bornology.IsBounded (Set.range f) →
      Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n ↦ Φ (f n)) Filter.atTop (nhds 0)) :
    ∃ x₀ : X₀, ∀ f : StrongDual ℝ X₀, Φ f = f x₀ := by
  classical
  obtain ⟨z, M, hMpos, hzM, hz_tendsto, hz_bound⟩ :=
    exists_null_seq_bound_of_weakStar_seqContinuous Φ hseq
  let T : StrongDual ℝ X₀ →L[ℝ] BoundedContinuousFunction ℕ ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
          (fun k ↦ f (z k)) (‖f‖ * M) fun k ↦
            (f.le_opNorm (z k)).trans (mul_le_mul_of_nonneg_left (hzM k) (norm_nonneg f))
        map_add' := fun f₁ f₂ ↦ by ext k; simp
        map_smul' := fun c f ↦ by ext k; simp }
      M fun f ↦ (BoundedContinuousFunction.norm_le
        (mul_nonneg hMpos.le (norm_nonneg f))).2 fun k ↦ by
        simpa [mul_comm M ‖f‖] using
          (f.le_opNorm (z k)).trans (mul_le_mul_of_nonneg_left (hzM k) (norm_nonneg f))
  have hTc₀ (f : StrongDual ℝ X₀) : T f ∈ nullSeqSubmodule := by
    change Filter.Tendsto (fun k ↦ f (z k)) Filter.atTop (nhds 0)
    refine squeeze_zero_norm (fun k ↦ f.le_opNorm (z k)) ?_
    simpa using hz_tendsto.const_mul ‖f‖
  let T₀ : StrongDual ℝ X₀ →L[ℝ] nullSeqSubmodule := T.codRestrict nullSeqSubmodule hTc₀
  have hΦ_le_T₀ (f : StrongDual ℝ X₀) : |Φ f| ≤ ‖T₀ f‖ := by
    have hunit (g : StrongDual ℝ X₀) (hg : ‖T₀ g‖ ≤ 1) : |Φ g| ≤ 1 := by
      refine hz_bound g fun idx ↦ ?_
      have hidx : ‖(T g) idx‖ ≤ ‖T g‖ := BoundedContinuousFunction.norm_coe_le_norm (T g) idx
      simpa [T₀, T, Real.norm_eq_abs] using hidx.trans hg
    rcases eq_or_lt_of_le (norm_nonneg (T₀ f)) with h0 | hpos
    · rw [← h0, abs_nonpos_iff]
      by_contra hne
      have hposΦ : 0 < |Φ f| := abs_pos.mpr hne
      obtain ⟨m, hm⟩ := exists_nat_gt |Φ f|⁻¹
      have h1 := hunit ((m : ℝ) • f) (by
        rw [map_smul, norm_smul, ← h0, mul_zero]; exact zero_le_one)
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at h1
      have hlt := mul_lt_mul_of_pos_right hm hposΦ
      rw [inv_mul_cancel₀ hposΦ.ne'] at hlt
      linarith
    · have h1 := hunit (‖T₀ f‖⁻¹ • f) (by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
          inv_mul_cancel₀ hpos.ne'])
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_le_iff₀ hpos, mul_one] at h1
      exact h1
  have hwell (y : LinearMap.range T₀.toLinearMap) :
      ∃! r : ℝ, ∀ f : StrongDual ℝ X₀, T₀ f = y.1 → Φ f = r := by
    obtain ⟨f₀, hf₀⟩ := y.2
    have hf₀' : T₀ f₀ = y.1 := hf₀
    refine ⟨Φ f₀, fun f hf ↦ ?_, fun r hr ↦ (hr f₀ hf₀').symm⟩
    have hdiff : ‖T₀ (f - f₀)‖ = 0 := by
      have hsub : T₀ (f - f₀) = 0 := by rw [map_sub, hf, hf₀', sub_self]
      rw [hsub, norm_zero]
    have hΦdiff := hΦ_le_T₀ (f - f₀)
    rw [hdiff, abs_nonpos_iff, map_sub, sub_eq_zero] at hΦdiff
    exact hΦdiff
  let ψ₀ : LinearMap.range T₀.toLinearMap →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ Classical.choose (hwell y)
      map_add' := fun y₁ y₂ ↦ by
        obtain ⟨f₁, hf₁⟩ := y₁.2; obtain ⟨f₂, hf₂⟩ := y₂.2
        have hf₁' : T₀ f₁ = y₁.1 := hf₁
        have hf₂' : T₀ f₂ = y₂.1 := hf₂
        have h12 : T₀ (f₁ + f₂) = (y₁ + y₂).1 := by
          change T₀ (f₁ + f₂) = y₁.1 + y₂.1
          rw [map_add, hf₁', hf₂']
        rw [← (Classical.choose_spec (hwell y₁)).1 f₁ hf₁',
            ← (Classical.choose_spec (hwell y₂)).1 f₂ hf₂',
            ← (Classical.choose_spec (hwell (y₁ + y₂))).1 (f₁ + f₂) h12,
            map_add]
      map_smul' := fun c y ↦ by
        obtain ⟨f, hf⟩ := y.2
        have hf' : T₀ f = y.1 := hf
        have hc : T₀ (c • f) = (c • y).1 := by
          change T₀ (c • f) = c • y.1
          rw [map_smul, hf']
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← (Classical.choose_spec (hwell y)).1 f hf',
            ← (Classical.choose_spec (hwell (c • y))).1 (c • f) hc,
            map_smul, smul_eq_mul] }
  let ψ₀CLM : StrongDual ℝ (LinearMap.range T₀.toLinearMap) :=
    ψ₀.mkContinuous 1 fun y ↦ by
      obtain ⟨f, hf⟩ := y.2
      have hf' : T₀ f = y.1 := hf
      change |Classical.choose (hwell y)| ≤ 1 * ‖y‖
      rw [one_mul, ← (Classical.choose_spec (hwell y)).1 f hf']
      exact (hΦ_le_T₀ f).trans_eq (congrArg norm hf')
  obtain ⟨Ψ, hΨ_ext, hΨ_norm⟩ := exists_extension_norm_eq (LinearMap.range T₀.toLinearMap) ψ₀CLM
  have hΨ_apply (f : StrongDual ℝ X₀) : Ψ (T₀ f) = Φ f := by
    have h1 := hΨ_ext ⟨T₀ f, f, rfl⟩
    have h2 := (Classical.choose_spec (hwell ⟨T₀ f, f, rfl⟩)).1 f rfl
    simpa [ψ₀CLM, ψ₀, h2] using h1
  let e (k : ℕ) : nullSeqSubmodule :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (Pi.single (M := fun _ ↦ ℝ) k 1) 1 fun j ↦ by
        by_cases hjk : j = k <;> simp [hjk],
      tendsto_nhds_of_eventually_eq (Filter.eventually_atTop.mpr ⟨k + 1, fun j hj ↦ by
        simp [show j ≠ k by omega]⟩)⟩
  have he_apply (k j : ℕ) : (e k).1 j = Pi.single (M := fun _ ↦ ℝ) k 1 j := rfl
  let c (k : ℕ) : ℝ := Ψ (e k)
  have hc_sum : Summable (fun k ↦ |c k|) := by
    refine summable_of_sum_range_le (c := 1) (fun _ ↦ abs_nonneg _) fun N ↦ ?_
    let yN : nullSeqSubmodule := ∑ k ∈ Finset.range N, (if 0 ≤ c k then (1 : ℝ) else -1) • e k
    have hyN_norm : ‖yN‖ ≤ 1 := by
      refine (BoundedContinuousFunction.norm_le zero_le_one).2 fun j ↦ ?_
      have hj_eq : yN.1 j =
          if j ∈ Finset.range N then (if 0 ≤ c j then (1 : ℝ) else -1) else 0 := by
        change (∑ k ∈ Finset.range N, (if 0 ≤ c k then (1 : ℝ) else -1) • e k).1 j = _
        rw [nullSeq_sum_apply]
        have hterm (k : ℕ) :
            ((if 0 ≤ c k then (1 : ℝ) else -1) • e k).1 j =
              (if 0 ≤ c k then (1 : ℝ) else -1) * Pi.single (M := fun _ ↦ ℝ) k 1 j := by
          change (if 0 ≤ c k then (1 : ℝ) else -1) * (e k).1 j = _
          rw [he_apply]
        simp_rw [hterm, Pi.single_apply]
        by_cases hjN : j ∈ Finset.range N
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjN h, Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [hkj.symm]
          · intro h; exact absurd hjN h
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjN, Finset.sum_eq_zero]
          intro k hk; simp [show j ≠ k by rintro rfl; exact hjN hk]
      change ‖yN.1 j‖ ≤ 1
      rw [hj_eq, Real.norm_eq_abs]; split_ifs <;> norm_num
    have hyN_eval : Ψ yN = ∑ k ∈ Finset.range N, |c k| := by
      simp only [yN, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rw [one_mul, abs_of_nonneg hk]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hk)]
    calc ∑ k ∈ Finset.range N, |c k| = Ψ yN := hyN_eval.symm
      _ ≤ ‖Ψ‖ * ‖yN‖ := (le_abs_self (Ψ yN)).trans (Ψ.le_opNorm yN)
      _ ≤ 1 * 1 := mul_le_mul (hΨ_norm.le.trans (LinearMap.mkContinuous_norm_le _ zero_le_one _))
          hyN_norm (norm_nonneg yN) zero_le_one
      _ = 1 := one_mul 1
  have hcz_sum : Summable (fun k ↦ c k • z k) := by
    refine (hc_sum.mul_right M).of_norm_bounded fun k ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hzM k) (abs_nonneg _)
  refine ⟨∑' k, c k • z k, fun f ↦ ?_⟩
  have hy_approx : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (T₀ f).1 k • e k)
      Filter.atTop (nhds (T₀ f)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (T₀ f).2 (ε / 2) (half_pos hε)
    refine ⟨N₁, fun N hN ↦ ?_⟩
    rw [dist_eq_norm]
    have hle : ‖(∑ k ∈ Finset.range N, (T₀ f).1 k • e k) - T₀ f‖ ≤ ε / 2 := by
      refine (BoundedContinuousFunction.norm_le (half_pos hε).le).2 fun j ↦ ?_
      have hj : ((∑ k ∈ Finset.range N, (T₀ f).1 k • e k) - T₀ f).1 j =
          if j ∈ Finset.range N then 0 else -(T₀ f).1 j := by
        change (∑ k ∈ Finset.range N, (T₀ f).1 k • e k).1 j - (T₀ f).1 j = _
        rw [nullSeq_sum_apply]
        have hterm (k : ℕ) :
            ((T₀ f).1 k • e k).1 j = (T₀ f).1 k * Pi.single (M := fun _ ↦ ℝ) k 1 j := by
          change (T₀ f).1 k * (e k).1 j = _
          rw [he_apply]
        simp_rw [hterm, Pi.single_apply]
        by_cases hjN : j ∈ Finset.range N
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjN h, Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [hkj.symm]
          · intro h; exact absurd hjN h
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjN, Finset.sum_eq_zero, zero_sub]
          intro k hk; simp [show j ≠ k by rintro rfl; exact hjN hk]
      change ‖((∑ k ∈ Finset.range N, (T₀ f).1 k • e k) - T₀ f).1 j‖ ≤ ε / 2
      rw [hj]; split_ifs with hjN
      · simp [(half_pos hε).le]
      · have hlt := hN₁ j (by simp only [Finset.mem_range, not_lt] at hjN; omega)
        rw [Real.dist_eq, sub_zero] at hlt
        simpa [Real.norm_eq_abs] using hlt.le
    exact hle.trans_lt (half_lt_self hε)
  have hΨ_tsum : Ψ (T₀ f) = ∑' k, c k * f (z k) := by
    have h1 : Filter.Tendsto (fun N ↦ Ψ (∑ k ∈ Finset.range N, (T₀ f).1 k • e k))
        Filter.atTop (nhds (Ψ (T₀ f))) := (Ψ.continuous.tendsto (T₀ f)).comp hy_approx
    have h2 : (fun N ↦ Ψ (∑ k ∈ Finset.range N, (T₀ f).1 k • e k)) =
        fun N ↦ ∑ k ∈ Finset.range N, c k * f (z k) := by
      ext N
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    rw [h2] at h1
    have hsumm : Summable (fun k ↦ c k * f (z k)) := by
      refine (hc_sum.mul_right (‖f‖ * M)).of_norm_bounded fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left
        ((f.le_opNorm (z k)).trans (mul_le_mul_of_nonneg_left (hzM k) (norm_nonneg f)))
        (abs_nonneg _)).trans_eq (mul_assoc _ _ _).symm
    exact tendsto_nhds_unique h1 hsumm.hasSum.tendsto_sum_nat
  rw [← hΨ_apply f, hΨ_tsum, f.map_tsum hcz_sum]
  congr 1; ext k; simp [map_smul, smul_eq_mul, mul_comm]

end KreinHelpers

/-! ### Krein's Theorem -/

section Krein

/-- **Krein's theorem**: the convex hull of a relatively weakly compact subset of a real Banach
space is relatively weakly compact. -/
theorem isCompact_closure_toWeakSpace_convexHull {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {K : Set Y}
    (hK : IsCompact (closure (toWeakSpace ℝ Y '' K))) :
    IsCompact (closure (toWeakSpace ℝ Y '' _root_.convexHull ℝ K)) := by
  classical
  refine TauCeti.isCompact_closure_toWeakSpace_iff.mpr fun y hy ↦ ?_
  have hex_fin (n : ℕ) :
      ∃ s : Finset Y, (s : Set Y) ⊆ K ∧ y n ∈ _root_.convexHull ℝ (s : Set Y) := by
    have hyn := hy n
    rw [convexHull_eq_union_convexHull_finite_subsets] at hyn
    obtain ⟨t, htK, hyt⟩ := mem_iUnion₂.mp hyn
    exact ⟨t, htK, hyt⟩
  choose s hsK hys using hex_fin
  let S₀ : Set Y := ⋃ n, (s n : Set Y)
  have hS₀K : S₀ ⊆ K := iUnion_subset fun n ↦ hsK n
  have hS₀_count : S₀.Countable := countable_iUnion fun n ↦ (s n).countable_toSet
  let X₀ : Submodule ℝ Y := (Submodule.span ℝ S₀).topologicalClosure
  have hX₀_closed : IsClosed (X₀ : Set Y) := Submodule.isClosed_topologicalClosure _
  have _ : CompleteSpace X₀ := hX₀_closed.completeSpace_coe
  have _ : TopologicalSpace.SeparableSpace X₀ :=
    (hS₀_count.isSeparable.span.closure).separableSpace
  let K₀ : Set X₀ := Subtype.val ⁻¹' S₀
  have hK₀_val : Subtype.val '' K₀ = S₀ := by
    refine image_preimage_eq_iff.mpr fun z hz ↦ ⟨⟨z, Submodule.le_topologicalClosure _
      (Submodule.subset_span hz)⟩, rfl⟩
  have hK₀_wcomp : IsCompact (closure (toWeakSpace ℝ X₀ '' K₀)) := by
    refine TauCeti.isCompact_closure_toWeakSpace_iff.mpr fun v hv ↦ ?_
    obtain ⟨z, τ, hτ, hlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hK
      (u := fun n ↦ (v n : Y)) fun n ↦ hS₀K (hv n)
    have hzX₀ : z ∈ X₀ := X₀.convex.mem_of_tendsto_weak hX₀_closed
      (fun n ↦ (v (τ n)).2) hlim
    refine ⟨⟨z, hzX₀⟩, τ, hτ, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦ ?_⟩
    obtain ⟨F, hF, _⟩ := exists_extension_norm_eq X₀ f
    have hFl := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim F
    rw [← hF ⟨z, hzX₀⟩]
    exact hFl.congr fun n ↦ hF (v (τ n))
  have hyX₀ (n : ℕ) : y n ∈ X₀ :=
    convexHull_min (fun z hz ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span
      (mem_iUnion.mpr ⟨n, hz⟩))) X₀.convex (hys n)
  let u : ℕ → X₀ := fun n ↦ ⟨y n, hyX₀ n⟩
  have hu_conv (n : ℕ) : u n ∈ _root_.convexHull ℝ K₀ := by
    have himg : Subtype.val '' _root_.convexHull ℝ K₀ = _root_.convexHull ℝ S₀ := by
      rw [← hK₀_val]; exact X₀.subtype.image_convexHull K₀
    have hyn : y n ∈ _root_.convexHull ℝ S₀ := convexHull_mono (subset_iUnion _ n) (hys n)
    rw [← himg] at hyn
    obtain ⟨w, hw, hwy⟩ := hyn
    exact (Subtype.ext hwy : w = u n) ▸ hw
  let L₀ : Set (WeakSpace ℝ X₀) := closure (toWeakSpace ℝ X₀ '' K₀)
  have _ : CompactSpace L₀ := isCompact_iff_compactSpace.mp hK₀_wcomp
  have hK₀_bdd : Bornology.IsBounded K₀ :=
    hK₀_wcomp.isBounded_toWeakSpace_preimage.subset (preimage_mono subset_closure |>.trans'
      (subset_preimage_image _ _))
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hK₀_bdd
  let R : ℝ := max R₀ 1
  have hL₀_norm (z : L₀) : ‖(toWeakSpace ℝ X₀).symm z.1‖ ≤ R := by
    have hsub : L₀ ⊆ toWeakSpace ℝ X₀ '' Metric.closedBall (0 : X₀) R := by
      rw [← Metric.isClosed_closedBall.closure_eq,
        (convex_closedBall (0 : X₀) R).toWeakSpace_closure ℝ]
      refine closure_mono (image_mono fun x hx ↦ ?_)
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR₀ x hx).trans (le_max_left R₀ 1)
    obtain ⟨x, hx, hxz⟩ := hsub z.2
    rw [← hxz, LinearEquiv.symm_apply_apply]
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hconv_sub_ball : _root_.convexHull ℝ K₀ ⊆ Metric.closedBall (0 : X₀) R :=
    convexHull_min (fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR₀ x hx).trans (le_max_left R₀ 1)) (convex_closedBall (0 : X₀) R)
  have hconv_bdd :
      Bornology.IsBounded
        ((toWeakSpace ℝ X₀) ⁻¹' (toWeakSpace ℝ X₀ '' _root_.convexHull ℝ K₀)) := by
    rw [Set.preimage_image_eq _ (toWeakSpace ℝ X₀).injective]
    refine isBounded_iff_forall_norm_le.mpr ⟨R, fun x hx ↦ ?_⟩
    have hmem := hconv_sub_ball hx
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  let Jw := NormedSpace.inclusionInDoubleDualWeak ℝ X₀
  have hrange :
      closure (Jw '' (toWeakSpace ℝ X₀ '' _root_.convexHull ℝ K₀)) ⊆ Set.range Jw := by
    intro φ hφ
    let Φ : StrongDual ℝ (StrongDual ℝ X₀) := WeakDual.toStrongDual φ
    have hΦ_seq (f : ℕ → StrongDual ℝ X₀) (hbdd : Bornology.IsBounded (Set.range f))
        (hw0 : Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) Filter.atTop (nhds 0)) :
        Filter.Tendsto (fun n ↦ Φ (f n)) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      by_contra! hnot
      have hfreq : ∃ᶠ n in Filter.atTop, ε ≤ |Φ (f n)| :=
        Filter.frequently_atTop.mpr fun N ↦ by
          obtain ⟨n, hn, hge⟩ := hnot N
          rw [Real.dist_eq, sub_zero] at hge
          exact ⟨n, hn, hge⟩
      obtain ⟨ψ, hψ, hψε⟩ := Filter.extraction_of_frequently_atTop hfreq
      obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hbdd
      let M : ℝ := max M₀ 1
      have hfM (n : ℕ) : ‖f n‖ ≤ M := (hM₀ (f n) (mem_range_self n)).trans (le_max_left M₀ 1)
      let sgn (k : ℕ) : ℝ := if 0 ≤ Φ (f (ψ k)) then 1 else -1
      let g : ℕ → C(L₀, ℝ) := fun k ↦
        { toFun := fun z ↦ sgn k * f (ψ k) ((toWeakSpace ℝ X₀).symm z.1)
          continuous_toFun := continuous_const.mul
            ((WeakBilin.eval_continuous (topDualPairing ℝ X₀).flip (f (ψ k))).comp
              continuous_subtype_val) }
      have hg_bdd (k : ℕ) (z : L₀) : |g k z| ≤ M * R := by
        change |sgn k * f (ψ k) ((toWeakSpace ℝ X₀).symm z.1)| ≤ M * R
        have hsgn : |sgn k| = 1 := by simp only [sgn]; split_ifs <;> norm_num
        rw [abs_mul, hsgn, one_mul, ← Real.norm_eq_abs]
        exact ((f (ψ k)).le_opNorm _).trans
          (mul_le_mul (hfM (ψ k)) (hL₀_norm z) (norm_nonneg _)
            (le_trans zero_le_one (le_max_right M₀ 1)))
      have hg_pt (z : L₀) : Filter.Tendsto (fun k ↦ g k z) Filter.atTop (nhds 0) := by
        have h0 : Filter.Tendsto (fun k ↦ f (ψ k) ((toWeakSpace ℝ X₀).symm z.1))
            Filter.atTop (nhds 0) := by
          have hw' := ((WeakDual.eval_continuous ((toWeakSpace ℝ X₀).symm z.1)).tendsto 0).comp
            (hw0.comp hψ.tendsto_atTop)
          exact hw'
        refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using h0.norm)
        change ‖sgn k * f (ψ k) ((toWeakSpace ℝ X₀).symm z.1)‖ ≤
          ‖f (ψ k) ((toWeakSpace ℝ X₀).symm z.1)‖
        have hsgn : |sgn k| = 1 := by simp only [sgn]; split_ifs <;> norm_num
        rw [norm_mul, Real.norm_eq_abs, hsgn, one_mul]
      obtain ⟨s, w, hw, hsum, hcomb⟩ :=
        exists_convex_sup_lt_of_pointwise_tendsto_zero hg_bdd hg_pt (half_pos hε)
      let h : StrongDual ℝ X₀ := ∑ k ∈ s, (w k * sgn k) • f (ψ k)
      have hh_K₀ (x : X₀) (hx : x ∈ K₀) : |h x| ≤ ε / 2 := by
        let z : L₀ := ⟨toWeakSpace ℝ X₀ x, subset_closure (mem_image_of_mem _ hx)⟩
        have h1 := (hcomb z).le
        have heq : (∑ k ∈ s, w k * g k z) = h x := by
          simp [h, g, z, mul_assoc]
        rwa [heq] at h1
      have hh_conv : _root_.convexHull ℝ K₀ ⊆ {x : X₀ | |h x| ≤ ε / 2} := by
        refine convexHull_min hh_K₀ fun x₁ _ x₂ _ a b ha hb hab ↦ ?_
        simp only [Set.mem_ofPred, map_add, map_smul, smul_eq_mul] at *
        calc |a * h x₁ + b * h x₂| ≤ |a * h x₁| + |b * h x₂| := abs_add_le _ _
          _ = a * |h x₁| + b * |h x₂| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * (ε / 2) + b * (ε / 2) := add_le_add
            (mul_le_mul_of_nonneg_left ‹_› ha) (mul_le_mul_of_nonneg_left ‹_› hb)
          _ = ε / 2 := by linear_combination (ε / 2) * hab
      have hΦh : ε ≤ Φ h := by
        have heq : Φ h = ∑ k ∈ s, w k * |Φ (f (ψ k))| := by
          simp only [h, map_sum, map_smul, smul_eq_mul, sgn]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs with hk
          · rw [mul_one, abs_of_nonneg hk]
          · rw [mul_neg_one, abs_of_neg (not_le.mp hk)]; ring
        rw [heq]
        calc ε = (∑ k ∈ s, w k) * ε := by rw [hsum, one_mul]
          _ = ∑ k ∈ s, w k * ε := Finset.sum_mul _ _ _
          _ ≤ ∑ k ∈ s, w k * |Φ (f (ψ k))| := Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_left (hψε k) (hw k hk)
      let U : Set (WeakDual ℝ (StrongDual ℝ X₀)) := {ψ' | |ψ' h - φ h| < ε / 2}
      have hU : IsOpen U :=
        isOpen_lt ((WeakDual.eval_continuous h).sub continuous_const).norm continuous_const
      have hφU : φ ∈ U := by simp [U, half_pos hε]
      obtain ⟨_, hvU, _, ⟨v, hv_conv, rfl⟩, rfl⟩ := mem_closure_iff.mp hφ U hU hφU
      have hdiff : |h v - Φ h| < ε / 2 := by
        simpa [U, Jw, Φ, NormedSpace.inclusionInDoubleDualWeak_apply] using hvU
      have hv : |h v| ≤ ε / 2 := hh_conv hv_conv
      have htri : |Φ h| ≤ |h v| + |h v - Φ h| := by
        calc |Φ h| = |h v - (h v - Φ h)| := by ring_nf
          _ ≤ |h v| + |h v - Φ h| := abs_sub _ _
      linarith [le_abs_self (Φ h)]
    obtain ⟨x₀, hx₀⟩ := exists_apply_eq_of_weakStar_seqContinuous Φ hΦ_seq
    have hΦ_mem : Φ ∈ Set.range (NormedSpace.inclusionInDoubleDual ℝ X₀) :=
      ⟨x₀, by ext f; exact (hx₀ f).symm⟩
    have hφ_mem :=
      (NormedSpace.toWeakDual_mem_range_inclusionInDoubleDualWeak_iff ℝ X₀ Φ).mpr hΦ_mem
    simpa [Φ, WeakDual.toWeakDual_toStrongDual] using hφ_mem
  have hconv_wcomp : IsCompact (closure (toWeakSpace ℝ X₀ '' _root_.convexHull ℝ K₀)) :=
    NormedSpace.isCompact_closure_weakSpace_of_isBounded ℝ X₀ _ hconv_bdd hrange
  obtain ⟨x₀, σ, hσ_mono, hu_weak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hconv_wcomp hu_conv
  refine ⟨(x₀ : Y), σ, hσ_mono, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun F ↦ ?_⟩
  have hF := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak (F.comp X₀.subtypeL)
  simpa using hF

/-- **Krein's theorem** (symmetric closed convex hull form): the symmetric closed convex hull
`closure (convexHull ℝ (K ∪ -K))` of a relatively weakly compact subset of a real Banach space
is relatively weakly compact. -/
theorem isCompact_closure_toWeakSpace_convexHull_symm {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {K : Set Y}
    (hK : IsCompact (closure (toWeakSpace ℝ Y '' K))) :
    IsCompact (closure (toWeakSpace ℝ Y '' _root_.closure (_root_.convexHull ℝ (K ∪ -K)))) :=
  isCompact_closure_toWeakSpace_closure
    (isCompact_closure_toWeakSpace_convexHull
      (isCompact_closure_toWeakSpace_union hK (isCompact_closure_toWeakSpace_neg hK)))

end Krein

end Papers.arxiv_2401_08792
