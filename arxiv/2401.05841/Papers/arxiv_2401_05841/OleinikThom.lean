module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Brüning, Anne Driemel, Alperen
   Ergür, Heiko Röglin, "On the number of iterations of the DBA algorithm", arXiv:2401.05841,
   https://arxiv.org/abs/2401.05841. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2401_05841.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Papers.arxiv_2401_05841.MilnorBound
import Papers.arxiv_2401_05841.SingleQuadratic
import Papers.arxiv_2401_05841.WarrenArrangement
import Papers.arxiv_2401_05841.WeakBezout
import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.Topology.ConnectedComponents

/-!
# Oleinik–Petrovsky–Thom–Milnor Bound for Quadratic Polynomials (`arXiv:2401.05841`)

This module proves **Theorem `thm:oleinik`** (`main.tex:192-194`) unconditionally under standard
Lean axioms: for any `N ≥ 1` quadratic polynomials `Q_1, ..., Q_N` in `s ≥ 1` real variables, the
number of semi-algebraically connected components of all realizable sign conditions of
`Q_1, ..., Q_N` on `ℝ^s` is `O((2N)^s)`.

## Main results

* `oleinik_petrovsky_thom_milnor_quadratic`: Theorem `thm:oleinik` (`main.tex:192-194`) for
  `Q : Fin N → MvPolynomial (Fin s) ℝ` (`1 ≤ s`, `1 ≤ N`).
* `oleinik_petrovsky_thom_milnor_quadratic_fintype`: Fintype-indexed corollary used directly for
  the warping-path difference family `warpingDiffFamily` on `(Fin k × Fin d) → ℝ`.
-/

public section

namespace Papers.arxiv_2401_05841

open scoped BigOperators ContDiff Topology
open Set Filter MeasureTheory

/-! ### Part 3: Two-Scale General-Position Reduction for Realizable Sign Conditions -/

/-- Every family `Q : Fin N → MvPolynomial (Fin s) ℝ` of degree `≤ 2` can be perturbed to a
general-position family `P : Fin (4 * N + 1) → MvPolynomial (Fin s) ℝ` of degree `≤ 2` whose
complement `ℝ^s \ ⋃ a, {P a = 0}` has at least as many connected components as
`signConditionComponents Q`. -/
private theorem reduce_signConditions_to_general_position {s N : ℕ} (_hs : 1 ≤ s) (hN : 1 ≤ N)
    (Q : Fin N → MvPolynomial (Fin s) ℝ) (hdeg : ∀ i, (Q i).totalDegree ≤ 2) :
    ∃ P : Fin (4 * N + 1) → MvPolynomial (Fin s) ℝ,
      IsGeneralPosition P ∧
      (∀ a, (P a).totalDegree ≤ 2) ∧
      (signConditionComponents Q).ncard ≤
        (connectedComponentIn (strataOpenSet P ∅ Finset.univ) ''
          strataOpenSet P ∅ Finset.univ).ncard := by
  have hfin_Q : (signConditionComponents Q).Finite := finite_signConditionComponents Q
  set K := (signConditionComponents Q).ncard
  by_cases hK0 : K = 0
  · -- Pick any general-position shift of `Q` (even simpler: `(0 : ℕ) ≤ ...` holds for any `P`!)
    -- Just construct a trivial general-position family `P` of constants `1`:
    refine ⟨fun _ ↦ MvPolynomial.C 1, ?_, fun _ ↦ by simp, by omega⟩
    rw [isGeneralPosition_iff]
    intro I x hx
    by_cases hI : I = ∅
    · subst hI; intro v; exact ⟨0, funext fun ⟨_, ha⟩ ↦ absurd ha (Finset.notMem_empty _)⟩
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hI
      have := hx a ha; simp at this
  have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
  -- Enumerate the `K` components `C : Fin K → Set (Fin s → ℝ)` with points `p r ∈ C r`.
  have hcardK : hfin_Q.toFinset.card = K := (Set.ncard_eq_toFinset_card _ hfin_Q).symm
  let eK : Fin K ≃ hfin_Q.toFinset := (Fintype.equivFinOfCardEq (by simp [hcardK])).symm
  let C : Fin K → Set (Fin s → ℝ) := fun r ↦ (eK r).1
  have hC_mem : ∀ r, C r ∈ signConditionComponents Q := fun r ↦ hfin_Q.mem_toFinset.mp (eK r).2
  have hC_inj : Function.Injective C := fun r₁ r₂ h ↦ eK.injective (Subtype.ext h)
  have hC_ne : ∀ r, (C r).Nonempty := fun r ↦
    (mem_signConditionComponents_isSemiAlgebraicallyConnected Q (hC_mem r)).1
  choose p hp_mem using hC_ne
  let ε : Fin K → Fin N → SignType := fun r ↦ polySignVector Q (p r)
  have hC_eq : ∀ r, C r = connectedComponentIn (signConditionSet Q (ε r)) (p r) := by
    intro r
    obtain ⟨x, hx⟩ := mem_signConditionComponents_iff.mp (hC_mem r)
    have hp_in : p r ∈ connectedComponentIn (signConditionSet Q (polySignVector Q x)) x :=
      hx ▸ hp_mem r
    have hε_eq : ε r = polySignVector Q x :=
      mem_signConditionSet_iff.mp (connectedComponentIn_subset _ _ hp_in)
    rw [hx, hε_eq, connectedComponentIn_eq hp_in]
  -- Choose `R_lo`, `R_hi = R_lo + 1`, and `η_lo = η_hi / 2 < η_hi`.
  let rad : Fin K → ℝ := fun r ↦ √(∑ j : Fin s, (p r j) ^ 2)
  have hrad_ne : (Finset.univ.image rad).Nonempty :=
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩).image rad
  let R_lo : ℝ := 1 + (Finset.univ.image rad).max' hrad_ne
  let R_hi : ℝ := R_lo + 1
  have hR_lo_pos : 0 < R_lo := by
    have h0 : 0 ≤ (Finset.univ.image rad).max' hrad_ne :=
      le_trans (Real.sqrt_nonneg _)
        (Finset.le_max' _ (rad ⟨0, by omega⟩) (Finset.mem_image_of_mem rad (Finset.mem_univ _)))
    dsimp only [R_lo]; linarith
  have hp_rad : ∀ r : Fin K, ∑ j : Fin s, (p r j) ^ 2 < R_lo ^ 2 := by
    intro r
    have hle : rad r ≤ (Finset.univ.image rad).max' hrad_ne :=
      Finset.le_max' _ (rad r) (Finset.mem_image_of_mem rad (Finset.mem_univ r))
    have hlt : √(∑ j : Fin s, (p r j) ^ 2) < R_lo := by dsimp only [R_lo, rad] at hle ⊢; linarith
    have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  let nzVals : Finset ℝ :=
    insert 1 ((Finset.univ.product Finset.univ |>.image fun pair : Fin K × Fin N ↦
      |MvPolynomial.eval (p pair.1) (Q pair.2)|).filter (fun v ↦ 0 < v))
  have hnz_ne : nzVals.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let η_hi : ℝ := nzVals.min' hnz_ne
  have hη_hi_pos : 0 < η_hi := by
    have hmem := Finset.min'_mem nzVals hnz_ne
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · linarith
    · exact (Finset.mem_filter.mp h2).2
  let η_lo : ℝ := η_hi / 2
  have hη_lo_pos : 0 < η_lo := by dsimp only [η_lo]; linarith
  have hη_lo_lt : η_lo < η_hi := by dsimp only [η_lo]; linarith
  have hp_nz : ∀ (r : Fin K) (i : Fin N), MvPolynomial.eval (p r) (Q i) ≠ 0 →
      η_hi ≤ |MvPolynomial.eval (p r) (Q i)| := by
    intro r i hne
    refine Finset.min'_le nzVals _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_,
      abs_pos.mpr hne⟩))
    exact Finset.mem_image.mpr ⟨(r, i), Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_univ _⟩, rfl⟩
  -- Compact truncated realization sets `Z σ` and disjoint compact pieces `K_r = Z (ε r) ∩ C r`.
  let Z : (Fin N → SignType) → Set (Fin s → ℝ) := fun σ ↦
    {x | (∑ j : Fin s, (x j) ^ 2 ≤ R_hi ^ 2) ∧
      (∀ i, σ i = 0 → MvPolynomial.eval x (Q i) = 0) ∧
      (∀ i, σ i = 1 → η_lo ≤ MvPolynomial.eval x (Q i)) ∧
      (∀ i, σ i = -1 → MvPolynomial.eval x (Q i) ≤ -η_lo)}
  have hZ_sub_ball : ∀ σ, Z σ ⊆ Metric.closedBall 0 R_hi := by
    intro σ x hx
    rw [Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (by dsimp [R_hi]; linarith)]
    intro j
    have hsq : (x j) ^ 2 ≤ R_hi ^ 2 :=
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans hx.1
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (x j), sq_abs (x j), show 0 ≤ R_hi by dsimp [R_hi]; linarith]
  have hsign_pos : ∀ {y : ℝ}, SignType.sign y = 1 → 0 < y := fun {y} hy ↦ by
    rcases lt_trichotomy y 0 with h | h | h
    · rw [sign_neg h] at hy; exact absurd hy (by decide)
    · rw [h, sign_zero] at hy; exact absurd hy (by decide)
    · exact h
  have hsign_neg : ∀ {y : ℝ}, SignType.sign y = -1 → y < 0 := fun {y} hy ↦ by
    rcases lt_trichotomy y 0 with h | h | h
    · exact h
    · rw [h, sign_zero] at hy; exact absurd hy (by decide)
    · rw [sign_pos h] at hy; exact absurd hy (by decide)
  have hcont_sum : ∀ {ι : Type} (S : Finset ι) (f : ι → (Fin s → ℝ) → ℝ),
      (∀ i ∈ S, Continuous (f i)) → Continuous (fun x ↦ ∑ i ∈ S, f i x) := by
    intro ι S f hf
    classical
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        funext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hZ_closed : ∀ σ, IsClosed (Z σ) := by
    intro σ
    have h1 : IsClosed {x : Fin s → ℝ | ∑ j : Fin s, (x j) ^ 2 ≤ R_hi ^ 2} :=
      isClosed_le (hcont_sum Finset.univ _ fun j _ ↦ (continuous_apply j).pow 2) continuous_const
    have h2 : IsClosed {x : Fin s → ℝ | ∀ i, σ i = 0 → MvPolynomial.eval x (Q i) = 0} := by
      have : {x : Fin s → ℝ | ∀ i, σ i = 0 → MvPolynomial.eval x (Q i) = 0} =
          ⋂ i : Fin N, ⋂ (_ : σ i = 0), {x | MvPolynomial.eval x (Q i) = 0} := by ext x; simp
      rw [this]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_singleton.preimage (contDiff_mvPolynomial_eval (Q i)).continuous
    have h3 : IsClosed {x : Fin s → ℝ | ∀ i, σ i = 1 → η_lo ≤ MvPolynomial.eval x (Q i)} := by
      have : {x : Fin s → ℝ | ∀ i, σ i = 1 → η_lo ≤ MvPolynomial.eval x (Q i)} =
          ⋂ i : Fin N, ⋂ (_ : σ i = 1), {x | η_lo ≤ MvPolynomial.eval x (Q i)} := by ext x; simp
      rw [this]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (contDiff_mvPolynomial_eval (Q i)).continuous
    have h4 : IsClosed {x : Fin s → ℝ | ∀ i, σ i = -1 → MvPolynomial.eval x (Q i) ≤ -η_lo} := by
      have : {x : Fin s → ℝ | ∀ i, σ i = -1 → MvPolynomial.eval x (Q i) ≤ -η_lo} =
          ⋂ i : Fin N, ⋂ (_ : σ i = -1), {x | MvPolynomial.eval x (Q i) ≤ -η_lo} := by ext x; simp
      rw [this]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_le (contDiff_mvPolynomial_eval (Q i)).continuous continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hZ_comp : ∀ σ, IsCompact (Z σ) := fun σ ↦
    (isCompact_closedBall 0 R_hi).of_isClosed_subset (hZ_closed σ) (hZ_sub_ball σ)
  have hZ_sub_S : ∀ σ, Z σ ⊆ signConditionSet Q σ := by
    intro σ x hx
    rw [mem_signConditionSet_iff]
    funext i
    rw [polySignVector_apply]
    cases hσ : σ i with
    | zero => rw [hx.2.1 i hσ]; simp
    | pos => exact sign_pos (lt_of_lt_of_le hη_lo_pos (hx.2.2.1 i hσ))
    | neg => exact sign_neg (lt_of_le_of_lt (hx.2.2.2 i hσ) (by linarith))
  -- Define compact pieces `Kr r := Z (ε r) ∩ C r` and separating open sets `V r`!
  let Kr : Fin K → Set (Fin s → ℝ) := fun r ↦ Z (ε r) ∩ C r
  have hp_in_Kr : ∀ r, p r ∈ Kr r := by
    intro r
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hp_mem r⟩
    · have := hp_rad r; dsimp only [R_hi]; nlinarith
    · intro i h0
      rw [show ε r i = SignType.sign (MvPolynomial.eval (p r) (Q i)) from
        polySignVector_apply Q (p r) i] at h0
      exact sign_eq_zero_iff.mp h0
    · intro i h1
      rw [show ε r i = SignType.sign (MvPolynomial.eval (p r) (Q i)) from
        polySignVector_apply Q (p r) i] at h1
      have hpos : 0 < MvPolynomial.eval (p r) (Q i) := hsign_pos h1
      have hge := hp_nz r i hpos.ne'
      rw [abs_of_pos hpos] at hge; linarith
    · intro i hneg
      rw [show ε r i = SignType.sign (MvPolynomial.eval (p r) (Q i)) from
        polySignVector_apply Q (p r) i] at hneg
      have hlt : MvPolynomial.eval (p r) (Q i) < 0 := hsign_neg hneg
      have hge := hp_nz r i hlt.ne
      rw [abs_of_neg hlt] at hge; linarith
  have hKr_closed : ∀ r, IsClosed (Kr r) := by
    intro r
    have hprS : p r ∈ signConditionSet Q (ε r) := mem_signConditionSet_iff.mpr rfl
    have hcl : IsClosed (connectedComponent (⟨p r, hprS⟩ : signConditionSet Q (ε r))) :=
      isClosed_connectedComponent
    rw [isClosed_induced_iff] at hcl
    obtain ⟨F, hFc, hFeq⟩ := hcl
    have hCeq : C r = signConditionSet Q (ε r) ∩ F := by
      rw [hC_eq r, connectedComponentIn_eq_image hprS]
      ext x
      constructor
      · rintro ⟨⟨y, hyS⟩, hyc, rfl⟩
        rw [← hFeq] at hyc
        exact ⟨hyS, hyc⟩
      · rintro ⟨hxS, hxF⟩
        exact ⟨⟨x, hxS⟩, by rw [← hFeq]; exact hxF, rfl⟩
    have hKeq : Kr r = Z (ε r) ∩ F := by
      ext x
      simp only [Kr, hCeq, mem_inter_iff]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hZ_sub_S _ h1, h3⟩⟩
    rw [hKeq]
    exact (hZ_closed (ε r)).inter hFc
  have hKr_disj : ∀ r₁ r₂, ε r₁ = ε r₂ → r₁ ≠ r₂ → Disjoint (Kr r₁) (Kr r₂) := by
    intro r₁ r₂ hε hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 := hx₁.2; have h2 := hx₂.2
    rw [hC_eq r₁] at h1; rw [hC_eq r₂, ← hε] at h2
    have hCe : C r₁ = C r₂ := by
      rw [hC_eq r₁, hC_eq r₂, ← hε]
      exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
    exact hne (hC_inj hCe)
  have hZ_eq_union : ∀ σ, Z σ = ⋃ (r : Fin K) (_ : ε r = σ), Kr r := by
    intro σ
    ext x
    constructor
    · intro hxZ
      have hxS : x ∈ signConditionSet Q σ := hZ_sub_S σ hxZ
      have hmem : connectedComponentIn (signConditionSet Q σ) x ∈ hfin_Q.toFinset :=
        hfin_Q.mem_toFinset.mpr (mem_signConditionComponents_iff.mpr
          ⟨x, by rw [mem_signConditionSet_iff.mp hxS]⟩)
      let r : Fin K := eK.symm ⟨connectedComponentIn (signConditionSet Q σ) x, hmem⟩
      have hCr : C r = connectedComponentIn (signConditionSet Q σ) x := by simp [C, r]
      have hεr : ε r = σ := by
        have : p r ∈ connectedComponentIn (signConditionSet Q σ) x := hCr ▸ hp_mem r
        exact mem_signConditionSet_iff.mp (connectedComponentIn_subset _ _ this)
      refine Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨hεr, ?_, ?_⟩⟩
      · rw [hεr]; exact hxZ
      · rw [hCr]; exact mem_connectedComponentIn hxS
    · intro hx
      obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hx
      obtain ⟨rfl, hxK⟩ := Set.mem_iUnion.mp hr
      exact hxK.1
  let otherKr (r : Fin K) : Set (Fin s → ℝ) :=
    ⋃ r' ∈ Finset.univ.filter (fun r' : Fin K ↦ ε r' = ε r ∧ r' ≠ r), Kr r'
  have hotherKr_closed : ∀ r, IsClosed (otherKr r) := fun r ↦
    isClosed_biUnion_finset fun r' _ ↦ hKr_closed r'
  classical
  let V : Fin K → Set (Fin s → ℝ) := fun r ↦
    if (otherKr r).Nonempty then
      {x | Metric.infDist x (Kr r) < Metric.infDist x (otherKr r)}
    else Set.univ
  have hV_open : ∀ r, IsOpen (V r) := fun r ↦ by
    dsimp only [V]; split_ifs
    · exact isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _)
    · exact isOpen_univ
  have hKr_sub_V : ∀ r, Kr r ⊆ V r := by
    intro r x hx
    dsimp only [V]; split_ifs with hne
    · change Metric.infDist x (Kr r) < Metric.infDist x (otherKr r)
      rw [Metric.infDist_zero_of_mem hx]
      refine ((hotherKr_closed r).notMem_iff_infDist_pos hne).mp fun hx' ↦ ?_
      obtain ⟨r', hr', hxK'⟩ := Set.mem_iUnion₂.mp hx'
      obtain ⟨hε', hne'⟩ := (Finset.mem_filter.mp hr').2
      exact Set.disjoint_left.mp (hKr_disj r' r hε' hne') hxK' hx
    · exact mem_univ x
  have hV_disj : ∀ r₁ r₂, ε r₁ = ε r₂ → r₁ ≠ r₂ → Disjoint (V r₁) (V r₂) := by
    intro r₁ r₂ hε hne
    have hne1 : (otherKr r₁).Nonempty :=
      ⟨p r₂, Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hε.symm, hne.symm⟩)
        (hp_in_Kr r₂)⟩
    have hne2 : (otherKr r₂).Nonempty :=
      ⟨p r₁, Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hε, hne⟩) (hp_in_Kr r₁)⟩
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [V, hne1, hne2, ↓reduceIte, mem_ofPred_eq] at hx₁ hx₂
    have h1 : Metric.infDist x (otherKr r₁) ≤ Metric.infDist x (Kr r₂) :=
      Metric.infDist_le_infDist_of_subset
        (Set.subset_biUnion_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hε.symm, hne.symm⟩))
        ⟨p r₂, hp_in_Kr r₂⟩
    have h2 : Metric.infDist x (otherKr r₂) ≤ Metric.infDist x (Kr r₁) :=
      Metric.infDist_le_infDist_of_subset
        (Set.subset_biUnion_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hε, hne⟩))
        ⟨p r₁, hp_in_Kr r₁⟩
    linarith
  -- Find a uniform positive threshold `δ_0 > 0` separating all zero-coordinates on `A σ`!
  have hδ_exists : ∀ r₀ : Fin K, ∃ δ > 0, ∀ x : Fin s → ℝ,
      (∑ j : Fin s, (x j) ^ 2 ≤ R_hi ^ 2) →
      (∀ i, ε r₀ i = 1 → η_lo ≤ MvPolynomial.eval x (Q i)) →
      (∀ i, ε r₀ i = -1 → MvPolynomial.eval x (Q i) ≤ -η_lo) →
      (∀ i, ε r₀ i = 0 → |MvPolynomial.eval x (Q i)| < δ) →
      x ∈ ⋃ r ∈ Finset.univ.filter (fun r : Fin K ↦ ε r = ε r₀), V r := by
    intro r₀
    let σ := ε r₀
    let Uσ : Set (Fin s → ℝ) := ⋃ r ∈ Finset.univ.filter (fun r : Fin K ↦ ε r = σ), V r
    let Aσ : Set (Fin s → ℝ) :=
      {x | (∑ j : Fin s, (x j) ^ 2 ≤ R_hi ^ 2) ∧
        (∀ i, σ i = 1 → η_lo ≤ MvPolynomial.eval x (Q i)) ∧
        (∀ i, σ i = -1 → MvPolynomial.eval x (Q i) ≤ -η_lo)} \ Uσ
    have hAσ_closed : IsClosed Aσ := by
      have h1 : IsClosed {x : Fin s → ℝ | ∑ j : Fin s, (x j) ^ 2 ≤ R_hi ^ 2} :=
        isClosed_le (hcont_sum Finset.univ _ fun j _ ↦ (continuous_apply j).pow 2) continuous_const
      have h3 : IsClosed {x : Fin s → ℝ | ∀ i, σ i = 1 → η_lo ≤ MvPolynomial.eval x (Q i)} := by
        have : {x : Fin s → ℝ | ∀ i, σ i = 1 → η_lo ≤ MvPolynomial.eval x (Q i)} =
            ⋂ i : Fin N, ⋂ (_ : σ i = 1), {x | η_lo ≤ MvPolynomial.eval x (Q i)} := by ext x; simp
        rw [this]
        exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
          isClosed_le continuous_const (contDiff_mvPolynomial_eval (Q i)).continuous
      have h4 : IsClosed {x : Fin s → ℝ | ∀ i, σ i = -1 → MvPolynomial.eval x (Q i) ≤ -η_lo} := by
        have : {x : Fin s → ℝ | ∀ i, σ i = -1 → MvPolynomial.eval x (Q i) ≤ -η_lo} =
            ⋂ i : Fin N, ⋂ (_ : σ i = -1), {x | MvPolynomial.eval x (Q i) ≤ -η_lo} := by ext x; simp
        rw [this]
        exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
          isClosed_le (contDiff_mvPolynomial_eval (Q i)).continuous continuous_const
      exact (h1.inter (h3.inter h4)).sdiff (isOpen_biUnion fun r _ ↦ hV_open r)
    have hAσ_comp : IsCompact Aσ := by
      refine (isCompact_closedBall 0 R_hi).of_isClosed_subset hAσ_closed fun x hx ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right,
        pi_norm_le_iff_of_nonneg (by dsimp [R_hi]; linarith)]
      intro j
      have hsq : (x j) ^ 2 ≤ R_hi ^ 2 :=
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans hx.1.1
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (x j), sq_abs (x j), show 0 ≤ R_hi by dsimp [R_hi]; linarith]
    let fsum : (Fin s → ℝ) → ℝ := fun x ↦
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ σ i = 0), (MvPolynomial.eval x (Q i)) ^ 2
    have hfsum_pos : ∀ x ∈ Aσ, 0 < fsum x := by
      intro x hx
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun h0 ↦ ?_
      have hzeros : ∀ i, σ i = 0 → MvPolynomial.eval x (Q i) = 0 := by
        intro i hi
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h0.symm i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
        exact sq_eq_zero_iff.mp this
      have hxZ : x ∈ Z σ := ⟨hx.1.1, hzeros, hx.1.2.1, hx.1.2.2⟩
      rw [hZ_eq_union σ] at hxZ
      obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hxZ
      obtain ⟨hεr, hxKr⟩ := Set.mem_iUnion.mp hr
      exact hx.2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ r,
        hεr⟩) (hKr_sub_V r hxKr))
    obtain ⟨μ, hμ_pos, hμ_le⟩ : ∃ μ > 0, ∀ x ∈ Aσ, μ ≤ fsum x := by
      by_cases hne : Aσ.Nonempty
      · have hcont : Continuous fsum :=
          hcont_sum _ _ fun i _ ↦ (contDiff_mvPolynomial_eval (Q i)).continuous.pow 2
        obtain ⟨x₀, hx₀, hmin⟩ := hAσ_comp.exists_isMinOn hne hcont.continuousOn
        exact ⟨fsum x₀, hfsum_pos x₀ hx₀, fun x hx ↦ hmin hx⟩
      · exact ⟨1, zero_lt_one, fun x hx ↦ absurd ⟨x, hx⟩ hne⟩
    let δ : ℝ := √(μ / ((N : ℝ) + 1))
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    refine ⟨δ, hδ_pos, fun x hxR hx1 hx2 hx0 ↦ ?_⟩
    by_contra hxnot
    have hxA : x ∈ Aσ := ⟨⟨hxR, hx1, hx2⟩, hxnot⟩
    have hle := hμ_le x hxA
    have hlt : fsum x < μ := by
      have hsum_le : fsum x ≤ (N : ℝ) * δ ^ 2 := by
        calc fsum x
            ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin N ↦ σ i = 0), δ ^ 2 :=
              Finset.sum_le_sum fun i hi ↦ by
                have hlti := hx0 i (Finset.mem_filter.mp hi).2
                rw [← sq_abs]
                exact (pow_lt_pow_left₀ hlti (abs_nonneg _) (by decide : 2 ≠ 0)).le
          _ = ((Finset.univ.filter (fun i : Fin N ↦ σ i = 0)).card : ℝ) * δ ^ 2 := by simp
          _ ≤ (N : ℝ) * δ ^ 2 := by
              have hc : (Finset.univ.filter (fun i : Fin N ↦ σ i = 0)).card ≤ N :=
                (Finset.card_filter_le _ _).trans (by simp)
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
      have hδsq : δ ^ 2 = μ / ((N : ℝ) + 1) := Real.sq_sqrt (by positivity)
      rw [hδsq] at hsum_le
      have hlt2 : (N : ℝ) * (μ / ((N : ℝ) + 1)) < μ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      linarith
    linarith
  choose δr hδr_pos hδr_spec using hδ_exists
  let δ₀ : ℝ := min (η_lo / 2) ((Finset.univ.image δr).min'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩ |>.image _))
  have hδ₀_pos : 0 < δ₀ := by
    refine lt_min (by linarith) ?_
    obtain ⟨r, -, hr⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image δr) _)
    rw [← hr]; exact hδr_pos r
  have hδ₀_le : ∀ r : Fin K, δ₀ ≤ δr r := fun r ↦
    (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)))
  have hδ₀_lt_η : δ₀ < η_lo := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  -- Build the `4 * N + 1` base polynomials `B` and their open shift intervals `intv`!
  let M : ℕ := 4 * N + 1
  let B : Fin M → MvPolynomial (Fin s) ℝ := fun a ↦
    if ha0 : a.val = 0 then ∑ j : Fin s, (MvPolynomial.X j) ^ 2
    else Q ⟨(a.val - 1) % N, Nat.mod_lt _ hN⟩
  let lo : Fin M → ℝ := fun a ↦
    if a.val = 0 then R_lo ^ 2
    else if a.val ≤ N then η_lo
    else if a.val ≤ 2 * N then -η_hi
    else if a.val ≤ 3 * N then 0
    else -δ₀
  let hi : Fin M → ℝ := fun a ↦
    if a.val = 0 then R_hi ^ 2
    else if a.val ≤ N then η_hi
    else if a.val ≤ 2 * N then -η_lo
    else if a.val ≤ 3 * N then δ₀
    else 0
  have hlo_lt_hi : ∀ a : Fin M, lo a < hi a := by
    intro a; dsimp only [lo, hi]
    split_ifs
    · dsimp only [R_hi]; nlinarith
    · exact hη_lo_lt
    · linarith
    · exact hδ₀_pos
    · linarith
  let Box : Set (Fin M → ℝ) := Set.univ.pi fun a ↦ Ioo (lo a) (hi a)
  have hBox_pos : volume Box ≠ 0 := by
    rw [MeasureTheory.volume_pi_pi]
    refine Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hlo_lt_hi a))).ne'
  -- For EVERY subset `I : Finset (Fin M)`, critical values of `x ↦ (eval x (B a))_{a ∈ I}`
  -- form a measure-zero cylinder inside `Box`!
  let Bad (I : Finset (Fin M)) : Set (Fin M → ℝ) :=
    {c ∈ Box | ∃ x : Fin s → ℝ, (∀ a ∈ I, MvPolynomial.eval x (B a) = c a) ∧
      ¬Function.Surjective (fderiv ℝ (fun y (a : I) ↦ MvPolynomial.eval y (B a)) x)}
  have hBad_null : ∀ I : Finset (Fin M), volume (Bad I) = 0 := by
    intro I
    let p : Fin M → Prop := fun a ↦ a ∈ I
    let _ : MeasureSpace (Subtype p → ℝ) :=
      @MeasureSpace.pi (Subtype p) (Subtype.fintype p) (fun _ ↦ ℝ) (fun _ ↦ Real.measureSpace)
    let FI : (Fin s → ℝ) → (Subtype p → ℝ) := fun x a ↦ MvPolynomial.eval x (B a.1)
    have hFI_smooth : ContDiff ℝ ∞ FI :=
      contDiff_pi.mpr fun a ↦ contDiff_mvPolynomial_eval (B a.1)
    let CritI : Set (Subtype p → ℝ) :=
      FI '' {x | ¬Function.Surjective (fderiv ℝ FI x)}
    have hCritI_null : (volume : Measure (Subtype p → ℝ)) CritI = 0 :=
      hFI_smooth.addHaar_image_criticalPoints_eq_zero (ν := volume) (WithTop.coe_le_coe.mpr le_top)
    -- Transport via `MeasurableEquiv.piEquivPiSubtypeProd`!
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M ↦ ℝ) p
    have hmp := MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Fin M ↦ ℝ) p
    let restBox : Set ({a : Fin M // ¬p a} → ℝ) :=
      Set.univ.pi fun a ↦ Ioo (lo a.1) (hi a.1)
    have hsub : Bad I ⊆ e ⁻¹' (CritI ×ˢ restBox) := by
      intro c ⟨hcBox, x, hxEq, hxCrit⟩
      refine ⟨⟨x, hxCrit, funext fun a ↦ hxEq a.1 a.2⟩, fun a _ ↦ hcBox a.1 (mem_univ _)⟩
    have hprod_null : (volume : Measure ((Subtype p → ℝ) × ({a : Fin M // ¬p a} → ℝ)))
        (CritI ×ˢ restBox) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, hCritI_null, zero_mul]
    exact measure_mono_null hsub (hmp.preimage_null hprod_null)
  have hUnion_null : volume (⋃ I : Finset (Fin M), Bad I) = 0 :=
    measure_iUnion_null hBad_null
  have hne_c : (Box \ ⋃ I : Finset (Fin M), Bad I).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hBox_pos (measure_mono_null hemp hUnion_null)
  obtain ⟨c, hcBox, hcGood⟩ := hne_c
  let P : Fin M → MvPolynomial (Fin s) ℝ := fun a ↦ B a - MvPolynomial.C (c a)
  refine ⟨P, ?_, ?_, ?_⟩
  · -- General position of `P`:
    rw [isGeneralPosition_iff]
    intro I x hx
    by_contra hns
    apply hcGood
    refine Set.mem_iUnion.mpr ⟨I, hcBox, x, fun a ha ↦ ?_, ?_⟩
    · have h0 := hx a ha; simp only [P, map_sub, MvPolynomial.eval_C] at h0; linarith
    · have hfeq : (fun y (a : I) ↦ MvPolynomial.eval y (P a)) =
          fun y ↦ (fun a : I ↦ MvPolynomial.eval y (B a)) - (fun a : I ↦ c a) := by
        funext y a; simp [P]
      rw [hfeq] at hns
      have hfd : fderiv ℝ (fun y ↦ (fun a : I ↦ MvPolynomial.eval y (B a)) - (fun a : I ↦ c a)) x =
          fderiv ℝ (fun y (a : I) ↦ MvPolynomial.eval y (B a)) x :=
        (((contDiff_pi.mpr fun a : I ↦ contDiff_mvPolynomial_eval (B a.1)).differentiable
          (by simp) x).hasFDerivAt.sub_const _).fderiv
      rwa [hfd] at hns
  · -- Degree `≤ 2` of every `P a`:
    intro a
    have hsub_deg : (B a - (MvPolynomial.C (c a) : MvPolynomial (Fin s) ℝ)).totalDegree ≤
        max (B a).totalDegree (MvPolynomial.C (c a) : MvPolynomial (Fin s) ℝ).totalDegree := by
      rw [sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (le_max_left _ _) ?_)
      calc (-(MvPolynomial.C (c a) : MvPolynomial (Fin s) ℝ)).totalDegree
          = ((-1 : ℝ) • (MvPolynomial.C (c a) : MvPolynomial (Fin s) ℝ)).totalDegree := by simp
        _ ≤ (MvPolynomial.C (c a) : MvPolynomial (Fin s) ℝ).totalDegree :=
            MvPolynomial.totalDegree_smul_le _ _
        _ ≤ _ := le_max_right _ _
    refine hsub_deg.trans (max_le ?_ (by simp))
    dsimp only [B]
    split_ifs
    · refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
      calc ((MvPolynomial.X j : MvPolynomial (Fin s) ℝ) ^ 2).totalDegree
          ≤ 2 * (MvPolynomial.X j : MvPolynomial (Fin s) ℝ).totalDegree :=
            MvPolynomial.totalDegree_pow _ 2
        _ ≤ 2 := by simp [MvPolynomial.totalDegree_X]
    · exact hdeg _
  · -- Injectivity of `r ↦ connectedComponentIn Ω (p r)` where `Ω = strataOpenSet P ∅ univ`!
    let Ω : Set (Fin s → ℝ) := strataOpenSet P ∅ Finset.univ
    have hfin_Ω : (connectedComponentIn Ω '' Ω).Finite :=
      (isSemialgebraic_strataOpenSet P ∅ Finset.univ).finite_image_connectedComponentIn
    have hc_int : ∀ a : Fin M, lo a < c a ∧ c a < hi a := fun a ↦ hcBox a (mem_univ _)
    -- Helper index constructors into `Fin M` (`M = 4 * N + 1`):
    let i0 : Fin M := ⟨0, by omega⟩
    let ipEta (i : Fin N) : Fin M := ⟨1 + i.val, by omega⟩
    let imEta (i : Fin N) : Fin M := ⟨1 + N + i.val, by omega⟩
    let ipDel (i : Fin N) : Fin M := ⟨1 + 2 * N + i.val, by omega⟩
    let imDel (i : Fin N) : Fin M := ⟨1 + 3 * N + i.val, by omega⟩
    have hB_i0 : B i0 = ∑ j : Fin s, (MvPolynomial.X j) ^ 2 := by simp [B, i0]
    have hB_ipEta : ∀ i : Fin N, B (ipEta i) = Q i := fun i ↦ by
      simp [B, ipEta, Nat.mod_eq_of_lt i.isLt]
    have hB_imEta : ∀ i : Fin N, B (imEta i) = Q i := fun i ↦ by
      have hmod : (1 + N + i.val - 1) % N = i.val := by
        rw [show 1 + N + i.val - 1 = N + i.val by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt i.isLt]
      simp [B, imEta, hmod]
    have hB_ipDel : ∀ i : Fin N, B (ipDel i) = Q i := fun i ↦ by
      have hmod : (1 + 2 * N + i.val - 1) % N = i.val := by
        rw [show 1 + 2 * N + i.val - 1 = i.val + N * 2 by omega, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt i.isLt]
      simp [B, ipDel, hmod]
    have hB_imDel : ∀ i : Fin N, B (imDel i) = Q i := fun i ↦ by
      have hmod : (1 + 3 * N + i.val - 1) % N = i.val := by
        rw [show 1 + 3 * N + i.val - 1 = i.val + N * 3 by omega, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt i.isLt]
      simp [B, imDel, hmod]
    have hc_i0 : R_lo ^ 2 < c i0 ∧ c i0 < R_hi ^ 2 := by simpa [lo, hi, i0] using hc_int i0
    have hc_ipEta : ∀ i : Fin N, η_lo < c (ipEta i) ∧ c (ipEta i) < η_hi := fun i ↦ by
      have h1 : (ipEta i).val ≠ 0 := by dsimp [ipEta]; omega
      have h2 : (ipEta i).val ≤ N := by dsimp [ipEta]; omega
      have h := hc_int (ipEta i); simp only [lo, hi, h1, h2, ↓reduceIte] at h; exact h
    have hc_imEta : ∀ i : Fin N, -η_hi < c (imEta i) ∧ c (imEta i) < -η_lo := fun i ↦ by
      have h1 : (imEta i).val ≠ 0 := by dsimp [imEta]; omega
      have h2 : ¬(imEta i).val ≤ N := by dsimp [imEta]; omega
      have h3 : (imEta i).val ≤ 2 * N := by dsimp [imEta]; omega
      have h := hc_int (imEta i); simp only [lo, hi, h1, h2, h3, ↓reduceIte] at h; exact h
    have hc_ipDel : ∀ i : Fin N, 0 < c (ipDel i) ∧ c (ipDel i) < δ₀ := fun i ↦ by
      have h1 : (ipDel i).val ≠ 0 := by dsimp [ipDel]; omega
      have h2 : ¬(ipDel i).val ≤ N := by dsimp [ipDel]; omega
      have h3 : ¬(ipDel i).val ≤ 2 * N := by dsimp [ipDel]; omega
      have h4 : (ipDel i).val ≤ 3 * N := by dsimp [ipDel]; omega
      have h := hc_int (ipDel i); simp only [lo, hi, h1, h2, h3, h4, ↓reduceIte] at h; exact h
    have hc_imDel : ∀ i : Fin N, -δ₀ < c (imDel i) ∧ c (imDel i) < 0 := fun i ↦ by
      have h1 : (imDel i).val ≠ 0 := by dsimp [imDel]; omega
      have h2 : ¬(imDel i).val ≤ N := by dsimp [imDel]; omega
      have h3 : ¬(imDel i).val ≤ 2 * N := by dsimp [imDel]; omega
      have h4 : ¬(imDel i).val ≤ 3 * N := by dsimp [imDel]; omega
      have h := hc_int (imDel i); simp only [lo, hi, h1, h2, h3, h4, ↓reduceIte] at h; exact h
    -- Every `p r` lies in `Ω`:
    have hp_in_Ω : ∀ r : Fin K, p r ∈ Ω := by
      intro r
      rw [mem_strataOpenSet_iff]
      refine ⟨fun _ ha ↦ absurd ha (Finset.notMem_empty _), fun a _ ↦ ?_⟩
      simp only [P, map_sub, MvPolynomial.eval_C, sub_ne_zero]
      by_cases ha0 : a.val = 0
      · have haeq : a = i0 := Fin.ext ha0
        rw [haeq, hB_i0]
        simp only [map_sum, map_pow, MvPolynomial.eval_X]
        exact (lt_trans (hp_rad r) hc_i0.1).ne
      · let i : Fin N := ⟨(a.val - 1) % N, Nat.mod_lt _ hN⟩
        have hBa : B a = Q i := by simp only [B, ha0, ↓reduceDIte, i]
        rw [hBa]
        have hci := hc_int a
        have hlo_hi_bound : -η_hi < c a ∧ c a < η_hi ∧ c a ≠ 0 := by
          dsimp only [lo, hi] at hci
          split_ifs at hci <;> exact ⟨by linarith, by linarith, by linarith⟩
        by_cases hq0 : MvPolynomial.eval (p r) (Q i) = 0
        · rw [hq0]; exact hlo_hi_bound.2.2.symm
        · have hge := hp_nz r i hq0
          rcases lt_or_gt_of_ne hq0 with hlt | hgt
          · rw [abs_of_neg hlt] at hge; linarith
          · rw [abs_of_pos hgt] at hge; linarith
    -- Helper: on any connected subset `U ⊆ Ω`, the sign of `eval · (P a)` is constant!
    have hsign_const : ∀ {U : Set (Fin s → ℝ)}, IsPreconnected U → U ⊆ Ω →
        ∀ a : Fin M, ∀ x ∈ U, ∀ y ∈ U,
          (0 < MvPolynomial.eval x (P a) → 0 < MvPolynomial.eval y (P a)) ∧
          (MvPolynomial.eval x (P a) < 0 → MvPolynomial.eval y (P a) < 0) := by
      intro U hUc hUΩ a x hx y hy
      have hne0 : ∀ z ∈ U, MvPolynomial.eval z (P a) ≠ 0 := fun z hz ↦
        (mem_strataOpenSet_iff.mp (hUΩ hz)).2 a (Finset.mem_univ a)
      have himg : IsPreconnected ((fun z ↦ MvPolynomial.eval z (P a)) '' U) :=
        hUc.image _ (contDiff_mvPolynomial_eval (P a)).continuous.continuousOn
      constructor
      · intro hxpos
        by_contra hyle
        have hylt : MvPolynomial.eval y (P a) < 0 := lt_of_le_of_ne (not_lt.mp hyle) (hne0 y hy)
        have h0in : (0 : ℝ) ∈ (fun z ↦ MvPolynomial.eval z (P a)) '' U :=
          himg.Icc_subset ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩ ⟨hylt.le, hxpos.le⟩
        obtain ⟨z, hzU, hz0⟩ := h0in
        exact hne0 z hzU hz0
      · intro hxneg
        by_contra hyge
        have hygt : 0 < MvPolynomial.eval y (P a) :=
          lt_of_le_of_ne (not_lt.mp hyge) (hne0 y hy).symm
        have h0in : (0 : ℝ) ∈ (fun z ↦ MvPolynomial.eval z (P a)) '' U :=
          himg.Icc_subset ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨hxneg.le, hygt.le⟩
        obtain ⟨z, hzU, hz0⟩ := h0in
        exact hne0 z hzU hz0
    -- Injectivity of `r ↦ connectedComponentIn Ω (p r)`!
    have hcomp_inj : Function.Injective (fun r : Fin K ↦ connectedComponentIn Ω (p r)) := by
      intro r₁ r₂ heq
      dsimp only at heq
      by_contra hne
      have hp₂_in : p r₂ ∈ connectedComponentIn Ω (p r₁) :=
        heq ▸ mem_connectedComponentIn (hp_in_Ω r₂)
      let U := connectedComponentIn Ω (p r₁)
      have hUc : IsPreconnected U := isPreconnected_connectedComponentIn
      have hUΩ : U ⊆ Ω := connectedComponentIn_subset Ω (p r₁)
      have hp₁_in : p r₁ ∈ U := mem_connectedComponentIn (hp_in_Ω r₁)
      have hε_pos : ∀ r i, ε r i = 1 → 0 < MvPolynomial.eval (p r) (Q i) := fun r i h ↦
        hsign_pos (by rwa [show ε r i = SignType.sign (MvPolynomial.eval (p r) (Q i)) from
          polySignVector_apply Q (p r) i] at h)
      have hε_neg : ∀ r i, ε r i = -1 → MvPolynomial.eval (p r) (Q i) < 0 := fun r i h ↦
        hsign_neg (by rwa [show ε r i = SignType.sign (MvPolynomial.eval (p r) (Q i)) from
          polySignVector_apply Q (p r) i] at h)
      have hε_zero : ∀ r i, ε r i = 0 → MvPolynomial.eval (p r) (Q i) = 0 := fun r i h ↦
        sign_eq_zero_iff.mp (by rwa [show ε r i = SignType.sign (MvPolynomial.eval (p r) (Q i)) from
          polySignVector_apply Q (p r) i] at h)
      by_cases hε : ε r₁ = ε r₂
      · -- Same sign vector `σ = ε r₁ = ε r₂`: `U` stays inside `⋃_{ε r = σ} V r`, impossible!
        have hU_in_V : U ⊆ ⋃ r ∈ Finset.univ.filter (fun r : Fin K ↦ ε r = ε r₁), V r := by
          intro x hx
          refine hδr_spec r₁ x ?_ ?_ ?_ ?_
          · have hp0 : MvPolynomial.eval (p r₁) (P i0) < 0 := by
              simp only [P, hB_i0, map_sub, map_sum, map_pow, MvPolynomial.eval_X,
                MvPolynomial.eval_C]
              linarith [hp_rad r₁, hc_i0.1]
            have hx0 := (hsign_const hUc hUΩ i0 (p r₁) hp₁_in x hx).2 hp0
            simp only [P, hB_i0, map_sub, map_sum, map_pow, MvPolynomial.eval_X,
              MvPolynomial.eval_C] at hx0
            linarith [hc_i0.2]
          · intro i hi1
            have hpos : 0 < MvPolynomial.eval (p r₁) (Q i) := hε_pos r₁ i hi1
            have hge := hp_nz r₁ i hpos.ne'; rw [abs_of_pos hpos] at hge
            have hp_gt : 0 < MvPolynomial.eval (p r₁) (P (ipEta i)) := by
              simp only [P, hB_ipEta, map_sub, MvPolynomial.eval_C]; linarith [(hc_ipEta i).2]
            have hx_gt := (hsign_const hUc hUΩ (ipEta i) (p r₁) hp₁_in x hx).1 hp_gt
            simp only [P, hB_ipEta, map_sub, MvPolynomial.eval_C] at hx_gt
            linarith [(hc_ipEta i).1]
          · intro i him1
            have hneg : MvPolynomial.eval (p r₁) (Q i) < 0 := hε_neg r₁ i him1
            have hge := hp_nz r₁ i hneg.ne; rw [abs_of_neg hneg] at hge
            have hp_lt : MvPolynomial.eval (p r₁) (P (imEta i)) < 0 := by
              simp only [P, hB_imEta, map_sub, MvPolynomial.eval_C]; linarith [(hc_imEta i).1]
            have hx_lt := (hsign_const hUc hUΩ (imEta i) (p r₁) hp₁_in x hx).2 hp_lt
            simp only [P, hB_imEta, map_sub, MvPolynomial.eval_C] at hx_lt
            linarith [(hc_imEta i).2]
          · intro i hi0
            have hq0 : MvPolynomial.eval (p r₁) (Q i) = 0 := hε_zero r₁ i hi0
            have hp_lt : MvPolynomial.eval (p r₁) (P (ipDel i)) < 0 := by
              simp only [P, hB_ipDel, map_sub, MvPolynomial.eval_C, hq0]; linarith [(hc_ipDel i).1]
            have hp_gt : 0 < MvPolynomial.eval (p r₁) (P (imDel i)) := by
              simp only [P, hB_imDel, map_sub, MvPolynomial.eval_C, hq0]; linarith [(hc_imDel i).2]
            have hx_lt := (hsign_const hUc hUΩ (ipDel i) (p r₁) hp₁_in x hx).2 hp_lt
            have hx_gt := (hsign_const hUc hUΩ (imDel i) (p r₁) hp₁_in x hx).1 hp_gt
            simp only [P, hB_ipDel, hB_imDel, map_sub, MvPolynomial.eval_C] at hx_lt hx_gt
            rw [abs_lt]
            exact ⟨by linarith [(hc_imDel i).1, hδ₀_le r₁], by linarith [(hc_ipDel i).2, hδ₀_le r₁]⟩
        let O_rest : Set (Fin s → ℝ) :=
          ⋃ r ∈ Finset.univ.filter (fun r : Fin K ↦ ε r = ε r₁ ∧ r ≠ r₁), V r
        have hO_rest_open : IsOpen O_rest := isOpen_biUnion fun r _ ↦ hV_open r
        have hU_cov : U ⊆ V r₁ ∪ O_rest := by
          intro x hx
          obtain ⟨r, hr, hxV⟩ := Set.mem_iUnion₂.mp (hU_in_V hx)
          by_cases hrr : r = r₁
          · exact Or.inl (hrr ▸ hxV)
          · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr
              ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2, hrr⟩) hxV)
        have hne1 : (U ∩ V r₁).Nonempty := ⟨p r₁, hp₁_in, hKr_sub_V r₁ (hp_in_Kr r₁)⟩
        have hne2 : (U ∩ O_rest).Nonempty :=
          ⟨p r₂, hp₂_in, Set.mem_biUnion (Finset.mem_filter.mpr
            ⟨Finset.mem_univ r₂, hε.symm, Ne.symm hne⟩) (hKr_sub_V r₂ (hp_in_Kr r₂))⟩
        obtain ⟨x, _, hxV₁, hxOr⟩ := hUc (V r₁) O_rest (hV_open r₁) hO_rest_open hU_cov hne1 hne2
        obtain ⟨r, hr, hxVr⟩ := Set.mem_iUnion₂.mp hxOr
        obtain ⟨hεr, hner⟩ := (Finset.mem_filter.mp hr).2
        exact Set.disjoint_left.mp (hV_disj r r₁ hεr hner) hxVr hxV₁
      · -- Different sign vectors: some `Q i` separates `p r₁` and `p r₂` via `ipEta i`/`imEta i`.
        obtain ⟨i, hi⟩ : ∃ i : Fin N, ε r₁ i ≠ ε r₂ i := by
          by_contra hall; push Not at hall; exact hε (funext hall)
        cases h1 : ε r₁ i <;> cases h2 : ε r₂ i
        · exact hi (by rw [h1, h2])
        · -- `Q i(p r₁) = 0`, `Q i(p r₂) < 0`: separated by `imEta i`!
          have hq1 : MvPolynomial.eval (p r₁) (Q i) = 0 := hε_zero r₁ i h1
          have hq2 : MvPolynomial.eval (p r₂) (Q i) < 0 := hε_neg r₂ i h2
          have hge2 := hp_nz r₂ i hq2.ne; rw [abs_of_neg hq2] at hge2
          have hgt1 : 0 < MvPolynomial.eval (p r₁) (P (imEta i)) := by
            simp only [P, hB_imEta, map_sub, MvPolynomial.eval_C, hq1]; linarith [(hc_imEta i).2]
          have hgt2 := (hsign_const hUc hUΩ (imEta i) (p r₁) hp₁_in (p r₂) hp₂_in).1 hgt1
          simp only [P, hB_imEta, map_sub, MvPolynomial.eval_C] at hgt2
          linarith [(hc_imEta i).1]
        · -- `Q i(p r₁) = 0`, `Q i(p r₂) > 0`: separated by `ipEta i`!
          have hq1 : MvPolynomial.eval (p r₁) (Q i) = 0 := hε_zero r₁ i h1
          have hq2 : 0 < MvPolynomial.eval (p r₂) (Q i) := hε_pos r₂ i h2
          have hge2 := hp_nz r₂ i hq2.ne'; rw [abs_of_pos hq2] at hge2
          have hlt1 : MvPolynomial.eval (p r₁) (P (ipEta i)) < 0 := by
            simp only [P, hB_ipEta, map_sub, MvPolynomial.eval_C, hq1]; linarith [(hc_ipEta i).1]
          have hlt2 := (hsign_const hUc hUΩ (ipEta i) (p r₁) hp₁_in (p r₂) hp₂_in).2 hlt1
          simp only [P, hB_ipEta, map_sub, MvPolynomial.eval_C] at hlt2
          linarith [(hc_ipEta i).2]
        · -- `Q i(p r₁) < 0`, `Q i(p r₂) = 0`: separated by `imEta i`!
          have hq1 : MvPolynomial.eval (p r₁) (Q i) < 0 := hε_neg r₁ i h1
          have hq2 : MvPolynomial.eval (p r₂) (Q i) = 0 := hε_zero r₂ i h2
          have hge1 := hp_nz r₁ i hq1.ne; rw [abs_of_neg hq1] at hge1
          have hlt1 : MvPolynomial.eval (p r₁) (P (imEta i)) < 0 := by
            simp only [P, hB_imEta, map_sub, MvPolynomial.eval_C]; linarith [(hc_imEta i).1]
          have hlt2 := (hsign_const hUc hUΩ (imEta i) (p r₁) hp₁_in (p r₂) hp₂_in).2 hlt1
          simp only [P, hB_imEta, map_sub, MvPolynomial.eval_C, hq2] at hlt2
          linarith [(hc_imEta i).2]
        · exact hi (by rw [h1, h2])
        · -- `Q i(p r₁) < 0`, `Q i(p r₂) > 0`: separated by `ipEta i`!
          have hq1 : MvPolynomial.eval (p r₁) (Q i) < 0 := hε_neg r₁ i h1
          have hq2 : 0 < MvPolynomial.eval (p r₂) (Q i) := hε_pos r₂ i h2
          have hge2 := hp_nz r₂ i hq2.ne'; rw [abs_of_pos hq2] at hge2
          have hlt1 : MvPolynomial.eval (p r₁) (P (ipEta i)) < 0 := by
            simp only [P, hB_ipEta, map_sub, MvPolynomial.eval_C]; linarith [(hc_ipEta i).1]
          have hlt2 := (hsign_const hUc hUΩ (ipEta i) (p r₁) hp₁_in (p r₂) hp₂_in).2 hlt1
          simp only [P, hB_ipEta, map_sub, MvPolynomial.eval_C] at hlt2
          linarith [(hc_ipEta i).2]
        · -- `Q i(p r₁) > 0`, `Q i(p r₂) = 0`: separated by `ipEta i`!
          have hq1 : 0 < MvPolynomial.eval (p r₁) (Q i) := hε_pos r₁ i h1
          have hq2 : MvPolynomial.eval (p r₂) (Q i) = 0 := hε_zero r₂ i h2
          have hge1 := hp_nz r₁ i hq1.ne'; rw [abs_of_pos hq1] at hge1
          have hgt1 : 0 < MvPolynomial.eval (p r₁) (P (ipEta i)) := by
            simp only [P, hB_ipEta, map_sub, MvPolynomial.eval_C]; linarith [(hc_ipEta i).2]
          have hgt2 := (hsign_const hUc hUΩ (ipEta i) (p r₁) hp₁_in (p r₂) hp₂_in).1 hgt1
          simp only [P, hB_ipEta, map_sub, MvPolynomial.eval_C, hq2] at hgt2
          linarith [(hc_ipEta i).1]
        · -- `Q i(p r₁) > 0`, `Q i(p r₂) < 0`: separated by `ipEta i`!
          have hq1 : 0 < MvPolynomial.eval (p r₁) (Q i) := hε_pos r₁ i h1
          have hq2 : MvPolynomial.eval (p r₂) (Q i) < 0 := hε_neg r₂ i h2
          have hge1 := hp_nz r₁ i hq1.ne'; rw [abs_of_pos hq1] at hge1
          have hgt1 : 0 < MvPolynomial.eval (p r₁) (P (ipEta i)) := by
            simp only [P, hB_ipEta, map_sub, MvPolynomial.eval_C]; linarith [(hc_ipEta i).2]
          have hgt2 := (hsign_const hUc hUΩ (ipEta i) (p r₁) hp₁_in (p r₂) hp₂_in).1 hgt1
          simp only [P, hB_ipEta, map_sub, MvPolynomial.eval_C] at hgt2
          linarith [(hc_ipEta i).1]
        · exact hi (by rw [h1, h2])
    have hK_eq : K = (Set.range fun r : Fin K ↦ connectedComponentIn Ω (p r)).ncard := by
      rw [Set.ncard_range_of_injective hcomp_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hK_eq]
    exact Set.ncard_le_ncard (Set.range_subset_iff.mpr fun r ↦ ⟨p r, hp_in_Ω r, rfl⟩) hfin_Ω


/-! ### Part 5: Theorem `thm:oleinik` (`main.tex:192-194`) -/

/-- **Theorem 1 (`thm:oleinik`, `main.tex:192-194`)**: There exists a universal constant `C > 0`
such that for all `s ≥ 1`, `N ≥ 1`, and any family `Q_1, ..., Q_N` of quadratic polynomials in
`s` real variables, the number of semi-algebraically connected components of all realizable sign
conditions of `Q_1, ..., Q_N` on `ℝ^s` is at most `C * (2 * N) ^ s`. -/
theorem oleinik_petrovsky_thom_milnor_quadratic :
    ∃ C : ℝ, 0 < C ∧
      ∀ {s N : ℕ}, 1 ≤ s → 1 ≤ N →
        ∀ (Q : Fin N → MvPolynomial (Fin s) ℝ),
          (∀ i, (Q i).totalDegree ≤ 2) →
            ((signConditionComponents Q).ncard : ℝ) ≤ C * ((2 * (N : ℝ)) ^ s) := by
  refine ⟨2 * Real.exp 7, by positivity, ?_⟩
  intro s N hs hN Q hdeg
  by_cases hN1 : N = 1
  · subst hN1
    have hle : (signConditionComponents Q).ncard ≤ 6 := by
      have hQeq : Q = fun _ : Fin 1 ↦ Q 0 := funext fun i ↦ congrArg Q (Subsingleton.elim i 0)
      rw [hQeq]
      exact card_signConditionComponents_single_quadratic (Q 0) (hdeg 0)
    have h6 : (6 : ℝ) ≤ 2 * Real.exp 7 * 2 := by
      have hexp : (2 : ℝ) ≤ Real.exp 7 := by
        have h1 : (1 : ℝ) + 7 ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
        linarith
      linarith
    have hpow : (2 : ℝ) ≤ (2 * (1 : ℝ)) ^ s := by
      rw [mul_one]
      have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ s :=
        pow_le_pow_right₀ (by norm_num) hs
      simpa using h2
    calc ((signConditionComponents Q).ncard : ℝ) ≤ 6 := by exact_mod_cast hle
      _ ≤ 2 * Real.exp 7 * 2 := h6
      _ ≤ 2 * Real.exp 7 * ((2 * ((1 : ℕ) : ℝ)) ^ s) := by
          rw [Nat.cast_one]
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
  -- Case `N ≥ 2`: reduce to `M = 4 * N + 1` general-position quadratics, apply Warren + Milnor!
  have hN2 : 2 ≤ N := by omega
  obtain ⟨P, hGP, hPdeg, hred⟩ := reduce_signConditions_to_general_position hs hN Q hdeg
  have hwarren := warren_general_position_bound hGP Finset.univ ∅ (Finset.disjoint_empty_left _)
  -- Each `commonZeroSet P I` has at most `4 * 3^(s - 1)` connected components by Milnor's bound!
  have hmilnor : ∀ I : Finset (Fin (4 * N + 1)),
      (connectedComponentIn (commonZeroSet P I) '' commonZeroSet P I).ncard ≤
        4 * 3 ^ (s - 1) := by
    intro I
    let eI : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (by simp)).symm
    let RI : Fin I.card → MvPolynomial (Fin s) ℝ := fun a ↦ P (eI a).1
    have hZeq : commonZeroSet P I = {x | ∀ a : Fin I.card, MvPolynomial.eval x (RI a) = 0} := by
      ext x; simp only [mem_commonZeroSet_iff, mem_ofPred_eq, RI]
      exact ⟨fun h a ↦ h (eI a).1 (eI a).2, fun h a ha ↦ by
        have := h (eI.symm ⟨a, ha⟩); simpa using this⟩
    rw [hZeq]
    have hb := (card_components_zeroSet_le hs (by decide : 1 ≤ 2) RI (fun a ↦ hPdeg (eI a).1)).2
    simpa using hb
  have hnat_bound : (signConditionComponents Q).ncard ≤
      ((Finset.univ : Finset (Fin (4 * N + 1))).powerset.filter (fun I ↦ I.card ≤ s)).card *
        (4 * 3 ^ (s - 1)) := by
    calc (signConditionComponents Q).ncard
        ≤ (connectedComponentIn (strataOpenSet P ∅ Finset.univ) ''
            strataOpenSet P ∅ Finset.univ).ncard := hred
      _ ≤ ∑ I ∈ (Finset.univ : Finset (Fin (4 * N + 1))).powerset.filter
            (fun I ↦ (∅ : Finset (Fin (4 * N + 1))).card + I.card ≤ s),
            (connectedComponentIn (commonZeroSet P (∅ ∪ I)) '' commonZeroSet P (∅ ∪ I)).ncard :=
          hwarren
      _ ≤ ∑ _I ∈ (Finset.univ : Finset (Fin (4 * N + 1))).powerset.filter (fun I ↦ I.card ≤ s),
            (4 * 3 ^ (s - 1)) := by
          simp only [Finset.card_empty, zero_add, Finset.empty_union]
          exact Finset.sum_le_sum fun I _ ↦ hmilnor I
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  -- Count subsets of size `≤ s` via `∑_{k=0}^s C(4N+1, k)` and bound via `t = 2N / 3 > 1`!
  let M : ℕ := 4 * N + 1
  have hcard_filt : ((Finset.univ : Finset (Fin M)).powerset.filter (fun I ↦ I.card ≤ s)).card =
      ∑ k ∈ Finset.range (s + 1), Nat.choose M k := by
    have hbi : ((Finset.univ : Finset (Fin M)).powerset.filter (fun I ↦ I.card ≤ s)) =
        (Finset.range (s + 1)).biUnion fun k ↦ (Finset.univ : Finset (Fin M)).powersetCard k := by
      ext I; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Nat.lt_succ_iff]
      exact ⟨fun h ↦ ⟨I.card, h, rfl⟩, fun ⟨k, hk, heq⟩ ↦ heq ▸ hk⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro I h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  let t : ℝ := (2 * (N : ℝ)) / 3
  have ht_gt1 : 1 ≤ t := by
    have hN2R : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    dsimp only [t]; linarith
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_gt1
  have hbinom_le : (∑ k ∈ Finset.range (s + 1), (Nat.choose M k : ℝ)) ≤
      t ^ s * Real.exp 7 := by
    have h1 : (∑ k ∈ Finset.range (s + 1), (Nat.choose M k : ℝ)) ≤
        t ^ s * ∑ k ∈ Finset.range (s + 1), (Nat.choose M k : ℝ) * (t⁻¹) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hks : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow_le : t ^ k ≤ t ^ s := pow_le_pow_right₀ ht_gt1 hks
      have h1_le : (1 : ℝ) ≤ t ^ s * (t⁻¹) ^ k := by
        rw [inv_pow, ← div_eq_mul_inv, one_le_div (pow_pos ht_pos k)]
        exact hpow_le
      calc (Nat.choose M k : ℝ) = (Nat.choose M k : ℝ) * 1 := (mul_one _).symm
        _ ≤ (Nat.choose M k : ℝ) * (t ^ s * (t⁻¹) ^ k) :=
            mul_le_mul_of_nonneg_left h1_le (Nat.cast_nonneg _)
        _ = t ^ s * ((Nat.choose M k : ℝ) * (t⁻¹) ^ k) := by ring
    have h2 : (∑ k ∈ Finset.range (s + 1), (Nat.choose M k : ℝ) * (t⁻¹) ^ k) ≤
        (1 + t⁻¹) ^ M := by
      have hbin : (t⁻¹ + 1) ^ M =
        ∑ k ∈ Finset.range (M + 1), (t⁻¹) ^ k * 1 ^ (M - k) * (Nat.choose M k : ℝ) :=
        add_pow t⁻¹ 1 M
      rw [add_comm (1 : ℝ) t⁻¹, hbin]
      have hsimp : ∑ k ∈ Finset.range (M + 1), (t⁻¹) ^ k * 1 ^ (M - k) * (Nat.choose M k : ℝ) =
          ∑ k ∈ Finset.range (M + 1), (Nat.choose M k : ℝ) * (t⁻¹) ^ k :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsimp]
      by_cases hsM : s ≤ M
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.mpr ht_pos.le) _)
      · have hzero : ∀ k ∈ Finset.range (s + 1), k ∉ Finset.range (M + 1) →
            (Nat.choose M k : ℝ) * (t⁻¹) ^ k = 0 := by
          intro k _ hnot
          have hgt : M < k := by simp only [Finset.mem_range] at hnot; omega
          simp [Nat.choose_eq_zero_of_lt hgt]
        exact (Finset.sum_subset (Finset.range_mono (by omega)) hzero).symm.le
    have h3 : (1 + t⁻¹) ^ M ≤ Real.exp 7 := by
      have hexp1 : (1 + t⁻¹) ^ M ≤ (Real.exp t⁻¹) ^ M :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp t⁻¹]) M
      rw [← Real.exp_nat_mul] at hexp1
      refine hexp1.trans (Real.exp_le_exp.mpr ?_)
      have hN2R : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      have hNpos : (0 : ℝ) < N := by linarith
      dsimp only [M, t]
      push_cast
      rw [inv_div, mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (pow_nonneg ht_pos.le s)).trans
      (mul_le_mul_of_nonneg_left h3 (pow_nonneg ht_pos.le s)))
  have hcast_nat : ((signConditionComponents Q).ncard : ℝ) ≤
      (∑ k ∈ Finset.range (s + 1), (Nat.choose M k : ℝ)) * (4 * (3 : ℝ) ^ (s - 1)) := by
    have := hnat_bound
    rw [hcard_filt] at this
    exact_mod_cast this
  have h43 : (4 : ℝ) * (3 : ℝ) ^ (s - 1) ≤ 2 * (3 : ℝ) ^ s := by
    have hs_eq : (3 : ℝ) ^ s = 3 * (3 : ℝ) ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    rw [hs_eq]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (s - 1)]
  calc ((signConditionComponents Q).ncard : ℝ)
      ≤ (∑ k ∈ Finset.range (s + 1), (Nat.choose M k : ℝ)) * (4 * (3 : ℝ) ^ (s - 1)) := hcast_nat
    _ ≤ (t ^ s * Real.exp 7) * (2 * (3 : ℝ) ^ s) :=
        mul_le_mul hbinom_le h43 (by positivity) (by positivity)
    _ = 2 * Real.exp 7 * (3 * t) ^ s := by rw [mul_pow]; ring
    _ = 2 * Real.exp 7 * ((2 * (N : ℝ)) ^ s) := by
        have h3t : 3 * t = 2 * (N : ℝ) := by dsimp only [t]; ring
        rw [h3t]

/-- Fintype-indexed corollary of Theorem `thm:oleinik` (`main.tex:192-194`) for arbitrary finite
variable type `σ` (`1 ≤ Fintype.card σ`) and finite polynomial index type `ι` (`1 ≤
  Fintype.card ι`). -/
theorem oleinik_petrovsky_thom_milnor_quadratic_fintype :
    ∃ C : ℝ, 0 < C ∧
      ∀ {σ ι : Type*} [Fintype σ] [Fintype ι],
        1 ≤ Fintype.card σ → 1 ≤ Fintype.card ι →
        ∀ (Q : ι → MvPolynomial σ ℝ),
          (∀ i, (Q i).totalDegree ≤ 2) →
            ((signConditionComponents Q).ncard : ℝ) ≤
              C * ((2 * (Fintype.card ι : ℝ)) ^ Fintype.card σ) := by
  obtain ⟨C, hC_pos, hC⟩ := oleinik_petrovsky_thom_milnor_quadratic
  refine ⟨C, hC_pos, ?_⟩
  intro σ ι _ _ hs hι Q hdeg
  let eσ : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let Q' : Fin (Fintype.card ι) → MvPolynomial (Fin (Fintype.card σ)) ℝ :=
    fun j ↦ MvPolynomial.rename eσ (Q (eι.symm j))
  have hdeg' : ∀ j, (Q' j).totalDegree ≤ 2 := fun j ↦
    (MvPolynomial.totalDegree_rename_le eσ _).trans (hdeg _)
  -- Transport `signConditionComponents` along the homeomorphism `π : (Fin |σ| → ℝ) ≃ₜ (σ → ℝ)`!
  let π : (Fin (Fintype.card σ) → ℝ) ≃ₜ (σ → ℝ) :=
    { toFun := fun y a ↦ y (eσ a)
      invFun := fun x j ↦ x (eσ.symm j)
      left_inv := fun y ↦ funext fun j ↦ by simp
      right_inv := fun x ↦ funext fun a ↦ by simp
      continuous_toFun := continuous_pi fun a ↦ continuous_apply (eσ a)
      continuous_invFun := continuous_pi fun j ↦ continuous_apply (eσ.symm j) }
  have heval_π : ∀ (y : Fin (Fintype.card σ) → ℝ) (j : Fin (Fintype.card ι)),
      MvPolynomial.eval y (Q' j) = MvPolynomial.eval (π y) (Q (eι.symm j)) := by
    intro y j
    simp only [Q', MvPolynomial.eval_rename]
    rfl
  have hsign_eq : ∀ y : Fin (Fintype.card σ) → ℝ,
      polySignVector Q (π y) ∘ eι.symm = polySignVector Q' y := fun y ↦
    funext fun j ↦ by
      simp only [Function.comp_apply, polySignVector_apply, heval_π]
  have hncard_eq : (signConditionComponents Q).ncard = (signConditionComponents Q').ncard := by
    have himg : signConditionComponents Q = (fun D ↦ π '' D) '' signConditionComponents Q' := by
      ext D
      constructor
      · intro hD
        obtain ⟨x, rfl⟩ := mem_signConditionComponents_iff.mp hD
        let y := π.symm x
        refine ⟨connectedComponentIn (signConditionSet Q' (polySignVector Q' y)) y,
          mem_signConditionComponents_iff.mpr ⟨y, rfl⟩, ?_⟩
        have hS_eq : signConditionSet Q (polySignVector Q x) =
            π '' signConditionSet Q' (polySignVector Q' y) := by
          ext z
          constructor
          · intro hz
            refine ⟨π.symm z, ?_, π.apply_symm_apply z⟩
            rw [mem_signConditionSet_iff]
            rw [← hsign_eq (π.symm z), ← hsign_eq y, π.apply_symm_apply, π.apply_symm_apply]
            exact congrArg (· ∘ eι.symm) (mem_signConditionSet_iff.mp hz)
          · rintro ⟨w, hw, rfl⟩
            rw [mem_signConditionSet_iff]
            have h1 : polySignVector Q (π w) ∘ eι.symm = polySignVector Q x ∘ eι.symm := by
              rw [hsign_eq w, mem_signConditionSet_iff.mp hw, ← hsign_eq y, π.apply_symm_apply]
            funext a
            simpa using congrFun h1 (eι a)
        rw [hS_eq, show x = π y from (π.apply_symm_apply x).symm]
        ext z
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact (isPreconnected_connectedComponentIn.image π
            π.continuous.continuousOn).subset_connectedComponentIn
            ⟨y, mem_connectedComponentIn (mem_signConditionSet_iff.mpr rfl), rfl⟩
            (Set.image_mono (connectedComponentIn_subset _ _)) ⟨u, hu, rfl⟩
        · intro hz
          have hsub : π.symm ''
              connectedComponentIn (π '' signConditionSet Q' (polySignVector Q' y)) (π y) ⊆
              connectedComponentIn (signConditionSet Q' (polySignVector Q' y)) y := by
            refine (isPreconnected_connectedComponentIn.image π.symm
              π.symm.continuous.continuousOn).subset_connectedComponentIn
              ⟨π y, mem_connectedComponentIn ⟨y, mem_signConditionSet_iff.mpr rfl, rfl⟩,
                π.symm_apply_apply y⟩ ?_
            rintro u ⟨w, hw, rfl⟩
            obtain ⟨v, hv, hvw⟩ := connectedComponentIn_subset _ _ hw
            rwa [← hvw, π.symm_apply_apply]
          exact ⟨π.symm z, hsub ⟨z, hz, rfl⟩, π.apply_symm_apply z⟩
      · rintro ⟨D', hD', rfl⟩
        obtain ⟨y, rfl⟩ := mem_signConditionComponents_iff.mp hD'
        refine mem_signConditionComponents_iff.mpr ⟨π y, ?_⟩
        have hS_eq : signConditionSet Q (polySignVector Q (π y)) =
            π '' signConditionSet Q' (polySignVector Q' y) := by
          ext z
          constructor
          · intro hz
            refine ⟨π.symm z, ?_, π.apply_symm_apply z⟩
            rw [mem_signConditionSet_iff]
            rw [← hsign_eq (π.symm z), ← hsign_eq y, π.apply_symm_apply]
            exact congrArg (· ∘ eι.symm) (mem_signConditionSet_iff.mp hz)
          · rintro ⟨w, hw, rfl⟩
            rw [mem_signConditionSet_iff]
            have h1 : polySignVector Q (π w) ∘ eι.symm = polySignVector Q (π y) ∘ eι.symm := by
              rw [hsign_eq w, mem_signConditionSet_iff.mp hw, ← hsign_eq y]
            funext a
            simpa using congrFun h1 (eι a)
        rw [hS_eq]
        ext z
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact (isPreconnected_connectedComponentIn.image π
            π.continuous.continuousOn).subset_connectedComponentIn
            ⟨y, mem_connectedComponentIn (mem_signConditionSet_iff.mpr rfl), rfl⟩
            (Set.image_mono (connectedComponentIn_subset _ _)) ⟨u, hu, rfl⟩
        · intro hz
          have hsub : π.symm ''
              connectedComponentIn (π '' signConditionSet Q' (polySignVector Q' y)) (π y) ⊆
              connectedComponentIn (signConditionSet Q' (polySignVector Q' y)) y := by
            refine (isPreconnected_connectedComponentIn.image π.symm
              π.symm.continuous.continuousOn).subset_connectedComponentIn
              ⟨π y, mem_connectedComponentIn ⟨y, mem_signConditionSet_iff.mpr rfl, rfl⟩,
                π.symm_apply_apply y⟩ ?_
            rintro u ⟨w, hw, rfl⟩
            obtain ⟨v, hv, hvw⟩ := connectedComponentIn_subset _ _ hw
            rwa [← hvw, π.symm_apply_apply]
          exact ⟨π.symm z, hsub ⟨z, hz, rfl⟩, π.apply_symm_apply z⟩
    rw [himg, Set.ncard_image_of_injective _ (Set.image_injective.mpr π.injective)]
  rw [hncard_eq]
  exact hC hs hι Q' hdeg'

end Papers.arxiv_2401_05841
