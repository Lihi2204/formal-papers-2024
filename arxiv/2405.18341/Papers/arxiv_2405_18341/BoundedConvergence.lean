module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, Jacob Glidewell, "The
   Ross-Darboux-Stieltjes Integral", arXiv:2405.18341, https://arxiv.org/abs/2405.18341.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, OFS and Jacob Glidewell,
"The Ross-Darboux-Stieltjes Integral", arXiv:2405.18341 (v1), https://arxiv.org/abs/2405.18341.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2405_18341/README.md.
-/

public import Papers.arxiv_2405_18341.LebesgueEquivalence

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.UniformSpace.Dini
import Papers.arxiv_2405_18341.ConvergenceAndSaltus
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# The Ross-Darboux-Stieltjes Bounded Convergence Theorem

This module formalizes Luxemburg's continuous lower approximation lemma, Dini's theorem for
decreasing nonnegative lower RDS integrals, the full Bounded Convergence Theorem for the
Ross-Darboux-Stieltjes integral with respect to `α ∈ BV[a, b]`, and a concrete non-degenerate
witness combining BCT with signed Lebesgue-Stieltjes integration, following Sections 1 and 8 of
David Cruz-Uribe, OFS and Jacob Glidewell, *The Ross-Darboux-Stieltjes Integral*
(`arXiv:2405.18341v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.exists_continuousOn_le_and_rdsLowerIntegral_lt`: continuous lower
  approximation of a nonnegative bounded function against a continuous monotone integrator.
* `Papers.arxiv_2405_18341.tendsto_rdsLowerIntegral_zero_of_antitone`: Dini convergence of
  decreasing nonnegative lower RDS integrals to `0`.
* `Papers.arxiv_2405_18341.tendsto_rdsIntegral_of_dominated_bounded`: RDS Bounded Convergence
  Theorem for uniformly bounded pointwise-convergent sequences and `α ∈ BV[a, b]`.
* `Papers.arxiv_2405_18341.bct_nondegenerate_witness`: concrete non-monotone `BV` witness on
  `[-1, 1]` instantiating BCT and signed Lebesgue-Stieltjes agreement.

## Source correspondence

* Section 1, Theorem 1.6 and Section 8, Theorem 8.1:
  `tendsto_rdsIntegral_of_dominated_bounded`, `bct_nondegenerate_witness`.
* Section 8, Lemma 8.2:
  `tendsto_rdsLowerIntegral_zero_of_antitone`.
* Section 8, Lemma 8.3:
  `exists_continuousOn_le_and_rdsLowerIntegral_lt`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_18341

open MeasureTheory Filter Set
open scoped MeasureTheory Topology

/-! ### Private bounded-variation and lower-integral helpers -/

private lemma bvOn_of_monoOn {a b : ℝ} {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) : BoundedVariationOn α (Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · refine hα.boundedVariationOn (C := max |α a| |α b|) fun x hx ↦ abs_le.mpr
      ⟨((neg_le_neg (le_max_left |α a| |α b|)).trans (neg_abs_le (α a))).trans
          (hα (Set.left_mem_Icc.mpr hab) hx hx.1),
        (hα hx (Set.right_mem_Icc.mpr hab) hx.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  · exact BoundedVariationOn.of_subsingleton (Set.subsingleton_Icc_of_ge hba.le)

private lemma bvOn_const_mul {a b : ℝ} (r : ℝ) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) :
    BoundedVariationOn (fun x ↦ r * α x) (Set.Icc a b) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal |r|) fun x y ↦ by
    simp [Real.dist_eq, ← mul_sub, abs_mul]).comp_boundedVariationOn hα

private lemma exists_pos_bound_on_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) : ∃ M > 0, ∀ x ∈ Set.Icc a b, |f x| ≤ M := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hf
  exact ⟨max C 1, by positivity, fun x hx ↦ by
    simpa [Real.dist_eq] using (Metric.mem_closedBall.mp (hC ⟨x, hx, rfl⟩)).trans (le_max_left C 1)⟩

private lemma rdsLowerIntegral_mono {a b : ℝ} (hab : a < b) {f g α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : Bornology.IsBounded (f '' Set.Icc a b))
    (hg : Bornology.IsBounded (g '' Set.Icc a b)) (hfg : ∀ x ∈ Set.Icc a b, f x ≤ g x) :
    rdsLowerIntegral a b f α ≤ rdsLowerIntegral a b g α := by
  rw [rdsLowerIntegral_def]
  refine csSup_le (rdsStepIntegral_lowerStepSet_nonempty hab hf α) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact rdsStepIntegral_le_rdsLowerIntegral hα hg ⟨hv.1, fun x hx ↦ (hv.2 x hx).trans (hfg x hx)⟩

private lemma rdsLowerIntegral_nonneg {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : Bornology.IsBounded (f '' Set.Icc a b))
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f x) : 0 ≤ rdsLowerIntegral a b f α :=
  (rdsStepIntegral_zero a b α).symm.trans_le
    (rdsStepIntegral_le_rdsLowerIntegral hα hf ⟨isStepFun_const hab 0, hnn⟩)

private lemma rdsIntegral_finsetSum {ι : Type*} {a b : ℝ} (hab : a < b) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (s : Finset ι) {F : ι → ℝ → ℝ}
    (hF : ∀ i ∈ s, RDSIntegrableOn (F i) α a b) :
    RDSIntegrableOn (fun x ↦ ∑ i ∈ s, F i x) α a b ∧
      rdsIntegral a b (fun x ↦ ∑ i ∈ s, F i x) α = ∑ i ∈ s, rdsIntegral a b (F i) α := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl] using
      And.intro ((isStepFun_const hab 0).rdsIntegrableOn hα) (rdsIntegral_zero a b α)
  | @insert j s hj ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hj_int := hF j (Finset.mem_insert_self j s)
    rw [show (fun x ↦ ∑ i ∈ insert j s, F i x) = F j + fun x ↦ ∑ i ∈ s, F i x by
      ext x; simp [Finset.sum_insert hj], Finset.sum_insert hj]
    exact ⟨hj_int.add hs_int, (rdsIntegral_add hj_int hs_int).trans (congrArg _ hs_eq)⟩

/-! ### Section 8: Continuous lower approximation, Dini step, and the Bounded Convergence Theorem -/

private lemma dsStepIntegral_plateau_indicator {a b p q : ℝ} (c : ℝ) (hp : a < p) (hpq : p < q)
    (hq : q < b) (α : ℝ → ℝ) :
    let w : ℝ → ℝ := fun x ↦ c * (heavisideFun 0 (x - p) - heavisideFun 1 (x - q))
    IsStepFun a b w ∧ dsStepIntegral a b w α = c * (α q - α p) := by
  intro w; have hab : a < b := (hp.trans hpq).trans hq
  have hw : IsStepFun a b w :=
    ((isStepFun_heavisideFun_sub hab 0 p).sub (isStepFun_heavisideFun_sub hab 1 q)).const_mul c
  refine ⟨hw, ?_⟩
  have h1 := dsStepIntegral_add_adjacent ⟨hp, hpq.trans hq⟩ hw α
  have h2 := dsStepIntegral_add_adjacent ⟨hpq, hq⟩ (hw.restrictRight ⟨hp, hpq.trans hq⟩) α
  have hw1 : dsStepIntegral a p w α = 0 := by
    rw [dsStepIntegral_congr_Ioo (g := fun _ ↦ 0) _ α, dsStepIntegral_const hp]; · ring
    intro x hx; dsimp only [w]
    rw [heavisideFun_of_neg (sub_neg.mpr hx.2),
      heavisideFun_of_neg (sub_neg.mpr (hx.2.trans hpq)), sub_self, mul_zero]
  have hw2 : dsStepIntegral p q w α = c * (α q - α p) := by
    rw [dsStepIntegral_congr_Ioo (g := fun _ ↦ c) _ α, dsStepIntegral_const hpq]
    intro x hx; dsimp only [w]
    rw [heavisideFun_of_pos (sub_pos.mpr hx.1), heavisideFun_of_neg (sub_neg.mpr hx.2),
      sub_zero, mul_one]
  have hw3 : dsStepIntegral q b w α = 0 := by
    rw [dsStepIntegral_congr_Ioo (g := fun _ ↦ 0) _ α, dsStepIntegral_const hq]; · ring
    intro x hx; dsimp only [w]
    rw [heavisideFun_of_pos (sub_pos.mpr (hpq.trans hx.1)),
      heavisideFun_of_pos (sub_pos.mpr hx.1), sub_self, mul_zero]
  linarith

/-- For a continuous monotone integrator `α` on `[a, b]` (`a < b`) and any bounded nonnegative
function `f` on `[a, b]`, every `ε > 0` admits a continuous function `g` on `[a, b]` satisfying
`0 ≤ g ≤ f` on `[a, b]` and `L_α(f, [a, b]) < ∫_a^b g dα + ε`. -/
theorem exists_continuousOn_le_and_rdsLowerIntegral_lt {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hcont : ContinuousOn α (Set.Icc a b))
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc a b) ∧
      (∀ x ∈ Set.Icc a b, 0 ≤ g x ∧ g x ≤ f x) ∧
      rdsLowerIntegral a b f α < rdsIntegral a b g α + ε := by
  have hbv := bvOn_of_monoOn hα
  obtain ⟨_, ⟨v₀, hv₀, rfl⟩, hv₀_gt⟩ := exists_lt_of_lt_csSup
    (rdsStepIntegral_lowerStepSet_nonempty hab hf α)
    (sub_lt_self (rdsLowerIntegral a b f α) (half_pos hε))
  let v : ℝ → ℝ := fun x ↦ max (v₀ x) 0
  have hv_step : IsStepFun a b v := hv₀.1.max (isStepFun_const hab 0)
  have hv_le_f : ∀ x ∈ Set.Icc a b, v x ≤ f x := fun x hx ↦ max_le (hv₀.2 x hx) (hnn x hx)
  have hv_nn : ∀ x, 0 ≤ v x := fun x ↦ le_max_right (v₀ x) 0
  have hv_gt : rdsLowerIntegral a b f α < rdsStepIntegral a b v α + ε / 2 := by
    linarith [rdsStepIntegral_mono hα hv_step hv₀.1 fun x _ ↦ le_max_left (v₀ x) 0]
  obtain ⟨P, hPv⟩ := isStepFun_iff_exists_partition.mp hv_step
  have hN_pos : (0 : ℝ) < (P.n : ℝ) := Nat.cast_pos.mpr P.hn
  have huniv_ne : (Finset.univ : Finset (Fin P.n)).Nonempty := ⟨⟨0, P.hn⟩, Finset.mem_univ _⟩
  let M : ℝ := (Finset.univ.image (P.cellVal v)).max' (huniv_ne.image _) + 1
  have hcj_nn : ∀ j : Fin P.n, 0 ≤ P.cellVal v j := fun _ ↦ hv_nn _
  have hcj_lt_M : ∀ j : Fin P.n, P.cellVal v j < M := fun j ↦ by
    dsimp only [M]
    linarith [Finset.le_max' (Finset.univ.image (P.cellVal v)) (P.cellVal v j)
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))]
  have hM_pos : 0 < M := (hcj_nn ⟨0, P.hn⟩).trans_lt (hcj_lt_M ⟨0, P.hn⟩)
  let η : ℝ := ε / (4 * M * (P.n : ℝ))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ₁, hδ₁_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) η hη_pos
  let cellQ : Finset ℝ := Finset.univ.image fun j : Fin P.n ↦
    (P.pts j.succ - P.pts j.castSucc) / 4
  let minCell : ℝ := cellQ.min' (huniv_ne.image _)
  have hminCell_pos : 0 < minCell := by
    obtain ⟨j, _, hjeq⟩ := Finset.mem_image.mp (Finset.min'_mem cellQ (huniv_ne.image _))
    dsimp only [minCell]; rw [← hjeq]
    exact div_pos (sub_pos.mpr (P.pts_castSucc_lt_succ j)) (by norm_num)
  let δ : ℝ := min (δ₁ / 2) minCell
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) hminCell_pos
  have hδ_lt_δ₁ : δ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
  have h4δ_le : ∀ j : Fin P.n, 4 * δ ≤ P.pts j.succ - P.pts j.castSucc := fun j ↦ by
    have hle : δ ≤ (P.pts j.succ - P.pts j.castSucc) / 4 := (min_le_right _ _).trans
      (Finset.min'_le cellQ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    linarith
  let τ : Fin P.n → ℝ → ℝ := fun j x ↦
    P.cellVal v j * max 0 (min 1 (min ((x - P.pts j.castSucc) / δ) ((P.pts j.succ - x) / δ)))
  let g : ℝ → ℝ := fun x ↦ ∑ j : Fin P.n, τ j x
  have hτ_cont : ∀ j : Fin P.n, Continuous (τ j) := fun j ↦ by dsimp only [τ]; fun_prop
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (by dsimp only [g, τ]; fun_prop : Continuous g).continuousOn
  have hτ_nn : ∀ j x, 0 ≤ τ j x := fun j _ ↦ mul_nonneg (hcj_nn j) (le_max_left 0 _)
  have hτ_zero_of_notMem : ∀ j x, x ∉ P.openCell j → τ j x = 0 := fun j x hx ↦ by
    rw [P.mem_openCell, not_and_or, not_lt, not_lt] at hx; dsimp only [τ]
    have hneg : min 1 (min ((x - P.pts j.castSucc) / δ) ((P.pts j.succ - x) / δ)) ≤ 0 := by
      rcases hx with hle | hge
      · exact (min_le_right _ _).trans
          ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hδ_pos.le))
      · exact (min_le_right _ _).trans
          ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge) hδ_pos.le))
    rw [max_eq_left hneg, mul_zero]
  have hg_le_v : ∀ x ∈ Set.Icc a b, g x ≤ v x := fun x hx ↦ by
    rcases P.mem_pointSet_or_existsUnique_mem_openCell hx with hxP | ⟨j₀, hj₀, _⟩
    · obtain ⟨i, rfl⟩ := P.mem_pointSet.mp hxP
      exact (Finset.sum_eq_zero fun j _ ↦
        hτ_zero_of_notMem j (P.pts i) (P.pts_notMem_openCell i j)).le.trans (hv_nn _)
    · dsimp only [g]
      rw [Finset.sum_eq_single j₀
          (fun j _ hne ↦ hτ_zero_of_notMem j x fun hj ↦ Set.disjoint_left.mp
            (P.pairwiseDisjoint_openCell (Set.mem_univ j) (Set.mem_univ j₀) hne) hj hj₀)
          (fun h ↦ (h (Finset.mem_univ j₀)).elim),
        hPv j₀ x hj₀]; dsimp only [τ]
      exact (mul_le_mul_of_nonneg_left (max_le zero_le_one (min_le_left _ _)) (hcj_nn j₀)).trans_eq
        (mul_one _)
  refine ⟨g, hg_cont,
    fun x hx ↦ ⟨Finset.sum_nonneg fun j _ ↦ hτ_nn j x, (hg_le_v x hx).trans (hv_le_f x hx)⟩, ?_⟩
  have hτ_int : ∀ j ∈ (Finset.univ : Finset (Fin P.n)), RDSIntegrableOn (τ j) α a b :=
    fun j _ ↦ rdsIntegrableOn_of_continuousOn hab (hτ_cont j).continuousOn hbv
  have hg_sum := (rdsIntegral_finsetSum hab hbv Finset.univ hτ_int).2
  have hv_sum : rdsStepIntegral a b v α =
      ∑ j : Fin P.n, P.cellVal v j * (α (P.pts j.succ) - α (P.pts j.castSucc)) := by
    rw [rdsStepIntegral_eq_with hbv hPv, rdsStepIntegralWith_def,
      Finset.sum_eq_zero fun i _ ↦ by
        rw [alphaLengthSingleton_eq_zero_of_continuousWithinAt hbv (P.pts_mem_Icc i)
          (hcont _ (P.pts_mem_Icc i)), mul_zero], zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [alphaLengthIoo_eq_classicalAlphaLength_of_continuousOn hbv hcont
        (P.pts_mem_Icc j.castSucc) (P.pts_mem_Icc j.succ), classicalAlphaLength_def]
  have hcell_bound : ∀ j : Fin P.n,
      P.cellVal v j * (α (P.pts j.succ) - α (P.pts j.castSucc)) - rdsIntegral a b (τ j) α <
        ε / (2 * (P.n : ℝ)) := fun j ↦ by
    let p := P.pts j.castSucc + δ; let q := P.pts j.succ - δ
    have hp : a < p := by dsimp only [p]; linarith [(P.pts_mem_Icc j.castSucc).1]
    have hpq : p < q := by dsimp only [p, q]; linarith [h4δ_le j]
    have hq : q < b := by dsimp only [q]; linarith [(P.pts_mem_Icc j.succ).2]
    let w : ℝ → ℝ := fun x ↦ P.cellVal v j * (heavisideFun 0 (x - p) - heavisideFun 1 (x - q))
    obtain ⟨hw_step, hw_ds⟩ := dsStepIntegral_plateau_indicator (P.cellVal v j) hp hpq hq α
    have hw_le_τ : ∀ x ∈ Set.Icc a b, w x ≤ τ j x := fun x _ ↦ by
      by_cases hxpq : x ∈ Set.Ioo p q
      · have hw_eq : w x = P.cellVal v j := by
          dsimp only [w]
          rw [heavisideFun_of_pos (sub_pos.mpr hxpq.1),
            heavisideFun_of_neg (sub_neg.mpr hxpq.2), sub_zero, mul_one]
        have h1 : 1 ≤ (x - P.pts j.castSucc) / δ :=
          (one_le_div hδ_pos).mpr (by dsimp only [p] at hxpq; linarith [hxpq.1])
        have h2 : 1 ≤ (P.pts j.succ - x) / δ :=
          (one_le_div hδ_pos).mpr (by dsimp only [q] at hxpq; linarith [hxpq.2])
        rw [hw_eq, show τ j x = P.cellVal v j by
          dsimp only [τ]; rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one, mul_one]]
      · refine (mul_nonpos_of_nonneg_of_nonpos (hcj_nn j) (sub_nonpos.mpr ?_)).trans (hτ_nn j x)
        rcases lt_or_ge x p with hlt | hge
        · rw [heavisideFun_of_neg (sub_neg.mpr hlt),
            heavisideFun_of_neg (sub_neg.mpr (hlt.trans hpq))]
        · rcases hge.eq_or_lt with rfl | hgt
          · rw [sub_self, heavisideFun_zero, heavisideFun_of_neg (sub_neg.mpr hpq)]
          · rcases (not_lt.mp fun hltq ↦ hxpq ⟨hgt, hltq⟩).eq_or_lt with rfl | hgtq
            · rw [heavisideFun_of_pos (sub_pos.mpr hpq), sub_self, heavisideFun_zero]
            · rw [heavisideFun_of_pos (sub_pos.mpr (hpq.trans hgtq)),
                heavisideFun_of_pos (sub_pos.mpr hgtq)]
    have hw_rds : rdsIntegral a b w α = P.cellVal v j * (α q - α p) := by
      rw [rdsIntegral_eq_dsIntegral_of_continuousOn_integrator hbv hcont,
        dsIntegral_of_isStepFun hw_step hbv, hw_ds]
    have hτ_ge : P.cellVal v j * (α q - α p) ≤ rdsIntegral a b (τ j) α :=
      hw_rds ▸ rdsIntegral_mono hα (hw_step.rdsIntegrableOn hbv) (hτ_int j (Finset.mem_univ j))
        hw_le_τ
    have hd1 : dist p (P.pts j.castSucc) < δ₁ := by
      rw [Real.dist_eq, show p - P.pts j.castSucc = δ by dsimp [p]; ring, abs_of_pos hδ_pos]
      exact hδ_lt_δ₁
    have hd2 : dist (P.pts j.succ) q < δ₁ := by
      rw [Real.dist_eq, show P.pts j.succ - q = δ by dsimp [q]; ring, abs_of_pos hδ_pos]
      exact hδ_lt_δ₁
    have hα1 : α p - α (P.pts j.castSucc) < η :=
      (le_abs_self _).trans_lt ((Real.dist_eq _ _).symm.trans_lt
        (huc p ⟨hp.le, (hpq.trans hq).le⟩ _ (P.pts_mem_Icc j.castSucc) hd1))
    have hα2 : α (P.pts j.succ) - α q < η :=
      (le_abs_self _).trans_lt ((Real.dist_eq _ _).symm.trans_lt
        (huc _ (P.pts_mem_Icc j.succ) q ⟨(hp.trans hpq).le, hq.le⟩ hd2))
    have hgap_le : P.cellVal v j * ((α p - α (P.pts j.castSucc)) + (α (P.pts j.succ) - α q)) <
        M * (2 * η) :=
      (mul_le_mul_of_nonneg_left (by linarith) (hcj_nn j)).trans_lt
        (mul_lt_mul_of_pos_right (hcj_lt_M j) (by positivity))
    have hMη : M * (2 * η) = ε / (2 * (P.n : ℝ)) := by dsimp only [η]; field_simp; ring
    linarith
  have hsum_diff : rdsStepIntegral a b v α - rdsIntegral a b g α < ε / 2 := by
    rw [hv_sum, hg_sum, ← Finset.sum_sub_distrib]
    refine (Finset.sum_lt_sum_of_nonempty huniv_ne fun j _ ↦ hcell_bound j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  linarith

private lemma continuousOn_finset_sup' {ι : Type*} {t : Set ℝ} {s : Finset ι} (hs : s.Nonempty)
    {F : ι → ℝ → ℝ} (hF : ∀ k ∈ s, ContinuousOn (F k) t) :
    ContinuousOn (fun x ↦ s.sup' hs (fun k ↦ F k x)) t := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hF a (Finset.mem_singleton_self a)
  | cons a s has hs ih =>
    simp only [Finset.sup'_cons hs]
    exact (hF a (Finset.mem_cons_self a s)).sup (ih fun k hk ↦ hF k (Finset.mem_cons_of_mem hk))

private lemma sum_inv_two_pow_succ : ∀ k : ℕ,
    (∑ i ∈ Finset.range k, (1 / (2 : ℝ) ^ (i + 1))) + 1 / (2 : ℝ) ^ k = 1
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, add_assoc,
      show (1 / (2 : ℝ) ^ (k + 1)) + 1 / (2 : ℝ) ^ (k + 1) = 1 / (2 : ℝ) ^ k by rw [pow_succ]; ring,
      sum_inv_two_pow_succ k]

/-- For a continuous monotone integrator `α` on `[a, b]` (`a < b`) and any sequence `f` of bounded
nonnegative functions on `[a, b]` decreasing pointwise to `0`, `rdsLowerIntegral a b (f n) α`
converges to `0`. -/
theorem tendsto_rdsLowerIntegral_zero_of_antitone {a b : ℝ} (hab : a < b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hcont : ContinuousOn α (Set.Icc a b))
    {f : ℕ → ℝ → ℝ} (hbdd : ∀ n, Bornology.IsBounded (f n '' Set.Icc a b))
    (hant : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Set.Icc a b, f n x ≤ f m x)
    (hnn : ∀ n, ∀ x ∈ Set.Icc a b, 0 ≤ f n x)
    (hpt : ∀ x ∈ Set.Icc a b, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ rdsLowerIntegral a b (f n) α) Filter.atTop (nhds 0) := by
  have hbv := bvOn_of_monoOn hα
  rw [Metric.tendsto_atTop]; intro ε hε
  let ε' : ℝ := ε / 2; have hε' : 0 < ε' := half_pos hε
  choose g hg_cont hg_bounds hg_lt using fun i : ℕ ↦
    exists_continuousOn_le_and_rdsLowerIntegral_lt hab hα hcont (hbdd i) (hnn i)
      (div_pos hε' (pow_pos zero_lt_two (i + 1)))
  let h : ℕ → ℝ → ℝ := fun n ↦ Nat.rec (g 0) (fun k hk x ↦ min (hk x) (g (k + 1) x)) n
  have hh_props : ∀ n, ContinuousOn (h n) (Set.Icc a b) ∧
      (∀ x ∈ Set.Icc a b, 0 ≤ h n x ∧ h n x ≤ g n x) ∧
      ∀ x, ∃ j ∈ Finset.range (n + 1), h n x = g j x := by
    intro n; induction n with
    | zero =>
      exact ⟨hg_cont 0, fun x hx ↦ ⟨(hg_bounds 0 x hx).1, le_rfl⟩,
        fun _ ↦ ⟨0, Finset.mem_range.mpr Nat.one_pos, rfl⟩⟩
    | succ k ih =>
      refine ⟨ih.1.inf (hg_cont (k + 1)),
        fun x hx ↦ ⟨le_min (ih.2.1 x hx).1 (hg_bounds (k + 1) x hx).1, min_le_right _ _⟩,
        fun x ↦ ?_⟩
      rcases le_total (h k x) (g (k + 1) x) with hle | hge
      · obtain ⟨j, hj, hjeq⟩ := ih.2.2 x
        exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)),
          (min_eq_left hle).trans hjeq⟩
      · exact ⟨k + 1, Finset.mem_range.mpr (Nat.lt_succ_self _), min_eq_right hge⟩
  have hh_anti : ∀ x ∈ Set.Icc a b, Antitone (fun n ↦ h n x) := fun _ _ ↦
    antitone_nat_of_succ_le fun _ ↦ min_le_left _ _
  have hh_pt : ∀ x ∈ Set.Icc a b, Filter.Tendsto (fun n ↦ h n x) Filter.atTop (nhds 0) :=
    fun x hx ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hpt x hx)
      (fun n ↦ (hh_props n).2.1 x hx |>.1)
      (fun n ↦ ((hh_props n).2.1 x hx |>.2).trans (hg_bounds n x hx).2)
  have hh_unif : TendstoUniformlyOn h (fun _ ↦ (0 : ℝ)) Filter.atTop (Set.Icc a b) :=
    Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc (fun n ↦ (hh_props n).1) hh_anti
      continuousOn_const hh_pt
  have hh_int_lim : Filter.Tendsto (fun n ↦ rdsIntegral a b (h n) α) Filter.atTop (nhds 0) := by
    simpa only [show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl, rdsIntegral_zero] using
      tendsto_rdsIntegral_of_tendstoUniformlyOn
        (fun n ↦ rdsIntegrableOn_of_continuousOn hab (hh_props n).1 hbv) hh_unif
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hh_int_lim ε' hε'
  refine ⟨N, fun n hn ↦ ?_⟩
  let mFun : ∀ i ∈ Finset.range (n + 1), ℝ → ℝ := fun i hi x ↦
    (Finset.Icc i n).sup' ⟨n, Finset.right_mem_Icc.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi))⟩
      (fun k ↦ g k x)
  let diffFun : ℕ → ℝ → ℝ := fun i x ↦
    if hi : i ∈ Finset.range (n + 1) then mFun i hi x - g i x else 0
  have hdiff_nn : ∀ i ∈ Finset.range (n + 1), ∀ x, 0 ≤ diffFun i x := fun i hi x ↦ by
    simp only [diffFun, hi, ↓reduceDIte, sub_nonneg]
    exact Finset.le_sup' (fun k ↦ g k x)
      (Finset.left_mem_Icc.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  have hgn_le : ∀ x ∈ Set.Icc a b, g n x ≤ h n x + ∑ i ∈ Finset.range (n + 1), diffFun i x := by
    intro x _; obtain ⟨j, hj_mem, hj_eq⟩ := (hh_props n).2.2 x
    have hgn_le_mj : g n x ≤ mFun j hj_mem x := Finset.le_sup' (fun k ↦ g k x)
      (Finset.right_mem_Icc.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hj_mem)))
    have hsingle := Finset.single_le_sum (fun i hi ↦ hdiff_nn i hi x) hj_mem
    have hdiff_j : diffFun j x = mFun j hj_mem x - g j x := by
      simp only [diffFun, hj_mem, ↓reduceDIte]
    linarith
  have hdiff_int_bound : ∀ i ∈ Finset.range (n + 1),
      RDSIntegrableOn (diffFun i) α a b ∧
        rdsIntegral a b (diffFun i) α ≤ ε' / (2 : ℝ) ^ (i + 1) := by
    intro i hi
    have hm_int := rdsIntegrableOn_of_continuousOn hab
      (continuousOn_finset_sup' (s := Finset.Icc i n)
        ⟨n, Finset.right_mem_Icc.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi))⟩
        fun k _ ↦ hg_cont k) hbv
    have hgi_int := rdsIntegrableOn_of_continuousOn hab (hg_cont i) hbv
    have hfun : diffFun i = mFun i hi - g i := by ext x; simp only [diffFun, hi, ↓reduceDIte]; rfl
    refine ⟨hfun ▸ hm_int.sub hgi_int, ?_⟩
    rw [hfun, rdsIntegral_sub hm_int hgi_int]
    have hm_low : rdsIntegral a b (mFun i hi) α ≤ rdsLowerIntegral a b (f i) α := by
      rw [rdsIntegral_eq_rdsLowerIntegral_of_monotoneOn hα hm_int]
      exact rdsLowerIntegral_mono hab hα hm_int.isBounded_image (hbdd i) fun x hx ↦
        Finset.sup'_le _ _ fun k hk ↦
          (hg_bounds k x hx).2.trans (hant (Finset.mem_Icc.mp hk).1 x hx)
    linarith [hg_lt i]
  obtain ⟨hsum_int, hsum_eq⟩ := rdsIntegral_finsetSum hab hbv (Finset.range (n + 1))
    fun i hi ↦ (hdiff_int_bound i hi).1
  have hgn_int_le : rdsIntegral a b (g n) α ≤
      rdsIntegral a b (h n) α + ∑ i ∈ Finset.range (n + 1), (ε' / (2 : ℝ) ^ (i + 1)) := by
    have hh_int := rdsIntegrableOn_of_continuousOn hab (hh_props n).1 hbv
    have hgn_int := rdsIntegrableOn_of_continuousOn hab (hg_cont n) hbv
    have hmono := rdsIntegral_mono hα hgn_int (hh_int.add hsum_int) hgn_le
    rw [rdsIntegral_add hh_int hsum_int, hsum_eq] at hmono
    exact hmono.trans (add_le_add le_rfl (Finset.sum_le_sum fun i hi ↦ (hdiff_int_bound i hi).2))
  have hgeom : (∑ i ∈ Finset.range (n + 1), (ε' / (2 : ℝ) ^ (i + 1))) +
      ε' / (2 : ℝ) ^ (n + 1) = ε' := by
    have hmul := congrArg (ε' * ·) (sum_inv_two_pow_succ (n + 1))
    rw [mul_add, Finset.mul_sum, mul_one] at hmul
    convert hmul using 2
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · ring
  have hhn_lt : rdsIntegral a b (h n) α < ε' := by
    have hd := hN n hn; rw [Real.dist_eq, sub_zero] at hd; exact (le_abs_self _).trans_lt hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (rdsLowerIntegral_nonneg hab hα (hbdd n) (hnn n))]
  have h2 : ε' + ε' = ε := by dsimp only [ε']; ring
  linarith [hg_lt n]

private lemma tendsto_rdsIntegral_zero_of_nonneg_mono {a b M : ℝ} (hab : a < b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) {gn : ℕ → ℝ → ℝ}
    (hbdd : ∀ n, ∀ x ∈ Set.Icc a b, |gn n x| ≤ M) (hnn : ∀ n, ∀ x ∈ Set.Icc a b, 0 ≤ gn n x)
    (hgn : ∀ n, RDSIntegrableOn (gn n) α a b)
    (hpt : ∀ x ∈ Set.Icc a b, Filter.Tendsto (fun n ↦ gn n x) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ rdsIntegral a b (gn n) α) Filter.atTop (nhds 0) := by
  have hbv := bvOn_of_monoOn hα
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hbdd 0 a ⟨le_rfl, hab.le⟩)
  have hG_mono := monotoneOn_continuousPart hα; have hG_cont := continuousOn_continuousPart hbv
  let p : ℕ → ℝ → ℝ := fun n x ↦ ⨆ k : ℕ, gn (n + k) x
  have hp_bdd_range : ∀ n, ∀ x ∈ Set.Icc a b, BddAbove (Set.range fun k ↦ gn (n + k) x) :=
    fun n x hx ↦ ⟨M, by rintro _ ⟨k, rfl⟩; exact (abs_le.mp (hbdd (n + k) x hx)).2⟩
  have hgn_le_p : ∀ n, ∀ x ∈ Set.Icc a b, gn n x ≤ p n x := fun n x hx ↦ by
    simpa using le_ciSup (f := fun k ↦ gn (n + k) x) (hp_bdd_range n x hx) 0
  have hp_le_M : ∀ n, ∀ x ∈ Set.Icc a b, p n x ≤ M := fun n x hx ↦
    ciSup_le fun k ↦ (abs_le.mp (hbdd (n + k) x hx)).2
  have hp_nn : ∀ n, ∀ x ∈ Set.Icc a b, 0 ≤ p n x := fun n x hx ↦
    (hnn n x hx).trans (hgn_le_p n x hx)
  have hp_isBdd : ∀ n, Bornology.IsBounded (p n '' Set.Icc a b) := fun n ↦
    (Metric.isBounded_Icc 0 M).subset fun _ ⟨x, hx, hpx⟩ ↦ hpx ▸ ⟨hp_nn n x hx, hp_le_M n x hx⟩
  have hp_ant : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Set.Icc a b, p n x ≤ p m x := fun m n hmn x hx ↦
    ciSup_le fun k ↦ (show n + k = m + (n - m + k) by omega) ▸
      le_ciSup (f := fun j ↦ gn (m + j) x) (hp_bdd_range m x hx) (n - m + k)
  have hp_pt : ∀ x ∈ Set.Icc a b, Filter.Tendsto (fun n ↦ p n x) Filter.atTop (nhds 0) := by
    intro x hx; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hpt x hx) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : p n x ≤ ε / 2 := ciSup_le fun k ↦ by
      have hk := hN (n + k) (by omega)
      rw [Real.dist_eq, sub_zero] at hk; exact ((le_abs_self _).trans_lt hk).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hp_nn n x hx)]; linarith
  have hG_lim : Filter.Tendsto (fun n ↦ rdsIntegral a b (gn n) (continuousPart a b α))
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_rdsLowerIntegral_zero_of_antitone hab hG_mono hG_cont hp_isBdd hp_ant hp_nn hp_pt)
      (fun n ↦ rdsIntegral_nonneg hG_mono ((rdsIntegrableOn_iff_continuousPart hbv).mp (hgn n))
        (hnn n)) fun n ↦ ?_
    have hgnG := (rdsIntegrableOn_iff_continuousPart hbv).mp (hgn n)
    rw [rdsIntegral_eq_rdsLowerIntegral_of_monotoneOn hG_mono hgnG]
    exact rdsLowerIntegral_mono hab hG_mono hgnG.isBounded_image (hp_isBdd n) (hgn_le_p n)
  have hsaltus_lim : ∀ (S : SaltusSet a b) (c : ℝ), S.IsReduced c →
      Filter.Tendsto (fun n ↦ rdsIntegral a b (gn n) (S.saltusFun c)) Filter.atTop (nhds 0) := by
    intro S c hred
    simp_rw [fun n ↦ S.rdsIntegral_saltusFun hab hred (hgn n).isBounded_image]
    simpa using tendsto_tsum_of_dominated_convergence (g := fun _ : S.pts ↦ (0 : ℝ))
      (bound := fun q : S.pts ↦ |S.weight q| * M) (S.summable_abs_weight.mul_right M)
      (fun q ↦ by simpa using (hpt q.1 (S.pts_subset q.2)).const_mul (S.weight q))
      (Eventually.of_forall fun n q ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hbdd n q.1 (S.pts_subset q.2)) (abs_nonneg _))
  have hL_lim : Filter.Tendsto (fun n ↦ rdsIntegral a b (gn n) (leftSaltus a b α))
      Filter.atTop (nhds 0) := by
    rw [leftSaltus_def]; exact hsaltus_lim (leftSaltusSet a b α) 0 (isReduced_leftSaltusSet a b α)
  have hR_lim : Filter.Tendsto (fun n ↦ rdsIntegral a b (gn n) (rightSaltus a b α))
      Filter.atTop (nhds 0) := by
    rw [rightSaltus_def]
    exact hsaltus_lim (rightSaltusSet a b α) 1 (isReduced_rightSaltusSet a b α)
  have hdec : Set.EqOn α ((continuousPart a b α + leftSaltus a b α) + rightSaltus a b α)
      (Set.Icc a b) := fun x _ ↦ saltus_decomposition_eq a b α x
  have hdecomp_int : ∀ n, rdsIntegral a b (gn n) α =
      rdsIntegral a b (gn n) (continuousPart a b α) + rdsIntegral a b (gn n) (leftSaltus a b α) +
        rdsIntegral a b (gn n) (rightSaltus a b α) := fun n ↦ by
    have hiG := (rdsIntegrableOn_iff_continuousPart hbv).mp (hgn n)
    have hiL := (isReducedSaltusFun_leftSaltus a b α).rdsIntegrableOn hab (hgn n).isBounded_image
    have hiR := (isReducedSaltusFun_rightSaltus a b α).rdsIntegrableOn hab (hgn n).isBounded_image
    rw [rdsIntegral_congr (Set.eqOn_refl (gn n) _) hdec,
      rdsIntegral_integrator_add (hiG.integrator_add hiL) hiR, rdsIntegral_integrator_add hiG hiL]
  simp_rw [hdecomp_int]; simpa using (hG_lim.add hL_lim).add hR_lim

/-- The Bounded Convergence Theorem for the Ross-Darboux-Stieltjes integral: if `{fn n}` is a
uniformly bounded sequence of `RDS_α`-integrable functions on `[a, b]` converging pointwise on
`[a, b]` to `f ∈ RDS_α[a, b]`, then `∫_a^b fn n dα` converges to `∫_a^b f dα`. -/
theorem tendsto_rdsIntegral_of_dominated_bounded {a b : ℝ} {α f : ℝ → ℝ} {fn : ℕ → ℝ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ n, ∀ x ∈ Set.Icc a b, |fn n x| ≤ M)
    (hfn : ∀ n, RDSIntegrableOn (fn n) α a b)
    (hpt : ∀ x ∈ Set.Icc a b, Filter.Tendsto (fun n ↦ fn n x) Filter.atTop (nhds (f x)))
    (hf : RDSIntegrableOn f α a b) :
    Filter.Tendsto (fun n ↦ rdsIntegral a b (fn n) α)
      Filter.atTop (nhds (rdsIntegral a b f α)) := by
  have hab := hf.lt_endpoints; have hα := hf.boundedVariationOn
  obtain ⟨M₀, hM₀⟩ := hbdd; let M : ℝ := max M₀ 0
  have hf_le_M : ∀ x ∈ Set.Icc a b, |f x| ≤ M := fun x hx ↦
    le_of_tendsto (hpt x hx).abs
      (Eventually.of_forall fun n ↦ (hM₀ n x hx).trans (le_max_left M₀ 0))
  have hmono_case : ∀ {β : ℝ → ℝ}, MonotoneOn β (Set.Icc a b) →
      (∀ n, RDSIntegrableOn (fn n) β a b) → RDSIntegrableOn f β a b →
      Filter.Tendsto (fun n ↦ rdsIntegral a b (fn n) β) Filter.atTop
        (nhds (rdsIntegral a b f β)) := by
    intro β hβ hfnβ hfβ
    let gn : ℕ → ℝ → ℝ := fun n x ↦ |fn n x - f x|
    have hgn_bdd : ∀ n, ∀ x ∈ Set.Icc a b, |gn n x| ≤ 2 * M := fun n x hx ↦ by
      dsimp only [gn]; rw [abs_abs]
      exact (abs_sub _ _).trans
        (by linarith [(hM₀ n x hx).trans (le_max_left M₀ 0), hf_le_M x hx])
    have hgn_int : ∀ n, RDSIntegrableOn (gn n) β a b := fun n ↦ ((hfnβ n).sub hfβ).abs
    have hgn_lim := tendsto_rdsIntegral_zero_of_nonneg_mono hab hβ hgn_bdd
      (fun _ _ _ ↦ abs_nonneg _) hgn_int
      (fun x hx ↦ by simpa [gn] using ((hpt x hx).sub_const (f x)).abs)
    have hdiff_lim : Filter.Tendsto (fun n ↦ rdsIntegral a b (fn n) β - rdsIntegral a b f β)
        Filter.atTop (nhds 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgn_lim
          (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
      rw [Real.norm_eq_abs, ← rdsIntegral_sub (hfnβ n) hfβ]
      refine abs_le.mpr ⟨?_, rdsIntegral_mono hβ ((hfnβ n).sub hfβ) (hgn_int n)
        fun _ _ ↦ le_abs_self _⟩
      rw [← rdsIntegral_neg (hgn_int n)]
      exact rdsIntegral_mono hβ (hgn_int n).neg ((hfnβ n).sub hfβ) fun _ _ ↦ neg_abs_le _
    simpa using hdiff_lim.add_const (rdsIntegral a b f β)
  obtain ⟨hfP, hfN⟩ := (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mp hf
  have hfnP := fun n ↦ ((rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mp (hfn n)).1
  have hfnN := fun n ↦ ((rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mp (hfn n)).2
  rw [rdsIntegral_eq_posVariationFun_sub_negVariationFun hf]
  exact ((hmono_case (monotoneOn_posVariationFun hab.le hα) hfnP hfP).sub
    (hmono_case (monotoneOn_negVariationFun hab.le hα) hfnN hfN)).congr fun n ↦
      (rdsIntegral_eq_posVariationFun_sub_negVariationFun (hfn n)).symm


/-! ### Concrete non-degenerate intended-domain witness -/

private lemma bernoulli_sub_bound {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * δ ≤ (1 - δ) ^ k
  | 0 => by simp
  | k + 1 => by
    have hmul := mul_le_mul_of_nonneg_right (bernoulli_sub_bound hδ0 hδ1 k) (sub_nonneg.mpr hδ1)
    have hsq : 0 ≤ (k : ℝ) * δ ^ 2 := by positivity
    rw [pow_succ, Nat.cast_add, Nat.cast_one]; nlinarith

/-- Concrete non-degenerate witness on `[-1, 1]` instantiating the RDS Bounded Convergence Theorem
and signed Lebesgue-Stieltjes integral agreement for the non-monotone bounded-variation integrator
`α(x) = x + H_{1/3}(x) - (1/2) H_0(x - 1/2)` and the uniformly bounded, non-uniformly-convergent
sequence `fn n x = 1 / (n + 1)` at `x = 0`, `x ^ (n + 1)` on `(0, 1)`, and `0` elsewhere. -/
theorem bct_nondegenerate_witness :
    let α : ℝ → ℝ := fun x ↦ x + heavisideFun (1 / 3) x - (1 / 2) * heavisideFun 0 (x - 1 / 2)
    let fn : ℕ → ℝ → ℝ := fun n x ↦
      if x = 0 then (1 : ℝ) / ((n : ℝ) + 1) else if 0 < x ∧ x < 1 then x ^ (n + 1) else 0
    BoundedVariationOn α (Set.Icc (-1) 1) ∧
    ¬ MonotoneOn α (Set.Icc (-1) 1) ∧
    (∀ n, ∀ x ∈ Set.Icc (-1) 1, |fn n x| ≤ 1) ∧
    (∀ x ∈ Set.Icc (-1) 1, Filter.Tendsto (fun n ↦ fn n x) Filter.atTop (nhds 0)) ∧
    ¬ TendstoUniformlyOn fn 0 Filter.atTop (Set.Icc (-1) 1) ∧
    (∃ hfn : ∀ n, RDSIntegrableOn (fn n) α (-1) 1,
      0 < rdsIntegral (-1) 1 (fn 0) α ∧
      Filter.Tendsto (fun n ↦ rdsIntegral (-1) 1 (fn n) α) Filter.atTop (nhds 0) ∧
      ∀ n, rdsIntegral (-1) 1 (fn n) α =
        ∫ᵛ x in Set.Icc (-1) 1, fn n x ∂<•
          stieltjesVectorMeasure (by norm_num) (hfn n).boundedVariationOn) := by
  intro α fn; have hab : (-1 : ℝ) < 1 := by norm_num
  have hid_bv : BoundedVariationOn (fun x : ℝ ↦ x) (Set.Icc (-1) 1) := bvOn_of_monoOn monotoneOn_id
  have hh1_eq : heavisideFun (1 / 3) = fun x ↦ heavisideFun (1 / 3) (x - 0) := by ext x; simp
  have hh1_bv : BoundedVariationOn (heavisideFun (1 / 3)) (Set.Icc (-1) 1) :=
    hh1_eq ▸ boundedVariationOn_heavisideFun_sub (1 / 3) 0 (-1) 1
  have hh2_bv : BoundedVariationOn (fun x ↦ (1 / 2 : ℝ) * heavisideFun 0 (x - 1 / 2))
      (Set.Icc (-1) 1) := bvOn_const_mul (1 / 2)
        (boundedVariationOn_heavisideFun_sub 0 (1 / 2) (-1) 1)
  have hα_bv : BoundedVariationOn α (Set.Icc (-1) 1) := (hid_bv.add hh1_bv).sub hh2_bv
  have hα_not_mono : ¬ MonotoneOn α (Set.Icc (-1) 1) := fun hm ↦ by
    have hle := @hm (1 / 2) ⟨by norm_num, by norm_num⟩ (3 / 4) ⟨by norm_num, by norm_num⟩
      (by norm_num)
    have hv1 : α (1 / 2) = 3 / 2 := by
      dsimp only [α]
      rw [heavisideFun_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sub_self, heavisideFun_zero]; ring
    have hv2 : α (3 / 4) = 5 / 4 := by
      dsimp only [α]; rw [heavisideFun_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
        heavisideFun_of_pos (by norm_num : (0 : ℝ) < 3 / 4 - 1 / 2)]; ring
    linarith
  have hfn_bdd : ∀ n, ∀ x ∈ Set.Icc (-1) 1, |fn n x| ≤ 1 := fun n x _ ↦ by
    dsimp only [fn]; split_ifs with _ hx01
    · rw [abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by positivity)
    · rw [abs_of_pos (pow_pos hx01.1 _)]; exact pow_le_one₀ hx01.1.le hx01.2.le
    · norm_num
  have hfn_pt : ∀ x ∈ Set.Icc (-1) 1, Filter.Tendsto (fun n ↦ fn n x) Filter.atTop (nhds 0) := by
    intro x _; by_cases hx0 : x = 0
    · subst hx0; exact tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [fn, one_div]
    · by_cases hx01 : 0 < x ∧ x < 1
      · exact ((tendsto_pow_atTop_nhds_zero_of_lt_one hx01.1.le hx01.2).comp
          (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp [fn, hx0, hx01]
      · simp [fn, hx0, hx01]
  have hfn_not_unif : ¬ TendstoUniformlyOn fn 0 Filter.atTop (Set.Icc (-1) 1) := fun hunif ↦ by
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif (1 / 4) (by norm_num)).exists
    let δ : ℝ := 1 / (2 * ((n : ℝ) + 1))
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ < 1 := div_lt_one (by positivity) |>.mpr (by linarith)
    let x : ℝ := 1 - δ
    have hx_Icc : x ∈ Set.Icc (-1) 1 := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    have hx0 : x ≠ 0 := by dsimp [x]; linarith
    have hx01 : 0 < x ∧ x < 1 := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    have hge : (1 / 2 : ℝ) ≤ fn n x := by
      rw [show fn n x = (1 - δ) ^ (n + 1) by simp [fn, hx0, hx01, x]]
      have hb := bernoulli_sub_bound hδ_pos.le hδ_lt.le (n + 1)
      have hprod : ((n + 1 : ℕ) : ℝ) * δ = 1 / 2 := by dsimp only [δ]; push_cast; field_simp
      linarith
    have hlt := hn x hx_Icc
    rw [Real.dist_eq, Pi.zero_apply, zero_sub, abs_neg, abs_of_pos (by linarith)] at hlt; linarith
  have hfn_int_for : ∀ {β : ℝ → ℝ}, BoundedVariationOn β (Set.Icc (-1) 1) →
      ∀ n, RDSIntegrableOn (fn n) β (-1) 1 := fun {β} hβ n ↦ by
    let gcont : ℝ → ℝ := fun x ↦ max 0 x ^ (n + 1)
    let s0 : ℝ → ℝ :=
      fun x ↦ (1 / ((n : ℝ) + 1)) * (heavisideFun 1 (x - 0) - heavisideFun 0 (x - 0))
    let s1 : ℝ → ℝ := fun x ↦ heavisideFun 1 (x - 1) - heavisideFun 0 (x - 1)
    have hg_int := rdsIntegrableOn_of_continuousOn hab
      (by dsimp only [gcont]; fun_prop : Continuous gcont).continuousOn hβ
    have hs0_step : IsStepFun (-1) 1 s0 :=
      ((isStepFun_heavisideFun_sub hab 1 0).sub (isStepFun_heavisideFun_sub hab 0 0)).const_mul _
    have hs1_step : IsStepFun (-1) 1 s1 :=
      (isStepFun_heavisideFun_sub hab 1 1).sub (isStepFun_heavisideFun_sub hab 0 1)
    refine ((hg_int.add (hs0_step.rdsIntegrableOn hβ)).sub (hs1_step.rdsIntegrableOn hβ)).congr
      (fun x hx ↦ ?_) (Set.eqOn_refl β _)
    simp only [Pi.sub_apply, Pi.add_apply, gcont, s0, s1, fn]
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · have hne1 : x - 1 < 0 := by linarith
      have hn01 : ¬ (0 < x ∧ x < 1) := fun h ↦ hlt.not_gt h.1
      simp only [max_eq_left hlt.le, zero_pow (Nat.succ_ne_zero n), sub_zero,
        heavisideFun_of_neg hlt, heavisideFun_of_neg hne1, hlt.ne, hn01, ↓reduceIte]; ring
    · simp only [max_self, zero_pow (Nat.succ_ne_zero n), sub_self, heavisideFun_zero,
        heavisideFun_of_neg (by norm_num : (0 : ℝ) - 1 < 0), ↓reduceIte]; ring
    · rcases hx.2.lt_or_eq with hlt1 | rfl
      · have hne1 : x - 1 < 0 := sub_neg.mpr hlt1
        have h01 : 0 < x ∧ x < 1 := ⟨hgt, hlt1⟩
        simp only [max_eq_right hgt.le, sub_zero, heavisideFun_of_pos hgt,
          heavisideFun_of_neg hne1, hgt.ne', h01, and_self, ↓reduceIte]; ring
      · simp only [max_eq_right zero_le_one, one_pow, sub_zero, heavisideFun_of_pos zero_lt_one,
          sub_self, heavisideFun_zero, one_ne_zero, lt_self_iff_false, and_false, ↓reduceIte]; ring
  have hfn_int : ∀ n, RDSIntegrableOn (fn n) α (-1) 1 := hfn_int_for hα_bv
  have hfn0_pos : 0 < rdsIntegral (-1) 1 (fn 0) α := by
    have hi_id := hfn_int_for hid_bv 0
    have hi_h1 := hh1_eq.symm ▸ rdsIntegrableOn_heavisideFun_sub_of_mem_Ioo
      (f := fn 0) (x₀ := 0) ⟨by norm_num, by norm_num⟩ (1 / 3) hi_id.isBounded_image
    have hi_h2_raw := rdsIntegrableOn_heavisideFun_sub_of_mem_Ioo
      (f := fn 0) (x₀ := 1 / 2) ⟨by norm_num, by norm_num⟩ 0 hi_id.isBounded_image
    have hid_nn : 0 ≤ rdsIntegral (-1) 1 (fn 0) (fun x ↦ x) :=
      rdsIntegral_nonneg monotoneOn_id hi_id fun x _ ↦ by
        dsimp only [fn]; split_ifs with _ hx01
        · positivity
        · exact pow_nonneg hx01.1.le _
        · exact le_rfl
    have hh1_val : rdsIntegral (-1) 1 (fn 0) (heavisideFun (1 / 3)) = 1 := by
      rw [hh1_eq, rdsIntegral_heavisideFun_sub_of_mem_Ioo (x₀ := 0) ⟨by norm_num, by norm_num⟩
        (1 / 3) hi_id.isBounded_image]; simp [fn]
    have hh2_val : rdsIntegral (-1) 1 (fn 0) (fun x ↦ heavisideFun 0 (x - 1 / 2)) = 1 / 2 := by
      rw [rdsIntegral_heavisideFun_sub_of_mem_Ioo (x₀ := 1 / 2) ⟨by norm_num, by norm_num⟩
        0 hi_id.isBounded_image]; norm_num [fn]
    have hα_decomp : α = ((fun x : ℝ ↦ x) + heavisideFun (1 / 3)) -
        fun x ↦ (1 / 2 : ℝ) * heavisideFun 0 (x - 1 / 2) := rfl
    rw [hα_decomp, rdsIntegral_integrator_sub (hi_id.integrator_add hi_h1)
        (hi_h2_raw.integrator_const_mul (1 / 2)), rdsIntegral_integrator_add hi_id hi_h1,
      rdsIntegral_integrator_const_mul hi_h2_raw (1 / 2), hh1_val, hh2_val]; linarith
  have h0_int : RDSIntegrableOn 0 α (-1) 1 := (isStepFun_const hab 0).rdsIntegrableOn hα_bv
  have hbct : Filter.Tendsto (fun n ↦ rdsIntegral (-1) 1 (fn n) α) Filter.atTop (nhds 0) := by
    simpa only [rdsIntegral_zero] using
      tendsto_rdsIntegral_of_dominated_bounded (f := 0) ⟨1, hfn_bdd⟩ hfn_int hfn_pt h0_int
  exact ⟨hα_bv, hα_not_mono, hfn_bdd, hfn_pt, hfn_not_unif, hfn_int, hfn0_pos, hbct,
    fun n ↦ rdsIntegral_eq_setIntegral_stieltjesVectorMeasure (hfn_int n)⟩


end Papers.arxiv_2405_18341
