module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Rodríguez-Arenas, Jochen
   Wengenroth, "Smirnov-decompositions of vector fields", arXiv:2405.13406,
   https://arxiv.org/abs/2405.13406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13406.ChargeProperties

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Smirnov Decompositions of Vector Fields: Dual Variation and Curve Charges

Open-set dual characterization of total variation and elementary curve charge properties from
Section 2 of `arXiv:2405.13406` (Alberto Rodríguez-Arenas and Jochen Wengenroth,
*Smirnov-decompositions of vector fields*), proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2405_13406.variation_real_open_eq_sSup`: dual characterization of
  $\lvert\!\lvert\mu\rvert\!\rvert(E)$ for open sets $E \subseteq \mathbb{R}^n$ via smooth test
  fields $\varphi \in \mathscr{D}(E)^n$ with $\lvert\varphi\rvert \le 1$.
* `Papers.arxiv_2405_13406.measure_eq_of_open_le_of_univ_eq`: outer-regularity equality for
  finite Borel measures satisfying $\rho(E) \le \varrho(E)$ on open sets and
  $\rho(\mathbb{R}^n) = \varrho(\mathbb{R}^n)$.
* `Papers.arxiv_2405_13406.chargePair_curveCharge`,
  `Papers.arxiv_2405_13406.curveCharge_variation_le`,
  `Papers.arxiv_2405_13406.totalVar_curveCharge_le_curveLength`,
  `Papers.arxiv_2405_13406.totalVar_curveCharge_eq_curveLength_iff`: pairing, variation bound,
  and length-saturation equivalence for elementary curve charges $[\gamma]$.
* `Papers.arxiv_2405_13406.curveCharge_grad_pair`,
  `Papers.arxiv_2405_13406.hasSignedMeasureDiv_curveCharge`: distributional divergence
  $\mathrm{div}([\gamma]) = \delta_{\gamma(0)} - \delta_{\gamma(\ell)}$.

## Source correspondence

* Section 2 (`SmirnovDecomposition-arxiv.tex`, lines 268–327): open-set dual formula for
  $\lvert\!\lvert\mu\rvert\!\rvert(E)$, variation bound and saturation equivalence `\label{eom}`
  for $[\gamma]$, and distributional divergence of $[\gamma]$.
* Section 3 (`SmirnovDecomposition-arxiv.tex`, lines 966–967) and Section 4 (lines 1112–1114):
  outer-regularity equality principle for finite positive Borel measures on $\mathbb{R}^n$.

## Formalization Notes

None.
-/

public section

open scoped Distributions ENNReal Function InnerProductSpace MeasureTheory NNReal Topology
open MeasureTheory Set

namespace Papers.arxiv_2405_13406

/-! ### Local Measure and Simple Function Helpers -/

private lemma isBounded_of_norm_le {α E : Type*} [SeminormedAddCommGroup E]
    {f : α → E} (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    Bornology.IsBounded (Set.range f) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hC x

private lemma integrable_of_measurable_norm_le {α : Type*} [MeasurableSpace α]
    (m : Measure α) [IsFiniteMeasure m] {g : α → ℝ}
    (hgm : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    Integrable g m :=
  Integrable.of_bound hgm.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

private lemma integrable_of_measurable_bounded {α : Type*} [MeasurableSpace α]
    (m : Measure α) [IsFiniteMeasure m] {g : α → ℝ}
    (hgm : Measurable g) (hgb : Bornology.IsBounded (Set.range g)) :
    Integrable g m := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hgb
  exact integrable_of_measurable_norm_le m hgm C fun x ↦ hC (g x) ⟨x, rfl⟩

private lemma integrable_norm_sub_of_le_one {α : Type*} [MeasurableSpace α]
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [MeasurableSub₂ E]
    (m : Measure α) [IsFiniteMeasure m] {f g : α → E}
    (hfm : Measurable f) (hgm : Measurable g) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    Integrable (fun x ↦ ‖f x - g x‖) m :=
  integrable_of_measurable_norm_le m (hfm.sub hgm).norm 2 fun x ↦ by
    rw [Real.norm_eq_abs, abs_norm]
    exact (norm_sub_le _ _).trans (by linarith [hf x, hg x])

private lemma coord_measurable_of_measurable {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφm : Measurable φ) (j : Fin n) :
    Measurable (fun x ↦ φ x j) := by
  have h : (fun x ↦ φ x j) = (fun v : EuclideanSpace ℝ (Fin n) ↦ coordCLM n j v) ∘ φ := by
    ext x; simp
  rw [h]
  exact (coordCLM n j).continuous.measurable.comp hφm

private lemma coord_isBounded_of_isBounded {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφb : Bornology.IsBounded (Set.range φ)) (j : Fin n) :
    Bornology.IsBounded (Set.range (fun x ↦ φ x j)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hφb
  exact isBounded_of_norm_le C fun x ↦
    (PiLp.norm_apply_le (φ x) j).trans (hC (φ x) ⟨x, rfl⟩)

private lemma simpleFunc_eq_sum_erase_zero {α : Type*} [MeasurableSpace α]
    {V : Type*} [AddCommMonoid V] [DecidableEq V] (s : SimpleFunc α V) (x : α) :
    s x = ∑ v ∈ s.range.erase 0, (s ⁻¹' {v}).indicator (fun _ ↦ v) x := by
  by_cases hx : s x = 0
  · rw [hx, Finset.sum_eq_zero]; intro v hv
    simp [Set.indicator, hx, Ne.symm (Finset.mem_erase.mp hv).1]
  · have hmem : s x ∈ s.range.erase 0 := Finset.mem_erase.mpr ⟨hx, s.mem_range_self x⟩
    rw [Finset.sum_eq_single (s x)]
    · simp
    · intro v _ hne; simp [Set.indicator, Ne.symm hne]
    · intro hnot; exact absurd hmem hnot

/-! ### Open-Set Dual Characterization of Variation -/

section OpenDualVariation

private lemma exists_smooth_bump_approx_compact {n : ℕ} (μ : Charge n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKU : K ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : 𝓓(RnOpen n, ℝ),
      tsupport χ ⊆ U ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
      (∀ x ∈ K, χ x = 1) ∧ μ.variation.real (tsupport χ \ K) ≤ ε := by
  let V : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun m ↦ {x | ∃ y ∈ K, dist x y < 1 / ((m : ℝ) + 1)}
  have hV_open : ∀ m, IsOpen (V m) := fun m ↦ by
    have hV_eq : V m = ⋃ y ∈ K, Metric.ball y (1 / ((m : ℝ) + 1)) := by
      ext x; simp [V, Metric.mem_ball]
    rw [hV_eq]; exact isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hKV : ∀ m, K ⊆ V m := fun _ x hx ↦ ⟨x, hx, by rw [dist_self]; positivity⟩
  have hInter_empty : (⋂ m : ℕ, (V m \ K)) = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
    rintro h
    have hx_clos : x ∈ closure K := Metric.mem_closure_iff.mpr fun δ hδ ↦ by
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ; obtain ⟨y, hyK, hy⟩ := (h m).1
      exact ⟨y, hyK, lt_trans hy hm⟩
    exact (h 0).2 (hK.isClosed.closure_eq ▸ hx_clos)
  have htend : Filter.Tendsto (fun m ↦ μ.variation (V m \ K)) Filter.atTop (𝓝 0) := by
    rw [← measure_empty (μ := μ.variation), ← hInter_empty]
    exact tendsto_measure_iInter_atTop
      (fun m ↦ ((hV_open m).measurableSet.diff hK.measurableSet).nullMeasurableSet)
      (fun _ _ hij ↦ Set.sdiff_subset_sdiff_left fun _ ⟨y, hyK, hy⟩ ↦
        ⟨y, hyK, lt_of_lt_of_le hy (by gcongr)⟩) ⟨0, measure_ne_top _ _⟩
  have htend_real : Filter.Tendsto (fun m ↦ μ.variation.real (V m \ K)) Filter.atTop (𝓝 0) := by
    change Filter.Tendsto (ENNReal.toReal ∘ fun m ↦ μ.variation (V m \ K)) Filter.atTop (𝓝 0)
    simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (htend_real.eventually (Iic_mem_nhds hε))
  let W : Set (EuclideanSpace ℝ (Fin n)) := U ∩ V m
  have hball : ∀ x : EuclideanSpace ℝ (Fin n),
      ∃ r : ℝ, 0 < r ∧ (x ∈ K → Metric.closedBall x (2 * r) ⊆ W) := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.mp (hU.inter (hV_open m)) x
        (Set.subset_inter hKU (hKV m) hx)
      exact ⟨δ / 3, by linarith, fun _ ↦ (Metric.closedBall_subset_ball (by linarith)).trans hδW⟩
    · exact ⟨1, zero_lt_one, fun h' ↦ False.elim (hx h')⟩
  choose r hr_pos hr_sub using hball
  classical
  obtain ⟨I, hIK, hI_cov⟩ := hK.elim_nhds_subcover
    (fun x ↦ Metric.ball x (r x)) (fun x _ ↦ Metric.ball_mem_nhds x (hr_pos x))
  let bc : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffBump x := fun x ↦
    ⟨r x, 2 * r x, hr_pos x, by linarith [hr_pos x]⟩
  let χFun : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ 1 - ∏ x ∈ I, (1 - (bc x) y)
  have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χFun :=
    contDiff_const.sub (contDiff_prod fun x _ ↦ contDiff_const.sub (bc x).contDiff)
  have hχ_nonneg : ∀ y, 0 ≤ χFun y := fun y ↦ by
    simp only [χFun, sub_nonneg]
    exact Finset.prod_le_one₀ (fun x _ ↦ sub_nonneg.mpr (bc x).le_one)
      (fun x _ ↦ sub_le_self 1 (bc x).nonneg)
  have hχ_le_one : ∀ y, χFun y ≤ 1 := fun y ↦ by
    simp only [χFun, sub_le_self_iff]
    exact Finset.prod_nonneg fun x _ ↦ sub_nonneg.mpr (bc x).le_one
  have hχ_one_on_K : ∀ y ∈ K, χFun y = 1 := fun y hy ↦ by
    obtain ⟨x₀, hx₀I, hy_ball⟩ := Set.mem_iUnion₂.mp (hI_cov hy)
    have hb1 : (bc x₀) y = 1 :=
      (bc x₀).one_of_mem_closedBall (Metric.ball_subset_closedBall hy_ball)
    simp only [χFun, sub_eq_self]
    exact Finset.prod_eq_zero hx₀I (by simp [hb1])
  let Bunion : Set (EuclideanSpace ℝ (Fin n)) := ⋃ x ∈ I, Metric.closedBall x (2 * r x)
  have hsupp_sub : Function.support χFun ⊆ Bunion := fun y hy ↦ by
    by_contra hyB
    have hprod1 : ∏ x ∈ I, (1 - (bc x) y) = 1 := by
      refine Finset.prod_eq_one fun x hxI ↦ ?_
      have hdist : 2 * r x ≤ dist y x := by
        by_contra hlt; push Not at hlt
        exact hyB (Set.mem_iUnion₂.mpr ⟨x, hxI, Metric.mem_closedBall.mpr (le_of_lt hlt)⟩)
      simp [(bc x).zero_of_le_dist hdist]
    exact hy (by simp [χFun, hprod1])
  have htsupp_sub_B : tsupport χFun ⊆ Bunion :=
    (I.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall).closure_subset_iff.mpr
      hsupp_sub
  have htsupp_W : tsupport χFun ⊆ W := htsupp_sub_B.trans (Set.iUnion₂_subset fun x hxI ↦
    hr_sub x (hIK x hxI))
  let χ : 𝓓(RnOpen n, ℝ) := ⟨χFun, hχ_smooth,
    (I.finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_closedBall _ _).of_isClosed_subset
      isClosed_closure htsupp_sub_B, by simp⟩
  exact ⟨χ, htsupp_W.trans Set.inter_subset_left, hχ_nonneg, hχ_le_one, hχ_one_on_K,
    (measureReal_mono (Set.sdiff_subset_sdiff_left (htsupp_W.trans Set.inter_subset_right))).trans
      (hm m le_rfl)⟩

private lemma exists_pairwiseDisjoint_open_nhds {n : ℕ} {ι : Type*} (J : Finset ι)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {K : ι → Set (EuclideanSpace ℝ (Fin n))} (hK_comp : ∀ i ∈ J, IsCompact (K i))
    (hK_sub : ∀ i ∈ J, K i ⊆ U) (hK_disj : (J : Set ι).PairwiseDisjoint K) :
    ∃ W : ι → Set (EuclideanSpace ℝ (Fin n)), (∀ i ∈ J, IsOpen (W i)) ∧
      (∀ i ∈ J, K i ⊆ W i) ∧ (∀ i ∈ J, W i ⊆ U) ∧ (J : Set ι).PairwiseDisjoint W := by
  classical
  have hrad : ∀ (i : ι) (x : EuclideanSpace ℝ (Fin n)), ∃ r : ℝ, 0 < r ∧
      (i ∈ J → x ∈ K i → Metric.ball x (2 * r) ⊆ U \ (⋃ j ∈ J.erase i, K j)) := by
    intro i x
    by_cases hi : i ∈ J
    · by_cases hx : x ∈ K i
      · have hclosed : IsClosed (⋃ j ∈ J.erase i, K j) :=
          (J.erase i).finite_toSet.isClosed_biUnion fun j hj ↦
            (hK_comp j (Finset.mem_of_mem_erase hj)).isClosed
        have hx_in : x ∈ U \ (⋃ j ∈ J.erase i, K j) := by
          refine ⟨hK_sub i hi hx, ?_⟩
          simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
          intro j hj hxj
          exact Set.disjoint_left.mp
            (hK_disj hi (Finset.mem_of_mem_erase hj) (Finset.mem_erase.mp hj).1.symm) hx hxj
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (hU.sdiff hclosed) x hx_in
        exact ⟨δ / 3, by linarith, fun _ _ ↦ (Metric.ball_subset_ball (by linarith)).trans hδ_sub⟩
      · exact ⟨1, zero_lt_one, fun _ h' ↦ False.elim (hx h')⟩
    · exact ⟨1, zero_lt_one, fun h' _ ↦ False.elim (hi h')⟩
  choose r hr_pos hr_sub using hrad
  let W : ι → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦
    ⋃ x ∈ K i, Metric.ball x (r i x)
  refine ⟨W,
    fun i _ ↦ isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball,
    fun i _ x hx ↦ Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (hr_pos i x)⟩,
    fun i hi ↦ Set.iUnion₂_subset fun x hx ↦
      (Metric.ball_subset_ball (by linarith [hr_pos i x])).trans
        ((hr_sub i x hi hx).trans Set.sdiff_subset), ?_⟩
  intro i hi j hj hij; change Disjoint (W i) (W j); rw [Set.disjoint_left]; intro z hzi hzj
  obtain ⟨x, hxK, hzx⟩ := Set.mem_iUnion₂.mp hzi
  obtain ⟨y, hyK, hzy⟩ := Set.mem_iUnion₂.mp hzj
  rw [Metric.mem_ball, dist_comm] at hzx
  rw [Metric.mem_ball] at hzy
  have hxy : dist x y < r i x + r j y :=
    lt_of_le_of_lt (dist_triangle x z y) (add_lt_add hzx hzy)
  rcases le_total (r j y) (r i x) with hle | hle
  · have hy_ball : y ∈ Metric.ball x (2 * r i x) := by
      rw [Metric.mem_ball, dist_comm]; linarith
    exact (hr_sub i x hi hxK hy_ball).2
      (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, hj⟩, hyK⟩)
  · have hx_ball : x ∈ Metric.ball y (2 * r j y) := by rw [Metric.mem_ball]; linarith
    exact (hr_sub j y hj hyK hx_ball).2
      (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨hij, hi⟩, hxK⟩)

/-- Open-set dual characterization of the variation measure of a charge $\mu$: for every open set
$E \subseteq \mathbb{R}^n$,
$\lvert\!\lvert\mu\rvert\!\rvert(E) =
\sup \{ \langle \mu, \varphi \rangle : \varphi \in \mathscr{D}(\mathbb{R}^n, \mathbb{R}^n),\;
\mathrm{supp}(\varphi) \subseteq E,\; \lvert\varphi\rvert \le 1 \}$. -/
theorem variation_real_open_eq_sSup {n : ℕ} (μ : Charge n)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E) :
    μ.variation.real E =
      sSup { r : ℝ | ∃ (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))),
        tsupport φ ⊆ E ∧ (∀ x, ‖φ x‖ ≤ 1) ∧ chargeTestPair μ φ = r } := by
  let S : Set ℝ := { r : ℝ | ∃ (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))),
    tsupport φ ⊆ E ∧ (∀ x, ‖φ x‖ ≤ 1) ∧ chargeTestPair μ φ = r }
  have h0S : (0 : ℝ) ∈ S := ⟨0, by simp, fun _ ↦ by simp, chargeTestPair_zero_right μ⟩
  have hS_upper : ∀ r ∈ S, r ≤ μ.variation.real E := by
    rintro r ⟨φ, hφ_supp, hφ_norm, rfl⟩
    have hφ_m : Measurable (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
      φ.continuous.measurable
    have hnorm_le : ∀ x, ‖φ x‖ ≤ E.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
      by_cases hx : x ∈ E
      · simp [hx, hφ_norm x]
      · simp [hx, image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hφ_supp hmem)]
    calc chargeTestPair μ φ = chargePair μ φ := chargeTestPair_def μ φ
      _ ≤ |chargePair μ φ| := le_abs_self _
      _ ≤ ∫ x, ‖φ x‖ ∂μ.variation :=
        abs_chargePair_le μ hφ_m (isBounded_of_norm_le 1 hφ_norm)
      _ ≤ ∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x ∂μ.variation :=
        integral_mono (integrable_of_measurable_norm_le μ.variation hφ_m.norm 1 fun x ↦ by
            simpa using hφ_norm x)
          ((integrableOn_const (measure_ne_top _ E)).integrable_indicator hE.measurableSet) hnorm_le
      _ = μ.variation.real E := by rw [integral_indicator hE.measurableSet]; simp [smul_eq_mul]
  refine le_antisymm ?_ (csSup_le ⟨0, h0S⟩ hS_upper)
  refine le_of_forall_lt fun b hb ↦ ?_; change b < sSup S
  by_cases hb0 : b < 0
  · exact lt_of_lt_of_le hb0 (le_csSup ⟨μ.variation.real E, hS_upper⟩ h0S)
  push Not at hb0
  let δ : ℝ := (μ.variation.real E - b) / 4
  have hδ : 0 < δ := by
    have hsub : 0 < μ.variation.real E - b := sub_pos.mpr hb
    linarith [show δ = (μ.variation.real E - b) / 4 from rfl]
  obtain ⟨f, hf_meas, hf_le, _, hf_ae_norm, _, hf_pair⟩ := exists_polarDensity μ
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := E.indicator f
  have hg_meas : Measurable g := hf_meas.indicator hE.measurableSet
  have hg_norm : ∀ x, ‖g x‖ ≤ 1 := fun x ↦ by by_cases hx : x ∈ E <;> simp [g, hx, hf_le x]
  have hfg_int : ∫ x, ⟪f x, g x⟫_ℝ ∂μ.variation = μ.variation.real E := by
    have h1 : ∀ x, ⟪f x, g x⟫_ℝ = E.indicator (fun x ↦ ‖f x‖ ^ 2) x := fun x ↦ by
      by_cases hx : x ∈ E <;> simp [g, hx]
    simp_rw [h1]; rw [integral_indicator hE.measurableSet]
    have hae_sq : ∀ᵐ x ∂(μ.variation.restrict E), ‖f x‖ ^ 2 = (1 : ℝ) := by
      filter_upwards [ae_restrict_of_ae hf_ae_norm] with x hx; rw [hx]; norm_num
    rw [integral_congr_ae hae_sq]; simp [smul_eq_mul]
  let B1 : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1
  have h0B1 : (0 : EuclideanSpace ℝ (Fin n)) ∈ B1 := by simp [B1]
  let sm : ℕ → SimpleFunc (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    fun m ↦ SimpleFunc.piecewise E hE.measurableSet (SimpleFunc.approxOn g hg_meas B1 0 h0B1 m) 0
  have hsm_norm : ∀ m x, ‖sm m x‖ ≤ 1 := fun m x ↦ by
    by_cases hx : x ∈ E
    · simp only [sm, SimpleFunc.piecewise_apply, hx, ↓reduceIte]
      simpa [B1] using SimpleFunc.approxOn_mem hg_meas h0B1 m x
    · simp [sm, SimpleFunc.piecewise_apply, hx]
  have htend_sm : Filter.Tendsto (fun m ↦ ∫ x, ‖g x - sm m x‖ ∂μ.variation)
      Filter.atTop (𝓝 0) := by
    rw [← integral_zero (EuclideanSpace ℝ (Fin n)) ℝ (μ := μ.variation)]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ))
      (fun m ↦ (hg_meas.sub (sm m).measurable).norm.aestronglyMeasurable) (integrable_const 2)
      (fun m ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_norm]
        exact (norm_sub_le _ _).trans (by linarith [hg_norm x, hsm_norm m x]))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hlim : Filter.Tendsto (fun m ↦ sm m x) Filter.atTop (𝓝 (g x)) := by
      by_cases hx : x ∈ E
      · simp only [sm, SimpleFunc.piecewise_apply, hx, ↓reduceIte]
        exact SimpleFunc.tendsto_approxOn hg_meas h0B1 (subset_closure (by simp [B1, hg_norm x]))
      · simp [sm, SimpleFunc.piecewise_apply, hx, g]
    have hlim_sub : Filter.Tendsto (fun m ↦ ‖g x - sm m x‖) Filter.atTop (𝓝 ‖g x - g x‖) :=
      (tendsto_const_nhds.sub hlim).norm
    rwa [sub_self, norm_zero] at hlim_sub
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (htend_sm.eventually (Iio_mem_nhds hδ))
  let s : SimpleFunc (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) := sm m₀
  have hs_int_lt : ∫ x, ‖g x - s x‖ ∂μ.variation < δ := hm₀ m₀ le_rfl
  have hs_supp : ∀ x ∉ E, s x = 0 := fun x hx ↦ by simp [s, sm, SimpleFunc.piecewise_apply, hx]
  have hs_norm : ∀ x, ‖s x‖ ≤ 1 := hsm_norm m₀
  let J : Finset (EuclideanSpace ℝ (Fin n)) := s.range.erase 0
  let M : ℝ := (J.card : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hcomp_approx : ∀ v : {v // v ∈ J}, ∃ K : Set (EuclideanSpace ℝ (Fin n)),
      IsCompact K ∧ K ⊆ s ⁻¹' {v.1} ∧ μ.variation.real ((s ⁻¹' {v.1}) \ K) ≤ δ / M := fun v ↦ by
    have hAv : MeasurableSet (s ⁻¹' {v.1}) := s.measurableSet_preimage {v.1}
    have hε' : ENNReal.ofReal (δ / M) ≠ 0 := by
      simp [ENNReal.ofReal_eq_zero, not_le.mpr (div_pos hδ hM_pos)]
    obtain ⟨K, hK_sub, hK_comp, hK_lt⟩ :=
      hAv.exists_isCompact_lt_add (measure_ne_top μ.variation (s ⁻¹' {v.1})) hε'
    refine ⟨K, hK_comp, hK_sub, ?_⟩
    rw [measureReal_def, measure_sdiff hK_sub hK_comp.nullMeasurableSet (measure_ne_top _ K)]
    have hle_add : μ.variation (s ⁻¹' {v.1}) ≤ ENNReal.ofReal (δ / M) + μ.variation K := by
      rw [add_comm]; exact hK_lt.le
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (tsub_le_iff_right.mpr hle_add)).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg hδ.le hM_pos.le))
  choose K hK_comp hK_subA hK_err using hcomp_approx
  have hK_subE : ∀ v ∈ J.attach, K v ⊆ E := fun v _ x hx ↦ by
    by_contra hxE
    have hsx : s x = v.1 := hK_subA v hx
    rw [hs_supp x hxE] at hsx; exact (Finset.mem_erase.mp v.2).1 hsx.symm
  have hK_disj : (J.attach : Set {v // v ∈ J}).PairwiseDisjoint K := by
    intro v _ w _ hvw; change Disjoint (K v) (K w); rw [Set.disjoint_left]; intro x hxv hxw
    exact hvw (Subtype.ext ((hK_subA v hxv).symm.trans (hK_subA w hxw)))
  obtain ⟨W, hW_open, hKW, hWU, hW_disj⟩ := exists_pairwiseDisjoint_open_nhds J.attach hE
    (fun v _ ↦ hK_comp v) hK_subE hK_disj
  have hχ_exists : ∀ v : {v // v ∈ J}, ∃ χ : 𝓓(RnOpen n, ℝ),
      tsupport χ ⊆ W v ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
      (∀ x ∈ K v, χ x = 1) ∧ μ.variation.real (tsupport χ \ K v) ≤ δ / M := fun v ↦
    exists_smooth_bump_approx_compact μ (hW_open v (Finset.mem_attach _ v)) (hK_comp v)
      (hKW v (Finset.mem_attach _ v)) (div_pos hδ hM_pos)
  choose χ hχ_supp hχ_nonneg hχ_le_one hχ_one hχ_err using hχ_exists
  let φv : {v // v ∈ J} → 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n)) := fun v ↦
    ⟨fun x ↦ (χ v x) • v.1, (χ v).contDiff.smul contDiff_const,
      (χ v).hasCompactSupport.smul_right,
      (tsupport_smul_subset_left _ _).trans (χ v).tsupport_subset⟩
  let φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n)) := ∑ v ∈ J.attach, φv v
  have hφ_apply : ∀ x, φ x = ∑ v ∈ J.attach, (χ v x) • v.1 := fun x ↦ by simp [φ, φv]
  have hφ_supp : tsupport φ ⊆ E := by
    have hunion_comp : IsCompact (⋃ v : {v // v ∈ J}, tsupport (χ v)) :=
      isCompact_iUnion fun v ↦ (χ v).hasCompactSupport
    have hsupp_sub : Function.support φ ⊆ ⋃ v : {v // v ∈ J}, tsupport (χ v) := by
      intro x hx; by_contra hall; simp only [Set.mem_iUnion, not_exists] at hall
      refine hx (by
        rw [hφ_apply, Finset.sum_eq_zero]
        intro v _; rw [image_eq_zero_of_notMem_tsupport (hall v), zero_smul])
    exact (hunion_comp.isClosed.closure_subset_iff.mpr hsupp_sub).trans
      (Set.iUnion_subset fun v ↦ (hχ_supp v).trans (hWU v (Finset.mem_attach _ v)))
  have hφ_norm : ∀ x, ‖φ x‖ ≤ 1 := fun x ↦ by
    by_cases hex : ∃ v : {v // v ∈ J}, x ∈ tsupport (χ v)
    · obtain ⟨v₀, hv₀⟩ := hex
      have hsingle : φ x = (χ v₀ x) • v₀.1 := by
        rw [hφ_apply, Finset.sum_eq_single v₀]
        · intro v _ hne
          have hdisj_v := hW_disj (Finset.mem_coe.mpr (Finset.mem_attach _ v₀))
            (Finset.mem_coe.mpr (Finset.mem_attach _ v)) hne.symm
          have hx_not : x ∉ tsupport (χ v) := fun hmem ↦
            Set.disjoint_left.mp hdisj_v (hχ_supp v₀ hv₀) (hχ_supp v hmem)
          rw [image_eq_zero_of_notMem_tsupport hx_not, zero_smul]
        · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
      rw [hsingle, norm_smul, Real.norm_of_nonneg (hχ_nonneg v₀ x)]
      obtain ⟨y, hy⟩ := s.mem_range.mp (Finset.mem_of_mem_erase v₀.2)
      have hv₀_norm : ‖v₀.1‖ ≤ 1 := by rw [← hy]; exact hs_norm y
      exact (mul_le_mul (hχ_le_one v₀ x) hv₀_norm (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    · push Not at hex
      have h0 : φ x = 0 := by
        rw [hφ_apply, Finset.sum_eq_zero]; intro v _
        rw [image_eq_zero_of_notMem_tsupport (hex v), zero_smul]
      simp [h0]
  have hsφ_pt : ∀ x, ‖s x - φ x‖ ≤
      ∑ v ∈ J.attach, ((s ⁻¹' {v.1} \ K v) ∪ (tsupport (χ v) \ K v)).indicator
        (fun _ ↦ (1 : ℝ)) x := by
    intro x
    rw [simpleFunc_eq_sum_erase_zero s x, ← Finset.sum_attach J
      (fun v ↦ (s ⁻¹' {v}).indicator (fun _ ↦ v) x), hφ_apply, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
    obtain ⟨y, hy⟩ := s.mem_range.mp (Finset.mem_of_mem_erase v.2)
    have hv_norm : ‖v.1‖ ≤ 1 := by rw [← hy]; exact hs_norm y
    by_cases hxK : x ∈ K v
    · have hxA : x ∈ s ⁻¹' {v.1} := hK_subA v hxK
      rw [Set.indicator_of_mem hxA, hχ_one v x hxK, one_smul, sub_self, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    · by_cases hxU : x ∈ (s ⁻¹' {v.1} \ K v) ∪ (tsupport (χ v) \ K v)
      · simp only [hxU, Set.indicator_of_mem]
        by_cases hxA : x ∈ s ⁻¹' {v.1}
        · simp only [hxA, Set.indicator_of_mem]
          have hsub : v.1 - (χ v x) • v.1 = (1 - χ v x) • v.1 := by module
          rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hχ_le_one v x))]
          exact (mul_le_mul (sub_le_self 1 (hχ_nonneg v x)) hv_norm
            (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        · simp only [hxA, not_false_eq_true, Set.indicator_of_notMem, zero_sub, norm_neg,
            norm_smul, Real.norm_of_nonneg (hχ_nonneg v x)]
          exact (mul_le_mul (hχ_le_one v x) hv_norm
            (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      · simp only [hxU, not_false_eq_true, Set.indicator_of_notMem]
        simp only [Set.mem_union, Set.mem_sdiff, not_or, not_and] at hxU
        have hxnA : x ∉ s ⁻¹' {v.1} := fun hmem ↦ hxU.1 hmem hxK
        have hxnt : x ∉ tsupport (χ v) := fun hmem ↦ hxU.2 hmem hxK
        rw [Set.indicator_of_notMem hxnA, image_eq_zero_of_notMem_tsupport hxnt, zero_smul,
          sub_self, norm_zero]
  have hφ_m : Measurable (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    φ.continuous.measurable
  have hgs_int := integrable_norm_sub_of_le_one μ.variation hg_meas s.measurable hg_norm hs_norm
  have hsφ_int_obj := integrable_norm_sub_of_le_one μ.variation s.measurable hφ_m hs_norm hφ_norm
  have hgφ_int_obj := integrable_norm_sub_of_le_one μ.variation hg_meas hφ_m hg_norm hφ_norm
  have hsφ_int : ∫ x, ‖s x - φ x‖ ∂μ.variation ≤ 2 * δ := by
    let term : {v // v ∈ J} → EuclideanSpace ℝ (Fin n) → ℝ := fun v x ↦
      ((s ⁻¹' {v.1} \ K v) ∪ (tsupport (χ v) \ K v)).indicator (fun _ ↦ (1 : ℝ)) x
    have hterm_meas : ∀ v : {v // v ∈ J}, MeasurableSet
        ((s ⁻¹' {v.1} \ K v) ∪ (tsupport (χ v) \ K v)) := fun v ↦
      ((s.measurableSet_preimage {v.1}).diff (hK_comp v).measurableSet).union
        (isClosed_closure.measurableSet.diff (hK_comp v).measurableSet)
    have hterm_int : ∀ v ∈ J.attach, Integrable (term v) μ.variation := fun v _ ↦
      (integrableOn_const (measure_ne_top _ _)).integrable_indicator (hterm_meas v)
    calc ∫ x, ‖s x - φ x‖ ∂μ.variation
      _ ≤ ∫ x, ∑ v ∈ J.attach, term v x ∂μ.variation :=
        integral_mono hsφ_int_obj (integrable_finsetSum _ hterm_int) hsφ_pt
      _ = ∑ v ∈ J.attach, ∫ x, term v x ∂μ.variation := integral_finsetSum _ hterm_int
      _ ≤ ∑ _ ∈ J.attach, (2 * (δ / M)) := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have hint_v : ∫ x, term v x ∂μ.variation =
            μ.variation.real ((s ⁻¹' {v.1} \ K v) ∪ (tsupport (χ v) \ K v)) := by
          simp only [term]; rw [integral_indicator (hterm_meas v)]; simp [smul_eq_mul]
        rw [hint_v]
        calc μ.variation.real ((s ⁻¹' {v.1} \ K v) ∪ (tsupport (χ v) \ K v))
          _ ≤ μ.variation.real (s ⁻¹' {v.1} \ K v) +
                μ.variation.real (tsupport (χ v) \ K v) := measureReal_union_le _ _
          _ ≤ δ / M + δ / M := add_le_add (hK_err v) (hχ_err v)
          _ = 2 * (δ / M) := by ring
      _ = (J.card : ℝ) * (2 * (δ / M)) := by simp
      _ ≤ M * (2 * (δ / M)) := by gcongr; simp [M]
      _ = 2 * δ := by field_simp [hM_pos.ne']
  have hfg_int_obj : Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ.variation :=
    integrable_of_measurable_norm_le μ.variation (by fun_prop) 1 fun x ↦
      (norm_inner_le_norm _ _).trans ((mul_le_mul (hf_le x) (hg_norm x) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul 1))
  have hfφ_int_obj : Integrable (fun x ↦ ⟪f x, φ x⟫_ℝ) μ.variation :=
    integrable_of_measurable_norm_le μ.variation (by fun_prop) 1 fun x ↦
      (norm_inner_le_norm _ _).trans ((mul_le_mul (hf_le x) (hφ_norm x) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul 1))
  have hdiff_pair : μ.variation.real E - chargeTestPair μ φ ≤ 3 * δ := by
    rw [chargeTestPair_def, hf_pair φ hφ_m (isBounded_of_norm_le 1 hφ_norm), ← hfg_int,
      ← integral_sub hfg_int_obj hfφ_int_obj]
    calc ∫ x, (⟪f x, g x⟫_ℝ - ⟪f x, φ x⟫_ℝ) ∂μ.variation
      _ ≤ ∫ x, ‖g x - φ x‖ ∂μ.variation := by
        refine integral_mono (hfg_int_obj.sub hfφ_int_obj) hgφ_int_obj fun x ↦ ?_
        rw [← inner_sub_right]
        exact (real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_right (hf_le x) (norm_nonneg _)).trans_eq (one_mul _))
      _ ≤ ∫ x, (‖g x - s x‖ + ‖s x - φ x‖) ∂μ.variation :=
        integral_mono hgφ_int_obj (hgs_int.add hsφ_int_obj) fun x ↦
          norm_sub_le_norm_sub_add_norm_sub (g x) (s x) (φ x)
      _ = ∫ x, ‖g x - s x‖ ∂μ.variation + ∫ x, ‖s x - φ x‖ ∂μ.variation :=
        integral_add hgs_int hsφ_int_obj
      _ ≤ 3 * δ := by linarith
  have hle_sSup : chargeTestPair μ φ ≤ sSup S :=
    le_csSup ⟨μ.variation.real E, hS_upper⟩ ⟨φ, hφ_supp, hφ_norm, rfl⟩
  have hb_lt_charge : b < chargeTestPair μ φ := by
    have h4δ : 4 * δ = μ.variation.real E - b := by
      change 4 * ((μ.variation.real E - b) / 4) = _; ring
    linarith
  exact lt_of_lt_of_le hb_lt_charge hle_sSup

/-- If two finite Borel measures on a metric space satisfy $\rho(E) \le \varrho(E)$ for every open
set $E$ and $\rho(\mathrm{univ}) = \varrho(\mathrm{univ})$, then $\rho = \varrho$. -/
theorem measure_eq_of_open_le_of_univ_eq {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] [BorelSpace α]
    (ρ ϱ : Measure α) [IsFiniteMeasure ρ] [IsFiniteMeasure ϱ]
    (hopen : ∀ E : Set α, IsOpen E → ρ E ≤ ϱ E)
    (huniv : ρ univ = ϱ univ) :
    ρ = ϱ := by
  ext A hA
  have hleA : ρ A ≤ ϱ A := by
    rw [Set.measure_eq_iInf_isOpen A ρ, Set.measure_eq_iInf_isOpen A ϱ]
    exact iInf₂_mono fun E _ ↦ iInf_mono fun hE ↦ hopen E hE
  have hleAc : ρ Aᶜ ≤ ϱ Aᶜ := by
    rw [Set.measure_eq_iInf_isOpen Aᶜ ρ, Set.measure_eq_iInf_isOpen Aᶜ ϱ]
    exact iInf₂_mono fun E _ ↦ iInf_mono fun hE ↦ hopen E hE
  have hreal : ρ.real A = ϱ.real A := by
    have h1 : ρ.real A + ρ.real Aᶜ = ϱ.real A + ϱ.real Aᶜ := by
      simp only [measureReal_def]
      rw [← ENNReal.toReal_add (measure_ne_top ρ A) (measure_ne_top ρ Aᶜ),
        ← ENNReal.toReal_add (measure_ne_top ϱ A) (measure_ne_top ϱ Aᶜ),
        measure_add_measure_compl hA, measure_add_measure_compl hA, huniv]
    have hA_le : ρ.real A ≤ ϱ.real A := by
      simpa only [measureReal_def] using ENNReal.toReal_mono (measure_ne_top ϱ A) hleA
    have hAc_le : ρ.real Aᶜ ≤ ϱ.real Aᶜ := by
      simpa only [measureReal_def] using ENNReal.toReal_mono (measure_ne_top ϱ Aᶜ) hleAc
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top ρ A), ← ENNReal.ofReal_toReal (measure_ne_top ϱ A)]
  exact congrArg ENNReal.ofReal hreal

end OpenDualVariation

/-! ### Elementary Curve Charge Properties -/

section CurveChargeProperties

private lemma norm_deriv_curveExt_le {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ)
    (t : ℝ) : ‖deriv (curveExt hℓ γ) t‖ ≤ 1 := by
  simpa using norm_deriv_le_of_lipschitz (curveExt_lipschitzWith hℓ γ)

private lemma integrable_deriv_curveExt_Icc {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ) :
    IntegrableOn (deriv (curveExt hℓ γ)) (Icc (0 : ℝ) ℓ) volume := by
  have hae : AEStronglyMeasurable (deriv (curveExt hℓ γ)) (volume.restrict (Icc (0 : ℝ) ℓ)) :=
    (aestronglyMeasurable_deriv _ _).restrict
  refine Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrableOn_const (by simp)) hae ?_
  filter_upwards with t
  exact norm_deriv_curveExt_le hℓ γ t

private noncomputable def curveLengthMeasure {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  ((volume.restrict (Icc (0 : ℝ) ℓ)).withDensity
    (fun t ↦ ‖deriv (curveExt hℓ γ) t‖ₑ)).map (curveExt hℓ γ)

private lemma curveLengthMeasure_apply {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    curveLengthMeasure hℓ γ A =
      ∫⁻ t in Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' A, ‖deriv (curveExt hℓ γ) t‖ₑ := by
  have hγm : Measurable (curveExt hℓ γ) := (curveExt_lipschitzWith hℓ γ).continuous.measurable
  simp only [curveLengthMeasure]
  rw [Measure.map_apply hγm hA, withDensity_apply _ (hγm hA),
    Measure.restrict_restrict (hγm hA), Set.inter_comm]

private lemma curveLengthMeasure_univ {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ) :
    curveLengthMeasure hℓ γ univ = ENNReal.ofReal (curveLength hℓ γ) := by
  rw [curveLengthMeasure_apply hℓ γ MeasurableSet.univ, Set.preimage_univ, Set.inter_univ,
    curveLength_def, intervalIntegral.integral_of_le hℓ.le, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_norm_eq_lintegral_eNorm (integrable_deriv_curveExt_Icc hℓ γ)]

private lemma isFiniteMeasure_withDensity_ofReal_of_le_one {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    {f : ℝ → ℝ} (hf : ∀ t, f t ≤ 1) :
    IsFiniteMeasure (μ₀.withDensity (fun t ↦ ENNReal.ofReal (f t))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ]
  calc ∫⁻ t in univ, ENNReal.ofReal (f t) ∂μ₀ ≤ ∫⁻ _ in univ, (1 : ℝ≥0∞) ∂μ₀ :=
        setLIntegral_mono' MeasurableSet.univ fun t _ ↦ ENNReal.ofReal_le_one.mpr (hf t)
    _ = μ₀ univ := setLIntegral_one univ
    _ < ∞ := measure_lt_top μ₀ univ

private lemma integral_map_withDensity_ofReal {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure ℝ} {ψ : ℝ → α} (hψ : Measurable ψ)
    {f : ℝ → ℝ} (hfm : Measurable f) {g : α → ℝ} (hgm : Measurable g)
    (hgb : Bornology.IsBounded (Set.range g))
    (hfin : IsFiniteMeasure (μ₀.withDensity (fun t ↦ ENNReal.ofReal (f t)))) :
    Integrable (fun t ↦ (ENNReal.ofReal (f t)).toReal * g (ψ t)) μ₀ ∧
      ∫ x, g x ∂((μ₀.withDensity (fun t ↦ ENNReal.ofReal (f t))).map ψ) =
        ∫ t, (ENNReal.ofReal (f t)).toReal * g (ψ t) ∂μ₀ := by
  have hofReal_m : Measurable (fun t ↦ ENNReal.ofReal (f t)) := ENNReal.measurable_ofReal.comp hfm
  have hlt : ∀ᵐ t ∂μ₀, ENNReal.ofReal (f t) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  refine ⟨?_, ?_⟩
  · have hsmul : (fun t ↦ (ENNReal.ofReal (f t)).toReal * g (ψ t)) =
        fun t ↦ (ENNReal.ofReal (f t)).toReal • g (ψ t) := by ext t; simp [smul_eq_mul]
    rw [hsmul, ← integrable_withDensity_iff_integrable_smul' hofReal_m hlt]
    exact (integrable_map_measure hgm.aestronglyMeasurable hψ.aemeasurable).mp
      (integrable_of_measurable_bounded ((μ₀.withDensity (fun t ↦ ENNReal.ofReal (f t))).map ψ)
        hgm hgb)
  · rw [integral_map hψ.aemeasurable hgm.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hofReal_m hlt]
    rfl

/-- Pairing an elementary curve charge $[\gamma]$ with a bounded Borel vector field $\varphi$
computes the line integral $\int_0^\ell \langle \varphi(\gamma(t)), \dot{\gamma}(t) \rangle\,dt$. -/
theorem chargePair_curveCharge {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφm : Measurable φ) (hφb : Bornology.IsBounded (Set.range φ)) :
    chargePair (curveCharge hℓ γ) φ =
      ∫ t in (0 : ℝ)..ℓ, ⟪φ (curveExt hℓ γ t), deriv (curveExt hℓ γ) t⟫_ℝ := by
  let μ₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) ℓ)
  have hγ_meas : Measurable (curveExt hℓ γ) := (curveExt_lipschitzWith hℓ γ).continuous.measurable
  have hd_meas : ∀ j : Fin n, Measurable (fun t ↦ (deriv (curveExt hℓ γ) t) j) := fun j ↦ by
    have h : (fun t ↦ (deriv (curveExt hℓ γ) t) j) =
        (fun v : EuclideanSpace ℝ (Fin n) ↦ coordCLM n j v) ∘ deriv (curveExt hℓ γ) := by
      ext t; simp
    rw [h]; exact (coordCLM n j).continuous.measurable.comp (measurable_deriv _)
  have hcoord : ∀ j : Fin n,
      signedIntegral (coordSignedMeasure (curveCharge hℓ γ) j) (fun x ↦ φ x j) =
        ∫ t in Icc (0 : ℝ) ℓ, φ (curveExt hℓ γ t) j * (deriv (curveExt hℓ γ) t) j := fun j ↦ by
    let d : ℝ → ℝ := fun t ↦ (deriv (curveExt hℓ γ) t) j
    have hd_le : ∀ t, |d t| ≤ 1 := fun t ↦
      (PiLp.norm_apply_le (deriv (curveExt hℓ γ) t) j).trans (norm_deriv_curveExt_le hℓ γ t)
    have hd_int : Integrable d μ₀ :=
      integrable_of_measurable_norm_le μ₀ (hd_meas j) 1 fun t ↦ by simpa using hd_le t
    have hw₁_fin := isFiniteMeasure_withDensity_ofReal_of_le_one (μ₀ := μ₀)
      fun t ↦ (le_abs_self _).trans (hd_le t)
    have hw₂_fin := isFiniteMeasure_withDensity_ofReal_of_le_one (μ₀ := μ₀)
      fun t ↦ (neg_le_abs _).trans (hd_le t)
    let m₁ := (μ₀.withDensity (fun t ↦ ENNReal.ofReal (d t))).map (curveExt hℓ γ)
    let m₂ := (μ₀.withDensity (fun t ↦ ENNReal.ofReal (-d t))).map (curveExt hℓ γ)
    have hdecomp : coordSignedMeasure (curveCharge hℓ γ) j =
        m₁.toSignedMeasure - m₂.toSignedMeasure := by
      ext A hA
      rw [coordSignedMeasure_apply, curveCharge_apply hℓ γ hA, sub_apply,
        Measure.toSignedMeasure_apply_measurable hA, Measure.toSignedMeasure_apply_measurable hA]
      have hcomm : (∫ t in Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' A, deriv (curveExt hℓ γ) t) j =
          ∫ t in Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' A, d t := by
        simpa [d] using (ContinuousLinearMap.integral_comp_comm (coordCLM n j)
          ((integrable_deriv_curveExt_Icc hℓ γ).mono_set inter_subset_left)).symm
      have hm₁_real : m₁.real A =
          (∫⁻ t in curveExt hℓ γ ⁻¹' A, ENNReal.ofReal (d t) ∂μ₀).toReal := by
        simp only [m₁, measureReal_def]
        rw [Measure.map_apply hγ_meas hA, withDensity_apply _ (hγ_meas hA)]
      have hm₂_real : m₂.real A =
          (∫⁻ t in curveExt hℓ γ ⁻¹' A, ENNReal.ofReal (-d t) ∂μ₀).toReal := by
        simp only [m₂, measureReal_def]
        rw [Measure.map_apply hγ_meas hA, withDensity_apply _ (hγ_meas hA)]
      rw [hcomm, hm₁_real, hm₂_real,
        ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hd_int.integrableOn]
      simp only [μ₀]; rw [Measure.restrict_restrict (hγ_meas hA), Set.inter_comm]
    have hg_m := coord_measurable_of_measurable hφm j
    have hg_b := coord_isBounded_of_isBounded hφb j
    obtain ⟨hint₁, heq₁⟩ := integral_map_withDensity_ofReal hγ_meas (hd_meas j) hg_m hg_b hw₁_fin
    obtain ⟨hint₂, heq₂⟩ := integral_map_withDensity_ofReal hγ_meas
      (show Measurable (fun t ↦ -d t) from (hd_meas j).neg) hg_m hg_b hw₂_fin
    rw [signedIntegral_eq_sub_of_eq_sub _ m₁ m₂ hdecomp hg_m hg_b, heq₁, heq₂,
      ← integral_sub hint₁ hint₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    have hw_sub : (ENNReal.ofReal (d t)).toReal - (ENNReal.ofReal (-d t)).toReal = d t := by
      rcases le_total 0 (d t) with hdt | hdt
      · rw [ENNReal.toReal_ofReal hdt, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hdt),
          ENNReal.toReal_zero, sub_zero]
      · rw [ENNReal.ofReal_of_nonpos hdt, ENNReal.toReal_zero,
          ENNReal.toReal_ofReal (neg_nonneg.mpr hdt), zero_sub, neg_neg]
    calc (ENNReal.ofReal (d t)).toReal * φ (curveExt hℓ γ t) j -
          (ENNReal.ofReal (-d t)).toReal * φ (curveExt hℓ γ t) j
      _ = ((ENNReal.ofReal (d t)).toReal - (ENNReal.ofReal (-d t)).toReal) *
            φ (curveExt hℓ γ t) j := by ring
      _ = φ (curveExt hℓ γ t) j * d t := by rw [hw_sub, mul_comm]
  have hint_sum : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun t ↦ φ (curveExt hℓ γ t) j * (deriv (curveExt hℓ γ) t) j) μ₀ := fun j _ ↦ by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (coord_isBounded_of_isBounded hφb j)
    refine integrable_of_measurable_norm_le μ₀
      (((coord_measurable_of_measurable hφm j).comp hγ_meas).mul (hd_meas j)) (max C 0) fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |φ (curveExt hℓ γ t) j| * |(deriv (curveExt hℓ γ) t) j|
      _ ≤ max C 0 * 1 := mul_le_mul ((hC _ ⟨curveExt hℓ γ t, rfl⟩).trans (le_max_left C 0))
            ((PiLp.norm_apply_le (deriv (curveExt hℓ γ) t) j).trans (norm_deriv_curveExt_le hℓ γ t))
            (abs_nonneg _) (le_max_right C 0)
      _ = max C 0 := mul_one _
  simp only [chargePair_def]
  simp_rw [hcoord]
  rw [← integral_finsetSum _ hint_sum]
  have hinner : ∀ t, ∑ j : Fin n, φ (curveExt hℓ γ t) j * (deriv (curveExt hℓ γ) t) j =
      ⟪φ (curveExt hℓ γ t), deriv (curveExt hℓ γ) t⟫_ℝ := fun t ↦ by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
  simp_rw [hinner]
  rw [intervalIntegral.integral_of_le hℓ.le, ← integral_Icc_eq_integral_Ioc]

/-- The variation measure of $[\gamma]$ on any Borel set $E \subseteq \mathbb{R}^n$ is bounded by
$\int_{\gamma^{-1}(E)} \lvert\dot{\gamma}(t)\rvert\,dt$. -/
theorem curveCharge_variation_le {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : MeasurableSet E) :
    (curveCharge hℓ γ).variation E ≤
      ∫⁻ t in Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' E, ‖deriv (curveExt hℓ γ) t‖ₑ := by
  have hle : (curveCharge hℓ γ).variation ≤ curveLengthMeasure hℓ γ := by
    refine VectorMeasure.variation_le_of_forall_eNorm_le fun A hA ↦ ?_
    rw [curveCharge_apply hℓ γ hA, curveLengthMeasure_apply hℓ γ hA]
    exact eNorm_integral_le_lintegral_eNorm _
  exact (hle E).trans_eq (curveLengthMeasure_apply hℓ γ hE)

/-- Total variation bound $\mathrm{var}([\gamma]) \le L(\gamma)$ for any $1$-Lipschitz curve
$\gamma \in K_\ell$. -/
theorem totalVar_curveCharge_le_curveLength {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ) :
    totalVar (curveCharge hℓ γ) ≤ curveLength hℓ γ := by
  rw [totalVar_def, measureReal_def]
  have hle : (curveCharge hℓ γ).variation univ ≤ ENNReal.ofReal (curveLength hℓ γ) :=
    (curveCharge_variation_le hℓ γ MeasurableSet.univ).trans_eq
      ((curveLengthMeasure_apply hℓ γ MeasurableSet.univ).symm.trans (curveLengthMeasure_univ hℓ γ))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (curveLength_nonneg hℓ γ))

/-- Equation `\label{eom}` of `arXiv:2405.13406`: $\mathrm{var}([\gamma]) = L(\gamma)$ holds if
and only if $\lvert\!\lvert[\gamma]\rvert\!\rvert(A) =
\int_{\gamma^{-1}(A)} \lvert\dot{\gamma}(t)\rvert\,dt$ for every Borel set
$A \subseteq \mathbb{R}^n$. -/
theorem totalVar_curveCharge_eq_curveLength_iff {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ) :
    totalVar (curveCharge hℓ γ) = curveLength hℓ γ ↔
      ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
        (curveCharge hℓ γ).variation A =
          ∫⁻ t in Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' A, ‖deriv (curveExt hℓ γ) t‖ₑ := by
  constructor
  · intro heq A hA
    have huniv : (curveCharge hℓ γ).variation univ = curveLengthMeasure hℓ γ univ := by
      rw [curveLengthMeasure_univ hℓ γ, ← ENNReal.ofReal_toReal (measure_ne_top _ univ)]
      congr 1; simpa [totalVar_def, measureReal_def] using heq
    have hleA : (curveCharge hℓ γ).variation A ≤ curveLengthMeasure hℓ γ A :=
      (curveCharge_variation_le hℓ γ hA).trans_eq (curveLengthMeasure_apply hℓ γ hA).symm
    have hleAc : (curveCharge hℓ γ).variation Aᶜ ≤ curveLengthMeasure hℓ γ Aᶜ :=
      (curveCharge_variation_le hℓ γ hA.compl).trans_eq
        (curveLengthMeasure_apply hℓ γ hA.compl).symm
    have hfin : curveLengthMeasure hℓ γ univ ≠ ∞ := by
      rw [curveLengthMeasure_univ hℓ γ]; exact ENNReal.ofReal_ne_top
    have hfinA : curveLengthMeasure hℓ γ A ≠ ∞ :=
      ne_top_of_le_ne_top hfin (measure_mono (subset_univ A))
    have hfinAc : curveLengthMeasure hℓ γ Aᶜ ≠ ∞ :=
      ne_top_of_le_ne_top hfin (measure_mono (subset_univ Aᶜ))
    have hreal_eq :
        ((curveCharge hℓ γ).variation A).toReal = (curveLengthMeasure hℓ γ A).toReal := by
      have h1 : ((curveCharge hℓ γ).variation A).toReal +
            ((curveCharge hℓ γ).variation Aᶜ).toReal =
          (curveLengthMeasure hℓ γ A).toReal + (curveLengthMeasure hℓ γ Aᶜ).toReal := by
        rw [← ENNReal.toReal_add (measure_ne_top _ A) (measure_ne_top _ Aᶜ),
          ← ENNReal.toReal_add hfinA hfinAc, measure_add_measure_compl hA,
          measure_add_measure_compl hA, huniv]
      linarith [ENNReal.toReal_mono hfinA hleA, ENNReal.toReal_mono hfinAc hleAc]
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ A), hreal_eq, ENNReal.ofReal_toReal hfinA,
      curveLengthMeasure_apply hℓ γ hA]
  · intro hall
    have huniv := hall univ MeasurableSet.univ
    rw [← curveLengthMeasure_apply hℓ γ MeasurableSet.univ, curveLengthMeasure_univ hℓ γ] at huniv
    rw [totalVar_def, measureReal_def, huniv, ENNReal.toReal_ofReal (curveLength_nonneg hℓ γ)]

/-- Pairing $[\gamma]$ with the gradient $\nabla \psi$ of a smooth compactly supported test
function $\psi \in \mathscr{D}(\mathbb{R}^n)$ evaluates $\psi(\gamma(\ell)) - \psi(\gamma(0))$. -/
theorem curveCharge_grad_pair {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ)
    (ψ : 𝓓(RnOpen n, ℝ)) :
    chargePair (curveCharge hℓ γ) (euclidGradient ψ) =
      ψ (γ.1 ⟨ℓ, right_mem_Icc.mpr hℓ.le⟩) - ψ (γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩) := by
  have hψ_diff : Differentiable ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :=
    ψ.contDiff.differentiable (by simp)
  have hψ_fderiv_cont : Continuous (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
    ψ.contDiff.continuous_fderiv (by simp)
  have hgrad_cont : Continuous (euclidGradient ψ) := by
    have hgrad_eq : euclidGradient ψ = WithLp.toLp 2 ∘ fun x j ↦
        fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j (1 : ℝ)) := by
      ext x j; simp
    rw [hgrad_eq]
    exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n ↦ ℝ)).comp
      (continuous_pi fun j ↦ hψ_fderiv_cont.clm_apply continuous_const)
  have hgrad_supp : HasCompactSupport (euclidGradient ψ) := by
    refine ψ.hasCompactSupport.mono' fun x hx ↦ ?_
    by_contra hxψ
    exact hx (by
      ext j; simp only [euclidGradient_apply, PiLp.zero_apply]
      rw [(notMem_tsupport_iff_eventuallyEq.mp hxψ).fderiv_eq]; simp)
  obtain ⟨Cgrad, hCgrad⟩ := hgrad_cont.bounded_above_of_compact_support hgrad_supp
  rw [chargePair_curveCharge hℓ γ hgrad_cont.measurable (isBounded_of_norm_le Cgrad hCgrad)]
  obtain ⟨Cf, hCf⟩ := hψ_fderiv_cont.bounded_above_of_compact_support
    (ψ.hasCompactSupport.fderiv (𝕜 := ℝ))
  let K_lip : ℝ≥0 := ⟨max Cf 0, le_max_right Cf 0⟩
  have hψ_lip : LipschitzWith K_lip (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :=
    lipschitzWith_of_nnNorm_fderiv_le hψ_diff fun x ↦ (hCf x).trans (le_max_left Cf 0)
  have hcomp_ac : AbsolutelyContinuousOnInterval
      ((ψ : EuclideanSpace ℝ (Fin n) → ℝ) ∘ curveExt hℓ γ) 0 ℓ :=
    (hψ_lip.comp (curveExt_lipschitzWith hℓ γ)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hae_deriv : ∀ᵐ t, deriv ((ψ : EuclideanSpace ℝ (Fin n) → ℝ) ∘ curveExt hℓ γ) t =
      ⟪euclidGradient ψ (curveExt hℓ γ t), deriv (curveExt hℓ γ) t⟫_ℝ := by
    filter_upwards [(curveExt_lipschitzWith hℓ γ).ae_differentiableAt] with t ht
    rw [((hψ_diff (curveExt hℓ γ t)).hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv]
    have hv : deriv (curveExt hℓ γ) t =
        ∑ j : Fin n, (deriv (curveExt hℓ γ) t j) • EuclideanSpace.single j (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [RCLike.inner_apply, conj_trivial, map_smul, smul_eq_mul]
  have hint_eq :
      ∫ t in (0 : ℝ)..ℓ, ⟪euclidGradient ψ (curveExt hℓ γ t), deriv (curveExt hℓ γ) t⟫_ℝ =
        ∫ t in (0 : ℝ)..ℓ, deriv ((ψ : EuclideanSpace ℝ (Fin n) → ℝ) ∘ curveExt hℓ γ) t :=
    intervalIntegral.integral_congr_ae (hae_deriv.mono fun _ ht _ ↦ ht.symm)
  rw [hint_eq, hcomp_ac.integral_deriv_eq_sub]
  simp [Function.comp_apply, hℓ.le]

/-- The distributional divergence of an elementary curve charge $[\gamma]$ is the difference of
endpoint Dirac masses $\delta_{\gamma(0)} - \delta_{\gamma(\ell)}$. -/
theorem hasSignedMeasureDiv_curveCharge {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ) :
    HasSignedMeasureDiv (curveCharge hℓ γ)
      ((Measure.dirac (γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩)).toSignedMeasure -
        (Measure.dirac (γ.1 ⟨ℓ, right_mem_Icc.mpr hℓ.le⟩)).toSignedMeasure) := by
  rw [hasSignedMeasureDiv_iff]
  intro ψ
  obtain ⟨C, hC⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  rw [signedIntegral_sub_left _ _ ψ.continuous.measurable (isBounded_of_norm_le C hC),
    signedIntegral_dirac _ ψ.continuous.measurable,
    signedIntegral_dirac _ ψ.continuous.measurable,
    curveCharge_grad_pair hℓ γ ψ]
  ring

end CurveChargeProperties

end Papers.arxiv_2405_13406
