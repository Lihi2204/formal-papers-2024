module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Nagy, Petra Laketa, "Theoretical
   properties of angular halfspace depth", arXiv:2402.08285v1, https://arxiv.org/abs/2402.08285v1,
   DOI: https://doi.org/10.3150/24-bej1756. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import PaperLib.Probability.EmpiricalProcess.Varadarajan
public import PaperLib.Topology.Semicontinuity.LevelSetHausdorff
public import Papers.arxiv_2402_08285.CentralRegions
public import Papers.arxiv_2402_08285.Desiderata
public import Papers.arxiv_2402_08285.MedianContinuity

import Mathlib.Analysis.Convex.Radon
import TauCeti.Probability.Independence.InfinitePi

/-!
# Large-Sample Consistency of Angular Halfspace Depth, Regions, and Median

Formalization of Section 4.4 Theorem 13 and Appendix A.14 of Stanislav Nagy
and Petra Laketa, *Theoretical properties of angular halfspace depth* (`arXiv:2402.08285v1`).

## Main declarations

* `denseSphereSeq`
* `rationalClosedCaps`
* `hasVCDimLe_rationalClosedCaps`
* `ae_tendsto_iSup_abs_empiricalMeasure_closedHemisphere`
* `ae_tendsto_iSup_abs_angularHalfspaceDepth_empirical_sub`
* `ae_tendsto_iSup_hausdorffDist_angularHalfspaceRegion_empirical`
* `ae_tendsto_hausdorffDist_angularHalfspaceMedian_empirical`

## Source correspondence

* `arxiv.tex`: Section 4.4 Theorem 13 (`\label{theorem:12}`,
  lines 599–613) and Appendix A.14 (lines 851–858).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2402_08285

open ProbabilityTheory

private abbrev Sph (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1

private lemma compactSpace_unitSphere' (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : CompactSpace (Sph E) :=
  isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)

private lemma nonempty_unitSphere' (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : Nonempty (Sph E) :=
  (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

section LargeSampleConsistency

/-- Canonical dense sequence on `Metric.sphere (0 : E) 1` used to index rational closed spherical
caps. -/
noncomputable def denseSphereSeq (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] (k : ℕ) :
    Metric.sphere (0 : E) 1 :=
  let _ : Nonempty (Metric.sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  TopologicalSpace.denseSeq (Metric.sphere (0 : E) 1) k

/-- Countable family of rational closed spherical caps `Metric.closedSphericalCap u q`
centered at points `u` of the canonical dense sequence on `Metric.sphere (0 : E) 1` with rational
thresholds `q : ℚ`. -/
noncomputable def rationalClosedCaps (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] : Set (Set (Metric.sphere (0 : E) 1)) :=
  {C | ∃ (k : ℕ) (q : ℚ), C = Metric.closedSphericalCap (denseSphereSeq E k : E) (q : ℝ)}

theorem rationalClosedCaps_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] :
    rationalClosedCaps E =
      {C | ∃ (k : ℕ) (q : ℚ), C = Metric.closedSphericalCap (denseSphereSeq E k : E) (q : ℝ)} :=
  (rfl)

private lemma countable_rationalClosedCaps (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] :
    (rationalClosedCaps E).Countable := by
  have heq : rationalClosedCaps E = Set.range fun p : ℕ × ℚ ↦
      Metric.closedSphericalCap (denseSphereSeq E p.1 : E) (p.2 : ℝ) := by
    ext C; simp only [rationalClosedCaps_def, Set.mem_ofPred_eq, Set.mem_range, Prod.exists]
    exact ⟨fun ⟨k, q, h⟩ ↦ ⟨k, q, h.symm⟩, fun ⟨k, q, h⟩ ↦ ⟨k, q, h.symm⟩⟩
  rw [heq]; exact Set.countable_range _

private lemma measurableSet_of_mem_rationalClosedCaps (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {C : Set (Sph E)} (hC : C ∈ rationalClosedCaps E) :
    MeasurableSet C := by
  obtain ⟨k, q, rfl⟩ := hC; exact (Metric.isClosed_closedSphericalCap _ _).measurableSet

/-- **Theorem 13 (VC dimension of rational spherical caps)**: the family `rationalClosedCaps E`
has VC dimension at most `Module.finrank ℝ E + 1` by Radon's partition theorem. -/
theorem hasVCDimLe_rationalClosedCaps (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] :
    ProbabilityTheory.HasVCDimLe (rationalClosedCaps E) (Module.finrank ℝ E + 1) := by
  rw [hasVCDimLe_iff]; intro S hS_card hS
  have hnot_aff : ¬ AffineIndependent ℝ (fun s : S ↦ (s.1 : E)) :=
    (finrank_vectorSpan_le_iff_not_affineIndependent ℝ _ (by simpa using hS_card)).1
      (Submodule.finrank_le _)
  obtain ⟨I, z, hzI, hzIc⟩ := Convex.radon_partition hnot_aff
  let A : Set (Sph E) := (fun s : S ↦ s.1) '' I
  obtain ⟨C, hC_mem, hCS⟩ := shattersSet_iff.1 hS (T := A) (fun _ h ↦ by
    rcases h with ⟨s, _, rfl⟩; exact s.2)
  obtain ⟨k, q, rfl⟩ := hC_mem
  let a : E := (denseSphereSeq E k : E)
  have hconv_ge : Convex ℝ {v : E | (q : ℝ) ≤ ⟪v, a⟫} := fun x hx y hy c d hc hd hcd ↦ by
    simp only [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hx hy ⊢
    calc (q : ℝ) = (c + d) * (q : ℝ) := by rw [hcd, one_mul]
      _ = c * (q : ℝ) + d * (q : ℝ) := add_mul c d _
      _ ≤ c * ⟪x, a⟫ + d * ⟪y, a⟫ :=
          add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hd)
  have hconv_lt : Convex ℝ {v : E | ⟪v, a⟫ < (q : ℝ)} := fun x hx y hy c d hc hd hcd ↦ by
    simp only [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hx hy ⊢
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · rw [zero_add] at hcd; subst hcd; simpa using hy
    · calc c * ⟪x, a⟫ + d * ⟪y, a⟫ < c * (q : ℝ) + d * (q : ℝ) :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx hc_pos)
              (mul_le_mul_of_nonneg_left hy.le hd)
        _ = (c + d) * (q : ℝ) := (add_mul c d _).symm
        _ = (q : ℝ) := by rw [hcd, one_mul]
  have hz_ge : (q : ℝ) ≤ ⟪z, a⟫ := convexHull_min (by
    rintro v ⟨s, hsI, rfl⟩
    have hsA : s.1 ∈ (S : Set (Sph E)) ∩ Metric.closedSphericalCap a (q : ℝ) := by
      rw [hCS]; exact ⟨s, hsI, rfl⟩
    exact Metric.mem_closedSphericalCap.1 hsA.2) hconv_ge hzI
  have hz_lt : ⟪z, a⟫ < (q : ℝ) := convexHull_min (by
    rintro v ⟨s, hsIc, rfl⟩
    by_contra hge; rw [Set.mem_ofPred_eq, not_lt] at hge
    have hsCS : s.1 ∈ (S : Set (Sph E)) ∩ Metric.closedSphericalCap a (q : ℝ) :=
      ⟨s.2, Metric.mem_closedSphericalCap.2 hge⟩
    rw [hCS] at hsCS; rcases hsCS with ⟨s', hs'I, hs'_eq⟩
    exact hsIc (Subtype.ext hs'_eq ▸ hs'I)) hconv_lt hzIc
  linarith

private lemma hasVCDimLe_image_inter {α : Type*} {𝒞 : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (B : Set α) : HasVCDimLe ((fun C ↦ C ∩ B) '' 𝒞) d := by
  rw [hasVCDimLe_iff] at hvc ⊢; intro S hS_card hS
  refine hvc S hS_card (shattersSet_iff.2 fun T hTS ↦ ?_)
  have hS_sub_B : (S : Set α) ⊆ B := by
    obtain ⟨_, ⟨C₀, _, rfl⟩, hC₀⟩ := shattersSet_iff.1 hS (T := (S : Set α)) Subset.rfl
    intro x hx; have hx' : x ∈ (S : Set α) ∩ (C₀ ∩ B) := hC₀.symm ▸ hx; exact hx'.2.2
  obtain ⟨_, ⟨C, hC, rfl⟩, hCS⟩ := shattersSet_iff.1 hS (T := T) hTS
  refine ⟨C, hC, ?_⟩; ext x; simp only [Set.mem_inter_iff] at hCS ⊢
  exact ⟨fun ⟨hxS, hxC⟩ ↦ hCS ▸ ⟨hxS, hxC, hS_sub_B hxS⟩,
    fun hxT ↦ let hx' : x ∈ (S : Set α) ∩ (C ∩ B) := hCS.symm ▸ hxT; ⟨hx'.1, hx'.2.1⟩⟩

private lemma measureReal_le_one_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] (s : Set α) : P.real s ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := P) (s := s))

private lemma bddAbove_abs_measureReal_sub {α ι : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (f : ι → Set α) :
    BddAbove (Set.range fun i ↦ |P.real (f i) - Q.real (f i)|) :=
  ⟨2, Set.forall_mem_range.2 fun i ↦ abs_le.2
    ⟨by linarith [measureReal_nonneg (μ := P) (s := f i),
        measureReal_le_one_of_isProbabilityMeasure Q (f i)],
     by linarith [measureReal_le_one_of_isProbabilityMeasure P (f i),
        measureReal_nonneg (μ := Q) (s := f i)]⟩⟩

private lemma closedSphericalCap_of_dist_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : Sph E} {r q : ℝ} (hdist : ‖(v : E) - (u : E)‖ < r - q)
    {x : Sph E} (hx : r ≤ ⟪(x : E), (u : E)⟫) : x ∈ Metric.closedSphericalCap (v : E) q := by
  rw [Metric.mem_closedSphericalCap]
  have hcs : |⟪(x : E), (v : E) - (u : E)⟫| ≤ ‖(v : E) - (u : E)‖ := by
    have := abs_real_inner_le_norm (x : E) ((v : E) - (u : E))
    rwa [mem_sphere_zero_iff_norm.1 x.2, one_mul] at this
  have hdiff : ⟪(x : E), (v : E)⟫ = ⟪(x : E), (u : E)⟫ + ⟪(x : E), (v : E) - (u : E)⟫ := by
    rw [← inner_add_right]; congr 1; abel
  linarith [(abs_le.1 hcs).1]

private lemma tendsto_measureReal_iInter {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsFiniteMeasure P] {S : ℕ → Set α}
    (hmeas : ∀ r, MeasurableSet (S r)) (hanti : Antitone S) :
    Tendsto (fun r ↦ P.real (S r)) atTop (𝓝 (P.real (⋂ r, S r))) :=
  (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
    (tendsto_measure_iInter_atTop (fun r ↦ (hmeas r).nullMeasurableSet) hanti
      ⟨0, measure_ne_top P _⟩)

private lemma ae_tendsto_empiricalMeasure_sup_abs_sub_of_hasVCDimLe
    {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : ProbabilityMeasure α) (X : ℕ → Ω → α) (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = (P : Measure α))
    {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d) (hcount : 𝒞.Countable)
    (hmeas𝒞 : ∀ C ∈ 𝒞, MeasurableSet C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ⨆ C : 𝒞,
      |(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure α).real C.1 -
        (P : Measure α).real C.1|) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty 𝒞 with _ | _
  · exact Eventually.of_forall fun _ ↦ by simp
  · have hgc := isGlivenkoCantelli_iff.1
      (hvc.isGlivenkoCantelli_indicatorClass (P : Measure α) hcount hmeas𝒞)
    let Φ : Ω → ℕ → α := fun ω i ↦ X i ω
    have hΦ_map : μ.map Φ = Measure.infinitePi (fun _ : ℕ ↦ (P : Measure α)) := by
      rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hmeas).1 hindep]; simp [hlaw]
    let F : ℕ → (ℕ → α) → ℝ := fun n y ↦
      empiricalSupDiscrepancy (P : Measure α) (indicatorClass 𝒞) (fun k : Fin (n + 1) ↦ y k)
    have hF_meas : ∀ n, Measurable (F n) := fun n ↦
      (measurable_empiricalSupDiscrepancy (P : Measure α) hcount.indicatorClass
        fun _ hf ↦ measurable_of_mem_indicatorClass hmeas𝒞 hf).comp
        (measurable_pi_iff.2 fun k ↦ measurable_pi_apply (k : ℕ))
    have hae_X : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ F n (Φ ω)) atTop (𝓝 0) := by
      rw [← hΦ_map] at hgc
      exact (ae_map_iff (measurable_pi_iff.2 hmeas).aemeasurable
        (measurableSet_tendsto (𝓝 0) hF_meas)).1 hgc
    filter_upwards [hae_X] with ω hω
    refine squeeze_zero (fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)
      (fun n ↦ ciSup_le fun C ↦ ?_) hω
    have hC_meas : MeasurableSet C.1 := hmeas𝒞 C.1 C.2
    rw [← integral_indicator_one hC_meas, ← integral_indicator_one hC_meas,
      integral_empiricalMeasure_eq_empiricalExpectation
        (measurable_one.indicator hC_meas).stronglyMeasurable]
    exact abs_sub_le_empiricalSupDiscrepancy
      (bddAbove_empiricalSupDiscrepancy_of_osc (P : Measure α)
        (fun f hf ↦ ((integrable_const (1 : ℝ)).mono'
          (measurable_of_mem_indicatorClass hmeas𝒞 hf).aestronglyMeasurable
          (Eventually.of_forall fun a ↦ (Real.norm_eq_abs _).trans_le
            (abs_le_one_of_mem_indicatorClass hf a))))
        (fun _ hf a b ↦ abs_sub_le_one_of_mem_indicatorClass hf a b) _)
      (indicator_mem_indicatorClass C.2)

private lemma measureReal_closedHemisphere_le_add_of_rationalClosedCaps
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (P_n P₀ : Measure (Sph E)) [IsProbabilityMeasure P_n] [IsProbabilityMeasure P₀]
    {δ η : ℝ} (hη_pos : 0 < η) (hδ_le_η : δ ≤ η)
    (hN₁' : ∀ C ∈ rationalClosedCaps E, |P_n.real C - P₀.real C| ≤ δ) (u : Sph E) :
    P_n.real (Metric.closedHemisphere (u : E)) ≤
      P₀.real (Metric.closedHemisphere (u : E)) + 2 * η := by
  have := nonempty_unitSphere' E
  let H := Metric.closedHemisphere (u : E)
  let D : ℕ → Set (Sph E) := fun r ↦ {x | -1 / ((r : ℝ) + 1) ≤ ⟪(x : E), (u : E)⟫}
  have hD_meas : ∀ r, MeasurableSet (D r) := fun r ↦
    (isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)).measurableSet
  have hD_anti : Antitone D := fun r₁ r₂ hr x hx ↦ by
    simp only [D, Set.mem_ofPred_eq] at hx ⊢
    have : 1 / ((r₂ : ℝ) + 1) ≤ 1 / ((r₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hr 1)
    rw [neg_div] at hx ⊢; linarith
  have hD_iInter : (⋂ r, D r) = H := by
    ext x; simp only [Set.mem_iInter, D, H, Set.mem_ofPred_eq, Metric.mem_closedHemisphere]
    refine ⟨fun hx ↦ ?_, fun hx r ↦ by
      have : -1 / ((r : ℝ) + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
      linarith⟩
    by_contra hlt; push Not at hlt
    obtain ⟨r, hr⟩ := exists_nat_gt (1 / (-⟪(x : E), (u : E)⟫))
    have h1 : 1 / ((r : ℝ) + 1) < -⟪(x : E), (u : E)⟫ := by
      rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ (neg_pos.2 hlt)).1 hr; nlinarith
    have hx_r := hx r; rw [neg_div] at hx_r; linarith
  have hD_lim := tendsto_measureReal_iInter P₀ hD_meas hD_anti; rw [hD_iInter] at hD_lim
  obtain ⟨r₀, hr₀⟩ := Metric.tendsto_atTop.1 hD_lim η hη_pos
  have hDr₀_le : P₀.real (D r₀) ≤ P₀.real H + η := by
    have hd := hr₀ r₀ le_rfl; rw [Real.dist_eq] at hd; linarith [(abs_lt.1 hd).2]
  obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn
    (show -1 / ((r₀ : ℝ) + 1) < 0 from div_neg_of_neg_of_pos (by norm_num) (by positivity))
  let rad₁ : ℝ := min (0 - (q₁ : ℝ)) ((q₁ : ℝ) - (-1 / ((r₀ : ℝ) + 1)))
  obtain ⟨l, hl⟩ := (TopologicalSpace.denseRange_denseSeq (Sph E)).exists_mem_open
    (s := Metric.ball u rad₁) Metric.isOpen_ball
    (Metric.nonempty_ball.2 (lt_min (by linarith) (by linarith)))
  have hl_norm : ‖(denseSphereSeq E l : E) - (u : E)‖ < rad₁ := by
    simpa [denseSphereSeq, Subtype.dist_eq, dist_eq_norm] using Metric.mem_ball.1 hl
  let U := Metric.closedSphericalCap (denseSphereSeq E l : E) (q₁ : ℝ)
  have hHU : H ⊆ U := fun x hx ↦ closedSphericalCap_of_dist_lt
    (hl_norm.trans_le (min_le_left _ _)) (Metric.mem_closedHemisphere.1 hx)
  have hUD : U ⊆ D r₀ := fun x hx ↦ Metric.mem_closedSphericalCap.1
    (closedSphericalCap_of_dist_lt (by rw [norm_sub_rev]; exact hl_norm.trans_le (min_le_right _ _))
      (Metric.mem_closedSphericalCap.1 hx))
  linarith [measureReal_mono (μ := P_n) hHU,
    (abs_le.1 (hN₁' U ⟨l, q₁, rfl⟩)).2, measureReal_mono (μ := P₀) hUD]

private lemma measureReal_closedHemisphere_sub_le_of_rationalClosedCaps
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (P_n P₀ : Measure (Sph E)) [IsProbabilityMeasure P_n] [IsProbabilityMeasure P₀]
    {W : ℕ → Submodule ℝ E} {A : ℕ → Set (Sph E)}
    (hA_meas : ∀ m, MeasurableSet (A m)) (hA_disj : Pairwise (Function.onFun Disjoint A))
    (hA_sub : ∀ m, A m ⊆ {x | (x : E) ∈ W m})
    (hA_proper : ∀ m, ∀ W' < W m, P₀ (A m ∩ {x | (x : E) ∈ W'}) = 0)
    {M₀ : ℕ} {η : ℝ} (hη_pos : 0 < η)
    (hR₀ : P₀.real (⋃ m ∈ Finset.range M₀, A m)ᶜ ≤ η)
    (hN₁' : ∀ C ∈ rationalClosedCaps E, |P_n.real C - P₀.real C| ≤ η / (2 * ((M₀ : ℝ) + 1)))
    (hN₂' : ∀ m ∈ Finset.range M₀, ∀ C ∈ rationalClosedCaps E,
      |P_n.real (C ∩ A m) - P₀.real (C ∩ A m)| ≤ η / (2 * ((M₀ : ℝ) + 1)))
    (hN₃' : ∀ m ∈ Finset.range M₀, |P_n.real (A m) - P₀.real (A m)| ≤ η / (2 * ((M₀ : ℝ) + 1)))
    (u : Sph E) :
    P₀.real (Metric.closedHemisphere (u : E)) - 3 * η ≤
      P_n.real (Metric.closedHemisphere (u : E)) := by
  classical
  have := nonempty_unitSphere' E
  let H := Metric.closedHemisphere (u : E)
  let R₀ := (⋃ m ∈ Finset.range M₀, A m)ᶜ
  let δ : ℝ := η / (2 * ((M₀ : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  let J : Finset (Fin M₀) := Finset.univ.filter fun j : Fin M₀ ↦ W j.1 ≤ (ℝ ∙ (u : E))ᗮ
  let E_J : Set (Sph E) := ⋃ j ∈ J, A j.1
  have hEJ_sub_H : E_J ⊆ H := fun x hx ↦ by
    rcases Set.mem_iUnion₂.1 hx with ⟨j, hj, hxj⟩
    have horth := Submodule.mem_orthogonal_singleton_iff_inner_left.1
      ((Finset.mem_filter.1 hj).2 (hA_sub j.1 hxj))
    exact Metric.mem_closedHemisphere.2 (by linarith)
  have hr_ex : ∀ j : Fin M₀, j ∉ J → ∃ r : ℕ,
      P₀.real (A j.1 ∩ {x | 0 ≤ ⟪(x : E), (u : E)⟫ ∧
        ⟪(x : E), (u : E)⟫ < 1 / ((r : ℝ) + 1)}) < η / ((M₀ : ℝ) + 1) := by
    intro j hj
    have hlt_sub : W j.1 ⊓ (ℝ ∙ (u : E))ᗮ < W j.1 :=
      lt_of_le_of_ne inf_le_left fun heq ↦
        hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, heq ▸ inf_le_right⟩)
    have hnull_eq : P₀ (A j.1 ∩ {x | ⟪(x : E), (u : E)⟫ = 0}) = 0 := by
      have heq_set : A j.1 ∩ {x : Sph E | ⟪(x : E), (u : E)⟫ = 0} =
          A j.1 ∩ {x | (x : E) ∈ W j.1 ⊓ (ℝ ∙ (u : E))ᗮ} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Submodule.mem_inf,
          Submodule.mem_orthogonal_singleton_iff_inner_left]
        exact ⟨fun ⟨hA, h0⟩ ↦ ⟨hA, ⟨hA_sub j.1 hA, h0⟩⟩, fun ⟨hA, ⟨_, h0⟩⟩ ↦ ⟨hA, h0⟩⟩
      rw [heq_set]; exact hA_proper j.1 _ hlt_sub
    let B : ℕ → Set (Sph E) := fun r ↦
      A j.1 ∩ {x | 0 ≤ ⟪(x : E), (u : E)⟫ ∧ ⟪(x : E), (u : E)⟫ < 1 / ((r : ℝ) + 1)}
    have hB_meas : ∀ r, MeasurableSet (B r) := fun r ↦ by
      have heqB : B r = A j.1 ∩ ({x : Sph E | 0 ≤ ⟪(x : E), (u : E)⟫} ∩
          {x : Sph E | ⟪(x : E), (u : E)⟫ < 1 / ((r : ℝ) + 1)}) := by ext x; simp [B]
      rw [heqB]
      exact (hA_meas j.1).inter
        ((isClosed_le continuous_const
            (continuous_subtype_val.inner continuous_const)).measurableSet.inter
          (isOpen_lt (continuous_subtype_val.inner continuous_const)
            continuous_const).measurableSet)
    have hB_anti : Antitone B := fun r₁ r₂ hr x ⟨hxA, hx0, hxlt⟩ ↦ ⟨hxA, hx0, hxlt.trans_le
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hr 1))⟩
    have hB_iInter : (⋂ r, B r) = A j.1 ∩ {x | ⟪(x : E), (u : E)⟫ = 0} := by
      ext x; simp only [Set.mem_iInter, B, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun hx ↦ ⟨(hx 0).1, le_antisymm ?_ (hx 0).2.1⟩,
        fun ⟨hxA, hx0⟩ r ↦ ⟨hxA, by linarith, by rw [hx0]; positivity⟩⟩
      by_contra hpos; push Not at hpos
      obtain ⟨r, hr⟩ := exists_nat_gt (1 / ⟪(x : E), (u : E)⟫)
      have h1 : 1 / ((r : ℝ) + 1) < ⟪(x : E), (u : E)⟫ := by
        rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ hpos).1 hr; nlinarith
      linarith [(hx r).2.2]
    have hB_lim := tendsto_measureReal_iInter P₀ hB_meas hB_anti
    rw [hB_iInter, measureReal_def, hnull_eq, ENNReal.toReal_zero] at hB_lim
    obtain ⟨r, hr⟩ := Metric.tendsto_atTop.1 hB_lim (η / ((M₀ : ℝ) + 1)) (by positivity)
    have hd := hr r le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd
    exact ⟨r, hd⟩
  let r_max : ℕ := (Finset.univ \ J).sup fun j ↦ if h : j ∉ J then (hr_ex j h).choose else 0
  let S_j : Fin M₀ → Set (Sph E) := fun j ↦
    A j.1 ∩ {x | 0 ≤ ⟪(x : E), (u : E)⟫ ∧ ⟪(x : E), (u : E)⟫ < 1 / ((r_max : ℝ) + 1)}
  have hr_max_bound : ∀ j ∉ J, P₀.real (S_j j) ≤ η / ((M₀ : ℝ) + 1) := fun j hj ↦ by
    have hle_r : (hr_ex j hj).choose ≤ r_max := by
      have h1 := Finset.le_sup
        (f := fun j : Fin M₀ ↦ if h : j ∉ J then (hr_ex j h).choose else 0)
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩)
      split_ifs at h1
      exact h1
    refine (measureReal_mono (μ := P₀) fun x hx ↦ ?_).trans (hr_ex j hj).choose_spec.le
    exact ⟨hx.1, hx.2.1, hx.2.2.trans_le
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle_r 1))⟩
  obtain ⟨q₂, hq₂_pos, hq₂_lt⟩ := exists_rat_btwn
    (show (0 : ℝ) < 1 / ((r_max : ℝ) + 1) by positivity)
  obtain ⟨q₃, hq₃_gt, hq₃_lt⟩ := exists_rat_btwn (half_lt_self hq₂_pos)
  let rad₂ : ℝ := min (1 / ((r_max : ℝ) + 1) - (q₃ : ℝ)) ((q₃ : ℝ) - (q₂ : ℝ) / 2)
  obtain ⟨k₀, hk₀⟩ := (TopologicalSpace.denseRange_denseSeq (Sph E)).exists_mem_open
    (s := Metric.ball u rad₂) Metric.isOpen_ball
    (Metric.nonempty_ball.2 (lt_min (by linarith) (sub_pos.2 hq₃_gt)))
  have hk₀_rad : ‖(denseSphereSeq E k₀ : E) - (u : E)‖ < rad₂ := by
    simpa [denseSphereSeq, Subtype.dist_eq, dist_eq_norm] using Metric.mem_ball.1 hk₀
  have hk₀_norm : ‖(denseSphereSeq E k₀ : E) - (u : E)‖ < (q₃ : ℝ) := by
    linarith [hk₀_rad.trans_le (min_le_right _ _)]
  let V := Metric.closedSphericalCap (denseSphereSeq E k₀ : E) (q₃ : ℝ)
  have hV_mem : V ∈ rationalClosedCaps E := ⟨k₀, q₃, rfl⟩
  have hV_meas : MeasurableSet V := measurableSet_of_mem_rationalClosedCaps E hV_mem
  have hVH : V ⊆ H := fun x hx ↦ Metric.mem_closedHemisphere.2
    (Metric.mem_closedSphericalCap.1 (closedSphericalCap_of_dist_lt
      (by rw [norm_sub_rev]; linarith) (Metric.mem_closedSphericalCap.1 hx)))
  have hcap_V : ∀ x : Sph E, 1 / ((r_max : ℝ) + 1) ≤ ⟪(x : E), (u : E)⟫ → x ∈ V :=
    fun x hx ↦ closedSphericalCap_of_dist_lt (hk₀_rad.trans_le (min_le_left _ _)) hx
  have hVEJ_formula : ∀ (Q : Measure (Sph E)) [IsProbabilityMeasure Q],
      Q.real (V ∪ E_J) = Q.real V + ∑ j ∈ J, (Q.real (A j.1) - Q.real (V ∩ A j.1)) := by
    intro Q _
    have hunion_eq : V ∪ E_J = V ∪ ⋃ j ∈ J, (A j.1 \ V) := by
      ext x; simp only [E_J, Set.mem_union, Set.mem_iUnion, Set.mem_sdiff]; tauto
    have hdisj_u : Disjoint V (⋃ j ∈ J, (A j.1 \ V)) :=
      Set.disjoint_iUnion₂_right.2 fun _ _ ↦ Set.disjoint_left.2 fun _ hxV hxAV ↦ hxAV.2 hxV
    rw [hunion_eq, measureReal_union (h₁ := measure_ne_top Q _) (h₂ := measure_ne_top Q _) hdisj_u
      (Finset.measurableSet_biUnion J fun j _ ↦ (hA_meas j.1).diff hV_meas),
      measureReal_biUnion_finset (μ := Q) (s := J) (f := fun j : Fin M₀ ↦ A j.1 \ V)
        (fun j₁ _ j₂ _ hij ↦
          (hA_disj (Fin.val_ne_of_ne hij) : Disjoint (A j₁.1) (A j₂.1)).mono
            Set.sdiff_subset Set.sdiff_subset)
        (fun j _ ↦ (hA_meas j.1).diff hV_meas)
        (fun _ _ ↦ measure_ne_top Q _)]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdec_A := measureReal_union_add_inter (μ := Q)
      (s := A j.1 \ V) (hV_meas.inter (hA_meas j.1))
    have hu_eq : (A j.1 \ V) ∪ (V ∩ A j.1) = A j.1 := by
      ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]; tauto
    have hi_eq : (A j.1 \ V) ∩ (V ∩ A j.1) = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false]; tauto
    rw [hu_eq, hi_eq, measureReal_empty, add_zero] at hdec_A; linarith
  have hVEJ_diff : |P_n.real (V ∪ E_J) - P₀.real (V ∪ E_J)| ≤ η := by
    rw [hVEJ_formula P_n, hVEJ_formula P₀]
    have hJ_card : (J.card : ℝ) ≤ (M₀ : ℝ) := by
      exact_mod_cast (Finset.card_le_univ J).trans (by simp)
    have hsum_alg : (P_n.real V + ∑ j ∈ J, (P_n.real (A j.1) - P_n.real (V ∩ A j.1))) -
        (P₀.real V + ∑ j ∈ J, (P₀.real (A j.1) - P₀.real (V ∩ A j.1))) =
        (P_n.real V - P₀.real V) + ∑ j ∈ J,
          ((P_n.real (A j.1) - P₀.real (A j.1)) -
            (P_n.real (V ∩ A j.1) - P₀.real (V ∩ A j.1))) := by
      have hsub := Finset.sum_sub_distrib (s := J)
        (f := fun j : Fin M₀ ↦ P_n.real (A j.1) - P_n.real (V ∩ A j.1))
        (g := fun j : Fin M₀ ↦ P₀.real (A j.1) - P₀.real (V ∩ A j.1))
      have hcongr : ∑ j ∈ J, ((P_n.real (A j.1) - P_n.real (V ∩ A j.1)) -
          (P₀.real (A j.1) - P₀.real (V ∩ A j.1))) =
          ∑ j ∈ J, ((P_n.real (A j.1) - P₀.real (A j.1)) -
            (P_n.real (V ∩ A j.1) - P₀.real (V ∩ A j.1))) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    rw [hsum_alg]
    calc |(P_n.real V - P₀.real V) + ∑ j ∈ J,
            ((P_n.real (A j.1) - P₀.real (A j.1)) -
              (P_n.real (V ∩ A j.1) - P₀.real (V ∩ A j.1)))|
        ≤ |P_n.real V - P₀.real V| + ∑ j ∈ J,
            (|P_n.real (A j.1) - P₀.real (A j.1)| +
              |P_n.real (V ∩ A j.1) - P₀.real (V ∩ A j.1)|) :=
          (abs_add_le _ _).trans (add_le_add_right
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ abs_sub _ _)) _)
      _ ≤ δ + ∑ _ ∈ J, (δ + δ) := add_le_add (hN₁' V hV_mem)
          (Finset.sum_le_sum fun j _ ↦ add_le_add (hN₃' j.1 (Finset.mem_range.2 j.2))
            (hN₂' j.1 (Finset.mem_range.2 j.2) V hV_mem))
      _ = δ * (1 + 2 * (J.card : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ δ * (2 * ((M₀ : ℝ) + 1)) := mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      _ = η := by dsimp [δ]; field_simp [(by positivity : 2 * ((M₀ : ℝ) + 1) ≠ 0)]
  have hH_cov : H ⊆ R₀ ∪ ((V ∪ E_J) ∪ ⋃ j ∈ Finset.univ \ J, S_j j) := by
    intro x hxH
    by_cases hxR : x ∈ R₀
    · exact Or.inl hxR
    · right; rcases Set.mem_iUnion₂.1 (Set.notMem_compl_iff.1 hxR) with ⟨m, hm, hxm⟩
      let j : Fin M₀ := ⟨m, Finset.mem_range.1 hm⟩
      by_cases hjJ : j ∈ J
      · exact Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨j, hjJ, hxm⟩))
      · by_cases hge : 1 / ((r_max : ℝ) + 1) ≤ ⟪(x : E), (u : E)⟫
        · exact Or.inl (Or.inl (hcap_V x hge))
        · push Not at hge
          exact Or.inr (Set.mem_iUnion₂.2 ⟨j, Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hjJ⟩,
            ⟨hxm, Metric.mem_closedHemisphere.1 hxH, hge⟩⟩)
  have hP₀_H_le : P₀.real H ≤ P₀.real R₀ + P₀.real (V ∪ E_J) +
      ∑ j ∈ Finset.univ \ J, P₀.real (S_j j) := by
    have h1 := measureReal_mono (μ := P₀) hH_cov
    have h2 := measureReal_union_le (μ := P₀) R₀ ((V ∪ E_J) ∪ ⋃ j ∈ Finset.univ \ J, S_j j)
    have h3 := measureReal_union_le (μ := P₀) (V ∪ E_J) (⋃ j ∈ Finset.univ \ J, S_j j)
    have h4 := measureReal_biUnion_finset_le (μ := P₀) (Finset.univ \ J) S_j
    linarith
  have hsum_tail : ∑ j ∈ Finset.univ \ J, P₀.real (S_j j) ≤ η := by
    have hcard_le : ((Finset.univ \ J).card : ℝ) ≤ (M₀ : ℝ) + 1 := by
      have : ((Finset.univ \ J).card : ℝ) ≤ (M₀ : ℝ) := by
        exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
      linarith
    calc ∑ j ∈ Finset.univ \ J, P₀.real (S_j j)
        ≤ ∑ _ ∈ Finset.univ \ J, (η / ((M₀ : ℝ) + 1)) :=
          Finset.sum_le_sum fun j hj ↦ hr_max_bound j (Finset.mem_sdiff.1 hj).2
      _ = ((Finset.univ \ J).card : ℝ) * (η / ((M₀ : ℝ) + 1)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((M₀ : ℝ) + 1) * (η / ((M₀ : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = η := mul_div_cancel₀ _ (by positivity)
  linarith [measureReal_mono (μ := P_n) (Set.union_subset hVH hEJ_sub_H),
    (abs_le.1 hVEJ_diff).1, hR₀]

/-- **Uniform Glivenko–Cantelli for origin halfspaces on `S^{d-1}`**: for i.i.d. sphere-valued
observations with arbitrary probability law `P`, the empirical probabilities of all closed
hemispheres converge uniformly almost surely to their population probabilities. -/
theorem ae_tendsto_iSup_abs_empiricalMeasure_closedHemisphere
    {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : ProbabilityMeasure (Metric.sphere (0 : E) 1))
    (X : ℕ → Ω → Metric.sphere (0 : E) 1)
    (hmeas : ∀ i, Measurable (X i))
    (hindep : ProbabilityTheory.iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = (P : Measure (Metric.sphere (0 : E) 1))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ⨆ u : Metric.sphere (0 : E) 1,
      |(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
          Measure (Metric.sphere (0 : E) 1)).real (Metric.closedHemisphere (u : E)) -
        (P : Measure (Metric.sphere (0 : E) 1)).real (Metric.closedHemisphere (u : E))|)
      atTop (𝓝 0) := by
  by_cases hNontriv : Nontrivial E
  · have := nonempty_unitSphere' E
    let P₀ : Measure (Sph E) := (P : Measure _)
    obtain ⟨W, A, _, hA_meas, hA_disj, hA_sub, hA_compl, hA_proper⟩ :=
      MeasureTheory.exists_subspace_layer_decomposition_sphere P₀
    have htsum_enn : ∑' m, P₀ (A m) = P₀ (⋃ m, A m) := (measure_iUnion hA_disj hA_meas).symm
    have htsum_real : ∑' m, P₀.real (A m) = 1 := by
      have h := measureReal_add_measureReal_compl (μ := P₀) (MeasurableSet.iUnion hA_meas)
      rw [measureReal_def, measureReal_def, hA_compl, ENNReal.toReal_zero, add_zero,
        probReal_univ] at h
      simp only [measureReal_def]
      rw [← ENNReal.tsum_toReal_eq (fun m ↦ measure_ne_top P₀ _), htsum_enn]
      exact h
    have hM_exists : ∀ k : ℕ, ∃ M : ℕ,
        P₀.real (⋃ m ∈ Finset.range M, A m)ᶜ < 1 / (8 * ((k : ℝ) + 1)) := by
      intro k
      have hlim :=
        (ENNReal.summable_toReal (htsum_enn ▸ measure_ne_top P₀ _)).hasSum.tendsto_sum_nat
      simp only [← measureReal_def] at hlim
      rw [htsum_real] at hlim
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hlim (1 / (8 * ((k : ℝ) + 1))) (by positivity)
      refine ⟨M, ?_⟩
      have hfin_eq : P₀.real (⋃ m ∈ Finset.range M, A m) = ∑ m ∈ Finset.range M, P₀.real (A m) := by
        rw [measureReal_def, measure_biUnion_finset (fun i _ j _ hij ↦ hA_disj hij)
            (fun m _ ↦ hA_meas m), ENNReal.toReal_sum (fun m _ ↦ measure_ne_top P₀ _)]
        rfl
      have hcompl := measureReal_add_measureReal_compl (μ := P₀) (s := ⋃ m ∈ Finset.range M, A m)
        (Finset.measurableSet_biUnion (Finset.range M) fun m _ ↦ hA_meas m)
      rw [hfin_eq, probReal_univ] at hcompl
      have hcompl_eq : 1 - ∑ m ∈ Finset.range M, P₀.real (A m) =
          P₀.real (⋃ m ∈ Finset.range M, A m)ᶜ := by linarith
      have hd := hM M le_rfl
      rwa [Real.dist_eq, abs_sub_comm, hcompl_eq, abs_of_nonneg measureReal_nonneg] at hd
    choose M hM using hM_exists
    have hGC_caps := ae_tendsto_empiricalMeasure_sup_abs_sub_of_hasVCDimLe P X hmeas hindep hlaw
      (hasVCDimLe_rationalClosedCaps E) (countable_rationalClosedCaps E)
      (fun _ hC ↦ measurableSet_of_mem_rationalClosedCaps E hC)
    have hGC_inter : ∀ m : ℕ, ∀ᵐ ω ∂μ,
        Tendsto (fun n ↦ ⨆ C : (fun C ↦ C ∩ A m) '' rationalClosedCaps E,
          |(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _).real C.1 -
            P₀.real C.1|) atTop (𝓝 0) := fun m ↦
      ae_tendsto_empiricalMeasure_sup_abs_sub_of_hasVCDimLe P X hmeas hindep hlaw
        (hasVCDimLe_image_inter (hasVCDimLe_rationalClosedCaps E) (A m))
        ((countable_rationalClosedCaps E).image _)
        (by rintro _ ⟨C, hC, rfl⟩
            exact (measurableSet_of_mem_rationalClosedCaps E hC).inter (hA_meas m))
    filter_upwards [hGC_caps, ae_all_iff.2 hGC_inter,
      ae_all_iff.2 fun m ↦ ae_tendsto_empiricalMeasure_real_set P X hmeas
        (fun _ _ h ↦ hindep.indepFun h) hlaw (hA_meas m)]
      with ω hcaps hinter hA_lim
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    let η : ℝ := 1 / (8 * ((k : ℝ) + 1))
    have hη_pos : 0 < η := by positivity
    have h4η_lt : 4 * η < ε := by
      have : 1 / ((k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ hε).1 hk; linarith
      have h4 : 4 * η = (1 / 2) * (1 / ((k : ℝ) + 1)) := by
        dsimp [η]; field_simp [(by positivity : ((k : ℝ) + 1) ≠ 0)]; norm_num
      linarith
    let M₀ := M k
    let δ : ℝ := η / (2 * ((M₀ : ℝ) + 1))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hcaps δ hδ_pos
    have hN₂_ex : ∀ m ∈ Finset.range M₀, ∃ N : ℕ, ∀ n ≥ N,
        (⨆ C : (fun C ↦ C ∩ A m) '' rationalClosedCaps E,
          |(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _).real C.1 -
            P₀.real C.1|) < δ := fun m _ ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hinter m) δ hδ_pos
      refine ⟨N, fun n hn ↦ ?_⟩
      have hd := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)] at hd
    have hN₃_ex : ∀ m ∈ Finset.range M₀, ∃ N : ℕ, ∀ n ≥ N,
        |(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _).real (A m) -
          P₀.real (A m)| < δ := fun m _ ↦ Metric.tendsto_atTop.1 (hA_lim m) δ hδ_pos
    choose N₂ hN₂ using hN₂_ex; choose N₃ hN₃ using hN₃_ex
    let N₂f : ℕ → ℕ := fun m ↦ if hm : m ∈ Finset.range M₀ then N₂ m hm else 0
    let N₃f : ℕ → ℕ := fun m ↦ if hm : m ∈ Finset.range M₀ then N₃ m hm else 0
    refine ⟨max N₁ (max ((Finset.range M₀).sup N₂f) ((Finset.range M₀).sup N₃f)), fun n hn ↦ ?_⟩
    set P_n : Measure (Sph E) :=
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure (Sph E))
    have hN₁' : ∀ C ∈ rationalClosedCaps E, |P_n.real C - P₀.real C| ≤ δ := fun C hC ↦ by
      have hd := hN₁ n (le_trans (le_max_left _ _) hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)] at hd
      exact (le_ciSup (bddAbove_abs_measureReal_sub P_n P₀ Subtype.val) ⟨C, hC⟩).trans hd.le
    have hN₂' : ∀ m ∈ Finset.range M₀, ∀ C ∈ rationalClosedCaps E,
        |P_n.real (C ∩ A m) - P₀.real (C ∩ A m)| ≤ δ := fun m hm C hC ↦ by
      have hsup_mem : C ∩ A m ∈ (fun C ↦ C ∩ A m) '' rationalClosedCaps E := ⟨C, hC, rfl⟩
      have hle : N₂ m hm ≤ (Finset.range M₀).sup N₂f := by
        have h1 := Finset.le_sup (f := N₂f) hm
        dsimp only [N₂f] at h1; split_ifs at h1; exact h1
      exact (le_ciSup (bddAbove_abs_measureReal_sub P_n P₀ Subtype.val) ⟨C ∩ A m, hsup_mem⟩).trans
        (hN₂ m hm n (le_trans (le_trans hle (le_max_left _ _)) (le_trans (le_max_right _ _) hn))).le
    have hN₃' : ∀ m ∈ Finset.range M₀, |P_n.real (A m) - P₀.real (A m)| ≤ δ := fun m hm ↦ by
      have hle : N₃ m hm ≤ (Finset.range M₀).sup N₃f := by
        have h1 := Finset.le_sup (f := N₃f) hm
        dsimp only [N₃f] at h1; split_ifs at h1; exact h1
      exact (hN₃ m hm n (le_trans (le_trans hle (le_max_right _ _))
        (le_trans (le_max_right _ _) hn))).le
    have hδ_le_η : δ ≤ η := div_le_self hη_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) M₀])
    have hsup_le : (⨆ u : Sph E,
        |P_n.real (Metric.closedHemisphere (u : E)) - P₀.real (Metric.closedHemisphere (u : E))|) ≤
        3 * η := ciSup_le fun u ↦ abs_le.2
      ⟨by linarith [measureReal_closedHemisphere_sub_le_of_rationalClosedCaps P_n P₀ hA_meas hA_disj
            hA_sub hA_proper hη_pos (hM k).le hN₁' hN₂' hN₃' u],
       by linarith [measureReal_closedHemisphere_le_add_of_rationalClosedCaps P_n P₀ hη_pos hδ_le_η
            hN₁' u]⟩
    calc dist (⨆ u : Sph E,
          |P_n.real (Metric.closedHemisphere (u : E)) - P₀.real (Metric.closedHemisphere (u : E))|)
          0
        = ⨆ u : Sph E,
            |P_n.real (Metric.closedHemisphere (u : E)) -
              P₀.real (Metric.closedHemisphere (u : E))| := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
      _ ≤ 3 * η := hsup_le
      _ < ε := by linarith
  · have : IsEmpty (Sph E) := ⟨fun x ↦ hNontriv ⟨⟨x.1, 0, by
      intro h0; have := mem_sphere_zero_iff_norm.1 x.2; simp [h0] at this⟩⟩⟩
    exact Eventually.of_forall fun _ ↦ by simp

private lemma abs_angularHalfspaceDepth_sub_le_iSup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (P Q : Measure (Sph E))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (x : Sph E) :
    |angularHalfspaceDepth P x - angularHalfspaceDepth Q x| ≤
      ⨆ u : Sph E,
        |P.real (Metric.closedHemisphere (u : E)) - Q.real (Metric.closedHemisphere (u : E))| := by
  let ι := {u : Sph E // x ∈ Metric.closedHemisphere (u : E)}
  have : Nonempty ι := ⟨⟨x, Metric.mem_closedHemisphere.2 real_inner_self_nonneg⟩⟩
  have hbdd_sup := bddAbove_abs_measureReal_sub P Q
    (fun u : Sph E ↦ Metric.closedHemisphere (u : E))
  have hbdd_inf : ∀ R : Measure (Sph E), BddBelow (Set.range fun u : ι ↦
      R.real (Metric.closedHemisphere (u.1 : E))) :=
    fun _ ↦ ⟨0, Set.forall_mem_range.2 fun _ ↦ measureReal_nonneg⟩
  rw [angularHalfspaceDepth_def, angularHalfspaceDepth_def, abs_le]
  refine ⟨?_, ?_⟩
  · have : (⨅ u : ι, Q.real (Metric.closedHemisphere (u.1 : E))) - (⨆ u : Sph E,
          |P.real (Metric.closedHemisphere (u : E)) - Q.real (Metric.closedHemisphere (u : E))|) ≤
        ⨅ u : ι, P.real (Metric.closedHemisphere (u.1 : E)) :=
      le_ciInf fun u ↦ by linarith [ciInf_le (hbdd_inf Q) u, (abs_le.1 (le_ciSup hbdd_sup u.1)).1]
    linarith
  · have : (⨅ u : ι, P.real (Metric.closedHemisphere (u.1 : E))) - (⨆ u : Sph E,
          |P.real (Metric.closedHemisphere (u : E)) - Q.real (Metric.closedHemisphere (u : E))|) ≤
        ⨅ u : ι, Q.real (Metric.closedHemisphere (u.1 : E)) :=
      le_ciInf fun u ↦ by linarith [ciInf_le (hbdd_inf P) u, (abs_le.1 (le_ciSup hbdd_sup u.1)).2]
    linarith

/-- **Theorem 13(i)**: almost-sure uniform consistency of empirical
angular halfspace depth `sup_x |ahD(x; P_n) - ahD(x; P)| → 0` for any probability measure `P` on
`S^{d-1}`. -/
theorem ae_tendsto_iSup_abs_angularHalfspaceDepth_empirical_sub
    {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : ProbabilityMeasure (Metric.sphere (0 : E) 1))
    (X : ℕ → Ω → Metric.sphere (0 : E) 1)
    (hmeas : ∀ i, Measurable (X i))
    (hindep : ProbabilityTheory.iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = (P : Measure (Metric.sphere (0 : E) 1))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ⨆ x : Metric.sphere (0 : E) 1,
      |ProbabilityTheory.angularHalfspaceDepth
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
            Measure (Metric.sphere (0 : E) 1)) x -
        ProbabilityTheory.angularHalfspaceDepth
          (P : Measure (Metric.sphere (0 : E) 1)) x|)
      atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_iSup_abs_empiricalMeasure_closedHemisphere P X hmeas hindep hlaw]
    with ω hω
  exact squeeze_zero (fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _) (fun n ↦
    Real.iSup_le (fun x ↦ abs_angularHalfspaceDepth_sub_le_iSup _ _ x)
      (Real.iSup_nonneg fun _ ↦ abs_nonneg _)) hω

/-- **Theorem 13(ii)**: almost-sure uniform Hausdorff convergence of
empirical central regions `angularHalfspaceRegion (P_n ω) α` over compact interior level
intervals `[α₁, α₂]` when `angularHalfspaceDepth P` has strictly monotone levels. -/
theorem ae_tendsto_iSup_hausdorffDist_angularHalfspaceRegion_empirical
    {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : ProbabilityMeasure (Metric.sphere (0 : E) 1))
    (X : ℕ → Ω → Metric.sphere (0 : E) 1)
    (hmeas : ∀ i, Measurable (X i))
    (hindep : ProbabilityTheory.iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = (P : Measure (Metric.sphere (0 : E) 1)))
    (hMono : Topology.IsStrictlyMonotoneLevels
      (ProbabilityTheory.angularHalfspaceDepth (P : Measure (Metric.sphere (0 : E) 1)))
      (⨅ x : Metric.sphere (0 : E) 1,
        ProbabilityTheory.angularHalfspaceDepth (P : Measure (Metric.sphere (0 : E) 1)) x)
      (⨆ x : Metric.sphere (0 : E) 1,
        ProbabilityTheory.angularHalfspaceDepth (P : Measure (Metric.sphere (0 : E) 1)) x))
    {α₁ α₂ : ℝ}
    (hα₁ : (⨅ x : Metric.sphere (0 : E) 1,
      ProbabilityTheory.angularHalfspaceDepth (P : Measure (Metric.sphere (0 : E) 1)) x) < α₁)
    (hα₁₂ : α₁ ≤ α₂)
    (hα₂ : α₂ < (⨆ x : Metric.sphere (0 : E) 1,
      ProbabilityTheory.angularHalfspaceDepth (P : Measure (Metric.sphere (0 : E) 1)) x)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ⨆ α ∈ Set.Icc α₁ α₂,
      Metric.hausdorffDist
        (ProbabilityTheory.angularHalfspaceRegion
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
            Measure (Metric.sphere (0 : E) 1)) α)
        (ProbabilityTheory.angularHalfspaceRegion
          (P : Measure (Metric.sphere (0 : E) 1)) α))
      atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_iSup_abs_angularHalfspaceDepth_empirical_sub P X hmeas hindep hlaw]
    with ω hω
  let P_n : ℕ → Measure (Sph E) :=
    fun n ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure (Sph E))
  have _ : ∀ n, IsProbabilityMeasure (P_n n) := fun _ ↦ inferInstance
  exact tendsto_iSup_hausdorffDist_angularHalfspaceRegion
    (P : Measure (Sph E)) P_n hMono hω hα₁ hα₁₂ hα₂

/-- **Theorem 13(iii)**: almost-sure Hausdorff consistency of the
empirical angular halfspace median `angularHalfspaceMedian (P_n ω)` when `P` is smooth and the
population median is a singleton `{x₀}` (via Varadarajan's theorem and Theorem 9(iii)). -/
theorem ae_tendsto_hausdorffDist_angularHalfspaceMedian_empirical
    {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : ProbabilityMeasure (Metric.sphere (0 : E) 1))
    (hSmooth : ProbabilityTheory.IsSmoothSphereMeasure
      (P : Measure (Metric.sphere (0 : E) 1)))
    (X : ℕ → Ω → Metric.sphere (0 : E) 1)
    (hmeas : ∀ i, Measurable (X i))
    (hindep : ProbabilityTheory.iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = (P : Measure (Metric.sphere (0 : E) 1)))
    {x₀ : Metric.sphere (0 : E) 1}
    (hMed : ProbabilityTheory.angularHalfspaceMedian
      (P : Measure (Metric.sphere (0 : E) 1)) = {x₀}) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Metric.hausdorffDist
      (ProbabilityTheory.angularHalfspaceMedian
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
          Measure (Metric.sphere (0 : E) 1)))
      (ProbabilityTheory.angularHalfspaceMedian
        (P : Measure (Metric.sphere (0 : E) 1))))
      atTop (𝓝 0) := by
  have := compactSpace_unitSphere' E
  filter_upwards [ae_tendsto_empiricalMeasure P X hmeas (fun _ _ h ↦ hindep.indepFun h) hlaw]
    with ω hω
  simpa only [hMed] using
    tendsto_hausdorffDist_angularHalfspaceMedian_of_singleton hSmooth hMed hω

end LargeSampleConsistency

end Papers.arxiv_2402_08285
