module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinran Liu, Rocío Díaz Martín, Yikun Bai,
   Ashkan Shahbazi, Matthew Thorpe, Akram Aldroubi, Soheil Kolouri, "Expected Sliced Transport
   Plans", arXiv:2410.12176 (v2), https://arxiv.org/abs/2410.12176. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12176.UniformSorting

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Self-Distance, Rational-Weight Discrete Measures, and Permutation-Chamber Metric Space

Formalizes diagonal self-transport, identity of indiscernibles for Expected Sliced Transport (EST),
and the rational-weight discrete metric space construction via common-denominator uniform
replication and permutation chambers from Liu et al., *Expected Sliced Transport Plans*
(`arXiv:2410.12176v2`):

1. **Diagonal self-plans and identity of indiscernibles for discrete measures**:
   `oneDimOptPlan_self`, `liftedPlan_self_of_notMem_overlapSet`,
   `estPlan_self_of_absolutelyContinuous`, `estEDist_self_of_absolutelyContinuous`,
   `estDist_self_of_absolutelyContinuous`, `estEDist_eq_zero_iff`, and `estDist_eq_zero_iff`.
2. **Rational-weight finite discrete probability measures**:
   `IsFiniteDiscreteProbMeasure.exists_finiteProbMeasure`, `IsRationalDiscreteProbMeasure`,
   `isRationalDiscreteProbMeasure_uniformProbMeasure`,
   `IsRationalDiscreteProbMeasure.exists_uniformProbMeasure`, and
   `exists_common_uniformProbMeasure_triple`.
3. **Permutation chambers and rational-weight metric space**:
   `sortChamber`, `sortChamberProb`, `measurableSet_sortChamber`, `isWeightVec_sortChamberProb`,
   `estDist_rpow_uniformProbMeasure_eq_sum_sortChamber`, `estDist_triangle_uniformProbMeasure`,
   `estDist_triangle_of_isRationalDiscreteProbMeasure`, `rationalDiscreteMetricSpace`, and
   `rationalDiscreteUniformMetricSpace`.

## Main declarations

- `Papers.arxiv_2410_12176.estDist_self_of_absolutelyContinuous`,
  `Papers.arxiv_2410_12176.estDist_eq_zero_iff`.
- `Papers.arxiv_2410_12176.IsRationalDiscreteProbMeasure`,
  `Papers.arxiv_2410_12176.IsRationalDiscreteProbMeasure.exists_uniformProbMeasure`,
  `Papers.arxiv_2410_12176.exists_common_uniformProbMeasure_triple`.
- `Papers.arxiv_2410_12176.sortChamber`, `Papers.arxiv_2410_12176.sortChamberProb`,
  `Papers.arxiv_2410_12176.estDist_rpow_uniformProbMeasure_eq_sum_sortChamber`,
  `Papers.arxiv_2410_12176.estDist_triangle_uniformProbMeasure`,
  `Papers.arxiv_2410_12176.estDist_triangle_of_isRationalDiscreteProbMeasure`,
  `Papers.arxiv_2410_12176.rationalDiscreteMetricSpace`,
  `Papers.arxiv_2410_12176.rationalDiscreteUniformMetricSpace`.

## Source correspondence

- `ExpST.tex` (`arXiv:2410.12176v2`):
  - Appendix A.4 (`lines 942–954`, non-negativity, symmetry, and identity of indiscernibles via
    Remark 2.8 `\label{remark: W<D}`): `oneDimOptPlan_self`,
    `liftedPlan_self_of_notMem_overlapSet`, `estPlan_self_of_absolutelyContinuous`,
    `estEDist_self_of_absolutelyContinuous`, `estDist_self_of_absolutelyContinuous`,
    `estEDist_eq_zero_iff`, `estDist_eq_zero_iff`.
  - Appendix A.1 Remark A.2 (`lines 636–655`, Eq. (17) `\label{eq: bar gamma for unif}`) &
    Appendix A.3 Proposition A.7 (`\label{prop: rational metric}`, `lines 805–839`):
    `IsRationalDiscreteProbMeasure`, `isRationalDiscreteProbMeasure_uniformProbMeasure`,
    `IsRationalDiscreteProbMeasure.exists_uniformProbMeasure`,
    `exists_common_uniformProbMeasure_triple`, `sortChamber`, `sortChamberProb`,
    `measurableSet_sortChamber`, `isWeightVec_sortChamberProb`,
    `estDist_rpow_uniformProbMeasure_eq_sum_sortChamber`,
    `estDist_triangle_uniformProbMeasure`, `estDist_triangle_of_isRationalDiscreteProbMeasure`,
    `rationalDiscreteMetricSpace`, `rationalDiscreteUniformMetricSpace`.

## Formalization Notes

- Self-indiscernibility $\mathcal{D}_p(\mu, \mu) = 0$ holds under $\sigma \ll
  \mathcal{U}(\mathbb{S}^{d-1})$ (`estDist_self_of_absolutelyContinuous`), matching Appendix A.2
  (`line 761`, $\sigma = \mathcal{U}(\mathbb{S}^{d-1})$) and Appendix A.5 / B (`lines 1038, 1178,
  1231`); see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_12176

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

private lemma nontrivial_euclideanVec {d : ℕ} [NeZero d] : Nontrivial (EuclideanVec d) := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  infer_instance

/-! ### 1. Diagonal self-plans and identity of indiscernibles for discrete measures -/

/-- For any probability measure $\mu$ on $\mathbb{R}^d$ and direction $\theta \in \mathbb{S}^{d-1}$,
the 1D optimal plan $\Lambda_\theta^{\mu, \mu}$ is the diagonal pushforward of $\theta_\# \mu$. -/
theorem oneDimOptPlan_self {d : ℕ} (θ : UnitSphere d) (μ : Measure (EuclideanVec d))
    [IsProbabilityMeasure μ] :
    oneDimOptPlan θ μ μ = (thetaSlice θ μ).map (fun t : ℝ ↦ (t, t)) := by
  let ν := thetaSlice θ μ
  let Δ : ℝ → ℝ × ℝ := fun t ↦ (t, t)
  have hΔ : Measurable Δ := measurable_id.prodMk measurable_id
  have hcoup : TauCeti.IsCoupling (ν.map Δ) ν ν :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hΔ]; exact Measure.map_id,
     by rw [Measure.snd, Measure.map_map measurable_snd hΔ]; exact Measure.map_id⟩
  have hchain : IsChain (· ≤ ·) (range Δ) := by
    rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ _
    exact (le_total t₁ t₂).imp (fun h ↦ ⟨h, h⟩) (fun h ↦ ⟨h, h⟩)
  have hrange_eq : range Δ = {z : ℝ × ℝ | z.1 = z.2} := by
    ext ⟨u, v⟩
    simp [Δ, eq_comm]
  have hmeas_compl : MeasurableSet (range Δ)ᶜ := by
    rw [hrange_eq]
    exact (isClosed_eq continuous_fst continuous_snd).measurableSet.compl
  have hnull : (ν.map Δ) (range Δ)ᶜ = 0 := by
    rw [Measure.map_apply hΔ hmeas_compl]
    have hpre : Δ ⁻¹' (range Δ)ᶜ = ∅ := eq_empty_iff_forall_notMem.2 fun t ht ↦ ht ⟨t, rfl⟩
    rw [hpre, measure_empty]
  rw [oneDimOptPlan_def]
  exact (Measure.eq_quantileCoupling_of_isChain hcoup hchain hnull).symm

/-- Outside the overlap set $S_\mu$, the self-lifted weight $u_\theta^{\mu, \mu}(a, b)$ equals
$p(a)$ on the diagonal $a = b$ and $0$ off the diagonal. -/
theorem liftedWeight_self_of_notMem_overlapSet {d : ℕ} {μ : Measure (EuclideanVec d)}
    (hμ : IsDiscreteProbMeasure μ) {θ : UnitSphere d} (hθ : θ ∉ overlapSet μ)
    (a b : EuclideanVec d) :
    liftedWeight θ μ μ a b = if a = b then atomMass μ a else 0 := by
  have := hμ.isProbabilityMeasure
  let Δ : ℝ → ℝ × ℝ := fun t ↦ (t, t)
  have hΔ : Measurable Δ := measurable_id.prodMk measurable_id
  split_ifs with hab
  · subst hab
    by_cases ha : atomMass μ a = 0
    · simp [liftedWeight_def, ha]
    · have haA : a ∈ atomSupport μ := mem_atomSupport_iff.2 ha
      have hfib : fiberMass θ μ a = atomMass μ a :=
        fiberMass_eq_atomMass_of_notMem_overlapSet hμ hθ haA
      have hpre : Δ ⁻¹' {(sliceProj θ a, sliceProj θ a)} = {sliceProj θ a} := by
        ext t; simp [Δ]
      have hplan : (oneDimOptPlan θ μ μ).real {(sliceProj θ a, sliceProj θ a)} =
          atomMass μ a := by
        rw [oneDimOptPlan_self θ μ, map_measureReal_apply hΔ (measurableSet_singleton _), hpre,
          ← hμ.fiberMass_eq_thetaSlice_real θ a, hfib]
      rw [liftedWeight_def]
      split_ifs with hcond
      · rw [hfib, div_self (mul_ne_zero ha ha), one_mul, hplan]
      · exact False.elim (hcond ⟨ha, ha⟩)
  · by_cases hmass : atomMass μ a ≠ 0 ∧ atomMass μ b ≠ 0
    · have haA : a ∈ atomSupport μ := mem_atomSupport_iff.2 hmass.1
      have hbA : b ∈ atomSupport μ := mem_atomSupport_iff.2 hmass.2
      have hproj_ne : sliceProj θ a ≠ sliceProj θ b :=
        fun heq ↦ hθ (mem_overlapSet_iff.2 ⟨a, haA, b, hbA, hab, heq⟩)
      have hpre : Δ ⁻¹' {(sliceProj θ a, sliceProj θ b)} = ∅ := by
        ext t
        simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, mem_empty_iff_false,
          iff_false, not_and, Δ]
        intro hta htb
        exact hproj_ne (hta.symm.trans htb)
      have hplan : (oneDimOptPlan θ μ μ).real {(sliceProj θ a, sliceProj θ b)} = 0 := by
        rw [oneDimOptPlan_self θ μ, map_measureReal_apply hΔ (measurableSet_singleton _), hpre,
          measureReal_empty]
      rw [liftedWeight_def]
      split_ifs
      rw [hplan, mul_zero]
    · simp [liftedWeight_def, hmass]

/-- Outside the overlap set $S_\mu$, the lifted self-plan $\gamma_\theta^{\mu, \mu}$ equals the
diagonal pushforward $(\mathrm{id} \times \mathrm{id})_\# \mu$. -/
theorem liftedPlan_self_of_notMem_overlapSet {d : ℕ} {μ : Measure (EuclideanVec d)}
    (hμ : IsDiscreteProbMeasure μ) {θ : UnitSphere d} (hθ : θ ∉ overlapSet μ) :
    liftedPlan θ μ μ = μ.map (fun x ↦ (x, x)) := by
  let Δ : EuclideanVec d → EuclideanVec d × EuclideanVec d := fun x ↦ (x, x)
  have hΔ : Measurable Δ := measurable_id.prodMk measurable_id
  ext B hB
  rw [liftedPlan_eq_sum_prod, Measure.sum_apply _ hB, tsum_prod',
    Measure.map_apply hΔ hB]
  conv_rhs => rw [hμ.eq_sum_dirac]
  rw [Measure.sum_apply _ (hB.preimage hΔ)]
  refine tsum_congr fun x ↦ ?_
  rw [tsum_eq_single x]
  · rw [liftedWeight_self_of_notMem_overlapSet hμ hθ x x]
    by_cases hx : (x, x) ∈ B <;> simp [Δ, hB, hB.preimage hΔ, hx]
  · intro y hyx
    have hxy : x ≠ y := hyx.symm
    rw [liftedWeight_self_of_notMem_overlapSet hμ hθ x y]
    simp [hxy]

/-- When $\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$ is a probability measure on
$\mathbb{S}^{d-1}$, the expected sliced self-plan $\bar\gamma^{\mu, \mu}$ equals the diagonal
pushforward $(\mathrm{id} \times \mathrm{id})_\# \mu$. -/
theorem estPlan_self_of_absolutelyContinuous {d : ℕ} {σ : Measure (UnitSphere d)}
    [IsProbabilityMeasure σ]
    (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d))
    {μ : Measure (EuclideanVec d)} (hμ : IsDiscreteProbMeasure μ) :
    estPlan σ μ μ = μ.map (fun x ↦ (x, x)) := by
  ext B hB
  rw [estPlan_apply σ hμ hμ hB]
  have hae : ∀ᵐ θ ∂σ, liftedPlan θ μ μ B = (μ.map (fun x ↦ (x, x))) B := by
    filter_upwards [compl_mem_ae_iff.2 (measure_overlapSet_eq_zero hμ hσ)] with θ hθ
    rw [liftedPlan_self_of_notMem_overlapSet hμ hθ]
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

/-- Self-distance vanishes in `ℝ≥0∞`: $\mathcal{D}_p(\mu, \mu) = 0$ whenever $p > 0$ and
$\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$ is finite. -/
theorem estEDist_self_of_absolutelyContinuous {d : ℕ} {p : ℝ} (hp : 0 < p)
    {σ : Measure (UnitSphere d)} [IsFiniteMeasure σ]
    (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d))
    {μ : Measure (EuclideanVec d)} (hμ : IsDiscreteProbMeasure μ) :
    estEDist p σ μ μ = 0 := by
  let Δ : EuclideanVec d → EuclideanVec d × EuclideanVec d := fun x ↦ (x, x)
  have hΔ : Measurable Δ := measurable_id.prodMk measurable_id
  rw [estEDist_def, lintegral_estPlan σ hμ hμ]
  have hae : ∀ᵐ θ ∂σ, ∫⁻ z, edist z.1 z.2 ^ p ∂(liftedPlan θ μ μ) = 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_overlapSet_eq_zero hμ hσ)] with θ hθ
    rw [liftedPlan_self_of_notMem_overlapSet hμ hθ,
      lintegral_map (measurable_edist.pow_const p) hΔ]
    simp [Δ, ENNReal.zero_rpow_of_pos hp]
  rw [lintegral_congr_ae hae, lintegral_zero, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp)]

/-- Self-distance vanishes in `ℝ`: $\mathcal{D}_p(\mu, \mu) = 0$ whenever $p > 0$ and
$\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$ is finite. -/
theorem estDist_self_of_absolutelyContinuous {d : ℕ} {p : ℝ} (hp : 0 < p)
    {σ : Measure (UnitSphere d)} [IsFiniteMeasure σ]
    (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d))
    {μ : Measure (EuclideanVec d)} (hμ : IsDiscreteProbMeasure μ) :
    estDist p σ μ μ = 0 := by
  rw [estDist_def, estEDist_self_of_absolutelyContinuous hp hσ hμ, ENNReal.toReal_zero]

/-- Identity of indiscernibles for `estEDist`: for $p > 0$, $\sigma \in
\mathcal{P}(\mathbb{S}^{d-1})$ with $\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$, and discrete
probability measures $\mu^1, \mu^2$, $\mathcal{D}_p(\mu^1, \mu^2) = 0 \iff \mu^1 = \mu^2$. -/
theorem estEDist_eq_zero_iff {d : ℕ} {p : ℝ} (hp : 0 < p)
    {σ : Measure (UnitSphere d)} [IsProbabilityMeasure σ]
    (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d))
    {μ₁ μ₂ : Measure (EuclideanVec d)} (hμ₁ : IsDiscreteProbMeasure μ₁)
    (hμ₂ : IsDiscreteProbMeasure μ₂) :
    estEDist p σ μ₁ μ₂ = 0 ↔ μ₁ = μ₂ := by
  have := hμ₁.isProbabilityMeasure
  refine ⟨fun h0 ↦ ?_, fun heq ↦ heq ▸ estEDist_self_of_absolutelyContinuous hp hσ hμ₁⟩
  have hw0 : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ₁ μ₂ = 0 :=
    nonpos_iff_eq_zero.1 ((wassersteinEDist_le_estEDist hp σ hμ₁ hμ₂).trans_eq h0)
  exact (TauCeti.wassersteinEDist_eq_zero_iff
    (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top μ₁ μ₂).1 hw0

/-- Identity of indiscernibles for `estDist`: for $p > 0$, $\sigma \in
\mathcal{P}(\mathbb{S}^{d-1})$ with $\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$, and discrete
probability measures $\mu^1, \mu^2$ with finite $p$-moments,
$\mathcal{D}_p(\mu^1, \mu^2) = 0 \iff \mu^1 = \mu^2$. -/
theorem estDist_eq_zero_iff {d : ℕ} {p : ℝ} (hp : 0 < p)
    {σ : Measure (UnitSphere d)} [IsProbabilityMeasure σ]
    (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d))
    {μ₁ μ₂ : Measure (EuclideanVec d)} (hμ₁ : IsDiscreteProbMeasure μ₁)
    (hμ₂ : IsDiscreteProbMeasure μ₂)
    (hm₁ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ₁)
    (hm₂ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ₂) :
    estDist p σ μ₁ μ₂ = 0 ↔ μ₁ = μ₂ := by
  have hfin := estEDist_ne_top_of_hasFiniteMoment hp σ hμ₁ hμ₂ hm₁ hm₂
  rw [estDist_def, ENNReal.toReal_eq_zero_iff, or_iff_left hfin]
  exact estEDist_eq_zero_iff hp hσ hμ₁ hμ₂

/-! ### 2. Finite discrete representations and rational-weight measures -/

/-- Every finite discrete probability measure $\mu$ can be written as `finiteProbMeasure x w` for
some positive $m \ge 1$, support tuple $x : \mathrm{Fin}\,m \to \mathbb{R}^d$, and weight vector
`IsWeightVec w`. -/
theorem IsFiniteDiscreteProbMeasure.exists_finiteProbMeasure {d : ℕ}
    {μ : Measure (EuclideanVec d)} (hμ : IsFiniteDiscreteProbMeasure μ) :
    ∃ (m : ℕ) (_ : NeZero m) (x : Fin m → EuclideanVec d) (w : Fin m → ℝ),
      IsWeightVec w ∧ μ = finiteProbMeasure x w := by
  classical
  obtain ⟨hprob, s, hs_null⟩ := (isFiniteDiscreteProbMeasure_iff μ).1 hμ
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at hs_null
  let m := s.card
  have hm : NeZero m := ⟨Finset.card_ne_zero.2 hs_ne⟩
  let e : Fin m ≃ ↥s := s.equivFin.symm
  let x : Fin m → EuclideanVec d := fun i ↦ (e i).1
  let w : Fin m → ℝ := fun i ↦ μ.real {x i}
  have hs_real_univ : μ.real (s : Set (EuclideanVec d)) = 1 := by
    have huniv : μ (s : Set (EuclideanVec d)) = 1 := by
      have h := measure_add_measure_compl (μ := μ) (Finset.measurableSet s)
      rw [hs_null, add_zero, measure_univ] at h
      exact h
    simp [Measure.real, huniv]
  have hw : IsWeightVec w := by
    refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
    have hsum_s : ∑ i : Fin m, w i = ∑ a ∈ s, μ.real {a} := by
      rw [← e.symm.sum_comp (fun i ↦ w i), ← s.sum_attach (fun a ↦ μ.real {a})]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [w, x]
    rw [hsum_s, ← measureReal_biUnion_finset
      (fun a _ b _ hab ↦ disjoint_singleton.2 hab) (fun a _ ↦ measurableSet_singleton a)]
    have hcov : (⋃ a ∈ s, ({a} : Set (EuclideanVec d))) = (s : Set (EuclideanVec d)) := by
      ext z; simp
    rw [hcov, hs_real_univ]
  refine ⟨m, hm, x, w, hw, ?_⟩
  ext B hB
  rw [finiteProbMeasure_apply x w hB]
  conv_lhs => rw [← inter_union_sdiff B (s : Set (EuclideanVec d))]
  rw [measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
    (hB.diff (Finset.measurableSet s)),
    measure_mono_null (sdiff_subset_compl B _) hs_null, add_zero]
  have hcov : B ∩ (s : Set (EuclideanVec d)) = ⋃ a ∈ s, B ∩ ({a} : Set (EuclideanVec d)) := by
    ext z
    simp only [mem_inter_iff, Finset.mem_coe, mem_iUnion, mem_singleton_iff]
    exact ⟨fun ⟨hzB, hzs⟩ ↦ ⟨z, hzs, hzB, rfl⟩, fun ⟨a, has, hzB, hza⟩ ↦ ⟨hzB, hza ▸ has⟩⟩
  rw [hcov, measure_biUnion_finset]
  · rw [← s.sum_attach (fun a ↦ μ (B ∩ {a})), Finset.attach_eq_univ,
      ← e.sum_comp (fun a : ↥s ↦ μ (B ∩ {a.1}))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Function.comp_apply, w]
    rw [ofReal_measureReal]
    by_cases hxi : x i ∈ B
    · rw [inter_eq_right.2 (singleton_subset_iff.2 hxi), indicator_of_mem hxi, Pi.one_apply,
        mul_one]
    · have hemp : B ∩ {x i} = ∅ := eq_empty_iff_forall_notMem.2 fun z hz ↦ hxi (hz.2 ▸ hz.1)
      rw [hemp, measure_empty, indicator_of_notMem hxi, mul_zero]
  · intro a _ b _ hab
    exact Set.disjoint_left.2 fun z hza hzb ↦ hab (hza.2.symm.trans hzb.2)
  · intro a _
    exact hB.inter (measurableSet_singleton a)

/-- Every finite discrete probability measure has finite $p$-moment for every $p \in
[0, \infty]$. -/
theorem IsFiniteDiscreteProbMeasure.hasFiniteMoment {d : ℕ}
    {μ : Measure (EuclideanVec d)} (hμ : IsFiniteDiscreteProbMeasure μ) (p : ℝ≥0∞) :
    TauCeti.HasFiniteMoment p μ := by
  obtain ⟨m, _, x, w, hw, rfl⟩ := hμ.exists_finiteProbMeasure
  exact hw.hasFiniteMoment_finiteProbMeasure x p

/-- The atom support of any finite discrete probability measure is finite. -/
theorem IsFiniteDiscreteProbMeasure.finite_atomSupport {d : ℕ}
    {μ : Measure (EuclideanVec d)} (hμ : IsFiniteDiscreteProbMeasure μ) :
    (atomSupport μ).Finite := by
  obtain ⟨_, s, hs_null⟩ := (isFiniteDiscreteProbMeasure_iff μ).1 hμ
  refine s.finite_toSet.subset fun a ha ↦ ?_
  by_contra has
  exact (mem_atomSupport_measure_iff.1 ha)
    (measure_mono_null (singleton_subset_iff.2 has) hs_null)

/-- A probability measure $\mu$ on $\mathbb{R}^d$ has rational weights if
$\mu = \sum_{i=1}^m q_i \delta_{x_i}$ for some $m \ge 1$, points $x_i \in \mathbb{R}^d$, and
nonnegative rationals $q_i \in \mathbb{Q}$ summing to $1$. -/
def IsRationalDiscreteProbMeasure {d : ℕ} (μ : Measure (EuclideanVec d)) : Prop :=
  ∃ (m : ℕ) (_ : NeZero m) (x : Fin m → EuclideanVec d) (q : Fin m → ℚ),
    (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ μ = finiteProbMeasure x (fun i ↦ (q i : ℝ))

theorem isRationalDiscreteProbMeasure_def {d : ℕ} (μ : Measure (EuclideanVec d)) :
    IsRationalDiscreteProbMeasure μ =
      (∃ (m : ℕ) (_ : NeZero m) (x : Fin m → EuclideanVec d) (q : Fin m → ℚ),
        (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ μ = finiteProbMeasure x (fun i ↦ (q i : ℝ))) := by
  rw [IsRationalDiscreteProbMeasure]

@[simp]
theorem isRationalDiscreteProbMeasure_iff {d : ℕ} (μ : Measure (EuclideanVec d)) :
    IsRationalDiscreteProbMeasure μ ↔
      ∃ (m : ℕ) (_ : NeZero m) (x : Fin m → EuclideanVec d) (q : Fin m → ℚ),
        (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ μ = finiteProbMeasure x (fun i ↦ (q i : ℝ)) := by
  rw [IsRationalDiscreteProbMeasure]

/-- Every rational-weight discrete probability measure is a finite discrete probability measure. -/
theorem IsRationalDiscreteProbMeasure.isFiniteDiscreteProbMeasure {d : ℕ}
    {μ : Measure (EuclideanVec d)} (hμ : IsRationalDiscreteProbMeasure μ) :
    IsFiniteDiscreteProbMeasure μ := by
  obtain ⟨m, _, x, q, hq0, hq1, rfl⟩ := hμ
  have hw : IsWeightVec (fun i : Fin m ↦ (q i : ℝ)) := by
    refine ⟨fun i ↦ Rat.cast_nonneg.2 (hq0 i), ?_⟩
    rw [← Rat.cast_sum, hq1, Rat.cast_one]
  exact isFiniteDiscreteProbMeasure_finiteProbMeasure x hw

/-- Every uniform $N$-particle probability measure ($N \ge 1$) has rational weights. -/
theorem isRationalDiscreteProbMeasure_uniformProbMeasure {d N : ℕ} [NeZero N]
    (x : Fin N → EuclideanVec d) :
    IsRationalDiscreteProbMeasure (uniformProbMeasure x) := by
  have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  refine ⟨N, inferInstance, x, fun _ ↦ (N : ℚ)⁻¹, fun _ ↦ by positivity, ?_, ?_⟩
  · simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hN_ne]
  · rw [uniformProbMeasure_def, Fintype.card_fin]
    congr 1
    funext _
    simp

/-- Clearing denominators rewrites any rational-weight discrete probability measure $\mu$ on
$\mathbb{R}^d$ as a uniform discrete measure $\frac{1}{D}\sum_{k=1}^D \delta_{x'_k}$ allowing
repeated particles. -/
theorem IsRationalDiscreteProbMeasure.exists_uniformProbMeasure {d : ℕ}
    {μ : Measure (EuclideanVec d)} (hμ : IsRationalDiscreteProbMeasure μ) :
    ∃ (n : ℕ) (_ : NeZero n) (x' : Fin n → EuclideanVec d), μ = uniformProbMeasure x' := by
  obtain ⟨m, _, x, q, hq0, hq1, rfl⟩ := hμ
  let D : ℕ := Finset.univ.lcm fun i : Fin m ↦ (q i).den
  have hD_ne : D ≠ 0 := by
    intro hD0
    rcases Finset.lcm_eq_zero_iff.1 hD0 with ⟨i, _, hi⟩
    exact (q i).den_nz hi
  have hD : NeZero D := ⟨hD_ne⟩
  let r : Fin m → ℕ := fun i ↦ (q i).num.toNat * (D / (q i).den)
  have hr_eq : ∀ i : Fin m, (r i : ℚ) = q i * (D : ℚ) := fun i ↦ by
    have hdvd : (q i).den ∣ D := Finset.dvd_lcm (Finset.mem_univ i)
    have hden_ne : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (q i).den_nz
    have hnum_nonneg : 0 ≤ (q i).num := Rat.num_nonneg.2 (hq0 i)
    have htoNat : ((q i).num.toNat : ℚ) = ((q i).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
    have hmul_nat : r i * (q i).den = (q i).num.toNat * D := by
      dsimp only [r]
      rw [mul_assoc, Nat.div_mul_cancel hdvd]
    have hmul_rat : (r i : ℚ) * ((q i).den : ℚ) = ((q i).num : ℚ) * (D : ℚ) := by
      rw [← Nat.cast_mul, hmul_nat, Nat.cast_mul, htoNat]
    calc (r i : ℚ)
        = (r i : ℚ) * ((q i).den : ℚ) / ((q i).den : ℚ) := by
            rw [mul_div_cancel_right₀ _ hden_ne]
      _ = ((q i).num : ℚ) / ((q i).den : ℚ) * (D : ℚ) := by
            rw [hmul_rat, mul_div_right_comm]
      _ = q i * (D : ℚ) := by rw [Rat.num_div_den]
  have hr_sum : ∑ i : Fin m, r i = D := by
    apply Nat.cast_injective (R := ℚ)
    rw [Nat.cast_sum]
    simp_rw [hr_eq]
    rw [← Finset.sum_mul, hq1, one_mul]
  let I := Σ i : Fin m, Fin (r i)
  have hcard : Fintype.card I = D := by
    rw [Fintype.card_sigma]
    simpa using hr_sum
  let e : I ≃ Fin D := Fintype.equivFinOfCardEq hcard
  let x' : Fin D → EuclideanVec d := fun k ↦ x (e.symm k).1
  refine ⟨D, hD, x', ?_⟩
  ext B hB
  rw [finiteProbMeasure_apply _ _ hB, uniformProbMeasure_def, finiteProbMeasure_apply _ _ hB,
    Fintype.card_fin,
    ← e.sum_comp (fun k : Fin D ↦ ENNReal.ofReal (D : ℝ)⁻¹ * B.indicator 1 (x' k))]
  dsimp only [x']
  simp_rw [Equiv.symm_apply_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have hq_real : (q i : ℝ) = (r i : ℝ) * (D : ℝ)⁻¹ := by
    have hD_real_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD_ne
    have hcast := congrArg (Rat.cast (K := ℝ)) (hr_eq i)
    simp only [Rat.cast_natCast, Rat.cast_mul] at hcast
    calc (q i : ℝ) = (q i : ℝ) * (D : ℝ) * (D : ℝ)⁻¹ := by rw [mul_inv_cancel_right₀ hD_real_ne]
      _ = (r i : ℝ) * (D : ℝ)⁻¹ := by rw [← hcast]
  rw [hq_real, ENNReal.ofReal_mul (Nat.cast_nonneg (r i)), ENNReal.ofReal_natCast]

private lemma uniformProbMeasure_replicate_dvd {d n N : ℕ} [NeZero N]
    (hdvd : n ∣ N) (x : Fin n → EuclideanVec d) :
    ∃ x' : Fin N → EuclideanVec d, uniformProbMeasure x = uniformProbMeasure x' := by
  let k := N / n
  have hnk : n * k = N := Nat.mul_div_cancel' hdvd
  have hk_ne : k ≠ 0 := fun hk0 ↦ NeZero.ne N (by rw [← hnk, hk0, mul_zero])
  let e : Fin n × Fin k ≃ Fin N := finProdFinEquiv.trans (finCongr hnk)
  refine ⟨fun l ↦ x (e.symm l).1, ?_⟩
  ext B hB
  rw [uniformProbMeasure_def, uniformProbMeasure_def, finiteProbMeasure_apply _ _ hB,
    finiteProbMeasure_apply _ _ hB, Fintype.card_fin, Fintype.card_fin,
    ← e.sum_comp (fun l : Fin N ↦ ENNReal.ofReal (N : ℝ)⁻¹ * B.indicator 1 (x (e.symm l).1))]
  simp_rw [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have hk_real : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk_ne
  have hfrac : (n : ℝ)⁻¹ = (k : ℝ) * (N : ℝ)⁻¹ := by
    rw [← hnk, Nat.cast_mul, mul_inv, ← mul_assoc, mul_comm (k : ℝ),
      mul_assoc, mul_inv_cancel₀ hk_real, mul_one]
  rw [hfrac, ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]

/-- Common-denominator uniform replication for three rational-weight discrete probability measures:
any three rational-weight discrete probability measures on $\mathbb{R}^d$ can be realized
simultaneously as uniform $N$-particle measures for a common $N \ge 1$. -/
theorem exists_common_uniformProbMeasure_triple {d : ℕ}
    {μ₁ μ₂ μ₃ : Measure (EuclideanVec d)}
    (h₁ : IsRationalDiscreteProbMeasure μ₁)
    (h₂ : IsRationalDiscreteProbMeasure μ₂)
    (h₃ : IsRationalDiscreteProbMeasure μ₃) :
    ∃ (N : ℕ) (_ : NeZero N) (x y z : Fin N → EuclideanVec d),
      μ₁ = uniformProbMeasure x ∧ μ₂ = uniformProbMeasure y ∧ μ₃ = uniformProbMeasure z := by
  obtain ⟨n₁, _, x₁, rfl⟩ := h₁.exists_uniformProbMeasure
  obtain ⟨n₂, _, y₁, rfl⟩ := h₂.exists_uniformProbMeasure
  obtain ⟨n₃, _, z₁, rfl⟩ := h₃.exists_uniformProbMeasure
  let N := Nat.lcm (Nat.lcm n₁ n₂) n₃
  have hN : NeZero N :=
    ⟨Nat.lcm_ne_zero (Nat.lcm_ne_zero (NeZero.ne n₁) (NeZero.ne n₂)) (NeZero.ne n₃)⟩
  obtain ⟨x, hx⟩ := uniformProbMeasure_replicate_dvd (N := N)
    ((Nat.dvd_lcm_left n₁ n₂).trans (Nat.dvd_lcm_left _ n₃)) x₁
  obtain ⟨y, hy⟩ := uniformProbMeasure_replicate_dvd (N := N)
    ((Nat.dvd_lcm_right n₁ n₂).trans (Nat.dvd_lcm_left _ n₃)) y₁
  obtain ⟨z, hz⟩ := uniformProbMeasure_replicate_dvd (N := N) (Nat.dvd_lcm_right _ n₃) z₁
  exact ⟨N, hN, x, y, z, hx, hy, hz⟩

/-! ### 3. Permutation chambers and rational-weight metric space -/

/-- Joint sorting-permutation chamber $\{\theta \in \mathbb{S}^{d-1} : \zeta_\theta = \zeta,\
\tau_\theta = \tau,\ \xi_\theta = \xi\}$ for three $N$-particle tuples. -/
def sortChamber {d N : ℕ} (x y z : Fin N → EuclideanVec d)
    (ζ τ ξ : Equiv.Perm (Fin N)) : Set (UnitSphere d) :=
  {θ | sortPerm θ x = ζ ∧ sortPerm θ y = τ ∧ sortPerm θ z = ξ}

theorem sortChamber_def {d N : ℕ} (x y z : Fin N → EuclideanVec d)
    (ζ τ ξ : Equiv.Perm (Fin N)) :
    sortChamber x y z ζ τ ξ =
      {θ | sortPerm θ x = ζ ∧ sortPerm θ y = τ ∧ sortPerm θ z = ξ} := by
  rw [sortChamber]

/-- Chamber probability $\mathbf{q}(\zeta, \tau, \xi) = \sigma(\{\theta : (\zeta_\theta,
\tau_\theta, \xi_\theta) = (\zeta, \tau, \xi)\})$. -/
def sortChamberProb {d N : ℕ} (σ : Measure (UnitSphere d))
    (x y z : Fin N → EuclideanVec d) (ζ τ ξ : Equiv.Perm (Fin N)) : ℝ :=
  σ.real (sortChamber x y z ζ τ ξ)

theorem sortChamberProb_def {d N : ℕ} (σ : Measure (UnitSphere d))
    (x y z : Fin N → EuclideanVec d) (ζ τ ξ : Equiv.Perm (Fin N)) :
    sortChamberProb σ x y z ζ τ ξ = σ.real (sortChamber x y z ζ τ ξ) := by
  rw [sortChamberProb]

theorem sortChamberProb_nonneg {d N : ℕ} (σ : Measure (UnitSphere d))
    (x y z : Fin N → EuclideanVec d) (ζ τ ξ : Equiv.Perm (Fin N)) :
    0 ≤ sortChamberProb σ x y z ζ τ ξ :=
  measureReal_nonneg

/-- Every joint sorting-permutation chamber is a Borel-measurable subset of $\mathbb{S}^{d-1}$. -/
theorem measurableSet_sortChamber {d N : ℕ} (x y z : Fin N → EuclideanVec d)
    (ζ τ ξ : Equiv.Perm (Fin N)) :
    MeasurableSet (sortChamber x y z ζ τ ξ) := by
  have heq : sortChamber x y z ζ τ ξ =
      {θ | sortPerm θ x = ζ} ∩ ({θ | sortPerm θ y = τ} ∩ {θ | sortPerm θ z = ξ}) := by
    ext θ; simp [sortChamber]
  rw [heq]
  exact (measurableSet_sortPerm_eq x ζ).inter
    ((measurableSet_sortPerm_eq y τ).inter (measurableSet_sortPerm_eq z ξ))

theorem pairwiseDisjoint_sortChamber {d N : ℕ} (x y z : Fin N → EuclideanVec d) :
    Pairwise (fun u v : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) × Equiv.Perm (Fin N) ↦
      Disjoint (sortChamber x y z u.1 u.2.1 u.2.2) (sortChamber x y z v.1 v.2.1 v.2.2)) := by
  intro ⟨ζ₁, τ₁, ξ₁⟩ ⟨ζ₂, τ₂, ξ₂⟩ hne
  refine Set.disjoint_left.2 fun θ h₁ h₂ ↦ hne ?_
  rw [sortChamber, Set.mem_ofPred_eq] at h₁ h₂
  exact Prod.ext (h₁.1.symm.trans h₂.1)
    (Prod.ext (h₁.2.1.symm.trans h₂.2.1) (h₁.2.2.symm.trans h₂.2.2))

theorem iUnion_sortChamber {d N : ℕ} (x y z : Fin N → EuclideanVec d) :
    (⋃ (u : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) × Equiv.Perm (Fin N)),
      sortChamber x y z u.1 u.2.1 u.2.2) = univ := by
  ext θ
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨(sortPerm θ x, sortPerm θ y, sortPerm θ z), rfl, rfl, rfl⟩

/-- When $\sigma \in \mathcal{P}(\mathbb{S}^{d-1})$, the chamber probability tensor $\mathbf{q}$
on $\mathbf{S}_N^3$ is a probability weight vector. -/
theorem isWeightVec_sortChamberProb {d N : ℕ} (σ : Measure (UnitSphere d))
    [IsProbabilityMeasure σ] (x y z : Fin N → EuclideanVec d) :
    IsWeightVec (fun u : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) × Equiv.Perm (Fin N) ↦
      sortChamberProb σ x y z u.1 u.2.1 u.2.2) := by
  refine ⟨fun u ↦ sortChamberProb_nonneg σ x y z u.1 u.2.1 u.2.2, ?_⟩
  simp only [sortChamberProb_def]
  rw [← measureReal_biUnion_finset
    (fun u _ v _ huv ↦ pairwiseDisjoint_sortChamber x y z huv)
    (fun u _ ↦ measurableSet_sortChamber x y z u.1 u.2.1 u.2.2)]
  have hcov : (⋃ u ∈ (Finset.univ : Finset
      (Equiv.Perm (Fin N) × Equiv.Perm (Fin N) × Equiv.Perm (Fin N))),
      sortChamber x y z u.1 u.2.1 u.2.2) = univ := by
    simpa using iUnion_sortChamber x y z
  rw [hcov]
  simp

/-- Permutation-chamber sum representation of $\mathcal{D}_p(\mu^1, \mu^2)^p$ for uniform
$N$-particle measures ($N \ge 1$, $p > 0$, $\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$):
$$\mathcal{D}_p(\mu^1, \mu^2)^p = \sum_{\zeta, \tau, \xi \in \mathbf{S}_N}
\frac{\mathbf{q}(\zeta, \tau, \xi)}{N} \sum_{i=1}^N \|x_{\zeta^{-1}(i)} - y_{\tau^{-1}(i)}\|^p.$$ -/
theorem estDist_rpow_uniformProbMeasure_eq_sum_sortChamber {d N : ℕ} [NeZero N]
    {p : ℝ} (hp : 0 < p) {σ : Measure (UnitSphere d)} [IsProbabilityMeasure σ]
    (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d))
    (x y z : Fin N → EuclideanVec d) :
    estDist p σ (uniformProbMeasure x) (uniformProbMeasure y) ^ p =
      ∑ ζ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N), ∑ ξ : Equiv.Perm (Fin N),
        sortChamberProb σ x y z ζ τ ξ / (N : ℝ) *
          ∑ i : Fin N, ‖x (ζ.symm i) - y (τ.symm i)‖ ^ p := by
  let P := Equiv.Perm (Fin N) × Equiv.Perm (Fin N) × Equiv.Perm (Fin N)
  let val : P → ℝ := fun u ↦
    (N : ℝ)⁻¹ * ∑ i : Fin N, ‖x (u.1.symm i) - y (u.2.1.symm i)‖ ^ p
  rw [estDist_rpow_uniformProbMeasure_eq hp hσ x y]
  have hpt : ∀ θ : UnitSphere d,
      (N : ℝ)⁻¹ * (∑ i : Fin N, ‖x i - y ((sortPerm θ y).symm (sortPerm θ x i))‖ ^ p) =
        ∑ u : P, (sortChamber x y z u.1 u.2.1 u.2.2).indicator (fun _ ↦ val u) θ := by
    intro θ
    have hreindex : (∑ i : Fin N, ‖x i - y ((sortPerm θ y).symm (sortPerm θ x i))‖ ^ p) =
        ∑ k : Fin N, ‖x ((sortPerm θ x).symm k) - y ((sortPerm θ y).symm k)‖ ^ p := by
      rw [← Equiv.sum_comp (sortPerm θ x).symm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Equiv.apply_symm_apply]
    rw [hreindex]
    let u₀ : P := (sortPerm θ x, sortPerm θ y, sortPerm θ z)
    rw [Finset.sum_eq_single u₀]
    · have hmem : θ ∈ sortChamber x y z u₀.1 u₀.2.1 u₀.2.2 := ⟨rfl, rfl, rfl⟩
      rw [indicator_of_mem hmem]
    · intro u _ hne
      have hnot : θ ∉ sortChamber x y z u.1 u.2.1 u.2.2 := by
        rintro ⟨h₁, h₂, h₃⟩
        exact hne (Prod.ext h₁.symm (Prod.ext h₂.symm h₃.symm))
      rw [indicator_of_notMem hnot]
    · intro h
      exact False.elim (h (Finset.mem_univ u₀))
  simp_rw [hpt]
  rw [integral_finsetSum _ fun u _ ↦
    (integrable_const (val u)).indicator (measurableSet_sortChamber x y z u.1 u.2.1 u.2.2)]
  have hinter : ∀ u : P,
      ∫ θ, (sortChamber x y z u.1 u.2.1 u.2.2).indicator (fun _ ↦ val u) θ ∂σ =
        sortChamberProb σ x y z u.1 u.2.1 u.2.2 / (N : ℝ) *
          ∑ i : Fin N, ‖x (u.1.symm i) - y (u.2.1.symm i)‖ ^ p := fun u ↦ by
    rw [integral_indicator_const _ (measurableSet_sortChamber x y z u.1 u.2.1 u.2.2),
      smul_eq_mul, ← sortChamberProb_def]
    dsimp only [val]
    ring
  simp_rw [hinter]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  rw [Fintype.sum_prod_type]

private lemma sum_perm_triple {N : ℕ}
    (f : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) × Equiv.Perm (Fin N) → ℝ) :
    (∑ u, f u) = ∑ ζ, ∑ τ, ∑ ξ, f (ζ, τ, ξ) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

/-- Cyclic `(y, z)` permutation-chamber sum representation for uniform $N$-particle measures. -/
theorem estDist_rpow_uniformProbMeasure_eq_sum_sortChamber_yz {d N : ℕ} [NeZero N]
    {p : ℝ} (hp : 0 < p) {σ : Measure (UnitSphere d)} [IsProbabilityMeasure σ]
    (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d))
    (x y z : Fin N → EuclideanVec d) :
    estDist p σ (uniformProbMeasure y) (uniformProbMeasure z) ^ p =
      ∑ ζ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N), ∑ ξ : Equiv.Perm (Fin N),
        sortChamberProb σ x y z ζ τ ξ / (N : ℝ) *
          ∑ i : Fin N, ‖y (τ.symm i) - z (ξ.symm i)‖ ^ p := by
  let P := Equiv.Perm (Fin N) × Equiv.Perm (Fin N) × Equiv.Perm (Fin N)
  let cyc : P ≃ P :=
    { toFun := fun u ↦ (u.2.1, u.2.2, u.1)
      invFun := fun u ↦ (u.2.2, u.1, u.2.1)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [estDist_rpow_uniformProbMeasure_eq_sum_sortChamber hp hσ y z x,
    ← sum_perm_triple (fun u : P ↦ sortChamberProb σ y z x u.1 u.2.1 u.2.2 / (N : ℝ) *
      ∑ i : Fin N, ‖y (u.1.symm i) - z (u.2.1.symm i)‖ ^ p),
    ← sum_perm_triple (fun u : P ↦ sortChamberProb σ x y z u.1 u.2.1 u.2.2 / (N : ℝ) *
      ∑ i : Fin N, ‖y (u.2.1.symm i) - z (u.2.2.symm i)‖ ^ p),
    ← cyc.sum_comp]
  refine Finset.sum_congr rfl fun ⟨ζ, τ, ξ⟩ _ ↦ ?_
  simp only [cyc, Equiv.coe_fn_mk]
  have hch : sortChamber y z x τ ξ ζ = sortChamber x y z ζ τ ξ := by
    ext θ; simp only [sortChamber, Set.mem_ofPred_eq]; tauto
  rw [sortChamberProb_def, sortChamberProb_def, hch]

/-- Cyclic `(z, x)` permutation-chamber sum representation for uniform $N$-particle measures. -/
theorem estDist_rpow_uniformProbMeasure_eq_sum_sortChamber_zx {d N : ℕ} [NeZero N]
    {p : ℝ} (hp : 0 < p) {σ : Measure (UnitSphere d)} [IsProbabilityMeasure σ]
    (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d))
    (x y z : Fin N → EuclideanVec d) :
    estDist p σ (uniformProbMeasure z) (uniformProbMeasure x) ^ p =
      ∑ ζ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N), ∑ ξ : Equiv.Perm (Fin N),
        sortChamberProb σ x y z ζ τ ξ / (N : ℝ) *
          ∑ i : Fin N, ‖z (ξ.symm i) - x (ζ.symm i)‖ ^ p := by
  let P := Equiv.Perm (Fin N) × Equiv.Perm (Fin N) × Equiv.Perm (Fin N)
  let cyc : P ≃ P :=
    { toFun := fun u ↦ (u.2.2, u.1, u.2.1)
      invFun := fun u ↦ (u.2.1, u.2.2, u.1)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [estDist_rpow_uniformProbMeasure_eq_sum_sortChamber hp hσ z x y,
    ← sum_perm_triple (fun u : P ↦ sortChamberProb σ z x y u.1 u.2.1 u.2.2 / (N : ℝ) *
      ∑ i : Fin N, ‖z (u.1.symm i) - x (u.2.1.symm i)‖ ^ p),
    ← sum_perm_triple (fun u : P ↦ sortChamberProb σ x y z u.1 u.2.1 u.2.2 / (N : ℝ) *
      ∑ i : Fin N, ‖z (u.2.2.symm i) - x (u.1.symm i)‖ ^ p),
    ← cyc.sum_comp]
  refine Finset.sum_congr rfl fun ⟨ζ, τ, ξ⟩ _ ↦ ?_
  simp only [cyc, Equiv.coe_fn_mk]
  have hch : sortChamber z x y ξ ζ τ = sortChamber x y z ζ τ ξ := by
    ext θ; simp only [sortChamber, Set.mem_ofPred_eq]; tauto
  rw [sortChamberProb_def, sortChamberProb_def, hch]

/-- Triangle inequality for `estDist p σ` on uniform $N$-particle probability measures when
$1 \le p < \infty$ and $\sigma \in \mathcal{P}(\mathbb{S}^{d-1})$ satisfies
$\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$. -/
theorem estDist_triangle_uniformProbMeasure {d N : ℕ} [NeZero N] {p : ℝ} (hp : 1 ≤ p)
    {σ : Measure (UnitSphere d)} [IsProbabilityMeasure σ]
    (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d))
    (x y z : Fin N → EuclideanVec d) :
    estDist p σ (uniformProbMeasure x) (uniformProbMeasure z) ≤
      estDist p σ (uniformProbMeasure x) (uniformProbMeasure y) +
        estDist p σ (uniformProbMeasure y) (uniformProbMeasure z) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let Ω := (Equiv.Perm (Fin N) × Equiv.Perm (Fin N) × Equiv.Perm (Fin N)) × Fin N
  let w : Ω → ℝ := fun ω ↦
    sortChamberProb σ x y z ω.1.1 ω.1.2.1 ω.1.2.2 / (N : ℝ)
  have hw0 : ∀ ω : Ω, 0 ≤ w ω := fun ω ↦
    div_nonneg (sortChamberProb_nonneg σ x y z ω.1.1 ω.1.2.1 ω.1.2.2) (Nat.cast_nonneg N)
  let f : Ω → ℝ := fun ω ↦ w ω ^ (1 / p) * ‖x (ω.1.1.symm ω.2) - y (ω.1.2.1.symm ω.2)‖
  let g : Ω → ℝ := fun ω ↦ w ω ^ (1 / p) * ‖y (ω.1.2.1.symm ω.2) - z (ω.1.2.2.symm ω.2)‖
  let h : Ω → ℝ := fun ω ↦ w ω ^ (1 / p) * ‖x (ω.1.1.symm ω.2) - z (ω.1.2.2.symm ω.2)‖
  have hf0 : ∀ ω ∈ (Finset.univ : Finset Ω), 0 ≤ f ω := fun ω _ ↦
    mul_nonneg (Real.rpow_nonneg (hw0 ω) _) (norm_nonneg _)
  have hg0 : ∀ ω ∈ (Finset.univ : Finset Ω), 0 ≤ g ω := fun ω _ ↦
    mul_nonneg (Real.rpow_nonneg (hw0 ω) _) (norm_nonneg _)
  have hrpow_term : ∀ (ω : Ω) (u v : EuclideanVec d),
      (w ω ^ (1 / p) * ‖u - v‖) ^ p = w ω * ‖u - v‖ ^ p := fun ω u v ↦ by
    rw [Real.mul_rpow (Real.rpow_nonneg (hw0 ω) _) (norm_nonneg _),
      ← Real.rpow_mul (hw0 ω), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hsum_xy : ∑ ω : Ω, f ω ^ p =
      estDist p σ (uniformProbMeasure x) (uniformProbMeasure y) ^ p := by
    simp_rw [f, hrpow_term]
    rw [estDist_rpow_uniformProbMeasure_eq_sum_sortChamber hp0 hσ x y z, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum, w]
  have hsum_yz : ∑ ω : Ω, g ω ^ p =
      estDist p σ (uniformProbMeasure y) (uniformProbMeasure z) ^ p := by
    simp_rw [g, hrpow_term]
    rw [estDist_rpow_uniformProbMeasure_eq_sum_sortChamber_yz hp0 hσ x y z, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum, w]
  have hsum_xz : ∑ ω : Ω, h ω ^ p =
      estDist p σ (uniformProbMeasure x) (uniformProbMeasure z) ^ p := by
    simp_rw [h, hrpow_term, norm_sub_rev (x _) (z _)]
    rw [estDist_comm p σ (uniformProbMeasure x) (uniformProbMeasure z),
      estDist_rpow_uniformProbMeasure_eq_sum_sortChamber_zx hp0 hσ x y z, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum, w]
  have hlhs : (∑ ω : Ω, h ω ^ p) ^ (1 / p) =
      estDist p σ (uniformProbMeasure x) (uniformProbMeasure z) := by
    rw [hsum_xz, ← Real.rpow_mul (estDist_nonneg _ _ _ _), mul_one_div_cancel hp0.ne',
      Real.rpow_one]
  have hrhs₁ : (∑ ω : Ω, f ω ^ p) ^ (1 / p) =
      estDist p σ (uniformProbMeasure x) (uniformProbMeasure y) := by
    rw [hsum_xy, ← Real.rpow_mul (estDist_nonneg _ _ _ _), mul_one_div_cancel hp0.ne',
      Real.rpow_one]
  have hrhs₂ : (∑ ω : Ω, g ω ^ p) ^ (1 / p) =
      estDist p σ (uniformProbMeasure y) (uniformProbMeasure z) := by
    rw [hsum_yz, ← Real.rpow_mul (estDist_nonneg _ _ _ _), mul_one_div_cancel hp0.ne',
      Real.rpow_one]
  have hmono : (∑ ω : Ω, h ω ^ p) ^ (1 / p) ≤ (∑ ω : Ω, (f ω + g ω) ^ p) ^ (1 / p) := by
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun ω _ ↦
      Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (hw0 ω) _) (norm_nonneg _)) p) ?_
      (one_div_nonneg.2 hp0.le)
    refine Finset.sum_le_sum fun ω _ ↦ Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg (hw0 ω) _) (norm_nonneg _)) ?_ hp0.le
    dsimp only [f, g, h]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hw0 ω) _)
    simpa only [dist_eq_norm] using dist_triangle
      (x (ω.1.1.symm ω.2)) (y (ω.1.2.1.symm ω.2)) (z (ω.1.2.2.symm ω.2))
  calc estDist p σ (uniformProbMeasure x) (uniformProbMeasure z)
      = (∑ ω : Ω, h ω ^ p) ^ (1 / p) := hlhs.symm
    _ ≤ (∑ ω : Ω, (f ω + g ω) ^ p) ^ (1 / p) := hmono
    _ ≤ (∑ ω : Ω, f ω ^ p) ^ (1 / p) + (∑ ω : Ω, g ω ^ p) ^ (1 / p) :=
        Real.Lp_add_le_of_nonneg Finset.univ hp hf0 hg0
    _ = estDist p σ (uniformProbMeasure x) (uniformProbMeasure y) +
          estDist p σ (uniformProbMeasure y) (uniformProbMeasure z) := by
        rw [hrhs₁, hrhs₂]

/-- For $1 \le p < \infty$ and $\sigma \in \mathcal{P}(\mathbb{S}^{d-1})$ with
$\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$, `estDist p σ` satisfies the triangle inequality on
rational-weight discrete probability measures on $\mathbb{R}^d$. -/
theorem estDist_triangle_of_isRationalDiscreteProbMeasure {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {σ : Measure (UnitSphere d)} [IsProbabilityMeasure σ]
    (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d))
    {μ₁ μ₂ μ₃ : Measure (EuclideanVec d)}
    (h₁ : IsRationalDiscreteProbMeasure μ₁)
    (h₂ : IsRationalDiscreteProbMeasure μ₂)
    (h₃ : IsRationalDiscreteProbMeasure μ₃) :
    estDist p σ μ₁ μ₃ ≤ estDist p σ μ₁ μ₂ + estDist p σ μ₂ μ₃ := by
  obtain ⟨N, _, x, y, z, rfl, rfl, rfl⟩ := exists_common_uniformProbMeasure_triple h₁ h₂ h₃
  exact estDist_triangle_uniformProbMeasure hp hσ x y z

/-- `estDist p σ` equips the subtype of rational-weight discrete probability measures on
$\mathbb{R}^d$ with a `MetricSpace` structure whenever $1 \le p < \infty$ and
$\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$ is a probability measure on $\mathbb{S}^{d-1}$. -/
@[instance_reducible]
def rationalDiscreteMetricSpace {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (σ : Measure (UnitSphere d)) [IsProbabilityMeasure σ]
    (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d)) :
    MetricSpace {μ : Measure (EuclideanVec d) // IsRationalDiscreteProbMeasure μ} where
  dist μ₁ μ₂ := estDist p σ μ₁.1 μ₂.1
  dist_self μ := estDist_self_of_absolutelyContinuous (zero_lt_one.trans_le hp) hσ
    μ.2.isFiniteDiscreteProbMeasure.isDiscreteProbMeasure
  dist_comm μ₁ μ₂ := estDist_comm p σ μ₁.1 μ₂.1
  dist_triangle μ₁ μ₂ μ₃ := estDist_triangle_of_isRationalDiscreteProbMeasure hp hσ μ₁.2 μ₂.2 μ₃.2
  eq_of_dist_eq_zero {μ₁ μ₂} h0 := Subtype.ext <|
    (estDist_eq_zero_iff (zero_lt_one.trans_le hp) hσ
      μ₁.2.isFiniteDiscreteProbMeasure.isDiscreteProbMeasure
      μ₂.2.isFiniteDiscreteProbMeasure.isDiscreteProbMeasure
      (μ₁.2.isFiniteDiscreteProbMeasure.hasFiniteMoment _)
      (μ₂.2.isFiniteDiscreteProbMeasure.hasFiniteMoment _)).1 h0

@[simp]
theorem rationalDiscreteMetricSpace_dist {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (σ : Measure (UnitSphere d)) [IsProbabilityMeasure σ]
    (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d))
    (μ₁ μ₂ : {μ : Measure (EuclideanVec d) // IsRationalDiscreteProbMeasure μ}) :
    (rationalDiscreteMetricSpace hp σ hσ).dist μ₁ μ₂ = estDist p σ μ₁.1 μ₂.1 := by
  unfold rationalDiscreteMetricSpace
  rfl

/-- For $d \ge 1$ and $1 \le p < \infty$, `estDist p (uniformSphereMeasure (EuclideanVec d))`
equips rational-weight discrete probability measures on $\mathbb{R}^d$ with a `MetricSpace`
structure. -/
@[instance_reducible]
def rationalDiscreteUniformMetricSpace {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 ≤ p) :
    MetricSpace {μ : Measure (EuclideanVec d) // IsRationalDiscreteProbMeasure μ} :=
  have := nontrivial_euclideanVec (d := d)
  rationalDiscreteMetricSpace hp
    (TauCeti.Probability.uniformSphereMeasure (EuclideanVec d))
    Measure.AbsolutelyContinuous.rfl

end Papers.arxiv_2410_12176
