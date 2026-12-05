module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart, "A min-max random game on a graph that is not a
tree", arXiv:2409.02660v1, https://arxiv.org/abs/2409.02660v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2409_02660.ColumnDynamics
public import PaperLib.Probability.Percolation.BernoulliProduct

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Domains of Attraction for the Alternating Column-Law Maps

Formalizes the fixed points and domains of attraction $\mathcal{D}_0, \widehat{\mathcal{D}}_0$
from Section 2.7 of Cardona-Tobón–Sturm–Swart (`arXiv:2409.02660`):

1. **Fixed points and Bernoulli column laws** (`diracZero`, `diracOne`, `prodCol`,
   `continuous_prodCol`): weak continuity of $p \mapsto \pi_p$ on $[0, 1]$ and stationarity.
2. **Domains of attraction** (`domainZero`, `domainHatZero`, `isOpen_domainZero`,
   `isOpen_domainHatZero`, `mixZero`, `colMapF_iterate_mixZero`, `colMapFHat_iterate_mixZero`,
   `dense_domainZero`, `dense_domainHatZero`, Proposition `P:domain`): $\mathcal{D}_0$ and
   $\widehat{\mathcal{D}}_0$ are open dense subsets of $\mathcal{S}$.

## Main declarations

- `Papers.arxiv_2409_02660.diracZero`, `Papers.arxiv_2409_02660.diracOne`,
  `Papers.arxiv_2409_02660.prodCol`, `Papers.arxiv_2409_02660.continuous_prodCol`
- `Papers.arxiv_2409_02660.domainZero`, `Papers.arxiv_2409_02660.domainHatZero`,
  `Papers.arxiv_2409_02660.mem_domainZero_iff_exists_meanCol_lt`,
  `Papers.arxiv_2409_02660.mem_domainHatZero_iff_exists_meanCol_lt`
- `Papers.arxiv_2409_02660.isOpen_domainZero`, `Papers.arxiv_2409_02660.isOpen_domainHatZero`
- `Papers.arxiv_2409_02660.mixZero`, `Papers.arxiv_2409_02660.colMapF_iterate_mixZero`,
  `Papers.arxiv_2409_02660.colMapFHat_iterate_mixZero`
- `Papers.arxiv_2409_02660.dense_domainZero`, `Papers.arxiv_2409_02660.dense_domainHatZero`
  (Proposition `P:domain`)

## Source correspondence

- `minmax.tex` §2.7.

## Formalization Notes

- In the proof of Proposition `P:domain` (`minmax.tex` L1449–1451), the display writes
  $r^{n+1}\widehat{\mathcal{F}}(\mu) + (1 - r^{n+1})\pi_0$ instead of
  $r^{2^n}\mathcal{F}^n(\mu) + (1 - r^{2^n})\pi_0$, and the final sentence states density in
  $\mathcal{M}$ rather than $\mathcal{S}$. Here we prove the exact iterate identity with exponent
  $2^n$ (`colMapF_iterate_mixZero`) and density in $\mathcal{S}$ (`dense_domainZero`,
  `dense_domainHatZero`); the counterexample $\delta_{(1,0,0,\dots)} \in \mathcal{M} \setminus
  \mathcal{S}$ is formalized in `ThresholdCore` and documented in `README.md#formalization-notes`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2409_02660

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-! ### Fixed Points and Proposition `P:domain`: Domains of Attraction -/

section DomainOfAttraction

/-- Point mass $\delta_{\underline{0}}$ on the all-false column sequence. -/
def diracZero : ProbabilityMeasure (ℕ → Bool) :=
  ⟨Measure.dirac (fun _ ↦ false), Measure.dirac.isProbabilityMeasure⟩

/-- Point mass $\delta_{\underline{1}}$ on the all-true column sequence. -/
def diracOne : ProbabilityMeasure (ℕ → Bool) :=
  ⟨Measure.dirac (fun _ ↦ true), Measure.dirac.isProbabilityMeasure⟩

/-- Product Bernoulli measure $\pi_p$ on $\{0, 1\}^{\mathbb{N}}$ for $p \in [0, 1]$. -/
def prodCol (p : unitInterval) : ProbabilityMeasure (ℕ → Bool) :=
  ⟨bernoulliHomMeasure ℕ p, inferInstance⟩

lemma diracZero_def :
    diracZero = ⟨Measure.dirac (fun _ ↦ false), Measure.dirac.isProbabilityMeasure⟩ := rfl

lemma diracOne_def :
    diracOne = ⟨Measure.dirac (fun _ ↦ true), Measure.dirac.isProbabilityMeasure⟩ := rfl

lemma prodCol_def (p : unitInterval) :
    prodCol p = ⟨bernoulliHomMeasure ℕ p, inferInstance⟩ := rfl

lemma prodCol_zero_eq_diracZero : prodCol 0 = diracZero := by
  apply Subtype.ext
  simp [prodCol_def, diracZero_def]

lemma prodCol_one_eq_diracOne : prodCol 1 = diracOne := by
  apply Subtype.ext
  simp [prodCol_def, diracOne_def]

lemma diracZero_mem_stationaryMeasures : diracZero ∈ stationaryMeasures := by
  rw [mem_stationaryMeasures_iff, ← ProbabilityMeasure.toMeasure_injective.eq_iff]
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [diracZero_def, ProbabilityMeasure.coe_mk, Measure.map_dirac' measurable_shiftCol]
  rfl

lemma diracOne_mem_stationaryMeasures : diracOne ∈ stationaryMeasures := by
  rw [mem_stationaryMeasures_iff, ← ProbabilityMeasure.toMeasure_injective.eq_iff]
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [diracOne_def, ProbabilityMeasure.coe_mk, Measure.map_dirac' measurable_shiftCol]
  rfl

theorem prodCol_mem_stationaryMeasures (p : unitInterval) : prodCol p ∈ stationaryMeasures := by
  rw [mem_stationaryMeasures_iff, ← ProbabilityMeasure.toMeasure_injective.eq_iff]
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [prodCol_def, ProbabilityMeasure.coe_mk, bernoulliHomMeasure_def, bernoulliProdMeasure_def]
  change (Measure.infinitePi (fun _ ↦ bernoulliMeasure true false p)).map
      (fun ω (i : ℕ) ↦ ω i.succ) = _
  rw [Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h ↦ Nat.succ_inj.mp h)]

lemma meanCol_diracZero : meanCol diracZero = 0 := by
  rw [meanCol_def, diracZero_def]
  simp [MeasureTheory.measureReal_def]

lemma meanCol_prodCol (p : unitInterval) : meanCol (prodCol p) = (p : ℝ) := by
  rw [meanCol_def, prodCol_def]
  exact bernoulliProdMeasure_real_eval_true (fun _ ↦ p) 0

theorem continuous_prodCol : Continuous prodCol := by
  classical
  rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]
  intro f
  rw [continuous_iff_continuousAt]
  intro p₀
  dsimp only [ContinuousAt]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hLoc : ∀ y : ℕ → Bool, ∃ K : Finset ℕ,
      ∀ z : ℕ → Bool, (∀ k ∈ K, z k = y k) → dist (f z) (f y) < ε / 6 := fun y ↦ by
    have hOpen : IsOpen {z : ℕ → Bool | dist (f z) (f y) < ε / 6} :=
      (f.continuous.dist continuous_const).isOpen_preimage _ isOpen_Iio
    have hyMem : y ∈ {z : ℕ → Bool | dist (f z) (f y) < ε / 6} := by
      simpa using show (0 : ℝ) < ε / 6 by linarith
    rw [isOpen_pi_iff] at hOpen
    obtain ⟨K, u, hu, hSub⟩ := hOpen y hyMem
    refine ⟨K, fun z hz ↦ hSub fun k hk ↦ ?_⟩
    rw [hz k hk]
    exact (hu k hk).2
  let Ky : (ℕ → Bool) → Finset ℕ := fun y ↦ Classical.choose (hLoc y)
  let U : (ℕ → Bool) → Set (ℕ → Bool) := fun y ↦ {z | ∀ k ∈ Ky y, z k = y k}
  have hUOpen : ∀ y, IsOpen (U y) := fun y ↦ by
    have hEq : U y = ⋂ k ∈ Ky y, (fun z : ℕ → Bool ↦ z k) ⁻¹' {y k} := by
      ext z; simp [U]
    rw [hEq]
    exact isOpen_biInter_finset fun k _ ↦ (isOpen_discrete _).preimage (continuous_apply k)
  have hUCov : (Set.univ : Set (ℕ → Bool)) ⊆ ⋃ y, U y := fun y _ ↦
    Set.mem_iUnion.mpr ⟨y, fun _ _ ↦ rfl⟩
  obtain ⟨S, hSCov⟩ := isCompact_univ.elim_finite_subcover U hUOpen hUCov
  let K : Finset ℕ := S.biUnion Ky
  let KS : Set ℕ := (K : Set ℕ)
  let h : (KS → Bool) → ℝ := fun w ↦
    f (fun k ↦ if hk : k ∈ KS then w ⟨k, hk⟩ else false)
  let g : (ℕ → Bool) → ℝ := fun y ↦ h (KS.domRestrict y)
  have hgClose : ∀ y : ℕ → Bool, |f y - g y| < ε / 3 := fun y ↦ by
    have hyMem : y ∈ ⋃ y₀ ∈ S, U y₀ := hSCov (Set.mem_univ y)
    simp only [Set.mem_iUnion, exists_prop] at hyMem
    obtain ⟨y₀, hy₀S, hyU⟩ := hyMem
    have hSubK : Ky y₀ ⊆ K := Finset.subset_biUnion_of_mem Ky hy₀S
    have h1 : dist (f y) (f y₀) < ε / 6 := Classical.choose_spec (hLoc y₀) y hyU
    have h2 : dist (f (fun k ↦ if hk : k ∈ KS then KS.domRestrict y ⟨k, hk⟩ else false))
        (f y₀) < ε / 6 := by
      refine Classical.choose_spec (hLoc y₀) _ fun k hk ↦ ?_
      have hkK : k ∈ KS := hSubK hk
      simp only [hkK, ↓reduceDIte]
      exact hyU k hk
    have hDist : dist (f y) (g y) < ε / 3 :=
      (dist_triangle_right (f y) (g y) (f y₀)).trans_lt (by linarith [h1, h2])
    simpa [Real.dist_eq] using hDist
  have hIntClose : ∀ p : unitInterval,
      |∫ y, f y ∂(prodCol p : Measure _) - ∫ y, g y ∂(prodCol p : Measure _)| ≤ ε / 3 := by
    intro p
    have hfInt : Integrable (f : (ℕ → Bool) → ℝ) (prodCol p : Measure _) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hgMeas : Measurable g :=
      (measurable_of_finite h).comp (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1)
    have hgInt : Integrable g (prodCol p : Measure _) :=
      Integrable.of_bound hgMeas.aestronglyMeasurable ‖f‖ (ae_of_all _ fun y ↦ f.norm_coe_le_norm _)
    rw [← integral_sub hfInt hgInt]
    calc |∫ y, (f y - g y) ∂(prodCol p : Measure _)|
        ≤ ∫ y, |f y - g y| ∂(prodCol p : Measure _) := abs_integral_le_integral_abs
      _ ≤ ∫ _y, (ε / 3) ∂(prodCol p : Measure (ℕ → Bool)) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrable_const (ε / 3) (μ := (prodCol p : Measure (ℕ → Bool))))
            (ae_of_all _ fun y ↦ (hgClose y).le)
      _ = ε / 3 := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hIntG : ∀ p : unitInterval,
      ∫ y, g y ∂(prodCol p : Measure _) =
        ∑ w : KS → Bool, (∏ k : KS, if w k then (p : ℝ) else 1 - (p : ℝ)) * h w := by
    intro p
    let domR : (ℕ → Bool) → (KS → Bool) := KS.domRestrict
    have hRestMeas : Measurable domR :=
      Measurable.of_eval fun k ↦ measurable_pi_apply k.1
    have hMap : (prodCol p : Measure _).map domR = bernoulliHomMeasure KS p := by
      rw [prodCol_def, ProbabilityMeasure.coe_mk, bernoulliHomMeasure_def, bernoulliHomMeasure_def]
      exact map_domRestrict_bernoulliProdMeasure (fun _ ↦ p) KS
    have hgEq : g = fun y ↦ h (domR y) := rfl
    rw [hgEq, ← integral_map hRestMeas.aemeasurable
      (measurable_of_finite h).aestronglyMeasurable, hMap, bernoulliHomMeasure_def]
    rw [integral_bernoulliProdMeasure_fintype, tsum_fintype]
  have hContG : Continuous fun p : unitInterval ↦ ∫ y, g y ∂(prodCol p : Measure _) := by
    simp_rw [hIntG]
    refine continuous_finsetSum Finset.univ fun w _ ↦ Continuous.mul ?_ continuous_const
    refine continuous_finsetProd Finset.univ fun k _ ↦ ?_
    by_cases hwk : w k = true
    · simp only [hwk]; exact continuous_subtype_val
    · simp only [hwk]; exact continuous_const.sub continuous_subtype_val
  have hEv := Metric.tendsto_nhds.mp (hContG.continuousAt (x := p₀)).tendsto (ε / 3) (by linarith)
  filter_upwards [hEv] with p hp
  have h1 := hIntClose p
  have h2 := hIntClose p₀
  have h3 : |∫ y, g y ∂(prodCol p : Measure _) - ∫ y, g y ∂(prodCol p₀ : Measure _)| < ε / 3 := by
    simpa [Real.dist_eq] using hp
  rw [Real.dist_eq]
  have hTri := abs_sub_le (∫ y, f y ∂(prodCol p : Measure _))
    (∫ y, g y ∂(prodCol p : Measure _)) (∫ y, f y ∂(prodCol p₀ : Measure _))
  have hTri2 := abs_sub_le (∫ y, g y ∂(prodCol p : Measure _))
    (∫ y, g y ∂(prodCol p₀ : Measure _)) (∫ y, f y ∂(prodCol p₀ : Measure _))
  rw [abs_sub_comm (∫ y, g y ∂(prodCol p₀ : Measure _))
    (∫ y, f y ∂(prodCol p₀ : Measure _))] at hTri2
  linarith

/-- Domain of attraction $\mathcal{D}_0 \subseteq \mathcal{S}$ of $\delta_{\underline{0}}$ under
$\mathcal{F}$ (`minmax.tex` L1419). -/
def domainZero : Set (ProbabilityMeasure (ℕ → Bool)) :=
  {μ ∈ stationaryMeasures | Tendsto (fun n ↦ colMapF^[n] μ) atTop (nhds diracZero)}

/-- Domain of attraction $\widehat{\mathcal{D}}_0 \subseteq \mathcal{S}$ of
$\delta_{\underline{0}}$ under $\widehat{\mathcal{F}}$ (`minmax.tex` L1422). -/
def domainHatZero : Set (ProbabilityMeasure (ℕ → Bool)) :=
  {μ ∈ stationaryMeasures | Tendsto (fun n ↦ colMapFHat^[n] μ) atTop (nhds diracZero)}

lemma domainZero_def :
    domainZero =
      {μ ∈ stationaryMeasures | Tendsto (fun n ↦ colMapF^[n] μ) atTop (nhds diracZero)} := rfl

lemma domainHatZero_def :
    domainHatZero =
      {μ ∈ stationaryMeasures | Tendsto (fun n ↦ colMapFHat^[n] μ) atTop (nhds diracZero)} := rfl

lemma mem_domainZero_iff {μ : ProbabilityMeasure (ℕ → Bool)} :
    μ ∈ domainZero ↔
      μ ∈ stationaryMeasures ∧ Tendsto (fun n ↦ colMapF^[n] μ) atTop (nhds diracZero) :=
  Iff.rfl

lemma mem_domainHatZero_iff {μ : ProbabilityMeasure (ℕ → Bool)} :
    μ ∈ domainHatZero ↔
      μ ∈ stationaryMeasures ∧ Tendsto (fun n ↦ colMapFHat^[n] μ) atTop (nhds diracZero) :=
  Iff.rfl

lemma domainZero_subset_stationaryMeasures : domainZero ⊆ stationaryMeasures :=
  fun _ h ↦ h.1

lemma domainHatZero_subset_stationaryMeasures : domainHatZero ⊆ stationaryMeasures :=
  fun _ h ↦ h.1

private lemma tendsto_diracZero_of_tendsto_meanCol {ν : ℕ → ProbabilityMeasure (ℕ → Bool)}
    (hStat : ∀ n, ν n ∈ stationaryMeasures)
    (hMean : Tendsto (fun n ↦ meanCol (ν n)) atTop (nhds 0)) :
    Tendsto ν atTop (nhds diracZero) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hIntDirac : ∫ y, f y ∂(diracZero : Measure (ℕ → Bool)) = f (fun _ ↦ false) := by
    rw [diracZero_def]; simp
  rw [hIntDirac]
  have hPreOpen : IsOpen {y : ℕ → Bool | dist (f y) (f (fun _ ↦ false)) < ε / 2} :=
    (f.continuous.dist continuous_const).isOpen_preimage _ isOpen_Iio
  have hZeroMem : (fun _ : ℕ ↦ false) ∈
      {y : ℕ → Bool | dist (f y) (f (fun _ ↦ false)) < ε / 2} := by
    simpa using half_pos hε
  rw [isOpen_pi_iff] at hPreOpen
  obtain ⟨K, u, hu, hKsub⟩ := hPreOpen _ hZeroMem
  have hBound : ∀ y : ℕ → Bool, dist (f y) (f (fun _ ↦ false)) ≤ 2 * ‖f‖ := fun y ↦
    calc dist (f y) (f (fun _ ↦ false)) ≤ ‖f y‖ + ‖f (fun _ ↦ false)‖ := dist_le_norm_add_norm _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm y) (f.norm_coe_le_norm _)
      _ = 2 * ‖f‖ := by ring
  let M : ℝ := max (2 * ‖f‖) 1
  have hMPos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let bad : Set (ℕ → Bool) := {y | ∃ k ∈ K, y k = true}
  have hBadEq : bad = ⋃ k ∈ K, {y : ℕ → Bool | y k = true} := by
    ext y; simp [bad]
  have hBadMeas : MeasurableSet bad := by
    rw [hBadEq]
    exact Finset.measurableSet_biUnion K fun k _ ↦
      (measurableSet_singleton true).preimage (measurable_pi_apply k)
  have hBadBound : ∀ n : ℕ, (ν n : Measure (ℕ → Bool)).real bad ≤ (K.card : ℝ) * meanCol (ν n) := by
    intro n
    rw [hBadEq]
    have hLe : (ν n : Measure (ℕ → Bool)) (⋃ k ∈ K, {y : ℕ → Bool | y k = true}) ≤
        ∑ k ∈ K, (ν n : Measure (ℕ → Bool)) {y : ℕ → Bool | y k = true} :=
      measure_biUnion_finset_le K _
    have hTop : ∀ k ∈ K, (ν n : Measure (ℕ → Bool)) {y : ℕ → Bool | y k = true} ≠ ⊤ :=
      fun k _ ↦ measure_ne_top _ _
    have hReal : (ν n : Measure (ℕ → Bool)).real (⋃ k ∈ K, {y : ℕ → Bool | y k = true}) ≤
        ∑ k ∈ K, (ν n : Measure (ℕ → Bool)).real {y : ℕ → Bool | y k = true} := by
      calc (ν n : Measure (ℕ → Bool)).real (⋃ k ∈ K, {y : ℕ → Bool | y k = true})
          ≤ (∑ k ∈ K, (ν n : Measure (ℕ → Bool)) {y : ℕ → Bool | y k = true}).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr (fun k hk ↦ (hTop k hk).lt_top)).ne hLe
        _ = ∑ k ∈ K, (ν n : Measure (ℕ → Bool)).real {y : ℕ → Bool | y k = true} :=
            ENNReal.toReal_sum hTop
    calc (ν n : Measure (ℕ → Bool)).real (⋃ k ∈ K, {y : ℕ → Bool | y k = true})
        ≤ ∑ k ∈ K, (ν n : Measure (ℕ → Bool)).real {y : ℕ → Bool | y k = true} := hReal
      _ = ∑ _k ∈ K, meanCol (ν n) := Finset.sum_congr rfl fun k _ ↦ meanCol_eq_eval (hStat n) k
      _ = (K.card : ℝ) * meanCol (ν n) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hEv : ∀ᶠ n in atTop, (K.card : ℝ) * meanCol (ν n) < ε / (2 * M) :=
    (tendsto_const_nhds.mul hMean).eventually (by
      simpa using (gt_mem_nhds (div_pos hε (mul_pos two_pos hMPos))))
  filter_upwards [hEv] with n hn
  have hfInt : Integrable (f : (ℕ → Bool) → ℝ) (ν n : Measure _) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hDiffEq : ∫ y, f y ∂(ν n : Measure _) - f (fun _ ↦ false) =
      ∫ y, (f y - f (fun _ ↦ false)) ∂(ν n : Measure _) := by
    rw [integral_sub hfInt (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  rw [Real.dist_eq, hDiffEq]
  have hGood : ∀ y ∉ bad, |f y - f (fun _ ↦ false)| ≤ ε / 2 := fun y hy ↦ by
    have hyPi : y ∈ Set.pi (↑K) u := fun k hk ↦ by
      have hkFalse : y k = false := Bool.eq_false_iff.mpr fun hT ↦ hy ⟨k, hk, hT⟩
      have h0 := (hu k hk).2
      rwa [hkFalse]
    exact (hKsub hyPi).le
  let boundFn : (ℕ → Bool) → ℝ := fun y ↦
    bad.indicator (fun _ ↦ M) y + badᶜ.indicator (fun _ ↦ ε / 2) y
  have hBoundInt : Integrable boundFn (ν n : Measure _) :=
    (Integrable.indicator (integrable_const M) hBadMeas).add
      (Integrable.indicator (integrable_const (ε / 2)) hBadMeas.compl)
  have hEst : |∫ y, (f y - f (fun _ ↦ false)) ∂(ν n : Measure _)| ≤
      ∫ y, boundFn y ∂(ν n : Measure _) := by
    calc |∫ y, (f y - f (fun _ ↦ false)) ∂(ν n : Measure _)|
        ≤ ∫ y, |f y - f (fun _ ↦ false)| ∂(ν n : Measure _) := abs_integral_le_integral_abs
      _ ≤ ∫ y, boundFn y ∂(ν n : Measure _) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hBoundInt
            (ae_of_all _ fun y ↦ ?_)
          by_cases hy : y ∈ bad
          · simp only [boundFn, Set.indicator_of_mem hy,
              Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy), add_zero]
            exact (hBound y).trans (le_max_left _ _)
          · simp only [boundFn, Set.indicator_of_notMem hy,
              Set.indicator_of_mem (Set.mem_compl hy), zero_add]
            exact hGood y hy
  have hIntIte : ∫ y, boundFn y ∂(ν n : Measure _) ≤
      M * (ν n : Measure _).real bad + ε / 2 := by
    dsimp only [boundFn]
    rw [integral_add (Integrable.indicator (integrable_const M) hBadMeas)
      (Integrable.indicator (integrable_const _) hBadMeas.compl),
      integral_indicator_const _ hBadMeas, integral_indicator_const _ hBadMeas.compl,
      smul_eq_mul, smul_eq_mul, mul_comm M]
    have hLe1 : (ν n : Measure _).real badᶜ ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    nlinarith [half_pos hε]
  have hSmall : M * (ν n : Measure _).real bad < ε / 2 := by
    have h1 := (hBadBound n).trans_lt hn
    have h2 := mul_lt_mul_of_pos_left h1 hMPos
    have hEq : M * (ε / (2 * M)) = ε / 2 := by field_simp
    linarith
  linarith

private lemma meanCol_iterate_le_of_step
    {T : ProbabilityMeasure (ℕ → Bool) → ProbabilityMeasure (ℕ → Bool)}
    {c : ℝ} (hc : 0 < c)
    (hInv : ∀ ⦃ν : ProbabilityMeasure (ℕ → Bool)⦄,
      ν ∈ stationaryMeasures → T ν ∈ stationaryMeasures)
    (hStep : ∀ ⦃ν : ProbabilityMeasure (ℕ → Bool)⦄,
      ν ∈ stationaryMeasures → meanCol (T ν) ≤ c * meanCol ν ^ 2)
    {μ : ProbabilityMeasure (ℕ → Bool)} (hμ : μ ∈ stationaryMeasures) (n : ℕ) :
    meanCol (T^[n] μ) ≤ (1 / c) * (c * meanCol μ) ^ (2 ^ n) := by
  induction n with
  | zero => simp [hc.ne']
  | succ k ih =>
    have hkStat : T^[k] μ ∈ stationaryMeasures := by
      clear ih
      induction k with
      | zero => exact hμ
      | succ m ihm => rw [Function.iterate_succ_apply']; exact hInv ihm
    rw [Function.iterate_succ_apply']
    have hPow : ((c * meanCol μ) ^ (2 ^ k)) ^ 2 = (c * meanCol μ) ^ (2 ^ (k + 1)) := by
      rw [← pow_mul, mul_comm (2 ^ k) 2, ← pow_succ']
    calc meanCol (T (T^[k] μ))
        ≤ c * meanCol (T^[k] μ) ^ 2 := hStep hkStat
      _ ≤ c * ((1 / c) * (c * meanCol μ) ^ (2 ^ k)) ^ 2 := by
          gcongr; exact meanCol_nonneg _
      _ = (1 / c) * (c * meanCol μ) ^ (2 ^ (k + 1)) := by
          rw [← hPow]; field_simp [hc.ne']

private lemma meanCol_colMapF_iterate_le {μ : ProbabilityMeasure (ℕ → Bool)}
    (hμ : μ ∈ stationaryMeasures) (n : ℕ) :
    meanCol (colMapF^[n] μ) ≤ (1 / 4 : ℝ) * (4 * meanCol μ) ^ (2 ^ n) :=
  meanCol_iterate_le_of_step (by norm_num) (fun _ h ↦ colMapF_mem_stationaryMeasures h)
    (fun _ h ↦ meanCol_colMapF_le h) hμ n

private lemma meanCol_colMapFHat_iterate_le {μ : ProbabilityMeasure (ℕ → Bool)}
    (hμ : μ ∈ stationaryMeasures) (n : ℕ) :
    meanCol (colMapFHat^[n] μ) ≤ (1 / 2 : ℝ) * (2 * meanCol μ) ^ (2 ^ n) :=
  meanCol_iterate_le_of_step (by norm_num) (fun _ h ↦ colMapFHat_mem_stationaryMeasures h)
    (fun _ h ↦ meanCol_colMapFHat_le h) hμ n

lemma mem_domainZero_of_meanCol_lt {μ : ProbabilityMeasure (ℕ → Bool)}
    (hμ : μ ∈ stationaryMeasures) (hm : meanCol μ < 1 / 4) : μ ∈ domainZero := by
  refine ⟨hμ, tendsto_diracZero_of_tendsto_meanCol
    (colMapF_iterate_mem_stationaryMeasures hμ) ?_⟩
  have hNN : 0 ≤ 4 * meanCol μ := mul_nonneg (by norm_num) (meanCol_nonneg μ)
  have hLt : 4 * meanCol μ < 1 := by linarith
  have hPow : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (4 * meanCol μ) ^ (2 ^ n)) atTop (nhds 0) := by
    have hP := (tendsto_pow_atTop_nhds_zero_of_lt_one hNN hLt).comp
      (Filter.tendsto_atTop_mono (fun n ↦ Nat.lt_two_pow_self.le) tendsto_id)
    simpa using tendsto_const_nhds.mul hP
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hPow
    (fun n ↦ meanCol_nonneg _) (meanCol_colMapF_iterate_le hμ)

lemma mem_domainHatZero_of_meanCol_lt {μ : ProbabilityMeasure (ℕ → Bool)}
    (hμ : μ ∈ stationaryMeasures) (hm : meanCol μ < 1 / 2) : μ ∈ domainHatZero := by
  refine ⟨hμ, tendsto_diracZero_of_tendsto_meanCol
    (colMapFHat_iterate_mem_stationaryMeasures hμ) ?_⟩
  have hNN : 0 ≤ 2 * meanCol μ := mul_nonneg (by norm_num) (meanCol_nonneg μ)
  have hLt : 2 * meanCol μ < 1 := by linarith
  have hPow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (2 * meanCol μ) ^ (2 ^ n)) atTop (nhds 0) := by
    have hP := (tendsto_pow_atTop_nhds_zero_of_lt_one hNN hLt).comp
      (Filter.tendsto_atTop_mono (fun n ↦ Nat.lt_two_pow_self.le) tendsto_id)
    simpa using tendsto_const_nhds.mul hP
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hPow
    (fun n ↦ meanCol_nonneg _) (meanCol_colMapFHat_iterate_le hμ)

theorem mem_domainZero_iff_exists_meanCol_lt {μ : ProbabilityMeasure (ℕ → Bool)}
    (hμ : μ ∈ stationaryMeasures) :
    μ ∈ domainZero ↔ ∃ n : ℕ, meanCol (colMapF^[n] μ) < 1 / 4 := by
  constructor
  · intro ⟨_, hTend⟩
    have hM := continuous_meanCol.continuousAt.tendsto.comp hTend
    rw [meanCol_diracZero] at hM
    obtain ⟨n, hn⟩ := (hM.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).exists
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    have hStat : colMapF^[n] μ ∈ stationaryMeasures :=
      colMapF_iterate_mem_stationaryMeasures hμ n
    have hDom : colMapF^[n] μ ∈ domainZero := mem_domainZero_of_meanCol_lt hStat hn
    refine ⟨hμ, ?_⟩
    rw [← tendsto_add_atTop_iff_nat n]
    simpa [Function.iterate_add_apply] using hDom.2

theorem mem_domainHatZero_iff_exists_meanCol_lt {μ : ProbabilityMeasure (ℕ → Bool)}
    (hμ : μ ∈ stationaryMeasures) :
    μ ∈ domainHatZero ↔ ∃ n : ℕ, meanCol (colMapFHat^[n] μ) < 1 / 2 := by
  constructor
  · intro ⟨_, hTend⟩
    have hM := continuous_meanCol.continuousAt.tendsto.comp hTend
    rw [meanCol_diracZero] at hM
    obtain ⟨n, hn⟩ := (hM.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    have hStat : colMapFHat^[n] μ ∈ stationaryMeasures :=
      colMapFHat_iterate_mem_stationaryMeasures hμ n
    have hDom : colMapFHat^[n] μ ∈ domainHatZero := mem_domainHatZero_of_meanCol_lt hStat hn
    refine ⟨hμ, ?_⟩
    rw [← tendsto_add_atTop_iff_nat n]
    simpa [Function.iterate_add_apply] using hDom.2

/-- **Proposition `P:domain` (openness of $\mathcal{D}_0$ in $\mathcal{S}$)**. -/
theorem isOpen_domainZero :
    IsOpen {μ : stationaryMeasures | μ.1 ∈ domainZero} := by
  have hEq : {μ : stationaryMeasures | μ.1 ∈ domainZero} =
      ⋃ n : ℕ, {μ : stationaryMeasures | meanCol (colMapF^[n] μ.1) < 1 / 4} := by
    ext ⟨μ, hμ⟩
    simp [mem_domainZero_iff_exists_meanCol_lt hμ]
  rw [hEq]
  refine isOpen_iUnion fun n ↦ ?_
  have hCont : Continuous fun μ : stationaryMeasures ↦ meanCol (colMapF^[n] μ.1) :=
    continuous_meanCol.comp ((continuous_colMapF.iterate n).comp continuous_subtype_val)
  exact hCont.isOpen_preimage _ isOpen_Iio

/-- **Proposition `P:domain` (openness of $\widehat{\mathcal{D}}_0$ in $\mathcal{S}$)**. -/
theorem isOpen_domainHatZero :
    IsOpen {μ : stationaryMeasures | μ.1 ∈ domainHatZero} := by
  have hEq : {μ : stationaryMeasures | μ.1 ∈ domainHatZero} =
      ⋃ n : ℕ, {μ : stationaryMeasures | meanCol (colMapFHat^[n] μ.1) < 1 / 2} := by
    ext ⟨μ, hμ⟩
    simp [mem_domainHatZero_iff_exists_meanCol_lt hμ]
  rw [hEq]
  refine isOpen_iUnion fun n ↦ ?_
  have hCont : Continuous fun μ : stationaryMeasures ↦ meanCol (colMapFHat^[n] μ.1) :=
    continuous_meanCol.comp ((continuous_colMapFHat.iterate n).comp continuous_subtype_val)
  exact hCont.isOpen_preimage _ isOpen_Iio

/-- Convex mixture $r \mu + (1 - r) \delta_{\underline{0}}$ in $\mathcal{M}$ for
$r \in [0, 1]$. -/
def mixZero (r : unitInterval) (μ : ProbabilityMeasure (ℕ → Bool)) :
    ProbabilityMeasure (ℕ → Bool) :=
  ⟨ENNReal.ofReal (r : ℝ) • (μ : Measure (ℕ → Bool)) +
    ENNReal.ofReal (1 - (r : ℝ)) • (diracZero : Measure (ℕ → Bool)), by
    refine ⟨?_⟩
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add r.2.1 (sub_nonneg.mpr r.2.2)]
    simp⟩

lemma mixZero_def (r : unitInterval) (μ : ProbabilityMeasure (ℕ → Bool)) :
    (mixZero r μ : Measure (ℕ → Bool)) =
      ENNReal.ofReal (r : ℝ) • (μ : Measure (ℕ → Bool)) +
        ENNReal.ofReal (1 - (r : ℝ)) • (diracZero : Measure (ℕ → Bool)) := rfl

lemma mixZero_mem_stationaryMeasures (r : unitInterval) {μ : ProbabilityMeasure (ℕ → Bool)}
    (hμ : μ ∈ stationaryMeasures) : mixZero r μ ∈ stationaryMeasures := by
  rw [mem_stationaryMeasures_iff] at hμ ⊢
  rw [← ProbabilityMeasure.toMeasure_injective.eq_iff]
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [mixZero_def, Measure.map_add _ _ measurable_shiftCol,
    Measure.map_smul _ measurable_shiftCol.aemeasurable,
    Measure.map_smul _ measurable_shiftCol.aemeasurable]
  have h1 : (μ : Measure (ℕ → Bool)).map shiftCol = μ := congrArg ProbabilityMeasure.toMeasure hμ
  have h0 : (diracZero : Measure (ℕ → Bool)).map shiftCol = diracZero :=
    congrArg ProbabilityMeasure.toMeasure diracZero_mem_stationaryMeasures
  rw [h1, h0]

lemma colMapb_mixZero (r : unitInterval) (μ : ProbabilityMeasure (ℕ → Bool)) :
    colMapb (mixZero r μ) = mixZero r (colMapb μ) := by
  rw [← ProbabilityMeasure.toMeasure_injective.eq_iff]
  simp only [colMapb_def, ProbabilityMeasure.toMeasure_map]
  rw [mixZero_def, mixZero_def, Measure.map_add _ _ measurable_phib,
    Measure.map_smul _ measurable_phib.aemeasurable,
    Measure.map_smul _ measurable_phib.aemeasurable]
  have h0 : (diracZero : Measure (ℕ → Bool)).map phib = diracZero := by
    rw [diracZero_def, ProbabilityMeasure.coe_mk, Measure.map_dirac' measurable_phib]
    exact congrArg Measure.dirac (funext fun _ ↦ rfl)
  rw [h0]
  rfl

private lemma prod_mixZero_eq (r : unitInterval) (μ : ProbabilityMeasure (ℕ → Bool)) :
    ((mixZero r μ).prod (mixZero r μ) : Measure ((ℕ → Bool) × (ℕ → Bool))) =
      ENNReal.ofReal ((r : ℝ) ^ 2) • (μ.prod μ : Measure _) +
      ENNReal.ofReal ((r : ℝ) * (1 - (r : ℝ))) •
        Measure.prod (μ : Measure (ℕ → Bool)) (diracZero : Measure (ℕ → Bool)) +
      ENNReal.ofReal ((1 - (r : ℝ)) * (r : ℝ)) •
        Measure.prod (diracZero : Measure (ℕ → Bool)) (μ : Measure (ℕ → Bool)) +
      ENNReal.ofReal ((1 - (r : ℝ)) ^ 2) •
        Measure.prod (diracZero : Measure (ℕ → Bool)) (diracZero : Measure (ℕ → Bool)) := by
  have hr0 : 0 ≤ (r : ℝ) := r.2.1
  have hr1 : 0 ≤ 1 - (r : ℝ) := sub_nonneg.mpr r.2.2
  rw [ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_prod, mixZero_def]
  simp only [Measure.prod_add, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_add, smul_smul]
  rw [← ENNReal.ofReal_mul hr0, ← ENNReal.ofReal_mul hr0, ← ENNReal.ofReal_mul hr1,
    ← ENNReal.ofReal_mul hr1, sq, sq, mul_comm (1 - (r : ℝ)) (r : ℝ)]
  abel

private lemma map_phiA_prod_diracZero_right (ν : ProbabilityMeasure (ℕ → Bool)) :
    (Measure.prod (ν : Measure (ℕ → Bool)) (diracZero : Measure (ℕ → Bool))).map phiA =
      (diracZero : Measure (ℕ → Bool)) := by
  classical
  ext s hs
  have hZero : ∀ y : ℕ → Bool, phiA (y, fun _ ↦ false) = (fun _ ↦ false) := fun y ↦ by
    ext k; simp [phiA_def]
  rw [Measure.map_apply measurable_phiA hs, Measure.prod_apply (measurable_phiA hs)]
  have hEval : ∀ y : ℕ → Bool, (diracZero : Measure (ℕ → Bool)) (Prod.mk y ⁻¹' (phiA ⁻¹' s)) =
      if (fun _ : ℕ ↦ false) ∈ s then 1 else 0 := fun y ↦ by
    rw [diracZero_def, ProbabilityMeasure.coe_mk,
      Measure.dirac_apply' _ ((hs.preimage measurable_phiA).preimage measurable_prodMk_left),
      Set.preimage_preimage]
    by_cases h : (fun _ : ℕ ↦ false) ∈ s <;> simp [h, hZero y]
  simp_rw [hEval]
  rw [diracZero_def, ProbabilityMeasure.coe_mk, Measure.dirac_apply' _ hs]
  by_cases h : (fun _ : ℕ ↦ false) ∈ s <;> simp [h]

private lemma map_phiA_prod_diracZero_left (ν : ProbabilityMeasure (ℕ → Bool)) :
    (Measure.prod (diracZero : Measure (ℕ → Bool)) (ν : Measure (ℕ → Bool))).map phiA =
      (diracZero : Measure (ℕ → Bool)) := by
  have hSwap : phiA ∘ Prod.swap = phiA := funext fun ⟨y, z⟩ ↦ funext fun k ↦ Bool.and_comm _ _
  rw [← Measure.prod_swap, Measure.map_map measurable_phiA measurable_swap, hSwap]
  exact map_phiA_prod_diracZero_right ν

lemma colMapA_mixZero (r : unitInterval) (μ : ProbabilityMeasure (ℕ → Bool)) :
    colMapA (mixZero r μ) =
      mixZero ⟨(r : ℝ) ^ 2, sq_nonneg _, by nlinarith [r.2.1, r.2.2]⟩ (colMapA μ) := by
  rw [← ProbabilityMeasure.toMeasure_injective.eq_iff]
  have hr0 : 0 ≤ (r : ℝ) := r.2.1
  have hr1 : 0 ≤ 1 - (r : ℝ) := sub_nonneg.mpr r.2.2
  simp only [colMapA_def, ProbabilityMeasure.toMeasure_map]
  rw [prod_mixZero_eq, Measure.map_add _ _ measurable_phiA,
    Measure.map_add _ _ measurable_phiA, Measure.map_add _ _ measurable_phiA,
    Measure.map_smul _ measurable_phiA.aemeasurable,
    Measure.map_smul _ measurable_phiA.aemeasurable,
    Measure.map_smul _ measurable_phiA.aemeasurable,
    Measure.map_smul _ measurable_phiA.aemeasurable,
    map_phiA_prod_diracZero_right, map_phiA_prod_diracZero_left,
    map_phiA_prod_diracZero_right]
  change _ = (mixZero ⟨(r : ℝ) ^ 2, _⟩ (colMapA μ) : Measure (ℕ → Bool))
  rw [mixZero_def]
  simp only [colMapA_def, ProbabilityMeasure.toMeasure_map]
  rw [add_assoc, add_assoc, ← add_smul, ← add_smul,
    ← ENNReal.ofReal_add (mul_nonneg hr1 hr0) (sq_nonneg _),
    ← ENNReal.ofReal_add (mul_nonneg hr0 hr1) (by positivity)]
  congr 2
  ring_nf

lemma colMapF_mixZero (r : unitInterval) (μ : ProbabilityMeasure (ℕ → Bool)) :
    colMapF (mixZero r μ) =
      mixZero ⟨(r : ℝ) ^ 2, sq_nonneg _, by nlinarith [r.2.1, r.2.2]⟩ (colMapF μ) := by
  rw [colMapF_def, colMapb_mixZero, colMapA_mixZero, ← colMapF_def]

lemma colMapFHat_mixZero (r : unitInterval) (μ : ProbabilityMeasure (ℕ → Bool)) :
    colMapFHat (mixZero r μ) =
      mixZero ⟨(r : ℝ) ^ 2, sq_nonneg _, by nlinarith [r.2.1, r.2.2]⟩ (colMapFHat μ) := by
  rw [colMapFHat_def, colMapA_mixZero, colMapb_mixZero, ← colMapFHat_def]

/-- Exact $n$-th iterate formula for $r \mu + (1 - r) \delta_{\underline{0}}$:
$\mathcal{F}^n(r \mu + (1 - r) \delta_{\underline{0}}) = r^{2^n} \mathcal{F}^n(\mu) +
(1 - r^{2^n}) \delta_{\underline{0}}$. -/
theorem colMapF_iterate_mixZero (n : ℕ) (r : unitInterval) (μ : ProbabilityMeasure (ℕ → Bool)) :
    colMapF^[n] (mixZero r μ) =
      mixZero ⟨(r : ℝ) ^ (2 ^ n), pow_nonneg r.2.1 _, pow_le_one₀ r.2.1 r.2.2⟩
        (colMapF^[n] μ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, colMapF_mixZero, Function.iterate_succ_apply']
    congr 1
    apply Subtype.ext
    dsimp
    rw [← pow_mul, mul_comm (2 ^ k) 2, ← pow_succ']

/-- Exact $n$-th iterate formula under $\widehat{\mathcal{F}}$:
$\widehat{\mathcal{F}}^n(r \mu + (1 - r) \delta_{\underline{0}}) =
r^{2^n} \widehat{\mathcal{F}}^n(\mu) + (1 - r^{2^n}) \delta_{\underline{0}}$. -/
theorem colMapFHat_iterate_mixZero (n : ℕ) (r : unitInterval) (μ : ProbabilityMeasure (ℕ → Bool)) :
    colMapFHat^[n] (mixZero r μ) =
      mixZero ⟨(r : ℝ) ^ (2 ^ n), pow_nonneg r.2.1 _, pow_le_one₀ r.2.1 r.2.2⟩
        (colMapFHat^[n] μ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, colMapFHat_mixZero, Function.iterate_succ_apply']
    congr 1
    apply Subtype.ext
    dsimp
    rw [← pow_mul, mul_comm (2 ^ k) 2, ← pow_succ']

private lemma meanCol_mixZero (r : unitInterval) (μ : ProbabilityMeasure (ℕ → Bool)) :
    meanCol (mixZero r μ) = (r : ℝ) * meanCol μ := by
  rw [meanCol_eq_integral, meanCol_eq_integral, mixZero_def]
  have hCont : Continuous (fun y : ℕ → Bool ↦ if y 0 then (1 : ℝ) else 0) :=
    Continuous.comp (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else 0))
      (continuous_apply 0)
  have hInt1 : Integrable (fun y : ℕ → Bool ↦ if y 0 then (1 : ℝ) else 0) (μ : Measure _) :=
    hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt2 : Integrable (fun y : ℕ → Bool ↦ if y 0 then (1 : ℝ) else 0)
      (diracZero : Measure _) :=
    hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add_measure (hInt1.smul_measure ENNReal.ofReal_ne_top)
      (hInt2.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal r.2.1,
    ← meanCol_eq_integral diracZero, meanCol_diracZero]
  simp

private lemma tendsto_mixZero_one (μ : ProbabilityMeasure (ℕ → Bool)) :
    Tendsto (fun r : unitInterval ↦ mixZero r μ) (nhds 1) (nhds μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hInt1 : Integrable (f : (ℕ → Bool) → ℝ) (μ : Measure _) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt2 : Integrable (f : (ℕ → Bool) → ℝ) (diracZero : Measure _) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEq : ∀ r : unitInterval, ∫ y, f y ∂(mixZero r μ : Measure _) =
      (r : ℝ) * ∫ y, f y ∂(μ : Measure _) +
        (1 - (r : ℝ)) * ∫ y, f y ∂(diracZero : Measure _) := fun r ↦ by
    rw [mixZero_def, integral_add_measure (hInt1.smul_measure ENNReal.ofReal_ne_top)
        (hInt2.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal r.2.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr r.2.2), smul_eq_mul, smul_eq_mul]
  simp_rw [hEq]
  have hCoe : Tendsto (fun r : unitInterval ↦ (r : ℝ)) (nhds 1) (nhds 1) :=
    continuous_subtype_val.continuousAt
  have h1 : Tendsto (fun r : unitInterval ↦ (r : ℝ) * ∫ y, f y ∂(μ : Measure _))
      (nhds 1) (nhds (1 * ∫ y, f y ∂(μ : Measure _))) :=
    hCoe.mul (tendsto_const_nhds (x := ∫ y, f y ∂(μ : Measure _)))
  have h2 : Tendsto (fun r : unitInterval ↦ (1 - (r : ℝ)) * ∫ y, f y ∂(diracZero : Measure _))
      (nhds 1) (nhds ((1 - 1) * ∫ y, f y ∂(diracZero : Measure _))) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hCoe).mul
      (tendsto_const_nhds (x := ∫ y, f y ∂(diracZero : Measure _)))
  simpa using h1.add h2

private lemma dense_mixZero_of {S : Set (ProbabilityMeasure (ℕ → Bool))}
    (hMem : ∀ (μ : ProbabilityMeasure (ℕ → Bool)) (r : unitInterval),
      μ ∈ stationaryMeasures → (r : ℝ) < 1 → mixZero r μ ∈ S) :
    Dense {μ : stationaryMeasures | μ.1 ∈ S} := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  rintro ⟨μ, hμ⟩
  rw [mem_closure_iff_nhds]
  intro U hU
  have hTend : Tendsto (fun r : unitInterval ↦
      (⟨mixZero r μ, mixZero_mem_stationaryMeasures r hμ⟩ : stationaryMeasures))
      (nhds 1) (nhds ⟨μ, hμ⟩) :=
    tendsto_subtype_rng.mpr (tendsto_mixZero_one μ)
  have hEv : (fun r : unitInterval ↦
      (⟨mixZero r μ, mixZero_mem_stationaryMeasures r hμ⟩ : stationaryMeasures)) ⁻¹' U ∈
      nhds (1 : unitInterval) := hTend hU
  rw [Metric.mem_nhds_iff] at hEv
  obtain ⟨δ, hδPos, hδ⟩ := hEv
  let rVal : ℝ := max (1 / 2 : ℝ) (1 - δ / 2)
  have hr0 : 0 ≤ rVal := le_trans (by norm_num) (le_max_left _ _)
  have hr1 : rVal < 1 := max_lt (by norm_num) (by linarith)
  let r : unitInterval := ⟨rVal, hr0, hr1.le⟩
  have hDist : dist r 1 < δ := by
    change |rVal - 1| < δ
    rw [abs_of_neg (sub_neg.mpr hr1)]
    have : 1 - δ / 2 ≤ rVal := le_max_right _ _
    linarith
  exact ⟨⟨mixZero r μ, mixZero_mem_stationaryMeasures r hμ⟩, hδ hDist, hMem μ r hμ hr1⟩

private lemma mixZero_mem_domain_of_bound
    {T : ProbabilityMeasure (ℕ → Bool) → ProbabilityMeasure (ℕ → Bool)}
    {c : ℝ} (hc : 0 < c)
    (hIter : ∀ (n : ℕ) (r : unitInterval) (μ : ProbabilityMeasure (ℕ → Bool)),
      T^[n] (mixZero r μ) =
        mixZero ⟨(r : ℝ) ^ (2 ^ n), pow_nonneg r.2.1 _, pow_le_one₀ r.2.1 r.2.2⟩ (T^[n] μ))
    {r : unitInterval} (hr1 : (r : ℝ) < 1) (μ : ProbabilityMeasure (ℕ → Bool)) :
    ∃ n : ℕ, meanCol (T^[n] (mixZero r μ)) < c := by
  have hPow : Tendsto (fun n : ℕ ↦ (r : ℝ) ^ (2 ^ n)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one r.2.1 hr1).comp
      (Filter.tendsto_atTop_mono (fun n ↦ Nat.lt_two_pow_self.le) tendsto_id)
  obtain ⟨n, hn⟩ := (hPow.eventually (gt_mem_nhds hc)).exists
  refine ⟨n, ?_⟩
  rw [hIter n r μ, meanCol_mixZero]
  have hLe1 : meanCol (T^[n] μ) ≤ 1 := meanCol_le_one _
  have hPowNN : 0 ≤ (r : ℝ) ^ (2 ^ n) := pow_nonneg r.2.1 _
  calc (r : ℝ) ^ (2 ^ n) * meanCol (T^[n] μ)
      ≤ (r : ℝ) ^ (2 ^ n) * 1 := mul_le_mul_of_nonneg_left hLe1 hPowNN
    _ = (r : ℝ) ^ (2 ^ n) := mul_one _
    _ < c := hn

/-- **Proposition `P:domain` (density of $\mathcal{D}_0$ in $\mathcal{S}$)**. -/
theorem dense_domainZero :
    Dense {μ : stationaryMeasures | μ.1 ∈ domainZero} :=
  dense_mixZero_of fun μ r hμ hr1 ↦
    (mem_domainZero_iff_exists_meanCol_lt (mixZero_mem_stationaryMeasures r hμ)).mpr
      (mixZero_mem_domain_of_bound (by norm_num) colMapF_iterate_mixZero hr1 μ)

/-- **Proposition `P:domain` (density of $\widehat{\mathcal{D}}_0$ in $\mathcal{S}$)**. -/
theorem dense_domainHatZero :
    Dense {μ : stationaryMeasures | μ.1 ∈ domainHatZero} :=
  dense_mixZero_of fun μ r hμ hr1 ↦
    (mem_domainHatZero_iff_exists_meanCol_lt (mixZero_mem_stationaryMeasures r hμ)).mpr
      (mixZero_mem_domain_of_bound (by norm_num) colMapFHat_iterate_mixZero hr1 μ)

end DomainOfAttraction

end Papers.arxiv_2409_02660
