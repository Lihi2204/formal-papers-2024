module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinchun Yu, Shuangqing Wei, Xiao-Ping
   Zhang, "Bounds on f-Divergences between Distributions within Generalized
   Quasi-$\varepsilon$-Neighborhood", arXiv:2406.00939 (v1), https://arxiv.org/abs/2406.00939.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Hellinger
public import PaperLib.Statistics.GoodnessOfFit.PearsonChiSquared
public import PaperLib.Statistics.GoodnessOfFit.TumanyanChiSquared
public import Papers.arxiv_2406_00939.NeighborhoodBounds
public import TauCeti.Probability.Distributions.Multinomial.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.Probability.Distributions.Multinomial.Moments

/-!
# Section VI: Asymptotic Distributions of $f$-Divergence and Total-Variation Goodness-of-Fit Tests

Formalization of Section VI (Corollaries 3–6 and supporting inequalities) of Yu–Wei–Zhang
(`arXiv:2406.00939v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using `Statistics.pearsonChiSquaredStat`, `Statistics.tumanyanNormalizedChiSq`,
`Statistics.empiricalCategoricalMeasure`, and
`MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge`.

## Main declarations

* **Multinomial concentration and local Taylor approximation**:
  `multinomialMeasure_variance_cast_apply`,
  `multinomialMeasure_real_exists_abs_div_sub_one_gt_le`,
  `multinomialMeasure_real_exists_abs_div_sub_one_gt_le_card_div`,
  `integral_pearsonChiSquaredStat_multinomialMeasure`,
  `multinomialMeasure_real_pearsonChiSquaredStat_ge_le`,
  `chiSqDiv_empiricalCategoricalMeasure_ne_top`,
  `isInLocalQuasiEps_empiricalCategoricalMeasure`,
  `fDiv_empiricalCategoricalMeasure_ne_top`,
  `fDiv_empiricalCategoricalMeasure_eq_zero_of_subsingleton`,
  `abs_scaled_fDiv_sub_pearsonChiSquaredStat_le`,
  `tendsto_measureReal_scaled_fDiv_sub_pearsonChiSquaredStat_ge`.
* **Corollary 3 (Fixed-cell $f$-divergence asymptotics)**:
  `tendstoInDistribution_scaled_fDiv_multinomialMeasure`, `tendstoInDistribution_scaled_fDiv`.
* **Total-variation vs. $\chi^2$ and Corollary 4**:
  `four_mul_probTvDist_sq_le_chiSqDivReal`, `local_chiSqDivReal_div_four_le_probTvDist_sq`,
  `tvChiSqFactor`, `tvChiSqFactor_def`, `tvChiSqFactor_self`,
  `four_mul_tvChiSqFactor_mul_probTvDist_sq`, `one_le_tvChiSqFactor`,
  `tvChiSqFactor_le_of_isInLocalQuasiEps`,
  `ae_four_mul_tvChiSqFactor_mul_probTvDist_sq_eq_pearsonChiSquaredStat`,
  `tendstoInDistribution_scaled_probTvDist_sq_multinomialMeasure`,
  `tendstoInDistribution_scaled_probTvDist_sq`, `exists_fin3_tvChiSqFactor_ne`.
* **Repaired Corollary 5 (Growing-cells $f$-divergence asymptotics)**:
  `tendsto_measureReal_normalized_fDiv_sub_tumanyan_ge`,
  `tendstoInDistribution_tumanyanNormalized_fDiv_multinomialMeasure`,
  `tendstoInDistribution_tumanyanNormalized_fDiv`, `exists_tumanyanNormalized_fDiv_witness`.
* **Corollary 6 (Growing-cells TV-squared asymptotics)**:
  `tendstoInDistribution_tumanyanNormalized_probTvDist_sq_multinomialMeasure`,
  `tendstoInDistribution_tumanyanNormalized_probTvDist_sq`.

## Source correspondence

* `arXiv:2406.00939`
  `Bounds_on_f-Divergences_between_Distributions_within_Generalized_Quasi--Neighborhood.tex`
  (compiled lines 2355–2424): Corollary 3 (`lines 2362–2392`), unconditional TV–$\chi^2$ upper
  bound and local lower bound (`lines 2393–2400`), Corollary 4 (`lines 2402–2407`), Corollary 5
  (`lines 2409–2418`), and Corollary 6 (`lines 2419–2424`).

## Discrepancies and repairs

* **Corollary 5 (`lines 2409–2418`)**: the stated condition $\min_i n p_i \to \infty$ is repaired to
  $k_r^2 = o(\min_i n_r p_{r,i})$ (`∀ C : ℝ, ∀ᶠ r in l, ∀ i : ι r, C * (k r)^2 ≤ n r * p r i`),
  since for general $D_2$ generators with $g'''(1) \ne 0$ the normalized cubic Taylor bias
  scales as $\sqrt{k_r} / \min_i (n_r p_{r,i})$ and need not vanish when
  $\min_i (n_r p_{r,i}) = O(\sqrt{k_r})$.
* **Corollaries 4 and 6 (`lines 2402–2407, 2419–2424`)**: the factor $c_t$ is defined explicitly as
  the sample-dependent ratio
  `tvChiSqFactor (empiricalCategoricalMeasure n N) (categoricalMeasure p)` satisfying
  `1 ≤ c_t ≤ γ^2 / Δ`; `exists_fin3_tvChiSqFactor_ne` shows that $c_t$ varies with the realized
  sample `N` even for fixed uniform `p` on `Fin 3`. Moreover,
  `four_mul_probTvDist_sq_le_chiSqDivReal` holds without the restriction `probTvDist P₁ P₀ ≤ 1 / 2`.
-/

@[expose] public section

open Convexity Filter MeasureTheory ProbabilityTheory Real Set Statistics TauCeti.Probability
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2406_00939

/-! ### Shared Measurability and Algebraic Helpers -/

section Helpers

private lemma isD2Generator_sub_one_sq :
    let g₂ : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    IsD2Generator g₂ ∧ iteratedDeriv 2 g₂ 1 = 2 ∧
      ∀ θ : ℝ, iteratedDeriv 3 g₂ θ = 0 := by
  intro g₂
  have hcvx : ConvexOn ℝ (Set.Ioi 0) g₂ := by
    refine ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hcv := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
      (mem_univ (x - 1)) (mem_univ (y - 1)) ha hb hab
    simp only [smul_eq_mul] at hcv ⊢
    dsimp only [g₂]
    rwa [show a * (x - 1) + b * (y - 1) = a * x + b * y - 1 by linear_combination -1 * hab] at hcv
  have hd1 : deriv g₂ = fun t : ℝ ↦ 2 * (t - 1) := funext fun t ↦ by simp [g₂]
  have hd2_fn : deriv (deriv g₂) = fun _ : ℝ ↦ 2 := funext fun t ↦ by rw [hd1]; simp
  have hd2 : iteratedDeriv 2 g₂ 1 = 2 := by rw [iteratedDeriv_succ, iteratedDeriv_one, hd2_fn]
  have hd3 (θ : ℝ) : iteratedDeriv 3 g₂ θ = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2_fn]; simp
  exact ⟨⟨hcvx, by norm_num [g₂], (by fun_prop : ContDiff ℝ 3 g₂).contDiffOn⟩, hd2, hd3⟩

private lemma continuousOn_thirdDeriv_Ioi {g : ℝ → ℝ} (hg : ContDiffOn ℝ 3 g (Set.Ioi 0)) :
    ContinuousOn (iteratedDeriv 3 g) (Set.Ioi 0) :=
  (hg.continuousOn_iteratedDerivWithin le_rfl isOpen_Ioi.uniqueDiffOn).congr
    fun _ hx ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioi hx).symm

private lemma exists_pos_bound_thirdDeriv_Icc {g : ℝ → ℝ} (hg : IsD2Generator g) :
    ∃ K : ℝ, 0 < K ∧ ∀ θ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), |iteratedDeriv 3 g θ| ≤ K := by
  have hcont : ContinuousOn (fun θ ↦ |iteratedDeriv 3 g θ|) (Set.Icc (1 / 2 : ℝ) (3 / 2)) :=
    continuous_abs.comp_continuousOn ((continuousOn_thirdDeriv_Ioi hg.contDiff).mono
      fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx.1)
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hcont
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun θ hθ ↦ ?_⟩
  exact (hB ⟨θ, hθ, rfl⟩).trans (le_max_left _ _)

private lemma ae_sum_eq_multinomialMeasure {ι : Type*} [Fintype ι]
    (n : ℕ) (p : StdSimplex ℝ≥0 ι) :
    ∀ᵐ N ∂multinomialMeasure n p, ∑ i, N i = n := by
  classical
  let _ := isProbabilityMeasure_multinomialMeasure n p
  rw [ae_iff]
  have hs : MeasurableSet {N : ι → ℕ | ∑ i, N i = n} :=
    measurableSet_eq_fun (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const
  rw [show {N : ι → ℕ | ¬ ∑ i, N i = n} = {N : ι → ℕ | ∑ i, N i = n}ᶜ from rfl,
    prob_compl_eq_zero_iff hs, multinomialMeasure_sum_eq]

private lemma probTvDist_eq_zero_iff_eq {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] :
    probTvDist P₁ P₀ = 0 ↔ P₁ = P₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ probTvDist_self P₀⟩
  have htv : tvDist P₁ P₀ = 0 := by rw [probTvDist_def] at h; linarith
  have hetv : etvDist P₁ P₀ = 0 := by
    rwa [tvDist, ENNReal.toReal_eq_zero_iff, or_iff_left (etvDist_ne_top P₁ P₀)] at htv
  have hle : 2 * InformationTheory.ehellingerSq P₁ P₀ ≤ 0 :=
    InformationTheory.two_mul_ehellingerSq_le_etvDist.trans_eq hetv
  have hsq : InformationTheory.ehellingerSq P₁ P₀ = 0 := by
    rcases mul_eq_zero.mp (le_antisymm hle bot_le) with h2 | h0
    · norm_num at h2
    · exact h0
  exact InformationTheory.ehellingerSq_eq_zero_iff.mp hsq

private lemma tendstoInDistribution_comp_hasLaw_multinomial
    {J : Type*} {l : Filter J} {ι : J → Type*} [∀ r, Fintype (ι r)]
    {Ω : J → Type*} [∀ r, MeasurableSpace (Ω r)]
    {P : ∀ r, Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {n : J → ℕ} {p : ∀ r, StdSimplex ℝ≥0 (ι r)}
    {N : ∀ r, Ω r → ι r → ℕ} {Z : Ω' → ℝ} {f : ∀ r, (ι r → ℕ) → ℝ}
    (hf : ∀ r, Measurable (f r))
    (hcanon :
      let _ := fun r ↦ isProbabilityMeasure_multinomialMeasure (n r) (p r)
      TendstoInDistribution (fun r k ↦ f r k) l Z (fun r ↦ multinomialMeasure (n r) (p r)) P')
    (hN : ∀ r, HasLaw (N r) (multinomialMeasure (n r) (p r)) (P r)) :
    TendstoInDistribution (fun r ω ↦ f r (N r ω)) l Z P P' := by
  let _ := fun r ↦ isProbabilityMeasure_multinomialMeasure (n r) (p r)
  refine ⟨fun r ↦ (hf r).comp_aemeasurable (hN r).aemeasurable, hcanon.aemeasurable_limit, ?_⟩
  have hmap_eq :
      (fun r ↦ (⟨(P r).map fun ω ↦ f r (N r ω), inferInstance⟩ : ProbabilityMeasure ℝ)) =
        fun r ↦ ⟨(multinomialMeasure (n r) (p r)).map (f r), inferInstance⟩ := by
    funext r; refine Subtype.ext ?_; dsimp only
    rw [← (hN r).map_eq, AEMeasurable.map_map_of_aemeasurable (hf r).aemeasurable
      (hN r).aemeasurable]
    rfl
  rw [hmap_eq]; exact hcanon.tendsto

private lemma isProb_chiSq_card {ι : Type*} [Fintype ι] (p : StdSimplex ℝ≥0 ι) :
    IsProbabilityMeasure (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
  isProbabilityMeasure_chiSquaredMeasure
    (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos_iff.mpr p.nonempty))

private lemma tendstoInDistribution_fixed_comp_hasLaw
    {ι J Ω' : Type*} {Ω : J → Type*} [Fintype ι]
    [∀ j, MeasurableSpace (Ω j)] {P : (j : J) → Measure (Ω j)}
    [∀ j, IsProbabilityMeasure (P j)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter J} {r : J → ℕ} {N : (j : J) → Ω j → (ι → ℕ)} {W : Ω' → ℝ}
    {p : StdSimplex ℝ≥0 ι} {f : ℕ → (ι → ℕ) → ℝ}
    (hf : ∀ n, Measurable (f n))
    (hcanon :
      let _ := fun n ↦ isProbabilityMeasure_multinomialMeasure n p
      let _ := isProb_chiSq_card p
      TendstoInDistribution (fun n k ↦ f n k) atTop (id : ℝ → ℝ)
        (fun n ↦ multinomialMeasure n p) (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)))
    (hr : Tendsto r l atTop)
    (hN : ∀ j, HasLaw (N j) (multinomialMeasure (r j) p) (P j))
    (hW : HasLaw W (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) P') :
    TendstoInDistribution (fun j ω ↦ f (r j) (N j ω)) l W P P' := by
  let _ := fun n ↦ isProbabilityMeasure_multinomialMeasure n p
  let _ := isProb_chiSq_card p
  have hcomp := hcanon.comp_tendsto hr
  refine ⟨fun j ↦ (hf (r j)).comp_aemeasurable (hN j).aemeasurable, hW.aemeasurable, ?_⟩
  have hmap_eq :
      (fun j ↦ (⟨(P j).map fun ω ↦ f (r j) (N j ω), inferInstance⟩ : ProbabilityMeasure ℝ)) =
        fun j ↦ ⟨(multinomialMeasure (r j) p).map (f (r j)), inferInstance⟩ := by
    funext j; refine Subtype.ext ?_; dsimp only
    rw [← (hN j).map_eq, AEMeasurable.map_map_of_aemeasurable (hf (r j)).aemeasurable
      (hN j).aemeasurable]
    rfl
  have hlim_eq : (⟨P'.map W, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)).map id, inferInstance⟩ :=
    Subtype.ext (by dsimp only; rw [Measure.map_id, hW.map_eq])
  rw [hmap_eq, hlim_eq]; exact hcomp.tendsto

end Helpers

/-! ### Part 1: Multinomial Cell-Ratio Concentration and Local Neighborhood Approximation -/

section ConcentrationAndTaylor

/-- Exact variance and upper bound of a multinomial cell count under `multinomialMeasure n p`:
`Var[N ↦ (N i : ℝ); multinomialMeasure n p] = n * p_i * (1 - p_i) ≤ n * p_i`. -/
theorem multinomialMeasure_variance_cast_apply {ι : Type*} [Fintype ι]
    (n : ℕ) (p : StdSimplex ℝ≥0 ι) (i : ι) :
    let _ := isProbabilityMeasure_multinomialMeasure n p
    Var[fun N : ι → ℕ ↦ (N i : ℝ); multinomialMeasure n p] =
        (n : ℝ) * (p.weights i : ℝ) * (1 - (p.weights i : ℝ)) ∧
      ∫ N : ι → ℕ, ((N i : ℝ) - (n : ℝ) * (p.weights i : ℝ)) ^ 2 ∂multinomialMeasure n p =
        (n : ℝ) * (p.weights i : ℝ) * (1 - (p.weights i : ℝ)) ∧
      Var[fun N : ι → ℕ ↦ (N i : ℝ); multinomialMeasure n p] ≤ (n : ℝ) * (p.weights i : ℝ) := by
  classical
  let μ := multinomialMeasure n p
  let _ := isProbabilityMeasure_multinomialMeasure n p
  have hmeas : Measurable (fun N : ι → ℕ ↦ (N i : ℝ)) :=
    measurable_from_nat.comp (measurable_pi_apply i)
  have hvar : Var[fun N : ι → ℕ ↦ (N i : ℝ); μ] =
      (n : ℝ) * (p.weights i : ℝ) * (1 - (p.weights i : ℝ)) := by
    rw [← covariance_self hmeas.aemeasurable, covariance_cast_apply_multinomialMeasure]
    simp only [↓reduceIte]; ring
  have hint : ∫ N : ι → ℕ, ((N i : ℝ) - (n : ℝ) * (p.weights i : ℝ)) ^ 2 ∂μ =
      (n : ℝ) * (p.weights i : ℝ) * (1 - (p.weights i : ℝ)) := by
    rw [← hvar, variance_eq_integral hmeas.aemeasurable, integral_cast_apply_multinomialMeasure]
  have hle : Var[fun N : ι → ℕ ↦ (N i : ℝ); μ] ≤ (n : ℝ) * (p.weights i : ℝ) := by
    rw [hvar]
    have h1 : 1 - (p.weights i : ℝ) ≤ 1 := by linarith [(p.weights i).coe_nonneg]
    exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg n) (p.weights i).coe_nonneg) h1
  exact ⟨hvar, hint, hle⟩

/-- Chebyshev and union bound on uniform relative cell-ratio deviations under
`multinomialMeasure n p`:
`P {N | ∃ i, δ < |N i / (n p_i) - 1|} ≤ ∑ i, (1 - p_i) / (n * p_i * δ^2)`. -/
theorem multinomialMeasure_real_exists_abs_div_sub_one_gt_le {ι : Type*} [Fintype ι]
    {n : ℕ} (hn : n ≠ 0) {p : StdSimplex ℝ≥0 ι} (hp : ∀ i, 0 < p.weights i)
    {δ : ℝ} (hδ : 0 < δ) :
    (multinomialMeasure n p).real
        {N : ι → ℕ | ∃ i, δ < |(N i : ℝ) / ((n : ℝ) * (p.weights i : ℝ)) - 1|} ≤
      ∑ i : ι, (1 - (p.weights i : ℝ)) / ((n : ℝ) * (p.weights i : ℝ) * δ ^ 2) := by
  classical
  let μ := multinomialMeasure n p
  let _ := isProbabilityMeasure_multinomialMeasure n p
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsingle (i : ι) :
      μ.real {N : ι → ℕ | δ < |(N i : ℝ) / ((n : ℝ) * (p.weights i : ℝ)) - 1|} ≤
        (1 - (p.weights i : ℝ)) / ((n : ℝ) * (p.weights i : ℝ) * δ ^ 2) := by
    have hpi : (0 : ℝ) < p.weights i := NNReal.coe_pos.mpr (hp i)
    have hnp : 0 < (n : ℝ) * (p.weights i : ℝ) := mul_pos hn_pos hpi
    have hc : 0 < δ * ((n : ℝ) * (p.weights i : ℝ)) := mul_pos hδ hnp
    have hsub : {N : ι → ℕ | δ < |(N i : ℝ) / ((n : ℝ) * (p.weights i : ℝ)) - 1|} ⊆
        {N : ι → ℕ | δ * ((n : ℝ) * (p.weights i : ℝ)) ≤
          |(N i : ℝ) - μ[fun M : ι → ℕ ↦ (M i : ℝ)]|} := by
      intro N hN
      simp only [Set.mem_ofPred_eq] at hN ⊢
      rw [integral_cast_apply_multinomialMeasure]
      have hlt : δ * ((n : ℝ) * (p.weights i : ℝ)) <
          |(N i : ℝ) - (n : ℝ) * (p.weights i : ℝ)| := by
        calc
          δ * ((n : ℝ) * (p.weights i : ℝ))
            < |(N i : ℝ) / ((n : ℝ) * (p.weights i : ℝ)) - 1| *
                ((n : ℝ) * (p.weights i : ℝ)) := mul_lt_mul_of_pos_right hN hnp
          _ = |((N i : ℝ) / ((n : ℝ) * (p.weights i : ℝ)) - 1) *
                ((n : ℝ) * (p.weights i : ℝ))| := by rw [abs_mul, abs_of_pos hnp]
          _ = |(N i : ℝ) - (n : ℝ) * (p.weights i : ℝ)| := by congr 1; field_simp [hnp.ne']
      exact hlt.le
    have hmem : MemLp (fun N : ι → ℕ ↦ (N i : ℝ)) 2 μ :=
      (memLp_two_iff_integrable_sq
        (measurable_from_nat.comp (measurable_pi_apply i)).aestronglyMeasurable).mpr
        (integrable_multinomialMeasure _ n p)
    have hcheb := meas_ge_le_variance_div_sq hmem hc
    have hcheb_real : μ.real {N : ι → ℕ | δ * ((n : ℝ) * (p.weights i : ℝ)) ≤
        |(N i : ℝ) - μ[fun M : ι → ℕ ↦ (M i : ℝ)]|} ≤
        Var[fun N : ι → ℕ ↦ (N i : ℝ); μ] / (δ * ((n : ℝ) * (p.weights i : ℝ))) ^ 2 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      rw [← measureReal_def,
        ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at h1
      exact h1
    have hvar := (multinomialMeasure_variance_cast_apply n p i).1
    have hratio : Var[fun N : ι → ℕ ↦ (N i : ℝ); μ] / (δ * ((n : ℝ) * (p.weights i : ℝ))) ^ 2 =
        (1 - (p.weights i : ℝ)) / ((n : ℝ) * (p.weights i : ℝ) * δ ^ 2) := by
      rw [hvar]; field_simp [hn_pos.ne', hpi.ne', hδ.ne']
    exact (measureReal_mono hsub).trans (hcheb_real.trans_eq hratio)
  have hunion : {N : ι → ℕ | ∃ i, δ < |(N i : ℝ) / ((n : ℝ) * (p.weights i : ℝ)) - 1|} =
      ⋃ i ∈ (Finset.univ : Finset ι),
        {N : ι → ℕ | δ < |(N i : ℝ) / ((n : ℝ) * (p.weights i : ℝ)) - 1|} := by
    ext N; simp
  rw [hunion]
  exact (measureReal_biUnion_finset_le Finset.univ fun i : ι ↦
    {N : ι → ℕ | δ < |(N i : ℝ) / ((n : ℝ) * (p.weights i : ℝ)) - 1|}).trans
    (Finset.sum_le_sum fun i _ ↦ hsingle i)

/-- Simplified uniform Chebyshev–union bound when every cell weight is bounded below by
`0 < p₀ ≤ p.weights i`:
`P {N | ∃ i, δ < |N i / (n p_i) - 1|} ≤ Fintype.card ι / (n * p₀ * δ^2)`. -/
theorem multinomialMeasure_real_exists_abs_div_sub_one_gt_le_card_div {ι : Type*} [Fintype ι]
    {n : ℕ} (hn : n ≠ 0) {p : StdSimplex ℝ≥0 ι} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hle : ∀ i, p₀ ≤ (p.weights i : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    (multinomialMeasure n p).real
        {N : ι → ℕ | ∃ i, δ < |(N i : ℝ) / ((n : ℝ) * (p.weights i : ℝ)) - 1|} ≤
      (Fintype.card ι : ℝ) / ((n : ℝ) * p₀ * δ ^ 2) := by
  have hp : ∀ i, 0 < p.weights i := fun i ↦ NNReal.coe_pos.mp (hp₀.trans_le (hle i))
  have h1 := multinomialMeasure_real_exists_abs_div_sub_one_gt_le hn hp hδ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hterm (i : ι) :
      (1 - (p.weights i : ℝ)) / ((n : ℝ) * (p.weights i : ℝ) * δ ^ 2) ≤
        1 / ((n : ℝ) * p₀ * δ ^ 2) := by
    have hnum : 1 - (p.weights i : ℝ) ≤ 1 := by linarith [(p.weights i).coe_nonneg]
    have hden_pos : 0 < (n : ℝ) * p₀ * δ ^ 2 := by positivity
    have hden_le : (n : ℝ) * p₀ * δ ^ 2 ≤ (n : ℝ) * (p.weights i : ℝ) * δ ^ 2 := by
      gcongr; exact hle i
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left zero_le_one hden_pos hden_le)
  calc
    (multinomialMeasure n p).real
        {N : ι → ℕ | ∃ i, δ < |(N i : ℝ) / ((n : ℝ) * (p.weights i : ℝ)) - 1|}
      ≤ ∑ i : ι, (1 - (p.weights i : ℝ)) / ((n : ℝ) * (p.weights i : ℝ) * δ ^ 2) := h1
    _ ≤ ∑ _i : ι, 1 / ((n : ℝ) * p₀ * δ ^ 2) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (Fintype.card ι : ℝ) / ((n : ℝ) * p₀ * δ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]

/-- Exact expectation of `Statistics.pearsonChiSquaredStat` under `multinomialMeasure n p` for
`n ≠ 0` and strictly positive cell weights, equal to `Fintype.card ι - 1`. -/
theorem integral_pearsonChiSquaredStat_multinomialMeasure {ι : Type*} [Fintype ι]
    {n : ℕ} (hn : n ≠ 0) {p : StdSimplex ℝ≥0 ι} (hp : ∀ i, 0 < p.weights i) :
    ∫ N : ι → ℕ, pearsonChiSquaredStat n N (fun i ↦ (p.weights i : ℝ)) ∂multinomialMeasure n p =
      (Fintype.card ι : ℝ) - 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  simp_rw [pearsonChiSquaredStat_def]
  rw [integral_finsetSum _ fun i _ ↦ integrable_multinomialMeasure _ n p]
  have hterm (i : ι) :
      ∫ N : ι → ℕ, ((N i : ℝ) - (n : ℝ) * (p.weights i : ℝ)) ^ 2 /
          ((n : ℝ) * (p.weights i : ℝ)) ∂multinomialMeasure n p =
        1 - (p.weights i : ℝ) := by
    have hpi : (0 : ℝ) < p.weights i := NNReal.coe_pos.mpr (hp i)
    rw [integral_div, (multinomialMeasure_variance_cast_apply n p i).2.1]
    field_simp [hn_pos.ne', hpi.ne']
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one,
    (by exact_mod_cast p.total_of_fintype : ∑ i, (p.weights i : ℝ) = 1)]

/-- Markov tail bound for `Statistics.pearsonChiSquaredStat` under `multinomialMeasure n p`:
for `n ≠ 0`, `∀ i, 0 < p.weights i`, and `0 < M`,
`(multinomialMeasure n p).real {N | M ≤ pearsonChiSquaredStat n N p} ≤ (Fintype.card ι - 1) / M`. -/
theorem multinomialMeasure_real_pearsonChiSquaredStat_ge_le {ι : Type*} [Fintype ι]
    {n : ℕ} (hn : n ≠ 0) {p : StdSimplex ℝ≥0 ι} (hp : ∀ i, 0 < p.weights i)
    {M : ℝ} (hM : 0 < M) :
    (multinomialMeasure n p).real
        {N : ι → ℕ | M ≤ pearsonChiSquaredStat n N (fun i ↦ (p.weights i : ℝ))} ≤
      ((Fintype.card ι : ℝ) - 1) / M := by
  let _ := isProbabilityMeasure_multinomialMeasure n p
  have hint := integrable_multinomialMeasure
    (fun N : ι → ℕ ↦ pearsonChiSquaredStat n N (fun i ↦ (p.weights i : ℝ))) n p
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun N ↦ pearsonChiSquaredStat_nonneg fun i ↦ (p.weights i).coe_nonneg) hint M
  rw [integral_pearsonChiSquaredStat_multinomialMeasure hn hp] at hmark
  exact (le_div_iff₀' hM).mpr hmark

/-- Finiteness of
`InformationTheory.chiSqDiv (empiricalCategoricalMeasure n N) (categoricalMeasure p)`
whenever all weights `p.weights i` are strictly positive. -/
theorem chiSqDiv_empiricalCategoricalMeasure_ne_top {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (n : ℕ) (N : ι → ℕ) (p : StdSimplex ℝ≥0 ι) (hp : ∀ i, 0 < p.weights i) :
    InformationTheory.chiSqDiv (empiricalCategoricalMeasure n N) (categoricalMeasure p) ≠ ⊤ := by
  have hp_sing (i : ι) : categoricalMeasure p {i} ≠ 0 := by
    rw [categoricalMeasure_singleton]; exact ENNReal.coe_ne_zero.mpr (hp i).ne'
  rw [InformationTheory.chiSqDiv_of_ac
    (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hp_sing), lintegral_fintype]
  exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)

/-- On `{N | ∑ i, N i = n ∧ ∀ i, |N i / (n p_i) - 1| ≤ δ}` with `0 < δ < 1`, `n ≠ 0`, and any
`ε > 0`, the empirical categorical measure lies in `IsInLocalQuasiEps ε (δ / ε) (δ / ε)` around
`categoricalMeasure p`, with `0 < 1 - (δ / ε) * ε`. -/
theorem isInLocalQuasiEps_empiricalCategoricalMeasure {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {n : ℕ} (hn : n ≠ 0) {N : ι → ℕ} {p : StdSimplex ℝ≥0 ι} (hp : ∀ i, 0 < p.weights i)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε)
    (hrel : ∀ i, |(N i : ℝ) / ((n : ℝ) * (p.weights i : ℝ)) - 1| ≤ δ) :
    IsInLocalQuasiEps ε (δ / ε) (δ / ε)
        (empiricalCategoricalMeasure n N) (categoricalMeasure p) ∧
      0 < 1 - (δ / ε) * ε := by
  set μ := empiricalCategoricalMeasure n N
  set ν := categoricalMeasure p
  have hp_sing (i : ι) : ν {i} ≠ 0 := by
    rw [categoricalMeasure_singleton]; exact ENNReal.coe_ne_zero.mpr (hp i).ne'
  have hPQ : μ ≪ ν := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hp_sing
  have hrn (i : ι) : (μ.rnDeriv ν i).toReal = (N i : ℝ) / ((n : ℝ) * (p.weights i : ℝ)) := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hp_sing i)
      (by rw [categoricalMeasure_singleton]; exact ENNReal.coe_ne_top), ENNReal.toReal_div]
    simp only [μ, ν, empiricalCategoricalMeasure_singleton, categoricalMeasure_singleton,
      ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity : 0 ≤ (N i : ℝ) / (n : ℝ))]
    rw [div_div]
  have hae : ∀ᵐ i ∂ν,
      -(δ / ε) ≤ relPerturb ε μ ν i ∧ relPerturb ε μ ν i ≤ δ / ε := by
    refine ae_of_all _ fun i ↦ abs_le.mp ?_
    rw [relPerturb_def, abs_mul, abs_inv, abs_of_pos hε, hrn i, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hrel i) hε.le
  refine ⟨⟨hε, div_pos hδ0 hε, div_pos hδ0 hε, hPQ,
    chiSqDiv_empiricalCategoricalMeasure_ne_top n N p hp, hae⟩, ?_⟩
  rw [div_mul_cancel₀ _ hε.ne']; linarith

/-- Under `IsD2Generator g` and right-continuity `Tendsto g (𝓝[>] 0) (𝓝 (g 0))`, the empirical
$f$-divergence `InformationTheory.fDiv g (empiricalCategoricalMeasure n N) (categoricalMeasure p)`
is finite whenever `n ≠ 0`, `∑ i, N i = n`, and `∀ i, 0 < p.weights i` (even if some `N i = 0`). -/
theorem fDiv_empiricalCategoricalMeasure_ne_top {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {g : ℝ → ℝ} (hg : IsD2Generator g) (hg0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)))
    {n : ℕ} (hn : n ≠ 0) {N : ι → ℕ} (hN : ∑ i, N i = n)
    {p : StdSimplex ℝ≥0 ι} (hp : ∀ i, 0 < p.weights i) :
    InformationTheory.fDiv g (empiricalCategoricalMeasure n N) (categoricalMeasure p) ≠ ⊤ := by
  let _ : IsProbabilityMeasure (empiricalCategoricalMeasure n N) :=
    isProbabilityMeasure_empiricalCategoricalMeasure hn hN
  have hp_sing (i : ι) : categoricalMeasure p {i} ≠ 0 := by
    rw [categoricalMeasure_singleton]; exact ENNReal.coe_ne_zero.mpr (hp i).ne'
  have hPQ : empiricalCategoricalMeasure n N ≪ categoricalMeasure p :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hp_sing
  rw [fDiv_eq_lintegral_ofReal_sub_deriv hg hPQ (Or.inl hg0), lintegral_fintype]
  exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)

/-- On a single-category type (`[Subsingleton ι]`), any count vector with `∑ i, N i = n` (`n ≠ 0`)
yields `empiricalCategoricalMeasure n N = categoricalMeasure p`, hence `fDiv g = 0`. -/
theorem fDiv_empiricalCategoricalMeasure_eq_zero_of_subsingleton {ι : Type*} [Fintype ι]
    [Subsingleton ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {g : ℝ → ℝ} (hg1 : g 1 = 0) {n : ℕ} (hn : n ≠ 0) {N : ι → ℕ} (hN : ∑ i, N i = n)
    (p : StdSimplex ℝ≥0 ι) :
    empiricalCategoricalMeasure n N = categoricalMeasure p ∧
      InformationTheory.fDiv g (empiricalCategoricalMeasure n N) (categoricalMeasure p) = 0 := by
  have heq : empiricalCategoricalMeasure n N = categoricalMeasure p := by
    refine Measure.ext_of_singleton fun i ↦ ?_
    have huniv : (Finset.univ : Finset ι) = {i} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ i, fun j _ ↦ Subsingleton.elim j i⟩
    have hNi : N i = n := by rw [← hN, ← Finset.sum_singleton N i, ← huniv]
    have htot : ∑ j : ι, (p.weights j : ℝ≥0∞) = 1 := by exact_mod_cast p.total_of_fintype
    have hsum1 : ∑ j : ι, (p.weights j : ℝ≥0∞) = (p.weights i : ℝ≥0∞) := by
      rw [← Finset.sum_singleton (fun j ↦ (p.weights j : ℝ≥0∞)) i, ← huniv]
    have hpi : (p.weights i : ℝ≥0∞) = 1 := hsum1.symm.trans htot
    rw [empiricalCategoricalMeasure_singleton, categoricalMeasure_singleton, hNi,
      div_self (Nat.cast_ne_zero.mpr hn), ENNReal.ofReal_one, hpi]
  rw [heq]
  exact ⟨rfl, InformationTheory.fDiv_self hg1 (categoricalMeasure p)⟩

/-- Deterministic Taylor approximation error bound on the good event `δ ≤ 1 / 2`: for any
`IsD2Generator g` with `0 < iteratedDeriv 2 g 1` and uniform third-derivative bound `K` on
`[1 / 2, 3 / 2]`,
`|(2 * n / g''(1)) * D_g(μ_hat, ν) - T| ≤ (K / (3 * g''(1))) * δ * T`. -/
theorem abs_scaled_fDiv_sub_pearsonChiSquaredStat_le {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {g : ℝ → ℝ} (hg : IsD2Generator g) (hg2 : 0 < iteratedDeriv 2 g 1)
    {K : ℝ} (hK : ∀ θ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), |iteratedDeriv 3 g θ| ≤ K)
    {n : ℕ} (hn : n ≠ 0) {N : ι → ℕ} (hN : ∑ i, N i = n)
    {p : StdSimplex ℝ≥0 ι} (hp : ∀ i, 0 < p.weights i)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hrel : ∀ i, |(N i : ℝ) / ((n : ℝ) * (p.weights i : ℝ)) - 1| ≤ δ) :
    |(2 * (n : ℝ) / iteratedDeriv 2 g 1) *
        (InformationTheory.fDiv g (empiricalCategoricalMeasure n N)
          (categoricalMeasure p)).toReal -
      pearsonChiSquaredStat n N (fun i ↦ (p.weights i : ℝ))| ≤
      (K / (3 * iteratedDeriv 2 g 1)) * δ *
        pearsonChiSquaredStat n N (fun i ↦ (p.weights i : ℝ)) := by
  set μ := empiricalCategoricalMeasure n N
  set ν := categoricalMeasure p
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_empiricalCategoricalMeasure hn hN
  have hchi_eq := mul_toReal_chiSqDiv_empiricalCategoricalMeasure n N p hn hp
  change (n : ℝ) * chiSqDivReal μ ν = pearsonChiSquaredStat n N (fun i ↦ (p.weights i : ℝ))
    at hchi_eq
  rcases (chiSqDivReal_nonneg μ ν).eq_or_lt with h0 | hpos
  · have hT0 : pearsonChiSquaredStat n N (fun i ↦ (p.weights i : ℝ)) = 0 := by
      rw [← hchi_eq, ← h0, mul_zero]
    have hfin : InformationTheory.chiSqDiv μ ν ≠ ⊤ :=
      chiSqDiv_empiricalCategoricalMeasure_ne_top n N p hp
    have hchi0 : InformationTheory.chiSqDiv μ ν = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp h0.symm).resolve_right hfin
    have hμν : μ = ν := InformationTheory.chiSqDiv_eq_zero_iff.mp hchi0
    have hf0 : (InformationTheory.fDiv g μ ν).toReal = 0 := by
      rw [hμν, InformationTheory.fDiv_self hg.one ν, ENNReal.toReal_zero]
    rw [hf0, hT0, mul_zero, sub_zero, abs_zero, mul_zero]
  · obtain ⟨hloc, hmε⟩ := isInLocalQuasiEps_empiricalCategoricalMeasure hn hp hδ0
      (lt_of_le_of_lt hδ_half (by norm_num)) one_pos hrel
    rw [div_one] at hloc hmε
    have hsub : Set.Ioo (1 - δ * 1) (1 + δ * 1) ⊆ Set.Icc (1 / 2 : ℝ) (3 / 2) :=
      fun θ hθ ↦ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hgamma1 := abs_gammaSup_le_and_abs_gammaInf_le one_pos hloc.pos_m hloc.pos_M
      fun θ hθ ↦ hK θ (hsub hθ)
    rw [max_self] at hgamma1
    let g₂ : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    obtain ⟨hg₂_d2, hg₂_2, hg₂_3⟩ := isD2Generator_sub_one_sq
    have hgamma2 := gammaSup_gammaInf_eq_zero_of_thirdDeriv_eq_zero one_pos hloc.pos_m hloc.pos_M
      fun θ _ ↦ hg₂_3 θ
    have hratio := local_fDiv_ratio_bounds hg hg₂_d2 hg2 (by rw [hg₂_2]; norm_num) hloc hmε hpos
      (cBar₁ := -(δ * K / (3 * iteratedDeriv 2 g 1)))
      (c₁ := δ * K / (3 * iteratedDeriv 2 g 1)) (cBar₂ := 0) (c₂ := 0) (by norm_num)
      (by
        rw [one_mul, ← neg_div]
        exact div_le_div_of_nonneg_right (neg_le_of_abs_le hgamma1.2) (by positivity))
      (by
        rw [one_mul]
        exact div_le_div_of_nonneg_right ((le_abs_self _).trans hgamma1.1) (by positivity))
      (by rw [hgamma2.2, mul_zero, zero_div]) (by rw [hgamma2.1, mul_zero, zero_div])
    have hg₂_eq : (InformationTheory.fDiv g₂ μ ν).toReal = chiSqDivReal μ ν :=
      (chiSqDivReal_eq_toReal_fDiv_sub_one_sq μ ν).symm
    rw [hg₂_eq, hg₂_2, add_zero, one_mul] at hratio
    have h1 := (le_div_iff₀ hpos).mp hratio.1
    have h2 := (div_le_iff₀ hpos).mp hratio.2
    have hscale1 := mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ 2 * (n : ℝ) / iteratedDeriv 2 g 1)
    have hscale2 := mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ 2 * (n : ℝ) / iteratedDeriv 2 g 1)
    have hlo_eq : (2 * (n : ℝ) / iteratedDeriv 2 g 1) *
        ((1 + -(δ * K / (3 * iteratedDeriv 2 g 1))) * iteratedDeriv 2 g 1 / 2 *
          chiSqDivReal μ ν) =
        (1 - (K / (3 * iteratedDeriv 2 g 1)) * δ) *
          pearsonChiSquaredStat n N (fun i ↦ (p.weights i : ℝ)) := by
      rw [← hchi_eq]; field_simp [hg2.ne']; ring
    have hhi_eq : (2 * (n : ℝ) / iteratedDeriv 2 g 1) *
        ((1 + δ * K / (3 * iteratedDeriv 2 g 1)) * iteratedDeriv 2 g 1 / 2 *
          chiSqDivReal μ ν) =
        (1 + (K / (3 * iteratedDeriv 2 g 1)) * δ) *
          pearsonChiSquaredStat n N (fun i ↦ (p.weights i : ℝ)) := by
      rw [← hchi_eq]; field_simp [hg2.ne']
    rw [hlo_eq] at hscale1
    rw [hhi_eq] at hscale2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For fixed strictly positive `p : StdSimplex ℝ≥0 ι` and `g` with `IsD2Generator g` and
`0 < iteratedDeriv 2 g 1`, the discrepancy between `(2 n / g''(1)) * D_g(μ_hat, ν)` and
`pearsonChiSquaredStat n N p` converges to `0` in probability under `multinomialMeasure n p`. -/
theorem tendsto_measureReal_scaled_fDiv_sub_pearsonChiSquaredStat_ge {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : StdSimplex ℝ≥0 ι) (hp : ∀ i, 0 < p.weights i)
    {g : ℝ → ℝ} (hg : IsD2Generator g) (hg2 : 0 < iteratedDeriv 2 g 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (multinomialMeasure n p).real
      {N : ι → ℕ | ε ≤
        |(2 * (n : ℝ) / iteratedDeriv 2 g 1) *
            (InformationTheory.fDiv g (empiricalCategoricalMeasure n N)
              (categoricalMeasure p)).toReal -
          pearsonChiSquaredStat n N (fun i ↦ (p.weights i : ℝ))|})
      atTop (𝓝 0) := by
  classical
  obtain ⟨K, hK_pos, hK⟩ := exists_pos_bound_thirdDeriv_Icc hg
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr p.nonempty) (fun i : ι ↦ (p.weights i : ℝ))
  let pMin : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr p.nonempty)
    fun i ↦ (p.weights i : ℝ)
  have hpMin_pos : 0 < pMin := by dsimp only [pMin]; rw [hi₀]; exact NNReal.coe_pos.mpr (hp i₀)
  have hpMin_le : ∀ i : ι, pMin ≤ (p.weights i : ℝ) :=
    fun i ↦ Finset.inf'_le (fun j : ι ↦ (p.weights j : ℝ)) (Finset.mem_univ i)
  let c_g : ℝ := K / (3 * iteratedDeriv 2 g 1)
  have hcg_pos : 0 < c_g := by positivity
  rw [Metric.tendsto_nhds]
  intro η hη
  let M : ℝ := max 1 (((Fintype.card ι : ℝ) - 1) / (η / 3) + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_bd : ((Fintype.card ι : ℝ) - 1) / M < η / 3 := by
    have hcard_ge : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 :=
      sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos_iff.mpr p.nonempty)
    have hM_gt : ((Fintype.card ι : ℝ) - 1) / (η / 3) < M :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    rw [div_lt_iff₀ hM_pos]
    have h1 := (div_lt_iff₀ (by positivity : 0 < η / 3)).mp hM_gt
    linarith
  let N₀ : ℕ := max 16 (max (Nat.ceil ((3 * (Fintype.card ι : ℝ) / (pMin * η)) ^ 2 + 1))
    (Nat.ceil ((c_g * M / ε) ^ 4 + 1)))
  filter_upwards [eventually_ge_atTop N₀] with n hn_ge
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn_ne : n ≠ 0 := by omega
  have hn_real16 : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  let δ : ℝ := (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹
  have hsqrt_ge4 : 4 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith)
  have hssqrt_ge2 : 2 ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
  have hδ_pos : 0 < δ := inv_pos.mpr (by linarith)
  have hδ_half : δ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hδ_sq : (n : ℝ) * δ ^ 2 = Real.sqrt (n : ℝ) := by
    have h1 : (Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 = Real.sqrt (n : ℝ) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    calc
      (n : ℝ) * δ ^ 2 = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ))⁻¹ := by
          dsimp only [δ]; rw [inv_pow, h1, h2]
      _ = Real.sqrt (n : ℝ) := by field_simp [(by linarith : Real.sqrt (n : ℝ) ≠ 0)]
  have hcheb_bd : (Fintype.card ι : ℝ) / ((n : ℝ) * pMin * δ ^ 2) < η / 3 := by
    have hn_gt : (3 * (Fintype.card ι : ℝ) / (pMin * η)) ^ 2 < n := by
      have hceil := Nat.le_ceil ((3 * (Fintype.card ι : ℝ) / (pMin * η)) ^ 2 + 1)
      have hle : Nat.ceil ((3 * (Fintype.card ι : ℝ) / (pMin * η)) ^ 2 + 1) ≤ n :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge
      linarith [hceil.trans (Nat.cast_le.mpr hle)]
    have hsqrt_gt : 3 * (Fintype.card ι : ℝ) / (pMin * η) < Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * (Fintype.card ι : ℝ) / (pMin * η))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hn_gt
    rw [mul_right_comm, hδ_sq, div_lt_iff₀ (mul_pos (by linarith) hpMin_pos)]
    have h1 := (div_lt_iff₀ (mul_pos hpMin_pos hη)).mp hsqrt_gt
    nlinarith
  have hcg_bd : c_g * δ * M < ε := by
    have hn_gt : (c_g * M / ε) ^ 4 < n := by
      have hceil := Nat.le_ceil ((c_g * M / ε) ^ 4 + 1)
      have hle : Nat.ceil ((c_g * M / ε) ^ 4 + 1) ≤ n :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_ge
      linarith [hceil.trans (Nat.cast_le.mpr hle)]
    have hpow4 : ((c_g * M / ε) ^ 2) ^ 2 = (c_g * M / ε) ^ 4 := by ring
    have h1 : (c_g * M / ε) ^ 2 < Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (sq_nonneg (c_g * M / ε))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (hpow4.symm ▸ hn_gt)
    have h2 : c_g * M / ε < Real.sqrt (Real.sqrt (n : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ c_g * M / ε)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
    have h3 : c_g * M < Real.sqrt (Real.sqrt (n : ℝ)) * ε := (div_lt_iff₀ hε).mp h2
    rw [show c_g * δ * M = (c_g * M) / Real.sqrt (Real.sqrt (n : ℝ)) by dsimp only [δ]; ring,
      div_lt_iff₀ (by linarith)]
    linarith
  let A : Set (ι → ℕ) := {N | ∑ i, N i ≠ n}
  let B : Set (ι → ℕ) := {N | ∃ i, δ < |(N i : ℝ) / ((n : ℝ) * (p.weights i : ℝ)) - 1|}
  let C : Set (ι → ℕ) := {N | M ≤ pearsonChiSquaredStat n N (fun i ↦ (p.weights i : ℝ))}
  let E : Set (ι → ℕ) := {N | ε ≤
    |(2 * (n : ℝ) / iteratedDeriv 2 g 1) *
        (InformationTheory.fDiv g (empiricalCategoricalMeasure n N)
          (categoricalMeasure p)).toReal -
      pearsonChiSquaredStat n N (fun i ↦ (p.weights i : ℝ))|}
  have hE_sub : E ⊆ A ∪ (B ∪ C) := by
    intro N hN
    by_contra hnot
    simp only [Set.mem_union, not_or, A, B, C, Set.mem_ofPred_eq, not_ne_iff, not_exists,
      not_lt, not_le] at hnot
    have hbd := abs_scaled_fDiv_sub_pearsonChiSquaredStat_le hg hg2 hK hn_ne hnot.1 hp
      hδ_pos hδ_half hnot.2.1
    have hlt : |(2 * (n : ℝ) / iteratedDeriv 2 g 1) *
        (InformationTheory.fDiv g (empiricalCategoricalMeasure n N)
          (categoricalMeasure p)).toReal -
        pearsonChiSquaredStat n N (fun i ↦ (p.weights i : ℝ))| < ε :=
      hbd.trans_lt ((mul_le_mul_of_nonneg_left hnot.2.2.le (by positivity)).trans_lt hcg_bd)
    exact hlt.not_ge hN
  let _ := isProbabilityMeasure_multinomialMeasure n p
  have hA0 : (multinomialMeasure n p).real A = 0 := by
    rw [measureReal_def, ae_iff.mp (ae_sum_eq_multinomialMeasure n p), ENNReal.toReal_zero]
  have hB_lt : (multinomialMeasure n p).real B < η / 3 :=
    (multinomialMeasure_real_exists_abs_div_sub_one_gt_le_card_div hn_ne hpMin_pos
      hpMin_le hδ_pos).trans_lt hcheb_bd
  have hC_lt : (multinomialMeasure n p).real C < η / 3 :=
    (multinomialMeasure_real_pearsonChiSquaredStat_ge_le hn_ne hp hM_pos).trans_lt hM_bd
  have hE_le : (multinomialMeasure n p).real E ≤
      (multinomialMeasure n p).real A +
        ((multinomialMeasure n p).real B + (multinomialMeasure n p).real C) :=
    (measureReal_mono hE_sub).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  change (multinomialMeasure n p).real E < η
  linarith

end ConcentrationAndTaylor

/-! ### Section VI, Corollary 3: Fixed-Cell $f$-Divergence Asymptotics -/

section CorollaryThree

/-- **Corollary 3 (canonical multinomial law)**: for any finite category type `ι`, strictly
positive null cell probabilities `p : StdSimplex ℝ≥0 ι`, and $D_2$ generator `g` with
`0 < iteratedDeriv 2 g 1` and `Tendsto g (𝓝[>] 0) (𝓝 (g 0))`, the scaled empirical
$f$-divergence `(2 n / g''(1)) * D_g(μ_hat, categoricalMeasure p)` converges in distribution as
`n → ∞` to `chiSquaredMeasure (Fintype.card ι - 1)` (including the degenerate `|ι| = 1` case). -/
theorem tendstoInDistribution_scaled_fDiv_multinomialMeasure {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : StdSimplex ℝ≥0 ι) (hp : ∀ i, 0 < p.weights i)
    {g : ℝ → ℝ} (hg : IsD2Generator g) (hg2 : 0 < iteratedDeriv 2 g 1)
    (hg0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0))) :
    let _ := fun n ↦ isProbabilityMeasure_multinomialMeasure n p
    let _ := isProbabilityMeasure_chiSquaredMeasure (k := (Fintype.card ι : ℝ) - 1)
      (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos_iff.mpr p.nonempty))
    TendstoInDistribution
      (fun (n : ℕ) (N : ι → ℕ) ↦
        (2 * (n : ℝ) / iteratedDeriv 2 g 1) *
          (InformationTheory.fDiv g (empiricalCategoricalMeasure n N)
            (categoricalMeasure p)).toReal)
      atTop (id : ℝ → ℝ) (fun n ↦ multinomialMeasure n p)
      (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) := by
  let _ := fun n ↦ isProbabilityMeasure_multinomialMeasure n p
  let _ := isProb_chiSq_card p
  have _ : ∀ᶠ n : ℕ in atTop, ∀ᵐ N ∂multinomialMeasure n p,
      InformationTheory.fDiv g (empiricalCategoricalMeasure n N) (categoricalMeasure p) ≠ ⊤ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    filter_upwards [ae_sum_eq_multinomialMeasure n p] with N hN
    exact fDiv_empiricalCategoricalMeasure_ne_top hg hg0 (by omega) hN hp
  refine tendstoInDistribution_of_tendsto_measure_dist_ge
    (tendstoInDistribution_pearsonChiSquaredStat_multinomialMeasure p hp)
    (fun n ↦ (measurable_of_countable _).aemeasurable) fun ε hε ↦ ?_
  simpa only [Real.dist_eq] using
    tendsto_measureReal_scaled_fDiv_sub_pearsonChiSquaredStat_ge p hp hg hg2 hε

/-- **Corollary 3 (general `HasLaw` form)**: along any filter `l` with `r j → atTop` and
`HasLaw (N j) (multinomialMeasure (r j) p) (P j)`, the scaled empirical $f$-divergence converges in
distribution along `l` to any `W` with law `chiSquaredMeasure (Fintype.card ι - 1)`. -/
theorem tendstoInDistribution_scaled_fDiv {ι J Ω' : Type*} {Ω : J → Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [∀ j, MeasurableSpace (Ω j)] {P : (j : J) → Measure (Ω j)}
    [∀ j, IsProbabilityMeasure (P j)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter J} {r : J → ℕ} {N : (j : J) → Ω j → (ι → ℕ)} {W : Ω' → ℝ}
    {p : StdSimplex ℝ≥0 ι} (hp : ∀ i, 0 < p.weights i)
    {g : ℝ → ℝ} (hg : IsD2Generator g) (hg2 : 0 < iteratedDeriv 2 g 1)
    (hg0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)))
    (hr : Tendsto r l atTop)
    (hN : ∀ j, HasLaw (N j) (multinomialMeasure (r j) p) (P j))
    (hW : HasLaw W (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) P') :
    TendstoInDistribution
      (fun j ω ↦
        (2 * (r j : ℝ) / iteratedDeriv 2 g 1) *
          (InformationTheory.fDiv g (empiricalCategoricalMeasure (r j) (N j ω))
            (categoricalMeasure p)).toReal)
      l W P P' :=
  tendstoInDistribution_fixed_comp_hasLaw (fun _ ↦ measurable_of_countable _)
    (tendstoInDistribution_scaled_fDiv_multinomialMeasure p hp hg hg2 hg0) hr hN hW

end CorollaryThree

/-! ### Total-Variation vs. $\chi^2$ Inequalities and Section VI, Corollary 4 -/

section CorollaryFour

/-- Unconditional upper bound `4 * (probTvDist P₁ P₀) ^ 2 ≤ chiSqDivReal P₁ P₀` for any pair of
probability measures with `chiSqDiv P₁ P₀ ≠ ⊤` (via `InformationTheory.etvDist_sq_le_chiSqDiv`). -/
theorem four_mul_probTvDist_sq_le_chiSqDivReal {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (hchi : InformationTheory.chiSqDiv P₁ P₀ ≠ ⊤) :
    4 * (probTvDist P₁ P₀) ^ 2 ≤ chiSqDivReal P₁ P₀ := by
  have hle := ENNReal.toReal_mono hchi
    (InformationTheory.etvDist_sq_le_chiSqDiv (μ := P₁) (ν := P₀))
  rw [ENNReal.toReal_pow, ← tvDist, ← chiSqDivReal_def] at hle
  rw [probTvDist_def]
  linarith

/-- Local lower bound `(1 / 4) * (deltaCoeff ε P₁ P₀ / (max m M) ^ 2) * chiSqDivReal P₁ P₀ ≤
(probTvDist P₁ P₀) ^ 2` for `IsInLocalQuasiEps ε m M P₁ P₀` (eq. 2399). -/
theorem local_chiSqDivReal_div_four_le_probTvDist_sq {Ω : Type*} [MeasurableSpace Ω]
    {ε m M : ℝ} {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) :
    (1 / 4 : ℝ) * (deltaCoeff ε P₁ P₀ / (max m M) ^ 2) * chiSqDivReal P₁ P₀ ≤
      (probTvDist P₁ P₀) ^ 2 := by
  have hlin := chiSqDivReal_le_two_mul_gamma_mul_eps_mul_probTvDist h
  have hsq : (chiSqDivReal P₁ P₀) ^ 2 ≤ (2 * max m M * ε * probTvDist P₁ P₀) ^ 2 :=
    pow_le_pow_left₀ (chiSqDivReal_nonneg P₁ P₀) hlin 2
  have hγ_pos : 0 < max m M := lt_of_lt_of_le h.pos_m (le_max_left m M)
  have hden_pos : 0 < 4 * (max m M) ^ 2 * ε ^ 2 := by positivity [h.pos_eps]
  have hchi_sq : (chiSqDivReal P₁ P₀) ^ 2 =
      deltaCoeff ε P₁ P₀ * chiSqDivReal P₁ P₀ * ε ^ 2 := by
    rw [sq, ← eps_sq_mul_deltaCoeff_eq_chiSqDivReal h.pos_eps.ne' h.chiSq_ne_top]; ring
  have hle := div_le_div_of_nonneg_right hsq hden_pos.le
  have hlhs : (chiSqDivReal P₁ P₀) ^ 2 / (4 * (max m M) ^ 2 * ε ^ 2) =
      (1 / 4 : ℝ) * (deltaCoeff ε P₁ P₀ / (max m M) ^ 2) * chiSqDivReal P₁ P₀ := by
    rw [hchi_sq]; field_simp [hγ_pos.ne', h.pos_eps.ne']
  have hrhs : (2 * max m M * ε * probTvDist P₁ P₀) ^ 2 / (4 * (max m M) ^ 2 * ε ^ 2) =
      (probTvDist P₁ P₀) ^ 2 := by
    field_simp [hγ_pos.ne', h.pos_eps.ne']; ring
  rwa [hlhs, hrhs] at hle

/-- Sample-dependent total-variation-to-chi-squared calibration factor
`c_t(P₁, P₀) = χ²(P₁ ‖ P₀) / (4 TV(P₁, P₀)^2)` when `TV(P₁, P₀) ≠ 0`, and `1` otherwise. -/
noncomputable def tvChiSqFactor {Ω : Type*} [MeasurableSpace Ω] (P₁ P₀ : Measure Ω) : ℝ :=
  if probTvDist P₁ P₀ = 0 then 1
  else chiSqDivReal P₁ P₀ / (4 * (probTvDist P₁ P₀) ^ 2)

/-- Definitional unfolding of `tvChiSqFactor`. -/
theorem tvChiSqFactor_def {Ω : Type*} [MeasurableSpace Ω] (P₁ P₀ : Measure Ω) :
    tvChiSqFactor P₁ P₀ =
      if probTvDist P₁ P₀ = 0 then 1
      else chiSqDivReal P₁ P₀ / (4 * (probTvDist P₁ P₀) ^ 2) := rfl

/-- On identical measures, `tvChiSqFactor P P = 1`. -/
@[simp, grind =]
theorem tvChiSqFactor_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    tvChiSqFactor P P = 1 := by
  rw [tvChiSqFactor_def, probTvDist_self, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]

/-- Calibration identity `4 * tvChiSqFactor P₁ P₀ * (probTvDist P₁ P₀) ^ 2 = chiSqDivReal P₁ P₀`
for probability measures. -/
theorem four_mul_tvChiSqFactor_mul_probTvDist_sq {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] :
    4 * tvChiSqFactor P₁ P₀ * (probTvDist P₁ P₀) ^ 2 = chiSqDivReal P₁ P₀ := by
  rw [tvChiSqFactor_def]
  split_ifs with htv
  · have heq : P₁ = P₀ := probTvDist_eq_zero_iff_eq.mp htv
    rw [heq, chiSqDivReal_self, probTvDist_self]; norm_num
  · have hden : 4 * (probTvDist P₁ P₀) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 htv)
    rw [mul_assoc, mul_comm (chiSqDivReal P₁ P₀ / (4 * (probTvDist P₁ P₀) ^ 2)), ← mul_assoc,
      mul_div_cancel₀ _ hden]

/-- Lower bound `1 ≤ tvChiSqFactor P₁ P₀` whenever `chiSqDiv P₁ P₀ ≠ ⊤`. -/
theorem one_le_tvChiSqFactor {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (hchi : InformationTheory.chiSqDiv P₁ P₀ ≠ ⊤) :
    1 ≤ tvChiSqFactor P₁ P₀ := by
  rw [tvChiSqFactor_def]
  split_ifs with htv
  · exact le_rfl
  · have hpos : 0 < probTvDist P₁ P₀ :=
      lt_of_le_of_ne (probTvDist_nonneg P₁ P₀) (Ne.symm htv)
    exact (one_le_div (by positivity : 0 < 4 * (probTvDist P₁ P₀) ^ 2)).mpr
      (four_mul_probTvDist_sq_le_chiSqDivReal hchi)

/-- Upper bound `tvChiSqFactor P₁ P₀ ≤ (max m M) ^ 2 / deltaCoeff ε P₁ P₀` for
`IsInLocalQuasiEps ε m M P₁ P₀` with `0 < probTvDist P₁ P₀`. -/
theorem tvChiSqFactor_le_of_isInLocalQuasiEps {Ω : Type*} [MeasurableSpace Ω]
    {ε m M : ℝ} {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) (htv : 0 < probTvDist P₁ P₀) :
    tvChiSqFactor P₁ P₀ ≤ (max m M) ^ 2 / deltaCoeff ε P₁ P₀ := by
  have hchi_pos : 0 < chiSqDivReal P₁ P₀ :=
    lt_of_lt_of_le (by positivity) (four_mul_probTvDist_sq_le_chiSqDivReal h.chiSq_ne_top)
  have hΔ_pos : 0 < deltaCoeff ε P₁ P₀ := by
    rw [deltaCoeff_eq_chiSqDivReal_div h.pos_eps.ne' h.chiSq_ne_top]
    exact div_pos hchi_pos (sq_pos_of_pos h.pos_eps)
  have hγ_pos : 0 < max m M := lt_of_lt_of_le h.pos_m (le_max_left m M)
  have hlow := local_chiSqDivReal_div_four_le_probTvDist_sq h
  rw [tvChiSqFactor_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 htv.ne'),
    div_le_div_iff₀ (by positivity) hΔ_pos]
  calc
    chiSqDivReal P₁ P₀ * deltaCoeff ε P₁ P₀
      = 4 * (max m M) ^ 2 * ((1 / 4 : ℝ) * (deltaCoeff ε P₁ P₀ / (max m M) ^ 2) *
          chiSqDivReal P₁ P₀) := by field_simp [hγ_pos.ne']
    _ ≤ 4 * (max m M) ^ 2 * (probTvDist P₁ P₀) ^ 2 :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = (max m M) ^ 2 * (4 * (probTvDist P₁ P₀) ^ 2) := by ring

/-- Almost-sure identity linking `tvChiSqFactor`, `probTvDist`, and `pearsonChiSquaredStat`
under `multinomialMeasure n p`. -/
theorem ae_four_mul_tvChiSqFactor_mul_probTvDist_sq_eq_pearsonChiSquaredStat
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (n : ℕ) {p : StdSimplex ℝ≥0 ι} (hp : ∀ i, 0 < p.weights i) :
    (fun N : ι → ℕ ↦
      4 * (n : ℝ) *
        tvChiSqFactor (empiricalCategoricalMeasure n N) (categoricalMeasure p) *
        (probTvDist (empiricalCategoricalMeasure n N) (categoricalMeasure p)) ^ 2) =ᵐ[
      multinomialMeasure n p]
      fun N ↦ pearsonChiSquaredStat n N (fun i ↦ (p.weights i : ℝ)) := by
  by_cases hn : n = 0
  · subst hn; refine ae_of_all _ fun N ↦ ?_; simp
  · filter_upwards [ae_sum_eq_multinomialMeasure n p] with N hN
    let _ : IsProbabilityMeasure (empiricalCategoricalMeasure n N) :=
      isProbabilityMeasure_empiricalCategoricalMeasure hn hN
    calc
      4 * (n : ℝ) *
          tvChiSqFactor (empiricalCategoricalMeasure n N) (categoricalMeasure p) *
          (probTvDist (empiricalCategoricalMeasure n N) (categoricalMeasure p)) ^ 2
        = (n : ℝ) * (4 *
            tvChiSqFactor (empiricalCategoricalMeasure n N) (categoricalMeasure p) *
            (probTvDist (empiricalCategoricalMeasure n N) (categoricalMeasure p)) ^ 2) := by
          ring
      _ = (n : ℝ) * chiSqDivReal (empiricalCategoricalMeasure n N) (categoricalMeasure p) := by
          rw [four_mul_tvChiSqFactor_mul_probTvDist_sq]
      _ = pearsonChiSquaredStat n N (fun i ↦ (p.weights i : ℝ)) :=
          mul_toReal_chiSqDiv_empiricalCategoricalMeasure n N p hn hp

/-- **Corollary 4 (canonical multinomial law)**: for any finite category type `ι` and strictly
positive cell probabilities `p`, the calibrated TV-squared statistic
`4 * n * tvChiSqFactor μ_hat ν * (probTvDist μ_hat ν) ^ 2` converges in distribution under
`multinomialMeasure n p` as `n → ∞` to `chiSquaredMeasure (Fintype.card ι - 1)`. -/
theorem tendstoInDistribution_scaled_probTvDist_sq_multinomialMeasure {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : StdSimplex ℝ≥0 ι) (hp : ∀ i, 0 < p.weights i) :
    let _ := fun n ↦ isProbabilityMeasure_multinomialMeasure n p
    let _ := isProbabilityMeasure_chiSquaredMeasure (k := (Fintype.card ι : ℝ) - 1)
      (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos_iff.mpr p.nonempty))
    TendstoInDistribution
      (fun (n : ℕ) (N : ι → ℕ) ↦
        4 * (n : ℝ) *
          tvChiSqFactor (empiricalCategoricalMeasure n N) (categoricalMeasure p) *
          (probTvDist (empiricalCategoricalMeasure n N) (categoricalMeasure p)) ^ 2)
      atTop (id : ℝ → ℝ) (fun n ↦ multinomialMeasure n p)
      (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) := by
  let _ := fun n ↦ isProbabilityMeasure_multinomialMeasure n p
  let _ := isProb_chiSq_card p
  exact (tendstoInDistribution_pearsonChiSquaredStat_multinomialMeasure p hp).congr'
    (fun _ ↦ (measurable_of_countable _).aemeasurable)
    (Eventually.of_forall fun n ↦
      (ae_four_mul_tvChiSqFactor_mul_probTvDist_sq_eq_pearsonChiSquaredStat n hp).symm)
    (.of_forall fun _ ↦ rfl)

/-- **Corollary 4 (general `HasLaw` form)**: along any filter `l` with `r j → atTop` and
`HasLaw (N j) (multinomialMeasure (r j) p) (P j)`, the calibrated TV-squared statistic converges in
distribution along `l` to any `W` with law `chiSquaredMeasure (Fintype.card ι - 1)`. -/
theorem tendstoInDistribution_scaled_probTvDist_sq {ι J Ω' : Type*} {Ω : J → Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [∀ j, MeasurableSpace (Ω j)] {P : (j : J) → Measure (Ω j)}
    [∀ j, IsProbabilityMeasure (P j)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter J} {r : J → ℕ} {N : (j : J) → Ω j → (ι → ℕ)} {W : Ω' → ℝ}
    {p : StdSimplex ℝ≥0 ι} (hp : ∀ i, 0 < p.weights i)
    (hr : Tendsto r l atTop)
    (hN : ∀ j, HasLaw (N j) (multinomialMeasure (r j) p) (P j))
    (hW : HasLaw W (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) P') :
    TendstoInDistribution
      (fun j ω ↦
        4 * (r j : ℝ) *
          tvChiSqFactor (empiricalCategoricalMeasure (r j) (N j ω)) (categoricalMeasure p) *
          (probTvDist (empiricalCategoricalMeasure (r j) (N j ω)) (categoricalMeasure p)) ^ 2)
      l W P P' :=
  tendstoInDistribution_fixed_comp_hasLaw (fun _ ↦ measurable_of_countable _)
    (tendstoInDistribution_scaled_probTvDist_sq_multinomialMeasure p hp) hr hN hW

/-- Sample-dependence remark for Corollaries 4 and 6: on `Fin 3` with uniform null law
`p = (1/3, 1/3, 1/3)` and `n = 6` trials, the realizations `N₁ = ![3, 1, 2]` and `N₂ = ![4, 1, 1]`
have positive multinomial mass and satisfy `tvChiSqFactor = 3 / 2` and `9 / 8` respectively. -/
theorem exists_fin3_tvChiSqFactor_ne :
    let p : StdSimplex ℝ≥0 (Fin 3) :=
      { weights := Finsupp.equivFunOnFinite.symm ![1 / 3, 1 / 3, 1 / 3]
        nonneg := fun _ ↦ bot_le
        total := by simp [Finsupp.sum_fintype, Fin.sum_univ_three]; norm_num }
    let N₁ : Fin 3 → ℕ := ![3, 1, 2]
    let N₂ : Fin 3 → ℕ := ![4, 1, 1]
    ∑ i, N₁ i = 6 ∧ ∑ i, N₂ i = 6 ∧
      tvChiSqFactor (empiricalCategoricalMeasure 6 N₁) (categoricalMeasure p) = 3 / 2 ∧
      tvChiSqFactor (empiricalCategoricalMeasure 6 N₂) (categoricalMeasure p) = 9 / 8 ∧
      tvChiSqFactor (empiricalCategoricalMeasure 6 N₁) (categoricalMeasure p) ≠
        tvChiSqFactor (empiricalCategoricalMeasure 6 N₂) (categoricalMeasure p) := by
  intro p N₁ N₂
  have hp : ∀ i : Fin 3, 0 < p.weights i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hN₁ : ∑ i, N₁ i = 6 := by decide
  have hN₂ : ∑ i, N₂ i = 6 := by decide
  have h_eval (N : Fin 3 → ℕ) (hN : ∑ i, N i = 6) :
      let _ := isProbabilityMeasure_empiricalCategoricalMeasure (by omega) hN
      probTvDist (empiricalCategoricalMeasure 6 N) (categoricalMeasure p) =
        (1 / 2 : ℝ) * ∑ i : Fin 3, |(N i : ℝ) / 6 - 1 / 3| ∧
      chiSqDivReal (empiricalCategoricalMeasure 6 N) (categoricalMeasure p) =
        (∑ i : Fin 3, ((N i : ℝ) - 2) ^ 2 / 2) / 6 := by
    let _ := isProbabilityMeasure_empiricalCategoricalMeasure (by omega) hN
    refine ⟨?_, ?_⟩
    · rw [InformationTheory.probTvDist_eq_half_sum_abs]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [measureReal_def, empiricalCategoricalMeasure_singleton, categoricalMeasure_real_singleton,
        ENNReal.toReal_ofReal (by positivity)]
      have hpi : (p.weights i : ℝ) = 1 / 3 := by fin_cases i <;> norm_num [p]
      rw [hpi]; norm_num
    · have hmul := mul_toReal_chiSqDiv_empiricalCategoricalMeasure 6 N p (by omega) hp
      change (6 : ℝ) * chiSqDivReal (empiricalCategoricalMeasure 6 N) (categoricalMeasure p) =
        pearsonChiSquaredStat 6 N (fun i ↦ (p.weights i : ℝ)) at hmul
      rw [eq_div_iff (by norm_num : (6 : ℝ) ≠ 0), mul_comm, hmul, pearsonChiSquaredStat_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpi : (p.weights i : ℝ) = 1 / 3 := by fin_cases i <;> norm_num [p]
      rw [hpi]; norm_num
  obtain ⟨htv1, hchi1⟩ := h_eval N₁ hN₁
  obtain ⟨htv2, hchi2⟩ := h_eval N₂ hN₂
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, N₁, N₂] at htv1 hchi1 htv2 hchi2
  norm_num at htv1 hchi1 htv2 hchi2
  have hc1 : tvChiSqFactor (empiricalCategoricalMeasure 6 N₁) (categoricalMeasure p) = 3 / 2 := by
    rw [tvChiSqFactor_def, ite_eq_right_iff.mpr (fun h ↦ by rw [h] at htv1; norm_num at htv1),
      htv1, hchi1]
    norm_num
  have hc2 : tvChiSqFactor (empiricalCategoricalMeasure 6 N₂) (categoricalMeasure p) = 9 / 8 := by
    rw [tvChiSqFactor_def, ite_eq_right_iff.mpr (fun h ↦ by rw [h] at htv2; norm_num at htv2),
      htv2, hchi2]
    norm_num
  exact ⟨hN₁, hN₂, hc1, hc2, by rw [hc1, hc2]; norm_num⟩

end CorollaryFour

/-! ### Section VI, Repaired Corollary 5: Growing-Cells $f$-Divergence Asymptotics -/

section CorollaryFive

/-- Under `hcard : Fintype.card (ι r) → ∞` and the repaired expected-count condition
`∀ C : ℝ, ∀ᶠ r in l, ∀ i : ι r, C * (Fintype.card (ι r) : ℝ) ^ 2 ≤ (n r : ℝ) * (p r).weights i`,
the normalized $f$-divergence discrepancy against `Statistics.tumanyanNormalizedChiSq` converges to
`0` in probability along `l`. -/
theorem tendsto_measureReal_normalized_fDiv_sub_tumanyan_ge
    {J : Type*} {l : Filter J}
    {ι : J → Type*} [∀ r, Fintype (ι r)] [∀ r, MeasurableSpace (ι r)]
    [∀ r, MeasurableSingletonClass (ι r)]
    (n : J → ℕ) (p : ∀ r, StdSimplex ℝ≥0 (ι r))
    (hcard : Tendsto (fun r ↦ Fintype.card (ι r)) l atTop)
    (hnp_sq : ∀ C : ℝ, ∀ᶠ r in l, ∀ i : ι r,
      C * (Fintype.card (ι r) : ℝ) ^ 2 ≤ (n r : ℝ) * (p r).weights i)
    {g : ℝ → ℝ} (hg : IsD2Generator g) (hg2 : 0 < iteratedDeriv 2 g 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun r : J ↦ (multinomialMeasure (n r) (p r)).real
      {N : ι r → ℕ | ε ≤
        |((2 * (n r : ℝ) / iteratedDeriv 2 g 1) *
            (InformationTheory.fDiv g (empiricalCategoricalMeasure (n r) N)
              (categoricalMeasure (p r))).toReal -
            ((Fintype.card (ι r) : ℝ) - 1)) /
            Real.sqrt (2 * ((Fintype.card (ι r) : ℝ) - 1)) -
          tumanyanNormalizedChiSq (n r) N (fun i ↦ ((p r).weights i : ℝ))|})
      l (𝓝 0) := by
  classical
  obtain ⟨K, hK_pos, hK⟩ := exists_pos_bound_thirdDeriv_Icc hg
  let c_g : ℝ := K / (3 * iteratedDeriv 2 g 1)
  have hcg_pos : 0 < c_g := by positivity
  rw [Metric.tendsto_nhds]
  intro η hη
  let A : ℝ := 3 / η
  let B : ℝ := 3 * c_g / (ε * η)
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  let C : ℝ := max 4 (max (A ^ 2 + 1) (B ^ 4 + 1))
  have hC4 : 4 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := by linarith
  have hsqrtC_lt : Real.sqrt (C⁻¹) < η / 3 := by
    have h1 : C⁻¹ < (η / 3) ^ 2 := by
      have hA2 : A ^ 2 < C := lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_left _ _)
        (le_max_right _ _))
      have heq : (η / 3) ^ 2 = (A ^ 2)⁻¹ := by dsimp only [A]; field_simp [hη.ne']
      rw [heq]; exact inv_strictAnti₀ (by positivity) hA2
    rw [← Real.sqrt_sq (by positivity : 0 ≤ η / 3)]
    exact Real.sqrt_lt_sqrt (inv_nonneg.mpr hC_pos.le) h1
  have hssqrtC_lt : (c_g / (ε * Real.sqrt 2)) * Real.sqrt (Real.sqrt (C⁻¹)) < η / 3 := by
    have h1 : C⁻¹ < (B⁻¹) ^ 4 := by
      have hB4 : B ^ 4 < C := lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _)
        (le_max_right _ _))
      simpa [inv_pow] using inv_strictAnti₀ (by positivity) hB4
    have hpow4 : ((B⁻¹) ^ 2) ^ 2 = (B⁻¹) ^ 4 := by ring
    have h2 : Real.sqrt (C⁻¹) < (B⁻¹) ^ 2 := by
      rw [← Real.sqrt_sq (sq_nonneg (B⁻¹))]
      exact Real.sqrt_lt_sqrt (inv_nonneg.mpr hC_pos.le) (hpow4.symm ▸ h1)
    have h3 : Real.sqrt (Real.sqrt (C⁻¹)) < B⁻¹ := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hB_pos.le)]
      exact Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) h2
    have hsqrt2 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hcoef : c_g / (ε * Real.sqrt 2) ≤ c_g / ε :=
      div_le_div_of_nonneg_left hcg_pos.le hε (by nlinarith)
    have hmul := mul_lt_mul_of_pos_left h3 (by positivity : 0 < c_g / (ε * Real.sqrt 2))
    have hB_eq : (c_g / ε) * B⁻¹ = η / 3 := by
      dsimp only [B]; field_simp [hε.ne', hη.ne', hcg_pos.ne']
    exact hmul.trans_le
      ((mul_le_mul_of_nonneg_right hcoef (inv_nonneg.mpr hB_pos.le)).trans_eq hB_eq)
  filter_upwards [hcard.eventually (eventually_ge_atTop 2), hnp_sq C] with r hk2 hnp_r
  let k : ℝ := Fintype.card (ι r)
  have hk_ge2 : (2 : ℝ) ≤ k := by dsimp only [k]; exact_mod_cast hk2
  have hk_pos : 0 < k := by linarith
  have hk1_pos : 0 < k - 1 := by linarith
  have hden_pos : 0 < Real.sqrt (2 * (k - 1)) := Real.sqrt_pos.mpr (by positivity)
  let m : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (p r).nonempty)
    fun i ↦ (n r : ℝ) * ((p r).weights i : ℝ)
  have hm_le : ∀ i : ι r, m ≤ (n r : ℝ) * ((p r).weights i : ℝ) :=
    fun i ↦ Finset.inf'_le (fun j ↦ (n r : ℝ) * ((p r).weights j : ℝ)) (Finset.mem_univ i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr (p r).nonempty) (fun i ↦ (n r : ℝ) * ((p r).weights i : ℝ))
  have hm_ge : C * k ^ 2 ≤ m := by dsimp only [m]; rw [hi₀]; exact hnp_r i₀
  have hm16 : 16 ≤ m := by nlinarith
  have hm_pos : 0 < m := by linarith
  have hn_ne : n r ≠ 0 := fun h0 ↦ by
    have h0' : m = 0 := by dsimp only [m]; rw [hi₀, h0, Nat.cast_zero, zero_mul]
    linarith
  have hp_pos : ∀ i : ι r, 0 < (p r).weights i := fun i ↦
    NNReal.coe_pos.mp (pos_of_mul_pos_right (hm_pos.trans_le (hm_le i)) (Nat.cast_nonneg _))
  let δ : ℝ := (Real.sqrt (Real.sqrt m))⁻¹
  have hsqrtm_ge4 : 4 ≤ Real.sqrt m := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith)
  have hssqrtm_ge2 : 2 ≤ Real.sqrt (Real.sqrt m) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
  have hδ_pos : 0 < δ := inv_pos.mpr (by linarith)
  have hδ_half : δ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hmδ_eq : m * δ ^ 2 = Real.sqrt m := by
    have h1 : (Real.sqrt (Real.sqrt m)) ^ 2 = Real.sqrt m := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm_pos.le
    calc
      m * δ ^ 2 = (Real.sqrt m * Real.sqrt m) * (Real.sqrt m)⁻¹ := by
          dsimp only [δ]; rw [inv_pow, h1, h2]
      _ = Real.sqrt m := by field_simp [(by linarith : Real.sqrt m ≠ 0)]
  have hcheb_exact : k / (m * δ ^ 2) ≤ Real.sqrt (C⁻¹) := by
    rw [hmδ_eq]
    have hsq : (k / Real.sqrt m) ^ 2 ≤ C⁻¹ := by
      rw [div_pow, Real.sq_sqrt hm_pos.le, div_le_iff₀ hm_pos, inv_mul_eq_div, le_div_iff₀ hC_pos]
      linarith
    calc
      k / Real.sqrt m = Real.sqrt ((k / Real.sqrt m) ^ 2) :=
          (Real.sqrt_sq (div_nonneg hk_pos.le (Real.sqrt_nonneg _))).symm
      _ ≤ Real.sqrt (C⁻¹) := Real.sqrt_le_sqrt hsq
  have hcheb_bd : k / (m * δ ^ 2) < η / 3 := hcheb_exact.trans_lt hsqrtC_lt
  let M : ℝ := ε * Real.sqrt (2 * (k - 1)) / (c_g * δ)
  have hM_pos : 0 < M := by positivity
  have hmark_exact : (k - 1) / M ≤ (c_g / (ε * Real.sqrt 2)) * Real.sqrt (Real.sqrt (C⁻¹)) := by
    have hM_eq : (k - 1) / M = (c_g / (ε * Real.sqrt 2)) * (δ * Real.sqrt (k - 1)) := by
      have hsqk : Real.sqrt (k - 1) ^ 2 = k - 1 := Real.sq_sqrt hk1_pos.le
      dsimp only [M]; rw [Real.sqrt_mul zero_le_two]
      calc
        (k - 1) / (ε * (Real.sqrt 2 * Real.sqrt (k - 1)) / (c_g * δ))
          = Real.sqrt (k - 1) ^ 2 / (ε * (Real.sqrt 2 * Real.sqrt (k - 1)) / (c_g * δ)) := by
              rw [hsqk]
        _ = (c_g / (ε * Real.sqrt 2)) * (δ * Real.sqrt (k - 1)) := by
            field_simp [hε.ne', hcg_pos.ne', hδ_pos.ne', (Real.sqrt_pos.mpr hk1_pos).ne',
              (Real.sqrt_pos.mpr zero_lt_two).ne']
    have hδk : δ * Real.sqrt (k - 1) ≤ Real.sqrt (Real.sqrt (C⁻¹)) := by
      have h1 : (δ * Real.sqrt (k - 1)) ^ 2 ≤ Real.sqrt (C⁻¹) := by
        rw [mul_pow, Real.sq_sqrt hk1_pos.le]
        have hle1 : δ ^ 2 * (k - 1) ≤ δ ^ 2 * k :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        have hle2 : δ ^ 2 * k = k / Real.sqrt m := by
          have hsq4 : (Real.sqrt (Real.sqrt m)) ^ 2 = Real.sqrt m :=
            Real.sq_sqrt (Real.sqrt_nonneg _)
          dsimp only [δ]; rw [inv_pow, hsq4]; ring
        exact hle1.trans (hle2 ▸ (by simpa [hmδ_eq] using hcheb_exact))
      calc
        δ * Real.sqrt (k - 1) = Real.sqrt ((δ * Real.sqrt (k - 1)) ^ 2) :=
            (Real.sqrt_sq (mul_nonneg hδ_pos.le (Real.sqrt_nonneg _))).symm
        _ ≤ Real.sqrt (Real.sqrt (C⁻¹)) := Real.sqrt_le_sqrt h1
    exact hM_eq ▸ mul_le_mul_of_nonneg_left hδk (by positivity)
  have hmark_bd : (k - 1) / M < η / 3 := hmark_exact.trans_lt hssqrtC_lt
  let A_set : Set (ι r → ℕ) := {N | ∑ i, N i ≠ n r}
  let B_set : Set (ι r → ℕ) :=
    {N | ∃ i, δ < |(N i : ℝ) / ((n r : ℝ) * ((p r).weights i : ℝ)) - 1|}
  let C_set : Set (ι r → ℕ) :=
    {N | M ≤ pearsonChiSquaredStat (n r) N (fun i ↦ ((p r).weights i : ℝ))}
  let E_set : Set (ι r → ℕ) := {N | ε ≤
    |((2 * (n r : ℝ) / iteratedDeriv 2 g 1) *
        (InformationTheory.fDiv g (empiricalCategoricalMeasure (n r) N)
          (categoricalMeasure (p r))).toReal - (k - 1)) /
        Real.sqrt (2 * (k - 1)) -
      tumanyanNormalizedChiSq (n r) N (fun i ↦ ((p r).weights i : ℝ))|}
  have hE_sub : E_set ⊆ A_set ∪ (B_set ∪ C_set) := by
    intro N hN
    by_contra hnot
    simp only [Set.mem_union, not_or, A_set, B_set, C_set, Set.mem_ofPred_eq, not_ne_iff,
      not_exists, not_lt, not_le] at hnot
    have hbd := abs_scaled_fDiv_sub_pearsonChiSquaredStat_le hg hg2 hK hn_ne hnot.1 hp_pos
      hδ_pos hδ_half hnot.2.1
    have hdiff : ((2 * (n r : ℝ) / iteratedDeriv 2 g 1) *
          (InformationTheory.fDiv g (empiricalCategoricalMeasure (n r) N)
            (categoricalMeasure (p r))).toReal - (k - 1)) /
          Real.sqrt (2 * (k - 1)) -
        tumanyanNormalizedChiSq (n r) N (fun i ↦ ((p r).weights i : ℝ)) =
        ((2 * (n r : ℝ) / iteratedDeriv 2 g 1) *
          (InformationTheory.fDiv g (empiricalCategoricalMeasure (n r) N)
            (categoricalMeasure (p r))).toReal -
          pearsonChiSquaredStat (n r) N (fun i ↦ ((p r).weights i : ℝ))) /
          Real.sqrt (2 * (k - 1)) := by
      rw [tumanyanNormalizedChiSq_def, pearsonChiSquaredStat_def]; ring
    have hlt : |((2 * (n r : ℝ) / iteratedDeriv 2 g 1) *
          (InformationTheory.fDiv g (empiricalCategoricalMeasure (n r) N)
            (categoricalMeasure (p r))).toReal - (k - 1)) /
          Real.sqrt (2 * (k - 1)) -
        tumanyanNormalizedChiSq (n r) N (fun i ↦ ((p r).weights i : ℝ))| < ε := by
      rw [hdiff, abs_div, abs_of_pos hden_pos]
      have h1 : (|(2 * (n r : ℝ) / iteratedDeriv 2 g 1) *
            (InformationTheory.fDiv g (empiricalCategoricalMeasure (n r) N)
              (categoricalMeasure (p r))).toReal -
            pearsonChiSquaredStat (n r) N (fun i ↦ ((p r).weights i : ℝ))|) /
            Real.sqrt (2 * (k - 1)) ≤
          c_g * δ * pearsonChiSquaredStat (n r) N (fun i ↦ ((p r).weights i : ℝ)) /
            Real.sqrt (2 * (k - 1)) := div_le_div_of_nonneg_right hbd hden_pos.le
      have h2 : c_g * δ * pearsonChiSquaredStat (n r) N (fun i ↦ ((p r).weights i : ℝ)) /
            Real.sqrt (2 * (k - 1)) < c_g * δ * M / Real.sqrt (2 * (k - 1)) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hnot.2.2 (by positivity)) hden_pos
      have h3 : c_g * δ * M / Real.sqrt (2 * (k - 1)) = ε := by
        dsimp only [M]; field_simp [hcg_pos.ne', hδ_pos.ne', hden_pos.ne']
      exact h1.trans_lt (h2.trans_eq h3)
    exact hlt.not_ge hN
  let _ := isProbabilityMeasure_multinomialMeasure (n r) (p r)
  have hA0 : (multinomialMeasure (n r) (p r)).real A_set = 0 := by
    rw [measureReal_def, ae_iff.mp (ae_sum_eq_multinomialMeasure (n r) (p r)), ENNReal.toReal_zero]
  have hn_pos : (0 : ℝ) < n r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn_ne)
  have hB_le : (multinomialMeasure (n r) (p r)).real B_set ≤ k / (m * δ ^ 2) := by
    have h := multinomialMeasure_real_exists_abs_div_sub_one_gt_le_card_div hn_ne
      (div_pos hm_pos hn_pos) (fun i ↦ (div_le_iff₀' hn_pos).mpr (hm_le i)) hδ_pos
    simpa only [mul_div_cancel₀ _ hn_pos.ne'] using h
  have hB_lt : (multinomialMeasure (n r) (p r)).real B_set < η / 3 := hB_le.trans_lt hcheb_bd
  have hC_lt : (multinomialMeasure (n r) (p r)).real C_set < η / 3 :=
    (multinomialMeasure_real_pearsonChiSquaredStat_ge_le hn_ne hp_pos hM_pos).trans_lt hmark_bd
  have hE_le : (multinomialMeasure (n r) (p r)).real E_set ≤
      (multinomialMeasure (n r) (p r)).real A_set +
        ((multinomialMeasure (n r) (p r)).real B_set +
          (multinomialMeasure (n r) (p r)).real C_set) :=
    (measureReal_mono hE_sub).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
  have hE_lt : (multinomialMeasure (n r) (p r)).real E_set < η := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  simpa only [E_set, k] using hE_lt

/-- **Repaired Corollary 5 (canonical multinomial law)**: along any countably generated filter `l`,
if `Fintype.card (ι r) → ∞` and
`∀ C : ℝ, ∀ᶠ r in l, ∀ i, C * (Fintype.card (ι r)) ^ 2 ≤ n r * p r i`,
then the normalized $f$-divergence statistic
`((2 n_r / g''(1)) D_g(μ_hat, ν) - (k_r - 1)) / √(2 (k_r - 1))` converges in distribution along `l`
to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_tumanyanNormalized_fDiv_multinomialMeasure
    {J : Type*} {l : Filter J} [l.IsCountablyGenerated]
    {ι : J → Type*} [∀ r, Fintype (ι r)] [∀ r, MeasurableSpace (ι r)]
    [∀ r, MeasurableSingletonClass (ι r)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (n : J → ℕ) (p : ∀ r, StdSimplex ℝ≥0 (ι r)) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hcard : Tendsto (fun r ↦ Fintype.card (ι r)) l atTop)
    (hnp_sq : ∀ C : ℝ, ∀ᶠ r in l, ∀ i : ι r,
      C * (Fintype.card (ι r) : ℝ) ^ 2 ≤ (n r : ℝ) * (p r).weights i)
    {g : ℝ → ℝ} (hg : IsD2Generator g) (hg2 : 0 < iteratedDeriv 2 g 1)
    (hg0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0))) :
    let _ := fun r ↦ isProbabilityMeasure_multinomialMeasure (n r) (p r)
    TendstoInDistribution
      (fun r (N : ι r → ℕ) ↦
        ((2 * (n r : ℝ) / iteratedDeriv 2 g 1) *
            (InformationTheory.fDiv g (empiricalCategoricalMeasure (n r) N)
              (categoricalMeasure (p r))).toReal -
            ((Fintype.card (ι r) : ℝ) - 1)) /
          Real.sqrt (2 * ((Fintype.card (ι r) : ℝ) - 1)))
      l Z (fun r ↦ multinomialMeasure (n r) (p r)) P' := by
  let _ := fun r ↦ isProbabilityMeasure_multinomialMeasure (n r) (p r)
  have hnp : ∀ C : ℝ, ∀ᶠ r in l, ∀ i : ι r, C ≤ (n r : ℝ) * (p r).weights i := fun C ↦ by
    rcases le_or_gt C 0 with hC | hC
    · exact Eventually.of_forall fun r i ↦
        hC.trans (mul_nonneg (Nat.cast_nonneg _) ((p r).weights i).coe_nonneg)
    · filter_upwards [hnp_sq C] with r hr i
      have hk1 : (1 : ℝ) ≤ Fintype.card (ι r) :=
        by exact_mod_cast Fintype.card_pos_iff.mpr (p r).nonempty
      exact (le_mul_of_one_le_right hC.le (by nlinarith)).trans (hr i)
  have _ : ∀ᶠ r in l, ∀ᵐ N ∂multinomialMeasure (n r) (p r),
      InformationTheory.fDiv g (empiricalCategoricalMeasure (n r) N) (categoricalMeasure (p r)) ≠
        ⊤ := by
    filter_upwards [hnp 1] with r hr
    have hn_ne : n r ≠ 0 := fun h0 ↦ by
      have h1 := hr (p r).nonempty.some; rw [h0, Nat.cast_zero, zero_mul] at h1; linarith
    have hp_pos : ∀ i : ι r, 0 < (p r).weights i := fun i ↦
      NNReal.coe_pos.mp (pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (hr i))
        (Nat.cast_nonneg _))
    filter_upwards [ae_sum_eq_multinomialMeasure (n r) (p r)] with N hN
    exact fDiv_empiricalCategoricalMeasure_ne_top hg hg0 hn_ne hN hp_pos
  refine tendstoInDistribution_of_tendsto_measure_dist_ge
    (tendstoInDistribution_tumanyanNormalizedChiSq_multinomialMeasure n p hZ hcard hnp)
    (fun r ↦ (measurable_of_countable _).aemeasurable) fun ε hε ↦ ?_
  simpa only [Real.dist_eq] using
    tendsto_measureReal_normalized_fDiv_sub_tumanyan_ge n p hcard hnp_sq hg hg2 hε

/-- **Repaired Corollary 5 (general `HasLaw` form)**: for arbitrary multinomial random vectors
`N r : Ω r → ι r → ℕ` with `HasLaw (N r) (multinomialMeasure (n r) (p r)) (P r)` along a
countably generated filter `l`, if `Fintype.card (ι r) → ∞` and
`∀ C : ℝ, ∀ᶠ r in l, ∀ i, C * (Fintype.card (ι r)) ^ 2 ≤ n r * p r i`, the normalized
$f$-divergence statistic converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_tumanyanNormalized_fDiv
    {J : Type*} {l : Filter J} [l.IsCountablyGenerated]
    {ι : J → Type*} [∀ r, Fintype (ι r)] [∀ r, MeasurableSpace (ι r)]
    [∀ r, MeasurableSingletonClass (ι r)]
    {Ω : J → Type*} [∀ r, MeasurableSpace (Ω r)]
    {P : ∀ r, Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (n : J → ℕ) (N : ∀ r, Ω r → ι r → ℕ) (p : ∀ r, StdSimplex ℝ≥0 (ι r)) {Z : Ω' → ℝ}
    (hN : ∀ r, HasLaw (N r) (multinomialMeasure (n r) (p r)) (P r))
    (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hcard : Tendsto (fun r ↦ Fintype.card (ι r)) l atTop)
    (hnp_sq : ∀ C : ℝ, ∀ᶠ r in l, ∀ i : ι r,
      C * (Fintype.card (ι r) : ℝ) ^ 2 ≤ (n r : ℝ) * (p r).weights i)
    {g : ℝ → ℝ} (hg : IsD2Generator g) (hg2 : 0 < iteratedDeriv 2 g 1)
    (hg0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0))) :
    TendstoInDistribution
      (fun r ω ↦
        ((2 * (n r : ℝ) / iteratedDeriv 2 g 1) *
            (InformationTheory.fDiv g (empiricalCategoricalMeasure (n r) (N r ω))
              (categoricalMeasure (p r))).toReal -
            ((Fintype.card (ι r) : ℝ) - 1)) /
          Real.sqrt (2 * ((Fintype.card (ι r) : ℝ) - 1)))
      l Z P P' :=
  tendstoInDistribution_comp_hasLaw_multinomial
    (fun _ ↦ measurable_of_countable _)
    (tendstoInDistribution_tumanyanNormalized_fDiv_multinomialMeasure
      n p hZ hcard hnp_sq hg hg2 hg0)
    hN

/-- Active non-vacuity witness for Repaired Corollary 5 on `Fin (r + 2)` with uniform `p r`,
sample sizes `n r = (r + 2) ^ 4`, and the non-quadratic $D_2$ generator `g(t) = t^3 - 3t + 2`
(`g''(1) = 6`, `g'''(1) = 6 ≠ 0`). -/
theorem exists_tumanyanNormalized_fDiv_witness :
    ∃ (ι : ℕ → Type) (_ : ∀ r, Fintype (ι r)) (_ : ∀ r, MeasurableSpace (ι r))
      (_ : ∀ r, MeasurableSingletonClass (ι r)) (n : ℕ → ℕ)
      (p : ∀ r, StdSimplex ℝ≥0 (ι r)) (g : ℝ → ℝ),
      (∀ r, Nontrivial (ι r)) ∧
      IsD2Generator g ∧ 0 < iteratedDeriv 2 g 1 ∧ iteratedDeriv 3 g 1 ≠ 0 ∧
      Tendsto g (𝓝[>] 0) (𝓝 (g 0)) ∧
      Tendsto (fun r ↦ Fintype.card (ι r)) atTop atTop ∧
      (∀ C : ℝ, ∀ᶠ r in atTop, ∀ i : ι r,
        C * (Fintype.card (ι r) : ℝ) ^ 2 ≤ (n r : ℝ) * (p r).weights i) ∧
      (let _ := fun r ↦ isProbabilityMeasure_multinomialMeasure (n r) (p r);
        TendstoInDistribution
          (fun r (N : ι r → ℕ) ↦
            ((2 * (n r : ℝ) / iteratedDeriv 2 g 1) *
                (InformationTheory.fDiv g (empiricalCategoricalMeasure (n r) N)
                  (categoricalMeasure (p r))).toReal -
                ((Fintype.card (ι r) : ℝ) - 1)) /
              Real.sqrt (2 * ((Fintype.card (ι r) : ℝ) - 1)))
          atTop (id : ℝ → ℝ) (fun r ↦ multinomialMeasure (n r) (p r)) (gaussianReal 0 1)) := by
  let ι : ℕ → Type := fun r ↦ Fin (r + 2)
  let n : ℕ → ℕ := fun r ↦ (r + 2) ^ 4
  let p : ∀ r, StdSimplex ℝ≥0 (ι r) := fun r ↦
    { weights := Finsupp.equivFunOnFinite.symm fun _ : Fin (r + 2) ↦ ((r : ℝ≥0) + 2)⁻¹
      nonneg := fun _ ↦ by positivity
      total := by dsimp only [ι]; rw [Finsupp.sum_fintype _ _ (by simp)]; simp }
  let g : ℝ → ℝ := fun t ↦ t ^ 3 - 3 * t + 2
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hpow := (convexOn_pow 3).2 (mem_Ici.mpr hx.le) (mem_Ici.mpr hy.le) ha hb hab
    simp only [smul_eq_mul] at hpow ⊢; dsimp only [g]
    linarith [hpow, show 3 * (a * x + b * y) - 2 = a * (3 * x - 2) + b * (3 * y - 2) by
      linear_combination 2 * hab]
  have hg_d2 : IsD2Generator g :=
    ⟨hg_cvx, by norm_num [g], (by fun_prop : ContDiff ℝ 3 g).contDiffOn⟩
  have hd1 : deriv g = fun t : ℝ ↦ 3 * t ^ 2 - 3 := funext fun t ↦ by
    have h := ((hasDerivAt_pow 3 t).fun_sub
      ((hasDerivAt_const t (3 : ℝ)).fun_mul (hasDerivAt_id t))).fun_add (hasDerivAt_const t 2)
    simpa [g] using h.deriv
  have hd2_fn : deriv (deriv g) = fun t : ℝ ↦ 6 * t := funext fun t ↦ by
    rw [hd1]
    have h := ((hasDerivAt_const t (3 : ℝ)).fun_mul (hasDerivAt_pow 2 t)).fun_sub
      (hasDerivAt_const t 3)
    rw [h.deriv]; simp; ring
  have hg2 : iteratedDeriv 2 g 1 = 6 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2_fn]; norm_num
  have hg3 : iteratedDeriv 3 g 1 = 6 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2_fn]; simp
  have hg0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
    ((by fun_prop : Continuous g).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hcard : Tendsto (fun r ↦ Fintype.card (ι r)) atTop atTop := by
    simp only [ι, Fintype.card_fin]
    exact tendsto_atTop_mono (fun r ↦ Nat.le_add_right r 2) tendsto_id
  have hnp_sq : ∀ C : ℝ, ∀ᶠ r in atTop, ∀ i : ι r,
      C * (Fintype.card (ι r) : ℝ) ^ 2 ≤ (n r : ℝ) * (p r).weights i := fun C ↦ by
    filter_upwards [eventually_ge_atTop (Nat.ceil C)] with r hr i
    have hval : (n r : ℝ) * (p r).weights i = ((r : ℝ) + 2) ^ 3 := by
      dsimp only [n, p, ι]; rw [Finsupp.coe_equivFunOnFinite_symm]; push_cast
      field_simp [(by positivity : (0 : ℝ) < (r : ℝ) + 2).ne']
    have hC_le : C ≤ (r : ℝ) + 2 := by linarith [(Nat.le_ceil C).trans (Nat.cast_le.mpr hr)]
    have hcard_eq : (Fintype.card (ι r) : ℝ) = (r : ℝ) + 2 := by
      simp only [ι, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat]
    rw [hval, hcard_eq]
    calc
      C * ((r : ℝ) + 2) ^ 2 ≤ ((r : ℝ) + 2) * ((r : ℝ) + 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)
      _ = ((r : ℝ) + 2) ^ 3 := by ring
  exact ⟨ι, inferInstance, inferInstance, inferInstance, n, p, g,
    fun r ↦ Fin.nontrivial_iff_two_le.mpr (by omega), hg_d2, by rw [hg2]; norm_num,
    by rw [hg3]; norm_num, hg0, hcard, hnp_sq,
    tendstoInDistribution_tumanyanNormalized_fDiv_multinomialMeasure
      n p HasLaw.id hcard hnp_sq hg_d2 (by rw [hg2]; norm_num) hg0⟩

end CorollaryFive

/-! ### Section VI, Corollary 6: Growing-Cells TV-Squared Asymptotics -/

section CorollarySix

/-- **Corollary 6 (canonical multinomial law)**: along any countably generated filter `l`, under
Tumanyan's conditions `Fintype.card (ι r) → ∞` and
`∀ C : ℝ, ∀ᶠ r in l, ∀ i : ι r, C ≤ (n r : ℝ) * (p r).weights i`, the normalized TV-squared
statistic
`(4 n_r tvChiSqFactor μ_hat ν * (probTvDist μ_hat ν)^2 - (k_r - 1)) / √(2 (k_r - 1))`
converges in distribution along `l` to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_tumanyanNormalized_probTvDist_sq_multinomialMeasure
    {J : Type*} {l : Filter J} [l.IsCountablyGenerated]
    {ι : J → Type*} [∀ r, Fintype (ι r)] [∀ r, MeasurableSpace (ι r)]
    [∀ r, MeasurableSingletonClass (ι r)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (n : J → ℕ) (p : ∀ r, StdSimplex ℝ≥0 (ι r)) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hcard : Tendsto (fun r ↦ Fintype.card (ι r)) l atTop)
    (hnp : ∀ C : ℝ, ∀ᶠ r in l, ∀ i : ι r, C ≤ (n r : ℝ) * (p r).weights i) :
    let _ := fun r ↦ isProbabilityMeasure_multinomialMeasure (n r) (p r)
    TendstoInDistribution
      (fun r (N : ι r → ℕ) ↦
        (4 * (n r : ℝ) *
            tvChiSqFactor (empiricalCategoricalMeasure (n r) N) (categoricalMeasure (p r)) *
            (probTvDist (empiricalCategoricalMeasure (n r) N)
              (categoricalMeasure (p r))) ^ 2 -
            ((Fintype.card (ι r) : ℝ) - 1)) /
          Real.sqrt (2 * ((Fintype.card (ι r) : ℝ) - 1)))
      l Z (fun r ↦ multinomialMeasure (n r) (p r)) P' := by
  let _ := fun r ↦ isProbabilityMeasure_multinomialMeasure (n r) (p r)
  have htum := tendstoInDistribution_tumanyanNormalizedChiSq_multinomialMeasure n p hZ hcard hnp
  refine htum.congr' (fun _ ↦ (measurable_of_countable _).aemeasurable) ?_ (.of_forall fun _ ↦ rfl)
  filter_upwards [hnp 1] with r hr
  have hp_pos : ∀ i : ι r, 0 < (p r).weights i := fun i ↦
    NNReal.coe_pos.mp (pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (hr i))
      (Nat.cast_nonneg _))
  filter_upwards [ae_four_mul_tvChiSqFactor_mul_probTvDist_sq_eq_pearsonChiSquaredStat
    (n r) hp_pos] with N hN
  rw [tumanyanNormalizedChiSq_def, ← pearsonChiSquaredStat_def, ← hN]

/-- **Corollary 6 (general `HasLaw` form)**: for arbitrary multinomial random vectors
`N r : Ω r → ι r → ℕ` with `HasLaw (N r) (multinomialMeasure (n r) (p r)) (P r)` along a
countably generated filter `l`, under Tumanyan's conditions `Fintype.card (ι r) → ∞` and
`∀ C : ℝ, ∀ᶠ r in l, ∀ i, C ≤ n r * p r i`, the normalized TV-squared statistic converges in
distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_tumanyanNormalized_probTvDist_sq
    {J : Type*} {l : Filter J} [l.IsCountablyGenerated]
    {ι : J → Type*} [∀ r, Fintype (ι r)] [∀ r, MeasurableSpace (ι r)]
    [∀ r, MeasurableSingletonClass (ι r)]
    {Ω : J → Type*} [∀ r, MeasurableSpace (Ω r)]
    {P : ∀ r, Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (n : J → ℕ) (N : ∀ r, Ω r → ι r → ℕ) (p : ∀ r, StdSimplex ℝ≥0 (ι r)) {Z : Ω' → ℝ}
    (hN : ∀ r, HasLaw (N r) (multinomialMeasure (n r) (p r)) (P r))
    (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hcard : Tendsto (fun r ↦ Fintype.card (ι r)) l atTop)
    (hnp : ∀ C : ℝ, ∀ᶠ r in l, ∀ i : ι r, C ≤ (n r : ℝ) * (p r).weights i) :
    TendstoInDistribution
      (fun r ω ↦
        (4 * (n r : ℝ) *
            tvChiSqFactor (empiricalCategoricalMeasure (n r) (N r ω)) (categoricalMeasure (p r)) *
            (probTvDist (empiricalCategoricalMeasure (n r) (N r ω))
              (categoricalMeasure (p r))) ^ 2 -
            ((Fintype.card (ι r) : ℝ) - 1)) /
          Real.sqrt (2 * ((Fintype.card (ι r) : ℝ) - 1)))
      l Z P P' :=
  tendstoInDistribution_comp_hasLaw_multinomial
    (fun _ ↦ measurable_of_countable _)
    (tendstoInDistribution_tumanyanNormalized_probTvDist_sq_multinomialMeasure n p hZ hcard hnp)
    hN

end CorollarySix

end Papers.arxiv_2406_00939
