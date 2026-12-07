module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikrant Malik, Taylan Kargin, Victoria
   Kostina, Babak Hassibi, "A Distributionally Robust Approach to Shannon Limits using the
   Wasserstein Distance", arXiv:2405.06528 (v2), https://arxiv.org/abs/2405.06528. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06528.RateDistortionGapStructure
public import Papers.arxiv_2405_06528.RateDistortionGapLimit
public import Papers.arxiv_2405_06528.RateDistortionGapPerturbation

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Counterexample to Primal-Dual Minimax Equality for Vector Compound Rate-Distortion

This module proves a formal refutation of Lemma II.2 (`\label{lem:rdfdual}`, `\eqref{eq:rdfdual}`,
Eq. `(8)`) and Theorem II.1 (`\label{th:main}`, `\eqref{eq:main}`, Eq. `(7)`) in
`arXiv:2405.06528v2` for the primal (Sakrison) compound rate-distortion function
`primalCompoundRDF` (`\eqref{eq:wcrdf}`, Eq. `(2)`) in dimension $d = 2$ (`Fin 2`):

- `lemma_II_2_primal_gt_dual_counterexample`: for $S_0 = \mathrm{diag}(4, 1)$,
  $P_0 = \mathcal{N}(0, S_0)$, $r = 1$, $D = 1$, and any $\varepsilon > 0$,
  `dualCompoundRDF P₀ ε 1 1 < primalCompoundRDF P₀ ε 1 1` (Eq. `(27)` vs. Eq. `(2)`).
- `lemma_II_2_primal_gt_markovDual_counterexample`: for $S_0 = \mathrm{diag}(4, 1)$,
  $P_0 = \mathcal{N}(0, S_0)$, $r = 1$, $D = 1$, and any $\varepsilon > 0$,
  `markovDualCompoundRDF P₀ ε 1 1 < primalCompoundRDF P₀ ε 1 1` (Eq. `(8)` vs. Eq. `(2)`).
- `theorem_II_1_primal_gt_bures_iSup_counterexample`: the Bures–Wasserstein Gaussian supremum
  characterizing `dualCompoundRDF` is strictly smaller than `primalCompoundRDF P₀ ε 1 1`
  (Eq. `(7)` vs. Eq. `(2)`).

Standing-hypothesis and finiteness witness `rateDistortion_counterexample_nonvacuous` is
established in `RateDistortionGapStructure.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter InformationTheory TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2405_06528

private abbrev V (ι : Type*) := EuclideanSpace ℝ ι

/-! ### Main Counterexample Theorems -/

private lemma primal_gap_contradiction_of_kernels
    {Sstar S' : Matrix (Fin 2) (Fin 2) ℝ} (hSstar : Sstar.PosDef) (hS' : S'.PosDef)
    (hsub_pd : (Sstar - (2⁻¹ : ℝ) • 1).PosDef) (h4det : 1 ≤ 4 * Sstar.det)
    {R : ℝ} (hR0 : 0 ≤ R)
    (hgt1 : 1 < ∫ z : V (Fin 2) × V (Fin 2), wFn Sstar S' R z.1 * ‖z.1 - z.2‖ ^ 2
      ∂additiveChannelJoint (1 - (2⁻¹ : ℝ) • Sstar⁻¹) (multivariateGaussian 0 Sstar)
        (multivariateGaussian 0 ((2⁻¹ : ℝ) • (1 - (2⁻¹ : ℝ) • Sstar⁻¹))))
    (κ : ℕ → Kernel (V (Fin 2)) (V (Fin 2))) [∀ n, IsMarkovKernel (κ n)]
    (hPstar_feas : ∀ n, Integrable (fun z ↦ ‖z.1 - z.2‖ ^ 2)
        ((multivariateGaussian 0 Sstar) ⊗ₘ κ n) ∧
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂((multivariateGaussian 0 Sstar) ⊗ₘ κ n) ≤ 1)
    (hQ_feas : ∀ n, Integrable (fun z ↦ ‖z.1 - z.2‖ ^ 2) (perturbedMeasure S' R ⊗ₘ κ n) ∧
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(perturbedMeasure S' R ⊗ₘ κ n) ≤ 1)
    (hκ_mi : ∀ n, channelMutualInfo (multivariateGaussian 0 Sstar) (κ n) ≤
      ENNReal.ofReal (2⁻¹ * Real.log (4 * Sstar.det)) + (n + 1 : ℝ≥0∞)⁻¹) :
    False := by
  let Pstar : Measure (V (Fin 2)) := multivariateGaussian 0 Sstar
  let Rstar := ENNReal.ofReal (2⁻¹ * Real.log (4 * Sstar.det))
  let F : ℕ → Measure (V (Fin 2) × V (Fin 2)) := fun n ↦ Pstar ⊗ₘ κ n
  have hF_prob : ∀ n, IsProbabilityMeasure (F n) := fun n ↦ inferInstance
  have hF_fst : ∀ n, (F n).fst = Pstar := fun n ↦ Measure.fst_compProd Pstar (κ n)
  have htight : IsTightMeasureSet (Set.range F) :=
    isTightMeasureSet_of_bounded_second_moment hSstar.posSemidef F hF_prob hF_fst
      (fun n ↦ (hPstar_feas n).1) (fun n ↦ (hPstar_feas n).2)
  let ρ_prob : ℕ → ProbabilityMeasure (V (Fin 2) × V (Fin 2)) :=
    fun n ↦ (F n).toProbabilityMeasure
  have hcomp : IsCompact (closure (Set.range ρ_prob)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    refine htight.subset ?_
    rintro _ ⟨μ, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  obtain ⟨ρ_lim, _, φ, hφ_mono, hφ_tend⟩ :=
    hcomp.isSeqCompact (fun n ↦ subset_closure (Set.mem_range_self n))
  let ρ : Measure (V (Fin 2) × V (Fin 2)) := (ρ_lim : Measure _)
  have hρ_fst : ρ.fst = Pstar := by
    have ht_fst : Tendsto (fun k ↦ (ρ_prob (φ k)).map Prod.fst) atTop
        (𝓝 (ρ_lim.map Prod.fst)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hφ_tend continuous_fst
    have hconst : (fun k ↦ (ρ_prob (φ k)).map Prod.fst) =
        fun _ ↦ Pstar.toProbabilityMeasure := by
      funext k
      apply ProbabilityMeasure.toMeasure_injective
      ext s hs
      rw [ProbabilityMeasure.map_apply' _ continuous_fst.aemeasurable hs,
        Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
        ← Measure.fst_apply hs]
      exact congrArg (· s) (hF_fst (φ k))
    rw [hconst] at ht_fst
    have h_eq : ρ_lim.map Prod.fst = Pstar.toProbabilityMeasure :=
      tendsto_nhds_unique ht_fst tendsto_const_nhds
    ext s hs
    rw [Measure.fst_apply hs, ← ProbabilityMeasure.map_apply' _ continuous_fst.aemeasurable hs,
      h_eq, Measure.coe_toProbabilityMeasure]
  have h_snd_tend : Tendsto (fun k ↦ (ρ_prob (φ k)).map Prod.snd) atTop
      (𝓝 (ρ_lim.map Prod.snd)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hφ_tend continuous_snd
  have hnu_tend := tendsto_nuLaw_of_tendsto_snd h_snd_tend
  have h_snd_eq : ∀ k, ((ρ_prob (φ k)).map Prod.snd : Measure _) = (F (φ k)).snd := fun k ↦ by
    ext s hs
    rw [ProbabilityMeasure.map_apply' _ continuous_snd.aemeasurable hs,
      Measure.coe_toProbabilityMeasure, ← Measure.snd_apply hs]
  have h_lim_snd : (ρ_lim.map Prod.snd : Measure _) = ρ.snd := by
    ext s hs
    rw [ProbabilityMeasure.map_apply' _ continuous_snd.aemeasurable hs, ← Measure.snd_apply hs]
  have hkl_le : ∀ k : ℕ, klDiv (F (φ k)) (nuLaw (F (φ k)).snd) ≤ (φ k + 1 : ℝ≥0∞)⁻¹ := fun k ↦ by
    have hpyth := klDiv_nuLaw_add_le_mutualInfo hSstar h4det (hF_fst (φ k))
      (hPstar_feas (φ k)).1 (hPstar_feas (φ k)).2
    have hmi : mutualInfo (F (φ k)) ≤ Rstar + (φ k + 1 : ℝ≥0∞)⁻¹ := by
      dsimp only [F]
      rw [← channelMutualInfo_def]
      exact hκ_mi (φ k)
    have hsum : klDiv (F (φ k)) (nuLaw (F (φ k)).snd) + Rstar ≤
        (φ k + 1 : ℝ≥0∞)⁻¹ + Rstar := by
      calc klDiv (F (φ k)) (nuLaw (F (φ k)).snd) + Rstar
          ≤ mutualInfo (F (φ k)) := hpyth
        _ ≤ Rstar + (φ k + 1 : ℝ≥0∞)⁻¹ := hmi
        _ = (φ k + 1 : ℝ≥0∞)⁻¹ + Rstar := add_comm _ _
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum
  have hkl_zero : klDiv ρ (nuLaw ρ.snd) = 0 := by
    by_contra hne
    obtain ⟨a, ha0, halt⟩ := exists_between (pos_iff_ne_zero.mpr hne)
    have hlsc : LowerSemicontinuous fun p : ProbabilityMeasure (V (Fin 2) × V (Fin 2)) ×
        ProbabilityMeasure (V (Fin 2) × V (Fin 2)) ↦
          klDiv (p.1 : Measure (V (Fin 2) × V (Fin 2)))
            (p.2 : Measure (V (Fin 2) × V (Fin 2))) :=
      TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure
    have hp_tend : Tendsto (fun k ↦ (ρ_prob (φ k), (nuLaw (F (φ k)).snd).toProbabilityMeasure))
        atTop (𝓝 (ρ_lim, (nuLaw ρ.snd).toProbabilityMeasure)) :=
      hφ_tend.prodMk_nhds (by simpa only [h_snd_eq, h_lim_snd] using hnu_tend)
    have hev_gt : ∀ᶠ k in atTop,
        a < klDiv (F (φ k)) (nuLaw (F (φ k)).snd) :=
      (hlsc.lowerSemicontinuousAt (ρ_lim, (nuLaw ρ.snd).toProbabilityMeasure) a
        (by simpa [ρ] using halt)).filter_mono hp_tend
    have hinv_tend : Tendsto (fun k : ℕ ↦ ((φ k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp
        ((Filter.tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
    obtain ⟨k, hk1, hk2⟩ := (hev_gt.and (hinv_tend.eventually (gt_mem_nhds ha0))).exists
    have hk2' : ((φ k : ℝ≥0∞) + 1)⁻¹ ≤ a := by
      simpa only [Nat.cast_add, Nat.cast_one] using hk2.le
    exact absurd (hk1.trans_le (hkl_le k)) (not_lt.mpr hk2')
  have hρ_eq : ρ = additiveChannelJoint (1 - (2⁻¹ : ℝ) • Sstar⁻¹) Pstar
      (multivariateGaussian 0 ((2⁻¹ : ℝ) • (1 - (2⁻¹ : ℝ) • Sstar⁻¹))) :=
    gaussian_limit_from_klDiv_zero hSstar hsub_pd hρ_fst hkl_zero
  have hsub_eq : (fun k ↦ (Pstar ⊗ₘ κ (φ k)).toProbabilityMeasure) =
      fun k ↦ ρ_prob (φ k) := by
    funext k
    exact ProbabilityMeasure.toMeasure_injective
      (by simp only [ρ_prob, F, Measure.coe_toProbabilityMeasure])
  have hlim_eq : ρ.toProbabilityMeasure = ρ_lim :=
    ProbabilityMeasure.toMeasure_injective (by simp only [ρ, Measure.coe_toProbabilityMeasure])
  have hsub_tend : Tendsto (fun k ↦ (Pstar ⊗ₘ κ (φ k)).toProbabilityMeasure) atTop
      (𝓝 ρ.toProbabilityMeasure) := by
    rw [hsub_eq, hlim_eq]; exact hφ_tend
  have hle_one := (integral_wFn_mul_dist_sq_le_one hSstar hS' hR0 (fun k ↦ κ (φ k))
    (fun k ↦ hQ_feas (φ k)) hsub_tend).2
  dsimp only [Pstar] at hρ_eq
  rw [hρ_eq] at hle_one
  linarith

/-- **Formal refutation of Lemma II.2 (`\label{lem:rdfdual}`, `\eqref{eq:rdfduala}`, Eq. `(27)` vs.
`\eqref{eq:wcrdf}`, Eq. `(2)`) in `arXiv:2405.06528v2`**: for $S_0 = \mathrm{diag}(4, 1)$,
$P_0 = \mathcal{N}(0, S_0)$, $r = 1$, $D = 1$, and any $\varepsilon > 0$,
`dualCompoundRDF P₀ ε 1 1 < primalCompoundRDF P₀ ε 1 1`. -/
theorem lemma_II_2_primal_gt_dual_counterexample {ε : ℝ} (hε : 0 < ε) :
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 S₀
    dualCompoundRDF P₀ ε 1 1 < primalCompoundRDF P₀ ε 1 1 := by
  intro S₀ P₀
  by_contra hnot
  have hle : primalCompoundRDF P₀ ε 1 1 ≤ dualCompoundRDF P₀ ε 1 1 := not_lt.mp hnot
  obtain ⟨aStar, bStar, ha, hb, ha2, hb2, hbw_star, h81, hR_eq, hmax⟩ := maximizer_diagonal hε
  obtain ⟨a', b', ha', hb', hbw', hgap⟩ :=
    maximizer_interior_witness ha hb hbw_star h81 hmax
  let Sstar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![aStar ^ 2, bStar ^ 2]
  let S' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a' ^ 2, b' ^ 2]
  let Pstar : Measure (V (Fin 2)) := multivariateGaussian 0 Sstar
  let P' : Measure (V (Fin 2)) := multivariateGaussian 0 S'
  have hSstar : Sstar.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i
    · exact sq_pos_of_pos ha
    · exact sq_pos_of_pos hb
  have hS' : S'.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i
    · exact sq_pos_of_pos ha'
    · exact sq_pos_of_pos hb'
  have hsub_pd : (Sstar - (2⁻¹ : ℝ) • 1).PosDef := by
    have hdiag : Sstar - (2⁻¹ : ℝ) • 1 = Matrix.diagonal ![aStar ^ 2 - 2⁻¹, bStar ^ 2 - 2⁻¹] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Sstar]
    rw [hdiag]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> dsimp <;> linarith
  have h4det : 1 ≤ 4 * Sstar.det := by
    rw [show Sstar.det = (aStar * bStar) ^ 2 by
      simp [Sstar, Matrix.det_diagonal, Fin.prod_univ_two]; ring]
    linarith
  have hS0_sq : (Matrix.diagonal ![4, 1] : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal fun i : Fin 2 ↦ (![2, 1] : Fin 2 → ℝ) i ^ 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hbw_S' : buresWasserstein S' S₀ < 1 := by
    have hS'_sq : S' = Matrix.diagonal fun i : Fin 2 ↦ (![a', b'] : Fin 2 → ℝ) i ^ 2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S']
    dsimp only [S₀]
    rw [hS'_sq, hS0_sq,
      buresWasserstein_diagonal_sq (fun i ↦ by fin_cases i <;> dsimp <;> positivity)
      (fun i ↦ by fin_cases i <;> norm_num), Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.sqrt_lt' zero_lt_one, one_pow]
    exact hbw'
  let δ : ℝ := 1 - buresWasserstein S' S₀
  have hδ_pos : 0 < δ := sub_pos.mpr hbw_S'
  have htend_w := integral_wFn_on_gaussian_joint_eq_and_tendsto ha hb ha' hb' ha2 hb2
  have hlim_gt : 1 < 1 + 4⁻¹ * (a' ^ 2 / aStar ^ 4 + b' ^ 2 / bStar ^ 4 -
      (1 / aStar ^ 2 + 1 / bStar ^ 2)) := by linarith
  obtain ⟨R, hR0, hW_QR_P', hgt1⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and
      (((perturbedMeasure_wassersteinEDist_tendsto_zero hS').eventually
        (ge_mem_nhds (ENNReal.ofReal_pos.mpr hδ_pos))).and
      (htend_w.eventually (lt_mem_nhds hlim_gt)))).exists
  let Q := perturbedMeasure S' R
  have : IsProbabilityMeasure Q := isProbabilityMeasure_perturbedMeasure hS' hR0
  have hQ_mem : MemLp id (ENNReal.ofReal (2 + ε)) Q := memLp_perturbedMeasure hS' hR0 _
  have hW_Q : TauCeti.wassersteinEDist 2 Q P₀ ≤ ENNReal.ofReal 1 := by
    calc TauCeti.wassersteinEDist 2 Q P₀
        ≤ TauCeti.wassersteinEDist 2 Q P' + TauCeti.wassersteinEDist 2 P' P₀ :=
          TauCeti.wassersteinEDist_triangle measurable_edist one_le_two Q P' P₀
      _ ≤ ENNReal.ofReal δ + ENNReal.ofReal (buresWasserstein S' S₀) := by
          rw [wassersteinEDist_multivariateGaussian_zero_eq_buresWasserstein hS'.posSemidef
            S0_posDef.posSemidef]
          exact add_le_add hW_QR_P' le_rfl
      _ = ENNReal.ofReal 1 := by
          rw [← ENNReal.ofReal_add hδ_pos.le (buresWasserstein_nonneg _ _)]
          congr 1; dsimp [δ]; ring
  have hW_Pstar : TauCeti.wassersteinEDist 2 Pstar P₀ ≤ ENNReal.ofReal 1 := by
    refine gaussian_mem_wassersteinBall_of_buresWasserstein_le hSstar.posSemidef
      S0_posDef.posSemidef ?_
    have hSs_sq : Sstar = Matrix.diagonal fun i : Fin 2 ↦ (![aStar, bStar] : Fin 2 → ℝ) i ^ 2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Sstar]
    rw [hSs_sq, hS0_sq,
      buresWasserstein_diagonal_sq (fun i ↦ by fin_cases i <;> dsimp <;> positivity)
      (fun i ↦ by fin_cases i <;> norm_num), Fin.sum_univ_two, Real.sqrt_le_one]
    exact hbw_star
  let Rstar := ENNReal.ofReal (2⁻¹ * Real.log (4 * Sstar.det))
  have hRstar_eq : dualCompoundRDF P₀ ε 1 1 = Rstar := hR_eq
  have hstep_n : ∀ n : ℕ, ∃ (κ : Kernel (V (Fin 2)) (V (Fin 2))) (_ : IsMarkovKernel κ),
      (∀ P_X : Measure (V (Fin 2)), IsProbabilityMeasure P_X →
        MemLp id (ENNReal.ofReal (2 + ε)) P_X →
        TauCeti.wassersteinEDist 2 P_X P₀ ≤ ENNReal.ofReal 1 →
        Integrable (fun z ↦ ‖z.1 - z.2‖ ^ 2) (P_X ⊗ₘ κ) ∧
          ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(P_X ⊗ₘ κ) ≤ 1) ∧
      channelMutualInfo Pstar κ ≤ Rstar + (n + 1 : ℝ≥0∞)⁻¹ := fun n ↦ by
    rw [hRstar_eq] at hle
    have hlt : primalCompoundRDF P₀ ε 1 1 < Rstar + (n + 1 : ℝ≥0∞)⁻¹ :=
      hle.trans_lt (ENNReal.lt_add_right ENNReal.ofReal_ne_top
        (ENNReal.inv_ne_zero.mpr (by simp)))
    obtain ⟨v, ⟨κ, hκ, hfeas, rfl⟩, hv_lt⟩ := sInf_lt_iff.mp hlt
    refine ⟨κ, hκ, hfeas, le_trans ?_ hv_lt.le⟩
    exact le_iSup₂_of_le Pstar inferInstance
      (le_iSup₂_of_le (IsGaussian.memLp_id _ _ ENNReal.ofReal_ne_top) hW_Pstar le_rfl)
  choose κ hκ_markov hκ_feas hκ_mi using hstep_n
  have : ∀ n, IsMarkovKernel (κ n) := hκ_markov
  exact primal_gap_contradiction_of_kernels hSstar hS' hsub_pd h4det hR0 hgt1 κ
    (fun n ↦ hκ_feas n Pstar inferInstance (IsGaussian.memLp_id _ _ ENNReal.ofReal_ne_top)
      hW_Pstar)
    (fun n ↦ hκ_feas n Q inferInstance hQ_mem hW_Q)
    hκ_mi

/-- **Formal refutation of Lemma II.2 (`\label{lem:rdfdual}`, `\eqref{eq:rdfdual}`, Eq. `(8)` vs.
`\eqref{eq:wcrdf}`, Eq. `(2)`) in `arXiv:2405.06528v2`**: for $S_0 = \mathrm{diag}(4, 1)$,
$P_0 = \mathcal{N}(0, S_0)$, $r = 1$, $D = 1$, and any $\varepsilon > 0$,
`markovDualCompoundRDF P₀ ε 1 1 < primalCompoundRDF P₀ ε 1 1`. -/
theorem lemma_II_2_primal_gt_markovDual_counterexample {ε : ℝ} (hε : 0 < ε) :
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 S₀
    markovDualCompoundRDF P₀ ε 1 1 < primalCompoundRDF P₀ ε 1 1 := by
  intro S₀ P₀
  rw [markovDualCompoundRDF_eq_dualCompoundRDF IsGaussian.memLp_two_id ε zero_le_one 1]
  exact lemma_II_2_primal_gt_dual_counterexample hε

/-- **Formal refutation of Theorem II.1 (`\label{th:main}`, `\eqref{eq:main}`, Eq. `(7)` vs.
`\eqref{eq:wcrdf}`, Eq. `(2)`) in `arXiv:2405.06528v2`**: for $S_0 = \mathrm{diag}(4, 1)$,
$P_0 = \mathcal{N}(0, S_0)$, $r = 1$, $D = 1$, and any $\varepsilon > 0$, the Bures–Wasserstein
Gaussian supremum characterizing `dualCompoundRDF` is strictly smaller than
`primalCompoundRDF P₀ ε 1 1`. -/
theorem theorem_II_1_primal_gt_bures_iSup_counterexample {ε : ℝ} (hε : 0 < ε) :
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 S₀
    (⨆ (S : Matrix (Fin 2) (Fin 2) ℝ) (_ : S.PosSemidef)
      (_ : buresWasserstein S S₀ ≤ 1), gaussianRDF S 1) <
      primalCompoundRDF P₀ ε 1 1 := by
  intro S₀ P₀
  rw [← dualCompoundRDF_multivariateGaussian_eq S0_posDef.posSemidef hε zero_le_one zero_lt_one]
  exact lemma_II_2_primal_gt_dual_counterexample hε

end Papers.arxiv_2405_06528

end

end
