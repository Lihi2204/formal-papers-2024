module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Kumar, Purnamrita Sarkar, Peter
   Bickel, Derek Bean, "Nonparametric Evaluation of Noisy ICA Solutions", arXiv:2401.08468,
   https://arxiv.org/abs/2401.08468, DOI: https://doi.org/10.52202/079017-4217. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08468.SampleCovConcentration

import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Uniform Empirical Characteristic Function Bounds

Non-asymptotic `L¹` expectation bounds and uniform stochastic boundedness (`O_P`) bounds for
empirical joint and marginal-product characteristic functions over `opNormUnitBall k` in noisy
Independent Component Analysis (`arXiv:2401.08468`), proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2401_08468.isBigOInProbability_of_integral_abs_le`,
  `Papers.arxiv_2401_08468.measurable_and_integrable_sup_opNormUnitBall`.
- `Papers.arxiv_2401_08468.integral_sup_icaJointCharFun_sub_le`,
  `Papers.arxiv_2401_08468.isBigOInProbability_sup_icaJointCharFun_sub`.
- `Papers.arxiv_2401_08468.norm_prod_sub_prod_le_sum`,
  `Papers.arxiv_2401_08468.integral_sup_icaProdMarginalCharFun_sub_le`,
  `Papers.arxiv_2401_08468.isBigOInProbability_sup_icaProdMarginalCharFun_sub_trace`,
  `Papers.arxiv_2401_08468.isBigOInProbability_sup_icaProdMarginalCharFun_sub`.

## Source correspondence
- `main_neurips.tex` (`arXiv:2401.08468`), `§A.1.2`: `\label{lem:scorelhs}` (line 1559) via
  `integral_sup_icaJointCharFun_sub_le` and `isBigOInProbability_sup_icaJointCharFun_sub`;
  `\label{lem:scorerhs}` (lines 1645, 1689–1691) via `norm_prod_sub_prod_le_sum`,
  `integral_sup_icaProdMarginalCharFun_sub_le`,
  `isBigOInProbability_sup_icaProdMarginalCharFun_sub_trace`, and
  `isBigOInProbability_sup_icaProdMarginalCharFun_sub`.

## Source correspondence notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08468

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

section UniformECFBounds

/-- First-moment Markov bridge for `IsBigOInProbability`: if `|X i|` is integrable and
`∫ ω, |X i ω| ∂(P i) ≤ C * |r i|` uniformly across `i : ι`, then `X = O_P(r)`. -/
theorem isBigOInProbability_of_integral_abs_le {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    {X : ∀ i, Ω i → ℝ} {r : ι → ℝ} {C : ℝ} (h_int : ∀ i, Integrable (fun ω ↦ |X i ω|) (P i))
    (h_bound : ∀ i, ∫ ω, |X i ω| ∂(P i) ≤ C * |r i|) : IsBigOInProbability P X r := fun ε hε ↦ by
  let C₀ : ℝ := max C 0; let M : ℝ := C₀ / ε + 1
  refine ⟨M, by positivity, fun i ↦ ?_⟩
  rcases eq_or_ne (r i) 0 with hr0 | hr_ne
  · have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) (h_int i)).mp
      (le_antisymm (by simpa [hr0] using h_bound i) (integral_nonneg fun _ ↦ abs_nonneg _))
    have hnull : (P i) {ω | M * |r i| < |X i ω|} = 0 := measure_mono_null
      (fun ω hω ↦ ne_of_gt <| by simpa [hr0] using (show M * |r i| < |X i ω| from hω))
      (ae_iff.mp hae)
    simp [Measure.real, hnull, hε.le]
  · set c : ℝ := M * |r i|; have hc : 0 < c := mul_pos (by positivity) (abs_pos.mpr hr_ne)
    have h1 : c * (P i).real {ω | c < |X i ω|} ≤ C₀ * |r i| :=
      (mul_le_mul_of_nonneg_left (measureReal_mono fun _ hω ↦ le_of_lt (show c < _ from hω))
        hc.le).trans ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (h_int i) c).trans ((h_bound i).trans
            (mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg _))))
    have hC₀_le : C₀ * |r i| ≤ ε * c := (mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp
      (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _)).trans_eq (by dsimp [c]; ring)
    exact le_of_mul_le_mul_left (by linarith) hc

private noncomputable abbrev empM {k n : ℕ} [Nonempty (Fin n)] (ω : Fin n → Fin k → ℝ) :
    Measure (Fin k → ℝ) := (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin k → ℝ))

private lemma icaSecondMoment_trace_nonneg {k : ℕ} (μ : Measure (Fin k → ℝ)) :
    0 ≤ (icaSecondMoment μ id).trace := Finset.sum_nonneg fun i _ ↦ by
  change 0 ≤ icaSecondMoment μ id i i; rw [icaSecondMoment_apply]
  exact integral_nonneg fun y ↦ mul_self_nonneg (y i)

private noncomputable def trigClass (k : ℕ) (R : ℝ) (φ : ℝ → ℝ) : Set ((Fin k → ℝ) → ℝ) :=
  (fun u : EuclideanSpace ℝ (Fin k) ↦ fun y ↦ φ (u.ofLp ⬝ᵥ y)) '' Metric.closedBall 0 R

private lemma trigClass_countable_dense (k : ℕ) (R : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    HasCountablePointwiseDense (trigClass k R φ) :=
  hasCountablePointwiseDense_image_of_continuous _ _ fun y ↦ hφ.comp <| by
    simp only [dotProduct]; exact continuous_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ ℝ))).mul continuous_const

private lemma abs_dotProduct_le_norm_mul {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) (y : Fin k → ℝ) :
    |u.ofLp ⬝ᵥ y| ≤ ‖u‖ * ‖WithLp.toLp 2 y‖ := by
  have hi := abs_real_inner_le_norm u (WithLp.toLp 2 y)
  rwa [show inner ℝ u (WithLp.toLp 2 y) = u.ofLp ⬝ᵥ y by
    simp [PiLp.inner_apply, dotProduct, mul_comm]] at hi

private lemma measurable_and_integrable_sSup_rademacher {T : Type*} [TopologicalSpace T]
    [FirstCountableTopology T] [SecondCountableTopology T] {n : ℕ} {S : Set T} (hSne : S.Nonempty)
    (g : T → (Fin n → ℝ) → ℝ) (hg_cont : ∀ ε, Continuous fun t ↦ g t ε)
    {B : (Fin n → ℝ) → ℝ} (hB_bdd : ∀ t ∈ S, ∀ ε, |g t ε| ≤ B ε)
    (hB_int : Integrable B (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure))
    (hg_meas : ∀ t, Measurable (g t)) :
    (∀ ε, BddAbove ((fun t : T ↦ g t ε) '' S)) ∧
    Integrable (fun ε ↦ sSup ((fun t : T ↦ g t ε) '' S))
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) := by
  have hbdd : ∀ ε, BddAbove ((fun t : T ↦ g t ε) '' S) := fun ε ↦ ⟨B ε, by
    rintro _ ⟨t, ht, rfl⟩; exact (le_abs_self _).trans (hB_bdd t ht ε)⟩
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense S
  have hsub : Subtype.val '' D ⊆ S := by rintro _ ⟨⟨_, ht⟩, _, rfl⟩; exact ht
  have hDne : (Subtype.val '' D).Nonempty := by
    obtain ⟨t, ht⟩ := hSne; obtain ⟨u, hu, _⟩ := mem_closure_iff_seq_limit.mp (hD_dense ⟨t, ht⟩)
    exact ⟨(u 0).1, u 0, hu 0, rfl⟩
  have heq : (fun ε ↦ sSup ((fun t : T ↦ g t ε) '' S)) =
      fun ε ↦ sSup ((fun t : T ↦ g t ε) '' (Subtype.val '' D)) := funext fun ε ↦ by
    refine le_antisymm (csSup_le (hSne.image _) ?_)
      (csSup_le_csSup (hbdd ε) (hDne.image _) (Set.image_mono hsub))
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hD_dense ⟨t, ht⟩)
    exact le_of_tendsto ((hg_cont ε).continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp hu_lim)) (Eventually.of_forall fun m ↦
        le_csSup ((hbdd ε).mono (Set.image_mono hsub)) ⟨(u m).1, ⟨u m, hu_mem m, rfl⟩, rfl⟩)
  have hm : Measurable (fun ε ↦ sSup ((fun t : T ↦ g t ε) '' S)) := by
    rw [heq]; exact Measurable.sSup (hD_cnt.image Subtype.val) fun t _ ↦ hg_meas t
  refine ⟨hbdd, hB_int.mono' hm.aestronglyMeasurable (ae_of_all _ fun ε ↦ ?_)⟩
  rw [Real.norm_eq_abs]; refine abs_le.mpr ⟨?_, ?_⟩
  · obtain ⟨t₀, ht₀⟩ := hSne
    exact (neg_le.mp ((neg_le_abs _).trans (hB_bdd t₀ ht₀ ε))).trans
      (le_csSup (hbdd ε) ⟨t₀, ht₀, rfl⟩)
  · exact csSup_le (hSne.image _) fun _ ⟨t, ht, h⟩ ↦ h ▸ (le_abs_self _).trans (hB_bdd t ht ε)

private lemma absEmpiricalRademacherComplexity_trig_le {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    {R : ℝ} (hR : 0 ≤ R) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0)
    (hφ_lip : ∀ a b : ℝ, |φ a - φ b| ≤ |a - b|) (ω : Fin n → Fin k → ℝ) :
    let τ : ℝ := ∑ r : Fin n, ‖WithLp.toLp 2 (ω r)‖ ^ 2; let Cτ : ℝ := max 1 (R ^ 2 * (τ / n))
    absEmpiricalRademacherComplexity (trigClass k R φ) ω ≤
      12 * R * √((k : ℝ) * (τ / n) * Real.log (n * Cτ) / n) := by
  have hne_n : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  dsimp only; set τ : ℝ := ∑ r : Fin n, ‖WithLp.toLp 2 (ω r)‖ ^ 2
  set Cτ : ℝ := max 1 (R ^ 2 * (τ / n)); have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hτ_nn : 0 ≤ τ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hCτ_ge1 : 1 ≤ Cτ := le_max_left _ _
  have hnC_ge2 : (2 : ℝ) ≤ n * Cτ := by have hn2 : (2 : ℝ) ≤ n := mod_cast hn; nlinarith
  have hlog_ge : 0 < Real.log (n * Cτ) := Real.log_pos (by linarith)
  rcases eq_or_lt_of_le (mul_nonneg hR (Real.sqrt_nonneg τ)) with h0 | hRτ_pos
  · have hrad0 : absEmpiricalRademacherComplexity (trigClass k R φ) ω = 0 := le_antisymm
      (absEmpiricalRademacherComplexity_le_of_bdd (M := 0) le_rfl fun _ ⟨u, hu, h⟩ r ↦ h ▸ by
        have h2 : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
        have h3 : ‖WithLp.toLp 2 (ω r)‖ ≤ √τ := (Real.sqrt_sq (norm_nonneg _)).symm.trans_le <|
          Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun m ↦ ‖WithLp.toLp 2 (ω m)‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r))
        have hdot0 : u.ofLp ⬝ᵥ ω r = 0 := abs_nonpos_iff.mp (((abs_dotProduct_le_norm_mul u (ω r)
          ).trans (mul_le_mul h2 h3 (norm_nonneg _) hR)).trans_eq h0.symm)
        simp [hdot0, hφ0]) (absEmpiricalRademacherComplexity_nonneg _ _)
    rw [hrad0]; positivity
  · have hR_pos : 0 < R := lt_of_le_of_ne hR fun h ↦ by simp [← h] at hRτ_pos
    let μ_rad : Measure (Fin n → ℝ) :=
      Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
    let S : Set (EuclideanSpace ℝ (Fin k)) := Metric.closedBall 0 1
    have hSne : S.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    have h0S : (0 : EuclideanSpace ℝ (Fin k)) ∈ S := Metric.mem_closedBall_self zero_le_one
    let X : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ) → ℝ :=
      fun u ε ↦ (n : ℝ)⁻¹ * ∑ r : Fin n, ε r * φ ((R • u).ofLp ⬝ᵥ ω r)
    let η_real : ℝ := 1 / (2 * (n : ℝ) * √Cτ); have hη_pos : 0 < η_real := by positivity
    let η : ℝ≥0 := η_real.toNNReal; have hη_coe : (η : ℝ) = η_real := Real.coe_toNNReal _ hη_pos.le
    obtain ⟨N₀, hN₀_ne, hN₀_sub, hN₀_cov, hN₀_card⟩ :=
      exists_finset_isCover_closedBall_card_le k (ε := η) (Real.toNNReal_pos.mpr hη_pos).ne'
    let locSet : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :=
      {p | p.1 ∈ S ∧ p.2 ∈ S ∧ dist p.1 p.2 ≤ η_real}
    have hloc_ne : locSet.Nonempty := ⟨(0, 0), h0S, h0S, by simp [hη_pos.le]⟩
    have hX_meas : ∀ u, Measurable (X u) := fun u ↦
      measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ ↦
        (measurable_pi_apply r).mul measurable_const)
    have hX_cont : ∀ ε, Continuous fun u ↦ X u ε := fun ε ↦ by
      refine continuous_const.mul (continuous_finsetSum Finset.univ fun r _ ↦
        continuous_const.mul ?_)
      have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun a ↦
        Metric.continuousAt_iff.mpr fun δ hδ ↦ ⟨δ, hδ, fun b hb ↦ by
          rw [Real.dist_eq] at hb ⊢; exact (hφ_lip b a).trans_lt hb⟩
      refine hφ_cont.comp (by
        simp only [dotProduct, PiLp.smul_apply, smul_eq_mul]
        exact continuous_finsetSum Finset.univ fun i _ ↦
          ((continuous_const.mul ((continuous_apply i).comp
            (PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ ℝ)))).mul continuous_const))
    have hcoord_rad : ∀ r : Fin n, HasSubgaussianMGF (fun ε : Fin n → ℝ ↦ ε r) 1 μ_rad := fun r ↦
      (HasSubgaussianMGF.id_map_iff (measurable_pi_apply r).aemeasurable).mp
        ((measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) r
          ).map_eq.symm ▸ hasSubgaussianMGF_id_rademacherMeasure)
    have hindep_rad : iIndepFun (fun (r : Fin n) (ε : Fin n → ℝ) ↦ ε r) μ_rad :=
      iIndepFun_pi (μ := fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
        fun _ ↦ aemeasurable_id
    let σ_proc : ℝ≥0 := (R * √τ / n).toNNReal
    have hσ_coe : (σ_proc : ℝ) = R * √τ / n := Real.coe_toNNReal _ (by positivity)
    have hX_lip : ∀ u v : EuclideanSpace ℝ (Fin k), ∀ r : Fin n,
        |φ ((R • u).ofLp ⬝ᵥ ω r) - φ ((R • v).ofLp ⬝ᵥ ω r)| ≤
          R * dist u v * ‖WithLp.toLp 2 (ω r)‖ := fun u v r ↦ by
      refine (hφ_lip _ _).trans ?_
      rw [show (R • u).ofLp ⬝ᵥ ω r - (R • v).ofLp ⬝ᵥ ω r = (R • (u - v)).ofLp ⬝ᵥ ω r by
        simp [smul_sub, sub_dotProduct]]
      exact (abs_dotProduct_le_norm_mul (R • (u - v)) (ω r)).trans <| by
        rw [norm_smul, Real.norm_of_nonneg hR_pos.le, dist_eq_norm, mul_assoc]
    have hX_subg : IsSubgaussianIncrementProcess X σ_proc μ_rad := by
      refine ⟨hX_meas, fun u v ↦ ?_⟩
      let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun r ↦
        (n : ℝ)⁻¹ * (φ ((R • u).ofLp ⬝ᵥ ω r) - φ ((R • v).ofLp ⬝ᵥ ω r))
      have hproj :=
        (isSubgaussianVec_euclideanSpace_of_iIndepFun
          hindep_rad hcoord_rad).hasSubgaussianMGF_inner w
      refine (hproj.congr (ae_of_all _ fun ε ↦ ?_)).mono ?_
      · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, X, w]
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      · rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_one, mul_one,
          coe_nnNorm, NNReal.coe_pow, NNReal.coe_mul, hσ_coe, coe_nndist,
          EuclideanSpace.real_norm_sq_eq]
        calc ∑ r : Fin n, (w r) ^ 2
          _ = (n : ℝ)⁻¹ ^ 2 * ∑ r : Fin n,
                (φ ((R • u).ofLp ⬝ᵥ ω r) - φ ((R • v).ofLp ⬝ᵥ ω r)) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by
                dsimp only [w]; rw [mul_pow]
          _ ≤ (n : ℝ)⁻¹ ^ 2 * ∑ r : Fin n, (R * dist u v * ‖WithLp.toLp 2 (ω r)‖) ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ by
                rw [← sq_abs (φ _ - φ _)]
                exact pow_le_pow_left₀ (abs_nonneg _) (hX_lip u v r) 2) (sq_nonneg _)
          _ = (n : ℝ)⁻¹ ^ 2 * ((R * dist u v) ^ 2 * τ) := by
              simp_rw [mul_pow, ← Finset.mul_sum]; rfl
          _ = (R * √τ / n * dist u v) ^ 2 := by
              have hsq : (R * √τ / n * dist u v) ^ 2 =
                  (n : ℝ)⁻¹ ^ 2 * ((R * dist u v) ^ 2 * (√τ) ^ 2) := by ring
              rw [hsq, Real.sq_sqrt hτ_nn]
    let B_global : (Fin n → ℝ) → ℝ :=
      fun ε ↦ 2 * ((n : ℝ)⁻¹ * ∑ r : Fin n, |ε r| * (R * ‖WithLp.toLp 2 (ω r)‖))
    have hB_global_int : Integrable B_global μ_rad :=
      ((integrable_finsetSum Finset.univ fun r _ ↦
        ((hcoord_rad r).integrable.abs).mul_const _).const_mul _).const_mul _
    have hB_global_bdd : ∀ p ∈ S ×ˢ S, ∀ ε, |X p.1 ε - X p.2 ε| ≤ B_global ε :=
      fun p hp ε ↦ by
        obtain ⟨h1, h2⟩ := Set.mem_prod.mp hp
        have hd : dist p.1 p.2 ≤ 2 := by
          have hp1 : ‖p.1‖ ≤ 1 := by simpa [S, Metric.mem_closedBall, dist_zero_right] using h1
          have hp2 : ‖p.2‖ ≤ 1 := by simpa [S, Metric.mem_closedBall, dist_zero_right] using h2
          simpa [dist_eq_norm] using (norm_sub_le p.1 p.2).trans (by linarith)
        calc |X p.1 ε - X p.2 ε|
          _ = |(n : ℝ)⁻¹ * ∑ r : Fin n, ε r * (φ ((R • p.1).ofLp ⬝ᵥ ω r) -
                φ ((R • p.2).ofLp ⬝ᵥ ω r))| := by
              congr 1; simp only [X, ← mul_sub, ← Finset.sum_sub_distrib]
          _ ≤ (n : ℝ)⁻¹ * ∑ r : Fin n, |ε r| * (R * dist p.1 p.2 * ‖WithLp.toLp 2 (ω r)‖) := by
              rw [abs_mul, abs_inv, abs_of_pos hn_pos]
              refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun r _ ↦ ?_)) (inv_nonneg.mpr hn_pos.le)
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hX_lip p.1 p.2 r) (abs_nonneg _)
          _ ≤ (n : ℝ)⁻¹ * ∑ r : Fin n, 2 * (|ε r| * (R * ‖WithLp.toLp 2 (ω r)‖)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hd hR_pos.le) (norm_nonneg _)) (abs_nonneg _)).trans_eq
                  (by ring)) (inv_nonneg.mpr hn_pos.le)
          _ = B_global ε := by dsimp only [B_global]; rw [← Finset.mul_sum]; ring
    obtain ⟨hbdd_osc, hint_osc⟩ := measurable_and_integrable_sSup_rademacher (hSne.prod hSne)
      (fun p ε ↦ X p.1 ε - X p.2 ε)
      (fun ε ↦ ((hX_cont ε).comp continuous_fst).sub ((hX_cont ε).comp continuous_snd))
      hB_global_bdd hB_global_int fun p ↦ (hX_meas p.1).sub (hX_meas p.2)
    obtain ⟨hbdd_loc, hint_loc⟩ := measurable_and_integrable_sSup_rademacher hloc_ne
      (fun p ε ↦ X p.1 ε - X p.2 ε)
      (fun ε ↦ ((hX_cont ε).comp continuous_fst).sub ((hX_cont ε).comp continuous_snd))
      (fun p hp ↦ hB_global_bdd p ⟨hp.1, hp.2.1⟩) hB_global_int
      fun p ↦ (hX_meas p.1).sub (hX_meas p.2)
    have hdiam : ∀ s ∈ S, ∀ t ∈ S, dist s t ≤ 2 := fun s hs t ht ↦ by
      have hs1 : ‖s‖ ≤ 1 := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hs
      have ht1 : ‖t‖ ≤ 1 := by simpa [S, Metric.mem_closedBall, dist_zero_right] using ht
      simpa [dist_eq_norm] using (norm_sub_le s t).trans (by linarith)
    have hcover : ∀ s ∈ S, ∃ c ∈ N₀, dist s c ≤ η_real := fun s hs ↦ by
      obtain ⟨c, hc, hsc⟩ := hN₀_cov.exists_norm_sub_le hs
      exact ⟨c, Finset.mem_coe.mp hc, by simpa [dist_eq_norm, hη_coe] using hsc⟩
    have hdisc_set := one_step_discretization_subgaussian_process_sharp hX_subg hSne hN₀_ne hN₀_sub
      zero_le_two hdiam hcover hbdd_loc hint_osc hint_loc
    have hrad_eq : absEmpiricalRademacherComplexity (trigClass k R φ) ω =
        ∫ ε : Fin n → ℝ, sSup ((fun u : EuclideanSpace ℝ (Fin k) ↦ |X u ε|) '' S) ∂μ_rad := by
      have hbr := integral_pi_rademacherMeasure_eq_expect (κ := Fin n)
        (fun ε ↦ sSup ((fun u : EuclideanSpace ℝ (Fin k) ↦ |X u ε|) '' S))
      dsimp only at hbr; rw [hbr, absEmpiricalRademacherComplexity_def, Fintype.card_fin]
      refine Finset.expect_congr rfl fun ε _ ↦ congrArg sSup ?_
      ext y; constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        have hv_mem : R⁻¹ • u ∈ S := by
          have huR : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv,
            Real.norm_of_nonneg hR_pos.le]
          exact (mul_le_mul_of_nonneg_left huR (inv_nonneg.mpr hR_pos.le)).trans_eq
            (inv_mul_cancel₀ hR_pos.ne')
        refine ⟨R⁻¹ • u, hv_mem, ?_⟩
        simp only [X, smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
      · rintro ⟨u, hu, rfl⟩
        have huR : R • u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R := by
          have hu1 : ‖u‖ ≤ 1 := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hu
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hR_pos.le]
          exact mul_le_of_le_one_right hR_pos.le hu1
        exact ⟨_, ⟨R • u, huR, rfl⟩, rfl⟩
    have habs_le_osc : ∫ ε : Fin n → ℝ,
          sSup ((fun u : EuclideanSpace ℝ (Fin k) ↦ |X u ε|) '' S) ∂μ_rad ≤
        ∫ ε : Fin n → ℝ,
          sSup ((fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
            X p.1 ε - X p.2 ε) '' (S ×ˢ S)) ∂μ_rad := by
      have hX0 : ∀ ε, X 0 ε = 0 := fun ε ↦ by simp [X, hφ0]
      have hpt_abs : ∀ ε, sSup ((fun u : EuclideanSpace ℝ (Fin k) ↦ |X u ε|) '' S) ≤
          sSup ((fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
            X p.1 ε - X p.2 ε) '' (S ×ˢ S)) := fun ε ↦
        csSup_le (hSne.image _) fun _ ⟨u, hu, h⟩ ↦ h ▸ abs_le.mpr ⟨by
          have hle := le_csSup (hbdd_osc ε) ⟨(0, u), Set.mk_mem_prod h0S hu, rfl⟩
          dsimp only at hle; linarith [hX0 ε], by
          have hle := le_csSup (hbdd_osc ε) ⟨(u, 0), Set.mk_mem_prod hu h0S, rfl⟩
          dsimp only at hle; linarith [hX0 ε]⟩
      obtain ⟨_, hint_abs⟩ := measurable_and_integrable_sSup_rademacher hSne
        (fun u ε ↦ |X u ε|) (fun ε ↦ (hX_cont ε).abs)
        (fun u hu ε ↦ by simpa [hX0 ε] using hB_global_bdd (u, 0) ⟨hu, h0S⟩ ε)
        hB_global_int fun u ↦ continuous_abs.measurable.comp (hX_meas u)
      exact integral_mono hint_abs hint_osc hpt_abs
    have hloc_le : ∫ ε : Fin n → ℝ, sSup ((fun p : EuclideanSpace ℝ (Fin k) ×
          EuclideanSpace ℝ (Fin k) ↦ X p.1 ε - X p.2 ε) '' locSet) ∂μ_rad ≤
        R * η_real * √(τ / n) := by
      have hbr_loc := integral_pi_rademacherMeasure_eq_expect (κ := Fin n)
        (fun ε ↦ sSup ((fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
          X p.1 ε - X p.2 ε) '' locSet))
      have h_pt : ∀ ε : Fin n → ℤˣ,
          sSup ((fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
            X p.1 (fun i ↦ (ε i : ℤ)) - X p.2 (fun i ↦ (ε i : ℤ))) '' locSet) ≤
          R * η_real * √(τ / n) := fun ε ↦
        csSup_le (hloc_ne.image _) fun _ ⟨p, hp, h⟩ ↦ h ▸ by
          dsimp only
          have hsum1 : |∑ r : Fin n, ((ε r : ℤ) : ℝ) *
                (φ ((R • p.1).ofLp ⬝ᵥ ω r) - φ ((R • p.2).ofLp ⬝ᵥ ω r))| ≤
              (R * η_real) * ∑ r : Fin n, ‖WithLp.toLp 2 (ω r)‖ := by
            rw [Finset.mul_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
            rw [abs_mul, show |((ε r : ℤ) : ℝ)| = 1 by
              rcases Int.units_eq_one_or (ε r) with h1 | h1 <;> simp [h1], one_mul]
            exact (hX_lip p.1 p.2 r).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hp.2.2 hR_pos.le) (norm_nonneg _))
          have hcs2 : ∑ r : Fin n, ‖WithLp.toLp 2 (ω r)‖ ≤ √(n : ℝ) * √τ := by
            simpa [τ] using Real.sum_mul_le_sqrt_mul_sqrt (s := (Finset.univ : Finset (Fin n)))
              (fun _ ↦ (1 : ℝ)) (fun r ↦ ‖WithLp.toLp 2 (ω r)‖)
          refine (le_abs_self _).trans ?_
          rw [show (X p.1 fun i ↦ ((ε i : ℤ) : ℝ)) - X p.2 (fun i ↦ ((ε i : ℤ) : ℝ)) =
              (n : ℝ)⁻¹ * ∑ r : Fin n, ((ε r : ℤ) : ℝ) *
                (φ ((R • p.1).ofLp ⬝ᵥ ω r) - φ ((R • p.2).ofLp ⬝ᵥ ω r)) by
            simp only [X, ← mul_sub, ← Finset.sum_sub_distrib],
            abs_mul, abs_inv, abs_of_pos hn_pos]
          refine ((mul_le_mul_of_nonneg_left (hsum1.trans (mul_le_mul_of_nonneg_left hcs2
            (by positivity))) (inv_nonneg.mpr hn_pos.le))).trans_eq ?_
          rw [Real.sqrt_div hτ_nn]; have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          have hnsq : (√(n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
          field_simp [hn_pos.ne', hsn]; rw [hnsq]
      dsimp only at hbr_loc; rw [hbr_loc]
      refine (Finset.expect_le_expect fun ε _ ↦ h_pt ε).trans_eq ?_
      convert Finset.expect_const (s := (Finset.univ : Finset (Fin n → ℤˣ)))
        Finset.univ_nonempty (R * η_real * √(τ / n))
    have hsc_ge1 : (1 : ℝ) ≤ √Cτ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hCτ_ge1
    have hlog_N₀ : Real.log N₀.card ≤ 4 * (k : ℝ) * Real.log (n * Cτ) := by
      have hcard_le : (N₀.card : ℝ) ≤ (5 * (n : ℝ) * √Cτ) ^ k := by
        have h2 : (1 + 2 / (η : ℝ)) ≤ 5 * (n : ℝ) * √Cτ := by
          rw [hη_coe, show 2 / η_real = 4 * (n : ℝ) * √Cτ by dsimp only [η_real]; field_simp; ring]
          have hn1 : (1 : ℝ) ≤ n := mod_cast (by omega : 1 ≤ n); nlinarith
        exact hN₀_card.trans (pow_le_pow_left₀ (by positivity) h2 k)
      have hlog5 : Real.log 5 ≤ 3 * Real.log 2 :=
        (Real.log_le_log (by norm_num) (by norm_num : (5 : ℝ) ≤ 2 ^ (3 : ℕ))).trans_eq
          (by rw [Real.log_pow]; norm_cast)
      have hsc_le : √Cτ ≤ Cτ := by
        nlinarith [mul_le_mul_of_nonneg_left hsc_ge1 (Real.sqrt_nonneg Cτ),
          Real.mul_self_sqrt (by linarith : 0 ≤ Cτ)]
      have hlog_nsc : Real.log (5 * (n : ℝ) * √Cτ) ≤ 4 * Real.log (n * Cτ) := by
        rw [mul_assoc, Real.log_mul (by norm_num) (by positivity)]
        linarith [Real.log_le_log zero_lt_two hnC_ge2, Real.log_le_log
          (by positivity : (0 : ℝ) < n * √Cτ) (mul_le_mul_of_nonneg_left hsc_le hn_pos.le)]
      refine (Real.log_le_log (by positivity [hN₀_ne.card_pos]) hcard_le).trans ?_
      rw [Real.log_pow]
      exact (mul_le_mul_of_nonneg_left hlog_nsc (Nat.cast_nonneg k)).trans_eq (by ring)
    have hterm_net : 2 * (σ_proc : ℝ) * 2 * √(Real.log N₀.card) ≤
        8 * R * √((k : ℝ) * (τ / n) * Real.log (n * Cτ) / n) := by
      have h1 : √(Real.log N₀.card) ≤ 2 * √((k : ℝ) * Real.log (n * Cτ)) :=
        (Real.sqrt_le_sqrt (by linarith :
          Real.log N₀.card ≤ 4 * ((k : ℝ) * Real.log (n * Cτ)))).trans_eq <| by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h2 : √τ * √((k : ℝ) * Real.log (n * Cτ)) / n =
          √((k : ℝ) * (τ / n) * Real.log (n * Cτ) / n) :=
        (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
          rw [div_pow, mul_pow, Real.sq_sqrt hτ_nn, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity)]; field_simp [hn_pos.ne'])
      rw [hσ_coe]
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by
        rw [show 2 * (R * √τ / n) * 2 * (2 * √((k : ℝ) * Real.log (n * Cτ))) =
          8 * R * (√τ * √((k : ℝ) * Real.log (n * Cτ)) / n) by ring, h2])
    have hterm_loc : R * η_real * √(τ / n) ≤ R * √((k : ℝ) * (τ / n) * Real.log (n * Cτ) / n) := by
      have hη_le : η_real ≤ √((k : ℝ) * Real.log (n * Cτ) / n) := by
        refine (sq_le_sq₀ hη_pos.le (Real.sqrt_nonneg _)).mp ?_
        rw [Real.sq_sqrt (by positivity)]; dsimp only [η_real]
        rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hn_pos]
        have hk1 : (1 : ℝ) ≤ k := mod_cast hk; have hn2 : (2 : ℝ) ≤ n := mod_cast hn
        have hlog_half : (1 / 2 : ℝ) ≤ Real.log (n * Cτ) := by
          have h := Real.one_sub_inv_le_log_of_pos zero_lt_two; norm_num at h
          linarith [Real.log_le_log zero_lt_two hnC_ge2]
        have hden : 4 * (n : ℝ) ≤ (2 * (n : ℝ) * √Cτ) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
        have hkl : (1 / 2 : ℝ) ≤ (k : ℝ) * Real.log (n * Cτ) := by nlinarith
        nlinarith
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le hR)
        (Real.sqrt_nonneg _)).trans_eq (by
          rw [mul_assoc, ← Real.sqrt_mul (by positivity)]; congr 2; ring)
    linarith [hrad_eq, habs_le_osc, hdisc_set, hloc_le, hterm_net, hterm_loc,
      show 0 ≤ R * √((k : ℝ) * (τ / n) * Real.log (n * Cτ) / n) by positivity]

private lemma integral_empiricalSupDiscrepancy_trig_le {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    {μ : Measure (Fin k → ℝ)} [IsProbabilityMeasure μ]
    (hmem : ∀ i, MemLp (fun y : Fin k → ℝ ↦ y i) 2 μ) {R : ℝ} (hR : 0 ≤ R) {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ0 : φ 0 = 0) (hφ_lip : ∀ a b : ℝ, |φ a - φ b| ≤ |a - b|)
    (hφ_bdd : ∀ a : ℝ, |φ a| ≤ 2) :
    let S := icaSecondMoment μ id; let C_R : ℝ := max 1 (R ^ 2 * S.trace)
    Integrable (empiricalSupDiscrepancy μ (trigClass k R φ)) (Measure.pi fun _ : Fin n ↦ μ) ∧
    ∫ ω : Fin n → Fin k → ℝ, empiricalSupDiscrepancy μ (trigClass k R φ) ω
        ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      48 * R * √((k : ℝ) * S.trace * Real.log (n * C_R) / n) := by
  have hne_n : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  dsimp only; set S := icaSecondMoment μ id; set C_R : ℝ := max 1 (R ^ 2 * S.trace)
  set Pn : Measure (Fin n → Fin k → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have hmeas_F : ∀ f ∈ trigClass k R φ, Measurable f := by
    rintro _ ⟨u, _, rfl⟩
    exact (hφ_cont.comp (by simp only [dotProduct]; fun_prop :
      Continuous fun y : Fin k → ℝ ↦ u.ofLp ⬝ᵥ y)).measurable
  have hbdd_F : ∀ f ∈ trigClass k R φ, ∀ y, |f y| ≤ 2 := by rintro _ ⟨u, _, rfl⟩ y; exact hφ_bdd _
  obtain ⟨F₀, hsub, hcnt, hlim⟩ := trigClass_countable_dense k R hφ_cont
  have heq_disc : empiricalSupDiscrepancy (κ := Fin n) μ (trigClass k R φ) =
      empiricalSupDiscrepancy (κ := Fin n) μ F₀ := funext fun ω ↦
    empiricalSupDiscrepancy_eq_of_pointwiseDense μ hsub hmeas_F hbdd_F hlim ω
  have hint_disc : Integrable (empiricalSupDiscrepancy (κ := Fin n) μ (trigClass k R φ)) Pn :=
    heq_disc ▸ integrable_empiricalSupDiscrepancy_of_bdd μ hcnt
      (fun f hf ↦ hmeas_F f (hsub hf)) zero_le_two (fun f hf ↦ hbdd_F f (hsub hf))
  refine ⟨hint_disc, ?_⟩; rw [heq_disc]
  have hsym := integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin n) μ hcnt
    (fun f hf ↦ hmeas_F f (hsub hf)) zero_le_two (fun f hf ↦ hbdd_F f (hsub hf))
  rw [← absPopulationRademacherComplexity_eq_of_pointwiseDense μ (Fin n) hsub hbdd_F hlim] at hsym
  have hnorm_sq_int : Integrable (fun y : Fin k → ℝ ↦ ‖WithLp.toLp 2 y‖ ^ 2) μ := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hmem i).integrable_sq
  have hS_trace_eq : S.trace = ∫ y, ‖WithLp.toLp 2 y‖ ^ 2 ∂μ := by
    change (icaSecondMoment μ id).trace = _; rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, icaSecondMoment_apply, id_eq, ← sq, EuclideanSpace.real_norm_sq_eq]
    exact (integral_finsetSum Finset.univ fun i _ ↦ (hmem i).integrable_sq).symm
  have hS_trace_nn : 0 ≤ S.trace := icaSecondMoment_trace_nonneg μ
  let Z : (Fin n → Fin k → ℝ) → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ r : Fin n, ‖WithLp.toLp 2 (ω r)‖ ^ 2
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun _ ↦ by dsimp [Z]; positivity
  have hZ_int : Integrable Z Pn := (integrable_finsetSum Finset.univ fun _ _ ↦
    integrable_comp_eval (μ := fun _ : Fin n ↦ μ) hnorm_sq_int).const_mul _
  have hZ_mean : ∫ ω, Z ω ∂Pn = S.trace := by
    rw [show Z = fun ω ↦ empiricalExpectation ω (fun y ↦ ‖WithLp.toLp 2 y‖ ^ 2) from
      funext fun _ ↦ by rw [empiricalExpectation_def, Fintype.card_fin],
      integral_empiricalExpectation_pi hnorm_sq_int, hS_trace_eq]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rcases eq_or_lt_of_le hS_trace_nn with htr0 | htr_pos
  · have hae_Z0 : Z =ᵐ[Pn] 0 :=
      (integral_eq_zero_iff_of_nonneg hZ_nn hZ_int).mp (hZ_mean.trans htr0.symm)
    have hpop0 : absPopulationRademacherComplexity (Fin n) μ (trigClass k R φ) = 0 := by
      rw [absPopulationRademacherComplexity_def]
      have hae_rad0 : (fun ω ↦ absEmpiricalRademacherComplexity (trigClass k R φ) ω) =ᵐ[Pn]
          fun _ ↦ (0 : ℝ) := hae_Z0.mono fun ω hω ↦ by
        have hτ0 : ∑ r : Fin n, ‖WithLp.toLp 2 (ω r)‖ ^ 2 = 0 :=
          (mul_eq_zero.mp hω).resolve_left (inv_ne_zero hn_pos.ne')
        have hbd := absEmpiricalRademacherComplexity_trig_le hk hn hR hφ0 hφ_lip ω
        simp only [hτ0, zero_div, mul_zero, zero_mul, Real.sqrt_zero] at hbd
        exact le_antisymm hbd (absEmpiricalRademacherComplexity_nonneg _ _)
      rw [integral_congr_ae hae_rad0, integral_zero]
    rw [hpop0, mul_zero] at hsym; exact hsym.trans (by positivity)
  · let L : ℝ := n * (1 + R ^ 2 * S.trace); have hL_pos : 0 < L := by positivity
    have hlogL_pos : 0 < Real.log L := Real.log_pos (by
      have hn2 : (2 : ℝ) ≤ n := mod_cast hn
      dsimp only [L]; nlinarith [mul_nonneg (sq_nonneg R) hS_trace_nn])
    have hlogL_le : Real.log L ≤ 2 * Real.log (n * C_R) := by
      have hn2 : (2 : ℝ) ≤ n := mod_cast hn
      have h1 : L ≤ 2 * (n * C_R) := by
        dsimp [L]; nlinarith [le_max_left 1 (R ^ 2 * S.trace), le_max_right 1 (R ^ 2 * S.trace)]
      refine (Real.log_le_log hL_pos h1).trans ?_
      rw [Real.log_mul zero_lt_two.ne' (by positivity)]
      linarith [Real.log_le_log zero_lt_two (by nlinarith [le_max_left 1 (R ^ 2 * S.trace)] :
        (2 : ℝ) ≤ n * C_R)]
    set t : ℝ := √(Real.log L / S.trace)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hlogL_pos htr_pos)
    have hrad_int : Integrable (absEmpiricalRademacherComplexity (trigClass k R φ)) Pn := by
      rw [show absEmpiricalRademacherComplexity (trigClass k R φ) =
          absEmpiricalRademacherComplexity F₀ from funext fun ω ↦
        absEmpiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd_F hlim ω]
      exact integrable_absEmpiricalRademacherComplexity_of_bdd μ hcnt
        (fun f hf ↦ hmeas_F f (hsub hf)) zero_le_two (fun f hf ↦ hbdd_F f (hsub hf))
    have hA_int : Integrable (fun ω ↦ (n : ℝ) * (1 + R ^ 2 * Z ω)) Pn :=
      ((integrable_const (1 : ℝ)).add (hZ_int.const_mul (R ^ 2))).const_mul (n : ℝ)
    have h1_int : Integrable (fun ω ↦ Real.log L + (n * (1 + R ^ 2 * Z ω)) / L) Pn :=
      (integrable_const _).add (hA_int.div_const L)
    have hlin_int : Integrable (fun ω ↦ Real.log L + (n * (1 + R ^ 2 * Z ω)) / L - 1) Pn :=
      h1_int.sub (integrable_const 1)
    have hlin_mean : ∫ ω, (Real.log L + (n * (1 + R ^ 2 * Z ω)) / L - 1) ∂Pn = Real.log L := by
      rw [integral_sub h1_int (integrable_const 1),
        integral_add (integrable_const _) (hA_int.div_const L), integral_div, integral_const_mul,
        integral_add (integrable_const 1) (hZ_int.const_mul _), integral_const_mul, hZ_mean]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [div_self hL_pos.ne']; ring
    have hpt_rad : ∀ ω, absEmpiricalRademacherComplexity (trigClass k R φ) ω ≤
        12 * R * √((k : ℝ) / n) *
          ((t * Z ω + (Real.log L + (n * (1 + R ^ 2 * Z ω)) / L - 1) / t) / 2) := fun ω ↦ by
      have h1 := absEmpiricalRademacherComplexity_trig_le hk hn hR hφ0 hφ_lip ω
      dsimp only at h1
      rw [show (∑ r : Fin n, ‖WithLp.toLp 2 (ω r)‖ ^ 2) / n = Z ω by
        dsimp only [Z]; rw [div_eq_inv_mul]] at h1
      set Wω : ℝ := Real.log (n * max 1 (R ^ 2 * Z ω))
      have hW_nn : 0 ≤ Wω := Real.log_nonneg (by
        have hn1 : (1 : ℝ) ≤ n := mod_cast (by omega : 1 ≤ n)
        nlinarith [le_max_left (1 : ℝ) (R ^ 2 * Z ω)])
      have hW_le : Wω ≤ Real.log L + (n * (1 + R ^ 2 * Z ω)) / L - 1 := by
        have hA_pos : 0 < (n : ℝ) * (1 + R ^ 2 * Z ω) := by positivity [hZ_nn ω]
        have hmax : max 1 (R ^ 2 * Z ω) ≤ 1 + R ^ 2 * Z ω :=
          max_le (by linarith [mul_nonneg (sq_nonneg R) (hZ_nn ω)]) (by linarith)
        refine (Real.log_le_log (by positivity [le_max_left (1 : ℝ) (R ^ 2 * Z ω)])
          (mul_le_mul_of_nonneg_left hmax hn_pos.le)).trans ?_
        have hdiv := Real.log_div hA_pos.ne' hL_pos.ne'
        linarith [Real.log_le_sub_one_of_pos (div_pos hA_pos hL_pos)]
      have hamgm : √(Z ω * Wω) ≤ (t * Z ω + Wω / t) / 2 := by
        have hmul : √(t * Z ω) * √(Wω / t) = √(Z ω * Wω) := by
          rw [← Real.sqrt_mul (mul_nonneg ht_pos.le (hZ_nn ω))]; congr 1; field_simp [ht_pos.ne']
        nlinarith [sq_nonneg (√(t * Z ω) - √(Wω / t)), Real.sq_sqrt (mul_nonneg ht_pos.le
          (hZ_nn ω)), Real.sq_sqrt (div_nonneg hW_nn ht_pos.le)]
      rw [show √((k : ℝ) * Z ω * Wω / n) = √((k : ℝ) / n) * √(Z ω * Wω) by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; ring] at h1
      exact (h1.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left
        (hamgm.trans (by gcongr)) (by positivity))
    have hpop_le : absPopulationRademacherComplexity (Fin n) μ (trigClass k R φ) ≤
        12 * R * √((k : ℝ) / n) * √(S.trace * Real.log L) := by
      rw [absPopulationRademacherComplexity_def]
      have hub_int : Integrable (fun ω ↦ 12 * R * √((k : ℝ) / n) *
          ((t * Z ω + (Real.log L + (n * (1 + R ^ 2 * Z ω)) / L - 1) / t) / 2)) Pn :=
        ((((hZ_int.const_mul t).add (hlin_int.div_const t)).div_const 2).const_mul _)
      refine (integral_mono hrad_int hub_int hpt_rad).trans_eq ?_
      rw [integral_const_mul, integral_div, integral_add (hZ_int.const_mul t)
        (hlin_int.div_const t), integral_const_mul, integral_div, hZ_mean, hlin_mean]
      congr 1; have ht_sq := Real.sq_sqrt (div_nonneg hlogL_pos.le htr_pos.le)
      exact (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp (by
        rw [div_pow, add_sq, mul_pow, div_pow, ht_sq, Real.sq_sqrt (by positivity)]
        field_simp [htr_pos.ne', ht_pos.ne', hlogL_pos.ne']; norm_num)
    have hsqrt_comb : √((k : ℝ) / n) * √(S.trace * Real.log L) ≤
        2 * √((k : ℝ) * S.trace * Real.log (n * C_R) / n) := by
      have h1 : √((k : ℝ) / n) * √(S.trace * Real.log L) ≤
          √2 * √((k : ℝ) * S.trace * Real.log (n * C_R) / n) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul zero_le_two]
        exact Real.sqrt_le_sqrt <| (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlogL_le htr_pos.le) (by positivity)).trans_eq (by ring)
      exact h1.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num))
        (Real.sqrt_nonneg _))
    exact (hsym.trans (mul_le_mul_of_nonneg_left hpop_le zero_le_two)).trans <|
      (show 2 * (12 * R * √((k : ℝ) / n) * √(S.trace * Real.log L)) =
          24 * R * (√((k : ℝ) / n) * √(S.trace * Real.log L)) by ring).trans_le
        ((mul_le_mul_of_nonneg_left hsqrt_comb (by positivity)).trans_eq (by ring))

/-- Measurability and `L¹` integrability of `ω ↦ sSup ((fun F ↦ g F ω) '' opNormUnitBall k)` under
the product measure `Measure.pi fun _ : Fin n ↦ μ` whenever `g` is continuous in `F`, measurable in
`ω`, nonnegative, and uniformly bounded on `opNormUnitBall k`. -/
theorem measurable_and_integrable_sup_opNormUnitBall {k n : ℕ} {μ : Measure (Fin k → ℝ)}
    [IsProbabilityMeasure μ] {g : Matrix (Fin k) (Fin k) ℝ → (Fin n → Fin k → ℝ) → ℝ} {B : ℝ}
    (hcont : ∀ ω, Continuous fun F ↦ g F ω) (hmeas : ∀ F, Measurable fun ω ↦ g F ω)
    (hnn : ∀ F ω, 0 ≤ g F ω) (hbdd : ∀ F ∈ opNormUnitBall k, ∀ ω, g F ω ≤ B) :
    Measurable (fun ω ↦ sSup ((fun F ↦ g F ω) '' opNormUnitBall k)) ∧
    Integrable (fun ω ↦ sSup ((fun F ↦ g F ω) '' opNormUnitBall k))
      (Measure.pi fun _ : Fin n ↦ μ) := by
  have : SecondCountableTopology (Matrix (Fin k) (Fin k) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin k → Fin k → ℝ))
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (opNormUnitBall k)
  have hsub : Subtype.val '' D ⊆ opNormUnitBall k := by rintro _ ⟨⟨_, hF⟩, _, rfl⟩; exact hF
  have hDne : (Subtype.val '' D).Nonempty := by
    obtain ⟨F, hF⟩ := opNormUnitBall_nonempty k
    obtain ⟨u, hu, _⟩ := mem_closure_iff_seq_limit.mp (hD_dense ⟨F, hF⟩)
    exact ⟨(u 0).1, u 0, hu 0, rfl⟩
  have heq : (fun ω ↦ sSup ((fun F ↦ g F ω) '' opNormUnitBall k)) =
      fun ω ↦ sSup ((fun F ↦ g F ω) '' (Subtype.val '' D)) := funext fun ω ↦ by
    have hbd : BddAbove ((fun F ↦ g F ω) '' opNormUnitBall k) :=
      ⟨B, by rintro _ ⟨F, hF, rfl⟩; exact hbdd F hF ω⟩
    refine le_antisymm (csSup_le ((opNormUnitBall_nonempty k).image _) ?_)
      (csSup_le_csSup hbd (hDne.image _) (Set.image_mono hsub))
    rintro _ ⟨F, hF, rfl⟩
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hD_dense ⟨F, hF⟩)
    exact le_of_tendsto ((hcont ω).continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp hu_lim)) (Eventually.of_forall fun m ↦
        le_csSup (hbd.mono (Set.image_mono hsub)) ⟨(u m).1, ⟨u m, hu_mem m, rfl⟩, rfl⟩)
  have hm : Measurable (fun ω ↦ sSup ((fun F ↦ g F ω) '' opNormUnitBall k)) := by
    rw [heq]; exact Measurable.sSup (hD_cnt.image Subtype.val) fun F _ ↦ hmeas F
  refine ⟨hm, (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)⟩
  have hsup_nn : 0 ≤ sSup ((fun F ↦ g F ω) '' opNormUnitBall k) :=
    Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨F, _, rfl⟩; exact hnn F ω
  rw [Real.norm_of_nonneg hsup_nn]
  exact csSup_le ((opNormUnitBall_nonempty k).image _) fun _ hy ↦ by
    rcases hy with ⟨F, hF, rfl⟩; exact hbdd F hF ω

private lemma continuous_icaJointCharFun_matrix {k : ℕ} (ν : Measure (Fin k → ℝ))
    [IsFiniteMeasure ν] (t : Fin k → ℝ) :
    Continuous (fun F : Matrix (Fin k) (Fin k) ℝ ↦ icaJointCharFun ν F t) := by
  have : FirstCountableTopology (Matrix (Fin k) (Fin k) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin k → Fin k → ℝ))
  simp_rw [icaJointCharFun_def]
  exact continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun F ↦ (by simp only [Matrix.mulVec, dotProduct]; fun_prop :
      Continuous fun y : Fin k → ℝ ↦
        Complex.exp (Complex.I * ↑(t ⬝ᵥ (F *ᵥ y)))).aestronglyMeasurable)
    (fun _ ↦ ae_of_all _ fun _ ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
    (integrable_const 1) (ae_of_all _ fun y ↦ by simp only [Matrix.mulVec, dotProduct]; fun_prop)

private lemma measurable_emp_icaJointCharFun {k n : ℕ} [Nonempty (Fin n)]
    (F : Matrix (Fin k) (Fin k) ℝ) (t : Fin k → ℝ) :
    Measurable (fun ω : Fin n → Fin k → ℝ ↦ icaJointCharFun (empM ω) F t) := by
  simp_rw [icaJointCharFun_empiricalMeasureOfFintype]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ ↦
    (by simp only [Matrix.mulVec, dotProduct]; fun_prop : Continuous fun y : Fin k → ℝ ↦
      Complex.exp (Complex.I * ↑(t ⬝ᵥ (F *ᵥ y)))).measurable.comp (measurable_pi_apply r))

private lemma icaProdMarginalCharFun_eq_prod_joint {k : ℕ} (ν : Measure (Fin k → ℝ))
    (F : Matrix (Fin k) (Fin k) ℝ) (t : Fin k → ℝ) :
    icaProdMarginalCharFun ν F t = ∏ j : Fin k, icaJointCharFun ν F (Pi.single j (t j)) := by
  rw [icaProdMarginalCharFun_def]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [icaJointCharFun_def]; congr 1; ext y; simp [dotProduct, Pi.single_apply]

private lemma norm_icaJointCharFun_sub_le_trig {k n : ℕ} [Nonempty (Fin n)]
    {μ : Measure (Fin k → ℝ)} [IsProbabilityMeasure μ] {F : Matrix (Fin k) (Fin k) ℝ}
    (hF : F ∈ opNormUnitBall k) (t : Fin k → ℝ) (ω : Fin n → Fin k → ℝ) :
    ‖icaJointCharFun (empM ω) F t - icaJointCharFun μ F t‖ ≤
      empiricalSupDiscrepancy μ (trigClass k ‖WithLp.toLp 2 t‖ fun s ↦ Real.cos s - 1) ω +
        empiricalSupDiscrepancy μ (trigClass k ‖WithLp.toLp 2 t‖ Real.sin) ω := by
  let u : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Fᵀ *ᵥ t)
  have hu_mem : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) ‖WithLp.toLp 2 t‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      norm_toLp_transpose_mulVec_le_of_mem_opNormUnitBall hF t
  have hdot : ∀ y : Fin k → ℝ, t ⬝ᵥ (F *ᵥ y) = u.ofLp ⬝ᵥ y := fun y ↦ by
    simp only [u, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hu_cont : Continuous (fun y : Fin k → ℝ ↦ u.ofLp ⬝ᵥ y) := by simp only [dotProduct]; fun_prop
  have hint_exp : Integrable (fun y : Fin k → ℝ ↦ Complex.exp (Complex.I * ↑(u.ofLp ⬝ᵥ y))) μ :=
    Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  have hre_pop : (icaJointCharFun μ F t).re = ∫ y, Real.cos (u.ofLp ⬝ᵥ y) ∂μ := by
    rw [icaJointCharFun_def]; simp_rw [hdot]; rw [← RCLike.re_eq_complex_re, ← integral_re hint_exp]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      simp [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re])
  have him_pop : (icaJointCharFun μ F t).im = ∫ y, Real.sin (u.ofLp ⬝ᵥ y) ∂μ := by
    rw [icaJointCharFun_def]; simp_rw [hdot]; rw [← RCLike.im_eq_complex_im, ← integral_im hint_exp]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      simp [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im])
  have hre_emp : (icaJointCharFun (empM ω) F t).re =
      empiricalExpectation ω (fun y ↦ Real.cos (u.ofLp ⬝ᵥ y)) := by
    rw [icaJointCharFun_empiricalMeasureOfFintype, empiricalExpectation_def, Fintype.card_fin]
    simp_rw [hdot]; rw [show (((n : ℕ) : ℂ)⁻¹) = ↑((n : ℝ)⁻¹) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
      simp [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re])
  have him_emp : (icaJointCharFun (empM ω) F t).im =
      empiricalExpectation ω (fun y ↦ Real.sin (u.ofLp ⬝ᵥ y)) := by
    rw [icaJointCharFun_empiricalMeasureOfFintype, empiricalExpectation_def, Fintype.card_fin]
    simp_rw [hdot]; rw [show (((n : ℕ) : ℂ)⁻¹) = ↑((n : ℝ)⁻¹) by push_cast; rfl,
      Complex.im_ofReal_mul, Complex.im_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
      simp [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im])
  have hcos_shift : empiricalExpectation ω (fun y ↦ Real.cos (u.ofLp ⬝ᵥ y)) -
      ∫ y, Real.cos (u.ofLp ⬝ᵥ y) ∂μ = empiricalExpectation ω (fun y ↦ Real.cos (u.ofLp ⬝ᵥ y) - 1) -
        ∫ y, (Real.cos (u.ofLp ⬝ᵥ y) - 1) ∂μ := by
    have hint_c : Integrable (fun y : Fin k → ℝ ↦ Real.cos (u.ofLp ⬝ᵥ y)) μ :=
      Integrable.of_bound (Real.continuous_cos.comp hu_cont).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
    rw [empiricalExpectation_sub, empiricalExpectation_const,
      integral_sub hint_c (integrable_const 1), integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  have hbdd : ∀ {φ : ℝ → ℝ}, Continuous φ → (∀ a, |φ a| ≤ 2) → BddAbove ((fun f ↦
      |empiricalExpectation ω f - ∫ y, f y ∂μ|) '' trigClass k ‖WithLp.toLp 2 t‖ φ) :=
    fun {φ} hφ hb ↦ bddAbove_empiricalSupDiscrepancy_of_osc μ
      (ℱ := trigClass k ‖WithLp.toLp 2 t‖ φ) (B := 4)
      (by rintro _ ⟨v, _, rfl⟩; exact Integrable.of_bound (hφ.comp
            (by simp only [dotProduct]; fun_prop : Continuous fun y : Fin k → ℝ ↦ v.ofLp ⬝ᵥ y)
            ).aestronglyMeasurable 2 (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hb _)))
      (by rintro _ ⟨v, _, rfl⟩ a b; linarith [abs_sub (φ (v.ofLp ⬝ᵥ a)) (φ (v.ofLp ⬝ᵥ b)),
            hb (v.ofLp ⬝ᵥ a), hb (v.ofLp ⬝ᵥ b)]) ω
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, hre_emp, hre_pop, him_emp, him_pop, hcos_shift]
  exact add_le_add (abs_sub_le_empiricalSupDiscrepancy
    (hbdd (φ := fun s ↦ Real.cos s - 1) (Real.continuous_cos.sub continuous_const) fun a ↦ by
      have := abs_sub (Real.cos a) 1; rw [abs_one] at this; linarith [Real.abs_cos_le_one a])
    ⟨u, hu_mem, rfl⟩) (abs_sub_le_empiricalSupDiscrepancy
    (hbdd Real.continuous_sin fun a ↦ (Real.abs_sin_le_one a).trans one_le_two) ⟨u, hu_mem, rfl⟩)

/-- Non-asymptotic `L¹` expectation bound for the uniform empirical joint characteristic function
deviation over `opNormUnitBall k` for `n ≥ 2` i.i.d. draws from an `L²` probability measure `μ`. -/
theorem integral_sup_icaJointCharFun_sub_le {k n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (Fin k → ℝ)} [IsProbabilityMeasure μ]
    (hmem : ∀ i, MemLp (fun y : Fin k → ℝ ↦ y i) 2 μ) (t : Fin k → ℝ) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    let S := icaSecondMoment μ id; let Ct : ℝ := max 1 (‖WithLp.toLp 2 t‖ ^ 2 * S.trace)
    Integrable (fun ω : Fin n → Fin k → ℝ ↦ sSup ((fun F ↦ ‖icaJointCharFun
      (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin k → ℝ)) F t -
        icaJointCharFun μ F t‖) '' opNormUnitBall k)) (Measure.pi fun _ : Fin n ↦ μ) ∧
    ∫ ω : Fin n → Fin k → ℝ, sSup ((fun F ↦ ‖icaJointCharFun
      (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin k → ℝ)) F t -
        icaJointCharFun μ F t‖) '' opNormUnitBall k) ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      96 * ‖WithLp.toLp 2 t‖ * √((k : ℝ) * S.trace * Real.log (n * Ct) / n) := by
  have hne_n : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega); dsimp only
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp_rw [Subsingleton.elim t 0, icaJointCharFun_zero, sub_self, norm_zero,
      (opNormUnitBall_nonempty 0).image_const, csSup_singleton]
    exact ⟨integrable_zero _ _ _, by rw [integral_zero]; positivity⟩
  · set S := icaSecondMoment μ id; set R : ℝ := ‖WithLp.toLp 2 t‖
    set Ct : ℝ := max 1 (R ^ 2 * S.trace)
    set Pn : Measure (Fin n → Fin k → ℝ) := Measure.pi fun _ : Fin n ↦ μ
    have hg_int := (measurable_and_integrable_sup_opNormUnitBall (μ := μ) (B := 2)
      (g := fun F (ω : Fin n → Fin k → ℝ) ↦ ‖icaJointCharFun (empM ω) F t - icaJointCharFun μ F t‖)
      (fun ω ↦ ((continuous_icaJointCharFun_matrix (empM ω) t).sub
        (continuous_icaJointCharFun_matrix μ t)).norm)
      (fun F ↦ ((measurable_emp_icaJointCharFun F t).sub measurable_const).norm)
      (fun _ _ ↦ norm_nonneg _) fun F _ ω ↦ by
        linarith [norm_icaJointCharFun_le_one (empM ω) F t, norm_icaJointCharFun_le_one μ F t,
          norm_sub_le (icaJointCharFun (empM ω) F t) (icaJointCharFun μ F t)]).2
    refine ⟨hg_int, ?_⟩
    obtain ⟨hcos_int, hcos_bd⟩ := integral_empiricalSupDiscrepancy_trig_le hk hn hmem (R := R)
      (norm_nonneg _) (φ := fun s ↦ Real.cos s - 1) (Real.continuous_cos.sub continuous_const)
      (by simp) (fun a b ↦ by
        simpa [sub_sub_sub_cancel_right, Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul a b)
      (fun a ↦ by
        have := abs_sub (Real.cos a) 1; rw [abs_one] at this; linarith [Real.abs_cos_le_one a])
    obtain ⟨hsin_int, hsin_bd⟩ := integral_empiricalSupDiscrepancy_trig_le hk hn hmem (R := R)
      (norm_nonneg _) Real.continuous_sin Real.sin_zero
      (fun a b ↦ by simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul a b)
      (fun a ↦ (Real.abs_sin_le_one a).trans one_le_two)
    refine ((integral_mono hg_int (hcos_int.add hsin_int) fun ω ↦
      csSup_le ((opNormUnitBall_nonempty k).image _) fun _ ⟨F, hF, h⟩ ↦
        h ▸ norm_icaJointCharFun_sub_le_trig hF t ω).trans_eq
        (integral_add hcos_int hsin_int)).trans (by linarith)

/-- Uniform stochastic boundedness (`O_P`) of the empirical joint characteristic function deviation
over `opNormUnitBall k` across sample sizes `n : {n : ℕ // 2 ≤ n}` at rate
`‖t‖₂ * √(k * S.trace * log (n * C_t) / n)`, where `C_t = max 1 (‖t‖₂² * S.trace)`. -/
theorem isBigOInProbability_sup_icaJointCharFun_sub {k : ℕ}
    {μ : Measure (Fin k → ℝ)} [IsProbabilityMeasure μ]
    (hmem : ∀ i, MemLp (fun y : Fin k → ℝ ↦ y i) 2 μ) (t : Fin k → ℝ) :
    let S := icaSecondMoment μ id; let Ct : ℝ := max 1 (‖WithLp.toLp 2 t‖ ^ 2 * S.trace)
    IsBigOInProbability (fun n : {n : ℕ // 2 ≤ n} ↦ Measure.pi fun _ : Fin n.1 ↦ μ)
      (fun n (ω : Fin n.1 → Fin k → ℝ) ↦ sSup ((fun F ↦ ‖icaJointCharFun
        (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin k → ℝ)) F t -
          icaJointCharFun μ F t‖) '' opNormUnitBall k))
      (fun n ↦ ‖WithLp.toLp 2 t‖ * √((k : ℝ) * S.trace * Real.log (n.1 * Ct) / n.1)) := by
  dsimp only
  refine isBigOInProbability_of_integral_abs_le (C := 96)
    (fun n ↦ (integral_sup_icaJointCharFun_sub_le n.2 hmem t).1.abs) fun n ↦ ?_
  simp_rw [abs_of_nonneg (Real.sSup_nonneg <| forall_mem_image.2 fun _ _ ↦ norm_nonneg _),
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
  linarith [(integral_sup_icaJointCharFun_sub_le n.2 hmem t).2]

/-- Telescoping product inequality on `ℂ`: if `‖a j‖ ≤ 1` and `‖b j‖ ≤ 1` for every `j ∈ s`, then
`‖∏ j ∈ s, a j - ∏ j ∈ s, b j‖ ≤ ∑ j ∈ s, ‖a j - b j‖`. -/
theorem norm_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) {a b : ι → ℂ}
    (ha : ∀ j ∈ s, ‖a j‖ ≤ 1) (hb : ∀ j ∈ s, ‖b j‖ ≤ 1) :
    ‖∏ j ∈ s, a j - ∏ j ∈ s, b j‖ ≤ ∑ j ∈ s, ‖a j - b j‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
    rw [Finset.prod_insert hjs, Finset.prod_insert hjs, Finset.sum_insert hjs,
      show a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        (a j - b j) * ∏ i ∈ s, b i + a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) by ring]
    have hb_s : ‖∏ i ∈ s, b i‖ ≤ 1 := (norm_prod _ _).trans_le <|
      Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hb_s (norm_nonneg _))
      (mul_le_mul (ha j (Finset.mem_insert_self j s))
        (ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))) (norm_nonneg _) zero_le_one)).trans_eq
      (by ring)

/-- Non-asymptotic `L¹` expectation bound for the uniform empirical marginal-product characteristic
function deviation over `opNormUnitBall k` for `n ≥ 2` i.i.d. draws from an `L²` probability
measure `μ`. -/
theorem integral_sup_icaProdMarginalCharFun_sub_le {k n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (Fin k → ℝ)} [IsProbabilityMeasure μ]
    (hmem : ∀ i, MemLp (fun y : Fin k → ℝ ↦ y i) 2 μ) (t : Fin k → ℝ) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    let S := icaSecondMoment μ id; let Ct : ℝ := max 1 (‖WithLp.toLp 2 t‖ ^ 2 * S.trace)
    Integrable (fun ω : Fin n → Fin k → ℝ ↦ sSup ((fun F ↦ ‖icaProdMarginalCharFun
      (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin k → ℝ)) F t -
        icaProdMarginalCharFun μ F t‖) '' opNormUnitBall k)) (Measure.pi fun _ : Fin n ↦ μ) ∧
    ∫ ω : Fin n → Fin k → ℝ, sSup ((fun F ↦ ‖icaProdMarginalCharFun
      (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin k → ℝ)) F t -
        icaProdMarginalCharFun μ F t‖) '' opNormUnitBall k) ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      96 * ‖WithLp.toLp 2 t‖ * √(((k : ℝ) ^ 2) * S.trace * Real.log (n * Ct) / n) := by
  have hne_n : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega); dsimp only
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp_rw [Subsingleton.elim t 0, icaProdMarginalCharFun_zero, sub_self, norm_zero,
      (opNormUnitBall_nonempty 0).image_const, csSup_singleton]
    exact ⟨integrable_zero _ _ _, by rw [integral_zero]; positivity⟩
  · set S := icaSecondMoment μ id; set R : ℝ := ‖WithLp.toLp 2 t‖
    set Ct : ℝ := max 1 (R ^ 2 * S.trace)
    set Pn : Measure (Fin n → Fin k → ℝ) := Measure.pi fun _ : Fin n ↦ μ
    have hg_int := (measurable_and_integrable_sup_opNormUnitBall (μ := μ) (B := 2)
      (g := fun F (ω : Fin n → Fin k → ℝ) ↦
        ‖icaProdMarginalCharFun (empM ω) F t - icaProdMarginalCharFun μ F t‖)
      (fun ω ↦ by
        simp_rw [icaProdMarginalCharFun_eq_prod_joint]
        exact ((continuous_finsetProd Finset.univ fun j _ ↦
          continuous_icaJointCharFun_matrix (empM ω) _).sub
          (continuous_finsetProd Finset.univ fun j _ ↦
            continuous_icaJointCharFun_matrix μ _)).norm)
      (fun F ↦ by
        simp_rw [icaProdMarginalCharFun_eq_prod_joint]
        exact ((Finset.measurable_prod Finset.univ fun j _ ↦
          measurable_emp_icaJointCharFun F _).sub measurable_const).norm)
      (fun _ _ ↦ norm_nonneg _) fun F _ ω ↦ by
        linarith [norm_icaProdMarginalCharFun_le_one (empM ω) F t,
          norm_icaProdMarginalCharFun_le_one μ F t,
          norm_sub_le (icaProdMarginalCharFun (empM ω) F t) (icaProdMarginalCharFun μ F t)]).2
    refine ⟨hg_int, ?_⟩
    have hnorm_tj : ∀ j : Fin k, ‖WithLp.toLp 2 (Pi.single j (t j) : Fin k → ℝ)‖ = |t j| :=
      fun j ↦ by
        rw [EuclideanSpace.norm_eq]; simp only [Pi.single_apply, Real.norm_eq_abs]
        rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj]) (by simp)]
        simp [Real.sqrt_sq_eq_abs]
    have hpt : ∀ ω : Fin n → Fin k → ℝ, sSup ((fun F ↦
          ‖icaProdMarginalCharFun (empM ω) F t - icaProdMarginalCharFun μ F t‖) ''
            opNormUnitBall k) ≤
        ∑ j : Fin k, sSup ((fun F ↦ ‖icaJointCharFun (empM ω) F (Pi.single j (t j)) -
          icaJointCharFun μ F (Pi.single j (t j))‖) '' opNormUnitBall k) := fun ω ↦
      csSup_le ((opNormUnitBall_nonempty k).image _) fun _ ⟨F, hF, h⟩ ↦ h ▸ by
        dsimp only; rw [icaProdMarginalCharFun_eq_prod_joint, icaProdMarginalCharFun_eq_prod_joint]
        refine (norm_prod_sub_prod_le_sum Finset.univ
          (fun j _ ↦ norm_icaJointCharFun_le_one (empM ω) F _)
          (fun j _ ↦ norm_icaJointCharFun_le_one μ F _)).trans
          (Finset.sum_le_sum fun j _ ↦ le_csSup ⟨2, fun _ ⟨G, _, hG⟩ ↦ hG ▸ by
            linarith [norm_icaJointCharFun_le_one (empM ω) G (Pi.single j (t j)),
              norm_icaJointCharFun_le_one μ G (Pi.single j (t j)),
              norm_sub_le (icaJointCharFun (empM ω) G (Pi.single j (t j)))
                (icaJointCharFun μ G (Pi.single j (t j)))]⟩ ⟨F, hF, rfl⟩)
    have hS_trace_nn : 0 ≤ S.trace := icaSecondMoment_trace_nonneg μ
    have hcs_t : ∑ j : Fin k, |t j| ≤ √(k : ℝ) * R := by
      simpa [R, EuclideanSpace.norm_eq, Real.norm_eq_abs] using Real.sum_mul_le_sqrt_mul_sqrt
        (s := (Finset.univ : Finset (Fin k))) (fun _ ↦ (1 : ℝ)) (fun j ↦ |t j|)
    refine ((integral_mono hg_int (integrable_finsetSum Finset.univ fun j _ ↦
      (integral_sup_icaJointCharFun_sub_le hn hmem (Pi.single j (t j))).1) hpt).trans_eq
      (integral_finsetSum Finset.univ fun j _ ↦
        (integral_sup_icaJointCharFun_sub_le hn hmem (Pi.single j (t j))).1)).trans ?_
    refine (Finset.sum_le_sum fun j _ ↦ show _ ≤
      |t j| * (96 * √((k : ℝ) * S.trace * Real.log (n * Ct) / n)) from ?_).trans ?_
    · have hj := (integral_sup_icaJointCharFun_sub_le hn hmem (Pi.single j (t j))).2
      rw [hnorm_tj j] at hj
      have hCtj : max 1 (|t j| ^ 2 * S.trace) ≤ Ct := max_le (le_max_left _ _)
        ((mul_le_mul_of_nonneg_right (by
          rw [sq_abs]; simpa [R, EuclideanSpace.real_norm_sq_eq] using
            Finset.single_le_sum (fun l _ ↦ sq_nonneg (t l)) (Finset.mem_univ j))
          hS_trace_nn).trans (le_max_right _ _))
      have hlog : Real.log (n * max 1 (|t j| ^ 2 * S.trace)) ≤ Real.log (n * Ct) :=
        Real.log_le_log (mul_pos (Nat.cast_pos.mpr (by omega))
          (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
          (mul_le_mul_of_nonneg_left hCtj (Nat.cast_nonneg n))
      have hsq : √((k : ℝ) * (icaSecondMoment μ id).trace *
          Real.log (n * max 1 (|t j| ^ 2 * (icaSecondMoment μ id).trace)) / n) ≤
          √((k : ℝ) * S.trace * Real.log (n * Ct) / n) := Real.sqrt_le_sqrt <|
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog
          (mul_nonneg (Nat.cast_nonneg k) hS_trace_nn)) (Nat.cast_nonneg n)
      exact (hj.trans (mul_le_mul_of_nonneg_left hsq (by positivity))).trans_eq (by ring)
    · rw [← Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_right hcs_t (by positivity)).trans_eq ?_
      rw [show (√(k : ℝ) * R) * (96 * √((k : ℝ) * S.trace * Real.log (n * Ct) / n)) =
          96 * R * (√(k : ℝ) * √((k : ℝ) * S.trace * Real.log (n * Ct) / n)) by ring,
        ← Real.sqrt_mul (Nat.cast_nonneg k)]; congr 2; ring

/-- Trace-rate uniform stochastic boundedness (`O_P`) of the empirical marginal-product
characteristic function deviation over `opNormUnitBall k` across `n : {n : ℕ // 2 ≤ n}` at rate
`‖t‖₂ * √(k² * S.trace * log (n * C_t) / n)`, where `C_t = max 1 (‖t‖₂² * S.trace)`. -/
theorem isBigOInProbability_sup_icaProdMarginalCharFun_sub_trace {k : ℕ} {μ : Measure (Fin k → ℝ)}
    [IsProbabilityMeasure μ] (hmem : ∀ i, MemLp (fun y : Fin k → ℝ ↦ y i) 2 μ) (t : Fin k → ℝ) :
    let S := icaSecondMoment μ id; let Ct : ℝ := max 1 (‖WithLp.toLp 2 t‖ ^ 2 * S.trace)
    IsBigOInProbability (fun n : {n : ℕ // 2 ≤ n} ↦ Measure.pi fun _ : Fin n.1 ↦ μ)
      (fun n (ω : Fin n.1 → Fin k → ℝ) ↦ sSup ((fun F ↦ ‖icaProdMarginalCharFun
        (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin k → ℝ)) F t -
          icaProdMarginalCharFun μ F t‖) '' opNormUnitBall k))
      (fun n ↦ ‖WithLp.toLp 2 t‖ * √(((k : ℝ) ^ 2) * S.trace * Real.log (n.1 * Ct) / n.1)) := by
  dsimp only; refine isBigOInProbability_of_integral_abs_le (C := 96)
    (fun n ↦ (integral_sup_icaProdMarginalCharFun_sub_le n.2 hmem t).1.abs) fun n ↦ ?_
  simp_rw [abs_of_nonneg (Real.sSup_nonneg <| forall_mem_image.2 fun _ _ ↦ norm_nonneg _),
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
  linarith [(integral_sup_icaProdMarginalCharFun_sub_le n.2 hmem t).2]

private lemma log_mul_le_mul_log_of_two_le {a C : ℝ} (ha : 2 ≤ a) (hC : 1 ≤ C) :
    Real.log (a * C) ≤ (1 + Real.log C / Real.log 2) * Real.log a := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  calc Real.log (a * C)
    _ = Real.log a + (Real.log C / Real.log 2) * Real.log 2 := by
        rw [Real.log_mul (by linarith) (by linarith), div_mul_cancel₀ _ hlog2.ne']
    _ ≤ Real.log a + (Real.log C / Real.log 2) * Real.log a := add_le_add_right
        (mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two ha)
          (div_nonneg (Real.log_nonneg hC) hlog2.le)) _
    _ = (1 + Real.log C / Real.log 2) * Real.log a := by ring

/-- Operator-norm uniform stochastic boundedness (`O_P`) of the empirical marginal-product
characteristic function deviation over `opNormUnitBall k` across `n : {n : ℕ // 2 ≤ n}` at rate
`‖t‖₂ * √(k² * ‖S‖₂ * log n / n)` for fixed `t : Fin k → ℝ`. -/
theorem isBigOInProbability_sup_icaProdMarginalCharFun_sub {k : ℕ} {μ : Measure (Fin k → ℝ)}
    [IsProbabilityMeasure μ] (hmem : ∀ i, MemLp (fun y : Fin k → ℝ ↦ y i) 2 μ) (t : Fin k → ℝ) :
    let S := icaSecondMoment μ id
    IsBigOInProbability (fun n : {n : ℕ // 2 ≤ n} ↦ Measure.pi fun _ : Fin n.1 ↦ μ)
      (fun n (ω : Fin n.1 → Fin k → ℝ) ↦ sSup ((fun F ↦ ‖icaProdMarginalCharFun
        (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin k → ℝ)) F t -
          icaProdMarginalCharFun μ F t‖) '' opNormUnitBall k))
      (fun n ↦ ‖WithLp.toLp 2 t‖ * √(((k : ℝ) ^ 2) * Matrix.l2OpNorm S * Real.log n.1 / n.1)) := by
  dsimp only; set S := icaSecondMoment μ id; set Ct : ℝ := max 1 (‖WithLp.toLp 2 t‖ ^ 2 * S.trace)
  have hCt_ge1 : 1 ≤ Ct := le_max_left _ _
  have hA_nn : 0 ≤ (k : ℝ) * (1 + Real.log Ct / Real.log 2) := mul_nonneg (Nat.cast_nonneg k)
    (add_nonneg zero_le_one (div_nonneg (Real.log_nonneg hCt_ge1) (Real.log_pos one_lt_two).le))
  refine (isBigOInProbability_sup_icaProdMarginalCharFun_sub_trace hmem t).mono
    (C := √((k : ℝ) * (1 + Real.log Ct / Real.log 2))) fun n ↦ ?_
  have hn2 : (2 : ℝ) ≤ n.1 := mod_cast n.2
  have hprod : S.trace * Real.log (n.1 * Ct) ≤
      ((k : ℝ) * (1 + Real.log Ct / Real.log 2)) * (Matrix.l2OpNorm S * Real.log n.1) :=
    (mul_le_mul (trace_le_card_mul_l2OpNorm S) (log_mul_le_mul_log_of_two_le hn2 hCt_ge1)
      (Real.log_nonneg (by nlinarith))
      (mul_nonneg (Nat.cast_nonneg k) (Matrix.l2OpNorm_nonneg S))).trans_eq (by ring)
  have hdiv : ((k : ℝ) ^ 2) * S.trace * Real.log (n.1 * Ct) / n.1 ≤
      ((k : ℝ) * (1 + Real.log Ct / Real.log 2)) *
        (((k : ℝ) ^ 2) * Matrix.l2OpNorm S * Real.log n.1 / n.1) :=
    (div_le_div_of_nonneg_right ((by ring : (k : ℝ) ^ 2 * S.trace * Real.log (n.1 * Ct) =
      (k : ℝ) ^ 2 * (S.trace * Real.log (n.1 * Ct))).trans_le
      (mul_le_mul_of_nonneg_left hprod (sq_nonneg _))) (Nat.cast_nonneg n.1)).trans_eq (by ring)
  have hsq := (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_mul hA_nn _)
  rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)),
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
  exact (mul_le_mul_of_nonneg_left hsq (norm_nonneg _)).trans_eq (by ring)

end UniformECFBounds
end Papers.arxiv_2401_08468
