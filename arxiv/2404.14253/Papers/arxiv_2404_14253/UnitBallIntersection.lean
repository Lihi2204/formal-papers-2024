module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Dare, Markus Kiderlen, Christoph
   Thäle, "A Blaschke–Petkantschin formula for linear and affine subspaces with application to
   intersection probabilities", arXiv:2404.14253, https://arxiv.org/abs/2404.14253, DOI:
   https://doi.org/10.1016/j.na.2024.113672. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14253.Defs
public import Papers.arxiv_2404_14253.MainFormula
public import Papers.arxiv_2404_14253.MainFormulaBochner
public import Papers.arxiv_2404_14253.ClosedFormsAndAsymptotics

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Section 5: Intersection Probabilities for Linear and Affine Subspaces Hitting the Unit Ball

Formalization of Section 5 (`\label{sec:Application1}`, `EmilMarkusChristoph.tex:557–699`):

1. **Theorem 5.1 (`\label{thm:Application}`, `EmilMarkusChristoph.tex:567–599`)**:
   - `unitBallInterDist_cdf`: cumulative distribution function of $d(o, E \cap L)$ for
     $L \sim \nu_q$ independent of $E \sim \kappa_{q-\gamma}^{-1} \mu_{n-q+\gamma}\vert_{[B^n]}$.
   - `unitBallInterDist_map_eq_withDensity`: pushforward of $\nu_q \otimes \mu_{\mathrm{ball}}$
     along $d(o, E \cap L)$ equals Lebesgue measure with density $f_{n,q,\gamma}$.
   - `unitBallInterDensity_isProbabilityDensity` and `ae_pos_unitBallInterDist`.
2. **Remarks (`EmilMarkusChristoph.tex:602`)**:
   - `continuousAt_unitBallInterDensity_one`: continuity of $f_{n,q,\gamma}$ at $\delta = 1$.
   - `unitBallInterDist_map_fixedSubspace_eq_withDensity`: invariance when $L$ is replaced by a
     deterministic subspace $L_0 \in G(n, q)$.
3. **Corollary 5.2 (`EmilMarkusChristoph.tex:606–611`)**:
   - `integrable_rpow_unitBallInterDist_iff` and deterministic-$L_0$ counterpart
     `integrable_rpow_unitBallInterDist_fixedSubspace_iff`.
   - `unitBallInterDist_expectation_top_of_gamma_zero`: infinite expectation when $\gamma = 0$.
4. **Corollary 5.3 (`EmilMarkusChristoph.tex:621–626`) and bridge to `ClosedFormsAndAsymptotics`**:
   - `unitBallInter_hittingProb` and `unitBallInter_hittingProb_fixedSubspace`.
   - `unitBallInterDensity_eq_rawUnitBallDensity`,
     `unitBallInterProb_eq_integral_unitBallInterDensity`,
     `unitBallInterExpectation_eq_integral_mul_density`,
     `expectation_unitBallInterDist_three_two_one`, and intended-domain non-vacuity.
-/

public section
noncomputable section
namespace Papers.arxiv_2404_14253
open MeasureTheory EuclideanSpace ProbabilityTheory Filter Set
open scoped ENNReal Topology MeasureTheory EuclideanSpace.AffineGrassmannian

section Helpers

private lemma ae_ne_zero_volume : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ 0 := by
  rw [ae_iff, show {r : ℝ | ¬ r ≠ 0} = {0} by ext r; simp]; simp

private lemma indicator_preimage_one {α β : Type*} (f : α → β) (s : Set β) :
    (f ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) = fun x ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f x) :=
  funext fun x ↦ by by_cases hx : f x ∈ s <;> simp [Set.indicator, hx]

private lemma lintegral_Ioi_mul_unitBallInterDensity {n q γ : ℕ} (g : ℝ → ℝ≥0∞) :
    (∫⁻ r in Set.Ioi (0 : ℝ), g r * ENNReal.ofReal (unitBallInterDensity n q γ r)) =
      ∫⁻ r : ℝ, g r * ENNReal.ofReal (unitBallInterDensity n q γ r) := by
  rw [← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr_ae (ae_ne_zero_volume.mono fun r hr0 ↦ ?_)
  by_cases hr_pos : 0 < r
  · simp [Set.indicator, hr_pos]
  · simp [Set.indicator, hr_pos, unitBallInterDensity_apply, lt_of_le_of_ne (not_lt.mp hr_pos) hr0]

private lemma setLIntegral_Iic_unitBallInterDensity {n q γ : ℕ} (δ : ℝ) :
    (∫⁻ t in Set.Iic δ, ENNReal.ofReal (unitBallInterDensity n q γ t)) =
      ∫⁻ t in Set.Ioc (0 : ℝ) δ, ENNReal.ofReal (unitBallInterDensity n q γ t) := by
  rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr_ae (ae_ne_zero_volume.mono fun t ht0 ↦ ?_)
  by_cases ht_pos : 0 < t
  · by_cases ht_le : t ≤ δ <;> simp [Set.indicator, ht_pos, ht_le]
  · simp [Set.indicator, ht_pos, unitBallInterDensity_apply, lt_of_le_of_ne (not_lt.mp ht_pos) ht0]

private lemma unitBallInter_const_identity {n q γ : ℕ} (hqn : q < n) (hγq : γ < q) :
    (unitBallVolume (q - γ))⁻¹ * bpConst n q γ * sphereArea (n - γ) =
      ((q - γ : ℕ) : ℝ) * fixedSubspaceConst n q γ := by
  have hqg_pos : 0 < q - γ := Nat.sub_pos_of_lt hγq
  have hqg_cast : ((q - γ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqg_pos.ne'
  rw [unitBallVolume_eq_sphereArea_div hqg_pos, bpConst_def, fixedSubspaceConst_def]
  field_simp [hqg_cast, sphereArea_ne_zero hqg_pos, sphereArea_ne_zero (Nat.sub_pos_of_lt hqn),
    sphereArea_ne_zero (by omega : 0 < n - γ), sphereArea_ne_zero (Nat.succ_pos _)]

private lemma unitBallInter_inner_const_identity {n q γ : ℕ} (hqn : q < n) :
    fixedSubspaceConst n q γ * (sphereArea (n + 1) / (sphereArea (q + 1) * sphereArea (n - q))) =
      unitBallInterProb n q γ := by
  rw [fixedSubspaceConst_def, unitBallInterProb_def]
  field_simp [sphereArea_ne_zero (Nat.sub_pos_of_lt hqn), sphereArea_ne_zero (Nat.succ_pos q),
    sphereArea_ne_zero (Nat.succ_pos _)]

private lemma unitBallInterDensity_of_pos_le_one {n q γ : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    unitBallInterDensity n q γ δ = ((q - γ : ℕ) : ℝ) * fixedSubspaceConst n q γ *
        (sphereArea (n + 1) / (sphereArea (q + 1) * sphereArea (n - q))) * δ ^ (q - γ - 1) := by
  rw [unitBallInterDensity_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hδ0)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hδ1 h)]; ring

private lemma unitBallInterDensity_of_one_lt {n q γ : ℕ} {δ : ℝ} (hδ1 : 1 < δ) :
    unitBallInterDensity n q γ δ = ((q - γ : ℕ) : ℝ) * fixedSubspaceConst n q γ *
      ((1 / 2 : ℝ) * δ ^ (q - γ - 1) * incompleteBeta (1 / δ ^ 2)
        (((q + 1 : ℕ) : ℝ) / 2) (((n - q : ℕ) : ℝ) / 2)) := by
  rw [unitBallInterDensity_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith),
    ite_eq_right_iff.mpr (fun h ↦ by linarith)]

private lemma measurable_interLinear_pair_of_le {n q γ : ℕ} (hγn : γ ≤ n)
    (hsum : (n - q + γ) + q = n + γ) : Measurable fun p :
      Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦ Metric.infDist
        (0 : EuclideanSpace ℝ (Fin n)) (AffineGrassmannian.interLinear hγn p.2 p.1 : Set _) :=
  (AffineGrassmannian.continuous_infDist_zero n γ).measurable.comp
    ((AffineGrassmannian.measurable_interLinear (p := n - q + γ) (q := q) hγn hsum).comp
      measurable_swap)

private lemma measurable_interLinear_right_of_le {n q γ : ℕ} (hγn : γ ≤ n)
    (hsum : (n - q + γ) + q = n + γ) (L₀ : Grassmannian n q) : Measurable fun E :
      AffineGrassmannian n (n - q + γ) ↦ Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
        (AffineGrassmannian.interLinear hγn E L₀ : Set _) :=
  (AffineGrassmannian.continuous_infDist_zero n γ).measurable.comp
    ((AffineGrassmannian.measurable_interLinear (p := n - q + γ) (q := q) hγn hsum).comp
      (measurable_id.prodMk measurable_const))

private lemma lintegral_unitBallInterDist_eq {n q γ : ℕ} (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n)
    (hγq : γ < q) {g : ℝ → ℝ≥0∞} (hg : Measurable g) : ∫⁻ p :
      Grassmannian n q × AffineGrassmannian n (n - q + γ), g (Metric.infDist
        (0 : EuclideanSpace ℝ (Fin n)) (AffineGrassmannian.interLinear (by omega : γ ≤ n) p.2 p.1 :
          Set _)) ∂((Grassmannian.probMeasure n q hqn.le).prod
        (AffineGrassmannian.unitBallProbMeasure n (n - q + γ) (by omega))) =
      ∫⁻ δ : ℝ, g δ * ENNReal.ofReal (unitBallInterDensity n q γ δ) ∂volume := by
  have hγn : γ ≤ n := by omega
  have hpn : n - q + γ ≤ n := by omega
  have hpk : n - q + γ < n := by omega
  have hsum : (n - q + γ) + q = n + γ := by omega
  have hc_eq : n - (n - q + γ) = q - γ := by omega
  let f : AffineGrassmannian n γ → ℝ≥0∞ :=
    fun E ↦ g (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
  let H_I : ℝ → ℝ≥0∞ := (Set.Iic (1 : ℝ)).indicator (fun _ ↦ 1)
  have hf_m : Measurable f := hg.comp (AffineGrassmannian.continuous_infDist_zero n γ).measurable
  have hH_I_m : Measurable H_I := measurable_const.indicator measurableSet_Iic
  have hm_pair : Measurable fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
      f (AffineGrassmannian.interLinear hγn p.2 p.1) :=
    hf_m.comp ((AffineGrassmannian.measurable_interLinear (p := n - q + γ) (q := q)
      hγn hsum).comp measurable_swap)
  have hm_pair_H : Measurable fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
      f (AffineGrassmannian.interLinear hγn p.2 p.1) *
        H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (p.2 : Set _)) :=
    hm_pair.mul ((hH_I_m.comp
      (AffineGrassmannian.continuous_infDist_zero n (n - q + γ)).measurable).comp measurable_snd)
  have hinner : ∀ L : Grassmannian n q,
      (∫⁻ E : AffineGrassmannian n (n - q + γ), f (AffineGrassmannian.interLinear hγn E L)
        ∂AffineGrassmannian.unitBallProbMeasure n (n - q + γ) hpk) =
      ENNReal.ofReal (unitBallVolume (q - γ))⁻¹ *
        ∫⁻ E : AffineGrassmannian n (n - q + γ), f (AffineGrassmannian.interLinear hγn E L) *
          H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
        ∂AffineGrassmannian.measure n (n - q + γ) hpn := fun L ↦ by
    rw [AffineGrassmannian.unitBallProbMeasure_def, hc_eq, lintegral_smul_measure,
      ← lintegral_indicator
        (AffineGrassmannian.isClosed_ballHittingSet n (n - q + γ) zero_le_one).measurableSet]
    congr 1; refine lintegral_congr fun E ↦ ?_
    rw [AffineGrassmannian.ballHittingSet_eq_setOf_infDist_le _ _ zero_le_one]
    by_cases hE : Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ≤ 1 <;>
      simp [H_I, Set.indicator]
  have h_prod : (∫⁻ p : Grassmannian n q × AffineGrassmannian n (n - q + γ),
        f (AffineGrassmannian.interLinear hγn p.2 p.1)
        ∂((Grassmannian.probMeasure n q hqn.le).prod
          (AffineGrassmannian.unitBallProbMeasure n (n - q + γ) hpk))) =
      ENNReal.ofReal (unitBallVolume (q - γ))⁻¹ *
        ∫⁻ L : Grassmannian n q, ∫⁻ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn E L) *
            H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
          ∂AffineGrassmannian.measure n (n - q + γ) hpn ∂Grassmannian.probMeasure n q hqn.le := by
    rw [lintegral_prod _ hm_pair.aemeasurable]; simp_rw [hinner]
    exact lintegral_const_mul _ hm_pair_H.lintegral_prod_right'
  have h_gen := theorem_general_lintegral hn hq1 hqn hγq hH_I_m (fun _ ↦ rfl) hf_m
  let ψ : ℝ → ℝ≥0∞ := fun r ↦
    g r * ENNReal.ofReal (r ^ (-((n - q : ℕ) : ℝ))) * jhWeightENNReal n q H_I r
  have hψ_m : Measurable ψ :=
    (hg.mul ((measurable_id.pow_const (-((n - q : ℕ) : ℝ))).ennreal_ofReal)).mul
      (measurable_jhWeightENNReal n q hH_I_m)
  have h_polar := AffineGrassmannian.lintegral_infDist_zero_measure (n := n) (q := γ)
    (by omega : γ < n) hψ_m
  have hc_pos : 0 < (unitBallVolume (q - γ))⁻¹ := inv_pos.mpr (unitBallVolume_pos (q - γ))
  have h_const_val : ENNReal.ofReal (unitBallVolume (q - γ))⁻¹ * ENNReal.ofReal (bpConst n q γ) *
        ENNReal.ofReal (sphereArea (n - γ)) =
      ENNReal.ofReal (((q - γ : ℕ) : ℝ) * fixedSubspaceConst n q γ) := by
    rw [← ENNReal.ofReal_mul hc_pos.le,
      ← ENNReal.ofReal_mul (mul_nonneg hc_pos.le (bpConst_pos hqn hγq).le),
      unitBallInter_const_identity hqn hγq]
  have h_integrand : ∀ r ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (((q - γ : ℕ) : ℝ) * fixedSubspaceConst n q γ) *
        (ψ r * ENNReal.ofReal (r ^ (n - γ - 1))) =
      g r * ENNReal.ofReal (unitBallInterDensity n q γ r) := fun r hr ↦ by
    have hr_pos : 0 < r := hr
    have hpow_eq : r ^ (-((n - q : ℕ) : ℝ)) * r ^ (n - γ - 1) = r ^ (q - γ - 1) := by
      rw [← Real.rpow_natCast r (n - γ - 1), ← Real.rpow_add hr_pos]
      have hcast : (-((n - q : ℕ) : ℝ)) + ((n - γ - 1 : ℕ) : ℝ) = ((q - γ - 1 : ℕ) : ℝ) := by
        rw [← show (n - γ - 1) - (n - q) = q - γ - 1 by omega,
          Nat.cast_sub (by omega : n - q ≤ n - γ - 1)]; ring
      rw [hcast, Real.rpow_natCast]
    have h_jh : jhWeightENNReal n q H_I r = ENNReal.ofReal (jhBallWeight n q 1 r) :=
      jhWeightENNReal_ballIndicator hqn one_pos hr_pos.le
    dsimp only [ψ]; rw [h_jh]
    have h_reassoc : ENNReal.ofReal (((q - γ : ℕ) : ℝ) * fixedSubspaceConst n q γ) *
          (g r * ENNReal.ofReal (r ^ (-((n - q : ℕ) : ℝ))) *
            ENNReal.ofReal (jhBallWeight n q 1 r) * ENNReal.ofReal (r ^ (n - γ - 1))) =
        g r * (ENNReal.ofReal (((q - γ : ℕ) : ℝ) * fixedSubspaceConst n q γ) *
          (ENNReal.ofReal (jhBallWeight n q 1 r) *
            (ENNReal.ofReal (r ^ (-((n - q : ℕ) : ℝ))) * ENNReal.ofReal (r ^ (n - γ - 1))))) := by
      ring
    rw [h_reassoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _), hpow_eq,
      ← ENNReal.ofReal_mul (jhBallWeight_nonneg hqn 1 r), ← ENNReal.ofReal_mul
        (mul_nonneg (Nat.cast_nonneg _) (fixedSubspaceConst_nonneg n q γ))]
    congr 2; rw [unitBallInterDensity_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hr_pos.le)), jhBallWeight_apply]
    split_ifs <;> [ring; ring_nf]
  have hm_r : Measurable fun r : ℝ ↦ ψ r * ENNReal.ofReal (r ^ (n - γ - 1)) :=
    hψ_m.mul ((measurable_id.pow_const _).ennreal_ofReal)
  have hmul_assoc : ENNReal.ofReal (unitBallVolume (q - γ))⁻¹ * (ENNReal.ofReal (bpConst n q γ) *
        (ENNReal.ofReal (sphereArea (n - γ)) *
          ∫⁻ r in Set.Ioi (0 : ℝ), ψ r * ENNReal.ofReal (r ^ (n - γ - 1)))) =
      (ENNReal.ofReal (unitBallVolume (q - γ))⁻¹ * ENNReal.ofReal (bpConst n q γ) *
        ENNReal.ofReal (sphereArea (n - γ))) *
        ∫⁻ r in Set.Ioi (0 : ℝ), ψ r * ENNReal.ofReal (r ^ (n - γ - 1)) := by ring
  change (∫⁻ p, f (AffineGrassmannian.interLinear hγn p.2 p.1)
    ∂((Grassmannian.probMeasure n q hqn.le).prod
      (AffineGrassmannian.unitBallProbMeasure n (n - q + γ) hpk))) = _
  rw [h_prod, h_gen, h_polar, hmul_assoc, h_const_val, ← lintegral_const_mul _ hm_r,
    setLIntegral_congr_fun measurableSet_Ioi h_integrand, lintegral_Ioi_mul_unitBallInterDensity]

private lemma ae_transverse_unitBallProbMeasure {n q γ : ℕ} (hqn : q < n) (hγq : γ < q)
    (L₀ : Grassmannian n q) :
    ∀ᵐ E : AffineGrassmannian n (n - q + γ)
      ∂(AffineGrassmannian.unitBallProbMeasure n (n - q + γ) (by omega)),
      E.toAffineSubspace.direction ⊔ L₀.toSubmodule = ⊤ := by
  have hpn : n - q + γ ≤ n := by omega
  have hpk : n - q + γ < n := by omega
  let μDir : Measure (Grassmannian n (n - q + γ)) :=
    (AffineGrassmannian.unitBallProbMeasure n (n - q + γ) hpk).map
      AffineGrassmannian.directionGrassmannian
  have hm_dir : Measurable (AffineGrassmannian.directionGrassmannian :
      AffineGrassmannian n (n - q + γ) → Grassmannian n (n - q + γ)) :=
    AffineGrassmannian.measurable_directionGrassmannian n (n - q + γ)
  have : IsProbabilityMeasure μDir :=
    (Measure.isProbabilityMeasure_map_iff hm_dir.aemeasurable).mpr inferInstance
  have hinv : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
      μDir.map (Grassmannian.orthAct Q) = μDir := fun Q ↦ by
    have hmQ : Measurable (Grassmannian.orthAct Q :
        Grassmannian n (n - q + γ) → Grassmannian n (n - q + γ)) :=
      ((Grassmannian.continuous_orthAct n (n - q + γ)).comp
        (continuous_const.prodMk continuous_id)).measurable
    have hcomm : Grassmannian.orthAct Q ∘ AffineGrassmannian.directionGrassmannian =
        (AffineGrassmannian.directionGrassmannian :
          AffineGrassmannian n (n - q + γ) → Grassmannian n (n - q + γ)) ∘
        AffineGrassmannian.orthAct Q := funext fun E ↦
      (AffineGrassmannian.directionGrassmannian_orthAct Q E).symm
    dsimp only [μDir]; rw [Measure.map_map hmQ hm_dir, hcomm, ← Measure.map_map hm_dir
      (AffineGrassmannian.measurePreserving_orthAct_unitBallProbMeasure hpk Q).measurable,
      (AffineGrassmannian.measurePreserving_orthAct_unitBallProbMeasure hpk Q).map_eq]
  have hae_G : ∀ᵐ M : Grassmannian n (n - q + γ) ∂μDir, L₀.toSubmodule ⊔ M.toSubmodule = ⊤ := by
    rw [Grassmannian.eq_probMeasure_of_orthInvariant hpn μDir hinv]
    exact Grassmannian.ae_transverse_probMeasure hqn.le hpn (by omega : n ≤ q + (n - q + γ)) L₀
  have hm_set : MeasurableSet
      {M : Grassmannian n (n - q + γ) | ¬ (L₀.toSubmodule ⊔ M.toSubmodule = ⊤)} :=
    ((Grassmannian.isOpen_transverse n q (n - q + γ) (by omega)).preimage
      (continuous_const.prodMk continuous_id)).measurableSet.compl
  have hpre : {E : AffineGrassmannian n (n - q + γ) |
        ¬ (E.toAffineSubspace.direction ⊔ L₀.toSubmodule = ⊤)} =
      AffineGrassmannian.directionGrassmannian ⁻¹'
        {M : Grassmannian n (n - q + γ) | ¬ (L₀.toSubmodule ⊔ M.toSubmodule = ⊤)} := by
    ext E; simp only [Set.mem_ofPred_eq, Set.mem_preimage,
      AffineGrassmannian.toSubmodule_directionGrassmannian, sup_comm]
  rw [ae_iff, hpre, ← Measure.map_apply hm_dir hm_set]; exact ae_iff.mp hae_G

end Helpers
section Theorem51

/-- **Theorem 5.1 (`\label{thm:Application}`, `EmilMarkusChristoph.tex:567–599`) — CDF Form**:
for $n \ge 2$, $1 \le q < n$, $0 \le \gamma < q$, and $\delta \ge 0$,
$\mathbb{P}[d(o, E \cap L) \le \delta] = \int_0^\delta f_{n,q,\gamma}(t)\,dt$. -/
theorem unitBallInterDist_cdf {n q γ : ℕ} (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n)
    (hγq : γ < q) {δ : ℝ} (_hδ : 0 ≤ δ) : ((Grassmannian.probMeasure n q hqn.le).prod
        (AffineGrassmannian.unitBallProbMeasure n (n - q + γ) (by omega)))
      {p : Grassmannian n q × AffineGrassmannian n (n - q + γ) |
        Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
          (AffineGrassmannian.interLinear (by omega : γ ≤ n) p.2 p.1 : Set _) ≤ δ} =
      ∫⁻ t in Set.Ioc (0 : ℝ) δ, ENNReal.ofReal (unitBallInterDensity n q γ t) := by
  have hγn : γ ≤ n := by omega
  let d : Grassmannian n q × AffineGrassmannian n (n - q + γ) → ℝ := fun p ↦
    Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
      (AffineGrassmannian.interLinear hγn p.2 p.1 : Set _)
  change ((Grassmannian.probMeasure n q hqn.le).prod
      (AffineGrassmannian.unitBallProbMeasure n (n - q + γ) (by omega))) (d ⁻¹' Set.Iic δ) = _
  rw [← lintegral_indicator_one ((measurable_interLinear_pair_of_le hγn (by omega))
      measurableSet_Iic)]
  change (∫⁻ p, (d ⁻¹' Set.Iic δ).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂_) = _
  rw [indicator_preimage_one d (Set.Iic δ), lintegral_unitBallInterDist_eq hn hq1 hqn hγq
    (measurable_const.indicator measurableSet_Iic), ← setLIntegral_Iic_unitBallInterDensity δ,
    ← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : t ∈ Set.Iic δ <;> simp [Set.indicator, ht]

/-- **Theorem 5.1 (`\label{thm:Application}`, `EmilMarkusChristoph.tex:567–599`) — Pushforward
Measure Form**: the law of $d(o, E \cap L)$ under $\nu_q \otimes \mu_{\mathrm{ball}}$ equals
`volume.withDensity (fun δ ↦ ENNReal.ofReal (unitBallInterDensity n q γ δ))`. -/
theorem unitBallInterDist_map_eq_withDensity {n q γ : ℕ}
    (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q) :
    ((Grassmannian.probMeasure n q hqn.le).prod
        (AffineGrassmannian.unitBallProbMeasure n (n - q + γ) (by omega))).map
      (fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
        Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
          (AffineGrassmannian.interLinear (by omega : γ ≤ n) p.2 p.1 : Set _)) =
      volume.withDensity (fun δ : ℝ ↦ ENNReal.ofReal (unitBallInterDensity n q γ δ)) := by
  have hγn : γ ≤ n := by omega
  let d : Grassmannian n q × AffineGrassmannian n (n - q + γ) → ℝ := fun p ↦
    Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
      (AffineGrassmannian.interLinear hγn p.2 p.1 : Set _)
  have hd_m := measurable_interLinear_pair_of_le (n := n) (q := q) (γ := γ) hγn (by omega)
  ext s hs; rw [Measure.map_apply hd_m hs, ← lintegral_indicator_one (hd_m hs)]
  change (∫⁻ p, (d ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂_) = _
  rw [indicator_preimage_one d s, lintegral_unitBallInterDist_eq hn hq1 hqn hγq
    (measurable_const.indicator hs), withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun δ ↦ ?_; by_cases hδ : δ ∈ s <;> simp [Set.indicator, hδ]

/-- The density $f_{n,q,\gamma}$ integrates to $1$ over $\mathbb{R}$. -/
theorem unitBallInterDensity_isProbabilityDensity {n q γ : ℕ}
    (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q) :
    ∫⁻ δ : ℝ, ENNReal.ofReal (unitBallInterDensity n q γ δ) ∂volume = 1 := by
  have huniv := congrArg (fun μ : Measure ℝ ↦ μ Set.univ)
    (unitBallInterDist_map_eq_withDensity hn hq1 hqn hγq)
  rw [Measure.map_apply (measurable_interLinear_pair_of_le (n := n) (q := q) (γ := γ)
      (by omega) (by omega)) MeasurableSet.univ,
    Set.preimage_univ, measure_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    at huniv
  exact huniv.symm

/-- Almost surely under $\nu_q \otimes \mu_{\mathrm{ball}}$, $d(o, E \cap L) > 0$. -/
theorem ae_pos_unitBallInterDist {n q γ : ℕ}
    (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q) :
    ∀ᵐ p : Grassmannian n q × AffineGrassmannian n (n - q + γ)
      ∂((Grassmannian.probMeasure n q hqn.le).prod
        (AffineGrassmannian.unitBallProbMeasure n (n - q + γ) (by omega))),
      0 < Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
        (AffineGrassmannian.interLinear (by omega : γ ≤ n) p.2 p.1 : Set _) := by
  have hcdf := unitBallInterDist_cdf hn hq1 hqn hγq le_rfl
  rw [Set.Ioc_self, Measure.restrict_empty, lintegral_zero_measure] at hcdf
  rw [ae_iff]; convert hcdf using 2; ext p; simp [le_antisymm_iff]

end Theorem51
section Remarks

/-- Continuity of the piecewise density $f_{n,q,\gamma}$ at $\delta = 1$
(`EmilMarkusChristoph.tex:602`). -/
theorem continuousAt_unitBallInterDensity_one {n q γ : ℕ} (hqn : q < n) :
    ContinuousAt (unitBallInterDensity n q γ) 1 := by
  have ha_pos : 0 < ((q + 1 : ℕ) : ℝ) / 2 := by positivity
  have hb_pos : 0 < ((n - q : ℕ) : ℝ) / 2 :=
    div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hqn)) two_pos
  let g : ℝ → ℝ := fun δ ↦ ((q - γ : ℕ) : ℝ) * fixedSubspaceConst n q γ * ((1 / 2 : ℝ) *
    δ ^ (q - γ - 1) * incompleteBeta (1 / δ ^ 2) (((q + 1 : ℕ) : ℝ) / 2) (((n - q : ℕ) : ℝ) / 2))
  have hg_cont : ContinuousAt g 1 :=
    continuousAt_const.mul ((continuousAt_const.mul ((continuous_pow _).continuousAt)).mul
      ((continuous_incompleteBeta ha_pos hb_pos).continuousAt.comp
        (continuousAt_const.div ((continuous_pow 2).continuousAt) (by norm_num))))
  refine hg_cont.congr ?_; filter_upwards [Ioi_mem_nhds zero_lt_one] with δ hδ
  have hδ0 : 0 < δ := hδ
  rw [unitBallInterDensity_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hδ0.le))]
  split_ifs with hδ1
  · have h1le : 1 ≤ 1 / δ ^ 2 := (one_le_div (sq_pos_of_pos hδ0)).mpr (by nlinarith)
    have hbeta1 := incompleteBeta_eq_beta_of_one_le ha_pos hb_pos h1le
    have hhalf : (1 / 2 : ℝ) * beta (((q + 1 : ℕ) : ℝ) / 2) (((n - q : ℕ) : ℝ) / 2) =
        sphereArea (n + 1) / (sphereArea (q + 1) * sphereArea (n - q)) := by
      rw [beta_half_natCast (Nat.succ_pos q) (Nat.sub_pos_of_lt hqn),
        show (q + 1) + (n - q) = n + 1 by omega]; ring
    dsimp only [g]; rw [hbeta1, show (1 / 2 : ℝ) * δ ^ (q - γ - 1) *
        beta (((q + 1 : ℕ) : ℝ) / 2) (((n - q : ℕ) : ℝ) / 2) =
        ((1 / 2 : ℝ) * beta (((q + 1 : ℕ) : ℝ) / 2) (((n - q : ℕ) : ℝ) / 2)) *
          δ ^ (q - γ - 1) by ring, hhalf]
  · rfl

/-- **Fixed-Subspace Remark (`EmilMarkusChristoph.tex:602`)**: for any deterministic linear
subspace $L_0 \in G(n, q)$, the law of $d(o, E \cap L_0)$ under
$E \sim \kappa_{q-\gamma}^{-1} \mu_{n-q+\gamma}\vert_{[B^n]_{n-q+\gamma}}$ coincides with the
random-$L$ law `volume.withDensity (ENNReal.ofReal ∘ unitBallInterDensity n q γ)`. -/
theorem unitBallInterDist_map_fixedSubspace_eq_withDensity {n q γ : ℕ}
    (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q) (L₀ : Grassmannian n q) :
    (AffineGrassmannian.unitBallProbMeasure n (n - q + γ) (by omega)).map
      (fun E : AffineGrassmannian n (n - q + γ) ↦ Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
          (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L₀ : Set _)) =
      volume.withDensity (fun δ : ℝ ↦ ENNReal.ofReal (unitBallInterDensity n q γ δ)) := by
  have hγn : γ ≤ n := by omega
  have hpk : n - q + γ < n := by omega
  have hsum : (n - q + γ) + q = n + γ := by omega
  let μBall := AffineGrassmannian.unitBallProbMeasure n (n - q + γ) hpk
  rw [← unitBallInterDist_map_eq_withDensity hn hq1 hqn hγq]; ext s hs
  let dL : Grassmannian n q → AffineGrassmannian n (n - q + γ) → ℝ := fun L E ↦
    Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (AffineGrassmannian.interLinear hγn E L : Set _)
  have hm_L : ∀ L : Grassmannian n q, Measurable (dL L) :=
    measurable_interLinear_right_of_le hγn hsum
  let dPair : Grassmannian n q × AffineGrassmannian n (n - q + γ) → ℝ := fun p ↦ dL p.1 p.2
  have hm_pair : Measurable dPair := measurable_interLinear_pair_of_le hγn hsum
  let Φ : Grassmannian n q → ℝ≥0∞ := fun L ↦ μBall.map (dL L) s
  have hΦ_const : ∀ L : Grassmannian n q, Φ L = Φ L₀ := fun L ↦ by
    obtain ⟨g₀, rfl⟩ := Grassmannian.exists_rotAct_eq hn L₀ L; dsimp only [Φ]
    rw [Measure.map_apply (hm_L _) hs, Measure.map_apply (hm_L L₀) hs,
      ← lintegral_indicator_one ((hm_L _) hs), ← lintegral_indicator_one ((hm_L L₀) hs)]
    change (∫⁻ E, (dL (Grassmannian.rotAct g₀ L₀) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) E
      ∂μBall) = ∫⁻ E, (dL L₀ ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) E ∂μBall
    rw [indicator_preimage_one (dL (Grassmannian.rotAct g₀ L₀)) s,
      indicator_preimage_one (dL L₀) s]
    have hmp := AffineGrassmannian.measurePreserving_rotAct_unitBallProbMeasure hpk g₀
    conv_lhs =>
      rw [show μBall = AffineGrassmannian.unitBallProbMeasure n (n - q + γ) hpk from rfl,
        ← hmp.map_eq, lintegral_map (f := fun E ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (dL (Grassmannian.rotAct g₀ L₀) E))
          ((measurable_const.indicator hs).comp (hm_L _)) hmp.measurable]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_transverse_unitBallProbMeasure hqn hγq L₀] with E hE
    dsimp only [dL]
    rw [← AffineGrassmannian.rotAct_interLinear_of_sup_eq_top hγn hsum g₀ hE,
      AffineGrassmannian.infDist_zero_rotAct]
  change Φ L₀ = ((Grassmannian.probMeasure n q hqn.le).prod μBall).map dPair s
  rw [Measure.map_apply hm_pair hs, Measure.prod_apply (hm_pair hs)]
  simp_rw [show ∀ L : Grassmannian n q, μBall (Prod.mk L ⁻¹' (dPair ⁻¹' s)) = Φ L from
    fun L ↦ by dsimp only [Φ, dPair]; rw [Measure.map_apply (hm_L L) hs]; rfl, hΦ_const]
  rw [lintegral_const, IsProbabilityMeasure.measure_univ, mul_one]

end Remarks
section Corollary52

private lemma integrable_rpow_withDensity_iff {n q γ : ℕ} (hqn : q < n) (hγq : γ < q) (α : ℝ) :
    Integrable (fun δ : ℝ ↦ δ ^ α)
      (volume.withDensity (fun δ : ℝ ↦ ENNReal.ofReal (unitBallInterDensity n q γ δ))) ↔
      α ∈ Set.Ioo ((γ : ℝ) - q) ((γ : ℝ) + 1) := by
  let w : ℝ → ℝ≥0∞ := fun δ ↦ ENNReal.ofReal (unitBallInterDensity n q γ δ)
  let F : ℝ → ℝ := fun δ ↦ δ ^ α * unitBallInterDensity n q γ δ
  let a : ℝ := ((q + 1 : ℕ) : ℝ) / 2
  let b : ℝ := ((n - q : ℕ) : ℝ) / 2
  have hF_m : Measurable F :=
    (measurable_id.pow_const α).mul (measurable_unitBallInterDensity hqn γ)
  have hF_nn : ∀ δ ∈ Set.Ioi (0 : ℝ), 0 ≤ F δ := fun δ hδ ↦
    mul_nonneg (Real.rpow_nonneg hδ.le _) (unitBallInterDensity_nonneg hqn γ δ)
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hqn)) two_pos
  have hcast : ((q - γ - 1 : ℕ) : ℝ) = (q : ℝ) - γ - 1 := by
    rw [Nat.cast_sub (Nat.sub_pos_of_lt hγq), Nat.cast_sub hγq.le, Nat.cast_one]
  let c₁ : ℝ := ((q - γ : ℕ) : ℝ) * fixedSubspaceConst n q γ *
    (sphereArea (n + 1) / (sphereArea (q + 1) * sphereArea (n - q)))
  let c₂ : ℝ := ((q - γ : ℕ) : ℝ) * fixedSubspaceConst n q γ * (1 / 2 : ℝ)
  have hc₁_pos : 0 < c₁ :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hγq)) (fixedSubspaceConst_pos hqn))
      (div_pos (sphereArea_pos (Nat.succ_pos n))
        (mul_pos (sphereArea_pos (Nat.succ_pos q)) (sphereArea_pos (Nat.sub_pos_of_lt hqn))))
  have hc₂_pos : 0 < c₂ :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hγq)) (fixedSubspaceConst_pos hqn))
      (by norm_num)
  have h_Ioc01 : IntegrableOn F (Set.Ioc 0 1) volume ↔ (γ : ℝ) - q < α := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have hcongr : EqOn F (fun δ : ℝ ↦ c₁ * δ ^ (α + ((q - γ : ℝ) - 1))) (Set.Ioo 0 1) :=
      fun δ hδ ↦ by
        dsimp only [F, c₁]
        rw [unitBallInterDensity_of_pos_le_one hδ.1.le hδ.2.le, ← Real.rpow_natCast δ (q - γ - 1),
          hcast, mul_comm c₁, ← mul_assoc, ← Real.rpow_add hδ.1, mul_comm]
    have h_cmul : IntegrableOn (fun δ : ℝ ↦ c₁ * δ ^ (α + ((q - γ : ℝ) - 1))) (Set.Ioo 0 1) ↔
        IntegrableOn (fun δ : ℝ ↦ δ ^ (α + ((q - γ : ℝ) - 1))) (Set.Ioo 0 1) :=
      ⟨fun h ↦ (h.const_mul c₁⁻¹).congr (ae_restrict_of_forall_mem measurableSet_Ioo
        fun δ _ ↦ by simp [hc₁_pos.ne']), fun h ↦ h.const_mul c₁⟩
    rw [integrableOn_congr_fun hcongr measurableSet_Ioo, h_cmul,
      intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    constructor <;> intro h <;> linarith
  have h_Ioc12 : IntegrableOn F (Set.Ioc 1 2) volume := by
    let g₁₂ : ℝ → ℝ := fun δ ↦ c₂ * δ ^ (α + ((q - γ : ℝ) - 1)) * incompleteBeta (1 / δ ^ 2) a b
    have hg_cont : ContinuousOn g₁₂ (Set.Icc 1 2) :=
      (continuousOn_const.mul (continuousOn_id.rpow_const fun δ hδ ↦ by
        left; have hle : (1 : ℝ) ≤ δ := hδ.1; dsimp; linarith)).mul
        ((continuous_incompleteBeta ha_pos hb_pos).comp_continuousOn
          (continuousOn_const.div (continuousOn_pow 2) fun δ hδ ↦
            pow_ne_zero 2 (by linarith [hδ.1])))
    have hcongr : EqOn F g₁₂ (Set.Ioo 1 2) := fun δ hδ ↦ by
      have hδ0 : 0 < δ := by linarith [hδ.1]
      dsimp only [F, g₁₂, c₂, a, b]
      rw [unitBallInterDensity_of_one_lt hδ.1, ← Real.rpow_natCast δ (q - γ - 1), hcast]
      have : δ ^ α * (((q - γ : ℕ) : ℝ) * fixedSubspaceConst n q γ * ((1 / 2 : ℝ) *
          δ ^ ((q : ℝ) - γ - 1) * incompleteBeta (1 / δ ^ 2) (((q + 1 : ℕ) : ℝ) / 2)
          (((n - q : ℕ) : ℝ) / 2))) = c₂ * (δ ^ α * δ ^ ((q : ℝ) - γ - 1)) *
          incompleteBeta (1 / δ ^ 2) (((q + 1 : ℕ) : ℝ) / 2) (((n - q : ℕ) : ℝ) / 2) := by
        dsimp only [c₂]; ring
      rw [this, ← Real.rpow_add hδ0]
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact ((hg_cont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self).congr_fun
      hcongr.symm measurableSet_Ioo
  have h_Ioi2 : IntegrableOn F (Set.Ioi 2) volume ↔ α < (γ : ℝ) + 1 := by
    let C₁ : ℝ := c₂ * min 1 ((1 / 2 : ℝ) ^ (b - 1)) / a
    let C₂ : ℝ := c₂ * max 1 ((1 / 2 : ℝ) ^ (b - 1)) / a
    have hC₁_pos : 0 < C₁ := div_pos (mul_pos hc₂_pos
      (lt_min one_pos (Real.rpow_pos_of_pos (by norm_num) _))) ha_pos
    have hC₂_pos : 0 < C₂ := div_pos (mul_pos hc₂_pos
      (lt_of_lt_of_le one_pos (le_max_left _ _))) ha_pos
    have hbounds : ∀ δ ∈ Set.Ioi (2 : ℝ),
        C₁ * δ ^ (α - (γ : ℝ) - 2) ≤ F δ ∧ F δ ≤ C₂ * δ ^ (α - (γ : ℝ) - 2) := fun δ hδ ↦ by
      have hδ2 : 2 < δ := hδ
      have hδ0 : 0 < δ := by linarith
      have hx : 1 / δ ^ 2 ∈ Set.Icc (0 : ℝ) (1 / 2) :=
        ⟨by positivity, (div_le_div_iff₀ (sq_pos_of_pos hδ0) two_pos).mpr (by nlinarith)⟩
      have hlo := (min_one_half_rpow_mul_le_incompleteBeta ha_pos hb_pos hx).2
      have hhi := (incompleteBeta_le_max_one_half_rpow_mul ha_pos hb_pos hx).2
      have hpow_tot : δ ^ α * δ ^ (q - γ - 1) * (1 / δ ^ 2) ^ a = δ ^ (α - (γ : ℝ) - 2) := by
        have hpow_beta : (1 / δ ^ 2) ^ a = δ ^ (-((q : ℝ) + 1)) := by
          rw [one_div, ← Real.rpow_natCast δ 2, ← Real.rpow_neg hδ0.le, ← Real.rpow_mul hδ0.le]
          congr 1; dsimp only [a]; push_cast; ring
        rw [hpow_beta, ← Real.rpow_natCast δ (q - γ - 1), hcast, ← Real.rpow_add hδ0,
          ← Real.rpow_add hδ0]; congr 1; ring
      have hF_eq : F δ = c₂ * δ ^ α * δ ^ (q - γ - 1) * incompleteBeta (1 / δ ^ 2) a b := by
        dsimp only [F, c₂, a, b]; rw [unitBallInterDensity_of_one_lt (by linarith)]; ring
      rw [hF_eq]
      have hfac_nn : 0 ≤ c₂ * δ ^ α * δ ^ (q - γ - 1) :=
        mul_nonneg (mul_nonneg hc₂_pos.le (Real.rpow_nonneg hδ0.le _)) (pow_nonneg hδ0.le _)
      refine ⟨(mul_le_mul_of_nonneg_left hlo hfac_nn).trans_eq' ?_,
        (mul_le_mul_of_nonneg_left hhi hfac_nn).trans_eq ?_⟩
      · rw [← hpow_tot]; dsimp only [C₁]; ring
      · rw [← hpow_tot]; dsimp only [C₂]; ring
    have h_iff_rpow : IntegrableOn F (Set.Ioi 2) volume ↔
        IntegrableOn (fun δ : ℝ ↦ δ ^ (α - (γ : ℝ) - 2)) (Set.Ioi 2) volume := by
      refine ⟨fun hF_int ↦ ?_, fun hrpow_int ↦ ?_⟩
      · refine (hF_int.const_mul C₁⁻¹).mono' (measurable_id.pow_const _).aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Ioi fun δ hδ ↦ ?_)
        have hδ0 : 0 < δ := by linarith [mem_Ioi.mp hδ]
        have hle : δ ^ (α - (γ : ℝ) - 2) ≤ C₁⁻¹ * F δ :=
          (le_inv_mul_iff₀ hC₁_pos).mpr (by simpa [mul_comm] using (hbounds δ hδ).1)
        simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hδ0.le _),
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hC₁_pos.le) (hF_nn δ hδ0))] using hle
      · refine (hrpow_int.const_mul C₂).mono' hF_m.aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Ioi fun δ hδ ↦ ?_)
        have hδ0 : 0 < δ := by linarith [mem_Ioi.mp hδ]
        simpa [Real.norm_eq_abs, abs_of_nonneg (hF_nn δ hδ0),
          abs_of_nonneg (mul_nonneg hC₂_pos.le (Real.rpow_nonneg hδ0.le _))] using (hbounds δ hδ).2
    rw [h_iff_rpow, integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 2)]
    constructor <;> intro h <;> linarith
  have hw_m : Measurable w := ENNReal.measurable_ofReal.comp (measurable_unitBallInterDensity hqn γ)
  have h_enorm_eq :
      (∫⁻ δ : ℝ, ‖δ ^ α‖ₑ ∂(volume.withDensity w)) = ∫⁻ δ in Set.Ioi (0 : ℝ), ‖F δ‖ₑ ∂volume := by
    rw [lintegral_withDensity_eq_lintegral_mul volume hw_m (by fun_prop),
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr_ae (ae_ne_zero_volume.mono fun δ hδ0 ↦ ?_)
    by_cases hδ_pos : 0 < δ
    · have hpow_nn : 0 ≤ δ ^ α := Real.rpow_nonneg hδ_pos.le α
      simp only [Pi.mul_apply, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hpow_nn,
        abs_of_nonneg (hF_nn δ hδ_pos), Set.indicator_of_mem (mem_Ioi.mpr hδ_pos), w, F]
      rw [mul_comm, ← ENNReal.ofReal_mul hpow_nn]
    · simp [Set.indicator, hδ_pos, w, unitBallInterDensity_apply,
        lt_of_le_of_ne (not_lt.mp hδ_pos) hδ0]
  have h_int_iff :
      Integrable (fun δ : ℝ ↦ δ ^ α) (volume.withDensity w) ↔ IntegrableOn F (Set.Ioi 0) volume :=
    ⟨fun h ↦ ⟨hF_m.aestronglyMeasurable, by simpa only [HasFiniteIntegral, ← h_enorm_eq] using h.2⟩,
     fun h ↦ ⟨(measurable_id.pow_const α).aestronglyMeasurable,
       by simpa only [HasFiniteIntegral, h_enorm_eq] using h.2⟩⟩
  rw [h_int_iff, (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union,
    (Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤
      2)).symm, integrableOn_union, h_Ioc01, h_Ioi2]
  simp only [h_Ioc12, true_and, Set.mem_Ioo]

/-- **Corollary 5.2 (`EmilMarkusChristoph.tex:606–611`)**:
for $n \ge 2$, $1 \le q < n$, $0 \le \gamma < q$, and $\alpha \in \mathbb{R}$,
$\mathbb{E}[d(o, E \cap L)^\alpha] < \infty$ if and only if
$\alpha \in (\gamma - q, \gamma + 1)$. -/
theorem integrable_rpow_unitBallInterDist_iff {n q γ : ℕ}
    (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q) (α : ℝ) : Integrable
      (fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
        Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
          (AffineGrassmannian.interLinear (by omega : γ ≤ n) p.2 p.1 : Set _) ^ α)
      ((Grassmannian.probMeasure n q hqn.le).prod
        (AffineGrassmannian.unitBallProbMeasure n (n - q + γ) (by omega))) ↔
      α ∈ Set.Ioo ((γ : ℝ) - q) ((γ : ℝ) + 1) := by
  have hd_m := measurable_interLinear_pair_of_le (n := n) (q := q) (γ := γ) (by omega) (by omega)
  have hpush := integrable_map_measure (g := fun δ : ℝ ↦ δ ^ α)
    (μ := (Grassmannian.probMeasure n q hqn.le).prod
      (AffineGrassmannian.unitBallProbMeasure n (n - q + γ) (by omega)))
    ((measurable_id.pow_const α).aestronglyMeasurable) hd_m.aemeasurable
  rw [unitBallInterDist_map_eq_withDensity hn hq1 hqn hγq,
    integrable_rpow_withDensity_iff hqn hγq α] at hpush
  exact hpush.symm

/-- **Corollary 5.2 (Deterministic-$L_0$ Form)**:
for any fixed $L_0 \in G(n, q)$, $\mathbb{E}[d(o, E \cap L_0)^\alpha] < \infty$ if and only if
$\alpha \in (\gamma - q, \gamma + 1)$. -/
theorem integrable_rpow_unitBallInterDist_fixedSubspace_iff {n q γ : ℕ}
    (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q) (L₀ : Grassmannian n q) (α : ℝ) :
    Integrable (fun E : AffineGrassmannian n (n - q + γ) ↦
        Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
          (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L₀ : Set _) ^ α)
      (AffineGrassmannian.unitBallProbMeasure n (n - q + γ) (by omega)) ↔
      α ∈ Set.Ioo ((γ : ℝ) - q) ((γ : ℝ) + 1) := by
  have hγn : γ ≤ n := by omega
  have hd₀_m := measurable_interLinear_right_of_le (n := n) (q := q) (γ := γ) hγn (by omega) L₀
  have hpush := integrable_map_measure (g := fun δ : ℝ ↦ δ ^ α)
    (μ := AffineGrassmannian.unitBallProbMeasure n (n - q + γ) (by omega))
    ((measurable_id.pow_const α).aestronglyMeasurable) hd₀_m.aemeasurable
  rw [unitBallInterDist_map_fixedSubspace_eq_withDensity hn hq1 hqn hγq L₀,
    integrable_rpow_withDensity_iff hqn hγq α] at hpush
  exact hpush.symm

/-- **Corollary 5.2 (Infinite First Moment for $\gamma = 0$)**:
when $\gamma = 0$, the random variable $d(o, E \cap L)$ has infinite expectation. -/
theorem unitBallInterDist_expectation_top_of_gamma_zero {n q : ℕ}
    (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) :
    ∫⁻ p : Grassmannian n q × AffineGrassmannian n (n - q + 0),
      ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
        (AffineGrassmannian.interLinear (by omega : 0 ≤ n) p.2 p.1 : Set _))
      ∂((Grassmannian.probMeasure n q hqn.le).prod
        (AffineGrassmannian.unitBallProbMeasure n (n - q + 0) (by omega))) = ⊤ := by
  have hnot : ¬ Integrable (fun p : Grassmannian n q × AffineGrassmannian n (n - q + 0) ↦
        Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
          (AffineGrassmannian.interLinear (by omega : 0 ≤ n) p.2 p.1 : Set _) ^ (1 : ℝ))
      ((Grassmannian.probMeasure n q hqn.le).prod
        (AffineGrassmannian.unitBallProbMeasure n (n - q + 0) (by omega))) := by
    rw [integrable_rpow_unitBallInterDist_iff hn hq1 hqn hq1 (1 : ℝ)]; simp
  have hm := measurable_interLinear_pair_of_le (n := n) (q := q) (γ := 0) (by omega) (by omega)
  by_contra hlt
  have hlt' : (∫⁻ p : Grassmannian n q × AffineGrassmannian n (n - q + 0),
      ‖Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
        (AffineGrassmannian.interLinear (by omega : 0 ≤ n) p.2 p.1 : Set _) ^ (1 : ℝ)‖ₑ
      ∂((Grassmannian.probMeasure n q hqn.le).prod
        (AffineGrassmannian.unitBallProbMeasure n (n - q + 0) (by omega)))) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun p ↦ ?_) (lt_top_iff_ne_top.mpr hlt)
    rw [Real.rpow_one, Real.eNorm_eq_ofReal_abs, abs_of_nonneg Metric.infDist_nonneg]
  exact hnot ⟨(hm.pow_const 1).aestronglyMeasurable, hlt'⟩

end Corollary52
section Corollary53AndBridge
private lemma unitBallInterProb_integral_aux {n q γ : ℕ} (hqn : q < n) (hγq : γ < q) :
    (∫ δ in (0 : ℝ)..1, unitBallInterDensity n q γ δ) = unitBallInterProb n q γ := by
  have hcongr : EqOn (unitBallInterDensity n q γ)
      (fun δ : ℝ ↦ ((q - γ : ℕ) : ℝ) * unitBallInterProb n q γ * δ ^ (q - γ - 1))
      (Set.uIcc 0 1) := fun δ hδ ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hδ
    rw [unitBallInterDensity_of_pos_le_one hδ.1 hδ.2,
      mul_assoc ((q - γ : ℕ) : ℝ) (fixedSubspaceConst n q γ) _,
      unitBallInter_inner_const_identity hqn]
  have hcast : ((q - γ - 1 : ℕ) : ℝ) + 1 = ((q - γ : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.sub_pos_of_lt hγq), Nat.cast_one]; ring
  have hqg_pos : (0 : ℝ) < ((q - γ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hγq)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_pow,
    one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, hcast]
  field_simp [hqg_pos.ne']

private lemma setLIntegral_Ioc_zero_one_unitBallInterDensity {n q γ : ℕ}
    (hqn : q < n) (hγq : γ < q) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (unitBallInterDensity n q γ t)) =
      ENNReal.ofReal (unitBallInterProb n q γ) := by
  have hint : IntervalIntegrable (unitBallInterDensity n q γ) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (ContinuousOn.congr (f := fun t : ℝ ↦
          ((q - γ : ℕ) : ℝ) * unitBallInterProb n q γ * t ^ (q - γ - 1))
        (continuous_const.mul (continuous_pow (q - γ - 1))).continuousOn fun t ht ↦ ?_)
    rw [unitBallInterDensity_of_pos_le_one ht.1 ht.2,
      mul_assoc ((q - γ : ℕ) : ℝ) (fixedSubspaceConst n q γ) _,
      unitBallInter_inner_const_identity hqn]
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦ unitBallInterDensity_nonneg hqn γ t),
    ← intervalIntegral.integral_of_le zero_le_one, unitBallInterProb_integral_aux hqn hγq]

private lemma nonempty_inter_closedBall_iff_infDist_le {n γ : ℕ} (E : AffineGrassmannian n γ) :
    ((E : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 1).Nonempty ↔
      Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ≤ 1 := by
  simpa [AffineGrassmannian.ballHittingSet_def] using congrArg (E ∈ ·)
    (AffineGrassmannian.ballHittingSet_eq_setOf_infDist_le n γ zero_le_one)

/-- **Corollary 5.3 (`EmilMarkusChristoph.tex:621–626`)**:
for $n \ge 2$, $1 \le q < n$, and $0 \le \gamma < q$,
$\mathbb{P}[E \cap L \cap B^n \neq \emptyset] = p_{n,q,\gamma}$. -/
theorem unitBallInter_hittingProb {n q γ : ℕ} (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n)
    (hγq : γ < q) : ((Grassmannian.probMeasure n q hqn.le).prod
        (AffineGrassmannian.unitBallProbMeasure n (n - q + γ) (by omega)))
      {p : Grassmannian n q × AffineGrassmannian n (n - q + γ) |
        ((AffineGrassmannian.interLinear (by omega : γ ≤ n) p.2 p.1 :
          Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 1).Nonempty} =
      ENNReal.ofReal (unitBallInterProb n q γ) := by
  simp_rw [nonempty_inter_closedBall_iff_infDist_le]
  rw [unitBallInterDist_cdf hn hq1 hqn hγq zero_le_one,
    setLIntegral_Ioc_zero_one_unitBallInterDensity hqn hγq]

/-- **Corollary 5.3 (Deterministic-$L_0$ Form)**:
for any fixed $L_0 \in G(n, q)$, $\mathbb{P}[E \cap L_0 \cap B^n \neq \emptyset] =
p_{n,q,\gamma}$. -/
theorem unitBallInter_hittingProb_fixedSubspace {n q γ : ℕ}
    (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q) (L₀ : Grassmannian n q) :
    (AffineGrassmannian.unitBallProbMeasure n (n - q + γ) (by omega))
      {E : AffineGrassmannian n (n - q + γ) |
        ((AffineGrassmannian.interLinear (by omega : γ ≤ n) E L₀ :
          Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 1).Nonempty} =
      ENNReal.ofReal (unitBallInterProb n q γ) := by
  have hγn : γ ≤ n := by omega
  have hd_m := measurable_interLinear_right_of_le (n := n) (q := q) (γ := γ) hγn (by omega) L₀
  have hset : {E : AffineGrassmannian n (n - q + γ) | ((AffineGrassmannian.interLinear hγn E L₀ :
          Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 1).Nonempty} =
      (fun E : AffineGrassmannian n (n - q + γ) ↦ Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
          (AffineGrassmannian.interLinear hγn E L₀ : Set _)) ⁻¹' Set.Iic 1 := by
    ext E; exact nonempty_inter_closedBall_iff_infDist_le (AffineGrassmannian.interLinear hγn E L₀)
  rw [hset, ← Measure.map_apply hd_m measurableSet_Iic,
    unitBallInterDist_map_fixedSubspace_eq_withDensity hn hq1 hqn hγq L₀,
    withDensity_apply _ measurableSet_Iic, setLIntegral_Iic_unitBallInterDensity 1,
    setLIntegral_Ioc_zero_one_unitBallInterDensity hqn hγq]

/-- Bridge to `ClosedFormsAndAsymptotics.lean`: `unitBallInterDensity` agrees pointwise with
`rawUnitBallDensity` for all `(n, q, γ, δ)`. -/
theorem unitBallInterDensity_eq_rawUnitBallDensity (n q γ : ℕ) (δ : ℝ) :
    unitBallInterDensity n q γ δ = rawUnitBallDensity n q γ δ := by
  rw [unitBallInterDensity_apply, rawUnitBallDensity_def, fixedSubspaceConst_def]
  split_ifs <;> ring

/-- Integral of `unitBallInterDensity n q γ` over `[0, 1]` equals `unitBallInterProb n q γ`. -/
theorem unitBallInterProb_eq_integral_unitBallInterDensity {n q γ : ℕ}
    (hqn : q < n) (hγq : γ < q) :
    ∫ δ in (0 : ℝ)..1, unitBallInterDensity n q γ δ = unitBallInterProb n q γ :=
  unitBallInterProb_integral_aux hqn hγq

/-- First-moment representation for `1 ≤ γ < q < n`:
$\mathbb{E}[d(o, E \cap L)] = \int_0^\infty \delta\, f_{n,q,\gamma}(\delta)\,d\delta$. -/
theorem unitBallInterExpectation_eq_integral_mul_density {n q γ : ℕ}
    (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hγ : 1 ≤ γ) (hγq : γ < q) :
    ∫ p : Grassmannian n q × AffineGrassmannian n (n - q + γ),
      Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
        (AffineGrassmannian.interLinear (by omega : γ ≤ n) p.2 p.1 : Set _)
      ∂((Grassmannian.probMeasure n q hqn.le).prod
        (AffineGrassmannian.unitBallProbMeasure n (n - q + γ) (by omega))) =
      ∫ δ in Set.Ioi (0 : ℝ), δ * unitBallInterDensity n q γ δ := by
  let μ := (Grassmannian.probMeasure n q hqn.le).prod
    (AffineGrassmannian.unitBallProbMeasure n (n - q + γ) (by omega))
  let d : Grassmannian n q × AffineGrassmannian n (n - q + γ) → ℝ := fun p ↦
    Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
      (AffineGrassmannian.interLinear (by omega : γ ≤ n) p.2 p.1 : Set _)
  have hd_m := measurable_interLinear_pair_of_le (n := n) (q := q) (γ := γ) (by omega) (by omega)
  have hγr : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  have hint_d : Integrable d μ := ((integrable_rpow_unitBallInterDist_iff hn hq1 hqn hγq 1).mpr
      ⟨by have : (γ : ℝ) < q := Nat.cast_lt.mpr hγq; linarith, by linarith⟩).congr
    (Filter.Eventually.of_forall fun p ↦ Real.rpow_one _)
  have h_nn_r : ∀ δ ∈ Set.Ioi (0 : ℝ), 0 ≤ δ * unitBallInterDensity n q γ δ := fun δ hδ ↦
    mul_nonneg hδ.le (unitBallInterDensity_nonneg hqn γ δ)
  have h_int_r :
      IntegrableOn (fun δ : ℝ ↦ δ * unitBallInterDensity n q γ δ) (Set.Ioi 0) volume := by
    have hint_push := (integrable_map_measure (f := d) (g := fun δ : ℝ ↦ δ ^ (1 : ℝ))
      ((measurable_id.pow_const 1).aestronglyMeasurable) hd_m.aemeasurable).mpr
      (hint_d.congr (Filter.Eventually.of_forall fun p ↦ (Real.rpow_one _).symm))
    rw [unitBallInterDist_map_eq_withDensity hn hq1 hqn hγq] at hint_push
    refine ⟨(measurable_id.mul (measurable_unitBallInterDensity hqn γ)).aestronglyMeasurable,
      lt_of_le_of_lt ?_ hint_push.2⟩
    have hm_dens : Measurable fun δ : ℝ ↦ ENNReal.ofReal (unitBallInterDensity n q γ δ) :=
      ENNReal.measurable_ofReal.comp (measurable_unitBallInterDensity hqn γ)
    have hm_enorm : Measurable fun δ : ℝ ↦ ‖δ ^ (1 : ℝ)‖ₑ := by fun_prop
    rw [lintegral_withDensity_eq_lintegral_mul volume hm_dens hm_enorm,
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_mono fun δ ↦ ?_
    by_cases hδ : δ ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hδ, Pi.mul_apply, Real.rpow_one, Real.eNorm_eq_ofReal_abs,
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (h_nn_r δ hδ), abs_of_nonneg hδ.le,
        ENNReal.ofReal_mul hδ.le, mul_comm (ENNReal.ofReal δ)]
    · simp [Set.indicator_of_notMem hδ]
  have h_ofReal_eq : ENNReal.ofReal (∫ p, d p ∂μ) =
        ENNReal.ofReal (∫ δ in Set.Ioi (0 : ℝ), δ * unitBallInterDensity n q γ δ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_d
        (Filter.Eventually.of_forall fun _ ↦ Metric.infDist_nonneg),
      ofReal_integral_eq_lintegral_ofReal h_int_r
        (ae_restrict_of_forall_mem measurableSet_Ioi h_nn_r),
      lintegral_unitBallInterDist_eq hn hq1 hqn hγq ENNReal.measurable_ofReal,
      ← lintegral_Ioi_mul_unitBallInterDensity ENNReal.ofReal]
    exact setLIntegral_congr_fun measurableSet_Ioi fun δ hδ ↦
      (ENNReal.ofReal_mul (le_of_lt hδ)).symm
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Metric.infDist_nonneg)
    (setIntegral_nonneg measurableSet_Ioi h_nn_r)).mp h_ofReal_eq

/-- Explicit expectation $\mathbb{E}[d(o, E \cap L)] = \pi / 4$ in the case
$(n, q, \gamma) = (3, 2, 1)$ (`EmilMarkusChristoph.tex:673`). -/
theorem expectation_unitBallInterDist_three_two_one :
    ∫ p : Grassmannian 3 2 × AffineGrassmannian 3 (3 - 2 + 1),
      Metric.infDist (0 : EuclideanSpace ℝ (Fin 3))
        (AffineGrassmannian.interLinear (by omega : 1 ≤ 3) p.2 p.1 : Set _)
      ∂((Grassmannian.probMeasure 3 2 (by omega)).prod
        (AffineGrassmannian.unitBallProbMeasure 3 (3 - 2 + 1) (by omega))) = Real.pi / 4 := by
  rw [unitBallInterExpectation_eq_integral_mul_density (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  simp_rw [unitBallInterDensity_eq_rawUnitBallDensity]; exact expectation_three_two_one

/-- Intended-domain non-vacuity witness for Section 5: $(n, q, \gamma) = (3, 2, 1)$ satisfies
`2 ≤ n`, `1 ≤ q`, `q < n`, `γ < q`, with a probability product measure and positive hitting
probability `p_{3,2,1} > 0`. -/
theorem unitBallInter_nonvacuity_witness : ∃ (n q γ : ℕ) (_hn : 2 ≤ n) (_hq1 : 1 ≤ q)
    (hqn : q < n) (_hγq : γ < q), IsProbabilityMeasure ((Grassmannian.probMeasure n q hqn.le).prod
      (AffineGrassmannian.unitBallProbMeasure n (n - q + γ) (by omega))) ∧
      0 < unitBallInterProb n q γ :=
  ⟨3, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    inferInstance, unitBallInterProb_pos 3 2 1⟩
end Corollary53AndBridge
end Papers.arxiv_2404_14253
end
