module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Ruben Weinmann, "The Coherent State
   Transform and an Application to the Hyperbolic Laplacian", arXiv:2406.16657 (v2),
   https://arxiv.org/abs/2406.16657v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.WeylRiesz.LipschitzTube
public import Papers.arxiv_2406_16657.EuclideanWeylUpper

/-!
# Quantitative Remainder Estimate for the Euclidean Dirichlet Laplacian (Section 4)

Formalization of the quantitative Weyl remainder estimate for the first-order Riesz mean of the
Dirichlet Laplacian on bounded Lipschitz domains `Ω ⊆ ℝⁿ⁺¹` (`arXiv:2406.16657v2`, Section 4),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_16657.rieszSum_laplacian_remainder`: quantitative asymptotic formula
  `rieszSum d.kappa λ - λ ^ (1 + (n + 1) / 2) * volume.real Ω * weylConstantEuclidean n =`
  `O(λ ^ ((n + 1) / 2 + 2 / 3))` as `λ → ∞` for bounded Lipschitz domains `Ω ⊆ ℝⁿ⁺¹`.
* `Papers.arxiv_2406_16657.unitBall_euclideanWeyl_remainder_witness`: unconditional
  joint-hypothesis non-vacuity witness on `Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1`
  satisfying the hypotheses and conclusions of `tendsto_rieszSum_laplacian` and
  `rieszSum_laplacian_remainder`.

## Source correspondence

Corresponds to Section 4 (`Theorem 4.1`, lines 524–527) of
`main.tex` (`arXiv:2406.16657v2`):
* Section 4 (`\section{Asymptotic Formula}`, `Theorem 4.1`): `rieszSum_laplacian_remainder`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_16657

open Asymptotics Bornology Filter MeasureTheory Set TopologicalSpace

section EuclideanRemainder

private lemma ne_univ_of_isBounded {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ_bdd : IsBounded Ω) :
    Ω ≠ Set.univ := by
  rintro rfl
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin (n + 1)))
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
  have hlt := hR (Set.mem_univ (((max R 0 + 1) / ‖v‖) • v))
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)] at hlt
  linarith [le_max_left R 0]

private lemma freqMeasure_closedBall_ne_top (n : ℕ) :
    freqMeasure (n + 1) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≠ ⊤ := by
  rw [freqMeasure_def, smul_apply, smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isCompact_closedBall _ _).measure_lt_top.ne

private lemma max_sub_indicator_le (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    max (1 - ‖ξ‖ ^ 2) 0 -
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).indicator (fun _ ↦ δ) ξ ≤
      max (1 - ‖ξ‖ ^ 2 - δ) 0 := by
  by_cases hξ : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  · rw [Set.indicator_of_mem hξ]
    rcases le_total (1 - ‖ξ‖ ^ 2) 0 with hle | hge
    · rw [max_eq_right hle, zero_sub]
      exact (neg_nonpos.2 hδ).trans (le_max_right _ _)
    · rw [max_eq_left hge]
      exact le_max_left _ _
  · rw [Set.indicator_of_notMem hξ, sub_zero]
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hξ
    have hsq : 1 ≤ ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
    rw [max_eq_right (sub_nonpos.2 hsq)]
    exact le_max_right _ _

private lemma integral_max_sub_freq_lower (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    weylConstantEuclidean n -
        δ * (freqMeasure (n + 1)).real
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≤
      ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
        max (1 - ‖ξ‖ ^ 2 - δ) 0 ∂freqMeasure (n + 1) := by
  have hint1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ max (1 - ‖ξ‖ ^ 2) 0)
      (freqMeasure (n + 1)) :=
    integrable_max_one_sub_norm_sq n
  have hint2 : Integrable
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).indicator (fun _ ↦ δ))
      (freqMeasure (n + 1)) :=
    (integrableOn_const (hs := freqMeasure_closedBall_ne_top n)).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  have hint3 : Integrable (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ max (1 - ‖ξ‖ ^ 2 - δ) 0)
      (freqMeasure (n + 1)) := by
    have heq : (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ max (1 - ‖ξ‖ ^ 2 - δ) 0) =
        fun ξ ↦ max ((1 - δ) - ‖ξ‖ ^ 2) 0 := by
      ext ξ
      congr 1
      ring
    rw [heq]
    exact integrable_max_lam_sub_norm_sq (n + 1) (1 - δ)
  have hweyl : ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)), max (1 - ‖ξ‖ ^ 2) 0 ∂freqMeasure (n + 1) =
      weylConstantEuclidean n := by
    simpa using integral_max_lam_sub_norm_sq_eq n one_pos
  calc weylConstantEuclidean n -
        δ * (freqMeasure (n + 1)).real
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      = ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)), max (1 - ‖ξ‖ ^ 2) 0 ∂freqMeasure (n + 1) -
          ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).indicator
              (fun _ ↦ δ) ξ ∂freqMeasure (n + 1) := by
        rw [hweyl, integral_indicator Metric.isClosed_closedBall.measurableSet,
          setIntegral_const, smul_eq_mul, mul_comm _ δ]
    _ = ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
          (max (1 - ‖ξ‖ ^ 2) 0 -
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).indicator
              (fun _ ↦ δ) ξ) ∂freqMeasure (n + 1) :=
        (integral_sub hint1 hint2).symm
    _ ≤ ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
          max (1 - ‖ξ‖ ^ 2 - δ) 0 ∂freqMeasure (n + 1) :=
        integral_mono (hint1.sub hint2) hint3 (max_sub_indicator_le n hδ)

private lemma inv_mul_gradEnergy_dilate {d : ℕ} (g : CoherentWindow d) {lam : ℝ}
    (hlam : 0 < lam) :
    lam⁻¹ * gradEnergy (g.dilate (Real.rpow_pos_of_pos hlam (-(1 / 3 : ℝ)))) =
      lam ^ (-(1 / 3 : ℝ)) * gradEnergy g := by
  rw [gradEnergy_dilate g (Real.rpow_pos_of_pos hlam (-(1 / 3 : ℝ)))]
  have hpow : lam⁻¹ * (lam ^ (-(1 / 3 : ℝ)))⁻¹ ^ 2 = lam ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_neg hlam.le, neg_neg, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam.le,
      ← Real.rpow_neg_one, ← Real.rpow_add hlam]
    congr 1
    norm_num
  rw [← mul_assoc, hpow]

/-- Quantitative remainder estimate for the first-order Riesz mean of the Dirichlet Laplacian on
a bounded Lipschitz domain `Ω ⊆ ℝⁿ⁺¹`:
`rieszSum d.kappa λ - λ ^ (1 + (n + 1) / 2) * volume.real Ω * weylConstantEuclidean n =`
`O(λ ^ ((n + 1) / 2 + 2 / 3))` as `λ → ∞`. -/
theorem rieszSum_laplacian_remainder {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hΩ_lip : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)))
    (d : DirichletEigenData Ω (fun _ ↦ 1)) :
    (fun lam : ℝ ↦
      rieszSum d.kappa lam -
        lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) *
          weylConstantEuclidean n)
      =O[atTop] (fun lam : ℝ ↦ lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3)) := by
  let Ωset : Set (EuclideanSpace ℝ (Fin (n + 1))) := Ω
  have hΩ_ne_univ : Ωset ≠ Set.univ := ne_univ_of_isBounded hΩ_bdd
  obtain ⟨g, hg⟩ := exists_unitBallCoherentWindow (n + 1)
  obtain ⟨C_lip, _, hlip⟩ := hΩ_lip.exists_volume_sub_infDist_frontier_le hΩ_bdd
  let C_g : ℝ :=
    gradEnergy g * (freqMeasure (n + 1)).real
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hCg_nonneg : 0 ≤ C_g := mul_nonneg (gradEnergy_nonneg g) measureReal_nonneg
  let C_tot : ℝ := 2 * C_lip * weylConstantEuclidean n + volume.real Ωset * C_g
  refine IsBigO.of_bound C_tot ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam1
  have hlam : 0 < lam := by linarith
  have hup := rieszSum_laplacian_le_liYau hΩ_bdd.measure_lt_top.ne d lam
  rw [integral_max_lam_sub_norm_sq_eq n hlam] at hup
  have hnonpos : rieszSum d.kappa lam -
      lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) * volume.real Ωset * weylConstantEuclidean n ≤ 0 := by
    dsimp only [Ωset] at hup ⊢
    linarith
  let ε : ℝ := lam ^ (-(1 / 3 : ℝ))
  have hε : 0 < ε := Real.rpow_pos_of_pos hlam _
  have hlow := rieszSum_laplacian_lower_bound_eroded hΩ_bdd.measure_lt_top.ne d hg hε hlam
  have hgrad : lam⁻¹ * gradEnergy (g.dilate hε) = lam ^ (-(1 / 3 : ℝ)) * gradEnergy g :=
    inv_mul_gradEnergy_dilate g hlam
  let I : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
    max (1 - ‖ξ‖ ^ 2 - lam⁻¹ * gradEnergy (g.dilate hε)) 0 ∂freqMeasure (n + 1)
  have hI_low : weylConstantEuclidean n - C_g * lam ^ (-(1 / 3 : ℝ)) ≤ I := by
    dsimp only [I]
    rw [hgrad]
    have hδ : 0 ≤ lam ^ (-(1 / 3 : ℝ)) * gradEnergy g :=
      mul_nonneg (Real.rpow_nonneg hlam.le _) (gradEnergy_nonneg g)
    have h := integral_max_sub_freq_lower n hδ
    have hmul : C_g * lam ^ (-(1 / 3 : ℝ)) =
        lam ^ (-(1 / 3 : ℝ)) * gradEnergy g *
          (freqMeasure (n + 1)).real
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
      dsimp only [C_g]
      ring
    linarith
  have hvol_diff : volume.real Ωset - volume.real (erodedDomain Ωset (2 * ε)) ≤
      2 * C_lip * lam ^ (-(1 / 3 : ℝ)) := by
    have hsub := hlip (2 * ε) (by positivity)
    rw [← erodedDomain_eq_infDist_frontier Ω.isOpen hΩ_ne_univ (2 * ε)] at hsub
    dsimp only [Ωset, ε] at hsub ⊢
    linarith
  have hvol_le : volume.real (erodedDomain Ωset (2 * ε)) ≤ volume.real Ωset :=
    measureReal_mono (fun _ hx ↦ hx.1) hΩ_bdd.measure_lt_top.ne
  have hAI : volume.real (erodedDomain Ωset (2 * ε)) *
      (weylConstantEuclidean n - C_g * lam ^ (-(1 / 3 : ℝ))) ≤
      volume.real (erodedDomain Ωset (2 * ε)) * I :=
    mul_le_mul_of_nonneg_left hI_low measureReal_nonneg
  rw [mul_sub] at hAI
  have hdiff_le : volume.real Ωset * weylConstantEuclidean n -
      volume.real (erodedDomain Ωset (2 * ε)) * I ≤
      C_tot * lam ^ (-(1 / 3 : ℝ)) := by
    have h1 : (volume.real Ωset - volume.real (erodedDomain Ωset (2 * ε))) *
        weylConstantEuclidean n ≤
        (2 * C_lip * lam ^ (-(1 / 3 : ℝ))) * weylConstantEuclidean n :=
      mul_le_mul_of_nonneg_right hvol_diff (weylConstantEuclidean_pos n).le
    have h2 : volume.real (erodedDomain Ωset (2 * ε)) * (C_g * lam ^ (-(1 / 3 : ℝ))) ≤
        volume.real Ωset * (C_g * lam ^ (-(1 / 3 : ℝ))) :=
      mul_le_mul_of_nonneg_right hvol_le
        (mul_nonneg hCg_nonneg (Real.rpow_nonneg hlam.le _))
    dsimp only [C_tot]
    linarith
  have hpow_nonneg : 0 ≤ lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) := Real.rpow_nonneg hlam.le _
  have hscaled := mul_le_mul_of_nonneg_left hdiff_le hpow_nonneg
  rw [mul_sub] at hscaled
  have hpow_mul : lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) * (C_tot * lam ^ (-(1 / 3 : ℝ))) =
      C_tot * lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3) := by
    rw [mul_left_comm, ← Real.rpow_add hlam]
    congr 2
    ring
  have hlow' : lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) *
      (volume.real (erodedDomain Ωset (2 * ε)) * I) ≤ rieszSum d.kappa lam := by
    dsimp only [I, Ωset]
    linarith
  have hrem_le : lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) * volume.real Ωset *
      weylConstantEuclidean n - rieszSum d.kappa lam ≤
      C_tot * lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3) := by
    linarith
  rw [Real.norm_eq_abs, abs_of_nonpos hnonpos, neg_sub,
    Real.norm_of_nonneg (Real.rpow_nonneg hlam.le _)]
  exact hrem_le

/-- Unconditional non-degenerate joint-hypothesis witness for the Euclidean Dirichlet Weyl law and
quantitative remainder estimate: for every `n : ℕ`, the open unit ball `Ω = B(0, 1) ⊆ ℝⁿ⁺¹` is
bounded and Lipschitz, has strictly positive Weyl leading coefficient
`0 < volume.real Ω * weylConstantEuclidean n`, and admits Dirichlet Laplacian eigen-data `d`
satisfying both `tendsto_rieszSum_laplacian` and `rieszSum_laplacian_remainder`. -/
theorem unitBall_euclideanWeyl_remainder_witness (n : ℕ) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
        (EuclideanSpace ℝ (Fin n)) ∧
      0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) * weylConstantEuclidean n ∧
      ∃ d : DirichletEigenData Ω (fun _ ↦ 1),
        Tendsto (fun lam : ℝ ↦ lam ^ (-1 - ((n + 1 : ℕ) : ℝ) / 2) * rieszSum d.kappa lam)
          atTop
          (nhds (volume.real (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) *
            weylConstantEuclidean n)) ∧
        (fun lam : ℝ ↦
          rieszSum d.kappa lam -
            lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) *
              volume.real (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) *
              weylConstantEuclidean n)
          =O[atTop] (fun lam : ℝ ↦ lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3)) := by
  intro Ω
  have hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := Metric.isBounded_ball
  have hΩ_lip : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)) :=
    Set.isLipschitzDomain_ball (0 : EuclideanSpace ℝ (Fin (n + 1))) zero_lt_one
  have hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty :=
    ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hvol_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (n + 1))) zero_lt_one).ne'
      hΩ_bdd.measure_lt_top.ne
  have hlead_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) *
      weylConstantEuclidean n :=
    mul_pos hvol_pos (weylConstantEuclidean_pos n)
  obtain ⟨d⟩ := exists_dirichletEigenData_laplacian hΩ_bdd hΩ_ne
  exact ⟨hΩ_bdd, hΩ_lip, hlead_pos, d,
    tendsto_rieszSum_laplacian hΩ_bdd.measure_lt_top.ne d,
    rieszSum_laplacian_remainder hΩ_bdd hΩ_lip d⟩

end EuclideanRemainder

end Papers.arxiv_2406_16657
