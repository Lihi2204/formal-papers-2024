module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Moulay Rchid Sidi Ammi,
   Matthias Ehrhardt, Ahmed Bachir, "Dynamical Analysis of a Cocaine-Heroin Epidemiological
   Model with Spatial Distributions", arXiv:2405.15532 (v1), https://arxiv.org/abs/2405.15532,
   DOI: https://doi.org/10.1186/s13662-025-03924-w. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Papers.arxiv_2405_15532.ExtendedDrugFreeStability
public import Papers.arxiv_2405_15532.ExtendedEndemicGlobal
public import Papers.arxiv_2405_15532.GlobalStability

/-!
# Concrete Benchmark Regimes and Joint Non-Vacuity on the Planar Unit Disk

Instantiates all main PDE well-posedness, local/global stability, and counterexample theorems of
`arXiv:2405.15532v1` on the concrete smooth bounded connected planar domain
`unitBall2D = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1` using the numerical benchmark rate
sets of Tables 3 and 4 (Section 8) and the relapse-feedback gap witness, proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2405_15532.unitBall2D`, `isSmoothConnectedDomain_unitBall2D`: concrete smooth
  connected planar unit disk `B₁ ⊂ ℝ²`.
- `Papers.arxiv_2405_15532.table3Subcritical_benchmark_convergence`: joint non-vacuity, local
  and global asymptotic stability of `E_f`, and unique global strong convergence to `E_f` on `B₁`
  for Table 3's subcritical regime (`R₀ < 1`).
- `Papers.arxiv_2405_15532.table3Endemic_benchmark_convergence`: joint non-vacuity, `E_f`
  instability, unconditional endemic GAS refutation, local and endemic global asymptotic stability
  of `E*`, and unique global strong convergence to `E*` on `B₁` for Table 3's endemic regime
  (`R₀ > 1`).
- `Papers.arxiv_2405_15532.table4Subcritical_benchmark_convergence`: joint non-vacuity, global
  asymptotic stability of `extDrugFreeEquilibrium`, and unique global strong convergence to `E_f`
  on `B₁` for Table 4's extended subcritical regime.
- `Papers.arxiv_2405_15532.table4Endemic_benchmark_convergence`: joint non-vacuity, local and
  endemic global asymptotic stability of `extEndemicEquilibrium`, unconditional endemic GAS
  refutation, and unique global strong convergence to `E*` on `B₁` for Table 4's extended endemic
  regime.
- `Papers.arxiv_2405_15532.table4Endemic_paperQuadFunctional_increasing_on_unitBall2D`: concrete
  Table 4 PDE witness on `B₁` strictly increasing `∫_{B₁} extPaperQuadLyapunov`.
- `Papers.arxiv_2405_15532.extGapCounterexample_on_unitBall2D`: concrete PDE counterexample in
  the relapse-feedback gap on `B₁`.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`): Section 8 (Tables 3 and 4).
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE PaperLib.PDE
open scoped ENNReal NNReal Topology

/-- Open planar unit disk `B₁(0) ⊂ ℝ²` serving as a concrete smooth connected spatial domain. -/
noncomputable def unitBall2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩

theorem unitBall2D_coe :
    (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rfl

/-- `unitBall2D` is a smooth bounded connected planar domain. -/
theorem isSmoothConnectedDomain_unitBall2D :
    IsSmoothConnectedDomain (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) :=
  isSmoothConnectedDomain_unitBall_fin2

private lemma wkpConst_nonneg_ae {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {c : ℝ} (hc : 0 ≤ c) :
    (0 : EuclideanSpace ℝ (Fin 2) → ℝ)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (wkpConst hBdd 2 c) : EuclideanSpace ℝ (Fin 2) → ℝ) :=
  (wkpConst_value_ae hBdd 2 c).mono fun _ hx ↦ by rw [hx]; exact hc

private lemma wkpConst_ne_ae_zero {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {c : ℝ} (hc : c ≠ 0) :
    ¬ ((Wkp.value 2 (wkpConst h𝒰.isBounded 2 c) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] 0) := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    h𝒰.isFiniteMeasure_restrict
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  intro hzero
  have hint0 : ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
      (Wkp.value 2 (wkpConst h𝒰.isBounded 2 c) : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 :=
    (integral_congr_ae hzero).trans (by simp)
  have hintc : ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
      (Wkp.value 2 (wkpConst h𝒰.isBounded 2 c) : EuclideanSpace ℝ (Fin 2) → ℝ) x =
      c * volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [integral_congr_ae (wkpConst_value_ae h𝒰.isBounded 2 c), setIntegral_const, smul_eq_mul,
      mul_comm]
  have hvol : 0 < volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Measure.real]; exact ENNReal.toReal_pos h𝒰.measure_pos.ne' h𝒰.measure_lt_top.ne
  exact (mul_ne_zero hc hvol.ne') (hintc.symm.trans hint0)

/-- **Table 3 Subcritical Benchmark (`R₀ = 215/243 < 1`) on `B₁`**: verifies the full local and
global stability dichotomy together with an explicit positive Neumann-compatible `(H²(B₁))⁴`
datum whose unique global strong SCHR solution converges in `(L²(B₁))⁴` to `E_f`. -/
theorem table3Subcritical_benchmark_convergence :
    let h𝒰 := isSmoothConnectedDomain_unitBall2D
    let r := table3SubcriticalRates
    basicReproductionNumber r < 1 ∧
      IsLocallyAsymptoticallyStableL2 unitBall2D h𝒰.isBounded 4 r.d (schrReaction r)
        (drugFreeEquilibrium r) ∧
      IsGloballyAsymptoticallyStableL2 unitBall2D h𝒰.isBounded 4 r.d (schrReaction r)
        (drugFreeEquilibrium r) ∧
      ∃ (ψ₀ : Fin 4 → Wkp volume unitBall2D 2 2) (u : Fin 4 → ℝ → W1p volume unitBall2D 2),
        IsInNeumannDomain unitBall2D 4 ψ₀ ∧
        IsGlobalStrongSCHRSolution r unitBall2D ψ₀ u ∧
        Tendsto (fun t ↦ l2EquilibriumDist unitBall2D h𝒰.isBounded 4
          (fun i ↦ W1p.value (u i t)) (drugFreeEquilibrium r)) atTop (𝓝 0) := by
  let h𝒰 := isSmoothConnectedDomain_unitBall2D
  let r := table3SubcriticalRates
  have hR0 : basicReproductionNumber r < 1 := basicReproductionNumber_table3Subcritical.2
  have hlas := (schr_local_stability_theorem h𝒰 r).1 hR0
  have hgas := (schr_global_stability_theorem h𝒰 r).1 hR0
  let y₀ : Fin 4 → ℝ := ![50, 5, 2, 1]
  let ψ₀ : Fin 4 → Wkp volume unitBall2D 2 2 := fun i ↦ wkpConst h𝒰.isBounded 2 (y₀ i)
  have hψ₀_nn : ∀ i : Fin 4, 0 ≤ᵐ[volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ) := fun i ↦
    wkpConst_nonneg_ae h𝒰.isBounded (by fin_cases i <;> simp [y₀])
  obtain ⟨u, hu, _⟩ :=
    existsUnique_globalStrongSCHRSolution r h𝒰.isSmoothBoundedDomain ψ₀ hψ₀_nn
  have htend := (isGloballyAsymptoticallyStableL2_iff.mp hgas).2 ψ₀ u hψ₀_nn
    (isGlobalStrongSCHRSolution_iff.mp hu)
  exact ⟨hR0, hlas, hgas, ψ₀, u,
    isInNeumannDomain_iff.mpr fun i ↦ isNeumannCompatibleW2p_const h𝒰.isBounded 2 (y₀ i),
    hu, htend⟩

/-- **Table 3 Endemic Benchmark (`R₀ = 43/26 > 1`) on `B₁`**: verifies instability of `E_f`,
refutation of unconditional endemic GAS, local and endemic global asymptotic stability of `E*`,
and an explicit strictly positive Neumann-compatible `(H²(B₁))⁴` datum whose unique global strong
SCHR solution converges in `(L²(B₁))⁴` to `E*`. -/
theorem table3Endemic_benchmark_convergence :
    let h𝒰 := isSmoothConnectedDomain_unitBall2D
    let r := table3EndemicRates
    1 < basicReproductionNumber r ∧
      ¬ IsLyapunovStableL2 unitBall2D h𝒰.isBounded 4 r.d (schrReaction r)
        (drugFreeEquilibrium r) ∧
      ¬ IsGloballyAsymptoticallyStableL2 unitBall2D h𝒰.isBounded 4 r.d (schrReaction r)
        (endemicEquilibrium r) ∧
      IsLocallyAsymptoticallyStableL2 unitBall2D h𝒰.isBounded 4 r.d (schrReaction r)
        (endemicEquilibrium r) ∧
      IsEndemicGloballyAsymptoticallyStableL2 unitBall2D h𝒰.isBounded 4 r.d (schrReaction r)
        1 (endemicEquilibrium r) ∧
      ∃ (ψ₀ : Fin 4 → Wkp volume unitBall2D 2 2) (u : Fin 4 → ℝ → W1p volume unitBall2D 2),
        IsInNeumannDomain unitBall2D 4 ψ₀ ∧
        IsGlobalStrongSCHRSolution r unitBall2D ψ₀ u ∧
        Tendsto (fun t ↦ l2EquilibriumDist unitBall2D h𝒰.isBounded 4
          (fun i ↦ W1p.value (u i t)) (endemicEquilibrium r)) atTop (𝓝 0) := by
  let h𝒰 := isSmoothConnectedDomain_unitBall2D
  let r := table3EndemicRates
  have hR0 : 1 < basicReproductionNumber r := basicReproductionNumber_table3Endemic.2
  have hloc := (schr_local_stability_theorem h𝒰 r).2 hR0
  have hglob := (schr_global_stability_theorem h𝒰 r).2 hR0
  let y₀ : Fin 4 → ℝ := ![100, 10, 5, 2]
  let ψ₀ : Fin 4 → Wkp volume unitBall2D 2 2 := fun i ↦ wkpConst h𝒰.isBounded 2 (y₀ i)
  have hψ₀_nn : ∀ i : Fin 4, 0 ≤ᵐ[volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ) := fun i ↦
    wkpConst_nonneg_ae h𝒰.isBounded (by fin_cases i <;> simp [y₀])
  obtain ⟨u, hu, _⟩ :=
    existsUnique_globalStrongSCHRSolution r h𝒰.isSmoothBoundedDomain ψ₀ hψ₀_nn
  have hψ₀_ne : ¬ ((Wkp.value 2 (ψ₀ 1) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))] 0) :=
    wkpConst_ne_ae_zero h𝒰 (by norm_num [y₀])
  have htend := (isEndemicGloballyAsymptoticallyStableL2_iff.mp hglob.2.2.2).2 ψ₀ u hψ₀_nn
    hψ₀_ne (isGlobalStrongSCHRSolution_iff.mp hu)
  exact ⟨hR0, hloc.1, hglob.2.2.1, hloc.2.2, hglob.2.2.2, ψ₀, u,
    isInNeumannDomain_iff.mpr fun i ↦ isNeumannCompatibleW2p_const h𝒰.isBounded 2 (y₀ i),
    hu, htend⟩

/-- **Table 4 Extended Subcritical Benchmark (`R₀_ext < 1`) on `B₁`**: verifies global asymptotic
stability of `extDrugFreeEquilibrium` together with an explicit positive Neumann-compatible
`(H²(B₁))⁶` datum whose unique global strong extended SCHR solution converges in `(L²(B₁))⁶` to
`E_f`. -/
theorem table4Subcritical_benchmark_convergence :
    let h𝒰 := isSmoothConnectedDomain_unitBall2D
    let r := table4SubcriticalRates
    extBasicReproductionNumber r < 1 ∧
      IsGloballyAsymptoticallyStableL2 unitBall2D h𝒰.isBounded 6 r.d (extSchrReaction r)
        (extDrugFreeEquilibrium r) ∧
      ∃ (ϑ₀ : Fin 6 → Wkp volume unitBall2D 2 2) (u : Fin 6 → ℝ → W1p volume unitBall2D 2),
        IsInNeumannDomain unitBall2D 6 ϑ₀ ∧
        IsGlobalStrongExtSCHRSolution r unitBall2D ϑ₀ u ∧
        Tendsto (fun t ↦ l2EquilibriumDist unitBall2D h𝒰.isBounded 6
          (fun i ↦ W1p.value (u i t)) (extDrugFreeEquilibrium r)) atTop (𝓝 0) := by
  let h𝒰 := isSmoothConnectedDomain_unitBall2D
  let r := table4SubcriticalRates
  have hR0 : extBasicReproductionNumber r < 1 := extBasicReproductionNumber_table4Subcritical.2
  have hgas := (ext_drugFree_stability_theorem h𝒰 r).1 hR0
  let y₀ : Fin 6 → ℝ := ![50, 5, 2, 2, 1, 1]
  let ϑ₀ : Fin 6 → Wkp volume unitBall2D 2 2 := fun i ↦ wkpConst h𝒰.isBounded 2 (y₀ i)
  have hϑ₀_nn : ∀ i : Fin 6, 0 ≤ᵐ[volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ϑ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ) := fun i ↦
    wkpConst_nonneg_ae h𝒰.isBounded (by fin_cases i <;> simp [y₀])
  obtain ⟨u, hu, _⟩ :=
    existsUnique_globalStrongExtSCHRSolution r h𝒰.isSmoothBoundedDomain ϑ₀ hϑ₀_nn
  have htend := (isGloballyAsymptoticallyStableL2_iff.mp hgas).2 ϑ₀ u hϑ₀_nn
    (isGlobalStrongExtSCHRSolution_iff.mp hu)
  exact ⟨hR0, hgas, ϑ₀, u,
    isInNeumannDomain_iff.mpr fun i ↦ isNeumannCompatibleW2p_const h𝒰.isBounded 2 (y₀ i),
    hu, htend⟩

/-- **Table 4 Extended Endemic Benchmark (`1 < R₀_ext`) on `B₁`**: verifies local and endemic
global asymptotic stability of `extEndemicEquilibrium`, refutation of unconditional endemic GAS,
and convergence of an explicit strictly positive Neumann-compatible `(H²(B₁))⁶` trajectory to
`E*`. -/
theorem table4Endemic_benchmark_convergence :
    let h𝒰 := isSmoothConnectedDomain_unitBall2D
    let r := table4EndemicRates
    1 < extBasicReproductionNumber r ∧
      IsLocallyAsymptoticallyStableL2 unitBall2D h𝒰.isBounded 6 r.d (extSchrReaction r)
        (extEndemicEquilibrium r) ∧
      ¬ IsGloballyAsymptoticallyStableL2 unitBall2D h𝒰.isBounded 6 r.d (extSchrReaction r)
        (extEndemicEquilibrium r) ∧
      IsEndemicGloballyAsymptoticallyStableL2 unitBall2D h𝒰.isBounded 6 r.d (extSchrReaction r)
        1 (extEndemicEquilibrium r) ∧
      ∃ (ϑ₀ : Fin 6 → Wkp volume unitBall2D 2 2) (u : Fin 6 → ℝ → W1p volume unitBall2D 2),
        IsInNeumannDomain unitBall2D 6 ϑ₀ ∧
        IsGlobalStrongExtSCHRSolution r unitBall2D ϑ₀ u ∧
        Tendsto (fun t ↦ l2EquilibriumDist unitBall2D h𝒰.isBounded 6
          (fun i ↦ W1p.value (u i t)) (extEndemicEquilibrium r)) atTop (𝓝 0) := by
  let h𝒰 := isSmoothConnectedDomain_unitBall2D
  let r := table4EndemicRates
  have hR0 : 1 < extBasicReproductionNumber r := extBasicReproductionNumber_table4Endemic.2
  obtain ⟨hlas, hnot_gas, hegas⟩ := ext_endemic_stability_theorem h𝒰 r hR0
  let y₀ : Fin 6 → ℝ := ![100, 10, 4, 5, 2, 2]
  let ϑ₀ : Fin 6 → Wkp volume unitBall2D 2 2 := fun i ↦ wkpConst h𝒰.isBounded 2 (y₀ i)
  have hϑ₀_nn : ∀ i : Fin 6, 0 ≤ᵐ[volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ϑ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ) := fun i ↦
    wkpConst_nonneg_ae h𝒰.isBounded (by fin_cases i <;> simp [y₀])
  obtain ⟨u, hu, _⟩ :=
    existsUnique_globalStrongExtSCHRSolution r h𝒰.isSmoothBoundedDomain ϑ₀ hϑ₀_nn
  have hϑ₀_ne : ¬ ((Wkp.value 2 (ϑ₀ 1) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))] 0) :=
    wkpConst_ne_ae_zero h𝒰 (by norm_num [y₀])
  have htend := (isEndemicGloballyAsymptoticallyStableL2_iff.mp hegas).2 ϑ₀ u hϑ₀_nn hϑ₀_ne
    (isGlobalStrongExtSCHRSolution_iff.mp hu)
  exact ⟨hR0, hlas, hnot_gas, hegas, ϑ₀, u,
    isInNeumannDomain_iff.mpr fun i ↦ isNeumannCompatibleW2p_const h𝒰.isBounded 2 (y₀ i),
    hu, htend⟩

/-- Concrete Table 4 PDE witness on `unitBall2D` where `∫_{B₁} extPaperQuadLyapunov` strictly
increases from a strictly positive Neumann-compatible datum with `ψ₀ 0 ≤ Λ / η₁` a.e. -/
theorem table4Endemic_paperQuadFunctional_increasing_on_unitBall2D :
    ∃ (ψ₀ : Fin 6 → Wkp volume unitBall2D 2 2) (u : Fin 6 → ℝ → W1p volume unitBall2D 2)
      (c₀ τ : ℝ),
      0 < c₀ ∧ 0 < τ ∧
      IsInNeumannDomain unitBall2D 6 ψ₀ ∧
      (∀ i : Fin 6, (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀)
        ≤ᵐ[volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))]
        (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) ∧
      ((Wkp.value 2 (ψ₀ 0) : EuclideanSpace ℝ (Fin 2) → ℝ)
        ≤ᵐ[volume.restrict (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))]
        fun _ : EuclideanSpace ℝ (Fin 2) ↦
          table4EndemicRates.Λ / table4EndemicRates.η₁) ∧
      IsGlobalStrongExtSCHRSolution table4EndemicRates unitBall2D ψ₀ u ∧
      ∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))),
          extPaperQuadLyapunov table4EndemicRates
            (fun i ↦ (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ) x) <
        ∫ x in (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))),
          extPaperQuadLyapunov table4EndemicRates
            (fun i ↦ (W1p.value (u i τ) : EuclideanSpace ℝ (Fin 2) → ℝ) x) :=
  exists_globalStrongExtSCHR_paperQuadFunctional_increasing isSmoothConnectedDomain_unitBall2D

/-- Concrete relapse-feedback gap counterexample instantiated on `unitBall2D`. -/
theorem extGapCounterexample_on_unitBall2D :
    let h𝒰 := isSmoothConnectedDomain_unitBall2D
    extPaperR0 extGapCounterexampleRates < 1 ∧
      1 < extBasicReproductionNumber extGapCounterexampleRates ∧
      ¬ IsLyapunovStableL2 unitBall2D h𝒰.isBounded 6 extGapCounterexampleRates.d
        (extSchrReaction extGapCounterexampleRates)
        (extDrugFreeEquilibrium extGapCounterexampleRates) ∧
      ¬ IsGloballyAsymptoticallyStableL2 unitBall2D h𝒰.isBounded 6 extGapCounterexampleRates.d
        (extSchrReaction extGapCounterexampleRates)
        (extDrugFreeEquilibrium extGapCounterexampleRates) :=
  extGapCounterexampleRates_counterexample isSmoothConnectedDomain_unitBall2D

end Papers.arxiv_2405_15532
