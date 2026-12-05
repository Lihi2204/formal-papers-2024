module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Hou, Xicheng Zhang, "Heat kernel
   estimates for nonlocal kinetic operators", arXiv:2410.18614,
   https://arxiv.org/abs/2410.18614. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_18614/README.md.
-/

public import Papers.arxiv_2410_18614.FiniteJumpBridge
public import Papers.arxiv_2410_18614.FourierCoercivity

import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Pathwise Lévy–Itô Decomposition and Kinetic Law Convolutions

Full stable-like velocity Lévy process `velocityLevyPath` via pathwise Lévy–Itô splitting on
`Measure (ℝ × EuclideanSpace ℝ (Fin d))`, specialization of Lemma 2.1, and
characteristic-function convolution and scaling identities for kinetic phase-space laws in Haojie
Hou and Xicheng Zhang, *"Heat kernel estimates for nonlocal kinetic operators"*
(`arXiv:2410.18614`), proved in Lean with standard Lean axioms.

## Main declarations

* **Full velocity Lévy process and pathwise Lévy–Itô decomposition**:
  `smallJumpProj`, `largeJumpProj`, `velocityLevyPath`, `isCadlag_velocityLevyPath`,
  `indepFun_smallJumpProj_largeJumpProj`, `hasLaw_smallJumpProj`, `hasLaw_largeJumpProj`,
  `iIndepFun_velocityLevyPath_increments`, `hasCharExponent_velocityLevyPath`,
  `charFun_kineticPath_velocityLevyPath`, `charFun_kineticPath_smallJumpLevyPath`,
  `charFun_kineticPath_prmFiniteJumpPath`.
* **Kinetic law convolutions and scaling**:
  `kineticLaw_conv_of_charFun`, `kineticLaw_velocityLevyPath_eq_conv`,
  `kineticLaw_smallJump_split_radius`, `kineticLaw_smallJump_split_kernel`,
  `kineticLaw_smallJump_half_time_conv`, `kineticLaw_velocityLevyPath_scaled`.

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 1.1 & Section 1.3: velocity Lévy process $L_t = L_t^{(0)} + L_t^{(1)}$, kinetic
    trajectories $Z_t(z_0) = \theta_t(z_0) + Z_t^{(0)} + Z_t^{(1)}$, and
    `\label{Identity}` / `\label{GH8}`.
  * Section 2: Lemma 2.1, scaling `(2.2)`, Lemma 2.5
    radius splitting & half-time convolution, and Lemma 2.6 kernel splitting.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open TauCeti.Probability (IsPoissonRandomMeasure)
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

open scoped Papers.arxiv_2410_18614

/-! ### Pathwise Lévy–Itô decomposition and kinetic law convolutions -/

section LevyItoAndLawConvolutions

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

private lemma ballLevyIntegrand_add_sphere_eq (ζ x : Ed) :
    ballLevyIntegrand ζ x +
        (sphere (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x =
      1 - Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) +
        (closedBall (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x := by
  by_cases hx : ‖x‖ < 1
  · have hb : x ∈ ball (0 : Ed) 1 := by simpa using hx
    have hc : x ∈ closedBall (0 : Ed) 1 := by simpa using hx.le
    have hs : x ∉ sphere (0 : Ed) 1 := by simpa using hx.ne
    rw [ballLevyIntegrand_def, Set.indicator_of_mem hb, Set.indicator_of_mem hc,
      Set.indicator_of_notMem hs]; ring
  · by_cases hx1 : ‖x‖ = 1
    · have hb : x ∉ ball (0 : Ed) 1 := by simpa using hx
      have hc : x ∈ closedBall (0 : Ed) 1 := by simpa using hx1.le
      have hs : x ∈ sphere (0 : Ed) 1 := by simpa using hx1
      rw [ballLevyIntegrand_def, Set.indicator_of_notMem hb, Set.indicator_of_mem hc,
        Set.indicator_of_mem hs]; ring
    · have hb : x ∉ ball (0 : Ed) 1 := by simpa using hx
      have hc : x ∉ closedBall (0 : Ed) 1 := by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le]
        exact lt_of_le_of_ne (not_lt.1 hx) (Ne.symm hx1)
      have hs : x ∉ sphere (0 : Ed) 1 := by simpa using hx1
      rw [ballLevyIntegrand_def, Set.indicator_of_notMem hb, Set.indicator_of_notMem hc,
        Set.indicator_of_notMem hs]; ring

private lemma integrable_sphere_levyLinear {ν : Measure Ed} (hν : IsLevyMeasure ν) (ζ : Ed) :
    Integrable (fun x : Ed ↦
      (sphere (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x) ν :=
  (hν.integrable_min_one_norm_sq.const_mul ‖ζ‖).mono'
    ((by fun_prop : Measurable fun y : Ed ↦ Complex.I * (⟪ζ, y⟫ : ℂ)).indicator
      isClosed_sphere.measurableSet).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ sphere (0 : Ed) 1
      · have hx1 : ‖x‖ = 1 := by simpa using hx
        rw [Set.indicator_of_mem hx, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, hx1, one_pow, min_self, mul_one]
        simpa [hx1] using abs_real_inner_le_norm ζ x
      · simp only [Set.indicator_of_notMem hx, norm_zero]
        exact mul_nonneg (norm_nonneg ζ) (le_min zero_le_one (sq_nonneg _)))

private lemma integrable_kineticLevyIntegrand {ν : Measure Ed} (hν : IsLevyMeasure ν)
    (ζ : Ed) :
    Integrable (fun x : Ed ↦ 1 - Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) +
      (closedBall (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x) ν :=
  ((hν.integrable_ballLevyIntegrand ζ).add (integrable_sphere_levyLinear hν ζ)).congr
    (ae_of_all _ (ballLevyIntegrand_add_sphere_eq ζ))

/-- Continuity of `kineticLevyExponent ν` for any Lévy measure `ν`. -/
theorem continuous_kineticLevyExponent {ν : Measure Ed} (hν : IsLevyMeasure ν) :
    Continuous (kineticLevyExponent ν) := by
  have heq : kineticLevyExponent ν =
      fun ζ ↦ ballLevyExponent 0 0 ν ζ +
        ∫ x, (sphere (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x ∂ν := by
    funext ζ
    rw [kineticLevyExponent_def, ballLevyExponent_def]
    simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Matrix.zero_mulVec,
      dotProduct_zero, zero_add,
      ← integral_add (hν.integrable_ballLevyIntegrand ζ) (integrable_sphere_levyLinear hν ζ)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (ballLevyIntegrand_add_sphere_eq ζ x).symm)
  rw [heq]
  refine (continuous_ballLevyExponent 0 0 hν).add ?_
  let v₀ := ∫ x in sphere (0 : Ed) 1, x ∂ν
  let L : Ed →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ v₀))
  have hfin : ν (sphere (0 : Ed) 1) < ∞ := by
    refine (hν.isFiniteMeasure_restrict_norm_ge zero_lt_one).measure_univ_lt_top.trans_le' ?_
    rw [Measure.restrict_apply_univ]
    refine measure_mono fun x hx ↦ ?_
    rw [Metric.mem_sphere, dist_zero_right] at hx
    change (1 : ℝ) ≤ ‖x‖; rw [hx]
  have hint_id : IntegrableOn id (sphere (0 : Ed) 1) ν :=
    (integrableOn_const hfin.ne (C := (1 : ℝ))).mono' measurable_id.aestronglyMeasurable.restrict
      (by rw [ae_restrict_iff' isClosed_sphere.measurableSet]
          refine ae_of_all _ fun x hx ↦ ?_
          rw [Metric.mem_sphere, dist_zero_right] at hx
          change ‖id x‖ ≤ 1; rw [id_eq, hx])
  have hlin : (fun ζ ↦ ∫ x, (sphere (0 : Ed) 1).indicator
      (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x ∂ν) = L := by
    ext ζ
    rw [integral_indicator isClosed_sphere.measurableSet]
    let M : Ed →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ ζ))
    have hM_comm : ∫ x in sphere (0 : Ed) 1, M x ∂ν = M v₀ := M.integral_comp_comm hint_id
    change ∫ x in sphere (0 : Ed) 1, M x ∂ν = L ζ
    rw [hM_comm]; simp [L, M, real_inner_comm]
  rw [hlin]
  exact L.continuous

/-- Small-jump restriction projection `ω ↦ ω.restrict (univ ×ˢ closedBall 0 1)`. -/
@[expose] def smallJumpProj (ω : Measure (ℝ × Ed)) : Measure (ℝ × Ed) :=
  ω.restrict (univ ×ˢ closedBall (0 : Ed) 1)

/-- Large-jump restriction projection `ω ↦ ω.restrict (univ ×ˢ (closedBall 0 1)ᶜ)`. -/
@[expose] def largeJumpProj (ω : Measure (ℝ × Ed)) : Measure (ℝ × Ed) :=
  ω.restrict (univ ×ˢ (closedBall (0 : Ed) 1)ᶜ)

theorem measurable_smallJumpProj : Measurable (smallJumpProj (d := d)) :=
  Measure.measurable_measure.2 fun U hU ↦ by
    simpa [smallJumpProj, Measure.restrict_apply hU] using
      Measure.measurable_coe (hU.inter (MeasurableSet.univ.prod measurableSet_closedBall))

theorem measurable_largeJumpProj : Measurable (largeJumpProj (d := d)) :=
  Measure.measurable_measure.2 fun U hU ↦ by
    simpa [largeJumpProj, Measure.restrict_apply hU] using
      Measure.measurable_coe (hU.inter (MeasurableSet.univ.prod measurableSet_closedBall.compl))

/-- Full velocity Lévy process $L_t = L_t^{(0)} + L_t^{(1)}$ on `Measure (ℝ × Ed)` obtained by
pathwise Lévy–Itô splitting of jumps inside and outside the unit ball. -/
@[expose] def velocityLevyPath (α : ℝ) (κ : Ed → ℝ) (t : ℝ) (ω : Measure (ℝ × Ed)) : Ed :=
  smallJumpLevyPath (smallJumpMeasure0 α κ) t (smallJumpProj ω) +
    prmFiniteJumpPath t (largeJumpProj ω)

theorem velocityLevyPath_def (α : ℝ) (κ : Ed → ℝ) (t : ℝ) (ω : Measure (ℝ × Ed)) :
    velocityLevyPath α κ t ω =
      smallJumpLevyPath (smallJumpMeasure0 α κ) t (smallJumpProj ω) +
        prmFiniteJumpPath t (largeJumpProj ω) := rfl

theorem isCadlag_velocityLevyPath (α : ℝ) (κ : Ed → ℝ) (ω : Measure (ℝ × Ed)) :
    IsCadlag (fun t : ℝ≥0 ↦ velocityLevyPath α κ (t : ℝ) ω) :=
  (isCadlag_smallJumpLevyPath (smallJumpMeasure0 α κ) (smallJumpProj ω)).add
    (isCadlag_prmFiniteJumpPath (largeJumpProj ω))

theorem measurable_velocityLevyPath (α : ℝ) (κ : Ed → ℝ) (t : ℝ) :
    Measurable (velocityLevyPath α κ t) :=
  ((measurable_smallJumpLevyPath (smallJumpMeasure0 α κ) t).comp measurable_smallJumpProj).add
    ((measurable_prmFiniteJumpPath t).comp measurable_largeJumpProj)

theorem kineticPath_velocityLevyPath_eq (α : ℝ) (κ : Ed → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ω : Measure (ℝ × Ed)) :
    kineticPath (fun s ↦ velocityLevyPath α κ s ω) t =
      kineticPath (fun s ↦ smallJumpLevyPath (smallJumpMeasure0 α κ) s (smallJumpProj ω)) t +
        kineticPath (fun s ↦ prmFiniteJumpPath s (largeJumpProj ω)) t := by
  have h1 : IntervalIntegrable
      (fun s ↦ smallJumpLevyPath (smallJumpMeasure0 α κ) s (smallJumpProj ω)) volume 0 t := by
    have hc := intervalIntegrable_of_isCadlag
      (isCadlag_smallJumpLevyPath (smallJumpMeasure0 α κ) (smallJumpProj ω)) ht
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hc ⊢
    exact hc.congr_fun (fun s hs ↦ by simp [Real.coe_toNNReal s hs.1.le]) measurableSet_Ioc
  have h2 : IntervalIntegrable
      (fun s ↦ prmFiniteJumpPath s (largeJumpProj ω)) volume 0 t := by
    have hc := intervalIntegrable_of_isCadlag (isCadlag_prmFiniteJumpPath (largeJumpProj ω)) ht
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hc ⊢
    exact hc.congr_fun (fun s hs ↦ by simp [Real.coe_toNNReal s hs.1.le]) measurableSet_Ioc
  exact kineticPath_add h1 h2

/-- Independence of `smallJumpProj` and `largeJumpProj` under `smallJumpPrmLaw ν`. -/
theorem indepFun_smallJumpProj_largeJumpProj (ν : Measure Ed) [SigmaFinite ν] :
    IndepFun (smallJumpProj (d := d)) (largeJumpProj (d := d)) (smallJumpPrmLaw ν) :=
  (isPRM_smallJumpPrmLaw ν).indepFun_restrict
    (MeasurableSet.univ.prod measurableSet_closedBall)
    (MeasurableSet.univ.prod measurableSet_closedBall.compl)
    (Set.disjoint_prod.2 (Or.inr disjoint_compl_right))

theorem hasLaw_smallJumpProj (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) :
    HasLaw (smallJumpProj (d := d))
      (@smallJumpPrmLaw d (smallJumpMeasure0 α κ)
        (sigmaFinite_of_isLevyMeasure (isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ)))
      (@smallJumpPrmLaw d (stableLikeLevyMeasure α κ)
        (sigmaFinite_of_isLevyMeasure (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ))) := by
  have := sigmaFinite_of_isLevyMeasure (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ)
  have := sigmaFinite_of_isLevyMeasure (isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ)
  have hint_eq : (smallJumpIntensity (stableLikeLevyMeasure α κ)).restrict
        (univ ×ˢ closedBall (0 : Ed) 1) =
      smallJumpIntensity (smallJumpMeasure0 α κ) := by
    ext s hs
    have hpre : ∀ t : ℝ, Prod.mk t ⁻¹' (s ∩ (univ ×ˢ closedBall (0 : Ed) 1)) =
        (Prod.mk t ⁻¹' s) ∩ closedBall (0 : Ed) 1 := fun t ↦ by ext y; simp
    rw [Measure.restrict_apply hs, smallJumpIntensity_def, smallJumpIntensity_def,
      Measure.prod_apply (hs.inter (MeasurableSet.univ.prod measurableSet_closedBall)),
      Measure.prod_apply hs]
    simp_rw [hpre, smallJumpMeasure0_def,
      Measure.restrict_apply (hs.preimage measurable_prodMk_left)]
  have hPRM1 : IsPoissonRandomMeasure (smallJumpPrmLaw (stableLikeLevyMeasure α κ))
      smallJumpProj (smallJumpIntensity (smallJumpMeasure0 α κ)) :=
    hint_eq ▸ ((isPRM_smallJumpPrmLaw (stableLikeLevyMeasure α κ)).restrict
      (MeasurableSet.univ.prod measurableSet_closedBall))
  have hid := (hPRM1.identDistrib (isPRM_smallJumpPrmLaw (smallJumpMeasure0 α κ))).map_eq
  rw [Measure.map_id] at hid
  exact ⟨measurable_smallJumpProj.aemeasurable, hid⟩

theorem hasLaw_largeJumpProj (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) :
    HasLaw (largeJumpProj (d := d))
      (@smallJumpPrmLaw d (largeJumpMeasure1 α κ)
        (largeJumpMeasure1_isFiniteMeasure hd hα0 hα2 hκ).toSigmaFinite)
      (@smallJumpPrmLaw d (stableLikeLevyMeasure α κ)
        (sigmaFinite_of_isLevyMeasure (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ))) := by
  have := sigmaFinite_of_isLevyMeasure (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ)
  have := largeJumpMeasure1_isFiniteMeasure hd hα0 hα2 hκ
  have hint_eq : (smallJumpIntensity (stableLikeLevyMeasure α κ)).restrict
        (univ ×ˢ (closedBall (0 : Ed) 1)ᶜ) =
      smallJumpIntensity (largeJumpMeasure1 α κ) := by
    ext s hs
    have hpre : ∀ t : ℝ, Prod.mk t ⁻¹' (s ∩ (univ ×ˢ (closedBall (0 : Ed) 1)ᶜ)) =
        (Prod.mk t ⁻¹' s) ∩ (closedBall (0 : Ed) 1)ᶜ := fun t ↦ by ext y; simp
    rw [Measure.restrict_apply hs, smallJumpIntensity_def, smallJumpIntensity_def,
      Measure.prod_apply (hs.inter (MeasurableSet.univ.prod measurableSet_closedBall.compl)),
      Measure.prod_apply hs]
    simp_rw [hpre, largeJumpMeasure1_def,
      Measure.restrict_apply (hs.preimage measurable_prodMk_left)]
  have hPRM1 : IsPoissonRandomMeasure (smallJumpPrmLaw (stableLikeLevyMeasure α κ))
      largeJumpProj (smallJumpIntensity (largeJumpMeasure1 α κ)) :=
    hint_eq ▸ ((isPRM_smallJumpPrmLaw (stableLikeLevyMeasure α κ)).restrict
      (MeasurableSet.univ.prod measurableSet_closedBall.compl))
  have hid := (hPRM1.identDistrib (isPRM_smallJumpPrmLaw (largeJumpMeasure1 α κ))).map_eq
  rw [Measure.map_id] at hid
  exact ⟨measurable_largeJumpProj.aemeasurable, hid⟩

/-- Independent increments of the full velocity Lévy process `velocityLevyPath α κ`. -/
theorem iIndepFun_velocityLevyPath_increments (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    (n : ℕ) (t : Fin (n + 1) → ℝ) (ht : Monotone t) (ht0 : 0 ≤ t 0) :
    ProbabilityTheory.iIndepFun
      (fun j : Fin n ↦ fun ω ↦ velocityLevyPath α κ (t j.succ) ω -
        velocityLevyPath α κ (t j.castSucc) ω)
      (@smallJumpPrmLaw d (stableLikeLevyMeasure α κ)
        (sigmaFinite_of_isLevyMeasure (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ))) := by
  have := sigmaFinite_of_isLevyMeasure (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ)
  have := sigmaFinite_of_isLevyMeasure (isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ)
  have := largeJumpMeasure1_isFiniteMeasure hd hα0 hα2 hκ
  have hsh := isLevyMeasure_and_shell_bound_smallJumpMeasure0 hd hα0 hα2 hκ.measurable_κ
    (lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁).le hκ.upper
  obtain ⟨C₀, hC₀_nn, hshell⟩ := hsh.2.2
  have hdisj : Pairwise (Disjoint on fun j : Fin n ↦
      Ioc (t j.castSucc) (t j.succ) ×ˢ (univ : Set Ed)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
    exact Set.disjoint_prod.2 (Or.inl (disjoint_left.2 fun _ h1 h2 ↦
      not_lt_of_ge (h1.2.trans (ht (Fin.succ_le_castSucc_iff.2 hlt))) h2.1))
  have hres := (isPRM_smallJumpPrmLaw (stableLikeLevyMeasure α κ)).iIndepFun_restrict
    (fun j : Fin n ↦
      (measurableSet_Ioc : MeasurableSet (Ioc (t j.castSucc) (t j.succ))).prod .univ) hdisj
  let ν₀ := smallJumpMeasure0 α κ
  let φ : Fin n → Measure (ℝ × Ed) → Ed := fun j μ ↦
    (limUnder atTop fun m : ℕ ↦
      prmVecSum (univ ×ˢ dyadicJumpTruncSet m) μ -
        (t j.succ - t j.castSucc) • ∫ x in dyadicJumpTruncSet m, x ∂ν₀) +
      prmVecSum (univ ×ˢ (closedBall (0 : Ed) 1)ᶜ) μ
  have hφm : ∀ j : Fin n, Measurable (φ j) := fun j ↦
    ((StronglyMeasurable.limUnder fun m ↦
      ((measurable_prmVecSum (MeasurableSet.univ.prod (measurableSet_dyadicJumpTruncSet m))).sub
        measurable_const).stronglyMeasurable).measurable).add
      (measurable_prmVecSum (MeasurableSet.univ.prod measurableSet_closedBall.compl))
  have hae0 : ∀ᵐ ω ∂smallJumpPrmLaw (stableLikeLevyMeasure α κ),
      smallJumpProj ω ∈ smallJumpGoodSet ν₀ := by
    have hlaw0 := hasLaw_smallJumpProj hd hα0 hα2 hκ
    have hae := ae_mem_smallJumpGoodSet hsh.1 hsh.2.1
      (mul_nonneg (lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁).le hC₀_nn)
      (sub_pos.2 hα2) hshell
    have hqmp : QuasiMeasurePreserving smallJumpProj
        (smallJumpPrmLaw (stableLikeLevyMeasure α κ)) (smallJumpPrmLaw ν₀) :=
      ⟨measurable_smallJumpProj.aemeasurable, by rw [hlaw0.map_eq]⟩
    exact hqmp.tendsto_ae.eventually hae
  have hae1 : ∀ᵐ ω ∂smallJumpPrmLaw (stableLikeLevyMeasure α κ),
      largeJumpProj ω ∈ prmFiniteGoodSet := by
    have hlaw1 := hasLaw_largeJumpProj hd hα0 hα2 hκ
    have hae := ae_mem_prmFiniteGoodSet (largeJumpMeasure1 α κ)
    have hqmp : QuasiMeasurePreserving largeJumpProj
        (smallJumpPrmLaw (stableLikeLevyMeasure α κ)) (smallJumpPrmLaw (largeJumpMeasure1 α κ)) :=
      ⟨measurable_largeJumpProj.aemeasurable, by rw [hlaw1.map_eq]⟩
    exact hqmp.tendsto_ae.eventually hae
  refine (hres.comp φ hφm).congr fun j ↦ ?_
  filter_upwards [hae0, hae1] with ω hω0 hω1
  obtain ⟨N, hN⟩ := exists_nat_ge (t j.succ)
  have hs0 : 0 ≤ t j.castSucc := ht0.trans (ht (Fin.zero_le _))
  have hst : t j.castSucc ≤ t j.succ := ht (Fin.castSucc_le_succ j)
  have hlim := tendstoUniformlyOn_prmVecCompTrunc hω0 N
  have hpart0 : smallJumpLevyPath ν₀ (t j.succ) (smallJumpProj ω) -
        smallJumpLevyPath ν₀ (t j.castSucc) (smallJumpProj ω) =
      limUnder atTop fun m : ℕ ↦
        prmVecSum (univ ×ˢ dyadicJumpTruncSet m)
          (ω.restrict (Ioc (t j.castSucc) (t j.succ) ×ˢ univ)) -
          (t j.succ - t j.castSucc) • ∫ x in dyadicJumpTruncSet m, x ∂ν₀ := by
    refine (((hlim.tendsto_at ⟨hs0.trans hst, hN⟩).sub
        (hlim.tendsto_at ⟨hs0, hst.trans hN⟩)).congr fun m ↦ ?_).limUnder_eq.symm
    have hsub0 : prmVecCompTrunc ν₀ m (t j.succ) (smallJumpProj ω) -
          prmVecCompTrunc ν₀ m (t j.castSucc) (smallJumpProj ω) =
        prmVecSum (Ioc (t j.castSucc) (t j.succ) ×ˢ dyadicJumpTruncSet m) (smallJumpProj ω) -
          (t j.succ - t j.castSucc) • ∫ x in dyadicJumpTruncSet m, x ∂ν₀ := by
      have hs' := prmVecSum_Ioc_sub (measurableSet_dyadicJumpTruncSet m) hs0 hst
        (prmNormLinteg_ne_top_of_le hN (by
          induction m with
          | zero => simp [dyadicJumpTruncSet_zero]
          | succ k ih =>
            rw [dyadicJumpTruncSet_succ, prod_union,
              lintegral_union ((measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) N)).prod
                  (measurableSet_dyadicJumpShell k))
                (Set.disjoint_prod.2 (Or.inr (disjoint_dyadicJumpTruncSet_shell k)))]
            exact ENNReal.add_lt_top.2 ⟨ih, hω0.1 k N⟩))
      simp only [prmVecCompTrunc_def, prmVecCompBand_def, hs0, hs0.trans hst, ↓reduceIte, sub_smul]
      rw [← hs']; abel
    have hres_eq : (smallJumpProj ω).restrict
          (Ioc (t j.castSucc) (t j.succ) ×ˢ dyadicJumpTruncSet m) =
        (ω.restrict (Ioc (t j.castSucc) (t j.succ) ×ˢ univ)).restrict
          (univ ×ˢ dyadicJumpTruncSet m) := by
      dsimp [smallJumpProj]
      rw [Measure.restrict_restrict
          ((measurableSet_Ioc : MeasurableSet (Ioc (t j.castSucc) (t j.succ))).prod
            (measurableSet_dyadicJumpTruncSet m)),
        Measure.restrict_restrict
          (MeasurableSet.univ.prod (measurableSet_dyadicJumpTruncSet m)),
        Set.prod_inter_prod, Set.prod_inter_prod, inter_univ, inter_univ, univ_inter,
        inter_eq_left.2 (dyadicJumpTruncSet_subset_closedBall m)]
    rw [hsub0]
    congr 1; ext i; simp [prmCoordSum_def, prmCoordPos_def, prmCoordNeg_def, hres_eq]
  have hpart1 : prmFiniteJumpPath (t j.succ) (largeJumpProj ω) -
        prmFiniteJumpPath (t j.castSucc) (largeJumpProj ω) =
      prmVecSum (univ ×ˢ (closedBall (0 : Ed) 1)ᶜ)
        (ω.restrict (Ioc (t j.castSucc) (t j.succ) ×ˢ univ)) := by
    have hsub1 := prmVecSum_Ioc_sub MeasurableSet.univ hs0 hst
      (prmNormLinteg_ne_top_of_le hN (hω1 N))
    have hres_eq : (largeJumpProj ω).restrict
          (Ioc (t j.castSucc) (t j.succ) ×ˢ univ) =
        (ω.restrict (Ioc (t j.castSucc) (t j.succ) ×ˢ univ)).restrict
          (univ ×ˢ (closedBall (0 : Ed) 1)ᶜ) := by
      dsimp [largeJumpProj]
      rw [Measure.restrict_restrict (measurableSet_Ioc.prod .univ),
        Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_closedBall.compl),
        Set.prod_inter_prod, Set.prod_inter_prod, inter_univ, univ_inter, univ_inter, inter_univ]
    classical
    simp only [prmFiniteJumpPath_def, hω1, hs0, hs0.trans hst, and_self, ↓reduceIte, hsub1]
    ext i; simp [prmCoordSum_def, prmCoordPos_def, prmCoordNeg_def, hres_eq]
  dsimp only [Function.comp_apply, id_eq, velocityLevyPath]
  rw [add_sub_add_comm, show smallJumpMeasure0 α κ = ν₀ from rfl, hpart0, hpart1]

/-- **Lévy–Khintchine characteristic exponent** (`HasCharExponent`) of the full velocity Lévy
process `velocityLevyPath α κ` with respect to `kineticLevyExponent (stableLikeLevyMeasure α κ)`. -/
theorem hasCharExponent_velocityLevyPath (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) :
    HasCharExponent
      (@smallJumpPrmLaw d (stableLikeLevyMeasure α κ)
        (sigmaFinite_of_isLevyMeasure (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ)))
      (velocityLevyPath α κ)
      (kineticLevyExponent (stableLikeLevyMeasure α κ)) := by
  have := sigmaFinite_of_isLevyMeasure (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ)
  have := sigmaFinite_of_isLevyMeasure (isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ)
  have := largeJumpMeasure1_isFiniteMeasure hd hα0 hα2 hκ
  refine ⟨inferInstance, fun {t} ht ξ ↦ ?_⟩
  let P := smallJumpPrmLaw (stableLikeLevyMeasure α κ)
  have hsh := isLevyMeasure_and_shell_bound_smallJumpMeasure0 hd hα0 hα2 hκ.measurable_κ
    (lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁).le hκ.upper
  obtain ⟨C₀, hC₀_nn, hshell⟩ := hsh.2.2
  have hchar0 := (hasCharExponent_smallJumpLevyPath hsh.1 hsh.2.1
    (mul_nonneg (lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁).le hC₀_nn) (sub_pos.2 hα2) hshell).2 ht ξ
  have hcb1 : largeJumpMeasure1 α κ (closedBall (0 : Ed) 1) = 0 := by
    rw [largeJumpMeasure1_def, Measure.restrict_apply measurableSet_closedBall, inter_compl_self,
      measure_empty]
  have hchar1 := (hasCharExponent_prmFiniteJumpPath_of_closedBall_null
    (largeJumpMeasure1 α κ) hcb1).2 ht ξ
  let φ : Ed → ℂ := fun y ↦ Complex.exp (Complex.I * (⟪ξ, y⟫ : ℂ))
  have hφ_meas : Measurable φ :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).measurable
  let X₀ : Measure (ℝ × Ed) → Ed :=
    fun ω ↦ smallJumpLevyPath (smallJumpMeasure0 α κ) t (smallJumpProj ω)
  let X₁ : Measure (ℝ × Ed) → Ed := fun ω ↦ prmFiniteJumpPath t (largeJumpProj ω)
  have hind : IndepFun (φ ∘ X₀) (φ ∘ X₁) P :=
    (indepFun_smallJumpProj_largeJumpProj (stableLikeLevyMeasure α κ)).comp
      (hφ_meas.comp (measurable_smallJumpLevyPath (smallJumpMeasure0 α κ) t))
      (hφ_meas.comp (measurable_prmFiniteJumpPath t))
  have hi0 : Integrable (φ ∘ X₀) P :=
    Integrable.of_bound (hφ_meas.comp ((measurable_smallJumpLevyPath _ t).comp
      measurable_smallJumpProj)).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by dsimp [φ]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  have hi1 : Integrable (φ ∘ X₁) P :=
    Integrable.of_bound (hφ_meas.comp ((measurable_prmFiniteJumpPath t).comp
      measurable_largeJumpProj)).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by dsimp [φ]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  have hmul_eq : (fun ω ↦ Complex.exp (Complex.I * (⟪ξ, velocityLevyPath α κ t ω⟫ : ℂ))) =
      (φ ∘ X₀) * (φ ∘ X₁) := by
    ext ω; dsimp [φ, X₀, X₁, velocityLevyPath]
    rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hlaw0 := hasLaw_smallJumpProj hd hα0 hα2 hκ
  have hlaw1 := hasLaw_largeJumpProj hd hα0 hα2 hκ
  have heval0 : ∫ ω, (φ ∘ X₀) ω ∂P = Complex.exp (-(t : ℂ) *
      kineticLevyExponent (smallJumpMeasure0 α κ) ξ) := by
    let g0 : Measure (ℝ × Ed) → ℂ := φ ∘ smallJumpLevyPath (smallJumpMeasure0 α κ) t
    have hg0_int : Integrable g0 (P.map smallJumpProj) :=
      Integrable.of_bound
        (hφ_meas.comp
          (measurable_smallJumpLevyPath (smallJumpMeasure0 α κ) t)).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by
          dsimp [g0, φ]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
    have hm := integral_map (f := g0) hlaw0.aemeasurable hg0_int.aestronglyMeasurable
    rw [hlaw0.map_eq] at hm
    exact hm.symm.trans hchar0
  have heval1 : ∫ ω, (φ ∘ X₁) ω ∂P = Complex.exp (-(t : ℂ) *
      kineticLevyExponent (largeJumpMeasure1 α κ) ξ) := by
    let g1 : Measure (ℝ × Ed) → ℂ := φ ∘ prmFiniteJumpPath t
    have hg1_int : Integrable g1 (P.map largeJumpProj) :=
      Integrable.of_bound (hφ_meas.comp (measurable_prmFiniteJumpPath t)).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by
          dsimp [g1, φ]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
    have hm := integral_map (f := g1) hlaw1.aemeasurable hg1_int.aestronglyMeasurable
    rw [hlaw1.map_eq] at hm
    exact hm.symm.trans hchar1
  rw [hmul_eq, hind.integral_mul_eq_mul_integral hi0.aestronglyMeasurable hi1.aestronglyMeasurable,
    heval0, heval1, ← Complex.exp_add]
  congr 1
  have hν_int : Integrable (fun x : Ed ↦ 1 - Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) +
      (closedBall (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ξ, y⟫ : ℂ)) x)
      (stableLikeLevyMeasure α κ) :=
    integrable_kineticLevyIntegrand (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ) ξ
  rw [← smallJumpMeasure0_add_largeJumpMeasure1 α κ] at hν_int
  rw [← smallJumpMeasure0_add_largeJumpMeasure1 α κ,
    kineticLevyExponent_def (smallJumpMeasure0 α κ + largeJumpMeasure1 α κ),
    integral_add_measure (hν_int.mono_measure (Measure.le_add_right le_rfl))
      (hν_int.mono_measure (Measure.le_add_left le_rfl)),
    ← kineticLevyExponent_def, ← kineticLevyExponent_def]
  ring

/-- **Lemma 2.1** instantiated on the canonical full
kinetic Lévy process `kineticPath (velocityLevyPath α κ · ω) t`. -/
theorem charFun_kineticPath_velocityLevyPath (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {t : ℝ} (ht : 0 ≤ t) (w : PhaseSpace d) :
    charFun ((@smallJumpPrmLaw d (stableLikeLevyMeasure α κ)
        (sigmaFinite_of_isLevyMeasure (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ))).map
        (fun ω ↦ kineticPath (fun s ↦ velocityLevyPath α κ s ω) t)) w =
      Complex.exp (-kineticFourierExponent (stableLikeLevyMeasure α κ) t w) := by
  have := sigmaFinite_of_isLevyMeasure (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ)
  have hm_kin : Measurable fun ω ↦ kineticPath (fun s ↦ velocityLevyPath α κ s ω) t := by
    have heq : (fun ω ↦ kineticPath (fun s ↦ velocityLevyPath α κ s ω) t) =
        fun ω ↦ kineticPath
          (fun s ↦ smallJumpLevyPath (smallJumpMeasure0 α κ) s (smallJumpProj ω)) t +
          kineticPath (fun s ↦ prmFiniteJumpPath s (largeJumpProj ω)) t :=
      funext (kineticPath_velocityLevyPath_eq α κ ht)
    rw [heq]
    exact ((measurable_kineticPath_smallJumpLevyPath _ ht).comp measurable_smallJumpProj).add
      ((measurable_kineticPath_prmFiniteJumpPath ht).comp measurable_largeJumpProj)
  rw [charFun_apply, integral_map hm_kin.aemeasurable (by fun_prop)]
  have h1 := charFun_kineticPath_of_hasCharExponent
    (hasCharExponent_velocityLevyPath hd hα0 hα2 hκ)
    (continuous_kineticLevyExponent (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ))
    (iIndepFun_velocityLevyPath_increments hd hα0 hα2 hκ)
    (ae_of_all _ (isCadlag_velocityLevyPath α κ))
    (measurable_velocityLevyPath α κ)
    (phasePos w) (phaseVel w) ht
  rw [kineticFourierExponent_def, ← h1]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [phaseVec_phasePos_phaseVel, real_inner_comm _ w, mul_comm _ Complex.I]

/-- **Lemma 2.1** instantiated on any canonical small-jump kinetic Lévy process
`kineticPath (smallJumpLevyPath ν · ω) t`. -/
theorem charFun_kineticPath_smallJumpLevyPath {ν : Measure Ed} [SigmaFinite ν]
    (hν : IsLevyMeasure ν) (hsupp : ν (closedBall (0 : Ed) 1)ᶜ = 0)
    {C_ν δ : ℝ} (hC_ν : 0 ≤ C_ν) (hδ : 0 < δ)
    (hshell : ∀ k : ℕ, ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂ν ≤ C_ν * ((2 : ℝ)⁻¹ ^ k) ^ δ)
    {t : ℝ} (ht : 0 ≤ t) (w : PhaseSpace d) :
    charFun ((smallJumpPrmLaw ν).map
        (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath ν s ω) t)) w =
      Complex.exp (-kineticFourierExponent ν t w) := by
  rw [charFun_apply, integral_map (measurable_kineticPath_smallJumpLevyPath ν ht).aemeasurable
    (by fun_prop)]
  have h1 := charFun_kineticPath_of_hasCharExponent
    (hasCharExponent_smallJumpLevyPath hν hsupp hC_ν hδ hshell)
    (continuous_kineticLevyExponent hν)
    (iIndepFun_smallJumpLevyPath_increments hν hsupp hC_ν hδ hshell)
    (ae_of_all _ (isCadlag_smallJumpLevyPath ν))
    (measurable_smallJumpLevyPath ν)
    (phasePos w) (phaseVel w) ht
  rw [kineticFourierExponent_def, ← h1]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [phaseVec_phasePos_phaseVel, real_inner_comm _ w, mul_comm _ Complex.I]

/-- **Lemma 2.1** instantiated on `kineticPath (prmFiniteJumpPath · ω) t` when
`∫ y in closedBall 0 1, y ∂μ_fin = 0`. -/
theorem charFun_kineticPath_prmFiniteJumpPath (μ_fin : Measure Ed) [IsFiniteMeasure μ_fin]
    (hzero : ∫ y in closedBall (0 : Ed) 1, y ∂μ_fin = 0) (hν : IsLevyMeasure μ_fin)
    {t : ℝ} (ht : 0 ≤ t) (w : PhaseSpace d) :
    charFun ((smallJumpPrmLaw μ_fin).map
        (fun ω ↦ kineticPath (fun s ↦ prmFiniteJumpPath s ω) t)) w =
      Complex.exp (-kineticFourierExponent μ_fin t w) := by
  rw [charFun_apply, integral_map (measurable_kineticPath_prmFiniteJumpPath ht).aemeasurable
    (by fun_prop)]
  have h1 := charFun_kineticPath_of_hasCharExponent
    (hasCharExponent_prmFiniteJumpPath_kineticLevyExponent μ_fin hzero)
    (continuous_kineticLevyExponent hν)
    (iIndepFun_prmFiniteJumpPath_increments μ_fin)
    (ae_of_all _ isCadlag_prmFiniteJumpPath)
    measurable_prmFiniteJumpPath
    (phasePos w) (phaseVel w) ht
  rw [kineticFourierExponent_def, ← h1]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [phaseVec_phasePos_phaseVel, real_inner_comm _ w, mul_comm _ Complex.I]

/-- General characteristic-function criterion for convolution of finite measures on
`PhaseSpace d`. -/
theorem kineticLaw_conv_of_charFun {μ₁ μ₂ μ₃ : Measure (PhaseSpace d)}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure μ₃]
    {φ₁ φ₂ : PhaseSpace d → ℂ}
    (h₁ : ∀ w, charFun μ₁ w = Complex.exp (-φ₁ w))
    (h₂ : ∀ w, charFun μ₂ w = Complex.exp (-φ₂ w))
    (h₃ : ∀ w, charFun μ₃ w = Complex.exp (-(φ₁ w + φ₂ w))) :
    μ₃ = μ₁ ∗ μ₂ := by
  refine Measure.ext_of_charFun <| funext fun w ↦ ?_
  rw [charFun_conv, h₁ w, h₂ w, h₃ w, ← Complex.exp_add, neg_add]

private lemma kineticFourierExponent_add_measure {ν₁ ν₂ : Measure Ed}
    (h₁ : IsLevyMeasure ν₁) (h₂ : IsLevyMeasure ν₂) {t : ℝ} (_ht : 0 ≤ t) (w : PhaseSpace d) :
    kineticFourierExponent (ν₁ + ν₂) t w =
      kineticFourierExponent ν₁ t w + kineticFourierExponent ν₂ t w := by
  have hψ_add : ∀ ζ : Ed, kineticLevyExponent (ν₁ + ν₂) ζ =
      kineticLevyExponent ν₁ ζ + kineticLevyExponent ν₂ ζ := fun ζ ↦ by
    rw [kineticLevyExponent_def,
      integral_add_measure (integrable_kineticLevyIntegrand h₁ ζ)
        (integrable_kineticLevyIntegrand h₂ ζ),
      ← kineticLevyExponent_def, ← kineticLevyExponent_def]
  simp_rw [kineticFourierExponent_def, hψ_add]
  exact intervalIntegral.integral_add
    (((continuous_kineticLevyExponent h₁).comp
      (by fun_prop : Continuous fun s : ℝ ↦ s • phasePos w + phaseVel w)).intervalIntegrable 0 t)
    (((continuous_kineticLevyExponent h₂).comp
      (by fun_prop : Continuous fun s : ℝ ↦ s • phasePos w + phaseVel w)).intervalIntegrable 0 t)

/-- **Full Lévy–Itô kinetic law convolution**:
the law of $Z_t$ equals the convolution of the law of $Z_t^{(0)}$ and the law of $Z_t^{(1)}$. -/
theorem kineticLaw_velocityLevyPath_eq_conv (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {t : ℝ} (ht : 0 ≤ t) :
    (@smallJumpPrmLaw d (stableLikeLevyMeasure α κ)
        (sigmaFinite_of_isLevyMeasure (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ))).map
        (fun ω ↦ kineticPath (fun s ↦ velocityLevyPath α κ s ω) t) =
      ((@smallJumpPrmLaw d (smallJumpMeasure0 α κ)
          (sigmaFinite_of_isLevyMeasure (isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ))).map
          (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath (smallJumpMeasure0 α κ) s ω) t)) ∗
        ((@smallJumpPrmLaw d (largeJumpMeasure1 α κ)
            (largeJumpMeasure1_isFiniteMeasure hd hα0 hα2 hκ).toSigmaFinite).map
          (fun ω ↦ kineticPath (fun s ↦ prmFiniteJumpPath s ω) t)) := by
  have := sigmaFinite_of_isLevyMeasure (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ)
  have := sigmaFinite_of_isLevyMeasure (isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ)
  have := largeJumpMeasure1_isFiniteMeasure hd hα0 hα2 hκ
  have hsh := isLevyMeasure_and_shell_bound_smallJumpMeasure0 hd hα0 hα2 hκ.measurable_κ
    (lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁).le hκ.upper
  obtain ⟨C₀, hC₀_nn, hshell⟩ := hsh.2.2
  have hm0 := measurable_kineticPath_smallJumpLevyPath (smallJumpMeasure0 α κ) ht
  have hm1 := measurable_kineticPath_prmFiniteJumpPath (d := d) ht
  have hm_full : Measurable fun ω ↦ kineticPath (fun s ↦ velocityLevyPath α κ s ω) t := by
    rw [funext (kineticPath_velocityLevyPath_eq α κ ht)]
    exact (hm0.comp measurable_smallJumpProj).add (hm1.comp measurable_largeJumpProj)
  have : IsProbabilityMeasure ((smallJumpPrmLaw (stableLikeLevyMeasure α κ)).map
      (fun ω ↦ kineticPath (fun s ↦ velocityLevyPath α κ s ω) t)) :=
    ⟨by rw [Measure.map_apply hm_full .univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ((smallJumpPrmLaw (smallJumpMeasure0 α κ)).map
      (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath (smallJumpMeasure0 α κ) s ω) t)) :=
    ⟨by rw [Measure.map_apply hm0 .univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ((smallJumpPrmLaw (largeJumpMeasure1 α κ)).map
      (fun ω ↦ kineticPath (fun s ↦ prmFiniteJumpPath s ω) t)) :=
    ⟨by rw [Measure.map_apply hm1 .univ, preimage_univ, measure_univ]⟩
  have hcb0 : ∫ y in closedBall (0 : Ed) 1, y ∂largeJumpMeasure1 α κ = 0 := by
    rw [Measure.restrict_eq_zero.2 (by
      rw [largeJumpMeasure1_def, Measure.restrict_apply measurableSet_closedBall,
        inter_compl_self, measure_empty]), integral_zero_measure]
  refine kineticLaw_conv_of_charFun
    (fun w ↦ charFun_kineticPath_smallJumpLevyPath hsh.1 hsh.2.1
      (mul_nonneg (lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁).le hC₀_nn)
      (sub_pos.2 hα2) hshell ht w)
    (fun w ↦ charFun_kineticPath_prmFiniteJumpPath (largeJumpMeasure1 α κ) hcb0
      (isLevyMeasure_largeJumpMeasure1 hd hα0 hα2 hκ) ht w)
    (fun w ↦ ?_)
  rw [charFun_kineticPath_velocityLevyPath hd hα0 hα2 hκ ht w,
    ← smallJumpMeasure0_add_largeJumpMeasure1 α κ,
    kineticFourierExponent_add_measure (isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ)
      (isLevyMeasure_largeJumpMeasure1 hd hα0 hα2 hκ) ht w]

/-- **Lemma 2.5 small-jump radius splitting** ($\nu^{(0)} = \nu^{(0)}|_{\{\|x\|\le r_0\}} +
\nu^{(0)}|_{\{r_0 < \|x\| \le 1\}}$ for $0 < r_0$, e.g. $r_0 = 1/3$). -/
theorem kineticLaw_smallJump_split_radius (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    let ν₀ := smallJumpMeasure0 α κ
    let ν₀₀ := ν₀.restrict (closedBall (0 : Ed) r₀)
    let ν₀₁ := ν₀.restrict {x : Ed | r₀ < ‖x‖}
    let inst₀ : SigmaFinite ν₀ :=
      sigmaFinite_of_isLevyMeasure (isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ)
    let inst₀₀ : SigmaFinite ν₀₀ := sigmaFinite_of_isLevyMeasure
      ⟨le_antisymm ((Measure.restrict_apply_le _ _).trans
          (isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ).1.le) bot_le,
        (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt
          (isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ).2⟩
    let inst₀₁ : IsFiniteMeasure ν₀₁ :=
      ⟨lt_of_le_of_lt (by dsimp [ν₀₁, ν₀]; rw [Measure.restrict_apply_univ, smallJumpMeasure0_def]
                          exact Measure.restrict_apply_le _ _)
        (measure_norm_gt_lt_top_of_isLevyMeasure
          (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ) hr₀)⟩
    (@smallJumpPrmLaw d ν₀ inst₀).map
        (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) 1) =
      ((@smallJumpPrmLaw d ν₀₀ inst₀₀).map
          (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath ν₀₀ s ω) 1)) ∗
        ((@smallJumpPrmLaw d ν₀₁ inst₀₁.toSigmaFinite).map
          (fun ω ↦ kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1)) := by
  let ν₀ := smallJumpMeasure0 α κ
  let ν₀₀ := ν₀.restrict (closedBall (0 : Ed) r₀)
  let ν₀₁ := ν₀.restrict {x : Ed | r₀ < ‖x‖}
  have hL0 := isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ
  have hL00 : IsLevyMeasure ν₀₀ :=
    ⟨le_antisymm ((Measure.restrict_apply_le _ _).trans hL0.1.le) bot_le,
      (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hL0.2⟩
  have hL01 : IsLevyMeasure ν₀₁ :=
    ⟨le_antisymm ((Measure.restrict_apply_le _ _).trans hL0.1.le) bot_le,
      (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hL0.2⟩
  have := sigmaFinite_of_isLevyMeasure hL0
  have := sigmaFinite_of_isLevyMeasure hL00
  have : IsFiniteMeasure ν₀₁ :=
    ⟨lt_of_le_of_lt (by dsimp [ν₀₁, ν₀]; rw [Measure.restrict_apply_univ, smallJumpMeasure0_def]
                        exact Measure.restrict_apply_le _ _)
      (measure_norm_gt_lt_top_of_isLevyMeasure
        (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ) hr₀)⟩
  have hsh := isLevyMeasure_and_shell_bound_smallJumpMeasure0 hd hα0 hα2 hκ.measurable_κ
    (lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁).le hκ.upper
  obtain ⟨C₀, hC₀_nn, hshell⟩ := hsh.2.2
  have hsupp00 : ν₀₀ (closedBall (0 : Ed) 1)ᶜ = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans hsh.2.1.le) bot_le
  have hshell00 : ∀ k : ℕ, ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂ν₀₀ ≤
      (hκ.κ₁ * C₀) * ((2 : ℝ)⁻¹ ^ k) ^ (2 - α) := fun k ↦ by
    have hle : ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂ν₀₀ ≤
        ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂ν₀ := by
      have hsq := integrable_norm_sq_of_isLevyMeasure_closedBall hL0 hsh.2.1
      rw [← integral_indicator (measurableSet_dyadicJumpShell k),
        ← integral_indicator (measurableSet_dyadicJumpShell k)]
      exact integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)
        (hsq.indicator (measurableSet_dyadicJumpShell k))
    exact hle.trans (hshell k)
  have : IsProbabilityMeasure ((smallJumpPrmLaw ν₀).map
      (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) 1)) :=
    ⟨by rw [Measure.map_apply (measurable_kineticPath_smallJumpLevyPath ν₀ zero_le_one) .univ,
        preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ((smallJumpPrmLaw ν₀₀).map
      (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath ν₀₀ s ω) 1)) :=
    ⟨by rw [Measure.map_apply (measurable_kineticPath_smallJumpLevyPath ν₀₀ zero_le_one) .univ,
        preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ((smallJumpPrmLaw ν₀₁).map
      (fun ω ↦ kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1)) :=
    ⟨by rw [Measure.map_apply (measurable_kineticPath_prmFiniteJumpPath zero_le_one) .univ,
        preimage_univ, measure_univ]⟩
  have hcompl : (closedBall (0 : Ed) r₀)ᶜ = {x : Ed | r₀ < ‖x‖} := by
    ext x; simp [Metric.mem_closedBall, dist_zero_right]
  have hsum_meas : ν₀₀ + ν₀₁ = ν₀ := by
    dsimp [ν₀₀, ν₀₁]
    rw [← hcompl]
    exact Measure.restrict_add_restrict_compl measurableSet_closedBall
  have hchar_ann := hasCharExponent_prmFiniteJumpPath_annulus hd hα0 hα2 hκ hr₀
  refine kineticLaw_conv_of_charFun (φ₂ := kineticFourierExponent ν₀₁ 1)
    (fun w ↦ charFun_kineticPath_smallJumpLevyPath hL00 hsupp00
      (mul_nonneg (lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁).le hC₀_nn) (sub_pos.2 hα2)
      hshell00 zero_le_one w)
    (fun w ↦ by
      rw [charFun_apply, integral_map
        (measurable_kineticPath_prmFiniteJumpPath zero_le_one).aemeasurable (by fun_prop)]
      have h1 := charFun_kineticPath_of_hasCharExponent hchar_ann
        (continuous_kineticLevyExponent hL01)
        (iIndepFun_prmFiniteJumpPath_increments ν₀₁) (ae_of_all _ isCadlag_prmFiniteJumpPath)
        measurable_prmFiniteJumpPath (phasePos w) (phaseVel w) zero_le_one
      rw [kineticFourierExponent_def, ← h1]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [phaseVec_phasePos_phaseVel, real_inner_comm _ w, mul_comm _ Complex.I])
    (fun w ↦ ?_)
  rw [charFun_kineticPath_smallJumpLevyPath hL0 hsh.2.1
      (mul_nonneg (lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁).le hC₀_nn) (sub_pos.2 hα2)
      hshell zero_le_one w,
    show smallJumpMeasure0 α κ = ν₀₀ + ν₀₁ from hsum_meas.symm,
    kineticFourierExponent_add_measure hL00 hL01 zero_le_one w]

/-- **Lemma 2.6 kernel decomposition** ($\nu^{(0)} = \nu_{0,0} + \nu_{0,1}$ with
$\nu_{0,0} = \mathrm{smallJumpMeasure0}\,\alpha\,1$ and
$\nu_{0,1} = \mathrm{smallJumpMeasure0}\,\alpha\,(\kappa - 1)$ when $1 \le \kappa_0$). -/
theorem kineticLaw_smallJump_split_kernel (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) (hκ₀ : 1 ≤ hκ.κ₀) :
    let ν₀ := smallJumpMeasure0 α κ
    let ν₀₀ := smallJumpMeasure0 α (fun _ : Ed ↦ (1 : ℝ))
    let ν₀₁ := smallJumpMeasure0 α (fun x : Ed ↦ κ x - 1)
    let hsh0 := isLevyMeasure_and_shell_bound_smallJumpMeasure0 hd hα0 hα2 hκ.measurable_κ
      (lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁).le hκ.upper
    let hsh00 := isLevyMeasure_and_shell_bound_smallJumpMeasure0 hd hα0 hα2 measurable_const
      zero_le_one (fun _ ↦ le_rfl)
    let hsh01 := isLevyMeasure_and_shell_bound_smallJumpMeasure0 hd hα0 hα2
      (g := fun x : Ed ↦ κ x - 1) (hκ.measurable_κ.sub measurable_const)
      (by linarith [hκ.κ₀_le_κ₁] : 0 ≤ hκ.κ₁) (fun x ↦ by linarith [hκ.upper x])
    (@smallJumpPrmLaw d ν₀ (sigmaFinite_of_isLevyMeasure hsh0.1)).map
        (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) 1) =
      ((@smallJumpPrmLaw d ν₀₀ (sigmaFinite_of_isLevyMeasure hsh00.1)).map
          (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath ν₀₀ s ω) 1)) ∗
        ((@smallJumpPrmLaw d ν₀₁ (sigmaFinite_of_isLevyMeasure hsh01.1)).map
          (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1)) := by
  let ν₀ := smallJumpMeasure0 α κ
  let ν₀₀ := smallJumpMeasure0 α (fun _ : Ed ↦ (1 : ℝ))
  let ν₀₁ := smallJumpMeasure0 α (fun x : Ed ↦ κ x - 1)
  have hsh0 := isLevyMeasure_and_shell_bound_smallJumpMeasure0 hd hα0 hα2 hκ.measurable_κ
    (lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁).le hκ.upper
  have hsh00 := isLevyMeasure_and_shell_bound_smallJumpMeasure0 hd hα0 hα2 measurable_const
    zero_le_one (fun _ ↦ le_rfl)
  have hsh01 := isLevyMeasure_and_shell_bound_smallJumpMeasure0 hd hα0 hα2
    (g := fun x : Ed ↦ κ x - 1) (hκ.measurable_κ.sub measurable_const)
    (by linarith [hκ.κ₀_le_κ₁] : 0 ≤ hκ.κ₁) (fun x ↦ by linarith [hκ.upper x])
  have := sigmaFinite_of_isLevyMeasure hsh0.1
  have := sigmaFinite_of_isLevyMeasure hsh00.1
  have := sigmaFinite_of_isLevyMeasure hsh01.1
  obtain ⟨C₀, hC₀, hs0⟩ := hsh0.2.2
  obtain ⟨C₀₀, hC₀₀, hs00⟩ := hsh00.2.2
  obtain ⟨C₀₁, hC₀₁, hs01⟩ := hsh01.2.2
  have : IsProbabilityMeasure ((smallJumpPrmLaw ν₀).map
      (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) 1)) :=
    ⟨by rw [Measure.map_apply (measurable_kineticPath_smallJumpLevyPath ν₀ zero_le_one) .univ,
        preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ((smallJumpPrmLaw ν₀₀).map
      (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath ν₀₀ s ω) 1)) :=
    ⟨by rw [Measure.map_apply (measurable_kineticPath_smallJumpLevyPath ν₀₀ zero_le_one) .univ,
        preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ((smallJumpPrmLaw ν₀₁).map
      (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1)) :=
    ⟨by rw [Measure.map_apply (measurable_kineticPath_smallJumpLevyPath ν₀₁ zero_le_one) .univ,
        preimage_univ, measure_univ]⟩
  have hadd_meas : ν₀₀ + ν₀₁ = ν₀ := by
    ext s hs
    have hd1 : Measurable fun w : Ed ↦
        ENNReal.ofReal (if w = 0 then 0 else (1 : ℝ) * ‖w‖ ^ (-(d + α : ℝ))) :=
      Measurable.ennreal_ofReal (Measurable.ite (measurableSet_singleton 0) measurable_const
        (measurable_const.mul (continuous_norm.measurable.pow_const _)))
    have hd2 : Measurable fun w : Ed ↦
        ENNReal.ofReal (if w = 0 then 0 else (κ w - 1) * ‖w‖ ^ (-(d + α : ℝ))) :=
      Measurable.ennreal_ofReal (Measurable.ite (measurableSet_singleton 0) measurable_const
        ((hκ.measurable_κ.sub measurable_const).mul (continuous_norm.measurable.pow_const _)))
    dsimp [ν₀₀, ν₀₁, ν₀]
    rw [add_apply, smallJumpMeasure0_def, smallJumpMeasure0_def, smallJumpMeasure0_def,
      Measure.restrict_apply hs, Measure.restrict_apply hs, Measure.restrict_apply hs,
      stableLikeLevyMeasure_def, stableLikeLevyMeasure_def, stableLikeLevyMeasure_def,
      withDensity_apply _ (hs.inter measurableSet_closedBall),
      withDensity_apply _ (hs.inter measurableSet_closedBall),
      withDensity_apply _ (hs.inter measurableSet_closedBall),
      ← lintegral_add_left hd1]
    refine setLIntegral_congr_fun (hs.inter measurableSet_closedBall) fun w _ ↦ ?_
    by_cases hw : w = 0
    · simp [hw]
    · have h1_nn : 0 ≤ (1 : ℝ) * ‖w‖ ^ (-(d + α : ℝ)) := by positivity
      have h2_nn : 0 ≤ (κ w - 1) * ‖w‖ ^ (-(d + α : ℝ)) :=
        mul_nonneg (sub_nonneg.2 (hκ₀.trans (hκ.lower w))) (Real.rpow_nonneg (norm_nonneg w) _)
      simp only [hw, ↓reduceIte, ← ENNReal.ofReal_add h1_nn h2_nn]
      congr 1; ring
  refine kineticLaw_conv_of_charFun
    (fun w ↦ charFun_kineticPath_smallJumpLevyPath hsh00.1 hsh00.2.1 (by positivity)
      (sub_pos.2 hα2) hs00 zero_le_one w)
    (fun w ↦ charFun_kineticPath_smallJumpLevyPath hsh01.1 hsh01.2.1
      (mul_nonneg (by linarith [hκ.κ₀_le_κ₁]) hC₀₁) (sub_pos.2 hα2) hs01 zero_le_one w)
    (fun w ↦ ?_)
  have hchar0_w := charFun_kineticPath_smallJumpLevyPath hsh0.1 hsh0.2.1
    (mul_nonneg (lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁).le hC₀) (sub_pos.2 hα2) hs0 zero_le_one w
  change charFun ((smallJumpPrmLaw ν₀).map
      (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) 1)) w =
    Complex.exp (-kineticFourierExponent ν₀ 1 w) at hchar0_w
  rw [hchar0_w, ← hadd_meas]
  exact congrArg (fun z ↦ Complex.exp (-z)) (kineticFourierExponent_add_measure hsh00.1 hsh01.1
    zero_le_one w)

/-- **Lemma 2.5 half-time Markov shear convolution**:
$\mathrm{Law}(Z_1^{(0)}) =
  \mathrm{Law}(Z_{1/2}^{(0)}) * (\theta_{1/2})_\# \mathrm{Law}(Z_{1/2}^{(0)})$. -/
theorem kineticLaw_smallJump_half_time_conv {ν : Measure Ed} [SigmaFinite ν]
    (hν : IsLevyMeasure ν) (hsupp : ν (closedBall (0 : Ed) 1)ᶜ = 0)
    {C_ν δ : ℝ} (hC_ν : 0 ≤ C_ν) (hδ : 0 < δ)
    (hshell : ∀ k : ℕ, ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂ν ≤ C_ν * ((2 : ℝ)⁻¹ ^ k) ^ δ) :
    let μ_half := (smallJumpPrmLaw ν).map
      (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath ν s ω) (1 / 2 : ℝ))
    (smallJumpPrmLaw ν).map (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath ν s ω) 1) =
      μ_half ∗ (μ_half.map (galileanShift (1 / 2 : ℝ))) := by
  intro μ_half
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have : IsProbabilityMeasure ((smallJumpPrmLaw ν).map
      (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath ν s ω) 1)) :=
    ⟨by rw [Measure.map_apply (measurable_kineticPath_smallJumpLevyPath ν zero_le_one) .univ,
        preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure μ_half :=
    ⟨by rw [Measure.map_apply (measurable_kineticPath_smallJumpLevyPath ν h12) .univ,
        preimage_univ, measure_univ]⟩
  have hgs_meas : Measurable (galileanShift (d := d) (1 / 2 : ℝ)) :=
    Measurable.phaseVec
      (phasePosCLM d |>.continuous.measurable.add
        ((phaseVelCLM d |>.continuous.measurable).const_smul (1 / 2 : ℝ)))
      (phaseVelCLM d |>.continuous.measurable)
  have : IsProbabilityMeasure (μ_half.map (galileanShift (1 / 2 : ℝ))) :=
    ⟨by rw [Measure.map_apply hgs_meas .univ, preimage_univ, measure_univ]⟩
  refine kineticLaw_conv_of_charFun
    (fun w ↦ charFun_kineticPath_smallJumpLevyPath hν hsupp hC_ν hδ hshell h12 w)
    (φ₂ := fun w ↦ kineticFourierExponent ν (1 / 2 : ℝ)
      (phaseVec (phasePos w) ((1 / 2 : ℝ) • phasePos w + phaseVel w)))
    (fun w ↦ ?_)
    (fun w ↦ ?_)
  · rw [charFun_apply, integral_map hgs_meas.aemeasurable (by fun_prop)]
    have hinner : ∀ z : PhaseSpace d,
        ⟪galileanShift (1 / 2 : ℝ) z, w⟫ =
          ⟪z, phaseVec (phasePos w) ((1 / 2 : ℝ) • phasePos w + phaseVel w)⟫ := fun z ↦ by
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      simp only [galileanShift_def, phaseVec_def, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, phasePos_def, phaseVel_def]
      ring
    simp_rw [hinner, ← charFun_apply]
    exact charFun_kineticPath_smallJumpLevyPath hν hsupp hC_ν hδ hshell h12 _
  · rw [charFun_kineticPath_smallJumpLevyPath hν hsupp hC_ν hδ hshell zero_le_one w]
    congr 2
    have hcont := continuous_kineticLevyExponent hν
    have hint : ∀ a b : ℝ, IntervalIntegrable
        (fun s : ℝ ↦ kineticLevyExponent ν (s • phasePos w + phaseVel w)) volume a b :=
      fun a b ↦ (hcont.comp
        (by fun_prop : Continuous fun s : ℝ ↦ s • phasePos w + phaseVel w)).intervalIntegrable a b
    rw [kineticFourierExponent_def, kineticFourierExponent_def, kineticFourierExponent_def,
      ← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 2)) (hint (1 / 2) 1)]
    congr 1
    have hshift := intervalIntegral.integral_comp_add_right
      (fun s : ℝ ↦ kineticLevyExponent ν (s • phasePos w + phaseVel w)) (1 / 2 : ℝ)
      (a := 0) (b := 1 / 2)
    rw [zero_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [phasePos_phaseVec, phaseVel_phaseVec, add_smul]
    congr 1; abel

/-- **Anisotropic kinetic scaling in law** on `PhaseSpace d`:
$(\mathbb{T}_\lambda^\alpha)_\# \mathrm{Law}(Z_{\lambda t}^\nu) = \mathrm{Law}(Z_t^{\nu_\lambda})$
for all $\lambda > 0$ and $t \ge 0$. -/
theorem kineticLaw_velocityLevyPath_scaled (hd : 1 ≤ d) {α lam : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) (hlam : 0 < lam) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    {t : ℝ} (ht : 0 ≤ t) :
    ((@smallJumpPrmLaw d (stableLikeLevyMeasure α κ)
        (sigmaFinite_of_isLevyMeasure (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ))).map
        (fun ω ↦ kineticPath (fun s ↦ velocityLevyPath α κ s ω) (lam * t))).map
        (kineticScale α lam) =
      (@smallJumpPrmLaw d (stableLikeLevyMeasure α (scaledKernel α lam κ))
        (sigmaFinite_of_isLevyMeasure (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2
          (isStableLikeKernel_scaledKernel (α := α) hlam hκ)))).map
        (fun ω ↦ kineticPath
          (fun s ↦ velocityLevyPath α (scaledKernel α lam κ) s ω) t) := by
  let hκ_sc := isStableLikeKernel_scaledKernel (α := α) hlam hκ
  have := sigmaFinite_of_isLevyMeasure (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ)
  have := sigmaFinite_of_isLevyMeasure (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ_sc)
  have hm_kin1 : Measurable fun ω ↦
      kineticPath (fun s ↦ velocityLevyPath α κ s ω) (lam * t) := by
    have hlt : 0 ≤ lam * t := mul_nonneg hlam.le ht
    rw [funext (kineticPath_velocityLevyPath_eq α κ hlt)]
    exact ((measurable_kineticPath_smallJumpLevyPath _ hlt).comp measurable_smallJumpProj).add
      ((measurable_kineticPath_prmFiniteJumpPath hlt).comp measurable_largeJumpProj)
  have hm_kin2 : Measurable fun ω ↦
      kineticPath (fun s ↦ velocityLevyPath α (scaledKernel α lam κ) s ω) t := by
    rw [funext (kineticPath_velocityLevyPath_eq α (scaledKernel α lam κ) ht)]
    exact ((measurable_kineticPath_smallJumpLevyPath _ ht).comp measurable_smallJumpProj).add
      ((measurable_kineticPath_prmFiniteJumpPath ht).comp measurable_largeJumpProj)
  have hm_sc : Measurable (kineticScale (d := d) α lam) := by
    rw [funext (kineticScale_def α lam)]
    exact Measurable.phaseVec (by fun_prop) (by fun_prop)
  have : IsProbabilityMeasure ((smallJumpPrmLaw (stableLikeLevyMeasure α κ)).map
      (fun ω ↦ kineticPath (fun s ↦ velocityLevyPath α κ s ω) (lam * t))) :=
    ⟨by rw [Measure.map_apply hm_kin1 .univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (((smallJumpPrmLaw (stableLikeLevyMeasure α κ)).map
      (fun ω ↦ kineticPath (fun s ↦ velocityLevyPath α κ s ω) (lam * t))).map
      (kineticScale α lam)) :=
    ⟨by rw [Measure.map_apply hm_sc .univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure
      ((smallJumpPrmLaw (stableLikeLevyMeasure α (scaledKernel α lam κ))).map
      (fun ω ↦ kineticPath (fun s ↦ velocityLevyPath α (scaledKernel α lam κ) s ω) t)) :=
    ⟨by rw [Measure.map_apply hm_kin2 .univ, preimage_univ, measure_univ]⟩
  refine Measure.ext_of_charFun <| funext fun w ↦ ?_
  rw [charFun_apply, integral_map hm_sc.aemeasurable (by fun_prop)]
  have hinner : ∀ z : PhaseSpace d,
      ⟪kineticScale α lam z, w⟫ = ⟪z, kineticScale α lam w⟫ := fun z ↦ by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp only [kineticScale_def, phaseVec_def, real_inner_smul_left, real_inner_smul_right,
      phasePos_def, phaseVel_def]
  simp_rw [hinner, ← charFun_apply]
  rw [charFun_kineticPath_velocityLevyPath hd hα0 hα2 hκ (mul_nonneg hlam.le ht)
      (kineticScale α lam w),
    charFun_kineticPath_velocityLevyPath hd hα0 hα2 hκ_sc ht w]
  congr 2
  by_cases ht0 : t = 0
  · subst ht0; simp
  · rw [kineticFourierExponent_def, kineticFourierExponent_def]
    have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := t)
      (f := fun u ↦ kineticLevyExponent (stableLikeLevyMeasure α κ)
        (u • phasePos (kineticScale α lam w) + phaseVel (kineticScale α lam w))) hlam.ne'
    rw [mul_zero] at hsub
    have hsub' : ∫ x in (0 : ℝ)..lam * t,
        kineticLevyExponent (stableLikeLevyMeasure α κ)
          (x • phasePos (kineticScale α lam w) + phaseVel (kineticScale α lam w)) =
        (lam : ℂ) * ∫ x in (0 : ℝ)..t,
          kineticLevyExponent (stableLikeLevyMeasure α κ)
            ((lam * x) • phasePos (kineticScale α lam w) + phaseVel (kineticScale α lam w)) := by
      rw [hsub, Complex.real_smul, Complex.ofReal_inv,
        mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hlam.ne')]
    rw [hsub', ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [kineticLevyExponent_scaled hd hα0 hα2 hlam hκ]
    congr 1
    simp only [phasePos_kineticScale, phaseVel_kineticScale, smul_add, smul_smul]
    have hc1 : lam ^ (1 / α) * (lam * s * lam ^ (-(1 / α) - 1)) = s := by
      calc lam ^ (1 / α) * (lam * s * lam ^ (-(1 / α) - 1))
          = s * (lam ^ (1 / α) * lam ^ (1 : ℝ) * lam ^ (-(1 / α) - 1)) := by
            rw [Real.rpow_one]; ring
        _ = s * lam ^ (1 / α + 1 + (-(1 / α) - 1)) := by
            rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]
        _ = s := by
            rw [show (1 / α : ℝ) + 1 + (-(1 / α) - 1) = 0 by ring, Real.rpow_zero, mul_one]
    have hc2 : lam ^ (1 / α) * lam ^ (-(1 / α)) = 1 := by
      rw [← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero]
    rw [hc1, hc2, one_smul]

end LevyItoAndLawConvolutions

end Papers.arxiv_2410_18614
