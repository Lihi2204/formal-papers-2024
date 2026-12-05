module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, Vitaly Volpert,
   "Solvability of some integro-differential equations with the logarithmic Laplacian",
   arXiv:2406.16126, https://arxiv.org/abs/2406.16126. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_16126/README.md.
-/

public import «Papers».arxiv_2406_16126.Defs
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Existence, Uniqueness, and Nontriviality of Solutions (Theorem 1)

This module formalizes Section 3 (`Proof of Theorem 1`) of Vitali Vougalter and Vitaly Volpert,
*Solvability of some integro-differential equations with the logarithmic Laplacian*
(`arXiv:2406.16126`).

## Main declarations

* `Papers.arxiv_2406_16126.nemytskiiL2`, `Papers.arxiv_2406_16126.coeFn_nemytskiiL2`,
  `Papers.arxiv_2406_16126.norm_nemytskiiL2_sub_le`: the nonlinear Nemytskii superposition
  operator $v \mapsto F(v(\cdot), \cdot)$ on $L^2(\mathbb{R}^d)$ and its global Lipschitz bound
  (`(\ref{lk1})`, `(\ref{Fumu})`).
* `Papers.arxiv_2406_16126.eq_zero_of_hom_logLaplacian`: absence of nontrivial square-integrable
  zero modes for the homogeneous equation $[\frac{1}{2}\ln(-\Delta)] w - a w = 0$ (`(\ref{hom})`).
* `Papers.arxiv_2406_16126.auxSolMap`,
  `Papers.arxiv_2406_16126.coeFn_bochnerPlancherelEquiv_auxSolMap`,
  `Papers.arxiv_2406_16126.auxSolMap_isAuxEquationSol`,
  `Papers.arxiv_2406_16126.unique_isAuxEquationSol`,
  `Papers.arxiv_2406_16126.norm_auxSolMap_le`,
  `Papers.arxiv_2406_16126.norm_auxSolMap_sub_le`: well-definedness, Fourier representation
  (`(\ref{f1})`), $L^2$ upper bound (`(\ref{l2nub})`), and contraction estimate (`(\ref{Tab})`)
  for the auxiliary solution map $t_a : L^2(\mathbb{R}^d) \to L^2(\mathbb{R}^d)$ (`(\ref{ae1})`).
* `Papers.arxiv_2406_16126.theorem1_one`, `Papers.arxiv_2406_16126.theorem1_high`:
  **Theorem 1** in dimensions $d = 1$ and $d \ge 2$ — unique fixed point $v_a \in L^2(\mathbb{R}^d)$
  solving (`(\ref{id1})`) and nontriviality when
  $\mathrm{supp}\widehat{F(0,x)} \cap \mathrm{supp}\widehat{G}$ has nonzero Lebesgue measure.

## Source correspondence

* `main.tex` (`arXiv:2406.16126`):
  * Homogeneous equation `(\ref{hom})`: `eq_zero_of_hom_logLaplacian`
  * Fourier formula `(\ref{f1})`: `coeFn_bochnerPlancherelEquiv_auxSolMap`
  * $L^2$ bound `(\ref{l2nub})`: `norm_auxSolMap_le`
  * Contraction bound `(\ref{Tab})`: `norm_auxSolMap_sub_le`
  * Theorem 1 (`(\ref{id1})`, `(\ref{ae1})`, `(\ref{or1})`, `(\ref{or2})`):
    `theorem1_one`, `theorem1_high`

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_16126

open MeasureTheory PaperLib.MeasureTheory Real Set Filter Complex
open scoped ENNReal FourierTransform InnerProductSpace

/-! ### 1. Nemytskii superposition operator $v \mapsto F(v(\cdot), \cdot)$ on $L^2(\mathbb{R}^d)$ -/

section Nemytskii

private lemma measurable_floor_real : Measurable (Int.floor : ℝ → ℤ) := by
  refine measurable_to_countable fun (y : ℝ) ↦ ?_
  have hpre : (Int.floor : ℝ → ℤ) ⁻¹' {Int.floor y} =
      Set.Ico ((Int.floor y : ℤ) : ℝ) (((Int.floor y : ℤ) : ℝ) + 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Int.floor_eq_iff, Set.mem_Ico]
  rw [hpre]
  exact measurableSet_Ico

private lemma measurable_comp_caratheodory {d : ℕ} {F : ℝ → Eucl d → ℝ} {l : ℝ}
    (hmeas : ∀ u : ℝ, Measurable (fun x : Eucl d ↦ F u x))
    (hlip : ∀ (u₁ u₂ : ℝ) (x : Eucl d), |F u₁ x - F u₂ x| ≤ l * |u₁ - u₂|)
    {w : Eucl d → ℝ} (hw : Measurable w) :
    Measurable (fun x : Eucl d ↦ F (w x) x) := by
  let q : ℕ → Eucl d → ℝ := fun n x ↦ ((Int.floor ((2 : ℝ) ^ n * w x) : ℤ) : ℝ) / (2 : ℝ) ^ n
  have hq_meas : ∀ n : ℕ, Measurable (fun x : Eucl d ↦ F (q n x) x) := by
    intro n
    let g : ℤ → Eucl d → ℝ := fun z x ↦ F ((z : ℝ) / (2 : ℝ) ^ n) x
    let idx : Eucl d → ℤ := fun x ↦ Int.floor ((2 : ℝ) ^ n * w x)
    have hidx : Measurable idx := measurable_floor_real.comp (measurable_const.mul hw)
    have hpiece : ∀ z : ℤ, Measurable (g z) := fun z ↦ hmeas ((z : ℝ) / (2 : ℝ) ^ n)
    intro s hs
    have hpre : (fun x : Eucl d ↦ F (q n x) x) ⁻¹' s =
        ⋃ z : ℤ, (idx ⁻¹' Set.singleton z) ∩ (g z ⁻¹' s) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hx
        exact ⟨idx x, rfl, hx⟩
      · rintro ⟨z, hz, hx⟩
        change g (idx x) x ∈ s
        rw [Set.mem_ofPred_eq] at hz
        rwa [hz]
    rw [hpre]
    exact MeasurableSet.iUnion fun z ↦
      (hidx (measurableSet_singleton z)).inter (hpiece z hs)
  refine measurable_of_tendsto_metrizable hq_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpow_pos : ∀ n : ℕ, (0 : ℝ) < (2 : ℝ) ^ n := fun n ↦ pow_pos (by norm_num) n
  have hdist_q : ∀ n : ℕ, |q n x - w x| ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    have hfl1 : ((Int.floor ((2 : ℝ) ^ n * w x) : ℤ) : ℝ) ≤ (2 : ℝ) ^ n * w x :=
      Int.floor_le _
    have hfl2 : (2 : ℝ) ^ n * w x - 1 < ((Int.floor ((2 : ℝ) ^ n * w x) : ℤ) : ℝ) :=
      Int.sub_one_lt_floor _
    have hdiv1 : q n x ≤ w x := (div_le_iff₀ (hpow_pos n)).mpr (by simpa [mul_comm] using hfl1)
    have hdiv2 : w x - (1 / 2 : ℝ) ^ n < q n x := by
      dsimp only [q]
      rw [one_div, inv_pow, sub_lt_iff_lt_add, ← one_div, ← add_div,
        lt_div_iff₀ (hpow_pos n)]
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hdiv1)]
    linarith
  let C : ℝ := max l 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right l 1)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hC_pos) (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  rw [Real.dist_eq]
  have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  calc |F (q n x) x - F (w x) x|
      ≤ l * |q n x - w x| := hlip (q n x) (w x) x
    _ ≤ C * (1 / 2 : ℝ) ^ n :=
        mul_le_mul (le_max_left l 1) (hdist_q n) (abs_nonneg _) hC_pos.le
    _ ≤ C * (1 / 2 : ℝ) ^ N := mul_le_mul_of_nonneg_left hpow_le hC_pos.le
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hN hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Under Assumption 1, `x ↦ F (v x) x` belongs to `L^2(\mathbb{R}^d)` for every
`v ∈ L^2(\mathbb{R}^d)` (`(\ref{ub1})`). -/
theorem memLp_two_nemytskii {d : ℕ} {F : ℝ → Eucl d → ℝ} {k l : ℝ} {h : Eucl d → ℝ}
    (hF : CaratheodoryLipschitzKernel d F k l h) (v : Lp ℝ 2 (volume : Measure (Eucl d))) :
    MemLp (fun x : Eucl d ↦ F (v x) x) 2 volume := by
  let w : Eucl d → ℝ := (Lp.aestronglyMeasurable v).mk (v : Eucl d → ℝ)
  have hw_meas : Measurable w := (Lp.aestronglyMeasurable v).measurable_mk
  have hw_ae : (v : Eucl d → ℝ) =ᵐ[volume] w := (Lp.aestronglyMeasurable v).ae_eq_mk
  have hF_meas : AEStronglyMeasurable (fun x : Eucl d ↦ F (v x) x) volume := by
    refine (measurable_comp_caratheodory hF.measurable_right hF.lipschitz_bound
      hw_meas).aestronglyMeasurable.congr ?_
    filter_upwards [hw_ae] with x hx
    rw [hx]
  have hdom : MemLp (fun x : Eucl d ↦ k * ‖(v : Eucl d → ℝ) x‖ + h x) 2 volume :=
    ((Lp.memLp v).norm.const_smul k).add hF.h_memLp
  refine hdom.mono' hF_meas (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact hF.growth_bound (v x) x

/-- The Nemytskii superposition operator `v ↦ F(v(·), ·)` on `L^2(\mathbb{R}^d)`. -/
def nemytskiiL2 {d : ℕ} (F : ℝ → Eucl d → ℝ) {k l : ℝ} {h : Eucl d → ℝ}
    (hF : CaratheodoryLipschitzKernel d F k l h) (v : Lp ℝ 2 (volume : Measure (Eucl d))) :
    Lp ℝ 2 (volume : Measure (Eucl d)) :=
  (memLp_two_nemytskii hF v).toLp (fun x : Eucl d ↦ F (v x) x)

/-- Almost-everywhere evaluation formula for `nemytskiiL2`. -/
theorem coeFn_nemytskiiL2 {d : ℕ} (F : ℝ → Eucl d → ℝ) {k l : ℝ} {h : Eucl d → ℝ}
    (hF : CaratheodoryLipschitzKernel d F k l h) (v : Lp ℝ 2 (volume : Measure (Eucl d))) :
    (⇑(nemytskiiL2 F hF v) : Eucl d → ℝ) =ᵐ[volume] fun x : Eucl d ↦ F (v x) x :=
  (memLp_two_nemytskii hF v).coeFn_toLp

/-- Global Lipschitz bound `‖F(v₁, ·) - F(v₂, ·)‖_{L^2} ≤ l ‖v₁ - v₂‖_{L^2}` (`(\ref{lk1})`,
`(\ref{Fumu})`). -/
theorem norm_nemytskiiL2_sub_le {d : ℕ} (F : ℝ → Eucl d → ℝ) {k l : ℝ} {h : Eucl d → ℝ}
    (hF : CaratheodoryLipschitzKernel d F k l h)
    (v₁ v₂ : Lp ℝ 2 (volume : Measure (Eucl d))) :
    ‖nemytskiiL2 F hF v₁ - nemytskiiL2 F hF v₂‖ ≤ l * ‖v₁ - v₂‖ := by
  have heLp : eLpNorm (⇑(nemytskiiL2 F hF v₁ - nemytskiiL2 F hF v₂)) 2 volume ≤
      eLpNorm (⇑(l • (v₁ - v₂))) 2 volume := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Lp.coeFn_sub (nemytskiiL2 F hF v₁) (nemytskiiL2 F hF v₂),
      coeFn_nemytskiiL2 F hF v₁, coeFn_nemytskiiL2 F hF v₂,
      Lp.coeFn_smul l (v₁ - v₂), Lp.coeFn_sub v₁ v₂] with x hsub h1 h2 hsmul hsubv
    rw [hsub, Pi.sub_apply, h1, h2, hsmul, Pi.smul_apply, smul_eq_mul, hsubv, Pi.sub_apply,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hF.l_pos]
    exact hF.lipschitz_bound (v₁ x) (v₂ x) x
  have hreal := ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) heLp
  rw [← Lp.norm_def, ← Lp.norm_def, norm_smul, Real.norm_of_nonneg hF.l_pos.le] at hreal
  exact hreal

end Nemytskii

/-! ### 2. Homogeneous logarithmic Laplacian equation (`(\ref{hom})`) and conjugate symmetry -/

section HomAndSymmetry

private lemma ae_not_mem_zero_union_sphere {d : ℕ} [NeZero d] (a : ℝ) :
    ∀ᵐ p : Eucl d ∂volume,
      p ∉ ({(0 : Eucl d)} : Set (Eucl d)) ∪ Metric.sphere (0 : Eucl d) (Real.exp a) := by
  have : Nontrivial (Eucl d) := nontrivial_eucl d
  rw [ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_) (volume_zero_union_sphere_eq_zero (Real.exp a))
  exact Classical.not_not.mp hp

private lemma realLog_div_exp_ne_zero {d : ℕ} {a : ℝ} {p : Eucl d}
    (hp_off : p ∉ ({(0 : Eucl d)} : Set (Eucl d)) ∪ Metric.sphere (0 : Eucl d) (Real.exp a)) :
    (Real.log (‖p‖ / Real.exp a) : ℂ) ≠ 0 ∧
      Real.log (‖p‖ / Real.exp a) = Real.log ‖p‖ - a := by
  have hp0 : p ≠ 0 := fun h0 ↦ hp_off (Or.inl h0)
  have hps : p ∉ Metric.sphere (0 : Eucl d) (Real.exp a) := fun hs ↦ hp_off (Or.inr hs)
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have hp_ne : ‖p‖ ≠ Real.exp a := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hps
  have hlog_eq : Real.log (‖p‖ / Real.exp a) = Real.log ‖p‖ - a := by
    rw [Real.log_div hp_pos.ne' (Real.exp_pos a).ne', Real.log_exp]
  refine ⟨?_, hlog_eq⟩
  rw [Complex.ofReal_ne_zero, hlog_eq, sub_ne_zero]
  intro hlog
  apply hp_ne
  exact Real.log_injOn_pos hp_pos (Real.exp_pos a) (hlog.trans (Real.log_exp a).symm)

/-- **Absence of nontrivial $L^2$ zero modes (`(\ref{hom})`)**: in positive dimension `d`, the
only `w ∈ L^2(\mathbb{R}^d)` in the domain of $\frac{1}{2}\ln(-\Delta)$ satisfying
`[\frac{1}{2}\ln(-\Delta)] w - a w = 0` is `w = 0`. -/
theorem eq_zero_of_hom_logLaplacian {d : ℕ} [NeZero d] {a : ℝ}
    {w : Lp ℝ 2 (volume : Measure (Eucl d))}
    (hw_dom : InLogLaplacianDomain w)
    (hw_eq : halfLogNegLaplacian w - (a : ℂ) • ofRealLp w = 0) :
    w = 0 := by
  have hhl : halfLogNegLaplacian w = (a : ℂ) • ofRealLp w := sub_eq_zero.mp hw_eq
  have hhat_eq : Lp.bochnerPlancherelEquiv (Eucl d) ℂ (halfLogNegLaplacian w) =
      (a : ℂ) • Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp w) := by
    rw [hhl, map_smul]
  have hae : ∀ᵐ p : Eucl d ∂volume,
      Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp w) p = 0 := by
    filter_upwards [coeFn_bochnerPlancherelEquiv_halfLogNegLaplacian hw_dom,
      Lp.coeFn_smul (a : ℂ) (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp w)),
      Filter.EventuallyEq.of_eq
        (congrArg (fun f : Lp ℂ 2 (volume : Measure (Eucl d)) ↦ (f : Eucl d → ℂ)) hhat_eq),
      ae_not_mem_zero_union_sphere a] with p hp1 hp2 hp3 hp_off
    rw [hp3, hp2, Pi.smul_apply, smul_eq_mul] at hp1
    obtain ⟨hlog_ne, hlog_eq⟩ := realLog_div_exp_ne_zero hp_off
    have hlog_sub_ne : (Real.log ‖p‖ : ℂ) - (a : ℂ) ≠ 0 := by
      rwa [← Complex.ofReal_sub, ← hlog_eq]
    have hmul0 : ((Real.log ‖p‖ : ℂ) - (a : ℂ)) *
        Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp w) p = 0 := by
      linear_combination -hp1
    exact (mul_eq_zero.mp hmul0).resolve_left hlog_sub_ne
  have hW0 : Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp w) = 0 := by
    apply Lp.ext_iff.mpr
    filter_upwards [hae, Lp.coeFn_zero ℂ 2 (volume : Measure (Eucl d))] with p hp1 hp2
    rw [hp1, hp2, Pi.zero_apply]
  have hofReal0 : ofRealLp w = 0 :=
    (Lp.bochnerPlancherelEquiv (Eucl d) ℂ).injective (hW0.trans (map_zero _).symm)
  exact ofRealLp_injective (hofReal0.trans ofRealLp_zero.symm)

private def starLp {d : ℕ} (Ψ : Lp ℂ 2 (volume : Measure (Eucl d))) :
    Lp ℂ 2 (volume : Measure (Eucl d)) :=
  (Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume) Ψ

private lemma coeFn_starLp {d : ℕ} (Ψ : Lp ℂ 2 (volume : Measure (Eucl d))) :
    (⇑(starLp Ψ) : Eucl d → ℂ) =ᵐ[volume] fun x : Eucl d ↦ star (Ψ x) := by
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL Ψ] with x hx
  exact hx

private lemma continuous_ofRealLp {d : ℕ} : Continuous (ofRealLp (d := d)) := by
  have heq : (ofRealLp (d := d)) = (Complex.ofRealCLM.compLpL 2 volume) := funext ofRealLp_def
  rw [heq]
  exact (Complex.ofRealCLM.compLpL 2 volume).continuous

private lemma bochnerPlancherelEquiv_ofRealLp_neg_eq_star {d : ℕ}
    (φ : Lp ℝ 2 (volume : Measure (Eucl d))) :
    ∀ᵐ p : Eucl d ∂volume,
      Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ) (-p) =
        star (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ) p) := by
  let lhsOp : Lp ℝ 2 (volume : Measure (Eucl d)) → Lp ℂ 2 (volume : Measure (Eucl d)) :=
    fun u ↦ Lp.dilateLinearIsometryEquiv (Eucl d) ℂ (-1) (by norm_num)
      (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u))
  let rhsOp : Lp ℝ 2 (volume : Measure (Eucl d)) → Lp ℂ 2 (volume : Measure (Eucl d)) :=
    fun u ↦ starLp (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u))
  have hlhs_cont : Continuous lhsOp :=
    (Lp.dilateLinearIsometryEquiv (Eucl d) ℂ (-1) (by norm_num)).continuous.comp
      ((Lp.bochnerPlancherelEquiv (Eucl d) ℂ).continuous.comp continuous_ofRealLp)
  have hrhs_cont : Continuous rhsOp :=
    (Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume).continuous.comp
      ((Lp.bochnerPlancherelEquiv (Eucl d) ℂ).continuous.comp continuous_ofRealLp)
  have hop_eq : lhsOp φ = rhsOp φ := by
    refine DenseRange.induction_on (p := fun u ↦ lhsOp u = rhsOp u)
      (SchwartzMap.denseRange_toLpCLM (E := Eucl d) (F := ℝ) (p := 2) (μ := volume)
        ENNReal.ofNat_ne_top) φ (isClosed_eq hlhs_cont hrhs_cont) ?_
    intro ψ
    let ψc : Eucl d → ℂ := fun x ↦ (ψ x : ℂ)
    have hψc₁ : Integrable ψc volume := Complex.ofRealCLM.integrable_comp ψ.integrable
    have hψc₂ : MemLp ψc 2 volume :=
      (ψ.memLp 2 volume).norm.mono'
        (Complex.continuous_ofReal.comp ψ.continuous).aestronglyMeasurable
        (.of_forall fun x ↦ by simp [ψc])
    have hψ_toLp : ofRealLp (ψ.toLp 2 volume) = hψc₂.toLp ψc := by
      rw [ofRealLp_def]
      apply Lp.ext_iff.mpr
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL (ψ.toLp 2 volume),
        ψ.coeFn_toLp 2 volume, hψc₂.coeFn_toLp] with x hx1 hx2 hx3
      rw [hx1, Complex.ofRealCLM_apply, hx2, hx3]
    dsimp only [lhsOp, rhsOp, SchwartzMap.toLpCLM_apply]
    rw [hψ_toLp]
    apply Lp.ext_iff.mpr
    have hqmp : QuasiMeasurePreserving (fun p : Eucl d ↦ (-1 : ℝ) • p) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (by norm_num)
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num)
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (hψc₂.toLp ψc)),
      hqmp.ae_eq_comp (hψc₁.coeFn_bochnerPlancherelEquiv_toLp hψc₂),
      coeFn_starLp (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (hψc₂.toLp ψc)),
      hψc₁.coeFn_bochnerPlancherelEquiv_toLp hψc₂] with p hp1 hp2 hp3 hp4
    dsimp only [Function.comp_apply] at hp2
    rw [hp1, hp2, hp3, hp4]
    simp only [abs_neg, abs_one, Real.one_rpow, one_smul, neg_one_smul]
    exact bochnerFourier_ofReal_neg (ψ : Eucl d → ℝ) p
  have h1 := Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num)
    (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ))
  have h2 := coeFn_starLp (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ))
  have h3 : (⇑(lhsOp φ) : Eucl d → ℂ) =ᵐ[volume] ⇑(rhsOp φ) :=
    Filter.EventuallyEq.of_eq
      (congrArg (fun f : Lp ℂ 2 (volume : Measure (Eucl d)) ↦ (f : Eucl d → ℂ)) hop_eq)
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
  change (⇑(lhsOp φ) : Eucl d → ℂ) p = (⇑(rhsOp φ) : Eucl d → ℂ) p at hp3
  rw [hp1, hp2] at hp3
  simpa using hp3

private lemma bochnerPlancherelEquiv_starLp_neg {d : ℕ}
    (Ψ : Lp ℂ 2 (volume : Measure (Eucl d))) :
    ∀ᵐ p : Eucl d ∂volume,
      Lp.bochnerPlancherelEquiv (Eucl d) ℂ (starLp Ψ) (-p) =
        star (Lp.bochnerPlancherelEquiv (Eucl d) ℂ Ψ p) := by
  let lhsOp : Lp ℂ 2 (volume : Measure (Eucl d)) → Lp ℂ 2 (volume : Measure (Eucl d)) :=
    fun u ↦ Lp.dilateLinearIsometryEquiv (Eucl d) ℂ (-1) (by norm_num)
      (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (starLp u))
  let rhsOp : Lp ℂ 2 (volume : Measure (Eucl d)) → Lp ℂ 2 (volume : Measure (Eucl d)) :=
    fun u ↦ starLp (Lp.bochnerPlancherelEquiv (Eucl d) ℂ u)
  have hlhs_cont : Continuous lhsOp :=
    (Lp.dilateLinearIsometryEquiv (Eucl d) ℂ (-1) (by norm_num)).continuous.comp
      ((Lp.bochnerPlancherelEquiv (Eucl d) ℂ).continuous.comp
        (Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume).continuous)
  have hrhs_cont : Continuous rhsOp :=
    (Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume).continuous.comp
      (Lp.bochnerPlancherelEquiv (Eucl d) ℂ).continuous
  have hop_eq : lhsOp Ψ = rhsOp Ψ := by
    refine DenseRange.induction_on (p := fun u ↦ lhsOp u = rhsOp u)
      (SchwartzMap.denseRange_toLpCLM (E := Eucl d) (F := ℂ) (p := 2) (μ := volume)
        ENNReal.ofNat_ne_top) Ψ (isClosed_eq hlhs_cont hrhs_cont) ?_
    intro ψ
    let ψstar : Eucl d → ℂ := fun x ↦ star (ψ x)
    have hψstar₁ : Integrable ψstar volume :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp ψ.integrable
    have hψstar₂ : MemLp ψstar 2 volume :=
      (ψ.memLp 2 volume).norm.mono'
        (continuous_star.comp ψ.continuous).aestronglyMeasurable
        (.of_forall fun x ↦ by simp [ψstar])
    have hψ_eq : ψ.toLp 2 volume = (ψ.memLp 2 volume).toLp (ψ : Eucl d → ℂ) := by
      apply Lp.ext_iff.mpr
      filter_upwards [ψ.coeFn_toLp 2 volume, (ψ.memLp 2 volume).coeFn_toLp] with x hx1 hx2
      exact hx1.trans hx2.symm
    have hstar_toLp : starLp (ψ.toLp 2 volume) = hψstar₂.toLp ψstar := by
      apply Lp.ext_iff.mpr
      filter_upwards [coeFn_starLp (ψ.toLp 2 volume),
        ψ.coeFn_toLp 2 volume, hψstar₂.coeFn_toLp] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
    dsimp only [lhsOp, rhsOp, SchwartzMap.toLpCLM_apply]
    rw [hstar_toLp, hψ_eq]
    apply Lp.ext_iff.mpr
    have hqmp : QuasiMeasurePreserving (fun p : Eucl d ↦ (-1 : ℝ) • p) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (by norm_num)
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num)
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (hψstar₂.toLp ψstar)),
      hqmp.ae_eq_comp (hψstar₁.coeFn_bochnerPlancherelEquiv_toLp hψstar₂),
      coeFn_starLp (Lp.bochnerPlancherelEquiv (Eucl d) ℂ
        ((ψ.memLp 2 volume).toLp (ψ : Eucl d → ℂ))),
      ψ.integrable.coeFn_bochnerPlancherelEquiv_toLp (ψ.memLp 2 volume)] with p hp1 hp2 hp3 hp4
    dsimp only [Function.comp_apply] at hp2
    rw [hp1, hp2, hp3, hp4]
    simp only [abs_neg, abs_one, Real.one_rpow, one_smul, neg_one_smul, bochnerFourier_def,
      RCLike.star_def, Complex.real_smul, smul_eq_mul, map_mul, Complex.conj_ofReal,
      ← integral_conj]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [ψstar]
    rw [← Complex.exp_conj]
    congr 2
    rw [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, inner_neg_right]
    push_cast
    ring
  have h1 := Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num)
    (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (starLp Ψ))
  have h2 := coeFn_starLp (Lp.bochnerPlancherelEquiv (Eucl d) ℂ Ψ)
  have h3 : (⇑(lhsOp Ψ) : Eucl d → ℂ) =ᵐ[volume] ⇑(rhsOp Ψ) :=
    Filter.EventuallyEq.of_eq
      (congrArg (fun f : Lp ℂ 2 (volume : Measure (Eucl d)) ↦ (f : Eucl d → ℂ)) hop_eq)
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
  change (⇑(lhsOp Ψ) : Eucl d → ℂ) p = (⇑(rhsOp Ψ) : Eucl d → ℂ) p at hp3
  rw [hp1, hp2] at hp3
  simpa using hp3

private def realPartLp {d : ℕ} (U : Lp ℂ 2 (volume : Measure (Eucl d))) :
    Lp ℝ 2 (volume : Measure (Eucl d)) :=
  (Complex.reCLM.compLpL 2 volume) U

private lemma ofRealLp_realPartLp_symm_eq {d : ℕ}
    (Φ : Lp ℂ 2 (volume : Measure (Eucl d)))
    (hconj : ∀ᵐ p : Eucl d ∂volume, (Φ : Eucl d → ℂ) (-p) = star ((Φ : Eucl d → ℂ) p)) :
    ofRealLp (realPartLp ((Lp.bochnerPlancherelEquiv (Eucl d) ℂ).symm Φ)) =
      (Lp.bochnerPlancherelEquiv (Eucl d) ℂ).symm Φ := by
  let U : Lp ℂ 2 (volume : Measure (Eucl d)) := (Lp.bochnerPlancherelEquiv (Eucl d) ℂ).symm Φ
  have hU_hat : Lp.bochnerPlancherelEquiv (Eucl d) ℂ U = Φ :=
    (Lp.bochnerPlancherelEquiv (Eucl d) ℂ).apply_symm_apply Φ
  have hU_hat_ae : (⇑(Lp.bochnerPlancherelEquiv (Eucl d) ℂ U) : Eucl d → ℂ) =ᵐ[volume] ⇑Φ :=
    Filter.EventuallyEq.of_eq
      (congrArg (fun f : Lp ℂ 2 (volume : Measure (Eucl d)) ↦ (f : Eucl d → ℂ)) hU_hat)
  have hstar_hat : Lp.bochnerPlancherelEquiv (Eucl d) ℂ (starLp U) =
      Lp.bochnerPlancherelEquiv (Eucl d) ℂ U := by
    apply Lp.ext_iff.mpr
    have hqmp : QuasiMeasurePreserving (fun p : Eucl d ↦ -p) volume volume :=
      Measure.measurePreserving_neg volume |>.quasiMeasurePreserving
    have h1 := hqmp.ae_eq_comp (bochnerPlancherelEquiv_starLp_neg U)
    have h2 := hqmp.ae_eq_comp hconj
    have h3 := hqmp.ae_eq_comp hU_hat_ae
    filter_upwards [h1, h2, h3, hU_hat_ae] with p hp1 hp2 hp3 hp4
    dsimp only [Function.comp_apply] at hp1 hp2 hp3
    rw [neg_neg] at hp1 hp2
    rw [hp1, hp3, ← hp2, ← hp4]
  have hstarU : starLp U = U := (Lp.bochnerPlancherelEquiv (Eucl d) ℂ).injective hstar_hat
  rw [ofRealLp_def]
  apply Lp.ext_iff.mpr
  have hstarU_ae : (⇑(starLp U) : Eucl d → ℂ) =ᵐ[volume] ⇑U :=
    Filter.EventuallyEq.of_eq
      (congrArg (fun f : Lp ℂ 2 (volume : Measure (Eucl d)) ↦ (f : Eucl d → ℂ)) hstarU)
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (realPartLp U),
    Complex.reCLM.coeFn_compLpL U, coeFn_starLp U, hstarU_ae] with x hx1 hx2 hx3 hx4
  rw [hx1, Complex.ofRealCLM_apply]
  change ((Complex.reCLM.compLpL 2 volume U : Eucl d → ℝ) x : ℂ) = U x
  rw [hx2, Complex.reCLM_apply]
  rw [hx3] at hx4
  have him : (U x).im = 0 := by
    have him' := congrArg Complex.im hx4
    simp only [RCLike.star_def, Complex.conj_im] at him'
    linarith
  exact Complex.ext rfl (by simp [him])

end HomAndSymmetry

/-! ### 3. Auxiliary contraction map $t_a$ on $L^2(\mathbb{R}^d)$ and Theorem 1 -/

section AuxiliaryMapAndTheorem1

/-- Auxiliary operator `t_a : Lp ℝ 2 volume → Lp ℝ 2 volume` (`(\ref{ae1})`, `(\ref{f1})`):
maps `v ∈ L^2(\mathbb{R}^d)` to the unique `u ∈ L^2(\mathbb{R}^d)` with Fourier transform
`\widehat{u}(p) = (2\pi)^{d/2} (\widehat{G}(p) / \ln(|p| / e^a)) \widehat{F(v, \cdot)}(p)`. -/
def auxSolMap {d : ℕ} (a : ℝ) (G : Eucl d → ℝ)
    (hlt : eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤)
    (F : ℝ → Eucl d → ℝ) {k l : ℝ} {h : Eucl d → ℝ}
    (hF : CaratheodoryLipschitzKernel d F k l h)
    (v : Lp ℝ 2 (volume : Measure (Eucl d))) :
    Lp ℝ 2 (volume : Measure (Eucl d)) :=
  let qLp : Lp ℂ ⊤ (volume : Measure (Eucl d)) :=
    (memLp_iff.mpr hlt).toLp (logSphereQuotient a G)
  let φ_hat : Lp ℂ 2 (volume : Measure (Eucl d)) :=
    Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (nemytskiiL2 F hF v))
  let U_hat : Lp ℂ 2 (volume : Measure (Eucl d)) :=
    (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) •
      ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ⊤ 2 2 qLp φ_hat)
  realPartLp ((Lp.bochnerPlancherelEquiv (Eucl d) ℂ).symm U_hat)

/-- Fourier transform representation `(\ref{f1})` of `auxSolMap`:
`bochnerPlancherelEquiv (ofRealLp (auxSolMap ... v)) p` agrees a.e. with
`(2π)^{d/2} logSphereQuotient a G p *
bochnerPlancherelEquiv (ofRealLp (nemytskiiL2 F hF v)) p`. -/
theorem coeFn_bochnerPlancherelEquiv_auxSolMap {d : ℕ} (a : ℝ) (G : Eucl d → ℝ)
    (hlt : eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤)
    (F : ℝ → Eucl d → ℝ) {k l : ℝ} {h : Eucl d → ℝ}
    (hF : CaratheodoryLipschitzKernel d F k l h)
    (v : Lp ℝ 2 (volume : Measure (Eucl d))) :
    (⇑(Lp.bochnerPlancherelEquiv (Eucl d) ℂ
        (ofRealLp (auxSolMap a G hlt F hF v))) : Eucl d → ℂ) =ᵐ[volume]
      fun p : Eucl d ↦
        (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
          logSphereQuotient a G p *
          (Lp.bochnerPlancherelEquiv (Eucl d) ℂ
            (ofRealLp (nemytskiiL2 F hF v))) p := by
  let qLp : Lp ℂ ⊤ (volume : Measure (Eucl d)) :=
    (memLp_iff.mpr hlt).toLp (logSphereQuotient a G)
  let φ_hat : Lp ℂ 2 (volume : Measure (Eucl d)) :=
    Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (nemytskiiL2 F hF v))
  let U_hat : Lp ℂ 2 (volume : Measure (Eucl d)) :=
    (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) •
      ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ⊤ 2 2 qLp φ_hat)
  have hU_conj : ∀ᵐ p : Eucl d ∂volume,
      (U_hat : Eucl d → ℂ) (-p) = star ((U_hat : Eucl d → ℂ) p) := by
    have hqmp : QuasiMeasurePreserving (fun p : Eucl d ↦ -p) volume volume :=
      Measure.measurePreserving_neg volume |>.quasiMeasurePreserving
    have hU_ae : (⇑U_hat : Eucl d → ℂ) =ᵐ[volume]
        fun p : Eucl d ↦
          (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
            logSphereQuotient a G p * φ_hat p := by
      filter_upwards [Lp.coeFn_smul (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ)
          ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ⊤ 2 2 qLp φ_hat),
        (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := 2) qLp φ_hat,
        (memLp_iff.mpr hlt).coeFn_toLp] with p hp1 hp2 hp3
      dsimp only [U_hat, qLp]
      rw [hp1, Pi.smul_apply, smul_eq_mul]
      change _ * (((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holder 2 qLp φ_hat :
        Lp ℂ 2 volume) : Eucl d → ℂ) p = _
      rw [hp2, ContinuousLinearMap.lsmul_apply, smul_eq_mul, hp3, mul_assoc]
    have hU_neg := hqmp.ae_eq_comp hU_ae
    have hφ_neg := bochnerPlancherelEquiv_ofRealLp_neg_eq_star (nemytskiiL2 F hF v)
    filter_upwards [hU_ae, hU_neg, hφ_neg] with p hp1 hp2 hp3
    dsimp only [Function.comp_apply] at hp2
    rw [hp2, hp1]
    have hq_symm : logSphereQuotient a G (-p) = star (logSphereQuotient a G p) := by
      rw [logSphereQuotient_def, logSphereQuotient_def, norm_neg, bochnerFourier_ofReal_neg]
      simp only [RCLike.star_def, map_div₀, Complex.conj_ofReal]
    rw [hq_symm]
    change _ * _ * φ_hat (-p) = _
    rw [hp3]
    simp only [RCLike.star_def, map_mul, Complex.conj_ofReal]
    ring
  have hreal : ofRealLp (auxSolMap a G hlt F hF v) =
      (Lp.bochnerPlancherelEquiv (Eucl d) ℂ).symm U_hat :=
    ofRealLp_realPartLp_symm_eq U_hat hU_conj
  have hhat : Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (auxSolMap a G hlt F hF v)) =
      U_hat := by
    rw [hreal, LinearIsometryEquiv.apply_symm_apply]
  have hhat_ae :
      (⇑(Lp.bochnerPlancherelEquiv (Eucl d) ℂ
        (ofRealLp (auxSolMap a G hlt F hF v))) : Eucl d → ℂ) =ᵐ[volume] ⇑U_hat :=
    Filter.EventuallyEq.of_eq
      (congrArg (fun f : Lp ℂ 2 (volume : Measure (Eucl d)) ↦ (f : Eucl d → ℂ)) hhat)
  filter_upwards [hhat_ae,
    Lp.coeFn_smul (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ)
      ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ⊤ 2 2 qLp φ_hat),
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := 2) qLp φ_hat,
    (memLp_iff.mpr hlt).coeFn_toLp] with p hp0 hp1 hp2 hp3
  rw [hp0]
  dsimp only [U_hat, qLp, φ_hat]
  rw [hp1, Pi.smul_apply, smul_eq_mul]
  change _ * (((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holder 2 qLp φ_hat :
    Lp ℂ 2 volume) : Eucl d → ℂ) p = _
  rw [hp2, ContinuousLinearMap.lsmul_apply, smul_eq_mul, hp3, mul_assoc]

/-- For every `v ∈ L^2(\mathbb{R}^d)`, `auxSolMap ... v` solves the auxiliary equation
`(\ref{ae1})`. -/
theorem auxSolMap_isAuxEquationSol {d : ℕ} [NeZero d] (a : ℝ) (G : Eucl d → ℝ)
    (hG : Integrable G volume)
    (hlt : eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤)
    (F : ℝ → Eucl d → ℝ) {k l : ℝ} {h : Eucl d → ℝ}
    (hF : CaratheodoryLipschitzKernel d F k l h)
    (v : Lp ℝ 2 (volume : Measure (Eucl d))) :
    IsAuxEquationSol a G hG (nemytskiiL2 F hF) v (auxSolMap a G hlt F hF v) := by
  let u := auxSolMap a G hlt F hF v
  let rhsLp : Lp ℂ 2 (volume : Measure (Eucl d)) :=
    (a : ℂ) • Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u) +
      Lp.bochnerPlancherelEquiv (Eucl d) ℂ
        (ofRealLp (realConvL2CLM G hG (nemytskiiL2 F hF v)))
  have hfinrank : Module.finrank ℝ (Eucl d) = d := finrank_euclideanSpace_fin
  have hae_mul : (fun p : Eucl d ↦
      (Real.log ‖p‖ : ℂ) * (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u)) p) =ᵐ[volume]
      ⇑rhsLp := by
    have hconv_ae :
        (⇑(Lp.bochnerPlancherelEquiv (Eucl d) ℂ
          (ofRealLp (realConvL2CLM G hG (nemytskiiL2 F hF v)))) : Eucl d → ℂ) =ᵐ[volume]
        fun p : Eucl d ↦
          (((2 * Real.pi) ^ ((Module.finrank ℝ (Eucl d) : ℝ) / 2) : ℝ) : ℂ) *
            bochnerFourier (fun x : Eucl d ↦ (G x : ℂ)) p *
            Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (nemytskiiL2 F hF v)) p := by
      simpa only [ofRealLp_def] using
        coeFn_bochnerPlancherelEquiv_realConvL2CLM G hG (nemytskiiL2 F hF v)
    filter_upwards [coeFn_bochnerPlancherelEquiv_auxSolMap a G hlt F hF v,
      Lp.coeFn_add ((a : ℂ) • Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u))
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ
          (ofRealLp (realConvL2CLM G hG (nemytskiiL2 F hF v)))),
      Lp.coeFn_smul (a : ℂ) (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u)),
      hconv_ae, ae_not_mem_zero_union_sphere a] with p hp_u hp_add hp_smul hp_conv hp_off
    obtain ⟨hlog_ne, hlog_eq⟩ := realLog_div_exp_ne_zero hp_off
    dsimp only [rhsLp]
    rw [hp_add, Pi.add_apply, hp_smul, Pi.smul_apply, smul_eq_mul, hp_conv, hfinrank, hp_u,
      logSphereQuotient_def]
    have hlog_c : (Real.log (‖p‖ / Real.exp a) : ℂ) = (Real.log ‖p‖ : ℂ) - (a : ℂ) := by
      rw [hlog_eq, Complex.ofReal_sub]
    field_simp [hlog_ne]
    rw [hlog_c]
    ring
  have hu_dom : InLogLaplacianDomain u :=
    (inLogLaplacianDomain_iff u).mpr ((Lp.memLp rhsLp).ae_eq hae_mul.symm)
  rw [isAuxEquationSol_iff]
  refine ⟨hu_dom, ?_⟩
  apply (Lp.bochnerPlancherelEquiv (Eucl d) ℂ).injective
  rw [map_sub, map_smul]
  have hhat_eq : Lp.bochnerPlancherelEquiv (Eucl d) ℂ (halfLogNegLaplacian u) = rhsLp := by
    apply Lp.ext_iff.mpr
    filter_upwards [coeFn_bochnerPlancherelEquiv_halfLogNegLaplacian hu_dom, hae_mul] with p hp1 hp2
    exact hp1.trans hp2
  rw [hhat_eq]
  dsimp only [rhsLp]
  abel

/-- Uniqueness of the $L^2(\mathbb{R}^d)$ solution to the auxiliary equation `(\ref{ae1})`. -/
theorem unique_isAuxEquationSol {d : ℕ} [NeZero d] (a : ℝ) (G : Eucl d → ℝ)
    (hG : Integrable G volume)
    (nemytskii : Lp ℝ 2 (volume : Measure (Eucl d)) → Lp ℝ 2 (volume : Measure (Eucl d)))
    (v u₁ u₂ : Lp ℝ 2 (volume : Measure (Eucl d)))
    (hu₁ : IsAuxEquationSol a G hG nemytskii v u₁)
    (hu₂ : IsAuxEquationSol a G hG nemytskii v u₂) :
    u₁ = u₂ := by
  rw [isAuxEquationSol_iff] at hu₁ hu₂
  have hw_dom : InLogLaplacianDomain (u₁ - u₂) := by
    rw [inLogLaplacianDomain_iff]
    have hae : (fun p : Eucl d ↦
        (Real.log ‖p‖ : ℂ) *
          (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (u₁ - u₂))) p) =ᵐ[volume]
        fun p : Eucl d ↦
          (Real.log ‖p‖ : ℂ) *
            (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u₁)) p -
          (Real.log ‖p‖ : ℂ) *
            (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u₂)) p := by
      rw [ofRealLp_sub, map_sub]
      filter_upwards [Lp.coeFn_sub
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u₁))
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u₂))] with p hp
      rw [hp, Pi.sub_apply, mul_sub]
    exact (((inLogLaplacianDomain_iff u₁).mp hu₁.1).sub
      ((inLogLaplacianDomain_iff u₂).mp hu₂.1)).ae_eq hae.symm
  have hw_hl : halfLogNegLaplacian (u₁ - u₂) =
      halfLogNegLaplacian u₁ - halfLogNegLaplacian u₂ := by
    apply (Lp.bochnerPlancherelEquiv (Eucl d) ℂ).injective
    rw [map_sub]
    apply Lp.ext_iff.mpr
    filter_upwards [coeFn_bochnerPlancherelEquiv_halfLogNegLaplacian hw_dom,
      Lp.coeFn_sub
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (halfLogNegLaplacian u₁))
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (halfLogNegLaplacian u₂)),
      coeFn_bochnerPlancherelEquiv_halfLogNegLaplacian hu₁.1,
      coeFn_bochnerPlancherelEquiv_halfLogNegLaplacian hu₂.1,
      Filter.EventuallyEq.of_eq
        (congrArg (fun f : Lp ℂ 2 (volume : Measure (Eucl d)) ↦ (f : Eucl d → ℂ))
          (by rw [ofRealLp_sub, map_sub] :
            Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (u₁ - u₂)) =
            Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u₁) -
            Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u₂))),
      Lp.coeFn_sub
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u₁))
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u₂))] with p hp1 hp2 hp3 hp4 hp5 hp6
    rw [hp1, hp2, Pi.sub_apply, hp3, hp4, hp5, hp6, Pi.sub_apply, mul_sub]
  have hw_eq : halfLogNegLaplacian (u₁ - u₂) - (a : ℂ) • ofRealLp (u₁ - u₂) = 0 := by
    rw [hw_hl, ofRealLp_sub, smul_sub]
    calc halfLogNegLaplacian u₁ - halfLogNegLaplacian u₂ -
          ((a : ℂ) • ofRealLp u₁ - (a : ℂ) • ofRealLp u₂)
        = (halfLogNegLaplacian u₁ - (a : ℂ) • ofRealLp u₁) -
            (halfLogNegLaplacian u₂ - (a : ℂ) • ofRealLp u₂) := by abel
      _ = 0 := by rw [hu₁.2, hu₂.2, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_hom_logLaplacian hw_dom hw_eq)

/-- $L^2(\mathbb{R}^d)$ upper bound `(\ref{l2nub})`:
`‖auxSolMap ... v‖ ≤ (2\pi)^{d/2} N_a ‖F(v, ·)‖_{L^2(\mathbb{R}^d)}`. -/
theorem norm_auxSolMap_le {d : ℕ} (a : ℝ) (G : Eucl d → ℝ)
    (hlt : eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤)
    (F : ℝ → Eucl d → ℝ) {k l : ℝ} {h : Eucl d → ℝ}
    (hF : CaratheodoryLipschitzKernel d F k l h)
    (v : Lp ℝ 2 (volume : Measure (Eucl d))) :
    ‖auxSolMap a G hlt F hF v‖ ≤
      (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G *
        ‖nemytskiiL2 F hF v‖ := by
  let u := auxSolMap a G hlt F hF v
  let φ := nemytskiiL2 F hF v
  have hpi_nonneg : 0 ≤ (2 * Real.pi) ^ ((d : ℝ) / 2) := by positivity
  have hNa_nonneg : 0 ≤ resonantQuotientNorm a G := resonantQuotientNorm_nonneg a G
  have hnorm_u : ‖u‖ = ‖Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u)‖ := by
    rw [Lp.norm_bochnerPlancherelEquiv, norm_ofRealLp]
  have hnorm_φ : ‖φ‖ = ‖Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ)‖ := by
    rw [Lp.norm_bochnerPlancherelEquiv, norm_ofRealLp]
  have hae_q : ∀ᵐ p : Eucl d ∂volume,
      ‖logSphereQuotient a G p‖ ≤ resonantQuotientNorm a G := by
    have hae_en : ∀ᵐ p : Eucl d ∂volume,
        ‖logSphereQuotient a G p‖ₑ ≤ eLpNorm (logSphereQuotient a G) ⊤ volume := by
      rw [eLpNorm_exponent_top]
      · exact ae_le_eLpNormEssSup
      · exact (MemLp.aestronglyMeasurable (memLp_iff.mpr hlt))
    filter_upwards [hae_en] with p hp
    rw [eLpNorm_logSphereQuotient_eq_ofReal hlt, ← ofReal_norm] at hp
    exact (ENNReal.ofReal_le_ofReal_iff hNa_nonneg).mp hp
  have hae_pt : ∀ᵐ p : Eucl d ∂volume,
      ‖(Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u)) p‖ ≤
        ‖(((2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G) •
          Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ)) p‖ := by
    filter_upwards [coeFn_bochnerPlancherelEquiv_auxSolMap a G hlt F hF v,
      hae_q,
      Lp.coeFn_smul ((2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G)
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ))] with p hp1 hp2 hp3
    rw [hp1, hp3, Pi.smul_apply, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hpi_nonneg, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hpi_nonneg hNa_nonneg)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp2 hpi_nonneg) (norm_nonneg _)
  have heLp_le : eLpNorm (⇑(Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u))) 2 volume ≤
      eLpNorm (⇑(((2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G) •
        Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ))) 2 volume :=
    eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae_pt
  have hreal := ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) heLp_le
  rw [← Lp.norm_def, ← Lp.norm_def, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hpi_nonneg hNa_nonneg), ← hnorm_u, ← hnorm_φ] at hreal
  exact hreal

/-- Contraction bound `(\ref{Tab})`:
`‖auxSolMap ... v₁ - auxSolMap ... v₂‖ ≤ ((2\pi)^{d/2} N_a l) ‖v₁ - v₂‖`. -/
theorem norm_auxSolMap_sub_le {d : ℕ} (a : ℝ) (G : Eucl d → ℝ)
    (hlt : eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤)
    (F : ℝ → Eucl d → ℝ) {k l : ℝ} {h : Eucl d → ℝ}
    (hF : CaratheodoryLipschitzKernel d F k l h)
    (v₁ v₂ : Lp ℝ 2 (volume : Measure (Eucl d))) :
    ‖auxSolMap a G hlt F hF v₁ - auxSolMap a G hlt F hF v₂‖ ≤
      ((2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G * l) * ‖v₁ - v₂‖ := by
  let u₁ := auxSolMap a G hlt F hF v₁
  let u₂ := auxSolMap a G hlt F hF v₂
  let φ₁ := nemytskiiL2 F hF v₁
  let φ₂ := nemytskiiL2 F hF v₂
  have hpi_nonneg : 0 ≤ (2 * Real.pi) ^ ((d : ℝ) / 2) := by positivity
  have hNa_nonneg : 0 ≤ resonantQuotientNorm a G := resonantQuotientNorm_nonneg a G
  have hnorm_u : ‖u₁ - u₂‖ = ‖Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (u₁ - u₂))‖ := by
    rw [Lp.norm_bochnerPlancherelEquiv, norm_ofRealLp]
  have hnorm_φ : ‖φ₁ - φ₂‖ = ‖Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (φ₁ - φ₂))‖ := by
    rw [Lp.norm_bochnerPlancherelEquiv, norm_ofRealLp]
  have hae_q : ∀ᵐ p : Eucl d ∂volume,
      ‖logSphereQuotient a G p‖ ≤ resonantQuotientNorm a G := by
    have hae_en : ∀ᵐ p : Eucl d ∂volume,
        ‖logSphereQuotient a G p‖ₑ ≤ eLpNorm (logSphereQuotient a G) ⊤ volume := by
      rw [eLpNorm_exponent_top]
      · exact ae_le_eLpNormEssSup
      · exact (MemLp.aestronglyMeasurable (memLp_iff.mpr hlt))
    filter_upwards [hae_en] with p hp
    rw [eLpNorm_logSphereQuotient_eq_ofReal hlt, ← ofReal_norm] at hp
    exact (ENNReal.ofReal_le_ofReal_iff hNa_nonneg).mp hp
  have hae_pt : ∀ᵐ p : Eucl d ∂volume,
      ‖(Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (u₁ - u₂))) p‖ ≤
        ‖(((2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G) •
          Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (φ₁ - φ₂))) p‖ := by
    filter_upwards [Filter.EventuallyEq.of_eq
        (congrArg (fun f : Lp ℂ 2 (volume : Measure (Eucl d)) ↦ (f : Eucl d → ℂ))
          (by rw [ofRealLp_sub, map_sub] :
            Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (u₁ - u₂)) =
            Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u₁) -
            Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u₂))),
      Lp.coeFn_sub
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u₁))
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u₂)),
      coeFn_bochnerPlancherelEquiv_auxSolMap a G hlt F hF v₁,
      coeFn_bochnerPlancherelEquiv_auxSolMap a G hlt F hF v₂,
      hae_q,
      Lp.coeFn_smul ((2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G)
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (φ₁ - φ₂))),
      Filter.EventuallyEq.of_eq
        (congrArg (fun f : Lp ℂ 2 (volume : Measure (Eucl d)) ↦ (f : Eucl d → ℂ))
          (by rw [ofRealLp_sub, map_sub] :
            Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (φ₁ - φ₂)) =
            Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ₁) -
            Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ₂))),
      Lp.coeFn_sub
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ₁))
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ₂))] with p h1 h2 h3 h4 hq h5 h6 h7
    rw [h1, h2, Pi.sub_apply, h3, h4, h5, Pi.smul_apply, h6, h7, Pi.sub_apply]
    have hdiff : (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * logSphereQuotient a G p *
        Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ₁) p -
      (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * logSphereQuotient a G p *
        Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ₂) p =
      (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * logSphereQuotient a G p *
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ₁) p -
          Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp φ₂) p) := by ring
    rw [hdiff, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi_nonneg,
      norm_smul, Real.norm_of_nonneg (mul_nonneg hpi_nonneg hNa_nonneg)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq hpi_nonneg) (norm_nonneg _)
  have heLp_le : eLpNorm (⇑(Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (u₁ - u₂)))) 2 volume ≤
      eLpNorm (⇑(((2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G) •
        Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (φ₁ - φ₂)))) 2 volume :=
    eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae_pt
  have hreal := ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) heLp_le
  rw [← Lp.norm_def, ← Lp.norm_def, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hpi_nonneg hNa_nonneg), ← hnorm_u, ← hnorm_φ] at hreal
  calc ‖u₁ - u₂‖ ≤ ((2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G) * ‖φ₁ - φ₂‖ := hreal
    _ ≤ ((2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G) * (l * ‖v₁ - v₂‖) :=
        mul_le_mul_of_nonneg_left (norm_nemytskiiL2_sub_le F hF v₁ v₂)
          (mul_nonneg hpi_nonneg hNa_nonneg)
    _ = ((2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G * l) * ‖v₁ - v₂‖ := by ring

/-- Core contraction and nontriviality result for **Theorem 1** in arbitrary positive dimension
`d` (`[NeZero d]`). -/
theorem theorem1_core {d : ℕ} [NeZero d] {a k l : ℝ}
    {G : Eucl d → ℝ} {F : ℝ → Eucl d → ℝ} {h : Eucl d → ℝ}
    (hG : Integrable G volume)
    (hlt : eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤)
    (hF : CaratheodoryLipschitzKernel d F k l h)
    (hcontr : (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G * l < 1) :
    (∃! v_a : Lp ℝ 2 (volume : Measure (Eucl d)),
        auxSolMap a G hlt F hF v_a = v_a ∧
        IsIntegroDiffSol a G hG (nemytskiiL2 F hF) v_a) ∧
      (∀ v_a : Lp ℝ 2 (volume : Measure (Eucl d)),
        IsIntegroDiffSol a G hG (nemytskiiL2 F hF) v_a →
        (volume
          (Function.support
            (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (nemytskiiL2 F hF 0))) ∩
           Function.support (bochnerFourier (fun x : Eucl d ↦ (G x : ℂ)))) ≠ 0) →
        v_a ≠ 0) := by
  let q : NNReal :=
    ⟨(2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G * l,
      mul_nonneg (mul_nonneg (by positivity) (resonantQuotientNorm_nonneg a G)) hF.l_pos.le⟩
  have hq_lt : q < 1 := by exact_mod_cast hcontr
  have hcw : ContractingWith q (auxSolMap a G hlt F hF) := by
    refine ⟨hq_lt, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_auxSolMap_sub_le a G hlt F hF v₁ v₂
  let v_a : Lp ℝ 2 (volume : Measure (Eucl d)) :=
    ContractingWith.fixedPoint (auxSolMap a G hlt F hF) hcw
  have hv_fix : auxSolMap a G hlt F hF v_a = v_a :=
    ContractingWith.fixedPoint_isFixedPt hcw
  have hv_sol : IsIntegroDiffSol a G hG (nemytskiiL2 F hF) v_a := by
    rw [isIntegroDiffSol_iff_isAuxEquationSol_self]
    simpa [hv_fix] using auxSolMap_isAuxEquationSol a G hG hlt F hF v_a
  refine ⟨⟨v_a, ⟨hv_fix, hv_sol⟩, ?_⟩, ?_⟩
  · rintro u ⟨hu_fix, _⟩
    exact ContractingWith.fixedPoint_unique hcw hu_fix
  · intro u hu_sol hsupp hv0
    subst hv0
    rw [isIntegroDiffSol_iff_isAuxEquationSol_self] at hu_sol
    have h0_eq_map : (0 : Lp ℝ 2 (volume : Measure (Eucl d))) = auxSolMap a G hlt F hF 0 :=
      unique_isAuxEquationSol a G hG (nemytskiiL2 F hF) 0 0 _ hu_sol
        (auxSolMap_isAuxEquationSol a G hG hlt F hF 0)
    have hhat0 : Lp.bochnerPlancherelEquiv (Eucl d) ℂ
        (ofRealLp (auxSolMap a G hlt F hF 0)) = 0 := by
      rw [← h0_eq_map, ofRealLp_zero, map_zero]
    have hae_prod : ∀ᵐ p : Eucl d ∂volume,
        bochnerFourier (fun x : Eucl d ↦ (G x : ℂ)) p = 0 ∨
          Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (nemytskiiL2 F hF 0)) p = 0 := by
      have hhat0_ae :
          (⇑(Lp.bochnerPlancherelEquiv (Eucl d) ℂ
            (ofRealLp (auxSolMap a G hlt F hF 0))) : Eucl d → ℂ) =ᵐ[volume]
          ⇑(0 : Lp ℂ 2 (volume : Measure (Eucl d))) :=
        Filter.EventuallyEq.of_eq
          (congrArg (fun f : Lp ℂ 2 (volume : Measure (Eucl d)) ↦ (f : Eucl d → ℂ)) hhat0)
      filter_upwards [coeFn_bochnerPlancherelEquiv_auxSolMap a G hlt F hF 0,
        hhat0_ae, Lp.coeFn_zero ℂ 2 (volume : Measure (Eucl d)),
        ae_not_mem_zero_union_sphere a] with p hp1 hp2 hp3 hp_off
      rw [hp2, hp3, Pi.zero_apply] at hp1
      obtain ⟨hlog_ne, -⟩ := realLog_div_exp_ne_zero hp_off
      have hpi_ne : (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      rw [logSphereQuotient_def] at hp1
      have hprod0 : bochnerFourier (fun x : Eucl d ↦ (G x : ℂ)) p *
          Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (nemytskiiL2 F hF 0)) p = 0 := by
        have hmul : (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
            (bochnerFourier (fun x : Eucl d ↦ (G x : ℂ)) p *
              Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (nemytskiiL2 F hF 0)) p) = 0 := by
          have hdiv := congrArg (· * (Real.log (‖p‖ / Real.exp a) : ℂ)) hp1
          rw [zero_mul] at hdiv
          calc (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
              (bochnerFourier (fun x : Eucl d ↦ (G x : ℂ)) p *
                Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (nemytskiiL2 F hF 0)) p)
              = (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
                  (bochnerFourier (fun x : Eucl d ↦ (G x : ℂ)) p /
                    (Real.log (‖p‖ / Real.exp a) : ℂ)) *
                  Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (nemytskiiL2 F hF 0)) p *
                  (Real.log (‖p‖ / Real.exp a) : ℂ) := by
                field_simp [hlog_ne]
            _ = 0 := hdiv.symm
        exact (mul_eq_zero.mp hmul).resolve_left hpi_ne
      exact mul_eq_zero.mp hprod0
    apply hsupp
    refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.mp hae_prod)
    rcases hp with ⟨hpF, hpG⟩
    rw [Function.mem_support] at hpF hpG
    rw [Set.mem_ofPred_eq, not_or]
    exact ⟨hpG, hpF⟩

/-- **Theorem 1 (`d = 1`)**: under Assumption 1, `G, x G ∈ L^1(\mathbb{R})`, orthogonality
`OrthogonalityCond1D a G` (`(\ref{or1})`), and `(2\pi)^{1/2} N_a l < 1`, the map `t_a` has a
unique fixed point `v_a ∈ L^2(\mathbb{R})` which is the unique solution of (`(\ref{id1})`) in
`L^2(\mathbb{R})`, and `v_a ≠ 0` whenever
`\mathrm{supp}\widehat{F(0,x)} \cap \mathrm{supp}\widehat{G}` has nonzero Lebesgue measure. -/
theorem theorem1_one {a k l : ℝ}
    {G : Eucl 1 → ℝ} {F : ℝ → Eucl 1 → ℝ} {h : Eucl 1 → ℝ}
    (hG : Integrable G volume)
    (hxG : Integrable (fun x : Eucl 1 ↦ G x • x) volume)
    (hF : CaratheodoryLipschitzKernel 1 F k l h)
    (horth : OrthogonalityCond1D a G)
    (hcontr : (2 * Real.pi) ^ ((1 : ℝ) / 2) * resonantQuotientNorm a G * l < 1) :
    (∃! v_a : Lp ℝ 2 (volume : Measure (Eucl 1)),
        IsIntegroDiffSol a G hG (nemytskiiL2 F hF) v_a) ∧
      (∀ v_a : Lp ℝ 2 (volume : Measure (Eucl 1)),
        IsIntegroDiffSol a G hG (nemytskiiL2 F hF) v_a →
        (volume
          (Function.support
            (Lp.bochnerPlancherelEquiv (Eucl 1) ℂ (ofRealLp (nemytskiiL2 F hF 0))) ∩
           Function.support (bochnerFourier (fun x : Eucl 1 ↦ (G x : ℂ)))) ≠ 0) →
        v_a ≠ 0) := by
  have hlt : eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤ := (lemmaA1_one hG hxG).mpr horth
  have hcontr' : (2 * Real.pi) ^ (((1 : ℕ) : ℝ) / 2) * resonantQuotientNorm a G * l < 1 := by
    simpa using hcontr
  obtain ⟨⟨v_a, ⟨_, hv_sol⟩, hv_uniq⟩, hne⟩ := theorem1_core hG hlt hF hcontr'
  refine ⟨⟨v_a, hv_sol, fun u hu ↦ ?_⟩, hne⟩
  dsimp only at hu
  have hu_aux : IsAuxEquationSol a G hG (nemytskiiL2 F hF) u u :=
    (isIntegroDiffSol_iff_isAuxEquationSol_self a G hG (nemytskiiL2 F hF) u).mp hu
  have hfix : auxSolMap a G hlt F hF u = u :=
    unique_isAuxEquationSol a G hG (nemytskiiL2 F hF) u _ u
      (auxSolMap_isAuxEquationSol a G hG hlt F hF u) hu_aux
  exact hv_uniq u ⟨hfix, hu⟩

/-- **Theorem 1 (`d ≥ 2`)**: under Assumption 1, `G, x G ∈ L^1(\mathbb{R}^d)`, orthogonality
`OrthogonalityCondHD d a G` (`(\ref{or2})`), and `(2\pi)^{d/2} N_a l < 1`, the map `t_a` has a
unique fixed point `v_a ∈ L^2(\mathbb{R}^d)` which is the unique solution of (`(\ref{id1})`) in
`L^2(\mathbb{R}^d)`, and `v_a ≠ 0` whenever
`\mathrm{supp}\widehat{F(0,x)} \cap \mathrm{supp}\widehat{G}` has nonzero Lebesgue measure. -/
theorem theorem1_high {d : ℕ} (hd : 2 ≤ d) {a k l : ℝ}
    {G : Eucl d → ℝ} {F : ℝ → Eucl d → ℝ} {h : Eucl d → ℝ}
    (hG : Integrable G volume)
    (hxG : Integrable (fun x : Eucl d ↦ G x • x) volume)
    (hF : CaratheodoryLipschitzKernel d F k l h)
    (horth : OrthogonalityCondHD d a G)
    (hcontr : (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G * l < 1) :
    (∃! v_a : Lp ℝ 2 (volume : Measure (Eucl d)),
        IsIntegroDiffSol a G hG (nemytskiiL2 F hF) v_a) ∧
      (∀ v_a : Lp ℝ 2 (volume : Measure (Eucl d)),
        IsIntegroDiffSol a G hG (nemytskiiL2 F hF) v_a →
        (volume
          (Function.support
            (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (nemytskiiL2 F hF 0))) ∩
           Function.support (bochnerFourier (fun x : Eucl d ↦ (G x : ℂ)))) ≠ 0) →
        v_a ≠ 0) := by
  have : NeZero d := ⟨by omega⟩
  have hlt : eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤ := (lemmaA1_high hd hG hxG).mpr horth
  obtain ⟨⟨v_a, ⟨_, hv_sol⟩, hv_uniq⟩, hne⟩ := theorem1_core hG hlt hF hcontr
  refine ⟨⟨v_a, hv_sol, fun u hu ↦ ?_⟩, hne⟩
  dsimp only at hu
  have hu_aux : IsAuxEquationSol a G hG (nemytskiiL2 F hF) u u :=
    (isIntegroDiffSol_iff_isAuxEquationSol_self a G hG (nemytskiiL2 F hF) u).mp hu
  have hfix : auxSolMap a G hlt F hF u = u :=
    unique_isAuxEquationSol a G hG (nemytskiiL2 F hF) u _ u
      (auxSolMap_isAuxEquationSol a G hG hlt F hF u) hu_aux
  exact hv_uniq u ⟨hfix, hu⟩

end AuxiliaryMapAndTheorem1

end Papers.arxiv_2406_16126
