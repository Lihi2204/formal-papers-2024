module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi C Berselli, Stefanos Georgiadis,
   Athanasios E Tzavaras, "Absence of anomalous dissipation for weak solutions of the
   Maxwell–Stefan system", arXiv:2407.10134, https://arxiv.org/abs/2407.10134, DOI:
   https://doi.org/10.1088/1361-6544/ada7b8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10134.EntropyIdentitySteps
public import Papers.arxiv_2407_10134.WeakSolution

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2407_10134.TimeCutoff
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Entropy Equality and Absence of Anomalous Dissipation (`\label{theorem}`)

Completes Steps 2 (`σ → 0⁺`) and 3 (`δ → 0⁺`) of the proof of `\label{theorem}` (compiled as
Theorem 2 in `main.tex`, since `remark`/`theorem`/`lemma` share a counter), establishes the
entropy dissipation identity `\eqref{entropy-eq}` for all `t ∈ (0, T]` in both `m`-flux and
`u`-velocity forms, derives the entropy identity directly from `IsMaxwellStefanWeakPDE` via
`\label{lemma}` (compiled as Lemma 3), and records the resulting entropy inequality
`\eqref{entropy-ineq}` (`main.tex`, `arXiv:2407.10134`).

## Main declarations

* `Papers.«arxiv-2407.10134».entropy_identity_step2_sigma`:
  Step 2 (`σ → 0⁺`) yielding `\eqref{(3)}` at fixed `δ > 0`.
* `Papers.«arxiv-2407.10134».entropy_identity_step3_delta`:
  Step 3 (`δ → 0⁺`) yielding componentwise entropy balance `\eqref{eneq}`.
* `Papers.«arxiv-2407.10134».entropy_identity_total`:
  summation over `i : Fin n` and quadratic-form substitution yielding `\eqref{final}` at `t = T`.
* `Papers.«arxiv-2407.10134».theorem_2_entropy_identity_of_m`,
  `Papers.«arxiv-2407.10134».theorem_2_entropy_identity`,
  `Papers.«arxiv-2407.10134».theorem_2_entropy_identity_all_pairs`,
  `Papers.«arxiv-2407.10134».theorem_2_entropy_identity_of_weakPDE`:
  main entropy identity (`\label{theorem}`, compiled Theorem 2; `\label{entropy-eq}`) for
  all `t ∈ (0, T]`.
* `Papers.«arxiv-2407.10134».entropy_inequality_of_weak_solution`:
  recalled entropy inequality `\eqref{entropy-ineq}` obtained as a corollary.

## Source correspondence (`main.tex`)

* Step 2 (`\label{(3)}`, lines 404--432) — `entropy_identity_step2_sigma`.
* Step 3 (`\label{eneq}`, lines 434--456) — `entropy_identity_step3_delta`.
* Summation & algebraic identity (`\label{final}`, lines 458--471) — `entropy_identity_total`.
* Compiled Theorem 2 (`\label{theorem}`, `\label{entropy-eq}`, lines 240--247 & 473) —
  `theorem_2_entropy_identity_of_m`, `theorem_2_entropy_identity`,
  `theorem_2_entropy_identity_all_pairs`, `theorem_2_entropy_identity_of_weakPDE`.
* Entropy inequality (`\label{entropy-ineq}`, line 222) —
  `entropy_inequality_of_weak_solution`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_10134

open Filter MeasureTheory Set TopologicalSpace Topology TauCeti.PDE
open scoped ENNReal InnerProductSpace Real

private lemma isFiniteMeasure_of_isBounded_ent {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : Bornology.IsBounded Ω) :
    IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩

private lemma isFiniteMeasure_Ioo_ent (T : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma l2_integral_abs_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (u v : Lp ℝ 2 μ) :
    ∫ x, |(u : _ → ℝ) x - (v : _ → ℝ) x| ∂μ ≤ ‖Lp.const 2 μ (1 : ℝ)‖ * ‖u - v‖ := by
  let oneLp : Lp ℝ 2 μ := Lp.const 2 μ (1 : ℝ)
  let diffAbs : Lp ℝ 2 μ := (Lp.memLp (u - v)).norm.toLp fun x ↦ ‖(u - v : _ → ℝ) x‖
  have h1 : (oneLp : _ → ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := Lp.coeFn_const 2 μ (1 : ℝ)
  have hnorm : ‖diffAbs‖ = ‖u - v‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable (u - v)), ← Lp.norm_def]
  have heq : ∫ x, |(u : _ → ℝ) x - (v : _ → ℝ) x| ∂μ = ⟪oneLp, diffAbs⟫_ℝ := by
    rw [L2.inner_def (𝕜 := ℝ)]
    refine integral_congr_ae ?_
    filter_upwards [h1, (Lp.memLp (u - v)).norm.coeFn_toLp, Lp.coeFn_sub u v] with x h1x hdx hsub
    dsimp only [diffAbs]
    rw [RCLike.inner_apply, conj_trivial, hdx, h1x, hsub, Pi.sub_apply, Real.norm_eq_abs, mul_one]
  rw [heq, ← hnorm]
  exact real_inner_le_norm oneLp diffAbs

private lemma l2_integral_norm_mul_norm_le {α E₁ E₂ : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (f₁ : Lp E₁ 2 μ) (f₂ : Lp E₂ 2 μ) :
    ∫ x, ‖f₁ x‖ * ‖f₂ x‖ ∂μ ≤ ‖f₁‖ * ‖f₂‖ := by
  let n₁ : Lp ℝ 2 μ := (Lp.memLp f₁).norm.toLp fun x ↦ ‖f₁ x‖
  let n₂ : Lp ℝ 2 μ := (Lp.memLp f₂).norm.toLp fun x ↦ ‖f₂ x‖
  have hn₁ : ‖n₁‖ = ‖f₁‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable f₁), ← Lp.norm_def]
  have hn₂ : ‖n₂‖ = ‖f₂‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable f₂), ← Lp.norm_def]
  have heq : ∫ x, ‖f₁ x‖ * ‖f₂ x‖ ∂μ = ⟪n₁, n₂⟫_ℝ := by
    rw [L2.inner_def (𝕜 := ℝ)]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f₁).norm.coeFn_toLp, (Lp.memLp f₂).norm.coeFn_toLp] with x h1 h2
    dsimp only [n₁, n₂]
    simp only [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
  rw [heq, ← hn₁, ← hn₂]
  exact real_inner_le_norm n₁ n₂

/-! ### Step 2 (`\eqref{(3)}`): passing to the limit `σ → 0⁺` -/

section Step2

private lemma step2_mvt_log_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ M ≥ 0, ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      |(r + δ) * Real.log (r + δ) - (s + δ) * Real.log (s + δ)| ≤ M * |r - s| := by
  let φ : ℝ → ℝ := fun t ↦ (t + δ) * Real.log (t + δ)
  let φ' : ℝ → ℝ := fun t ↦ Real.log (t + δ) + 1
  have hφ'_cont : ContinuousOn φ' (Icc (0 : ℝ) 1) := by
    refine ContinuousOn.add (Real.continuousOn_log.comp ?_ fun t ht ↦ ?_) continuousOn_const
    · exact continuousOn_id.add continuousOn_const
    · simp only [mem_compl_iff, mem_singleton_iff]
      linarith [ht.1]
  obtain ⟨B, hB⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn hφ'_cont
  refine ⟨max B 0, le_max_right _ _, fun r hr s hs ↦ ?_⟩
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc (0 : ℝ) 1) t := fun t ht ↦ by
    have hpos : t + δ ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt (fun x ↦ x + δ) 1 t := (hasDerivAt_id t).add_const δ
    have h2 : HasDerivAt (fun x ↦ Real.log (x + δ)) (t + δ)⁻¹ t := by
      simpa only [id_eq, one_div] using h1.log hpos
    have hm := h1.mul h2
    have hrew : 1 * Real.log (t + δ) + (t + δ) * (t + δ)⁻¹ = φ' t := by
      rw [one_mul, mul_inv_cancel₀ hpos]
    rw [hrew] at hm
    exact hm.hasDerivWithinAt
  rcases le_total r s with hrs | hsr
  · have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ) (f' := φ')
      (a := r) (b := s) (C := max B 0)
      (fun t ht ↦ (hder t ⟨hr.1.trans ht.1, ht.2.trans hs.2⟩).mono
        (Icc_subset_Icc hr.1 hs.2))
      (fun t ht ↦ (hB t ⟨hr.1.trans ht.1, ht.2.le.trans hs.2⟩).trans (le_max_left _ _))
      s (right_mem_Icc.mpr hrs)
    rw [Real.norm_eq_abs, abs_sub_comm] at hmvt
    simpa only [abs_of_nonneg (sub_nonneg.mpr hrs), abs_sub_comm r s] using hmvt
  · have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ) (f' := φ')
      (a := s) (b := r) (C := max B 0)
      (fun t ht ↦ (hder t ⟨hs.1.trans ht.1, ht.2.trans hr.2⟩).mono
        (Icc_subset_Icc hs.1 hr.2))
      (fun t ht ↦ (hB t ⟨hs.1.trans ht.1, ht.2.le.trans hr.2⟩).trans (le_max_left _ _))
      r (right_mem_Icc.mpr hsr)
    rw [Real.norm_eq_abs] at hmvt
    simpa only [abs_of_nonneg (sub_nonneg.mpr hsr)] using hmvt

private lemma continuousOn_setIntegral_regLog {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (v : C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
    (hv_bd : ∀ t : Icc (0 : ℝ) T,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ (v t : _ → ℝ) x ∧ (v t : _ → ℝ) x ≤ 1) :
    ContinuousOn (fun t ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ((v (projIcc 0 T hT.le t) : _ → ℝ) x + δ) *
          Real.log ((v (projIcc 0 T hT.le t) : _ → ℝ) x + δ))
      (Icc 0 T) := by
  have := isFiniteMeasure_of_isBounded_ent hΩ
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  obtain ⟨M, hM0, hM⟩ := step2_mvt_log_bound hδ
  let regLog : ℝ → ℝ := fun r ↦ (max 0 (min 1 r) + δ) * Real.log (max 0 (min 1 r) + δ)
  have hpos : ∀ r : ℝ, max 0 (min 1 r) + δ ∈ ({0}ᶜ : Set ℝ) := fun r ↦ by
    simp only [mem_compl_iff, mem_singleton_iff]
    linarith [le_max_left (0 : ℝ) (min 1 r)]
  have hmc : Continuous (fun r : ℝ ↦ max 0 (min 1 r) + δ) :=
    (continuous_const.max (continuous_const.min continuous_id)).add continuous_const
  have hreg_cont : Continuous regLog :=
    hmc.mul (Real.continuousOn_log.comp_continuous hmc hpos)
  obtain ⟨B, hB⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    hreg_cont.continuousOn
  have hint : ∀ u : Lp ℝ 2 μΩ, (∀ᵐ x ∂μΩ, 0 ≤ (u : _ → ℝ) x ∧ (u : _ → ℝ) x ≤ 1) →
      Integrable (fun x ↦ ((u : _ → ℝ) x + δ) * Real.log ((u : _ → ℝ) x + δ)) μΩ :=
    fun u hu ↦ by
      have hreg_int : Integrable (fun x ↦ regLog ((u : _ → ℝ) x)) μΩ := by
        refine (integrable_const (max B 0)).mono'
          (hreg_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) (.of_forall fun x ↦ ?_)
        have hy : max 0 (min 1 ((u : _ → ℝ) x)) ∈ Icc (0 : ℝ) 1 :=
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
        have hreg_eq : regLog ((u : _ → ℝ) x) = regLog (max 0 (min 1 ((u : _ → ℝ) x))) := by
          simp only [regLog, min_eq_right hy.2, max_eq_right hy.1]
        rw [Real.norm_eq_abs, hreg_eq, ← Real.norm_eq_abs]
        exact (hB (max 0 (min 1 ((u : _ → ℝ) x))) hy).trans (le_max_left _ _)
      refine hreg_int.congr (hu.mono fun x hx ↦ ?_)
      simp only [regLog, min_eq_right hx.2, max_eq_right hx.1]
  let C : ℝ := M * ‖Lp.const 2 μΩ (1 : ℝ)‖
  have hC : 0 ≤ C := mul_nonneg hM0 (norm_nonneg _)
  have hlip : ∀ s t : ℝ,
      |(∫ x in ↑Ω, ((v (projIcc 0 T hT.le s) : _ → ℝ) x + δ) *
          Real.log ((v (projIcc 0 T hT.le s) : _ → ℝ) x + δ)) -
        (∫ x in ↑Ω, ((v (projIcc 0 T hT.le t) : _ → ℝ) x + δ) *
          Real.log ((v (projIcc 0 T hT.le t) : _ → ℝ) x + δ))| ≤
      C * ‖v (projIcc 0 T hT.le s) - v (projIcc 0 T hT.le t)‖ := fun s t ↦ by
    let u₁ := v (projIcc 0 T hT.le s)
    let u₂ := v (projIcc 0 T hT.le t)
    have hi1 := hint u₁ (hv_bd _)
    have hi2 := hint u₂ (hv_bd _)
    rw [← integral_sub hi1 hi2]
    calc |∫ x in ↑Ω, ((u₁ x + δ) * Real.log (u₁ x + δ) - (u₂ x + δ) * Real.log (u₂ x + δ))|
        ≤ ∫ x in ↑Ω, |(u₁ x + δ) * Real.log (u₁ x + δ) - (u₂ x + δ) * Real.log (u₂ x + δ)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in ↑Ω, M * |u₁ x - u₂ x| := by
          refine integral_mono_ae (hi1.sub hi2).abs
            (((Lp.memLp (u₁ - u₂)).integrable one_le_two).norm.const_mul M |>.congr
              (Lp.coeFn_sub u₁ u₂ |>.mono fun x hx ↦ by
                simp only [hx, Pi.sub_apply, Real.norm_eq_abs])) ?_
          filter_upwards [hv_bd _, hv_bd _] with x hx1 hx2
          exact hM _ hx1 _ hx2
      _ = M * ∫ x in ↑Ω, |u₁ x - u₂ x| := integral_const_mul _ _
      _ ≤ M * (‖Lp.const 2 μΩ (1 : ℝ)‖ * ‖u₁ - u₂‖) :=
          mul_le_mul_of_nonneg_left (l2_integral_abs_sub_le u₁ u₂) hM0
      _ = C * ‖u₁ - u₂‖ := by dsimp only [C]; ring
  refine Continuous.continuousOn (Metric.continuous_iff.mpr fun t ε hε ↦ ?_)
  have hv_cont : Continuous (fun s ↦ v (projIcc 0 T hT.le s)) :=
    v.continuous.comp continuous_projIcc
  obtain ⟨η, hη, hη_bd⟩ := Metric.continuous_iff.mp hv_cont t (ε / (C + 1)) (by positivity)
  refine ⟨η, hη, fun s hs ↦ ?_⟩
  rw [Real.dist_eq]
  have hbd : |(∫ x in ↑Ω, ((v (projIcc 0 T hT.le s) : _ → ℝ) x + δ) *
          Real.log ((v (projIcc 0 T hT.le s) : _ → ℝ) x + δ)) -
        (∫ x in ↑Ω, ((v (projIcc 0 T hT.le t) : _ → ℝ) x + δ) *
          Real.log ((v (projIcc 0 T hT.le t) : _ → ℝ) x + δ))| ≤ C * (ε / (C + 1)) := by
    refine (hlip s t).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [← dist_eq_norm]
    exact (hη_bd s hs).le
  have hlt : C * (ε / (C + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  exact hbd.trans_lt hlt

private lemma step2_spatial_flux_tendsto {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    {c : ℝ → TauCeti.W1p volume Ω 2}
    {m : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hc_mem : MemLp c 2 (volume.restrict (Ioo 0 T)))
    (hm_mem : MemLp m 2 (volume.restrict (Ioo 0 T)))
    (hc_bd : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ TauCeti.W1p.value (c t) x ∧ TauCeti.W1p.value (c t) x ≤ 1) :
    Tendsto (fun σ : ℝ ↦
      ∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        timeCutoff T σ t * inner ℝ (Real.sqrt (TauCeti.W1p.value (c t) x) • m t x)
          ((TauCeti.W1p.value (c t) x + δ)⁻¹ • TauCeti.W1p.gradient (c t) x))
      (𝓝[>] 0)
      (𝓝 (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        inner ℝ (Real.sqrt (TauCeti.W1p.value (c t) x) • m t x)
          ((TauCeti.W1p.value (c t) x + δ)⁻¹ • TauCeti.W1p.gradient (c t) x))) := by
  have := isFiniteMeasure_of_isBounded_ent hΩ
  have := isFiniteMeasure_Ioo_ent T
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hc_val_mem : MemLp (fun t ↦ TauCeti.W1p.value (c t)) 2 (volume.restrict (Ioo 0 T)) :=
    ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp_memLp' hc_mem).ae_eq
      (.of_forall fun t ↦ TauCeti.W1p.valueL_apply (c t))
  have hg_mem : MemLp (fun t ↦ TauCeti.W1p.gradient (c t)) 2 (volume.restrict (Ioo 0 T)) :=
    ((TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).comp_memLp' hc_mem).ae_eq
      (.of_forall fun t ↦ TauCeti.W1p.gradientL_apply (c t))
  let J : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2 μΩ :=
    fun t ↦ sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c t)) (m t)
  let K : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2 μΩ :=
    fun t ↦ invAddClampedSmulLp δ hδ (TauCeti.W1p.value (c t)) (TauCeti.W1p.gradient (c t))
  have hJ_mem : MemLp J 2 (volume.restrict (Ioo 0 T)) :=
    memLp_sqrtClampedSmulLp zero_le_one hc_mem hm_mem
  have hK_mem : MemLp K 2 (volume.restrict (Ioo 0 T)) :=
    memLp_invAddClampedSmulLp hδ hc_val_mem hg_mem
  let φ : ℝ → ℝ := fun t ↦ ⟪J t, K t⟫_ℝ
  have hφ_int : IntegrableOn φ (Ioo 0 T) volume := hJ_mem.integrable_inner hK_mem
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∫ x in ↑Ω, inner ℝ (Real.sqrt (TauCeti.W1p.value (c t) x) • m t x)
        ((TauCeti.W1p.value (c t) x + δ)⁻¹ • TauCeti.W1p.gradient (c t) x)) = φ t := by
    filter_upwards [hc_bd] with t ht
    rw [show φ t = ⟪J t, K t⟫_ℝ from rfl, L2.inner_def (𝕜 := ℝ)]
    refine integral_congr_ae ?_
    filter_upwards [sqrtClampedSmulLp_apply_ae zero_le_one ht (m t),
      invAddClampedSmulLp_apply_ae hδ ht (TauCeti.W1p.gradient (c t))] with x hJx hKx
    rw [hJx, hKx, real_inner_comm]
  have hcut_eq : ∀ σ : ℝ,
      (∫ t in Ioo 0 T, ∫ x in ↑Ω, timeCutoff T σ t *
        inner ℝ (Real.sqrt (TauCeti.W1p.value (c t) x) • m t x)
          ((TauCeti.W1p.value (c t) x + δ)⁻¹ • TauCeti.W1p.gradient (c t) x)) =
      ∫ t in Ioo 0 T, timeCutoff T σ t * φ t := fun σ ↦ by
    refine integral_congr_ae (hslice.mono fun t ht ↦ ?_)
    dsimp only
    rw [integral_const_mul, ht]
  have hlim_eq :
      (∫ t in Ioo 0 T, ∫ x in ↑Ω,
        inner ℝ (Real.sqrt (TauCeti.W1p.value (c t) x) • m t x)
          ((TauCeti.W1p.value (c t) x + δ)⁻¹ • TauCeti.W1p.gradient (c t) x)) =
      ∫ t in Ioo 0 T, φ t :=
    integral_congr_ae hslice
  simp_rw [hcut_eq, hlim_eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ |φ t|) ?_ ?_ hφ_int.abs ?_
  · filter_upwards [Ioo_mem_nhdsGT (div_pos hT four_pos)] with σ ⟨hσ, hσT⟩
    exact ((continuous_timeCutoff hσ hσT).aestronglyMeasurable.restrict).mul
      hφ_int.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (div_pos hT four_pos)] with σ ⟨hσ, hσT⟩
    refine .of_forall fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |timeCutoff T σ t| * |φ t| ≤ 1 * |φ t| :=
          mul_le_mul_of_nonneg_right (abs_timeCutoff_le_one hσ hσT t) (abs_nonneg _)
      _ = |φ t| := one_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [one_mul] using (tendsto_timeCutoff_ae T t ht).mul_const (φ t)

/-- Componentwise regularized entropy balance obtained in the limit `σ → 0⁺` at fixed `δ > 0`. -/
theorem entropy_identity_step2_sigma {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T : ℝ} {hT : 0 < T} {D : Fin n → Fin n → ℝ}
    {c₀ : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {w : Fin n → C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hsol : IsWeakMaxwellStefanSolution Ω hT D c₀ c s m w)
    (i : Fin n) {δ : ℝ} (hδ : 0 < δ) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ((c₀ i : _ → ℝ) x + δ) * Real.log ((c₀ i : _ → ℝ) x + δ)) -
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ((w i ⟨T, right_mem_Icc.mpr hT.le⟩ : _ → ℝ) x + δ) *
        Real.log ((w i ⟨T, right_mem_Icc.mpr hT.le⟩ : _ → ℝ) x + δ)) -
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), (c₀ i : _ → ℝ) x) +
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      (w i ⟨T, right_mem_Icc.mpr hT.le⟩ : _ → ℝ) x) +
    (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      inner ℝ (Real.sqrt (TauCeti.W1p.value (c i t) x) • m i t x)
        ((TauCeti.W1p.value (c i t) x + δ)⁻¹ • TauCeti.W1p.gradient (c i t) x)) = 0 := by
  have := isFiniteMeasure_of_isBounded_ent hΩ
  have := isFiniteMeasure_Ioo_ent T
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let gLog : ℝ → ℝ := fun t ↦ ∫ x in ↑Ω,
    ((w i (projIcc 0 T hT.le t) : _ → ℝ) x + δ) *
      Real.log ((w i (projIcc 0 T hT.le t) : _ → ℝ) x + δ)
  let gLin : ℝ → ℝ := fun t ↦ ∫ x in ↑Ω, (w i (projIcc 0 T hT.le t) : _ → ℝ) x
  have hgLog_cont : ContinuousOn gLog (Icc 0 T) :=
    continuousOn_setIntegral_regLog hΩ hT hδ (w i) fun t ↦ (hsol.w_simplex_ae t).1 i
  have hgLin_cont : ContinuousOn gLin (Icc 0 T) := by
    let oneLp : Lp ℝ 2 μΩ := Lp.const 2 μΩ (1 : ℝ)
    have h1_ae : (oneLp : _ → ℝ) =ᵐ[μΩ] fun _ ↦ (1 : ℝ) := Lp.coeFn_const 2 μΩ (1 : ℝ)
    have heq : gLin = fun t ↦ ⟪w i (projIcc 0 T hT.le t), oneLp⟫_ℝ := funext fun t ↦ by
      dsimp only [gLin]
      rw [L2.inner_def (𝕜 := ℝ)]
      refine integral_congr_ae (h1_ae.mono fun x hx ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, hx, one_mul]
    rw [heq]
    exact ((w i).continuous.comp continuous_projIcc |>.inner continuous_const).continuousOn
  have h1 := tendsto_inv_smul_integral_Ioo_left hT hgLog_cont
  have h2 := tendsto_inv_smul_integral_Ioo_right hT hgLog_cont
  have h3 := tendsto_inv_smul_integral_Ioo_left hT hgLin_cont
  have h4 := tendsto_inv_smul_integral_Ioo_right hT hgLin_cont
  have h5 := step2_spatial_flux_tendsto hΩ hT hδ (hsol.pde.c_memLp i) (hsol.pde.m_memLp i)
    (hsol.pde.c_mem_Icc_ae i)
  have hcomb := (((h1.sub h2).sub h3).add h4).add h5
  have h_match : ∀ (a b : ℝ) (hab : Ioo a b ⊆ Ioo 0 T) (g : ℝ → ℝ) (F : Lp ℝ 2 μΩ → ℝ),
      (∀ t, g t = F (w i (projIcc 0 T hT.le t))) →
      ∫ t in Ioo a b, F (TauCeti.W1p.value (c i t)) = ∫ t in Ioo a b, g t :=
    fun a b hab g F hF ↦ integral_congr_ae <|
      (ae_restrict_of_ae_restrict_of_subset hab (hsol.value_ae_eq_w i)).mono fun t ht ↦ by
        dsimp only at ht ⊢
        rw [ht, ← hF t]
  have hev_zero :
      (fun σ ↦ (σ⁻¹ • ∫ t in Ioo σ (2 * σ), gLog t) -
          (σ⁻¹ • ∫ t in Ioo (T - 2 * σ) (T - σ), gLog t) -
          (σ⁻¹ • ∫ t in Ioo σ (2 * σ), gLin t) +
          (σ⁻¹ • ∫ t in Ioo (T - 2 * σ) (T - σ), gLin t) +
          (∫ t in Ioo 0 T, ∫ x in ↑Ω, timeCutoff T σ t *
            inner ℝ (Real.sqrt (TauCeti.W1p.value (c i t) x) • m i t x)
              ((TauCeti.W1p.value (c i t) x + δ)⁻¹ • TauCeti.W1p.gradient (c i t) x))) =ᶠ[𝓝[>] 0]
        fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos hT four_pos)] with σ ⟨hσ, hσT⟩
    have hsubL : Ioo σ (2 * σ) ⊆ Ioo 0 T := fun t ht ↦ ⟨hσ.trans ht.1, by linarith [ht.2]⟩
    have hsubR : Ioo (T - 2 * σ) (T - σ) ⊆ Ioo 0 T :=
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hl1 := h_match σ (2 * σ) hsubL gLog
      (fun u ↦ ∫ x in ↑Ω, ((u : _ → ℝ) x + δ) * Real.log ((u : _ → ℝ) x + δ)) fun _ ↦ rfl
    have hl2 := h_match (T - 2 * σ) (T - σ) hsubR gLog
      (fun u ↦ ∫ x in ↑Ω, ((u : _ → ℝ) x + δ) * Real.log ((u : _ → ℝ) x + δ)) fun _ ↦ rfl
    have hl3 := h_match σ (2 * σ) hsubL gLin
      (fun u ↦ ∫ x in ↑Ω, (u : _ → ℝ) x) fun _ ↦ rfl
    have hl4 := h_match (T - 2 * σ) (T - σ) hsubR gLin
      (fun u ↦ ∫ x in ↑Ω, (u : _ → ℝ) x) fun _ ↦ rfl
    simp only [smul_eq_mul]
    rw [← hl1, ← hl2, ← hl3, ← hl4]
    exact entropy_identity_step1_eps hΩ hsol i hσ hσT hδ
  have hlim_zero :
      gLog 0 - gLog T - gLin 0 + gLin T +
        (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          inner ℝ (Real.sqrt (TauCeti.W1p.value (c i t) x) • m i t x)
            ((TauCeti.W1p.value (c i t) x + δ)⁻¹ • TauCeti.W1p.gradient (c i t) x)) = 0 :=
    tendsto_nhds_unique hcomb (tendsto_const_nhds.congr' hev_zero.symm)
  simpa only [gLog, gLin, projIcc_of_mem hT.le (left_mem_Icc.mpr hT.le),
    projIcc_of_mem hT.le (right_mem_Icc.mpr hT.le), hsol.init_eq i] using hlim_zero

end Step2

/-! ### Step 3 (`\eqref{eneq}`), total summation (`\label{final}`), and Theorem 2 -/

section Step3AndTheorem2

private lemma abs_mul_log_le_of_mem_Icc {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    |r * Real.log r| ≤ max 1 (2 * Real.log 2) := by
  rcases eq_or_lt_of_le hr0 with rfl | hpos
  · simp
  · rcases le_or_gt r 1 with hle1 | hgt1
    · have hinv : Real.log r⁻¹ ≤ r⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      have hmul : r * Real.log r⁻¹ ≤ r * (r⁻¹ - 1) := mul_le_mul_of_nonneg_left hinv hr0
      rw [Real.log_inv, mul_neg, mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at hmul
      have hneg : r * Real.log r ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hr0 (Real.log_nonpos hr0 hle1)
      rw [abs_of_nonpos hneg]
      exact (by linarith : -(r * Real.log r) ≤ 1).trans (le_max_left _ _)
    · have hnn : 0 ≤ r * Real.log r := mul_nonneg hr0 (Real.log_nonneg hgt1.le)
      have hlog : Real.log r ≤ Real.log 2 := Real.log_le_log hpos hr2
      rw [abs_of_nonneg hnn]
      exact (mul_le_mul hr2 hlog (Real.log_nonneg hgt1.le) zero_le_two).trans (le_max_right _ _)

private lemma step3_boundary_tendsto {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hu_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ (u : _ → ℝ) x ∧ (u : _ → ℝ) x ≤ 1) :
    Tendsto (fun δ : ℝ ↦
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ((u : _ → ℝ) x + δ) * Real.log ((u : _ → ℝ) x + δ)) -
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), (u : _ → ℝ) x)
      (𝓝[>] 0)
      (𝓝 (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), boltzmannIntegrand ((u : _ → ℝ) x))) := by
  have := isFiniteMeasure_of_isBounded_ent hΩ
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let C : ℝ := max 1 (2 * Real.log 2)
  have hlog_lim : Tendsto (fun δ : ℝ ↦
      ∫ x in ↑Ω, ((u : _ → ℝ) x + δ) * Real.log ((u : _ → ℝ) x + δ))
      (𝓝[>] 0) (𝓝 (∫ x in ↑Ω, (u : _ → ℝ) x * Real.log ((u : _ → ℝ) x))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ C) ?_ ?_ (integrable_const _) ?_
    · refine .of_forall fun δ ↦ ?_
      exact Real.continuous_mul_log.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable u).add aestronglyMeasurable_const)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ ⟨hδ0, hδ1⟩
      filter_upwards [hu_bd] with x hx
      rw [Real.norm_eq_abs]
      exact abs_mul_log_le_of_mem_Icc (by linarith [hx.1]) (by linarith [hx.2])
    · refine .of_forall fun x ↦ ?_
      have hsum : Tendsto (fun δ : ℝ ↦ (u : _ → ℝ) x + δ) (𝓝[>] 0) (𝓝 ((u : _ → ℝ) x)) := by
        have h : Tendsto (fun δ : ℝ ↦ (u : _ → ℝ) x + δ) (𝓝 0) (𝓝 ((u : _ → ℝ) x + 0)) :=
          (continuous_const.add continuous_id).tendsto 0
        rw [add_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      exact Real.continuous_mul_log.continuousAt.tendsto.comp hsum
  have hint_log : Integrable (fun x ↦ (u : _ → ℝ) x * Real.log ((u : _ → ℝ) x)) μΩ := by
    refine (integrable_const C).mono'
      (Real.continuous_mul_log.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) ?_
    filter_upwards [hu_bd] with x hx
    rw [Real.norm_eq_abs]
    exact abs_mul_log_le_of_mem_Icc hx.1 (by linarith [hx.2])
  have hint_u : Integrable (u : _ → ℝ) μΩ := (Lp.memLp u).integrable one_le_two
  have hlim_eq :
      (∫ x in ↑Ω, (u : _ → ℝ) x * Real.log ((u : _ → ℝ) x)) - (∫ x in ↑Ω, (u : _ → ℝ) x) =
      ∫ x in ↑Ω, boltzmannIntegrand ((u : _ → ℝ) x) := by
    rw [← integral_sub hint_log hint_u]
    refine integral_congr_ae (hu_bd.mono fun x hx ↦ ?_)
    dsimp only
    rw [boltzmannIntegrand_eq_of_nonneg hx.1]
    ring
  rw [← hlim_eq]
  exact hlog_lim.sub_const _

private lemma step3_flux_slice_tendsto {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {c s : TauCeti.W1p volume Ω 2}
    (m : Lp (EuclideanSpace ℝ (Fin N)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hc_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value c x ∧ TauCeti.W1p.value c x ≤ 1)
    (hs_val : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value s x = Real.sqrt (TauCeti.W1p.value c x)) :
    Tendsto (fun δ : ℝ ↦
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        inner ℝ (Real.sqrt (TauCeti.W1p.value c x) • m x)
          ((TauCeti.W1p.value c x + δ)⁻¹ • TauCeti.W1p.gradient c x))
      (𝓝[>] 0)
      (𝓝 (2 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        inner ℝ (m x) (TauCeti.W1p.gradient s x))) := by
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hs_bd : ∀ᵐ x ∂μΩ, 0 ≤ TauCeti.W1p.value s x ∧ TauCeti.W1p.value s x ≤ 1 := by
    filter_upwards [hc_bd, hs_val] with x hcx hsx
    rw [hsx]
    exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hcx.2).trans_eq Real.sqrt_one⟩
  have hsq : TauCeti.W1p.value c =ᵐ[μΩ] fun x ↦ TauCeti.W1p.value s x ^ 2 := by
    filter_upwards [hc_bd, hs_val] with x hcx hsx
    rw [hsx, Real.sq_sqrt hcx.1]
  have hgrad_c := w1p_gradient_sq_ae_eq hs_bd hsq
  have hlevel := TauCeti.W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofNat_ne_top s 0
  have hint_dom : Integrable (fun x ↦ 2 * (‖m x‖ * ‖TauCeti.W1p.gradient s x‖)) μΩ :=
    ((Lp.memLp m).norm.integrable_mul (Lp.memLp (TauCeti.W1p.gradient s)).norm).const_mul 2
  have hconv : Tendsto (fun δ : ℝ ↦
      ∫ x in ↑Ω, inner ℝ (Real.sqrt (TauCeti.W1p.value c x) • m x)
        ((TauCeti.W1p.value c x + δ)⁻¹ • TauCeti.W1p.gradient c x))
      (𝓝[>] 0)
      (𝓝 (∫ x in ↑Ω, 2 * inner ℝ (m x) (TauCeti.W1p.gradient s x))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ 2 * (‖m x‖ * ‖TauCeti.W1p.gradient s x‖)) ?_ ?_ hint_dom ?_
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      let jLp := sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value c) m
      let kLp := invAddClampedSmulLp δ hδ (TauCeti.W1p.value c) (TauCeti.W1p.gradient c)
      refine ((Lp.aestronglyMeasurable jLp).inner (Lp.aestronglyMeasurable kLp)).congr ?_
      filter_upwards [sqrtClampedSmulLp_apply_ae zero_le_one hc_bd m,
        invAddClampedSmulLp_apply_ae hδ hc_bd (TauCeti.W1p.gradient c)] with x hj hk
      rw [hj, hk]
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      filter_upwards [hc_bd, hs_val, hgrad_c] with x hcx hsx hgcx
      have hid : inner ℝ (Real.sqrt (TauCeti.W1p.value c x) • m x)
          ((TauCeti.W1p.value c x + δ)⁻¹ • TauCeti.W1p.gradient c x) =
          (2 * (TauCeti.W1p.value c x / (TauCeti.W1p.value c x + δ))) *
            inner ℝ (m x) (TauCeti.W1p.gradient s x) := by
        rw [hgcx, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, ← hsx,
          ← mul_assoc _ _ (inner ℝ (m x) (TauCeti.W1p.gradient s x)),
          ← mul_assoc _ _ (inner ℝ (m x) (TauCeti.W1p.gradient s x)),
          show TauCeti.W1p.value s x *
              ((TauCeti.W1p.value c x + δ)⁻¹ * (2 * TauCeti.W1p.value s x)) =
            2 * ((TauCeti.W1p.value s x ^ 2) / (TauCeti.W1p.value c x + δ)) by ring,
          hsx, Real.sq_sqrt hcx.1]
      rw [hid, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos zero_lt_two]
      have hdiv_nn : 0 ≤ TauCeti.W1p.value c x / (TauCeti.W1p.value c x + δ) :=
        div_nonneg hcx.1 (by linarith [hcx.1])
      have hdiv_le : TauCeti.W1p.value c x / (TauCeti.W1p.value c x + δ) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) (by linarith [hcx.1])
      rw [abs_of_nonneg hdiv_nn, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (abs_nonneg _) hdiv_le).trans (abs_real_inner_le_norm _ _))
        zero_le_two
    · filter_upwards [hc_bd, hs_val, hgrad_c, hlevel] with x hcx hsx hgcx hlev
      by_cases hc0 : TauCeti.W1p.value c x = 0
      · have hs0 : TauCeti.W1p.value s x = 0 := by rw [hsx, hc0, Real.sqrt_zero]
        have hgs0 : TauCeti.W1p.gradient s x = 0 := hlev hs0
        simp [hc0, hgs0]
      · have hpos : 0 < TauCeti.W1p.value c x := lt_of_le_of_ne hcx.1 (Ne.symm hc0)
        have heq_f : ∀ δ : ℝ,
            inner ℝ (Real.sqrt (TauCeti.W1p.value c x) • m x)
              ((TauCeti.W1p.value c x + δ)⁻¹ • TauCeti.W1p.gradient c x) =
            (2 * (TauCeti.W1p.value c x / (TauCeti.W1p.value c x + δ))) *
              inner ℝ (m x) (TauCeti.W1p.gradient s x) := fun δ ↦ by
          rw [hgcx, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, ← hsx,
            ← mul_assoc _ _ (inner ℝ (m x) (TauCeti.W1p.gradient s x)),
            ← mul_assoc _ _ (inner ℝ (m x) (TauCeti.W1p.gradient s x)),
            show TauCeti.W1p.value s x *
                ((TauCeti.W1p.value c x + δ)⁻¹ * (2 * TauCeti.W1p.value s x)) =
              2 * ((TauCeti.W1p.value s x ^ 2) / (TauCeti.W1p.value c x + δ)) by ring,
            hsx, Real.sq_sqrt hcx.1]
        simp_rw [heq_f]
        have hsum_t : Tendsto (fun δ : ℝ ↦ TauCeti.W1p.value c x + δ) (𝓝[>] 0)
            (𝓝 (TauCeti.W1p.value c x)) := by
          have h : Tendsto (fun δ : ℝ ↦ TauCeti.W1p.value c x + δ) (𝓝 0)
              (𝓝 (TauCeti.W1p.value c x + 0)) :=
            (continuous_const.add continuous_id).tendsto 0
          rw [add_zero] at h
          exact h.mono_left nhdsWithin_le_nhds
        have hratio : Tendsto (fun δ : ℝ ↦ TauCeti.W1p.value c x / (TauCeti.W1p.value c x + δ))
            (𝓝[>] 0) (𝓝 1) := by
          have hdiv := (tendsto_const_nhds (x := TauCeti.W1p.value c x)).div hsum_t hpos.ne'
          rw [div_self hpos.ne'] at hdiv
          exact hdiv
        simpa only [mul_one] using
          ((tendsto_const_nhds (x := (2 : ℝ))).mul hratio).mul_const
            (inner ℝ (m x) (TauCeti.W1p.gradient s x))
  simpa only [integral_const_mul] using hconv

private lemma step3_flux_tendsto {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {T : ℝ} {c s : ℝ → TauCeti.W1p volume Ω 2}
    {m : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hc_mem : MemLp c 2 (volume.restrict (Ioo 0 T)))
    (hs_mem : MemLp s 2 (volume.restrict (Ioo 0 T)))
    (hm_mem : MemLp m 2 (volume.restrict (Ioo 0 T)))
    (hc_bd : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ TauCeti.W1p.value (c t) x ∧ TauCeti.W1p.value (c t) x ≤ 1)
    (hs_val : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        TauCeti.W1p.value (s t) x = Real.sqrt (TauCeti.W1p.value (c t) x)) :
    Tendsto (fun δ : ℝ ↦
      ∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        inner ℝ (Real.sqrt (TauCeti.W1p.value (c t) x) • m t x)
          ((TauCeti.W1p.value (c t) x + δ)⁻¹ • TauCeti.W1p.gradient (c t) x))
      (𝓝[>] 0)
      (𝓝 (2 * ∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        inner ℝ (m t x) (TauCeti.W1p.gradient (s t) x))) := by
  have := isFiniteMeasure_Ioo_ent T
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hc_val_mem : MemLp (fun t ↦ TauCeti.W1p.value (c t)) 2 (volume.restrict (Ioo 0 T)) :=
    ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp_memLp' hc_mem).ae_eq
      (.of_forall fun t ↦ TauCeti.W1p.valueL_apply (c t))
  have hg_c_mem : MemLp (fun t ↦ TauCeti.W1p.gradient (c t)) 2 (volume.restrict (Ioo 0 T)) :=
    ((TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).comp_memLp' hc_mem).ae_eq
      (.of_forall fun t ↦ TauCeti.W1p.gradientL_apply (c t))
  have hg_s_mem : MemLp (fun t ↦ TauCeti.W1p.gradient (s t)) 2 (volume.restrict (Ioo 0 T)) :=
    ((TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).comp_memLp' hs_mem).ae_eq
      (.of_forall fun t ↦ TauCeti.W1p.gradientL_apply (s t))
  let J : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2 μΩ :=
    fun t ↦ sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c t)) (m t)
  have hJ_mem : MemLp J 2 (volume.restrict (Ioo 0 T)) :=
    memLp_sqrtClampedSmulLp zero_le_one hc_mem hm_mem
  have hint_dom : Integrable (fun t ↦ 2 * (‖m t‖ * ‖TauCeti.W1p.gradient (s t)‖))
      (volume.restrict (Ioo 0 T)) :=
    (hm_mem.norm.integrable_mul hg_s_mem.norm).const_mul 2
  have hconv : Tendsto (fun δ : ℝ ↦
      ∫ t in Ioo 0 T, ∫ x in ↑Ω,
        inner ℝ (Real.sqrt (TauCeti.W1p.value (c t) x) • m t x)
          ((TauCeti.W1p.value (c t) x + δ)⁻¹ • TauCeti.W1p.gradient (c t) x))
      (𝓝[>] 0)
      (𝓝 (∫ t in Ioo 0 T, 2 * ∫ x in ↑Ω,
        inner ℝ (m t x) (TauCeti.W1p.gradient (s t) x))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ 2 * (‖m t‖ * ‖TauCeti.W1p.gradient (s t)‖)) ?_ ?_ hint_dom ?_
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      let K := fun t ↦
        invAddClampedSmulLp δ hδ (TauCeti.W1p.value (c t)) (TauCeti.W1p.gradient (c t))
      have hK_mem := memLp_invAddClampedSmulLp hδ hc_val_mem hg_c_mem
      refine (hJ_mem.integrable_inner hK_mem).aestronglyMeasurable.congr ?_
      filter_upwards [hc_bd] with t ht
      rw [L2.inner_def (𝕜 := ℝ)]
      refine integral_congr_ae ?_
      filter_upwards [sqrtClampedSmulLp_apply_ae zero_le_one ht (m t),
        invAddClampedSmulLp_apply_ae hδ ht (TauCeti.W1p.gradient (c t))] with x hj hk
      rw [hj, hk, real_inner_comm]
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      filter_upwards [hc_bd, hs_val] with t hct hst
      have hs_bd : ∀ᵐ x ∂μΩ, 0 ≤ TauCeti.W1p.value (s t) x ∧ TauCeti.W1p.value (s t) x ≤ 1 := by
        filter_upwards [hct, hst] with x hcx hsx
        rw [hsx]
        exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hcx.2).trans_eq Real.sqrt_one⟩
      have hsq : TauCeti.W1p.value (c t) =ᵐ[μΩ] fun x ↦ TauCeti.W1p.value (s t) x ^ 2 := by
        filter_upwards [hct, hst] with x hcx hsx
        rw [hsx, Real.sq_sqrt hcx.1]
      have hgrad_c := w1p_gradient_sq_ae_eq hs_bd hsq
      have h_int_x : Integrable (fun x ↦
          inner ℝ (Real.sqrt (TauCeti.W1p.value (c t) x) • m t x)
            ((TauCeti.W1p.value (c t) x + δ)⁻¹ • TauCeti.W1p.gradient (c t) x)) μΩ := by
        let jLp := J t
        let kLp := invAddClampedSmulLp δ hδ (TauCeti.W1p.value (c t)) (TauCeti.W1p.gradient (c t))
        refine ((Lp.memLp jLp).integrable_inner (Lp.memLp kLp)).congr ?_
        filter_upwards [sqrtClampedSmulLp_apply_ae zero_le_one hct (m t),
          invAddClampedSmulLp_apply_ae hδ hct (TauCeti.W1p.gradient (c t))] with x hj hk
        dsimp only [jLp, kLp]
        rw [hj, hk]
      have hint_2 : Integrable (fun x ↦ 2 * (‖m t x‖ * ‖TauCeti.W1p.gradient (s t) x‖)) μΩ :=
        ((Lp.memLp (m t)).norm.integrable_mul
          (Lp.memLp (TauCeti.W1p.gradient (s t))).norm).const_mul 2
      rw [Real.norm_eq_abs]
      calc |∫ x in ↑Ω, inner ℝ (Real.sqrt (TauCeti.W1p.value (c t) x) • m t x)
              ((TauCeti.W1p.value (c t) x + δ)⁻¹ • TauCeti.W1p.gradient (c t) x)|
          ≤ ∫ x in ↑Ω, ‖inner ℝ (Real.sqrt (TauCeti.W1p.value (c t) x) • m t x)
              ((TauCeti.W1p.value (c t) x + δ)⁻¹ • TauCeti.W1p.gradient (c t) x)‖ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x in ↑Ω, 2 * (‖m t x‖ * ‖TauCeti.W1p.gradient (s t) x‖) := by
            refine integral_mono_ae h_int_x.norm hint_2 ?_
            filter_upwards [hct, hst, hgrad_c] with x hcx hsx hgcx
            have hid : inner ℝ (Real.sqrt (TauCeti.W1p.value (c t) x) • m t x)
                ((TauCeti.W1p.value (c t) x + δ)⁻¹ • TauCeti.W1p.gradient (c t) x) =
                (2 * (TauCeti.W1p.value (c t) x / (TauCeti.W1p.value (c t) x + δ))) *
                  inner ℝ (m t x) (TauCeti.W1p.gradient (s t) x) := by
              rw [hgcx, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, ← hsx,
                ← mul_assoc _ _ (inner ℝ (m t x) (TauCeti.W1p.gradient (s t) x)),
                ← mul_assoc _ _ (inner ℝ (m t x) (TauCeti.W1p.gradient (s t) x)),
                show TauCeti.W1p.value (s t) x *
                    ((TauCeti.W1p.value (c t) x + δ)⁻¹ * (2 * TauCeti.W1p.value (s t) x)) =
                  2 * ((TauCeti.W1p.value (s t) x ^ 2) / (TauCeti.W1p.value (c t) x + δ)) by ring,
                hsx, Real.sq_sqrt hcx.1]
            rw [hid, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos zero_lt_two]
            have hdiv_nn : 0 ≤ TauCeti.W1p.value (c t) x / (TauCeti.W1p.value (c t) x + δ) :=
              div_nonneg hcx.1 (by linarith [hcx.1])
            have hdiv_le : TauCeti.W1p.value (c t) x / (TauCeti.W1p.value (c t) x + δ) ≤ 1 :=
              div_le_one_of_le₀ (by linarith) (by linarith [hcx.1])
            rw [abs_of_nonneg hdiv_nn, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              ((mul_le_of_le_one_left (abs_nonneg _) hdiv_le).trans (abs_real_inner_le_norm _ _))
              zero_le_two
        _ = 2 * ∫ x in ↑Ω, ‖m t x‖ * ‖TauCeti.W1p.gradient (s t) x‖ := integral_const_mul _ _
        _ ≤ 2 * (‖m t‖ * ‖TauCeti.W1p.gradient (s t)‖) :=
            mul_le_mul_of_nonneg_left
              (l2_integral_norm_mul_norm_le (m t) (TauCeti.W1p.gradient (s t))) zero_le_two
    · filter_upwards [hc_bd, hs_val] with t hct hst
      exact step3_flux_slice_tendsto (m t) hct hst
  simpa only [integral_const_mul] using hconv

/-- Componentwise Boltzmann entropy equality on `(0, T)` obtained in the limit `δ → 0⁺`. -/
theorem entropy_identity_step3_delta {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T : ℝ} {hT : 0 < T} {D : Fin n → Fin n → ℝ}
    {c₀ : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {w : Fin n → C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hsol : IsWeakMaxwellStefanSolution Ω hT D c₀ c s m w) (i : Fin n) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      boltzmannIntegrand ((w i ⟨T, right_mem_Icc.mpr hT.le⟩ : _ → ℝ) x)) -
    2 * (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      inner ℝ (m i t x) (TauCeti.W1p.gradient (s i t) x)) =
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), boltzmannIntegrand ((c₀ i : _ → ℝ) x) := by
  have hc0_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ (c₀ i : _ → ℝ) x ∧ (c₀ i : _ → ℝ) x ≤ 1 := by
    simpa only [hsol.init_eq i] using (hsol.w_simplex_ae ⟨0, left_mem_Icc.mpr hT.le⟩).1 i
  have hcT_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ (w i ⟨T, right_mem_Icc.mpr hT.le⟩ : _ → ℝ) x ∧
        (w i ⟨T, right_mem_Icc.mpr hT.le⟩ : _ → ℝ) x ≤ 1 :=
    (hsol.w_simplex_ae ⟨T, right_mem_Icc.mpr hT.le⟩).1 i
  have h1 := step3_boundary_tendsto hΩ hc0_bd
  have h2 := step3_boundary_tendsto hΩ hcT_bd
  have h3 := step3_flux_tendsto (hsol.pde.c_memLp i) (hsol.pde.s_memLp i) (hsol.pde.m_memLp i)
    (hsol.pde.c_mem_Icc_ae i) (hsol.pde.s_value_ae i)
  have hcomb := (h1.sub h2).add h3
  have hev_zero :
      (fun δ : ℝ ↦
        ((∫ x in ↑Ω, ((c₀ i : _ → ℝ) x + δ) * Real.log ((c₀ i : _ → ℝ) x + δ)) -
          ∫ x in ↑Ω, (c₀ i : _ → ℝ) x) -
        ((∫ x in ↑Ω, ((w i ⟨T, right_mem_Icc.mpr hT.le⟩ : _ → ℝ) x + δ) *
            Real.log ((w i ⟨T, right_mem_Icc.mpr hT.le⟩ : _ → ℝ) x + δ)) -
          ∫ x in ↑Ω, (w i ⟨T, right_mem_Icc.mpr hT.le⟩ : _ → ℝ) x) +
        ∫ t in Ioo 0 T, ∫ x in ↑Ω,
          inner ℝ (Real.sqrt (TauCeti.W1p.value (c i t) x) • m i t x)
            ((TauCeti.W1p.value (c i t) x + δ)⁻¹ • TauCeti.W1p.gradient (c i t) x)) =ᶠ[𝓝[>] 0]
        0 := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    simp only [Pi.zero_apply]
    linarith [entropy_identity_step2_sigma hΩ hsol i hδ]
  have hlim_zero :
      ((∫ x in ↑Ω, boltzmannIntegrand ((c₀ i : _ → ℝ) x)) -
        ∫ x in ↑Ω, boltzmannIntegrand ((w i ⟨T, right_mem_Icc.mpr hT.le⟩ : _ → ℝ) x)) +
      2 * ∫ t in Ioo 0 T, ∫ x in ↑Ω, inner ℝ (m i t x) (TauCeti.W1p.gradient (s i t) x) = 0 :=
    tendsto_nhds_unique hcomb (tendsto_const_nhds.congr' hev_zero.symm)
  linarith

/-- Total Boltzmann entropy identity at `t = T` summed over all species in terms of the
regularized fluxes `mᵢ`. -/
theorem entropy_identity_total {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T : ℝ} {hT : 0 < T} {D : Fin n → Fin n → ℝ}
    {c₀ : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {w : Fin n → C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hsol : IsWeakMaxwellStefanSolution Ω hT D c₀ c s m w) :
    boltzmannEntropy Ω (fun i ↦ w i ⟨T, right_mem_Icc.mpr hT.le⟩) +
      (1 / 2 : ℝ) * ∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ∑ i, ∑ j ∈ Finset.univ.erase i, (1 / D i j) *
          ‖Real.sqrt (TauCeti.W1p.value (c j t) x) • m i t x -
            Real.sqrt (TauCeti.W1p.value (c i t) x) • m j t x‖ ^ 2 =
      boltzmannEntropy Ω c₀ := by
  have := isFiniteMeasure_Ioo_ent T
  have hg_s_mem : ∀ i, MemLp (fun t ↦ TauCeti.W1p.gradient (s i t)) 2
      (volume.restrict (Ioo 0 T)) := fun i ↦
    ((TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).comp_memLp'
      (hsol.pde.s_memLp i)).ae_eq (.of_forall fun t ↦ TauCeti.W1p.gradientL_apply (s i t))
  have hint_t : ∀ i, IntegrableOn
      (fun t ↦ ∫ x in ↑Ω, inner ℝ (m i t x) (TauCeti.W1p.gradient (s i t) x))
      (Ioo 0 T) volume := fun i ↦ by
    refine ((hsol.pde.m_memLp i).integrable_inner (hg_s_mem i)).congr (.of_forall fun t ↦ ?_)
    dsimp only
    rw [L2.inner_def (𝕜 := ℝ)]
  have hint_x : ∀ i t, Integrable
      (fun x ↦ inner ℝ (m i t x) (TauCeti.W1p.gradient (s i t) x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := fun i t ↦
    (Lp.memLp (m i t)).integrable_inner (Lp.memLp (TauCeti.W1p.gradient (s i t)))
  have hsum_i :
      boltzmannEntropy Ω (fun i ↦ w i ⟨T, right_mem_Icc.mpr hT.le⟩) -
        2 * ∑ i, ∫ t in Ioo 0 T, ∫ x in ↑Ω, inner ℝ (m i t x) (TauCeti.W1p.gradient (s i t) x) =
      boltzmannEntropy Ω c₀ := by
    simp only [boltzmannEntropy_def]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ entropy_identity_step3_delta hΩ hsol i
  have hdiss :
      -(2 : ℝ) * ∑ i, ∫ t in Ioo 0 T,
        ∫ x in ↑Ω, inner ℝ (m i t x) (TauCeti.W1p.gradient (s i t) x) =
      (1 / 2 : ℝ) * ∫ t in Ioo 0 T, ∫ x in ↑Ω,
        ∑ i, ∑ j ∈ Finset.univ.erase i, (1 / D i j) *
          ‖Real.sqrt (TauCeti.W1p.value (c j t) x) • m i t x -
            Real.sqrt (TauCeti.W1p.value (c i t) x) • m j t x‖ ^ 2 := by
    rw [← integral_finsetSum _ fun i _ ↦ hint_t i, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hsol.pde.c_nonneg, hsol.pde.flux_ae] with t hct hflux
    rw [← integral_finsetSum _ fun i _ ↦ hint_x i t, ← integral_const_mul,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hct, hflux] with x hcx hfx
    exact isMaxwellStefanFlux_dissipation_eq hsol.pde.hD hcx hfx
  linarith [hsum_i, hdiss]

/-- Boltzmann entropy equality for all `t ∈ (0, T]` in terms of the regularized fluxes `mᵢ`. -/
theorem theorem_2_entropy_identity_of_m {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T : ℝ} {hT : 0 < T} {D : Fin n → Fin n → ℝ}
    {c₀ : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {w : Fin n → C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hsol : IsWeakMaxwellStefanSolution Ω hT D c₀ c s m w)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    boltzmannEntropy Ω (fun i ↦ w i ⟨t, Ioc_subset_Icc_self ht⟩) +
      (1 / 2 : ℝ) * ∫ τ in Ioo 0 t, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ∑ i, ∑ j ∈ Finset.univ.erase i, (1 / D i j) *
          ‖Real.sqrt (TauCeti.W1p.value (c j τ) x) • m i τ x -
            Real.sqrt (TauCeti.W1p.value (c i τ) x) • m j τ x‖ ^ 2 =
      boltzmannEntropy Ω c₀ :=
  entropy_identity_total hΩ (hsol.restrict ht.1 ht.2)

private lemma integrable_dissipation_pair {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {T : ℝ} {hT : 0 < T} {D : Fin n → Fin n → ℝ}
    {c₀ : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {w : Fin n → C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hsol : IsWeakMaxwellStefanSolution Ω hT D c₀ c s m w) (i j : Fin n) :
    IntegrableOn (fun τ ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      (1 / D i j) * ‖Real.sqrt (TauCeti.W1p.value (c j τ) x) • m i τ x -
        Real.sqrt (TauCeti.W1p.value (c i τ) x) • m j τ x‖ ^ 2)
      (Ioo 0 T) volume := by
  have := isFiniteMeasure_Ioo_ent T
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let A : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2 μΩ :=
    fun τ ↦ sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c j τ)) (m i τ) -
      sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c i τ)) (m j τ)
  have hA_mem : MemLp A 2 (volume.restrict (Ioo 0 T)) :=
    (memLp_sqrtClampedSmulLp zero_le_one (hsol.pde.c_memLp j) (hsol.pde.m_memLp i)).sub
      (memLp_sqrtClampedSmulLp zero_le_one (hsol.pde.c_memLp i) (hsol.pde.m_memLp j))
  refine ((hA_mem.integrable_norm_pow two_ne_zero).const_mul (1 / D i j)).congr ?_
  filter_upwards [hsol.pde.c_mem_Icc_ae j, hsol.pde.c_mem_Icc_ae i] with τ hcj hci
  dsimp only [Pi.mul_apply, A]
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub
        (sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c j τ)) (m i τ))
        (sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c i τ)) (m j τ)),
      sqrtClampedSmulLp_apply_ae zero_le_one hcj (m i τ),
      sqrtClampedSmulLp_apply_ae zero_le_one hci (m j τ)] with x hsub hjx hix
  rw [hsub, Pi.sub_apply, hjx, hix]

/-- Every weak solution `c` on `[0, T]` satisfies the Boltzmann entropy equality for all
`t ∈ (0, T]`, written in terms of the diffusional velocities `uᵢ = cᵢ⁻¹/² mᵢ` on `{cᵢ > 0}`
(extended by `0` on `{cᵢ = 0}`). -/
theorem theorem_2_entropy_identity {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T : ℝ} {hT : 0 < T} {D : Fin n → Fin n → ℝ}
    {c₀ : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {w : Fin n → C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hsol : IsWeakMaxwellStefanSolution Ω hT D c₀ c s m w)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    let u : Fin n → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      fun k τ x ↦ if TauCeti.W1p.value (c k τ) x = 0 then 0
        else (Real.sqrt (TauCeti.W1p.value (c k τ) x))⁻¹ • m k τ x
    boltzmannEntropy Ω (fun i ↦ w i ⟨t, Ioc_subset_Icc_self ht⟩) +
      (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
        ∫ τ in Ioo 0 t, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          (TauCeti.W1p.value (c i τ) x * TauCeti.W1p.value (c j τ) x / D i j) *
            ‖u i τ x - u j τ x‖ ^ 2 =
      boltzmannEntropy Ω c₀ := by
  intro u
  let hsol_t := hsol.restrict ht.1 ht.2
  have h1 := theorem_2_entropy_identity_of_m hΩ hsol ht
  have hint_t : ∀ i j : Fin n,
      IntegrableOn (fun τ ↦ ∫ x in ↑Ω, (1 / D i j) *
        ‖Real.sqrt (TauCeti.W1p.value (c j τ) x) • m i τ x -
          Real.sqrt (TauCeti.W1p.value (c i τ) x) • m j τ x‖ ^ 2) (Ioo 0 t) volume :=
    fun i j ↦ integrable_dissipation_pair hsol_t i j
  have hint_x : ∀ᵐ τ ∂volume.restrict (Ioo 0 t), ∀ i j : Fin n,
      Integrable (fun x ↦ (1 / D i j) *
        ‖Real.sqrt (TauCeti.W1p.value (c j τ) x) • m i τ x -
          Real.sqrt (TauCeti.W1p.value (c i τ) x) • m j τ x‖ ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    filter_upwards [ae_all_iff.mpr hsol_t.pde.c_mem_Icc_ae] with τ hτ i j
    let A : Lp (EuclideanSpace ℝ (Fin N)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
      sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c j τ)) (m i τ) -
        sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c i τ)) (m j τ)
    refine (((Lp.memLp A).integrable_norm_pow two_ne_zero).const_mul (1 / D i j)).congr ?_
    filter_upwards [Lp.coeFn_sub
          (sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c j τ)) (m i τ))
          (sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c i τ)) (m j τ)),
        sqrtClampedSmulLp_apply_ae zero_le_one (hτ j) (m i τ),
        sqrtClampedSmulLp_apply_ae zero_le_one (hτ i) (m j τ)] with x hsub hjx hix
    simp only [A, hsub, Pi.sub_apply, hjx, hix]
  have hswap_x :
      (∫ τ in Ioo 0 t, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ∑ i, ∑ j ∈ Finset.univ.erase i, (1 / D i j) *
          ‖Real.sqrt (TauCeti.W1p.value (c j τ) x) • m i τ x -
            Real.sqrt (TauCeti.W1p.value (c i τ) x) • m j τ x‖ ^ 2) =
      ∫ τ in Ioo 0 t, ∑ i, ∑ j ∈ Finset.univ.erase i,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), (1 / D i j) *
          ‖Real.sqrt (TauCeti.W1p.value (c j τ) x) • m i τ x -
            Real.sqrt (TauCeti.W1p.value (c i τ) x) • m j τ x‖ ^ 2 := by
    refine integral_congr_ae (hint_x.mono fun τ hτ ↦ ?_)
    dsimp only
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hτ i j]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hτ i j
  have hswap_t :
      (∫ τ in Ioo 0 t, ∑ i, ∑ j ∈ Finset.univ.erase i,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), (1 / D i j) *
          ‖Real.sqrt (TauCeti.W1p.value (c j τ) x) • m i τ x -
            Real.sqrt (TauCeti.W1p.value (c i τ) x) • m j τ x‖ ^ 2) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, ∫ τ in Ioo 0 t,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), (1 / D i j) *
          ‖Real.sqrt (TauCeti.W1p.value (c j τ) x) • m i τ x -
            Real.sqrt (TauCeti.W1p.value (c i τ) x) • m j τ x‖ ^ 2 := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_t i j]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint_t i j
  have hpair : ∀ i j : Fin n,
      (∫ τ in Ioo 0 t, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), (1 / D i j) *
        ‖Real.sqrt (TauCeti.W1p.value (c j τ) x) • m i τ x -
          Real.sqrt (TauCeti.W1p.value (c i τ) x) • m j τ x‖ ^ 2) =
      ∫ τ in Ioo 0 t, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        (TauCeti.W1p.value (c i τ) x * TauCeti.W1p.value (c j τ) x / D i j) *
          ‖u i τ x - u j τ x‖ ^ 2 := fun i j ↦ by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hsol_t.pde.c_nonneg, hsol_t.pde.c_sum_one,
      hsol_t.pde.flux_ae, ae_all_iff.mpr hsol_t.pde.s_value_ae] with
        τ hτ_nn hτ_sum hτ_flux hτ_s
    refine integral_congr_ae ?_
    have hlevel : ∀ k, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        TauCeti.W1p.value (s k τ) x = 0 → TauCeti.W1p.gradient (s k τ) x = 0 := fun k ↦
      TauCeti.W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofNat_ne_top (s k τ) 0
    filter_upwards [ae_all_iff.mpr hτ_nn, hτ_sum, hτ_flux, ae_all_iff.mpr hτ_s,
      ae_all_iff.mpr hlevel] with x hx_nn hx_sum hx_flux hx_s hx_lev
    exact isMaxwellStefanFlux_ae_eq_velocity_dissipation hsol.pde.hD hx_nn hx_sum hx_flux
      fun k hck ↦ hx_lev k (by rw [hx_s k, hck, Real.sqrt_zero])
  have hdiss_eq :
      (∫ τ in Ioo 0 t, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ∑ i, ∑ j ∈ Finset.univ.erase i, (1 / D i j) *
          ‖Real.sqrt (TauCeti.W1p.value (c j τ) x) • m i τ x -
            Real.sqrt (TauCeti.W1p.value (c i τ) x) • m j τ x‖ ^ 2) =
      ∑ i, ∑ j ∈ Finset.univ.erase i,
        ∫ τ in Ioo 0 t, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          (TauCeti.W1p.value (c i τ) x * TauCeti.W1p.value (c j τ) x / D i j) *
            ‖u i τ x - u j τ x‖ ^ 2 := by
    rw [hswap_x, hswap_t]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpair i j
  rw [← hdiss_eq]
  exact h1

/-- All-pairs form of the Boltzmann entropy equality for `t ∈ (0, T]` in terms of the diffusional
velocities `uᵢ` (the diagonal `i = j` terms vanish identically). -/
theorem theorem_2_entropy_identity_all_pairs {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T : ℝ} {hT : 0 < T} {D : Fin n → Fin n → ℝ}
    {c₀ : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {w : Fin n → C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hsol : IsWeakMaxwellStefanSolution Ω hT D c₀ c s m w)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    let u : Fin n → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      fun k τ x ↦ if TauCeti.W1p.value (c k τ) x = 0 then 0
        else (Real.sqrt (TauCeti.W1p.value (c k τ) x))⁻¹ • m k τ x
    boltzmannEntropy Ω (fun i ↦ w i ⟨t, Ioc_subset_Icc_self ht⟩) +
      (1 / 2 : ℝ) * ∑ i, ∑ j,
        ∫ τ in Ioo 0 t, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          (TauCeti.W1p.value (c i τ) x * TauCeti.W1p.value (c j τ) x / D i j) *
            ‖u i τ x - u j τ x‖ ^ 2 =
      boltzmannEntropy Ω c₀ := by
  intro u
  have hdiag : ∀ i : Fin n,
      (∫ τ in Ioo 0 t, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        (TauCeti.W1p.value (c i τ) x * TauCeti.W1p.value (c i τ) x / D i i) *
          ‖u i τ x - u i τ x‖ ^ 2) = 0 := fun i ↦ by
    simp only [sub_self, norm_zero, sq, mul_zero, integral_zero]
  have hsum : (∑ i, ∑ j,
      ∫ τ in Ioo 0 t, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        (TauCeti.W1p.value (c i τ) x * TauCeti.W1p.value (c j τ) x / D i j) *
          ‖u i τ x - u j τ x‖ ^ 2) =
      ∑ i, ∑ j ∈ Finset.univ.erase i,
        ∫ τ in Ioo 0 t, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          (TauCeti.W1p.value (c i τ) x * TauCeti.W1p.value (c j τ) x / D i j) *
            ‖u i τ x - u j τ x‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hdiag i, zero_add]
  rw [hsum]
  exact theorem_2_entropy_identity hΩ hsol ht

/-- Existence of a strong `C([0, T]; L²(Ω))` representative `w` together with the Boltzmann
entropy equality for all `t ∈ (0, T]`, starting from a weak Maxwell–Stefan PDE solution on a
smooth bounded domain in `ℝ^N` (`1 ≤ N`). -/
theorem theorem_2_entropy_identity_of_weakPDE {N n : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T : ℝ} (hT : 0 < T) {D : Fin n → Fin n → ℝ}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hpde : IsMaxwellStefanWeakPDE Ω T D c s m) :
    ∃ w : Fin n → C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))),
      (∀ i, (fun t ↦ TauCeti.W1p.value (c i t)) =ᵐ[volume.restrict (Ioo 0 T)]
        fun t ↦ w i (projIcc 0 T hT.le t)) ∧
      (∀ t : Icc (0 : ℝ) T,
        (∀ i, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
          0 ≤ (w i t : _ → ℝ) x ∧ (w i t : _ → ℝ) x ≤ 1) ∧
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ∑ i, (w i t : _ → ℝ) x = 1)) ∧
      ∀ {t : ℝ} (ht : t ∈ Ioc 0 T),
        let u : Fin n → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
          fun k τ x ↦ if TauCeti.W1p.value (c k τ) x = 0 then 0
            else (Real.sqrt (TauCeti.W1p.value (c k τ) x))⁻¹ • m k τ x
        boltzmannEntropy Ω (fun i ↦ w i ⟨t, Ioc_subset_Icc_self ht⟩) +
          (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
            ∫ τ in Ioo 0 t, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              (TauCeti.W1p.value (c i τ) x * TauCeti.W1p.value (c j τ) x / D i j) *
                ‖u i τ x - u j τ x‖ ^ 2 =
          boltzmannEntropy Ω (fun i ↦ w i ⟨0, left_mem_Icc.mpr hT.le⟩) := by
  obtain ⟨w, hsol⟩ := IsWeakMaxwellStefanSolution.exists_of_weakPDE hN hΩ hT hpde
  exact ⟨w, hsol.value_ae_eq_w, hsol.w_simplex_ae, fun ht ↦
    theorem_2_entropy_identity hΩ.isBounded hsol ht⟩

/-- Boltzmann entropy dissipation inequality at `t = T` and monotonicity `H(w(t)) ≤ H(c₀)` for all
`t ∈ (0, T]`, deduced from the entropy equality and nonnegativity of the dissipation term. -/
theorem entropy_inequality_of_weak_solution {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T : ℝ} {hT : 0 < T} {D : Fin n → Fin n → ℝ}
    {c₀ : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {w : Fin n → C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hsol : IsWeakMaxwellStefanSolution Ω hT D c₀ c s m w) :
    let u : Fin n → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      fun k τ x ↦ if TauCeti.W1p.value (c k τ) x = 0 then 0
        else (Real.sqrt (TauCeti.W1p.value (c k τ) x))⁻¹ • m k τ x
    boltzmannEntropy Ω (fun i ↦ w i ⟨T, right_mem_Icc.mpr hT.le⟩) +
      (1 / 2 : ℝ) * ∑ i, ∑ j,
        ∫ τ in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          (TauCeti.W1p.value (c i τ) x * TauCeti.W1p.value (c j τ) x / D i j) *
            ‖u i τ x - u j τ x‖ ^ 2 ≤
      boltzmannEntropy Ω c₀ ∧
    ∀ {t : ℝ} (ht : t ∈ Ioc 0 T),
      boltzmannEntropy Ω (fun i ↦ w i ⟨t, Ioc_subset_Icc_self ht⟩) ≤ boltzmannEntropy Ω c₀ := by
  refine ⟨le_of_eq (theorem_2_entropy_identity_all_pairs hΩ hsol (right_mem_Ioc.mpr hT)), ?_⟩
  intro t ht
  have hm := theorem_2_entropy_identity_of_m hΩ hsol ht
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∫ τ in Ioo 0 t, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∑ i, ∑ j ∈ Finset.univ.erase i, (1 / D i j) *
        ‖Real.sqrt (TauCeti.W1p.value (c j τ) x) • m i τ x -
          Real.sqrt (TauCeti.W1p.value (c i τ) x) • m j τ x‖ ^ 2 := by
    refine mul_nonneg (by positivity) (integral_nonneg fun τ ↦ integral_nonneg fun x ↦ ?_)
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    exact mul_nonneg (div_nonneg zero_le_one (hsol.pde.hD.pos hij).le) (sq_nonneg _)
  linarith

end Step3AndTheorem2

end Papers.arxiv_2407_10134
