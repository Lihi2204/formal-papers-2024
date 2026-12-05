module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragicevic, Masakazu Onitsuka,
   "$(L^p, L^q)$ Hyers-Ulam stability", arXiv:2409.14108, https://arxiv.org/abs/2409.14108.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2409_14108.YoungConvolution

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Results: $(L^p, L^q)$ Hyers–Ulam Stability for Semilinear ODEs

Formalization of Section 3 of `arXiv:2409.14108`, establishing $(L^p, L^q)$ Hyers–Ulam stability
for nonautonomous semilinear ODEs $x' = A(t) x + f(t, x)$ on $[0, \infty)$ under exponential
dichotomy and small Lipschitz perturbation, explicit HUS constants, linear specializations,
unbounded $L^q$ perturbations, contraction/expansion constants, and uniqueness under expansion.

## Main declarations

- `Papers.arxiv_2409_14108.stableIntOp`, `Papers.arxiv_2409_14108.unstableIntOp`,
  `Papers.arxiv_2409_14108.totalIntOp`: operators $\mathcal{T}_1, \mathcal{T}_2, \mathcal{T}$.
- `Papers.arxiv_2409_14108.lpTotalOp`: contraction operator on `Lp X p halfLineVol`.
- `Papers.arxiv_2409_14108.main_theorem_husConstant`,
  `Papers.arxiv_2409_14108.main_theorem_husConstant_c1`,
  `Papers.arxiv_2409_14108.main_theorem`: Theorem 1.
- `Papers.arxiv_2409_14108.linear_husConstant`,
  `Papers.arxiv_2409_14108.linear_lpq_hyersUlamStability`: Corollary 1.
- `Papers.arxiv_2409_14108.unbounded_lpq_function`,
  `Papers.arxiv_2409_14108.unbounded_perturbation_example`: Remark 2.
- `Papers.arxiv_2409_14108.contraction_husConstant`,
  `Papers.arxiv_2409_14108.expansion_husConstant`,
  `Papers.arxiv_2409_14108.linear_contraction_husConstant`,
  `Papers.arxiv_2409_14108.linear_expansion_husConstant`: Remark 3.
- `Papers.arxiv_2409_14108.uniqueness_of_expExpansion_solution`,
  `Papers.arxiv_2409_14108.existsUnique_expExpansion_solution`: Remark 4.

## Source correspondence & errata

Corresponds to Section 3 (`Main results`: Theorem 1, Corollary 1, Remarks 2–4) of
`arXiv:2409.14108`, proved under standard Lean axioms. Errata: None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Interval

namespace Papers.arxiv_2409_14108

/-! ### 1. Projection continuity and dichotomy integral operators -/

section IntegralOperatorsBasic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Stable dichotomy integral operator
`(\mathcal{T}_1 z)(t) = \int_0^t T(t,s) P(s)(A(s)y(s) + f(s, y(s)+z(s)) - y'(s))\,ds`. -/
noncomputable def stableIntOp (A P : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (y z : ℝ → X) (t : ℝ) : X :=
  ∫ s in (0 : ℝ)..t,
    evolFamily A t s (P s (A s (y s) + f s (y s + z s) - derivWithin y (Ici 0) s))

lemma stableIntOp_def (A P : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (y z : ℝ → X) (t : ℝ) :
    stableIntOp A P f y z t = ∫ s in (0 : ℝ)..t,
      evolFamily A t s (P s (A s (y s) + f s (y s + z s) - derivWithin y (Ici 0) s)) := rfl

/-- Unstable dichotomy integral operator
`(\mathcal{T}_2 z)(t) = -\int_t^\infty T(t,s)(I - P(s))(A(s)y(s) + f(s, y(s)+z(s)) - y'(s))\,ds`. -/
noncomputable def unstableIntOp (A P : ℝ → X →L[ℝ] X) (f : ℝ → X → X)
    (y z : ℝ → X) (t : ℝ) : X :=
  -∫ s in Ioi t, evolFamily A t s
    ((ContinuousLinearMap.id ℝ X - P s) (A s (y s) + f s (y s + z s) - derivWithin y (Ici 0) s))

lemma unstableIntOp_def (A P : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (y z : ℝ → X) (t : ℝ) :
    unstableIntOp A P f y z t = -∫ s in Ioi t, evolFamily A t s
      ((ContinuousLinearMap.id ℝ X - P s)
        (A s (y s) + f s (y s + z s) - derivWithin y (Ici 0) s)) := rfl

/-- Total dichotomy integral operator `\mathcal{T} z = \mathcal{T}_1 z + \mathcal{T}_2 z`. -/
noncomputable def totalIntOp (A P : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (y z : ℝ → X) (t : ℝ) : X :=
  stableIntOp A P f y z t + unstableIntOp A P f y z t

lemma totalIntOp_def (A P : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (y z : ℝ → X) (t : ℝ) :
    totalIntOp A P f y z t = stableIntOp A P f y z t + unstableIntOp A P f y z t := rfl

@[simp]
lemma unstableIntOp_id_proj (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (y z : ℝ → X) (t : ℝ) :
    unstableIntOp A (fun _ ↦ ContinuousLinearMap.id ℝ X) f y z t = 0 := by simp [unstableIntOp_def]

@[simp]
lemma stableIntOp_zero_proj (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (y z : ℝ → X) (t : ℝ) :
    stableIntOp A (fun _ ↦ 0) f y z t = 0 := by simp [stableIntOp_def]

end IntegralOperatorsBasic

section IntegralOperatorsComplete

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Continuity of the dichotomy projections `P(s)` on `[0, ∞)` when `A` is continuous. -/
theorem continuousOn_proj_of_hasLinearExpDichotomyWith {A P : ℝ → X →L[ℝ] X} {D lam : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hED : HasLinearExpDichotomyWith A P D lam) :
    ContinuousOn P (Ici 0) := by
  rcases (hasLinearExpDichotomyWith_iff.mp hED) with ⟨_, _, _, hcomm, _, _⟩
  have heq : EqOn P (fun s ↦ (evolFamily A s 0).comp ((P 0).comp (evolFamily A 0 s))) (Ici 0) := by
    intro s hs
    calc P s = ((evolFamily A s 0).comp (evolFamily A 0 s)).comp (P s) := by
          rw [evolFamily_comp_symm hA s 0, ContinuousLinearMap.id_comp]
      _ = (evolFamily A s 0).comp ((evolFamily A 0 s).comp (P s)) :=
          ContinuousLinearMap.comp_assoc _ _ _
      _ = (evolFamily A s 0).comp ((P 0).comp (evolFamily A 0 s)) := by rw [hcomm 0 le_rfl s hs]
  have hcomp := (ContinuousLinearMap.compL ℝ X X X).continuous₂
  exact (hcomp.comp₂ (evolFamily_continuous_op_fst hA 0)
    (hcomp.comp₂ continuous_const (evolFamily_continuous_op_snd hA 0))).continuousOn.congr heq

section PrivateHelpers

private lemma youngExp_self {p : ℝ≥0∞} (hp : 1 ≤ p) : youngExp p p = 1 := by
  rw [youngExp_def, ENNReal.add_sub_cancel_right
    (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp).ne'), inv_one]

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma aestronglyMeasurable_f_comp {f : ℝ → X → X}
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    {w : ℝ → X} (hw : AEStronglyMeasurable w halfLineVol) :
    AEStronglyMeasurable (fun s ↦ f s (w s)) halfLineVol := by
  let f₀ : ℝ × X → X := fun p ↦ Function.uncurry f (max p.1 0, p.2)
  have hf₀ : Continuous f₀ :=
    hf_cont.comp_continuous ((continuous_fst.max continuous_const).prodMk continuous_snd)
      fun p ↦ ⟨le_max_right p.1 0, trivial⟩
  refine (hf₀.comp_aestronglyMeasurable (aemeasurable_id.aestronglyMeasurable.prodMk hw)).congr ?_
  filter_upwards [halfLineVol_ae_nonneg] with s hs; simp [f₀, max_eq_left hs]

omit [CompleteSpace X] in
private lemma continuousOn_comp_clm {L₁ L₂ : ℝ → X →L[ℝ] X} {s : Set ℝ}
    (hL₁ : ContinuousOn L₁ s) (hL₂ : ContinuousOn L₂ s) :
    ContinuousOn (fun r ↦ (L₁ r).comp (L₂ r)) s :=
  (ContinuousLinearMap.compL ℝ X X X).continuous₂.comp_continuousOn (hL₁.prodMk hL₂)

omit [CompleteSpace X] in
private lemma continuousOn_intervalIntegral_Ici {φ : ℝ → X}
    (hint : ∀ b ≥ 0, IntervalIntegrable φ volume 0 b) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, φ s) (Ici 0) := by
  intro t (ht : 0 ≤ t); have hb : 0 ≤ t + 1 := by linarith
  have hcont_Icc :=
    intervalIntegral.continuousOn_primitive_interval' (hint (t + 1) hb) left_mem_uIcc
  have ht_mem : t ∈ [[(0 : ℝ), t + 1]] := by rw [uIcc_of_le hb]; exact ⟨ht, by linarith⟩
  refine (hcont_Icc.continuousWithinAt ht_mem).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, by simp, fun x ⟨hx1, hx2⟩ ↦ ?_⟩)
  rw [uIcc_of_le hb]; exact ⟨hx2, hx1.le⟩

private lemma integrableOn_exp_mul_Ioc_of_memLp {q : ℝ≥0∞} (hq : 1 ≤ q) {h : ℝ → ℝ}
    (hh : MemLp h q halfLineVol) (lam t : ℝ) :
    IntegrableOn (fun s ↦ Real.exp (-lam * (t - s)) * h s) (Ioc 0 t) volume := by
  have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (-lam * (t - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  obtain ⟨M, hM⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hexp_cont.continuousOn (s := Icc 0 t))
  have h0 := (integrableOn_Icc_of_memLp_halfLineVol hq hh 0 t le_rfl).mono_set Ioc_subset_Icc_self
  refine (h0.norm.const_mul (max M 0)).mono'
    (hexp_cont.aestronglyMeasurable.mul h0.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right
    ((hM s (Ioc_subset_Icc_self hs)).trans (le_max_left M 0)) (norm_nonneg (h s))

private lemma hasDerivWithinAt_intervalIntegral_of_continuousOn {ψ : ℝ → X}
    (hψ : ContinuousOn ψ (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, ψ s) (ψ t) (Ici 0) t := by
  let ψ₀ : ℝ → X := fun s ↦ ψ (max s 0)
  have hψ₀ : Continuous ψ₀ :=
    hψ.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hd := intervalIntegral.integral_hasDerivAt_right (hψ₀.intervalIntegrable 0 t)
    (hψ₀.stronglyMeasurableAtFilter volume (𝓝 t)) hψ₀.continuousAt
  have hd_within : HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, ψ₀ s) (ψ t) (Ici 0) t := by
    have hval : ψ₀ t = ψ t := by simp [ψ₀, max_eq_left ht]
    rw [← hval]; exact hd.hasDerivWithinAt
  have heq : ∀ τ ∈ Ici (0 : ℝ), (∫ s in (0 : ℝ)..τ, ψ s) = ∫ s in (0 : ℝ)..τ, ψ₀ s := by
    intro τ (hτ : 0 ≤ τ)
    rw [intervalIntegral.integral_of_le hτ, intervalIntegral.integral_of_le hτ]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      by simp [ψ₀, max_eq_left (Set.mem_Ioc.mp hs).1.le]
  exact hd_within.congr heq (heq t ht)

section DichotomyHelpers

variable {A P : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {q p : ℝ≥0∞} {D lam c : ℝ}

omit [CompleteSpace X] in
private lemma aestronglyMeasurable_perturbation
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    {y z : ℝ → X} (hy : DifferentiableOn ℝ y (Ici 0))
    (hres_mem : MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol)
    (hz : MemLp z p halfLineVol) :
    AEStronglyMeasurable
      (fun s ↦ A s (y s) + f s (y s + z s) - derivWithin y (Ici 0) s) halfLineVol := by
  have hy_meas : AEStronglyMeasurable y halfLineVol :=
    hy.continuousOn.aestronglyMeasurable measurableSet_Ici
  have heq : (fun s ↦ A s (y s) + f s (y s + z s) - derivWithin y (Ici 0) s) =
      fun s ↦ f s (y s + z s) -
        ((derivWithin y (Ici 0) s - A s (y s) - f s (y s)) + f s (y s)) := by ext s; abel
  rw [heq]; exact (aestronglyMeasurable_f_comp hf_cont (hy_meas.add hz.aestronglyMeasurable)).sub
    (hres_mem.aestronglyMeasurable.add (aestronglyMeasurable_f_comp hf_cont hy_meas))

omit [CompleteSpace X] in
private lemma norm_perturbation_le
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    (y z : ℝ → X) {s : ℝ} (hs : 0 ≤ s) :
    ‖A s (y s) + f s (y s + z s) - derivWithin y (Ici 0) s‖ ≤
      ‖A s (y s) + f s (y s) - derivWithin y (Ici 0) s‖ + c * ‖z s‖ := by
  have heq : A s (y s) + f s (y s + z s) - derivWithin y (Ici 0) s =
      (A s (y s) + f s (y s) - derivWithin y (Ici 0) s) + (f s (y s + z s) - f s (y s)) := by abel
  rw [heq]; refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  simpa using hf_lip s hs (y s + z s) (y s)

omit [CompleteSpace X] in
private lemma norm_clm_perturbation_le {L : X →L[ℝ] X} {E : ℝ}
    (hD : 0 < D) (hE : 0 ≤ E) (hL : ‖L‖ ≤ D * E)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    (y z : ℝ → X) {s : ℝ} (hs : 0 ≤ s) :
    ‖L (A s (y s) + f s (y s + z s) - derivWithin y (Ici 0) s)‖ ≤
      D * (E * ‖A s (y s) + f s (y s) - derivWithin y (Ici 0) s‖) + c * D * (E * ‖z s‖) := by
  calc ‖L (A s (y s) + f s (y s + z s) - derivWithin y (Ici 0) s)‖
      ≤ ‖L‖ * ‖A s (y s) + f s (y s + z s) - derivWithin y (Ici 0) s‖ := L.le_opNorm _
    _ ≤ (D * E) * (‖A s (y s) + f s (y s) - derivWithin y (Ici 0) s‖ + c * ‖z s‖) :=
        mul_le_mul hL (norm_perturbation_le hf_lip y z hs) (norm_nonneg _) (by positivity)
    _ = D * (E * ‖A s (y s) + f s (y s) - derivWithin y (Ici 0) s‖) + c * D * (E * ‖z s‖) := by ring

omit [CompleteSpace X] in
private lemma memLp_residual_neg {y : ℝ → X}
    (hres : MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol) :
    MemLp (fun s ↦ A s (y s) + f s (y s) - derivWithin y (Ici 0) s) q halfLineVol :=
  (show (fun s ↦ A s (y s) + f s (y s) - derivWithin y (Ici 0) s) =
    -(fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) by ext s; simp; abel) ▸ hres.neg

omit [CompleteSpace X] in
private lemma eLpNorm_residual_neg {y : ℝ → X} :
    eLpNorm (fun s ↦ A s (y s) + f s (y s) - derivWithin y (Ici 0) s) q halfLineVol =
      eLpNorm (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol := by
  rw [show (fun s ↦ A s (y s) + f s (y s) - derivWithin y (Ici 0) s) =
    -(fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) by ext s; simp; abel, eLpNorm_neg]

omit [CompleteSpace X] in
private lemma integrableOn_Icc_perturbation (hq : 1 ≤ q) (hqp : q ≤ p)
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    {y z : ℝ → X} (hy : DifferentiableOn ℝ y (Ici 0))
    (hres_mem : MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol)
    (hz : MemLp z p halfLineVol) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun s ↦ A s (y s) + f s (y s + z s) - derivWithin y (Ici 0) s)
      (Icc a b) volume := by
  refine ((integrableOn_Icc_of_memLp_halfLineVol hq (memLp_residual_neg hres_mem).norm a b ha).add
    ((integrableOn_Icc_of_memLp_halfLineVol (hq.trans hqp) hz.norm a b ha).const_mul c)).mono'
    ((aestronglyMeasurable_perturbation hf_cont hy hres_mem hz).mono_measure
      (Measure.restrict_mono (fun _ (hs : _ ∈ Icc a b) ↦ ha.trans hs.1) le_rfl)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact norm_perturbation_le hf_lip y z (ha.trans hs.1)

private lemma integrableOn_stable_integrand (hq : 1 ≤ q) (hqp : q ≤ p)
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hED : HasLinearExpDichotomyWith A P D lam)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    {y z : ℝ → X} (hy : DifferentiableOn ℝ y (Ici 0))
    (hres_mem : MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol)
    (hz : MemLp z p halfLineVol) {t₀ t : ℝ} : IntegrableOn
      (fun s ↦ evolFamily A t₀ s (P s (A s (y s) + f s (y s + z s) - derivWithin y (Ici 0) s)))
      (Icc 0 t) volume :=
  integrableOn_Icc_clm_apply (evolFamily_continuous_op_snd hA t₀).continuousOn
    (integrableOn_Icc_clm_apply
      ((continuousOn_proj_of_hasLinearExpDichotomyWith hA hED).mono fun _ (hs : _ ∈ Icc 0 t) ↦ hs.1)
      (integrableOn_Icc_perturbation hq hqp hf_cont hf_lip hy hres_mem hz le_rfl))

private lemma integrableOn_unstable_integrand (hq : 1 ≤ q) (hqp : q ≤ p)
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hED : HasLinearExpDichotomyWith A P D lam)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    {y z : ℝ → X} (hy : DifferentiableOn ℝ y (Ici 0))
    (hres_mem : MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol)
    (hz : MemLp z p halfLineVol) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn
      (fun s ↦ evolFamily A t s
        ((ContinuousLinearMap.id ℝ X - P s)
          (A s (y s) + f s (y s + z s) - derivWithin y (Ici 0) s)))
      (Ioi t) volume := by
  rcases (hasLinearExpDichotomyWith_iff.mp hED) with ⟨hD, hlam, _, _, _, hbwd⟩
  have hsub : Ioi t ⊆ Ici (0 : ℝ) := fun _ hs ↦ ht.trans hs.le
  have hL_cont : ContinuousOn
      (fun s ↦ (evolFamily A t s).comp (ContinuousLinearMap.id ℝ X - P s)) (Ioi t) :=
    continuousOn_comp_clm (evolFamily_continuous_op_snd hA t).continuousOn
      (continuousOn_const.sub ((continuousOn_proj_of_hasLinearExpDichotomyWith hA hED).mono hsub))
  have hmeas := (ContinuousLinearMap.id ℝ (X →L[ℝ] X)).aestronglyMeasurable_comp₂
    (hL_cont.aestronglyMeasurable measurableSet_Ioi)
    ((aestronglyMeasurable_perturbation hf_cont hy hres_mem hz).mono_measure
      (Measure.restrict_mono hsub le_rfl))
  refine (((integrableOn_exp_mul_Ioi hlam hq (memLp_residual_neg hres_mem).norm ht).const_mul D).add
    ((integrableOn_exp_mul_Ioi hlam (hq.trans hqp) hz.norm ht).const_mul (c * D))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact norm_clm_perturbation_le hD (Real.exp_pos _).le (hbwd t ht s (ht.trans hs.le) hs.le)
    hf_lip y z (ht.trans hs.le)

private lemma continuousOn_stableIntOp (hq : 1 ≤ q) (hqp : q ≤ p)
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hED : HasLinearExpDichotomyWith A P D lam)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    {y z : ℝ → X} (hy : DifferentiableOn ℝ y (Ici 0))
    (hres_mem : MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol)
    (hz : MemLp z p halfLineVol) : ContinuousOn (stableIntOp A P f y z) (Ici 0) := by
  let φ₁ : ℝ → X := fun s ↦
    evolFamily A 0 s (P s (A s (y s) + f s (y s + z s) - derivWithin y (Ici 0) s))
  have hint_φ₁ : ∀ b ≥ 0, IntervalIntegrable φ₁ volume 0 b := fun b hb ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb).2
      (integrableOn_stable_integrand hq hqp hA hf_cont hED hf_lip hy hres_mem hz (t₀ := 0) (t := b))
  refine ((evolFamily_continuous_op_fst hA 0).continuousOn.clm_apply
    (continuousOn_intervalIntegral_Ici hint_φ₁)).congr fun t ht ↦ ?_
  dsimp only; rw [stableIntOp_def,
    ← ContinuousLinearMap.intervalIntegral_comp_comm (evolFamily A t 0) (hint_φ₁ t ht)]
  exact intervalIntegral.integral_congr fun s _ ↦ (evolFamily_comp_apply hA t 0 s _).symm

private lemma continuousOn_unstableIntOp (hq : 1 ≤ q) (hqp : q ≤ p)
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hED : HasLinearExpDichotomyWith A P D lam)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    {y z : ℝ → X} (hy : DifferentiableOn ℝ y (Ici 0))
    (hres_mem : MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol)
    (hz : MemLp z p halfLineVol) : ContinuousOn (unstableIntOp A P f y z) (Ici 0) := by
  let φ₂ : ℝ → X := fun s ↦ evolFamily A 0 s
    ((ContinuousLinearMap.id ℝ X - P s) (A s (y s) + f s (y s + z s) - derivWithin y (Ici 0) s))
  have hφ₂_Ioi0 :=
    integrableOn_unstable_integrand hq hqp hA hf_cont hED hf_lip hy hres_mem hz le_rfl
  have hint_φ₂ : ∀ b ≥ 0, IntervalIntegrable φ₂ volume 0 b := fun b hb ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2 (hφ₂_Ioi0.mono_set Ioc_subset_Ioi_self)
  refine ((evolFamily_continuous_op_fst hA 0).continuousOn.clm_apply
    ((continuousOn_const (c := ∫ s in Ioi (0 : ℝ), φ₂ s)).sub
      (continuousOn_intervalIntegral_Ici hint_φ₂))).neg.congr fun t ht ↦ ?_
  have hsplit : ∫ s in Ioi (0 : ℝ), φ₂ s = (∫ s in (0 : ℝ)..t, φ₂ s) + ∫ s in Ioi t, φ₂ s := by
    rw [intervalIntegral.integral_of_le ht, ← setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hφ₂_Ioi0.mono_set Ioc_subset_Ioi_self)
      (hφ₂_Ioi0.mono_set (Ioi_subset_Ioi ht)), Ioc_union_Ioi_eq_Ioi ht]
  have hcomp_eq : (∫ s in Ioi t, evolFamily A t 0 (φ₂ s)) =
      ∫ s in Ioi t, evolFamily A t s ((ContinuousLinearMap.id ℝ X - P s)
        (A s (y s) + f s (y s + z s) - derivWithin y (Ici 0) s)) :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ evolFamily_comp_apply hA t 0 s _
  simp only [Pi.neg_apply, Pi.sub_apply]
  rw [unstableIntOp_def, ← hcomp_eq,
    (evolFamily A t 0).integral_comp_comm (hφ₂_Ioi0.mono_set (Ioi_subset_Ioi ht)),
    hsplit, add_sub_cancel_left (∫ s in (0 : ℝ)..t, φ₂ s) _]

end DichotomyHelpers

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma eLpNorm_const_mul_conv_le {p : ℝ≥0∞} {u : ℝ → ℝ} {c D lam M : ℝ}
    (hc0 : 0 ≤ c) (hD : 0 < D) (hlam : 0 < lam)
    (hu_le : eLpNorm u p halfLineVol ≤ ENNReal.ofReal (1 / lam) * ENNReal.ofReal M) :
    eLpNorm (fun t ↦ c * D * u t) p halfLineVol ≤ ENNReal.ofReal ((c * D / lam) * M) := by
  change eLpNorm ((c * D) • u) p halfLineVol ≤ _
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (mul_nonneg hc0 hD.le)]
  refine (mul_le_mul_of_nonneg_left hu_le zero_le).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hc0 hD.le),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc0 hD.le) (one_div_nonneg.mpr hlam.le))]
  congr 1; ring

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma memLp_and_eLpNorm_of_conv_bound {p q : ℝ≥0∞} {T_op : ℝ → X} {u v : ℝ → ℝ}
    {D lam c ε M : ℝ} (hp1 : 1 ≤ p) (hqp : q ≤ p) (hD : 0 < D) (hlam : 0 < lam)
    (hc0 : 0 ≤ c) (hε0 : 0 ≤ ε) (hM0 : 0 ≤ M) (hT_meas : AEStronglyMeasurable T_op halfLineVol)
    (hu_nonneg : ∀ t ≥ 0, 0 ≤ u t) (hv_nonneg : ∀ t ≥ 0, 0 ≤ v t)
    (hpt : ∀ t ≥ 0, ‖T_op t‖ ≤ D * u t + c * D * v t)
    (hu_le : eLpNorm u p halfLineVol ≤
      ENNReal.ofReal (expKernelNorm lam (youngExp p q)) * ENNReal.ofReal ε)
    (hv_le : eLpNorm v p halfLineVol ≤ ENNReal.ofReal (1 / lam) * ENNReal.ofReal M) :
    MemLp T_op p halfLineVol ∧ eLpNorm T_op p halfLineVol ≤
      ENNReal.ofReal (D * expKernelNorm lam (youngExp p q) * ε + (c * D / lam) * M) := by
  have hk_nonneg := expKernelNorm_nonneg hlam (one_le_youngExp hqp)
  have hae_le : ∀ᵐ t ∂halfLineVol, ‖T_op t‖ ≤ ‖D * u t + c * D * v t‖ := by
    filter_upwards [halfLineVol_ae_nonneg] with t ht
    rw [Real.norm_of_nonneg (add_nonneg (mul_nonneg hD.le (hu_nonneg t ht))
      (mul_nonneg (mul_nonneg hc0 hD.le) (hv_nonneg t ht)))]; exact hpt t ht
  have hsmul_u : eLpNorm (D • u) p halfLineVol ≤
      ENNReal.ofReal (D * expKernelNorm lam (youngExp p q) * ε) := by
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hD.le]
    refine (mul_le_mul_of_nonneg_left hu_le zero_le).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hD.le, ← ENNReal.ofReal_mul (mul_nonneg hD.le hk_nonneg)]
  have hnorm_le : eLpNorm T_op p halfLineVol ≤
      ENNReal.ofReal (D * expKernelNorm lam (youngExp p q) * ε + (c * D / lam) * M) :=
    ((eLpNorm_mono_ae hT_meas hae_le).trans (eLpNorm_add_le hp1)).trans <|
      (add_le_add hsmul_u (eLpNorm_const_mul_conv_le hc0 hD hlam hv_le)).trans_eq <| by
        rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hD.le hk_nonneg) hε0)
          (mul_nonneg (div_nonneg (mul_nonneg hc0 hD.le) hlam.le) hM0)]
  exact ⟨lt_of_le_of_lt hnorm_le ENNReal.ofReal_lt_top, hnorm_le⟩

omit [CompleteSpace X] in
private lemma memLp_and_eLpNorm_oneSided {A : ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {q p : ℝ≥0∞} {D lam c ε : ℝ} {T_op : ℝ → X} {convOp : (ℝ → ℝ) → ℝ → ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p) (hD : 0 < D) (hlam : 0 < lam) (hc0 : 0 ≤ c) (hε0 : 0 ≤ ε)
    {y z : ℝ → X}
    (hres_mem : MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol)
    (hres_norm : eLpNorm (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol ≤
      ENNReal.ofReal ε)
    (hz : MemLp z p halfLineVol) (hT_meas : AEStronglyMeasurable T_op halfLineVol)
    (hconv_nonneg : ∀ {h : ℝ → ℝ}, (∀ s ≥ 0, 0 ≤ h s) → ∀ {t : ℝ}, 0 ≤ t → 0 ≤ convOp h t)
    (hconv_le : ∀ {r : ℝ≥0∞} {h : ℝ → ℝ}, 1 ≤ r → r ≤ p → (∀ s ≥ 0, 0 ≤ h s) →
      MemLp h r halfLineVol → eLpNorm (convOp h) p halfLineVol ≤
        ENNReal.ofReal (expKernelNorm lam (youngExp p r)) * eLpNorm h r halfLineVol)
    (hpt : ∀ t ≥ 0,
      ‖T_op t‖ ≤ D * convOp (fun s ↦ ‖A s (y s) + f s (y s) - derivWithin y (Ici 0) s‖) t +
        c * D * convOp (fun s ↦ ‖z s‖) t) :
    MemLp T_op p halfLineVol ∧ eLpNorm T_op p halfLineVol ≤
      ENNReal.ofReal (D * expKernelNorm lam (youngExp p q) * ε +
        (c * D / lam) * (eLpNorm z p halfLineVol).toReal) := by
  have hp1 : 1 ≤ p := hq.trans hqp; have hres_neg := memLp_residual_neg hres_mem
  have hc1 := hconv_le hq hqp (fun _ _ ↦ norm_nonneg _) hres_neg.norm
  have hc2 := hconv_le hp1 le_rfl (fun _ _ ↦ norm_nonneg _) hz.norm
  rw [youngExp_self hp1, expKernelNorm_one lam] at hc2
  rw [eLpNorm_norm _ hres_neg.aestronglyMeasurable, eLpNorm_residual_neg] at hc1
  rw [eLpNorm_norm z hz.aestronglyMeasurable,
    ← ENNReal.ofReal_toReal (hz.eLpNorm_lt_top.ne : eLpNorm z p halfLineVol ≠ ⊤)] at hc2
  exact memLp_and_eLpNorm_of_conv_bound hp1 hqp hD hlam hc0 hε0 ENNReal.toReal_nonneg hT_meas
    (fun _ ht ↦ hconv_nonneg (fun _ _ ↦ norm_nonneg _) ht)
    (fun _ ht ↦ hconv_nonneg (fun _ _ ↦ norm_nonneg _) ht) hpt
    (hc1.trans (mul_le_mul_of_nonneg_left hres_norm zero_le)) hc2

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma eLpNorm_oneSided_sub_le {p : ℝ≥0∞} {D lam c : ℝ} {T1 T2 : ℝ → X}
    {convOp : (ℝ → ℝ) → ℝ → ℝ} (hp1 : 1 ≤ p) (hD : 0 < D) (hlam : 0 < lam) (hc0 : 0 ≤ c)
    {z₁ z₂ : ℝ → X} (hz₁ : MemLp z₁ p halfLineVol) (hz₂ : MemLp z₂ p halfLineVol)
    (hmeas : AEStronglyMeasurable (T1 - T2) halfLineVol)
    (hconv_nonneg : ∀ {h : ℝ → ℝ}, (∀ s ≥ 0, 0 ≤ h s) → ∀ {t : ℝ}, 0 ≤ t → 0 ≤ convOp h t)
    (hconv_le : ∀ {h : ℝ → ℝ}, (∀ s ≥ 0, 0 ≤ h s) → MemLp h p halfLineVol →
      eLpNorm (convOp h) p halfLineVol ≤
        ENNReal.ofReal (expKernelNorm lam (youngExp p p)) * eLpNorm h p halfLineVol)
    (hpt : ∀ t ≥ 0, ‖(T1 - T2) t‖ ≤ c * D * convOp (fun s ↦ ‖(z₁ - z₂) s‖) t) :
    eLpNorm (T1 - T2) p halfLineVol ≤
      ENNReal.ofReal ((c * D / lam) * (eLpNorm (z₁ - z₂) p halfLineVol).toReal) := by
  have hc_le := hconv_le (fun _ _ ↦ norm_nonneg _) (hz₁.sub hz₂).norm
  rw [youngExp_self hp1, expKernelNorm_one lam, eLpNorm_norm _ (hz₁.sub hz₂).aestronglyMeasurable,
    ← ENNReal.ofReal_toReal ((hz₁.sub hz₂).eLpNorm_lt_top.ne : eLpNorm (z₁ - z₂) p halfLineVol ≠ ⊤)]
    at hc_le
  have hae_le : ∀ᵐ t ∂halfLineVol, ‖(T1 - T2) t‖ ≤ ‖c * D * convOp (fun s ↦ ‖(z₁ - z₂) s‖) t‖ := by
    filter_upwards [halfLineVol_ae_nonneg] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hc0 hD.le)
      (hconv_nonneg (fun _ _ ↦ norm_nonneg _) ht))]; exact hpt t ht
  exact (eLpNorm_mono_ae hmeas hae_le).trans (eLpNorm_const_mul_conv_le hc0 hD hlam hc_le)

omit [CompleteSpace X] in
private lemma norm_evol_f_diff_le {A : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {D c E : ℝ}
    (hD : 0 < D) (hE : 0 ≤ E)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    {L : X →L[ℝ] X} {t s : ℝ} (hs : 0 ≤ s) (hL : ‖(evolFamily A t s).comp L‖ ≤ D * E)
    (y u₁ u₂ : ℝ → X) :
    ‖evolFamily A t s (L (A s (y s) + f s (y s + u₁ s) - derivWithin y (Ici 0) s)) -
        evolFamily A t s (L (A s (y s) + f s (y s + u₂ s) - derivWithin y (Ici 0) s))‖ ≤
      c * D * (E * ‖(u₁ - u₂) s‖) := by
  have hsub : evolFamily A t s (L (A s (y s) + f s (y s + u₁ s) - derivWithin y (Ici 0) s)) -
      evolFamily A t s (L (A s (y s) + f s (y s + u₂ s) - derivWithin y (Ici 0) s)) =
      ((evolFamily A t s).comp L) (f s (y s + u₁ s) - f s (y s + u₂ s)) := by
    rw [ContinuousLinearMap.comp_apply, ← map_sub, ← map_sub]; congr 2; abel
  rw [hsub]
  calc ‖((evolFamily A t s).comp L) (f s (y s + u₁ s) - f s (y s + u₂ s))‖
      ≤ ‖(evolFamily A t s).comp L‖ * ‖f s (y s + u₁ s) - f s (y s + u₂ s)‖ :=
        ((evolFamily A t s).comp L).le_opNorm _
    _ ≤ (D * E) * (c * ‖(y s + u₁ s) - (y s + u₂ s)‖) :=
        mul_le_mul hL (hf_lip s hs (y s + u₁ s) (y s + u₂ s)) (norm_nonneg _) (by positivity)
    _ = c * D * (E * ‖(u₁ - u₂) s‖) := by
        rw [show (y s + u₁ s) - (y s + u₂ s) = (u₁ - u₂) s by simp only [Pi.sub_apply]; abel]; ring

omit [CompleteSpace X] in
private lemma totalIntOp_congr_ae {A P : ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {y z₁ z₂ : ℝ → X} (hz : z₁ =ᵐ[halfLineVol] z₂) {t : ℝ} (ht : 0 ≤ t) :
    totalIntOp A P f y z₁ t = totalIntOp A P f y z₂ t := by
  have h_st : stableIntOp A P f y z₁ t = stableIntOp A P f y z₂ t := by
    rw [stableIntOp_def, stableIntOp_def,
      intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono (fun _ (hs : _ ∈ Ioc 0 t) ↦ hs.1.le) le_rfl) hz]
      with s hs; rw [hs]
  have h_un : unstableIntOp A P f y z₁ t = unstableIntOp A P f y z₂ t := by
    rw [unstableIntOp_def, unstableIntOp_def]; congr 1; refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono (fun _ (hs : _ ∈ Ioi t) ↦ ht.trans hs.le) le_rfl)
      hz] with s hs; rw [hs]
  rw [totalIntOp_def, totalIntOp_def, h_st, h_un]

end PrivateHelpers

omit [CompleteSpace X] in
private lemma norm_setIntegral_perturbation_le {S : Set ℝ} (hS : MeasurableSet S)
    {A L : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {y z : ℝ → X} {D c : ℝ} {E : ℝ → ℝ}
    (hD : 0 < D)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    (hint_lhs : IntegrableOn (fun s ↦ L s (A s (y s) + f s (y s + z s) - derivWithin y (Ici 0) s))
      S volume)
    (hint_res : IntegrableOn (fun s ↦ E s * ‖A s (y s) + f s (y s) - derivWithin y (Ici 0) s‖)
      S volume)
    (hint_z : IntegrableOn (fun s ↦ E s * ‖z s‖) S volume)
    (hdom : ∀ s ∈ S, 0 ≤ s ∧ 0 ≤ E s ∧ ‖L s‖ ≤ D * E s) :
    ‖∫ s in S, L s (A s (y s) + f s (y s + z s) - derivWithin y (Ici 0) s)‖ ≤
      D * (∫ s in S, E s * ‖A s (y s) + f s (y s) - derivWithin y (Ici 0) s‖) +
        c * D * (∫ s in S, E s * ‖z s‖) := by
  calc ‖∫ s in S, L s (A s (y s) + f s (y s + z s) - derivWithin y (Ici 0) s)‖
      ≤ ∫ s in S, ‖L s (A s (y s) + f s (y s + z s) - derivWithin y (Ici 0) s)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in S, (D * (E s * ‖A s (y s) + f s (y s) - derivWithin y (Ici 0) s‖) +
          c * D * (E s * ‖z s‖)) :=
        setIntegral_mono_on hint_lhs.norm ((hint_res.const_mul D).add (hint_z.const_mul (c * D))) hS
          fun s hs ↦ norm_clm_perturbation_le hD (hdom s hs).2.1 (hdom s hs).2.2
            hf_lip y z (hdom s hs).1
    _ = D * (∫ s in S, E s * ‖A s (y s) + f s (y s) - derivWithin y (Ici 0) s‖) +
        c * D * (∫ s in S, E s * ‖z s‖) := by
        rw [integral_add (hint_res.const_mul D) (hint_z.const_mul (c * D)),
          integral_const_mul, integral_const_mul]

/-- Pointwise bound `\eqref{z1}` for the stable integral operator `\mathcal{T}_1`. -/
theorem norm_stableIntOp_le {A P : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {q p : ℝ≥0∞} {D lam c : ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p) (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hED : HasLinearExpDichotomyWith A P D lam)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    {y z : ℝ → X} (hy : DifferentiableOn ℝ y (Ici 0))
    (hres_mem : MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol)
    (hz : MemLp z p halfLineVol) {t : ℝ} (ht : 0 ≤ t) :
    ‖stableIntOp A P f y z t‖ ≤
      D * fwdExpConv lam (fun s ↦ ‖A s (y s) + f s (y s) - derivWithin y (Ici 0) s‖) t +
        c * D * fwdExpConv lam (fun s ↦ ‖z s‖) t := by
  rcases (hasLinearExpDichotomyWith_iff.mp hED) with ⟨hD, _, _, _, hfwd, _⟩
  rw [stableIntOp_def, fwdExpConv_def, fwdExpConv_def, intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  exact norm_setIntegral_perturbation_le measurableSet_Ioc
    (L := fun s ↦ (evolFamily A t s).comp (P s)) hD hf_lip
    ((integrableOn_stable_integrand hq hqp hA hf_cont hED hf_lip hy hres_mem hz
      (t₀ := t) (t := t)).mono_set Ioc_subset_Icc_self)
    (integrableOn_exp_mul_Ioc_of_memLp hq (memLp_residual_neg hres_mem).norm lam t)
    (integrableOn_exp_mul_Ioc_of_memLp (hq.trans hqp) hz.norm lam t)
    fun s hs ↦ ⟨hs.1.le, (Real.exp_pos _).le, hfwd t ht s hs.1.le hs.2⟩

/-- Pointwise bound `\eqref{z2}` for the unstable integral operator `\mathcal{T}_2`. -/
theorem norm_unstableIntOp_le {A P : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {q p : ℝ≥0∞} {D lam c : ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p) (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hED : HasLinearExpDichotomyWith A P D lam)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    {y z : ℝ → X} (hy : DifferentiableOn ℝ y (Ici 0))
    (hres_mem : MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol)
    (hz : MemLp z p halfLineVol) {t : ℝ} (ht : 0 ≤ t) :
    ‖unstableIntOp A P f y z t‖ ≤
      D * bwdExpConv lam (fun s ↦ ‖A s (y s) + f s (y s) - derivWithin y (Ici 0) s‖) t +
        c * D * bwdExpConv lam (fun s ↦ ‖z s‖) t := by
  rcases (hasLinearExpDichotomyWith_iff.mp hED) with ⟨hD, hlam, _, _, _, hbwd⟩
  rw [unstableIntOp_def, norm_neg, bwdExpConv_def, bwdExpConv_def]
  exact norm_setIntegral_perturbation_le measurableSet_Ioi
    (L := fun s ↦ (evolFamily A t s).comp (ContinuousLinearMap.id ℝ X - P s))
    hD hf_lip
    (integrableOn_unstable_integrand hq hqp hA hf_cont hED hf_lip hy hres_mem hz ht)
    (integrableOn_exp_mul_Ioi hlam hq (memLp_residual_neg hres_mem).norm ht)
    (integrableOn_exp_mul_Ioi hlam (hq.trans hqp) hz.norm ht)
    fun s hs ↦ ⟨ht.trans hs.le, (Real.exp_pos _).le, hbwd t ht s (ht.trans hs.le) hs.le⟩

/-- `MemLp` membership and $L^p$ norm bound for `stableIntOp`. -/
theorem memLp_and_eLpNorm_stableIntOp_le {A P : ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {q p : ℝ≥0∞} {D lam c ε : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hED : HasLinearExpDichotomyWith A P D lam) (hc0 : 0 ≤ c) (hε0 : 0 ≤ ε)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    {y z : ℝ → X} (hy : DifferentiableOn ℝ y (Ici 0))
    (hres_mem : MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol)
    (hres_norm : eLpNorm (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol ≤
      ENNReal.ofReal ε) (hz : MemLp z p halfLineVol) :
    MemLp (stableIntOp A P f y z) p halfLineVol ∧
      eLpNorm (stableIntOp A P f y z) p halfLineVol ≤
        ENNReal.ofReal (D * expKernelNorm lam (youngExp p q) * ε +
          (c * D / lam) * (eLpNorm z p halfLineVol).toReal) := by
  rcases (hasLinearExpDichotomyWith_iff.mp hED) with ⟨hD, hlam, _, _, _, _⟩
  exact memLp_and_eLpNorm_oneSided hq hqp hD hlam hc0 hε0 hres_mem hres_norm hz
    ((continuousOn_stableIntOp hq hqp hA hf_cont hED hf_lip hy hres_mem hz).aestronglyMeasurable
      measurableSet_Ici)
    (fwdExpConv_nonneg lam) (fun hr1 hrp hh hm ↦ eLpNorm_fwdExpConv_le hlam hr1 hrp hh hm)
    (fun _ ht ↦ norm_stableIntOp_le hq hqp hA hf_cont hED hf_lip hy hres_mem hz ht)

/-- `MemLp` membership and $L^p$ norm bound for `unstableIntOp`. -/
theorem memLp_and_eLpNorm_unstableIntOp_le {A P : ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {q p : ℝ≥0∞} {D lam c ε : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hED : HasLinearExpDichotomyWith A P D lam) (hc0 : 0 ≤ c) (hε0 : 0 ≤ ε)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    {y z : ℝ → X} (hy : DifferentiableOn ℝ y (Ici 0))
    (hres_mem : MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol)
    (hres_norm : eLpNorm (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol ≤
      ENNReal.ofReal ε) (hz : MemLp z p halfLineVol) :
    MemLp (unstableIntOp A P f y z) p halfLineVol ∧
      eLpNorm (unstableIntOp A P f y z) p halfLineVol ≤
        ENNReal.ofReal (D * expKernelNorm lam (youngExp p q) * ε +
          (c * D / lam) * (eLpNorm z p halfLineVol).toReal) := by
  rcases (hasLinearExpDichotomyWith_iff.mp hED) with ⟨hD, hlam, _, _, _, _⟩
  exact memLp_and_eLpNorm_oneSided hq hqp hD hlam hc0 hε0 hres_mem hres_norm hz
    ((continuousOn_unstableIntOp hq hqp hA hf_cont hED hf_lip hy hres_mem
      hz).aestronglyMeasurable measurableSet_Ici)
    (bwdExpConv_nonneg lam) (fun hr1 hrp hh hm ↦ eLpNorm_bwdExpConv_le hlam hr1 hrp hh hm)
    (fun _ ht ↦ norm_unstableIntOp_le hq hqp hA hf_cont hED hf_lip hy hres_mem hz ht)

/-- `MemLp` membership and $L^p$ norm bound `\eqref{Tz}` for the total operator `\mathcal{T}`. -/
theorem memLp_and_eLpNorm_totalIntOp_le {A P : ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {q p : ℝ≥0∞} {D lam c ε : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hED : HasLinearExpDichotomyWith A P D lam) (hc0 : 0 ≤ c) (hε0 : 0 ≤ ε)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    {y z : ℝ → X} (hy : DifferentiableOn ℝ y (Ici 0))
    (hres_mem : MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol)
    (hres_norm : eLpNorm (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol ≤
      ENNReal.ofReal ε) (hz : MemLp z p halfLineVol) :
    MemLp (totalIntOp A P f y z) p halfLineVol ∧ eLpNorm (totalIntOp A P f y z) p halfLineVol ≤
      ENNReal.ofReal (2 * D * expKernelNorm lam (youngExp p q) * ε +
        (2 * c * D / lam) * (eLpNorm z p halfLineVol).toReal) := by
  rcases (hasLinearExpDichotomyWith_iff.mp hED) with ⟨hD, hlam, _, _, _, _⟩
  obtain ⟨h1_mem, h1_le⟩ := memLp_and_eLpNorm_stableIntOp_le
    hq hqp hA hf_cont hED hc0 hε0 hf_lip hy hres_mem hres_norm hz
  obtain ⟨h2_mem, h2_le⟩ := memLp_and_eLpNorm_unstableIntOp_le
    hq hqp hA hf_cont hED hc0 hε0 hf_lip hy hres_mem hres_norm hz
  have hk_nonneg := expKernelNorm_nonneg hlam (one_le_youngExp hqp)
  have hterm_nonneg : 0 ≤ D * expKernelNorm lam (youngExp p q) * ε +
      (c * D / lam) * (eLpNorm z p halfLineVol).toReal :=
    add_nonneg (mul_nonneg (mul_nonneg hD.le hk_nonneg) hε0)
      (mul_nonneg (div_nonneg (mul_nonneg hc0 hD.le) hlam.le) ENNReal.toReal_nonneg)
  refine ⟨h1_mem.add h2_mem, ?_⟩
  calc eLpNorm (totalIntOp A P f y z) p halfLineVol
      ≤ eLpNorm (stableIntOp A P f y z) p halfLineVol +
          eLpNorm (unstableIntOp A P f y z) p halfLineVol := eLpNorm_add_le (hq.trans hqp)
    _ ≤ ENNReal.ofReal (D * expKernelNorm lam (youngExp p q) * ε +
          (c * D / lam) * (eLpNorm z p halfLineVol).toReal) +
        ENNReal.ofReal (D * expKernelNorm lam (youngExp p q) * ε +
          (c * D / lam) * (eLpNorm z p halfLineVol).toReal) := add_le_add h1_le h2_le
    _ = ENNReal.ofReal (2 * D * expKernelNorm lam (youngExp p q) * ε +
          (2 * c * D / lam) * (eLpNorm z p halfLineVol).toReal) := by
        rw [← ENNReal.ofReal_add hterm_nonneg hterm_nonneg]; congr 1; ring

omit [CompleteSpace X] in
private lemma norm_setIntegral_perturbation_diff_le {S : Set ℝ} (hS : MeasurableSet S)
    {A L : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {y u₁ u₂ : ℝ → X} {D c : ℝ} {E : ℝ → ℝ} {t : ℝ}
    (hD : 0 < D)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    (hint1 : IntegrableOn
      (fun s ↦ evolFamily A t s (L s (A s (y s) + f s (y s + u₁ s) - derivWithin y (Ici 0) s)))
      S volume)
    (hint2 : IntegrableOn
      (fun s ↦ evolFamily A t s (L s (A s (y s) + f s (y s + u₂ s) - derivWithin y (Ici 0) s)))
      S volume)
    (hint_diff : IntegrableOn (fun s ↦ E s * ‖(u₁ - u₂) s‖) S volume)
    (hdom : ∀ s ∈ S, 0 ≤ s ∧ 0 ≤ E s ∧ ‖(evolFamily A t s).comp (L s)‖ ≤ D * E s) :
    ‖(∫ s in S, evolFamily A t s (L s (A s (y s) + f s (y s + u₁ s) - derivWithin y (Ici 0) s))) -
        ∫ s in S, evolFamily A t s (L s (A s (y s) + f s (y s + u₂ s) - derivWithin y (Ici 0) s))‖ ≤
      c * D * ∫ s in S, E s * ‖(u₁ - u₂) s‖ := by
  rw [← integral_sub hint1 hint2]
  calc ‖∫ s in S, (evolFamily A t s (L s (A s (y s) + f s (y s + u₁ s) - derivWithin y (Ici 0) s)) -
          evolFamily A t s (L s (A s (y s) + f s (y s + u₂ s) - derivWithin y (Ici 0) s)))‖
      ≤ ∫ s in S, ‖evolFamily A t s (L s (A s (y s) + f s (y s + u₁ s) - derivWithin y (Ici 0) s)) -
          evolFamily A t s (L s (A s (y s) + f s (y s + u₂ s) - derivWithin y (Ici 0) s))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in S, c * D * (E s * ‖(u₁ - u₂) s‖) :=
        setIntegral_mono_on (hint1.sub hint2).norm (hint_diff.const_mul (c * D)) hS fun s hs ↦
          norm_evol_f_diff_le hD (hdom s hs).2.1 hf_lip (hdom s hs).1 (hdom s hs).2.2 y u₁ u₂
    _ = c * D * ∫ s in S, E s * ‖(u₁ - u₂) s‖ := integral_const_mul _ _

private lemma eLpNorm_stableIntOp_sub_le {A P : ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {q p : ℝ≥0∞} {D lam c : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hED : HasLinearExpDichotomyWith A P D lam) (hc0 : 0 ≤ c)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    {y z₁ z₂ : ℝ → X} (hy : DifferentiableOn ℝ y (Ici 0))
    (hres_mem : MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol)
    (hz₁ : MemLp z₁ p halfLineVol) (hz₂ : MemLp z₂ p halfLineVol) :
    eLpNorm (stableIntOp A P f y z₁ - stableIntOp A P f y z₂) p halfLineVol ≤
      ENNReal.ofReal ((c * D / lam) * (eLpNorm (z₁ - z₂) p halfLineVol).toReal) := by
  rcases (hasLinearExpDichotomyWith_iff.mp hED) with ⟨hD, hlam, _, _, hfwd, _⟩
  have hp1 : 1 ≤ p := hq.trans hqp
  refine eLpNorm_oneSided_sub_le hp1 hD hlam hc0 hz₁ hz₂
    (((continuousOn_stableIntOp hq hqp hA hf_cont hED hf_lip hy hres_mem hz₁).sub
      (continuousOn_stableIntOp hq hqp hA hf_cont hED hf_lip hy hres_mem
        hz₂)).aestronglyMeasurable measurableSet_Ici)
    (fwdExpConv_nonneg lam) (fun hh hm ↦ eLpNorm_fwdExpConv_le hlam hp1 le_rfl hh hm)
    fun t ht ↦ ?_
  rw [Pi.sub_apply, stableIntOp_def, stableIntOp_def, intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le ht, fwdExpConv_def, intervalIntegral.integral_of_le ht]
  exact norm_setIntegral_perturbation_diff_le measurableSet_Ioc hD hf_lip
    ((integrableOn_stable_integrand hq hqp hA hf_cont hED hf_lip hy hres_mem hz₁
      (t₀ := t) (t := t)).mono_set Ioc_subset_Icc_self)
    ((integrableOn_stable_integrand hq hqp hA hf_cont hED hf_lip hy hres_mem hz₂
      (t₀ := t) (t := t)).mono_set Ioc_subset_Icc_self)
    (integrableOn_exp_mul_Ioc_of_memLp hp1 (hz₁.sub hz₂).norm lam t)
    fun s hs ↦ ⟨hs.1.le, (Real.exp_pos _).le, hfwd t ht s hs.1.le hs.2⟩

private lemma eLpNorm_unstableIntOp_sub_le {A P : ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {q p : ℝ≥0∞} {D lam c : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hED : HasLinearExpDichotomyWith A P D lam) (hc0 : 0 ≤ c)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    {y z₁ z₂ : ℝ → X} (hy : DifferentiableOn ℝ y (Ici 0))
    (hres_mem : MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol)
    (hz₁ : MemLp z₁ p halfLineVol) (hz₂ : MemLp z₂ p halfLineVol) :
    eLpNorm (unstableIntOp A P f y z₁ - unstableIntOp A P f y z₂) p halfLineVol ≤
      ENNReal.ofReal ((c * D / lam) * (eLpNorm (z₁ - z₂) p halfLineVol).toReal) := by
  rcases (hasLinearExpDichotomyWith_iff.mp hED) with ⟨hD, hlam, _, _, _, hbwd⟩
  have hp1 : 1 ≤ p := hq.trans hqp
  refine eLpNorm_oneSided_sub_le hp1 hD hlam hc0 hz₁ hz₂
    (((continuousOn_unstableIntOp hq hqp hA hf_cont hED hf_lip hy hres_mem hz₁).sub
      (continuousOn_unstableIntOp hq hqp hA hf_cont hED hf_lip hy hres_mem
        hz₂)).aestronglyMeasurable measurableSet_Ici)
    (bwdExpConv_nonneg lam) (fun hh hm ↦ eLpNorm_bwdExpConv_le hlam hp1 le_rfl hh hm)
    fun t ht ↦ ?_
  rw [Pi.sub_apply, unstableIntOp_def, unstableIntOp_def, neg_sub_neg, bwdExpConv_def]
  have h1 := norm_setIntegral_perturbation_diff_le measurableSet_Ioi hD hf_lip
    (integrableOn_unstable_integrand hq hqp hA hf_cont hED hf_lip hy hres_mem hz₂ ht)
    (integrableOn_unstable_integrand hq hqp hA hf_cont hED hf_lip hy hres_mem hz₁ ht)
    (integrableOn_exp_mul_Ioi hlam hp1 (hz₂.sub hz₁).norm ht)
    fun s hs ↦ ⟨ht.trans hs.le, (Real.exp_pos _).le, hbwd t ht s (ht.trans hs.le) hs.le⟩
  have hnorm_sub : (fun s ↦ Real.exp (-lam * (s - t)) * ‖(z₂ - z₁) s‖) =
      fun s ↦ Real.exp (-lam * (s - t)) * ‖(z₁ - z₂) s‖ := by
    ext s; simp only [Pi.sub_apply, norm_sub_rev]
  simpa only [hnorm_sub] using h1

/-- Lipschitz bound `\eqref{contr}` in $L^p([0, \infty), X)$ for `\mathcal{T}`. -/
theorem eLpNorm_totalIntOp_sub_le {A P : ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {q p : ℝ≥0∞} {D lam c : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hED : HasLinearExpDichotomyWith A P D lam) (hc0 : 0 ≤ c)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    {y z₁ z₂ : ℝ → X} (hy : DifferentiableOn ℝ y (Ici 0))
    (hres_mem : MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol)
    (hz₁ : MemLp z₁ p halfLineVol) (hz₂ : MemLp z₂ p halfLineVol) :
    eLpNorm (totalIntOp A P f y z₁ - totalIntOp A P f y z₂) p halfLineVol ≤
      ENNReal.ofReal ((2 * c * D / lam) * (eLpNorm (z₁ - z₂) p halfLineVol).toReal) := by
  rcases (hasLinearExpDichotomyWith_iff.mp hED) with ⟨hD, hlam, _, _, _, _⟩
  have hsplit : totalIntOp A P f y z₁ - totalIntOp A P f y z₂ =
      (stableIntOp A P f y z₁ - stableIntOp A P f y z₂) +
        (unstableIntOp A P f y z₁ - unstableIntOp A P f y z₂) := by
    ext t; simp only [Pi.sub_apply, Pi.add_apply, totalIntOp_def]; abel
  have hterm_nonneg : 0 ≤ (c * D / lam) * (eLpNorm (z₁ - z₂) p halfLineVol).toReal :=
    mul_nonneg (div_nonneg (mul_nonneg hc0 hD.le) hlam.le) ENNReal.toReal_nonneg
  calc eLpNorm (totalIntOp A P f y z₁ - totalIntOp A P f y z₂) p halfLineVol
      ≤ eLpNorm (stableIntOp A P f y z₁ - stableIntOp A P f y z₂) p halfLineVol +
          eLpNorm (unstableIntOp A P f y z₁ - unstableIntOp A P f y z₂) p halfLineVol := by
        rw [hsplit]; exact eLpNorm_add_le (hq.trans hqp)
    _ ≤ ENNReal.ofReal ((c * D / lam) * (eLpNorm (z₁ - z₂) p halfLineVol).toReal) +
          ENNReal.ofReal ((c * D / lam) * (eLpNorm (z₁ - z₂) p halfLineVol).toReal) :=
        add_le_add
          (eLpNorm_stableIntOp_sub_le hq hqp hA hf_cont hED hc0 hf_lip hy hres_mem hz₁ hz₂)
          (eLpNorm_unstableIntOp_sub_le hq hqp hA hf_cont hED hc0 hf_lip hy hres_mem hz₁ hz₂)
    _ = ENNReal.ofReal ((2 * c * D / lam) * (eLpNorm (z₁ - z₂) p halfLineVol).toReal) := by
        rw [← ENNReal.ofReal_add hterm_nonneg hterm_nonneg]; congr 1; ring

/-! ### 2. Contraction on `Lp X p halfLineVol` and fixed-point solution -/

/-- Bounded linear-space operator `\mathcal{T} : L^p([0, \infty), X) \to L^p([0, \infty), X)`. -/
noncomputable def lpTotalOp {A P : ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {y : ℝ → X} {p q : ℝ≥0∞} {D lam c ε : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p)
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hED : HasLinearExpDichotomyWith A P D lam) (hc0 : 0 ≤ c) (hε0 : 0 ≤ ε)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    (hy : DifferentiableOn ℝ y (Ici 0))
    (hres_mem : MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol)
    (hres_norm : eLpNorm (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol ≤
      ENNReal.ofReal ε) (z : Lp X p halfLineVol) : Lp X p halfLineVol :=
  (memLp_and_eLpNorm_totalIntOp_le hq hqp hA hf_cont hED hc0 hε0 hf_lip hy hres_mem hres_norm
    (Lp.memLp z)).1.toLp (totalIntOp A P f y (z : ℝ → X))

/-- Self-mapping of `\overline{B}(0, L\varepsilon)` in `Lp X p halfLineVol` under `\mathcal{T}`. -/
theorem mapsTo_lpTotalOp_closedBall {A P : ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {y : ℝ → X} {p q : ℝ≥0∞} [Fact (1 ≤ p)] {D lam c ε : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p)
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hED : HasLinearExpDichotomyWith A P D lam) (hc0 : 0 ≤ c) (hc_lt : c < lam / (2 * D))
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    (hε : 0 < ε) (hy : DifferentiableOn ℝ y (Ici 0))
    (hres_mem : MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol)
    (hres_norm : eLpNorm (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol ≤
      ENNReal.ofReal ε) :
    MapsTo (lpTotalOp hq hqp hA hf_cont hED hc0 hε.le hf_lip hy hres_mem hres_norm)
      (Metric.closedBall (0 : Lp X p halfLineVol)
        (((2 * D * expKernelNorm lam (youngExp p q)) / (1 - 2 * c * D / lam)) * ε))
      (Metric.closedBall (0 : Lp X p halfLineVol)
        (((2 * D * expKernelNorm lam (youngExp p q)) / (1 - 2 * c * D / lam)) * ε)) := by
  rcases (hasLinearExpDichotomyWith_iff.mp hED) with ⟨hD, hlam, _, _, _, _⟩
  have hβ_lt : 2 * c * D / lam < 1 := by
    rw [div_lt_one hlam]; linarith [(lt_div_iff₀ (by positivity : 0 < 2 * D)).mp hc_lt]
  have hβ0 : 0 ≤ 2 * c * D / lam := by positivity
  have hk_pos := expKernelNorm_pos hlam (one_le_youngExp hqp)
  let L : ℝ := (2 * D * expKernelNorm lam (youngExp p q)) / (1 - 2 * c * D / lam)
  intro z hz; rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
  have h_bound := (memLp_and_eLpNorm_totalIntOp_le hq hqp hA hf_cont hED hc0 hε.le hf_lip hy
    hres_mem hres_norm (Lp.memLp z)).2
  have h1 : ‖lpTotalOp hq hqp hA hf_cont hED hc0 hε.le hf_lip hy hres_mem hres_norm z‖ ≤
      2 * D * expKernelNorm lam (youngExp p q) * ε + (2 * c * D / lam) * ‖z‖ := by
    dsimp only [lpTotalOp]; rw [Lp.norm_toLp, Lp.norm_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_bound).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg (by positivity) (mul_nonneg hβ0 ENNReal.toReal_nonneg)))
  calc ‖lpTotalOp hq hqp hA hf_cont hED hc0 hε.le hf_lip hy hres_mem hres_norm z‖
      ≤ 2 * D * expKernelNorm lam (youngExp p q) * ε + (2 * c * D / lam) * ‖z‖ := h1
    _ ≤ 2 * D * expKernelNorm lam (youngExp p q) * ε + (2 * c * D / lam) * (L * ε) := by gcongr
    _ = L * ε := by
        dsimp [L]
        have hne : -(D * c * 2) + lam ≠ 0 := by
          linarith [(lt_div_iff₀ (by positivity : 0 < 2 * D)).mp hc_lt]
        field_simp [hlam.ne']; linear_combination -inv_mul_cancel₀ hne

private lemma contractingWith_of_eLpNorm_sub_le {A P : ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {q p : ℝ≥0∞} [Fact (1 ≤ p)] {D lam c ε β : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p)
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hED : HasLinearExpDichotomyWith A P D lam) (hc0 : 0 ≤ c)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    {y : ℝ → X} (hy : DifferentiableOn ℝ y (Ici 0))
    (hres_mem : MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol)
    (hε0 : 0 ≤ ε) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hres_norm : eLpNorm (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol ≤
      ENNReal.ofReal ε)
    (h_lip : ∀ z₁ z₂ : ℝ → X, MemLp z₁ p halfLineVol → MemLp z₂ p halfLineVol →
      eLpNorm (totalIntOp A P f y z₁ - totalIntOp A P f y z₂) p halfLineVol ≤
        ENNReal.ofReal (β * (eLpNorm (z₁ - z₂) p halfLineVol).toReal)) :
    ContractingWith ⟨β, hβ0⟩
      (lpTotalOp hq hqp hA hf_cont hED hc0 hε0 hf_lip hy hres_mem hres_norm) := by
  refine ⟨NNReal.coe_lt_one.mp hβ1, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hae : ((lpTotalOp hq hqp hA hf_cont hED hc0 hε0 hf_lip hy hres_mem hres_norm z₁ -
      lpTotalOp hq hqp hA hf_cont hED hc0 hε0 hf_lip hy hres_mem hres_norm z₂ :
      Lp X p halfLineVol) : ℝ → X) =ᵐ[halfLineVol]
      totalIntOp A P f y (z₁ : ℝ → X) - totalIntOp A P f y (z₂ : ℝ → X) := by
    filter_upwards [Lp.coeFn_sub
      (lpTotalOp hq hqp hA hf_cont hED hc0 hε0 hf_lip hy hres_mem hres_norm z₁)
      (lpTotalOp hq hqp hA hf_cont hED hc0 hε0 hf_lip hy hres_mem hres_norm z₂),
      MemLp.coeFn_toLp (memLp_and_eLpNorm_totalIntOp_le hq hqp hA hf_cont hED hc0 hε0 hf_lip hy
        hres_mem hres_norm (Lp.memLp z₁)).1,
      MemLp.coeFn_toLp (memLp_and_eLpNorm_totalIntOp_le hq hqp hA hf_cont hED hc0 hε0 hf_lip hy
        hres_mem hres_norm (Lp.memLp z₂)).1] with t hsub h1 h2
    dsimp only [lpTotalOp] at hsub ⊢; rw [hsub, Pi.sub_apply, h1, h2, Pi.sub_apply]
  rw [Lp.norm_def, eLpNorm_congr_ae hae]
  calc (eLpNorm (totalIntOp A P f y (z₁ : ℝ → X) - totalIntOp A P f y (z₂ : ℝ → X)) p
          halfLineVol).toReal
      ≤ (ENNReal.ofReal (β *
          (eLpNorm ((z₁ : ℝ → X) - (z₂ : ℝ → X)) p halfLineVol).toReal)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (h_lip _ _ (Lp.memLp z₁) (Lp.memLp z₂))
    _ = β * (eLpNorm ((z₁ : ℝ → X) - (z₂ : ℝ → X)) p halfLineVol).toReal :=
        ENNReal.toReal_ofReal (mul_nonneg hβ0 ENNReal.toReal_nonneg)
    _ = β * (eLpNorm (z₁ - z₂) p halfLineVol).toReal := by
        rw [eLpNorm_congr_ae (Lp.coeFn_sub z₁ z₂)]
    _ = β * ‖z₁ - z₂‖ := by rw [Lp.norm_def]

private lemma isSemilinearSol_of_fixedPoint {A P : ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {q p : ℝ≥0∞} {D lam c : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hED : HasLinearExpDichotomyWith A P D lam)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    {y z_tilde : ℝ → X} (hy : DifferentiableOn ℝ y (Ici 0))
    (hres_mem : MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol)
    (hz_mem : MemLp z_tilde p halfLineVol)
    (hz_fp : ∀ t ≥ 0, totalIntOp A P f y z_tilde t = z_tilde t) :
    IsSemilinearSol A f (y + z_tilde) := by
  have hz_cont : ContinuousOn z_tilde (Ici 0) :=
    ((continuousOn_stableIntOp hq hqp hA hf_cont hED hf_lip hy hres_mem hz_mem).add
      (continuousOn_unstableIntOp hq hqp hA hf_cont hED hf_lip hy hres_mem hz_mem)).congr
      (fun t ht ↦ (hz_fp t ht).symm)
  let φ₁ : ℝ → X := fun s ↦
    evolFamily A 0 s (P s (A s (y s) + f s (y s + z_tilde s) - derivWithin y (Ici 0) s))
  let φ₂ : ℝ → X := fun s ↦ evolFamily A 0 s ((ContinuousLinearMap.id ℝ X - P s)
    (A s (y s) + f s (y s + z_tilde s) - derivWithin y (Ici 0) s))
  let ψ : ℝ → X := fun s ↦ evolFamily A 0 s (f s (y s + z_tilde s))
  let res_lin : ℝ → X := fun s ↦ derivWithin y (Ici 0) s - A s (y s)
  have hφ₂_Ioi0 :=
    integrableOn_unstable_integrand hq hqp hA hf_cont hED hf_lip hy hres_mem hz_mem le_rfl
  have hint_φ₁ : ∀ b ≥ 0, IntervalIntegrable φ₁ volume 0 b := fun b hb ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb).2
      (integrableOn_stable_integrand hq hqp hA hf_cont hED hf_lip hy hres_mem hz_mem
        (t₀ := 0) (t := b))
  have hint_φ₂ : ∀ b ≥ 0, IntervalIntegrable φ₂ volume 0 b := fun b hb ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2 (hφ₂_Ioi0.mono_set Ioc_subset_Ioi_self)
  have hψ_cont : ContinuousOn ψ (Ici 0) :=
    (evolFamily_continuous_op_snd hA 0).continuousOn.clm_apply
      (hf_cont.comp (continuousOn_id.prodMk (hy.continuousOn.add hz_cont)) fun _ hs ↦ ⟨hs, trivial⟩)
  have hint_ψ : ∀ b ≥ 0, IntervalIntegrable ψ volume 0 b := fun b hb ↦
    (hψ_cont.mono (by rw [uIcc_of_le hb]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hint_res_lin : ∀ b ≥ 0, IntervalIntegrable res_lin volume 0 b := by
    intro b hb; have hfy_cont : ContinuousOn (fun s ↦ f s (y s)) (Icc 0 b) :=
      hf_cont.comp (continuousOn_id.prodMk (hy.continuousOn.mono Icc_subset_Ici_self))
        fun s (hs : s ∈ Icc 0 b) ↦ ⟨hs.1, trivial⟩
    rw [show res_lin = fun s ↦ (derivWithin y (Ici 0) s - A s (y s) - f s (y s)) + f s (y s) by
      ext s; dsimp [res_lin]; abel]
    exact (intervalIntegrable_of_memLp_halfLineVol hq hres_mem le_rfl hb).add
      ((uIcc_of_le hb ▸ hfy_cont).intervalIntegrable)
  have hint_evol_res :
      ∀ b ≥ 0, IntervalIntegrable (fun s ↦ evolFamily A 0 s (res_lin s)) volume 0 b :=
    fun b hb ↦ intervalIntegrable_clm_apply (evolFamily_continuous_op_snd hA 0).continuousOn
      (hint_res_lin b hb)
  let v₀ : X := y 0 - ∫ s in Ioi (0 : ℝ), φ₂ s
  have heq_sol : EqOn (y + z_tilde)
      (fun t ↦ evolFamily A t 0 v₀ + evolFamily A t 0 (∫ s in (0 : ℝ)..t, ψ s)) (Ici 0) := by
    intro t ht
    have h_st : stableIntOp A P f y z_tilde t = evolFamily A t 0 (∫ s in (0 : ℝ)..t, φ₁ s) := by
      rw [stableIntOp_def,
        ← ContinuousLinearMap.intervalIntegral_comp_comm (evolFamily A t 0) (hint_φ₁ t ht)]
      exact intervalIntegral.integral_congr fun s _ ↦ (evolFamily_comp_apply hA t 0 s _).symm
    have hsplit : ∫ s in Ioi (0 : ℝ), φ₂ s = (∫ s in (0 : ℝ)..t, φ₂ s) + ∫ s in Ioi t, φ₂ s := by
      rw [intervalIntegral.integral_of_le ht, ← setIntegral_union Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hφ₂_Ioi0.mono_set Ioc_subset_Ioi_self)
        (hφ₂_Ioi0.mono_set (Ioi_subset_Ioi ht)), Ioc_union_Ioi_eq_Ioi ht]
    have h_un : unstableIntOp A P f y z_tilde t =
        evolFamily A t 0 ((∫ s in (0 : ℝ)..t, φ₂ s) - ∫ s in Ioi (0 : ℝ), φ₂ s) := by
      rw [unstableIntOp_def, ← setIntegral_congr_fun measurableSet_Ioi
          (fun s _ ↦ evolFamily_comp_apply hA t 0 s _),
        (evolFamily A t 0).integral_comp_comm (hφ₂_Ioi0.mono_set (Ioi_subset_Ioi ht)),
        hsplit, sub_add_cancel_left (∫ s in (0 : ℝ)..t, φ₂ s) _, map_neg]
    have h_int_sum : (∫ s in (0 : ℝ)..t, φ₁ s) + (∫ s in (0 : ℝ)..t, φ₂ s) =
        (∫ s in (0 : ℝ)..t, ψ s) - ∫ s in (0 : ℝ)..t, evolFamily A 0 s (res_lin s) := by
      rw [← intervalIntegral.integral_add (hint_φ₁ t ht) (hint_φ₂ t ht),
        ← intervalIntegral.integral_sub (hint_ψ t ht) (hint_evol_res t ht)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [φ₁, φ₂, ψ, res_lin]; rw [← map_add, ← map_sub]; congr 1
      simp only [sub_apply, ContinuousLinearMap.id_apply]; abel
    have h_voc : evolFamily A t 0 (∫ s in (0 : ℝ)..t, evolFamily A 0 s (res_lin s)) =
        y t - evolFamily A t 0 (y 0) := by
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm (evolFamily A t 0) (hint_evol_res t ht),
        intervalIntegral.integral_congr fun s _ ↦ evolFamily_comp_apply hA t 0 s _]
      exact (variationOfConstants_eq hA hy hint_res_lin ht le_rfl).symm
    calc (y + z_tilde) t = y t + totalIntOp A P f y z_tilde t := by rw [Pi.add_apply, hz_fp t ht]
      _ = y t + (evolFamily A t 0 ((∫ s in (0 : ℝ)..t, φ₁ s) + (∫ s in (0 : ℝ)..t, φ₂ s) -
            ∫ s in Ioi (0 : ℝ), φ₂ s)) := by
          rw [totalIntOp_def, h_st, h_un, ← map_add, add_sub_assoc]
      _ = evolFamily A t 0 v₀ + evolFamily A t 0 (∫ s in (0 : ℝ)..t, ψ s) := by
          rw [h_int_sum, map_sub, map_sub, h_voc]; dsimp [v₀]; rw [map_sub]; abel
  rw [isSemilinearSol_iff]; intro t ht
  have hd2 : HasDerivWithinAt (fun τ ↦ evolFamily A τ 0 (∫ s in (0 : ℝ)..τ, ψ s))
      (A t (evolFamily A t 0 (∫ s in (0 : ℝ)..t, ψ s)) + f t ((y + z_tilde) t)) (Ici 0) t := by
    refine (((evolFamily_hasDerivAt_fst hA ht 0).hasDerivWithinAt (s := Ici 0)).clm_apply
      (hasDerivWithinAt_intervalIntegral_of_continuousOn hψ_cont ht)).congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, ψ, evolFamily_comp_symm_apply hA t 0, Pi.add_apply]
  refine (((isLinearSol_evolFamily hA 0 v₀ t ht).add hd2).congr_deriv ?_).congr heq_sol (heq_sol ht)
  rw [← add_assoc, ← map_add]; have h0 := heq_sol ht; dsimp only at h0; rw [← h0]

private lemma exists_semilinearSol_of_totalIntOp_bounds {A P : ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {q p : ℝ≥0∞} {D lam c : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hED : HasLinearExpDichotomyWith A P D lam) (hc0 : 0 ≤ c)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    {y : ℝ → X} (hy : DifferentiableOn ℝ y (Ici 0))
    (hres_mem : MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol)
    {ε α β : ℝ} (hε : 0 < ε) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hres_norm : eLpNorm (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol ≤
      ENNReal.ofReal ε)
    (h_bound : ∀ z : ℝ → X, MemLp z p halfLineVol →
      eLpNorm (totalIntOp A P f y z) p halfLineVol ≤
        ENNReal.ofReal (α * ε + β * (eLpNorm z p halfLineVol).toReal))
    (h_lip : ∀ z₁ z₂ : ℝ → X, MemLp z₁ p halfLineVol → MemLp z₂ p halfLineVol →
      eLpNorm (totalIntOp A P f y z₁ - totalIntOp A P f y z₂) p halfLineVol ≤
        ENNReal.ofReal (β * (eLpNorm (z₁ - z₂) p halfLineVol).toReal)) :
    ∃ x : ℝ → X, IsSemilinearSol A f x ∧ MemLp (x - y) p halfLineVol ∧
      eLpNorm (x - y) p halfLineVol ≤ ENNReal.ofReal ((α / (1 - β)) * ε) := by
  have : Fact (1 ≤ p) := ⟨hq.trans hqp⟩
  let T_lp := lpTotalOp hq hqp hA hf_cont hED hc0 hε.le hf_lip hy hres_mem hres_norm
  have hContr := contractingWith_of_eLpNorm_sub_le hq hqp hA hf_cont hED hc0 hf_lip hy hres_mem
    hε.le hβ0 hβ1 hres_norm h_lip
  let z_lp : Lp X p halfLineVol := hContr.fixedPoint T_lp
  have hz_fp_lp : T_lp z_lp = z_lp := hContr.fixedPoint_isFixedPt
  have hz_norm_le : ‖z_lp‖ ≤ (α / (1 - β)) * ε := by
    have hdist := hContr.dist_fixedPoint_le (0 : Lp X p halfLineVol)
    rw [dist_zero_left, dist_zero_left] at hdist
    have hT0_le : ‖T_lp 0‖ ≤ α * ε := by
      have hb0 := h_bound ((0 : Lp X p halfLineVol) : ℝ → X) (Lp.memLp (0 : Lp X p halfLineVol))
      rw [eLpNorm_congr_ae (Lp.coeFn_zero _ _ _), eLpNorm_zero, ENNReal.toReal_zero, mul_zero,
        add_zero] at hb0
      dsimp only [T_lp, lpTotalOp]; rw [Lp.norm_toLp]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb0).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hα.le hε.le))
    calc ‖z_lp‖ ≤ ‖T_lp 0‖ / (1 - β) := hdist
      _ ≤ (α * ε) / (1 - β) := div_le_div_of_nonneg_right hT0_le (sub_pos.mpr hβ1).le
      _ = (α / (1 - β)) * ε := (div_mul_eq_mul_div α (1 - β) ε).symm
  let z_tilde : ℝ → X := totalIntOp A P f y (z_lp : ℝ → X)
  have hz_tilde_mem := (memLp_and_eLpNorm_totalIntOp_le hq hqp hA hf_cont hED hc0 hε.le hf_lip hy
    hres_mem hres_norm (Lp.memLp z_lp)).1
  have hz_tilde_ae : z_tilde =ᵐ[halfLineVol] (z_lp : ℝ → X) := by
    have h1 := MemLp.coeFn_toLp hz_tilde_mem
    change ((T_lp z_lp : Lp X p halfLineVol) : ℝ → X) =ᵐ[halfLineVol] z_tilde at h1
    rw [hz_fp_lp] at h1; exact h1.symm
  have hx_sub : (y + z_tilde) - y = z_tilde := add_sub_cancel_left y z_tilde
  refine ⟨y + z_tilde, isSemilinearSol_of_fixedPoint hq hqp hA hf_cont hED hf_lip hy hres_mem
    hz_tilde_mem (fun t ht ↦ totalIntOp_congr_ae hz_tilde_ae ht),
    by simpa [hx_sub] using hz_tilde_mem, ?_⟩
  rw [hx_sub, eLpNorm_congr_ae hz_tilde_ae,
    ← ENNReal.ofReal_toReal ((Lp.memLp z_lp).eLpNorm_lt_top.ne),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (div_nonneg hα.le (sub_pos.mpr hβ1).le) hε.le),
    ← Lp.norm_def z_lp]
  exact hz_norm_le

/-- Contraction property of `lpTotalOp` on `Lp X p halfLineVol`. -/
theorem contractingWith_lpTotalOp {A P : ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {y : ℝ → X} {p q : ℝ≥0∞} [Fact (1 ≤ p)] {D lam c ε : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p)
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hED : HasLinearExpDichotomyWith A P D lam) (hc0 : 0 ≤ c) (hc_lt : c < lam / (2 * D))
    (hε0 : 0 ≤ ε) (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    (hy : DifferentiableOn ℝ y (Ici 0))
    (hres_mem : MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol)
    (hres_norm : eLpNorm (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol ≤
      ENNReal.ofReal ε) :
    ContractingWith
      ⟨2 * c * D / lam, div_nonneg (mul_nonneg (mul_nonneg zero_le_two hc0)
        (hasLinearExpDichotomyWith_iff.mp hED).1.le) (hasLinearExpDichotomyWith_iff.mp hED).2.1.le⟩
      (lpTotalOp hq hqp hA hf_cont hED hc0 hε0 hf_lip hy hres_mem hres_norm) := by
  rcases (hasLinearExpDichotomyWith_iff.mp hED) with ⟨hD, hlam, _, _, _, _⟩
  have hβ_lt : 2 * c * D / lam < 1 := by
    rw [div_lt_one hlam]; linarith [(lt_div_iff₀ (by positivity : 0 < 2 * D)).mp hc_lt]
  exact contractingWith_of_eLpNorm_sub_le hq hqp hA hf_cont hED hc0 hf_lip hy hres_mem hε0
    (by positivity) hβ_lt hres_norm fun z₁ z₂ hz₁ hz₂ ↦
      eLpNorm_totalIntOp_sub_le hq hqp hA hf_cont hED hc0 hf_lip hy hres_mem hz₁ hz₂

/-! ### 3. Theorem 1 and Corollary 1 -/

/-- **Theorem 1**: under an exponential dichotomy with constants `D, λ > 0`
and Lipschitz constant `0 ≤ c < λ / (2D)`, `L = (2D (λ r)^{-1/r}) / (1 - 2cD/λ)` is an
$(L^p, L^q)$ HUS constant for `x' = A(t)x + f(t, x)` (for `DifferentiableOn` `y`). -/
theorem main_theorem_husConstant {A P : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {p q : ℝ≥0∞} {D lam c : ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p) (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hED : HasLinearExpDichotomyWith A P D lam) (hc0 : 0 ≤ c) (hc_lt : c < lam / (2 * D))
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖) :
    IsHUSConstantDiff A f p q
      ((2 * D * expKernelNorm lam (youngExp p q)) / (1 - 2 * c * D / lam)) := by
  rcases (hasLinearExpDichotomyWith_iff.mp hED) with ⟨hD, hlam, _, _, _, _⟩
  have hβ_lt : 2 * c * D / lam < 1 := by
    rw [div_lt_one hlam]; linarith [(lt_div_iff₀ (by positivity : 0 < 2 * D)).mp hc_lt]
  have hk_pos := expKernelNorm_pos hlam (one_le_youngExp hqp)
  have hα_pos : 0 < 2 * D * expKernelNorm lam (youngExp p q) := by positivity
  exact ⟨div_pos hα_pos (sub_pos.mpr hβ_lt), fun ε hε y hy hres_mem hres_norm ↦
    exists_semilinearSol_of_totalIntOp_bounds hq hqp hA hf_cont hED hc0 hf_lip hy hres_mem
      hε hα_pos (by positivity) hβ_lt hres_norm
      (fun z hz ↦ (memLp_and_eLpNorm_totalIntOp_le hq hqp hA hf_cont hED hc0 hε.le hf_lip hy
        hres_mem hres_norm hz).2)
      (fun z₁ z₂ hz₁ hz₂ ↦ eLpNorm_totalIntOp_sub_le hq hqp hA hf_cont hED hc0 hf_lip hy
        hres_mem hz₁ hz₂)⟩

/-- **Theorem 1** (`\label{main:thm}`, explicit HUS constant for $C^1$ approximate solutions). -/
theorem main_theorem_husConstant_c1 {A P : ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {p q : ℝ≥0∞} {D lam c : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hED : HasLinearExpDichotomyWith A P D lam) (hc0 : 0 ≤ c) (hc_lt : c < lam / (2 * D))
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖) :
    IsHUSConstant A f p q ((2 * D * expKernelNorm lam (youngExp p q)) / (1 - 2 * c * D / lam)) :=
  (main_theorem_husConstant hq hqp hA hf_cont hED hc0 hc_lt hf_lip).toIsHUSConstant

/-- **Theorem 1**: if `x' = A(t)x` admits an exponential dichotomy with
`D, λ > 0` and `f(t, ·)` is Lipschitz on `[0, ∞)` with `0 ≤ c < λ / (2D)`, then
`x' = A(t)x + f(t, x)` has $(L^p, L^q)$ Hyers–Ulam stability for `1 ≤ q ≤ p ≤ ∞`. -/
theorem main_theorem {A : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {p q : ℝ≥0∞}
    (hq : 1 ≤ q) (hqp : q ≤ p) (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hED : ∃ (P : ℝ → X →L[ℝ] X) (D lam c : ℝ),
      HasLinearExpDichotomyWith A P D lam ∧ 0 ≤ c ∧ c < lam / (2 * D) ∧
      ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖) :
    HasLpqHyersUlamStability A f p q := by
  obtain ⟨P, D, lam, c, hED', hc0, hc_lt, hf_lip⟩ := hED
  exact ⟨_, main_theorem_husConstant_c1 hq hqp hA hf_cont hED' hc0 hc_lt hf_lip⟩

/-- **Corollary 1** (`\label{Lpqlinear}`, explicit HUS constant): for `x' = A(t)x` admitting an
exponential dichotomy with `D, λ > 0`, `L = 2D (λ r)^{-1/r}` is an $(L^p, L^q)$ HUS constant. -/
theorem linear_husConstant {A P : ℝ → X →L[ℝ] X} {p q : ℝ≥0∞} {D lam : ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p) (hA : ContinuousOn A (Ici 0))
    (hED : HasLinearExpDichotomyWith A P D lam) :
    IsHUSConstantDiff A (fun _ _ ↦ 0) p q (2 * D * expKernelNorm lam (youngExp p q)) := by
  rcases (hasLinearExpDichotomyWith_iff.mp hED) with ⟨hD, hlam, _, _, _, _⟩
  simpa using main_theorem_husConstant (f := fun _ _ ↦ (0 : X)) (c := 0) hq hqp hA
    continuousOn_const hED le_rfl (div_pos hlam (by positivity)) (fun _ _ _ _ ↦ by simp)

/-- **Corollary 1**: if `x' = A(t)x` admits an exponential dichotomy, then
`x' = A(t)x` has $(L^p, L^q)$ Hyers–Ulam stability for all `1 ≤ q ≤ p ≤ ∞`. -/
theorem linear_lpq_hyersUlamStability {A : ℝ → X →L[ℝ] X} {p q : ℝ≥0∞}
    (hq : 1 ≤ q) (hqp : q ≤ p) (hA : ContinuousOn A (Ici 0))
    (hED : HasLinearExpDichotomy A) :
    HasLpqHyersUlamStability A (fun _ _ ↦ 0) p q := by
  obtain ⟨P, D, lam, hED'⟩ := hED; exact ⟨_, (linear_husConstant hq hqp hA hED').toIsHUSConstant⟩

end IntegralOperatorsComplete

/-! ### 4. Remark 2: Unbounded $L^q$ perturbations -/

section RemarkTwo

private noncomputable def tentSpike (q' : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if n = 0 then 0 else (n : ℝ) * max 0 (1 - ((n : ℝ) + 1) ^ (q' + 2) * |t - (n : ℝ)|)

private lemma tentSpike_nonneg (q' : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ tentSpike q' n t := by
  unfold tentSpike; split_ifs; exacts [le_rfl, mul_nonneg (Nat.cast_nonneg n) (le_max_left _ _)]

private lemma continuous_tentSpike (q' : ℝ) (n : ℕ) : Continuous (tentSpike q' n) := by
  unfold tentSpike; split_ifs
  · exact continuous_const
  · exact continuous_const.mul (continuous_const.max (continuous_const.sub
      (continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const)))))

private lemma tentSpike_eq_zero_of_half_le {q' : ℝ} (hq' : 0 ≤ q') (n : ℕ) {t : ℝ}
    (ht : 1 / 2 ≤ |t - (n : ℝ)|) : tentSpike q' n t = 0 := by
  rw [tentSpike]; split_ifs with hn
  · rfl
  · have hbase : (2 : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (Nat.one_le_iff_ne_zero.mpr hn)
    have hpow : (2 : ℝ) ≤ ((n : ℝ) + 1) ^ (q' + 2) :=
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ (q' + 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ ((n : ℝ) + 1) ^ (q' + 2) := Real.rpow_le_rpow (by norm_num) hbase (by linarith)
    have hprod : 1 ≤ ((n : ℝ) + 1) ^ (q' + 2) * |t - (n : ℝ)| := by
      have hpos : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ (q' + 2) := by positivity
      linarith [mul_le_mul hpow ht (by norm_num) hpos]
    simp [max_eq_left (sub_nonpos.mpr hprod)]

private lemma tentSpike_unique_support {q' : ℝ} (hq' : 0 ≤ q') {t : ℝ} {n m : ℕ}
    (hnm : n ≠ m) (hn : tentSpike q' n t ≠ 0) : tentSpike q' m t = 0 := by
  have htn : |t - (n : ℝ)| < 1 / 2 := by
    by_contra hge; push Not at hge; exact hn (tentSpike_eq_zero_of_half_le hq' n hge)
  have hdist : (1 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Nat.cast_injective.ne hnm))
  have htri : |(n : ℝ) - (m : ℝ)| ≤ |(n : ℝ) - t| + |t - (m : ℝ)| := abs_sub_le _ _ _
  rw [abs_sub_comm (n : ℝ) t] at htri; exact tentSpike_eq_zero_of_half_le hq' m (by linarith)

/-- **Remark 2** (scalar witness): for `1 ≤ q < ∞`, there exists a continuous function
`w : ℝ → ℝ` in `L^q([0, ∞), ℝ)` that is unbounded on `[0, ∞)`. -/
theorem unbounded_lpq_function {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ∞) :
    ∃ w : ℝ → ℝ, Continuous w ∧ MemLp w q halfLineVol ∧ ∀ M : ℝ, ∃ t ≥ 0, M < |w t| := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hq'_pos : 0 < q.toReal :=
    zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hq_top hq1)
  let q' : ℝ := q.toReal; let w : ℝ → ℝ := fun t ↦ ∑' n : ℕ, tentSpike q' n t
  have hw_cont : Continuous w := by
    rw [continuous_iff_continuousAt]; intro t₀
    let S : Finset ℕ := Finset.Icc 0 (Nat.ceil (max (t₀ + 1) 0) + 1)
    have hcont_sum : Continuous (fun t ↦ ∑ n ∈ S, tentSpike q' n t) := by
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]; exact (continuous_tentSpike q' a).add ih
    refine hcont_sum.continuousAt.congr ?_
    filter_upwards [Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)] with t ht
    symm; refine tsum_eq_sum fun n hn ↦ ?_; apply tentSpike_eq_zero_of_half_le hq'_pos.le n
    simp only [S, Finset.mem_Icc, Nat.zero_le, true_and, not_le] at hn
    have hceil : max (t₀ + 1) 0 ≤ (Nat.ceil (max (t₀ + 1) 0) : ℝ) := Nat.le_ceil _
    have hn_gt : (Nat.ceil (max (t₀ + 1) 0) + 1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact (by linarith [le_max_left (t₀ + 1) 0, ht.2] : 1 / 2 ≤ (n : ℝ) - t).trans
      ((le_abs_self _).trans_eq (abs_sub_comm _ _))
  have hw_unbdd : ∀ M : ℝ, ∃ t ≥ 0, M < |w t| := by
    intro M; obtain ⟨k, hk⟩ := exists_nat_gt (max M 1)
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith [le_max_right M 1]
    have hwk : w (k : ℝ) = (k : ℝ) := by
      change ∑' n : ℕ, tentSpike q' n (k : ℝ) = (k : ℝ); rw [tsum_eq_single k]
      · simp [tentSpike, hk0]
      · intro n hnk; exact tentSpike_unique_support hq'_pos.le hnk.symm (by simp [tentSpike, hk0])
    exact ⟨(k : ℝ), Nat.cast_nonneg k, by
      rw [hwk, abs_of_nonneg (Nat.cast_nonneg k)]; exact (le_max_left M 1).trans_lt hk⟩
  have hw_top : eLpNorm w q halfLineVol < ∞ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hw_cont.aestronglyMeasurable]
    refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq'_pos.le) ?_
    change ∫⁻ t : ℝ, ‖w t‖ₑ ^ q' ∂halfLineVol ≠ ∞
    have hpt : ∀ t : ℝ, ‖w t‖ₑ ^ q' = ∑' n : ℕ, ‖tentSpike q' n t‖ₑ ^ q' := by
      intro t; by_cases hex : ∃ k : ℕ, tentSpike q' k t ≠ 0
      · obtain ⟨k, hk⟩ := hex; rw [show w t = tentSpike q' k t from
          tsum_eq_single k fun n hnk ↦ tentSpike_unique_support hq'_pos.le hnk.symm hk]; symm
        exact tsum_eq_single k fun n hnk ↦ by
          rw [tentSpike_unique_support hq'_pos.le hnk.symm hk, eNorm_zero,
            ENNReal.zero_rpow_of_pos hq'_pos]
      · push Not at hex; rw [show w t = 0 by simp [w, hex], eNorm_zero,
          ENNReal.zero_rpow_of_pos hq'_pos]; symm
        exact tsum_eq_zero_iff.mpr fun n ↦ by
          rw [hex n, eNorm_zero, ENNReal.zero_rpow_of_pos hq'_pos]
    simp_rw [hpt]
    rw [lintegral_tsum fun n ↦
      (((continuous_tentSpike q' n).measurable.eNorm).pow_const q').aemeasurable]
    have hterm_le : ∀ n : ℕ, ∫⁻ t : ℝ, ‖tentSpike q' n t‖ₑ ^ q' ∂halfLineVol ≤
        ENNReal.ofReal (2 * ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
      intro n; rcases eq_or_ne n 0 with rfl | hn0
      · simp only [tentSpike, ↓reduceIte, eNorm_zero]
        rw [ENNReal.zero_rpow_of_pos hq'_pos, lintegral_zero]; exact zero_le
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
        let δ : ℝ := ((n : ℝ) + 1) ^ (-(q' + 2))
        have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hn1_pos _
        have hsupp : ∀ t : ℝ, t ∉ Icc ((n : ℝ) - δ) ((n : ℝ) + δ) →
            ‖tentSpike q' n t‖ₑ ^ q' = 0 := by
          intro t ht
          have habs : δ < |t - (n : ℝ)| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at ht; rcases ht with hlt | hgt
            · rw [abs_of_neg (sub_neg.mpr (by linarith)), neg_sub]; linarith
            · rw [abs_of_pos (sub_pos.mpr (by linarith))]; linarith
          have hprod : 1 ≤ ((n : ℝ) + 1) ^ (q' + 2) * |t - (n : ℝ)| := by
            have hmul := mul_le_mul_of_nonneg_left habs.le (Real.rpow_nonneg hn1_pos.le (q' + 2))
            have hinv : ((n : ℝ) + 1) ^ (q' + 2) * δ = 1 := by
              dsimp [δ]; rw [← Real.rpow_add hn1_pos, add_neg_cancel, Real.rpow_zero]
            linarith
          have hz : tentSpike q' n t = 0 := by
            simp [tentSpike, hn0, max_eq_left (sub_nonpos.mpr hprod)]
          rw [hz, eNorm_zero, ENNReal.zero_rpow_of_pos hq'_pos]
        have hbd : ∀ t : ℝ, ‖tentSpike q' n t‖ₑ ^ q' ≤
            Set.indicator (Icc ((n : ℝ) - δ) ((n : ℝ) + δ))
              (fun _ ↦ ENNReal.ofReal ((n : ℝ) ^ q')) t := by
          intro t; by_cases ht : t ∈ Icc ((n : ℝ) - δ) ((n : ℝ) + δ)
          · rw [Set.indicator_of_mem ht]
            have hle_n : tentSpike q' n t ≤ (n : ℝ) := by
              simp only [tentSpike, hn0, ↓reduceIte]
              exact mul_le_of_le_one_right hn_pos.le (max_le zero_le_one
                (sub_le_self _ (mul_nonneg (Real.rpow_nonneg hn1_pos.le _) (abs_nonneg _))))
            rw [Real.eNorm_eq_ofReal (tentSpike_nonneg q' n t),
              ENNReal.ofReal_rpow_of_nonneg (tentSpike_nonneg q' n t) hq'_pos.le]
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow (tentSpike_nonneg q' n t) hle_n hq'_pos.le)
          · rw [Set.indicator_of_notMem ht, hsupp t ht]
        calc ∫⁻ t : ℝ, ‖tentSpike q' n t‖ₑ ^ q' ∂halfLineVol
            ≤ ∫⁻ t : ℝ, Set.indicator (Icc ((n : ℝ) - δ) ((n : ℝ) + δ))
                (fun _ ↦ ENNReal.ofReal ((n : ℝ) ^ q')) t ∂volume :=
              (lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_mono hbd)
          _ = ENNReal.ofReal ((n : ℝ) ^ q' * (2 * δ)) := by
              rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
                ← ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le _)]; congr 2; ring
          _ ≤ ENNReal.ofReal (2 * ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hpow_le : (n : ℝ) ^ q' ≤ ((n : ℝ) + 1) ^ q' :=
                Real.rpow_le_rpow hn_pos.le (by linarith) hq'_pos.le
              calc (n : ℝ) ^ q' * (2 * δ) ≤ 2 * (((n : ℝ) + 1) ^ q' * δ) := by
                    calc (n : ℝ) ^ q' * (2 * δ) = 2 * ((n : ℝ) ^ q' * δ) := by ring
                      _ ≤ 2 * (((n : ℝ) + 1) ^ q' * δ) := by gcongr
                _ = 2 * ((n : ℝ) + 1) ^ (-2 : ℝ) := by
                    dsimp [δ]; rw [← Real.rpow_add hn1_pos]; congr 2; ring
    have hsum_real : Summable (fun n : ℕ ↦ 2 * ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
      simpa [Nat.cast_add_one] using
        ((Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective
          (add_left_injective 1)).mul_left 2
    have hsum_le : (∑' n : ℕ, ∫⁻ t : ℝ, ‖tentSpike q' n t‖ₑ ^ q' ∂halfLineVol) ≤
        ENNReal.ofReal (∑' n : ℕ, 2 * ((n : ℝ) + 1) ^ (-2 : ℝ)) :=
      (tsum_le_tsum hterm_le).trans_eq
        (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_real).symm
    exact lt_top_iff_ne_top.mp (lt_of_le_of_lt hsum_le ENNReal.ofReal_lt_top)
  exact ⟨w, hw_cont, hw_top, hw_unbdd⟩

/-- **Remark 2** (inhomogeneous ODE approximate solution): for `1 ≤ q < ∞`, continuous
`A : [0, ∞) → B(X)`, unit `v₀ ∈ X`, and `ε > 0`, there exists a $C^1$ function `y` on `[0, ∞)`
with `y' - A y ∈ L^q([0, ∞), X)`, `‖y' - A y‖_{L^q} ≤ ε`, and unbounded sup-norm. -/
theorem unbounded_perturbation_example {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {A : ℝ → X →L[ℝ] X} {q : ℝ≥0∞} {ε : ℝ}
    (hq1 : 1 ≤ q) (hq_top : q ≠ ∞) (hA : ContinuousOn A (Ici 0))
    {v₀ : X} (hv₀ : ‖v₀‖ = 1) (hε : 0 < ε) : ∃ y : ℝ → X, IsC1OnHalfLine y ∧
      MemLp (fun t ↦ derivWithin y (Ici 0) t - A t (y t)) q halfLineVol ∧
      eLpNorm (fun t ↦ derivWithin y (Ici 0) t - A t (y t)) q halfLineVol ≤ ENNReal.ofReal ε ∧
      ∀ M : ℝ, ∃ t ≥ 0, M < ‖derivWithin y (Ici 0) t - A t (y t)‖ := by
  obtain ⟨w, hw_cont, hw_mem, hw_unbdd⟩ := unbounded_lpq_function hq1 hq_top
  let c₀ : ℝ := ε / ((eLpNorm w q halfLineVol).toReal + 1)
  have hc₀_pos : 0 < c₀ :=
    div_pos hε (by linarith [ENNReal.toReal_nonneg (a := eLpNorm w q halfLineVol)])
  let w₁ : ℝ → ℝ := fun t ↦ c₀ * w t; have hw₁_cont : Continuous w₁ := continuous_const.mul hw_cont
  have hw₁_norm : eLpNorm w₁ q halfLineVol ≤ ENNReal.ofReal ε := by
    have hsmul : eLpNorm w₁ q halfLineVol = ENNReal.ofReal c₀ * eLpNorm w q halfLineVol := by
      change eLpNorm (c₀ • w) q halfLineVol = _
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc₀_pos.le]
    rw [hsmul, ← ENNReal.ofReal_toReal hw_mem.eLpNorm_lt_top.ne, ← ENNReal.ofReal_mul hc₀_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [c₀]; rw [div_mul_eq_mul_div,
      div_le_iff₀ (by linarith [ENNReal.toReal_nonneg (a := eLpNorm w q halfLineVol)])]
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm w q halfLineVol)]
  let ψ : ℝ → X := fun s ↦ evolFamily A 0 s (w₁ s • v₀)
  have hψ_cont : Continuous ψ :=
    (evolFamily_continuous_op_snd hA 0).clm_apply (hw₁_cont.smul continuous_const)
  let y : ℝ → X := fun t ↦ evolFamily A t 0 (∫ s in (0 : ℝ)..t, ψ s)
  have hy_deriv : ∀ t ≥ 0, HasDerivWithinAt y (A t (y t) + w₁ t • v₀) (Ici 0) t := by
    intro t ht
    refine (((evolFamily_hasDerivAt_fst hA ht 0).hasDerivWithinAt (s := Ici 0)).clm_apply
      ((intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable 0 t)
        (hψ_cont.stronglyMeasurableAtFilter volume (𝓝 t))
        hψ_cont.continuousAt).hasDerivWithinAt (s := Ici 0))).congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, ψ, evolFamily_comp_symm_apply hA t 0, y]
  have hy_diff : DifferentiableOn ℝ y (Ici 0) := fun t ht ↦ (hy_deriv t ht).differentiableWithinAt
  have hres_eq : EqOn (fun t ↦ derivWithin y (Ici 0) t - A t (y t)) (fun t ↦ w₁ t • v₀) (Ici 0) :=
    fun t ht ↦ by simp only [(hy_deriv t ht).derivWithin ((uniqueDiffOn_Ici 0) t ht),
      add_sub_cancel_left]
  have hy_c1 : IsC1OnHalfLine y := by
    rw [isC1OnHalfLine_iff]
    exact ⟨hy_diff, ((hA.clm_apply hy_diff.continuousOn).add
      (hw₁_cont.smul continuous_const).continuousOn).congr fun t ht ↦
        (hy_deriv t ht).derivWithin ((uniqueDiffOn_Ici 0) t ht)⟩
  have hae_res : (fun t ↦ derivWithin y (Ici 0) t - A t (y t)) =ᵐ[halfLineVol]
      fun t ↦ w₁ t • v₀ := ae_restrict_of_forall_mem measurableSet_Ici hres_eq
  have hnorm_smul_eq : eLpNorm (fun t ↦ w₁ t • v₀) q halfLineVol = eLpNorm w₁ q halfLineVol :=
    eLpNorm_congr_norm_ae (hw₁_cont.smul continuous_const).aestronglyMeasurable
      hw₁_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by rw [norm_smul, hv₀, mul_one])
  have hres_norm : eLpNorm (fun t ↦ derivWithin y (Ici 0) t - A t (y t)) q halfLineVol ≤
      ENNReal.ofReal ε := by rw [eLpNorm_congr_ae hae_res, hnorm_smul_eq]; exact hw₁_norm
  have hres_mem : MemLp (fun t ↦ derivWithin y (Ici 0) t - A t (y t)) q halfLineVol :=
    lt_of_le_of_lt hres_norm ENNReal.ofReal_lt_top
  refine ⟨y, hy_c1, hres_mem, hres_norm, fun M ↦ ?_⟩
  obtain ⟨t, ht, hwt⟩ := hw_unbdd (M / c₀); refine ⟨t, ht, ?_⟩
  have h1 := hres_eq ht; dsimp only at h1
  rw [h1, norm_smul, hv₀, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hc₀_pos]
  exact (div_lt_iff₀' hc₀_pos).mp hwt

end RemarkTwo

/-! ### 5. Remark 3: Improved HUS constants -/

section RemarkThree

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma husConstant_of_oneSided {A P : ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {p q : ℝ≥0∞} {D lam c : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hED : HasLinearExpDichotomyWith A P D lam) (hc0 : 0 ≤ c) (hc_lt : c < lam / D)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖)
    (h_bound : ∀ {y z : ℝ → X} {ε : ℝ}, DifferentiableOn ℝ y (Ici 0) →
      MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol →
      eLpNorm (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol ≤
        ENNReal.ofReal ε → 0 ≤ ε → MemLp z p halfLineVol →
      eLpNorm (totalIntOp A P f y z) p halfLineVol ≤
        ENNReal.ofReal (D * expKernelNorm lam (youngExp p q) * ε +
          (c * D / lam) * (eLpNorm z p halfLineVol).toReal))
    (h_lip : ∀ {y z₁ z₂ : ℝ → X}, DifferentiableOn ℝ y (Ici 0) →
      MemLp (fun s ↦ derivWithin y (Ici 0) s - A s (y s) - f s (y s)) q halfLineVol →
      MemLp z₁ p halfLineVol → MemLp z₂ p halfLineVol →
      eLpNorm (totalIntOp A P f y z₁ - totalIntOp A P f y z₂) p halfLineVol ≤
        ENNReal.ofReal ((c * D / lam) * (eLpNorm (z₁ - z₂) p halfLineVol).toReal)) :
    IsHUSConstantDiff A f p q ((D * expKernelNorm lam (youngExp p q)) / (1 - c * D / lam)) := by
  rcases (hasLinearExpDichotomyWith_iff.mp hED) with ⟨hD, hlam, _, _, _, _⟩
  have hβ_lt : c * D / lam < 1 := by rw [div_lt_one hlam]; exact (lt_div_iff₀ hD).mp hc_lt
  have hk_pos := expKernelNorm_pos hlam (one_le_youngExp hqp)
  have hα_pos : 0 < D * expKernelNorm lam (youngExp p q) := by positivity
  exact ⟨div_pos hα_pos (sub_pos.mpr hβ_lt), fun ε hε y hy hres_mem hres_norm ↦
    exists_semilinearSol_of_totalIntOp_bounds hq hqp hA hf_cont hED hc0 hf_lip hy hres_mem
      hε hα_pos (by positivity) hβ_lt hres_norm
      (fun z hz ↦ h_bound hy hres_mem hres_norm hε.le hz)
      (fun z₁ z₂ hz₁ hz₂ ↦ h_lip hy hres_mem hz₁ hz₂)⟩

/-- **Remark 3** (`\label{rem:HUSconst}`, exponential contraction): for `D, λ > 0` and
`0 ≤ c < λ / D`, `L = (D (λ r)^{-1/r}) / (1 - cD/λ)` is an $(L^p, L^q)$ HUS constant. -/
theorem contraction_husConstant {A : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {p q : ℝ≥0∞} {D lam c : ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p) (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hCon : HasExpContractionWith A D lam) (hc0 : 0 ≤ c) (hc_lt : c < lam / D)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖) :
    IsHUSConstantDiff A f p q ((D * expKernelNorm lam (youngExp p q)) / (1 - c * D / lam)) := by
  refine husConstant_of_oneSided hq hqp hA hf_cont hCon hc0 hc_lt hf_lip ?_ ?_
  · intro y z ε hy hres_mem hres_norm hε0 hz
    have heq : totalIntOp A (fun _ ↦ ContinuousLinearMap.id ℝ X) f y z =
        stableIntOp A (fun _ ↦ ContinuousLinearMap.id ℝ X) f y z := by ext t; simp [totalIntOp_def]
    rw [heq]; exact (memLp_and_eLpNorm_stableIntOp_le hq hqp hA hf_cont hCon hc0 hε0 hf_lip hy
      hres_mem hres_norm hz).2
  · intro y z₁ z₂ hy hres_mem hz₁ hz₂
    have heq : totalIntOp A (fun _ ↦ ContinuousLinearMap.id ℝ X) f y z₁ -
        totalIntOp A (fun _ ↦ ContinuousLinearMap.id ℝ X) f y z₂ =
        stableIntOp A (fun _ ↦ ContinuousLinearMap.id ℝ X) f y z₁ -
          stableIntOp A (fun _ ↦ ContinuousLinearMap.id ℝ X) f y z₂ := by
      ext t; simp [totalIntOp_def]
    rw [heq]; exact eLpNorm_stableIntOp_sub_le hq hqp hA hf_cont hCon hc0 hf_lip hy hres_mem hz₁ hz₂

/-- **Remark 3** (`\label{rem:HUSconst}`, exponential expansion): for `D, λ > 0` and
`0 ≤ c < λ / D`, `L = (D (λ r)^{-1/r}) / (1 - cD/λ)` is an $(L^p, L^q)$ HUS constant. -/
theorem expansion_husConstant {A : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {p q : ℝ≥0∞} {D lam c : ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p) (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hExp : HasExpExpansionWith A D lam) (hc0 : 0 ≤ c) (hc_lt : c < lam / D)
    (hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : X, ‖f t v₁ - f t v₂‖ ≤ c * ‖v₁ - v₂‖) :
    IsHUSConstantDiff A f p q ((D * expKernelNorm lam (youngExp p q)) / (1 - c * D / lam)) := by
  refine husConstant_of_oneSided hq hqp hA hf_cont hExp hc0 hc_lt hf_lip ?_ ?_
  · intro y z ε hy hres_mem hres_norm hε0 hz
    have heq : totalIntOp A (fun _ ↦ 0) f y z = unstableIntOp A (fun _ ↦ 0) f y z := by
      ext t; simp [totalIntOp_def]
    rw [heq]; exact (memLp_and_eLpNorm_unstableIntOp_le hq hqp hA hf_cont hExp hc0 hε0 hf_lip hy
      hres_mem hres_norm hz).2
  · intro y z₁ z₂ hy hres_mem hz₁ hz₂
    have heq : totalIntOp A (fun _ ↦ 0) f y z₁ - totalIntOp A (fun _ ↦ 0) f y z₂ =
        unstableIntOp A (fun _ ↦ 0) f y z₁ - unstableIntOp A (fun _ ↦ 0) f y z₂ := by
      ext t; simp [totalIntOp_def]
    exact heq ▸ eLpNorm_unstableIntOp_sub_le hq hqp hA hf_cont hExp hc0 hf_lip hy hres_mem hz₁ hz₂

/-- **Remark 3** (`\label{rem:HUSconst}`, linear exponential contraction):
`L = D (λ r)^{-1/r}` is an $(L^p, L^q)$ HUS constant for `x' = A(t)x`. -/
theorem linear_contraction_husConstant {A : ℝ → X →L[ℝ] X} {p q : ℝ≥0∞} {D lam : ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p) (hA : ContinuousOn A (Ici 0))
    (hCon : HasExpContractionWith A D lam) :
    IsHUSConstantDiff A (fun _ _ ↦ 0) p q (D * expKernelNorm lam (youngExp p q)) := by
  rcases (hasExpContractionWith_iff.mp hCon) with ⟨hD, hlam, _⟩
  simpa using contraction_husConstant (f := fun _ _ ↦ (0 : X)) (c := 0) hq hqp hA
    continuousOn_const hCon le_rfl (div_pos hlam hD) (fun _ _ _ _ ↦ by simp)

/-- **Remark 3** (`\label{rem:HUSconst}`, linear exponential expansion):
`L = D (λ r)^{-1/r}` is an $(L^p, L^q)$ HUS constant for `x' = A(t)x`. -/
theorem linear_expansion_husConstant {A : ℝ → X →L[ℝ] X} {p q : ℝ≥0∞} {D lam : ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p) (hA : ContinuousOn A (Ici 0))
    (hExp : HasExpExpansionWith A D lam) :
    IsHUSConstantDiff A (fun _ _ ↦ 0) p q (D * expKernelNorm lam (youngExp p q)) := by
  rcases (hasExpExpansionWith_iff.mp hExp) with ⟨hD, hlam, _⟩
  simpa using expansion_husConstant (f := fun _ _ ↦ (0 : X)) (c := 0) hq hqp hA
    continuousOn_const hExp le_rfl (div_pos hlam hD) (fun _ _ _ _ ↦ by simp)

end RemarkThree

/-! ### 6. Remark 4: Uniqueness under exponential expansion -/

section RemarkFour

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Remark 4**: if `x' = A(t)x` admits an exponential expansion on `[0, ∞)` and
`1 ≤ q ≤ p ≤ ∞`, any two solutions `x₁, x₂` with `x₁ - y, x₂ - y ∈ L^p([0, ∞), X)` agree. -/
theorem uniqueness_of_expExpansion_solution {A : ℝ → X →L[ℝ] X} {p q : ℝ≥0∞} {D lam : ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p) (hA : ContinuousOn A (Ici 0))
    (hExp : HasExpExpansionWith A D lam) {y x₁ x₂ : ℝ → X}
    (hx₁ : IsLinearSol A x₁) (hx₂ : IsLinearSol A x₂)
    (hx₁_mem : MemLp (x₁ - y) p halfLineVol) (hx₂_mem : MemLp (x₂ - y) p halfLineVol) :
    ∀ t ≥ 0, x₁ t = x₂ t := by
  rcases (hasExpExpansionWith_iff.mp hExp) with ⟨hD, hlam, hbwd⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (hq.trans hqp)).ne'
  let z : ℝ → X := x₁ - x₂; have hz_sol : IsLinearSol A z := hx₁.sub hx₂
  have hz_mem : MemLp z p halfLineVol :=
    (by ext t; dsimp [z]; simp : z = (x₁ - y) - (x₂ - y)) ▸ hx₁_mem.sub hx₂_mem
  have hz0 : z 0 = 0 := by
    by_contra hne; have hz0_pos : 0 < ‖z 0‖ := norm_pos_iff.mpr hne
    let M : ℝ := (eLpNorm z p halfLineVol).toReal + 1
    have hM_pos : 0 < M := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
    let T : ℝ := max 0 (Real.log (M * D / ‖z 0‖) / lam)
    have hT0 : 0 ≤ T := le_max_left _ _; have hlow : ∀ t ≥ T, M ≤ ‖z t‖ := by
      intro t ht; have ht0 : 0 ≤ t := hT0.trans ht
      have hnorm0 : ‖z 0‖ ≤ D * Real.exp (-lam * t) * ‖z t‖ := by
        calc ‖z 0‖ = ‖evolFamily A 0 t (z t)‖ := congrArg norm (hz_sol.eq_evolFamily hA le_rfl ht0)
          _ ≤ ‖evolFamily A 0 t‖ * ‖z t‖ := (evolFamily A 0 t).le_opNorm (z t)
          _ ≤ (D * Real.exp (-lam * (t - 0))) * ‖z t‖ :=
              mul_le_mul_of_nonneg_right (hbwd 0 le_rfl t ht0 ht0) (norm_nonneg _)
          _ = D * Real.exp (-lam * t) * ‖z t‖ := by ring_nf
      have hlog : Real.log (M * D / ‖z 0‖) ≤ lam * t :=
        ((div_le_iff₀ hlam).mp ((le_max_right _ _).trans ht)).trans_eq (mul_comm t lam)
      have hexp_ge : M * D / ‖z 0‖ ≤ Real.exp (lam * t) :=
        (Real.exp_log (div_pos (mul_pos hM_pos hD) hz0_pos)).symm.trans_le
          (Real.exp_le_exp.mpr hlog)
      have hmul1 : D * M ≤ Real.exp (lam * t) * ‖z 0‖ := by
        rw [mul_comm D M]; exact (div_le_iff₀ hz0_pos).mp hexp_ge
      have hmul2 : Real.exp (lam * t) * ‖z 0‖ ≤ D * ‖z t‖ :=
        (mul_le_mul_of_nonneg_left hnorm0 (Real.exp_pos _).le).trans_eq <| by
          calc Real.exp (lam * t) * (D * Real.exp (-lam * t) * ‖z t‖)
              = D * (Real.exp (lam * t) * Real.exp (-lam * t)) * ‖z t‖ := by ring
            _ = D * ‖z t‖ := by rw [← Real.exp_add]; simp
      exact (mul_le_mul_iff_of_pos_left hD).mp (hmul1.trans hmul2)
    let μ₀ : Measure ℝ := volume.restrict (Ioc T (T + 1))
    have hμ₀_univ : μ₀ univ = 1 := by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num
    have hμ₀_ne : μ₀ ≠ 0 := fun h0 ↦ by simp [h0] at hμ₀_univ
    have hae_M : ∀ᵐ t ∂μ₀, ‖(fun _ : ℝ ↦ M) t‖ ≤ ‖z t‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg hM_pos.le]; exact hlow t ht.1.le
    have hcontr : ENNReal.ofReal M ≤ eLpNorm z p halfLineVol := by
      calc ENNReal.ofReal M = eLpNorm (fun _ : ℝ ↦ M) p μ₀ := by
              rw [eLpNorm_const M hp0 hμ₀_ne, hμ₀_univ, ENNReal.one_rpow, mul_one,
                Real.eNorm_eq_ofReal hM_pos.le]
        _ ≤ eLpNorm z p μ₀ := eLpNorm_mono_ae aestronglyMeasurable_const hae_M
        _ ≤ eLpNorm z p halfLineVol := eLpNorm_mono_measure z
              (Measure.restrict_mono (fun _ (hs : _ ∈ Ioc T (T + 1)) ↦ hT0.trans hs.1.le) le_rfl)
    exact not_lt_of_ge hcontr
      (by rw [← ENNReal.ofReal_toReal hz_mem.eLpNorm_lt_top.ne]
          exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr (by linarith))
  intro t ht
  exact sub_eq_zero.mp ((hz_sol.eq_evolFamily hA ht le_rfl).trans (by rw [hz0, map_zero]))

/-- **Remark 4** (existence and uniqueness on `[0, ∞)`): under an exponential expansion with
`D, λ > 0` and `1 ≤ q ≤ p ≤ ∞`, for `ε > 0` and $C^1$ `y` with `‖y' - A y‖_{L^q} ≤ ε`, there
exists a unique solution `x` of `x' = A(t)x` with `x - y ∈ L^p([0, ∞), X)`. -/
theorem existsUnique_expExpansion_solution {A : ℝ → X →L[ℝ] X} {p q : ℝ≥0∞} {D lam ε : ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p) (hA : ContinuousOn A (Ici 0))
    (hExp : HasExpExpansionWith A D lam) (hε : 0 < ε) {y : ℝ → X} (hy : IsC1OnHalfLine y)
    (hres_mem : MemLp (fun t ↦ derivWithin y (Ici 0) t - A t (y t)) q halfLineVol)
    (hres_norm : eLpNorm (fun t ↦ derivWithin y (Ici 0) t - A t (y t)) q halfLineVol ≤
      ENNReal.ofReal ε) :
    (∃ x : ℝ → X, IsLinearSol A x ∧ MemLp (x - y) p halfLineVol ∧
      eLpNorm (x - y) p halfLineVol ≤ ENNReal.ofReal (D * expKernelNorm lam (youngExp p q) * ε)) ∧
    (∀ x₁ x₂ : ℝ → X, IsLinearSol A x₁ → IsLinearSol A x₂ →
      MemLp (x₁ - y) p halfLineVol → MemLp (x₂ - y) p halfLineVol →
      ∀ t ≥ 0, x₁ t = x₂ t) := by
  obtain ⟨x, hx_sol, hx_mem, hx_le⟩ :=
    (linear_expansion_husConstant hq hqp hA hExp).toIsHUSConstant.2 ε hε y hy
      (by simpa using hres_mem) (by simpa using hres_norm)
  exact ⟨⟨x, isSemilinearSol_zero_iff.mp hx_sol, hx_mem, hx_le⟩, fun x₁ x₂ hx₁ hx₂ hm₁ hm₂ ↦
    uniqueness_of_expExpansion_solution hq hqp hA hExp hx₁ hx₂ hm₁ hm₂⟩

end RemarkFour

end Papers.arxiv_2409_14108
