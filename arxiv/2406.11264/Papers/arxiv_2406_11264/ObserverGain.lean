module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu,
   "Input-to-State Stabilization of 1-D Parabolic PDEs under Output Feedback Control",
   arXiv:2406.11264, https://arxiv.org/abs/2406.11264. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_11264.KernelObserver

import PaperLib.Analysis.IntegralEquation.Volterra.Bounds
import PaperLib.Analysis.IntegralEquation.Volterra.Defs
import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
import PaperLib.Analysis.PDE.NonlinearGoursat.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Observer Gains `p₀` and `p(x)`

Defines admissibility of the scalar observer gain `p₀` (`IsAdmissibleObserverP0`), the
second-kind Volterra integral equation satisfied by the distributed observer gain `p(x)`
(`IsObserverGainSol`), and constructs the unique `C¹` observer gain `observerGainP` on `[0, 1]`
(and on `kernelTriangle`) via the Volterra Neumann series.

## Main declarations

* `IsAdmissibleObserverP0`: admissibility predicate `kernelM c₀ (0, 0) - q < p₀` with
  `isAdmissibleObserverP0_def`, `isAdmissibleObserverP0_iff`, `isAdmissibleObserverP0_iff_half`,
  and `IsAdmissibleObserverP0.robin_param_pos`.
* `IsObserverGainSol`: solution predicate for the observer gain Volterra equation on `[0, 1]`
  with `isObserverGainSol_def` and `isObserverGainSol_iff`.
* `observerGainP`: canonical observer gain defined via `MeasureTheory.volterraNeumannSolution`,
  with existence (`observerGainP_isObserverGainSol`), uniqueness (`observerGainP_unique`),
  continuity (`continuousOn_observerGainP`), `C¹` regularity on `[0, 1]` and `kernelTriangle`
  (`contDiffOn_observerGainP`, `contDiffOn_observerGainP_triangle`), and bundled statement
  `lemma_4_2_observerGainP`.

## Source correspondence

* `ISS_Dirichlet_arxiv_0617.tex` (`arXiv:2406.11264`, §4 `(23)`,
  `(24)`, Lemma `kernelpx proposition`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Interval

namespace Papers.arxiv_2406_11264

/-! ### 1. Admissible Scalar Observer Gain `p₀` -/

/-- Admissibility condition for the scalar observer gain `p₀`: `m(0, 0) - q < p₀`. -/
def IsAdmissibleObserverP0 (c₀ q p₀ : ℝ) : Prop :=
  kernelM c₀ (0, 0) - q < p₀

theorem isAdmissibleObserverP0_def (c₀ q p₀ : ℝ) :
    IsAdmissibleObserverP0 c₀ q p₀ = (kernelM c₀ (0, 0) - q < p₀) := by rfl

@[simp]
theorem isAdmissibleObserverP0_iff {c₀ q p₀ : ℝ} :
    IsAdmissibleObserverP0 c₀ q p₀ ↔ kernelM c₀ (0, 0) - q < p₀ := by rfl

theorem isAdmissibleObserverP0_iff_half {c₀ q p₀ : ℝ} :
    IsAdmissibleObserverP0 c₀ q p₀ ↔ c₀ / 2 - q < p₀ := by
  rw [isAdmissibleObserverP0_iff, kernelM_zero_zero]

/-- Positivity of the target Robin boundary parameter `b = q + p₀ - m(0, 0)` under
`IsAdmissibleObserverP0`. -/
theorem IsAdmissibleObserverP0.robin_param_pos {c₀ q p₀ : ℝ}
    (h : IsAdmissibleObserverP0 c₀ q p₀) :
    0 < q + p₀ - kernelM c₀ (0, 0) := by
  rw [isAdmissibleObserverP0_iff] at h
  linarith

/-! ### 2. Observer Gain Integral Equation and Volterra Construction -/

/-- Solution predicate for the observer gain Volterra integral equation on `[0, 1]`. -/
def IsObserverGainSol (c₀ q p₀ : ℝ) (p : ℝ → ℝ) : Prop :=
  ContinuousOn p (Icc (0 : ℝ) 1) ∧
    ∀ x ∈ Icc (0 : ℝ) 1,
      p x = -triPartialSnd (kernelM c₀) (x, 0) + (q + p₀) * kernelM c₀ (x, 0) +
        ∫ z in (0 : ℝ)..x, kernelM c₀ (x, z) * p z

theorem isObserverGainSol_def (c₀ q p₀ : ℝ) (p : ℝ → ℝ) :
    IsObserverGainSol c₀ q p₀ p =
      (ContinuousOn p (Icc (0 : ℝ) 1) ∧
        ∀ x ∈ Icc (0 : ℝ) 1,
          p x = -triPartialSnd (kernelM c₀) (x, 0) + (q + p₀) * kernelM c₀ (x, 0) +
            ∫ z in (0 : ℝ)..x, kernelM c₀ (x, z) * p z) := by rfl

@[simp]
theorem isObserverGainSol_iff {c₀ q p₀ : ℝ} {p : ℝ → ℝ} :
    IsObserverGainSol c₀ q p₀ p ↔
      ContinuousOn p (Icc (0 : ℝ) 1) ∧
        ∀ x ∈ Icc (0 : ℝ) 1,
          p x = -triPartialSnd (kernelM c₀) (x, 0) + (q + p₀) * kernelM c₀ (x, 0) +
            ∫ z in (0 : ℝ)..x, kernelM c₀ (x, z) * p z := by rfl

private def obsKernelOp (c₀ : ℝ) : ℝ → ℝ → ℝ →L[ℝ] ℝ :=
  fun x z ↦ kernelM c₀ (x, z) • ContinuousLinearMap.id ℝ ℝ

private def obsForcing (c₀ q p₀ : ℝ) : ℝ → ℝ :=
  fun x ↦ -partialSnd (kernelM c₀) (x, 0) + (q + p₀) * kernelM c₀ (x, 0)

private lemma continuousOn_obsKernelOp (c₀ : ℝ) :
    ContinuousOn (obsKernelOp c₀).uncurry (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hcont : Continuous (obsKernelOp c₀).uncurry :=
    ((contDiff_kernelM c₀).continuous).smul continuous_const
  exact hcont.continuousOn

private lemma contDiff_obsForcing (c₀ q p₀ : ℝ) :
    ContDiff ℝ 1 (obsForcing c₀ q p₀) := by
  have hM2 : ContDiff ℝ 2 (kernelM c₀) := (contDiff_kernelM c₀).of_le (by simp)
  have hS : ContDiff ℝ 1 (partialSnd (kernelM c₀)) := contDiff_partialSnd (n := 1) hM2
  have hM1 : ContDiff ℝ 1 (kernelM c₀) := (contDiff_kernelM c₀).of_le (by simp)
  have hslice : ContDiff ℝ 1 (fun x : ℝ ↦ (x, (0 : ℝ))) := contDiff_id.prodMk contDiff_const
  exact (hS.comp hslice).neg.add (contDiff_const.mul (hM1.comp hslice))

private lemma continuousOn_obsForcing (c₀ q p₀ : ℝ) :
    ContinuousOn (obsForcing c₀ q p₀) (Icc (0 : ℝ) 1) :=
  (contDiff_obsForcing c₀ q p₀).continuous.continuousOn

private lemma obsForcing_eq_tri (c₀ q p₀ : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    obsForcing c₀ q p₀ x =
      -triPartialSnd (kernelM c₀) (x, 0) + (q + p₀) * kernelM c₀ (x, 0) := by
  have hM2 : ContDiff ℝ 2 (kernelM c₀) := (contDiff_kernelM c₀).of_le (by simp)
  have hx0 : (x, (0 : ℝ)) ∈ kernelTriangle := by simp [hx.1, hx.2]
  simp only [obsForcing, triPartialSnd_eq_of_contDiff hM2 hx0]

private lemma volterraOp_obsKernelOp_apply (c₀ : ℝ) (p : ℝ → ℝ) (x : ℝ) :
    volterraOp (obsKernelOp c₀) 0 p x = ∫ z in (0 : ℝ)..x, kernelM c₀ (x, z) * p z := by
  rw [volterraOp_apply]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  simp [obsKernelOp, smul_eq_mul]

private lemma isObserverGainSol_iff_volterra (c₀ q p₀ : ℝ) (p : ℝ → ℝ) :
    IsObserverGainSol c₀ q p₀ p ↔
      IsVolterraSecondKindSolutionOn (obsKernelOp c₀) 0 1 (obsForcing c₀ q p₀) p := by
  rw [isObserverGainSol_iff, isVolterraSecondKindSolutionOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ ?_
  rw [volterraOp_obsKernelOp_apply, obsForcing_eq_tri c₀ q p₀ hx, sub_eq_iff_eq_add, add_comm]

/-- Canonical continuous observer gain `p(x)` solving the second-kind Volterra integral equation
on `[0, 1]`, defined via the Volterra Neumann series. -/
def observerGainP (c₀ q p₀ : ℝ) (x : ℝ) : ℝ :=
  volterraNeumannSolution (obsKernelOp c₀) 0 (obsForcing c₀ q p₀) x

/-- Existence: `observerGainP c₀ q p₀` satisfies `IsObserverGainSol c₀ q p₀`. -/
theorem observerGainP_isObserverGainSol (c₀ q p₀ : ℝ) :
    IsObserverGainSol c₀ q p₀ (observerGainP c₀ q p₀) := by
  rw [isObserverGainSol_iff_volterra]
  exact isVolterraSecondKindSolutionOn_volterraNeumannSolution zero_le_one
    (continuousOn_obsKernelOp c₀) (continuousOn_obsForcing c₀ q p₀)

/-- Uniqueness: any continuous solution `p` of the observer gain integral equation agrees with
`observerGainP c₀ q p₀` on `[0, 1]`. -/
theorem observerGainP_unique {c₀ q p₀ : ℝ} {p : ℝ → ℝ}
    (hp : IsObserverGainSol c₀ q p₀ p) :
    EqOn p (observerGainP c₀ q p₀) (Icc (0 : ℝ) 1) := by
  have h1 := (isObserverGainSol_iff_volterra c₀ q p₀ p).1 hp
  have h2 := (isObserverGainSol_iff_volterra c₀ q p₀ (observerGainP c₀ q p₀)).1
    (observerGainP_isObserverGainSol c₀ q p₀)
  exact h1.eqOn (continuousOn_obsKernelOp c₀) h2

/-- Integral equation identity satisfied by `observerGainP c₀ q p₀` on `[0, 1]`. -/
theorem observerGainP_eq {c₀ q p₀ : ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    observerGainP c₀ q p₀ x =
      -triPartialSnd (kernelM c₀) (x, 0) + (q + p₀) * kernelM c₀ (x, 0) +
        ∫ z in (0 : ℝ)..x, kernelM c₀ (x, z) * observerGainP c₀ q p₀ z :=
  (observerGainP_isObserverGainSol c₀ q p₀).2 x hx

/-- Continuity of `observerGainP c₀ q p₀` on `[0, 1]`. -/
theorem continuousOn_observerGainP (c₀ q p₀ : ℝ) :
    ContinuousOn (observerGainP c₀ q p₀) (Icc (0 : ℝ) 1) :=
  (observerGainP_isObserverGainSol c₀ q p₀).1

/-! ### 3. `C¹` Regularity on `[0, 1]` and `kernelTriangle` -/

/-- `C¹` regularity of `observerGainP c₀ q p₀` on `[0, 1]`. -/
theorem contDiffOn_observerGainP (c₀ q p₀ : ℝ) :
    ContDiffOn ℝ 1 (observerGainP c₀ q p₀) (Icc (0 : ℝ) 1) := by
  let p := observerGainP c₀ q p₀
  let pExt : ℝ → ℝ := fun z ↦ p (max 0 (min 1 z))
  have hpExt_cont : Continuous pExt :=
    (continuousOn_observerGainP c₀ q p₀).comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) fun z ↦
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hpExt_eq : ∀ z ∈ Icc (0 : ℝ) 1, pExt z = p z := fun z hz ↦ by
    simp [pExt, min_eq_right hz.2, max_eq_right hz.1]
  let F : ℝ × ℝ → ℝ := fun q ↦ ∫ z in (0 : ℝ)..q.2, kernelM c₀ (q.1, z) * pExt z
  let P : ℝ × ℝ → ℝ := fun q ↦ ∫ z in (0 : ℝ)..q.2, partialFst (kernelM c₀) (q.1, z) * pExt z
  let Q : ℝ × ℝ → ℝ := fun q ↦ kernelM c₀ (q.1, q.2) * pExt q.2
  have hM2 : ContDiff ℝ 2 (kernelM c₀) := (contDiff_kernelM c₀).of_le (by simp)
  have hM_cont : Continuous (kernelM c₀) := (contDiff_kernelM c₀).continuous
  have hPF_cont : Continuous (partialFst (kernelM c₀)) :=
    (contDiff_partialFst (n := 1) hM2).continuous
  have hP_cont : Continuous P := by
    let G : (ℝ × ℝ) → ℝ → ℝ := fun q z ↦ partialFst (kernelM c₀) (q.1, z) * pExt z
    have hGc : Continuous G.uncurry :=
      (hPF_cont.comp (continuous_fst.fst.prodMk continuous_snd)).mul
        (hpExt_cont.comp continuous_snd)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hGc continuous_snd
  have hQ_cont : Continuous Q :=
    hM_cont.mul (hpExt_cont.comp continuous_snd)
  have hF_fst : ∀ q ∈ (univ : Set (ℝ × ℝ)), HasDerivAt (fun x ↦ F (x, q.2)) (P q) q.1 := by
    rintro ⟨x₀, u₀⟩ _
    have hK_comp : IsCompact (Metric.closedBall x₀ 1 ×ˢ uIcc (0 : ℝ) u₀) :=
      (isCompact_closedBall x₀ 1).prod isCompact_uIcc
    have hG'_cont : Continuous (fun q : ℝ × ℝ ↦ partialFst (kernelM c₀) q * pExt q.2) :=
      hPF_cont.mul (hpExt_cont.comp continuous_snd)
    obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hG'_cont.continuousOn
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (F := fun x z ↦ kernelM c₀ (x, z) * pExt z)
      (F' := fun x z ↦ partialFst (kernelM c₀) (x, z) * pExt z)
      (bound := fun _ ↦ C) (Metric.closedBall_mem_nhds x₀ zero_lt_one) ?_ ?_ ?_ ?_
      intervalIntegrable_const ?_).2
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      exact ((hM_cont.comp (continuous_const.prodMk continuous_id)).mul
        hpExt_cont).aestronglyMeasurable
    · exact ((hM_cont.comp (continuous_const.prodMk continuous_id)).mul
        hpExt_cont).intervalIntegrable _ _
    · exact ((hPF_cont.comp (continuous_const.prodMk continuous_id)).mul
        hpExt_cont).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z hz x hx ↦
        hC (x, z) ⟨hx, Set.uIoc_subset_uIcc hz⟩
    · refine Filter.Eventually.of_forall fun z _ x _ ↦ ?_
      have hd : DifferentiableAt ℝ (kernelM c₀) (x, z) := hM2.differentiable (by simp) (x, z)
      have hfst : HasDerivAt (fun t ↦ kernelM c₀ (t, z)) (partialFst (kernelM c₀) (x, z)) x := by
        rw [hd.hasFDerivAt.partialFst_eq]
        exact hd.hasFDerivAt.hasDerivAt_fst
      exact hfst.mul_const (pExt z)
  have hF_snd : ∀ q ∈ (univ : Set (ℝ × ℝ)), HasDerivAt (fun u ↦ F (q.1, u)) (Q q) q.2 := by
    rintro ⟨x₀, u₀⟩ _
    have hslice : Continuous fun z ↦ kernelM c₀ (x₀, z) * pExt z :=
      (hM_cont.comp (continuous_const.prodMk continuous_id)).mul hpExt_cont
    exact intervalIntegral.integral_hasDerivAt_right (hslice.intervalIntegrable _ _)
      (hslice.stronglyMeasurableAtFilter _ _) hslice.continuousAt
  have hF_cd : ContDiffOn ℝ 1 F univ := by
    have hP0 : ContDiffOn ℝ (0 : ℕ) P univ := by
      rw [Nat.cast_zero]
      exact ((contDiff_zero (𝕜 := ℝ)).2 hP_cont).contDiffOn
    have hQ0 : ContDiffOn ℝ (0 : ℕ) Q univ := by
      rw [Nat.cast_zero]
      exact ((contDiff_zero (𝕜 := ℝ)).2 hQ_cont).contDiffOn
    have h := TauCeti.PDE.contDiffOn_succ_of_hasDerivAt_slices_banach isOpen_univ
      hP0 hQ0 hF_fst hF_snd
    rwa [Nat.cast_zero, zero_add] at h
  have hdiag : ContDiffOn ℝ 1 (fun x : ℝ ↦ F (x, x)) (Icc (0 : ℝ) 1) :=
    (hF_cd.comp (contDiff_id.prodMk contDiff_id).contDiffOn fun _ _ ↦ mem_univ _).mono
      (subset_univ _)
  have hsum : ContDiffOn ℝ 1 (fun x : ℝ ↦ obsForcing c₀ q p₀ x + F (x, x)) (Icc (0 : ℝ) 1) :=
    ((contDiff_obsForcing c₀ q p₀).contDiffOn.mono (subset_univ _)).add hdiag
  refine hsum.congr fun x hx ↦ ?_
  have hF_eq : F (x, x) = ∫ z in (0 : ℝ)..x, kernelM c₀ (x, z) * p z := by
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    have hz_Icc : z ∈ Icc (0 : ℝ) 1 := (uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2) hz
    rw [hpExt_eq z hz_Icc]
  rw [observerGainP_eq hx, ← obsForcing_eq_tri c₀ q p₀ hx, hF_eq]

/-- `C¹` regularity of `(x, z) ↦ observerGainP c₀ q p₀ x` on `kernelTriangle`. -/
theorem contDiffOn_observerGainP_triangle (c₀ q p₀ : ℝ) :
    ContDiffOn ℝ 1 (fun pt : ℝ × ℝ ↦ observerGainP c₀ q p₀ pt.1) kernelTriangle := by
  refine (contDiffOn_observerGainP c₀ q p₀).comp contDiff_fst.contDiffOn fun pt hpt ↦ ?_
  rw [mem_kernelTriangle_iff] at hpt
  exact ⟨hpt.1.trans hpt.2.1, hpt.2.2⟩

/-- Bundled statement of existence, uniqueness, and `C¹` regularity for `observerGainP`. -/
theorem lemma_4_2_observerGainP (c₀ q p₀ : ℝ) :
    IsObserverGainSol c₀ q p₀ (observerGainP c₀ q p₀) ∧
      (∀ p : ℝ → ℝ, IsObserverGainSol c₀ q p₀ p →
        EqOn p (observerGainP c₀ q p₀) (Icc (0 : ℝ) 1)) ∧
      ContDiffOn ℝ 1 (observerGainP c₀ q p₀) (Icc (0 : ℝ) 1) ∧
      ContDiffOn ℝ 1 (fun pt : ℝ × ℝ ↦ observerGainP c₀ q p₀ pt.1) kernelTriangle :=
  ⟨observerGainP_isObserverGainSol c₀ q p₀,
    fun _ hp ↦ observerGainP_unique hp,
    contDiffOn_observerGainP c₀ q p₀,
    contDiffOn_observerGainP_triangle c₀ q p₀⟩

end Papers.arxiv_2406_11264
