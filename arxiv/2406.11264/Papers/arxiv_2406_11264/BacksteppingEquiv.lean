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

public import PaperLib.Analysis.ODE.ControlBarrier
public import Papers.arxiv_2406_11264.KernelResolvent
public import Papers.arxiv_2406_11264.ObserverGain
public import Papers.arxiv_2406_11264.ParabolicMaxPrinciple
public import Papers.arxiv_2406_11264.VolterraCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Backstepping Equivalences, State Feedback ISS, and Estimation Error ISS

Proves the forward/inverse backstepping PDE equivalences and `L^∞` ISS estimates for the plant,
state estimation error, and observer systems:

* **Lemma 3.2** (`lemma_3_2_plant_equiv_target`): equivalence between plant `(1)` under state
  feedback `(12)` and target `(8)` via `kernelK` and `kernelL`.
* **Theorem 3.4** (`theorem_3_4_state_feedback_iss`, `theorem_3_4_state_feedback_iss_classKL`):
  `L^∞` ISS of the closed-loop plant `(1)` under state feedback `(12)`.
* **Lemma 4.3** (`lemma_4_3_error_equiv_target`): equivalence between estimation error `(26)` and
  error target `(28)` via `kernelM`, `kernelN`, and `observerGainP`.
* **Theorem 4.4** (`theorem_4_4_error_iss`, `abs_error_zero_le_of_isErrorSol`,
  `theorem_4_4_error_iss_classKL`): `L^∞` ISS and boundary-trace bound for error system `(26)`.
* **Lemma 5.1** (`lemma_5_1_observer_equiv_target`): equivalence between observer `(21)` under
  output feedback `(33)` and observer target `(35)`.

## Main declarations

* `continuousOn_volterraBwd01`: continuity of the spatial inverse Volterra operator on `[0, 1]`.
* `lemma_3_2_plant_to_target`, `lemma_3_2_target_to_plant`, `lemma_3_2_plant_equiv_target`.
* `stateFeedbackISSConst`, `theorem_3_4_state_feedback_iss`,
  `theorem_3_4_state_feedback_iss_classKL`.
* `partialSnd_kernelN_observerGainP_eq`, `lemma_4_3_error_to_target`, `lemma_4_3_target_to_error`,
  `lemma_4_3_error_equiv_target`.
* `errorISSConst`, `theorem_4_4_error_iss`, `abs_error_zero_le_of_isErrorSol`,
  `theorem_4_4_error_iss_classKL`.
* `lemma_5_1_observer_to_target`, `lemma_5_1_target_to_observer`,
  `lemma_5_1_observer_equiv_target`.

## Source correspondence

* `ISS_Dirichlet_arxiv_0617.tex` (`arXiv:2406.11264`, §3 Lemma
  `lem.1'`, Theorem `original main result`, §4 Lemma `lem.2'`, Theorem `error main result`, §5
  Lemma `observer inverse transfer`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2406_11264

/-! ### 1. Spatial Inverse Volterra Continuity and Kernel Boundary Helpers -/

/-- Continuity of the spatial inverse Volterra transform `volterraBwd01 L w₀` on `[0, 1]`. -/
theorem continuousOn_volterraBwd01 {L : ℝ × ℝ → ℝ} {w₀ : ℝ → ℝ}
    (hL : ContinuousOn L kernelTriangle) (hw₀ : ContinuousOn w₀ (Icc (0 : ℝ) 1)) :
    ContinuousOn (volterraBwd01 L w₀) (Icc (0 : ℝ) 1) := by
  have hw : ContinuousOn (fun p : ℝ × ℝ ↦ w₀ p.1) (qtClosed 0) :=
    hw₀.comp continuousOn_fst fun p hp ↦ (mem_qtClosed_iff.1 hp).1
  have hcont := (continuousOn_volterraBwd hL hw).comp
    (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
    mem_qtClosed_iff.2 ⟨hx, ⟨le_rfl, le_rfl⟩⟩
  exact hcont.congr fun x _ ↦ by
    dsimp only [Function.comp_def, id_eq]; rw [volterraBwd_apply, volterraBwd01_apply]

private theorem kernelK_pde_diff {c₀ q : ℝ} {x z : ℝ} (hp : (x, z) ∈ kernelTriangle) :
    partialSnd (partialSnd (kernelK c₀ q)) (x, z) -
      partialFst (partialFst (kernelK c₀ q)) (x, z) + c₀ * kernelK c₀ q (x, z) = 0 := by
  have hCD : ContDiff ℝ 2 (kernelK c₀ q) := (contDiff_kernelK c₀ q).of_le (by simp)
  have hsol := (isKernelKTypeSolOn_iff.1 (kernelK_isKernelKTypeSolOn c₀ q)).2.1 (x, z) hp
  rw [triPartialFst_triPartialFst_eq_of_contDiff hCD hp,
    triPartialSnd_triPartialSnd_eq_of_contDiff hCD hp] at hsol
  linarith

private theorem kernelK_diag_sum {c₀ q x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    partialFst (kernelK c₀ q) (x, x) + partialSnd (kernelK c₀ q) (x, x) = -(c₀ / 2) := by
  have hCD : ContDiff ℝ 2 (kernelK c₀ q) := (contDiff_kernelK c₀ q).of_le (by simp)
  have hxx : (x, x) ∈ kernelTriangle := mem_kernelTriangle_iff.2 ⟨hx.1, le_rfl, hx.2⟩
  have hsol := (isKernelKTypeSolOn_iff.1 (kernelK_isKernelKTypeSolOn c₀ q)).2.2.1 x hx
  rwa [triPartialFst_eq_of_contDiff hCD hxx, triPartialSnd_eq_of_contDiff hCD hxx] at hsol

private theorem kernelK_robin_zero {c₀ q x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    partialSnd (kernelK c₀ q) (x, 0) = q * kernelK c₀ q (x, 0) := by
  have hCD : ContDiff ℝ 2 (kernelK c₀ q) := (contDiff_kernelK c₀ q).of_le (by simp)
  have hx0 : (x, 0) ∈ kernelTriangle := mem_kernelTriangle_iff.2 ⟨le_rfl, hx.1, hx.2⟩
  have hsol := (isKernelKTypeSolOn_iff.1 (kernelK_isKernelKTypeSolOn c₀ q)).2.2.2.1 x hx
  rwa [triPartialSnd_eq_of_contDiff hCD hx0] at hsol

private theorem kernelK_zero_zero (c₀ q : ℝ) : kernelK c₀ q (0, 0) = 0 :=
  (isKernelKTypeSolOn_iff.1 (kernelK_isKernelKTypeSolOn c₀ q)).2.2.2.2

private theorem kernelL_pde_diff {c₀ q : ℝ} {x z : ℝ} (hp : (x, z) ∈ kernelTriangle) :
    partialSnd (partialSnd (kernelL c₀ q)) (x, z) -
      partialFst (partialFst (kernelL c₀ q)) (x, z) + (-c₀) * kernelL c₀ q (x, z) = 0 := by
  have hCD : ContDiff ℝ 2 (kernelL c₀ q) := (contDiff_kernelL c₀ q).of_le (by simp)
  have hsol := (isKernelKTypeSolOn_iff.1 (kernelL_isKernelKTypeSolOn c₀ q)).2.1 (x, z) hp
  rw [triPartialFst_triPartialFst_eq_of_contDiff hCD hp,
    triPartialSnd_triPartialSnd_eq_of_contDiff hCD hp] at hsol
  linarith

private theorem kernelL_diag_sum {c₀ q x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    partialFst (kernelL c₀ q) (x, x) + partialSnd (kernelL c₀ q) (x, x) = -(c₀ / 2) := by
  have hCD : ContDiff ℝ 2 (kernelL c₀ q) := (contDiff_kernelL c₀ q).of_le (by simp)
  have hxx : (x, x) ∈ kernelTriangle := mem_kernelTriangle_iff.2 ⟨hx.1, le_rfl, hx.2⟩
  have hsol := (isKernelKTypeSolOn_iff.1 (kernelL_isKernelKTypeSolOn c₀ q)).2.2.1 x hx
  rwa [triPartialFst_eq_of_contDiff hCD hxx, triPartialSnd_eq_of_contDiff hCD hxx] at hsol

private theorem kernelL_robin_zero {c₀ q x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    partialSnd (kernelL c₀ q) (x, 0) = q * kernelL c₀ q (x, 0) := by
  have hCD : ContDiff ℝ 2 (kernelL c₀ q) := (contDiff_kernelL c₀ q).of_le (by simp)
  have hx0 : (x, 0) ∈ kernelTriangle := mem_kernelTriangle_iff.2 ⟨le_rfl, hx.1, hx.2⟩
  have hsol := (isKernelKTypeSolOn_iff.1 (kernelL_isKernelKTypeSolOn c₀ q)).2.2.2.1 x hx
  rwa [triPartialSnd_eq_of_contDiff hCD hx0] at hsol

private theorem kernelL_zero_zero (c₀ q : ℝ) : kernelL c₀ q (0, 0) = 0 :=
  (isKernelKTypeSolOn_iff.1 (kernelL_isKernelKTypeSolOn c₀ q)).2.2.2.2

private theorem kernelM_pde_diff {c₀ : ℝ} {x z : ℝ} (hp : (x, z) ∈ kernelTriangle) :
    partialSnd (partialSnd (kernelM c₀)) (x, z) -
      partialFst (partialFst (kernelM c₀)) (x, z) + c₀ * kernelM c₀ (x, z) = 0 := by
  have hCD : ContDiff ℝ 2 (kernelM c₀) := (contDiff_kernelM c₀).of_le (by simp)
  have hsol := (isKernelMTypeSolOn_iff.1 (kernelM_isKernelMTypeSolOn c₀)).2.1 (x, z) hp
  rw [triPartialFst_triPartialFst_eq_of_contDiff hCD hp,
    triPartialSnd_triPartialSnd_eq_of_contDiff hCD hp] at hsol
  linarith

private theorem kernelM_diag_sum {c₀ x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    partialFst (kernelM c₀) (x, x) + partialSnd (kernelM c₀) (x, x) = -(c₀ / 2) := by
  have hCD : ContDiff ℝ 2 (kernelM c₀) := (contDiff_kernelM c₀).of_le (by simp)
  have hxx : (x, x) ∈ kernelTriangle := mem_kernelTriangle_iff.2 ⟨hx.1, le_rfl, hx.2⟩
  have hsol := (isKernelMTypeSolOn_iff.1 (kernelM_isKernelMTypeSolOn c₀)).2.2.1 x hx
  rwa [triPartialFst_eq_of_contDiff hCD hxx, triPartialSnd_eq_of_contDiff hCD hxx] at hsol

private theorem kernelM_one_zero {c₀ z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    kernelM c₀ (1, z) = 0 :=
  (isKernelMTypeSolOn_iff.1 (kernelM_isKernelMTypeSolOn c₀)).2.2.2 z hz

private theorem kernelN_pde_diff {c₀ : ℝ} {x z : ℝ} (hp : (x, z) ∈ kernelTriangle) :
    partialSnd (partialSnd (kernelN c₀)) (x, z) -
      partialFst (partialFst (kernelN c₀)) (x, z) + (-c₀) * kernelN c₀ (x, z) = 0 := by
  have hCD : ContDiff ℝ 2 (kernelN c₀) := (contDiff_kernelN c₀).of_le (by simp)
  have hsol := (isKernelMTypeSolOn_iff.1 (kernelN_isKernelMTypeSolOn c₀)).2.1 (x, z) hp
  rw [triPartialFst_triPartialFst_eq_of_contDiff hCD hp,
    triPartialSnd_triPartialSnd_eq_of_contDiff hCD hp] at hsol
  linarith

private theorem kernelN_diag_sum {c₀ x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    partialFst (kernelN c₀) (x, x) + partialSnd (kernelN c₀) (x, x) = -(c₀ / 2) := by
  have hCD : ContDiff ℝ 2 (kernelN c₀) := (contDiff_kernelN c₀).of_le (by simp)
  have hxx : (x, x) ∈ kernelTriangle := mem_kernelTriangle_iff.2 ⟨hx.1, le_rfl, hx.2⟩
  have hsol := (isKernelMTypeSolOn_iff.1 (kernelN_isKernelMTypeSolOn c₀)).2.2.1 x hx
  rwa [triPartialFst_eq_of_contDiff hCD hxx, triPartialSnd_eq_of_contDiff hCD hxx] at hsol

private theorem kernelN_one_zero {c₀ z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    kernelN c₀ (1, z) = 0 :=
  (isKernelMTypeSolOn_iff.1 (kernelN_isKernelMTypeSolOn c₀)).2.2.2 z hz

private theorem kernelN_zero_zero (c₀ : ℝ) : kernelN c₀ (0, 0) = kernelM c₀ (0, 0) := by
  have h := kernelN_resolvent_eq c₀ (x := 0) (z := 0) (by simp)
  simpa using h

/-! ### 2. Lemma 3.2: Plant-to-Target Backstepping Equivalence -/

/-- Forward direction of Lemma 3.2: if `u` solves the closed-loop plant `(1)` under the state
feedback control law `(12)`, then `w := volterraFwd (kernelK c₀ q) u` solves `(8)`. -/
theorem lemma_3_2_plant_to_target {lam d₀ d₁ u₀ : ℝ → ℝ} {f u : ℝ × ℝ → ℝ} {c₀ q T : ℝ}
    (hlam : ContinuousOn lam (Icc (0 : ℝ) T)) (hf : ContinuousOn f (qtClosed T))
    (hu : IsPlantSol lam q f d₀ d₁ u₀ (stateFeedbackLaw (kernelK c₀ q) u) u T) :
    IsPlantTargetSol (kernelK c₀ q) lam c₀ q f d₀ d₁ u₀ (volterraFwd (kernelK c₀ q) u) T := by
  rw [isPlantSol_iff] at hu
  obtain ⟨hu_c21, hu_pde, hu_rob, hu_dir, hu_init⟩ := hu
  have hK2 : ContDiff ℝ 2 (kernelK c₀ q) := (contDiff_kernelK c₀ q).of_le (by simp)
  have hfR : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) :=
    hf.mono (by rw [qtClosed_def]; exact Set.prod_mono Subset.rfl Ioo_subset_Icc_self)
  have hw_c21 : IsC21On (volterraFwd (kernelK c₀ q) u) T :=
    isC21On_volterraFwd_of_pde hK2 hu_c21 hlam hfR hu_pde
  rw [isPlantTargetSol_iff]
  refine ⟨hw_c21, ?_, ?_, ?_, ?_⟩
  · intro pt hpt
    obtain ⟨hx, ht⟩ := mem_qtOpen_iff.1 hpt
    have hpde := volterraFwd_pde_eq (α' := fun t ↦ -cFun lam c₀ t) hK2 hu_c21 hlam hfR hu_pde
      pt hpt
    have hint_k : (∫ z in (0 : ℝ)..pt.1,
        (partialSnd (partialSnd (kernelK c₀ q)) (pt.1, z) -
          partialFst (partialFst (kernelK c₀ q)) (pt.1, z) +
          (lam pt.2 - -cFun lam c₀ pt.2) * kernelK c₀ q (pt.1, z)) * u (z, pt.2)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
      · simp
      · intro z hz
        rw [Set.uIcc_of_le hx.1.le] at hz
        have hp_tri : (pt.1, z) ∈ kernelTriangle :=
          mem_kernelTriangle_iff.2 ⟨hz.1, hz.2, hx.2.le⟩
        have hdiff := kernelK_pde_diff (c₀ := c₀) (q := q) hp_tri
        have hc : lam pt.2 - -cFun lam c₀ pt.2 = c₀ := by rw [cFun_apply]; ring
        dsimp only
        rw [hc, hdiff, zero_mul]
    have hdiag := kernelK_diag_sum (c₀ := c₀) (q := q) (Ioo_subset_Icc_self hx)
    have hrob_k := kernelK_robin_zero (c₀ := c₀) (q := q) (Ioo_subset_Icc_self hx)
    have hc_eq : lam pt.2 - -cFun lam c₀ pt.2 = c₀ := by rw [cFun_apply]; ring
    rw [hint_k, hc_eq, hdiag, hrob_k, hu_rob pt.2 ht] at hpde
    rw [targetPsi_apply]
    linarith
  · intro t ht
    rw [spatialDeriv_volterraFwd_zero hK2 hu_c21 ht, volterraFwd_zero_left,
      kernelK_zero_zero, zero_mul, sub_zero, hu_rob t ht]
  · intro t ht
    rw [volterraFwd_one_left, hu_dir t ht, stateFeedbackLaw_apply]
    ring
  · intro x hx
    exact volterraFwd_init_eq_of_eqOn_Ioo hu_init hx

/-- Backward direction of Lemma 3.2: if `w` solves the plant target system `(8)`, then
`u := volterraBwd (kernelL c₀ q) w` solves the closed-loop plant `(1)` under the state feedback
control law `(12)`, and `volterraFwd (kernelK c₀ q) u = w` on `\overline{Q}_T`. -/
theorem lemma_3_2_target_to_plant {lam d₀ d₁ u₀ : ℝ → ℝ} {f w : ℝ × ℝ → ℝ} {c₀ q T : ℝ}
    (hlam : ContinuousOn lam (Icc (0 : ℝ) T)) (hf : ContinuousOn f (qtClosed T))
    (hd₀ : ContinuousOn d₀ (Icc (0 : ℝ) T)) (hu₀ : ContinuousOn u₀ (Icc (0 : ℝ) 1))
    (hw : IsPlantTargetSol (kernelK c₀ q) lam c₀ q f d₀ d₁ u₀ w T) :
    let u := volterraBwd (kernelL c₀ q) w
    IsPlantSol lam q f d₀ d₁ u₀ (stateFeedbackLaw (kernelK c₀ q) u) u T ∧
      EqOn (volterraFwd (kernelK c₀ q) u) w (qtClosed T) := by
  intro u
  rw [isPlantTargetSol_iff] at hw
  obtain ⟨hw_c21, hw_pde, hw_rob, hw_dir, hw_init⟩ := hw
  have hK_cont : ContinuousOn (kernelK c₀ q) kernelTriangle :=
    (contDiff_kernelK c₀ q).continuous.continuousOn
  have hL2 : ContDiff ℝ 2 (kernelL c₀ q) := (contDiff_kernelL c₀ q).of_le (by simp)
  have hpsi_cont : ContinuousOn (targetPsi (kernelK c₀ q) f d₀) (qtClosed T) :=
    continuousOn_targetPsi hK_cont hf hd₀
  have hpsiR : ContinuousOn (targetPsi (kernelK c₀ q) f d₀) (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) :=
    hpsi_cont.mono (by rw [qtClosed_def]; exact Set.prod_mono Subset.rfl Ioo_subset_Icc_self)
  have hα : ContinuousOn (fun t ↦ -cFun lam c₀ t) (Icc (0 : ℝ) T) :=
    (continuousOn_const.sub hlam).neg.congr fun t _ ↦ by rw [cFun_apply]; rfl
  have hw_pde' : ∀ pt ∈ qtOpen T,
      partialSnd w pt =
        partialFst (partialFst w) pt + (-cFun lam c₀ pt.2) * w pt +
          targetPsi (kernelK c₀ q) f d₀ pt := fun pt hpt ↦ by
    linarith [hw_pde pt hpt]
  have hu_c21 : IsC21On u T := isC21On_volterraBwd_of_pde hL2 hw_c21 hα hpsiR hw_pde'
  have hinv_qt : EqOn (volterraFwd (kernelK c₀ q) u) w (qtClosed T) :=
    volterraFwd_volterraBwd_kernelL_eqOn (isC21On_iff.1 hw_c21).1
  refine ⟨?_, hinv_qt⟩
  rw [isPlantSol_iff]
  refine ⟨hu_c21, ?_, ?_, ?_, ?_⟩
  · intro pt hpt
    obtain ⟨hx, ht⟩ := mem_qtOpen_iff.1 hpt
    have hpde := volterraBwd_pde_eq (α' := lam) hL2 hw_c21 hα hpsiR hw_pde' pt hpt
    have hc_eq : -cFun lam c₀ pt.2 - lam pt.2 = -c₀ := by rw [cFun_apply]; ring
    have hint_l : (∫ z in (0 : ℝ)..pt.1,
        (partialSnd (partialSnd (kernelL c₀ q)) (pt.1, z) -
          partialFst (partialFst (kernelL c₀ q)) (pt.1, z) +
          (-cFun lam c₀ pt.2 - lam pt.2) * kernelL c₀ q (pt.1, z)) * w (z, pt.2)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
      · simp
      · intro z hz
        rw [Set.uIcc_of_le hx.1.le] at hz
        have hp_tri : (pt.1, z) ∈ kernelTriangle :=
          mem_kernelTriangle_iff.2 ⟨hz.1, hz.2, hx.2.le⟩
        have hdiff := kernelL_pde_diff (c₀ := c₀) (q := q) hp_tri
        dsimp only
        rw [hc_eq, hdiff, zero_mul]
    have hf_slice : ContinuousOn (fun z ↦ f (z, pt.2)) (Icc (0 : ℝ) 1) :=
      hf.comp (continuousOn_id.prodMk continuousOn_const) fun z hz ↦
        mem_qtClosed_iff.2 ⟨hz, Ioo_subset_Icc_self ht⟩
    have hf_inv := volterraBwd01_volterraFwd01_eqOn (c₀ := c₀) (q := q) hf_slice
      (Ioo_subset_Icc_self hx)
    have hf_int1 : IntervalIntegrable
        (fun z ↦ kernelL c₀ q (pt.1, z) * volterraFwd01 (kernelK c₀ q) (fun ξ ↦ f (ξ, pt.2)) z)
        volume 0 pt.1 := by
      have hV := continuousOn_volterraFwd01 hK_cont hf_slice
      have hc : ContinuousOn
          (fun z ↦ kernelL c₀ q (pt.1, z) *
            volterraFwd01 (kernelK c₀ q) (fun ξ ↦ f (ξ, pt.2)) z)
          (Icc (0 : ℝ) pt.1) :=
        ((contDiff_kernelL c₀ q).continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn.mul
          (hV.mono (Icc_subset_Icc_right hx.2.le))
      exact hc.intervalIntegrable_of_Icc hx.1.le
    have hf_int2 : IntervalIntegrable
        (fun z ↦ kernelL c₀ q (pt.1, z) * (kernelK c₀ q (z, 0) * d₀ pt.2)) volume 0 pt.1 := by
      have hc : ContinuousOn
          (fun z ↦ kernelL c₀ q (pt.1, z) * (kernelK c₀ q (z, 0) * d₀ pt.2))
          (Icc (0 : ℝ) pt.1) :=
        (((contDiff_kernelL c₀ q).continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn).mul
          ((((contDiff_kernelK c₀ q).continuous.comp
            (continuous_id.prodMk continuous_const)).continuousOn).mul continuousOn_const)
      exact hc.intervalIntegrable_of_Icc hx.1.le
    have hR_sum : targetPsi (kernelK c₀ q) f d₀ pt +
        (∫ z in (0 : ℝ)..pt.1, kernelL c₀ q (pt.1, z) * targetPsi (kernelK c₀ q) f d₀ (z, pt.2)) =
        f pt + kernelL c₀ q (pt.1, 0) * d₀ pt.2 := by
      have hcongr : (∫ z in (0 : ℝ)..pt.1,
            kernelL c₀ q (pt.1, z) * targetPsi (kernelK c₀ q) f d₀ (z, pt.2)) =
          (∫ z in (0 : ℝ)..pt.1,
            kernelL c₀ q (pt.1, z) * volterraFwd01 (kernelK c₀ q) (fun ξ ↦ f (ξ, pt.2)) z) +
          (∫ z in (0 : ℝ)..pt.1, kernelL c₀ q (pt.1, z) * (kernelK c₀ q (z, 0) * d₀ pt.2)) := by
        rw [← intervalIntegral.integral_add hf_int1 hf_int2]
        refine intervalIntegral.integral_congr fun z _ ↦ ?_
        rw [targetPsi_apply, volterraFwd01_apply]
        ring
      have hres0 := kernelL_resolvent_eq c₀ q
        (mem_kernelTriangle_iff.2 ⟨le_rfl, hx.1.le, hx.2.le⟩)
      have hd0_int : (∫ z in (0 : ℝ)..pt.1, kernelL c₀ q (pt.1, z) *
          (kernelK c₀ q (z, 0) * d₀ pt.2)) =
          (∫ z in (0 : ℝ)..pt.1, kernelL c₀ q (pt.1, z) * kernelK c₀ q (z, 0)) * d₀ pt.2 := by
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun z _ ↦ by ring
      rw [hcongr, hd0_int]
      have hV01 : volterraFwd01 (kernelK c₀ q) (fun ξ ↦ f (ξ, pt.2)) pt.1 +
          ∫ z in (0 : ℝ)..pt.1,
            kernelL c₀ q (pt.1, z) * volterraFwd01 (kernelK c₀ q) (fun ξ ↦ f (ξ, pt.2)) z =
          f pt := by
        simpa [volterraBwd01_apply] using hf_inv
      rw [targetPsi_apply]
      have hk_term : kernelK c₀ q (pt.1, 0) * d₀ pt.2 +
          (∫ z in (0 : ℝ)..pt.1, kernelL c₀ q (pt.1, z) * kernelK c₀ q (z, 0)) * d₀ pt.2 =
          kernelL c₀ q (pt.1, 0) * d₀ pt.2 := by
        linarith [congrArg (· * d₀ pt.2) hres0]
      have hfwd_eq : f pt - (∫ z in (0 : ℝ)..pt.1, kernelK c₀ q (pt.1, z) * f (z, pt.2)) =
          volterraFwd01 (kernelK c₀ q) (fun ξ ↦ f (ξ, pt.2)) pt.1 := by
        rw [volterraFwd01_apply]
      linarith
    have hdiag := kernelL_diag_sum (c₀ := c₀) (q := q) (Ioo_subset_Icc_self hx)
    have hrob_l := kernelL_robin_zero (c₀ := c₀) (q := q) (Ioo_subset_Icc_self hx)
    rw [hint_l, hc_eq, hdiag, hrob_l, hw_rob pt.2 ht] at hpde
    have hcomb : partialSnd u pt - partialFst (partialFst u) pt - lam pt.2 * u pt = f pt := by
      dsimp only [u] at hpde ⊢
      linarith
    linarith
  · intro t ht
    have hu0_t : u (0, t) = w (0, t) := volterraBwd_zero_left (kernelL c₀ q) w t
    rw [spatialDeriv_volterraBwd_zero hL2 hw_c21 ht, hu0_t,
      kernelL_zero_zero, zero_mul, add_zero, hw_rob t ht]
  · intro t ht
    have hpt1 : ((1 : ℝ), t) ∈ qtClosed T :=
      mem_qtClosed_iff.2 ⟨⟨zero_le_one, le_rfl⟩, Ioo_subset_Icc_self ht⟩
    have heq := hinv_qt hpt1
    rw [volterraFwd_one_left] at heq
    rw [← hw_dir t ht, ← heq, stateFeedbackLaw_apply]
    ring
  · intro x hx
    change volterraBwd (kernelL c₀ q) w (x, 0) = u₀ x
    rw [volterraBwd_init_eq_of_eqOn_Ioo hw_init hx]
    exact volterraBwd01_volterraFwd01_eqOn hu₀ (Ioo_subset_Icc_self hx)

/-- **Lemma 3.2**: uniqueness of the inverse kernel `kernelL c₀ q` solving
`(10)`, two-sided Volterra inversion between `volterraFwd (kernelK c₀ q)` and
`volterraBwd (kernelL c₀ q)`, and equivalence between the closed-loop plant `(1)` under `(12)`
and the target system `(8)`. -/
theorem lemma_3_2_plant_equiv_target {lam d₀ d₁ u₀ : ℝ → ℝ} {f : ℝ × ℝ → ℝ} {c₀ q T : ℝ}
    (hlam : ContinuousOn lam (Icc (0 : ℝ) T)) (hf : ContinuousOn f (qtClosed T))
    (hd₀ : ContinuousOn d₀ (Icc (0 : ℝ) T)) (hu₀ : ContinuousOn u₀ (Icc (0 : ℝ) 1)) :
    (IsKernelKTypeSolOn (-c₀) (-(c₀ / 2)) q (kernelL c₀ q) ∧
      ∀ L : ℝ × ℝ → ℝ, IsKernelKTypeSolOn (-c₀) (-(c₀ / 2)) q L →
        EqOn L (kernelL c₀ q) kernelTriangle) ∧
    (∀ u : ℝ × ℝ → ℝ, IsPlantSol lam q f d₀ d₁ u₀ (stateFeedbackLaw (kernelK c₀ q) u) u T →
      IsPlantTargetSol (kernelK c₀ q) lam c₀ q f d₀ d₁ u₀ (volterraFwd (kernelK c₀ q) u) T ∧
        EqOn (volterraBwd (kernelL c₀ q) (volterraFwd (kernelK c₀ q) u)) u (qtClosed T)) ∧
    (∀ w : ℝ × ℝ → ℝ, IsPlantTargetSol (kernelK c₀ q) lam c₀ q f d₀ d₁ u₀ w T →
      let u := volterraBwd (kernelL c₀ q) w
      IsPlantSol lam q f d₀ d₁ u₀ (stateFeedbackLaw (kernelK c₀ q) u) u T ∧
        EqOn (volterraFwd (kernelK c₀ q) u) w (qtClosed T)) := by
  refine ⟨⟨kernelL_isKernelKTypeSolOn c₀ q, fun _ hL ↦ kernelL_unique_of_isKernelKTypeSolOn hL⟩,
    fun u hu ↦ ⟨lemma_3_2_plant_to_target hlam hf hu,
      volterraBwd_volterraFwd_kernelK_eqOn (isC21On_iff.1 (isPlantSol_iff.1 hu).1).1⟩,
    fun w hw ↦ lemma_3_2_target_to_plant hlam hf hd₀ hu₀ hw⟩

/-! ### 3. Theorem 3.4: State-Feedback Closed-Loop ISS -/

/-- Explicit positive ISS gain constant for the state-feedback closed-loop plant `(1)` + `(12)`. -/
def stateFeedbackISSConst (q cUnderVal σ kBar lBar : ℝ) : ℝ :=
  (1 + lBar) * targetISSConst q cUnderVal σ kBar * (1 + kBar)

theorem stateFeedbackISSConst_def (q cUnderVal σ kBar lBar : ℝ) :
    stateFeedbackISSConst q cUnderVal σ kBar lBar =
      (1 + lBar) * targetISSConst q cUnderVal σ kBar * (1 + kBar) := by rfl

theorem stateFeedbackISSConst_pos {q cUnderVal σ kBar lBar : ℝ}
    (hk : 0 ≤ kBar) (hl : 0 ≤ lBar) :
    0 < stateFeedbackISSConst q cUnderVal σ kBar lBar := by
  rw [stateFeedbackISSConst_def]
  have h1 := targetISSConst_pos q cUnderVal σ kBar
  positivity

/-- **Theorem 3.4**: under the state feedback control law `(12)`,
the closed-loop plant `(1)` is ISS in the spatial `L^∞(0, 1)` norm with respect to `f`, `d₀`, and
`d₁`. -/
theorem theorem_3_4_state_feedback_iss {lam d₀ d₁ u₀ : ℝ → ℝ} {f u : ℝ × ℝ → ℝ} {c₀ q σ T : ℝ}
    (hlam : IsAdmissibleLambda lam c₀) (hq : 0 < q) (hσ_pos : 0 < σ)
    (hσ_lt : σ < cUnder lam c₀) (hT : 0 < T)
    (hf : ContinuousOn f (qtClosed T)) (hd₀ : ContinuousOn d₀ (Icc (0 : ℝ) T))
    (hd₁ : ContinuousOn d₁ (Icc (0 : ℝ) T)) (hu₀ : ContinuousOn u₀ (Icc (0 : ℝ) 1))
    (hu : IsPlantSol lam q f d₀ d₁ u₀ (stateFeedbackLaw (kernelK c₀ q) u) u T) :
    linfNorm01 (fun x ↦ u (x, T)) ≤
      stateFeedbackISSConst q (cUnder lam c₀) σ
        (kernelMaxNorm (kernelK c₀ q)) (kernelMaxNorm (kernelL c₀ q)) *
        (Real.exp (-σ * T) * linfNorm01 u₀ + linfNormTime T d₀ + linfNormTime T d₁ +
          linfNormSpacetime T f) := by
  have hlamT : ContinuousOn lam (Icc (0 : ℝ) T) :=
    (isAdmissibleLambda_iff.1 hlam).1.mono fun _ ht ↦ ht.1
  have hK_cont : ContinuousOn (kernelK c₀ q) kernelTriangle :=
    (contDiff_kernelK c₀ q).continuous.continuousOn
  have hL_cont : ContinuousOn (kernelL c₀ q) kernelTriangle :=
    (contDiff_kernelL c₀ q).continuous.continuousOn
  have hu_cont : ContinuousOn u (qtClosed T) := (isC21On_iff.1 (isPlantSol_iff.1 hu).1).1
  set w := volterraFwd (kernelK c₀ q) u
  have hw_sol : IsPlantTargetSol (kernelK c₀ q) lam c₀ q f d₀ d₁ u₀ w T :=
    lemma_3_2_plant_to_target hlamT hf hu
  have hw_cont : ContinuousOn w (qtClosed T) :=
    (isC21On_iff.1 (isPlantTargetSol_iff.1 hw_sol).1).1
  have hwT_cont : ContinuousOn (fun x ↦ w (x, T)) (Icc (0 : ℝ) 1) :=
    hw_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
      mem_qtClosed_iff.2 ⟨hx, ⟨hT.le, le_rfl⟩⟩
  have hinv_T : ∀ x ∈ Ioo (0 : ℝ) 1,
      u (x, T) = volterraBwd01 (kernelL c₀ q) (fun z ↦ w (z, T)) x := fun x hx ↦ by
    have hmem : (x, T) ∈ qtClosed T :=
      mem_qtClosed_iff.2 ⟨Ioo_subset_Icc_self hx, ⟨hT.le, le_rfl⟩⟩
    have h := (volterraBwd_volterraFwd_kernelK_eqOn (c₀ := c₀) (q := q) hu_cont hmem).symm
    change u (x, T) = volterraBwd (kernelL c₀ q) w (x, T) at h
    rw [volterraBwd_apply] at h
    rw [h, volterraBwd01_apply]
  have hu_le_bwd : linfNorm01 (fun x ↦ u (x, T)) ≤
      linfNorm01 (volterraBwd01 (kernelL c₀ q) (fun z ↦ w (z, T))) :=
    linfNorm01_le_of_forall (linfNorm01_nonneg _) fun x hx ↦ by
      rw [hinv_T x hx]
      exact abs_le_linfNorm01_of_continuousOn (continuousOn_volterraBwd01 hL_cont hwT_cont)
        (Ioo_subset_Icc_self hx)
  have hbwd_le : linfNorm01 (volterraBwd01 (kernelL c₀ q) (fun z ↦ w (z, T))) ≤
      (1 + kernelMaxNorm (kernelL c₀ q)) * linfNorm01 (fun x ↦ w (x, T)) :=
    linfNorm01_volterraBwd01_le hL_cont hwT_cont
  have htarget := proposition_3_3_target_iss hlam hq hσ_pos hσ_lt hT hK_cont hf hd₀ hd₁ hu₀ hw_sol
  have hw0_le : linfNorm01 (volterraFwd01 (kernelK c₀ q) u₀) ≤
      (1 + kernelMaxNorm (kernelK c₀ q)) * linfNorm01 u₀ :=
    linfNorm01_volterraFwd01_le hK_cont hu₀
  set kBar := kernelMaxNorm (kernelK c₀ q)
  set lBar := kernelMaxNorm (kernelL c₀ q)
  set C1 := targetISSConst q (cUnder lam c₀) σ kBar
  have hk1 : 1 ≤ 1 + kBar := by linarith [kernelMaxNorm_nonneg (kernelK c₀ q)]
  have hl_nn : 0 ≤ 1 + lBar := by linarith [kernelMaxNorm_nonneg (kernelL c₀ q)]
  have hC1_nn : 0 ≤ C1 := (targetISSConst_pos _ _ _ _).le
  have hexp_nn : 0 ≤ Real.exp (-σ * T) := Real.exp_nonneg _
  have hd0_nn : 0 ≤ linfNormTime T d₀ := linfNormTime_nonneg T d₀
  have hd1_nn : 0 ≤ linfNormTime T d₁ := linfNormTime_nonneg T d₁
  have hf_nn : 0 ≤ linfNormSpacetime T f := linfNormSpacetime_nonneg T f
  rw [stateFeedbackISSConst_def]
  calc linfNorm01 (fun x ↦ u (x, T))
      ≤ (1 + lBar) * linfNorm01 (fun x ↦ w (x, T)) := hu_le_bwd.trans hbwd_le
    _ ≤ (1 + lBar) * (C1 * (Real.exp (-σ * T) * linfNorm01 (volterraFwd01 (kernelK c₀ q) u₀) +
          linfNormTime T d₀ + linfNormTime T d₁ + linfNormSpacetime T f)) :=
        mul_le_mul_of_nonneg_left htarget hl_nn
    _ ≤ (1 + lBar) * (C1 * (Real.exp (-σ * T) * ((1 + kBar) * linfNorm01 u₀) +
          (1 + kBar) * linfNormTime T d₀ + (1 + kBar) * linfNormTime T d₁ +
          (1 + kBar) * linfNormSpacetime T f)) := by
        have hstep0 : Real.exp (-σ * T) * linfNorm01 (volterraFwd01 (kernelK c₀ q) u₀) ≤
            Real.exp (-σ * T) * ((1 + kBar) * linfNorm01 u₀) :=
          mul_le_mul_of_nonneg_left hw0_le hexp_nn
        have hd0_le : linfNormTime T d₀ ≤ (1 + kBar) * linfNormTime T d₀ :=
          le_mul_of_one_le_left hd0_nn hk1
        have hd1_le : linfNormTime T d₁ ≤ (1 + kBar) * linfNormTime T d₁ :=
          le_mul_of_one_le_left hd1_nn hk1
        have hf_le : linfNormSpacetime T f ≤ (1 + kBar) * linfNormSpacetime T f :=
          le_mul_of_one_le_left hf_nn hk1
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hC1_nn) hl_nn
    _ = (1 + lBar) * C1 * (1 + kBar) *
          (Real.exp (-σ * T) * linfNorm01 u₀ + linfNormTime T d₀ + linfNormTime T d₁ +
            linfNormSpacetime T f) := by ring

/-- Comparison-function (`ODE.IsClassKL` / `ODE.IsClassK`) formulation of Theorem 3.4 uniform over
all horizons `T > 0`. -/
theorem theorem_3_4_state_feedback_iss_classKL {lam : ℝ → ℝ} {c₀ q : ℝ}
    (hlam : IsAdmissibleLambda lam c₀) (hq : 0 < q) :
    ∃ (β : ℝ → ℝ → ℝ) (γ₀ γ₁ γ₂ : ℝ → ℝ),
      ODE.IsClassKL β ∧ ODE.IsClassK γ₀ ∧ ODE.IsClassK γ₁ ∧ ODE.IsClassK γ₂ ∧
      ∀ {T : ℝ}, 0 < T → ∀ {d₀ d₁ u₀ : ℝ → ℝ} {f u : ℝ × ℝ → ℝ},
        ContinuousOn f (qtClosed T) → ContinuousOn d₀ (Icc (0 : ℝ) T) →
        ContinuousOn d₁ (Icc (0 : ℝ) T) → ContinuousOn u₀ (Icc (0 : ℝ) 1) →
        IsPlantSol lam q f d₀ d₁ u₀ (stateFeedbackLaw (kernelK c₀ q) u) u T →
        linfNorm01 (fun x ↦ u (x, T)) ≤
          β (linfNorm01 u₀) T + γ₀ (linfNormSpacetime T f) +
            γ₁ (linfNormTime T d₀) + γ₂ (linfNormTime T d₁) := by
  set σ : ℝ := cUnder lam c₀ / 2
  have hc_pos : 0 < cUnder lam c₀ := hlam.cUnder_pos
  have hσ_pos : 0 < σ := half_pos hc_pos
  have hσ_lt : σ < cUnder lam c₀ := half_lt_self hc_pos
  set C2 : ℝ := stateFeedbackISSConst q (cUnder lam c₀) σ
    (kernelMaxNorm (kernelK c₀ q)) (kernelMaxNorm (kernelL c₀ q))
  have hC2_pos : 0 < C2 :=
    stateFeedbackISSConst_pos (kernelMaxNorm_nonneg _) (kernelMaxNorm_nonneg _)
  refine ⟨fun r t ↦ C2 * r * Real.exp (-σ * t), fun r ↦ C2 * r, fun r ↦ C2 * r, fun r ↦ C2 * r,
    ODE.isClassKL_mul_exp hC2_pos hσ_pos, ODE.isClassK_mul_left hC2_pos,
    ODE.isClassK_mul_left hC2_pos, ODE.isClassK_mul_left hC2_pos,
    fun {T} hT {d₀ d₁ u₀ f u} hf hd₀ hd₁ hu₀ hu ↦ ?_⟩
  have hbd := theorem_3_4_state_feedback_iss hlam hq hσ_pos hσ_lt hT hf hd₀ hd₁ hu₀ hu
  linarith

/-! ### 4. Lemma 4.3: State Estimation Error Backstepping Equivalence -/

/-- Exact kernel-observer boundary identity connecting `partialSnd (kernelN c₀) (x, 0)` and
`observerGainP`: `n_z(x, 0) - (q + p₀ - m(0, 0)) n(x, 0) = -p(x)` for all `x ∈ [0, 1]`. -/
theorem partialSnd_kernelN_observerGainP_eq {c₀ q p₀ : ℝ} {p : ℝ → ℝ}
    (hp : IsObserverGainSol c₀ q p₀ p) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    partialSnd (kernelN c₀) (x, 0) - (q + p₀ - kernelM c₀ (0, 0)) * kernelN c₀ (x, 0) =
      -p x := by
  rw [isObserverGainSol_iff] at hp
  have hM2 : ContDiff ℝ 2 (kernelM c₀) := (contDiff_kernelM c₀).of_le (by simp)
  have hM_cont : Continuous (kernelM c₀) := (contDiff_kernelM c₀).continuous
  have hN_cont : Continuous (kernelN c₀) := (contDiff_kernelN c₀).continuous
  have hSM_cont : Continuous (partialSnd (kernelM c₀)) :=
    (contDiff_partialSnd (n := 1) hM2).continuous
  have hx0 : (x, (0 : ℝ)) ∈ kernelTriangle := mem_kernelTriangle_iff.2 ⟨le_rfl, hx.1, hx.2⟩
  have htri_x : triPartialSnd (kernelM c₀) (x, 0) = partialSnd (kernelM c₀) (x, 0) :=
    triPartialSnd_eq_of_contDiff hM2 hx0
  have hp_eq : ∀ ξ ∈ Icc (0 : ℝ) x,
      partialSnd (kernelM c₀) (ξ, 0) - (q + p₀) * kernelM c₀ (ξ, 0) =
        (∫ y in (0 : ℝ)..ξ, kernelM c₀ (ξ, y) * p y) - p ξ := fun ξ hξ ↦ by
    have hξ1 : ξ ∈ Icc (0 : ℝ) 1 := ⟨hξ.1, hξ.2.trans hx.2⟩
    have hξ0 : (ξ, (0 : ℝ)) ∈ kernelTriangle := mem_kernelTriangle_iff.2 ⟨le_rfl, hξ1.1, hξ1.2⟩
    have htri := triPartialSnd_eq_of_contDiff hM2 hξ0
    have h := hp.2 ξ hξ1
    rw [htri] at h
    linarith
  have hS_int : IntervalIntegrable
      (fun ξ ↦ kernelN c₀ (x, ξ) * partialSnd (kernelM c₀) (ξ, 0)) volume 0 x := by
    have hc : ContinuousOn (fun ξ ↦ kernelN c₀ (x, ξ) * partialSnd (kernelM c₀) (ξ, 0))
        (Icc (0 : ℝ) x) :=
      (hN_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
        (hSM_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
    exact hc.intervalIntegrable_of_Icc hx.1
  have hM_int : IntervalIntegrable
      (fun ξ ↦ kernelN c₀ (x, ξ) * kernelM c₀ (ξ, 0)) volume 0 x := by
    have hc : ContinuousOn (fun ξ ↦ kernelN c₀ (x, ξ) * kernelM c₀ (ξ, 0)) (Icc (0 : ℝ) x) :=
      (hN_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
        (hM_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
    exact hc.intervalIntegrable_of_Icc hx.1
  have hI1_int : IntervalIntegrable
      (fun ξ ↦ kernelN c₀ (x, ξ) * ∫ y in (0 : ℝ)..ξ, kernelM c₀ (ξ, y) * p y) volume 0 x := by
    have hp_cont : ContinuousOn p (Icc 0 x) := hp.1.mono (Icc_subset_Icc_right hx.2)
    have hvol : ContinuousOn (fun ξ ↦ ∫ y in (0 : ℝ)..ξ, kernelM c₀ (ξ, y) * p y)
        (Icc (0 : ℝ) x) := by
      have hV := continuousOn_volterraFwd01 hM_cont.continuousOn hp.1
      have hc : ContinuousOn (fun ξ ↦ p ξ - volterraFwd01 (kernelM c₀) p ξ) (Icc (0 : ℝ) x) :=
        hp_cont.sub (hV.mono (Icc_subset_Icc_right hx.2))
      exact hc.congr fun ξ _ ↦ by dsimp only; rw [volterraFwd01_apply]; ring
    exact ((hN_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
      hvol).intervalIntegrable_of_Icc hx.1
  have hI2_int : IntervalIntegrable (fun ξ ↦ kernelN c₀ (x, ξ) * p ξ) volume 0 x :=
    ((hN_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
      (hp.1.mono (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
  have hMp_int : IntervalIntegrable (fun y ↦ kernelM c₀ (x, y) * p y) volume 0 x :=
    ((hM_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
      (hp.1.mono (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
  have hH_cont : ContinuousOn
      (fun q' : ℝ × ℝ ↦ kernelN c₀ (x, q'.1) * kernelM c₀ (q'.1, q'.2) * p q'.2)
      (Icc 0 x ×ˢ Icc 0 x) :=
    (((hN_cont.comp (continuous_const.prodMk continuous_fst)).mul
      (hM_cont.comp (continuous_fst.prodMk continuous_snd))).continuousOn).mul
      (hp.1.comp continuousOn_snd fun q' hq' ↦ ⟨hq'.2.1, hq'.2.2.trans hx.2⟩)
  have hswap := integral_triangular_swap hx.1 hH_cont
  have hdbl : (∫ ξ in (0 : ℝ)..x, kernelN c₀ (x, ξ) * ∫ y in (0 : ℝ)..ξ, kernelM c₀ (ξ, y) * p y) =
      (∫ y in (0 : ℝ)..x, kernelN c₀ (x, y) * p y) -
        ∫ y in (0 : ℝ)..x, kernelM c₀ (x, y) * p y := by
    have h1 : (∫ ξ in (0 : ℝ)..x,
          kernelN c₀ (x, ξ) * ∫ y in (0 : ℝ)..ξ, kernelM c₀ (ξ, y) * p y) =
        ∫ ξ in (0 : ℝ)..x, ∫ y in (0 : ℝ)..ξ,
          kernelN c₀ (x, ξ) * kernelM c₀ (ξ, y) * p y := by
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ by ring
    have h2 : (∫ y in (0 : ℝ)..x, ∫ ξ in y..x,
          kernelN c₀ (x, ξ) * kernelM c₀ (ξ, y) * p y) =
        ∫ y in (0 : ℝ)..x, (kernelN c₀ (x, y) * p y - kernelM c₀ (x, y) * p y) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hx.1] at hy
      have hres_y := kernelN_resolvent_eq c₀
        (mem_kernelTriangle_iff.2 ⟨hy.1, hy.2, hx.2⟩)
      rw [intervalIntegral.integral_mul_const]
      have hlk : ∫ ξ in y..x, kernelN c₀ (x, ξ) * kernelM c₀ (ξ, y) =
          kernelN c₀ (x, y) - kernelM c₀ (x, y) := by linarith
      rw [hlk]
      ring
    rw [h1, hswap, h2, intervalIntegral.integral_sub hI2_int hMp_int]
  have hcomb : (∫ ξ in (0 : ℝ)..x, kernelN c₀ (x, ξ) * partialSnd (kernelM c₀) (ξ, 0)) -
      (q + p₀) * (∫ ξ in (0 : ℝ)..x, kernelN c₀ (x, ξ) * kernelM c₀ (ξ, 0)) =
      (∫ ξ in (0 : ℝ)..x, kernelN c₀ (x, ξ) * ∫ y in (0 : ℝ)..ξ, kernelM c₀ (ξ, y) * p y) -
        ∫ ξ in (0 : ℝ)..x, kernelN c₀ (x, ξ) * p ξ := by
    rw [← intervalIntegral.integral_const_mul (q + p₀),
      ← intervalIntegral.integral_sub hS_int (hM_int.const_mul (q + p₀)),
      ← intervalIntegral.integral_sub hI1_int hI2_int]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [Set.uIcc_of_le hx.1] at hξ
    have h := hp_eq ξ hξ
    calc kernelN c₀ (x, ξ) * partialSnd (kernelM c₀) (ξ, 0) -
          (q + p₀) * (kernelN c₀ (x, ξ) * kernelM c₀ (ξ, 0))
        = kernelN c₀ (x, ξ) * (partialSnd (kernelM c₀) (ξ, 0) - (q + p₀) * kernelM c₀ (ξ, 0)) := by
          ring
      _ = kernelN c₀ (x, ξ) * ((∫ y in (0 : ℝ)..ξ, kernelM c₀ (ξ, y) * p y) - p ξ) := by rw [h]
      _ = kernelN c₀ (x, ξ) * (∫ y in (0 : ℝ)..ξ, kernelM c₀ (ξ, y) * p y) -
            kernelN c₀ (x, ξ) * p ξ := by ring
  have hS_x := partialSnd_kernelN_zero c₀ hx
  have hres0 := kernelN_resolvent_eq c₀ hx0
  have hp_x := hp_eq x ⟨hx.1, le_rfl⟩
  have hres' := congrArg ((q + p₀) * ·) hres0
  rw [mul_add] at hres'
  have hgoal_expand : (q + p₀ - kernelM c₀ (0, 0)) * kernelN c₀ (x, 0) =
      (q + p₀) * kernelN c₀ (x, 0) - kernelN c₀ (x, 0) * kernelM c₀ (0, 0) := by ring
  rw [hgoal_expand]
  linarith

/-- Forward direction of Lemma 4.3: if `uTilde` solves the estimation error system `(26)`, then
`wTilde := volterraFwd (kernelM c₀) uTilde` solves the error target system `(28)`. -/
theorem lemma_4_3_error_to_target {lam d₀ d₁ dₘ u₀ uHat₀ p : ℝ → ℝ} {f uTilde : ℝ × ℝ → ℝ}
    {c₀ q p₀ T : ℝ} (hp : IsObserverGainSol c₀ q p₀ p)
    (hlam : ContinuousOn lam (Icc (0 : ℝ) T)) (hf : ContinuousOn f (qtClosed T))
    (hdₘ : ContinuousOn dₘ (Icc (0 : ℝ) T))
    (huTilde : IsErrorSol lam q p₀ p f d₀ d₁ dₘ u₀ uHat₀ uTilde T) :
    IsErrorTargetSol (kernelM c₀) p lam c₀ q p₀ f d₀ d₁ dₘ u₀ uHat₀
      (volterraFwd (kernelM c₀) uTilde) T := by
  rw [isErrorSol_iff] at huTilde
  obtain ⟨hu_c21, hu_pde, hu_rob, hu_dir, hu_init⟩ := huTilde
  have hM2 : ContDiff ℝ 2 (kernelM c₀) := (contDiff_kernelM c₀).of_le (by simp)
  have hu_cont : ContinuousOn uTilde (qtClosed T) := (isC21On_iff.1 hu_c21).1
  have hp_cont : ContinuousOn p (Icc (0 : ℝ) 1) := (isObserverGainSol_iff.1 hp).1
  let R : ℝ × ℝ → ℝ := fun pt ↦ errorTildeF p f dₘ pt - p pt.1 * uTilde (0, pt.2)
  have hR_cont : ContinuousOn R (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) := by
    have hft : ContinuousOn (errorTildeF p f dₘ) (qtClosed T) :=
      (hf.sub ((hp_cont.comp continuousOn_fst fun pt hpt ↦ (mem_qtClosed_iff.1 hpt).1).mul
        (hdₘ.comp continuousOn_snd fun pt hpt ↦ (mem_qtClosed_iff.1 hpt).2))).congr
        fun pt _ ↦ errorTildeF_def p f dₘ pt
    have hp_prod : ContinuousOn (fun pt : ℝ × ℝ ↦ p pt.1) (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) :=
      hp_cont.comp continuousOn_fst fun pt hpt ↦ hpt.1
    have hu0_prod : ContinuousOn (fun pt : ℝ × ℝ ↦ uTilde (0, pt.2))
        (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) :=
      hu_cont.comp (continuousOn_const.prodMk continuousOn_snd) fun pt hpt ↦
        mem_qtClosed_iff.2 ⟨⟨le_rfl, zero_le_one⟩, Ioo_subset_Icc_self hpt.2⟩
    exact (hft.mono (by rw [qtClosed_def]; exact Set.prod_mono Subset.rfl Ioo_subset_Icc_self)).sub
      (hp_prod.mul hu0_prod)
  have hpde' : ∀ pt ∈ qtOpen T,
      partialSnd uTilde pt = partialFst (partialFst uTilde) pt + lam pt.2 * uTilde pt + R pt :=
    fun pt hpt ↦ by dsimp [R]; linarith [hu_pde pt hpt]
  have hw_c21 : IsC21On (volterraFwd (kernelM c₀) uTilde) T :=
    isC21On_volterraFwd_of_pde hM2 hu_c21 hlam hR_cont hpde'
  rw [isErrorTargetSol_iff]
  refine ⟨hw_c21, ?_, ?_, ?_, ?_⟩
  · intro pt hpt
    obtain ⟨hx, ht⟩ := mem_qtOpen_iff.1 hpt
    have hpde := volterraFwd_pde_eq (α' := fun t ↦ -cFun lam c₀ t) hM2 hu_c21 hlam hR_cont
      hpde' pt hpt
    have hc_eq : lam pt.2 - -cFun lam c₀ pt.2 = c₀ := by rw [cFun_apply]; ring
    have hint_m : (∫ z in (0 : ℝ)..pt.1,
        (partialSnd (partialSnd (kernelM c₀)) (pt.1, z) -
          partialFst (partialFst (kernelM c₀)) (pt.1, z) +
          (lam pt.2 - -cFun lam c₀ pt.2) * kernelM c₀ (pt.1, z)) * uTilde (z, pt.2)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
      · simp
      · intro z hz
        rw [Set.uIcc_of_le hx.1.le] at hz
        have hdiff := kernelM_pde_diff (c₀ := c₀) (mem_kernelTriangle_iff.2 ⟨hz.1, hz.2, hx.2.le⟩)
        dsimp only
        rw [hc_eq, hdiff, zero_mul]
    have hm_int1 : IntervalIntegrable
        (fun z ↦ kernelM c₀ (pt.1, z) * errorTildeF p f dₘ (z, pt.2)) volume 0 pt.1 := by
      have hc : ContinuousOn
          (fun z ↦ kernelM c₀ (pt.1, z) * errorTildeF p f dₘ (z, pt.2)) (Icc (0 : ℝ) pt.1) := by
        have hft : ContinuousOn (fun z ↦ errorTildeF p f dₘ (z, pt.2)) (Icc (0 : ℝ) pt.1) :=
          ((hf.comp (continuousOn_id.prodMk continuousOn_const)
              fun z (hz : z ∈ Icc (0 : ℝ) pt.1) ↦
            mem_qtClosed_iff.2 ⟨⟨hz.1, hz.2.trans hx.2.le⟩, Ioo_subset_Icc_self ht⟩).sub
            ((hp_cont.mono (Icc_subset_Icc_right hx.2.le)).mul continuousOn_const)).congr
            fun z _ ↦ errorTildeF_apply p f dₘ z pt.2
        exact ((contDiff_kernelM c₀).continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn.mul hft
      exact hc.intervalIntegrable_of_Icc hx.1.le
    have hm_int2 : IntervalIntegrable
        (fun z ↦ kernelM c₀ (pt.1, z) * (p z * uTilde (0, pt.2))) volume 0 pt.1 := by
      have hc : ContinuousOn (fun z ↦ kernelM c₀ (pt.1, z) * (p z * uTilde (0, pt.2)))
          (Icc (0 : ℝ) pt.1) :=
        ((contDiff_kernelM c₀).continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn.mul
          ((hp_cont.mono (Icc_subset_Icc_right hx.2.le)).mul continuousOn_const)
      exact hc.intervalIntegrable_of_Icc hx.1.le
    have hsplit_R : (∫ z in (0 : ℝ)..pt.1, kernelM c₀ (pt.1, z) * R (z, pt.2)) =
        (∫ z in (0 : ℝ)..pt.1, kernelM c₀ (pt.1, z) * errorTildeF p f dₘ (z, pt.2)) -
          (∫ z in (0 : ℝ)..pt.1, kernelM c₀ (pt.1, z) * p z) * uTilde (0, pt.2) := by
      have heq1 : (∫ z in (0 : ℝ)..pt.1, kernelM c₀ (pt.1, z) * R (z, pt.2)) =
          (∫ z in (0 : ℝ)..pt.1, kernelM c₀ (pt.1, z) * errorTildeF p f dₘ (z, pt.2)) -
            ∫ z in (0 : ℝ)..pt.1, kernelM c₀ (pt.1, z) * (p z * uTilde (0, pt.2)) := by
        rw [← intervalIntegral.integral_sub hm_int1 hm_int2]
        refine intervalIntegral.integral_congr fun z _ ↦ ?_
        dsimp only [R]
        ring
      have heq2 : (∫ z in (0 : ℝ)..pt.1, kernelM c₀ (pt.1, z) * (p z * uTilde (0, pt.2))) =
          (∫ z in (0 : ℝ)..pt.1, kernelM c₀ (pt.1, z) * p z) * uTilde (0, pt.2) := by
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun z _ ↦ by ring
      rw [heq1, heq2]
    have hx_Icc : pt.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    have hx0 : (pt.1, (0 : ℝ)) ∈ kernelTriangle :=
      mem_kernelTriangle_iff.2 ⟨le_rfl, hx_Icc.1, hx_Icc.2⟩
    have hSM_tri : partialSnd (kernelM c₀) (pt.1, 0) = triPartialSnd (kernelM c₀) (pt.1, 0) :=
      (triPartialSnd_eq_of_contDiff hM2 hx0).symm
    have hp_val := (isObserverGainSol_iff.1 hp).2 pt.1 hx_Icc
    have hdiag := kernelM_diag_sum (c₀ := c₀) hx_Icc
    rw [hint_m, hc_eq, hdiag, hsplit_R, hu_rob pt.2 ht, hSM_tri] at hpde
    rw [errorTildePsi_def]
    dsimp only [R] at hpde
    linarith [congrArg (· * uTilde (0, pt.2)) hp_val]
  · intro t ht
    rw [spatialDeriv_volterraFwd_zero hM2 hu_c21 ht, volterraFwd_zero_left, hu_rob t ht]
    ring
  · intro t ht
    rw [volterraFwd_one_left_of_kernel_zero (fun _ hz ↦ kernelM_one_zero hz) t, hu_dir t ht]
  · intro x hx
    exact volterraFwd_init_eq_of_eqOn_Ioo hu_init hx

/-- Backward direction of Lemma 4.3: if `wTilde` solves the error target system `(28)`, then
`uTilde := volterraBwd (kernelN c₀) wTilde` solves the estimation error system `(26)`, and
`volterraFwd (kernelM c₀) uTilde = wTilde` on `\overline{Q}_T`. -/
theorem lemma_4_3_target_to_error {lam d₀ d₁ dₘ u₀ uHat₀ p : ℝ → ℝ} {f wTilde : ℝ × ℝ → ℝ}
    {c₀ q p₀ T : ℝ} (hp : IsObserverGainSol c₀ q p₀ p)
    (hlam : ContinuousOn lam (Icc (0 : ℝ) T)) (hf : ContinuousOn f (qtClosed T))
    (hd₀ : ContinuousOn d₀ (Icc (0 : ℝ) T)) (hdₘ : ContinuousOn dₘ (Icc (0 : ℝ) T))
    (hu₀ : ContinuousOn u₀ (Icc (0 : ℝ) 1)) (huHat₀ : ContinuousOn uHat₀ (Icc (0 : ℝ) 1))
    (hwTilde : IsErrorTargetSol (kernelM c₀) p lam c₀ q p₀ f d₀ d₁ dₘ u₀ uHat₀ wTilde T) :
    let uTilde := volterraBwd (kernelN c₀) wTilde
    IsErrorSol lam q p₀ p f d₀ d₁ dₘ u₀ uHat₀ uTilde T ∧
      EqOn (volterraFwd (kernelM c₀) uTilde) wTilde (qtClosed T) := by
  intro uTilde
  rw [isErrorTargetSol_iff] at hwTilde
  obtain ⟨hw_c21, hw_pde, hw_rob, hw_dir, hw_init⟩ := hwTilde
  have hM_cont : ContinuousOn (kernelM c₀) kernelTriangle :=
    (contDiff_kernelM c₀).continuous.continuousOn
  have hN2 : ContDiff ℝ 2 (kernelN c₀) := (contDiff_kernelN c₀).of_le (by simp)
  have hp_cont : ContinuousOn p (Icc (0 : ℝ) 1) := (isObserverGainSol_iff.1 hp).1
  have hft_cont : ContinuousOn (errorTildeF p f dₘ) (qtClosed T) :=
    (hf.sub ((hp_cont.comp continuousOn_fst fun pt hpt ↦ (mem_qtClosed_iff.1 hpt).1).mul
      (hdₘ.comp continuousOn_snd fun pt hpt ↦ (mem_qtClosed_iff.1 hpt).2))).congr
      fun pt _ ↦ errorTildeF_def p f dₘ pt
  have hd0_cont : ContinuousOn (errorTildeD0 p₀ d₀ dₘ) (Icc (0 : ℝ) T) :=
    (hd₀.add (continuousOn_const.mul hdₘ)).congr fun t _ ↦ errorTildeD0_def p₀ d₀ dₘ t
  have hpsi_cont : ContinuousOn (errorTildePsi (kernelM c₀) p p₀ f d₀ dₘ) (qtClosed T) := by
    rw [errorTildePsi_eq_targetPsi]
    exact continuousOn_targetPsi hM_cont hft_cont hd0_cont
  have hpsiR : ContinuousOn (errorTildePsi (kernelM c₀) p p₀ f d₀ dₘ)
      (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) :=
    hpsi_cont.mono (by rw [qtClosed_def]; exact Set.prod_mono Subset.rfl Ioo_subset_Icc_self)
  have hα : ContinuousOn (fun t ↦ -cFun lam c₀ t) (Icc (0 : ℝ) T) :=
    (continuousOn_const.sub hlam).neg.congr fun t _ ↦ by rw [cFun_apply]; rfl
  have hw_pde' : ∀ pt ∈ qtOpen T,
      partialSnd wTilde pt =
        partialFst (partialFst wTilde) pt + (-cFun lam c₀ pt.2) * wTilde pt +
          errorTildePsi (kernelM c₀) p p₀ f d₀ dₘ pt := fun pt hpt ↦ by
    linarith [hw_pde pt hpt]
  have hu_c21 : IsC21On uTilde T := isC21On_volterraBwd_of_pde hN2 hw_c21 hα hpsiR hw_pde'
  have hinv_qt : EqOn (volterraFwd (kernelM c₀) uTilde) wTilde (qtClosed T) :=
    volterraFwd_volterraBwd_kernelN_eqOn (isC21On_iff.1 hw_c21).1
  refine ⟨?_, hinv_qt⟩
  rw [isErrorSol_iff]
  refine ⟨hu_c21, ?_, ?_, ?_, ?_⟩
  · intro pt hpt
    obtain ⟨hx, ht⟩ := mem_qtOpen_iff.1 hpt
    have hpde := volterraBwd_pde_eq (α' := lam) hN2 hw_c21 hα hpsiR hw_pde' pt hpt
    have hc_eq : -cFun lam c₀ pt.2 - lam pt.2 = -c₀ := by rw [cFun_apply]; ring
    have hint_n : (∫ z in (0 : ℝ)..pt.1,
        (partialSnd (partialSnd (kernelN c₀)) (pt.1, z) -
          partialFst (partialFst (kernelN c₀)) (pt.1, z) +
          (-cFun lam c₀ pt.2 - lam pt.2) * kernelN c₀ (pt.1, z)) * wTilde (z, pt.2)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
      · simp
      · intro z hz
        rw [Set.uIcc_of_le hx.1.le] at hz
        have hdiff := kernelN_pde_diff (c₀ := c₀)
          (mem_kernelTriangle_iff.2 ⟨hz.1, hz.2, hx.2.le⟩)
        dsimp only
        rw [hc_eq, hdiff, zero_mul]
    have hft_slice : ContinuousOn (fun z ↦ errorTildeF p f dₘ (z, pt.2)) (Icc (0 : ℝ) 1) :=
      hft_cont.comp (continuousOn_id.prodMk continuousOn_const) fun z hz ↦
        mem_qtClosed_iff.2 ⟨hz, Ioo_subset_Icc_self ht⟩
    have hft_inv := volterraBwd01_volterraFwd01_kernelM_eqOn (c₀ := c₀) hft_slice
      (Ioo_subset_Icc_self hx)
    have hint1 : IntervalIntegrable
        (fun z ↦ kernelN c₀ (pt.1, z) *
          volterraFwd01 (kernelM c₀) (fun ξ ↦ errorTildeF p f dₘ (ξ, pt.2)) z)
        volume 0 pt.1 := by
      have hV := continuousOn_volterraFwd01 hM_cont hft_slice
      have hc : ContinuousOn
          (fun z ↦ kernelN c₀ (pt.1, z) *
            volterraFwd01 (kernelM c₀) (fun ξ ↦ errorTildeF p f dₘ (ξ, pt.2)) z)
          (Icc (0 : ℝ) pt.1) :=
        ((contDiff_kernelN c₀).continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn.mul
          (hV.mono (Icc_subset_Icc_right hx.2.le))
      exact hc.intervalIntegrable_of_Icc hx.1.le
    have hint2 : IntervalIntegrable
        (fun z ↦ kernelN c₀ (pt.1, z) * (kernelM c₀ (z, 0) * errorTildeD0 p₀ d₀ dₘ pt.2))
        volume 0 pt.1 := by
      have hc : ContinuousOn
          (fun z ↦ kernelN c₀ (pt.1, z) * (kernelM c₀ (z, 0) * errorTildeD0 p₀ d₀ dₘ pt.2))
          (Icc (0 : ℝ) pt.1) :=
        (((contDiff_kernelN c₀).continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn).mul
          ((((contDiff_kernelM c₀).continuous.comp
            (continuous_id.prodMk continuous_const)).continuousOn).mul continuousOn_const)
      exact hc.intervalIntegrable_of_Icc hx.1.le
    have hR_sum : errorTildePsi (kernelM c₀) p p₀ f d₀ dₘ pt +
        (∫ z in (0 : ℝ)..pt.1,
          kernelN c₀ (pt.1, z) * errorTildePsi (kernelM c₀) p p₀ f d₀ dₘ (z, pt.2)) =
        errorTildeF p f dₘ pt + kernelN c₀ (pt.1, 0) * errorTildeD0 p₀ d₀ dₘ pt.2 := by
      have hcongr : (∫ z in (0 : ℝ)..pt.1,
            kernelN c₀ (pt.1, z) * errorTildePsi (kernelM c₀) p p₀ f d₀ dₘ (z, pt.2)) =
          (∫ z in (0 : ℝ)..pt.1, kernelN c₀ (pt.1, z) *
            volterraFwd01 (kernelM c₀) (fun ξ ↦ errorTildeF p f dₘ (ξ, pt.2)) z) +
          (∫ z in (0 : ℝ)..pt.1,
            kernelN c₀ (pt.1, z) * (kernelM c₀ (z, 0) * errorTildeD0 p₀ d₀ dₘ pt.2)) := by
        rw [← intervalIntegral.integral_add hint1 hint2]
        refine intervalIntegral.integral_congr fun z _ ↦ ?_
        rw [errorTildePsi_apply, volterraFwd01_apply]
        ring
      have hres0 := kernelN_resolvent_eq c₀
        (mem_kernelTriangle_iff.2 ⟨le_rfl, hx.1.le, hx.2.le⟩)
      have hd0_int : (∫ z in (0 : ℝ)..pt.1, kernelN c₀ (pt.1, z) *
          (kernelM c₀ (z, 0) * errorTildeD0 p₀ d₀ dₘ pt.2)) =
          (∫ z in (0 : ℝ)..pt.1, kernelN c₀ (pt.1, z) * kernelM c₀ (z, 0)) *
            errorTildeD0 p₀ d₀ dₘ pt.2 := by
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun z _ ↦ by ring
      rw [hcongr, hd0_int]
      have hV01 : volterraFwd01 (kernelM c₀) (fun ξ ↦ errorTildeF p f dₘ (ξ, pt.2)) pt.1 +
          ∫ z in (0 : ℝ)..pt.1, kernelN c₀ (pt.1, z) *
            volterraFwd01 (kernelM c₀) (fun ξ ↦ errorTildeF p f dₘ (ξ, pt.2)) z =
          errorTildeF p f dₘ pt := by
        simpa [volterraBwd01_apply] using hft_inv
      have hk_term : kernelM c₀ (pt.1, 0) * errorTildeD0 p₀ d₀ dₘ pt.2 +
          (∫ z in (0 : ℝ)..pt.1, kernelN c₀ (pt.1, z) * kernelM c₀ (z, 0)) *
            errorTildeD0 p₀ d₀ dₘ pt.2 =
          kernelN c₀ (pt.1, 0) * errorTildeD0 p₀ d₀ dₘ pt.2 := by
        linarith [congrArg (· * errorTildeD0 p₀ d₀ dₘ pt.2) hres0]
      have hfwd_eq : errorTildePsi (kernelM c₀) p p₀ f d₀ dₘ pt =
          volterraFwd01 (kernelM c₀) (fun ξ ↦ errorTildeF p f dₘ (ξ, pt.2)) pt.1 +
            kernelM c₀ (pt.1, 0) * errorTildeD0 p₀ d₀ dₘ pt.2 := by
        rw [errorTildePsi_apply, volterraFwd01_apply]
      linarith
    have hx_Icc : pt.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    have hdiag := kernelN_diag_sum (c₀ := c₀) hx_Icc
    have hp_n := partialSnd_kernelN_observerGainP_eq hp hx_Icc
    have hu0_eq : uTilde (0, pt.2) = wTilde (0, pt.2) := by
      dsimp only [uTilde]; rw [volterraBwd_zero_left]
    rw [hint_n, hc_eq, hdiag, hw_rob pt.2 ht] at hpde
    have hcoeff : (-kernelN c₀ (pt.1, 0) * (q + p₀ - kernelM c₀ (0, 0)) +
          partialSnd (kernelN c₀) (pt.1, 0)) * wTilde (0, pt.2) =
        -p pt.1 * uTilde (0, pt.2) := by
      rw [hu0_eq]; linarith [congrArg (· * wTilde (0, pt.2)) hp_n]
    dsimp only [uTilde] at hpde hcoeff ⊢
    linarith
  · intro t ht
    have hu0_t : uTilde (0, t) = wTilde (0, t) := volterraBwd_zero_left (kernelN c₀) wTilde t
    rw [spatialDeriv_volterraBwd_zero hN2 hw_c21 ht, hu0_t, kernelN_zero_zero, hw_rob t ht]
    ring
  · intro t ht
    change volterraBwd (kernelN c₀) wTilde (1, t) = d₁ t
    rw [volterraBwd_one_left_of_kernel_zero (fun _ hz ↦ kernelN_one_zero hz) t, hw_dir t ht]
  · intro x hx
    change volterraBwd (kernelN c₀) wTilde (x, 0) = u₀ x - uHat₀ x
    rw [volterraBwd_init_eq_of_eqOn_Ioo hw_init hx]
    exact volterraBwd01_volterraFwd01_kernelM_eqOn (hu₀.sub huHat₀) (Ioo_subset_Icc_self hx)

/-- **Lemma 4.3**: uniqueness of the inverse observer kernel `kernelN c₀`
solving `(31)`, two-sided Volterra inversion between `volterraFwd (kernelM c₀)` and
`volterraBwd (kernelN c₀)`, and equivalence between the state estimation error system `(26)` and
its target system `(28)`. -/
theorem lemma_4_3_error_equiv_target {lam d₀ d₁ dₘ u₀ uHat₀ p : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {c₀ q p₀ T : ℝ} (hp : IsObserverGainSol c₀ q p₀ p)
    (hlam : ContinuousOn lam (Icc (0 : ℝ) T)) (hf : ContinuousOn f (qtClosed T))
    (hd₀ : ContinuousOn d₀ (Icc (0 : ℝ) T)) (hdₘ : ContinuousOn dₘ (Icc (0 : ℝ) T))
    (hu₀ : ContinuousOn u₀ (Icc (0 : ℝ) 1)) (huHat₀ : ContinuousOn uHat₀ (Icc (0 : ℝ) 1)) :
    (IsKernelMTypeSolOn (-c₀) (-(c₀ / 2)) (kernelN c₀) ∧
      ∀ N : ℝ × ℝ → ℝ, IsKernelMTypeSolOn (-c₀) (-(c₀ / 2)) N →
        EqOn N (kernelN c₀) kernelTriangle) ∧
    (∀ uTilde : ℝ × ℝ → ℝ, IsErrorSol lam q p₀ p f d₀ d₁ dₘ u₀ uHat₀ uTilde T →
      IsErrorTargetSol (kernelM c₀) p lam c₀ q p₀ f d₀ d₁ dₘ u₀ uHat₀
          (volterraFwd (kernelM c₀) uTilde) T ∧
        EqOn (volterraBwd (kernelN c₀) (volterraFwd (kernelM c₀) uTilde)) uTilde (qtClosed T)) ∧
    (∀ wTilde : ℝ × ℝ → ℝ,
      IsErrorTargetSol (kernelM c₀) p lam c₀ q p₀ f d₀ d₁ dₘ u₀ uHat₀ wTilde T →
      let uTilde := volterraBwd (kernelN c₀) wTilde
      IsErrorSol lam q p₀ p f d₀ d₁ dₘ u₀ uHat₀ uTilde T ∧
        EqOn (volterraFwd (kernelM c₀) uTilde) wTilde (qtClosed T)) :=
  ⟨⟨kernelN_isKernelMTypeSolOn c₀, fun _ hN ↦ kernelN_unique_of_isKernelMTypeSolOn hN⟩,
    fun _ hu ↦ ⟨lemma_4_3_error_to_target hp hlam hf hdₘ hu,
      volterraBwd_volterraFwd_kernelM_eqOn (isC21On_iff.1 (isErrorSol_iff.1 hu).1).1⟩,
    fun _ hw ↦ lemma_4_3_target_to_error hp hlam hf hd₀ hdₘ hu₀ huHat₀ hw⟩

/-! ### 5. Theorem 4.4: State Estimation Error ISS and Boundary Trace Bound -/

/-- Explicit positive ISS gain constant for the state estimation error system `(26)`. -/
def errorISSConst (q p₀ cUnderVal σ pBar mBar nBar : ℝ) : ℝ :=
  let b := q + p₀ - mBar
  let Δ := cUnderVal - σ
  (1 + nBar) *
    max (1 + mBar)
      (max (1 / b + mBar / Δ)
        (max ((mBar + 1) / Δ) ((1 / b + mBar / Δ) * |p₀| + ((mBar + 1) / Δ) * pBar)))

theorem errorISSConst_def (q p₀ cUnderVal σ pBar mBar nBar : ℝ) :
    errorISSConst q p₀ cUnderVal σ pBar mBar nBar =
      (1 + nBar) *
        max (1 + mBar)
          (max (1 / (q + p₀ - mBar) + mBar / (cUnderVal - σ))
            (max ((mBar + 1) / (cUnderVal - σ))
              ((1 / (q + p₀ - mBar) + mBar / (cUnderVal - σ)) * |p₀| +
                ((mBar + 1) / (cUnderVal - σ)) * pBar))) := by rfl

theorem one_le_errorISSConst {q p₀ cUnderVal σ pBar mBar nBar : ℝ}
    (hm : 0 ≤ mBar) (hn : 0 ≤ nBar) :
    1 ≤ errorISSConst q p₀ cUnderVal σ pBar mBar nBar := by
  rw [errorISSConst_def]
  have h1 : 1 ≤ 1 + nBar := by linarith
  exact one_le_mul_of_one_le_of_one_le h1 (le_max_of_le_left (by linarith))

theorem errorISSConst_pos {q p₀ cUnderVal σ pBar mBar nBar : ℝ}
    (hm : 0 ≤ mBar) (hn : 0 ≤ nBar) :
    0 < errorISSConst q p₀ cUnderVal σ pBar mBar nBar :=
  lt_of_lt_of_le zero_lt_one (one_le_errorISSConst hm hn)

/-- **Theorem 4.4**: the state estimation error system `(26)` is ISS
in the spatial `L^∞(0, 1)` norm with respect to `f`, `dₘ`, `d₀`, and `d₁`. -/
theorem theorem_4_4_error_iss {lam d₀ d₁ dₘ u₀ uHat₀ p : ℝ → ℝ} {f uTilde : ℝ × ℝ → ℝ}
    {c₀ q p₀ σ T : ℝ} (hlam : IsAdmissibleLambda lam c₀)
    (hp₀ : IsAdmissibleObserverP0 c₀ q p₀) (hp : IsObserverGainSol c₀ q p₀ p)
    (hσ_pos : 0 < σ) (hσ_lt : σ < cUnder lam c₀) (hT : 0 < T)
    (hf : ContinuousOn f (qtClosed T)) (hd₀ : ContinuousOn d₀ (Icc (0 : ℝ) T))
    (hd₁ : ContinuousOn d₁ (Icc (0 : ℝ) T)) (hdₘ : ContinuousOn dₘ (Icc (0 : ℝ) T))
    (hu₀ : ContinuousOn u₀ (Icc (0 : ℝ) 1)) (huHat₀ : ContinuousOn uHat₀ (Icc (0 : ℝ) 1))
    (huTilde : IsErrorSol lam q p₀ p f d₀ d₁ dₘ u₀ uHat₀ uTilde T) :
    linfNorm01 (fun x ↦ uTilde (x, T)) ≤
      errorISSConst q p₀ (cUnder lam c₀) σ
        (intervalMaxNorm p) (kernelMaxNorm (kernelM c₀)) (kernelMaxNorm (kernelN c₀)) *
        (Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) +
          linfNormTime T dₘ + linfNormTime T d₀ + linfNormTime T d₁ + linfNormSpacetime T f) := by
  have hlamT : ContinuousOn lam (Icc (0 : ℝ) T) :=
    (isAdmissibleLambda_iff.1 hlam).1.mono fun _ ht ↦ ht.1
  have hM_cont : ContinuousOn (kernelM c₀) kernelTriangle :=
    (contDiff_kernelM c₀).continuous.continuousOn
  have hN_cont : ContinuousOn (kernelN c₀) kernelTriangle :=
    (contDiff_kernelN c₀).continuous.continuousOn
  have hu_cont : ContinuousOn uTilde (qtClosed T) := (isC21On_iff.1 (isErrorSol_iff.1 huTilde).1).1
  set wTilde := volterraFwd (kernelM c₀) uTilde
  have hw_sol : IsErrorTargetSol (kernelM c₀) p lam c₀ q p₀ f d₀ d₁ dₘ u₀ uHat₀ wTilde T :=
    lemma_4_3_error_to_target hp hlamT hf hdₘ huTilde
  have hw_cont : ContinuousOn wTilde (qtClosed T) :=
    (isC21On_iff.1 (isErrorTargetSol_iff.1 hw_sol).1).1
  have hwT_cont : ContinuousOn (fun x ↦ wTilde (x, T)) (Icc (0 : ℝ) 1) :=
    hw_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
      mem_qtClosed_iff.2 ⟨hx, ⟨hT.le, le_rfl⟩⟩
  have hinv_T : ∀ x ∈ Ioo (0 : ℝ) 1,
      uTilde (x, T) = volterraBwd01 (kernelN c₀) (fun z ↦ wTilde (z, T)) x := fun x hx ↦ by
    have hmem : (x, T) ∈ qtClosed T :=
      mem_qtClosed_iff.2 ⟨Ioo_subset_Icc_self hx, ⟨hT.le, le_rfl⟩⟩
    have h := (volterraBwd_volterraFwd_kernelM_eqOn (c₀ := c₀) hu_cont hmem).symm
    change uTilde (x, T) = volterraBwd (kernelN c₀) wTilde (x, T) at h
    rw [volterraBwd_apply] at h
    rw [h, volterraBwd01_apply]
  have hu_le_bwd : linfNorm01 (fun x ↦ uTilde (x, T)) ≤
      linfNorm01 (volterraBwd01 (kernelN c₀) (fun z ↦ wTilde (z, T))) :=
    linfNorm01_le_of_forall (linfNorm01_nonneg _) fun x hx ↦ by
      rw [hinv_T x hx]
      exact abs_le_linfNorm01_of_continuousOn (continuousOn_volterraBwd01 hN_cont hwT_cont)
        (Ioo_subset_Icc_self hx)
  have hbwd_le : linfNorm01 (volterraBwd01 (kernelN c₀) (fun z ↦ wTilde (z, T))) ≤
      (1 + kernelMaxNorm (kernelN c₀)) * linfNorm01 (fun x ↦ wTilde (x, T)) :=
    linfNorm01_volterraBwd01_le hN_cont hwT_cont
  have hp_cont : ContinuousOn p (Icc (0 : ℝ) 1) := (isObserverGainSol_iff.1 hp).1
  have hu0_diff : ContinuousOn (fun x ↦ u₀ x - uHat₀ x) (Icc (0 : ℝ) 1) := hu₀.sub huHat₀
  have hft_cont : ContinuousOn (errorTildeF p f dₘ) (qtClosed T) :=
    (hf.sub ((hp_cont.comp continuousOn_fst fun pt hpt ↦ (mem_qtClosed_iff.1 hpt).1).mul
      (hdₘ.comp continuousOn_snd fun pt hpt ↦ (mem_qtClosed_iff.1 hpt).2))).congr
      fun pt _ ↦ errorTildeF_def p f dₘ pt
  have hd0_cont : ContinuousOn (errorTildeD0 p₀ d₀ dₘ) (Icc (0 : ℝ) T) :=
    (hd₀.add (continuousOn_const.mul hdₘ)).congr fun t _ ↦ errorTildeD0_def p₀ d₀ dₘ t
  have hpsi_cont : ContinuousOn (errorTildePsi (kernelM c₀) p p₀ f d₀ dₘ) (qtClosed T) := by
    rw [errorTildePsi_eq_targetPsi]
    exact continuousOn_targetPsi hM_cont hft_cont hd0_cont
  have hw0_cont : ContinuousOn (volterraFwd01 (kernelM c₀) (fun x ↦ u₀ x - uHat₀ x)) (Icc 0 1) :=
    continuousOn_volterraFwd01 hM_cont hu0_diff
  rw [isErrorTargetSol_def] at hw_sol
  have hiss := robinDirichletTarget_iss_le hT hp₀.robin_param_pos hσ_pos hσ_lt
    (fun _ ht ↦ hlam.cUnder_le ht.1.le) hpsi_cont hd0_cont hd₁ hw0_cont hw_sol
  have hw0_le := linfNorm01_volterraFwd01_le hM_cont hu0_diff
  have hd0_le := linfNormTime_errorTildeD0_le (p₀ := p₀) hd₀ hdₘ
  have hpsi_le := linfNormSpacetime_errorTildePsi_le (p₀ := p₀) hM_cont hp_cont hf hd₀ hdₘ
  set pBar := intervalMaxNorm p
  set mBar := kernelMaxNorm (kernelM c₀)
  set nBar := kernelMaxNorm (kernelN c₀)
  have hm_eq : kernelM c₀ (0, 0) = mBar :=
    (kernelMaxNorm_kernelM_eq_eval_zero (isAdmissibleLambda_iff.1 hlam).2.2.1.le).symm
  set b := q + p₀ - mBar
  set Δ := cUnder lam c₀ - σ
  have hb_pos : 0 < b := by simpa [b, hm_eq] using hp₀.robin_param_pos
  have hΔ_pos : 0 < Δ := sub_pos.2 hσ_lt
  have hinv_b_nn : 0 ≤ 1 / b := div_nonneg zero_le_one hb_pos.le
  have hinv_Δ_nn : 0 ≤ 1 / Δ := div_nonneg zero_le_one hΔ_pos.le
  have hcomb_w : linfNorm01 (fun x ↦ wTilde (x, T)) ≤
      (1 + mBar) * (Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x)) +
        ((1 / b + mBar / Δ) * |p₀| + ((mBar + 1) / Δ) * pBar) * linfNormTime T dₘ +
        (1 / b + mBar / Δ) * linfNormTime T d₀ + 1 * linfNormTime T d₁ +
        ((mBar + 1) / Δ) * linfNormSpacetime T f := by
    have h1 : Real.exp (-σ * T) *
        linfNorm01 (volterraFwd01 (kernelM c₀) (fun x ↦ u₀ x - uHat₀ x)) ≤
        (1 + mBar) * (Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x)) := by
      have h := mul_le_mul_of_nonneg_left hw0_le (Real.exp_nonneg (-σ * T))
      linarith
    have h2 : (1 / b) * linfNormTime T (errorTildeD0 p₀ d₀ dₘ) ≤
        (1 / b) * (linfNormTime T d₀ + |p₀| * linfNormTime T dₘ) :=
      mul_le_mul_of_nonneg_left hd0_le hinv_b_nn
    have h3 : (1 / Δ) * linfNormSpacetime T (errorTildePsi (kernelM c₀) p p₀ f d₀ dₘ) ≤
        (1 / Δ) * (mBar * (linfNormTime T d₀ + |p₀| * linfNormTime T dₘ) +
          (mBar + 1) * (linfNormSpacetime T f + pBar * linfNormTime T dₘ)) :=
      mul_le_mul_of_nonneg_left hpsi_le hinv_Δ_nn
    rw [hm_eq] at hiss
    calc linfNorm01 (fun x ↦ wTilde (x, T))
        ≤ Real.exp (-σ * T) *
            linfNorm01 (volterraFwd01 (kernelM c₀) (fun x ↦ u₀ x - uHat₀ x)) +
            (1 / b) * linfNormTime T (errorTildeD0 p₀ d₀ dₘ) + linfNormTime T d₁ +
            (1 / Δ) * linfNormSpacetime T (errorTildePsi (kernelM c₀) p p₀ f d₀ dₘ) := hiss
      _ ≤ (1 + mBar) * (Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x)) +
            (1 / b) * (linfNormTime T d₀ + |p₀| * linfNormTime T dₘ) + linfNormTime T d₁ +
            (1 / Δ) * (mBar * (linfNormTime T d₀ + |p₀| * linfNormTime T dₘ) +
              (mBar + 1) * (linfNormSpacetime T f + pBar * linfNormTime T dₘ)) := by linarith
      _ = (1 + mBar) * (Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x)) +
            ((1 / b + mBar / Δ) * |p₀| + ((mBar + 1) / Δ) * pBar) * linfNormTime T dₘ +
            (1 / b + mBar / Δ) * linfNormTime T d₀ + 1 * linfNormTime T d₁ +
            ((mBar + 1) / Δ) * linfNormSpacetime T f := by ring
  set Kmax := max (1 + mBar)
    (max (1 / b + mBar / Δ)
      (max ((mBar + 1) / Δ) ((1 / b + mBar / Δ) * |p₀| + ((mBar + 1) / Δ) * pBar)))
  have hc0 : 1 + mBar ≤ Kmax := le_max_left _ _
  have hcd0 : 1 / b + mBar / Δ ≤ Kmax := (le_max_left _ _).trans (le_max_right _ _)
  have hcf : (mBar + 1) / Δ ≤ Kmax :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hcdm : (1 / b + mBar / Δ) * |p₀| + ((mBar + 1) / Δ) * pBar ≤ Kmax :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h1K : 1 ≤ Kmax := (by linarith [kernelMaxNorm_nonneg (kernelM c₀)] : 1 ≤ 1 + mBar).trans hc0
  have hn_nn : 0 ≤ 1 + nBar := by linarith [kernelMaxNorm_nonneg (kernelN c₀)]
  have hu0_nn : 0 ≤ Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) :=
    mul_nonneg (Real.exp_nonneg _) (linfNorm01_nonneg _)
  have hdm_nn : 0 ≤ linfNormTime T dₘ := linfNormTime_nonneg T dₘ
  have hd0_nn : 0 ≤ linfNormTime T d₀ := linfNormTime_nonneg T d₀
  have hd1_nn : 0 ≤ linfNormTime T d₁ := linfNormTime_nonneg T d₁
  have hf_nn : 0 ≤ linfNormSpacetime T f := linfNormSpacetime_nonneg T f
  rw [errorISSConst_def]
  calc linfNorm01 (fun x ↦ uTilde (x, T))
      ≤ (1 + nBar) * linfNorm01 (fun x ↦ wTilde (x, T)) := hu_le_bwd.trans hbwd_le
    _ ≤ (1 + nBar) *
          (Kmax * (Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x)) +
            Kmax * linfNormTime T dₘ + Kmax * linfNormTime T d₀ + Kmax * linfNormTime T d₁ +
            Kmax * linfNormSpacetime T f) := by
        have ht0 := mul_le_mul_of_nonneg_right hc0 hu0_nn
        have htm := mul_le_mul_of_nonneg_right hcdm hdm_nn
        have htd0 := mul_le_mul_of_nonneg_right hcd0 hd0_nn
        have htd1 := mul_le_mul_of_nonneg_right h1K hd1_nn
        have htf := mul_le_mul_of_nonneg_right hcf hf_nn
        exact mul_le_mul_of_nonneg_left (by linarith) hn_nn
    _ = (1 + nBar) * Kmax *
          (Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) +
            linfNormTime T dₘ + linfNormTime T d₀ + linfNormTime T d₁ +
            linfNormSpacetime T f) := by ring

/-- Pointwise trace bound `|uTilde(0, t)|` for all `t ∈ [0, T]` deduced from Theorem 4.4 and
horizon monotonicity. -/
theorem abs_error_zero_le_of_isErrorSol {lam d₀ d₁ dₘ u₀ uHat₀ p : ℝ → ℝ}
    {f uTilde : ℝ × ℝ → ℝ} {c₀ q p₀ σ T : ℝ} (hlam : IsAdmissibleLambda lam c₀)
    (hp₀ : IsAdmissibleObserverP0 c₀ q p₀) (hp : IsObserverGainSol c₀ q p₀ p)
    (hσ_pos : 0 < σ) (hσ_lt : σ < cUnder lam c₀) (hT : 0 < T)
    (hf : ContinuousOn f (qtClosed T)) (hd₀ : ContinuousOn d₀ (Icc (0 : ℝ) T))
    (hd₁ : ContinuousOn d₁ (Icc (0 : ℝ) T)) (hdₘ : ContinuousOn dₘ (Icc (0 : ℝ) T))
    (hu₀ : ContinuousOn u₀ (Icc (0 : ℝ) 1)) (huHat₀ : ContinuousOn uHat₀ (Icc (0 : ℝ) 1))
    (huTilde : IsErrorSol lam q p₀ p f d₀ d₁ dₘ u₀ uHat₀ uTilde T)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    |uTilde (0, t)| ≤
      errorISSConst q p₀ (cUnder lam c₀) σ
        (intervalMaxNorm p) (kernelMaxNorm (kernelM c₀)) (kernelMaxNorm (kernelN c₀)) *
        (Real.exp (-σ * t) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) +
          linfNormTime T dₘ + linfNormTime T d₀ + linfNormTime T d₁ + linfNormSpacetime T f) := by
  have hu_c21 := (isErrorSol_iff.1 huTilde).1
  have hu_cont : ContinuousOn uTilde (qtClosed T) := (isC21On_iff.1 hu_c21).1
  have hC3_pos : 1 ≤ errorISSConst q p₀ (cUnder lam c₀) σ
      (intervalMaxNorm p) (kernelMaxNorm (kernelM c₀)) (kernelMaxNorm (kernelN c₀)) :=
    one_le_errorISSConst (kernelMaxNorm_nonneg _) (kernelMaxNorm_nonneg _)
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hu_init := (isErrorSol_iff.1 huTilde).2.2.2.2
    have hu0_eq := eqOn_Icc_of_eqOn_Ioo_init hT.le hu_cont (hu₀.sub huHat₀) hu_init 0
      ⟨le_rfl, zero_le_one⟩
    have h0 : |uTilde (0, 0)| ≤ linfNorm01 (fun x ↦ u₀ x - uHat₀ x) := by
      rw [hu0_eq]
      exact abs_le_linfNorm01_of_continuousOn (hu₀.sub huHat₀) ⟨le_rfl, zero_le_one⟩
    have hnn : 0 ≤ linfNorm01 (fun x ↦ u₀ x - uHat₀ x) + linfNormTime T dₘ +
        linfNormTime T d₀ + linfNormTime T d₁ + linfNormSpacetime T f := by
      have h1 := linfNorm01_nonneg (fun x ↦ u₀ x - uHat₀ x)
      have h2 := linfNormTime_nonneg T dₘ
      have h3 := linfNormTime_nonneg T d₀
      have h4 := linfNormTime_nonneg T d₁
      have h5 := linfNormSpacetime_nonneg T f
      linarith
    have hle1 : |uTilde (0, 0)| ≤
        linfNorm01 (fun x ↦ u₀ x - uHat₀ x) + linfNormTime T dₘ +
          linfNormTime T d₀ + linfNormTime T d₁ + linfNormSpacetime T f := by
      have h2 := linfNormTime_nonneg T dₘ
      have h3 := linfNormTime_nonneg T d₀
      have h4 := linfNormTime_nonneg T d₁
      have h5 := linfNormSpacetime_nonneg T f
      linarith
    calc |uTilde (0, 0)|
        ≤ 1 * (linfNorm01 (fun x ↦ u₀ x - uHat₀ x) + linfNormTime T dₘ +
            linfNormTime T d₀ + linfNormTime T d₁ + linfNormSpacetime T f) := by simpa using hle1
      _ ≤ errorISSConst q p₀ (cUnder lam c₀) σ
            (intervalMaxNorm p) (kernelMaxNorm (kernelM c₀)) (kernelMaxNorm (kernelN c₀)) *
            (Real.exp (-σ * 0) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) +
              linfNormTime T dₘ + linfNormTime T d₀ + linfNormTime T d₁ +
              linfNormSpacetime T f) := by
          simpa using mul_le_mul_of_nonneg_right hC3_pos hnn
  · have hsub_q : qtClosed t ⊆ qtClosed T := qtClosed_mono ht.2
    have hsub_t : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2
    have hiss := theorem_4_4_error_iss hlam hp₀ hp hσ_pos hσ_lt ht_pos (hf.mono hsub_q)
      (hd₀.mono hsub_t) (hd₁.mono hsub_t) (hdₘ.mono hsub_t) hu₀ huHat₀ (huTilde.mono ht.2)
    have hslice_cont : ContinuousOn (fun x ↦ uTilde (x, t)) (Icc (0 : ℝ) 1) :=
      hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
        mem_qtClosed_iff.2 ⟨hx, ht⟩
    have hpt := abs_le_linfNorm01_of_continuousOn hslice_cont ⟨le_rfl, zero_le_one⟩
    have hdm := linfNormTime_mono ht.2 hdₘ
    have hd0 := linfNormTime_mono ht.2 hd₀
    have hd1 := linfNormTime_mono ht.2 hd₁
    have hfm := linfNormSpacetime_mono ht.2 hf
    have hC_nn : 0 ≤ errorISSConst q p₀ (cUnder lam c₀) σ
        (intervalMaxNorm p) (kernelMaxNorm (kernelM c₀)) (kernelMaxNorm (kernelN c₀)) :=
      (zero_le_one.trans hC3_pos)
    exact hpt.trans (hiss.trans (mul_le_mul_of_nonneg_left (by linarith) hC_nn))

/-- Comparison-function (`ODE.IsClassKL` / `ODE.IsClassK`) formulation of Theorem 4.4 uniform over
all horizons `T > 0`. -/
theorem theorem_4_4_error_iss_classKL {lam p : ℝ → ℝ} {c₀ q p₀ : ℝ}
    (hlam : IsAdmissibleLambda lam c₀) (hp₀ : IsAdmissibleObserverP0 c₀ q p₀)
    (hp : IsObserverGainSol c₀ q p₀ p) :
    ∃ (β : ℝ → ℝ → ℝ) (γ₀ γ₁ γ₂ γ₃ : ℝ → ℝ),
      ODE.IsClassKL β ∧ ODE.IsClassK γ₀ ∧ ODE.IsClassK γ₁ ∧
      ODE.IsClassK γ₂ ∧ ODE.IsClassK γ₃ ∧
      ∀ {T : ℝ}, 0 < T → ∀ {d₀ d₁ dₘ u₀ uHat₀ : ℝ → ℝ} {f uTilde : ℝ × ℝ → ℝ},
        ContinuousOn f (qtClosed T) → ContinuousOn d₀ (Icc (0 : ℝ) T) →
        ContinuousOn d₁ (Icc (0 : ℝ) T) → ContinuousOn dₘ (Icc (0 : ℝ) T) →
        ContinuousOn u₀ (Icc (0 : ℝ) 1) → ContinuousOn uHat₀ (Icc (0 : ℝ) 1) →
        IsErrorSol lam q p₀ p f d₀ d₁ dₘ u₀ uHat₀ uTilde T →
        linfNorm01 (fun x ↦ uTilde (x, T)) ≤
          β (linfNorm01 (fun x ↦ u₀ x - uHat₀ x)) T +
            γ₀ (linfNormTime T dₘ) + γ₁ (linfNormTime T d₀) +
            γ₂ (linfNormTime T d₁) + γ₃ (linfNormSpacetime T f) := by
  set σ : ℝ := cUnder lam c₀ / 2
  have hc_pos : 0 < cUnder lam c₀ := hlam.cUnder_pos
  have hσ_pos : 0 < σ := half_pos hc_pos
  have hσ_lt : σ < cUnder lam c₀ := half_lt_self hc_pos
  set C3 : ℝ := errorISSConst q p₀ (cUnder lam c₀) σ
    (intervalMaxNorm p) (kernelMaxNorm (kernelM c₀)) (kernelMaxNorm (kernelN c₀))
  have hC3_pos : 0 < C3 := errorISSConst_pos (kernelMaxNorm_nonneg _) (kernelMaxNorm_nonneg _)
  refine ⟨fun r t ↦ C3 * r * Real.exp (-σ * t),
    fun r ↦ C3 * r, fun r ↦ C3 * r, fun r ↦ C3 * r, fun r ↦ C3 * r,
    ODE.isClassKL_mul_exp hC3_pos hσ_pos, ODE.isClassK_mul_left hC3_pos,
    ODE.isClassK_mul_left hC3_pos, ODE.isClassK_mul_left hC3_pos,
    ODE.isClassK_mul_left hC3_pos,
    fun {T} hT {d₀ d₁ dₘ u₀ uHat₀ f uTilde} hf hd₀ hd₁ hdₘ hu₀ huHat₀ huTilde ↦ ?_⟩
  have hbd := theorem_4_4_error_iss hlam hp₀ hp hσ_pos hσ_lt hT hf hd₀ hd₁ hdₘ hu₀ huHat₀ huTilde
  linarith

/-! ### 6. Lemma 5.1: Observer-to-Target Backstepping Equivalence -/

/-- Forward direction of Lemma 5.1: if `uHat` solves the observer `(21)` under output feedback
control `(33)`, then `wHat := volterraFwd (kernelK c₀ q) uHat` solves the observer target system
`(35)` driven by `uTilde := u - uHat`. -/
theorem lemma_5_1_observer_to_target {lam p dₘ uHat₀ : ℝ → ℝ} {u uHat : ℝ × ℝ → ℝ} {c₀ q p₀ T : ℝ}
    (hp : ContinuousOn p (Icc (0 : ℝ) 1)) (hlam : ContinuousOn lam (Icc (0 : ℝ) T))
    (hdₘ : ContinuousOn dₘ (Icc (0 : ℝ) T))
    (hu0 : ContinuousOn (fun t ↦ u (0, t)) (Ioo (0 : ℝ) T))
    (huHat : IsObserverSol lam q p₀ p dₘ uHat₀ (outputFeedbackLaw (kernelK c₀ q) uHat) u uHat T) :
    IsObserverTargetSol (kernelK c₀ q) p lam c₀ q p₀ dₘ uHat₀
      (fun pt ↦ u pt - uHat pt) (volterraFwd (kernelK c₀ q) uHat) T := by
  rw [isObserverSol_iff] at huHat
  obtain ⟨huHat_c21, huHat_pde, huHat_rob, huHat_dir, huHat_init⟩ := huHat
  have hK2 : ContDiff ℝ 2 (kernelK c₀ q) := (contDiff_kernelK c₀ q).of_le (by simp)
  have huHat_cont : ContinuousOn uHat (qtClosed T) := (isC21On_iff.1 huHat_c21).1
  let R : ℝ × ℝ → ℝ := fun pt ↦ p pt.1 * (observerOutput dₘ u pt.2 - uHat (0, pt.2))
  have hR_cont : ContinuousOn R (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) := by
    have hp_prod : ContinuousOn (fun pt : ℝ × ℝ ↦ p pt.1) (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) :=
      hp.comp continuousOn_fst fun _ hpt ↦ hpt.1
    have hu0_prod : ContinuousOn (fun pt : ℝ × ℝ ↦ u (0, pt.2))
        (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) :=
      hu0.comp continuousOn_snd fun _ hpt ↦ hpt.2
    have hdm_prod : ContinuousOn (fun pt : ℝ × ℝ ↦ dₘ pt.2) (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) :=
      hdₘ.comp continuousOn_snd fun _ hpt ↦ Ioo_subset_Icc_self hpt.2
    have huH0_prod : ContinuousOn (fun pt : ℝ × ℝ ↦ uHat (0, pt.2))
        (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) :=
      huHat_cont.comp (continuousOn_const.prodMk continuousOn_snd) fun _ hpt ↦
        mem_qtClosed_iff.2 ⟨⟨le_rfl, zero_le_one⟩, Ioo_subset_Icc_self hpt.2⟩
    exact hp_prod.mul (((hu0_prod.add hdm_prod).sub huH0_prod).congr fun pt _ ↦ by
      rw [observerOutput_apply]; rfl)
  have hwHat_c21 : IsC21On (volterraFwd (kernelK c₀ q) uHat) T :=
    isC21On_volterraFwd_of_pde hK2 huHat_c21 hlam hR_cont huHat_pde
  rw [isObserverTargetSol_iff]
  refine ⟨hwHat_c21, ?_, ?_, ?_, ?_⟩
  · intro pt hpt
    obtain ⟨hx, ht⟩ := mem_qtOpen_iff.1 hpt
    have hpde := volterraFwd_pde_eq (α' := fun t ↦ -cFun lam c₀ t) hK2 huHat_c21 hlam hR_cont
      huHat_pde pt hpt
    have hc_eq : lam pt.2 - -cFun lam c₀ pt.2 = c₀ := by rw [cFun_apply]; ring
    have hint_k : (∫ z in (0 : ℝ)..pt.1,
        (partialSnd (partialSnd (kernelK c₀ q)) (pt.1, z) -
          partialFst (partialFst (kernelK c₀ q)) (pt.1, z) +
          (lam pt.2 - -cFun lam c₀ pt.2) * kernelK c₀ q (pt.1, z)) * uHat (z, pt.2)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
      · simp
      · intro z hz
        rw [Set.uIcc_of_le hx.1.le] at hz
        have hdiff := kernelK_pde_diff (c₀ := c₀) (q := q)
          (mem_kernelTriangle_iff.2 ⟨hz.1, hz.2, hx.2.le⟩)
        dsimp only
        rw [hc_eq, hdiff, zero_mul]
    have hdiag := kernelK_diag_sum (c₀ := c₀) (q := q) (Ioo_subset_Icc_self hx)
    have hrob_k := kernelK_robin_zero (c₀ := c₀) (q := q) (Ioo_subset_Icc_self hx)
    have hint_R : (∫ z in (0 : ℝ)..pt.1, kernelK c₀ q (pt.1, z) * R (z, pt.2)) =
        (∫ z in (0 : ℝ)..pt.1, kernelK c₀ q (pt.1, z) * p z) *
          (dₘ pt.2 + (u (0, pt.2) - uHat (0, pt.2))) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      dsimp only [R]
      rw [observerOutput_apply]
      ring
    rw [hint_k, hc_eq, hdiag, hrob_k, huHat_rob pt.2 ht, hint_R] at hpde
    rw [observerBrevePsi_eq_observerKp_mul, observerKp_apply]
    dsimp only [R] at hpde
    rw [observerOutput_apply] at hpde
    linarith
  · intro t ht
    rw [spatialDeriv_volterraFwd_zero hK2 huHat_c21 ht, volterraFwd_zero_left,
      kernelK_zero_zero, zero_mul, sub_zero, huHat_rob t ht, observerOutput_apply]
    ring
  · intro t ht
    rw [volterraFwd_one_left, huHat_dir t ht, outputFeedbackLaw_apply, sub_self]
  · intro x hx
    exact volterraFwd_init_eq_of_eqOn_Ioo huHat_init hx

/-- Backward direction of Lemma 5.1: if `wHat` solves the observer target system `(35)` and the
trace coupling `uTilde(0, t) = u(0, t) - wHat(0, t)` holds on `(0, T)`, then
`uHat := volterraBwd (kernelL c₀ q) wHat` solves `(21)` under `(33)` and
`volterraFwd (kernelK c₀ q) uHat = wHat` on `\overline{Q}_T`. -/
theorem lemma_5_1_target_to_observer {lam p dₘ uHat₀ : ℝ → ℝ} {u uTilde wHat : ℝ × ℝ → ℝ}
    {c₀ q p₀ T : ℝ} (hp : ContinuousOn p (Icc (0 : ℝ) 1))
    (hlam : ContinuousOn lam (Icc (0 : ℝ) T)) (hdₘ : ContinuousOn dₘ (Icc (0 : ℝ) T))
    (huHat₀ : ContinuousOn uHat₀ (Icc (0 : ℝ) 1))
    (huTilde0 : ContinuousOn (fun t ↦ uTilde (0, t)) (Ioo (0 : ℝ) T))
    (huTilde_trace : ∀ t ∈ Ioo (0 : ℝ) T, uTilde (0, t) = u (0, t) - wHat (0, t))
    (hwHat : IsObserverTargetSol (kernelK c₀ q) p lam c₀ q p₀ dₘ uHat₀ uTilde wHat T) :
    let uHat := volterraBwd (kernelL c₀ q) wHat
    IsObserverSol lam q p₀ p dₘ uHat₀ (outputFeedbackLaw (kernelK c₀ q) uHat) u uHat T ∧
      EqOn (volterraFwd (kernelK c₀ q) uHat) wHat (qtClosed T) := by
  intro uHat
  rw [isObserverTargetSol_iff] at hwHat
  obtain ⟨hwHat_c21, hwHat_pde, hwHat_rob, hwHat_dir, hwHat_init⟩ := hwHat
  have hK_cont : ContinuousOn (kernelK c₀ q) kernelTriangle :=
    (contDiff_kernelK c₀ q).continuous.continuousOn
  have hL2 : ContDiff ℝ 2 (kernelL c₀ q) := (contDiff_kernelL c₀ q).of_le (by simp)
  let R : ℝ × ℝ → ℝ := fun pt ↦
    observerBrevePsi (kernelK c₀ q) p p₀ dₘ pt +
      observerKp (kernelK c₀ q) p p₀ pt.1 * uTilde (0, pt.2)
  have hKp_cont : ContinuousOn (observerKp (kernelK c₀ q) p p₀) (Icc (0 : ℝ) 1) := by
    have hV := continuousOn_volterraFwd01 hK_cont hp
    have hk0 : ContinuousOn (fun x : ℝ ↦ kernelK c₀ q (x, 0)) (Icc (0 : ℝ) 1) :=
      (contDiff_kernelK c₀ q).continuous.comp (continuous_id.prodMk continuous_const)
      |>.continuousOn
    exact (hV.sub (continuousOn_const.mul hk0)).congr fun x _ ↦ by
      change observerKp (kernelK c₀ q) p p₀ x =
        volterraFwd01 (kernelK c₀ q) p x - p₀ * kernelK c₀ q (x, 0)
      rw [observerKp_apply, volterraFwd01_apply]
      ring
  have hR_cont : ContinuousOn R (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) := by
    have hKp_prod : ContinuousOn (fun pt : ℝ × ℝ ↦ observerKp (kernelK c₀ q) p p₀ pt.1)
        (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) :=
      hKp_cont.comp continuousOn_fst fun _ hpt ↦ hpt.1
    have hdm_prod : ContinuousOn (fun pt : ℝ × ℝ ↦ dₘ pt.2) (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) :=
      hdₘ.comp continuousOn_snd fun _ hpt ↦ Ioo_subset_Icc_self hpt.2
    have huT_prod : ContinuousOn (fun pt : ℝ × ℝ ↦ uTilde (0, pt.2))
        (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) :=
      huTilde0.comp continuousOn_snd fun _ hpt ↦ hpt.2
    exact ((hKp_prod.mul hdm_prod).add (hKp_prod.mul huT_prod)).congr fun pt _ ↦ by
      dsimp only [R]; rw [observerBrevePsi_eq_observerKp_mul]; rfl
  have hα : ContinuousOn (fun t ↦ -cFun lam c₀ t) (Icc (0 : ℝ) T) :=
    (continuousOn_const.sub hlam).neg.congr fun t _ ↦ by rw [cFun_apply]; rfl
  have hw_pde' : ∀ pt ∈ qtOpen T,
      partialSnd wHat pt =
        partialFst (partialFst wHat) pt + (-cFun lam c₀ pt.2) * wHat pt + R pt :=
    fun pt hpt ↦ by dsimp only [R]; linarith [hwHat_pde pt hpt]
  have huHat_c21 : IsC21On uHat T := isC21On_volterraBwd_of_pde hL2 hwHat_c21 hα hR_cont hw_pde'
  have hinv_qt : EqOn (volterraFwd (kernelK c₀ q) uHat) wHat (qtClosed T) :=
    volterraFwd_volterraBwd_kernelL_eqOn (isC21On_iff.1 hwHat_c21).1
  refine ⟨?_, hinv_qt⟩
  rw [isObserverSol_iff]
  refine ⟨huHat_c21, ?_, ?_, ?_, ?_⟩
  · intro pt hpt
    obtain ⟨hx, ht⟩ := mem_qtOpen_iff.1 hpt
    have hpde := volterraBwd_pde_eq (α' := lam) hL2 hwHat_c21 hα hR_cont hw_pde' pt hpt
    have hc_eq : -cFun lam c₀ pt.2 - lam pt.2 = -c₀ := by rw [cFun_apply]; ring
    have hint_l : (∫ z in (0 : ℝ)..pt.1,
        (partialSnd (partialSnd (kernelL c₀ q)) (pt.1, z) -
          partialFst (partialFst (kernelL c₀ q)) (pt.1, z) +
          (-cFun lam c₀ pt.2 - lam pt.2) * kernelL c₀ q (pt.1, z)) * wHat (z, pt.2)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
      · simp
      · intro z hz
        rw [Set.uIcc_of_le hx.1.le] at hz
        have hdiff := kernelL_pde_diff (c₀ := c₀) (q := q)
          (mem_kernelTriangle_iff.2 ⟨hz.1, hz.2, hx.2.le⟩)
        dsimp only
        rw [hc_eq, hdiff, zero_mul]
    have hp_inv := volterraBwd01_volterraFwd01_eqOn (c₀ := c₀) (q := q) hp (Ioo_subset_Icc_self hx)
    have hres0 := kernelL_resolvent_eq c₀ q
      (mem_kernelTriangle_iff.2 ⟨le_rfl, hx.1.le, hx.2.le⟩)
    have hI_fwd : IntervalIntegrable
        (fun z ↦ kernelL c₀ q (pt.1, z) * volterraFwd01 (kernelK c₀ q) p z) volume 0 pt.1 := by
      have hc : ContinuousOn
          (fun z ↦ kernelL c₀ q (pt.1, z) * volterraFwd01 (kernelK c₀ q) p z) (Icc (0 : ℝ) pt.1) :=
        ((contDiff_kernelL c₀ q).continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn.mul
          ((continuousOn_volterraFwd01 hK_cont hp).mono (Icc_subset_Icc_right hx.2.le))
      exact hc.intervalIntegrable_of_Icc hx.1.le
    have hI_k0 : IntervalIntegrable
        (fun z ↦ p₀ * (kernelL c₀ q (pt.1, z) * kernelK c₀ q (z, 0))) volume 0 pt.1 := by
      have hc : ContinuousOn (fun z ↦ p₀ * (kernelL c₀ q (pt.1, z) * kernelK c₀ q (z, 0)))
          (Icc (0 : ℝ) pt.1) :=
        continuousOn_const.mul
          (((contDiff_kernelL c₀ q).continuous.comp
            (continuous_const.prodMk continuous_id)).continuousOn.mul
            ((contDiff_kernelK c₀ q).continuous.comp
              (continuous_id.prodMk continuous_const)).continuousOn)
      exact hc.intervalIntegrable_of_Icc hx.1.le
    have hKp_int : observerKp (kernelK c₀ q) p p₀ pt.1 +
        (∫ z in (0 : ℝ)..pt.1, kernelL c₀ q (pt.1, z) * observerKp (kernelK c₀ q) p p₀ z) +
        p₀ * kernelL c₀ q (pt.1, 0) = p pt.1 := by
      have hsplit : (∫ z in (0 : ℝ)..pt.1,
            kernelL c₀ q (pt.1, z) * observerKp (kernelK c₀ q) p p₀ z) =
          (∫ z in (0 : ℝ)..pt.1, kernelL c₀ q (pt.1, z) * volterraFwd01 (kernelK c₀ q) p z) -
            p₀ * ∫ z in (0 : ℝ)..pt.1, kernelL c₀ q (pt.1, z) * kernelK c₀ q (z, 0) := by
        rw [← intervalIntegral.integral_const_mul p₀, ← intervalIntegral.integral_sub hI_fwd hI_k0]
        refine intervalIntegral.integral_congr fun z _ ↦ ?_
        rw [observerKp_apply, volterraFwd01_apply]
        ring
      have hV : volterraFwd01 (kernelK c₀ q) p pt.1 +
          ∫ z in (0 : ℝ)..pt.1, kernelL c₀ q (pt.1, z) * volterraFwd01 (kernelK c₀ q) p z =
          p pt.1 := by
        simpa [volterraBwd01_apply] using hp_inv
      have hKp0 : observerKp (kernelK c₀ q) p p₀ pt.1 =
          volterraFwd01 (kernelK c₀ q) p pt.1 - p₀ * kernelK c₀ q (pt.1, 0) := by
        rw [observerKp_apply, volterraFwd01_apply]
        ring
      rw [hsplit, hKp0]
      linarith [congrArg (p₀ * ·) hres0]
    have hR_factor : (∫ z in (0 : ℝ)..pt.1, kernelL c₀ q (pt.1, z) * R (z, pt.2)) =
        (∫ z in (0 : ℝ)..pt.1, kernelL c₀ q (pt.1, z) * observerKp (kernelK c₀ q) p p₀ z) *
          (dₘ pt.2 + uTilde (0, pt.2)) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      dsimp only [R]
      rw [observerBrevePsi_eq_observerKp_mul]
      ring
    have hR_pt : R pt = observerKp (kernelK c₀ q) p p₀ pt.1 * (dₘ pt.2 + uTilde (0, pt.2)) := by
      dsimp only [R]
      rw [observerBrevePsi_eq_observerKp_mul]
      ring
    have hdiag := kernelL_diag_sum (c₀ := c₀) (q := q) (Ioo_subset_Icc_self hx)
    have hrob_l := kernelL_robin_zero (c₀ := c₀) (q := q) (Ioo_subset_Icc_self hx)
    have huH0_eq : uHat (0, pt.2) = wHat (0, pt.2) := by
      dsimp only [uHat]; rw [volterraBwd_zero_left]
    rw [hint_l, hc_eq, hdiag, hrob_l, hwHat_rob pt.2 ht, hR_factor, hR_pt] at hpde
    have htr := huTilde_trace pt.2 ht
    have hcoeff := congrArg (· * (dₘ pt.2 + uTilde (0, pt.2))) hKp_int
    dsimp only [uHat] at hpde huH0_eq ⊢
    rw [observerOutput_apply, huH0_eq]
    have hcomb_out : u (0, pt.2) + dₘ pt.2 - wHat (0, pt.2) = dₘ pt.2 + uTilde (0, pt.2) := by
      linarith
    rw [hcomb_out]
    linarith
  · intro t ht
    have huHat0_t : uHat (0, t) = wHat (0, t) := volterraBwd_zero_left (kernelL c₀ q) wHat t
    rw [spatialDeriv_volterraBwd_zero hL2 hwHat_c21 ht, huHat0_t, kernelL_zero_zero,
      zero_mul, add_zero, hwHat_rob t ht, observerOutput_apply, huTilde_trace t ht]
    ring
  · intro t ht
    have hpt1 : ((1 : ℝ), t) ∈ qtClosed T :=
      mem_qtClosed_iff.2 ⟨⟨zero_le_one, le_rfl⟩, Ioo_subset_Icc_self ht⟩
    have heq := hinv_qt hpt1
    rw [volterraFwd_one_left] at heq
    rw [hwHat_dir t ht] at heq
    rw [outputFeedbackLaw_apply]
    linarith
  · intro x hx
    change volterraBwd (kernelL c₀ q) wHat (x, 0) = uHat₀ x
    rw [volterraBwd_init_eq_of_eqOn_Ioo hwHat_init hx]
    exact volterraBwd01_volterraFwd01_eqOn huHat₀ (Ioo_subset_Icc_self hx)

/-- **Lemma 5.1**: equivalence between the PDE observer `(21)`
under output feedback control `(33)` and its target system `(35)`. -/
theorem lemma_5_1_observer_equiv_target {lam p dₘ uHat₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    {c₀ q p₀ T : ℝ} (hp : ContinuousOn p (Icc (0 : ℝ) 1))
    (hlam : ContinuousOn lam (Icc (0 : ℝ) T)) (hdₘ : ContinuousOn dₘ (Icc (0 : ℝ) T))
    (hu0 : ContinuousOn (fun t ↦ u (0, t)) (Ioo (0 : ℝ) T))
    (huHat₀ : ContinuousOn uHat₀ (Icc (0 : ℝ) 1)) :
    (∀ uHat : ℝ × ℝ → ℝ,
      IsObserverSol lam q p₀ p dₘ uHat₀ (outputFeedbackLaw (kernelK c₀ q) uHat) u uHat T →
      IsObserverTargetSol (kernelK c₀ q) p lam c₀ q p₀ dₘ uHat₀
          (fun pt ↦ u pt - uHat pt) (volterraFwd (kernelK c₀ q) uHat) T ∧
        EqOn (volterraBwd (kernelL c₀ q) (volterraFwd (kernelK c₀ q) uHat)) uHat (qtClosed T)) ∧
    (∀ wHat : ℝ × ℝ → ℝ,
      IsObserverTargetSol (kernelK c₀ q) p lam c₀ q p₀ dₘ uHat₀
          (fun pt ↦ u pt - volterraBwd (kernelL c₀ q) wHat pt) wHat T →
      let uHat := volterraBwd (kernelL c₀ q) wHat
      IsObserverSol lam q p₀ p dₘ uHat₀ (outputFeedbackLaw (kernelK c₀ q) uHat) u uHat T ∧
        EqOn (volterraFwd (kernelK c₀ q) uHat) wHat (qtClosed T)) := by
  refine ⟨fun uHat huHat ↦ ⟨lemma_5_1_observer_to_target hp hlam hdₘ hu0 huHat,
      volterraBwd_volterraFwd_kernelK_eqOn (isC21On_iff.1 (isObserverSol_iff.1 huHat).1).1⟩,
    fun wHat hwHat ↦ ?_⟩
  have hwHat_cont : ContinuousOn wHat (qtClosed T) :=
    (isC21On_iff.1 (isObserverTargetSol_iff.1 hwHat).1).1
  have hw0_cont : ContinuousOn (fun t ↦ wHat (0, t)) (Ioo (0 : ℝ) T) :=
    hwHat_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦
      mem_qtClosed_iff.2 ⟨⟨le_rfl, zero_le_one⟩, Ioo_subset_Icc_self ht⟩
  have huT_cont : ContinuousOn
      (fun t ↦ (fun pt ↦ u pt - volterraBwd (kernelL c₀ q) wHat pt) (0, t)) (Ioo (0 : ℝ) T) :=
    (hu0.sub hw0_cont).congr fun t _ ↦ by dsimp only; rw [volterraBwd_zero_left]; rfl
  exact lemma_5_1_target_to_observer hp hlam hdₘ huHat₀ huT_cont
    (fun t _ ↦ by rw [volterraBwd_zero_left]) hwHat

end Papers.arxiv_2406_11264
