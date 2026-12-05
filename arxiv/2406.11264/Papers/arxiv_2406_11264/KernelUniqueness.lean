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

public import Papers.arxiv_2406_11264.KernelFeedback
public import Papers.arxiv_2406_11264.KernelObserver

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniqueness of State-Feedback and Observer Backstepping Kernels

Proves uniqueness on `kernelTriangle` (`D`) for both `IsKernelKTypeSolOn` (`(5)`, `(10)`) and
`IsKernelMTypeSolOn` (`(22)`, `(31)`) via characteristic integration and Bielecki contraction,
and establishes Lemma 3.1 (`lemma_3_1_kernelK_unique`), Lemma 4.1 (`lemma_4_1_kernelM_unique`),
and uniqueness of the inverse kernels `kernelL` and `kernelN`.

## Main declarations

* `isKernelKTypeSolOn_eqOn`, `isKernelMTypeSolOn_eqOn`: general uniqueness on `D`.
* `kernelK_unique_of_isKernelKTypeSolOn`, `lemma_3_1_kernelK_unique`: Lemma 3.1.
* `kernelL_unique_of_isKernelKTypeSolOn`: uniqueness for inverse feedback kernel `l` (`(10)`).
* `kernelM_unique_of_isKernelMTypeSolOn`, `lemma_4_1_kernelM_unique`: Lemma 4.1.
* `kernelN_unique_of_isKernelMTypeSolOn`: uniqueness for inverse observer kernel `n` (`(31)`).

## Source correspondence

* `ISS_Dirichlet_arxiv_0617.tex` (`arXiv:2406.11264`, §3 Lemma
  `proposition kernel` `(5)-(6)`, Lemma `lem.1'` `(10)`, §4 `(22)`, Lemma `kernel proposition`,
  Lemma `lem.2'` `(31)`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Interval

namespace Papers.arxiv_2406_11264

/-! ### 1. Characteristic Triangle Geometry and Integral Uniqueness -/

private def charTriangle : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 ≤ 2}

private def charTriangleOpen : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 2}

private def charToCart (q : ℝ × ℝ) : ℝ × ℝ :=
  ((q.1 + q.2) / 2, (q.1 - q.2) / 2)

private def cartToChar (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + p.2, p.1 - p.2)

private theorem charToCart_mem_kernelTriangle {q : ℝ × ℝ} (hq : q ∈ charTriangle) :
    charToCart q ∈ kernelTriangle := by
  rw [mem_kernelTriangle_iff]
  dsimp [charToCart]
  exact ⟨by linarith [hq.2.1], by linarith [hq.1], by linarith [hq.2.2]⟩

private theorem cartToChar_mem_charTriangle {p : ℝ × ℝ} (hp : p ∈ kernelTriangle) :
    cartToChar p ∈ charTriangle := by
  rw [mem_kernelTriangle_iff] at hp
  dsimp [cartToChar, charTriangle]
  exact ⟨by linarith [hp.2.1], by linarith [hp.1], by linarith [hp.2.2]⟩

private theorem charToCart_cartToChar (p : ℝ × ℝ) : charToCart (cartToChar p) = p := by
  ext <;> dsimp [charToCart, cartToChar] <;> ring

private theorem charToCart_mem_kernelTriangleOpen {q : ℝ × ℝ} (hq : q ∈ charTriangleOpen) :
    charToCart q ∈ kernelTriangleOpen := by
  rw [mem_kernelTriangleOpen_iff]
  dsimp [charToCart]
  exact ⟨by linarith [hq.2.1], by linarith [hq.1], by linarith [hq.2.2]⟩

private theorem isOpen_charTriangleOpen : IsOpen charTriangleOpen := by
  have h1 : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  have h2 : IsOpen {q : ℝ × ℝ | q.2 < q.1} := isOpen_lt continuous_snd continuous_fst
  have h3 : IsOpen {q : ℝ × ℝ | q.1 + q.2 < 2} :=
    isOpen_lt (continuous_fst.add continuous_snd) continuous_const
  simpa [charTriangleOpen, Set.ofPred_and] using h1.inter (h2.inter h3)

private theorem isClosed_charTriangle : IsClosed charTriangle := by
  have h1 : IsClosed {q : ℝ × ℝ | 0 ≤ q.2} := isClosed_le continuous_const continuous_snd
  have h2 : IsClosed {q : ℝ × ℝ | q.2 ≤ q.1} := isClosed_le continuous_snd continuous_fst
  have h3 : IsClosed {q : ℝ × ℝ | q.1 + q.2 ≤ 2} :=
    isClosed_le (continuous_fst.add continuous_snd) continuous_const
  simpa [charTriangle, Set.ofPred_and] using h1.inter (h2.inter h3)

private theorem isCompact_charTriangle : IsCompact charTriangle := by
  have hsq : IsCompact (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  refine hsq.of_isClosed_subset isClosed_charTriangle fun q hq ↦ ?_
  exact ⟨⟨by linarith [hq.1, hq.2.1], by linarith [hq.1, hq.2.2]⟩,
    ⟨hq.1, by linarith [hq.2.1, hq.2.2]⟩⟩

private theorem convex_charTriangle : Convex ℝ charTriangle := by
  intro x hx y hy a b ha hb hab
  have hx' : 0 ≤ x.2 ∧ x.2 ≤ x.1 ∧ x.1 + x.2 ≤ 2 := hx
  have hy' : 0 ≤ y.2 ∧ y.2 ≤ y.1 ∧ y.1 + y.2 ≤ 2 := hy
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul] <;> nlinarith

private theorem charTriangleOpen_subset_interior : charTriangleOpen ⊆ interior charTriangle :=
  interior_maximal (fun _ hq ↦ ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩) isOpen_charTriangleOpen

private theorem uniqueDiffOn_charTriangle : UniqueDiffOn ℝ charTriangle := by
  refine uniqueDiffOn_convex convex_charTriangle ?_
  refine ⟨((1 : ℝ), (1 / 2 : ℝ)), charTriangleOpen_subset_interior ?_⟩
  simp [charTriangleOpen]; norm_num

private theorem contDiff_charToCart : ContDiff ℝ ∞ charToCart := by
  change ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ ((q.1 + q.2) / 2, (q.1 - q.2) / 2))
  fun_prop

private theorem triPartial_eq_partial_of_open {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 2 H kernelTriangle)
    {p : ℝ × ℝ} (hp : p ∈ kernelTriangleOpen) :
    triPartialFst H p = partialFst H p ∧ triPartialSnd H p = partialSnd H p ∧
      triPartialFst (triPartialFst H) p = partialFst (partialFst H) p ∧
      triPartialSnd (triPartialSnd H) p = partialSnd (partialSnd H) p := by
  have hnhds : kernelTriangle ∈ 𝓝 p :=
    mem_interior_iff_mem_nhds.1 (kernelTriangleOpen_subset_interior hp)
  have hKopen : ContDiffOn ℝ 2 H kernelTriangleOpen :=
    hH.mono (kernelTriangleOpen_subset_interior.trans interior_subset)
  have hd : DifferentiableAt ℝ H p :=
    (hKopen.differentiableOn (by simp) p hp).differentiableAt
      (isOpen_kernelTriangleOpen.mem_nhds hp)
  have h1 : triPartialFst H p = partialFst H p := by
    rw [triPartialFst_def, fderivWithin_of_mem_nhds hnhds, hd.hasFDerivAt.partialFst_eq]
  have h2 : triPartialSnd H p = partialSnd H p := by
    rw [triPartialSnd_def, fderivWithin_of_mem_nhds hnhds, hd.hasFDerivAt.partialSnd_eq]
  have hH_pF : ContDiffOn ℝ 1 (partialFst H) kernelTriangleOpen :=
    hKopen.partialFst isOpen_kernelTriangleOpen
  have hH_pS : ContDiffOn ℝ 1 (partialSnd H) kernelTriangleOpen :=
    hKopen.partialSnd isOpen_kernelTriangleOpen
  have hd_pF : DifferentiableAt ℝ (partialFst H) p :=
    (hH_pF.differentiableOn one_ne_zero p hp).differentiableAt
      (isOpen_kernelTriangleOpen.mem_nhds hp)
  have hd_pS : DifferentiableAt ℝ (partialSnd H) p :=
    (hH_pS.differentiableOn one_ne_zero p hp).differentiableAt
      (isOpen_kernelTriangleOpen.mem_nhds hp)
  have hev_pF : triPartialFst H =ᶠ[𝓝 p] partialFst H := by
    filter_upwards [isOpen_kernelTriangleOpen.mem_nhds hp] with q hq
    have hq_nhds : kernelTriangle ∈ 𝓝 q :=
      mem_interior_iff_mem_nhds.1 (kernelTriangleOpen_subset_interior hq)
    have hqd : DifferentiableAt ℝ H q :=
      (hKopen.differentiableOn (by simp) q hq).differentiableAt
        (isOpen_kernelTriangleOpen.mem_nhds hq)
    rw [triPartialFst_def, fderivWithin_of_mem_nhds hq_nhds, hqd.hasFDerivAt.partialFst_eq]
  have hev_pS : triPartialSnd H =ᶠ[𝓝 p] partialSnd H := by
    filter_upwards [isOpen_kernelTriangleOpen.mem_nhds hp] with q hq
    have hq_nhds : kernelTriangle ∈ 𝓝 q :=
      mem_interior_iff_mem_nhds.1 (kernelTriangleOpen_subset_interior hq)
    have hqd : DifferentiableAt ℝ H q :=
      (hKopen.differentiableOn (by simp) q hq).differentiableAt
        (isOpen_kernelTriangleOpen.mem_nhds hq)
    rw [triPartialSnd_def, fderivWithin_of_mem_nhds hq_nhds, hqd.hasFDerivAt.partialSnd_eq]
  have h3 : triPartialFst (triPartialFst H) p = partialFst (partialFst H) p := by
    rw [triPartialFst_def, fderivWithin_of_mem_nhds hnhds, hev_pF.fderiv_eq,
      hd_pF.hasFDerivAt.partialFst_eq]
  have h4 : triPartialSnd (triPartialSnd H) p = partialSnd (partialSnd H) p := by
    rw [triPartialSnd_def, fderivWithin_of_mem_nhds hnhds, hev_pS.fderiv_eq,
      hd_pS.hasFDerivAt.partialSnd_eq]
  exact ⟨h1, h2, h3, h4⟩

private theorem eq_zero_on_kernelTriangle_of_char_homog {H : ℝ × ℝ → ℝ} {ν qB sgn : ℝ}
    (hsgn : |sgn| ≤ 1) (hH : ContDiffOn ℝ 2 H kernelTriangle)
    (hpde : ∀ p ∈ kernelTriangle,
      triPartialFst (triPartialFst H) p - triPartialSnd (triPartialSnd H) p = ν * H p)
    (hdiag0 : ∀ x ∈ Icc (0 : ℝ) 1, H (x, x) = 0)
    (hdiagD : ∀ x ∈ Icc (0 : ℝ) 1, triPartialFst H (x, x) + triPartialSnd H (x, x) = 0)
    (hbdry : ∀ x ∈ Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) * (triPartialFst H (x, 0) - triPartialSnd H (x, 0)) =
        sgn * (1 / 2 : ℝ) * (triPartialFst H (x, 0) + triPartialSnd H (x, 0)) -
          qB * H (x, 0)) :
    EqOn H 0 kernelTriangle := by
  let F : ℝ × ℝ → ℝ := fun q ↦ H (charToCart q)
  have hF_cd : ContDiffOn ℝ 2 F charTriangle :=
    hH.comp (contDiff_charToCart.of_le (by simp)).contDiffOn
      fun _ hq ↦ charToCart_mem_kernelTriangle hq
  have hF_df : ContDiffOn ℝ 1 (fderivWithin ℝ F charTriangle) charTriangle :=
    hF_cd.fderivWithin uniqueDiffOn_charTriangle (m := 1) (by norm_num)
  let Fx : ℝ × ℝ → ℝ := fun q ↦ fderivWithin ℝ F charTriangle q (1, 0)
  let Fy : ℝ × ℝ → ℝ := fun q ↦ fderivWithin ℝ F charTriangle q (0, 1)
  have hFx_cont : ContinuousOn Fx charTriangle := hF_df.continuousOn.clm_apply continuousOn_const
  have hFy_cont : ContinuousOn Fy charTriangle := hF_df.continuousOn.clm_apply continuousOn_const
  have hF_cont : ContinuousOn F charTriangle := hF_cd.continuousOn
  have hderiv_rel : ∀ q ∈ charTriangle,
      Fx q = (1 / 2 : ℝ) * (triPartialFst H (charToCart q) + triPartialSnd H (charToCart q)) ∧
      Fy q = (1 / 2 : ℝ) * (triPartialFst H (charToCart q) - triPartialSnd H (charToCart q)) := by
    intro q hq
    have hH_fd : HasFDerivWithinAt H (fderivWithin ℝ H kernelTriangle (charToCart q))
        kernelTriangle (charToCart q) :=
      (hH.differentiableOn (by simp) (charToCart q)
        (charToCart_mem_kernelTriangle hq)).hasFDerivWithinAt
    have hS_fd : HasFDerivWithinAt charToCart (fderiv ℝ charToCart q) charTriangle q :=
      (contDiff_charToCart.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt
    have hcomp := hH_fd.comp q hS_fd fun _ h ↦ charToCart_mem_kernelTriangle h
    have hfeq : fderivWithin ℝ F charTriangle q =
        (fderivWithin ℝ H kernelTriangle (charToCart q)).comp (fderiv ℝ charToCart q) :=
      hcomp.fderivWithin (uniqueDiffOn_charTriangle q hq)
    have hS1 : fderiv ℝ charToCart q (1, 0) = (1 / 2 : ℝ) • (1, 0) + (1 / 2 : ℝ) • (0, 1) := by
      have hd := (contDiff_charToCart.differentiable (by simp) q).hasFDerivAt.hasDerivAt_fst
      have h1 : HasDerivAt (fun x ↦ charToCart (x, q.2)) (1 / 2, 1 / 2) q.1 := by
        have hx : HasDerivAt (fun x ↦ (x + q.2) / 2) (1 / 2) q.1 := by
          simpa using ((hasDerivAt_id q.1).add_const q.2).div_const 2
        have hy : HasDerivAt (fun x ↦ (x - q.2) / 2) (1 / 2) q.1 := by
          simpa using ((hasDerivAt_id q.1).sub_const q.2).div_const 2
        exact hx.prodMk hy
      rw [hd.unique h1]
      ext <;> simp
    have hS2 : fderiv ℝ charToCart q (0, 1) = (1 / 2 : ℝ) • (1, 0) - (1 / 2 : ℝ) • (0, 1) := by
      have hd := (contDiff_charToCart.differentiable (by simp) q).hasFDerivAt.hasDerivAt_snd
      have h1 : HasDerivAt (fun y ↦ charToCart (q.1, y)) (1 / 2, -(1 / 2)) q.2 := by
        have hx : HasDerivAt (fun y ↦ (q.1 + y) / 2) (1 / 2) q.2 := by
          simpa using ((hasDerivAt_id q.2).const_add q.1).div_const 2
        have hy : HasDerivAt (fun y ↦ (q.1 - y) / 2) (-(1 / 2)) q.2 :=
          (((hasDerivAt_id q.2).const_sub q.1).div_const 2).congr_deriv (by norm_num)
        exact hx.prodMk hy
      rw [hd.unique h1]
      ext <;> simp
    constructor
    · dsimp [Fx]
      rw [hfeq, ContinuousLinearMap.comp_apply, hS1, map_add, map_smul, map_smul,
        triPartialFst_def, triPartialSnd_def, smul_eq_mul, smul_eq_mul]
      ring
    · dsimp [Fy]
      rw [hfeq, ContinuousLinearMap.comp_apply, hS2, map_sub, map_smul, map_smul,
        triPartialFst_def, triPartialSnd_def, smul_eq_mul, smul_eq_mul]
      ring
  have hF_open : ContDiffOn ℝ 2 F charTriangleOpen :=
    hF_cd.mono (charTriangleOpen_subset_interior.trans interior_subset)
  have hF_char : ∀ q ∈ charTriangleOpen,
      partialFst (partialSnd F) q = (ν / 4) * F q ∧
      partialSnd (partialFst F) q = (ν / 4) * F q := by
    intro q hq
    have hp_open : charToCart q ∈ kernelTriangleOpen := charToCart_mem_kernelTriangleOpen hq
    have hK_open : ContDiffOn ℝ 2 H kernelTriangleOpen :=
      hH.mono (kernelTriangleOpen_subset_interior.trans interior_subset)
    have hH_pF : ContDiffOn ℝ 1 (partialFst H) kernelTriangleOpen :=
      hK_open.partialFst isOpen_kernelTriangleOpen
    have hH_pS : ContDiffOn ℝ 1 (partialSnd H) kernelTriangleOpen :=
      hK_open.partialSnd isOpen_kernelTriangleOpen
    have hev_Fy : (fun u ↦ partialSnd F (u, q.2)) =ᶠ[𝓝 q.1]
        fun u ↦ (1 / 2 : ℝ) * (partialFst H (charToCart (u, q.2)) -
          partialSnd H (charToCart (u, q.2))) := by
      have hpre : {u : ℝ | (u, q.2) ∈ charTriangleOpen} ∈ 𝓝 q.1 :=
        (isOpen_charTriangleOpen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hq
      filter_upwards [hpre] with u hu
      have hu_tri := charTriangleOpen_subset_interior.trans interior_subset hu
      have hF_d : DifferentiableAt ℝ F (u, q.2) :=
        (hF_open.differentiableOn (by simp) (u, q.2) hu).differentiableAt
          (isOpen_charTriangleOpen.mem_nhds hu)
      have hnhds : charTriangle ∈ 𝓝 (u, q.2) :=
        mem_interior_iff_mem_nhds.1 (charTriangleOpen_subset_interior hu)
      have hFy_pS : Fy (u, q.2) = partialSnd F (u, q.2) := by
        rw [show Fy (u, q.2) = fderivWithin ℝ F charTriangle (u, q.2) (0, 1) from rfl,
          fderivWithin_of_mem_nhds hnhds, hF_d.hasFDerivAt.partialSnd_eq]
      have h1 := (hderiv_rel (u, q.2) hu_tri).2
      have h2 := triPartial_eq_partial_of_open hH (charToCart_mem_kernelTriangleOpen hu)
      rw [← hFy_pS, h1, h2.1, h2.2.1]
    have hd1 : HasDerivAt (fun u ↦ partialFst H (charToCart (u, q.2)))
        ((1 / 2 : ℝ) * partialFst (partialFst H) (charToCart q) +
          (1 / 2 : ℝ) * partialSnd (partialFst H) (charToCart q)) q.1 := by
      have h := hasDerivAt_comp_curve isOpen_kernelTriangleOpen hH_pF
        (x := fun u ↦ (u + q.2) / 2) (y := fun u ↦ (u - q.2) / 2) (x' := 1 / 2) (y' := 1 / 2)
        (t := q.1) hp_open
        (by simpa using ((hasDerivAt_id q.1).add_const q.2).div_const 2)
        (by simpa using ((hasDerivAt_id q.1).sub_const q.2).div_const 2)
      simpa [charToCart, smul_eq_mul] using h
    have hd2 : HasDerivAt (fun u ↦ partialSnd H (charToCart (u, q.2)))
        ((1 / 2 : ℝ) * partialFst (partialSnd H) (charToCart q) +
          (1 / 2 : ℝ) * partialSnd (partialSnd H) (charToCart q)) q.1 := by
      have h := hasDerivAt_comp_curve isOpen_kernelTriangleOpen hH_pS
        (x := fun u ↦ (u + q.2) / 2) (y := fun u ↦ (u - q.2) / 2) (x' := 1 / 2) (y' := 1 / 2)
        (t := q.1) hp_open
        (by simpa using ((hasDerivAt_id q.1).add_const q.2).div_const 2)
        (by simpa using ((hasDerivAt_id q.1).sub_const q.2).div_const 2)
      simpa [charToCart, smul_eq_mul] using h
    have hd := ((hd1.sub hd2).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq hev_Fy
    have hsym := partialFst_partialSnd_eq_partialSnd_partialFst isOpen_kernelTriangleOpen hK_open
      hp_open
    have hpde_q := hpde (charToCart q) (charToCart_mem_kernelTriangle
      (charTriangleOpen_subset_interior.trans interior_subset hq))
    have htri := triPartial_eq_partial_of_open hH hp_open
    rw [htri.2.2.1, htri.2.2.2] at hpde_q
    have hfst_snd : partialFst (partialSnd F) q = (ν / 4) * F q := by
      rw [partialFst_def, hd.deriv, hsym]
      calc (1 / 2 : ℝ) * (((1 / 2 : ℝ) * partialFst (partialFst H) (charToCart q) +
            (1 / 2 : ℝ) * partialSnd (partialFst H) (charToCart q)) -
            ((1 / 2 : ℝ) * partialSnd (partialFst H) (charToCart q) +
            (1 / 2 : ℝ) * partialSnd (partialSnd H) (charToCart q)))
          = (1 / 4 : ℝ) * (partialFst (partialFst H) (charToCart q) -
              partialSnd (partialSnd H) (charToCart q)) := by ring
        _ = (ν / 4) * F q := by rw [hpde_q]; dsimp [F]; ring
    have hsymF := partialFst_partialSnd_eq_partialSnd_partialFst isOpen_charTriangleOpen hF_open hq
    exact ⟨hfst_snd, hsymF.symm.trans hfst_snd⟩
  have hFx_zero : ∀ τ ∈ Icc (0 : ℝ) 2, Fx (τ, 0) = 0 := by
    intro τ hτ
    have hmem : (τ, (0 : ℝ)) ∈ charTriangle := ⟨le_rfl, hτ.1, by linarith [hτ.2]⟩
    rw [(hderiv_rel (τ, 0) hmem).1]
    have hcart : charToCart (τ, 0) = (τ / 2, τ / 2) := by simp [charToCart]
    rw [hcart, hdiagD (τ / 2) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, mul_zero]
  have hF_zero : ∀ ξ ∈ Icc (0 : ℝ) 2, F (ξ, 0) = 0 := by
    intro ξ hξ
    dsimp [F]
    have hcart : charToCart (ξ, 0) = (ξ / 2, ξ / 2) := by simp [charToCart]
    rw [hcart]
    exact hdiag0 (ξ / 2) ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hFy_diag : ∀ τ ∈ Icc (0 : ℝ) 1,
      Fy (τ, τ) = sgn * Fx (τ, τ) - qB * F (τ, τ) := by
    intro τ hτ
    have hmem : (τ, τ) ∈ charTriangle := ⟨hτ.1, le_rfl, by linarith [hτ.2]⟩
    have hrel := hderiv_rel (τ, τ) hmem
    have hcart : charToCart (τ, τ) = (τ, 0) := by ext <;> dsimp [charToCart] <;> ring
    rw [hrel.1, hrel.2, hcart]
    dsimp [F]; rw [hcart]
    simpa [mul_assoc] using hbdry τ hτ
  have h_open_eq : ∀ q ∈ charTriangleOpen,
      (F q = ∫ τ in (0 : ℝ)..q.2, Fy (q.1, τ)) ∧
      ContinuousOn (fun τ ↦ Fy (q.1, τ)) (Icc 0 q.2) ∧
      (∀ τ ∈ Ioo (0 : ℝ) q.2,
        Fy (q.1, τ) =
          (-qB * F (τ, τ) + sgn * (ν / 4) * ∫ σ in (0 : ℝ)..τ, F (τ, σ)) +
            (ν / 4) * ∫ s in τ..q.1, F (s, τ)) := by
    intro ⟨ξ, η⟩ hq
    have hη_pos : 0 < η := hq.1
    have hη_lt : η < ξ := hq.2.1
    have hsum_lt : ξ + η < 2 := hq.2.2
    have hFy_slice : ContinuousOn (fun τ ↦ Fy (ξ, τ)) (Icc 0 η) :=
      hFy_cont.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦
        ⟨hτ.1, hτ.2.trans hη_lt.le, by linarith [hτ.2, hsum_lt]⟩
    have hvert : F (ξ, η) - F (ξ, 0) = ∫ τ in (0 : ℝ)..η, Fy (ξ, τ) := by
      have hc : ContinuousOn (fun τ ↦ F (ξ, τ)) (Icc 0 η) :=
        hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦
          ⟨hτ.1, hτ.2.trans hη_lt.le, by linarith [hτ.2, hsum_lt]⟩
      have hd : ∀ τ ∈ Ioo (0 : ℝ) η, HasDerivAt (fun t ↦ F (ξ, t)) (Fy (ξ, τ)) τ := by
        intro τ hτ
        have hmem : (ξ, τ) ∈ charTriangleOpen :=
          ⟨hτ.1, hτ.2.trans hη_lt, by linarith [hτ.2, hsum_lt]⟩
        have hFd : DifferentiableAt ℝ F (ξ, τ) :=
          (hF_open.differentiableOn (by simp) (ξ, τ) hmem).differentiableAt
            (isOpen_charTriangleOpen.mem_nhds hmem)
        have hnhds : charTriangle ∈ 𝓝 (ξ, τ) :=
          mem_interior_iff_mem_nhds.1 (charTriangleOpen_subset_interior hmem)
        have hFy_eq : Fy (ξ, τ) = fderiv ℝ F (ξ, τ) (0, 1) := by
          dsimp [Fy]; rw [fderivWithin_of_mem_nhds hnhds]
        rw [hFy_eq]
        exact hFd.hasFDerivAt.hasDerivAt_snd
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hη_pos.le hc hd
        (hFy_slice.intervalIntegrable_of_Icc hη_pos.le)).symm
    have hF0 : F (ξ, 0) = 0 := hF_zero ξ ⟨by linarith, by linarith⟩
    rw [hF0, sub_zero] at hvert
    refine ⟨hvert, hFy_slice, fun τ hτ ↦ ?_⟩
    have hτ_le_ξ : τ ≤ ξ := hτ.2.le.trans hη_lt.le
    have hτ_le_1 : τ ≤ 1 := by linarith [hτ.2, hη_lt, hsum_lt]
    have hhoriz : Fy (ξ, τ) - Fy (τ, τ) = ∫ s in τ..ξ, (ν / 4) * F (s, τ) := by
      have hc : ContinuousOn (fun s ↦ Fy (s, τ)) (Icc τ ξ) :=
        hFy_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦
          ⟨hτ.1.le, hs.1, by linarith [hs.2, hτ.2, hsum_lt]⟩
      have hd : ∀ s ∈ Ioo τ ξ, HasDerivAt (fun u ↦ Fy (u, τ)) ((ν / 4) * F (s, τ)) s := by
        intro s hs
        have hmem : (s, τ) ∈ charTriangleOpen := ⟨hτ.1, hs.1, by linarith [hs.2, hτ.2, hsum_lt]⟩
        have hev : (fun u ↦ Fy (u, τ)) =ᶠ[𝓝 s] fun u ↦ partialSnd F (u, τ) := by
          have hpre : {u : ℝ | (u, τ) ∈ charTriangleOpen} ∈ 𝓝 s :=
            (isOpen_charTriangleOpen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hmem
          filter_upwards [hpre] with u hu
          have hnhds : charTriangle ∈ 𝓝 (u, τ) :=
            mem_interior_iff_mem_nhds.1 (charTriangleOpen_subset_interior hu)
          have hFd : DifferentiableAt ℝ F (u, τ) :=
            (hF_open.differentiableOn (by simp) (u, τ) hu).differentiableAt
              (isOpen_charTriangleOpen.mem_nhds hu)
          rw [show Fy (u, τ) = fderivWithin ℝ F charTriangle (u, τ) (0, 1) from rfl,
            fderivWithin_of_mem_nhds hnhds, hFd.hasFDerivAt.partialSnd_eq]
        have hF_pS : ContDiffOn ℝ 1 (partialSnd F) charTriangleOpen :=
          hF_open.partialSnd isOpen_charTriangleOpen
        have hdpS :
            HasDerivAt (fun u ↦ partialSnd F (u, τ)) (partialFst (partialSnd F) (s, τ)) s := by
          have hFd := (hF_pS.differentiableOn one_ne_zero (s, τ) hmem).differentiableAt
            (isOpen_charTriangleOpen.mem_nhds hmem)
          rw [hFd.hasFDerivAt.partialFst_eq]
          exact hFd.hasFDerivAt.hasDerivAt_fst
        rw [(hF_char (s, τ) hmem).1] at hdpS
        exact hdpS.congr_of_eventuallyEq hev
      have hint : IntervalIntegrable (fun s ↦ (ν / 4) * F (s, τ)) volume τ ξ := by
        have hsub : ∀ s ∈ Icc τ ξ, (s, τ) ∈ charTriangle := fun s hs ↦
          ⟨hτ.1.le, hs.1, by linarith [hs.2, hτ.2, hsum_lt]⟩
        exact (continuousOn_const.mul (hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs ↦ hsub s hs)).intervalIntegrable_of_Icc hτ_le_ξ
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ_le_ξ hc hd hint).symm
    have hdiag_int : Fx (τ, τ) - Fx (τ, 0) = ∫ σ in (0 : ℝ)..τ, (ν / 4) * F (τ, σ) := by
      have hc : ContinuousOn (fun σ ↦ Fx (τ, σ)) (Icc 0 τ) :=
        hFx_cont.comp (continuousOn_const.prodMk continuousOn_id) fun σ hσ ↦
          ⟨hσ.1, hσ.2, by linarith [hσ.2, hτ.2, hη_lt, hsum_lt]⟩
      have hd : ∀ σ ∈ Ioo (0 : ℝ) τ, HasDerivAt (fun t ↦ Fx (τ, t)) ((ν / 4) * F (τ, σ)) σ := by
        intro σ hσ
        have hmem : (τ, σ) ∈ charTriangleOpen :=
          ⟨hσ.1, hσ.2, by linarith [hσ.2, hτ.2, hη_lt, hsum_lt]⟩
        have hev : (fun t ↦ Fx (τ, t)) =ᶠ[𝓝 σ] fun t ↦ partialFst F (τ, t) := by
          have hpre : {t : ℝ | (τ, t) ∈ charTriangleOpen} ∈ 𝓝 σ :=
            (isOpen_charTriangleOpen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hmem
          filter_upwards [hpre] with t ht
          have hnhds : charTriangle ∈ 𝓝 (τ, t) :=
            mem_interior_iff_mem_nhds.1 (charTriangleOpen_subset_interior ht)
          have hFd : DifferentiableAt ℝ F (τ, t) :=
            (hF_open.differentiableOn (by simp) (τ, t) ht).differentiableAt
              (isOpen_charTriangleOpen.mem_nhds ht)
          rw [show Fx (τ, t) = fderivWithin ℝ F charTriangle (τ, t) (1, 0) from rfl,
            fderivWithin_of_mem_nhds hnhds, hFd.hasFDerivAt.partialFst_eq]
        have hF_pF : ContDiffOn ℝ 1 (partialFst F) charTriangleOpen :=
          hF_open.partialFst isOpen_charTriangleOpen
        have hdpF :
            HasDerivAt (fun t ↦ partialFst F (τ, t)) (partialSnd (partialFst F) (τ, σ)) σ := by
          have hFd := (hF_pF.differentiableOn one_ne_zero (τ, σ) hmem).differentiableAt
            (isOpen_charTriangleOpen.mem_nhds hmem)
          rw [hFd.hasFDerivAt.partialSnd_eq]
          exact hFd.hasFDerivAt.hasDerivAt_snd
        rw [(hF_char (τ, σ) hmem).2] at hdpF
        exact hdpF.congr_of_eventuallyEq hev
      have hint : IntervalIntegrable (fun σ ↦ (ν / 4) * F (τ, σ)) volume 0 τ := by
        have hsub : ∀ σ ∈ Icc (0 : ℝ) τ, (τ, σ) ∈ charTriangle := fun σ hσ ↦
          ⟨hσ.1, hσ.2, by linarith [hσ.2, hτ.2, hη_lt, hsum_lt]⟩
        exact (continuousOn_const.mul (hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun σ hσ ↦ hsub σ hσ)).intervalIntegrable_of_Icc hτ.1.le
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1.le hc hd hint).symm
    rw [hFx_zero τ ⟨hτ.1.le, by linarith [hτ_le_1]⟩, sub_zero] at hdiag_int
    have hdiag_f := hFy_diag τ ⟨hτ.1.le, hτ_le_1⟩
    rw [hdiag_int, intervalIntegral.integral_const_mul] at hdiag_f
    rw [intervalIntegral.integral_const_mul] at hhoriz
    linarith
  set lamB : ℝ := |qB| + |ν| + 1
  have hlamB_pos : 0 < lamB := by positivity
  let W : ℝ × ℝ → ℝ := fun q ↦ |F q| * Real.exp (-lamB * (q.1 + q.2))
  have hW_cont : ContinuousOn W charTriangle :=
    hF_cont.abs.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_fst.add continuous_snd))).continuousOn
  have hq0_mem : ((0 : ℝ), (0 : ℝ)) ∈ charTriangle := by simp [charTriangle]
  obtain ⟨qStar, hqStar_mem, hqStar_max⟩ :=
    isCompact_charTriangle.exists_isMaxOn ⟨(0, 0), hq0_mem⟩ hW_cont
  set MB : ℝ := W qStar
  have hMB_nn : 0 ≤ MB := mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
  have hMB_zero : MB = 0 := by
    by_contra hMB_ne
    have hMB_pos : 0 < MB := lt_of_le_of_ne hMB_nn (Ne.symm hMB_ne)
    set cB : ℝ := (|qB| + |ν|) / lamB
    have hcB_lt : cB < 1 := by
      dsimp [cB]
      rw [div_lt_one hlamB_pos]
      dsimp [lamB]
      linarith
    have hcMB_lt : cB * MB < MB := mul_lt_of_lt_one_left hMB_pos hcB_lt
    let seg : ℝ → ℝ × ℝ := fun t ↦ (1 - t) • qStar + t • ((1 : ℝ), (1 / 2 : ℝ))
    have hseg_cont : Continuous seg :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hseg_open : ∀ t ∈ Ioo (0 : ℝ) 1, seg t ∈ charTriangleOpen := by
      intro t ht
      refine ⟨?_, ?_, ?_⟩ <;> dsimp [seg] <;>
        nlinarith [hqStar_mem.1, hqStar_mem.2.1, hqStar_mem.2.2, ht.1, ht.2]
    have hseg_tri : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ charTriangle := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · exact (by simp [seg] : seg 0 = qStar) ▸ hqStar_mem
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · simp [seg, charTriangle]; norm_num
        · exact charTriangleOpen_subset_interior.trans interior_subset (hseg_open t ⟨ht0, ht1⟩)
    have htend : Tendsto (fun t ↦ W (seg t)) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 MB) := by
      have hc0 : ContinuousWithinAt (fun t ↦ W (seg t)) (Icc (0 : ℝ) 1) 0 := by
        have hcomp := hW_cont.comp hseg_cont.continuousOn hseg_tri
        exact hcomp 0 (left_mem_Icc.2 zero_le_one)
      have h0 : W (seg 0) = MB := congrArg W (by simp [seg] : seg 0 = qStar)
      have ht := hc0.tendsto
      rw [h0] at ht
      exact ht.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
    have hnb : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      (by rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.2 zero_le_one)
    obtain ⟨t, ht_gt, ht_Ioo⟩ := ((htend.eventually (lt_mem_nhds hcMB_lt)).and
      self_mem_nhdsWithin).exists
    set q := seg t
    have hq_open : q ∈ charTriangleOpen := hseg_open t ht_Ioo
    have hF_bd : ∀ r ∈ charTriangle, |F r| ≤ MB * Real.exp (lamB * (r.1 + r.2)) := by
      intro r hr
      have hrW := hqStar_max hr
      change |F r| * Real.exp (-lamB * (r.1 + r.2)) ≤ MB at hrW
      have hmul := mul_le_mul_of_nonneg_right hrW (Real.exp_nonneg (lamB * (r.1 + r.2)))
      rwa [mul_assoc, ← Real.exp_add, show -lamB * (r.1 + r.2) + lamB * (r.1 + r.2) = 0 by ring,
        Real.exp_zero, mul_one] at hmul
    obtain ⟨hq_int, hFy_cont_q, hFy_rep⟩ := h_open_eq q hq_open
    have houter : ∀ τ ∈ Icc (0 : ℝ) q.2,
        |Fy (q.1, τ)| ≤ (|qB| + |ν|) * MB * Real.exp (lamB * (q.1 + τ)) := by
      have hIoo : ∀ τ ∈ Ioo (0 : ℝ) q.2,
          |Fy (q.1, τ)| ≤ (|qB| + |ν|) * MB * Real.exp (lamB * (q.1 + τ)) := by
        intro τ hτ
        rw [hFy_rep τ hτ]
        have hτ_nn : 0 ≤ τ := hτ.1.le
        have hτ_le_q2 : τ ≤ q.2 := hτ.2.le
        have hτ_le_q1 : τ ≤ q.1 := hτ_le_q2.trans hq_open.2.1.le
        have hτ_le_1 : τ ≤ 1 := by linarith [hq_open.2.1, hq_open.2.2]
        have hq1_sub_τ : q.1 - τ ≤ 2 := by linarith [hq_open.1, hq_open.2.1, hq_open.2.2]
        have hexp_2τ : Real.exp (lamB * (τ + τ)) ≤ Real.exp (lamB * (q.1 + τ)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hlamB_pos.le)
        have ht1 : |(-qB) * F (τ, τ)| ≤ |qB| * MB * Real.exp (lamB * (q.1 + τ)) := by
          rw [abs_mul, abs_neg]
          calc |qB| * |F (τ, τ)|
              ≤ |qB| * (MB * Real.exp (lamB * (τ + τ))) :=
                mul_le_mul_of_nonneg_left (hF_bd (τ, τ) ⟨hτ_nn, le_rfl, by linarith⟩) (abs_nonneg _)
            _ ≤ |qB| * (MB * Real.exp (lamB * (q.1 + τ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_2τ hMB_nn) (abs_nonneg _)
            _ = |qB| * MB * Real.exp (lamB * (q.1 + τ)) := by ring
        have hint1_bd : |∫ σ in (0 : ℝ)..τ, F (τ, σ)| ≤ MB * Real.exp (lamB * (q.1 + τ)) := by
          have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ)
            (C := MB * Real.exp (lamB * (q.1 + τ))) fun σ hσ ↦ by
              rw [Set.uIoc_of_le hτ_nn] at hσ
              have hmem : (τ, σ) ∈ charTriangle :=
                ⟨hσ.1.le, hσ.2, by linarith [hσ.2, hτ_le_q2, hq_open.2.1, hq_open.2.2]⟩
              have hexp_τσ : Real.exp (lamB * (τ + σ)) ≤ Real.exp (lamB * (q.1 + τ)) :=
                Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hσ.2]) hlamB_pos.le)
              rw [Real.norm_eq_abs]
              exact (hF_bd (τ, σ) hmem).trans (mul_le_mul_of_nonneg_left hexp_τσ hMB_nn)
          rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hτ_nn] at hle
          exact hle.trans (mul_le_of_le_one_right (mul_nonneg hMB_nn (Real.exp_nonneg _)) hτ_le_1)
        have ht2 : |sgn * (ν / 4) * ∫ σ in (0 : ℝ)..τ, F (τ, σ)| ≤
            (|ν| / 4) * MB * Real.exp (lamB * (q.1 + τ)) := by
          rw [abs_mul, abs_mul]
          calc |sgn| * |ν / 4| * |∫ σ in (0 : ℝ)..τ, F (τ, σ)|
              ≤ 1 * (|ν| / 4) * (MB * Real.exp (lamB * (q.1 + τ))) := by
                have hν4 : |ν / 4| = |ν| / 4 := by
                  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
                rw [hν4]
                exact mul_le_mul (mul_le_mul hsgn le_rfl (by positivity) zero_le_one)
                  hint1_bd (abs_nonneg _) (by positivity)
            _ = (|ν| / 4) * MB * Real.exp (lamB * (q.1 + τ)) := by ring
        have hint2_bd : |∫ s in τ..q.1, F (s, τ)| ≤ 2 * MB * Real.exp (lamB * (q.1 + τ)) := by
          have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := τ) (b := q.1)
            (C := MB * Real.exp (lamB * (q.1 + τ))) fun s hs ↦ by
              rw [Set.uIoc_of_le hτ_le_q1] at hs
              have hmem : (s, τ) ∈ charTriangle :=
                ⟨hτ_nn, hs.1.le, by linarith [hs.2, hτ_le_q2, hq_open.2.2]⟩
              have hexp_sτ : Real.exp (lamB * (s + τ)) ≤ Real.exp (lamB * (q.1 + τ)) :=
                Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hlamB_pos.le)
              rw [Real.norm_eq_abs]
              exact (hF_bd (s, τ) hmem).trans (mul_le_mul_of_nonneg_left hexp_sτ hMB_nn)
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hτ_le_q1)] at hle
          calc |∫ s in τ..q.1, F (s, τ)|
              ≤ MB * Real.exp (lamB * (q.1 + τ)) * (q.1 - τ) := hle
            _ ≤ MB * Real.exp (lamB * (q.1 + τ)) * 2 :=
                mul_le_mul_of_nonneg_left hq1_sub_τ (mul_nonneg hMB_nn (Real.exp_nonneg _))
            _ = 2 * MB * Real.exp (lamB * (q.1 + τ)) := by ring
        have ht3 : |(ν / 4) * ∫ s in τ..q.1, F (s, τ)| ≤
            (|ν| / 2) * MB * Real.exp (lamB * (q.1 + τ)) := by
          rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          calc (|ν| / 4) * |∫ s in τ..q.1, F (s, τ)|
              ≤ (|ν| / 4) * (2 * MB * Real.exp (lamB * (q.1 + τ))) :=
                mul_le_mul_of_nonneg_left hint2_bd (by positivity)
            _ = (|ν| / 2) * MB * Real.exp (lamB * (q.1 + τ)) := by ring
        have h12 : |-qB * F (τ, τ) + sgn * (ν / 4) * ∫ σ in (0 : ℝ)..τ, F (τ, σ)| ≤
            |qB| * MB * Real.exp (lamB * (q.1 + τ)) +
              (|ν| / 4) * MB * Real.exp (lamB * (q.1 + τ)) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ht2)
          simpa [neg_mul] using ht1
        calc |(-qB * F (τ, τ) + sgn * (ν / 4) * ∫ σ in (0 : ℝ)..τ, F (τ, σ)) +
              (ν / 4) * ∫ s in τ..q.1, F (s, τ)|
            ≤ |(-qB * F (τ, τ) + sgn * (ν / 4) * ∫ σ in (0 : ℝ)..τ, F (τ, σ))| +
              |(ν / 4) * ∫ s in τ..q.1, F (s, τ)| := abs_add_le _ _
          _ ≤ (|qB| * MB * Real.exp (lamB * (q.1 + τ)) +
                (|ν| / 4) * MB * Real.exp (lamB * (q.1 + τ))) +
                (|ν| / 2) * MB * Real.exp (lamB * (q.1 + τ)) :=
                add_le_add h12 ht3
          _ ≤ (|qB| + |ν|) * MB * Real.exp (lamB * (q.1 + τ)) := by
                have hnn : 0 ≤ MB * Real.exp (lamB * (q.1 + τ)) :=
                  mul_nonneg hMB_nn (Real.exp_nonneg _)
                have h1 : (|qB| * MB * Real.exp (lamB * (q.1 + τ)) +
                    (|ν| / 4) * MB * Real.exp (lamB * (q.1 + τ))) +
                    (|ν| / 2) * MB * Real.exp (lamB * (q.1 + τ)) =
                    (|qB| + 3 / 4 * |ν|) * (MB * Real.exp (lamB * (q.1 + τ))) := by ring
                have h2 : (|qB| + |ν|) * MB * Real.exp (lamB * (q.1 + τ)) =
                    (|qB| + |ν|) * (MB * Real.exp (lamB * (q.1 + τ))) := by ring
                rw [h1, h2]
                exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg ν]) hnn
      have h_le : ∀ τ ∈ Icc (0 : ℝ) q.2,
          |Fy (q.1, τ)| - (|qB| + |ν|) * MB * Real.exp (lamB * (q.1 + τ)) ≤ 0 := by
        have hdiff_cont : ContinuousOn
            (fun τ ↦ |Fy (q.1, τ)| - (|qB| + |ν|) * MB * Real.exp (lamB * (q.1 + τ)))
            (Icc 0 q.2) :=
          hFy_cont_q.abs.sub ((Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.add continuous_id))).continuousOn.const_mul _)
        have hsup_cont : ContinuousOn
            (fun τ ↦ (|Fy (q.1, τ)| - (|qB| + |ν|) * MB * Real.exp (lamB * (q.1 + τ))) ⊔ 0)
            (Icc 0 q.2) :=
          hdiff_cont.sup continuousOn_const
        have hsup0 : EqOn
            (fun τ ↦ (|Fy (q.1, τ)| - (|qB| + |ν|) * MB * Real.exp (lamB * (q.1 + τ))) ⊔ 0)
            0 (Icc 0 q.2) :=
          Set.EqOn.of_subset_closure (fun y hy ↦ sup_eq_right.2 (sub_nonpos.2 (hIoo y hy)))
            hsup_cont continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo hq_open.1.ne])
        intro τ hτ
        exact sup_eq_right.mp (hsup0 hτ)
      intro τ hτ
      linarith [h_le τ hτ]
    have hnorm_le :
        |F q| ≤ ∫ τ in (0 : ℝ)..q.2, (|qB| + |ν|) * MB * Real.exp (lamB * (q.1 + τ)) := by
      rw [hq_int]
      calc |∫ τ in (0 : ℝ)..q.2, Fy (q.1, τ)|
          ≤ ∫ τ in (0 : ℝ)..q.2, ‖Fy (q.1, τ)‖ := by
            rw [← Real.norm_eq_abs]
            exact intervalIntegral.norm_integral_le_integral_norm hq_open.1.le
        _ ≤ ∫ τ in (0 : ℝ)..q.2, (|qB| + |ν|) * MB * Real.exp (lamB * (q.1 + τ)) := by
            refine intervalIntegral.integral_mono_on hq_open.1.le
              (hFy_cont_q.norm.intervalIntegrable_of_Icc hq_open.1.le)
              ((Continuous.intervalIntegrable (by fun_prop) 0 q.2))
              fun τ hτ ↦ ?_
            rw [Real.norm_eq_abs]
            exact houter τ hτ
    have hint_eval :
        (∫ τ in (0 : ℝ)..q.2, (|qB| + |ν|) * MB * Real.exp (lamB * (q.1 + τ))) =
          ((|qB| + |ν|) * MB / lamB) *
            (Real.exp (lamB * (q.1 + q.2)) - Real.exp (lamB * q.1)) := by
      rw [intervalIntegral.integral_const_mul]
      have hderiv : ∀ τ : ℝ, HasDerivAt (fun x ↦ Real.exp (lamB * (q.1 + x)) / lamB)
          (Real.exp (lamB * (q.1 + τ))) τ := fun τ ↦ by
        have hm : HasDerivAt (fun x ↦ lamB * (q.1 + x)) lamB τ := by
          simpa using ((hasDerivAt_id τ).const_add q.1).const_mul lamB
        simpa [div_eq_mul_inv, mul_assoc, hlamB_pos.ne'] using (hm.exp).div_const lamB
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := q.2)
        (fun τ _ ↦ hderiv τ) ((Continuous.intervalIntegrable (by fun_prop) 0 q.2))
      rw [hftc, add_zero]
      ring
    have hF_le : |F q| ≤ cB * MB * Real.exp (lamB * (q.1 + q.2)) := by
      refine hnorm_le.trans ?_
      rw [hint_eval]
      have hsub_le : Real.exp (lamB * (q.1 + q.2)) - Real.exp (lamB * q.1) ≤
          Real.exp (lamB * (q.1 + q.2)) := sub_le_self _ (Real.exp_nonneg _)
      have hcoeff : 0 ≤ (|qB| + |ν|) * MB / lamB := by positivity
      calc ((|qB| + |ν|) * MB / lamB) * (Real.exp (lamB * (q.1 + q.2)) - Real.exp (lamB * q.1))
          ≤ ((|qB| + |ν|) * MB / lamB) * Real.exp (lamB * (q.1 + q.2)) :=
            mul_le_mul_of_nonneg_left hsub_le hcoeff
        _ = cB * MB * Real.exp (lamB * (q.1 + q.2)) := by dsimp [cB]; ring
    have hW_le : W q ≤ cB * MB := by
      dsimp [W]
      have hmul := mul_le_mul_of_nonneg_right hF_le (Real.exp_nonneg (-lamB * (q.1 + q.2)))
      rwa [mul_assoc (cB * MB), ← Real.exp_add,
        show lamB * (q.1 + q.2) + -lamB * (q.1 + q.2) = 0 by ring,
        Real.exp_zero, mul_one] at hmul
    exact absurd (ht_gt.trans_le hW_le) (lt_irrefl _)
  intro p hp
  have hp_char := cartToChar_mem_charTriangle hp
  have hWp : W (cartToChar p) ≤ MB := hqStar_max hp_char
  rw [hMB_zero] at hWp
  have hW_nn : 0 ≤ W (cartToChar p) := mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
  have hW0 : W (cartToChar p) = 0 := le_antisymm hWp hW_nn
  have hFp : F (cartToChar p) = 0 :=
    abs_eq_zero.mp ((mul_eq_zero.mp hW0).resolve_right (Real.exp_pos _).ne')
  change H p = 0
  simpa [F, charToCart_cartToChar] using hFp

/-! ### 2. Uniqueness for `IsKernelKTypeSolOn` and `IsKernelMTypeSolOn` -/

private theorem triPartial_sub {K₁ K₂ : ℝ × ℝ → ℝ}
    (h₁ : ContDiffOn ℝ 2 K₁ kernelTriangle) (h₂ : ContDiffOn ℝ 2 K₂ kernelTriangle)
    {p : ℝ × ℝ} (hp : p ∈ kernelTriangle) :
    triPartialFst (fun q ↦ K₁ q - K₂ q) p = triPartialFst K₁ p - triPartialFst K₂ p ∧
    triPartialSnd (fun q ↦ K₁ q - K₂ q) p = triPartialSnd K₁ p - triPartialSnd K₂ p ∧
    triPartialFst (triPartialFst (fun q ↦ K₁ q - K₂ q)) p =
      triPartialFst (triPartialFst K₁) p - triPartialFst (triPartialFst K₂) p ∧
    triPartialSnd (triPartialSnd (fun q ↦ K₁ q - K₂ q)) p =
      triPartialSnd (triPartialSnd K₁) p - triPartialSnd (triPartialSnd K₂) p := by
  have hd₁ : ∀ q ∈ kernelTriangle, DifferentiableWithinAt ℝ K₁ kernelTriangle q := fun q hq ↦
    h₁.differentiableOn (by simp) q hq
  have hd₂ : ∀ q ∈ kernelTriangle, DifferentiableWithinAt ℝ K₂ kernelTriangle q := fun q hq ↦
    h₂.differentiableOn (by simp) q hq
  have hfst_eq : EqOn (triPartialFst (fun q ↦ K₁ q - K₂ q))
      (fun q ↦ triPartialFst K₁ q - triPartialFst K₂ q) kernelTriangle := fun q hq ↦ by
    dsimp only
    rw [triPartialFst_def, triPartialFst_def, triPartialFst_def,
      fderivWithin_fun_sub (uniqueDiffOn_kernelTriangle q hq) (hd₁ q hq) (hd₂ q hq)]
    rfl
  have hsnd_eq : EqOn (triPartialSnd (fun q ↦ K₁ q - K₂ q))
      (fun q ↦ triPartialSnd K₁ q - triPartialSnd K₂ q) kernelTriangle := fun q hq ↦ by
    dsimp only
    rw [triPartialSnd_def, triPartialSnd_def, triPartialSnd_def,
      fderivWithin_fun_sub (uniqueDiffOn_kernelTriangle q hq) (hd₁ q hq) (hd₂ q hq)]
    rfl
  have h1_cd : ContDiffOn ℝ 1 (triPartialFst K₁) kernelTriangle :=
    ((h₁.fderivWithin uniqueDiffOn_kernelTriangle (m := 1) (by norm_num)).clm_apply
      (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr
        fun q _ ↦ triPartialFst_def K₁ q
  have h2_cd : ContDiffOn ℝ 1 (triPartialFst K₂) kernelTriangle :=
    ((h₂.fderivWithin uniqueDiffOn_kernelTriangle (m := 1) (by norm_num)).clm_apply
      (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr
        fun q _ ↦ triPartialFst_def K₂ q
  have hs1_cd : ContDiffOn ℝ 1 (triPartialSnd K₁) kernelTriangle :=
    ((h₁.fderivWithin uniqueDiffOn_kernelTriangle (m := 1) (by norm_num)).clm_apply
      (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr
        fun q _ ↦ triPartialSnd_def K₁ q
  have hs2_cd : ContDiffOn ℝ 1 (triPartialSnd K₂) kernelTriangle :=
    ((h₂.fderivWithin uniqueDiffOn_kernelTriangle (m := 1) (by norm_num)).clm_apply
      (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr
        fun q _ ↦ triPartialSnd_def K₂ q
  refine ⟨hfst_eq hp, hsnd_eq hp, ?_, ?_⟩
  · rw [triPartialFst_def, fderivWithin_congr hfst_eq (hfst_eq hp),
      fderivWithin_fun_sub (uniqueDiffOn_kernelTriangle p hp)
        (h1_cd.differentiableOn one_ne_zero p hp) (h2_cd.differentiableOn one_ne_zero p hp)]
    simp [triPartialFst_def]
  · rw [triPartialSnd_def, fderivWithin_congr hsnd_eq (hsnd_eq hp),
      fderivWithin_fun_sub (uniqueDiffOn_kernelTriangle p hp)
        (hs1_cd.differentiableOn one_ne_zero p hp) (hs2_cd.differentiableOn one_ne_zero p hp)]
    simp [triPartialSnd_def]

private theorem diag_vanish_of_triDeriv_eq_zero {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ 2 H kernelTriangle) (h0 : H (0, 0) = 0)
    (hD : ∀ x ∈ Icc (0 : ℝ) 1, triPartialFst H (x, x) + triPartialSnd H (x, x) = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, H (x, x) = 0 := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · exact h0
  · let φ : ℝ → ℝ := fun t ↦ H (t, t)
    have hc : ContinuousOn φ (Icc 0 x) :=
      hH.continuousOn.comp (continuousOn_id.prodMk continuousOn_id) fun t ht ↦
        (mem_kernelTriangle_iff (p := (t, t))).2 ⟨ht.1, le_rfl, ht.2.trans hx.2⟩
    have hd : ∀ t ∈ Ioo (0 : ℝ) x, HasDerivAt φ 0 t := by
      intro t ht
      have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans hx.2⟩
      have htt : (t, t) ∈ kernelTriangle :=
        (mem_kernelTriangle_iff (p := (t, t))).2 ⟨ht1.1, le_rfl, ht1.2⟩
      have hH_fd : HasFDerivWithinAt H (fderivWithin ℝ H kernelTriangle (t, t))
          kernelTriangle (t, t) :=
        (hH.differentiableOn (by simp) (t, t) htt).hasFDerivWithinAt
      have hc_d' : HasDerivAt (fun s : ℝ ↦ (s, s)) (1, 1) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_id t)
      have hc_d : HasDerivWithinAt (fun s : ℝ ↦ (s, s)) (1, 1) (Ioo 0 x) t :=
        hc_d'.hasDerivWithinAt
      have hcomp : HasDerivWithinAt (fun s ↦ H (s, s))
          (fderivWithin ℝ H kernelTriangle (t, t) (1, 1)) (Ioo 0 x) t := by
        simpa [Function.comp_def] using
          hH_fd.comp_hasDerivWithinAt (f := fun s : ℝ ↦ (s, s)) t hc_d fun s hs ↦
            (mem_kernelTriangle_iff (p := (s, s))).2 ⟨hs.1.le, le_rfl, hs.2.le.trans hx.2⟩
      have hval : fderivWithin ℝ H kernelTriangle (t, t) (1, 1) =
          triPartialFst H (t, t) + triPartialSnd H (t, t) := by
        have heq : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> norm_num
        rw [heq, map_add, triPartialFst_def, triPartialSnd_def]
      rw [hval, hD t ht1] at hcomp
      exact hcomp.hasDerivAt (isOpen_Ioo.mem_nhds ht)
    have hint : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 x := intervalIntegrable_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx_pos.le hc hd hint
    rw [intervalIntegral.integral_zero] at hftc
    dsimp [φ] at hftc
    linarith [h0]

/-- Uniqueness on `kernelTriangle` (`D`) for solutions of `IsKernelKTypeSolOn μ diagCoeff q`. -/
theorem isKernelKTypeSolOn_eqOn {μ diagCoeff q : ℝ} {K₁ K₂ : ℝ × ℝ → ℝ}
    (h₁ : IsKernelKTypeSolOn μ diagCoeff q K₁) (h₂ : IsKernelKTypeSolOn μ diagCoeff q K₂) :
    EqOn K₁ K₂ kernelTriangle := by
  rw [isKernelKTypeSolOn_iff] at h₁ h₂
  let H : ℝ × ℝ → ℝ := fun p ↦ K₁ p - K₂ p
  have hH_cd : ContDiffOn ℝ 2 H kernelTriangle := h₁.1.sub h₂.1
  have hH_pde : ∀ p ∈ kernelTriangle,
      triPartialFst (triPartialFst H) p - triPartialSnd (triPartialSnd H) p = μ * H p := by
    intro p hp
    have htp := triPartial_sub h₁.1 h₂.1 hp
    dsimp [H]
    rw [htp.2.2.1, htp.2.2.2]
    linarith [h₁.2.1 p hp, h₂.2.1 p hp]
  have hH_diagD : ∀ x ∈ Icc (0 : ℝ) 1, triPartialFst H (x, x) + triPartialSnd H (x, x) = 0 := by
    intro x hx
    have htp := triPartial_sub h₁.1 h₂.1
      ((mem_kernelTriangle_iff (p := (x, x))).2 ⟨hx.1, le_rfl, hx.2⟩)
    dsimp [H]
    rw [htp.1, htp.2.1]
    linarith [h₁.2.2.1 x hx, h₂.2.2.1 x hx]
  have hH0 : H (0, 0) = 0 := by dsimp [H]; rw [h₁.2.2.2.2, h₂.2.2.2.2, sub_zero]
  have hH_diag0 := diag_vanish_of_triDeriv_eq_zero hH_cd hH0 hH_diagD
  have hH_bdry : ∀ x ∈ Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) * (triPartialFst H (x, 0) - triPartialSnd H (x, 0)) =
        1 * (1 / 2 : ℝ) * (triPartialFst H (x, 0) + triPartialSnd H (x, 0)) - q * H (x, 0) := by
    intro x hx
    have htp := triPartial_sub h₁.1 h₂.1
      ((mem_kernelTriangle_iff (p := (x, 0))).2 ⟨le_rfl, hx.1, hx.2⟩)
    dsimp [H]
    rw [htp.2.1]
    have hb : triPartialSnd K₁ (x, 0) - triPartialSnd K₂ (x, 0) = q * H (x, 0) := by
      rw [h₁.2.2.2.1 x hx, h₂.2.2.2.1 x hx]
      dsimp [H]; ring
    dsimp [H] at hb
    linarith
  have hzero := eq_zero_on_kernelTriangle_of_char_homog (by norm_num : |(1 : ℝ)| ≤ 1)
    hH_cd hH_pde hH_diag0 hH_diagD hH_bdry
  intro p hp
  exact sub_eq_zero.mp (hzero hp)

/-- Uniqueness on `kernelTriangle` (`D`) for solutions of `IsKernelMTypeSolOn μ diagCoeff`. -/
theorem isKernelMTypeSolOn_eqOn {μ diagCoeff : ℝ} {M₁ M₂ : ℝ × ℝ → ℝ}
    (h₁ : IsKernelMTypeSolOn μ diagCoeff M₁) (h₂ : IsKernelMTypeSolOn μ diagCoeff M₂) :
    EqOn M₁ M₂ kernelTriangle := by
  rw [isKernelMTypeSolOn_iff] at h₁ h₂
  let H : ℝ × ℝ → ℝ := fun p ↦ M₁ p - M₂ p
  have hH_cd : ContDiffOn ℝ 2 H kernelTriangle := h₁.1.sub h₂.1
  let refl : ℝ × ℝ → ℝ × ℝ := fun p ↦ (1 - p.2, 1 - p.1)
  have hrefl_mem : ∀ p ∈ kernelTriangle, refl p ∈ kernelTriangle := by
    intro p hp
    rw [mem_kernelTriangle_iff] at hp ⊢
    exact ⟨by linarith [hp.2.2], by linarith [hp.2.1], by linarith [hp.1]⟩
  have hrefl_cd : ContDiff ℝ ∞ refl := by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (1 - p.2, 1 - p.1))
    fun_prop
  let Hbar : ℝ × ℝ → ℝ := fun p ↦ H (refl p)
  have hHbar_cd : ContDiffOn ℝ 2 Hbar kernelTriangle :=
    hH_cd.comp (hrefl_cd.of_le (by simp)).contDiffOn hrefl_mem
  have hrefl_rel : ∀ p ∈ kernelTriangle,
      triPartialFst Hbar p = -triPartialSnd H (refl p) ∧
      triPartialSnd Hbar p = -triPartialFst H (refl p) := by
    intro p hp
    have hH_fd : HasFDerivWithinAt H (fderivWithin ℝ H kernelTriangle (refl p))
        kernelTriangle (refl p) :=
      (hH_cd.differentiableOn (by simp) (refl p) (hrefl_mem p hp)).hasFDerivWithinAt
    have hR_fd : HasFDerivWithinAt refl (fderiv ℝ refl p) kernelTriangle p :=
      (hrefl_cd.differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt
    have hfeq : fderivWithin ℝ Hbar kernelTriangle p =
        (fderivWithin ℝ H kernelTriangle (refl p)).comp (fderiv ℝ refl p) :=
      (hH_fd.comp p hR_fd hrefl_mem).fderivWithin (uniqueDiffOn_kernelTriangle p hp)
    have hR1 : fderiv ℝ refl p (1, 0) = -((0 : ℝ), (1 : ℝ)) := by
      have hd := (hrefl_cd.differentiable (by simp) p).hasFDerivAt.hasDerivAt_fst
      have h1 : HasDerivAt (fun x ↦ refl (x, p.2)) (0, -1) p.1 :=
        (hasDerivAt_const p.1 (1 - p.2)).prodMk ((hasDerivAt_id p.1).const_sub 1)
      rw [hd.unique h1]
      ext <;> simp
    have hR2 : fderiv ℝ refl p (0, 1) = -((1 : ℝ), (0 : ℝ)) := by
      have hd := (hrefl_cd.differentiable (by simp) p).hasFDerivAt.hasDerivAt_snd
      have h1 : HasDerivAt (fun z ↦ refl (p.1, z)) (-1, 0) p.2 :=
        ((hasDerivAt_id p.2).const_sub 1).prodMk (hasDerivAt_const p.2 (1 - p.1))
      rw [hd.unique h1]
      ext <;> simp
    constructor
    · rw [triPartialFst_def, hfeq, ContinuousLinearMap.comp_apply, hR1, map_neg, triPartialSnd_def]
    · rw [triPartialSnd_def, hfeq, ContinuousLinearMap.comp_apply, hR2, map_neg, triPartialFst_def]
  have hHbar_open : ContDiffOn ℝ 2 Hbar kernelTriangleOpen :=
    hHbar_cd.mono (kernelTriangleOpen_subset_interior.trans interior_subset)
  have hHbar_pde_open : ∀ p ∈ kernelTriangleOpen,
      triPartialFst (triPartialFst Hbar) p - triPartialSnd (triPartialSnd Hbar) p =
        (-μ) * Hbar p := by
    intro p hp
    have hp_tri : p ∈ kernelTriangle := kernelTriangleOpen_subset_interior.trans interior_subset hp
    have htp := triPartial_eq_partial_of_open hHbar_cd hp
    have hrefl_open : refl p ∈ kernelTriangleOpen := by
      rw [mem_kernelTriangleOpen_iff] at hp ⊢
      exact ⟨by linarith [hp.2.2], by linarith [hp.2.1], by linarith [hp.1]⟩
    have hH_open : ContDiffOn ℝ 2 H kernelTriangleOpen :=
      hH_cd.mono (kernelTriangleOpen_subset_interior.trans interior_subset)
    have hev_F : (fun u ↦ partialFst Hbar (u, p.2)) =ᶠ[𝓝 p.1]
        fun u ↦ -partialSnd H (1 - p.2, 1 - u) := by
      have hpre : {u : ℝ | (u, p.2) ∈ kernelTriangleOpen} ∈ 𝓝 p.1 :=
        (isOpen_kernelTriangleOpen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp
      filter_upwards [hpre] with u hu
      have hu_tri := kernelTriangleOpen_subset_interior.trans interior_subset hu
      have hu_open : refl (u, p.2) ∈ kernelTriangleOpen := by
        rw [mem_kernelTriangleOpen_iff] at hu ⊢
        exact ⟨by linarith [hu.2.2], by linarith [hu.2.1], by linarith [hu.1]⟩
      have ht1 := (triPartial_eq_partial_of_open hHbar_cd hu).1
      have ht2 := (hrefl_rel (u, p.2) hu_tri).1
      have ht3 := (triPartial_eq_partial_of_open hH_cd hu_open).2.1
      rw [← ht1, ht2, ht3]
    have hev_S : (fun v ↦ partialSnd Hbar (p.1, v)) =ᶠ[𝓝 p.2]
        fun v ↦ -partialFst H (1 - v, 1 - p.1) := by
      have hpre : {v : ℝ | (p.1, v) ∈ kernelTriangleOpen} ∈ 𝓝 p.2 :=
        (isOpen_kernelTriangleOpen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp
      filter_upwards [hpre] with v hv
      have hv_tri := kernelTriangleOpen_subset_interior.trans interior_subset hv
      have hv_open : refl (p.1, v) ∈ kernelTriangleOpen := by
        rw [mem_kernelTriangleOpen_iff] at hv ⊢
        exact ⟨by linarith [hv.2.2], by linarith [hv.2.1], by linarith [hv.1]⟩
      have ht1 := (triPartial_eq_partial_of_open hHbar_cd hv).2.1
      have ht2 := (hrefl_rel (p.1, v) hv_tri).2
      have ht3 := (triPartial_eq_partial_of_open hH_cd hv_open).1
      rw [← ht1, ht2, ht3]
    have hH_pS : ContDiffOn ℝ 1 (partialSnd H) kernelTriangleOpen :=
      hH_open.partialSnd isOpen_kernelTriangleOpen
    have hH_pF : ContDiffOn ℝ 1 (partialFst H) kernelTriangleOpen :=
      hH_open.partialFst isOpen_kernelTriangleOpen
    have hd1 : HasDerivAt (fun u ↦ -partialSnd H (1 - p.2, 1 - u))
        (partialSnd (partialSnd H) (refl p)) p.1 := by
      have h := ((hH_pS.differentiableOn one_ne_zero (refl p) hrefl_open).differentiableAt
        (isOpen_kernelTriangleOpen.mem_nhds hrefl_open)).hasFDerivAt
      have hc_arg : HasDerivAt (fun u : ℝ ↦ (1 - p.2, 1 - u)) (0, -1) p.1 :=
        (hasDerivAt_const p.1 (1 - p.2)).prodMk ((hasDerivAt_id p.1).const_sub 1)
      have hc := h.comp_hasDerivAt p.1 hc_arg
      have hne : -((fderiv ℝ (partialSnd H) (refl p)) (0, -1)) =
          partialSnd (partialSnd H) (refl p) := by
        have heq : ((0 : ℝ), (-1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) := by ext <;> norm_num
        rw [heq, map_neg, neg_neg, ← h.partialSnd_eq]
      exact hc.neg.congr_deriv hne
    have hd2 : HasDerivAt (fun v ↦ -partialFst H (1 - v, 1 - p.1))
        (partialFst (partialFst H) (refl p)) p.2 := by
      have h := ((hH_pF.differentiableOn one_ne_zero (refl p) hrefl_open).differentiableAt
        (isOpen_kernelTriangleOpen.mem_nhds hrefl_open)).hasFDerivAt
      have hc_arg : HasDerivAt (fun v : ℝ ↦ (1 - v, 1 - p.1)) (-1, 0) p.2 :=
        ((hasDerivAt_id p.2).const_sub 1).prodMk (hasDerivAt_const p.2 (1 - p.1))
      have hc := h.comp_hasDerivAt p.2 hc_arg
      have hne : -((fderiv ℝ (partialFst H) (refl p)) (-1, 0)) =
          partialFst (partialFst H) (refl p) := by
        have heq : ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by ext <;> norm_num
        rw [heq, map_neg, neg_neg, ← h.partialFst_eq]
      exact hc.neg.congr_deriv hne
    have hxx : partialFst (partialFst Hbar) p = partialSnd (partialSnd H) (refl p) := by
      rw [partialFst_def]; exact (hd1.congr_of_eventuallyEq hev_F).deriv
    have hzz : partialSnd (partialSnd Hbar) p = partialFst (partialFst H) (refl p) := by
      rw [partialSnd_def]; exact (hd2.congr_of_eventuallyEq hev_S).deriv
    have htpH := triPartial_eq_partial_of_open hH_cd hrefl_open
    have hsubH := triPartial_sub h₁.1 h₂.1 (hrefl_mem p hp_tri)
    rw [htp.2.2.1, htp.2.2.2, hxx, hzz, ← htpH.2.2.1, ← htpH.2.2.2, hsubH.2.2.1, hsubH.2.2.2]
    dsimp [Hbar]
    linarith [h₁.2.1 (refl p) (hrefl_mem p hp_tri), h₂.2.1 (refl p) (hrefl_mem p hp_tri)]
  have hHbar_pde : ∀ p ∈ kernelTriangle,
      triPartialFst (triPartialFst Hbar) p - triPartialSnd (triPartialSnd Hbar) p =
        (-μ) * Hbar p := by
    have h1_cd : ContDiffOn ℝ 1 (triPartialFst Hbar) kernelTriangle :=
      ((hHbar_cd.fderivWithin uniqueDiffOn_kernelTriangle (m := 1) (by norm_num)).clm_apply
        (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr
          fun q _ ↦ triPartialFst_def Hbar q
    have h2_cd : ContDiffOn ℝ 1 (triPartialSnd Hbar) kernelTriangle :=
      ((hHbar_cd.fderivWithin uniqueDiffOn_kernelTriangle (m := 1) (by norm_num)).clm_apply
        (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr
          fun q _ ↦ triPartialSnd_def Hbar q
    have h11_cont : ContinuousOn (triPartialFst (triPartialFst Hbar)) kernelTriangle :=
      ((h1_cd.fderivWithin uniqueDiffOn_kernelTriangle (m := 0)
        (by norm_num)).continuousOn.clm_apply
          (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr
            fun q _ ↦ triPartialFst_def (triPartialFst Hbar) q
    have h22_cont : ContinuousOn (triPartialSnd (triPartialSnd Hbar)) kernelTriangle :=
      ((h2_cd.fderivWithin uniqueDiffOn_kernelTriangle (m := 0)
        (by norm_num)).continuousOn.clm_apply
          (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr
            fun q _ ↦ triPartialSnd_def (triPartialSnd Hbar) q
    have hdiff_cont : ContinuousOn
        (fun p ↦ (triPartialFst (triPartialFst Hbar) p - triPartialSnd (triPartialSnd Hbar) p) -
          (-μ) * Hbar p) kernelTriangle :=
      (h11_cont.sub h22_cont).sub (continuousOn_const.mul hHbar_cd.continuousOn)
    have hsub_cl : kernelTriangle ⊆ closure kernelTriangleOpen := by
      intro p hp
      let seg : ℝ → ℝ × ℝ := fun t ↦ (1 - t) • p + t • ((1 / 2 : ℝ), (1 / 4 : ℝ))
      have htend : Tendsto seg (𝓝[>] 0) (𝓝 p) := by
        have hc : Continuous seg :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have h0 : seg 0 = p := by simp [seg]
        exact h0 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine mem_closure_iff_nhds.2 fun s hs ↦ ?_
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), seg t ∈ kernelTriangleOpen ∩ s := by
        have hmem_Ioo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
        filter_upwards [htend.eventually hs, hmem_Ioo] with t hts ht
        refine ⟨?_, hts⟩
        rw [mem_kernelTriangleOpen_iff]
        rw [mem_kernelTriangle_iff] at hp
        dsimp [seg]
        exact ⟨by nlinarith [hp.1, ht.1, ht.2], by nlinarith [hp.2.1, ht.1, ht.2],
          by nlinarith [hp.2.2, ht.1, ht.2]⟩
      obtain ⟨t, ht⟩ := (hev.and self_mem_nhdsWithin).exists
      exact ⟨seg t, ht.1.2, ht.1.1⟩
    intro p hp
    exact sub_eq_zero.mp (Set.EqOn.of_subset_closure
      (fun q hq ↦ sub_eq_zero.2 (hHbar_pde_open q hq)) hdiff_cont continuousOn_const
      (kernelTriangleOpen_subset_interior.trans interior_subset) hsub_cl hp)
  have hHbar_x0 : ∀ x ∈ Icc (0 : ℝ) 1, Hbar (x, 0) = 0 := by
    intro x hx
    dsimp [Hbar, refl, H]
    rw [sub_zero, h₁.2.2.2 (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      h₂.2.2.2 (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩, sub_zero]
  have hHbar_diagD : ∀ x ∈ Icc (0 : ℝ) 1,
      triPartialFst Hbar (x, x) + triPartialSnd Hbar (x, x) = 0 := by
    intro x hx
    have hxx : (x, x) ∈ kernelTriangle :=
      (mem_kernelTriangle_iff (p := (x, x))).2 ⟨hx.1, le_rfl, hx.2⟩
    have hr := hrefl_rel (x, x) hxx
    have hrefl_xx : refl (x, x) = (1 - x, 1 - x) := rfl
    have hx1 : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have htp := triPartial_sub h₁.1 h₂.1
      ((mem_kernelTriangle_iff (p := (1 - x, 1 - x))).2 ⟨hx1.1, le_rfl, hx1.2⟩)
    rw [hr.1, hr.2, hrefl_xx, htp.1, htp.2.1]
    linarith [h₁.2.2.1 (1 - x) hx1, h₂.2.2.1 (1 - x) hx1]
  have hHbar_00 : Hbar (0, 0) = 0 := hHbar_x0 0 ⟨le_rfl, zero_le_one⟩
  have hHbar_diag0 := diag_vanish_of_triDeriv_eq_zero hHbar_cd hHbar_00 hHbar_diagD
  have hHbar_fst0 : ∀ x ∈ Icc (0 : ℝ) 1, triPartialFst Hbar (x, 0) = 0 := by
    intro x hx
    have hx0 : (x, 0) ∈ kernelTriangle :=
      (mem_kernelTriangle_iff (p := (x, 0))).2 ⟨le_rfl, hx.1, hx.2⟩
    have hH_fd : HasFDerivWithinAt Hbar (fderivWithin ℝ Hbar kernelTriangle (x, 0))
        kernelTriangle (x, 0) :=
      (hHbar_cd.differentiableOn (by simp) (x, 0) hx0).hasFDerivWithinAt
    have hc_d' : HasDerivAt (fun t : ℝ ↦ (t, (0 : ℝ))) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ))
    have hc_d : HasDerivWithinAt (fun t : ℝ ↦ (t, (0 : ℝ))) (1, 0) (Icc 0 1) x :=
      hc_d'.hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun t : ℝ ↦ Hbar (t, 0))
        (fderivWithin ℝ Hbar kernelTriangle (x, 0) (1, 0)) (Icc 0 1) x := by
      simpa [Function.comp_def] using
        hH_fd.comp_hasDerivWithinAt (f := fun t : ℝ ↦ (t, (0 : ℝ))) x hc_d fun t ht ↦
          (mem_kernelTriangle_iff (p := (t, 0))).2 ⟨le_rfl, ht.1, ht.2⟩
    have hzero_d : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Icc 0 1) x :=
      (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt
    have hcomp' : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ))
        (fderivWithin ℝ Hbar kernelTriangle (x, 0) (1, 0)) (Icc 0 1) x :=
      hcomp.congr (fun t ht ↦ (hHbar_x0 t ht).symm) (hHbar_x0 x hx).symm
    have hun : fderivWithin ℝ Hbar kernelTriangle (x, 0) (1, 0) = 0 :=
      (hcomp'.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)).symm.trans
        (hzero_d.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx))
    simpa [triPartialFst_def] using hun
  have hHbar_bdry : ∀ x ∈ Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) * (triPartialFst Hbar (x, 0) - triPartialSnd Hbar (x, 0)) =
        (-1) * (1 / 2 : ℝ) * (triPartialFst Hbar (x, 0) + triPartialSnd Hbar (x, 0)) -
          0 * Hbar (x, 0) := by
    intro x hx
    rw [hHbar_fst0 x hx]
    ring
  have hzero := eq_zero_on_kernelTriangle_of_char_homog (by norm_num : |(-1 : ℝ)| ≤ 1)
    hHbar_cd hHbar_pde hHbar_diag0 hHbar_diagD hHbar_bdry
  intro p hp
  have hp_refl := hrefl_mem p hp
  have hp_eq : Hbar (refl p) = 0 := hzero hp_refl
  have hrefl_inv : refl (refl p) = p := by
    ext <;> dsimp [refl] <;> ring
  rw [show Hbar (refl p) = H (refl (refl p)) from rfl, hrefl_inv] at hp_eq
  exact sub_eq_zero.mp hp_eq

/-! ### 3. Lemmas 3.1 and 4.1, and Inverse Kernel Uniqueness -/

/-- Uniqueness for `(5)`: any solution `K` of `IsKernelKTypeSolOn c₀ (-(c₀ / 2)) q` agrees
with `kernelK c₀ q` on `kernelTriangle`. -/
theorem kernelK_unique_of_isKernelKTypeSolOn {c₀ q : ℝ} {K : ℝ × ℝ → ℝ}
    (hK : IsKernelKTypeSolOn c₀ (-(c₀ / 2)) q K) :
    EqOn K (kernelK c₀ q) kernelTriangle :=
  isKernelKTypeSolOn_eqOn hK (kernelK_isKernelKTypeSolOn c₀ q)

/-- **Lemma 3.1**: Equation `(5)` has a unique `C²(D)` solution,
given in closed form by `(6)` (`kernelK c₀ q`). -/
theorem lemma_3_1_kernelK_unique {c₀ : ℝ} (hc₀ : 0 < c₀) (q : ℝ) :
    IsKernelKTypeSolOn c₀ (-(c₀ / 2)) q (kernelK c₀ q) ∧
      (∀ K : ℝ × ℝ → ℝ,
        IsKernelKTypeSolOn c₀ (-(c₀ / 2)) q K → EqOn K (kernelK c₀ q) kernelTriangle) ∧
      (∀ x z : ℝ, 0 ≤ z → z < x →
        kernelK c₀ q (x, z) =
          -c₀ * x * (Real.besselI 1 (√(c₀ * (x ^ 2 - z ^ 2))) / √(c₀ * (x ^ 2 - z ^ 2))) +
            (q * c₀ / √(c₀ + q ^ 2)) * ∫ τ in (0 : ℝ)..(x - z),
              Real.exp (-q * τ / 2) *
                Real.besselI 0 (√(c₀ * (x + z) * (x - z - τ))) *
                Real.sinh (√(c₀ + q ^ 2) / 2 * τ)) :=
  ⟨kernelK_isKernelKTypeSolOn c₀ q, fun _ hK ↦ kernelK_unique_of_isKernelKTypeSolOn hK,
    fun _ _ hz hzx ↦ kernelK_eq_bessel hc₀ q hz hzx⟩

/-- Uniqueness for `(10)`: any solution `L` of `IsKernelKTypeSolOn (-c₀) (-(c₀ / 2)) q` agrees
with `kernelL c₀ q` on `kernelTriangle`. -/
theorem kernelL_unique_of_isKernelKTypeSolOn {c₀ q : ℝ} {L : ℝ × ℝ → ℝ}
    (hL : IsKernelKTypeSolOn (-c₀) (-(c₀ / 2)) q L) :
    EqOn L (kernelL c₀ q) kernelTriangle :=
  isKernelKTypeSolOn_eqOn hL (kernelL_isKernelKTypeSolOn c₀ q)

/-- Uniqueness for `(22)`: any solution `M` of `IsKernelMTypeSolOn c₀ (-(c₀ / 2))` agrees
with `kernelM c₀` on `kernelTriangle`. -/
theorem kernelM_unique_of_isKernelMTypeSolOn {c₀ : ℝ} {M : ℝ × ℝ → ℝ}
    (hM : IsKernelMTypeSolOn c₀ (-(c₀ / 2)) M) :
    EqOn M (kernelM c₀) kernelTriangle :=
  isKernelMTypeSolOn_eqOn hM (kernelM_isKernelMTypeSolOn c₀)

/-- **Lemma 4.1**: Equation `(22)` admits a unique `C²(D)`
solution, given in closed form by `kernelM c₀`. -/
theorem lemma_4_1_kernelM_unique {c₀ : ℝ} (hc₀ : 0 < c₀) :
    IsKernelMTypeSolOn c₀ (-(c₀ / 2)) (kernelM c₀) ∧
      (∀ M : ℝ × ℝ → ℝ,
        IsKernelMTypeSolOn c₀ (-(c₀ / 2)) M → EqOn M (kernelM c₀) kernelTriangle) ∧
      (∀ x z : ℝ, z < x → x ≤ 1 →
        kernelM c₀ (x, z) =
          c₀ * (1 - x) *
            (Real.besselJ 1 (√(c₀ * (z ^ 2 - x ^ 2 + 2 * (x - z)))) /
              √(c₀ * (z ^ 2 - x ^ 2 + 2 * (x - z))))) :=
  ⟨kernelM_isKernelMTypeSolOn c₀, fun _ hM ↦ kernelM_unique_of_isKernelMTypeSolOn hM,
    fun _ _ hzx hx1 ↦ kernelM_eq_besselJ hc₀ hzx hx1⟩

/-- Uniqueness for `(31)`: any solution `N` of `IsKernelMTypeSolOn (-c₀) (-(c₀ / 2))` agrees
with `kernelN c₀` on `kernelTriangle`. -/
theorem kernelN_unique_of_isKernelMTypeSolOn {c₀ : ℝ} {N : ℝ × ℝ → ℝ}
    (hN : IsKernelMTypeSolOn (-c₀) (-(c₀ / 2)) N) :
    EqOn N (kernelN c₀) kernelTriangle :=
  isKernelMTypeSolOn_eqOn hN (kernelN_isKernelMTypeSolOn c₀)

end Papers.arxiv_2406_11264
