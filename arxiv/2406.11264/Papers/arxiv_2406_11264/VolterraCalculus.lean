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

public import Papers.arxiv_2406_11264.SystemsDefs

import PaperLib.Analysis.PDE.NonlinearGoursat.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Volterra Integral Transform Regularity and Parabolic PDE Calculus

Establishes continuity on `\overline{Q}_T`, first and second spatial differentiability
(`partialFst`, `spatialDeriv`, `partialFst ∘ partialFst`), temporal differentiability via an
`ε`-cutoff integration-by-parts and uniform-limit argument, and the general `C^{2,1}(Q_T)`
parabolic PDE transformation formula for the signed Volterra integral transform
`(V_s K u)(x, t) := u(x, t) + s ∫_0^x K(x, z) u(z, t) dz`, specialized to `volterraFwd`
(`s = -1`) and `volterraBwd` (`s = 1`). All results use only standard Lean axioms.

## Main declarations

* `volterraSigned`, `volterraSigned_def`, `volterraSigned_apply`,
  `volterraFwd_eq_volterraSigned`, `volterraBwd_eq_volterraSigned`: unified signed Volterra
  operator and identification with `volterraFwd` and `volterraBwd`.
* `continuousOn_volterraSigned`, `continuousOn_volterraFwd`, `continuousOn_volterraBwd`:
  joint space-time continuity on `\overline{Q}_T`.
* `partialFst_volterraSigned_eq`, `spatialDeriv_volterraSigned_eq`,
  `partialFst_partialFst_volterraSigned_eq`: first and second spatial derivative identities on
  `Q_T` and `[0, 1) × (0, T)`.
* `partialSnd_volterraSigned_eq`: temporal derivative identity via `ε`-cutoff and uniform
  convergence of derivatives.
* `isC21On_volterraSigned_of_pde`, `volterraSigned_pde_eq`, `isC21On_volterraFwd_of_pde`,
  `volterraFwd_pde_eq`, `isC21On_volterraBwd_of_pde`, `volterraBwd_pde_eq`: `C^{2,1}` regularity
  and PDE/boundary transformation laws.

## Source correspondence

* `ISS_Dirichlet_arxiv_0617.tex` (`arXiv:2406.11264`, §3 Lemma
  `lem.1'` `(7)`, `(8)`, `(11)`, §4 Lemma `lem.2'` `(27)`, `(28)`, `(32)`, §5 Lemma
  `observer inverse transfer` `(34)`-`(36)`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Interval

namespace Papers.arxiv_2406_11264

/-! ### 1. Signed Volterra Operator and Boundary Evaluations -/

/-- Unified signed spatial Volterra integral transform:
`(V_s K u)(x, t) := u(x, t) + s ∫_0^x K(x, z) u(z, t) dz`. -/
def volterraSigned (s : ℝ) (K u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  u p + s * ∫ z in (0 : ℝ)..p.1, K (p.1, z) * u (z, p.2)

theorem volterraSigned_def (s : ℝ) (K u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    volterraSigned s K u p = u p + s * ∫ z in (0 : ℝ)..p.1, K (p.1, z) * u (z, p.2) := by
  rfl

@[simp]
theorem volterraSigned_apply (s : ℝ) (K u : ℝ × ℝ → ℝ) (x t : ℝ) :
    volterraSigned s K u (x, t) = u (x, t) + s * ∫ z in (0 : ℝ)..x, K (x, z) * u (z, t) := by
  rfl

/-- `volterraFwd` is `volterraSigned (-1)`. -/
theorem volterraFwd_eq_volterraSigned (K u : ℝ × ℝ → ℝ) :
    volterraFwd K u = volterraSigned (-1) K u := by
  funext p
  rw [volterraFwd_def, volterraSigned_def]
  ring

/-- `volterraBwd` is `volterraSigned 1`. -/
theorem volterraBwd_eq_volterraSigned (L u : ℝ × ℝ → ℝ) :
    volterraBwd L u = volterraSigned 1 L u := by
  funext p
  rw [volterraBwd_def, volterraSigned_def]
  ring

theorem volterraSigned_zero_left (s : ℝ) (K u : ℝ × ℝ → ℝ) (t : ℝ) :
    volterraSigned s K u (0, t) = u (0, t) := by
  simp [volterraSigned_apply]

theorem volterraFwd_zero_left (K u : ℝ × ℝ → ℝ) (t : ℝ) :
    volterraFwd K u (0, t) = u (0, t) := by
  simp [volterraFwd_apply]

theorem volterraBwd_zero_left (L u : ℝ × ℝ → ℝ) (t : ℝ) :
    volterraBwd L u (0, t) = u (0, t) := by
  simp [volterraBwd_apply]

theorem volterraSigned_one_left (s : ℝ) (K u : ℝ × ℝ → ℝ) (t : ℝ) :
    volterraSigned s K u (1, t) = u (1, t) + s * ∫ z in (0 : ℝ)..1, K (1, z) * u (z, t) := by
  rw [volterraSigned_apply]

theorem volterraFwd_one_left (K u : ℝ × ℝ → ℝ) (t : ℝ) :
    volterraFwd K u (1, t) = u (1, t) - ∫ z in (0 : ℝ)..1, K (1, z) * u (z, t) := by
  rw [volterraFwd_apply]

theorem volterraBwd_one_left (L w : ℝ × ℝ → ℝ) (t : ℝ) :
    volterraBwd L w (1, t) = w (1, t) + ∫ z in (0 : ℝ)..1, L (1, z) * w (z, t) := by
  rw [volterraBwd_apply]

theorem volterraSigned_one_left_of_kernel_zero {s : ℝ} {K u : ℝ × ℝ → ℝ}
    (hK1 : ∀ z ∈ Icc (0 : ℝ) 1, K (1, z) = 0) (t : ℝ) :
    volterraSigned s K u (1, t) = u (1, t) := by
  rw [volterraSigned_one_left]
  have hint : (∫ z in (0 : ℝ)..1, K (1, z) * u (z, t)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
    · simp
    · intro z hz
      rw [Set.uIcc_of_le zero_le_one] at hz
      dsimp only
      rw [hK1 z hz, zero_mul]
  rw [hint, mul_zero, add_zero]

theorem volterraFwd_one_left_of_kernel_zero {K u : ℝ × ℝ → ℝ}
    (hK1 : ∀ z ∈ Icc (0 : ℝ) 1, K (1, z) = 0) (t : ℝ) :
    volterraFwd K u (1, t) = u (1, t) := by
  rw [volterraFwd_eq_volterraSigned]
  exact volterraSigned_one_left_of_kernel_zero hK1 t

theorem volterraBwd_one_left_of_kernel_zero {L w : ℝ × ℝ → ℝ}
    (hL1 : ∀ z ∈ Icc (0 : ℝ) 1, L (1, z) = 0) (t : ℝ) :
    volterraBwd L w (1, t) = w (1, t) := by
  rw [volterraBwd_eq_volterraSigned]
  exact volterraSigned_one_left_of_kernel_zero hL1 t

theorem volterraSigned_zero_right (s : ℝ) (K u : ℝ × ℝ → ℝ) (x : ℝ) :
    volterraSigned s K u (x, 0) = u (x, 0) + s * ∫ z in (0 : ℝ)..x, K (x, z) * u (z, 0) := by
  rw [volterraSigned_apply]

theorem volterraSigned_init_eq_of_eqOn_Ioo {s : ℝ} {K u : ℝ × ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hu₀ : ∀ z ∈ Ioo (0 : ℝ) 1, u (z, 0) = u₀ z) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    volterraSigned s K u (x, 0) = u₀ x + s * ∫ z in (0 : ℝ)..x, K (x, z) * u₀ z := by
  rw [volterraSigned_apply, hu₀ x hx]
  congr 2
  rw [intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_of_le hx.1.le]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
  rw [hu₀ z ⟨hz.1, hz.2.trans_lt hx.2⟩]

theorem volterraFwd_init_eq_of_eqOn_Ioo {K u : ℝ × ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hu₀ : ∀ z ∈ Ioo (0 : ℝ) 1, u (z, 0) = u₀ z) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    volterraFwd K u (x, 0) = volterraFwd01 K u₀ x := by
  rw [volterraFwd_eq_volterraSigned, volterraSigned_init_eq_of_eqOn_Ioo hu₀ hx,
    volterraFwd01_apply]
  ring

theorem volterraBwd_init_eq_of_eqOn_Ioo {L w : ℝ × ℝ → ℝ} {w₀ : ℝ → ℝ}
    (hw₀ : ∀ z ∈ Ioo (0 : ℝ) 1, w (z, 0) = w₀ z) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    volterraBwd L w (x, 0) = volterraBwd01 L w₀ x := by
  rw [volterraBwd_eq_volterraSigned, volterraSigned_init_eq_of_eqOn_Ioo hw₀ hx,
    volterraBwd01_apply]
  ring

/-! ### 2. Joint Space-Time Continuity on Closed Rectangles -/

private theorem intervalIntegrable_kernel_slice {a b : ℝ} {K u : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K kernelTriangle)
    (hu : ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ Icc a b))
    {y t c d : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc a b)
    (hc : c ∈ Icc (0 : ℝ) y) (hd : d ∈ Icc (0 : ℝ) y) :
    IntervalIntegrable (fun z ↦ K (y, z) * u (z, t)) volume c d := by
  have hcont : ContinuousOn (fun z ↦ K (y, z) * u (z, t)) (Icc (0 : ℝ) y) := by
    refine (hK.comp (continuousOn_const.prodMk continuousOn_id) fun z hz ↦ ?_).mul
      (hu.comp (continuousOn_id.prodMk continuousOn_const) fun z hz ↦ ?_)
    · exact mem_kernelTriangle_iff.2 ⟨hz.1, hz.2, hy.2⟩
    · exact ⟨⟨hz.1, hz.2.trans hy.2⟩, ht⟩
  exact (hcont.mono (Set.uIcc_subset_Icc hc hd)).intervalIntegrable

private theorem continuousOn_volterraIntegral_Icc {a b : ℝ} {K u : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K kernelTriangle)
    (hu : ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ z in (0 : ℝ)..p.1, K (p.1, z) * u (z, p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty_of_lt hba]
  have hS_cpt : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  have ha_mem : (0, a) ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hab⟩⟩
  obtain ⟨MK, hMK⟩ := isCompact_kernelTriangle.exists_bound_of_continuousOn hK
  obtain ⟨Mu, hMu⟩ := hS_cpt.exists_bound_of_continuousOn hu
  have hMK_nn : 0 ≤ MK := le_trans (norm_nonneg _) (hMK (0, 0) (by simp))
  have hMu_nn : 0 ≤ Mu := le_trans (norm_nonneg _) (hMu (0, a) ha_mem)
  have hunifK := Metric.uniformContinuousOn_iff.1
    (isCompact_kernelTriangle.uniformContinuousOn_of_continuous hK)
  have hunifu := Metric.uniformContinuousOn_iff.1
    (hS_cpt.uniformContinuousOn_of_continuous hu)
  rw [Metric.continuousOn_iff]
  rintro ⟨x₀, t₀⟩ hx₀ ε hε
  obtain ⟨δK, hδK, hballK⟩ := hunifK (ε / (3 * (Mu + 1))) (by positivity)
  obtain ⟨δu, hδu, hballu⟩ := hunifu (ε / (3 * (MK + 1))) (by positivity)
  let δ := min δK (min δu (ε / (3 * (MK * Mu + 1))))
  have hδ : 0 < δ := lt_min hδK (lt_min hδu (by positivity))
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨x, t⟩ hxt hdist
  have hdx : |x - x₀| < δ := by
    have hle : dist x x₀ ≤ dist (x, t) (x₀, t₀) := by rw [Prod.dist_eq]; exact le_max_left _ _
    simpa [Real.dist_eq] using hle.trans_lt hdist
  have hdt : |t - t₀| < δ := by
    have hle : dist t t₀ ≤ dist (x, t) (x₀, t₀) := by rw [Prod.dist_eq]; exact le_max_right _ _
    simpa [Real.dist_eq] using hle.trans_lt hdist
  have hx : x ∈ Icc (0 : ℝ) 1 := hxt.1
  have ht : t ∈ Icc a b := hxt.2
  have hx0 : x₀ ∈ Icc (0 : ℝ) 1 := hx₀.1
  have ht0 : t₀ ∈ Icc a b := hx₀.2
  set m := min x x₀
  have hm0 : 0 ≤ m := le_min hx.1 hx0.1
  have hmx : m ≤ x := min_le_left x x₀
  have hmx0 : m ≤ x₀ := min_le_right x x₀
  have hm1 : m ≤ 1 := hmx.trans hx.2
  have hm_mem_x : m ∈ Icc (0 : ℝ) x := ⟨hm0, hmx⟩
  have hm_mem_x0 : m ∈ Icc (0 : ℝ) x₀ := ⟨hm0, hmx0⟩
  have h0_mem_x : (0 : ℝ) ∈ Icc (0 : ℝ) x := ⟨le_rfl, hx.1⟩
  have h0_mem_x0 : (0 : ℝ) ∈ Icc (0 : ℝ) x₀ := ⟨le_rfl, hx0.1⟩
  have hx_mem_x : x ∈ Icc (0 : ℝ) x := ⟨hx.1, le_rfl⟩
  have hx0_mem_x0 : x₀ ∈ Icc (0 : ℝ) x₀ := ⟨hx0.1, le_rfl⟩
  have hf_0m := intervalIntegrable_kernel_slice hK hu hx ht h0_mem_x hm_mem_x
  have hf_mx := intervalIntegrable_kernel_slice hK hu hx ht hm_mem_x hx_mem_x
  have hg_0m := intervalIntegrable_kernel_slice hK hu hx0 ht0 h0_mem_x0 hm_mem_x0
  have hg_mx0 := intervalIntegrable_kernel_slice hK hu hx0 ht0 hm_mem_x0 hx0_mem_x0
  have hsplit1 : (∫ z in (0 : ℝ)..x, K (x, z) * u (z, t)) =
      (∫ z in (0 : ℝ)..m, K (x, z) * u (z, t)) + ∫ z in m..x, K (x, z) * u (z, t) :=
    (intervalIntegral.integral_add_adjacent_intervals hf_0m hf_mx).symm
  have hsplit2 : (∫ z in (0 : ℝ)..x₀, K (x₀, z) * u (z, t₀)) =
      (∫ z in (0 : ℝ)..m, K (x₀, z) * u (z, t₀)) + ∫ z in m..x₀, K (x₀, z) * u (z, t₀) :=
    (intervalIntegral.integral_add_adjacent_intervals hg_0m hg_mx0).symm
  have hmain_bound : |∫ z in (0 : ℝ)..m, (K (x, z) * u (z, t) - K (x₀, z) * u (z, t₀))| ≤
      (ε / (3 * (Mu + 1)) * Mu + MK * (ε / (3 * (MK + 1)))) * m := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := m)
      (f := fun z ↦ K (x, z) * u (z, t) - K (x₀, z) * u (z, t₀))
      (C := ε / (3 * (Mu + 1)) * Mu + MK * (ε / (3 * (MK + 1)))) fun z hz ↦ ?_
    · simpa [Real.norm_eq_abs, abs_of_nonneg hm0] using hle
    · rw [Set.uIoc_of_le hm0] at hz
      have hz0 : 0 ≤ z := hz.1.le
      have hzm : z ≤ m := hz.2
      have hzx : z ≤ x := hzm.trans hmx
      have hzx0 : z ≤ x₀ := hzm.trans hmx0
      have hz1 : z ≤ 1 := hzm.trans hm1
      have hKx : (x, z) ∈ kernelTriangle := mem_kernelTriangle_iff.2 ⟨hz0, hzx, hx.2⟩
      have hKx0 : (x₀, z) ∈ kernelTriangle := mem_kernelTriangle_iff.2 ⟨hz0, hzx0, hx0.2⟩
      have huz : (z, t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b := ⟨⟨hz0, hz1⟩, ht⟩
      have huz0 : (z, t₀) ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b := ⟨⟨hz0, hz1⟩, ht0⟩
      have hdk : dist (x, z) (x₀, z) < δK := by
        have : dist (x, z) (x₀, z) = |x - x₀| := by simp [Prod.dist_eq, Real.dist_eq]
        rw [this]
        exact hdx.trans_le (min_le_left _ _)
      have hdu : dist (z, t) (z, t₀) < δu := by
        have : dist (z, t) (z, t₀) = |t - t₀| := by simp [Prod.dist_eq, Real.dist_eq]
        rw [this]
        exact hdt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hK_diff : |K (x, z) - K (x₀, z)| ≤ ε / (3 * (Mu + 1)) := by
        simpa [Real.dist_eq] using (hballK (x, z) hKx (x₀, z) hKx0 hdk).le
      have hu_diff : |u (z, t) - u (z, t₀)| ≤ ε / (3 * (MK + 1)) := by
        simpa [Real.dist_eq] using (hballu (z, t) huz (z, t₀) huz0 hdu).le
      have hu_bd : |u (z, t)| ≤ Mu := by simpa [Real.norm_eq_abs] using hMu (z, t) huz
      have hK_bd : |K (x₀, z)| ≤ MK := by simpa [Real.norm_eq_abs] using hMK (x₀, z) hKx0
      rw [Real.norm_eq_abs]
      calc |K (x, z) * u (z, t) - K (x₀, z) * u (z, t₀)|
          = |(K (x, z) - K (x₀, z)) * u (z, t) + K (x₀, z) * (u (z, t) - u (z, t₀))| := by
              ring_nf
        _ ≤ |(K (x, z) - K (x₀, z)) * u (z, t)| + |K (x₀, z) * (u (z, t) - u (z, t₀))| :=
              abs_add_le _ _
        _ = |K (x, z) - K (x₀, z)| * |u (z, t)| + |K (x₀, z)| * |u (z, t) - u (z, t₀)| := by
              rw [abs_mul, abs_mul]
        _ ≤ ε / (3 * (Mu + 1)) * Mu + MK * (ε / (3 * (MK + 1))) := by
              exact add_le_add
                (mul_le_mul hK_diff hu_bd (abs_nonneg _) (by positivity))
                (mul_le_mul hK_bd hu_diff (abs_nonneg _) hMK_nn)
  have hmain_le : |∫ z in (0 : ℝ)..m, (K (x, z) * u (z, t) - K (x₀, z) * u (z, t₀))| ≤
      2 * ε / 3 := by
    have h1 : ε / (3 * (Mu + 1)) * Mu ≤ ε / 3 := by
      have : Mu ≤ Mu + 1 := by linarith
      calc ε / (3 * (Mu + 1)) * Mu = (ε / 3) * (Mu / (Mu + 1)) := by field_simp
        _ ≤ (ε / 3) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 this)
            (by positivity)
        _ = ε / 3 := mul_one _
    have h2 : MK * (ε / (3 * (MK + 1))) ≤ ε / 3 := by
      have : MK ≤ MK + 1 := by linarith
      calc MK * (ε / (3 * (MK + 1))) = (ε / 3) * (MK / (MK + 1)) := by field_simp
        _ ≤ (ε / 3) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 this)
            (by positivity)
        _ = ε / 3 := mul_one _
    have hc_le : ε / (3 * (Mu + 1)) * Mu + MK * (ε / (3 * (MK + 1))) ≤ 2 * ε / 3 := by linarith
    calc |∫ z in (0 : ℝ)..m, (K (x, z) * u (z, t) - K (x₀, z) * u (z, t₀))|
        ≤ (ε / (3 * (Mu + 1)) * Mu + MK * (ε / (3 * (MK + 1)))) * m := hmain_bound
      _ ≤ (2 * ε / 3) * m := mul_le_mul_of_nonneg_right hc_le hm0
      _ ≤ (2 * ε / 3) * 1 := mul_le_mul_of_nonneg_left hm1 (by positivity)
      _ = 2 * ε / 3 := mul_one _
  have htail_lt : |(∫ z in m..x, K (x, z) * u (z, t)) - ∫ z in m..x₀, K (x₀, z) * u (z, t₀)| <
      ε / 3 := by
    have hdx_tail : |x - x₀| < ε / (3 * (MK * Mu + 1)) :=
      hdx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hmul_tail : (MK * Mu + 1) * |x - x₀| < ε / 3 := by
      calc (MK * Mu + 1) * |x - x₀|
          < (MK * Mu + 1) * (ε / (3 * (MK * Mu + 1))) :=
              mul_lt_mul_of_pos_left hdx_tail (by positivity)
        _ = ε / 3 := by field_simp
    rcases le_total x x₀ with hxx0 | hx0x
    · have hm_eq : m = x := min_eq_left hxx0
      have h0 : (∫ z in m..x, K (x, z) * u (z, t)) = 0 := by
        rw [hm_eq, intervalIntegral.integral_same]
      rw [h0, zero_sub, abs_neg]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := m) (b := x₀)
        (f := fun z ↦ K (x₀, z) * u (z, t₀)) (C := MK * Mu) fun z hz ↦ ?_
      · rw [Real.norm_eq_abs, hm_eq, abs_of_nonneg (sub_nonneg.2 hxx0)] at hle
        rw [hm_eq]
        calc |∫ z in x..x₀, K (x₀, z) * u (z, t₀)|
            ≤ MK * Mu * (x₀ - x) := hle
          _ = MK * Mu * |x - x₀| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxx0)]
          _ ≤ (MK * Mu + 1) * |x - x₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < ε / 3 := hmul_tail
      · rw [Set.uIoc_of_le hmx0, hm_eq] at hz
        have hKx0 : (x₀, z) ∈ kernelTriangle :=
          mem_kernelTriangle_iff.2 ⟨hx.1.trans hz.1.le, hz.2, hx0.2⟩
        have huz0 : (z, t₀) ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b :=
          ⟨⟨hx.1.trans hz.1.le, hz.2.trans hx0.2⟩, ht0⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using hMK (x₀, z) hKx0)
          (by simpa [Real.norm_eq_abs] using hMu (z, t₀) huz0) (abs_nonneg _) hMK_nn
    · have hm_eq : m = x₀ := min_eq_right hx0x
      have h0 : (∫ z in m..x₀, K (x₀, z) * u (z, t₀)) = 0 := by
        rw [hm_eq, intervalIntegral.integral_same]
      rw [h0, sub_zero]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := m) (b := x)
        (f := fun z ↦ K (x, z) * u (z, t)) (C := MK * Mu) fun z hz ↦ ?_
      · rw [Real.norm_eq_abs, hm_eq, abs_of_nonneg (sub_nonneg.2 hx0x)] at hle
        rw [hm_eq]
        calc |∫ z in x₀..x, K (x, z) * u (z, t)|
            ≤ MK * Mu * (x - x₀) := hle
          _ = MK * Mu * |x - x₀| := by rw [abs_of_nonneg (sub_nonneg.2 hx0x)]
          _ ≤ (MK * Mu + 1) * |x - x₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < ε / 3 := hmul_tail
      · rw [Set.uIoc_of_le hmx, hm_eq] at hz
        have hKx : (x, z) ∈ kernelTriangle :=
          mem_kernelTriangle_iff.2 ⟨hx0.1.trans hz.1.le, hz.2, hx.2⟩
        have huz : (z, t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b :=
          ⟨⟨hx0.1.trans hz.1.le, hz.2.trans hx.2⟩, ht⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using hMK (x, z) hKx)
          (by simpa [Real.norm_eq_abs] using hMu (z, t) huz) (abs_nonneg _) hMK_nn
  rw [Real.dist_eq, hsplit1, hsplit2]
  have hsub_int : (∫ z in (0 : ℝ)..m, K (x, z) * u (z, t)) -
      (∫ z in (0 : ℝ)..m, K (x₀, z) * u (z, t₀)) =
      ∫ z in (0 : ℝ)..m, (K (x, z) * u (z, t) - K (x₀, z) * u (z, t₀)) :=
    (intervalIntegral.integral_sub hf_0m hg_0m).symm
  have hrw : (∫ z in (0 : ℝ)..m, K (x, z) * u (z, t)) + (∫ z in m..x, K (x, z) * u (z, t)) -
      ((∫ z in (0 : ℝ)..m, K (x₀, z) * u (z, t₀)) + ∫ z in m..x₀, K (x₀, z) * u (z, t₀)) =
      (∫ z in (0 : ℝ)..m, (K (x, z) * u (z, t) - K (x₀, z) * u (z, t₀))) +
        ((∫ z in m..x, K (x, z) * u (z, t)) - ∫ z in m..x₀, K (x₀, z) * u (z, t₀)) := by
    rw [← hsub_int]; ring
  rw [hrw]
  calc |(∫ z in (0 : ℝ)..m, (K (x, z) * u (z, t) - K (x₀, z) * u (z, t₀))) +
          ((∫ z in m..x, K (x, z) * u (z, t)) - ∫ z in m..x₀, K (x₀, z) * u (z, t₀))|
      ≤ |∫ z in (0 : ℝ)..m, (K (x, z) * u (z, t) - K (x₀, z) * u (z, t₀))| +
          |(∫ z in m..x, K (x, z) * u (z, t)) - ∫ z in m..x₀, K (x₀, z) * u (z, t₀)| :=
          abs_add_le _ _
    _ < 2 * ε / 3 + ε / 3 := add_lt_add_of_le_of_lt hmain_le htail_lt
    _ = ε := by ring

private theorem continuousOn_volterraIntegral_openTime {T : ℝ} {K u : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K kernelTriangle) (hu : ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ z in (0 : ℝ)..p.1, K (p.1, z) * u (z, p.2))
      (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) := by
  intro p₀ hp₀
  rcases p₀ with ⟨x₀, t₀⟩
  obtain ⟨hx₀, ht₀⟩ := hp₀
  dsimp only at hx₀ ht₀
  let a := t₀ / 2
  let b := (t₀ + T) / 2
  have ha0 : 0 < a := half_pos ht₀.1
  have hbt : b < T := by dsimp only [b]; linarith [ht₀.2]
  have hat0 : a < t₀ := by dsimp only [a]; linarith [ht₀.1]
  have ht0b : t₀ < b := by dsimp only [b]; linarith [ht₀.2]
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc a b ⊆ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T :=
    Set.prod_mono Subset.rfl fun t ht ↦ ⟨ha0.trans_le ht.1, ht.2.trans_lt hbt⟩
  have hcont_sub := continuousOn_volterraIntegral_Icc hK (hu.mono hsub)
  have hmem_nhds : Icc (0 : ℝ) 1 ×ˢ Icc a b ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T] (x₀, t₀) := by
    have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioo a b) := isOpen_univ.prod isOpen_Ioo
    have hnhds : (univ : Set ℝ) ×ˢ Ioo a b ∈ 𝓝 (x₀, t₀) :=
      hopen.mem_nhds ⟨mem_univ _, ⟨hat0, ht0b⟩⟩
    refine Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hnhds)) ?_
    rintro ⟨x, t⟩ ⟨hxt, _, ht_ab⟩
    exact ⟨hxt.1, Ioo_subset_Icc_self ht_ab⟩
  exact (hcont_sub (x₀, t₀) ⟨hx₀, ⟨hat0.le, ht0b.le⟩⟩).mono_of_mem_nhdsWithin hmem_nhds

/-- Joint space-time continuity of `volterraSigned s K u` on `\overline{Q}_T`. -/
theorem continuousOn_volterraSigned {T s : ℝ} {K u : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K kernelTriangle) (hu : ContinuousOn u (qtClosed T)) :
    ContinuousOn (volterraSigned s K u) (qtClosed T) := by
  have hint : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ z in (0 : ℝ)..p.1, K (p.1, z) * u (z, p.2))
      (qtClosed T) := by
    rw [qtClosed_def] at hu ⊢
    exact continuousOn_volterraIntegral_Icc hK hu
  exact (hu.add (continuousOn_const.mul hint)).congr fun p _ ↦ volterraSigned_def s K u p

/-- Joint space-time continuity of `volterraFwd K u` on `\overline{Q}_T`. -/
theorem continuousOn_volterraFwd {T : ℝ} {K u : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K kernelTriangle) (hu : ContinuousOn u (qtClosed T)) :
    ContinuousOn (volterraFwd K u) (qtClosed T) := by
  rw [volterraFwd_eq_volterraSigned]
  exact continuousOn_volterraSigned hK hu

/-- Joint space-time continuity of `volterraBwd L w` on `\overline{Q}_T`. -/
theorem continuousOn_volterraBwd {T : ℝ} {L w : ℝ × ℝ → ℝ}
    (hL : ContinuousOn L kernelTriangle) (hw : ContinuousOn w (qtClosed T)) :
    ContinuousOn (volterraBwd L w) (qtClosed T) := by
  rw [volterraBwd_eq_volterraSigned]
  exact continuousOn_volterraSigned hL hw

/-! ### 3. Spatial Differentiability (`partialFst`, `spatialDeriv`, `partialFst ∘ partialFst`) -/

private theorem contDiff_partialFst_of_contDiff {n : WithTop ℕ∞} {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ (n + 1) F) : ContDiff ℝ n (partialFst F) :=
  contDiffOn_univ.1 (hF.contDiffOn.partialFst isOpen_univ)

private theorem contDiff_partialSnd_of_contDiff {n : WithTop ℕ∞} {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ (n + 1) F) : ContDiff ℝ n (partialSnd F) :=
  contDiffOn_univ.1 (hF.contDiffOn.partialSnd isOpen_univ)

private theorem contDiff_partialFst_of_two {K : ℝ × ℝ → ℝ} (hK : ContDiff ℝ 2 K) :
    ContDiff ℝ 1 (partialFst K) :=
  contDiff_partialFst_of_contDiff (by convert hK using 2; norm_num)

private theorem contDiff_partialSnd_of_two {K : ℝ × ℝ → ℝ} (hK : ContDiff ℝ 2 K) :
    ContDiff ℝ 1 (partialSnd K) :=
  contDiff_partialSnd_of_contDiff (by convert hK using 2; norm_num)

private theorem continuous_partialFst_partialFst_of_two {K : ℝ × ℝ → ℝ} (hK : ContDiff ℝ 2 K) :
    Continuous (partialFst (partialFst K)) :=
  (contDiff_partialFst_of_contDiff (n := 0)
    (by simpa using contDiff_partialFst_of_two hK)).continuous

private theorem continuous_partialSnd_partialSnd_of_two {K : ℝ × ℝ → ℝ} (hK : ContDiff ℝ 2 K) :
    Continuous (partialSnd (partialSnd K)) :=
  (contDiff_partialSnd_of_contDiff (n := 0)
    (by simpa using contDiff_partialSnd_of_two hK)).continuous

private theorem hasDerivAt_volterraKernel_diag {T : ℝ} {M u : ℝ × ℝ → ℝ}
    (hM : ContDiff ℝ 1 M) (hu : ContinuousOn u (qtClosed T)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∀ x : ℝ,
      HasDerivAt (fun y ↦ ∫ z in (0 : ℝ)..y, M (y, z) * u (max 0 (min 1 z), t))
        ((∫ z in (0 : ℝ)..x, partialFst M (x, z) * u (max 0 (min 1 z), t)) +
          M (x, x) * u (max 0 (min 1 x), t)) x := by
  let uExt : ℝ → ℝ := fun z ↦ u (max 0 (min 1 z), t)
  have huExt_cont : Continuous uExt := by
    refine hu.comp_continuous ((continuous_const.max (continuous_const.min continuous_id)).prodMk
      continuous_const) fun z ↦ mem_qtClosed_iff.2 ⟨⟨le_max_left _ _, ?_⟩, ht⟩
    exact max_le zero_le_one (min_le_left _ _)
  let J : ℝ × ℝ → ℝ := fun p ↦ ∫ z in (0 : ℝ)..p.2, M (p.1, z) * uExt z
  let P : ℝ × ℝ → ℝ := fun p ↦ ∫ z in (0 : ℝ)..p.2, partialFst M (p.1, z) * uExt z
  let Q : ℝ × ℝ → ℝ := fun p ↦ M (p.1, p.2) * uExt p.2
  have hM_diff : ∀ q : ℝ × ℝ, DifferentiableAt ℝ M q := fun q ↦
    (hM.differentiable one_ne_zero q)
  have hPM_cont : Continuous (partialFst M) :=
    (contDiff_partialFst_of_contDiff (n := 0) (by simpa using hM)).continuous
  have hF_fst : ∀ p : ℝ × ℝ,
      HasDerivAt (fun y ↦ J (y, p.2)) (P p) p.1 := by
    rintro ⟨x₀, v₀⟩
    let s : Set ℝ := Ioo (x₀ - 1) (x₀ + 1)
    let K_rect : Set (ℝ × ℝ) := Icc (x₀ - 1) (x₀ + 1) ×ˢ [[(0 : ℝ), v₀]]
    have hK_cpt : IsCompact K_rect := isCompact_Icc.prod isCompact_uIcc
    have hG_cont : Continuous (fun q : ℝ × ℝ ↦ partialFst M q * uExt q.2) :=
      hPM_cont.mul (huExt_cont.comp continuous_snd)
    obtain ⟨C, hC⟩ := hK_cpt.exists_bound_of_continuousOn hG_cont.continuousOn
    have hF_meas : ∀ᶠ y in 𝓝 x₀,
        AEStronglyMeasurable (fun z ↦ M (y, z) * uExt z) (volume.restrict (Ι 0 v₀)) := by
      refine Filter.Eventually.of_forall fun y ↦ ?_
      have hc : Continuous (fun z ↦ M (y, z) * uExt z) :=
        (hM.continuous.comp (continuous_const.prodMk continuous_id)).mul huExt_cont
      exact hc.continuousOn.aestronglyMeasurable measurableSet_uIoc
    have hF_int : IntervalIntegrable (fun z ↦ M (x₀, z) * uExt z) volume 0 v₀ :=
      ((hM.continuous.comp
        (continuous_const.prodMk continuous_id)).mul huExt_cont).intervalIntegrable 0 v₀
    have hF'_meas :
        AEStronglyMeasurable (fun z ↦ partialFst M (x₀, z) * uExt z)
          (volume.restrict (Ι 0 v₀)) :=
      (hPM_cont.comp (continuous_const.prodMk continuous_id) |>.mul
        huExt_cont).continuousOn.aestronglyMeasurable measurableSet_uIoc
    have h_diff : ∀ᵐ z ∂volume, z ∈ Ι 0 v₀ → ∀ y ∈ s,
        HasDerivAt (fun y' ↦ M (y', z) * uExt z) (partialFst M (y, z) * uExt z) y := by
      refine Filter.Eventually.of_forall fun z _ y _ ↦ ?_
      have hd : HasDerivAt (fun y' ↦ M (y', z)) (partialFst M (y, z)) y := by
        have hfd := (hM_diff (y, z)).hasFDerivAt
        simpa [hfd.partialFst_eq] using hfd.hasDerivAt_fst
      exact hd.mul_const (uExt z)
    have h_bound : ∀ᵐ z ∂volume, z ∈ Ι 0 v₀ → ∀ y ∈ s,
        ‖partialFst M (y, z) * uExt z‖ ≤ C := by
      refine Filter.Eventually.of_forall fun z hz y hy ↦ ?_
      exact hC (y, z) ⟨Ioo_subset_Icc_self hy, Set.uIoc_subset_uIcc hz⟩
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Ioo_mem_nhds (by linarith) (by linarith)) hF_meas hF_int hF'_meas
      h_bound intervalIntegrable_const h_diff).2
  have hF_snd : ∀ p : ℝ × ℝ, HasDerivAt (fun w ↦ J (p.1, w)) (Q p) p.2 := by
    rintro ⟨x₀, v₀⟩
    have hc : Continuous (fun z ↦ M (x₀, z) * uExt z) :=
      (hM.continuous.comp (continuous_const.prodMk continuous_id)).mul huExt_cont
    exact (hc.integral_hasStrictDerivAt 0 v₀).hasDerivAt
  have hP_cont : Continuous P := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x₀, v₀⟩
    let a := min x₀ 0 - 1
    let b := max x₀ 0 + 1
    let c := min v₀ 0 - 1
    let d := max v₀ 0 + 1
    have hc0 : (0 : ℝ) ∈ Icc c d :=
      ⟨by linarith [min_le_right v₀ 0], by linarith [le_max_right v₀ 0]⟩
    have hG_cont : ContinuousOn (fun q : ℝ × ℝ ↦ partialFst M q * uExt q.2)
        (Icc a b ×ˢ Icc c d) :=
      (hPM_cont.mul (huExt_cont.comp continuous_snd)).continuousOn
    have hJcont := TauCeti.PDE.continuousOn_verticalIntegral_rect_banach hc0 hG_cont
    have hopen : IsOpen (Ioo a b ×ˢ Ioo c d) := isOpen_Ioo.prod isOpen_Ioo
    have hp_mem : (x₀, v₀) ∈ Ioo a b ×ˢ Ioo c d :=
      ⟨⟨by linarith [min_le_left x₀ 0], by linarith [le_max_left x₀ 0]⟩,
       ⟨by linarith [min_le_left v₀ 0], by linarith [le_max_left v₀ 0]⟩⟩
    exact (hJcont (x₀, v₀)
      ⟨Ioo_subset_Icc_self hp_mem.1, Ioo_subset_Icc_self hp_mem.2⟩).continuousAt
      (Filter.mem_of_superset (hopen.mem_nhds hp_mem)
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  have hQ_cont : Continuous Q := (hM.continuous.mul (huExt_cont.comp continuous_snd))
  have hP_cd : ContDiffOn ℝ (0 : ℕ) P univ := by
    rw [Nat.cast_zero, contDiffOn_zero]
    exact hP_cont.continuousOn
  have hQ_cd : ContDiffOn ℝ (0 : ℕ) Q univ := by
    rw [Nat.cast_zero, contDiffOn_zero]
    exact hQ_cont.continuousOn
  have hJ_cd : ContDiffOn ℝ 1 J univ := by
    simpa using TauCeti.PDE.contDiffOn_succ_of_hasDerivAt_slices_banach
      isOpen_univ hP_cd hQ_cd (fun p _ ↦ hF_fst p) (fun p _ ↦ hF_snd p)
  intro x
  have hd := hasDerivAt_comp_graph_real isOpen_univ hJ_cd (mem_univ (x, x)) (hasDerivAt_id x)
  have hpf : partialFst J (x, x) = P (x, x) := (hF_fst (x, x)).deriv
  have hps : partialSnd J (x, x) = Q (x, x) := (hF_snd (x, x)).deriv
  dsimp only [id] at hd
  rw [hpf, hps, mul_one] at hd
  exact hd

private theorem hasDerivAt_volterraIntegral_fst {T : ℝ} {M u : ℝ × ℝ → ℝ}
    (hM : ContDiff ℝ 1 M) (hu : ContinuousOn u (qtClosed T))
    {x t : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivAt (fun y ↦ ∫ z in (0 : ℝ)..y, M (y, z) * u (z, t))
      (M (x, x) * u (x, t) + ∫ z in (0 : ℝ)..x, partialFst M (x, z) * u (z, t)) x := by
  have hd := hasDerivAt_volterraKernel_diag hM hu ht x
  have h_uext_x : u (max 0 (min 1 x), t) = u (x, t) := by
    rw [min_eq_right hx.2.le, max_eq_right hx.1.le]
  have h_int_eq : (∫ z in (0 : ℝ)..x, partialFst M (x, z) * u (max 0 (min 1 z), t)) =
      ∫ z in (0 : ℝ)..x, partialFst M (x, z) * u (z, t) := by
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le hx.1.le] at hz
    rw [min_eq_right (hz.2.trans hx.2.le), max_eq_right hz.1]
  have hev : (fun y ↦ ∫ z in (0 : ℝ)..y, M (y, z) * u (z, t)) =ᶠ[𝓝 x]
      fun y ↦ ∫ z in (0 : ℝ)..y, M (y, z) * u (max 0 (min 1 z), t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le hy.1.le] at hz
    rw [min_eq_right (hz.2.trans hy.2.le), max_eq_right hz.1]
  rw [h_uext_x, h_int_eq, add_comm] at hd
  exact hd.congr_of_eventuallyEq hev

private theorem hasDerivWithinAt_volterraIntegral_zero {T : ℝ} {M u : ℝ × ℝ → ℝ}
    (hM : ContDiff ℝ 1 M) (hu : ContinuousOn u (qtClosed T))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun y ↦ ∫ z in (0 : ℝ)..y, M (y, z) * u (z, t))
      (M (0, 0) * u (0, t)) (Ici (0 : ℝ)) 0 := by
  have hd := (hasDerivAt_volterraKernel_diag hM hu ht 0).hasDerivWithinAt (s := Ici (0 : ℝ))
  have hev : (fun y ↦ ∫ z in (0 : ℝ)..y, M (y, z) * u (z, t)) =ᶠ[𝓝[Ici (0 : ℝ)] 0]
      fun y ↦ ∫ z in (0 : ℝ)..y, M (y, z) * u (max 0 (min 1 z), t) := by
    have hmem : Ico (0 : ℝ) 1 ∈ 𝓝[Ici (0 : ℝ)] (0 : ℝ) :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
    filter_upwards [hmem] with y hy
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le hy.1] at hz
    rw [min_eq_right (hz.2.trans hy.2.le), max_eq_right hz.1]
  have h0 : max (0 : ℝ) (min 1 0) = 0 := by norm_num
  rw [intervalIntegral.integral_same, zero_add, h0] at hd
  exact hd.congr_of_eventuallyEq hev (by simp)

/-- First-coordinate differentiability of `volterraSigned s K u` on `Q_T`. -/
theorem differentiableAt_fst_volterraSigned {T s : ℝ} {K u : ℝ × ℝ → ℝ}
    (hK : ContDiff ℝ 2 K) (hu : IsC21On u T) {pt : ℝ × ℝ} (hpt : pt ∈ qtOpen T) :
    DifferentiableAt ℝ (fun x ↦ volterraSigned s K u (x, pt.2)) pt.1 := by
  rcases pt with ⟨x, t⟩
  obtain ⟨hx, ht⟩ := mem_qtOpen_iff.1 hpt
  rw [isC21On_iff] at hu
  have hK1 : ContDiff ℝ 1 K := hK.of_le (by norm_num)
  have hu_diff := hu.2.1 (x, t) hpt
  have hint_diff :=
    (hasDerivAt_volterraIntegral_fst hK1 hu.1 hx (Ioo_subset_Icc_self ht)).differentiableAt
  simpa [volterraSigned_apply] using hu_diff.fun_add (hint_diff.const_mul s)

/-- Explicit formula for `partialFst (volterraSigned s K u)` on `Q_T`. -/
theorem partialFst_volterraSigned_eq {T s : ℝ} {K u : ℝ × ℝ → ℝ}
    (hK : ContDiff ℝ 2 K) (hu : IsC21On u T) {pt : ℝ × ℝ} (hpt : pt ∈ qtOpen T) :
    partialFst (volterraSigned s K u) pt =
      partialFst u pt +
        s * (K (pt.1, pt.1) * u pt +
          ∫ z in (0 : ℝ)..pt.1, partialFst K (pt.1, z) * u (z, pt.2)) := by
  rcases pt with ⟨x, t⟩
  obtain ⟨hx, ht⟩ := mem_qtOpen_iff.1 hpt
  rw [isC21On_iff] at hu
  have hK1 : ContDiff ℝ 1 K := hK.of_le (by norm_num)
  have hu_hd := (hu.2.1 (x, t) hpt).hasDerivAt
  have hint_hd := hasDerivAt_volterraIntegral_fst hK1 hu.1 hx (Ioo_subset_Icc_self ht)
  have hsum := hu_hd.fun_add (hint_hd.const_mul s)
  rw [partialFst_def]
  exact hsum.deriv

/-- Right-hand boundary differentiability of `volterraSigned s K u` at `x = 0` for `t ∈ (0, T)`. -/
theorem differentiableWithinAt_zero_volterraSigned {T s : ℝ} {K u : ℝ × ℝ → ℝ}
    (hK : ContDiff ℝ 2 K) (hu : IsC21On u T) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    DifferentiableWithinAt ℝ (fun x ↦ volterraSigned s K u (x, t)) (Ici (0 : ℝ)) 0 := by
  rw [isC21On_iff] at hu
  have hK1 : ContDiff ℝ 1 K := hK.of_le (by norm_num)
  have hu_diff := hu.2.2.2.2.2.2.2.1 t ht
  have hint_diff :=
    (hasDerivWithinAt_volterraIntegral_zero hK1 hu.1
      (Ioo_subset_Icc_self ht)).differentiableWithinAt
  simpa [volterraSigned_apply] using hu_diff.fun_add (hint_diff.const_mul s)

/-- Explicit formula for `spatialDeriv (volterraSigned s K u)` on `[0, 1) × (0, T)`. -/
theorem spatialDeriv_volterraSigned_eq {T s : ℝ} {K u : ℝ × ℝ → ℝ}
    (hK : ContDiff ℝ 2 K) (hu : IsC21On u T)
    {pt : ℝ × ℝ} (hpt : pt ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) :
    spatialDeriv (volterraSigned s K u) pt =
      spatialDeriv u pt +
        s * (K (pt.1, pt.1) * u pt +
          ∫ z in (0 : ℝ)..pt.1, partialFst K (pt.1, z) * u (z, pt.2)) := by
  rcases pt with ⟨x, t⟩
  obtain ⟨hx, ht⟩ := hpt
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · have hK1 : ContDiff ℝ 1 K := hK.of_le (by norm_num)
    rw [isC21On_iff] at hu
    have hu_hd : HasDerivWithinAt (fun y ↦ u (y, t)) (spatialDeriv u (0, t)) (Ici (0 : ℝ)) 0 := by
      rw [spatialDeriv_def]
      exact (hu.2.2.2.2.2.2.2.1 t ht).hasDerivWithinAt
    have hint_hd := hasDerivWithinAt_volterraIntegral_zero hK1 hu.1 (Ioo_subset_Icc_self ht)
    have hsum := hu_hd.fun_add (hint_hd.const_mul s)
    have hEq : (fun y ↦ volterraSigned s K u (y, t)) =
        fun y ↦ u (y, t) + s * ∫ z in (0 : ℝ)..y, K (y, z) * u (z, t) := rfl
    rw [spatialDeriv_def, hEq, hsum.derivWithin (uniqueDiffWithinAt_Ici 0)]
    simp
  · have hmem : (x, t) ∈ qtOpen T := mem_qtOpen_iff.2 ⟨⟨hx_pos, hx.2⟩, ht⟩
    rw [spatialDeriv_eq_partialFst hx_pos, spatialDeriv_eq_partialFst hx_pos,
      partialFst_volterraSigned_eq hK hu hmem]

/-- Robin boundary derivative formula at `x = 0` for `volterraSigned s K u`. -/
theorem spatialDeriv_volterraSigned_zero {T s : ℝ} {K u : ℝ × ℝ → ℝ}
    (hK : ContDiff ℝ 2 K) (hu : IsC21On u T) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    spatialDeriv (volterraSigned s K u) (0, t) =
      spatialDeriv u (0, t) + s * K (0, 0) * u (0, t) := by
  rw [spatialDeriv_volterraSigned_eq hK hu ⟨⟨le_rfl, zero_lt_one⟩, ht⟩]
  simp [mul_assoc]

theorem spatialDeriv_volterraFwd_zero {T : ℝ} {K u : ℝ × ℝ → ℝ}
    (hK : ContDiff ℝ 2 K) (hu : IsC21On u T) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    spatialDeriv (volterraFwd K u) (0, t) =
      spatialDeriv u (0, t) - K (0, 0) * u (0, t) := by
  rw [volterraFwd_eq_volterraSigned, spatialDeriv_volterraSigned_zero hK hu ht]
  ring

theorem spatialDeriv_volterraBwd_zero {T : ℝ} {L w : ℝ × ℝ → ℝ}
    (hL : ContDiff ℝ 2 L) (hw : IsC21On w T) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    spatialDeriv (volterraBwd L w) (0, t) =
      spatialDeriv w (0, t) + L (0, 0) * w (0, t) := by
  rw [volterraBwd_eq_volterraSigned, spatialDeriv_volterraSigned_zero hL hw ht]
  ring

private theorem continuousOn_partialFst_volterraSigned {T s : ℝ} {K u : ℝ × ℝ → ℝ}
    (hK : ContDiff ℝ 2 K) (hu : IsC21On u T) :
    ContinuousOn (partialFst (volterraSigned s K u)) (qtOpen T) := by
  have hu' := hu
  rw [isC21On_iff] at hu'
  have hPK_cont : Continuous (partialFst K) :=
    (contDiff_partialFst_of_two hK).continuous
  have hint_cont : ContinuousOn
      (fun pt : ℝ × ℝ ↦ ∫ z in (0 : ℝ)..pt.1, partialFst K (pt.1, z) * u (z, pt.2))
      (qtClosed T) := by
    rw [qtClosed_def]
    exact continuousOn_volterraIntegral_Icc hPK_cont.continuousOn
      (by rw [← qtClosed_def]; exact hu'.1)
  have hdiag_cont : ContinuousOn (fun pt : ℝ × ℝ ↦ K (pt.1, pt.1) * u pt) (qtOpen T) :=
    ((hK.continuous.comp (continuous_fst.prodMk continuous_fst)).continuousOn.mul
      (hu'.1.mono (qtOpen_subset_qtClosed T)))
  have hrhs_cont : ContinuousOn
      (fun pt : ℝ × ℝ ↦ partialFst u pt + s * (K (pt.1, pt.1) * u pt +
        ∫ z in (0 : ℝ)..pt.1, partialFst K (pt.1, z) * u (z, pt.2))) (qtOpen T) :=
    hu'.2.2.1.add (continuousOn_const.mul
      (hdiag_cont.add (hint_cont.mono (qtOpen_subset_qtClosed T))))
  exact hrhs_cont.congr fun pt hpt ↦ partialFst_volterraSigned_eq hK hu hpt

private theorem continuousOn_spatialDeriv_volterraSigned {T s : ℝ} {K u : ℝ × ℝ → ℝ}
    (hK : ContDiff ℝ 2 K) (hu : IsC21On u T) :
    ContinuousOn (spatialDeriv (volterraSigned s K u)) (Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) := by
  have hu' := hu
  rw [isC21On_iff] at hu'
  have hPK_cont : Continuous (partialFst K) :=
    (contDiff_partialFst_of_two hK).continuous
  have hint_cont : ContinuousOn
      (fun pt : ℝ × ℝ ↦ ∫ z in (0 : ℝ)..pt.1, partialFst K (pt.1, z) * u (z, pt.2))
      (qtClosed T) := by
    rw [qtClosed_def]
    exact continuousOn_volterraIntegral_Icc hPK_cont.continuousOn
      (by rw [← qtClosed_def]; exact hu'.1)
  have hsub_qt : Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T ⊆ qtClosed T := by
    rw [qtClosed_def]
    exact Set.prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self
  have hdiag_cont : ContinuousOn (fun pt : ℝ × ℝ ↦ K (pt.1, pt.1) * u pt)
      (Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) :=
    ((hK.continuous.comp (continuous_fst.prodMk continuous_fst)).continuousOn.mul
      (hu'.1.mono hsub_qt))
  have hrhs_cont : ContinuousOn
      (fun pt : ℝ × ℝ ↦ spatialDeriv u pt + s * (K (pt.1, pt.1) * u pt +
        ∫ z in (0 : ℝ)..pt.1, partialFst K (pt.1, z) * u (z, pt.2)))
      (Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) :=
    hu'.2.2.2.2.2.2.2.2.add
      (continuousOn_const.mul (hdiag_cont.add (hint_cont.mono hsub_qt)))
  exact hrhs_cont.congr fun pt hpt ↦ spatialDeriv_volterraSigned_eq hK hu hpt

private theorem hasDerivAt_fst_partialFst_volterraSigned {T s : ℝ} {K u : ℝ × ℝ → ℝ}
    (hK : ContDiff ℝ 2 K) (hu : IsC21On u T) {pt : ℝ × ℝ} (hpt : pt ∈ qtOpen T) :
    HasDerivAt (fun x ↦ partialFst (volterraSigned s K u) (x, pt.2))
      (partialFst (partialFst u) pt + s * ((2 * partialFst K (pt.1, pt.1) +
        partialSnd K (pt.1, pt.1)) * u pt + K (pt.1, pt.1) * partialFst u pt +
        ∫ z in (0 : ℝ)..pt.1, partialFst (partialFst K) (pt.1, z) * u (z, pt.2))) pt.1 := by
  rcases pt with ⟨x, t⟩
  obtain ⟨hx, ht⟩ := mem_qtOpen_iff.1 hpt
  have hu' := hu
  rw [isC21On_iff] at hu'
  have hK1 : ContDiff ℝ 1 K := hK.of_le (by norm_num)
  have hPK : ContDiff ℝ 1 (partialFst K) := contDiff_partialFst_of_two hK
  have hux : HasDerivAt (fun y ↦ u (y, t)) (partialFst u (x, t)) x :=
    (hu'.2.1 (x, t) hpt).hasDerivAt
  have huxx : HasDerivAt (fun y ↦ partialFst u (y, t)) (partialFst (partialFst u) (x, t)) x :=
    (hu'.2.2.2.1 (x, t) hpt).hasDerivAt
  have hKdiag : HasDerivAt (fun y ↦ K (y, y)) (partialFst K (x, x) + partialSnd K (x, x)) x := by
    simpa [mul_one] using
      hasDerivAt_comp_graph_real isOpen_univ hK1.contDiffOn (mem_univ (x, x)) (hasDerivAt_id x)
  have hKu : HasDerivAt (fun y ↦ K (y, y) * u (y, t))
      ((partialFst K (x, x) + partialSnd K (x, x)) * u (x, t) +
        K (x, x) * partialFst u (x, t)) x :=
    hKdiag.mul hux
  have hint_hd := hasDerivAt_volterraIntegral_fst hPK hu'.1 hx (Ioo_subset_Icc_self ht)
  have hsum := huxx.add ((hKu.add hint_hd).const_mul s)
  have hcongr : (fun y ↦ partialFst (volterraSigned s K u) (y, t)) =ᶠ[𝓝 x]
      fun y ↦ partialFst u (y, t) + s * (K (y, y) * u (y, t) +
        ∫ z in (0 : ℝ)..y, partialFst K (y, z) * u (z, t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact partialFst_volterraSigned_eq hK hu (mem_qtOpen_iff.2 ⟨hy, ht⟩)
  refine (hsum.congr_of_eventuallyEq hcongr).congr_deriv ?_
  dsimp only
  ring

/-- Second-order first-coordinate differentiability of `volterraSigned s K u` on `Q_T`. -/
theorem differentiableAt_fst_partialFst_volterraSigned {T s : ℝ}
    {K u : ℝ × ℝ → ℝ} (hK : ContDiff ℝ 2 K) (hu : IsC21On u T)
    {pt : ℝ × ℝ} (hpt : pt ∈ qtOpen T) :
    DifferentiableAt ℝ (fun x ↦ partialFst (volterraSigned s K u) (x, pt.2)) pt.1 :=
  (hasDerivAt_fst_partialFst_volterraSigned hK hu hpt).differentiableAt

/-- Explicit formula for `partialFst (partialFst (volterraSigned s K u))` on `Q_T`. -/
theorem partialFst_partialFst_volterraSigned_eq {T s : ℝ}
    {K u : ℝ × ℝ → ℝ} (hK : ContDiff ℝ 2 K) (hu : IsC21On u T)
    {pt : ℝ × ℝ} (hpt : pt ∈ qtOpen T) :
    partialFst (partialFst (volterraSigned s K u)) pt =
      partialFst (partialFst u) pt +
        s * ((2 * partialFst K (pt.1, pt.1) + partialSnd K (pt.1, pt.1)) * u pt +
          K (pt.1, pt.1) * partialFst u pt +
          ∫ z in (0 : ℝ)..pt.1, partialFst (partialFst K) (pt.1, z) * u (z, pt.2)) :=
  (hasDerivAt_fst_partialFst_volterraSigned hK hu hpt).deriv

private theorem continuousOn_partialFst_partialFst_volterraSigned {T s : ℝ}
    {K u : ℝ × ℝ → ℝ} (hK : ContDiff ℝ 2 K) (hu : IsC21On u T) :
    ContinuousOn (partialFst (partialFst (volterraSigned s K u))) (qtOpen T) := by
  have hu' := hu
  rw [isC21On_iff] at hu'
  have hPK : ContDiff ℝ 1 (partialFst K) := contDiff_partialFst_of_two hK
  have hPS : ContDiff ℝ 1 (partialSnd K) := contDiff_partialSnd_of_two hK
  have hPPK_cont : Continuous (partialFst (partialFst K)) :=
    continuous_partialFst_partialFst_of_two hK
  have hint_cont : ContinuousOn
      (fun pt : ℝ × ℝ ↦ ∫ z in (0 : ℝ)..pt.1, partialFst (partialFst K) (pt.1, z) * u (z, pt.2))
      (qtClosed T) := by
    rw [qtClosed_def]
    exact continuousOn_volterraIntegral_Icc hPPK_cont.continuousOn
      (by rw [← qtClosed_def]; exact hu'.1)
  have hcoeff1 : ContinuousOn
      (fun pt : ℝ × ℝ ↦ (2 * partialFst K (pt.1, pt.1) + partialSnd K (pt.1, pt.1)) * u pt)
      (qtOpen T) :=
    (((continuous_const.mul (hPK.continuous.comp (continuous_fst.prodMk continuous_fst))).add
      (hPS.continuous.comp (continuous_fst.prodMk continuous_fst))).continuousOn.mul
      (hu'.1.mono (qtOpen_subset_qtClosed T)))
  have hcoeff2 : ContinuousOn (fun pt : ℝ × ℝ ↦ K (pt.1, pt.1) * partialFst u pt) (qtOpen T) :=
    (hK.continuous.comp (continuous_fst.prodMk continuous_fst)).continuousOn.mul hu'.2.2.1
  have hrhs_cont : ContinuousOn
      (fun pt : ℝ × ℝ ↦ partialFst (partialFst u) pt +
        s * ((2 * partialFst K (pt.1, pt.1) + partialSnd K (pt.1, pt.1)) * u pt +
          K (pt.1, pt.1) * partialFst u pt +
          ∫ z in (0 : ℝ)..pt.1, partialFst (partialFst K) (pt.1, z) * u (z, pt.2)))
      (qtOpen T) :=
    hu'.2.2.2.2.1.add
      (continuousOn_const.mul ((hcoeff1.add hcoeff2).add
        (hint_cont.mono (qtOpen_subset_qtClosed T))))
  exact hrhs_cont.congr fun pt hpt ↦ partialFst_partialFst_volterraSigned_eq hK hu hpt

/-! ### 4. Temporal Differentiability via `ε`-Cutoff and Integration by Parts -/

private theorem hasDerivAt_cutoff_volterraIntegral {T : ℝ} {K u : ℝ × ℝ → ℝ}
    {α : ℝ → ℝ} {R : ℝ × ℝ → ℝ} (hK : ContDiff ℝ 2 K) (hu : IsC21On u T)
    (hpde : ∀ pt ∈ qtOpen T,
      partialSnd u pt = partialFst (partialFst u) pt + α pt.2 * u pt + R pt)
    {x t₁ t₂ ε : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (ht₁ : 0 < t₁) (ht₂ : t₂ < T)
    (hε : ε ∈ Ioo (0 : ℝ) x) :
    ∀ t ∈ Ioo t₁ t₂,
      HasDerivAt (fun τ ↦ ∫ z in ε..x, K (x, z) * u (z, τ))
        ((K (x, x) * partialFst u (x, t) - partialSnd K (x, x) * u (x, t)) -
          (K (x, ε) * spatialDeriv u (ε, t) - partialSnd K (x, ε) * u (ε, t)) +
          ∫ z in ε..x,
            (partialSnd (partialSnd K) (x, z) * u (z, t) + α t * K (x, z) * u (z, t) +
              K (x, z) * R (z, t))) t := by
  have hu' := hu
  rw [isC21On_iff] at hu'
  have hK1 : ContDiff ℝ 1 K := hK.of_le (by norm_num)
  have hSK : ContDiff ℝ 1 (partialSnd K) := contDiff_partialSnd_of_two hK
  have hSSK_cont : Continuous (partialSnd (partialSnd K)) :=
    continuous_partialSnd_partialSnd_of_two hK
  have hrect_sub : Icc ε x ×ˢ Icc t₁ t₂ ⊆ qtOpen T := fun p hp ↦
    mem_qtOpen_iff.2 ⟨⟨hε.1.trans_le hp.1.1, hp.1.2.trans_lt hx.2⟩,
      ⟨ht₁.trans_le hp.2.1, hp.2.2.trans_lt ht₂⟩⟩
  have hrect_cpt : IsCompact (Icc ε x ×ˢ Icc t₁ t₂) := isCompact_Icc.prod isCompact_Icc
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ K (x, p.1) * partialSnd u p)
      (Icc ε x ×ˢ Icc t₁ t₂) :=
    (hK.continuous.comp (continuous_const.prodMk continuous_fst)).continuousOn.mul
      (hu'.2.2.2.2.2.2.1.mono hrect_sub)
  obtain ⟨C, hC⟩ := hrect_cpt.exists_bound_of_continuousOn hG_cont
  intro t ht
  have ht_Icc : t ∈ Icc t₁ t₂ := Ioo_subset_Icc_self ht
  have hF_meas : ∀ᶠ τ in 𝓝 t,
      AEStronglyMeasurable (fun z ↦ K (x, z) * u (z, τ)) (volume.restrict (Ι ε x)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
    have hτ_closed : τ ∈ Icc 0 T := ⟨(ht₁.trans hτ.1).le, (hτ.2.trans ht₂).le⟩
    have hc : ContinuousOn (fun z ↦ K (x, z) * u (z, τ)) (Icc ε x) :=
      (hK.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
        (hu'.1.comp (continuousOn_id.prodMk continuousOn_const) fun z hz ↦
          mem_qtClosed_iff.2 ⟨⟨(hε.1.trans_le hz.1).le, (hz.2.trans_lt hx.2).le⟩, hτ_closed⟩)
    rw [Set.uIoc_of_le hε.2.le]
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (fun z ↦ K (x, z) * u (z, t)) volume ε x := by
    have ht_closed : t ∈ Icc 0 T := ⟨(ht₁.trans ht.1).le, (ht.2.trans ht₂).le⟩
    have hc : ContinuousOn (fun z ↦ K (x, z) * u (z, t)) (Icc ε x) :=
      (hK.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
        (hu'.1.comp (continuousOn_id.prodMk continuousOn_const) fun z hz ↦
          mem_qtClosed_iff.2 ⟨⟨(hε.1.trans_le hz.1).le, (hz.2.trans_lt hx.2).le⟩, ht_closed⟩)
    exact hc.intervalIntegrable_of_Icc hε.2.le
  have hF'_meas : AEStronglyMeasurable (fun z ↦ K (x, z) * partialSnd u (z, t))
      (volume.restrict (Ι ε x)) := by
    have hc : ContinuousOn (fun z ↦ K (x, z) * partialSnd u (z, t)) (Icc ε x) :=
      (hK.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
        (hu'.2.2.2.2.2.2.1.comp (continuousOn_id.prodMk continuousOn_const) fun z hz ↦
          hrect_sub ⟨hz, ht_Icc⟩)
    rw [Set.uIoc_of_le hε.2.le]
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ z ∂volume, z ∈ Ι ε x → ∀ τ ∈ Ioo t₁ t₂,
      ‖K (x, z) * partialSnd u (z, τ)‖ ≤ C := by
    refine Filter.Eventually.of_forall fun z hz τ hτ ↦ ?_
    rw [Set.uIoc_of_le hε.2.le] at hz
    exact hC (z, τ) ⟨Ioc_subset_Icc_self hz, Ioo_subset_Icc_self hτ⟩
  have h_diff : ∀ᵐ z ∂volume, z ∈ Ι ε x → ∀ τ ∈ Ioo t₁ t₂,
      HasDerivAt (fun s ↦ K (x, z) * u (z, s)) (K (x, z) * partialSnd u (z, τ)) τ := by
    refine Filter.Eventually.of_forall fun z hz τ hτ ↦ ?_
    rw [Set.uIoc_of_le hε.2.le] at hz
    have hmem : (z, τ) ∈ qtOpen T := hrect_sub ⟨Ioc_subset_Icc_self hz, Ioo_subset_Icc_self hτ⟩
    exact (hu'.2.2.2.2.2.1 (z, τ) hmem).hasDerivAt.const_mul (K (x, z))
  have hderiv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds ht) hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  have hz_mem_qt : ∀ z ∈ Icc ε x, (z, t) ∈ qtOpen T := fun z hz ↦ hrect_sub ⟨hz, ht_Icc⟩
  have hibp :
      (∫ z in ε..x,
        (K (x, z) * partialFst (partialFst u) (z, t) -
          partialSnd (partialSnd K) (x, z) * u (z, t))) =
      (K (x, x) * partialFst u (x, t) - partialSnd K (x, x) * u (x, t)) -
        (K (x, ε) * partialFst u (ε, t) - partialSnd K (x, ε) * u (ε, t)) := by
    have hderiv_g : ∀ z ∈ [[ε, x]],
        HasDerivAt (fun y ↦ K (x, y) * partialFst u (y, t) - partialSnd K (x, y) * u (y, t))
          (K (x, z) * partialFst (partialFst u) (z, t) -
            partialSnd (partialSnd K) (x, z) * u (z, t)) z := by
      intro z hz
      rw [Set.uIcc_of_le hε.2.le] at hz
      have hzt := hz_mem_qt z hz
      have hKz : HasDerivAt (fun y ↦ K (x, y)) (partialSnd K (x, z)) z := by
        have hfd := (hK1.differentiable one_ne_zero (x, z)).hasFDerivAt
        simpa [hfd.partialSnd_eq] using hfd.hasDerivAt_snd
      have hSKz :
          HasDerivAt (fun y ↦ partialSnd K (x, y)) (partialSnd (partialSnd K) (x, z)) z := by
        have hfd := (hSK.differentiable one_ne_zero (x, z)).hasFDerivAt
        simpa [hfd.partialSnd_eq] using hfd.hasDerivAt_snd
      have huz : HasDerivAt (fun y ↦ u (y, t)) (partialFst u (z, t)) z :=
        (hu'.2.1 (z, t) hzt).hasDerivAt
      have huxz : HasDerivAt (fun y ↦ partialFst u (y, t)) (partialFst (partialFst u) (z, t)) z :=
        (hu'.2.2.2.1 (z, t) hzt).hasDerivAt
      refine ((hKz.mul huxz).sub (hSKz.mul huz)).congr_deriv ?_
      ring
    have hint_g : IntervalIntegrable
        (fun z ↦ K (x, z) * partialFst (partialFst u) (z, t) -
          partialSnd (partialSnd K) (x, z) * u (z, t)) volume ε x := by
      have hc1 : ContinuousOn (fun z ↦ K (x, z) * partialFst (partialFst u) (z, t)) (Icc ε x) :=
        (hK.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
          (hu'.2.2.2.2.1.comp (continuousOn_id.prodMk continuousOn_const) hz_mem_qt)
      have hc2 : ContinuousOn (fun z ↦ partialSnd (partialSnd K) (x, z) * u (z, t)) (Icc ε x) :=
        (hSSK_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
          (hu'.1.comp (continuousOn_id.prodMk continuousOn_const) fun z hz ↦
            qtOpen_subset_qtClosed T (hz_mem_qt z hz))
      exact (hc1.sub hc2).intervalIntegrable_of_Icc hε.2.le
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_g hint_g
  have hsplit_int :
      (∫ z in ε..x, K (x, z) * partialSnd u (z, t)) =
        (∫ z in ε..x, (K (x, z) * partialFst (partialFst u) (z, t) -
          partialSnd (partialSnd K) (x, z) * u (z, t))) +
        ∫ z in ε..x,
          (partialSnd (partialSnd K) (x, z) * u (z, t) + α t * K (x, z) * u (z, t) +
            K (x, z) * R (z, t)) := by
    have h1 : IntervalIntegrable
        (fun z ↦ K (x, z) * partialFst (partialFst u) (z, t) -
          partialSnd (partialSnd K) (x, z) * u (z, t)) volume ε x := by
      have hc1 : ContinuousOn (fun z ↦ K (x, z) * partialFst (partialFst u) (z, t)) (Icc ε x) :=
        (hK.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
          (hu'.2.2.2.2.1.comp (continuousOn_id.prodMk continuousOn_const) hz_mem_qt)
      have hc2 : ContinuousOn (fun z ↦ partialSnd (partialSnd K) (x, z) * u (z, t)) (Icc ε x) :=
        (hSSK_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
          (hu'.1.comp (continuousOn_id.prodMk continuousOn_const) fun z hz ↦
            qtOpen_subset_qtClosed T (hz_mem_qt z hz))
      exact (hc1.sub hc2).intervalIntegrable_of_Icc hε.2.le
    have h2 : IntervalIntegrable
        (fun z ↦ partialSnd (partialSnd K) (x, z) * u (z, t) + α t * K (x, z) * u (z, t) +
          K (x, z) * R (z, t)) volume ε x := by
      have hc : ContinuousOn (fun z ↦ K (x, z) * partialSnd u (z, t) -
          (K (x, z) * partialFst (partialFst u) (z, t) -
            partialSnd (partialSnd K) (x, z) * u (z, t))) (Icc ε x) := by
        have ha : ContinuousOn (fun z ↦ K (x, z) * partialSnd u (z, t)) (Icc ε x) :=
          (hK.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
            (hu'.2.2.2.2.2.2.1.comp (continuousOn_id.prodMk continuousOn_const) hz_mem_qt)
        have hb1 : ContinuousOn (fun z ↦ K (x, z) * partialFst (partialFst u) (z, t)) (Icc ε x) :=
          (hK.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
            (hu'.2.2.2.2.1.comp (continuousOn_id.prodMk continuousOn_const) hz_mem_qt)
        have hb2 : ContinuousOn (fun z ↦ partialSnd (partialSnd K) (x, z) * u (z, t)) (Icc ε x) :=
          (hSSK_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
            (hu'.1.comp (continuousOn_id.prodMk continuousOn_const) fun z hz ↦
              qtOpen_subset_qtClosed T (hz_mem_qt z hz))
        exact ha.sub (hb1.sub hb2)
      have heq_on : EqOn
          (fun z ↦ K (x, z) * partialSnd u (z, t) -
            (K (x, z) * partialFst (partialFst u) (z, t) -
              partialSnd (partialSnd K) (x, z) * u (z, t)))
          (fun z ↦ partialSnd (partialSnd K) (x, z) * u (z, t) + α t * K (x, z) * u (z, t) +
            K (x, z) * R (z, t)) (Icc ε x) := by
        intro z hz
        have hp := hpde (z, t) (hz_mem_qt z hz)
        dsimp only at hp ⊢
        rw [hp]
        ring
      exact (hc.congr fun z hz ↦ (heq_on hz).symm).intervalIntegrable_of_Icc hε.2.le
    rw [← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le hε.2.le] at hz
    have hp := hpde (z, t) (hz_mem_qt z hz)
    dsimp only at hp ⊢
    rw [hp]
    ring
  refine hderiv.congr_deriv ?_
  rw [hsplit_int, hibp, spatialDeriv_eq_partialFst hε.1]

private theorem hasDerivAt_snd_volterraIntegral_of_pde {T : ℝ} {K u : ℝ × ℝ → ℝ}
    {α : ℝ → ℝ} {R : ℝ × ℝ → ℝ} (hK : ContDiff ℝ 2 K) (hu : IsC21On u T)
    (hα : ContinuousOn α (Icc (0 : ℝ) T))
    (hR : ContinuousOn R (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T))
    (hpde : ∀ pt ∈ qtOpen T,
      partialSnd u pt = partialFst (partialFst u) pt + α pt.2 * u pt + R pt)
    {pt : ℝ × ℝ} (hpt : pt ∈ qtOpen T) :
    HasDerivAt (fun t ↦ ∫ z in (0 : ℝ)..pt.1, K (pt.1, z) * u (z, t))
      ((K (pt.1, pt.1) * partialFst u pt - partialSnd K (pt.1, pt.1) * u pt) -
        (K (pt.1, 0) * spatialDeriv u (0, pt.2) - partialSnd K (pt.1, 0) * u (0, pt.2)) +
        ∫ z in (0 : ℝ)..pt.1,
          (partialSnd (partialSnd K) (pt.1, z) * u (z, pt.2) + α pt.2 * K (pt.1, z) * u (z, pt.2) +
            K (pt.1, z) * R (z, pt.2))) pt.2 := by
  rcases pt with ⟨x, t₀⟩
  obtain ⟨hx, ht₀⟩ := mem_qtOpen_iff.1 hpt
  dsimp only at hx ht₀ ⊢
  have hu' := hu
  rw [isC21On_iff] at hu'
  have hSK : ContDiff ℝ 1 (partialSnd K) := contDiff_partialSnd_of_two hK
  have hSSK_cont : Continuous (partialSnd (partialSnd K)) :=
    continuous_partialSnd_partialSnd_of_two hK
  let t₁ := t₀ / 2
  let t₂ := (t₀ + T) / 2
  have ht₁_pos : 0 < t₁ := half_pos ht₀.1
  have ht₂_lt : t₂ < T := by dsimp only [t₂]; linarith [ht₀.2]
  have ht₀_mem : t₀ ∈ Ioo t₁ t₂ :=
    ⟨by dsimp only [t₁]; linarith [ht₀.1], by dsimp only [t₂]; linarith [ht₀.2]⟩
  let Iε : ℝ → ℝ → ℝ := fun ε t ↦ ∫ z in ε..x, K (x, z) * u (z, t)
  let H : ℝ × ℝ → ℝ := fun p ↦
    partialSnd (partialSnd K) (x, p.1) * u p + α p.2 * K (x, p.1) * u p + K (x, p.1) * R p
  let dIε : ℝ → ℝ → ℝ := fun ε t ↦
    (K (x, x) * partialFst u (x, t) - partialSnd K (x, x) * u (x, t)) -
      (K (x, ε) * spatialDeriv u (ε, t) - partialSnd K (x, ε) * u (ε, t)) +
      ∫ z in ε..x, H (z, t)
  let G : ℝ → ℝ := fun t ↦
    (K (x, x) * partialFst u (x, t) - partialSnd K (x, x) * u (x, t)) -
      (K (x, 0) * spatialDeriv u (0, t) - partialSnd K (x, 0) * u (0, t)) +
      ∫ z in (0 : ℝ)..x, H (z, t)
  have hbox_cpt : IsCompact (Icc (0 : ℝ) x ×ˢ Icc t₁ t₂) := isCompact_Icc.prod isCompact_Icc
  have hbox_sub_closed : Icc (0 : ℝ) x ×ˢ Icc t₁ t₂ ⊆ qtClosed T := fun p hp ↦
    mem_qtClosed_iff.2 ⟨⟨hp.1.1, hp.1.2.trans hx.2.le⟩,
      ⟨(ht₁_pos.trans_le hp.2.1).le, (hp.2.2.trans_lt ht₂_lt).le⟩⟩
  have hbox_sub_spat : Icc (0 : ℝ) x ×ˢ Icc t₁ t₂ ⊆ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T := fun p hp ↦
    ⟨⟨hp.1.1, hp.1.2.trans_lt hx.2⟩, ⟨ht₁_pos.trans_le hp.2.1, hp.2.2.trans_lt ht₂_lt⟩⟩
  have hbox_sub_R : Icc (0 : ℝ) x ×ˢ Icc t₁ t₂ ⊆ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T := fun p hp ↦
    ⟨⟨hp.1.1, hp.1.2.trans hx.2.le⟩, ⟨ht₁_pos.trans_le hp.2.1, hp.2.2.trans_lt ht₂_lt⟩⟩
  let B : ℝ × ℝ → ℝ := fun p ↦ K (x, p.1) * spatialDeriv u p - partialSnd K (x, p.1) * u p
  have hB_cont : ContinuousOn B (Icc (0 : ℝ) x ×ˢ Icc t₁ t₂) :=
    ((hK.continuous.comp (continuous_const.prodMk continuous_fst)).continuousOn.mul
      (hu'.2.2.2.2.2.2.2.2.mono hbox_sub_spat)).sub
      ((hSK.continuous.comp (continuous_const.prodMk continuous_fst)).continuousOn.mul
        (hu'.1.mono hbox_sub_closed))
  have hB_unif :=
    Metric.uniformContinuousOn_iff.1 (hbox_cpt.uniformContinuousOn_of_continuous hB_cont)
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) x ×ˢ Icc t₁ t₂) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ partialSnd (partialSnd K) (x, p.1) * u p)
        (Icc (0 : ℝ) x ×ˢ Icc t₁ t₂) :=
      (hSSK_cont.comp (continuous_const.prodMk continuous_fst)).continuousOn.mul
        (hu'.1.mono hbox_sub_closed)
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ α p.2 * K (x, p.1) * u p)
        (Icc (0 : ℝ) x ×ˢ Icc t₁ t₂) :=
      (((hα.comp continuousOn_snd fun p hp ↦ (mem_qtClosed_iff.1 (hbox_sub_closed hp)).2).mul
        (hK.continuous.comp (continuous_const.prodMk continuous_fst)).continuousOn).mul
        (hu'.1.mono hbox_sub_closed))
    have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ K (x, p.1) * R p) (Icc (0 : ℝ) x ×ˢ Icc t₁ t₂) :=
      (hK.continuous.comp (continuous_const.prodMk continuous_fst)).continuousOn.mul
        (hR.mono hbox_sub_R)
    exact (h1.add h2).add h3
  have ht₁₂_le : t₁ ≤ t₂ := ht₀_mem.1.le.trans ht₀_mem.2.le
  have hbox_mem0 : (0, t₁) ∈ Icc (0 : ℝ) x ×ˢ Icc t₁ t₂ := ⟨⟨le_rfl, hx.1.le⟩, ⟨le_rfl, ht₁₂_le⟩⟩
  obtain ⟨MH, hMH⟩ := hbox_cpt.exists_bound_of_continuousOn hH_cont
  have hMH_nn : 0 ≤ MH := le_trans (norm_nonneg _) (hMH (0, t₁) hbox_mem0)
  have hKu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ K (x, p.1) * u p) (Icc (0 : ℝ) x ×ˢ Icc t₁ t₂) :=
    (hK.continuous.comp (continuous_const.prodMk continuous_fst)).continuousOn.mul
      (hu'.1.mono hbox_sub_closed)
  obtain ⟨MKu, hMKu⟩ := hbox_cpt.exists_bound_of_continuousOn hKu_cont
  have hMKu_nn : 0 ≤ MKu := le_trans (norm_nonneg _) (hMKu (0, t₁) hbox_mem0)
  have hf_diff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo t₁ t₂, HasDerivAt (Iε ε) (dIε ε t) t := by
    filter_upwards [Ioo_mem_nhdsGT hx.1] with ε hε
    exact hasDerivAt_cutoff_volterraIntegral hK hu hpde hx ht₁_pos ht₂_lt hε
  have hfg_pt : ∀ t ∈ Ioo t₁ t₂,
      Tendsto (fun ε ↦ Iε ε t) (𝓝[>] (0 : ℝ)) (𝓝 (∫ z in (0 : ℝ)..x, K (x, z) * u (z, t))) := by
    intro t ht
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hsub_mem : Ioo (0 : ℝ) (min x (δ / (MKu + 1))) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (lt_min hx.1 (by positivity))
    filter_upwards [hsub_mem] with ε hε
    have hε_x : ε < x := hε.2.trans_le (min_le_left _ _)
    have hm0ε : MapsTo (fun z ↦ (z, t)) (Icc (0 : ℝ) ε) (Icc (0 : ℝ) x ×ˢ Icc t₁ t₂) :=
      fun z hz ↦ ⟨⟨hz.1, hz.2.trans hε_x.le⟩, Ioo_subset_Icc_self ht⟩
    have hmεx : MapsTo (fun z ↦ (z, t)) (Icc ε x) (Icc (0 : ℝ) x ×ˢ Icc t₁ t₂) :=
      fun z hz ↦ ⟨⟨hε.1.le.trans hz.1, hz.2⟩, Ioo_subset_Icc_self ht⟩
    have h0ε : IntervalIntegrable (fun z ↦ K (x, z) * u (z, t)) volume 0 ε :=
      (hKu_cont.comp (continuousOn_id.prodMk continuousOn_const) hm0ε).intervalIntegrable_of_Icc
        hε.1.le
    have hεx : IntervalIntegrable (fun z ↦ K (x, z) * u (z, t)) volume ε x :=
      (hKu_cont.comp (continuousOn_id.prodMk continuousOn_const) hmεx).intervalIntegrable_of_Icc
        hε_x.le
    have hsplit : (∫ z in (0 : ℝ)..x, K (x, z) * u (z, t)) - Iε ε t =
        ∫ z in (0 : ℝ)..ε, K (x, z) * u (z, t) := by
      dsimp only [Iε]
      rw [← intervalIntegral.integral_add_adjacent_intervals h0ε hεx]
      ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := ε)
      (f := fun z ↦ K (x, z) * u (z, t)) (C := MKu) fun z hz ↦ ?_
    · rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hε.1.le] at hle
      rw [Real.dist_eq, abs_sub_comm, hsplit]
      calc |∫ z in (0 : ℝ)..ε, K (x, z) * u (z, t)|
          ≤ MKu * ε := hle
        _ ≤ (MKu + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.1.le
        _ < (MKu + 1) * (δ / (MKu + 1)) := mul_lt_mul_of_pos_left
            (hε.2.trans_le (min_le_right _ _)) (by positivity)
        _ = δ := by field_simp
    · rw [Set.uIoc_of_le hε.1.le] at hz
      exact hMKu (z, t) ⟨⟨hz.1.le, hz.2.trans hε_x.le⟩, Ioo_subset_Icc_self ht⟩
  have hf'_unif : TendstoUniformlyOn dIε G (𝓝[>] (0 : ℝ)) (Ioo t₁ t₂) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    obtain ⟨η, hη, hballB⟩ := hB_unif (δ / 2) (half_pos hδ)
    let r := min x (min η (δ / (2 * (MH + 1))))
    have hr : 0 < r := lt_min hx.1 (lt_min hη (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε t ht
    have hε_x : ε < x := hε.2.trans_le (min_le_left _ _)
    have hε_η : ε < η := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hε_δ : ε < δ / (2 * (MH + 1)) :=
      hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have ht_Icc : t ∈ Icc t₁ t₂ := Ioo_subset_Icc_self ht
    have hB_lt : |B (0, t) - B (ε, t)| < δ / 2 := by
      have hdist : dist (0, t) (ε, t) < η := by
        rw [Prod.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hε.1, dist_self]
        exact max_lt hε_η hη
      simpa [Real.dist_eq] using
        hballB (0, t) ⟨⟨le_rfl, hx.1.le⟩, ht_Icc⟩ (ε, t) ⟨⟨hε.1.le, hε_x.le⟩, ht_Icc⟩ hdist
    have hm0ε : MapsTo (fun z ↦ (z, t)) (Icc (0 : ℝ) ε) (Icc (0 : ℝ) x ×ˢ Icc t₁ t₂) :=
      fun z hz ↦ ⟨⟨hz.1, hz.2.trans hε_x.le⟩, ht_Icc⟩
    have hmεx : MapsTo (fun z ↦ (z, t)) (Icc ε x) (Icc (0 : ℝ) x ×ˢ Icc t₁ t₂) :=
      fun z hz ↦ ⟨⟨hε.1.le.trans hz.1, hz.2⟩, ht_Icc⟩
    have hH_0ε : IntervalIntegrable (fun z ↦ H (z, t)) volume 0 ε :=
      (hH_cont.comp (continuousOn_id.prodMk continuousOn_const) hm0ε).intervalIntegrable_of_Icc
        hε.1.le
    have hH_εx : IntervalIntegrable (fun z ↦ H (z, t)) volume ε x :=
      (hH_cont.comp (continuousOn_id.prodMk continuousOn_const) hmεx).intervalIntegrable_of_Icc
        hε_x.le
    have htail_eq : (∫ z in (0 : ℝ)..x, H (z, t)) - (∫ z in ε..x, H (z, t)) =
        ∫ z in (0 : ℝ)..ε, H (z, t) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hH_0ε hH_εx]
      ring
    have htail_lt : |(∫ z in (0 : ℝ)..x, H (z, t)) - (∫ z in ε..x, H (z, t))| < δ / 2 := by
      rw [htail_eq]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := ε)
        (f := fun z ↦ H (z, t)) (C := MH) fun z hz ↦ ?_
      · rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hε.1.le] at hle
        calc |∫ z in (0 : ℝ)..ε, H (z, t)|
            ≤ MH * ε := hle
          _ ≤ (MH + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.1.le
          _ < (MH + 1) * (δ / (2 * (MH + 1))) := mul_lt_mul_of_pos_left hε_δ (by positivity)
          _ = δ / 2 := by field_simp
      · rw [Set.uIoc_of_le hε.1.le] at hz
        exact hMH (z, t) ⟨⟨hz.1.le, hz.2.trans hε_x.le⟩, ht_Icc⟩
    have hdiff_eq : G t - dIε ε t =
        (B (ε, t) - B (0, t)) + ((∫ z in (0 : ℝ)..x, H (z, t)) - ∫ z in ε..x, H (z, t)) := by
      dsimp only [G, dIε, B]
      ring
    rw [Real.dist_eq, hdiff_eq]
    calc |(B (ε, t) - B (0, t)) + ((∫ z in (0 : ℝ)..x, H (z, t)) - ∫ z in ε..x, H (z, t))|
        ≤ |B (ε, t) - B (0, t)| + |(∫ z in (0 : ℝ)..x, H (z, t)) - ∫ z in ε..x, H (z, t)| :=
            abs_add_le _ _
      _ = |B (0, t) - B (ε, t)| + |(∫ z in (0 : ℝ)..x, H (z, t)) - ∫ z in ε..x, H (z, t)| := by
            rw [abs_sub_comm (B (ε, t)) (B (0, t))]
      _ < δ / 2 + δ / 2 := add_lt_add hB_lt htail_lt
      _ = δ := by ring
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hf'_unif hf_diff hfg_pt ht₀_mem

/-- Second-coordinate differentiability of `volterraSigned s K u` on `Q_T` when `u` solves a
linearized parabolic PDE. -/
theorem differentiableAt_snd_volterraSigned {T s : ℝ} {K u : ℝ × ℝ → ℝ}
    {α : ℝ → ℝ} {R : ℝ × ℝ → ℝ} (hK : ContDiff ℝ 2 K) (hu : IsC21On u T)
    (hα : ContinuousOn α (Icc (0 : ℝ) T))
    (hR : ContinuousOn R (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T))
    (hpde : ∀ pt ∈ qtOpen T,
      partialSnd u pt = partialFst (partialFst u) pt + α pt.2 * u pt + R pt)
    {pt : ℝ × ℝ} (hpt : pt ∈ qtOpen T) :
    DifferentiableAt ℝ (fun t ↦ volterraSigned s K u (pt.1, t)) pt.2 := by
  have hu' := hu
  rw [isC21On_iff] at hu'
  have hut := (hu'.2.2.2.2.2.1 pt hpt).hasDerivAt
  have hint := hasDerivAt_snd_volterraIntegral_of_pde hK hu hα hR hpde hpt
  exact (hut.fun_add (hint.const_mul s)).differentiableAt

/-- Explicit formula for `partialSnd (volterraSigned s K u)` on `Q_T`. -/
theorem partialSnd_volterraSigned_eq {T s : ℝ} {K u : ℝ × ℝ → ℝ}
    {α : ℝ → ℝ} {R : ℝ × ℝ → ℝ} (hK : ContDiff ℝ 2 K) (hu : IsC21On u T)
    (hα : ContinuousOn α (Icc (0 : ℝ) T))
    (hR : ContinuousOn R (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T))
    (hpde : ∀ pt ∈ qtOpen T,
      partialSnd u pt = partialFst (partialFst u) pt + α pt.2 * u pt + R pt)
    {pt : ℝ × ℝ} (hpt : pt ∈ qtOpen T) :
    partialSnd (volterraSigned s K u) pt =
      partialSnd u pt + s * ((K (pt.1, pt.1) * partialFst u pt - partialSnd K (pt.1, pt.1) * u pt) -
        (K (pt.1, 0) * spatialDeriv u (0, pt.2) - partialSnd K (pt.1, 0) * u (0, pt.2)) +
        ∫ z in (0 : ℝ)..pt.1,
          (partialSnd (partialSnd K) (pt.1, z) * u (z, pt.2) + α pt.2 * K (pt.1, z) * u (z, pt.2) +
            K (pt.1, z) * R (z, pt.2))) := by
  rcases pt with ⟨x, t⟩
  have hu' := hu
  rw [isC21On_iff] at hu'
  have hut := (hu'.2.2.2.2.2.1 (x, t) hpt).hasDerivAt
  have hint := hasDerivAt_snd_volterraIntegral_of_pde hK hu hα hR hpde hpt
  rw [partialSnd_def]
  exact (hut.fun_add (hint.const_mul s)).deriv

private theorem continuousOn_partialSnd_volterraSigned {T s : ℝ}
    {K u : ℝ × ℝ → ℝ} {α : ℝ → ℝ} {R : ℝ × ℝ → ℝ} (hK : ContDiff ℝ 2 K) (hu : IsC21On u T)
    (hα : ContinuousOn α (Icc (0 : ℝ) T))
    (hR : ContinuousOn R (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T))
    (hpde : ∀ pt ∈ qtOpen T,
      partialSnd u pt = partialFst (partialFst u) pt + α pt.2 * u pt + R pt) :
    ContinuousOn (partialSnd (volterraSigned s K u)) (qtOpen T) := by
  have hu' := hu
  rw [isC21On_iff] at hu'
  have hSK : ContDiff ℝ 1 (partialSnd K) := contDiff_partialSnd_of_two hK
  have hSSK_cont : Continuous (partialSnd (partialSnd K)) :=
    continuous_partialSnd_partialSnd_of_two hK
  have hI1 : ContinuousOn
      (fun pt : ℝ × ℝ ↦ ∫ z in (0 : ℝ)..pt.1, partialSnd (partialSnd K) (pt.1, z) * u (z, pt.2))
      (qtClosed T) := by
    rw [qtClosed_def]
    exact continuousOn_volterraIntegral_Icc hSSK_cont.continuousOn
      (by rw [← qtClosed_def]; exact hu'.1)
  have hI2 : ContinuousOn
      (fun pt : ℝ × ℝ ↦ ∫ z in (0 : ℝ)..pt.1, K (pt.1, z) * u (z, pt.2)) (qtClosed T) := by
    rw [qtClosed_def]
    exact continuousOn_volterraIntegral_Icc hK.continuous.continuousOn
      (by rw [← qtClosed_def]; exact hu'.1)
  have hI3 : ContinuousOn
      (fun pt : ℝ × ℝ ↦ ∫ z in (0 : ℝ)..pt.1, K (pt.1, z) * R (z, pt.2))
      (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) :=
    continuousOn_volterraIntegral_openTime hK.continuous.continuousOn hR
  have hbd_x : ContinuousOn
      (fun pt : ℝ × ℝ ↦ K (pt.1, pt.1) * partialFst u pt - partialSnd K (pt.1, pt.1) * u pt)
      (qtOpen T) :=
    ((hK.continuous.comp (continuous_fst.prodMk continuous_fst)).continuousOn.mul hu'.2.2.1).sub
      ((hSK.continuous.comp (continuous_fst.prodMk continuous_fst)).continuousOn.mul
        (hu'.1.mono (qtOpen_subset_qtClosed T)))
  have hbd_0 : ContinuousOn
      (fun pt : ℝ × ℝ ↦ K (pt.1, 0) * spatialDeriv u (0, pt.2) -
        partialSnd K (pt.1, 0) * u (0, pt.2)) (qtOpen T) := by
    have hspat0 : ContinuousOn (fun pt : ℝ × ℝ ↦ spatialDeriv u (0, pt.2)) (qtOpen T) :=
      hu'.2.2.2.2.2.2.2.2.comp (continuousOn_const.prodMk continuousOn_snd) fun pt hpt ↦
        ⟨⟨le_rfl, zero_lt_one⟩, (mem_qtOpen_iff.1 hpt).2⟩
    have hu0 : ContinuousOn (fun pt : ℝ × ℝ ↦ u (0, pt.2)) (qtOpen T) :=
      hu'.1.comp (continuousOn_const.prodMk continuousOn_snd) fun pt hpt ↦
        mem_qtClosed_iff.2 ⟨⟨le_rfl, zero_le_one⟩, Ioo_subset_Icc_self (mem_qtOpen_iff.1 hpt).2⟩
    exact ((hK.continuous.comp
      (continuous_fst.prodMk continuous_const)).continuousOn.mul hspat0).sub
      ((hSK.continuous.comp (continuous_fst.prodMk continuous_const)).continuousOn.mul hu0)
  have hα_open : ContinuousOn (fun pt : ℝ × ℝ ↦ α pt.2) (qtOpen T) :=
    hα.comp continuousOn_snd fun pt hpt ↦ Ioo_subset_Icc_self (mem_qtOpen_iff.1 hpt).2
  have hsum_cont : ContinuousOn
      (fun pt : ℝ × ℝ ↦ partialSnd u pt + s * ((K (pt.1, pt.1) * partialFst u pt -
        partialSnd K (pt.1, pt.1) * u pt) -
        (K (pt.1, 0) * spatialDeriv u (0, pt.2) - partialSnd K (pt.1, 0) * u (0, pt.2)) +
        ((∫ z in (0 : ℝ)..pt.1, partialSnd (partialSnd K) (pt.1, z) * u (z, pt.2)) +
          α pt.2 * (∫ z in (0 : ℝ)..pt.1, K (pt.1, z) * u (z, pt.2)) +
          ∫ z in (0 : ℝ)..pt.1, K (pt.1, z) * R (z, pt.2)))) (qtOpen T) :=
    hu'.2.2.2.2.2.2.1.add (continuousOn_const.mul ((hbd_x.sub hbd_0).add
      (((hI1.mono (qtOpen_subset_qtClosed T)).add
        (hα_open.mul (hI2.mono (qtOpen_subset_qtClosed T)))).add
        (hI3.mono (by rw [qtOpen_def]; exact Set.prod_mono Ioo_subset_Icc_self Subset.rfl)))))
  refine hsum_cont.congr fun pt hpt ↦ ?_
  rw [partialSnd_volterraSigned_eq hK hu hα hR hpde hpt]
  obtain ⟨hx, ht⟩ := mem_qtOpen_iff.1 hpt
  have ht_Icc : pt.2 ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hz_closed : MapsTo (fun z ↦ (z, pt.2)) (Icc (0 : ℝ) pt.1) (qtClosed T) := fun z hz ↦
    mem_qtClosed_iff.2 ⟨⟨hz.1, hz.2.trans hx.2.le⟩, ht_Icc⟩
  have hz_R : MapsTo (fun z ↦ (z, pt.2)) (Icc (0 : ℝ) pt.1) (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) :=
    fun z hz ↦ ⟨⟨hz.1, hz.2.trans hx.2.le⟩, ht⟩
  have h_int1 : IntervalIntegrable
      (fun z ↦ partialSnd (partialSnd K) (pt.1, z) * u (z, pt.2)) volume 0 pt.1 :=
    ((hSSK_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
      (hu'.1.comp (continuousOn_id.prodMk continuousOn_const) hz_closed)).intervalIntegrable_of_Icc
      hx.1.le
  have h_int2 : IntervalIntegrable (fun z ↦ K (pt.1, z) * u (z, pt.2)) volume 0 pt.1 :=
    ((hK.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
      (hu'.1.comp (continuousOn_id.prodMk continuousOn_const) hz_closed)).intervalIntegrable_of_Icc
      hx.1.le
  have h_int2' : IntervalIntegrable (fun z ↦ α pt.2 * K (pt.1, z) * u (z, pt.2)) volume 0 pt.1 := by
    simpa [mul_assoc] using h_int2.const_mul (α pt.2)
  have h_int3 : IntervalIntegrable (fun z ↦ K (pt.1, z) * R (z, pt.2)) volume 0 pt.1 :=
    ((hK.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
      (hR.comp (continuousOn_id.prodMk continuousOn_const) hz_R)).intervalIntegrable_of_Icc hx.1.le
  have hsplit :
      (∫ z in (0 : ℝ)..pt.1,
        (partialSnd (partialSnd K) (pt.1, z) * u (z, pt.2) +
          α pt.2 * K (pt.1, z) * u (z, pt.2) + K (pt.1, z) * R (z, pt.2))) =
      (∫ z in (0 : ℝ)..pt.1, partialSnd (partialSnd K) (pt.1, z) * u (z, pt.2)) +
        α pt.2 * (∫ z in (0 : ℝ)..pt.1, K (pt.1, z) * u (z, pt.2)) +
        ∫ z in (0 : ℝ)..pt.1, K (pt.1, z) * R (z, pt.2) := by
    rw [intervalIntegral.integral_add (h_int1.add h_int2') h_int3,
      intervalIntegral.integral_add h_int1 h_int2']
    have hmul : (∫ z in (0 : ℝ)..pt.1, α pt.2 * K (pt.1, z) * u (z, pt.2)) =
        α pt.2 * ∫ z in (0 : ℝ)..pt.1, K (pt.1, z) * u (z, pt.2) := by
      simp [mul_assoc, intervalIntegral.integral_const_mul]
    rw [hmul]
  rw [hsplit]

/-! ### 5. Main `C^{2,1}` and Parabolic PDE Transformation Theorems -/

/-- The signed Volterra transform preserves classical parabolic regularity `IsC21On` whenever
`u` solves a linearized parabolic PDE `u_t = u_{xx} + α(t) u + R` on `Q_T` and `K ∈ C^2(ℝ²)`. -/
theorem isC21On_volterraSigned_of_pde {T s : ℝ} {K u : ℝ × ℝ → ℝ}
    {α : ℝ → ℝ} {R : ℝ × ℝ → ℝ} (hK : ContDiff ℝ 2 K) (hu : IsC21On u T)
    (hα : ContinuousOn α (Icc (0 : ℝ) T))
    (hR : ContinuousOn R (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T))
    (hpde : ∀ pt ∈ qtOpen T,
      partialSnd u pt = partialFst (partialFst u) pt + α pt.2 * u pt + R pt) :
    IsC21On (volterraSigned s K u) T := by
  have hu' := hu
  rw [isC21On_iff] at hu' ⊢
  exact ⟨continuousOn_volterraSigned hK.continuous.continuousOn hu'.1,
    fun pt hpt ↦ differentiableAt_fst_volterraSigned hK hu hpt,
    continuousOn_partialFst_volterraSigned hK hu,
    fun pt hpt ↦ differentiableAt_fst_partialFst_volterraSigned hK hu hpt,
    continuousOn_partialFst_partialFst_volterraSigned hK hu,
    fun pt hpt ↦ differentiableAt_snd_volterraSigned hK hu hα hR hpde hpt,
    continuousOn_partialSnd_volterraSigned hK hu hα hR hpde,
    fun t ht ↦ differentiableWithinAt_zero_volterraSigned hK hu ht,
    continuousOn_spatialDeriv_volterraSigned hK hu⟩

/-- Exact parabolic PDE transformation identity for `volterraSigned s K u` on `Q_T`. -/
theorem volterraSigned_pde_eq {T s : ℝ} {K u : ℝ × ℝ → ℝ}
    {α α' : ℝ → ℝ} {R : ℝ × ℝ → ℝ} (hK : ContDiff ℝ 2 K) (hu : IsC21On u T)
    (hα : ContinuousOn α (Icc (0 : ℝ) T))
    (hR : ContinuousOn R (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T))
    (hpde : ∀ pt ∈ qtOpen T,
      partialSnd u pt = partialFst (partialFst u) pt + α pt.2 * u pt + R pt) :
    ∀ pt ∈ qtOpen T,
      partialSnd (volterraSigned s K u) pt -
        partialFst (partialFst (volterraSigned s K u)) pt -
        α' pt.2 * volterraSigned s K u pt =
        R pt + s * (∫ z in (0 : ℝ)..pt.1, K (pt.1, z) * R (z, pt.2)) +
          ((α pt.2 - α' pt.2) +
            s * (-2 * (partialFst K (pt.1, pt.1) + partialSnd K (pt.1, pt.1)))) * u pt +
          s * (∫ z in (0 : ℝ)..pt.1,
            (partialSnd (partialSnd K) (pt.1, z) - partialFst (partialFst K) (pt.1, z) +
              (α pt.2 - α' pt.2) * K (pt.1, z)) * u (z, pt.2)) +
          s * (-K (pt.1, 0) * spatialDeriv u (0, pt.2) +
            partialSnd K (pt.1, 0) * u (0, pt.2)) := by
  intro pt hpt
  have hu' := hu
  rw [isC21On_iff] at hu'
  obtain ⟨hx, ht⟩ := mem_qtOpen_iff.1 hpt
  have ht_Icc : pt.2 ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hz_closed : MapsTo (fun z ↦ (z, pt.2)) (Icc (0 : ℝ) pt.1) (qtClosed T) := fun z hz ↦
    mem_qtClosed_iff.2 ⟨⟨hz.1, hz.2.trans hx.2.le⟩, ht_Icc⟩
  have hz_R : MapsTo (fun z ↦ (z, pt.2)) (Icc (0 : ℝ) pt.1) (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) :=
    fun z hz ↦ ⟨⟨hz.1, hz.2.trans hx.2.le⟩, ht⟩
  have hPK : ContDiff ℝ 1 (partialFst K) := contDiff_partialFst_of_two hK
  have hSK : ContDiff ℝ 1 (partialSnd K) := contDiff_partialSnd_of_two hK
  have hPPK_cont : Continuous (partialFst (partialFst K)) :=
    continuous_partialFst_partialFst_of_two hK
  have hSSK_cont : Continuous (partialSnd (partialSnd K)) :=
    continuous_partialSnd_partialSnd_of_two hK
  have h_SSK_u : IntervalIntegrable
      (fun z ↦ partialSnd (partialSnd K) (pt.1, z) * u (z, pt.2)) volume 0 pt.1 :=
    ((hSSK_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
      (hu'.1.comp (continuousOn_id.prodMk continuousOn_const) hz_closed)).intervalIntegrable_of_Icc
      hx.1.le
  have h_PPK_u : IntervalIntegrable
      (fun z ↦ partialFst (partialFst K) (pt.1, z) * u (z, pt.2)) volume 0 pt.1 :=
    ((hPPK_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
      (hu'.1.comp (continuousOn_id.prodMk continuousOn_const) hz_closed)).intervalIntegrable_of_Icc
      hx.1.le
  have h_Ku : IntervalIntegrable (fun z ↦ K (pt.1, z) * u (z, pt.2)) volume 0 pt.1 :=
    ((hK.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
      (hu'.1.comp (continuousOn_id.prodMk continuousOn_const) hz_closed)).intervalIntegrable_of_Icc
      hx.1.le
  have h_aKu : IntervalIntegrable (fun z ↦ α pt.2 * K (pt.1, z) * u (z, pt.2)) volume 0 pt.1 := by
    simpa [mul_assoc] using h_Ku.const_mul (α pt.2)
  have h_a'Ku : IntervalIntegrable
      (fun z ↦ (α pt.2 - α' pt.2) * K (pt.1, z) * u (z, pt.2)) volume 0 pt.1 := by
    simpa [mul_assoc] using h_Ku.const_mul (α pt.2 - α' pt.2)
  have h_KR : IntervalIntegrable (fun z ↦ K (pt.1, z) * R (z, pt.2)) volume 0 pt.1 :=
    ((hK.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
      (hR.comp (continuousOn_id.prodMk continuousOn_const) hz_R)).intervalIntegrable_of_Icc hx.1.le
  have hsplit_snd :
      (∫ z in (0 : ℝ)..pt.1,
        (partialSnd (partialSnd K) (pt.1, z) * u (z, pt.2) +
          α pt.2 * K (pt.1, z) * u (z, pt.2) + K (pt.1, z) * R (z, pt.2))) =
      (∫ z in (0 : ℝ)..pt.1, partialSnd (partialSnd K) (pt.1, z) * u (z, pt.2)) +
        α pt.2 * (∫ z in (0 : ℝ)..pt.1, K (pt.1, z) * u (z, pt.2)) +
        ∫ z in (0 : ℝ)..pt.1, K (pt.1, z) * R (z, pt.2) := by
    rw [intervalIntegral.integral_add (h_SSK_u.add h_aKu) h_KR,
      intervalIntegral.integral_add h_SSK_u h_aKu]
    have hmul : (∫ z in (0 : ℝ)..pt.1, α pt.2 * K (pt.1, z) * u (z, pt.2)) =
        α pt.2 * ∫ z in (0 : ℝ)..pt.1, K (pt.1, z) * u (z, pt.2) := by
      simp [mul_assoc, intervalIntegral.integral_const_mul]
    rw [hmul]
  have hsplit_kern :
      (∫ z in (0 : ℝ)..pt.1,
        (partialSnd (partialSnd K) (pt.1, z) - partialFst (partialFst K) (pt.1, z) +
          (α pt.2 - α' pt.2) * K (pt.1, z)) * u (z, pt.2)) =
      (∫ z in (0 : ℝ)..pt.1, partialSnd (partialSnd K) (pt.1, z) * u (z, pt.2)) -
        (∫ z in (0 : ℝ)..pt.1, partialFst (partialFst K) (pt.1, z) * u (z, pt.2)) +
        (α pt.2 - α' pt.2) * ∫ z in (0 : ℝ)..pt.1, K (pt.1, z) * u (z, pt.2) := by
    have hrw : (fun z ↦ (partialSnd (partialSnd K) (pt.1, z) - partialFst (partialFst K) (pt.1, z) +
        (α pt.2 - α' pt.2) * K (pt.1, z)) * u (z, pt.2)) =
        fun z ↦ partialSnd (partialSnd K) (pt.1, z) * u (z, pt.2) -
          partialFst (partialFst K) (pt.1, z) * u (z, pt.2) +
          (α pt.2 - α' pt.2) * K (pt.1, z) * u (z, pt.2) := by
      ext z; ring
    rw [hrw, intervalIntegral.integral_add (h_SSK_u.sub h_PPK_u) h_a'Ku,
      intervalIntegral.integral_sub h_SSK_u h_PPK_u]
    have hmul : (∫ z in (0 : ℝ)..pt.1, (α pt.2 - α' pt.2) * K (pt.1, z) * u (z, pt.2)) =
        (α pt.2 - α' pt.2) * ∫ z in (0 : ℝ)..pt.1, K (pt.1, z) * u (z, pt.2) := by
      simp [mul_assoc, intervalIntegral.integral_const_mul]
    rw [hmul]
  rw [partialSnd_volterraSigned_eq hK hu hα hR hpde hpt,
    partialFst_partialFst_volterraSigned_eq hK hu hpt,
    volterraSigned_def, hpde pt hpt, hsplit_snd, hsplit_kern]
  ring

/-- `volterraFwd` preserves `IsC21On` under a linearized parabolic PDE. -/
theorem isC21On_volterraFwd_of_pde {T : ℝ} {K u : ℝ × ℝ → ℝ}
    {α : ℝ → ℝ} {R : ℝ × ℝ → ℝ} (hK : ContDiff ℝ 2 K) (hu : IsC21On u T)
    (hα : ContinuousOn α (Icc (0 : ℝ) T))
    (hR : ContinuousOn R (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T))
    (hpde : ∀ pt ∈ qtOpen T,
      partialSnd u pt = partialFst (partialFst u) pt + α pt.2 * u pt + R pt) :
    IsC21On (volterraFwd K u) T := by
  rw [volterraFwd_eq_volterraSigned]
  exact isC21On_volterraSigned_of_pde hK hu hα hR hpde

/-- Exact parabolic PDE transformation identity for `volterraFwd K u` (`s = -1`) on `Q_T`. -/
theorem volterraFwd_pde_eq {T : ℝ} {K u : ℝ × ℝ → ℝ}
    {α α' : ℝ → ℝ} {R : ℝ × ℝ → ℝ} (hK : ContDiff ℝ 2 K) (hu : IsC21On u T)
    (hα : ContinuousOn α (Icc (0 : ℝ) T))
    (hR : ContinuousOn R (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T))
    (hpde : ∀ pt ∈ qtOpen T,
      partialSnd u pt = partialFst (partialFst u) pt + α pt.2 * u pt + R pt) :
    ∀ pt ∈ qtOpen T,
      partialSnd (volterraFwd K u) pt -
        partialFst (partialFst (volterraFwd K u)) pt -
        α' pt.2 * volterraFwd K u pt =
        R pt - (∫ z in (0 : ℝ)..pt.1, K (pt.1, z) * R (z, pt.2)) +
          ((α pt.2 - α' pt.2) +
            2 * (partialFst K (pt.1, pt.1) + partialSnd K (pt.1, pt.1))) * u pt -
          (∫ z in (0 : ℝ)..pt.1,
            (partialSnd (partialSnd K) (pt.1, z) - partialFst (partialFst K) (pt.1, z) +
              (α pt.2 - α' pt.2) * K (pt.1, z)) * u (z, pt.2)) +
          (K (pt.1, 0) * spatialDeriv u (0, pt.2) - partialSnd K (pt.1, 0) * u (0, pt.2)) := by
  intro pt hpt
  rw [volterraFwd_eq_volterraSigned]
  rw [volterraSigned_pde_eq hK hu hα hR hpde pt hpt]
  ring

/-- `volterraBwd` preserves `IsC21On` under a linearized parabolic PDE. -/
theorem isC21On_volterraBwd_of_pde {T : ℝ} {L w : ℝ × ℝ → ℝ}
    {α : ℝ → ℝ} {R : ℝ × ℝ → ℝ} (hL : ContDiff ℝ 2 L) (hw : IsC21On w T)
    (hα : ContinuousOn α (Icc (0 : ℝ) T))
    (hR : ContinuousOn R (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T))
    (hpde : ∀ pt ∈ qtOpen T,
      partialSnd w pt = partialFst (partialFst w) pt + α pt.2 * w pt + R pt) :
    IsC21On (volterraBwd L w) T := by
  rw [volterraBwd_eq_volterraSigned]
  exact isC21On_volterraSigned_of_pde hL hw hα hR hpde

/-- Exact parabolic PDE transformation identity for `volterraBwd L w` (`s = 1`) on `Q_T`. -/
theorem volterraBwd_pde_eq {T : ℝ} {L w : ℝ × ℝ → ℝ}
    {α α' : ℝ → ℝ} {R : ℝ × ℝ → ℝ} (hL : ContDiff ℝ 2 L) (hw : IsC21On w T)
    (hα : ContinuousOn α (Icc (0 : ℝ) T))
    (hR : ContinuousOn R (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T))
    (hpde : ∀ pt ∈ qtOpen T,
      partialSnd w pt = partialFst (partialFst w) pt + α pt.2 * w pt + R pt) :
    ∀ pt ∈ qtOpen T,
      partialSnd (volterraBwd L w) pt -
        partialFst (partialFst (volterraBwd L w)) pt -
        α' pt.2 * volterraBwd L w pt =
        R pt + (∫ z in (0 : ℝ)..pt.1, L (pt.1, z) * R (z, pt.2)) +
          ((α pt.2 - α' pt.2) -
            2 * (partialFst L (pt.1, pt.1) + partialSnd L (pt.1, pt.1))) * w pt +
          (∫ z in (0 : ℝ)..pt.1,
            (partialSnd (partialSnd L) (pt.1, z) - partialFst (partialFst L) (pt.1, z) +
              (α pt.2 - α' pt.2) * L (pt.1, z)) * w (z, pt.2)) +
          (-L (pt.1, 0) * spatialDeriv w (0, pt.2) + partialSnd L (pt.1, 0) * w (0, pt.2)) := by
  intro pt hpt
  rw [volterraBwd_eq_volterraSigned]
  rw [volterraSigned_pde_eq hL hw hα hR hpde pt hpt]
  ring

end Papers.arxiv_2406_11264
