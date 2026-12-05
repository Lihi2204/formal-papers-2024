module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxence Lamarque, Luke Bhan, Yuanyuan Shi,
   Miroslav Krstic, "Adaptive Neural-Operator Backstepping Control of a Benchmark Hyperbolic
   PDE", arXiv:2401.07862 (v1), https://arxiv.org/abs/2401.07862v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07862.PassiveIdentifier

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz

/-!
# Perturbed Observer Target System (Appendix C)

This module formalizes Appendix C and
Section 6 Part A of Lamarque–Bhan–Shi–Krstic (`arXiv:2401.07862v1`):

- **Measurability and boundedness helpers**: `aestronglyMeasurable_kernelDerivOp`,
  `continuousOn_uhatt_of_pde`, `kernelDerivOp_bdd_on`, and `passive_wt_meas_and_bdd` establishing
  measurability and local boundedness of $\breve{k}_t$ and $w_t$ without assuming continuity of
  $\hat{\beta}_t$ in time.
- **Perturbed observer target system (`passive_observer_target_system`)**: rigorous derivation of
  the inverse backstepping relation $\hat{u} = \mathcal{B}(w, \hat{\beta})$, spatial derivative
  $w_x$ (without spatial differentiability of $\breve{k}$), time derivative $w_t$ (without time
  continuity of $\hat{\beta}_t$), perturbed boundary condition, and
  exact Appendix C target PDE.

## Main declarations

- `Papers.arxiv_2401_07862.passive_observer_target_system`

## Source correspondence

- Section 6 lines 974–989 and Appendix C
  (`\label{subsection:target_system_identifier_computations}`, lines 1441–1468,
  `arXiv:2401.07862v1`): `passive_observer_target_system`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_07862

open MeasureTheory Set Filter Topology intervalIntegral

/-! ### Appendix C: Perturbed Observer Target System -/

section PerturbedObserverTargetSystem

/-- `AEStronglyMeasurable` preservation on `[0, 1]` for `kernelDerivOp β₀ β₁`. -/
theorem aestronglyMeasurable_kernelDerivOp {β₀ β₁ : ℝ → ℝ}
    (hβ₀ : ContinuousOn β₀ (Icc (0 : ℝ) 1))
    (hβ₁ : AEStronglyMeasurable β₁ (volume.restrict (Icc (0 : ℝ) 1))) :
    AEStronglyMeasurable (kernelDerivOp β₀ β₁) (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hk0 : AEStronglyMeasurable (exactKernelOp β₀) (volume.restrict (Icc (0 : ℝ) 1)) :=
    (continuousOn_exactKernelOp hβ₀).aestronglyMeasurable (μ := volume) measurableSet_Icc
  have hc := aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable hβ₁ hk0
  rw [kernelDerivOp_def]
  change AEStronglyMeasurable (fun x ↦ (-β₁ x + 2 * halfLineConv β₁ (exactKernelOp β₀) x) -
    halfLineConv (halfLineConv β₁ (exactKernelOp β₀)) (exactKernelOp β₀) x)
    (volume.restrict (Icc (0 : ℝ) 1))
  exact (hβ₁.neg.add (hc.const_mul 2)).sub
    (aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable hc hk0)

private lemma abs_halfLineConv_le_mul_of_bdd {f g : ℝ → ℝ} {Cf Cg x : ℝ}
    (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg)
    (hf_m : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)))
    (hg_m : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) 1)))
    (hf_b : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ Cf) (hg_b : ∀ y ∈ Icc (0 : ℝ) 1, |g y| ≤ Cg)
    (hx : x ∈ Icc (0 : ℝ) 1) : |halfLineConv f g x| ≤ Cf * Cg :=
  (abs_halfLineConv_le_l2Norm01_mul_l2Norm01 hf_m hg_m
    (intervalIntegrable_sq_of_aestronglyMeasurable_bdd hf_m hf_b)
    (intervalIntegrable_sq_of_aestronglyMeasurable_bdd hg_m hg_b) hx).trans
    (mul_le_mul (l2Norm01_le_of_bdd hCf hf_m hf_b) (l2Norm01_le_of_bdd hCg hg_m hg_b)
      (l2Norm01_nonneg _) hCf)

/-- Joint space-time continuity of $\hat{u}_t$ on $[0, 1] \times [0, \infty)$ deduced from the
passive observer PDE. -/
theorem continuousOn_uhatt_of_pde {γ₀ : ℝ} {u uhat uhatt uhatx βhat : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (huhat_cont : ContinuousOn (Function.uncurry uhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (huhatx_cont : ContinuousOn (Function.uncurry uhatx) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβhat_cont : ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (huhat_pde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      uhatt x t = uhatx x t + βhat x t * u 0 t + γ₀ * (u x t - uhat x t) * (u 0 t) ^ 2) :
    ContinuousOn (Function.uncurry uhatt) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) := by
  have hu0 : ContinuousOn (fun p : ℝ × ℝ ↦ u 0 p.2) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    hu_cont.comp (continuousOn_const.prodMk continuousOn_snd)
      fun _ hp ↦ ⟨⟨le_rfl, zero_le_one⟩, hp.2⟩
  exact ((huhatx_cont.add (hβhat_cont.mul hu0)).add
    (((continuousOn_const (c := γ₀)).mul (hu_cont.sub huhat_cont)).mul (hu0.pow 2))).congr
    fun p hp ↦ by simpa [Function.uncurry] using huhat_pde p.1 hp.1 p.2 hp.2

/-- Uniform bound on `kernelDerivOp (fun z ↦ βhat z s) (fun z ↦ βhat_t z s) y` over compact
space-time slabs $[0, 1] \times [0, T]$. -/
theorem kernelDerivOp_bdd_on {B : ℝ} {βhat βhat_t : ℝ → ℝ → ℝ} (hB : 0 ≤ B)
    (hβhat_cont : ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβhat_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B)
    (hβhatt_meas : ∀ t ≥ 0,
      AEStronglyMeasurable (fun x ↦ βhat_t x t) (volume.restrict (Icc (0 : ℝ) 1)))
    (hβhatt_bdd : ∀ T > 0, ∃ Bt : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |βhat_t x t| ≤ Bt)
    {T : ℝ} (hT : 0 < T) :
    ∃ Ckbt : ℝ, 0 ≤ Ckbt ∧ ∀ y ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T,
      |kernelDerivOp (fun z ↦ βhat z s) (fun z ↦ βhat_t z s) y| ≤ Ckbt := by
  obtain ⟨Bt, hBt⟩ := hβhatt_bdd T hT
  refine ⟨max Bt 0 * (1 + B * Real.exp B * (2 + B * Real.exp B)), by positivity, fun y hy s hs ↦ ?_⟩
  have hbt_b : ∀ z ∈ Icc (0 : ℝ) 1, |βhat_t z s| ≤ max Bt 0 :=
    fun z hz ↦ (hBt z hz s hs).trans (le_max_left _ _)
  have hl2 := l2Norm01_le_of_bdd (le_max_right Bt 0) (hβhatt_meas s hs.1) hbt_b
  have hpt := abs_kernelDerivOp_le_of_sq hB
    (intervalIntegral.continuousOn_slice_left hβhat_cont (mem_Ici.mpr hs.1))
    (fun z hz ↦ hβhat_bdd z hz s hs.1) (hβhatt_meas s hs.1)
    (intervalIntegrable_sq_of_aestronglyMeasurable_bdd (hβhatt_meas s hs.1) hbt_b) hy
  have hmul : B * Real.exp B * (2 + B * Real.exp B) * l2Norm01 (fun z ↦ βhat_t z s) ≤
      B * Real.exp B * (2 + B * Real.exp B) * max Bt 0 :=
    mul_le_mul_of_nonneg_left hl2 (by positivity)
  linarith [hbt_b y hy]

/-- Spatial slice measurability of $w_t$ and local boundedness of $w$ and $w_t$ on $[0, 1] \times
[0, T]$ for every $T > 0$. -/
theorem passive_wt_meas_and_bdd {B : ℝ} {uhat uhatt βhat βhat_t : ℝ → ℝ → ℝ} (hB : 0 ≤ B)
    (huhat_cont : ContinuousOn (Function.uncurry uhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (huhatt_cont : ContinuousOn (Function.uncurry uhatt) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβhat_cont : ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβhat_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B)
    (hβhatt_meas : ∀ t ≥ 0,
      AEStronglyMeasurable (fun x ↦ βhat_t x t) (volume.restrict (Icc (0 : ℝ) 1)))
    (hβhatt_bdd : ∀ T > 0, ∃ Bt : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |βhat_t x t| ≤ Bt) :
    let kbreve : ℝ → ℝ → ℝ := fun x t ↦ exactKernelOp (fun y ↦ βhat y t) x
    let kbreve_t : ℝ → ℝ → ℝ := fun x t ↦ kernelDerivOp (fun y ↦ βhat y t) (fun y ↦ βhat_t y t) x
    let wt : ℝ → ℝ → ℝ := fun x t ↦ uhatt x t -
      halfLineConv (fun y ↦ kbreve y t) (fun y ↦ uhatt y t) x -
        halfLineConv (fun y ↦ kbreve_t y t) (fun y ↦ uhat y t) x
    (∀ t ≥ 0, AEStronglyMeasurable (fun x ↦ wt x t) (volume.restrict (Icc (0 : ℝ) 1))) ∧
    (∀ T > 0, ∃ Cw Cwt : ℝ, 0 ≤ Cw ∧ 0 ≤ Cwt ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T,
        |backsteppingOp (fun y ↦ uhat y s) (fun y ↦ kbreve y s) x| ≤ Cw ∧ |wt x s| ≤ Cwt) := by
  intro kbreve kbreve_t wt; refine ⟨fun t ht ↦ ?_, fun T hT ↦ ?_⟩
  · have hk_m : AEStronglyMeasurable (fun x ↦ kbreve x t) (volume.restrict (Icc (0 : ℝ) 1)) :=
      (continuousOn_exactKernelOp
        (intervalIntegral.continuousOn_slice_left hβhat_cont (mem_Ici.mpr ht))).aestronglyMeasurable
        (μ := volume) measurableSet_Icc
    have huh_m : AEStronglyMeasurable (fun x ↦ uhat x t) (volume.restrict (Icc (0 : ℝ) 1)) :=
      (intervalIntegral.continuousOn_slice_left huhat_cont (mem_Ici.mpr ht)).aestronglyMeasurable
        (μ := volume) measurableSet_Icc
    have huht_m : AEStronglyMeasurable (fun x ↦ uhatt x t) (volume.restrict (Icc (0 : ℝ) 1)) :=
      (intervalIntegral.continuousOn_slice_left huhatt_cont (mem_Ici.mpr ht)).aestronglyMeasurable
        (μ := volume) measurableSet_Icc
    have hkbt_m := aestronglyMeasurable_kernelDerivOp
      (intervalIntegral.continuousOn_slice_left hβhat_cont (mem_Ici.mpr ht)) (hβhatt_meas t ht)
    exact (huht_m.sub (aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable hk_m huht_m)).sub
      (aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable hkbt_m huh_m)
  · obtain ⟨Ckbt, hCkbt0, hCkbt⟩ :=
      kernelDerivOp_bdd_on hB hβhat_cont hβhat_bdd hβhatt_meas hβhatt_bdd hT
    have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T ⊆ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) :=
      Set.prod_mono Subset.rfl Icc_subset_Ici_self
    have hK := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod
      (isCompact_Icc : IsCompact (Icc (0 : ℝ) T))
    obtain ⟨Cuh, hCuh⟩ := hK.exists_bound_of_continuousOn (huhat_cont.mono hsub)
    obtain ⟨Cuht, hCuht⟩ := hK.exists_bound_of_continuousOn (huhatt_cont.mono hsub)
    refine ⟨(1 + B * Real.exp B) * max Cuh 0,
      (1 + B * Real.exp B) * max Cuht 0 + Ckbt * max Cuh 0, by positivity, by positivity,
      fun x hx s hs ↦ ?_⟩
    have hkb_m : AEStronglyMeasurable (fun y ↦ kbreve y s) (volume.restrict (Icc (0 : ℝ) 1)) :=
      (continuousOn_exactKernelOp
        (intervalIntegral.continuousOn_slice_left hβhat_cont
          (mem_Ici.mpr hs.1))).aestronglyMeasurable (μ := volume) measurableSet_Icc
    have huh_m : AEStronglyMeasurable (fun y ↦ uhat y s) (volume.restrict (Icc (0 : ℝ) 1)) :=
      (intervalIntegral.continuousOn_slice_left huhat_cont (mem_Ici.mpr hs.1)).aestronglyMeasurable
        (μ := volume) measurableSet_Icc
    have huht_m : AEStronglyMeasurable (fun y ↦ uhatt y s) (volume.restrict (Icc (0 : ℝ) 1)) :=
      (intervalIntegral.continuousOn_slice_left huhatt_cont
        (mem_Ici.mpr hs.1)).aestronglyMeasurable (μ := volume) measurableSet_Icc
    have hkbt_m := aestronglyMeasurable_kernelDerivOp
      (intervalIntegral.continuousOn_slice_left hβhat_cont (mem_Ici.mpr hs.1)) (hβhatt_meas s hs.1)
    have hkb_b : ∀ y ∈ Icc (0 : ℝ) 1, |kbreve y s| ≤ B * Real.exp B :=
      fun y hy ↦ abs_exactKernelOp_le_exp hB (fun z hz ↦ hβhat_bdd z hz s hs.1) hy
    have huh_b : ∀ y ∈ Icc (0 : ℝ) 1, |uhat y s| ≤ max Cuh 0 := fun y hy ↦
      ((Real.norm_eq_abs _).symm.trans_le (hCuh (y, s) ⟨hy, hs⟩)).trans (le_max_left _ _)
    have huht_b : ∀ y ∈ Icc (0 : ℝ) 1, |uhatt y s| ≤ max Cuht 0 := fun y hy ↦
      ((Real.norm_eq_abs _).symm.trans_le (hCuht (y, s) ⟨hy, hs⟩)).trans (le_max_left _ _)
    have hc := abs_halfLineConv_le_mul_of_bdd (by positivity) (le_max_right _ _) hkb_m huh_m
      hkb_b huh_b hx
    have hc1 := abs_halfLineConv_le_mul_of_bdd (by positivity) (le_max_right _ _) hkb_m huht_m
      hkb_b huht_b hx
    have hc2 := abs_halfLineConv_le_mul_of_bdd hCkbt0 (le_max_right _ _) hkbt_m huh_m
      (fun y hy ↦ hCkbt y hy s hs) huh_b hx
    refine ⟨?_, ?_⟩
    · rw [backsteppingOp_apply]; linarith [(abs_sub _ _).trans (add_le_add (huh_b x hx) hc)]
    · dsimp [wt]; linarith [(abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
        (add_le_add (huht_b x hx) hc1)) hc2)]

/-- **Section 6 Part A & Appendix C (`\label{subsection:target_system_identifier_computations}`,
lines 974–989 & 1441–1468)**:
For the observer target state $w(x, t) := \mathcal{B}(\hat{u}(\cdot, t), \breve{k}(\cdot, t))(x)$
with exact estimated kernel $\breve{k}(x, t) := \mathcal{K}(\hat{\beta}(\cdot, t))(x)$, proves the
inverse relation $\hat{u} = \mathcal{B}(w, \hat{\beta})$, spatial derivative $w_x$ (without assuming
spatial differentiability of $\breve{k}$), time derivative $w_t$ (without assuming time continuity
of $\hat{\beta}_t$), perturbed boundary condition, and exact Appendix C
target PDE. -/
theorem passive_observer_target_system {B γ₀ : ℝ}
    {u uhat uhatt uhatx βhat βhat_t khat : ℝ → ℝ → ℝ} (hB : 0 ≤ B)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (huhat_cont : ContinuousOn (Function.uncurry uhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (huhatx_cont : ContinuousOn (Function.uncurry uhatx) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβhat_cont : ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβhat_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B)
    (hkhat_cont : ∀ t ≥ 0, ContinuousOn (fun x ↦ khat x t) (Icc (0 : ℝ) 1))
    (huhat_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ uhat x s) (uhatt x t) (Ici 0) t)
    (huhat_x : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ uhat y t) (uhatx x t) (Icc 0 1) x)
    (huhat_pde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      uhatt x t = uhatx x t + βhat x t * u 0 t + γ₀ * (u x t - uhat x t) * (u 0 t) ^ 2)
    (huhat_bc : ∀ t ≥ 0, uhat 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * uhat y t)
    (hβhat_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ βhat x s) (βhat_t x t) (Ici (0 : ℝ)) t)
    (hβhatt_meas : ∀ t ≥ 0,
      AEStronglyMeasurable (fun x ↦ βhat_t x t) (volume.restrict (Icc (0 : ℝ) 1)))
    (hβhatt_bdd : ∀ T > 0, ∃ Bt : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |βhat_t x t| ≤ Bt) :
    let e : ℝ → ℝ → ℝ := fun x t ↦ u x t - uhat x t
    let kbreve : ℝ → ℝ → ℝ := fun x t ↦ exactKernelOp (fun y ↦ βhat y t) x
    let kbreve_t : ℝ → ℝ → ℝ := fun x t ↦ kernelDerivOp (fun y ↦ βhat y t) (fun y ↦ βhat_t y t) x
    let w : ℝ → ℝ → ℝ := fun x t ↦ backsteppingOp (fun y ↦ uhat y t) (fun y ↦ kbreve y t) x
    let wx : ℝ → ℝ → ℝ := fun x t ↦
      uhatx x t - kbreve x t * uhat 0 t - halfLineConv (fun y ↦ kbreve y t) (fun y ↦ uhatx y t) x
    let wt : ℝ → ℝ → ℝ := fun x t ↦ uhatt x t -
      halfLineConv (fun y ↦ kbreve y t) (fun y ↦ uhatt y t) x -
        halfLineConv (fun y ↦ kbreve_t y t) (fun y ↦ uhat y t) x
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, uhat x t = backsteppingOp (fun z ↦ w z t) (fun z ↦ βhat z t) x) ∧
    (∀ t ≥ 0, w 0 t = uhat 0 t) ∧
    (∀ t ≥ 0, w 1 t = -∫ y in (0 : ℝ)..1, (kbreve (1 - y) t - khat (1 - y) t) *
      backsteppingOp (fun z ↦ w z t) (fun z ↦ βhat z t) y) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun y ↦ w y t) (wx x t) (Icc (0 : ℝ) 1) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ w x s) (wt x t) (Ici (0 : ℝ)) t) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, wt x t = wx x t - kbreve x t * e 0 t +
      γ₀ * (u 0 t) ^ 2 * backsteppingOp (fun y ↦ e y t) (fun y ↦ kbreve y t) x -
      halfLineConv (fun y ↦ kbreve_t y t) (backsteppingOp (fun z ↦ w z t) (fun z ↦ βhat z t))
        x) := by
  intro e kbreve kbreve_t w wx wt
  have huhatt_cont := continuousOn_uhatt_of_pde hu_cont huhat_cont huhatx_cont hβhat_cont huhat_pde
  have hinv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      uhat x t = backsteppingOp (fun z ↦ w z t) (fun z ↦ βhat z t) x := fun x hx t ht ↦ by
    have huh_sl := intervalIntegral.continuousOn_slice_left huhat_cont (mem_Ici.mpr ht)
    have hβ_sl := intervalIntegral.continuousOn_slice_left hβhat_cont (mem_Ici.mpr ht)
    exact (((backsteppingOp_eq_iff (continuousOn_backsteppingOp huh_sl
      (continuousOn_exactKernelOp hβ_sl)) huh_sl hβ_sl).mpr fun _ _ ↦ rfl) hx).symm
  have hw0 : ∀ t ≥ 0, w 0 t = uhat 0 t := fun t _ ↦ by simp [w, backsteppingOp_apply]
  have hw1 : ∀ t ≥ 0, w 1 t = -∫ y in (0 : ℝ)..1, (kbreve (1 - y) t - khat (1 - y) t) *
      backsteppingOp (fun z ↦ w z t) (fun z ↦ βhat z t) y := fun t ht ↦ by
    have huh_sl := intervalIntegral.continuousOn_slice_left huhat_cont (mem_Ici.mpr ht)
    have hkb_sl := continuousOn_exactKernelOp
      (intervalIntegral.continuousOn_slice_left hβhat_cont (mem_Ici.mpr ht))
    have h1y : ContinuousOn (fun y : ℝ ↦ 1 - y) (Icc (0 : ℝ) 1) :=
      continuousOn_const.sub continuousOn_id
    have h1y_m : MapsTo (fun y : ℝ ↦ 1 - y) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
      fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hi_khat : IntervalIntegrable (fun y ↦ khat (1 - y) t * uhat y t) volume 0 1 :=
      (((hkhat_cont t ht).comp h1y h1y_m).mul huh_sl).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    have hi_kb : IntervalIntegrable (fun y ↦ kbreve (1 - y) t * uhat y t) volume 0 1 :=
      ((hkb_sl.comp h1y h1y_m).mul huh_sl).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hconv1 : halfLineConv (fun y ↦ kbreve y t) (fun y ↦ uhat y t) 1 =
        ∫ y in (0 : ℝ)..1, kbreve (1 - y) t * uhat y t := by
      rw [halfLineConv_comm, halfLineConv_eq_intervalIntegral _ _ zero_le_one]
      exact intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
    dsimp [w]; rw [backsteppingOp_apply, huhat_bc t ht, hconv1,
      ← intervalIntegral.integral_sub hi_khat hi_kb, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le zero_le_one] at hy; rw [← hinv y hy t ht]; ring
  have hwx_deriv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ w y t) (wx x t) (Icc (0 : ℝ) 1) x := fun x hx t ht ↦ by
    have huhx_sl := intervalIntegral.continuousOn_slice_left huhatx_cont (mem_Ici.mpr ht)
    have hkb_sl := continuousOn_exactKernelOp
      (intervalIntegral.continuousOn_slice_left hβhat_cont (mem_Ici.mpr ht))
    obtain ⟨uhe, uhxe, huhe_eq, huhxe_eq, huhe_c, huhxe_c, huhe_d⟩ :=
      exists_hasDerivAt_ext_Icc01 (fun y hy ↦ huhat_x y hy t ht) huhx_sl
    let F : ℝ → ℝ → ℝ := fun z ξ ↦ kbreve z t * uhe (ξ - z)
    let Fx : ℝ → ℝ → ℝ := fun z ξ ↦ kbreve z t * uhxe (ξ - z)
    have hkb_fst : ContinuousOn (fun p : ℝ × ℝ ↦ kbreve p.1 t)
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := hkb_sl.comp continuousOn_fst fun _ hp ↦ hp.1
    have hd_conv := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
      (F := F) (Ft := Fx)
      (hkb_fst.mul (huhe_c.comp (continuous_snd.sub continuous_fst)).continuousOn)
      (hkb_fst.mul (huhxe_c.comp (continuous_snd.sub continuous_fst)).continuousOn)
      (fun z _ ξ _ ↦ by
        have hd1 : HasDerivAt (fun η ↦ uhe (η - z)) (uhxe (ξ - z)) ξ := by
          simpa [Function.comp_def] using (huhe_d (ξ - z)).comp ξ ((hasDerivAt_id ξ).sub_const z)
        exact (hd1.const_mul (kbreve z t)).hasDerivWithinAt)
      ⟨le_rfl, zero_le_one⟩ hx eventually_mem_nhdsWithin (hasDerivWithinAt_id x (Icc (0 : ℝ) 1))
    have hcongr_fn : ∀ ξ ∈ Icc (0 : ℝ) 1,
        halfLineConv (fun z ↦ kbreve z t) (fun z ↦ uhat z t) ξ = ∫ z in (0 : ℝ)..ξ, F z ξ := by
      intro ξ hξ; rw [halfLineConv_eq_intervalIntegral _ _ hξ.1]
      refine intervalIntegral.integral_congr fun z hz ↦ ?_; rw [uIcc_of_le hξ.1] at hz
      exact congrArg (kbreve z t * ·)
        (huhe_eq ⟨sub_nonneg.mpr hz.2, (sub_le_self ξ hz.1).trans hξ.2⟩).symm
    have hval_fx : ∫ z in (0 : ℝ)..x, Fx z x =
        halfLineConv (fun z ↦ kbreve z t) (fun z ↦ uhatx z t) x := by
      rw [halfLineConv_eq_intervalIntegral _ _ hx.1]
      refine intervalIntegral.integral_congr fun z hz ↦ ?_; rw [uIcc_of_le hx.1] at hz
      exact congrArg (kbreve z t * ·)
        (huhxe_eq ⟨sub_nonneg.mpr hz.2, (sub_le_self x hz.1).trans hx.2⟩)
    refine (((huhat_x x hx t ht).sub (hd_conv.congr hcongr_fn (hcongr_fn x hx))).congr
      (fun y _ ↦ backsteppingOp_apply _ _ y) (backsteppingOp_apply _ _ x)).congr_deriv ?_
    dsimp only [F, Fx, wx]; rw [sub_self, huhe_eq ⟨le_rfl, zero_le_one⟩, hval_fx]; ring
  have hwt_deriv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ w x s) (wt x t) (Ici (0 : ℝ)) t := fun x hx t₀ ht₀ ↦ by
    set T : ℝ := t₀ + 1
    obtain ⟨Ckbt, hCkbt0, hCkbt⟩ :=
      kernelDerivOp_bdd_on hB hβhat_cont hβhat_bdd hβhatt_meas hβhatt_bdd (by linarith : 0 < T)
    have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T ⊆ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) :=
      Set.prod_mono Subset.rfl Icc_subset_Ici_self
    have hK := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod
      (isCompact_Icc : IsCompact (Icc (0 : ℝ) T))
    obtain ⟨Cuh, hCuh⟩ := hK.exists_bound_of_continuousOn (huhat_cont.mono hsub)
    obtain ⟨Cuht, hCuht⟩ := hK.exists_bound_of_continuousOn (huhatt_cont.mono hsub)
    let F : ℝ → ℝ → ℝ := fun s y ↦ kbreve y s * uhat (x - y) s
    let Ft : ℝ → ℝ → ℝ := fun s y ↦ kbreve_t y s * uhat (x - y) s + kbreve y s * uhatt (x - y) s
    have hdom := hasDerivWithinAt_setIntegral_Icc_of_dominated (F := F) (Ft := Ft)
      (M := Ckbt * max Cuh 0 + B * Real.exp B * max Cuht 0)
      (x := x) (t₁ := 0) (t₂ := T) (t₀ := t₀) ⟨ht₀, by dsimp [T]; linarith⟩
      (fun s hs ↦ integrableOn_mul_sub_of_continuousOn
        (continuousOn_exactKernelOp
          (intervalIntegral.continuousOn_slice_left hβhat_cont (mem_Ici.mpr hs.1)))
        (intervalIntegral.continuousOn_slice_left huhat_cont (mem_Ici.mpr hs.1)) hx)
      (fun y hy s hs ↦ by
        have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hx.2⟩
        have hxy01 : x - y ∈ Icc (0 : ℝ) 1 :=
          ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1).trans hx.2⟩
        exact (((hasDerivWithinAt_exactKernelOp_time_of_aestronglyMeasurable hB hβhat_cont
          hβhat_bdd hβhat_t hβhatt_meas hβhatt_bdd hy01 hs.1).mono Icc_subset_Ici_self).mul
          ((huhat_t (x - y) hxy01 s hs.1).mono Icc_subset_Ici_self)).congr (fun _ _ ↦ rfl) rfl)
      (fun y hy s hs ↦ by
        have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hx.2⟩
        have hxy01 : x - y ∈ Icc (0 : ℝ) 1 :=
          ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1).trans hx.2⟩
        have huh_b : |uhat (x - y) s| ≤ max Cuh 0 :=
          ((Real.norm_eq_abs _).symm.trans_le (hCuh (x - y, s) ⟨hxy01, hs⟩)).trans
            (le_max_left _ _)
        have huht_b : |uhatt (x - y) s| ≤ max Cuht 0 :=
          ((Real.norm_eq_abs _).symm.trans_le (hCuht (x - y, s) ⟨hxy01, hs⟩)).trans
            (le_max_left _ _)
        have h1 : |kbreve_t y s * uhat (x - y) s| ≤ Ckbt * max Cuh 0 := by
          rw [abs_mul]; exact mul_le_mul (hCkbt y hy01 s hs) huh_b (abs_nonneg _) hCkbt0
        have h2 : |kbreve y s * uhatt (x - y) s| ≤ B * Real.exp B * max Cuht 0 := by
          rw [abs_mul]; exact mul_le_mul (abs_exactKernelOp_le_exp hB
            (fun z hz ↦ hβhat_bdd z hz s hs.1) hy01) huht_b (abs_nonneg _) (by positivity)
        exact (abs_add_le _ _).trans (add_le_add h1 h2))
    have ht0_mem : t₀ ∈ Icc (0 : ℝ) T := ⟨ht₀, by dsimp [T]; linarith⟩
    have hint1 := integrableOn_mul_sub_of_aestronglyMeasurable_bdd
      (aestronglyMeasurable_kernelDerivOp
        (intervalIntegral.continuousOn_slice_left hβhat_cont (mem_Ici.mpr ht₀))
        (hβhatt_meas t₀ ht₀))
      ((intervalIntegral.continuousOn_slice_left huhat_cont (mem_Ici.mpr ht₀)).aestronglyMeasurable
        (μ := volume) measurableSet_Icc)
      (fun y hy ↦ hCkbt y hy t₀ ht0_mem)
      (fun y hy ↦ (Real.norm_eq_abs _).symm.trans_le (hCuh (y, t₀) ⟨hy, ht0_mem⟩)) hx
    have hint2 := integrableOn_mul_sub_of_continuousOn
      (continuousOn_exactKernelOp
        (intervalIntegral.continuousOn_slice_left hβhat_cont (mem_Ici.mpr ht₀)))
      (intervalIntegral.continuousOn_slice_left huhatt_cont (mem_Ici.mpr ht₀)) hx
    have hval_eq : ∫ y in Icc (0 : ℝ) x, Ft t₀ y =
        halfLineConv (fun y ↦ kbreve_t y t₀) (fun y ↦ uhat y t₀) x +
          halfLineConv (fun y ↦ kbreve y t₀) (fun y ↦ uhatt y t₀) x := by
      dsimp only [Ft]; rw [integral_add hint1 hint2, halfLineConv_apply, halfLineConv_apply]
    have hd_conv := ((hdom.congr (fun s _ ↦ halfLineConv_apply (fun y ↦ kbreve y s)
        (fun y ↦ uhat y s) x) (halfLineConv_apply (fun y ↦ kbreve y t₀)
        (fun y ↦ uhat y t₀) x)).congr_deriv hval_eq).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, by change t₀ < T; dsimp [T]; linarith,
        fun s (hs : s ∈ Iio T ∩ Ici (0 : ℝ)) ↦ ⟨hs.2, le_of_lt hs.1⟩⟩)
    exact (((huhat_t x hx t₀ ht₀).sub hd_conv).congr
      (fun s _ ↦ backsteppingOp_apply _ _ x) (backsteppingOp_apply _ _ x)).congr_deriv
        (by dsimp [wt]; ring)
  have hpde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, wt x t = wx x t - kbreve x t * e 0 t +
      γ₀ * (u 0 t) ^ 2 * backsteppingOp (fun y ↦ e y t) (fun y ↦ kbreve y t) x -
      halfLineConv (fun y ↦ kbreve_t y t) (backsteppingOp (fun z ↦ w z t) (fun z ↦ βhat z t))
        x :=
    fun x hx t ht ↦ by
      have hβ_sl := intervalIntegral.continuousOn_slice_left hβhat_cont (mem_Ici.mpr ht)
      have hkb_sl := continuousOn_exactKernelOp hβ_sl
      have huhx_sl := intervalIntegral.continuousOn_slice_left huhatx_cont (mem_Ici.mpr ht)
      have he_sl : ContinuousOn (fun y ↦ e y t) (Icc (0 : ℝ) 1) :=
        (intervalIntegral.continuousOn_slice_left hu_cont (mem_Ici.mpr ht)).sub
          (intervalIntegral.continuousOn_slice_left huhat_cont (mem_Ici.mpr ht))
      have hc1 : halfLineConv (fun y ↦ kbreve y t) (fun y ↦ uhatt y t) x =
          halfLineConv (fun y ↦ kbreve y t)
            (fun y ↦ uhatx y t + (u 0 t * βhat y t + γ₀ * (u 0 t) ^ 2 * e y t)) x :=
        halfLineConv_congr_Icc (fun _ _ ↦ rfl)
          (fun y hy ↦ by dsimp [e]; rw [huhat_pde y hy t ht]; ring) hx
      have hc_b0 : ContinuousOn (fun y ↦ u 0 t * βhat y t) (Icc (0 : ℝ) 1) :=
        continuousOn_const.mul hβ_sl
      have hc_e0 : ContinuousOn (fun y ↦ γ₀ * (u 0 t) ^ 2 * e y t) (Icc (0 : ℝ) 1) :=
        continuousOn_const.mul he_sl
      have hc2 := halfLineConv_add_right_of_continuousOn hkb_sl huhx_sl (hc_b0.add hc_e0) hx
      have hc3 := halfLineConv_add_right_of_continuousOn hkb_sl hc_b0 hc_e0 hx
      have hc_mul1 : halfLineConv (fun y ↦ kbreve y t) (fun y ↦ u 0 t * βhat y t) x =
          u 0 t * halfLineConv (fun y ↦ βhat y t) (fun y ↦ kbreve y t) x := by
        rw [halfLineConv_mul_const, halfLineConv_comm]
      have hc_mul2 : halfLineConv (fun y ↦ kbreve y t) (fun y ↦ γ₀ * (u 0 t) ^ 2 * e y t) x =
          (γ₀ * (u 0 t) ^ 2) * halfLineConv (fun y ↦ kbreve y t) (fun y ↦ e y t) x :=
        halfLineConv_mul_const (γ₀ * (u 0 t) ^ 2) (fun y ↦ kbreve y t) (fun y ↦ e y t) x
      have hker : u 0 t * (kbreve x t - halfLineConv (fun y ↦ βhat y t) (fun y ↦ kbreve y t) x +
          βhat x t) = 0 := by rw [exactKernelOp_eq hβ_sl hx, mul_zero]
      have hinv_congr : halfLineConv (fun y ↦ kbreve_t y t) (fun y ↦ uhat y t) x =
          halfLineConv (fun y ↦ kbreve_t y t)
            (backsteppingOp (fun z ↦ w z t) (fun z ↦ βhat z t)) x :=
        halfLineConv_congr_Icc (fun _ _ ↦ rfl) (fun y hy ↦ hinv y hy t ht) hx
      dsimp only [wt, wx]
      change uhatt x t - halfLineConv (fun y ↦ kbreve y t) (fun y ↦ uhatt y t) x -
          halfLineConv (fun y ↦ kbreve_t y t) (fun y ↦ uhat y t) x = _
      rw [huhat_pde x hx t ht, show u x t - uhat x t = e x t from rfl, hc1]
      change uhatx x t + βhat x t * u 0 t + γ₀ * e x t * (u 0 t) ^ 2 -
          halfLineConv (fun y ↦ kbreve y t)
            ((fun y ↦ uhatx y t) + ((fun y ↦ u 0 t * βhat y t) +
              (fun y ↦ γ₀ * (u 0 t) ^ 2 * e y t))) x -
          halfLineConv (fun y ↦ kbreve_t y t) (fun y ↦ uhat y t) x = _
      rw [hc2, hc3, hc_mul1, hc_mul2, hinv_congr, backsteppingOp_apply]
      dsimp only [kbreve, e] at hker ⊢; linarith
  exact ⟨hinv, hw0, hw1, hwx_deriv, hwt_deriv, hpde⟩

end PerturbedObserverTargetSystem

end Papers.arxiv_2401_07862
