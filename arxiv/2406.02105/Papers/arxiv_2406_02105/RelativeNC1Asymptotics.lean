module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignesh Kothapalli, Tom Tirer, "Can Kernel
   Methods Explain How the Data Affects Neural Collapse?", arXiv:2406.02105 (v3),
   https://arxiv.org/abs/2406.02105. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02105.RelativeNC1

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Stochastic Expected-Ratio Convergence for Relative NC1 (Corollary F.2)

This module proves full stochastic expected-ratio convergence for the 1D linear data kernel
`linearDataKernel1D` and for the relative $\mathcal{N}\mathcal{C}_1$ ratio
$\mathbb{E}[\mathcal{N}\mathcal{C}_1(\mathbf{H}_{GP/NTK})] /
\mathbb{E}[\mathcal{N}\mathcal{C}_1(\mathbf{X})]$ in Appendix F, Corollary F.2
(`cor:exp_rel_nc_nngp_1d_relu`, Eqs. (149)–(155)) of Vignesh Kothapalli and Tom Tirer, *"Can Kernel
Methods Explain How the Data Affects Neural Collapse?"* (`arXiv:2406.02105v3`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2406_02105.tendsto_integral_kernelNc1_linearData_proportional_atTop` and
  `Papers.arxiv_2406_02105.tendsto_integral_kernelNc1_linearData_atTop`: fourth-moment
  convergence of $\mathbb{E}[\mathcal{N}\mathcal{C}_1(\mathbf{X})]$ for `linearDataKernel1D` on
  proportional and balanced two-class sign-separated ensembles (covering unbounded Gaussian-derived
  laws).
* `Papers.arxiv_2406_02105.tendsto_integral_kernelNc1_relu1D_div_linearData_proportional_atTop`,
  `Papers.arxiv_2406_02105.tendsto_integral_kernelNc1_relu1D_div_linearData_atTop`,
  `Papers.arxiv_2406_02105.tendsto_integral_kernelNc1_ntkRelu1D_div_linearData_atTop`, and
  `Papers.arxiv_2406_02105.tendsto_integral_kernelNc1_relu1D_div_linearData_symmetric_atTop`:
  convergence of $\mathbb{E}[\mathcal{N}\mathcal{C}_1(\mathbf{H}_{GP/NTK})] /
  \mathbb{E}[\mathcal{N}\mathcal{C}_1(\mathbf{X})]$ to
  $1 - 2\mu_0\mu_1 / (\mu_0^2 + \mu_1^2) = (\mu_0 - \mu_1)^2 / (\mu_0^2 + \mu_1^2)$ (and $2$ when
  $\mu_0 = -\mu_1 \ne 0$), independently of the class imbalance ratio `a : b`.
* `Papers.arxiv_2406_02105.exists_relativeNc1_witness`: concrete non-vacuity witness on
  $d_0 = 1$, $C = 2$, combining deterministic `relativeNc1` evaluations with the unbounded
  continuous shifted half-normal ensemble where the stochastic expected-$\mathcal{N}\mathcal{C}_1$
  ratio converges to $2$.

## Source correspondence

* Appendix F, Corollary F.2 (`cor:exp_rel_nc_nngp_1d_relu`, Eqs. (149)–(155)):
  `tendsto_integral_kernelNc1_linearData_proportional_atTop`,
  `tendsto_integral_kernelNc1_linearData_atTop`,
  `tendsto_integral_kernelNc1_relu1D_div_linearData_proportional_atTop`,
  `tendsto_integral_kernelNc1_relu1D_div_linearData_atTop`,
  `tendsto_integral_kernelNc1_ntkRelu1D_div_linearData_atTop`,
  `tendsto_integral_kernelNc1_relu1D_div_linearData_symmetric_atTop`, and
  `exists_relativeNc1_witness`.

## Formalization Notes

* **Imbalanced-class cancellation in Corollary F.2 (`arXiv:2406.02105v3`, Appendix F, Eq. (149))**:
  Under the exact general-count kernel trace identities (`SetupAndNC1`), the proportional
  class-count factors cancel identically between 1D ReLU NNGP/NTK and `linearDataKernel1D`, so
  the stochastic ratio converges to $1 - 2\mu_0\mu_1 / (\mu_0^2 + \mu_1^2) > 0$ for every
  proportional schedule `![a * m, b * m]` (`a, b > 0`) rather than the unweighted imbalanced
  display refuted by `exists_imbalanced_cor_exp_rel_nc_counterexample` (`RelativeNC1`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace MatrixOrder NNReal Topology

noncomputable section

namespace Papers.arxiv_2406_02105

private theorem kernelTraceBetween_eq_asym {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) :
    kernelTraceBetween n Q X =
      (1 / (C : ℝ)) * (∑ c : Fin C, (1 / (n c : ℝ) ^ 2) *
          ∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩) (X ⟨c, j⟩)) -
        (2 / ((C : ℝ) * (totalSamples n : ℝ))) *
          (∑ c : Fin C, (1 / (n c : ℝ)) * ∑ i : Fin (n c), ∑ p, Q (X ⟨c, i⟩) (X p)) +
        (1 / (totalSamples n : ℝ) ^ 2) * ∑ p, ∑ q, Q (X p) (X q) := rfl

private lemma cast_totalSamples_two_asym (n : Fin 2 → ℕ) :
    (totalSamples n : ℝ) = (n 0 : ℝ) + (n 1 : ℝ) := by
  rw [totalSamples_succ, totalSamples_succ, totalSamples_zero]
  simp

private lemma cast_totalSamples_balanced_asym (m : ℕ) :
    (totalSamples ![m, m] : ℝ) = 2 * (m : ℝ) := by
  rw [cast_totalSamples_two_asym]; simp [two_mul]

private lemma totalSamples_prop_counts_asym (a b m : ℕ) :
    (totalSamples ![a * m, b * m] : ℝ) = ((a : ℝ) + (b : ℝ)) * (m : ℝ) := by
  rw [cast_totalSamples_two_asym]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_mul]; ring

private lemma tendsto_sub_mul_natCast_inv_asym (L c : ℝ) :
    Tendsto (fun m : ℕ => L - c * (m : ℝ)⁻¹) atTop (𝓝 L) := by
  simpa using tendsto_const_nhds.sub
    ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c)

private lemma tendsto_add_mul_natCast_inv_asym (L c : ℝ) :
    Tendsto (fun m : ℕ => L + c * (m : ℝ)⁻¹) atTop (𝓝 L) := by
  simpa using tendsto_const_nhds.add
    ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c)

private theorem integrable_finset_sum_asym {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : Integrable (fun _ : Ω => (0 : ℝ)) P := by
      simpa only [Pi.zero_def] using (integrable_zero Ω ℝ P)
    simpa only [Finset.sum_empty] using hz
  | @insert a s ha ih =>
    have hfa : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun ω => ∑ i ∈ s, f i ω) P :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [heq]
    exact hfa.add hfs

private theorem integral_finset_sum_asym {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hfs_int : Integrable (fun ω => ∑ i ∈ s, f i ω) P :=
      integrable_finset_sum_asym s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [heq, integral_add hfa hfs_int, ih fun i hi => hf i (Finset.mem_insert_of_mem hi),
      Finset.sum_insert ha]

private theorem pow_four_sub_le_eight (a b : ℝ) :
    (a - b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
  have h1 : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a + b)]
  have h2 : (2 * a ^ 2 + 2 * b ^ 2) ^ 2 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have hnn : 0 ≤ (a - b) ^ 2 := sq_nonneg _
  have hsq := mul_self_le_mul_self hnn h1
  calc (a - b) ^ 4 = (a - b) ^ 2 * (a - b) ^ 2 := by ring
    _ ≤ (2 * a ^ 2 + 2 * b ^ 2) * (2 * a ^ 2 + 2 * b ^ 2) := hsq
    _ = (2 * a ^ 2 + 2 * b ^ 2) ^ 2 := by ring
    _ ≤ 8 * a ^ 4 + 8 * b ^ 4 := h2

private theorem diff_sq_sub_sq_le_asym (u0 u1 d : ℝ) :
    ((u0 - u1) ^ 2 + 2 * d * (u0 - u1)) ^ 2 ≤
      (16 * u0 ^ 4 + 16 * u1 ^ 4) + (16 * d ^ 2 * u0 ^ 2 + 16 * d ^ 2 * u1 ^ 2) := by
  have h1 : ((u0 - u1) ^ 2 + 2 * d * (u0 - u1)) ^ 2 ≤
      2 * (u0 - u1) ^ 4 + 8 * d ^ 2 * (u0 - u1) ^ 2 := by
    nlinarith [sq_nonneg ((u0 - u1) ^ 2 - 2 * d * (u0 - u1))]
  have h2 : (u0 - u1) ^ 4 ≤ 8 * u0 ^ 4 + 8 * u1 ^ 4 := pow_four_sub_le_eight u0 u1
  have h3 : (u0 - u1) ^ 2 ≤ 2 * u0 ^ 2 + 2 * u1 ^ 2 := by nlinarith [sq_nonneg (u0 + u1)]
  have h3d : 8 * d ^ 2 * (u0 - u1) ^ 2 ≤ 16 * d ^ 2 * u0 ^ 2 + 16 * d ^ 2 * u1 ^ 2 := by
    have hd : 0 ≤ 8 * d ^ 2 := by positivity
    calc 8 * d ^ 2 * (u0 - u1) ^ 2 ≤ 8 * d ^ 2 * (2 * u0 ^ 2 + 2 * u1 ^ 2) :=
          mul_le_mul_of_nonneg_left h3 hd
      _ = 16 * d ^ 2 * u0 ^ 2 + 16 * d ^ 2 * u1 ^ 2 := by ring
  linarith

private theorem integrable_pow_four_of_memLp_four_asym {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 4 P) : Integrable (fun ω => f ω ^ 4) P := by
  have h := hf.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  have heq : (fun ω => ‖f ω‖ ^ 4) = fun ω => f ω ^ 4 := by
    funext ω; rw [Real.norm_eq_abs, show |f ω| ^ 4 = (|f ω| ^ 2) ^ 2 by ring, sq_abs]; ring
  rwa [heq] at h

private lemma linearData_trace_props {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : Fin 2 → ℕ} (hn : ∀ c, 0 < n c)
    {X : ((c : Fin 2) × Fin (n c)) → Ω → ℝ} {M₄ : ℝ}
    (hindep : iIndepFun (fun p ω => X p ω) P)
    (hmem4 : ∀ p, MemLp (X p) 4 P)
    (hmom4 : ∀ p, (∫ ω, X p ω ^ 4 ∂P) ≤ M₄)
    {μ σ : Fin 2 → ℝ}
    (hmean : ∀ (c : Fin 2) (i : Fin (n c)), (∫ ω, X ⟨c, i⟩ ω ∂P) = μ c)
    (hvar : ∀ (c : Fin 2) (i : Fin (n c)), variance (fun ω => X ⟨c, i⟩ ω) P = σ c ^ 2) :
    MemLp (fun ω => kernelTraceWithin n linearDataKernel1D (fun p => X p ω)) 2 P ∧
      MemLp (fun ω => kernelTraceBetween n linearDataKernel1D (fun p => X p ω)) 2 P ∧
      variance (fun ω => kernelTraceWithin n linearDataKernel1D (fun p => X p ω)) P ≤
        4 * ((M₄ + (96 * (M₄ + μ 0 ^ 4) + 8 * μ 0 ^ 2 * σ 0 ^ 2)) / (n 0 : ℝ) +
          (M₄ + (96 * (M₄ + μ 1 ^ 4) + 8 * μ 1 ^ 2 * σ 1 ^ 2)) / (n 1 : ℝ)) ∧
      variance (fun ω => kernelTraceBetween n linearDataKernel1D (fun p => X p ω)) P ≤
        (768 * (M₄ + μ 0 ^ 4) + 16 * (μ 0 - μ 1) ^ 2 * σ 0 ^ 2) / (n 0 : ℝ) +
          (768 * (M₄ + μ 1 ^ 4) + 16 * (μ 0 - μ 1) ^ 2 * σ 1 ^ 2) / (n 1 : ℝ) := by
  have hp0 := sampleMean_props_fourth_moment hindep hmem4 hmom4 hmean hvar 0 (hn 0)
  have hp1 := sampleMean_props_fourth_moment hindep hmem4 hmom4 hmean hvar 1 (hn 1)
  have hN_eq := cast_totalSamples_two_asym n
  have hN_pos : (0 : ℝ) < (totalSamples n : ℝ) := Nat.cast_pos.mpr (totalSamples_pos two_pos hn)
  have hw_le (c : Fin 2) :
      0 ≤ (n c : ℝ) / (totalSamples n : ℝ) ∧ (n c : ℝ) / (totalSamples n : ℝ) ≤ 1 := by
    refine ⟨by positivity, (div_le_one hN_pos).mpr ?_⟩; rw [hN_eq]; fin_cases c <;> simp
  set coef : ℝ := ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) / (2 * (totalSamples n : ℝ) ^ 2)
  have hcoef : coef ≤ 1 := by
    dsimp only [coef]; rw [div_le_one (by positivity), hN_eq]
    nlinarith [Nat.cast_nonneg (α := ℝ) (n 0), Nat.cast_nonneg (α := ℝ) (n 1)]
  set M1_0 := fun ω => sampleMean n (fun p => X p ω) 0
  set M1_1 := fun ω => sampleMean n (fun p => X p ω) 1
  have hM1_0_4 : MemLp M1_0 4 P := hp0.1
  have hM1_1_4 : MemLp M1_1 4 P := hp1.1
  have hM1_0_2 : MemLp M1_0 2 P := hM1_0_4.mono_exponent (by norm_num)
  have hM1_1_2 : MemLp M1_1 2 P := hM1_1_4.mono_exponent (by norm_num)
  have hM1sq_0 := hp0.2.1
  have hM2_0 := hp0.2.2.1
  have hM1sq_1 := hp1.2.1
  have hM2_1 := hp1.2.2.1
  have hdiff4 : MemLp (fun ω => M1_0 ω - M1_1 ω) 4 P := hM1_0_4.sub hM1_1_4
  have hdiff_sq2 : MemLp (fun ω => (M1_0 ω - M1_1 ω) ^ 2) 2 P := by
    have hsq : MemLp ((fun ω => M1_0 ω - M1_1 ω) ^ 2) 2 P := by
      rw [memLp_two_iff_integrable_sq (hdiff4.aestronglyMeasurable.pow 2)]
      simpa only [Pi.pow_apply, show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro x; ring] using
        integrable_pow_four_of_memLp_four_asym hdiff4
    exact hsq
  have hW_eq : (fun ω => kernelTraceWithin n linearDataKernel1D (fun p => X p ω)) =
      fun ω => ((n 0 : ℝ) / (totalSamples n : ℝ)) *
          (sampleMeanSq n (fun p => X p ω) 0 - M1_0 ω ^ 2) +
        ((n 1 : ℝ) / (totalSamples n : ℝ)) *
          (sampleMeanSq n (fun p => X p ω) 1 - M1_1 ω ^ 2) :=
    funext fun _ => kernelTraceWithin_linearData_eq hn _
  have hB_eq : (fun ω => kernelTraceBetween n linearDataKernel1D (fun p => X p ω)) =
      fun ω => coef * (M1_0 ω - M1_1 ω) ^ 2 :=
    funext fun _ => kernelTraceBetween_linearData_eq hn _
  have hW_mem2 : MemLp (fun ω => kernelTraceWithin n linearDataKernel1D (fun p => X p ω)) 2 P := by
    rw [hW_eq]
    exact ((hM2_0.sub hM1sq_0).const_mul _).add ((hM2_1.sub hM1sq_1).const_mul _)
  have hB_mem2 : MemLp (fun ω => kernelTraceBetween n linearDataKernel1D (fun p => X p ω)) 2 P := by
    rw [hB_eq]; exact hdiff_sq2.const_mul coef
  refine ⟨hW_mem2, hB_mem2, ?_, ?_⟩
  · rw [hW_eq]
    have hsum :
        variance (fun ω =>
            ((n 0 : ℝ) / (totalSamples n : ℝ)) *
              (sampleMeanSq n (fun p => X p ω) 0 - M1_0 ω ^ 2) +
            ((n 1 : ℝ) / (totalSamples n : ℝ)) *
              (sampleMeanSq n (fun p => X p ω) 1 - M1_1 ω ^ 2)) P ≤
          2 * ((n 0 : ℝ) / (totalSamples n : ℝ)) ^ 2 *
            variance (fun ω => sampleMeanSq n (fun p => X p ω) 0 - M1_0 ω ^ 2) P +
          2 * ((n 1 : ℝ) / (totalSamples n : ℝ)) ^ 2 *
            variance (fun ω => sampleMeanSq n (fun p => X p ω) 1 - M1_1 ω ^ 2) P :=
      variance_linear_comb_le (hM2_0.sub hM1sq_0) (hM2_1.sub hM1sq_1)
        ((n 0 : ℝ) / (totalSamples n : ℝ)) ((n 1 : ℝ) / (totalSamples n : ℝ))
    have hd0 := variance_diff_le_two_mul hM2_0 hM1sq_0
    have hd1 := variance_diff_le_two_mul hM2_1 hM1sq_1
    have hw_sq (c : Fin 2) : ((n c : ℝ) / (totalSamples n : ℝ)) ^ 2 ≤ 1 := by
      nlinarith [(hw_le c).1, (hw_le c).2]
    have h0_b : variance (fun ω => sampleMeanSq n (fun p => X p ω) 0 - M1_0 ω ^ 2) P ≤
        2 * ((M₄ + (96 * (M₄ + μ 0 ^ 4) + 8 * μ 0 ^ 2 * σ 0 ^ 2)) / (n 0 : ℝ)) := by
      have h1 := hp0.2.2.2.2.2; have h2 := hp0.2.2.2.2.1; ring_nf at h1 h2 ⊢; linarith
    have h1_b : variance (fun ω => sampleMeanSq n (fun p => X p ω) 1 - M1_1 ω ^ 2) P ≤
        2 * ((M₄ + (96 * (M₄ + μ 1 ^ 4) + 8 * μ 1 ^ 2 * σ 1 ^ 2)) / (n 1 : ℝ)) := by
      have h1 := hp1.2.2.2.2.2; have h2 := hp1.2.2.2.2.1; ring_nf at h1 h2 ⊢; linarith
    have hle0 := mul_le_mul (hw_sq 0) h0_b (variance_nonneg _ _) zero_le_one
    have hle1 := mul_le_mul (hw_sq 1) h1_b (variance_nonneg _ _) zero_le_one
    linarith
  · rw [hB_eq, variance_const_mul]
    have hcoef_sq : coef ^ 2 ≤ 1 := by
      have hnn : 0 ≤ coef := by dsimp only [coef]; positivity
      nlinarith
    have hM1_pow4 (c : Fin 2) :
        (∫ ω, (sampleMean n (fun p => X p ω) c - μ c) ^ 4 ∂P) ≤
          48 * (M₄ + μ c ^ 4) / (n c : ℝ) := by
      have hnc_ge1 : (1 : ℝ) ≤ (n c : ℝ) := by exact_mod_cast hn c
      have hM4_nn : 0 ≤ M₄ :=
        (integral_nonneg fun ω => by positivity : 0 ≤ ∫ ω, X ⟨c, ⟨0, hn c⟩⟩ ω ^ 4 ∂P).trans
          (hmom4 ⟨c, ⟨0, hn c⟩⟩)
      have h4 := sampleMean_sub_pow_four_le hindep hmem4 hmom4 hmean c (hn c)
      calc (∫ ω, (sampleMean n (fun p => X p ω) c - μ c) ^ 4 ∂P)
          ≤ 48 * (M₄ + μ c ^ 4) / (n c : ℝ) ^ 2 := h4
        _ = (48 * (M₄ + μ c ^ 4) / (n c : ℝ)) / (n c : ℝ) := by ring
        _ ≤ 48 * (M₄ + μ c ^ 4) / (n c : ℝ) := div_le_self (by positivity) hnc_ge1
    have hM1_sq (c : Fin 2) :
        (∫ ω, (sampleMean n (fun p => X p ω) c - μ c) ^ 2 ∂P) ≤ σ c ^ 2 / (n c : ℝ) := by
      have hnc_ne : (n c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn c).ne'
      have hM1_2 : MemLp (fun ω => sampleMean n (fun p => X p ω) c) 2 P := by
        fin_cases c
        · exact hM1_0_2
        · exact hM1_1_2
      have hM1_mean : (∫ ω, sampleMean n (fun p => X p ω) c ∂P) = μ c := by
        simp only [sampleMean_def, integral_const_mul]
        rw [integral_finset_sum_asym Finset.univ fun i _ =>
          ((hmem4 ⟨c, i⟩).mono_exponent (by norm_num)).integrable one_le_two]
        simp_rw [hmean c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hnc_ne]
      have hvar_eq := variance_eq_integral hM1_2.aemeasurable
      rw [hM1_mean] at hvar_eq
      rw [← hvar_eq]
      fin_cases c
      · exact hp0.2.2.2.1
      · exact hp1.2.2.2.1
    set d : ℝ := μ 0 - μ 1
    set D : Ω → ℝ := fun ω => (M1_0 ω - M1_1 ω) ^ 2 - d ^ 2
    have hD_int : Integrable (fun ω => D ω ^ 2) P := (hdiff_sq2.sub (memLp_const _)).integrable_sq
    have hvar_le_D : variance (fun ω => (M1_0 ω - M1_1 ω) ^ 2) P ≤ ∫ ω, D ω ^ 2 ∂P := by
      set Y : Ω → ℝ := fun ω => (M1_0 ω - M1_1 ω) ^ 2
      set mY : ℝ := ∫ ω, Y ω ∂P
      have hY_int : Integrable Y P := hdiff_sq2.integrable one_le_two
      have hYc_sq : Integrable (fun ω => (Y ω - mY) ^ 2) P :=
        (hdiff_sq2.sub (memLp_const _)).integrable_sq
      have hYc : Integrable (fun ω => Y ω - mY) P := hY_int.sub (integrable_const _)
      have h12 : Integrable (fun ω => (Y ω - mY) ^ 2 + 2 * (mY - d ^ 2) * (Y ω - mY)) P :=
        hYc_sq.add (hYc.const_mul _)
      have hexp : (fun ω => D ω ^ 2) = fun ω =>
          ((Y ω - mY) ^ 2 + 2 * (mY - d ^ 2) * (Y ω - mY)) + (mY - d ^ 2) ^ 2 :=
        funext fun ω => by dsimp only [D, Y]; ring
      have hint : (∫ ω, D ω ^ 2 ∂P) = variance Y P + (mY - d ^ 2) ^ 2 := by
        rw [hexp, integral_add h12 (integrable_const _), integral_add hYc_sq (hYc.const_mul _),
          integral_const_mul, integral_sub hY_int (integrable_const _), integral_const,
          probReal_univ, one_smul, sub_self, mul_zero, add_zero, integral_const, probReal_univ,
          one_smul, ← variance_eq_integral hdiff_sq2.aemeasurable]
      linarith [sq_nonneg (mY - d ^ 2)]
    have hpt (ω : Ω) : D ω ^ 2 ≤
        (16 * (M1_0 ω - μ 0) ^ 4 + 16 * (M1_1 ω - μ 1) ^ 4) +
          (16 * d ^ 2 * (M1_0 ω - μ 0) ^ 2 + 16 * d ^ 2 * (M1_1 ω - μ 1) ^ 2) := by
      have hD_rew : D ω = ((M1_0 ω - μ 0) - (M1_1 ω - μ 1)) ^ 2 +
          2 * d * ((M1_0 ω - μ 0) - (M1_1 ω - μ 1)) := by
        dsimp only [D, d]; ring
      rw [hD_rew]
      exact diff_sq_sub_sq_le_asym (M1_0 ω - μ 0) (M1_1 ω - μ 1) d
    have h0_4 : Integrable (fun ω => (M1_0 ω - μ 0) ^ 4) P :=
      integrable_pow_four_of_memLp_four_asym (hM1_0_4.sub (memLp_const _))
    have h1_4 : Integrable (fun ω => (M1_1 ω - μ 1) ^ 4) P :=
      integrable_pow_four_of_memLp_four_asym (hM1_1_4.sub (memLp_const _))
    have h0_2 : Integrable (fun ω => (M1_0 ω - μ 0) ^ 2) P :=
      (hM1_0_2.sub (memLp_const _)).integrable_sq
    have h1_2 : Integrable (fun ω => (M1_1 ω - μ 1) ^ 2) P :=
      (hM1_1_2.sub (memLp_const _)).integrable_sq
    have ha_int : Integrable (fun ω => 16 * (M1_0 ω - μ 0) ^ 4 + 16 * (M1_1 ω - μ 1) ^ 4) P :=
      (h0_4.const_mul 16).add (h1_4.const_mul 16)
    have hb_int :
        Integrable (fun ω => 16 * d ^ 2 * (M1_0 ω - μ 0) ^ 2 + 16 * d ^ 2 * (M1_1 ω - μ 1) ^ 2) P :=
      (h0_2.const_mul (16 * d ^ 2)).add (h1_2.const_mul (16 * d ^ 2))
    have hint_le : (∫ ω, D ω ^ 2 ∂P) ≤
        (768 * (M₄ + μ 0 ^ 4) + 16 * d ^ 2 * σ 0 ^ 2) / (n 0 : ℝ) +
          (768 * (M₄ + μ 1 ^ 4) + 16 * d ^ 2 * σ 1 ^ 2) / (n 1 : ℝ) := by
      have hm : (∫ ω, D ω ^ 2 ∂P) ≤
          ∫ ω, (16 * (M1_0 ω - μ 0) ^ 4 + 16 * (M1_1 ω - μ 1) ^ 4) +
            (16 * d ^ 2 * (M1_0 ω - μ 0) ^ 2 + 16 * d ^ 2 * (M1_1 ω - μ 1) ^ 2) ∂P :=
        integral_mono_ae hD_int (ha_int.add hb_int) (ae_of_all _ hpt)
      rw [integral_add ha_int hb_int, integral_add (h0_4.const_mul 16) (h1_4.const_mul 16),
        integral_add (h0_2.const_mul (16 * d ^ 2)) (h1_2.const_mul (16 * d ^ 2)),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hm
      have hb0 := mul_le_mul_of_nonneg_left (hM1_pow4 0) (by norm_num : (0 : ℝ) ≤ 16)
      have hb1 := mul_le_mul_of_nonneg_left (hM1_pow4 1) (by norm_num : (0 : ℝ) ≤ 16)
      have hc0 := mul_le_mul_of_nonneg_left (hM1_sq 0) (by positivity : 0 ≤ 16 * d ^ 2)
      have hc1 := mul_le_mul_of_nonneg_left (hM1_sq 1) (by positivity : 0 ≤ 16 * d ^ 2)
      have h0e : 16 * (48 * (M₄ + μ 0 ^ 4) / (n 0 : ℝ)) + 16 * d ^ 2 * (σ 0 ^ 2 / (n 0 : ℝ)) =
          (768 * (M₄ + μ 0 ^ 4) + 16 * d ^ 2 * σ 0 ^ 2) / (n 0 : ℝ) := by ring
      have h1e : 16 * (48 * (M₄ + μ 1 ^ 4) / (n 1 : ℝ)) + 16 * d ^ 2 * (σ 1 ^ 2 / (n 1 : ℝ)) =
          (768 * (M₄ + μ 1 ^ 4) + 16 * d ^ 2 * σ 1 ^ 2) / (n 1 : ℝ) := by ring
      linarith
    have hvar_diff : variance (fun ω => (M1_0 ω - M1_1 ω) ^ 2) P ≤
        (768 * (M₄ + μ 0 ^ 4) + 16 * (μ 0 - μ 1) ^ 2 * σ 0 ^ 2) / (n 0 : ℝ) +
          (768 * (M₄ + μ 1 ^ 4) + 16 * (μ 0 - μ 1) ^ 2 * σ 1 ^ 2) / (n 1 : ℝ) :=
      hvar_le_D.trans hint_le
    have hle := mul_le_mul hcoef_sq hvar_diff (variance_nonneg _ _) zero_le_one
    linarith

/-- Proportional-class convergence of the full expected $\mathcal{N}\mathcal{C}_1$ metric for
`linearDataKernel1D` under uniform fourth-moment bounds and almost-sure sign separation:
$\mathbb{E}[\mathcal{N}\mathcal{C}_1(\mathbf{X})] \to
\frac{2(a + b)(a\sigma_0^2 + b\sigma_1^2)}{(a^2 + b^2)(\mu_0 - \mu_1)^2}$. -/
theorem tendsto_integral_kernelNc1_linearData_proportional_atTop
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : (m : ℕ) → Measure (Ω m)) [∀ m, IsProbabilityMeasure (P m)]
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (X : (m : ℕ) → ((c : Fin 2) × Fin ((![a * m, b * m] : Fin 2 → ℕ) c)) → Ω m → ℝ)
    {μ σ : Fin 2 → ℝ} (hμ : μ 0 ≠ μ 1)
    (hindep : ∀ m, iIndepFun (fun p ω => X m p ω) (P m))
    (hsep : ∀ m, ∀ᵐ ω ∂(P m), IsSignSeparated1D (fun p => X m p ω))
    (hmem4 : ∀ m p, MemLp (X m p) 4 (P m))
    {M₄ : ℝ} (hmom4 : ∀ m p, (∫ ω, X m p ω ^ 4 ∂(P m)) ≤ M₄)
    (hmean : ∀ m (c : Fin 2) (i : Fin ((![a * m, b * m] : Fin 2 → ℕ) c)),
      (∫ ω, X m ⟨c, i⟩ ω ∂(P m)) = μ c)
    (hvar : ∀ m (c : Fin 2) (i : Fin ((![a * m, b * m] : Fin 2 → ℕ) c)),
      variance (fun ω => X m ⟨c, i⟩ ω) (P m) = σ c ^ 2) :
    Tendsto (fun m : ℕ =>
      ∫ ω, kernelNc1 ![a * m, b * m] linearDataKernel1D (fun p => X m p ω) ∂(P m))
      atTop
      (𝓝 (2 * ((a : ℝ) + (b : ℝ)) * ((a : ℝ) * σ 0 ^ 2 + (b : ℝ) * σ 1 ^ 2) /
        (((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (μ 0 - μ 1) ^ 2))) := by
  let W : (m : ℕ) → Ω m → ℝ :=
    fun m ω => kernelTraceWithin ![a * m, b * m] linearDataKernel1D (fun p => X m p ω)
  let B : (m : ℕ) → Ω m → ℝ :=
    fun m ω => kernelTraceBetween ![a * m, b * m] linearDataKernel1D (fun p => X m p ω)
  let V₁ : Fin 2 → ℝ := fun c => σ c ^ 2 + μ c ^ 2
  let V₂ : Fin 2 → ℝ := fun c => μ c ^ 2
  let A : ℝ := a; let B_c : ℝ := b
  have hA : 0 < A := Nat.cast_pos.mpr ha
  have hBc : 0 < B_c := Nat.cast_pos.mpr hb
  have hAB : 0 < A + B_c := by positivity
  have hAB2 : 0 < A ^ 2 + B_c ^ 2 := by positivity
  have hμ_diff_pos : 0 < (μ 0 - μ 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hμ)
  let μ_W : ℝ := (A * σ 0 ^ 2 + B_c * σ 1 ^ 2) / (A + B_c)
  let μ_B : ℝ := ((A ^ 2 + B_c ^ 2) / (2 * (A + B_c) ^ 2)) * (μ 0 - μ 1) ^ 2
  have hμB_pos : 0 < μ_B := by dsimp only [μ_B]; positivity
  have hn_pos (m : ℕ) (hm : 1 ≤ m) : ∀ c : Fin 2, 0 < (![a * m, b * m] : Fin 2 → ℕ) c := by
    have hm0 : 0 < m := hm; intro c; fin_cases c <;> simp [ha, hb, hm0]
  have hmom (m : ℕ) : HasTwoClassKernelMoments (P m) ![a * m, b * m] linearDataKernel1D
      (fun p ω => X m p ω) V₁ V₂ (μ 0 * μ 1) :=
    hasTwoClassKernelMoments_linearDataKernel1D_rv (X m) (hindep m)
      (fun p => (hmem4 m p).mono_exponent (by norm_num)) (hmean m) (hvar m)
  have hEW : Tendsto (fun m : ℕ => ∫ ω, W m ω ∂(P m)) atTop (𝓝 μ_W) := by
    simp_rw [show ∀ m, (∫ ω, W m ω ∂(P m)) = exactExpectedTraceWithin ![a * m, b * m] V₁ V₂ from
      fun m => integral_kernelTraceWithin (hmom m)]
    refine (tendsto_sub_mul_natCast_inv_asym μ_W ((σ 0 ^ 2 + σ 1 ^ 2) / (A + B_c))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [exactExpectedTraceWithin_linearData_eq (hn_pos m hm) μ σ]
    simp only [Fin.sum_univ_two, totalSamples_prop_counts_asym, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.cast_mul, μ_W, A, B_c]
    field_simp [hAB.ne', hm_ne]; ring
  have hEB : Tendsto (fun m : ℕ => ∫ ω, B m ω ∂(P m)) atTop (𝓝 μ_B) := by
    simp_rw [show ∀ m, (∫ ω, B m ω ∂(P m)) =
        exactExpectedTraceBetween ![a * m, b * m] V₁ V₂ (μ 0 * μ 1) from
      fun m => integral_kernelTraceBetween (hmom m)]
    let cB : ℝ := σ 0 ^ 2 * (1 / (2 * A) - 1 / (A + B_c) + A / (A + B_c) ^ 2) +
      σ 1 ^ 2 * (1 / (2 * B_c) - 1 / (A + B_c) + B_c / (A + B_c) ^ 2)
    refine (tendsto_add_mul_natCast_inv_asym μ_B cB).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [exactExpectedTraceBetween_linearData_eq (hn_pos m hm) μ σ]
    simp only [Fin.sum_univ_two, totalSamples_prop_counts_asym, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.cast_mul, μ_B, cB, A, B_c]
    field_simp [hA.ne', hBc.ne', hAB.ne', hm_ne]
  have htr (m : ℕ) (hm : 1 ≤ m) :=
    linearData_trace_props (hn_pos m hm) (hindep m) (hmem4 m) (hmom4 m) (hmean m) (hvar m)
  have hVW : Tendsto (fun m => variance (W m) (P m)) atTop (𝓝 0) := by
    refine tendsto_variance_zero_of_le_const_mul_inv P W
      (4 * ((M₄ + (96 * (M₄ + μ 0 ^ 4) + 8 * μ 0 ^ 2 * σ 0 ^ 2)) / A +
        (M₄ + (96 * (M₄ + μ 1 ^ 4) + 8 * μ 1 ^ 2 * σ 1 ^ 2)) / B_c)) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hv := (htr m hm).2.2.1
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_mul, A, B_c] at hv ⊢
    exact hv.trans_eq (by field_simp [hA.ne', hBc.ne', hm_ne])
  have hVB : Tendsto (fun m => variance (B m) (P m)) atTop (𝓝 0) := by
    refine tendsto_variance_zero_of_le_const_mul_inv P B
      ((768 * (M₄ + μ 0 ^ 4) + 16 * (μ 0 - μ 1) ^ 2 * σ 0 ^ 2) / A +
        (768 * (M₄ + μ 1 ^ 4) + 16 * (μ 0 - μ 1) ^ 2 * σ 1 ^ 2) / B_c) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hv := (htr m hm).2.2.2
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_mul, A, B_c] at hv ⊢
    exact hv.trans_eq (by field_simp [hA.ne', hBc.ne', hm_ne])
  have hB_meas (m : ℕ) : AEStronglyMeasurable (B m) (P m) := by
    by_cases hm : m = 0
    · subst hm
      have h0 : B 0 = fun _ => 0 := by
        funext ω; dsimp only [B]; rw [kernelTraceBetween_eq_asym]
        simp
      rw [h0]; exact aestronglyMeasurable_const
    · exact (htr m (Nat.pos_of_ne_zero hm)).2.1.aestronglyMeasurable
  have hratio_bd : ∀ᶠ m in atTop, ∀ᵐ ω ∂(P m), |W m ω / B m ω| ≤ (4 * (A + B_c)) * (m : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    filter_upwards [hsep m] with ω hω
    have hbd_ω := kernelNc1_linearData_nonneg_and_le (hn_pos m hm) hω
    have hnc1_eq : W m ω / B m ω =
        kernelNc1 ![a * m, b * m] linearDataKernel1D (fun p => X m p ω) := rfl
    rw [hnc1_eq, abs_of_nonneg hbd_ω.1]
    exact hbd_ω.2.trans_eq (by rw [totalSamples_prop_counts_asym]; dsimp only [A, B_c]; ring)
  have htail : Tendsto (fun m : ℕ =>
      (m : ℝ) * (P m).real {ω | (hB_meas m).mk (B m) ω < μ_B / 4}) atTop (𝓝 0) := by
    let ε₀ : ℝ := |μ 0 - μ 1| / 4
    have hε₀_pos : 0 < ε₀ := by
      dsimp only [ε₀]; exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hμ)) (by norm_num)
    have hclass_tail (c : Fin 2) {k : ℕ} (hk : 0 < k)
        (hc_eq : ∀ m, (![a * m, b * m] : Fin 2 → ℕ) c = k * m) :
        Tendsto (fun m : ℕ => (m : ℝ) * (P m).real
          {ω | ε₀ ≤ |sampleMean ![a * m, b * m] (fun p => X m p ω) c - μ c|})
          atTop (𝓝 0) := by
      let Y : (m : ℕ) → Fin (k * m) → Ω m → ℝ :=
        fun m i ω => X m ⟨c, i.cast (hc_eq m).symm⟩ ω
      have hY_indep (m : ℕ) : iIndepFun (fun i ω => Y m i ω) (P m) :=
        (hindep m).precomp (g := fun i : Fin (k * m) =>
          (⟨c, i.cast (hc_eq m).symm⟩ :
            (c' : Fin 2) × Fin ((![a * m, b * m] : Fin 2 → ℕ) c')))
          fun i j hij => by
            have hcast : i.cast (hc_eq m).symm = j.cast (hc_eq m).symm :=
              eq_of_heq (Sigma.mk.inj_iff.mp hij).2
            exact Fin.ext (by simpa using congrArg Fin.val hcast)
      have ht := tendsto_mul_measureReal_avg_sub_ge_zero_of_fourth_moment P hk Y hε₀_pos
        hY_indep (fun m i => hmem4 m _) (fun m i => hmom4 m _) (fun m i => hmean m c _)
      refine ht.congr fun m => ?_
      congr 2; ext ω
      simp only [Set.mem_ofPred_eq, sampleMean_def, Y]
      have hsum : (∑ i : Fin (k * m), X m ⟨c, i.cast (hc_eq m).symm⟩ ω) =
          ∑ i : Fin ((![a * m, b * m] : Fin 2 → ℕ) c), X m ⟨c, i⟩ ω := by
        refine Finset.sum_equiv (Fin.castOrderIso (hc_eq m).symm).toEquiv
          (fun _ => by simp) (fun i _ => by rfl)
      have hcast_eq : (((![a * m, b * m] : Fin 2 → ℕ) c : ℕ) : ℝ) = ((k * m : ℕ) : ℝ) :=
        congrArg Nat.cast (hc_eq m)
      rw [hsum, hcast_eq]
    have ht0 := hclass_tail 0 ha (fun _ => rfl)
    have ht1 := hclass_tail 1 hb (fun _ => rfl)
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
      (by simpa using ht0.add ht1)
    filter_upwards [eventually_ge_atTop 1] with m hm
    let S₀ : Set (Ω m) := {ω | ε₀ ≤ |sampleMean ![a * m, b * m] (fun p => X m p ω) 0 - μ 0|}
    let S₁ : Set (Ω m) := {ω | ε₀ ≤ |sampleMean ![a * m, b * m] (fun p => X m p ω) 1 - μ 1|}
    have hsub_ae : {ω | (hB_meas m).mk (B m) ω < μ_B / 4} ≤ᵐ[P m] (S₀ ∪ S₁) := by
      filter_upwards [(hB_meas m).ae_eq_mk] with ω hmk hlt
      have hB_lt : B m ω < μ_B / 4 := by
        have hlt' : (hB_meas m).mk (B m) ω < μ_B / 4 := hlt; linarith
      dsimp only [B] at hB_lt
      rw [kernelTraceBetween_linearData_eq (hn_pos m hm)] at hB_lt
      have hcoef_eq :
          ((((![a * m, b * m] : Fin 2 → ℕ) 0 : ℝ) ^ 2 +
            ((![a * m, b * m] : Fin 2 → ℕ) 1 : ℝ) ^ 2) /
              (2 * (totalSamples ![a * m, b * m] : ℝ) ^ 2)) =
            (A ^ 2 + B_c ^ 2) / (2 * (A + B_c) ^ 2) := by
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [totalSamples_prop_counts_asym]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_mul, A, B_c]
        field_simp [hAB.ne', hm_ne]
      rw [hcoef_eq] at hB_lt
      have hpre_pos : 0 < (A ^ 2 + B_c ^ 2) / (2 * (A + B_c) ^ 2) := by positivity
      have hdiff_lt :
          (sampleMean ![a * m, b * m] (fun p => X m p ω) 0 -
            sampleMean ![a * m, b * m] (fun p => X m p ω) 1) ^ 2 < (μ 0 - μ 1) ^ 2 / 4 := by
        have hB_lt' :
            ((A ^ 2 + B_c ^ 2) / (2 * (A + B_c) ^ 2)) *
              (sampleMean ![a * m, b * m] (fun p => X m p ω) 0 -
                sampleMean ![a * m, b * m] (fun p => X m p ω) 1) ^ 2 <
            ((A ^ 2 + B_c ^ 2) / (2 * (A + B_c) ^ 2)) * ((μ 0 - μ 1) ^ 2 / 4) := by
          dsimp only [μ_B] at hB_lt ⊢; linarith
        exact lt_of_mul_lt_mul_of_nonneg_left hB_lt' hpre_pos.le
      have habs_lt :
          |sampleMean ![a * m, b * m] (fun p => X m p ω) 0 -
            sampleMean ![a * m, b * m] (fun p => X m p ω) 1| < |μ 0 - μ 1| / 2 := by
        have hsq_lt :
            |sampleMean ![a * m, b * m] (fun p => X m p ω) 0 -
              sampleMean ![a * m, b * m] (fun p => X m p ω) 1| ^ 2 < (|μ 0 - μ 1| / 2) ^ 2 := by
          rw [sq_abs, div_pow, sq_abs]; norm_num; exact hdiff_lt
        nlinarith [abs_nonneg (sampleMean ![a * m, b * m] (fun p => X m p ω) 0 -
            sampleMean ![a * m, b * m] (fun p => X m p ω) 1),
          abs_nonneg (μ 0 - μ 1)]
      have htri : |μ 0 - μ 1| ≤
          |sampleMean ![a * m, b * m] (fun p => X m p ω) 0 -
            sampleMean ![a * m, b * m] (fun p => X m p ω) 1| +
          |sampleMean ![a * m, b * m] (fun p => X m p ω) 0 - μ 0| +
          |sampleMean ![a * m, b * m] (fun p => X m p ω) 1 - μ 1| := by
        have h1 : μ 0 - μ 1 =
            (sampleMean ![a * m, b * m] (fun p => X m p ω) 0 -
              sampleMean ![a * m, b * m] (fun p => X m p ω) 1) +
            (-(sampleMean ![a * m, b * m] (fun p => X m p ω) 0 - μ 0) +
              (sampleMean ![a * m, b * m] (fun p => X m p ω) 1 - μ 1)) := by ring
        calc |μ 0 - μ 1|
            ≤ |sampleMean ![a * m, b * m] (fun p => X m p ω) 0 -
                sampleMean ![a * m, b * m] (fun p => X m p ω) 1| +
              |-(sampleMean ![a * m, b * m] (fun p => X m p ω) 0 - μ 0) +
                (sampleMean ![a * m, b * m] (fun p => X m p ω) 1 - μ 1)| := by
              rw [h1]; exact abs_add_le _ _
          _ ≤ _ := by
              linarith [abs_add_le (-(sampleMean ![a * m, b * m] (fun p => X m p ω) 0 - μ 0))
                (sampleMean ![a * m, b * m] (fun p => X m p ω) 1 - μ 1),
                abs_neg (sampleMean ![a * m, b * m] (fun p => X m p ω) 0 - μ 0)]
      by_contra hnot
      simp only [Set.mem_union, not_or, S₀, S₁, Set.mem_ofPred_eq, not_le, ε₀] at hnot
      linarith
    have hreal_le : (P m).real {ω | (hB_meas m).mk (B m) ω < μ_B / 4} ≤
        (P m).real S₀ + (P m).real S₁ :=
      (ENNReal.toReal_mono (measure_ne_top (P m) _) (measure_mono_ae hsub_ae)).trans
        (measureReal_union_le S₀ S₁)
    calc (m : ℝ) * (P m).real {ω | (hB_meas m).mk (B m) ω < μ_B / 4}
        ≤ (m : ℝ) * ((P m).real S₀ + (P m).real S₁) :=
          mul_le_mul_of_nonneg_left hreal_le (Nat.cast_nonneg m)
      _ = (m : ℝ) * (P m).real S₀ + (m : ℝ) * (P m).real S₁ := by ring
  have hlim_eq :
      2 * (A + B_c) * (A * σ 0 ^ 2 + B_c * σ 1 ^ 2) / ((A ^ 2 + B_c ^ 2) * (μ 0 - μ 1) ^ 2) =
        μ_W / μ_B := by
    dsimp only [μ_W, μ_B]; field_simp [hAB.ne', hAB2.ne', hμ_diff_pos.ne']
  rw [hlim_eq]
  simpa only [kernelNc1_def] using
    tendsto_integral_ratio_of_linear_bound_and_tail P W B
      ((eventually_ge_atTop 1).mono fun m hm => (htr m hm).1)
      ((eventually_ge_atTop 1).mono fun m hm => (htr m hm).2.1)
      hB_meas hratio_bd hμB_pos hEW hEB hVW hVB htail

private lemma integral_kernelNc1_cast_asym {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n₁ n₂ : Fin 2 → ℕ} (hn : n₁ = n₂) (Q : ℝ → ℝ → ℝ)
    (X : ((c : Fin 2) × Fin (n₂ c)) → Ω → ℝ) :
    (∫ ω, kernelNc1 n₁ Q (fun p => X ⟨p.1, p.2.cast (congrFun hn p.1)⟩ ω) ∂P) =
      ∫ ω, kernelNc1 n₂ Q (fun p => X p ω) ∂P := by subst hn; rfl

private lemma iIndepFun_cast_asym {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n₁ n₂ : Fin 2 → ℕ} (hn : n₁ = n₂) (X : ((c : Fin 2) × Fin (n₂ c)) → Ω → ℝ)
    (h : iIndepFun (fun p ω => X p ω) P) :
    iIndepFun (fun (p : (c : Fin 2) × Fin (n₁ c)) ω =>
      X ⟨p.1, p.2.cast (congrFun hn p.1)⟩ ω) P := by subst hn; exact h

private lemma isSignSeparated1D_cast_asym {n₁ n₂ : Fin 2 → ℕ} (hn : n₁ = n₂)
    {X : ((c : Fin 2) × Fin (n₂ c)) → ℝ} (h : IsSignSeparated1D X) :
    IsSignSeparated1D (fun (p : (c : Fin 2) × Fin (n₁ c)) =>
      X ⟨p.1, p.2.cast (congrFun hn p.1)⟩) := by subst hn; exact h

/-- Balanced-class ($n_0 = n_1 = m \to \infty$) convergence of the full expected
$\mathcal{N}\mathcal{C}_1$ metric for `linearDataKernel1D` to
$2(\sigma_0^2 + \sigma_1^2) / (\mu_0 - \mu_1)^2$ under uniform fourth-moment bounds and
almost-sure sign separation. -/
theorem tendsto_integral_kernelNc1_linearData_atTop
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : (m : ℕ) → Measure (Ω m)) [∀ m, IsProbabilityMeasure (P m)]
    (X : (m : ℕ) → ((c : Fin 2) × Fin ((![m, m] : Fin 2 → ℕ) c)) → Ω m → ℝ)
    {μ σ : Fin 2 → ℝ} (hμ : μ 0 ≠ μ 1)
    (hindep : ∀ m, iIndepFun (fun p ω => X m p ω) (P m))
    (hsep : ∀ m, ∀ᵐ ω ∂(P m), IsSignSeparated1D (fun p => X m p ω))
    (hmem4 : ∀ m p, MemLp (X m p) 4 (P m))
    {M₄ : ℝ} (hmom4 : ∀ m p, (∫ ω, X m p ω ^ 4 ∂(P m)) ≤ M₄)
    (hmean : ∀ m (c : Fin 2) (i : Fin ((![m, m] : Fin 2 → ℕ) c)),
      (∫ ω, X m ⟨c, i⟩ ω ∂(P m)) = μ c)
    (hvar : ∀ m (c : Fin 2) (i : Fin ((![m, m] : Fin 2 → ℕ) c)),
      variance (fun ω => X m ⟨c, i⟩ ω) (P m) = σ c ^ 2) :
    Tendsto (fun m : ℕ =>
      ∫ ω, kernelNc1 ![m, m] linearDataKernel1D (fun p => X m p ω) ∂(P m))
      atTop (𝓝 (2 * (σ 0 ^ 2 + σ 1 ^ 2) / (μ 0 - μ 1) ^ 2)) := by
  have hdiff_ne : (μ 0 - μ 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hμ)
  have h1m (m : ℕ) : (![1 * m, 1 * m] : Fin 2 → ℕ) = ![m, m] := by simp
  let X' : (m : ℕ) → ((c : Fin 2) × Fin ((![1 * m, 1 * m] : Fin 2 → ℕ) c)) → Ω m → ℝ :=
    fun m (p : (c : Fin 2) × Fin ((![1 * m, 1 * m] : Fin 2 → ℕ) c)) ω =>
      X m ⟨p.1, p.2.cast (congrFun (h1m m) p.1)⟩ ω
  have h := tendsto_integral_kernelNc1_linearData_proportional_atTop P zero_lt_one zero_lt_one
    X' hμ (fun m => iIndepFun_cast_asym (P m) (h1m m) (X m) (hindep m))
    (fun m => (hsep m).mono fun _ hω => isSignSeparated1D_cast_asym (h1m m) hω)
    (fun m _ => hmem4 m _) (fun m _ => hmom4 m _) (fun m c _ => hmean m c _)
    (fun m c _ => hvar m c _)
  have hlim :
      2 * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * (((1 : ℕ) : ℝ) * σ 0 ^ 2 + ((1 : ℕ) : ℝ) * σ 1 ^ 2) /
        ((((1 : ℕ) : ℝ) ^ 2 + ((1 : ℕ) : ℝ) ^ 2) * (μ 0 - μ 1) ^ 2) =
      2 * (σ 0 ^ 2 + σ 1 ^ 2) / (μ 0 - μ 1) ^ 2 := by
    simp only [Nat.cast_one]; field_simp [hdiff_ne]
  have hfun :
      (fun m : ℕ =>
        ∫ ω, kernelNc1 ![1 * m, 1 * m] linearDataKernel1D (fun p => X' m p ω) ∂(P m)) =
      fun m : ℕ =>
        ∫ ω, kernelNc1 ![m, m] linearDataKernel1D (fun p => X m p ω) ∂(P m) :=
    funext fun m => integral_kernelNc1_cast_asym (P m) (h1m m) linearDataKernel1D (X m)
  rwa [hfun, hlim] at h

/-- Proportional-class convergence of the full expected relative $\mathcal{N}\mathcal{C}_1$ ratio
$\mathbb{E}[\mathcal{N}\mathcal{C}_1(\mathbf{H}_{GP})] /
\mathbb{E}[\mathcal{N}\mathcal{C}_1(\mathbf{X})]$ for 1D zero-bias $\mathrm{ReLU}$ NNGP over
raw linear data, converging to
$\frac{(\mu_0 - \mu_1)^2}{\mu_0^2 + \mu_1^2} = 1 - \frac{2\mu_0\mu_1}{\mu_0^2 + \mu_1^2}$
independently of the class imbalance ratio `a : b` (`a, b > 0`). -/
theorem tendsto_integral_kernelNc1_relu1D_div_linearData_proportional_atTop
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : (m : ℕ) → Measure (Ω m)) [∀ m, IsProbabilityMeasure (P m)]
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (X : (m : ℕ) → ((c : Fin 2) × Fin ((![a * m, b * m] : Fin 2 → ℕ) c)) → Ω m → ℝ)
    {σ_w : ℝ} (hσ_w : σ_w ≠ 0) {μ σ : Fin 2 → ℝ}
    (hμ_ne : μ 0 ≠ 0 ∨ μ 1 ≠ 0) (hμ_diff : μ 0 ≠ μ 1) (hσ_ne : σ 0 ≠ 0 ∨ σ 1 ≠ 0)
    (hindep : ∀ m, iIndepFun (fun p ω => X m p ω) (P m))
    (hsep : ∀ m, ∀ᵐ ω ∂(P m), IsSignSeparated1D (fun p => X m p ω))
    (hmem4 : ∀ m p, MemLp (X m p) 4 (P m))
    {M₄ : ℝ} (hmom4 : ∀ m p, (∫ ω, X m p ω ^ 4 ∂(P m)) ≤ M₄)
    (hmean : ∀ m (c : Fin 2) (i : Fin ((![a * m, b * m] : Fin 2 → ℕ) c)),
      (∫ ω, X m ⟨c, i⟩ ω ∂(P m)) = μ c)
    (hvar : ∀ m (c : Fin 2) (i : Fin ((![a * m, b * m] : Fin 2 → ℕ) c)),
      variance (fun ω => X m ⟨c, i⟩ ω) (P m) = σ c ^ 2) :
    Tendsto (fun m : ℕ =>
      (∫ ω, kernelNc1 ![a * m, b * m] (relu1DKernel σ_w) (fun p => X m p ω) ∂(P m)) /
      (∫ ω, kernelNc1 ![a * m, b * m] linearDataKernel1D (fun p => X m p ω) ∂(P m)))
      atTop (𝓝 (1 - 2 * μ 0 * μ 1 / (μ 0 ^ 2 + μ 1 ^ 2))) := by
  have hrelu := tendsto_integral_kernelNc1_relu1D_proportional_atTop P ha hb X hσ_w hμ_ne
    hindep hsep hmem4 hmom4 hmean hvar
  have hdata := tendsto_integral_kernelNc1_linearData_proportional_atTop P ha hb X hμ_diff
    hindep hsep hmem4 hmom4 hmean hvar
  have hA : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hB : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hS_pos : 0 < (a : ℝ) * σ 0 ^ 2 + (b : ℝ) * σ 1 ^ 2 := by
    rcases hσ_ne with h0 | h1
    · linarith [mul_pos hA (sq_pos_of_ne_zero h0), mul_nonneg hB.le (sq_nonneg (σ 1))]
    · linarith [mul_nonneg hA.le (sq_nonneg (σ 0)), mul_pos hB (sq_pos_of_ne_zero h1)]
  have hμ_sq_pos : 0 < μ 0 ^ 2 + μ 1 ^ 2 := by
    rcases hμ_ne with h0 | h1
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (μ 1)]
    · linarith [sq_nonneg (μ 0), sq_pos_of_ne_zero h1]
  have hdiff_pos : 0 < (μ 0 - μ 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hμ_diff)
  have hden_ne :
      2 * ((a : ℝ) + (b : ℝ)) * ((a : ℝ) * σ 0 ^ 2 + (b : ℝ) * σ 1 ^ 2) /
        (((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (μ 0 - μ 1) ^ 2) ≠ 0 := by
    have : 0 < 2 * ((a : ℝ) + (b : ℝ)) * ((a : ℝ) * σ 0 ^ 2 + (b : ℝ) * σ 1 ^ 2) /
        (((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (μ 0 - μ 1) ^ 2) := by positivity
    exact this.ne'
  have hdiv := hrelu.div hdata hden_ne
  have hlim :
      (2 * ((a : ℝ) + (b : ℝ)) * ((a : ℝ) * σ 0 ^ 2 + (b : ℝ) * σ 1 ^ 2) /
        (((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (μ 0 ^ 2 + μ 1 ^ 2))) /
      (2 * ((a : ℝ) + (b : ℝ)) * ((a : ℝ) * σ 0 ^ 2 + (b : ℝ) * σ 1 ^ 2) /
        (((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (μ 0 - μ 1) ^ 2)) =
      1 - 2 * μ 0 * μ 1 / (μ 0 ^ 2 + μ 1 ^ 2) := by
    have hAB_ne : (a : ℝ) + (b : ℝ) ≠ 0 := by positivity
    have hAB2_ne : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [hAB_ne, hAB2_ne, hS_pos.ne', hμ_sq_pos.ne', hdiff_pos.ne']
    ring
  rwa [hlim] at hdiv

/-- Balanced-class ($n_0 = n_1 = m \to \infty$) convergence of the expected relative
$\mathcal{N}\mathcal{C}_1$ ratio
$\mathbb{E}[\mathcal{N}\mathcal{C}_1(\mathbf{H}_{GP})] /
\mathbb{E}[\mathcal{N}\mathcal{C}_1(\mathbf{X})]$ for 1D zero-bias $\mathrm{ReLU}$ NNGP to
$1 - \frac{2\mu_0\mu_1}{\mu_0^2 + \mu_1^2} = \frac{(\mu_0 - \mu_1)^2}{\mu_0^2 + \mu_1^2}$. -/
theorem tendsto_integral_kernelNc1_relu1D_div_linearData_atTop
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : (m : ℕ) → Measure (Ω m)) [∀ m, IsProbabilityMeasure (P m)]
    (X : (m : ℕ) → ((c : Fin 2) × Fin ((![m, m] : Fin 2 → ℕ) c)) → Ω m → ℝ)
    {σ_w : ℝ} (hσ_w : σ_w ≠ 0) {μ σ : Fin 2 → ℝ}
    (hμ_ne : μ 0 ≠ 0 ∨ μ 1 ≠ 0) (hμ_diff : μ 0 ≠ μ 1) (hσ_ne : σ 0 ≠ 0 ∨ σ 1 ≠ 0)
    (hindep : ∀ m, iIndepFun (fun p ω => X m p ω) (P m))
    (hsep : ∀ m, ∀ᵐ ω ∂(P m), IsSignSeparated1D (fun p => X m p ω))
    (hmem4 : ∀ m p, MemLp (X m p) 4 (P m))
    {M₄ : ℝ} (hmom4 : ∀ m p, (∫ ω, X m p ω ^ 4 ∂(P m)) ≤ M₄)
    (hmean : ∀ m (c : Fin 2) (i : Fin ((![m, m] : Fin 2 → ℕ) c)),
      (∫ ω, X m ⟨c, i⟩ ω ∂(P m)) = μ c)
    (hvar : ∀ m (c : Fin 2) (i : Fin ((![m, m] : Fin 2 → ℕ) c)),
      variance (fun ω => X m ⟨c, i⟩ ω) (P m) = σ c ^ 2) :
    Tendsto (fun m : ℕ =>
      (∫ ω, kernelNc1 ![m, m] (relu1DKernel σ_w) (fun p => X m p ω) ∂(P m)) /
      (∫ ω, kernelNc1 ![m, m] linearDataKernel1D (fun p => X m p ω) ∂(P m)))
      atTop (𝓝 (1 - 2 * μ 0 * μ 1 / (μ 0 ^ 2 + μ 1 ^ 2))) := by
  have h1m (m : ℕ) : (![1 * m, 1 * m] : Fin 2 → ℕ) = ![m, m] := by simp
  let X' : (m : ℕ) → ((c : Fin 2) × Fin ((![1 * m, 1 * m] : Fin 2 → ℕ) c)) → Ω m → ℝ :=
    fun m (p : (c : Fin 2) × Fin ((![1 * m, 1 * m] : Fin 2 → ℕ) c)) ω =>
      X m ⟨p.1, p.2.cast (congrFun (h1m m) p.1)⟩ ω
  have h := tendsto_integral_kernelNc1_relu1D_div_linearData_proportional_atTop P zero_lt_one
    zero_lt_one X' hσ_w hμ_ne hμ_diff hσ_ne
    (fun m => iIndepFun_cast_asym (P m) (h1m m) (X m) (hindep m))
    (fun m => (hsep m).mono fun _ hω => isSignSeparated1D_cast_asym (h1m m) hω)
    (fun m _ => hmem4 m _) (fun m _ => hmom4 m _) (fun m c _ => hmean m c _)
    (fun m c _ => hvar m c _)
  have hfun :
      (fun m : ℕ =>
        (∫ ω, kernelNc1 ![1 * m, 1 * m] (relu1DKernel σ_w) (fun p => X' m p ω) ∂(P m)) /
        (∫ ω, kernelNc1 ![1 * m, 1 * m] linearDataKernel1D (fun p => X' m p ω) ∂(P m))) =
      fun m : ℕ =>
        (∫ ω, kernelNc1 ![m, m] (relu1DKernel σ_w) (fun p => X m p ω) ∂(P m)) /
        (∫ ω, kernelNc1 ![m, m] linearDataKernel1D (fun p => X m p ω) ∂(P m)) :=
    funext fun m => by
      rw [integral_kernelNc1_cast_asym (P m) (h1m m) (relu1DKernel σ_w) (X m),
        integral_kernelNc1_cast_asym (P m) (h1m m) linearDataKernel1D (X m)]
  rwa [hfun] at h

/-- Balanced-class ($n_0 = n_1 = m \to \infty$) convergence of the expected relative
$\mathcal{N}\mathcal{C}_1$ ratio for 1D zero-bias $\mathrm{ReLU}$ NTK to
$1 - \frac{2\mu_0\mu_1}{\mu_0^2 + \mu_1^2}$. -/
theorem tendsto_integral_kernelNc1_ntkRelu1D_div_linearData_atTop
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : (m : ℕ) → Measure (Ω m)) [∀ m, IsProbabilityMeasure (P m)]
    (X : (m : ℕ) → ((c : Fin 2) × Fin ((![m, m] : Fin 2 → ℕ) c)) → Ω m → ℝ)
    {σ_w : ℝ} (hσ_w : σ_w ≠ 0) {μ σ : Fin 2 → ℝ}
    (hμ_ne : μ 0 ≠ 0 ∨ μ 1 ≠ 0) (hμ_diff : μ 0 ≠ μ 1) (hσ_ne : σ 0 ≠ 0 ∨ σ 1 ≠ 0)
    (hindep : ∀ m, iIndepFun (fun p ω => X m p ω) (P m))
    (hsep : ∀ m, ∀ᵐ ω ∂(P m), IsSignSeparated1D (fun p => X m p ω))
    (hmem4 : ∀ m p, MemLp (X m p) 4 (P m))
    {M₄ : ℝ} (hmom4 : ∀ m p, (∫ ω, X m p ω ^ 4 ∂(P m)) ≤ M₄)
    (hmean : ∀ m (c : Fin 2) (i : Fin ((![m, m] : Fin 2 → ℕ) c)),
      (∫ ω, X m ⟨c, i⟩ ω ∂(P m)) = μ c)
    (hvar : ∀ m (c : Fin 2) (i : Fin ((![m, m] : Fin 2 → ℕ) c)),
      variance (fun ω => X m ⟨c, i⟩ ω) (P m) = σ c ^ 2) :
    Tendsto (fun m : ℕ =>
      (∫ ω, kernelNc1 ![m, m] (ntkRelu1DKernel σ_w) (fun p => X m p ω) ∂(P m)) /
      (∫ ω, kernelNc1 ![m, m] linearDataKernel1D (fun p => X m p ω) ∂(P m)))
      atTop (𝓝 (1 - 2 * μ 0 * μ 1 / (μ 0 ^ 2 + μ 1 ^ 2))) := by
  simp_rw [fun m => integral_kernelNc1_ntkRelu1D_eq_relu1D (P m) σ_w (X m)]
  exact tendsto_integral_kernelNc1_relu1D_div_linearData_atTop P X hσ_w hμ_ne hμ_diff hσ_ne
    hindep hsep hmem4 hmom4 hmean hvar

/-- Symmetric opposite-mean ($\mu_0 = -\mu_1 \ne 0$) convergence of the full expected relative
$\mathcal{N}\mathcal{C}_1$ ratio for 1D $\mathrm{ReLU}$ NNGP to `2`. -/
theorem tendsto_integral_kernelNc1_relu1D_div_linearData_symmetric_atTop
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : (m : ℕ) → Measure (Ω m)) [∀ m, IsProbabilityMeasure (P m)]
    (X : (m : ℕ) → ((c : Fin 2) × Fin ((![m, m] : Fin 2 → ℕ) c)) → Ω m → ℝ)
    {σ_w : ℝ} (hσ_w : σ_w ≠ 0) {μ σ : Fin 2 → ℝ}
    (hsym : μ 0 = -μ 1) (hμ₁ : μ 1 ≠ 0) (hσ_ne : σ 0 ≠ 0 ∨ σ 1 ≠ 0)
    (hindep : ∀ m, iIndepFun (fun p ω => X m p ω) (P m))
    (hsep : ∀ m, ∀ᵐ ω ∂(P m), IsSignSeparated1D (fun p => X m p ω))
    (hmem4 : ∀ m p, MemLp (X m p) 4 (P m))
    {M₄ : ℝ} (hmom4 : ∀ m p, (∫ ω, X m p ω ^ 4 ∂(P m)) ≤ M₄)
    (hmean : ∀ m (c : Fin 2) (i : Fin ((![m, m] : Fin 2 → ℕ) c)),
      (∫ ω, X m ⟨c, i⟩ ω ∂(P m)) = μ c)
    (hvar : ∀ m (c : Fin 2) (i : Fin ((![m, m] : Fin 2 → ℕ) c)),
      variance (fun ω => X m ⟨c, i⟩ ω) (P m) = σ c ^ 2) :
    Tendsto (fun m : ℕ =>
      (∫ ω, kernelNc1 ![m, m] (relu1DKernel σ_w) (fun p => X m p ω) ∂(P m)) /
      (∫ ω, kernelNc1 ![m, m] linearDataKernel1D (fun p => X m p ω) ∂(P m)))
      atTop (𝓝 2) := by
  have hμ_diff : μ 0 ≠ μ 1 := by
    rw [hsym]; intro heq; exact hμ₁ (by linarith)
  have h := tendsto_integral_kernelNc1_relu1D_div_linearData_atTop P X hσ_w (Or.inr hμ₁) hμ_diff
    hσ_ne hindep hsep hmem4 hmom4 hmean hvar
  have hval : 1 - 2 * μ 0 * μ 1 / (μ 0 ^ 2 + μ 1 ^ 2) = 2 := by
    rw [hsym]
    have hsq : μ 1 ^ 2 ≠ 0 := pow_ne_zero 2 hμ₁
    field_simp [hsq]; ring
  rwa [hval] at h

/-! ### Non-Vacuity Witness on $d_0 = 1$, $C = 2$ -/

/-- Concrete non-vacuity witness on $d_0 = 1$, $C = 2$ combining deterministic `relativeNc1`
evaluations, leading-order ratio `2`, and the unbounded continuous shifted half-normal ensemble
where $\mathbb{E}[\mathcal{N}\mathcal{C}_1(\mathbf{H}_{GP})] /
\mathbb{E}[\mathcal{N}\mathcal{C}_1(\mathbf{X})] \to 2$. -/
theorem exists_relativeNc1_witness :
    ∃ (X : ((c : Fin 2) × Fin (![2, 2] c)) → EuclideanSpace ℝ (Fin 1))
      (P : (m : ℕ) → Measure (((c : Fin 2) × Fin ((![m, m] : Fin 2 → ℕ) c)) → ℝ)),
      (∀ m, IsProbabilityMeasure (P m)) ∧
      nc1Metric ![2, 2] X = 1 / 4 ∧
      relativeNc1 ![2, 2] X X (3 / 4) = 1 / 4 ∧
      relativeNc1 ![2, 2] X X 0 = 1 ∧
      dataLeadingNc1 ![2, 2] ![-2, 2] ![1 / 2, 1 / 2] = 1 / 16 ∧
      reluLeadingNc1 ![2, 2] ![-2, 2] ![1 / 2, 1 / 2] /
        dataLeadingNc1 ![2, 2] ![-2, 2] ![1 / 2, 1 / 2] = 2 ∧
      Tendsto (fun m : ℕ =>
        (∫ ω, kernelNc1 ![m, m] (relu1DKernel 2) (fun p => ω p) ∂(P m)) /
        (∫ ω, kernelNc1 ![m, m] linearDataKernel1D (fun p => ω p) ∂(P m)))
        atTop (𝓝 2) := by
  have hX_exists :
      ∀ (n : Fin 2 → ℕ), n = (fun _ => 2) →
        ∃ (X : ((c : Fin 2) × Fin (n c)) → EuclideanSpace ℝ (Fin 1)),
          nc1Metric n X = 1 / 4 ∧
          relativeNc1 n X X (3 / 4) = 1 / 4 ∧
          relativeNc1 n X X 0 = 1 := by
    intro n hn
    subst hn
    let X : ((c : Fin 2) × Fin 2) → EuclideanSpace ℝ (Fin 1) := fun p =>
      match p with
      | ⟨0, 0⟩ => embedFinOne (-3)
      | ⟨0, 1⟩ => embedFinOne (-1)
      | ⟨1, 0⟩ => embedFinOne 1
      | ⟨1, 1⟩ => embedFinOne 3
    have hN2 : totalSamples (fun _ : Fin 2 => 2) = 4 := by
      rw [totalSamples_succ, totalSamples_succ, totalSamples_zero]
    have hsum_vec (u : Fin 2 → EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
        (∑ j : Fin 2, u j).ofLp i = (u 0).ofLp i + (u 1).ofLp i := by
      rw [Fin.sum_univ_two]; rfl
    have hm0 : classMean (fun _ : Fin 2 => 2) X 0 = embedFinOne (-2) := by
      ext i
      simp only [classMean_def, Nat.cast_ofNat, PiLp.smul_apply, smul_eq_mul, hsum_vec]
      fin_cases i; norm_num [X]
    have hm1 : classMean (fun _ : Fin 2 => 2) X 1 = embedFinOne 2 := by
      ext i
      simp only [classMean_def, Nat.cast_ofNat, PiLp.smul_apply, smul_eq_mul, hsum_vec]
      fin_cases i; norm_num [X]
    have hgm : globalMean (fun _ : Fin 2 => 2) X = embedFinOne 0 := by
      ext i
      rw [globalMean_def, hN2, Fintype.sum_sigma, Fin.sum_univ_two]
      simp only [Nat.cast_ofNat, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hsum_vec]
      fin_cases i; norm_num [X]
    have h_norm_sq (u : EuclideanSpace ℝ (Fin 1)) : ⟪u, u⟫_ℝ = u 0 * u 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]; simp
    have hnc1 : nc1Metric (fun _ : Fin 2 => 2) X = 1 / 4 := by
      rw [nc1Metric_def]
      have hw : Matrix.trace (withinClassCov (fun _ : Fin 2 => 2) X) = 1 := by
        rw [withinClassCov_def, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum, hN2]
        simp_rw [trace_outerProd, h_norm_sq]
        rw [Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Nat.cast_ofNat, PiLp.sub_apply, hm0, hm1, embedFinOne_apply]
        norm_num [X]
      have hb : Matrix.trace (betweenClassCov (fun _ : Fin 2 => 2) X) = 4 := by
        rw [betweenClassCov_def, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
        simp_rw [trace_outerProd, h_norm_sq]
        rw [Fin.sum_univ_two]
        simp only [PiLp.sub_apply, hm0, hm1, hgm, embedFinOne_apply]
        norm_num
      rw [hw, hb]
    have hrel1 : relativeNc1 (fun _ : Fin 2 => 2) X X (3 / 4) = 1 / 4 := by
      rw [relativeNc1_def, hnc1]; norm_num
    have hrel0 : relativeNc1 (fun _ : Fin 2 => 2) X X 0 = 1 :=
      relativeNc1_self_zero (fun _ : Fin 2 => 2) X (by rw [hnc1]; norm_num)
    exact ⟨X, hnc1, hrel1, hrel0⟩
  obtain ⟨X, hnc1, hrel1, hrel0⟩ := hX_exists ![2, 2] (by ext c; fin_cases c <;> rfl)
  have hdata : dataLeadingNc1 ![2, 2] ![-2, 2] ![1 / 2, 1 / 2] = 1 / 16 := by
    rw [dataLeadingNc1_def, Fin.sum_univ_two, Fin.sum_univ_two, cast_totalSamples_balanced_asym]
    simp only [Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hratio :
      reluLeadingNc1 ![2, 2] ![-2, 2] ![1 / 2, 1 / 2] /
        dataLeadingNc1 ![2, 2] ![-2, 2] ![1 / 2, 1 / 2] = 2 :=
    cor_exp_rel_nc_nngp_1d_relu_symmetric (by norm_num : 0 < 2)
      (by simp) (by simp) (by simp)
  let a0 : ℝ := Real.sqrt (2 / Real.pi)
  have hvar_pos : 0 < 1 - 2 / Real.pi := by
    have hpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hlt : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr hpi
    linarith
  let s0 : ℝ := Real.sqrt (1 - 2 / Real.pi)
  have hs0_sq : s0 ^ 2 = 1 - 2 / Real.pi := Real.sq_sqrt hvar_pos.le
  let μ : Fin 2 → ℝ := ![-(2 + a0), 2 + a0]
  let σ : Fin 2 → ℝ := ![s0, s0]
  let P_coord : (m : ℕ) → ((c : Fin 2) × Fin ((![m, m] : Fin 2 → ℕ) c)) → Measure ℝ :=
    fun _ p => shiftedHalfNormalLaw p.1
  let P : (m : ℕ) → Measure (((c : Fin 2) × Fin ((![m, m] : Fin 2 → ℕ) c)) → ℝ) :=
    fun m => Measure.pi (P_coord m)
  have hindep (m : ℕ) : iIndepFun (fun p (ω : _ → ℝ) => ω p) (P m) :=
    iIndepFun_pi (μ := P_coord m) (X := fun _ => id) fun _ => aemeasurable_id
  have hsep (m : ℕ) : ∀ᵐ ω ∂(P m), IsSignSeparated1D (fun p => ω p) := by
    have hsupp0 : ∀ᵐ x ∂shiftedHalfNormalLaw 0, x < 0 := by
      simpa using (shiftedHalfNormalLaw_props 0).2.2.2.2
    have hsupp1 : ∀ᵐ x ∂shiftedHalfNormalLaw 1, 0 < x := by
      simpa using (shiftedHalfNormalLaw_props 1).2.2.2.2
    have hboth : ∀ᵐ ω ∂(P m), (∀ i, ω ⟨0, i⟩ < 0) ∧ (∀ j, 0 < ω ⟨1, j⟩) := by
      rw [eventually_and, ae_all_iff, ae_all_iff]
      exact ⟨fun i => (measurePreserving_eval (P_coord m) ⟨0, i⟩).quasiMeasurePreserving.ae hsupp0,
        fun j => (measurePreserving_eval (P_coord m) ⟨1, j⟩).quasiMeasurePreserving.ae hsupp1⟩
    exact hboth.mono fun _ hω => hω
  have hmem4 (m : ℕ) (p : (c : Fin 2) × Fin ((![m, m] : Fin 2 → ℕ) c)) :
      MemLp (fun ω : _ → ℝ => ω p) 4 (P m) :=
    (shiftedHalfNormalLaw_props p.1).1.comp_measurePreserving (measurePreserving_eval (P_coord m) p)
  have hmom4 (m : ℕ) (p : (c : Fin 2) × Fin ((![m, m] : Fin 2 → ℕ) c)) :
      (∫ ω, ω p ^ 4 ∂(P m)) ≤ 152 := by
    have hmp := measurePreserving_eval (P_coord m) p
    calc (∫ ω, ω p ^ 4 ∂(P m)) = ∫ x : ℝ, x ^ 4 ∂((P m).map (fun ω => ω p)) :=
          (integral_map hmp.aemeasurable (measurable_id.pow_const 4).aestronglyMeasurable).symm
      _ = ∫ x : ℝ, x ^ 4 ∂(P_coord m p) := by rw [hmp.map_eq]
      _ ≤ 152 := (shiftedHalfNormalLaw_props p.1).2.1
  have hmean (m : ℕ) (c : Fin 2) (i : Fin ((![m, m] : Fin 2 → ℕ) c)) :
      (∫ ω, ω ⟨c, i⟩ ∂(P m)) = μ c := by
    have hmp := measurePreserving_eval (P_coord m) ⟨c, i⟩
    calc (∫ ω, ω ⟨c, i⟩ ∂(P m)) = ∫ x, id x ∂((P m).map (fun ω => ω ⟨c, i⟩)) :=
          (integral_map hmp.aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ x, id x ∂(P_coord m ⟨c, i⟩) := by rw [hmp.map_eq]
      _ = μ c := by
          change (∫ x : ℝ, x ∂shiftedHalfNormalLaw c) = μ c
          rw [(shiftedHalfNormalLaw_props c).2.2.1]
          fin_cases c <;> simp [μ, a0]
  have hvar (m : ℕ) (c : Fin 2) (i : Fin ((![m, m] : Fin 2 → ℕ) c)) :
      variance (fun ω => ω ⟨c, i⟩) (P m) = σ c ^ 2 := by
    have hmp := measurePreserving_eval (P_coord m) ⟨c, i⟩
    change variance (fun ω => id (ω ⟨c, i⟩)) (P m) = σ c ^ 2
    rw [hmp.variance_fun_comp aemeasurable_id]
    change variance (id : ℝ → ℝ) (shiftedHalfNormalLaw c) = σ c ^ 2
    rw [(shiftedHalfNormalLaw_props c).2.2.2.1]
    fin_cases c <;> exact hs0_sq.symm
  have ht_ratio := tendsto_integral_kernelNc1_relu1D_div_linearData_symmetric_atTop P
    (fun _ p ω => ω p) (σ_w := 2) (by norm_num) (by simp [μ])
    (by change (2 + a0 : ℝ) ≠ 0; linarith [Real.sqrt_nonneg (2 / Real.pi)])
    (Or.inl (by change s0 ≠ 0; exact (Real.sqrt_pos.mpr hvar_pos).ne'))
    hindep hsep hmem4 (M₄ := 152) hmom4 hmean hvar
  exact ⟨X, P, fun m => inferInstance, hnc1, hrel1, hrel0, hdata, hratio, ht_ratio⟩

end Papers.arxiv_2406_02105
