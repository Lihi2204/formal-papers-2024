module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Unique Subedi, Ambuj Tewari, "Controlling
   Statistical, Discretization, and Truncation Errors in Learning Fourier Linear Operators",
   arXiv:2408.09004 (v2), https://arxiv.org/abs/2408.09004v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09004.TechnicalLemmas

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Truncation and Discretization Error Bounds

This module formalizes Appendix D.1 (`main.tex:884-906`) and Appendix D.2
(`\label{sec:discretization_proof}`, `main.tex:920-1008`) of `arXiv:2408.09004v2`: the truncation
risk gap `truncGap` with its $(2\pi(K + 1))^{-2s}$ and $K^{-2s}$ bounds, the empirical-to-discrete
risk deviation `discSup` with exact high-mode cancellation and Borel measurability, the low-mode
$\ell^2$ DFT aliasing bound, and the pointwise and expected discretization error bounds.

## Main declarations

* `Papers.arxiv_2408_09004.truncGap`, `Papers.arxiv_2408_09004.truncGap_def`,
  `Papers.arxiv_2408_09004.truncation_error_sharp_le`,
  `Papers.arxiv_2408_09004.truncation_error_le`,
  `Papers.arxiv_2408_09004.sInf_popRisk_truncated_sub_le_truncGap`.
* `Papers.arxiv_2408_09004.discSup`, `Papers.arxiv_2408_09004.discSup_def`,
  `Papers.arxiv_2408_09004.discEmpRisk_sub_empRisk_truncatedFourierOp`,
  `Papers.arxiv_2408_09004.measurable_discSup`.
* `Papers.arxiv_2408_09004.sum_dft_sub_fourierCoeff_sq_le`,
  `Papers.arxiv_2408_09004.discSup_le_of_ball`, `Papers.arxiv_2408_09004.integrable_discSup`,
  `Papers.arxiv_2408_09004.discretization_error_sharp_le`,
  `Papers.arxiv_2408_09004.discretization_error_le`.

## Source correspondence

* `main.tex` (`arXiv:2408.09004v2`), Appendix D.1
  (`main.tex:884-906`) and Appendix D.2 (`\label{sec:discretization_proof}`, `main.tex:920-1008`).

## Formalization Notes

In `arXiv:2408.09004v2`, Appendix D.2 (`main.tex:972-1007`), retaining the $(2\pi)^{2s}$ factor
from the Sobolev norm (`tsum_two_pi_maxNorm_mul_fourier_sq_le`) together with the repaired lattice
sum bound $\pi^2 (3^d - 1) / 6$ (`lemma7_lattice_sum_repaired`) and applying Minkowski's inequality
on `modesLe d K` to separate $v_i$ and $w_i$ yields the discretization bound directly for all $d$
(including $d = 1$, where the intermediate comparison $\pi \sqrt{3^{d - 2}} \le \sqrt{\pi^d}$ in
`main.tex:1007` reverses because $\pi > 3$), so the Theorem 1 bound holds verbatim as stated.
-/

public section
noncomputable section
namespace Papers.arxiv_2408_09004

open Complex Filter MeasureTheory Set Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace Real

/-! ### 1. Quadratic Complex Residual and Finite Minkowski Helpers -/

private theorem abs_norm_sub_sq_sub_norm_sq_le (a b : ℂ) :
    |‖a - b‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a‖ ^ 2 + 2 * ‖a‖ * ‖b‖ := by
  have hsub := @norm_sub_sq ℂ _ _ _ _ a b; rw [RCLike.re_eq_complex_re] at hsub
  obtain ⟨hlo, hhi⟩ := abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm a b))
  exact abs_le.2 ⟨by linarith [sq_nonneg ‖a‖], by linarith [sq_nonneg ‖a‖]⟩

private theorem abs_norm_add_sq_sub_norm_sq_le (z δ : ℂ) :
    |‖z + δ‖ ^ 2 - ‖z‖ ^ 2| ≤ 2 * ‖z‖ * ‖δ‖ + ‖δ‖ ^ 2 := by
  have h := abs_norm_sub_sq_sub_norm_sq_le (-δ) z
  have hnorm : ‖-δ - z‖ = ‖z + δ‖ := by rw [← norm_neg]; congr 1; ring
  rw [hnorm, norm_neg] at h; linarith

private theorem sqrt_sum_sq_le_add {ι : Type*} (M : Finset ι) (u v w : ι → ℝ)
    (hw_nn : ∀ m ∈ M, 0 ≤ w m) (hw_le : ∀ m ∈ M, w m ≤ u m + v m) :
    Real.sqrt (∑ m ∈ M, w m ^ 2) ≤
      Real.sqrt (∑ m ∈ M, u m ^ 2) + Real.sqrt (∑ m ∈ M, v m ^ 2) := by
  set U : ℝ := Real.sqrt (∑ m ∈ M, u m ^ 2); set V : ℝ := Real.sqrt (∑ m ∈ M, v m ^ 2)
  have hU_sq : U ^ 2 = ∑ m ∈ M, u m ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hV_sq : V ^ 2 = ∑ m ∈ M, v m ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcs : ∑ m ∈ M, u m * v m ≤ U * V :=
    (abs_le_of_sq_le_sq' (by rw [mul_pow, hU_sq, hV_sq]; exact Finset.sum_mul_sq_le_sq_mul_sq M u v)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
  have h1 : ∑ m ∈ M, w m ^ 2 ≤ ∑ m ∈ M, (u m + v m) ^ 2 :=
    Finset.sum_le_sum fun m hm ↦ pow_le_pow_left₀ (hw_nn m hm) (hw_le m hm) 2
  have h2 : ∑ m ∈ M, (u m + v m) ^ 2 =
      (∑ m ∈ M, u m ^ 2) + 2 * (∑ m ∈ M, u m * v m) + ∑ m ∈ M, v m ^ 2 := by
    rw [Finset.sum_congr rfl fun m _ ↦ show (u m + v m) ^ 2 =
      (u m ^ 2 + 2 * (u m * v m)) + v m ^ 2 by ring,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), by linarith⟩

private theorem sqrt_sum_lam_sub_sq_le {d K : ℕ} {C : ℝ} (hC : 0 ≤ C) {lam : (Fin d → ℤ) → ℂ}
    (hlam : ∀ m ∈ modesLe d K, ‖lam m‖ ≤ C) (a b : (Fin d → ℤ) → ℂ) :
    Real.sqrt (∑ m ∈ modesLe d K, ‖lam m * a m - b m‖ ^ 2) ≤
      C * Real.sqrt (∑ m ∈ modesLe d K, ‖a m‖ ^ 2) +
        Real.sqrt (∑ m ∈ modesLe d K, ‖b m‖ ^ 2) := by
  have h := sqrt_sum_sq_le_add (modesLe d K) (fun m ↦ C * ‖a m‖) (fun m ↦ ‖b m‖)
    (fun m ↦ ‖lam m * a m - b m‖) (fun _ _ ↦ norm_nonneg _) fun m hm ↦
      (norm_sub_le _ _).trans <| norm_mul (lam m) (a m) ▸
        add_le_add (mul_le_mul_of_nonneg_right (hlam m hm) (norm_nonneg _)) le_rfl
  simpa only [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC] using h

private theorem continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 2. Appendix D.1: Truncation Error Bound (`main.tex:884-906`) -/

/-- Worst-case truncation risk gap
$\sup_{T \in \mathcal{T}} \inf_{T_K \in \mathcal{T}_K} |r(T) - r(T_K)|$ (`main.tex:884`). -/
def truncGap (d s K : ℕ) (C : ℝ) (μ : Measure (SobolevTorus d s × SobolevTorus d s)) : ℝ :=
  sSup ((fun T : FourierOp d ↦
    sInf ((fun TK : FourierOp d ↦ |popRisk μ T - popRisk μ TK|) ''
      truncatedFourierOpClass d K C)) '' fourierOpClass d C)

theorem truncGap_def (d s K : ℕ) (C : ℝ) (μ : Measure (SobolevTorus d s × SobolevTorus d s)) :
    truncGap d s K C μ = sSup ((fun T : FourierOp d ↦
      sInf ((fun TK : FourierOp d ↦ |popRisk μ T - popRisk μ TK|) ''
        truncatedFourierOpClass d K C)) '' fourierOpClass d C) := by rfl

theorem truncGap_nonneg (d s K : ℕ) (C : ℝ) (μ : Measure (SobolevTorus d s × SobolevTorus d s)) :
    0 ≤ truncGap d s K C μ := by
  refine Real.sSup_nonneg ?_; rintro _ ⟨_, -, rfl⟩
  refine Real.sInf_nonneg ?_; rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _

/-- Integrability of $p \mapsto \|T p.1 - p.2\|_{L^2}^2$ under an a.e. bounded Sobolev measure. -/
theorem integrable_norm_fourierOp_sub_sq {d s : ℕ} {B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) (T : FourierOp d) :
    Integrable (fun p : SobolevTorus d s × SobolevTorus d s ↦
      ‖T p.1.toL2 - realToComplexL2 p.2.toL2‖ ^ 2) μ := by
  have h1 : Continuous (fun p : SobolevTorus d s × SobolevTorus d s ↦ T p.1.toL2) :=
    (show (fun p : SobolevTorus d s × SobolevTorus d s ↦ T p.1.toL2) =
      ⇑(T.comp SobolevTorus.toL2CLM) ∘ Prod.fst from funext fun _ ↦ by simp) ▸
      (T.comp SobolevTorus.toL2CLM).continuous.comp continuous_fst
  have h2 : Continuous (fun p : SobolevTorus d s × SobolevTorus d s ↦ realToComplexL2 p.2.toL2) :=
    (show (fun p : SobolevTorus d s × SobolevTorus d s ↦ realToComplexL2 p.2.toL2) =
      ⇑(realToComplexCLM.comp SobolevTorus.toL2CLM) ∘ Prod.snd from funext fun _ ↦ by simp) ▸
      (realToComplexCLM.comp SobolevTorus.toL2CLM).continuous.comp continuous_snd
  refine Integrable.of_bound ((continuous_norm.pow 2).comp (h1.sub h2)).aestronglyMeasurable
    (((‖T‖ + 1) * B) ^ 2) ?_
  filter_upwards [hμ] with p ⟨hp1, hp2⟩; rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
  have hT1 := (T.le_opNorm p.1.toL2).trans
    (mul_le_mul_of_nonneg_left (p.1.norm_toL2_le.trans hp1) (norm_nonneg T))
  linarith [realToComplexL2.norm_map p.2.toL2 ▸ p.2.norm_toL2_le.trans hp2]

private theorem sqrt_tsum_notMem_modesLe_le {d s K : ℕ} {u : SobolevTorus d s} {B : ℝ}
    (hB : 0 ≤ B) (hu : ‖u‖ ≤ B) :
    Summable (fun m : Fin d → ℤ ↦
        if m ∈ modesLe d K then (0 : ℝ) else ‖realFourierCoeff u.toL2 m‖ ^ 2) ∧
      Real.sqrt (∑' m : Fin d → ℤ,
          if m ∈ modesLe d K then (0 : ℝ) else ‖realFourierCoeff u.toL2 m‖ ^ 2) ≤
        B / (2 * Real.pi * ((K : ℝ) + 1)) ^ s := by
  let g : (Fin d → ℤ) → ℝ := fun m ↦
    if m ∈ modesLe d K then 0 else ‖realFourierCoeff u.toL2 m‖ ^ 2
  have hg_sum : Summable g :=
    Summable.of_nonneg_of_le (fun m ↦ by dsimp [g]; split_ifs <;> positivity)
      (fun m ↦ by dsimp [g]; split_ifs <;> [exact sq_nonneg _; exact le_rfl])
      (hasSum_norm_sq_realFourierCoeff u.toL2).summable
  have hbase_pos : (0 : ℝ) < 2 * Real.pi * ((K : ℝ) + 1) :=
    mul_pos (mul_pos zero_lt_two Real.pi_pos) (by positivity)
  refine ⟨hg_sum, Real.sqrt_le_iff.2 ⟨div_nonneg hB (pow_nonneg hbase_pos.le s), ?_⟩⟩
  rw [div_pow, ← pow_mul, mul_comm s 2, le_div_iff₀ (pow_pos hbase_pos (2 * s)), ← tsum_mul_right]
  refine ((hg_sum.mul_right _).tsum_le_tsum (fun m ↦ ?_)
    (summable_two_pi_maxNorm_mul_fourier_sq u)).trans (tsum_two_pi_maxNorm_mul_fourier_sq_le hu)
  dsimp [g]; split_ifs with hm
  · rw [zero_mul]; exact mul_nonneg (pow_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le)
      (Nat.cast_nonneg _)) _) (sq_nonneg _)
  · rw [mul_comm]
    have hm_gt : (K : ℝ) + 1 ≤ (maxNormInt m : ℝ) :=
      by exact_mod_cast (show K + 1 ≤ maxNormInt m by rw [mem_modesLe_iff] at hm; omega)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbase_pos.le
      (mul_le_mul_of_nonneg_left hm_gt (mul_nonneg zero_le_two Real.pi_pos.le)) (2 * s))
      (sq_nonneg _)

private theorem truncGap_term_le {d s K : ℕ} {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ]
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B)
    {T : FourierOp d} (hT : T ∈ fourierOpClass d C) :
    sInf ((fun TK : FourierOp d ↦ |popRisk μ T - popRisk μ TK|) ''
      truncatedFourierOpClass d K C) ≤
        B ^ 2 * C * (C + 2) / (2 * Real.pi * ((K : ℝ) + 1)) ^ (2 * s) := by
  obtain ⟨lam, hlam, hbound, rfl⟩ := mem_fourierOpClass_iff.1 hT
  set T₀ : FourierOp d := fourierLinearOp lam hlam
  set TK : FourierOp d := truncatedFourierOp K lam
  set R : ℝ := (2 * Real.pi * ((K : ℝ) + 1)) ^ s
  have hbdd : BddBelow ((fun U : FourierOp d ↦ |popRisk μ T₀ - popRisk μ U|) ''
      truncatedFourierOpClass d K C) := ⟨0, by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _⟩
  refine (csInf_le hbdd ⟨TK, mem_truncatedFourierOpClass_iff.2
    ⟨lam, fun m _ ↦ hbound m, rfl⟩, rfl⟩).trans ?_
  have hint_T := integrable_norm_fourierOp_sub_sq hμ T₀
  have hint_TK := integrable_norm_fourierOp_sub_sq hμ TK
  dsimp only; rw [popRisk_def, popRisk_def, ← integral_sub hint_T hint_TK, ← Real.norm_eq_abs]
  have hp_ae : ∀ᵐ p ∂μ, ‖‖T₀ p.1.toL2 - realToComplexL2 p.2.toL2‖ ^ 2 -
      ‖TK p.1.toL2 - realToComplexL2 p.2.toL2‖ ^ 2‖ ≤
        B ^ 2 * C * (C + 2) / (2 * Real.pi * ((K : ℝ) + 1)) ^ (2 * s) := by
    filter_upwards [hμ] with p ⟨hv, hw⟩
    obtain ⟨hgv_sum, hgv_rt⟩ := sqrt_tsum_notMem_modesLe_le (K := K) hB hv
    obtain ⟨hgw_sum, hgw_rt⟩ := sqrt_tsum_notMem_modesLe_le (K := K) hB hw
    have hgv_le : (∑' m, if m ∈ modesLe d K then 0 else ‖realFourierCoeff p.1.toL2 m‖ ^ 2) ≤
        (B / R) ^ 2 :=
      (Real.sq_sqrt (tsum_nonneg fun m ↦ by split_ifs <;> positivity)).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hgv_rt 2)
    have hgw_le : (∑' m, if m ∈ modesLe d K then 0 else ‖realFourierCoeff p.2.toL2 m‖ ^ 2) ≤
        (B / R) ^ 2 :=
      (Real.sq_sqrt (tsum_nonneg fun m ↦ by split_ifs <;> positivity)).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hgw_rt 2)
    have hT_hs := hasSum_fourierLinearOp_sub_sq lam hlam p.1.toL2 p.2.toL2
    have hTK_hs : HasSum (fun m : Fin d → ℤ ↦
        ‖(if m ∈ modesLe d K then lam m else 0) * realFourierCoeff p.1.toL2 m -
          realFourierCoeff p.2.toL2 m‖ ^ 2) (‖TK p.1.toL2 - realToComplexL2 p.2.toL2‖ ^ 2) := by
      dsimp only [TK]; rw [truncatedFourierOp_eq_fourierLinearOp]
      exact hasSum_fourierLinearOp_sub_sq _ _ p.1.toL2 p.2.toL2
    have hmaj := (hgv_sum.mul_left (C ^ 2 + C)).add (hgw_sum.mul_left C)
    refine ((hT_hs.sub hTK_hs).norm_le_of_bounded hmaj.hasSum fun m ↦ ?_).trans ?_
    · by_cases hm : m ∈ modesLe d K
      · simp [hm]
      · simp only [hm, ↓reduceIte, zero_mul, zero_sub, norm_neg, Real.norm_eq_abs]
        have h1 := abs_norm_sub_sq_sub_norm_sq_le
          (lam m * realFourierCoeff p.1.toL2 m) (realFourierCoeff p.2.toL2 m)
        rw [norm_mul] at h1
        have hlm := mul_le_mul_of_nonneg_right (hbound m)
          (norm_nonneg (realFourierCoeff p.1.toL2 m))
        have hsq := (pow_le_pow_left₀ (by positivity) hlm 2).trans_eq
          (show (C * ‖realFourierCoeff p.1.toL2 m‖) ^ 2 =
            C ^ 2 * ‖realFourierCoeff p.1.toL2 m‖ ^ 2 by ring)
        have hs1 : 2 * (‖lam m‖ * ‖realFourierCoeff p.1.toL2 m‖) *
            ‖realFourierCoeff p.2.toL2 m‖ ≤
            C * (2 * ‖realFourierCoeff p.1.toL2 m‖ * ‖realFourierCoeff p.2.toL2 m‖) := by
          nlinarith [norm_nonneg (realFourierCoeff p.2.toL2 m)]
        have hs2 : 2 * ‖realFourierCoeff p.1.toL2 m‖ * ‖realFourierCoeff p.2.toL2 m‖ ≤
            ‖realFourierCoeff p.1.toL2 m‖ ^ 2 + ‖realFourierCoeff p.2.toL2 m‖ ^ 2 := by
          nlinarith [sq_nonneg (‖realFourierCoeff p.1.toL2 m‖ - ‖realFourierCoeff p.2.toL2 m‖)]
        linarith [hs1.trans (mul_le_mul_of_nonneg_left hs2 hC)]
    · rw [(hgv_sum.mul_left (C ^ 2 + C)).tsum_add (hgw_sum.mul_left C),
        tsum_mul_left, tsum_mul_left]
      refine (add_le_add (mul_le_mul_of_nonneg_left hgv_le (by positivity))
        (mul_le_mul_of_nonneg_left hgw_le hC)).trans_eq ?_
      dsimp only [R]; rw [div_pow, ← pow_mul, mul_comm s 2]; ring
  exact ((norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hint_T.sub hint_TK).norm (integrable_const _) hp_ae)).trans_eq
    (by simp [Measure.real])

/-- **Sharp Truncation Error Bound**: for every $K \in \mathbb{N}$ (including $K = 0$),
$\sup_{T \in \mathcal{T}} \inf_{T_K \in \mathcal{T}_K} |r(T) - r(T_K)| \le
\frac{B^2 C (C + 2)}{(2\pi (K + 1))^{2s}}$. -/
theorem truncation_error_sharp_le {d s K : ℕ} {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ]
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) :
    truncGap d s K C μ ≤ B ^ 2 * C * (C + 2) / (2 * Real.pi * ((K : ℝ) + 1)) ^ (2 * s) := by
  rw [truncGap_def]; refine csSup_le ⟨_, ⟨0, zero_mem_fourierOpClass hC, rfl⟩⟩ ?_
  rintro _ ⟨T, hT, rfl⟩; exact truncGap_term_le hC hB hμ hT

/-- **Truncation Error Bounds (`main.tex:905`)**: when $K > 0$,
$\sup_{T \in \mathcal{T}} \inf_{T_K \in \mathcal{T}_K} |r(T) - r(T_K)| \le
\frac{B^2 C (C + 2)}{K^{2s}} \le \frac{B^2 (C + 1)^2}{K^{2s}}$. -/
theorem truncation_error_le {d s K : ℕ} {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ]
    (hK : 0 < K) (hC : 0 ≤ C) (hB : 0 ≤ B) (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) :
    truncGap d s K C μ ≤ B ^ 2 * C * (C + 2) / (K : ℝ) ^ (2 * s) ∧
      truncGap d s K C μ ≤ B ^ 2 * (C + 1) ^ 2 / (K : ℝ) ^ (2 * s) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  have h1 : truncGap d s K C μ ≤ B ^ 2 * C * (C + 2) / (K : ℝ) ^ (2 * s) :=
    (truncation_error_sharp_le hC hB hμ).trans <|
      div_le_div_of_nonneg_left (by positivity) (pow_pos hK_pos (2 * s))
        (pow_le_pow_left₀ hK_pos.le (by nlinarith [Real.pi_gt_three]) (2 * s))
  exact ⟨h1, h1.trans (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg B]) (by positivity))⟩

/-- Excess truncation infimum gap (`main.tex:855`):
$\inf_{T \in \mathcal{T}_K} r(T) - \inf_{T \in \mathcal{T}} r(T) \le \mathrm{truncGap}$. -/
theorem sInf_popRisk_truncated_sub_le_truncGap {d s K : ℕ} {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ]
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) :
    sInf (popRisk μ '' truncatedFourierOpClass d K C) -
        sInf (popRisk μ '' fourierOpClass d C) ≤ truncGap d s K C μ := by
  have hbdd : BddAbove ((fun T : FourierOp d ↦
      sInf ((fun TK : FourierOp d ↦ |popRisk μ T - popRisk μ TK|) ''
        truncatedFourierOpClass d K C)) '' fourierOpClass d C) :=
    ⟨_, by rintro _ ⟨T, hT, rfl⟩; exact truncGap_term_le hC hB hμ hT⟩
  suffices sInf (popRisk μ '' truncatedFourierOpClass d K C) - truncGap d s K C μ ≤
      sInf (popRisk μ '' fourierOpClass d C) by linarith
  refine le_csInf ⟨_, ⟨0, zero_mem_fourierOpClass hC, rfl⟩⟩ ?_; rintro _ ⟨T, hT, rfl⟩
  have hT_le : sInf ((fun TK : FourierOp d ↦ |popRisk μ T - popRisk μ TK|) ''
      truncatedFourierOpClass d K C) ≤ truncGap d s K C μ := le_csSup hbdd ⟨T, hT, rfl⟩
  suffices sInf (popRisk μ '' truncatedFourierOpClass d K C) - popRisk μ T ≤
      sInf ((fun TK : FourierOp d ↦ |popRisk μ T - popRisk μ TK|) ''
        truncatedFourierOpClass d K C) by linarith
  refine le_csInf ⟨_, ⟨0, zero_mem_truncatedFourierOpClass hC, rfl⟩⟩ ?_; rintro _ ⟨TK, hTK, rfl⟩
  linarith [csInf_le (bddBelow_image_popRisk μ _) ⟨TK, hTK, rfl⟩,
    le_abs_self (popRisk μ TK - popRisk μ T), abs_sub_comm (popRisk μ T) (popRisk μ TK)]

/-! ### 3. Appendix D.2: Exact Mode Cancellation and Measurability of `discSup` -/

/-- Uniform empirical-to-discretized risk deviation
$\sup_{T \in \mathcal{T}_K} |\widehat{r}(T) - \widehat{r}_N(T)|$ (`main.tex:920`). -/
def discSup (d s n K N : ℕ) (C : ℝ) (S : Fin n → SobolevTorus d s × SobolevTorus d s) : ℝ :=
  sSup ((fun T : FourierOp d ↦ |empRisk S T - discEmpRisk K N S T|) ''
    truncatedFourierOpClass d K C)

theorem discSup_def (d s n K N : ℕ) (C : ℝ)
    (S : Fin n → SobolevTorus d s × SobolevTorus d s) :
    discSup d s n K N C S = sSup ((fun T : FourierOp d ↦ |empRisk S T - discEmpRisk K N S T|) ''
      truncatedFourierOpClass d K C) := by rfl

theorem discSup_nonneg (d s n K N : ℕ) (C : ℝ)
    (S : Fin n → SobolevTorus d s × SobolevTorus d s) : 0 ≤ discSup d s n K N C S :=
  Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _

/-- Exact low/high-frequency decomposition of $\widehat{r}(T_K)$ (`main.tex:924`). -/
theorem empRisk_truncatedFourierOp_eq {d s n : ℕ} (K : ℕ)
    (S : Fin n → SobolevTorus d s × SobolevTorus d s) (lam : (Fin d → ℤ) → ℂ) :
    empRisk S (truncatedFourierOp K lam) =
      (n : ℝ)⁻¹ * (∑ i : Fin n, ∑ m ∈ modesLe d K,
        ‖lam m * realFourierCoeff (S i).1.toL2 m - realFourierCoeff (S i).2.toL2 m‖ ^ 2) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑' m : Fin d → ℤ,
        if m ∈ modesLe d K then 0 else ‖realFourierCoeff (S i).2.toL2 m‖ ^ 2 := by
  rw [empRisk_def, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [truncatedFourierOp_eq_fourierLinearOp]
  let fLow : (Fin d → ℤ) → ℝ := fun m ↦ if m ∈ modesLe d K then
    ‖lam m * realFourierCoeff (S i).1.toL2 m - realFourierCoeff (S i).2.toL2 m‖ ^ 2 else 0
  have h0 : HasSum fLow (∑ m ∈ modesLe d K, fLow m) :=
    hasSum_sum_of_ne_finset_zero fun m hm ↦ by simp only [fLow, hm, ↓reduceIte]
  have hsum : (∑ m ∈ modesLe d K, fLow m) = ∑ m ∈ modesLe d K,
      ‖lam m * realFourierCoeff (S i).1.toL2 m - realFourierCoeff (S i).2.toL2 m‖ ^ 2 :=
    Finset.sum_congr rfl fun m hm ↦ by simp only [fLow, hm, ↓reduceIte]
  have hlow := hsum ▸ h0
  have hhigh : Summable (fun m : Fin d → ℤ ↦
      if m ∈ modesLe d K then (0 : ℝ) else ‖realFourierCoeff (S i).2.toL2 m‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity)
      (fun m ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
      (hasSum_norm_sq_realFourierCoeff (S i).2.toL2).summable
  refine (hasSum_fourierLinearOp_sub_sq _ _ (S i).1.toL2 (S i).2.toL2).unique
    ((hlow.add hhigh.hasSum).congr_fun fun m ↦ ?_)
  by_cases hm : m ∈ modesLe d K <;> simp only [fLow, hm, ↓reduceIte, zero_add, add_zero, zero_mul,
    zero_sub, norm_neg]

/-- Exact cancellation of high-frequency `w_i` tails between $\widehat{r}_N(T_K)$ and
$\widehat{r}(T_K)$ (`main.tex:926`). -/
theorem discEmpRisk_sub_empRisk_truncatedFourierOp {d s n : ℕ} (K N : ℕ)
    (S : Fin n → SobolevTorus d s × SobolevTorus d s) (lam : (Fin d → ℤ) → ℂ) :
    discEmpRisk K N S (truncatedFourierOp K lam) - empRisk S (truncatedFourierOp K lam) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ m ∈ modesLe d K,
        (‖lam m * gridDFT (gridValues N (S i).1.eval) (-m) -
            gridDFT (gridValues N (S i).2.eval) (-m)‖ ^ 2 -
          ‖lam m * realFourierCoeff (S i).1.toL2 m -
            realFourierCoeff (S i).2.toL2 m‖ ^ 2) := by
  rw [discEmpRisk_def, empRisk_truncatedFourierOp_eq, add_sub_add_right_eq_sub,
    dftEmpiricalObjective_def, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m hm ↦ by simp [opModeCoeff_truncatedFourierOp, hm]

/-- The image set defining `discSup` is bounded above for every sample `S`. -/
theorem bddAbove_discSup_image {d s n K N : ℕ} (C : ℝ)
    (S : Fin n → SobolevTorus d s × SobolevTorus d s) :
    BddAbove ((fun T : FourierOp d ↦ |empRisk S T - discEmpRisk K N S T|) ''
      truncatedFourierOpClass d K C) := by
  set C₀ : ℝ := max C 0
  refine ⟨(n : ℝ)⁻¹ * ∑ i : Fin n, ∑ m ∈ modesLe d K,
    ((C₀ * ‖gridDFT (gridValues N (S i).1.eval) (-m)‖ +
        ‖gridDFT (gridValues N (S i).2.eval) (-m)‖) ^ 2 +
      (C₀ * ‖realFourierCoeff (S i).1.toL2 m‖ + ‖realFourierCoeff (S i).2.toL2 m‖) ^ 2), ?_⟩
  rintro _ ⟨T, hT, rfl⟩; obtain ⟨lam, hlam, rfl⟩ := mem_truncatedFourierOpClass_iff.1 hT; dsimp only
  rw [abs_sub_comm, discEmpRisk_sub_empRisk_truncatedFourierOp, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun m hm ↦ ?_))) (inv_nonneg.2 (Nat.cast_nonneg n))
  have hsq_le (a b : ℂ) : ‖lam m * a - b‖ ^ 2 ≤ (C₀ * ‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans <| norm_mul (lam m) a ▸
      add_le_add (mul_le_mul_of_nonneg_right ((hlam m hm).trans (le_max_left C 0))
        (norm_nonneg _)) le_rfl) 2
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
  exact add_le_add (hsq_le _ _) (hsq_le _ _)

/-- Pointwise bound $|\widehat{r}(T) - \widehat{r}_N(T)| \le \mathrm{discSup}$ on
$T \in \mathcal{T}_K$. -/
theorem le_discSup_of_mem {d s n K N : ℕ} {C : ℝ}
    (S : Fin n → SobolevTorus d s × SobolevTorus d s) {T : FourierOp d}
    (hT : T ∈ truncatedFourierOpClass d K C) :
    |empRisk S T - discEmpRisk K N S T| ≤ discSup d s n K N C S :=
  le_csSup (bddAbove_discSup_image C S) ⟨T, hT, rfl⟩

/-- Borel measurability of `discSup d s n K N C` on sample space when `d / 2 < s` and `0 ≤ C`. -/
theorem measurable_discSup {d s n K N : ℕ} (hs : (d : ℝ) / 2 < (s : ℝ)) {C : ℝ} (hC : 0 ≤ C) :
    Measurable (discSup d s n K N C) := by
  let Ω := Fin n → SobolevTorus d s × SobolevTorus d s
  let Λ := {lam : (Fin d → ℤ) → ℂ // ∀ m ∈ modesLe d K, ‖lam m‖ ≤ C}
  have hcont_u {g : Ω → SobolevTorus d s} (hg : Continuous g) (m : Fin d → ℤ) :
      Continuous (fun S : Ω ↦ gridDFT (gridValues N (g S).eval) (-m)) ∧
        Continuous (fun S : Ω ↦ realFourierCoeff (g S).toL2 m) :=
    ⟨(continuous_gridDFT (-m)).comp ((continuous_gridValues_eval hs N).comp hg),
      (show (fun S : Ω ↦ realFourierCoeff (g S).toL2 m) =
        ⇑((realFourierCoeffCLM m).comp SobolevTorus.toL2CLM) ∘ g from funext fun _ ↦ by simp) ▸
        ((realFourierCoeffCLM m).comp SobolevTorus.toL2CLM).continuous.comp hg⟩
  have hcont_lam (lam : Λ) : Continuous (fun S : Ω ↦
      |empRisk S (truncatedFourierOp K lam.1) -
        discEmpRisk K N S (truncatedFourierOp K lam.1)|) := by
    rw [show (fun S : Ω ↦ |empRisk S (truncatedFourierOp K lam.1) -
          discEmpRisk K N S (truncatedFourierOp K lam.1)|) =
        fun S : Ω ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, ∑ m ∈ modesLe d K,
          (‖lam.1 m * gridDFT (gridValues N (S i).1.eval) (-m) -
              gridDFT (gridValues N (S i).2.eval) (-m)‖ ^ 2 -
            ‖lam.1 m * realFourierCoeff (S i).1.toL2 m -
              realFourierCoeff (S i).2.toL2 m‖ ^ 2)| from
      funext fun S ↦ by rw [abs_sub_comm, discEmpRisk_sub_empRisk_truncatedFourierOp]]
    refine continuous_abs.comp (continuous_const.mul (continuous_sum_finset Finset.univ _
      fun i _ ↦ continuous_sum_finset (modesLe d K) _ fun m _ ↦ ?_))
    obtain ⟨hd1, hc1⟩ := hcont_u (continuous_fst.comp (continuous_apply i)) m
    obtain ⟨hd2, hc2⟩ := hcont_u (continuous_snd.comp (continuous_apply i)) m
    exact ((continuous_norm.pow 2).comp ((continuous_const.mul hd1).sub hd2)).sub
      ((continuous_norm.pow 2).comp ((continuous_const.mul hc1).sub hc2))
  refine measurable_of_Iic fun a ↦ ?_
  have hpre : discSup d s n K N C ⁻¹' Set.Iic a =
      ⋂ lam : Λ, {S : Ω | |empRisk S (truncatedFourierOp K lam.1) -
        discEmpRisk K N S (truncatedFourierOp K lam.1)| ≤ a} := by
    ext S; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter]
    rw [discSup_def, csSup_le_iff (bddAbove_discSup_image C S)
      ⟨_, ⟨0, zero_mem_truncatedFourierOpClass hC, rfl⟩⟩]
    refine ⟨fun h lam ↦ h _ ⟨truncatedFourierOp K lam.1,
      mem_truncatedFourierOpClass_iff.2 ⟨lam.1, lam.2, rfl⟩, rfl⟩, ?_⟩
    rintro h _ ⟨T, hT, rfl⟩
    obtain ⟨lam, hlam, rfl⟩ := mem_truncatedFourierOpClass_iff.1 hT; exact h ⟨lam, hlam⟩
  rw [hpre]
  exact (isClosed_iInter fun lam ↦ isClosed_le (hcont_lam lam) continuous_const).measurableSet

/-! ### 4. DFT Aliasing $\ell^2$-Error and Discretization Error Bounds (`main.tex:952-1008`) -/

private theorem alias_maxNormInt_mul_lt {d K N : ℕ} (hNK : 2 * K < N) {m ℓ : Fin d → ℤ}
    (hm : m ∈ modesLe d K) (hℓ : ℓ ≠ 0) :
    N * maxNormInt ℓ < 2 * maxNormInt (m + N • ℓ) := by
  have hm_le : maxNormInt m ≤ K := mem_modesLe_iff.1 hm
  have hℓ_pos : 1 ≤ maxNormInt ℓ := Nat.succ_le_of_lt (maxNormInt_pos_iff.2 hℓ)
  have htri : N * maxNormInt ℓ ≤ maxNormInt (m + N • ℓ) + maxNormInt m :=
    (show N * maxNormInt ℓ = maxNormInt ((m + N • ℓ) + (-m)) by
      rw [← maxNormInt_nsmul]; congr 1; abel).trans_le
      ((maxNormInt_add_le _ _).trans_eq (by rw [maxNormInt_neg]))
  have h2K_lt : 2 * K < N * maxNormInt ℓ := lt_of_lt_of_le hNK (Nat.le_mul_of_pos_right N hℓ_pos)
  omega

private theorem alias_pair_injective {d K N : ℕ} (hNK : 2 * K < N) :
    Function.Injective
      (fun p : {m : Fin d → ℤ // m ∈ modesLe d K} × {ℓ : Fin d → ℤ // ℓ ≠ 0} ↦
        p.1.1 + N • p.2.1) := by
  intro p₁ p₂ h; dsimp only at h
  have hℓ_eq : p₁.2.1 = p₂.2.1 := by
    by_contra hne
    have hpos : 1 ≤ maxNormInt (p₂.2.1 - p₁.2.1) :=
      Nat.succ_le_of_lt (maxNormInt_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne)))
    have hrel : p₁.1.1 + (-p₂.1.1) = N • (p₂.2.1 - p₁.2.1) := by
      ext i; have hi := congrFun h i
      change p₁.1.1 i + (N : ℤ) * p₁.2.1 i = p₂.1.1 i + (N : ℤ) * p₂.2.1 i at hi
      change p₁.1.1 i + -p₂.1.1 i = (N : ℤ) * (p₂.2.1 i - p₁.2.1 i); linarith
    have hlo : N ≤ maxNormInt (p₁.1.1 + (-p₂.1.1)) := by
      rw [hrel, maxNormInt_nsmul]; exact Nat.le_mul_of_pos_right N hpos
    have hhi : maxNormInt (p₁.1.1 + (-p₂.1.1)) ≤ 2 * K := by
      have htri := maxNormInt_add_le p₁.1.1 (-p₂.1.1); rw [maxNormInt_neg] at htri
      have hm1 := mem_modesLe_iff.1 p₁.1.2; have hm2 := mem_modesLe_iff.1 p₂.1.2; omega
    omega
  rw [hℓ_eq] at h; exact Prod.ext (Subtype.ext (add_right_cancel h)) (Subtype.ext hℓ_eq)

/-- **Low-Frequency DFT Aliasing $\ell^2$-Error Bound (`main.tex:972-995`)**: for `d / 2 < s`,
`2 * K < N`, and `‖u‖ ≤ B`,
$\sum_{m \in \mathbb{Z}^d_{\le K}} |\mathrm{DFT}(u^N)(-m) - (\mathcal{F}u)(m)|^2 \le
\frac{\pi^d B^2}{6 N^{2s}}$. -/
theorem sum_dft_sub_fourierCoeff_sq_le {d s K N : ℕ} (hs : (d : ℝ) / 2 < (s : ℝ))
    (hNK : 2 * K < N) {u : SobolevTorus d s} {B : ℝ} (hu : ‖u‖ ≤ B) :
    (∑ m ∈ modesLe d K,
        ‖gridDFT (gridValues N u.eval) (-m) - realFourierCoeff u.toL2 m‖ ^ 2) ≤
      Real.pi ^ d * B ^ 2 / (6 * (N : ℝ) ^ (2 * s)) := by
  have hN_pos : 0 < N := by omega
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hs_pos : 1 ≤ s := Nat.succ_le_of_lt (by exact_mod_cast (show (0 : ℝ) < (s : ℝ) by linarith))
  let L := {ℓ : Fin d → ℤ // ℓ ≠ 0}
  let W : (Fin d → ℤ) → ℝ := fun k ↦ (2 * Real.pi * (maxNormInt k : ℝ)) ^ (2 * s)
  let Fw : (Fin d → ℤ) → ℝ := fun k ↦ W k * ‖realFourierCoeff u.toL2 k‖ ^ 2
  have hFw_sum : Summable Fw := summable_two_pi_maxNorm_mul_fourier_sq u
  have hW_nn (k : Fin d → ℤ) : 0 ≤ W k := pow_nonneg (mul_nonneg h2pi_pos.le (Nat.cast_nonneg _)) _
  have hFw_nn (k : Fin d → ℤ) : 0 ≤ Fw k := mul_nonneg (hW_nn k) (sq_nonneg _)
  obtain ⟨hlat_sum, hlat_le⟩ := lemma7_lattice_sum_repaired hs
  have hmode_le (m : Fin d → ℤ) (hm : m ∈ modesLe d K) :
      ‖gridDFT (gridValues N u.eval) (-m) - realFourierCoeff u.toL2 m‖ ^ 2 ≤
        (Real.pi ^ d / (6 * (N : ℝ) ^ (2 * s))) * ∑' ℓ : L, Fw (m + N • ℓ.1) := by
    have hinj_m : Function.Injective (fun ℓ : L ↦ m + N • ℓ.1) := fun _ _ h ↦
      Subtype.ext (funext fun i ↦ by
        have hi := congrFun (add_left_cancel h) i; simp only [Pi.smul_apply, nsmul_eq_mul] at hi
        exact mul_left_cancel₀ (by omega : (N : ℤ) ≠ 0) hi)
    have hfu_sum := (summable_norm_realFourierCoeff hs u).comp_injective hinj_m
    have hg2_sum : Summable (fun ℓ : L ↦ Fw (m + N • ℓ.1)) := hFw_sum.comp_injective hinj_m
    have hg1_term (ℓ : L) : 1 / W (m + N • ℓ.1) ≤
        (1 / (Real.pi * (N : ℝ)) ^ (2 * s)) * (1 / (maxNormInt ℓ.1 : ℝ) ^ (2 * s)) := by
      have hℓ_pos : (0 : ℝ) < (maxNormInt ℓ.1 : ℝ) := Nat.cast_pos.2 (maxNormInt_pos_iff.2 ℓ.2)
      have hcast : (N : ℝ) * (maxNormInt ℓ.1 : ℝ) ≤ 2 * (maxNormInt (m + N • ℓ.1) : ℝ) :=
        by exact_mod_cast (alias_maxNormInt_mul_lt hNK hm ℓ.2).le
      rw [one_div_mul_one_div, ← mul_pow]
      exact one_div_le_one_div_of_le (pow_pos (mul_pos (mul_pos Real.pi_pos
        (Nat.cast_pos.2 hN_pos)) hℓ_pos) (2 * s))
        (pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos]) (2 * s))
    have hg1_sum : Summable (fun ℓ : L ↦ 1 / W (m + N • ℓ.1)) :=
      Summable.of_nonneg_of_le (fun _ ↦ div_nonneg zero_le_one (hW_nn _)) hg1_term
        (hlat_sum.mul_left _)
    have hg1_tsum : (∑' ℓ : L, 1 / W (m + N • ℓ.1)) ≤ Real.pi ^ d / (6 * (N : ℝ) ^ (2 * s)) := by
      have hs1 : (∑' ℓ : L, 1 / W (m + N • ℓ.1)) ≤
          (1 / (Real.pi * (N : ℝ)) ^ (2 * s)) * (Real.pi ^ 2 * ((3 : ℝ) ^ d - 1) / 6) := by
        refine (hg1_sum.tsum_le_tsum hg1_term (hlat_sum.mul_left _)).trans ?_
        rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hlat_le (by positivity)
      refine hs1.trans ?_
      have hN2s_pos : (0 : ℝ) < (N : ℝ) ^ (2 * s) := pow_pos (Nat.cast_pos.2 hN_pos) (2 * s)
      have hpi2s_pos : (0 : ℝ) < Real.pi ^ (2 * s) := pow_pos Real.pi_pos (2 * s)
      rw [mul_pow, one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3_le : (3 : ℝ) ^ d - 1 ≤ Real.pi ^ d :=
        (sub_le_self _ zero_le_one).trans (pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le d)
      have hpi2_le : Real.pi ^ 2 ≤ Real.pi ^ (2 * s) :=
        pow_le_pow_right₀ (by linarith [Real.pi_gt_three]) (by omega)
      nlinarith [mul_le_mul hpi2_le h3_le
        (sub_nonneg.2 (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))) hpi2s_pos.le]
    set G₁ : ℝ := ∑' ℓ : L, 1 / W (m + N • ℓ.1); set G₂ : ℝ := ∑' ℓ : L, Fw (m + N • ℓ.1)
    have hG₁_nn : 0 ≤ G₁ := tsum_nonneg fun _ ↦ div_nonneg zero_le_one (hW_nn _)
    have hG₂_nn : 0 ≤ G₂ := tsum_nonneg fun _ ↦ hFw_nn _
    have hcs_fin (F : Finset L) :
        (∑ ℓ ∈ F, ‖realFourierCoeff u.toL2 (m + N • ℓ.1)‖) ≤ Real.sqrt (G₁ * G₂) := by
      let a : L → ℝ := fun ℓ ↦ ((2 * Real.pi * (maxNormInt (m + N • ℓ.1) : ℝ)) ^ s)⁻¹
      let b : L → ℝ := fun ℓ ↦ (2 * Real.pi * (maxNormInt (m + N • ℓ.1) : ℝ)) ^ s *
        ‖realFourierCoeff u.toL2 (m + N • ℓ.1)‖
      have hab (ℓ : L) : a ℓ * b ℓ = ‖realFourierCoeff u.toL2 (m + N • ℓ.1)‖ := by
        have hmN_pos : (0 : ℝ) < (maxNormInt (m + N • ℓ.1) : ℝ) :=
          Nat.cast_pos.2 (by have := alias_maxNormInt_mul_lt hNK hm ℓ.2; omega)
        dsimp [a, b]; field_simp [(pow_pos (mul_pos h2pi_pos hmN_pos) s).ne']
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq F a b
      simp_rw [hab, show ∀ ℓ : L, (a ℓ) ^ 2 = 1 / W (m + N • ℓ.1) from fun _ ↦ by
          dsimp [a, W]; rw [inv_pow, ← pow_mul, mul_comm s 2, one_div],
        show ∀ ℓ : L, (b ℓ) ^ 2 = Fw (m + N • ℓ.1) from fun _ ↦ by
          dsimp [b, Fw, W]; rw [mul_pow, ← pow_mul, mul_comm s 2]] at hcs
      exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul
        (hg1_sum.sum_le_tsum F fun _ _ ↦ div_nonneg zero_le_one (hW_nn _))
        (hg2_sum.sum_le_tsum F fun _ _ ↦ hFw_nn _)
        (Finset.sum_nonneg fun _ _ ↦ hFw_nn _) hG₁_nn))
    have htsum_cs : (∑' ℓ : L, ‖realFourierCoeff u.toL2 (m + N • ℓ.1)‖) ^ 2 ≤ G₁ * G₂ :=
      (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _)
        (hfu_sum.tsum_le_of_sum_le hcs_fin) 2).trans_eq (Real.sq_sqrt (mul_nonneg hG₁_nn hG₂_nn))
    rw [lemma6_dft_cft_aliasing_eq hN_pos hs u m]
    exact ((pow_le_pow_left₀ (norm_nonneg _) (norm_tsum_le_tsum_norm hfu_sum) 2).trans
      htsum_cs).trans (mul_le_mul_of_nonneg_right hg1_tsum hG₂_nn)
  have hsum_Fw : (∑ m ∈ modesLe d K, ∑' ℓ : L, Fw (m + N • ℓ.1)) ≤ B ^ 2 := by
    let M := {m : Fin d → ℤ // m ∈ modesLe d K}
    let φ : M × L → (Fin d → ℤ) := fun p ↦ p.1.1 + N • p.2.1
    have hφ_inj : Function.Injective φ := alias_pair_injective hNK
    have hcomp_sum : Summable (Fw ∘ φ) := hFw_sum.comp_injective hφ_inj
    have hprod_eq : (∑ m ∈ modesLe d K, ∑' ℓ : L, Fw (m + N • ℓ.1)) = ∑' p : M × L, Fw (φ p) := by
      change (∑ m ∈ modesLe d K, ∑' ℓ : L, Fw (m + N • ℓ.1)) = ∑' p : M × L, (Fw ∘ φ) p
      rw [hcomp_sum.tsum_prod' (fun m ↦ hcomp_sum.comp_injective fun _ _ h ↦ (Prod.ext_iff.1 h).2),
        tsum_fintype, Finset.univ_eq_attach]
      exact (Finset.sum_attach (modesLe d K) (fun m ↦ ∑' ℓ : L, Fw (m + N • ℓ.1))).symm
    have hrange_le : (∑' p : M × L, Fw (φ p)) ≤ ∑' k : Fin d → ℤ, Fw k := by
      rw [← tsum_range Fw hφ_inj, tsum_subtype (Set.range φ) Fw]
      exact (hFw_sum.indicator (Set.range φ)).tsum_le_tsum
        (fun k ↦ by by_cases hk : k ∈ Set.range φ <;> simp [Set.indicator, hk, hFw_nn k]) hFw_sum
    exact (hprod_eq ▸ hrange_le).trans (tsum_two_pi_maxNorm_mul_fourier_sq_le hu)
  have hcoef_nn : 0 ≤ Real.pi ^ d / (6 * (N : ℝ) ^ (2 * s)) :=
    div_nonneg (pow_nonneg Real.pi_pos.le d) (by positivity)
  rw [show Real.pi ^ d * B ^ 2 / (6 * (N : ℝ) ^ (2 * s)) =
    (Real.pi ^ d / (6 * (N : ℝ) ^ (2 * s))) * B ^ 2 by ring]
  exact ((Finset.sum_le_sum fun m hm ↦ hmode_le m hm).trans_eq (Finset.mul_sum _ _ _).symm).trans
    (mul_le_mul_of_nonneg_left hsum_Fw hcoef_nn)

private theorem sqrt_pi_pow_div_pow_le_one {d s N : ℕ} (hs : (d : ℝ) / 2 < (s : ℝ))
    (hN6 : 6 ≤ N) : Real.sqrt (Real.pi ^ d) / (N : ℝ) ^ s ≤ 1 := by
  have hd_le : d ≤ 2 * s :=
    (by exact_mod_cast (show (d : ℝ) < 2 * (s : ℝ) by linarith) : d < 2 * s).le
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [div_le_one (pow_pos hN_pos s)]; refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h6 : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN6
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  calc
    Real.pi ^ d ≤ Real.pi ^ (2 * s) := pow_le_pow_right₀ (by linarith [Real.pi_gt_three]) hd_le
    _ ≤ (N : ℝ) ^ (2 * s) := pow_le_pow_left₀ Real.pi_pos.le (by linarith) (2 * s)
    _ = ((N : ℝ) ^ s) ^ 2 := by rw [mul_comm, pow_mul]

/-- **Pointwise Sample Discretization Error Bound**: if `d / 2 < s`, `0 < n`, `max 5 (2 * K) < N`,
`0 ≤ C`, `0 ≤ B`, and every sample pair `(S i)` has Sobolev norms `≤ B`, then
`discSup d s n K N C S ≤ (5 / 4) * √(π^d) * B^2 * (C + 1)^2 / N^s`. -/
theorem discSup_le_of_ball {d s n K N : ℕ} {C B : ℝ}
    (hs : (d : ℝ) / 2 < (s : ℝ)) (hn : 0 < n) (hN : max 5 (2 * K) < N)
    (hC : 0 ≤ C) (hB : 0 ≤ B) {S : Fin n → SobolevTorus d s × SobolevTorus d s}
    (hS : ∀ i : Fin n, ‖(S i).1‖ ≤ B ∧ ‖(S i).2‖ ≤ B) :
    discSup d s n K N C S ≤
      (5 / 4) * Real.sqrt (Real.pi ^ d) * B ^ 2 * (C + 1) ^ 2 / (N : ℝ) ^ s := by
  obtain ⟨h5N, hNK⟩ := max_lt_iff.1 hN
  set M_bd : ℝ := (5 / 4) * Real.sqrt (Real.pi ^ d) * B ^ 2 * (C + 1) ^ 2 / (N : ℝ) ^ s
  rw [discSup_def]; refine csSup_le ⟨_, ⟨0, zero_mem_truncatedFourierOpClass hC, rfl⟩⟩ ?_
  rintro _ ⟨T, hT, rfl⟩; obtain ⟨lam, hlam, rfl⟩ := mem_truncatedFourierOpClass_iff.1 hT
  have hsample (i : Fin n) :
      |∑ m ∈ modesLe d K,
          (‖lam m * gridDFT (gridValues N (S i).1.eval) (-m) -
              gridDFT (gridValues N (S i).2.eval) (-m)‖ ^ 2 -
            ‖lam m * realFourierCoeff (S i).1.toL2 m -
              realFourierCoeff (S i).2.toL2 m‖ ^ 2)| ≤ M_bd := by
    obtain ⟨hvB, hwB⟩ := hS i
    let z : (Fin d → ℤ) → ℂ := fun m ↦
      lam m * realFourierCoeff (S i).1.toL2 m - realFourierCoeff (S i).2.toL2 m
    let α : (Fin d → ℤ) → ℂ := fun m ↦
      gridDFT (gridValues N (S i).1.eval) (-m) - realFourierCoeff (S i).1.toL2 m
    let β : (Fin d → ℤ) → ℂ := fun m ↦
      gridDFT (gridValues N (S i).2.eval) (-m) - realFourierCoeff (S i).2.toL2 m
    let δ : (Fin d → ℤ) → ℂ := fun m ↦ lam m * α m - β m
    set Z_i : ℝ := Real.sqrt (∑ m ∈ modesLe d K, ‖z m‖ ^ 2)
    set D_i : ℝ := Real.sqrt (∑ m ∈ modesLe d K, ‖δ m‖ ^ 2)
    have hlow_l2 (u : SobolevTorus d s) (hu : ‖u‖ ≤ B) :
        Real.sqrt (∑ m ∈ modesLe d K, ‖realFourierCoeff u.toL2 m‖ ^ 2) ≤ B := by
      refine Real.sqrt_le_iff.2 ⟨hB, ?_⟩
      have h1 := (hasSum_norm_sq_realFourierCoeff u.toL2).summable.sum_le_tsum (modesLe d K)
        fun _ _ ↦ sq_nonneg _
      rw [(hasSum_norm_sq_realFourierCoeff u.toL2).tsum_eq] at h1
      exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) (u.norm_toL2_le.trans hu) 2)
    have hZ_le : Z_i ≤ B * (C + 1) := by
      have htri := sqrt_sum_lam_sub_sq_le hC hlam (realFourierCoeff (S i).1.toL2)
        (realFourierCoeff (S i).2.toL2)
      dsimp [Z_i, z]
      linarith [mul_le_mul_of_nonneg_left (hlow_l2 (S i).1 hvB) hC, hlow_l2 (S i).2 hwB]
    have halias_sqrt (u : SobolevTorus d s) (hu : ‖u‖ ≤ B) :
        Real.sqrt (∑ m ∈ modesLe d K,
            ‖gridDFT (gridValues N u.eval) (-m) - realFourierCoeff u.toL2 m‖ ^ 2) ≤
          Real.sqrt (Real.pi ^ d) * B / (2 * (N : ℝ) ^ s) := by
      have hpi_nn : 0 ≤ Real.pi ^ d := pow_nonneg Real.pi_pos.le d
      refine Real.sqrt_le_iff.2 ⟨div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hB) (by positivity),
        (sum_dft_sub_fourierCoeff_sq_le hs hNK hu).trans ?_⟩
      rw [div_pow, mul_pow, Real.sq_sqrt hpi_nn, mul_pow, ← pow_mul, mul_comm s 2]
      exact div_le_div_of_nonneg_left (mul_nonneg hpi_nn (sq_nonneg B))
        (mul_pos (by norm_num) (pow_pos (by exact_mod_cast (by omega : 0 < N)) (2 * s)))
        (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ^ 2 ≤ 6) (by positivity))
    have hD_sharp : D_i ≤ Real.sqrt (Real.pi ^ d) * B * (C + 1) / (2 * (N : ℝ) ^ s) := by
      have htri := sqrt_sum_lam_sub_sq_le hC hlam α β
      have hα_le := mul_le_mul_of_nonneg_left (halias_sqrt (S i).1 hvB) hC
      have hβ_le := halias_sqrt (S i).2 hwB
      dsimp [D_i, δ, α, β] at htri ⊢
      exact (by linarith : Real.sqrt (∑ m ∈ modesLe d K, ‖δ m‖ ^ 2) ≤
        C * (Real.sqrt (Real.pi ^ d) * B / (2 * (N : ℝ) ^ s)) +
          Real.sqrt (Real.pi ^ d) * B / (2 * (N : ℝ) ^ s)).trans_eq (by ring)
    have hD_half : D_i ≤ B * (C + 1) / 2 := by
      have hratio := sqrt_pi_pow_div_pow_le_one hs (by omega : 6 ≤ N)
      have hrw : Real.sqrt (Real.pi ^ d) * B * (C + 1) / (2 * (N : ℝ) ^ s) =
          (Real.sqrt (Real.pi ^ d) / (N : ℝ) ^ s) * (B * (C + 1) / 2) := by ring
      exact hD_sharp.trans ((hrw ▸ mul_le_mul_of_nonneg_right hratio (by positivity)).trans_eq
        (one_mul _))
    have hsum_abs : (∑ m ∈ modesLe d K, |‖z m + δ m‖ ^ 2 - ‖z m‖ ^ 2|) ≤
        2 * Z_i * D_i + D_i ^ 2 := by
      have hstep : (∑ m ∈ modesLe d K, |‖z m + δ m‖ ^ 2 - ‖z m‖ ^ 2|) ≤
          2 * (∑ m ∈ modesLe d K, ‖z m‖ * ‖δ m‖) + ∑ m ∈ modesLe d K, ‖δ m‖ ^ 2 :=
        (Finset.sum_le_sum fun m _ ↦ abs_norm_add_sq_sub_norm_sq_le (z m) (δ m)).trans_eq <| by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hcs : (∑ m ∈ modesLe d K, ‖z m‖ * ‖δ m‖) ≤ Z_i * D_i :=
        (abs_le_of_sq_le_sq' (by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          exact Finset.sum_mul_sq_le_sq_mul_sq (modesLe d K) (fun m ↦ ‖z m‖) (fun m ↦ ‖δ m‖))
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
      linarith [Real.sq_sqrt (Finset.sum_nonneg fun m (_ : m ∈ modesLe d K) ↦ sq_nonneg ‖δ m‖)]
    simp_rw [show ∀ m : Fin d → ℤ,
      lam m * gridDFT (gridValues N (S i).1.eval) (-m) -
        gridDFT (gridValues N (S i).2.eval) (-m) = z m + δ m from
      fun m ↦ by dsimp [z, δ, α, β]; ring]
    have hD_nn : 0 ≤ D_i := Real.sqrt_nonneg _
    have hlin : 2 * Z_i * D_i + D_i ^ 2 ≤ (5 / 2) * B * (C + 1) * D_i := by
      nlinarith [show 2 * Z_i * D_i ≤ 2 * (B * (C + 1)) * D_i by nlinarith,
        show D_i ^ 2 ≤ (B * (C + 1) / 2) * D_i by nlinarith]
    exact (((Finset.abs_sum_le_sum_abs _ _).trans hsum_abs).trans hlin).trans
      ((mul_le_mul_of_nonneg_left hD_sharp (by positivity)).trans_eq (by dsimp [M_bd]; ring))
  dsimp only
  rw [abs_sub_comm, discEmpRisk_sub_empRisk_truncatedFourierOp, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
  refine (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hsample i))
    (inv_nonneg.2 (Nat.cast_nonneg n))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn.ne')]

private theorem ae_pi_ball {d s n : ℕ} {B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) :
    ∀ᵐ S ∂Measure.pi (fun _ : Fin n ↦ μ), ∀ i : Fin n, ‖(S i).1‖ ≤ B ∧ ‖(S i).2‖ ≤ B :=
  eventually_all.2 fun i ↦
    (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin n ↦ μ) i).quasiMeasurePreserving
      |>.tendsto_ae.eventually hμ

/-- $\mu^n$-integrability of `discSup d s n K N C` under a.e. bounded Sobolev samples. -/
theorem integrable_discSup {d s n K N : ℕ} {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ]
    (hs : (d : ℝ) / 2 < (s : ℝ)) (hn : 0 < n) (hN : max 5 (2 * K) < N)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) :
    Integrable (discSup d s n K N C) (Measure.pi fun _ : Fin n ↦ μ) := by
  refine Integrable.of_bound (measurable_discSup hs hC).aestronglyMeasurable
    ((5 / 4) * Real.sqrt (Real.pi ^ d) * B ^ 2 * (C + 1) ^ 2 / (N : ℝ) ^ s) ?_
  filter_upwards [ae_pi_ball hμ] with S hS
  rw [Real.norm_of_nonneg (discSup_nonneg d s n K N C S)]
  exact discSup_le_of_ball hs hn hN hC hB hS

/-- **Sharp Expected Discretization Error Bound**:
$2 \mathbb{E}_{S \sim \mu^n}[\sup_{T \in \mathcal{T}_K} |\widehat{r}(T) - \widehat{r}_N(T)|] \le
\frac{5}{2} \frac{\sqrt{\pi^d} B^2 (C + 1)^2}{N^s}$. -/
theorem discretization_error_sharp_le {d s n K N : ℕ} {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ]
    (hs : (d : ℝ) / 2 < (s : ℝ)) (hn : 0 < n) (hN : max 5 (2 * K) < N)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) :
    2 * ∫ S, discSup d s n K N C S ∂Measure.pi (fun _ : Fin n ↦ μ) ≤
      (5 / 2) * Real.sqrt (Real.pi ^ d) * B ^ 2 * (C + 1) ^ 2 / (N : ℝ) ^ s := by
  set M_bd : ℝ := (5 / 4) * Real.sqrt (Real.pi ^ d) * B ^ 2 * (C + 1) ^ 2 / (N : ℝ) ^ s
  have hae : ∀ᵐ S ∂Measure.pi (fun _ : Fin n ↦ μ), discSup d s n K N C S ≤ M_bd := by
    filter_upwards [ae_pi_ball hμ] with S hS; exact discSup_le_of_ball hs hn hN hC hB hS
  have hint_le : (∫ S, discSup d s n K N C S ∂Measure.pi (fun _ : Fin n ↦ μ)) ≤ M_bd :=
    (integral_mono_ae (integrable_discSup hs hn hN hC hB hμ) (integrable_const M_bd) hae).trans_eq
      (by simp [Measure.real])
  exact (mul_le_mul_of_nonneg_left hint_le zero_le_two).trans_eq (by dsimp [M_bd]; ring)

/-- **Expected Discretization Error Bound (`main.tex:1007`)**:
$2 \mathbb{E}_{S \sim \mu^n}[\sup_{T \in \mathcal{T}_K} |\widehat{r}(T) - \widehat{r}_N(T)|] \le
8 B^2 (C + 1)^2 \frac{2^s \sqrt{\pi^d}}{N^s}$. -/
theorem discretization_error_le {d s n K N : ℕ} {C B : ℝ}
    {μ : Measure (SobolevTorus d s × SobolevTorus d s)} [IsProbabilityMeasure μ]
    (hs : (d : ℝ) / 2 < (s : ℝ)) (hn : 0 < n) (hN : max 5 (2 * K) < N)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hμ : ∀ᵐ p ∂μ, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B) :
    2 * ∫ S, discSup d s n K N C S ∂Measure.pi (fun _ : Fin n ↦ μ) ≤
      8 * B ^ 2 * (C + 1) ^ 2 * ((2 : ℝ) ^ s * Real.sqrt (Real.pi ^ d) / (N : ℝ) ^ s) := by
  refine (discretization_error_sharp_le hs hn hN hC hB hμ).trans ?_
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
  have hfac : 0 ≤ Real.sqrt (Real.pi ^ d) * B ^ 2 * (C + 1) ^ 2 * ((N : ℝ) ^ s)⁻¹ := by positivity
  exact (show (5 / 2) * Real.sqrt (Real.pi ^ d) * B ^ 2 * (C + 1) ^ 2 / (N : ℝ) ^ s =
      (5 / 2) * (Real.sqrt (Real.pi ^ d) * B ^ 2 * (C + 1) ^ 2 * ((N : ℝ) ^ s)⁻¹) by ring).trans_le
    ((mul_le_mul_of_nonneg_right (by linarith : (5 / 2 : ℝ) ≤ 8 * (2 : ℝ) ^ s) hfac).trans_eq
      (by ring))

end Papers.arxiv_2408_09004
