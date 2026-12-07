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

public import Papers.arxiv_2408_09004.Estimator

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Fourier.Monomial

/-!
# Sobolev Fourier Decay, Lattice Shell Sums, and Discrete Fourier Aliasing

This module formalizes Appendix C of `arXiv:2408.09004v2`: pure-axis Sobolev multiplier bounds,
pointwise Fourier decay, weighted $\ell^2$ mode sums and high-frequency $\ell^2$ / $\ell^1$ tails,
$\ell^\infty$ shell cardinalities, the repaired lattice sum bound and $d = 3, s = 2$ counterexample,
continuous linear pointwise evaluation `SobolevTorus.evalCLM`, Borel measurability of the empirical
DFT estimator, grid character orthogonality, and discrete Fourier aliasing.

## Main declarations

* `Papers.arxiv_2408_09004.two_pi_maxNormInt_pow_le_sobolevModeWeight`,
  `Papers.arxiv_2408_09004.lemma1_fourierCoeff_decay`,
  `Papers.arxiv_2408_09004.lemma2_fourier_weighted_tsum_le`,
  `Papers.arxiv_2408_09004.lemma3_high_freq_l2_tail_le`.
* `Papers.arxiv_2408_09004.card_modesLe`, `Papers.arxiv_2408_09004.shellModes`,
  `Papers.arxiv_2408_09004.lemma7_lattice_sum_repaired`,
  `Papers.arxiv_2408_09004.counterexample_lemma7_unscaled_d3_s2`.
* `Papers.arxiv_2408_09004.lemma4_high_freq_l1_tail_le`,
  `Papers.arxiv_2408_09004.SobolevTorus.evalCLM`,
  `Papers.arxiv_2408_09004.measurable_popRisk_dftLeastSquaresEstimator`.
* `Papers.arxiv_2408_09004.lemma5_grid_character_orthogonality`,
  `Papers.arxiv_2408_09004.lemma6_dft_cft_aliasing_eq`,
  `Papers.arxiv_2408_09004.lemma6_dft_cft_error_le`.

## Source correspondence

* `main.tex` (`arXiv:2408.09004v2`), Appendix C (`main.tex:660-821`):
  `\label{lem:Fouriercoeff}`, and
  `\label{lem:lattice_sum}`.

## Formalization Notes

In `arXiv:2408.09004v2`, Appendix C, `\label{lem:lattice_sum}` (`main.tex:815-821`), the shell
cardinality $|\{m \in \mathbb{Z}^d : |m|_\infty = j\}| = (2j + 1)^d - (2j - 1)^d$ is written as
$2(2j + 1)^{d - 1}$, yielding $\sum_{k \in \mathbb{Z}^d \setminus \{0\}} |k|_\infty^{-2s} \le
\pi^2 \cdot 3^{d - 2}$. At $d = 3, s = 2$ (satisfying $s > d / 2$), the shells $j = 1$ ($26$ modes)
and $j = 2$ ($98$ modes) contribute $26 + 98 / 16 = 257 / 8 = 32.125 > 3\pi^2 \approx 29.6088$
(`counterexample_lemma7_unscaled_d3_s2`). Using $(2j + 1)^d - (2j - 1)^d \le (3^d - 1) j^{d - 1}$
yields the repaired upper bound $\pi^2 (3^d - 1) / 6$ (`lemma7_lattice_sum_repaired`).
-/

public section
noncomputable section
namespace Papers.arxiv_2408_09004

open Complex Filter MeasureTheory Set Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace Real

/-! ### 1. Pure-Axis Sobolev Weights and Fourier Decay Bounds -/

private theorem abs_intCast_eq_natAbs (a : ℤ) : |(a : ℝ)| = (a.natAbs : ℝ) := by
  rcases Int.natAbs_eq a with h | h <;> exact (congrArg (fun z : ℤ ↦ |(z : ℝ)|) h).trans (by simp)

private theorem tsum_subtype_le_tsum {ι : Type*} {f : ι → ℝ} (s : Set ι) (hf : Summable f)
    (hnn : ∀ x, 0 ≤ f x) : (∑' x : s, f x.1) ≤ ∑' x, f x :=
  (tsum_subtype s f).trans_le <|
    (hf.indicator s).tsum_le_tsum (fun x ↦ by by_cases hx : x ∈ s <;> simp [hx, hnn x]) hf

/-- For `0 < s` and every `m : Fin d → ℤ`, `1 + (2π |m|_∞)^{2s} ≤ sobolevModeWeight s m`. -/
theorem one_add_two_pi_maxNormInt_pow_le_sobolevModeWeight {d s : ℕ} (hs : 0 < s)
    (m : Fin d → ℤ) : 1 + (2 * Real.pi * (maxNormInt m : ℝ)) ^ (2 * s) ≤ sobolevModeWeight s m := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [maxNormInt_zero, Nat.cast_zero, mul_zero, zero_pow (by omega), add_zero]
    exact one_le_sobolevModeWeight s 0
  · obtain ⟨i₀, hi₀, -⟩ := exists_natAbs_eq_maxNormInt hm
    let zFin : Fin d → Fin (s + 1) := 0
    let kFin : Fin d → Fin (s + 1) := fun i ↦ if i = i₀ then ⟨s, Nat.lt_succ_self s⟩ else 0
    have hne : zFin ≠ kFin := fun heq ↦ by
      have h := congrArg Fin.val (congrFun heq i₀)
      simp only [zFin, kFin, Pi.zero_apply, Fin.val_zero, ↓reduceIte] at h; omega
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {zFin, kFin})
      (f := fun k : Fin d → Fin (s + 1) ↦ ‖derivSymbol (fun i ↦ (k i).1) m‖ ^ 2)
      (fun _ _ _ ↦ sq_nonneg _)
    rw [Finset.sum_pair hne, ← sobolevModeWeight_def] at hpair
    have hz : ‖derivSymbol (fun i ↦ (zFin i).1) m‖ ^ 2 = 1 := by
      change ‖derivSymbol (0 : Fin d → ℕ) m‖ ^ 2 = 1; simp
    have hk : ‖derivSymbol (fun i ↦ (kFin i).1) m‖ ^ 2 =
        (2 * Real.pi * (maxNormInt m : ℝ)) ^ (2 * s) := by
      rw [norm_derivSymbol_sq, Finset.prod_eq_single i₀
        (fun i _ hi ↦ by simp [kFin, hi]) (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
      have habs : |(m i₀ : ℝ)| = (maxNormInt m : ℝ) := by rw [abs_intCast_eq_natAbs, hi₀]
      simp only [kFin, ↓reduceIte, pow_mul, mul_pow, ← habs, sq_abs]
    rwa [hz, hk] at hpair

/-- For every `d`, `s`, and `m : Fin d → ℤ`, `(2π |m|_∞)^{2s} ≤ sobolevModeWeight s m`. -/
theorem two_pi_maxNormInt_pow_le_sobolevModeWeight {d : ℕ} (s : ℕ) (m : Fin d → ℤ) :
    (2 * Real.pi * (maxNormInt m : ℝ)) ^ (2 * s) ≤ sobolevModeWeight s m := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simpa using one_le_sobolevModeWeight 0 m
  · linarith [one_add_two_pi_maxNormInt_pow_le_sobolevModeWeight hs m]

/-- Summability of `(2π |m|_∞)^{2s} |(\mathcal{F}u)(m)|^2` for any `u : SobolevTorus d s`. -/
theorem summable_two_pi_maxNorm_mul_fourier_sq {d s : ℕ} (u : SobolevTorus d s) :
    Summable fun m : Fin d → ℤ ↦
      (2 * Real.pi * (maxNormInt m : ℝ)) ^ (2 * s) * ‖realFourierCoeff u.toL2 m‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
    (fun m ↦ mul_le_mul_of_nonneg_right (two_pi_maxNormInt_pow_le_sobolevModeWeight s m)
      (sq_nonneg _)) (SobolevTorus.hasSum_sobolev_norm_sq u).summable

/-- Strengthened weighted Fourier square sum bound under `‖u‖ ≤ B`. -/
theorem tsum_two_pi_maxNorm_mul_fourier_sq_le {d s : ℕ} {u : SobolevTorus d s} {B : ℝ}
    (hu : ‖u‖ ≤ B) : (∑' m : Fin d → ℤ,
      (2 * Real.pi * (maxNormInt m : ℝ)) ^ (2 * s) * ‖realFourierCoeff u.toL2 m‖ ^ 2) ≤ B ^ 2 :=
  (((summable_two_pi_maxNorm_mul_fourier_sq u).tsum_le_tsum
    (fun m ↦ mul_le_mul_of_nonneg_right (two_pi_maxNormInt_pow_le_sobolevModeWeight s m)
      (sq_nonneg _)) (SobolevTorus.hasSum_sobolev_norm_sq u).summable).trans_eq
    (SobolevTorus.norm_sq_eq_tsum u).symm).trans (pow_le_pow_left₀ (norm_nonneg u) hu 2)

/-- Pointwise Fourier coefficient decay `‖(\mathcal{F}u)(m)‖ ≤ B / ((2π)^s |m|_∞^s)` for `m ≠ 0`. -/
theorem lemma1_fourierCoeff_decay {d s : ℕ} {u : SobolevTorus d s} {B : ℝ} (hu : ‖u‖ ≤ B)
    {m : Fin d → ℤ} (hm : m ≠ 0) :
    ‖realFourierCoeff u.toL2 m‖ ≤ B / ((2 * Real.pi) ^ s * (maxNormInt m : ℝ) ^ s) := by
  have hm_pos : (0 : ℝ) < (maxNormInt m : ℝ) := Nat.cast_pos.2 (maxNormInt_pos_iff.2 hm)
  rw [le_div_iff₀ (by positivity)]
  have hterm := (Summable.le_tsum (summable_two_pi_maxNorm_mul_fourier_sq u) m
    fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _)).trans
    (tsum_two_pi_maxNorm_mul_fourier_sq_le hu)
  have hsq : (‖realFourierCoeff u.toL2 m‖ * ((2 * Real.pi) ^ s * (maxNormInt m : ℝ) ^ s)) ^ 2 ≤
      B ^ 2 := by rwa [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm s 2, ← mul_pow, mul_comm]
  nlinarith [norm_nonneg (realFourierCoeff u.toL2 m), (norm_nonneg u).trans hu,
    (by positivity : 0 < (2 * Real.pi) ^ s * (maxNormInt m : ℝ) ^ s)]

/-- Pointwise decay at negated modes `-m` for `u : SobolevTorus d s` with `‖u‖ ≤ B` and `m ≠ 0`. -/
theorem lemma1_fourierCoeff_neg_decay {d s : ℕ} {u : SobolevTorus d s} {B : ℝ} (hu : ‖u‖ ≤ B)
    {m : Fin d → ℤ} (hm : m ≠ 0) :
    ‖realFourierCoeff u.toL2 (-m)‖ ≤ B / ((2 * Real.pi) ^ s * (maxNormInt m : ℝ) ^ s) := by
  rw [norm_realFourierCoeff_neg_mode]; exact lemma1_fourierCoeff_decay hu hm

private theorem maxNormInt_pow_le_two_pi_pow {d : ℕ} (s : ℕ) (m : Fin d → ℤ) :
    (maxNormInt m : ℝ) ^ (2 * s) ≤ (2 * Real.pi * (maxNormInt m : ℝ)) ^ (2 * s) := by
  rw [mul_pow]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [Real.pi_gt_three]))

/-- Summability of `|m|_∞^{2s} |(\mathcal{F}u)(m)|^2` for any `u : SobolevTorus d s`. -/
theorem summable_maxNorm_mul_fourier_sq {d s : ℕ} (u : SobolevTorus d s) :
    Summable fun m : Fin d → ℤ ↦ (maxNormInt m : ℝ) ^ (2 * s) * ‖realFourierCoeff u.toL2 m‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
    (fun m ↦ mul_le_mul_of_nonneg_right (maxNormInt_pow_le_two_pi_pow s m) (sq_nonneg _))
    (summable_two_pi_maxNorm_mul_fourier_sq u)

/-- Weighted Fourier square sum bound `∑' m, |m|_∞^{2s} |û_m|^2 ≤ B^2` under `‖u‖ ≤ B`. -/
theorem lemma2_fourier_weighted_tsum_le {d s : ℕ} {u : SobolevTorus d s} {B : ℝ} (hu : ‖u‖ ≤ B) :
    Summable (fun m : Fin d → ℤ ↦ (maxNormInt m : ℝ) ^ (2 * s) * ‖realFourierCoeff u.toL2 m‖ ^ 2) ∧
      (∑' m : Fin d → ℤ, (maxNormInt m : ℝ) ^ (2 * s) * ‖realFourierCoeff u.toL2 m‖ ^ 2) ≤ B ^ 2 :=
  ⟨summable_maxNorm_mul_fourier_sq u, ((summable_maxNorm_mul_fourier_sq u).tsum_le_tsum
    (fun m ↦ mul_le_mul_of_nonneg_right (maxNormInt_pow_le_two_pi_pow s m) (sq_nonneg _))
    (summable_two_pi_maxNorm_mul_fourier_sq u)).trans (tsum_two_pi_maxNorm_mul_fourier_sq_le hu)⟩

/-- Inhomogeneous weighted Fourier square sum bound `∑' m, (1 + |m|_∞^{2s}) |û_m|^2 ≤ ‖u‖^2`. -/
theorem lemma2_fourier_one_add_weighted_tsum_le {d s : ℕ} (hs : 0 < s) (u : SobolevTorus d s) :
    Summable (fun m : Fin d → ℤ ↦
        (1 + (maxNormInt m : ℝ) ^ (2 * s)) * ‖realFourierCoeff u.toL2 m‖ ^ 2) ∧
      (∑' m : Fin d → ℤ, (1 + (maxNormInt m : ℝ) ^ (2 * s)) * ‖realFourierCoeff u.toL2 m‖ ^ 2) ≤
        ‖u‖ ^ 2 := by
  have hle (m : Fin d → ℤ) := mul_le_mul_of_nonneg_right
    ((add_le_add le_rfl (maxNormInt_pow_le_two_pi_pow s m)).trans
      (one_add_two_pi_maxNormInt_pow_le_sobolevModeWeight hs m))
    (sq_nonneg ‖realFourierCoeff u.toL2 m‖)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)) hle
    (SobolevTorus.hasSum_sobolev_norm_sq u).summable
  exact ⟨hsum, (SobolevTorus.norm_sq_eq_tsum u).symm ▸
    hsum.tsum_le_tsum hle (SobolevTorus.hasSum_sobolev_norm_sq u).summable⟩

/-- Strengthened high-frequency $\ell^2$ tail bound with `(2π K)^{2s}` denominator for `0 < K`. -/
theorem lemma3_high_freq_l2_tail_two_pi_le {d s K : ℕ} {u : SobolevTorus d s} {B : ℝ}
    (hu : ‖u‖ ≤ B) (hK : 0 < K) : (∑' m : modesGt d K, ‖realFourierCoeff u.toL2 m.1‖ ^ 2) ≤
      B ^ 2 / (2 * Real.pi * (K : ℝ)) ^ (2 * s) := by
  have hK_pos : (0 : ℝ) < 2 * Real.pi * (K : ℝ) := mul_pos (by positivity) (Nat.cast_pos.2 hK)
  rw [le_div_iff₀ (pow_pos hK_pos (2 * s)), ← tsum_mul_right]
  have hsub := (hasSum_norm_sq_realFourierCoeff u.toL2).summable.comp_injective
    (Subtype.val_injective (p := (· ∈ modesGt d K)))
  have hw := (summable_two_pi_maxNorm_mul_fourier_sq u).comp_injective
    (Subtype.val_injective (p := (· ∈ modesGt d K)))
  refine ((hsub.mul_right _).tsum_le_tsum (fun m ↦ ?_) hw).trans
    ((tsum_subtype_le_tsum (modesGt d K) (summable_two_pi_maxNorm_mul_fourier_sq u)
      (fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _))).trans
      (tsum_two_pi_maxNorm_mul_fourier_sq_le hu))
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK_pos.le ?_ (2 * s)) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_modesGt_iff.1 m.2).le) (by positivity)

/-- High-frequency $\ell^2$ Fourier tail bound in both indicator and subtype forms for `0 < K`. -/
theorem lemma3_high_freq_l2_tail_le {d s K : ℕ} {u : SobolevTorus d s} {B : ℝ}
    (hu : ‖u‖ ≤ B) (hK : 0 < K) :
    ((∑' m : Fin d → ℤ, if m ∈ modesLe d K then 0 else ‖realFourierCoeff u.toL2 m‖ ^ 2) ≤
        B ^ 2 / (K : ℝ) ^ (2 * s)) ∧
      ((∑' m : modesGt d K, ‖realFourierCoeff u.toL2 m.1‖ ^ 2) ≤ B ^ 2 / (K : ℝ) ^ (2 * s)) := by
  have hsub := (lemma3_high_freq_l2_tail_two_pi_le hu hK).trans <|
    div_le_div_of_nonneg_left (sq_nonneg B) (pow_pos (Nat.cast_pos.2 hK) (2 * s)) <| by
      rw [mul_pow]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [Real.pi_gt_three]))
  have heq : (∑' m : modesGt d K, ‖realFourierCoeff u.toL2 m.1‖ ^ 2) =
      ∑' m : Fin d → ℤ, if m ∈ modesLe d K then 0 else ‖realFourierCoeff u.toL2 m‖ ^ 2 := by
    rw [tsum_subtype (modesGt d K) (fun x ↦ ‖realFourierCoeff u.toL2 x‖ ^ 2),
      modesGt_eq_compl_modesLe]
    exact tsum_congr fun m ↦ by by_cases hm : m ∈ modesLe d K <;> simp [Set.indicator, hm]
  exact ⟨heq ▸ hsub, hsub⟩

/-! ### 2. Lattice Shell Cardinalities, Repaired Lattice Sum, and Counterexample -/

/-- Exact cardinality `(2K + 1)^d` of `modesLe d K`. -/
@[simp] theorem card_modesLe (d K : ℕ) : (modesLe d K).card = (2 * K + 1) ^ d := by
  have h : modesLe d K = (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)) := by
    ext m; simp only [mem_modesLe_iff, maxNormInt_le_iff, Fintype.mem_piFinset, Finset.mem_Icc]
    exact forall_congr' fun _ ↦ by rw [← abs_le, Int.abs_eq_natAbs, Int.ofNat_le]
  rw [h, Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; congr 1; omega

/-- The $\ell^\infty$ lattice shell $\{m \in \mathbb{Z}^d : |m|_\infty = j\}$. -/
def shellModes (d j : ℕ) : Finset (Fin d → ℤ) := (modesLe d j).filter fun m ↦ maxNormInt m = j

theorem shellModes_def (d j : ℕ) :
    shellModes d j = (modesLe d j).filter fun m ↦ maxNormInt m = j := by rfl

@[simp] theorem mem_shellModes_iff {d j : ℕ} {m : Fin d → ℤ} :
    m ∈ shellModes d j ↔ maxNormInt m = j := by
  simp only [shellModes, Finset.mem_filter, mem_modesLe_iff, and_iff_right_iff_imp]; exact le_of_eq

/-- For `1 ≤ j`, `shellModes d j` equals `modesLe d j \ modesLe d (j - 1)`. -/
theorem shellModes_eq_sdiff (d : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    shellModes d j = modesLe d j \ modesLe d (j - 1) := by
  ext m; simp only [mem_shellModes_iff, Finset.mem_sdiff, mem_modesLe_iff]; omega

/-- Exact cardinality `(2j + 1)^d - (2j - 1)^d` of `shellModes d j` for `1 ≤ j`. -/
theorem card_shellModes (d : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (shellModes d j).card = (2 * j + 1) ^ d - (2 * j - 1) ^ d := by
  have hsub : modesLe d (j - 1) ⊆ modesLe d j := fun m hm ↦ by rw [mem_modesLe_iff] at hm ⊢; omega
  rw [shellModes_eq_sdiff d hj, Finset.card_sdiff_of_subset hsub, card_modesLe, card_modesLe]
  congr 2; omega

/-- Sharp binomial shell inequality `(2j + 1)^d - (2j - 1)^d ≤ (3^d - 1) j^{d - 1}` for `1 ≤ j`. -/
theorem shell_pow_sub_le (d : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (2 * (j : ℝ) + 1) ^ d - (2 * (j : ℝ) - 1) ^ d ≤ ((3 : ℝ) ^ d - 1) * (j : ℝ) ^ (d - 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hj_one : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hneg1 (r : ℕ) : (-1 : ℝ) ^ r ≤ 1 ∧ -1 ≤ (-1 : ℝ) ^ r := by
      induction r with | zero => simp | succ r ih => rw [pow_succ]; constructor <;> linarith
    have hexp (x : ℝ) : (x + 1) ^ d - (x + (-1)) ^ d = ∑ m ∈ Finset.range (d + 1),
        x ^ m * ((1 : ℝ) ^ (d - m) - (-1 : ℝ) ^ (d - m)) * (d.choose m : ℝ) := by
      rw [add_pow, add_pow, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [show (2 * (j : ℝ) + 1) ^ d - (2 * (j : ℝ) - 1) ^ d =
          (2 * (j : ℝ) + 1) ^ d - (2 * (j : ℝ) + (-1)) ^ d by ring, hexp (2 * (j : ℝ)),
      show (3 : ℝ) ^ d - 1 = ((2 : ℝ) + 1) ^ d - ((2 : ℝ) + (-1)) ^ d by norm_num,
      hexp 2, Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)) with rfl | hmlt
    · simp
    · have hc : 0 ≤ ((1 : ℝ) ^ (d - m) - (-1 : ℝ) ^ (d - m)) * (d.choose m : ℝ) :=
        mul_nonneg (by rw [one_pow]; linarith [(hneg1 (d - m)).1]) (Nat.cast_nonneg _)
      have hjm := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj_one (by omega : m ≤ d - 1))
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ m) hc)
      rw [mul_pow]; linarith

/-- Real-cast shell cardinality bound `(shellModes d j).card ≤ (3^d - 1) j^{d - 1}` for `1 ≤ j`. -/
theorem card_shellModes_cast_le (d : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ((shellModes d j).card : ℝ) ≤ ((3 : ℝ) ^ d - 1) * (j : ℝ) ^ (d - 1) := by
  have hcast : (((shellModes d j).card : ℕ) : ℝ) =
      (2 * (j : ℝ) + 1) ^ d - (2 * (j : ℝ) - 1) ^ d := by
    rw [card_shellModes d hj, Nat.cast_sub (Nat.pow_le_pow_left (by omega) d)]
    push_cast; rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]; push_cast; rfl
  exact hcast ▸ shell_pow_sub_le d hj

private theorem summable_and_tsum_modesGt_eq_shell_tsum (d K : ℕ) {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j)
    (hsum : Summable fun n : ℕ ↦ ((shellModes d (K + 1 + n)).card : ℝ) * g (K + 1 + n)) :
    Summable (fun m : modesGt d K ↦ g (maxNormInt m.1)) ∧
      (∑' m : modesGt d K, g (maxNormInt m.1)) =
        ∑' n : ℕ, ((shellModes d (K + 1 + n)).card : ℝ) * g (K + 1 + n) := by
  let φ : modesGt d K → ℕ := fun m ↦ maxNormInt m.1 - (K + 1)
  let fiberEquiv (n : ℕ) :
      {m : Fin d → ℤ // m ∈ shellModes d (K + 1 + n)} ≃ {x : modesGt d K // φ x = n} :=
    { toFun := fun m ↦ have hm := mem_shellModes_iff.1 m.2
        ⟨⟨m.1, mem_modesGt_iff.2 (by omega)⟩, by dsimp [φ]; omega⟩
      invFun := fun x ↦ have hx1 := mem_modesGt_iff.1 x.1.2; have hx2 := x.2
        ⟨x.1.1, mem_shellModes_iff.2 (by dsimp [φ] at hx2; omega)⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  let e := (Equiv.sigmaCongrRight fiberEquiv).trans (Equiv.sigmaFiberEquiv φ)
  have hfiber (n : ℕ) : (∑' m : {m : Fin d → ℤ // m ∈ shellModes d (K + 1 + n)},
      g (maxNormInt m.1)) = ((shellModes d (K + 1 + n)).card : ℝ) * g (K + 1 + n) := by
    rw [tsum_fintype, Finset.univ_eq_attach,
      Finset.sum_congr rfl fun m _ ↦ by rw [mem_shellModes_iff.1 m.2],
      Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  have hsigma0 : Summable (fun p : Σ n : ℕ, {m : Fin d → ℤ // m ∈ shellModes d (K + 1 + n)} ↦
      g (maxNormInt p.2.1)) := (summable_sigma_of_nonneg fun _ ↦ hg _).2
    ⟨fun _ ↦ (hasSum_fintype _).summable, by simpa only [hfiber] using hsum⟩
  refine ⟨e.summable_iff.1 (hsigma0.congr fun _ ↦ rfl), ?_⟩
  rw [← e.tsum_eq, (tsum_congr fun _ ↦ rfl :
    (∑' p : Σ n : ℕ, {m : Fin d → ℤ // m ∈ shellModes d (K + 1 + n)}, g (maxNormInt (e p).1)) =
      ∑' p : Σ n : ℕ, {m : Fin d → ℤ // m ∈ shellModes d (K + 1 + n)}, g (maxNormInt p.2.1)),
    hsigma0.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
  exact tsum_congr hfiber

private def modesGtZeroEquivNeZero (d : ℕ) : modesGt d 0 ≃ {k : Fin d → ℤ // k ≠ 0} where
  toFun k := ⟨k.1, maxNormInt_pos_iff.1 (mem_modesGt_iff.1 k.2)⟩
  invFun k := ⟨k.1, mem_modesGt_iff.2 (maxNormInt_pos_iff.2 k.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private theorem lemma7_shell_tsum_eq {d s : ℕ} (hd : 0 < d) (hs : (d : ℝ) / 2 < (s : ℝ)) :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / ((1 + n : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) ∧
      (∀ n : ℕ, ((shellModes d (1 + n)).card : ℝ) * (1 / ((1 + n : ℕ) : ℝ) ^ (2 * s)) ≤
        ((3 : ℝ) ^ d - 1) * ((1 : ℝ) / ((1 + n : ℕ) : ℝ) ^ 2)) ∧
      Summable (fun n : ℕ ↦ ((shellModes d (1 + n)).card : ℝ) * (1 / ((1 + n : ℕ) : ℝ) ^ (2 * s))) ∧
      Summable (fun k : {k : Fin d → ℤ // k ≠ 0} ↦ 1 / (maxNormInt k.1 : ℝ) ^ (2 * s)) ∧
      (∑' k : {k : Fin d → ℤ // k ≠ 0}, 1 / (maxNormInt k.1 : ℝ) ^ (2 * s)) =
        ∑' n : ℕ, ((shellModes d (1 + n)).card : ℝ) * (1 / ((1 + n : ℕ) : ℝ) ^ (2 * s)) := by
  have hds : d < 2 * s := by exact_mod_cast (show (d : ℝ) < 2 * (s : ℝ) by linarith)
  have hzeta : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((1 + n : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have hshift := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero, sub_zero] at hshift
    exact hshift.congr_fun fun n ↦ by rw [add_comm 1 n]
  have h3_nn : (0 : ℝ) ≤ (3 : ℝ) ^ d - 1 := sub_nonneg.2 (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
  have hterm_le (n : ℕ) : ((shellModes d (1 + n)).card : ℝ) * (1 / ((1 + n : ℕ) : ℝ) ^ (2 * s)) ≤
      ((3 : ℝ) ^ d - 1) * ((1 : ℝ) / ((1 + n : ℕ) : ℝ) ^ 2) := by
    set j : ℕ := 1 + n; have hj_one : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    have hpow_le : (j : ℝ) ^ (d - 1) / (j : ℝ) ^ (2 * s) ≤ 1 / (j : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact pow_le_pow_right₀ hj_one (by omega)
    exact ((mul_le_mul_of_nonneg_right (card_shellModes_cast_le d (by omega))
      (by positivity)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hpow_le h3_nn)
  have hshell_sum := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le
    (hzeta.summable.mul_left ((3 : ℝ) ^ d - 1))
  obtain ⟨hsum_gt, htsum_gt⟩ := summable_and_tsum_modesGt_eq_shell_tsum d 0
    (g := fun j ↦ 1 / (j : ℝ) ^ (2 * s)) (fun _ ↦ by positivity)
    (by simpa only [zero_add] using hshell_sum)
  refine ⟨hzeta, hterm_le, hshell_sum, (modesGtZeroEquivNeZero d).summable_iff.1 hsum_gt, ?_⟩
  rw [← (modesGtZeroEquivNeZero d).tsum_eq, (tsum_congr fun _ ↦ rfl :
    (∑' c : modesGt d 0, 1 / (maxNormInt ((modesGtZeroEquivNeZero d c).1) : ℝ) ^ (2 * s)) =
      ∑' m : modesGt d 0, 1 / (maxNormInt m.1 : ℝ) ^ (2 * s))]
  simpa only [zero_add] using htsum_gt

/-- Summability and repaired bound `∑' k ≠ 0, 1 / |k|_∞^{2s} ≤ π^2 (3^d - 1) / 6` (`d / 2 < s`). -/
theorem lemma7_lattice_sum_repaired {d s : ℕ} (hs : (d : ℝ) / 2 < (s : ℝ)) :
    Summable (fun k : {k : Fin d → ℤ // k ≠ 0} ↦ 1 / (maxNormInt k.1 : ℝ) ^ (2 * s)) ∧
      (∑' k : {k : Fin d → ℤ // k ≠ 0}, 1 / (maxNormInt k.1 : ℝ) ^ (2 * s)) ≤
        Real.pi ^ 2 * ((3 : ℝ) ^ d - 1) / 6 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : IsEmpty {k : Fin 0 → ℤ // k ≠ 0} := ⟨fun k ↦ k.2 (Subsingleton.elim k.1 0)⟩; simp
  · obtain ⟨hzeta, hterm_le, hshell_sum, hsum_ne, htsum_eq⟩ := lemma7_shell_tsum_eq hd hs
    exact ⟨hsum_ne, htsum_eq ▸ (hshell_sum.tsum_le_tsum hterm_le
      (hzeta.summable.mul_left _)).trans_eq (by rw [tsum_mul_left, hzeta.tsum_eq]; ring)⟩

/-- Counterexample at `d = 3, s = 2` (`3 / 2 < 2`) to the unscaled bound `π^2 * 3^{d - 2}`. -/
theorem counterexample_lemma7_unscaled_d3_s2 :
    Real.pi ^ 2 * (3 : ℝ) ^ (3 - 2) <
      ∑' k : {k : Fin 3 → ℤ // k ≠ 0}, 1 / (maxNormInt k.1 : ℝ) ^ (2 * 2) := by
  obtain ⟨-, -, hshell_sum, -, htsum_eq⟩ :=
    lemma7_shell_tsum_eq (d := 3) (s := 2) (by decide) (by norm_num)
  rw [htsum_eq]; have hfin := hshell_sum.sum_le_tsum ({0, 1} : Finset ℕ) (fun _ _ ↦ by positivity)
  have hc1 : (shellModes 3 1).card = 26 := by rw [card_shellModes 3 (by omega)]; norm_num
  have hc2 : (shellModes 3 2).card = 98 := by rw [card_shellModes 3 (by omega)]; norm_num
  have hval : (∑ n ∈ ({0, 1} : Finset ℕ),
      ((shellModes 3 (1 + n)).card : ℝ) * (1 / ((1 + n : ℕ) : ℝ) ^ (2 * 2))) = 257 / 8 := by
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]; simp only [Nat.reduceAdd, hc1, hc2]; norm_num
  exact (show Real.pi ^ 2 * (3 : ℝ) ^ (3 - 2) < 257 / 8 by
    nlinarith [Real.pi_lt_d2, Real.pi_pos]).trans_le (hval ▸ hfin)

/-! ### 3. High-Frequency $\ell^1$ Tail Bound and Continuous Pointwise Evaluation -/

private theorem summable_and_tsum_inv_pow_tail {K q : ℕ} (hK : 0 < K) (hq : 0 < q) :
    Summable (fun n : ℕ ↦ 1 / ((K + 1 + n : ℕ) : ℝ) ^ (q + 1)) ∧
      (∑' n : ℕ, 1 / ((K + 1 + n : ℕ) : ℝ) ^ (q + 1)) ≤ 1 / ((q : ℝ) * (K : ℝ) ^ q) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
  have hterm (n : ℕ) : 1 / ((K + 1 + n : ℕ) : ℝ) ^ (q + 1) ≤
      (q : ℝ)⁻¹ * (1 / ((K + n : ℕ) : ℝ) ^ q - 1 / ((K + (n + 1) : ℕ) : ℝ) ^ q) := by
    set x : ℝ := ((K + n : ℕ) : ℝ)⁻¹; set y : ℝ := ((K + (n + 1) : ℕ) : ℝ)⁻¹
    have hx_pos : (0 : ℝ) < ((K + n : ℕ) : ℝ) := by positivity
    have hy_pos : 0 < y := inv_pos.2 (by positivity)
    have hyx : y ≤ x := inv_anti₀ hx_pos (by exact_mod_cast Nat.le_succ (K + n))
    have hxy : x - y = x * y := by
      dsimp only [x, y]; push_cast
      field_simp [hx_pos.ne', (by positivity : (K : ℝ) + (n : ℝ) + 1 ≠ 0)]; ring
    have hy2 : y ^ 2 ≤ x - y := by rw [hxy, sq]; exact mul_le_mul_of_nonneg_right hyx hy_pos.le
    have hsum_le : (q : ℝ) * y ^ (q - 1) ≤ ∑ i ∈ Finset.range q, x ^ i * y ^ (q - 1 - i) := by
      rw [show (q : ℝ) * y ^ (q - 1) = ∑ _ ∈ Finset.range q, y ^ (q - 1) by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
      refine Finset.sum_le_sum fun i hi ↦ ?_; have hiq := Finset.mem_range.1 hi
      rw [show y ^ (q - 1) = y ^ i * y ^ (q - 1 - i) by rw [← pow_add]; congr 1; omega]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy_pos.le hyx i) (by positivity)
    have hq_le : (q : ℝ) * y ^ (q + 1) ≤ x ^ q - y ^ q := by
      rw [← geom_sum₂_mul x y q, show (q : ℝ) * y ^ (q + 1) = ((q : ℝ) * y ^ (q - 1)) * y ^ 2 by
        rw [mul_assoc, ← pow_add]; congr 2; omega]
      exact mul_le_mul hsum_le hy2 (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    rw [show 1 / ((K + 1 + n : ℕ) : ℝ) ^ (q + 1) = y ^ (q + 1) by
        dsimp only [y]; rw [one_div, inv_pow, show K + 1 + n = K + (n + 1) by omega],
      show 1 / ((K + n : ℕ) : ℝ) ^ q = x ^ q by dsimp only [x]; rw [one_div, inv_pow],
      show 1 / ((K + (n + 1) : ℕ) : ℝ) ^ q = y ^ q by dsimp only [y]; rw [one_div, inv_pow]]
    exact (le_inv_mul_iff₀ hq_pos).2 hq_le
  have hpart (M : ℕ) : (∑ n ∈ Finset.range M, 1 / ((K + 1 + n : ℕ) : ℝ) ^ (q + 1)) ≤
      1 / ((q : ℝ) * (K : ℝ) ^ q) := (Finset.sum_le_sum fun n _ ↦ hterm n).trans <| by
    rw [← Finset.mul_sum, Finset.sum_range_sub' fun n ↦ 1 / ((K + n : ℕ) : ℝ) ^ q, add_zero]
    exact (mul_le_mul_of_nonneg_left (sub_le_self (1 / (K : ℝ) ^ q) (by positivity))
      (inv_nonneg.2 hq_pos.le)).trans_eq (by ring)
  have hsum := summable_of_sum_range_le (fun _ ↦ by positivity) hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

private theorem summable_and_tsum_inv_maxNormInt_tail {d s K : ℕ}
    (hs : (d : ℝ) / 2 < (s : ℝ)) (hK : 0 < K) :
    Summable (fun m : modesGt d K ↦ 1 / (maxNormInt m.1 : ℝ) ^ (2 * s)) ∧
      (∑' m : modesGt d K, 1 / (maxNormInt m.1 : ℝ) ^ (2 * s)) ≤
        (3 : ℝ) ^ d / ((2 * (s : ℝ) - (d : ℝ)) * (K : ℝ) ^ (2 * s - d)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : IsEmpty (modesGt 0 K) := ⟨fun m ↦ by
      have hm := mem_modesGt_iff.1 m.2; rw [Subsingleton.elim m.1 0, maxNormInt_zero] at hm; omega⟩
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
    have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
    simp only [tsum_empty, summable_empty, Nat.cast_zero, sub_zero, true_and]; positivity
  · have hds : d < 2 * s := by exact_mod_cast (show (d : ℝ) < 2 * (s : ℝ) by linarith)
    set q : ℕ := 2 * s - d
    obtain ⟨htail_sum, htail_le⟩ := summable_and_tsum_inv_pow_tail hK (by omega : 0 < q)
    have hterm_le (n : ℕ) :
        ((shellModes d (K + 1 + n)).card : ℝ) * (1 / ((K + 1 + n : ℕ) : ℝ) ^ (2 * s)) ≤
          (3 : ℝ) ^ d * (1 / ((K + 1 + n : ℕ) : ℝ) ^ (q + 1)) := by
      set j : ℕ := K + 1 + n
      have hcard := (card_shellModes_cast_le d (j := j) (by omega)).trans
        (mul_le_mul_of_nonneg_right (sub_le_self ((3 : ℝ) ^ d) zero_le_one) (by positivity))
      have hpow_eq : (j : ℝ) ^ (d - 1) * (1 / (j : ℝ) ^ (2 * s)) = 1 / (j : ℝ) ^ (q + 1) := by
        rw [show 2 * s = (d - 1) + (q + 1) by omega, pow_add]
        field_simp [(by positivity : (j : ℝ) ≠ 0)]
      exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by rw [mul_assoc, hpow_eq])
    have hshell_sum :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le (htail_sum.mul_left ((3 : ℝ) ^ d))
    obtain ⟨hsum_gt, htsum_gt⟩ := summable_and_tsum_modesGt_eq_shell_tsum d K
      (g := fun j ↦ 1 / (j : ℝ) ^ (2 * s)) (fun _ ↦ by positivity) hshell_sum
    have hq_cast : (q : ℝ) = 2 * (s : ℝ) - (d : ℝ) := by
      dsimp [q]; rw [Nat.cast_sub hds.le]; push_cast; rfl
    exact ⟨hsum_gt, htsum_gt ▸ (hshell_sum.tsum_le_tsum hterm_le
      (htail_sum.mul_left ((3 : ℝ) ^ d))).trans
      ((tsum_mul_left.trans_le (mul_le_mul_of_nonneg_left htail_le (by positivity))).trans_eq
        (by rw [hq_cast]; ring))⟩

/-- High-frequency $\ell^1$ Fourier tail summability and bound (`d / 2 < s`, `‖u‖ ≤ B`, `0 < K`). -/
theorem lemma4_high_freq_l1_tail_le {d s K : ℕ} (hs : (d : ℝ) / 2 < (s : ℝ))
    {u : SobolevTorus d s} {B : ℝ} (hu : ‖u‖ ≤ B) (hK : 0 < K) :
    Summable (fun m : modesGt d K ↦ ‖realFourierCoeff u.toL2 m.1‖) ∧
      (∑' m : modesGt d K, ‖realFourierCoeff u.toL2 m.1‖) ≤
        B * Real.sqrt ((3 : ℝ) ^ d / ((2 * (s : ℝ) - (d : ℝ)) * (K : ℝ) ^ (2 * s - d))) := by
  obtain ⟨hb_sum, hb_le⟩ := summable_and_tsum_inv_maxNormInt_tail hs hK
  have ha_sum := (summable_maxNorm_mul_fourier_sq u).comp_injective
    (Subtype.val_injective (p := (· ∈ modesGt d K)))
  have ha_le := (tsum_subtype_le_tsum (modesGt d K) (summable_maxNorm_mul_fourier_sq u)
    (fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _))).trans (lemma2_fourier_weighted_tsum_le hu).2
  set C : ℝ := (3 : ℝ) ^ d / ((2 * (s : ℝ) - (d : ℝ)) * (K : ℝ) ^ (2 * s - d))
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  have hC_nn : 0 ≤ C := div_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))
  have hfin (F : Finset (modesGt d K)) :
      (∑ m ∈ F, ‖realFourierCoeff u.toL2 m.1‖) ≤ B * Real.sqrt C := by
    let a : modesGt d K → ℝ := fun m ↦ (maxNormInt m.1 : ℝ) ^ s * ‖realFourierCoeff u.toL2 m.1‖
    let b : modesGt d K → ℝ := fun m ↦ ((maxNormInt m.1 : ℝ) ^ s)⁻¹
    have hab (m : modesGt d K) : a m * b m = ‖realFourierCoeff u.toL2 m.1‖ := by
      have hm_pos : (0 : ℝ) < (maxNormInt m.1 : ℝ) :=
        by exact_mod_cast (hK.trans (mem_modesGt_iff.1 m.2))
      dsimp [a, b]; field_simp [(pow_pos hm_pos s).ne']
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq F a b
    simp_rw [hab, show ∀ m, (a m) ^ 2 = (maxNormInt m.1 : ℝ) ^ (2 * s) *
        ‖realFourierCoeff u.toL2 m.1‖ ^ 2 from fun m ↦ by dsimp [a]; rw [mul_pow, ← pow_mul]; ring,
      show ∀ m, (b m) ^ 2 = 1 / (maxNormInt m.1 : ℝ) ^ (2 * s) from fun m ↦ by
        dsimp [b]; rw [inv_pow, ← pow_mul, mul_comm s 2, one_div]] at hcs
    have hsum_a :=
      (ha_sum.sum_le_tsum F fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _)).trans ha_le
    have hsum_b := (hb_sum.sum_le_tsum F fun _ _ ↦ by positivity).trans hb_le
    have hprod : (∑ m ∈ F, ‖realFourierCoeff u.toL2 m.1‖) ^ 2 ≤ (B * Real.sqrt C) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC_nn]
      exact hcs.trans
        (mul_le_mul hsum_a hsum_b (Finset.sum_nonneg fun _ _ ↦ by positivity) (sq_nonneg _))
    nlinarith [mul_nonneg ((norm_nonneg u).trans hu) (Real.sqrt_nonneg C),
      Finset.sum_nonneg (s := F) fun m _ ↦ norm_nonneg (realFourierCoeff u.toL2 m.1)]
  have hsum := summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- Every `u : SobolevTorus d s` with `d / 2 < s` has absolutely summable Fourier coefficients. -/
theorem summable_norm_realFourierCoeff {d s : ℕ} (hs : (d : ℝ) / 2 < (s : ℝ))
    (u : SobolevTorus d s) : Summable fun m : Fin d → ℤ ↦ ‖realFourierCoeff u.toL2 m‖ := by
  have hind_gt : Summable ((modesGt d 1).indicator fun m ↦ ‖realFourierCoeff u.toL2 m‖) :=
    (summable_subtype_iff_indicator).1 (lemma4_high_freq_l1_tail_le hs le_rfl zero_lt_one).1
  have hind_le : Summable (((modesLe d 1 : Set (Fin d → ℤ))).indicator fun m ↦
      ‖realFourierCoeff u.toL2 m‖) :=
    summable_of_ne_finset_zero (s := modesLe d 1) fun _ hm ↦ Set.indicator_of_notMem hm _
  refine (hind_le.add hind_gt).congr fun m ↦ ?_
  rw [modesGt_eq_compl_modesLe]; by_cases hm : m ∈ modesLe d 1 <;> simp [Set.indicator, hm]

namespace SobolevTorus

/-- Unconditional continuity of `u.eval` on `UnitAddTorus (Fin d)` when `d / 2 < s`. -/
theorem continuous_eval {d s : ℕ} (hs : (d : ℝ) / 2 < (s : ℝ)) (u : SobolevTorus d s) :
    Continuous u.eval := (u.hasSum_eval_of_summable (summable_norm_realFourierCoeff hs u)).1

/-- Unconditional pointwise real Fourier series expansion of `u.eval x` when `d / 2 < s`. -/
theorem hasSum_eval_re {d s : ℕ} (hs : (d : ℝ) / 2 < (s : ℝ)) (u : SobolevTorus d s)
    (x : UnitAddTorus (Fin d)) :
    HasSum (fun m : Fin d → ℤ ↦ (realFourierCoeff u.toL2 m * mFourier m x).re) (u.eval x) :=
  (u.hasSum_eval_of_summable (summable_norm_realFourierCoeff hs u)).2.1 x

/-- Unconditional pointwise complex Fourier series expansion of `u.eval x` when `d / 2 < s`. -/
theorem hasSum_eval {d s : ℕ} (hs : (d : ℝ) / 2 < (s : ℝ)) (u : SobolevTorus d s)
    (x : UnitAddTorus (Fin d)) :
    HasSum (fun m : Fin d → ℤ ↦ realFourierCoeff u.toL2 m * mFourier m x) ((u.eval x : ℝ) : ℂ) :=
  (u.hasSum_eval_of_summable (summable_norm_realFourierCoeff hs u)).2.2 x

/-- Continuous linear pointwise evaluation `u ↦ u.eval x` on `SobolevTorus d s` (`d / 2 < s`). -/
def evalCLM {d s : ℕ} (hs : (d : ℝ) / 2 < (s : ℝ)) (x : UnitAddTorus (Fin d)) :
    SobolevTorus d s →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.eval x
      map_add' := fun u v ↦ (hasSum_eval_re hs (u + v) x).unique <|
        ((hasSum_eval_re hs u x).add (hasSum_eval_re hs v x)).congr_fun fun m ↦ by
          rw [toL2_add, realFourierCoeff_add, add_mul, Complex.add_re]
      map_smul' := fun c u ↦ (hasSum_eval_re hs (c • u) x).unique <|
        ((hasSum_eval_re hs u x).const_smul c).congr_fun fun m ↦ by
          rw [toL2_smul, realFourierCoeff_smul, mul_assoc, Complex.re_ofReal_mul, smul_eq_mul] }
    (((modesLe d 1).card : ℝ) + Real.sqrt ((3 : ℝ) ^ d / (2 * (s : ℝ) - (d : ℝ))))
    (fun u ↦ by
      have hsum_norm := summable_norm_realFourierCoeff hs u
      have hnorm_le : ‖u.eval x‖ ≤ ∑' m : Fin d → ℤ, ‖realFourierCoeff u.toL2 m‖ :=
        (hasSum_eval_re hs u x).norm_le_of_bounded hsum_norm.hasSum fun m ↦ by
          rw [Real.norm_eq_abs]; refine (Complex.abs_re_le_norm _).trans ?_; rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left (((mFourier m).norm_coe_le_norm x).trans_eq
            mFourier_norm) (norm_nonneg _)).trans_eq (mul_one _)
      have hfun (m : Fin d → ℤ) : ‖realFourierCoeff u.toL2 m‖ =
          ((modesLe d 1 : Set (Fin d → ℤ)).indicator (fun k ↦ ‖realFourierCoeff u.toL2 k‖) m) +
            ((modesGt d 1).indicator (fun k ↦ ‖realFourierCoeff u.toL2 k‖) m) := by
        rw [modesGt_eq_compl_modesLe]; by_cases hm : m ∈ modesLe d 1 <;> simp [Set.indicator, hm]
      have hsplit : (∑' m : Fin d → ℤ, ‖realFourierCoeff u.toL2 m‖) =
          (∑ m ∈ modesLe d 1, ‖realFourierCoeff u.toL2 m‖) +
            ∑' m : modesGt d 1, ‖realFourierCoeff u.toL2 m.1‖ := by
        rw [tsum_congr hfun, (hsum_norm.indicator _).tsum_add (hsum_norm.indicator _),
          ← tsum_subtype (modesLe d 1 : Set (Fin d → ℤ)) (fun k ↦ ‖realFourierCoeff u.toL2 k‖),
          ← tsum_subtype (modesGt d 1) (fun k ↦ ‖realFourierCoeff u.toL2 k‖),
          tsum_fintype, Finset.univ_eq_attach]
        simp only [Finset.coe_sort_coe]
        rw [Finset.sum_attach (modesLe d 1) (fun k ↦ ‖realFourierCoeff u.toL2 k‖)]
      have hlow := (Finset.sum_le_sum (s := modesLe d 1) fun m _ ↦
        (norm_realFourierCoeff_le u.toL2 m).trans u.norm_toL2_le).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
      have hhigh := (lemma4_high_freq_l1_tail_le hs (u := u) le_rfl zero_lt_one).2
      rw [Nat.cast_one, one_pow, mul_one] at hhigh; change ‖u.eval x‖ ≤ _
      linarith [hnorm_le, hsplit, hlow, hhigh,
        show (((modesLe d 1).card : ℝ) +
          Real.sqrt ((3 : ℝ) ^ d / (2 * (s : ℝ) - (d : ℝ)))) * ‖u‖ =
          ((modesLe d 1).card : ℝ) * ‖u‖ +
            ‖u‖ * Real.sqrt ((3 : ℝ) ^ d / (2 * (s : ℝ) - (d : ℝ))) by ring])

@[simp] theorem evalCLM_apply {d s : ℕ} (hs : (d : ℝ) / 2 < (s : ℝ)) (x : UnitAddTorus (Fin d))
    (u : SobolevTorus d s) : evalCLM hs x u = u.eval x := by rfl

end SobolevTorus

/-- Continuity of grid evaluation `u ↦ gridValues N u.eval` on `SobolevTorus d s` (`d / 2 < s`). -/
theorem continuous_gridValues_eval {d s : ℕ} (hs : (d : ℝ) / 2 < (s : ℝ)) (N : ℕ) :
    Continuous (fun u : SobolevTorus d s ↦ gridValues N u.eval) :=
  continuous_pi fun j ↦ (show (fun u : SobolevTorus d s ↦ gridValues N u.eval j) =
      ⇑(SobolevTorus.evalCLM hs (gridPoint j)) from funext fun _ ↦ by simp) ▸
    (SobolevTorus.evalCLM hs (gridPoint j)).continuous

/-- Borel measurability of `u ↦ gridValues N u.eval` on `SobolevTorus d s` when `d / 2 < s`. -/
theorem measurable_gridValues_eval {d s : ℕ} (hs : (d : ℝ) / 2 < (s : ℝ)) (N : ℕ) :
    Measurable (fun u : SobolevTorus d s ↦ gridValues N u.eval) :=
  (continuous_gridValues_eval hs N).measurable

/-- Borel measurability of `dftModeEstimator` on `SobolevTorus d s × SobolevTorus d s` samples. -/
theorem measurable_dftModeEstimator_sobolev {d s n N : ℕ} (hs : (d : ℝ) / 2 < (s : ℝ))
    (C : ℝ) (m : Fin d → ℤ) :
    Measurable (fun S : Fin n → SobolevTorus d s × SobolevTorus d s ↦
      dftModeEstimator C (fun i ↦ gridValues N (S i).1.eval)
        (fun i ↦ gridValues N (S i).2.eval) m) :=
  (measurable_dftModeEstimator C m).comp
    (((continuous_pi fun i ↦ (continuous_gridValues_eval hs N).comp
      (continuous_fst.comp (continuous_apply i))).prodMk
      (continuous_pi fun i ↦ (continuous_gridValues_eval hs N).comp
        (continuous_snd.comp (continuous_apply i)))).measurable)

/-- Borel measurability of `S ↦ popRisk μ (dftLeastSquaresEstimator K N C S)` for `d / 2 < s`. -/
theorem measurable_popRisk_dftLeastSquaresEstimator {d s n K N : ℕ} (hs : (d : ℝ) / 2 < (s : ℝ))
    (C : ℝ) (μ : Measure (SobolevTorus d s × SobolevTorus d s)) [SFinite μ] :
    Measurable (fun S : Fin n → SobolevTorus d s × SobolevTorus d s ↦
      popRisk μ (dftLeastSquaresEstimator K N C S)) := by
  let Ω := (Fin n → SobolevTorus d s × SobolevTorus d s) × (SobolevTorus d s × SobolevTorus d s)
  have hsum_sm : StronglyMeasurable (fun q : Ω ↦ ∑ m ∈ modesLe d K,
      (dftModeEstimator C (fun i ↦ gridValues N (q.1 i).1.eval)
        (fun i ↦ gridValues N (q.1 i).2.eval) m * realFourierCoeff q.2.1.toL2 m) •
        fourierModeL2 m) := by
    rw [show (fun q : Ω ↦ ∑ m ∈ modesLe d K,
          (dftModeEstimator C (fun i ↦ gridValues N (q.1 i).1.eval)
            (fun i ↦ gridValues N (q.1 i).2.eval) m * realFourierCoeff q.2.1.toL2 m) •
            fourierModeL2 m) =
        ∑ m ∈ modesLe d K, fun q : Ω ↦
          (dftModeEstimator C (fun i ↦ gridValues N (q.1 i).1.eval)
            (fun i ↦ gridValues N (q.1 i).2.eval) m * realFourierCoeff q.2.1.toL2 m) •
            fourierModeL2 m by ext q; simp]
    refine Finset.stronglyMeasurable_sum (modesLe d K)
      (f := fun m (q : Ω) ↦ (dftModeEstimator C (fun i ↦ gridValues N (q.1 i).1.eval)
        (fun i ↦ gridValues N (q.1 i).2.eval) m * realFourierCoeff q.2.1.toL2 m) •
        fourierModeL2 m) fun m _ ↦ ?_
    have hm1 : StronglyMeasurable (fun q : Ω ↦
        dftModeEstimator C (fun i ↦ gridValues N (q.1 i).1.eval)
          (fun i ↦ gridValues N (q.1 i).2.eval) m) :=
      ((measurable_dftModeEstimator_sobolev (n := n) (N := N) hs C m).comp
        measurable_fst).stronglyMeasurable
    have hm2 : StronglyMeasurable (fun q : Ω ↦ realFourierCoeff q.2.1.toL2 m) :=
      ((show (fun q : Ω ↦ realFourierCoeff q.2.1.toL2 m) =
          ⇑((realFourierCoeffCLM m).comp (SobolevTorus.toL2CLM (d := d) (s := s))) ∘
            Prod.fst ∘ Prod.snd from funext fun _ ↦ by simp) ▸
        ((realFourierCoeffCLM m).comp SobolevTorus.toL2CLM).continuous.comp
          (continuous_fst.comp continuous_snd)).stronglyMeasurable
    exact (continuous_id.smul
      (continuous_const : Continuous fun _ : ℂ ↦ fourierModeL2 m)).comp_stronglyMeasurable
      (hm1.mul hm2)
  have hw_sm : StronglyMeasurable (fun q : Ω ↦ realToComplexL2 q.2.2.toL2) :=
    ((show (fun q : Ω ↦ realToComplexL2 q.2.2.toL2) =
        ⇑(realToComplexCLM.comp (SobolevTorus.toL2CLM (d := d) (s := s))) ∘
          Prod.snd ∘ Prod.snd from funext fun _ ↦ by simp) ▸
      (realToComplexCLM.comp SobolevTorus.toL2CLM).continuous.comp
        (continuous_snd.comp continuous_snd)).stronglyMeasurable
  have hjoint : StronglyMeasurable (Function.uncurry
      fun (S : Fin n → SobolevTorus d s × SobolevTorus d s)
        (p : SobolevTorus d s × SobolevTorus d s) ↦
          ‖dftLeastSquaresEstimator K N C S p.1.toL2 - realToComplexL2 p.2.toL2‖ ^ 2) := by
    rw [show (Function.uncurry fun (S : Fin n → SobolevTorus d s × SobolevTorus d s)
          (p : SobolevTorus d s × SobolevTorus d s) ↦
            ‖dftLeastSquaresEstimator K N C S p.1.toL2 - realToComplexL2 p.2.toL2‖ ^ 2) =
        (fun x : L2ComplexTorus d ↦ ‖x‖ ^ 2) ∘ fun q : Ω ↦
          (∑ m ∈ modesLe d K, (dftModeEstimator C (fun i ↦ gridValues N (q.1 i).1.eval)
            (fun i ↦ gridValues N (q.1 i).2.eval) m * realFourierCoeff q.2.1.toL2 m) •
            fourierModeL2 m) - realToComplexL2 q.2.2.toL2 by
      ext ⟨S, p⟩; dsimp only [Function.uncurry, Function.comp_apply]
      rw [dftLeastSquaresEstimator_def, truncatedFourierOp_apply]]
    exact (continuous_norm.pow 2).comp_stronglyMeasurable (hsum_sm.sub hw_sm)
  rw [funext fun S ↦ popRisk_def μ _]; exact (hjoint.integral_prod_right (ν := μ)).measurable

/-! ### 4. Grid Character Orthogonality and Discrete Fourier Aliasing -/

private theorem grid_character_sum_one_dim {N : ℕ} (hN : 0 < N) (q : ℤ) :
    (N : ℂ)⁻¹ * (∑ r : Fin N, Complex.exp (2 * Real.pi * I * (q : ℂ) * ((r : ℕ) : ℂ) / (N : ℂ))) =
      if (N : ℤ) ∣ q then 1 else 0 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  let ζ : ℂ := Complex.exp (2 * Real.pi * I * (q : ℂ) / (N : ℂ))
  have hpow (r : ℕ) : Complex.exp (2 * Real.pi * I * (q : ℂ) * (r : ℂ) / (N : ℂ)) = ζ ^ r := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hpow, Fin.sum_univ_eq_sum_range (fun r ↦ ζ ^ r)]
  by_cases hdvd : (N : ℤ) ∣ q
  · simp only [hdvd, ↓reduceIte]; rcases hdvd with ⟨t, rfl⟩
    have hζ1 : ζ = 1 := by
      dsimp [ζ]; rw [show 2 * Real.pi * I * (((N : ℤ) * t : ℤ) : ℂ) / (N : ℂ) =
        (t : ℂ) * (2 * Real.pi * I) by push_cast; field_simp [hN_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I t
    simp [hζ1, hN_ne]
  · simp only [hdvd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := fun hζ1 ↦ by
      rcases Complex.exp_eq_one_iff.1 hζ1 with ⟨t, ht⟩
      have h2pi_ne : (2 * Real.pi * I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero
      have hqc : (q : ℂ) = ((N : ℤ) * t : ℤ) := by
        push_cast; exact mul_left_cancel₀ h2pi_ne (((div_eq_iff hN_ne).1 ht).trans (by ring))
      exact hdvd ⟨t, Int.cast_injective hqc⟩
    have hζN : ζ ^ N = 1 := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul,
        show (N : ℂ) * (2 * Real.pi * I * (q : ℂ) / (N : ℂ)) = (q : ℂ) * (2 * Real.pi * I) by
          field_simp [hN_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I q
    have hgeom := geom_sum_mul ζ N; rw [hζN, sub_self] at hgeom
    simp [(mul_eq_zero.1 hgeom).resolve_right (sub_ne_zero.2 hζ_ne)]

/-- Discrete character orthogonality on the $N$-uniform torus grid `G` for `0 < N`. -/
theorem lemma5_grid_character_orthogonality {d N : ℕ} (hN : 0 < N) (k m : Fin d → ℤ) :
    ((N : ℂ) ^ d)⁻¹ * (∑ j : Fin d → Fin N, mFourier (k - m) (gridPoint (N := N) j)) =
      if ∀ i : Fin d, (N : ℤ) ∣ (k i - m i) then 1 else 0 := by
  have hpoint (j : Fin d → Fin N) : mFourier (k - m) (gridPoint (N := N) j) =
      ∏ i : Fin d,
        Complex.exp (2 * Real.pi * I * ((k i - m i : ℤ) : ℂ) * ((j i : ℕ) : ℂ) / (N : ℂ)) := by
    rw [gridPoint_def, TauCeti.UnitAddTorus.mFourier_coe_apply, Finset.mul_sum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by congr 1; simp only [Pi.sub_apply]; push_cast; ring
  simp_rw [hpoint]
  rw [← Fintype.prod_sum (fun (i : Fin d) (r : Fin N) ↦
      Complex.exp (2 * Real.pi * I * ((k i - m i : ℤ) : ℂ) * ((r : ℕ) : ℂ) / (N : ℂ))),
    show ((N : ℂ) ^ d)⁻¹ = ∏ _ : Fin d, (N : ℂ)⁻¹ by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow],
    ← Finset.prod_mul_distrib]
  simp_rw [grid_character_sum_one_dim hN]
  by_cases hall : ∀ i : Fin d, (N : ℤ) ∣ (k i - m i)
  · simp [hall]
  · simp only [hall, ↓reduceIte]; push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Exact discrete-to-continuous Fourier aliasing identity on the $N$-uniform grid (`0 < N`,
`d / 2 < s`). -/
theorem lemma6_dft_cft_aliasing_eq {d s N : ℕ} (hN : 0 < N) (hs : (d : ℝ) / 2 < (s : ℝ))
    (u : SobolevTorus d s) (m : Fin d → ℤ) :
    gridDFT (gridValues N u.eval) (-m) - realFourierCoeff u.toL2 m =
      ∑' ℓ : {ℓ : Fin d → ℤ // ℓ ≠ 0}, realFourierCoeff u.toL2 (m + N • ℓ.1) := by
  have hg_inj : Function.Injective (fun ℓ : Fin d → ℤ ↦ m + N • ℓ) := fun ℓ₁ ℓ₂ h ↦ by
    have hsmul : N • ℓ₁ = N • ℓ₂ := add_left_cancel h
    ext i; have hi := congrFun hsmul i; simp only [Pi.smul_apply, nsmul_eq_mul] at hi
    exact mul_left_cancel₀ (by omega : (N : ℤ) ≠ 0) hi
  have hpoint (j : Fin d → Fin N) :
      HasSum (fun k : Fin d → ℤ ↦ realFourierCoeff u.toL2 k * mFourier (k - m) (gridPoint j))
        ((u.eval (gridPoint j) : ℂ) * mFourier (-m) (gridPoint j)) :=
    ((SobolevTorus.hasSum_eval hs u (gridPoint j)).mul_right
      (mFourier (-m) (gridPoint j))).congr_fun fun k ↦ by
      rw [mul_assoc, ← mFourier_add, sub_eq_add_neg]
  have hdft_hasSum : HasSum (fun k : Fin d → ℤ ↦
      if ∀ i : Fin d, (N : ℤ) ∣ (k i - m i) then realFourierCoeff u.toL2 k else 0)
      (gridDFT (gridValues N u.eval) (-m)) := by
    rw [gridDFT_def]
    have hsum_j := (hasSum_sum fun j (_ : j ∈ Finset.univ) ↦ hpoint j).mul_left (((N : ℂ) ^ d)⁻¹)
    simp only [gridValues_apply]; refine hsum_j.congr_fun fun k ↦ ?_
    rw [← Finset.mul_sum, mul_left_comm (((N : ℂ) ^ d)⁻¹),
      lemma5_grid_character_orthogonality hN k m]
    split_ifs <;> ring
  have hrange : Set.range (fun ℓ : Fin d → ℤ ↦ m + N • ℓ) =
      {k : Fin d → ℤ | ∀ i : Fin d, (N : ℤ) ∣ (k i - m i)} := by
    ext k; simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, fun hk ↦ ⟨fun i ↦ (k i - m i) / (N : ℤ), funext fun i ↦ ?_⟩⟩
    · rintro ⟨ℓ, rfl⟩ i; exact ⟨ℓ i, by dsimp; ring⟩
    · dsimp; have hdvd := Int.mul_ediv_cancel' (hk i); omega
  have hdft_eq : gridDFT (gridValues N u.eval) (-m) =
      ∑' ℓ : Fin d → ℤ, realFourierCoeff u.toL2 (m + N • ℓ) := by
    rw [← hdft_hasSum.tsum_eq, ← tsum_range (fun k ↦ realFourierCoeff u.toL2 k) hg_inj,
      tsum_subtype _ (fun k ↦ realFourierCoeff u.toL2 k), hrange]
    exact tsum_congr fun k ↦ by
      by_cases hk : ∀ i : Fin d, (N : ℤ) ∣ (k i - m i) <;> simp [Set.indicator, hk]
  have hsum_alias : Summable (fun ℓ : Fin d → ℤ ↦ realFourierCoeff u.toL2 (m + N • ℓ)) :=
    ((summable_norm_realFourierCoeff hs u).comp_injective hg_inj).of_norm
  rw [hdft_eq, hsum_alias.tsum_eq_add_tsum_ite (0 : Fin d → ℤ), smul_zero, add_zero,
    add_sub_cancel_left]
  symm; change (∑' ℓ : ({ℓ : Fin d → ℤ | ℓ ≠ 0} : Set (Fin d → ℤ)),
      realFourierCoeff u.toL2 (m + N • ℓ.1)) = _
  rw [tsum_subtype ({ℓ : Fin d → ℤ | ℓ ≠ 0}) (fun ℓ ↦ realFourierCoeff u.toL2 (m + N • ℓ))]
  exact tsum_congr fun ℓ ↦ by by_cases hℓ : ℓ = 0 <;> simp [Set.indicator, hℓ]

/-- Discrete-to-continuous Fourier transform error bound on the $N$-uniform grid (`0 < N`,
`d / 2 < s`). -/
theorem lemma6_dft_cft_error_le {d s N : ℕ} (hN : 0 < N) (hs : (d : ℝ) / 2 < (s : ℝ))
    (u : SobolevTorus d s) (m : Fin d → ℤ) :
    ‖gridDFT (gridValues N u.eval) (-m) - realFourierCoeff u.toL2 m‖ ≤
      ‖∑' ℓ : {ℓ : Fin d → ℤ // ℓ ≠ 0}, realFourierCoeff u.toL2 (m + N • ℓ.1)‖ :=
  le_of_eq (congrArg norm (lemma6_dft_cft_aliasing_eq hN hs u m))

end Papers.arxiv_2408_09004
