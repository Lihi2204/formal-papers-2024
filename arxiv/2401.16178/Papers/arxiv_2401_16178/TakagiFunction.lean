/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenka Ptackova, Franco Vivaldi, "Bezier
   curves and the Takagi function", arXiv:2401.16178, https://arxiv.org/abs/2401.16178, DOI:
   https://doi.org/10.1016/j.bulsci.2024.103543. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.TakagiFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# The Takagi Function, Dyadic Coding, and Linearization of Complex Bézier Orbits

This module develops the Takagi function and its complex graph, canonical binary coding of `[0, 1]`,
the dyadic Takagi increment identity, and symbolic orbit polynomials and limiting power series for
the two-point complex de Casteljau IFS at $t = \frac{1}{2} + i\beta$, in Lean with standard axioms.

## Main declarations
* `Papers.arxiv_2401_16178.takagi`, `Papers.arxiv_2401_16178.takagiCurve`,
  `Papers.arxiv_2401_16178.BinSeq`, `Papers.arxiv_2401_16178.binVal`,
  `Papers.arxiv_2401_16178.IsCanonicalBinSeq`, `Papers.arxiv_2401_16178.binDigits`,
  `Papers.arxiv_2401_16178.canonicalBinEquiv`, `Papers.arxiv_2401_16178.revPrefix`,
  `Papers.arxiv_2401_16178.binPrefixVal`, `Papers.arxiv_2401_16178.binOnesCount`,
  `Papers.arxiv_2401_16178.takagi_binPrefixVal_add_two_pow_inv`.
* `Papers.arxiv_2401_16178.linearBezierHomogMat`, `Papers.arxiv_2401_16178.linearBezierMap`,
  `Papers.arxiv_2401_16178.iteratedBezierHomogMat`, `Papers.arxiv_2401_16178.iteratedBezierMap`,
  `Papers.arxiv_2401_16178.bezierSlopeFactor`, `Papers.arxiv_2401_16178.bezierOrbitAt`,
  `Papers.arxiv_2401_16178.orbitPolyBeta`, `Papers.arxiv_2401_16178.stepCoeffReal`,
  `Papers.arxiv_2401_16178.stepCoeffComplex`, `Papers.arxiv_2401_16178.stepPolyBeta`.
* `Papers.arxiv_2401_16178.orbitCoeffSeq`, `Papers.arxiv_2401_16178.orbitCoeff`,
  `Papers.arxiv_2401_16178.abs_orbitCoeff_lt`, `Papers.arxiv_2401_16178.limitOrbit`,
  `Papers.arxiv_2401_16178.coeffFn`, `Papers.arxiv_2401_16178.bezierVectorField`,
  `Papers.arxiv_2401_16178.hasDerivAt_limitOrbit_zero`,
  `Papers.arxiv_2401_16178.bezierVectorField_eq`.

## Source correspondence
Section 4 (up to Theorem 4.1) of Lenka Ptáčková and Franco Vivaldi,
*Bézier curves and the Takagi function* (`arXiv:2401.16178v2`):
* Binary coding & curve:
  `Papers.arxiv_2401_16178.takagi`, `Papers.arxiv_2401_16178.takagi_eq_distToInt_add_half`,
  `Papers.arxiv_2401_16178.takagiCurve`, `Papers.arxiv_2401_16178.binVal`,
  `Papers.arxiv_2401_16178.canonicalBinEquiv`, `Papers.arxiv_2401_16178.binPrefixVal`,
  `Papers.arxiv_2401_16178.binOnesCount`, `Papers.arxiv_2401_16178.tendsto_binPrefixVal`,
  `Papers.arxiv_2401_16178.tendsto_binVal_revPrefix_zero_iff`.
* Orbit polynomials: `Papers.arxiv_2401_16178.linearBezierHomogMat_mulVec`,
  `Papers.arxiv_2401_16178.iteratedBezierHomogMat_mulVec`,
  `Papers.arxiv_2401_16178.iteratedBezierMap_eq`,
  `Papers.arxiv_2401_16178.orbitPolyBeta_eq_tsum`,
  `Papers.arxiv_2401_16178.orbitPolyBeta_re`, `Papers.arxiv_2401_16178.orbitPolyBeta_im`,
  `Papers.arxiv_2401_16178.orbitPolyBeta_succ`.
* Convergence & vector field: `Papers.arxiv_2401_16178.tendsto_orbitCoeffSeq`,
  `Papers.arxiv_2401_16178.abs_orbitCoeff_lt`, `Papers.arxiv_2401_16178.tendsto_orbitPolyBeta`,
  `Papers.arxiv_2401_16178.limitOrbit_binDigits_binVal`,
  `Papers.arxiv_2401_16178.takagi_binPrefixVal_add_two_pow_inv`,
  `Papers.arxiv_2401_16178.orbitCoeff_zero`, `Papers.arxiv_2401_16178.orbitCoeff_one`,
  `Papers.arxiv_2401_16178.bezierVectorField_eq`, `Papers.arxiv_2401_16178.coeffFn`.

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2401_16178
open Filter Set
open scoped BigOperators Matrix Topology
/-- Takagi function $\mathrm{T}(x) = \sum_{n=0}^{\infty} 2^{-n} d_{\mathbb{Z}}(2^n x)$. -/
noncomputable def takagi (x : ℝ) : ℝ := ∑' n : ℕ, Real.distToInt ((2 : ℝ) ^ n * x) / (2 : ℝ) ^ n
theorem takagi_def (x : ℝ) :
    takagi x = ∑' n : ℕ, Real.distToInt ((2 : ℝ) ^ n * x) / (2 : ℝ) ^ n := by
  unfold takagi; rfl
/-- Summability of the defining series of `takagi x` at every real point `x`. -/
theorem summable_takagi_term (x : ℝ) :
    Summable fun n : ℕ ↦ Real.distToInt ((2 : ℝ) ^ n * x) / (2 : ℝ) ^ n := by
  refine Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (Real.distToInt_nonneg _) (by positivity))
    (fun n ↦ ?_) summable_geometric_two; rw [one_div, inv_pow, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) ((Real.distToInt_le_half _).trans (by norm_num))
/-- Identification of `2 * takagi x` with `Real.takagiT 1 x`. -/
theorem two_mul_takagi (x : ℝ) : 2 * takagi x = Real.takagiT 1 x := by
  rw [takagi_def, Real.takagiT_def, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by rw [Real.rpow_one, mul_div_assoc]
/-- Identification of `takagi x` with `Real.takagiT 1 x / 2`. -/
theorem takagi_eq_half_takagiT_one (x : ℝ) : takagi x = Real.takagiT 1 x / 2 := by
  linarith [two_mul_takagi x]
/-- Continuity of the Takagi function on `ℝ`. -/
theorem continuous_takagi : Continuous takagi :=
  (funext takagi_eq_half_takagiT_one) ▸ (Real.continuous_takagiT zero_le_one).div_const 2
/-- Nonnegativity of `takagi x` for all `x : ℝ`. -/
theorem takagi_nonneg (x : ℝ) : 0 ≤ takagi x :=
  (takagi_eq_half_takagiT_one x).symm ▸ div_nonneg (Real.takagiT_nonneg 1 x) zero_le_two
@[simp] theorem takagi_zero : takagi 0 = 0 := by
  rw [takagi_eq_half_takagiT_one, Real.takagiT_zero zero_lt_one, zero_div]
@[simp] theorem takagi_one : takagi 1 = 0 := by
  rw [takagi_eq_half_takagiT_one, Real.takagiT_one zero_lt_one, zero_div]
/-- At `1 / 2`, the Takagi function takes the value `1 / 2`. -/
theorem takagi_half : takagi (1 / 2) = 1 / 2 := by
  rw [takagi_eq_half_takagiT_one, Real.takagiT_half zero_lt_one]
/-- Reflection symmetry `takagi (1 - x) = takagi x`. -/
theorem takagi_one_sub (x : ℝ) : takagi (1 - x) = takagi x := by
  rw [takagi_eq_half_takagiT_one, takagi_eq_half_takagiT_one, Real.takagiT_one_sub]
/-- Unit periodicity `takagi (x + 1) = takagi x`. -/
theorem takagi_periodic : Function.Periodic takagi 1 := fun x ↦ by
  rw [takagi_eq_half_takagiT_one, takagi_eq_half_takagiT_one, Real.takagiT_periodic 1 x]
/-- Dyadic self-similarity equation `takagi x = distToInt x + takagi (2 * x) / 2`. -/
theorem takagi_eq_distToInt_add_half (x : ℝ) :
    takagi x = Real.distToInt x + takagi (2 * x) / 2 := by
  have h := Real.takagiT_eq_add_half (zero_le_one : (0 : ℝ) ≤ 1) x
  rw [Real.rpow_one, ← two_mul_takagi x, ← two_mul_takagi (2 * x)] at h; linarith
/-- Takagi curve $\mathcal{T} = \{x + i\,\mathrm{T}(x) : x \in [0, 1]\} \subset \mathbb{C}$. -/
noncomputable def takagiCurve : Set ℂ :=
  (fun x : ℝ ↦ (x : ℂ) + Complex.I * (takagi x : ℂ)) '' Icc 0 1
@[simp] theorem mem_takagiCurve_iff {z : ℂ} :
    z ∈ takagiCurve ↔ ∃ x ∈ Icc (0 : ℝ) 1, (x : ℂ) + Complex.I * (takagi x : ℂ) = z := Iff.rfl
/-- Nonemptiness of the Takagi curve $\mathcal{T}$. -/
theorem takagiCurve_nonempty : takagiCurve.Nonempty := (nonempty_Icc.mpr zero_le_one).image _
/-- Compactness of the Takagi curve $\mathcal{T}$ in $\mathbb{C}$. -/
theorem isCompact_takagiCurve : IsCompact takagiCurve :=
  isCompact_Icc.image (Complex.continuous_ofReal.add
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_takagi)))
/-- Connectedness of the Takagi curve $\mathcal{T}$ in $\mathbb{C}$. -/
theorem isConnected_takagiCurve : IsConnected takagiCurve :=
  (isConnected_Icc zero_le_one).image _ (Complex.continuous_ofReal.add
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_takagi))).continuousOn
/-- Space $\Omega = \{0, 1\}^{\mathbb{N}}$ of infinite binary sequences indexed from `0`. -/
abbrev BinSeq : Type := ℕ → Fin 2
private lemma fin_two_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 :=
  (show (b : ℕ) = 0 ∨ (b : ℕ) = 1 by have := b.isLt; omega).imp Fin.ext Fin.ext
private lemma fin_two_coe_le_one (b : Fin 2) : (b : ℕ) ≤ 1 := by have := b.isLt; omega
/-- Real value $\pi(d) = \sum_{k=0}^{\infty} d_k / 2^{k + 1} \in [0, 1]$ of a binary sequence. -/
noncomputable def binVal (d : BinSeq) : ℝ := ∑' k : ℕ, ((d k : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)
theorem binVal_def (d : BinSeq) :
    binVal d = ∑' k : ℕ, ((d k : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := by unfold binVal; rfl
private lemma summable_one_div_two_pow_succ : Summable fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (k + 1) :=
  (funext fun k : ℕ ↦ by rw [one_div, one_div, inv_pow, pow_succ', mul_inv] :
    (fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (k + 1)) = fun k ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) ▸
      summable_geometric_two.mul_left _
private lemma tsum_one_div_two_pow_succ : (∑' k : ℕ, (1 : ℝ) / (2 : ℝ) ^ (k + 1)) = 1 := by
  rw [show (fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (k + 1)) = fun k ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k from
    funext fun k ↦ by rw [one_div, one_div, inv_pow, pow_succ', mul_inv],
    tsum_mul_left, tsum_geometric_two]; norm_num
/-- Summability of the binary-expansion series for every `d : BinSeq`. -/
theorem summable_binVal_term (d : BinSeq) :
    Summable fun k : ℕ ↦ ((d k : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) :=
  Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (by positivity))
    (fun k ↦ by gcongr; exact_mod_cast fin_two_coe_le_one (d k)) summable_one_div_two_pow_succ
/-- Every binary sequence evaluates to a point of `[0, 1]`. -/
theorem binVal_mem_Icc (d : BinSeq) : binVal d ∈ Icc (0 : ℝ) 1 :=
  ⟨tsum_nonneg fun _ ↦ div_nonneg (Nat.cast_nonneg _) (by positivity),
    tsum_one_div_two_pow_succ ▸ (summable_binVal_term d).tsum_le_tsum
      (fun k ↦ by gcongr; exact_mod_cast fin_two_coe_le_one (d k)) summable_one_div_two_pow_succ⟩
/-- The all-zeros sequence evaluates to `0`. -/
theorem binVal_zero : binVal (fun _ ↦ 0) = 0 := by simp [binVal]
/-- The all-ones sequence evaluates to `1`. -/
theorem binVal_one : binVal (fun _ ↦ 1) = 1 := by simpa [binVal] using tsum_one_div_two_pow_succ
/-- Left-shift relation $\pi(\sigma(d)) = 2 \pi(d) - d_0$ for binary evaluations. -/
theorem binVal_shift (d : BinSeq) : binVal (fun k ↦ d (k + 1)) = 2 * binVal d - (d 0 : ℕ) := by
  have hsplit := (summable_binVal_term d).tsum_eq_zero_add
  rw [← binVal_def, show (∑' k : ℕ, ((d (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1 + 1)) =
      binVal (fun k ↦ d (k + 1)) / 2 by
    rw [binVal_def, ← tsum_div_const]; exact tsum_congr fun _ ↦ by rw [pow_succ, div_div]] at hsplit
  norm_num at hsplit; linarith
/-- Dyadic prefix value $r_n^{(d)} = \sum_{k=0}^{n - 1} d_k / 2^{k + 1}$. -/
noncomputable def binPrefixVal (d : BinSeq) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ((d k : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)
theorem binPrefixVal_def (d : BinSeq) (n : ℕ) :
    binPrefixVal d n = ∑ k ∈ Finset.range n, ((d k : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := by
  unfold binPrefixVal; rfl
@[simp] theorem binPrefixVal_zero (d : BinSeq) : binPrefixVal d 0 = 0 := by simp [binPrefixVal]
theorem binPrefixVal_succ (d : BinSeq) (n : ℕ) :
    binPrefixVal d (n + 1) = binPrefixVal d n + ((d n : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) :=
  Finset.sum_range_succ _ n
/-- Number of ones $u_n^{(d)} = \sum_{k=0}^{n - 1} d_k$ among the first `n` digits of `d`. -/
def binOnesCount (d : BinSeq) (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, (d k : ℕ)
theorem binOnesCount_def (d : BinSeq) (n : ℕ) :
    binOnesCount d n = ∑ k ∈ Finset.range n, (d k : ℕ) := by unfold binOnesCount; rfl
@[simp] theorem binOnesCount_zero (d : BinSeq) : binOnesCount d 0 = 0 := by simp [binOnesCount]
theorem binOnesCount_succ (d : BinSeq) (n : ℕ) :
    binOnesCount d (n + 1) = binOnesCount d n + (d n : ℕ) := Finset.sum_range_succ _ n
/-- The number of ones in the first `n` binary digits is at most `n`. -/
theorem binOnesCount_le (d : BinSeq) (n : ℕ) : binOnesCount d n ≤ n :=
  (Finset.sum_le_sum fun k _ ↦ fin_two_coe_le_one (d k)).trans_eq (by simp)
/-- Decomposition $\pi(d) = r_n^{(d)} + 2^{-n} \pi(k \mapsto d_{k + n})$ into prefix and tail. -/
theorem binVal_eq_binPrefixVal_add_tail (d : BinSeq) (n : ℕ) :
    binVal d = binPrefixVal d n + binVal (fun k ↦ d (k + n)) / (2 : ℝ) ^ n := by
  rw [binVal_def, ← (summable_binVal_term d).sum_add_tsum_nat_add n, ← binPrefixVal_def]
  congr 1; rw [binVal_def, ← tsum_div_const]
  exact tsum_congr fun k ↦ by rw [show k + n + 1 = (k + 1) + n by omega, pow_add, div_div]
/-- Convergence $r_n^{(d)} \to \pi(d)$ as $n \to \infty$. -/
theorem tendsto_binPrefixVal (d : BinSeq) : Tendsto (binPrefixVal d) atTop (nhds (binVal d)) :=
  (summable_binVal_term d).hasSum.tendsto_sum_nat
private lemma binVal_lt_one_of_exists_zero {d : BinSeq} {k₀ : ℕ} (hk₀ : d k₀ = 0) :
    binVal d < 1 := by
  rw [binVal_def, ← tsum_one_div_two_pow_succ]; refine (summable_binVal_term d).tsum_lt_tsum
    (i := k₀) (fun k ↦ by gcongr; exact_mod_cast fin_two_coe_le_one (d k)) ?_
    summable_one_div_two_pow_succ
  rw [hk₀]; simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, zero_div]; positivity
/-- Canonical binary sequences: either $1^{\infty}$ or sequences with infinitely many zeros. -/
def IsCanonicalBinSeq (d : BinSeq) : Prop := (∀ k, d k = 1) ∨ ∀ N, ∃ k ≥ N, d k = 0
@[simp, grind =] theorem isCanonicalBinSeq_iff {d : BinSeq} :
    IsCanonicalBinSeq d ↔ (∀ k, d k = 1) ∨ ∀ N, ∃ k ≥ N, d k = 0 := Iff.rfl
/-- Canonical binary-digit inverse $\pi^{-1}(\alpha)$ sending $1 \mapsto 1^{\infty}$ and
$\alpha \neq 1 \mapsto (k \mapsto \lfloor 2^{k+1}\alpha \rfloor \bmod 2)$. -/
noncomputable def binDigits (α : ℝ) : BinSeq :=
  if α = 1 then fun _ ↦ 1 else fun k ↦ ⟨(Int.emod ⌊(2 : ℝ) ^ (k + 1) * α⌋ 2).toNat,
    (Int.toNat_lt (Int.emod_nonneg _ (by norm_num))).mpr (Int.emod_lt_of_pos _ (by norm_num))⟩
theorem binDigits_def (α : ℝ) : binDigits α = if α = 1 then fun _ ↦ 1 else fun k ↦
    ⟨(Int.emod ⌊(2 : ℝ) ^ (k + 1) * α⌋ 2).toNat,
      (Int.toNat_lt (Int.emod_nonneg _ (by norm_num))).mpr
        (Int.emod_lt_of_pos _ (by norm_num))⟩ := by
  unfold binDigits; rfl
private lemma two_pow_mul_binPrefixVal_binDigits {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (n : ℕ) :
    (2 : ℝ) ^ n * binPrefixVal (binDigits α) n = (⌊(2 : ℝ) ^ n * α⌋ : ℝ) := by
  have hne : α ≠ 1 := hα1.ne; induction n with
  | zero =>
    have hfl : ⌊α⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hα0, by simpa using hα1⟩; simp [hfl]
  | succ n ih =>
    let y : ℝ := (2 : ℝ) ^ n * α
    have hm_ge : 2 * ⌊y⌋ ≤ ⌊2 * y⌋ := Int.le_floor.mpr (by push_cast; linarith [Int.floor_le y])
    have hm_lt : ⌊2 * y⌋ < 2 * ⌊y⌋ + 2 := by
      exact_mod_cast (show (⌊2 * y⌋ : ℝ) < ((2 * ⌊y⌋ + 2 : ℤ) : ℝ) by
        push_cast; linarith [Int.floor_le (2 * y), Int.lt_floor_add_one y])
    have hdig : ((binDigits α n : ℕ) : ℤ) = ⌊2 * y⌋ % 2 := by
      simp only [binDigits, hne, ↓reduceIte, show (2 : ℝ) ^ (n + 1) * α = 2 * y by
        rw [pow_succ']; ring]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
    calc (2 : ℝ) ^ (n + 1) * binPrefixVal (binDigits α) (n + 1)
        = 2 * ((2 : ℝ) ^ n * binPrefixVal (binDigits α) n) + ((binDigits α n : ℕ) : ℝ) := by
          rw [binPrefixVal_succ, pow_succ']; field_simp
      _ = 2 * (⌊y⌋ : ℝ) + ((⌊2 * y⌋ % 2 : ℤ) : ℝ) := by rw [ih]; congr 1; exact_mod_cast hdig
      _ = (⌊2 * y⌋ : ℝ) := by exact_mod_cast (by omega : 2 * ⌊y⌋ + ⌊2 * y⌋ % 2 = ⌊2 * y⌋)
      _ = (⌊(2 : ℝ) ^ (n + 1) * α⌋ : ℝ) := by congr 2; rw [pow_succ']; ring
/-- Right-inverse property $\pi(\pi^{-1}(\alpha)) = \alpha$ for every $\alpha \in [0, 1]$. -/
theorem binVal_binDigits {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) : binVal (binDigits α) = α := by
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · simp [binDigits, binVal_one]
  · have hle : ∀ n : ℕ, binPrefixVal (binDigits α) n ≤ α := fun n ↦ by
      rw [← mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n),
        two_pow_mul_binPrefixVal_binDigits hα.1 hα1 n]; exact Int.floor_le _
    have hge : ∀ n : ℕ, α - (1 / 2 : ℝ) ^ n ≤ binPrefixVal (binDigits α) n := fun n ↦ by
      rw [← mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n),
        two_pow_mul_binPrefixVal_binDigits hα.1 hα1 n, mul_sub,
        show (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n) = 1 by rw [← mul_pow]; norm_num]
      linarith [Int.lt_floor_add_one ((2 : ℝ) ^ n * α)]
    exact tendsto_nhds_unique (tendsto_binPrefixVal (binDigits α))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le (by
        simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)))
        tendsto_const_nhds hge hle)
/-- For every $\alpha \in [0, 1]$, `binDigits α` is a canonical binary sequence. -/
theorem isCanonicalBinSeq_binDigits {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    IsCanonicalBinSeq (binDigits α) := by
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · exact Or.inl fun _ ↦ by simp [binDigits]
  · refine Or.inr fun N ↦ ?_; by_contra h; push Not at h
    have hones : (fun k : ℕ ↦ binDigits α (k + N)) = fun _ ↦ 1 := funext fun k ↦
      (fin_two_eq_zero_or_one _).resolve_left (h (k + N) (Nat.le_add_left N k))
    have hmul := congrArg ((2 : ℝ) ^ N * ·) (binVal_eq_binPrefixVal_add_tail (binDigits α) N)
    rw [binVal_binDigits hα, hones, binVal_one, mul_add,
      two_pow_mul_binPrefixVal_binDigits hα.1 hα1 N, mul_one_div_cancel (by positivity)] at hmul
    linarith [Int.lt_floor_add_one ((2 : ℝ) ^ N * α)]
/-- Left-inverse property $\pi^{-1}(\pi(d)) = d$ for every canonical binary sequence `d`. -/
theorem binDigits_binVal {d : BinSeq} (hd : IsCanonicalBinSeq d) : binDigits (binVal d) = d := by
  rcases hd with hones | hzeros
  · rw [funext hones, binVal_one]; simp [binDigits]
  · obtain ⟨k₀, -, hk₀⟩ := hzeros 0; have h1 : binVal d ≠ 1 := (binVal_lt_one_of_exists_zero hk₀).ne
    funext m; let M : ℕ := ∑ j ∈ Finset.range m, (d j : ℕ) * 2 ^ (m - (j + 1))
    have hM : (2 : ℝ) ^ m * binPrefixVal d m = (M : ℝ) := by
      rw [binPrefixVal_def, Finset.mul_sum]; simp only [M, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; have := Finset.mem_range.mp hj
      rw [show (2 : ℝ) ^ m = (2 : ℝ) ^ (m - (j + 1)) * (2 : ℝ) ^ (j + 1) by
        rw [← pow_add, Nat.sub_add_cancel (by omega)], Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    obtain ⟨k₁, hk₁_ge, hk₁_zero⟩ := hzeros (m + 1)
    have htail_lt : binVal (fun k ↦ d (k + (m + 1))) < 1 :=
      binVal_lt_one_of_exists_zero (k₀ := k₁ - (m + 1)) (by simpa [Nat.sub_add_cancel hk₁_ge])
    have hexpand : (2 : ℝ) ^ (m + 1) * binVal d =
        ((2 * M + (d m : ℕ) : ℕ) : ℝ) + binVal (fun k ↦ d (k + (m + 1))) := by
      rw [binVal_eq_binPrefixVal_add_tail d (m + 1), binPrefixVal_succ, pow_succ',
        show 2 * (2 : ℝ) ^ m * (binPrefixVal d m + ((d m : ℕ) : ℝ) / (2 * (2 : ℝ) ^ m) +
          binVal (fun k ↦ d (k + (m + 1))) / (2 * (2 : ℝ) ^ m)) =
          2 * ((2 : ℝ) ^ m * binPrefixVal d m) + ((d m : ℕ) : ℝ) +
          binVal (fun k ↦ d (k + (m + 1))) by field_simp, hM]; push_cast; ring
    have hfloor : ⌊(2 : ℝ) ^ (m + 1) * binVal d⌋ = ((2 * M + (d m : ℕ) : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff, hexpand]; push_cast
      exact ⟨by linarith [(binVal_mem_Icc (fun k ↦ d (k + (m + 1)))).1], by linarith⟩
    ext; simp only [binDigits, h1, ↓reduceIte, hfloor]
    change (((2 * M + (d m : ℕ) : ℕ) : ℤ) % 2).toNat = (d m : ℕ); have := (d m).isLt; omega
/-- Bijection between canonical binary sequences and `[0, 1]`. -/
noncomputable def canonicalBinEquiv : {d : BinSeq // IsCanonicalBinSeq d} ≃ Icc (0 : ℝ) 1 where
  toFun d := ⟨binVal d.1, binVal_mem_Icc d.1⟩
  invFun α := ⟨binDigits α.1, isCanonicalBinSeq_binDigits α.2⟩
  left_inv d := Subtype.ext (binDigits_binVal d.2)
  right_inv α := Subtype.ext (binVal_binDigits α.2)
@[simp] theorem canonicalBinEquiv_apply_coe (d : {d : BinSeq // IsCanonicalBinSeq d}) :
    (canonicalBinEquiv d : ℝ) = binVal d.1 := by unfold canonicalBinEquiv; rfl
@[simp] theorem canonicalBinEquiv_symm_apply_coe (α : Icc (0 : ℝ) 1) :
    (canonicalBinEquiv.symm α).1 = binDigits α.1 := by unfold canonicalBinEquiv; rfl
/-- Reversal operator $\overleftarrow{d}(n) = (d_{n-1}, \dots, d_0, 0^{\infty})$. -/
def revPrefix (d : BinSeq) (n : ℕ) : BinSeq := fun k ↦ if k < n then d (n - 1 - k) else 0
theorem revPrefix_def (d : BinSeq) (n : ℕ) :
    revPrefix d n = fun k ↦ if k < n then d (n - 1 - k) else 0 := by unfold revPrefix; rfl
@[simp] theorem revPrefix_apply (d : BinSeq) (n k : ℕ) :
    revPrefix d n k = if k < n then d (n - 1 - k) else 0 := by unfold revPrefix; rfl
/-- Prefix-reversal criterion: $\pi(\overleftarrow{d}(n)) \to 0$ iff `d` is eventually zero. -/
theorem tendsto_binVal_revPrefix_zero_iff {d : BinSeq} :
    Tendsto (fun n ↦ binVal (revPrefix d n)) atTop (nhds 0) ↔ ∃ N, ∀ k ≥ N, d k = 0 := by
  refine ⟨fun htend ↦ ?_, fun ⟨N, hN⟩ ↦ ?_⟩
  · by_contra h; push Not at h
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
    obtain ⟨k, hkN, hk_ne⟩ := h N; have hlt := hN (k + 1) (by omega)
    have hk1 : d k = 1 := (fin_two_eq_zero_or_one (d k)).resolve_left hk_ne
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (binVal_mem_Icc _).1,
      binVal_eq_binPrefixVal_add_tail (revPrefix d (k + 1)) 1] at hlt
    have hp : binPrefixVal (revPrefix d (k + 1)) 1 = 1 / 2 := by simp [binPrefixVal, revPrefix, hk1]
    linarith [div_nonneg (binVal_mem_Icc (fun j ↦ revPrefix d (k + 1) (j + 1))).1 zero_le_two]
  · have hupper : ∀ n : ℕ, binVal (revPrefix d n) ≤ (1 / 2 : ℝ) ^ (n - N) := fun n ↦ by
      have hp : binPrefixVal (revPrefix d n) (n - N) = 0 := Finset.sum_eq_zero fun k hk ↦ by
        have := Finset.mem_range.mp hk
        simp [revPrefix, show k < n by omega, hN (n - 1 - k) (by omega)]
      rw [binVal_eq_binPrefixVal_add_tail (revPrefix d n) (n - N), hp, zero_add, one_div,
        inv_pow, div_eq_mul_inv]; exact mul_le_of_le_one_left (by positivity) (binVal_mem_Icc _).2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + N, fun n hn ↦ by omega⟩))
      (fun _ ↦ (binVal_mem_Icc _).1) hupper
/-- Dyadic increment identity $\mathrm{T}(r_n^{(d)} + 2^{-m}) - \mathrm{T}(r_n^{(d)}) =
(m - 2 u_n^{(d)}) / 2^m$ for `n ≤ m`. -/
theorem takagi_binPrefixVal_add_two_pow_inv (d : BinSeq) {n m : ℕ} (hnm : n ≤ m) :
    takagi (binPrefixVal d n + 1 / (2 : ℝ) ^ m) - takagi (binPrefixVal d n) =
      ((m : ℝ) - 2 * (binOnesCount d n : ℝ)) / (2 : ℝ) ^ m := by
  have hshift : ∀ (e : BinSeq) (j : ℕ),
      binPrefixVal e (j + 1) = (((e 0 : ℕ) : ℝ) + binPrefixVal (fun k ↦ e (k + 1)) j) / 2 :=
    fun e j ↦ by
      rw [binPrefixVal_def, Finset.sum_range_succ', binPrefixVal_def]
      have hs : (∑ k ∈ Finset.range j, ((e (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1 + 1)) =
          (∑ k ∈ Finset.range j, ((e (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) / 2 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ, div_div]
      rw [hs, zero_add, pow_one]; ring
  have hle1 : ∀ (e : BinSeq) {j l : ℕ}, j ≤ l → binPrefixVal e j + 1 / (2 : ℝ) ^ l ≤ 1 := by
    intro e j; induction j generalizing e with
    | zero => intro l _; rw [binPrefixVal_zero, zero_add, div_le_iff₀ (by positivity), one_mul]
              exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    | succ j ihj => intro l hjl; cases l with | zero => omega | succ l =>
      have hih := ihj (fun k ↦ e (k + 1)) (Nat.le_of_succ_le_succ hjl)
      have he0 : ((e 0 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast fin_two_coe_le_one (e 0)
      rw [hshift, pow_succ', show (1 : ℝ) / (2 * 2 ^ l) = (1 / 2 ^ l) / 2 by ring]; linarith
  induction n generalizing d m with
  | zero =>
    rw [binPrefixVal_zero, zero_add, takagi_zero, sub_zero, binOnesCount_zero, Nat.cast_zero,
      mul_zero, sub_zero]; clear hnm; induction m with | zero => simp | succ m ihm =>
      have hle : 1 / (2 : ℝ) ^ m ≤ 1 := by simpa using hle1 (fun _ ↦ 0) (Nat.zero_le m)
      rw [takagi_eq_distToInt_add_half, Real.distToInt_eq_of_mem_Icc_zero_half ⟨by positivity, by
          rw [pow_succ', show (1 : ℝ) / (2 * 2 ^ m) = (1 / 2 ^ m) / 2 by ring]; linarith⟩,
        show 2 * (1 / (2 : ℝ) ^ (m + 1)) = 1 / (2 : ℝ) ^ m by rw [pow_succ']; ring, ihm,
        Nat.cast_add, Nat.cast_one, pow_succ']; ring
  | succ n ih => cases m with | zero => omega | succ m =>
    let d' : BinSeq := fun k ↦ d (k + 1); let r : ℝ := binPrefixVal d' n
    have hr0 : 0 ≤ r := Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (by positivity)
    have hr1 : r + 1 / (2 : ℝ) ^ m ≤ 1 := hle1 d' (Nat.le_of_succ_le_succ hnm)
    have hih : takagi (r + 1 / (2 : ℝ) ^ m) - takagi r =
        ((m : ℝ) - 2 * (binOnesCount d' n : ℝ)) / (2 : ℝ) ^ m :=
      ih d' (Nat.le_of_succ_le_succ hnm)
    rw [hshift, binOnesCount_def d (n + 1), Finset.sum_range_succ' (fun k ↦ (d k : ℕ)) n,
      ← binOnesCount_def, Nat.cast_add, Nat.cast_one, Nat.cast_add]
    change takagi ((((d 0 : ℕ) : ℝ) + r) / 2 + 1 / (2 : ℝ) ^ (m + 1)) -
      takagi ((((d 0 : ℕ) : ℝ) + r) / 2) =
      ((m : ℝ) + 1 - 2 * ((binOnesCount d' n : ℝ) + ((d 0 : ℕ) : ℝ))) / (2 : ℝ) ^ (m + 1)
    rcases fin_two_eq_zero_or_one (d 0) with hd0 | hd1
    · rw [hd0]; simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, zero_add,
        add_zero]; rw [takagi_eq_distToInt_add_half (r / 2 + 1 / (2 : ℝ) ^ (m + 1)),
        takagi_eq_distToInt_add_half (r / 2), Real.distToInt_eq_of_mem_Icc_zero_half
          ⟨by positivity, by
            rw [pow_succ', show (1 : ℝ) / (2 * 2 ^ m) = (1 / 2 ^ m) / 2 by ring]; linarith⟩,
        Real.distToInt_eq_of_mem_Icc_zero_half
          ⟨by linarith, by linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ m by positivity]⟩,
        show 2 * (r / 2 + 1 / (2 : ℝ) ^ (m + 1)) = r + 1 / (2 : ℝ) ^ m by rw [pow_succ']; ring,
        show 2 * (r / 2) = r by ring, pow_succ']; field_simp at hih ⊢; linarith
    · rw [hd1]; simp only [Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.cast_one]
      rw [takagi_eq_distToInt_add_half ((1 + r) / 2 + 1 / (2 : ℝ) ^ (m + 1)),
        takagi_eq_distToInt_add_half ((1 + r) / 2), Real.distToInt_eq_of_mem_Icc_half_one
          ⟨by linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (m + 1) by positivity], by
            rw [pow_succ', show (1 : ℝ) / (2 * 2 ^ m) = (1 / 2 ^ m) / 2 by ring]; linarith⟩,
        Real.distToInt_eq_of_mem_Icc_half_one
          ⟨by linarith, by linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ m by positivity]⟩,
        show 2 * ((1 + r) / 2 + 1 / (2 : ℝ) ^ (m + 1)) = (r + 1 / (2 : ℝ) ^ m) + 1 by
          rw [pow_succ']; ring,
        show 2 * ((1 + r) / 2) = r + 1 by ring, takagi_periodic _, takagi_periodic _, pow_succ']
      field_simp at hih ⊢; linarith
/-- Homogeneous $2 \times 2$ matrix $\mathbf{M}^{(i)}$ of the two-point complex Bézier IFS. -/
def linearBezierHomogMat (t : ℂ) (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun r c ↦
  if r = 0 then (if i = 0 then (if c = 0 then t else 0) else (if c = 0 then 1 - t else t))
  else (if c = 0 then 0 else 1)
/-- Affine complex map $f^{(i)}$ of the two-point Bézier IFS ($t z$ or $(1 - t) z + t$). -/
def linearBezierMap (t : ℂ) (i : Fin 2) (z : ℂ) : ℂ := if i = 0 then t * z else (1 - t) * z + t
theorem linearBezierMap_def (t : ℂ) (i : Fin 2) (z : ℂ) :
    linearBezierMap t i z = if i = 0 then t * z else (1 - t) * z + t := by
  unfold linearBezierMap; rfl
@[simp] theorem linearBezierMap_zero (t z : ℂ) : linearBezierMap t 0 z = t * z := by
  unfold linearBezierMap; rfl
@[simp] theorem linearBezierMap_one (t z : ℂ) : linearBezierMap t 1 z = (1 - t) * z + t := by
  unfold linearBezierMap; rfl
/-- Action of $\mathbf{M}^{(i)}$ on homogeneous coordinates $(z, 1)^{\top}$ matches $f^{(i)}$. -/
theorem linearBezierHomogMat_mulVec (t : ℂ) (i : Fin 2) (z : ℂ) :
    linearBezierHomogMat t i *ᵥ ![z, 1] = ![linearBezierMap t i z, 1] := by
  ext r; rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
    rcases fin_two_eq_zero_or_one r with rfl | rfl <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linearBezierHomogMat, linearBezierMap]
/-- Ordered $n$-fold product $\mathbf{M}_n(d) = \mathbf{M}^{(d_0)}\cdots\mathbf{M}^{(d_{n-1})}$. -/
def iteratedBezierHomogMat (t : ℂ) (d : BinSeq) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1 | n + 1 => iteratedBezierHomogMat t d n * linearBezierHomogMat t (d n)
/-- Ordered $n$-fold affine composition $f_n^{(d)} = f^{(d_0)} \circ \cdots \circ f^{(d_{n-1})}$. -/
def iteratedBezierMap (t : ℂ) (d : BinSeq) : ℕ → ℂ → ℂ
  | 0 => id | n + 1 => fun z ↦ iteratedBezierMap t d n (linearBezierMap t (d n) z)
@[simp] theorem iteratedBezierMap_zero (t : ℂ) (d : BinSeq) (z : ℂ) :
    iteratedBezierMap t d 0 z = z := by unfold iteratedBezierMap; rfl
theorem iteratedBezierMap_succ (t : ℂ) (d : BinSeq) (n : ℕ) (z : ℂ) :
    iteratedBezierMap t d (n + 1) z = iteratedBezierMap t d n (linearBezierMap t (d n) z) := by
  conv_lhs => unfold iteratedBezierMap
/-- Homogeneous matrix-product and affine-composition correspondence. -/
theorem iteratedBezierHomogMat_mulVec (t : ℂ) (d : BinSeq) (n : ℕ) (z : ℂ) :
    iteratedBezierHomogMat t d n *ᵥ ![z, 1] = ![iteratedBezierMap t d n z, 1] := by
  induction n generalizing z with | zero => simp [iteratedBezierHomogMat] | succ n ih =>
    rw [iteratedBezierHomogMat, ← Matrix.mulVec_mulVec, linearBezierHomogMat_mulVec, ih,
      iteratedBezierMap_succ]
/-- Linear slope factor $U_n^{(d)} = (1 - t)^{u_n^{(d)}} t^{n - u_n^{(d)}}$ of $f_n^{(d)}$. -/
def bezierSlopeFactor (t : ℂ) (d : BinSeq) (n : ℕ) : ℂ :=
  (1 - t) ^ binOnesCount d n * t ^ (n - binOnesCount d n)
theorem bezierSlopeFactor_def (t : ℂ) (d : BinSeq) (n : ℕ) :
    bezierSlopeFactor t d n = (1 - t) ^ binOnesCount d n * t ^ (n - binOnesCount d n) := by
  unfold bezierSlopeFactor; rfl
/-- Symbolic $n$-step orbit value $Z_n^{(d)} = f_n^{(d)}(0)$ starting from $0$. -/
def bezierOrbitAt (t : ℂ) (d : BinSeq) (n : ℕ) : ℂ := iteratedBezierMap t d n 0
theorem bezierOrbitAt_def (t : ℂ) (d : BinSeq) (n : ℕ) :
    bezierOrbitAt t d n = iteratedBezierMap t d n 0 := by unfold bezierOrbitAt; rfl
@[simp] theorem bezierOrbitAt_zero (t : ℂ) (d : BinSeq) : bezierOrbitAt t d 0 = 0 := by
  unfold bezierOrbitAt; simp
/-- Closed affine form $f_n^{(d)}(z) = U_n^{(d)} z + Z_n^{(d)}$. -/
theorem iteratedBezierMap_eq (t : ℂ) (d : BinSeq) (n : ℕ) (z : ℂ) :
    iteratedBezierMap t d n z = bezierSlopeFactor t d n * z + bezierOrbitAt t d n := by
  induction n generalizing z with | zero => simp [bezierSlopeFactor] | succ n ih =>
    rw [bezierOrbitAt_def, iteratedBezierMap_succ, iteratedBezierMap_succ, ih, ih]
    have hu_le : binOnesCount d n ≤ n := binOnesCount_le d n
    rcases fin_two_eq_zero_or_one (d n) with hd0 | hd1
    · rw [bezierSlopeFactor, bezierSlopeFactor, show n + 1 - binOnesCount d (n + 1) =
        (n - binOnesCount d n) + 1 by rw [binOnesCount_succ, hd0]; simp; omega, binOnesCount_succ,
        hd0]; simp only [linearBezierMap_zero, mul_zero, add_zero, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, pow_succ]; ring
    · rw [bezierSlopeFactor, bezierSlopeFactor, show n + 1 - binOnesCount d (n + 1) =
        n - binOnesCount d n by rw [binOnesCount_succ, hd1]; simp, binOnesCount_succ, hd1]
      simp only [linearBezierMap_one, mul_zero, zero_add, Fin.coe_ofNat_eq_mod, Nat.one_mod,
        pow_succ]; ring
/-- Complexified midpoint subdivision parameter $t(\beta) = \frac{1}{2} + i\beta$. -/
noncomputable def halfPlusIBeta (β : ℝ) : ℂ := (1 / 2 : ℂ) + Complex.I * (β : ℂ)
theorem halfPlusIBeta_def (β : ℝ) : halfPlusIBeta β = (1 / 2 : ℂ) + Complex.I * (β : ℂ) := by
  unfold halfPlusIBeta; rfl
/-- Orbit polynomial $Z_n^{(d)}(\beta) = f_n^{(d)}(0)$ at $t = \frac{1}{2} + i\beta$. -/
noncomputable def orbitPolyBeta (d : BinSeq) (n : ℕ) (β : ℝ) : ℂ :=
  bezierOrbitAt (halfPlusIBeta β) d n
theorem orbitPolyBeta_def (d : BinSeq) (n : ℕ) (β : ℝ) :
    orbitPolyBeta d n β = bezierOrbitAt (halfPlusIBeta β) d n := by unfold orbitPolyBeta; rfl
@[simp] theorem orbitPolyBeta_zero (d : BinSeq) (β : ℝ) : orbitPolyBeta d 0 β = 0 := by
  unfold orbitPolyBeta; simp
/-- Real signed-binomial step coefficient for $W_n^{(d)}(\beta)$. -/
noncomputable def stepCoeffReal (d : BinSeq) (m n : ℕ) : ℝ :=
  ((2 : ℝ) ^ m / (2 : ℝ) ^ (n + 1)) * ∑ k ∈ Finset.range (m + 1),
    (-1 : ℝ) ^ k * ((binOnesCount d n).choose k : ℝ) *
      ((n + 1 - binOnesCount d n).choose (m - k) : ℝ)
/-- Complex step coefficient $w_{m,n} = i^m \cdot \mathrm{stepCoeffReal}(d, m, n)$. -/
noncomputable def stepCoeffComplex (d : BinSeq) (m n : ℕ) : ℂ :=
  Complex.I ^ m * (stepCoeffReal d m n : ℂ)
/-- Signed-binomial formula for `stepCoeffComplex`. -/
theorem stepCoeffComplex_eq (d : BinSeq) (m n : ℕ) : stepCoeffComplex d m n =
    (Complex.I ^ m / (2 : ℂ) ^ ((n + 1 : ℤ) - (m : ℤ))) * ∑ k ∈ Finset.range (m + 1),
      (-1 : ℂ) ^ k * ((binOnesCount d n).choose k : ℂ) *
        ((n + 1 - binOnesCount d n).choose (m - k) : ℂ) := by
  have hzpow : (2 : ℂ) ^ ((n + 1 : ℤ) - (m : ℤ)) = (2 : ℂ) ^ (n + 1) / (2 : ℂ) ^ m := by
    rw [zpow_sub₀ (two_ne_zero : (2 : ℂ) ≠ 0), zpow_natCast,
      show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  rw [stepCoeffComplex, stepCoeffReal, hzpow, div_div_eq_mul_div]; push_cast; ring
/-- `stepCoeffReal d m n` vanishes whenever `m > n + 1`. -/
theorem stepCoeffReal_eq_zero_of_gt (d : BinSeq) {m n : ℕ} (hmn : n + 1 < m) :
    stepCoeffReal d m n = 0 := by
  rw [stepCoeffReal]; have hu_le : binOnesCount d n ≤ n := binOnesCount_le d n
  suffices h : (∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * ((binOnesCount d n).choose k : ℝ) *
      ((n + 1 - binOnesCount d n).choose (m - k) : ℝ)) = 0 by rw [h, mul_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_; rcases lt_or_ge (binOnesCount d n) k with hk | hk
  · rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, mul_zero, zero_mul]
  · rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 - binOnesCount d n < m - k), Nat.cast_zero,
      mul_zero]
/-- Increment polynomial $W_n^{(d)}(\beta) = \sum_{m=0}^{\infty} w_{m,n} \beta^m$. -/
noncomputable def stepPolyBeta (d : BinSeq) (n : ℕ) (β : ℝ) : ℂ :=
  ∑' m : ℕ, stepCoeffComplex d m n * (β : ℂ) ^ m
/-- Finite-sum form $W_n^{(d)}(\beta) = \sum_{m=0}^{n + 1} w_{m,n} \beta^m$. -/
theorem stepPolyBeta_eq_sum (d : BinSeq) (n : ℕ) (β : ℝ) :
    stepPolyBeta d n β = ∑ m ∈ Finset.range (n + 2), stepCoeffComplex d m n * (β : ℂ) ^ m :=
  tsum_eq_sum fun m hm ↦ by rw [Finset.mem_range, not_lt] at hm; rw [stepCoeffComplex,
    stepCoeffReal_eq_zero_of_gt d (by omega), Complex.ofReal_zero, mul_zero, zero_mul]
/-- Exact recursion for the Bézier orbit polynomials $Z_n^{(d)}(\beta)$. -/
theorem orbitPolyBeta_succ (d : BinSeq) (n : ℕ) (β : ℝ) : orbitPolyBeta d (n + 1) β =
    if d n = 0 then orbitPolyBeta d n β else orbitPolyBeta d n β + stepPolyBeta d n β := by
  have hstep : bezierSlopeFactor (halfPlusIBeta β) d n * halfPlusIBeta β = stepPolyBeta d n β := by
    let u : ℕ := binOnesCount d n; let v : ℕ := n + 1 - u
    have hu_le : u ≤ n := binOnesCount_le d n; have huv : u + v = n + 1 := by omega
    let w : ℂ := 2 * Complex.I * (β : ℂ)
    let A : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * (u.choose k : ℂ) * w ^ k
    let B : ℕ → ℂ := fun l ↦ (v.choose l : ℂ) * w ^ l
    have hpA : (-w + 1) ^ u = ∑ k ∈ Finset.range (n + 2), A k := by
      have hpad : (∑ k ∈ Finset.range (u + 1), A k) = ∑ k ∈ Finset.range (n + 2), A k :=
        Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ by
          rw [Finset.mem_range, not_lt] at hk; simp [A, Nat.choose_eq_zero_of_lt hk]
      rw [← hpad, add_pow]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [A, one_pow, mul_one]; rw [neg_eq_neg_one_mul, mul_pow]; ring
    have hpB : (w + 1) ^ v = ∑ l ∈ Finset.range (n + 2), B l := by
      have hpad : (∑ l ∈ Finset.range (v + 1), B l) = ∑ l ∈ Finset.range (n + 2), B l :=
        Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hl ↦ by
          rw [Finset.mem_range, not_lt] at hl; simp [B, Nat.choose_eq_zero_of_lt hl]
      rw [← hpad, add_pow]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [B, one_pow, mul_one]; ring
    have hS : (Finset.range (n + 2)).biUnion Finset.antidiagonal ⊆
        Finset.range (n + 2) ×ˢ Finset.range (n + 2) := fun p hp ↦ by
      obtain ⟨m, hm, hpm⟩ := Finset.mem_biUnion.mp hp
      rw [Finset.mem_range] at hm; rw [Finset.mem_antidiagonal] at hpm
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩
    have hconv : (-w + 1) ^ u * (w + 1) ^ v =
        ∑ m ∈ Finset.range (n + 2), ∑ k ∈ Finset.range (m + 1), A k * B (m - k) := by
      rw [hpA, hpB, Finset.sum_mul_sum, ← Finset.sum_product (f := fun p : ℕ × ℕ ↦ A p.1 * B p.2),
        ← Finset.sum_subset hS fun p _ hpS ↦ ?_]
      · rw [Finset.sum_biUnion fun m₁ _ m₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦
          hne ((Finset.mem_antidiagonal.mp hp1).symm.trans (Finset.mem_antidiagonal.mp hp2))]
        exact Finset.sum_congr rfl fun m _ ↦
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l ↦ A k * B l) m
      · have hgt : n + 1 < p.1 + p.2 := by
          by_contra hle; exact hpS (Finset.mem_biUnion.mpr ⟨p.1 + p.2,
            Finset.mem_range.mpr (by omega), Finset.mem_antidiagonal.mpr rfl⟩)
        rcases (by omega : u < p.1 ∨ v < p.2) with h1 | h2 <;>
          simp [A, B, Nat.choose_eq_zero_of_lt, *]
    rw [bezierSlopeFactor, mul_assoc, ← pow_succ, show n - binOnesCount d n + 1 = v by omega,
      show binOnesCount d n = u from rfl, show 1 - halfPlusIBeta β = (-w + 1) / 2 by
        simp only [halfPlusIBeta, w]; ring,
      show halfPlusIBeta β = (w + 1) / 2 by simp only [halfPlusIBeta, w]; ring,
      div_pow, div_pow, div_mul_div_comm, ← pow_add, huv, hconv, Finset.sum_div,
      stepPolyBeta_eq_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hinner : (∑ k ∈ Finset.range (m + 1), A k * B (m - k)) = (∑ k ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ k * (u.choose k : ℂ) * (v.choose (m - k) : ℂ)) * w ^ m := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk); simp only [A, B]
      rw [show (-1 : ℂ) ^ k * (u.choose k : ℂ) * w ^ k * ((v.choose (m - k) : ℂ) * w ^ (m - k)) =
        (-1 : ℂ) ^ k * (u.choose k : ℂ) * (v.choose (m - k) : ℂ) * (w ^ k * w ^ (m - k)) by ring,
        ← pow_add, Nat.add_sub_of_le hkm]
    rw [hinner, stepCoeffComplex, stepCoeffReal, Complex.ofReal_mul, Complex.ofReal_div]
    simp only [w, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast, u, v]
    rw [mul_pow, mul_pow]; ring
  rw [orbitPolyBeta_def, orbitPolyBeta_def, bezierOrbitAt_def, bezierOrbitAt_def,
    iteratedBezierMap_succ, iteratedBezierMap_eq]
  rcases fin_two_eq_zero_or_one (d n) with hd0 | hd1
  · simp [hd0, bezierOrbitAt_def]
  · simp [hd1, (by decide : (1 : Fin 2) ≠ 0), bezierOrbitAt_def, hstep, add_comm]
/-- Real coefficient sequence $a_{k,n}^{(d)}$ of $Z_n^{(d)}(\beta)$ in powers of $i\beta$. -/
noncomputable def orbitCoeffSeq (d : BinSeq) (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => if d n = 0 then orbitCoeffSeq d k n else orbitCoeffSeq d k n + stepCoeffReal d k n
@[simp] theorem orbitCoeffSeq_at_zero (d : BinSeq) (k : ℕ) : orbitCoeffSeq d k 0 = 0 := by
  unfold orbitCoeffSeq; rfl
theorem orbitCoeffSeq_succ (d : BinSeq) (k n : ℕ) : orbitCoeffSeq d k (n + 1) =
    if d n = 0 then orbitCoeffSeq d k n else orbitCoeffSeq d k n + stepCoeffReal d k n := by
  conv_lhs => unfold orbitCoeffSeq
/-- `orbitCoeffSeq d k n` vanishes whenever `k > n`. -/
theorem orbitCoeffSeq_eq_zero_of_gt (d : BinSeq) {k n : ℕ} (hnk : n < k) :
    orbitCoeffSeq d k n = 0 := by
  induction n with | zero => rfl | succ n ih =>
    rw [orbitCoeffSeq_succ, ih (by omega), stepCoeffReal_eq_zero_of_gt d hnk]; simp
/-- Every coefficient $a_{k,n}^{(d)}$ belongs to the dyadic rationals $\mathbb{Z}[1/2]$. -/
theorem exists_dyadic_orbitCoeffSeq (d : BinSeq) (k n : ℕ) :
    ∃ z : ℤ, ∃ r : ℕ, orbitCoeffSeq d k n = (z : ℝ) / (2 : ℝ) ^ r := by
  induction n with
  | zero => exact ⟨0, 0, by simp⟩
  | succ n ih =>
    obtain ⟨z₁, r₁, hz₁⟩ := ih; rw [orbitCoeffSeq_succ]; split_ifs
    · exact ⟨z₁, r₁, hz₁⟩
    · let S : ℤ := ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * ((binOnesCount d n).choose j : ℤ) *
        ((n + 1 - binOnesCount d n).choose (k - j) : ℤ)
      have hstep : stepCoeffReal d k n = (((2 : ℤ) ^ k * S : ℤ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
        rw [stepCoeffReal]; simp only [S]; push_cast; ring
      refine ⟨z₁ * (2 : ℤ) ^ (n + 1) + (2 : ℤ) ^ k * S * (2 : ℤ) ^ r₁, r₁ + (n + 1), ?_⟩
      rw [hz₁, hstep, pow_add]; push_cast; field_simp; ring
/-- Power-series expansion $Z_n^{(d)}(\beta) = \sum_{k=0}^{\infty} a_{k,n}^{(d)} (i\beta)^k$. -/
theorem orbitPolyBeta_eq_tsum (d : BinSeq) (n : ℕ) (β : ℝ) :
    orbitPolyBeta d n β = ∑' k : ℕ, (orbitCoeffSeq d k n : ℂ) * (Complex.I * (β : ℂ)) ^ k := by
  have hfin : ∀ m : ℕ, (∑' k : ℕ, (orbitCoeffSeq d k m : ℂ) * (Complex.I * (β : ℂ)) ^ k) =
      ∑ k ∈ Finset.range (m + 1), (orbitCoeffSeq d k m : ℂ) * (Complex.I * (β : ℂ)) ^ k :=
    fun m ↦ tsum_eq_sum fun k hk ↦ by rw [Finset.mem_range, not_lt] at hk; rw [
      orbitCoeffSeq_eq_zero_of_gt d hk, Complex.ofReal_zero, zero_mul]
  induction n with
  | zero => rw [hfin 0]; simp
  | succ n ih =>
    rw [orbitPolyBeta_succ, ih, hfin n, hfin (n + 1)]; have hpad : (∑ k ∈ Finset.range (n + 1),
        (orbitCoeffSeq d k n : ℂ) * (Complex.I * (β : ℂ)) ^ k) =
        ∑ k ∈ Finset.range (n + 2), (orbitCoeffSeq d k n : ℂ) * (Complex.I * (β : ℂ)) ^ k := by
      rw [Finset.sum_range_succ (f := fun k ↦ (orbitCoeffSeq d k n : ℂ) * (Complex.I * (β : ℂ)) ^ k)
        (n + 1), orbitCoeffSeq_eq_zero_of_gt d (Nat.lt_succ_self n)]; simp
    split_ifs with hd0
    · rw [hpad]; exact Finset.sum_congr rfl fun k _ ↦ by simp [orbitCoeffSeq_succ, hd0]
    · rw [stepPolyBeta_eq_sum, hpad, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by
        simp only [orbitCoeffSeq_succ, hd0, ↓reduceIte, stepCoeffComplex, Complex.ofReal_add]
        rw [mul_pow]; ring
private lemma orbitPolyBeta_eq_re_add_im (d : BinSeq) (n : ℕ) (β : ℝ) : orbitPolyBeta d n β =
    (((∑ m ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ m * orbitCoeffSeq d (2 * m) n * β ^ (2 * m)) : ℝ) : ℂ) +
      (((∑ m ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ m * orbitCoeffSeq d (2 * m + 1) n * β ^ (2 * m + 1)) : ℝ) : ℂ) * Complex.I := by
  have hpair : ∀ (f : ℕ → ℂ) (M : ℕ), (∑ k ∈ Finset.range (2 * M), f k) =
      ∑ m ∈ Finset.range M, (f (2 * m) + f (2 * m + 1)) := fun f M ↦ by
    induction M with | zero => simp | succ M ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
        add_assoc]
  rw [orbitPolyBeta_eq_tsum, tsum_eq_sum (s := Finset.range (2 * (n + 1))) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    rw [orbitCoeffSeq_eq_zero_of_gt d (by omega), Complex.ofReal_zero, zero_mul],
    hpair, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have heven : (Complex.I * (β : ℂ)) ^ (2 * m) = (((-1 : ℝ) ^ m * β ^ (2 * m) : ℝ) : ℂ) := by
    rw [mul_pow, pow_mul, Complex.I_sq]; push_cast; ring
  have hodd : (Complex.I * (β : ℂ)) ^ (2 * m + 1) =
      (((-1 : ℝ) ^ m * β ^ (2 * m + 1) : ℝ) : ℂ) * Complex.I := by
    rw [pow_succ, heven]; push_cast; ring
  rw [heven, hodd]; push_cast; ring
/-- Even-power real polynomial part $X_n^{(d)}(\beta) = \mathrm{Re}\,Z_n^{(d)}(\beta)$. -/
theorem orbitPolyBeta_re (d : BinSeq) (n : ℕ) (β : ℝ) : (orbitPolyBeta d n β).re =
    ∑' m : ℕ, (-1 : ℝ) ^ m * orbitCoeffSeq d (2 * m) n * β ^ (2 * m) := by
  rw [orbitPolyBeta_eq_re_add_im, tsum_eq_sum (s := Finset.range (n + 1)) fun m hm ↦ by
    rw [orbitCoeffSeq_eq_zero_of_gt d (by rw [Finset.mem_range] at hm; omega), mul_zero, zero_mul]]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
/-- Odd-power imaginary polynomial part $Y_n^{(d)}(\beta) = \mathrm{Im}\,Z_n^{(d)}(\beta)$. -/
theorem orbitPolyBeta_im (d : BinSeq) (n : ℕ) (β : ℝ) : (orbitPolyBeta d n β).im =
    ∑' m : ℕ, (-1 : ℝ) ^ m * orbitCoeffSeq d (2 * m + 1) n * β ^ (2 * m + 1) := by
  rw [orbitPolyBeta_eq_re_add_im, tsum_eq_sum (s := Finset.range (n + 1)) fun m hm ↦ by
    rw [orbitCoeffSeq_eq_zero_of_gt d (by rw [Finset.mem_range] at hm; omega), mul_zero, zero_mul]]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
private lemma vandermonde_sum_eq (d : BinSeq) (m j : ℕ) : (∑ k ∈ Finset.range (m + 1),
    ((binOnesCount d j).choose k : ℝ) * ((j + 1 - binOnesCount d j).choose (m - k) : ℝ)) =
    ((j + 1).choose m : ℝ) := by
  have hu_le : binOnesCount d j ≤ j := binOnesCount_le d j
  have hvand := Nat.add_choose_eq (binOnesCount d j) (j + 1 - binOnesCount d j) m
  rw [show binOnesCount d j + (j + 1 - binOnesCount d j) = j + 1 by omega,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ (binOnesCount d j).choose k * (j + 1 - binOnesCount d j).choose l) m] at hvand
  exact_mod_cast hvand.symm
/-- Vandermonde upper bound $|w_{m,j}| \le 2^{m - (j + 1)} \binom{j + 1}{m}$. -/
theorem abs_stepCoeffReal_le (d : BinSeq) (m j : ℕ) :
    |stepCoeffReal d m j| ≤ (2 : ℝ) ^ m / (2 : ℝ) ^ (j + 1) * ((j + 1).choose m : ℝ) := by
  rw [stepCoeffReal, abs_mul, abs_of_pos (by positivity)]; gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ((Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (vandermonde_sum_eq d m j))
  rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _)]
private lemma hasSum_choose_div_two_pow_full (m : ℕ) :
    HasSum (fun n : ℕ ↦ (n.choose m : ℝ) / (2 : ℝ) ^ n) 2 := by
  have hcore := (hasSum_choose_mul_geometric_of_norm_lt_one m
    (r := (2 : ℝ)⁻¹) (by norm_num)).mul_left ((2 : ℝ)⁻¹ ^ m)
  have hfun : (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ m * (((k + m).choose m : ℝ) * (2 : ℝ)⁻¹ ^ k)) =
      fun k : ℕ ↦ ((k + m).choose m : ℝ) / (2 : ℝ) ^ (k + m) := funext fun k ↦ by
    rw [div_eq_mul_inv, pow_add, inv_pow, inv_pow]; ring
  have hval : (2 : ℝ)⁻¹ ^ m * (1 / (1 - (2 : ℝ)⁻¹) ^ (m + 1)) = 2 := by
    rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, pow_succ, inv_pow]; field_simp
  rw [hfun, hval] at hcore; have hinit : ∑ i ∈ Finset.range m, (i.choose m : ℝ) / (2 : ℝ) ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, zero_div]
  exact (hasSum_nat_add_iff' m).mp (by simpa only [hinit, sub_zero] using hcore)
/-- Exact value of $\sum_{j=0}^{\infty} \binom{j + 1}{m} / 2^{j + 1}$ (`1` if `m = 0`, else `2`). -/
theorem tsum_choose_div_two_pow (m : ℕ) :
    (∑' j : ℕ, ((j + 1).choose m : ℝ) / (2 : ℝ) ^ (j + 1)) = if m = 0 then 1 else 2 := by
  have hf := (hasSum_choose_div_two_pow_full m).summable.tsum_eq_zero_add
  rw [(hasSum_choose_div_two_pow_full m).tsum_eq] at hf; rcases eq_or_ne m 0 with rfl | hm
  · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, div_one, ↓reduceIte] at hf ⊢; linarith
  · simp only [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hm), CharP.cast_eq_zero, pow_zero,
      div_one, zero_add, hm, ↓reduceIte] at hf ⊢; linarith
private lemma abs_orbitCoeffSeq_sub_le (d : BinSeq) (k j : ℕ) :
    |orbitCoeffSeq d k (j + 1) - orbitCoeffSeq d k j| ≤
      (2 : ℝ) ^ k * (((j + 1).choose k : ℝ) / (2 : ℝ) ^ (j + 1)) :=
  (by rw [orbitCoeffSeq_succ]; split_ifs <;> simp :
    |orbitCoeffSeq d k (j + 1) - orbitCoeffSeq d k j| ≤ |stepCoeffReal d k j|).trans
    ((abs_stepCoeffReal_le d k j).trans_eq (by ring))
/-- Absolute summability of the coefficient increments $a_{k,j+1}^{(d)} - a_{k,j}^{(d)}$. -/
theorem summable_abs_orbitCoeffSeq_sub (d : BinSeq) (k : ℕ) :
    Summable fun j : ℕ ↦ |orbitCoeffSeq d k (j + 1) - orbitCoeffSeq d k j| :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (abs_orbitCoeffSeq_sub_le d k)
    (((summable_nat_add_iff 1).mpr (hasSum_choose_div_two_pow_full k).summable).mul_left _)
/-- Limiting real coefficient $a_k^{(d)} = \lim_{n \to \infty} a_{k,n}^{(d)}$. -/
noncomputable def orbitCoeff (d : BinSeq) (k : ℕ) : ℝ :=
  ∑' j : ℕ, (orbitCoeffSeq d k (j + 1) - orbitCoeffSeq d k j)
theorem orbitCoeff_def (d : BinSeq) (k : ℕ) :
    orbitCoeff d k = ∑' j : ℕ, (orbitCoeffSeq d k (j + 1) - orbitCoeffSeq d k j) := by
  unfold orbitCoeff; rfl
/-- Coefficientwise convergence $a_{k,n}^{(d)} \to a_k^{(d)}$ as $n \to \infty$. -/
theorem tendsto_orbitCoeffSeq (d : BinSeq) (k : ℕ) :
    Tendsto (orbitCoeffSeq d k) atTop (nhds (orbitCoeff d k)) := by
  have hs := (summable_abs_orbitCoeffSeq_sub d k).of_abs.hasSum.tendsto_sum_nat
  rw [← orbitCoeff_def] at hs; rwa [show (fun n : ℕ ↦ ∑ j ∈ Finset.range n,
      (orbitCoeffSeq d k (j + 1) - orbitCoeffSeq d k j)) = orbitCoeffSeq d k from
    funext fun n ↦ by rw [Finset.sum_range_sub, orbitCoeffSeq_at_zero, sub_zero]] at hs
private lemma tsum_abs_orbitCoeffSeq_sub_lt (d : BinSeq) (k : ℕ) :
    (∑' j : ℕ, |orbitCoeffSeq d k (j + 1) - orbitCoeffSeq d k j|) < (2 : ℝ) ^ (k + 1) := by
  let g : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ k * (((j + 1).choose k : ℝ) / (2 : ℝ) ^ (j + 1))
  have hg : Summable g :=
    (((summable_nat_add_iff 1).mpr (hasSum_choose_div_two_pow_full k).summable).mul_left _)
  rcases eq_or_ne k 0 with h0 | hk
  · subst h0; refine ((summable_abs_orbitCoeffSeq_sub d 0).tsum_le_tsum
      (abs_orbitCoeffSeq_sub_le d 0) hg).trans_lt ?_
    rw [tsum_mul_left, tsum_choose_div_two_pow]; norm_num
  · have hg_tsum : (∑' j : ℕ, g j) = (2 : ℝ) ^ (k + 1) := by
      dsimp only [g]; rw [tsum_mul_left, tsum_choose_div_two_pow]; simp [hk, pow_succ]
    rw [← hg_tsum]; rcases fin_two_eq_zero_or_one (d (k - 1)) with hd0 | hd1
    · refine (summable_abs_orbitCoeffSeq_sub d k).tsum_lt_tsum (i := k - 1)
        (abs_orbitCoeffSeq_sub_le d k) ?_ hg
      simp only [orbitCoeffSeq_succ, hd0, ↓reduceIte, sub_self, abs_zero, g]
      rw [show k - 1 + 1 = k by omega, Nat.choose_self, Nat.cast_one]; positivity
    · refine (summable_abs_orbitCoeffSeq_sub d k).tsum_lt_tsum (i := k)
        (abs_orbitCoeffSeq_sub_le d k) ?_ hg
      let u : ℕ := binOnesCount d k; have hu_le : u ≤ k := binOnesCount_le d k
      have hu_ge : 1 ≤ u := by
        simpa [u, binOnesCount_def, hd1] using Finset.single_le_sum (f := fun i ↦ (d i : ℕ))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : k - 1 < k))
      let tr : ℕ → ℝ := fun r ↦ (u.choose r : ℝ) * ((k + 1 - u).choose (k - r) : ℝ)
      let st : ℕ → ℝ := fun r ↦ (-1 : ℝ) ^ r * tr r; let P : Finset ℕ := {u - 1, u}
      have hP : P ⊆ Finset.range (k + 1) := fun r hr ↦ by
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hr
        exact Finset.mem_range.mpr (by omega)
      have hp1 : 0 < tr (u - 1) := mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
        (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      have hp2 : 0 < tr u := mul_pos (Nat.cast_pos.mpr (Nat.choose_pos le_rfl))
        (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      have hpair_lt : |∑ r ∈ P, st r| < ∑ r ∈ P, tr r := by
        simp only [P, Finset.sum_pair (by omega : u - 1 ≠ u), st]
        have hsign : (-1 : ℝ) ^ u = -((-1 : ℝ) ^ (u - 1)) := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0) with ⟨m, hm⟩
          rw [hm, Nat.succ_sub_one, pow_succ]; ring
        rw [show (-1 : ℝ) ^ (u - 1) * tr (u - 1) + (-1 : ℝ) ^ u * tr u =
          (-1 : ℝ) ^ (u - 1) * (tr (u - 1) - tr u) by rw [hsign]; ring,
          abs_mul, abs_neg_one_pow, one_mul, abs_lt]; exact ⟨by linarith, by linarith⟩
      have hrest : |∑ r ∈ Finset.range (k + 1) \ P, st r| ≤ ∑ r ∈ Finset.range (k + 1) \ P, tr r :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ by
          rw [abs_mul, abs_neg_one_pow, one_mul,
            abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))])
      have hsum_lt : |∑ r ∈ Finset.range (k + 1), st r| < ((k + 1).choose k : ℝ) :=
        calc |∑ r ∈ Finset.range (k + 1), st r|
            ≤ |∑ r ∈ Finset.range (k + 1) \ P, st r| + |∑ r ∈ P, st r| := by
              rw [← Finset.sum_sdiff hP]; exact abs_add_le _ _
          _ < (∑ r ∈ Finset.range (k + 1) \ P, tr r) + ∑ r ∈ P, tr r := by linarith
          _ = ((k + 1).choose k : ℝ) := (Finset.sum_sdiff hP).trans (vandermonde_sum_eq d k k)
      have hcoeff : |stepCoeffReal d k k| =
          ((2 : ℝ) ^ k / (2 : ℝ) ^ (k + 1)) * |∑ r ∈ Finset.range (k + 1), st r| := by
        rw [stepCoeffReal, abs_mul, abs_of_pos (by positivity)]
        congr 2; exact Finset.sum_congr rfl fun r _ ↦ by simp only [st, tr, u]; ring
      exact (by rw [orbitCoeffSeq_succ]; split_ifs <;> simp :
        |orbitCoeffSeq d k (k + 1) - orbitCoeffSeq d k k| ≤ |stepCoeffReal d k k|).trans_lt
        (hcoeff ▸ (mul_lt_mul_of_pos_left hsum_lt (by positivity)).trans_eq (by simp [g]; ring))
/-- Uniform strict bound $|a_{k,n}^{(d)}| < 2^{k + 1}$ across all sequences `d` and steps `n`. -/
theorem abs_orbitCoeffSeq_lt (d : BinSeq) (k n : ℕ) : |orbitCoeffSeq d k n| < (2 : ℝ) ^ (k + 1) :=
  ((by rw [Finset.sum_range_sub, orbitCoeffSeq_at_zero, sub_zero] : |orbitCoeffSeq d k n| =
      |∑ j ∈ Finset.range n, (orbitCoeffSeq d k (j + 1) - orbitCoeffSeq d k j)|).trans_le
    ((Finset.abs_sum_le_sum_abs _ _).trans ((summable_abs_orbitCoeffSeq_sub d k).sum_le_tsum
      (Finset.range n) fun _ _ ↦ abs_nonneg _))).trans_lt (tsum_abs_orbitCoeffSeq_sub_lt d k)
/-- Uniform strict bound $|a_k^{(d)}| < 2^{k + 1}$ independent of the binary sequence `d`. -/
theorem abs_orbitCoeff_lt (d : BinSeq) (k : ℕ) : |orbitCoeff d k| < (2 : ℝ) ^ (k + 1) := by
  have hs : Summable fun j : ℕ ↦ ‖orbitCoeffSeq d k (j + 1) - orbitCoeffSeq d k j‖ := by
    simpa only [Real.norm_eq_abs] using summable_abs_orbitCoeffSeq_sub d k
  exact ((Real.norm_eq_abs _).symm.trans_le (norm_tsum_le_tsum_norm hs)).trans_lt
    (by simpa only [Real.norm_eq_abs] using tsum_abs_orbitCoeffSeq_sub_lt d k)
/-- Limiting orbit power series $Z^{(d)}(\beta) = \sum_{k=0}^{\infty} a_k^{(d)} (i\beta)^k$. -/
noncomputable def limitOrbit (d : BinSeq) (β : ℝ) : ℂ :=
  ∑' k : ℕ, (orbitCoeff d k : ℂ) * (Complex.I * (β : ℂ)) ^ k
theorem limitOrbit_def (d : BinSeq) (β : ℝ) :
    limitOrbit d β = ∑' k : ℕ, (orbitCoeff d k : ℂ) * (Complex.I * (β : ℂ)) ^ k := by
  unfold limitOrbit; rfl
@[simp] theorem limitOrbit_zero (d : BinSeq) : limitOrbit d 0 = (orbitCoeff d 0 : ℂ) :=
  (tsum_eq_single 0 fun k hk ↦ by simp [zero_pow hk]).trans (by simp)
private lemma norm_I_mul_ofReal_pow (β : ℝ) (k : ℕ) : ‖(Complex.I * (β : ℂ)) ^ k‖ = |β| ^ k := by
  rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
/-- For $|\beta| < 1 / 2$, the power series defining `limitOrbit d β` is summable. -/
theorem summable_limitOrbit_term {β : ℝ} (hβ : |β| < 1 / 2) (d : BinSeq) :
    Summable fun k : ℕ ↦ (orbitCoeff d k : ℂ) * (Complex.I * (β : ℂ)) ^ k := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by positivity) (by linarith : 2 * |β| < 1)).mul_left 2)
    fun k ↦ ?_; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I_mul_ofReal_pow]
  exact (mul_le_mul_of_nonneg_right (abs_orbitCoeff_lt d k).le (by positivity)).trans_eq
    (by rw [pow_succ', mul_pow]; ring)
/-- Convergence $Z_n^{(d)}(\beta) \to Z^{(d)}(\beta)$ for $|\beta| < 1 / 2$. -/
theorem tendsto_orbitPolyBeta {β : ℝ} (hβ : |β| < 1 / 2) (d : BinSeq) :
    Tendsto (fun n ↦ orbitPolyBeta d n β) atTop (nhds (limitOrbit d β)) := by
  rw [funext fun n ↦ orbitPolyBeta_eq_tsum d n β, limitOrbit_def]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (by positivity) (by linarith : 2 * |β| < 1)).mul_left 2)
    (fun k ↦ (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_orbitCoeffSeq d k)).mul_const _) (Eventually.of_forall fun n k ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I_mul_ofReal_pow]
  exact (mul_le_mul_of_nonneg_right (abs_orbitCoeffSeq_lt d k n).le (by positivity)).trans_eq
    (by rw [pow_succ', mul_pow]; ring)
/-- Canonical-representation invariance of `limitOrbit` on $|\beta| < 1 / 2$. -/
theorem limitOrbit_binDigits_binVal {β : ℝ} (hβ : |β| < 1 / 2) (d : BinSeq) :
    limitOrbit (binDigits (binVal d)) β = limitOrbit d β := by
  classical
  by_cases hd : IsCanonicalBinSeq d
  · rw [binDigits_binVal hd]
  · rw [isCanonicalBinSeq_iff] at hd; push Not at hd; rcases hd with ⟨hnot1, hex⟩
    let n₀ : ℕ := Nat.find hex; have hn₀_spec : ∀ k ≥ n₀, d k = 1 := fun k hk ↦
      (fin_two_eq_zero_or_one (d k)).resolve_left (Nat.find_spec hex k hk)
    have hn₀_pos : 0 < n₀ := by
      by_contra h0; obtain ⟨k, hk⟩ := hnot1; exact hk (hn₀_spec k (by omega))
    let m : ℕ := n₀ - 1; have hdm : d m = 0 := by
      by_contra hdm1; have hdm1' : d m = 1 := (fin_two_eq_zero_or_one (d m)).resolve_left hdm1
      exact Nat.find_min hex (m := m) (by omega) fun k hk ↦ by
        rcases eq_or_lt_of_le hk with rfl | hgt <;> [simp [hdm1']; simp [hn₀_spec k (by omega)]]
    let d' : BinSeq := fun k ↦ if k < m then d k else if k = m then 1 else 0
    have hd'_canon : IsCanonicalBinSeq d' := Or.inr fun N ↦ ⟨max N (m + 1), le_max_left _ _, by
      simp [d', show ¬ max N (m + 1) < m by omega, show max N (m + 1) ≠ m by omega]⟩
    have hpref_eq : binPrefixVal d' m = binPrefixVal d m :=
      Finset.sum_congr rfl fun k hk ↦ by simp [d', Finset.mem_range.mp hk]
    have htail_d : (fun k ↦ d (k + (m + 1))) = fun _ ↦ 1 :=
      funext fun k ↦ hn₀_spec (k + (m + 1)) (by omega)
    have htail_d' : (fun k ↦ d' (k + (m + 1))) = fun _ ↦ 0 := funext fun k ↦ by
      simp [d', show ¬ k + (m + 1) < m by omega, show k + (m + 1) ≠ m by omega]
    have hval_eq : binVal d = binVal d' := by
      rw [binVal_eq_binPrefixVal_add_tail d (m + 1), binVal_eq_binPrefixVal_add_tail d' (m + 1),
        binPrefixVal_succ, binPrefixVal_succ, hpref_eq, hdm, htail_d, htail_d', binVal_one,
        binVal_zero, show d' m = 1 by simp [d']]; simp
    rw [hval_eq, binDigits_binVal hd'_canon]; let t : ℂ := halfPlusIBeta β
    have hadd : ∀ (e : BinSeq) (a b : ℕ) (z : ℂ), iteratedBezierMap t e (a + b) z =
        iteratedBezierMap t e a (iteratedBezierMap t (fun k ↦ e (k + a)) b z) := fun e a b z ↦ by
      induction b generalizing z with | zero => simp | succ b ih =>
        rw [Nat.add_succ, iteratedBezierMap_succ, ih, iteratedBezierMap_succ, Nat.add_comm a b]
    have hcongr : ∀ {d₁ d₂ : BinSeq} {s : ℕ}, (∀ k < s, d₁ k = d₂ k) → ∀ z : ℂ,
        iteratedBezierMap t d₁ s z = iteratedBezierMap t d₂ s z := fun {d₁ d₂ s} h z ↦ by
      induction s generalizing z with | zero => rfl | succ s ih =>
        rw [iteratedBezierMap_succ, iteratedBezierMap_succ, h s (Nat.lt_succ_self s)]
        exact ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)) _
    have hall0 : ∀ r : ℕ, iteratedBezierMap t (fun _ ↦ 0) r 0 = 0 := fun r ↦ by
      induction r with | zero => rfl | succ r ih => simp [iteratedBezierMap_succ, ih]
    have hall1 : ∀ r : ℕ, iteratedBezierMap t (fun _ ↦ 1) r 0 = 1 - (1 - t) ^ r := fun r ↦ by
      have hfix : iteratedBezierMap t (fun _ ↦ 1) r 1 = 1 := by
        induction r with | zero => rfl | succ r ih =>
          rw [iteratedBezierMap_succ, linearBezierMap_one, show (1 - t) * 1 + t = 1 by ring, ih]
      have heq := iteratedBezierMap_eq t (fun _ ↦ 1) r 1
      rw [hfix, bezierSlopeFactor, show binOnesCount (fun _ ↦ 1) r = r by simp [binOnesCount],
        Nat.sub_self, pow_zero, mul_one, mul_one, bezierOrbitAt_def] at heq; linear_combination -heq
    have horb_d' : ∀ r : ℕ, orbitPolyBeta d' (m + 1 + r) β = iteratedBezierMap t d m t := fun r ↦ by
      rw [orbitPolyBeta_def, bezierOrbitAt_def, hadd, htail_d', hall0, iteratedBezierMap_succ,
        show d' m = 1 by simp [d'], linearBezierMap_one, mul_zero, zero_add]
      exact hcongr (fun k hk ↦ by simp [d', hk]) t
    have horb_d : ∀ r : ℕ, orbitPolyBeta d (m + 1 + r) β =
        iteratedBezierMap t d m (t * (1 - (1 - t) ^ r)) := fun r ↦ by
      rw [orbitPolyBeta_def, bezierOrbitAt_def, hadd, htail_d, hall1, iteratedBezierMap_succ, hdm,
        linearBezierMap_zero]
    have hsub : ∀ e : BinSeq,
        Tendsto (fun r : ℕ ↦ orbitPolyBeta e (m + 1 + r) β) atTop (nhds (limitOrbit e β)) :=
      fun e ↦ by simpa only [Nat.add_comm (m + 1)] using
        (tendsto_add_atTop_iff_nat (m + 1)).mpr (tendsto_orbitPolyBeta hβ e)
    have htend_d' := hsub d'; simp_rw [horb_d'] at htend_d'
    have htend_d := hsub d; simp_rw [horb_d] at htend_d; have hnorm_lt : ‖1 - t‖ < 1 := by
      have hsq : ‖1 - t‖ ^ 2 < 1 := by
        rw [← Complex.normSq_eq_norm_sq, show 1 - t = ((1 / 2 : ℝ) : ℂ) +
          ((-β : ℝ) : ℂ) * Complex.I by simp only [t, halfPlusIBeta]; push_cast; ring,
          Complex.normSq_add_mul_I]; linarith [sq_lt_sq.mpr (by simpa using hβ : |β| < |1 / 2|)]
      nlinarith [norm_nonneg (1 - t)]
    have hcont : Continuous (iteratedBezierMap t d m) :=
      (funext (iteratedBezierMap_eq t d m)) ▸ (continuous_const.mul continuous_id).add
        continuous_const
    have htend_arg : Tendsto (fun r : ℕ ↦ t * (1 - (1 - t) ^ r)) atTop (nhds t) := by
      simpa only [sub_zero, mul_one] using ((tendsto_const_nhds (x := (1 : ℂ))).sub
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm_lt)).const_mul t
    rw [tendsto_nhds_unique htend_d' tendsto_const_nhds,
      tendsto_nhds_unique htend_d (hcont.continuousAt.tendsto.comp htend_arg)]
/-- For every binary sequence `d` and step `n`, $a_{0,n}^{(d)} = r_n^{(d)}$. -/
theorem orbitCoeffSeq_zero (d : BinSeq) (n : ℕ) : orbitCoeffSeq d 0 n = binPrefixVal d n := by
  induction n with | zero => simp | succ n ih =>
    rw [orbitCoeffSeq_succ, binPrefixVal_succ, ih]; rcases fin_two_eq_zero_or_one (d n) with h0 | h1
    · simp [h0]
    · simp [h1, (by decide : (1 : Fin 2) ≠ 0), stepCoeffReal]
/-- The constant-term limit satisfies $a_0^{(d)} = \pi(d)$. -/
theorem orbitCoeff_zero (d : BinSeq) : orbitCoeff d 0 = binVal d := by
  have htend := tendsto_orbitCoeffSeq d 0; rw [funext (orbitCoeffSeq_zero d)] at htend
  exact tendsto_nhds_unique htend (tendsto_binPrefixVal d)
/-- For every binary sequence `d` and step `n`, $a_{1,n}^{(d)} = 2\,\mathrm{T}(r_n^{(d)})$. -/
theorem orbitCoeffSeq_one (d : BinSeq) (n : ℕ) :
    orbitCoeffSeq d 1 n = 2 * takagi (binPrefixVal d n) := by
  induction n with | zero => simp | succ n ih =>
    rw [orbitCoeffSeq_succ, binPrefixVal_succ, ih]; rcases fin_two_eq_zero_or_one (d n) with h0 | h1
    · simp [h0]
    · have hu_le : binOnesCount d n ≤ n := binOnesCount_le d n; have hstep1 : stepCoeffReal d 1 n =
          ((n : ℝ) + 1 - 2 * (binOnesCount d n : ℝ)) / (2 : ℝ) ^ n := by
        rw [stepCoeffReal, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, pow_one, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero,
          Nat.choose_one_right, Nat.sub_self, mul_one]
        rw [Nat.cast_sub (by omega : binOnesCount d n ≤ n + 1), Nat.cast_add, Nat.cast_one,
          pow_succ']; field_simp; ring
      simp only [h1, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, Fin.coe_ofNat_eq_mod, Nat.one_mod,
        Nat.cast_one, hstep1]
      have hinc := takagi_binPrefixVal_add_two_pow_inv d (Nat.le_add_right n 1)
      rw [Nat.cast_add, Nat.cast_one, pow_succ'] at hinc; rw [pow_succ']
      field_simp at hinc ⊢; linarith
/-- The linear-term limit satisfies $a_1^{(d)} = 2\,\mathrm{T}(\pi(d))$. -/
theorem orbitCoeff_one (d : BinSeq) : orbitCoeff d 1 = 2 * takagi (binVal d) := by
  have htend := tendsto_orbitCoeffSeq d 1; rw [funext (orbitCoeffSeq_one d)] at htend
  exact tendsto_nhds_unique htend
    (((continuous_const.mul continuous_takagi).continuousAt.tendsto).comp (tendsto_binPrefixVal d))
/-- Real coefficient function $a_k(\alpha) = a_k^{(\pi^{-1}(\alpha))}$. -/
noncomputable def coeffFn (k : ℕ) (α : ℝ) : ℝ := orbitCoeff (binDigits α) k
theorem coeffFn_def (k : ℕ) (α : ℝ) : coeffFn k α = orbitCoeff (binDigits α) k := by
  unfold coeffFn; rfl
/-- On `[0, 1]`, the zeroth coefficient function is $a_0(\alpha) = \alpha$. -/
theorem coeffFn_zero {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) : coeffFn 0 α = α := by
  rw [coeffFn_def, orbitCoeff_zero, binVal_binDigits hα]
/-- On `[0, 1]`, the first coefficient function is $a_1(\alpha) = 2\,\mathrm{T}(\alpha)$. -/
theorem coeffFn_one {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) : coeffFn 1 α = 2 * takagi α := by
  rw [coeffFn_def, orbitCoeff_one, binVal_binDigits hα]
/-- Quadratic-remainder bound $\|Z^{(d)}(\beta) - (a_0^{(d)} + i a_1^{(d)}\beta)\| \le
8\beta^2 / (1 - 2|\beta|)$ for $|\beta| < 1 / 2$. -/
theorem norm_limitOrbit_sub_linear_le {β : ℝ} (hβ : |β| < 1 / 2) (d : BinSeq) :
    ‖limitOrbit d β - ((orbitCoeff d 0 : ℂ) + Complex.I * (orbitCoeff d 1 : ℂ) * (β : ℂ))‖ ≤
      8 * β ^ 2 / (1 - 2 * |β|) := by
  have hs0 := summable_limitOrbit_term hβ d
  have hs1 := (summable_nat_add_iff 1).mpr hs0; have hs2 := (summable_nat_add_iff 1).mpr hs1
  have hsplit : limitOrbit d β = (orbitCoeff d 0 : ℂ) + Complex.I * (orbitCoeff d 1 : ℂ) * (β : ℂ) +
      ∑' m : ℕ, (orbitCoeff d (m + 2) : ℂ) * (Complex.I * (β : ℂ)) ^ (m + 2) := by
    rw [limitOrbit_def, hs0.tsum_eq_zero_add, hs1.tsum_eq_zero_add]; simp [pow_one]; ring
  rw [hsplit, add_sub_cancel_left]
  have hmaj : Summable fun m : ℕ ↦ (8 * β ^ 2) * (2 * |β|) ^ m :=
    (summable_geometric_of_lt_one (by positivity) (by linarith : 2 * |β| < 1)).mul_left _
  have hterm_le : ∀ m : ℕ, ‖(orbitCoeff d (m + 2) : ℂ) * (Complex.I * (β : ℂ)) ^ (m + 2)‖ ≤
      (8 * β ^ 2) * (2 * |β|) ^ m := fun m ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I_mul_ofReal_pow]
    refine (mul_le_mul_of_nonneg_right (abs_orbitCoeff_lt d (m + 2)).le (by positivity)).trans_eq ?_
    rw [show (2 : ℝ) ^ (m + 3) = 8 * (2 : ℝ) ^ m by rw [pow_add]; norm_num; ring,
      show |β| ^ (m + 2) = |β| ^ m * β ^ 2 by rw [pow_add, sq_abs], mul_pow]; ring
  exact (norm_tsum_le_tsum_norm hs2.norm).trans
    ((hs2.norm.tsum_le_tsum hterm_le hmaj).trans_eq (by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith : 2 * |β| < 1),
        div_eq_mul_inv]))
/-- Tangent vector field $\mathbf{v}(\alpha) = (\mathrm{d}/\mathrm{d}\beta)\,
Z^{(\pi^{-1}(\alpha))}(\beta)|_{\beta = 0}$ along the linear Bézier segment. -/
noncomputable def bezierVectorField (α : ℝ) : ℂ := deriv (fun β : ℝ ↦ limitOrbit (binDigits α) β) 0
theorem bezierVectorField_def (α : ℝ) :
    bezierVectorField α = deriv (fun β : ℝ ↦ limitOrbit (binDigits α) β) 0 := by
  unfold bezierVectorField; rfl
/-- At $\beta = 0$, $\beta \mapsto Z^{(\pi^{-1}(\alpha))}(\beta)$ has derivative
$2 i\,\mathrm{T}(\alpha)$ for every $\alpha \in [0, 1]$. -/
theorem hasDerivAt_limitOrbit_zero {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun β : ℝ ↦ limitOrbit (binDigits α) β) (2 * Complex.I * (takagi α : ℂ)) 0 := by
  let d : BinSeq := binDigits α
  have hd1 : Complex.I * (orbitCoeff d 1 : ℂ) = 2 * Complex.I * (takagi α : ℂ) := by
    rw [orbitCoeff_one, binVal_binDigits hα]; push_cast; ring
  rw [← hd1, hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < min (1 / 4) (ε / 16))]
    with β hβ_ball; simp only [Metric.mem_ball, Real.dist_eq, sub_zero, lt_min_iff] at hβ_ball
  rcases hβ_ball with ⟨hβ4, hβε⟩
  simp only [zero_add, limitOrbit_zero, Complex.real_smul, Real.norm_eq_abs]
  rw [show limitOrbit d β - (orbitCoeff d 0 : ℂ) - (β : ℂ) * (Complex.I * (orbitCoeff d 1 : ℂ)) =
      limitOrbit d β - ((orbitCoeff d 0 : ℂ) + Complex.I * (orbitCoeff d 1 : ℂ) * (β : ℂ)) by ring]
  have hdiv : 8 * β ^ 2 / (1 - 2 * |β|) ≤ (16 * |β|) * |β| := by
    rw [div_le_iff₀ (by linarith)]; have : β ^ 2 = |β| * |β| := by rw [← sq, sq_abs]
    nlinarith [abs_nonneg β]
  exact (norm_limitOrbit_sub_linear_le (by linarith) d).trans
    (hdiv.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg β)))
/-- Value of `bezierVectorField` on $[0, 1]$: $\mathbf{v}(\alpha) = 2 i\,\mathrm{T}(\alpha)$. -/
theorem bezierVectorField_eq {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    bezierVectorField α = 2 * Complex.I * (takagi α : ℂ) := (hasDerivAt_limitOrbit_zero hα).deriv
end Papers.arxiv_2401_16178
