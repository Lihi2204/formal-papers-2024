module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew J. Young, Henry D. Pfister, "On the
   maximal L1 influence of real-valued boolean functions", arXiv:2406.10772,
   https://arxiv.org/abs/2406.10772. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10772.Derivatives
public import CslibFrontier.Foundations.BooleanAnalysis.TribesInfluence
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 6: Tribes Tightness and Non-Vacuity Witnesses

This module formalizes Section 6 of Young and Pfister (arXiv:2406.10772), showing the sharpness
of Theorem `theorem_real_kkl` using the Ben-Or–Linial Tribes function (reusing
`Cslib.BitString.tribes`, `Cslib.BitString.expect_bitVal_tribes`, and
`Cslib.BitString.influence_tribes`), together with concrete intended-domain non-vacuity witnesses
for all main theorems of the paper.

## Main definitions

* `signedTribes`: the $\{-1, 1\}$-valued Tribes function on $s \ell$ bits (`main.tex:612-616`).
* `tribesSubseq`, `tribesSeq`: full Boolean-valued sequence achieving the Tribes subsequence
  $n = m 2^{m + k}$ for any fixed $k \in \mathbb{Z}$ (`main.tex:655-682`).
* `avgSign`, `scaledAvgSign`: concrete real-valued monotone symmetric sequences witnessing joint
  non-vacuity of Theorem `theorem_real_kkl`, `theorem_real_kkl_of_M0_eq_zero`,
  `equation_real_kkl_bounded`, `eventually_deriv_ge_of_monotone_symmetric`, and
  `eventually_deriv_ge_of_weak_monotone_symmetric`.

## Main results

* `pBiasedL1Influence_signedTribes`, `pBiasedVar_signedTribes`, `signedTribes_influence_div_var`,
  `logb_two_exp_one`: exact influence, variance, influence-to-variance ratio of Tribes, and
  $\log_2 e = (\ln 2)^{-1}$ (`main.tex:618-628, 651`).
* `tendsto_signedTribes_kklRatio_zero`: asymptotic limit $\frac{1}{2} \frac{\log_2 e}{1 - e^{-1}}$
  along $n = m 2^m$ (`main.tex:630-653`).
* `tendsto_signedTribes_kklRatio_shift`: asymptotic limit
  $\frac{1}{2} 2^k \frac{\log_2 e}{1 - e^{-2^k}}$ along $n = m 2^{m + k}$ (`main.tex:655-677`).
* `tribesSeq_liminf_le`, `exists_tribes_liminf_le`: for every $\varepsilon > 0$, there exists a
  sequence $f_n : \{-1, 1\}^n \to \{-1, 1\}$ with positive variance whose KKL $\liminf$ is at most
  $\frac{1}{2} \log_2 e + \varepsilon$ (`main.tex:678-682`).

## References

* A. J. Young and H. D. Pfister, *On the maximal $L^1$ influence of real-valued boolean
  functions*, arXiv:2406.10772 (2024), Section 6.
* M. Ben-Or and N. Linial, *Collective coin flipping*, in *Randomness and Computation*, Academic
  Press (1990), 91–115.
-/

public section

namespace Papers.arxiv_2406_10772

open Cslib.BitString Filter Set
open scoped BigOperators Topology ENNReal

private theorem pBiasedVar_eq_expect_sq_sub_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → ℝ) :
    pBiasedVar p f = bernoulliAverage p (fun x ↦ f x ^ 2) - bernoulliAverage p f ^ 2 := by
  have h1 := pBiasedVar_eq_sum_sq hp0 hp1 f
  have h2 := pBiased_parseval hp0 hp1 f
  rw [pBiasedLpNorm_two_sq hp0.le hp1.le] at h2
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun S : Finset ι ↦ pBiasedFourierCoeff p f S ^ 2) (Finset.mem_univ (∅ : Finset ι))
  rw [pBiasedFourierCoeff_empty] at hsplit
  linarith

private theorem pBiasedVar_pos_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f : (ι → Bool) → ℝ} {x y : ι → Bool}
    (hxy : f x ≠ f y) : 0 < pBiasedVar p f := by
  have hvar : pBiasedVar p f = bernoulliAverage p (fun z ↦ (f z - bernoulliAverage p f) ^ 2) := by
    rw [pBiasedVar_eq_expect_sq_sub_sq hp0 hp1]
    have hexp : (fun z ↦ (f z - bernoulliAverage p f) ^ 2) =
        fun z ↦ f z ^ 2 - (2 * bernoulliAverage p f) * f z + bernoulliAverage p f ^ 2 := by
      funext z; ring
    rw [hexp, bernoulliAverage_add, bernoulliAverage_sub, bernoulliAverage_const_mul,
      bernoulliAverage_const]
    ring
  rw [hvar]
  have hex : ∃ z : ι → Bool, f z ≠ bernoulliAverage p f := by
    by_cases hx : f x = bernoulliAverage p f
    · exact ⟨y, fun hy ↦ hxy (hx.trans hy.symm)⟩
    · exact ⟨x, hx⟩
  obtain ⟨z, hz⟩ := hex
  have hterm : 0 < bernoulliWeight p z * (f z - bernoulliAverage p f) ^ 2 :=
    mul_pos (bernoulliWeight_pos hp0 hp1 z) (sq_pos_of_ne_zero (sub_ne_zero.mpr hz))
  have hle := Finset.single_le_sum
    (f := fun w : ι → Bool ↦ bernoulliWeight p w * (f w - bernoulliAverage p f) ^ 2)
    (fun w _ ↦ mul_nonneg (bernoulliWeight_pos hp0 hp1 w).le (sq_nonneg _)) (Finset.mem_univ z)
  exact lt_of_lt_of_le hterm hle

private theorem tauPlus_eq_update' {ι : Type*} [DecidableEq ι] (i : ι) (x : ι → Bool) :
    tauPlus i x = Function.update x i true := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [tauPlus_apply_self]
  · simp [tauPlus_apply_of_ne hj, Function.update_of_ne hj]

private theorem tauMinus_eq_update' {ι : Type*} [DecidableEq ι] (i : ι) (x : ι → Bool) :
    tauMinus i x = Function.update x i false := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [tauMinus_apply_self]
  · simp [tauMinus_apply_of_ne hj, Function.update_of_ne hj]

private theorem pBiasedVar_comp_cast {p : ℝ} {m n : ℕ} (h : m = n)
    (f : (Fin n → Bool) → ℝ) :
    pBiasedVar p (fun x : Fin m → Bool ↦ f (x ∘ Fin.cast h.symm)) = pBiasedVar p f := by
  subst h
  rfl

private theorem maxL1Influence_comp_cast (p : ℝ) {m n : ℕ} (h : m = n)
    (f : (Fin n → Bool) → ℝ) :
    maxL1Influence p (fun x : Fin m → Bool ↦ f (x ∘ Fin.cast h.symm)) = maxL1Influence p f := by
  subst h
  rfl

section TribesExact

/-! ### Exact influence, variance, and ratio of Tribes (`main.tex:612-628`) -/

/-- The $\{-1, 1\}$-valued Tribes function on `s * ℓ` bits (`s` disjoint tribes of width `ℓ`),
defined as `boolToSign (Cslib.BitString.tribes ℓ s x)` (`main.tex:612-616`). -/
def signedTribes (ℓ s : ℕ) (x : Fin (s * ℓ) → Bool) : ℝ :=
  boolToSign (tribes ℓ s x)

/-- `signedTribes` takes values strictly in `{-1, 1}`. -/
theorem signedTribes_mem_sign (ℓ s : ℕ) (x : Fin (s * ℓ) → Bool) :
    signedTribes ℓ s x = 1 ∨ signedTribes ℓ s x = -1 := by
  unfold signedTribes
  cases tribes ℓ s x <;> simp

/-- Exact $L^1$ influence of `signedTribes` under the uniform measure $p = 1/2$
(`main.tex:618-620`), reusing `Cslib.BitString.influence_tribes`:
$$I_i = 2^{-(\ell - 1)} \left(1 - 2^{-\ell}\right)^{s - 1}.$$ -/
theorem pBiasedL1Influence_signedTribes (ℓ s : ℕ) (i : Fin (s * ℓ)) :
    pBiasedL1Influence (1 / 2) i (signedTribes ℓ s) =
      (2⁻¹ : ℝ) ^ (ℓ - 1) * (1 - (2⁻¹ : ℝ) ^ ℓ) ^ (s - 1) := by
  rw [← influence_tribes (w := ℓ) (s := s) i]
  rw [pBiasedL1Influence_eq (by norm_num) (by norm_num) i (signedTribes ℓ s)]
  rw [bernoulliAverage_one_half, influence, Finset.mul_expect]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  simp only [signedTribes, tauPlus_eq_update', tauMinus_eq_update', derivative]
  cases tribes ℓ s (Function.update x i true) <;>
    cases tribes ℓ s (Function.update x i false) <;> norm_num

/-- All coordinates of `signedTribes ℓ s` have equal $L^1$ influence, so for $s \ell > 0$,
`maxL1Influence` equals the single-coordinate influence. -/
theorem maxL1Influence_signedTribes {ℓ s : ℕ} (hℓ : 0 < ℓ) (hs : 0 < s) :
    maxL1Influence (1 / 2) (signedTribes ℓ s) =
      (2⁻¹ : ℝ) ^ (ℓ - 1) * (1 - (2⁻¹ : ℝ) ^ ℓ) ^ (s - 1) :=
  maxL1Influence_eq_of_const (Nat.mul_pos hs hℓ) (signedTribes ℓ s) _ fun i ↦
    pBiasedL1Influence_signedTribes ℓ s i

/-- Exact variance of `signedTribes` under the uniform measure $p = 1/2$ (`main.tex:622-624`),
reusing `Cslib.BitString.expect_bitVal_tribes`:
$$\mathrm{var}(\mathrm{Tribes}_{\ell, s}) =
  4 \left(1 - 2^{-\ell}\right)^s \left(1 - \left(1 - 2^{-\ell}\right)^s\right).$$ -/
theorem pBiasedVar_signedTribes (ℓ s : ℕ) :
    pBiasedVar (1 / 2) (signedTribes ℓ s) =
      4 * (1 - (2⁻¹ : ℝ) ^ ℓ) ^ s * (1 - (1 - (2⁻¹ : ℝ) ^ ℓ) ^ s) := by
  rw [pBiasedVar_eq_expect_sq_sub_sq (by norm_num) (by norm_num)]
  have hsq : bernoulliAverage (1 / 2) (fun x ↦ signedTribes ℓ s x ^ 2) = 1 := by
    have h1 : (fun x ↦ signedTribes ℓ s x ^ 2) = fun _ ↦ (1 : ℝ) := funext fun x ↦ by
      rcases signedTribes_mem_sign ℓ s x with h | h <;> rw [h] <;> norm_num
    rw [h1, bernoulliAverage_const]
  have hmean : bernoulliAverage (1 / 2) (signedTribes ℓ s) =
      1 - 2 * (1 - (2⁻¹ : ℝ) ^ ℓ) ^ s := by
    rw [bernoulliAverage_one_half]
    have hpt : (fun x ↦ signedTribes ℓ s x) = fun x ↦ 2 * bitVal ℝ (tribes ℓ s x) - 1 := by
      funext x
      unfold signedTribes
      cases tribes ℓ s x <;> norm_num
    rw [hpt, Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const,
      expect_bitVal_tribes]
    ring
  rw [hsq, hmean]
  ring

/-- Strict positivity of the variance of `signedTribes ℓ s` for $\ell \ge 1, s \ge 1$. -/
theorem pBiasedVar_signedTribes_pos {ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hs : 1 ≤ s) :
    0 < pBiasedVar (1 / 2) (signedTribes ℓ s) := by
  rw [pBiasedVar_signedTribes]
  have hinv_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ ℓ := by positivity
  have hinv_lt : (2⁻¹ : ℝ) ^ ℓ < 1 := by
    calc (2⁻¹ : ℝ) ^ ℓ ≤ (2⁻¹ : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hℓ
      _ < 1 := by norm_num
  have hbase_pos : 0 < 1 - (2⁻¹ : ℝ) ^ ℓ := by linarith
  have hbase_lt : 1 - (2⁻¹ : ℝ) ^ ℓ < 1 := by linarith
  have hpow_pos : 0 < (1 - (2⁻¹ : ℝ) ^ ℓ) ^ s := pow_pos hbase_pos s
  have hpow_lt : (1 - (2⁻¹ : ℝ) ^ ℓ) ^ s < 1 := by
    calc (1 - (2⁻¹ : ℝ) ^ ℓ) ^ s ≤ (1 - (2⁻¹ : ℝ) ^ ℓ) ^ 1 :=
          pow_le_pow_of_le_one hbase_pos.le hbase_lt.le hs
      _ < 1 := by rwa [pow_one]
  have : 0 < 1 - (1 - (2⁻¹ : ℝ) ^ ℓ) ^ s := by linarith
  positivity

/-- Exact ratio of $L^1$ influence to variance for `signedTribes ℓ s` (`main.tex:625-628`):
$$\frac{I_i}{\mathrm{var}} =
  \frac{2^{-(\ell - 1)}}{4 (1 - 2^{-\ell}) (1 - (1 - 2^{-\ell})^s)}.$$ -/
theorem signedTribes_influence_div_var {ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hs : 1 ≤ s) (i : Fin (s * ℓ)) :
    pBiasedL1Influence (1 / 2) i (signedTribes ℓ s) / pBiasedVar (1 / 2) (signedTribes ℓ s) =
      (2⁻¹ : ℝ) ^ (ℓ - 1) /
        (4 * (1 - (2⁻¹ : ℝ) ^ ℓ) * (1 - (1 - (2⁻¹ : ℝ) ^ ℓ) ^ s)) := by
  rw [pBiasedL1Influence_signedTribes, pBiasedVar_signedTribes]
  set b : ℝ := 1 - (2⁻¹ : ℝ) ^ ℓ
  have hinv_lt : (2⁻¹ : ℝ) ^ ℓ < 1 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hℓ).trans_lt (by norm_num)
  have hbase_pos : 0 < b := by simp only [b]; linarith
  have hpow_ne : b ^ (s - 1) ≠ 0 := (pow_pos hbase_pos _).ne'
  have hsplit : b ^ s = b ^ (s - 1) * b := by
    rw [← pow_succ, Nat.sub_add_cancel hs]
  rw [hsplit]
  have hvar_pos := pBiasedVar_signedTribes_pos hℓ hs
  rw [pBiasedVar_signedTribes] at hvar_pos
  change 0 < 4 * b ^ s * (1 - b ^ s) at hvar_pos
  rw [hsplit] at hvar_pos
  have h1s_ne : 1 - b ^ (s - 1) * b ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hvar_pos
    exact lt_irrefl 0 hvar_pos
  field_simp [hpow_ne, hbase_pos.ne', h1s_ne]

end TribesExact

section TribesAsymptotics

/-! ### Asymptotics along $n = m 2^m$ and $n = m 2^{m + k}$ (`main.tex:630-682`) -/

/-- The base-2 logarithm of $e$ equals $(\ln 2)^{-1}$ (`main.tex:651, 676, 681`). -/
theorem logb_two_exp_one : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by
  rw [Real.logb, Real.log_exp, one_div]

private theorem tendsto_inv_two_pow_nhdsGT_zero :
    Tendsto (fun m : ℕ ↦ (2⁻¹ : ℝ) ^ m) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  · exact Eventually.of_forall fun m ↦ by change (0 : ℝ) < (2⁻¹ : ℝ) ^ m; positivity

private theorem tendsto_one_sub_inv_two_pow_rpow (k : ℤ) :
    Tendsto (fun m : ℕ ↦ (1 - (2⁻¹ : ℝ) ^ m) ^ ((2 : ℝ) ^ m * (2 : ℝ) ^ k))
      atTop (𝓝 (Real.exp (-(2 : ℝ) ^ k))) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    simpa using h1.log (by norm_num)
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (1 - t)) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa [Real.log_one] using hderiv.tendsto_slope_zero_right
  have hcomp : Tendsto (fun m : ℕ ↦ ((2⁻¹ : ℝ) ^ m)⁻¹ * Real.log (1 - (2⁻¹ : ℝ) ^ m))
      atTop (𝓝 (-1)) :=
    hslope.comp tendsto_inv_two_pow_nhdsGT_zero
  have hmul : Tendsto (fun m : ℕ ↦
      ((2 : ℝ) ^ m * (2 : ℝ) ^ k) * Real.log (1 - (2⁻¹ : ℝ) ^ m))
      atTop (𝓝 (-(2 : ℝ) ^ k)) := by
    have h1 := hcomp.const_mul ((2 : ℝ) ^ k)
    rw [mul_neg_one] at h1
    refine h1.congr fun m ↦ ?_
    rw [inv_pow, inv_inv]
    ring
  have hexp := (Real.continuous_exp.tendsto _).comp hmul
  refine Tendsto.congr' ?_ hexp
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hpos : 0 < 1 - (2⁻¹ : ℝ) ^ m := by
    have hlt : (2⁻¹ : ℝ) ^ m < 1 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans_lt (by norm_num)
    linarith
  change Real.exp (((2 : ℝ) ^ m * (2 : ℝ) ^ k) * Real.log (1 - (2⁻¹ : ℝ) ^ m)) =
    (1 - (2⁻¹ : ℝ) ^ m) ^ ((2 : ℝ) ^ m * (2 : ℝ) ^ k)
  rw [Real.rpow_def_of_pos hpos, mul_comm]

/-- Subsequence $n_j = 2^{j + r_0} (j + m_0)$ where $m_0 = |k| + 1$ and $r_0 = m_0 + k \ge 1$,
realizing $n = m 2^{m + k}$ for a fixed integer shift $k \in \mathbb{Z}$ (`main.tex:655`). -/
def tribesSubseq (k : ℤ) (j : ℕ) : ℕ :=
  2 ^ (j + ((k.natAbs + 1 : ℤ) + k).toNat) * (j + (k.natAbs + 1))

private theorem tribesSubseq_strictMono (k : ℤ) : StrictMono (tribesSubseq k) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  unfold tribesSubseq
  have h1 : 2 ^ (j + ((k.natAbs + 1 : ℤ) + k).toNat) <
      2 ^ (j + 1 + ((k.natAbs + 1 : ℤ) + k).toNat) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2 : j + (k.natAbs + 1) < j + 1 + (k.natAbs + 1) := by omega
  exact Nat.mul_lt_mul_of_lt_of_lt h1 h2

/-- Asymptotic limit of the KKL ratio of Tribes along $n = m 2^{m + k}$ for any fixed
$k \in \mathbb{Z}$ (`main.tex:655-677`):
$$\lim_{j \to \infty} \frac{\max_i I_i(\mathrm{Tribes}_{m, s})}
    {\mathrm{var}(\mathrm{Tribes}_{m, s}) \frac{\ln n}{n}}
  = \frac{1}{2} 2^k \frac{\log_2 e}{1 - e^{-2^k}}.$$ -/
theorem tendsto_signedTribes_kklRatio_shift (k : ℤ) :
    Tendsto (fun j : ℕ ↦
      let ℓ := j + (k.natAbs + 1)
      let s := 2 ^ (j + ((k.natAbs + 1 : ℤ) + k).toNat)
      maxL1Influence (1 / 2) (signedTribes ℓ s) /
        (pBiasedVar (1 / 2) (signedTribes ℓ s) *
          (Real.log ((s * ℓ : ℕ) : ℝ) / ((s * ℓ : ℕ) : ℝ))))
      atTop (𝓝 ((1 / 2 : ℝ) * (2 : ℝ) ^ k *
        (Real.logb 2 (Real.exp 1) / (1 - Real.exp (-(2 : ℝ) ^ k))))) := by
  set m₀ : ℕ := k.natAbs + 1
  set r₀ : ℕ := ((m₀ : ℤ) + k).toNat
  have hr₀_eq : (r₀ : ℤ) = (m₀ : ℤ) + k := Int.toNat_of_nonneg (by omega)
  have hpow_rel : ∀ j : ℕ, ((2 ^ (j + r₀) : ℕ) : ℝ) = (2 : ℝ) ^ (j + m₀) * (2 : ℝ) ^ k := by
    intro j
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) (j + r₀),
      ← zpow_natCast (2 : ℝ) (j + m₀), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    omega
  -- Limit 1: (1 - 2^{-ℓ}) → 1
  have hlim1 : Tendsto (fun j : ℕ ↦ 1 - (2⁻¹ : ℝ) ^ (j + m₀)) atTop (𝓝 1) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat m₀)
    simpa using tendsto_const_nhds.sub h0
  -- Limit 2: (1 - 2^{-ℓ})^s → exp(-2^k)
  have hlim2 : Tendsto (fun j : ℕ ↦ (1 - (2⁻¹ : ℝ) ^ (j + m₀)) ^ (2 ^ (j + r₀)))
      atTop (𝓝 (Real.exp (-(2 : ℝ) ^ k))) := by
    have h0 := (tendsto_one_sub_inv_two_pow_rpow k).comp (tendsto_add_atTop_nat m₀)
    refine h0.congr fun j ↦ ?_
    change (1 - (2⁻¹ : ℝ) ^ (j + m₀)) ^ ((2 : ℝ) ^ (j + m₀) * (2 : ℝ) ^ k) =
      (1 - (2⁻¹ : ℝ) ^ (j + m₀)) ^ (2 ^ (j + r₀))
    rw [← hpow_rel j, Real.rpow_natCast]
  -- Limit 3: ℓ / (ℓ + k + log ℓ / log 2) → 1
  have hlim3 : Tendsto (fun j : ℕ ↦
      ((j + m₀ : ℕ) : ℝ) /
        (((j + m₀ : ℕ) : ℝ) + (k : ℝ) + Real.log ((j + m₀ : ℕ) : ℝ) / Real.log 2))
      atTop (𝓝 1) := by
    have hdiv_k : Tendsto (fun j : ℕ ↦ (k : ℝ) / ((j + m₀ : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat m₀))
    have hdiv_log : Tendsto (fun j : ℕ ↦
        Real.log ((j + m₀ : ℕ) : ℝ) / ((j + m₀ : ℕ) : ℝ) / Real.log 2) atTop (𝓝 0) := by
      have hlo := (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero
      have hcomp := hlo.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat m₀))
      simpa [Real.rpow_one] using hcomp.div_const (Real.log 2)
    have hden : Tendsto (fun j : ℕ ↦
        1 + (k : ℝ) / ((j + m₀ : ℕ) : ℝ) +
          Real.log ((j + m₀ : ℕ) : ℝ) / ((j + m₀ : ℕ) : ℝ) / Real.log 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.add hdiv_k).add hdiv_log
    have hinv := hden.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine Tendsto.congr' ?_ hinv
    filter_upwards [Filter.eventually_ge_atTop 1] with j _
    have hℓ_pos : (0 : ℝ) < ((j + m₀ : ℕ) : ℝ) := by exact_mod_cast (show 0 < j + m₀ by omega)
    have hl2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp [hℓ_pos.ne', hl2_ne]
  -- Combine limits
  have h1me_ne : 1 - Real.exp (-(2 : ℝ) ^ k) ≠ 0 := by
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
    have hlt : Real.exp (-(2 : ℝ) ^ k) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h2k)
    linarith
  have hden_lim : Tendsto (fun j : ℕ ↦
      4 * (1 - (2⁻¹ : ℝ) ^ (j + m₀)) * (1 - (1 - (2⁻¹ : ℝ) ^ (j + m₀)) ^ (2 ^ (j + r₀))))
      atTop (𝓝 (4 * 1 * (1 - Real.exp (-(2 : ℝ) ^ k)))) :=
    (tendsto_const_nhds.mul hlim1).mul (tendsto_const_nhds.sub hlim2)
  have hnum_lim : Tendsto (fun j : ℕ ↦
      (2 * (2 : ℝ) ^ k / Real.log 2) *
        (((j + m₀ : ℕ) : ℝ) /
          (((j + m₀ : ℕ) : ℝ) + (k : ℝ) + Real.log ((j + m₀ : ℕ) : ℝ) / Real.log 2)))
      atTop (𝓝 (2 * (2 : ℝ) ^ k / Real.log 2 * 1)) :=
    hlim3.const_mul _
  have hquot := hnum_lim.div hden_lim (by
    rw [mul_one]
    exact mul_ne_zero four_ne_zero h1me_ne)
  have htarget : 2 * (2 : ℝ) ^ k / Real.log 2 * 1 / (4 * 1 * (1 - Real.exp (-(2 : ℝ) ^ k))) =
      (1 / 2 : ℝ) * (2 : ℝ) ^ k * (Real.logb 2 (Real.exp 1) / (1 - Real.exp (-(2 : ℝ) ^ k))) := by
    rw [logb_two_exp_one]
    field_simp [h1me_ne, (Real.log_pos one_lt_two).ne']
    ring
  rw [htarget] at hquot
  refine Tendsto.congr' ?_ hquot
  filter_upwards [Filter.eventually_ge_atTop 1] with j _
  dsimp only [Pi.div_apply]
  set ℓ := j + m₀
  set s := 2 ^ (j + r₀)
  have hs_eq : 2 ^ (j + ((k.natAbs + 1 : ℤ) + k).toNat) = s := rfl
  have hℓ1 : 1 ≤ ℓ := by omega
  have hs1 : 1 ≤ s := Nat.one_le_two_pow
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_eq : ((s * ℓ : ℕ) : ℝ) = (s : ℝ) * (ℓ : ℝ) := Nat.cast_mul s ℓ
  have hlogn : Real.log ((s * ℓ : ℕ) : ℝ) =
      (((ℓ : ℝ) + (k : ℝ)) + Real.log (ℓ : ℝ) / Real.log 2) * Real.log 2 := by
    rw [hn_eq, Real.log_mul hs_pos.ne' hℓ_pos.ne', hpow_rel j,
      Real.log_mul (by positivity) (zpow_pos two_pos k).ne',
      Real.log_pow, Real.log_zpow]
    field_simp [hl2_pos.ne']
    ring
  have hlogn_pos : 0 < Real.log ((s * ℓ : ℕ) : ℝ) := by
    have hgt1 : (1 : ℝ) < ((s * ℓ : ℕ) : ℝ) := by
      have : 1 < s * ℓ := by
        have h2 : 2 ≤ s := by
          have : 1 ≤ j + r₀ := by omega
          exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) this)
        nlinarith
      exact_mod_cast this
    exact Real.log_pos hgt1
  have hmax : maxL1Influence (1 / 2) (signedTribes ℓ s) =
      pBiasedL1Influence (1 / 2) ⟨0, Nat.mul_pos hs1 hℓ1⟩ (signedTribes ℓ s) := by
    rw [maxL1Influence_signedTribes hℓ1 hs1, pBiasedL1Influence_signedTribes]
  have hrat := signedTribes_influence_div_var hℓ1 hs1 ⟨0, Nat.mul_pos hs1 hℓ1⟩
  have hprod : (2⁻¹ : ℝ) ^ (ℓ - 1) * ((s * ℓ : ℕ) : ℝ) = 2 * (2 : ℝ) ^ k * (ℓ : ℝ) := by
    rw [hn_eq, hpow_rel j]
    have h2 : (2⁻¹ : ℝ) ^ (ℓ - 1) * (2 : ℝ) ^ ℓ = 2 := by
      have hsplit : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hℓ1]
      rw [hsplit, inv_pow]
      field_simp [(by positivity : (2 : ℝ) ^ (ℓ - 1) ≠ 0)]
    calc (2⁻¹ : ℝ) ^ (ℓ - 1) * ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ k * (ℓ : ℝ))
        = ((2⁻¹ : ℝ) ^ (ℓ - 1) * (2 : ℝ) ^ ℓ) * (2 : ℝ) ^ k * (ℓ : ℝ) := by ring
      _ = 2 * (2 : ℝ) ^ k * (ℓ : ℝ) := by rw [h2]
  have hden_ne : 4 * (1 - (2⁻¹ : ℝ) ^ ℓ) * (1 - (1 - (2⁻¹ : ℝ) ^ ℓ) ^ s) ≠ 0 := by
    have hinv_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ ℓ := by positivity
    have hinv_lt : (2⁻¹ : ℝ) ^ ℓ < 1 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hℓ1).trans_lt (by norm_num)
    have hbase_pos : 0 < 1 - (2⁻¹ : ℝ) ^ ℓ := by linarith
    have hbase_lt : 1 - (2⁻¹ : ℝ) ^ ℓ < 1 := by linarith
    have hpow_lt : (1 - (2⁻¹ : ℝ) ^ ℓ) ^ s < 1 :=
      (pow_le_pow_of_le_one hbase_pos.le hbase_lt.le hs1).trans_lt (by rwa [pow_one])
    have h1s : 0 < 1 - (1 - (2⁻¹ : ℝ) ^ ℓ) ^ s := by linarith
    positivity
  have hsum_ne : (ℓ : ℝ) + (k : ℝ) + Real.log (ℓ : ℝ) / Real.log 2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hlogn
    exact hlogn_pos.ne' hlogn
  symm
  change maxL1Influence (1 / 2) (signedTribes ℓ s) /
      (pBiasedVar (1 / 2) (signedTribes ℓ s) * (Real.log ((s * ℓ : ℕ) : ℝ) / ((s * ℓ : ℕ) : ℝ))) =
    (2 * (2 : ℝ) ^ k / Real.log 2 *
      ((ℓ : ℝ) / ((ℓ : ℝ) + (k : ℝ) + Real.log (ℓ : ℝ) / Real.log 2))) /
    (4 * (1 - (2⁻¹ : ℝ) ^ ℓ) * (1 - (1 - (2⁻¹ : ℝ) ^ ℓ) ^ s))
  rw [hmax, div_mul_eq_div_div, hrat, div_div_eq_mul_div, ← mul_div_right_comm, hprod, hlogn]
  field_simp [hden_ne, hl2_pos.ne', hsum_ne]

/-- Asymptotic limit of the KKL ratio of Tribes along $n = m 2^m$ (`main.tex:630-653`):
$$\lim_{m \to \infty} \frac{\max_i I_i(\mathrm{Tribes}_{m, 2^m})}
    {\mathrm{var}(\mathrm{Tribes}_{m, 2^m}) \frac{\ln (m 2^m)}{m 2^m}}
  = \frac{1}{2} \frac{\log_2 e}{1 - e^{-1}}.$$ -/
theorem tendsto_signedTribes_kklRatio_zero :
    Tendsto (fun m : ℕ ↦
      maxL1Influence (1 / 2) (signedTribes m (2 ^ m)) /
        (pBiasedVar (1 / 2) (signedTribes m (2 ^ m)) *
          (Real.log ((2 ^ m * m : ℕ) : ℝ) / ((2 ^ m * m : ℕ) : ℝ))))
      atTop (𝓝 ((1 / 2 : ℝ) * (Real.logb 2 (Real.exp 1) / (1 - Real.exp (-1))))) := by
  have h := tendsto_signedTribes_kklRatio_shift 0
  simp only [Int.natAbs_zero, zero_add, add_zero, zpow_zero, mul_one] at h
  rw [← tendsto_add_atTop_iff_nat 1]
  exact h

/-- A full sequence of $\{-1, 1\}$-valued Boolean functions on all $n \in \mathbb{N}$ that places
`signedTribes` along the subsequence $n = m 2^{m + k}$ and the first-coordinate dictator elsewhere
(`main.tex:655-682`). -/
noncomputable def tribesSeq (k : ℤ) (n : ℕ) (x : Fin n → Bool) : ℝ :=
  @dite ℝ (∃ j : ℕ, 2 ^ (j + ((k.natAbs + 1 : ℤ) + k).toNat) * (j + (k.natAbs + 1)) = n)
    (Classical.propDecidable _)
    (fun h ↦ signedTribes (Classical.choose h + (k.natAbs + 1))
      (2 ^ (Classical.choose h + ((k.natAbs + 1 : ℤ) + k).toNat))
      (x ∘ Fin.cast (Classical.choose_spec h)))
    (fun _ ↦ if hn : 0 < n then boolToSign (x ⟨0, hn⟩) else 1)

/-- Every function in `tribesSeq k` takes values in `{-1, 1}`. -/
theorem tribesSeq_mem_sign (k : ℤ) (n : ℕ) (x : Fin n → Bool) :
    tribesSeq k n x = 1 ∨ tribesSeq k n x = -1 := by
  unfold tribesSeq
  split_ifs with h hn
  · exact signedTribes_mem_sign _ _ _
  · cases x ⟨0, hn⟩ <;> simp
  · exact Or.inl rfl

private theorem signedTribes_cast_eq {k : ℤ} {j₁ j₂ n : ℕ}
    (h1 : 2 ^ (j₁ + ((k.natAbs + 1 : ℤ) + k).toNat) * (j₁ + (k.natAbs + 1)) = n)
    (h2 : 2 ^ (j₂ + ((k.natAbs + 1 : ℤ) + k).toNat) * (j₂ + (k.natAbs + 1)) = n)
    (x : Fin n → Bool) :
    signedTribes (j₁ + (k.natAbs + 1)) (2 ^ (j₁ + ((k.natAbs + 1 : ℤ) + k).toNat))
      (x ∘ Fin.cast h1) =
    signedTribes (j₂ + (k.natAbs + 1)) (2 ^ (j₂ + ((k.natAbs + 1 : ℤ) + k).toNat))
      (x ∘ Fin.cast h2) := by
  have hj : j₁ = j₂ := (tribesSubseq_strictMono k).injective (h1.trans h2.symm)
  subst hj
  rfl

/-- Every function in `tribesSeq k` for $n \ge 1$ has strictly positive uniform variance. -/
theorem tribesSeq_var_pos (k : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    0 < pBiasedVar (1 / 2) (tribesSeq k n) := by
  classical
  by_cases h : ∃ j : ℕ, 2 ^ (j + ((k.natAbs + 1 : ℤ) + k).toNat) * (j + (k.natAbs + 1)) = n
  · have hfn : tribesSeq k n = fun x ↦
        signedTribes (Classical.choose h + (k.natAbs + 1))
          (2 ^ (Classical.choose h + ((k.natAbs + 1 : ℤ) + k).toNat))
          (x ∘ Fin.cast (Classical.choose_spec h)) := by
      funext x
      unfold tribesSeq
      simp only [h, ↓reduceDIte]
    rw [hfn, pBiasedVar_comp_cast (Classical.choose_spec h).symm]
    exact pBiasedVar_signedTribes_pos (by omega) Nat.one_le_two_pow
  · have hn0 : 0 < n := by omega
    have hfn : tribesSeq k n = fun x : Fin n → Bool ↦ boolToSign (x ⟨0, hn0⟩) := by
      funext x
      unfold tribesSeq
      simp only [h, ↓reduceDIte, hn0]
    rw [hfn]
    exact pBiasedVar_pos_of_ne (by norm_num) (by norm_num)
      (x := fun _ ↦ true) (y := fun _ ↦ false) (by norm_num)

/-- Asymptotic $\liminf$ upper bound for `tribesSeq k` (`main.tex:674-677`):
$$\liminf_{n \to \infty} \frac{\max_i I_i(f_n)}{\mathrm{var}(f_n) \frac{\ln n}{n}}
  \le \frac{1}{2} 2^k \frac{\log_2 e}{1 - e^{-2^k}}.$$ -/
theorem tribesSeq_liminf_le (k : ℤ) :
    Filter.liminf (fun n ↦ ENNReal.ofReal (kklRatio (1 / 2) (tribesSeq k) n)) atTop ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ k *
        (Real.logb 2 (Real.exp 1) / (1 - Real.exp (-(2 : ℝ) ^ k)))) := by
  set L : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ k *
    (Real.logb 2 (Real.exp 1) / (1 - Real.exp (-(2 : ℝ) ^ k))))
  have hsub_lim : Tendsto
      (fun j ↦ ENNReal.ofReal (kklRatio (1 / 2) (tribesSeq k) (tribesSubseq k j)))
      atTop (𝓝 L) := by
    have hreal := tendsto_signedTribes_kklRatio_shift k
    have heq : ∀ j : ℕ, kklRatio (1 / 2) (tribesSeq k) (tribesSubseq k j) =
        maxL1Influence (1 / 2)
          (signedTribes (j + (k.natAbs + 1)) (2 ^ (j + ((k.natAbs + 1 : ℤ) + k).toNat))) /
        (pBiasedVar (1 / 2)
          (signedTribes (j + (k.natAbs + 1)) (2 ^ (j + ((k.natAbs + 1 : ℤ) + k).toNat))) *
          (Real.log ((tribesSubseq k j : ℕ) : ℝ) / ((tribesSubseq k j : ℕ) : ℝ))) := by
      intro j
      classical
      have hex : ∃ j' : ℕ,
          2 ^ (j' + ((k.natAbs + 1 : ℤ) + k).toNat) * (j' + (k.natAbs + 1)) =
            tribesSubseq k j := ⟨j, rfl⟩
      have hfn : tribesSeq k (tribesSubseq k j) =
          signedTribes (j + (k.natAbs + 1)) (2 ^ (j + ((k.natAbs + 1 : ℤ) + k).toNat)) := by
        funext x
        unfold tribesSeq
        simp only [hex, ↓reduceDIte]
        exact signedTribes_cast_eq (Classical.choose_spec hex) rfl x
      exact kklRatio_of_eq hfn
    simp_rw [heq]
    exact (ENNReal.continuous_ofReal.tendsto _).comp hreal
  by_contra hgt
  push Not at hgt
  obtain ⟨r, hLr, hrli⟩ := exists_between hgt
  have hev : ∀ᶠ n in atTop, r < ENNReal.ofReal (kklRatio (1 / 2) (tribesSeq k) n) :=
    Filter.eventually_lt_of_lt_liminf hrli
  have hcomp_ev : ∀ᶠ j in atTop,
      r ≤ ENNReal.ofReal (kklRatio (1 / 2) (tribesSeq k) (tribesSubseq k j)) :=
    ((tribesSubseq_strictMono k).tendsto_atTop.eventually hev).mono fun _ h ↦ h.le
  have hrL : r ≤ L := ge_of_tendsto hsub_lim hcomp_ev
  exact not_lt_of_ge hrL hLr

/-- **Sharpness of Theorem `theorem_real_kkl` at $p = 1/2$** (`main.tex:678-682`):
letting $k \to -\infty$, for every $\varepsilon > 0$ there exists a sequence of Boolean-valued
functions $f_n : \{-1, 1\}^n \to \{-1, 1\}$ with strictly positive variance for all $n \ge 1$ such
that
$$\liminf_{n \to \infty} \frac{\max_i \|f_n^{(i)}\|_1}{\mathrm{var}(f_n) \frac{\ln n}{n}}
  \le \frac{1}{2} \log_2 e + \varepsilon.$$ -/
theorem exists_tribes_liminf_le {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ∀ n : ℕ, (Fin n → Bool) → ℝ,
      (∀ n x, f n x = 1 ∨ f n x = -1) ∧
      (∀ n, 1 ≤ n → 0 < pBiasedVar (1 / 2) (f n)) ∧
      Filter.liminf (fun n ↦ ENNReal.ofReal (kklRatio (1 / 2) f n)) atTop ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.logb 2 (Real.exp 1) + ε) := by
  have hderiv : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) 1 0 := by
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-1) 0 := by
      simpa using (hasDerivAt_neg (0 : ℝ)).exp
    simpa using h1.const_sub 1
  have hslope : Tendsto (fun u : ℝ ↦ u⁻¹ * (1 - Real.exp (-u))) (𝓝[>] 0) (𝓝 1) := by
    simpa [Real.exp_zero] using hderiv.tendsto_slope_zero_right
  have hinv : Tendsto (fun u : ℝ ↦ u / (1 - Real.exp (-u))) (𝓝[>] 0) (𝓝 1) := by
    have h1 := hslope.inv₀ one_ne_zero
    rw [inv_one] at h1
    refine Tendsto.congr' ?_ h1
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu_pos : 0 < u := hu
    have h1me : 0 < 1 - Real.exp (-u) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos))
    field_simp [hu_pos.ne', h1me.ne']
  have hlim_nat : Tendsto (fun K : ℕ ↦
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) *
        (Real.logb 2 (Real.exp 1) / (1 - Real.exp (-(2 : ℝ) ^ (-(K : ℤ))))))
      atTop (𝓝 ((1 / 2 : ℝ) * Real.logb 2 (Real.exp 1))) := by
    have hcomp := (hinv.comp tendsto_inv_two_pow_nhdsGT_zero).const_mul
      ((1 / 2 : ℝ) * Real.logb 2 (Real.exp 1))
    rw [mul_one] at hcomp
    refine hcomp.congr fun K ↦ ?_
    dsimp only [Function.comp_apply]
    have h2 : (2⁻¹ : ℝ) ^ K = (2 : ℝ) ^ (-(K : ℤ)) := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [h2]
    ring
  have hev := hlim_nat.eventually (Iio_mem_nhds (show (1 / 2 : ℝ) * Real.logb 2 (Real.exp 1) <
    (1 / 2 : ℝ) * Real.logb 2 (Real.exp 1) + ε by linarith))
  obtain ⟨K, hK⟩ := hev.exists
  refine ⟨tribesSeq (-(K : ℤ)), tribesSeq_mem_sign _, fun _ hn ↦ tribesSeq_var_pos _ hn, ?_⟩
  exact (tribesSeq_liminf_le (-(K : ℤ))).trans (ENNReal.ofReal_le_ofReal hK.le)

end TribesAsymptotics

section NonVacuityWitnesses

/-! ### Concrete intended-domain non-vacuity witnesses -/

/-- Normalized average sign function $f_n(x) = \frac{1}{n} \sum_{i=1}^n x_i$, a non-constant,
monotone, transitive-symmetric, genuinely real-valued (non-Boolean for $n \ge 2$) sequence with
$\|f_n\|_\infty \le 1$. -/
noncomputable def avgSign (n : ℕ) (x : Fin n → Bool) : ℝ :=
  if n = 0 then 0 else (∑ i : Fin n, boolToSign (x i)) / (n : ℝ)

/-- `avgSign n` is monotone for every `n`. -/
theorem avgSign_monotone (n : ℕ) : Monotone (avgSign n) := by
  intro x y hxy
  unfold avgSign
  split_ifs with hn
  · exact le_rfl
  · refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg n)
    have hi := hxy i
    cases hx : x i <;> cases hy : y i
    · simp
    · norm_num
    · rw [hx, hy] at hi; have htf := le_antisymm hi (Bool.false_le true); cases htf
    · simp

/-- `avgSign n` is invariant under every coordinate permutation, hence transitive-symmetric. -/
theorem avgSign_isPretransitive (n : ℕ) :
    MulAction.IsPretransitive (aut (avgSign n)) (Fin n) := by
  refine isPretransitive_aut_of_eq_top ?_
  rw [eq_top_iff]
  intro π _
  rw [mem_aut]
  intro x
  unfold avgSign
  split_ifs with hn
  · rfl
  · congr 1
    exact Equiv.sum_comp π (fun i ↦ boolToSign (x i))

/-- Uniform supremum norm bound `supNorm (avgSign n) ≤ 1`. -/
theorem avgSign_supNorm_le_one (n : ℕ) : supNorm (avgSign n) ≤ 1 := by
  rw [supNorm_le_iff]
  intro x
  unfold avgSign
  split_ifs with hn
  · norm_num
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos]
    calc |∑ i : Fin n, boolToSign (x i)|
        ≤ ∑ i : Fin n, |boolToSign (x i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _ : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by cases x i <;> norm_num
      _ = (n : ℝ) := by simp

/-- Strictly positive $p$-biased variance of `avgSign n` for all $n \ge 1$ and $0 < p < 1$. -/
theorem avgSign_var_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n) :
    0 < pBiasedVar p (avgSign n) := by
  refine pBiasedVar_pos_of_ne hp0 hp1 (x := fun _ ↦ true) (y := fun _ ↦ false) ?_
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold avgSign
  simp only [hn0, ↓reduceIte, boolToSign_true, boolToSign_false, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_neg]
  rw [div_self hn_pos.ne', neg_div, div_self hn_pos.ne']
  norm_num

/-- Joint non-vacuity witness for `equation_real_kkl_bounded`,
`eventually_deriv_ge_of_monotone_symmetric`, and `eventually_deriv_ge_of_weak_monotone_symmetric`
at any $0 < p < 1$, using the concrete real-valued monotone symmetric sequence `avgSign`. -/
theorem witness_monotone_symmetric_real_kkl {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ n, Monotone (avgSign n)) ∧
    (∀ n, MulAction.IsPretransitive (aut (avgSign n)) (Fin n)) ∧
    (∀ n, supNorm (avgSign n) ≤ 1) ∧
    (∀ᶠ n in atTop, 0 < pBiasedVar p (avgSign n)) ∧
    IsWeaklyMonotoneSeq p avgSign ∧
    IsWeaklySymmetricSeq p avgSign ∧
    (∀ᶠ n : ℕ in atTop,
      (9 / 10 : ℝ) * (1 / (1 + |Real.log (p / (1 - p))|)) *
        pBiasedVar p (avgSign n) * Real.log n ≤
        deriv (fun q ↦ bernoulliAverage q (avgSign n)) p) := by
  have hvar : ∀ᶠ n in atTop, 0 < pBiasedVar p (avgSign n) :=
    (Filter.eventually_ge_atTop 1).mono fun _ hn ↦ avgSign_var_pos hp0 hp1 hn
  refine ⟨avgSign_monotone, avgSign_isPretransitive, avgSign_supNorm_le_one, hvar,
    isWeaklyMonotoneSeq_of_eventually (Eventually.of_forall fun n ↦
      monotone_isWeaklyMonotone p (avgSign_monotone n)),
    isWeaklySymmetricSeq_of_eventually (Eventually.of_forall fun n ↦ by
      have := avgSign_isPretransitive n
      exact isPretransitive_isWeaklySymmetric p (avgSign n)), ?_⟩
  have hev := eventually_deriv_ge_of_monotone_symmetric hp0 hp1 zero_lt_one avgSign
    avgSign_monotone avgSign_isPretransitive avgSign_supNorm_le_one hvar
  simpa only [mul_one] using hev

/-- Scaled sequence $g_n(x) = \frac{1}{n + 1} \mathrm{avgSign}_n(x)$ with $M_0 = 0$ and strictly
positive variance for all $n \ge 1$. -/
noncomputable def scaledAvgSign (n : ℕ) (x : Fin n → Bool) : ℝ :=
  avgSign n x / ((n : ℝ) + 1)

/-- Joint non-vacuity witness for the $M_0 = 0$ case (`theorem_real_kkl_of_M0_eq_zero`):
`scaledAvgSign` has strictly positive variance, $\mathrm{var}(g_n) = o(n^\varepsilon)$, $M_0 = 0$,
and consequently its KKL ratio exceeds every real constant $K$ in the $\liminf$. -/
theorem witness_real_kkl_M0_eq_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ᶠ n in atTop, 0 < pBiasedVar p (scaledAvgSign n)) ∧
    (∀ ε : ℝ, 0 < ε →
      (fun n : ℕ ↦ pBiasedVar p (scaledAvgSign n)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ ε) ∧
    kklM0 p scaledAvgSign = 0 ∧
    (∀ K : ℝ, ENNReal.ofReal K ≤
      Filter.liminf (fun n ↦ ENNReal.ofReal (kklRatio p scaledAvgSign n)) atTop) := by
  have hsup : ∀ n, supNorm (scaledAvgSign n) ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    rw [supNorm_le_iff]
    intro x
    unfold scaledAvgSign
    have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [abs_div, abs_of_pos hden]
    exact div_le_div_of_nonneg_right
      ((abs_le_supNorm (avgSign n) x).trans (avgSign_supNorm_le_one n)) hden.le
  have hvar_pos : ∀ᶠ n in atTop, 0 < pBiasedVar p (scaledAvgSign n) := by
    refine (Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_
    refine pBiasedVar_pos_of_ne hp0 hp1 (x := fun _ ↦ true) (y := fun _ ↦ false) ?_
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    unfold scaledAvgSign avgSign
    simp only [hn0, ↓reduceIte, boolToSign_true, boolToSign_false, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_neg]
    rw [div_self hn_pos.ne', neg_div, div_self hn_pos.ne']
    intro heq
    have h1 := (div_left_inj₀ hden.ne').mp heq
    norm_num at h1
  have hvar_littleo : ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ ↦ pBiasedVar p (scaledAvgSign n)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ ε := by
    intro ε hε
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ε) atTop atTop :=
      (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
    filter_upwards [hlim.eventually (Filter.eventually_ge_atTop (1 / c))] with n hn
    have hsn1 : supNorm (scaledAvgSign n) ≤ 1 :=
      (hsup n).trans ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    have hv_nn : 0 ≤ pBiasedVar p (scaledAvgSign n) := pBiasedVar_nonneg hp0.le hp1.le _
    have hv_le : pBiasedVar p (scaledAvgSign n) ≤ 1 :=
      (pBiasedVar_le_supNorm_sq hp0.le hp1.le _).trans
        (by nlinarith [hsn1, supNorm_nonneg (scaledAvgSign n)])
    rw [Real.norm_of_nonneg hv_nn, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) ε)]
    have : 1 ≤ c * (n : ℝ) ^ ε := (div_le_iff₀' hc).mp hn
    linarith
  have hM0 : kklM0 p scaledAvgSign = 0 := by
    rw [← le_zero_iff]
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h0
    have hle : kklM0 p scaledAvgSign ≤
        Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop :=
      kklM0_le_limsup_of_le fun n ↦ (maxL2ToL1Ratio_le_supNorm hp0 hp1 _).trans (hsup n)
    exact hle.trans (le_of_eq hlim.limsup_eq)
  exact ⟨hvar_pos, hvar_littleo, hM0, fun K ↦
    theorem_real_kkl_of_M0_eq_zero hp0 hp1 scaledAvgSign hvar_pos hvar_littleo hM0 K⟩

/-- Joint non-vacuity witness for `theorem_kkl_boolean_one_half` and `tribesSeq_liminf_le`:
`tribesSeq 0` is Boolean-valued, has strictly positive variance for all $n \ge 1$, and its
normalized KKL $\liminf$ is pinned between $1/2$ and $\frac{1}{2} \frac{\log_2 e}{1 - e^{-1}}$. -/
theorem witness_tribes_kkl_boolean :
    (∀ n x, tribesSeq 0 n x = 1 ∨ tribesSeq 0 n x = -1) ∧
    (∀ᶠ n in atTop, 0 < pBiasedVar (1 / 2) (tribesSeq 0 n)) ∧
    ENNReal.ofReal (1 / 2) ≤
      Filter.liminf (fun n ↦ ENNReal.ofReal (kklRatio (1 / 2) (tribesSeq 0) n)) atTop ∧
    Filter.liminf (fun n ↦ ENNReal.ofReal (kklRatio (1 / 2) (tribesSeq 0) n)) atTop ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * (Real.logb 2 (Real.exp 1) / (1 - Real.exp (-1)))) := by
  have hvar : ∀ᶠ n in atTop, 0 < pBiasedVar (1 / 2) (tribesSeq 0 n) :=
    (Filter.eventually_ge_atTop 1).mono fun _ hn ↦ tribesSeq_var_pos 0 hn
  have hlow := theorem_kkl_boolean_one_half (tribesSeq 0) (tribesSeq_mem_sign 0) hvar
  have hhigh := tribesSeq_liminf_le 0
  simp only [zpow_zero, mul_one] at hhigh
  exact ⟨tribesSeq_mem_sign 0, hvar, hlow, hhigh⟩

end NonVacuityWitnesses

end Papers.arxiv_2406_10772
