/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2401_14108.NonResonance

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Compact Wiener Embeddings, Simple Resonance, and Spectral Decomposition

This module formalizes the compact Wiener space embeddings of Section 2 (`PeriodicWiener.inclCLM`
is compact for `m < n`) and the simple resonance setup, resonant operators, kernel/range submodules,
projection $Q$, and bounded right inverse $\mathcal{K}^{-1} Q$ of Section 3 in `arXiv:2401.14108v1`.

## Main declarations

* `PeriodicWiener.isCompactOperator_inclCLM`: compactness of the inclusion
  `PeriodicWiener n →L[ℝ] PeriodicWiener m` for `m < n`, giving compact embeddings
  $Z \hookrightarrow Y \hookrightarrow X$.
* `muCoeff`, `nuCoeff`, `resMultiplier`,
  `IsSimpleResonance`: real and imaginary Fourier coefficients $\mu_k, \nu_k$,
  undamped symbols $\delta_k$, and simple resonance hypothesis `(R)`.
* `resLinOp`, `resQuadOp`, `resPerturbOp`,
  `resFullOp`: resonant operators $\mathcal{K}, \mathcal{F}, \mathcal{G}, A$
  from `\eqref{eqR1}`–`\eqref{eqR2}`, linked to `IsTravellingWaveSolution` via
  `resFullOp_eq_zero_iff_isTravellingWaveSolution`.
* `resKernelSubmodule`, `resRangeSubmodule`,
  `resProjCLM`, `resRightInvCLM`,
  `resLinEquiv`: kernel $R_1^\kappa$, range $R_2^\kappa$, projection $Q$,
  partial inverse $\mathcal{K}^{-1} Q$, and restricted Banach isomorphism.

## Source correspondence

* `P3.tex` (`arXiv:2401.14108v1`):
  * Section 2 (`\label{per}`, line 155, compact embeddings $Z \hookrightarrow Y \hookrightarrow X$):
    `PeriodicWiener.isCompactOperator_inclCLM`.
  * Section 3 (`\label{res}`, lines 358–393, hypothesis `(R)`, `\eqref{eqR1}`–`\eqref{eqR4}`):
    `IsSimpleResonance`, `resLinOp`,
    `resQuadOp`, `resPerturbOp`, `resFullOp`,
    `resKernelSubmodule`, `resRangeSubmodule`,
    `resProjCLM`, `resRightInvCLM`,
    `resLinEquiv`.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2401_14108

namespace PeriodicWiener

/-! ### Compact embeddings `PeriodicWiener n →L[ℝ] PeriodicWiener m` for `m < n` -/

section CompactEmbedding

private theorem ofReal_coeff_zero_re {m : ℕ} (U : PeriodicWiener m) :
    ((coeff U 0).re : ℂ) = coeff U 0 := by
  have h := coeff_neg_mode U 0
  rw [neg_zero, RCLike.star_def] at h
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp h.symm).symm

private theorem isCompactOperator_smulRight {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (ℓ : E →L[ℝ] ℝ) (v : F) :
    IsCompactOperator (ℓ.smulRight v) :=
  (isCompactOperator_of_locallyCompactSpace_dom ℓ).clm_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight v)

/-- Continuous linear operator extracting the Hermitian mode pair at `±k₀` (`k₀ ≠ 0`). -/
def modePairCLM (m n : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) :
    PeriodicWiener n →L[ℝ] PeriodicWiener m :=
  (Complex.reCLM.comp (coeffCLM n k₀)).smulRight (pairMode m k₀ hk₀ 1) +
    (Complex.imCLM.comp (coeffCLM n k₀)).smulRight (pairMode m k₀ hk₀ Complex.I)

theorem modePairCLM_apply_eq_pairMode (m n : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0)
    (U : PeriodicWiener n) :
    modePairCLM m n k₀ hk₀ U = pairMode m k₀ hk₀ (coeff U k₀) := by
  have hne : -k₀ ≠ k₀ := fun h ↦ hk₀ (by omega)
  refine ext_coeff fun k ↦ ?_
  unfold modePairCLM
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, coeffCLM_apply, coeff_add, coeff_smul, coeff_pairMode]
  by_cases h1 : k = k₀
  · subst h1; simp [Complex.re_add_im]
  · by_cases h2 : k = -k₀
    · subst h2
      simp only [hne, ↓reduceIte, star_one, mul_one, RCLike.star_def, Complex.conj_I]
      apply Complex.ext <;> simp
    · simp [h1, h2]

theorem coeff_modePairCLM (m n : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (U : PeriodicWiener n) (k : ℤ) :
    coeff (modePairCLM m n k₀ hk₀ U) k = if k = k₀ ∨ k = -k₀ then coeff U k else 0 := by
  have hne : -k₀ ≠ k₀ := fun h ↦ hk₀ (by omega)
  rw [modePairCLM_apply_eq_pairMode, coeff_pairMode]
  by_cases h1 : k = k₀
  · subst h1; simp
  · by_cases h2 : k = -k₀
    · subst h2; simp [hne, coeff_neg_mode]
    · simp [h1, h2]

private def truncCLM (m n N : ℕ) : PeriodicWiener n →L[ℝ] PeriodicWiener m :=
  (Complex.reCLM.comp (coeffCLM n 0)).smulRight (constMode m 1) +
    ∑ j ∈ Finset.range N, modePairCLM m n ((j + 1 : ℕ) : ℤ) (by omega)

private theorem isCompactOperator_truncCLM (m n N : ℕ) : IsCompactOperator (truncCLM m n N) := by
  let S := compactOperator (RingHom.id ℝ) (PeriodicWiener n) (PeriodicWiener m)
  change truncCLM m n N ∈ S
  exact S.add_mem (isCompactOperator_smulRight _ _) (S.sum_mem fun _ _ ↦
    S.add_mem (isCompactOperator_smulRight _ _) (isCompactOperator_smulRight _ _))

private theorem coeff_truncCLM (m n N : ℕ) (U : PeriodicWiener n) (k : ℤ) :
    coeff (truncCLM m n N U) k = if k.natAbs ≤ N then coeff U k else 0 := by
  unfold truncCLM
  rw [add_apply, coeff_add, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, coeffCLM_apply, coeff_smul, coeff_constMode, FunLike.coe_sum,
    Finset.sum_apply, coeff_sum]
  simp_rw [coeff_modePairCLM]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, Complex.ofReal_one, mul_one, Int.natAbs_zero, Nat.zero_le]
    rw [ofReal_coeff_zero_re, Finset.sum_eq_zero (fun j _ ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h (by omega)), add_zero]
  · simp only [hk0, ↓reduceIte, mul_zero, zero_add]
    by_cases hle : k.natAbs ≤ N
    · simp only [hle, ↓reduceIte]
      have hj₀ : k.natAbs - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (k.natAbs - 1)]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
      · exact fun _ _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      · exact fun habs ↦ absurd hj₀ habs
    · simp only [hle, ↓reduceIte]
      exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h (by have := Finset.mem_range.mp hj; omega)

private theorem opNorm_inclCLM_sub_truncCLM_le {m n : ℕ} (h : m < n) (N : ℕ) :
    ‖inclCLM h.le - truncCLM m n N‖ ≤ ((N + 1 : ℝ) ^ (n - m))⁻¹ := by
  have hbase_pos : (0 : ℝ) < (N + 1 : ℝ) ^ (n - m) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hbase_pos.le) fun U ↦ ?_
  rw [norm_def, norm_def]
  have hterm (k : ℤ) : wienerWeight m k * ‖coeff ((inclCLM h.le - truncCLM m n N) U) k‖ ≤
      ((N + 1 : ℝ) ^ (n - m))⁻¹ * (wienerWeight n k * ‖coeff U k‖) := by
    rw [sub_apply, coeff_sub, coeff_inclCLM, coeff_truncCLM]
    by_cases hle : k.natAbs ≤ N
    · simp only [hle, ↓reduceIte, sub_self, norm_zero, mul_zero]
      exact mul_nonneg (inv_nonneg.mpr hbase_pos.le)
        (mul_nonneg (wienerWeight_nonneg n k) (norm_nonneg _))
    · simp only [hle, ↓reduceIte, sub_zero]
      have hk0 : k ≠ 0 := by omega
      have hpow : (N + 1 : ℝ) ^ (n - m) ≤ (k.natAbs : ℝ) ^ (n - m) :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : N + 1 ≤ k.natAbs)) (n - m)
      have hn_eq : wienerWeight n k = (k.natAbs : ℝ) ^ m * (k.natAbs : ℝ) ^ (n - m) := by
        rw [wienerWeight_of_ne_zero n hk0, ← pow_add, Nat.add_sub_of_le h.le]
      have hw : wienerWeight m k ≤ ((N + 1 : ℝ) ^ (n - m))⁻¹ * wienerWeight n k := by
        rw [wienerWeight_of_ne_zero m hk0, hn_eq, inv_mul_eq_div, le_div_iff₀ hbase_pos]
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
      exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
  exact (((inclCLM h.le - truncCLM m n N) U).summable_weight_norm_coeff.tsum_le_tsum hterm
    (U.summable_weight_norm_coeff.mul_left _)).trans_eq (tsum_mul_left ..)

/-- For `m < n`, the inclusion `PeriodicWiener n →L[ℝ] PeriodicWiener m` is a compact operator. -/
theorem isCompactOperator_inclCLM {m n : ℕ} (h : m < n) : IsCompactOperator (inclCLM h.le) := by
  refine isCompactOperator_of_tendsto (F := truncCLM m n) (l := atTop) ?_
    (Eventually.of_forall (isCompactOperator_truncCLM m n))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [norm_sub_rev, one_div]
  refine (opNorm_inclCLM_sub_truncCLM_le h N).trans (inv_anti₀ (by positivity) ?_)
  simpa using pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) N] : (1 : ℝ) ≤ N + 1)
    (by omega : 1 ≤ n - m)

end CompactEmbedding

end PeriodicWiener

/-! ### Real Fourier coefficients, multipliers, and simple resonance -/

section SimpleResonance

/-- Real part $\mu_k = \mathrm{Re}(h_k)$ of the `k`-th Fourier coefficient of `h`. -/
def muCoeff {m : ℕ} (h : PeriodicWiener m) (k : ℤ) : ℝ := (PeriodicWiener.coeff h k).re

/-- Definitional equation for `muCoeff`. -/
theorem muCoeff_def {m : ℕ} (h : PeriodicWiener m) (k : ℤ) :
    muCoeff h k = (PeriodicWiener.coeff h k).re := (rfl)

/-- Imaginary part $\nu_k = \mathrm{Im}(h_k)$ of the `k`-th Fourier coefficient of `h`. -/
def nuCoeff {m : ℕ} (h : PeriodicWiener m) (k : ℤ) : ℝ := (PeriodicWiener.coeff h k).im

/-- Definitional equation for `nuCoeff`. -/
theorem nuCoeff_def {m : ℕ} (h : PeriodicWiener m) (k : ℤ) :
    nuCoeff h k = (PeriodicWiener.coeff h k).im := (rfl)

@[simp] theorem muCoeff_neg {m : ℕ} (h : PeriodicWiener m) (k : ℤ) :
    muCoeff h (-k) = muCoeff h k := by
  rw [muCoeff_def, muCoeff_def, PeriodicWiener.coeff_neg_mode, RCLike.star_def, Complex.conj_re]

@[simp] theorem nuCoeff_neg {m : ℕ} (h : PeriodicWiener m) (k : ℤ) :
    nuCoeff h (-k) = -nuCoeff h k := by
  rw [nuCoeff_def, nuCoeff_def, PeriodicWiener.coeff_neg_mode, RCLike.star_def, Complex.conj_im]

@[simp] theorem nuCoeff_zero {m : ℕ} (h : PeriodicWiener m) : nuCoeff h 0 = 0 := by
  have h0 := nuCoeff_neg h 0; rw [neg_zero] at h0; linarith

/-- Decomposition `coeff h k = muCoeff h k + nuCoeff h k * I`. -/
theorem coeff_eq_muCoeff_add_nuCoeff_I {m : ℕ} (h : PeriodicWiener m) (k : ℤ) :
    PeriodicWiener.coeff h k = (muCoeff h k : ℂ) + (nuCoeff h k : ℂ) * Complex.I :=
  (Complex.re_add_im (PeriodicWiener.coeff h k)).symm

/-- `coeff h k = 0` if and only if both `muCoeff h k = 0` and `nuCoeff h k = 0`. -/
theorem coeff_eq_zero_iff_muCoeff_nuCoeff {m : ℕ} (h : PeriodicWiener m) (k : ℤ) :
    PeriodicWiener.coeff h k = 0 ↔ muCoeff h k = 0 ∧ nuCoeff h k = 0 := by
  rw [Complex.ext_iff, muCoeff_def, nuCoeff_def]; simp

/-- Undamped linear Fourier symbol
$\delta_k = 1 - \omega^2 k^2 + 2 \lambda \omega^2 k^2 \cos(k p)$. -/
def resMultiplier (la ω p : ℝ) (k : ℤ) : ℝ :=
  1 - ω ^ 2 * (k : ℝ) ^ 2 + 2 * la * ω ^ 2 * (k : ℝ) ^ 2 * Real.cos ((k : ℝ) * p)

/-- Definitional equation for `resMultiplier`. -/
theorem resMultiplier_def (la ω p : ℝ) (k : ℤ) :
    resMultiplier la ω p k =
      1 - ω ^ 2 * (k : ℝ) ^ 2 + 2 * la * ω ^ 2 * (k : ℝ) ^ 2 * Real.cos ((k : ℝ) * p) := (rfl)

@[simp] theorem resMultiplier_zero (la ω p : ℝ) : resMultiplier la ω p 0 = 1 := by
  simp [resMultiplier_def]

@[simp] theorem resMultiplier_neg (la ω p : ℝ) (k : ℤ) :
    resMultiplier la ω p (-k) = resMultiplier la ω p k := by
  rw [resMultiplier_def, resMultiplier_def, Int.cast_neg, neg_sq, neg_mul, Real.cos_neg]

/-- Coercion of `resMultiplier la ω p k` to `ℂ` agrees with the zero-damping `linSymbol`. -/
theorem ofReal_resMultiplier_eq_linSymbol (la ω p : ℝ) (k : ℤ) :
    (resMultiplier la ω p k : ℂ) = linSymbol 0 la ω p k := by
  rw [resMultiplier_def, linSymbol_def,
    show Complex.cos (((k : ℝ) : ℂ) * (p : ℂ)) = ((Real.cos ((k : ℝ) * p) : ℝ) : ℂ) by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cos]]
  push_cast; ring

/-- Simple resonance condition `(R)`: rational phase shift $p = (p_1 / p_2)\pi$ in lowest terms
with $0 \notin 2\lambda M_2 - 1$, $k_0 \ne 0$, and resonant mode set equal to $\{k_0, -k_0\}$. -/
def IsSimpleResonance (la ω p : ℝ) (k₀ : ℤ) : Prop :=
  (∃ (p₁ : ℤ) (p₂ : ℕ), 0 < p₂ ∧ Int.gcd p₁ (p₂ : ℤ) = 1 ∧
      p = (p₁ : ℝ) / p₂ * Real.pi ∧ ∀ x ∈ resCosSetTwo p₂, 2 * la * x - 1 ≠ 0) ∧
    k₀ ≠ 0 ∧ resonantModes la ω p = {k₀, -k₀}

/-- Definitional equation for `IsSimpleResonance`. -/
theorem isSimpleResonance_def (la ω p : ℝ) (k₀ : ℤ) :
    IsSimpleResonance la ω p k₀ =
      ((∃ (p₁ : ℤ) (p₂ : ℕ), 0 < p₂ ∧ Int.gcd p₁ (p₂ : ℤ) = 1 ∧
          p = (p₁ : ℝ) / p₂ * Real.pi ∧ ∀ x ∈ resCosSetTwo p₂, 2 * la * x - 1 ≠ 0) ∧
        k₀ ≠ 0 ∧ resonantModes la ω p = {k₀, -k₀}) := (rfl)

namespace IsSimpleResonance

/-- Under `IsSimpleResonance la ω p k₀`, the resonant wave number `k₀` is nonzero. -/
theorem k₀_ne_zero {la ω p : ℝ} {k₀ : ℤ} (hR : IsSimpleResonance la ω p k₀) : k₀ ≠ 0 := hR.2.1

/-- Under `IsSimpleResonance la ω p k₀`, `k₀` belongs to `resonantModes la ω p`. -/
theorem mem_resonantModes {la ω p : ℝ} {k₀ : ℤ} (hR : IsSimpleResonance la ω p k₀) :
    k₀ ∈ resonantModes la ω p := by rw [hR.2.2]; exact Set.mem_insert k₀ {-k₀}

private theorem one_sub_two_la_cos_ne_zero {la ω p : ℝ} {k₀ : ℤ}
    (hR : IsSimpleResonance la ω p k₀) {k : ℤ} (hk : k ≠ 0) :
    1 - 2 * la * Real.cos ((k : ℝ) * p) ≠ 0 := by
  rcases hR.1 with ⟨p₁, p₂, hp₂, _, hp, hM₂⟩
  obtain ⟨θ, hθ_pos, _, hθ_le⟩ :=
    exists_pos_le_linSymbolWeight_of_not_mem_resonantModes (ω := 1) one_ne_zero hp₂ hp hM₂
  intro hzero
  let m : ℕ := Nat.ceil (θ⁻¹) + 1
  let km : ℤ := ((2 * m * p₂ + 1 : ℕ) : ℤ) * k
  have hkm_ne : km ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hk
  have hp₂R : (p₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp₂.ne'
  have hcos_km : Real.cos ((km : ℝ) * p) = Real.cos ((k : ℝ) * p) := by
    rw [show (km : ℝ) * p = (k : ℝ) * p + (((m : ℤ) * k * p₁ : ℤ) : ℝ) * (2 * Real.pi) by
      rw [hp]; dsimp only [km]; push_cast; field_simp [hp₂R]; ring, Real.cos_add_int_mul_two_pi]
  have hzero_km : 1 - 2 * la * Real.cos ((km : ℝ) * p) = 0 := by rwa [hcos_km]
  have hnot_res : km ∉ resonantModes la 1 p := by
    rw [mem_resonantModes_iff, hzero_km, mul_zero, div_zero]; rintro ⟨_, h10⟩; norm_num at h10
  have hlb := hθ_le km hnot_res
  rw [linSymbolWeight_of_ne_zero 0 la 1 p hkm_ne,
    show 2 * la * Real.cos ((km : ℝ) * p) - 1 = 0 by linarith [hzero_km],
    show (1 / (km : ℝ) ^ 2 + 1 ^ 2 * 0) ^ 2 + 0 ^ 2 * 1 ^ 2 / (km : ℝ) ^ 2 =
      (1 / (km : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)] at hlb
  have hm_gt : θ⁻¹ < (m : ℝ) := by dsimp only [m]; push_cast; linarith [Nat.le_ceil (θ⁻¹)]
  have hkm_ge : (m : ℝ) ≤ |(km : ℝ)| := by
    have h2 : m ≤ (2 * m * p₂ + 1) * k.natAbs := calc
      m ≤ 2 * m * p₂ + 1 := (by omega : m ≤ 2 * m * 1).trans
          (Nat.le_succ_of_le (Nat.mul_le_mul_left (2 * m) hp₂))
      _ ≤ (2 * m * p₂ + 1) * k.natAbs := by
          simpa using Nat.mul_le_mul_left (2 * m * p₂ + 1) (Int.natAbs_pos.mpr hk)
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    dsimp only [km]; rw [Int.natAbs_mul, Int.natAbs_natCast]; exact_mod_cast h2
  have h1_le : 1 ≤ |(km : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast Int.natAbs_pos.mpr hkm_ne
  have hkm_sq : θ⁻¹ < (km : ℝ) ^ 2 :=
    (hm_gt.trans_le hkm_ge).trans_le (by rw [← sq_abs]; nlinarith)
  rw [inv_lt_iff_one_lt_mul₀ hθ_pos] at hkm_sq
  have hlt : 1 / (km : ℝ) ^ 2 < θ := by rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

/-- Under `IsSimpleResonance la ω p k₀`, the driving frequency `ω` is nonzero. -/
theorem omega_ne_zero {la ω p : ℝ} {k₀ : ℤ} (hR : IsSimpleResonance la ω p k₀) : ω ≠ 0 := by
  have hk0R : (k₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hR.k₀_ne_zero
  have hmem := (mem_resonantModes_iff.mp hR.mem_resonantModes).2
  intro hω0; rw [hω0, zero_pow two_ne_zero] at hmem
  exact (one_div_ne_zero (mul_ne_zero (pow_ne_zero 2 hk0R)
    (hR.one_sub_two_la_cos_ne_zero hR.k₀_ne_zero))) hmem.symm

/-- Dispersion relation `1 - 2 * la * cos (k₀ * p) = 1 / (ω ^ 2 * k₀ ^ 2)` at `k₀`. -/
theorem one_sub_two_la_cos_eq {la ω p : ℝ} {k₀ : ℤ} (hR : IsSimpleResonance la ω p k₀) :
    1 - 2 * la * Real.cos ((k₀ : ℝ) * p) = 1 / (ω ^ 2 * (k₀ : ℝ) ^ 2) := by
  have hk0R : (k₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hR.k₀_ne_zero
  have hω := hR.omega_ne_zero
  have hcos := hR.one_sub_two_la_cos_ne_zero hR.k₀_ne_zero
  have hmem := (mem_resonantModes_iff.mp hR.mem_resonantModes).2
  field_simp [hk0R, hω, hcos] at hmem ⊢; linarith

/-- Under `IsSimpleResonance la ω p k₀`, `resMultiplier la ω p k = 0` iff `k = k₀ ∨ k = -k₀`. -/
theorem resMultiplier_eq_zero_iff {la ω p : ℝ} {k₀ k : ℤ}
    (hR : IsSimpleResonance la ω p k₀) :
    resMultiplier la ω p k = 0 ↔ k = k₀ ∨ k = -k₀ := by
  by_cases hk0 : k = 0
  · subst hk0; simp [hR.k₀_ne_zero, hR.k₀_ne_zero.symm]
  · rw [← Complex.ofReal_eq_zero (z := resMultiplier la ω p k), ofReal_resMultiplier_eq_linSymbol]
    have hset := Set.ext_iff.mp
      (resonantModes_eq_linSymbol_zero (la := la) (p := p) hR.omega_ne_zero) k
    rw [hR.2.2] at hset
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, hk0, ne_eq,
      not_false_eq_true, true_and] at hset
    exact hset.symm

/-- Non-resonant frequencies have nonzero multiplier `resMultiplier la ω p k ≠ 0`. -/
theorem resMultiplier_ne_zero {la ω p : ℝ} {k₀ k : ℤ}
    (hR : IsSimpleResonance la ω p k₀) (hk₁ : k ≠ k₀) (hk₂ : k ≠ -k₀) :
    resMultiplier la ω p k ≠ 0 :=
  mt hR.resMultiplier_eq_zero_iff.mp (not_or.mpr ⟨hk₁, hk₂⟩)

/-- The second harmonic `2 * k₀` is non-resonant: `resMultiplier la ω p (2 * k₀) ≠ 0`. -/
theorem resMultiplier_two_mul_ne_zero {la ω p : ℝ} {k₀ : ℤ}
    (hR : IsSimpleResonance la ω p k₀) : resMultiplier la ω p (2 * k₀) ≠ 0 :=
  hR.resMultiplier_ne_zero (by have := hR.k₀_ne_zero; omega) (by have := hR.k₀_ne_zero; omega)

/-- At the second harmonic `2 * k₀`, `1 - resMultiplier la ω p (2 * k₀) ≠ 0`. -/
theorem one_sub_resMultiplier_two_mul_ne_zero {la ω p : ℝ} {k₀ : ℤ}
    (hR : IsSimpleResonance la ω p k₀) : 1 - resMultiplier la ω p (2 * k₀) ≠ 0 := by
  have hk2 : (2 * k₀ : ℤ) ≠ 0 := mul_ne_zero two_ne_zero hR.k₀_ne_zero
  rw [show 1 - resMultiplier la ω p (2 * k₀) =
      ω ^ 2 * ((2 * k₀ : ℤ) : ℝ) ^ 2 * (1 - 2 * la * Real.cos (((2 * k₀ : ℤ) : ℝ) * p)) by
    rw [resMultiplier_def]; ring]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hR.omega_ne_zero)
    (pow_ne_zero 2 (Int.cast_ne_zero.mpr hk2))) (hR.one_sub_two_la_cos_ne_zero hk2)

/-- Symmetry of `IsSimpleResonance` under replacing `k₀` with `-k₀`. -/
theorem neg {la ω p : ℝ} {k₀ : ℤ} (hR : IsSimpleResonance la ω p k₀) :
    IsSimpleResonance la ω p (-k₀) :=
  ⟨hR.1, neg_ne_zero.mpr hR.k₀_ne_zero, by rw [neg_neg, Set.pair_comm]; exact hR.2.2⟩

end IsSimpleResonance

end SimpleResonance

/-! ### Resonant operators -/

section ResonantOperators

/-- Undamped linear differential-difference operator `resLinOp la ω p : Z →L[ℝ] X`. -/
def resLinOp (la ω p : ℝ) : PeriodicWiener 2 →L[ℝ] PeriodicWiener 0 := linOp 0 la ω p

/-- Definitional equation for `resLinOp`. -/
theorem resLinOp_def (la ω p : ℝ) : resLinOp la ω p = linOp 0 la ω p := (rfl)

@[simp] theorem coeff_resLinOp (la ω p : ℝ) (U : PeriodicWiener 2) (k : ℤ) :
    PeriodicWiener.coeff (resLinOp la ω p U) k =
      (resMultiplier la ω p k : ℂ) * PeriodicWiener.coeff U k := by
  rw [resLinOp_def, coeff_linOp, ofReal_resMultiplier_eq_linSymbol]

private theorem quadLinear_zero_eq (la ω p : ℝ) :
    quadLinear 0 la ω p = PeriodicWiener.inclCLM (Nat.zero_le 2) - resLinOp la ω p := by
  ext W z
  rw [quadLinear_def, resLinOp_def, linOp_def]
  simp only [neg_apply, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    zero_mul, zero_smul, add_zero, PeriodicWiener.coe_neg, PeriodicWiener.coe_add,
    PeriodicWiener.coe_sub, PeriodicWiener.coe_smul, PeriodicWiener.inclCLM_apply]
  ring

/-- Undamped quadratic operator
$\mathcal{F}(U) = -\omega^2 ((U^2)'' - \lambda (U^2(\cdot - p))'' - \lambda (U^2(\cdot + p))'')$.
-/
def resQuadOp (la ω p : ℝ) (U : PeriodicWiener 2) : PeriodicWiener 0 :=
  quadLinear 0 la ω p (PeriodicWiener.mulWeighted U U)

/-- Definitional equation for `resQuadOp`. -/
theorem resQuadOp_def (la ω p : ℝ) (U : PeriodicWiener 2) :
    resQuadOp la ω p U = quadLinear 0 la ω p (PeriodicWiener.mulWeighted U U) := (rfl)

@[simp] theorem coeff_resQuadOp (la ω p : ℝ) (U : PeriodicWiener 2) (k : ℤ) :
    PeriodicWiener.coeff (resQuadOp la ω p U) k =
      ((1 - resMultiplier la ω p k : ℝ) : ℂ) *
        PeriodicWiener.coeff (PeriodicWiener.mulWeighted U U) k := by
  rw [resQuadOp_def, quadLinear_zero_eq, sub_apply, PeriodicWiener.coeff_sub,
    PeriodicWiener.coeff_inclCLM, coeff_resLinOp]
  push_cast; ring

/-- Damping-and-forcing perturbation operator
$\mathcal{G}(U) = -\gamma \omega (U' + (U^2)') + h$. -/
def resPerturbOp (γ ω : ℝ) (h : PeriodicWiener 0) (U : PeriodicWiener 2) : PeriodicWiener 0 :=
  -(γ * ω) • PeriodicWiener.deriv1CLM
    (PeriodicWiener.inclCLM (Nat.le_succ 1) U +
      PeriodicWiener.inclCLM (Nat.le_succ 1) (PeriodicWiener.mulWeighted U U)) + h

/-- Definitional equation for `resPerturbOp`. -/
theorem resPerturbOp_def (γ ω : ℝ) (h : PeriodicWiener 0) (U : PeriodicWiener 2) :
    resPerturbOp γ ω h U =
      -(γ * ω) • PeriodicWiener.deriv1CLM
        (PeriodicWiener.inclCLM (Nat.le_succ 1) U +
          PeriodicWiener.inclCLM (Nat.le_succ 1) (PeriodicWiener.mulWeighted U U)) + h := (rfl)

@[simp] theorem coeff_resPerturbOp (γ ω : ℝ) (h : PeriodicWiener 0) (U : PeriodicWiener 2)
    (k : ℤ) :
    PeriodicWiener.coeff (resPerturbOp γ ω h U) k =
      -((γ * ω : ℝ) : ℂ) * ((k : ℂ) * Complex.I *
        (PeriodicWiener.coeff U k + PeriodicWiener.coeff (PeriodicWiener.mulWeighted U U) k)) +
        PeriodicWiener.coeff h k := by
  rw [resPerturbOp_def, PeriodicWiener.coeff_add, neg_smul, PeriodicWiener.coeff_neg,
    PeriodicWiener.coeff_smul, map_add, PeriodicWiener.coeff_add, PeriodicWiener.coeff_deriv1CLM,
    PeriodicWiener.coeff_deriv1CLM, PeriodicWiener.coeff_inclCLM, PeriodicWiener.coeff_inclCLM]
  ring

/-- Full resonant operator $A(U, \varepsilon) = \mathcal{K} U - \mathcal{F}(U) -
\varepsilon \mathcal{G}(U)$. -/
def resFullOp (γ la ω p : ℝ) (h : PeriodicWiener 0) (U : PeriodicWiener 2) (ε : ℝ) :
    PeriodicWiener 0 :=
  resLinOp la ω p U - resQuadOp la ω p U - ε • resPerturbOp γ ω h U

/-- Definitional equation for `resFullOp`. -/
theorem resFullOp_def (γ la ω p : ℝ) (h : PeriodicWiener 0) (U : PeriodicWiener 2) (ε : ℝ) :
    resFullOp γ la ω p h U ε =
      resLinOp la ω p U - resQuadOp la ω p U - ε • resPerturbOp γ ω h U := (rfl)

/-- Equivalence between `resFullOp γ la ω p h U ε = 0` and the travelling-wave equation with
rescaled damping `ε * γ` and forcing `ε • h`. -/
theorem resFullOp_eq_zero_iff_isTravellingWaveSolution (γ la ω p : ℝ) (h : PeriodicWiener 0)
    (U : PeriodicWiener 2) (ε : ℝ) :
    resFullOp γ la ω p h U ε = 0 ↔ IsTravellingWaveSolution (ε * γ) la ω p (ε • h) U := by
  have heq : resFullOp γ la ω p h U ε =
      linOp (ε * γ) la ω p U - nonlinOp (ε * γ) la ω p (ε • h) U := by
    refine PeriodicWiener.ext_apply fun z ↦ ?_
    rw [resFullOp_def, resLinOp_def, resQuadOp_def, resPerturbOp_def, linOp_def, linOp_def,
      nonlinOp_def, quadLinear_def, quadLinear_def]
    simp only [map_add, add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      PeriodicWiener.coe_add, PeriodicWiener.coe_sub, PeriodicWiener.coe_neg,
      PeriodicWiener.coe_smul]
    ring
  rw [heq, sub_eq_zero, isTravellingWaveSolution_iff_linOp_eq_nonlinOp]

end ResonantOperators

/-! ### Kernel, range, projection, and partial inverse -/

section Decomposition

/-- Two-dimensional resonant kernel submodule $R_1^\kappa \subset \mathrm{PeriodicWiener}\; m$
consisting of elements supported on the modes $\{k_0, -k_0\}$. -/
def resKernelSubmodule (m : ℕ) (k₀ : ℤ) : Submodule ℝ (PeriodicWiener m) where
  carrier := {U : PeriodicWiener m | ∀ k : ℤ, k ≠ k₀ → k ≠ -k₀ → PeriodicWiener.coeff U k = 0}
  zero_mem' := fun k _ _ ↦ PeriodicWiener.coeff_zero k
  add_mem' := fun ha hb k hk1 hk2 ↦ by
    rw [PeriodicWiener.coeff_add, ha k hk1 hk2, hb k hk1 hk2, add_zero]
  smul_mem' := fun r _ hU k hk1 hk2 ↦ by rw [PeriodicWiener.coeff_smul, hU k hk1 hk2, mul_zero]

@[simp, grind =] theorem mem_resKernelSubmodule_iff {m : ℕ} {k₀ : ℤ} {U : PeriodicWiener m} :
    U ∈ resKernelSubmodule m k₀ ↔
      ∀ k : ℤ, k ≠ k₀ → k ≠ -k₀ → PeriodicWiener.coeff U k = 0 := Iff.rfl

/-- Complementary range submodule $R_2^\kappa \subset \mathrm{PeriodicWiener}\; m$ consisting of
elements whose $k_0$ and $-k_0$ Fourier coefficients vanish. -/
def resRangeSubmodule (m : ℕ) (k₀ : ℤ) : Submodule ℝ (PeriodicWiener m) where
  carrier :=
    {U : PeriodicWiener m | PeriodicWiener.coeff U k₀ = 0 ∧ PeriodicWiener.coeff U (-k₀) = 0}
  zero_mem' := ⟨PeriodicWiener.coeff_zero k₀, PeriodicWiener.coeff_zero (-k₀)⟩
  add_mem' := fun ha hb ↦ ⟨by rw [PeriodicWiener.coeff_add, ha.1, hb.1, add_zero],
    by rw [PeriodicWiener.coeff_add, ha.2, hb.2, add_zero]⟩
  smul_mem' := fun r _ hU ↦ ⟨by rw [PeriodicWiener.coeff_smul, hU.1, mul_zero],
    by rw [PeriodicWiener.coeff_smul, hU.2, mul_zero]⟩

@[simp, grind =] theorem mem_resRangeSubmodule_iff {m : ℕ} {k₀ : ℤ} {U : PeriodicWiener m} :
    U ∈ resRangeSubmodule m k₀ ↔
      PeriodicWiener.coeff U k₀ = 0 ∧ PeriodicWiener.coeff U (-k₀) = 0 := Iff.rfl

/-- `resRangeSubmodule m k₀` is a closed subspace of `PeriodicWiener m`. -/
theorem isClosed_resRangeSubmodule (m : ℕ) (k₀ : ℤ) :
    IsClosed (resRangeSubmodule m k₀ : Set (PeriodicWiener m)) := by
  rw [show (resRangeSubmodule m k₀ : Set (PeriodicWiener m)) =
      (PeriodicWiener.coeffCLM m k₀ ⁻¹' {0}) ∩ (PeriodicWiener.coeffCLM m (-k₀) ⁻¹' {0}) by
    ext U; simp]
  exact (isClosed_singleton.preimage (PeriodicWiener.coeffCLM m k₀).continuous).inter
    (isClosed_singleton.preimage (PeriodicWiener.coeffCLM m (-k₀)).continuous)

/-- `resRangeSubmodule m k₀` is a Banach space under the induced norm. -/
instance instCompleteSpaceResRangeSubmodule (m : ℕ) (k₀ : ℤ) :
    CompleteSpace (resRangeSubmodule m k₀) :=
  (isClosed_resRangeSubmodule m k₀).completeSpace_coe

/-- Continuous linear projection $Q : \mathrm{PeriodicWiener}\; m \to \mathrm{PeriodicWiener}\; m$
annihilating the $\pm k_0$ modes. -/
def resProjCLM (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) : PeriodicWiener m →L[ℝ] PeriodicWiener m :=
  ContinuousLinearMap.id ℝ (PeriodicWiener m) -
    ((Complex.reCLM.comp (PeriodicWiener.coeffCLM m k₀)).smulRight
        (PeriodicWiener.pairMode m k₀ hk₀ 1) +
      (Complex.imCLM.comp (PeriodicWiener.coeffCLM m k₀)).smulRight
        (PeriodicWiener.pairMode m k₀ hk₀ Complex.I))

/-- Evaluation of `resProjCLM` via subtraction of the `±k₀` `pairMode`. -/
theorem resProjCLM_apply (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (U : PeriodicWiener m) :
    resProjCLM m k₀ hk₀ U = U - PeriodicWiener.pairMode m k₀ hk₀ (PeriodicWiener.coeff U k₀) := by
  unfold resProjCLM
  rw [sub_apply, ContinuousLinearMap.id_apply]
  exact congrArg (U - ·) (PeriodicWiener.modePairCLM_apply_eq_pairMode m m k₀ hk₀ U)

@[simp] theorem coeff_resProjCLM (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (U : PeriodicWiener m) (k : ℤ) :
    PeriodicWiener.coeff (resProjCLM m k₀ hk₀ U) k =
      if k = k₀ ∨ k = -k₀ then 0 else PeriodicWiener.coeff U k := by
  have hne : -k₀ ≠ k₀ := fun h ↦ hk₀ (by omega)
  rw [resProjCLM_apply, PeriodicWiener.coeff_sub, PeriodicWiener.coeff_pairMode]
  by_cases h1 : k = k₀
  · subst h1; simp
  · by_cases h2 : k = -k₀
    · subst h2; simp [hne, PeriodicWiener.coeff_neg_mode]
    · simp [h1, h2]

@[simp] theorem resProjCLM_idem (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (U : PeriodicWiener m) :
    resProjCLM m k₀ hk₀ (resProjCLM m k₀ hk₀ U) = resProjCLM m k₀ hk₀ U :=
  PeriodicWiener.ext_coeff fun k ↦ by simp only [coeff_resProjCLM]; split_ifs <;> rfl

/-- `resProjCLM m k₀ hk₀ U` lies in `resRangeSubmodule m k₀`. -/
theorem resProjCLM_mem_resRangeSubmodule (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (U : PeriodicWiener m) :
    resProjCLM m k₀ hk₀ U ∈ resRangeSubmodule m k₀ := by simp [mem_resRangeSubmodule_iff]

/-- The complementary part `U - resProjCLM m k₀ hk₀ U` lies in `resKernelSubmodule m k₀`. -/
theorem sub_resProjCLM_mem_resKernelSubmodule (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0)
    (U : PeriodicWiener m) : U - resProjCLM m k₀ hk₀ U ∈ resKernelSubmodule m k₀ :=
  fun k hk1 hk2 ↦ by simp [hk1, hk2]

@[simp] theorem resProjCLM_eq_self_iff {m : ℕ} {k₀ : ℤ} (hk₀ : k₀ ≠ 0) {U : PeriodicWiener m} :
    resProjCLM m k₀ hk₀ U = U ↔ U ∈ resRangeSubmodule m k₀ := by
  refine ⟨fun h ↦ h ▸ resProjCLM_mem_resRangeSubmodule m k₀ hk₀ U, fun hU ↦ ?_⟩
  refine PeriodicWiener.ext_coeff fun k ↦ ?_
  rw [coeff_resProjCLM]
  rcases eq_or_ne k k₀ with rfl | hk1
  · simp [hU.1]
  · rcases eq_or_ne k (-k₀) with rfl | hk2
    · simp [hU.2]
    · simp [hk1, hk2]

@[simp] theorem resProjCLM_eq_zero_iff {m : ℕ} {k₀ : ℤ} (hk₀ : k₀ ≠ 0) {U : PeriodicWiener m} :
    resProjCLM m k₀ hk₀ U = 0 ↔ U ∈ resKernelSubmodule m k₀ := by
  refine ⟨fun h k hk1 hk2 ↦ by simpa [hk1, hk2] using congrArg (PeriodicWiener.coeff · k) h,
    fun hU ↦ PeriodicWiener.ext_coeff fun k ↦ ?_⟩
  rw [coeff_resProjCLM, PeriodicWiener.coeff_zero]
  split_ifs with h
  · rfl
  · push Not at h; exact hU k h.1 h.2

private theorem exists_nonres_lower_bound {la ω p : ℝ} {k₀ : ℤ}
    (hR : IsSimpleResonance la ω p k₀) :
    ∃ θ > 0, ∀ k : ℤ, ¬(k = k₀ ∨ k = -k₀) → θ ≤ linSymbolWeight 0 la ω p k := by
  rcases hR.1 with ⟨p₁, p₂, hp₂, _, hp, hM₂⟩
  obtain ⟨θ, hθ_pos, _, hθ_le⟩ :=
    exists_pos_le_linSymbolWeight_of_not_mem_resonantModes hR.omega_ne_zero hp₂ hp hM₂
  exact ⟨θ, hθ_pos, fun k hk ↦ hθ_le k (by rwa [hR.2.2, Set.mem_insert_iff, Set.mem_singleton_iff])⟩

private theorem resRightInv_coeff_symm {la ω p : ℝ} {k₀ : ℤ} (f : PeriodicWiener 0) (k : ℤ) :
    (if -k = k₀ ∨ -k = -k₀ then (0 : ℂ)
      else ((resMultiplier la ω p (-k))⁻¹ : ℂ) * PeriodicWiener.coeff f (-k)) =
    star (if k = k₀ ∨ k = -k₀ then (0 : ℂ)
      else ((resMultiplier la ω p k)⁻¹ : ℂ) * PeriodicWiener.coeff f k) := by
  have hor : (-k = k₀ ∨ -k = -k₀) ↔ (k = k₀ ∨ k = -k₀) := by omega
  simp only [hor]
  split_ifs
  · simp
  · rw [resMultiplier_neg, PeriodicWiener.coeff_neg_mode, star_mul', star_inv₀, RCLike.star_def,
      Complex.conj_ofReal]

private theorem resRightInv_term_bound {la ω p : ℝ} {k₀ : ℤ} {θ : ℝ} (hθ : 0 < θ)
    (hbound : ∀ k : ℤ, ¬(k = k₀ ∨ k = -k₀) → θ ≤ linSymbolWeight 0 la ω p k)
    (f : PeriodicWiener 0) (k : ℤ) :
    wienerWeight 2 k * ‖if k = k₀ ∨ k = -k₀ then (0 : ℂ)
        else ((resMultiplier la ω p k)⁻¹ : ℂ) * PeriodicWiener.coeff f k‖ ≤
      θ⁻¹ * ‖PeriodicWiener.coeff f k‖ := by
  split_ifs with hk
  · simp only [norm_zero, mul_zero]; exact mul_nonneg (inv_nonneg.mpr hθ.le) (norm_nonneg _)
  · rw [norm_mul, norm_inv, ofReal_resMultiplier_eq_linSymbol, norm_linSymbol_eq, mul_inv]
    calc
      wienerWeight 2 k *
            ((wienerWeight 2 k)⁻¹ * (linSymbolWeight 0 la ω p k)⁻¹ * ‖PeriodicWiener.coeff f k‖)
          = (linSymbolWeight 0 la ω p k)⁻¹ * ‖PeriodicWiener.coeff f k‖ := by
            rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (wienerWeight_pos 2 k).ne', one_mul]
      _ ≤ θ⁻¹ * ‖PeriodicWiener.coeff f k‖ :=
            mul_le_mul_of_nonneg_right (inv_anti₀ hθ (hbound k hk)) (norm_nonneg _)

private theorem resRightInv_summable {la ω p : ℝ} {k₀ : ℤ}
    (hR : IsSimpleResonance la ω p k₀) (f : PeriodicWiener 0) :
    Summable fun k : ℤ ↦ wienerWeight 2 k * ‖if k = k₀ ∨ k = -k₀ then (0 : ℂ)
      else ((resMultiplier la ω p k)⁻¹ : ℂ) * PeriodicWiener.coeff f k‖ := by
  obtain ⟨θ, hθ, hbound⟩ := exists_nonres_lower_bound hR
  exact Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (wienerWeight_nonneg 2 k) (norm_nonneg _))
    (resRightInv_term_bound hθ hbound f) (f.summable_norm_coeff.mul_left θ⁻¹)

/-- Bounded right inverse $\mathcal{K}^{-1} Q : X \toL[\mathbb{R}] Z$ under
`IsSimpleResonance la ω p k₀`, annihilating $\pm k_0$ and dividing non-resonant modes by
`resMultiplier la ω p k`. -/
def resRightInvCLM {la ω p : ℝ} {k₀ : ℤ} (hR : IsSimpleResonance la ω p k₀) :
    PeriodicWiener 0 →L[ℝ] PeriodicWiener 2 :=
  let hθ := exists_nonres_lower_bound hR
  LinearMap.mkContinuous
    { toFun := fun f ↦ PeriodicWiener.ofRealCoeff 2
        (fun k ↦ if k = k₀ ∨ k = -k₀ then 0
          else ((resMultiplier la ω p k)⁻¹ : ℂ) * PeriodicWiener.coeff f k)
        (resRightInv_coeff_symm f) (resRightInv_summable hR f)
      map_add' := fun _ _ ↦ PeriodicWiener.ext_coeff fun k ↦ by
        simp only [PeriodicWiener.coeff_ofRealCoeff, PeriodicWiener.coeff_add]; split_ifs <;> ring
      map_smul' := fun _ _ ↦ PeriodicWiener.ext_coeff fun k ↦ by
        simp only [PeriodicWiener.coeff_ofRealCoeff, RingHom.id_apply, PeriodicWiener.coeff_smul]
        split_ifs <;> ring }
    (hθ.choose⁻¹)
    (fun f ↦ by
      rw [PeriodicWiener.norm_def, PeriodicWiener.norm_def]
      change (∑' k : ℤ, wienerWeight 2 k *
        ‖PeriodicWiener.coeff (PeriodicWiener.ofRealCoeff 2 _ _ _) k‖) ≤ _
      simp_rw [PeriodicWiener.coeff_ofRealCoeff]
      refine ((resRightInv_summable hR f).tsum_le_tsum
        (resRightInv_term_bound hθ.choose_spec.1 hθ.choose_spec.2 f)
        (f.summable_norm_coeff.mul_left _)).trans_eq ?_
      rw [tsum_mul_left]; simp [wienerWeight_zero_order])

@[simp] theorem coeff_resRightInvCLM {la ω p : ℝ} {k₀ : ℤ} (hR : IsSimpleResonance la ω p k₀)
    (f : PeriodicWiener 0) (k : ℤ) :
    PeriodicWiener.coeff (resRightInvCLM hR f) k =
      if k = k₀ ∨ k = -k₀ then 0
      else ((resMultiplier la ω p k)⁻¹ : ℂ) * PeriodicWiener.coeff f k := by
  change PeriodicWiener.coeff (PeriodicWiener.ofRealCoeff 2 _ _ _) k = _
  rw [PeriodicWiener.coeff_ofRealCoeff]

/-- `resRightInvCLM hR f` always belongs to `resRangeSubmodule 2 k₀`. -/
theorem resRightInvCLM_mem_resRangeSubmodule {la ω p : ℝ} {k₀ : ℤ}
    (hR : IsSimpleResonance la ω p k₀) (f : PeriodicWiener 0) :
    resRightInvCLM hR f ∈ resRangeSubmodule 2 k₀ := by simp [mem_resRangeSubmodule_iff]

@[simp] theorem resLinOp_resRightInvCLM {la ω p : ℝ} {k₀ : ℤ}
    (hR : IsSimpleResonance la ω p k₀) (f : PeriodicWiener 0) :
    resLinOp la ω p (resRightInvCLM hR f) = resProjCLM 0 k₀ hR.k₀_ne_zero f := by
  refine PeriodicWiener.ext_coeff fun k ↦ ?_
  rw [coeff_resLinOp, coeff_resRightInvCLM, coeff_resProjCLM]
  split_ifs with hk
  · simp
  · push Not at hk
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hR.resMultiplier_ne_zero
      hk.1 hk.2)), one_mul]

@[simp] theorem resRightInvCLM_resLinOp {la ω p : ℝ} {k₀ : ℤ}
    (hR : IsSimpleResonance la ω p k₀) (U : PeriodicWiener 2) :
    resRightInvCLM hR (resLinOp la ω p U) = resProjCLM 2 k₀ hR.k₀_ne_zero U := by
  refine PeriodicWiener.ext_coeff fun k ↦ ?_
  rw [coeff_resRightInvCLM, coeff_resLinOp, coeff_resProjCLM]
  split_ifs with hk
  · rfl
  · push Not at hk
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hR.resMultiplier_ne_zero
      hk.1 hk.2)), one_mul]

@[simp] theorem resRightInvCLM_resProjCLM {la ω p : ℝ} {k₀ : ℤ}
    (hR : IsSimpleResonance la ω p k₀) (f : PeriodicWiener 0) :
    resRightInvCLM hR (resProjCLM 0 k₀ hR.k₀_ne_zero f) = resRightInvCLM hR f :=
  PeriodicWiener.ext_coeff fun k ↦ by
    simp only [coeff_resRightInvCLM, coeff_resProjCLM]; split_ifs <;> rfl

@[simp] theorem resProjCLM_resRightInvCLM {la ω p : ℝ} {k₀ : ℤ}
    (hR : IsSimpleResonance la ω p k₀) (f : PeriodicWiener 0) :
    resProjCLM 2 k₀ hR.k₀_ne_zero (resRightInvCLM hR f) = resRightInvCLM hR f :=
  (resProjCLM_eq_self_iff hR.k₀_ne_zero).mpr (resRightInvCLM_mem_resRangeSubmodule hR f)

/-- Under `IsSimpleResonance la ω p k₀`, the kernel of `resLinOp la ω p` is
`resKernelSubmodule 2 k₀`. -/
theorem ker_resLinOp_eq {la ω p : ℝ} {k₀ : ℤ} (hR : IsSimpleResonance la ω p k₀) :
    LinearMap.ker (resLinOp la ω p : PeriodicWiener 2 →ₗ[ℝ] PeriodicWiener 0) =
      resKernelSubmodule 2 k₀ := by
  ext U; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mem_resKernelSubmodule_iff]
  refine ⟨fun hU k hk1 hk2 ↦ ?_, fun hU ↦ PeriodicWiener.ext_coeff fun k ↦ ?_⟩
  · have hk := congrArg (PeriodicWiener.coeff · k) hU
    simp only [coeff_resLinOp, PeriodicWiener.coeff_zero, mul_eq_zero, Complex.ofReal_eq_zero] at hk
    exact hk.resolve_left (hR.resMultiplier_ne_zero hk1 hk2)
  · rw [coeff_resLinOp, PeriodicWiener.coeff_zero]
    by_cases hk : k = k₀ ∨ k = -k₀
    · rw [hR.resMultiplier_eq_zero_iff.mpr hk, Complex.ofReal_zero, zero_mul]
    · push Not at hk; rw [hU k hk.1 hk.2, mul_zero]

/-- Under `IsSimpleResonance la ω p k₀`, the range of `resLinOp la ω p` is
`resRangeSubmodule 0 k₀`. -/
theorem range_resLinOp_eq {la ω p : ℝ} {k₀ : ℤ} (hR : IsSimpleResonance la ω p k₀) :
    LinearMap.range (resLinOp la ω p : PeriodicWiener 2 →ₗ[ℝ] PeriodicWiener 0) =
      resRangeSubmodule 0 k₀ := by
  ext f; rw [LinearMap.mem_range, mem_resRangeSubmodule_iff]
  refine ⟨?_, fun hf ↦ ⟨resRightInvCLM hR f, ?_⟩⟩
  · rintro ⟨U, rfl⟩
    simp [coeff_resLinOp, hR.resMultiplier_eq_zero_iff.mpr (Or.inl rfl)]
  · rw [ContinuousLinearMap.coe_coe, resLinOp_resRightInvCLM]
    exact (resProjCLM_eq_self_iff hR.k₀_ne_zero).mpr hf

/-- `resLinOp la ω p U` always belongs to `resRangeSubmodule 0 k₀` under `IsSimpleResonance`. -/
theorem resLinOp_mem_resRangeSubmodule {la ω p : ℝ} {k₀ : ℤ}
    (hR : IsSimpleResonance la ω p k₀) (U : PeriodicWiener 2) :
    resLinOp la ω p U ∈ resRangeSubmodule 0 k₀ := by rw [← range_resLinOp_eq hR]; exact ⟨U, rfl⟩

/-- Continuous linear equivalence between `resRangeSubmodule 2 k₀` and `resRangeSubmodule 0 k₀`
induced by `resLinOp la ω p` and `resRightInvCLM hR`. -/
def resLinEquiv {la ω p : ℝ} {k₀ : ℤ} (hR : IsSimpleResonance la ω p k₀) :
    resRangeSubmodule 2 k₀ ≃L[ℝ] resRangeSubmodule 0 k₀ :=
  ContinuousLinearEquiv.equivOfInverse
    (((resLinOp la ω p).comp (resRangeSubmodule 2 k₀).subtypeL).codRestrict
      (resRangeSubmodule 0 k₀) fun u₂ ↦ resLinOp_mem_resRangeSubmodule hR u₂.1)
    (((resRightInvCLM hR).comp (resRangeSubmodule 0 k₀).subtypeL).codRestrict
      (resRangeSubmodule 2 k₀) fun v ↦ resRightInvCLM_mem_resRangeSubmodule hR v.1)
    (fun u₂ ↦ Subtype.ext <| by
      change resRightInvCLM hR (resLinOp la ω p u₂.1) = u₂.1
      rw [resRightInvCLM_resLinOp]; exact (resProjCLM_eq_self_iff hR.k₀_ne_zero).mpr u₂.2)
    (fun v ↦ Subtype.ext <| by
      change resLinOp la ω p (resRightInvCLM hR v.1) = v.1
      rw [resLinOp_resRightInvCLM]; exact (resProjCLM_eq_self_iff hR.k₀_ne_zero).mpr v.2)

@[simp] theorem coe_resLinEquiv_apply {la ω p : ℝ} {k₀ : ℤ} (hR : IsSimpleResonance la ω p k₀)
    (u₂ : resRangeSubmodule 2 k₀) :
    (resLinEquiv hR u₂ : PeriodicWiener 0) = resLinOp la ω p u₂.1 := (rfl)

@[simp] theorem coe_resLinEquiv_symm_apply {la ω p : ℝ} {k₀ : ℤ}
    (hR : IsSimpleResonance la ω p k₀) (v : resRangeSubmodule 0 k₀) :
    ((resLinEquiv hR).symm v : PeriodicWiener 2) = resRightInvCLM hR v.1 := (rfl)

end Decomposition

end Papers.arxiv_2401_14108
