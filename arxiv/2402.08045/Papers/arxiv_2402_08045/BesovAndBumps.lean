module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. B. Aleksandrov, V. V. Peller,
   "Triangular projection on $\boldsymbol{S}_p,~0<p<1$, as $\boldsymbol{p}$ approaches 1",
   arXiv:2402.08045, https://arxiv.org/abs/2402.08045. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08045/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2402_08045.TrigPolyLp

/-!
# Analytic Besov Classes $(B_p^{1/p})_+$ and Smooth Partition Bumps

This module formalizes Section 2 (`\label{Besovy}`, `\label{Vn}`) and the smooth even partition
bump and analytic Dirichlet kernel decomposition from Section 6 (`\label{q(t)+q(t-1)}`,
`\label{Q+Q-Dn}`) of A. B. Aleksandrov and V. V. Peller,
*Triangular projection on $\boldsymbol{S}_p,~0<p<1$, as $\boldsymbol{p}$ approaches 1*
(`arXiv:2402.08045`).

## Main declarations

* `Papers.«arxiv-2402.08045».standardSmoothBump`,
  `Papers.«arxiv-2402.08045».exists_smooth_even_partition_bump`,
  `Papers.«arxiv-2402.08045».rieszProjStrictPlus_add_rieszProjMinus_trigPolyOfSamples`: smooth
  even bump function satisfying $q(t) + q(t - 1) = 1$ on $[0, 1]$ and the identity
  $e^{-2\pi i z} \mathbb{P}^+ Q_{m+1}(z) + e^{2\pi i m z} \mathbb{P}_- Q_{m+1}(z) = D_m^+(z)$.
* `Papers.«arxiv-2402.08045».IsSmoothDyadicPartition`,
  `Papers.«arxiv-2402.08045».exists_isSmoothDyadicPartition`,
  `Papers.«arxiv-2402.08045».besovDyadicKernel`, `Papers.«arxiv-2402.08045».besovDyadicBlock`,
  `Papers.«arxiv-2402.08045».besovOneDivPPow`, `Papers.«arxiv-2402.08045».MemBesovOneDivP`:
  definitions and finite-trigonometric-polynomial characterizations of the analytic Besov class
  $(B_p^{1/p})_+$.

## Source correspondence

* `\label{Besovy}`, `\label{Vn}`: `IsSmoothDyadicPartition`, `exists_isSmoothDyadicPartition`,
  `besovDyadicKernel`, `besovDyadicBlock`, `besovOneDivPPow`, `MemBesovOneDivP`.
* `\label{q(t)+q(t-1)}`, `\label{Q+Q-Dn}`: `standardSmoothBump`,
  `exists_smooth_even_partition_bump`,
  `rieszProjStrictPlus_add_rieszProjMinus_trigPolyOfSamples`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2402_08045

public section

open Complex MeasureTheory Set Filter
open scoped Real FourierTransform ContDiff Topology ENNReal

/-! ### Explicit smooth bump and Section 6 Dirichlet kernel decomposition -/

/-- The canonical smooth even bump function `t ↦ Real.smoothTransition (1 + t) *
Real.smoothTransition (1 - t)` supported on `[-1, 1]` satisfying `q(0) = 1` and
`q(t) + q(t - 1) = 1` on `[0, 1]`. -/
noncomputable def standardSmoothBump (t : ℝ) : ℝ :=
  Real.smoothTransition (1 + t) * Real.smoothTransition (1 - t)

theorem standardSmoothBump_def :
    standardSmoothBump =
      fun t ↦ Real.smoothTransition (1 + t) * Real.smoothTransition (1 - t) := by
  ext t; rw [standardSmoothBump]

@[simp]
theorem standardSmoothBump_apply (t : ℝ) :
    standardSmoothBump t = Real.smoothTransition (1 + t) * Real.smoothTransition (1 - t) := by
  rw [standardSmoothBump]

theorem standardSmoothBump_nonneg (t : ℝ) : 0 ≤ standardSmoothBump t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem standardSmoothBump_even (t : ℝ) : standardSmoothBump (-t) = standardSmoothBump t := by
  rw [standardSmoothBump_apply, standardSmoothBump_apply, ← sub_eq_add_neg, sub_neg_eq_add,
    mul_comm]

theorem standardSmoothBump_contDiff : ContDiff ℝ ∞ standardSmoothBump := by
  rw [standardSmoothBump_def]
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem standardSmoothBump_zero : standardSmoothBump 0 = 1 := by simp [standardSmoothBump_apply]

theorem standardSmoothBump_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < standardSmoothBump t :=
  mul_pos (Real.smoothTransition.pos_of_pos (by linarith [ht.1]))
    (Real.smoothTransition.pos_of_pos (by linarith [ht.2]))

theorem standardSmoothBump_eq_zero_of_abs_ge_one {t : ℝ} (ht : 1 ≤ |t|) :
    standardSmoothBump t = 0 := by
  rcases le_abs.mp ht with h | h
  · rw [standardSmoothBump_apply, Real.smoothTransition.zero_of_nonpos (x := 1 - t) (by linarith),
      mul_zero]
  · rw [standardSmoothBump_apply, Real.smoothTransition.zero_of_nonpos (x := 1 + t) (by linarith),
      zero_mul]

theorem support_standardSmoothBump :
    Function.support standardSmoothBump = Set.Ioo (-1 : ℝ) 1 := by
  ext t; rw [Function.mem_support, Set.mem_Ioo]
  refine ⟨fun ht ↦ ?_, fun ht ↦ (standardSmoothBump_pos_of_mem_Ioo ht).ne'⟩
  by_contra hnot; rw [not_and_or, not_lt, not_lt] at hnot
  rcases hnot with h1 | h2
  · exact ht (standardSmoothBump_eq_zero_of_abs_ge_one (le_abs.mpr (Or.inr (by linarith))))
  · exact ht (standardSmoothBump_eq_zero_of_abs_ge_one (le_abs.mpr (Or.inl h2)))

theorem tsupport_standardSmoothBump : tsupport standardSmoothBump = Set.Icc (-1 : ℝ) 1 := by
  rw [tsupport, support_standardSmoothBump, closure_Ioo (by norm_num)]

theorem hasCompactSupport_standardSmoothBump : HasCompactSupport standardSmoothBump := by
  rw [HasCompactSupport, tsupport_standardSmoothBump]; exact isCompact_Icc

theorem standardSmoothBump_add_sub_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    standardSmoothBump t + standardSmoothBump (t - 1) = 1 := by
  have h1 := Real.smoothTransition.one_of_one_le (x := 1 + t) (by linarith [ht.1])
  have h2 := Real.smoothTransition.one_of_one_le (x := 1 - (t - 1)) (by linarith [ht.2])
  have hsum (x : ℝ) : Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
    simp only [Real.smoothTransition]
    have hcomm : expNegInvGlue (1 - x) + expNegInvGlue (1 - (1 - x)) =
        expNegInvGlue x + expNegInvGlue (1 - x) := by rw [sub_sub_cancel, add_comm]
    rw [hcomm, ← add_div, div_self (Real.smoothTransition.pos_denom x).ne']
  rw [standardSmoothBump_apply, standardSmoothBump_apply, h1, one_mul, h2, mul_one,
    show 1 + (t - 1) = t by ring, add_comm]
  exact hsum t

/-- **Section 6 smooth even partition bump** (`\label{q(t)+q(t-1)}`): existence of a nonnegative
$C^\infty$ even function `q : ℝ → ℝ` with `tsupport q = [-1, 1]`, `q > 0` on `(-1, 1)`, `q 0 = 1`,
and `q t + q (t - 1) = 1` for all `t ∈ [0, 1]`. -/
theorem exists_smooth_even_partition_bump :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ (∀ t, 0 ≤ q t) ∧ (∀ t, q (-t) = q t) ∧
      tsupport q = Set.Icc (-1 : ℝ) 1 ∧ (∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 < q t) ∧ q 0 = 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, q t + q (t - 1) = 1) :=
  ⟨standardSmoothBump, standardSmoothBump_contDiff, standardSmoothBump_nonneg,
    standardSmoothBump_even, tsupport_standardSmoothBump,
    fun _ ht ↦ standardSmoothBump_pos_of_mem_Ioo ht, standardSmoothBump_zero,
    fun _ ht ↦ standardSmoothBump_add_sub_one ht⟩

/-- **Section 6 analytic Dirichlet kernel decomposition** (`\label{Q+Q-Dn}`): for any continuous
compactly supported `q : ℝ → ℂ` with `tsupport q ⊆ [-1, 1]` and `q t + q (t - 1) = 1` on `[0, 1]`,
`fourier (-1) z * trigPoly (rieszProjStrictPlus (sampleCoeff q hq_supp (m + 1) _)) z +
  fourier m z * trigPoly (rieszProjMinus (sampleCoeff q hq_supp (m + 1) _)) z =
  dirichletKernelPlus m z`. -/
theorem rieszProjStrictPlus_add_rieszProjMinus_trigPolyOfSamples {q : ℝ → ℂ}
    (hq_supp : HasCompactSupport q) (hq_cont : Continuous q)
    (hq_tsupp : tsupport q ⊆ Set.Icc (-1 : ℝ) 1)
    (hq_part : ∀ t ∈ Set.Icc (0 : ℝ) 1, q t + q (t - 1) = 1) (m : ℕ) (z : UnitAddCircle) :
    fourier (-1 : ℤ) z *
        trigPoly (rieszProjStrictPlus (sampleCoeff q hq_supp (m + 1) (Nat.succ_pos m))) z +
      fourier (m : ℤ) z *
        trigPoly (rieszProjMinus (sampleCoeff q hq_supp (m + 1) (Nat.succ_pos m))) z =
      dirichletKernelPlus m z := by
  have hsupp := sampleCoeff_support_subset_Icc hq_supp hq_cont hq_tsupp (Nat.succ_pos m)
  have hm1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
  have hsp_sub : (rieszProjStrictPlus (sampleCoeff q hq_supp (m + 1) (Nat.succ_pos m))).support ⊆
      Finset.Icc (1 : ℤ) (m : ℤ) := by
    intro k hk; rw [rieszProjStrictPlus_def, Finsupp.mem_support_iff, Finsupp.filter_apply] at hk
    split_ifs at hk with hkpos
    · have hkmem := hsupp k (Finsupp.mem_support_iff.2 hk); rw [hm1] at hkmem
      exact Finset.mem_Icc.2 ⟨by omega, hkmem.2⟩
    · exact absurd rfl hk
  have hsm_sub : (rieszProjMinus (sampleCoeff q hq_supp (m + 1) (Nat.succ_pos m))).support ⊆
      Finset.Icc (-(m : ℤ)) (-1 : ℤ) := by
    intro k hk; rw [rieszProjMinus_def, Finsupp.mem_support_iff, Finsupp.filter_apply] at hk
    split_ifs at hk with hkneg
    · have hkmem := hsupp k (Finsupp.mem_support_iff.2 hk); rw [hm1] at hkmem
      exact Finset.mem_Icc.2 ⟨hkmem.1, by omega⟩
    · exact absurd rfl hk
  have hplus_sum :
      fourier (-1 : ℤ) z *
          trigPoly (rieszProjStrictPlus (sampleCoeff q hq_supp (m + 1) (Nat.succ_pos m))) z =
        ∑ j ∈ Finset.range m,
          q (((j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * fourier (j : ℤ) z := by
    rw [trigPoly_apply, Finsupp.sum, Finset.sum_subset hsp_sub
      (fun k _ hk ↦ by simp [Finsupp.notMem_support_iff.1 hk]), Finset.mul_sum]
    refine Finset.sum_nbij' (fun k : ℤ ↦ (k - 1).toNat) (fun j : ℕ ↦ (j : ℤ) + 1)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range, ← Int.ofNat_lt, Int.toNat_of_nonneg (by omega)]; omega)
      (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Int.toNat_of_nonneg (by omega)]; omega)
      (fun j _ ↦ by simp) (fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    have hkpos : (0 : ℤ) < k := by omega
    have h1 : (((k - 1).toNat + 1 : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast
        (show ((k - 1).toNat : ℤ) + 1 = k by rw [Int.toNat_of_nonneg (by omega)]; ring)
    have h2 : (-1 : ℤ) + k = ((k - 1).toNat : ℤ) := by rw [Int.toNat_of_nonneg (by omega)]; ring
    rw [rieszProjStrictPlus_apply, ite_eq_left_iff.mpr fun h ↦ absurd hkpos h,
      sampleCoeff_apply, mul_left_comm, ← fourier_add, h1, h2]
  have hminus_sum :
      fourier (m : ℤ) z *
          trigPoly (rieszProjMinus (sampleCoeff q hq_supp (m + 1) (Nat.succ_pos m))) z =
        ∑ j ∈ Finset.range m,
          q (((j : ℝ) - (m : ℝ)) / ((m + 1 : ℕ) : ℝ)) * fourier (j : ℤ) z := by
    rw [trigPoly_apply, Finsupp.sum, Finset.sum_subset hsm_sub
      (fun k _ hk ↦ by simp [Finsupp.notMem_support_iff.1 hk]), Finset.mul_sum]
    refine Finset.sum_nbij' (fun k : ℤ ↦ (k + m).toNat) (fun j : ℕ ↦ (j : ℤ) - m)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range, ← Int.ofNat_lt, Int.toNat_of_nonneg (by omega)]; omega)
      (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Int.toNat_of_nonneg (by omega)]; omega)
      (fun j _ ↦ by simp) (fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    have hkneg : k < (0 : ℤ) := by omega
    have h1 : ((k + m).toNat : ℝ) - (m : ℝ) = (k : ℝ) := by
      exact_mod_cast
        (show ((k + m).toNat : ℤ) - (m : ℤ) = k by rw [Int.toNat_of_nonneg (by omega)]; ring)
    have h2 : (m : ℤ) + k = ((k + m).toNat : ℤ) := by rw [Int.toNat_of_nonneg (by omega)]; ring
    rw [rieszProjMinus_apply, ite_eq_left_iff.mpr fun h ↦ absurd hkneg h,
      sampleCoeff_apply, mul_left_comm, ← fourier_add, h1, h2]
  rw [hplus_sum, hminus_sum, ← Finset.sum_add_distrib, dirichletKernelPlus_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  let t : ℝ := ((j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by positivity) hm1_pos.le,
      (div_le_one hm1_pos).2 (by exact_mod_cast (by omega : j + 1 ≤ m + 1))⟩
  have ht_sub : t - 1 = ((j : ℝ) - (m : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
    dsimp only [t]; push_cast; field_simp [hm1_pos.ne']; ring
  rw [← add_mul, ← ht_sub, hq_part t ht_mem, one_mul]

/-! ### Besov class $(B_p^{1/p})_+$ (`\label{Besovy}`, `\label{Vn}`) -/

/-- A smooth dyadic partition of unity (`\label{Besovy}`): `v : ℝ → ℝ` is $C^\infty$, nonnegative,
supported on `[1/2, 2]`, and satisfies `∑' j : ℕ, v (2^{-j} x) = 1` for all `x ≥ 1`. -/
def IsSmoothDyadicPartition (v : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ v ∧ (∀ x, 0 ≤ v x) ∧ tsupport v = Set.Icc (1 / 2 : ℝ) 2 ∧
    ∀ x : ℝ, 1 ≤ x → ∑' j : ℕ, v ((2 : ℝ) ^ (-(j : ℤ)) * x) = 1

theorem isSmoothDyadicPartition_def (v : ℝ → ℝ) :
    IsSmoothDyadicPartition v ↔
      ContDiff ℝ ∞ v ∧ (∀ x, 0 ≤ v x) ∧ tsupport v = Set.Icc (1 / 2 : ℝ) 2 ∧
        ∀ x : ℝ, 1 ≤ x → ∑' j : ℕ, v ((2 : ℝ) ^ (-(j : ℤ)) * x) = 1 := Iff.rfl

theorem IsSmoothDyadicPartition.contDiff {v : ℝ → ℝ} (hv : IsSmoothDyadicPartition v) :
    ContDiff ℝ ∞ v := hv.1

theorem IsSmoothDyadicPartition.continuous {v : ℝ → ℝ} (hv : IsSmoothDyadicPartition v) :
    Continuous v := hv.contDiff.continuous

theorem IsSmoothDyadicPartition.hasCompactSupport {v : ℝ → ℝ} (hv : IsSmoothDyadicPartition v) :
    HasCompactSupport v := by
  rw [HasCompactSupport, hv.2.2.1]; exact isCompact_Icc

theorem IsSmoothDyadicPartition.apply_eq_zero_of_le_half {v : ℝ → ℝ}
    (hv : IsSmoothDyadicPartition v) {x : ℝ} (hx : x ≤ 1 / 2) : v x = 0 := by
  have hlt : ∀ y : ℝ, y < 1 / 2 → v y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ by rw [hv.2.2.1, Set.mem_Icc] at hmem; linarith
  rcases hx.lt_or_eq with h | rfl
  · exact hlt x h
  · have htend : Tendsto v (𝓝[<] (1 / 2 : ℝ)) (𝓝 (v (1 / 2))) :=
      (hv.continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have hzero : Tendsto v (𝓝[<] (1 / 2 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hlt y hy).symm)
    exact tendsto_nhds_unique htend hzero

theorem IsSmoothDyadicPartition.apply_eq_zero_of_two_le {v : ℝ → ℝ}
    (hv : IsSmoothDyadicPartition v) {x : ℝ} (hx : 2 ≤ x) : v x = 0 := by
  have hgt : ∀ y : ℝ, 2 < y → v y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ by rw [hv.2.2.1, Set.mem_Icc] at hmem; linarith
  rcases hx.lt_or_eq with h | rfl
  · exact hgt x h
  · have htend : Tendsto v (𝓝[>] (2 : ℝ)) (𝓝 (v 2)) :=
      (hv.continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have hzero : Tendsto v (𝓝[>] (2 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hgt y hy).symm)
    exact tendsto_nhds_unique htend hzero

/-- Explicit inhabitant of `IsSmoothDyadicPartition` built from `Real.smoothTransition`. -/
theorem exists_isSmoothDyadicPartition : ∃ v : ℝ → ℝ, IsSmoothDyadicPartition v := by
  let ψ : ℝ → ℝ := fun x ↦ Real.smoothTransition (2 * x - 1)
  let v : ℝ → ℝ := fun x ↦ ψ x - ψ (x / 2)
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hψ_zero {x : ℝ} (hx : x ≤ 1 / 2) : ψ x = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hψ_one {x : ℝ} (hx : 1 ≤ x) : ψ x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hv_nonneg (x : ℝ) : 0 ≤ v x := by
    rcases le_or_gt x 0 with hx | hx
    · rw [show v x = ψ x - ψ (x / 2) from rfl, hψ_zero (by linarith), hψ_zero (by linarith),
        sub_self]
    · exact sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))
  have hv_supp : Function.support v = Set.Ioo (1 / 2 : ℝ) 2 := by
    ext x; rw [Function.mem_support, Set.mem_Ioo]
    refine ⟨fun hne ↦ ?_, fun ⟨hx1, hx2⟩ ↦ ?_⟩
    · by_contra hnot; rw [not_and_or, not_lt, not_lt] at hnot
      rcases hnot with hx | hx
      · exact hne (by simp [v, hψ_zero hx, hψ_zero (by linarith : x / 2 ≤ 1 / 2)])
      · exact hne (by simp [v, hψ_one (by linarith : 1 ≤ x), hψ_one (by linarith : 1 ≤ x / 2)])
    · rcases le_or_gt x 1 with hxle | hxgt
      · have h1 := Real.smoothTransition.pos_of_pos (x := 2 * x - 1) (by linarith)
        have h2 := hψ_zero (by linarith : x / 2 ≤ 1 / 2)
        dsimp only [v, ψ] at *; linarith
      · have h1 := hψ_one hxgt.le
        have h2 := Real.smoothTransition.lt_one_of_lt_one (x := 2 * (x / 2) - 1) (by linarith)
        dsimp only [v, ψ] at *; linarith
  refine ⟨v, hψ_smooth.sub (hψ_smooth.comp (contDiff_id.div_const 2)), hv_nonneg,
    by rw [tsupport, hv_supp, closure_Ioo (by norm_num)], fun x hx ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * x)
  have hN_pow : x / 2 ^ N ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [lt_of_lt_of_le hN (by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le :
      (N : ℝ) ≤ (2 : ℝ) ^ N)]
  have hzero (j : ℕ) (hj : N ≤ j) : v ((2 : ℝ) ^ (-(j : ℤ)) * x) = 0 := by
    have hj_pow : (2 : ℝ) ^ (-(j : ℤ)) * x ≤ 1 / 2 := by
      rw [_root_.zpow_neg, inv_mul_eq_div, zpow_natCast]
      exact (div_le_div_of_nonneg_left (by linarith) (by positivity)
        (pow_le_pow_right₀ one_le_two hj)).trans hN_pow
    exact Function.notMem_support.mp fun hmem ↦ by rw [hv_supp] at hmem; linarith [hmem.1]
  rw [tsum_eq_sum (s := Finset.range N)
    fun j hj ↦ hzero j (not_lt.1 (Finset.mem_range.not.1 hj))]
  have htelesc : ∀ k : ℕ, ∑ j ∈ Finset.range k, v ((2 : ℝ) ^ (-(j : ℤ)) * x) =
      ψ x - ψ ((2 : ℝ) ^ (-(k : ℤ)) * x) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]; dsimp only [v]
      rw [show (2 : ℝ) ^ (-(k : ℤ)) * x / 2 = (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * x by
        rw [Nat.cast_succ, neg_add, _root_.zpow_add₀ two_ne_zero, _root_.zpow_neg_one]; ring]
      ring
  rw [htelesc N, hψ_one hx,
    hψ_zero (by simpa [_root_.zpow_neg, inv_mul_eq_div] using hN_pow), sub_zero]

/-- The dyadic Besov kernel $V_n(z) = \sum_{j > 0} v(2^{-n} j) e^{2\pi i j z}$ on `UnitAddCircle`
(`\label{Vn}`). -/
noncomputable def besovDyadicKernel (v : ℝ → ℝ) (n : ℕ) (z : UnitAddCircle) : ℂ :=
  ∑' j : ℕ, if 0 < j then (v ((2 : ℝ) ^ (-(n : ℤ)) * j) : ℂ) * fourier (j : ℤ) z else 0

theorem besovDyadicKernel_def (v : ℝ → ℝ) (n : ℕ) :
    besovDyadicKernel v n = fun z ↦ ∑' j : ℕ,
      if 0 < j then (v ((2 : ℝ) ^ (-(n : ℤ)) * j) : ℂ) * fourier (j : ℤ) z else 0 := by
  ext z; rw [besovDyadicKernel]

/-- The $n$-th dyadic Besov block $(\varphi * V_n)(z) =
\sum_{j > 0} \widehat{\varphi}(j) v(2^{-n} j) e^{2\pi i j z}$ (`\label{Vn}`). -/
noncomputable def besovDyadicBlock (v : ℝ → ℝ) (f : ℂ → ℂ) (n : ℕ) (z : UnitAddCircle) : ℂ :=
  ∑' j : ℕ, if 0 < j then
    Complex.diskTaylorCoeff f j * (v ((2 : ℝ) ^ (-(n : ℤ)) * j) : ℂ) * fourier (j : ℤ) z else 0

theorem besovDyadicBlock_def (v : ℝ → ℝ) (f : ℂ → ℂ) (n : ℕ) :
    besovDyadicBlock v f n = fun z ↦ ∑' j : ℕ, if 0 < j then
      Complex.diskTaylorCoeff f j * (v ((2 : ℝ) ^ (-(n : ℤ)) * j) : ℂ) * fourier (j : ℤ) z
    else 0 := by ext z; rw [besovDyadicBlock]

/-- For a smooth dyadic partition `v`, `besovDyadicKernel v n` coincides with the sampled
trigonometric polynomial $Q_{2^n}$ associated with `v`. -/
theorem besovDyadicKernel_eq_trigPoly_sampleCoeff {v : ℝ → ℝ} (hv : IsSmoothDyadicPartition v)
    (n : ℕ) :
    besovDyadicKernel v n =
      trigPoly (sampleCoeff (fun x ↦ (v x : ℂ)) (hv.hasCompactSupport.comp_left ofReal_zero)
        (2 ^ n) (pow_pos two_pos n)) := by
  ext z
  have hsupp : HasCompactSupport (fun x : ℝ ↦ (v x : ℂ)) :=
    hv.hasCompactSupport.comp_left ofReal_zero
  let c := sampleCoeff (fun x ↦ (v x : ℂ)) hsupp (2 ^ n) (pow_pos two_pos n)
  have hc_zero_nonpos (k : ℤ) (hk : k ≤ 0) : c k = 0 := by
    rw [show c k = (v ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) : ℂ) from sampleCoeff_apply _ _ _ _ _]
    have hk_le : (k : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ 1 / 2 :=
      (div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.2 hk) (by positivity)).trans (by norm_num)
    rw [hv.apply_eq_zero_of_le_half hk_le, ofReal_zero]
  have hc_zero_ge (j : ℕ) (hj : 2 ^ (n + 1) ≤ j) :
      v ((2 : ℝ) ^ (-(n : ℤ)) * j) = 0 := by
    apply hv.apply_eq_zero_of_two_le
    rw [_root_.zpow_neg, zpow_natCast, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have : 2 * 2 ^ n ≤ j := by simpa [pow_succ, mul_comm] using hj
    exact_mod_cast this
  rw [besovDyadicKernel, tsum_eq_sum (s := Finset.range (2 ^ (n + 1))) (fun j hj ↦ by
    have hj' : 2 ^ (n + 1) ≤ j := not_lt.1 (Finset.mem_range.not.1 hj)
    rw [hc_zero_ge j hj', ofReal_zero, zero_mul, ite_self])]
  let emb : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h ↦ Int.ofNat.inj h⟩
  have hc_sub : c.support ⊆ (Finset.range (2 ^ (n + 1))).map emb := by
    intro k hk
    rw [Finsupp.mem_support_iff] at hk
    have hkpos : 0 < k := by
      by_contra hle; exact hk (hc_zero_nonpos k (not_lt.1 hle))
    lift k to ℕ using hkpos.le
    rw [Finset.mem_map]
    refine ⟨k, Finset.mem_range.2 ?_, rfl⟩
    by_contra hge
    have hge' : 2 ^ (n + 1) ≤ k := not_lt.1 hge
    apply hk
    rw [show c (k : ℤ) = (v (((k : ℤ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) : ℂ) from
      sampleCoeff_apply _ _ _ _ _]
    have hdiv : ((k : ℤ) : ℝ) / ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (-(n : ℤ)) * (k : ℝ) := by
      rw [_root_.zpow_neg, zpow_natCast, inv_mul_eq_div]; push_cast; rfl
    rw [hdiv, hc_zero_ge k hge', ofReal_zero]
  rw [trigPoly_apply, Finsupp.sum, Finset.sum_subset hc_sub
    (fun k _ hk ↦ by rw [Finsupp.notMem_support_iff.1 hk, zero_mul]), Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hemb : emb j = (j : ℤ) := rfl
  rw [hemb]
  split_ifs with hj
  · have hdiv : ((j : ℤ) : ℝ) / ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (-(n : ℤ)) * (j : ℝ) := by
      rw [_root_.zpow_neg, zpow_natCast, inv_mul_eq_div]; push_cast; rfl
    rw [sampleCoeff_apply, hdiv]
  · have hj0 : j = 0 := by omega
    subst hj0
    have h0 := hc_zero_nonpos 0 le_rfl
    dsimp only [c] at h0
    rw [Nat.cast_zero, h0, zero_mul]

/-- The finitely supported Fourier coefficient vector of the $n$-th dyadic Besov block
`besovDyadicBlock v f n` for a smooth dyadic partition `v`. -/
noncomputable def besovDyadicBlockCoeff (v : ℝ → ℝ) (f : ℂ → ℂ) (n : ℕ) : ℤ →₀ ℂ :=
  Finsupp.onFinset (Finset.Icc (1 : ℤ) ((2 ^ (n + 1) : ℕ) - 1 : ℤ))
    (fun k ↦ if 1 ≤ k ∧ k ≤ ((2 ^ (n + 1) : ℕ) - 1 : ℤ) then
      Complex.diskTaylorCoeff f k.toNat * (v ((2 : ℝ) ^ (-(n : ℤ)) * k.toNat) : ℂ) else 0)
    (fun k hk ↦ by
      split_ifs at hk with h
      · exact Finset.mem_Icc.2 h
      · exact absurd rfl hk)

theorem besovDyadicBlockCoeff_def (v : ℝ → ℝ) (f : ℂ → ℂ) (n : ℕ) (k : ℤ) :
    besovDyadicBlockCoeff v f n k =
      if 1 ≤ k ∧ k ≤ ((2 ^ (n + 1) : ℕ) - 1 : ℤ) then
        Complex.diskTaylorCoeff f k.toNat * (v ((2 : ℝ) ^ (-(n : ℤ)) * k.toNat) : ℂ)
      else 0 := by
  rw [besovDyadicBlockCoeff, Finsupp.onFinset_apply]

@[simp]
theorem besovDyadicBlockCoeff_apply (v : ℝ → ℝ) (f : ℂ → ℂ) (n : ℕ) (k : ℤ) :
    besovDyadicBlockCoeff v f n k =
      if 1 ≤ k ∧ k ≤ ((2 ^ (n + 1) : ℕ) - 1 : ℤ) then
        Complex.diskTaylorCoeff f k.toNat * (v ((2 : ℝ) ^ (-(n : ℤ)) * k.toNat) : ℂ)
      else 0 :=
  besovDyadicBlockCoeff_def v f n k

theorem besovDyadicBlock_eq_trigPoly {v : ℝ → ℝ} (hv : IsSmoothDyadicPartition v) (f : ℂ → ℂ)
    (n : ℕ) :
    besovDyadicBlock v f n = trigPoly (besovDyadicBlockCoeff v f n) := by
  ext z
  have hv_ge (j : ℕ) (hj : 2 ^ (n + 1) ≤ j) : v ((2 : ℝ) ^ (-(n : ℤ)) * j) = 0 := by
    apply hv.apply_eq_zero_of_two_le
    rw [_root_.zpow_neg, zpow_natCast, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have : 2 * 2 ^ n ≤ j := by simpa [pow_succ, mul_comm] using hj
    exact_mod_cast this
  rw [besovDyadicBlock, tsum_eq_sum (s := Finset.range (2 ^ (n + 1))) (fun j hj ↦ by
    have hj' : 2 ^ (n + 1) ≤ j := not_lt.1 (Finset.mem_range.not.1 hj)
    rw [hv_ge j hj', ofReal_zero, mul_zero, zero_mul, ite_self])]
  let emb : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h ↦ Int.ofNat.inj h⟩
  let S : Finset ℤ := (Finset.range (2 ^ (n + 1))).map emb
  have hsub : (besovDyadicBlockCoeff v f n).support ⊆ S := by
    intro k hk
    rw [Finsupp.mem_support_iff, besovDyadicBlockCoeff_def] at hk
    split_ifs at hk with h
    · lift k to ℕ using (by omega)
      rw [Finset.mem_map]
      exact ⟨k, Finset.mem_range.2 (by omega), rfl⟩
    · exact absurd rfl hk
  rw [trigPoly_apply, Finsupp.sum, Finset.sum_subset hsub
    (fun k _ hk ↦ by rw [Finsupp.notMem_support_iff.1 hk, zero_mul]), Finset.sum_map]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hemb : emb j = (j : ℤ) := rfl
  rw [hemb, besovDyadicBlockCoeff_def]
  split_ifs with hj0 hcond
  · rw [Int.toNat_natCast]
  · exfalso; exact hcond ⟨by omega, by omega⟩
  · exfalso; omega
  · rw [zero_mul]

theorem besovDyadicBlockCoeff_support_subset {v : ℝ → ℝ} (hv : IsSmoothDyadicPartition v)
    (f : ℂ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (besovDyadicBlockCoeff v f n).support ⊆
      Finset.Icc (((2 ^ (n - 1) : ℕ) : ℤ) + 1) (((2 ^ (n + 1) : ℕ) : ℤ) - 1) := by
  intro k hk
  rw [Finsupp.mem_support_iff, besovDyadicBlockCoeff_def] at hk
  split_ifs at hk with h
  · rw [Finset.mem_Icc]
    refine ⟨?_, h.2⟩
    by_contra hlt
    have hk_le : k.toNat ≤ 2 ^ (n - 1) := by omega
    have hx_le : (2 : ℝ) ^ (-(n : ℤ)) * (k.toNat : ℝ) ≤ 1 / 2 := by
      rw [_root_.zpow_neg, zpow_natCast, inv_mul_eq_div, div_le_iff₀ (by positivity)]
      have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
      have hk' : (k.toNat : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast hk_le
      linarith
    apply hk
    rw [hv.apply_eq_zero_of_le_half hx_le, ofReal_zero, mul_zero]
  · exact absurd rfl hk

/-- The $p$-th power Besov norm $\sum_{n \ge 0} 2^n \|\varphi * V_n\|_{L^p(\mathbb{T})}^p$
defining $(B_p^{1/p})_+$ (`\label{Besovy}`). -/
noncomputable def besovOneDivPPow (v : ℝ → ℝ) (p : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ n * circleLpPow p (besovDyadicBlock v f n))

theorem besovOneDivPPow_def (v : ℝ → ℝ) (p : ℝ) (f : ℂ → ℂ) :
    besovOneDivPPow v p f =
      ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ n * circleLpPow p (besovDyadicBlock v f n)) := by
  rw [besovOneDivPPow]

/-- Membership predicate for the analytic Besov class $(B_p^{1/p})_+$ (`\label{Besovy}`). -/
def MemBesovOneDivP (v : ℝ → ℝ) (p : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ 0 < p ∧ besovOneDivPPow v p f < ⊤

theorem memBesovOneDivP_def (v : ℝ → ℝ) (p : ℝ) (f : ℂ → ℂ) :
    MemBesovOneDivP v p f ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ 0 < p ∧ besovOneDivPPow v p f < ⊤ := Iff.rfl

@[simp]
theorem memBesovOneDivP_iff {v : ℝ → ℝ} {p : ℝ} {f : ℂ → ℂ} :
    MemBesovOneDivP v p f ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ 0 < p ∧ besovOneDivPPow v p f < ⊤ := Iff.rfl

@[simp]
theorem besovOneDivPPow_zero (v : ℝ → ℝ) {p : ℝ} (hp : 0 < p) :
    besovOneDivPPow v p (fun _ ↦ 0) = 0 := by
  simp [besovOneDivPPow_def, besovDyadicBlock, Complex.diskTaylorCoeff_def, circleLpPow_def,
    hp.ne']

theorem memBesovOneDivP_zero (v : ℝ → ℝ) {p : ℝ} (hp : 0 < p) :
    MemBesovOneDivP v p (fun _ ↦ 0) := ⟨differentiableOn_const 0, hp, by simp [hp]⟩

end

end Papers.arxiv_2402_08045
