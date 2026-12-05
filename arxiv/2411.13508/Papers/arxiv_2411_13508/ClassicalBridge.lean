module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan P. Creedon, "Existence of All Wilton
   Ripples of the Kawahara Equation", arXiv:2411.13508 (arXiv:2411.13508v2),
   https://arxiv.org/abs/2411.13508, DOI: https://doi.org/10.1007/s00021-026-01014-9. Original
   paper copyright (c) 2026 Ryan P. Creedon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Papers.arxiv_2411_13508.OperatorSetup

import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Kawahara Equation: Cosine Product Calculus and Classical PDE/ODE Bridges

Cosine-mode product formulas, coefficient bounds, Sobolev Cauchy-product calculus, and classical
traveling-wave ODE/PDE bridges for $1 : K$ Wilton ripples of the Kawahara equation. All results
are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_13508.cosMode_mul_cosMode`,
  `Papers.arxiv_2411_13508.realCoeff_cosMode_mul`,
  `Papers.arxiv_2411_13508.cosCoeffCLM_cosMode_mul`,
  `Papers.arxiv_2411_13508.cosCoeffCLM_mul_eq_zero_of_gt`,
  `Papers.arxiv_2411_13508.cosCoeffCLM_add_mul_of_le`,
  `Papers.arxiv_2411_13508.norm_cosCoeffCLM_le`,
  `Papers.arxiv_2411_13508.abs_cosCoeffCLM_le_two_norm`,
  `Papers.arxiv_2411_13508.iteratedDeriv_mul_zero_evenCircleSobolev`,
  `Papers.arxiv_2411_13508.classicalODE_iff_kawaharaOp`,
  `Papers.arxiv_2411_13508.travelingWave_solves_kawaharaPDE`.

## Source correspondence

In `Kawahara_Wilton_Ripples_v2.tex` (`arXiv:2411.13508v2`):
- `\label{kEqn1}`--`\label{kEqn_final}` (Section 1):
  `Papers.arxiv_2411_13508.travelingWave_solves_kawaharaPDE`,
  `Papers.arxiv_2411_13508.classicalODE_iff_kawaharaOp`.
- Section 2.3 and Lemma 1 (`\label{ODEHeir}`--`\label{ODESolv}`):
  `Papers.arxiv_2411_13508.cosMode_mul_cosMode`,
  `Papers.arxiv_2411_13508.cosCoeffCLM_cosMode_mul`,
  `Papers.arxiv_2411_13508.cosCoeffCLM_mul_eq_zero_of_gt`,
  `Papers.arxiv_2411_13508.cosCoeffCLM_add_mul_of_le`,
  `Papers.arxiv_2411_13508.iteratedDeriv_mul_zero_evenCircleSobolev`.

## Formalization Notes

None affecting the formalized statements; minor typographical slips in the Section 1 prose
(`\sigma(\sigma^2)_x` for `\sigma(u^2)_x` in `\eqref{kEqn_trav}` and `k` for `\kappa` above
`\eqref{kEqn_final}`) are normalized directly.
-/

public section

noncomputable section

open Bifurcation Filter MeasureTheory Set Topology
open TauCeti (CircleSobolev)
open AddCircle (EvenCircleSobolev)
open scoped ContDiff InnerProductSpace Real Nat

namespace Papers.arxiv_2411_13508

local instance instFactTwoPiPosBridge : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
local instance instFactHalfLtFourBridge : Fact ((1 / 2 : ℝ) < 4) := ⟨by norm_num⟩
local instance instFactHalfLtSixBridge : Fact ((1 / 2 : ℝ) < 6) := ⟨by norm_num⟩

/-! ### 1. Cosine-Mode Product Calculus, Coefficient Bounds, and Classical Bridges -/

section CosineCalculusAndBridges

/-- Product identity for cosine modes in `EvenCircleSobolev s` (`s > 1 / 2`):
`cosMode s j * cosMode s k = (1 / 2) • cosMode s |(j : ℤ) - k| + (1 / 2) • cosMode s (j + k)`. -/
theorem cosMode_mul_cosMode (s : ℝ) [hs : Fact (1 / 2 < s)] (j k : ℕ) :
    EvenCircleSobolev.cosMode s j * EvenCircleSobolev.cosMode s k =
      (1 / 2 : ℝ) • EvenCircleSobolev.cosMode s ((j : ℤ) - k).natAbs +
        (1 / 2 : ℝ) • EvenCircleSobolev.cosMode s (j + k) := by
  refine EvenCircleSobolev.toRealContinuousMap_injective (2 * π) hs.out ?_
  ext x
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp only [EvenCircleSobolev.toRealContinuousMap_mul, map_add, map_smul,
    ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
    EvenCircleSobolev.toRealContinuousMap_cosMode]
  have hcos_abs : Real.cos ((((j : ℤ) - k).natAbs : ℝ) * x) =
      Real.cos ((j : ℝ) * x - (k : ℝ) * x) := by
    have hcast : (((j : ℤ) - k).natAbs : ℝ) = |((j : ℝ) - k)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
    rw [hcast, ← sub_mul]
    rcases le_or_gt (k : ℝ) j with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [abs_of_neg (sub_neg.mpr h), neg_mul, Real.cos_neg]
  have hcos_add : Real.cos (((j + k : ℕ) : ℝ) * x) = Real.cos ((j : ℝ) * x + (k : ℝ) * x) := by
    push_cast; ring_nf
  rw [hcos_abs, hcos_add]
  linarith [Real.cos_add ((j : ℝ) * x) ((k : ℝ) * x),
    Real.cos_sub ((j : ℝ) * x) ((k : ℝ) * x)]

/-- Convolution formula for multiplication by a single cosine mode `cosMode s j`. -/
theorem realCoeff_cosMode_mul (s : ℝ) [Fact (1 / 2 < s)] (j : ℕ)
    (b : EvenCircleSobolev s) (n : ℤ) :
    (EvenCircleSobolev.cosMode s j * b).realCoeff n =
      (1 / 2 : ℝ) * b.realCoeff (n - j) + (1 / 2 : ℝ) * b.realCoeff (n + j) := by
  rw [EvenCircleSobolev.realCoeff_mul]
  have heq : (fun m : ℤ ↦ (EvenCircleSobolev.cosMode s j).realCoeff (n - m) * b.realCoeff m) =
      fun m : ℤ ↦ (if m = n - j then (1 / 2 : ℝ) * b.realCoeff (n - j) else 0) +
        (if m = n + j then (1 / 2 : ℝ) * b.realCoeff (n + j) else 0) := by
    ext m
    rw [EvenCircleSobolev.realCoeff_cosMode]
    have h1 : n - m = (j : ℤ) ↔ m = n - j := by omega
    have h2 : n - m = -(j : ℤ) ↔ m = n + j := by omega
    simp only [h1, h2]
    by_cases hm1 : m = n - j
    · by_cases hm2 : m = n + j
      · simp [hm1, hm1.symm.trans hm2]; ring
      · have hne : n - (j : ℤ) ≠ n + j := fun h ↦ hm2 (hm1.trans h)
        simp [hm1, hne]
    · by_cases hm2 : m = n + j
      · have hne : n + (j : ℤ) ≠ n - j := fun h ↦ hm1 (hm2.trans h)
        simp [hm2, hne]
      · simp [hm1, hm2]
  rw [heq, ((hasSum_ite_eq (n - j) ((1 / 2 : ℝ) * b.realCoeff (n - j))).add
    (hasSum_ite_eq (n + j) ((1 / 2 : ℝ) * b.realCoeff (n + j)))).tsum_eq]

/-- Cosine Fourier coefficient of `cosMode s j * b` (`s > 1 / 2`). -/
theorem cosCoeffCLM_cosMode_mul (s : ℝ) [Fact (1 / 2 < s)] (j k : ℕ)
    (b : EvenCircleSobolev s) :
    EvenCircleSobolev.cosCoeffCLM s k (EvenCircleSobolev.cosMode s j * b) =
      if k = 0 then
        if j = 0 then EvenCircleSobolev.cosCoeffCLM s 0 b
        else (1 / 2 : ℝ) * EvenCircleSobolev.cosCoeffCLM s j b
      else
        (if j = k then EvenCircleSobolev.cosCoeffCLM s 0 b
          else (1 / 2 : ℝ) * EvenCircleSobolev.cosCoeffCLM s ((k : ℤ) - j).natAbs b) +
        (1 / 2 : ℝ) * EvenCircleSobolev.cosCoeffCLM s (k + j) b := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [↓reduceIte, EvenCircleSobolev.cosCoeffCLM_zero, realCoeff_cosMode_mul, zero_sub,
      zero_add, EvenCircleSobolev.realCoeff_neg_arg]
    rw [EvenCircleSobolev.realCoeff_eq_cosCoeffCLM b j]
    by_cases hj : j = 0
    · subst hj; simp; ring
    · simp [hj]; ring
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    simp only [hk, ↓reduceIte, EvenCircleSobolev.cosCoeffCLM_of_pos s hkpos, realCoeff_cosMode_mul]
    rw [EvenCircleSobolev.realCoeff_eq_cosCoeffCLM b ((k : ℤ) - j),
      EvenCircleSobolev.realCoeff_eq_cosCoeffCLM b ((k : ℤ) + j)]
    have hne : ((k : ℤ) + j) ≠ 0 := by omega
    have hnat : ((k : ℤ) + j).natAbs = k + j := by omega
    simp only [hne, ↓reduceIte, hnat]
    by_cases hjk : j = k
    · subst hjk; simp; ring
    · have hsub : (k : ℤ) - j ≠ 0 := by omega
      simp [hjk, hsub]; ring

/-- Bandlimited multiplication: if `a` is supported on modes `≤ M` and `b` on modes `≤ N`, then
`a * b` vanishes on all modes `> M + N`. -/
theorem cosCoeffCLM_mul_eq_zero_of_gt {s : ℝ} [Fact (1 / 2 < s)] {M N : ℕ}
    {a b : EvenCircleSobolev s}
    (ha : ∀ j > M, EvenCircleSobolev.cosCoeffCLM s j a = 0)
    (hb : ∀ l > N, EvenCircleSobolev.cosCoeffCLM s l b = 0)
    {m : ℕ} (hm : M + N < m) :
    EvenCircleSobolev.cosCoeffCLM s m (a * b) = 0 := by
  rw [EvenCircleSobolev.cosCoeffCLM_of_pos s (by omega : 0 < m), EvenCircleSobolev.realCoeff_mul]
  have hzero : ∀ k : ℤ, a.realCoeff ((m : ℤ) - k) * b.realCoeff k = 0 := by
    intro k
    by_cases hk : N < k.natAbs
    · rw [EvenCircleSobolev.realCoeff_eq_cosCoeffCLM b k]
      simp [show k ≠ 0 by omega, hb k.natAbs hk]
    · have ha_gt : M < ((m : ℤ) - k).natAbs := by omega
      rw [EvenCircleSobolev.realCoeff_eq_cosCoeffCLM a ((m : ℤ) - k)]
      simp [show (m : ℤ) - k ≠ 0 by omega, ha ((m : ℤ) - k).natAbs ha_gt]
  simp [hzero]

/-- Top-mode product formula: if `1 ≤ M`, `1 ≤ N`, `a` is supported on `≤ M` and `b` on `≤ N`, then
`a * b` has `(M + N)`-th cosine coefficient `(1 / 2) * a_M * b_N`. -/
theorem cosCoeffCLM_add_mul_of_le {s : ℝ} [Fact (1 / 2 < s)] {M N : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) {a b : EvenCircleSobolev s}
    (ha : ∀ j > M, EvenCircleSobolev.cosCoeffCLM s j a = 0)
    (hb : ∀ l > N, EvenCircleSobolev.cosCoeffCLM s l b = 0) :
    EvenCircleSobolev.cosCoeffCLM s (M + N) (a * b) =
      (1 / 2 : ℝ) * EvenCircleSobolev.cosCoeffCLM s M a *
        EvenCircleSobolev.cosCoeffCLM s N b := by
  rw [EvenCircleSobolev.cosCoeffCLM_of_pos s (by omega : 0 < M + N),
    EvenCircleSobolev.realCoeff_mul]
  have hsingle : ∀ k : ℤ, k ≠ (N : ℤ) →
      a.realCoeff (((M + N : ℕ) : ℤ) - k) * b.realCoeff k = 0 := by
    intro k hk
    by_cases hk_gt : N < k.natAbs
    · rw [EvenCircleSobolev.realCoeff_eq_cosCoeffCLM b k]
      simp [show k ≠ 0 by omega, hb k.natAbs hk_gt]
    · have ha_gt : M < (((M + N : ℕ) : ℤ) - k).natAbs := by omega
      have hne : ((M + N : ℕ) : ℤ) - k ≠ 0 := by omega
      rw [EvenCircleSobolev.realCoeff_eq_cosCoeffCLM a (((M + N : ℕ) : ℤ) - k)]
      simp only [hne, ↓reduceIte, ha _ ha_gt, zero_div, zero_mul]
  have hM0 : (M : ℤ) ≠ 0 := by omega
  have hN0 : (N : ℤ) ≠ 0 := by omega
  rw [tsum_eq_single (N : ℤ) hsingle,
    show ((M + N : ℕ) : ℤ) - (N : ℤ) = (M : ℤ) by omega,
    EvenCircleSobolev.realCoeff_eq_cosCoeffCLM a (M : ℤ),
    EvenCircleSobolev.realCoeff_eq_cosCoeffCLM b (N : ℤ)]
  simp only [hM0, hN0, ↓reduceIte, Int.natAbs_natCast]
  ring

/-- Weighted bound on `cosCoeffCLM s k f`. -/
theorem norm_cosCoeffCLM_le (s : ℝ) (k : ℕ) (f : EvenCircleSobolev s) :
    |EvenCircleSobolev.cosCoeffCLM s k f| ≤
      (if k = 0 then 1 else 2) * CircleSobolev.weight (-s) (k : ℤ) * ‖f‖ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using EvenCircleSobolev.abs_realCoeff_le f 0
  · simp only [hk, ↓reduceIte,
      EvenCircleSobolev.cosCoeffCLM_of_pos s (Nat.pos_of_ne_zero hk), abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (EvenCircleSobolev.abs_realCoeff_le f (k : ℤ)) (by norm_num)

/-- Uniform bound `|cosCoeffCLM s k f| ≤ 2 * ‖f‖` for `0 ≤ s`. -/
theorem abs_cosCoeffCLM_le_two_norm {s : ℝ} (hs : 0 ≤ s) (k : ℕ) (f : EvenCircleSobolev s) :
    |EvenCircleSobolev.cosCoeffCLM s k f| ≤ 2 * ‖f‖ := by
  have hw : CircleSobolev.weight (-s) (k : ℤ) ≤ 1 := by
    simpa [CircleSobolev.weight_zero_left] using
      CircleSobolev.weight_le_weight (show -s ≤ 0 by linarith) (k : ℤ)
  have hpre : (if k = 0 then (1 : ℝ) else 2) ≤ 2 := by split_ifs <;> norm_num
  simpa using (norm_cosCoeffCLM_le s k f).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul hpre hw (CircleSobolev.weight_nonneg _ _) (by norm_num)) (norm_nonneg f)

/-- Cauchy-product formula at `0` for `ℝ → EvenCircleSobolev s` (`s > 1 / 2`). -/
theorem iteratedDeriv_mul_zero_evenCircleSobolev {s : ℝ} [hs : Fact (1 / 2 < s)]
    {u v : ℝ → EvenCircleSobolev s} {m : ℕ}
    (hu : ContDiffAt ℝ m u 0) (hv : ContDiffAt ℝ m v 0) :
    (m.factorial : ℝ)⁻¹ • iteratedDeriv m (fun a ↦ u a * v a) 0 =
      ∑ i ∈ Finset.range (m + 1),
        (((m - i).factorial : ℝ)⁻¹ • iteratedDeriv (m - i) u 0) *
          ((i.factorial : ℝ)⁻¹ • iteratedDeriv i v 0) := by
  let L := EvenCircleSobolev.toRealContinuousMap (2 * π) hs.out
  refine EvenCircleSobolev.toRealContinuousMap_injective (2 * π) hs.out ?_
  have huv : ContDiffAt ℝ m (fun a ↦ u a * v a) 0 := by
    simpa only [Function.comp_def, EvenCircleSobolev.mulCLM_apply] using
      ((EvenCircleSobolev.mulCLM (s := s)).contDiff.contDiffAt.comp 0 hu).clm_apply hv
  have hLu : ContDiffAt ℝ m (fun a ↦ L (u a)) 0 := (L.contDiff.contDiffAt).comp 0 hu
  have hLv : ContDiffAt ℝ m (fun a ↦ L (v a)) 0 := (L.contDiff.contDiffAt).comp 0 hv
  have hLHS : L ((m.factorial : ℝ)⁻¹ • iteratedDeriv m (fun a ↦ u a * v a) 0) =
      (m.factorial : ℝ)⁻¹ • iteratedDeriv m (fun a ↦ L (u a) * L (v a)) 0 := by
    rw [map_smul, ← Bifurcation.iteratedDeriv_comp_continuousLinearMap L huv]
    congr 1; exact congrArg (fun f ↦ iteratedDeriv m f 0) (funext fun a ↦ by
      simp [L, EvenCircleSobolev.toRealContinuousMap_mul])
  have hRHS : L (∑ i ∈ Finset.range (m + 1),
        (((m - i).factorial : ℝ)⁻¹ • iteratedDeriv (m - i) u 0) *
          ((i.factorial : ℝ)⁻¹ • iteratedDeriv i v 0)) =
      ∑ i ∈ Finset.range (m + 1),
        (((m - i).factorial : ℝ)⁻¹ • iteratedDeriv (m - i) (fun a ↦ L (u a)) 0) *
          ((i.factorial : ℝ)⁻¹ • iteratedDeriv i (fun a ↦ L (v a)) 0) := by
    simp only [map_sum, L, EvenCircleSobolev.toRealContinuousMap_mul, map_smul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Bifurcation.iteratedDeriv_comp_continuousLinearMap _
        (hu.of_le (by exact_mod_cast Nat.sub_le m i)),
      Bifurcation.iteratedDeriv_comp_continuousLinearMap _ (hv.of_le (by exact_mod_cast him))]
  rw [hLHS, hRHS]
  exact Bifurcation.iteratedDeriv_mul_zero hLu hLv

/-- Pointwise classical fourth-order traveling-wave ODE equivalence for
`u : EvenCircleSobolev 6`. -/
theorem classicalODE_iff_kawaharaOp (K : ℕ) (c : ℝ) (u : EvenCircleSobolev 6) :
    kawaharaOp K (c, EvenCircleSobolev.inclusion (by norm_num) u) = 0 ↔
      ∀ x : ℝ,
        c * EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) u x +
          iteratedDeriv 2
            (fun y : ℝ ↦ EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) u y) x +
          betaParam K * iteratedDeriv 4
            (fun y : ℝ ↦ EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) u y) x +
          (EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) u x) ^ 2 = 0 := by
  let w : EvenCircleSobolev 2 :=
    c • EvenCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 6) u +
      EvenCircleSobolev.secondDeriv (2 * π) (by norm_num) u +
      betaParam K • EvenCircleSobolev.fourthDeriv (2 * π) (by norm_num) u +
      EvenCircleSobolev.inclusion (by norm_num) (u * u)
  have hw_inc : EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) w =
      kawaharaOp K (c, EvenCircleSobolev.inclusion (by norm_num) u) := by
    refine EvenCircleSobolev.ext_realCoeff fun n ↦ ?_
    have hmul : (EvenCircleSobolev.inclusion (by norm_num : (4 : ℝ) ≤ 6) u *
        EvenCircleSobolev.inclusion (by norm_num : (4 : ℝ) ≤ 6) u).realCoeff n =
        (u * u).realCoeff n := by
      rw [EvenCircleSobolev.realCoeff_mul, EvenCircleSobolev.realCoeff_mul]; simp
    simp only [w, kawaharaOp_apply, kawaharaLin_apply, EvenCircleSobolev.realCoeff_inclusion,
      EvenCircleSobolev.realCoeff_add, EvenCircleSobolev.realCoeff_smul,
      EvenCircleSobolev.realCoeff_secondDeriv, EvenCircleSobolev.realCoeff_fourthDeriv, hmul]
    ring
  rw [← hw_inc, ← map_zero (EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)),
    (EvenCircleSobolev.inclusion_injective _).eq_iff]
  have hmap : w = 0 ↔ ∀ x : ℝ,
      EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) w x = 0 := by
    refine ⟨fun h x ↦ by simp [h], fun h ↦ ?_⟩
    refine EvenCircleSobolev.toRealContinuousMap_injective (2 * π) (by norm_num) (ContinuousMap.ext
      fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    simpa using h x
  rw [hmap]
  refine forall_congr' fun x ↦ ?_
  have hd2 := EvenCircleSobolev.iteratedDeriv_two_toRealContinuousMap (2 * π) (s := 2) (t := 6)
    (by norm_num) (by norm_num) u x
  have hd4 := EvenCircleSobolev.iteratedDeriv_four_toRealContinuousMap (2 * π) (s := 2) (t := 6)
    (by norm_num) (by norm_num) u x
  simp only [w, map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
    EvenCircleSobolev.toRealContinuousMap_inclusion, EvenCircleSobolev.toRealContinuousMap_mul,
    ContinuousMap.mul_apply, ← hd2, ← hd4]
  constructor <;> intro h <;> linarith

private lemma iteratedDeriv_comp_affine (f : ℝ → ℝ) (m : ℕ) (κ b x : ℝ) :
    iteratedDeriv m (fun y : ℝ ↦ f (κ * (y - b))) x = κ ^ m * iteratedDeriv m f (κ * (x - b)) := by
  have h1 := congrFun (iteratedDeriv_comp_sub_const m (fun z : ℝ ↦ f (κ * z)) b) x
  have h2 := congrFun (TauCeti.iteratedDeriv_comp_mul_left m κ f) (x - b)
  simpa [smul_eq_mul] using h1.trans h2

/-- Traveling-wave rescaling to the fifth-order Kawahara PDE: if `u : EvenCircleSobolev 6` solves
`kawaharaOp K (c_tilde / (α * κ ^ 2), inclusion _ u) = 0` with `κ ^ 2 * β / α = betaParam K`, then
`W(x, t) = (α * κ ^ 2 / σ) * U(κ * (x - c_tilde * t))` is `(2 * π / κ)`-periodic in `x`, even at
`t = 0`, and solves `W_t = α W_{xxx} + β W_{5x} + σ (W^2)_x` classically everywhere. -/
theorem travelingWave_solves_kawaharaPDE {K : ℕ} {α β σ κ c_tilde : ℝ}
    (hα : α ≠ 0) (hσ : σ ≠ 0) (hκ : κ ≠ 0)
    (hβ : κ ^ 2 * β / α = betaParam K)
    {u : EvenCircleSobolev 6}
    (hu : kawaharaOp K (c_tilde / (α * κ ^ 2), EvenCircleSobolev.inclusion (by norm_num) u) = 0) :
    let U : ℝ → ℝ := fun x ↦ EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) u x
    let W : ℝ → ℝ → ℝ := fun x t ↦ (α * κ ^ 2 / σ) * U (κ * (x - c_tilde * t))
    (∀ x t : ℝ, W (x + 2 * π / κ) t = W x t) ∧
    (∀ x : ℝ, W (-x) 0 = W x 0) ∧
    ∀ x t : ℝ,
      deriv (fun s ↦ W x s) t =
        α * iteratedDeriv 3 (fun y ↦ W y t) x +
          β * iteratedDeriv 5 (fun y ↦ W y t) x +
          σ * deriv (fun y ↦ W y t ^ 2) x := by
  intro U W
  have hode := (classicalODE_iff_kawaharaOp K (c_tilde / (α * κ ^ 2)) u).mp hu
  have hU_cd : ContDiff ℝ 5 U :=
    EvenCircleSobolev.contDiff_toRealContinuousMap (2 * π) (k := 5) (by norm_num) u
  have hU0_diff : Differentiable ℝ U := hU_cd.differentiable (by norm_num)
  have hU2_diff : Differentiable ℝ (iteratedDeriv 2 U) :=
    hU_cd.differentiable_iteratedDeriv 2 (by norm_num)
  have hU4_diff : Differentiable ℝ (iteratedDeriv 4 U) :=
    hU_cd.differentiable_iteratedDeriv 4 (by norm_num)
  have hODE_deriv : ∀ θ : ℝ,
      (c_tilde / (α * κ ^ 2)) * deriv U θ + iteratedDeriv 3 U θ +
        betaParam K * iteratedDeriv 5 U θ + 2 * U θ * deriv U θ = 0 := by
    intro θ
    let F : ℝ → ℝ := fun y ↦ (c_tilde / (α * κ ^ 2)) * U y + iteratedDeriv 2 U y +
      betaParam K * iteratedDeriv 4 U y + U y ^ 2
    have hdF : HasDerivAt F ((c_tilde / (α * κ ^ 2)) * deriv U θ + deriv (iteratedDeriv 2 U) θ +
        betaParam K * deriv (iteratedDeriv 4 U) θ + (2 * U θ ^ 1 * deriv U θ)) θ :=
      ((((hU0_diff θ).hasDerivAt.const_mul _).add (hU2_diff θ).hasDerivAt).add
        ((hU4_diff θ).hasDerivAt.const_mul _)).add (HasDerivAt.pow ((hU0_diff θ).hasDerivAt) 2)
    have hval := hdF.deriv
    have hF0 : F = fun _ ↦ (0 : ℝ) := funext hode
    rw [hF0, deriv_const, ← iteratedDeriv_succ, ← iteratedDeriv_succ, pow_one] at hval
    linarith
  refine ⟨fun x t ↦ ?_, fun x ↦ ?_, fun x t ↦ ?_⟩
  · have harg : κ * (x + 2 * π / κ - c_tilde * t) = κ * (x - c_tilde * t) + 2 * π := by
      field_simp [hκ]; ring
    simp only [W, U, harg, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  · simp only [W, U, mul_zero, sub_zero, mul_neg, AddCircle.coe_neg,
      EvenCircleSobolev.toRealContinuousMap_neg]
  · set θ := κ * (x - c_tilde * t)
    set A := α * κ ^ 2 / σ
    have hWt : deriv (fun s ↦ W x s) t = A * (-κ * c_tilde * deriv U θ) := by
      have harg : HasDerivAt (fun s : ℝ ↦ κ * (x - c_tilde * s)) (-κ * c_tilde) t := by
        simpa [mul_neg] using
          ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul c_tilde)).const_mul κ
      have hd := (((hU0_diff θ).hasDerivAt.comp t harg).const_mul A).deriv
      dsimp only [Function.comp_def] at hd
      rw [show (fun s ↦ W x s) = fun s ↦ A * U (κ * (x - c_tilde * s)) from rfl, hd]
      ring
    have hW3 : iteratedDeriv 3 (fun y ↦ W y t) x = A * (κ ^ 3 * iteratedDeriv 3 U θ) :=
      (iteratedDeriv_const_mul_field (n := 3) A
        (fun y : ℝ ↦ U (κ * (y - c_tilde * t)))).trans
        (congrArg (A * ·) (iteratedDeriv_comp_affine U 3 κ (c_tilde * t) x))
    have hW5 : iteratedDeriv 5 (fun y ↦ W y t) x = A * (κ ^ 5 * iteratedDeriv 5 U θ) :=
      (iteratedDeriv_const_mul_field (n := 5) A
        (fun y : ℝ ↦ U (κ * (y - c_tilde * t)))).trans
        (congrArg (A * ·) (iteratedDeriv_comp_affine U 5 κ (c_tilde * t) x))
    have hWsq : deriv (fun y ↦ W y t ^ 2) x = A ^ 2 * κ * (2 * U θ * deriv U θ) := by
      have harg : HasDerivAt (fun y ↦ κ * (y - c_tilde * t)) κ x := by
        simpa using ((hasDerivAt_id x).sub_const _).const_mul κ
      have hsq := (HasDerivAt.fun_pow (((hU0_diff θ).hasDerivAt.comp x harg).const_mul A) 2).deriv
      dsimp only [Function.comp_def] at hsq
      simp only [W, A, θ] at hsq ⊢
      rw [hsq]; norm_num; ring
    rw [hWt, hW3, hW5, hWsq]
    have hβ_eq : β * κ ^ 2 = α * betaParam K := by rw [← hβ]; field_simp [hα]
    have hA_eq : σ * A = α * κ ^ 2 := by simp [A]; field_simp [hσ]
    have hLHS : A * (-κ * c_tilde * deriv U θ) =
        α * A * κ ^ 3 * (-(c_tilde / (α * κ ^ 2)) * deriv U θ) := by field_simp [hα, hκ]
    have hRHS : α * (A * (κ ^ 3 * iteratedDeriv 3 U θ)) +
        β * (A * (κ ^ 5 * iteratedDeriv 5 U θ)) +
        σ * (A ^ 2 * κ * (2 * U θ * deriv U θ)) =
        α * A * κ ^ 3 * (iteratedDeriv 3 U θ + betaParam K * iteratedDeriv 5 U θ +
          2 * U θ * deriv U θ) := by
      calc α * (A * (κ ^ 3 * iteratedDeriv 3 U θ)) +
            β * (A * (κ ^ 5 * iteratedDeriv 5 U θ)) +
            σ * (A ^ 2 * κ * (2 * U θ * deriv U θ))
          = α * A * κ ^ 3 * iteratedDeriv 3 U θ +
              (β * κ ^ 2) * A * κ ^ 3 * iteratedDeriv 5 U θ +
              (σ * A) * A * κ * (2 * U θ * deriv U θ) := by ring
        _ = α * A * κ ^ 3 * (iteratedDeriv 3 U θ + betaParam K * iteratedDeriv 5 U θ +
              2 * U θ * deriv U θ) := by rw [hβ_eq, hA_eq]; ring
    rw [hLHS, hRHS]
    congr 1
    linarith [hODE_deriv θ]

end CosineCalculusAndBridges

end Papers.arxiv_2411_13508

end
