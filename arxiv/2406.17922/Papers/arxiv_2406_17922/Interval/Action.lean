/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Losev, Dmitrii Sheptunov, Xin Geng,
   "On induced L-infinity action of diffeomorphisms on Cochains", arXiv:2406.17922,
   https://arxiv.org/abs/2406.17922, DOI: https://doi.org/10.1016/j.geomphys.2025.105723.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.DifferentialGraded.LInfinityModule.Transfer
public import Papers.arxiv_2406_17922.Interval.Partition

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Induced $L_\infty$-Action Components and Quadratic Witnesses on `[0, 1]`

Formalization of the explicit matrix elements, induced $L_\infty$-module structure, and quadratic
BV witnesses of Section 3 (`Interval`, Eqs. (43)–(51)) of Andrey Losev, Dmitrii Sheptunov, and
Xin Geng, *On induced L-infinity action of diffeomorphisms on Cochains* (`arXiv:2406.17922`).

In the source paper, `v_c = ∑_k c^k v_k = ν_c(t) d/dt` carries Grassmann-odd coordinates
`c^k ∈ L[1]`, so `ν_c(t_i)^2 = 0` identically. Accordingly, evaluating `⟨α^i, L_V h L_V β_j⟩` on a
single commuting scalar vector field `V` retains the symmetric `V(t_i)^2 ϑ'_j(t_i)` term
(`pairAlpha_lieDeriv_homotopy_lieDeriv_beta`, `inducedActionMatter_eq`), whereas passing to the
antisymmetrized `2`-ary transferred bracket (`transferredBracket2_beta_coeff`) cancels this
symmetric term identically and recovers Eqs. (50)–(51) verbatim.

## Main declarations

* `Papers.arxiv_2406_17922.Interval.IntervalPartition.betaMatrix`,
  `Papers.arxiv_2406_17922.Interval.IntervalPartition.betaCoeffExt`: derivative matrix `β_j^i`
  (Eq. (44)) and extended boundary convention `β_{-1}^i = β_n^i = 0`.
* `Papers.arxiv_2406_17922.Interval.IntervalPartition.pairBeta_d_alpha`: Eq. (47).
* `Papers.arxiv_2406_17922.Interval.IntervalPartition.pairAlpha_lieDeriv_alpha`,
  `Papers.arxiv_2406_17922.Interval.IntervalPartition.pairAlpha_lieDeriv_alpha_eq_betaCoeffExt`:
  Eq. (48).
* `Papers.arxiv_2406_17922.Interval.IntervalPartition.pairBeta_lieDeriv_beta`: Eq. (49).
* `Papers.arxiv_2406_17922.Interval.IntervalPartition.homotopy_lieDeriv_beta`,
  `Papers.arxiv_2406_17922.Interval.IntervalPartition.pairAlpha_lieDeriv_homotopy_lieDeriv_beta`,
  `Papers.arxiv_2406_17922.Interval.IntervalPartition.transferredBracket2_beta_coeff`:
  single-field evaluation and antisymmetrized `2`-ary bracket recovering Eq. (50) verbatim.
* `Papers.arxiv_2406_17922.Interval.IntervalPartition.inducedActionMatter`,
  `Papers.arxiv_2406_17922.Interval.IntervalPartition.inducedActionMatter_eq`: single-field
  quadratic BV pairing (Eqs. (43) and (51)).
* `Papers.arxiv_2406_17922.Interval.intervalFormsGrading`,
  `Papers.arxiv_2406_17922.Interval.cochainsGrading`,
  `Papers.arxiv_2406_17922.Interval.IntervalPartition.transferredBrackets`,
  `Papers.arxiv_2406_17922.Interval.IntervalPartition.isLInfinityModule_transferredBrackets`,
  `Papers.arxiv_2406_17922.Interval.IntervalPartition.transferredBrackets_eq_zero_of_two_le`:
  explicit `DifferentialGraded.IsLInfinityModule` homotopy transfer on cochains and vanishing of
  all brackets with `p + 1 ≥ 3` inputs (Eq. (43)).
* `Papers.arxiv_2406_17922.Interval.lagrange2_quadratic_nonvanishing_witness`,
  `Papers.arxiv_2406_17922.Interval.lagrange2_singleField_quadratic_witness`,
  `Papers.arxiv_2406_17922.Interval.lagrange2_transferredBracket_one_nonvanishing_witness`:
  concrete evaluations on `IntervalPartition.lagrange 2`.

## Source correspondence

Corresponds to Eqs. (43)–(51) in Section 3 (`Interval`) of `arXiv:2406.17922`:
* Eq. (43): `inducedActionMatter`, `isLInfinityModule_transferredBrackets`,
  `transferredBrackets_eq_zero_of_two_le`.
* Eqs. (44)–(46): `betaMatrix`, `betaCoeffExt`, `deriv_alphaFun_at_node`.
* Eq. (47): `pairBeta_d_alpha`.
* Eq. (48): `pairAlpha_lieDeriv_alpha`, `pairAlpha_lieDeriv_alpha_eq_betaCoeffExt`.
* Eq. (49): `pairBeta_lieDeriv_beta`.
* Eq. (50): `homotopy_lieDeriv_beta`, `pairAlpha_lieDeriv_homotopy_lieDeriv_beta`,
  `transferredBracket2_beta_coeff`.
* Eq. (51): `inducedActionMatter_eq`, `transferredBracket2_beta_coeff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped DirectSum

noncomputable section

namespace Papers.arxiv_2406_17922.Interval

namespace IntervalPartition

/-! ### 1. Explicit induced action components (Eqs. (44)–(51)) -/

/-- Derivative matrix `β_j^i = ∑_{k=j+1}^n α'_k(t_i) = ϑ_j(t_i)` of Eq. (44). -/
def betaMatrix {n : ℕ} (P : IntervalPartition n) (j : Fin n) (i : Fin (n + 1)) : ℝ :=
  P.theta j (P.t i)

theorem betaMatrix_eq_sum {n : ℕ} (P : IntervalPartition n) (j : Fin n) (i : Fin (n + 1)) :
    P.betaMatrix j i = ∑ k ∈ Finset.Ici j, deriv (P.α k) (P.t i) :=
  P.theta_eq_sum_deriv j (P.t i)

/-- Extended matrix `β_r^i` (`r : ℤ`) encoding the boundary conventions `β_{-1}^i = 0` and
`β_n^i = 0`. -/
def betaCoeffExt {n : ℕ} (P : IntervalPartition n) (r : ℤ) (i : Fin (n + 1)) : ℝ :=
  ∑ k : Fin n, if r = (k : ℤ) then P.betaMatrix k i else 0

@[simp] theorem betaCoeffExt_coe {n : ℕ} (P : IntervalPartition n) (k : Fin n)
    (i : Fin (n + 1)) : P.betaCoeffExt (k : ℤ) i = P.betaMatrix k i := by
  rw [betaCoeffExt, Finset.sum_eq_single k]
  · simp
  · intro m _ hm; exact ite_eq_right (mt (fun h ↦ Fin.ext (Int.ofNat.inj h).symm) hm)
  · intro hk; exact absurd (Finset.mem_univ k) hk

@[simp] theorem betaCoeffExt_neg_one {n : ℕ} (P : IntervalPartition n) (i : Fin (n + 1)) :
    P.betaCoeffExt (-1) i = 0 := by
  unfold betaCoeffExt
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk : (-1 : ℤ) ≠ (k : ℤ) := by omega
  exact ite_eq_right hk

@[simp] theorem betaCoeffExt_nat_n {n : ℕ} (P : IntervalPartition n) (i : Fin (n + 1)) :
    P.betaCoeffExt (n : ℤ) i = 0 := by
  unfold betaCoeffExt
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk : (n : ℤ) ≠ (k : ℤ) := by omega
  exact ite_eq_right hk

/-- Nodal derivative identity `α'_j(t_i) = β_{j-1}^i - β_j^i` for all `0 ≤ i, j ≤ n`. -/
theorem deriv_alphaFun_at_node {n : ℕ} (P : IntervalPartition n) (j i : Fin (n + 1)) :
    deriv (P.alphaFun j) (P.t i) = P.betaCoeffExt ((j : ℤ) - 1) i - P.betaCoeffExt j i := by
  cases j using Fin.cases with
  | zero =>
    rw [alphaFun_zero, Fin.val_zero, Nat.cast_zero, zero_sub, betaCoeffExt_neg_one, zero_sub]
    have hd : deriv P.alpha0Fun (P.t i) = -∑ k : Fin n, deriv (P.α k) (P.t i) :=
      ((hasDerivAt_const (P.t i) (1 : ℝ)).sub (HasDerivAt.fun_sum fun k _ ↦
        ((P.α_contDiff k).differentiable (by simp) (P.t i)).hasDerivAt)).deriv.trans (by simp)
    rw [hd]; congr 1
    rw [show (0 : ℤ) = ((⟨0, P.one_le⟩ : Fin n) : ℕ) from rfl, betaCoeffExt_coe, betaMatrix_eq_sum]
    refine Finset.sum_congr (by ext k; simp [Fin.le_def]) fun _ _ ↦ rfl
  | succ k =>
    rw [alphaFun_succ, show ((k.succ : ℕ) : ℤ) - 1 = (k : ℤ) by simp, betaCoeffExt_coe,
      betaMatrix_eq_sum]
    by_cases hk1 : k.val + 1 < n
    · rw [show ((k.succ : ℕ) : ℤ) = ((⟨k.val + 1, hk1⟩ : Fin n) : ℤ) by simp,
        betaCoeffExt_coe, betaMatrix_eq_sum]
      have hsub : Finset.Ici (⟨k.val + 1, hk1⟩ : Fin n) ⊆ Finset.Ici k := fun m hm ↦
        Finset.mem_Ici.mpr (le_trans (Fin.le_def.mpr (Nat.le_succ _)) (Finset.mem_Ici.mp hm))
      have hsdiff : Finset.Ici k \ Finset.Ici (⟨k.val + 1, hk1⟩ : Fin n) = {k} := by
        ext m; simp only [Finset.mem_sdiff, Finset.mem_Ici, Finset.mem_singleton, Fin.le_def,
          Fin.ext_iff]; omega
      rw [← Finset.sum_sdiff hsub, hsdiff, Finset.sum_singleton]; ring
    · have hk2 := k.isLt
      rw [show (k.succ : ℕ) = n by simp; omega, betaCoeffExt_nat_n, sub_zero]
      have hsing : Finset.Ici k = {k} := by
        ext m; simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
      rw [hsing, Finset.sum_singleton]

/-- Eq. (47): `⟨β^j, d α_i⟩ = δ_i^{j+1} - δ_i^j`. -/
theorem pairBeta_d_alpha {n : ℕ} (P : IntervalPartition n) (j : Fin n) (i : Fin (n + 1)) :
    P.pairBeta j (intervalD (P.alpha i, 0)) =
      (if i = j.succ then 1 else 0) - (if i = j.castSucc then 1 else 0) := by
  simp only [intervalD_apply]; rw [P.pairBeta_d0 j (P.alpha i)]
  simp only [toScalar0_alpha, alphaFun_eval, eq_comm (a := i)]

/-- Eq. (48) in derivative form: `⟨α^i, L_V α_j⟩ = ν(t_i) α'_j(t_i)`. -/
theorem pairAlpha_lieDeriv_alpha {n : ℕ} (P : IntervalPartition n) (V : IntervalVectorField)
    (i j : Fin (n + 1)) :
    P.pairAlpha i (lieDeriv V (P.alpha j, 0)) = V.1 (P.t i) * deriv (P.alphaFun j) (P.t i) := by
  simp [pairAlpha_apply]

/-- Eq. (48): `⟨α^i, L_V α_j⟩ = ν(t_i) (β_{j-1}^i - β_j^i)`. -/
theorem pairAlpha_lieDeriv_alpha_eq_betaCoeffExt {n : ℕ} (P : IntervalPartition n)
    (V : IntervalVectorField) (i j : Fin (n + 1)) :
    P.pairAlpha i (lieDeriv V (P.alpha j, 0)) =
      V.1 (P.t i) * (P.betaCoeffExt ((j : ℤ) - 1) i - P.betaCoeffExt j i) := by
  rw [P.pairAlpha_lieDeriv_alpha V i j, P.deriv_alphaFun_at_node j i]

/-- Eq. (49): `⟨β^i, L_V β_j⟩ = ν(t_{i+1}) β_j^{i+1} - ν(t_i) β_j^i`. -/
theorem pairBeta_lieDeriv_beta {n : ℕ} (P : IntervalPartition n) (V : IntervalVectorField)
    (i j : Fin n) :
    P.pairBeta i (lieDeriv V (0, P.beta j)) =
      V.1 (P.t i.succ) * P.betaMatrix j i.succ -
        V.1 (P.t i.castSucc) * P.betaMatrix j i.castSucc := by
  simp only [lieDeriv_apply, pairBeta_apply, toScalar1_lieDeriv1, toScalar1_beta]
  exact intervalIntegral.integral_deriv_eq_sub (a := P.t i.castSucc) (b := P.t i.succ)
    (fun x _ ↦ (V.2.mul (P.contDiff_theta j)).differentiable (by simp) x)
    (((V.2.mul (P.contDiff_theta j)).continuous_deriv (by simp)).intervalIntegrable _ _)

/-- Intermediate step for Eq. (50): `h(L_V β_j) = ν(t) ϑ_j(t) - ∑_m ν(t_m) β_j^m α_m(t)`. -/
theorem homotopy_lieDeriv_beta {n : ℕ} (P : IntervalPartition n) (V : IntervalVectorField)
    (j : Fin n) :
    P.homotopy (lieDeriv V (0, P.beta j)) =
      (ofScalar0 (fun t ↦ V.1 t * P.theta j t) (V.2.mul (P.contDiff_theta j)) -
        ∑ m : Fin (n + 1), (V.1 (P.t m) * P.betaMatrix j m) • P.alpha m, 0) := by
  have hhd := congrArg (fun L ↦ L (ofScalar0 (fun t ↦ V.1 t * P.theta j t)
    (V.2.mul (P.contDiff_theta j)), (0 : IntervalForm1)))
    P.intervalD_comp_homotopy_add_homotopy_comp_intervalD
  simp only [LinearMap.add_apply, LinearMap.comp_apply, intervalD_apply, homotopy_apply,
    LinearMap.sub_apply, LinearMap.id_apply, inclZ_apply, projZ_apply, Prod.mk_add_mk,
    Prod.mk_sub_mk, pairAlpha_apply] at hhd
  have hf : lieDeriv1 V (P.beta j) =
      d0 (ofScalar0 (fun t ↦ V.1 t * P.theta j t) (V.2.mul (P.contDiff_theta j))) := by
    rw [P.beta_eq_ofScalar1, lieDeriv1_ofScalar1, d0_ofScalar0]
  have hfst := congrArg Prod.fst hhd
  simp only [zero_add, toScalar0_ofScalar0] at hfst
  have hbm : ∀ m, V.1 (P.t m) * P.theta j (P.t m) = V.1 (P.t m) * P.betaMatrix j m := fun _ ↦ rfl
  simp_rw [hbm] at hfst
  exact Prod.ext (by simpa [hf] using hfst) rfl

/-- Single-field quadratic pairing for a commuting scalar vector field `V = ν(t) d/dt`:
`⟨α^i, L_V h L_V β_j⟩ = ν(t_i) ν'(t_i) β_j^i + ν(t_i)^2 ϑ'_j(t_i) -`
`ν(t_i) ∑_m ν(t_m) β_j^m (β_{m-1}^i - β_m^i)`.
Evaluated on a single commuting field `V`, this retains the symmetric term `ν(t_i)^2 ϑ'_j(t_i)`;
for Grassmann-odd coordinates `c^a` (antisymmetrized `(V₁, V₂)`), this symmetric term cancels
identically in `transferredBracket2_beta_coeff`, recovering Eq. (50) verbatim. -/
theorem pairAlpha_lieDeriv_homotopy_lieDeriv_beta {n : ℕ} (P : IntervalPartition n)
    (V : IntervalVectorField) (i : Fin (n + 1)) (j : Fin n) :
    P.pairAlpha i (lieDeriv V (P.homotopy (lieDeriv V (0, P.beta j)))) =
      V.1 (P.t i) * deriv V.1 (P.t i) * P.betaMatrix j i +
        (V.1 (P.t i)) ^ 2 * deriv (P.theta j) (P.t i) -
        V.1 (P.t i) * ∑ m : Fin (n + 1), V.1 (P.t m) * P.betaMatrix j m *
          (P.betaCoeffExt ((m : ℤ) - 1) i - P.betaCoeffExt m i) := by
  rw [P.homotopy_lieDeriv_beta V j]
  simp only [lieDeriv_apply, pairAlpha_apply, toScalar0_lieDeriv0, toScalar0_sub, toScalar0_sum,
    toScalar0_smul, toScalar0_ofScalar0, toScalar0_alpha]
  have hprod : HasDerivAt (fun x ↦ V.1 x * P.theta j x)
      (deriv V.1 (P.t i) * P.theta j (P.t i) + V.1 (P.t i) * deriv (P.theta j) (P.t i))
      (P.t i) :=
    (V.2.differentiable (by simp) (P.t i)).hasDerivAt.mul
      ((P.contDiff_theta j).differentiable (by simp) (P.t i)).hasDerivAt
  have hsum : HasDerivAt
      (fun x ↦ ∑ m : Fin (n + 1), V.1 (P.t m) * P.betaMatrix j m * P.alphaFun m x)
      (∑ m : Fin (n + 1), V.1 (P.t m) * P.betaMatrix j m * deriv (P.alphaFun m) (P.t i))
      (P.t i) :=
    HasDerivAt.fun_sum fun m _ ↦ ((hasDerivAt_const (P.t i) _).mul
      ((P.contDiff_alphaFun m).differentiable (by simp) (P.t i)).hasDerivAt).congr_deriv (by simp)
  have hsub : deriv ((fun t ↦ V.1 t * P.theta j t) -
      ∑ m : Fin (n + 1), (V.1 (P.t m) * P.betaMatrix j m) • P.alphaFun m) (P.t i) =
      (deriv V.1 (P.t i) * P.theta j (P.t i) + V.1 (P.t i) * deriv (P.theta j) (P.t i)) -
        ∑ m : Fin (n + 1), V.1 (P.t m) * P.betaMatrix j m * deriv (P.alphaFun m) (P.t i) :=
    ((hprod.sub hsum).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul])).deriv
  rw [hsub]; simp_rw [P.deriv_alphaFun_at_node _ i, betaMatrix]; ring

/-- Standard pairing `⟨(φ^*, ψ^*), (g, ω)⟩ = ∑_i φ^*_i g(t_i) + ∑_i ψ^*_i ∫_{t_i}^{t_{i+1}} ω`
between dual cochains and differential forms. -/
def pairCochains {n : ℕ} (P : IntervalPartition n) (c_star : Cochains n) (ω : IntervalForms) : ℝ :=
  (∑ i : Fin (n + 1), c_star.1 i * P.pairAlpha i ω) + ∑ i : Fin n, c_star.2 i * P.pairBeta i ω

/-- BV-parity signed pairing `(-1)^{|φ_Z^*|} ⟨φ_Z^*, ·⟩`, where degree-`0` antifields `φ^*_i`
carry parity `1` (sign `-1`) and degree-`1` antifields `ψ^*_i` carry parity `0` (sign `+1`),
as in Eqs. (43) and (51). -/
def bvSignedPair {n : ℕ} (P : IntervalPartition n) (c_star : Cochains n) (ω : IntervalForms) : ℝ :=
  -(∑ i : Fin (n + 1), c_star.1 i * P.pairAlpha i ω) + ∑ i : Fin n, c_star.2 i * P.pairBeta i ω

/-- Full matter part of the induced quadratic BV action (Eq. (43)):
`⟨φ_Z^*, d φ_Z⟩ + (-1)^{|φ_Z^*|} ⟨φ_Z^*, L_V φ_Z⟩ + ⟨φ_Z^*, L_V h L_V φ_Z⟩`. -/
def inducedActionMatter {n : ℕ} (P : IntervalPartition n) (V : IntervalVectorField)
    (c_star c : Cochains n) : ℝ :=
  P.pairCochains c_star (intervalD (P.inclZ c)) +
    P.bvSignedPair c_star (lieDeriv V (P.inclZ c)) +
    P.pairCochains c_star (lieDeriv V (P.homotopy (lieDeriv V (P.inclZ c))))

/-- Explicit coordinate formula for `inducedActionMatter` evaluated on a single commuting scalar
vector field `V` (retaining `V(t_i)^2 ϑ'_j(t_i)`). For Grassmann-odd coordinates `c^a`
(`ν_c(t_i)^2 = 0`), antisymmetrization in `(V₁, V₂)` cancels this symmetric term identically
(`transferredBracket2_beta_coeff`), recovering Eqs. (50)–(51) verbatim. -/
theorem inducedActionMatter_eq {n : ℕ} (P : IntervalPartition n) (V : IntervalVectorField)
    (c_star c : Cochains n) :
    P.inducedActionMatter V c_star c =
      (∑ i : Fin n, ∑ j : Fin (n + 1),
        c_star.2 i * ((if j = i.succ then (1 : ℝ) else 0) -
          (if j = i.castSucc then 1 else 0)) * c.1 j) -
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        c_star.1 i * (V.1 (P.t i) * (P.betaCoeffExt ((j : ℤ) - 1) i -
          P.betaCoeffExt j i)) * c.1 j) +
      (∑ i : Fin n, ∑ j : Fin n,
        c_star.2 i * (V.1 (P.t i.succ) * P.betaMatrix j i.succ -
          V.1 (P.t i.castSucc) * P.betaMatrix j i.castSucc) * c.2 j) +
      (∑ i : Fin (n + 1), ∑ j : Fin n,
        c_star.1 i * (V.1 (P.t i) * deriv V.1 (P.t i) * P.betaMatrix j i +
          (V.1 (P.t i)) ^ 2 * deriv (P.theta j) (P.t i) -
          V.1 (P.t i) * ∑ m : Fin (n + 1), V.1 (P.t m) * P.betaMatrix j m *
            (P.betaCoeffExt ((m : ℤ) - 1) i - P.betaCoeffExt m i)) * c.2 j) := by
  have hincl : P.inclZ c =
      (∑ j : Fin (n + 1), c.1 j • (P.alpha j, (0 : IntervalForm1))) +
        ∑ j : Fin n, c.2 j • ((0 : IntervalForm0), P.beta j) := by
    refine Prod.ext ?_ ?_
    · change ∑ i, c.1 i • P.alpha i = (AddMonoidHom.fst IntervalForm0 IntervalForm1)
          (∑ x, c.1 x • (P.alpha x, (0 : IntervalForm1))) +
        (AddMonoidHom.fst IntervalForm0 IntervalForm1)
          (∑ x, c.2 x • ((0 : IntervalForm0), P.beta x))
      simp [map_sum]
    · change ∑ j, c.2 j • P.beta j = (AddMonoidHom.snd IntervalForm0 IntervalForm1)
          (∑ x, c.1 x • (P.alpha x, (0 : IntervalForm1))) +
        (AddMonoidHom.snd IntervalForm0 IntervalForm1)
          (∑ x, c.2 x • ((0 : IntervalForm0), P.beta x))
      simp [map_sum]
  have hd_term : P.pairCochains c_star (intervalD (P.inclZ c)) =
      ∑ i : Fin n, ∑ j : Fin (n + 1), c_star.2 i * ((if j = i.succ then (1 : ℝ) else 0) -
        (if j = i.castSucc then 1 else 0)) * c.1 j := by
    rw [hincl, map_add, show intervalD (∑ j : Fin n, c.2 j • ((0 : IntervalForm0), P.beta j)) = 0
      by simp [intervalD_apply], add_zero]
    simp only [pairCochains]
    have h0 (i : Fin (n + 1)) : P.pairAlpha i (intervalD
        (∑ j : Fin (n + 1), c.1 j • (P.alpha j, (0 : IntervalForm1)))) = 0 := by
      simp [pairAlpha_apply]
    simp_rw [h0, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.map_sum, _root_.map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, P.pairBeta_d_alpha i j]; ring
  have hlin_term : P.bvSignedPair c_star (lieDeriv V (P.inclZ c)) =
      -(∑ i : Fin (n + 1), ∑ j : Fin (n + 1), c_star.1 i * (V.1 (P.t i) *
        (P.betaCoeffExt ((j : ℤ) - 1) i - P.betaCoeffExt j i)) * c.1 j) +
      (∑ i : Fin n, ∑ j : Fin n, c_star.2 i * (V.1 (P.t i.succ) * P.betaMatrix j i.succ -
        V.1 (P.t i.castSucc) * P.betaMatrix j i.castSucc) * c.2 j) := by
    rw [hincl, map_add, _root_.map_sum, _root_.map_sum]
    simp_rw [map_smul, bvSignedPair]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdrop : P.pairAlpha i (∑ x : Fin n, c.2 x • lieDeriv V (0, P.beta x)) = 0 := by
        simp [pairAlpha_apply]
      rw [map_add, hdrop, add_zero, _root_.map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, P.pairAlpha_lieDeriv_alpha_eq_betaCoeffExt V i j]; ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdrop : P.pairBeta i (∑ x : Fin (n + 1), c.1 x • lieDeriv V (P.alpha x, 0)) = 0 := by
        simp [pairBeta_apply]
      rw [map_add, hdrop, zero_add, _root_.map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, P.pairBeta_lieDeriv_beta V i j]; ring
  have hquad_term : P.pairCochains c_star (lieDeriv V (P.homotopy (lieDeriv V (P.inclZ c)))) =
      ∑ i : Fin (n + 1), ∑ j : Fin n, c_star.1 i * (V.1 (P.t i) * deriv V.1 (P.t i) *
        P.betaMatrix j i + (V.1 (P.t i)) ^ 2 * deriv (P.theta j) (P.t i) - V.1 (P.t i) *
        ∑ m : Fin (n + 1), V.1 (P.t m) * P.betaMatrix j m *
          (P.betaCoeffExt ((m : ℤ) - 1) i - P.betaCoeffExt m i)) * c.2 j := by
    rw [hincl, map_add, map_add, map_add, show lieDeriv V (P.homotopy (lieDeriv V
      (∑ j : Fin (n + 1), c.1 j • (P.alpha j, (0 : IntervalForm1))))) = 0 by ext t v <;> simp,
      zero_add]
    simp only [pairCochains]
    have hdrop (i : Fin n) : P.pairBeta i (lieDeriv V (P.homotopy (lieDeriv V
        (∑ j : Fin n, c.2 j • ((0 : IntervalForm0), P.beta j))))) = 0 := by simp [pairBeta_apply]
    simp_rw [hdrop, mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [_root_.map_sum, map_smul]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, P.pairAlpha_lieDeriv_homotopy_lieDeriv_beta V i j]; ring
  rw [inducedActionMatter, hd_term, hlin_term, hquad_term]; ring

end IntervalPartition

/-! ### 2. Concrete computations and single-field quadratic witnesses on `lagrange 2` -/

private lemma lagrange2_alpha_zero (x : ℝ) :
    (IntervalPartition.lagrange 2 (by decide)).α 0 x = -4 * x ^ 2 + 4 * x := by
  have heq : (Finset.univ : Finset (Fin 3)).erase (Fin.succ 0) = {0, 2} := by decide
  rw [IntervalPartition.lagrange_α, Lagrange.basis, heq, Finset.prod_insert (by decide),
    Finset.prod_singleton]
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Fin.val_succ, Fin.val_zero, Nat.cast_zero, zero_div, Nat.cast_ofNat]
  norm_num; ring

private lemma lagrange2_alpha_one (x : ℝ) :
    (IntervalPartition.lagrange 2 (by decide)).α 1 x = 2 * x ^ 2 - x := by
  have heq : (Finset.univ : Finset (Fin 3)).erase (Fin.succ 1) = {0, 1} := by decide
  rw [IntervalPartition.lagrange_α, Lagrange.basis, heq, Finset.prod_insert (by decide),
    Finset.prod_singleton]
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Fin.val_succ, Fin.val_zero, Nat.cast_zero, zero_div, Nat.cast_ofNat]
  norm_num; ring

private lemma lagrange2_theta_zero (x : ℝ) :
    (IntervalPartition.lagrange 2 (by decide)).theta 0 x = -4 * x + 3 := by
  have hprim : (IntervalPartition.lagrange 2 (by decide)).betaPrimitive 0 =
      fun y ↦ -2 * y ^ 2 + 3 * y := by
    ext y; have hici : Finset.Ici (0 : Fin 2) = {0, 1} := by decide
    rw [IntervalPartition.betaPrimitive_def, hici, Finset.sum_insert (by decide),
      Finset.sum_singleton, lagrange2_alpha_zero, lagrange2_alpha_one]; ring
  rw [IntervalPartition.theta_def, hprim]
  exact (((hasDerivAt_pow 2 x).const_mul (-2 : ℝ)).add
    ((hasDerivAt_id x).const_mul (3 : ℝ))).congr_deriv (by simp; ring) |>.deriv

private lemma lagrange2_theta_one (x : ℝ) :
    (IntervalPartition.lagrange 2 (by decide)).theta 1 x = 4 * x - 1 := by
  have hprim : (IntervalPartition.lagrange 2 (by decide)).betaPrimitive 1 =
      fun y ↦ 2 * y ^ 2 - y := by
    ext y; have hici : Finset.Ici (1 : Fin 2) = {1} := by decide
    rw [IntervalPartition.betaPrimitive_def, hici, Finset.sum_singleton, lagrange2_alpha_one]
  rw [IntervalPartition.theta_def, hprim]
  exact (((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).sub (hasDerivAt_id x)).congr_deriv
    (by simp; ring) |>.deriv

private lemma lagrange2_deriv_theta_zero (x : ℝ) :
    deriv ((IntervalPartition.lagrange 2 (by decide)).theta 0) x = -4 := by
  rw [show (IntervalPartition.lagrange 2 (by decide)).theta 0 = fun y ↦ -4 * y + 3 from
    funext lagrange2_theta_zero]
  exact (((hasDerivAt_id x).const_mul (-4 : ℝ)).add (hasDerivAt_const x (3 : ℝ))).congr_deriv
    (by simp) |>.deriv

private lemma lagrange2_beta0 (hn : 1 ≤ 2) :
    let P := IntervalPartition.lagrange 2 hn
    P.t 0 = 0 ∧ P.t 1 = 1 / 2 ∧ P.t 2 = 1 ∧
      P.betaMatrix 0 0 = 3 ∧ P.betaMatrix 0 1 = 1 ∧ P.betaMatrix 0 2 = -1 ∧
      P.betaMatrix 1 0 = -1 ∧ P.betaMatrix 1 1 = 1 := by
  intro P
  have ht0 : P.t 0 = 0 := by simp [P]
  have ht1 : P.t 1 = 1 / 2 := by simp [P]
  have ht2 : P.t 2 = 1 := by simp [P]
  refine ⟨ht0, ht1, ht2, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [IntervalPartition.betaMatrix]; rw [ht0, lagrange2_theta_zero]; norm_num
  · dsimp only [IntervalPartition.betaMatrix]; rw [ht1, lagrange2_theta_zero]; norm_num
  · dsimp only [IntervalPartition.betaMatrix]; rw [ht2, lagrange2_theta_zero]; norm_num
  · dsimp only [IntervalPartition.betaMatrix]; rw [ht0, lagrange2_theta_one]; norm_num
  · dsimp only [IntervalPartition.betaMatrix]; rw [ht1, lagrange2_theta_one]; norm_num

/-- Concrete non-vanishing witness on `IntervalPartition.lagrange 2` with `V = basisVF 2`:
`⟨α^1, L_{v₂} h L_{v₂} β_0⟩ = 1 / 4 ≠ 0` and the full induced action pairing is nonzero. -/
theorem lagrange2_quadratic_nonvanishing_witness :
    let P := IntervalPartition.lagrange 2 (by decide)
    let V := basisVF 2
    P.pairAlpha 1 (lieDeriv V (P.homotopy (lieDeriv V (0, P.beta 0)))) = 1 / 4 ∧
      P.inducedActionMatter V (fun i ↦ if i = 1 then 1 else 0, 0)
        (0, fun j ↦ if j = 0 then 1 else 0) = 1 / 4 := by
  intro P V
  obtain ⟨ht0, ht1, ht2, _, hb01, hb02, _, hb11⟩ := lagrange2_beta0 (by decide)
  have hV : V.1 = fun t ↦ t ^ 2 := funext (basisVF_apply 2)
  have h1 : P.pairAlpha 1 (lieDeriv V (P.homotopy (lieDeriv V (0, P.beta 0)))) = 1 / 4 := by
    rw [P.pairAlpha_lieDeriv_homotopy_lieDeriv_beta V 1 0]
    have hdV : deriv V.1 (1 / 2) = 1 := by simp [hV]
    have hsum_m : (∑ m : Fin 3, V.1 (P.t m) * P.betaMatrix 0 m *
        (P.betaCoeffExt ((m : ℤ) - 1) 1 - P.betaCoeffExt m 1)) = -1 := by
      rw [Fin.sum_univ_three]
      have hm0 : P.betaCoeffExt ((0 : Fin 3).val - 1 : ℤ) 1 = 0 := P.betaCoeffExt_neg_one 1
      have hm1a : P.betaCoeffExt ((1 : Fin 3).val - 1 : ℤ) 1 = P.betaMatrix 0 1 := by
        simpa using P.betaCoeffExt_coe (0 : Fin 2) 1
      have hm1b : P.betaCoeffExt ((1 : Fin 3).val : ℤ) 1 = P.betaMatrix 1 1 := by
        simpa using P.betaCoeffExt_coe (1 : Fin 2) 1
      have hm2a : P.betaCoeffExt ((2 : Fin 3).val - 1 : ℤ) 1 = P.betaMatrix 1 1 := by
        simpa using P.betaCoeffExt_coe (1 : Fin 2) 1
      have hm2b : P.betaCoeffExt ((2 : Fin 3).val : ℤ) 1 = 0 := P.betaCoeffExt_nat_n 1
      rw [hm0, hm1a, hm1b, hm2a, hm2b, hb01, hb02, hb11]
      simp only [V, basisVF_apply]; rw [ht0, ht1, ht2]; norm_num
    rw [hsum_m, ht1]; simp only [V, basisVF_apply]
    rw [hdV, hb01, lagrange2_deriv_theta_zero]; norm_num
  refine ⟨h1, ?_⟩
  rw [P.inducedActionMatter_eq]
  simp only [Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, sub_zero, zero_add]
  rw [Finset.sum_eq_single (1 : Fin 3)]
  · rw [Finset.sum_eq_single (0 : Fin 2)]
    · simp only [↓reduceIte, one_mul, mul_one]
      rw [← P.pairAlpha_lieDeriv_homotopy_lieDeriv_beta V 1 0]; exact h1
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ 0) h
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ 1) h

/-- Concrete single-field evaluation on `IntervalPartition.lagrange 2` with the commuting vector
field `V = basisVF 0` (`ν = 1`, `ν' = 0`): the symmetric term `(ν^0)^2 ϑ'_0(t_0) = -4` cancels the
remaining sum `4`, giving `⟨α^0, L_{v₀} h L_{v₀} β_0⟩ = 0` (whereas for Grassmann-odd coordinates
`c^a`, the symmetric term vanishes upon antisymmetrization in `transferredBracket2_beta_coeff`). -/
theorem lagrange2_singleField_quadratic_witness :
    let P := IntervalPartition.lagrange 2 (by decide)
    let V := basisVF 0
    P.pairAlpha 0 (lieDeriv V (P.homotopy (lieDeriv V (0, P.beta 0)))) = 0 ∧
      V.1 (P.t 0) * deriv V.1 (P.t 0) * P.betaMatrix 0 0 -
        V.1 (P.t 0) * ∑ m : Fin 3, V.1 (P.t m) * P.betaMatrix 0 m *
          (P.betaCoeffExt ((m : ℤ) - 1) 0 - P.betaCoeffExt m 0) = 4 := by
  intro P V
  obtain ⟨ht0, _, _, hb00, hb01, hb02, hb10, _⟩ := lagrange2_beta0 (by decide)
  have hV : V.1 = fun t ↦ t ^ 0 := funext (basisVF_apply 0)
  have hsum_m : (∑ m : Fin 3, V.1 (P.t m) * P.betaMatrix 0 m *
      (P.betaCoeffExt ((m : ℤ) - 1) 0 - P.betaCoeffExt m 0)) = -4 := by
    rw [Fin.sum_univ_three]
    have hm0a : P.betaCoeffExt ((0 : Fin 3).val - 1 : ℤ) 0 = 0 := P.betaCoeffExt_neg_one 0
    have hm0b : P.betaCoeffExt ((0 : Fin 3).val : ℤ) 0 = P.betaMatrix 0 0 := by
      simpa using P.betaCoeffExt_coe (0 : Fin 2) 0
    have hm1a : P.betaCoeffExt ((1 : Fin 3).val - 1 : ℤ) 0 = P.betaMatrix 0 0 := by
      simpa using P.betaCoeffExt_coe (0 : Fin 2) 0
    have hm1b : P.betaCoeffExt ((1 : Fin 3).val : ℤ) 0 = P.betaMatrix 1 0 := by
      simpa using P.betaCoeffExt_coe (1 : Fin 2) 0
    have hm2a : P.betaCoeffExt ((2 : Fin 3).val - 1 : ℤ) 0 = P.betaMatrix 1 0 := by
      simpa using P.betaCoeffExt_coe (1 : Fin 2) 0
    have hm2b : P.betaCoeffExt ((2 : Fin 3).val : ℤ) 0 = 0 := P.betaCoeffExt_nat_n 0
    rw [hm0a, hm0b, hm1a, hm1b, hm2a, hm2b, hb00, hb01, hb02, hb10]
    simp only [V, basisVF_apply]; norm_num
  have hdV : deriv V.1 (P.t 0) = 0 := by simp [hV]
  refine ⟨?_, ?_⟩
  · rw [P.pairAlpha_lieDeriv_homotopy_lieDeriv_beta V 0 0, hsum_m, hdV, ht0,
      lagrange2_deriv_theta_zero]
    simp only [V, basisVF_apply]; norm_num
  · rw [hsum_m, hdV]; simp only [V, basisVF_apply]; norm_num

/-! ### 3. Induced `DifferentialGraded.IsLInfinityModule` structure and higher-bracket vanishing -/

/-- Internal `ℤ`-grading on `IntervalForms`, placing `0`-forms in degree `0` and `1`-forms in
degree `1`. -/
def intervalFormsGrading (q : ℤ) : Submodule ℝ IntervalForms :=
  if q = 0 then Submodule.prod ⊤ ⊥
  else if q = 1 then Submodule.prod ⊥ ⊤
  else ⊥

/-- Internal `ℤ`-grading on `Cochains n`, placing `0`-cochains in degree `0` and `1`-cochains in
degree `1`. -/
def cochainsGrading (n : ℕ) (q : ℤ) : Submodule ℝ (Cochains n) :=
  if q = 0 then Submodule.prod ⊤ ⊥
  else if q = 1 then Submodule.prod ⊥ ⊤
  else ⊥

/-- Additive decomposition homomorphism for `cochainsGrading n`. -/
def cochainsDecomposeAddHom (n : ℕ) :
    Cochains n →+ ⨁ q : ℤ, cochainsGrading n q where
  toFun c :=
    DirectSum.of (fun q ↦ cochainsGrading n q) 0
        ⟨(c.1, 0), by simp [cochainsGrading]⟩ +
      DirectSum.of (fun q ↦ cochainsGrading n q) 1
        ⟨(0, c.2), by simp [cochainsGrading]⟩
  map_zero' := by
    have h0 : (⟨((0 : Fin (n + 1) → ℝ), (0 : Fin n → ℝ)), by simp [cochainsGrading]⟩ :
        cochainsGrading n 0) = 0 := rfl
    have h1 : (⟨((0 : Fin (n + 1) → ℝ), (0 : Fin n → ℝ)), by simp [cochainsGrading]⟩ :
        cochainsGrading n 1) = 0 := rfl
    simp only [Prod.fst_zero, Prod.snd_zero]
    rw [h0, h1, map_zero, map_zero, add_zero]
  map_add' c₁ c₂ := by
    have h0 : (⟨(c₁.1 + c₂.1, (0 : Fin n → ℝ)), by simp [cochainsGrading]⟩ :
        cochainsGrading n 0) =
        ⟨(c₁.1, 0), by simp [cochainsGrading]⟩ + ⟨(c₂.1, 0), by simp [cochainsGrading]⟩ := by
      ext <;> simp
    have h1 : (⟨((0 : Fin (n + 1) → ℝ), c₁.2 + c₂.2), by simp [cochainsGrading]⟩ :
        cochainsGrading n 1) =
        ⟨(0, c₁.2), by simp [cochainsGrading]⟩ + ⟨(0, c₂.2), by simp [cochainsGrading]⟩ := by
      ext <;> simp
    simp only [Prod.fst_add, Prod.snd_add]
    rw [h0, h1, map_add, map_add]
    abel

/-- Canonical direct-sum decomposition of `Cochains n` into degrees `0` and `1`. -/
instance instDecompositionCochainsGrading (n : ℕ) :
    DirectSum.Decomposition (cochainsGrading n) :=
  DirectSum.Decomposition.ofAddHom (cochainsGrading n) (cochainsDecomposeAddHom n)
    (AddMonoidHom.ext fun c ↦ by
      simp [cochainsDecomposeAddHom, DirectSum.coeAddMonoidHom_of])
    (DirectSum.addHom_ext fun q x ↦ by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, DirectSum.coeAddMonoidHom_of,
        cochainsDecomposeAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      by_cases h0 : q = 0
      · subst h0
        have hx := x.2
        simp only [cochainsGrading, ↓reduceIte, Submodule.mem_prod, Submodule.mem_top,
          Submodule.mem_bot, true_and] at hx
        have hx0 : (⟨(x.1.1, 0), by simp [cochainsGrading]⟩ : cochainsGrading n 0) = x :=
          Subtype.ext (Prod.ext rfl hx.symm)
        have hx1 : (⟨(0, x.1.2), by simp [cochainsGrading]⟩ : cochainsGrading n 1) = 0 :=
          Subtype.ext (Prod.ext rfl hx)
        rw [hx0, hx1, map_zero, add_zero]
      · by_cases h1 : q = 1
        · subst h1
          have hx := x.2
          simp only [cochainsGrading, one_ne_zero, ↓reduceIte, Submodule.mem_prod,
            Submodule.mem_bot, Submodule.mem_top, and_true] at hx
          have hx0 : (⟨(x.1.1, 0), by simp [cochainsGrading]⟩ : cochainsGrading n 0) = 0 :=
            Subtype.ext (Prod.ext hx rfl)
          have hx1 : (⟨(0, x.1.2), by simp [cochainsGrading]⟩ : cochainsGrading n 1) = x :=
            Subtype.ext (Prod.ext hx.symm rfl)
          rw [hx0, hx1, map_zero, zero_add]
        · have hx := x.2
          simp only [cochainsGrading, h0, h1, ↓reduceIte, Submodule.mem_bot] at hx
          have hx' : x = 0 := Subtype.ext hx
          subst hx'
          rw [ZeroMemClass.coe_zero, map_zero]
          exact (cochainsDecomposeAddHom n).map_zero)

private lemma cochainD_mem_cochainsGrading (n : ℕ) ⦃q : ℤ⦄ ⦃y : Cochains n⦄
    (hy : y ∈ cochainsGrading n q) : cochainD n y ∈ cochainsGrading n (q + 1) := by
  by_cases h0 : q = 0
  · subst h0
    simp only [zero_add, cochainsGrading, one_ne_zero, ↓reduceIte, Submodule.mem_prod,
      Submodule.mem_bot, Submodule.mem_top, and_true, cochainD_apply]
  · have hbot : cochainD n y = 0 := by
      by_cases h1 : q = 1
      · subst h1
        simp only [cochainsGrading, one_ne_zero, ↓reduceIte, Submodule.mem_prod,
          Submodule.mem_bot, Submodule.mem_top, and_true] at hy
        exact Prod.ext rfl (funext fun j ↦ by simp [hy])
      · simp only [cochainsGrading, h0, h1, ↓reduceIte, Submodule.mem_bot] at hy
        subst hy; exact Prod.ext rfl (funext fun _ ↦ by simp)
    rw [hbot]; exact zero_mem _

private lemma inclZ_mem_intervalFormsGrading {n : ℕ} (P : IntervalPartition n) ⦃q : ℤ⦄
    ⦃y : Cochains n⦄ (hy : y ∈ cochainsGrading n q) :
    P.intervalContraction.toLinearContraction.incl y ∈ intervalFormsGrading q := by
  by_cases h0 : q = 0
  · subst h0
    simp only [cochainsGrading, ↓reduceIte, Submodule.mem_prod, Submodule.mem_top,
      Submodule.mem_bot, true_and] at hy
    simp only [intervalFormsGrading, ↓reduceIte, Submodule.mem_prod, Submodule.mem_top,
      Submodule.mem_bot, true_and]
    change (P.inclZ y).2 = 0
    simp [IntervalPartition.inclZ_apply, hy]
  · by_cases h1 : q = 1
    · subst h1
      simp only [cochainsGrading, one_ne_zero, ↓reduceIte, Submodule.mem_prod,
        Submodule.mem_bot, Submodule.mem_top, and_true] at hy
      simp only [intervalFormsGrading, one_ne_zero, ↓reduceIte, Submodule.mem_prod,
        Submodule.mem_bot, Submodule.mem_top, and_true]
      change (P.inclZ y).1 = 0
      simp [IntervalPartition.inclZ_apply, hy]
    · simp only [cochainsGrading, h0, h1, ↓reduceIte, Submodule.mem_bot] at hy
      subst hy; simp [zero_mem]

private lemma projZ_mem_cochainsGrading {n : ℕ} (P : IntervalPartition n) ⦃q : ℤ⦄
    ⦃ω : IntervalForms⦄ (hω : ω ∈ intervalFormsGrading q) :
    P.intervalContraction.toLinearContraction.proj ω ∈ cochainsGrading n q := by
  by_cases h0 : q = 0
  · subst h0
    simp only [intervalFormsGrading, ↓reduceIte, Submodule.mem_prod, Submodule.mem_top,
      Submodule.mem_bot, true_and] at hω
    simp only [cochainsGrading, ↓reduceIte, Submodule.mem_prod, Submodule.mem_top,
      Submodule.mem_bot, true_and]
    ext j
    change P.pairBeta j ω = 0
    simp [IntervalPartition.pairBeta_apply, hω]
  · by_cases h1 : q = 1
    · subst h1
      simp only [intervalFormsGrading, one_ne_zero, ↓reduceIte, Submodule.mem_prod,
        Submodule.mem_bot, Submodule.mem_top, and_true] at hω
      simp only [cochainsGrading, one_ne_zero, ↓reduceIte, Submodule.mem_prod,
        Submodule.mem_bot, Submodule.mem_top, and_true]
      ext i
      change P.pairAlpha i ω = 0
      simp [IntervalPartition.pairAlpha_apply, hω]
    · simp only [intervalFormsGrading, h0, h1, ↓reduceIte, Submodule.mem_bot] at hω
      subst hω; simp [zero_mem]

private lemma homotopy_mem_intervalFormsGrading {n : ℕ} (P : IntervalPartition n) ⦃q : ℤ⦄
    ⦃ω : IntervalForms⦄ (hω : ω ∈ intervalFormsGrading q) :
    P.intervalContraction.toLinearContraction.homotopy ω ∈ intervalFormsGrading (q - 1) := by
  by_cases h0 : q = 0
  · subst h0
    simp only [intervalFormsGrading, ↓reduceIte, Submodule.mem_prod, Submodule.mem_top,
      Submodule.mem_bot, true_and] at hω
    have hc0 : P.intervalContraction.toLinearContraction.homotopy ω = 0 := by
      change P.homotopy ω = 0
      ext t v <;> simp [hω]
    rw [hc0]; exact zero_mem _
  · by_cases h1 : q = 1
    · subst h1
      simp only [sub_self, intervalFormsGrading, ↓reduceIte, Submodule.mem_prod,
        Submodule.mem_top, Submodule.mem_bot, true_and]
      rfl
    · simp only [intervalFormsGrading, h0, h1, ↓reduceIte, Submodule.mem_bot] at hω
      subst hω; simp [zero_mem]

private lemma lieDerivRep_mem_intervalFormsGrading (V : IntervalVectorField) ⦃q : ℤ⦄
    ⦃ω : IntervalForms⦄ (hω : ω ∈ intervalFormsGrading q) :
    lieDerivRep V ω ∈ intervalFormsGrading q := by
  by_cases h0 : q = 0
  · subst h0
    simp only [intervalFormsGrading, ↓reduceIte, Submodule.mem_prod, Submodule.mem_top,
      Submodule.mem_bot, true_and] at hω ⊢
    change (lieDeriv V ω).2 = 0
    simp [lieDeriv_apply, hω]
  · by_cases h1 : q = 1
    · subst h1
      simp only [intervalFormsGrading, one_ne_zero, ↓reduceIte, Submodule.mem_prod,
        Submodule.mem_bot, Submodule.mem_top, and_true] at hω ⊢
      change (lieDeriv V ω).1 = 0
      simp [lieDeriv_apply, hω]
    · simp only [intervalFormsGrading, h0, h1, ↓reduceIte, Submodule.mem_bot] at hω
      subst hω; simp [zero_mem]

namespace IntervalPartition

/-- The homotopy-transferred $L_\infty$-module brackets on cellular cochains `Cochains n` over
`IntervalVectorField`. -/
def transferredBrackets {n : ℕ} (P : IntervalPartition n) (p : ℕ) :
    AlternatingMap ℝ IntervalVectorField (Module.End ℝ (Cochains n)) (Fin (p + 1)) :=
  DifferentialGraded.homotopyTransferBracket P.intervalContraction.toLinearContraction
    lieDerivRep p

/-- The transferred brackets `P.transferredBrackets` endow `(Cochains n, cochainD n)` with a
genuine `DifferentialGraded.IsLInfinityModule` structure over `IntervalVectorField`. -/
theorem isLInfinityModule_transferredBrackets {n : ℕ} (P : IntervalPartition n) :
    DifferentialGraded.IsLInfinityModule (cochainsGrading n) (cochainD n) P.transferredBrackets :=
  DifferentialGraded.isLInfinityModule_homotopyTransfer P.intervalContraction.toLinearContraction
    intervalD_comp_intervalD intervalFormsGrading (cochainsGrading n)
    (cochainD_mem_cochainsGrading n) (inclZ_mem_intervalFormsGrading P)
    (projZ_mem_cochainsGrading P) (homotopy_mem_intervalFormsGrading P)
    lieDerivRep lieDerivRep_mem_intervalFormsGrading intervalD_comp_lieDeriv

/-- Bounded-degree vanishing (Eq. (43)): all transferred brackets with `p + 1 ≥ 3` vector-field
arguments (`2 ≤ p`) vanish identically on `Cochains n`. -/
theorem transferredBrackets_eq_zero_of_two_le {n : ℕ} (P : IntervalPartition n) {p : ℕ}
    (hp : 2 ≤ p) : P.transferredBrackets p = 0 := by
  refine DifferentialGraded.homotopyTransferBracket_eq_zero_of_bounded
    P.intervalContraction.toLinearContraction intervalD_comp_intervalD intervalFormsGrading
    (cochainsGrading n) (cochainD_mem_cochainsGrading n) (inclZ_mem_intervalFormsGrading P)
    (projZ_mem_cochainsGrading P) (homotopy_mem_intervalFormsGrading P)
    lieDerivRep lieDerivRep_mem_intervalFormsGrading intervalD_comp_lieDeriv
    (a := 0) (b := 1) (fun q _ ↦ ?_) (by omega)
  have h0 : q ≠ 0 := by omega
  have h1 : q ≠ 1 := by omega
  simp [cochainsGrading, h0, h1]

/-- Polarized two-field formula for `⟨α^i, L_{V₁} h L_{V₂} β_j⟩`. -/
theorem pairAlpha_lieDeriv_homotopy_lieDeriv_beta_two {n : ℕ} (P : IntervalPartition n)
    (V₁ V₂ : IntervalVectorField) (i : Fin (n + 1)) (j : Fin n) :
    P.pairAlpha i (lieDeriv V₁ (P.homotopy (lieDeriv V₂ (0, P.beta j)))) =
      V₁.1 (P.t i) * (deriv V₂.1 (P.t i) * P.betaMatrix j i +
        V₂.1 (P.t i) * deriv (P.theta j) (P.t i) -
        ∑ m : Fin (n + 1), V₂.1 (P.t m) * P.betaMatrix j m *
          (P.betaCoeffExt ((m : ℤ) - 1) i - P.betaCoeffExt m i)) := by
  rw [P.homotopy_lieDeriv_beta V₂ j]
  simp only [lieDeriv_apply, pairAlpha_apply, toScalar0_lieDeriv0, toScalar0_sub, toScalar0_sum,
    toScalar0_smul, toScalar0_ofScalar0, toScalar0_alpha]
  have hprod : HasDerivAt (fun x ↦ V₂.1 x * P.theta j x)
      (deriv V₂.1 (P.t i) * P.theta j (P.t i) + V₂.1 (P.t i) * deriv (P.theta j) (P.t i))
      (P.t i) :=
    (V₂.2.differentiable (by simp) (P.t i)).hasDerivAt.mul
      ((P.contDiff_theta j).differentiable (by simp) (P.t i)).hasDerivAt
  have hsum : HasDerivAt
      (fun x ↦ ∑ m : Fin (n + 1), V₂.1 (P.t m) * P.betaMatrix j m * P.alphaFun m x)
      (∑ m : Fin (n + 1), V₂.1 (P.t m) * P.betaMatrix j m * deriv (P.alphaFun m) (P.t i))
      (P.t i) :=
    HasDerivAt.fun_sum fun m _ ↦ ((hasDerivAt_const (P.t i) _).mul
      ((P.contDiff_alphaFun m).differentiable (by simp) (P.t i)).hasDerivAt).congr_deriv (by simp)
  have hsub : deriv ((fun t ↦ V₂.1 t * P.theta j t) -
      ∑ m : Fin (n + 1), (V₂.1 (P.t m) * P.betaMatrix j m) • P.alphaFun m) (P.t i) =
      (deriv V₂.1 (P.t i) * P.theta j (P.t i) + V₂.1 (P.t i) * deriv (P.theta j) (P.t i)) -
        ∑ m : Fin (n + 1), V₂.1 (P.t m) * P.betaMatrix j m * deriv (P.alphaFun m) (P.t i) :=
    ((hprod.sub hsum).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul])).deriv
  rw [hsub]; simp_rw [P.deriv_alphaFun_at_node _ i, betaMatrix]

/-- Evaluation of the `2`-ary transferred bracket `P.transferredBrackets 1 ![V₁, V₂]`. -/
theorem transferredBrackets_one_apply {n : ℕ} (P : IntervalPartition n)
    (V₁ V₂ : IntervalVectorField) (c : Cochains n) :
    P.transferredBrackets 1 ![V₁, V₂] c =
      P.projZ (lieDeriv V₁ (P.homotopy (lieDeriv V₂ (P.inclZ c))) -
        lieDeriv V₂ (P.homotopy (lieDeriv V₁ (P.inclZ c)))) := by
  rw [transferredBrackets, DifferentialGraded.homotopyTransferBracket_apply]
  have hfin : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap (0 : Fin 2) 1} := by
    decide
  rw [hfin, Finset.sum_insert (by decide), Finset.sum_singleton, Equiv.Perm.sign_one,
    Equiv.Perm.sign_swap (by decide), one_smul, Units.neg_smul, one_smul, ← sub_eq_add_neg]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  rfl

/-- **Eq. (50)** in antisymmetrized `2`-ary bracket form: for Grassmann-odd coordinates `c^a`
(`ν_c(t_i)^2 = 0`), the symmetric `V₁(t_i) V₂(t_i) ϑ'_j(t_i)` terms cancel identically upon
antisymmetrization in `(V₁, V₂)`, recovering Eq. (50) verbatim. -/
theorem transferredBracket2_beta_coeff {n : ℕ} (P : IntervalPartition n)
    (V₁ V₂ : IntervalVectorField) (i : Fin (n + 1)) (j : Fin n) :
    (P.transferredBrackets 1 ![V₁, V₂] (0, Pi.single j 1)).1 i =
      (V₁.1 (P.t i) * deriv V₂.1 (P.t i) - V₂.1 (P.t i) * deriv V₁.1 (P.t i)) * P.betaMatrix j i -
        ∑ m : Fin (n + 1), (V₁.1 (P.t i) * V₂.1 (P.t m) - V₂.1 (P.t i) * V₁.1 (P.t m)) *
          P.betaMatrix j m * (P.betaCoeffExt ((m : ℤ) - 1) i - P.betaCoeffExt m i) := by
  rw [P.transferredBrackets_one_apply]
  have hincl : P.inclZ (0, Pi.single j (1 : ℝ)) = (0, P.beta j) := by
    refine Prod.ext (by simp) ?_
    simp [IntervalPartition.inclZ_apply]
  rw [hincl, map_sub]
  change P.pairAlpha i (lieDeriv V₁ (P.homotopy (lieDeriv V₂ (0, P.beta j)))) -
      P.pairAlpha i (lieDeriv V₂ (P.homotopy (lieDeriv V₁ (0, P.beta j)))) = _
  rw [P.pairAlpha_lieDeriv_homotopy_lieDeriv_beta_two V₁ V₂ i j,
    P.pairAlpha_lieDeriv_homotopy_lieDeriv_beta_two V₂ V₁ i j]
  simp_rw [mul_sub, mul_add, Finset.mul_sum]
  rw [show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) from fun _ _ _ _ ↦ by ring,
    ← Finset.sum_sub_distrib]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun m _ ↦ by ring

end IntervalPartition

/-- Concrete witness on `IntervalPartition.lagrange 2` showing the `2`-ary transferred bracket
`T_2(v₀, v₂)` is nonzero on the `1`-cochain `β⁰`. -/
theorem lagrange2_transferredBracket_one_nonvanishing_witness :
    let P := IntervalPartition.lagrange 2 (by decide)
    (P.transferredBrackets 1 ![basisVF 0, basisVF 2]
      (0, fun j ↦ if j = 0 then 1 else 0)).1 1 = 1 := by
  intro P
  rw [P.transferredBrackets_one_apply]
  have hincl : P.inclZ (0, fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else 0) = (0, P.beta 0) := by
    refine Prod.ext (by simp) ?_
    simp [IntervalPartition.inclZ_apply]
  rw [hincl, map_sub]
  obtain ⟨ht0, ht1, ht2, hb00, hb01, hb02, _, hb11⟩ := lagrange2_beta0 (by decide)
  have hm0 : P.betaCoeffExt ((0 : Fin 3).val - 1 : ℤ) 1 = 0 := P.betaCoeffExt_neg_one 1
  have hm0b : P.betaCoeffExt ((0 : Fin 3).val : ℤ) 1 = P.betaMatrix 0 1 := by
    simpa using P.betaCoeffExt_coe (0 : Fin 2) 1
  have hm1a : P.betaCoeffExt ((1 : Fin 3).val - 1 : ℤ) 1 = P.betaMatrix 0 1 := by
    simpa using P.betaCoeffExt_coe (0 : Fin 2) 1
  have hm1b : P.betaCoeffExt ((1 : Fin 3).val : ℤ) 1 = P.betaMatrix 1 1 := by
    simpa using P.betaCoeffExt_coe (1 : Fin 2) 1
  have hm2a : P.betaCoeffExt ((2 : Fin 3).val - 1 : ℤ) 1 = P.betaMatrix 1 1 := by
    simpa using P.betaCoeffExt_coe (1 : Fin 2) 1
  have hm2b : P.betaCoeffExt ((2 : Fin 3).val : ℤ) 1 = 0 := P.betaCoeffExt_nat_n 1
  have h1 : (P.projZ (lieDeriv (basisVF 0) (P.homotopy (lieDeriv (basisVF 2) (0, P.beta 0))))).1
      1 = 1 := by
    change P.pairAlpha 1 (lieDeriv (basisVF 0) (P.homotopy (lieDeriv (basisVF 2) (0, P.beta 0)))) =
      1
    rw [P.pairAlpha_lieDeriv_homotopy_lieDeriv_beta_two (basisVF 0) (basisVF 2) 1 0]
    have hV2 : (basisVF 2).1 = fun t ↦ t ^ 2 := funext (basisVF_apply 2)
    have hdV2 : deriv (basisVF 2).1 (1 / 2) = 1 := by simp [hV2]
    rw [Fin.sum_univ_three, hm0, hm1a, hm1b, hm2a, hm2b, ht0, ht1, ht2, hdV2, hb01, hb02, hb11,
      lagrange2_deriv_theta_zero]
    simp only [basisVF_apply]
    norm_num
  have h2 : (P.projZ (lieDeriv (basisVF 2) (P.homotopy (lieDeriv (basisVF 0) (0, P.beta 0))))).1
      1 = 0 := by
    change P.pairAlpha 1 (lieDeriv (basisVF 2) (P.homotopy (lieDeriv (basisVF 0) (0, P.beta 0)))) =
      0
    rw [P.pairAlpha_lieDeriv_homotopy_lieDeriv_beta_two (basisVF 2) (basisVF 0) 1 0]
    have hV0 : (basisVF 0).1 = fun t ↦ t ^ 0 := funext (basisVF_apply 0)
    have hdV0 : deriv (basisVF 0).1 (1 / 2) = 0 := by simp [hV0]
    rw [Fin.sum_univ_three, hm0, hm0b, hm1a, hm1b, hm2a, hm2b, ht0, ht1, ht2, hdV0, hb00, hb01,
      hb02, hb11, lagrange2_deriv_theta_zero]
    simp only [basisVF_apply]
    norm_num
  rw [Prod.fst_sub, Pi.sub_apply, h1, h2, sub_zero]

end Papers.arxiv_2406_17922.Interval

end
