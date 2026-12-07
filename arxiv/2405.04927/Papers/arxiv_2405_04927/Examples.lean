/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Garetto, Bolys Sabitbek,
   "$C^\infty$ well-posedness of higher order hyperbolic pseudo-differential equations with
   multiplicities", arXiv:2405.04927 (v1), https://arxiv.org/abs/2405.04927. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04927.MainTheorem
public import TauCeti.Analysis.Pseudodifferential.Symbol.Frequency
public import PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Algebra

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Higher-Order Variable-Multiplicity Examples and Spatial Bump Witness

Formalizes the third- and fourth-order variable-multiplicity hyperbolic examples of Garetto and
Sabitbek (`arXiv:2405.04927v1`) with `(t, x)`-dependent lower-order terms on `[0, T] × ℝ`:
- **Section 1**: coordinate-frequency symbols `xiSym`, 1D polynomial symbols `xiPowSym`, weighted
  lower-order symbol builders `weightedXiPowSym` / `lowerOrderTerm`, scalar `bFullSym` evaluation,
  and explicit `m = 4` last-row `dLastRowSym` formulas;
- **Section 2 (Example 3.5)**: third-order family with roots
  `ξ, a(t)ξ, b(t)ξ`, proved jointly with a concrete non-constant compactly supported spatial bump
  coefficient `example33BumpSym` (`a(t) = 1 - t`, `b(t) = 1 + t`, multiplicity `3` at `t = 0` and
  `1` at `t = 1/2`) and nonzero compactly supported smooth initial data;
- **Section 3 (Section 4.2)**: third-order zero-root family `0, a(t)ξ, b(t)ξ` (including the
  split `a_{2,0} = f(t) + g(x)` specialization) and trigonometric family `ξ, cos(t)ξ,
  (1 + sin²(t))ξ` (Example 4.4, including its explicit time-dependent specialization);
- **Section 4 (Section 4.3, Example 4.5)**: fourth-order family with
  roots `ξ, -ξ, s(t)ξ, -s(t)ξ` (`s(t) = √a(t)` of class `C¹([0, T], ℝ)`), reaching multiplicity
  `4` where `s(t) = 0`.

## Main declarations

- `Papers.arxiv_2405_04927.xiSym`, `Papers.arxiv_2405_04927.xiPowSym`,
  `Papers.arxiv_2405_04927.weightedXiPowSym`, `Papers.arxiv_2405_04927.lowerOrderTerm`,
  `Papers.arxiv_2405_04927.dLastRowSym_four_entries`
- `Papers.arxiv_2405_04927.example_3_3_hyperbolic_and_levi`,
  `Papers.arxiv_2405_04927.example_3_3_wellPosed`,
  `Papers.arxiv_2405_04927.example_3_3_spatial_bump_wellPosed`
- `Papers.arxiv_2405_04927.section_4_2_zero_root_hyperbolic_and_levi`,
  `Papers.arxiv_2405_04927.section_4_2_zero_root_wellPosed`,
  `Papers.arxiv_2405_04927.section_4_2_zero_root_split_wellPosed`
- `Papers.arxiv_2405_04927.example_4_3_hyperbolic_and_levi`,
  `Papers.arxiv_2405_04927.example_4_3_wellPosed`,
  `Papers.arxiv_2405_04927.example_4_3_timeDep_wellPosed`
- `Papers.arxiv_2405_04927.example_4_4_hyperbolic_and_levi`,
  `Papers.arxiv_2405_04927.example_4_4_wellPosed`

## Source correspondence

- `higher-order-pseudos-final.tex` (`arXiv:2405.04927v1`):
  - Section 1 & Section 3.2, Example 3.5 (lines 335–355, 1141–1218).
  - Section 4.2, zero-root paragraph (lines 1405–1431) and Example 4.4 (lines 1432–1461).
  - Section 1 & Section 4.3, Example 4.5 (lines 356–369, 1465–1529).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti PseudodifferentialHyperbolic
open scoped BesselPotentialSpace ContDiff FourierTransform Real SchwartzMap TemperedDistribution
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2405_04927

/-! ### Section 1: Frequency coordinates, 1D `ξ^d` symbols, and lower-order builders -/

section SymbolBuilders

private theorem coefficient_comp_scalar_one {n : ℕ} {ord₁ ord₂ : ℝ}
    (b : Symbol n ℂ ℂ ord₁) (a : Symbol n ℂ ℂ ord₂) (x ξ : CoordinateSpace n) :
    ((b.comp a).coefficient (x, ξ)) 1 =
      ((b.coefficient (x, ξ)) 1) * ((a.coefficient (x, ξ)) 1) := by
  simp only [Symbol.coefficient_comp, ContinuousLinearMap.comp_apply]
  have h := (b.coefficient (x, ξ)).map_smul ((a.coefficient (x, ξ)) 1) (1 : ℂ)
  rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at h
  exact h

private theorem rpow_half_mul (ξ : CoordinateSpace 1) (r₁ r₂ : ℝ) :
    (((1 + ‖ξ‖ ^ 2) ^ (r₁ / 2) : ℝ) : ℂ) * (((1 + ‖ξ‖ ^ 2) ^ (r₂ / 2) : ℝ) : ℂ) =
      (((1 + ‖ξ‖ ^ 2) ^ ((r₁ + r₂) / 2) : ℝ) : ℂ) := by
  have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [← Complex.ofReal_mul, ← Real.rpow_add hpos]
  congr 2; ring

private theorem jb_neg1_sq (ξ : CoordinateSpace 1) :
    (((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ) *
      (((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ) =
      (((1 + ‖ξ‖ ^ 2) ^ ((-2 : ℝ) / 2) : ℝ) : ℂ) := by
  rw [rpow_half_mul]; norm_num

private theorem jb_neg2_mul_neg1 (ξ : CoordinateSpace 1) :
    (((1 + ‖ξ‖ ^ 2) ^ ((-2 : ℝ) / 2) : ℝ) : ℂ) *
      (((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ) =
      (((1 + ‖ξ‖ ^ 2) ^ ((-3 : ℝ) / 2) : ℝ) : ℂ) := by
  rw [rpow_half_mul]; norm_num

/-- Scalar coordinate frequency symbol `ξ_ℓ ∈ S^1(ℝⁿ; 𝓛(ℂ, ℂ))`. -/
def xiSym (n : ℕ) (ℓ : Fin n) : Symbol n ℂ ℂ 1 :=
  Symbol.ofInner (EuclideanSpace.single ℓ (1 : ℝ))

@[simp]
theorem coefficient_xiSym_one {n : ℕ} (ℓ : Fin n) (x ξ : CoordinateSpace n) :
    ((xiSym n ℓ).coefficient (x, ξ)) 1 = (ξ ℓ : ℂ) := by
  simp [xiSym, Symbol.coefficient_ofInner, EuclideanSpace.inner_single_right]

theorem isSpatialConst_xiSym {n : ℕ} (ℓ : Fin n) : IsSpatialConst (xiSym n ℓ) := by
  rw [isSpatialConst_iff]; intro x ξ; simp [xiSym, Symbol.coefficient_ofInner]

theorem isUniform_xiSym {n : ℕ} (ℓ : Fin n) : (xiSym n ℓ).IsUniform :=
  Symbol.isUniform_ofInner _

/-- One-dimensional monomial frequency symbol `ξ^d ∈ S^d(ℝ; 𝓛(ℂ, ℂ))`. -/
def xiPowSym : (d : ℕ) → Symbol 1 ℂ ℂ (d : ℝ)
  | 0 => Symbol.inclusion (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ)) (oneSym0 1)
  | d + 1 => Symbol.inclusion (by push_cast; linarith) ((xiPowSym d).comp (xiSym 1 0))

@[simp]
theorem coefficient_xiPowSym_one (d : ℕ) (x ξ : CoordinateSpace 1) :
    ((xiPowSym d).coefficient (x, ξ)) 1 = (ξ 0 : ℂ) ^ d := by
  induction d with
  | zero => simp [xiPowSym]
  | succ d ih =>
    rw [xiPowSym, Symbol.coefficient_inclusion, coefficient_comp_scalar_one, ih,
      coefficient_xiSym_one, pow_succ]

theorem isSpatialConst_xiPowSym (d : ℕ) : IsSpatialConst (xiPowSym d) := by
  induction d with
  | zero => rw [xiPowSym]; exact isSpatialConst_oneSym0.inclusion _
  | succ d ih => rw [xiPowSym]; exact (ih.comp (isSpatialConst_xiSym 0)).inclusion _

theorem isUniform_xiPowSym (d : ℕ) : (xiPowSym d).IsUniform :=
  (isSpatialConst_xiPowSym d).isUniform

/-- Weighted lower-order 1D symbol `a(x) ξ^q ⟨ξ⟩^r` embedded in `S^{ord}` when `q + r ≤ ord`. -/
def weightedXiPowSym (ord : ℝ) (q : ℕ) (r : ℝ) (hqr : (q : ℝ) + r ≤ ord)
    (a : Symbol 1 ℂ ℂ 0) : Symbol 1 ℂ ℂ ord :=
  Symbol.inclusion (by linarith : (0 : ℝ) + ((q : ℝ) + r) ≤ ord)
    (a.comp ((xiPowSym q).comp (japaneseBracket 1 ℂ r)))

@[simp]
theorem coefficient_weightedXiPowSym_one (ord : ℝ) (q : ℕ) (r : ℝ) (hqr : (q : ℝ) + r ≤ ord)
    (a : Symbol 1 ℂ ℂ 0) (x ξ : CoordinateSpace 1) :
    ((weightedXiPowSym ord q r hqr a).coefficient (x, ξ)) 1 =
      ((a.coefficient (x, ξ)) 1) * (ξ 0 : ℂ) ^ q *
        (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) := by
  rw [weightedXiPowSym, Symbol.coefficient_inclusion, coefficient_comp_scalar_one,
    coefficient_comp_scalar_one, coefficient_xiPowSym_one, coefficient_japaneseBracket]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
  ring

theorem continuousOnUniform_weightedXiPowSym {S : Set ℝ} (ord : ℝ) (q : ℕ) (r : ℝ)
    (hqr : (q : ℝ) + r ≤ ord) {a : ℝ → Symbol 1 ℂ ℂ 0} (ha : ContinuousOnUniform S a) :
    ContinuousOnUniform S (fun t ↦ weightedXiPowSym ord q r hqr (a t)) :=
  (ha.comp ((continuousOnUniform_const S (isUniform_xiPowSym q)).comp
    (continuousOnUniform_const S (isUniform_japaneseBracket r)))).inclusion _

/-- Lower-order spatial-frequency term `a(x) ξ^q` embedded directly into `S^{m - j}`. -/
def lowerOrderTerm {m : ℕ} (j : Fin m) (q : ℕ) (hq : q ≤ m - j.1)
    (a : Symbol 1 ℂ ℂ 0) : Symbol 1 ℂ ℂ ((m - j.1 : ℕ) : ℝ) :=
  weightedXiPowSym ((m - j.1 : ℕ) : ℝ) q 0 (by
    have hle : (q : ℝ) ≤ ((m - j.1 : ℕ) : ℝ) := Nat.cast_le.mpr hq
    linarith) a

@[simp]
theorem coefficient_lowerOrderTerm_one {m : ℕ} (j : Fin m) (q : ℕ) (hq : q ≤ m - j.1)
    (a : Symbol 1 ℂ ℂ 0) (x ξ : CoordinateSpace 1) :
    ((lowerOrderTerm j q hq a).coefficient (x, ξ)) 1 =
      ((a.coefficient (x, ξ)) 1) * (ξ 0 : ℂ) ^ q := by
  simp [lowerOrderTerm]

theorem continuousOnUniform_lowerOrderTerm {S : Set ℝ} {m : ℕ} (j : Fin m) (q : ℕ)
    (hq : q ≤ m - j.1) {a : ℝ → Symbol 1 ℂ ℂ 0} (ha : ContinuousOnUniform S a) :
    ContinuousOnUniform S (fun t ↦ lowerOrderTerm j q hq (a t)) :=
  continuousOnUniform_weightedXiPowSym _ q 0 _ ha

@[simp]
theorem coefficient_bFullSym_one {n m : ℕ}
    (A : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ))
    (j : Fin m) (t : ℝ) (x ξ : CoordinateSpace n) :
    ((bFullSym A j t).coefficient (x, ξ)) 1 =
      (((A j t).coefficient (x, ξ)) 1) *
        (((1 + ‖ξ‖ ^ 2) ^ (((j.1 : ℝ) + 1 - (m : ℝ)) / 2) : ℝ) : ℂ) := by
  rw [bFullSym_def, Symbol.coefficient_inclusion, Symbol.coefficient_comp,
    ContinuousLinearMap.comp_apply, coefficient_japaneseBracket]
  have h := ((A j t).coefficient (x, ξ)).map_smul
    (((1 + ‖ξ‖ ^ 2) ^ (((j.1 : ℝ) + 1 - (m : ℝ)) / 2) : ℝ) : ℂ) (1 : ℂ)
  rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at h
  simpa only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    mul_one] using h

@[simp]
theorem coefficient_bPrincipalSym_one {n m : ℕ}
    (Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ))
    (j : Fin m) (t : ℝ) (x ξ : CoordinateSpace n) :
    ((bPrincipalSym Aprin j t).coefficient (x, ξ)) 1 =
      (((Aprin j t).coefficient (x, ξ)) 1) *
        (((1 + ‖ξ‖ ^ 2) ^ (((j.1 : ℝ) + 1 - (m : ℝ)) / 2) : ℝ) : ℂ) := by
  rw [bPrincipalSym_def, coefficient_bFullSym_one]

/-- Explicit formulas for the last row `d_{4, k}` (`0`-based `k : Fin 4`) of `D = T⁻¹ B T = B T`
when `m = 4`. -/
theorem dLastRowSym_four_entries {n : ℕ} (lam : ℕ → ℝ → Symbol n ℂ ℂ 1)
    (Bdiff : Fin 4 → ℝ → Symbol n ℂ ℂ 0) (t : ℝ) :
    dLastRowSym lam Bdiff 0 t =
      Bdiff 0 t + mulSym0 (Bdiff 1 t) (normRootSym lam 0 t) +
        mulSym0 (Bdiff 2 t) (sqSym0 (normRootSym lam 0 t)) +
        mulSym0 (Bdiff 3 t) (cubeSym0 (normRootSym lam 0 t)) ∧
    dLastRowSym lam Bdiff 1 t =
      Bdiff 1 t + mulSym0 (Bdiff 2 t) (normRootSym lam 0 t + normRootSym lam 1 t) +
        mulSym0 (Bdiff 3 t) (sqSym0 (normRootSym lam 0 t) + sqSym0 (normRootSym lam 1 t) +
          mulSym0 (normRootSym lam 0 t) (normRootSym lam 1 t)) ∧
    dLastRowSym lam Bdiff 2 t =
      Bdiff 2 t + mulSym0 (Bdiff 3 t)
        (normRootSym lam 0 t + normRootSym lam 1 t + normRootSym lam 2 t) ∧
    dLastRowSym lam Bdiff 3 t = Bdiff 3 t := by
  have hT := schurMatrixSym_four_entries lam t
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply symbol_scalar_ext; intro x ξ
    rw [dLastRowSym_def, Fin.sum_univ_four, hT.1 0, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.2.1]; simp
  · apply symbol_scalar_ext; intro x ξ
    rw [dLastRowSym_def, Fin.sum_univ_four, hT.2.1 0 1 (by decide), hT.1 1, hT.2.2.2.2.1,
      hT.2.2.2.2.2.2.1]; simp
  · apply symbol_scalar_ext; intro x ξ
    rw [dLastRowSym_def, Fin.sum_univ_four, hT.2.1 0 2 (by decide), hT.2.1 1 2 (by decide),
      hT.1 2, hT.2.2.2.2.2.2.2]; simp
  · apply symbol_scalar_ext; intro x ξ
    rw [dLastRowSym_def, Fin.sum_univ_four, hT.2.1 0 3 (by decide), hT.2.1 1 3 (by decide),
      hT.2.1 2 3 (by decide), hT.1 3]; simp

private theorem coefficient_real_smul_one {n : ℕ} {ord : ℝ} (r : ℝ) (s : Symbol n ℂ ℂ ord)
    (x ξ : CoordinateSpace n) :
    ((r • s).coefficient (x, ξ)) 1 = (r : ℂ) * ((s.coefficient (x, ξ)) 1) := by
  rw [← Complex.coe_smul, Symbol.coefficient_smul]; simp

private theorem hasTimeDerivWithinUniform_realScalar_xiSym {S : Set ℝ} {c dc : ℝ → ℝ}
    (hdc_cont : ContinuousOn dc S) (hc : ∀ t ∈ S, HasDerivWithinAt c (dc t) S t) :
    HasTimeDerivWithinUniform S (fun t ↦ (c t : ℂ) • xiSym 1 0)
      (fun t ↦ (dc t : ℂ) • xiSym 1 0) :=
  hasTimeDerivWithinUniform_smul_const
    (Complex.continuous_ofReal.comp_continuousOn fun t ht ↦ (hc t ht).continuousWithinAt)
    (Complex.continuous_ofReal.comp_continuousOn hdc_cont)
    (fun t ht ↦ by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t (hc t ht))
    (isUniform_xiSym 0)

private theorem continuousOnUniform_realScalar_xiPowSym {S : Set ℝ} {r : ℝ → ℝ}
    (hr : ContinuousOn r S) (d : ℕ) :
    ContinuousOnUniform S (fun t ↦ (r t : ℂ) • xiPowSym d) :=
  (continuousOnUniform_const S (isUniform_xiPowSym d)).smul
    (Complex.continuous_ofReal.comp_continuousOn hr)

end SymbolBuilders

/-! ### Section 2: Example 3.5 and Concrete Spatial Bump Witness -/

section Example33

/-- Generic 1D third-order operator symbols `A_{3 - j}` obtained by adding lower-order terms
`a_{0,2}, a_{1,1}, a_{2,0}, a_{0,1}, a_{1,0}, a_{0,0}` to `Aprin`. -/
def threeOp (Aprin : ∀ j : Fin 3, ℝ → Symbol 1 ℂ ℂ ((3 - j.1 : ℕ) : ℝ))
    (a02 a11 a20 a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0) :
    ∀ j : Fin 3, ℝ → Symbol 1 ℂ ℂ ((3 - j.1 : ℕ) : ℝ)
  | 0, t => Aprin 0 t + lowerOrderTerm (0 : Fin 3) 2 (by decide) (a02 t) +
      lowerOrderTerm (0 : Fin 3) 1 (by decide) (a01 t) +
      lowerOrderTerm (0 : Fin 3) 0 (by decide) (a00 t)
  | 1, t => Aprin 1 t + lowerOrderTerm (1 : Fin 3) 1 (by decide) (a11 t) +
      lowerOrderTerm (1 : Fin 3) 0 (by decide) (a10 t)
  | 2, t => Aprin 2 t + lowerOrderTerm (2 : Fin 3) 0 (by decide) (a20 t)

/-- Order-`0` reduced lower-order symbols `b_j - b_{(j)}` for 1D third-order operators. -/
def threeBdiff (a02 a11 a20 a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0) :
    Fin 3 → ℝ → Symbol 1 ℂ ℂ 0
  | 0, t => weightedXiPowSym 0 2 (-2) (by norm_num) (a02 t) +
      weightedXiPowSym 0 1 (-2) (by norm_num) (a01 t) +
      weightedXiPowSym 0 0 (-2) (by norm_num) (a00 t)
  | 1, t => weightedXiPowSym 0 1 (-1) (by norm_num) (a11 t) +
      weightedXiPowSym 0 0 (-1) (by norm_num) (a10 t)
  | 2, t => a20 t

private theorem continuousOnUniform_threeBdiff {T : ℝ}
    {a02 a11 a20 a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0}
    (ha02 : ContinuousOnUniform (Icc 0 T) a02) (ha11 : ContinuousOnUniform (Icc 0 T) a11)
    (ha20 : ContinuousOnUniform (Icc 0 T) a20) (ha01 : ContinuousOnUniform (Icc 0 T) a01)
    (ha10 : ContinuousOnUniform (Icc 0 T) a10) (ha00 : ContinuousOnUniform (Icc 0 T) a00) :
    ∀ j : Fin 3, ContinuousOnUniform (Icc 0 T) (threeBdiff a02 a11 a20 a01 a10 a00 j) := by
  intro j; fin_cases j
  · exact ((continuousOnUniform_weightedXiPowSym 0 2 (-2) _ ha02).add
      (continuousOnUniform_weightedXiPowSym 0 1 (-2) _ ha01)).add
      (continuousOnUniform_weightedXiPowSym 0 0 (-2) _ ha00)
  · exact (continuousOnUniform_weightedXiPowSym 0 1 (-1) _ ha11).add
      (continuousOnUniform_weightedXiPowSym 0 0 (-1) _ ha10)
  · exact ha20

private theorem isHigherOrderHyperbolicOp_three {T : ℝ} (hT : 0 < T)
    (Aprin : ∀ j : Fin 3, ℝ → Symbol 1 ℂ ℂ ((3 - j.1 : ℕ) : ℝ))
    (hAprin_cont : ∀ j : Fin 3, ContinuousOnUniform (Icc 0 T) (Aprin j))
    (hAprin_sc : ∀ j : Fin 3, ∀ t ∈ Icc 0 T, IsSpatialConst (Aprin j t))
    {a02 a11 a20 a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0}
    (ha02 : ContinuousOnUniform (Icc 0 T) a02) (ha11 : ContinuousOnUniform (Icc 0 T) a11)
    (ha20 : ContinuousOnUniform (Icc 0 T) a20) (ha01 : ContinuousOnUniform (Icc 0 T) a01)
    (ha10 : ContinuousOnUniform (Icc 0 T) a10) (ha00 : ContinuousOnUniform (Icc 0 T) a00)
    (lam dlam : ℕ → ℝ → Symbol 1 ℂ ℂ 1)
    (hlam_deriv : ∀ k : ℕ, HasTimeDerivWithinUniform (Icc 0 T) (lam k) (dlam k))
    (hlam_sc : ∀ k : ℕ, ∀ t ∈ Icc 0 T, IsSpatialConst (lam k t))
    (hdlam_sc : ∀ k : ℕ, ∀ t ∈ Icc 0 T, IsSpatialConst (dlam k t))
    (hlam_real : ∀ k : Fin 3, ∀ t ∈ Icc 0 T, ∀ x ξ : CoordinateSpace 1,
      (((lam k.1 t).coefficient (x, ξ)) 1).im = 0)
    (hchar : ∀ t ∈ Icc 0 T, ∀ x ξ : CoordinateSpace 1,
      Polynomial.X ^ 3 -
        ∑ j : Fin 3, Polynomial.C (((Aprin j t).coefficient (x, ξ)) 1) * Polynomial.X ^ j.1 =
        ∏ k : Fin 3, (Polynomial.X - Polynomial.C (((lam k.1 t).coefficient (x, ξ)) 1))) :
    IsHigherOrderHyperbolicOp T (threeOp Aprin a02 a11 a20 a01 a10 a00) Aprin
      (threeBdiff a02 a11 a20 a01 a10 a00) lam dlam := by
  have hA_cont : ∀ j : Fin 3,
      ContinuousOnUniform (Icc 0 T) (threeOp Aprin a02 a11 a20 a01 a10 a00 j) := by
    intro j; fin_cases j
    · exact (((hAprin_cont 0).add (continuousOnUniform_lowerOrderTerm 0 2 _ ha02)).add
        (continuousOnUniform_lowerOrderTerm 0 1 _ ha01)).add
        (continuousOnUniform_lowerOrderTerm 0 0 _ ha00)
    · exact ((hAprin_cont 1).add (continuousOnUniform_lowerOrderTerm 1 1 _ ha11)).add
        (continuousOnUniform_lowerOrderTerm 1 0 _ ha10)
    · exact (hAprin_cont 2).add (continuousOnUniform_lowerOrderTerm 2 0 _ ha20)
  rw [isHigherOrderHyperbolicOp_iff]
  refine ⟨hT, le_rfl, by norm_num, hA_cont, hAprin_cont, hAprin_sc,
    continuousOnUniform_threeBdiff ha02 ha11 ha20 ha01 ha10 ha00, ?_,
    hlam_deriv, hlam_sc, hdlam_sc, hlam_real, hchar⟩
  intro j t _
  apply symbol_scalar_ext; intro x ξ
  fin_cases j <;> simp [threeOp, threeBdiff] <;> norm_num [Real.rpow_zero] <;> ring

/-- Characteristic roots `(ξ, a(t)ξ, b(t)ξ)` for Example 3.5 (`m = 3, n = 1`). -/
def ex33Lam (a b : ℝ → ℝ) : ℕ → ℝ → Symbol 1 ℂ ℂ 1
  | 0 => fun _ ↦ xiSym 1 0
  | 1 => fun t ↦ (a t : ℂ) • xiSym 1 0
  | 2 => fun t ↦ (b t : ℂ) • xiSym 1 0
  | _ => fun _ ↦ 0

theorem ex33Lam_zero (a b : ℝ → ℝ) (t : ℝ) : ex33Lam a b 0 t = xiSym 1 0 := by rw [ex33Lam]

theorem ex33Lam_one (a b : ℝ → ℝ) (t : ℝ) : ex33Lam a b 1 t = (a t : ℂ) • xiSym 1 0 := by
  rw [ex33Lam]

theorem ex33Lam_two (a b : ℝ → ℝ) (t : ℝ) : ex33Lam a b 2 t = (b t : ℂ) • xiSym 1 0 := by
  rw [ex33Lam]

/-- Time derivatives `(0, a'(t)ξ, b'(t)ξ)` of `ex33Lam a b`. -/
def ex33Dlam (da db : ℝ → ℝ) : ℕ → ℝ → Symbol 1 ℂ ℂ 1
  | 0 => fun _ ↦ 0
  | 1 => fun t ↦ (da t : ℂ) • xiSym 1 0
  | 2 => fun t ↦ (db t : ℂ) • xiSym 1 0
  | _ => fun _ ↦ 0

/-- Principal coefficients `A_{(3 - j)}(t, ξ)` for `D_t^3 - (a+b+1)D_x D_t^2 + (ab+a+b)D_x^2 D_t
- ab D_x^3` (repairing the printed `+ab D_x^3` sign in line 1157). -/
def ex33Aprin (a b : ℝ → ℝ) : ∀ j : Fin 3, ℝ → Symbol 1 ℂ ℂ ((3 - j.1 : ℕ) : ℝ)
  | 0 => fun t ↦ ((a t * b t : ℝ) : ℂ) • xiPowSym 3
  | 1 => fun t ↦ ((-(a t * b t + a t + b t) : ℝ) : ℂ) • xiPowSym 2
  | 2 => fun t ↦ ((a t + b t + 1 : ℝ) : ℂ) • xiPowSym 1

/-- **Example 3.5 (lines 335–355 & 1141–1218)**: for `C¹([0, T], ℝ)` functions
`a, b` and `(t, x)`-dependent order-`0` uniform symbol families `a_{p, q}` satisfying
lines 1212–1214 on `[0, T]`, both `IsHigherOrderHyperbolicOp` and `MeetsHyperbolicLevi` hold. -/
theorem example_3_3_hyperbolic_and_levi {T : ℝ} (hT : 0 < T)
    (a da b db : ℝ → ℝ) (hda_cont : ContinuousOn da (Icc 0 T))
    (hdb_cont : ContinuousOn db (Icc 0 T))
    (ha_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt a (da t) (Icc 0 T) t)
    (hb_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt b (db t) (Icc 0 T) t)
    (a02 a11 a20 a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0)
    (ha02 : ContinuousOnUniform (Icc 0 T) a02) (ha11 : ContinuousOnUniform (Icc 0 T) a11)
    (ha20 : ContinuousOnUniform (Icc 0 T) a20) (ha01 : ContinuousOnUniform (Icc 0 T) a01)
    (ha10 : ContinuousOnUniform (Icc 0 T) a10) (ha00 : ContinuousOnUniform (Icc 0 T) a00)
    (hLevi1 : ∀ t ∈ Icc 0 T,
      a11 t + (1 + (a t : ℂ)) • a20 t - ((-I * (da t : ℂ)) • oneSym0 1) = 0)
    (hLevi2 : ∀ t ∈ Icc 0 T, a02 t + a11 t + a20 t = 0)
    (hLevi3 : ∀ t ∈ Icc 0 T, a01 t + a10 t = 0) :
    IsHigherOrderHyperbolicOp T (threeOp (ex33Aprin a b) a02 a11 a20 a01 a10 a00) (ex33Aprin a b)
      (threeBdiff a02 a11 a20 a01 a10 a00) (ex33Lam a b) (ex33Dlam da db) ∧
    MeetsHyperbolicLevi T (threeBdiff a02 a11 a20 a01 a10 a00) (ex33Lam a b) (ex33Dlam da db) := by
  have ha_r : ContinuousOn a (Icc 0 T) := fun t ht ↦ (ha_deriv t ht).continuousWithinAt
  have hb_r : ContinuousOn b (Icc 0 T) := fun t ht ↦ (hb_deriv t ht).continuousWithinAt
  have hAprin_c : ∀ j : Fin 3, ContinuousOnUniform (Icc 0 T) (ex33Aprin a b j) := by
    intro j; fin_cases j <;> dsimp only [ex33Aprin]
    · exact continuousOnUniform_realScalar_xiPowSym (r := fun t ↦ a t * b t) (ha_r.mul hb_r) 3
    · exact continuousOnUniform_realScalar_xiPowSym (r := fun t ↦ -(a t * b t + a t + b t))
        (((ha_r.mul hb_r).add ha_r).add hb_r).neg 2
    · exact continuousOnUniform_realScalar_xiPowSym (r := fun t ↦ a t + b t + 1)
        ((ha_r.add hb_r).add continuousOn_const) 1
  have hHyp : IsHigherOrderHyperbolicOp T (threeOp (ex33Aprin a b) a02 a11 a20 a01 a10 a00)
      (ex33Aprin a b) (threeBdiff a02 a11 a20 a01 a10 a00) (ex33Lam a b) (ex33Dlam da db) := by
    refine isHigherOrderHyperbolicOp_three hT (ex33Aprin a b) hAprin_c ?_
      ha02 ha11 ha20 ha01 ha10 ha00 (ex33Lam a b) (ex33Dlam da db) ?_ ?_ ?_ ?_ ?_
    · intro j t _; fin_cases j <;> dsimp only [ex33Aprin]
      · exact (isSpatialConst_xiPowSym 3).smul _
      · exact (isSpatialConst_xiPowSym 2).smul _
      · exact (isSpatialConst_xiPowSym 1).smul _
    · intro k; match k with
      | 0 => exact hasTimeDerivWithinUniform_const (Icc 0 T) (isUniform_xiSym 0)
      | 1 => exact hasTimeDerivWithinUniform_realScalar_xiSym hda_cont ha_deriv
      | 2 => exact hasTimeDerivWithinUniform_realScalar_xiSym hdb_cont hb_deriv
      | _ + 3 => exact hasTimeDerivWithinUniform_const (Icc 0 T) Symbol.isUniform_zero
    · intro k t _; match k with
      | 0 => exact isSpatialConst_xiSym 0
      | 1 | 2 => exact (isSpatialConst_xiSym 0).smul _
      | _ + 3 => exact isSpatialConst_zero 1
    · intro k t _; match k with
      | 0 => exact isSpatialConst_zero 1
      | 1 | 2 => exact (isSpatialConst_xiSym 0).smul _
      | _ + 3 => exact isSpatialConst_zero 1
    · intro k t _ x ξ; fin_cases k
      · simp [ex33Lam]
      · simp [ex33Lam, coefficient_real_smul_one, Complex.mul_im]
      · simp [ex33Lam, coefficient_real_smul_one, Complex.mul_im]
    · intro t _ x ξ
      rw [Fin.sum_univ_three, Fin.prod_univ_three]
      simp [ex33Aprin, ex33Lam, Symbol.coefficient_smul, coefficient_real_smul_one]; ring
  refine ⟨hHyp, meetsHyperbolicLevi_of_cor_roots ?_ ?_ ?_⟩
  · intro r hr t _; rcases r with _ | r
    · rfl
    · omega
  · intro i k hki hilast hksub
    have hi2 : i = 2 := Fin.ext (by omega)
    have hk0 : k = 0 := Fin.ext (by omega)
    subst hi2; subst hk0
    have hord : ((0 : Fin 3).1 : ℝ) - ((2 : Fin 3).1 : ℝ) = -2 := by norm_num
    refine ⟨fun t ↦ Symbol.inclusion hord.symm.le
        (weightedXiPowSym (-2) 0 (-2) (by norm_num) (a00 t)),
      (continuousOnUniform_weightedXiPowSym (-2) 0 (-2) (by norm_num) ha00).inclusion
        hord.symm.le, fun t ht ↦ ?_⟩
    apply symbol_scalar_ext; intro x ξ
    have h2 := congrArg (fun s : Symbol 1 ℂ ℂ 0 ↦ (s.coefficient (x, ξ)) 1) (hLevi2 t ht)
    have h3 := congrArg (fun s : Symbol 1 ℂ ℂ 0 ↦ (s.coefficient (x, ξ)) 1) (hLevi3 t ht)
    simp only [Symbol.coefficient_add, Symbol.coefficient_zero, Pi.add_apply, add_apply,
      Pi.zero_apply, zero_apply] at h2 h3
    rw [(dLastRowSym_three_entries (ex33Lam a b)
      (threeBdiff a02 a11 a20 a01 a10 a00) t).1]
    simp only [Symbol.coefficient_add, Symbol.coefficient_inclusion, Pi.add_apply, add_apply,
      coefficient_mulSym0_one, coefficient_sqSym0_one, coefficient_normRootSym_one,
      coefficient_weightedXiPowSym_one, threeBdiff, ex33Lam, coefficient_xiSym_one,
      pow_zero, mul_one, pow_one]
    have hsq := jb_neg1_sq ξ
    linear_combination (ξ 0 : ℂ) ^ 2 * (((1 + ‖ξ‖ ^ 2) ^ ((-2 : ℝ) / 2) : ℝ) : ℂ) * h2 +
      (ξ 0 : ℂ) * (((1 + ‖ξ‖ ^ 2) ^ ((-2 : ℝ) / 2) : ℝ) : ℂ) * h3 +
      (((a11 t).coefficient (x, ξ)) 1 * (ξ 0 : ℂ) ^ 2 +
        ((a10 t).coefficient (x, ξ)) 1 * (ξ 0 : ℂ) +
        ((a20 t).coefficient (x, ξ)) 1 * (ξ 0 : ℂ) ^ 2) * hsq
  · intro i k hilast hksub
    have hk1 : k = 1 := Fin.ext (by omega)
    subst hk1
    refine ⟨fun t ↦ weightedXiPowSym (-1) 0 (-1) (by norm_num) (a10 t),
      continuousOnUniform_weightedXiPowSym (-1) 0 (-1) (by norm_num) ha10, fun t ht ↦ ?_⟩
    apply symbol_scalar_ext; intro x ξ
    have h1 := congrArg (fun s : Symbol 1 ℂ ℂ 0 ↦ (s.coefficient (x, ξ)) 1) (hLevi1 t ht)
    simp only [Symbol.coefficient_sub, Symbol.coefficient_add, Symbol.coefficient_smul,
      Symbol.coefficient_zero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, sub_apply, add_apply,
      FunLike.coe_smul, smul_eq_mul, coefficient_oneSym0, ContinuousLinearMap.id_apply, mul_one,
      Pi.zero_apply, zero_apply] at h1
    rw [(dLastRowSym_three_entries (ex33Lam a b)
      (threeBdiff a02 a11 a20 a01 a10 a00) t).2.1]
    simp only [Symbol.coefficient_sub, Symbol.coefficient_add, Symbol.coefficient_smul,
      Symbol.coefficient_inclusion, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, sub_apply,
      add_apply, FunLike.coe_smul, smul_eq_mul, coefficient_mulSym0_one,
      coefficient_normRootSym_one, coefficient_normRootDerivSym_one,
      coefficient_weightedXiPowSym_one, threeBdiff, ex33Lam, ex33Dlam, coefficient_xiSym_one,
      pow_one, pow_zero, mul_one]
    linear_combination (ξ 0 : ℂ) * (((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ) * h1

/-- **Well-posedness of Example 3.5**: existence, uniqueness on `[0, T]`, and
spatial `C^∞(ℝ, ℂ)` smoothness of the solution under lines 1212–1214. -/
theorem example_3_3_wellPosed {T : ℝ} (hT : 0 < T)
    (a da b db : ℝ → ℝ) (hda_cont : ContinuousOn da (Icc 0 T))
    (hdb_cont : ContinuousOn db (Icc 0 T))
    (ha_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt a (da t) (Icc 0 T) t)
    (hb_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt b (db t) (Icc 0 T) t)
    (a02 a11 a20 a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0)
    (ha02 : ContinuousOnUniform (Icc 0 T) a02) (ha11 : ContinuousOnUniform (Icc 0 T) a11)
    (ha20 : ContinuousOnUniform (Icc 0 T) a20) (ha01 : ContinuousOnUniform (Icc 0 T) a01)
    (ha10 : ContinuousOnUniform (Icc 0 T) a10) (ha00 : ContinuousOnUniform (Icc 0 T) a00)
    (hLevi1 : ∀ t ∈ Icc 0 T,
      a11 t + (1 + (a t : ℂ)) • a20 t - ((-I * (da t : ℂ)) • oneSym0 1) = 0)
    (hLevi2 : ∀ t ∈ Icc 0 T, a02 t + a11 t + a20 t = 0)
    (hLevi3 : ∀ t ∈ Icc 0 T, a01 t + a10 t = 0)
    (g : Fin 3 → 𝓢'(CoordinateSpace 1, ℂ)) (hg : ∀ k, MemSmoothSobolev (g k))
    (f : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hf : ∀ t, MemSmoothSobolev (f t))
    (hf_cont : ∀ r : ℝ, ContinuousOn (fun t ↦ (hf t).toBessel r) (Icc 0 T)) :
    (∃ u : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol T (threeOp (ex33Aprin a b) a02 a11 a20 a01 a10 a00) g hg f hf u) ∧
    (∀ u₁ u₂ : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol T
        (threeOp (ex33Aprin a b) a02 a11 a20 a01 a10 a00) g hg f hf u₁ →
      IsHigherOrderSmoothSol T
        (threeOp (ex33Aprin a b) a02 a11 a20 a01 a10 a00) g hg f hf u₂ →
      ∀ t ∈ Icc 0 T, u₁ t = u₂ t) ∧
    ∀ (u : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hu : ∀ t, MemSmoothSobolev (u t)),
      IsHigherOrderSmoothSol T (threeOp (ex33Aprin a b) a02 a11 a20 a01 a10 a00) g hg f hf u →
      ∀ t ∈ Icc 0 T,
        ∃ u_smooth : CoordinateSpace 1 → ℂ,
          ContDiff ℝ ∞ u_smooth ∧ ((hu t).toBessel 0).toLp =ᵐ[volume] u_smooth := by
  have hex := example_3_3_hyperbolic_and_levi hT a da b db hda_cont hdb_cont ha_deriv hb_deriv
    a02 a11 a20 a01 a10 a00 ha02 ha11 ha20 ha01 ha10 ha00 hLevi1 hLevi2 hLevi3
  exact main_theo hex.1 hex.2 g hg f hf hf_cont

private def example33Bump : ContDiffBump (0 : CoordinateSpace 1) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two

private theorem hasCompactSupport_example33BumpC :
    HasCompactSupport (fun x : CoordinateSpace 1 ↦ (example33Bump x : ℂ)) :=
  example33Bump.hasCompactSupport.comp_left Complex.ofReal_zero

private theorem contDiff_example33BumpC :
    ContDiff ℝ ∞ (fun x : CoordinateSpace 1 ↦ (example33Bump x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp example33Bump.contDiff

/-- Concrete compactly supported smooth Schwartz bump function on `ℝ` (`1` on `‖x‖ ≤ 1`, `0` for
`‖x‖ ≥ 2`) used for spatial non-constancy and nonzero initial data. -/
def example33BumpSchwartz : 𝓢(CoordinateSpace 1, ℂ) :=
  hasCompactSupport_example33BumpC.toSchwartzMap contDiff_example33BumpC

private theorem example33BumpSchwartz_apply (x : CoordinateSpace 1) :
    example33BumpSchwartz x = (example33Bump x : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ x

theorem hasCompactSupport_example33BumpSchwartz :
    HasCompactSupport (example33BumpSchwartz : CoordinateSpace 1 → ℂ) := by
  have hfun : (example33BumpSchwartz : CoordinateSpace 1 → ℂ) =
      fun x ↦ (example33Bump x : ℂ) := funext example33BumpSchwartz_apply
  rw [hfun]
  exact hasCompactSupport_example33BumpC

/-- Order-`0` compactly supported spatial multiplication symbol `χ(x) I` built from
`example33BumpSchwartz`. -/
def example33BumpSym : Symbol 1 ℂ ℂ 0 :=
  Symbol.ofSpatialSchwartz ℂ example33BumpSchwartz

theorem isUniform_example33BumpSym : example33BumpSym.IsUniform :=
  (Symbol.hasCompactSpatialSupport_ofSpatialSchwartz ℂ
    hasCompactSupport_example33BumpSchwartz).isUniform

theorem example33BumpSym_apply_zero :
    (example33BumpSym.coefficient (0, 0)) 1 = 1 := by
  rw [example33BumpSym, Symbol.coefficient_ofSpatialSchwartz, example33BumpSchwartz_apply]
  have h1 : example33Bump 0 = 1 :=
    example33Bump.one_of_mem_closedBall (Metric.mem_closedBall_self example33Bump.rIn_pos.le)
  simp [h1]

theorem example33BumpSym_apply_three :
    (example33BumpSym.coefficient (EuclideanSpace.single 0 3, 0)) 1 = 0 := by
  rw [example33BumpSym, Symbol.coefficient_ofSpatialSchwartz, example33BumpSchwartz_apply]
  have hdist : example33Bump.rOut ≤ dist (EuclideanSpace.single (0 : Fin 1) (3 : ℝ) :
      CoordinateSpace 1) 0 := by
    rw [dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
    exact show (2 : ℝ) ≤ 3 by norm_num
  have h0 : example33Bump (EuclideanSpace.single (0 : Fin 1) (3 : ℝ)) = 0 :=
    example33Bump.zero_of_le_dist hdist
  simp [h0]

/-- Time-dependent slope `a(t) = 1 - t` for the spatial-bump witness of Example 3.5. -/
abbrev ex33BumpA : ℝ → ℝ := fun t ↦ 1 - t

/-- Time-dependent slope `b(t) = 1 + t` for the spatial-bump witness of Example 3.5. -/
abbrev ex33BumpB : ℝ → ℝ := fun t ↦ 1 + t

/-- Coefficient `a_{1,1}(t, x) = -(2 - t) χ(x) + i` for the spatial-bump witness of Example 3.5.
-/
abbrev ex33BumpA11 : ℝ → Symbol 1 ℂ ℂ 0 :=
  fun t ↦ (-(2 - (t : ℂ))) • example33BumpSym + I • oneSym0 1

/-- Coefficient `a_{0,2}(t, x) = -a_{1,1}(t, x) - χ(x)` for the spatial-bump witness of
Example 3.5. -/
abbrev ex33BumpA02 : ℝ → Symbol 1 ℂ ℂ 0 := fun t ↦ -(ex33BumpA11 t) - example33BumpSym

/-- Full operator symbols for the spatial-bump witness of Example 3.5. -/
abbrev ex33BumpOp : ∀ j : Fin 3, ℝ → Symbol 1 ℂ ℂ ((3 - j.1 : ℕ) : ℝ) :=
  threeOp (ex33Aprin ex33BumpA ex33BumpB) ex33BumpA02 ex33BumpA11
    (fun _ ↦ example33BumpSym) (fun _ ↦ example33BumpSym)
    (fun _ ↦ -example33BumpSym) (fun _ ↦ example33BumpSym)

/-- Reduced lower-order symbols `Bdiff` for the spatial-bump witness of Example 3.5. -/
abbrev ex33BumpBdiff : Fin 3 → ℝ → Symbol 1 ℂ ℂ 0 :=
  threeBdiff ex33BumpA02 ex33BumpA11 (fun _ ↦ example33BumpSym)
    (fun _ ↦ example33BumpSym) (fun _ ↦ -example33BumpSym) (fun _ ↦ example33BumpSym)

/-- Compactly supported smooth initial data `(example33BumpSchwartz, 0, 0)` for Example 3.5. -/
abbrev ex33BumpInit : Fin 3 → 𝓢'(CoordinateSpace 1, ℂ) :=
  fun k ↦ if k.1 = 0 then (example33BumpSchwartz : 𝓢'(CoordinateSpace 1, ℂ)) else 0

/-- Smooth Sobolev (`H^∞`) membership of `ex33BumpInit`. -/
theorem ex33BumpInit_memSmoothSobolev (k : Fin 3) : MemSmoothSobolev (ex33BumpInit k) := by
  dsimp [ex33BumpInit]; split_ifs
  · exact schwartzMap_memSmoothSobolev example33BumpSchwartz
  · exact memSmoothSobolev_zero

/-- Unit frequency covector `(1 : ℝ)` in `CoordinateSpace 1`. -/
abbrev ex33UnitFreq : CoordinateSpace 1 := EuclideanSpace.single 0 (1 : ℝ)

/-- **Concrete non-vacuity witness for Example 3.5**: on `[0, 1]` with
`a(t) = 1 - t`, `b(t) = 1 + t`, non-constant `x`-dependent bump lower-order symbols built from
`example33BumpSym`, and nonzero compactly supported smooth initial data
`g_0 = example33BumpSchwartz`, all hypotheses of `IsHigherOrderHyperbolicOp` and
`MeetsHyperbolicLevi` hold jointly, the characteristic roots have multiplicity `3` at `t = 0` and
multiplicity `1` at `t = 1/2`, and a unique smooth `H^∞`/`C^∞` solution exists on `[0, 1]`. -/
theorem example_3_3_spatial_bump_wellPosed :
    IsHigherOrderHyperbolicOp 1 ex33BumpOp (ex33Aprin ex33BumpA ex33BumpB) ex33BumpBdiff
      (ex33Lam ex33BumpA ex33BumpB) (ex33Dlam (fun _ ↦ -1) (fun _ ↦ 1)) ∧
    MeetsHyperbolicLevi 1 ex33BumpBdiff (ex33Lam ex33BumpA ex33BumpB)
      (ex33Dlam (fun _ ↦ -1) (fun _ ↦ 1)) ∧
    ¬ IsSpatialConst example33BumpSym ∧
    (∀ ξ : CoordinateSpace 1,
      (ex33Lam ex33BumpA ex33BumpB 0 0).coefficient (0, ξ) =
        (ex33Lam ex33BumpA ex33BumpB 1 0).coefficient (0, ξ) ∧
      (ex33Lam ex33BumpA ex33BumpB 1 0).coefficient (0, ξ) =
        (ex33Lam ex33BumpA ex33BumpB 2 0).coefficient (0, ξ)) ∧
    (((ex33Lam ex33BumpA ex33BumpB 0 (1 / 2)).coefficient (0, ex33UnitFreq)) 1 ≠
       ((ex33Lam ex33BumpA ex33BumpB 1 (1 / 2)).coefficient (0, ex33UnitFreq)) 1 ∧
     ((ex33Lam ex33BumpA ex33BumpB 0 (1 / 2)).coefficient (0, ex33UnitFreq)) 1 ≠
       ((ex33Lam ex33BumpA ex33BumpB 2 (1 / 2)).coefficient (0, ex33UnitFreq)) 1 ∧
     ((ex33Lam ex33BumpA ex33BumpB 1 (1 / 2)).coefficient (0, ex33UnitFreq)) 1 ≠
       ((ex33Lam ex33BumpA ex33BumpB 2 (1 / 2)).coefficient (0, ex33UnitFreq)) 1) ∧
    (ex33BumpInit 0 ≠ 0 ∧ example33BumpSchwartz 0 = 1) ∧
    (∃ u : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol 1 ex33BumpOp ex33BumpInit ex33BumpInit_memSmoothSobolev
        (fun _ ↦ 0) (fun _ ↦ memSmoothSobolev_zero) u) ∧
    (∀ u₁ u₂ : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol 1 ex33BumpOp ex33BumpInit ex33BumpInit_memSmoothSobolev
        (fun _ ↦ 0) (fun _ ↦ memSmoothSobolev_zero) u₁ →
      IsHigherOrderSmoothSol 1 ex33BumpOp ex33BumpInit ex33BumpInit_memSmoothSobolev
        (fun _ ↦ 0) (fun _ ↦ memSmoothSobolev_zero) u₂ →
      ∀ t ∈ Icc 0 1, u₁ t = u₂ t) := by
  let a := ex33BumpA
  let b := ex33BumpB
  let a20 : ℝ → Symbol 1 ℂ ℂ 0 := fun _ ↦ example33BumpSym
  let a11 := ex33BumpA11
  let a02 := ex33BumpA02
  let a01 : ℝ → Symbol 1 ℂ ℂ 0 := fun _ ↦ example33BumpSym
  let a10 : ℝ → Symbol 1 ℂ ℂ 0 := fun _ ↦ -example33BumpSym
  let a00 : ℝ → Symbol 1 ℂ ℂ 0 := fun _ ↦ example33BumpSym
  let A := ex33BumpOp
  let Aprin := ex33Aprin a b
  let Bdiff := ex33BumpBdiff
  let lam := ex33Lam a b
  let dlam := ex33Dlam (fun _ ↦ -1) (fun _ ↦ 1)
  let g := ex33BumpInit
  let hg := ex33BumpInit_memSmoothSobolev
  let f : ℝ → 𝓢'(CoordinateSpace 1, ℂ) := fun _ ↦ 0
  let hf : ∀ t, MemSmoothSobolev (f t) := fun _ ↦ memSmoothSobolev_zero
  have ha_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt a (-1) (Icc 0 1) t := fun t _ ↦ by
    have h : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (0 - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    simpa only [sub_zero, zero_sub] using h.hasDerivWithinAt
  have hb_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt b 1 (Icc 0 1) t := fun t _ ↦ by
    have h : HasDerivAt (fun τ : ℝ ↦ 1 + τ) (0 + 1) t :=
      (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
    simpa only [zero_add] using h.hasDerivWithinAt
  have ha20 : ContinuousOnUniform (Icc 0 1) a20 :=
    continuousOnUniform_const (Icc 0 1) isUniform_example33BumpSym
  have ha11_c : ContinuousOn (fun t : ℝ ↦ -(2 - (t : ℂ))) (Icc 0 1) := by fun_prop
  have ha11 : ContinuousOnUniform (Icc 0 1) a11 :=
    (ha20.smul ha11_c).add (continuousOnUniform_const (Icc 0 1) (isUniform_oneSym0.smul I))
  have ha02 : ContinuousOnUniform (Icc 0 1) a02 := ha11.neg.sub ha20
  have hLevi1 : ∀ t ∈ Icc (0 : ℝ) 1,
      a11 t + (1 + (a t : ℂ)) • a20 t - ((-I * ((-1 : ℝ) : ℂ)) • oneSym0 1) = 0 := fun t _ ↦ by
    apply symbol_scalar_ext; intro x ξ
    simp only [a, a11, a20, ex33BumpA, ex33BumpA11, Symbol.coefficient_sub,
      Symbol.coefficient_add, Symbol.coefficient_smul, Symbol.coefficient_zero, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, sub_apply, add_apply, FunLike.coe_smul, smul_eq_mul,
      coefficient_oneSym0, ContinuousLinearMap.id_apply, mul_one, Pi.zero_apply, zero_apply]
    push_cast; ring
  have hex := example_3_3_hyperbolic_and_levi zero_lt_one a (fun _ ↦ -1) b (fun _ ↦ 1)
    continuousOn_const continuousOn_const ha_deriv hb_deriv a02 a11 a20 a01 a10 a00
    ha02 ha11 ha20 ha20 ha20.neg ha20 hLevi1
    (fun t _ ↦ by dsimp [a02, ex33BumpA02]; abel) (fun _ _ ↦ by dsimp [a01, a10]; abel)
  have hnot_sc : ¬ IsSpatialConst example33BumpSym := by
    intro hsc
    have heq := congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L 1)
      (isSpatialConst_iff.mp hsc (EuclideanSpace.single 0 3) 0)
    rw [example33BumpSym_apply_zero, example33BumpSym_apply_three] at heq
    exact zero_ne_one heq
  have hmult3 : ∀ ξ : CoordinateSpace 1,
      (lam 0 0).coefficient (0, ξ) = (lam 1 0).coefficient (0, ξ) ∧
      (lam 1 0).coefficient (0, ξ) = (lam 2 0).coefficient (0, ξ) := fun ξ ↦ by
    simp [lam, ex33Lam, a, b, ex33BumpA, ex33BumpB]
  have hmult1 :
      let ξ₀ : CoordinateSpace 1 := EuclideanSpace.single 0 (1 : ℝ)
      ((lam 0 (1 / 2)).coefficient (0, ξ₀)) 1 ≠ ((lam 1 (1 / 2)).coefficient (0, ξ₀)) 1 ∧
      ((lam 0 (1 / 2)).coefficient (0, ξ₀)) 1 ≠ ((lam 2 (1 / 2)).coefficient (0, ξ₀)) 1 ∧
      ((lam 1 (1 / 2)).coefficient (0, ξ₀)) 1 ≠ ((lam 2 (1 / 2)).coefficient (0, ξ₀)) 1 := by
    dsimp only; simp [lam, ex33Lam, Symbol.coefficient_smul, a, b, ex33BumpA, ex33BumpB]; norm_num
  have hg0_ne : g 0 ≠ 0 := by
    intro hg0
    have happ : ((example33BumpSchwartz : 𝓢'(CoordinateSpace 1, ℂ)) example33BumpSchwartz) = 0 := by
      have h0 : g 0 = (example33BumpSchwartz : 𝓢'(CoordinateSpace 1, ℂ)) := rfl
      rw [← h0, hg0]; simp
    rw [SchwartzMap.toTemperedDistributionCLM_apply_apply (volume : Measure (CoordinateSpace 1))]
      at happ
    have hsq_eq : (fun x : CoordinateSpace 1 ↦
        example33BumpSchwartz x • example33BumpSchwartz x) =
        fun x ↦ ((example33Bump x ^ 2 : ℝ) : ℂ) := funext fun x ↦ by
      rw [example33BumpSchwartz_apply, smul_eq_mul, ← Complex.ofReal_mul, sq]
    rw [hsq_eq, integral_complex_ofReal] at happ
    have hint_pos : 0 < ∫ x : CoordinateSpace 1, example33Bump x ^ 2 := by
      refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : CoordinateSpace 1))
        (example33Bump.continuous.pow 2)
        ((example33Bump.continuous.pow 2).integrable_of_hasCompactSupport
          (by simpa only [sq] using example33Bump.hasCompactSupport.mul_left))
        (fun _ ↦ sq_nonneg _) ?_
      rw [example33Bump.one_of_mem_closedBall (Metric.mem_closedBall_self example33Bump.rIn_pos.le)]
      norm_num
    exact hint_pos.ne' (Complex.ofReal_eq_zero.mp happ)
  have hb0_val : example33BumpSchwartz 0 = 1 := by
    rw [example33BumpSchwartz_apply,
      example33Bump.one_of_mem_closedBall (Metric.mem_closedBall_self example33Bump.rIn_pos.le),
      Complex.ofReal_one]
  have hf_cont : ∀ r : ℝ, ContinuousOn (fun t ↦ (hf t).toBessel r) (Icc 0 1) := fun r ↦ by
    have hzero : (fun t ↦ (hf t).toBessel r) = fun _ ↦ 0 := funext fun t ↦ by
      apply BesselPotentialSpace.ext; dsimp [f]; simp
    rw [hzero]; exact continuousOn_const
  have hwell := main_theo hex.1 hex.2 g hg f hf hf_cont
  exact ⟨hex.1, hex.2, hnot_sc, hmult3, hmult1, ⟨hg0_ne, hb0_val⟩, hwell.1, hwell.2.1⟩

end Example33

/-! ### Section 3: Section 4.2 Third-Order Variable-Multiplicity Examples -/

section Section42

/-- Characteristic roots `(0, a(t)ξ, b(t)ξ)` for Section 4.2 (`m = 3, n = 1`). -/
def sec42Lam (a b : ℝ → ℝ) : ℕ → ℝ → Symbol 1 ℂ ℂ 1
  | 0 => fun _ ↦ 0
  | 1 => fun t ↦ (a t : ℂ) • xiSym 1 0
  | 2 => fun t ↦ (b t : ℂ) • xiSym 1 0
  | _ => fun _ ↦ 0

/-- Time derivatives `(0, a'(t)ξ, b'(t)ξ)` of `sec42Lam a b`. -/
def sec42Dlam (da db : ℝ → ℝ) : ℕ → ℝ → Symbol 1 ℂ ℂ 1
  | 0 => fun _ ↦ 0
  | 1 => fun t ↦ (da t : ℂ) • xiSym 1 0
  | 2 => fun t ↦ (db t : ℂ) • xiSym 1 0
  | _ => fun _ ↦ 0

/-- Principal coefficients `A_{(3 - j)}(t, ξ)` for `D_t^3 - (a+b)D_x D_t^2 + ab D_x^2 D_t`
(repairing the printed `+ a(t)b(t) D_x^3` in line 1410). -/
def sec42Aprin (a b : ℝ → ℝ) : ∀ j : Fin 3, ℝ → Symbol 1 ℂ ℂ ((3 - j.1 : ℕ) : ℝ)
  | 0 => fun _ ↦ 0
  | 1 => fun t ↦ ((-(a t * b t) : ℝ) : ℂ) • xiPowSym 2
  | 2 => fun t ↦ ((a t + b t : ℝ) : ℂ) • xiPowSym 1

/-- **Section 4.2 (`λ = (0, a(t)ξ, b(t)ξ)`, repaired lines 1405–1423)**: under
`a_{1,1} + a(t)a_{2,0} - D_t a(t) = 0` and the repaired conditions `a_{0,2} = 0` and `a_{0,1} = 0`
(since `λ_0 = 0` forces `d_{3,0} = b_1 - b_{(1)}`), both `IsHigherOrderHyperbolicOp` and
`MeetsHyperbolicLevi` hold. -/
theorem section_4_2_zero_root_hyperbolic_and_levi {T : ℝ} (hT : 0 < T)
    (a da b db : ℝ → ℝ) (hda_cont : ContinuousOn da (Icc 0 T))
    (hdb_cont : ContinuousOn db (Icc 0 T))
    (ha_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt a (da t) (Icc 0 T) t)
    (hb_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt b (db t) (Icc 0 T) t)
    (a02 a11 a20 a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0)
    (ha02 : ContinuousOnUniform (Icc 0 T) a02) (ha11 : ContinuousOnUniform (Icc 0 T) a11)
    (ha20 : ContinuousOnUniform (Icc 0 T) a20) (ha01 : ContinuousOnUniform (Icc 0 T) a01)
    (ha10 : ContinuousOnUniform (Icc 0 T) a10) (ha00 : ContinuousOnUniform (Icc 0 T) a00)
    (hLevi1 : ∀ t ∈ Icc 0 T,
      a11 t + (a t : ℂ) • a20 t - ((-I * (da t : ℂ)) • oneSym0 1) = 0)
    (hLevi2 : ∀ t ∈ Icc 0 T, a02 t = 0)
    (hLevi3 : ∀ t ∈ Icc 0 T, a01 t = 0) :
    IsHigherOrderHyperbolicOp T (threeOp (sec42Aprin a b) a02 a11 a20 a01 a10 a00)
      (sec42Aprin a b) (threeBdiff a02 a11 a20 a01 a10 a00) (sec42Lam a b) (sec42Dlam da db) ∧
    MeetsHyperbolicLevi T
      (threeBdiff a02 a11 a20 a01 a10 a00) (sec42Lam a b) (sec42Dlam da db) := by
  have ha_r : ContinuousOn a (Icc 0 T) := fun t ht ↦ (ha_deriv t ht).continuousWithinAt
  have hb_r : ContinuousOn b (Icc 0 T) := fun t ht ↦ (hb_deriv t ht).continuousWithinAt
  have hAprin_c : ∀ j : Fin 3, ContinuousOnUniform (Icc 0 T) (sec42Aprin a b j) := by
    intro j; fin_cases j <;> dsimp only [sec42Aprin]
    · exact continuousOnUniform_zero (Icc 0 T)
    · exact continuousOnUniform_realScalar_xiPowSym (r := fun t ↦ -(a t * b t))
        (ha_r.mul hb_r).neg 2
    · exact continuousOnUniform_realScalar_xiPowSym (r := fun t ↦ a t + b t) (ha_r.add hb_r) 1
  have hHyp : IsHigherOrderHyperbolicOp T (threeOp (sec42Aprin a b) a02 a11 a20 a01 a10 a00)
      (sec42Aprin a b) (threeBdiff a02 a11 a20 a01 a10 a00) (sec42Lam a b) (sec42Dlam da db) := by
    refine isHigherOrderHyperbolicOp_three hT (sec42Aprin a b) hAprin_c ?_
      ha02 ha11 ha20 ha01 ha10 ha00 (sec42Lam a b) (sec42Dlam da db) ?_ ?_ ?_ ?_ ?_
    · intro j t _; fin_cases j <;> dsimp only [sec42Aprin]
      · exact isSpatialConst_zero _
      · exact (isSpatialConst_xiPowSym 2).smul _
      · exact (isSpatialConst_xiPowSym 1).smul _
    · intro k; match k with
      | 0 => exact hasTimeDerivWithinUniform_const (Icc 0 T) Symbol.isUniform_zero
      | 1 => exact hasTimeDerivWithinUniform_realScalar_xiSym hda_cont ha_deriv
      | 2 => exact hasTimeDerivWithinUniform_realScalar_xiSym hdb_cont hb_deriv
      | _ + 3 => exact hasTimeDerivWithinUniform_const (Icc 0 T) Symbol.isUniform_zero
    · intro k t _; match k with
      | 0 | _ + 3 => exact isSpatialConst_zero 1
      | 1 | 2 => exact (isSpatialConst_xiSym 0).smul _
    · intro k t _; match k with
      | 0 | _ + 3 => exact isSpatialConst_zero 1
      | 1 | 2 => exact (isSpatialConst_xiSym 0).smul _
    · intro k t _ x ξ; fin_cases k
      · simp [sec42Lam]
      · simp [sec42Lam, coefficient_real_smul_one, Complex.mul_im]
      · simp [sec42Lam, coefficient_real_smul_one, Complex.mul_im]
    · intro t _ x ξ
      rw [Fin.sum_univ_three, Fin.prod_univ_three]
      simp [sec42Aprin, sec42Lam, Symbol.coefficient_smul, coefficient_real_smul_one]; ring
  refine ⟨hHyp, meetsHyperbolicLevi_of_cor_roots ?_ ?_ ?_⟩
  · intro r hr t _; rcases r with _ | r
    · rfl
    · omega
  · intro i k hki hilast hksub
    have hi2 : i = 2 := Fin.ext (by omega)
    have hk0 : k = 0 := Fin.ext (by omega)
    subst hi2; subst hk0
    have hord : ((0 : Fin 3).1 : ℝ) - ((2 : Fin 3).1 : ℝ) = -2 := by norm_num
    refine ⟨fun t ↦ Symbol.inclusion hord.symm.le
        (weightedXiPowSym (-2) 0 (-2) (by norm_num) (a00 t)),
      (continuousOnUniform_weightedXiPowSym (-2) 0 (-2) (by norm_num) ha00).inclusion
        hord.symm.le, fun t ht ↦ ?_⟩
    apply symbol_scalar_ext; intro x ξ
    rw [(dLastRowSym_three_entries (sec42Lam a b)
      (threeBdiff a02 a11 a20 a01 a10 a00) t).1]
    simp [threeBdiff, sec42Lam, hLevi2 t ht, hLevi3 t ht]
  · intro i k hilast hksub
    have hk1 : k = 1 := Fin.ext (by omega)
    subst hk1
    refine ⟨fun t ↦ weightedXiPowSym (-1) 0 (-1) (by norm_num) (a10 t),
      continuousOnUniform_weightedXiPowSym (-1) 0 (-1) (by norm_num) ha10, fun t ht ↦ ?_⟩
    apply symbol_scalar_ext; intro x ξ
    have h1 := congrArg (fun s : Symbol 1 ℂ ℂ 0 ↦ (s.coefficient (x, ξ)) 1) (hLevi1 t ht)
    simp only [Symbol.coefficient_sub, Symbol.coefficient_add, Symbol.coefficient_smul,
      Symbol.coefficient_zero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, sub_apply, add_apply,
      FunLike.coe_smul, smul_eq_mul, coefficient_oneSym0, ContinuousLinearMap.id_apply, mul_one,
      Pi.zero_apply, zero_apply] at h1
    rw [(dLastRowSym_three_entries (sec42Lam a b)
      (threeBdiff a02 a11 a20 a01 a10 a00) t).2.1]
    simp only [Symbol.coefficient_sub, Symbol.coefficient_add, Symbol.coefficient_smul,
      Symbol.coefficient_inclusion, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, sub_apply,
      add_apply, FunLike.coe_smul, smul_eq_mul, coefficient_mulSym0_one,
      coefficient_normRootSym_one, coefficient_normRootDerivSym_one,
      coefficient_weightedXiPowSym_one, threeBdiff, sec42Lam, sec42Dlam, coefficient_xiSym_one,
      Symbol.coefficient_zero, Pi.zero_apply, zero_apply, zero_mul, zero_add, pow_one, pow_zero,
      mul_one]
    linear_combination (ξ 0 : ℂ) * (((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ) * h1

/-- **Well-posedness of the Section 4.2 zero-root third-order equation** (repaired). -/
theorem section_4_2_zero_root_wellPosed {T : ℝ} (hT : 0 < T)
    (a da b db : ℝ → ℝ) (hda_cont : ContinuousOn da (Icc 0 T))
    (hdb_cont : ContinuousOn db (Icc 0 T))
    (ha_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt a (da t) (Icc 0 T) t)
    (hb_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt b (db t) (Icc 0 T) t)
    (a02 a11 a20 a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0)
    (ha02 : ContinuousOnUniform (Icc 0 T) a02) (ha11 : ContinuousOnUniform (Icc 0 T) a11)
    (ha20 : ContinuousOnUniform (Icc 0 T) a20) (ha01 : ContinuousOnUniform (Icc 0 T) a01)
    (ha10 : ContinuousOnUniform (Icc 0 T) a10) (ha00 : ContinuousOnUniform (Icc 0 T) a00)
    (hLevi1 : ∀ t ∈ Icc 0 T,
      a11 t + (a t : ℂ) • a20 t - ((-I * (da t : ℂ)) • oneSym0 1) = 0)
    (hLevi2 : ∀ t ∈ Icc 0 T, a02 t = 0)
    (hLevi3 : ∀ t ∈ Icc 0 T, a01 t = 0)
    (g : Fin 3 → 𝓢'(CoordinateSpace 1, ℂ)) (hg : ∀ k, MemSmoothSobolev (g k))
    (f : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hf : ∀ t, MemSmoothSobolev (f t))
    (hf_cont : ∀ r : ℝ, ContinuousOn (fun t ↦ (hf t).toBessel r) (Icc 0 T)) :
    (∃ u : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol T (threeOp (sec42Aprin a b) a02 a11 a20 a01 a10 a00) g hg f hf u) ∧
    (∀ u₁ u₂ : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol T
        (threeOp (sec42Aprin a b) a02 a11 a20 a01 a10 a00) g hg f hf u₁ →
      IsHigherOrderSmoothSol T
        (threeOp (sec42Aprin a b) a02 a11 a20 a01 a10 a00) g hg f hf u₂ →
      ∀ t ∈ Icc 0 T, u₁ t = u₂ t) ∧
    ∀ (u : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hu : ∀ t, MemSmoothSobolev (u t)),
      IsHigherOrderSmoothSol T (threeOp (sec42Aprin a b) a02 a11 a20 a01 a10 a00) g hg f hf u →
      ∀ t ∈ Icc 0 T,
        ∃ u_smooth : CoordinateSpace 1 → ℂ,
          ContDiff ℝ ∞ u_smooth ∧ ((hu t).toBessel 0).toLp =ᵐ[volume] u_smooth := by
  have hex := section_4_2_zero_root_hyperbolic_and_levi hT a da b db hda_cont hdb_cont
    ha_deriv hb_deriv a02 a11 a20 a01 a10 a00 ha02 ha11 ha20 ha01 ha10 ha00 hLevi1 hLevi2 hLevi3
  exact main_theo hex.1 hex.2 g hg f hf hf_cont

/-- Split coefficient `a_{2,0}(t, x) = f_coeff(t) + g_coeff(x)` for Section 4.2. -/
abbrev sec42SplitA20 (fCoeff : ℝ → ℂ) (gSym : Symbol 1 ℂ ℂ 0) : ℝ → Symbol 1 ℂ ℂ 0 :=
  fun t ↦ fCoeff t • oneSym0 1 + gSym

/-- **Split `a_{2,0}(t, x) = f_coeff(t) + g_coeff(x)` specialization (lines 1425–1431)**:
when `a_{1,1} + a(t) g_coeff(x) = 0` and `a(t) f_coeff(t) - D_t a(t) = 0` on `[0, T]` (together with
`a_{0,2} = a_{0,1} = 0`), the Section 4.2 zero-root equation is `C^∞` well-posed. -/
theorem section_4_2_zero_root_split_wellPosed {T : ℝ} (hT : 0 < T)
    (a da b db : ℝ → ℝ) (hda_cont : ContinuousOn da (Icc 0 T))
    (hdb_cont : ContinuousOn db (Icc 0 T))
    (ha_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt a (da t) (Icc 0 T) t)
    (hb_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt b (db t) (Icc 0 T) t)
    (fCoeff : ℝ → ℂ) (hfCoeff : ContinuousOn fCoeff (Icc 0 T))
    (gSym : Symbol 1 ℂ ℂ 0) (hgSym : gSym.IsUniform)
    (a02 a11 a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0)
    (ha02 : ContinuousOnUniform (Icc 0 T) a02) (ha11 : ContinuousOnUniform (Icc 0 T) a11)
    (ha01 : ContinuousOnUniform (Icc 0 T) a01) (ha10 : ContinuousOnUniform (Icc 0 T) a10)
    (ha00 : ContinuousOnUniform (Icc 0 T) a00)
    (hSplit1 : ∀ t ∈ Icc 0 T, a11 t + (a t : ℂ) • gSym = 0)
    (hSplit2 : ∀ t ∈ Icc 0 T, (a t : ℂ) * fCoeff t - (-I * (da t : ℂ)) = 0)
    (hLevi2 : ∀ t ∈ Icc 0 T, a02 t = 0)
    (hLevi3 : ∀ t ∈ Icc 0 T, a01 t = 0)
    (g : Fin 3 → 𝓢'(CoordinateSpace 1, ℂ)) (hg : ∀ k, MemSmoothSobolev (g k))
    (f : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hf : ∀ t, MemSmoothSobolev (f t))
    (hf_cont : ∀ r : ℝ, ContinuousOn (fun t ↦ (hf t).toBessel r) (Icc 0 T)) :
    (∃ u : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol T
        (threeOp (sec42Aprin a b) a02 a11 (sec42SplitA20 fCoeff gSym) a01 a10 a00)
        g hg f hf u) ∧
    (∀ u₁ u₂ : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol T
        (threeOp (sec42Aprin a b) a02 a11 (sec42SplitA20 fCoeff gSym) a01 a10 a00)
        g hg f hf u₁ →
      IsHigherOrderSmoothSol T
        (threeOp (sec42Aprin a b) a02 a11 (sec42SplitA20 fCoeff gSym) a01 a10 a00)
        g hg f hf u₂ →
      ∀ t ∈ Icc 0 T, u₁ t = u₂ t) := by
  let a20 := sec42SplitA20 fCoeff gSym
  have ha20 : ContinuousOnUniform (Icc 0 T) a20 :=
    ((continuousOnUniform_const (Icc 0 T) isUniform_oneSym0).smul hfCoeff).add
      (continuousOnUniform_const (Icc 0 T) hgSym)
  have hLevi1 : ∀ t ∈ Icc 0 T,
      a11 t + (a t : ℂ) • a20 t - ((-I * (da t : ℂ)) • oneSym0 1) = 0 := fun t ht ↦ by
    apply symbol_scalar_ext; intro x ξ
    have hs1 := congrArg (fun s : Symbol 1 ℂ ℂ 0 ↦ (s.coefficient (x, ξ)) 1) (hSplit1 t ht)
    simp only [Symbol.coefficient_add, Symbol.coefficient_smul, Symbol.coefficient_zero,
      Pi.add_apply, Pi.smul_apply, add_apply, FunLike.coe_smul, smul_eq_mul, Pi.zero_apply,
      zero_apply] at hs1
    simp only [a20, sec42SplitA20, Symbol.coefficient_sub, Symbol.coefficient_add,
      Symbol.coefficient_smul, Symbol.coefficient_zero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      sub_apply, add_apply, FunLike.coe_smul, smul_eq_mul, coefficient_oneSym0,
      ContinuousLinearMap.id_apply, mul_one, Pi.zero_apply, zero_apply]
    linear_combination hs1 + hSplit2 t ht
  have hwell := section_4_2_zero_root_wellPosed hT a da b db hda_cont hdb_cont ha_deriv hb_deriv
    a02 a11 a20 a01 a10 a00 ha02 ha11 ha20 ha01 ha10 ha00 hLevi1 hLevi2 hLevi3 g hg f hf hf_cont
  exact ⟨hwell.1, hwell.2.1⟩

private theorem hasDerivWithinAt_cos_Icc (T : ℝ) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt Real.cos (-Real.sin t) (Icc 0 T) t :=
  fun t _ ↦ (Real.hasDerivAt_cos t).hasDerivWithinAt

private theorem hasDerivWithinAt_one_add_sin_sq_Icc (T : ℝ) :
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun τ ↦ 1 + Real.sin τ ^ 2) (2 * Real.sin t * Real.cos t) (Icc 0 T) t :=
  fun t _ ↦ by
    have h := (hasDerivAt_const t (1 : ℝ)).add ((Real.hasDerivAt_sin t).pow 2)
    convert h.hasDerivWithinAt using 1
    norm_num

/-- **Example 4.4 (lines 1432–1455)**: characteristic roots `ξ, cos(t)ξ, (1 + sin²(t))ξ` under
the Levi conditions `a_{1,1} + (1 + cos t) a_{2,0} = i sin t`, `a_{0,2} + a_{1,1} + a_{2,0} = 0`,
and `a_{0,1} + a_{1,0} = 0`. -/
theorem example_4_3_hyperbolic_and_levi {T : ℝ} (hT : 0 < T)
    (a02 a11 a20 a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0)
    (ha02 : ContinuousOnUniform (Icc 0 T) a02) (ha11 : ContinuousOnUniform (Icc 0 T) a11)
    (ha20 : ContinuousOnUniform (Icc 0 T) a20) (ha01 : ContinuousOnUniform (Icc 0 T) a01)
    (ha10 : ContinuousOnUniform (Icc 0 T) a10) (ha00 : ContinuousOnUniform (Icc 0 T) a00)
    (hLevi1 : ∀ t ∈ Icc 0 T,
      a11 t + (1 + (Real.cos t : ℂ)) • a20 t = (I * (Real.sin t : ℂ)) • oneSym0 1)
    (hLevi2 : ∀ t ∈ Icc 0 T, a02 t + a11 t + a20 t = 0)
    (hLevi3 : ∀ t ∈ Icc 0 T, a01 t + a10 t = 0) :
    IsHigherOrderHyperbolicOp T
      (threeOp (ex33Aprin Real.cos (fun t ↦ 1 + Real.sin t ^ 2)) a02 a11 a20 a01 a10 a00)
      (ex33Aprin Real.cos (fun t ↦ 1 + Real.sin t ^ 2))
      (threeBdiff a02 a11 a20 a01 a10 a00)
      (ex33Lam Real.cos (fun t ↦ 1 + Real.sin t ^ 2))
      (ex33Dlam (fun t ↦ -Real.sin t) (fun t ↦ 2 * Real.sin t * Real.cos t)) ∧
    MeetsHyperbolicLevi T (threeBdiff a02 a11 a20 a01 a10 a00)
      (ex33Lam Real.cos (fun t ↦ 1 + Real.sin t ^ 2))
      (ex33Dlam (fun t ↦ -Real.sin t) (fun t ↦ 2 * Real.sin t * Real.cos t)) := by
  have hL1 : ∀ t ∈ Icc 0 T,
      a11 t + (1 + (Real.cos t : ℂ)) • a20 t -
        ((-I * ((-Real.sin t : ℝ) : ℂ)) • oneSym0 1) = 0 := fun t ht ↦ by
    rw [hLevi1 t ht]; simp [Complex.ofReal_neg]
  exact example_3_3_hyperbolic_and_levi hT Real.cos (fun t ↦ -Real.sin t)
    (fun t ↦ 1 + Real.sin t ^ 2) (fun t ↦ 2 * Real.sin t * Real.cos t)
    Real.continuous_sin.neg.continuousOn
    ((continuous_const.mul Real.continuous_sin).mul Real.continuous_cos).continuousOn
    (hasDerivWithinAt_cos_Icc T) (hasDerivWithinAt_one_add_sin_sq_Icc T)
    a02 a11 a20 a01 a10 a00 ha02 ha11 ha20 ha01 ha10 ha00 hL1 hLevi2 hLevi3

/-- **Well-posedness of Example 4.4** (`ξ, cos(t)ξ, (1 + sin²(t))ξ`). -/
theorem example_4_3_wellPosed {T : ℝ} (hT : 0 < T)
    (a02 a11 a20 a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0)
    (ha02 : ContinuousOnUniform (Icc 0 T) a02) (ha11 : ContinuousOnUniform (Icc 0 T) a11)
    (ha20 : ContinuousOnUniform (Icc 0 T) a20) (ha01 : ContinuousOnUniform (Icc 0 T) a01)
    (ha10 : ContinuousOnUniform (Icc 0 T) a10) (ha00 : ContinuousOnUniform (Icc 0 T) a00)
    (hLevi1 : ∀ t ∈ Icc 0 T,
      a11 t + (1 + (Real.cos t : ℂ)) • a20 t = (I * (Real.sin t : ℂ)) • oneSym0 1)
    (hLevi2 : ∀ t ∈ Icc 0 T, a02 t + a11 t + a20 t = 0)
    (hLevi3 : ∀ t ∈ Icc 0 T, a01 t + a10 t = 0)
    (g : Fin 3 → 𝓢'(CoordinateSpace 1, ℂ)) (hg : ∀ k, MemSmoothSobolev (g k))
    (f : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hf : ∀ t, MemSmoothSobolev (f t))
    (hf_cont : ∀ r : ℝ, ContinuousOn (fun t ↦ (hf t).toBessel r) (Icc 0 T)) :
    (∃ u : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol T
        (threeOp (ex33Aprin Real.cos (fun t ↦ 1 + Real.sin t ^ 2)) a02 a11 a20 a01 a10 a00)
        g hg f hf u) ∧
    (∀ u₁ u₂ : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol T
        (threeOp (ex33Aprin Real.cos (fun t ↦ 1 + Real.sin t ^ 2)) a02 a11 a20 a01 a10 a00)
        g hg f hf u₁ →
      IsHigherOrderSmoothSol T
        (threeOp (ex33Aprin Real.cos (fun t ↦ 1 + Real.sin t ^ 2)) a02 a11 a20 a01 a10 a00)
        g hg f hf u₂ →
      ∀ t ∈ Icc 0 T, u₁ t = u₂ t) ∧
    ∀ (u : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hu : ∀ t, MemSmoothSobolev (u t)),
      IsHigherOrderSmoothSol T
        (threeOp (ex33Aprin Real.cos (fun t ↦ 1 + Real.sin t ^ 2)) a02 a11 a20 a01 a10 a00)
        g hg f hf u →
      ∀ t ∈ Icc 0 T,
        ∃ u_smooth : CoordinateSpace 1 → ℂ,
          ContDiff ℝ ∞ u_smooth ∧ ((hu t).toBessel 0).toLp =ᵐ[volume] u_smooth := by
  have hex := example_4_3_hyperbolic_and_levi hT a02 a11 a20 a01 a10 a00
    ha02 ha11 ha20 ha01 ha10 ha00 hLevi1 hLevi2 hLevi3
  exact main_theo hex.1 hex.2 g hg f hf hf_cont

/-- Time-dependent coefficient `a_{2,0}(t) = i sin(t) / (1 + cos(t))` for Example 4.4. -/
abbrev ex43TimeDepA20 : ℝ → Symbol 1 ℂ ℂ 0 :=
  fun t ↦ (I * (Real.sin t / (1 + Real.cos t) : ℝ) : ℂ) • oneSym0 1

/-- Time-dependent coefficient `a_{0,2}(t) = -a_{2,0}(t)` for Example 4.4. -/
abbrev ex43TimeDepA02 : ℝ → Symbol 1 ℂ ℂ 0 := fun t ↦ -ex43TimeDepA20 t

/-- **Explicit time-dependent specialization of Example 4.4 (lines 1456–1460)**: when
`1 + cos(t) ≠ 0` on `[0, T]`, choosing `a_{1,1} = 0`, `a_{2,0}(t) = i sin(t) / (1 + cos(t))`,
`a_{0,2}(t) = -a_{2,0}(t)`, and `a_{0,1} = a_{1,0} = 0` yields `C^∞` well-posedness. -/
theorem example_4_3_timeDep_wellPosed {T : ℝ} (hT : 0 < T)
    (hcos : ∀ t ∈ Icc 0 T, 1 + Real.cos t ≠ 0)
    (a00 : ℝ → Symbol 1 ℂ ℂ 0) (ha00 : ContinuousOnUniform (Icc 0 T) a00)
    (g : Fin 3 → 𝓢'(CoordinateSpace 1, ℂ)) (hg : ∀ k, MemSmoothSobolev (g k))
    (f : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hf : ∀ t, MemSmoothSobolev (f t))
    (hf_cont : ∀ r : ℝ, ContinuousOn (fun t ↦ (hf t).toBessel r) (Icc 0 T)) :
    (∃ u : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol T
        (threeOp (ex33Aprin Real.cos (fun t ↦ 1 + Real.sin t ^ 2))
          ex43TimeDepA02 (fun _ ↦ 0) ex43TimeDepA20 (fun _ ↦ 0) (fun _ ↦ 0) a00)
        g hg f hf u) ∧
    (∀ u₁ u₂ : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol T
        (threeOp (ex33Aprin Real.cos (fun t ↦ 1 + Real.sin t ^ 2))
          ex43TimeDepA02 (fun _ ↦ 0) ex43TimeDepA20 (fun _ ↦ 0) (fun _ ↦ 0) a00)
        g hg f hf u₁ →
      IsHigherOrderSmoothSol T
        (threeOp (ex33Aprin Real.cos (fun t ↦ 1 + Real.sin t ^ 2))
          ex43TimeDepA02 (fun _ ↦ 0) ex43TimeDepA20 (fun _ ↦ 0) (fun _ ↦ 0) a00)
        g hg f hf u₂ →
      ∀ t ∈ Icc 0 T, u₁ t = u₂ t) := by
  let a20 := ex43TimeDepA20
  let a02 := ex43TimeDepA02
  have hratio_cont : ContinuousOn (fun t ↦ Real.sin t / (1 + Real.cos t)) (Icc 0 T) :=
    Real.continuous_sin.continuousOn.div₀
      (continuousOn_const.add Real.continuous_cos.continuousOn) hcos
  have hc_cont : ContinuousOn (fun t ↦ I * ((Real.sin t / (1 + Real.cos t) : ℝ) : ℂ)) (Icc 0 T) :=
    continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hratio_cont)
  have ha20 : ContinuousOnUniform (Icc 0 T) a20 :=
    (continuousOnUniform_const (Icc 0 T) isUniform_oneSym0).smul hc_cont
  have hL1 : ∀ t ∈ Icc 0 T,
      (0 : Symbol 1 ℂ ℂ 0) + (1 + (Real.cos t : ℂ)) • a20 t =
        (I * (Real.sin t : ℂ)) • oneSym0 1 := fun t ht ↦ by
    apply symbol_scalar_ext; intro x ξ
    have hne : (1 + (Real.cos t : ℂ)) ≠ 0 := by exact_mod_cast hcos t ht
    simp only [a20, ex43TimeDepA20, Symbol.coefficient_smul, Pi.smul_apply, FunLike.coe_smul,
      smul_eq_mul, coefficient_oneSym0, ContinuousLinearMap.id_apply, mul_one, zero_add,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one]
    field_simp [hne]
  have hwell := example_4_3_wellPosed hT a02 (fun _ ↦ 0) a20 (fun _ ↦ 0) (fun _ ↦ 0) a00
    ha20.neg (continuousOnUniform_zero _) ha20 (continuousOnUniform_zero _)
    (continuousOnUniform_zero _) ha00 hL1
    (fun t _ ↦ by dsimp [a02, ex43TimeDepA02]; abel) (fun _ _ ↦ add_zero 0) g hg f hf hf_cont
  exact ⟨hwell.1, hwell.2.1⟩

end Section42

/-! ### Section 4: Section 4.3 Fourth-Order Example (Example 4.5) -/

section Example44

/-- Characteristic roots `(ξ, -ξ, s(t)ξ, -s(t)ξ)` for Example 4.5 (`m = 4, n = 1`,
where `s(t) = √a(t)` is `C¹([0, T], ℝ)`). -/
def ex44Lam (s : ℝ → ℝ) : ℕ → ℝ → Symbol 1 ℂ ℂ 1
  | 0 => fun _ ↦ xiSym 1 0
  | 1 => fun _ ↦ -xiSym 1 0
  | 2 => fun t ↦ (s t : ℂ) • xiSym 1 0
  | 3 => fun t ↦ -((s t : ℂ) • xiSym 1 0)
  | _ => fun _ ↦ 0

/-- Time derivatives `(0, 0, s'(t)ξ, -s'(t)ξ)` of `ex44Lam s`. -/
def ex44Dlam (ds : ℝ → ℝ) : ℕ → ℝ → Symbol 1 ℂ ℂ 1
  | 0 => fun _ ↦ 0
  | 1 => fun _ ↦ 0
  | 2 => fun t ↦ (ds t : ℂ) • xiSym 1 0
  | 3 => fun t ↦ -((ds t : ℂ) • xiSym 1 0)
  | _ => fun _ ↦ 0

/-- Principal coefficients `A_{(4 - j)}(t, ξ)` for `D_t^4 - (s(t)^2 + 1) D_x^2 D_t^2 +
s(t)^2 D_x^4`. -/
def ex44Aprin (s : ℝ → ℝ) : ∀ j : Fin 4, ℝ → Symbol 1 ℂ ℂ ((4 - j.1 : ℕ) : ℝ)
  | 0 => fun t ↦ ((-(s t ^ 2) : ℝ) : ℂ) • xiPowSym 4
  | 1 => fun _ ↦ 0
  | 2 => fun t ↦ ((s t ^ 2 + 1 : ℝ) : ℂ) • xiPowSym 2
  | 3 => fun _ ↦ 0

/-- Full fourth-order operator symbols `A_{4 - j}(t, x, D_x)` for Example 4.5 with
all lower-order coefficients `a_{p, q}` (lines 1480–1485). -/
def ex44Op (s : ℝ → ℝ)
    (a03 a02 a01 a00 a13 a12 a11 a10 a21 a20 a31 a30 : ℝ → Symbol 1 ℂ ℂ 0) :
    ∀ j : Fin 4, ℝ → Symbol 1 ℂ ℂ ((4 - j.1 : ℕ) : ℝ)
  | 0, t => ex44Aprin s 0 t + lowerOrderTerm (0 : Fin 4) 3 (by decide) (a03 t) +
      lowerOrderTerm (0 : Fin 4) 2 (by decide) (a02 t) +
      lowerOrderTerm (0 : Fin 4) 1 (by decide) (a01 t) +
      lowerOrderTerm (0 : Fin 4) 0 (by decide) (a00 t)
  | 1, t => ex44Aprin s 1 t + lowerOrderTerm (1 : Fin 4) 3 (by decide) (a13 t) +
      lowerOrderTerm (1 : Fin 4) 2 (by decide) (a12 t) +
      lowerOrderTerm (1 : Fin 4) 1 (by decide) (a11 t) +
      lowerOrderTerm (1 : Fin 4) 0 (by decide) (a10 t)
  | 2, t => ex44Aprin s 2 t + lowerOrderTerm (2 : Fin 4) 1 (by decide) (a21 t) +
      lowerOrderTerm (2 : Fin 4) 0 (by decide) (a20 t)
  | 3, t => ex44Aprin s 3 t + lowerOrderTerm (3 : Fin 4) 1 (by decide) (a31 t) +
      lowerOrderTerm (3 : Fin 4) 0 (by decide) (a30 t)

/-- Order-`0` reduced lower-order symbols `b_j - b_{(j)}` for Example 4.5 when
`a_{1,3} = a_{3,1} = 0`. -/
def ex44Bdiff (a03 a02 a01 a00 a12 a11 a10 a21 a20 a30 : ℝ → Symbol 1 ℂ ℂ 0) :
    Fin 4 → ℝ → Symbol 1 ℂ ℂ 0
  | 0, t => weightedXiPowSym 0 3 (-3) (by norm_num) (a03 t) +
      weightedXiPowSym 0 2 (-3) (by norm_num) (a02 t) +
      weightedXiPowSym 0 1 (-3) (by norm_num) (a01 t) +
      weightedXiPowSym 0 0 (-3) (by norm_num) (a00 t)
  | 1, t => weightedXiPowSym 0 2 (-2) (by norm_num) (a12 t) +
      weightedXiPowSym 0 1 (-2) (by norm_num) (a11 t) +
      weightedXiPowSym 0 0 (-2) (by norm_num) (a10 t)
  | 2, t => weightedXiPowSym 0 1 (-1) (by norm_num) (a21 t) +
      weightedXiPowSym 0 0 (-1) (by norm_num) (a20 t)
  | 3, t => a30 t

private theorem isHigherOrderHyperbolicOp_ex44 {T : ℝ} (hT : 0 < T)
    {s ds : ℝ → ℝ} (hds_cont : ContinuousOn ds (Icc 0 T))
    (hs_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt s (ds t) (Icc 0 T) t)
    {a03 a02 a01 a00 a13 a12 a11 a10 a21 a20 a31 a30 : ℝ → Symbol 1 ℂ ℂ 0}
    (ha03 : ContinuousOnUniform (Icc 0 T) a03) (ha02 : ContinuousOnUniform (Icc 0 T) a02)
    (ha01 : ContinuousOnUniform (Icc 0 T) a01) (ha00 : ContinuousOnUniform (Icc 0 T) a00)
    (ha13 : ContinuousOnUniform (Icc 0 T) a13) (ha12 : ContinuousOnUniform (Icc 0 T) a12)
    (ha11 : ContinuousOnUniform (Icc 0 T) a11) (ha10 : ContinuousOnUniform (Icc 0 T) a10)
    (ha21 : ContinuousOnUniform (Icc 0 T) a21) (ha20 : ContinuousOnUniform (Icc 0 T) a20)
    (ha31 : ContinuousOnUniform (Icc 0 T) a31) (ha30 : ContinuousOnUniform (Icc 0 T) a30)
    (ha13_zero : ∀ t ∈ Icc 0 T, a13 t = 0) (ha31_zero : ∀ t ∈ Icc 0 T, a31 t = 0) :
    IsHigherOrderHyperbolicOp T
      (ex44Op s a03 a02 a01 a00 a13 a12 a11 a10 a21 a20 a31 a30) (ex44Aprin s)
      (ex44Bdiff a03 a02 a01 a00 a12 a11 a10 a21 a20 a30) (ex44Lam s) (ex44Dlam ds) := by
  have hs_r : ContinuousOn s (Icc 0 T) := fun t ht ↦ (hs_deriv t ht).continuousWithinAt
  have hAprin_cont : ∀ j : Fin 4, ContinuousOnUniform (Icc 0 T) (ex44Aprin s j) := by
    intro j; fin_cases j <;> dsimp only [ex44Aprin]
    · exact continuousOnUniform_realScalar_xiPowSym (r := fun t ↦ -(s t ^ 2)) (hs_r.pow 2).neg 4
    · exact continuousOnUniform_zero (Icc 0 T)
    · exact continuousOnUniform_realScalar_xiPowSym (r := fun t ↦ s t ^ 2 + 1)
        ((hs_r.pow 2).add continuousOn_const) 2
    · exact continuousOnUniform_zero (Icc 0 T)
  have hA_cont : ∀ j : Fin 4, ContinuousOnUniform (Icc 0 T)
      (ex44Op s a03 a02 a01 a00 a13 a12 a11 a10 a21 a20 a31 a30 j) := by
    intro j; fin_cases j
    · exact ((((hAprin_cont 0).add (continuousOnUniform_lowerOrderTerm 0 3 _ ha03)).add
        (continuousOnUniform_lowerOrderTerm 0 2 _ ha02)).add
        (continuousOnUniform_lowerOrderTerm 0 1 _ ha01)).add
        (continuousOnUniform_lowerOrderTerm 0 0 _ ha00)
    · exact ((((hAprin_cont 1).add (continuousOnUniform_lowerOrderTerm 1 3 _ ha13)).add
        (continuousOnUniform_lowerOrderTerm 1 2 _ ha12)).add
        (continuousOnUniform_lowerOrderTerm 1 1 _ ha11)).add
        (continuousOnUniform_lowerOrderTerm 1 0 _ ha10)
    · exact ((hAprin_cont 2).add (continuousOnUniform_lowerOrderTerm 2 1 _ ha21)).add
        (continuousOnUniform_lowerOrderTerm 2 0 _ ha20)
    · exact ((hAprin_cont 3).add (continuousOnUniform_lowerOrderTerm 3 1 _ ha31)).add
        (continuousOnUniform_lowerOrderTerm 3 0 _ ha30)
  have hB_cont : ∀ j : Fin 4, ContinuousOnUniform (Icc 0 T)
      (ex44Bdiff a03 a02 a01 a00 a12 a11 a10 a21 a20 a30 j) := by
    intro j; fin_cases j
    · exact (((continuousOnUniform_weightedXiPowSym 0 3 (-3) _ ha03).add
        (continuousOnUniform_weightedXiPowSym 0 2 (-3) _ ha02)).add
        (continuousOnUniform_weightedXiPowSym 0 1 (-3) _ ha01)).add
        (continuousOnUniform_weightedXiPowSym 0 0 (-3) _ ha00)
    · exact ((continuousOnUniform_weightedXiPowSym 0 2 (-2) _ ha12).add
        (continuousOnUniform_weightedXiPowSym 0 1 (-2) _ ha11)).add
        (continuousOnUniform_weightedXiPowSym 0 0 (-2) _ ha10)
    · exact (continuousOnUniform_weightedXiPowSym 0 1 (-1) _ ha21).add
        (continuousOnUniform_weightedXiPowSym 0 0 (-1) _ ha20)
    · exact ha30
  rw [isHigherOrderHyperbolicOp_iff]
  refine ⟨hT, le_rfl, by norm_num, hA_cont, hAprin_cont, ?_, hB_cont, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j t _; fin_cases j <;> dsimp only [ex44Aprin]
    · exact (isSpatialConst_xiPowSym 4).smul _
    · exact isSpatialConst_zero _
    · exact (isSpatialConst_xiPowSym 2).smul _
    · exact isSpatialConst_zero _
  · intro j t ht; apply symbol_scalar_ext; intro x ξ
    fin_cases j
    · simp [ex44Op, ex44Bdiff]; norm_num [Real.rpow_zero]; ring
    · simp [ex44Op, ex44Bdiff, ha13_zero t ht]; norm_num [Real.rpow_zero]; ring
    · simp [ex44Op, ex44Bdiff]; norm_num [Real.rpow_zero]; ring
    · simp [ex44Op, ex44Bdiff, ha31_zero t ht]; norm_num [Real.rpow_zero]
  · intro k; match k with
    | 0 => exact hasTimeDerivWithinUniform_const (Icc 0 T) (isUniform_xiSym 0)
    | 1 => exact hasTimeDerivWithinUniform_const (Icc 0 T) (isSpatialConst_xiSym 0).neg.isUniform
    | 2 => exact hasTimeDerivWithinUniform_realScalar_xiSym hds_cont hs_deriv
    | 3 => exact (hasTimeDerivWithinUniform_realScalar_xiSym hds_cont hs_deriv).neg
    | _ + 4 => exact hasTimeDerivWithinUniform_const (Icc 0 T) Symbol.isUniform_zero
  · intro k t _; match k with
    | 0 => exact isSpatialConst_xiSym 0
    | 1 => exact (isSpatialConst_xiSym 0).neg
    | 2 => exact (isSpatialConst_xiSym 0).smul _
    | 3 => exact ((isSpatialConst_xiSym 0).smul _).neg
    | _ + 4 => exact isSpatialConst_zero 1
  · intro k t _; match k with
    | 0 | 1 | _ + 4 => exact isSpatialConst_zero 1
    | 2 => exact (isSpatialConst_xiSym 0).smul _
    | 3 => exact ((isSpatialConst_xiSym 0).smul _).neg
  · intro k t _ x ξ; fin_cases k
    · simp [ex44Lam]
    · simp [ex44Lam]
    · simp [ex44Lam, coefficient_real_smul_one, Complex.mul_im]
    · simp [ex44Lam, coefficient_real_smul_one, Complex.mul_im]
  · intro t _ x ξ
    rw [Fin.sum_univ_four, Fin.prod_univ_four]
    simp [ex44Aprin, ex44Lam, Symbol.coefficient_smul, coefficient_real_smul_one]; ring

/-- **Example 4.5 (lines 356–369 & 1465–1529)**: fourth-order hyperbolic operator
with characteristic roots `ξ, -ξ, s(t)ξ, -s(t)ξ` (`s(t) = √a(t)` of class `C¹([0, T], ℝ)`) and
lower-order coefficients satisfying lines 1522–1527 fulfills `IsHigherOrderHyperbolicOp` and
`MeetsHyperbolicLevi`. -/
theorem example_4_4_hyperbolic_and_levi {T : ℝ} (hT : 0 < T)
    (s ds : ℝ → ℝ) (hds_cont : ContinuousOn ds (Icc 0 T))
    (hs_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt s (ds t) (Icc 0 T) t)
    (a03 a02 a01 a00 a13 a12 a11 a10 a21 a20 a31 a30 : ℝ → Symbol 1 ℂ ℂ 0)
    (ha03 : ContinuousOnUniform (Icc 0 T) a03) (ha02 : ContinuousOnUniform (Icc 0 T) a02)
    (ha01 : ContinuousOnUniform (Icc 0 T) a01) (ha00 : ContinuousOnUniform (Icc 0 T) a00)
    (ha13 : ContinuousOnUniform (Icc 0 T) a13) (ha12 : ContinuousOnUniform (Icc 0 T) a12)
    (ha11 : ContinuousOnUniform (Icc 0 T) a11) (ha10 : ContinuousOnUniform (Icc 0 T) a10)
    (ha21 : ContinuousOnUniform (Icc 0 T) a21) (ha20 : ContinuousOnUniform (Icc 0 T) a20)
    (ha31 : ContinuousOnUniform (Icc 0 T) a31) (ha30 : ContinuousOnUniform (Icc 0 T) a30)
    (ha13_zero : ∀ t ∈ Icc 0 T, a13 t = 0) (ha31_zero : ∀ t ∈ Icc 0 T, a31 t = 0)
    (ha11_zero : ∀ t ∈ Icc 0 T, a11 t = 0)
    (hLevi1 : ∀ t ∈ Icc 0 T,
      a21 t + (s t : ℂ) • a30 t = (-I * (ds t : ℂ)) • oneSym0 1)
    (hLevi2 : ∀ t ∈ Icc 0 T, a12 t + a30 t = 0)
    (hLevi3 : ∀ t ∈ Icc 0 T, a21 t + a03 t = 0)
    (hLevi4 : ∀ t ∈ Icc 0 T, a02 t + a20 t = 0)
    (hLevi5 : ∀ t ∈ Icc 0 T, a01 t + a10 t = 0) :
    IsHigherOrderHyperbolicOp T
      (ex44Op s a03 a02 a01 a00 a13 a12 a11 a10 a21 a20 a31 a30) (ex44Aprin s)
      (ex44Bdiff a03 a02 a01 a00 a12 a11 a10 a21 a20 a30) (ex44Lam s) (ex44Dlam ds) ∧
    MeetsHyperbolicLevi T
      (ex44Bdiff a03 a02 a01 a00 a12 a11 a10 a21 a20 a30) (ex44Lam s) (ex44Dlam ds) := by
  refine ⟨isHigherOrderHyperbolicOp_ex44 hT hds_cont hs_deriv ha03 ha02 ha01 ha00
    ha13 ha12 ha11 ha10 ha21 ha20 ha31 ha30 ha13_zero ha31_zero, ?_⟩
  refine meetsHyperbolicLevi_of_cor_roots ?_ ?_ ?_
  · intro r hr t _; rcases r with _ | _ | r <;> [rfl; rfl; omega]
  · intro i k hki hilast hksub
    have hi3 : i = 3 := Fin.ext (by omega)
    subst hi3
    have hk_cases : k = 0 ∨ k = 1 := by
      rcases k with ⟨kv, hkv⟩
      have h01 : kv = 0 ∨ kv = 1 := by change kv + 2 < 4 at hksub; omega
      rcases h01 with rfl | rfl <;> [left; right] <;> rfl
    rcases hk_cases with rfl | rfl
    · have hord : ((0 : Fin 4).1 : ℝ) - ((3 : Fin 4).1 : ℝ) = -3 := by norm_num
      refine ⟨fun t ↦ Symbol.inclusion hord.symm.le
          (weightedXiPowSym (-3) 0 (-3) (by norm_num) (a00 t)),
        (continuousOnUniform_weightedXiPowSym (-3) 0 (-3) (by norm_num) ha00).inclusion
          hord.symm.le, fun t ht ↦ ?_⟩
      apply symbol_scalar_ext; intro x ξ
      have h2 := congrArg (fun u : Symbol 1 ℂ ℂ 0 ↦ (u.coefficient (x, ξ)) 1) (hLevi2 t ht)
      have h3 := congrArg (fun u : Symbol 1 ℂ ℂ 0 ↦ (u.coefficient (x, ξ)) 1) (hLevi3 t ht)
      have h4 := congrArg (fun u : Symbol 1 ℂ ℂ 0 ↦ (u.coefficient (x, ξ)) 1) (hLevi4 t ht)
      have h5 := congrArg (fun u : Symbol 1 ℂ ℂ 0 ↦ (u.coefficient (x, ξ)) 1) (hLevi5 t ht)
      simp only [Symbol.coefficient_add, Symbol.coefficient_zero, Pi.add_apply, add_apply,
        Pi.zero_apply, zero_apply] at h2 h3 h4 h5
      rw [(dLastRowSym_four_entries (ex44Lam s)
        (ex44Bdiff a03 a02 a01 a00 a12 a11 a10 a21 a20 a30) t).1]
      simp only [Symbol.coefficient_add, Symbol.coefficient_inclusion, Pi.add_apply, add_apply,
        coefficient_mulSym0_one, coefficient_sqSym0_one, coefficient_cubeSym0_one,
        coefficient_normRootSym_one, coefficient_weightedXiPowSym_one, ex44Bdiff, ex44Lam,
        coefficient_xiSym_one, ha11_zero t ht, Symbol.coefficient_zero, Pi.zero_apply,
        zero_apply, zero_mul, pow_zero, mul_one, pow_one, add_zero]
      have h11 := jb_neg1_sq ξ
      have h12 := jb_neg2_mul_neg1 ξ
      have hcu : (((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ) ^ 3 =
          (((1 + ‖ξ‖ ^ 2) ^ ((-3 : ℝ) / 2) : ℝ) : ℂ) := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq, h11, h12]
      linear_combination (ξ 0 : ℂ) ^ 3 * (((1 + ‖ξ‖ ^ 2) ^ ((-3 : ℝ) / 2) : ℝ) : ℂ) * (h2 + h3) +
        (ξ 0 : ℂ) ^ 2 * (((1 + ‖ξ‖ ^ 2) ^ ((-3 : ℝ) / 2) : ℝ) : ℂ) * h4 +
        (ξ 0 : ℂ) * (((1 + ‖ξ‖ ^ 2) ^ ((-3 : ℝ) / 2) : ℝ) : ℂ) * h5 +
        (((a12 t).coefficient (x, ξ)) 1 * (ξ 0 : ℂ) ^ 3 +
          ((a10 t).coefficient (x, ξ)) 1 * (ξ 0 : ℂ)) * h12 +
        (((a21 t).coefficient (x, ξ)) 1 * (ξ 0 : ℂ) ^ 3 +
          ((a20 t).coefficient (x, ξ)) 1 * (ξ 0 : ℂ) ^ 2 +
          ((a30 t).coefficient (x, ξ)) 1 * (ξ 0 : ℂ) ^ 3) * hcu
    · have hord : ((1 : Fin 4).1 : ℝ) - ((3 : Fin 4).1 : ℝ) = -2 := by norm_num
      refine ⟨fun t ↦ Symbol.inclusion hord.symm.le
          (weightedXiPowSym (-2) 0 (-2) (by norm_num) (a10 t)),
        (continuousOnUniform_weightedXiPowSym (-2) 0 (-2) (by norm_num) ha10).inclusion
          hord.symm.le, fun t ht ↦ ?_⟩
      apply symbol_scalar_ext; intro x ξ
      have h2 := congrArg (fun u : Symbol 1 ℂ ℂ 0 ↦ (u.coefficient (x, ξ)) 1) (hLevi2 t ht)
      simp only [Symbol.coefficient_add, Symbol.coefficient_zero, Pi.add_apply, add_apply,
        Pi.zero_apply, zero_apply] at h2
      rw [(dLastRowSym_four_entries (ex44Lam s)
        (ex44Bdiff a03 a02 a01 a00 a12 a11 a10 a21 a20 a30) t).2.1]
      simp only [Symbol.coefficient_add, Symbol.coefficient_inclusion, Symbol.coefficient_neg,
        Pi.add_apply, Pi.neg_apply, add_apply, neg_apply, coefficient_mulSym0_one,
        coefficient_sqSym0_one, coefficient_normRootSym_one, coefficient_weightedXiPowSym_one,
        ex44Bdiff, ex44Lam, coefficient_xiSym_one, ha11_zero t ht, Symbol.coefficient_zero,
        Pi.zero_apply, zero_apply, zero_mul, pow_zero, mul_one, pow_one, add_zero]
      have h11 := jb_neg1_sq ξ
      linear_combination (ξ 0 : ℂ) ^ 2 * (((1 + ‖ξ‖ ^ 2) ^ ((-2 : ℝ) / 2) : ℝ) : ℂ) * h2 +
        ((a30 t).coefficient (x, ξ)) 1 * (ξ 0 : ℂ) ^ 2 * h11
  · intro i k hilast hksub
    have hk2 : k = 2 := Fin.ext (by omega)
    subst hk2
    refine ⟨fun t ↦ weightedXiPowSym (-1) 0 (-1) (by norm_num) (a20 t),
      continuousOnUniform_weightedXiPowSym (-1) 0 (-1) (by norm_num) ha20, fun t ht ↦ ?_⟩
    apply symbol_scalar_ext; intro x ξ
    have h1 := congrArg (fun u : Symbol 1 ℂ ℂ 0 ↦ (u.coefficient (x, ξ)) 1) (hLevi1 t ht)
    simp only [Symbol.coefficient_add, Symbol.coefficient_smul, Pi.add_apply, Pi.smul_apply,
      add_apply, FunLike.coe_smul, smul_eq_mul, coefficient_oneSym0,
      ContinuousLinearMap.id_apply, mul_one] at h1
    rw [(dLastRowSym_four_entries (ex44Lam s)
      (ex44Bdiff a03 a02 a01 a00 a12 a11 a10 a21 a20 a30) t).2.2.1]
    simp only [Symbol.coefficient_sub, Symbol.coefficient_add, Symbol.coefficient_smul,
      Symbol.coefficient_neg, Symbol.coefficient_inclusion, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, Pi.neg_apply, sub_apply, add_apply, neg_apply, FunLike.coe_smul,
      smul_eq_mul, coefficient_mulSym0_one, coefficient_normRootSym_one,
      coefficient_normRootDerivSym_one, coefficient_weightedXiPowSym_one, ex44Bdiff, ex44Lam,
      ex44Dlam, coefficient_xiSym_one, pow_one, pow_zero, mul_one]
    linear_combination (ξ 0 : ℂ) * (((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ) * h1

/-- **Well-posedness of Example 4.5**: global existence, uniqueness on `[0, T]`,
and spatial `C^∞(ℝ, ℂ)` smoothness for the fourth-order variable-multiplicity Cauchy problem under
lines 1522–1527. -/
theorem example_4_4_wellPosed {T : ℝ} (hT : 0 < T)
    (s ds : ℝ → ℝ) (hds_cont : ContinuousOn ds (Icc 0 T))
    (hs_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt s (ds t) (Icc 0 T) t)
    (a03 a02 a01 a00 a13 a12 a11 a10 a21 a20 a31 a30 : ℝ → Symbol 1 ℂ ℂ 0)
    (ha03 : ContinuousOnUniform (Icc 0 T) a03) (ha02 : ContinuousOnUniform (Icc 0 T) a02)
    (ha01 : ContinuousOnUniform (Icc 0 T) a01) (ha00 : ContinuousOnUniform (Icc 0 T) a00)
    (ha13 : ContinuousOnUniform (Icc 0 T) a13) (ha12 : ContinuousOnUniform (Icc 0 T) a12)
    (ha11 : ContinuousOnUniform (Icc 0 T) a11) (ha10 : ContinuousOnUniform (Icc 0 T) a10)
    (ha21 : ContinuousOnUniform (Icc 0 T) a21) (ha20 : ContinuousOnUniform (Icc 0 T) a20)
    (ha31 : ContinuousOnUniform (Icc 0 T) a31) (ha30 : ContinuousOnUniform (Icc 0 T) a30)
    (ha13_zero : ∀ t ∈ Icc 0 T, a13 t = 0) (ha31_zero : ∀ t ∈ Icc 0 T, a31 t = 0)
    (ha11_zero : ∀ t ∈ Icc 0 T, a11 t = 0)
    (hLevi1 : ∀ t ∈ Icc 0 T,
      a21 t + (s t : ℂ) • a30 t = (-I * (ds t : ℂ)) • oneSym0 1)
    (hLevi2 : ∀ t ∈ Icc 0 T, a12 t + a30 t = 0)
    (hLevi3 : ∀ t ∈ Icc 0 T, a21 t + a03 t = 0)
    (hLevi4 : ∀ t ∈ Icc 0 T, a02 t + a20 t = 0)
    (hLevi5 : ∀ t ∈ Icc 0 T, a01 t + a10 t = 0)
    (g : Fin 4 → 𝓢'(CoordinateSpace 1, ℂ)) (hg : ∀ k, MemSmoothSobolev (g k))
    (f : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hf : ∀ t, MemSmoothSobolev (f t))
    (hf_cont : ∀ r : ℝ, ContinuousOn (fun t ↦ (hf t).toBessel r) (Icc 0 T)) :
    (∃ u : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol T
        (ex44Op s a03 a02 a01 a00 a13 a12 a11 a10 a21 a20 a31 a30) g hg f hf u) ∧
    (∀ u₁ u₂ : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol T
        (ex44Op s a03 a02 a01 a00 a13 a12 a11 a10 a21 a20 a31 a30) g hg f hf u₁ →
      IsHigherOrderSmoothSol T
        (ex44Op s a03 a02 a01 a00 a13 a12 a11 a10 a21 a20 a31 a30) g hg f hf u₂ →
      ∀ t ∈ Icc 0 T, u₁ t = u₂ t) ∧
    ∀ (u : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hu : ∀ t, MemSmoothSobolev (u t)),
      IsHigherOrderSmoothSol T
        (ex44Op s a03 a02 a01 a00 a13 a12 a11 a10 a21 a20 a31 a30) g hg f hf u →
      ∀ t ∈ Icc 0 T,
        ∃ u_smooth : CoordinateSpace 1 → ℂ,
          ContDiff ℝ ∞ u_smooth ∧ ((hu t).toBessel 0).toLp =ᵐ[volume] u_smooth := by
  have hex := example_4_4_hyperbolic_and_levi hT s ds hds_cont hs_deriv
    a03 a02 a01 a00 a13 a12 a11 a10 a21 a20 a31 a30
    ha03 ha02 ha01 ha00 ha13 ha12 ha11 ha10 ha21 ha20 ha31 ha30
    ha13_zero ha31_zero ha11_zero hLevi1 hLevi2 hLevi3 hLevi4 hLevi5
  exact main_theo hex.1 hex.2 g hg f hf hf_cont

end Example44

end Papers.arxiv_2405_04927
