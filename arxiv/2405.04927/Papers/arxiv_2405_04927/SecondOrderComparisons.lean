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

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Second-Order Hyperbolic Comparisons and Section 4.1 Examples

Formalizes Section 4.1 (`\label{OC}`, `\label{OurC}`, `\label{ex-order-2}`, the `cos^2(t)` /
`1 + sin^2(t)` example, and `\label{ex_R_2}`) of Garetto and Sabitbek (`arXiv:2405.04927v1`),
including the separation showing `\eqref{OurC}` does not imply Oleinik's condition `\eqref{OC}` and
repaired formulations of Example 4.1 and the `cos^2(t)` / `1 + sin^2(t)` example.

## Main declarations

- `Papers.«arxiv-2405.04927».OleinikSecondOrderCond`: Oleinik's condition `\eqref{OC}` for the
  second-order equation in one space dimension.
- `Papers.«arxiv-2405.04927».oleinik_comparison_hyperbolic_and_levi`,
  `Papers.«arxiv-2405.04927».oleinik_comparison_wellPosed`: hyperbolicity, Levi condition under
  `\eqref{OurC}`, and `C^∞` well-posedness for equation `(1236)`.
- `Papers.«arxiv-2405.04927».ourCondition_not_implies_oleinikCondition`: the linear degeneracy
  `a(t) = t` with `a_{1,0} = 0, a_{0,1} = 1` satisfies `\eqref{OurC}` and is `C^∞` well-posed on
  every `[0, T]` (`T > 0`), yet violates `OleinikSecondOrderCond`.
- `Papers.«arxiv-2405.04927».ex_order_two_wellPosed`,
  `Papers.«arxiv-2405.04927».ex_order_two_bullet_two_wellPosed`,
  `Papers.«arxiv-2405.04927».ex_order_two_shifted_bullets_wellPosed`: repaired Example 4.1
  (`\label{ex-order-2}`, `t^{2\alpha}` and `t^{2\beta}`) and its three coefficient regimes.
- `Papers.«arxiv-2405.04927».ex_cos_sq_wellPosed`,
  `Papers.«arxiv-2405.04927».ex_cos_sq_zero_a10_wellPosed`: repaired Section 4.1 `cos^2(t)` /
  `1 + sin^2(t)` example (`D_t(cos^2 t) = 2 i sin t cos t`).
- `Papers.«arxiv-2405.04927».ex_r2_wellPosed`: Section 4.1 two-dimensional Example 4.3
  (`\label{ex_R_2}`).

## Source correspondence

- `higher-order-pseudos-final.tex` (`arXiv:2405.04927v1`):
  - Section 4.1 (`\label{OC}`, `\label{OurC}`, lines 1223–1308).
  - Example 4.1 (`\label{ex-order-2}`, lines 1310–1348, repaired).
  - Second-order `cos^2(t)` / `1 + sin^2(t)` example (lines 1349–1371, repaired).
  - Example 4.3 in `\mathbb{R}^2` (`\label{ex_R_2}`, lines 1373–1399).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti PseudodifferentialHyperbolic
open scoped BesselPotentialSpace ContDiff FourierTransform Real SchwartzMap TemperedDistribution

namespace Papers.arxiv_2405_04927

/-! ### Private coordinate-frequency and 1D second-order helpers -/

section SecondOrderHelpers

private lemma fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ j : Fin 2, P j :=
  Fin.forall_fin_two.mpr ⟨h0, h1⟩

private lemma continuousOnUniform_congr {n : ℕ} {m : ℝ} {S : Set ℝ}
    {a b : ℝ → Symbol n ℂ ℂ m} (hb : ContinuousOnUniform S b) (h : ∀ t, a t = b t) :
    ContinuousOnUniform S a :=
  (funext h : a = b).symm ▸ hb

private def coordXiSym (n : ℕ) (ℓ : Fin n) : Symbol n ℂ ℂ 1 :=
  Symbol.ofInner (EuclideanSpace.single ℓ (1 : ℝ))

@[simp]
private theorem coefficient_coordXiSym_one (n : ℕ) (ℓ : Fin n) (x ξ : CoordinateSpace n) :
    ((coordXiSym n ℓ).coefficient (x, ξ)) 1 = (ξ ℓ : ℂ) := by
  simp only [coordXiSym, Symbol.coefficient_ofInner, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, EuclideanSpace.inner_single_right, one_mul,
    conj_trivial]

private theorem isSpatialConst_coordXiSym (n : ℕ) (ℓ : Fin n) :
    IsSpatialConst (coordXiSym n ℓ) := by
  rw [isSpatialConst_iff]; intro x ξ; apply ContinuousLinearMap.ext; intro z
  have h (y : CoordinateSpace n) :
      ((coordXiSym n ℓ).coefficient (y, ξ)) z = z * (ξ ℓ : ℂ) := by
    simpa only [smul_eq_mul, mul_one, coefficient_coordXiSym_one] using
      ((coordXiSym n ℓ).coefficient (y, ξ)).map_smul z 1
  rw [h x, h 0]

private theorem isUniform_coordXiSym (n : ℕ) (ℓ : Fin n) : (coordXiSym n ℓ).IsUniform :=
  Symbol.isUniform_ofInner _

private theorem clm_comp_apply_one (f g : ℂ →L[ℂ] ℂ) : (f.comp g) 1 = f 1 * g 1 := by
  simp only [ContinuousLinearMap.comp_apply]
  have h := f.map_smul (g 1) (1 : ℂ)
  rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at h; exact h

private def coordXiProdSym (n : ℕ) (ℓ₁ ℓ₂ : Fin n) : Symbol n ℂ ℂ 2 :=
  Symbol.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) ((coordXiSym n ℓ₁).comp (coordXiSym n ℓ₂))

@[simp]
private theorem coefficient_coordXiProdSym_one (n : ℕ) (ℓ₁ ℓ₂ : Fin n)
    (x ξ : CoordinateSpace n) :
    ((coordXiProdSym n ℓ₁ ℓ₂).coefficient (x, ξ)) 1 = (ξ ℓ₁ : ℂ) * (ξ ℓ₂ : ℂ) := by
  simp only [coordXiProdSym, Symbol.coefficient_inclusion, Symbol.coefficient_comp,
    clm_comp_apply_one, coefficient_coordXiSym_one]

private theorem isSpatialConst_coordXiProdSym (n : ℕ) (ℓ₁ ℓ₂ : Fin n) :
    IsSpatialConst (coordXiProdSym n ℓ₁ ℓ₂) :=
  ((isSpatialConst_coordXiSym n ℓ₁).comp (isSpatialConst_coordXiSym n ℓ₂)).inclusion _

private theorem isUniform_coordXiProdSym (n : ℕ) (ℓ₁ ℓ₂ : Fin n) :
    (coordXiProdSym n ℓ₁ ℓ₂).IsUniform :=
  ((isUniform_coordXiSym n ℓ₁).comp (isUniform_coordXiSym n ℓ₂)).inclusion _

private lemma bFull_sub_bPrincipal_eq {n m : ℕ}
    {A Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0} {j : Fin m} {t : ℝ}
    (h : ∀ x ξ : CoordinateSpace n,
      (((A j t).coefficient (x, ξ)) 1 - ((Aprin j t).coefficient (x, ξ)) 1) *
          (((1 + ‖ξ‖ ^ 2) ^ (((j.1 : ℝ) + 1 - (m : ℝ)) / 2) : ℝ) : ℂ) =
        ((Bdiff j t).coefficient (x, ξ)) 1) :
    bFullSym A j t - bPrincipalSym Aprin j t =
      Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 1) (Bdiff j t) := by
  apply symbol_scalar_ext; intro x ξ
  simpa only [bFullSym_def, bPrincipalSym_def, Symbol.coefficient_sub, Symbol.coefficient_inclusion,
    Symbol.coefficient_comp, Pi.sub_apply, sub_apply, clm_comp_apply_one,
    coefficient_japaneseBracket, ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul, mul_one,
    ← sub_mul] using h x ξ

private theorem hasTimeDerivWithinUniform_real_smul {n : ℕ} {ord : ℝ} {S : Set ℝ}
    {c dc : ℝ → ℝ} (hdc : ContinuousOn dc S)
    (hc : ∀ t ∈ S, HasDerivWithinAt c (dc t) S t)
    {a₀ : Symbol n ℂ ℂ ord} (ha₀ : a₀.IsUniform) :
    HasTimeDerivWithinUniform S (fun t ↦ (c t : ℂ) • a₀) (fun t ↦ (dc t : ℂ) • a₀) :=
  hasTimeDerivWithinUniform_smul_const
    (Complex.continuous_ofReal.comp_continuousOn fun t ht ↦ (hc t ht).continuousWithinAt)
    (Complex.continuous_ofReal.comp_continuousOn hdc)
    (fun t ht ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t (hc t ht)) ha₀

private theorem continuousOnUniform_real_smul {n : ℕ} {ord : ℝ} {S : Set ℝ}
    {c : ℝ → ℝ} (hc : ContinuousOn c S) {a₀ : Symbol n ℂ ℂ ord} (ha₀ : a₀.IsUniform) :
    ContinuousOnUniform S (fun t ↦ (c t : ℂ) • a₀) :=
  (continuousOnUniform_const S ha₀).smul (Complex.continuous_ofReal.comp_continuousOn hc)

private theorem im_real_smul_coordXiSym {n : ℕ} (c : ℝ) (ℓ : Fin n) (x ξ : CoordinateSpace n) :
    ((((c : ℂ) • coordXiSym n ℓ).coefficient (x, ξ)) 1).im = 0 := by
  rw [Symbol.coefficient_smul, Pi.smul_apply, smul_apply, smul_eq_mul,
    coefficient_coordXiSym_one, ← Complex.ofReal_mul, Complex.ofReal_im]

private lemma poly_factor_two (a₀ a₁ r₀ r₁ : ℂ) (h0 : a₀ = -(r₀ * r₁)) (h1 : a₁ = r₀ + r₁) :
    Polynomial.X ^ 2 -
        (Polynomial.C a₀ * Polynomial.X ^ 0 + Polynomial.C a₁ * Polynomial.X ^ 1) =
      (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) := by
  subst h0; subst h1; simp only [pow_zero, mul_one, pow_one, map_neg, map_add, map_mul]; ring

private def secondOrder1DAprin (r0 r1 : ℝ → ℝ) (j : Fin 2) (t : ℝ) :
    Symbol 1 ℂ ℂ ((2 - j.1 : ℕ) : ℝ) :=
  if h : j.1 = 0 then
    Symbol.inclusion (by rw [h]; norm_num) (((-(r0 t * r1 t) : ℝ) : ℂ) • coordXiProdSym 1 0 0)
  else
    Symbol.inclusion (by rw [show j.1 = 1 by omega]; norm_num)
      (((r0 t + r1 t : ℝ) : ℂ) • coordXiSym 1 0)

private def secondOrder1DA (r0 r1 : ℝ → ℝ) (a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0)
    (j : Fin 2) (t : ℝ) : Symbol 1 ℂ ℂ ((2 - j.1 : ℕ) : ℝ) :=
  if h : j.1 = 0 then
    secondOrder1DAprin r0 r1 j t +
      Symbol.inclusion (by rw [h]; norm_num) ((a01 t).comp (coordXiSym 1 0)) +
      Symbol.inclusion (by rw [h]; norm_num) (a00 t)
  else
    secondOrder1DAprin r0 r1 j t +
      Symbol.inclusion (by rw [show j.1 = 1 by omega]; norm_num) (a10 t)

private def secondOrder1DBdiff (a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0) (j : Fin 2) (t : ℝ) :
    Symbol 1 ℂ ℂ 0 :=
  if j.1 = 0 then
    Symbol.inclusion (by norm_num : (0 : ℝ) + 1 + (-1) ≤ 0)
      (((a01 t).comp (coordXiSym 1 0) +
        Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1) (a00 t)).comp
          (japaneseBracket 1 ℂ (-1)))
  else a10 t

private def secondOrder1DLam (r0 r1 : ℝ → ℝ) : ℕ → ℝ → Symbol 1 ℂ ℂ 1
  | 0, t => (r0 t : ℂ) • coordXiSym 1 0
  | 1, t => (r1 t : ℂ) • coordXiSym 1 0
  | _ + 2, _ => 0

private def secondOrder1DDlam (dr0 dr1 : ℝ → ℝ) : ℕ → ℝ → Symbol 1 ℂ ℂ 1
  | 0, t => (dr0 t : ℂ) • coordXiSym 1 0
  | 1, t => (dr1 t : ℂ) • coordXiSym 1 0
  | _ + 2, _ => 0

private theorem secondOrder1D_isHyperbolic {T : ℝ} (hT : 0 < T)
    {r0 dr0 r1 dr1 : ℝ → ℝ} (hdr0 : ContinuousOn dr0 (Icc 0 T))
    (hr0 : ∀ t ∈ Icc 0 T, HasDerivWithinAt r0 (dr0 t) (Icc 0 T) t)
    (hdr1 : ContinuousOn dr1 (Icc 0 T))
    (hr1 : ∀ t ∈ Icc 0 T, HasDerivWithinAt r1 (dr1 t) (Icc 0 T) t)
    {a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0} (ha01 : ContinuousOnUniform (Icc 0 T) a01)
    (ha10 : ContinuousOnUniform (Icc 0 T) a10) (ha00 : ContinuousOnUniform (Icc 0 T) a00) :
    IsHigherOrderHyperbolicOp T (secondOrder1DA r0 r1 a01 a10 a00)
      (secondOrder1DAprin r0 r1) (secondOrder1DBdiff a01 a10 a00)
      (secondOrder1DLam r0 r1) (secondOrder1DDlam dr0 dr1) := by
  have hr0_c : ContinuousOn r0 (Icc 0 T) := fun t ht ↦ (hr0 t ht).continuousWithinAt
  have hr1_c : ContinuousOn r1 (Icc 0 T) := fun t ht ↦ (hr1 t ht).continuousWithinAt
  have hAprin_c : ∀ j : Fin 2, ContinuousOnUniform (Icc 0 T) (secondOrder1DAprin r0 r1 j) :=
    fin2_forall
      (continuousOnUniform_congr ((continuousOnUniform_real_smul ((hr0_c.mul hr1_c).neg)
        (isUniform_coordXiProdSym 1 0 0)).inclusion (by norm_num [Fin.val_zero]))
        fun t ↦ by simp [secondOrder1DAprin])
      (continuousOnUniform_congr ((continuousOnUniform_real_smul (hr0_c.add hr1_c)
        (isUniform_coordXiSym 1 0)).inclusion (by norm_num [Fin.val_one]))
        fun t ↦ by simp [secondOrder1DAprin])
  have hA_c : ∀ j : Fin 2, ContinuousOnUniform (Icc 0 T) (secondOrder1DA r0 r1 a01 a10 a00 j) :=
    fin2_forall
      (continuousOnUniform_congr (((hAprin_c 0).add ((ha01.comp (continuousOnUniform_const
        (Icc 0 T) (isUniform_coordXiSym 1 0))).inclusion (by norm_num [Fin.val_zero]))).add
          (ha00.inclusion (by norm_num [Fin.val_zero]))) fun t ↦ by simp [secondOrder1DA])
      (continuousOnUniform_congr ((hAprin_c 1).add (ha10.inclusion (by norm_num [Fin.val_one])))
        fun t ↦ by simp [secondOrder1DA])
  have hB_c : ∀ j : Fin 2, ContinuousOnUniform (Icc 0 T) (secondOrder1DBdiff a01 a10 a00 j) :=
    fin2_forall
      (continuousOnUniform_congr ((((ha01.comp (continuousOnUniform_const (Icc 0 T)
        (isUniform_coordXiSym 1 0))).add (ha00.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1))).comp
          (continuousOnUniform_const (Icc 0 T) (isUniform_japaneseBracket (-1)))).inclusion
            (by norm_num)) fun t ↦ by simp [secondOrder1DBdiff])
      (continuousOnUniform_congr ha10 fun t ↦ by simp [secondOrder1DBdiff])
  rw [isHigherOrderHyperbolicOp_iff]
  refine ⟨hT, le_rfl, le_rfl, hA_c, hAprin_c, ?_, hB_c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fin2_forall
      (fun _ _ ↦ by simpa only [secondOrder1DAprin, Fin.val_zero, ↓reduceDIte] using
        ((isSpatialConst_coordXiProdSym 1 0 0).smul _).inclusion _)
      (fun _ _ ↦ by simpa only [secondOrder1DAprin, Fin.val_one, one_ne_zero, ↓reduceDIte] using
        ((isSpatialConst_coordXiSym 1 0).smul _).inclusion _)
  · refine fin2_forall (fun t _ ↦ bFull_sub_bPrincipal_eq fun x ξ ↦ ?_)
      (fun t _ ↦ bFull_sub_bPrincipal_eq fun x ξ ↦ ?_)
    · simp only [secondOrder1DA, secondOrder1DBdiff, Fin.val_zero, ↓reduceDIte, ↓reduceIte,
        Symbol.coefficient_add, Symbol.coefficient_inclusion, Symbol.coefficient_comp, Pi.add_apply,
        add_apply, clm_comp_apply_one, coefficient_japaneseBracket, ContinuousLinearMap.id_apply,
        smul_apply, smul_eq_mul, mul_one, Nat.cast_zero, Nat.cast_ofNat]
      rw [show (((0 : ℝ) + 1 - (2 : ℝ)) / 2) = (-1 : ℝ) / 2 by norm_num]; ring
    · simp only [secondOrder1DA, secondOrder1DBdiff, Fin.val_one, one_ne_zero, ↓reduceDIte,
        ↓reduceIte, Symbol.coefficient_add, Symbol.coefficient_inclusion, Pi.add_apply, add_apply,
        Nat.cast_one, Nat.cast_ofNat]
      rw [show (((1 : ℝ) + 1 - (2 : ℝ)) / 2) = 0 by norm_num, Real.rpow_zero, Complex.ofReal_one]
      ring
  · rintro (_ | _ | k)
    · exact hasTimeDerivWithinUniform_real_smul hdr0 hr0 (isUniform_coordXiSym 1 0)
    · exact hasTimeDerivWithinUniform_real_smul hdr1 hr1 (isUniform_coordXiSym 1 0)
    · exact hasTimeDerivWithinUniform_const (Icc 0 T) Symbol.isUniform_zero
  · rintro (_ | _ | k) t _ <;>
      first | exact (isSpatialConst_coordXiSym 1 0).smul _ | exact isSpatialConst_zero 1
  · rintro (_ | _ | k) t _ <;>
      first | exact (isSpatialConst_coordXiSym 1 0).smul _ | exact isSpatialConst_zero 1
  · exact fin2_forall (fun t _ x ξ ↦ im_real_smul_coordXiSym (r0 t) 0 x ξ)
      (fun t _ x ξ ↦ im_real_smul_coordXiSym (r1 t) 0 x ξ)
  · intro t _ x ξ
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.prod_univ_two, secondOrder1DAprin,
      secondOrder1DLam, one_ne_zero, ↓reduceDIte, Symbol.coefficient_inclusion,
      Symbol.coefficient_smul, Pi.smul_apply, smul_apply, smul_eq_mul,
      coefficient_coordXiProdSym_one, coefficient_coordXiSym_one]
    exact poly_factor_two _ _ _ _ (by push_cast; ring) (by push_cast; ring)

/-- Exact characterization of `MeetsHyperbolicLevi` for `m = 2`: `d_{2, 0} - e_{2, 0} ∈ C([0, T],
S^{-1})`, i.e., `(b_0 - b_{(0)}) + (b_1 - b_{(1)}) μ_0 - (-i ∂_t μ_0) ∈ C([0, T], S^{-1})`. -/
theorem meetsHyperbolicLevi_two_iff {n : ℕ} {T : ℝ}
    {Bdiff : Fin 2 → ℝ → Symbol n ℂ ℂ 0} {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1} :
    MeetsHyperbolicLevi T Bdiff lam dlam ↔
      ∃ lSub : ℝ → Symbol n ℂ ℂ (-1), ContinuousOnUniform (Icc 0 T) lSub ∧
        ∀ t ∈ Icc 0 T,
          Bdiff 0 t + mulSym0 (Bdiff 1 t) (normRootSym lam 0 t) -
            (-I : ℂ) • normRootDerivSym dlam 0 t =
            Symbol.inclusion (by norm_num : (-1 : ℝ) ≤ 0) (lSub t) := by
  rw [meetsHyperbolicLevi_iff]
  have hsub : ∀ t : ℝ, dLastRowSym lam Bdiff 0 t - eMatrixSym (m := 2) lam dlam 1 0 t =
      Bdiff 0 t + mulSym0 (Bdiff 1 t) (normRootSym lam 0 t) -
        (-I : ℂ) • normRootDerivSym dlam 0 t := fun t ↦ by
    have hT := schurMatrixSym_two_entries (n := n) lam t
    rw [eMatrixSym_subdiag_last (n := n) (m := 2) (i := 1) (j := 0) rfl rfl (fun r _ ↦ by omega)]
    congr 1; apply symbol_scalar_ext; intro x ξ
    rw [dLastRowSym_def, Fin.sum_univ_two, hT.1, hT.2.2.1]; simp
  constructor
  · rintro ⟨_, hL⟩
    obtain ⟨lLow, hlLow_c, hlLow⟩ := hL 1 0 (by decide) rfl
    have hord : ((0 : Fin 2).1 : ℝ) - ((1 : Fin 2).1 : ℝ) = -1 := by norm_num
    refine ⟨fun t ↦ Symbol.inclusion hord.le (lLow t), hlLow_c.inclusion hord.le, fun t ht ↦ ?_⟩
    rw [← hsub t, hlLow t ht]; exact symbol_scalar_ext fun x ξ ↦ by simp
  · rintro ⟨lSub, hlSub_c, hlSub⟩
    refine ⟨fun i j hji hi ↦ by omega, fun i k hki hilast ↦ ?_⟩
    obtain rfl : i = 1 := Fin.ext (by omega); obtain rfl : k = 0 := Fin.ext (by omega)
    have hord : (-1 : ℝ) ≤ ((0 : Fin 2).1 : ℝ) - ((1 : Fin 2).1 : ℝ) := by norm_num
    refine ⟨fun t ↦ Symbol.inclusion hord (lSub t), hlSub_c.inclusion hord, fun t ht ↦ ?_⟩
    rw [hsub t, hlSub t ht]; exact symbol_scalar_ext fun x ξ ↦ by simp

private theorem secondOrder1D_meetsLevi {T : ℝ} {r0 dr0 r1 dr1 : ℝ → ℝ}
    {a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0} (ha00 : ContinuousOnUniform (Icc 0 T) a00)
    (hLevi : ∀ t ∈ Icc 0 T, a01 t + (r0 t : ℂ) • a10 t = ((-I : ℂ) * (dr0 t : ℂ)) • oneSym0 1) :
    MeetsHyperbolicLevi T (secondOrder1DBdiff a01 a10 a00)
      (secondOrder1DLam r0 r1) (secondOrder1DDlam dr0 dr1) := by
  rw [meetsHyperbolicLevi_two_iff]
  refine ⟨fun t ↦ Symbol.inclusion (by norm_num : (0 : ℝ) + (-1) ≤ -1)
      ((a00 t).comp (japaneseBracket 1 ℂ (-1))),
    (ha00.comp (continuousOnUniform_const (Icc 0 T) (isUniform_japaneseBracket (-1)))).inclusion _,
    fun t ht ↦ ?_⟩
  apply symbol_scalar_ext; intro x ξ
  have hc := congrArg (fun S : Symbol 1 ℂ ℂ 0 ↦ (S.coefficient (x, ξ)) 1) (hLevi t ht)
  simp only [Symbol.coefficient_add, Symbol.coefficient_smul, Pi.add_apply, Pi.smul_apply,
    add_apply, smul_apply, smul_eq_mul, coefficient_oneSym0, ContinuousLinearMap.id_apply,
    mul_one] at hc
  simp only [Symbol.coefficient_sub, Symbol.coefficient_add, Symbol.coefficient_smul,
    Symbol.coefficient_inclusion, Symbol.coefficient_comp, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, sub_apply, add_apply, smul_apply, smul_eq_mul, clm_comp_apply_one,
    coefficient_mulSym0_one, coefficient_normRootSym_one, coefficient_normRootDerivSym_one,
    secondOrder1DBdiff, secondOrder1DLam, secondOrder1DDlam, Fin.val_zero, Fin.val_one, one_ne_zero,
    ↓reduceIte, coefficient_coordXiSym_one, coefficient_japaneseBracket,
    ContinuousLinearMap.id_apply, mul_one]
  have hc' : ((a01 t).coefficient (x, ξ)) 1 =
      (-I : ℂ) * (dr0 t : ℂ) - (r0 t : ℂ) * ((a10 t).coefficient (x, ξ)) 1 := by
    linear_combination hc
  rw [hc']; ring

end SecondOrderHelpers

/-! ### Section 4.1: Comparison with Oleinik's Condition (`\label{OC}`, `\label{OurC}`) -/

section OleinikComparison

/-- Oleinik's Levi condition `\eqref{OC}` (Section 4.1, line 1245) for the second-order operator
`D_t^2 u - a^2(t) D_x^2 u + i a_{0,1}(t, x) D_x u + i a_{1,0}(t, x) D_t u + a_{0,0}(t, x) u = f`
on `[0, T] × ℝ`. -/
def OleinikSecondOrderCond (T : ℝ) (a da : ℝ → ℝ) (a01 : ℝ → CoordinateSpace 1 → ℝ) : Prop :=
  ∃ A > 0, ∃ C > 0, ∀ t ∈ Icc 0 T, ∀ x : CoordinateSpace 1,
    t * (a01 t x) ^ 2 ≤ C * (A * (a t) ^ 2 - 2 * a t * da t)

/-- Principal-part symbols `A_{(2 - j)}` of equation `(1236)`:
`A_{(2)}(t, ξ) = a(t)^2 ξ^2` (`j = 0`) and `A_{(1)}(t, ξ) = 0` (`j = 1`). -/
def oleinikComparisonAprin (a : ℝ → ℝ) (j : Fin 2) (t : ℝ) :
    Symbol 1 ℂ ℂ ((2 - j.1 : ℕ) : ℝ) :=
  if h : j.1 = 0 then
    Symbol.inclusion (by rw [h]; norm_num) (((a t ^ 2 : ℝ) : ℂ) • coordXiProdSym 1 0 0)
  else 0

/-- Full operator symbols `A_{2 - j}` of equation `(1236)`:
`A_2(t, x, ξ) = a(t)^2 ξ^2 - i a_{0,1}(t, x) ξ - a_{0,0}(t, x)` (`j = 0`) and
`A_1(t, x, ξ) = -i a_{1,0}(t, x)` (`j = 1`). -/
def oleinikComparisonA (a : ℝ → ℝ) (a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0)
    (j : Fin 2) (t : ℝ) : Symbol 1 ℂ ℂ ((2 - j.1 : ℕ) : ℝ) :=
  if h : j.1 = 0 then
    oleinikComparisonAprin a j t +
      (-I : ℂ) • Symbol.inclusion (by rw [h]; norm_num) ((a01 t).comp (coordXiSym 1 0)) -
      Symbol.inclusion (by rw [h]; norm_num) (a00 t)
  else
    (-I : ℂ) • Symbol.inclusion (by rw [show j.1 = 1 by omega]; norm_num) (a10 t)

/-- Lower-order symbol difference `Bdiff j = b_j - b_{(j)}` for equation `(1236)`:
`Bdiff 0 = (-i a_{0,1}(t, x) ξ - a_{0,0}(t, x)) ⟨ξ⟩⁻¹` and `Bdiff 1 = -i a_{1,0}(t, x)`. -/
def oleinikComparisonBdiff (a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0) (j : Fin 2) (t : ℝ) :
    Symbol 1 ℂ ℂ 0 :=
  if j.1 = 0 then
    Symbol.inclusion (by norm_num : (0 : ℝ) + 1 + (-1) ≤ 0)
      (((-I : ℂ) • (a01 t).comp (coordXiSym 1 0) -
        Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1) (a00 t)).comp
          (japaneseBracket 1 ℂ (-1)))
  else
    (-I : ℂ) • a10 t

/-- Characteristic roots `λ_0(t, ξ) = a(t) ξ`, `λ_1(t, ξ) = -a(t) ξ` of `(1236)`. -/
def oleinikComparisonLam (a : ℝ → ℝ) : ℕ → ℝ → Symbol 1 ℂ ℂ 1
  | 0, t => (a t : ℂ) • coordXiSym 1 0
  | 1, t => (-a t : ℂ) • coordXiSym 1 0
  | _ + 2, _ => 0

/-- Time derivatives `∂_t λ_0(t, ξ) = a'(t) ξ`, `∂_t λ_1(t, ξ) = -a'(t) ξ` of `(1236)`. -/
def oleinikComparisonDlam (da : ℝ → ℝ) : ℕ → ℝ → Symbol 1 ℂ ℂ 1
  | 0, t => (da t : ℂ) • coordXiSym 1 0
  | 1, t => (-da t : ℂ) • coordXiSym 1 0
  | _ + 2, _ => 0

/-- **Section 4.1 hyperbolicity & Levi condition (`\eqref{OurC}`, lines 1236–1292)**:
when `a ∈ C^1([0, T], ℝ)` with derivative `da`, `a01, a10, a00 ∈ C([0, T], S^0)` satisfy
`a_{0,1} + a(t) a_{1,0} - a'(t) = 0` on `[0, T]`, equation `(1236)` satisfies
`IsHigherOrderHyperbolicOp` and `MeetsHyperbolicLevi` on `[0, T]`. -/
theorem oleinik_comparison_hyperbolic_and_levi {T : ℝ} (hT : 0 < T)
    {a da : ℝ → ℝ} (hda : ContinuousOn da (Icc 0 T))
    (ha : ∀ t ∈ Icc 0 T, HasDerivWithinAt a (da t) (Icc 0 T) t)
    {a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0}
    (ha01 : ContinuousOnUniform (Icc 0 T) a01)
    (ha10 : ContinuousOnUniform (Icc 0 T) a10)
    (ha00 : ContinuousOnUniform (Icc 0 T) a00)
    (hOurC : ∀ t ∈ Icc 0 T, a01 t + (a t : ℂ) • a10 t - (da t : ℂ) • oneSym0 1 = 0) :
    IsHigherOrderHyperbolicOp T (oleinikComparisonA a a01 a10 a00)
      (oleinikComparisonAprin a) (oleinikComparisonBdiff a01 a10 a00)
      (oleinikComparisonLam a) (oleinikComparisonDlam da) ∧
    MeetsHyperbolicLevi T (oleinikComparisonBdiff a01 a10 a00)
      (oleinikComparisonLam a) (oleinikComparisonDlam da) := by
  let r0 : ℝ → ℝ := a
  let r1 : ℝ → ℝ := fun t ↦ -a t
  let dr1 : ℝ → ℝ := fun t ↦ -da t
  let sa01 : ℝ → Symbol 1 ℂ ℂ 0 := fun t ↦ (-I : ℂ) • a01 t
  let sa10 : ℝ → Symbol 1 ℂ ℂ 0 := fun t ↦ (-I : ℂ) • a10 t
  let sa00 : ℝ → Symbol 1 ℂ ℂ 0 := fun t ↦ -a00 t
  have hAprin_eq : oleinikComparisonAprin a = secondOrder1DAprin r0 r1 := funext (fin2_forall
    (funext fun t ↦ symbol_scalar_ext fun x ξ ↦ by
      simp only [oleinikComparisonAprin, secondOrder1DAprin, r0, r1, Fin.val_zero, ↓reduceDIte,
        Symbol.coefficient_inclusion, Symbol.coefficient_smul, Pi.smul_apply, smul_apply,
        smul_eq_mul, coefficient_coordXiProdSym_one]; push_cast; ring)
    (funext fun t ↦ symbol_scalar_ext fun x ξ ↦ by
      simp [oleinikComparisonAprin, secondOrder1DAprin, r0, r1]))
  have hA_eq : oleinikComparisonA a a01 a10 a00 = secondOrder1DA r0 r1 sa01 sa10 sa00 :=
    funext (fin2_forall
      (funext fun t ↦ symbol_scalar_ext fun x ξ ↦ by
        simp only [oleinikComparisonA, secondOrder1DA, sa01, sa00, Fin.val_zero, ↓reduceDIte,
          Symbol.coefficient_sub, Symbol.coefficient_add, Symbol.coefficient_neg,
          Symbol.coefficient_inclusion, Symbol.coefficient_comp, Symbol.coefficient_smul,
          Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, sub_apply, add_apply,
          neg_apply, smul_apply, smul_eq_mul, clm_comp_apply_one, hAprin_eq]; ring)
      (funext fun t ↦ symbol_scalar_ext fun x ξ ↦ by
        simp [oleinikComparisonA, secondOrder1DA, secondOrder1DAprin, r0, r1, sa10]))
  have hB_eq : oleinikComparisonBdiff a01 a10 a00 = secondOrder1DBdiff sa01 sa10 sa00 :=
    funext (fin2_forall
      (funext fun t ↦ symbol_scalar_ext fun x ξ ↦ by
        simp only [oleinikComparisonBdiff, secondOrder1DBdiff, sa01, sa00, Fin.val_zero, ↓reduceIte,
          Symbol.coefficient_inclusion, Symbol.coefficient_comp, Symbol.coefficient_sub,
          Symbol.coefficient_add, Symbol.coefficient_neg, Symbol.coefficient_smul, Pi.sub_apply,
          Pi.add_apply, Pi.neg_apply, Pi.smul_apply, sub_apply, add_apply, neg_apply, smul_apply,
          smul_eq_mul, clm_comp_apply_one]; ring)
      rfl)
  have hLam_eq : oleinikComparisonLam a = secondOrder1DLam r0 r1 := funext fun k ↦ funext fun t ↦ by
    rcases k with _ | _ | k <;> simp [oleinikComparisonLam, secondOrder1DLam, r0, r1]
  have hDlam_eq : oleinikComparisonDlam da = secondOrder1DDlam da dr1 :=
    funext fun k ↦ funext fun t ↦ by
      rcases k with _ | _ | k <;> simp [oleinikComparisonDlam, secondOrder1DDlam, dr1]
  rw [hA_eq, hAprin_eq, hB_eq, hLam_eq, hDlam_eq]
  refine ⟨secondOrder1D_isHyperbolic hT hda ha hda.neg (fun t ht ↦ (ha t ht).neg)
      (ha01.smul continuousOn_const) (ha10.smul continuousOn_const) ha00.neg,
    secondOrder1D_meetsLevi ha00.neg fun t ht ↦ ?_⟩
  apply symbol_scalar_ext; intro x ξ
  have hc := congrArg (fun S : Symbol 1 ℂ ℂ 0 ↦ (S.coefficient (x, ξ)) 1) (hOurC t ht)
  simp only [Symbol.coefficient_sub, Symbol.coefficient_add, Symbol.coefficient_smul,
    Symbol.coefficient_zero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul, coefficient_oneSym0,
    ContinuousLinearMap.id_apply, mul_one] at hc
  simp only [sa01, sa10, r0, Symbol.coefficient_add, Symbol.coefficient_smul, Pi.add_apply,
    Pi.smul_apply, add_apply, smul_apply, smul_eq_mul, coefficient_oneSym0,
    ContinuousLinearMap.id_apply, mul_one]
  linear_combination (-I : ℂ) * hc

/-- **Section 4.1 `C^∞` well-posedness under `\eqref{OurC}`**:
any `(a, da, a01, a10, a00)` satisfying `\eqref{OurC}` on `[0, T]` has a unique smooth `H^∞`
solution (represented a.e. by a spatial `C^∞(ℝ, ℂ)` function) for all smooth initial data and
forcing. -/
theorem oleinik_comparison_wellPosed {T : ℝ} (hT : 0 < T)
    {a da : ℝ → ℝ} (hda : ContinuousOn da (Icc 0 T))
    (ha : ∀ t ∈ Icc 0 T, HasDerivWithinAt a (da t) (Icc 0 T) t)
    {a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0}
    (ha01 : ContinuousOnUniform (Icc 0 T) a01)
    (ha10 : ContinuousOnUniform (Icc 0 T) a10)
    (ha00 : ContinuousOnUniform (Icc 0 T) a00)
    (hOurC : ∀ t ∈ Icc 0 T, a01 t + (a t : ℂ) • a10 t - (da t : ℂ) • oneSym0 1 = 0)
    (g : Fin 2 → 𝓢'(CoordinateSpace 1, ℂ)) (hg : ∀ k, MemSmoothSobolev (g k))
    (f : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hf : ∀ t, MemSmoothSobolev (f t))
    (hf_cont : ∀ r : ℝ, ContinuousOn (fun t ↦ (hf t).toBessel r) (Icc 0 T)) :
    (∃ u : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol T (oleinikComparisonA a a01 a10 a00) g hg f hf u) ∧
    (∀ u₁ u₂ : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol T (oleinikComparisonA a a01 a10 a00) g hg f hf u₁ →
      IsHigherOrderSmoothSol T (oleinikComparisonA a a01 a10 a00) g hg f hf u₂ →
      ∀ t ∈ Icc 0 T, u₁ t = u₂ t) ∧
    ∀ (u : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hu : ∀ t, MemSmoothSobolev (u t)),
      IsHigherOrderSmoothSol T (oleinikComparisonA a a01 a10 a00) g hg f hf u →
      ∀ t ∈ Icc 0 T, ∃ u_smooth : CoordinateSpace 1 → ℂ,
        ContDiff ℝ ∞ u_smooth ∧ ((hu t).toBessel 0).toLp =ᵐ[volume] u_smooth :=
  have ⟨hHyp, hLevi⟩ := oleinik_comparison_hyperbolic_and_levi hT hda ha ha01 ha10 ha00 hOurC
  main_theo hHyp hLevi g hg f hf hf_cont

/-- **Section 4.1 (`\eqref{OurC}` does not imply `\eqref{OC}`, lines 1293–1308)**:
for every `T > 0`, taking `a(t) = t` (`da(t) = 1`), `a_{1,0} = 0`, `a_{0,1} = 1`, `a_{0,0} = 0`:
1. `IsHigherOrderHyperbolicOp` and `MeetsHyperbolicLevi` hold on `[0, T]`, and the Cauchy problem
   is `C^∞` well-posed on `[0, T]`;
2. Oleinik's condition `OleinikSecondOrderCond T (fun t ↦ t) (fun _ ↦ 1) (fun _ _ ↦ 1)` fails. -/
theorem ourCondition_not_implies_oleinikCondition {T : ℝ} (hT : 0 < T) :
    let a : ℝ → ℝ := fun t ↦ t
    let da : ℝ → ℝ := fun _ ↦ 1
    let a01 : ℝ → Symbol 1 ℂ ℂ 0 := fun _ ↦ oneSym0 1
    let a10 : ℝ → Symbol 1 ℂ ℂ 0 := fun _ ↦ 0
    let a00 : ℝ → Symbol 1 ℂ ℂ 0 := fun _ ↦ 0
    IsHigherOrderHyperbolicOp T (oleinikComparisonA a a01 a10 a00)
      (oleinikComparisonAprin a) (oleinikComparisonBdiff a01 a10 a00)
      (oleinikComparisonLam a) (oleinikComparisonDlam da) ∧
    MeetsHyperbolicLevi T (oleinikComparisonBdiff a01 a10 a00)
      (oleinikComparisonLam a) (oleinikComparisonDlam da) ∧
    (∀ (g : Fin 2 → 𝓢'(CoordinateSpace 1, ℂ)) (hg : ∀ k, MemSmoothSobolev (g k))
      (f : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hf : ∀ t, MemSmoothSobolev (f t)),
      (∀ r : ℝ, ContinuousOn (fun t ↦ (hf t).toBessel r) (Icc 0 T)) →
      (∃ u : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
        IsHigherOrderSmoothSol T (oleinikComparisonA a a01 a10 a00) g hg f hf u) ∧
      (∀ u₁ u₂ : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
        IsHigherOrderSmoothSol T (oleinikComparisonA a a01 a10 a00) g hg f hf u₁ →
        IsHigherOrderSmoothSol T (oleinikComparisonA a a01 a10 a00) g hg f hf u₂ →
        ∀ t ∈ Icc 0 T, u₁ t = u₂ t) ∧
      ∀ (u : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hu : ∀ t, MemSmoothSobolev (u t)),
        IsHigherOrderSmoothSol T (oleinikComparisonA a a01 a10 a00) g hg f hf u →
        ∀ t ∈ Icc 0 T, ∃ u_smooth : CoordinateSpace 1 → ℂ,
          ContDiff ℝ ∞ u_smooth ∧ ((hu t).toBessel 0).toLp =ᵐ[volume] u_smooth) ∧
    ¬ OleinikSecondOrderCond T (fun t ↦ t) (fun _ ↦ 1) (fun _ _ ↦ 1) := by
  intro a da a01 a10 a00
  have hPair := oleinik_comparison_hyperbolic_and_levi hT continuousOn_const
    (fun t _ ↦ (hasDerivAt_id t).hasDerivWithinAt)
    (continuousOnUniform_const (Icc 0 T) isUniform_oneSym0)
    (continuousOnUniform_zero (Icc 0 T)) (continuousOnUniform_zero (Icc 0 T))
    (fun t _ ↦ by simp)
  refine ⟨hPair.1, hPair.2, fun g hg f hf hf_cont ↦ main_theo hPair.1 hPair.2 g hg f hf hf_cont, ?_⟩
  rintro ⟨A, hA, C, hC, hOC⟩
  let t : ℝ := min T (1 / (C * A + 1))
  have hCA_pos : 0 < C * A + 1 := by positivity
  have ht_pos : 0 < t := lt_min hT (one_div_pos.mpr hCA_pos)
  have hbound := hOC t ⟨ht_pos.le, min_le_left _ _⟩ 0
  have hprod : t * (C * A + 1) ≤ 1 := (le_div_iff₀ hCA_pos).mp (min_le_right _ _)
  have hCAt_lt : C * A * t < 1 := by linarith
  have hCAt2_lt : C * A * t ^ 2 < t := by
    calc C * A * t ^ 2 = (C * A * t) * t := by ring
      _ < 1 * t := mul_lt_mul_of_pos_right hCAt_lt ht_pos
      _ = t := one_mul t
  have hneg : 0 < 2 * C * t := by positivity
  linarith [hbound]

end OleinikComparison

/-! ### Section 4.1: Example 4.1 (`\label{ex-order-2}`, lines 1310–1348, repaired) -/

section ExampleOrderTwo

/-- Principal-part symbols `A_{(2 - j)}` of Example 4.1 (`\label{ex-order-2}`, repaired from
`t^\alpha` to `(t + t₀)^{2\alpha + 2\beta}`):
`A_{(2)}(t, ξ) = (t + t₀)^{2\alpha + 2\beta} ξ^2` (`j = 0`) and
`A_{(1)}(t, ξ) = ((t + t₀)^{2\alpha} - (t + t₀)^{2\beta}) ξ` (`j = 1`). -/
def exOrderTwoAprin (α β : ℕ) (t₀ : ℝ) (j : Fin 2) (t : ℝ) :
    Symbol 1 ℂ ℂ ((2 - j.1 : ℕ) : ℝ) :=
  if h : j.1 = 0 then
    Symbol.inclusion (by rw [h]; norm_num)
      ((((t + t₀) ^ (2 * α + 2 * β) : ℝ) : ℂ) • coordXiProdSym 1 0 0)
  else
    Symbol.inclusion (by rw [show j.1 = 1 by omega]; norm_num)
      ((((t + t₀) ^ (2 * α) - (t + t₀) ^ (2 * β) : ℝ) : ℂ) • coordXiSym 1 0)

/-- Full operator symbols `A_{2 - j}` for Example 4.1 with time-dependent lower-order coefficients
`a_{0,1}(t) D_x + a_{0,0}(t) + a_{1,0}(t) D_t`. -/
def exOrderTwoA (α β : ℕ) (t₀ : ℝ) (a01 a10 a00 : ℝ → ℂ) (j : Fin 2) (t : ℝ) :
    Symbol 1 ℂ ℂ ((2 - j.1 : ℕ) : ℝ) :=
  if h : j.1 = 0 then
    exOrderTwoAprin α β t₀ j t +
      Symbol.inclusion (by rw [h]; norm_num) (a01 t • coordXiSym 1 0) +
      Symbol.inclusion (by rw [h]; norm_num) (a00 t • oneSym0 1)
  else
    exOrderTwoAprin α β t₀ j t +
      Symbol.inclusion (by rw [show j.1 = 1 by omega]; norm_num) (a10 t • oneSym0 1)

/-- Lower-order symbol difference `Bdiff j` for Example 4.1:
`Bdiff 0 = (a_{0,1}(t) ξ + a_{0,0}(t)) ⟨ξ⟩⁻¹` and `Bdiff 1 = a_{1,0}(t)`. -/
def exOrderTwoBdiff (a01 a10 a00 : ℝ → ℂ) (j : Fin 2) (t : ℝ) : Symbol 1 ℂ ℂ 0 :=
  if j.1 = 0 then
    Symbol.inclusion (by norm_num : (1 : ℝ) + (-1) ≤ 0)
      ((a01 t • coordXiSym 1 0 +
        Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 1) (a00 t • oneSym0 1)).comp
          (japaneseBracket 1 ℂ (-1)))
  else a10 t • oneSym0 1

/-- Characteristic roots `λ_0(t, ξ) = (t + t₀)^{2\alpha} ξ` and
`λ_1(t, ξ) = -(t + t₀)^{2\beta} ξ` of Example 4.1. -/
def exOrderTwoLam (α β : ℕ) (t₀ : ℝ) : ℕ → ℝ → Symbol 1 ℂ ℂ 1
  | 0, t => (((t + t₀) ^ (2 * α) : ℝ) : ℂ) • coordXiSym 1 0
  | 1, t => (-((t + t₀) ^ (2 * β) : ℝ) : ℂ) • coordXiSym 1 0
  | _ + 2, _ => 0

/-- Time derivatives `∂_t λ_0(t, ξ) = 2\alpha (t + t₀)^{2\alpha - 1} ξ` and
`∂_t λ_1(t, ξ) = -2\beta (t + t₀)^{2\beta - 1} ξ` of Example 4.1. -/
def exOrderTwoDlam (α β : ℕ) (t₀ : ℝ) : ℕ → ℝ → Symbol 1 ℂ ℂ 1
  | 0, t => (((2 * α : ℝ) * (t + t₀) ^ (2 * α - 1) : ℝ) : ℂ) • coordXiSym 1 0
  | 1, t => ((-((2 * β : ℝ) * (t + t₀) ^ (2 * β - 1)) : ℝ) : ℂ) • coordXiSym 1 0
  | _ + 2, _ => 0

@[simp]
theorem coefficient_exOrderTwoBdiff_one (a01 a10 a00 : ℝ → ℂ) (j : Fin 2) (t : ℝ)
    (x ξ : CoordinateSpace 1) :
    ((exOrderTwoBdiff a01 a10 a00 j t).coefficient (x, ξ)) 1 =
      if j.1 = 0 then
        (a01 t * (ξ 0 : ℂ) + a00 t) * (((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ)
      else a10 t := by
  by_cases hj : j.1 = 0
  · simp [exOrderTwoBdiff, hj, Symbol.coefficient_inclusion, Symbol.coefficient_comp]
    ring
  · simp [exOrderTwoBdiff, hj]

@[simp]
theorem coefficient_exOrderTwoLam_zero_one (α β : ℕ) (t₀ t : ℝ) (x ξ : CoordinateSpace 1) :
    ((exOrderTwoLam α β t₀ 0 t).coefficient (x, ξ)) 1 =
      (((t + t₀) ^ (2 * α) : ℝ) : ℂ) * (ξ 0 : ℂ) := by
  simp [exOrderTwoLam]

@[simp]
theorem coefficient_exOrderTwoLam_one_one (α β : ℕ) (t₀ t : ℝ) (x ξ : CoordinateSpace 1) :
    ((exOrderTwoLam α β t₀ 1 t).coefficient (x, ξ)) 1 =
      (-((t + t₀) ^ (2 * β) : ℝ) : ℂ) * (ξ 0 : ℂ) := by
  simp [exOrderTwoLam]

@[simp]
theorem coefficient_exOrderTwoDlam_zero_one (α β : ℕ) (t₀ t : ℝ) (x ξ : CoordinateSpace 1) :
    ((exOrderTwoDlam α β t₀ 0 t).coefficient (x, ξ)) 1 =
      (((2 * α : ℝ) * (t + t₀) ^ (2 * α - 1) : ℝ) : ℂ) * (ξ 0 : ℂ) := by
  simp [exOrderTwoDlam]

@[simp]
theorem coefficient_exOrderTwoDlam_one_one (α β : ℕ) (t₀ t : ℝ) (x ξ : CoordinateSpace 1) :
    ((exOrderTwoDlam α β t₀ 1 t).coefficient (x, ξ)) 1 =
      ((-((2 * β : ℝ) * (t + t₀) ^ (2 * β - 1)) : ℝ) : ℂ) * (ξ 0 : ℂ) := by
  simp [exOrderTwoDlam]

/-- **Example 4.1 (`\label{ex-order-2}`, lines 1310–1332, repaired)**:
For any `α, β : ℕ` (in particular `α, β ≥ 1`), `t₀ : ℝ`, `T > 0`, and continuous `a01, a10, a00`
on `[0, T]` satisfying the repaired Levi condition
`a_{0,1}(t) + (t + t₀)^{2\alpha} a_{1,0}(t) = D_t((t + t₀)^{2\alpha})`,
`IsHigherOrderHyperbolicOp` and `MeetsHyperbolicLevi` hold on `[0, T]`. -/
theorem ex_order_two_hyperbolic_and_levi {T : ℝ} (hT : 0 < T) (α β : ℕ) (t₀ : ℝ)
    {a01 a10 a00 : ℝ → ℂ} (ha01 : ContinuousOn a01 (Icc 0 T))
    (ha10 : ContinuousOn a10 (Icc 0 T)) (ha00 : ContinuousOn a00 (Icc 0 T))
    (hLevi : ∀ t ∈ Icc 0 T, a01 t + (((t + t₀) ^ (2 * α) : ℝ) : ℂ) * a10 t =
      (-I : ℂ) * ((2 * α : ℂ) * (((t + t₀) ^ (2 * α - 1) : ℝ) : ℂ))) :
    IsHigherOrderHyperbolicOp T (exOrderTwoA α β t₀ a01 a10 a00)
      (exOrderTwoAprin α β t₀) (exOrderTwoBdiff a01 a10 a00)
      (exOrderTwoLam α β t₀) (exOrderTwoDlam α β t₀) ∧
    MeetsHyperbolicLevi T (exOrderTwoBdiff a01 a10 a00)
      (exOrderTwoLam α β t₀) (exOrderTwoDlam α β t₀) := by
  let r0 : ℝ → ℝ := fun t ↦ (t + t₀) ^ (2 * α)
  let dr0 : ℝ → ℝ := fun t ↦ (2 * α : ℝ) * (t + t₀) ^ (2 * α - 1)
  let r1 : ℝ → ℝ := fun t ↦ -((t + t₀) ^ (2 * β))
  let dr1 : ℝ → ℝ := fun t ↦ -((2 * β : ℝ) * (t + t₀) ^ (2 * β - 1))
  let sa01 : ℝ → Symbol 1 ℂ ℂ 0 := fun t ↦ a01 t • oneSym0 1
  let sa10 : ℝ → Symbol 1 ℂ ℂ 0 := fun t ↦ a10 t • oneSym0 1
  let sa00 : ℝ → Symbol 1 ℂ ℂ 0 := fun t ↦ a00 t • oneSym0 1
  have hAprin_eq : exOrderTwoAprin α β t₀ = secondOrder1DAprin r0 r1 := funext (fin2_forall
    (funext fun t ↦ symbol_scalar_ext fun x ξ ↦ by
      simp only [exOrderTwoAprin, secondOrder1DAprin, r0, r1, Fin.val_zero, ↓reduceDIte,
        Symbol.coefficient_inclusion, Symbol.coefficient_smul, Pi.smul_apply, smul_apply,
        smul_eq_mul, coefficient_coordXiProdSym_one]; push_cast; rw [pow_add]; ring)
    (funext fun t ↦ symbol_scalar_ext fun x ξ ↦ by
      simp only [exOrderTwoAprin, secondOrder1DAprin, r0, r1, Fin.val_one, one_ne_zero,
        ↓reduceDIte, Symbol.coefficient_inclusion, Symbol.coefficient_smul, Pi.smul_apply,
        smul_apply, smul_eq_mul, coefficient_coordXiSym_one, sub_eq_add_neg]))
  have hA_eq : exOrderTwoA α β t₀ a01 a10 a00 = secondOrder1DA r0 r1 sa01 sa10 sa00 :=
    funext (fin2_forall
      (funext fun t ↦ symbol_scalar_ext fun x ξ ↦ by
        simp only [exOrderTwoA, secondOrder1DA, sa01, sa00, Fin.val_zero, ↓reduceDIte,
          Symbol.coefficient_add, Symbol.coefficient_inclusion, Symbol.coefficient_comp,
          Symbol.coefficient_smul, Pi.add_apply, Pi.smul_apply, add_apply, smul_apply,
          smul_eq_mul, clm_comp_apply_one, coefficient_oneSym0, ContinuousLinearMap.id_apply,
          mul_one, hAprin_eq])
      (funext fun t ↦ symbol_scalar_ext fun x ξ ↦ by
        simp only [exOrderTwoA, secondOrder1DA, sa10, Fin.val_one, one_ne_zero, ↓reduceDIte,
          Symbol.coefficient_add, Symbol.coefficient_inclusion, Symbol.coefficient_smul,
          Pi.add_apply, Pi.smul_apply, add_apply, smul_apply, smul_eq_mul, coefficient_oneSym0,
          ContinuousLinearMap.id_apply, mul_one, hAprin_eq]))
  have hB_eq : exOrderTwoBdiff a01 a10 a00 = secondOrder1DBdiff sa01 sa10 sa00 :=
    funext (fin2_forall
      (funext fun t ↦ symbol_scalar_ext fun x ξ ↦ by
        simp only [exOrderTwoBdiff, secondOrder1DBdiff, sa01, sa00, Fin.val_zero, ↓reduceIte,
          Symbol.coefficient_inclusion, Symbol.coefficient_comp, Symbol.coefficient_add,
          Symbol.coefficient_smul, Pi.add_apply, Pi.smul_apply, add_apply, smul_apply,
          smul_eq_mul, clm_comp_apply_one, coefficient_oneSym0, ContinuousLinearMap.id_apply,
          mul_one])
      (funext fun t ↦ by simp [exOrderTwoBdiff, secondOrder1DBdiff, sa10]))
  have hLam_eq : exOrderTwoLam α β t₀ = secondOrder1DLam r0 r1 :=
    funext fun k ↦ funext fun t ↦ by
      rcases k with _ | _ | k <;> simp [exOrderTwoLam, secondOrder1DLam, r0, r1]
  have hDlam_eq : exOrderTwoDlam α β t₀ = secondOrder1DDlam dr0 dr1 :=
    funext fun k ↦ funext fun t ↦ by
      rcases k with _ | _ | k <;> simp [exOrderTwoDlam, secondOrder1DDlam, dr0, dr1]
  rw [hA_eq, hAprin_eq, hB_eq, hLam_eq, hDlam_eq]
  have hr0 : ∀ t ∈ Icc 0 T, HasDerivWithinAt r0 (dr0 t) (Icc 0 T) t := fun t _ ↦
    (((hasDerivAt_id t).add_const t₀).pow (2 * α)).hasDerivWithinAt.congr_deriv (by
      dsimp [dr0]; simp)
  have hr1 : ∀ t ∈ Icc 0 T, HasDerivWithinAt r1 (dr1 t) (Icc 0 T) t := fun t _ ↦
    ((((hasDerivAt_id t).add_const t₀).pow (2 * β)).neg).hasDerivWithinAt.congr_deriv (by
      dsimp [dr1]; simp)
  refine ⟨secondOrder1D_isHyperbolic hT (by dsimp [dr0]; fun_prop) hr0
      (by dsimp [dr1]; fun_prop) hr1
      ((continuousOnUniform_const (Icc 0 T) isUniform_oneSym0).smul ha01)
      ((continuousOnUniform_const (Icc 0 T) isUniform_oneSym0).smul ha10)
      ((continuousOnUniform_const (Icc 0 T) isUniform_oneSym0).smul ha00),
    secondOrder1D_meetsLevi
      ((continuousOnUniform_const (Icc 0 T) isUniform_oneSym0).smul ha00) fun t ht ↦ ?_⟩
  apply symbol_scalar_ext; intro x ξ
  simp only [sa01, sa10, r0, dr0, Symbol.coefficient_add, Symbol.coefficient_smul, Pi.add_apply,
    Pi.smul_apply, add_apply, smul_apply, smul_eq_mul, coefficient_oneSym0,
    ContinuousLinearMap.id_apply, mul_one, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_ofNat]
  exact hLevi t ht

/-- **Example 4.1 `C^∞` well-posedness (`\label{ex-order-2}`, repaired)**:
under the repaired Levi condition, Example 4.1 has a unique smooth `H^∞` (`C^∞`) solution on
`[0, T]` for all smooth initial data and forcing. -/
theorem ex_order_two_wellPosed {T : ℝ} (hT : 0 < T) (α β : ℕ) (t₀ : ℝ)
    {a01 a10 a00 : ℝ → ℂ} (ha01 : ContinuousOn a01 (Icc 0 T))
    (ha10 : ContinuousOn a10 (Icc 0 T)) (ha00 : ContinuousOn a00 (Icc 0 T))
    (hLevi : ∀ t ∈ Icc 0 T, a01 t + (((t + t₀) ^ (2 * α) : ℝ) : ℂ) * a10 t =
      (-I : ℂ) * ((2 * α : ℂ) * (((t + t₀) ^ (2 * α - 1) : ℝ) : ℂ)))
    (g : Fin 2 → 𝓢'(CoordinateSpace 1, ℂ)) (hg : ∀ k, MemSmoothSobolev (g k))
    (f : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hf : ∀ t, MemSmoothSobolev (f t))
    (hf_cont : ∀ r : ℝ, ContinuousOn (fun t ↦ (hf t).toBessel r) (Icc 0 T)) :
    (∃ u : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol T (exOrderTwoA α β t₀ a01 a10 a00) g hg f hf u) ∧
    (∀ u₁ u₂ : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol T (exOrderTwoA α β t₀ a01 a10 a00) g hg f hf u₁ →
      IsHigherOrderSmoothSol T (exOrderTwoA α β t₀ a01 a10 a00) g hg f hf u₂ →
      ∀ t ∈ Icc 0 T, u₁ t = u₂ t) ∧
    ∀ (u : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hu : ∀ t, MemSmoothSobolev (u t)),
      IsHigherOrderSmoothSol T (exOrderTwoA α β t₀ a01 a10 a00) g hg f hf u →
      ∀ t ∈ Icc 0 T, ∃ u_smooth : CoordinateSpace 1 → ℂ,
        ContDiff ℝ ∞ u_smooth ∧ ((hu t).toBessel 0).toLp =ᵐ[volume] u_smooth :=
  let ⟨hHyp, hLevi'⟩ := ex_order_two_hyperbolic_and_levi hT α β t₀ ha01 ha10 ha00 hLevi
  main_theo hHyp hLevi' g hg f hf hf_cont

/-- **Example 4.1 bullet 2 (unshifted `[0, T]`, repaired)**:
with `t₀ = 0`, `a_{1,0} = 0`, and `a_{0,1}(t) = -i (2α) t^{2α - 1}` (valid for all `α, β : ℕ`,
in particular `α ≥ 1`), the Cauchy problem is `C^∞` well-posed on `[0, T]` for every continuous
`a_{0,0}(t)`. -/
theorem ex_order_two_bullet_two_wellPosed {T : ℝ} (hT : 0 < T) (α β : ℕ)
    {a00 : ℝ → ℂ} (ha00 : ContinuousOn a00 (Icc 0 T))
    (g : Fin 2 → 𝓢'(CoordinateSpace 1, ℂ)) (hg : ∀ k, MemSmoothSobolev (g k))
    (f : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hf : ∀ t, MemSmoothSobolev (f t))
    (hf_cont : ∀ r : ℝ, ContinuousOn (fun t ↦ (hf t).toBessel r) (Icc 0 T)) :
    let a01 : ℝ → ℂ := fun t ↦ (-I : ℂ) * ((2 * α : ℂ) * ((t ^ (2 * α - 1) : ℝ) : ℂ))
    (∃ u : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol T (exOrderTwoA α β 0 a01 0 a00) g hg f hf u) ∧
    (∀ u₁ u₂ : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol T (exOrderTwoA α β 0 a01 0 a00) g hg f hf u₁ →
      IsHigherOrderSmoothSol T (exOrderTwoA α β 0 a01 0 a00) g hg f hf u₂ →
      ∀ t ∈ Icc 0 T, u₁ t = u₂ t) ∧
    ∀ (u : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hu : ∀ t, MemSmoothSobolev (u t)),
      IsHigherOrderSmoothSol T (exOrderTwoA α β 0 a01 0 a00) g hg f hf u →
      ∀ t ∈ Icc 0 T, ∃ u_smooth : CoordinateSpace 1 → ℂ,
        ContDiff ℝ ∞ u_smooth ∧ ((hu t).toBessel 0).toLp =ᵐ[volume] u_smooth := by
  intro a01
  refine ex_order_two_wellPosed hT α β 0 (by fun_prop) continuousOn_const ha00 (fun t _ ↦ ?_)
    g hg f hf hf_cont
  dsimp only [a01]; rw [add_zero, show ({ re := 0, im := 0 } : ℂ) = 0 from rfl, mul_zero, add_zero]

/-- **Example 4.1 bullets 1 & 3 (time-shifted `[t₀, t₀ + T]`, `0 < t₀`, repaired)**:
for `α ≥ 1`, `0 < t₀`, and continuous `a_{0,0}(t)`:
- Bullet 1 (`a_{0,1} = 0`, `a_{1,0}(t) = -i (2α) (t + t₀)⁻¹`) is `C^∞` well-posed on `[0, T]`;
- Bullet 3 (`a_{0,1}(t) = -i α (t + t₀)^{2α - 1}`, `a_{1,0}(t) = -i α (t + t₀)⁻¹`) is `C^∞`
  well-posed on `[0, T]`. -/
theorem ex_order_two_shifted_bullets_wellPosed {T t₀ : ℝ} (hT : 0 < T) (ht₀ : 0 < t₀)
    {α β : ℕ} (hα : 1 ≤ α) {a00 : ℝ → ℂ} (ha00 : ContinuousOn a00 (Icc 0 T))
    (g : Fin 2 → 𝓢'(CoordinateSpace 1, ℂ)) (hg : ∀ k, MemSmoothSobolev (g k))
    (f : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hf : ∀ t, MemSmoothSobolev (f t))
    (hf_cont : ∀ r : ℝ, ContinuousOn (fun t ↦ (hf t).toBessel r) (Icc 0 T)) :
    let a10_b1 : ℝ → ℂ := fun t ↦ (-I : ℂ) * ((2 * α : ℂ) * (((t + t₀)⁻¹ : ℝ) : ℂ))
    let a01_b3 : ℝ → ℂ := fun t ↦ (-I : ℂ) * ((α : ℂ) * (((t + t₀) ^ (2 * α - 1) : ℝ) : ℂ))
    let a10_b3 : ℝ → ℂ := fun t ↦ (-I : ℂ) * ((α : ℂ) * (((t + t₀)⁻¹ : ℝ) : ℂ))
    ((∃ u : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
        IsHigherOrderSmoothSol T (exOrderTwoA α β t₀ 0 a10_b1 a00) g hg f hf u) ∧
      (∀ u₁ u₂ : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
        IsHigherOrderSmoothSol T (exOrderTwoA α β t₀ 0 a10_b1 a00) g hg f hf u₁ →
        IsHigherOrderSmoothSol T (exOrderTwoA α β t₀ 0 a10_b1 a00) g hg f hf u₂ →
        ∀ t ∈ Icc 0 T, u₁ t = u₂ t) ∧
      ∀ (u : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hu : ∀ t, MemSmoothSobolev (u t)),
        IsHigherOrderSmoothSol T (exOrderTwoA α β t₀ 0 a10_b1 a00) g hg f hf u →
        ∀ t ∈ Icc 0 T, ∃ u_smooth : CoordinateSpace 1 → ℂ,
          ContDiff ℝ ∞ u_smooth ∧ ((hu t).toBessel 0).toLp =ᵐ[volume] u_smooth) ∧
    ((∃ u : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
        IsHigherOrderSmoothSol T (exOrderTwoA α β t₀ a01_b3 a10_b3 a00) g hg f hf u) ∧
      (∀ u₁ u₂ : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
        IsHigherOrderSmoothSol T (exOrderTwoA α β t₀ a01_b3 a10_b3 a00) g hg f hf u₁ →
        IsHigherOrderSmoothSol T (exOrderTwoA α β t₀ a01_b3 a10_b3 a00) g hg f hf u₂ →
        ∀ t ∈ Icc 0 T, u₁ t = u₂ t) ∧
      ∀ (u : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hu : ∀ t, MemSmoothSobolev (u t)),
        IsHigherOrderSmoothSol T (exOrderTwoA α β t₀ a01_b3 a10_b3 a00) g hg f hf u →
        ∀ t ∈ Icc 0 T, ∃ u_smooth : CoordinateSpace 1 → ℂ,
          ContDiff ℝ ∞ u_smooth ∧ ((hu t).toBessel 0).toLp =ᵐ[volume] u_smooth) := by
  intro a10_b1 a01_b3 a10_b3
  have hne : ∀ t ∈ Icc 0 T, t + t₀ ≠ 0 := fun t ht ↦ by linarith [ht.1]
  have hpow : ∀ t ∈ Icc 0 T, (((t + t₀) ^ (2 * α) : ℝ) : ℂ) * (((t + t₀)⁻¹ : ℝ) : ℂ) =
      (((t + t₀) ^ (2 * α - 1) : ℝ) : ℂ) := fun t ht ↦ by
    rw [← Complex.ofReal_mul]; congr 1
    nth_rw 1 [show 2 * α = (2 * α - 1) + 1 by omega]
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ (hne t ht), mul_one]
  have hinv_c : ContinuousOn (fun t ↦ (((t + t₀)⁻¹ : ℝ) : ℂ)) (Icc 0 T) :=
    Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.inv₀ (by fun_prop) hne)
  refine ⟨ex_order_two_wellPosed hT α β t₀ continuousOn_const
      (continuousOn_const.mul (continuousOn_const.mul hinv_c)) ha00 (fun t ht ↦ ?_)
      g hg f hf hf_cont,
    ex_order_two_wellPosed hT α β t₀ (by fun_prop)
      (continuousOn_const.mul (continuousOn_const.mul hinv_c)) ha00 (fun t ht ↦ ?_)
      g hg f hf hf_cont⟩
  · change (0 : ℂ) + (((t + t₀) ^ (2 * α) : ℝ) : ℂ) * a10_b1 t = _
    dsimp only [a10_b1]; linear_combination 2 * (α : ℂ) * (-I : ℂ) * hpow t ht
  · dsimp only [a01_b3, a10_b3]; simp only [Pi.mul_apply]
    linear_combination (-I : ℂ) * (α : ℂ) * hpow t ht

end ExampleOrderTwo

/-! ### Section 4.1: `cos²(t)` / `1 + sin²(t)` Example (lines 1349–1371, repaired) -/

section ExampleCosSq

/-- Principal-part symbols `A_{(2 - j)}` of the `cos²(t)` / `1 + sin²(t)` example (line 1360):
`A_{(2)}(t, ξ) = -cos²(t) (1 + sin²(t)) ξ^2` (`j = 0`) and `A_{(1)}(t, ξ) = 2 ξ` (`j = 1`). -/
def exCosSqAprin (j : Fin 2) (t : ℝ) : Symbol 1 ℂ ℂ ((2 - j.1 : ℕ) : ℝ) :=
  if h : j.1 = 0 then
    Symbol.inclusion (by rw [h]; norm_num)
      ((-(Real.cos t ^ 2 * (1 + Real.sin t ^ 2)) : ℂ) • coordXiProdSym 1 0 0)
  else
    Symbol.inclusion (by rw [show j.1 = 1 by omega]; norm_num) ((2 : ℂ) • coordXiSym 1 0)

/-- Full operator symbols `A_{2 - j}` of the `cos²(t)` / `1 + sin²(t)` example with
`(t, x)`-dependent lower-order terms `a_{0,1}(t, x) D_x + a_{0,0}(t, x) + a_{1,0}(t, x) D_t`. -/
def exCosSqA (a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0) (j : Fin 2) (t : ℝ) :
    Symbol 1 ℂ ℂ ((2 - j.1 : ℕ) : ℝ) :=
  if h : j.1 = 0 then
    exCosSqAprin j t +
      Symbol.inclusion (by rw [h]; norm_num) ((a01 t).comp (coordXiSym 1 0)) +
      Symbol.inclusion (by rw [h]; norm_num) (a00 t)
  else
    exCosSqAprin j t +
      Symbol.inclusion (by rw [show j.1 = 1 by omega]; norm_num) (a10 t)

/-- Lower-order symbol difference `Bdiff j` for the `cos²(t)` / `1 + sin²(t)` example. -/
def exCosSqBdiff (a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0) (j : Fin 2) (t : ℝ) : Symbol 1 ℂ ℂ 0 :=
  secondOrder1DBdiff a01 a10 a00 j t

/-- Characteristic roots `λ_0(t, ξ) = cos²(t) ξ` and `λ_1(t, ξ) = (1 + sin²(t)) ξ`. -/
def exCosSqLam : ℕ → ℝ → Symbol 1 ℂ ℂ 1
  | 0, t => ((Real.cos t ^ 2 : ℝ) : ℂ) • coordXiSym 1 0
  | 1, t => ((1 + Real.sin t ^ 2 : ℝ) : ℂ) • coordXiSym 1 0
  | _ + 2, _ => 0

/-- Time derivatives `∂_t λ_0(t, ξ) = -2 sin(t) cos(t) ξ` and
`∂_t λ_1(t, ξ) = 2 sin(t) cos(t) ξ`. -/
def exCosSqDlam : ℕ → ℝ → Symbol 1 ℂ ℂ 1
  | 0, t => ((-2 * Real.sin t * Real.cos t : ℝ) : ℂ) • coordXiSym 1 0
  | 1, t => ((2 * Real.sin t * Real.cos t : ℝ) : ℂ) • coordXiSym 1 0
  | _ + 2, _ => 0

@[simp]
theorem coefficient_exCosSqBdiff_one (a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0) (j : Fin 2) (t : ℝ)
    (x ξ : CoordinateSpace 1) :
    ((exCosSqBdiff a01 a10 a00 j t).coefficient (x, ξ)) 1 =
      if j.1 = 0 then
        (((a01 t).coefficient (x, ξ)) 1 * (ξ 0 : ℂ) + ((a00 t).coefficient (x, ξ)) 1) *
          (((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ)
      else ((a10 t).coefficient (x, ξ)) 1 := by
  by_cases hj : j.1 = 0
  · simp only [exCosSqBdiff, secondOrder1DBdiff, hj, ↓reduceIte, Symbol.coefficient_inclusion,
      Symbol.coefficient_comp, Symbol.coefficient_add, Pi.add_apply, add_apply,
      clm_comp_apply_one, coefficient_japaneseBracket, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, coefficient_coordXiSym_one]
  · simp [exCosSqBdiff, secondOrder1DBdiff, hj]

@[simp]
theorem coefficient_exCosSqLam_zero_one (t : ℝ) (x ξ : CoordinateSpace 1) :
    ((exCosSqLam 0 t).coefficient (x, ξ)) 1 = ((Real.cos t ^ 2 : ℝ) : ℂ) * (ξ 0 : ℂ) := by
  simp [exCosSqLam]

@[simp]
theorem coefficient_exCosSqLam_one_one (t : ℝ) (x ξ : CoordinateSpace 1) :
    ((exCosSqLam 1 t).coefficient (x, ξ)) 1 = ((1 + Real.sin t ^ 2 : ℝ) : ℂ) * (ξ 0 : ℂ) := by
  simp [exCosSqLam]

@[simp]
theorem coefficient_exCosSqDlam_zero_one (t : ℝ) (x ξ : CoordinateSpace 1) :
    ((exCosSqDlam 0 t).coefficient (x, ξ)) 1 =
      ((-2 * Real.sin t * Real.cos t : ℝ) : ℂ) * (ξ 0 : ℂ) := by
  simp [exCosSqDlam]

@[simp]
theorem coefficient_exCosSqDlam_one_one (t : ℝ) (x ξ : CoordinateSpace 1) :
    ((exCosSqDlam 1 t).coefficient (x, ξ)) 1 =
      ((2 * Real.sin t * Real.cos t : ℝ) : ℂ) * (ξ 0 : ℂ) := by
  simp [exCosSqDlam]

/-- **Unconditional hyperbolicity of the `cos²(t)` / `1 + sin²(t)` operator**:
`IsHigherOrderHyperbolicOp` holds on `[0, T]` for arbitrary continuous `a01, a10, a00`. -/
theorem ex_cos_sq_hyperbolic {T : ℝ} (hT : 0 < T) {a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0}
    (ha01 : ContinuousOnUniform (Icc 0 T) a01) (ha10 : ContinuousOnUniform (Icc 0 T) a10)
    (ha00 : ContinuousOnUniform (Icc 0 T) a00) :
    IsHigherOrderHyperbolicOp T (exCosSqA a01 a10 a00) exCosSqAprin
      (exCosSqBdiff a01 a10 a00) exCosSqLam exCosSqDlam := by
  let r0 : ℝ → ℝ := fun t ↦ Real.cos t ^ 2
  let dr0 : ℝ → ℝ := fun t ↦ -2 * Real.sin t * Real.cos t
  let r1 : ℝ → ℝ := fun t ↦ 1 + Real.sin t ^ 2
  let dr1 : ℝ → ℝ := fun t ↦ 2 * Real.sin t * Real.cos t
  have hAprin_eq : exCosSqAprin = secondOrder1DAprin r0 r1 := funext (fin2_forall
    (funext fun t ↦ symbol_scalar_ext fun x ξ ↦ by
      simp [exCosSqAprin, secondOrder1DAprin, r0, r1])
    (funext fun t ↦ symbol_scalar_ext fun x ξ ↦ by
      simp only [exCosSqAprin, secondOrder1DAprin, r0, r1, Fin.val_one, one_ne_zero, ↓reduceDIte,
        Symbol.coefficient_inclusion, Symbol.coefficient_smul, Pi.smul_apply, smul_apply,
        smul_eq_mul, coefficient_coordXiSym_one]
      rw [show (Real.cos t ^ 2 + (1 + Real.sin t ^ 2) : ℝ) = 2 by
        linarith [Real.cos_sq_add_sin_sq t]]
      push_cast; ring))
  have hA_eq : exCosSqA a01 a10 a00 = secondOrder1DA r0 r1 a01 a10 a00 := funext (fin2_forall
    (funext fun t ↦ by simp [exCosSqA, secondOrder1DA, hAprin_eq])
    (funext fun t ↦ by simp [exCosSqA, secondOrder1DA, hAprin_eq]))
  have hLam_eq : exCosSqLam = secondOrder1DLam r0 r1 :=
    funext fun k ↦ funext fun t ↦ by rcases k with _ | _ | k <;> rfl
  have hDlam_eq : exCosSqDlam = secondOrder1DDlam dr0 dr1 :=
    funext fun k ↦ funext fun t ↦ by rcases k with _ | _ | k <;> rfl
  rw [hA_eq, hAprin_eq, show exCosSqBdiff a01 a10 a00 = secondOrder1DBdiff a01 a10 a00 from rfl,
    hLam_eq, hDlam_eq]
  have hr0 : ∀ t ∈ Icc 0 T, HasDerivWithinAt r0 (dr0 t) (Icc 0 T) t := fun t _ ↦
    ((Real.hasDerivAt_cos t).pow 2).hasDerivWithinAt.congr_deriv (by dsimp [dr0]; ring)
  have hr1 : ∀ t ∈ Icc 0 T, HasDerivWithinAt r1 (dr1 t) (Icc 0 T) t := fun t _ ↦
    ((hasDerivAt_const t (1 : ℝ)).add ((Real.hasDerivAt_sin t).pow 2)).hasDerivWithinAt.congr_deriv
      (by dsimp [dr1]; ring)
  exact secondOrder1D_isHyperbolic hT (by dsimp [dr0]; fun_prop) hr0 (by dsimp [dr1]; fun_prop) hr1
    ha01 ha10 ha00

/-- **Section 4.1 `cos²(t)` / `1 + sin²(t)` hyperbolicity & repaired Levi condition (lines
1349–1371)**: under `a_{0,1}(t) + cos²(t) a_{1,0}(t) = 2 i sin(t) cos(t)` (`= D_t(cos² t)`),
both `IsHigherOrderHyperbolicOp` and `MeetsHyperbolicLevi` hold on `[0, T]`. -/
theorem ex_cos_sq_hyperbolic_and_levi {T : ℝ} (hT : 0 < T)
    {a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0} (ha01 : ContinuousOnUniform (Icc 0 T) a01)
    (ha10 : ContinuousOnUniform (Icc 0 T) a10) (ha00 : ContinuousOnUniform (Icc 0 T) a00)
    (hLevi : ∀ t ∈ Icc 0 T, a01 t + (Real.cos t ^ 2 : ℂ) • a10 t =
      ((2 : ℂ) * I * (Real.sin t : ℂ) * (Real.cos t : ℂ)) • oneSym0 1) :
    IsHigherOrderHyperbolicOp T (exCosSqA a01 a10 a00) exCosSqAprin
      (exCosSqBdiff a01 a10 a00) exCosSqLam exCosSqDlam ∧
    MeetsHyperbolicLevi T (exCosSqBdiff a01 a10 a00) exCosSqLam exCosSqDlam := by
  refine ⟨ex_cos_sq_hyperbolic hT ha01 ha10 ha00, ?_⟩
  let r0 : ℝ → ℝ := fun t ↦ Real.cos t ^ 2
  let dr0 : ℝ → ℝ := fun t ↦ -2 * Real.sin t * Real.cos t
  let r1 : ℝ → ℝ := fun t ↦ 1 + Real.sin t ^ 2
  let dr1 : ℝ → ℝ := fun t ↦ 2 * Real.sin t * Real.cos t
  have hLam_eq : exCosSqLam = secondOrder1DLam r0 r1 :=
    funext fun k ↦ funext fun t ↦ by rcases k with _ | _ | k <;> rfl
  have hDlam_eq : exCosSqDlam = secondOrder1DDlam dr0 dr1 :=
    funext fun k ↦ funext fun t ↦ by rcases k with _ | _ | k <;> rfl
  rw [show exCosSqBdiff a01 a10 a00 = secondOrder1DBdiff a01 a10 a00 from rfl, hLam_eq, hDlam_eq]
  refine secondOrder1D_meetsLevi ha00 fun t ht ↦ ?_
  simp only [r0, dr0, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat]
  rw [hLevi t ht]; congr 1; ring

/-- **Section 4.1 `cos²(t)` / `1 + sin²(t)` `C^∞` well-posedness (repaired)**:
under `a_{0,1}(t) + cos²(t) a_{1,0}(t) = 2 i sin(t) cos(t)`, the Cauchy problem is `C^∞`
well-posed on `[0, T]`. -/
theorem ex_cos_sq_wellPosed {T : ℝ} (hT : 0 < T) {a01 a10 a00 : ℝ → Symbol 1 ℂ ℂ 0}
    (ha01 : ContinuousOnUniform (Icc 0 T) a01) (ha10 : ContinuousOnUniform (Icc 0 T) a10)
    (ha00 : ContinuousOnUniform (Icc 0 T) a00)
    (hLevi : ∀ t ∈ Icc 0 T, a01 t + (Real.cos t ^ 2 : ℂ) • a10 t =
      ((2 : ℂ) * I * (Real.sin t : ℂ) * (Real.cos t : ℂ)) • oneSym0 1)
    (g : Fin 2 → 𝓢'(CoordinateSpace 1, ℂ)) (hg : ∀ k, MemSmoothSobolev (g k))
    (f : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hf : ∀ t, MemSmoothSobolev (f t))
    (hf_cont : ∀ r : ℝ, ContinuousOn (fun t ↦ (hf t).toBessel r) (Icc 0 T)) :
    (∃ u : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol T (exCosSqA a01 a10 a00) g hg f hf u) ∧
    (∀ u₁ u₂ : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol T (exCosSqA a01 a10 a00) g hg f hf u₁ →
      IsHigherOrderSmoothSol T (exCosSqA a01 a10 a00) g hg f hf u₂ →
      ∀ t ∈ Icc 0 T, u₁ t = u₂ t) ∧
    ∀ (u : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hu : ∀ t, MemSmoothSobolev (u t)),
      IsHigherOrderSmoothSol T (exCosSqA a01 a10 a00) g hg f hf u →
      ∀ t ∈ Icc 0 T, ∃ u_smooth : CoordinateSpace 1 → ℂ,
        ContDiff ℝ ∞ u_smooth ∧ ((hu t).toBessel 0).toLp =ᵐ[volume] u_smooth :=
  let ⟨hHyp, hLevi'⟩ := ex_cos_sq_hyperbolic_and_levi hT ha01 ha10 ha00 hLevi
  main_theo hHyp hLevi' g hg f hf hf_cont

/-- **Specialization `a_{1,0} = 0`, `a_{0,1}(t) = 2 i sin(t) cos(t)`** of the `cos²(t)` /
`1 + sin²(t)` example (repairing `i sin(t)` in line 1370). -/
theorem ex_cos_sq_zero_a10_wellPosed {T : ℝ} (hT : 0 < T) {a00 : ℝ → Symbol 1 ℂ ℂ 0}
    (ha00 : ContinuousOnUniform (Icc 0 T) a00)
    (g : Fin 2 → 𝓢'(CoordinateSpace 1, ℂ)) (hg : ∀ k, MemSmoothSobolev (g k))
    (f : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hf : ∀ t, MemSmoothSobolev (f t))
    (hf_cont : ∀ r : ℝ, ContinuousOn (fun t ↦ (hf t).toBessel r) (Icc 0 T)) :
    let a01 : ℝ → Symbol 1 ℂ ℂ 0 := fun t ↦
      ((2 : ℂ) * I * (Real.sin t : ℂ) * (Real.cos t : ℂ)) • oneSym0 1
    (∃ u : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol T (exCosSqA a01 0 a00) g hg f hf u) ∧
    (∀ u₁ u₂ : ℝ → 𝓢'(CoordinateSpace 1, ℂ),
      IsHigherOrderSmoothSol T (exCosSqA a01 0 a00) g hg f hf u₁ →
      IsHigherOrderSmoothSol T (exCosSqA a01 0 a00) g hg f hf u₂ →
      ∀ t ∈ Icc 0 T, u₁ t = u₂ t) ∧
    ∀ (u : ℝ → 𝓢'(CoordinateSpace 1, ℂ)) (hu : ∀ t, MemSmoothSobolev (u t)),
      IsHigherOrderSmoothSol T (exCosSqA a01 0 a00) g hg f hf u →
      ∀ t ∈ Icc 0 T, ∃ u_smooth : CoordinateSpace 1 → ℂ,
        ContDiff ℝ ∞ u_smooth ∧ ((hu t).toBessel 0).toLp =ᵐ[volume] u_smooth := by
  intro a01
  exact ex_cos_sq_wellPosed hT
    ((continuousOnUniform_const (Icc 0 T) isUniform_oneSym0).smul (by fun_prop))
    (continuousOnUniform_zero (Icc 0 T)) ha00 (fun t _ ↦ by simp) g hg f hf hf_cont

end ExampleCosSq

/-! ### Section 4.1: Two-Dimensional Example 4.3 (`\label{ex_R_2}`, lines 1373–1399) -/

section ExampleRTwo

/-- Principal-part symbols `A_{(2 - j)}` of Example 4.3 in `ℝ²` (`\label{ex_R_2}`, line 1377):
`A_{(2)}(t, ξ) = -a₁(t) a₂(t) ξ₀ ξ₁` (`j = 0`) and
`A_{(1)}(t, ξ) = a₁(t) ξ₀ + a₂(t) ξ₁` (`j = 1`). -/
def exR2Aprin (a1 a2 : ℝ → ℝ) (j : Fin 2) (t : ℝ) : Symbol 2 ℂ ℂ ((2 - j.1 : ℕ) : ℝ) :=
  if h : j.1 = 0 then
    Symbol.inclusion (by rw [h]; norm_num) (((-(a1 t * a2 t) : ℝ) : ℂ) • coordXiProdSym 2 0 1)
  else
    Symbol.inclusion (by rw [show j.1 = 1 by omega]; norm_num)
      ((a1 t : ℂ) • coordXiSym 2 0 + (a2 t : ℂ) • coordXiSym 2 1)

/-- Full operator symbols `A_{2 - j}` of Example 4.3 in `ℝ²` with lower-order terms
`a^{(1)}_{0,1}(t) D_{x₁} + a^{(2)}_{0,1}(t) D_{x₂} + a_{1,0}(t) D_t + a_{0,0}(t, x)`. -/
def exR2A (a1 a2 : ℝ → ℝ) (a01_1 a01_2 a10 : ℝ → ℂ) (a00 : ℝ → Symbol 2 ℂ ℂ 0)
    (j : Fin 2) (t : ℝ) : Symbol 2 ℂ ℂ ((2 - j.1 : ℕ) : ℝ) :=
  if h : j.1 = 0 then
    exR2Aprin a1 a2 j t +
      Symbol.inclusion (by rw [h]; norm_num)
        (a01_1 t • coordXiSym 2 0 + a01_2 t • coordXiSym 2 1) +
      Symbol.inclusion (by rw [h]; norm_num) (a00 t)
  else
    exR2Aprin a1 a2 j t +
      Symbol.inclusion (by rw [show j.1 = 1 by omega]; norm_num) (a10 t • oneSym0 2)

/-- Lower-order symbol difference `Bdiff j` for Example 4.3 in `ℝ²`. -/
def exR2Bdiff (a01_1 a01_2 a10 : ℝ → ℂ) (a00 : ℝ → Symbol 2 ℂ ℂ 0) (j : Fin 2) (t : ℝ) :
    Symbol 2 ℂ ℂ 0 :=
  if j.1 = 0 then
    Symbol.inclusion (by norm_num : (1 : ℝ) + (-1) ≤ 0)
      ((a01_1 t • coordXiSym 2 0 + a01_2 t • coordXiSym 2 1 +
        Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 1) (a00 t)).comp
          (japaneseBracket 2 ℂ (-1)))
  else a10 t • oneSym0 2

/-- Characteristic roots `λ_0(t, ξ) = a₁(t) ξ₀` and `λ_1(t, ξ) = a₂(t) ξ₁` of Example 4.3. -/
def exR2Lam (a1 a2 : ℝ → ℝ) : ℕ → ℝ → Symbol 2 ℂ ℂ 1
  | 0, t => (a1 t : ℂ) • coordXiSym 2 0
  | 1, t => (a2 t : ℂ) • coordXiSym 2 1
  | _ + 2, _ => 0

/-- Time derivatives `∂_t λ_0(t, ξ) = a₁'(t) ξ₀` and `∂_t λ_1(t, ξ) = a₂'(t) ξ₁`. -/
def exR2Dlam (da1 da2 : ℝ → ℝ) : ℕ → ℝ → Symbol 2 ℂ ℂ 1
  | 0, t => (da1 t : ℂ) • coordXiSym 2 0
  | 1, t => (da2 t : ℂ) • coordXiSym 2 1
  | _ + 2, _ => 0

/-- **Example 4.3 (`\label{ex_R_2}`, lines 1373–1399)**:
in `n = 2` space dimensions, for `a₁, a₂ ∈ C¹([0, T], ℝ)` and `a^{(1)}_{0,1}, a^{(2)}_{0,1},
a_{1,0} ∈ C([0, T], ℂ)`, `a_{0,0} ∈ C([0, T], S⁰)` satisfying `a^{(2)}_{0,1} = 0` and
`a^{(1)}_{0,1}(t) + a_{1,0}(t) a₁(t) = D_t a₁(t)`, both `IsHigherOrderHyperbolicOp` and
`MeetsHyperbolicLevi` hold on `[0, T]`. -/
theorem ex_r2_hyperbolic_and_levi {T : ℝ} (hT : 0 < T) {a1 da1 a2 da2 : ℝ → ℝ}
    (hda1 : ContinuousOn da1 (Icc 0 T))
    (ha1 : ∀ t ∈ Icc 0 T, HasDerivWithinAt a1 (da1 t) (Icc 0 T) t)
    (hda2 : ContinuousOn da2 (Icc 0 T))
    (ha2 : ∀ t ∈ Icc 0 T, HasDerivWithinAt a2 (da2 t) (Icc 0 T) t)
    {a01_1 a01_2 a10 : ℝ → ℂ} (ha01_1 : ContinuousOn a01_1 (Icc 0 T))
    (ha01_2 : ContinuousOn a01_2 (Icc 0 T)) (ha10 : ContinuousOn a10 (Icc 0 T))
    {a00 : ℝ → Symbol 2 ℂ ℂ 0} (ha00 : ContinuousOnUniform (Icc 0 T) a00)
    (h01_2 : ∀ t ∈ Icc 0 T, a01_2 t = 0)
    (hLevi : ∀ t ∈ Icc 0 T, a01_1 t + a10 t * (a1 t : ℂ) = (-I : ℂ) * (da1 t : ℂ)) :
    IsHigherOrderHyperbolicOp T (exR2A a1 a2 a01_1 a01_2 a10 a00) (exR2Aprin a1 a2)
      (exR2Bdiff a01_1 a01_2 a10 a00) (exR2Lam a1 a2) (exR2Dlam da1 da2) ∧
    MeetsHyperbolicLevi T (exR2Bdiff a01_1 a01_2 a10 a00)
      (exR2Lam a1 a2) (exR2Dlam da1 da2) := by
  have ha1_c : ContinuousOn a1 (Icc 0 T) := fun t ht ↦ (ha1 t ht).continuousWithinAt
  have ha2_c : ContinuousOn a2 (Icc 0 T) := fun t ht ↦ (ha2 t ht).continuousWithinAt
  have ha01_c := ((continuousOnUniform_const (Icc 0 T) (isUniform_coordXiSym 2 0)).smul ha01_1).add
    ((continuousOnUniform_const (Icc 0 T) (isUniform_coordXiSym 2 1)).smul ha01_2)
  have hAprin_c : ∀ j : Fin 2, ContinuousOnUniform (Icc 0 T) (exR2Aprin a1 a2 j) := fin2_forall
    (continuousOnUniform_congr ((continuousOnUniform_real_smul ((ha1_c.mul ha2_c).neg)
      (isUniform_coordXiProdSym 2 0 1)).inclusion (by norm_num [Fin.val_zero]))
      fun t ↦ by simp [exR2Aprin])
    (continuousOnUniform_congr (((continuousOnUniform_real_smul ha1_c
      (isUniform_coordXiSym 2 0)).add (continuousOnUniform_real_smul ha2_c
        (isUniform_coordXiSym 2 1))).inclusion (by norm_num [Fin.val_one]))
      fun t ↦ by simp [exR2Aprin])
  have hA_c : ∀ j : Fin 2, ContinuousOnUniform (Icc 0 T) (exR2A a1 a2 a01_1 a01_2 a10 a00 j) :=
    fin2_forall
      (continuousOnUniform_congr
        (((hAprin_c 0).add (ha01_c.inclusion (by norm_num [Fin.val_zero]))).add
          (ha00.inclusion (by norm_num [Fin.val_zero]))) fun t ↦ by simp [exR2A])
      (continuousOnUniform_congr ((hAprin_c 1).add (((continuousOnUniform_const (Icc 0 T)
        isUniform_oneSym0).smul ha10).inclusion (by norm_num [Fin.val_one])))
        fun t ↦ by simp [exR2A])
  have hB_c : ∀ j : Fin 2, ContinuousOnUniform (Icc 0 T) (exR2Bdiff a01_1 a01_2 a10 a00 j) :=
    fin2_forall
      (continuousOnUniform_congr (((ha01_c.add (ha00.inclusion (by norm_num : (0 : ℝ) ≤ 1))).comp
        (continuousOnUniform_const (Icc 0 T) (isUniform_japaneseBracket (-1)))).inclusion
          (by norm_num)) fun t ↦ by simp [exR2Bdiff])
      (continuousOnUniform_congr ((continuousOnUniform_const (Icc 0 T) isUniform_oneSym0).smul ha10)
        fun t ↦ by simp [exR2Bdiff])
  refine ⟨?_, ?_⟩
  · rw [isHigherOrderHyperbolicOp_iff]
    refine ⟨hT, by decide, le_rfl, hA_c, hAprin_c, ?_, hB_c, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fin2_forall
        (fun _ _ ↦ by simpa only [exR2Aprin, Fin.val_zero, ↓reduceDIte] using
          ((isSpatialConst_coordXiProdSym 2 0 1).smul _).inclusion _)
        (fun _ _ ↦ by simpa only [exR2Aprin, Fin.val_one, one_ne_zero, ↓reduceDIte] using
          (((isSpatialConst_coordXiSym 2 0).smul _).add
            ((isSpatialConst_coordXiSym 2 1).smul _)).inclusion _)
    · refine fin2_forall (fun t _ ↦ bFull_sub_bPrincipal_eq fun x ξ ↦ ?_)
        (fun t _ ↦ bFull_sub_bPrincipal_eq fun x ξ ↦ ?_)
      · simp only [exR2A, exR2Bdiff, Fin.val_zero, ↓reduceDIte, ↓reduceIte, Symbol.coefficient_add,
          Symbol.coefficient_inclusion, Symbol.coefficient_comp, Pi.add_apply, add_apply,
          clm_comp_apply_one, coefficient_japaneseBracket, ContinuousLinearMap.id_apply,
          smul_apply, smul_eq_mul, mul_one, Nat.cast_zero, Nat.cast_ofNat]
        rw [show (((0 : ℝ) + 1 - (2 : ℝ)) / 2) = (-1 : ℝ) / 2 by norm_num]; ring
      · simp only [exR2A, exR2Bdiff, Fin.val_one, one_ne_zero, ↓reduceDIte, ↓reduceIte,
          Symbol.coefficient_add, Symbol.coefficient_inclusion, Pi.add_apply, add_apply,
          Nat.cast_one, Nat.cast_ofNat]
        rw [show (((1 : ℝ) + 1 - (2 : ℝ)) / 2) = 0 by norm_num, Real.rpow_zero,
          Complex.ofReal_one]; ring
    · rintro (_ | _ | k)
      · exact hasTimeDerivWithinUniform_real_smul hda1 ha1 (isUniform_coordXiSym 2 0)
      · exact hasTimeDerivWithinUniform_real_smul hda2 ha2 (isUniform_coordXiSym 2 1)
      · exact hasTimeDerivWithinUniform_const (Icc 0 T) Symbol.isUniform_zero
    · rintro (_ | _ | k) t _ <;> first
        | exact (isSpatialConst_coordXiSym 2 0).smul _
        | exact (isSpatialConst_coordXiSym 2 1).smul _ | exact isSpatialConst_zero 1
    · rintro (_ | _ | k) t _ <;> first
        | exact (isSpatialConst_coordXiSym 2 0).smul _
        | exact (isSpatialConst_coordXiSym 2 1).smul _ | exact isSpatialConst_zero 1
    · exact fin2_forall (fun t _ x ξ ↦ im_real_smul_coordXiSym (a1 t) 0 x ξ)
        (fun t _ x ξ ↦ im_real_smul_coordXiSym (a2 t) 1 x ξ)
    · intro t _ x ξ
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.prod_univ_two, exR2Aprin,
        exR2Lam, one_ne_zero, ↓reduceDIte, Symbol.coefficient_inclusion, Symbol.coefficient_add,
        Symbol.coefficient_smul, Pi.add_apply, Pi.smul_apply, add_apply, smul_apply, smul_eq_mul,
        coefficient_coordXiProdSym_one, coefficient_coordXiSym_one]
      exact poly_factor_two _ _ _ _ (by push_cast; ring) (by ring)
  · rw [meetsHyperbolicLevi_two_iff]
    refine ⟨fun t ↦ Symbol.inclusion (by norm_num : (0 : ℝ) + (-1) ≤ -1)
        ((a00 t).comp (japaneseBracket 2 ℂ (-1))),
      (ha00.comp (continuousOnUniform_const (Icc 0 T)
        (isUniform_japaneseBracket (-1)))).inclusion _,
      fun t ht ↦ ?_⟩
    apply symbol_scalar_ext; intro x ξ
    simp only [Symbol.coefficient_sub, Symbol.coefficient_add, Symbol.coefficient_smul,
      Symbol.coefficient_inclusion, Symbol.coefficient_comp, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, sub_apply, add_apply, smul_apply, smul_eq_mul, clm_comp_apply_one,
      coefficient_mulSym0_one, coefficient_normRootSym_one, coefficient_normRootDerivSym_one,
      exR2Bdiff, exR2Lam, exR2Dlam, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte,
      coefficient_coordXiSym_one, coefficient_oneSym0, coefficient_japaneseBracket,
      ContinuousLinearMap.id_apply, mul_one, h01_2 t ht, zero_mul, add_zero]
    have hL : a01_1 t = (-I : ℂ) * (da1 t : ℂ) - a10 t * (a1 t : ℂ) := by
      linear_combination hLevi t ht
    rw [hL]; ring

/-- **Example 4.3 `C^∞` well-posedness in `ℝ²` (`\label{ex_R_2}`)**:
under `a^{(2)}_{0,1} = 0` and `a^{(1)}_{0,1}(t) + a_{1,0}(t) a₁(t) = D_t a₁(t)`, the Cauchy
problem is `C^∞` well-posed on `[0, T]` for all smooth data and forcing. -/
theorem ex_r2_wellPosed {T : ℝ} (hT : 0 < T) {a1 da1 a2 da2 : ℝ → ℝ}
    (hda1 : ContinuousOn da1 (Icc 0 T))
    (ha1 : ∀ t ∈ Icc 0 T, HasDerivWithinAt a1 (da1 t) (Icc 0 T) t)
    (hda2 : ContinuousOn da2 (Icc 0 T))
    (ha2 : ∀ t ∈ Icc 0 T, HasDerivWithinAt a2 (da2 t) (Icc 0 T) t)
    {a01_1 a01_2 a10 : ℝ → ℂ} (ha01_1 : ContinuousOn a01_1 (Icc 0 T))
    (ha01_2 : ContinuousOn a01_2 (Icc 0 T)) (ha10 : ContinuousOn a10 (Icc 0 T))
    {a00 : ℝ → Symbol 2 ℂ ℂ 0} (ha00 : ContinuousOnUniform (Icc 0 T) a00)
    (h01_2 : ∀ t ∈ Icc 0 T, a01_2 t = 0)
    (hLevi : ∀ t ∈ Icc 0 T, a01_1 t + a10 t * (a1 t : ℂ) = (-I : ℂ) * (da1 t : ℂ))
    (g : Fin 2 → 𝓢'(CoordinateSpace 2, ℂ)) (hg : ∀ k, MemSmoothSobolev (g k))
    (f : ℝ → 𝓢'(CoordinateSpace 2, ℂ)) (hf : ∀ t, MemSmoothSobolev (f t))
    (hf_cont : ∀ r : ℝ, ContinuousOn (fun t ↦ (hf t).toBessel r) (Icc 0 T)) :
    (∃ u : ℝ → 𝓢'(CoordinateSpace 2, ℂ),
      IsHigherOrderSmoothSol T (exR2A a1 a2 a01_1 a01_2 a10 a00) g hg f hf u) ∧
    (∀ u₁ u₂ : ℝ → 𝓢'(CoordinateSpace 2, ℂ),
      IsHigherOrderSmoothSol T (exR2A a1 a2 a01_1 a01_2 a10 a00) g hg f hf u₁ →
      IsHigherOrderSmoothSol T (exR2A a1 a2 a01_1 a01_2 a10 a00) g hg f hf u₂ →
      ∀ t ∈ Icc 0 T, u₁ t = u₂ t) ∧
    ∀ (u : ℝ → 𝓢'(CoordinateSpace 2, ℂ)) (hu : ∀ t, MemSmoothSobolev (u t)),
      IsHigherOrderSmoothSol T (exR2A a1 a2 a01_1 a01_2 a10 a00) g hg f hf u →
      ∀ t ∈ Icc 0 T, ∃ u_smooth : CoordinateSpace 2 → ℂ,
        ContDiff ℝ ∞ u_smooth ∧ ((hu t).toBessel 0).toLp =ᵐ[volume] u_smooth :=
  let ⟨hHyp, hLevi'⟩ := ex_r2_hyperbolic_and_levi hT hda1 ha1 hda2 ha2 ha01_1 ha01_2 ha10 ha00
    h01_2 hLevi
  main_theo hHyp hLevi' g hg f hf hf_cont

end ExampleRTwo

end Papers.arxiv_2405_04927
