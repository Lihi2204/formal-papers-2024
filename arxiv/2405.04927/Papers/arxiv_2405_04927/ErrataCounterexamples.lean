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

public import Papers.arxiv_2405_04927.Examples
public import Papers.arxiv_2405_04927.SecondOrderComparisons

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Genuine-Carrier Errata Counterexamples

Formalizes explicit counterexamples on canonical symbol carriers witnessing the source
discrepancies recorded in `README.md#formalization-notes` for Garetto and Sabitbek
(`arXiv:2405.04927v1`):

## Main declarations

- `Papers.«arxiv-2405.04927».erratum_prop_schur_not_unitary`: no unitary matrix conjugates the
  constant-root `m = 2` companion symbol `A(t, 0)` to its upper-triangular Schur form `P(t, 0)`
  (disproving "unitary" in `Prop_Schur_decomposition`, lines 425 and 578).
- `Papers.«arxiv-2405.04927».erratum_cor_roots_bracket`: `Corollary 3.3` (`\label{cor_roots}`,
  lines 328, 855, 869) prints `D_t λ_{m-1} ⟨ξ⟩` instead of `D_t λ_{m-1} ⟨ξ⟩⁻¹`.
- `Papers.«arxiv-2405.04927».erratum_remark_m3_nonconst_root`: Section 3.2 `Remark 3.4`
  (lines 995–996) fails for order-0 time-dependent perturbations `λ₀(t, ξ) = ξ₀ + t`.
- `Papers.«arxiv-2405.04927».erratum_ex33_sign_dx3`: `Example 3.5` (`\label{ex_3_3}`, line 1157)
  and `Example 4.4` (line 1444) print `+a(t)b(t) D_x^3` instead of `-a(t)b(t) D_x^3`, breaking
  characteristic polynomial factorization whenever `a(0)b(0) ≠ 0`.
- `Papers.«arxiv-2405.04927».erratum_example_cos_sq_unrepaired`: Section 4.1 `Example 4.2`
  (`cos²(t)`, lines 1368, 1370) violates `MeetsHyperbolicLevi` when `a_{0,1} = i sin(t)`.
- `Papers.«arxiv-2405.04927».erratum_section_4_2_zero_root`: Section 4.2 zero-root operator
  (lines 1419–1421) violates `MeetsHyperbolicLevi` under `a_{0,2} + a_{1,1} + a_{2,0} = 0` when
  `a_{0,2} ≠ 0`.
- `Papers.«arxiv-2405.04927».erratum_ex_order_two_unrepaired`: `Example 4.1` (`\label{ex-order-2}`,
  line 1330) fails when `a_{0,1}(t) = -i t^0 = -i` instead of `-i (2) t^1` for `α = 1` on `[0, 1]`.

## Source correspondence

- `higher-order-pseudos-final.tex` (`arXiv:2405.04927v1`):
  - Proposition 2.1 (`\label{Prop_Schur_decomposition}`, Section 2.1, lines 425, 578).
  - Corollary 3.3 (`\label{cor_roots}`, Section 3.1, lines 328, 855, 869).
  - Remark 3.4 (Section 3.2, lines 995–996).
  - Example 3.5 (`\label{ex_3_3}`, Section 3.2, line 1157) and Example 4.4 (Section 4.2,
    line 1444).
  - Example 4.1 (`\label{ex-order-2}`, Section 4.1, lines 1318, 1330–1345).
  - Example 4.2 (`cos²(t)` / `1 + sin²(t)`, Section 4.1, lines 1368, 1370).
  - Section 4.2 zero-root operator (lines 1410, 1419–1421).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti PseudodifferentialHyperbolic
open scoped BesselPotentialSpace ContDiff FourierTransform Real SchwartzMap TemperedDistribution

namespace Papers.arxiv_2405_04927

section ErrataCounterexamples

private lemma fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ j : Fin 2, P j :=
  Fin.forall_fin_two.mpr ⟨h0, h1⟩

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ j : Fin 3, P j := fun ⟨i, hi⟩ ↦ by
  match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | _ + 3 => omega

private lemma continuousOnUniform_congr {n : ℕ} {m : ℝ} {S : Set ℝ}
    {a b : ℝ → Symbol n ℂ ℂ m} (hb : ContinuousOnUniform S b) (h : ∀ t, a t = b t) :
    ContinuousOnUniform S a :=
  (funext h : a = b).symm ▸ hb

private theorem clm_comp_apply_one (f g : ℂ →L[ℂ] ℂ) : (f.comp g) 1 = f 1 * g 1 := by
  simp only [ContinuousLinearMap.comp_apply]
  have h := f.map_smul (g 1) (1 : ℂ)
  rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at h; exact h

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

private theorem exists_bound_scalar_slice {n : ℕ} {m : ℝ} (a : Symbol n ℂ ℂ m) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ξ : CoordinateSpace n, ‖((a.coefficient (0, ξ)) 1)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  obtain ⟨C, hC0, hC⟩ := a.exists_bound_coefficient_slice 0
  refine ⟨C, hC0, fun ξ ↦ le_trans ?_ (hC ξ)⟩
  simpa only [norm_one, mul_one] using (a.coefficient (0, ξ)).le_opNorm (1 : ℂ)

private lemma poly_factor_two (a₀ a₁ r₀ r₁ : ℂ) (h0 : a₀ = -(r₀ * r₁)) (h1 : a₁ = r₀ + r₁) :
    Polynomial.X ^ 2 -
        (Polynomial.C a₀ * Polynomial.X ^ 0 + Polynomial.C a₁ * Polynomial.X ^ 1) =
      (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) := by
  subst h0; subst h1; simp only [pow_zero, mul_one, pow_one, map_neg, map_add, map_mul]; ring

private lemma poly_factor_three (a₀ a₁ a₂ r₀ r₁ r₂ : ℂ)
    (h0 : a₀ = r₀ * r₁ * r₂) (h1 : a₁ = -(r₀ * r₁ + r₀ * r₂ + r₁ * r₂))
    (h2 : a₂ = r₀ + r₁ + r₂) :
    Polynomial.X ^ 3 - (Polynomial.C a₀ * Polynomial.X ^ 0 +
        Polynomial.C a₁ * Polynomial.X ^ 1 + Polynomial.C a₂ * Polynomial.X ^ 2) =
      (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
        (Polynomial.X - Polynomial.C r₂) := by
  subst h0; subst h1; subst h2
  simp only [pow_zero, mul_one, pow_one, map_neg, map_add, map_mul]; ring

private lemma bracket_sq_single_zero (R : ℝ) :
    1 + ‖EuclideanSpace.single (0 : Fin 1) R‖ ^ 2 = 1 + R ^ 2 := by
  rw [PiLp.norm_single, Real.norm_eq_abs, sq_abs]

private lemma rpow_neg_half_sq (x : ℝ) (hx : 0 ≤ x) :
    (x ^ ((-1 : ℝ) / 2)) ^ (2 : ℕ) = x ^ (-1 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma symbol_neg_one_not_bounded (l : Symbol 1 ℂ ℂ (-1)) {c : ℝ} (hc : 0 < c)
    (h : ∀ R : ℝ, 0 < R → c * R * (1 + R ^ 2) ^ ((-1 : ℝ) / 2) ≤
      ‖(l.coefficient (0, EuclideanSpace.single (0 : Fin 1) R)) 1‖) : False := by
  obtain ⟨C, _, hC⟩ := exists_bound_scalar_slice l
  let R : ℝ := (C + 1) / c
  have hR : 0 < R := div_pos (by positivity) hc
  have hb := (h R hR).trans (hC (EuclideanSpace.single 0 R))
  rw [bracket_sq_single_zero R] at hb
  have hle := le_of_mul_le_mul_right hb (Real.rpow_pos_of_pos (by positivity) _)
  have hmul : c * R = C + 1 := by dsimp [R]; field_simp [hc.ne']
  linarith

/-- **Erratum 0 (`Prop_Schur_decomposition`, lines 425 & 578)**:
Proposition `Prop_Schur_decomposition` asserts that `T(t, ξ)` is unitary (`Tᴴ T = I`). For
`m = 2`, repeated real root `λ₀ = λ₁ = ⟨ξ⟩`, and principal companion matrix `A(t, 0)` at `ξ = 0`,
not only is `T(t, 0)` non-unitary, no unitary `2 × 2` matrix `U` satisfies
`U⁻¹ * A(t, 0) * U = P(t, 0)`. -/
theorem erratum_prop_schur_not_unitary (n : ℕ) (t : ℝ) (x : CoordinateSpace n) :
    let lam : ℕ → ℝ → Symbol n ℂ ℂ 1 := fun _ _ ↦ japaneseBracket n ℂ 1
    let Aprin : ∀ j : Fin 2, ℝ → Symbol n ℂ ℂ ((2 - j.1 : ℕ) : ℝ) := fun j _ ↦
      if h : j.1 = 0 then
        Symbol.inclusion (by rw [h]; norm_num) (-japaneseBracket n ℂ 2)
      else
        Symbol.inclusion (by rw [show j.1 = 1 by omega]; norm_num) ((2 : ℂ) • japaneseBracket n ℂ 1)
    let T0 := evalSymMatrix (m := 2) (schurMatrixSym lam) t x 0
    let A0 := evalSymMatrix (companionMatrixSym Aprin) t x 0
    let P0 := evalSymMatrix (m := 2) (upperTriPrincipalSym lam) t x 0
    T0.conjTranspose * T0 ≠ 1 ∧
      ¬ ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U.conjTranspose * U = 1 ∧ U⁻¹ * A0 * U = P0 := by
  intro lam Aprin T0 A0 P0
  refine ⟨schurMatrixSym_not_unitary_two t x, ?_⟩
  have hA0 : A0 = sylvesterCompanion (1 : ℂ) ![-1, 2] := by
    dsimp only [A0]
    rw [evalSymMatrix_companionMatrixSym]
    have hjb : jbScalar (0 : CoordinateSpace n) = 1 := jbScalar_zero
    rw [hjb]
    congr 1; funext j; fin_cases j <;>
      simp [bPrincipalSym_def, bFullSym_def, Aprin, coefficient_japaneseBracket]
  have hP0 : P0 = upperTriangularPrincipal (1 : ℂ) (fun _ : Fin 2 ↦ (1 : ℂ)) := by
    dsimp only [P0]
    rw [evalSymMatrix_upperTriPrincipalSym]
    have hjb : jbScalar (0 : CoordinateSpace n) = 1 := jbScalar_zero
    have hlam : (fun k : Fin 2 ↦ ((lam k.1 t).coefficient (x, 0)) 1) = fun _ ↦ (1 : ℂ) := by
      funext k; simp [lam, coefficient_japaneseBracket]
    rw [hjb, hlam]
  rw [hA0, hP0]
  rintro ⟨U, hU, hconj⟩
  have hU2 : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hU
  have hUinv : U⁻¹ = U.conjTranspose := Matrix.inv_eq_right_inv hU2
  rw [hUinv] at hconj
  exact not_exists_unitary_conj_sylvesterCompanion_eq_upperTriangularPrincipal
    ⟨U, hU, hU2, hconj⟩

/-- **Erratum 1 (`Corollary 3.3` / `\label{cor_roots}`, lines 328, 855, 869)**:
with `n = 1, m = 2, T = 1`, `λ_0(t, ξ) = t ⟨ξ⟩⁻¹`, `λ_1 = 0`, `A_2 = -i ⟨ξ⟩¹`, `A_1 = t ⟨ξ⟩⁻¹`:
1. `IsHigherOrderHyperbolicOp` holds and `dlam r t = 0` vacuously for `r < 2 - 2`;
2. the printed bracket expression `d_{2, 1} - (D_t λ_0) ⟨ξ⟩` vanishes identically in `S⁻¹`;
3. yet `d_{2, 1} - e_{2, 1} = -i (1 - ⟨ξ⟩⁻²) ∉ S⁻¹`, so `¬ MeetsHyperbolicLevi 1 Bdiff lam dlam`.
-/
theorem erratum_cor_roots_bracket :
    let lam : ℕ → ℝ → Symbol 1 ℂ ℂ 1
      | 0, t => Symbol.inclusion (by norm_num : (-1 : ℝ) ≤ 1)
          ((t : ℂ) • japaneseBracket 1 ℂ (-1))
      | _ + 1, _ => 0
    let dlam : ℕ → ℝ → Symbol 1 ℂ ℂ 1
      | 0, _ => Symbol.inclusion (by norm_num : (-1 : ℝ) ≤ 1) (japaneseBracket 1 ℂ (-1))
      | _ + 1, _ => 0
    let Aprin : ∀ j : Fin 2, ℝ → Symbol 1 ℂ ℂ ((2 - j.1 : ℕ) : ℝ) := fun j t ↦
      if h : j.1 = 0 then 0 else Symbol.inclusion (by rw [show j.1 = 1 by omega]; norm_num)
        ((t : ℂ) • japaneseBracket 1 ℂ (-1))
    let A : ∀ j : Fin 2, ℝ → Symbol 1 ℂ ℂ ((2 - j.1 : ℕ) : ℝ) := fun j t ↦
      if h : j.1 = 0 then
        (-I : ℂ) • Symbol.inclusion (by rw [h]; norm_num) (japaneseBracket 1 ℂ 1)
      else Aprin j t
    let Bdiff : Fin 2 → ℝ → Symbol 1 ℂ ℂ 0 := fun j _ ↦
      if j.1 = 0 then (-I : ℂ) • oneSym0 1 else 0
    IsHigherOrderHyperbolicOp 1 A Aprin Bdiff lam dlam ∧
    (∀ r < 2 - 2, ∀ t ∈ Icc 0 1, dlam r t = 0) ∧
    (∀ t ∈ Icc 0 1,
      Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 1 + 1) (dLastRowSym lam Bdiff 0 t) -
        (-I : ℂ) • ((dlam 0 t).comp (japaneseBracket 1 ℂ 1)) =
        Symbol.inclusion (by norm_num : (-1 : ℝ) ≤ 1 + 1) (0 : Symbol 1 ℂ ℂ (-1))) ∧
    ¬ MeetsHyperbolicLevi 1 Bdiff lam dlam := by
  intro lam dlam Aprin A Bdiff
  have hHyp : IsHigherOrderHyperbolicOp 1 A Aprin Bdiff lam dlam := by
    have hAprin_c : ∀ j : Fin 2, ContinuousOnUniform (Icc 0 1) (Aprin j) := fin2_forall
      (continuousOnUniform_congr (continuousOnUniform_zero (Icc 0 1)) fun t ↦ by simp [Aprin])
      (continuousOnUniform_congr ((continuousOnUniform_real_smul continuousOn_id
        (isUniform_japaneseBracket (-1))).inclusion (by norm_num [Fin.val_one]))
        fun t ↦ by simp [Aprin])
    have hA_c : ∀ j : Fin 2, ContinuousOnUniform (Icc 0 1) (A j) := fin2_forall
      (continuousOnUniform_congr (continuousOnUniform_const (Icc 0 1)
        (((isUniform_japaneseBracket 1).inclusion (by norm_num [Fin.val_zero])).smul (-I : ℂ)))
        fun t ↦ by simp [A])
      (continuousOnUniform_congr (hAprin_c 1) fun t ↦ by simp [A])
    have hB_c : ∀ j : Fin 2, ContinuousOnUniform (Icc 0 1) (Bdiff j) := fin2_forall
      (continuousOnUniform_congr (continuousOnUniform_const (Icc 0 1)
        (isUniform_oneSym0.smul (-I : ℂ))) fun t ↦ by simp [Bdiff])
      (continuousOnUniform_congr (continuousOnUniform_zero (Icc 0 1)) fun t ↦ by simp [Bdiff])
    rw [isHigherOrderHyperbolicOp_iff]
    refine ⟨one_pos, le_rfl, le_rfl, hA_c, hAprin_c, ?_, hB_c, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fin2_forall
        (fun _ _ ↦ by simpa only [Aprin, Fin.val_zero, ↓reduceDIte] using isSpatialConst_zero _)
        (fun _ _ ↦ by simpa only [Aprin, Fin.val_one, one_ne_zero, ↓reduceDIte] using
          ((isSpatialConst_japaneseBracket (-1)).smul _).inclusion _)
    · refine fin2_forall (fun t _ ↦ bFull_sub_bPrincipal_eq fun x ξ ↦ ?_)
        (fun t _ ↦ bFull_sub_bPrincipal_eq fun x ξ ↦ by simp [A, Bdiff])
      simp only [A, Aprin, Bdiff, Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat, ↓reduceDIte,
        ↓reduceIte, Symbol.coefficient_smul, Symbol.coefficient_inclusion, Symbol.coefficient_zero,
        Pi.smul_apply, Pi.zero_apply, smul_apply, zero_apply, smul_eq_mul,
        coefficient_japaneseBracket, coefficient_oneSym0, ContinuousLinearMap.id_apply, mul_one,
        sub_zero]
      rw [show (((0 : ℝ) + 1 - (2 : ℝ)) / 2) = (-1 : ℝ) / 2 by norm_num, mul_assoc,
        ← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]; norm_num
    · rintro (_ | k)
      · simpa only [id_eq, Complex.ofReal_one, one_smul] using
          (hasTimeDerivWithinUniform_real_smul continuousOn_const
            (fun t _ ↦ (hasDerivAt_id t).hasDerivWithinAt)
            (isUniform_japaneseBracket (-1))).inclusion (by norm_num : (-1 : ℝ) ≤ 1)
      · exact hasTimeDerivWithinUniform_const (Icc 0 1) Symbol.isUniform_zero
    · rintro (_ | k) t _ <;> first
        | exact ((isSpatialConst_japaneseBracket (-1)).smul _).inclusion _
        | exact isSpatialConst_zero 1
    · rintro (_ | k) t _ <;> first
        | exact (isSpatialConst_japaneseBracket (-1)).inclusion _ | exact isSpatialConst_zero 1
    · exact fin2_forall (fun t _ x ξ ↦ by
        simp only [lam, Symbol.coefficient_inclusion, Symbol.coefficient_smul, Pi.smul_apply,
          smul_apply, smul_eq_mul, coefficient_japaneseBracket, ContinuousLinearMap.id_apply,
          mul_one, ← Complex.ofReal_mul, Complex.ofReal_im])
        (fun t _ x ξ ↦ by simp [lam])
    · intro t _ x ξ
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.prod_univ_two, Aprin, lam,
        one_ne_zero, ↓reduceDIte, Symbol.coefficient_inclusion, Symbol.coefficient_smul,
        Symbol.coefficient_zero, Pi.smul_apply, Pi.zero_apply, smul_apply, zero_apply,
        smul_eq_mul, coefficient_japaneseBracket, ContinuousLinearMap.id_apply, mul_one]
      exact poly_factor_two _ _ _ _ (by ring) (by ring)
  refine ⟨hHyp, fun r hr ↦ by omega, fun t _ ↦ ?_, fun hLevi ↦ ?_⟩
  · apply symbol_scalar_ext; intro x ξ
    have hT := schurMatrixSym_two_entries (n := 1) lam t
    simp only [Symbol.coefficient_sub, Symbol.coefficient_inclusion, Symbol.coefficient_smul,
      Symbol.coefficient_comp, Symbol.coefficient_zero, Pi.sub_apply, Pi.smul_apply,
      Pi.zero_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul, clm_comp_apply_one,
      dLastRowSym_def, Fin.sum_univ_two, hT.1, hT.2.2.1, Bdiff, Fin.val_zero, Fin.val_one,
      one_ne_zero, ↓reduceIte, zero_mulSym0, add_zero, coefficient_mulSym0_one,
      coefficient_oneSym0, ContinuousLinearMap.id_apply, mul_one, dlam, coefficient_japaneseBracket]
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]; norm_num
  · rw [meetsHyperbolicLevi_two_iff] at hLevi
    obtain ⟨lSub, _, hlSub⟩ := hLevi
    obtain ⟨C, _, hC⟩ := exists_bound_scalar_slice (lSub 0)
    let R : ℝ := max 1 (2 * C + 1)
    let ξ : CoordinateSpace 1 := EuclideanSpace.single (0 : Fin 1) R
    have hR1 : 1 ≤ R := le_max_left _ _
    have hRC : 2 * C + 1 ≤ R := le_max_right _ _
    have hpt := congrArg (fun S : Symbol 1 ℂ ℂ 0 ↦ (S.coefficient (0, ξ)) 1)
      (hlSub 0 ⟨le_rfl, zero_le_one⟩)
    simp only [Symbol.coefficient_sub, Symbol.coefficient_add, Symbol.coefficient_smul,
      Symbol.coefficient_inclusion, Symbol.coefficient_zero, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul,
      coefficient_mulSym0_one, coefficient_normRootDerivSym_one, Bdiff, dlam, Fin.val_zero,
      Fin.val_one, one_ne_zero, ↓reduceIte, coefficient_oneSym0, ContinuousLinearMap.id_apply,
      mul_one, zero_mul, add_zero, coefficient_japaneseBracket] at hpt
    have hnorm : ‖((-I : ℂ) * (1 - ((1 + R ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ))‖ ≤
        C * (1 + R ^ 2) ^ ((-1 : ℝ) / 2) := by
      have heq : ((-I : ℂ) * (1 - ((1 + R ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ)) =
          ((lSub 0).coefficient (0, ξ)) 1 := by
        rw [← hpt, bracket_sq_single_zero R]
        have hmulR : ((1 + R ^ 2) ^ ((-1 : ℝ) / 2)) * ((1 + R ^ 2) ^ ((-1 : ℝ) / 2)) =
            (1 + R ^ 2) ^ (-1 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
        rw [← Complex.ofReal_mul, hmulR]; ring
      rw [heq, ← bracket_sq_single_zero R]; exact hC ξ
    have h2le : (2 : ℝ) ≤ 1 + R ^ 2 := by nlinarith
    have hinv_le : (1 + R ^ 2) ^ (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.rpow_neg_one]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have habs : ‖((-I : ℂ) * (1 - ((1 + R ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ))‖ =
        1 - (1 + R ^ 2) ^ (-1 : ℝ) := by
      rw [norm_mul, norm_neg, norm_I, one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith [habs, hnorm] :
      1 / 2 ≤ C * (1 + R ^ 2) ^ ((-1 : ℝ) / 2)) 2
    rw [mul_pow, rpow_neg_half_sq (1 + R ^ 2) (by positivity), Real.rpow_neg_one] at hsq
    have h1Rpos : 0 < 1 + R ^ 2 := by positivity
    have hfin := mul_le_mul_of_nonneg_right hsq h1Rpos.le
    rw [mul_assoc, inv_mul_cancel₀ h1Rpos.ne', mul_one] at hfin; nlinarith

/-- **Erratum 2 (Section 3.2 Remark, lines 995–996)**:
with `n = 1, m = 3, T = 1`, `λ_0(t, ξ) = ξ_0 + t`, `λ_1 = λ_2 = 0`, `A_2 = ξ_0 + t`,
`A_1 = -i`, `A_0 = 0`, both `IsHigherOrderHyperbolicOp` and `MeetsHyperbolicLevi` hold on `[0, 1]`,
yet `λ_0` is NOT constant in `t` (`lam 0 0 ≠ lam 0 1`). -/
theorem erratum_remark_m3_nonconst_root :
    let lam : ℕ → ℝ → Symbol 1 ℂ ℂ 1
      | 0, t => xiSym 1 0 + (t : ℂ) • Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 1) (oneSym0 1)
      | _ + 1, _ => 0
    let dlam : ℕ → ℝ → Symbol 1 ℂ ℂ 1
      | 0, _ => Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 1) (oneSym0 1)
      | _ + 1, _ => 0
    let Aprin : ∀ j : Fin 3, ℝ → Symbol 1 ℂ ℂ ((3 - j.1 : ℕ) : ℝ) := fun j t ↦
      if h : j.1 = 2 then Symbol.inclusion (by rw [h]; norm_num) (lam 0 t) else 0
    let A : ∀ j : Fin 3, ℝ → Symbol 1 ℂ ℂ ((3 - j.1 : ℕ) : ℝ) := fun j t ↦
      if h : j.1 = 1 then (-I : ℂ) • Symbol.inclusion (by rw [h]; norm_num) (oneSym0 1)
      else Aprin j t
    let Bdiff : Fin 3 → ℝ → Symbol 1 ℂ ℂ 0 := fun j _ ↦
      if j.1 = 1 then (-I : ℂ) • Symbol.inclusion (by norm_num : (-1 : ℝ) ≤ 0)
        (japaneseBracket 1 ℂ (-1))
      else 0
    IsHigherOrderHyperbolicOp 1 A Aprin Bdiff lam dlam ∧
    MeetsHyperbolicLevi 1 Bdiff lam dlam ∧
    lam 0 0 ≠ lam 0 1 := by
  intro lam dlam Aprin A Bdiff
  have hlam0_deriv : HasTimeDerivWithinUniform (Icc 0 1) (lam 0) (dlam 0) := by
    have h0 : lam 0 = fun t : ℝ ↦ xiSym 1 0 +
        (t : ℂ) • Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 1) (oneSym0 1) :=
      funext fun _ ↦ by simp [lam]
    have hd0 : dlam 0 = fun _ ↦ (0 : Symbol 1 ℂ ℂ 1) +
        (1 : ℂ) • Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 1) (oneSym0 1) :=
      funext fun _ ↦ by simp [dlam]
    rw [h0, hd0]
    exact (hasTimeDerivWithinUniform_const (Icc 0 1) (isUniform_xiSym 0)).add
      (hasTimeDerivWithinUniform_real_smul continuousOn_const
        (fun t _ ↦ (hasDerivAt_id t).hasDerivWithinAt) (isUniform_oneSym0.inclusion _))
  have hHyp : IsHigherOrderHyperbolicOp 1 A Aprin Bdiff lam dlam := by
    have hAprin_c : ∀ j : Fin 3, ContinuousOnUniform (Icc 0 1) (Aprin j) := fin3_forall
      (continuousOnUniform_congr (continuousOnUniform_zero (Icc 0 1)) fun t ↦ by simp [Aprin])
      (continuousOnUniform_congr (continuousOnUniform_zero (Icc 0 1)) fun t ↦ by simp [Aprin])
      (continuousOnUniform_congr (hlam0_deriv.continuousOnUniform.inclusion
        (by norm_num [Fin.val_two])) fun t ↦ by simp [Aprin])
    have hA_c : ∀ j : Fin 3, ContinuousOnUniform (Icc 0 1) (A j) := fin3_forall
      (continuousOnUniform_congr (hAprin_c 0) fun t ↦ by simp [A])
      (continuousOnUniform_congr (continuousOnUniform_const (Icc 0 1)
        ((isUniform_oneSym0.inclusion (by norm_num [Fin.val_one])).smul (-I : ℂ)))
        fun t ↦ by simp [A])
      (continuousOnUniform_congr (hAprin_c 2) fun t ↦ by simp [A])
    have hB_c : ∀ j : Fin 3, ContinuousOnUniform (Icc 0 1) (Bdiff j) := fin3_forall
      (continuousOnUniform_congr (continuousOnUniform_zero (Icc 0 1)) fun t ↦ by simp [Bdiff])
      (continuousOnUniform_congr (continuousOnUniform_const (Icc 0 1)
        (((isUniform_japaneseBracket (-1)).inclusion (by norm_num)).smul (-I : ℂ)))
        fun t ↦ by simp [Bdiff])
      (continuousOnUniform_congr (continuousOnUniform_zero (Icc 0 1)) fun t ↦ by simp [Bdiff])
    rw [isHigherOrderHyperbolicOp_iff]
    refine ⟨one_pos, le_rfl, by decide, hA_c, hAprin_c, ?_, hB_c, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fin3_forall
        (fun _ _ ↦ by simpa only [Aprin, Fin.val_zero, show ¬((0 : ℕ) = 2) by decide,
          ↓reduceDIte] using isSpatialConst_zero _)
        (fun _ _ ↦ by simpa only [Aprin, Fin.val_one, show ¬((1 : ℕ) = 2) by decide,
          ↓reduceDIte] using isSpatialConst_zero _)
        (fun _ _ ↦ by simpa only [Aprin, lam, Fin.val_two, ↓reduceDIte] using
          ((isSpatialConst_xiSym 0).add ((isSpatialConst_oneSym0.inclusion _).smul _)).inclusion _)
    · refine fin3_forall (fun t _ ↦ bFull_sub_bPrincipal_eq fun x ξ ↦ by simp [A, Bdiff])
        (fun t _ ↦ bFull_sub_bPrincipal_eq fun x ξ ↦ ?_)
        (fun t _ ↦ bFull_sub_bPrincipal_eq fun x ξ ↦ by simp [A, Bdiff])
      simp only [A, Aprin, Bdiff, Fin.val_one, show ¬((1 : ℕ) = 2) by decide, ↓reduceDIte,
        ↓reduceIte, Symbol.coefficient_inclusion, Symbol.coefficient_smul, Symbol.coefficient_zero,
        Pi.smul_apply, Pi.zero_apply, smul_apply, zero_apply, smul_eq_mul, coefficient_oneSym0,
        coefficient_japaneseBracket, ContinuousLinearMap.id_apply, mul_one, sub_zero,
        Nat.cast_one, Nat.cast_ofNat]
      rw [show (((1 : ℝ) + 1 - (3 : ℝ)) / 2) = (-1 : ℝ) / 2 by norm_num]
    · rintro (_ | k)
      · exact hlam0_deriv
      · exact hasTimeDerivWithinUniform_const (Icc 0 1) Symbol.isUniform_zero
    · rintro (_ | k) t _ <;> first
        | exact (isSpatialConst_xiSym 0).add ((isSpatialConst_oneSym0.inclusion _).smul _)
        | exact isSpatialConst_zero 1
    · rintro (_ | k) t _ <;> first
        | exact isSpatialConst_oneSym0.inclusion _ | exact isSpatialConst_zero 1
    · exact fin3_forall (fun t _ x ξ ↦ by
        simp only [lam, Symbol.coefficient_add, Symbol.coefficient_inclusion,
          Symbol.coefficient_smul, Pi.add_apply, Pi.smul_apply, add_apply, smul_apply, smul_eq_mul,
          coefficient_xiSym_one, coefficient_oneSym0, ContinuousLinearMap.id_apply, mul_one,
          Complex.add_im, Complex.ofReal_im, zero_add])
        (fun t _ x ξ ↦ by simp [lam]) (fun t _ x ξ ↦ by simp [lam])
    · intro t _ x ξ
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.prod_univ_three,
        Aprin, lam, show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceDIte,
        Symbol.coefficient_inclusion, Symbol.coefficient_zero, Pi.zero_apply, zero_apply]
      exact poly_factor_three _ _ _ _ _ _ (by ring) (by ring) (by ring)
  refine ⟨hHyp, ?_, fun heq ↦ ?_⟩
  · rw [meetsHyperbolicLevi_three_iff]
    have hE := eMatrixSym_three_entries (n := 1) lam dlam
    have hD := dLastRowSym_three_entries (n := 1) lam Bdiff
    refine ⟨⟨fun _ ↦ (-I : ℂ) • japaneseBracket 1 ℂ (-1),
        continuousOnUniform_const (Icc 0 1) ((isUniform_japaneseBracket (-1)).smul _),
        fun t _ ↦ ?_⟩,
      ⟨fun _ ↦ 0, continuousOnUniform_zero (Icc 0 1), fun t _ ↦ ?_⟩,
      ⟨fun _ ↦ 0, continuousOnUniform_zero (Icc 0 1), fun t _ ↦ ?_⟩⟩
    · rw [(hE t).1]; apply symbol_scalar_ext; intro x ξ; simp [dlam, coefficient_japaneseBracket]
    · rw [(hD t).2.1, (hE t).2.1]; apply symbol_scalar_ext; intro x ξ
      simp [Bdiff, dlam, coefficient_japaneseBracket]
    · rw [(hD t).1, (hE t).2.2]; apply symbol_scalar_ext; intro x ξ
      simp [Bdiff, lam, dlam, coefficient_japaneseBracket]; ring
  · have hc := congrArg (fun S : Symbol 1 ℂ ℂ 1 ↦ (S.coefficient (0, 0)) 1) heq
    simp [lam] at hc

/-- **Erratum 3 (`cos²(t)` example, printed lines 1368 and 1370)**:
for the `cos²(t)` / `1 + sin²(t)` operator on `[0, 1]`, the printed choices `a_{1,0} = 0` and
`a_{0,1}(t) = i sin(t)` satisfy the printed line 1368 identity
`a_{0,1} + cos(t) a_{1,0} = D_t cos t` and `IsHigherOrderHyperbolicOp`, yet
`¬ MeetsHyperbolicLevi` on `[0, 1]` (witnessed at `t = π / 6 ∈ [0, 1]`). -/
theorem erratum_example_cos_sq_unrepaired :
    let a01 : ℝ → Symbol 1 ℂ ℂ 0 := fun t ↦ (I * (Real.sin t : ℂ)) • oneSym0 1
    let a10 : ℝ → Symbol 1 ℂ ℂ 0 := 0
    let a00 : ℝ → Symbol 1 ℂ ℂ 0 := 0
    IsHigherOrderHyperbolicOp 1 (exCosSqA a01 a10 a00) exCosSqAprin
      (exCosSqBdiff a01 a10 a00) exCosSqLam exCosSqDlam ∧
    (∀ t ∈ Icc 0 1, a01 t + (Real.cos t : ℂ) • a10 t = (I * (Real.sin t : ℂ)) • oneSym0 1) ∧
    ¬ MeetsHyperbolicLevi 1 (exCosSqBdiff a01 a10 a00) exCosSqLam exCosSqDlam := by
  intro a01 a10 a00
  have ha01_c : ContinuousOnUniform (Icc 0 1) a01 :=
    (continuousOnUniform_const (Icc 0 1) isUniform_oneSym0).smul (by fun_prop)
  refine ⟨ex_cos_sq_hyperbolic one_pos ha01_c (continuousOnUniform_zero (Icc 0 1))
      (continuousOnUniform_zero (Icc 0 1)),
    fun t _ ↦ by simp [a01, a10], fun hLevi ↦ ?_⟩
  rw [meetsHyperbolicLevi_two_iff] at hLevi
  obtain ⟨lSub, _, hlSub⟩ := hLevi
  let t0 : ℝ := π / 6
  have ht0 : t0 ∈ Icc 0 1 := ⟨by positivity, by dsimp [t0]; linarith [Real.pi_lt_four]⟩
  have hsqrt3 : 1 < √3 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  refine symbol_neg_one_not_bounded (lSub t0) (c := (√3 - 1) / 2) (by linarith) fun R hR ↦ ?_
  let ξ : CoordinateSpace 1 := EuclideanSpace.single (0 : Fin 1) R
  have hpt := congrArg (fun S : Symbol 1 ℂ ℂ 0 ↦ (S.coefficient (0, ξ)) 1) (hlSub t0 ht0)
  simp only [Symbol.coefficient_sub, Symbol.coefficient_add, Symbol.coefficient_smul,
    Symbol.coefficient_inclusion, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, sub_apply, add_apply,
    smul_apply, smul_eq_mul, coefficient_mulSym0_one, coefficient_normRootDerivSym_one,
    coefficient_exCosSqBdiff_one, coefficient_exCosSqDlam_zero_one, a01, a10, a00,
    Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, Pi.zero_apply, Symbol.coefficient_zero,
    zero_apply, zero_mul, add_zero, coefficient_oneSym0, ContinuousLinearMap.id_apply, mul_one,
    t0, Real.sin_pi_div_six, Real.cos_pi_div_six] at hpt
  rw [show (ξ 0 : ℝ) = R by simp [ξ]] at hpt
  have heq : (I * ((1 / 2 : ℝ) : ℂ) * (R : ℂ)) * (((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ) -
      -I * ((((-2 * (1 / 2) * (√3 / 2) : ℝ) : ℂ) * (R : ℂ)) *
        (((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ)) =
      I * ((((1 - √3) / 2 * R : ℝ) : ℂ) * (((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ)) := by
    push_cast; ring
  have hwpos : 0 < (1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  rw [← hpt, heq, norm_mul, norm_I, one_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hwpos.le, Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (by linarith) hR.le), bracket_sq_single_zero R]
  exact le_of_eq (by ring)

/-- **Erratum 4 (Section 4.2 zero-root operator, printed lines 1410, 1419–1421)**:
with `n = 1, m = 3, T = 1`, `λ = (0, 0, 0)`, and constant lower-order coefficients
`a_{2,0} = 1, a_{1,1} = 0, a_{0,2} = -1, a_{0,1} = a_{1,0} = a_{0,0} = 0`:
1. printed equations `(1419)–(1421)` hold and `IsHigherOrderHyperbolicOp` holds on `[0, 1]`;
2. yet `d_{3,1} - e_{3,1} = -ξ_0^2 ⟨ξ⟩⁻² ∉ S⁻²`, so `¬ MeetsHyperbolicLevi 1 Bdiff lam dlam`. -/
theorem erratum_section_4_2_zero_root :
    let a20 : ℂ := 1
    let a11 : ℂ := 0
    let a02 : ℂ := -1
    let a01 : ℂ := 0
    let a10 : ℂ := 0
    let lam : ℕ → ℝ → Symbol 1 ℂ ℂ 1 := fun _ _ ↦ 0
    let dlam : ℕ → ℝ → Symbol 1 ℂ ℂ 1 := fun _ _ ↦ 0
    let Aprin : ∀ j : Fin 3, ℝ → Symbol 1 ℂ ℂ ((3 - j.1 : ℕ) : ℝ) := fun _ _ ↦ 0
    let A : ∀ j : Fin 3, ℝ → Symbol 1 ℂ ℂ ((3 - j.1 : ℕ) : ℝ) := fun j _ ↦
      if h : j.1 = 0 then -Symbol.inclusion (by rw [h]; norm_num) (xiPowSym 2)
      else if h2 : j.1 = 2 then Symbol.inclusion (by rw [h2]; norm_num) (oneSym0 1)
      else 0
    let Bdiff : Fin 3 → ℝ → Symbol 1 ℂ ℂ 0 := fun j _ ↦
      if j.1 = 0 then Symbol.inclusion (by norm_num : ((2 : ℕ) : ℝ) + (-2) ≤ 0)
        ((-xiPowSym 2).comp (japaneseBracket 1 ℂ (-2)))
      else if j.1 = 2 then oneSym0 1 else 0
    (a11 + 0 * a20 - 0 = 0 ∧ a02 + a11 + a20 = 0 ∧ a01 + a10 = 0) ∧
    IsHigherOrderHyperbolicOp 1 A Aprin Bdiff lam dlam ∧
    ¬ MeetsHyperbolicLevi 1 Bdiff lam dlam := by
  intro a20 a11 a02 a01 a10 lam dlam Aprin A Bdiff
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ?_, fun hLevi ↦ ?_⟩
  · have hxi2C : ContinuousOnUniform (Icc 0 1) (fun _ ↦ xiPowSym 2) :=
      continuousOnUniform_const (Icc 0 1) (isUniform_xiPowSym 2)
    have hA_c : ∀ j : Fin 3, ContinuousOnUniform (Icc 0 1) (A j) := fin3_forall
      (continuousOnUniform_congr (hxi2C.inclusion (by norm_num [Fin.val_zero])).neg
        fun t ↦ by simp [A])
      (continuousOnUniform_congr (continuousOnUniform_zero (Icc 0 1)) fun t ↦ by simp [A])
      (continuousOnUniform_congr (continuousOnUniform_const (Icc 0 1)
        (isUniform_oneSym0.inclusion (by norm_num [Fin.val_two]))) fun t ↦ by simp [A])
    have hB_c : ∀ j : Fin 3, ContinuousOnUniform (Icc 0 1) (Bdiff j) := fin3_forall
      (continuousOnUniform_congr ((hxi2C.neg.comp (continuousOnUniform_const (Icc 0 1)
        (isUniform_japaneseBracket (-2)))).inclusion (by norm_num)) fun t ↦ by simp [Bdiff])
      (continuousOnUniform_congr (continuousOnUniform_zero (Icc 0 1)) fun t ↦ by simp [Bdiff])
      (continuousOnUniform_congr (continuousOnUniform_const (Icc 0 1) isUniform_oneSym0)
        fun t ↦ by simp [Bdiff])
    rw [isHigherOrderHyperbolicOp_iff]
    refine ⟨one_pos, le_rfl, by decide, hA_c, fun _ ↦ continuousOnUniform_zero (Icc 0 1),
      fun _ _ _ ↦ isSpatialConst_zero _, hB_c, ?_,
      fun _ ↦ hasTimeDerivWithinUniform_const (Icc 0 1) Symbol.isUniform_zero,
      fun _ _ _ ↦ isSpatialConst_zero 1, fun _ _ _ ↦ isSpatialConst_zero 1,
      fun _ _ _ x ξ' ↦ by simp [lam], fun _ _ x ξ' ↦ by simp [Aprin, lam]⟩
    refine fin3_forall (fun t _ ↦ bFull_sub_bPrincipal_eq fun x ξ' ↦ ?_)
      (fun t _ ↦ bFull_sub_bPrincipal_eq fun x ξ' ↦ by simp [A, Aprin, Bdiff])
      (fun t _ ↦ bFull_sub_bPrincipal_eq fun x ξ' ↦ ?_)
    · simp only [A, Aprin, Bdiff, Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat, ↓reduceDIte,
        ↓reduceIte, Symbol.coefficient_comp, Symbol.coefficient_neg, Symbol.coefficient_inclusion,
        Symbol.coefficient_zero, Pi.neg_apply, Pi.zero_apply, neg_apply, zero_apply, sub_zero,
        clm_comp_apply_one, coefficient_japaneseBracket, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
      rw [show (((0 : ℝ) + 1 - (3 : ℝ)) / 2) = (-2 : ℝ) / 2 by norm_num]
    · simp only [A, Aprin, Bdiff, Fin.val_two, show ¬((2 : ℕ) = 0) by decide, ↓reduceDIte,
        ↓reduceIte, Symbol.coefficient_inclusion, Symbol.coefficient_zero, Pi.zero_apply,
        zero_apply, sub_zero, coefficient_oneSym0, ContinuousLinearMap.id_apply, Nat.cast_ofNat]
      rw [show (((2 : ℝ) + 1 - (3 : ℝ)) / 2) = 0 by norm_num, Real.rpow_zero,
        Complex.ofReal_one, mul_one]
  · rw [meetsHyperbolicLevi_three_iff] at hLevi
    obtain ⟨_, _, l20, _, hl20⟩ := hLevi
    obtain ⟨C, _, hC⟩ := exists_bound_scalar_slice (l20 0)
    let R : ℝ := C + 1
    let ξ : CoordinateSpace 1 := EuclideanSpace.single (0 : Fin 1) R
    have hpt := congrArg (fun S : Symbol 1 ℂ ℂ 0 ↦ (S.coefficient (0, ξ)) 1)
      (hl20 0 ⟨le_rfl, zero_le_one⟩)
    rw [(dLastRowSym_three_entries (n := 1) lam Bdiff 0).1,
      (eMatrixSym_three_entries (n := 1) lam dlam 0).2.2] at hpt
    simp only [Symbol.coefficient_sub, Symbol.coefficient_add, Symbol.coefficient_smul,
      Symbol.coefficient_inclusion, Symbol.coefficient_comp, Symbol.coefficient_neg,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, sub_apply, add_apply, smul_apply,
      neg_apply, smul_eq_mul, clm_comp_apply_one, coefficient_mulSym0_one,
      coefficient_normRootSym_one, coefficient_normRootDerivSym_one, coefficient_sqSym0_one,
      Bdiff, lam, dlam, Fin.val_zero, Fin.val_one, Fin.val_two, one_ne_zero,
      show ¬((1 : ℕ) = 2) by decide, show ¬((2 : ℕ) = 0) by decide, ↓reduceIte,
      Symbol.coefficient_zero, Pi.zero_apply, zero_apply, zero_mul, mul_zero, add_zero, sub_zero,
      neg_zero, ne_eq, not_false_eq_true, zero_pow, coefficient_japaneseBracket,
      ContinuousLinearMap.id_apply, mul_one, coefficient_xiPowSym_one] at hpt
    rw [show (ξ 0 : ℝ) = R by simp [ξ]] at hpt
    have hbound := hC ξ
    rw [← hpt, show (-2 : ℝ) / 2 = -1 by norm_num, norm_mul, norm_neg, ← Complex.ofReal_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg R),
      Real.norm_of_nonneg (by positivity), bracket_sq_single_zero R] at hbound
    have hle := le_of_mul_le_mul_right hbound (Real.rpow_pos_of_pos (by positivity) (-1 : ℝ))
    dsimp [R] at hle; nlinarith

/-- **Erratum 5 (`Example 4.1` / `\label{ex-order-2}`, printed lines 1330, 1338)**:
with `α = 1, β = 1, t₀ = 0, T = 1`, the printed second-bullet formula `a_{1,0} = 0` and
`a_{0,1}(t) = -i α t^{α - 1} = -i` satisfies the printed line 1330 equation
`a_{0,1}(t) + t^1 a_{1,0}(t) = D_t(t^1) = -i`, yet fails the true Levi condition
`d_{2,1} - e_{2,1} ∈ C([0, 1], S⁻¹)` since `d_{2,1} - e_{2,1} = -i (1 - 2 t) ξ ⟨ξ⟩⁻¹ ∉ S⁻¹`
at `t = 0`. -/
theorem erratum_ex_order_two_unrepaired :
    let a01 : ℝ → ℂ := fun _ ↦ -I
    let a10 : ℝ → ℂ := 0
    let a00 : ℝ → ℂ := 0
    (∀ t ∈ Icc (0 : ℝ) 1, a01 t + ((t ^ (1 : ℕ) : ℝ) : ℂ) * a10 t = -I) ∧
    ¬ MeetsHyperbolicLevi 1 (exOrderTwoBdiff a01 a10 a00)
      (exOrderTwoLam 1 1 0) (exOrderTwoDlam 1 1 0) := by
  intro a01 a10 a00
  refine ⟨fun t _ ↦ by simp [a01, a10], fun hLevi ↦ ?_⟩
  rw [meetsHyperbolicLevi_two_iff] at hLevi
  obtain ⟨lSub, _, hlSub⟩ := hLevi
  refine symbol_neg_one_not_bounded (lSub 0) (c := 1) one_pos fun R hR ↦ ?_
  let ξ : CoordinateSpace 1 := EuclideanSpace.single (0 : Fin 1) R
  have hpt := congrArg (fun S : Symbol 1 ℂ ℂ 0 ↦ (S.coefficient (0, ξ)) 1)
    (hlSub 0 ⟨le_rfl, zero_le_one⟩)
  simp only [Symbol.coefficient_sub, Symbol.coefficient_add, Symbol.coefficient_smul,
    Symbol.coefficient_inclusion, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, sub_apply, add_apply,
    smul_apply, smul_eq_mul, coefficient_mulSym0_one, coefficient_normRootSym_one,
    coefficient_normRootDerivSym_one, coefficient_exOrderTwoBdiff_one,
    coefficient_exOrderTwoLam_zero_one, coefficient_exOrderTwoDlam_zero_one, a01, a10, a00,
    Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, Pi.zero_apply, zero_mul, add_zero,
    mul_zero, Nat.cast_one, mul_one, show (2 : ℕ) * 1 - 1 = 1 by decide, pow_one,
    Complex.ofReal_zero, sub_zero] at hpt
  rw [show (ξ 0 : ℝ) = R by simp [ξ]] at hpt
  have hwpos : 0 < (1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  rw [← hpt, norm_mul, norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hR.le, Real.norm_of_nonneg hwpos.le, bracket_sq_single_zero R, one_mul]

/-- **Erratum 6 (Example 3.5 / `\label{ex_3_3}` line 1157 & Example 4.4 line 1444)**:
for roots `(ξ, a(t)ξ, b(t)ξ)` with `a(0) * b(0) ≠ 0`, the printed PDE term `+a(t)b(t) D_x^3`
(corresponding to `A_{(3)} = -a(t)b(t) ξ^3` in `D_t^3 - ∑ A_{3-j} D_t^j`) fails the
characteristic polynomial identity of `IsHigherOrderHyperbolicOp` at `t = 0, x = 0, ξ = (1)`
(giving constant term `+a(0)b(0) ≠ -a(0)b(0)`), for any `a, b` with `a(0)b(0) ≠ 0`, and in
particular for `(1, 1)` and `(cos t, 1 + sin² t)`. -/
theorem erratum_ex33_sign_dx3 :
    let mkAprin : (ℝ → ℝ) → (ℝ → ℝ) →
        ∀ j : Fin 3, ℝ → Symbol 1 ℂ ℂ ((3 - j.1 : ℕ) : ℝ)
      | a, b, 0, t => ((-(a t * b t) : ℝ) : ℂ) • xiPowSym 3
      | a, b, 1, t => ((-(a t * b t + a t + b t) : ℝ) : ℂ) • xiPowSym 2
      | a, b, 2, t => ((a t + b t + 1 : ℝ) : ℂ) • xiPowSym 1
    (∀ a b : ℝ → ℝ, a 0 * b 0 ≠ 0 →
      ∀ (A : ∀ j : Fin 3, ℝ → Symbol 1 ℂ ℂ ((3 - j.1 : ℕ) : ℝ))
        (Bdiff : Fin 3 → ℝ → Symbol 1 ℂ ℂ 0) (dlam : ℕ → ℝ → Symbol 1 ℂ ℂ 1),
        ¬ IsHigherOrderHyperbolicOp 1 A (mkAprin a b) Bdiff (ex33Lam a b) dlam) ∧
    (¬ IsHigherOrderHyperbolicOp 1 (mkAprin (fun _ ↦ 1) (fun _ ↦ 1))
      (mkAprin (fun _ ↦ 1) (fun _ ↦ 1)) (fun _ _ ↦ 0)
      (ex33Lam (fun _ ↦ 1) (fun _ ↦ 1)) (fun _ _ ↦ 0)) ∧
    ¬ IsHigherOrderHyperbolicOp 1 (mkAprin Real.cos (fun t ↦ 1 + Real.sin t ^ 2))
      (mkAprin Real.cos (fun t ↦ 1 + Real.sin t ^ 2)) (fun _ _ ↦ 0)
      (ex33Lam Real.cos (fun t ↦ 1 + Real.sin t ^ 2)) (fun _ _ ↦ 0) := by
  intro mkAprin
  have hgen : ∀ a b : ℝ → ℝ, a 0 * b 0 ≠ 0 →
      ∀ (A : ∀ j : Fin 3, ℝ → Symbol 1 ℂ ℂ ((3 - j.1 : ℕ) : ℝ))
        (Bdiff : Fin 3 → ℝ → Symbol 1 ℂ ℂ 0) (dlam : ℕ → ℝ → Symbol 1 ℂ ℂ 1),
        ¬ IsHigherOrderHyperbolicOp 1 A (mkAprin a b) Bdiff (ex33Lam a b) dlam := by
    intro a b hab A Bdiff dlam hHyp
    rw [isHigherOrderHyperbolicOp_iff] at hHyp
    let ξ : CoordinateSpace 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    have hchar := congrArg (fun p : Polynomial ℂ ↦ p.eval 0)
      (hHyp.2.2.2.2.2.2.2.2.2.2.2.2 0 ⟨le_rfl, zero_le_one⟩ 0 ξ)
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.prod_univ_three,
      mkAprin, ex33Lam_zero, ex33Lam_one, ex33Lam_two, Symbol.coefficient_smul, Pi.smul_apply,
      smul_apply, smul_eq_mul, coefficient_xiPowSym_one, coefficient_xiSym_one, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hchar
    have hxi : (ξ 0 : ℂ) = 1 := by simp [ξ]
    rw [hxi] at hchar
    push_cast at hchar
    have hprod0 : ((a 0 : ℂ) * (b 0 : ℂ)) = 0 := by
      have h2 : (2 : ℂ) * ((a 0 : ℂ) * (b 0 : ℂ)) = 0 := by linear_combination hchar
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hreal : a 0 * b 0 = 0 :=
      Complex.ofReal_eq_zero.mp (by simpa [Complex.ofReal_mul] using hprod0)
    exact hab hreal
  exact ⟨hgen, hgen _ _ (by norm_num) _ _ _, hgen _ _ (by norm_num) _ _ _⟩

end ErrataCounterexamples

end Papers.arxiv_2405_04927
