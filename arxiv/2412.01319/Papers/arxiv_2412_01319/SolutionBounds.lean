module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuma Furuta, "On the classification of
   duality defects in $c=2$ compact boson CFTs with a discrete group orbifold", arXiv:2412.01319
   (v1), https://arxiv.org/abs/2412.01319, DOI: https://doi.org/10.1007/JHEP06(2025)219.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.NumberTheory.Modular
public import Papers.arxiv_2412_01319.Defs
public import Papers.arxiv_2412_01319.QuadraticEquations

import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Basic

/-!
# Solution Bounds, Fundamental Domain Coverage, and Square-Torus Classification

This module proves the arithmetic–geometric mean solution bounds for the two-variable integer
quadratic equations, establishes coverage of the modular fundamental domain, and classifies
duality defects at the symmetry-enhanced square torus $(\tau, \rho) = (i, i)$ for Yuma Furuta,
*On the classification of duality defects in $c=2$ compact boson CFTs with a discrete group
orbifold* (`arXiv:2412.01319v1`, Section 3.3 and Appendix A) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_01319.prop32Domain_iff_one_half_lt`, `Papers.arxiv_2412_01319.prop_3_2`,
  `Papers.arxiv_2412_01319.quadEqTauScaled_product_bound`,
  `Papers.arxiv_2412_01319.quadEqRhoScaled_product_bound`: domain characterization,
  axis-vanishing theorem, and $(p, q)$-weighted AM–GM product bounds.
* `Papers.arxiv_2412_01319.sl2_eq_T_zpow_of_a_eq_one_c_eq_zero`,
  `Papers.arxiv_2412_01319.sl2_eq_S_mul_T_zpow_of_a_eq_zero_c_eq_one`,
  `Papers.arxiv_2412_01319.prop32Domain_of_mem_fdo`,
  `Papers.arxiv_2412_01319.prop32Domain_iff_of_mem_fd`,
  `Papers.arxiv_2412_01319.prop32Domain_iff_ne_rho_of_mem_fd_re_lt`: $S$/$T$ factorizations and
  modular fundamental domain coverage.
* `Papers.arxiv_2412_01319.symmetryEnhanced_coprime_iff`,
  `Papers.arxiv_2412_01319.ncard_symmetryEnhancedType00Dualities`,
  `Papers.arxiv_2412_01319.ncard_symmetryEnhancedAllDualities`: coprime uniqueness and exact
  $4$- and $16$-element projective duality counts at $(\tau, \rho) = (i, i)$.

## Source correspondence

* `Furuta2411.tex:822-876` (Section 3.3, Proposition 3.7 `\label{prop:3.2}`, Equation (3.59)
  `\label{eq:3.59}`, Figure 3.1 `\label{fig:3.1}`, and $(\tau, \rho) = (i, i)$ example).
* `Furuta2411.tex:988-1064` (Appendix A, labeled `\label{appendix:b}`, proof of Proposition 3.7).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01319

open Complex Matrix UpperHalfPlane
open scoped MatrixGroups Matrix.SpecialLinearGroup UpperHalfPlane

/-! ### AM–GM Bounds and Generator Factorizations -/

/-- Characterization of `Prop32Domain` via the inequality $1/2 < |\tau| - |\mathrm{Re}\,\tau|$. -/
theorem prop32Domain_iff_one_half_lt (τ : ℂ) : Prop32Domain τ ↔ 1 / 2 < ‖τ‖ - |τ.re| := by
  rw [prop32Domain_iff]
  have habs : ((0 ≤ τ.re ∧ τ.re + 1 / 4 < τ.im ^ 2) ∨ (τ.re < 0 ∧ -τ.re + 1 / 4 < τ.im ^ 2)) ↔
      |τ.re| + 1 / 4 < τ.im ^ 2 := by
    rcases le_or_gt 0 τ.re with hre | hre
    · simp [abs_of_nonneg hre, hre, not_lt.mpr hre]
    · simp [abs_of_neg hre, hre, not_le.mpr hre]
  rw [habs]
  have hnorm_sq : ‖τ‖ ^ 2 = |τ.re| ^ 2 + τ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]; ring
  have hlhs : 0 ≤ |τ.re| + 1 / 2 := by positivity
  have hrhs : 0 ≤ ‖τ‖ := norm_nonneg τ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq : (|τ.re| + 1 / 2) ^ 2 < ‖τ‖ ^ 2 := by nlinarith [hnorm_sq]
    linarith [show |τ.re| + 1 / 2 < ‖τ‖ by nlinarith]
  · have hlt : |τ.re| + 1 / 2 < ‖τ‖ := by linarith
    nlinarith [hnorm_sq, show (|τ.re| + 1 / 2) ^ 2 < ‖τ‖ ^ 2 by nlinarith]

private theorem two_mul_norm_sub_abs_re_mul_abs_le {r : ℝ} (hr : 0 < r) (τ : ℂ) (x y : ℝ) :
    2 * (‖τ‖ - |τ.re|) * |x * y| ≤ r * x ^ 2 - 2 * τ.re * x * y + (1 / r) * ‖τ‖ ^ 2 * y ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt r * |x| - (1 / Real.sqrt r) * ‖τ‖ * |y|) ^ 2 := sq_nonneg _
  have hr_sq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  have hinv_sq : (1 / Real.sqrt r) ^ 2 = 1 / r := by rw [div_pow, one_pow, hr_sq]
  have hmul_inv : Real.sqrt r * (1 / Real.sqrt r) = 1 :=
    mul_one_div_cancel (Real.sqrt_pos.mpr hr).ne'
  have hexp : (Real.sqrt r * |x| - (1 / Real.sqrt r) * ‖τ‖ * |y|) ^ 2 =
      r * x ^ 2 + (1 / r) * ‖τ‖ ^ 2 * y ^ 2 - 2 * ‖τ‖ * |x * y| := by
    calc (Real.sqrt r * |x| - (1 / Real.sqrt r) * ‖τ‖ * |y|) ^ 2
        = Real.sqrt r ^ 2 * |x| ^ 2 + (1 / Real.sqrt r) ^ 2 * ‖τ‖ ^ 2 * |y| ^ 2 -
            2 * (Real.sqrt r * (1 / Real.sqrt r)) * ‖τ‖ * (|x| * |y|) := by ring
      _ = r * x ^ 2 + (1 / r) * ‖τ‖ ^ 2 * y ^ 2 - 2 * ‖τ‖ * |x * y| := by
          rw [hr_sq, hinv_sq, hmul_inv, sq_abs, sq_abs, ← abs_mul]; ring
  have hre : τ.re * (x * y) ≤ |τ.re| * |x * y| := by rw [← abs_mul]; exact le_abs_self _
  linarith

/-- If $|xy| < 1$ for integers $x, y \in \mathbb{Z}$, then $x = 0$ or $y = 0$. -/
theorem int_mul_eq_zero_of_abs_cast_lt_one {x y : ℤ} (h : |(x * y : ℝ)| < 1) :
    x = 0 ∨ y = 0 := by
  by_contra hne; push Not at hne
  have hcast : ((1 : ℤ) : ℝ) ≤ ((|x * y| : ℤ) : ℝ) :=
    Int.cast_le.mpr (Int.one_le_abs (mul_ne_zero hne.1 hne.2))
  linarith [show (1 : ℝ) ≤ |(x * y : ℝ)| by simpa [Int.cast_abs, Int.cast_mul] using hcast]

/-- If $\tau \in \mathbb{C}$ satisfies `Prop32Domain`, then for all positive integers
$N_1, N_2, W_1, W_2$, any integer solution $(x, y)$ to `quadEqProp32` satisfies $x = 0$ or
$y = 0$. -/
theorem prop_3_2 (τ : ℂ) (hτ : Prop32Domain τ) (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (x y : ℤ) :
    quadEqProp32 N₁ N₂ W₁ W₂ τ x y → x = 0 ∨ y = 0 := by
  intro heq; rw [quadEqProp32_iff] at heq
  have hdom : 1 / 2 < ‖τ‖ - |τ.re| := (prop32Domain_iff_one_half_lt τ).mp hτ
  set r : ℝ := (N₁ * W₂ : ℝ) / (N₂ * W₁ : ℝ)
  have hinv : (N₂ * W₁ : ℝ) / (N₁ * W₂ : ℝ) = 1 / r := by simp [r]
  have hbound := two_mul_norm_sub_abs_re_mul_abs_le (by positivity : 0 < r) τ (x : ℝ) (y : ℝ)
  rw [← hinv, heq] at hbound
  exact int_mul_eq_zero_of_abs_cast_lt_one (by by_contra hge; nlinarith [not_lt.mp hge])

/-- Under `Prop32Domain τ`, any integer solution $(x, y)$ of `quadEqTau00` satisfies $x = 0$ or
$y = 0$. -/
theorem quadEqTau00_eq_zero_or_eq_zero (τ : ℂ) (hτ : Prop32Domain τ) (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (x y : ℤ)
    (heq : quadEqTau00 N₁ N₂ W₁ W₂ τ x y) : x = 0 ∨ y = 0 := by
  apply prop_3_2 τ hτ N₂ N₁ W₂ W₁ hN₂ hN₁ hW₂ hW₁ x y
  rw [quadEqProp32_iff]; rw [quadEqTau00_iff] at heq
  rcases (⟨by positivity, by positivity, by positivity, by positivity⟩ :
      (N₁ : ℝ) ≠ 0 ∧ (N₂ : ℝ) ≠ 0 ∧ (W₁ : ℝ) ≠ 0 ∧ (W₂ : ℝ) ≠ 0) with ⟨_, _, _, _⟩
  field_simp; linarith

/-- Under `Prop32Domain ρ`, any integer solution $(x', y')$ of `quadEqRho00` satisfies $x' = 0$ or
$y' = 0$. -/
theorem quadEqRho00_eq_zero_or_eq_zero (ρ : ℂ) (hρ : Prop32Domain ρ) (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (x' y' : ℤ)
    (heq : quadEqRho00 N₁ N₂ W₁ W₂ ρ x' y') : x' = 0 ∨ y' = 0 := by
  apply prop_3_2 ρ hρ N₁ W₁ W₂ N₂ hN₁ hW₁ hW₂ hN₂ x' y'
  rw [quadEqProp32_iff]; rw [quadEqRho00_iff] at heq
  rcases (⟨by positivity, by positivity, by positivity, by positivity⟩ :
      (N₁ : ℝ) ≠ 0 ∧ (N₂ : ℝ) ≠ 0 ∧ (W₁ : ℝ) ≠ 0 ∧ (W₂ : ℝ) ≠ 0) with ⟨_, _, _, _⟩
  field_simp; linarith

/-- Arithmetic–geometric mean upper bound on $|xy|$ for solutions of the $(p, q)$-weighted $\tau$
quadratic equation. -/
theorem quadEqTauScaled_product_bound {p q : ℝ} (hp : 0 < p)
    (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂)
    (τ : ℂ) (x y : ℤ) (heq : quadEqTauScaled p q N₁ N₂ W₁ W₂ τ x y) :
    2 * (‖τ‖ - |τ.re|) * |(x * y : ℝ)| ≤ q / p := by
  rw [quadEqTauScaled_iff] at heq
  rcases (⟨by positivity, by positivity, by positivity, by positivity, hp.ne'⟩ :
      (N₁ : ℝ) ≠ 0 ∧ (N₂ : ℝ) ≠ 0 ∧ (W₁ : ℝ) ≠ 0 ∧ (W₂ : ℝ) ≠ 0 ∧ p ≠ 0) with ⟨_, _, _, _, _⟩
  set r : ℝ := (N₂ * W₁ : ℝ) / (N₁ * W₂ : ℝ)
  have hbound := two_mul_norm_sub_abs_re_mul_abs_le (by positivity : 0 < r) τ (x : ℝ) (y : ℝ)
  have hrhs : r * (x : ℝ) ^ 2 - 2 * τ.re * (x : ℝ) * (y : ℝ) +
      (1 / r) * ‖τ‖ ^ 2 * (y : ℝ) ^ 2 = q / p := by simp only [r]; field_simp; linarith
  linarith

/-- Arithmetic–geometric mean upper bound on $|x'y'|$ for the $(p, q)$-weighted $\rho$ quadratic
equation. -/
theorem quadEqRhoScaled_product_bound {p q : ℝ} (hq : 0 < q)
    (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂)
    (ρ : ℂ) (x' y' : ℤ) (heq : quadEqRhoScaled p q N₁ N₂ W₁ W₂ ρ x' y') :
    2 * (‖ρ‖ - |ρ.re|) * |(x' * y' : ℝ)| ≤ p / q := by
  rw [quadEqRhoScaled_iff] at heq
  rcases (⟨by positivity, by positivity, by positivity, by positivity, hq.ne'⟩ :
      (N₁ : ℝ) ≠ 0 ∧ (N₂ : ℝ) ≠ 0 ∧ (W₁ : ℝ) ≠ 0 ∧ (W₂ : ℝ) ≠ 0 ∧ q ≠ 0) with ⟨_, _, _, _, _⟩
  set r : ℝ := (N₁ * N₂ : ℝ) / (W₁ * W₂ : ℝ)
  have hbound := two_mul_norm_sub_abs_re_mul_abs_le (by positivity : 0 < r) ρ (x' : ℝ) (y' : ℝ)
  have hrhs : r * (x' : ℝ) ^ 2 - 2 * ρ.re * (x' : ℝ) * (y' : ℝ) +
      (1 / r) * ‖ρ‖ ^ 2 * (y' : ℝ) ^ 2 = p / q := by simp only [r]; field_simp; linarith
  linarith

/-- An element $g \in \mathrm{SL}(2, \mathbb{Z})$ with $g_{00} = 1$ and $g_{10} = 0$ is the pure
translation power $T^{g_{01}}$. -/
theorem sl2_eq_T_zpow_of_a_eq_one_c_eq_zero (g : SL(2, ℤ)) (ha : g 0 0 = 1) (hc : g 1 0 = 0) :
    g = ModularGroup.T ^ (g 0 1) := by
  have hdet := g.det_coe
  have hd : g 1 1 = 1 := by rw [Matrix.det_fin_two, ha, hc] at hdet; omega
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ha, hc, hd, ModularGroup.coe_T_zpow, show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]

/-- An element $g \in \mathrm{SL}(2, \mathbb{Z})$ with $g_{00} = 0$ and $g_{10} = 1$ factors as
$S T^{g_{11}}$. -/
theorem sl2_eq_S_mul_T_zpow_of_a_eq_zero_c_eq_one (g : SL(2, ℤ))
    (ha : g 0 0 = 0) (hc : g 1 0 = 1) : g = ModularGroup.S * ModularGroup.T ^ (g 1 1) := by
  simpa [ha] using ModularGroup.g_eq_of_c_eq_one hc

/-! ### Fundamental Domain Coverage -/

/-- Every point in the open modular fundamental domain `ModularGroup.fdo` satisfies
`Prop32Domain`. -/
theorem prop32Domain_of_mem_fdo {τ : ℍ} (hτ : τ ∈ ModularGroup.fdo) : Prop32Domain (τ : ℂ) := by
  rw [prop32Domain_iff_one_half_lt]
  have hmem : (τ : ℂ) ∈ ((↑) : ℍ → ℂ) '' ModularGroup.fdo := ⟨τ, hτ, rfl⟩
  rw [ModularGroup.coe_fdo] at hmem; linarith [hmem.2.1, hmem.2.2]

/-- On the closed modular fundamental domain `ModularGroup.fd`, `Prop32Domain` holds precisely
away from the two corner points $\rho = e^{2\pi i/3}$ and $1 + \rho = e^{\pi i/3}$. -/
theorem prop32Domain_iff_of_mem_fd {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) :
    Prop32Domain (τ : ℂ) ↔ τ ≠ UpperHalfPlane.ρ ∧ τ ≠ (1 : ℝ) +ᵥ UpperHalfPlane.ρ := by
  rw [prop32Domain_iff_one_half_lt]
  have hmem : (τ : ℂ) ∈ ((↑) : ℍ → ℂ) '' ModularGroup.fd := ⟨τ, hτ, rfl⟩
  rw [ModularGroup.coe_fd] at hmem; rcases hmem with ⟨_, hnorm, hre⟩
  refine ⟨fun hlt ↦ ⟨?_, ?_⟩, fun ⟨hne1, hne2⟩ ↦ ?_⟩
  · rintro rfl
    rw [UpperHalfPlane.norm_ρ, UpperHalfPlane.coe_re, UpperHalfPlane.re_ρ] at hlt; norm_num at hlt
  · rintro rfl
    have h1 : ‖(((1 : ℝ) +ᵥ UpperHalfPlane.ρ : ℍ) : ℂ)‖ = 1 := by
      rw [UpperHalfPlane.coe_vadd_one_ρ, UpperHalfPlane.norm_ρ_add_one]
    rw [h1, UpperHalfPlane.coe_re, UpperHalfPlane.vadd_re, UpperHalfPlane.re_ρ] at hlt
    norm_num at hlt
  · by_contra hle
    have heq_norm : ‖(τ : ℂ)‖ = 1 := by linarith
    rcases abs_cases (τ : ℂ).re with ⟨hval, _⟩ | ⟨hval, _⟩
    · exact hne2 (UpperHalfPlane.eq_vadd_one_ρ_of_re_eq_half heq_norm (by linarith))
    · exact hne1 (UpperHalfPlane.eq_ρ_of_re_eq_neg_half heq_norm (by linarith))

/-- On the standard half-open fundamental domain ($\tau \in \mathcal{D}$ with
$\mathrm{Re}\,\tau < 1/2$), `Prop32Domain` holds if and only if $\tau \ne e^{2\pi i/3}$. -/
theorem prop32Domain_iff_ne_rho_of_mem_fd_re_lt {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (hre : τ.re < 1 / 2) : Prop32Domain (τ : ℂ) ↔ τ ≠ UpperHalfPlane.ρ := by
  rw [prop32Domain_iff_of_mem_fd hτ]
  have hne : τ ≠ (1 : ℝ) +ᵥ UpperHalfPlane.ρ := by
    rintro rfl; rw [UpperHalfPlane.vadd_re, UpperHalfPlane.re_ρ] at hre; linarith
  simp [hne]

/-! ### Symmetry-Enhanced Point $(\tau, \rho) = (i, i)$ -/

private theorem unit_circle_quad_int_iff {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (x y : ℤ) :
    (((B : ℝ) / (A : ℝ)) * (x : ℝ) ^ 2 + ((A : ℝ) / (B : ℝ)) * (y : ℝ) ^ 2 = 1 ∧
        IsIntReal (-((A : ℝ) / (B : ℝ)) * (y : ℝ)) ∧
        IsIntReal (((B : ℝ) / (A : ℝ)) * (x : ℝ))) ↔
      A = B ∧ (x, y) ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ)) := by
  have hA0 : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  constructor
  · rintro ⟨heq, hz, hw⟩
    rw [isIntReal_iff] at hz hw; rcases hz with ⟨mz, hmz⟩; rcases hw with ⟨mw, hmw⟩
    obtain ⟨g, K₁, K₂, hg_pos, hK₁_pos, hK₂_pos, hcop, hA_eq, hB_eq⟩ :
        ∃ g K₁ K₂ : ℕ, 0 < g ∧ 0 < K₁ ∧ 0 < K₂ ∧ Nat.Coprime K₁ K₂ ∧
          A = K₁ * g ∧ B = K₂ * g := by
      refine ⟨Nat.gcd A B, A / Nat.gcd A B, B / Nat.gcd A B, Nat.gcd_pos_of_pos_left B hA, ?_, ?_,
        Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left B hA),
        (Nat.div_mul_cancel (Nat.gcd_dvd_left A B)).symm,
        (Nat.div_mul_cancel (Nat.gcd_dvd_right A B)).symm⟩
      · have h1 := (Nat.div_mul_cancel (Nat.gcd_dvd_left A B)).symm
        by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, zero_mul] at h1; omega
      · have h1 := (Nat.div_mul_cancel (Nat.gcd_dvd_right A B)).symm
        by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, zero_mul] at h1; omega
    have hgZ : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hwx_int : mw * (K₁ : ℤ) = (K₂ : ℤ) * x := by
      have hcast : mw * (A : ℤ) = (B : ℤ) * x :=
        by exact_mod_cast (show (mw : ℝ) * A = B * x by rw [hmw]; field_simp)
      rw [hA_eq, hB_eq] at hcast; push_cast at hcast; exact mul_right_cancel₀ hgZ (by linarith)
    have hzy_int : (-mz) * (K₂ : ℤ) = (K₁ : ℤ) * y := by
      have hmz' : (-mz : ℝ) = ((A : ℝ) / (B : ℝ)) * (y : ℝ) := by linarith
      have hcast : (-mz) * (B : ℤ) = (A : ℤ) * y :=
        by exact_mod_cast (show (-mz : ℝ) * B = A * y by rw [hmz']; field_simp)
      rw [hA_eq, hB_eq] at hcast; push_cast at hcast; exact mul_right_cancel₀ hgZ (by linarith)
    have hbez : (K₁ : ℤ) * Int.gcdA K₁ K₂ + (K₂ : ℤ) * Int.gcdB K₁ K₂ = 1 := by
      have hg1 := Int.gcd_eq_gcd_ab (K₁ : ℤ) (K₂ : ℤ)
      have hgcd : Int.gcd (K₁ : ℤ) (K₂ : ℤ) = 1 := hcop
      rw [hgcd, Nat.cast_one] at hg1; linarith
    obtain ⟨d₁, rfl⟩ : ∃ d₁ : ℤ, x = (K₁ : ℤ) * d₁ := ⟨x * Int.gcdA K₁ K₂ + mw * Int.gcdB K₁ K₂,
      by linear_combination -x * hbez - Int.gcdB K₁ K₂ * hwx_int⟩
    obtain ⟨d₂, rfl⟩ : ∃ d₂ : ℤ, y = (K₂ : ℤ) * d₂ :=
      ⟨(-mz) * Int.gcdA K₁ K₂ + y * Int.gcdB K₁ K₂,
        by linear_combination -y * hbez - Int.gcdA K₁ K₂ * hzy_int⟩
    have hprod_one : (K₁ : ℤ) * (K₂ : ℤ) * (d₁ ^ 2 + d₂ ^ 2) = 1 := by
      have h := congr_arg (fun u ↦ u * ((A : ℝ) * (B : ℝ))) heq; field_simp at h
      have hreal : (B : ℝ) ^ 2 * (((K₁ : ℤ) * d₁ : ℤ) : ℝ) ^ 2 +
          (A : ℝ) ^ 2 * (((K₂ : ℤ) * d₂ : ℤ) : ℝ) ^ 2 = (A : ℝ) * (B : ℝ) := by linarith
      rw [hA_eq, hB_eq] at hreal; push_cast at hreal
      have hnz : (K₁ : ℝ) * (K₂ : ℝ) * (g : ℝ) ^ 2 ≠ 0 := by positivity
      exact_mod_cast mul_right_cancel₀ hnz (by linarith :
        ((K₁ : ℝ) * (K₂ : ℝ) * ((d₁ : ℝ) ^ 2 + (d₂ : ℝ) ^ 2)) *
          ((K₁ : ℝ) * (K₂ : ℝ) * (g : ℝ) ^ 2) = 1 * ((K₁ : ℝ) * (K₂ : ℝ) * (g : ℝ) ^ 2))
    have hK₁_one : (K₁ : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg K₁)
      (by rw [mul_assoc] at hprod_one; exact hprod_one)
    rw [hK₁_one, one_mul] at hprod_one
    have hK₂_one : (K₂ : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg K₂) hprod_one
    have hd_one : d₁ ^ 2 + d₂ ^ 2 = 1 := by rw [hK₂_one, one_mul] at hprod_one; exact hprod_one
    have hK₁_nat : K₁ = 1 := by exact_mod_cast hK₁_one
    have hK₂_nat : K₂ = 1 := by exact_mod_cast hK₂_one
    refine ⟨by rw [hA_eq, hB_eq, hK₁_nat, hK₂_nat], ?_⟩
    rw [hK₁_one, hK₂_one, one_mul, one_mul]
    by_cases hd₁0 : d₁ = 0
    · subst hd₁0; rcases sq_eq_one_iff.mp (by linarith : d₂ ^ 2 = 1) with rfl | rfl <;> simp
    · have hd₁_ge : 1 ≤ d₁ ^ 2 := by have := sq_pos_of_ne_zero hd₁0; omega
      have hd₂0 : d₂ = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg d₂] : d₂ ^ 2 = 0)
      subst hd₂0; rcases sq_eq_one_iff.mp (by linarith : d₁ ^ 2 = 1) with rfl | rfl <;> simp
  · rintro ⟨rfl, hmem⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨by field_simp; ring, ?_, ?_⟩ <;> simp [div_self hA0, IsIntReal.neg]

/-- Complete characterization of integral solutions to the $\tau = i$ type-$(0, 0)$ equations for
arbitrary positive orbifold orders $N_1, N_2, W_1, W_2$. -/
theorem quadEqTau00_I_int_iff (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (x₀ y₀ : ℤ) :
    (quadEqTau00 N₁ N₂ W₁ W₂ UpperHalfPlane.I x₀ y₀ ∧
        IsIntReal (z0Type00 N₁ N₂ W₁ W₂ UpperHalfPlane.I y₀) ∧
        IsIntReal (w0Type00 N₁ N₂ W₁ W₂ UpperHalfPlane.I x₀ y₀)) ↔
      N₁ * W₂ = N₂ * W₁ ∧ (x₀, y₀) ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ)) := by
  rcases (⟨by positivity, by positivity, by positivity, by positivity⟩ :
      (N₁ : ℝ) ≠ 0 ∧ (N₂ : ℝ) ≠ 0 ∧ (W₁ : ℝ) ≠ 0 ∧ (W₂ : ℝ) ≠ 0) with ⟨_, _, _, _⟩
  rw [← unit_circle_quad_int_iff (mul_pos hN₁ hW₂) (mul_pos hN₂ hW₁) x₀ y₀,
    quadEqTau00_iff, z0Type00_apply, w0Type00_apply]
  simp only [UpperHalfPlane.coe_I, Complex.I_re, Complex.norm_I, one_pow, mul_one, mul_zero,
    zero_mul, sub_zero, zero_add, Nat.cast_mul]
  exact and_congr_left fun _ ↦
    ⟨fun h ↦ by field_simp; linarith, fun h ↦ by field_simp at h; linarith⟩

/-- Complete characterization of integral solutions to the $\rho = i$ type-$(0, 0)$ equations for
arbitrary positive orbifold orders $N_1, N_2, W_1, W_2$. -/
theorem quadEqRho00_I_int_iff (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (x'₀ y'₀ : ℤ) :
    (quadEqRho00 N₁ N₂ W₁ W₂ UpperHalfPlane.I x'₀ y'₀ ∧
        IsIntReal (z0PrimeType00 N₁ N₂ W₁ W₂ UpperHalfPlane.I y'₀) ∧
        IsIntReal (w0PrimeType00 N₁ N₂ W₁ W₂ UpperHalfPlane.I x'₀ y'₀)) ↔
      W₁ * W₂ = N₁ * N₂ ∧
        (x'₀, y'₀) ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ)) := by
  rcases (⟨by positivity, by positivity, by positivity, by positivity⟩ :
      (N₁ : ℝ) ≠ 0 ∧ (N₂ : ℝ) ≠ 0 ∧ (W₁ : ℝ) ≠ 0 ∧ (W₂ : ℝ) ≠ 0) with ⟨_, _, _, _⟩
  rw [← unit_circle_quad_int_iff (mul_pos hW₁ hW₂) (mul_pos hN₁ hN₂) x'₀ y'₀,
    quadEqRho00_iff, z0PrimeType00_apply, w0PrimeType00_apply]
  simp only [UpperHalfPlane.coe_I, Complex.I_re, Complex.norm_I, one_pow, mul_one, mul_zero,
    zero_mul, sub_zero, zero_add, Nat.cast_mul]
  exact and_congr_left fun _ ↦
    ⟨fun h ↦ by field_simp; linarith, fun h ↦ by field_simp at h; linarith⟩

/-- At the symmetry-enhanced point $(\tau, \rho) = (i, i)$, coprime positive orbifold orders
$(N_1, W_1)$ and $(N_2, W_2)$ admit an integral solution to the type-$(0, 0)$ system iff
$(N_1, N_2, W_1, W_2) = (1, 1, 1, 1)$. -/
theorem symmetryEnhanced_coprime_iff (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂)
    (hcop₁ : Nat.Coprime N₁ W₁) (hcop₂ : Nat.Coprime N₂ W₂) :
    (∃ x₀ y₀ x'₀ y'₀ : ℤ,
        quadEqTau00 N₁ N₂ W₁ W₂ UpperHalfPlane.I x₀ y₀ ∧
        quadEqRho00 N₁ N₂ W₁ W₂ UpperHalfPlane.I x'₀ y'₀ ∧
        IsIntReal (z0Type00 N₁ N₂ W₁ W₂ UpperHalfPlane.I y₀) ∧
        IsIntReal (w0Type00 N₁ N₂ W₁ W₂ UpperHalfPlane.I x₀ y₀) ∧
        IsIntReal (z0PrimeType00 N₁ N₂ W₁ W₂ UpperHalfPlane.I y'₀) ∧
        IsIntReal (w0PrimeType00 N₁ N₂ W₁ W₂ UpperHalfPlane.I x'₀ y'₀)) ↔
      (N₁, N₂, W₁, W₂) = (1, 1, 1, 1) := by
  constructor
  · rintro ⟨x₀, y₀, x'₀, y'₀, hq₁, hq₂, hz, hw, hz', hw'⟩
    have h₁ := (quadEqTau00_I_int_iff N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ x₀ y₀).mp ⟨hq₁, hz, hw⟩
    have h₂ := (quadEqRho00_I_int_iff N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ x'₀ y'₀).mp ⟨hq₂, hz', hw'⟩
    have hsq : N₁ * N₁ * (N₂ * W₂) = W₁ * W₁ * (N₂ * W₂) := by
      calc N₁ * N₁ * (N₂ * W₂) = (N₁ * W₂) * (N₁ * N₂) := by ring
        _ = (N₂ * W₁) * (W₁ * W₂) := by rw [h₁.1, ← h₂.1]
        _ = W₁ * W₁ * (N₂ * W₂) := by ring
    have hNW_eq : N₁ * N₁ = W₁ * W₁ := Nat.eq_of_mul_eq_mul_right (mul_pos hN₂ hW₂) hsq
    have hN₁W₁ : N₁ = W₁ := by nlinarith
    subst hN₁W₁; have hN₁_one : N₁ = 1 := by simpa using hcop₁
    subst hN₁_one; have hN₂W₂ : W₂ = N₂ := by simpa using h₂.1
    subst hN₂W₂; have hW₂_one : W₂ = 1 := by simpa using hcop₂
    subst hW₂_one; rfl
  · intro h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hτ := (quadEqTau00_I_int_iff 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      1 0).mpr ⟨rfl, by simp⟩
    have hρ := (quadEqRho00_I_int_iff 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      1 0).mpr ⟨rfl, by simp⟩
    exact ⟨1, 0, 1, 0, hτ.1, hρ.1, hτ.2.1, hτ.2.2, hρ.2.1, hρ.2.2⟩

/-- Set of projective $\mathrm{PSL}(2, \mathbb{Z}) \times \mathrm{PSL}(2, \mathbb{Z})$ duality
pairs of type $(0, 0)$ fixing the trivial orbifold of $(\tau, \rho) = (i, i)$. -/
def symmetryEnhancedType00Dualities : Set (PSL(2, ℤ) × PSL(2, ℤ)) :=
  {p | ∃ g₁ g₂ : SL(2, ℤ), (g₁ : PSL(2, ℤ)) = p.1 ∧ (g₂ : PSL(2, ℤ)) = p.2 ∧
    orbifoldModuli 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      (UpperHalfPlane.I, UpperHalfPlane.I) =
      tDualityModuli 0 0 g₁ g₂ (UpperHalfPlane.I, UpperHalfPlane.I)}

/-- Unfolding identity for `symmetryEnhancedType00Dualities`. -/
theorem symmetryEnhancedType00Dualities_def : symmetryEnhancedType00Dualities =
    {p | ∃ g₁ g₂ : SL(2, ℤ), (g₁ : PSL(2, ℤ)) = p.1 ∧ (g₂ : PSL(2, ℤ)) = p.2 ∧
      orbifoldModuli 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
        (UpperHalfPlane.I, UpperHalfPlane.I) =
        tDualityModuli 0 0 g₁ g₂ (UpperHalfPlane.I, UpperHalfPlane.I)} := by rfl

/-- Set of all projective T-duality quadruples $(m, i, p_1, p_2) \in (\mathbb{Z}/2\mathbb{Z})^2
\times \mathrm{PSL}(2, \mathbb{Z})^2$ fixing the trivial orbifold of $(\tau, \rho) = (i, i)$. -/
def symmetryEnhancedAllDualities : Set (Fin 2 × Fin 2 × PSL(2, ℤ) × PSL(2, ℤ)) :=
  {q | ∃ g₁ g₂ : SL(2, ℤ), (g₁ : PSL(2, ℤ)) = q.2.2.1 ∧ (g₂ : PSL(2, ℤ)) = q.2.2.2 ∧
    orbifoldModuli 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      (UpperHalfPlane.I, UpperHalfPlane.I) =
      tDualityModuli q.1 q.2.1 g₁ g₂ (UpperHalfPlane.I, UpperHalfPlane.I)}

/-- Unfolding identity for `symmetryEnhancedAllDualities`. -/
theorem symmetryEnhancedAllDualities_def : symmetryEnhancedAllDualities =
    {q | ∃ g₁ g₂ : SL(2, ℤ), (g₁ : PSL(2, ℤ)) = q.2.2.1 ∧ (g₂ : PSL(2, ℤ)) = q.2.2.2 ∧
      orbifoldModuli 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
        (UpperHalfPlane.I, UpperHalfPlane.I) =
        tDualityModuli q.1 q.2.1 g₁ g₂ (UpperHalfPlane.I, UpperHalfPlane.I)} := by rfl

private theorem orbifoldModuli_one_eq_self (τρ : ℍ × ℍ) :
    orbifoldModuli 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one τρ = τρ := by
  ext <;> simp

/-- All four $(\mathbb{Z}/2\mathbb{Z})^2$ involutions fix $(i, i) \in \mathbb{H} \times
\mathbb{H}$. -/
theorem applyZ2Moduli_I_I (m i : Fin 2) :
    applyZ2Moduli m i (UpperHalfPlane.I, UpperHalfPlane.I) =
      (UpperHalfPlane.I, UpperHalfPlane.I) := by
  have hJ : UpperHalfPlane.J • UpperHalfPlane.I = UpperHalfPlane.I := by
    ext; simp [UpperHalfPlane.coe_J_smul]
  fin_cases m <;> fin_cases i <;> refine Prod.ext ?_ ?_ <;> simp [hJ]

private theorem psl_stabilizer_I_iff (p : PSL(2, ℤ)) :
    (∃ g : SL(2, ℤ), (g : PSL(2, ℤ)) = p ∧ g • UpperHalfPlane.I = UpperHalfPlane.I) ↔
      p = 1 ∨ p = (ModularGroup.S : PSL(2, ℤ)) := by
  refine ⟨fun ⟨g, hp, hg⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hp; rw [ModularGroup.stabilizer_I] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl (by simp)
    · exact Or.inr rfl
    · exact Or.inr (Matrix.ProjectiveSpecialLinearGroup.mk_neg ModularGroup.S)
  · rcases h with rfl | rfl
    · exact ⟨1, rfl, by simp⟩
    · exact ⟨ModularGroup.S, rfl, by rw [ModularGroup.stabilizer_I]; simp⟩

private theorem one_ne_psl_S : (1 : PSL(2, ℤ)) ≠ (ModularGroup.S : PSL(2, ℤ)) := by
  intro h
  have hmem := (QuotientGroup.eq_one_iff ModularGroup.S).mp h.symm
  have hentry := congr_arg (fun M : SL(2, ℤ) ↦ M 1 1)
    (Subgroup.mem_center_iff.mp hmem ModularGroup.T).symm
  simp [ModularGroup.coe_S, ModularGroup.coe_T] at hentry

@[simp] theorem mem_symmetryEnhancedType00Dualities_iff (p : PSL(2, ℤ) × PSL(2, ℤ)) :
    p ∈ symmetryEnhancedType00Dualities ↔
      (p.1 = 1 ∨ p.1 = (ModularGroup.S : PSL(2, ℤ))) ∧
        (p.2 = 1 ∨ p.2 = (ModularGroup.S : PSL(2, ℤ))) := by
  simp only [symmetryEnhancedType00Dualities_def, Set.mem_ofPred_eq, orbifoldModuli_one_eq_self,
    tDualityModuli_apply, applyZ2Moduli_zero_zero, ← psl_stabilizer_I_iff]
  exact ⟨fun ⟨g₁, g₂, hp₁, hp₂, heq⟩ ↦
      ⟨⟨g₁, hp₁, (Prod.mk.inj heq).1.symm⟩, ⟨g₂, hp₂, (Prod.mk.inj heq).2.symm⟩⟩,
    fun ⟨⟨g₁, hp₁, hg₁⟩, ⟨g₂, hp₂, hg₂⟩⟩ ↦ ⟨g₁, g₂, hp₁, hp₂, Prod.ext hg₁.symm hg₂.symm⟩⟩

@[simp] theorem mem_symmetryEnhancedAllDualities_iff (q : Fin 2 × Fin 2 × PSL(2, ℤ) × PSL(2, ℤ)) :
    q ∈ symmetryEnhancedAllDualities ↔
      (q.2.2.1 = 1 ∨ q.2.2.1 = (ModularGroup.S : PSL(2, ℤ))) ∧
        (q.2.2.2 = 1 ∨ q.2.2.2 = (ModularGroup.S : PSL(2, ℤ))) := by
  simp only [symmetryEnhancedAllDualities_def, Set.mem_ofPred_eq, orbifoldModuli_one_eq_self,
    tDualityModuli_apply, applyZ2Moduli_I_I, ← psl_stabilizer_I_iff]
  exact ⟨fun ⟨g₁, g₂, hp₁, hp₂, heq⟩ ↦
      ⟨⟨g₁, hp₁, (Prod.mk.inj heq).1.symm⟩, ⟨g₂, hp₂, (Prod.mk.inj heq).2.symm⟩⟩,
    fun ⟨⟨g₁, hp₁, hg₁⟩, ⟨g₂, hp₂, hg₂⟩⟩ ↦ ⟨g₁, g₂, hp₁, hp₂, Prod.ext hg₁.symm hg₂.symm⟩⟩

/-- Exactly $4$ projective duality transformations of type $(0, 0)$ leave $(\tau, \rho) = (i, i)$
invariant. -/
theorem ncard_symmetryEnhancedType00Dualities : symmetryEnhancedType00Dualities.ncard = 4 := by
  classical
  let s : Finset PSL(2, ℤ) := {1, (ModularGroup.S : PSL(2, ℤ))}
  have hs_card : s.card = 2 := Finset.card_pair one_ne_psl_S
  have hset : symmetryEnhancedType00Dualities =
      ((s ×ˢ s : Finset (PSL(2, ℤ) × PSL(2, ℤ))) : Set _) := by ext ⟨p₁, p₂⟩; simp [s]
  rw [hset, Set.ncard_coe_finset, Finset.card_product, hs_card]

/-- Across all four $(\mathbb{Z}/2\mathbb{Z})^2$ types $(m, i)$, exactly $16$ projective duality
transformations leave $(\tau, \rho) = (i, i)$ invariant. -/
theorem ncard_symmetryEnhancedAllDualities : symmetryEnhancedAllDualities.ncard = 16 := by
  classical
  let s : Finset PSL(2, ℤ) := {1, (ModularGroup.S : PSL(2, ℤ))}
  have hs_card : s.card = 2 := Finset.card_pair one_ne_psl_S
  let F : Finset (Fin 2 × Fin 2 × PSL(2, ℤ) × PSL(2, ℤ)) :=
    Finset.univ ×ˢ (Finset.univ ×ˢ (s ×ˢ s))
  have hset : symmetryEnhancedAllDualities = (F : Set _) := by ext ⟨m, i, p₁, p₂⟩; simp [F, s]
  rw [hset, Set.ncard_coe_finset]; simp [F, Finset.card_product, hs_card]

end Papers.arxiv_2412_01319

end
