module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahman Baza, Mohamed Rossafi, Mohammed
   Mouniane, "Hyperstability of some functional equations in modular spaces", arXiv:2410.09082,
   https://arxiv.org/abs/2410.09082. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09082.Preliminaries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Hyperstability of a General Linear Functional Equation in Modular Spaces

Formalization of Section 3 (`\label{th3}`, Corollary 2, and Remark 2) of Baza, Rossafi, and
Mouniane (`arXiv:2410.09082`), establishing hyperstability of the general linear functional
equation
$$\varphi(a x + b y) = A \varphi(x) + B \varphi(y) + C$$
in convex modular spaces satisfying the $\Delta_2$-condition, together with power-law control
corollaries and specializations to the Cauchy additive and Jensen functional equations.

## Main declarations

* `Papers.arxiv_2410_09082.generalLinearDefect`: the defect
  `φ (a • x + b • y) - (A : 𝕜') • φ x - (B : 𝕜') • φ y - C`.
* `Papers.arxiv_2410_09082.hyperstability_general_linear`: Theorem 2 of
  `arXiv:2410.09082`, proving all three conclusions (`φ (a • x + b • y) = (A : 𝕜') • φ x +
  (B : 𝕜') • φ y + C`, `((A + B : ℝ) : 𝕜') • φ 0 = (A : 𝕜') • φ x +
  (B : 𝕜') • φ ((-a * b⁻¹) • x)`, and `C = ((1 - A - B : ℝ) : 𝕜') • φ 0`) across all `x, y ∈ E`
  when `∃ w ∈ E, w ≠ 0`.
* `Papers.arxiv_2410_09082.hyperstability_general_linear_global`: global version without
  `∃ w ∈ E, w ≠ 0` when the exterior bound `α₀ ≤ ‖z‖` holds across all of `E` (`α₀ ≤ 0`).
* `Papers.arxiv_2410_09082.hyperstability_general_linear_rpow`: Corollary 2 of `arXiv:2410.09082`,
  covering power-product and power-sum controls `(i)`, `(ii)`, and `(iii)` across all `x, y ∈ E`.
* `Papers.arxiv_2410_09082.hyperstability_additive`,
  `Papers.arxiv_2410_09082.hyperstability_jensen`: Remark 2(i)–(ii) specializations to the
  Cauchy additive and Jensen equations across all `x, y ∈ E`.

## Source correspondence

* `Paper_HyperStability_of_some_Eq_Mod_Spa.tex`
  (`arXiv:2410.09082v1`):
  - Theorem 2 (`\label{th3}`, lines 287–376): `hyperstability_general_linear`,
    `hyperstability_general_linear_global`.
  - Corollary 2 (lines 377–400): `hyperstability_general_linear_rpow`.
  - Remark 2 (lines 401–414): `hyperstability_additive`, `hyperstability_jensen`.

## Formalization Notes

* In Theorem 2 (`\label{th3}`, lines 294–309), the source assumes the bound only on the exterior
  ball `M_α = {z ∈ E : ‖z‖ ≥ α}` (`α > 0`) without assuming `E ≠ {0}` (so `M_α` can be empty,
  leaving `φ(0)` undetermined at `0 ∈ E`). Assuming `∃ w ∈ E, w ≠ 0` supplies non-zero rays
  `k • w ∈ E` whose norms exceed `α₀` for large `k`, determining `φ(0)` and extending all three
  identities across all `x, y ∈ E` (`Counterexamples.lean`).
* In Corollary 2(i)–(ii) (lines 379 and 383), the source writes `p + q + r ≤ 0` and `p + q ≤ 0`;
  equality (`= 0`) leaves non-vanishing constant bounds (`Counterexamples.lean`), so strict
  inequalities `p + q + r < 0` and `p + q < 0` (plus `p + q < 0` when `r < 0` and `a = ±b`) are
  required. See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Finset Function Set
open NormedSpace
open scoped Topology

namespace Papers.arxiv_2410_09082

section GeneralLinearDefs

/-- Defect of the general linear functional equation
`φ (a • x + b • y) - (A : 𝕜') • φ x - (B : 𝕜') • φ y - C`. -/
def generalLinearDefect {𝕜 𝕜' X Y : Type*} [Ring 𝕜] [RCLike 𝕜'] [AddCommGroup X] [Module 𝕜 X]
    [AddCommGroup Y] [Module 𝕜' Y] (a b : 𝕜) (A B : ℝ) (C : Y) (φ : X → Y) (x y : X) : Y :=
  φ (a • x + b • y) - (A : 𝕜') • φ x - (B : 𝕜') • φ y - C

/-- Definitional unfolding of `generalLinearDefect`. -/
theorem generalLinearDefect_def {𝕜 𝕜' X Y : Type*} [Ring 𝕜] [RCLike 𝕜'] [AddCommGroup X]
    [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] (a b : 𝕜) (A B : ℝ) (C : Y) (φ : X → Y)
    (x y : X) :
    generalLinearDefect (𝕜' := 𝕜') a b A B C φ x y =
      φ (a • x + b • y) - (A : 𝕜') • φ x - (B : 𝕜') • φ y - C :=
  rfl

end GeneralLinearDefs

section GeneralLinearHyperstability

private def linApprox {𝕜 𝕜' X Y : Type*} [Field 𝕜] [RCLike 𝕜'] [AddCommGroup X] [Module 𝕜 X]
    [AddCommGroup Y] [Module 𝕜' Y] (a b : 𝕜) (A B : ℝ) (C : Y) (φ : X → Y) (n : ℕ) (z : X) : Y :=
  (A : 𝕜') • φ ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • z) +
    (B : 𝕜') • φ ((-b⁻¹ * (n : ℕ)) • z) + C

private lemma linApprox_sub_self {𝕜 𝕜' X Y : Type*} [Field 𝕜] [RCLike 𝕜'] [AddCommGroup X]
    [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] {a b : 𝕜} (ha : a ≠ 0) (hb : b ≠ 0) (A B : ℝ)
    (C : Y) (φ : X → Y) (n : ℕ) (z : X) :
    linApprox (𝕜' := 𝕜') a b A B C φ n z - φ z =
      -generalLinearDefect (𝕜' := 𝕜') a b A B C φ
        ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • z) ((-b⁻¹ * (n : ℕ)) • z) := by
  have harg : a • ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • z) + b • ((-b⁻¹ * (n : ℕ)) • z) = z := by
    rw [smul_smul, smul_smul, ← add_smul]
    have hc : a * (a⁻¹ * ((n + 1 : ℕ) : 𝕜)) + b * (-b⁻¹ * (n : ℕ)) = 1 := by
      calc
        a * (a⁻¹ * ((n + 1 : ℕ) : 𝕜)) + b * (-b⁻¹ * (n : ℕ))
          = (a * a⁻¹) * ((n + 1 : ℕ) : 𝕜) - (b * b⁻¹) * (n : ℕ) := by ring
        _ = 1 * ((n + 1 : ℕ) : 𝕜) - 1 * (n : ℕ) := by
          rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]
        _ = 1 := by
          push_cast
          ring
    rw [hc, one_smul]
  dsimp only [linApprox, generalLinearDefect]
  rw [harg]
  abel

private lemma linApprox_combination_identity {𝕜 𝕜' X Y : Type*} [Field 𝕜] [RCLike 𝕜']
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] (a b : 𝕜) (A B : ℝ) (C : Y)
    (φ : X → Y) (n : ℕ) (x y : X) :
    (A : 𝕜') • linApprox (𝕜' := 𝕜') a b A B C φ n x +
      (B : 𝕜') • linApprox (𝕜' := 𝕜') a b A B C φ n y + C -
      linApprox (𝕜' := 𝕜') a b A B C φ n (a • x + b • y) =
    -((A : 𝕜') • generalLinearDefect (𝕜' := 𝕜') a b A B C φ
        ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x) ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • y) +
      (B : 𝕜') • generalLinearDefect (𝕜' := 𝕜') a b A B C φ
        ((-b⁻¹ * (n : ℕ)) • x) ((-b⁻¹ * (n : ℕ)) • y)) := by
  have h1 : (a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • (a • x + b • y) =
      a • ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x) + b • ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • y) := by
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> ring
  have h2 : (-b⁻¹ * (n : ℕ)) • (a • x + b • y) =
      a • ((-b⁻¹ * (n : ℕ)) • x) + b • ((-b⁻¹ * (n : ℕ)) • y) := by
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> ring
  dsimp only [linApprox, generalLinearDefect]
  rw [h1, h2]
  simp only [smul_add, smul_sub, smul_smul]
  have hAB : (A : 𝕜') * (B : 𝕜') = (B : 𝕜') * (A : 𝕜') := mul_comm _ _
  rw [hAB]
  abel

private lemma four_part_convex_bound {𝕜' Y : Type*} [RCLike 𝕜'] [AddCommGroup Y] [Module 𝕜' Y]
    {ρ : Y → ℝ} (hρ : IsConvexModular 𝕜' ρ) (D₁ D₂ D₃ D₄ : Y) :
    ρ (((1 / 4 : ℝ) : 𝕜') • (D₁ + D₂ + D₃ + D₄)) ≤
      (1 / 4) * ρ D₁ + (1 / 4) * ρ D₂ + (1 / 4) * ρ D₃ + (1 / 4) * ρ D₄ := by
  have hsplit : ((1 / 4 : ℝ) : 𝕜') • (D₁ + D₂ + D₃ + D₄) =
      ((1 / 2 : ℝ) : 𝕜') • (((1 / 2 : ℝ) : 𝕜') • D₁ + ((1 / 2 : ℝ) : 𝕜') • D₂) +
      ((1 / 2 : ℝ) : 𝕜') • (((1 / 2 : ℝ) : 𝕜') • D₃ + ((1 / 2 : ℝ) : 𝕜') • D₄) := by
    have hc : ((1 / 2 : ℝ) : 𝕜') * ((1 / 2 : ℝ) : 𝕜') = ((1 / 4 : ℝ) : 𝕜') := by
      rw [← RCLike.ofReal_mul]
      norm_num
    simp only [smul_add, smul_smul, hc]
    abel
  rw [hsplit]
  have c1 := hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
    (((1 / 2 : ℝ) : 𝕜') • D₁ + ((1 / 2 : ℝ) : 𝕜') • D₂)
    (((1 / 2 : ℝ) : 𝕜') • D₃ + ((1 / 2 : ℝ) : 𝕜') • D₄)
  have c2 := hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) D₁ D₂
  have c3 := hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) D₃ D₄
  linarith

private lemma generalLinear_pointwise_step {𝕜 𝕜' X Y : Type*} [Field 𝕜] [RCLike 𝕜']
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] {E : Set X}
    (hE : IsSymmetricLinearClosed 𝕜 E) {ρ : Y → ℝ} (hρ : IsConvexModular 𝕜' ρ) {τ : ℝ}
    (hΔ : HasDeltaCondition 𝕜' ρ 2 τ) {a b : 𝕜} (ha : a ≠ 0) (hb : b ≠ 0) {A B : ℝ}
    (hA : |A| ≤ 1) (hB : |B| ≤ 1) (C : Y) {α : X → X → ℝ} {φ : X → Y}
    {x y : X} (hx : x ∈ E) (hy : y ∈ E)
    (hS_xy : Tendsto (fun n : ℕ ↦
      ρ (linApprox (𝕜' := 𝕜') a b A B C φ n (a • x + b • y) - φ (a • x + b • y)))
      atTop (nhds 0))
    (hS_x : Tendsto (fun n : ℕ ↦ ρ (linApprox (𝕜' := 𝕜') a b A B C φ n x - φ x))
      atTop (nhds 0))
    (hS_y : Tendsto (fun n : ℕ ↦ ρ (linApprox (𝕜' := 𝕜') a b A B C φ n y - φ y))
      atTop (nhds 0))
    (hα_a : Tendsto (fun n : ℕ ↦
      α ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x) ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • y)) atTop (nhds 0))
    (hα_b : Tendsto (fun n : ℕ ↦
      α ((-b⁻¹ * (n : ℕ)) • x) ((-b⁻¹ * (n : ℕ)) • y)) atTop (nhds 0))
    (hev_bound : ∀ᶠ n : ℕ in atTop,
      ρ (generalLinearDefect (𝕜' := 𝕜') a b A B C φ
          ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x) ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • y)) ≤
        α ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x) ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • y) ∧
      ρ (generalLinearDefect (𝕜' := 𝕜') a b A B C φ
          ((-b⁻¹ * (n : ℕ)) • x) ((-b⁻¹ * (n : ℕ)) • y)) ≤
        α ((-b⁻¹ * (n : ℕ)) • x) ((-b⁻¹ * (n : ℕ)) • y)) :
    φ (a • x + b • y) = (A : 𝕜') • φ x + (B : 𝕜') • φ y + C := by
  have _ := ha
  have _ := hb
  have _ := hE.smul_mem a hx
  have _ := hE.smul_mem b hy
  set D : Y := generalLinearDefect (𝕜' := 𝕜') a b A B C φ x y
  have h_upper : Tendsto (fun n : ℕ ↦
      (1 / 4) * ρ (φ (a • x + b • y) - linApprox (𝕜' := 𝕜') a b A B C φ n (a • x + b • y)) +
      (1 / 4) * ρ (linApprox (𝕜' := 𝕜') a b A B C φ n x - φ x) +
      (1 / 4) * ρ (linApprox (𝕜' := 𝕜') a b A B C φ n y - φ y) +
      (τ / 8) * α ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x) ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • y) +
      (τ / 8) * α ((-b⁻¹ * (n : ℕ)) • x) ((-b⁻¹ * (n : ℕ)) • y)) atTop (nhds 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦
        (1 / 4) * ρ (φ (a • x + b • y) - linApprox (𝕜' := 𝕜') a b A B C φ n (a • x + b • y)))
        atTop (nhds 0) := by
      simp_rw [hρ.sub_rev (φ (a • x + b • y)) _]
      simpa only [mul_zero] using hS_xy.const_mul (1 / 4 : ℝ)
    have ht2 : Tendsto (fun n : ℕ ↦
        (1 / 4) * ρ (linApprox (𝕜' := 𝕜') a b A B C φ n x - φ x)) atTop (nhds 0) := by
      simpa only [mul_zero] using hS_x.const_mul (1 / 4 : ℝ)
    have ht3 : Tendsto (fun n : ℕ ↦
        (1 / 4) * ρ (linApprox (𝕜' := 𝕜') a b A B C φ n y - φ y)) atTop (nhds 0) := by
      simpa only [mul_zero] using hS_y.const_mul (1 / 4 : ℝ)
    have ht4 : Tendsto (fun n : ℕ ↦
        (τ / 8) * α ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x) ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • y))
        atTop (nhds 0) := by
      simpa only [mul_zero] using hα_a.const_mul (τ / 8 : ℝ)
    have ht5 : Tendsto (fun n : ℕ ↦
        (τ / 8) * α ((-b⁻¹ * (n : ℕ)) • x) ((-b⁻¹ * (n : ℕ)) • y)) atTop (nhds 0) := by
      simpa only [mul_zero] using hα_b.const_mul (τ / 8 : ℝ)
    simpa only [add_zero] using (((ht1.add ht2).add ht3).add ht4).add ht5
  have h_four : Tendsto (fun _ : ℕ ↦ ρ (((1 / 4 : ℝ) : 𝕜') • D)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
      (Eventually.of_forall fun _ ↦ hρ.nonneg _) ?_
    filter_upwards [hev_bound] with n ⟨hE₁_le, hE₂_le⟩
    set S_xy := linApprox (𝕜' := 𝕜') a b A B C φ n (a • x + b • y)
    set S_x := linApprox (𝕜' := 𝕜') a b A B C φ n x
    set S_y := linApprox (𝕜' := 𝕜') a b A B C φ n y
    set Rem := (A : 𝕜') • S_x + (B : 𝕜') • S_y + C - S_xy
    have hid : D = (φ (a • x + b • y) - S_xy) + (A : 𝕜') • (S_x - φ x) +
        (B : 𝕜') • (S_y - φ y) + (-Rem) := by
      dsimp only [D, Rem, generalLinearDefect]
      clear_value S_xy S_x S_y
      rw [smul_sub, smul_sub]
      abel_nf
    have h_conv := four_part_convex_bound hρ (φ (a • x + b • y) - S_xy)
      ((A : 𝕜') • (S_x - φ x)) ((B : 𝕜') • (S_y - φ y)) (-Rem)
    rw [← hid, hρ.neg] at h_conv
    have hA_le : ρ ((A : 𝕜') • (S_x - φ x)) ≤ ρ (S_x - φ x) :=
      hρ.toIsModular.smul_le_of_norm_le_one (by rw [RCLike.norm_ofReal]; exact hA) _
    have hB_le : ρ ((B : 𝕜') • (S_y - φ y)) ≤ ρ (S_y - φ y) :=
      hρ.toIsModular.smul_le_of_norm_le_one (by rw [RCLike.norm_ofReal]; exact hB) _
    set E₁ := generalLinearDefect (𝕜' := 𝕜') a b A B C φ
      ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x) ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • y)
    set E₂ := generalLinearDefect (𝕜' := 𝕜') a b A B C φ
      ((-b⁻¹ * (n : ℕ)) • x) ((-b⁻¹ * (n : ℕ)) • y)
    have hRem_eq : Rem = -((A : 𝕜') • E₁ + (B : 𝕜') • E₂) :=
      linApprox_combination_identity a b A B C φ n x y
    have hRem_le : ρ Rem ≤ (τ / 2) * ρ E₁ + (τ / 2) * ρ E₂ := by
      rw [hRem_eq, hρ.neg]
      have h2split : (A : 𝕜') • E₁ + (B : 𝕜') • E₂ =
          ((2 : ℝ) : 𝕜') • (((1 / 2 : ℝ) : 𝕜') • ((A : 𝕜') • E₁) +
            ((1 / 2 : ℝ) : 𝕜') • ((B : 𝕜') • E₂)) := by
        rw [smul_add, smul_smul, smul_smul, ← RCLike.ofReal_mul]
        norm_num
      rw [h2split]
      have hΔ_le := hΔ.le (hρ.memModularSpace
        (((1 / 2 : ℝ) : 𝕜') • ((A : 𝕜') • E₁) + ((1 / 2 : ℝ) : 𝕜') • ((B : 𝕜') • E₂)))
      have h_half := hρ.convex_comb_le (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
        (by norm_num) ((A : 𝕜') • E₁) ((B : 𝕜') • E₂)
      have hAE₁ : ρ ((A : 𝕜') • E₁) ≤ ρ E₁ :=
        hρ.toIsModular.smul_le_of_norm_le_one (by rw [RCLike.norm_ofReal]; exact hA) _
      have hBE₂ : ρ ((B : 𝕜') • E₂) ≤ ρ E₂ :=
        hρ.toIsModular.smul_le_of_norm_le_one (by rw [RCLike.norm_ofReal]; exact hB) _
      have hτ_pos := hΔ.tau_pos
      nlinarith
    have hτ_pos := hΔ.tau_pos
    nlinarith
  have h0 : ρ (((1 / 4 : ℝ) : 𝕜') • D) = 0 :=
    tendsto_nhds_unique
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ρ (((1 / 4 : ℝ) : 𝕜') • D)) atTop (nhds _))
      h_four
  have hscaled0 : ((1 / 4 : ℝ) : 𝕜') • D = 0 := (hρ.eq_zero_iff _).mp h0
  have h4 : ((4 : ℝ) : 𝕜') • (((1 / 4 : ℝ) : 𝕜') • D) = 0 := by rw [hscaled0, smul_zero]
  rw [smul_smul, ← RCLike.ofReal_mul] at h4
  norm_num at h4
  dsimp only [D, generalLinearDefect] at h4
  rw [sub_eq_zero, sub_eq_iff_eq_add, sub_eq_iff_eq_add] at h4
  rw [h4]
  abel

private lemma eventually_norm_ge_of_ne_zero {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {c : 𝕜} (hc : c ≠ 0) {z : X} (hz : z ≠ 0) (α₀ : ℝ) :
    (∀ᶠ n : ℕ in atTop, α₀ ≤ ‖(c * ((n + 1 : ℕ) : 𝕜)) • z‖) ∧
    (∀ᶠ n : ℕ in atTop, α₀ ≤ ‖(c * (n : ℕ)) • z‖) := by
  have hcz : 0 < ‖c‖ * ‖z‖ := mul_pos (norm_pos_iff.mpr hc) (norm_pos_iff.mpr hz)
  constructor
  · have htend : Tendsto (fun n : ℕ ↦ (‖c‖ * ‖z‖) * ((n + 1 : ℕ) : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      exact h1.const_mul_atTop hcz
    filter_upwards [htend.eventually_ge_atTop α₀] with n hn
    rw [norm_smul, norm_mul, RCLike.norm_natCast]
    calc
      α₀ ≤ (‖c‖ * ‖z‖) * ((n + 1 : ℕ) : ℝ) := hn
      _ = ‖c‖ * ((n + 1 : ℕ) : ℝ) * ‖z‖ := by ring
  · have htend : Tendsto (fun n : ℕ ↦ (‖c‖ * ‖z‖) * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hcz
    filter_upwards [htend.eventually_ge_atTop α₀] with n hn
    rw [norm_smul, norm_mul, RCLike.norm_natCast]
    calc
      α₀ ≤ (‖c‖ * ‖z‖) * (n : ℝ) := hn
      _ = ‖c‖ * (n : ℝ) * ‖z‖ := by ring

private lemma generalLinear_zero_identities {𝕜 𝕜' X Y : Type*} [RCLike 𝕜] [RCLike 𝕜']
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] {E : Set X}
    (hE : IsSymmetricLinearClosed 𝕜 E) (hE_ne : ∃ w ∈ E, w ≠ 0) {ρ : Y → ℝ}
    (hρ : IsConvexModular 𝕜' ρ) {τ : ℝ} (hΔ : HasDeltaCondition 𝕜' ρ 2 τ) {a b : 𝕜}
    (ha : a ≠ 0) (hb : b ≠ 0) {A B : ℝ} (hA : |A| ≤ 1) (hB : |B| ≤ 1) (C : Y) {α₀ : ℝ}
    {α : X → X → ℝ}
    (hα₂ : ∀ x ∈ E, x ≠ 0 → ∀ y ∈ E, y ≠ 0 →
      Tendsto (fun n : ℕ ↦ α ((n : 𝕜) • x) ((n : 𝕜) • y)) atTop (nhds 0))
    {φ : X → Y}
    (hφ : ∀ x ∈ E, α₀ ≤ ‖x‖ → ∀ y ∈ E, α₀ ≤ ‖y‖ →
      ρ (generalLinearDefect (𝕜' := 𝕜') a b A B C φ x y) ≤ α x y)
    (hS_tendsto : ∀ z ∈ E, z ≠ 0 →
      Tendsto (fun n : ℕ ↦ ρ (linApprox (𝕜' := 𝕜') a b A B C φ n z - φ z)) atTop (nhds 0)) :
    (∀ x ∈ E, ((A + B : ℝ) : 𝕜') • φ 0 = (A : 𝕜') • φ x + (B : 𝕜') • φ ((-a * b⁻¹) • x)) ∧
    C = ((1 - A - B : ℝ) : 𝕜') • φ 0 := by
  have hsym_nz : ∀ x ∈ E, x ≠ 0 →
      ((A + B : ℝ) : 𝕜') • φ 0 = (A : 𝕜') • φ x + (B : 𝕜') • φ ((-a * b⁻¹) • x) := by
    intro x hx hx0
    have hy_mem : (-a * b⁻¹) • x ∈ E := hE.smul_mem (-a * b⁻¹) hx
    have hy0 : (-a * b⁻¹) • x ≠ 0 :=
      smul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) (inv_ne_zero hb)) hx0
    set D₀ : Y := ((A + B : ℝ) : 𝕜') • φ 0 - (A : 𝕜') • φ x - (B : 𝕜') • φ ((-a * b⁻¹) • x)
    have hα_u : Tendsto (fun n : ℕ ↦
        α ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x) ((-b⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x)) atTop (nhds 0) := by
      have hbase := (tendsto_add_atTop_iff_nat 1).mpr
        (hα₂ (a⁻¹ • x) (hE.smul_mem a⁻¹ hx) (smul_ne_zero (inv_ne_zero ha) hx0)
          ((-b⁻¹) • x) (hE.smul_mem (-b⁻¹) hx)
          (smul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hb)) hx0))
      have heq : (fun n : ℕ ↦
          α ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x) ((-b⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x)) =
          (fun n : ℕ ↦ α (((n + 1 : ℕ) : 𝕜) • (a⁻¹ • x)) (((n + 1 : ℕ) : 𝕜) • ((-b⁻¹) • x))) := by
        ext n
        rw [smul_smul, smul_smul, mul_comm a⁻¹, mul_comm (-b⁻¹)]
      rw [heq]
      exact hbase
    have hα_v : Tendsto (fun n : ℕ ↦
        α ((-b⁻¹ * (n : ℕ)) • x) ((a * b⁻¹ ^ 2 * (n : ℕ)) • x)) atTop (nhds 0) := by
      have hc2 : a * b⁻¹ ^ 2 ≠ 0 := mul_ne_zero ha (pow_ne_zero 2 (inv_ne_zero hb))
      have hbase := hα₂ ((-b⁻¹) • x) (hE.smul_mem (-b⁻¹) hx)
        (smul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hb)) hx0)
        ((a * b⁻¹ ^ 2) • x) (hE.smul_mem (a * b⁻¹ ^ 2) hx) (smul_ne_zero hc2 hx0)
      have heq : (fun n : ℕ ↦ α ((-b⁻¹ * (n : ℕ)) • x) ((a * b⁻¹ ^ 2 * (n : ℕ)) • x)) =
          (fun n : ℕ ↦ α ((n : 𝕜) • ((-b⁻¹) • x)) ((n : 𝕜) • ((a * b⁻¹ ^ 2) • x))) := by
        ext n
        rw [smul_smul, smul_smul, mul_comm (-b⁻¹), mul_comm (a * b⁻¹ ^ 2)]
      rw [heq]
      exact hbase
    have h_upper : Tendsto (fun n : ℕ ↦
        (1 / 4) * ρ (linApprox (𝕜' := 𝕜') a b A B C φ n x - φ x) +
        (1 / 4) * ρ (linApprox (𝕜' := 𝕜') a b A B C φ n ((-a * b⁻¹) • x) - φ ((-a * b⁻¹) • x)) +
        (τ / 8) * α ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x) ((-b⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x) +
        (τ / 8) * α ((-b⁻¹ * (n : ℕ)) • x) ((a * b⁻¹ ^ 2 * (n : ℕ)) • x)) atTop (nhds 0) := by
      have ht1 : Tendsto (fun n : ℕ ↦ (1 / 4) * ρ (linApprox (𝕜' := 𝕜') a b A B C φ n x - φ x))
          atTop (nhds 0) := by
        simpa only [mul_zero] using (hS_tendsto x hx hx0).const_mul (1 / 4 : ℝ)
      have ht2 : Tendsto (fun n : ℕ ↦
          (1 / 4) * ρ (linApprox (𝕜' := 𝕜') a b A B C φ n ((-a * b⁻¹) • x) - φ ((-a * b⁻¹) • x)))
          atTop (nhds 0) := by
        simpa only [mul_zero] using (hS_tendsto ((-a * b⁻¹) • x) hy_mem hy0).const_mul (1 / 4 : ℝ)
      have ht3 : Tendsto (fun n : ℕ ↦
          (τ / 8) * α ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x) ((-b⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x))
          atTop (nhds 0) := by
        simpa only [mul_zero] using hα_u.const_mul (τ / 8 : ℝ)
      have ht4 : Tendsto (fun n : ℕ ↦
          (τ / 8) * α ((-b⁻¹ * (n : ℕ)) • x) ((a * b⁻¹ ^ 2 * (n : ℕ)) • x)) atTop (nhds 0) := by
        simpa only [mul_zero] using hα_v.const_mul (τ / 8 : ℝ)
      simpa only [add_zero] using ((ht1.add ht2).add ht3).add ht4
    have hev_u1 := (eventually_norm_ge_of_ne_zero (inv_ne_zero ha) hx0 α₀).1
    have hev_u2 := (eventually_norm_ge_of_ne_zero (neg_ne_zero.mpr (inv_ne_zero hb)) hx0 α₀).1
    have hev_v1 := (eventually_norm_ge_of_ne_zero (neg_ne_zero.mpr (inv_ne_zero hb)) hx0 α₀).2
    have hev_v2 := (eventually_norm_ge_of_ne_zero
      (mul_ne_zero ha (pow_ne_zero 2 (inv_ne_zero hb))) hx0 α₀).2
    have h_four : Tendsto (fun _ : ℕ ↦ ρ (((1 / 4 : ℝ) : 𝕜') • D₀)) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
        (Eventually.of_forall fun _ ↦ hρ.nonneg _) ?_
      filter_upwards [hev_u1, hev_u2, hev_v1, hev_v2] with n hu1 hu2 hv1 hv2
      set u₁ : X := (a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x
      set u₂ : X := (-b⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x
      set v₁ : X := (-b⁻¹ * (n : ℕ)) • x
      set v₂ : X := (a * b⁻¹ ^ 2 * (n : ℕ)) • x
      set E₁ : Y := generalLinearDefect (𝕜' := 𝕜') a b A B C φ u₁ u₂
      set E₂ : Y := generalLinearDefect (𝕜' := 𝕜') a b A B C φ v₁ v₂
      have hu2_eq : (a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • ((-a * b⁻¹) • x) = u₂ := by
        dsimp only [u₂]
        rw [smul_smul]
        congr 1
        calc
          a⁻¹ * ((n + 1 : ℕ) : 𝕜) * (-a * b⁻¹) = -(a * a⁻¹) * b⁻¹ * ((n + 1 : ℕ) : 𝕜) := by
            ring
          _ = -1 * b⁻¹ * ((n + 1 : ℕ) : 𝕜) := by rw [mul_inv_cancel₀ ha]
          _ = -b⁻¹ * ((n + 1 : ℕ) : 𝕜) := by ring
      have hv2_eq : (-b⁻¹ * (n : ℕ)) • ((-a * b⁻¹) • x) = v₂ := by
        dsimp only [v₂]
        rw [smul_smul]
        congr 1
        ring
      have harg_u : a • u₁ + b • u₂ = 0 := by
        dsimp only [u₁, u₂]
        rw [smul_smul, smul_smul, ← add_smul]
        have hc : a * (a⁻¹ * ((n + 1 : ℕ) : 𝕜)) + b * (-b⁻¹ * ((n + 1 : ℕ) : 𝕜)) = 0 := by
          calc
            a * (a⁻¹ * ((n + 1 : ℕ) : 𝕜)) + b * (-b⁻¹ * ((n + 1 : ℕ) : 𝕜))
              = (a * a⁻¹) * ((n + 1 : ℕ) : 𝕜) - (b * b⁻¹) * ((n + 1 : ℕ) : 𝕜) := by ring
            _ = 1 * ((n + 1 : ℕ) : 𝕜) - 1 * ((n + 1 : ℕ) : 𝕜) := by
              rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]
            _ = 0 := by ring
        rw [hc, zero_smul]
      have harg_v : a • v₁ + b • v₂ = 0 := by
        dsimp only [v₁, v₂]
        rw [smul_smul, smul_smul, ← add_smul]
        have hc : a * (-b⁻¹ * (n : ℕ)) + b * (a * b⁻¹ ^ 2 * (n : ℕ)) = 0 := by
          calc
            a * (-b⁻¹ * (n : ℕ)) + b * (a * b⁻¹ ^ 2 * (n : ℕ))
              = -a * b⁻¹ * (n : ℕ) + a * (b * b⁻¹) * b⁻¹ * (n : ℕ) := by ring
            _ = -a * b⁻¹ * (n : ℕ) + a * 1 * b⁻¹ * (n : ℕ) := by rw [mul_inv_cancel₀ hb]
            _ = 0 := by ring
        rw [hc, zero_smul]
      have hid : D₀ = (A : 𝕜') • (linApprox (𝕜' := 𝕜') a b A B C φ n x - φ x) +
          (B : 𝕜') • (linApprox (𝕜' := 𝕜') a b A B C φ n ((-a * b⁻¹) • x) -
            φ ((-a * b⁻¹) • x)) +
          ((A : 𝕜') • E₁ + (B : 𝕜') • E₂) + 0 := by
        dsimp only [D₀, E₁, E₂, generalLinearDefect, linApprox]
        rw [hu2_eq, hv2_eq, harg_u, harg_v, RCLike.ofReal_add, add_smul]
        simp only [smul_add, smul_sub, smul_smul]
        have hAB : (A : 𝕜') * (B : 𝕜') = (B : 𝕜') * (A : 𝕜') := mul_comm _ _
        rw [hAB]
        abel
      have h_conv := four_part_convex_bound hρ
        ((A : 𝕜') • (linApprox (𝕜' := 𝕜') a b A B C φ n x - φ x))
        ((B : 𝕜') • (linApprox (𝕜' := 𝕜') a b A B C φ n ((-a * b⁻¹) • x) -
          φ ((-a * b⁻¹) • x)))
        ((A : 𝕜') • E₁ + (B : 𝕜') • E₂) 0
      rw [← hid, hρ.map_zero, mul_zero, add_zero] at h_conv
      have hA_le : ρ ((A : 𝕜') • (linApprox (𝕜' := 𝕜') a b A B C φ n x - φ x)) ≤
          ρ (linApprox (𝕜' := 𝕜') a b A B C φ n x - φ x) :=
        hρ.toIsModular.smul_le_of_norm_le_one (by rw [RCLike.norm_ofReal]; exact hA) _
      have hB_le : ρ ((B : 𝕜') • (linApprox (𝕜' := 𝕜') a b A B C φ n ((-a * b⁻¹) • x) -
          φ ((-a * b⁻¹) • x))) ≤
          ρ (linApprox (𝕜' := 𝕜') a b A B C φ n ((-a * b⁻¹) • x) - φ ((-a * b⁻¹) • x)) :=
        hρ.toIsModular.smul_le_of_norm_le_one (by rw [RCLike.norm_ofReal]; exact hB) _
      have hRem_le : ρ ((A : 𝕜') • E₁ + (B : 𝕜') • E₂) ≤ (τ / 2) * ρ E₁ + (τ / 2) * ρ E₂ := by
        have h2split : (A : 𝕜') • E₁ + (B : 𝕜') • E₂ =
            ((2 : ℝ) : 𝕜') • (((1 / 2 : ℝ) : 𝕜') • ((A : 𝕜') • E₁) +
              ((1 / 2 : ℝ) : 𝕜') • ((B : 𝕜') • E₂)) := by
          rw [smul_add, smul_smul, smul_smul, ← RCLike.ofReal_mul]
          norm_num
        rw [h2split]
        have hΔ_le := hΔ.le (hρ.memModularSpace
          (((1 / 2 : ℝ) : 𝕜') • ((A : 𝕜') • E₁) + ((1 / 2 : ℝ) : 𝕜') • ((B : 𝕜') • E₂)))
        have h_half := hρ.convex_comb_le (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
          (by norm_num) ((A : 𝕜') • E₁) ((B : 𝕜') • E₂)
        have hAE₁ : ρ ((A : 𝕜') • E₁) ≤ ρ E₁ :=
          hρ.toIsModular.smul_le_of_norm_le_one (by rw [RCLike.norm_ofReal]; exact hA) _
        have hBE₂ : ρ ((B : 𝕜') • E₂) ≤ ρ E₂ :=
          hρ.toIsModular.smul_le_of_norm_le_one (by rw [RCLike.norm_ofReal]; exact hB) _
        have hτ_pos := hΔ.tau_pos
        nlinarith
      have hE₁_le : ρ E₁ ≤ α u₁ u₂ := hφ u₁ (hE.smul_mem _ hx) hu1 u₂ (hE.smul_mem _ hx) hu2
      have hE₂_le : ρ E₂ ≤ α v₁ v₂ := hφ v₁ (hE.smul_mem _ hx) hv1 v₂ (hE.smul_mem _ hx) hv2
      have hτ_pos := hΔ.tau_pos
      nlinarith
    have h0 : ρ (((1 / 4 : ℝ) : 𝕜') • D₀) = 0 :=
      tendsto_nhds_unique
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ρ (((1 / 4 : ℝ) : 𝕜') • D₀)) atTop (nhds _))
        h_four
    have hscaled0 : ((1 / 4 : ℝ) : 𝕜') • D₀ = 0 := (hρ.eq_zero_iff _).mp h0
    have h4 : ((4 : ℝ) : 𝕜') • (((1 / 4 : ℝ) : 𝕜') • D₀) = 0 := by rw [hscaled0, smul_zero]
    rw [smul_smul, ← RCLike.ofReal_mul] at h4
    norm_num at h4
    dsimp only [D₀] at h4
    rw [sub_eq_zero, sub_eq_iff_eq_add] at h4
    rw [h4]
    abel
  have hC : C = ((1 - A - B : ℝ) : 𝕜') • φ 0 := by
    obtain ⟨w, hw, hw0⟩ := hE_ne
    have hbw : b • w ∈ E := hE.smul_mem b hw
    have hbw0 : b • w ≠ 0 := smul_ne_zero hb hw0
    have haw : (-a) • w ∈ E := hE.smul_mem (-a) hw
    have haw0 : (-a) • w ≠ 0 := smul_ne_zero (neg_ne_zero.mpr ha) hw0
    have hconst : Tendsto (fun _ : ℕ ↦ ρ (((1 - A - B : ℝ) : 𝕜') • φ 0 - C)) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (hα₂ (b • w) hbw hbw0 ((-a) • w) haw haw0)
        (Eventually.of_forall fun _ ↦ hρ.nonneg _) ?_
      have hev1 := (eventually_norm_ge_of_ne_zero (one_ne_zero : (1 : 𝕜) ≠ 0) hbw0 α₀).2
      have hev2 := (eventually_norm_ge_of_ne_zero (one_ne_zero : (1 : 𝕜) ≠ 0) haw0 α₀).2
      simp only [one_mul] at hev1 hev2
      filter_upwards [eventually_ge_atTop 1, hev1, hev2] with n hn hnb hna
      have hnbw : (n : 𝕜) • (b • w) ∈ E := hE.smul_mem (n : 𝕜) hbw
      have hnbw0 : (n : 𝕜) • (b • w) ≠ 0 :=
        smul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hbw0
      have hsym_n := hsym_nz ((n : 𝕜) • (b • w)) hnbw hnbw0
      have harg_n : (-a * b⁻¹) • ((n : 𝕜) • (b • w)) = (n : 𝕜) • ((-a) • w) := by
        rw [smul_smul, smul_smul, smul_smul]
        congr 1
        calc
          -a * b⁻¹ * (n : 𝕜) * b = (n : 𝕜) * (-a) * (b * b⁻¹) := by ring
          _ = (n : 𝕜) * (-a) * 1 := by rw [mul_inv_cancel₀ hb]
          _ = (n : 𝕜) * (-a) := by ring
      have harg0 : a • ((n : 𝕜) • (b • w)) + b • ((n : 𝕜) • ((-a) • w)) = 0 := by
        rw [smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
        have hc : a * (n : 𝕜) * b + b * (n : 𝕜) * (-a) = 0 := by ring
        rw [hc, zero_smul]
      have hdef_eq : generalLinearDefect (𝕜' := 𝕜') a b A B C φ
          ((n : 𝕜) • (b • w)) ((n : 𝕜) • ((-a) • w)) = ((1 - A - B : ℝ) : 𝕜') • φ 0 - C := by
        dsimp only [generalLinearDefect]
        rw [harg0, ← harg_n, sub_sub (φ 0), ← hsym_n, RCLike.ofReal_add, add_smul,
          RCLike.ofReal_sub, RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, sub_smul, one_smul]
        abel
      rw [← hdef_eq]
      exact hφ _ hnbw hnb _ (hE.smul_mem (n : 𝕜) haw) hna
    have hρ0 : ρ (((1 - A - B : ℝ) : 𝕜') • φ 0 - C) = 0 :=
      tendsto_nhds_unique
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ρ (((1 - A - B : ℝ) : 𝕜') • φ 0 - C)) atTop
          (nhds _))
        hconst
    exact (sub_eq_zero.mp ((hρ.eq_zero_iff _).mp hρ0)).symm
  refine ⟨fun x hx ↦ ?_, hC⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [RCLike.ofReal_add, add_smul]
  · exact hsym_nz x hx hx0

private lemma generalLinear_extend_to_all {𝕜 𝕜' X Y : Type*} [RCLike 𝕜] [RCLike 𝕜']
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] {E : Set X}
    (hE : IsSymmetricLinearClosed 𝕜 E) (hE_ne : ∃ w ∈ E, w ≠ 0) {a b : 𝕜} (ha : a ≠ 0)
    (hb : b ≠ 0) {A B : ℝ} {C : Y} {φ : X → Y}
    (hgen : ∀ x ∈ E, x ≠ 0 → ∀ y ∈ E, y ≠ 0 → a • x + b • y ≠ 0 →
      φ (a • x + b • y) = (A : 𝕜') • φ x + (B : 𝕜') • φ y + C)
    (h0_sym : ∀ x ∈ E, ((A + B : ℝ) : 𝕜') • φ 0 = (A : 𝕜') • φ x + (B : 𝕜') • φ ((-a * b⁻¹) • x))
    (hC : C = ((1 - A - B : ℝ) : 𝕜') • φ 0) :
    ∀ x ∈ E, ∀ y ∈ E, φ (a • x + b • y) = (A : 𝕜') • φ x + (B : 𝕜') • φ y + C := by
  let g : X → Y := fun z ↦ φ z - φ 0
  have hg0 : g 0 = 0 := sub_self _
  have hiff : ∀ u v : X,
      φ (a • u + b • v) = (A : 𝕜') • φ u + (B : 𝕜') • φ v + C ↔
      g (a • u + b • v) = (A : 𝕜') • g u + (B : 𝕜') • g v := by
    intro u v
    dsimp only [g]
    rw [hC, RCLike.ofReal_sub, RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, sub_smul, one_smul,
      smul_sub, smul_sub]
    constructor
    · intro h
      have h' := congr_arg (fun z : Y ↦ z - φ 0) h
      abel_nf at h' ⊢
      exact h'
    · intro h
      have h' := congr_arg (fun z : Y ↦ z + φ 0) h
      abel_nf at h' ⊢
      exact h'
  have hg_cancel : ∀ u ∈ E, (A : 𝕜') • g u + (B : 𝕜') • g ((-a * b⁻¹) • u) = 0 := by
    intro u hu
    have h1 := h0_sym u hu
    rw [RCLike.ofReal_add, add_smul] at h1
    calc
      (A : 𝕜') • g u + (B : 𝕜') • g ((-a * b⁻¹) • u)
        = (A : 𝕜') • φ u + (B : 𝕜') • φ ((-a * b⁻¹) • u) -
            ((A : 𝕜') • φ 0 + (B : 𝕜') • φ 0) := by dsimp only [g]; rw [smul_sub, smul_sub]; abel
      _ = ((A : 𝕜') • φ 0 + (B : 𝕜') • φ 0) - ((A : 𝕜') • φ 0 + (B : 𝕜') • φ 0) := by rw [← h1]
      _ = 0 := sub_self _
  have hg_nz : ∀ u ∈ E, u ≠ 0 → ∀ v ∈ E, v ≠ 0 →
      g (a • u + b • v) = (A : 𝕜') • g u + (B : 𝕜') • g v := by
    intro u hu hu0 v hv hv0
    by_cases huv0 : a • u + b • v = 0
    · have hv_eq : v = (-a * b⁻¹) • u := by
        have hbv : b • v = (b * (-a * b⁻¹)) • u := by
          have hb1 : b • v = -(a • u) := eq_neg_of_add_eq_zero_right huv0
          rw [hb1]
          calc
            -(a • u) = (-a) • u := (neg_smul a u).symm
            _ = (-a * (b * b⁻¹)) • u := by rw [mul_inv_cancel₀ hb, mul_one]
            _ = (b * (-a * b⁻¹)) • u := by ring_nf
        have hinv := congr_arg (fun z : X ↦ b⁻¹ • z) hbv
        rw [smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul, ← mul_assoc, inv_mul_cancel₀ hb,
          one_mul] at hinv
        exact hinv
      rw [huv0, hg0, hv_eq, hg_cancel u hu]
    · exact (hiff u v).mp (hgen u hu hu0 v hv hv0 huv0)
  have h_ax_by : ∀ x ∈ E, x ≠ 0 → ∀ y ∈ E, y ≠ 0 →
      g (a • (x + y)) = (A : 𝕜') • g x + (B : 𝕜') • g ((a * b⁻¹) • y) := by
    intro x hx hx0 y hy hy0
    have hvec : a • (x + y) = a • x + b • ((a * b⁻¹) • y) := by
      rw [smul_add, smul_smul]
      congr 2
      calc
        a = a * (b * b⁻¹) := by rw [mul_inv_cancel₀ hb, mul_one]
        _ = b * (a * b⁻¹) := by ring
    rw [hvec]
    exact hg_nz x hx hx0 ((a * b⁻¹) • y) (hE.smul_mem (a * b⁻¹) hy)
      (smul_ne_zero (mul_ne_zero ha (inv_ne_zero hb)) hy0)
  obtain ⟨w₀, hw₀, hw₀_ne⟩ := hE_ne
  set c₀ : Y := (B : 𝕜') • g ((a * b⁻¹) • w₀) - (A : 𝕜') • g w₀
  have h_by_to_ay : ∀ y ∈ E, y ≠ 0 → (B : 𝕜') • g ((a * b⁻¹) • y) = (A : 𝕜') • g y + c₀ := by
    intro y hy hy0
    have h1 := h_ax_by w₀ hw₀ hw₀_ne y hy hy0
    have h2 := h_ax_by y hy hy0 w₀ hw₀ hw₀_ne
    rw [add_comm y w₀] at h2
    have heq := h1.symm.trans h2
    dsimp only [c₀]
    have hsub := congr_arg (fun z : Y ↦ z - (A : 𝕜') • g w₀) heq
    abel_nf at hsub ⊢
    exact hsub
  have h_sum_a : ∀ u ∈ E, u ≠ 0 → ∀ v ∈ E, v ≠ 0 →
      g (a • (u + v)) = (A : 𝕜') • g u + (A : 𝕜') • g v + c₀ := by
    intro u hu hu0 v hv hv0
    rw [h_ax_by u hu hu0 v hv hv0, h_by_to_ay v hv hv0, add_assoc]
  have h_odd_a : ∀ x ∈ E, x ≠ 0 → (A : 𝕜') • g x + (A : 𝕜') • g (-x) = -c₀ := by
    intro x hx hx0
    have h1 := h_sum_a x hx hx0 (-x) (hE.neg_mem hx) (neg_ne_zero.mpr hx0)
    rw [add_neg_cancel, smul_zero, hg0] at h1
    have hsub := congr_arg (fun z : Y ↦ z - c₀) h1.symm
    abel_nf at hsub ⊢
    exact hsub
  have h_shift_a : ∀ x ∈ E, x ≠ 0 →
      g (a • x) = (A : 𝕜') • g x + ((1 / 2 : ℝ) : 𝕜') • c₀ := by
    intro x hx hx0
    have h2x : (2 : 𝕜) • x ∈ E := hE.smul_mem 2 hx
    have h3x : (3 : 𝕜) • x ∈ E := hE.smul_mem 3 hx
    have h2x0 : (2 : 𝕜) • x ≠ 0 := smul_ne_zero two_ne_zero hx0
    have h3x0 : (3 : 𝕜) • x ≠ 0 := smul_ne_zero (by norm_num) hx0
    have e11 : x + x = (2 : 𝕜) • x := by module
    have e2m1 : (2 : 𝕜) • x + (-x) = x := by module
    have e21 : (2 : 𝕜) • x + x = (3 : 𝕜) • x := by module
    have e3m1 : (3 : 𝕜) • x + (-x) = (2 : 𝕜) • x := by module
    have e22 : (2 : 𝕜) • x + (2 : 𝕜) • x = (4 : 𝕜) • x := by module
    have e31 : (3 : 𝕜) • x + x = (4 : 𝕜) • x := by module
    have s11 := h_sum_a x hx hx0 x hx hx0
    rw [e11] at s11
    have s2m1 := h_sum_a ((2 : 𝕜) • x) h2x h2x0 (-x) (hE.neg_mem hx) (neg_ne_zero.mpr hx0)
    rw [e2m1] at s2m1
    have s21 := h_sum_a ((2 : 𝕜) • x) h2x h2x0 x hx hx0
    rw [e21] at s21
    have s3m1 := h_sum_a ((3 : 𝕜) • x) h3x h3x0 (-x) (hE.neg_mem hx) (neg_ne_zero.mpr hx0)
    rw [e3m1] at s3m1
    have s22 := h_sum_a ((2 : 𝕜) • x) h2x h2x0 ((2 : 𝕜) • x) h2x h2x0
    rw [e22] at s22
    have s31 := h_sum_a ((3 : 𝕜) • x) h3x h3x0 x hx hx0
    rw [e31] at s31
    have h_odd_sub : (A : 𝕜') • g (-x) = -c₀ - (A : 𝕜') • g x :=
      eq_sub_of_add_eq' (h_odd_a x hx hx0)
    have h_a_x : g (a • x) = (A : 𝕜') • g ((2 : 𝕜) • x) - (A : 𝕜') • g x := by
      rw [s2m1, h_odd_sub]
      abel
    have h_a_2x : g (a • ((2 : 𝕜) • x)) = (A : 𝕜') • g ((3 : 𝕜) • x) - (A : 𝕜') • g x := by
      rw [s3m1, h_odd_sub]
      abel
    have h_A3 : (A : 𝕜') • g ((3 : 𝕜) • x) =
        (A : 𝕜') • g ((2 : 𝕜) • x) + (A : 𝕜') • g ((2 : 𝕜) • x) - (A : 𝕜') • g x := by
      have h1 : (A : 𝕜') • g ((2 : 𝕜) • x) + (A : 𝕜') • g ((2 : 𝕜) • x) =
          (A : 𝕜') • g ((3 : 𝕜) • x) + (A : 𝕜') • g x := add_right_cancel (s22.symm.trans s31)
      exact eq_sub_of_add_eq h1.symm
    have h_diff_2 : ((2 : ℝ) : 𝕜') • ((A : 𝕜') • g ((2 : 𝕜) • x) - (2 : 𝕜') • ((A : 𝕜') • g x)) =
        c₀ := by
      have h1 : g (a • ((2 : 𝕜) • x)) = (A : 𝕜') • g x + (A : 𝕜') • g x + c₀ := s11
      rw [h_a_2x, h_A3] at h1
      rw [RCLike.ofReal_ofNat, two_smul 𝕜' ((A : 𝕜') • g x), two_smul 𝕜']
      have h2 : (A : 𝕜') • g ((2 : 𝕜) • x) - ((A : 𝕜') • g x + (A : 𝕜') • g x) +
          ((A : 𝕜') • g ((2 : 𝕜) • x) - ((A : 𝕜') • g x + (A : 𝕜') • g x)) +
          ((A : 𝕜') • g x + (A : 𝕜') • g x) =
          c₀ + ((A : 𝕜') • g x + (A : 𝕜') • g x) := by
        calc
          _ = (A : 𝕜') • g ((2 : 𝕜) • x) + (A : 𝕜') • g ((2 : 𝕜) • x) - (A : 𝕜') • g x -
                (A : 𝕜') • g x := by abel
          _ = (A : 𝕜') • g x + (A : 𝕜') • g x + c₀ := h1
          _ = c₀ + ((A : 𝕜') • g x + (A : 𝕜') • g x) := add_comm _ _
      exact add_right_cancel h2
    have hhalf : (A : 𝕜') • g ((2 : 𝕜) • x) - ((A : 𝕜') • g x + (A : 𝕜') • g x) =
        ((1 / 2 : ℝ) : 𝕜') • c₀ := by
      have h1 := congr_arg (fun z : Y ↦ ((1 / 2 : ℝ) : 𝕜') • z) h_diff_2
      rw [smul_smul, ← RCLike.ofReal_mul] at h1
      have hhalf_mul : ((1 / 2 : ℝ) * (2 : ℝ) : ℝ) = 1 := by norm_num
      rw [hhalf_mul, RCLike.ofReal_one, one_smul, two_smul 𝕜' ((A : 𝕜') • g x)] at h1
      exact h1
    rw [h_a_x]
    calc
      (A : 𝕜') • g ((2 : 𝕜) • x) - (A : 𝕜') • g x
        = (A : 𝕜') • g ((2 : 𝕜) • x) - ((A : 𝕜') • g x + (A : 𝕜') • g x) + (A : 𝕜') • g x := by
          abel
      _ = ((1 / 2 : ℝ) : 𝕜') • c₀ + (A : 𝕜') • g x := by rw [hhalf]
      _ = (A : 𝕜') • g x + ((1 / 2 : ℝ) : 𝕜') • c₀ := add_comm _ _
  have hg_add_nz : ∀ z ∈ E, z ≠ 0 → ∀ w ∈ E, w ≠ 0 → g (z + w) = g z + g w := by
    intro z hz hz0 w hw hw0
    have haz : a⁻¹ • z ∈ E := hE.smul_mem a⁻¹ hz
    have haz0 : a⁻¹ • z ≠ 0 := smul_ne_zero (inv_ne_zero ha) hz0
    have haw : a⁻¹ • w ∈ E := hE.smul_mem a⁻¹ hw
    have haw0 : a⁻¹ • w ≠ 0 := smul_ne_zero (inv_ne_zero ha) hw0
    have h1 := h_shift_a (a⁻¹ • z) haz haz0
    have h2 := h_shift_a (a⁻¹ • w) haw haw0
    rw [smul_smul, mul_inv_cancel₀ ha, one_smul] at h1 h2
    have hsum := h_sum_a (a⁻¹ • z) haz haz0 (a⁻¹ • w) haw haw0
    have hvec : a • (a⁻¹ • z + a⁻¹ • w) = z + w := by
      rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ ha, one_smul, one_smul]
    rw [hvec] at hsum
    have h1' : (A : 𝕜') • g (a⁻¹ • z) = g z - ((1 / 2 : ℝ) : 𝕜') • c₀ := eq_sub_of_add_eq h1.symm
    have h2' : (A : 𝕜') • g (a⁻¹ • w) = g w - ((1 / 2 : ℝ) : 𝕜') • c₀ := eq_sub_of_add_eq h2.symm
    rw [hsum, h1', h2']
    have hhalf_c : ((1 / 2 : ℝ) : 𝕜') • c₀ + ((1 / 2 : ℝ) : 𝕜') • c₀ = c₀ := by
      rw [← add_smul, ← RCLike.ofReal_add]
      norm_num
    calc
      g z - ((1 / 2 : ℝ) : 𝕜') • c₀ + (g w - ((1 / 2 : ℝ) : 𝕜') • c₀) + c₀
        = g z + g w - (((1 / 2 : ℝ) : 𝕜') • c₀ + ((1 / 2 : ℝ) : 𝕜') • c₀) + c₀ := by abel
      _ = g z + g w - c₀ + c₀ := by rw [hhalf_c]
      _ = g z + g w := sub_add_cancel _ _
  have hg_a : ∀ x ∈ E, g (a • x) = (A : 𝕜') • g x := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [hg0]
    · have h2x : (2 : 𝕜) • x ∈ E := hE.smul_mem 2 hx
      have h2x0 : (2 : 𝕜) • x ≠ 0 := smul_ne_zero two_ne_zero hx0
      have hdouble : g ((2 : 𝕜) • x) = g x + g x := by
        have e11 : x + x = (2 : 𝕜) • x := by module
        rw [← e11]
        exact hg_add_nz x hx hx0 x hx hx0
      have h2m1 : (2 : 𝕜) • x + (-x) = x := by module
      have s2m1 := h_sum_a ((2 : 𝕜) • x) h2x h2x0 (-x) (hE.neg_mem hx) (neg_ne_zero.mpr hx0)
      rw [h2m1] at s2m1
      have h_odd_sub : (A : 𝕜') • g (-x) = -c₀ - (A : 𝕜') • g x :=
        eq_sub_of_add_eq' (h_odd_a x hx hx0)
      rw [s2m1, h_odd_sub, hdouble, smul_add]
      abel
  have hg_b : ∀ y ∈ E, g (b • y) = (B : 𝕜') • g y := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [hg0]
    · have hby : b • y ∈ E := hE.smul_mem b hy
      have hby0 : b • y ≠ 0 := smul_ne_zero hb hy0
      have hneg_by : g (-(b • y)) = -g (b • y) := by
        have h1 := hg_add_nz (b • y) hby hby0 (-(b • y)) (hE.neg_mem hby) (neg_ne_zero.mpr hby0)
        rw [add_neg_cancel, hg0] at h1
        exact eq_neg_of_add_eq_zero_right h1.symm
      have hu_mem : (-b * a⁻¹) • y ∈ E := hE.smul_mem (-b * a⁻¹) hy
      have hu0 : (-b * a⁻¹) • y ≠ 0 :=
        smul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) (inv_ne_zero ha)) hy0
      have h0_eq := hg_nz ((-b * a⁻¹) • y) hu_mem hu0 y hy hy0
      have harg0 : a • ((-b * a⁻¹) • y) + b • y = 0 := by
        rw [smul_smul]
        have hc : a * (-b * a⁻¹) = -b := by
          calc
            a * (-b * a⁻¹) = -b * (a * a⁻¹) := by ring
            _ = -b * 1 := by rw [mul_inv_cancel₀ ha]
            _ = -b := by ring
        rw [hc, neg_smul, neg_add_cancel]
      have ha_u : a • ((-b * a⁻¹) • y) = -(b • y) := by
        rw [smul_smul]
        have hc : a * (-b * a⁻¹) = -b := by
          calc
            a * (-b * a⁻¹) = -b * (a * a⁻¹) := by ring
            _ = -b * 1 := by rw [mul_inv_cancel₀ ha]
            _ = -b := by ring
        rw [hc, neg_smul]
      have hA_term : (A : 𝕜') • g ((-b * a⁻¹) • y) = -g (b • y) := by
        rw [← hg_a _ hu_mem, ha_u, hneg_by]
      rw [harg0, hg0, hA_term] at h0_eq
      exact eq_of_neg_add_eq_zero h0_eq.symm
  intro x hx y hy
  rw [hiff]
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [smul_zero, zero_add, hg0, smul_zero, zero_add]
    exact hg_b y hy
  · rcases eq_or_ne y 0 with rfl | hy0
    · rw [smul_zero, add_zero, hg0, smul_zero, add_zero]
      exact hg_a x hx
    · exact hg_nz x hx hx0 y hy hy0

/-- **Theorem 2** (`\label{th3}`, and line 375 of
`arXiv:2410.09082`): hyperstability of the general linear functional equation
`φ (a • x + b • y) = (A : 𝕜') • φ x + (B : 𝕜') • φ y + C`, the symmetry identity
`((A + B : ℝ) : 𝕜') • φ 0 = (A : 𝕜') • φ x + (B : 𝕜') • φ ((-a * b⁻¹) • x)`, and
`C = ((1 - A - B : ℝ) : 𝕜') • φ 0` on all of `E` (when `∃ w ∈ E, w ≠ 0`), under the
exterior-ball bound on `M_{α₀} = {z ∈ E : α₀ ≤ ‖z‖}`. -/
theorem hyperstability_general_linear {𝕜 𝕜' X Y : Type*} [RCLike 𝕜] [RCLike 𝕜']
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] {E : Set X}
    (hE : IsSymmetricLinearClosed 𝕜 E) (hE_ne : ∃ w ∈ E, w ≠ 0) {ρ : Y → ℝ}
    (hρ : IsConvexModular 𝕜' ρ) {τ : ℝ} (hΔ : HasDeltaCondition 𝕜' ρ 2 τ) {a b : 𝕜}
    (ha : a ≠ 0) (hb : b ≠ 0) {A B : ℝ} (hA : |A| ≤ 1) (hB : |B| ≤ 1) (C : Y) {α₀ : ℝ}
    {α : X → X → ℝ}
    (hα₁ : ∀ x ∈ E, x ≠ 0 →
      Tendsto (fun n : ℕ ↦ α ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x) ((-b⁻¹ * (n : ℕ)) • x))
        atTop (nhds 0))
    (hα₂ : ∀ x ∈ E, x ≠ 0 → ∀ y ∈ E, y ≠ 0 →
      Tendsto (fun n : ℕ ↦ α ((n : 𝕜) • x) ((n : 𝕜) • y)) atTop (nhds 0))
    {φ : X → Y}
    (hφ : ∀ x ∈ E, α₀ ≤ ‖x‖ → ∀ y ∈ E, α₀ ≤ ‖y‖ →
      ρ (generalLinearDefect (𝕜' := 𝕜') a b A B C φ x y) ≤ α x y) :
    (∀ x ∈ E, ∀ y ∈ E, φ (a • x + b • y) = (A : 𝕜') • φ x + (B : 𝕜') • φ y + C) ∧
    (∀ x ∈ E, ((A + B : ℝ) : 𝕜') • φ 0 = (A : 𝕜') • φ x + (B : 𝕜') • φ ((-a * b⁻¹) • x)) ∧
    C = ((1 - A - B : ℝ) : 𝕜') • φ 0 := by
  have hS_tendsto : ∀ (z : X) (hz : z ∈ E) (hz0 : z ≠ 0),
      Tendsto (fun n : ℕ ↦ ρ (linApprox (𝕜' := 𝕜') a b A B C φ n z - φ z)) atTop (nhds 0) := by
    intro z hz hz0
    have hev1 := (eventually_norm_ge_of_ne_zero (inv_ne_zero ha) hz0 α₀).1
    have hev2 := (eventually_norm_ge_of_ne_zero (neg_ne_zero.mpr (inv_ne_zero hb)) hz0 α₀).2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hα₁ z hz hz0)
      (Eventually.of_forall fun _ ↦ hρ.nonneg _) ?_
    filter_upwards [hev1, hev2] with n hn1 hn2
    rw [linApprox_sub_self ha hb A B C φ n z, hρ.neg]
    exact hφ _ (hE.smul_mem _ hz) hn1 _ (hE.smul_mem _ hz) hn2
  have hgen : ∀ x ∈ E, x ≠ 0 → ∀ y ∈ E, y ≠ 0 → a • x + b • y ≠ 0 →
      φ (a • x + b • y) = (A : 𝕜') • φ x + (B : 𝕜') • φ y + C := by
    intro x hx hx0 y hy hy0 hxy0
    have hxy : a • x + b • y ∈ E := hE.add_mem (hE.smul_mem a hx) (hE.smul_mem b hy)
    have hα_a : Tendsto (fun n : ℕ ↦
        α ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x) ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • y)) atTop (nhds 0) := by
      have hbase := (tendsto_add_atTop_iff_nat 1).mpr
        (hα₂ (a⁻¹ • x) (hE.smul_mem a⁻¹ hx) (smul_ne_zero (inv_ne_zero ha) hx0)
          (a⁻¹ • y) (hE.smul_mem a⁻¹ hy) (smul_ne_zero (inv_ne_zero ha) hy0))
      have heq : (fun n : ℕ ↦
          α ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x) ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • y)) =
          (fun n : ℕ ↦ α (((n + 1 : ℕ) : 𝕜) • (a⁻¹ • x)) (((n + 1 : ℕ) : 𝕜) • (a⁻¹ • y))) := by
        ext n
        rw [smul_smul, smul_smul, mul_comm a⁻¹]
      rw [heq]
      exact hbase
    have hα_b : Tendsto (fun n : ℕ ↦
        α ((-b⁻¹ * (n : ℕ)) • x) ((-b⁻¹ * (n : ℕ)) • y)) atTop (nhds 0) := by
      have hbase := hα₂ ((-b⁻¹) • x) (hE.smul_mem (-b⁻¹) hx)
        (smul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hb)) hx0)
        ((-b⁻¹) • y) (hE.smul_mem (-b⁻¹) hy)
        (smul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hb)) hy0)
      have heq : (fun n : ℕ ↦ α ((-b⁻¹ * (n : ℕ)) • x) ((-b⁻¹ * (n : ℕ)) • y)) =
          (fun n : ℕ ↦ α ((n : 𝕜) • ((-b⁻¹) • x)) ((n : 𝕜) • ((-b⁻¹) • y))) := by
        ext n
        rw [smul_smul, smul_smul, mul_comm (-b⁻¹)]
      rw [heq]
      exact hbase
    have hev_x1 := (eventually_norm_ge_of_ne_zero (inv_ne_zero ha) hx0 α₀).1
    have hev_y1 := (eventually_norm_ge_of_ne_zero (inv_ne_zero ha) hy0 α₀).1
    have hev_x2 := (eventually_norm_ge_of_ne_zero (neg_ne_zero.mpr (inv_ne_zero hb)) hx0 α₀).2
    have hev_y2 := (eventually_norm_ge_of_ne_zero (neg_ne_zero.mpr (inv_ne_zero hb)) hy0 α₀).2
    refine generalLinear_pointwise_step hE hρ hΔ ha hb hA hB C hx hy
      (hS_tendsto (a • x + b • y) hxy hxy0) (hS_tendsto x hx hx0) (hS_tendsto y hy hy0)
      hα_a hα_b ?_
    filter_upwards [hev_x1, hev_y1, hev_x2, hev_y2] with n hnx1 hny1 hnx2 hny2
    exact ⟨hφ _ (hE.smul_mem _ hx) hnx1 _ (hE.smul_mem _ hy) hny1,
      hφ _ (hE.smul_mem _ hx) hnx2 _ (hE.smul_mem _ hy) hny2⟩
  obtain ⟨h0_sym, hC⟩ :=
    generalLinear_zero_identities hE hE_ne hρ hΔ ha hb hA hB C hα₂ hφ hS_tendsto
  exact ⟨generalLinear_extend_to_all hE hE_ne ha hb hgen h0_sym hC, h0_sym, hC⟩

/-- Global version of Theorem 2 (`\label{th3}`, and line 375 of
`arXiv:2410.09082`): when the approximation bound and asymptotic decay hold across all of `E`
(including `0`), the functional equation `φ (a • x + b • y) = (A : 𝕜') • φ x + (B : 𝕜') • φ y + C`,
the symmetry identity `((A + B : ℝ) : 𝕜') • φ 0 = (A : 𝕜') • φ x + (B : 𝕜') • φ ((-a * b⁻¹) • x)`,
and `C = ((1 - A - B : ℝ) : 𝕜') • φ 0` hold for all `x, y ∈ E`. -/
theorem hyperstability_general_linear_global {𝕜 𝕜' X Y : Type*} [Field 𝕜] [RCLike 𝕜']
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] {E : Set X}
    (hE : IsSymmetricLinearClosed 𝕜 E) {ρ : Y → ℝ} (hρ : IsConvexModular 𝕜' ρ) {τ : ℝ}
    (hΔ : HasDeltaCondition 𝕜' ρ 2 τ) {a b : 𝕜} (ha : a ≠ 0) (hb : b ≠ 0) {A B : ℝ}
    (hA : |A| ≤ 1) (hB : |B| ≤ 1) (C : Y)
    {α : X → X → ℝ}
    (hα₁ : ∀ x ∈ E,
      Tendsto (fun n : ℕ ↦ α ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x) ((-b⁻¹ * (n : ℕ)) • x))
        atTop (nhds 0))
    (hα₂ : ∀ x ∈ E, ∀ y ∈ E,
      Tendsto (fun n : ℕ ↦ α ((n : 𝕜) • x) ((n : 𝕜) • y)) atTop (nhds 0))
    {φ : X → Y}
    (hφ : ∀ x ∈ E, ∀ y ∈ E, ρ (generalLinearDefect (𝕜' := 𝕜') a b A B C φ x y) ≤ α x y) :
    (∀ x ∈ E, ∀ y ∈ E, φ (a • x + b • y) = (A : 𝕜') • φ x + (B : 𝕜') • φ y + C) ∧
    (∀ x ∈ E, ((A + B : ℝ) : 𝕜') • φ 0 = (A : 𝕜') • φ x + (B : 𝕜') • φ ((-a * b⁻¹) • x)) ∧
    C = ((1 - A - B : ℝ) : 𝕜') • φ 0 := by
  have hS_tendsto : ∀ z ∈ E,
      Tendsto (fun n : ℕ ↦ ρ (linApprox (𝕜' := 𝕜') a b A B C φ n z - φ z)) atTop (nhds 0) := by
    intro z hz
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hα₁ z hz)
      (fun _ ↦ hρ.nonneg _) (fun n ↦ ?_)
    rw [linApprox_sub_self ha hb A B C φ n z, hρ.neg]
    exact hφ _ (hE.smul_mem _ hz) _ (hE.smul_mem _ hz)
  have hmain : ∀ x ∈ E, ∀ y ∈ E, φ (a • x + b • y) = (A : 𝕜') • φ x + (B : 𝕜') • φ y + C := by
    intro x hx y hy
    have hxy : a • x + b • y ∈ E := hE.add_mem (hE.smul_mem a hx) (hE.smul_mem b hy)
    have hα_a : Tendsto (fun n : ℕ ↦
        α ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x) ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • y)) atTop (nhds 0) := by
      have hbase := (tendsto_add_atTop_iff_nat 1).mpr
        (hα₂ (a⁻¹ • x) (hE.smul_mem a⁻¹ hx) (a⁻¹ • y) (hE.smul_mem a⁻¹ hy))
      have heq : (fun n : ℕ ↦
          α ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x) ((a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • y)) =
          (fun n : ℕ ↦ α (((n + 1 : ℕ) : 𝕜) • (a⁻¹ • x)) (((n + 1 : ℕ) : 𝕜) • (a⁻¹ • y))) := by
        ext n
        rw [smul_smul, smul_smul, mul_comm a⁻¹]
      rw [heq]
      exact hbase
    have hα_b : Tendsto (fun n : ℕ ↦
        α ((-b⁻¹ * (n : ℕ)) • x) ((-b⁻¹ * (n : ℕ)) • y)) atTop (nhds 0) := by
      have hbase := hα₂ ((-b⁻¹) • x) (hE.smul_mem (-b⁻¹) hx) ((-b⁻¹) • y) (hE.smul_mem (-b⁻¹) hy)
      have heq : (fun n : ℕ ↦ α ((-b⁻¹ * (n : ℕ)) • x) ((-b⁻¹ * (n : ℕ)) • y)) =
          (fun n : ℕ ↦ α ((n : 𝕜) • ((-b⁻¹) • x)) ((n : 𝕜) • ((-b⁻¹) • y))) := by
        ext n
        rw [smul_smul, smul_smul, mul_comm (-b⁻¹)]
      rw [heq]
      exact hbase
    refine generalLinear_pointwise_step hE hρ hΔ ha hb hA hB C hx hy
      (hS_tendsto (a • x + b • y) hxy) (hS_tendsto x hx) (hS_tendsto y hy)
      hα_a hα_b (Eventually.of_forall fun _ ↦
        ⟨hφ _ (hE.smul_mem _ hx) _ (hE.smul_mem _ hy),
         hφ _ (hE.smul_mem _ hx) _ (hE.smul_mem _ hy)⟩)
  have h0_eq : φ 0 = (A : 𝕜') • φ 0 + (B : 𝕜') • φ 0 + C := by
    have h0 := hmain 0 hE.zero_mem 0 hE.zero_mem
    simpa only [smul_zero, add_zero] using h0
  have hC : C = ((1 - A - B : ℝ) : 𝕜') • φ 0 := by
    have h1 : φ 0 - (A : 𝕜') • φ 0 - (B : 𝕜') • φ 0 = C := by
      have := congr_arg (fun z : Y ↦ z - (A : 𝕜') • φ 0 - (B : 𝕜') • φ 0) h0_eq
      abel_nf at this ⊢
      exact this
    rw [← h1, RCLike.ofReal_sub, RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, sub_smul,
      one_smul]
  refine ⟨hmain, fun x hx ↦ ?_, hC⟩
  have hsym := hmain x hx ((-a * b⁻¹) • x) (hE.smul_mem (-a * b⁻¹) hx)
  have harg0 : a • x + b • ((-a * b⁻¹) • x) = 0 := by
    rw [smul_smul, ← add_smul]
    have hc : a + b * (-a * b⁻¹) = 0 := by
      calc
        a + b * (-a * b⁻¹) = a - a * (b * b⁻¹) := by ring
        _ = a - a * 1 := by rw [mul_inv_cancel₀ hb]
        _ = 0 := by ring
    rw [hc, zero_smul]
  rw [harg0, h0_eq] at hsym
  have hsub := congr_arg (fun z : Y ↦ z - C) hsym
  simp only [add_sub_cancel_right] at hsub
  rw [RCLike.ofReal_add, add_smul]
  exact hsub

private lemma tendsto_rpow_pair {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {c₁ c₂ : 𝕜} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) {θ p q : ℝ} (hpq : p + q < 0)
    {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    Tendsto (fun n : ℕ ↦
      θ * ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ q) atTop (nhds 0) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hc₁_pos : 0 < ‖c₁‖ := norm_pos_iff.mpr hc₁
  have hc₂_pos : 0 < ‖c₂‖ := norm_pos_iff.mpr hc₂
  have h_eq : ∀ n : ℕ, 1 ≤ n →
      θ * ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ q =
        (θ * (‖c₁‖ * ‖x‖) ^ p * (‖c₂‖ * ‖y‖) ^ q) *
          (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ p * (n : ℝ) ^ (p + q) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [norm_smul, norm_smul, norm_mul, norm_mul, RCLike.norm_natCast, RCLike.norm_natCast]
    have hr1 : (‖c₁‖ * ((n + 1 : ℕ) : ℝ) * ‖x‖) ^ p =
        (‖c₁‖ * ‖x‖) ^ p * ((n + 1 : ℕ) : ℝ) ^ p := by
      have : ‖c₁‖ * ((n + 1 : ℕ) : ℝ) * ‖x‖ = (‖c₁‖ * ‖x‖) * ((n + 1 : ℕ) : ℝ) := by ring
      rw [this, Real.mul_rpow (mul_nonneg hc₁_pos.le hx_pos.le) hn1_pos.le]
    have hr2 : (‖c₂‖ * (n : ℝ) * ‖y‖) ^ q = (‖c₂‖ * ‖y‖) ^ q * (n : ℝ) ^ q := by
      have : ‖c₂‖ * (n : ℝ) * ‖y‖ = (‖c₂‖ * ‖y‖) * (n : ℝ) := by ring
      rw [this, Real.mul_rpow (mul_nonneg hc₂_pos.le hy_pos.le) hn_pos.le]
    rw [hr1, hr2, Real.div_rpow hn1_pos.le hn_pos.le,
      Real.rpow_add hn_pos]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hn_pos p)]
  have hratio : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ p) atTop (nhds 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ))⁻¹) atTop (nhds 1) := by
        have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ))⁻¹) atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        simpa only [add_zero] using ht
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hn0]
    simpa only [Real.one_rpow] using Tendsto.rpow_const hdiv (Or.inl zero_ne_one.symm)
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (p + q)) atTop (nhds 0) := by
    have hcomp := (tendsto_rpow_neg_atTop (neg_pos.mpr hpq)).comp tendsto_natCast_atTop_atTop
    simp only [Function.comp_def, neg_neg] at hcomp
    exact hcomp
  have hprod : Tendsto (fun n : ℕ ↦
      (θ * (‖c₁‖ * ‖x‖) ^ p * (‖c₂‖ * ‖y‖) ^ q) *
        (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ p * (n : ℝ) ^ (p + q)) atTop (nhds 0) := by
    have h1 := (hratio.const_mul (θ * (‖c₁‖ * ‖x‖) ^ p * (‖c₂‖ * ‖y‖) ^ q)).mul hpow
    simpa only [mul_zero] using h1
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (h_eq n hn).symm

/-- **Corollary 2** (`\label{eq3th3}` of `arXiv:2410.09082`): hyperstability of the general linear
functional equation under power-law controls `(i)`, `(ii)`, and `(iii)` on all of `E` (when
`∃ w ∈ E, w ≠ 0`). -/
theorem hyperstability_general_linear_rpow {𝕜 𝕜' X Y : Type*} [RCLike 𝕜] [RCLike 𝕜']
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] {E : Set X}
    (hE : IsSymmetricLinearClosed 𝕜 E) (hE_ne : ∃ w ∈ E, w ≠ 0) {ρ : Y → ℝ}
    (hρ : IsConvexModular 𝕜' ρ) {τ : ℝ} (hΔ : HasDeltaCondition 𝕜' ρ 2 τ) {a b : 𝕜}
    (ha : a ≠ 0) (hb : b ≠ 0) {A B : ℝ} (hA : |A| ≤ 1) (hB : |B| ≤ 1) (C : Y) {α₀ θ θ' p q r : ℝ}
    {φ : X → Y}
    (hcontrol :
      (p + q + r < 0 ∧ p + q < 0 ∧
        ∀ x ∈ E, α₀ ≤ ‖x‖ → ∀ y ∈ E, α₀ ≤ ‖y‖ →
          ρ (generalLinearDefect (𝕜' := 𝕜') a b A B C φ x y) ≤
            ‖x‖ ^ p * ‖y‖ ^ q * (θ * ‖x + y‖ ^ r + θ * ‖x - y‖ ^ r)) ∨
      (p + q < 0 ∧
        ∀ x ∈ E, α₀ ≤ ‖x‖ → ∀ y ∈ E, α₀ ≤ ‖y‖ →
          ρ (generalLinearDefect (𝕜' := 𝕜') a b A B C φ x y) ≤ θ * ‖x‖ ^ p * ‖y‖ ^ q) ∨
      (p < 0 ∧ q < 0 ∧
        ∀ x ∈ E, α₀ ≤ ‖x‖ → ∀ y ∈ E, α₀ ≤ ‖y‖ →
          ρ (generalLinearDefect (𝕜' := 𝕜') a b A B C φ x y) ≤ θ * ‖x‖ ^ p + θ' * ‖y‖ ^ q)) :
    (∀ x ∈ E, ∀ y ∈ E, φ (a • x + b • y) = (A : 𝕜') • φ x + (B : 𝕜') • φ y + C) ∧
    (∀ x ∈ E, ((A + B : ℝ) : 𝕜') • φ 0 = (A : 𝕜') • φ x + (B : 𝕜') • φ ((-a * b⁻¹) • x)) ∧
    C = ((1 - A - B : ℝ) : 𝕜') • φ 0 := by
  rcases hcontrol with ⟨hpqr, hpq, hφ₁⟩ | ⟨hpq, hφ₂⟩ | ⟨hp, hq, hφ₃⟩
  · set α : X → X → ℝ := fun u v ↦ ‖u‖ ^ p * ‖v‖ ^ q * (θ * ‖u + v‖ ^ r + θ * ‖u - v‖ ^ r)
    have h_pair : ∀ (c₁ c₂ : 𝕜), c₁ ≠ 0 → c₂ ≠ 0 → ∀ x ∈ E, x ≠ 0 → ∀ y ∈ E, y ≠ 0 →
        Tendsto (fun n : ℕ ↦ α ((c₁ * ((n + 1 : ℕ) : 𝕜)) • x) ((c₂ * (n : ℕ)) • y))
          atTop (nhds 0) := by
      intro c₁ c₂ hc₁ hc₂ x _ hx0 y _ hy0
      dsimp only [α]
      have h_expand : ∀ n : ℕ,
          ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ q *
            (θ * ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x + (c₂ * (n : ℕ)) • y‖ ^ r +
             θ * ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x - (c₂ * (n : ℕ)) • y‖ ^ r) =
          θ * ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ q *
            ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x + (c₂ * (n : ℕ)) • y‖ ^ r +
          θ * ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ q *
            ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x - (c₂ * (n : ℕ)) • y‖ ^ r := by
        intro n
        ring
      simp_rw [h_expand]
      have h_term : ∀ (s : ℝ), s = 1 ∨ s = -1 →
          Tendsto (fun n : ℕ ↦
            θ * ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ q *
              ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x + (s : 𝕜) • ((c₂ * (n : ℕ)) • y)‖ ^ r)
            atTop (nhds 0) := by
        intro s hs
        by_cases hcomb0 : ∀ᶠ n : ℕ in atTop,
            (c₁ * ((n + 1 : ℕ) : 𝕜)) • x + (s : 𝕜) • ((c₂ * (n : ℕ)) • y) = 0
        · by_cases hr0 : r = 0
          · subst hr0
            simp only [Real.rpow_zero, mul_one]
            exact tendsto_rpow_pair hc₁ hc₂ hpq hx0 hy0
          · have h_ev0 : ∀ᶠ n : ℕ in atTop,
                θ * ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ q *
                  ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x + (s : 𝕜) • ((c₂ * (n : ℕ)) • y)‖ ^ r = 0 := by
              filter_upwards [hcomb0] with n hn
              rw [hn, norm_zero, Real.zero_rpow hr0, mul_zero]
            exact tendsto_const_nhds.congr' (h_ev0.mono fun _ h ↦ h.symm)
        · -- Even when non-zero, norm is bounded by `(‖c₁‖ * ‖x‖ + ‖c₂‖ * ‖y‖) * (n + 1)`
          -- and bounded below for large `n` unless linearly dependent with canceling coefficients
          by_cases hdep : ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop,
              M * (n : ℝ) ≤ ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x + (s : 𝕜) • ((c₂ * (n : ℕ)) • y)‖
          · obtain ⟨M, hM_pos, hM_lb⟩ := hdep
            by_cases hr_nonneg : 0 ≤ r
            · have h_ub : ∀ᶠ n : ℕ in atTop,
                  |θ * ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ q *
                    ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x + (s : 𝕜) • ((c₂ * (n : ℕ)) • y)‖ ^ r| ≤
                  (|θ| * (‖c₁‖ * ‖x‖ + ‖c₂‖ * ‖y‖) ^ r) *
                    ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ q *
                    ((n + 1 : ℕ) : ℝ) ^ r := by
                filter_upwards [eventually_ge_atTop 1] with n _
                have hnorm_le : ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x +
                    (s : 𝕜) • ((c₂ * (n : ℕ)) • y)‖ ≤
                    (‖c₁‖ * ‖x‖ + ‖c₂‖ * ‖y‖) * ((n + 1 : ℕ) : ℝ) := by
                  have hs1 : ‖(s : 𝕜)‖ = 1 := by
                    rw [RCLike.norm_ofReal]
                    rcases hs with rfl | rfl <;> norm_num
                  calc
                    ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x + (s : 𝕜) • ((c₂ * (n : ℕ)) • y)‖
                      ≤ ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ +
                          ‖(s : 𝕜) • ((c₂ * (n : ℕ)) • y)‖ := norm_add_le _ _
                    _ = ‖c₁‖ * ((n + 1 : ℕ) : ℝ) * ‖x‖ + ‖c₂‖ * (n : ℝ) * ‖y‖ := by
                      rw [norm_smul, norm_smul, norm_smul, hs1, one_mul, norm_mul, norm_mul,
                        RCLike.norm_natCast, RCLike.norm_natCast]
                    _ ≤ ‖c₁‖ * ((n + 1 : ℕ) : ℝ) * ‖x‖ + ‖c₂‖ * ((n + 1 : ℕ) : ℝ) * ‖y‖ := by
                      gcongr
                      exact Nat.cast_le.mpr (Nat.le_succ n)
                    _ = (‖c₁‖ * ‖x‖ + ‖c₂‖ * ‖y‖) * ((n + 1 : ℕ) : ℝ) := by ring
                have hrpow_le : ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x +
                    (s : 𝕜) • ((c₂ * (n : ℕ)) • y)‖ ^ r ≤
                    ((‖c₁‖ * ‖x‖ + ‖c₂‖ * ‖y‖) * ((n + 1 : ℕ) : ℝ)) ^ r :=
                  Real.rpow_le_rpow (norm_nonneg _) hnorm_le hr_nonneg
                rw [Real.mul_rpow (by positivity) (by positivity)] at hrpow_le
                have hp_nonneg : 0 ≤ ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p :=
                  Real.rpow_nonneg (norm_nonneg _) _
                have hq_nonneg : 0 ≤ ‖(c₂ * (n : ℕ)) • y‖ ^ q :=
                  Real.rpow_nonneg (norm_nonneg _) _
                have hr_nonneg' : 0 ≤ ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x +
                    (s : 𝕜) • ((c₂ * (n : ℕ)) • y)‖ ^ r :=
                  Real.rpow_nonneg (norm_nonneg _) _
                rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp_nonneg, abs_of_nonneg hq_nonneg,
                  abs_of_nonneg hr_nonneg']
                calc
                  |θ| * ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ q *
                      ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x + (s : 𝕜) • ((c₂ * (n : ℕ)) • y)‖ ^ r
                    ≤ |θ| * ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ q *
                        ((‖c₁‖ * ‖x‖ + ‖c₂‖ * ‖y‖) ^ r * ((n + 1 : ℕ) : ℝ) ^ r) := by
                      gcongr
                  _ = (|θ| * (‖c₁‖ * ‖x‖ + ‖c₂‖ * ‖y‖) ^ r) *
                        ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ q *
                        ((n + 1 : ℕ) : ℝ) ^ r := by ring
              have h_dom : Tendsto (fun n : ℕ ↦
                  (|θ| * (‖c₁‖ * ‖x‖ + ‖c₂‖ * ‖y‖) ^ r) *
                    ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ q *
                    ((n + 1 : ℕ) : ℝ) ^ r) atTop (nhds 0) := by
                have h_merge : ∀ n : ℕ,
                    (|θ| * (‖c₁‖ * ‖x‖ + ‖c₂‖ * ‖y‖) ^ r) *
                      ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ q *
                      ((n + 1 : ℕ) : ℝ) ^ r =
                    ((|θ| * (‖c₁‖ * ‖x‖ + ‖c₂‖ * ‖y‖) ^ r) / (‖c₁‖ * ‖x‖) ^ r) *
                      ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ (p + r) * ‖(c₂ * (n : ℕ)) • y‖ ^ q := by
                  intro n
                  have hc₁x : 0 < ‖c₁‖ * ‖x‖ :=
                    mul_pos (norm_pos_iff.mpr hc₁) (norm_pos_iff.mpr hx0)
                  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
                  rw [norm_smul, norm_mul, RCLike.norm_natCast]
                  have hrew : ‖c₁‖ * ((n + 1 : ℕ) : ℝ) * ‖x‖ =
                      (‖c₁‖ * ‖x‖) * ((n + 1 : ℕ) : ℝ) := by ring
                  rw [hrew, Real.mul_rpow hc₁x.le hn1.le, Real.mul_rpow hc₁x.le hn1.le,
                    Real.rpow_add hc₁x, Real.rpow_add hn1]
                  have hne : (‖c₁‖ * ‖x‖) ^ r ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc₁x r)
                  field_simp [hne]
                simp_rw [h_merge]
                exact tendsto_rpow_pair hc₁ hc₂ (by linarith) hx0 hy0
              rw [tendsto_zero_iff_norm_tendsto_zero]
              simp only [Real.norm_eq_abs]
              exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_dom
                (Eventually.of_forall fun _ ↦ abs_nonneg _) h_ub
            · have hr_neg : r < 0 := lt_of_not_ge hr_nonneg
              have h_ub : ∀ᶠ n : ℕ in atTop,
                  |θ * ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ q *
                    ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x + (s : 𝕜) • ((c₂ * (n : ℕ)) • y)‖ ^ r| ≤
                  (|θ| * M ^ r) *
                    ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ q *
                    (n : ℝ) ^ r := by
                filter_upwards [hM_lb, eventually_ge_atTop 1] with n hnM hn1
                have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
                have hrpow_le : ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x +
                    (s : 𝕜) • ((c₂ * (n : ℕ)) • y)‖ ^ r ≤ (M * (n : ℝ)) ^ r :=
                  Real.rpow_le_rpow_of_nonpos (mul_pos hM_pos hn_pos) hnM hr_neg.le
                rw [Real.mul_rpow hM_pos.le hn_pos.le] at hrpow_le
                have hp_nonneg : 0 ≤ ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p :=
                  Real.rpow_nonneg (norm_nonneg _) _
                have hq_nonneg : 0 ≤ ‖(c₂ * (n : ℕ)) • y‖ ^ q :=
                  Real.rpow_nonneg (norm_nonneg _) _
                have hr_nonneg' : 0 ≤ ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x +
                    (s : 𝕜) • ((c₂ * (n : ℕ)) • y)‖ ^ r :=
                  Real.rpow_nonneg (norm_nonneg _) _
                rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp_nonneg, abs_of_nonneg hq_nonneg,
                  abs_of_nonneg hr_nonneg']
                calc
                  |θ| * ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ q *
                      ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x + (s : 𝕜) • ((c₂ * (n : ℕ)) • y)‖ ^ r
                    ≤ |θ| * ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ q *
                        (M ^ r * (n : ℝ) ^ r) := by gcongr
                  _ = (|θ| * M ^ r) *
                        ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ q *
                        (n : ℝ) ^ r := by ring
              have h_dom : Tendsto (fun n : ℕ ↦
                  (|θ| * M ^ r) *
                    ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ q *
                    (n : ℝ) ^ r) atTop (nhds 0) := by
                have h_merge : ∀ᶠ n : ℕ in atTop,
                    (|θ| * M ^ r) *
                      ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ q *
                      (n : ℝ) ^ r =
                    ((|θ| * M ^ r) / (‖c₂‖ * ‖y‖) ^ r) *
                      ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ (q + r) := by
                  filter_upwards [eventually_ge_atTop 1] with n hn1
                  have hc₂y : 0 < ‖c₂‖ * ‖y‖ :=
                    mul_pos (norm_pos_iff.mpr hc₂) (norm_pos_iff.mpr hy0)
                  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
                  rw [norm_smul, norm_smul, norm_mul, norm_mul,
                    RCLike.norm_natCast, RCLike.norm_natCast]
                  have hrew : ‖c₂‖ * (n : ℝ) * ‖y‖ = (‖c₂‖ * ‖y‖) * (n : ℝ) := by ring
                  rw [hrew, Real.mul_rpow hc₂y.le hn.le, Real.mul_rpow hc₂y.le hn.le,
                    Real.rpow_add hc₂y, Real.rpow_add hn]
                  have hne : (‖c₂‖ * ‖y‖) ^ r ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc₂y r)
                  field_simp [hne]
                exact (tendsto_rpow_pair hc₁ hc₂ (by linarith) hx0 hy0).congr'
                  (h_merge.mono fun _ h ↦ h.symm)
              rw [tendsto_zero_iff_norm_tendsto_zero]
              simp only [Real.norm_eq_abs]
              exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_dom
                (Eventually.of_forall fun _ ↦ abs_nonneg _) h_ub
          · -- Degenerate collinear cancellation `c₁ • x + s • c₂ • y = 0`:
            -- then `(c₁ * (n + 1)) • x + s • (c₂ * n) • y = c₁ • x` is constant!
            have hcol : c₁ • x + (s : 𝕜) • (c₂ • y) = 0 := by
              by_contra hne
              have hpos : 0 < ‖c₁ • x + (s : 𝕜) • (c₂ • y)‖ := norm_pos_iff.mpr hne
              apply hdep
              refine ⟨‖c₁ • x + (s : 𝕜) • (c₂ • y)‖ / 2, half_pos hpos, ?_⟩
              have h_bound : ∃ N : ℕ, ∀ n ≥ N,
                  ‖c₁ • x‖ ≤ (‖c₁ • x + (s : 𝕜) • (c₂ • y)‖ / 2) * (n : ℝ) := by
                have ht : Tendsto (fun n : ℕ ↦ (‖c₁ • x + (s : 𝕜) • (c₂ • y)‖ / 2) * (n : ℝ))
                    atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hpos)
                obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_ge_atTop ‖c₁ • x‖)
                exact ⟨N, hN⟩
              obtain ⟨N, hN⟩ := h_bound
              filter_upwards [eventually_ge_atTop N] with n hn
              have hsplit : (c₁ * ((n + 1 : ℕ) : 𝕜)) • x + (s : 𝕜) • ((c₂ * (n : ℕ)) • y) =
                  ((n : ℕ) : 𝕜) • (c₁ • x + (s : 𝕜) • (c₂ • y)) + c₁ • x := by
                push_cast
                rw [mul_add, add_smul, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
                have hc1 : c₁ * (n : 𝕜) = (n : 𝕜) * c₁ := mul_comm _ _
                have hc2 : (s : 𝕜) * (c₂ * (n : 𝕜)) = (n : 𝕜) * ((s : 𝕜) * c₂) := by ring
                rw [hc1, hc2, mul_one, mul_assoc]
                abel_nf
              rw [hsplit]
              have hrev_tri : ‖((n : ℕ) : 𝕜) • (c₁ • x + (s : 𝕜) • (c₂ • y))‖ - ‖c₁ • x‖ ≤
                  ‖((n : ℕ) : 𝕜) • (c₁ • x + (s : 𝕜) • (c₂ • y)) + c₁ • x‖ := by
                have := norm_sub_norm_le (((n : ℕ) : 𝕜) • (c₁ • x + (s : 𝕜) • (c₂ • y))) (-(c₁ • x))
                rw [sub_neg_eq_add, norm_neg] at this
                exact this
              rw [norm_smul, RCLike.norm_natCast] at hrev_tri
              have := hN n hn
              linarith
            have hconst : ∀ n : ℕ,
                (c₁ * ((n + 1 : ℕ) : 𝕜)) • x + (s : 𝕜) • ((c₂ * (n : ℕ)) • y) = c₁ • x := by
              intro n
              have hsplit : (c₁ * ((n + 1 : ℕ) : 𝕜)) • x + (s : 𝕜) • ((c₂ * (n : ℕ)) • y) =
                  ((n : ℕ) : 𝕜) • (c₁ • x + (s : 𝕜) • (c₂ • y)) + c₁ • x := by
                push_cast
                rw [mul_add, add_smul, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
                have hc1 : c₁ * (n : 𝕜) = (n : 𝕜) * c₁ := mul_comm _ _
                have hc2 : (s : 𝕜) * (c₂ * (n : 𝕜)) = (n : 𝕜) * ((s : 𝕜) * c₂) := by ring
                rw [hc1, hc2, mul_one, mul_assoc]
                abel_nf
              rw [hsplit, hcol, smul_zero, zero_add]
            simp_rw [hconst]
            have h_pull : ∀ n : ℕ,
                θ * ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(c₂ * (n : ℕ)) • y‖ ^ q * ‖c₁ • x‖ ^ r =
                (θ * ‖c₁ • x‖ ^ r) * ‖(c₁ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p *
                  ‖(c₂ * (n : ℕ)) • y‖ ^ q := by
              intro n
              ring
            simp_rw [h_pull]
            exact tendsto_rpow_pair hc₁ hc₂ hpq hx0 hy0
      have h1 := h_term 1 (Or.inl rfl)
      have h2 := h_term (-1) (Or.inr rfl)
      simp only [RCLike.ofReal_one, one_smul, RCLike.ofReal_neg, neg_one_smul, ← sub_eq_add_neg]
        at h1 h2
      simpa only [add_zero] using h1.add h2
    refine hyperstability_general_linear hE hE_ne hρ hΔ ha hb hA hB C (α₀ := α₀)
      (fun x hx hx0 ↦ h_pair a⁻¹ (-b⁻¹) (inv_ne_zero ha) (neg_ne_zero.mpr (inv_ne_zero hb))
        x hx hx0 x hx hx0)
      (fun x _ hx0 y _ hy0 ↦ ?_) hφ₁
    have h_same : ∀ (s : ℝ), s = 1 ∨ s = -1 →
        Tendsto (fun n : ℕ ↦
          θ * ‖(n : 𝕜) • x‖ ^ p * ‖(n : 𝕜) • y‖ ^ q * ‖(n : 𝕜) • x + (s : 𝕜) • ((n : 𝕜) • y)‖ ^ r)
          atTop (nhds 0) := by
      intro s hs
      have h_eq : ∀ n : ℕ, 1 ≤ n →
          θ * ‖(n : 𝕜) • x‖ ^ p * ‖(n : 𝕜) • y‖ ^ q * ‖(n : 𝕜) • x + (s : 𝕜) • ((n : 𝕜) • y)‖ ^ r =
            (θ * ‖x‖ ^ p * ‖y‖ ^ q * ‖x + (s : 𝕜) • y‖ ^ r) * (n : ℝ) ^ (p + q + r) := by
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hvec : (n : 𝕜) • x + (s : 𝕜) • ((n : 𝕜) • y) = (n : 𝕜) • (x + (s : 𝕜) • y) := by
          rw [smul_add, smul_smul, smul_smul, mul_comm (s : 𝕜)]
        rw [hvec, norm_smul, norm_smul, norm_smul, RCLike.norm_natCast,
          Real.mul_rpow hn_pos.le (norm_nonneg x), Real.mul_rpow hn_pos.le (norm_nonneg y),
          Real.mul_rpow hn_pos.le (norm_nonneg _), Real.rpow_add hn_pos, Real.rpow_add hn_pos]
        ring
      have hcomp := (tendsto_rpow_neg_atTop (neg_pos.mpr hpqr)).comp tendsto_natCast_atTop_atTop
      simp only [Function.comp_def, neg_neg] at hcomp
      have hmul : Tendsto (fun n : ℕ ↦
          (θ * ‖x‖ ^ p * ‖y‖ ^ q * ‖x + (s : 𝕜) • y‖ ^ r) * (n : ℝ) ^ (p + q + r))
          atTop (nhds 0) := by
        simpa only [mul_zero] using hcomp.const_mul (θ * ‖x‖ ^ p * ‖y‖ ^ q * ‖x + (s : 𝕜) • y‖ ^ r)
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (h_eq n hn).symm
    have h1 := h_same 1 (Or.inl rfl)
    have h2 := h_same (-1) (Or.inr rfl)
    simp only [RCLike.ofReal_one, one_smul, RCLike.ofReal_neg, neg_one_smul, ← sub_eq_add_neg]
      at h1 h2
    have hsum := h1.add h2
    simp only [add_zero] at hsum
    refine hsum.congr fun n ↦ ?_
    ring
  · refine hyperstability_general_linear hE hE_ne hρ hΔ ha hb hA hB C (α₀ := α₀)
      (fun x _ hx0 ↦ tendsto_rpow_pair (inv_ne_zero ha) (neg_ne_zero.mpr (inv_ne_zero hb))
        hpq hx0 hx0)
      (fun x _ hx0 y _ hy0 ↦ ?_) hφ₂
    have h_eq : ∀ n : ℕ, 1 ≤ n →
        θ * ‖(n : 𝕜) • x‖ ^ p * ‖(n : 𝕜) • y‖ ^ q =
          (θ * ‖x‖ ^ p * ‖y‖ ^ q) * (n : ℝ) ^ (p + q) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [norm_smul, norm_smul, RCLike.norm_natCast, Real.mul_rpow hn_pos.le (norm_nonneg x),
        Real.mul_rpow hn_pos.le (norm_nonneg y), Real.rpow_add hn_pos]
      ring
    have hcomp := (tendsto_rpow_neg_atTop (neg_pos.mpr hpq)).comp tendsto_natCast_atTop_atTop
    simp only [Function.comp_def, neg_neg] at hcomp
    have hmul : Tendsto (fun n : ℕ ↦ (θ * ‖x‖ ^ p * ‖y‖ ^ q) * (n : ℝ) ^ (p + q))
        atTop (nhds 0) := by
      simpa only [mul_zero] using hcomp.const_mul (θ * ‖x‖ ^ p * ‖y‖ ^ q)
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (h_eq n hn).symm
  · refine hyperstability_general_linear hE hE_ne hρ hΔ ha hb hA hB C (α₀ := α₀)
      (fun x _ hx0 ↦ ?_) (fun x _ hx0 y _ hy0 ↦ ?_) hφ₃
    · have ht1 : Tendsto (fun n : ℕ ↦
          θ * ‖(a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ p * ‖(-b⁻¹ * (n : ℕ)) • x‖ ^ (0 : ℝ))
          atTop (nhds 0) :=
        tendsto_rpow_pair (inv_ne_zero ha) (neg_ne_zero.mpr (inv_ne_zero hb))
          (by linarith) hx0 hx0
      have ht2 : Tendsto (fun n : ℕ ↦
          θ' * ‖(a⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x‖ ^ (0 : ℝ) * ‖(-b⁻¹ * (n : ℕ)) • x‖ ^ q)
          atTop (nhds 0) :=
        tendsto_rpow_pair (inv_ne_zero ha) (neg_ne_zero.mpr (inv_ne_zero hb))
          (by linarith) hx0 hx0
      simp only [Real.rpow_zero, mul_one] at ht1 ht2
      simpa only [add_zero] using ht1.add ht2
    · have ht1 : Tendsto (fun n : ℕ ↦ θ * ‖(n : 𝕜) • x‖ ^ p) atTop (nhds 0) := by
        have h_eq : ∀ n : ℕ, θ * ‖(n : 𝕜) • x‖ ^ p = (θ * ‖x‖ ^ p) * (n : ℝ) ^ p := by
          intro n
          rw [norm_smul, RCLike.norm_natCast, Real.mul_rpow (Nat.cast_nonneg n) (norm_nonneg x)]
          ring
        simp_rw [h_eq]
        have hcomp := (tendsto_rpow_neg_atTop (neg_pos.mpr hp)).comp tendsto_natCast_atTop_atTop
        simp only [Function.comp_def, neg_neg] at hcomp
        simpa only [mul_zero] using hcomp.const_mul (θ * ‖x‖ ^ p)
      have ht2 : Tendsto (fun n : ℕ ↦ θ' * ‖(n : 𝕜) • y‖ ^ q) atTop (nhds 0) := by
        have h_eq : ∀ n : ℕ, θ' * ‖(n : 𝕜) • y‖ ^ q = (θ' * ‖y‖ ^ q) * (n : ℝ) ^ q := by
          intro n
          rw [norm_smul, RCLike.norm_natCast, Real.mul_rpow (Nat.cast_nonneg n) (norm_nonneg y)]
          ring
        simp_rw [h_eq]
        have hcomp := (tendsto_rpow_neg_atTop (neg_pos.mpr hq)).comp tendsto_natCast_atTop_atTop
        simp only [Function.comp_def, neg_neg] at hcomp
        simpa only [mul_zero] using hcomp.const_mul (θ' * ‖y‖ ^ q)
      simpa only [add_zero] using ht1.add ht2

/-- **Remark 2(i)** (line 403 of `arXiv:2410.09082`): specialization `a = b = 1`, `A = B = 1`,
`C = 0` yielding hyperstability of the Cauchy additive equation `φ (x + y) = φ x + φ y` on all
of `E` (when `∃ w ∈ E, w ≠ 0`). -/
theorem hyperstability_additive {𝕜 𝕜' X Y : Type*} [RCLike 𝕜] [RCLike 𝕜']
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] {E : Set X}
    (hE : IsSymmetricLinearClosed 𝕜 E) (hE_ne : ∃ w ∈ E, w ≠ 0) {ρ : Y → ℝ}
    (hρ : IsConvexModular 𝕜' ρ) {τ : ℝ} (hΔ : HasDeltaCondition 𝕜' ρ 2 τ) {α₀ : ℝ}
    {α : X → X → ℝ}
    (hα₁ : ∀ x ∈ E, x ≠ 0 →
      Tendsto (fun n : ℕ ↦ α (((n + 1 : ℕ) : 𝕜) • x) ((-((n : ℕ) : 𝕜)) • x)) atTop (nhds 0))
    (hα₂ : ∀ x ∈ E, x ≠ 0 → ∀ y ∈ E, y ≠ 0 →
      Tendsto (fun n : ℕ ↦ α ((n : 𝕜) • x) ((n : 𝕜) • y)) atTop (nhds 0))
    {φ : X → Y}
    (hφ : ∀ x ∈ E, α₀ ≤ ‖x‖ → ∀ y ∈ E, α₀ ≤ ‖y‖ → ρ (φ (x + y) - φ x - φ y) ≤ α x y) :
    ∀ x ∈ E, ∀ y ∈ E, φ (x + y) = φ x + φ y := by
  have h := (hyperstability_general_linear hE hE_ne hρ hΔ (a := (1 : 𝕜)) (b := (1 : 𝕜))
    one_ne_zero one_ne_zero (A := 1) (B := 1) (by norm_num) (by norm_num) (0 : Y) (α₀ := α₀)
    (fun x hx hx0 ↦ by simpa only [inv_one, one_mul, neg_one_mul] using hα₁ x hx hx0) hα₂
    (by
      intro x hx hnx y hy hny
      simpa only [generalLinearDefect, one_smul, RCLike.ofReal_one, sub_zero] using
        hφ x hx hnx y hy hny)).1
  intro x hx y hy
  simpa only [one_smul, RCLike.ofReal_one, add_zero] using h x hx y hy

/-- **Remark 2(ii)** (line 408 of `arXiv:2410.09082`): specialization `a = b = 1/2`, `A = B = 1/2`,
`C = 0` yielding hyperstability of the Jensen functional equation
`φ ((1 / 2 : 𝕜) • (x + y)) = ((1 / 2 : ℝ) : 𝕜') • φ x + ((1 / 2 : ℝ) : 𝕜') • φ y` on all of
`E` (when `∃ w ∈ E, w ≠ 0`). -/
theorem hyperstability_jensen {𝕜 𝕜' X Y : Type*} [RCLike 𝕜] [RCLike 𝕜']
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] {E : Set X}
    (hE : IsSymmetricLinearClosed 𝕜 E) (hE_ne : ∃ w ∈ E, w ≠ 0) {ρ : Y → ℝ}
    (hρ : IsConvexModular 𝕜' ρ) {τ : ℝ} (hΔ : HasDeltaCondition 𝕜' ρ 2 τ) {α₀ : ℝ}
    {α : X → X → ℝ}
    (hα₁ : ∀ x ∈ E, x ≠ 0 →
      Tendsto (fun n : ℕ ↦ α (((1 / 2 : 𝕜)⁻¹ * ((n + 1 : ℕ) : 𝕜)) • x)
        ((-(1 / 2 : 𝕜)⁻¹ * (n : ℕ)) • x)) atTop (nhds 0))
    (hα₂ : ∀ x ∈ E, x ≠ 0 → ∀ y ∈ E, y ≠ 0 →
      Tendsto (fun n : ℕ ↦ α ((n : 𝕜) • x) ((n : 𝕜) • y)) atTop (nhds 0))
    {φ : X → Y}
    (hφ : ∀ x ∈ E, α₀ ≤ ‖x‖ → ∀ y ∈ E, α₀ ≤ ‖y‖ →
      ρ (φ ((1 / 2 : 𝕜) • (x + y)) - ((1 / 2 : ℝ) : 𝕜') • φ x - ((1 / 2 : ℝ) : 𝕜') • φ y) ≤
        α x y) :
    ∀ x ∈ E, ∀ y ∈ E,
      φ ((1 / 2 : 𝕜) • (x + y)) = ((1 / 2 : ℝ) : 𝕜') • φ x + ((1 / 2 : ℝ) : 𝕜') • φ y := by
  have hhalf : (1 / 2 : 𝕜) ≠ 0 := by norm_num
  have h := (hyperstability_general_linear hE hE_ne hρ hΔ (a := (1 / 2 : 𝕜)) (b := (1 / 2 : 𝕜))
    hhalf hhalf (A := 1 / 2) (B := 1 / 2) (by norm_num) (by norm_num) (0 : Y) (α₀ := α₀)
    (fun x hx hx0 ↦ by simpa only [neg_one_mul] using hα₁ x hx hx0)
    hα₂
    (by
      intro x hx hnx y hy hny
      simpa only [generalLinearDefect, ← smul_add, sub_zero] using hφ x hx hnx y hy hny)).1
  intro x hx y hy
  simpa only [← smul_add, add_zero] using h x hx y hy

end GeneralLinearHyperstability

end Papers.arxiv_2410_09082
