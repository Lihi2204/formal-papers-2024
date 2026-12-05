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

/-!
# Hyperstability of the Quadratic Functional Equation in Modular Spaces

Formalization of Section 2 (`\label{th2}` and its power-product corollary) of Baza, Rossafi, and
Mouniane (`arXiv:2410.09082`), establishing hyperstability of the quadratic functional equation
$$\varphi(x + y) + \varphi(x - y) = 2\varphi(x) + 2\varphi(y)$$
in convex modular spaces satisfying the $\Delta_2$-condition.

## Main declarations

* `Papers.arxiv_2410_09082.IsQuadraticOn`, `Papers.arxiv_2410_09082.quadraticDefect`:
  predicate asserting that `φ : X → Y` satisfies the quadratic functional equation on `E ⊆ X`
  and the corresponding quadratic difference operator.
* `Papers.arxiv_2410_09082.hyperstability_quadratic`: Theorem 1 of
  `arXiv:2410.09082`, proving that any mapping `φ : X → Y` satisfying
  `ρ (φ (x + y) + φ (x - y) - 2 • φ x - 2 • φ y) ≤ α x y` on `E × E` with
  `α x (n • x) → 0` and `α (n • x) (n • y) → 0` is quadratic on `E`.
* `Papers.arxiv_2410_09082.hyperstability_quadratic_rpow`: Corollary 1 of `arXiv:2410.09082`,
  specializing Theorem 1 to control functions `θ * ‖x‖ ^ p * ‖y‖ ^ q` with `θ ≥ 0` and `p + q < 0`.

## Source correspondence

* `Paper_HyperStability_of_some_Eq_Mod_Spa.tex` (`arXiv:2410.09082`):
  - Equation `\eqref{eqquad}` (line 118): `IsQuadraticOn`, `quadraticDefect`.
  - Theorem 1 (`\label{th2}`, lines 179–265): `hyperstability_quadratic`.
  - Corollary 1 (lines 266–283): `hyperstability_quadratic_rpow`.

## Formalization Notes

* In Corollary 1 (`\label{eqc1}`, lines 266–272), the source states the bound
  `ρ (φ (x + y) + φ (x - y) - 2 φ x - 2 φ y) ≤ θ ‖x‖^p ‖y‖^q` (`p + q < 0`) "for all `x, y ∈ E`"
  without excluding `0`, even though `p < 0` or `q < 0` makes `‖0‖^p` or `‖0‖^q` undefined
  (and equal to `0` by totalization in Lean), and without assuming `E ≠ {0}` (when `E = {0}`,
  `E \ {0} = ∅` makes the bound vacuous for `φ 0 ≠ 0`). We state `hyperstability_quadratic_rpow`
  under `x, y ∈ E \ {0}` and `∃ w ∈ E, w ≠ 0`, and handle both `q < 0` and the symmetric case
  `p < 0 ≤ q` (noted only as "Assume that `q < 0`" in line 274). See
  `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Finset Function Set
open NormedSpace
open scoped Topology

namespace Papers.arxiv_2410_09082

section QuadraticDefs

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- The quadratic functional equation defect
`φ (x + y) + φ (x - y) - 2 • φ x - 2 • φ y`. -/
def quadraticDefect (φ : X → Y) (x y : X) : Y :=
  φ (x + y) + φ (x - y) - (2 : ℕ) • φ x - (2 : ℕ) • φ y

/-- Definitional unfolding of `quadraticDefect`. -/
theorem quadraticDefect_def (φ : X → Y) (x y : X) :
    quadraticDefect φ x y = φ (x + y) + φ (x - y) - (2 : ℕ) • φ x - (2 : ℕ) • φ y :=
  rfl

/-- Predicate asserting that `φ : X → Y` is quadratic on `E ⊆ X`, i.e.
`φ (x + y) + φ (x - y) = 2 • φ x + 2 • φ y` for all `x, y ∈ E`. -/
def IsQuadraticOn (E : Set X) (φ : X → Y) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, φ (x + y) + φ (x - y) = (2 : ℕ) • φ x + (2 : ℕ) • φ y

/-- Definitional unfolding of `IsQuadraticOn`. -/
theorem isQuadraticOn_def (E : Set X) (φ : X → Y) :
    IsQuadraticOn E φ =
      (∀ x ∈ E, ∀ y ∈ E, φ (x + y) + φ (x - y) = (2 : ℕ) • φ x + (2 : ℕ) • φ y) :=
  rfl

theorem isQuadraticOn_iff_quadraticDefect_eq_zero (E : Set X) (φ : X → Y) :
    IsQuadraticOn E φ ↔ ∀ x ∈ E, ∀ y ∈ E, quadraticDefect φ x y = 0 := by
  refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · rw [quadraticDefect_def, h x hx y hy]
    abel
  · have hd := h x hx y hy
    rw [quadraticDefect_def, sub_eq_zero, sub_eq_iff_eq_add] at hd
    rw [hd, add_comm]

end QuadraticDefs

section QuadraticHyperstability

private noncomputable def quadApprox {𝕜' X Y : Type*} [RCLike 𝕜'] [AddCommGroup X] [AddCommGroup Y]
    [Module 𝕜' Y] (φ : X → Y) (n : ℕ) (x : X) : Y :=
  ((1 / 2 : ℝ) : 𝕜') • φ ((n + 1) • x) + ((1 / 2 : ℝ) : 𝕜') • φ ((1 - (n : ℤ)) • x) - φ (n • x)

private lemma half_smul_two_nsmul {𝕜' Y : Type*} [RCLike 𝕜'] [AddCommGroup Y] [Module 𝕜' Y]
    (z : Y) : ((1 / 2 : ℝ) : 𝕜') • ((2 : ℕ) • z) = z := by
  rw [← Nat.cast_smul_eq_nsmul 𝕜' 2 z, smul_smul]
  have h1 : ((1 / 2 : ℝ) : 𝕜') * ((2 : ℕ) : 𝕜') = 1 := by
    rw [Nat.cast_ofNat, RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_ofNat]
    norm_num
  rw [h1, one_smul]

private lemma quadApprox_sub_self {𝕜' X Y : Type*} [RCLike 𝕜'] [AddCommGroup X] [AddCommGroup Y]
    [Module 𝕜' Y] (φ : X → Y) (n : ℕ) (x : X) :
    quadApprox (𝕜' := 𝕜') φ n x - φ x = ((1 / 2 : ℝ) : 𝕜') • quadraticDefect φ x (n • x) := by
  have hx1 : x + n • x = (n + 1) • x := by
    rw [add_nsmul, one_nsmul, add_comm]
  have hx2 : x - n • x = (1 - (n : ℤ)) • x := by
    rw [sub_smul, one_zsmul, natCast_zsmul]
  dsimp only [quadApprox, quadraticDefect]
  rw [hx1, hx2, smul_sub, smul_sub, smul_add, half_smul_two_nsmul, half_smul_two_nsmul]
  abel

private lemma quadraticDefect_quadApprox {𝕜' X Y : Type*} [RCLike 𝕜'] [AddCommGroup X]
    [AddCommGroup Y] [Module 𝕜' Y] (φ : X → Y) (n : ℕ) (x y : X) :
    quadraticDefect (quadApprox (𝕜' := 𝕜') φ n) x y =
      ((1 / 2 : ℝ) : 𝕜') • quadraticDefect φ ((n + 1) • x) ((n + 1) • y) +
      ((1 / 2 : ℝ) : 𝕜') • quadraticDefect φ ((1 - (n : ℤ)) • x) ((1 - (n : ℤ)) • y) -
      quadraticDefect φ (n • x) (n • y) := by
  dsimp only [quadraticDefect, quadApprox]
  rw [nsmul_add x y (n + 1), nsmul_sub x y (n + 1),
    zsmul_add x y (1 - (n : ℤ)), zsmul_sub x y (1 - (n : ℤ)),
    nsmul_add x y n, nsmul_sub x y n]
  simp only [← Nat.cast_smul_eq_nsmul 𝕜' 2, smul_add, smul_sub, smul_smul]
  module

private lemma one_seventh_quadraticDefect_split {𝕜' X Y : Type*} [RCLike 𝕜'] [AddCommGroup X]
    [AddCommGroup Y] [Module 𝕜' Y] (φ : X → Y) (n : ℕ) (x y : X) :
    ((1 / 7 : ℝ) : 𝕜') • quadraticDefect φ x y =
      ((1 / 7 : ℝ) : 𝕜') • (φ (x + y) - quadApprox (𝕜' := 𝕜') φ n (x + y)) +
      ((1 / 7 : ℝ) : 𝕜') • (φ (x - y) - quadApprox (𝕜' := 𝕜') φ n (x - y)) +
      ((2 / 7 : ℝ) : 𝕜') • (quadApprox (𝕜' := 𝕜') φ n x - φ x) +
      ((2 / 7 : ℝ) : 𝕜') • (quadApprox (𝕜' := 𝕜') φ n y - φ y) +
      ((1 / 7 : ℝ) : 𝕜') • quadraticDefect (quadApprox (𝕜' := 𝕜') φ n) x y := by
  have h_ident : quadraticDefect φ x y =
      (φ (x + y) - quadApprox (𝕜' := 𝕜') φ n (x + y)) +
      (φ (x - y) - quadApprox (𝕜' := 𝕜') φ n (x - y)) +
      (2 : ℕ) • (quadApprox (𝕜' := 𝕜') φ n x - φ x) +
      (2 : ℕ) • (quadApprox (𝕜' := 𝕜') φ n y - φ y) +
      quadraticDefect (quadApprox (𝕜' := 𝕜') φ n) x y := by
    dsimp only [quadraticDefect]
    abel
  have h2_scale : ∀ z : Y, ((1 / 7 : ℝ) : 𝕜') • ((2 : ℕ) • z) = ((2 / 7 : ℝ) : 𝕜') • z := by
    intro z
    rw [← Nat.cast_smul_eq_nsmul 𝕜' 2 z, smul_smul]
    congr 1
    rw [Nat.cast_ofNat, RCLike.ofReal_div, RCLike.ofReal_div, RCLike.ofReal_one,
      RCLike.ofReal_ofNat, RCLike.ofReal_ofNat]
    ring
  rw [h_ident, smul_add, smul_add, smul_add, smul_add, h2_scale, h2_scale]

private lemma quadratic_pointwise_step {𝕜' X Y : Type*} [RCLike 𝕜'] [AddCommGroup X]
    [AddCommGroup Y] [Module 𝕜' Y] {ρ : Y → ℝ} (hρ : IsConvexModular 𝕜' ρ) {τ : ℝ}
    (hΔ : HasDeltaCondition 𝕜' ρ 2 τ) {α : X → X → ℝ} {φ : X → Y} {x y : X}
    (hS_add : Tendsto (fun n : ℕ ↦ ρ (quadApprox (𝕜' := 𝕜') φ n (x + y) - φ (x + y)))
      atTop (nhds 0))
    (hS_sub : Tendsto (fun n : ℕ ↦ ρ (quadApprox (𝕜' := 𝕜') φ n (x - y) - φ (x - y)))
      atTop (nhds 0))
    (hS_x : Tendsto (fun n : ℕ ↦ ρ (quadApprox (𝕜' := 𝕜') φ n x - φ x)) atTop (nhds 0))
    (hS_y : Tendsto (fun n : ℕ ↦ ρ (quadApprox (𝕜' := 𝕜') φ n y - φ y)) atTop (nhds 0))
    (hα_succ : Tendsto (fun n : ℕ ↦ α ((n + 1) • x) ((n + 1) • y)) atTop (nhds 0))
    (hα_pred : Tendsto (fun n : ℕ ↦ α ((n - 1) • (-x)) ((n - 1) • (-y))) atTop (nhds 0))
    (hα_diag : Tendsto (fun n : ℕ ↦ α (n • x) (n • y)) atTop (nhds 0))
    (hev_bound : ∀ᶠ n : ℕ in atTop,
      ρ (quadraticDefect φ ((n + 1) • x) ((n + 1) • y)) ≤ α ((n + 1) • x) ((n + 1) • y) ∧
      ρ (quadraticDefect φ ((n - 1) • (-x)) ((n - 1) • (-y))) ≤
        α ((n - 1) • (-x)) ((n - 1) • (-y)) ∧
      ρ (quadraticDefect φ (n • x) (n • y)) ≤ α (n • x) (n • y)) :
    quadraticDefect φ x y = 0 := by
  have h_rem_bound : ∀ᶠ n : ℕ in atTop,
      ρ (quadraticDefect (quadApprox (𝕜' := 𝕜') φ n) x y) ≤
        (1 / 2) * α ((n + 1) • x) ((n + 1) • y) +
        (τ / 4) * α ((n - 1) • (-x)) ((n - 1) • (-y)) +
        (τ ^ 2 / 4) * α (n • x) (n • y) := by
    filter_upwards [eventually_ge_atTop 1, hev_bound] with n hn ⟨hD₁_le, hD₂_le, hD₃_le⟩
    rw [quadraticDefect_quadApprox]
    set D₁ : Y := quadraticDefect φ ((n + 1) • x) ((n + 1) • y)
    set D₂ : Y := quadraticDefect φ ((1 - (n : ℤ)) • x) ((1 - (n : ℤ)) • y)
    set D₃ : Y := quadraticDefect φ (n • x) (n • y)
    have hsplit_rem' : ((1 / 2 : ℝ) : 𝕜') • D₁ + ((1 / 2 : ℝ) : 𝕜') • D₂ - D₃ =
        ((1 / 2 : ℝ) : 𝕜') • D₁ +
          ((1 / 2 : ℝ) : 𝕜') • ((2 : 𝕜') • (((1 / 2 : ℝ) : 𝕜') • D₂ +
            ((1 / 2 : ℝ) : 𝕜') • ((-2 : 𝕜') • D₃))) := by
      simp only [smul_add, smul_smul]
      have hc1 : ((1 / 2 : ℝ) : 𝕜') * ((2 : 𝕜') * ((1 / 2 : ℝ) : 𝕜')) = ((1 / 2 : ℝ) : 𝕜') := by
        rw [RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_ofNat]
        norm_num
      have hc2 : ((1 / 2 : ℝ) : 𝕜') * ((2 : 𝕜') * (((1 / 2 : ℝ) : 𝕜') * (-2 : 𝕜'))) = -1 := by
        rw [RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_ofNat]
        norm_num
      rw [hc1, hc2, neg_one_smul, ← sub_eq_add_neg, add_sub_assoc]
    have hD₃_mem : MemModularSpace 𝕜' ρ D₃ := hρ.memModularSpace _
    have h_inner_mem : MemModularSpace 𝕜' ρ
        (((1 / 2 : ℝ) : 𝕜') • D₂ + ((1 / 2 : ℝ) : 𝕜') • ((-2 : 𝕜') • D₃)) :=
      hρ.memModularSpace _
    have hstep1 : ρ (((1 / 2 : ℝ) : 𝕜') • D₁ + ((1 / 2 : ℝ) : 𝕜') • D₂ - D₃) ≤
        (1 / 2) * ρ D₁ + (1 / 2) * ρ ((2 : 𝕜') • (((1 / 2 : ℝ) : 𝕜') • D₂ +
          ((1 / 2 : ℝ) : 𝕜') • ((-2 : 𝕜') • D₃))) := by
      rw [hsplit_rem']
      exact hρ.convex_comb_le (by norm_num) (by norm_num) (by norm_num) _ _
    have hstep2 : ρ ((2 : 𝕜') • (((1 / 2 : ℝ) : 𝕜') • D₂ +
        ((1 / 2 : ℝ) : 𝕜') • ((-2 : 𝕜') • D₃))) ≤
        τ * ((1 / 2) * ρ D₂ + (1 / 2) * ρ ((-2 : 𝕜') • D₃)) := by
      have hΔ' : ρ (((2 : ℝ) : 𝕜') • (((1 / 2 : ℝ) : 𝕜') • D₂ +
          ((1 / 2 : ℝ) : 𝕜') • ((-2 : 𝕜') • D₃))) ≤
          τ * ρ (((1 / 2 : ℝ) : 𝕜') • D₂ + ((1 / 2 : ℝ) : 𝕜') • ((-2 : 𝕜') • D₃)) :=
        hΔ.le h_inner_mem
      rw [RCLike.ofReal_ofNat] at hΔ'
      exact hΔ'.trans (mul_le_mul_of_nonneg_left
        (hρ.convex_comb_le (by norm_num) (by norm_num) (by norm_num) _ _) hΔ.tau_pos.le)
    have hstep3 : ρ ((-2 : 𝕜') • D₃) ≤ τ * ρ D₃ := by
      have hneg2 : (-2 : 𝕜') • D₃ = (-1 : 𝕜') • (((2 : ℝ) : 𝕜') • D₃) := by
        rw [smul_smul, RCLike.ofReal_ofNat]
        ring_nf
      rw [hneg2, hρ.toIsModular.smul_of_norm_eq_one (by simp)]
      exact hΔ.le hD₃_mem
    have hD₂_eq : D₂ = quadraticDefect φ ((n - 1) • (-x)) ((n - 1) • (-y)) := by
      have hshift : ∀ z : X, (1 - (n : ℤ)) • z = (n - 1) • (-z) := by
        intro z
        rw [← Nat.cast_smul_eq_nsmul ℤ (n - 1) (-z), smul_neg, ← neg_smul, Int.ofNat_sub hn]
        congr 1
        simp only [Nat.cast_one]
        ring
      dsimp only [D₂]
      rw [hshift x, hshift y]
    have hD₂_le' : ρ D₂ ≤ α ((n - 1) • (-x)) ((n - 1) • (-y)) := by
      rw [hD₂_eq]
      exact hD₂_le
    have hτ_pos := hΔ.tau_pos
    calc
      ρ (((1 / 2 : ℝ) : 𝕜') • D₁ + ((1 / 2 : ℝ) : 𝕜') • D₂ - D₃)
        ≤ (1 / 2) * ρ D₁ + (1 / 2) * (τ * ((1 / 2) * ρ D₂ + (1 / 2) * (τ * ρ D₃))) := by
          nlinarith
      _ ≤ (1 / 2) * α ((n + 1) • x) ((n + 1) • y) +
            (τ / 4) * α ((n - 1) • (-x)) ((n - 1) • (-y)) +
            (τ ^ 2 / 4) * α (n • x) (n • y) := by
          nlinarith
  have h_rem_tendsto :
      Tendsto (fun n : ℕ ↦ ρ (quadraticDefect (quadApprox (𝕜' := 𝕜') φ n) x y)) atTop (nhds 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦ (1 / 2) * α ((n + 1) • x) ((n + 1) • y)) atTop (nhds 0) := by
      simpa only [mul_zero] using hα_succ.const_mul (1 / 2 : ℝ)
    have ht2 : Tendsto (fun n : ℕ ↦ (τ / 4) * α ((n - 1) • (-x)) ((n - 1) • (-y))) atTop
        (nhds 0) := by
      simpa only [mul_zero] using hα_pred.const_mul (τ / 4 : ℝ)
    have ht3 : Tendsto (fun n : ℕ ↦ (τ ^ 2 / 4) * α (n • x) (n • y)) atTop (nhds 0) := by
      simpa only [mul_zero] using hα_diag.const_mul (τ ^ 2 / 4 : ℝ)
    have hsum : Tendsto (fun n : ℕ ↦
        (1 / 2) * α ((n + 1) • x) ((n + 1) • y) +
        (τ / 4) * α ((n - 1) • (-x)) ((n - 1) • (-y)) +
        (τ ^ 2 / 4) * α (n • x) (n • y)) atTop (nhds 0) := by
      simpa only [add_zero] using (ht1.add ht2).add ht3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ hρ.nonneg _) h_rem_bound
  have h_seven : Tendsto
      (fun _ : ℕ ↦ ρ (((1 / 7 : ℝ) : 𝕜') • quadraticDefect φ x y)) atTop (nhds 0) := by
    have h_upper : Tendsto (fun n : ℕ ↦
        (1 / 7) * ρ (φ (x + y) - quadApprox (𝕜' := 𝕜') φ n (x + y)) +
        (1 / 7) * ρ (φ (x - y) - quadApprox (𝕜' := 𝕜') φ n (x - y)) +
        (2 / 7) * ρ (quadApprox (𝕜' := 𝕜') φ n x - φ x) +
        (2 / 7) * ρ (quadApprox (𝕜' := 𝕜') φ n y - φ y) +
        (1 / 7) * ρ (quadraticDefect (quadApprox (𝕜' := 𝕜') φ n) x y)) atTop (nhds 0) := by
      have ha1 : Tendsto (fun n : ℕ ↦
          (1 / 7) * ρ (φ (x + y) - quadApprox (𝕜' := 𝕜') φ n (x + y))) atTop (nhds 0) := by
        simp_rw [hρ.sub_rev (φ (x + y)) _]
        simpa only [mul_zero] using hS_add.const_mul (1 / 7 : ℝ)
      have ha2 : Tendsto (fun n : ℕ ↦
          (1 / 7) * ρ (φ (x - y) - quadApprox (𝕜' := 𝕜') φ n (x - y))) atTop (nhds 0) := by
        simp_rw [hρ.sub_rev (φ (x - y)) _]
        simpa only [mul_zero] using hS_sub.const_mul (1 / 7 : ℝ)
      have ha3 : Tendsto (fun n : ℕ ↦
          (2 / 7) * ρ (quadApprox (𝕜' := 𝕜') φ n x - φ x)) atTop (nhds 0) := by
        simpa only [mul_zero] using hS_x.const_mul (2 / 7 : ℝ)
      have ha4 : Tendsto (fun n : ℕ ↦
          (2 / 7) * ρ (quadApprox (𝕜' := 𝕜') φ n y - φ y)) atTop (nhds 0) := by
        simpa only [mul_zero] using hS_y.const_mul (2 / 7 : ℝ)
      have ha5 : Tendsto (fun n : ℕ ↦
          (1 / 7) * ρ (quadraticDefect (quadApprox (𝕜' := 𝕜') φ n) x y)) atTop (nhds 0) := by
        simpa only [mul_zero] using h_rem_tendsto.const_mul (1 / 7 : ℝ)
      simpa only [add_zero] using (((ha1.add ha2).add ha3).add ha4).add ha5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
      (fun _ ↦ hρ.nonneg _) (fun n ↦ ?_)
    rw [one_seventh_quadraticDefect_split φ n x y]
    set A₁ := ((1 / 7 : ℝ) : 𝕜') • (φ (x + y) - quadApprox (𝕜' := 𝕜') φ n (x + y))
    set A₂ := ((1 / 7 : ℝ) : 𝕜') • (φ (x - y) - quadApprox (𝕜' := 𝕜') φ n (x - y))
    set A₃ := ((2 / 7 : ℝ) : 𝕜') • (quadApprox (𝕜' := 𝕜') φ n x - φ x)
    set A₄ := ((2 / 7 : ℝ) : 𝕜') • (quadApprox (𝕜' := 𝕜') φ n y - φ y)
    have h12 : A₁ + A₂ = ((2 / 7 : ℝ) : 𝕜') •
        (((1 / 2 : ℝ) : 𝕜') • (φ (x + y) - quadApprox (𝕜' := 𝕜') φ n (x + y)) +
         ((1 / 2 : ℝ) : 𝕜') • (φ (x - y) - quadApprox (𝕜' := 𝕜') φ n (x - y))) := by
      dsimp only [A₁, A₂]
      rw [smul_add, smul_smul, smul_smul, ← RCLike.ofReal_mul]
      congr 1
      · congr 1
        norm_num
      · congr 1
        norm_num
    have h34 : A₃ + A₄ = ((4 / 7 : ℝ) : 𝕜') •
        (((1 / 2 : ℝ) : 𝕜') • (quadApprox (𝕜' := 𝕜') φ n x - φ x) +
         ((1 / 2 : ℝ) : 𝕜') • (quadApprox (𝕜' := 𝕜') φ n y - φ y)) := by
      dsimp only [A₃, A₄]
      rw [smul_add, smul_smul, smul_smul, ← RCLike.ofReal_mul]
      congr 1
      · congr 1
        norm_num
      · congr 1
        norm_num
    have h1234 : A₁ + A₂ + A₃ + A₄ = ((6 / 7 : ℝ) : 𝕜') •
        (((1 / 3 : ℝ) : 𝕜') •
          (((1 / 2 : ℝ) : 𝕜') • (φ (x + y) - quadApprox (𝕜' := 𝕜') φ n (x + y)) +
           ((1 / 2 : ℝ) : 𝕜') • (φ (x - y) - quadApprox (𝕜' := 𝕜') φ n (x - y))) +
         ((2 / 3 : ℝ) : 𝕜') •
          (((1 / 2 : ℝ) : 𝕜') • (quadApprox (𝕜' := 𝕜') φ n x - φ x) +
           ((1 / 2 : ℝ) : 𝕜') • (quadApprox (𝕜' := 𝕜') φ n y - φ y))) := by
      have hassoc : A₁ + A₂ + A₃ + A₄ = (A₁ + A₂) + (A₃ + A₄) := by abel
      rw [hassoc, h12, h34]
      simp only [smul_add, smul_smul, ← RCLike.ofReal_mul]
      congr 1
      · congr 1
        · congr 1
          norm_num
        · congr 1
          norm_num
      · congr 1
        · congr 1
          norm_num
        · congr 1
          norm_num
    rw [h1234]
    have c1 := hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 6 / 7) (by norm_num : (0 : ℝ) ≤ 1 / 7)
      (by norm_num)
      (((1 / 3 : ℝ) : 𝕜') •
        (((1 / 2 : ℝ) : 𝕜') • (φ (x + y) - quadApprox (𝕜' := 𝕜') φ n (x + y)) +
         ((1 / 2 : ℝ) : 𝕜') • (φ (x - y) - quadApprox (𝕜' := 𝕜') φ n (x - y))) +
       ((2 / 3 : ℝ) : 𝕜') •
        (((1 / 2 : ℝ) : 𝕜') • (quadApprox (𝕜' := 𝕜') φ n x - φ x) +
         ((1 / 2 : ℝ) : 𝕜') • (quadApprox (𝕜' := 𝕜') φ n y - φ y)))
      (quadraticDefect (quadApprox (𝕜' := 𝕜') φ n) x y)
    have c2 := hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num)
      (((1 / 2 : ℝ) : 𝕜') • (φ (x + y) - quadApprox (𝕜' := 𝕜') φ n (x + y)) +
       ((1 / 2 : ℝ) : 𝕜') • (φ (x - y) - quadApprox (𝕜' := 𝕜') φ n (x - y)))
      (((1 / 2 : ℝ) : 𝕜') • (quadApprox (𝕜' := 𝕜') φ n x - φ x) +
       ((1 / 2 : ℝ) : 𝕜') • (quadApprox (𝕜' := 𝕜') φ n y - φ y))
    have c3 := hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) (φ (x + y) - quadApprox (𝕜' := 𝕜') φ n (x + y))
      (φ (x - y) - quadApprox (𝕜' := 𝕜') φ n (x - y))
    have c4 := hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) (quadApprox (𝕜' := 𝕜') φ n x - φ x) (quadApprox (𝕜' := 𝕜') φ n y - φ y)
    linarith
  have h0 : ρ (((1 / 7 : ℝ) : 𝕜') • quadraticDefect φ x y) = 0 :=
    tendsto_nhds_unique
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦
        ρ (((1 / 7 : ℝ) : 𝕜') • quadraticDefect φ x y)) atTop (nhds _)) h_seven
  have hscaled0 : ((1 / 7 : ℝ) : 𝕜') • quadraticDefect φ x y = 0 := (hρ.eq_zero_iff _).mp h0
  have h7 : ((7 : ℝ) : 𝕜') • (((1 / 7 : ℝ) : 𝕜') • quadraticDefect φ x y) = 0 := by
    rw [hscaled0, smul_zero]
  rw [smul_smul, ← RCLike.ofReal_mul] at h7
  norm_num at h7
  exact h7

/-- **Theorem 1** (`\label{th2}` of `arXiv:2410.09082`): hyperstability of the quadratic
functional equation in a convex modular space satisfying the `Δ_2`-condition. -/
theorem hyperstability_quadratic {𝕜 𝕜' X Y : Type*} [Field 𝕜] [RCLike 𝕜'] [AddCommGroup X]
    [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] {E : Set X} (hE : IsSymmetricLinearClosed 𝕜 E)
    {ρ : Y → ℝ} (hρ : IsConvexModular 𝕜' ρ) {τ : ℝ} (hΔ : HasDeltaCondition 𝕜' ρ 2 τ)
    {α : X → X → ℝ}
    (hα₁ : ∀ x ∈ E, Tendsto (fun n : ℕ ↦ α x (n • x)) atTop (nhds 0))
    (hα₂ : ∀ x ∈ E, ∀ y ∈ E, Tendsto (fun n : ℕ ↦ α (n • x) (n • y)) atTop (nhds 0))
    {φ : X → Y}
    (hφ : ∀ x ∈ E, ∀ y ∈ E, ρ (quadraticDefect φ x y) ≤ α x y) :
    IsQuadraticOn E φ := by
  rw [isQuadraticOn_iff_quadraticDefect_eq_zero]
  intro x hx y hy
  have hS_tendsto : ∀ (z : X) (hz : z ∈ E),
      Tendsto (fun n : ℕ ↦ ρ (quadApprox (𝕜' := 𝕜') φ n z - φ z)) atTop (nhds 0) := by
    intro z hz
    have h_rhs : Tendsto (fun n : ℕ ↦ (1 / 2) * α z (n • z)) atTop (nhds 0) := by
      simpa only [mul_zero] using (hα₁ z hz).const_mul (1 / 2 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs
      (fun _ ↦ hρ.nonneg _) (fun n ↦ ?_)
    rw [quadApprox_sub_self]
    calc
      ρ (((1 / 2 : ℝ) : 𝕜') • quadraticDefect φ z (n • z))
        ≤ (1 / 2) * ρ (quadraticDefect φ z (n • z)) :=
          hρ.smul_le_of_le_one (by norm_num) (by norm_num) _
      _ ≤ (1 / 2) * α z (n • z) :=
          mul_le_mul_of_nonneg_left (hφ z hz (n • z) (hE.nsmul_mem n hz)) (by norm_num)
  have hα_pred : Tendsto (fun n : ℕ ↦ α ((n - 1) • (-x)) ((n - 1) • (-y))) atTop (nhds 0) := by
    have hbase := hα₂ (-x) (hE.neg_mem hx) (-y) (hE.neg_mem hy)
    rw [Metric.tendsto_atTop] at hbase ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hbase ε hε
    exact ⟨N + 1, fun n hn ↦ hN (n - 1) (by omega)⟩
  exact quadratic_pointwise_step hρ hΔ
    (hS_tendsto (x + y) (hE.add_mem hx hy)) (hS_tendsto (x - y) (hE.sub_mem hx hy))
    (hS_tendsto x hx) (hS_tendsto y hy)
    ((tendsto_add_atTop_iff_nat 1).mpr (hα₂ x hx y hy))
    hα_pred (hα₂ x hx y hy)
    (Eventually.of_forall fun n ↦
      ⟨hφ _ (hE.nsmul_mem (n + 1) hx) _ (hE.nsmul_mem (n + 1) hy),
       hφ _ (hE.nsmul_mem (n - 1) (hE.neg_mem hx)) _ (hE.nsmul_mem (n - 1) (hE.neg_mem hy)),
       hφ _ (hE.nsmul_mem n hx) _ (hE.nsmul_mem n hy)⟩)

private lemma tendsto_rpow_control_neg_second {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {θ p q : ℝ} (hq : q < 0) (hpq : p + q < 0) (x y : X) :
    Tendsto (fun n : ℕ ↦ θ * ‖x‖ ^ p * ‖n • y‖ ^ q) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ ↦ θ * ‖n • x‖ ^ p * ‖n • y‖ ^ q) atTop (nhds 0) := by
  constructor
  · have h_eq : ∀ n : ℕ, θ * ‖x‖ ^ p * ‖n • y‖ ^ q =
        (θ * ‖x‖ ^ p * ‖y‖ ^ q) * (n : ℝ) ^ q := by
      intro n
      rw [← Nat.cast_smul_eq_nsmul ℝ n y, norm_smul, Real.norm_natCast,
        Real.mul_rpow (Nat.cast_nonneg n) (norm_nonneg y)]
      ring
    simp_rw [h_eq]
    have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ q) atTop (nhds 0) := by
      have hcomp := (tendsto_rpow_neg_atTop (neg_pos.mpr hq)).comp tendsto_natCast_atTop_atTop
      simp only [Function.comp_def, neg_neg] at hcomp
      exact hcomp
    simpa only [mul_zero] using ht.const_mul (θ * ‖x‖ ^ p * ‖y‖ ^ q)
  · have h_eq : ∀ n : ℕ, θ * ‖n • x‖ ^ p * ‖n • y‖ ^ q =
        (θ * ‖x‖ ^ p * ‖y‖ ^ q) * (n : ℝ) ^ (p + q) := by
      intro n
      rw [← Nat.cast_smul_eq_nsmul ℝ n x, ← Nat.cast_smul_eq_nsmul ℝ n y,
        norm_smul, norm_smul, Real.norm_natCast,
        Real.mul_rpow (Nat.cast_nonneg n) (norm_nonneg x),
        Real.mul_rpow (Nat.cast_nonneg n) (norm_nonneg y),
        Real.rpow_add' (Nat.cast_nonneg n) (ne_of_lt hpq)]
      ring
    simp_rw [h_eq]
    have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (p + q)) atTop (nhds 0) := by
      have hcomp := (tendsto_rpow_neg_atTop (neg_pos.mpr hpq)).comp tendsto_natCast_atTop_atTop
      simp only [Function.comp_def, neg_neg] at hcomp
      exact hcomp
    simpa only [mul_zero] using ht.const_mul (θ * ‖x‖ ^ p * ‖y‖ ^ q)

private lemma nsmul_ne_zero_of_ne_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {z : X} (hz : z ≠ 0) {k : ℕ} (hk : k ≠ 0) : k • z ≠ 0 := by
  rw [← Nat.cast_smul_eq_nsmul ℝ k z]
  exact smul_ne_zero (Nat.cast_ne_zero.mpr hk) hz

private lemma quadratic_rpow_ne_zero_of_neg_second {𝕜 𝕜' X Y : Type*} [Field 𝕜] [RCLike 𝕜']
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y]
    {E : Set X} (hE : IsSymmetricLinearClosed 𝕜 E) {ρ : Y → ℝ} (hρ : IsConvexModular 𝕜' ρ)
    {τ : ℝ} (hΔ : HasDeltaCondition 𝕜' ρ 2 τ) {θ p q : ℝ} (hq : q < 0) (hpq : p + q < 0)
    {φ : X → Y}
    (hφ : ∀ x ∈ E, x ≠ 0 → ∀ y ∈ E, y ≠ 0 →
      ρ (quadraticDefect φ x y) ≤ θ * ‖x‖ ^ p * ‖y‖ ^ q) :
    ∀ x ∈ E, x ≠ 0 → ∀ y ∈ E, y ≠ 0 → x + y ≠ 0 → x - y ≠ 0 →
      quadraticDefect φ x y = 0 := by
  intro x hx hx0 y hy hy0 hadd0 hsub0
  have hS_tendsto : ∀ (z : X) (hz : z ∈ E) (hz0 : z ≠ 0),
      Tendsto (fun n : ℕ ↦ ρ (quadApprox (𝕜' := 𝕜') φ n z - φ z)) atTop (nhds 0) := by
    intro z hz hz0
    have h_rhs :
        Tendsto (fun n : ℕ ↦ (1 / 2) * (θ * ‖z‖ ^ p * ‖n • z‖ ^ q)) atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_control_neg_second hq hpq z z).1.const_mul (1 / 2 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs
      (Eventually.of_forall fun _ ↦ hρ.nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [quadApprox_sub_self]
    calc
      ρ (((1 / 2 : ℝ) : 𝕜') • quadraticDefect φ z (n • z))
        ≤ (1 / 2) * ρ (quadraticDefect φ z (n • z)) :=
          hρ.smul_le_of_le_one (by norm_num) (by norm_num) _
      _ ≤ (1 / 2) * (θ * ‖z‖ ^ p * ‖n • z‖ ^ q) :=
          mul_le_mul_of_nonneg_left
            (hφ z hz hz0 (n • z) (hE.nsmul_mem n hz)
              (nsmul_ne_zero_of_ne_zero hz0 (by omega))) (by norm_num)
  have hα_pred : Tendsto
      (fun n : ℕ ↦ θ * ‖(n - 1) • (-x)‖ ^ p * ‖(n - 1) • (-y)‖ ^ q) atTop (nhds 0) := by
    have hbase := (tendsto_rpow_control_neg_second (θ := θ) hq hpq (-x) (-y)).2
    rw [Metric.tendsto_atTop] at hbase ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hbase ε hε
    exact ⟨N + 1, fun n hn ↦ hN (n - 1) (by omega)⟩
  refine quadratic_pointwise_step (α := fun u v ↦ θ * ‖u‖ ^ p * ‖v‖ ^ q) hρ hΔ
    (hS_tendsto (x + y) (hE.add_mem hx hy) hadd0) (hS_tendsto (x - y) (hE.sub_mem hx hy) hsub0)
    (hS_tendsto x hx hx0) (hS_tendsto y hy hy0)
    ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_rpow_control_neg_second hq hpq x y).2)
    hα_pred (tendsto_rpow_control_neg_second hq hpq x y).2 ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  refine ⟨?_, ?_, ?_⟩
  · exact hφ _ (hE.nsmul_mem (n + 1) hx) (nsmul_ne_zero_of_ne_zero hx0 (by omega))
      _ (hE.nsmul_mem (n + 1) hy) (nsmul_ne_zero_of_ne_zero hy0 (by omega))
  · exact hφ _ (hE.nsmul_mem (n - 1) (hE.neg_mem hx))
      (nsmul_ne_zero_of_ne_zero (neg_ne_zero.mpr hx0) (by omega))
      _ (hE.nsmul_mem (n - 1) (hE.neg_mem hy))
      (nsmul_ne_zero_of_ne_zero (neg_ne_zero.mpr hy0) (by omega))
  · exact hφ _ (hE.nsmul_mem n hx) (nsmul_ne_zero_of_ne_zero hx0 (by omega))
      _ (hE.nsmul_mem n hy) (nsmul_ne_zero_of_ne_zero hy0 (by omega))

private noncomputable def quadApproxPos {𝕜' X Y : Type*} [RCLike 𝕜'] [AddCommGroup X]
    [AddCommGroup Y] [Module 𝕜' Y] (φ : X → Y) (n : ℕ) (x : X) : Y :=
  ((1 / 2 : ℝ) : 𝕜') • φ ((n + 1) • x) + ((1 / 2 : ℝ) : 𝕜') • φ ((n - 1) • x) - φ (n • x)

private lemma quadApproxPos_sub_self {𝕜' X Y : Type*} [RCLike 𝕜'] [AddCommGroup X]
    [AddCommGroup Y] [Module 𝕜' Y] (φ : X → Y) {n : ℕ} (hn : 1 ≤ n) (x : X) :
    quadApproxPos (𝕜' := 𝕜') φ n x - φ x = ((1 / 2 : ℝ) : 𝕜') • quadraticDefect φ (n • x) x := by
  have hx1 : n • x + x = (n + 1) • x := by rw [add_nsmul, one_nsmul]
  have hx2 : n • x - x = (n - 1) • x := by
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hn_eq, add_nsmul, one_nsmul]
    exact add_sub_cancel_right _ _
  dsimp only [quadApproxPos, quadraticDefect]
  rw [hx1, hx2, smul_sub, smul_sub, smul_add, half_smul_two_nsmul, half_smul_two_nsmul]

private lemma quadraticDefect_quadApproxPos {𝕜' X Y : Type*} [RCLike 𝕜'] [AddCommGroup X]
    [AddCommGroup Y] [Module 𝕜' Y] (φ : X → Y) (n : ℕ) (x y : X) :
    quadraticDefect (quadApproxPos (𝕜' := 𝕜') φ n) x y =
      ((1 / 2 : ℝ) : 𝕜') • quadraticDefect φ ((n + 1) • x) ((n + 1) • y) +
      ((1 / 2 : ℝ) : 𝕜') • quadraticDefect φ ((n - 1) • x) ((n - 1) • y) -
      quadraticDefect φ (n • x) (n • y) := by
  dsimp only [quadraticDefect, quadApproxPos]
  rw [nsmul_add x y (n + 1), nsmul_sub x y (n + 1),
    nsmul_add x y (n - 1), nsmul_sub x y (n - 1),
    nsmul_add x y n, nsmul_sub x y n]
  simp only [← Nat.cast_smul_eq_nsmul 𝕜' 2, smul_add, smul_sub, smul_smul]
  module

private lemma quadratic_rpow_ne_zero_of_neg_first {𝕜 𝕜' X Y : Type*} [Field 𝕜] [RCLike 𝕜']
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y]
    {E : Set X} (hE : IsSymmetricLinearClosed 𝕜 E) {ρ : Y → ℝ} (hρ : IsConvexModular 𝕜' ρ)
    {τ : ℝ} (hΔ : HasDeltaCondition 𝕜' ρ 2 τ) {θ p q : ℝ} (hp : p < 0) (hpq : p + q < 0)
    {φ : X → Y}
    (hφ : ∀ x ∈ E, x ≠ 0 → ∀ y ∈ E, y ≠ 0 →
      ρ (quadraticDefect φ x y) ≤ θ * ‖x‖ ^ p * ‖y‖ ^ q) :
    ∀ x ∈ E, x ≠ 0 → ∀ y ∈ E, y ≠ 0 → x + y ≠ 0 → x - y ≠ 0 →
      quadraticDefect φ x y = 0 := by
  intro x hx hx0 y hy hy0 hadd0 hsub0
  have hS_tendsto : ∀ (z : X) (hz : z ∈ E) (hz0 : z ≠ 0),
      Tendsto (fun n : ℕ ↦ ρ (quadApproxPos (𝕜' := 𝕜') φ n z - φ z)) atTop (nhds 0) := by
    intro z hz hz0
    have h_rhs :
        Tendsto (fun n : ℕ ↦ (1 / 2) * (θ * ‖n • z‖ ^ p * ‖z‖ ^ q)) atTop (nhds 0) := by
      have hbase := (tendsto_rpow_control_neg_second (θ := θ) (p := q) (q := p) hp
        (by linarith) z z).1.const_mul (1 / 2 : ℝ)
      simp only [mul_zero] at hbase
      refine hbase.congr fun n ↦ ?_
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs
      (Eventually.of_forall fun _ ↦ hρ.nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [quadApproxPos_sub_self φ hn z]
    calc
      ρ (((1 / 2 : ℝ) : 𝕜') • quadraticDefect φ (n • z) z)
        ≤ (1 / 2) * ρ (quadraticDefect φ (n • z) z) :=
          hρ.smul_le_of_le_one (by norm_num) (by norm_num) _
      _ ≤ (1 / 2) * (θ * ‖n • z‖ ^ p * ‖z‖ ^ q) :=
          mul_le_mul_of_nonneg_left
            (hφ (n • z) (hE.nsmul_mem n hz) (nsmul_ne_zero_of_ne_zero hz0 (by omega))
              z hz hz0) (by norm_num)
  have h_rem_bound : ∀ᶠ n : ℕ in atTop,
      ρ (quadraticDefect (quadApproxPos (𝕜' := 𝕜') φ n) x y) ≤
        (1 / 2) * (θ * ‖(n + 1) • x‖ ^ p * ‖(n + 1) • y‖ ^ q) +
        (τ / 4) * (θ * ‖(n - 1) • x‖ ^ p * ‖(n - 1) • y‖ ^ q) +
        (τ ^ 2 / 4) * (θ * ‖n • x‖ ^ p * ‖n • y‖ ^ q) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [quadraticDefect_quadApproxPos]
    set D₁ : Y := quadraticDefect φ ((n + 1) • x) ((n + 1) • y)
    set D₂ : Y := quadraticDefect φ ((n - 1) • x) ((n - 1) • y)
    set D₃ : Y := quadraticDefect φ (n • x) (n • y)
    have hsplit_rem' : ((1 / 2 : ℝ) : 𝕜') • D₁ + ((1 / 2 : ℝ) : 𝕜') • D₂ - D₃ =
        ((1 / 2 : ℝ) : 𝕜') • D₁ +
          ((1 / 2 : ℝ) : 𝕜') • ((2 : 𝕜') • (((1 / 2 : ℝ) : 𝕜') • D₂ +
            ((1 / 2 : ℝ) : 𝕜') • ((-2 : 𝕜') • D₃))) := by
      simp only [smul_add, smul_smul]
      have hc1 : ((1 / 2 : ℝ) : 𝕜') * ((2 : 𝕜') * ((1 / 2 : ℝ) : 𝕜')) = ((1 / 2 : ℝ) : 𝕜') := by
        rw [RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_ofNat]
        norm_num
      have hc2 : ((1 / 2 : ℝ) : 𝕜') * ((2 : 𝕜') * (((1 / 2 : ℝ) : 𝕜') * (-2 : 𝕜'))) = -1 := by
        rw [RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_ofNat]
        norm_num
      rw [hc1, hc2, neg_one_smul, ← sub_eq_add_neg, add_sub_assoc]
    have hstep1 : ρ (((1 / 2 : ℝ) : 𝕜') • D₁ + ((1 / 2 : ℝ) : 𝕜') • D₂ - D₃) ≤
        (1 / 2) * ρ D₁ + (1 / 2) * ρ ((2 : 𝕜') • (((1 / 2 : ℝ) : 𝕜') • D₂ +
          ((1 / 2 : ℝ) : 𝕜') • ((-2 : 𝕜') • D₃))) := by
      rw [hsplit_rem']
      exact hρ.convex_comb_le (by norm_num) (by norm_num) (by norm_num) _ _
    have hstep2 : ρ ((2 : 𝕜') • (((1 / 2 : ℝ) : 𝕜') • D₂ +
        ((1 / 2 : ℝ) : 𝕜') • ((-2 : 𝕜') • D₃))) ≤
        τ * ((1 / 2) * ρ D₂ + (1 / 2) * ρ ((-2 : 𝕜') • D₃)) := by
      have hΔ' : ρ (((2 : ℝ) : 𝕜') • (((1 / 2 : ℝ) : 𝕜') • D₂ +
          ((1 / 2 : ℝ) : 𝕜') • ((-2 : 𝕜') • D₃))) ≤
          τ * ρ (((1 / 2 : ℝ) : 𝕜') • D₂ + ((1 / 2 : ℝ) : 𝕜') • ((-2 : 𝕜') • D₃)) :=
        hΔ.le (hρ.memModularSpace _)
      rw [RCLike.ofReal_ofNat] at hΔ'
      exact hΔ'.trans (mul_le_mul_of_nonneg_left
        (hρ.convex_comb_le (by norm_num) (by norm_num) (by norm_num) _ _) hΔ.tau_pos.le)
    have hstep3 : ρ ((-2 : 𝕜') • D₃) ≤ τ * ρ D₃ := by
      have hneg2 : (-2 : 𝕜') • D₃ = (-1 : 𝕜') • (((2 : ℝ) : 𝕜') • D₃) := by
        rw [smul_smul, RCLike.ofReal_ofNat]
        ring_nf
      rw [hneg2, hρ.toIsModular.smul_of_norm_eq_one (by simp)]
      exact hΔ.le (hρ.memModularSpace _)
    have hD₁_le : ρ D₁ ≤ θ * ‖(n + 1) • x‖ ^ p * ‖(n + 1) • y‖ ^ q :=
      hφ _ (hE.nsmul_mem (n + 1) hx) (nsmul_ne_zero_of_ne_zero hx0 (by omega))
        _ (hE.nsmul_mem (n + 1) hy) (nsmul_ne_zero_of_ne_zero hy0 (by omega))
    have hD₂_le : ρ D₂ ≤ θ * ‖(n - 1) • x‖ ^ p * ‖(n - 1) • y‖ ^ q :=
      hφ _ (hE.nsmul_mem (n - 1) hx) (nsmul_ne_zero_of_ne_zero hx0 (by omega))
        _ (hE.nsmul_mem (n - 1) hy) (nsmul_ne_zero_of_ne_zero hy0 (by omega))
    have hD₃_le : ρ D₃ ≤ θ * ‖n • x‖ ^ p * ‖n • y‖ ^ q :=
      hφ _ (hE.nsmul_mem n hx) (nsmul_ne_zero_of_ne_zero hx0 (by omega))
        _ (hE.nsmul_mem n hy) (nsmul_ne_zero_of_ne_zero hy0 (by omega))
    have hτ_pos := hΔ.tau_pos
    calc
      ρ (((1 / 2 : ℝ) : 𝕜') • D₁ + ((1 / 2 : ℝ) : 𝕜') • D₂ - D₃)
        ≤ (1 / 2) * ρ D₁ + (1 / 2) * (τ * ((1 / 2) * ρ D₂ + (1 / 2) * (τ * ρ D₃))) := by
          nlinarith
      _ ≤ (1 / 2) * (θ * ‖(n + 1) • x‖ ^ p * ‖(n + 1) • y‖ ^ q) +
            (τ / 4) * (θ * ‖(n - 1) • x‖ ^ p * ‖(n - 1) • y‖ ^ q) +
            (τ ^ 2 / 4) * (θ * ‖n • x‖ ^ p * ‖n • y‖ ^ q) := by
          nlinarith
  have hdiag : Tendsto (fun n : ℕ ↦ θ * ‖n • x‖ ^ p * ‖n • y‖ ^ q) atTop (nhds 0) := by
    have hbase := (tendsto_rpow_control_neg_second (θ := θ) (p := q) (q := p) hp
      (by linarith) y x).2
    refine hbase.congr fun n ↦ ?_
    ring
  have h_rem_tendsto :
      Tendsto (fun n : ℕ ↦ ρ (quadraticDefect (quadApproxPos (𝕜' := 𝕜') φ n) x y))
        atTop (nhds 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦ (1 / 2) * (θ * ‖(n + 1) • x‖ ^ p * ‖(n + 1) • y‖ ^ q))
        atTop (nhds 0) := by
      simpa only [mul_zero] using ((tendsto_add_atTop_iff_nat 1).mpr hdiag).const_mul (1 / 2 : ℝ)
    have ht2 : Tendsto (fun n : ℕ ↦ (τ / 4) * (θ * ‖(n - 1) • x‖ ^ p * ‖(n - 1) • y‖ ^ q))
        atTop (nhds 0) := by
      have hshift : Tendsto (fun n : ℕ ↦ θ * ‖(n - 1) • x‖ ^ p * ‖(n - 1) • y‖ ^ q)
          atTop (nhds 0) := by
        rw [Metric.tendsto_atTop] at hdiag ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hdiag ε hε
        exact ⟨N + 1, fun n hn ↦ hN (n - 1) (by omega)⟩
      simpa only [mul_zero] using hshift.const_mul (τ / 4 : ℝ)
    have ht3 : Tendsto (fun n : ℕ ↦ (τ ^ 2 / 4) * (θ * ‖n • x‖ ^ p * ‖n • y‖ ^ q))
        atTop (nhds 0) := by
      simpa only [mul_zero] using hdiag.const_mul (τ ^ 2 / 4 : ℝ)
    have hsum : Tendsto (fun n : ℕ ↦
        (1 / 2) * (θ * ‖(n + 1) • x‖ ^ p * ‖(n + 1) • y‖ ^ q) +
        (τ / 4) * (θ * ‖(n - 1) • x‖ ^ p * ‖(n - 1) • y‖ ^ q) +
        (τ ^ 2 / 4) * (θ * ‖n • x‖ ^ p * ‖n • y‖ ^ q)) atTop (nhds 0) := by
      simpa only [add_zero] using (ht1.add ht2).add ht3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ hρ.nonneg _) h_rem_bound
  have h_seven : Tendsto
      (fun _ : ℕ ↦ ρ (((1 / 7 : ℝ) : 𝕜') • quadraticDefect φ x y)) atTop (nhds 0) := by
    have h_upper : Tendsto (fun n : ℕ ↦
        (1 / 7) * ρ (φ (x + y) - quadApproxPos (𝕜' := 𝕜') φ n (x + y)) +
        (1 / 7) * ρ (φ (x - y) - quadApproxPos (𝕜' := 𝕜') φ n (x - y)) +
        (2 / 7) * ρ (quadApproxPos (𝕜' := 𝕜') φ n x - φ x) +
        (2 / 7) * ρ (quadApproxPos (𝕜' := 𝕜') φ n y - φ y) +
        (1 / 7) * ρ (quadraticDefect (quadApproxPos (𝕜' := 𝕜') φ n) x y)) atTop (nhds 0) := by
      have ha1 : Tendsto (fun n : ℕ ↦
          (1 / 7) * ρ (φ (x + y) - quadApproxPos (𝕜' := 𝕜') φ n (x + y))) atTop (nhds 0) := by
        simp_rw [hρ.sub_rev (φ (x + y)) _]
        simpa only [mul_zero] using
          (hS_tendsto (x + y) (hE.add_mem hx hy) hadd0).const_mul (1 / 7 : ℝ)
      have ha2 : Tendsto (fun n : ℕ ↦
          (1 / 7) * ρ (φ (x - y) - quadApproxPos (𝕜' := 𝕜') φ n (x - y))) atTop (nhds 0) := by
        simp_rw [hρ.sub_rev (φ (x - y)) _]
        simpa only [mul_zero] using
          (hS_tendsto (x - y) (hE.sub_mem hx hy) hsub0).const_mul (1 / 7 : ℝ)
      have ha3 : Tendsto (fun n : ℕ ↦
          (2 / 7) * ρ (quadApproxPos (𝕜' := 𝕜') φ n x - φ x)) atTop (nhds 0) := by
        simpa only [mul_zero] using (hS_tendsto x hx hx0).const_mul (2 / 7 : ℝ)
      have ha4 : Tendsto (fun n : ℕ ↦
          (2 / 7) * ρ (quadApproxPos (𝕜' := 𝕜') φ n y - φ y)) atTop (nhds 0) := by
        simpa only [mul_zero] using (hS_tendsto y hy hy0).const_mul (2 / 7 : ℝ)
      have ha5 : Tendsto (fun n : ℕ ↦
          (1 / 7) * ρ (quadraticDefect (quadApproxPos (𝕜' := 𝕜') φ n) x y)) atTop (nhds 0) := by
        simpa only [mul_zero] using h_rem_tendsto.const_mul (1 / 7 : ℝ)
      simpa only [add_zero] using (((ha1.add ha2).add ha3).add ha4).add ha5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
      (fun _ ↦ hρ.nonneg _) (fun n ↦ ?_)
    have h_ident : quadraticDefect φ x y =
        (φ (x + y) - quadApproxPos (𝕜' := 𝕜') φ n (x + y)) +
        (φ (x - y) - quadApproxPos (𝕜' := 𝕜') φ n (x - y)) +
        (2 : ℕ) • (quadApproxPos (𝕜' := 𝕜') φ n x - φ x) +
        (2 : ℕ) • (quadApproxPos (𝕜' := 𝕜') φ n y - φ y) +
        quadraticDefect (quadApproxPos (𝕜' := 𝕜') φ n) x y := by
      dsimp only [quadraticDefect]
      abel
    have h2_scale : ∀ z : Y, ((1 / 7 : ℝ) : 𝕜') • ((2 : ℕ) • z) = ((2 / 7 : ℝ) : 𝕜') • z := by
      intro z
      rw [← Nat.cast_smul_eq_nsmul 𝕜' 2 z, smul_smul]
      congr 1
      rw [Nat.cast_ofNat, RCLike.ofReal_div, RCLike.ofReal_div, RCLike.ofReal_one,
        RCLike.ofReal_ofNat, RCLike.ofReal_ofNat]
      ring
    rw [h_ident, smul_add, smul_add, smul_add, smul_add, h2_scale, h2_scale]
    set A₁ := ((1 / 7 : ℝ) : 𝕜') • (φ (x + y) - quadApproxPos (𝕜' := 𝕜') φ n (x + y))
    set A₂ := ((1 / 7 : ℝ) : 𝕜') • (φ (x - y) - quadApproxPos (𝕜' := 𝕜') φ n (x - y))
    set A₃ := ((2 / 7 : ℝ) : 𝕜') • (quadApproxPos (𝕜' := 𝕜') φ n x - φ x)
    set A₄ := ((2 / 7 : ℝ) : 𝕜') • (quadApproxPos (𝕜' := 𝕜') φ n y - φ y)
    have h12 : A₁ + A₂ = ((2 / 7 : ℝ) : 𝕜') •
        (((1 / 2 : ℝ) : 𝕜') • (φ (x + y) - quadApproxPos (𝕜' := 𝕜') φ n (x + y)) +
         ((1 / 2 : ℝ) : 𝕜') • (φ (x - y) - quadApproxPos (𝕜' := 𝕜') φ n (x - y))) := by
      dsimp only [A₁, A₂]
      rw [smul_add, smul_smul, smul_smul, ← RCLike.ofReal_mul]
      congr 1
      · congr 1; norm_num
      · congr 1; norm_num
    have h34 : A₃ + A₄ = ((4 / 7 : ℝ) : 𝕜') •
        (((1 / 2 : ℝ) : 𝕜') • (quadApproxPos (𝕜' := 𝕜') φ n x - φ x) +
         ((1 / 2 : ℝ) : 𝕜') • (quadApproxPos (𝕜' := 𝕜') φ n y - φ y)) := by
      dsimp only [A₃, A₄]
      rw [smul_add, smul_smul, smul_smul, ← RCLike.ofReal_mul]
      congr 1
      · congr 1; norm_num
      · congr 1; norm_num
    have h1234 : A₁ + A₂ + A₃ + A₄ = ((6 / 7 : ℝ) : 𝕜') •
        (((1 / 3 : ℝ) : 𝕜') •
          (((1 / 2 : ℝ) : 𝕜') • (φ (x + y) - quadApproxPos (𝕜' := 𝕜') φ n (x + y)) +
           ((1 / 2 : ℝ) : 𝕜') • (φ (x - y) - quadApproxPos (𝕜' := 𝕜') φ n (x - y))) +
         ((2 / 3 : ℝ) : 𝕜') •
          (((1 / 2 : ℝ) : 𝕜') • (quadApproxPos (𝕜' := 𝕜') φ n x - φ x) +
           ((1 / 2 : ℝ) : 𝕜') • (quadApproxPos (𝕜' := 𝕜') φ n y - φ y))) := by
      have hassoc : A₁ + A₂ + A₃ + A₄ = (A₁ + A₂) + (A₃ + A₄) := by abel
      rw [hassoc, h12, h34]
      simp only [smul_add, smul_smul, ← RCLike.ofReal_mul]
      congr 1
      · congr 1
        · congr 1; norm_num
        · congr 1; norm_num
      · congr 1
        · congr 1; norm_num
        · congr 1; norm_num
    rw [h1234]
    have c1 := hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 6 / 7) (by norm_num : (0 : ℝ) ≤ 1 / 7)
      (by norm_num)
      (((1 / 3 : ℝ) : 𝕜') •
        (((1 / 2 : ℝ) : 𝕜') • (φ (x + y) - quadApproxPos (𝕜' := 𝕜') φ n (x + y)) +
         ((1 / 2 : ℝ) : 𝕜') • (φ (x - y) - quadApproxPos (𝕜' := 𝕜') φ n (x - y))) +
       ((2 / 3 : ℝ) : 𝕜') •
        (((1 / 2 : ℝ) : 𝕜') • (quadApproxPos (𝕜' := 𝕜') φ n x - φ x) +
         ((1 / 2 : ℝ) : 𝕜') • (quadApproxPos (𝕜' := 𝕜') φ n y - φ y)))
      (quadraticDefect (quadApproxPos (𝕜' := 𝕜') φ n) x y)
    have c2 := hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num)
      (((1 / 2 : ℝ) : 𝕜') • (φ (x + y) - quadApproxPos (𝕜' := 𝕜') φ n (x + y)) +
       ((1 / 2 : ℝ) : 𝕜') • (φ (x - y) - quadApproxPos (𝕜' := 𝕜') φ n (x - y)))
      (((1 / 2 : ℝ) : 𝕜') • (quadApproxPos (𝕜' := 𝕜') φ n x - φ x) +
       ((1 / 2 : ℝ) : 𝕜') • (quadApproxPos (𝕜' := 𝕜') φ n y - φ y))
    have c3 := hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) (φ (x + y) - quadApproxPos (𝕜' := 𝕜') φ n (x + y))
      (φ (x - y) - quadApproxPos (𝕜' := 𝕜') φ n (x - y))
    have c4 := hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) (quadApproxPos (𝕜' := 𝕜') φ n x - φ x) (quadApproxPos (𝕜' := 𝕜') φ n y - φ y)
    linarith
  have h0 : ρ (((1 / 7 : ℝ) : 𝕜') • quadraticDefect φ x y) = 0 :=
    tendsto_nhds_unique
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦
        ρ (((1 / 7 : ℝ) : 𝕜') • quadraticDefect φ x y)) atTop (nhds _)) h_seven
  have hscaled0 : ((1 / 7 : ℝ) : 𝕜') • quadraticDefect φ x y = 0 := (hρ.eq_zero_iff _).mp h0
  have h7 : ((7 : ℝ) : 𝕜') • (((1 / 7 : ℝ) : 𝕜') • quadraticDefect φ x y) = 0 := by
    rw [hscaled0, smul_zero]
  rw [smul_smul, ← RCLike.ofReal_mul] at h7
  norm_num at h7
  exact h7

private lemma quadratic_on_of_ne_zero_generic {𝕜 𝕜' X Y : Type*} [Field 𝕜] [RCLike 𝕜']
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y]
    {E : Set X} (hE : IsSymmetricLinearClosed 𝕜 E) (hE_ne : ∃ w ∈ E, w ≠ 0)
    {ρ : Y → ℝ} (hρ : IsConvexModular 𝕜' ρ) {θ p q : ℝ} (hpq : p + q < 0)
    {φ : X → Y}
    (hφ : ∀ x ∈ E, x ≠ 0 → ∀ y ∈ E, y ≠ 0 →
      ρ (quadraticDefect φ x y) ≤ θ * ‖x‖ ^ p * ‖y‖ ^ q)
    (hgen : ∀ x ∈ E, x ≠ 0 → ∀ y ∈ E, y ≠ 0 → x + y ≠ 0 → x - y ≠ 0 →
      quadraticDefect φ x y = 0) :
    IsQuadraticOn E φ := by
  have heven_nz : ∀ u ∈ E, u ≠ 0 → φ (-u) = φ u := by
    intro u hu hu0
    have h2u : 2 • u ∈ E := hE.nsmul_mem 2 hu
    have h2u0 : 2 • u ≠ 0 := nsmul_ne_zero_of_ne_zero hu0 (by omega)
    have h3u0 : 3 • u ≠ 0 := nsmul_ne_zero_of_ne_zero hu0 (by omega)
    have hadd1 : 2 • u + u ≠ 0 := by
      have : 2 • u + u = 3 • u := by module
      rw [this]; exact h3u0
    have hsub1 : 2 • u - u ≠ 0 := by
      have : 2 • u - u = u := by module
      rw [this]; exact hu0
    have hadd2 : u + 2 • u ≠ 0 := by rw [add_comm]; exact hadd1
    have hsub2 : u - 2 • u ≠ 0 := by
      have : u - 2 • u = -u := by module
      rw [this]; exact neg_ne_zero.mpr hu0
    have d1 := hgen (2 • u) h2u h2u0 u hu hu0 hadd1 hsub1
    have d2 := hgen u hu hu0 (2 • u) h2u h2u0 hadd2 hsub2
    dsimp only [quadraticDefect] at d1 d2
    have hsub1_eq : 2 • u - u = u := by module
    have hsub2_eq : u - 2 • u = -u := by module
    rw [hsub1_eq] at d1
    rw [add_comm u (2 • u), hsub2_eq] at d2
    have hdiff : φ (-u) - φ u =
        (φ (2 • u + u) + φ (-u) - (2 : ℕ) • φ u - (2 : ℕ) • φ (2 • u)) -
        (φ (2 • u + u) + φ u - (2 : ℕ) • φ (2 • u) - (2 : ℕ) • φ u) := by
      module
    rw [d2, d1, sub_self] at hdiff
    exact sub_eq_zero.mp hdiff
  have hdouble_nz : ∀ u ∈ E, u ≠ 0 → φ (2 • u) = (4 : ℕ) • φ u := by
    intro u hu hu0
    have h2u : 2 • u ∈ E := hE.nsmul_mem 2 hu
    have h3u : 3 • u ∈ E := hE.nsmul_mem 3 hu
    have h4u : 4 • u ∈ E := hE.nsmul_mem 4 hu
    have h2u0 : 2 • u ≠ 0 := nsmul_ne_zero_of_ne_zero hu0 (by omega)
    have h3u0 : 3 • u ≠ 0 := nsmul_ne_zero_of_ne_zero hu0 (by omega)
    have h4u0 : 4 • u ≠ 0 := nsmul_ne_zero_of_ne_zero hu0 (by omega)
    have h5u0 : 5 • u ≠ 0 := nsmul_ne_zero_of_ne_zero hu0 (by omega)
    have e21 : 2 • u + u = 3 • u := by module
    have e21' : 2 • u - u = u := by module
    have e31 : 3 • u + u = 4 • u := by module
    have e31' : 3 • u - u = 2 • u := by module
    have e32 : 3 • u + 2 • u = 5 • u := by module
    have e32' : 3 • u - 2 • u = u := by module
    have e41 : 4 • u + u = 5 • u := by module
    have e41' : 4 • u - u = 3 • u := by module
    have d21 := hgen (2 • u) h2u h2u0 u hu hu0
      (by rw [e21]; exact h3u0) (by rw [e21']; exact hu0)
    have d31 := hgen (3 • u) h3u h3u0 u hu hu0
      (by rw [e31]; exact h4u0) (by rw [e31']; exact h2u0)
    have d32 := hgen (3 • u) h3u h3u0 (2 • u) h2u h2u0
      (by rw [e32]; exact h5u0) (by rw [e32']; exact hu0)
    have d41 := hgen (4 • u) h4u h4u0 u hu hu0
      (by rw [e41]; exact h5u0) (by rw [e41']; exact h3u0)
    dsimp only [quadraticDefect] at d21 d31 d32 d41
    rw [e21, e21'] at d21
    rw [e31, e31'] at d31
    rw [e32, e32'] at d32
    rw [e41, e41'] at d41
    have h2eq : (2 : ℕ) • (φ (2 • u) - (4 : ℕ) • φ u) = 0 := by
      have hid : (2 : ℕ) • (φ (2 • u) - (4 : ℕ) • φ u) =
          (φ (3 • u) + φ u - (2 : ℕ) • φ (2 • u) - (2 : ℕ) • φ u) +
          (2 : ℕ) • (φ (4 • u) + φ (2 • u) - (2 : ℕ) • φ (3 • u) - (2 : ℕ) • φ u) +
          (φ (5 • u) + φ (3 • u) - (2 : ℕ) • φ (4 • u) - (2 : ℕ) • φ u) -
          (φ (5 • u) + φ u - (2 : ℕ) • φ (3 • u) - (2 : ℕ) • φ (2 • u)) := by
        module
      rw [hid, d21, d31, d41, d32]
      simp
    have h2' : ((2 : ℝ) : 𝕜') • (φ (2 • u) - (4 : ℕ) • φ u) = 0 := by
      rw [RCLike.ofReal_ofNat, ← Nat.cast_ofNat (R := 𝕜'), Nat.cast_smul_eq_nsmul]
      exact h2eq
    have hhalf := congr_arg (fun z : Y ↦ ((1 / 2 : ℝ) : 𝕜') • z) h2'
    rw [smul_smul, ← RCLike.ofReal_mul, smul_zero] at hhalf
    norm_num at hhalf
    exact sub_eq_zero.mp hhalf
  have h0 : φ 0 = 0 := by
    obtain ⟨w, hw, hw0⟩ := hE_ne
    have hlim : Tendsto (fun n : ℕ ↦ θ * ‖n • w‖ ^ p * ‖n • w‖ ^ q) atTop (nhds 0) := by
      have h_eq : ∀ n : ℕ, θ * ‖n • w‖ ^ p * ‖n • w‖ ^ q =
          (θ * ‖w‖ ^ p * ‖w‖ ^ q) * (n : ℝ) ^ (p + q) := by
        intro n
        rw [← Nat.cast_smul_eq_nsmul ℝ n w, norm_smul, Real.norm_natCast,
          Real.mul_rpow (Nat.cast_nonneg n) (norm_nonneg w),
          Real.mul_rpow (Nat.cast_nonneg n) (norm_nonneg w),
          Real.rpow_add' (Nat.cast_nonneg n) (ne_of_lt hpq)]
        ring
      simp_rw [h_eq]
      have hcomp := (tendsto_rpow_neg_atTop (neg_pos.mpr hpq)).comp tendsto_natCast_atTop_atTop
      simp only [Function.comp_def, neg_neg] at hcomp
      simpa only [mul_zero] using hcomp.const_mul (θ * ‖w‖ ^ p * ‖w‖ ^ q)
    have hconst : Tendsto (fun _ : ℕ ↦ ρ (φ 0)) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ ↦ hρ.nonneg _) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnw : n • w ∈ E := hE.nsmul_mem n hw
      have hnw0 : n • w ≠ 0 := nsmul_ne_zero_of_ne_zero hw0 (by omega)
      have hdef : quadraticDefect φ (n • w) (n • w) = φ 0 := by
        dsimp only [quadraticDefect]
        rw [sub_self, ← two_nsmul, hdouble_nz (n • w) hnw hnw0]
        module
      rw [← hdef]
      exact hφ (n • w) hnw hnw0 (n • w) hnw hnw0
    have hρ0 : ρ (φ 0) = 0 :=
      tendsto_nhds_unique
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ρ (φ 0)) atTop (nhds _)) hconst
    exact (hρ.eq_zero_iff _).mp hρ0
  have heven : ∀ u ∈ E, φ (-u) = φ u := by
    intro u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · exact heven_nz u hu hu0
  have hdouble : ∀ u ∈ E, φ (2 • u) = (4 : ℕ) • φ u := by
    intro u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · simp [h0]
    · exact hdouble_nz u hu hu0
  rw [isQuadraticOn_iff_quadraticDefect_eq_zero]
  intro x hx y hy
  rcases eq_or_ne x 0 with rfl | hx0
  · dsimp only [quadraticDefect]
    rw [zero_add, zero_sub, h0, heven y hy, nsmul_zero]
    abel
  · rcases eq_or_ne y 0 with rfl | hy0
    · dsimp only [quadraticDefect]
      rw [add_zero, sub_zero, h0, nsmul_zero]
      abel
    · by_cases hadd0 : x + y = 0
      · have hyx : y = -x := eq_neg_of_add_eq_zero_right hadd0
        rw [hyx]
        dsimp only [quadraticDefect]
        rw [add_neg_cancel, sub_neg_eq_add, ← two_nsmul, h0, heven x hx, hdouble x hx]
        module
      · by_cases hsub0 : x - y = 0
        · have hyx : y = x := (sub_eq_zero.mp hsub0).symm
          rw [hyx]
          dsimp only [quadraticDefect]
          rw [sub_self, ← two_nsmul, h0, hdouble x hx]
          module
        · exact hgen x hx hx0 y hy hy0 hadd0 hsub0

/-- **Corollary 1** (`\label{eqc1}` of `arXiv:2410.09082`): hyperstability of the quadratic
functional equation under the control `θ * ‖x‖ ^ p * ‖y‖ ^ q` for `p + q < 0` on `E \ {0}`
(with `∃ w ∈ E, w ≠ 0`). -/
theorem hyperstability_quadratic_rpow {𝕜 𝕜' X Y : Type*} [Field 𝕜] [RCLike 𝕜']
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y]
    {E : Set X} (hE : IsSymmetricLinearClosed 𝕜 E) (hE_ne : ∃ w ∈ E, w ≠ 0)
    {ρ : Y → ℝ} (hρ : IsConvexModular 𝕜' ρ) {τ : ℝ} (hΔ : HasDeltaCondition 𝕜' ρ 2 τ)
    {θ p q : ℝ} (hpq : p + q < 0)
    {φ : X → Y}
    (hφ : ∀ x ∈ E, x ≠ 0 → ∀ y ∈ E, y ≠ 0 →
      ρ (quadraticDefect φ x y) ≤ θ * ‖x‖ ^ p * ‖y‖ ^ q) :
    IsQuadraticOn E φ := by
  refine quadratic_on_of_ne_zero_generic hE hE_ne hρ hpq hφ ?_
  by_cases hq : q < 0
  · exact quadratic_rpow_ne_zero_of_neg_second hE hρ hΔ hq hpq hφ
  · have hp : p < 0 := by linarith
    exact quadratic_rpow_ne_zero_of_neg_first hE hρ hΔ hp hpq hφ

end QuadraticHyperstability

end Papers.arxiv_2410_09082
