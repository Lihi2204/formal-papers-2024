module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Metin Gürses, Asli Pekcan, "Moving null
   curves and integrability", arXiv:2401.12841 (v1), https://arxiv.org/abs/2401.12841v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12841.NullSurfaces
public import PaperLib.Analysis.PDE.HirotaSoliton

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# KdV Surfaces (Section 6.1)

Formalization of Section 6.1 (`Nullcurves-January23-2024.tex`, lines 335–402) of Gürses and
Pekcan, *Moving null curves and integrability* (`arXiv:2401.12841v1`), built on `NullSurfaces` and
`HirotaSoliton` under standard Lean axioms.

## Main declarations (all in `namespace Papers.arxiv_2401_12841`)

- **General KdV specialization (`τ = τ₀`)**: `kdvSpecialization_zeroCurvature_iff`,
  `IsMovingNullSurfaceAt.kdv_A_B_eq`, `IsMovingNullSurfaceAt.kdv_c_pde`,
  `IsMovingNullSurfaceAt.kdv_curvatures`.
- **Logarithmic potential & Hirota equivalence (`τ₀ = 2`)**: `kdv_expanded_F_eq_hirota_deriv`,
  `kdv_expanded_F_iff`, `kdvLogPotential_f_g_h_eq`,
  `IsMovingNullSurfaceAt.kdvLogPotential_A_B_eq`, `IsMovingNullSurfaceAt.kdvLogPotential_c_pde`,
  `IsMovingNullSurfaceAt.kdvLogPotential_curvatures`.
- **Concrete witness & errata**: `exists_regular_kdvOneSoliton_nullSurface_witness`,
  `erratum_sec6_kdv_expanded_misprint`, `erratum_sec6_kdv_h_misprint`,
  `erratum_sec6_kdv_A_misprint`, `erratum_sec6_kdv_H_misprint`, `erratum_sec6_kdv_K_misprint`.

## Source correspondence

- `Nullcurves-January23-2024.tex`, Sec. 6.1 (lines 335–402): eqs. (338), (342), (346)–(347),
  (351), (355)–(356), (362), (366)–(367), (371), (381)–(386), (390)–(393), (397)–(401).

## Formalization Notes

- **Erratum #5 (Sec. 6.1, eqs. (366)–(367))**: Eqs. (366)–(367) print an extra factor `F` in
  `8 F F_{sss} F_s^2` (repaired: `8 F_{sss} F_s^2`) and misprint `2 F F_s F_s` in place of
  `2 F F_s F_{st}` (`erratum_sec6_kdv_expanded_misprint`).
- **Erratum #6 (Sec. 6.1, eq. (382))**: Eq. (382) prints `h = (4/F^2)[F F_{ss} - F_s^2]` instead
  of `8/F^2` (`erratum_sec6_kdv_h_misprint`).
- **Erratum #7 (Sec. 6.1, eq. (384))**: Eq. (384) omits the factor `1/2` in front of
  `(F^2 C_s / (F F_{ss} - F_s^2))_s` inside `A` (`erratum_sec6_kdv_A_misprint`).
- **Erratum #8 (Sec. 6.1, eq. (397))**: Eq. (397) omits `F^2` in the denominator of
  `2 A / (F^2 C) * (F F_{ss} - F_s^2)` inside `H` (`erratum_sec6_kdv_H_misprint`).
- **Erratum #9 (Sec. 6.1, eq. (400))**: Eq. (400) omits `(F F_{ss} - F_s^2)` in the denominator
  of `2 C_s / (C F (F F_{ss} - F_s^2)) * (3 F F_s F_{ss} - 2 F_s^3 - F^2 F_{sss})` inside `K`
  (`erratum_sec6_kdv_K_misprint`).
-/

public section

open scoped BigOperators Matrix Topology ContDiff

namespace Papers.arxiv_2401_12841

private lemma natCast_ne_infty (k : ℕ) : (k : ℕ∞ω) ≠ ∞ :=
  fun h ↦ ENat.natCast_ne_top k (WithTop.coe_inj.mp h)

private lemma contDiffAt_iteratedDeriv_slice {f : ℝ → ℝ} {n k : ℕ} {s : ℝ}
    (hf : ContDiffAt ℝ (n + k : ℕ) f s) : ContDiffAt ℝ n (iteratedDeriv k f) s := by
  induction k generalizing n with
  | zero => simpa only [add_zero, iteratedDeriv_zero] using hf
  | succ k ih =>
    have hk : ContDiffAt ℝ (n + 1 + k : ℕ) f s := by
      have h : n + 1 + k = n + (k + 1) := by omega
      rwa [h]
    have h1 := ih hk
    rw [iteratedDeriv_succ]
    exact h1.derivWithin (by push_cast; exact le_rfl)

private lemma hasDerivAt_iteratedDeriv_slice {f : ℝ → ℝ} {k : ℕ} {n : ℕ∞ω} {s : ℝ}
    (hf : ContDiffAt ℝ n f s) (hkn : ((k + 1 : ℕ) : ℕ∞ω) ≤ n) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f s) s := by
  have h1k : ((1 + k : ℕ) : ℕ∞ω) ≤ n := by
    have hcast : (1 + k : ℕ) = k + 1 := by omega
    rwa [hcast]
  have hcd : ContDiffAt ℝ 1 (iteratedDeriv k f) s :=
    contDiffAt_iteratedDeriv_slice (n := 1) (k := k) (hf.of_le (by exact_mod_cast h1k))
  rw [iteratedDeriv_succ]
  exact (hcd.differentiableAt one_ne_zero).hasDerivAt

private lemma slice_s_ev_kdv {P : ℝ × ℝ → Prop} {s t : ℝ} (hp : ∀ᶠ p in 𝓝 (s, t), P p) :
    ∀ᶠ y in 𝓝 s, P (y, t) :=
  (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hp

private lemma slice_t_ev_kdv {P : ℝ × ℝ → Prop} {s t : ℝ} (hp : ∀ᶠ p in 𝓝 (s, t), P p) :
    ∀ᶠ r in 𝓝 t, P (s, r) :=
  (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hp

/-! ### 1. General KdV Specialization (`τ = τ₀`, eqs. (338)–(356)) -/

section GeneralKdv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **KdV zero-curvature equivalence (eqs. (338) & (342))**: for constant torsion `τ(s, t) = τ₀`
with `f = -τ₀ κ_s`, `g = κ_{ss} - τ₀ κ²`, `h = -τ₀² κ`, `Matrix.IsZeroCurvatureAt` is
equivalent to the KdV equation `κ_t = κ_{sss} - 3 τ₀ κ κ_s`. -/
theorem kdvSpecialization_zeroCurvature_iff {κ : ℝ → ℝ → ℝ} {τ₀ s t : ℝ}
    (hκt : DifferentiableAt ℝ (fun r ↦ κ s r) t)
    (hκs : DifferentiableAt ℝ (fun y ↦ κ y t) s)
    (hκss : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ κ z t) y) s)
    (hκsss : DifferentiableAt ℝ (fun y ↦ iteratedDeriv 2 (fun z ↦ κ z t) y) s) :
    Matrix.IsZeroCurvatureAt (fun y r ↦ darbouxLambda3 (κ y r) τ₀)
      (fun y r ↦ movingTimeMat (-(τ₀ * deriv (fun z ↦ κ z r) y))
        (iteratedDeriv 2 (fun z ↦ κ z r) y - τ₀ * κ y r ^ 2) (-(τ₀ ^ 2 * κ y r))) s t ↔
      deriv (fun r ↦ κ s r) t = iteratedDeriv 3 (fun y ↦ κ y t) s -
        3 * τ₀ * κ s t * deriv (fun y ↦ κ y t) s := by
  have hf_diff : DifferentiableAt ℝ (fun y ↦ -(τ₀ * deriv (fun z ↦ κ z t) y)) s :=
    (hκss.const_mul τ₀).neg
  have hg_diff : DifferentiableAt ℝ
      (fun y ↦ iteratedDeriv 2 (fun z ↦ κ z t) y - τ₀ * κ y t ^ 2) s :=
    hκsss.sub ((hκs.pow 2).const_mul τ₀)
  have hh_diff : DifferentiableAt ℝ (fun y ↦ -(τ₀ ^ 2 * κ y t)) s :=
    (hκs.const_mul (τ₀ ^ 2)).neg
  rw [isZeroCurvatureAt_darboux3_iff hκt (differentiableAt_const _) hf_diff hg_diff hh_diff]
  have hf_drv : deriv (fun y ↦ -(τ₀ * deriv (fun z ↦ κ z t) y)) s =
      -(τ₀ * iteratedDeriv 2 (fun z ↦ κ z t) s) := by
    rw [deriv.fun_neg, deriv_const_mul_field, iteratedDeriv_succ, iteratedDeriv_one]
  have hg_drv : deriv (fun y ↦ iteratedDeriv 2 (fun z ↦ κ z t) y - τ₀ * κ y t ^ 2) s =
      iteratedDeriv 3 (fun z ↦ κ z t) s - 2 * τ₀ * κ s t * deriv (fun z ↦ κ z t) s := by
    have hd := (hκsss.hasDerivAt.sub ((hκs.hasDerivAt.pow 2).const_mul τ₀)).deriv
    change deriv (fun y ↦ iteratedDeriv 2 (fun z ↦ κ z t) y - τ₀ * κ y t ^ 2) s = _ at hd
    rw [hd, ← iteratedDeriv_succ]
    ring
  have hh_drv : deriv (fun y ↦ -(τ₀ ^ 2 * κ y t)) s = -(τ₀ ^ 2 * deriv (fun z ↦ κ z t) s) := by
    rw [deriv.fun_neg, deriv_const_mul_field]
  rw [hf_drv, hg_drv, hh_drv, deriv_const]
  refine ⟨fun ⟨hk, _, _⟩ ↦ by linarith, fun hk ↦ ⟨by linarith, by ring, by ring⟩⟩

/-- KdV coefficient formulas for `A` and `B` (eqs. (346)–(347)). -/
theorem IsMovingNullSurfaceAt.kdv_A_B_eq {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {κ A B C : ℝ → ℝ → ℝ} {τ₀ s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ (fun _ _ ↦ τ₀)
      (fun y r ↦ -(τ₀ * deriv (fun z ↦ κ z r) y))
      (fun y r ↦ iteratedDeriv 2 (fun z ↦ κ z r) y - τ₀ * κ y r ^ 2)
      (fun y r ↦ -(τ₀ ^ 2 * κ y r)) A B C s t)
    (hκ : ∀ᶠ y in 𝓝 s, κ y t ≠ 0) :
    B s t = deriv (fun y ↦ C y t) s / κ s t ∧
      A s t = (τ₀ * C s t - deriv (fun y ↦ deriv (fun z ↦ C z t) y / κ y t) s +
        (iteratedDeriv 2 (fun y ↦ κ y t) s - τ₀ * κ s t ^ 2)) / κ s t :=
  ⟨hS.solve_B_eq hκ.self_of_nhds, hS.solve_A_eq hκ⟩

/-- KdV compatibility PDE for `C` (eq. (351)). -/
theorem IsMovingNullSurfaceAt.kdv_c_pde {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {κ A B C : ℝ → ℝ → ℝ} {τ₀ s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ (fun _ _ ↦ τ₀)
      (fun y r ↦ -(τ₀ * deriv (fun z ↦ κ z r) y))
      (fun y r ↦ iteratedDeriv 2 (fun z ↦ κ z r) y - τ₀ * κ y r ^ 2)
      (fun y r ↦ -(τ₀ ^ 2 * κ y r)) A B C s t)
    (hκ : ∀ᶠ y in 𝓝 s, κ y t ≠ 0) :
    deriv (fun y ↦ (τ₀ / κ y t) * C y t -
        (1 / κ y t) * deriv (fun z ↦ deriv (fun w ↦ C w t) z / κ z t) y +
        (iteratedDeriv 2 (fun z ↦ κ z t) y - τ₀ * κ y t ^ 2) / κ y t) s +
      (τ₀ / κ s t) * deriv (fun y ↦ C y t) s = -(τ₀ * deriv (fun y ↦ κ y t) s) :=
  hS.c_pde hκ

/-- KdV mean and Gauss curvatures (eqs. (355)–(356)) deduced from `nullSurface_curvatures_deriv`.
-/
theorem IsMovingNullSurfaceAt.kdv_curvatures {η : V →L[ℝ] V →L[ℝ] ℝ}
    (hη : η.toBilinForm.IsSymm) {x tVec nVec bVec : ℝ → ℝ → V}
    {κ A B C : ℝ → ℝ → ℝ} {τ₀ ε s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ (fun _ _ ↦ τ₀)
      (fun y r ↦ -(τ₀ * deriv (fun z ↦ κ z r) y))
      (fun y r ↦ iteratedDeriv 2 (fun z ↦ κ z r) y - τ₀ * κ y r ^ 2)
      (fun y r ↦ -(τ₀ ^ 2 * κ y r)) A B C s t)
    (hε : ε ^ 2 = 1) (hC : C s t ≠ 0) (hκ : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), κ p.1 p.2 ≠ 0) :
    let N := nullSurfaceNormal ε B C tVec nVec
    let W := nullSurfaceWeingarten ε κ (fun _ _ ↦ τ₀)
      (fun y r ↦ -(τ₀ * deriv (fun z ↦ κ z r) y))
      (fun y r ↦ iteratedDeriv 2 (fun z ↦ κ z r) y - τ₀ * κ y r ^ 2)
      (fun y r ↦ -(τ₀ ^ 2 * κ y r)) A B C s t
    PseudoEuclidean.bilinWeingartenMeanCurvature W =
        (ε / 2) * (deriv (fun y ↦ deriv (fun z ↦ C z t) y / (κ y t * C y t)) s -
          (κ s t / C s t) * A s t - τ₀ +
          (iteratedDeriv 2 (fun y ↦ κ y t) s - τ₀ * κ s t ^ 2) / C s t) ∧
      -PseudoEuclidean.bilinMeanCurvature η x N s t =
        (ε / 2) * (deriv (fun y ↦ deriv (fun z ↦ C z t) y / (κ y t * C y t)) s -
          (κ s t / C s t) * A s t - τ₀ +
          (iteratedDeriv 2 (fun y ↦ κ y t) s - τ₀ * κ s t ^ 2) / C s t) ∧
      PseudoEuclidean.bilinGaussCurvature η x N s t =
        ((iteratedDeriv 2 (fun y ↦ κ y t) s - τ₀ * κ s t ^ 2) / C s t) *
          (deriv (fun y ↦ deriv (fun z ↦ C z t) y / (κ y t * C y t)) s - τ₀) -
        (κ s t / C s t) *
          (deriv (fun r ↦ deriv (fun z ↦ C z r) s / (κ s r * C s r)) t -
            (deriv (fun y ↦ C y t) s / (κ s t * C s t)) *
              (τ₀ * deriv (fun y ↦ κ y t) s) + τ₀ ^ 2 * κ s t) := by
  have ⟨hW_tr, hH_eq, hK_eq⟩ := nullSurface_curvatures_deriv hη hS hε hC hκ
  refine ⟨hW_tr, hH_eq, ?_⟩
  rw [hK_eq]; congr 1; ring

end GeneralKdv

/-! ### 2. Expanded 5th-Order PDE and Hirota Bilinear Equivalence (`τ₀ = 2`) -/

section HirotaExpansion

/-- Exact 5th-order expansion of `∂_s ((D_s^4 - D_s D_t){F · F} / F^2)` (repaired eqs.
(366)–(367) and eq. (371)). -/
theorem kdv_expanded_F_eq_hirota_deriv {F : ℝ → ℝ → ℝ} {s t : ℝ}
    (hF : ContDiffAt ℝ 5 (Function.uncurry F) (s, t)) (hF0 : F s t ≠ 0) :
    deriv (fun u ↦ (Hirota.hirotaD2 4 0 F F u t - Hirota.hirotaD2 1 1 F F u t) / F u t ^ 2) s =
      (2 / F s t ^ 3) *
        (F s t ^ 2 * iteratedDeriv 5 (fun u ↦ F u t) s -
          5 * F s t * deriv (fun u ↦ F u t) s * iteratedDeriv 4 (fun u ↦ F u t) s +
          2 * F s t * iteratedDeriv 2 (fun u ↦ F u t) s * iteratedDeriv 3 (fun u ↦ F u t) s +
          8 * iteratedDeriv 3 (fun u ↦ F u t) s * deriv (fun u ↦ F u t) s ^ 2 -
          6 * deriv (fun u ↦ F u t) s * iteratedDeriv 2 (fun u ↦ F u t) s ^ 2 -
          F s t ^ 2 * Hirota.partialST 2 1 F s t +
          F s t * deriv (fun r ↦ F s r) t * iteratedDeriv 2 (fun u ↦ F u t) s +
          2 * F s t * deriv (fun u ↦ F u t) s * Hirota.partialST 1 1 F s t -
          2 * deriv (fun u ↦ F u t) s ^ 2 * deriv (fun r ↦ F s r) t) := by
  have hslice : ContDiffAt ℝ 5 (fun u ↦ F u t) s :=
    hF.comp s ((contDiffAt_id (𝕜 := ℝ)).prodMk (contDiffAt_const (𝕜 := ℝ)))
  have hf0 : HasDerivAt (fun u ↦ F u t) (deriv (fun u ↦ F u t) s) s :=
    (hslice.differentiableAt (by norm_num)).hasDerivAt
  have hf1 : HasDerivAt (fun u ↦ deriv (fun y ↦ F y t) u)
      (iteratedDeriv 2 (fun u ↦ F u t) s) s := by
    simpa only [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_slice hslice (k := 1) (by norm_num)
  have hf2 : HasDerivAt (fun u ↦ iteratedDeriv 2 (fun y ↦ F y t) u)
      (iteratedDeriv 3 (fun u ↦ F u t) s) s :=
    hasDerivAt_iteratedDeriv_slice hslice (k := 2) (by norm_num)
  have hf3 : HasDerivAt (fun u ↦ iteratedDeriv 3 (fun y ↦ F y t) u)
      (iteratedDeriv 4 (fun u ↦ F u t) s) s :=
    hasDerivAt_iteratedDeriv_slice hslice (k := 3) (by norm_num)
  have hf4 : HasDerivAt (fun u ↦ iteratedDeriv 4 (fun y ↦ F y t) u)
      (iteratedDeriv 5 (fun u ↦ F u t) s) s :=
    hasDerivAt_iteratedDeriv_slice hslice (k := 4) (by norm_num)
  have hft : HasDerivAt (fun u ↦ deriv (fun r ↦ F u r) t) (Hirota.partialST 1 1 F s t) s := by
    simpa only [Hirota.partialST_zero_one] using
      Hirota.hasDerivAt_partialST_fst (m := 0) (n := 1) (hF.of_le (by norm_num))
  have hfst : HasDerivAt (fun u ↦ Hirota.partialST 1 1 F u t) (Hirota.partialST 2 1 F s t) s :=
    Hirota.hasDerivAt_partialST_fst (m := 1) (n := 1) (hF.of_le (by norm_num))
  have hfun : (fun u ↦ (Hirota.hirotaD2 4 0 F F u t - Hirota.hirotaD2 1 1 F F u t) / F u t ^ 2) =
      fun u ↦ 2 * (F u t * iteratedDeriv 4 (fun y ↦ F y t) u -
        4 * deriv (fun y ↦ F y t) u * iteratedDeriv 3 (fun y ↦ F y t) u +
        3 * iteratedDeriv 2 (fun y ↦ F y t) u ^ 2 -
        F u t * Hirota.partialST 1 1 F u t +
        deriv (fun y ↦ F y t) u * deriv (fun r ↦ F u r) t) / F u t ^ 2 := by
    ext u; rw [Hirota.hirotaD2_four_zero, Hirota.hirotaD2_one_one]; ring
  have hnum := (((((hf0.fun_mul hf4).fun_sub ((hf1.const_mul 4).fun_mul hf3)).fun_add
    ((hf2.fun_pow 2).const_mul 3)).fun_sub (hf0.fun_mul hfst)).fun_add
    (hf1.fun_mul hft)).const_mul 2
  have hd := (hnum.fun_div (hf0.fun_pow 2) (pow_ne_zero 2 hF0)).deriv
  rw [hfun, hd]; field_simp [hF0]; ring

/-- Equivalence between KdV (eq. (338) with `τ₀ = 2`) for `κ = kdvLogPotential F`, the repaired
5th-order PDE (eqs. (366)–(367)), and the Hirota bilinear derivative equation (eq. (371)). -/
theorem kdv_expanded_F_iff {F : ℝ → ℝ → ℝ} {s t : ℝ}
    (hF : ContDiffAt ℝ 5 (Function.uncurry F) (s, t)) (hF0 : F s t ≠ 0) :
    let κ := Hirota.kdvLogPotential F
    (deriv (fun r ↦ κ s r) t = iteratedDeriv 3 (fun u ↦ κ u t) s -
        6 * κ s t * deriv (fun u ↦ κ u t) s ↔
      (2 / F s t ^ 3) *
        (F s t ^ 2 * iteratedDeriv 5 (fun u ↦ F u t) s -
          5 * F s t * deriv (fun u ↦ F u t) s * iteratedDeriv 4 (fun u ↦ F u t) s +
          2 * F s t * iteratedDeriv 2 (fun u ↦ F u t) s * iteratedDeriv 3 (fun u ↦ F u t) s +
          8 * iteratedDeriv 3 (fun u ↦ F u t) s * deriv (fun u ↦ F u t) s ^ 2 -
          6 * deriv (fun u ↦ F u t) s * iteratedDeriv 2 (fun u ↦ F u t) s ^ 2 -
          F s t ^ 2 * Hirota.partialST 2 1 F s t +
          F s t * deriv (fun r ↦ F s r) t * iteratedDeriv 2 (fun u ↦ F u t) s +
          2 * F s t * deriv (fun u ↦ F u t) s * Hirota.partialST 1 1 F s t -
          2 * deriv (fun u ↦ F u t) s ^ 2 * deriv (fun r ↦ F s r) t) = 0) ∧
    ((2 / F s t ^ 3) *
        (F s t ^ 2 * iteratedDeriv 5 (fun u ↦ F u t) s -
          5 * F s t * deriv (fun u ↦ F u t) s * iteratedDeriv 4 (fun u ↦ F u t) s +
          2 * F s t * iteratedDeriv 2 (fun u ↦ F u t) s * iteratedDeriv 3 (fun u ↦ F u t) s +
          8 * iteratedDeriv 3 (fun u ↦ F u t) s * deriv (fun u ↦ F u t) s ^ 2 -
          6 * deriv (fun u ↦ F u t) s * iteratedDeriv 2 (fun u ↦ F u t) s ^ 2 -
          F s t ^ 2 * Hirota.partialST 2 1 F s t +
          F s t * deriv (fun r ↦ F s r) t * iteratedDeriv 2 (fun u ↦ F u t) s +
          2 * F s t * deriv (fun u ↦ F u t) s * Hirota.partialST 1 1 F s t -
          2 * deriv (fun u ↦ F u t) s ^ 2 * deriv (fun r ↦ F s r) t) = 0 ↔
      deriv (fun u ↦ (Hirota.hirotaD2 4 0 F F u t - Hirota.hirotaD2 1 1 F F u t) /
        F u t ^ 2) s = 0) := by
  have hid := Hirota.kdv_bilinear_identity hF hF0
  have hexp := kdv_expanded_F_eq_hirota_deriv hF hF0
  exact ⟨⟨fun hk ↦ by linarith, fun hpde ↦ by linarith⟩,
    ⟨fun hpde ↦ by linarith, fun hhir ↦ by linarith⟩⟩

private noncomputable def solE (θ : ℝ) : ℝ := 2 * Real.exp θ

private lemma hasDerivAt_solE (θ : ℝ) : HasDerivAt solE (solE θ) θ :=
  (Real.hasDerivAt_exp θ).const_mul 2

private lemma solE_shift_iteratedDeriv (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun u ↦ solE (u + t)) = fun u ↦ solE (u + t) := by
  induction j with
  | zero => simp
  | succ j hj =>
    rw [iteratedDeriv_succ, hj]
    ext u
    have hd := ((hasDerivAt_solE (u + t)).comp u ((hasDerivAt_id' u).add_const t)).deriv
    simpa only [Function.comp_def, mul_one] using hd

private lemma solTau_eq (s t : ℝ) :
    Hirota.kdvOneSolitonTau 1 1 (Real.log 2) s t = 1 + solE (s + t) := by
  simp only [Hirota.kdvOneSolitonTau_apply, solE, one_mul]
  rw [Real.exp_add, Real.exp_log two_pos]; ring

private lemma solTau_contDiff5 :
    ContDiff ℝ 5 (Function.uncurry (Hirota.kdvOneSolitonTau 1 1 (Real.log 2))) := by
  have heq : Function.uncurry (Hirota.kdvOneSolitonTau 1 1 (Real.log 2)) =
      fun q : ℝ × ℝ ↦ 1 + solE (q.1 + q.2) := by
    ext q; exact solTau_eq q.1 q.2
  rw [heq]
  exact contDiff_const.add (contDiff_const.mul (contDiff_fst.add contDiff_snd).exp)

private lemma solTau_iteratedDeriv_s {k : ℕ} (hk : 0 < k) (s t : ℝ) :
    iteratedDeriv k (fun u ↦ Hirota.kdvOneSolitonTau 1 1 (Real.log 2) u t) s = solE (s + t) := by
  have hF : (fun u ↦ Hirota.kdvOneSolitonTau 1 1 (Real.log 2) u t) = fun u ↦ 1 + solE (u + t) :=
    funext fun u ↦ solTau_eq u t
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hd1 : deriv (fun u ↦ 1 + solE (u + t)) = fun u ↦ solE (u + t) := by
    ext u
    have hd := (((hasDerivAt_solE (u + t)).comp u
      ((hasDerivAt_id' u).add_const t)).const_add 1).deriv
    simpa only [Function.comp_def, mul_one] using hd
  rw [hF, iteratedDeriv_succ', hd1, solE_shift_iteratedDeriv]

private lemma solTau_deriv_t (s t : ℝ) :
    deriv (fun r ↦ Hirota.kdvOneSolitonTau 1 1 (Real.log 2) s r) t = solE (s + t) := by
  have hF : (fun r ↦ Hirota.kdvOneSolitonTau 1 1 (Real.log 2) s r) = fun r ↦ 1 + solE (s + r) :=
    funext fun r ↦ solTau_eq s r
  have hd := (((hasDerivAt_solE (s + t)).comp t
    ((hasDerivAt_id' t).const_add s)).const_add 1).deriv
  rw [hF]
  simpa only [Function.comp_def, mul_one] using hd

private lemma solTau_partialST_1 (m : ℕ) (s t : ℝ) :
    Hirota.partialST m 1 (Hirota.kdvOneSolitonTau 1 1 (Real.log 2)) s t = solE (s + t) := by
  rw [Hirota.partialST_apply]
  have hinner : (fun y ↦ iteratedDeriv 1
      (fun r ↦ Hirota.kdvOneSolitonTau 1 1 (Real.log 2) y r) t) = fun y ↦ solE (y + t) := by
    ext y; rw [iteratedDeriv_one, solTau_deriv_t]
  rw [hinner, solE_shift_iteratedDeriv]

/-- **Erratum #5 (Sec. 6.1, eqs. (366)–(367))**: On the KdV one-soliton
`F(s, t) = 1 + 2 exp(s + t)` at `(0, 0)`, `κ = kdvLogPotential F` solves KdV and the repaired
5th-order equation vanishes, whereas the misprinted eqs. (366)–(367) (with `8 F F_{sss} F_s^2`
and `2 F F_s^2`) is nonzero (`256 / 27 ≠ 0`). -/
theorem erratum_sec6_kdv_expanded_misprint :
    let F := Hirota.kdvOneSolitonTau 1 1 (Real.log 2)
    let κ := Hirota.kdvLogPotential F
    F 0 0 ≠ 0 ∧
      deriv (fun r ↦ κ 0 r) 0 = iteratedDeriv 3 (fun u ↦ κ u 0) 0 -
        6 * κ 0 0 * deriv (fun u ↦ κ u 0) 0 ∧
      (2 / F 0 0 ^ 3) *
        (F 0 0 ^ 2 * iteratedDeriv 5 (fun u ↦ F u 0) 0 -
          5 * F 0 0 * deriv (fun u ↦ F u 0) 0 * iteratedDeriv 4 (fun u ↦ F u 0) 0 +
          2 * F 0 0 * iteratedDeriv 2 (fun u ↦ F u 0) 0 * iteratedDeriv 3 (fun u ↦ F u 0) 0 +
          8 * iteratedDeriv 3 (fun u ↦ F u 0) 0 * deriv (fun u ↦ F u 0) 0 ^ 2 -
          6 * deriv (fun u ↦ F u 0) 0 * iteratedDeriv 2 (fun u ↦ F u 0) 0 ^ 2 -
          F 0 0 ^ 2 * Hirota.partialST 2 1 F 0 0 +
          F 0 0 * deriv (fun r ↦ F 0 r) 0 * iteratedDeriv 2 (fun u ↦ F u 0) 0 +
          2 * F 0 0 * deriv (fun u ↦ F u 0) 0 * Hirota.partialST 1 1 F 0 0 -
          2 * deriv (fun u ↦ F u 0) 0 ^ 2 * deriv (fun r ↦ F 0 r) 0) = 0 ∧
      (2 / F 0 0 ^ 3) *
        (F 0 0 ^ 2 * iteratedDeriv 5 (fun u ↦ F u 0) 0 -
          5 * F 0 0 * deriv (fun u ↦ F u 0) 0 * iteratedDeriv 4 (fun u ↦ F u 0) 0 +
          2 * F 0 0 * iteratedDeriv 2 (fun u ↦ F u 0) 0 * iteratedDeriv 3 (fun u ↦ F u 0) 0 +
          8 * F 0 0 * iteratedDeriv 3 (fun u ↦ F u 0) 0 * deriv (fun u ↦ F u 0) 0 ^ 2 -
          6 * deriv (fun u ↦ F u 0) 0 * iteratedDeriv 2 (fun u ↦ F u 0) 0 ^ 2 -
          F 0 0 ^ 2 * Hirota.partialST 2 1 F 0 0 +
          F 0 0 * deriv (fun r ↦ F 0 r) 0 * iteratedDeriv 2 (fun u ↦ F u 0) 0 +
          2 * F 0 0 * deriv (fun u ↦ F u 0) 0 * deriv (fun u ↦ F u 0) 0 -
          2 * deriv (fun u ↦ F u 0) 0 ^ 2 * deriv (fun r ↦ F 0 r) 0) ≠ 0 := by
  intro F κ
  have hF0_val : F 0 0 = 3 := by dsimp only [F]; rw [solTau_eq]; simp [solE]; norm_num
  have hF0 : F 0 0 ≠ 0 := by rw [hF0_val]; norm_num
  have hkdv0 : deriv (fun r ↦ κ 0 r) 0 - iteratedDeriv 3 (fun u ↦ κ u 0) 0 +
      6 * κ 0 0 * deriv (fun u ↦ κ u 0) 0 = 0 := by
    have hk := Hirota.kdv_kdvOneSolitonTau 1 (Real.log 2) 0 0
    have hpow : (1 : ℝ) ^ 3 = 1 := by norm_num
    rw [hpow] at hk; exact hk
  have hkdv : deriv (fun r ↦ κ 0 r) 0 =
      iteratedDeriv 3 (fun u ↦ κ u 0) 0 - 6 * κ 0 0 * deriv (fun u ↦ κ u 0) 0 := by linarith
  have hrep := (kdv_expanded_F_iff solTau_contDiff5.contDiffAt hF0).1.mp hkdv
  have hE0 : solE 0 = 2 := by simp [solE]
  have hd_s : ∀ k, 0 < k → iteratedDeriv k (fun u ↦ F u 0) 0 = 2 := fun k hk ↦ by
    have h := solTau_iteratedDeriv_s hk 0 0; rwa [zero_add, hE0] at h
  have hd1s : deriv (fun u ↦ F u 0) 0 = 2 := by
    simpa only [iteratedDeriv_one] using hd_s 1 one_pos
  have hd1t : deriv (fun r ↦ F 0 r) 0 = 2 := by
    have h := solTau_deriv_t 0 0; rwa [zero_add, hE0] at h
  have h21 : Hirota.partialST 2 1 F 0 0 = 2 := by
    have h := solTau_partialST_1 2 0 0; rwa [zero_add, hE0] at h
  refine ⟨hF0, hkdv, hrep, ?_⟩
  rw [hF0_val, hd1s, hd_s 2 (by norm_num), hd_s 3 (by norm_num), hd_s 4 (by norm_num),
    hd_s 5 (by norm_num), hd1t, h21]
  norm_num

end HirotaExpansion

/-! ### 3. Explicit `F`-Formulas for `g, h, f, A, B`, `C`-PDE, `H, K` (eqs. (381)–(401)) -/

section ExplicitFFormulas

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma kdvLogPotential_eq_nhds_s {F : ℝ → ℝ → ℝ} {s t : ℝ}
    (hF : ContDiffAt ℝ 4 (fun u ↦ F u t) s) (hF0 : F s t ≠ 0) :
    ∀ᶠ y in 𝓝 s, Hirota.kdvLogPotential F y t =
      -2 * (F y t * iteratedDeriv 2 (fun u ↦ F u t) y -
        deriv (fun u ↦ F u t) y ^ 2) / F y t ^ 2 := by
  have hne := hF.continuousAt.eventually_ne hF0
  have hcd := hF.eventually (natCast_ne_infty 4)
  filter_upwards [hne, hcd] with y hy0 hycd
  exact Hirota.kdvLogPotential_eq (hycd.of_le (by norm_num)) hy0

/-- Explicit `F`-formulas for `f, g, h` (eqs. (381), repaired (382), (383)) when `τ₀ = 2` and
`κ = Hirota.kdvLogPotential F`. -/
theorem kdvLogPotential_f_g_h_eq {F : ℝ → ℝ → ℝ} {s t : ℝ}
    (hF : ContDiffAt ℝ 4 (fun u ↦ F u t) s) (hF0 : F s t ≠ 0) :
    let κ := Hirota.kdvLogPotential F
    (-(2 * deriv (fun u ↦ κ u t) s) = (4 / F s t ^ 3) *
      (2 * deriv (fun u ↦ F u t) s ^ 3 -
        3 * F s t * deriv (fun u ↦ F u t) s * iteratedDeriv 2 (fun u ↦ F u t) s +
        F s t ^ 2 * iteratedDeriv 3 (fun u ↦ F u t) s)) ∧
    (iteratedDeriv 2 (fun u ↦ κ u t) s - 2 * κ s t ^ 2 = (2 / F s t ^ 4) *
      (2 * deriv (fun u ↦ F u t) s ^ 4 -
        F s t ^ 2 * iteratedDeriv 2 (fun u ↦ F u t) s ^ 2 -
        4 * F s t * deriv (fun u ↦ F u t) s ^ 2 * iteratedDeriv 2 (fun u ↦ F u t) s +
        4 * F s t ^ 2 * deriv (fun u ↦ F u t) s * iteratedDeriv 3 (fun u ↦ F u t) s -
        F s t ^ 3 * iteratedDeriv 4 (fun u ↦ F u t) s)) ∧
    (-(2 ^ 2 * κ s t) = (8 / F s t ^ 2) *
      (F s t * iteratedDeriv 2 (fun u ↦ F u t) s - deriv (fun u ↦ F u t) s ^ 2)) := by
  intro κ
  have hne := hF.continuousAt.eventually_ne hF0
  have hcd := hF.eventually (natCast_ne_infty 4)
  have hev_κ := kdvLogPotential_eq_nhds_s hF hF0
  have hdκ_ev : (fun y ↦ deriv (fun u ↦ κ u t) y) =ᶠ[𝓝 s] fun y ↦ -(2 / F y t ^ 3) *
      (2 * deriv (fun u ↦ F u t) y ^ 3 -
        3 * F y t * deriv (fun u ↦ F u t) y * iteratedDeriv 2 (fun u ↦ F u t) y +
        F y t ^ 2 * iteratedDeriv 3 (fun u ↦ F u t) y) := by
    filter_upwards [hev_κ.eventually_nhds, hne, hcd] with y hevy hy0 hycd
    have hf0 : HasDerivAt (fun u ↦ F u t) (deriv (fun u ↦ F u t) y) y :=
      (hycd.differentiableAt (by norm_num)).hasDerivAt
    have hf1 : HasDerivAt (fun u ↦ deriv (fun z ↦ F z t) u)
        (iteratedDeriv 2 (fun u ↦ F u t) y) y := by
      simpa only [iteratedDeriv_one] using
        hasDerivAt_iteratedDeriv_slice hycd (k := 1) (by norm_num)
    have hf2 : HasDerivAt (fun u ↦ iteratedDeriv 2 (fun z ↦ F z t) u)
        (iteratedDeriv 3 (fun u ↦ F u t) y) y :=
      hasDerivAt_iteratedDeriv_slice hycd (k := 2) (by norm_num)
    have hd := ((((hf0.fun_mul hf2).fun_sub (hf1.fun_pow 2)).const_mul (-2)).fun_div
      (hf0.fun_pow 2) (pow_ne_zero 2 hy0)).deriv
    have hevy' : (fun u ↦ κ u t) =ᶠ[𝓝 y] fun u ↦ -2 * (F u t *
        iteratedDeriv 2 (fun z ↦ F z t) u - deriv (fun z ↦ F z t) u ^ 2) / F u t ^ 2 := hevy
    rw [hevy'.deriv_eq, hd]
    field_simp [hy0]
    ring
  have hf_eq : -(2 * deriv (fun u ↦ κ u t) s) = (4 / F s t ^ 3) *
      (2 * deriv (fun u ↦ F u t) s ^ 3 -
        3 * F s t * deriv (fun u ↦ F u t) s * iteratedDeriv 2 (fun u ↦ F u t) s +
        F s t ^ 2 * iteratedDeriv 3 (fun u ↦ F u t) s) := by
    have h0 := hdκ_ev.self_of_nhds
    dsimp only at h0
    rw [h0]; ring
  have hκ_s : κ s t = -2 * (F s t * iteratedDeriv 2 (fun u ↦ F u t) s -
      deriv (fun u ↦ F u t) s ^ 2) / F s t ^ 2 := hev_κ.self_of_nhds
  have hg_eq : iteratedDeriv 2 (fun u ↦ κ u t) s - 2 * κ s t ^ 2 = (2 / F s t ^ 4) *
      (2 * deriv (fun u ↦ F u t) s ^ 4 -
        F s t ^ 2 * iteratedDeriv 2 (fun u ↦ F u t) s ^ 2 -
        4 * F s t * deriv (fun u ↦ F u t) s ^ 2 * iteratedDeriv 2 (fun u ↦ F u t) s +
        4 * F s t ^ 2 * deriv (fun u ↦ F u t) s * iteratedDeriv 3 (fun u ↦ F u t) s -
        F s t ^ 3 * iteratedDeriv 4 (fun u ↦ F u t) s) := by
    have hf0 : HasDerivAt (fun u ↦ F u t) (deriv (fun u ↦ F u t) s) s :=
      (hF.differentiableAt (by norm_num)).hasDerivAt
    have hf1 : HasDerivAt (fun u ↦ deriv (fun z ↦ F z t) u)
        (iteratedDeriv 2 (fun u ↦ F u t) s) s := by
      simpa only [iteratedDeriv_one] using
        hasDerivAt_iteratedDeriv_slice hF (k := 1) (by norm_num)
    have hf2 : HasDerivAt (fun u ↦ iteratedDeriv 2 (fun z ↦ F z t) u)
        (iteratedDeriv 3 (fun u ↦ F u t) s) s :=
      hasDerivAt_iteratedDeriv_slice hF (k := 2) (by norm_num)
    have hf3 : HasDerivAt (fun u ↦ iteratedDeriv 3 (fun z ↦ F z t) u)
        (iteratedDeriv 4 (fun u ↦ F u t) s) s :=
      hasDerivAt_iteratedDeriv_slice hF (k := 3) (by norm_num)
    have hnum := ((((hf1.fun_pow 3).const_mul 2).fun_sub
      (((hf0.const_mul 3).fun_mul hf1).fun_mul hf2)).fun_add
      ((hf0.fun_pow 2).fun_mul hf3)).const_mul (-2)
    have hd2 := (hnum.fun_div (hf0.fun_pow 3) (pow_ne_zero 3 hF0)).deriv
    have hrewrite : (fun y ↦ -(2 / F y t ^ 3) *
        (2 * deriv (fun u ↦ F u t) y ^ 3 -
          3 * F y t * deriv (fun u ↦ F u t) y * iteratedDeriv 2 (fun u ↦ F u t) y +
          F y t ^ 2 * iteratedDeriv 3 (fun u ↦ F u t) y)) =
        fun y ↦ -2 * (2 * deriv (fun u ↦ F u t) y ^ 3 -
          3 * F y t * deriv (fun u ↦ F u t) y * iteratedDeriv 2 (fun u ↦ F u t) y +
          F y t ^ 2 * iteratedDeriv 3 (fun u ↦ F u t) y) / F y t ^ 3 := by
      ext y; ring
    have hκss :
        iteratedDeriv 2 (fun u ↦ κ u t) s = deriv (fun y ↦ deriv (fun u ↦ κ u t) y) s := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hκss, hdκ_ev.deriv_eq, hrewrite, hd2, hκ_s]
    field_simp [hF0]
    ring
  have hh_eq : -(2 ^ 2 * κ s t) = (8 / F s t ^ 2) *
      (F s t * iteratedDeriv 2 (fun u ↦ F u t) s - deriv (fun u ↦ F u t) s ^ 2) := by
    rw [hκ_s]; ring
  exact ⟨hf_eq, hg_eq, hh_eq⟩

private lemma kdvLogPotential_ne_nhds_s {F : ℝ → ℝ → ℝ} {s t : ℝ}
    (hF : ContDiffAt ℝ 4 (fun u ↦ F u t) s) (hF0 : F s t ≠ 0)
    (hQ0 : F s t * iteratedDeriv 2 (fun u ↦ F u t) s - deriv (fun u ↦ F u t) s ^ 2 ≠ 0) :
    ∀ᶠ y in 𝓝 s, Hirota.kdvLogPotential F y t ≠ 0 ∧ F y t ≠ 0 ∧
      F y t * iteratedDeriv 2 (fun u ↦ F u t) y - deriv (fun u ↦ F u t) y ^ 2 ≠ 0 := by
  have hQ_cont : ContinuousAt (fun y ↦ F y t * iteratedDeriv 2 (fun u ↦ F u t) y -
      deriv (fun u ↦ F u t) y ^ 2) s := by
    have h0 := hF.continuousAt
    have h1 := (contDiffAt_iteratedDeriv_slice (n := 3) (k := 1) hF).continuousAt
    have h2 := (contDiffAt_iteratedDeriv_slice (n := 2) (k := 2) hF).continuousAt
    simp only [iteratedDeriv_one] at h1
    exact (h0.mul h2).sub (h1.pow 2)
  filter_upwards [kdvLogPotential_eq_nhds_s hF hF0, hF.continuousAt.eventually_ne hF0,
    hQ_cont.eventually_ne hQ0] with y hyκ hyF hyQ
  refine ⟨?_, hyF, hyQ⟩
  rw [hyκ]
  exact div_ne_zero (mul_ne_zero (by norm_num) hyQ) (pow_ne_zero 2 hyF)

/-- Explicit `F`-formulas for `A` and `B` (repaired eq. (384)–(385) and eq. (386)). -/
theorem IsMovingNullSurfaceAt.kdvLogPotential_A_B_eq {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {F A B C : ℝ → ℝ → ℝ} {s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec (Hirota.kdvLogPotential F) (fun _ _ ↦ 2)
      (fun y r ↦ -(2 * deriv (fun z ↦ Hirota.kdvLogPotential F z r) y))
      (fun y r ↦ iteratedDeriv 2 (fun z ↦ Hirota.kdvLogPotential F z r) y -
        2 * Hirota.kdvLogPotential F y r ^ 2)
      (fun y r ↦ -(2 ^ 2 * Hirota.kdvLogPotential F y r)) A B C s t)
    (hF : ContDiffAt ℝ 4 (fun u ↦ F u t) s) (hF0 : F s t ≠ 0)
    (hQ0 : F s t * iteratedDeriv 2 (fun u ↦ F u t) s - deriv (fun u ↦ F u t) s ^ 2 ≠ 0) :
    B s t = -(F s t ^ 2 * deriv (fun y ↦ C y t) s /
      (2 * (F s t * iteratedDeriv 2 (fun u ↦ F u t) s - deriv (fun u ↦ F u t) s ^ 2))) ∧
      A s t = -(F s t ^ 2 /
        (2 * (F s t * iteratedDeriv 2 (fun u ↦ F u t) s - deriv (fun u ↦ F u t) s ^ 2))) *
        (2 * C s t + (1 / 2) * deriv (fun y ↦ F y t ^ 2 * deriv (fun z ↦ C z t) y /
          (F y t * iteratedDeriv 2 (fun u ↦ F u t) y - deriv (fun u ↦ F u t) y ^ 2)) s +
          (2 / F s t ^ 4) * (2 * deriv (fun u ↦ F u t) s ^ 4 -
            F s t ^ 2 * iteratedDeriv 2 (fun u ↦ F u t) s ^ 2 -
            4 * F s t * deriv (fun u ↦ F u t) s ^ 2 * iteratedDeriv 2 (fun u ↦ F u t) s +
            4 * F s t ^ 2 * deriv (fun u ↦ F u t) s * iteratedDeriv 3 (fun u ↦ F u t) s -
            F s t ^ 3 * iteratedDeriv 4 (fun u ↦ F u t) s)) := by
  have hne_s := kdvLogPotential_ne_nhds_s hF hF0 hQ0
  obtain ⟨hB_eq, hA_eq⟩ := hS.kdv_A_B_eq (hne_s.mono fun _ hy ↦ hy.1)
  have ⟨_, hg_eq, _⟩ := kdvLogPotential_f_g_h_eq hF hF0
  have hκ_val := (kdvLogPotential_eq_nhds_s hF hF0).self_of_nhds
  have hev_div : (fun y ↦ deriv (fun z ↦ C z t) y / Hirota.kdvLogPotential F y t) =ᶠ[𝓝 s]
      fun y ↦ -(1 / 2) * (F y t ^ 2 * deriv (fun z ↦ C z t) y /
        (F y t * iteratedDeriv 2 (fun u ↦ F u t) y - deriv (fun u ↦ F u t) y ^ 2)) := by
    filter_upwards [kdvLogPotential_eq_nhds_s hF hF0, hne_s] with y hyκ ⟨_, hyF, hyQ⟩
    rw [hyκ]; field_simp [hyF, hyQ]
  have hd_div : deriv (fun y ↦ deriv (fun z ↦ C z t) y / Hirota.kdvLogPotential F y t) s =
      -(1 / 2) * deriv (fun y ↦ F y t ^ 2 * deriv (fun z ↦ C z t) y /
        (F y t * iteratedDeriv 2 (fun u ↦ F u t) y - deriv (fun u ↦ F u t) y ^ 2)) s := by
    rw [hev_div.deriv_eq, deriv_const_mul_field]
  refine ⟨?_, ?_⟩
  · rw [hB_eq, hκ_val]; field_simp [hF0, hQ0]
  · rw [hA_eq, hd_div, hg_eq, hκ_val]; field_simp [hF0, hQ0]; ring

/-- Explicit `F`-form of the KdV compatibility PDE for `C` (eqs. (390)–(393)). -/
theorem IsMovingNullSurfaceAt.kdvLogPotential_c_pde {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {F A B C : ℝ → ℝ → ℝ} {s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec (Hirota.kdvLogPotential F) (fun _ _ ↦ 2)
      (fun y r ↦ -(2 * deriv (fun z ↦ Hirota.kdvLogPotential F z r) y))
      (fun y r ↦ iteratedDeriv 2 (fun z ↦ Hirota.kdvLogPotential F z r) y -
        2 * Hirota.kdvLogPotential F y r ^ 2)
      (fun y r ↦ -(2 ^ 2 * Hirota.kdvLogPotential F y r)) A B C s t)
    (hF : ContDiffAt ℝ 4 (fun u ↦ F u t) s) (hF0 : F s t ≠ 0)
    (hQ0 : F s t * iteratedDeriv 2 (fun u ↦ F u t) s - deriv (fun u ↦ F u t) s ^ 2 ≠ 0) :
    deriv (fun y ↦ -(F y t ^ 2 * C y t /
          (F y t * iteratedDeriv 2 (fun u ↦ F u t) y - deriv (fun u ↦ F u t) y ^ 2)) -
        (F y t ^ 2 / (4 * (F y t * iteratedDeriv 2 (fun u ↦ F u t) y -
          deriv (fun u ↦ F u t) y ^ 2))) *
          deriv (fun z ↦ F z t ^ 2 * deriv (fun w ↦ C w t) z /
            (F z t * iteratedDeriv 2 (fun u ↦ F u t) z - deriv (fun u ↦ F u t) z ^ 2)) y -
        (1 / (F y t ^ 2 * (F y t * iteratedDeriv 2 (fun u ↦ F u t) y -
          deriv (fun u ↦ F u t) y ^ 2))) *
          (2 * deriv (fun u ↦ F u t) y ^ 4 -
            F y t ^ 2 * iteratedDeriv 2 (fun u ↦ F u t) y ^ 2 -
            4 * F y t * deriv (fun u ↦ F u t) y ^ 2 * iteratedDeriv 2 (fun u ↦ F u t) y +
            4 * F y t ^ 2 * deriv (fun u ↦ F u t) y * iteratedDeriv 3 (fun u ↦ F u t) y -
            F y t ^ 3 * iteratedDeriv 4 (fun u ↦ F u t) y)) s -
      F s t ^ 2 * deriv (fun y ↦ C y t) s /
        (F s t * iteratedDeriv 2 (fun u ↦ F u t) s - deriv (fun u ↦ F u t) s ^ 2) =
      (4 / F s t ^ 3) * (2 * deriv (fun u ↦ F u t) s ^ 3 -
        3 * F s t * deriv (fun u ↦ F u t) s * iteratedDeriv 2 (fun u ↦ F u t) s +
        F s t ^ 2 * iteratedDeriv 3 (fun u ↦ F u t) s) := by
  have hne_s := kdvLogPotential_ne_nhds_s hF hF0 hQ0
  have hc := hS.kdv_c_pde (hne_s.mono fun _ hy ↦ hy.1)
  have ⟨hf_eq, _, _⟩ := kdvLogPotential_f_g_h_eq hF hF0
  have hcd := hF.eventually (natCast_ne_infty 4)
  have hev_div : ∀ᶠ z in 𝓝 s,
      deriv (fun w ↦ C w t) z / Hirota.kdvLogPotential F z t =
        -(1 / 2) * (F z t ^ 2 * deriv (fun w ↦ C w t) z /
          (F z t * iteratedDeriv 2 (fun u ↦ F u t) z - deriv (fun u ↦ F u t) z ^ 2)) := by
    filter_upwards [kdvLogPotential_eq_nhds_s hF hF0, hne_s] with z hzκ ⟨_, hzF, hzQ⟩
    rw [hzκ]; field_simp [hzF, hzQ]
  have hev_in : (fun y ↦ (2 / Hirota.kdvLogPotential F y t) * C y t -
        (1 / Hirota.kdvLogPotential F y t) *
          deriv (fun z ↦ deriv (fun w ↦ C w t) z / Hirota.kdvLogPotential F z t) y +
        (iteratedDeriv 2 (fun z ↦ Hirota.kdvLogPotential F z t) y -
          2 * Hirota.kdvLogPotential F y t ^ 2) / Hirota.kdvLogPotential F y t) =ᶠ[𝓝 s]
      fun y ↦ -(F y t ^ 2 * C y t /
          (F y t * iteratedDeriv 2 (fun u ↦ F u t) y - deriv (fun u ↦ F u t) y ^ 2)) -
        (F y t ^ 2 / (4 * (F y t * iteratedDeriv 2 (fun u ↦ F u t) y -
          deriv (fun u ↦ F u t) y ^ 2))) *
          deriv (fun z ↦ F z t ^ 2 * deriv (fun w ↦ C w t) z /
            (F z t * iteratedDeriv 2 (fun u ↦ F u t) z - deriv (fun u ↦ F u t) z ^ 2)) y -
        (1 / (F y t ^ 2 * (F y t * iteratedDeriv 2 (fun u ↦ F u t) y -
          deriv (fun u ↦ F u t) y ^ 2))) *
          (2 * deriv (fun u ↦ F u t) y ^ 4 -
            F y t ^ 2 * iteratedDeriv 2 (fun u ↦ F u t) y ^ 2 -
            4 * F y t * deriv (fun u ↦ F u t) y ^ 2 * iteratedDeriv 2 (fun u ↦ F u t) y +
            4 * F y t ^ 2 * deriv (fun u ↦ F u t) y * iteratedDeriv 3 (fun u ↦ F u t) y -
            F y t ^ 3 * iteratedDeriv 4 (fun u ↦ F u t) y) := by
    filter_upwards [hev_div.eventually_nhds, kdvLogPotential_eq_nhds_s hF hF0, hne_s, hcd] with
      y hydiv hyκ ⟨_, hyF, hyQ⟩ hycd
    have hydiv' : (fun z ↦ deriv (fun w ↦ C w t) z / Hirota.kdvLogPotential F z t) =ᶠ[𝓝 y]
        fun z ↦ -(1 / 2) * (F z t ^ 2 * deriv (fun w ↦ C w t) z /
          (F z t * iteratedDeriv 2 (fun u ↦ F u t) z - deriv (fun u ↦ F u t) z ^ 2)) := hydiv
    have hd_y : deriv (fun z ↦ deriv (fun w ↦ C w t) z / Hirota.kdvLogPotential F z t) y =
        -(1 / 2) * deriv (fun z ↦ F z t ^ 2 * deriv (fun w ↦ C w t) z /
          (F z t * iteratedDeriv 2 (fun u ↦ F u t) z - deriv (fun u ↦ F u t) z ^ 2)) y := by
      rw [hydiv'.deriv_eq, deriv_const_mul_field]
    have ⟨_, hg_y, _⟩ := kdvLogPotential_f_g_h_eq hycd hyF
    rw [hd_y, hg_y, hyκ]
    field_simp [hyF, hyQ]
    ring
  have hκ_s := (kdvLogPotential_eq_nhds_s hF hF0).self_of_nhds
  rw [hev_in.deriv_eq, hf_eq, hκ_s] at hc
  rw [← hc]
  have hsub : 2 / (-2 * (F s t * iteratedDeriv 2 (fun u ↦ F u t) s -
        deriv (fun u ↦ F u t) s ^ 2) / F s t ^ 2) * deriv (fun y ↦ C y t) s =
      -(F s t ^ 2 * deriv (fun y ↦ C y t) s /
        (F s t * iteratedDeriv 2 (fun u ↦ F u t) s - deriv (fun u ↦ F u t) s ^ 2)) := by
    field_simp [hF0, hQ0]
  rw [hsub, sub_eq_add_neg]

private lemma kdvLogPotential_ne_nhds_st {F : ℝ → ℝ → ℝ} {s t : ℝ}
    (hF : ContDiffAt ℝ 4 (Function.uncurry F) (s, t)) (hF0 : F s t ≠ 0)
    (hQ0 : F s t * iteratedDeriv 2 (fun u ↦ F u t) s - deriv (fun u ↦ F u t) s ^ 2 ≠ 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t),
      Hirota.kdvLogPotential F p.1 p.2 =
        -2 * (F p.1 p.2 * iteratedDeriv 2 (fun u ↦ F u p.2) p.1 -
          deriv (fun u ↦ F u p.2) p.1 ^ 2) / F p.1 p.2 ^ 2 ∧
      Hirota.kdvLogPotential F p.1 p.2 ≠ 0 ∧ F p.1 p.2 ≠ 0 ∧
      F p.1 p.2 * iteratedDeriv 2 (fun u ↦ F u p.2) p.1 -
        deriv (fun u ↦ F u p.2) p.1 ^ 2 ≠ 0 := by
  have hQ_cont : ContinuousAt (fun p : ℝ × ℝ ↦ F p.1 p.2 * Hirota.partialST 2 0 F p.1 p.2 -
      Hirota.partialST 1 0 F p.1 p.2 ^ 2) (s, t) := by
    have h0 := hF.continuousAt
    have h1 := (Hirota.contDiffAt_partialST (a := 0) (m := 1) (n := 0)
      (hF.of_le (by norm_num))).continuousAt
    have h2 := (Hirota.contDiffAt_partialST (a := 0) (m := 2) (n := 0)
      (hF.of_le (by norm_num))).continuousAt
    exact (h0.mul h2).sub (h1.pow 2)
  have hQ0' : (fun p : ℝ × ℝ ↦ F p.1 p.2 * Hirota.partialST 2 0 F p.1 p.2 -
      Hirota.partialST 1 0 F p.1 p.2 ^ 2) (s, t) ≠ 0 := by
    simpa only [Hirota.partialST_zero_right, Hirota.partialST_one_zero, iteratedDeriv_one] using
      hQ0
  filter_upwards [hF.eventually (natCast_ne_infty 4), hF.continuousAt.eventually_ne hF0,
    hQ_cont.eventually_ne hQ0'] with p hpcd hpF hpQ
  have hp_slice : ContDiffAt ℝ 2 (fun u ↦ F u p.2) p.1 :=
    (hpcd.of_le (by norm_num)).comp p.1
      ((contDiffAt_id (𝕜 := ℝ)).prodMk (contDiffAt_const (𝕜 := ℝ)))
  have hpQ' : F p.1 p.2 * iteratedDeriv 2 (fun u ↦ F u p.2) p.1 -
      deriv (fun u ↦ F u p.2) p.1 ^ 2 ≠ 0 := by
    simpa only [Hirota.partialST_zero_right, Hirota.partialST_one_zero, iteratedDeriv_one] using
      hpQ
  have hpκ := Hirota.kdvLogPotential_eq hp_slice hpF
  refine ⟨hpκ, ?_, hpF, hpQ'⟩
  rw [hpκ]
  exact div_ne_zero (mul_ne_zero (by norm_num) hpQ') (pow_ne_zero 2 hpF)

/-- Explicit `F`-formulas for mean curvature `H` (repaired eqs. (397)–(398)) and Gauss curvature
`K` (repaired eqs. (399)–(401)). -/
theorem IsMovingNullSurfaceAt.kdvLogPotential_curvatures {η : V →L[ℝ] V →L[ℝ] ℝ}
    (hη : η.toBilinForm.IsSymm) {x tVec nVec bVec : ℝ → ℝ → V}
    {F A B C : ℝ → ℝ → ℝ} {ε s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec (Hirota.kdvLogPotential F) (fun _ _ ↦ 2)
      (fun y r ↦ -(2 * deriv (fun z ↦ Hirota.kdvLogPotential F z r) y))
      (fun y r ↦ iteratedDeriv 2 (fun z ↦ Hirota.kdvLogPotential F z r) y -
        2 * Hirota.kdvLogPotential F y r ^ 2)
      (fun y r ↦ -(2 ^ 2 * Hirota.kdvLogPotential F y r)) A B C s t)
    (hε : ε ^ 2 = 1) (hC : C s t ≠ 0)
    (hF : ContDiffAt ℝ 4 (Function.uncurry F) (s, t)) (hF0 : F s t ≠ 0)
    (hQ0 : F s t * iteratedDeriv 2 (fun u ↦ F u t) s - deriv (fun u ↦ F u t) s ^ 2 ≠ 0) :
    let N := nullSurfaceNormal ε B C tVec nVec
    let W := nullSurfaceWeingarten ε (Hirota.kdvLogPotential F) (fun _ _ ↦ 2)
      (fun y r ↦ -(2 * deriv (fun z ↦ Hirota.kdvLogPotential F z r) y))
      (fun y r ↦ iteratedDeriv 2 (fun z ↦ Hirota.kdvLogPotential F z r) y -
        2 * Hirota.kdvLogPotential F y r ^ 2)
      (fun y r ↦ -(2 ^ 2 * Hirota.kdvLogPotential F y r)) A B C s t
    let Q : ℝ → ℝ → ℝ := fun y r ↦
      F y r * iteratedDeriv 2 (fun u ↦ F u r) y - deriv (fun u ↦ F u r) y ^ 2
    let gF := (2 / F s t ^ 4) * (2 * deriv (fun u ↦ F u t) s ^ 4 -
      F s t ^ 2 * iteratedDeriv 2 (fun u ↦ F u t) s ^ 2 -
      4 * F s t * deriv (fun u ↦ F u t) s ^ 2 * iteratedDeriv 2 (fun u ↦ F u t) s +
      4 * F s t ^ 2 * deriv (fun u ↦ F u t) s * iteratedDeriv 3 (fun u ↦ F u t) s -
      F s t ^ 3 * iteratedDeriv 4 (fun u ↦ F u t) s)
    let HsTerm := -(1 / 2 : ℝ) * deriv (fun y ↦ F y t ^ 2 * deriv (fun z ↦ C z t) y /
      (C y t * Q y t)) s
    PseudoEuclidean.bilinWeingartenMeanCurvature W =
        (ε / 2) * (HsTerm + (2 * A s t / (F s t ^ 2 * C s t)) * Q s t - 2 + gF / C s t) ∧
      -PseudoEuclidean.bilinMeanCurvature η x N s t =
        (ε / 2) * (HsTerm + (2 * A s t / (F s t ^ 2 * C s t)) * Q s t - 2 + gF / C s t) ∧
      PseudoEuclidean.bilinGaussCurvature η x N s t =
        (gF / C s t) * (HsTerm - 2) + (2 / (F s t ^ 2 * C s t)) * Q s t *
          (-(1 / 2 : ℝ) * deriv (fun r ↦ F s r ^ 2 * deriv (fun z ↦ C z r) s /
            (C s r * Q s r)) t +
            (2 * deriv (fun y ↦ C y t) s / (C s t * F s t * Q s t)) *
              (3 * F s t * deriv (fun u ↦ F u t) s * iteratedDeriv 2 (fun u ↦ F u t) s -
                2 * deriv (fun u ↦ F u t) s ^ 3 - F s t ^ 2 * iteratedDeriv 3 (fun u ↦ F u t) s) -
            (8 / F s t ^ 2) * Q s t) := by
  intro N W Q gF HsTerm
  have hnhds := kdvLogPotential_ne_nhds_st hF hF0 hQ0
  have ⟨hW_tr, hH_eq, hK_eq⟩ := hS.kdv_curvatures hη hε hC (hnhds.mono fun _ hy ↦ hy.2.1)
  have hF_s : ContDiffAt ℝ 4 (fun u ↦ F u t) s :=
    hF.comp s ((contDiffAt_id (𝕜 := ℝ)).prodMk (contDiffAt_const (𝕜 := ℝ)))
  have ⟨hf_eq, hg_eq, _⟩ := kdvLogPotential_f_g_h_eq hF_s hF0
  have hev_s : (fun y ↦ deriv (fun z ↦ C z t) y / (Hirota.kdvLogPotential F y t * C y t)) =ᶠ[𝓝 s]
      fun y ↦ -(1 / 2 : ℝ) * (F y t ^ 2 * deriv (fun z ↦ C z t) y / (C y t * Q y t)) := by
    filter_upwards [slice_s_ev_kdv hnhds] with y ⟨hyκ, _, hyF, hyQ⟩
    dsimp only [Q]; rw [hyκ]; field_simp [hyF, hyQ]
  have hev_t : (fun r ↦ deriv (fun z ↦ C z r) s / (Hirota.kdvLogPotential F s r * C s r)) =ᶠ[𝓝 t]
      fun r ↦ -(1 / 2 : ℝ) * (F s r ^ 2 * deriv (fun z ↦ C z r) s / (C s r * Q s r)) := by
    filter_upwards [slice_t_ev_kdv hnhds] with r ⟨hrκ, _, hrF, hrQ⟩
    dsimp only [Q]; rw [hrκ]; field_simp [hrF, hrQ]
  have hds : deriv (fun y ↦ deriv (fun z ↦ C z t) y /
      (Hirota.kdvLogPotential F y t * C y t)) s = HsTerm := by
    rw [hev_s.deriv_eq, deriv_const_mul_field]
  have hdt : deriv (fun r ↦ deriv (fun z ↦ C z r) s /
      (Hirota.kdvLogPotential F s r * C s r)) t =
      -(1 / 2 : ℝ) * deriv (fun r ↦ F s r ^ 2 * deriv (fun z ↦ C z r) s / (C s r * Q s r)) t := by
    rw [hev_t.deriv_eq, deriv_const_mul_field]
  have hκ_st := hnhds.self_of_nhds.1
  have hH_rhs : (ε / 2) * (deriv (fun y ↦ deriv (fun z ↦ C z t) y /
        (Hirota.kdvLogPotential F y t * C y t)) s -
      (Hirota.kdvLogPotential F s t / C s t) * A s t - 2 +
      (iteratedDeriv 2 (fun y ↦ Hirota.kdvLogPotential F y t) s -
        2 * Hirota.kdvLogPotential F s t ^ 2) / C s t) =
      (ε / 2) * (HsTerm + (2 * A s t / (F s t ^ 2 * C s t)) * Q s t - 2 + gF / C s t) := by
    dsimp only [Q, gF]
    rw [hds, hg_eq, hκ_st]; congr 1; field_simp [hF0, hC]; ring
  refine ⟨hW_tr.trans hH_rhs, hH_eq.trans hH_rhs, ?_⟩
  rw [hK_eq, hds, hdt, hg_eq, hκ_st]
  have hκs_val : deriv (fun y ↦ Hirota.kdvLogPotential F y t) s = -(2 / F s t ^ 3) *
      (2 * deriv (fun u ↦ F u t) s ^ 3 -
        3 * F s t * deriv (fun u ↦ F u t) s * iteratedDeriv 2 (fun u ↦ F u t) s +
        F s t ^ 2 * iteratedDeriv 3 (fun u ↦ F u t) s) := by
    calc deriv (fun y ↦ Hirota.kdvLogPotential F y t) s
        = -(-(2 * deriv (fun u ↦ Hirota.kdvLogPotential F u t) s)) / 2 := by ring
      _ = _ := by rw [hf_eq]; ring
  rw [hκs_val]
  dsimp only [Q, gF]
  field_simp [hF0, hQ0, hC]
  ring

end ExplicitFFormulas

/-! ### 4. Joint KdV One-Soliton Moving Null Surface Witness and Errata #6–#9 -/

section SolitonWitnessAndErrata

private lemma antiDiagContBilin3_symm :
    (PseudoEuclidean.antiDiagContBilin 3).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    simpa [PseudoEuclidean.antiDiagContBilin_toBilinForm] using
      (PseudoEuclidean.isSymm_antiDiagBilin 3).eq u v⟩

private noncomputable def solU1 (θ : ℝ) : ℝ := (1 - solE θ) / (1 + solE θ)
private noncomputable def solK (θ : ℝ) : ℝ := -(2 * solE θ) / (1 + solE θ) ^ 2
private noncomputable def solU2 (s t : ℝ) : ℝ := s * solU1 (s + t) + 2
private noncomputable def solU2s (s t : ℝ) : ℝ := solU1 (s + t) + s * solK (s + t)

private noncomputable def solVecT (a' b' : ℝ) : Fin 3 → ℝ :=
  ![-(a' ^ 2), -(a' * b'), (1 / 2) * b' ^ 2]

private noncomputable def solVecN (a b a' b' : ℝ) : Fin 3 → ℝ :=
  ![-(2 * a * a'), -(a' * b + a * b'), b * b']

private noncomputable def solVecB (a b : ℝ) : Fin 3 → ℝ :=
  ![2 * a ^ 2, 2 * a * b, -(b ^ 2)]

private noncomputable def solT (s t : ℝ) : Fin 3 → ℝ := solVecT (solK (s + t)) (solU2s s t)

private noncomputable def solN (s t : ℝ) : Fin 3 → ℝ :=
  solVecN (solU1 (s + t)) (solU2 s t) (solK (s + t)) (solU2s s t)

private noncomputable def solB (s t : ℝ) : Fin 3 → ℝ := solVecB (solU1 (s + t)) (solU2 s t)

private noncomputable def solX0 (θ : ℝ) : Fin 3 → ℝ :=
  fun i ↦ (![0, 1, 0] : Fin 3 → ℝ) i + ∫ y in (0 : ℝ)..θ, solT y 0 i

private noncomputable def solX (s t : ℝ) : Fin 3 → ℝ :=
  ![solX0 (s + t) 0,
    -t * solX0 (s + t) 0 + solX0 (s + t) 1,
    -(t ^ 2 / 2) * solX0 (s + t) 0 + t * solX0 (s + t) 1 + solX0 (s + t) 2]

private noncomputable def solV (s t : ℝ) : Fin 3 → ℝ :=
  ![solT (s + t) 0 0,
    -t * solT (s + t) 0 0 - solX0 (s + t) 0 + solT (s + t) 0 1,
    -(t ^ 2 / 2) * solT (s + t) 0 0 + t * (-solX0 (s + t) 0 + solT (s + t) 0 1) +
      (solX0 (s + t) 1 + solT (s + t) 0 2)]

private noncomputable def solA (s t : ℝ) : ℝ :=
  PseudoEuclidean.antiDiagContBilin 3 (solV s t) (solB s t)

private noncomputable def solBcoef (s t : ℝ) : ℝ :=
  PseudoEuclidean.antiDiagContBilin 3 (solV s t) (solN s t)

private noncomputable def solC (s t : ℝ) : ℝ :=
  PseudoEuclidean.antiDiagContBilin 3 (solV s t) (solT s t)

private lemma solDen_pos (θ : ℝ) : 0 < 1 + solE θ := by dsimp [solE]; positivity
private lemma solDen_ne (θ : ℝ) : 1 + solE θ ≠ 0 := (solDen_pos θ).ne'

private lemma hasDerivAt_solU1 (θ : ℝ) : HasDerivAt solU1 (solK θ) θ := by
  have h1 := ((hasDerivAt_solE θ).const_sub 1).div ((hasDerivAt_solE θ).const_add 1) (solDen_ne θ)
  refine h1.congr_deriv ?_
  have hd := solDen_ne θ; dsimp [solK, solE]; field_simp [hd]; ring

private lemma hasDerivAt_solK (θ : ℝ) : HasDerivAt solK (solK θ * solU1 θ) θ := by
  have h0 : HasDerivAt (fun y ↦ -(2 * solE y)) (-(2 * solE θ)) θ :=
    ((hasDerivAt_solE θ).const_mul 2).neg
  have h := h0.div (((hasDerivAt_solE θ).const_add 1).pow 2) (pow_ne_zero 2 (solDen_ne θ))
  refine h.congr_deriv ?_
  have hd := solDen_ne θ; dsimp [solK, solU1, solE]; field_simp [hd]; ring

private lemma solU1_sq_sub (θ : ℝ) : solU1 θ ^ 2 - 2 * solK θ = 1 := by
  have hd := solDen_ne θ; dsimp [solU1, solK, solE]; field_simp [hd]; ring

private lemma solTau_kdv_eq (s t : ℝ) :
    Hirota.kdvLogPotential (Hirota.kdvOneSolitonTau 1 1 (Real.log 2)) s t = solK (s + t) := by
  let F := Hirota.kdvOneSolitonTau 1 1 (Real.log 2)
  have hcd : ContDiffAt ℝ 2 (fun u ↦ F u t) s :=
    (solTau_contDiff5.of_le (by norm_num)).contDiffAt.comp s
      ((contDiffAt_id (𝕜 := ℝ)).prodMk (contDiffAt_const (𝕜 := ℝ)))
  have hF0 : F s t ≠ 0 := (Hirota.kdvOneSolitonTau_pos 1 1 (Real.log 2) s t).ne'
  have hd1 : deriv (fun u ↦ F u t) s = solE (s + t) := by
    have h := solTau_iteratedDeriv_s (k := 1) one_pos s t
    rwa [iteratedDeriv_one] at h
  have hd2 : iteratedDeriv 2 (fun u ↦ F u t) s = solE (s + t) :=
    solTau_iteratedDeriv_s (k := 2) (by norm_num) s t
  rw [Hirota.kdvLogPotential_eq hcd hF0, hd1, hd2,
    show F s t = 1 + solE (s + t) from solTau_eq s t]
  have hd := solDen_ne (s + t); dsimp [solK, solE]; field_simp [hd]; ring

private lemma antiDiag3_vec_expand {e0 e1 e2 v : Fin 3 → ℝ}
    (hfr : PseudoEuclidean.IsAntiDiagFrame (PseudoEuclidean.antiDiagContBilin 3)
      (darbouxFrame3 e0 e1 e2)) :
    v = PseudoEuclidean.antiDiagContBilin 3 v e2 • e0 +
      PseudoEuclidean.antiDiagContBilin 3 v e1 • e1 +
      PseudoEuclidean.antiDiagContBilin 3 v e0 • e2 := by
  let E : Matrix (Fin 3) (Fin 3) ℝ := darbouxFrame3 e0 e1 e2
  let g : Matrix (Fin 3) (Fin 3) ℝ := PseudoEuclidean.antiDiagMatrix 3 ℝ
  let u := v - (PseudoEuclidean.antiDiagContBilin 3 v e2 • e0 +
    PseudoEuclidean.antiDiagContBilin 3 v e1 • e1 +
    PseudoEuclidean.antiDiagContBilin 3 v e0 • e2)
  have hs (a b : Fin 3 → ℝ) :
      PseudoEuclidean.antiDiagContBilin 3 a b = PseudoEuclidean.antiDiagContBilin 3 b a := by
    rw [← PseudoEuclidean.antiDiagInner_def, PseudoEuclidean.antiDiagInner_comm,
      PseudoEuclidean.antiDiagInner_def]
  have he (a b : Fin 3) := hfr.apply a b
  simp only [PseudoEuclidean.antiDiagMatrix_three, Matrix.of_apply] at he
  have hu_orth : ∀ i : Fin 3, PseudoEuclidean.antiDiagContBilin 3 (E i) u = 0 := by
    intro i; rw [hs]
    simp only [u, map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul, E]
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · have h00 := he 0 0; have h10 := he 1 0; have h20 := he 2 0
      simp only [darbouxFrame3_apply_zero, darbouxFrame3_apply_one, darbouxFrame3_apply_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at h00 h10 h20
      simp [h00, h10, h20]
    · have h01 := he 0 1; have h11 := he 1 1; have h21 := he 2 1
      simp only [darbouxFrame3_apply_zero, darbouxFrame3_apply_one, darbouxFrame3_apply_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at h01 h11 h21
      simp [h01, h11, h21]
    · have h02 := he 0 2; have h12 := he 1 2; have h22 := he 2 2
      simp only [darbouxFrame3_apply_zero, darbouxFrame3_apply_one, darbouxFrame3_apply_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at h02 h12 h22
      simp [h02, h12, h22]
  have hE_mul : E *ᵥ (g *ᵥ u) = 0 := by
    ext i
    simp only [Matrix.mulVec, Pi.zero_apply, dotProduct, Fin.sum_univ_three]
    have hi := hu_orth i
    rw [← PseudoEuclidean.antiDiagInner_def, PseudoEuclidean.antiDiagInner_three] at hi
    simp only [g, PseudoEuclidean.antiDiagMatrix_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith
  have hdet_E : E.det ≠ 0 := PseudoEuclidean.det_ne_zero_of_isAntiDiagFrame hfr
  have hgu : g *ᵥ u = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_E hE_mul
  have hu0 : u = 0 := by
    calc u = (g * g) *ᵥ u := by rw [PseudoEuclidean.antiDiagMatrix_mul_self, Matrix.one_mulVec]
      _ = g *ᵥ (g *ᵥ u) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hgu, Matrix.mulVec_zero]
  exact sub_eq_zero.mp hu0

private lemma solFrame_antiDiag (s t : ℝ) :
    PseudoEuclidean.IsAntiDiagFrame (PseudoEuclidean.antiDiagContBilin 3)
      (darbouxFrame3 (solT s t) (solN s t) (solB s t)) := by
  rw [isAntiDiagFrame_darbouxFrame3_iff (fun a b ↦ antiDiagContBilin3_symm.eq a b)]
  have hw : solU1 (s + t) * solU2s s t - solK (s + t) * solU2 s t = 1 := by
    dsimp [solU2, solU2s]; linear_combination solU1_sq_sub (s + t)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    dsimp [solT, solN, solB, solVecT, solVecN, solVecB]
    rw [← PseudoEuclidean.antiDiagInner_def, PseudoEuclidean.antiDiagInner_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons])
  · ring
  · ring
  · linear_combination (solU1 (s + t) * solU2s s t - solK (s + t) * solU2 s t + 1) * hw
  · linear_combination (solU1 (s + t) * solU2s s t - solK (s + t) * solU2 s t + 1) * hw
  · ring
  · ring

private lemma solFrame_contDiff :
    ContDiff ℝ 1 (Function.uncurry solT) ∧
    ContDiff ℝ 1 (Function.uncurry solN) ∧
    ContDiff ℝ 1 (Function.uncurry solB) := by
  have hsum : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ q.1 + q.2) := contDiff_fst.add contDiff_snd
  have he : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ solE (q.1 + q.2)) := contDiff_const.mul hsum.exp
  have hden : ∀ q : ℝ × ℝ, 1 + solE (q.1 + q.2) ≠ 0 := fun q ↦ solDen_ne _
  have hu1 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ solU1 (q.1 + q.2)) :=
    (contDiff_const.sub he).div (contDiff_const.add he) hden
  have hk : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ solK (q.1 + q.2)) :=
    (contDiff_const.mul he).neg.div ((contDiff_const.add he).pow 2) fun q ↦
      pow_ne_zero 2 (hden q)
  have hu2 : ContDiff ℝ 1 (Function.uncurry solU2) := (contDiff_fst.mul hu1).add contDiff_const
  have hu2s : ContDiff ℝ 1 (Function.uncurry solU2s) := hu1.add (contDiff_fst.mul hk)
  refine ⟨contDiff_pi.mpr fun i ↦ ?_, contDiff_pi.mpr fun i ↦ ?_, contDiff_pi.mpr fun i ↦ ?_⟩ <;>
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · exact (hk.pow 2).neg
  · exact (hk.mul hu2s).neg
  · exact contDiff_const.mul (hu2s.pow 2)
  · exact ((contDiff_const.mul hu1).mul hk).neg
  · exact ((hk.mul hu2).add (hu1.mul hu2s)).neg
  · exact hu2.mul hu2s
  · exact contDiff_const.mul (hu1.pow 2)
  · exact (contDiff_const.mul hu1).mul hu2
  · exact (hu2.pow 2).neg

private lemma solX0_hasDerivAt (θ : ℝ) : HasDerivAt solX0 (solT θ 0) θ := by
  have htc : Continuous (fun y ↦ solT y 0) :=
    solFrame_contDiff.1.continuous.comp (continuous_id.prodMk continuous_const)
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  have hci : Continuous (fun y ↦ solT y 0 i) := (continuous_apply i).comp htc
  exact (intervalIntegral.integral_hasDerivAt_right (hci.intervalIntegrable 0 θ)
    (hci.stronglyMeasurableAtFilter _ _) hci.continuousAt).const_add _

private lemma solX0_contDiff2 : ContDiff ℝ 2 solX0 := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun θ ↦ (solX0_hasDerivAt θ).differentiableAt, by simp, ?_⟩
  have heq : deriv solX0 = fun θ ↦ solT θ 0 := funext fun θ ↦ (solX0_hasDerivAt θ).deriv
  rw [heq]
  change ContDiff ℝ 1 (Function.uncurry solT ∘ fun θ : ℝ ↦ (θ, (0 : ℝ)))
  exact solFrame_contDiff.1.comp ((contDiff_id (𝕜 := ℝ)).prodMk (contDiff_const (c := (0 : ℝ))))

private lemma hasDerivAt_solU1_s (s t : ℝ) :
    HasDerivAt (fun y ↦ solU1 (y + t)) (solK (s + t)) s := by
  change HasDerivAt (solU1 ∘ fun y ↦ y + t) (solK (s + t)) s
  exact ((hasDerivAt_solU1 (s + t)).comp s ((hasDerivAt_id' s).add_const t)).congr_deriv
    (mul_one _)

private lemma hasDerivAt_solK_s (s t : ℝ) :
    HasDerivAt (fun y ↦ solK (y + t)) (solK (s + t) * solU1 (s + t)) s := by
  change HasDerivAt (solK ∘ fun y ↦ y + t) (solK (s + t) * solU1 (s + t)) s
  exact ((hasDerivAt_solK (s + t)).comp s ((hasDerivAt_id' s).add_const t)).congr_deriv
    (mul_one _)

private lemma hasDerivAt_solU1_t (s t : ℝ) :
    HasDerivAt (fun r ↦ solU1 (s + r)) (solK (s + t)) t := by
  change HasDerivAt (solU1 ∘ fun r ↦ s + r) (solK (s + t)) t
  exact ((hasDerivAt_solU1 (s + t)).comp t ((hasDerivAt_id' t).const_add s)).congr_deriv
    (mul_one _)

private lemma hasDerivAt_solK_t (s t : ℝ) :
    HasDerivAt (fun r ↦ solK (s + r)) (solK (s + t) * solU1 (s + t)) t := by
  change HasDerivAt (solK ∘ fun r ↦ s + r) (solK (s + t) * solU1 (s + t)) t
  exact ((hasDerivAt_solK (s + t)).comp t ((hasDerivAt_id' t).const_add s)).congr_deriv
    (mul_one _)

private lemma solX_isMoving :
    IsMovingNullSurfaceAt (PseudoEuclidean.antiDiagContBilin 3) solX solT solN solB
      (Hirota.kdvLogPotential (Hirota.kdvOneSolitonTau 1 1 (Real.log 2))) (fun _ _ ↦ 2)
      (fun y r ↦ -(2 * deriv (fun z ↦
        Hirota.kdvLogPotential (Hirota.kdvOneSolitonTau 1 1 (Real.log 2)) z r) y))
      (fun y r ↦ iteratedDeriv 2 (fun z ↦
        Hirota.kdvLogPotential (Hirota.kdvOneSolitonTau 1 1 (Real.log 2)) z r) y -
        2 * Hirota.kdvLogPotential (Hirota.kdvOneSolitonTau 1 1 (Real.log 2)) y r ^ 2)
      (fun y r ↦ -(2 ^ 2 * Hirota.kdvLogPotential (Hirota.kdvOneSolitonTau 1 1 (Real.log 2)) y r))
      solA solBcoef solC 0 0 := by
  have hx0_cd : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ solX0 (q.1 + q.2)) :=
    solX0_contDiff2.comp (contDiff_fst.add contDiff_snd)
  have hx0_c : ∀ i : Fin 3, ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ solX0 (q.1 + q.2) i) :=
    contDiff_pi.mp hx0_cd
  have hx_cd : ContDiff ℝ 2 (Function.uncurry solX) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · exact hx0_c 0
    · exact (contDiff_snd.neg.mul (hx0_c 0)).add (hx0_c 1)
    · exact ((((contDiff_snd.pow 2).div_const 2).neg.mul (hx0_c 0)).add
        (contDiff_snd.mul (hx0_c 1))).add (hx0_c 2)
  have ⟨ht_cd, hn_cd, hb_cd⟩ := solFrame_contDiff
  have hv_cd : ContDiff ℝ 1 (Function.uncurry solV) := by
    have hx1_c : ∀ i : Fin 3, ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ solX0 (q.1 + q.2) i) :=
      contDiff_pi.mp (hx0_cd.of_le (by norm_num))
    have ht0 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ solT (q.1 + q.2) 0) := by
      change ContDiff ℝ 1 (Function.uncurry solT ∘ fun q : ℝ × ℝ ↦ (q.1 + q.2, (0 : ℝ)))
      exact ht_cd.comp ((contDiff_fst.add contDiff_snd).prodMk (contDiff_const (c := (0 : ℝ))))
    have ht0_c : ∀ i : Fin 3, ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ solT (q.1 + q.2) 0 i) :=
      contDiff_pi.mp ht0
    refine contDiff_pi.mpr fun i ↦ ?_
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · exact ht0_c 0
    · exact ((contDiff_snd.neg.mul (ht0_c 0)).sub (hx1_c 0)).add (ht0_c 1)
    · exact ((((contDiff_snd.pow 2).div_const 2).neg.mul (ht0_c 0)).add
        (contDiff_snd.mul ((hx1_c 0).neg.add (ht0_c 1)))).add ((hx1_c 1).add (ht0_c 2))
  have hbilin_cd : ∀ {u v : ℝ → ℝ → Fin 3 → ℝ},
      ContDiff ℝ 1 (Function.uncurry u) → ContDiff ℝ 1 (Function.uncurry v) →
      ContDiff ℝ 1
        (Function.uncurry fun s t ↦ PseudoEuclidean.antiDiagContBilin 3 (u s t) (v s t)) :=
    fun {u v} hu hv ↦ by
      have hcomp : (fun q : ℝ × ℝ ↦ PseudoEuclidean.antiDiagContBilin 3 (u q.1 q.2) (v q.1 q.2)) =
          fun q ↦ (u q.1 q.2 0 * v q.1 q.2 2 + u q.1 q.2 1 * v q.1 q.2 1 +
            u q.1 q.2 2 * v q.1 q.2 0) := by
        ext q; rw [← PseudoEuclidean.antiDiagInner_def, PseudoEuclidean.antiDiagInner_three]
      change ContDiff ℝ 1 (fun q : ℝ × ℝ ↦
        PseudoEuclidean.antiDiagContBilin 3 (u q.1 q.2) (v q.1 q.2))
      rw [hcomp]
      have huc := contDiff_pi.mp hu
      have hvc := contDiff_pi.mp hv
      exact (((huc 0).mul (hvc 2)).add ((huc 1).mul (hvc 1))).add ((huc 2).mul (hvc 0))
  have hκ_eq := solTau_kdv_eq
  have hf_eq : ∀ y r, -(2 * deriv (fun z ↦
      Hirota.kdvLogPotential (Hirota.kdvOneSolitonTau 1 1 (Real.log 2)) z r) y) =
      -(2 * (solK (y + r) * solU1 (y + r))) := fun y r ↦ by
    have heq : (fun z ↦ Hirota.kdvLogPotential (Hirota.kdvOneSolitonTau 1 1 (Real.log 2)) z r) =
        fun z ↦ solK (z + r) := funext fun z ↦ solTau_kdv_eq z r
    rw [heq, (hasDerivAt_solK_s y r).deriv]
  have hg_eq : ∀ y r, iteratedDeriv 2 (fun z ↦
      Hirota.kdvLogPotential (Hirota.kdvOneSolitonTau 1 1 (Real.log 2)) z r) y -
      2 * Hirota.kdvLogPotential (Hirota.kdvOneSolitonTau 1 1 (Real.log 2)) y r ^ 2 =
      solK (y + r) ^ 2 + solK (y + r) := fun y r ↦ by
    have heq : deriv (fun z ↦
        Hirota.kdvLogPotential (Hirota.kdvOneSolitonTau 1 1 (Real.log 2)) z r) =
        fun z ↦ solK (z + r) * solU1 (z + r) := by
      ext z
      have hz : (fun w ↦ Hirota.kdvLogPotential (Hirota.kdvOneSolitonTau 1 1 (Real.log 2)) w r) =
          fun w ↦ solK (w + r) := funext fun w ↦ solTau_kdv_eq w r
      rw [hz, (hasDerivAt_solK_s z r).deriv]
    rw [iteratedDeriv_succ, iteratedDeriv_one, heq, hκ_eq]
    have hd := ((hasDerivAt_solK_s y r).fun_mul (hasDerivAt_solU1_s y r)).deriv
    rw [hd]; linear_combination solK (y + r) * solU1_sq_sub (y + r)
  have hu2_s (s t : ℝ) : HasDerivAt (fun y ↦ solU2 y t) (solU2s s t) s :=
    (((hasDerivAt_id' s).mul (hasDerivAt_solU1_s s t)).add_const 2).congr_deriv
      (by dsimp [solU2s]; ring)
  have hu2s_s (s t : ℝ) : HasDerivAt (fun y ↦ solU2s y t) (solK (s + t) * solU2 s t) s :=
    ((hasDerivAt_solU1_s s t).add ((hasDerivAt_id' s).mul (hasDerivAt_solK_s s t))).congr_deriv
      (by dsimp [solU2]; ring)
  have hu1_t (s t : ℝ) : HasDerivAt (fun r ↦ solU1 (s + r))
      (-(2 * solK (s + t) * solK (s + t)) + solK (s + t) * solU1 (s + t) * solU1 (s + t)) t :=
    (hasDerivAt_solU1_t s t).congr_deriv
      (by linear_combination -(solK (s + t) * solU1_sq_sub (s + t)))
  have hu2_t (s t : ℝ) : HasDerivAt (fun r ↦ solU2 s r)
      (-(2 * solK (s + t) * solU2s s t) + solK (s + t) * solU1 (s + t) * solU2 s t) t :=
    (((hasDerivAt_solU1_t s t).const_mul s).add_const 2).congr_deriv
      (by dsimp [solU2, solU2s]; linear_combination -(s * solK (s + t) * solU1_sq_sub (s + t)))
  have hk_t (s t : ℝ) : HasDerivAt (fun r ↦ solK (s + r))
      (-(solK (s + t) * solU1 (s + t)) * solK (s + t) +
        (solK (s + t) ^ 2 + solK (s + t)) * solU1 (s + t)) t :=
    (hasDerivAt_solK_t s t).congr_deriv (by ring)
  have hu2s_t (s t : ℝ) : HasDerivAt (fun r ↦ solU2s s r)
      (-(solK (s + t) * solU1 (s + t)) * solU2s s t +
        (solK (s + t) ^ 2 + solK (s + t)) * solU2 s t) t :=
    ((hasDerivAt_solU1_t s t).add ((hasDerivAt_solK_t s t).const_mul s)).congr_deriv
      (by dsimp [solU2, solU2s]; linear_combination solK (s + t) * solU1_sq_sub (s + t))
  rw [isMovingNullSurfaceAt_iff]
  refine ⟨hx_cd.contDiffAt, (ht_cd.differentiable (by norm_num)).differentiableAt,
    (hn_cd.differentiable (by norm_num)).differentiableAt,
    (hbilin_cd hv_cd hb_cd).contDiffAt, (hbilin_cd hv_cd hn_cd).contDiffAt,
    (hbilin_cd hv_cd ht_cd).contDiffAt,
    Filter.Eventually.of_forall (fun p ↦ solFrame_antiDiag p.1 p.2),
    Filter.Eventually.of_forall (fun p ↦ ?_), Filter.Eventually.of_forall (fun p ↦ ?_),
    Filter.Eventually.of_forall (fun p ↦ ?_), Filter.Eventually.of_forall (fun p ↦ ?_)⟩
  · have h1 : HasDerivAt (fun y ↦ solX0 (y + p.2)) ((1 : ℝ) • solT (p.1 + p.2) 0) p.1 := by
      change HasDerivAt (solX0 ∘ fun y ↦ y + p.2) ((1 : ℝ) • solT (p.1 + p.2) 0) p.1
      exact (solX0_hasDerivAt (p.1 + p.2)).scomp p.1 ((hasDerivAt_id' p.1).add_const p.2)
    rw [one_smul] at h1
    have hc := hasDerivAt_pi.mp h1
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · exact (hc 0).congr_deriv (by dsimp [solT, solVecT, solU2s]; rw [add_zero])
    · exact (((hc 0).const_mul (-p.2)).fun_add (hc 1)).congr_deriv (by
        dsimp [solT, solVecT, solU2s]; rw [add_zero]; ring)
    · exact ((((hc 0).const_mul (-(p.2 ^ 2 / 2))).fun_add ((hc 1).const_mul p.2)).fun_add
        (hc 2)).congr_deriv (by dsimp [solT, solVecT, solU2s]; rw [add_zero]; ring)
  · have h1 : HasDerivAt (fun r ↦ solX0 (p.1 + r)) ((1 : ℝ) • solT (p.1 + p.2) 0) p.2 := by
      change HasDerivAt (solX0 ∘ fun r ↦ p.1 + r) ((1 : ℝ) • solT (p.1 + p.2) 0) p.2
      exact (solX0_hasDerivAt (p.1 + p.2)).scomp p.2 ((hasDerivAt_id' p.2).const_add p.1)
    rw [one_smul] at h1
    have hc := hasDerivAt_pi.mp h1
    have hdrv : HasDerivAt (fun r ↦ solX p.1 r) (solV p.1 p.2) p.2 := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      · exact hc 0
      · exact (((hasDerivAt_id' p.2).fun_neg.fun_mul (hc 0)).fun_add (hc 1)).congr_deriv
          (by dsimp [solV]; ring)
      · exact ((((hasDerivAt_pow 2 p.2).div_const 2).fun_neg.fun_mul (hc 0)).fun_add
          ((hasDerivAt_id' p.2).fun_mul (hc 1))).fun_add (hc 2) |>.congr_deriv
          (by dsimp [solV]; ring)
    rwa [antiDiag3_vec_expand (v := solV p.1 p.2) (solFrame_antiDiag p.1 p.2)] at hdrv
  · rw [hasDerivAt_darbouxFrame3_frenet_iff, hκ_eq]
    refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, hasDerivAt_pi.mpr fun i ↦ ?_,
      hasDerivAt_pi.mpr fun i ↦ ?_⟩ <;>
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · exact ((hasDerivAt_solK_s p.1 p.2).fun_pow 2).fun_neg.congr_deriv
        (by dsimp [solN, solVecN]; ring)
    · exact ((hasDerivAt_solK_s p.1 p.2).fun_mul (hu2s_s p.1 p.2)).fun_neg.congr_deriv
        (by dsimp [solN, solVecN]; ring)
    · exact (((hu2s_s p.1 p.2).fun_pow 2).const_mul (1 / 2)).congr_deriv
        (by dsimp [solN, solVecN]; ring)
    · exact (((hasDerivAt_solU1_s p.1 p.2).const_mul 2).fun_mul
        (hasDerivAt_solK_s p.1 p.2)).fun_neg.congr_deriv
        (by dsimp [solT, solVecT, solB, solVecB]; ring)
    · exact (((hasDerivAt_solK_s p.1 p.2).fun_mul (hu2_s p.1 p.2)).fun_add
        ((hasDerivAt_solU1_s p.1 p.2).fun_mul (hu2s_s p.1 p.2))).fun_neg.congr_deriv
        (by dsimp [solT, solVecT, solB, solVecB]; ring)
    · exact ((hu2_s p.1 p.2).fun_mul (hu2s_s p.1 p.2)).congr_deriv
        (by dsimp [solT, solVecT, solB, solVecB]; ring)
    · exact (((hasDerivAt_solU1_s p.1 p.2).fun_pow 2).const_mul 2).congr_deriv
        (by dsimp [solN, solVecN]; ring)
    · exact (((hasDerivAt_solU1_s p.1 p.2).const_mul 2).fun_mul (hu2_s p.1 p.2)).congr_deriv
        (by dsimp [solN, solVecN]; ring)
    · exact ((hu2_s p.1 p.2).fun_pow 2).fun_neg.congr_deriv (by dsimp [solN, solVecN]; ring)
  · rw [hasDerivAt_darbouxFrame3_movingTime_iff, hf_eq, hg_eq, hκ_eq]
    refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, hasDerivAt_pi.mpr fun i ↦ ?_,
      hasDerivAt_pi.mpr fun i ↦ ?_⟩ <;>
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · exact ((hk_t p.1 p.2).fun_pow 2).fun_neg.congr_deriv
        (by dsimp [solT, solVecT, solN, solVecN]; ring)
    · exact ((hk_t p.1 p.2).fun_mul (hu2s_t p.1 p.2)).fun_neg.congr_deriv
        (by dsimp [solT, solVecT, solN, solVecN]; ring)
    · exact (((hu2s_t p.1 p.2).fun_pow 2).const_mul (1 / 2)).congr_deriv
        (by dsimp [solT, solVecT, solN, solVecN]; ring)
    · exact (((hu1_t p.1 p.2).const_mul 2).fun_mul (hk_t p.1 p.2)).fun_neg.congr_deriv
        (by dsimp [solT, solVecT, solB, solVecB]; ring)
    · exact (((hk_t p.1 p.2).fun_mul (hu2_t p.1 p.2)).fun_add
        ((hu1_t p.1 p.2).fun_mul (hu2s_t p.1 p.2))).fun_neg.congr_deriv
        (by dsimp [solT, solVecT, solB, solVecB]; ring)
    · exact ((hu2_t p.1 p.2).fun_mul (hu2s_t p.1 p.2)).congr_deriv
        (by dsimp [solT, solVecT, solB, solVecB]; ring)
    · exact (((hu1_t p.1 p.2).fun_pow 2).const_mul 2).congr_deriv
        (by dsimp [solN, solVecN, solB, solVecB]; ring)
    · exact (((hu1_t p.1 p.2).const_mul 2).fun_mul (hu2_t p.1 p.2)).congr_deriv
        (by dsimp [solN, solVecN, solB, solVecB]; ring)
    · exact ((hu2_t p.1 p.2).fun_pow 2).fun_neg.congr_deriv
        (by dsimp [solN, solVecN, solB, solVecB]; ring)

private lemma sol0_values :
    let F := Hirota.kdvOneSolitonTau 1 1 (Real.log 2)
    let κ := Hirota.kdvLogPotential F
    F 0 0 = 3 ∧ deriv (fun u ↦ F u 0) 0 = 2 ∧ iteratedDeriv 2 (fun u ↦ F u 0) 0 = 2 ∧
      iteratedDeriv 3 (fun u ↦ F u 0) 0 = 2 ∧ iteratedDeriv 4 (fun u ↦ F u 0) 0 = 2 ∧
      κ 0 0 = -(4 / 9 : ℝ) ∧ solA 0 0 = (11 / 9 : ℝ) ∧ solBcoef 0 0 = -(8 / 27 : ℝ) ∧
      solC 0 0 = -(16 / 81 : ℝ) ∧ deriv (fun y ↦ solC y 0) 0 = (32 / 243 : ℝ) ∧
      deriv (fun y ↦ F y 0 ^ 2 * deriv (fun z ↦ solC z 0) y /
        (F y 0 * iteratedDeriv 2 (fun u ↦ F u 0) y - deriv (fun u ↦ F u 0) y ^ 2)) 0 =
        (16 / 81 : ℝ) := by
  intro F κ
  have hE0 : solE 0 = 2 := by simp [solE]
  have hF0 : F 0 0 = 3 := by dsimp only [F]; rw [solTau_eq]; simp [hE0]; norm_num
  have hds : ∀ k, 0 < k → iteratedDeriv k (fun u ↦ F u 0) 0 = 2 := fun k hk ↦ by
    have h := solTau_iteratedDeriv_s hk 0 0; rwa [zero_add, hE0] at h
  have h1 : deriv (fun u ↦ F u 0) 0 = 2 := by simpa only [iteratedDeriv_one] using hds 1 one_pos
  have h2 := hds 2 (by norm_num)
  have h3 := hds 3 (by norm_num)
  have h4 := hds 4 (by norm_num)
  have hκ0 : κ 0 0 = -(4 / 9 : ℝ) := by
    dsimp only [κ, F]; rw [solTau_kdv_eq]; simp [solK, hE0]; norm_num
  have hu1_0 : solU1 0 = -(1 / 3 : ℝ) := by simp [solU1, hE0]; norm_num
  have hk_0 : solK 0 = -(4 / 9 : ℝ) := by simp [solK, hE0]; norm_num
  have hu2_0 : solU2 0 0 = 2 := by simp [solU2]
  have hu2s_0 : solU2s 0 0 = -(1 / 3 : ℝ) := by simp [solU2s, hu1_0]
  have hX0_0 : solX0 0 = ![0, 1, 0] := by ext i; fin_cases i <;> simp [solX0]
  have hV_0 : solV 0 0 = ![0, 0, 1] + solT 0 0 := by
    dsimp [solV]; rw [zero_add, hX0_0]
    ext i; fin_cases i <;> simp
  have hA0 : solA 0 0 = (11 / 9 : ℝ) := by
    rw [solA, hV_0, ← PseudoEuclidean.antiDiagInner_def, PseudoEuclidean.antiDiagInner_three]
    simp [solT, solB, solVecT, solVecB, hu1_0, hk_0, hu2_0, hu2s_0]; norm_num
  have hB0 : solBcoef 0 0 = -(8 / 27 : ℝ) := by
    rw [solBcoef, hV_0, ← PseudoEuclidean.antiDiagInner_def, PseudoEuclidean.antiDiagInner_three]
    simp [solT, solN, solVecT, solVecN, hu1_0, hk_0, hu2_0, hu2s_0]; norm_num
  have hC0 : solC 0 0 = -(16 / 81 : ℝ) := by
    rw [solC, hV_0, ← PseudoEuclidean.antiDiagInner_def, PseudoEuclidean.antiDiagInner_three]
    simp [solT, solVecT, hk_0, hu2s_0]; norm_num
  have hint := solX_isMoving.integrability
  have hCs0 : deriv (fun y ↦ solC y 0) 0 = (32 / 243 : ℝ) := by
    have h248 := hint.2.2; change _ - κ 0 0 * solBcoef 0 0 = 0 at h248
    rw [hκ0, hB0] at h248; linarith
  have hcd : ContDiffAt ℝ 4 (fun u ↦ F u 0) 0 := by
    change ContDiffAt ℝ 4 (Function.uncurry F ∘ fun u : ℝ ↦ (u, (0 : ℝ))) 0
    exact (solTau_contDiff5.of_le (by norm_num)).contDiffAt.comp (f := fun u : ℝ ↦ (u, (0 : ℝ)))
      0 ((contDiffAt_id (𝕜 := ℝ)).prodMk (contDiffAt_const (𝕜 := ℝ) (c := (0 : ℝ))))
  have hg0 : iteratedDeriv 2 (fun y ↦ κ y 0) 0 - 2 * κ 0 0 ^ 2 = -(20 / 81 : ℝ) := by
    have ⟨_, hg_eq, _⟩ := kdvLogPotential_f_g_h_eq hcd (by rw [hF0]; norm_num)
    rw [hg_eq, hF0, h1, h2, h3, h4]; norm_num
  have hBs0 : deriv (fun y ↦ solBcoef y 0) 0 = -(8 / 81 : ℝ) := by
    have h247 := hint.2.1; change _ + κ 0 0 * solA 0 0 - 2 * solC 0 0 = _ at h247
    rw [hκ0, hA0, hC0, hg0] at h247; linarith
  have hQ_deriv : deriv (fun y ↦ F y 0 ^ 2 * deriv (fun z ↦ solC z 0) y /
      (F y 0 * iteratedDeriv 2 (fun u ↦ F u 0) y - deriv (fun u ↦ F u 0) y ^ 2)) 0 =
      (16 / 81 : ℝ) := by
    have hQ0 : F 0 0 * iteratedDeriv 2 (fun u ↦ F u 0) 0 - deriv (fun u ↦ F u 0) 0 ^ 2 ≠ 0 := by
      rw [hF0, h1, h2]; norm_num
    have hev_B : (fun y ↦ F y 0 ^ 2 * deriv (fun z ↦ solC z 0) y /
        (F y 0 * iteratedDeriv 2 (fun u ↦ F u 0) y - deriv (fun u ↦ F u 0) y ^ 2)) =ᶠ[𝓝 0]
        fun y ↦ -(2 * solBcoef y 0) := by
      filter_upwards [slice_s_ev_kdv solX_isMoving.integrability_nhds,
        kdvLogPotential_eq_nhds_s hcd (by rw [hF0]; norm_num),
        kdvLogPotential_ne_nhds_s hcd (by rw [hF0]; norm_num) hQ0] with y hy hyκ ⟨_, hyF, hyQ⟩
      have h248 := hy.2.2; change _ - Hirota.kdvLogPotential F y 0 * solBcoef y 0 = 0 at h248
      rw [hyκ] at h248; field_simp [hyF, hyQ] at h248 ⊢; linarith
    rw [hev_B.deriv_eq, deriv.fun_neg, deriv_const_mul_field, hBs0]; norm_num
  exact ⟨hF0, h1, h2, h3, h4, hκ0, hA0, hB0, hC0, hCs0, hQ_deriv⟩

/-- **Joint regular KdV one-soliton moving null surface witness**: explicit `C²` surface
`solX(s, t)` in `M_3` generated by the KdV one-soliton `F(s, t) = 1 + 2 exp(s + t)` (`τ₀ = 2`)
at `(0, 0)` with `IsMovingNullSurfaceAt`, `IsBilinSurfaceRegularAt`, `IsBilinUnitNormalAt`,
`κ = Hirota.kdvLogPotential F` solving KdV, `C ≠ 0`, `C_s ≠ 0`, `A ≠ 0`, `F ≠ 0`, `F^2 ≠ 1`, and
`F F_{ss} - F_s^2 ≠ 0`. -/
theorem exists_regular_kdvOneSoliton_nullSurface_witness :
    ∃ (x tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ) (F A B C : ℝ → ℝ → ℝ),
      let κ := Hirota.kdvLogPotential F
      IsMovingNullSurfaceAt (PseudoEuclidean.antiDiagContBilin 3) x tVec nVec bVec κ
        (fun _ _ ↦ 2) (fun y r ↦ -(2 * deriv (fun z ↦ κ z r) y))
        (fun y r ↦ iteratedDeriv 2 (fun z ↦ κ z r) y - 2 * κ y r ^ 2)
        (fun y r ↦ -(2 ^ 2 * κ y r)) A B C 0 0 ∧
      PseudoEuclidean.IsBilinSurfaceRegularAt (PseudoEuclidean.antiDiagContBilin 3) x 0 0 ∧
      PseudoEuclidean.IsBilinUnitNormalAt (PseudoEuclidean.antiDiagContBilin 3) x
        (nullSurfaceNormal 1 B C tVec nVec) 0 0 ∧
      deriv (fun r ↦ κ 0 r) 0 = iteratedDeriv 3 (fun u ↦ κ u 0) 0 -
        6 * κ 0 0 * deriv (fun u ↦ κ u 0) 0 ∧
      ContDiffAt ℝ 4 (Function.uncurry F) (0, 0) ∧
      C 0 0 ≠ 0 ∧ deriv (fun y ↦ C y 0) 0 ≠ 0 ∧ A 0 0 ≠ 0 ∧
      F 0 0 ≠ 0 ∧ F 0 0 ^ 2 ≠ 1 ∧
      F 0 0 * iteratedDeriv 2 (fun u ↦ F u 0) 0 - deriv (fun u ↦ F u 0) 0 ^ 2 ≠ 0 ∧
      F 0 0 * iteratedDeriv 2 (fun u ↦ F u 0) 0 - deriv (fun u ↦ F u 0) 0 ^ 2 ≠ 1 ∧
      3 * F 0 0 * deriv (fun u ↦ F u 0) 0 * iteratedDeriv 2 (fun u ↦ F u 0) 0 -
        2 * deriv (fun u ↦ F u 0) 0 ^ 3 -
        F 0 0 ^ 2 * iteratedDeriv 3 (fun u ↦ F u 0) 0 ≠ 0 := by
  have ⟨hF0, h1, h2, h3, _, _, hA0, _, hC0, hCs0, _⟩ := sol0_values
  have hkdv :
      deriv (fun r ↦ Hirota.kdvLogPotential (Hirota.kdvOneSolitonTau 1 1 (Real.log 2)) 0 r) 0 =
        iteratedDeriv 3 (fun u ↦ Hirota.kdvLogPotential
          (Hirota.kdvOneSolitonTau 1 1 (Real.log 2)) u 0) 0 -
        6 * Hirota.kdvLogPotential (Hirota.kdvOneSolitonTau 1 1 (Real.log 2)) 0 0 *
          deriv (fun u ↦
            Hirota.kdvLogPotential (Hirota.kdvOneSolitonTau 1 1 (Real.log 2)) u 0) 0 := by
    have hk := Hirota.kdv_kdvOneSolitonTau 1 (Real.log 2) 0 0
    have hpow : (1 : ℝ) ^ 3 = 1 := by norm_num
    rw [hpow] at hk; linarith
  have hC_ne : solC 0 0 ≠ 0 := by rw [hC0]; norm_num
  refine ⟨solX, solT, solN, solB, Hirota.kdvOneSolitonTau 1 1 (Real.log 2), solA, solBcoef, solC,
    solX_isMoving, solX_isMoving.isBilinSurfaceRegularAt_iff.mpr hC_ne,
    solX_isMoving.isBilinUnitNormalAt (one_pow 2) hC_ne,
    hkdv, (solTau_contDiff5.of_le (by norm_num)).contDiffAt, hC_ne,
    by rw [hCs0]; norm_num, by rw [hA0]; norm_num,
    by rw [hF0]; norm_num, by rw [hF0]; norm_num,
    by rw [hF0, h1, h2]; norm_num, by rw [hF0, h1, h2]; norm_num,
    by rw [hF0, h1, h2, h3]; norm_num⟩

/-- **Erratum #6 (Sec. 6.1, eq. (382))**: On the regular KdV one-soliton moving null surface
`solX`, the true coefficient `h = -4 κ` equals `(8 / F^2)(F F_{ss} - F_s^2)`, whereas eq. (382)
misprints `4` instead of `8`. -/
theorem erratum_sec6_kdv_h_misprint :
    ∃ (x tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ) (F A B C : ℝ → ℝ → ℝ),
      let κ := Hirota.kdvLogPotential F
      IsMovingNullSurfaceAt (PseudoEuclidean.antiDiagContBilin 3) x tVec nVec bVec κ
        (fun _ _ ↦ 2) (fun y r ↦ -(2 * deriv (fun z ↦ κ z r) y))
        (fun y r ↦ iteratedDeriv 2 (fun z ↦ κ z r) y - 2 * κ y r ^ 2)
        (fun y r ↦ -(2 ^ 2 * κ y r)) A B C 0 0 ∧
      C 0 0 ≠ 0 ∧ F 0 0 ≠ 0 ∧
      F 0 0 * iteratedDeriv 2 (fun u ↦ F u 0) 0 - deriv (fun u ↦ F u 0) 0 ^ 2 ≠ 0 ∧
      -(2 ^ 2 * κ 0 0) = (8 / F 0 0 ^ 2) *
        (F 0 0 * iteratedDeriv 2 (fun u ↦ F u 0) 0 - deriv (fun u ↦ F u 0) 0 ^ 2) ∧
      -(2 ^ 2 * κ 0 0) ≠ (4 / F 0 0 ^ 2) *
        (F 0 0 * iteratedDeriv 2 (fun u ↦ F u 0) 0 - deriv (fun u ↦ F u 0) 0 ^ 2) := by
  rcases exists_regular_kdvOneSoliton_nullSurface_witness with
    ⟨x, tVec, nVec, bVec, F, A, B, C, hS, _, _, _, hcd, hC0, _, _, hF0, _, hQ0, _, _⟩
  have hF_s : ContDiffAt ℝ 4 (fun u ↦ F u 0) 0 := by
    change ContDiffAt ℝ 4 (Function.uncurry F ∘ fun u : ℝ ↦ (u, (0 : ℝ))) 0
    exact hcd.comp (f := fun u : ℝ ↦ (u, (0 : ℝ))) 0
      ((contDiffAt_id (𝕜 := ℝ)).prodMk (contDiffAt_const (𝕜 := ℝ) (c := (0 : ℝ))))
  have ⟨_, _, hh_eq⟩ := kdvLogPotential_f_g_h_eq hF_s hF0
  refine ⟨x, tVec, nVec, bVec, F, A, B, C, hS, hC0, hF0, hQ0, hh_eq, ?_⟩
  rw [hh_eq]; intro heq
  have hd : F 0 0 ^ 2 ≠ 0 := pow_ne_zero 2 hF0
  have h4 : (4 : ℝ) * (F 0 0 * iteratedDeriv 2 (fun u ↦ F u 0) 0 -
      deriv (fun u ↦ F u 0) 0 ^ 2) = 0 := by
    have hm := congrArg (· * F 0 0 ^ 2) heq
    field_simp [hd] at hm; linarith
  rcases mul_eq_zero.mp h4 with h | h
  · norm_num at h
  · exact hQ0 h

/-- **Erratum #7 (Sec. 6.1, eq. (384))**: On the regular KdV one-soliton moving null surface
`solX`, eq. (384) omits the factor `1/2` in front of `(F^2 C_s / (F F_{ss} - F_s^2))_s` inside
`A`, differing from the true `A(0, 0) = 11/9`. -/
theorem erratum_sec6_kdv_A_misprint :
    ∃ (x tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ) (F A B C : ℝ → ℝ → ℝ),
      let κ := Hirota.kdvLogPotential F
      let d1 := deriv (fun u ↦ F u 0) 0
      let d2 := iteratedDeriv 2 (fun u ↦ F u 0) 0
      let d3 := iteratedDeriv 3 (fun u ↦ F u 0) 0
      let d4 := iteratedDeriv 4 (fun u ↦ F u 0) 0
      let gF := (2 / F 0 0 ^ 4) * (2 * d1 ^ 4 - F 0 0 ^ 2 * d2 ^ 2 -
        4 * F 0 0 * d1 ^ 2 * d2 + 4 * F 0 0 ^ 2 * d1 * d3 - F 0 0 ^ 3 * d4)
      let Q : ℝ → ℝ := fun y ↦
        F y 0 * iteratedDeriv 2 (fun u ↦ F u 0) y - deriv (fun u ↦ F u 0) y ^ 2
      IsMovingNullSurfaceAt (PseudoEuclidean.antiDiagContBilin 3) x tVec nVec bVec κ
        (fun _ _ ↦ 2) (fun y r ↦ -(2 * deriv (fun z ↦ κ z r) y))
        (fun y r ↦ iteratedDeriv 2 (fun z ↦ κ z r) y - 2 * κ y r ^ 2)
        (fun y r ↦ -(2 ^ 2 * κ y r)) A B C 0 0 ∧
      C 0 0 ≠ 0 ∧ F 0 0 ≠ 0 ∧ Q 0 ≠ 0 ∧
      A 0 0 = -(F 0 0 ^ 2 / (2 * Q 0)) * (2 * C 0 0 +
        (1 / 2) * deriv (fun y ↦ F y 0 ^ 2 * deriv (fun z ↦ C z 0) y / Q y) 0 + gF) ∧
      A 0 0 ≠ -(F 0 0 ^ 2 / (2 * Q 0)) * (2 * C 0 0 +
        deriv (fun y ↦ F y 0 ^ 2 * deriv (fun z ↦ C z 0) y / Q y) 0 + gF) := by
  have ⟨hF0_v, h1_v, h2_v, h3_v, h4_v, _, _, _, hC0_v, _, hQ_drv⟩ := sol0_values
  have hcd : ContDiffAt ℝ 4 (fun u ↦ Hirota.kdvOneSolitonTau 1 1 (Real.log 2) u 0) 0 := by
    change ContDiffAt ℝ 4 (Function.uncurry (Hirota.kdvOneSolitonTau 1 1 (Real.log 2)) ∘
      fun u : ℝ ↦ (u, (0 : ℝ))) 0
    exact (solTau_contDiff5.of_le (by norm_num)).contDiffAt.comp 0
      ((contDiffAt_id (𝕜 := ℝ)).prodMk (contDiffAt_const (𝕜 := ℝ) (c := (0 : ℝ))))
  have hF0 : Hirota.kdvOneSolitonTau 1 1 (Real.log 2) 0 0 ≠ 0 := by rw [hF0_v]; norm_num
  have hQ0 : Hirota.kdvOneSolitonTau 1 1 (Real.log 2) 0 0 *
      iteratedDeriv 2 (fun u ↦ Hirota.kdvOneSolitonTau 1 1 (Real.log 2) u 0) 0 -
      deriv (fun u ↦ Hirota.kdvOneSolitonTau 1 1 (Real.log 2) u 0) 0 ^ 2 ≠ 0 := by
    rw [hF0_v, h1_v, h2_v]; norm_num
  have ⟨_, hA_eq⟩ := solX_isMoving.kdvLogPotential_A_B_eq hcd hF0 hQ0
  refine ⟨solX, solT, solN, solB, Hirota.kdvOneSolitonTau 1 1 (Real.log 2),
    solA, solBcoef, solC, solX_isMoving, by rw [hC0_v]; norm_num, hF0, hQ0, hA_eq, ?_⟩
  dsimp only
  rw [hA_eq, hQ_drv, hC0_v, hF0_v, h1_v, h2_v, h3_v, h4_v]
  norm_num

/-- **Erratum #8 (Sec. 6.1, eq. (397))**: On the regular KdV one-soliton moving null surface
`solX`, eq. (397) omits `F^2` in the denominator of `2 A / (F^2 C) * (F F_{ss} - F_s^2)`,
differing from both `bilinWeingartenMeanCurvature` and `-bilinMeanCurvature`. -/
theorem erratum_sec6_kdv_H_misprint :
    ∃ (x tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ) (F A B C : ℝ → ℝ → ℝ),
      let κ := Hirota.kdvLogPotential F
      let N := nullSurfaceNormal 1 B C tVec nVec
      let W := nullSurfaceWeingarten 1 κ (fun _ _ ↦ 2)
        (fun y r ↦ -(2 * deriv (fun z ↦ κ z r) y))
        (fun y r ↦ iteratedDeriv 2 (fun z ↦ κ z r) y - 2 * κ y r ^ 2)
        (fun y r ↦ -(2 ^ 2 * κ y r)) A B C 0 0
      let Q : ℝ → ℝ := fun y ↦
        F y 0 * iteratedDeriv 2 (fun u ↦ F u 0) y - deriv (fun u ↦ F u 0) y ^ 2
      let gF := (2 / F 0 0 ^ 4) * (2 * deriv (fun u ↦ F u 0) 0 ^ 4 - F 0 0 ^ 2 *
        iteratedDeriv 2 (fun u ↦ F u 0) 0 ^ 2 - 4 * F 0 0 * deriv (fun u ↦ F u 0) 0 ^ 2 *
        iteratedDeriv 2 (fun u ↦ F u 0) 0 + 4 * F 0 0 ^ 2 * deriv (fun u ↦ F u 0) 0 *
        iteratedDeriv 3 (fun u ↦ F u 0) 0 - F 0 0 ^ 3 * iteratedDeriv 4 (fun u ↦ F u 0) 0)
      let HsTerm := -(1 / 2 : ℝ) * deriv (fun y ↦ F y 0 ^ 2 * deriv (fun z ↦ C z 0) y /
        (C y 0 * Q y)) 0
      let misH := (1 / 2 : ℝ) * (HsTerm + (2 * A 0 0 / C 0 0) * Q 0 - 2 + gF / C 0 0)
      IsMovingNullSurfaceAt (PseudoEuclidean.antiDiagContBilin 3) x tVec nVec bVec κ
        (fun _ _ ↦ 2) (fun y r ↦ -(2 * deriv (fun z ↦ κ z r) y))
        (fun y r ↦ iteratedDeriv 2 (fun z ↦ κ z r) y - 2 * κ y r ^ 2)
        (fun y r ↦ -(2 ^ 2 * κ y r)) A B C 0 0 ∧
      C 0 0 ≠ 0 ∧ F 0 0 ≠ 0 ∧ Q 0 ≠ 0 ∧ A 0 0 ≠ 0 ∧ F 0 0 ^ 2 ≠ 1 ∧
      PseudoEuclidean.bilinWeingartenMeanCurvature W =
        (1 / 2 : ℝ) * (HsTerm + (2 * A 0 0 / (F 0 0 ^ 2 * C 0 0)) * Q 0 - 2 + gF / C 0 0) ∧
      -PseudoEuclidean.bilinMeanCurvature
        (PseudoEuclidean.antiDiagContBilin 3) x N 0 0 ≠ misH := by
  rcases exists_regular_kdvOneSoliton_nullSurface_witness with
    ⟨x, tVec, nVec, bVec, F, A, B, C, hS, _, _, _, hcd, hC0, _, hA0, hF0, hFsq, hQ0, _, _⟩
  have ⟨hW_eq, hH_eq, _⟩ :=
    hS.kdvLogPotential_curvatures antiDiagContBilin3_symm (one_pow 2) hC0 hcd hF0 hQ0
  refine ⟨x, tVec, nVec, bVec, F, A, B, C, hS, hC0, hF0, hQ0, hA0, hFsq, hW_eq, ?_⟩
  rw [hH_eq]; intro heq
  have hdiff : (2 * A 0 0 / (F 0 0 ^ 2 * C 0 0) - 2 * A 0 0 / C 0 0) *
      (F 0 0 * iteratedDeriv 2 (fun u ↦ F u 0) 0 - deriv (fun u ↦ F u 0) 0 ^ 2) = 0 := by
    linarith
  rcases mul_eq_zero.mp hdiff with h1 | h1
  · have hF2 : F 0 0 ^ 2 ≠ 0 := pow_ne_zero 2 hF0
    have hmul : 2 * A 0 0 * (1 - F 0 0 ^ 2) = 0 := by
      have hm := congrArg (· * (F 0 0 ^ 2 * C 0 0)) h1
      field_simp [hF2, hC0] at hm; linarith
    rcases mul_eq_zero.mp hmul with h2 | h2
    · exact hA0 (by linarith)
    · exact hFsq (by linarith)
  · exact hQ0 h1

/-- **Erratum #9 (Sec. 6.1, eq. (400))**: On the regular KdV one-soliton moving null surface
`solX`, eq. (400) omits `(F F_{ss} - F_s^2)` in the denominator of
`2 C_s / (C F (F F_{ss} - F_s^2)) * (3 F F_s F_{ss} - 2 F_s^3 - F^2 F_{sss})` inside `K`. -/
theorem erratum_sec6_kdv_K_misprint :
    ∃ (x tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ) (F A B C : ℝ → ℝ → ℝ),
      let κ := Hirota.kdvLogPotential F
      let N := nullSurfaceNormal 1 B C tVec nVec
      let Q : ℝ → ℝ → ℝ := fun y r ↦
        F y r * iteratedDeriv 2 (fun u ↦ F u r) y - deriv (fun u ↦ F u r) y ^ 2
      let gF := (2 / F 0 0 ^ 4) * (2 * deriv (fun u ↦ F u 0) 0 ^ 4 - F 0 0 ^ 2 *
        iteratedDeriv 2 (fun u ↦ F u 0) 0 ^ 2 - 4 * F 0 0 * deriv (fun u ↦ F u 0) 0 ^ 2 *
        iteratedDeriv 2 (fun u ↦ F u 0) 0 + 4 * F 0 0 ^ 2 * deriv (fun u ↦ F u 0) 0 *
        iteratedDeriv 3 (fun u ↦ F u 0) 0 - F 0 0 ^ 3 * iteratedDeriv 4 (fun u ↦ F u 0) 0)
      let HsTerm := -(1 / 2 : ℝ) * deriv (fun y ↦ F y 0 ^ 2 * deriv (fun z ↦ C z 0) y /
        (C y 0 * Q y 0)) 0
      let HtTerm := -(1 / 2 : ℝ) * deriv (fun r ↦ F 0 r ^ 2 * deriv (fun z ↦ C z r) 0 /
        (C 0 r * Q 0 r)) 0
      let fPoly := 3 * F 0 0 * deriv (fun u ↦ F u 0) 0 * iteratedDeriv 2 (fun u ↦ F u 0) 0 -
        2 * deriv (fun u ↦ F u 0) 0 ^ 3 - F 0 0 ^ 2 * iteratedDeriv 3 (fun u ↦ F u 0) 0
      IsMovingNullSurfaceAt (PseudoEuclidean.antiDiagContBilin 3) x tVec nVec bVec κ
        (fun _ _ ↦ 2) (fun y r ↦ -(2 * deriv (fun z ↦ κ z r) y))
        (fun y r ↦ iteratedDeriv 2 (fun z ↦ κ z r) y - 2 * κ y r ^ 2)
        (fun y r ↦ -(2 ^ 2 * κ y r)) A B C 0 0 ∧
      C 0 0 ≠ 0 ∧ deriv (fun y ↦ C y 0) 0 ≠ 0 ∧ F 0 0 ≠ 0 ∧ Q 0 0 ≠ 0 ∧ Q 0 0 ≠ 1 ∧
      fPoly ≠ 0 ∧
      PseudoEuclidean.bilinGaussCurvature (PseudoEuclidean.antiDiagContBilin 3) x N 0 0 =
        (gF / C 0 0) * (HsTerm - 2) + (2 / (F 0 0 ^ 2 * C 0 0)) * Q 0 0 *
          (HtTerm + (2 * deriv (fun y ↦ C y 0) 0 / (C 0 0 * F 0 0 * Q 0 0)) * fPoly -
            (8 / F 0 0 ^ 2) * Q 0 0) ∧
      PseudoEuclidean.bilinGaussCurvature (PseudoEuclidean.antiDiagContBilin 3) x N 0 0 ≠
        (gF / C 0 0) * (HsTerm - 2) + (2 / (F 0 0 ^ 2 * C 0 0)) * Q 0 0 *
          (HtTerm + (2 * deriv (fun y ↦ C y 0) 0 / (C 0 0 * F 0 0)) * fPoly -
            (8 / F 0 0 ^ 2) * Q 0 0) := by
  rcases exists_regular_kdvOneSoliton_nullSurface_witness with
    ⟨x, tVec, nVec, bVec, F, A, B, C, hS, _, _, _, hcd, hC0, hCs0, _, hF0, _, hQ0, hQ1, hfP⟩
  have ⟨_, _, hK_eq⟩ :=
    hS.kdvLogPotential_curvatures antiDiagContBilin3_symm (one_pow 2) hC0 hcd hF0 hQ0
  refine ⟨x, tVec, nVec, bVec, F, A, B, C, hS, hC0, hCs0, hF0, hQ0, hQ1, hfP, hK_eq, ?_⟩
  rw [hK_eq]; intro heq
  let q0 := F 0 0 * iteratedDeriv 2 (fun u ↦ F u 0) 0 - deriv (fun u ↦ F u 0) 0 ^ 2
  let fp := 3 * F 0 0 * deriv (fun u ↦ F u 0) 0 * iteratedDeriv 2 (fun u ↦ F u 0) 0 -
    2 * deriv (fun u ↦ F u 0) 0 ^ 3 - F 0 0 ^ 2 * iteratedDeriv 3 (fun u ↦ F u 0) 0
  have hQ_ne : q0 ≠ 0 := hQ0
  have hnum : (2 / (F 0 0 ^ 2 * C 0 0)) * q0 *
      ((2 * deriv (fun y ↦ C y 0) 0 / (C 0 0 * F 0 0 * q0) -
        2 * deriv (fun y ↦ C y 0) 0 / (C 0 0 * F 0 0)) * fp) = 0 := by
    change _ = _ at heq; dsimp only [q0, fp]; linarith
  have hF2 : F 0 0 ^ 2 ≠ 0 := pow_ne_zero 2 hF0
  have hzero : 4 * deriv (fun y ↦ C y 0) 0 * (1 - q0) * fp = 0 := by
    have hm := congrArg (· * (F 0 0 ^ 3 * C 0 0 ^ 2)) hnum
    field_simp [hF0, hF2, hC0, hQ_ne] at hm; linarith
  rcases mul_eq_zero.mp hzero with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hCs0 (by linarith)
    · exact hQ1 (by dsimp only [q0] at h2; linarith)
  · exact hfP h1

end SolitonWitnessAndErrata

end Papers.arxiv_2401_12841
