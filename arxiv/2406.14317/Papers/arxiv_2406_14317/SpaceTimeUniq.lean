module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Renac, "Maximum principle
   preserving time implicit DGSEM for nonlinear scalar conservation laws", arXiv:2406.14317,
   https://arxiv.org/abs/2406.14317. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14317.Defs
public import Papers.arxiv_2406_14317.FluxLemmas
public import Papers.arxiv_2406_14317.DGSEMAlgebra
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre

import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
import PaperLib.NumericalAnalysis.SummationByParts.GaussLobattoSBP
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Direct Uniqueness and Structural Remarks for Space-Time Implicit DGSEM

Direct `ν = 0` M-matrix uniqueness of bounded solutions to the space-time DGSEM scheme with
local graph viscosity (`arXiv:2406.14317`, Section 4), together with the closed-form GLL
differentiation matrix formula, penultimate Legendre node sign, sparse low-order stiffness
operator (`rk:sparse_low_order`), and 1D scaling-limiter equivalence. All theorems rely only on
standard Lean axioms.

## Main declarations

- **GLL differentiation & reachability**: `lobattoPoly_derivative_eq`,
  `gllDiffMatrix_eq_legendre_div`, `legendre_eval_gllRefNodes_penultimate_neg`,
  `gll_reachability_stiffness_pos`, `maxOffDiagDiffRatio_pos`.
- **Temporal flux monotonicity & Lipschitz estimates**: `ecTimeFlux_mono_left`,
  `ecTimeFlux_mono_right`, `dgsemTimeSkewFlux`, `dgsemTimeSkewFlux_skew`,
  `dgsemTimeSkewFlux_monotoneOn`, `dgsemTimeSkewFlux_sub_ge_of_stiffness_pos`,
  `abs_dgsemTimeSkewFlux_sub_le`.
- **Direct `ν = 0` space-time uniqueness**: `unique_spaceTimeDGSEMSolution_mem_Icc`.
- **Remarks**: `sparseStiffness`, `sparseStiffness_sbp`, `sparseStiffness_row_sum`,
  `sparseStiffness_col_sum`, `sparseDiffMatrix`,
  `sparseDiffMatrix_satisfiesMetricIdentities_const`, `scalingLimiter_1d_equiv`,
  `scalingLimiter_1d_tendsto_zero`.

## Source correspondence

`article_implicit_DGSEM_scalar_NL_eqn.tex` (`arXiv:2406.14317`):
`eq:space_time_DGSEM`–`eq:EC_time_flux` (L819–845), `th:exist_uniq_sol_stDGSEM_GV` uniqueness
(L878–886, L920–960, direct `ν = 0` proof), `rk:sparse_low_order` (L1006–1009), and 1D
scaling-limiter rewrite and large-viscosity limit (L1052–1055). See `README.md`.
-/

public section

namespace Papers.arxiv_2406_14317

open MeasureTheory
open scoped Polynomial Matrix Topology InnerProductSpace RealInnerProductSpace
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin

/-! ### 1. Closed-Form GLL Differentiation Matrix and Reachability -/

section GLLReachability

/-- Differential identity `((1 - X ^ 2) * (P_q)')' = -q (q + 1) P_q` from the Legendre ODE. -/
theorem lobattoPoly_derivative_eq (q : ℕ) :
    ((1 - Polynomial.X ^ 2) * (Polynomial.legendre q).derivative).derivative =
      -Polynomial.C ((q : ℝ) * ((q : ℝ) + 1)) * Polynomial.legendre q := by
  have hode := Polynomial.legendre_ode q
  rw [Function.iterate_succ_apply', Function.iterate_one] at hode
  rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_X_sq, zero_sub]; linear_combination hode

private lemma poly_eq_zero_of_roots {n : ℕ} (R : ℝ[X]) (hdeg : R.natDegree < n)
    {f : Fin n → ℝ} (hf : Function.Injective f) (hroot : ∀ j, R.eval (f j) = 0) : R = 0 := by
  classical
  by_contra hR
  have hsub : Finset.univ.image f ⊆ R.roots.toFinset := fun x hx ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR).mpr (hroot j))
  have hcard : n ≤ R.natDegree := calc
    n = (Finset.univ.image f).card := by
          rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    _ ≤ R.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ R.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' R)
  omega

/-- Closed-form off-diagonal formula for the GLL differentiation matrix (`1 ≤ q`, `r ≠ m`):
`D^q_{rm} = P_q(ξ_r) / (P_q(ξ_m) (ξ_r - ξ_m))`. -/
theorem gllDiffMatrix_eq_legendre_div {q : ℕ} (hq : 1 ≤ q) {r m : Fin (q + 1)} (hrm : r ≠ m) :
    gllDiffMatrix q r m =
      (Polynomial.legendre q).eval (gllRefNodes q r) /
        ((Polynomial.legendre q).eval (gllRefNodes q m) *
          (gllRefNodes q r - gllRefNodes q m)) := by
  classical
  set ξ := gllRefNodes q; set P := Polynomial.legendre q
  set ℓ : ℝ[X] := Lagrange.basis Finset.univ ξ m
  set A : ℝ[X] := (1 - Polynomial.X ^ 2) * P.derivative
  set B : ℝ[X] := ℓ * (Polynomial.X - Polynomial.C (ξ m)); have hξ := injective_gllRefNodes q
  have hℓ_ne : ℓ ≠ 0 := Lagrange.basis_ne_zero hξ.injOn (Finset.mem_univ m)
  have hXm : (Polynomial.X - Polynomial.C (ξ m)).Monic := Polynomial.monic_X_sub_C _
  have hℓ_deg : ℓ.natDegree = q := by
    simpa [ℓ] using Lagrange.natDegree_basis hξ.injOn (Finset.mem_univ m)
  have hB_deg : B.natDegree = q + 1 := by
    rw [Polynomial.natDegree_mul hℓ_ne hXm.ne_zero, hℓ_deg, Polynomial.natDegree_X_sub_C]
  have hB_lc : B.coeff (q + 1) ≠ 0 := by
    rw [← hB_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero hℓ_ne hXm.ne_zero)
  have hA_deg : A.natDegree ≤ q + 1 := by
    have h1X : ((1 : ℝ[X]) - Polynomial.X ^ 2).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hlt := Polynomial.natDegree_derivative_lt (p := P)
      (by rw [Polynomial.natDegree_legendre]; omega)
    rw [Polynomial.natDegree_legendre] at hlt; exact Polynomial.natDegree_mul_le.trans (by omega)
  set c : ℝ := A.coeff (q + 1) / B.coeff (q + 1); set R : ℝ[X] := A - Polynomial.C c * B
  have hR_deg : R.natDegree ≤ q := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hlt
    · rw [div_mul_cancel₀ _ hB_lc, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA_deg hlt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hB_deg ▸ hlt), mul_zero, sub_zero]
  have hR_zero : R = 0 := poly_eq_zero_of_roots R (Nat.lt_succ_of_le hR_deg) hξ fun j ↦ by
    have hA0 : A.eval (gllRefNodes q j) = 0 := eval_lobattoPoly_gllRefNodes hq j
    have hB0 : B.eval (gllRefNodes q j) = 0 := by
      rw [Polynomial.eval_mul]; by_cases hjm : j = m
      · subst hjm; simp [ξ]
      · simp [ℓ, ξ, Lagrange.eval_basis_of_ne (Ne.symm hjm) (Finset.mem_univ j)]
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hA0, hB0,
      mul_zero, sub_zero]
  have hAB := congrArg Polynomial.derivative (sub_eq_zero.mp hR_zero)
  rw [lobattoPoly_derivative_eq, Polynomial.derivative_C_mul, Polynomial.derivative_mul,
    Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
    sub_zero, mul_one] at hAB
  have hc_eq : -((q : ℝ) * ((q : ℝ) + 1)) * P.eval (ξ m) = c := by
    have hm := congrArg (Polynomial.eval (ξ m)) hAB
    simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_X, sub_self, mul_zero, zero_add] at hm
    rwa [show ℓ = Lagrange.basis Finset.univ ξ m from rfl,
      Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ m), mul_one] at hm
  have hr := congrArg (Polynomial.eval (ξ r)) hAB
  simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_X] at hr
  rw [show ℓ = Lagrange.basis Finset.univ ξ m from rfl,
    Lagrange.eval_basis_of_ne hrm.symm (Finset.mem_univ r), add_zero,
    ← gllDiffMatrix_apply, ← hc_eq] at hr; have hqq1 : -((q : ℝ) * ((q : ℝ) + 1)) ≠ 0 :=
    neg_ne_zero.mpr (mul_pos (Nat.cast_pos.mpr hq) (by positivity)).ne'
  exact eq_div_of_mul_eq
    (mul_ne_zero (legendre_eval_gllRefNodes_ne_zero hq m) (sub_ne_zero.mpr (hξ.ne hrm)))
    (by linear_combination -mul_left_cancel₀ hqq1 (by linear_combination hr :
      -((q : ℝ) * ((q : ℝ) + 1)) * P.eval (ξ r) =
        -((q : ℝ) * ((q : ℝ) + 1)) * (P.eval (ξ m) * (gllDiffMatrix q r m * (ξ r - ξ m)))))

/-- For `1 ≤ q`, the degree-`q` Legendre polynomial is strictly negative at the penultimate GLL
node `⟨q - 1, _⟩`. -/
theorem legendre_eval_gllRefNodes_penultimate_neg {q : ℕ} (hq : 1 ≤ q) :
    (Polynomial.legendre q).eval (gllRefNodes q ⟨q - 1, by omega⟩) < 0 := by
  by_cases hq1 : q = 1
  · subst hq1; change (Polynomial.legendre 1).eval (gllRefNodes 1 0) < 0
    rw [gllRefNodes_zero, Polynomial.legendre_eval_neg_one]; norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩; have hk1 : 1 ≤ k := by omega
    set P := Polynomial.legendre (k + 1); set x := Quadrature.gaussLegendreUnitNodes k
    have hx_mono := Quadrature.strictMono_gaussLegendreUnitNodes k
    have hx_Ioo := Quadrature.gaussLegendreUnitNodes_mem_Ioo k
    have hx_root := Quadrature.eval_shiftedLegendreReal_gaussLegendreUnitNodes k
    have hrolle : ∀ i : Fin k, ∃ y ∈ Set.Ioo (x i.castSucc) (x i.succ),
        (Quadrature.shiftedLegendreReal (k + 1)).derivative.eval y = 0 := fun i ↦ by
      obtain ⟨y, hy_m, hy_d⟩ := exists_deriv_eq_zero (hx_mono Fin.castSucc_lt_succ)
        (continuous_iff_continuousAt.mpr fun t ↦
          ((Quadrature.shiftedLegendreReal (k + 1)).hasDerivAt t).continuousAt).continuousOn
        ((hx_root i.castSucc).trans (hx_root i.succ).symm)
      exact ⟨y, hy_m, by simpa [Polynomial.deriv] using hy_d⟩
    choose y hy_mem hy_root using hrolle
    have hy_mono : StrictMono y := fun i j hij ↦ (hy_mem i).2.trans
      ((hx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hy_mem j).1)
    have hy_Ioo : ∀ i : Fin k, y i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦
      ⟨(hx_Ioo i.castSucc).1.trans (hy_mem i).1, (hy_mem i).2.trans (hx_Ioo i.succ).2⟩
    let uInt : Fin (k + 1 - 1) → ℝ := fun i ↦
      Quadrature.gaussLobattoUnitNodes (k + 1) ⟨i.1 + 1, by omega⟩
    have hu_Ioo : ∀ i : Fin (k + 1 - 1), uInt i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
      have h0 := Quadrature.strictMono_gaussLobattoUnitNodes hq
        (Fin.lt_def.mpr (by simp) : (0 : Fin (k + 2)) < ⟨i.1 + 1, by omega⟩)
      have h1 := Quadrature.strictMono_gaussLobattoUnitNodes hq
        (Fin.lt_def.mpr (by simp) : (⟨i.1 + 1, by omega⟩ : Fin (k + 2)) < Fin.last (k + 1))
      rw [Quadrature.gaussLobattoUnitNodes_zero] at h0
      rw [Quadrature.gaussLobattoUnitNodes_last hq] at h1; exact ⟨h0, h1⟩
    have hu_root : ∀ i : Fin (k + 1 - 1),
        (Quadrature.shiftedLegendreReal (k + 1)).derivative.eval (uInt i) = 0 := fun i ↦
      (mul_eq_zero.mp (by simpa [Polynomial.eval_mul, Polynomial.eval_sub] using
        Quadrature.eval_lobattoPoly_gaussLobattoUnitNodes hq ⟨i.1 + 1, by omega⟩)).resolve_left
        (mul_ne_zero (hu_Ioo i).1.ne' (sub_ne_zero.mpr (hu_Ioo i).2.ne'))
    have hu_eq_y := (Quadrature.existsUnique_strictMono_roots_derivative_shiftedLegendreReal
      hq).unique ⟨fun _ _ hij ↦ Quadrature.strictMono_gaussLobattoUnitNodes hq
        (Fin.mk_lt_mk.mpr (by omega)), hu_Ioo, hu_root⟩ ⟨fun _ _ hij ↦ hy_mono hij,
        fun i ↦ hy_Ioo ⟨i.1, by omega⟩, fun i ↦ hy_root ⟨i.1, by omega⟩⟩
    have hpen_unit : Quadrature.gaussLobattoUnitNodes (k + 1) ⟨k, by omega⟩ =
        y ⟨k - 1, by omega⟩ := by
      have h := congrFun hu_eq_y ⟨k - 1, by omega⟩; dsimp only [uInt] at h
      rwa [show (⟨(⟨k - 1, by omega⟩ : Fin (k + 1 - 1)).1 + 1, by omega⟩ : Fin (k + 2)) =
        ⟨k, by omega⟩ from Fin.ext (by simp; omega)] at h
    set r : Fin (k + 1) → ℝ := fun j ↦ -1 + 2 * x j
    have hr_mono : StrictMono r := fun _ _ hij ↦ by dsimp only [r]; linarith [hx_mono hij]
    have hr_root : ∀ j : Fin (k + 1), P.eval (r j) = 0 := fun j ↦ by
      rw [show P = Polynomial.legendre (k + 1) from rfl,
        Polynomial.legendre_eval_eq_neg_one_pow_mul_aeval_add_one_div_two,
        show (r j + 1) / 2 = x j by dsimp only [r]; ring, Polynomial.aeval_def,
        Polynomial.eval₂_eq_eval_map, show (algebraMap ℤ ℝ) = Int.castRingHom ℝ from rfl,
        ← Quadrature.shiftedLegendreReal_def, hx_root j, mul_zero]
    set ξpen : ℝ := gllRefNodes (k + 1) ⟨k, by omega⟩
    have hξ_mem : r ⟨k - 1, by omega⟩ < ξpen ∧ ξpen < r (Fin.last k) := by
      have hy_pair := hy_mem ⟨k - 1, by omega⟩
      rw [show (⟨k - 1, by omega⟩ : Fin k).castSucc = ⟨k - 1, by omega⟩ from rfl,
        show (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k from Fin.ext (by simp; omega)]
        at hy_pair
      have hξ_eq : ξpen = -1 + 2 * y ⟨k - 1, by omega⟩ := by
        dsimp only [ξpen]; rw [gllRefNodes_apply, gllPhysNodes_apply, affineFromUnit_apply,
          hpen_unit]; ring
      rw [hξ_eq]; dsimp only [r]; exact ⟨by linarith [hy_pair.1], by linarith [hy_pair.2]⟩
    set Q : ℝ[X] := Polynomial.C P.leadingCoeff *
      ∏ j : Fin (k + 1), (Polynomial.X - Polynomial.C (r j))
    have hP_deg : P.natDegree = k + 1 := Polynomial.natDegree_legendre (k + 1)
    have hP_lc : P.leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.legendre_ne_zero (k + 1))
    have hQ_deg : Q.natDegree = k + 1 := by
      rw [Polynomial.natDegree_C_mul hP_lc, Polynomial.natDegree_prod_of_monic _ _
        fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp
    have hQ_lc : Q.leadingCoeff = P.leadingCoeff := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        (Polynomial.monic_prod_X_sub_C r Finset.univ).leadingCoeff, mul_one]
    have hPQ_deg : (P - Q).natDegree ≤ k := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      fun n hn ↦ by
        simp only [Polynomial.coeff_sub]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hlt
        · rw [show P.coeff (k + 1) = P.leadingCoeff by rw [← hP_deg]; rfl,
            show Q.coeff (k + 1) = Q.leadingCoeff by rw [← hQ_deg]; rfl, hQ_lc, sub_self]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg ▸ hlt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg ▸ hlt), sub_zero]
    have hPQ : P = Q := sub_eq_zero.mp <| poly_eq_zero_of_roots (P - Q)
      (Nat.lt_succ_of_le hPQ_deg) hr_mono.injective fun j ↦ by
        simp [Q, hr_root j, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ j)]
    have h1_eval : P.leadingCoeff * ∏ j : Fin (k + 1), (1 - r j) = 1 := by
      have h1 := congrArg (Polynomial.eval 1) hPQ; rw [Polynomial.legendre_eval_one] at h1
      simpa [Q, Polynomial.eval_prod] using h1.symm
    have hlc_pos : 0 < P.leadingCoeff := pos_of_mul_pos_left (by rw [h1_eval]; exact zero_lt_one)
      (Finset.prod_pos fun j _ ↦ sub_pos.mpr (by dsimp only [r]; linarith [(hx_Ioo j).2])).le
    have hprod_left_pos : 0 < ∏ j : Fin k, (ξpen - r j.castSucc) :=
      Finset.prod_pos fun j _ ↦ sub_pos.mpr <| (hr_mono.monotone
        (by simp only [Fin.le_def, Fin.val_castSucc]; omega :
          j.castSucc ≤ (⟨k - 1, by omega⟩ : Fin (k + 1)))).trans_lt hξ_mem.1
    change P.eval ξpen < 0; rw [hPQ]; dsimp only [Q]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Fin.prod_univ_castSucc]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact mul_neg_of_pos_of_neg hlc_pos
      (mul_neg_of_pos_of_neg hprod_left_pos (sub_neg.mpr hξ_mem.2))

/-- Two-step temporal reachability in the GLL stiffness matrix for `1 ≤ q`:
- `Q^q_{q-1, q} > 0`, and
- for every `r < q - 1`, either `Q^q_{r, q} > 0` or `Q^q_{r, q-1} > 0`. -/
theorem gll_reachability_stiffness_pos {q : ℕ} (hq : 1 ≤ q) :
    0 < stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) ⟨q - 1, by omega⟩ (Fin.last q) ∧
      ∀ r : Fin (q + 1), r.1 < q - 1 →
        0 < stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) r (Fin.last q) ∨
          0 < stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) r ⟨q - 1, by omega⟩ := by
  have hP_last : (Polynomial.legendre q).eval (gllRefNodes q (Fin.last q)) = 1 := by
    rw [gllRefNodes_last hq, Polynomial.legendre_eval_one]
  have hP_pen := legendre_eval_gllRefNodes_penultimate_neg hq
  have hQ_pos : ∀ {a b : Fin (q + 1)}, a < b →
      ((Polynomial.legendre q).eval (gllRefNodes q a) < 0 ∧
        0 < (Polynomial.legendre q).eval (gllRefNodes q b) ∨
       0 < (Polynomial.legendre q).eval (gllRefNodes q a) ∧
        (Polynomial.legendre q).eval (gllRefNodes q b) < 0) →
      0 < stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) a b := fun {a b} hab hsgn ↦ by
    rw [stiffnessMatrix_apply, gllDiffMatrix_eq_legendre_div hq hab.ne]
    refine mul_pos (gllRefWeights_pos hq a) ?_
    have hdx := sub_neg.mpr (strictMono_gllRefNodes hq hab); rcases hsgn with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact div_pos_of_neg_of_neg ha (mul_neg_of_pos_of_neg hb hdx)
    · exact div_pos ha (mul_pos_of_neg_of_neg hb hdx)
  refine ⟨hQ_pos (by simp [Fin.lt_def]; omega) (Or.inl ⟨hP_pen, hP_last ▸ zero_lt_one⟩),
    fun r hr ↦ ?_⟩
  rcases lt_or_gt_of_ne (legendre_eval_gllRefNodes_ne_zero hq r) with hneg | hpos
  · exact Or.inl (hQ_pos (by simp [Fin.lt_def]; omega) (Or.inl ⟨hneg, hP_last ▸ zero_lt_one⟩))
  · exact Or.inr (hQ_pos (by simp [Fin.lt_def]; omega) (Or.inr ⟨hpos, hP_pen⟩))

/-- For `1 ≤ p`, `maxOffDiagDiffRatio p` is strictly positive. -/
theorem maxOffDiagDiffRatio_pos {p : ℕ} (hp : 1 ≤ p) : 0 < maxOffDiagDiffRatio p := by
  have hQ_pos := (gll_reachability_stiffness_pos hp).1; rw [stiffnessMatrix_apply] at hQ_pos
  have hD_pos := pos_of_mul_pos_right hQ_pos (gllRefWeights_pos hp ⟨p - 1, by omega⟩).le
  exact (div_pos (abs_pos.mpr hD_pos.ne') (gllRefWeights_pos hp (Fin.last p))).trans_le
    (div_le_maxOffDiagDiffRatio hp (by simp [Fin.ext_iff]; omega))

end GLLReachability

/-! ### 2. Temporal EC-Flux Monotonicity and Skew-Symmetric Operators -/

section TemporalSkewFlux

/-- Monotonicity of `ecTimeFlux ϑ` in its left argument for any strictly convex `C²` entropy. -/
theorem ecTimeFlux_mono_left {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {uL₁ uL₂ uR : ℝ} (hL : uL₁ ≤ uL₂) : ecTimeFlux ϑ uL₁ uR ≤ ecTimeFlux ϑ uL₂ uR := by
  rw [ecTimeFlux_apply, ecTimeFlux_apply]; refine intervalIntegral.integral_mono_on zero_le_one
    ((continuousOn_entropyInv_comp hϑ uL₁ uR).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    ((continuousOn_entropyInv_comp hϑ uL₂ uR).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    fun θ hθ ↦ (strictMono_entropyVar hϑ).le_iff_le.mp ?_
  rw [entropyVar_entropyInv_convexComb (uL := uL₁) (uR := uR) hϑ hθ,
    entropyVar_entropyInv_convexComb (uL := uL₂) (uR := uR) hϑ hθ]
  nlinarith [hθ.2, (strictMono_entropyVar hϑ).monotone hL]

/-- Monotonicity of `ecTimeFlux ϑ` in its right argument for any strictly convex `C²` entropy. -/
theorem ecTimeFlux_mono_right {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {uL uR₁ uR₂ : ℝ} (hR : uR₁ ≤ uR₂) : ecTimeFlux ϑ uL uR₁ ≤ ecTimeFlux ϑ uL uR₂ := by
  rw [ecTimeFlux_symm ϑ uL uR₁, ecTimeFlux_symm ϑ uL uR₂]; exact ecTimeFlux_mono_left hϑ hR

/-- Skew-symmetric temporal two-point flux with graph viscosity `dn`:
`G^t_{rm}(a, b) = (Q^q_{rm} - Q^q_{mr}) U_{ec}(a, b) + dn ω_r ω_m (a - b)`. -/
noncomputable def dgsemTimeSkewFlux (q : ℕ) (ϑ : ℝ → ℝ) (dn : ℝ) (r m : Fin (q + 1))
    (a b : ℝ) : ℝ :=
  (stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) r m -
    stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) m r) * ecTimeFlux ϑ a b +
    dn * gllRefWeights q r * gllRefWeights q m * (a - b)

theorem dgsemTimeSkewFlux_def (q : ℕ) (ϑ : ℝ → ℝ) (dn : ℝ) (r m : Fin (q + 1)) :
    dgsemTimeSkewFlux q ϑ dn r m = fun a b ↦
      (stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) r m -
        stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) m r) * ecTimeFlux ϑ a b +
        dn * gllRefWeights q r * gllRefWeights q m * (a - b) := by rfl

@[simp, grind =]
theorem dgsemTimeSkewFlux_apply (q : ℕ) (ϑ : ℝ → ℝ) (dn : ℝ) (r m : Fin (q + 1)) (a b : ℝ) :
    dgsemTimeSkewFlux q ϑ dn r m a b =
      (stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) r m -
        stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) m r) * ecTimeFlux ϑ a b +
        dn * gllRefWeights q r * gllRefWeights q m * (a - b) := by rfl

/-- Skew-symmetry `dgsemTimeSkewFlux q ϑ dn r m a b = -dgsemTimeSkewFlux q ϑ dn m r b a`. -/
theorem dgsemTimeSkewFlux_skew (q : ℕ) (ϑ : ℝ → ℝ) (dn : ℝ) (r m : Fin (q + 1)) (a b : ℝ) :
    dgsemTimeSkewFlux q ϑ dn r m a b = -dgsemTimeSkewFlux q ϑ dn m r b a := by
  simp only [dgsemTimeSkewFlux_apply]; rw [ecTimeFlux_symm ϑ a b]; ring

private lemma gllStiffness_sub_transpose_eq {q : ℕ} (hq : 1 ≤ q) {r m : Fin (q + 1)}
    (hrm : r ≠ m) :
    stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) r m -
        stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) m r =
      2 * stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) r m := by
  have hsbp := congrArg (fun M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ ↦ M r m)
    (gll_sbp_identity hq); simp only [Matrix.add_apply, Matrix.transpose_apply] at hsbp
  rw [sbpBoundaryOp_apply_of_ne (by omega) hrm] at hsbp; linarith

private lemma monotoneOn_gllSkew_add_visc {n : ℕ} (hn : 1 ≤ n) (F : ℝ → ℝ → ℝ)
    {m M Lf c : ℝ} (hLf : 0 ≤ Lf) (hc : 2 * Lf * maxOffDiagDiffRatio n ≤ c)
    (i k : Fin (n + 1)) (b : ℝ)
    (hLip : ∀ a₁ ∈ Set.Icc m M, ∀ a₂ ∈ Set.Icc m M, |F a₁ b - F a₂ b| ≤ Lf * |a₁ - a₂|) :
    MonotoneOn (fun a ↦
      (stiffnessMatrix (gllRefWeights n) (gllDiffMatrix n) i k -
        stiffnessMatrix (gllRefWeights n) (gllDiffMatrix n) k i) * F a b +
      c * gllRefWeights n i * gllRefWeights n k * (a - b)) (Set.Icc m M) := by
  intro a₁ ha₁ a₂ ha₂ hle
  let Q := stiffnessMatrix (gllRefWeights n) (gllDiffMatrix n); let ω := gllRefWeights n
  have hc_nn : 0 ≤ c :=
    (mul_nonneg (mul_nonneg two_pos.le hLf) (maxOffDiagDiffRatio_nonneg n)).trans hc
  have hwi := gllRefWeights_pos hn i; have hwk := gllRefWeights_pos hn k; by_cases hik : i = k
  · subst hik; simp only [sub_self, zero_mul, zero_add]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hle b)
      (mul_nonneg (mul_nonneg hc_nn hwi.le) hwi.le)
  · have hQ_abs : |Q i k - Q k i| ≤ 2 * ω i * ω k * maxOffDiagDiffRatio n := by
      rw [gllStiffness_sub_transpose_eq hn hik, abs_mul, abs_two, stiffnessMatrix_apply,
        abs_mul, abs_of_pos hwi]
      calc 2 * (ω i * |gllDiffMatrix n i k|)
          = 2 * ω i * ω k * (|gllDiffMatrix n i k| / ω k) := by
              dsimp only [ω]; field_simp [hwk.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_maxOffDiagDiffRatio hn hik)
              (mul_nonneg (mul_nonneg two_pos.le hwi.le) hwk.le)
    have h1 : |Q i k - Q k i| * |F a₂ b - F a₁ b| ≤ c * ω i * ω k * (a₂ - a₁) := calc
      _ ≤ (2 * ω i * ω k * maxOffDiagDiffRatio n) * (Lf * |a₁ - a₂|) :=
          mul_le_mul hQ_abs (by rw [abs_sub_comm]; exact hLip a₁ ha₁ a₂ ha₂) (abs_nonneg _)
            (by positivity [hwi, hwk, maxOffDiagDiffRatio_nonneg n])
      _ = (2 * Lf * maxOffDiagDiffRatio n) * (ω i * ω k * (a₂ - a₁)) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
      _ ≤ c * (ω i * ω k * (a₂ - a₁)) :=
          mul_le_mul_of_nonneg_right hc (by positivity [hwi, hwk, sub_nonneg.mpr hle])
      _ = _ := by ring
    have hneg : -(|Q i k - Q k i| * |F a₂ b - F a₁ b|) ≤ (Q i k - Q k i) * (F a₂ b - F a₁ b) := by
      rw [← abs_mul]; exact neg_abs_le _
    change (Q i k - Q k i) * F a₁ b + c * ω i * ω k * (a₁ - b) ≤
      (Q i k - Q k i) * F a₂ b + c * ω i * ω k * (a₂ - b)
    linarith

/-- Monotonicity of `dgsemTimeSkewFlux` in its first argument on `[m_bd, M_bd]` when
`dn ≥ 2 * L_u * max_{r ≠ m} |D^q_{rm}| / ω_m`. -/
theorem dgsemTimeSkewFlux_monotoneOn {q : ℕ} (hq : 1 ≤ q) {ϑ : ℝ → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) {m_bd M_bd dn : ℝ}
    (hdn : 2 * entropyRatioBound ϑ m_bd M_bd * maxOffDiagDiffRatio q ≤ dn)
    (r m : Fin (q + 1)) {b : ℝ} (hb : b ∈ Set.Icc m_bd M_bd) :
    MonotoneOn (fun a ↦ dgsemTimeSkewFlux q ϑ dn r m a b) (Set.Icc m_bd M_bd) := by
  simpa only [dgsemTimeSkewFlux_def] using monotoneOn_gllSkew_add_visc hq (ecTimeFlux ϑ)
    (entropyRatioBound_nonneg hϑ m_bd M_bd) hdn r m b fun _ ha₁ _ ha₂ ↦
      abs_ecTimeFlux_sub_left_le hϑ ha₁ ha₂ hb

/-- Coercive lower bound on
`|dgsemTimeSkewFlux q ϑ dn r m a₁ b - dgsemTimeSkewFlux q ϑ dn r m a₂ b|` when `0 < Q^q_{rm}`. -/
theorem dgsemTimeSkewFlux_sub_ge_of_stiffness_pos {q : ℕ} (hq : 1 ≤ q) {ϑ : ℝ → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (dn : ℝ) {r m : Fin (q + 1)}
    (hQ : 0 < stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) r m) (a₁ a₂ b : ℝ) :
    dn * gllRefWeights q r * gllRefWeights q m * |a₁ - a₂| ≤
      |dgsemTimeSkewFlux q ϑ dn r m a₁ b - dgsemTimeSkewFlux q ϑ dn r m a₂ b| := by
  let Q := stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q)
  have hdiff_nn : 0 ≤ Q r m - Q m r := by
    by_cases hrm : r = m
    · subst hrm; simp
    · rw [show Q r m - Q m r = 2 * Q r m from gllStiffness_sub_transpose_eq hq hrm]; linarith
  have hmono : ∀ x y : ℝ, y ≤ x →
      dn * gllRefWeights q r * gllRefWeights q m * (x - y) ≤
        dgsemTimeSkewFlux q ϑ dn r m x b - dgsemTimeSkewFlux q ϑ dn r m y b := fun x y hyx ↦ by
    simp only [dgsemTimeSkewFlux_apply]
    linarith [mul_nonneg hdiff_nn (sub_nonneg.mpr (ecTimeFlux_mono_left (uR := b) hϑ hyx))]
  rcases le_total a₁ a₂ with h | h
  · rw [abs_sub_comm a₁ a₂, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm]
    exact (hmono a₂ a₁ h).trans (le_abs_self _)
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact (hmono a₁ a₂ h).trans (le_abs_self _)

/-- Upper Lipschitz bound for `dgsemTimeSkewFlux` in its first slot on `[m_bd, M_bd]`. -/
theorem abs_dgsemTimeSkewFlux_sub_le {q : ℕ} (hq : 1 ≤ q) {ϑ : ℝ → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) {m_bd M_bd dn : ℝ} (hdn : 0 ≤ dn)
    (r m : Fin (q + 1)) {a₁ a₂ b : ℝ} (ha₁ : a₁ ∈ Set.Icc m_bd M_bd)
    (ha₂ : a₂ ∈ Set.Icc m_bd M_bd) (hb : b ∈ Set.Icc m_bd M_bd) :
    |dgsemTimeSkewFlux q ϑ dn r m a₁ b - dgsemTimeSkewFlux q ϑ dn r m a₂ b| ≤
      (2 * |stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) r m| *
          entropyRatioBound ϑ m_bd M_bd +
        dn * gllRefWeights q r * gllRefWeights q m) * |a₁ - a₂| := by
  let Q := stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q); let ω := gllRefWeights q
  simp only [dgsemTimeSkewFlux_apply]
  rw [show ((Q r m - Q m r) * ecTimeFlux ϑ a₁ b + dn * ω r * ω m * (a₁ - b)) -
      ((Q r m - Q m r) * ecTimeFlux ϑ a₂ b + dn * ω r * ω m * (a₂ - b)) =
      (Q r m - Q m r) * (ecTimeFlux ϑ a₁ b - ecTimeFlux ϑ a₂ b) +
        dn * ω r * ω m * (a₁ - a₂) by ring]
  have hQ_abs : |Q r m - Q m r| ≤ 2 * |Q r m| := by
    by_cases hrm : r = m
    · subst hrm; rw [sub_self, abs_zero]; positivity
    · rw [gllStiffness_sub_transpose_eq hq hrm, abs_mul, abs_two]
  have h1 : |(Q r m - Q m r) * (ecTimeFlux ϑ a₁ b - ecTimeFlux ϑ a₂ b)| ≤
      2 * |Q r m| * entropyRatioBound ϑ m_bd M_bd * |a₁ - a₂| := by
    rw [abs_mul]; exact (mul_le_mul hQ_abs (abs_ecTimeFlux_sub_left_le hϑ ha₁ ha₂ hb)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h2 : |dn * ω r * ω m * (a₁ - a₂)| = dn * ω r * ω m * |a₁ - a₂| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hdn
      (gllRefWeights_pos hq r).le) (gllRefWeights_pos hq m).le)]
  exact (abs_add_le _ _).trans (by linarith)

end TemporalSkewFlux

/-! ### 3. Direct `ν = 0` M-Matrix Uniqueness for Space-Time DGSEM -/

section SpaceTimeUniqueness

private lemma sbpBoundaryOp_diag {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    sbpBoundaryOp (n + 1) j j =
      (if j = Fin.last n then 1 else 0) - (if j = 0 then 1 else 0) := by
  rw [sbpBoundaryOp_apply_of_two_le (by omega : 2 ≤ n + 1)]
  simp only [↓reduceIte, show n + 1 - 1 = n from by omega,
    show (j = 0) ↔ j.1 = 0 from Fin.ext_iff,
    show (j = Fin.last n) ↔ j.1 = n from by simp [Fin.ext_iff]]
  split_ifs <;> first | (norm_num; done) | omega

private lemma sbpBoundaryOp_row_mul_ecTimeFlux {q : ℕ} (hq : 1 ≤ q) {ϑ : ℝ → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (u : Fin (q + 1) → ℝ) (r : Fin (q + 1)) :
    ∑ m : Fin (q + 1), sbpBoundaryOp (q + 1) r m * ecTimeFlux ϑ (u r) (u m) =
      (if r = Fin.last q then u (Fin.last q) else 0) - (if r = 0 then u 0 else 0) := by
  rw [Finset.sum_eq_single r
    (fun m _ hmr ↦ by rw [sbpBoundaryOp_apply_of_ne (by omega) hmr.symm, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ r) h), ecTimeFlux_self hϑ, sbpBoundaryOp_diag hq r]
  by_cases h1 : r = Fin.last q
  · subst h1; simp [show Fin.last q ≠ 0 from fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega]
  · by_cases h2 : r = 0
    · subst h2; simp [h1]
    · simp [h1, h2]

private lemma spaceTimeTimeOp_sub_eq_sbp_plus_skew {q : ℕ} (hq : 1 ≤ q) {ϑ : ℝ → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (dn uPrev : ℝ) (u w : Fin (q + 1) → ℝ) (r : Fin (q + 1)) :
    spaceTimeTimeOp q (ecTimeFlux ϑ) dn uPrev u r -
        spaceTimeTimeOp q (ecTimeFlux ϑ) dn uPrev w r =
      (if r = Fin.last q then u (Fin.last q) - w (Fin.last q) else 0) +
        ∑ m : Fin (q + 1), (dgsemTimeSkewFlux q ϑ dn r m (u r) (u m) -
          dgsemTimeSkewFlux q ϑ dn r m (w r) (w m)) := by
  have hsingle : ∀ z : Fin (q + 1) → ℝ,
      spaceTimeTimeOp q (ecTimeFlux ϑ) dn uPrev z r =
        (if r = Fin.last q then z (Fin.last q) else 0) - (if r = 0 then uPrev else 0) +
          ∑ m : Fin (q + 1), dgsemTimeSkewFlux q ϑ dn r m (z r) (z m) := fun z ↦ by
    rw [spaceTimeTimeOp_def,
      show ∑ m, 2 * stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) r m *
          ecTimeFlux ϑ (z r) (z m) =
        (∑ m, (stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) r m -
            stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) m r) *
              ecTimeFlux ϑ (z r) (z m)) +
          ((if r = Fin.last q then z (Fin.last q) else 0) - (if r = 0 then z 0 else 0)) from by
      simp_rw [gllStiffness_two_mul hq, add_mul, Finset.sum_add_distrib,
        sbpBoundaryOp_row_mul_ecTimeFlux hq hϑ], show dn * gllRefWeights q r *
        ∑ m : Fin (q + 1), gllRefWeights q m * (z r - z m) =
      ∑ m, dn * gllRefWeights q r * gllRefWeights q m * (z r - z m) from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    simp_rw [dgsemTimeSkewFlux_apply, Finset.sum_add_distrib]
    by_cases hr0 : r = 0 <;> simp [hr0] <;> ring
  rw [hsingle u, hsingle w, add_sub_add_comm, ← Finset.sum_sub_distrib]; split_ifs <;> linarith

private lemma sign_mul_sub_eq_abs {a b s : ℝ} (hpos : b < a → s = 1) (hneg : a < b → s = -1) :
    s * (a - b) = |a - b| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [hneg hab, neg_one_mul, neg_sub, abs_sub_comm, abs_of_pos (sub_pos.mpr hab)]
  · simp
  · rw [hpos hba, one_mul, abs_of_pos (sub_pos.mpr hba)]

private lemma temporal_mmatrix_coercivity {q : ℕ} (hq : 1 ≤ q) {ϑ : ℝ → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) {m_bd M_bd dn : ℝ} (hmM : m_bd < M_bd)
    (hdn : 2 * entropyRatioBound ϑ m_bd M_bd * maxOffDiagDiffRatio q ≤ dn) :
    ∃ (ψ : Fin (q + 1) → ℝ) (c₀ : ℝ), 0 < c₀ ∧ (∀ r, ψ r ∈ Set.Icc (1 : ℝ) 2) ∧
      ∀ (uPrev : ℝ) (u w : Fin (q + 1) → ℝ),
        (∀ r, u r ∈ Set.Icc m_bd M_bd) → (∀ r, w r ∈ Set.Icc m_bd M_bd) →
        c₀ * ∑ r : Fin (q + 1), |u r - w r| ≤
          ∑ r : Fin (q + 1),
            ψ r * (if w r < u r then (1 : ℝ) else if u r < w r then -1 else 0) *
              (spaceTimeTimeOp q (ecTimeFlux ϑ) dn uPrev u r -
                spaceTimeTimeOp q (ecTimeFlux ϑ) dn uPrev w r) := by
  let Q := stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q)
  let ω := gllRefWeights q; let Lu := entropyRatioBound ϑ m_bd M_bd
  have hLu_ge1 := one_le_entropyRatioBound hϑ hmM
  have hdn_pos : 0 < dn := lt_of_lt_of_le (by positivity [maxOffDiagDiffRatio_pos hq]) hdn
  let ωMin : ℝ := Finset.univ.inf' Finset.univ_nonempty ω
  have hωMin_pos : 0 < ωMin := (Finset.lt_inf'_iff _).mpr fun r _ ↦ gllRefWeights_pos hq r
  let cEdge : ℝ := dn * ωMin ^ 2; have hcEdge_pos : 0 < cEdge := by positivity
  let MF : ℝ := 1 + 2 * (∑ a : Fin (q + 1), ∑ b : Fin (q + 1), |Q a b|) * Lu + 4 * dn
  have hMF_pos : 0 < MF := by
    have hQ_nn : 0 ≤ ∑ a, ∑ b, |Q a b| := by positivity
    linarith [mul_nonneg (mul_nonneg two_pos.le hQ_nn) (zero_le_one.trans hLu_ge1)]
  let ε₁ : ℝ := min (1 / 4 : ℝ) (1 / (4 * MF))
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (one_div_pos.mpr (by linarith))
  let δ : ℝ := min (ε₁ / 2) ((ε₁ * cEdge) / (2 * MF))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hε₁_pos) (div_pos (mul_pos hε₁_pos hcEdge_pos) (by linarith))
  let pen : Fin (q + 1) := ⟨q - 1, by omega⟩
  have hpen_ne : pen ≠ Fin.last q := by simp [pen, Fin.ext_iff]; omega
  let ψ : Fin (q + 1) → ℝ := fun r ↦
    if r = Fin.last q then 1 else if r = pen then 1 + ε₁ else 1 + ε₁ + δ
  let c₀ : ℝ := min (1 / 2 : ℝ) (min ((1 / 2 : ℝ) * ε₁ * cEdge) (δ * cEdge))
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num)
    (lt_min (mul_pos (mul_pos (by norm_num) hε₁_pos) hcEdge_pos) (mul_pos hδ_pos hcEdge_pos))
  have hc₀_1 : c₀ ≤ 1 / 2 := min_le_left _ _
  have hc₀_2 : c₀ ≤ (1 / 2 : ℝ) * ε₁ * cEdge := (min_le_right _ _).trans (min_le_left _ _)
  have hc₀_3 : c₀ ≤ δ * cEdge := (min_le_right _ _).trans (min_le_right _ _)
  have hεMF : (ε₁ + δ) * MF ≤ 1 / 2 := by
    have h1 := (le_div_iff₀ (by linarith : 0 < 4 * MF)).mp
      (min_le_right (1 / 4 : ℝ) (1 / (4 * MF)))
    nlinarith [min_le_left (ε₁ / 2) ((ε₁ * cEdge) / (2 * MF))]
  have hδMF : δ * MF ≤ (1 / 2 : ℝ) * ε₁ * cEdge := by
    have h1 := (le_div_iff₀ (by linarith : 0 < 2 * MF)).mp
      (min_le_right (ε₁ / 2) ((ε₁ * cEdge) / (2 * MF))); linarith
  refine ⟨ψ, c₀, hc₀_pos, fun r ↦ ?_, fun uPrev u w hu hw ↦ ?_⟩
  · have hε := min_le_left (1 / 4 : ℝ) (1 / (4 * MF))
    have hδ := min_le_left (ε₁ / 2) ((ε₁ * cEdge) / (2 * MF))
    dsimp only [ψ]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  · let s : Fin (q + 1) → ℝ := fun r ↦
      if w r < u r then (1 : ℝ) else if u r < w r then -1 else 0
    have hs_abs : ∀ r, |s r| ≤ 1 := fun r ↦ by dsimp only [s]; split_ifs <;> norm_num
    have hs_pos : ∀ r, w r < u r → s r = 1 := fun r h ↦ by dsimp only [s]; simp [h]
    have hs_neg : ∀ r, u r < w r → s r = -1 := fun r h ↦ by
      dsimp only [s]; simp [not_lt.mpr h.le, h]
    have hrewrite : ∑ r, ψ r * s r * (spaceTimeTimeOp q (ecTimeFlux ϑ) dn uPrev u r -
          spaceTimeTimeOp q (ecTimeFlux ϑ) dn uPrev w r) =
        |u (Fin.last q) - w (Fin.last q)| + ∑ r, ∑ m, ψ r * s r *
          (dgsemTimeSkewFlux q ϑ dn r m (u r) (u m) -
            dgsemTimeSkewFlux q ϑ dn r m (w r) (w m)) := by
      simp_rw [spaceTimeTimeOp_sub_eq_sbp_plus_skew hq hϑ, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]; congr 1
      rw [Finset.sum_eq_single (Fin.last q) (fun _ _ hr ↦ by simp [hr])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, ψ, sign_mul_sub_eq_abs (hs_pos (Fin.last q)) (hs_neg (Fin.last q)),
        one_mul]
    have hct := sum_weighted_sign_mul_skew_ge (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ rfl) (dgsemTimeSkewFlux q ϑ dn) (dgsemTimeSkewFlux_skew q ϑ dn)
      (fun r m _ hb ↦ dgsemTimeSkewFlux_monotoneOn hq hϑ hdn r m hb)
      u w hu hw ψ (fun r ↦ by dsimp only [ψ]; split_ifs <;> linarith) s hs_abs hs_pos hs_neg
    simp only [one_mul] at hct
    let Δ : Fin (q + 1) → Fin (q + 1) → ℝ := fun r m ↦
      |dgsemTimeSkewFlux q ϑ dn r m (u r) (u m) - dgsemTimeSkewFlux q ϑ dn r m (w r) (u m)| +
        |dgsemTimeSkewFlux q ϑ dn r m (u r) (w m) - dgsemTimeSkewFlux q ϑ dn r m (w r) (w m)|
    have hΔ_nn : ∀ r m, 0 ≤ Δ r m := fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hΔ_row : ∀ r : Fin (q + 1), (1 / 2 : ℝ) * ∑ m, Δ r m ≤ MF * |u r - w r| := fun r ↦ by
      have hterm : ∀ m, (1 / 2 : ℝ) * Δ r m ≤ (2 * |Q r m| * Lu + dn * ω r * ω m) *
          |u r - w r| := fun m ↦ by
        dsimp only [Δ, Q, Lu, ω]
        linarith [abs_dgsemTimeSkewFlux_sub_le hq hϑ hdn_pos.le r m (hu r) (hw r) (hu m),
          abs_dgsemTimeSkewFlux_sub_le hq hϑ hdn_pos.le r m (hu r) (hw r) (hw m)]
      have hrow_Q : ∑ m, |Q r m| ≤ ∑ a, ∑ b, |Q a b| := Finset.single_le_sum
        (f := fun a ↦ ∑ b : Fin (q + 1), |Q a b|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
      have hrow_w : ∑ m, dn * ω r * ω m ≤ 4 * dn := by
        simp_rw [mul_assoc, ← Finset.mul_sum]; rw [sum_gllRefWeights hq]
        nlinarith [gllRefWeights_le_two hq r]
      have hMF_ge : 2 * (∑ m, |Q r m|) * Lu + ∑ m, dn * ω r * ω m ≤ MF := by
        dsimp only [MF]; nlinarith [zero_le_one.trans hLu_ge1]
      rw [Finset.mul_sum]; refine ((Finset.sum_le_sum fun m _ ↦ hterm m).trans_eq ?_).trans
        (mul_le_mul_of_nonneg_right hMF_ge (abs_nonneg _))
      rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    have hΔ_edge : ∀ r m, 0 < Q r m → cEdge * |u r - w r| ≤ (1 / 2 : ℝ) * Δ r m := fun r m hQ ↦ by
      have hsq : ωMin ^ 2 ≤ ω r * ω m := by
        rw [sq]; exact mul_le_mul (Finset.inf'_le _ (Finset.mem_univ r))
          (Finset.inf'_le _ (Finset.mem_univ m)) hωMin_pos.le (gllRefWeights_pos hq r).le
      have hle : cEdge * |u r - w r| ≤ dn * ω r * ω m * |u r - w r| :=
        mul_le_mul_of_nonneg_right (by dsimp only [cEdge]; nlinarith) (abs_nonneg _)
      dsimp only [Δ, ω]
      linarith [dgsemTimeSkewFlux_sub_ge_of_stiffness_pos hq hϑ dn hQ (u r) (w r) (u m),
        dgsemTimeSkewFlux_sub_ge_of_stiffness_pos hq hϑ dn hQ (u r) (w r) (w m)]
    have hrow_ge : ∀ r : Fin (q + 1), c₀ * |u r - w r| ≤
        (if r = Fin.last q then |u r - w r| else 0) + (1 / 2 : ℝ) * ∑ m, (ψ r - ψ m) * Δ r m :=
      fun r ↦ by
      by_cases hrl : r = Fin.last q
      · subst hrl; simp only [↓reduceIte]
        have hsum2 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ mul_le_mul_of_nonneg_right
          (show -(ε₁ + δ) ≤ ψ (Fin.last q) - ψ m by dsimp only [ψ]; split_ifs <;> linarith)
          (hΔ_nn (Fin.last q) m)
        rw [← Finset.mul_sum] at hsum2
        nlinarith [mul_le_mul_of_nonpos_left (hΔ_row (Fin.last q)) (by linarith : -(ε₁ + δ) ≤ 0),
          mul_le_mul_of_nonneg_right hc₀_1 (abs_nonneg (u (Fin.last q) - w (Fin.last q))),
          abs_nonneg (u (Fin.last q) - w (Fin.last q))]
      · by_cases hrp : r = pen
        · subst hrp; simp only [hpen_ne, ↓reduceIte, zero_add]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last q)), mul_add]
          have hlast : ε₁ * cEdge * |u pen - w pen| ≤
              (1 / 2 : ℝ) * ((ψ pen - ψ (Fin.last q)) * Δ pen (Fin.last q)) := by
            rw [show ψ pen - ψ (Fin.last q) = ε₁ by dsimp only [ψ]; simp [hpen_ne]]
            linarith [mul_le_mul_of_nonneg_left
              (hΔ_edge pen (Fin.last q) (gll_reachability_stiffness_pos hq).1) hε₁_pos.le]
          have hrest : -(δ * (MF * |u pen - w pen|)) ≤
              (1 / 2 : ℝ) * ∑ m ∈ Finset.univ.erase (Fin.last q), (ψ pen - ψ m) * Δ pen m := by
            have h2 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ.erase (Fin.last q)) ↦
              mul_le_mul_of_nonneg_right
                (show -δ ≤ ψ pen - ψ m by dsimp only [ψ]; split_ifs <;> linarith) (hΔ_nn pen m)
            rw [← Finset.mul_sum] at h2
            nlinarith [hΔ_row pen, Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.erase_subset (Fin.last q) Finset.univ) fun m _ _ ↦ hΔ_nn pen m]
          nlinarith [mul_le_mul_of_nonneg_right hc₀_2 (abs_nonneg (u pen - w pen)),
            abs_nonneg (u pen - w pen)]
        · have hr_lt : r.1 < q - 1 := by
            have := Fin.val_ne_of_ne hrl; have := Fin.val_ne_of_ne hrp; simp [pen] at *; omega
          simp only [hrl, ↓reduceIte, zero_add]
          obtain ⟨t, hQ_t, hψ_t⟩ : ∃ t : Fin (q + 1), 0 < Q r t ∧ δ ≤ ψ r - ψ t := by
            rcases (gll_reachability_stiffness_pos hq).2 r hr_lt with h | h
            · exact ⟨Fin.last q, h, by dsimp [ψ]; simp only [hrl, hrp, ↓reduceIte]; linarith⟩
            · exact ⟨pen, h, by dsimp [ψ]; simp only [hrl, hrp, hpen_ne, ↓reduceIte]; linarith⟩
          have h0 : ∀ m, 0 ≤ (ψ r - ψ m) * Δ r m := fun m ↦ mul_nonneg
            (by dsimp only [ψ]; simp only [hrl, hrp, ↓reduceIte]; split_ifs <;> linarith)
            (hΔ_nn r m)
          have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
          linarith [mul_le_mul_of_nonneg_right hc₀_3 (abs_nonneg (u r - w r)),
            mul_le_mul_of_nonneg_left (hΔ_edge r t hQ_t) hδ_pos.le,
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hψ_t (hΔ_nn r t)) hhalf,
            mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun m _ ↦ h0 m) (Finset.mem_univ t))
              hhalf]
    have hsum_rows : c₀ * ∑ r, |u r - w r| ≤ |u (Fin.last q) - w (Fin.last q)| +
        (1 / 2 : ℝ) * ∑ r, ∑ m, (ψ r - ψ m) * Δ r m := by
      rw [Finset.mul_sum, show |u (Fin.last q) - w (Fin.last q)| =
          ∑ r : Fin (q + 1), if r = Fin.last q then |u r - w r| else 0 by simp,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun r _ ↦ hrow_ge r
    linarith [hrewrite, hct, hsum_rows]

private lemma dgsemSkewFluxX_monotoneOn {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {ϑ : ℝ → ℝ} {m_bd M_bd Lf : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m_bd M_bd Lf) {d : K → ℝ} {κ : K}
    (hd : 4 * Lf * entropyRatioBound ϑ m_bd M_bd * maxOffDiagDiffRatio p ≤ d κ)
    (i k j : Fin (p + 1)) {b : ℝ} (hb : b ∈ Set.Icc m_bd M_bd) :
    MonotoneOn (fun a ↦ dgsemSkewFluxX mesh (ecFlux ϑ f) d κ i k j a b) (Set.Icc m_bd M_bd) := by
  have hLf := (isFluxLipschitzOn_iff f m_bd M_bd Lf).mp hf |>.1
  rw [show (fun a ↦ dgsemSkewFluxX mesh (ecFlux ϑ f) d κ i k j a b) = fun a ↦
      (stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k -
        stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) k i) *
        ecFlux ϑ f a b (mesh.nXi κ i k j) +
      ((1 / 2 : ℝ) * d κ * ‖mesh.nXi κ i k j‖) * gllRefWeights p i * gllRefWeights p k *
        (a - b) from by ext a; simp only [dgsemSkewFluxX_apply]; ring]
  exact monotoneOn_gllSkew_add_visc mesh.hp (fun a b' ↦ ecFlux ϑ f a b' (mesh.nXi κ i k j))
    (mul_nonneg (mul_nonneg hLf (entropyRatioBound_nonneg hϑ m_bd M_bd)) (norm_nonneg _))
    (by nlinarith [norm_nonneg (mesh.nXi κ i k j)]) i k b fun _ ha₁ _ ha₂ ↦
      abs_ecFlux_sub_left_le hϑ hf ha₁ ha₂ hb _

private lemma dgsemSkewFluxY_monotoneOn {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {ϑ : ℝ → ℝ} {m_bd M_bd Lf : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m_bd M_bd Lf) {d : K → ℝ} {κ : K}
    (hd : 4 * Lf * entropyRatioBound ϑ m_bd M_bd * maxOffDiagDiffRatio p ≤ d κ)
    (i j k : Fin (p + 1)) {b : ℝ} (hb : b ∈ Set.Icc m_bd M_bd) :
    MonotoneOn (fun a ↦ dgsemSkewFluxY mesh (ecFlux ϑ f) d κ i j k a b) (Set.Icc m_bd M_bd) := by
  have hLf := (isFluxLipschitzOn_iff f m_bd M_bd Lf).mp hf |>.1
  rw [show (fun a ↦ dgsemSkewFluxY mesh (ecFlux ϑ f) d κ i j k a b) = fun a ↦
      (stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) j k -
        stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) k j) *
        ecFlux ϑ f a b (mesh.nEta κ i j k) +
      ((1 / 2 : ℝ) * d κ * ‖mesh.nEta κ i j k‖) * gllRefWeights p j * gllRefWeights p k *
        (a - b) from by ext a; simp only [dgsemSkewFluxY_apply]; ring]
  exact monotoneOn_gllSkew_add_visc mesh.hp (fun a b' ↦ ecFlux ϑ f a b' (mesh.nEta κ i j k))
    (mul_nonneg (mul_nonneg hLf (entropyRatioBound_nonneg hϑ m_bd M_bd)) (norm_nonneg _))
    (by nlinarith [norm_nonneg (mesh.nEta κ i j k)]) j k b fun _ ha₁ _ ha₂ ↦
      abs_ecFlux_sub_left_le hϑ hf ha₁ ha₂ hb _

private lemma spatial_cell_sign_residual_ge {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ : ℝ → ℝ} {m_bd M_bd Lf : ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    (hf : IsFluxLipschitzOn f m_bd M_bd Lf) (d : K → ℝ)
    (u w : K → Fin (p + 1) → Fin (p + 1) → ℝ) (κ : K)
    (hu : ∀ i j, u κ i j ∈ Set.Icc m_bd M_bd) (hw : ∀ i j, w κ i j ∈ Set.Icc m_bd M_bd)
    (hd : 4 * Lf * entropyRatioBound ϑ m_bd M_bd * maxOffDiagDiffRatio p ≤ d κ)
    (s : Fin (p + 1) → Fin (p + 1) → ℝ) (hs_abs : ∀ i j, |s i j| ≤ 1)
    (hs_pos : ∀ i j, w κ i j < u κ i j → s i j = 1)
    (hs_neg : ∀ i j, u κ i j < w κ i j → s i j = -1) :
    ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
        s (edgeNode p e k).1 (edgeNode p e k).2 *
        (hIf (u κ (edgeNode p e k).1 (edgeNode p e k).2) (outerTrace mesh u κ e k)
            (mesh.faceNormal κ e k) -
          hIf (w κ (edgeNode p e k).1 (edgeNode p e k).2) (outerTrace mesh w κ e k)
            (mesh.faceNormal κ e k)) ≤
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), s i j *
        ((dgsemResidual mesh f (ecFlux ϑ f) hIf u κ i j + dgsemGraphViscosity mesh d u κ i j) -
          (dgsemResidual mesh f (ecFlux ϑ f) hIf w κ i j +
            dgsemGraphViscosity mesh d w κ i j)) := by
  let faceTerm (i j : Fin (p + 1)) (e : EdgeSide) (k : Fin (p + 1)) : ℝ :=
    gllRefWeights p k * mesh.faceJac κ e k *
      (hIf (u κ i j) (outerTrace mesh u κ e k) (mesh.faceNormal κ e k) -
        hIf (w κ i j) (outerTrace mesh w κ e k) (mesh.faceNormal κ e k))
  have hsplit : ∀ i j : Fin (p + 1),
      (dgsemResidual mesh f (ecFlux ϑ f) hIf u κ i j + dgsemGraphViscosity mesh d u κ i j) -
        (dgsemResidual mesh f (ecFlux ϑ f) hIf w κ i j + dgsemGraphViscosity mesh d w κ i j) =
      gllRefWeights p j * ∑ k,
          (dgsemSkewFluxX mesh (ecFlux ϑ f) d κ i k j (u κ i j) (u κ k j) -
            dgsemSkewFluxX mesh (ecFlux ϑ f) d κ i k j (w κ i j) (w κ k j)) +
        gllRefWeights p i * ∑ k,
          (dgsemSkewFluxY mesh (ecFlux ϑ f) d κ i j k (u κ i j) (u κ i k) -
            dgsemSkewFluxY mesh (ecFlux ϑ f) d κ i j k (w κ i j) (w κ i k)) +
        ∑ e, ∑ k, if (i, j) = edgeNode p e k then faceTerm i j e k else 0 := fun i j ↦ by
    rw [dgsemResidual_add_graphViscosity_eq_skew mesh f (ecFlux ϑ f) hIf d u κ i j
        (fun _ _ _ ↦ ecFlux_self hϑ f _ _),
      dgsemResidual_add_graphViscosity_eq_skew mesh f (ecFlux ϑ f) hIf d w κ i j
        (fun _ _ _ ↦ ecFlux_self hϑ f _ _), show ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℝ,
        (a₁ + b₁ + c₁) - (a₂ + b₂ + c₂) = (a₁ - a₂) + (b₁ - b₂) + (c₁ - c₂) from
          fun _ _ _ _ _ _ ↦ by ring]
    simp_rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only [faceTerm]; split_ifs <;> ring
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  have hX_nn : 0 ≤ ∑ i, ∑ j, s i j * (gllRefWeights p j * ∑ k,
      (dgsemSkewFluxX mesh (ecFlux ϑ f) d κ i k j (u κ i j) (u κ k j) -
        dgsemSkewFluxX mesh (ecFlux ϑ f) d κ i k j (w κ i j) (w κ k j))) := by
    rw [Finset.sum_comm]; refine Finset.sum_nonneg fun j _ ↦ (mul_nonneg
      (gllRefWeights_pos mesh.hp j).le (sum_sign_mul_skew_nonneg (fun _ _ ↦ (1 : ℝ))
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ rfl) _
      (fun i k a b ↦ by rw [dgsemSkewFluxX_skew mesh d κ i k j a b (ecFlux_symm ϑ f _ _ _),
        neg_neg]) (fun i k _ hb ↦ dgsemSkewFluxX_monotoneOn mesh hϑ hf hd i k j hb)
      (fun i ↦ u κ i j) (fun i ↦ w κ i j) (fun i ↦ hu i j) (fun i ↦ hw i j) (fun i ↦ s i j)
      (fun i ↦ hs_abs i j) (fun i ↦ hs_pos i j) (fun i ↦ hs_neg i j))).trans_eq <| by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hY_nn : 0 ≤ ∑ i, ∑ j, s i j * (gllRefWeights p i * ∑ k,
      (dgsemSkewFluxY mesh (ecFlux ϑ f) d κ i j k (u κ i j) (u κ i k) -
        dgsemSkewFluxY mesh (ecFlux ϑ f) d κ i j k (w κ i j) (w κ i k))) :=
    Finset.sum_nonneg fun i _ ↦ (mul_nonneg (gllRefWeights_pos mesh.hp i).le
      (sum_sign_mul_skew_nonneg (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ rfl) _
      (fun j k a b ↦ by rw [dgsemSkewFluxY_skew mesh d κ i j k a b (ecFlux_symm ϑ f _ _ _),
        neg_neg]) (fun j k _ hb ↦ dgsemSkewFluxY_monotoneOn mesh hϑ hf hd i j k hb)
      (fun j ↦ u κ i j) (fun j ↦ w κ i j) (fun j ↦ hu i j) (fun j ↦ hw i j) (fun j ↦ s i j)
      (fun j ↦ hs_abs i j) (fun j ↦ hs_pos i j) (fun j ↦ hs_neg i j))).trans_eq <| by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hSurf_eq : ∑ i, ∑ j, s i j * ∑ e : EdgeSide, ∑ k : Fin (p + 1),
      (if (i, j) = edgeNode p e k then faceTerm i j e k else 0) =
      ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
        s (edgeNode p e k).1 (edgeNode p e k).2 *
        (hIf (u κ (edgeNode p e k).1 (edgeNode p e k).2) (outerTrace mesh u κ e k)
            (mesh.faceNormal κ e k) -
          hIf (w κ (edgeNode p e k).1 (edgeNode p e k).2) (outerTrace mesh w κ e k)
            (mesh.faceNormal κ e k)) := by
    rw [← sum_ij_edgeSide_ite_eq p]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    split_ifs with h
    · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; dsimp only [faceTerm]; ring
    · rw [mul_zero]
  linarith

private lemma opp_interface_sign_bound {a₁ a₂ b₁ b₂ φ₁ φ₂ s₁ s₂ L₁ L₂ : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m_bd M_bd : ℝ}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hMono : IsMonotoneInterfaceFlux f m_bd M_bd L₁ L₂ hIf)
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (ha₁ : a₁ ∈ Set.Icc m_bd M_bd) (ha₂ : a₂ ∈ Set.Icc m_bd M_bd)
    (hb₁ : b₁ ∈ Set.Icc m_bd M_bd) (hb₂ : b₂ ∈ Set.Icc m_bd M_bd) (hφ₁ : 0 ≤ φ₁) (hφ₂ : 0 ≤ φ₂)
    (hs₁_abs : |s₁| ≤ 1) (hs₁_pos : a₂ < a₁ → s₁ = 1) (hs₁_neg : a₁ < a₂ → s₁ = -1)
    (hs₂_abs : |s₂| ≤ 1) (hs₂_pos : b₂ < b₁ → s₂ = 1) (hs₂_neg : b₁ < b₂ → s₂ = -1) :
    -|φ₁ - φ₂| * (L₁ * |a₁ - a₂| + L₂ * |b₁ - b₂|) ≤
      φ₁ * s₁ * (hIf a₁ b₁ n - hIf a₂ b₂ n) - φ₂ * s₂ * (hIf a₁ b₁ n - hIf a₂ b₂ n) := by
  have hS := hMono.toScalar hn; let F := hIf a₁ b₁ n - hIf a₂ b₂ n
  let F₁ := hIf a₁ b₁ n - hIf a₂ b₁ n; let F₂ := hIf a₂ b₁ n - hIf a₂ b₂ n
  let F₃ := hIf a₁ b₁ n - hIf a₁ b₂ n; let F₄ := hIf a₁ b₂ n - hIf a₂ b₂ n
  have hF₁₂ : F = F₁ + F₂ := by dsimp only [F, F₁, F₂]; ring
  have hF₃₄ : F = F₃ + F₄ := by dsimp only [F, F₃, F₄]; ring
  have hA : ∀ v ∈ Set.Icc m_bd M_bd, s₁ * (hIf a₁ v n - hIf a₂ v n) =
      |hIf a₁ v n - hIf a₂ v n| := fun v hv ↦ by
    rcases lt_trichotomy a₁ a₂ with h | rfl | h
    · rw [hs₁_neg h, neg_one_mul, neg_sub, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (hS.mono_left ha₁ ha₂ hv h.le))]
    · simp
    · rw [hs₁_pos h, one_mul, abs_of_nonneg (sub_nonneg.mpr (hS.mono_left ha₂ ha₁ hv h.le))]
  have hB : ∀ u ∈ Set.Icc m_bd M_bd, -s₂ * (hIf u b₁ n - hIf u b₂ n) =
      |hIf u b₁ n - hIf u b₂ n| := fun u hu ↦ by
    rcases lt_trichotomy b₁ b₂ with h | rfl | h
    · rw [hs₂_neg h, neg_neg, one_mul,
        abs_of_nonneg (sub_nonneg.mpr (hS.anti_right hu hb₁ hb₂ h.le))]
    · simp
    · rw [hs₂_pos h, neg_mul, one_mul, neg_sub, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (hS.anti_right hu hb₂ hb₁ h.le))]
  have neg_abs {s z : ℝ} (hs : |s| ≤ 1) : -|z| ≤ s * z := by
    have h1 : -(s * z) ≤ |s * z| := neg_le_abs _; rw [abs_mul] at h1
    linarith [(mul_le_mul_of_nonneg_right hs (abs_nonneg z)).trans_eq (one_mul _)]
  have hs₁_ge : (|F₁| + |F₄|) - (|F₂| + |F₃|) ≤ 2 * (s₁ * F) := by
    linarith [neg_abs (z := F₂) hs₁_abs, neg_abs (z := F₃) hs₁_abs,
      show s₁ * F = |F₁| + s₁ * F₂ by rw [hF₁₂, mul_add, hA b₁ hb₁],
      show s₁ * F = s₁ * F₃ + |F₄| by rw [hF₃₄, mul_add, hA b₂ hb₂]]
  have hs₂_ge : (|F₂| + |F₃|) - (|F₁| + |F₄|) ≤ 2 * (-s₂ * F) := by
    linarith [neg_abs (z := F₁) (by rwa [abs_neg]), neg_abs (z := F₄) (by rwa [abs_neg]),
      show -s₂ * F = -s₂ * F₁ + |F₂| by rw [hF₁₂, mul_add, hB a₂ ha₂],
      show -s₂ * F = |F₃| + -s₂ * F₄ by rw [hF₃₄, mul_add, hB a₁ ha₁]]
  have hcomb : (φ₁ - φ₂) * ((|F₁| + |F₄|) - (|F₂| + |F₃|)) ≤ 2 * (φ₁ * s₁ * F - φ₂ * s₂ * F) := by
    linarith [mul_le_mul_of_nonneg_left hs₁_ge hφ₁, mul_le_mul_of_nonneg_left hs₂_ge hφ₂]
  have hsum_abs : |(|F₁| + |F₄|) - (|F₂| + |F₃|)| ≤ 2 * (L₁ * |a₁ - a₂| + L₂ * |b₁ - b₂|) := by
    rw [abs_le]; constructor <;> linarith [hS.lip_left ha₁ ha₂ hb₁, hS.lip_left ha₁ ha₂ hb₂,
      hS.lip_right ha₂ hb₁ hb₂, hS.lip_right ha₁ hb₁ hb₂, abs_nonneg F₁, abs_nonneg F₂,
      abs_nonneg F₃, abs_nonneg F₄]
  have hmul := mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg (φ₁ - φ₂))
  have hneg : -(|φ₁ - φ₂| * |(|F₁| + |F₄|) - (|F₂| + |F₃|)|) ≤
      (φ₁ - φ₂) * ((|F₁| + |F₄|) - (|F₂| + |F₃|)) := by rw [← abs_mul]; exact neg_abs_le _
  dsimp only [F] at hcomb; linarith

private lemma summable_edge_bound {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p) {γ : ℝ}
    (hγ : 0 < γ) {C : ℝ} (hC : 0 ≤ C) (g : K → EdgeSide → Fin (p + 1) → ℝ)
    (hg : ∀ κ e k, |g κ e k| ≤
      C * cellExpWeight mesh γ κ * gllRefWeights p k * mesh.faceJac κ e k) :
    Summable (fun κ : K ↦ ∑ e : EdgeSide, ∑ k : Fin (p + 1), |g κ e k|) := by
  have hconst : 0 ≤ C * (mesh.h / mesh.β) / (mesh.β * mesh.h ^ 2) := by
    positivity [mesh.h_pos, mesh.β_pos]
  refine Summable.of_nonneg_of_le
    (fun κ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (fun κ ↦ ?_) ((summable_dgsemCellMeasure_mul_cellExpWeight mesh hγ).mul_left
      (C * (mesh.h / mesh.β) / (mesh.β * mesh.h ^ 2)))
  have hface_sum : ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k ≤
      mesh.h / mesh.β := by
    have he : ∀ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k ≤
        mesh.h / (4 * mesh.β) := fun e ↦ (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (mesh.faceJac_upper κ e k) (gllRefWeights_pos mesh.hp k).le).trans_eq <| by
      rw [← Finset.sum_mul, sum_gllRefWeights mesh.hp]; ring
    have h4 : (∑ _ : EdgeSide, (mesh.h / (4 * mesh.β))) = mesh.h / mesh.β := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr edgeSideEquivFin,
        Fintype.card_fin, nsmul_eq_mul]; field_simp [mesh.β_pos.ne']; ring
    exact (Finset.sum_le_sum fun e _ ↦ he e).trans_eq h4
  have hφ_nn := (cellExpWeight_pos mesh hγ κ).le
  have hκ_pos : 0 < mesh.β * mesh.h ^ 2 := mul_pos mesh.β_pos (sq_pos_of_pos mesh.h_pos)
  calc ∑ e, ∑ k, |g κ e k|
      ≤ C * cellExpWeight mesh γ κ * ∑ e, ∑ k, gllRefWeights p k * mesh.faceJac κ e k := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ ↦
          Finset.sum_le_sum fun _ _ ↦ (hg _ _ _).trans_eq (by ring)
    _ ≤ C * (mesh.h / mesh.β) * cellExpWeight mesh γ κ := by
        linarith [mul_le_mul_of_nonneg_left hface_sum (mul_nonneg hC hφ_nn)]
    _ = (C * (mesh.h / mesh.β) / (mesh.β * mesh.h ^ 2)) *
          ((mesh.β * mesh.h ^ 2) * cellExpWeight mesh γ κ) := by field_simp [hκ_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (dgsemCellMeasure_ge mesh κ) hφ_nn) hconst

private lemma summable_edge_opp_bound {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p) {γ C : ℝ}
    (hγ : 0 < γ) (hC : 0 ≤ C) (g : K → EdgeSide → Fin (p + 1) → ℝ) (hg : ∀ κ e k, |g κ e k| ≤
      C * cellExpWeight mesh γ κ * gllRefWeights p k * mesh.faceJac κ e k) :
    Summable (fun κ : K ↦ ∑ e : EdgeSide, ∑ k : Fin (p + 1),
      |g (mesh.opp (κ, e, k)).1 (mesh.opp (κ, e, k)).2.1 (mesh.opp (κ, e, k)).2.2|) := by
  have hrexp : 0 ≤ Real.exp (3 * γ * mesh.h) - Real.exp (-γ * mesh.h) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [mesh.h_pos]))
  refine summable_edge_bound mesh hγ
    (mul_nonneg hC (add_nonneg zero_le_one hrexp)) _ fun κ e k ↦ ?_
  have hopp := hg (mesh.opp (κ, e, k)).1 (mesh.opp (κ, e, k)).2.1 (mesh.opp (κ, e, k)).2.2
  rw [mesh.opp_weight, mesh.opp_faceJac] at hopp
  have hφ : cellExpWeight mesh γ (mesh.opp (κ, e, k)).1 ≤
      (1 + (Real.exp (3 * γ * mesh.h) - Real.exp (-γ * mesh.h))) * cellExpWeight mesh γ κ := by
    linarith [(le_abs_self _).trans ((abs_sub_comm _ _).trans_le
      (abs_cellExpWeight_sub_opp_le mesh hγ κ e k))]
  exact hopp.trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hφ hC) (gllRefWeights_pos mesh.hp k).le)
    (mesh.faceJac_pos κ e k).le).trans_eq (by ring)

private lemma spatial_slice_weighted_bound {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    {ϑ : ℝ → ℝ} {m_bd M_bd Lf L₁ L₂ γ : ℝ} (hmM : m_bd < M_bd) (hγ : 0 < γ)
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m_bd M_bd Lf)
    (hMono : IsMonotoneInterfaceFlux f m_bd M_bd L₁ L₂ hIf) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m_bd M_bd * maxOffDiagDiffRatio p ≤ d κ)
    (u w : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (hu : ∀ κ i j, u κ i j ∈ Set.Icc m_bd M_bd) (hw : ∀ κ i j, w κ i j ∈ Set.Icc m_bd M_bd)
    (s : K → Fin (p + 1) → Fin (p + 1) → ℝ) (hs_abs : ∀ κ i j, |s κ i j| ≤ 1)
    (hs_pos : ∀ κ i j, w κ i j < u κ i j → s κ i j = 1)
    (hs_neg : ∀ κ i j, u κ i j < w κ i j → s κ i j = -1)
    (hφs_sum : Summable fun κ : K ↦ ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      cellExpWeight mesh γ κ * s κ i j *
        ((dgsemResidual mesh f (ecFlux ϑ f) hIf u κ i j + dgsemGraphViscosity mesh d u κ i j) -
          (dgsemResidual mesh f (ecFlux ϑ f) hIf w κ i j + dgsemGraphViscosity mesh d w κ i j)))
    (hD_sum : Summable fun κ : K ↦ ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      cellExpWeight mesh γ κ * |u κ i j - w κ i j|) :
    -((1 / 2 : ℝ) * (L₁ + L₂) * (Real.exp (3 * γ * mesh.h) - Real.exp (-γ * mesh.h)) *
        (mesh.h / mesh.β) * ∑' κ : K, ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          cellExpWeight mesh γ κ * |u κ i j - w κ i j|) ≤
      ∑' κ : K, ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        cellExpWeight mesh γ κ * s κ i j *
          ((dgsemResidual mesh f (ecFlux ϑ f) hIf u κ i j + dgsemGraphViscosity mesh d u κ i j) -
            (dgsemResidual mesh f (ecFlux ϑ f) hIf w κ i j +
              dgsemGraphViscosity mesh d w κ i j)) := by
  obtain ⟨hL₁, hL₂, _, hIf_opp, _⟩ :=
    (isMonotoneInterfaceFlux_iff f m_bd M_bd L₁ L₂ hIf).mp hMono
  let φ : K → ℝ := cellExpWeight mesh γ; let en := edgeNode p
  let rexp : ℝ := Real.exp (3 * γ * mesh.h) - Real.exp (-γ * mesh.h)
  have hφ_pos : ∀ κ, 0 < φ κ := fun κ ↦ cellExpWeight_pos mesh hγ κ
  have hrexp : 0 ≤ rexp := sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [mesh.h_pos]))
  have hbd : ∀ κ i j, |u κ i j - w κ i j| ≤ M_bd - m_bd := fun κ i j ↦ abs_le.mpr
    ⟨by linarith [(hu κ i j).1, (hw κ i j).2], by linarith [(hu κ i j).2, (hw κ i j).1]⟩
  have hOT : ∀ z, (∀ κ i j, z κ i j ∈ Set.Icc m_bd M_bd) → ∀ κ e k,
      outerTrace mesh z κ e k ∈ Set.Icc m_bd M_bd := fun _ hz _ _ _ ↦ by
    rw [outerTrace_def]; exact hz _ _ _
  let edgeG : K → EdgeSide → Fin (p + 1) → ℝ := fun κ e k ↦
    φ κ * gllRefWeights p k * mesh.faceJac κ e k * s κ (en e k).1 (en e k).2 *
      (hIf (u κ (en e k).1 (en e k).2) (outerTrace mesh u κ e k) (mesh.faceNormal κ e k) -
        hIf (w κ (en e k).1 (en e k).2) (outerTrace mesh w κ e k) (mesh.faceNormal κ e k))
  let errTerm : K → EdgeSide → Fin (p + 1) → ℝ := fun κ e k ↦
    gllRefWeights p k * mesh.faceJac κ e k * |φ κ - φ (mesh.opp (κ, e, k)).1| *
      |u κ (en e k).1 (en e k).2 - w κ (en e k).1 (en e k).2|
  let oppFn (g : K → EdgeSide → Fin (p + 1) → ℝ) : K → EdgeSide → Fin (p + 1) → ℝ :=
    fun κ e k ↦ g (mesh.opp (κ, e, k)).1 (mesh.opp (κ, e, k)).2.1 (mesh.opp (κ, e, k)).2.2
  have hedge_bd : ∀ κ e k, |edgeG κ e k| ≤
      ((L₁ + L₂) * (M_bd - m_bd)) * φ κ * gllRefWeights p k * mesh.faceJac κ e k := fun κ e k ↦ by
    have hS := hMono.toScalar (mesh.faceNormal_norm κ e k)
    let i := (en e k).1; let j := (en e k).2
    have hif_bd : |hIf (u κ i j) (outerTrace mesh u κ e k) (mesh.faceNormal κ e k) -
        hIf (w κ i j) (outerTrace mesh w κ e k) (mesh.faceNormal κ e k)| ≤
        (L₁ + L₂) * (M_bd - m_bd) := by
      have hou : |outerTrace mesh u κ e k - outerTrace mesh w κ e k| ≤ M_bd - m_bd := by
        simp_rw [outerTrace_def]; exact hbd _ _ _
      nlinarith [hS.lip_left (hu κ i j) (hw κ i j) (hOT u hu κ e k),
        hS.lip_right (hw κ i j) (hOT u hu κ e k) (hOT w hw κ e k),
        abs_sub_le (hIf (u κ i j) (outerTrace mesh u κ e k) (mesh.faceNormal κ e k))
          (hIf (w κ i j) (outerTrace mesh u κ e k) (mesh.faceNormal κ e k))
          (hIf (w κ i j) (outerTrace mesh w κ e k) (mesh.faceNormal κ e k)), hbd κ i j]
    have hwJ := mul_nonneg (mul_nonneg (hφ_pos κ).le (gllRefWeights_pos mesh.hp k).le)
      (mesh.faceJac_pos κ e k).le
    dsimp only [edgeG]; rw [mul_assoc, abs_mul, abs_of_nonneg hwJ, abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (hs_abs κ i j) hif_bd (abs_nonneg _) zero_le_one)
      hwJ).trans_eq (by ring)
  have sum_abs_sum : ∀ g : K → EdgeSide → Fin (p + 1) → ℝ,
      Summable (fun κ ↦ ∑ e, ∑ k, |g κ e k|) → Summable (fun κ ↦ ∑ e, ∑ k, g κ e k) :=
    fun _ hg ↦ Summable.of_abs <| Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
        Finset.abs_sum_le_sum_abs _ _)) hg
  have hC1 : 0 ≤ (L₁ + L₂) * (M_bd - m_bd) :=
    mul_nonneg (add_nonneg hL₁ hL₂) (sub_nonneg.mpr hmM.le)
  have hedge_sum := summable_edge_bound mesh hγ hC1 edgeG hedge_bd
  have hG_sum := sum_abs_sum edgeG hedge_sum
  have hG_opp_sum := sum_abs_sum (oppFn edgeG)
    (summable_edge_opp_bound mesh hγ hC1 edgeG hedge_bd)
  have herr_nn : ∀ κ e k, 0 ≤ errTerm κ e k := fun κ e k ↦ mul_nonneg (mul_nonneg (mul_nonneg
    (gllRefWeights_pos mesh.hp k).le (mesh.faceJac_pos κ e k).le) (abs_nonneg _)) (abs_nonneg _)
  have herr_bd : ∀ κ e k, |errTerm κ e k| ≤
      (rexp * (M_bd - m_bd)) * φ κ * gllRefWeights p k * mesh.faceJac κ e k := fun κ e k ↦ by
    rw [abs_of_nonneg (herr_nn κ e k)]
    have hwJ := mul_nonneg (gllRefWeights_pos mesh.hp k).le (mesh.faceJac_pos κ e k).le
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_cellExpWeight_sub_opp_le mesh hγ κ e k) hwJ)
      (hbd κ _ _) (abs_nonneg _) (mul_nonneg hwJ (mul_nonneg hrexp (hφ_pos κ).le))).trans_eq
      (by ring)
  have hC2 : 0 ≤ rexp * (M_bd - m_bd) := mul_nonneg hrexp (sub_nonneg.mpr hmM.le)
  have herr_sum := sum_abs_sum errTerm (summable_edge_bound mesh hγ hC2 errTerm herr_bd)
  have herr_opp_sum := sum_abs_sum (oppFn errTerm)
    (summable_edge_opp_bound mesh hγ hC2 errTerm herr_bd)
  have htsum_edge_le : ∑' κ : K, ∑ e, ∑ k, edgeG κ e k ≤ ∑' κ : K, ∑ i, ∑ j, φ κ * s κ i j *
      ((dgsemResidual mesh f (ecFlux ϑ f) hIf u κ i j + dgsemGraphViscosity mesh d u κ i j) -
        (dgsemResidual mesh f (ecFlux ϑ f) hIf w κ i j + dgsemGraphViscosity mesh d w κ i j)) :=
    hG_sum.tsum_le_tsum (fun κ ↦ by
      have hmul := mul_le_mul_of_nonneg_left (spatial_cell_sign_residual_ge mesh (hIf := hIf)
        hϑ hf d u w κ (hu κ) (hw κ) (hd κ) (s κ) (hs_abs κ) (hs_pos κ) (hs_neg κ)) (hφ_pos κ).le
      simp_rw [Finset.mul_sum] at hmul
      exact (hmul.trans_eq' (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        dsimp only [edgeG]; ring)).trans_eq (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring)) hφs_sum
  have hpair_ge : ∀ κ e k, -(L₁ * errTerm κ e k + L₂ * oppFn errTerm κ e k) ≤
      edgeG κ e k + oppFn edgeG κ e k := fun κ e k ↦ by
    let t := mesh.opp (κ, e, k); let κ' := t.1; let e' := t.2.1; let k' := t.2.2
    have hinv : mesh.opp (κ', e', k') = (κ, e, k) := mesh.opp_involutive (κ, e, k)
    let a₁ := u κ (en e k).1 (en e k).2; let a₂ := w κ (en e k).1 (en e k).2
    let b₁ := outerTrace mesh u κ e k; let b₂ := outerTrace mesh w κ e k
    have hopp : ∀ a b, a ∈ Set.Icc m_bd M_bd → b ∈ Set.Icc m_bd M_bd →
        hIf b a (-mesh.faceNormal κ e k) = -hIf a b (mesh.faceNormal κ e k) := fun a b ha hb ↦ by
      simpa [neg_neg] using hIf_opp b hb a ha (-mesh.faceNormal κ e k)
        (by rw [norm_neg, mesh.faceNormal_norm κ e k])
    have hb1_eq : u κ' (en e' k').1 (en e' k').2 = b₁ := by dsimp only [b₁]; rw [outerTrace_def]
    have hb2_eq : w κ' (en e' k').1 (en e' k').2 = b₂ := by dsimp only [b₂]; rw [outerTrace_def]
    have hmul := mul_le_mul_of_nonneg_left (opp_interface_sign_bound hMono
      (mesh.faceNormal_norm κ e k) (hu κ _ _) (hw κ _ _) (hOT u hu κ e k) (hOT w hw κ e k)
      (hφ_pos κ).le (hφ_pos κ').le (hs_abs κ (en e k).1 (en e k).2)
      (fun h ↦ hs_pos κ (en e k).1 (en e k).2 h) (fun h ↦ hs_neg κ (en e k).1 (en e k).2 h)
      (hs_abs κ' (en e' k').1 (en e' k').2)
      (fun h ↦ hs_pos κ' (en e' k').1 (en e' k').2 (by rw [hb1_eq, hb2_eq]; exact h))
      (fun h ↦ hs_neg κ' (en e' k').1 (en e' k').2 (by rw [hb1_eq, hb2_eq]; exact h)))
      (mul_nonneg (gllRefWeights_pos mesh.hp k).le (mesh.faceJac_pos κ e k).le)
    rw [add_comm (edgeG κ e k), show oppFn edgeG κ e k + edgeG κ e k = gllRefWeights p k *
        mesh.faceJac κ e k * (φ κ * s κ (en e k).1 (en e k).2 * (hIf a₁ b₁
          (mesh.faceNormal κ e k) - hIf a₂ b₂ (mesh.faceNormal κ e k)) - φ κ' *
          s κ' (en e' k').1 (en e' k').2 * (hIf a₁ b₁ (mesh.faceNormal κ e k) -
            hIf a₂ b₂ (mesh.faceNormal κ e k))) by
      change edgeG κ' e' k' + edgeG κ e k = _; dsimp only [edgeG]
      rw [mesh.opp_weight, mesh.opp_faceJac, mesh.opp_faceNormal,
        show outerTrace mesh u κ' e' k' = a₁ by rw [outerTrace_def, hinv],
        show outerTrace mesh w κ' e' k' = a₂ by rw [outerTrace_def, hinv], hb1_eq, hb2_eq,
        hopp a₁ b₁ (hu κ _ _) (hOT u hu κ e k), hopp a₂ b₂ (hw κ _ _) (hOT w hw κ e k)]
      dsimp only [a₁, a₂]; ring, ← show gllRefWeights p k * mesh.faceJac κ e k *
        (-|φ κ - φ κ'| * (L₁ * |a₁ - a₂| + L₂ * |b₁ - b₂|)) =
        -(L₁ * errTerm κ e k + L₂ * oppFn errTerm κ e k) by
      change _ = -(L₁ * errTerm κ e k + L₂ * errTerm κ' e' k'); dsimp only [errTerm]
      rw [mesh.opp_weight, mesh.opp_faceJac, congrArg Prod.fst hinv,
        abs_sub_comm (φ κ') (φ κ), hb1_eq, hb2_eq]; dsimp only [a₁, a₂, κ', t]; ring]
    exact hmul
  have hLHS_κ : ∀ κ, ∑ e, ∑ k, -(L₁ * errTerm κ e k + L₂ * oppFn errTerm κ e k) =
      -(L₁ * ∑ e, ∑ k, errTerm κ e k + L₂ * ∑ e, ∑ k, oppFn errTerm κ e k) := fun _ ↦ by
    simp_rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hRHS_κ : ∀ κ, ∑ e, ∑ k, (edgeG κ e k + oppFn edgeG κ e k) =
      (∑ e, ∑ k, edgeG κ e k) + ∑ e, ∑ k, oppFn edgeG κ e k :=
    fun _ ↦ by simp_rw [Finset.sum_add_distrib]
  have htsum_ineq := (((herr_sum.mul_left L₁).add (herr_opp_sum.mul_left L₂)).neg.congr
      fun κ ↦ (hLHS_κ κ).symm).tsum_le_tsum
    (fun κ ↦ Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun k _ ↦ hpair_ge κ e k)
    ((hG_sum.add hG_opp_sum).congr fun κ ↦ (hRHS_κ κ).symm)
  have hLHS_eq : ∑' κ : K, ∑ e, ∑ k, -(L₁ * errTerm κ e k + L₂ * oppFn errTerm κ e k) =
      -(L₁ + L₂) * ∑' κ : K, ∑ e, ∑ k, errTerm κ e k := by
    rw [tsum_congr hLHS_κ, tsum_neg, (herr_sum.mul_left L₁).tsum_add (herr_opp_sum.mul_left L₂),
      tsum_mul_left, tsum_mul_left, ← tsum_opp_face_swap mesh errTerm herr_nn herr_sum]; ring
  have hRHS_eq : ∑' κ : K, ∑ e, ∑ k, (edgeG κ e k + oppFn edgeG κ e k) =
      2 * ∑' κ : K, ∑ e, ∑ k, edgeG κ e k := by
    rw [tsum_congr hRHS_κ, hG_sum.tsum_add hG_opp_sum,
      ← tsum_opp_face_swap_of_abs mesh edgeG hedge_sum]; ring
  have herr_cell_le : ∀ κ : K, ∑ e, ∑ k, errTerm κ e k ≤
      rexp * (mesh.h / mesh.β) * ∑ i, ∑ j, φ κ * |u κ i j - w κ i j| := fun κ ↦ by
    have h1 : ∑ e, ∑ k, errTerm κ e k ≤ rexp * φ κ * ∑ e, ∑ k, gllRefWeights p k *
        mesh.faceJac κ e k * |u κ (en e k).1 (en e k).2 - w κ (en e k).1 (en e k).2| := by
      simp_rw [Finset.mul_sum]; refine Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      have hwJ := mul_nonneg (gllRefWeights_pos mesh.hp k).le (mesh.faceJac_pos κ e k).le
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (abs_cellExpWeight_sub_opp_le mesh hγ κ e k) hwJ) (abs_nonneg _)).trans_eq (by ring)
    have h2 : ∑ e, ∑ k, gllRefWeights p k * mesh.faceJac κ e k *
          |u κ (en e k).1 (en e k).2 - w κ (en e k).1 (en e k).2| ≤
        (mesh.h / mesh.β) * ∑ i, ∑ j, |u κ i j - w κ i j| := by
      rw [← sum_ij_edgeSide_ite_eq p]; simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have hid : ∑ e, ∑ k, (if (i, j) = en e k then gllRefWeights p k * mesh.faceJac κ e k *
            |u κ (en e k).1 (en e k).2 - w κ (en e k).1 (en e k).2| else 0) =
          (∑ e, ∑ k, if (i, j) = en e k then gllRefWeights p k * mesh.faceJac κ e k else 0) *
            |u κ i j - w κ i j| := by
        simp_rw [Finset.sum_mul, ite_mul, zero_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        split_ifs with h
        · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; rfl
        · rfl
      rw [hid]
      exact mul_le_mul_of_nonneg_right (dgsemEdge_faceJac_sum_le mesh κ i j) (abs_nonneg _)
    refine (h1.trans (mul_le_mul_of_nonneg_left h2
      (mul_nonneg hrexp (hφ_pos κ).le))).trans_eq <| by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
  have herr_tsum_le := herr_sum.tsum_le_tsum herr_cell_le
    (hD_sum.mul_left (rexp * (mesh.h / mesh.β))); rw [tsum_mul_left] at herr_tsum_le
  linarith [htsum_ineq, hLHS_eq, hRHS_eq, htsum_edge_le,
    mul_le_mul_of_nonneg_left herr_tsum_le
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (add_nonneg hL₁ hL₂))]

private lemma abs_spaceTimeTimeOp_sub_le {q : ℕ} (hq : 1 ≤ q) {ϑ : ℝ → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) {m_bd M_bd dn : ℝ} (hmM : m_bd ≤ M_bd) (hdn : 0 ≤ dn)
    (uPrev : ℝ) {u w : Fin (q + 1) → ℝ} (hu : ∀ r, u r ∈ Set.Icc m_bd M_bd)
    (hw : ∀ r, w r ∈ Set.Icc m_bd M_bd) (r : Fin (q + 1)) :
    |spaceTimeTimeOp q (ecTimeFlux ϑ) dn uPrev u r -
        spaceTimeTimeOp q (ecTimeFlux ϑ) dn uPrev w r| ≤
      (M_bd - m_bd) + ∑ m : Fin (q + 1),
        ((2 * |stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) r m| *
            entropyRatioBound ϑ m_bd M_bd + dn * gllRefWeights q r * gllRefWeights q m) +
          (2 * |stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) m r| *
            entropyRatioBound ϑ m_bd M_bd + dn * gllRefWeights q m * gllRefWeights q r)) *
          (M_bd - m_bd) := by
  have hbd : ∀ r', |u r' - w r'| ≤ M_bd - m_bd := fun r' ↦
    abs_le.mpr ⟨by linarith [(hu r').1, (hw r').2], by linarith [(hu r').2, (hw r').1]⟩
  rw [spaceTimeTimeOp_sub_eq_sbp_plus_skew hq hϑ]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun m _ ↦ ?_)))
  · by_cases hr : r = Fin.last q <;> simp [hr, hbd, sub_nonneg.mpr hmM]
  · let Q := stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q)
    let Lu := entropyRatioBound ϑ m_bd M_bd; let ω := gllRefWeights q
    have h1 := abs_dgsemTimeSkewFlux_sub_le hq hϑ hdn r m (hu r) (hw r) (hu m)
    have h2 : |dgsemTimeSkewFlux q ϑ dn r m (w r) (u m) -
        dgsemTimeSkewFlux q ϑ dn r m (w r) (w m)| ≤
        (2 * |Q m r| * Lu + dn * ω m * ω r) * |u m - w m| := by
      rw [dgsemTimeSkewFlux_skew q ϑ dn r m (w r) (u m),
        dgsemTimeSkewFlux_skew q ϑ dn r m (w r) (w m), neg_sub_neg, abs_sub_comm]
      exact abs_dgsemTimeSkewFlux_sub_le hq hϑ hdn m r (hu m) (hw m) (hw r)
    have htri := abs_sub_le (dgsemTimeSkewFlux q ϑ dn r m (u r) (u m))
      (dgsemTimeSkewFlux q ϑ dn r m (w r) (u m)) (dgsemTimeSkewFlux q ϑ dn r m (w r) (w m))
    have hLu := entropyRatioBound_nonneg hϑ m_bd M_bd
    have hwr := (gllRefWeights_pos hq r).le; have hwm := (gllRefWeights_pos hq m).le
    nlinarith [hbd r, hbd m, show 0 ≤ 2 * |Q r m| * Lu + dn * ω r * ω m by positivity,
      show 0 ≤ 2 * |Q m r| * Lu + dn * ω m * ω r by positivity]

/-- **Direct `ν = 0` space-time DGSEM uniqueness** (`arXiv:2406.14317`, Theorem 4.2 uniqueness
part proved directly without `ν > 0` continuation): any two solutions `U, W` of the space-time
DGSEM scheme with graph viscosities `d, dn` satisfying the admissibility bounds and taking
values in `[m_bd, M_bd]` coincide (`U = W`). -/
theorem unique_spaceTimeDGSEMSolution_mem_Icc {K : Type*} {p q : ℕ} (mesh : DGSEMMesh K p)
    (hq : 1 ≤ q) {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {ϑ : ℝ → ℝ}
    {m_bd M_bd Lf L₁ L₂ dt dn : ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    (hf : IsFluxLipschitzOn f m_bd M_bd Lf)
    (hMono : IsMonotoneInterfaceFlux f m_bd M_bd L₁ L₂ hIf) (hdt : 0 < dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m_bd M_bd * maxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m_bd M_bd * maxOffDiagDiffRatio q ≤ dn)
    (UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (U W : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ)
    (hU_mem : ∀ κ i j r, U κ i j r ∈ Set.Icc m_bd M_bd)
    (hW_mem : ∀ κ i j r, W κ i j r ∈ Set.Icc m_bd M_bd)
    (hU_sol : IsSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ) dt dn d UPrev U)
    (hW_sol : IsSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ) dt dn d UPrev W) :
    U = W := by
  by_cases hmM : m_bd < M_bd
  · obtain ⟨ψ, c₀, hc₀_pos, hψ_mem, hcoerc⟩ := temporal_mmatrix_coercivity hq hϑ hmM hdn
    obtain ⟨hL₁, hL₂, _, _, _⟩ := (isMonotoneInterfaceFlux_iff f m_bd M_bd L₁ L₂ hIf).mp hMono
    let ωPMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (gllRefWeights p)
    have hωPMin_pos : 0 < ωPMin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ gllRefWeights_pos mesh.hp i
    let cVol : ℝ := ωPMin ^ 2 * (mesh.β / 4) * mesh.h ^ 2
    have hcVol_pos : 0 < cVol := by positivity [mesh.β_pos, mesh.h_pos]
    have hcVol_le : ∀ κ i j, cVol ≤ gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j :=
      fun κ i j ↦ by
        have hsq : ωPMin ^ 2 ≤ gllRefWeights p i * gllRefWeights p j := by
          rw [sq]; exact mul_le_mul (Finset.inf'_le _ (Finset.mem_univ i))
            (Finset.inf'_le _ (Finset.mem_univ j)) hωPMin_pos.le (gllRefWeights_pos mesh.hp i).le
        exact (mul_le_mul hsq (mesh.jac_lower κ i j) (by positivity [mesh.β_pos, mesh.h_pos])
          (mul_nonneg (gllRefWeights_pos mesh.hp i).le
            (gllRefWeights_pos mesh.hp j).le)).trans_eq' (by ring)
    let Csp : ℝ := dt * (L₁ + L₂) * (mesh.h / mesh.β)
    let θFn : ℝ → ℝ := fun γ ↦ Csp * (Real.exp (3 * γ * mesh.h) - Real.exp (-γ * mesh.h))
    obtain ⟨γ₀, hγ₀_pos, hγ₀⟩ := Metric.mem_nhds_iff.mp <|
      ((by fun_prop : Continuous θFn).continuousAt (x := 0)).preimage_mem_nhds
        (Iio_mem_nhds <| by
          simp only [θFn, mul_zero, zero_mul, neg_zero, Real.exp_zero, sub_self]
          exact mul_pos hcVol_pos hc₀_pos)
    let γ : ℝ := γ₀ / 2; have hγ_pos : 0 < γ := half_pos hγ₀_pos
    let cGap : ℝ := cVol * c₀ - θFn γ
    have hcGap_pos : 0 < cGap := sub_pos.mpr <| hγ₀ <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hγ_pos]; dsimp only [γ]; linarith
    let s : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ := fun κ i j r ↦
      if W κ i j r < U κ i j r then (1 : ℝ) else if U κ i j r < W κ i j r then -1 else 0
    have hs_abs : ∀ κ i j r, |s κ i j r| ≤ 1 := fun _ _ _ _ ↦ by
      dsimp only [s]; split_ifs <;> norm_num
    have hs_pos : ∀ κ i j r, W κ i j r < U κ i j r → s κ i j r = 1 := fun _ _ _ _ h ↦ by
      dsimp only [s]; simp [h]
    have hs_neg : ∀ κ i j r, U κ i j r < W κ i j r → s κ i j r = -1 := fun _ _ _ _ h ↦ by
      dsimp only [s]; simp [not_lt.mpr h.le, h]
    let φ : K → ℝ := cellExpWeight mesh γ
    have hφ_pos : ∀ κ, 0 < φ κ := fun κ ↦ cellExpWeight_pos mesh hγ_pos κ
    have hsum_w := summable_dgsemCellMeasure_mul_cellExpWeight mesh hγ_pos
    have hφ_summable : Summable φ := by
      have hκ := mul_pos mesh.β_pos (sq_pos_of_pos mesh.h_pos)
      exact Summable.of_nonneg_of_le (fun κ ↦ (hφ_pos κ).le) (fun κ ↦ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (dgsemCellMeasure_ge mesh κ) (hφ_pos κ).le)
        (inv_nonneg.mpr hκ.le)).trans_eq' (by rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]))
        (hsum_w.mul_left (mesh.β * mesh.h ^ 2)⁻¹)
    let Rsp Z κ i j :=
      dgsemResidual mesh f (ecFlux ϑ f) hIf Z κ i j + dgsemGraphViscosity mesh d Z κ i j
    let sl (Z : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ) r :
        K → Fin (p + 1) → Fin (p + 1) → ℝ := fun κ i j ↦ Z κ i j r
    let Tterm κ r := ∑ i, ∑ j, gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j * φ κ *
      ψ r * s κ i j r * (spaceTimeTimeOp q (ecTimeFlux ϑ) dn (UPrev κ i j) (U κ i j) r -
        spaceTimeTimeOp q (ecTimeFlux ϑ) dn (UPrev κ i j) (W κ i j) r)
    let Sterm κ r := ∑ i, ∑ j, (gllRefWeights q r * dt / 2) * φ κ * ψ r * s κ i j r *
      (Rsp (sl U r) κ i j - Rsp (sl W r) κ i j)
    let Dterm κ r := ∑ i, ∑ j, φ κ * |U κ i j r - W κ i j r|
    rw [isSpaceTimeDGSEMSolution_iff] at hU_sol hW_sol
    have hTS_zero : ∀ κ r, Tterm κ r + Sterm κ r = 0 := fun κ r ↦ by
      dsimp only [Tterm, Sterm, Rsp, sl]; simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        linear_combination φ κ * ψ r * s κ i j r * (hU_sol κ i j r - hW_sol κ i j r)
    have hdn_nn : 0 ≤ dn := (mul_nonneg (mul_nonneg two_pos.le
      (entropyRatioBound_nonneg hϑ m_bd M_bd)) (maxOffDiagDiffRatio_nonneg q)).trans hdn
    have hT_summable : ∀ r : Fin (q + 1), Summable (fun κ : K ↦ Tterm κ r) := fun r ↦ by
      let Qq := stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q)
      let Lu := entropyRatioBound ϑ m_bd M_bd; let ωq := gllRefWeights q
      let B_T : ℝ := (M_bd - m_bd) + ∑ m : Fin (q + 1),
        ((2 * |Qq r m| * Lu + dn * ωq r * ωq m) + (2 * |Qq m r| * Lu + dn * ωq m * ωq r)) *
          (M_bd - m_bd)
      refine Summable.of_abs <| Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun κ ↦ ?_)
        (hsum_w.mul_left (2 * B_T))
      have hT_le : |Tterm κ r| ≤ ∑ i, ∑ j,
          (2 * B_T) * (gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j * φ κ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
        set w := gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j * φ κ
        have hw : 0 ≤ w := mul_nonneg (mul_nonneg (mul_nonneg (gllRefWeights_pos mesh.hp i).le
          (gllRefWeights_pos mesh.hp j).le) ((by positivity [mesh.β_pos, mesh.h_pos] :
            0 ≤ mesh.β / 4 * mesh.h ^ 2).trans (mesh.jac_lower κ i j))) (hφ_pos κ).le
        have hprod := mul_le_mul (mul_le_mul (abs_le.mpr ⟨by linarith [(hψ_mem r).1],
          (hψ_mem r).2⟩) (hs_abs κ i j r) (abs_nonneg _) zero_le_two)
          (abs_spaceTimeTimeOp_sub_le hq hϑ hmM.le hdn_nn (UPrev κ i j) (hU_mem κ i j)
            (hW_mem κ i j) r) (abs_nonneg _) (by norm_num)
        rw [mul_assoc w, mul_assoc w, abs_mul, abs_of_nonneg hw, abs_mul, abs_mul]
        exact (mul_le_mul_of_nonneg_left hprod hw).trans_eq (by dsimp only [w]; ring)
      refine hT_le.trans_eq ?_
      rw [dgsemCellMeasure_def, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul, Finset.mul_sum]
    have hS_summable : ∀ r, Summable (fun κ : K ↦ Sterm κ r) :=
      fun r ↦ (hT_summable r).neg.congr fun κ ↦ by linarith [hTS_zero κ r]
    have hD_summable : ∀ r, Summable (fun κ : K ↦ Dterm κ r) := fun r ↦ Summable.of_nonneg_of_le
      (fun κ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (hφ_pos κ).le (abs_nonneg _))
      (fun κ ↦ (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (show |U κ i j r - W κ i j r| ≤ M_bd - m_bd from
          abs_le.mpr ⟨by linarith [(hU_mem κ i j r).1, (hW_mem κ i j r).2],
            by linarith [(hU_mem κ i j r).2, (hW_mem κ i j r).1]⟩)
          (hφ_pos κ).le).trans_eq <| by simp [nsmul_eq_mul]; ring)
      (hφ_summable.mul_left (((p + 1 : ℝ) ^ 2) * (M_bd - m_bd)))
    have hT_sum_ge : cVol * c₀ * ∑' κ : K, ∑ r : Fin (q + 1), Dterm κ r ≤
        ∑' κ : K, ∑ r : Fin (q + 1), Tterm κ r := by
      have hswap : ∀ g : Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ,
          ∑ i, ∑ j, ∑ r, g i j r = ∑ r, ∑ i, ∑ j, g i j r := fun _ ↦
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      have hκ_le : ∀ κ : K, cVol * c₀ * ∑ r, Dterm κ r ≤ ∑ r, Tterm κ r := fun κ ↦ by
        dsimp only [Dterm, Tterm]
        rw [← hswap (fun i j r ↦ φ κ * |U κ i j r - W κ i j r|), ← hswap, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 : cVol * c₀ * ∑ r, φ κ * |U κ i j r - W κ i j r| ≤ φ κ * (gllRefWeights p i *
            gllRefWeights p j * mesh.jac κ i j) * (c₀ * ∑ r, |U κ i j r - W κ i j r|) := by
          rw [← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcVol_le κ i j)
            (hφ_pos κ).le) (mul_nonneg hc₀_pos.le
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))).trans_eq' (by ring)
        refine (h1.trans (mul_le_mul_of_nonneg_left (hcoerc (UPrev κ i j) (U κ i j) (W κ i j)
          (hU_mem κ i j) (hW_mem κ i j)) (mul_nonneg (hφ_pos κ).le
          (hcVol_pos.le.trans (hcVol_le κ i j))))).trans_eq ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [s]; ring
      rw [← tsum_mul_left]
      exact ((summable_sum fun r _ ↦ hD_summable r).mul_left (cVol * c₀)).tsum_le_tsum hκ_le
        (summable_sum fun r _ ↦ hT_summable r)
    have hS_sum_ge : ∀ r : Fin (q + 1), -(θFn γ * ∑' κ : K, Dterm κ r) ≤ ∑' κ : K, Sterm κ r :=
      fun r ↦ by
        let c_r : ℝ := (gllRefWeights q r * dt / 2) * ψ r
        have hψ_pos : 0 < ψ r := by linarith [(hψ_mem r).1]
        have hc_r_pos : 0 < c_r :=
          mul_pos (div_pos (mul_pos (gllRefWeights_pos hq r) hdt) two_pos) hψ_pos
        have hc_r_le : c_r ≤ 2 * dt := (mul_le_mul (by nlinarith [gllRefWeights_le_two hq r])
          (hψ_mem r).2 hψ_pos.le hdt.le).trans_eq (by ring)
        let φsR : K → ℝ := fun κ ↦ c_r⁻¹ * Sterm κ r
        have hφsR_eq : ∀ κ, φsR κ = ∑ i, ∑ j,
            φ κ * s κ i j r * (Rsp (sl U r) κ i j - Rsp (sl W r) κ i j) := fun κ ↦ by
          dsimp only [φsR, Sterm]; simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [← mul_assoc, show c_r⁻¹ * ((gllRefWeights q r * dt / 2) * φ κ * ψ r * s κ _ _ r) =
            (c_r⁻¹ * c_r) * (φ κ * s κ _ _ r) by dsimp only [c_r]; ring,
            inv_mul_cancel₀ hc_r_pos.ne', one_mul]
        have hslice := spatial_slice_weighted_bound mesh hIf hmM hγ_pos hϑ hf hMono d hd
          (sl U r) (sl W r) (fun κ i j ↦ hU_mem κ i j r) (fun κ i j ↦ hW_mem κ i j r)
          (fun κ i j ↦ s κ i j r) (fun κ i j ↦ hs_abs κ i j r) (fun κ i j h ↦ hs_pos κ i j r h)
          (fun κ i j h ↦ hs_neg κ i j r h) (((hS_summable r).mul_left c_r⁻¹).congr hφsR_eq)
          (hD_summable r)
        have hS_eq : ∑' κ : K, Sterm κ r = c_r * ∑' κ : K, φsR κ := by
          rw [← tsum_mul_left]
          exact tsum_congr fun κ ↦ by dsimp only [φsR]; rw [mul_inv_cancel_left₀ hc_r_pos.ne']
        let coeff := (1 / 2 : ℝ) * (L₁ + L₂) * (Real.exp (3 * γ * mesh.h) -
          Real.exp (-γ * mesh.h)) * (mesh.h / mesh.β) * ∑' κ : K, Dterm κ r
        have hcoeff_nn : 0 ≤ coeff := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (add_nonneg hL₁ hL₂)) (sub_nonneg.mpr (Real.exp_le_exp.mpr
            (by nlinarith [mesh.h_pos])))) (div_pos mesh.h_pos mesh.β_pos).le)
          (tsum_nonneg fun κ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (hφ_pos κ).le (abs_nonneg _))
        have hθ_eq : 2 * dt * coeff = θFn γ * ∑' κ : K, Dterm κ r := by
          dsimp only [coeff, θFn, Csp]; ring
        linarith [mul_le_mul_of_nonneg_right hc_r_le hcoeff_nn,
          (mul_le_mul_of_nonneg_left (show -coeff ≤ ∑' κ : K, φsR κ from
            hslice.trans_eq (tsum_congr hφsR_eq).symm) hc_r_pos.le).trans_eq'
            (mul_neg c_r coeff), hS_eq, hθ_eq]
    have htotal_zero : ∑' κ : K, ∑ r, Tterm κ r + ∑ r, ∑' κ : K, Sterm κ r = 0 := by
      rw [← Summable.tsum_finsetSum (fun r _ ↦ hS_summable r),
        ← (summable_sum fun r _ ↦ hT_summable r).tsum_add (summable_sum fun r _ ↦ hS_summable r)]
      simp_rw [show ∀ κ : K, ∑ r, Tterm κ r + ∑ r, Sterm κ r = 0 from fun κ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun r _ ↦ hTS_zero κ r, tsum_zero]
    have hS_total_ge : -(θFn γ * ∑' κ : K, ∑ r, Dterm κ r) ≤ ∑ r, ∑' κ : K, Sterm κ r := by
      have hsum_r := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hS_sum_ge r
      rwa [Finset.sum_neg_distrib, ← Finset.mul_sum,
        ← Summable.tsum_finsetSum (fun r _ ↦ hD_summable r)] at hsum_r
    have hD_κ_nn : ∀ κ : K, 0 ≤ ∑ r, Dterm κ r := fun κ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (hφ_pos κ).le (abs_nonneg _)
    have hD_tsum_le : ∑' κ : K, ∑ r, Dterm κ r ≤ 0 := by
      have : cGap * ∑' κ : K, ∑ r, Dterm κ r ≤ 0 := by
        dsimp only [cGap]; linarith [hT_sum_ge, hS_total_ge, htotal_zero]
      nlinarith [hcGap_pos]
    ext κ i j r
    have hnn3 : ∀ r' i' j', 0 ≤ φ κ * |U κ i' j' r' - W κ i' j' r'| :=
      fun _ _ _ ↦ mul_nonneg (hφ_pos κ).le (abs_nonneg _)
    have hκ0 : ∑ r', Dterm κ r' = 0 := le_antisymm (((summable_sum fun r' _ ↦
      hD_summable r').le_tsum κ fun κ' _ ↦ hD_κ_nn κ').trans hD_tsum_le) (hD_κ_nn κ)
    dsimp only [Dterm] at hκ0
    have hle : φ κ * |U κ i j r - W κ i j r| ≤ 0 :=
      (Finset.single_le_sum (fun j' _ ↦ hnn3 r i j') (Finset.mem_univ j)).trans <|
      (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hnn3 r i' j')
        (Finset.mem_univ i)).trans <|
      (Finset.single_le_sum (fun r' _ ↦ Finset.sum_nonneg fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦ hnn3 r' i' j') (Finset.mem_univ r)).trans_eq hκ0
    exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp
      (le_antisymm hle (hnn3 r i j))).resolve_left (hφ_pos κ).ne'))
  · ext κ i j r; have hM := not_lt.mp hmM
    linarith [(hU_mem κ i j r).1, (hU_mem κ i j r).2, (hW_mem κ i j r).1, (hW_mem κ i j r).2]

end SpaceTimeUniqueness

/-! ### 4. Sparse Low-Order Discretization and 1D Scaling-Limiter Remarks -/

section Remarks

/-- Sparse low-order discrete stiffness matrix `Q̂^p` with entries
`Q̂^p_{k, min(k+1, p)} = 1/2` and `Q̂^p_{k, max(k-1, 0)} = -1/2`
(`arXiv:2406.14317`, `rk:sparse_low_order`). -/
noncomputable def sparseStiffness (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun k j ↦
    (if j = ⟨min (k.1 + 1) p, by omega⟩ then (1 / 2 : ℝ) else 0) -
      (if j = ⟨k.1 - 1, by omega⟩ then (1 / 2 : ℝ) else 0)

theorem sparseStiffness_def (p : ℕ) :
    sparseStiffness p = Matrix.of fun k j ↦
      (if j = ⟨min (k.1 + 1) p, by omega⟩ then (1 / 2 : ℝ) else 0) -
        (if j = ⟨k.1 - 1, by omega⟩ then (1 / 2 : ℝ) else 0) := by rfl

@[simp, grind =]
theorem sparseStiffness_apply (p : ℕ) (k j : Fin (p + 1)) :
    sparseStiffness p k j =
      (if j = ⟨min (k.1 + 1) p, by omega⟩ then (1 / 2 : ℝ) else 0) -
        (if j = ⟨k.1 - 1, by omega⟩ then (1 / 2 : ℝ) else 0) := by rfl

/-- Summation-by-parts property `Q̂^p + (Q̂^p)ᵀ = B^p` for `1 ≤ p`. -/
theorem sparseStiffness_sbp {p : ℕ} (hp : 1 ≤ p) :
    sparseStiffness p + (sparseStiffness p)ᵀ = sbpBoundaryOp (p + 1) := by
  have hp0 : p ≠ 0 := by omega
  ext k j; simp only [Matrix.add_apply, Matrix.transpose_apply, sparseStiffness_apply,
    sbpBoundaryOp_apply_of_two_le (by omega : 2 ≤ p + 1), Fin.ext_iff]
  by_cases hkj : k.1 = j.1
  · simp_rw [← hkj, show (k.1 = min (k.1 + 1) p) ↔ k.1 = p by omega,
      show (k.1 = k.1 - 1) ↔ k.1 = 0 by omega, show p + 1 - 1 = p by omega]
    by_cases hk0 : k.1 = 0 <;> by_cases hkp : k.1 = p <;>
      simp [hk0, hkp, hp0, hp0.symm] <;> norm_num
  · simp only [hkj, ↓reduceIte, show (j.1 = min (k.1 + 1) p) ↔ k.1 = j.1 - 1 by omega,
      show (j.1 = k.1 - 1) ↔ k.1 = min (j.1 + 1) p by omega]; ring

/-- Zero row-sum property `∑ j, Q̂^p_{k, j} = 0` (`eq:interp_lag_unite_deriv`). -/
theorem sparseStiffness_row_sum (p : ℕ) (k : Fin (p + 1)) :
    ∑ j : Fin (p + 1), sparseStiffness p k j = 0 := by
  simp only [sparseStiffness_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, sub_self]

/-- Column-sum telescoping identity `∑ k, Q̂^p_{k, j} = δ_{j, p} - δ_{j, 0}` for `1 ≤ p`. -/
theorem sparseStiffness_col_sum {p : ℕ} (hp : 1 ≤ p) (j : Fin (p + 1)) :
    ∑ k : Fin (p + 1), sparseStiffness p k j =
      (if j = Fin.last p then 1 else 0) - (if j = 0 then 1 else 0) := by
  have hsbp : ∀ k : Fin (p + 1),
      sparseStiffness p k j = sbpBoundaryOp (p + 1) j k - sparseStiffness p j k := fun k ↦ by
    have h := congrArg (fun M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ ↦ M j k)
      (sparseStiffness_sbp hp)
    simp only [Matrix.add_apply, Matrix.transpose_apply] at h; linarith
  simp_rw [hsbp, Finset.sum_sub_distrib, sparseStiffness_row_sum, sub_zero]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ sbpBoundaryOp_apply_of_ne (by omega) hkj.symm)
    (fun h ↦ absurd (Finset.mem_univ j) h), sbpBoundaryOp_diag hp j]

/-- Sparse low-order differentiation matrix `D̂^p = (M^p)⁻¹ Q̂^p` (`arXiv:2406.14317`,
`rk:sparse_low_order`). -/
noncomputable def sparseDiffMatrix (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.diagonal (fun k ↦ (gllRefWeights p k)⁻¹) * sparseStiffness p

theorem sparseDiffMatrix_def (p : ℕ) : sparseDiffMatrix p =
    Matrix.diagonal (fun k ↦ (gllRefWeights p k)⁻¹) * sparseStiffness p := by rfl

@[simp, grind =]
theorem sparseDiffMatrix_apply (p : ℕ) (k j : Fin (p + 1)) :
    sparseDiffMatrix p k j = (gllRefWeights p k)⁻¹ * sparseStiffness p k j := by
  rw [sparseDiffMatrix_def, Matrix.diagonal_mul]

/-- Recovering `Q̂^p` as `stiffnessMatrix (gllRefWeights p) (sparseDiffMatrix p)` for `1 ≤ p`. -/
theorem stiffnessMatrix_sparseDiffMatrix {p : ℕ} (hp : 1 ≤ p) :
    stiffnessMatrix (gllRefWeights p) (sparseDiffMatrix p) = sparseStiffness p := by
  ext k j; rw [stiffnessMatrix_apply, sparseDiffMatrix_apply,
    mul_inv_cancel_left₀ (gllRefWeights_pos hp k).ne']

/-- Zero row-sum property `∑ j, D̂^p_{k, j} = 0` (`eq:interp_lag_unite_deriv`). -/
theorem sparseDiffMatrix_row_sum (p : ℕ) (k : Fin (p + 1)) :
    ∑ j : Fin (p + 1), sparseDiffMatrix p k j = 0 := by
  simp_rw [sparseDiffMatrix_apply, ← Finset.mul_sum, sparseStiffness_row_sum, mul_zero]

/-- Discrete metric identities (`eq:discr_Met_Id`) hold for `D̂^p` under spatially constant
metric terms (`arXiv:2406.14317`, `rk:sparse_low_order`). -/
theorem sparseDiffMatrix_satisfiesMetricIdentities_const {d p : ℕ} (M : Fin d → Fin d → ℝ) :
    SatisfiesMetricIdentities (sparseDiffMatrix p) (fun α l _ ↦ M α l) :=
  satisfiesMetricIdentities_const (sparseDiffMatrix_row_sum p) M

private lemma sum_tensor_update_comm {p : ℕ} (D : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (f : (Fin 2 → Fin (p + 1)) → ℝ) (idx : Fin 2 → Fin (p + 1)) :
    ∑ r : Fin (p + 1), ∑ s : Fin (p + 1),
        D (idx 0) r * (D (Function.update idx 0 r 1) s *
          f (Function.update (Function.update idx 0 r) 1 s)) =
      ∑ r : Fin (p + 1), ∑ s : Fin (p + 1),
        D (idx 1) r * (D (Function.update idx 1 r 0) s *
          f (Function.update (Function.update idx 1 r) 0 s)) := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
    Function.update_comm (by decide : (0 : Fin 2) ≠ 1)]; ring

/-- Discrete metric identities (`eq:discr_Met_Id`) hold for `D̂^p` on any curved 2D element
coordinate map `X` when the contravariant metric vectors are evaluated using `D̂^p`
(`arXiv:2406.14317`, `rk:sparse_low_order`). -/
theorem sparseDiffMatrix_satisfiesMetricIdentities_curl2d (p : ℕ)
    (X : (Fin 2 → Fin (p + 1)) → Fin 2 → ℝ) :
    SatisfiesMetricIdentities (sparseDiffMatrix p)
      (fun α l idx ↦
        (if α = l then (1 : ℝ) else -1) *
          tensorDiff (sparseDiffMatrix p) (1 - α) (fun k ↦ X k (1 - l)) idx) := by
  intro l idx; rw [Fin.sum_univ_two]; simp only [tensorDiff_apply]
  fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
    show (1 : Fin 2) - 0 = 1 by decide, show (1 : Fin 2) - 1 = 0 by decide, one_mul,
    neg_one_mul, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  · linarith [sum_tensor_update_comm (sparseDiffMatrix p) (fun k ↦ X k 1) idx]
  · linarith [sum_tensor_update_comm (sparseDiffMatrix p) (fun k ↦ X k 0) idx]

/-- Equivalence between 1D backward Euler DGSEM with graph viscosity and a Zhang–Shu scaling
limiter around the element cell average (`arXiv:2406.14317`, Section 5 remarks, L1052–1055). -/
theorem scalingLimiter_1d_equiv {p : ℕ} (hp : 1 ≤ p) {dt J dκ : ℝ}
    (hdt : 0 < dt) (hJ : 0 < J) (hdκ : 0 < dκ) (UPrev U R : Fin (p + 1) → ℝ)
    (hEq : ∀ i : Fin (p + 1),
      gllRefWeights p i * J * ((U i - UPrev i) / dt) + R i +
        dκ * gllRefWeights p i * ∑ l : Fin (p + 1), (gllRefWeights p l / 2) * (U i - U l) = 0) :
    let uAvg := (1 / 2 : ℝ) * ∑ l : Fin (p + 1), gllRefWeights p l * U l
    let uTilde := fun i : Fin (p + 1) ↦ UPrev i - (dt / (J * gllRefWeights p i)) * R i
    let θ := (1 + (dt / J) * dκ)⁻¹
    θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ i : Fin (p + 1),
        (1 + (dt / J) * dκ) * U i = (dt / J) * dκ * uAvg + uTilde i ∧
        U i = (1 - θ) * uAvg + θ * uTilde i := by
  intro uAvg uTilde θ
  have hden : 0 < 1 + (dt / J) * dκ := by positivity
  refine ⟨⟨inv_pos.mpr hden, inv_lt_one_iff₀.mpr
    (Or.inr (by linarith [mul_pos (div_pos hdt hJ) hdκ]))⟩, fun i ↦ ?_⟩
  have hωi := gllRefWeights_pos hp i
  have hvisc : ∑ l : Fin (p + 1), (gllRefWeights p l / 2) * (U i - U l) = U i - uAvg := by
    simp_rw [div_mul_eq_mul_div, mul_sub, sub_div, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.sum_mul, sum_gllRefWeights hp]; dsimp only [uAvg]; ring
  have h0 := hEq i; rw [hvisc] at h0
  have hwJ : J * gllRefWeights p i ≠ 0 := mul_ne_zero hJ.ne' hωi.ne'
  have hline : (1 + (dt / J) * dκ) * U i = (dt / J) * dκ * uAvg + uTilde i := by
    have hmul := congrArg (· * (dt / (J * gllRefWeights p i))) h0
    dsimp only [uTilde] at *; rw [zero_mul] at hmul; rw [← sub_eq_zero]
    field_simp [hwJ, hJ.ne', hωi.ne']; field_simp [hwJ, hdt.ne'] at hmul; linarith
  have h1θ : 1 - θ = (dt / J) * dκ * θ := by dsimp only [θ]; field_simp [hden.ne']; ring
  have hθU : θ * ((1 + (dt / J) * dκ) * U i) = U i := by
    dsimp only [θ]; rw [← mul_assoc, inv_mul_cancel₀ hden.ne', one_mul]
  exact ⟨hline, by rw [h1θ, ← hθU, hline]; ring⟩

/-- Large-viscosity limit of the 1D scaling-limiter parameter `θ(dκ) = (1 + (dt / J) * dκ)⁻¹ → 0`
and cell-average collapse `U(dκ) → uAvg` as `dκ → ∞` (`arXiv:2406.14317`, L1055). -/
theorem scalingLimiter_1d_tendsto_zero {dt J : ℝ} (hdt : 0 < dt) (hJ : 0 < J) (uAvg uTilde : ℝ) :
    Filter.Tendsto (fun dκ : ℝ ↦ (1 + (dt / J) * dκ)⁻¹) Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun dκ : ℝ ↦ (1 - (1 + (dt / J) * dκ)⁻¹) * uAvg + (1 + (dt / J) * dκ)⁻¹ * uTilde)
        Filter.atTop (nhds uAvg) := by
  have hθ : Filter.Tendsto (fun dκ : ℝ ↦ (1 + (dt / J) * dκ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp <| Filter.tendsto_atTop_add_const_left Filter.atTop (1 : ℝ)
      (Filter.Tendsto.const_mul_atTop (div_pos hdt hJ) Filter.tendsto_id)
  exact ⟨hθ, by simpa using
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hθ).mul_const uAvg).add (hθ.mul_const uTilde)⟩

end Remarks

end Papers.arxiv_2406_14317
