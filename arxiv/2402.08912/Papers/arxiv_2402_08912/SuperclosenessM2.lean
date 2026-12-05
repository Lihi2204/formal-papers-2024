module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Ma, Jin Zhang, Xinyi Feng, Chunxiao
   Zhang, "Supercloseness of the DDG method for a singularly perturbed convection diffusion
   problem on Shishkin mesh", arXiv:2402.08912 (v1), https://arxiv.org/abs/2402.08912. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08912.SuperclosenessJump2

import Mathlib.Tactic.GCongr
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-! # Section 5 Theorem 4 `ℳ_{2,\mathrm{jmp2}}` Bound and Full `ℳ_2` Bounds (Theorems 3–4)

This module formalizes the Theorem 4 (`(N⁻¹ ln N)^{k + 1}`) estimate for the interior
second-derivative jump term `ℳ_{2,\mathrm{jmp2}}` (using coarse inverse inequalities in `L^2` so no
coarse penalty lower bound is needed, while supporting `β_{0, N/2} ≥ c_lo_m N⁻¹`), and combines
the jump-penalty, first-derivative average, and second-derivative jump estimates into the full
`ℳ_2` bounds for both Theorem 3 (`(N⁻¹ ln N)^{k + 1/2}`) and Theorem 4 (`(N⁻¹ ln N)^{k + 1}`).

## Main declarations
- `Papers.arxiv_2402_08912.superM2Jmp2ConstThm4`,
  `Papers.arxiv_2402_08912.abs_M2_jump2_le_thm4`: Theorem 4 bound on `ℳ_{2,\mathrm{jmp2}}`.
- `Papers.arxiv_2402_08912.superM2ConstThm3`, `Papers.arxiv_2402_08912.abs_M2_le_thm3`:
  full `ℳ_2` bound of order `(N⁻¹ ln N)^{k + 1/2}`.
- `Papers.arxiv_2402_08912.superM2ConstThm4`, `Papers.arxiv_2402_08912.abs_M2_le_thm4`:
  full `ℳ_2` bound of order `(N⁻¹ ln N)^{k + 1}`.

## Source correspondence
Section 5 (`lines 860–980` and `lines 1255–1288`).

## Formalization Notes
None; consistent with `SuperclosenessFlux.lean`, the boundary nodes `j = 0` and `j = N` include
the admissibility jump-penalty term `(β_{0, j} / Δh_j) [η]_j` of `ddgDiffusiveFlux`. -/

public section

namespace Papers.arxiv_2402_08912

open MeasureTheory Set Filter Polynomial
open scoped Topology ContDiff

/-! ### 1. Theorem 4 `ℳ_{2,\mathrm{jmp2}}` Bound -/

section M2Thm3AndThm4

variable {ε α γ σ θ : ℝ} {N k : ℕ} {aFn bFn f w S E : ℝ → ℝ} {C_reg : ℝ}

/-- Explicit constant for the Theorem 4 `ℳ_{2,\mathrm{jmp2}}` bound (`lines 1272–1288`). -/
noncomputable def superM2Jmp2ConstThm4
    (k : ℕ) (α γ σ θ β1 C_reg C_ε c_lo_m c_lo_f : ℝ) : ℝ :=
  8 * ((k : ℝ) + 1) / Real.sqrt γ * |β1| * C_ε *
      (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg +
        shishkinCoarseUpwindLayerDeriv2Const k θ C_reg) +
    |β1| * Real.sqrt (2 * σ / (α * c_lo_m)) * (2 * σ / α) *
      (C_ε ^ 2 * (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg +
          shishkinCoarseUpwindLayerDeriv2Const k θ C_reg +
          shishkinTransDeriv2InfConst k α σ C_reg) +
        C_reg + shishkinTransDeriv2InfConst k α σ C_reg) +
    4 * |β1| * (σ / α) * Real.sqrt (2 * σ / (α * c_lo_f)) *
      shishkinFineDeriv2InfConst k α σ C_reg

/-- Unfolded definition of `superM2Jmp2ConstThm4`. -/
theorem superM2Jmp2ConstThm4_def
    (k : ℕ) (α γ σ θ β1 C_reg C_ε c_lo_m c_lo_f : ℝ) :
    superM2Jmp2ConstThm4 k α γ σ θ β1 C_reg C_ε c_lo_m c_lo_f =
      8 * ((k : ℝ) + 1) / Real.sqrt γ * |β1| * C_ε *
          (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg +
            shishkinCoarseUpwindLayerDeriv2Const k θ C_reg) +
        |β1| * Real.sqrt (2 * σ / (α * c_lo_m)) * (2 * σ / α) *
          (C_ε ^ 2 * (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg +
              shishkinCoarseUpwindLayerDeriv2Const k θ C_reg +
              shishkinTransDeriv2InfConst k α σ C_reg) +
            C_reg + shishkinTransDeriv2InfConst k α σ C_reg) +
        4 * |β1| * (σ / α) * Real.sqrt (2 * σ / (α * c_lo_f)) *
          shishkinFineDeriv2InfConst k α σ C_reg := by rfl

/-- Bound on `|ε ∑_{j=1}^{N-1} β_1 Δh_j [η'']_j [ξ]_j|` in the Theorem 4 regime
(`lines 1272–1288`): bounded by `C (N⁻¹ ln N)^{k + 1} ‖ξ‖_E`. -/
theorem abs_M2_jump2_le_thm4 (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hγ : 0 < γ) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k)
    (hσk : (k + 2 : ℝ) ≤ σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε c_lo_m c_lo_f : ℝ} (hCε : 0 ≤ C_ε) (hεN2 : ε * (N : ℝ) ^ 2 ≤ C_ε)
    (hc_m : 0 < c_lo_m) (hc_f : 0 < c_lo_f)
    (β0 : Fin (N + 1) → ℝ) (hβ0 : ∀ j, 0 ≤ β0 j)
    (hβ0_mid : c_lo_m * (N : ℝ)⁻¹ ≤ β0 ⟨N / 2, by omega⟩)
    (hβ0_fine : ∀ j : Fin (N + 1), N / 2 < j.val → c_lo_f * (N : ℝ) ^ 2 ≤ β0 j)
    (β1 : ℝ) (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    (ξ : dgSpace (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let η := (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
      w).1 - w
    |ε * ∑ j : Fin (N + 1), (if 0 < j.val ∧ j.val < N then
        β1 * P.minStep j * nodeJump P (deriv (deriv η)) j else 0) * nodeJump P ξ.1 j| ≤
      superM2Jmp2ConstThm4 k α γ σ θ β1 C_reg C_ε c_lo_m c_lo_f *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) * ddgEnergyNorm P ε γ β0 ξ.1 := by
  intro P η
  have h1 := one_le_half_of_four_le hN; have h2 := half_lt_of_four_le hN
  have hp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog : 1 < Real.log (N : ℝ) := one_lt_log_of_four_le hN
  have hlog_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans hlog
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := hlog_pos.le
  have hLpos := inv_mul_log_pos_of_four_le hN
  have hC0 : 0 ≤ C_reg :=
    (abs_nonneg _).trans (hdecomp.abs_iteratedDeriv_smooth_le (Nat.zero_le _) ⟨le_rfl, zero_le_one⟩)
  have hCS2_nn : 0 ≤ shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg := by
    rw [shishkinCoarseUpwindSmoothDeriv2Const_def]
    have := (upwindBiasedErrInfConst2_pos k hθ₁ hθ₂).le; positivity
  have hCE2_nn : 0 ≤ shishkinCoarseUpwindLayerDeriv2Const k θ C_reg := by
    rw [shishkinCoarseUpwindLayerDeriv2Const_def]
    have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; positivity
  have hE_nn := ddgEnergyNorm_nonneg P ε γ β0 ξ.1
  have hL_nn : 0 ≤ ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := pow_nonneg hLpos.le _
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hzero : ∑ j : Fin (N + 1), (if 0 < j.val ∧ j.val < N then
        β1 * P.minStep j * nodeJump P (deriv (deriv η)) j else 0) * nodeJump P ξ.1 j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with hj
        · rw [nodeJump_deriv_deriv_eta_eq_zero_of_k_one hN hEven hε hα hσ hτ θ
            (hdecomp.mono hε le_rfl le_rfl) hj.1 hj.2, mul_zero, zero_mul]
        · rw [zero_mul]
    rw [hzero, mul_zero, abs_zero, superM2Jmp2ConstThm4_def]
    have hCT2_nn : 0 ≤ shishkinTransDeriv2InfConst 1 α σ C_reg := by
      rw [shishkinTransDeriv2InfConst_def]
      have := (gaussLobattoErrInfConst2_pos (k := 1) le_rfl).le
      have := (gaussLobattoStabConst_pos (k := 1) le_rfl).le; positivity
    have hCF2_nn : 0 ≤ shishkinFineDeriv2InfConst 1 α σ C_reg := by
      rw [shishkinFineDeriv2InfConst_def]
      have := (gaussLobattoErrInfConst2_pos (k := 1) le_rfl).le; positivity
    positivity
  · have hCT2_nn : 0 ≤ shishkinTransDeriv2InfConst k α σ C_reg := by
      rw [shishkinTransDeriv2InfConst_def]
      have := (gaussLobattoErrInfConst2_pos (by omega : 1 ≤ k)).le
      have := (gaussLobattoStabConst_pos (by omega : 1 ≤ k)).le; positivity
    have hε_le_CεN2 : ε ≤ C_ε * (N : ℝ) ^ (-2 : ℝ) :=
      ((le_div_iff₀ (sq_pos_of_pos hp)).mpr hεN2).trans_eq (by
        rw [div_eq_mul_inv, Real.rpow_neg hp.le, Real.rpow_two])
    have hN_rate : (N : ℝ) ^ (-((k : ℝ) + 1)) ≤ ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
      have := rpow_neg_le_inv_mul_log_rpow hN (s := (k : ℝ) + 1) (by positivity)
      rwa [show ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1) =
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) by norm_cast] at this
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hlog_32_pow : (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (k + 1) := by
      rw [← Real.rpow_natCast (Real.log (N : ℝ)) (k + 1)]
      exact Real.rpow_le_rpow_of_exponent_le hlog.le (by push_cast; linarith only [hkR])
    have hlog_32_eq : Real.sqrt (Real.log (N : ℝ)) * Real.log (N : ℝ) =
        (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      nth_rw 2 [← Real.rpow_one (Real.log (N : ℝ))]
      rw [← Real.rpow_add hlog_pos]; congr 1; norm_num
    let wFun : Fin (N + 1) → ℝ := fun j ↦ β1 * P.minStep j * nodeJump P (deriv (deriv η)) j
    let sC := Finset.univ.filter (fun j : Fin (N + 1) ↦ 0 < j.val ∧ j.val < N / 2)
    let sM : Finset (Fin (N + 1)) := {⟨N / 2, by omega⟩}
    let sF := Finset.univ.filter (fun j : Fin (N + 1) ↦ N / 2 < j.val ∧ j.val < N)
    have hsplit : ε * ∑ j : Fin (N + 1), (if 0 < j.val ∧ j.val < N then wFun j else 0) *
          nodeJump P ξ.1 j =
        ε * ∑ j ∈ sC, wFun j * nodeJump P ξ.1 j +
        ε * ∑ j ∈ sM, wFun j * nodeJump P ξ.1 j +
        ε * ∑ j ∈ sF, wFun j * nodeJump P ξ.1 j := by
      have hite : ∀ j : Fin (N + 1),
          (if 0 < j.val ∧ j.val < N then wFun j else 0) * nodeJump P ξ.1 j =
          if 0 < j.val ∧ j.val < N then wFun j * nodeJump P ξ.1 j else 0 := fun j ↦ by
        split_ifs <;> simp
      simp_rw [hite, sum_interior_split_coarse_mid_fine hN (fun j ↦ wFun j * nodeJump P ξ.1 j)]
      simp only [sM, Finset.sum_singleton]; ring
    have hCoarse : |ε * ∑ j ∈ sC, wFun j * nodeJump P ξ.1 j| ≤
        8 * ((k : ℝ) + 1) / Real.sqrt γ * |β1| * C_ε *
          (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg +
            shishkinCoarseUpwindLayerDeriv2Const k θ C_reg) *
          ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) * ddgEnergyNorm P ε γ β0 ξ.1 := by
      have htr : ∀ j : Fin (N / 2),
          |rightLim ξ.1 (P.node ⟨j.val, by omega⟩)| ≤
            ((k : ℝ) + 1) * Real.sqrt (N : ℝ) * cellNorm P ⟨j.val, j.isLt.trans h2⟩ ξ.1 ∧
          |leftLim ξ.1 (P.node ⟨j.val + 1, by omega⟩)| ≤
            ((k : ℝ) + 1) * Real.sqrt (N : ℝ) * cellNorm P ⟨j.val, j.isLt.trans h2⟩ ξ.1 :=
        fun j ↦ by
          let jc : Fin N := ⟨j.val, j.isLt.trans h2⟩
          have hinv : (P.cellLen jc) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt (N : ℝ) := by
            rw [Real.rpow_neg (P.cellLen_pos jc).le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
            exact Real.sqrt_le_sqrt (inv_le_of_inv_le₀ hp
              ((one_div (N : ℝ)).symm ▸
                one_div_le_shishkinMesh_cellLen_coarse hN hEven hε hα hσ hτ j.isLt))
          have hr := abs_rightLim_dgSpace_le_cellNorm P ξ jc
          have hl := abs_leftLim_dgSpace_le_cellNorm P ξ jc
          refine ⟨hr.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hinv (by positivity)) (cellNorm_nonneg P jc _)), ?_⟩
          simpa [jc, Fin.succ] using hl.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinv (by positivity)) (cellNorm_nonneg P jc _))
      have hjmp_sum : ∑ j : Fin (N / 2), |nodeJump P ξ.1 ⟨j.val, by omega⟩| ≤
          2 * ((k : ℝ) + 1) * Real.sqrt (N : ℝ) *
            ∑ j : Fin (N / 2), cellNorm P ⟨j.val, j.isLt.trans h2⟩ ξ.1 := by
        have hterm : ∀ j : Fin (N / 2), |nodeJump P ξ.1 ⟨j.val, by omega⟩| ≤
            ((k : ℝ) + 1) * Real.sqrt (N : ℝ) * cellNorm P ⟨j.val, j.isLt.trans h2⟩ ξ.1 +
            (if h0 : 0 < j.val then ((k : ℝ) + 1) * Real.sqrt (N : ℝ) *
              cellNorm P ⟨j.val - 1, by omega⟩ ξ.1 else 0) := fun j ↦ by
          rcases eq_or_ne j.val 0 with hj0 | hj0
          · have h0 : (⟨j.val, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext hj0
            rw [h0, nodeJump_zero, dite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero]
            have := (htr j).1; rwa [h0, P.node_zero_eq] at this
          · have hp0 : 0 < j.val := Nat.pos_of_ne_zero hj0
            rw [nodeJump_interior P _ hp0 (by dsimp; omega), dite_eq_left_of_eq_true (eq_true hp0)]
            have hR := (htr j).1
            have hL := (htr ⟨j.val - 1, by omega⟩).2
            have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin (N + 1)) = ⟨j.val, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq] at hL
            exact (abs_sub _ _).trans (add_le_add hR hL)
        let g : Fin (N / 2) → ℝ := fun j ↦
          ((k : ℝ) + 1) * Real.sqrt (N : ℝ) * cellNorm P ⟨j.val, j.isLt.trans h2⟩ ξ.1
        have hshift : ∑ j : Fin (N / 2),
              (if h0 : 0 < j.val then g ⟨j.val - 1, by omega⟩ else 0) ≤
            ∑ j : Fin (N / 2), g j := by
          have hfilt : ∑ j : Fin (N / 2),
                (if h0 : 0 < j.val then g ⟨j.val - 1, by omega⟩ else 0) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin (N / 2) ↦ 0 < j.val),
                g ⟨j.val - 1, by omega⟩ := by
            rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl
          have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (N / 2) ↦ 0 < j.val),
                g ⟨j.val - 1, by omega⟩ =
              ∑ i ∈ Finset.univ.filter (fun i : Fin (N / 2) ↦ i.val + 1 < N / 2), g i := by
            refine Finset.sum_nbij' (fun j ↦ ⟨j.val - 1, by omega⟩)
              (fun i ↦ ⟨(i.val + 1) % (N / 2), Nat.mod_lt _ (by omega)⟩)
              (fun j hj ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
              (fun i hi ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                rw [Nat.mod_eq_of_lt hi]; omega)
              (fun j hj ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                ext; dsimp; rw [Nat.sub_add_cancel hj, Nat.mod_eq_of_lt j.isLt])
              (fun i hi ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                ext; dsimp; rw [Nat.mod_eq_of_lt hi]; omega)
              (fun j _ ↦ rfl)
          rw [hfilt, hbij]
          exact Finset.sum_le_univ_sum_of_nonneg fun i ↦
            mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (cellNorm_nonneg P _ _)
        refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
        rw [Finset.sum_add_distrib]
        have h2eq : 2 * ((k : ℝ) + 1) * Real.sqrt (N : ℝ) *
            ∑ j : Fin (N / 2), cellNorm P ⟨j.val, j.isLt.trans h2⟩ ξ.1 =
          2 * ∑ j : Fin (N / 2), g j := by dsimp [g]; rw [← Finset.mul_sum]; ring
        linarith only [hshift, h2eq]
      have hcs_xi : ∑ j : Fin (N / 2), cellNorm P ⟨j.val, j.isLt.trans h2⟩ ξ.1 ≤
          Real.sqrt (N : ℝ) * (Real.sqrt γ)⁻¹ * ddgEnergyNorm P ε γ β0 ξ.1 := by
        have hcs := cs_finset_sum Finset.univ (fun _ : Fin (N / 2) ↦ (1 : ℝ))
          (fun j : Fin (N / 2) ↦ cellNorm P ⟨j.val, j.isLt.trans h2⟩ ξ.1)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, cellNorm_sq] at hcs
        have hcard : Real.sqrt ((N / 2 : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.div_le_self N 2)
        have hE_c : Real.sqrt (∑ j : Fin (N / 2), cellNormSq P ⟨j.val, j.isLt.trans h2⟩ ξ.1) ≤
            (Real.sqrt γ)⁻¹ * ddgEnergyNorm P ε γ β0 ξ.1 :=
          (Real.sqrt_le_sqrt (by
            rw [Partition1D.sum_cells_split (N / 2) h2 (fun j ↦ cellNormSq P j ξ.1)]
            exact le_add_of_nonneg_right
              (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg P _ _))).trans
            (sqrt_sum_l2_le_ddgEnergyNorm P hε.le hγ hβ0 ξ.1)
        exact hcs.trans ((mul_le_mul hcard hE_c (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
      have hsC_jmp : ∑ j ∈ sC, |nodeJump P ξ.1 j| ≤
          2 * ((k : ℝ) + 1) * (N : ℝ) * (Real.sqrt γ)⁻¹ * ddgEnergyNorm P ε γ β0 ξ.1 := by
        let f_emb : Fin (N / 2) ↪ Fin (N + 1) :=
          ⟨fun j ↦ ⟨j.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hsub : sC ⊆ Finset.univ.map f_emb := fun j hj ↦ by
          simp only [sC, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_map.mpr ⟨⟨j.val, hj.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        have h1' : ∑ j ∈ sC, |nodeJump P ξ.1 j| ≤
            ∑ j : Fin (N / 2), |nodeJump P ξ.1 ⟨j.val, by omega⟩| :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans_eq
            (Finset.sum_map Finset.univ f_emb _)
        have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hp.le
        exact h1'.trans
          ((hjmp_sum.trans (mul_le_mul_of_nonneg_left hcs_xi (by positivity))).trans_eq
          (by calc
            2 * ((k : ℝ) + 1) * Real.sqrt (N : ℝ) *
                (Real.sqrt (N : ℝ) * (Real.sqrt γ)⁻¹ * ddgEnergyNorm P ε γ β0 ξ.1)
              = 2 * ((k : ℝ) + 1) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
                  (Real.sqrt γ)⁻¹ * ddgEnergyNorm P ε γ β0 ξ.1 := by ring
            _ = _ := by rw [hsqN]))
      let Bc := 4 * |β1| * ε * (N : ℝ)⁻¹ *
        (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg * (N : ℝ) ^ (1 - (k : ℝ)) +
          shishkinCoarseUpwindLayerDeriv2Const k θ C_reg * (N : ℝ) ^ (2 - σ))
      have hBc : 0 ≤ Bc := by positivity
      have hw_bd : ∀ j ∈ sC, |ε * wFun j| ≤ Bc := fun j hj ↦ by
        simp only [sC, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hms : P.minStep j ≤ 2 * (N : ℝ)⁻¹ := by
          rw [shishkinMesh_minStep_of_lt_half hN hEven hε hα hσ hτ hj.2, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by linarith only [shishkinTau_pos hN hε hα hσ])
            (inv_nonneg.mpr hp.le)
        have hjb := coarse_deriv2_jump_bound hN hEven hε hα hσ hτ hk hθ₁ hθ₂ hdecomp hj.1 hj.2
        dsimp [wFun, Bc]
        rw [abs_mul, abs_of_pos hε, abs_mul, abs_mul, abs_of_pos (P.minStep_pos j)]
        refine (mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left hms (abs_nonneg _)) hjb (abs_nonneg _)
            (by positivity)) hε.le).trans_eq (by ring)
      have hsum_bd : |ε * ∑ j ∈ sC, wFun j * nodeJump P ξ.1 j| ≤
          Bc * (2 * ((k : ℝ) + 1) * (N : ℝ) * (Real.sqrt γ)⁻¹ * ddgEnergyNorm P ε γ β0 ξ.1) := by
        rw [Finset.mul_sum]
        have h1' : |∑ j ∈ sC, ε * (wFun j * nodeJump P ξ.1 j)| ≤
            ∑ j ∈ sC, Bc * |nodeJump P ξ.1 j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j hj ↦ by
            rw [← mul_assoc, abs_mul]
            exact mul_le_mul_of_nonneg_right (hw_bd j hj) (abs_nonneg _)
        have h2' : ∑ j ∈ sC, Bc * |nodeJump P ξ.1 j| = Bc * ∑ j ∈ sC, |nodeJump P ξ.1 j| :=
          (Finset.mul_sum sC (fun j ↦ |nodeJump P ξ.1 j|) Bc).symm
        exact (h1'.trans h2'.le).trans (mul_le_mul_of_nonneg_left hsC_jmp hBc)
      have ht1 : ε * (N : ℝ) ^ (1 - (k : ℝ)) ≤ C_ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
        have hpow : (N : ℝ) ^ (-2 : ℝ) * (N : ℝ) ^ (1 - (k : ℝ)) = (N : ℝ) ^ (-((k : ℝ) + 1)) := by
          rw [← Real.rpow_add hp]; congr 1; ring
        calc
          ε * (N : ℝ) ^ (1 - (k : ℝ))
            ≤ (C_ε * (N : ℝ) ^ (-2 : ℝ)) * (N : ℝ) ^ (1 - (k : ℝ)) :=
              mul_le_mul_of_nonneg_right hε_le_CεN2 (by positivity)
          _ = C_ε * (N : ℝ) ^ (-((k : ℝ) + 1)) := by rw [mul_assoc, hpow]
          _ ≤ C_ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) :=
              mul_le_mul_of_nonneg_left hN_rate hCε
      have ht2 : ε * (N : ℝ) ^ (2 - σ) ≤ C_ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
        have hpow : (N : ℝ) ^ (-2 : ℝ) * (N : ℝ) ^ (2 - σ) = (N : ℝ) ^ (-σ) := by
          rw [← Real.rpow_add hp]; congr 1; ring
        have hle : (N : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (-((k : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_exponent_le h1N (by linarith only [hσk])
        calc
          ε * (N : ℝ) ^ (2 - σ)
            ≤ (C_ε * (N : ℝ) ^ (-2 : ℝ)) * (N : ℝ) ^ (2 - σ) :=
              mul_le_mul_of_nonneg_right hε_le_CεN2 (by positivity)
          _ = C_ε * (N : ℝ) ^ (-σ) := by rw [mul_assoc, hpow]
          _ ≤ C_ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) :=
              mul_le_mul_of_nonneg_left (hle.trans hN_rate) hCε
      have hN_inv : (N : ℝ)⁻¹ * (N : ℝ) = 1 := inv_mul_cancel₀ hp.ne'
      have hlin : (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg * (ε * (N : ℝ) ^ (1 - (k : ℝ))) +
            shishkinCoarseUpwindLayerDeriv2Const k θ C_reg * (ε * (N : ℝ) ^ (2 - σ))) ≤
          (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg +
            shishkinCoarseUpwindLayerDeriv2Const k θ C_reg) *
            (C_ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1)) :=
        (add_le_add (mul_le_mul_of_nonneg_left ht1 hCS2_nn)
          (mul_le_mul_of_nonneg_left ht2 hCE2_nn)).trans_eq (by ring)
      have hprod_eq : Bc * (2 * ((k : ℝ) + 1) * (N : ℝ) * (Real.sqrt γ)⁻¹ *
            ddgEnergyNorm P ε γ β0 ξ.1) =
          8 * ((k : ℝ) + 1) / Real.sqrt γ * |β1| *
            (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg * (ε * (N : ℝ) ^ (1 - (k : ℝ))) +
              shishkinCoarseUpwindLayerDeriv2Const k θ C_reg * (ε * (N : ℝ) ^ (2 - σ))) *
            ddgEnergyNorm P ε γ β0 ξ.1 := by
        dsimp [Bc]; rw [div_eq_mul_inv]
        calc
          4 * |β1| * ε * (N : ℝ)⁻¹ *
              (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg * (N : ℝ) ^ (1 - (k : ℝ)) +
                shishkinCoarseUpwindLayerDeriv2Const k θ C_reg * (N : ℝ) ^ (2 - σ)) *
              (2 * ((k : ℝ) + 1) * (N : ℝ) * (Real.sqrt γ)⁻¹ * ddgEnergyNorm P ε γ β0 ξ.1)
            = 8 * ((k : ℝ) + 1) * (Real.sqrt γ)⁻¹ * |β1| * ((N : ℝ)⁻¹ * (N : ℝ)) *
                (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg * (ε * (N : ℝ) ^ (1 - (k : ℝ))) +
                  shishkinCoarseUpwindLayerDeriv2Const k θ C_reg * (ε * (N : ℝ) ^ (2 - σ))) *
                ddgEnergyNorm P ε γ β0 ξ.1 := by ring
          _ = _ := by rw [hN_inv, mul_one]
      have hpre_nn : 0 ≤ 8 * ((k : ℝ) + 1) / Real.sqrt γ * |β1| := by positivity
      exact hsum_bd.trans (hprod_eq.le.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlin hpre_nn) hE_nn).trans_eq (by ring)))
    have hMid : |ε * ∑ j ∈ sM, wFun j * nodeJump P ξ.1 j| ≤
        |β1| * Real.sqrt (2 * σ / (α * c_lo_m)) * (2 * σ / α) *
          (C_ε ^ 2 * (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg +
              shishkinCoarseUpwindLayerDeriv2Const k θ C_reg +
              shishkinTransDeriv2InfConst k α σ C_reg) +
            C_reg + shishkinTransDeriv2InfConst k α σ C_reg) *
          ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) * ddgEnergyNorm P ε γ β0 ξ.1 := by
      let Jm := shishkinTransDeriv2InfConst k α σ C_reg *
          (((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k - 1) +
            (ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ))) ^ 2 * (N : ℝ) ^ (-σ)) +
        shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg * (N : ℝ) ^ (1 - (k : ℝ)) +
        shishkinCoarseUpwindLayerDeriv2Const k θ C_reg * (N : ℝ) ^ (2 - σ) +
        C_reg * (ε ^ 2)⁻¹ * (N : ℝ) ^ (-σ)
      let Bm := |β1| * (2 * (σ * ε / α * Real.log (N : ℝ)) / (N : ℝ)) * Jm
      let Wm := (2 * σ / (α * c_lo_m)) * ε ^ 2 * Real.log (N : ℝ)
      have hJm : 0 ≤ Jm := by have := pow_nonneg hLpos.le (k - 1); positivity
      have hBm : 0 ≤ Bm := by positivity
      have hWm : 0 ≤ Wm := by positivity
      have hcs := abs_eps_sum_mul_nodeJump_le P hε hγ.le β0 hβ0 sM
        (fun j hj ↦ by
          rw [Finset.mem_singleton.mp hj]; exact lt_of_lt_of_le (by positivity) hβ0_mid)
        wFun (W := Wm) (B := Bm) hWm hBm
        (fun j hj ↦ by
          rw [Finset.mem_singleton.mp hj]
          have hms : P.minStep ⟨N / 2, by omega⟩ =
              2 * (σ * ε / α * Real.log (N : ℝ)) / (N : ℝ) := by
            rw [shishkinMesh_minStep_half hN hEven hε hα hσ hτ, shishkinTau_def]
          have hjb := mid_deriv2_jump_bound hN hEven hε hα hσ hτ hk2 hθ₁ hθ₂ hdecomp
          dsimp [wFun, Bm]
          rw [abs_mul, abs_mul, abs_of_pos (P.minStep_pos ⟨N / 2, by omega⟩), hms]
          exact mul_le_mul_of_nonneg_left hjb (by positivity))
        (fun j hj ↦ by
          rw [Finset.mem_singleton.mp hj, shishkinMesh_minStep_half hN hEven hε hα hσ hτ,
            shishkinTau_def]
          have hdiv := div_le_div_of_nonneg_left
            (a := ε * (2 * (σ * ε / α * Real.log (N : ℝ)) / (N : ℝ)))
            (by positivity) (by positivity) hβ0_mid
          refine hdiv.trans_eq ?_
          dsimp [Wm]; field_simp [hα.ne', hc_m.ne', hp.ne']) ξ.1
      have hrt : Real.sqrt ((sM.card : ℝ) * Wm) ≤
          Real.sqrt (2 * σ / (α * c_lo_m)) * ε * Real.sqrt (Real.log (N : ℝ)) := by
        have hcard1 : (sM.card : ℝ) * Wm = Wm := by simp [sM]
        rw [hcard1]; dsimp [Wm]
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le]
      have hF_eq : (ε * Real.sqrt (Real.log (N : ℝ))) * (ε * (N : ℝ)⁻¹ * Real.log (N : ℝ)) =
          ε ^ 2 * (N : ℝ)⁻¹ * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) := by
        calc
          (ε * Real.sqrt (Real.log (N : ℝ))) * (ε * (N : ℝ)⁻¹ * Real.log (N : ℝ))
            = ε ^ 2 * (N : ℝ)⁻¹ * (Real.sqrt (Real.log (N : ℝ)) * Real.log (N : ℝ)) := by ring
          _ = _ := by rw [hlog_32_eq]
      have hε_le_Cε : ε ≤ C_ε := calc
        ε = ε * (1 : ℝ) ^ 2 := by ring
        _ ≤ ε * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one h1N 2) hε.le
        _ ≤ C_ε := hεN2
      have hε2 : ε ^ 2 ≤ C_ε ^ 2 := pow_le_pow_left₀ hε.le hε_le_Cε 2
      have hF_rate : ∀ {r : ℝ}, ((k : ℝ) + 1) ≤ r →
          (N : ℝ) ^ (-r) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) ≤
            ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := fun {r} hr ↦ by
        have hNr : (N : ℝ) ^ (-r) ≤ (N : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le h1N (by push_cast; linarith only [hr])
        rw [mul_pow, inv_pow, ← Real.rpow_natCast (N : ℝ) (k + 1), ← Real.rpow_neg hp.le]
        exact mul_le_mul hNr hlog_32_pow (Real.rpow_nonneg hlog_nn _) (Real.rpow_nonneg hp.le _)
      have hT_S : ε ^ 2 * (N : ℝ)⁻¹ * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) *
            (N : ℝ) ^ (1 - (k : ℝ)) ≤
          C_ε ^ 2 * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
        have hNpow : (N : ℝ)⁻¹ * (N : ℝ) ^ (1 - (k : ℝ)) = (N : ℝ) ^ (-(k : ℝ)) := by
          nth_rw 1 [← Real.rpow_neg_one (N : ℝ)]; rw [← Real.rpow_add hp]; congr 1; ring
        have hε2' : ε ^ 2 ≤ C_ε ^ 2 * (N : ℝ) ^ (-4 : ℝ) :=
          (pow_le_pow_left₀ hε.le hε_le_CεN2 2).trans_eq (by
            rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-2 : ℝ)) 2,
              ← Real.rpow_mul hp.le]; norm_num)
        have hpow_comb : (N : ℝ) ^ (-4 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) =
            (N : ℝ) ^ (-((k : ℝ) + 4)) := by rw [← Real.rpow_add hp]; congr 1; ring
        calc
          ε ^ 2 * (N : ℝ)⁻¹ * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 - (k : ℝ))
            = ε ^ 2 * ((N : ℝ) ^ (-(k : ℝ)) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ)) := by
              rw [← hNpow]; ring
          _ ≤ (C_ε ^ 2 * (N : ℝ) ^ (-4 : ℝ)) *
                ((N : ℝ) ^ (-(k : ℝ)) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hε2' (by positivity)
          _ = C_ε ^ 2 * ((N : ℝ) ^ (-((k : ℝ) + 4)) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ)) := by
              rw [mul_assoc (C_ε ^ 2), ← mul_assoc ((N : ℝ) ^ (-4 : ℝ)), hpow_comb]
          _ ≤ C_ε ^ 2 * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) :=
              mul_le_mul_of_nonneg_left (hF_rate (by linarith only [])) (sq_nonneg C_ε)
      have hT_E2 : ε ^ 2 * (N : ℝ)⁻¹ * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (2 - σ) ≤
          C_ε ^ 2 * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
        have hNpow : (N : ℝ)⁻¹ * (N : ℝ) ^ (2 - σ) = (N : ℝ) ^ (-(σ - 1)) := by
          nth_rw 1 [← Real.rpow_neg_one (N : ℝ)]; rw [← Real.rpow_add hp]; congr 1; ring
        calc
          ε ^ 2 * (N : ℝ)⁻¹ * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (2 - σ)
            = ε ^ 2 * ((N : ℝ) ^ (-(σ - 1)) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ)) := by
              rw [← hNpow]; ring
          _ ≤ C_ε ^ 2 * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) :=
              mul_le_mul hε2 (hF_rate (by linarith only [hσk])) (by positivity) (by positivity)
      have hT_pt : ε ^ 2 * (N : ℝ)⁻¹ * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) *
            ((ε ^ 2)⁻¹ * (N : ℝ) ^ (-σ)) ≤
          ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
        have hNpow : (N : ℝ)⁻¹ * (N : ℝ) ^ (-σ) = (N : ℝ) ^ (-(σ + 1)) := by
          nth_rw 1 [← Real.rpow_neg_one (N : ℝ)]; rw [← Real.rpow_add hp]; congr 1; ring
        calc
          ε ^ 2 * (N : ℝ)⁻¹ * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) * ((ε ^ 2)⁻¹ * (N : ℝ) ^ (-σ))
            = (ε ^ 2 * (ε ^ 2)⁻¹) * ((N : ℝ) ^ (-(σ + 1)) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ)) := by
              rw [← hNpow]; ring
          _ ≤ ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
              rw [mul_inv_cancel₀ (sq_pos_of_pos hε).ne', one_mul]
              exact hF_rate (by linarith only [hσk])
      have hT_tr1 : ε ^ 2 * (N : ℝ)⁻¹ * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) *
            ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k - 1) ≤
          C_ε ^ 2 * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
        have hlog_le2 : (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast (Real.log (N : ℝ)) 2]
          exact Real.rpow_le_rpow_of_exponent_le hlog.le (by norm_num)
        have hN_le1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1N
        have hε_N2 : ε ≤ C_ε * (N : ℝ)⁻¹ := calc
          ε = ε * (N : ℝ) * (N : ℝ)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
          _ ≤ ε * ((N : ℝ) * (N : ℝ)) * (N : ℝ)⁻¹ := by
              gcongr
              exact le_mul_of_one_le_right hp.le h1N
          _ ≤ C_ε * (N : ℝ)⁻¹ := by
              rw [← sq]
              exact mul_le_mul_of_nonneg_right hεN2 (inv_nonneg.mpr hp.le)
        have hε2_N2 : ε ^ 2 ≤ C_ε ^ 2 * ((N : ℝ)⁻¹) ^ 2 :=
          (pow_le_pow_left₀ hε.le hε_N2 2).trans_eq (mul_pow _ _ _)
        have hN_step : ε ^ 2 * (N : ℝ)⁻¹ * ((N : ℝ)⁻¹) ^ (k - 1) ≤
            C_ε ^ 2 * ((N : ℝ)⁻¹) ^ (k + 1) := by
          have hk_eq : 2 + (k - 1 + 1) = k + 2 := by omega
          calc
            ε ^ 2 * (N : ℝ)⁻¹ * ((N : ℝ)⁻¹) ^ (k - 1)
              = ε ^ 2 * ((N : ℝ)⁻¹) ^ (k - 1 + 1) := by rw [pow_succ']; ring
            _ ≤ (C_ε ^ 2 * ((N : ℝ)⁻¹) ^ 2) * ((N : ℝ)⁻¹) ^ (k - 1 + 1) :=
                mul_le_mul_of_nonneg_right hε2_N2 (pow_nonneg (inv_nonneg.mpr hp.le) _)
            _ = C_ε ^ 2 * ((N : ℝ)⁻¹) ^ (k + 2) := by rw [mul_assoc, ← pow_add, hk_eq]
            _ = C_ε ^ 2 * (((N : ℝ)⁻¹) ^ (k + 1) * (N : ℝ)⁻¹) := by rw [pow_succ _ (k + 1)]
            _ ≤ C_ε ^ 2 * (((N : ℝ)⁻¹) ^ (k + 1) * 1) := by gcongr
            _ = C_ε ^ 2 * ((N : ℝ)⁻¹) ^ (k + 1) := by rw [mul_one]
        have hlog_step : (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (k - 1) ≤
            (Real.log (N : ℝ)) ^ (k + 1) := calc
          (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (k - 1)
            ≤ (Real.log (N : ℝ)) ^ (2 : ℕ) * (Real.log (N : ℝ)) ^ (k - 1) :=
              mul_le_mul_of_nonneg_right hlog_le2 (pow_nonneg hlog_nn _)
          _ = (Real.log (N : ℝ)) ^ (k + 1) := by
              rw [← pow_add, show 2 + (k - 1) = k + 1 by omega]
        calc
          ε ^ 2 * (N : ℝ)⁻¹ * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) *
              ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k - 1)
            = (ε ^ 2 * (N : ℝ)⁻¹ * ((N : ℝ)⁻¹) ^ (k - 1)) *
                ((Real.log (N : ℝ)) ^ (3 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (k - 1)) := by
              rw [mul_pow]; ring
          _ ≤ (C_ε ^ 2 * ((N : ℝ)⁻¹) ^ (k + 1)) * (Real.log (N : ℝ)) ^ (k + 1) :=
              mul_le_mul hN_step hlog_step
                (mul_nonneg (Real.rpow_nonneg hlog_nn _) (pow_nonneg hlog_nn _)) (by positivity)
          _ = C_ε ^ 2 * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by rw [mul_pow]; ring
      have hT_tr2 : ε ^ 2 * (N : ℝ)⁻¹ * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) *
            ((ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ))) ^ 2 * (N : ℝ) ^ (-σ)) ≤
          ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
        have hNpow : (N : ℝ)⁻¹ * (N : ℝ) ^ 2 * (N : ℝ) ^ (-σ) = (N : ℝ) ^ (1 - σ) := by
          nth_rw 1 [← Real.rpow_neg_one (N : ℝ)]
          rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hp, ← Real.rpow_add hp]
          congr 1; ring
        have hlog_inv : (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) * ((Real.log (N : ℝ)) ^ 2)⁻¹ ≤ 1 := by
          have h1' : (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast (Real.log (N : ℝ)) 2]
            exact Real.rpow_le_rpow_of_exponent_le hlog.le (by norm_num)
          exact (mul_le_mul_of_nonneg_right h1' (by positivity)).trans
            (le_of_eq (mul_inv_cancel₀ (sq_pos_of_pos hlog_pos).ne'))
        have hNr : (N : ℝ) ^ (1 - σ) ≤ (N : ℝ) ^ (-((k : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_exponent_le h1N (by linarith only [hσk])
        calc
          ε ^ 2 * (N : ℝ)⁻¹ * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) *
              ((ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ))) ^ 2 * (N : ℝ) ^ (-σ))
            = (ε ^ 2 * (ε ^ 2)⁻¹) * ((N : ℝ)⁻¹ * (N : ℝ) ^ 2 * (N : ℝ) ^ (-σ)) *
                ((Real.log (N : ℝ)) ^ (3 / 2 : ℝ) * ((Real.log (N : ℝ)) ^ 2)⁻¹) := by
              rw [mul_pow, inv_pow, div_pow, div_eq_mul_inv]; ring
          _ ≤ (N : ℝ) ^ (-((k : ℝ) + 1)) * 1 := by
              rw [mul_inv_cancel₀ (sq_pos_of_pos hε).ne', one_mul, hNpow]
              exact mul_le_mul hNr hlog_inv (by positivity) (by positivity)
          _ ≤ ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by rw [mul_one]; exact hN_rate
      have hcomb : Real.sqrt ((sM.card : ℝ) * Wm) * Bm ≤
          |β1| * Real.sqrt (2 * σ / (α * c_lo_m)) * (2 * σ / α) *
            (C_ε ^ 2 * (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg +
                shishkinCoarseUpwindLayerDeriv2Const k θ C_reg +
                shishkinTransDeriv2InfConst k α σ C_reg) +
              C_reg + shishkinTransDeriv2InfConst k α σ C_reg) *
            ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
        have hm := mul_le_mul_of_nonneg_right hrt hBm
        have hpre : Real.sqrt (2 * σ / (α * c_lo_m)) * ε * Real.sqrt (Real.log (N : ℝ)) * Bm =
            (|β1| * Real.sqrt (2 * σ / (α * c_lo_m)) * (2 * σ / α)) *
              ((ε ^ 2 * (N : ℝ)⁻¹ * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ)) * Jm) := by
          rw [← hF_eq]; dsimp [Bm]; ring
        have hJm_bd : (ε ^ 2 * (N : ℝ)⁻¹ * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ)) * Jm ≤
            (C_ε ^ 2 * (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg +
                shishkinCoarseUpwindLayerDeriv2Const k θ C_reg +
                shishkinTransDeriv2InfConst k α σ C_reg) +
              C_reg + shishkinTransDeriv2InfConst k α σ C_reg) *
              ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
          have h1' := mul_le_mul_of_nonneg_left (add_le_add hT_tr1 hT_tr2) hCT2_nn
          have h2' := mul_le_mul_of_nonneg_left hT_S hCS2_nn
          have h3' := mul_le_mul_of_nonneg_left hT_E2 hCE2_nn
          have h4' := mul_le_mul_of_nonneg_left hT_pt hC0
          dsimp [Jm]
          calc
            ε ^ 2 * (N : ℝ)⁻¹ * Real.log (N : ℝ) ^ (3 / 2 : ℝ) *
                (shishkinTransDeriv2InfConst k α σ C_reg *
                    (((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k - 1) +
                      (ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ))) ^ 2 * (N : ℝ) ^ (-σ)) +
                  shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg * (N : ℝ) ^ (1 - (k : ℝ)) +
                  shishkinCoarseUpwindLayerDeriv2Const k θ C_reg * (N : ℝ) ^ (2 - σ) +
                  C_reg * (ε ^ 2)⁻¹ * (N : ℝ) ^ (-σ))
              = shishkinTransDeriv2InfConst k α σ C_reg *
                  (ε ^ 2 * (N : ℝ)⁻¹ * Real.log (N : ℝ) ^ (3 / 2 : ℝ) *
                      ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k - 1) +
                    ε ^ 2 * (N : ℝ)⁻¹ * Real.log (N : ℝ) ^ (3 / 2 : ℝ) *
                      ((ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ))) ^ 2 * (N : ℝ) ^ (-σ))) +
                shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg *
                  (ε ^ 2 * (N : ℝ)⁻¹ * Real.log (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 - (k : ℝ))) +
                shishkinCoarseUpwindLayerDeriv2Const k θ C_reg *
                  (ε ^ 2 * (N : ℝ)⁻¹ * Real.log (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (2 - σ)) +
                C_reg * (ε ^ 2 * (N : ℝ)⁻¹ * Real.log (N : ℝ) ^ (3 / 2 : ℝ) *
                  ((ε ^ 2)⁻¹ * (N : ℝ) ^ (-σ))) := by ring
            _ ≤ shishkinTransDeriv2InfConst k α σ C_reg *
                  (C_ε ^ 2 * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) +
                    ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1)) +
                shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg *
                  (C_ε ^ 2 * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1)) +
                shishkinCoarseUpwindLayerDeriv2Const k θ C_reg *
                  (C_ε ^ 2 * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1)) +
                C_reg * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) :=
                add_le_add (add_le_add (add_le_add h1' h2') h3') h4'
            _ = _ := by ring
        exact hm.trans (hpre.le.trans ((mul_le_mul_of_nonneg_left hJm_bd
          (by positivity)).trans_eq (by ring)))
      exact hcs.trans (mul_le_mul_of_nonneg_right hcomb hE_nn)
    have hFine := abs_eps_sum_fine_jump2_le (θ := θ) hN hEven hε hα hγ.le hσ hτ hk2 hc_f
      (Or.inr rfl) β0 hβ0 (fun j hj ↦ by simpa only [Real.rpow_two] using hβ0_fine j hj)
      β1 hdecomp ξ.1
    change |ε * ∑ j ∈ sF, wFun j * nodeJump P ξ.1 j| ≤
        4 * |β1| * (σ / α) * Real.sqrt (2 * σ / (α * c_lo_f)) *
          shishkinFineDeriv2InfConst k α σ C_reg *
          ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + (2 : ℝ) / 2) *
          ddgEnergyNorm P ε γ β0 ξ.1 at hFine
    rw [show (k : ℝ) + (2 : ℝ) / 2 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast] at hFine
    rw [hsplit, superM2Jmp2ConstThm4_def]
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add hCoarse hMid)) hFine)).trans_eq (by ring)

/-- Explicit combined constant for the Theorem 3 `ℳ_2` bound (`lines 860–980`). -/
noncomputable def superM2ConstThm3
    (k : ℕ) (α σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f : ℝ) : ℝ :=
  superM2JmpConst k θ C_reg c_hi +
    superM2AvgConstThm3 k α σ θ C_reg C_ε c_lo_c c_lo_m c_lo_f +
    superM2Jmp2ConstThm3 k α σ θ β1 C_reg C_ε c_lo_c c_lo_m c_lo_f

/-- Unfolded definition of `superM2ConstThm3`. -/
theorem superM2ConstThm3_def
    (k : ℕ) (α σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f : ℝ) :
    superM2ConstThm3 k α σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f =
      superM2JmpConst k θ C_reg c_hi +
        superM2AvgConstThm3 k α σ θ C_reg C_ε c_lo_c c_lo_m c_lo_f +
        superM2Jmp2ConstThm3 k α σ θ β1 C_reg C_ε c_lo_c c_lo_m c_lo_f := by rfl

/-- Full Theorem 3 bound on the diffusive-flux term `ℳ_2` (`\eqref{P-2}`, `lines 860–980`):
`|ε ∑_{j=0}^N ddgDiffusiveFlux P β0 β1 η j * [ξ]_j| ≤ C (N⁻¹ ln N)^{k + 1/2} ‖ξ‖_E`. -/
theorem abs_M2_le_thm3 (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hγ : 0 ≤ γ) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k)
    (hσk : (k + 1 : ℝ) ≤ σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε c_hi c_lo_c c_lo_m c_lo_f : ℝ} (hCε : 0 ≤ C_ε) (hεN : ε * (N : ℝ) ≤ C_ε)
    (hc_hi : 0 ≤ c_hi) (hc_c : 0 < c_lo_c) (hc_m : 0 < c_lo_m) (hc_f : 0 < c_lo_f)
    (β0 : Fin (N + 1) → ℝ) (hβ0 : ∀ j, 0 ≤ β0 j)
    (hβ0_hi : ∀ j : Fin (N / 2), β0 ⟨j.val, by omega⟩ ≤ c_hi * ε⁻¹ * (N : ℝ)⁻¹)
    (hβ0_coarse : ∀ j : Fin (N / 2), c_lo_c * ε⁻¹ * (N : ℝ)⁻¹ ≤ β0 ⟨j.val, by omega⟩)
    (hβ0_mid : c_lo_m ≤ β0 ⟨N / 2, by omega⟩)
    (hβ0_fine : ∀ j : Fin (N + 1), N / 2 < j.val → c_lo_f * (N : ℝ) ≤ β0 j)
    (β1 : ℝ) (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) (ξ : ℝ → ℝ) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let η := (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
      w).1 - w
    |ε * ∑ j : Fin (N + 1), ddgDiffusiveFlux P β0 β1 η j * nodeJump P ξ j| ≤
      superM2ConstThm3 k α σ θ β1 C_reg C_ε c_hi c_lo_c c_lo_m c_lo_f *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) * ddgEnergyNorm P ε γ β0 ξ := by
  intro P η
  have hC0 : 0 ≤ C_reg :=
    (abs_nonneg _).trans (hdecomp.abs_iteratedDeriv_smooth_le (Nat.zero_le _) ⟨le_rfl, zero_le_one⟩)
  have hJmpConst_nn : 0 ≤ superM2JmpConst k θ C_reg c_hi := by
    rw [superM2JmpConst_def, shishkinCoarseUpwindInfConst_def]
    have := (upwindBiasedErrInfConst0_pos k hθ₁ hθ₂).le
    have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; positivity
  have hN_rate := rpow_neg_le_inv_mul_log_rpow hN (s := (k : ℝ) + 1 / 2) (by positivity)
  have hJmp := (abs_M2_jump_le (r := 1) hN hEven hε hα hγ hσ hτ hk hσk hθ₁ hθ₂ hc_hi β0 hβ0
    (fun j ↦ by simpa [Real.rpow_neg_one] using hβ0_hi j) hdecomp ξ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_rate hJmpConst_nn)
        (ddgEnergyNorm_nonneg P ε γ β0 ξ))
  have hAvg := abs_M2_avgDeriv_le_thm3 hN hEven hε hα hγ hσ hτ hk hσk hθ₁ hθ₂ hCε hεN
    hc_c hc_m hc_f β0 hβ0 hβ0_coarse hβ0_mid hβ0_fine hdecomp ξ
  have hJmp2 := abs_M2_jump2_le_thm3 hN hEven hε hα hγ hσ hτ hk hσk hθ₁ hθ₂ hCε hεN
    hc_c hc_m hc_f β0 hβ0 hβ0_coarse hβ0_mid hβ0_fine β1 hdecomp ξ
  change |ε * ∑ j : Fin (N + 1), (β0 j / P.minStep j) * nodeJump P η j * nodeJump P ξ j| ≤
      superM2JmpConst k θ C_reg c_hi * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) *
        ddgEnergyNorm P ε γ β0 ξ at hJmp
  change |ε * ∑ j : Fin (N + 1), nodeAvg P (deriv η) j * nodeJump P ξ j| ≤
      superM2AvgConstThm3 k α σ θ C_reg C_ε c_lo_c c_lo_m c_lo_f *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) * ddgEnergyNorm P ε γ β0 ξ at hAvg
  change |ε * ∑ j : Fin (N + 1),
        (if 0 < j.val ∧ j.val < N then β1 * P.minStep j * nodeJump P (deriv (deriv η)) j else 0) *
          nodeJump P ξ j| ≤
      superM2Jmp2ConstThm3 k α σ θ β1 C_reg C_ε c_lo_c c_lo_m c_lo_f *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) * ddgEnergyNorm P ε γ β0 ξ at hJmp2
  rw [ddgFluxTerm_eq_three_sum, superM2ConstThm3_def]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add hJmp hAvg)) hJmp2)).trans_eq (by ring)

/-- Explicit combined constant for the Theorem 4 `ℳ_2` bound (`lines 1272–1288`). -/
noncomputable def superM2ConstThm4
    (k : ℕ) (α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f : ℝ) : ℝ :=
  superM2JmpConst k θ C_reg c_hi +
    superM2AvgConstThm4 k α γ σ θ C_reg C_ε c_lo_m c_lo_f +
    superM2Jmp2ConstThm4 k α γ σ θ β1 C_reg C_ε c_lo_m c_lo_f

/-- Unfolded definition of `superM2ConstThm4`. -/
theorem superM2ConstThm4_def
    (k : ℕ) (α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f : ℝ) :
    superM2ConstThm4 k α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f =
      superM2JmpConst k θ C_reg c_hi +
        superM2AvgConstThm4 k α γ σ θ C_reg C_ε c_lo_m c_lo_f +
        superM2Jmp2ConstThm4 k α γ σ θ β1 C_reg C_ε c_lo_m c_lo_f := by rfl

/-- Full Theorem 4 bound on the diffusive-flux term `ℳ_2` (`lines 1272–1288`):
`|ε ∑_{j=0}^N ddgDiffusiveFlux P β0 β1 η j * [ξ]_j| ≤ C (N⁻¹ ln N)^{k + 1} ‖ξ‖_E`. -/
theorem abs_M2_le_thm4 (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hγ : 0 < γ) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k)
    (hσk : (k + 2 : ℝ) ≤ σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε c_hi c_lo_m c_lo_f : ℝ} (hCε : 0 ≤ C_ε) (hεN2 : ε * (N : ℝ) ^ 2 ≤ C_ε)
    (hc_hi : 0 ≤ c_hi) (hc_m : 0 < c_lo_m) (hc_f : 0 < c_lo_f)
    (β0 : Fin (N + 1) → ℝ) (hβ0 : ∀ j, 0 ≤ β0 j)
    (hβ0_hi : ∀ j : Fin (N / 2), β0 ⟨j.val, by omega⟩ ≤ c_hi * ε⁻¹ * ((N : ℝ) ^ 2)⁻¹)
    (hβ0_mid : c_lo_m * (N : ℝ)⁻¹ ≤ β0 ⟨N / 2, by omega⟩)
    (hβ0_fine : ∀ j : Fin (N + 1), N / 2 < j.val → c_lo_f * (N : ℝ) ^ 2 ≤ β0 j)
    (β1 : ℝ) (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    (ξ : dgSpace (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let η := (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
      w).1 - w
    |ε * ∑ j : Fin (N + 1), ddgDiffusiveFlux P β0 β1 η j * nodeJump P ξ.1 j| ≤
      superM2ConstThm4 k α γ σ θ β1 C_reg C_ε c_hi c_lo_m c_lo_f *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) * ddgEnergyNorm P ε γ β0 ξ.1 := by
  intro P η
  have hp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hC0 : 0 ≤ C_reg :=
    (abs_nonneg _).trans (hdecomp.abs_iteratedDeriv_smooth_le (Nat.zero_le _) ⟨le_rfl, zero_le_one⟩)
  have hJmpConst_nn : 0 ≤ superM2JmpConst k θ C_reg c_hi := by
    rw [superM2JmpConst_def, shishkinCoarseUpwindInfConst_def]
    have := (upwindBiasedErrInfConst0_pos k hθ₁ hθ₂).le
    have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; positivity
  have hN_rate : (N : ℝ) ^ (-((k : ℝ) + (2 : ℝ) / 2)) ≤
      ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
    have := rpow_neg_le_inv_mul_log_rpow hN (s := (k : ℝ) + 1) (by positivity)
    rwa [show ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1) =
      ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) by norm_cast,
      show -((k : ℝ) + 1) = -((k : ℝ) + (2 : ℝ) / 2) by ring] at this
  have hJmp := (abs_M2_jump_le (r := 2) hN hEven hε hα hγ.le hσ hτ hk (by linarith only [hσk])
    hθ₁ hθ₂ hc_hi β0 hβ0 (fun j ↦ by
      refine (hβ0_hi j).trans_eq ?_
      rw [Real.rpow_neg hp.le, Real.rpow_two]) hdecomp ξ.1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_rate hJmpConst_nn)
        (ddgEnergyNorm_nonneg P ε γ β0 ξ.1))
  have hAvg := abs_M2_avgDeriv_le_thm4 hN hEven hε hα hγ hσ hτ hk hσk hθ₁ hθ₂ hCε hεN2
    hc_m hc_f β0 hβ0 hβ0_mid hβ0_fine hdecomp ξ
  have hJmp2 := abs_M2_jump2_le_thm4 hN hEven hε hα hγ hσ hτ hk hσk hθ₁ hθ₂ hCε hεN2
    hc_m hc_f β0 hβ0 hβ0_mid hβ0_fine β1 hdecomp ξ
  change |ε * ∑ j : Fin (N + 1), (β0 j / P.minStep j) * nodeJump P η j * nodeJump P ξ.1 j| ≤
      superM2JmpConst k θ C_reg c_hi * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) *
        ddgEnergyNorm P ε γ β0 ξ.1 at hJmp
  change |ε * ∑ j : Fin (N + 1), nodeAvg P (deriv η) j * nodeJump P ξ.1 j| ≤
      superM2AvgConstThm4 k α γ σ θ C_reg C_ε c_lo_m c_lo_f *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) * ddgEnergyNorm P ε γ β0 ξ.1 at hAvg
  change |ε * ∑ j : Fin (N + 1),
        (if 0 < j.val ∧ j.val < N then β1 * P.minStep j * nodeJump P (deriv (deriv η)) j else 0) *
          nodeJump P ξ.1 j| ≤
      superM2Jmp2ConstThm4 k α γ σ θ β1 C_reg C_ε c_lo_m c_lo_f *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) * ddgEnergyNorm P ε γ β0 ξ.1 at hJmp2
  rw [ddgFluxTerm_eq_three_sum, superM2ConstThm4_def]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add hJmp hAvg)) hJmp2)).trans_eq (by ring)

end M2Thm3AndThm4

end Papers.arxiv_2402_08912
