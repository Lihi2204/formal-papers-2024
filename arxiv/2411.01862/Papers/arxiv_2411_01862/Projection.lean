

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josefa Caballero, Hanna
   Okrasińska-Płociniczak, Łukasz Płociniczak, Kishin Sadarangani, "Collocation method for a
   functional equation arising in behavioral sciences", arXiv:2411.01862,
   https://arxiv.org/abs/2411.01862, DOI: https://doi.org/10.1016/j.cam.2024.116343. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.PiecewiseLinear
public import Papers.arxiv_2411_01862.Defs

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.Analysis.Convex.Lipschitz

/-!
# Piecewise-Linear Interpolation Projection on `H_0^1[0, 1]`

Formalizes the piecewise-linear nodal interpolation projection `P_h` on the uniform mesh
`x_i = i / n` (`0 ≤ i ≤ n`, `h = 1 / n`) of `[0, 1]` in the Lipschitz space `H_0^1[0, 1]`:

1. **Projection operator `p1Interp01 : H01Icc →L[ℝ] H01Icc`**: Lipschitz stability
   `lipNorm (P_h v) ≤ lipNorm v` glued across the `n` mesh cells via
   `Convex.lipschitzOnWith_of_finite_closed_cover`, nodal exactness, cell-wise `AffineMap.lineMap`
   formula, and idempotence `P_h ∘ P_h = P_h`.
2. **Operator norm `‖P_h‖`**: `‖p1Interp01 n _‖ ≤ 1` for all `n ≥ 1`, degeneracy
   `p1Interp01 1 _ = 0` (`‖p1Interp01 1 _‖ = 0`) when there are no interior nodes, and
   `‖p1Interp01 n _‖ = 1` for all `n ≥ 2` witnessed by an interior hat basis function.
3. **Uniform and `C^2` error bounds**: uniform `O(1 / n)` estimate
   `|v x - P_h v x| ≤ ‖v‖ / (2 * n) ≤ 2 * ‖v‖ / n` and linear `C^2` Lipschitz-norm rate
   `‖v - P_h v‖ ≤ M / n` when `|v''| ≤ M` on `(0, 1)`.
4. **Counterexample and sharp `C^1` repair**: `sawtoothFun ∈ H_0^1[0, 1]` with slope jump
   at `1 / √2` satisfies `1 / 2 ≤ ‖sawtoothFun - P_h sawtoothFun‖` for every `n ≥ 1`, refuting
   general `H_0^1[0, 1]` convergence in the Lipschitz norm; convergence is restored for every
   `v ∈ H_0^1[0, 1]` with `v ∈ C^1[0, 1]`.

## Main declarations

* `Papers.arxiv_2411_01862.p1Node01`, `Papers.arxiv_2411_01862.coe_p1Node01`,
  `Papers.arxiv_2411_01862.p1Node01_zero`, `Papers.arxiv_2411_01862.p1Node01_last`: uniform grid
  nodes in `Icc01`.
* `Papers.arxiv_2411_01862.lipNorm_p1InterpCLM_le`: `lipNorm` contraction property of
  `FiniteElement.p1InterpCLM` on `H1Icc`.
* `Papers.arxiv_2411_01862.p1Interp01`, `Papers.arxiv_2411_01862.p1Interp01_toContinuousMap`,
  `Papers.arxiv_2411_01862.p1Interp01_apply_node`, `Papers.arxiv_2411_01862.p1Interp01_eq_lineMap`,
  `Papers.arxiv_2411_01862.p1Interp01_comp_self`, `Papers.arxiv_2411_01862.p1Interp01_p1Interp01`:
  continuous linear projection `H01Icc →L[ℝ] H01Icc`.
* `Papers.arxiv_2411_01862.opNorm_p1Interp01_le`, `Papers.arxiv_2411_01862.p1Interp01_one_eq_zero`,
  `Papers.arxiv_2411_01862.opNorm_p1Interp01_one`,
  `Papers.arxiv_2411_01862.opNorm_p1Interp01_eq_one`: operator norm boundary behavior (`0` for
  `n = 1`, `1` for `n ≥ 2`).
* `Papers.arxiv_2411_01862.abs_sub_p1Interp01_le`,
  `Papers.arxiv_2411_01862.norm_sub_p1Interp01_le_of_contDiffOn`:
  uniform `O(1 / n)` bound and `C^2` Lipschitz-norm error bound `‖v - P_h v‖ ≤ M / n`.
* `Papers.arxiv_2411_01862.sawtoothFun`,
  `Papers.arxiv_2411_01862.not_tendsto_p1Interp01_of_sawtooth`:
  counterexample to `lim_{h → 0} ‖v - P_h v‖ = 0` on general `H_0^1[0, 1]`.
* `Papers.arxiv_2411_01862.tendsto_p1Interp01_of_contDiffOn`: sharp `C^1[0, 1]` convergence
  repair.

## Source correspondence

`collocation_clean2.tex`, Section 3: Lemma 1 and Eqs. (11)–(12).
-/

@[expose] public section

open scoped NNReal Topology

namespace Papers.arxiv_2411_01862

/-! ### Uniform grid on `[0, 1]` and Lipschitz stability -/

/-- The `i`-th uniform grid node `(i : ℝ) / n` in `Icc01` for `0 < n` and `i : Fin (n + 1)`. -/
noncomputable def p1Node01 (n : ℕ) (hn : 0 < n) (i : Fin (n + 1)) : Icc01 :=
  FiniteElement.p1Node 0 1 zero_lt_one n hn i

/-- Definitional formula for `p1Node01`. -/
theorem p1Node01_def (n : ℕ) (hn : 0 < n) (i : Fin (n + 1)) :
    p1Node01 n hn i = FiniteElement.p1Node 0 1 zero_lt_one n hn i := rfl

@[simp]
theorem coe_p1Node01 (n : ℕ) (hn : 0 < n) (i : Fin (n + 1)) :
    (p1Node01 n hn i : ℝ) = (i : ℝ) / n := by
  rw [p1Node01_def, FiniteElement.coe_p1Node, zero_add, sub_zero, mul_one_div]

@[simp]
theorem p1Node01_zero (n : ℕ) (hn : 0 < n) : p1Node01 n hn 0 = pt0 := by
  ext; simp [coe_pt0]

@[simp]
theorem p1Node01_last (n : ℕ) (hn : 0 < n) : p1Node01 n hn (Fin.last n) = pt1 := by
  ext
  rw [p1Node01_def, FiniteElement.coe_p1Node_last, coe_pt1]

/-- Consecutive uniform grid nodes on `[0, 1]` differ by `1 / n`. -/
theorem p1Node01_succ_sub_castSucc (n : ℕ) (hn : 0 < n) (k : Fin n) :
    (p1Node01 n hn k.succ : ℝ) - (p1Node01 n hn k.castSucc : ℝ) = 1 / n := by
  rw [p1Node01_def, p1Node01_def, FiniteElement.coe_p1Node_succ_sub_castSucc,
    FiniteElement.p1Step_def, sub_zero]

/-- Strict monotonicity of `p1Node01`. -/
theorem strictMono_p1Node01 (n : ℕ) (hn : 0 < n) : StrictMono (p1Node01 n hn) :=
  FiniteElement.strictMono_p1Node 0 1 zero_lt_one n hn

private lemma p1Step01_eq (n : ℕ) : FiniteElement.p1Step 0 1 n = 1 / n := by
  rw [FiniteElement.p1Step_def, sub_zero]

/-- Global Lipschitz witness for uniform `P₁` nodal interpolation on `H1Icc`. -/
theorem lipschitzWith_p1InterpCLM (n : ℕ) (hn : 0 < n) (v : H1Icc) :
    LipschitzWith (lipNorm v).toNNReal
      (FiniteElement.p1InterpCLM 0 1 zero_lt_one n hn v.toContinuousMap) := by
  let P := FiniteElement.p1InterpCLM 0 1 zero_lt_one n hn v.toContinuousMap
  let f : ℝ → ℝ := extendIcc P
  let C : Fin n → Set ℝ := fun k ↦
    Set.Icc (p1Node01 n hn k.castSucc : ℝ) (p1Node01 n hn k.succ : ℝ)
  have hC_closed : ∀ k : Fin n, IsClosed (C k) := fun _ ↦ isClosed_Icc
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ ⋃ k : Fin n, C k := fun x hx ↦ by
    obtain ⟨k, hk1, hk2⟩ := FiniteElement.exists_cell_of_mem_Icc 0 1 zero_lt_one n hn ⟨x, hx⟩
    exact Set.mem_iUnion.mpr ⟨k, hk1, hk2⟩
  have hcell : ∀ k : Fin n,
      LipschitzOnWith (lipNorm v).toNNReal f (Set.Icc (0 : ℝ) 1 ∩ C k) := by
    intro k
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (lipNorm_nonneg v)]
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := hx.1
    have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := hy.1
    let x' : Icc01 := ⟨x, hx_mem⟩
    let y' : Icc01 := ⟨y, hy_mem⟩
    let xk := p1Node01 n hn k.castSucc
    let xk1 := p1Node01 n hn k.succ
    have hfx : f x = P x' := extendIcc_of_mem P hx_mem
    have hfy : f y = P y' := extendIcc_of_mem P hy_mem
    have hPx : P x' = AffineMap.lineMap (v.toContinuousMap xk) (v.toContinuousMap xk1)
        ((x - (xk : ℝ)) / FiniteElement.p1Step 0 1 n) :=
      FiniteElement.p1InterpCLM_eq_lineMap 0 1 zero_lt_one n hn v.toContinuousMap k hx.2.1 hx.2.2
    have hPy : P y' = AffineMap.lineMap (v.toContinuousMap xk) (v.toContinuousMap xk1)
        ((y - (xk : ℝ)) / FiniteElement.p1Step 0 1 n) :=
      FiniteElement.p1InterpCLM_eq_lineMap 0 1 zero_lt_one n hn v.toContinuousMap k hy.2.1 hy.2.2
    have hh_pos : 0 < FiniteElement.p1Step 0 1 n := FiniteElement.p1Step_pos zero_lt_one hn
    have hdiff : f x - f y =
        (v xk1 - v xk) / FiniteElement.p1Step 0 1 n * (x - y) := by
      rw [hfx, hfy, hPx, hPy, H1Icc.toContinuousMap_apply, H1Icc.toContinuousMap_apply,
        AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
      ring
    have hstep : dist xk1 xk = FiniteElement.p1Step 0 1 n := by
      simp only [xk1, xk, Subtype.dist_eq, Real.dist_eq, p1Node01_def,
        FiniteElement.coe_p1Node_succ_sub_castSucc, abs_of_pos hh_pos]
    have hslope : |v xk1 - v xk| / FiniteElement.p1Step 0 1 n ≤ lipNorm v := by
      rw [div_le_iff₀ hh_pos, ← hstep]
      exact abs_sub_le_lipNorm_mul_dist v.lip xk1 xk
    rw [hdiff, abs_mul, abs_div, abs_of_pos hh_pos]
    exact mul_le_mul_of_nonneg_right hslope (abs_nonneg (x - y))
  have hglobal : LipschitzOnWith (lipNorm v).toNNReal f (Set.Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_finite_closed_cover C hC_closed hcover hcell
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hd := hglobal.dist_le_mul (x : ℝ) x.2 (y : ℝ) y.2
  simpa only [f, extendIcc_coe, Subtype.dist_eq] using hd

/-- Global Lipschitz seminorm non-expansiveness of uniform `P₁` nodal interpolation on `H1Icc`:
`lipNorm (FiniteElement.p1InterpCLM 0 1 zero_lt_one n hn v.toContinuousMap) ≤ lipNorm v`. -/
theorem lipNorm_p1InterpCLM_le (n : ℕ) (hn : 0 < n) (v : H1Icc) :
    lipNorm (FiniteElement.p1InterpCLM 0 1 zero_lt_one n hn v.toContinuousMap) ≤ lipNorm v := by
  refine lipNorm_le_of_abs_sub_le (lipNorm_nonneg v) fun x y ↦ ?_
  have hd := (lipschitzWith_p1InterpCLM n hn v).dist_le_mul x y
  rwa [Real.dist_eq, Real.coe_toNNReal _ (lipNorm_nonneg v)] at hd

/-! ### Piecewise-linear projection `p1Interp01` on `H_0^1[0, 1]` -/

/-- Piecewise-linear nodal interpolation projection `P_h : H_0^1[0, 1] →L[ℝ] H_0^1[0, 1]`
on the uniform grid `x_i = i / n` (`0 ≤ i ≤ n`). -/
noncomputable def p1Interp01 (n : ℕ) (hn : 0 < n) : H01Icc →L[ℝ] H01Icc :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        let Pv := FiniteElement.p1InterpCLM 0 1 zero_lt_one n hn v.toContinuousMap
        { toH1 := ⟨Pv, ⟨(lipNorm v.toH1).toNNReal, lipschitzWith_p1InterpCLM n hn v.toH1⟩⟩
          map_pt0 := by
            change Pv pt0 = 0
            rw [← p1Node01_zero n hn, p1Node01_def, FiniteElement.p1InterpCLM_apply_node,
              H01Icc.toContinuousMap_apply, ← p1Node01_def, p1Node01_zero, H01Icc.apply_pt0]
          map_pt1 := by
            change Pv pt1 = 0
            rw [← p1Node01_last n hn, p1Node01_def, FiniteElement.p1InterpCLM_apply_node,
              H01Icc.toContinuousMap_apply, ← p1Node01_def, p1Node01_last, H01Icc.apply_pt1] }
      map_add' := fun u v ↦ H01Icc.ext fun x ↦ by
        change FiniteElement.p1InterpCLM 0 1 zero_lt_one n hn (u + v).toContinuousMap x =
          FiniteElement.p1InterpCLM 0 1 zero_lt_one n hn u.toContinuousMap x +
            FiniteElement.p1InterpCLM 0 1 zero_lt_one n hn v.toContinuousMap x
        have hmap : (u + v).toContinuousMap = u.toContinuousMap + v.toContinuousMap := by
          ext y; simp [H01Icc.toContinuousMap_apply]
        rw [hmap, map_add, ContinuousMap.add_apply]
      map_smul' := fun a v ↦ H01Icc.ext fun x ↦ by
        change FiniteElement.p1InterpCLM 0 1 zero_lt_one n hn (a • v).toContinuousMap x =
          a * FiniteElement.p1InterpCLM 0 1 zero_lt_one n hn v.toContinuousMap x
        have hmap : (a • v).toContinuousMap = a • v.toContinuousMap := by
          ext y; simp [H01Icc.toContinuousMap_apply]
        rw [hmap, map_smul, ContinuousMap.smul_apply, smul_eq_mul] }
    1
    fun v ↦ by
      rw [one_mul, H01Icc.norm_def, H01Icc.norm_def]
      exact lipNorm_p1InterpCLM_le n hn v.toH1

/-- Underlying `C([0, 1], ℝ)` formula for `p1Interp01`. -/
@[simp]
theorem p1Interp01_toContinuousMap (n : ℕ) (hn : 0 < n) (v : H01Icc) :
    (p1Interp01 n hn v).toContinuousMap =
      FiniteElement.p1InterpCLM 0 1 zero_lt_one n hn v.toContinuousMap := rfl

/-- Pointwise evaluation formula for `p1Interp01`. -/
theorem p1Interp01_apply (n : ℕ) (hn : 0 < n) (v : H01Icc) (x : Icc01) :
    p1Interp01 n hn v x =
      FiniteElement.p1InterpCLM 0 1 zero_lt_one n hn v.toContinuousMap x := rfl

/-- Nodal interpolation identity `p1Interp01 n hn v (p1Node01 n hn i) = v (p1Node01 n hn i)`. -/
@[simp]
theorem p1Interp01_apply_node (n : ℕ) (hn : 0 < n) (v : H01Icc) (i : Fin (n + 1)) :
    p1Interp01 n hn v (p1Node01 n hn i) = v (p1Node01 n hn i) := by
  rw [p1Interp01_apply, p1Node01_def, FiniteElement.p1InterpCLM_apply_node,
    H01Icc.toContinuousMap_apply]

/-- Cell-wise `AffineMap.lineMap` formula for `p1Interp01` on `[x_k, x_{k+1}]`. -/
theorem p1Interp01_eq_lineMap (n : ℕ) (hn : 0 < n) (v : H01Icc) (k : Fin n) {x : Icc01}
    (hx1 : (p1Node01 n hn k.castSucc : ℝ) ≤ (x : ℝ))
    (hx2 : (x : ℝ) ≤ (p1Node01 n hn k.succ : ℝ)) :
    p1Interp01 n hn v x =
      AffineMap.lineMap (v (p1Node01 n hn k.castSucc)) (v (p1Node01 n hn k.succ))
        (((x : ℝ) - (p1Node01 n hn k.castSucc : ℝ)) * n) := by
  rw [p1Interp01_apply, FiniteElement.p1InterpCLM_eq_lineMap 0 1 zero_lt_one n hn
    v.toContinuousMap k hx1 hx2, p1Step01_eq, div_eq_mul_inv, one_div, inv_inv, p1Node01_def,
    p1Node01_def, H01Icc.toContinuousMap_apply, H01Icc.toContinuousMap_apply]

/-- Explicit cell-wise formula on `[x_k, x_{k+1}]`:
`P_h v(x) = n * ((x - x_k) * v(x_{k+1}) + (x_{k+1} - x) * v(x_k))`. -/
theorem p1Interp01_eq_cell_formula (n : ℕ) (hn : 0 < n) (v : H01Icc) (k : Fin n) {x : Icc01}
    (hx1 : (p1Node01 n hn k.castSucc : ℝ) ≤ (x : ℝ))
    (hx2 : (x : ℝ) ≤ (p1Node01 n hn k.succ : ℝ)) :
    p1Interp01 n hn v x =
      (n : ℝ) * (((x : ℝ) - (p1Node01 n hn k.castSucc : ℝ)) * v (p1Node01 n hn k.succ) +
        ((p1Node01 n hn k.succ : ℝ) - (x : ℝ)) * v (p1Node01 n hn k.castSucc)) := by
  rw [p1Interp01_eq_lineMap n hn v k hx1 hx2, AffineMap.lineMap_apply_module, smul_eq_mul,
    smul_eq_mul]
  have hstep : (p1Node01 n hn k.succ : ℝ) - (p1Node01 n hn k.castSucc : ℝ) = 1 / n :=
    p1Node01_succ_sub_castSucc n hn k
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1sub : 1 - ((x : ℝ) - (p1Node01 n hn k.castSucc : ℝ)) * n =
      ((p1Node01 n hn k.succ : ℝ) - (x : ℝ)) * n := by
    have hmul : ((p1Node01 n hn k.succ : ℝ) - (p1Node01 n hn k.castSucc : ℝ)) * n = 1 := by
      rw [hstep, one_div_mul_cancel hn0]
    linarith
  rw [h1sub]
  ring

/-- Idempotence `P_h ∘ P_h = P_h` as continuous linear operators on `H01Icc`. -/
theorem p1Interp01_comp_self (n : ℕ) (hn : 0 < n) :
    (p1Interp01 n hn).comp (p1Interp01 n hn) = p1Interp01 n hn := by
  ext v x
  change p1Interp01 n hn (p1Interp01 n hn v) x = p1Interp01 n hn v x
  rw [p1Interp01_apply, p1Interp01_apply, p1Interp01_toContinuousMap]
  have h := DFunLike.congr_fun
    (DFunLike.congr_fun (FiniteElement.p1InterpCLM_comp_self 0 1 zero_lt_one n hn)
      v.toContinuousMap) x
  simpa only [ContinuousLinearMap.comp_apply] using h

/-- Pointwise idempotence `p1Interp01 n hn (p1Interp01 n hn v) = p1Interp01 n hn v`. -/
@[simp]
theorem p1Interp01_p1Interp01 (n : ℕ) (hn : 0 < n) (v : H01Icc) :
    p1Interp01 n hn (p1Interp01 n hn v) = p1Interp01 n hn v :=
  DFunLike.congr_fun (p1Interp01_comp_self n hn) v

/-! ### Operator norm `‖P_h‖` (`n = 1` vs `n ≥ 2`) -/

/-- Upper operator norm bound `‖p1Interp01 n hn‖ ≤ 1`. -/
theorem opNorm_p1Interp01_le (n : ℕ) (hn : 0 < n) : ‖p1Interp01 n hn‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Norm non-expansiveness `‖p1Interp01 n hn v‖ ≤ ‖v‖` on `H01Icc`. -/
theorem norm_p1Interp01_le (n : ℕ) (hn : 0 < n) (v : H01Icc) :
    ‖p1Interp01 n hn v‖ ≤ ‖v‖ := by
  rw [H01Icc.norm_def, H01Icc.norm_def,
    show (p1Interp01 n hn v : Icc01 → ℝ) =
      FiniteElement.p1InterpCLM 0 1 zero_lt_one n hn v.toContinuousMap from rfl]
  exact lipNorm_p1InterpCLM_le n hn v.toH1

/-- At `n = 1` (`h = 1`), the interior grid is empty so `p1Interp01 1 _ = 0`. -/
theorem p1Interp01_one_eq_zero : p1Interp01 1 Nat.one_pos = 0 := by
  ext v x
  rw [zero_apply, H01Icc.zero_apply, p1Interp01_apply,
    FiniteElement.p1InterpCLM_apply_eval, Finset.sum_eq_zero]
  intro i _
  have hval : v.toContinuousMap (FiniteElement.p1Node 0 1 zero_lt_one 1 Nat.one_pos i) = 0 := by
    rw [H01Icc.toContinuousMap_apply, ← p1Node01_def]
    rcases eq_or_ne i 0 with rfl | hne
    · rw [p1Node01_zero, H01Icc.apply_pt0]
    · have hne' : i.val ≠ 0 := Fin.val_ne_of_ne hne
      rw [show i = Fin.last 1 from Fin.ext (by simp; omega),
        p1Node01_last, H01Icc.apply_pt1]
  rw [hval, zero_mul]

/-- At `n = 1` (`h = 1`), the operator norm satisfies `‖p1Interp01 1 _‖ = 0`. -/
theorem opNorm_p1Interp01_one : ‖p1Interp01 1 Nat.one_pos‖ = 0 := by
  rw [p1Interp01_one_eq_zero, norm_zero]

/-- Interior hat basis function `FiniteElement.p1HatFun 0 1 zero_lt_one n hn i` (`0 < i < n`)
as an element of `H01Icc`. -/
noncomputable def p1Hat01Fun (n : ℕ) (hn : 0 < n) (i : Fin (n + 1)) (hi0 : 0 < i.val)
    (hin : i.val < n) : H01Icc :=
  let φ := FiniteElement.p1HatFun 0 1 zero_lt_one n hn i
  have hLip : LipschitzWith n φ := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, FiniteElement.p1HatFun_apply, FiniteElement.p1HatFun_apply, p1Step01_eq,
      NNReal.coe_natCast]
    set a := 1 - |(x : ℝ) - (FiniteElement.p1Node 0 1 zero_lt_one n hn i : ℝ)| / (1 / (n : ℝ))
    set b := 1 - |(y : ℝ) - (FiniteElement.p1Node 0 1 zero_lt_one n hn i : ℝ)| / (1 / (n : ℝ))
    have hmax : |max 0 a - max 0 b| ≤ |a - b| := by
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · simp [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
        exact le_trans (by linarith) (le_abs_self (a - b))
      · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
        exact le_trans (by linarith) (neg_le_abs (a - b))
      · simp [max_eq_left ha, max_eq_left hb]
    have hab : |a - b| ≤ (n : ℝ) * dist x y := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [show a - b = (|(y : ℝ) - (FiniteElement.p1Node 0 1 zero_lt_one n hn i : ℝ)| -
          |(x : ℝ) - (FiniteElement.p1Node 0 1 zero_lt_one n hn i : ℝ)|) * n by
        dsimp only [a, b]; field_simp [hn0]; ring]
      rw [abs_mul, abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n), mul_comm _ (n : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
      calc |(|(y : ℝ) - (FiniteElement.p1Node 0 1 zero_lt_one n hn i : ℝ)| -
              |(x : ℝ) - (FiniteElement.p1Node 0 1 zero_lt_one n hn i : ℝ)|)|
          ≤ |((y : ℝ) - (FiniteElement.p1Node 0 1 zero_lt_one n hn i : ℝ)) -
              ((x : ℝ) - (FiniteElement.p1Node 0 1 zero_lt_one n hn i : ℝ))| :=
            abs_abs_sub_abs_le _ _
        _ = dist x y := by
            rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
            congr 1; ring
    exact hmax.trans hab
  { toH1 := ⟨φ, ⟨n, hLip⟩⟩
    map_pt0 := by
      have h0ne : (0 : Fin (n + 1)) ≠ i := fun heq ↦ by
        have hv : (0 : ℕ) = i.val := congrArg Fin.val heq
        omega
      change φ pt0 = 0
      rw [← p1Node01_zero n hn, p1Node01_def]
      exact (FiniteElement.isCardinalLagrangeBasis_p1HatFun 0 1 zero_lt_one n hn).2 0 i h0ne
    map_pt1 := by
      have hlast_ne : Fin.last n ≠ i := fun heq ↦ by
        have hv : n = i.val := by simpa [Fin.val_last] using congrArg Fin.val heq
        omega
      change φ pt1 = 0
      rw [← p1Node01_last n hn, p1Node01_def]
      exact (FiniteElement.isCardinalLagrangeBasis_p1HatFun 0 1 zero_lt_one n hn).2
        (Fin.last n) i hlast_ne }

/-- Pointwise evaluation formula for `p1Hat01Fun`. -/
theorem p1Hat01Fun_apply (n : ℕ) (hn : 0 < n) (i : Fin (n + 1)) (hi0 : 0 < i.val)
    (hin : i.val < n) (x : Icc01) :
    p1Hat01Fun n hn i hi0 hin x = FiniteElement.p1HatFun 0 1 zero_lt_one n hn i x := rfl

/-- `p1Hat01Fun` is nonzero in `H01Icc`. -/
theorem p1Hat01Fun_ne_zero (n : ℕ) (hn : 0 < n) (i : Fin (n + 1)) (hi0 : 0 < i.val)
    (hin : i.val < n) : p1Hat01Fun n hn i hi0 hin ≠ 0 := by
  intro h0
  have hval := congrArg (fun u : H01Icc ↦ u (p1Node01 n hn i)) h0
  rw [p1Hat01Fun_apply, p1Node01_def,
    (FiniteElement.isCardinalLagrangeBasis_p1HatFun 0 1 zero_lt_one n hn).1 i,
    H01Icc.zero_apply] at hval
  exact one_ne_zero hval

/-- `p1Interp01` fixes every interior hat function `p1Hat01Fun`. -/
theorem p1Interp01_p1Hat01Fun (n : ℕ) (hn : 0 < n) (i : Fin (n + 1)) (hi0 : 0 < i.val)
    (hin : i.val < n) :
    p1Interp01 n hn (p1Hat01Fun n hn i hi0 hin) = p1Hat01Fun n hn i hi0 hin := by
  ext x
  rw [p1Interp01_apply, FiniteElement.p1InterpCLM_apply_eval, p1Hat01Fun_apply]
  have hlag := FiniteElement.isCardinalLagrangeBasis_p1HatFun 0 1 zero_lt_one n hn
  rw [Finset.sum_eq_single i]
  · rw [H01Icc.toContinuousMap_apply, p1Hat01Fun_apply, hlag.1 i, one_mul]
  · intro j _ hji
    rw [H01Icc.toContinuousMap_apply, p1Hat01Fun_apply, hlag.2 j i hji, zero_mul]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- For every `n ≥ 2`, the projection operator norm is `‖p1Interp01 n _‖ = 1`. -/
theorem opNorm_p1Interp01_eq_one {n : ℕ} (hn : 2 ≤ n) :
    ‖p1Interp01 n (by omega)‖ = 1 := by
  have hn_pos : 0 < n := by omega
  refine le_antisymm (opNorm_p1Interp01_le n hn_pos) ?_
  let i : Fin (n + 1) := ⟨1, by omega⟩
  let φ := p1Hat01Fun n hn_pos i (by simp [i]) (by simp [i]; omega)
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr (p1Hat01Fun_ne_zero n hn_pos i _ _)
  have hle := ContinuousLinearMap.le_opNorm (p1Interp01 n hn_pos) φ
  rw [p1Interp01_p1Hat01Fun] at hle
  nlinarith

/-! ### Uniform and `C^2` error bounds -/

/-- Sharp uniform pointwise error bound `|v x - p1Interp01 n hn v x| ≤ ‖v‖ / (2 * n)` for
`v ∈ H_0^1[0, 1]`. -/
theorem abs_sub_p1Interp01_le_half (n : ℕ) (hn : 0 < n) (v : H01Icc) (x : Icc01) :
    |v x - p1Interp01 n hn v x| ≤ ‖v‖ / (2 * n) := by
  obtain ⟨k, hx1, hx2⟩ := FiniteElement.exists_cell_of_mem_Icc 0 1 zero_lt_one n hn x
  rw [← p1Node01_def] at hx1 hx2
  let xk := p1Node01 n hn k.castSucc
  let xk1 := p1Node01 n hn k.succ
  let θ : ℝ := ((x : ℝ) - (xk : ℝ)) * n
  have hstep : (xk1 : ℝ) - (xk : ℝ) = 1 / n := p1Node01_succ_sub_castSucc n hn k
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1sub : 1 - θ = ((xk1 : ℝ) - (x : ℝ)) * n := by
    have hmul : ((xk1 : ℝ) - (xk : ℝ)) * n = 1 := by
      rw [hstep, one_div_mul_cancel hn_pos.ne']
    simp only [θ]
    linarith
  have hθ0 : 0 ≤ θ := mul_nonneg (sub_nonneg.mpr hx1) hn_pos.le
  have h1θ0 : 0 ≤ 1 - θ := by
    rw [h1sub]
    exact mul_nonneg (sub_nonneg.mpr hx2) hn_pos.le
  have hdist0 : dist x xk = (x : ℝ) - (xk : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx1)]
  have hdist1 : dist x xk1 = (xk1 : ℝ) - (x : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx2)]
  have herr0 : |v x - v xk| ≤ ‖v‖ * ((x : ℝ) - (xk : ℝ)) := by
    simpa only [H01Icc.norm_def, hdist0] using abs_sub_le_lipNorm_mul_dist v.lip x xk
  have herr1 : |v x - v xk1| ≤ ‖v‖ * ((xk1 : ℝ) - (x : ℝ)) := by
    simpa only [H01Icc.norm_def, hdist1] using abs_sub_le_lipNorm_mul_dist v.lip x xk1
  rw [p1Interp01_eq_lineMap n hn v k hx1 hx2, AffineMap.lineMap_apply_module, smul_eq_mul,
    smul_eq_mul]
  have hid : v x - ((1 - θ) * v xk + θ * v xk1) =
      (1 - θ) * (v x - v xk) + θ * (v x - v xk1) := by ring
  have hprod_le : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * θ - 1)]
  have hprod_eq :
      (1 - θ) * ((x : ℝ) - (xk : ℝ)) + θ * ((xk1 : ℝ) - (x : ℝ)) = 2 * θ * (1 - θ) / n := by
    rw [show (x : ℝ) - (xk : ℝ) = θ / n by simp only [θ]; field_simp [hn_pos.ne'],
      show (xk1 : ℝ) - (x : ℝ) = (1 - θ) / n by rw [h1sub]; field_simp [hn_pos.ne']]
    ring
  calc |v x - ((1 - θ) * v xk + θ * v xk1)|
      = |(1 - θ) * (v x - v xk) + θ * (v x - v xk1)| := by rw [hid]
    _ ≤ |(1 - θ) * (v x - v xk)| + |θ * (v x - v xk1)| := abs_add_le _ _
    _ = (1 - θ) * |v x - v xk| + θ * |v x - v xk1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1θ0, abs_of_nonneg hθ0]
    _ ≤ (1 - θ) * (‖v‖ * ((x : ℝ) - (xk : ℝ))) + θ * (‖v‖ * ((xk1 : ℝ) - (x : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_left herr0 h1θ0) (mul_le_mul_of_nonneg_left herr1 hθ0)
    _ = ‖v‖ * ((1 - θ) * ((x : ℝ) - (xk : ℝ)) + θ * ((xk1 : ℝ) - (x : ℝ))) := by ring
    _ = ‖v‖ * (2 * (θ * (1 - θ)) / n) := by rw [hprod_eq]; ring
    _ ≤ ‖v‖ * (2 * (1 / 4) / n) := by gcongr
    _ = ‖v‖ / (2 * n) := by ring

/-- Uniform pointwise error bound `|v x - p1Interp01 n hn v x| ≤ 2 * ‖v‖ / n` for
`v ∈ H_0^1[0, 1]`. -/
theorem abs_sub_p1Interp01_le (n : ℕ) (hn : 0 < n) (v : H01Icc) (x : Icc01) :
    |v x - p1Interp01 n hn v x| ≤ 2 * ‖v‖ / n := by
  have h := abs_sub_p1Interp01_le_half n hn v x
  have hnonneg : 0 ≤ ‖v‖ / n := div_nonneg (norm_nonneg v) (Nat.cast_nonneg n)
  linarith [show ‖v‖ / (2 * (n : ℝ)) = (1 / 2) * (‖v‖ / n) by ring,
    show 2 * ‖v‖ / (n : ℝ) = 2 * (‖v‖ / n) by ring]

/-- Supremum-norm interpolation error bound
`‖v.toContinuousMap - (p1Interp01 n hn v).toContinuousMap‖ ≤ 2 * ‖v‖ / n`. -/
theorem norm_sub_p1Interp01_continuousMap_le (n : ℕ) (hn : 0 < n) (v : H01Icc) :
    ‖v.toContinuousMap - (p1Interp01 n hn v).toContinuousMap‖ ≤ 2 * ‖v‖ / n :=
  (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ by
    simpa only [ContinuousMap.sub_apply, H01Icc.toContinuousMap_apply, Real.norm_eq_abs] using
      abs_sub_p1Interp01_le n hn v x

private lemma exists_hasDerivAt_eq_slope_of_continuousOn {φ φ' : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hφ_cont : ContinuousOn φ (Set.Icc a b))
    (hφ_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt φ (φ' t) t) :
    ∃ c ∈ Set.Ioo a b, φ' c = (φ b - φ a) / (b - a) := by
  let m : ℝ := (φ b - φ a) / (b - a)
  let ψ : ℝ → ℝ := fun t ↦ φ t - m * (t - a)
  have hψ_cont : ContinuousOn ψ (Set.Icc a b) :=
    hφ_cont.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hψ_eq : ψ a = ψ b := by
    simp only [ψ, sub_self, mul_zero, sub_zero, m]
    rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
    ring
  have hψ_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt ψ (φ' t - m) t := fun t ht ↦
    (hφ_deriv t ht).sub
      (by simpa using ((hasDerivAt_id' t).sub_const a).const_mul m)
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_zero hab hψ_cont hψ_eq hψ_deriv
  exact ⟨c, hc, sub_eq_zero.mp hc_eq⟩

private lemma hasDerivAt_extendIcc_of_contDiffOn {v : H01Icc}
    (hv : ContDiffOn ℝ 1 (extendIcc v) (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (extendIcc v) (derivWithin (extendIcc v) (Set.Icc 0 1) t) t := by
  have hdiff : DifferentiableWithinAt ℝ (extendIcc v) (Set.Icc 0 1) t :=
    hv.differentiableOn one_ne_zero t (Set.Ioo_subset_Icc_self ht)
  exact hdiff.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private lemma exists_derivWithin_eq_cell_slope (n : ℕ) (hn : 0 < n) (v : H01Icc)
    (hv : ContDiffOn ℝ 1 (extendIcc v) (Set.Icc 0 1)) (k : Fin n) :
    ∃ ξ ∈ Set.Ioo (p1Node01 n hn k.castSucc : ℝ) (p1Node01 n hn k.succ : ℝ),
      derivWithin (extendIcc v) (Set.Icc 0 1) ξ =
        (v (p1Node01 n hn k.succ) - v (p1Node01 n hn k.castSucc)) * n := by
  let xk : ℝ := (p1Node01 n hn k.castSucc : ℝ)
  let xk1 : ℝ := (p1Node01 n hn k.succ : ℝ)
  have hstep : xk1 - xk = 1 / n := p1Node01_succ_sub_castSucc n hn k
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlt : xk < xk1 := by linarith [one_div_pos.mpr hn_pos]
  have hsub_icc : Set.Icc xk xk1 ⊆ Set.Icc 0 1 :=
    Set.Icc_subset_Icc (p1Node01 n hn k.castSucc).2.1 (p1Node01 n hn k.succ).2.2
  have hsub_ioo : Set.Ioo xk xk1 ⊆ Set.Ioo 0 1 := fun t ht ↦
    ⟨(p1Node01 n hn k.castSucc).2.1.trans_lt ht.1, ht.2.trans_le (p1Node01 n hn k.succ).2.2⟩
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope_of_continuousOn hlt
    (hv.continuousOn.mono hsub_icc)
    (fun t ht ↦ hasDerivAt_extendIcc_of_contDiffOn hv (hsub_ioo ht))
  refine ⟨ξ, hξ, ?_⟩
  rw [hξ_eq, extendIcc_coe, extendIcc_coe, hstep, div_eq_mul_inv, one_div, inv_inv]

private lemma norm_sub_p1Interp01_le_of_cell_derivWithin (n : ℕ) (hn : 0 < n) (v : H01Icc)
    (hv : ContDiffOn ℝ 1 (extendIcc v) (Set.Icc 0 1)) {L : ℝ} (hL : 0 ≤ L)
    (hcell : ∀ k : Fin n,
      ∀ t ∈ Set.Icc (p1Node01 n hn k.castSucc : ℝ) (p1Node01 n hn k.succ : ℝ),
        |derivWithin (extendIcc v) (Set.Icc 0 1) t -
          (v (p1Node01 n hn k.succ) - v (p1Node01 n hn k.castSucc)) * n| ≤ L) :
    ‖v - p1Interp01 n hn v‖ ≤ L := by
  let f : ℝ → ℝ := extendIcc v
  let g : ℝ → ℝ := extendIcc (p1Interp01 n hn v)
  let e : ℝ → ℝ := fun t ↦ f t - g t
  let C : Fin n → Set ℝ := fun k ↦
    Set.Icc (p1Node01 n hn k.castSucc : ℝ) (p1Node01 n hn k.succ : ℝ)
  have hC_closed : ∀ k : Fin n, IsClosed (C k) := fun _ ↦ isClosed_Icc
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ ⋃ k : Fin n, C k := fun x hx ↦ by
    obtain ⟨k, hk1, hk2⟩ := FiniteElement.exists_cell_of_mem_Icc 0 1 zero_lt_one n hn ⟨x, hx⟩
    exact Set.mem_iUnion.mpr ⟨k, hk1, hk2⟩
  have hcell_lip : ∀ k : Fin n, LipschitzOnWith L.toNNReal e (Set.Icc (0 : ℝ) 1 ∩ C k) := by
    intro k
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal L hL]
    let xk : ℝ := (p1Node01 n hn k.castSucc : ℝ)
    let xk1 : ℝ := (p1Node01 n hn k.succ : ℝ)
    let slope : ℝ := (v (p1Node01 n hn k.succ) - v (p1Node01 n hn k.castSucc)) * n
    let lk : ℝ → ℝ := fun t ↦
      AffineMap.lineMap (v (p1Node01 n hn k.castSucc)) (v (p1Node01 n hn k.succ)) ((t - xk) * n)
    let ek : ℝ → ℝ := fun t ↦ f t - lk t
    have hlk_deriv : ∀ t : ℝ, HasDerivAt lk slope t := fun t ↦ by
      have hlin : lk = fun s ↦ v (p1Node01 n hn k.castSucc) + slope * (s - xk) := by
        ext s
        simp only [lk, slope, AffineMap.lineMap_apply_module, smul_eq_mul]
        ring
      rw [hlin]
      simpa using (HasDerivAt.const_mul slope ((hasDerivAt_id' t).sub_const xk)).const_add
        (v (p1Node01 n hn k.castSucc))
    have hge_eq : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 ∩ C k → e t = ek t := fun {t} ht ↦ by
      have hg_t : g t = lk t := by
        dsimp only [g]
        rw [extendIcc_of_mem _ ht.1]
        exact p1Interp01_eq_lineMap n hn v k ht.2.1 ht.2.2
      simp only [e, ek, hg_t]
    rw [hge_eq ha, hge_eq hb]
    have hCk_sub : C k ⊆ Set.Icc 0 1 :=
      Set.Icc_subset_Icc (p1Node01 n hn k.castSucc).2.1 (p1Node01 n hn k.succ).2.2
    have hek_deriv : ∀ t ∈ C k,
        HasDerivWithinAt ek (derivWithin f (Set.Icc 0 1) t - slope) (C k) t := fun t ht ↦ by
      have hf_diff : DifferentiableWithinAt ℝ f (Set.Icc 0 1) t :=
        hv.differentiableOn one_ne_zero t (hCk_sub ht)
      exact (hf_diff.hasDerivWithinAt.mono hCk_sub).sub (hlk_deriv t).hasDerivWithinAt
    have hbound := (convex_Icc xk xk1).norm_image_sub_le_of_norm_hasDerivWithin_le hek_deriv
      (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hcell k t ht) ha.2 hb.2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (ek b) (ek a), abs_sub_comm b a] at hbound
    exact hbound
  have hglobal : LipschitzOnWith L.toNNReal e (Set.Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_finite_closed_cover C hC_closed hcover hcell_lip
  rw [H01Icc.norm_def]
  refine lipNorm_le_of_abs_sub_le hL fun x y ↦ ?_
  have hd := hglobal.dist_le_mul (x : ℝ) x.2 (y : ℝ) y.2
  rw [Real.dist_eq, Real.coe_toNNReal L hL, ← Subtype.dist_eq] at hd
  simpa only [e, f, g, extendIcc_coe, H01Icc.sub_apply] using hd

/-- Linear `O(1 / n)` Lipschitz-norm error bound for `C^2[0, 1]` functions:
if `|v''| ≤ M` on `(0, 1)`, then `‖v - p1Interp01 n hn v‖ ≤ M / n`. -/
theorem norm_sub_p1Interp01_le_of_contDiffOn (n : ℕ) (hn : 0 < n) (v : H01Icc)
    (hv : ContDiffOn ℝ 2 (extendIcc v) (Set.Icc 0 1)) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |iteratedDeriv 2 (extendIcc v) x| ≤ M) :
    ‖v - p1Interp01 n hn v‖ ≤ M / n := by
  have hv1 : ContDiffOn ℝ 1 (extendIcc v) (Set.Icc 0 1) := hv.of_le (by norm_num)
  have hf'_cont : ContinuousOn (derivWithin (extendIcc v) (Set.Icc 0 1)) (Set.Icc 0 1) :=
    hv.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  have hf'_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (derivWithin (extendIcc v) (Set.Icc 0 1))
        (iteratedDeriv 2 (extendIcc v) u) u := by
    intro u hu
    have h1 := (hv.mono Set.Ioo_subset_Icc_self).hasDerivAt_iteratedDerivWithin (k := 1)
      (by norm_num) (Ioo_mem_nhds hu.1 hu.2)
    have hiter2 : iteratedDerivWithin 2 (extendIcc v) (Set.Ioo 0 1) u =
        iteratedDeriv 2 (extendIcc v) u :=
      iteratedDerivWithin_of_isOpen isOpen_Ioo hu
    have hev : iteratedDerivWithin 1 (extendIcc v) (Set.Ioo 0 1) =ᶠ[𝓝 u]
        derivWithin (extendIcc v) (Set.Icc 0 1) := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with y hy
      rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hy, iteratedDeriv_one,
        derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]
    rw [hiter2] at h1
    exact h1.congr_of_eventuallyEq hev.symm
  refine norm_sub_p1Interp01_le_of_cell_derivWithin n hn v hv1
    (div_nonneg hM (Nat.cast_nonneg n)) fun k t ht ↦ ?_
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_derivWithin_eq_cell_slope n hn v hv1 k
  rw [← hξ_eq]
  have hsub_icc : Set.Icc (p1Node01 n hn k.castSucc : ℝ) (p1Node01 n hn k.succ : ℝ) ⊆
      Set.Icc 0 1 :=
    Set.Icc_subset_Icc (p1Node01 n hn k.castSucc).2.1 (p1Node01 n hn k.succ).2.2
  have hsub_ioo : Set.Ioo (p1Node01 n hn k.castSucc : ℝ) (p1Node01 n hn k.succ : ℝ) ⊆
      Set.Ioo 0 1 := fun u hu ↦
    ⟨(p1Node01 n hn k.castSucc).2.1.trans_lt hu.1, hu.2.trans_le (p1Node01 n hn k.succ).2.2⟩
  have hmvt : ∀ {p q : ℝ},
      p ∈ Set.Icc (p1Node01 n hn k.castSucc : ℝ) (p1Node01 n hn k.succ : ℝ) →
      q ∈ Set.Icc (p1Node01 n hn k.castSucc : ℝ) (p1Node01 n hn k.succ : ℝ) →
      p < q →
      |derivWithin (extendIcc v) (Set.Icc 0 1) p -
        derivWithin (extendIcc v) (Set.Icc 0 1) q| ≤ M * (q - p) := by
    intro p q hp hq hpq
    obtain ⟨η, hη, hη_eq⟩ := exists_hasDerivAt_eq_slope_of_continuousOn hpq
      (hf'_cont.mono ((Set.Icc_subset_Icc hp.1 hq.2).trans hsub_icc))
      (fun u hu ↦ hf'_deriv u (hsub_ioo ⟨hp.1.trans_lt hu.1, hu.2.trans_le hq.2⟩))
    have hη_ioo : η ∈ Set.Ioo (0 : ℝ) 1 := hsub_ioo ⟨hp.1.trans_lt hη.1, hη.2.trans_le hq.2⟩
    rw [abs_sub_comm, show derivWithin (extendIcc v) (Set.Icc 0 1) q -
        derivWithin (extendIcc v) (Set.Icc 0 1) p = iteratedDeriv 2 (extendIcc v) η * (q - p) by
      rw [hη_eq, div_mul_cancel₀ _ (sub_pos.mpr hpq).ne'], abs_mul,
      abs_of_pos (sub_pos.mpr hpq)]
    exact mul_le_mul_of_nonneg_right (hbdd η hη_ioo) (sub_pos.mpr hpq).le
  have hstep : (p1Node01 n hn k.succ : ℝ) - (p1Node01 n hn k.castSucc : ℝ) = 1 / n :=
    p1Node01_succ_sub_castSucc n hn k
  rcases lt_trichotomy t ξ with htξ | rfl | hξt
  · have hbound := hmvt ht (Set.Ioo_subset_Icc_self hξ) htξ
    have hle_step : ξ - t ≤ 1 / n := by linarith [ht.1, hξ.2]
    exact hbound.trans ((mul_le_mul_of_nonneg_left hle_step hM).trans_eq (mul_one_div M n))
  · simp [div_nonneg hM (Nat.cast_nonneg n)]
  · have hbound := hmvt (Set.Ioo_subset_Icc_self hξ) ht hξt
    have hle_step : t - ξ ≤ 1 / n := by linarith [hξ.1, ht.2]
    rw [abs_sub_comm]
    exact hbound.trans ((mul_le_mul_of_nonneg_left hle_step hM).trans_eq (mul_one_div M n))

/-! ### Counterexample on general `H_0^1[0, 1]` and sharp `C^1` repair -/

/-- Sawtooth function `v(x) = min ((1 - s) * x) (s * (1 - x))` with irrational breakpoint
`s = (Real.sqrt 2)⁻¹` in `H_0^1[0, 1]`. -/
noncomputable def sawtoothFun : H01Icc :=
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs_gt_one : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hs0 : 0 ≤ s := inv_nonneg.mpr (Real.sqrt_nonneg 2)
  have hs1 : s ≤ 1 := (inv_lt_one_of_one_lt₀ hs_gt_one).le
  have h1s0 : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have h1s1 : 1 - s ≤ 1 := sub_le_self 1 hs0
  let f : Icc01 → ℝ := fun x ↦ min ((1 - s) * (x : ℝ)) (s * (1 - (x : ℝ)))
  have hLip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    set a := (1 - s) * (x : ℝ)
    set b := s * (1 - (x : ℝ))
    set c := (1 - s) * (y : ℝ)
    set d := s * (1 - (y : ℝ))
    have hmin : |min a b - min c d| ≤ max |a - c| |b - d| := by
      set m := max |a - c| |b - d|
      have hle1 : min a b - min c d ≤ m := by
        have h1 : min a b ≤ c + m :=
          (min_le_left a b).trans (by linarith [le_abs_self (a - c), le_max_left |a - c| |b - d|])
        have h2 : min a b ≤ d + m :=
          (min_le_right a b).trans (by linarith [le_abs_self (b - d), le_max_right |a - c| |b - d|])
        linarith [le_min h1 h2, min_add_add_right c d m]
      have hle2 : min c d - min a b ≤ m := by
        have h1 : min c d ≤ a + m :=
          (min_le_left c d).trans (by linarith [neg_le_abs (a - c), le_max_left |a - c| |b - d|])
        have h2 : min c d ≤ b + m :=
          (min_le_right c d).trans
            (by linarith [neg_le_abs (b - d), le_max_right |a - c| |b - d|])
        linarith [le_min h1 h2, min_add_add_right a b m]
      exact abs_sub_le_iff.mpr ⟨hle1, hle2⟩
    have hac : |a - c| ≤ dist x y := by
      rw [show a - c = (1 - s) * ((x : ℝ) - (y : ℝ)) by simp only [a, c]; ring, abs_mul,
        abs_of_nonneg h1s0, Subtype.dist_eq, Real.dist_eq]
      exact mul_le_of_le_one_left (abs_nonneg _) h1s1
    have hbd : |b - d| ≤ dist x y := by
      rw [show b - d = s * ((y : ℝ) - (x : ℝ)) by simp only [b, d]; ring, abs_mul,
        abs_of_nonneg hs0, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
      exact mul_le_of_le_one_left (abs_nonneg _) hs1
    exact hmin.trans (max_le hac hbd)
  { toH1 := ⟨⟨f, hLip.continuous⟩, ⟨1, hLip⟩⟩
    map_pt0 := by simp [f, coe_pt0, hs0]
    map_pt1 := by simp [f, coe_pt1, h1s0] }

/-- Pointwise evaluation formula for `sawtoothFun`. -/
theorem sawtoothFun_apply (x : Icc01) :
    sawtoothFun x = min ((1 - (Real.sqrt 2)⁻¹) * (x : ℝ)) ((Real.sqrt 2)⁻¹ * (1 - (x : ℝ))) := rfl

private lemma sawtoothFun_apply_le {x : Icc01} (hx : (x : ℝ) ≤ (Real.sqrt 2)⁻¹) :
    sawtoothFun x = (1 - (Real.sqrt 2)⁻¹) * (x : ℝ) := by
  rw [sawtoothFun_apply]
  exact min_eq_left (by linarith)

private lemma sawtoothFun_apply_ge {x : Icc01} (hx : (Real.sqrt 2)⁻¹ ≤ (x : ℝ)) :
    sawtoothFun x = (Real.sqrt 2)⁻¹ * (1 - (x : ℝ)) := by
  rw [sawtoothFun_apply]
  exact min_eq_right (by linarith)

/-- For every `n ≥ 1`, the `P₁` interpolation error of `sawtoothFun` in the `H_0^1[0, 1]` Lipschitz
norm is bounded below by `1 / 2`. -/
theorem norm_sub_p1Interp01_sawtoothFun_ge (n : ℕ) (hn : 0 < n) :
    (1 / 2 : ℝ) ≤ ‖sawtoothFun - p1Interp01 n hn sawtoothFun‖ := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs_gt_one : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hs_pos : 0 < s := inv_pos.mpr (zero_lt_one.trans hs_gt_one)
  have hs_lt_one : s < 1 := inv_lt_one_of_one_lt₀ hs_gt_one
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hns_nonneg : 0 ≤ (n : ℝ) * s := mul_nonneg hn_pos.le hs_pos.le
  have hns_lt : (n : ℝ) * s < n := mul_lt_of_lt_one_right hn_pos hs_lt_one
  let k : ℕ := ⌊(n : ℝ) * s⌋₊
  have hk_lt : k < n := (Nat.floor_lt hns_nonneg).mpr hns_lt
  let kf : Fin n := ⟨k, hk_lt⟩
  let xk := p1Node01 n hn kf.castSucc
  let xk1 := p1Node01 n hn kf.succ
  have hxk_eq : (xk : ℝ) = k / n := by simp [xk, kf]
  have hxk1_eq : (xk1 : ℝ) = (k + 1) / n := by simp [xk1, kf]
  have hxk_le : (xk : ℝ) ≤ s := by
    rw [hxk_eq, div_le_iff₀ hn_pos, mul_comm]
    exact Nat.floor_le hns_nonneg
  have hxk_ne : (xk : ℝ) ≠ s := by
    intro heq
    rw [hxk_eq] at heq
    have hsq : (n : ℝ) ^ 2 = 2 * (k : ℝ) ^ 2 := by
      have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hk_mul : (k : ℝ) * Real.sqrt 2 = n := by
        have h1 : (k : ℝ) / n = (Real.sqrt 2)⁻¹ := heq
        have hsqrt_ne : Real.sqrt 2 ≠ 0 := (zero_lt_one.trans hs_gt_one).ne'
        field_simp [hn_pos.ne', hsqrt_ne] at h1
        linarith
      calc (n : ℝ) ^ 2 = ((k : ℝ) * Real.sqrt 2) ^ 2 := by rw [hk_mul]
        _ = (k : ℝ) ^ 2 * Real.sqrt 2 ^ 2 := by ring
        _ = 2 * (k : ℝ) ^ 2 := by rw [hsqrt_sq]; ring
    have hnat : n ^ 2 = 2 * k ^ 2 := by exact_mod_cast hsq
    have hcontra : ∀ a : ℕ, 0 < a → ∀ b : ℕ, a ^ 2 ≠ 2 * b ^ 2 := by
      intro a
      induction a using Nat.strong_induction_on with
      | ind a ih =>
        intro ha b hab
        have hb_pos : 0 < b := by nlinarith
        have hba : b < a := by nlinarith
        have h2a : 2 ∣ a := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨b ^ 2, hab⟩
        obtain ⟨m, rfl⟩ := h2a
        have hbm : b ^ 2 = 2 * m ^ 2 := by nlinarith
        exact ih b hba hb_pos m hbm
    exact hcontra n hn k hnat
  have hxk_lt : (xk : ℝ) < s := lt_of_le_of_ne hxk_le hxk_ne
  have hs_lt_xk1 : s < (xk1 : ℝ) := by
    rw [hxk1_eq, lt_div_iff₀ hn_pos, mul_comm]
    exact Nat.lt_floor_add_one ((n : ℝ) * s)
  let spt : Icc01 := ⟨s, hs_pos.le, hs_lt_one.le⟩
  let e : H01Icc := sawtoothFun - p1Interp01 n hn sawtoothFun
  have he_xk : e xk = 0 := by
    change sawtoothFun xk - p1Interp01 n hn sawtoothFun xk = 0
    rw [p1Interp01_apply_node, sub_self]
  have he_xk1 : e xk1 = 0 := by
    change sawtoothFun xk1 - p1Interp01 n hn sawtoothFun xk1 = 0
    rw [p1Interp01_apply_node, sub_self]
  let θ : ℝ := (s - (xk : ℝ)) * n
  have h1sub : 1 - θ = ((xk1 : ℝ) - s) * n := by
    have hstep : (xk1 : ℝ) - (xk : ℝ) = 1 / n := p1Node01_succ_sub_castSucc n hn kf
    have hmul : ((xk1 : ℝ) - (xk : ℝ)) * n = 1 := by
      rw [hstep, one_div_mul_cancel hn_pos.ne']
    simp only [θ]
    linarith
  have hes : e spt = θ * (1 - θ) / n := by
    have hPs : p1Interp01 n hn sawtoothFun spt =
        (1 - θ) * sawtoothFun xk + θ * sawtoothFun xk1 := by
      rw [p1Interp01_eq_lineMap n hn sawtoothFun kf hxk_le hs_lt_xk1.le,
        AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
    rw [H01Icc.sub_apply, hPs, sawtoothFun_apply_le (le_refl s),
      sawtoothFun_apply_le hxk_le, sawtoothFun_apply_ge hs_lt_xk1.le]
    have hxs1 : (xk : ℝ) - s = -θ / n := by
      simp only [θ]
      field_simp [hn_pos.ne']
      ring
    have hxs2 : (xk1 : ℝ) - s = (1 - θ) / n := by
      rw [h1sub]
      field_simp [hn_pos.ne']
    rw [show (1 - s) * s - ((1 - θ) * ((1 - s) * (xk : ℝ)) + θ * (s * (1 - (xk1 : ℝ)))) =
        -(1 - θ) * (1 - s) * ((xk : ℝ) - s) + θ * s * ((xk1 : ℝ) - s) by ring,
      hxs1, hxs2]
    ring
  have hθ_pos : 0 < θ := mul_pos (sub_pos.mpr hxk_lt) hn_pos
  have h1θ_pos : 0 < 1 - θ := by
    rw [h1sub]
    exact mul_pos (sub_pos.mpr hs_lt_xk1) hn_pos
  have hlip_spt_xk : |e spt - e xk| ≤ ‖e‖ * dist spt xk := by
    simpa only [H01Icc.norm_def] using abs_sub_le_lipNorm_mul_dist e.lip spt xk
  have hlip_xk1_spt : |e xk1 - e spt| ≤ ‖e‖ * dist xk1 spt := by
    simpa only [H01Icc.norm_def] using abs_sub_le_lipNorm_mul_dist e.lip xk1 spt
  rcases le_total θ (1 / 2) with hθ_le | hθ_ge
  · have hdist : dist spt xk = θ / n := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hxk_lt)]
      simp only [θ]
      field_simp [hn_pos.ne']
    have he_abs : |e spt - e xk| = (1 - θ) * (θ / n) := by
      rw [he_xk, sub_zero, hes, abs_of_pos (div_pos (mul_pos hθ_pos h1θ_pos) hn_pos)]
      ring
    rw [hdist, he_abs] at hlip_spt_xk
    have hdiv_pos : 0 < θ / n := div_pos hθ_pos hn_pos
    have h1θ_le : 1 - θ ≤ ‖e‖ := le_of_mul_le_mul_right hlip_spt_xk hdiv_pos
    linarith
  · have hdist : dist xk1 spt = (1 - θ) / n := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hs_lt_xk1), h1sub]
      field_simp [hn_pos.ne']
    have he_abs : |e xk1 - e spt| = θ * ((1 - θ) / n) := by
      rw [he_xk1, zero_sub, abs_neg, hes, abs_of_pos (div_pos (mul_pos hθ_pos h1θ_pos) hn_pos)]
      ring
    rw [hdist, he_abs] at hlip_xk1_spt
    have hdiv_pos : 0 < (1 - θ) / n := div_pos h1θ_pos hn_pos
    have hθ_le_norm : θ ≤ ‖e‖ := le_of_mul_le_mul_right hlip_xk1_spt hdiv_pos
    linarith

/-- Counterexample to general `H_0^1[0, 1]` projection convergence: for `sawtoothFun`,
`‖sawtoothFun - p1Interp01 (n + 1) _ sawtoothFun‖` does not converge to `0` as `n → ∞`. -/
theorem not_tendsto_p1Interp01_of_sawtooth :
    ¬ Filter.Tendsto
        (fun n ↦ ‖sawtoothFun - p1Interp01 (n + 1) (Nat.succ_pos n) sawtoothFun‖)
        Filter.atTop (𝓝 0) := by
  intro ht
  have hge : ∀ n : ℕ, (1 / 2 : ℝ) ≤
      ‖sawtoothFun - p1Interp01 (n + 1) (Nat.succ_pos n) sawtoothFun‖ :=
    fun n ↦ norm_sub_p1Interp01_sawtoothFun_ge (n + 1) (Nat.succ_pos n)
  have hle : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto ht (Filter.Eventually.of_forall hge)
  norm_num at hle

/-- Sharp `C^1[0, 1]` projection convergence: if `v ∈ H_0^1[0, 1]` satisfies
`ContDiffOn ℝ 1 (extendIcc v) (Set.Icc 0 1)`, then `‖v - p1Interp01 (n + 1) _ v‖ → 0` as
`n → ∞`. -/
theorem tendsto_p1Interp01_of_contDiffOn (v : H01Icc)
    (hv : ContDiffOn ℝ 1 (extendIcc v) (Set.Icc 0 1)) :
    Filter.Tendsto (fun n ↦ ‖v - p1Interp01 (n + 1) (Nat.succ_pos n) v‖)
      Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let f' : ℝ → ℝ := derivWithin (extendIcc v) (Set.Icc 0 1)
  have hf'_cont : ContinuousOn f' (Set.Icc 0 1) :=
    hv.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hf'_uc : UniformContinuousOn f' (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf'_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hf'_uc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hm_pos : 0 < n + 1 := Nat.succ_pos n
  have hstep_lt : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) < δ := by
    have hle : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
      norm_cast
      omega
    exact hle.trans_lt hN
  have hbound : ‖v - p1Interp01 (n + 1) hm_pos v‖ ≤ ε / 2 := by
    refine norm_sub_p1Interp01_le_of_cell_derivWithin (n + 1) hm_pos v hv (half_pos hε).le
      fun k t ht ↦ ?_
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_derivWithin_eq_cell_slope (n + 1) hm_pos v hv k
    rw [← hξ_eq]
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc (p1Node01 (n + 1) hm_pos k.castSucc).2.1
        (p1Node01 (n + 1) hm_pos k.succ).2.2 ht
    have hξ_icc : ξ ∈ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc (p1Node01 (n + 1) hm_pos k.castSucc).2.1
        (p1Node01 (n + 1) hm_pos k.succ).2.2 (Set.Ioo_subset_Icc_self hξ)
    have hstep : (p1Node01 (n + 1) hm_pos k.succ : ℝ) -
        (p1Node01 (n + 1) hm_pos k.castSucc : ℝ) = 1 / ((n + 1 : ℕ) : ℝ) :=
      p1Node01_succ_sub_castSucc (n + 1) hm_pos k
    have hdist_lt : dist t ξ < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      refine ⟨?_, ?_⟩ <;> linarith [ht.1, ht.2, hξ.1, hξ.2, hstep, hstep_lt]
    have hdiff_lt := hδ t ht_icc ξ hξ_icc hdist_lt
    rw [Real.dist_eq] at hdiff_lt
    exact hdiff_lt.le
  linarith

end Papers.arxiv_2411_01862
