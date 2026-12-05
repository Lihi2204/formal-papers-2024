module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Quiriny, Václav Kučera, Jonathan
   Lambrechts, Nicolas Moës, Jean-François Remacle, "The Tempered Finite Element Method",
   arXiv:2411.17564 (v2), https://arxiv.org/abs/2411.17564. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17564.BandErrorEstimate
public import Papers.arxiv_2411_17564.LocalMapping

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Thin Band Locking, Optimal Tempering Parameter, `J_{min,opt} ~ h^3`, and `L^2` Poincaré Bound

This module formalizes the thin-band locking analysis of Section 1 and the optimal-parameter `O(h)`
convergence and `L^2(Ω)` error estimates of Section 3.1 of `arXiv:2411.17564v2` under standard Lean
axioms:

1. **Global affine locking of a band of caps vs. needles (`main.tex:301–308`, `2D_band.tex`)**:
   `band_locking_global_affine`, `band_locking_uniform`, `band_locking_quadratic_nonconvergence`
   (explicit `L ^ 2 / 4 > 0` midpoint locking error independent of mesh refinement `m`), and
   `needle_band_arbitrary_profile`.
2. **Lemma 5 (`\label{lem:opt}`, `main.tex:720–735`)**: `lem_opt` packaging unique minimization of
   `g(x) = a / x + b * x` on `(0, ∞)`.
3. **Theorem 6 (`\label{thm:FEM_modified_band_opt}`, `main.tex:739–810`) & `C_c` analysis**:
   `bandOptDUnclipped`, `bandOptD`, `bandErrorConst`, `thm_FEM_modified_band_opt` (proved across
   both regimes `D_unc ≤ 1` and `1 < D_unc`), `bandOptD_literal_ne_argmin_witness` on
   `FiniteElement.planarCircumradiusConst`, and `thm_FEM_modified_band_opt_literal_D`.
4. **Optimal minimum Jacobian scaling `J_{min,opt} ~ h^3` (`\eqref{eq:Jminopt}`,
   `main.tex:812–818`)**: `jminOpt_2D_eq` and `abs_jacDet_div_bandOptDUnclipped`.
5. **Anisotropic thin-band Fubini–Poincaré `L^2(Ω)` `O(h)` estimate (`\eqref{est:Poincare}`,
   `main.tex:827–832`)**: `anisotropic_band_poincare_w1p0` and `est_Poincare_L2` proving uniform
   `O(h)` convergence in `L^2(Ω)` as `hbar → 0⁺`.

## Main declarations

* `Papers.«arxiv-2411.17564».band_locking_global_affine`, `band_locking_uniform`,
  `band_locking_quadratic_nonconvergence`, `needle_band_arbitrary_profile`.
* `Papers.«arxiv-2411.17564».lem_opt`, `bandOptD`, `bandErrorConst`, `thm_FEM_modified_band_opt`,
  `bandOptD_literal_ne_argmin_witness`, `thm_FEM_modified_band_opt_literal_D`.
* `Papers.«arxiv-2411.17564».jminOpt_2D_eq`, `anisotropic_band_poincare_w1p0`, `est_Poincare_L2`.

## Source correspondence

* `main.tex` and `2D_band.tex` (`arXiv:2411.17564v2`): Section 1
  (`main.tex:301–308`, linear locking relation) and Section 3.1 (Lemma 5, Theorem 6,
  optimal Jacobian scaling, and Poincaré `L^2` estimate).

## Formalization notes

* In Theorem 6 (`main.tex:780–784`, `742`), simplifying `\sqrt{4 / (6 C_c^2)}` yields
  `(1 / C_c) \sqrt{2 / 3}` rather than `\sqrt{2 / (3 C_c)}` whenever `C_c ≠ 1` (witnessed on
  `C_c = FiniteElement.planarCircumradiusConst = 2√2 + 2` in
  `bandOptD_literal_ne_argmin_witness`). Both `bandOptD` (exact minimizer) and `bandOptDLiteral`
  (literal formula, `thm_FEM_modified_band_opt_literal_D`) achieve `O(h)` convergence; see
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_17564

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Band-of-Caps Global Affine Locking vs. Needles (`main.tex:301–308`) -/

section BandLocking

/-- Relative projection parameter `s_k = (t_{k+1} - t_k) / (t_{k+2} - t_k)` along a collinear node
sequence `t : Fin (m + 2) → ℝ` (`\eqref{eq:lin}`, `2D_band.tex`). -/
def capBandSplitRatio {m : ℕ} (t : Fin (m + 2) → ℝ) (k : Fin m) : ℝ :=
  (t k.castSucc.succ - t k.castSucc.castSucc) / (t k.succ.succ - t k.castSucc.castSucc)

theorem capBandSplitRatio_def {m : ℕ} (t : Fin (m + 2) → ℝ) (k : Fin m) :
    capBandSplitRatio t k =
      (t k.castSucc.succ - t k.castSucc.castSucc) / (t k.succ.succ - t k.castSucc.castSucc) := by
  rfl

private lemma slope_eq_of_cap_locking {m : ℕ} {t U : Fin (m + 2) → ℝ} (ht : StrictMono t)
    (hlock : ∀ k : Fin m,
      U k.castSucc.succ =
        (1 - capBandSplitRatio t k) * U k.castSucc.castSucc +
          capBandSplitRatio t k * U k.succ.succ) :
    ∀ i : Fin (m + 1),
      (U i.succ - U i.castSucc) / (t i.succ - t i.castSucc) =
        (U (0 : Fin (m + 1)).succ - U 0) / (t (0 : Fin (m + 1)).succ - t 0) := by
  have hstep : ∀ k : Fin m,
      (U k.succ.succ - U k.succ.castSucc) / (t k.succ.succ - t k.succ.castSucc) =
        (U k.castSucc.succ - U k.castSucc.castSucc) /
          (t k.castSucc.succ - t k.castSucc.castSucc) := by
    intro k
    have h12 : t k.castSucc.castSucc < t k.castSucc.succ :=
      ht Fin.castSucc_lt_succ
    have heq_mid : k.succ.castSucc = k.castSucc.succ := Fin.ext (by simp)
    rw [heq_mid]
    have h23 : t k.castSucc.succ < t k.succ.succ :=
      ht (Fin.succ_lt_succ_iff.mpr Fin.castSucc_lt_succ)
    have h13 : t k.castSucc.castSucc < t k.succ.succ := h12.trans h23
    have hd1 : t k.castSucc.succ - t k.castSucc.castSucc ≠ 0 := sub_ne_zero.mpr h12.ne'
    have hd2 : t k.succ.succ - t k.castSucc.succ ≠ 0 := sub_ne_zero.mpr h23.ne'
    have hd3 : t k.succ.succ - t k.castSucc.castSucc ≠ 0 := sub_ne_zero.mpr h13.ne'
    have hk := hlock k
    rw [capBandSplitRatio_def] at hk
    rw [div_eq_div_iff hd2 hd1]
    have hmul : (t k.succ.succ - t k.castSucc.castSucc) * U k.castSucc.succ =
        (t k.succ.succ - t k.castSucc.succ) * U k.castSucc.castSucc +
          (t k.castSucc.succ - t k.castSucc.castSucc) * U k.succ.succ := by
      have hsub : 1 - (t k.castSucc.succ - t k.castSucc.castSucc) /
          (t k.succ.succ - t k.castSucc.castSucc) =
          (t k.succ.succ - t k.castSucc.succ) / (t k.succ.succ - t k.castSucc.castSucc) := by
        field_simp [hd3]; ring
      rw [hsub] at hk
      calc (t k.succ.succ - t k.castSucc.castSucc) * U k.castSucc.succ
          = (t k.succ.succ - t k.castSucc.castSucc) *
              ((t k.succ.succ - t k.castSucc.succ) / (t k.succ.succ - t k.castSucc.castSucc) *
                U k.castSucc.castSucc +
              (t k.castSucc.succ - t k.castSucc.castSucc) /
                (t k.succ.succ - t k.castSucc.castSucc) * U k.succ.succ) := by rw [hk]
        _ = (t k.succ.succ - t k.castSucc.succ) * U k.castSucc.castSucc +
              (t k.castSucc.succ - t k.castSucc.castSucc) * U k.succ.succ := by
            field_simp [hd3]
    linarith
  intro i
  induction i using Fin.induction with
  | zero => rfl
  | succ k ih => exact (hstep k).trans ih

/-- **Global affine locking of a band of caps (`main.tex:301–307`)**: if nodal values
`U : Fin (m + 2) → ℝ` along strictly increasing nodes `t : Fin (m + 2) → ℝ` satisfy the
zero-stiff-mode cap relation `U_{k+1} = (1 - s_k) U_k + s_k U_{k+2}` (`\eqref{eq:lin}`) for every
`k : Fin m`, then `U` is globally affine between the two band endpoints `t 0` and
`t (Fin.last (m + 1))`. -/
theorem band_locking_global_affine {m : ℕ} {t U : Fin (m + 2) → ℝ} (ht : StrictMono t)
    (hlock : ∀ k : Fin m,
      U k.castSucc.succ =
        (1 - capBandSplitRatio t k) * U k.castSucc.castSucc +
          capBandSplitRatio t k * U k.succ.succ)
    (j : Fin (m + 2)) :
    U j = U 0 + ((t j - t 0) / (t (Fin.last (m + 1)) - t 0)) * (U (Fin.last (m + 1)) - U 0) := by
  let S := (U (0 : Fin (m + 1)).succ - U 0) / (t (0 : Fin (m + 1)).succ - t 0)
  have hslope := slope_eq_of_cap_locking ht hlock
  have hlin : ∀ r : Fin (m + 2), U r - U 0 = S * (t r - t 0) := by
    intro r
    induction r using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hti : t i.castSucc < t i.succ := ht Fin.castSucc_lt_succ
      have hdi : t i.succ - t i.castSucc ≠ 0 := sub_ne_zero.mpr hti.ne'
      have hsi : U i.succ - U i.castSucc = S * (t i.succ - t i.castSucc) :=
        (div_eq_iff hdi).mp (hslope i)
      linarith
  have hlast_gt : t 0 < t (Fin.last (m + 1)) :=
    ht (Fin.pos_iff_ne_zero.mpr (Fin.last_pos.ne'))
  have hd_last : t (Fin.last (m + 1)) - t 0 ≠ 0 := sub_ne_zero.mpr hlast_gt.ne'
  have hS_eq : S = (U (Fin.last (m + 1)) - U 0) / (t (Fin.last (m + 1)) - t 0) := by
    have hl := hlin (Fin.last (m + 1))
    exact ((div_eq_iff hd_last).mpr hl).symm
  have hj := hlin j
  rw [hS_eq] at hj
  have hmul : (U (Fin.last (m + 1)) - U 0) / (t (Fin.last (m + 1)) - t 0) * (t j - t 0) =
      ((t j - t 0) / (t (Fin.last (m + 1)) - t 0)) * (U (Fin.last (m + 1)) - U 0) := by ring
  linarith

/-- **Uniform-cap locking specialization (`s = 1 / 2`, `main.tex:303–305`)**: if every interior
band node equals the average `(U_k + U_{k+2}) / 2` of its neighbors, then `U_j` is the exact
uniform linear interpolant between `U_0` and `U_{m+1}`. -/
theorem band_locking_uniform {m : ℕ} {U : Fin (m + 2) → ℝ}
    (hlock : ∀ k : Fin m, U k.castSucc.succ = (U k.castSucc.castSucc + U k.succ.succ) / 2)
    (j : Fin (m + 2)) :
    U j = U 0 + ((j : ℝ) / (m + 1 : ℝ)) * (U (Fin.last (m + 1)) - U 0) := by
  let t : Fin (m + 2) → ℝ := fun r ↦ (r : ℝ)
  have ht : StrictMono t := fun a b hab ↦ Nat.cast_lt.mpr hab
  have hcap : ∀ k : Fin m,
      U k.castSucc.succ =
        (1 - capBandSplitRatio t k) * U k.castSucc.castSucc +
          capBandSplitRatio t k * U k.succ.succ := by
    intro k
    have hs : capBandSplitRatio t k = 1 / 2 := by
      rw [capBandSplitRatio_def]
      simp only [t, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [hs, hlock k]
    ring
  have h := band_locking_global_affine ht hcap j
  simpa [t] using h

/-- **Quadratic locking non-convergence (`main.tex:305–307`)**: for the smooth concave function
`u(x) = x * (L - x)` on `[0, L]` (`0 < L`), any cap-locked nodal vector `U : Fin (m + 2) → ℝ` with
exact endpoint values `U 0 = u(0) = 0` and `U_{m+1} = u(L) = 0` vanishes identically (`U = 0`),
producing a uniform `L ^ 2 / 4 > 0` error at the midpoint `L / 2` for every mesh refinement `m`. -/
theorem band_locking_quadratic_nonconvergence {m : ℕ} {L : ℝ} (hL : 0 < L)
    {t U : Fin (m + 2) → ℝ} (ht : StrictMono t) (ht0 : t 0 = 0)
    (htL : t (Fin.last (m + 1)) = L)
    (hU0 : U 0 = (fun x ↦ x * (L - x)) (t 0))
    (hUL : U (Fin.last (m + 1)) = (fun x ↦ x * (L - x)) (t (Fin.last (m + 1))))
    (hlock : ∀ k : Fin m,
      U k.castSucc.succ =
        (1 - capBandSplitRatio t k) * U k.castSucc.castSucc +
          capBandSplitRatio t k * U k.succ.succ) :
    (∀ j : Fin (m + 2), U j = 0) ∧
      |(fun x ↦ x * (L - x)) (L / 2) - 0| = L ^ 2 / 4 ∧
      0 < L ^ 2 / 4 := by
  have h0 : U 0 = 0 := by rw [hU0, ht0]; ring
  have hlast : U (Fin.last (m + 1)) = 0 := by rw [hUL, htL]; ring
  refine ⟨fun j ↦ ?_, ?_, by positivity⟩
  · rw [band_locking_global_affine ht hlock j, h0, hlast, sub_zero, mul_zero, add_zero]
  · have hpos : 0 ≤ (L / 2) * (L - L / 2) := by nlinarith
    rw [sub_zero, abs_of_nonneg hpos]
    ring

/-- **Needle contrast (`s = 0`, `main.tex:307–308`)**: when `s = 0`, the zero-stiff-mode relation
`U_{2r+1} = (1 - 0) * U_{2r} + 0 * U_{2r+2}` merges only each collapsed vertex pair `(2r, 2r + 1)`
and admits any arbitrary nodal profile `g : Fin (m + 1) → ℝ` across distinct needle pairs without
global affine locking. -/
theorem needle_band_arbitrary_profile {m : ℕ} (g : Fin (m + 1) → ℝ) :
    ∃ U : Fin (2 * (m + 1)) → ℝ,
      (∀ r : Fin (m + 1), U ⟨2 * r.1, by omega⟩ = g r) ∧
      (∀ r : Fin m,
        U ⟨2 * r.1 + 1, by omega⟩ =
          (1 - 0) * U ⟨2 * r.1, by omega⟩ + 0 * U ⟨2 * r.1 + 2, by omega⟩) := by
  refine ⟨fun j ↦ g ⟨j.1 / 2, by omega⟩, fun r ↦ ?_, fun r ↦ ?_⟩
  · exact congrArg g (Fin.ext (by dsimp only; omega))
  · simp only [sub_zero, one_mul, zero_mul, add_zero]
    exact congrArg g (Fin.ext (by dsimp only; omega))

end BandLocking

/-! ### 2. Scalar Rational-Linear Optimization Lemma (`\label{lem:opt}`, `main.tex:720–735`) -/

section OptimizationLemma

/-- **Lemma 5 (`\label{lem:opt}`, `main.tex:720–735`)**: for `a > 0` and `b > 0`, the function
`g(x) = a / x + b * x` (`invLinearFun a b`) has unique positive critical point and strict global
minimizer `x_min = √(a / b)` (`invLinearArgmin a b`) on `(0, ∞)`, with minimum value
`g(x_min) = 2 * √(a * b)`. -/
theorem lem_opt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < invLinearArgmin a b ∧
    deriv (invLinearFun a b) (invLinearArgmin a b) = 0 ∧
    invLinearFun a b (invLinearArgmin a b) = 2 * Real.sqrt (a * b) ∧
    IsMinOn (invLinearFun a b) (Set.Ioi 0) (invLinearArgmin a b) ∧
    ∀ x ∈ Set.Ioi (0 : ℝ), x ≠ invLinearArgmin a b →
      invLinearFun a b (invLinearArgmin a b) < invLinearFun a b x :=
  ⟨invLinearArgmin_pos ha hb,
    (deriv_invLinearFun_eq_zero_iff ha hb (invLinearArgmin_pos ha hb)).mpr rfl,
    invLinearFun_invLinearArgmin ha hb,
    (isStrictMinOn_invLinearFun ha hb).1,
    (isStrictMinOn_invLinearFun ha hb).2⟩

end OptimizationLemma

/-! ### 3. Optimal Band Tempering Parameter and `O(h)` Convergence (Theorem 6) -/

section TheoremSeven

/-- Unclipped optimal band diffusion parameter
`D_{unc} = (hbar / h^2) * (w_1 / w_2) * ((1 / C_c) * √(2 / 3))` minimizing
`g(D) = 4 |B| w_1^2 / D + 6 |B| C_c^2 (h^4 / hbar^2) w_2^2 D`. -/
def bandOptDUnclipped (C_c h hbar w1 w2 : ℝ) : ℝ :=
  (hbar / h ^ 2) * (w1 / w2) * ((1 / C_c) * Real.sqrt (2 / 3))

theorem bandOptDUnclipped_def (C_c h hbar w1 w2 : ℝ) :
    bandOptDUnclipped C_c h hbar w1 w2 =
      (hbar / h ^ 2) * (w1 / w2) * ((1 / C_c) * Real.sqrt (2 / 3)) := by rfl

/-- Clipped optimal band diffusion parameter `D = min(D_{unc}, 1)` in Theorem 6
(`\label{thm:FEM_modified_band_opt}`). -/
def bandOptD (C_c h hbar w1 w2 : ℝ) : ℝ :=
  min (bandOptDUnclipped C_c h hbar w1 w2) 1

theorem bandOptD_def (C_c h hbar w1 w2 : ℝ) :
    bandOptD C_c h hbar w1 w2 = min (bandOptDUnclipped C_c h hbar w1 w2) 1 := by rfl

/-- Explicit `O(h)` error constant `C` in `\eqref{thm:FEM_modified_band_opt:est2}`:
`2 √2 C_I |u|_{H^2(Ω \ B)} + 2 √2 6^{1/4} √(C_c L) √(|u|_{W^{1,∞}(B)} |u|_{W^{2,∞}(B)})`. -/
def bandErrorConst (C_I C_c L h2 w1 w2 : ℝ) : ℝ :=
  2 * Real.sqrt 2 * C_I * h2 +
    2 * Real.sqrt 2 * (6 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (C_c * L) * Real.sqrt (w1 * w2)

theorem bandErrorConst_def (C_I C_c L h2 w1 w2 : ℝ) :
    bandErrorConst C_I C_c L h2 w1 w2 =
      2 * Real.sqrt 2 * C_I * h2 +
        2 * Real.sqrt 2 * (6 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (C_c * L) *
          Real.sqrt (w1 * w2) := by rfl

/-- Literal display formula `D_{lit} = min((hbar / h^2) * (w_1 / w_2) * √(2 / (3 C_c)), 1)` printed
in `\eqref{thm:FEM_modified_band_opt:est}`. -/
def bandOptDLiteral (C_c h hbar w1 w2 : ℝ) : ℝ :=
  min ((hbar / h ^ 2) * (w1 / w2) * Real.sqrt (2 / (3 * C_c))) 1

theorem bandOptDLiteral_def (C_c h hbar w1 w2 : ℝ) :
    bandOptDLiteral C_c h hbar w1 w2 =
      min ((hbar / h ^ 2) * (w1 / w2) * Real.sqrt (2 / (3 * C_c))) 1 := by rfl

private lemma bandOptDUnclipped_eq_invLinearArgmin {C_c h hbar L w1 w2 : ℝ}
    (hh : 0 < h) (hhbar : 0 < hbar) (hCc : 0 < C_c) (hL : 0 < L) (hw1 : 0 < w1)
    (hw2 : 0 < w2) :
    bandOptDUnclipped C_c h hbar w1 w2 =
      invLinearArgmin (4 * hbar * L * w1 ^ 2) (6 * L * C_c ^ 2 * (h ^ 4 / hbar) * w2 ^ 2) := by
  rw [bandOptDUnclipped_def, invLinearArgmin_def]
  have hquot : (4 * hbar * L * w1 ^ 2) / (6 * L * C_c ^ 2 * (h ^ 4 / hbar) * w2 ^ 2) =
      ((hbar / h ^ 2) * (w1 / w2) * (1 / C_c)) ^ 2 * (2 / 3) := by
    field_simp [hh.ne', hhbar.ne', hCc.ne', hL.ne', hw2.ne']
    ring
  have hpos : 0 ≤ (hbar / h ^ 2) * (w1 / w2) * (1 / C_c) := by positivity
  rw [hquot, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos]
  ring

private lemma two_mul_sqrt_band_prod {C_c h hbar L w1 w2 : ℝ}
    (hhbar : 0 < hbar) (hCc : 0 ≤ C_c) (hL : 0 ≤ L) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) :
    2 * Real.sqrt ((4 * hbar * L * w1 ^ 2) * (6 * L * C_c ^ 2 * (h ^ 4 / hbar) * w2 ^ 2)) =
      4 * Real.sqrt 6 * C_c * L * h ^ 2 * w1 * w2 := by
  have hprod : (4 * hbar * L * w1 ^ 2) * (6 * L * C_c ^ 2 * (h ^ 4 / hbar) * w2 ^ 2) =
      (2 * C_c * L * h ^ 2 * w1 * w2) ^ 2 * 6 := by
    field_simp [hhbar.ne']
    ring
  have hnn : 0 ≤ 2 * C_c * L * h ^ 2 * w1 * w2 := by positivity
  rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn]
  ring

private lemma sq_six_rpow_quarter : ((6 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt 6 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
  norm_num [Real.sqrt_eq_rpow]

private lemma band_vol_bound {D vol hbar L C_c h w1 w2 : ℝ}
    (hD : 0 < D) (hhbar : 0 < hbar) (hvol : vol ≤ hbar * L) :
    (1 - D) ^ 2 * (4 / D) * vol * w1 ^ 2 + 6 * D * vol * C_c ^ 2 * (h ^ 4 / hbar ^ 2) * w2 ^ 2 ≤
      (1 - D) ^ 2 * ((4 * hbar * L * w1 ^ 2) / D) +
        (6 * L * C_c ^ 2 * (h ^ 4 / hbar) * w2 ^ 2) * D := by
  have h1 : (1 - D) ^ 2 * (4 / D) * vol * w1 ^ 2 ≤
      (1 - D) ^ 2 * (4 / D) * (hbar * L) * w1 ^ 2 := by gcongr
  have h2 : 6 * D * vol * C_c ^ 2 * (h ^ 4 / hbar ^ 2) * w2 ^ 2 ≤
      6 * D * (hbar * L) * C_c ^ 2 * (h ^ 4 / hbar ^ 2) * w2 ^ 2 := by gcongr
  have heq1 : (1 - D) ^ 2 * (4 / D) * (hbar * L) * w1 ^ 2 =
      (1 - D) ^ 2 * ((4 * hbar * L * w1 ^ 2) / D) := by field_simp [hD.ne']
  have heq2 : 6 * D * (hbar * L) * C_c ^ 2 * (h ^ 4 / hbar ^ 2) * w2 ^ 2 =
      (6 * L * C_c ^ 2 * (h ^ 4 / hbar) * w2 ^ 2) * D := by field_simp [hhbar.ne']
  linarith

/-- Core squared-energy bound of Theorem 6 across both `D_unc ≤ 1` and `1 < D_unc`: setting
`D = bandOptD ...`, the weighted squared `H^1` error is `O(h^2)` uniformly in `hbar`. -/
theorem thm_FEM_modified_band_opt_sq
    {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    (hmesh : IsConformingSimplicialMesh Ω mesh) {bandMesh : Finset MeshSimplex[2]}
    (hband : bandMesh ⊆ mesh) {α₀ h hbar C_c L : ℝ}
    (hh : 0 < h) (hhbar : 0 < hbar) (hCc : 2 ≤ C_c) (hα₀ : α₀ < Real.pi) (hL : 0 < L)
    (hvol : volume.real (bandSet bandMesh) ≤ hbar * L)
    (hbulk_ang : ∀ K ∈ bulkMesh mesh bandMesh, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hbulk_diam : ∀ K ∈ bulkMesh mesh bandMesh, Metric.diam K.closedInterior ≤ h)
    (hband_diam : ∀ K ∈ bandMesh, Metric.diam K.closedInterior ≤ h)
    (hband_alt : ∀ K ∈ bandMesh, hbar ≤ FiniteElement.simplexMinAltitude K)
    {f : Lp ℝ 2 (volume.restrict Ω)}
    {u : TauCeti.Wkp volume hmesh.openDomain ∞ 2}
    {u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2}
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict Ω] TauCeti.W1p.value u₀.1)
    (hweak : IsWeakPoissonSolution hmesh.openDomain f u₀)
    (hw1 : 0 < w1InfBandSeminorm hmesh hband u)
    (hw2 : 0 < w2InfBandSeminorm hmesh hband u)
    {u_h : ConformingP1Space hmesh}
    (htfem : IsTemperedFEMSolution hmesh bandMesh
      (bandOptD C_c h hbar (w1InfBandSeminorm hmesh hband u) (w2InfBandSeminorm hmesh hband u))
      f u_h) :
    let w1 := w1InfBandSeminorm hmesh hband u
    let w2 := w2InfBandSeminorm hmesh hband u
    let D := bandOptD C_c h hbar w1 w2
    0 < D ∧ D ≤ 1 ∧
      h1BulkErrorSq hmesh bandMesh u u_h + D * h1BandErrorSq hmesh bandMesh u u_h ≤
        4 * (FiniteElement.maxAngleInterpConst α₀) ^ 2 * h ^ 2 *
            h2BulkSeminormSq hmesh bandMesh u +
          4 * Real.sqrt 6 * C_c * L * h ^ 2 * w1 * w2 := by
  intro w1 w2 D
  have hCc_pos : 0 < C_c := by linarith
  let D_unc := bandOptDUnclipped C_c h hbar w1 w2
  have hD_unc_pos : 0 < D_unc := by
    dsimp only [D_unc]; rw [bandOptDUnclipped_def]; positivity
  have hD_pos : 0 < D := by dsimp only [D]; rw [bandOptD_def]; exact lt_min hD_unc_pos one_pos
  have hD_le_one : D ≤ 1 := by dsimp only [D]; rw [bandOptD_def]; exact min_le_right _ 1
  refine ⟨hD_pos, hD_le_one, ?_⟩
  have hsh := thm_FEM_modified_sharp hmesh hband hD_pos hα₀ hhbar hCc hbulk_ang hbulk_diam
    hband_diam hband_alt hu hweak htfem
  let a := 4 * hbar * L * w1 ^ 2
  let b := 6 * L * C_c ^ 2 * (h ^ 4 / hbar) * w2 ^ 2
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hvol_bound :
      (1 - D) ^ 2 * (4 / D) * volume.real (bandSet bandMesh) * w1 ^ 2 +
        6 * D * volume.real (bandSet bandMesh) * C_c ^ 2 * (h ^ 4 / hbar ^ 2) * w2 ^ 2 ≤
      (1 - D) ^ 2 * (a / D) + b * D :=
    band_vol_bound hD_pos hhbar hvol
  have hD_unc_arg : D_unc = invLinearArgmin a b :=
    bandOptDUnclipped_eq_invLinearArgmin hh hhbar hCc_pos hL hw1 hw2
  have hmin_val : 2 * Real.sqrt (a * b) = 4 * Real.sqrt 6 * C_c * L * h ^ 2 * w1 * w2 :=
    two_mul_sqrt_band_prod hhbar hCc_pos.le hL.le hw1.le hw2.le
  have hband_opt : (1 - D) ^ 2 * (a / D) + b * D ≤
      4 * Real.sqrt 6 * C_c * L * h ^ 2 * w1 * w2 := by
    rcases le_or_gt D_unc 1 with h_le | h_gt
    · have hD_eq : D = D_unc := by dsimp only [D]; rw [bandOptD_def]; exact min_eq_left h_le
      have h1D : (1 - D) ^ 2 ≤ 1 := by nlinarith
      calc (1 - D) ^ 2 * (a / D) + b * D
          ≤ 1 * (a / D) + b * D := by gcongr
        _ = invLinearFun a b D := by rw [one_mul, invLinearFun_def]
        _ = invLinearFun a b (invLinearArgmin a b) := by rw [hD_eq, hD_unc_arg]
        _ = 2 * Real.sqrt (a * b) := (lem_opt ha_pos hb_pos).2.2.1
        _ = 4 * Real.sqrt 6 * C_c * L * h ^ 2 * w1 * w2 := hmin_val
    · have hD_eq : D = 1 := by dsimp only [D]; rw [bandOptD_def]; exact min_eq_right h_gt.le
      rw [hD_eq, sub_self, zero_pow two_ne_zero, zero_mul, zero_add, mul_one]
      have h1_lt_ab : 1 < a / b := by
        rw [hD_unc_arg, invLinearArgmin_def] at h_gt
        have hsq := pow_lt_pow_left₀ h_gt zero_le_one two_ne_zero
        rwa [one_pow, Real.sq_sqrt (div_nonneg ha_pos.le hb_pos.le)] at hsq
      have hb_lt_a : b < a := by simpa only [one_mul] using (lt_div_iff₀ hb_pos).mp h1_lt_ab
      have hb_le_sqrt : b ≤ Real.sqrt (a * b) :=
        (sq_le_sq₀ hb_pos.le (Real.sqrt_nonneg _)).mp <| by
          rw [Real.sq_sqrt (mul_pos ha_pos hb_pos).le]
          nlinarith
      linarith [Real.sqrt_nonneg (a * b)]
  linarith

/-- **Theorem 6 (`\label{thm:FEM_modified_band_opt}`, `\eqref{thm:FEM_modified_band_opt:est}`,
`\eqref{thm:FEM_modified_band_opt:est2}`)**: for a band of thin elements of measure
`|B| ≤ hbar * L` (`0 < hbar`, `0 < L`), setting `D = bandOptD ...` yields `0 < D ≤ 1` and global
`O(h)` tempered energy convergence with explicit constant `bandErrorConst` completely independent
of `hbar`. -/
theorem thm_FEM_modified_band_opt
    {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    (hmesh : IsConformingSimplicialMesh Ω mesh) {bandMesh : Finset MeshSimplex[2]}
    (hband : bandMesh ⊆ mesh) {α₀ h hbar C_c L : ℝ}
    (hh : 0 < h) (hhbar : 0 < hbar) (hCc : 2 ≤ C_c) (hα₀ : α₀ < Real.pi) (hL : 0 < L)
    (hvol : volume.real (bandSet bandMesh) ≤ hbar * L)
    (hbulk_ang : ∀ K ∈ bulkMesh mesh bandMesh, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hbulk_diam : ∀ K ∈ bulkMesh mesh bandMesh, Metric.diam K.closedInterior ≤ h)
    (hband_diam : ∀ K ∈ bandMesh, Metric.diam K.closedInterior ≤ h)
    (hband_alt : ∀ K ∈ bandMesh, hbar ≤ FiniteElement.simplexMinAltitude K)
    {f : Lp ℝ 2 (volume.restrict Ω)}
    {u : TauCeti.Wkp volume hmesh.openDomain ∞ 2}
    {u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2}
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict Ω] TauCeti.W1p.value u₀.1)
    (hweak : IsWeakPoissonSolution hmesh.openDomain f u₀)
    (hw1 : 0 < w1InfBandSeminorm hmesh hband u)
    (hw2 : 0 < w2InfBandSeminorm hmesh hband u)
    {u_h : ConformingP1Space hmesh}
    (htfem : IsTemperedFEMSolution hmesh bandMesh
      (bandOptD C_c h hbar (w1InfBandSeminorm hmesh hband u) (w2InfBandSeminorm hmesh hband u))
      f u_h) :
    let w1 := w1InfBandSeminorm hmesh hband u
    let w2 := w2InfBandSeminorm hmesh hband u
    let D := bandOptD C_c h hbar w1 w2
    0 < D ∧ D ≤ 1 ∧
      h1BulkError hmesh bandMesh u u_h + Real.sqrt D * h1BandError hmesh bandMesh u u_h ≤
        bandErrorConst (FiniteElement.maxAngleInterpConst α₀) C_c L
          (h2BulkSeminorm hmesh bandMesh u) w1 w2 * h := by
  intro w1 w2 D
  obtain ⟨hD_pos, hD_le, hsq⟩ := thm_FEM_modified_band_opt_sq hmesh hband hh hhbar hCc hα₀ hL
    hvol hbulk_ang hbulk_diam hband_diam hband_alt hu hweak hw1 hw2 htfem
  let C_I := FiniteElement.maxAngleInterpConst α₀
  let h2 := h2BulkSeminorm hmesh bandMesh u
  refine ⟨hD_pos, hD_le, ?_⟩
  have hCc_pos : 0 < C_c := by linarith
  have hCI_nn : 0 ≤ C_I := (FiniteElement.maxAngleInterpConst_pos hα₀).le
  have hh2_nn : 0 ≤ h2 := h2BulkSeminorm_nonneg hmesh bandMesh u
  let c_bulk := 2 * C_I * h2 * h
  let c_band := 2 * (6 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (C_c * L) * Real.sqrt (w1 * w2) * h
  have hc_bulk_sq : c_bulk ^ 2 = 4 * C_I ^ 2 * h ^ 2 * h2BulkSeminormSq hmesh bandMesh u := by
    dsimp only [c_bulk, h2]
    rw [mul_pow, mul_pow, mul_pow, h2BulkSeminorm_sq]
    ring
  have hc_band_sq : c_band ^ 2 = 4 * Real.sqrt 6 * C_c * L * h ^ 2 * w1 * w2 := by
    dsimp only [c_band]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_six_rpow_quarter,
      Real.sq_sqrt (by positivity : 0 ≤ C_c * L), Real.sq_sqrt (by positivity : 0 ≤ w1 * w2)]
    ring
  have hlhs_sq : (h1BulkError hmesh bandMesh u u_h) ^ 2 +
      (Real.sqrt D * h1BandError hmesh bandMesh u u_h) ^ 2 =
      h1BulkErrorSq hmesh bandMesh u u_h + D * h1BandErrorSq hmesh bandMesh u u_h := by
    rw [h1BulkError_sq, mul_pow, Real.sq_sqrt hD_pos.le, h1BandError_sq]
  have hsum_le := add_le_sqrt_two_mul_add_of_sq_add_sq_le (c := c_bulk) (d := c_band)
    (h1BulkError_nonneg hmesh bandMesh u u_h)
    (mul_nonneg (Real.sqrt_nonneg D) (h1BandError_nonneg hmesh bandMesh u u_h))
    (by positivity) (by positivity) (by linarith)
  refine hsum_le.trans_eq ?_
  dsimp only [c_bulk, c_band]
  rw [bandErrorConst_def]
  ring

/-- **Witness for `C_c` exponent discrepancy on `planarCircumradiusConst`
(`\eqref{thm:FEM_modified_band_opt:4}`)**: for the canonical planar constant
`C_c = FiniteElement.planarCircumradiusConst = 2√2 + 2 > 4`, the literal factor `√(2 / (3 C_c))`
strictly exceeds the exact minimizer factor `(1 / C_c) √(2 / 3) = √(4 / (6 C_c^2))`, so
evaluating `invLinearFun` at the unclipped literal choice strictly exceeds the global minimum. -/
theorem bandOptD_literal_ne_argmin_witness :
    let C_c := FiniteElement.planarCircumradiusConst
    Real.sqrt (2 / (3 * C_c)) ≠ Real.sqrt (4 / (6 * C_c ^ 2)) ∧
    Real.sqrt (2 / (3 * C_c)) ≠ (1 / C_c) * Real.sqrt (2 / 3) ∧
    ∀ {h hbar L w1 w2 : ℝ}, 0 < h → 0 < hbar → 0 < L → 0 < w1 → 0 < w2 →
      invLinearFun (4 * hbar * L * w1 ^ 2) (6 * L * C_c ^ 2 * (h ^ 4 / hbar) * w2 ^ 2)
        (bandOptDUnclipped C_c h hbar w1 w2) <
      invLinearFun (4 * hbar * L * w1 ^ 2) (6 * L * C_c ^ 2 * (h ^ 4 / hbar) * w2 ^ 2)
        ((hbar / h ^ 2) * (w1 / w2) * Real.sqrt (2 / (3 * C_c))) := by
  intro C_c
  have h4 : 4 < C_c := FiniteElement.four_lt_planarCircumradiusConst
  have hCc_pos : 0 < C_c := by linarith
  have h1_lt : 1 < C_c := by linarith
  have hrad_eq : Real.sqrt (4 / (6 * C_c ^ 2)) = (1 / C_c) * Real.sqrt (2 / 3) := by
    have hq : 4 / (6 * C_c ^ 2) = (1 / C_c) ^ 2 * (2 / 3) := by
      field_simp [hCc_pos.ne']; ring
    rw [hq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hlt_rad : Real.sqrt (4 / (6 * C_c ^ 2)) < Real.sqrt (2 / (3 * C_c)) := by
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hne1 : Real.sqrt (2 / (3 * C_c)) ≠ Real.sqrt (4 / (6 * C_c ^ 2)) := hlt_rad.ne'
  have hne2 : Real.sqrt (2 / (3 * C_c)) ≠ (1 / C_c) * Real.sqrt (2 / 3) := by
    rwa [hrad_eq] at hne1
  refine ⟨hne1, hne2, fun {h hbar L w1 w2} hh hhbar hL hw1 hw2 ↦ ?_⟩
  let a := 4 * hbar * L * w1 ^ 2
  let b := 6 * L * C_c ^ 2 * (h ^ 4 / hbar) * w2 ^ 2
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have harg := bandOptDUnclipped_eq_invLinearArgmin hh hhbar hCc_pos hL hw1 hw2
  rw [harg]
  refine (lem_opt ha hb).2.2.2.2 _ (Set.mem_Ioi.mpr (by positivity)) ?_
  rw [← harg, bandOptDUnclipped_def]
  intro heq
  have hfac : 0 < (hbar / h ^ 2) * (w1 / w2) := by positivity
  exact hne2 (mul_left_cancel₀ hfac.ne' heq)

private lemma literal_D_scalar_bound {C_c a b : ℝ} (hCc : 0 < C_c) (ha : 0 < a) (hb : 0 < b) :
    let D := min (Real.sqrt C_c * invLinearArgmin a b) 1
    let q := (Real.sqrt C_c + 1 / Real.sqrt C_c) / 2
    1 ≤ q ∧ (1 - D) ^ 2 * (a / D) + b * D ≤ q ^ 2 * (2 * Real.sqrt (a * b)) := by
  intro D q
  have hsqrtC_pos : 0 < Real.sqrt C_c := Real.sqrt_pos.mpr hCc
  have hq_ge_one : 1 ≤ q := by
    dsimp only [q]
    have hdiv : 2 * Real.sqrt C_c ≤ C_c + 1 := by
      have hc := Real.sq_sqrt hCc.le
      nlinarith [sq_nonneg (Real.sqrt C_c - 1)]
    rw [le_div_iff₀ two_pos]
    have hsum : Real.sqrt C_c + 1 / Real.sqrt C_c = (C_c + 1) / Real.sqrt C_c := by
      field_simp [hsqrtC_pos.ne']; rw [Real.sq_sqrt hCc.le]
    rw [hsum, le_div_iff₀ hsqrtC_pos]; linarith
  refine ⟨hq_ge_one, ?_⟩
  have hq_le_q2 : q ≤ q ^ 2 := by nlinarith
  suffices h_q : (1 - D) ^ 2 * (a / D) + b * D ≤ q * (2 * Real.sqrt (a * b)) by
    exact h_q.trans (mul_le_mul_of_nonneg_right hq_le_q2 (by positivity))
  rcases le_or_gt (Real.sqrt C_c * invLinearArgmin a b) 1 with h_le | h_gt
  · have hD_eq : D = Real.sqrt C_c * invLinearArgmin a b := min_eq_left h_le
    have hD_pos : 0 < D := by rw [hD_eq]; exact mul_pos hsqrtC_pos (invLinearArgmin_pos ha hb)
    have h1D : (1 - D) ^ 2 ≤ 1 := by nlinarith
    calc (1 - D) ^ 2 * (a / D) + b * D
        ≤ 1 * (a / D) + b * D := by gcongr
      _ = a / (Real.sqrt C_c * invLinearArgmin a b) +
            b * (Real.sqrt C_c * invLinearArgmin a b) := by rw [one_mul, hD_eq]
      _ = q * (2 * Real.sqrt (a * b)) := by
          dsimp only [q]
          rw [invLinearArgmin_def, Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
          field_simp [hsqrtC_pos.ne', (Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne']
          rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, Real.sq_sqrt hCc.le]
          ring
  · have hD_eq : D = 1 := min_eq_right h_gt.le
    rw [hD_eq, sub_self, zero_pow two_ne_zero, zero_mul, zero_add, mul_one]
    rw [invLinearArgmin_def] at h_gt
    have hsq := pow_lt_pow_left₀ h_gt zero_le_one two_ne_zero
    rw [one_pow, mul_pow, Real.sq_sqrt hCc.le, Real.sq_sqrt (div_nonneg ha.le hb.le),
      ← mul_div_assoc] at hsq
    have hb_lt : b < C_c * a := by simpa only [one_mul] using (lt_div_iff₀ hb).mp hsq
    have hb2 : b ^ 2 ≤ (Real.sqrt C_c * Real.sqrt (a * b)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hCc.le, Real.sq_sqrt (mul_pos ha hb).le]
      nlinarith
    have hb_le : b ≤ Real.sqrt C_c * Real.sqrt (a * b) :=
      (sq_le_sq₀ hb.le (by positivity)).mp hb2
    have hle_2q : Real.sqrt C_c ≤ 2 * q := by
      dsimp only [q]; linarith [div_pos one_pos hsqrtC_pos]
    calc b ≤ Real.sqrt C_c * Real.sqrt (a * b) := hb_le
      _ ≤ (2 * q) * Real.sqrt (a * b) := mul_le_mul_of_nonneg_right hle_2q (Real.sqrt_nonneg _)
      _ = q * (2 * Real.sqrt (a * b)) := by ring

/-- **Literal-`D` `O(h)` convergence (`thm_FEM_modified_band_opt_literal_D`)**: using the literal
printed formula `D_{lit} = min((hbar / h^2) * (w_1 / w_2) * √(2 / (3 C_c)), 1)` still achieves
uniform `O(h)` convergence, with the band error term scaled by `(√C_c + 1 / √C_c) / 2`. -/
theorem thm_FEM_modified_band_opt_literal_D
    {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    (hmesh : IsConformingSimplicialMesh Ω mesh) {bandMesh : Finset MeshSimplex[2]}
    (hband : bandMesh ⊆ mesh) {α₀ h hbar C_c L : ℝ}
    (hh : 0 < h) (hhbar : 0 < hbar) (hCc : 2 ≤ C_c) (hα₀ : α₀ < Real.pi) (hL : 0 < L)
    (hvol : volume.real (bandSet bandMesh) ≤ hbar * L)
    (hbulk_ang : ∀ K ∈ bulkMesh mesh bandMesh, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hbulk_diam : ∀ K ∈ bulkMesh mesh bandMesh, Metric.diam K.closedInterior ≤ h)
    (hband_diam : ∀ K ∈ bandMesh, Metric.diam K.closedInterior ≤ h)
    (hband_alt : ∀ K ∈ bandMesh, hbar ≤ FiniteElement.simplexMinAltitude K)
    {f : Lp ℝ 2 (volume.restrict Ω)}
    {u : TauCeti.Wkp volume hmesh.openDomain ∞ 2}
    {u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2}
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict Ω] TauCeti.W1p.value u₀.1)
    (hweak : IsWeakPoissonSolution hmesh.openDomain f u₀)
    (hw1 : 0 < w1InfBandSeminorm hmesh hband u)
    (hw2 : 0 < w2InfBandSeminorm hmesh hband u)
    {u_h : ConformingP1Space hmesh}
    (htfem : IsTemperedFEMSolution hmesh bandMesh
      (bandOptDLiteral C_c h hbar (w1InfBandSeminorm hmesh hband u)
        (w2InfBandSeminorm hmesh hband u)) f u_h) :
    let w1 := w1InfBandSeminorm hmesh hband u
    let w2 := w2InfBandSeminorm hmesh hband u
    let D := bandOptDLiteral C_c h hbar w1 w2
    let q := (Real.sqrt C_c + 1 / Real.sqrt C_c) / 2
    0 < D ∧ D ≤ 1 ∧
      h1BulkError hmesh bandMesh u u_h + Real.sqrt D * h1BandError hmesh bandMesh u u_h ≤
        (2 * Real.sqrt 2 * FiniteElement.maxAngleInterpConst α₀ *
            h2BulkSeminorm hmesh bandMesh u +
          q * (2 * Real.sqrt 2 * (6 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (C_c * L) *
            Real.sqrt (w1 * w2))) * h := by
  intro w1 w2 D q
  have hCc_pos : 0 < C_c := by linarith
  have hsqrtC_pos : 0 < Real.sqrt C_c := Real.sqrt_pos.mpr hCc_pos
  let D_lit_unc := (hbar / h ^ 2) * (w1 / w2) * Real.sqrt (2 / (3 * C_c))
  have hD_lit_pos : 0 < D_lit_unc := by positivity
  have hD_pos : 0 < D := by
    dsimp only [D]; rw [bandOptDLiteral_def]; exact lt_min hD_lit_pos one_pos
  have hD_le_one : D ≤ 1 := by dsimp only [D]; rw [bandOptDLiteral_def]; exact min_le_right _ 1
  refine ⟨hD_pos, hD_le_one, ?_⟩
  have hsh := thm_FEM_modified_sharp hmesh hband hD_pos hα₀ hhbar hCc hbulk_ang hbulk_diam
    hband_diam hband_alt hu hweak htfem
  let a := 4 * hbar * L * w1 ^ 2
  let b := 6 * L * C_c ^ 2 * (h ^ 4 / hbar) * w2 ^ 2
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hvol_bound :
      (1 - D) ^ 2 * (4 / D) * volume.real (bandSet bandMesh) * w1 ^ 2 +
        6 * D * volume.real (bandSet bandMesh) * C_c ^ 2 * (h ^ 4 / hbar ^ 2) * w2 ^ 2 ≤
      (1 - D) ^ 2 * (a / D) + b * D :=
    band_vol_bound hD_pos hhbar hvol
  have hrel : D = min (Real.sqrt C_c * invLinearArgmin a b) 1 := by
    dsimp only [D]
    rw [bandOptDLiteral_def, ← bandOptDUnclipped_eq_invLinearArgmin hh hhbar hCc_pos hL hw1 hw2,
      bandOptDUnclipped_def]
    congr 1
    have hrad : Real.sqrt (2 / (3 * C_c)) = Real.sqrt C_c * ((1 / C_c) * Real.sqrt (2 / 3)) := by
      have h1 : 2 / (3 * C_c) = (1 / C_c) * (2 / 3) := by ring
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one]
      field_simp [hsqrtC_pos.ne', hCc_pos.ne']
      rw [Real.sq_sqrt hCc_pos.le]
    rw [hrad]; ring
  obtain ⟨hq_ge_one, hscal⟩ := literal_D_scalar_bound hCc_pos ha_pos hb_pos
  have hband_lit : (1 - D) ^ 2 * (a / D) + b * D ≤
      q ^ 2 * (4 * Real.sqrt 6 * C_c * L * h ^ 2 * w1 * w2) := by
    rw [hrel]
    exact hscal.trans_eq (by rw [two_mul_sqrt_band_prod hhbar hCc_pos.le hL.le hw1.le hw2.le])
  let C_I := FiniteElement.maxAngleInterpConst α₀
  let h2 := h2BulkSeminorm hmesh bandMesh u
  have hCI_nn : 0 ≤ C_I := (FiniteElement.maxAngleInterpConst_pos hα₀).le
  have hh2_nn : 0 ≤ h2 := h2BulkSeminorm_nonneg hmesh bandMesh u
  have hq_nn : 0 ≤ q := zero_le_one.trans hq_ge_one
  let c_bulk := 2 * C_I * h2 * h
  let c_band := q * (2 * (6 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (C_c * L) * Real.sqrt (w1 * w2)) * h
  have hc_bulk_sq : c_bulk ^ 2 = 4 * C_I ^ 2 * h ^ 2 * h2BulkSeminormSq hmesh bandMesh u := by
    dsimp only [c_bulk, h2]; rw [mul_pow, mul_pow, mul_pow, h2BulkSeminorm_sq]; ring
  have hc_band_sq : c_band ^ 2 = q ^ 2 * (4 * Real.sqrt 6 * C_c * L * h ^ 2 * w1 * w2) := by
    dsimp only [c_band]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, sq_six_rpow_quarter,
      Real.sq_sqrt (by positivity : 0 ≤ C_c * L), Real.sq_sqrt (by positivity : 0 ≤ w1 * w2)]
    ring
  have hlhs_sq : (h1BulkError hmesh bandMesh u u_h) ^ 2 +
      (Real.sqrt D * h1BandError hmesh bandMesh u u_h) ^ 2 =
      h1BulkErrorSq hmesh bandMesh u u_h + D * h1BandErrorSq hmesh bandMesh u u_h := by
    rw [h1BulkError_sq, mul_pow, Real.sq_sqrt hD_pos.le, h1BandError_sq]
  have hsum_le := add_le_sqrt_two_mul_add_of_sq_add_sq_le (c := c_bulk) (d := c_band)
    (h1BulkError_nonneg hmesh bandMesh u u_h)
    (mul_nonneg (Real.sqrt_nonneg D) (h1BandError_nonneg hmesh bandMesh u u_h))
    (by positivity) (by positivity) (by linarith)
  refine hsum_le.trans_eq ?_
  dsimp only [c_bulk, c_band]
  ring

end TheoremSeven

/-! ### 4. Optimal Minimum Jacobian `J_{min,opt} ~ h^3` (`\eqref{eq:Jminopt}`) -/

section OptimalJacobianScaling

/-- **Optimal `J_{min,opt} ~ h^3` scaling (`\eqref{eq:Jminopt}`, `main.tex:812–818`)**: for a planar
band element of base `h` and altitude `hbar` (`J = 2 |K| = h * hbar`, or area `h * hbar / 2`), the
ratio `J_{min,opt} = J / D_{unc}` is proportional to `h ^ 3` and completely independent of both the
degenerate width `hbar` and the band length `L` (both for the exact minimizer and for the literal
display formula). -/
theorem jminOpt_2D_eq {C_c h hbar w1 w2 : ℝ}
    (hh : 0 < h) (hhbar : 0 < hbar) (hCc : 0 < C_c) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    (h * hbar) / bandOptDUnclipped C_c h hbar w1 w2 =
      h ^ 3 * (w2 / w1) * C_c * Real.sqrt (3 / 2) ∧
    ((h * hbar) / 2) / bandOptDUnclipped C_c h hbar w1 w2 =
      h ^ 3 * (w2 / w1) * C_c * Real.sqrt (3 / 8) ∧
    (h * hbar) / ((hbar / h ^ 2) * (w1 / w2) * Real.sqrt (2 / (3 * C_c))) =
      h ^ 3 * (w2 / w1) * Real.sqrt (3 * C_c / 2) := by
  have hs23_pos : 0 < Real.sqrt (2 / 3) := by positivity
  have hprod_sqrt : Real.sqrt (2 / 3) * Real.sqrt (3 / 2) = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [bandOptDUnclipped_def, div_eq_iff (by positivity)]
    exact (calc h ^ 3 * (w2 / w1) * C_c * Real.sqrt (3 / 2) *
            ((hbar / h ^ 2) * (w1 / w2) * ((1 / C_c) * Real.sqrt (2 / 3)))
        = (h * hbar) * ((h ^ 2 / h ^ 2) * (w2 / w1 * (w1 / w2)) * (C_c * (1 / C_c))) *
            (Real.sqrt (2 / 3) * Real.sqrt (3 / 2)) := by ring
      _ = h * hbar := by
          rw [hprod_sqrt]
          field_simp [hh.ne', hw1.ne', hw2.ne', hCc.ne']).symm
  · rw [bandOptDUnclipped_def]
    have hs38 : Real.sqrt (3 / 8) = Real.sqrt (3 / 2) / 2 := by
      have hq : (3 : ℝ) / 8 = (3 / 2) / 2 ^ 2 := by norm_num
      rw [hq, Real.sqrt_div (by norm_num), Real.sqrt_sq zero_le_two]
    rw [hs38, div_eq_iff (by positivity)]
    exact (calc h ^ 3 * (w2 / w1) * C_c * (Real.sqrt (3 / 2) / 2) *
            ((hbar / h ^ 2) * (w1 / w2) * ((1 / C_c) * Real.sqrt (2 / 3)))
        = ((h * hbar) / 2) * ((h ^ 2 / h ^ 2) * (w2 / w1 * (w1 / w2)) * (C_c * (1 / C_c))) *
            (Real.sqrt (2 / 3) * Real.sqrt (3 / 2)) := by ring
      _ = (h * hbar) / 2 := by
          rw [hprod_sqrt]
          field_simp [hh.ne', hw1.ne', hw2.ne', hCc.ne']).symm
  · have hrad_pos : 0 < Real.sqrt (2 / (3 * C_c)) := by positivity
    have hprod_lit : Real.sqrt (2 / (3 * C_c)) * Real.sqrt (3 * C_c / 2) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have h1 : 2 / (3 * C_c) * (3 * C_c / 2) = 1 := by field_simp [hCc.ne']
      rw [h1, Real.sqrt_one]
    rw [div_eq_iff (by positivity)]
    exact (calc h ^ 3 * (w2 / w1) * Real.sqrt (3 * C_c / 2) *
            (hbar / h ^ 2 * (w1 / w2) * Real.sqrt (2 / (3 * C_c)))
        = (h * hbar) * ((h ^ 2 / h ^ 2) * (w2 / w1 * (w1 / w2))) *
            (Real.sqrt (2 / (3 * C_c)) * Real.sqrt (3 * C_c / 2)) := by ring
      _ = h * hbar := by
          rw [hprod_lit]
          field_simp [hh.ne', hw1.ne', hw2.ne']).symm

/-- Direct connection to `LocalMapping.jacDet`: for any triangle `K` of area `h * hbar / 2`,
`|jacDet K| / bandOptDUnclipped C_c h hbar w1 w2 = h ^ 3 * (w2 / w1) * C_c * √(3 / 2)`. -/
theorem abs_jacDet_div_bandOptDUnclipped (K : Affine.Triangle ℝ Euc[2])
    {C_c h hbar w1 w2 : ℝ} (hh : 0 < h) (hhbar : 0 < hbar) (hCc : 0 < C_c)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (harea : volume.real K.closedInterior = h * hbar / 2) :
    |jacDet K| / bandOptDUnclipped C_c h hbar w1 w2 =
      h ^ 3 * (w2 / w1) * C_c * Real.sqrt (3 / 2) := by
  have hj : |jacDet K| = h * hbar := by
    rw [abs_jacDet_eq_two_mul_area, harea]; ring
  rw [hj]
  exact (jminOpt_2D_eq hh hhbar hCc hw1 hw2).1

end OptimalJacobianScaling

/-! ### 5. Anisotropic Fubini–Poincaré `L^2(Ω)` `O(h)` Bound (`\eqref{est:Poincare}`) -/

section AnisotropicPoincareL2

private def slabCoordChart {n : ℕ} (i : Fin (n + 1)) (z : ℝ × (Fin n → ℝ)) : Euc[n + 1] :=
  WithLp.toLp 2 (i.insertNth z.1 z.2)

private lemma slabCoordChart_apply_same {n : ℕ} (i : Fin (n + 1)) (z : ℝ × (Fin n → ℝ)) :
    (slabCoordChart i z).ofLp i = z.1 := by
  simp [slabCoordChart]

private lemma slabCoordChart_eq_add_smul_single {n : ℕ} (i : Fin (n + 1))
    (y : Fin n → ℝ) (t : ℝ) :
    slabCoordChart i (t, y) =
      WithLp.toLp 2 (i.insertNth (0 : ℝ) y) + t • EuclideanSpace.single i (1 : ℝ) := by
  have hpi : i.insertNth t y = i.insertNth (0 : ℝ) y + t • Pi.single i (1 : ℝ) := by
    funext j; refine Fin.succAboveCases i ?_ ?_ j <;> simp
  simp [slabCoordChart, hpi]

private lemma measurePreserving_slabCoordChart {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (slabCoordChart i) (volume.prod volume) volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      (volume : Measure (Fin (n + 1) → ℝ)) := by
    simpa [volume_pi] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) i).symm
  exact (PiLp.volume_preserving_toLp (Fin (n + 1))).comp h1

private lemma lintegral_eq_lintegral_slabCoordChart {n : ℕ} (i : Fin (n + 1))
    {w : Euc[n + 1] → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ x, w x = ∫⁻ y, ∫⁻ t, w (slabCoordChart i (t, y)) := by
  rw [← (measurePreserving_slabCoordChart i).lintegral_comp hw]
  exact lintegral_prod_symm (fun z => w (slabCoordChart i z))
    (hw.comp (measurePreserving_slabCoordChart i).measurable).aemeasurable

private lemma add_rpow_two_le_two_mul_ennreal (X Y : ℝ≥0∞) :
    (X + Y) ^ (2 : ℝ) ≤ 2 * X ^ (2 : ℝ) + 2 * Y ^ (2 : ℝ) := by
  norm_cast
  by_cases hX : X = ∞
  · subst hX; simp
  by_cases hY : Y = ∞
  · subst hY; simp
  lift X to ℝ≥0 using hX
  lift Y to ℝ≥0 using hY
  change (((X + Y) ^ 2 : ℝ≥0) : ℝ≥0∞) ≤ ((2 * X ^ 2 + 2 * Y ^ 2 : ℝ≥0) : ℝ≥0∞)
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg ((X : ℝ) - (Y : ℝ))]

private lemma one_dim_anisotropic_lintegral {g g' : ℝ → ℝ} {a b c hbar : ℝ}
    (hab : a ≤ b) (hhbar : 0 ≤ hbar)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g')
    (hsupp : Function.support g ⊆ Set.Icc a b)
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Set.Icc c (c + hbar)) :
    ∫⁻ t, ‖g t‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 * (b - a) ^ 2) * (∫⁻ t in Sᶜ, ‖g' t‖ₑ ^ (2 : ℝ)) +
        ENNReal.ofReal (2 * (b - a) * min (b - a) hbar) * (∫⁻ t in S, ‖g' t‖ₑ ^ (2 : ℝ)) := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hg t).continuousAt
  have hga : g a = 0 := by
    refine tendsto_nhds_unique (f := g) (l := 𝓝[<] a) hgc.continuousAt.continuousWithinAt.tendsto ?_
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    by_contra hne
    exact absurd (hsupp (Function.mem_support.mpr fun h0 ↦ hne h0.symm)).1 (not_le.mpr ht)
  have hsupp_rpow : Function.support (fun t ↦ ‖g t‖ₑ ^ (2 : ℝ)) ⊆ Set.Ioc a b := by
    intro t ht
    have hgt : g t ≠ 0 := fun h0 ↦ ht (by simp [h0])
    have htm := hsupp (Function.mem_support.mpr hgt)
    exact ⟨htm.1.lt_of_ne fun he ↦ hgt (he ▸ hga), htm.2⟩
  have hC1 : ContDiff ℝ 1 g :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hg x).differentiableAt,
      (funext fun x ↦ (hg x).deriv) ▸ hg'⟩
  have hderiv_eq : deriv g = g' := funext fun x ↦ (hg x).deriv
  have hpt : ∀ t ∈ Set.Ioc a b,
      ‖g t‖ₑ ≤ (∫⁻ s in Set.Ioc a b \ S, ‖g' s‖ₑ) + (∫⁻ s in Set.Ioc a b ∩ S, ‖g' s‖ₑ) := by
    intro t ht
    have h1 : ‖g t‖ₑ ≤ ∫⁻ s in Set.Ioc a b, ‖g' s‖ₑ := calc
      ‖g t‖ₑ = ‖g t - g a‖ₑ := by rw [hga, sub_zero]
      _ ≤ ∫⁻ s in Set.Icc a t, ‖deriv g s‖ₑ :=
        eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hC1.contDiffOn ht.1.le
      _ = ∫⁻ s in Set.Ioc a t, ‖g' s‖ₑ := by rw [hderiv_eq, setLIntegral_congr Ioc_ae_eq_Icc]
      _ ≤ ∫⁻ s in Set.Ioc a b, ‖g' s‖ₑ := lintegral_mono_set (Ioc_subset_Ioc_right ht.2)
    have hunion : Set.Ioc a b = (Set.Ioc a b \ S) ∪ (Set.Ioc a b ∩ S) :=
      (Set.sdiff_union_inter (Set.Ioc a b) S).symm
    have hdisj : Disjoint (Set.Ioc a b \ S) (Set.Ioc a b ∩ S) :=
      disjoint_sdiff_self_left.mono_right Set.inter_subset_right
    rw [hunion, lintegral_union (measurableSet_Ioc.inter hS_meas) hdisj] at h1
    exact h1
  let I₁ := ∫⁻ s in Set.Ioc a b \ S, ‖g' s‖ₑ
  let I₂ := ∫⁻ s in Set.Ioc a b ∩ S, ‖g' s‖ₑ
  have hcs1 : I₁ ^ (2 : ℝ) ≤
      ENNReal.ofReal (b - a) * ∫⁻ s in Sᶜ, ‖g' s‖ₑ ^ (2 : ℝ) := by
    have hr := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul
      (μ := volume.restrict (Set.Ioc a b \ S)) (u := fun s ↦ ‖g' s‖ₑ) (r := 2) (by norm_num)
    have hmu : (volume.restrict (Set.Ioc a b \ S)) Set.univ ≤ ENNReal.ofReal (b - a) := by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono Set.sdiff_subset).trans_eq Real.volume_Ioc
    have hr' : I₁ ^ (2 : ℝ) ≤
        ENNReal.ofReal (b - a) * ∫⁻ s in Set.Ioc a b \ S, ‖g' s‖ₑ ^ (2 : ℝ) := by
      refine hr.trans ?_
      have hpow1 : (2 : ℝ) - 1 = 1 := by norm_num
      rw [hpow1, ENNReal.rpow_one]
      gcongr
    have hmono : ∫⁻ s in Set.Ioc a b \ S, ‖g' s‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ s in Sᶜ, ‖g' s‖ₑ ^ (2 : ℝ) := lintegral_mono_set fun _ hx ↦ hx.2
    exact hr'.trans (by gcongr)
  have hcs2 : I₂ ^ (2 : ℝ) ≤
      ENNReal.ofReal (min (b - a) hbar) * ∫⁻ s in S, ‖g' s‖ₑ ^ (2 : ℝ) := by
    have hr := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul
      (μ := volume.restrict (Set.Ioc a b ∩ S)) (u := fun s ↦ ‖g' s‖ₑ) (r := 2) (by norm_num)
    have hmu : (volume.restrict (Set.Ioc a b ∩ S)) Set.univ ≤
        ENNReal.ofReal (min (b - a) hbar) := by
      rw [Measure.restrict_apply_univ]
      rcases le_total (b - a) hbar with hle | hle
      · rw [min_eq_left hle]
        exact (measure_mono Set.inter_subset_left).trans_eq Real.volume_Ioc
      · rw [min_eq_right hle]
        have hsub : Set.Ioc a b ∩ S ⊆ Set.Icc c (c + hbar) := Set.inter_subset_right.trans hS_sub
        exact (measure_mono hsub).trans_eq (by rw [Real.volume_Icc, add_sub_cancel_left])
    have hr' : I₂ ^ (2 : ℝ) ≤
        ENNReal.ofReal (min (b - a) hbar) * ∫⁻ s in Set.Ioc a b ∩ S, ‖g' s‖ₑ ^ (2 : ℝ) := by
      refine hr.trans ?_
      have hpow1 : (2 : ℝ) - 1 = 1 := by norm_num
      rw [hpow1, ENNReal.rpow_one]
      gcongr
    have hmono : ∫⁻ s in Set.Ioc a b ∩ S, ‖g' s‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ s in S, ‖g' s‖ₑ ^ (2 : ℝ) := lintegral_mono_set Set.inter_subset_right
    exact hr'.trans (by gcongr)
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hmin_nn : 0 ≤ min (b - a) hbar := le_min hba_nn hhbar
  calc ∫⁻ t, ‖g t‖ₑ ^ (2 : ℝ)
      = ∫⁻ t in Set.Ioc a b, ‖g t‖ₑ ^ (2 : ℝ) :=
        (setLIntegral_eq_of_support_subset hsupp_rpow).symm
    _ ≤ ∫⁻ _ in Set.Ioc a b, (I₁ + I₂) ^ (2 : ℝ) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact ENNReal.rpow_le_rpow (hpt t ht) zero_le_two
    _ = (I₁ + I₂) ^ (2 : ℝ) * ENNReal.ofReal (b - a) := by
        rw [setLIntegral_const, Real.volume_Ioc]
    _ ≤ (2 * I₁ ^ (2 : ℝ) + 2 * I₂ ^ (2 : ℝ)) * ENNReal.ofReal (b - a) := by
        have h2 := add_rpow_two_le_two_mul_ennreal I₁ I₂
        gcongr
    _ ≤ (2 * (ENNReal.ofReal (b - a) * ∫⁻ s in Sᶜ, ‖g' s‖ₑ ^ (2 : ℝ)) +
          2 * (ENNReal.ofReal (min (b - a) hbar) * ∫⁻ s in S, ‖g' s‖ₑ ^ (2 : ℝ))) *
          ENNReal.ofReal (b - a) := by
        gcongr
    _ = ENNReal.ofReal (2 * (b - a) ^ 2) * (∫⁻ s in Sᶜ, ‖g' s‖ₑ ^ (2 : ℝ)) +
          ENNReal.ofReal (2 * (b - a) * min (b - a) hbar) *
            (∫⁻ s in S, ‖g' s‖ₑ ^ (2 : ℝ)) := by
        have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        rw [add_mul]
        have h1 : 2 * (ENNReal.ofReal (b - a) * ∫⁻ s in Sᶜ, ‖g' s‖ₑ ^ (2 : ℝ)) *
            ENNReal.ofReal (b - a) =
            ENNReal.ofReal (2 * (b - a) ^ 2) * ∫⁻ s in Sᶜ, ‖g' s‖ₑ ^ (2 : ℝ) := by
          rw [htwo, ← mul_assoc (ENNReal.ofReal 2), ← ENNReal.ofReal_mul zero_le_two,
            mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
        have h2 : 2 * (ENNReal.ofReal (min (b - a) hbar) * ∫⁻ s in S, ‖g' s‖ₑ ^ (2 : ℝ)) *
            ENNReal.ofReal (b - a) =
            ENNReal.ofReal (2 * (b - a) * min (b - a) hbar) *
              ∫⁻ s in S, ‖g' s‖ₑ ^ (2 : ℝ) := by
          rw [htwo, ← mul_assoc (ENNReal.ofReal 2), ← ENNReal.ofReal_mul zero_le_two,
            mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
        rw [h1, h2]

/-- Continuous linear restriction `Lp E 2 μ →L[ℝ] Lp E 2 (μ.restrict S)`, giving both continuity of
`g ↦ ∫ x in S, ‖g x‖ ^ 2 ∂μ` and the `L^2` norm-square identity. -/
private def restrictLp2CLM {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set α) :
    Lp E 2 μ →L[ℝ] Lp E 2 (μ.restrict S) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ((Lp.memLp g).restrict S).toLp g
      map_add' := fun g₁ g₂ ↦ by
        ext1
        refine (((Lp.memLp (g₁ + g₂)).restrict S).coeFn_toLp.trans
          (ae_restrict_of_ae (Lp.coeFn_add g₁ g₂))).trans ?_
        exact (((Lp.memLp g₁).restrict S).coeFn_toLp.add
          ((Lp.memLp g₂).restrict S).coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm
      map_smul' := fun r g ↦ by
        dsimp only [RingHom.id_apply]
        ext1
        refine (((Lp.memLp (r • g)).restrict S).coeFn_toLp.trans
          (ae_restrict_of_ae (Lp.coeFn_smul r g))).trans ?_
        exact (((Lp.memLp g).restrict S).coeFn_toLp.const_smul r).symm.trans
          (Lp.coeFn_smul r _).symm }
    1
    fun g ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.memLp g).eLpNorm_ne_top
        (eLpNorm_mono_measure g Measure.restrict_le_self)

private lemma norm_restrictLp2CLM_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Set α) (g : Lp E 2 μ) :
    ‖restrictLp2CLM S g‖ ^ 2 = ∫ x in S, ‖g x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [((Lp.memLp g).restrict S).coeFn_toLp] with x hx
  dsimp only [restrictLp2CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hx, real_inner_self_eq_norm_sq]

private lemma setIntegral_norm_sq_eq_lintegral {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} {S : Set α} (hf : MemLp f 2 (μ.restrict S)) :
    ENNReal.ofReal (∫ x in S, ‖f x‖ ^ 2 ∂μ) = ∫⁻ x in S, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  have hint : Integrable (fun x ↦ ‖f x‖ ^ 2) (μ.restrict S) := hf.norm.integrable_sq
  rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.ofReal_pow (norm_nonneg (f x)) 2, ofReal_norm, ← ENNReal.rpow_natCast]
  norm_num

private lemma anisotropic_poincare_testFunction {n : ℕ} {Omega : Opens Euc[n + 1]}
    (i : Fin (n + 1)) {a b c hbar : ℝ} (hab : a ≤ b) (hhbar : 0 ≤ hbar)
    (hOmega : ∀ x ∈ (Omega : Set Euc[n + 1]), x.ofLp i ∈ Set.Icc a b)
    {B : Set Euc[n + 1]} (hB_meas : MeasurableSet B)
    (hB_slab : ∀ x ∈ B, x.ofLp i ∈ Set.Icc c (c + hbar))
    (phi : 𝓓(Omega, ℝ)) :
    let v := TauCeti.W1p.ofTestFunctionₗ volume Omega 2 phi
    ∫ x in (Omega : Set Euc[n + 1]), ‖TauCeti.W1p.value v x‖ ^ 2 ≤
      2 * (b - a) ^ 2 *
        (∫ x in (Omega : Set Euc[n + 1]) \ B, ‖TauCeti.W1p.gradient v x‖ ^ 2) +
      2 * (b - a) * min (b - a) hbar *
        (∫ x in (Omega : Set Euc[n + 1]) ∩ B, ‖TauCeti.W1p.gradient v x‖ ^ 2) := by
  intro v
  let φ : Euc[n + 1] → ℝ := phi
  let G : Euc[n + 1] → Euc[n + 1] := gradient φ
  have hφ_c1 : ContDiff ℝ 1 φ := phi.contDiff.of_le (by simp)
  have hfd_cont : Continuous (fderiv ℝ φ) := hφ_c1.continuous_fderiv one_ne_zero
  have hG_cont : Continuous G :=
    (InnerProductSpace.toDual ℝ Euc[n + 1]).symm.continuous.comp hfd_cont
  have hφ_zero : ∀ {x : Euc[n + 1]}, x ∉ (Omega : Set Euc[n + 1]) → φ x = 0 := fun {x} hx ↦
    image_eq_zero_of_notMem_tsupport fun hts ↦ hx (phi.tsupport_subset hts)
  have hG_zero : ∀ {x : Euc[n + 1]}, x ∉ (Omega : Set Euc[n + 1]) → G x = 0 := fun {x} hx ↦ by
    have hfd0 : fderiv ℝ φ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hts ↦
        hx (phi.tsupport_subset (tsupport_fderiv_subset ℝ hts))
    change (InnerProductSpace.toDual ℝ Euc[n + 1]).symm (fderiv ℝ φ x) = 0
    rw [hfd0, map_zero]
  let wφ : Euc[n + 1] → ℝ≥0∞ := fun x ↦ ‖φ x‖ₑ ^ (2 : ℝ)
  let wG : Euc[n + 1] → ℝ≥0∞ := fun x ↦ ‖G x‖ₑ ^ (2 : ℝ)
  have hwφ_meas : Measurable wφ :=
    (ENNReal.continuous_rpow_const.comp hφ_c1.continuous.eNorm).measurable
  have hwG_meas : Measurable wG :=
    (ENNReal.continuous_rpow_const.comp hG_cont.eNorm).measurable
  have hline : ∀ y : Fin n → ℝ,
      ∫⁻ t, wφ (slabCoordChart i (t, y)) ≤
        ENNReal.ofReal (2 * (b - a) ^ 2) *
          (∫⁻ t, (Bᶜ.indicator wG) (slabCoordChart i (t, y))) +
        ENNReal.ofReal (2 * (b - a) * min (b - a) hbar) *
          (∫⁻ t, (B.indicator wG) (slabCoordChart i (t, y))) := by
    intro y
    let g : ℝ → ℝ := fun t ↦ φ (slabCoordChart i (t, y))
    let g' : ℝ → ℝ := fun t ↦ ⟪G (slabCoordChart i (t, y)), EuclideanSpace.single i 1⟫
    have hchart_cont : Continuous (fun t : ℝ ↦ slabCoordChart i (t, y)) := by
      simp only [slabCoordChart_eq_add_smul_single]; fun_prop
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
      intro t
      have hl : HasDerivAt (fun s : ℝ ↦ slabCoordChart i (s, y))
          (EuclideanSpace.single i 1) t := by
        simp only [slabCoordChart_eq_add_smul_single]
        have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
        simpa using _root_.HasDerivAt.const_add (WithLp.toLp 2 (i.insertNth (0 : ℝ) y))
          (_root_.HasDerivAt.smul_const hid (EuclideanSpace.single i (1 : ℝ)))
      have hfd := (hφ_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt
        t hl
      have heq : fderiv ℝ φ (slabCoordChart i (t, y)) (EuclideanSpace.single i 1) = g' t := by
        dsimp only [g', G]
        rw [inner_gradient_left]
      rwa [heq] at hfd
    have hg'_cont : Continuous g' := (hG_cont.comp hchart_cont).inner continuous_const
    have hsupp_g : Function.support g ⊆ Set.Icc a b := by
      intro t ht
      have hx_mem : slabCoordChart i (t, y) ∈ (Omega : Set Euc[n + 1]) := by
        by_contra hnot
        exact ht (hφ_zero hnot)
      simpa [slabCoordChart_apply_same] using hOmega _ hx_mem
    let Sy : Set ℝ := {t : ℝ | slabCoordChart i (t, y) ∈ B}
    have hSy_meas : MeasurableSet Sy := hB_meas.preimage hchart_cont.measurable
    have hSy_sub : Sy ⊆ Set.Icc c (c + hbar) := fun t ht ↦ by
      simpa [slabCoordChart_apply_same] using hB_slab _ ht
    have h1d := one_dim_anisotropic_lintegral hab hhbar hg_deriv hg'_cont hsupp_g hSy_meas hSy_sub
    have hpt_g' : ∀ t : ℝ, ‖g' t‖ₑ ^ (2 : ℝ) ≤ wG (slabCoordChart i (t, y)) := by
      intro t
      refine ENNReal.rpow_le_rpow ?_ zero_le_two
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_eq_abs]
      calc |⟪G (slabCoordChart i (t, y)), EuclideanSpace.single i 1⟫|
          ≤ ‖G (slabCoordChart i (t, y))‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖G (slabCoordChart i (t, y))‖ := by simp
    have hind1 : ∫⁻ t in Syᶜ, ‖g' t‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ t, (Bᶜ.indicator wG) (slabCoordChart i (t, y)) := by
      have hpre : (fun t ↦ (Bᶜ.indicator wG) (slabCoordChart i (t, y))) =
          Syᶜ.indicator (fun t ↦ wG (slabCoordChart i (t, y))) := by
        ext t
        by_cases ht : slabCoordChart i (t, y) ∈ B <;> simp [Sy, ht]
      rw [hpre, lintegral_indicator hSy_meas.compl]
      exact setLIntegral_mono (hwG_meas.comp hchart_cont.measurable) fun t _ ↦ hpt_g' t
    have hind2 : ∫⁻ t in Sy, ‖g' t‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ t, (B.indicator wG) (slabCoordChart i (t, y)) := by
      have hpre : (fun t ↦ (B.indicator wG) (slabCoordChart i (t, y))) =
          Sy.indicator (fun t ↦ wG (slabCoordChart i (t, y))) := by
        ext t
        by_cases ht : slabCoordChart i (t, y) ∈ B <;> simp [Sy, ht]
      rw [hpre, lintegral_indicator hSy_meas]
      exact setLIntegral_mono (hwG_meas.comp hchart_cont.measurable) fun t _ ↦ hpt_g' t
    refine h1d.trans ?_
    gcongr
  have hlint : ∫⁻ x, wφ x ≤
      ENNReal.ofReal (2 * (b - a) ^ 2) * (∫⁻ x in Bᶜ, wG x) +
      ENNReal.ofReal (2 * (b - a) * min (b - a) hbar) * (∫⁻ x in B, wG x) := by
    have hm1 : Measurable (Bᶜ.indicator wG) := hwG_meas.indicator hB_meas.compl
    have hm2 : Measurable (B.indicator wG) := hwG_meas.indicator hB_meas
    calc ∫⁻ x, wφ x
        = ∫⁻ y, ∫⁻ t, wφ (slabCoordChart i (t, y)) :=
          lintegral_eq_lintegral_slabCoordChart i hwφ_meas
      _ ≤ ∫⁻ y, (ENNReal.ofReal (2 * (b - a) ^ 2) *
            (∫⁻ t, (Bᶜ.indicator wG) (slabCoordChart i (t, y))) +
          ENNReal.ofReal (2 * (b - a) * min (b - a) hbar) *
            (∫⁻ t, (B.indicator wG) (slabCoordChart i (t, y)))) :=
          lintegral_mono hline
      _ = ENNReal.ofReal (2 * (b - a) ^ 2) *
            (∫⁻ y, ∫⁻ t, (Bᶜ.indicator wG) (slabCoordChart i (t, y))) +
          ENNReal.ofReal (2 * (b - a) * min (b - a) hbar) *
            (∫⁻ y, ∫⁻ t, (B.indicator wG) (slabCoordChart i (t, y))) := by
          have hmeas_y1 : Measurable (fun y : Fin n → ℝ ↦
              ∫⁻ t, (Bᶜ.indicator wG) (slabCoordChart i (t, y))) :=
            (hm1.comp (measurePreserving_slabCoordChart i).measurable).lintegral_prod_left'
          rw [lintegral_add_left (hmeas_y1.const_mul _),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (2 * (b - a) ^ 2) * (∫⁻ x in Bᶜ, wG x) +
          ENNReal.ofReal (2 * (b - a) * min (b - a) hbar) * (∫⁻ x in B, wG x) := by
          rw [← lintegral_eq_lintegral_slabCoordChart i hm1,
            ← lintegral_eq_lintegral_slabCoordChart i hm2,
            lintegral_indicator hB_meas.compl, lintegral_indicator hB_meas]
  have hwφ_eq : ∫⁻ x, wφ x = ∫⁻ x in (Omega : Set Euc[n + 1]), wφ x := by
    refine (setLIntegral_eq_of_support_subset fun x hx ↦ ?_).symm
    by_contra hnot
    exact hx (by simp [wφ, hφ_zero hnot])
  have hwG_compl : ∫⁻ x in Bᶜ, wG x = ∫⁻ x in (Omega : Set Euc[n + 1]) \ B, wG x := by
    have hsub : Function.support (Bᶜ.indicator wG) ⊆ (Omega : Set Euc[n + 1]) ∩ Bᶜ := by
      intro x hx
      by_cases hxB : x ∈ B
      · simp [hxB] at hx
      · refine ⟨?_, hxB⟩
        by_contra hxO
        exact hx (by simp [hxB, wG, hG_zero hxO])
    rw [← lintegral_indicator hB_meas.compl,
      ← setLIntegral_eq_of_support_subset hsub]
    have hcongr : ∀ x ∈ (Omega : Set Euc[n + 1]) ∩ Bᶜ, Bᶜ.indicator wG x = wG x :=
      fun x hx ↦ Set.indicator_of_mem hx.2 wG
    rw [setLIntegral_congr_fun (Omega.isOpen.measurableSet.inter hB_meas.compl) hcongr]
    rfl
  have hwG_inter : ∫⁻ x in B, wG x = ∫⁻ x in (Omega : Set Euc[n + 1]) ∩ B, wG x := by
    have hsub : Function.support (B.indicator wG) ⊆ (Omega : Set Euc[n + 1]) ∩ B := by
      intro x hx
      by_cases hxB : x ∈ B
      · refine ⟨?_, hxB⟩
        by_contra hxO
        exact hx (by simp [hxB, wG, hG_zero hxO])
      · simp [hxB] at hx
    rw [← lintegral_indicator hB_meas, ← setLIntegral_eq_of_support_subset hsub]
    have hcongr : ∀ x ∈ (Omega : Set Euc[n + 1]) ∩ B, B.indicator wG x = wG x :=
      fun x hx ↦ Set.indicator_of_mem hx.2 wG
    rw [setLIntegral_congr_fun (Omega.isOpen.measurableSet.inter hB_meas) hcongr]
  rw [hwφ_eq, hwG_compl, hwG_inter] at hlint
  have hv_ae : (TauCeti.W1p.value v : Euc[n + 1] → ℝ) =ᵐ[volume.restrict Omega] φ :=
    TauCeti.W1p.value_ofTestFunctionₗ_ae phi
  have hg_ae : (TauCeti.W1p.gradient v : Euc[n + 1] → Euc[n + 1]) =ᵐ[volume.restrict Omega] G := by
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae 2 phi
  have hg_diff_ae : (TauCeti.W1p.gradient v : Euc[n + 1] → Euc[n + 1])
      =ᵐ[volume.restrict ((Omega : Set Euc[n + 1]) \ B)] G :=
    ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset hg_ae
  have hg_inter_ae : (TauCeti.W1p.gradient v : Euc[n + 1] → Euc[n + 1])
      =ᵐ[volume.restrict ((Omega : Set Euc[n + 1]) ∩ B)] G :=
    ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hg_ae
  have hmem_v : MemLp (TauCeti.W1p.value v : Euc[n + 1] → ℝ) 2
      (volume.restrict (Omega : Set Euc[n + 1])) := Lp.memLp _
  have hmem_g1 : MemLp (TauCeti.W1p.gradient v : Euc[n + 1] → Euc[n + 1]) 2
      (volume.restrict ((Omega : Set Euc[n + 1]) \ B)) :=
    (Lp.memLp (TauCeti.W1p.gradient v)).mono_measure
      (Measure.restrict_mono Set.sdiff_subset le_rfl)
  have hmem_g2 : MemLp (TauCeti.W1p.gradient v : Euc[n + 1] → Euc[n + 1]) 2
      (volume.restrict ((Omega : Set Euc[n + 1]) ∩ B)) :=
    (Lp.memLp (TauCeti.W1p.gradient v)).mono_measure
      (Measure.restrict_mono Set.inter_subset_left le_rfl)
  have hl_v : ∫⁻ x in (Omega : Set Euc[n + 1]), wφ x =
      ENNReal.ofReal (∫ x in (Omega : Set Euc[n + 1]), ‖TauCeti.W1p.value v x‖ ^ 2) := by
    rw [setIntegral_norm_sq_eq_lintegral hmem_v]
    exact lintegral_congr_ae (hv_ae.mono fun _ hx ↦ by dsimp only [wφ]; rw [hx])
  have hl_g1 : ∫⁻ x in (Omega : Set Euc[n + 1]) \ B, wG x =
      ENNReal.ofReal (∫ x in (Omega : Set Euc[n + 1]) \ B, ‖TauCeti.W1p.gradient v x‖ ^ 2) := by
    rw [setIntegral_norm_sq_eq_lintegral hmem_g1]
    exact lintegral_congr_ae (hg_diff_ae.mono fun _ hx ↦ by dsimp only [wG]; rw [hx])
  have hl_g2 : ∫⁻ x in (Omega : Set Euc[n + 1]) ∩ B, wG x =
      ENNReal.ofReal (∫ x in (Omega : Set Euc[n + 1]) ∩ B, ‖TauCeti.W1p.gradient v x‖ ^ 2) := by
    rw [setIntegral_norm_sq_eq_lintegral hmem_g2]
    exact lintegral_congr_ae (hg_inter_ae.mono fun _ hx ↦ by dsimp only [wG]; rw [hx])
  rw [hl_v, hl_g1, hl_g2] at hlint
  have hc1_nn : 0 ≤ 2 * (b - a) ^ 2 := by positivity
  have hc2_nn : 0 ≤ 2 * (b - a) * min (b - a) hbar := by
    have : 0 ≤ b - a := sub_nonneg.mpr hab
    have : 0 ≤ min (b - a) hbar := le_min this hhbar
    positivity
  have hi1_nn : 0 ≤ ∫ x in (Omega : Set Euc[n + 1]) \ B, ‖TauCeti.W1p.gradient v x‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hi2_nn : 0 ≤ ∫ x in (Omega : Set Euc[n + 1]) ∩ B, ‖TauCeti.W1p.gradient v x‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [← ENNReal.ofReal_mul hc1_nn, ← ENNReal.ofReal_mul hc2_nn,
    ← ENNReal.ofReal_add (mul_nonneg hc1_nn hi1_nn) (mul_nonneg hc2_nn hi2_nn)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint

/-- **Anisotropic thin-band Poincaré inequality on `H^1_0(Ω)`**: if `Ω ⊆ ℝ^{n+1}` lies in a slab
`{x | x_i ∈ [a, b]}` (`a ≤ b`) and a measurable band `B` lies in a thin sub-slab
`{x | x_i ∈ [c, c + hbar]}` (`0 ≤ hbar`), then every `w ∈ H^1_0(Ω)` satisfies
`∫_Ω |w|^2 ≤ 2 (b - a)^2 ∫_{Ω \ B} ‖∇w‖^2 + 2 (b - a) min(b - a, hbar) ∫_{Ω ∩ B} ‖∇w‖^2`. -/
theorem anisotropic_band_poincare_w1p0 {n : ℕ} {Omega : Opens Euc[n + 1]}
    (i : Fin (n + 1)) {a b c hbar : ℝ} (hab : a ≤ b) (hhbar : 0 ≤ hbar)
    (hOmega : ∀ x ∈ (Omega : Set Euc[n + 1]), x.ofLp i ∈ Set.Icc a b)
    {B : Set Euc[n + 1]} (hB_meas : MeasurableSet B)
    (hB_slab : ∀ x ∈ B, x.ofLp i ∈ Set.Icc c (c + hbar))
    {w : TauCeti.W1p volume Omega 2} (hw : w ∈ TauCeti.w1p0Submodule volume Omega 2) :
    ∫ x in (Omega : Set Euc[n + 1]), |TauCeti.W1p.value w x| ^ 2 ≤
      2 * (b - a) ^ 2 *
        (∫ x in (Omega : Set Euc[n + 1]) \ B, ‖TauCeti.W1p.gradient w x‖ ^ 2) +
      2 * (b - a) * min (b - a) hbar *
        (∫ x in (Omega : Set Euc[n + 1]) ∩ B, ‖TauCeti.W1p.gradient w x‖ ^ 2) := by
  let μO := volume.restrict (Omega : Set Euc[n + 1])
  have hval_eq : ∀ v : TauCeti.W1p volume Omega 2,
      ∫ x in (Omega : Set Euc[n + 1]), |TauCeti.W1p.value v x| ^ 2 =
        ‖restrictLp2CLM (μ := μO) Set.univ (TauCeti.W1p.valueL v)‖ ^ 2 := by
    intro v
    rw [norm_restrictLp2CLM_sq, Measure.restrict_univ, TauCeti.W1p.valueL_apply]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs])
  have hg1_eq : ∀ v : TauCeti.W1p volume Omega 2,
      ∫ x in (Omega : Set Euc[n + 1]) \ B, ‖TauCeti.W1p.gradient v x‖ ^ 2 =
        ‖restrictLp2CLM (μ := μO) Bᶜ (TauCeti.W1p.gradientL v)‖ ^ 2 := by
    intro v
    rw [norm_restrictLp2CLM_sq, Measure.restrict_restrict hB_meas.compl, Set.inter_comm,
      TauCeti.W1p.gradientL_apply]
    rfl
  have hg2_eq : ∀ v : TauCeti.W1p volume Omega 2,
      ∫ x in (Omega : Set Euc[n + 1]) ∩ B, ‖TauCeti.W1p.gradient v x‖ ^ 2 =
        ‖restrictLp2CLM (μ := μO) B (TauCeti.W1p.gradientL v)‖ ^ 2 := by
    intro v
    rw [norm_restrictLp2CLM_sq, Measure.restrict_restrict hB_meas, Set.inter_comm,
      TauCeti.W1p.gradientL_apply]
  have hcont_lhs : Continuous (fun v : TauCeti.W1p volume Omega 2 ↦
      ∫ x in (Omega : Set Euc[n + 1]), |TauCeti.W1p.value v x| ^ 2) := by
    simp only [hval_eq]
    exact (((restrictLp2CLM (μ := μO) Set.univ).comp TauCeti.W1p.valueL).continuous.norm.pow 2)
  have hcont_rhs : Continuous (fun v : TauCeti.W1p volume Omega 2 ↦
      2 * (b - a) ^ 2 *
        (∫ x in (Omega : Set Euc[n + 1]) \ B, ‖TauCeti.W1p.gradient v x‖ ^ 2) +
      2 * (b - a) * min (b - a) hbar *
        (∫ x in (Omega : Set Euc[n + 1]) ∩ B, ‖TauCeti.W1p.gradient v x‖ ^ 2)) := by
    simp only [hg1_eq, hg2_eq]
    have hc1 := (((restrictLp2CLM (μ := μO) Bᶜ).comp TauCeti.W1p.gradientL).continuous.norm.pow 2)
    have hc2 := (((restrictLp2CLM (μ := μO) B).comp TauCeti.W1p.gradientL).continuous.norm.pow 2)
    exact (hc1.const_mul _).add (hc2.const_mul _)
  have hclosed : IsClosed {v : TauCeti.W1p volume Omega 2 |
      ∫ x in (Omega : Set Euc[n + 1]), |TauCeti.W1p.value v x| ^ 2 ≤
        2 * (b - a) ^ 2 *
          (∫ x in (Omega : Set Euc[n + 1]) \ B, ‖TauCeti.W1p.gradient v x‖ ^ 2) +
        2 * (b - a) * min (b - a) hbar *
          (∫ x in (Omega : Set Euc[n + 1]) ∩ B, ‖TauCeti.W1p.gradient v x‖ ^ 2)} :=
    isClosed_le hcont_lhs hcont_rhs
  refine TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun phi ↦ ?_) hw
  have htest := anisotropic_poincare_testFunction i hab hhbar hOmega hB_meas hB_slab phi
  change ∫ x in (Omega : Set Euc[n + 1]),
      |TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 phi) x| ^ 2 ≤ _
  simpa only [Real.norm_eq_abs] using htest

private lemma inter_bandSet_ae_eq_bandSet {d : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh bandMesh : Finset MeshSimplex[d]}
    (hmesh : IsConformingSimplicialMesh Ω mesh) (hband : bandMesh ⊆ mesh) :
    Ω ∩ bandSet bandMesh =ᵐ[volume] bandSet bandMesh := by
  refine ae_eq_set.mpr ⟨measure_mono_null (fun _ hx ↦ False.elim (hx.2 hx.1.2)) measure_empty, ?_⟩
  refine measure_mono_null (t := ⋃ T ∈ bandMesh, frontier T.closedInterior)
    (fun x ⟨hxb, hxnot⟩ ↦ ?_)
    ((measure_biUnion_null_iff bandMesh.countable_toSet).mpr
      fun T _ ↦ FiniteElement.volume_frontier_closedInterior_eq_zero T)
  obtain ⟨T, hTb, hxT⟩ := mem_bandSet_iff.mp hxb
  have hnotint : x ∉ interior T.closedInterior := fun hxi ↦
    hxnot ⟨hmesh.interior_subset (hband hTb) hxi, hxb⟩
  exact mem_iUnion₂.mpr ⟨T, hTb,
    (FiniteElement.isClosed_closedInterior T).frontier_eq ▸ ⟨hxT, hnotint⟩⟩

private lemma value_sub_w1p0 {d : ℕ} {U : Opens Euc[d]}
    (a b : TauCeti.w1p0Submodule volume U 2) :
    TauCeti.W1p.value (a - b).1 = TauCeti.W1p.value a.1 - TauCeti.W1p.value b.1 := by
  rw [← TauCeti.W1p.valueL_apply, Submodule.coe_sub, map_sub,
    TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]

private lemma gradient_sub_w1p0 {d : ℕ} {U : Opens Euc[d]}
    (a b : TauCeti.w1p0Submodule volume U 2) :
    TauCeti.W1p.gradient (a - b).1 = TauCeti.W1p.gradient a.1 - TauCeti.W1p.gradient b.1 := by
  rw [← TauCeti.W1p.gradientL_apply, Submodule.coe_sub, map_sub,
    TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]

private lemma bandErrorConst_nonneg {C_I C_c L h2 w1 w2 : ℝ}
    (hCI : 0 ≤ C_I) (hh2 : 0 ≤ h2) :
    0 ≤ bandErrorConst C_I C_c L h2 w1 w2 := by
  rw [bandErrorConst_def]; positivity

private lemma min_div_bandOptD_le {ba C_c h hbar w1 w2 : ℝ}
    (hh : 0 < h) (hhbar : 0 < hbar) (hCc : 0 < C_c) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    min ba hbar / bandOptD C_c h hbar w1 w2 ≤
      max ba (h ^ 2 * (w2 / w1) * C_c * Real.sqrt (3 / 2)) := by
  let D_unc := bandOptDUnclipped C_c h hbar w1 w2
  rw [bandOptD_def]
  rcases le_or_gt D_unc 1 with h_le | h_gt
  · rw [min_eq_left h_le]
    have hD_unc_pos : 0 < D_unc := by dsimp only [D_unc]; rw [bandOptDUnclipped_def]; positivity
    have hmin_le : min ba hbar / D_unc ≤ hbar / D_unc :=
      div_le_div_of_nonneg_right (min_le_right _ _) hD_unc_pos.le
    have hhbar_div : hbar / D_unc = h ^ 2 * (w2 / w1) * C_c * Real.sqrt (3 / 2) := by
      have hj := (jminOpt_2D_eq hh hhbar hCc hw1 hw2).1
      have hmul : h * (hbar / D_unc) = (h * hbar) / D_unc := by ring
      have hrhs : h ^ 3 * (w2 / w1) * C_c * Real.sqrt (3 / 2) =
          h * (h ^ 2 * (w2 / w1) * C_c * Real.sqrt (3 / 2)) := by ring
      rw [← hmul, hrhs] at hj
      exact mul_left_cancel₀ hh.ne' hj
    exact hmin_le.trans (hhbar_div.trans_le (le_max_right _ _))
  · rw [min_eq_right h_gt.le, div_one]
    exact (min_le_left _ _).trans (le_max_left _ _)

private lemma poincare_scalar_combine
    {I B1 B2 E1 E2 D ba hbar M C_H1 h : ℝ}
    (hD : 0 < D) (hba : 0 ≤ ba) (hh : 0 ≤ h) (hC : 0 ≤ C_H1)
    (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (hE1_sq : E1 ^ 2 = B1) (hE2_sq : E2 ^ 2 = B2)
    (hba_M : ba ≤ M) (hrat_M : min ba hbar / D ≤ M)
    (hpoinc : I ≤ 2 * ba ^ 2 * B1 + 2 * ba * min ba hbar * B2)
    (hH1 : E1 + Real.sqrt D * E2 ≤ C_H1 * h) :
    Real.sqrt I ≤ Real.sqrt (2 * ba * M) * C_H1 * h := by
  have hM : 0 ≤ M := hba.trans hba_M
  have h1 : 2 * ba ^ 2 * B1 ≤ 2 * ba * M * B1 := by
    have hdiff : 0 ≤ 2 * ba * (M - ba) * B1 :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hba_M)) hB1
    linarith
  have h2 : 2 * ba * min ba hbar * B2 ≤ 2 * ba * M * (D * B2) := by
    calc 2 * ba * min ba hbar * B2
        = 2 * ba * (min ba hbar / D) * (D * B2) := by field_simp [hD.ne']
      _ ≤ 2 * ba * M * (D * B2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrat_M (by positivity)) (by positivity)
  have hsum_sq : B1 + D * B2 ≤ (C_H1 * h) ^ 2 := by
    have hlhs : B1 + D * B2 ≤ (E1 + Real.sqrt D * E2) ^ 2 := by
      rw [add_sq, hE1_sq, mul_pow, Real.sq_sqrt hD.le, hE2_sq]
      have hcross : 0 ≤ 2 * E1 * (Real.sqrt D * E2) := by positivity
      linarith
    exact hlhs.trans (pow_le_pow_left₀ (by positivity) hH1 2)
  have hsq_I : I ≤ (Real.sqrt (2 * ba * M) * C_H1 * h) ^ 2 := by
    rw [mul_assoc, mul_pow, Real.sq_sqrt (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left hsum_sq (by positivity : 0 ≤ 2 * ba * M)
    linarith
  exact (Real.sqrt_le_sqrt hsq_I).trans_eq (Real.sqrt_sq (by positivity))

/-- **Poincaré `L^2(Ω)` `O(h)` error estimate (`\eqref{est:Poincare}`, `main.tex:827–832`)**: if
`Ω ⊆ ℝ^2` lies in a slab `{x | x_i ∈ [a, b]}` and `bandSet bandMesh` lies in a thin sub-slab
`{x | x_i ∈ [c, c + hbar]}`, then under the hypotheses of Theorem 6 (`D = bandOptD ...`), the
`L^2(Ω)` error `‖u - u_h‖_{L^2(Ω)}` is bounded by `C_{L^2} * h` with an explicit constant
completely independent of `hbar` (proving uniform `O(h)` `L^2(Ω)` convergence as `hbar → 0⁺`). -/
theorem est_Poincare_L2
    {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    (hmesh : IsConformingSimplicialMesh Ω mesh) {bandMesh : Finset MeshSimplex[2]}
    (hband : bandMesh ⊆ mesh) (i : Fin 2) {a b c α₀ h hbar C_c L : ℝ}
    (hab : a ≤ b)
    (hΩ_slab : ∀ x ∈ Ω, x.ofLp i ∈ Set.Icc a b)
    (hB_slab : ∀ x ∈ bandSet bandMesh, x.ofLp i ∈ Set.Icc c (c + hbar))
    (hh : 0 < h) (hhbar : 0 < hbar) (hCc : 2 ≤ C_c) (hα₀ : α₀ < Real.pi) (hL : 0 < L)
    (hvol : volume.real (bandSet bandMesh) ≤ hbar * L)
    (hbulk_ang : ∀ K ∈ bulkMesh mesh bandMesh, FiniteElement.maxTriangleAngle K ≤ α₀)
    (hbulk_diam : ∀ K ∈ bulkMesh mesh bandMesh, Metric.diam K.closedInterior ≤ h)
    (hband_diam : ∀ K ∈ bandMesh, Metric.diam K.closedInterior ≤ h)
    (hband_alt : ∀ K ∈ bandMesh, hbar ≤ FiniteElement.simplexMinAltitude K)
    {f : Lp ℝ 2 (volume.restrict Ω)}
    {u : TauCeti.Wkp volume hmesh.openDomain ∞ 2}
    {u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2}
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict Ω] TauCeti.W1p.value u₀.1)
    (hweak : IsWeakPoissonSolution hmesh.openDomain f u₀)
    (hw1 : 0 < w1InfBandSeminorm hmesh hband u)
    (hw2 : 0 < w2InfBandSeminorm hmesh hband u)
    {u_h : ConformingP1Space hmesh}
    (htfem : IsTemperedFEMSolution hmesh bandMesh
      (bandOptD C_c h hbar (w1InfBandSeminorm hmesh hband u) (w2InfBandSeminorm hmesh hband u))
      f u_h) :
    let w1 := w1InfBandSeminorm hmesh hband u
    let w2 := w2InfBandSeminorm hmesh hband u
    let M_ratio := max (b - a) (h ^ 2 * (w2 / w1) * C_c * Real.sqrt (3 / 2))
    let C_H1 := bandErrorConst (FiniteElement.maxAngleInterpConst α₀) C_c L
      (h2BulkSeminorm hmesh bandMesh u) w1 w2
    Real.sqrt (∫ x in Ω, |TauCeti.Wkp.value 2 u x - u_h.1 x| ^ 2) ≤
      Real.sqrt (2 * (b - a) * M_ratio) * C_H1 * h := by
  intro w1 w2 M_ratio C_H1
  obtain ⟨hD_pos, _, hH1⟩ := thm_FEM_modified_band_opt hmesh hband hh hhbar hCc hα₀ hL hvol
    hbulk_ang hbulk_diam hband_diam hband_alt hu hweak hw1 hw2 htfem
  obtain ⟨v₀, hv_val_ae, hv_grad_ae⟩ :
      ∃ v₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2,
        ((TauCeti.W1p.value v₀.1 : Euc[2] → ℝ) =ᵐ[volume.restrict Ω] u_h.1) ∧
        ((TauCeti.W1p.gradient v₀.1 : Euc[2] → Euc[2]) =ᵐ[volume.restrict Ω] u_h.1.grad) :=
    ⟨conformingP1ToW1p0 hmesh u_h, value_conformingP1ToW1p0_ae hmesh u_h,
      gradient_conformingP1ToW1p0_ae hmesh u_h⟩
  have hpoinc : ∫ x in Ω, |TauCeti.W1p.value (u₀ - v₀).1 x| ^ 2 ≤
      2 * (b - a) ^ 2 *
        (∫ x in Ω \ bandSet bandMesh, ‖TauCeti.W1p.gradient (u₀ - v₀).1 x‖ ^ 2) +
      2 * (b - a) * min (b - a) hbar *
        (∫ x in Ω ∩ bandSet bandMesh, ‖TauCeti.W1p.gradient (u₀ - v₀).1 x‖ ^ 2) :=
    anisotropic_band_poincare_w1p0 (n := 1) (Omega := hmesh.openDomain) i hab hhbar.le
      hΩ_slab (measurableSet_bandSet bandMesh) hB_slab (u₀ - v₀).2
  have hval_ae : (fun x ↦ |TauCeti.Wkp.value 2 u x - u_h.1 x| ^ 2)
      =ᵐ[volume.restrict Ω] fun x ↦ |TauCeti.W1p.value (u₀ - v₀).1 x| ^ 2 := by
    rw [value_sub_w1p0 u₀ v₀]
    filter_upwards [hu, hv_val_ae,
      Lp.coeFn_sub (TauCeti.W1p.value u₀.1) (TauCeti.W1p.value v₀.1)] with x hux hvx hsubx
    rw [hux, ← hvx, ← Pi.sub_apply, ← hsubx]
  have hgrad_u_ae : (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) : Euc[2] → Euc[2])
      =ᵐ[volume.restrict Ω] TauCeti.W1p.gradient u₀.1 := by
    have hval_u : (TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 u) : Euc[2] → ℝ)
        =ᵐ[volume.restrict Ω] TauCeti.W1p.value u₀.1 := by
      simpa [TauCeti.Wkp.value_firstOrder] using hu
    exact (((TauCeti.W1p.hasWeakFDerivOn (TauCeti.Wkp.firstOrder 1 u)).congr_ae hval_u).ae_eq
      (TauCeti.W1p.hasWeakFDerivOn u₀.1)).mono fun _ hx ↦
        (InnerProductSpace.toDual ℝ Euc[2]).injective hx
  have hgrad_w_ae : (fun x ↦ ‖TauCeti.W1p.gradient (u₀ - v₀).1 x‖ ^ 2) =ᵐ[volume.restrict Ω]
      fun x ↦ ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - u_h.1.grad x‖ ^ 2 := by
    rw [gradient_sub_w1p0 u₀ v₀]
    filter_upwards [hgrad_u_ae, hv_grad_ae,
      Lp.coeFn_sub (TauCeti.W1p.gradient u₀.1) (TauCeti.W1p.gradient v₀.1)] with x hux hvx hsubx
    rw [hsubx, Pi.sub_apply, ← hux, hvx]
  have hl2_eq : ∫ x in Ω, |TauCeti.Wkp.value 2 u x - u_h.1 x| ^ 2 =
      ∫ x in Ω, |TauCeti.W1p.value (u₀ - v₀).1 x| ^ 2 :=
    integral_congr_ae hval_ae
  have hbulk_eq : ∫ x in Ω \ bandSet bandMesh,
      ‖TauCeti.W1p.gradient (u₀ - v₀).1 x‖ ^ 2 = h1BulkErrorSq hmesh bandMesh u u_h :=
    (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset hgrad_w_ae)).trans
      (h1BulkErrorSq_eq_setIntegral hmesh hband u u_h).symm
  have hband_eq : ∫ x in Ω ∩ bandSet bandMesh,
      ‖TauCeti.W1p.gradient (u₀ - v₀).1 x‖ ^ 2 = h1BandErrorSq hmesh bandMesh u u_h :=
    (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left
      hgrad_w_ae)).trans ((setIntegral_congr_set (inter_bandSet_ae_eq_bandSet hmesh hband)).trans
        (h1BandErrorSq_eq_setIntegral hmesh hband u u_h).symm)
  have hpoinc' : ∫ x in Ω, |TauCeti.Wkp.value 2 u x - u_h.1 x| ^ 2 ≤
      2 * (b - a) ^ 2 * h1BulkErrorSq hmesh bandMesh u u_h +
      2 * (b - a) * min (b - a) hbar * h1BandErrorSq hmesh bandMesh u u_h :=
    (hl2_eq.trans_le hpoinc).trans_eq <|
      congrArg₂ (· + ·) (congrArg (2 * (b - a) ^ 2 * ·) hbulk_eq)
        (congrArg (2 * (b - a) * min (b - a) hbar * ·) hband_eq)
  exact poincare_scalar_combine hD_pos (sub_nonneg.mpr hab) hh.le
    (bandErrorConst_nonneg (FiniteElement.maxAngleInterpConst_pos hα₀).le
      (h2BulkSeminorm_nonneg hmesh bandMesh u))
    (h1BulkError_nonneg hmesh bandMesh u u_h)
    (h1BandError_nonneg hmesh bandMesh u u_h)
    (h1BulkErrorSq_nonneg hmesh bandMesh u u_h)
    (h1BandErrorSq_nonneg hmesh bandMesh u u_h)
    (h1BulkError_sq hmesh bandMesh u u_h)
    (h1BandError_sq hmesh bandMesh u u_h)
    (le_max_left _ _)
    (min_div_bandOptD_le hh hhbar (by linarith) hw1 hw2)
    hpoinc' hH1

end AnisotropicPoincareL2

end Papers.arxiv_2411_17564

end

