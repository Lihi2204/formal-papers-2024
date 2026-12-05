module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Naman Agarwal, Sujay
   Sanghavi, Inderjit S. Dhillon, "Towards Quantifying the Preconditioning Effect of Adam",
   arXiv:2402.07114 (v1), https://arxiv.org/abs/2402.07114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07114.MatrixSpectral

import Mathlib.Topology.Order.MonotoneConvergence
import Papers.arxiv_2402_07114.ScalarDecay
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Fixed Points of Adam on Quadratics: Definitions, Energy Identity, and Bullet 3

Formalization of Section 4.2 (`sec-fixed-pt`) and the energy-difference / large-`δ` parts of
Appendix H (`pf-thm-fixed-pt`) of Rudrajit Das, Naman Agarwal, Sujay Sanghavi, and Inderjit S.
Dhillon, *Towards Quantifying the Preconditioning Effect of Adam* (`arXiv:2402.07114v1`, 2024).

Asymptotic balance inequalities and repaired Bullets 1–2 live in `FixedPointBalance.lean`; the
counterexamples and non-vacuity witness live in `FixedPointCounterexamples.lean`.

## Main declarations

- `IsFixedPoint`, `isFixedPoint_def`, `isFixedPoint_iff`, `thm_fixed_pt_trivial`.
- `adamNoMomDenom`, `adamNoMomStepVec`, `quadObj_adamNoMomIter_sub_succ`,
  `quadObj_adamNoMomIter_sub_succ_eq_normalized`.
- `thm_fixed_pt_bullet3`.

## Source correspondence

- `sec-fixed-pt` (`main-adam.tex`, lines 430–442): `IsFixedPoint`, `thm_fixed_pt_trivial`,
  `thm_fixed_pt_bullet3`.
- `pf-thm-fixed-pt` (`main-adam.tex`, lines 1266–1308): `quadObj_adamNoMomIter_sub_succ`,
  `quadObj_adamNoMomIter_sub_succ_eq_normalized`, and the Bullet 3 proof.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_07114

open Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### Fixed-point definition and trivial fixed point (`sec-fixed-pt`) -/

section FixedPointDef

variable {d : ℕ}

/-- A point `xBar` is a fixed point of an iterate sequence `x : ℕ → EuclideanSpace ℝ (Fin d)`
with respect to `quadObj Q xStar` if `quadObj Q xStar (x k)` converges to `quadObj Q xStar xBar`. -/
def IsFixedPoint (Q : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (xBar : EuclideanSpace ℝ (Fin d)) : Prop :=
  Filter.Tendsto (fun k ↦ quadObj Q xStar (x k)) Filter.atTop (nhds (quadObj Q xStar xBar))

/-- Definitional characterization of `IsFixedPoint`. -/
theorem isFixedPoint_def (Q : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (xBar : EuclideanSpace ℝ (Fin d)) :
    IsFixedPoint Q xStar x xBar ↔
      Filter.Tendsto (fun k ↦ quadObj Q xStar (x k)) Filter.atTop (nhds (quadObj Q xStar xBar)) :=
  Iff.rfl

/-- Characterization of `IsFixedPoint`. -/
@[simp, grind =]
theorem isFixedPoint_iff {Q : Matrix (Fin d) (Fin d) ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {xBar : EuclideanSpace ℝ (Fin d)} :
    IsFixedPoint Q xStar x xBar ↔
      Filter.Tendsto (fun k ↦ quadObj Q xStar (x k)) Filter.atTop (nhds (quadObj Q xStar xBar)) :=
  Iff.rfl

/-- Continuity of `quadObj Q xStar` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_quadObj (Q : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) : Continuous (quadObj Q xStar) := by
  have hfn : quadObj Q xStar =
      fun x ↦ (1 / 2 : ℝ) * ⟪x - xStar, Q.toEuclideanLin (x - xStar)⟫ :=
    funext fun x ↦ quadObj_def Q xStar x
  rw [hfn]
  have hlin : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ Q.toEuclideanLin (x - xStar)) :=
    (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q).continuous.comp (continuous_id.sub continuous_const)
  exact continuous_const.mul ((continuous_id.sub continuous_const).inner hlin)

/-- For `Q.PosDef`, if `quadObj Q xStar (x k) → 0` then any fixed point equals `xStar`. -/
theorem isFixedPoint_eq_xStar_of_tendsto_zero {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) {xStar : EuclideanSpace ℝ (Fin d)} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (htend : Filter.Tendsto (fun k ↦ quadObj Q xStar (x k)) Filter.atTop (nhds 0))
    {xBar : EuclideanSpace ℝ (Fin d)} (hfix : IsFixedPoint Q xStar x xBar) :
    xBar = xStar :=
  (quadObj_eq_zero_iff hQ xStar xBar).mp (tendsto_nhds_unique hfix htend)

private lemma adamNoMomIter_from_xStar (Q : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (alpha beta2 phi : ℝ) (delta : ℕ → ℝ) (k : ℕ) :
    adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta xStar k = xStar := by
  induction k with
  | zero => exact adamNoMomIter_zero _ _ _ _ _ _
  | succ k ih =>
    apply WithLp.ofLp_injective 2; ext i; rw [adamNoMomIter_succ, ih, quadGrad_self]; simp

/-- **Trivial fixed point (`thm-fixed-pt`)**: for positive-definite `Q`, `x_*` is a fixed point
iff `f(x_k) → 0` (in which case `x_*` is the unique fixed point); in particular `x_*` is a fixed
point when `x_k → x_*`, when `x_k = x_*` eventually, and when initialized at `x_*`. -/
theorem thm_fixed_pt_trivial {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    (xStar : EuclideanSpace ℝ (Fin d)) (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    (IsFixedPoint Q xStar x xStar ↔
        Filter.Tendsto (fun k ↦ quadObj Q xStar (x k)) Filter.atTop (nhds 0)) ∧
      (Filter.Tendsto (fun k ↦ quadObj Q xStar (x k)) Filter.atTop (nhds 0) →
        ∀ xBar, IsFixedPoint Q xStar x xBar ↔ xBar = xStar) ∧
      (Filter.Tendsto x Filter.atTop (nhds xStar) → IsFixedPoint Q xStar x xStar) ∧
      ((∀ᶠ k in Filter.atTop, x k = xStar) → IsFixedPoint Q xStar x xStar) ∧
      ∀ alpha beta2 phi delta,
        IsFixedPoint Q xStar (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta xStar)
          xStar := by
  refine ⟨by simp [quadObj_self], fun htend xBar ↦ ?_, fun hx ↦ ?_, fun hev ↦ ?_, fun a b p δ ↦ ?_⟩
  · exact ⟨fun hf ↦ isFixedPoint_eq_xStar_of_tendsto_zero hQ htend hf, fun h ↦ by simp [h, htend]⟩
  · rw [isFixedPoint_iff]; exact (continuous_quadObj Q xStar).continuousAt.tendsto.comp hx
  · rw [isFixedPoint_iff]; refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hev] with k hk; rw [hk]
  · rw [isFixedPoint_iff]; simp_rw [adamNoMomIter_from_xStar]; exact tendsto_const_nhds

end FixedPointDef

/-! ### Exact energy difference identity (`eq:75-oct6`–`eq:79-oct6`) -/

section EnergyDifference
variable {d : ℕ}

/-- Coordinate denominator `√(v_k^(i) + max((g_0^(i))², φ²) δ_k²)` in the `β₁ = 0` Adam step. -/
def adamNoMomDenom (Q : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (alpha beta2 phi : ℝ) (delta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) : ℝ :=
  Real.sqrt (adamPaperV (quadGrad Q xStar) alpha 0 beta2 phi delta x0 k i +
    max ((quadGrad Q xStar x0 i) ^ 2) (phi ^ 2) * (delta k) ^ 2)

/-- Definitional formula for `adamNoMomDenom`. -/
theorem adamNoMomDenom_def (Q : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (alpha beta2 phi : ℝ) (delta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) :
    adamNoMomDenom Q xStar alpha beta2 phi delta x0 k i =
      Real.sqrt (adamPaperV (quadGrad Q xStar) alpha 0 beta2 phi delta x0 k i +
        max ((quadGrad Q xStar x0 i) ^ 2) (phi ^ 2) * (delta k) ^ 2) := rfl

/-- Normalized gradient vector `u_k = V_k g_k` with coordinates `g_k^(i) / den_k^(i)`. -/
def adamNoMomStepVec (Q : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (alpha beta2 phi : ℝ) (delta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    quadGrad Q xStar (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 k) i /
      adamNoMomDenom Q xStar alpha beta2 phi delta x0 k i

/-- Definitional formula for `adamNoMomStepVec`. -/
theorem adamNoMomStepVec_def (Q : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (alpha beta2 phi : ℝ) (delta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    adamNoMomStepVec Q xStar alpha beta2 phi delta x0 k =
      WithLp.toLp 2 fun i ↦
        quadGrad Q xStar (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 k) i /
          adamNoMomDenom Q xStar alpha beta2 phi delta x0 k i := rfl

/-- Coordinate evaluation of `adamNoMomStepVec`. -/
@[simp]
theorem adamNoMomStepVec_apply (Q : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (alpha beta2 phi : ℝ) (delta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin d) :
    adamNoMomStepVec Q xStar alpha beta2 phi delta x0 k i =
      quadGrad Q xStar (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 k) i /
        adamNoMomDenom Q xStar alpha beta2 phi delta x0 k i := rfl

/-- Nonnegativity of `adamNoMomDenom`. -/
theorem adamNoMomDenom_nonneg (Q : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (alpha beta2 phi : ℝ) (delta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin d) :
    0 ≤ adamNoMomDenom Q xStar alpha beta2 phi delta x0 k i := Real.sqrt_nonneg _

/-- Coordinatewise `ℓ_∞` bound `|adamNoMomStepVec ... k i| ≤ 1` for `0 ≤ beta2`. -/
theorem abs_adamNoMomStepVec_le_one {Q : Matrix (Fin d) (Fin d) ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {alpha beta2 phi : ℝ} (hβ2 : 0 ≤ beta2)
    {delta : ℕ → ℝ} {x0 : EuclideanSpace ℝ (Fin d)} (k : ℕ) (i : Fin d) :
    |adamNoMomStepVec Q xStar alpha beta2 phi delta x0 k i| ≤ 1 := by
  rw [adamNoMomStepVec_apply, abs_div,
    abs_of_nonneg (adamNoMomDenom_nonneg Q xStar alpha beta2 phi delta x0 k i)]
  set den := adamNoMomDenom Q xStar alpha beta2 phi delta x0 k i
  by_cases hden : den = 0
  · simp [hden]
  · have hden_pos : 0 < den :=
      lt_of_le_of_ne (adamNoMomDenom_nonneg Q xStar alpha beta2 phi delta x0 k i) (Ne.symm hden)
    rw [div_le_one hden_pos]
    have hv : (quadGrad Q xStar (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 k)
        i) ^ 2 ≤ adamPaperV (quadGrad Q xStar) alpha 0 beta2 phi delta x0 k i := by
      rw [adamPaperV_eq_sum]
      have hsingle := Finset.single_le_sum (f := fun l ↦ beta2 ^ (k - l) *
          (quadGrad Q xStar (adamPaperIter (quadGrad Q xStar) alpha 0 beta2 phi delta x0 l).params
            i) ^ 2) (fun l hl ↦ mul_nonneg (pow_nonneg hβ2 _) (sq_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
      rw [Nat.sub_self, pow_zero, one_mul] at hsingle; exact hsingle
    have hterm : 0 ≤ max ((quadGrad Q xStar x0 i) ^ 2) (phi ^ 2) * (delta k) ^ 2 :=
      mul_nonneg (le_max_of_le_left (sq_nonneg _)) (sq_nonneg _)
    have hsq : (quadGrad Q xStar (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 k)
        i) ^ 2 ≤ den ^ 2 := by
      dsimp [den]; rw [adamNoMomDenom_def, Real.sq_sqrt
        (add_nonneg (adamPaperV_nonneg _ _ _ _ _ _ _ hβ2 _ _) hterm)]
      exact hv.trans (le_add_of_nonneg_right hterm)
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hden_pos.le]; exact Real.sqrt_le_sqrt hsq

private lemma sq_div_eq_div_sq_mul (a b : ℝ) : a ^ 2 / b = (a / b) ^ 2 * b := by
  by_cases hb : b = 0
  · simp [hb]
  · field_simp [hb]

private lemma adamNoMomIter_succ_sub (Q : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (alpha beta2 phi : ℝ) (delta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 (k + 1) -
        adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 k =
      -(alpha • adamNoMomStepVec Q xStar alpha beta2 phi delta x0 k) := by
  apply WithLp.ofLp_injective 2; ext i
  rw [PiLp.sub_apply, adamNoMomIter_succ, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    adamNoMomStepVec_apply, adamNoMomDenom_def, mul_div_assoc]; ring

/-- One-step quadratic gradient difference `g_{k+1} - g_k = -(α • Q u_k)`. -/
theorem quadGrad_adamNoMomIter_succ_sub (Q : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (alpha beta2 phi : ℝ) (delta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    quadGrad Q xStar (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 (k + 1)) -
        quadGrad Q xStar (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 k) =
      -(alpha • Q.toEuclideanLin (adamNoMomStepVec Q xStar alpha beta2 phi delta x0 k)) := by
  have hsub : (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 (k + 1) - xStar) -
      (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 k - xStar) =
      -(alpha • adamNoMomStepVec Q xStar alpha beta2 phi delta x0 k) := by
    rw [sub_sub_sub_cancel_right]; exact adamNoMomIter_succ_sub Q xStar alpha beta2 phi delta x0 k
  rw [quadGrad_def, quadGrad_def, ← map_sub, hsub, map_neg, map_smul]

/-- Upper Rayleigh bound `⟪u, Q u⟫ ≤ eigMax hQ * ‖u‖ ^ 2`. -/
theorem inner_toEuclideanLin_le_eigMax_mul_norm_sq [NeZero d]
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, Q.toEuclideanLin u⟫ ≤ eigMax hQ * ‖u‖ ^ 2 := by
  have hle : ‖Q.toEuclideanLin u‖ ≤ eigMax hQ * ‖u‖ := by
    rw [← opNorm_posDef_eq_eigMax hQ, ← toEuclideanCLM_apply]
    simpa [cstar_norm_def] using (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q).le_opNorm u
  calc ⟪u, Q.toEuclideanLin u⟫ ≤ ‖u‖ * ‖Q.toEuclideanLin u‖ := real_inner_le_norm _ _
    _ ≤ ‖u‖ * (eigMax hQ * ‖u‖) := mul_le_mul_of_nonneg_left hle (norm_nonneg u)
    _ = eigMax hQ * ‖u‖ ^ 2 := by ring

/-- Lower Rayleigh bound `eigMin hQ * ‖u‖ ^ 2 ≤ ⟪u, Q u⟫`. -/
theorem eigMin_mul_norm_sq_le_inner_toEuclideanLin [NeZero d]
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) (u : EuclideanSpace ℝ (Fin d)) :
    eigMin hQ * ‖u‖ ^ 2 ≤ ⟪u, Q.toEuclideanLin u⟫ := by
  let idx : Fin (Fintype.card (Fin d)) :=
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let lam : ℝ := hQ.isHermitian.eigenvalues₀ idx
  let v : EuclideanSpace ℝ (Fin d) := hQ.isHermitian.eigenvectorBasis (e idx)
  have hlam_pos : 0 < lam := by
    dsimp [lam]; rw [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hQ.isHermitian]
    exact hQ.eigenvalues_pos (e idx)
  have hv_norm : ‖v‖ = 1 := hQ.isHermitian.eigenvectorBasis.orthonormal.1 (e idx)
  have hQv : Q.toEuclideanLin v = lam • v := by
    apply WithLp.ofLp_injective 2
    have hmul := hQ.isHermitian.mulVec_eigenvectorBasis (e idx)
    rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hQ.isHermitian] at hmul
    simpa [v, lam, toLpLin_apply] using hmul
  have hQinv_v : Q⁻¹.toEuclideanLin v = lam⁻¹ • v := by
    have hinv : Q⁻¹.toEuclideanLin (Q.toEuclideanLin v) = v := by
      rw [← LinearMap.comp_apply, ← toLpLin_mul_same,
        Matrix.nonsing_inv_mul Q ((Q.isUnit_iff_isUnit_det).mp hQ.isUnit), toLpLin_one,
        LinearMap.id_apply]
    have hscaled : lam • Q⁻¹.toEuclideanLin v = v := by rw [← map_smul, ← hQv, hinv]
    calc Q⁻¹.toEuclideanLin v = lam⁻¹ • (lam • Q⁻¹.toEuclideanLin v) := by
          rw [smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
      _ = lam⁻¹ • v := by rw [hscaled]
  have hlam_inv_le : lam⁻¹ ≤ (eigMin hQ)⁻¹ := by
    rw [← opNorm_inv_posDef_eq_inv_eigMin hQ]
    calc lam⁻¹ = ‖lam⁻¹ • v‖ := by
          rw [norm_smul, hv_norm, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)]
      _ = ‖Q⁻¹.toEuclideanLin v‖ := by rw [hQinv_v]
      _ ≤ ‖Q⁻¹‖ * ‖v‖ := by
          rw [← toEuclideanCLM_apply]
          simpa [cstar_norm_def] using (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q⁻¹).le_opNorm v
      _ = ‖Q⁻¹‖ := by rw [hv_norm, mul_one]
  have heigMin_le_lam : eigMin hQ ≤ lam := by
    simpa using inv_anti₀ (inv_pos.mpr hlam_pos) hlam_inv_le
  exact (mul_le_mul_of_nonneg_right heigMin_le_lam (sq_nonneg _)).trans
    (hQ.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin u)

/-- **Exact quadratic energy difference identity (`eq:75-oct6`, `eq:76-oct6`)**:
`f(x_k) - f(x_{k+1}) = α ∑_i (g_k^(i))² / den_k^(i) - (α² / 2) ⟨u_k, Q u_k⟩`. -/
theorem quadObj_adamNoMomIter_sub_succ {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsHermitian)
    (xStar : EuclideanSpace ℝ (Fin d)) (alpha beta2 phi : ℝ) (delta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    let xk := adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 k
    let xk1 := adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 (k + 1)
    let u := adamNoMomStepVec Q xStar alpha beta2 phi delta x0 k
    quadObj Q xStar xk - quadObj Q xStar xk1 =
      alpha * ∑ i : Fin d,
          (quadGrad Q xStar xk i) ^ 2 / adamNoMomDenom Q xStar alpha beta2 phi delta x0 k i -
        (alpha ^ 2 / 2) * ⟪u, Q.toEuclideanLin u⟫ := by
  intro xk xk1 u
  have hsym : ⟪xk - xStar, Q.toEuclideanLin u⟫ = ⟪Q.toEuclideanLin (xk - xStar), u⟫ :=
    ((isSymmetric_toEuclideanLin_iff.mpr hQ) (xk - xStar) u).symm
  have hcomm : ⟪u, Q.toEuclideanLin (xk - xStar)⟫ = ⟪Q.toEuclideanLin (xk - xStar), u⟫ :=
    real_inner_comm _ _
  have hx_eq : xk1 - xStar = (xk - xStar) + -(alpha • u) := by
    rw [← adamNoMomIter_succ_sub Q xStar alpha beta2 phi delta x0 k]; abel
  have hinner_eq : ⟪quadGrad Q xStar xk, u⟫ = ∑ i : Fin d,
      (quadGrad Q xStar xk i) ^ 2 / adamNoMomDenom Q xStar alpha beta2 phi delta x0 k i := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, adamNoMomStepVec_apply]; ring
  rw [quadObj_def, quadObj_def, hx_eq]
  simp only [map_add, map_neg, map_smul, inner_add_left, inner_add_right, inner_neg_left,
    inner_neg_right, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  rw [hsym, hcomm, ← quadGrad_def, hinner_eq]; ring

/-- **Normalized quadratic energy difference identity (`eq:79-oct6`)**:
`f(x_k) - f(x_{k+1}) = α ∑_i (u_k^(i))² den_k^(i) - (α² / 2) ⟨u_k, Q u_k⟩`. -/
theorem quadObj_adamNoMomIter_sub_succ_eq_normalized {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsHermitian) (xStar : EuclideanSpace ℝ (Fin d)) (alpha beta2 phi : ℝ)
    (delta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    let xk := adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 k
    let xk1 := adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 (k + 1)
    let u := adamNoMomStepVec Q xStar alpha beta2 phi delta x0 k
    quadObj Q xStar xk - quadObj Q xStar xk1 =
      alpha * ∑ i : Fin d, (u i) ^ 2 * adamNoMomDenom Q xStar alpha beta2 phi delta x0 k i -
        (alpha ^ 2 / 2) * ⟪u, Q.toEuclideanLin u⟫ := by
  intro xk xk1 u; rw [quadObj_adamNoMomIter_sub_succ hQ]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ sq_div_eq_div_sq_mul _ _

end EnergyDifference

/-! ### Unconditional convergence in the large-`δ` regime (`thm-fixed-pt`, Bullet 3) -/

section BulletThree

variable {d : ℕ}

private lemma quadObj_ge_eigMin_mul_norm_sq_quadGrad [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) (xStar x : EuclideanSpace ℝ (Fin d)) :
    (1 / (2 * eigMax hQ ^ 2 / eigMin hQ)) * ‖quadGrad Q xStar x‖ ^ 2 ≤ quadObj Q xStar x ∧
      quadObj Q xStar x ≤ (1 / (2 * eigMin hQ)) * ‖quadGrad Q xStar x‖ ^ 2 := by
  have heigMin_pos : 0 < eigMin hQ := eigMin_pos hQ
  have heigMax_pos : 0 < eigMax hQ := eigMax_pos hQ
  have hgrad_le : ‖quadGrad Q xStar x‖ ≤ eigMax hQ * ‖x - xStar‖ := by
    rw [quadGrad_def, ← opNorm_posDef_eq_eigMax hQ, ← toEuclideanCLM_apply]
    simpa [cstar_norm_def] using (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q).le_opNorm (x - xStar)
  have hgrad_sq : ‖quadGrad Q xStar x‖ ^ 2 ≤ eigMax hQ ^ 2 * ‖x - xStar‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2
  have hx_le : ‖x - xStar‖ ≤ (eigMin hQ)⁻¹ * ‖quadGrad Q xStar x‖ := by
    have hinv : x - xStar = Q⁻¹.toEuclideanLin (quadGrad Q xStar x) := by
      rw [quadGrad_def, ← LinearMap.comp_apply, ← toLpLin_mul_same,
        Matrix.nonsing_inv_mul Q ((Q.isUnit_iff_isUnit_det).mp hQ.isUnit), toLpLin_one,
        LinearMap.id_apply]
    rw [hinv, ← opNorm_inv_posDef_eq_inv_eigMin hQ, ← toEuclideanCLM_apply]
    simpa [cstar_norm_def] using
      (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q⁻¹).le_opNorm (quadGrad Q xStar x)
  have hray := eigMin_mul_norm_sq_le_inner_toEuclideanLin hQ (x - xStar)
  refine ⟨?_, ?_⟩
  · have hlow : (1 / 2 : ℝ) * eigMin hQ * ‖x - xStar‖ ^ 2 ≤ quadObj Q xStar x := by
      rw [quadObj_def]; linarith
    exact ((mul_le_mul_of_nonneg_left hgrad_sq (by positivity)).trans_eq
      (by field_simp [heigMin_pos.ne', heigMax_pos.ne'])).trans hlow
  · rw [quadObj_def, ← quadGrad_def]
    calc (1 / 2 : ℝ) * ⟪x - xStar, quadGrad Q xStar x⟫
        ≤ (1 / 2 : ℝ) * (‖x - xStar‖ * ‖quadGrad Q xStar x‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (((eigMin hQ)⁻¹ * ‖quadGrad Q xStar x‖) * ‖quadGrad Q xStar x‖) := by gcongr
      _ = (1 / (2 * eigMin hQ)) * ‖quadGrad Q xStar x‖ ^ 2 := by ring

/-- **Bullet 3 of `thm-fixed-pt` (unconditional convergence to `x_*`)**: without assuming
coordinatewise gradient-magnitude convergence, if `0 < α`, `β₂ ∈ [0, 1)`, `0 ≤ φ`, `δ_k ≥ 0`
with `δ_k → δ`, `0 < r̄ := min_j max(|g_0^(j)|, φ)`, and `δ > λ_max(Q) α / (2 r̄)`, then
`f(x_k) → 0` and `x_*` is the unique fixed point. -/
theorem thm_fixed_pt_bullet3 [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    {xStar : EuclideanSpace ℝ (Fin d)} {alpha beta2 phi δ : ℝ} {delta : ℕ → ℝ}
    {x0 : EuclideanSpace ℝ (Fin d)}
    (halpha : 0 < alpha) (hbeta2 : beta2 ∈ Set.Ico 0 1) (hphi : 0 ≤ phi)
    (hdelta_nonneg : ∀ k, 0 ≤ delta k)
    (hdelta_lim : Filter.Tendsto delta Filter.atTop (nhds δ))
    (hrBar_pos : 0 < Finset.univ.inf' Finset.univ_nonempty
      fun j ↦ max |quadGrad Q xStar x0 j| phi)
    (hδ_gt : eigMax hQ * alpha /
      (2 * Finset.univ.inf' Finset.univ_nonempty fun j ↦ max |quadGrad Q xStar x0 j| phi) < δ) :
    let x := adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0
    Filter.Tendsto (fun k ↦ quadObj Q xStar (x k)) Filter.atTop (nhds 0) ∧
      ∀ xBar, IsFixedPoint Q xStar x xBar → xBar = xStar := by
  intro x
  set rBar : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ max |quadGrad Q xStar x0 j| phi
  set RBar : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ max |quadGrad Q xStar x0 j| phi
  set δ0 : ℝ := (eigMax hQ * alpha / (2 * rBar) + δ) / 2
  have hthresh_pos : 0 < eigMax hQ * alpha / (2 * rBar) :=
    div_pos (mul_pos (eigMax_pos hQ) halpha) (by positivity)
  have hδ0_gt : eigMax hQ * alpha / (2 * rBar) < δ0 := by dsimp [δ0]; linarith
  have hδ0_lt : δ0 < δ := by dsimp [δ0]; linarith
  have hδ0_pos : 0 < δ0 := hthresh_pos.trans hδ0_gt
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp
    ((hdelta_lim.eventually (Ici_mem_nhds hδ0_lt)).and
      (hdelta_lim.eventually (Iic_mem_nhds (by linarith : δ < δ + 1))))
  set c0 : ℝ := 2 * (rBar * δ0) - alpha * eigMax hQ
  have hc0_pos : 0 < c0 := by
    have hmul : eigMax hQ * alpha / (2 * rBar) * (2 * rBar) = eigMax hQ * alpha := by
      field_simp [hrBar_pos.ne']
    have hlt : eigMax hQ * alpha < δ0 * (2 * rBar) := by
      rw [← hmul]; exact mul_lt_mul_of_pos_right hδ0_gt (by positivity)
    dsimp [c0]; linarith
  have hden_ge : ∀ k ≥ K0, ∀ i : Fin d,
      rBar * δ0 ≤ adamNoMomDenom Q xStar alpha beta2 phi delta x0 k i := fun k hk i ↦ by
    have hr_sq : rBar ^ 2 ≤ max ((quadGrad Q xStar x0 i) ^ 2) (phi ^ 2) := by
      rw [← sq_abs (quadGrad Q xStar x0 i), ← max_sq_eq_of_nonneg (abs_nonneg _) hphi]
      exact pow_le_pow_left₀ hrBar_pos.le (Finset.inf'_le _ (Finset.mem_univ i)) 2
    have harg : (rBar * δ0) ^ 2 ≤ adamPaperV (quadGrad Q xStar) alpha 0 beta2 phi delta x0 k i +
        max ((quadGrad Q xStar x0 i) ^ 2) (phi ^ 2) * (delta k) ^ 2 := by
      calc (rBar * δ0) ^ 2 = rBar ^ 2 * δ0 ^ 2 := by ring
        _ ≤ max ((quadGrad Q xStar x0 i) ^ 2) (phi ^ 2) * (delta k) ^ 2 :=
            mul_le_mul hr_sq (pow_le_pow_left₀ hδ0_pos.le (hK0 k hk).1 2)
              (sq_nonneg _) (le_max_of_le_left (sq_nonneg _))
        _ ≤ _ := le_add_of_nonneg_left (adamPaperV_nonneg _ _ _ _ _ _ _ hbeta2.1 _ _)
    rw [adamNoMomDenom_def, ← Real.sqrt_sq (mul_pos hrBar_pos hδ0_pos).le]
    exact Real.sqrt_le_sqrt harg
  have hstep_u : ∀ k ≥ K0,
      (alpha * c0 / 2) * ‖adamNoMomStepVec Q xStar alpha beta2 phi delta x0 k‖ ^ 2 ≤
        quadObj Q xStar (x k) - quadObj Q xStar (x (k + 1)) := fun k hk ↦ by
    set u := adamNoMomStepVec Q xStar alpha beta2 phi delta x0 k
    have hid := quadObj_adamNoMomIter_sub_succ_eq_normalized hQ.isHermitian
      xStar alpha beta2 phi delta x0 k
    dsimp only at hid; change quadObj Q xStar (x k) - quadObj Q xStar (x (k + 1)) = _ at hid
    have hnorm_u : ‖u‖ ^ 2 = ∑ i : Fin d, (u i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hsum_lo : ∑ i : Fin d, (u i) ^ 2 * (rBar * δ0) ≤
        ∑ i : Fin d, (u i) ^ 2 * adamNoMomDenom Q xStar alpha beta2 phi delta x0 k i :=
      Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hden_ge k hk i) (sq_nonneg _)
    have hray := inner_toEuclideanLin_le_eigMax_mul_norm_sq hQ u
    rw [hid, ← Finset.sum_mul, ← hnorm_u] at *
    nlinarith [hsum_lo, hray, halpha]
  have hanti : Antitone (fun m ↦ quadObj Q xStar (x (K0 + m))) :=
    antitone_nat_of_succ_le fun m ↦ by
      have hdiff := hstep_u (K0 + m) (Nat.le_add_right K0 m)
      have hnn : 0 ≤ (alpha * c0 / 2) *
          ‖adamNoMomStepVec Q xStar alpha beta2 phi delta x0 (K0 + m)‖ ^ 2 := by positivity
      rw [show K0 + (m + 1) = K0 + m + 1 by omega]; linarith
  have hbdd : BddBelow (Set.range fun m ↦ quadObj Q xStar (x (K0 + m))) :=
    ⟨0, fun y hy ↦ by rcases hy with ⟨m, rfl⟩; exact quadObj_nonneg hQ.posSemidef _ _⟩
  have hf_lim : Filter.Tendsto (fun k ↦ quadObj Q xStar (x k)) Filter.atTop
      (nhds (⨅ m, quadObj Q xStar (x (K0 + m)))) :=
    (Filter.tendsto_add_atTop_iff_nat K0).mp
      (by simpa only [add_comm] using tendsto_atTop_ciInf hanti hbdd)
  have hdiff_lim : Filter.Tendsto (fun k ↦ quadObj Q xStar (x k) - quadObj Q xStar (x (k + 1)))
      Filter.atTop (nhds 0) := by
    simpa [sub_self] using hf_lim.sub ((Filter.tendsto_add_atTop_iff_nat 1).mpr hf_lim)
  let M_tail : ℝ := 2 * (eigMax hQ ^ 2 / eigMin hQ) * quadObj Q xStar (x K0)
  let M_head : ℝ := (Finset.range (K0 + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    fun l ↦ ‖quadGrad Q xStar (x l)‖ ^ 2
  set M : ℝ := max M_head M_tail
  have hgrad_all : ∀ l : ℕ, ‖quadGrad Q xStar (x l)‖ ^ 2 ≤ M := fun l ↦ by
    rcases le_or_gt l K0 with hl | hl
    · exact (Finset.le_sup' (fun j ↦ ‖quadGrad Q xStar (x j)‖ ^ 2)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).trans (le_max_left _ _)
    · have hle_f : quadObj Q xStar (x l) ≤ quadObj Q xStar (x K0) := by
        have hsub := hanti (Nat.zero_le (l - K0))
        dsimp only at hsub
        rwa [add_zero, show K0 + (l - K0) = l by omega] at hsub
      have hlow := (quadObj_ge_eigMin_mul_norm_sq_quadGrad hQ xStar (x l)).1
      have hc_pos : 0 < 2 * eigMax hQ ^ 2 / eigMin hQ :=
        div_pos (mul_pos (by norm_num) (sq_pos_of_pos (eigMax_pos hQ))) (eigMin_pos hQ)
      have htl : ‖quadGrad Q xStar (x l)‖ ^ 2 ≤ M_tail := by
        calc ‖quadGrad Q xStar (x l)‖ ^ 2
            = (2 * eigMax hQ ^ 2 / eigMin hQ) *
                ((1 / (2 * eigMax hQ ^ 2 / eigMin hQ)) * ‖quadGrad Q xStar (x l)‖ ^ 2) := by
              field_simp [(eigMax_pos hQ).ne', (eigMin_pos hQ).ne']
          _ ≤ (2 * eigMax hQ ^ 2 / eigMin hQ) * quadObj Q xStar (x l) :=
              mul_le_mul_of_nonneg_left hlow hc_pos.le
          _ ≤ M_tail := (mul_le_mul_of_nonneg_left hle_f hc_pos.le).trans_eq (by
              dsimp [M_tail]; ring)
      exact htl.trans (le_max_right _ _)
  have hM_nn : 0 ≤ M := (sq_nonneg _).trans (hgrad_all 0)
  have hv_le : ∀ k i, adamPaperV (quadGrad Q xStar) alpha 0 beta2 phi delta x0 k i ≤
      M / (1 - beta2) := fun k i ↦ by
    rw [adamPaperV_eq_sum]
    have h1β : 0 < 1 - beta2 := sub_pos.mpr hbeta2.2
    calc ∑ l ∈ Finset.range (k + 1), beta2 ^ (k - l) *
            (quadGrad Q xStar (adamPaperIter (quadGrad Q xStar) alpha 0 beta2 phi delta x0 l).params
              i) ^ 2
        ≤ ∑ l ∈ Finset.range (k + 1), beta2 ^ (k - l) * M := Finset.sum_le_sum fun l _ ↦ by
          have hcoord : |(quadGrad Q xStar (x l)).ofLp i| ≤ ‖quadGrad Q xStar (x l)‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (quadGrad Q xStar (x l)) i
          exact mul_le_mul_of_nonneg_left
            (((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hcoord 2)).trans
              (hgrad_all l))
            (pow_nonneg hbeta2.1 _)
      _ = (∑ l ∈ Finset.range (k + 1), beta2 ^ (k - l)) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / (1 - beta2)) * M :=
          mul_le_mul_of_nonneg_right (geom_sum_pow_le_inv_one_sub hbeta2.1 hbeta2.2 k) hM_nn
      _ = M / (1 - beta2) := by ring
  set Bsq : ℝ := M / (1 - beta2) + RBar ^ 2 * (δ + 1) ^ 2 + 1
  have h1β : 0 < 1 - beta2 := sub_pos.mpr hbeta2.2
  have hBsq_pos : 0 < Bsq := by
    have hdiv_nn : 0 ≤ M / (1 - beta2) := div_nonneg hM_nn h1β.le
    dsimp [Bsq]; positivity
  have hden_le : ∀ k ≥ K0, ∀ i : Fin d,
      (adamNoMomDenom Q xStar alpha beta2 phi delta x0 k i) ^ 2 ≤ Bsq := fun k hk i ↦ by
    have hR : max ((quadGrad Q xStar x0 i) ^ 2) (phi ^ 2) ≤ RBar ^ 2 := by
      rw [← sq_abs (quadGrad Q xStar x0 i), ← max_sq_eq_of_nonneg (abs_nonneg _) hphi]
      exact pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _))
        (Finset.le_sup' (fun j ↦ max |quadGrad Q xStar x0 j| phi) (Finset.mem_univ i)) 2
    have hdk : (delta k) ^ 2 ≤ (δ + 1) ^ 2 := pow_le_pow_left₀ (hdelta_nonneg k) (hK0 k hk).2 2
    rw [adamNoMomDenom_def, Real.sq_sqrt (add_nonneg (adamPaperV_nonneg _ _ _ _ _ _ _ hbeta2.1 _ _)
      (mul_nonneg (le_max_of_le_left (sq_nonneg _)) (sq_nonneg _)))]
    nlinarith [hv_le k i, mul_le_mul hR hdk (sq_nonneg _) (sq_nonneg _)]
  set c2 : ℝ := (alpha * c0 / 2) * (1 / Bsq) * (2 * eigMin hQ)
  have heigMin : 0 < eigMin hQ := eigMin_pos hQ
  have hc2_pos : 0 < c2 := by positivity
  have hf_bound : ∀ k ≥ K0,
      c2 * quadObj Q xStar (x k) ≤ quadObj Q xStar (x k) - quadObj Q xStar (x (k + 1)) := by
    intro k hk
    set u := adamNoMomStepVec Q xStar alpha beta2 phi delta x0 k
    have hnorm_g : ‖quadGrad Q xStar (x k)‖ ^ 2 ≤ Bsq * ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, adamNoMomStepVec_apply, div_pow]
      have hdp : 0 < adamNoMomDenom Q xStar alpha beta2 phi delta x0 k i :=
        (mul_pos hrBar_pos hδ0_pos).trans_le (hden_ge k hk i)
      calc (quadGrad Q xStar (x k) i) ^ 2
          = (adamNoMomDenom Q xStar alpha beta2 phi delta x0 k i) ^ 2 *
              ((quadGrad Q xStar (x k) i) ^ 2 /
                (adamNoMomDenom Q xStar alpha beta2 phi delta x0 k i) ^ 2) := by
              field_simp [hdp.ne']
        _ ≤ Bsq * _ := mul_le_mul_of_nonneg_right (hden_le k hk i)
              (div_nonneg (sq_nonneg _) (sq_nonneg _))
    have hf_le := (quadObj_ge_eigMin_mul_norm_sq_quadGrad hQ xStar (x k)).2
    have hstep := hstep_u k hk
    have hu_ge : (1 / Bsq) * ‖quadGrad Q xStar (x k)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [one_div, inv_mul_le_iff₀ hBsq_pos]; exact hnorm_g
    have h2f : (2 * eigMin hQ) * quadObj Q xStar (x k) ≤ ‖quadGrad Q xStar (x k)‖ ^ 2 := by
      calc (2 * eigMin hQ) * quadObj Q xStar (x k)
          ≤ (2 * eigMin hQ) * ((1 / (2 * eigMin hQ)) * ‖quadGrad Q xStar (x k)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hf_le (by positivity)
        _ = ‖quadGrad Q xStar (x k)‖ ^ 2 := by field_simp [heigMin.ne']
    calc c2 * quadObj Q xStar (x k)
        = (alpha * c0 / 2) * ((1 / Bsq) * ((2 * eigMin hQ) * quadObj Q xStar (x k))) := by
          dsimp [c2]; ring
      _ ≤ (alpha * c0 / 2) * ((1 / Bsq) * ‖quadGrad Q xStar (x k)‖ ^ 2) := by gcongr
      _ ≤ (alpha * c0 / 2) * ‖u‖ ^ 2 := by gcongr
      _ ≤ quadObj Q xStar (x k) - quadObj Q xStar (x (k + 1)) := hstep
  have hf_zero : Filter.Tendsto (fun k ↦ quadObj Q xStar (x k)) Filter.atTop (nhds 0) := by
    have hmul := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff_lim
      (Filter.Eventually.of_forall fun k ↦ mul_nonneg hc2_pos.le (quadObj_nonneg hQ.posSemidef _ _))
      (Filter.eventually_atTop.mpr ⟨K0, hf_bound⟩)
    have hmul2 := hmul.const_mul c2⁻¹
    simp only [mul_zero] at hmul2
    refine Filter.Tendsto.congr (fun k ↦ ?_) hmul2
    rw [← mul_assoc, inv_mul_cancel₀ hc2_pos.ne', one_mul]
  exact ⟨hf_zero, fun xBar hfix ↦ isFixedPoint_eq_xStar_of_tendsto_zero hQ hf_zero hfix⟩

end BulletThree

end Papers.arxiv_2402_07114
