/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Losev, Dmitrii Sheptunov, Xin Geng,
   "On induced L-infinity action of diffeomorphisms on Cochains", arXiv:2406.17922,
   https://arxiv.org/abs/2406.17922, DOI: https://doi.org/10.1016/j.geomphys.2025.105723.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.DifferentialGraded.LInfinityModule.Transfer
public import Papers.arxiv_2406_17922.Circle.Partition

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Induced $L_\infty$ Action Components and Transferred Brackets on the Circle

Formalization of the explicit induced BV action components, transferred $L_\infty$-module brackets,
degree truncation `h ∘ L_V ∘ h = 0`, `DifferentialGraded.IsLInfinityModule` homotopy transfer, and
concrete non-vacuity and quadratic witnesses of Section 4 (`Circle`, Eqs. (71)–(78)) of
Losev–Sheptunov–Geng (`arXiv:2406.17922`).

In the source paper, `v_c = ∑_k c^k v_k = ν_c(t) ∂/∂t` carries Grassmann-odd coordinates
`c^k ∈ L[1]`, so `ν_c(t_i)^2 = 0` identically. Accordingly, evaluating `⟨α^i, L_V h L_V β_j⟩` on a
single commuting complexified vector field `V` retains `V(t_i)^2 ϑ'_j(t_i)`
(`pairAlpha_lieDeriv_homotopy_lieDeriv_beta`, `inducedActionFunctional_eq`), whereas the
antisymmetrized `2`-ary transferred bracket `transferredBracket2_beta_coeff` cancels the symmetric
`V(t_i) W(t_i) ϑ'_j(t_i)` term identically and recovers Eqs. (77)–(78) verbatim.

## Main declarations

* `Papers.arxiv_2406_17922.Circle.pairBeta_extDeriv_alpha`: Eq. (72),
  `⟨β^i, d α_j⟩ = δ_{j-1}^i - δ_j^i`.
* `Papers.arxiv_2406_17922.Circle.pairAlpha_lieDeriv_alpha`: Eq. (73),
  `⟨α^i, L_V α_j⟩ = ν(t_i)(β_{j-1}^i - β_j^i)`.
* `Papers.arxiv_2406_17922.Circle.pairBeta_lieDeriv_beta`: Eq. (74),
  `⟨β^i, L_V β_j⟩ = ν(t_{i+1}) β_j^{i+1} - ν(t_i) β_j^i`.
* `Papers.arxiv_2406_17922.Circle.homotopy_lieDeriv_beta`: Eq. (75), explicit formula for
  `h(L_V β_j)`.
* `Papers.arxiv_2406_17922.Circle.lieDeriv_homotopy_lieDeriv_beta`: Eq. (76), explicit formula
  for `L_V h L_V β_j`.
* `Papers.arxiv_2406_17922.Circle.pairAlpha_lieDeriv_homotopy_lieDeriv_beta`: single-field
  evaluation of `⟨α^i, L_V h L_V β_j⟩`.
* `Papers.arxiv_2406_17922.Circle.inducedActionFunctional`,
  `Papers.arxiv_2406_17922.Circle.inducedActionFunctional_eq`: single-field cochain sector of
  `S^{ind}` (Eq. (78)).
* `Papers.arxiv_2406_17922.Circle.transferredBracket1`,
  `Papers.arxiv_2406_17922.Circle.transferredBracket2`,
  `Papers.arxiv_2406_17922.Circle.transferredBracket2_beta_coeff`,
  `Papers.arxiv_2406_17922.Circle.homotopy_comp_circleLieDeriv_comp_homotopy_eq_zero`,
  `Papers.arxiv_2406_17922.Circle.cochainD_comp_transferredBracket1`,
  `Papers.arxiv_2406_17922.Circle.transferredBracket2_homotopy_rel`: transferred
  $L_\infty$-module brackets, antisymmetrized Eq. (77) formula (`ϑ'_j(t_i)` cancellation), and
  homotopy relations.
* `Papers.arxiv_2406_17922.Circle.circleFormsGrading`,
  `Papers.arxiv_2406_17922.Circle.cochainsGrading`,
  `Papers.arxiv_2406_17922.Circle.transferredBrackets`,
  `Papers.arxiv_2406_17922.Circle.isLInfinityModule_transferredBrackets`,
  `Papers.arxiv_2406_17922.Circle.transferredBrackets_eq_zero_of_two_le`: full
  `DifferentialGraded.IsLInfinityModule` homotopy-transfer hierarchy and higher-bracket vanishing.
* `Papers.arxiv_2406_17922.Circle.smoothBump_witt_witness`,
  `Papers.arxiv_2406_17922.Circle.trigTwo_t1_t2_nonzero_witness`,
  `Papers.arxiv_2406_17922.Circle.trigTwo_singleField_quadratic_witness`: concrete non-vacuity
  and single-field quadratic witnesses.

## Source correspondence

Corresponds to Section 4 (`Circle`) of `arXiv:2406.17922`:
* Eq. (72): `pairBeta_extDeriv_alpha`.
* Eq. (73): `pairAlpha_lieDeriv_alpha`.
* Eq. (74): `pairBeta_lieDeriv_beta`.
* Eq. (75): `homotopy_lieDeriv_beta`.
* Eq. (76): `lieDeriv_homotopy_lieDeriv_beta_two`, `lieDeriv_homotopy_lieDeriv_beta`.
* Eq. (77): `pairAlpha_lieDeriv_homotopy_lieDeriv_beta_two`,
  `pairAlpha_lieDeriv_homotopy_lieDeriv_beta`, `transferredBracket2_beta_coeff`.
* Eq. (78): `inducedActionFunctional`, `inducedActionFunctional_eq`,
  `transferredBracket2_beta_coeff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped DirectSum Topology

namespace Papers.arxiv_2406_17922.Circle

/-! ### 1. Explicit induced action components (Eqs. (72)–(78)) -/

section InducedAction

variable {n : ℕ} [NeZero n] (P : CirclePartition n)

/-- Eq. (72): `⟨β^i, d α_j⟩ = δ_{j-1}^i - δ_j^i` (indices modulo `n`). -/
theorem pairBeta_extDeriv_alpha (i j : Fin n) :
    pairBeta P i (circleD (P.alpha j, 0)) =
      (if i = j - 1 then (1 : ℂ) else 0) - (if i = j then 1 else 0) := by
  rw [circleD_apply, CirclePartition.extDeriv_alpha, pairBeta_apply]
  have h1 : ∀ τ, coeff1 ((0, P.beta (j - 1) - P.beta j) : CircleForms).2 τ =
      ((P.ϑ (j - 1) τ : ℂ) - (P.ϑ j τ : ℂ)) := fun τ ↦ by
    simp only [coeff1_sub, CirclePartition.coeff1_beta]
  have hi1 : IntervalIntegrable (fun τ ↦ (P.ϑ (j - 1) τ : ℂ)) volume (P.t i) (P.tNext i) :=
    (Complex.continuous_ofReal.comp (P.ϑ_smooth (j - 1)).continuous).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun τ ↦ (P.ϑ j τ : ℂ)) volume (P.t i) (P.tNext i) :=
    (Complex.continuous_ofReal.comp (P.ϑ_smooth j).continuous).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr fun τ _ ↦ h1 τ,
    intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    P.integral_ϑ_tNext i (j - 1), P.integral_ϑ_tNext i j]
  split_ifs <;> simp

/-- Eq. (73): `⟨α^i, L_V α_j⟩ = ν(t_i) (β_{j-1}^i - β_j^i)`. -/
theorem pairAlpha_lieDeriv_alpha (V : CircleVectorField) (i j : Fin n) :
    pairAlpha P i (circleLieDeriv V (P.alpha j, 0)) =
      V (P.t i) * ((P.betaVal (j - 1) i : ℂ) - (P.betaVal j i : ℂ)) := by
  simp only [pairAlpha_apply, circleLieDeriv_apply, coeff0_circleLieDerivForm,
    CirclePartition.betaVal_eq]
  have hfn : coeff0 (P.alpha j) = fun s ↦ (P.alphaFun j s : ℂ) := rfl
  have hder : HasDerivAt (fun s ↦ (P.alphaFun j s : ℂ))
      ↑(deriv (P.alphaFun j) (P.t i)) (P.t i) :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (P.t i)
      ((P.alphaFun_smooth j).differentiable (by simp) (P.t i)).hasDerivAt
  rw [hfn, hder.deriv, P.deriv_alphaFun j (P.t i)]
  push_cast; rfl

/-- Eq. (74): `⟨β^i, L_V β_j⟩ = ν(t_{i+1}) β_j^{i+1} - ν(t_i) β_j^i` (indices modulo `n`). -/
theorem pairBeta_lieDeriv_beta (V : CircleVectorField) (i j : Fin n) :
    pairBeta P i (circleLieDeriv V (0, P.beta j)) =
      V (P.t (i + 1)) * (P.betaVal j (i + 1) : ℂ) - V (P.t i) * (P.betaVal j i : ℂ) := by
  rw [pairBeta_apply, circleLieDeriv_apply]
  simp only [coeff1_circleLieDerivForm, CirclePartition.coeff1_beta, CirclePartition.betaVal_eq]
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ V s * (P.ϑ j s : ℂ)) :=
    V.smooth.mul (Complex.ofRealCLM.contDiff.comp (P.ϑ_smooth j))
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun x _ ↦ hsm.differentiable (by simp) x)
    ((contDiff_infty_iff_deriv.mp hsm).2.continuous.intervalIntegrable _ _)]
  exact congrArg (· - V (P.t i) * (P.ϑ j (P.t i) : ℂ))
    (coeff0_at_tNext P (fun s ↦ V s * (P.ϑ j s : ℂ))
      (fun s ↦ by simp [V.periodic s, P.ϑ_periodic j s]) i)

/-- Eq. (75): `h (L_V β_j)(t) = ν(t) ϑ_j(t) - ∑_m ν(t_m) β_j^m α_m(t)`. -/
theorem homotopy_lieDeriv_beta (V : CircleVectorField) (j : Fin n) (t : ℝ) :
    coeff0 (homotopy P (circleLieDeriv V (0, P.beta j))).1 t =
      V t * (P.ϑ j t : ℂ) -
        ∑ m : Fin n, V (P.t m) * (P.betaVal j m : ℂ) * (P.alphaFun m t : ℂ) := by
  let g : CircleForm0 := circleInterior0 V (P.beta j)
  have hcartan : circleLieDeriv V (0, P.beta j) = circleD (g, 0) := by
    have hc := LinearMap.congr_fun (circleLieDeriv_eq_cartan V) (0, P.beta j)
    simpa [g] using hc
  have hhom := LinearMap.congr_fun (circleD_comp_homotopy_add_homotopy_comp_circleD P) (g, 0)
  have h0 : homotopy P (circleD (g, 0)) = (g, 0) - inclZ P (projZ P (g, 0)) := by
    have hL : (circleD ∘ₗ homotopy P + homotopy P ∘ₗ circleD) (g, 0) =
        homotopy P (circleD (g, 0)) := by
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        homotopy_fst_zero, _root_.map_zero, zero_add]
    rw [hL] at hhom; simpa using hhom
  have hf := congrArg (fun a : CircleForms ↦ coeff0 a.1 t) (hcartan ▸ h0)
  simpa [g, inclZ_apply, projZ_apply, pairAlpha_apply, coeff0_sum_fin, coeff0_smul,
    CirclePartition.betaVal_eq, mul_assoc] using hf

/-- Bilinear version of Eq. (76). -/
theorem lieDeriv_homotopy_lieDeriv_beta_two (V W : CircleVectorField) (j : Fin n) (t : ℝ) :
    coeff0 (circleLieDeriv V (homotopy P (circleLieDeriv W (0, P.beta j)))).1 t =
      V t * deriv W t * (P.ϑ j t : ℂ) + V t * W t * ↑(deriv (P.ϑ j) t) -
        V t * ∑ m : Fin n, W (P.t m) * (P.betaVal j m : ℂ) *
          ((P.ϑ (m - 1) t : ℂ) - (P.ϑ m t : ℂ)) := by
  have heq_fun : coeff0 (homotopy P (circleLieDeriv W (0, P.beta j))).1 =
      fun s ↦ W s * (P.ϑ j s : ℂ) -
        ∑ m : Fin n, W (P.t m) * (P.betaVal j m : ℂ) * (P.alphaFun m s : ℂ) :=
    funext (homotopy_lieDeriv_beta P W j)
  have hϑj := (P.ϑ_smooth j).differentiable (by simp) t
  have hterm : ∀ m : Fin n,
      HasDerivAt (fun s ↦ W (P.t m) * (P.betaVal j m : ℂ) * (P.alphaFun m s : ℂ))
        (W (P.t m) * (P.betaVal j m : ℂ) * ((P.ϑ (m - 1) t : ℂ) - (P.ϑ m t : ℂ))) t := fun m ↦ by
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((P.alphaFun_smooth m).differentiable (by simp) t).hasDerivAt
    rw [P.deriv_alphaFun m t] at h1
    simpa using h1.const_mul (W (P.t m) * (P.betaVal j m : ℂ))
  have hmain : HasDerivAt (fun s ↦ W s * (P.ϑ j s : ℂ))
      (deriv W t * (P.ϑ j t : ℂ) + W t * ↑(deriv (P.ϑ j) t)) t := by
    have hd : HasDerivAt (fun s ↦ (P.ϑ j s : ℂ)) ↑(deriv (P.ϑ j) t) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hϑj.hasDerivAt
    exact (W.smooth.differentiable (by simp) t).hasDerivAt.mul hd
  have hL : coeff0 (circleLieDeriv V (homotopy P (circleLieDeriv W (0, P.beta j)))).1 t =
      V t * deriv (coeff0 (homotopy P (circleLieDeriv W (0, P.beta j))).1) t := by
    rw [circleLieDeriv_apply]; exact coeff0_circleLieDerivForm V _ t
  rw [hL, heq_fun, (hmain.fun_sub (HasDerivAt.fun_sum fun m _ ↦ hterm m)).deriv]
  ring

/-- Eq. (76) for a single vector field `V = ν(t) ∂/∂t`. -/
theorem lieDeriv_homotopy_lieDeriv_beta (V : CircleVectorField) (j : Fin n) (t : ℝ) :
    coeff0 (circleLieDeriv V (homotopy P (circleLieDeriv V (0, P.beta j)))).1 t =
      V t * deriv V t * (P.ϑ j t : ℂ) + V t ^ 2 * ↑(deriv (P.ϑ j) t) -
        V t * ∑ m : Fin n, V (P.t m) * (P.betaVal j m : ℂ) *
          ((P.ϑ (m - 1) t : ℂ) - (P.ϑ m t : ℂ)) := by
  simpa only [sq] using lieDeriv_homotopy_lieDeriv_beta_two P V V j t

/-- Bilinear two-field evaluation of `⟨α^i, L_V h L_W β_j⟩`. -/
theorem pairAlpha_lieDeriv_homotopy_lieDeriv_beta_two (V W : CircleVectorField) (i j : Fin n) :
    pairAlpha P i (circleLieDeriv V (homotopy P (circleLieDeriv W (0, P.beta j)))) =
      V (P.t i) * deriv W (P.t i) * (P.betaVal j i : ℂ) +
        V (P.t i) * W (P.t i) * ↑(deriv (P.ϑ j) (P.t i)) -
        V (P.t i) * ∑ m : Fin n, W (P.t m) * (P.betaVal j m : ℂ) *
          ((P.betaVal (m - 1) i : ℂ) - (P.betaVal m i : ℂ)) :=
  lieDeriv_homotopy_lieDeriv_beta_two P V W j (P.t i)

/-- Single-field evaluation of `⟨α^i, L_V h L_V β_j⟩` for a commuting complexified vector field
`V = ν(t) ∂/∂t`, retaining the symmetric `V(t_i)^2 ϑ'_j(t_i)` term from Eq. (76). For
Grassmann-odd coordinates `c^a` (`ν_c(t_i)^2 = 0`), antisymmetrization in `(V, W)` cancels this
symmetric term identically (`transferredBracket2_beta_coeff`), recovering Eq. (77) verbatim. -/
theorem pairAlpha_lieDeriv_homotopy_lieDeriv_beta (V : CircleVectorField) (i j : Fin n) :
    pairAlpha P i (circleLieDeriv V (homotopy P (circleLieDeriv V (0, P.beta j)))) =
      V (P.t i) * deriv V (P.t i) * (P.betaVal j i : ℂ) +
        V (P.t i) ^ 2 * ↑(deriv (P.ϑ j) (P.t i)) -
        V (P.t i) * ∑ m : Fin n, V (P.t m) * (P.betaVal j m : ℂ) *
          ((P.betaVal (m - 1) i : ℂ) - (P.betaVal m i : ℂ)) := by
  simpa only [sq] using pairAlpha_lieDeriv_homotopy_lieDeriv_beta_two P V V i j

/-- Cochain sector of the induced BV action `S^{ind}` (Eq. (78)). -/
def inducedActionFunctional (V : CircleVectorField) (φStar ψStar φ ψ : Fin n → ℂ) : ℂ :=
  let φZ : CircleForms := inclZ P (φ, ψ)
  (∑ i : Fin n, ψStar i * pairBeta P i (circleD φZ)) -
    (∑ i : Fin n, φStar i * pairAlpha P i (circleLieDeriv V φZ)) +
    (∑ i : Fin n, ψStar i * pairBeta P i (circleLieDeriv V φZ)) +
    (∑ i : Fin n, φStar i * pairAlpha P i (circleLieDeriv V (homotopy P (circleLieDeriv V φZ))))

/-- Explicit coordinate expansion of `inducedActionFunctional` evaluated on a single commuting
complexified vector field `V` (retaining `V(t_i)^2 ϑ'_j(t_i)`). Under the paper's Grassmann-odd
coordinate convention (`ν_c(t_i)^2 = 0`), antisymmetrization in `(V, W)` cancels this symmetric
term identically (`transferredBracket2_beta_coeff`), recovering Eqs. (77)–(78) verbatim. -/
theorem inducedActionFunctional_eq (V : CircleVectorField) (φStar ψStar φ ψ : Fin n → ℂ) :
    inducedActionFunctional P V φStar ψStar φ ψ =
      (∑ i : Fin n, ∑ j : Fin n, ψStar i * ((if i = j - 1 then 1 else 0) -
          (if i = j then 1 else 0)) * φ j) -
        (∑ i : Fin n, ∑ j : Fin n, φStar i * V (P.t i) *
          ((P.betaVal (j - 1) i : ℂ) - (P.betaVal j i : ℂ)) * φ j) +
        (∑ i : Fin n, ∑ j : Fin n, ψStar i * (V (P.t (i + 1)) * (P.betaVal j (i + 1) : ℂ) -
          V (P.t i) * (P.betaVal j i : ℂ)) * ψ j) +
        (∑ i : Fin n, ∑ j : Fin n, φStar i *
          (V (P.t i) * deriv V (P.t i) * (P.betaVal j i : ℂ) +
            V (P.t i) ^ 2 * ↑(deriv (P.ϑ j) (P.t i)) -
            V (P.t i) * ∑ m : Fin n, V (P.t m) * (P.betaVal j m : ℂ) *
              ((P.betaVal (m - 1) i : ℂ) - (P.betaVal m i : ℂ))) * ψ j) := by
  unfold inducedActionFunctional
  have hsplit : inclZ P (φ, ψ) = inclZ P (φ, 0) + inclZ P (0, ψ) := by
    rw [← map_add]; congr 1; apply Prod.ext <;> simp
  have hD : ∀ i : Fin n, pairBeta P i (circleD (inclZ P (φ, ψ))) =
      ∑ j : Fin n, ((if i = j - 1 then (1 : ℂ) else 0) - (if i = j then 1 else 0)) * φ j :=
    fun i ↦ by
      rw [hsplit, map_add, map_add]
      have h0 : pairBeta P i (circleD (inclZ P (0, ψ))) = 0 := by
        rw [inclZ_zero_snd]; simp
      rw [h0, add_zero, inclZ_fst_zero, _root_.map_sum, _root_.map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [LinearMap.map_smul, smul_eq_mul, pairBeta_extDeriv_alpha, mul_comm]
  have hLα : ∀ i : Fin n, pairAlpha P i (circleLieDeriv V (inclZ P (φ, ψ))) =
      ∑ j : Fin n, V (P.t i) * ((P.betaVal (j - 1) i : ℂ) - (P.betaVal j i : ℂ)) * φ j :=
    fun i ↦ by
      rw [hsplit, map_add, map_add]
      have h0 : pairAlpha P i (circleLieDeriv V (inclZ P (0, ψ))) = 0 := by
        rw [inclZ_zero_snd]; simp
      rw [h0, add_zero, inclZ_fst_zero, _root_.map_sum, _root_.map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [LinearMap.map_smul, smul_eq_mul, pairAlpha_lieDeriv_alpha, mul_comm]
  have hLβ : ∀ i : Fin n, pairBeta P i (circleLieDeriv V (inclZ P (φ, ψ))) =
      ∑ j : Fin n, (V (P.t (i + 1)) * (P.betaVal j (i + 1) : ℂ) -
        V (P.t i) * (P.betaVal j i : ℂ)) * ψ j := fun i ↦ by
      rw [hsplit, map_add, map_add]
      have h0 : pairBeta P i (circleLieDeriv V (inclZ P (φ, 0))) = 0 := by
        rw [inclZ_fst_zero]; simp
      rw [h0, zero_add, inclZ_zero_snd, _root_.map_sum, _root_.map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [LinearMap.map_smul, smul_eq_mul, pairBeta_lieDeriv_beta, mul_comm]
  have hLhLβ : ∀ i : Fin n,
      pairAlpha P i (circleLieDeriv V (homotopy P (circleLieDeriv V (inclZ P (φ, ψ))))) =
        ∑ j : Fin n, (V (P.t i) * deriv V (P.t i) * (P.betaVal j i : ℂ) +
          V (P.t i) ^ 2 * ↑(deriv (P.ϑ j) (P.t i)) -
          V (P.t i) * ∑ m : Fin n, V (P.t m) * (P.betaVal j m : ℂ) *
            ((P.betaVal (m - 1) i : ℂ) - (P.betaVal m i : ℂ))) * ψ j := fun i ↦ by
      have h0 : homotopy P (circleLieDeriv V (inclZ P (φ, 0))) = 0 := by
        rw [inclZ_fst_zero, _root_.map_sum, _root_.map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [LinearMap.map_smul, LinearMap.map_smul, circleLieDeriv_apply]
        rw [show circleLieDerivForm V (0 : CircleForm1) = 0 from _root_.map_zero _]
        rw [homotopy_fst_zero, smul_zero]
      rw [hsplit, map_add, map_add, map_add, map_add, h0, _root_.map_zero, _root_.map_zero,
        zero_add, inclZ_zero_snd, _root_.map_sum, _root_.map_sum, _root_.map_sum, _root_.map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [LinearMap.map_smul, smul_eq_mul, pairAlpha_lieDeriv_homotopy_lieDeriv_beta,
          mul_comm]
  simp_rw [hD, hLα, hLβ, hLhLβ, Finset.mul_sum, mul_assoc]

/-! ### 2. Transferred $L_\infty$-module brackets on `Cochains n` -/

/-- Arity-`1` transferred action `T₁(V) = P_Z ∘ L_V ∘ I_Z` on `Cochains n`. -/
def transferredBracket1 (V : CircleVectorField) : Cochains n →ₗ[ℂ] Cochains n :=
  projZ P ∘ₗ circleLieDeriv V ∘ₗ inclZ P

/-- Arity-`2` transferred $L_\infty$-module bracket
`T₂(V, W) = P_Z ∘ (L_V h L_W - L_W h L_V) ∘ I_Z` on `Cochains n`. -/
def transferredBracket2 (V W : CircleVectorField) : Cochains n →ₗ[ℂ] Cochains n :=
  projZ P ∘ₗ (circleLieDeriv V ∘ₗ homotopy P ∘ₗ circleLieDeriv W -
    circleLieDeriv W ∘ₗ homotopy P ∘ₗ circleLieDeriv V) ∘ₗ inclZ P

/-- **Eq. (77)** in antisymmetrized `2`-ary bracket form: in `T₂(V, W)`, the symmetric
`V(t_i) W(t_i) ϑ'_j(t_i)` terms cancel identically upon antisymmetrization (matching
`ν_c(t_i)^2 = 0` for Grassmann-odd coordinates `c^a`), recovering Eq. (77) verbatim. -/
theorem transferredBracket2_beta_coeff (V W : CircleVectorField) (i j : Fin n) :
    (transferredBracket2 P V W (0, Pi.single j 1)).1 i =
      ⁅V, W⁆ (P.t i) * (P.betaVal j i : ℂ) -
        ∑ m : Fin n, (V (P.t i) * W (P.t m) - W (P.t i) * V (P.t m)) *
          (P.betaVal j m : ℂ) * ((P.betaVal (m - 1) i : ℂ) - (P.betaVal m i : ℂ)) := by
  have h1 : pairAlpha P i (circleLieDeriv V (homotopy P (circleLieDeriv W (0, P.beta j)))) -
      pairAlpha P i (circleLieDeriv W (homotopy P (circleLieDeriv V (0, P.beta j)))) =
      (transferredBracket2 P V W (0, Pi.single j 1)).1 i := by
    simp only [transferredBracket2, LinearMap.comp_apply, LinearMap.sub_apply, inclZ_zero_single,
      map_sub, projZ_apply, Prod.fst_sub, Pi.sub_apply]
  rw [← h1, pairAlpha_lieDeriv_homotopy_lieDeriv_beta_two,
    pairAlpha_lieDeriv_homotopy_lieDeriv_beta_two, CircleVectorField.bracket_apply]
  simp_rw [Finset.mul_sum]
  have hring :
      (V (P.t i) * deriv W (P.t i) * (P.betaVal j i : ℂ) +
          V (P.t i) * W (P.t i) * ↑(deriv (P.ϑ j) (P.t i))) -
        (W (P.t i) * deriv V (P.t i) * (P.betaVal j i : ℂ) +
          W (P.t i) * V (P.t i) * ↑(deriv (P.ϑ j) (P.t i))) =
        (V (P.t i) * deriv W (P.t i) - W (P.t i) * deriv V (P.t i)) * (P.betaVal j i : ℂ) := by
    ring
  rw [show ∀ a b c d : ℂ, (a - b) - (c - d) = (a - c) - (b - d) from fun _ _ _ _ ↦ by ring,
    hring, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Degree truncation: `h ∘ L_V ∘ h = 0`, so transferred brackets of arity `≥ 3` vanish. -/
@[simp] theorem homotopy_comp_circleLieDeriv_comp_homotopy_eq_zero (V : CircleVectorField) :
    homotopy P ∘ₗ circleLieDeriv V ∘ₗ homotopy P = 0 := by
  apply LinearMap.ext; intro a
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, circleLieDeriv_apply, homotopy_snd]
  rw [show circleLieDerivForm V (0 : CircleForm1) = 0 from _root_.map_zero _]
  exact homotopy_fst_zero P _

/-- Arity-`1` $L_\infty$-module relation: `T₁(V)` commutes with `d_Z`. -/
theorem cochainD_comp_transferredBracket1 (V : CircleVectorField) :
    cochainD n ∘ₗ transferredBracket1 P V = transferredBracket1 P V ∘ₗ cochainD n := by
  apply LinearMap.ext; intro c
  simp only [transferredBracket1, LinearMap.comp_apply]
  rw [← circleContraction_proj, ← (circleContraction P).proj_dM_apply]
  have h1 : circleD (circleLieDeriv V (inclZ P c)) = circleLieDeriv V (circleD (inclZ P c)) :=
    LinearMap.congr_fun (circleD_comp_circleLieDeriv V) (inclZ P c)
  rw [h1, ← circleContraction_incl, (circleContraction P).dM_incl_apply, circleContraction_incl]

/-- Arity-`2` $L_\infty$-module relation:
`d_Z ∘ T₂(V, W) + T₂(V, W) ∘ d_Z = T₁([V, W]) - [T₁(V), T₁(W)]`. -/
theorem transferredBracket2_homotopy_rel (V W : CircleVectorField) :
    cochainD n ∘ₗ transferredBracket2 P V W + transferredBracket2 P V W ∘ₗ cochainD n =
      transferredBracket1 P ⁅V, W⁆ -
        (transferredBracket1 P V ∘ₗ transferredBracket1 P W -
          transferredBracket1 P W ∘ₗ transferredBracket1 P V) := by
  have hL : ∀ A B : CircleVectorField, ∀ c : Cochains n,
      cochainD n (projZ P (circleLieDeriv A (homotopy P (circleLieDeriv B (inclZ P c))))) =
        projZ P (circleLieDeriv A (circleD (homotopy P (circleLieDeriv B (inclZ P c))))) :=
    fun A B c ↦ by
      rw [← circleContraction_proj, ← (circleContraction P).proj_dM_apply,
        ← LinearMap.comp_apply (f := circleD), circleD_comp_circleLieDeriv, LinearMap.comp_apply]
  have hR : ∀ A B : CircleVectorField, ∀ c : Cochains n,
      projZ P (circleLieDeriv A (homotopy P (circleLieDeriv B (inclZ P (cochainD n c))))) =
        projZ P (circleLieDeriv A (homotopy P (circleD (circleLieDeriv B (inclZ P c))))) :=
    fun A B c ↦ by
      rw [← circleContraction_incl, ← (circleContraction P).dM_incl_apply,
        ← LinearMap.comp_apply (f := circleLieDeriv B), ← circleD_comp_circleLieDeriv,
        LinearMap.comp_apply]
  have hsingle : ∀ A B : CircleVectorField, ∀ c : Cochains n,
      cochainD n (projZ P (circleLieDeriv A (homotopy P (circleLieDeriv B (inclZ P c))))) +
        projZ P (circleLieDeriv A (homotopy P (circleLieDeriv B (inclZ P (cochainD n c))))) =
      projZ P (circleLieDeriv A (circleLieDeriv B (inclZ P c))) -
        transferredBracket1 P A (transferredBracket1 P B c) := fun A B c ↦ by
    rw [hL A B c, hR A B c, ← map_add, ← map_add]
    have hhom : circleD (homotopy P (circleLieDeriv B (inclZ P c))) +
        homotopy P (circleD (circleLieDeriv B (inclZ P c))) =
        circleLieDeriv B (inclZ P c) - inclZ P (projZ P (circleLieDeriv B (inclZ P c))) := by
      simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply] using
        LinearMap.congr_fun (circleD_comp_homotopy_add_homotopy_comp_circleD P)
          (circleLieDeriv B (inclZ P c))
    rw [hhom, map_sub, map_sub]; rfl
  apply LinearMap.ext; intro c
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, transferredBracket2,
    map_sub]
  have h1 := hsingle V W c
  have h2 := hsingle W V c
  have hlie : circleLieDeriv ⁅V, W⁆ (inclZ P c) =
      circleLieDeriv V (circleLieDeriv W (inclZ P c)) -
        circleLieDeriv W (circleLieDeriv V (inclZ P c)) := by
    simpa only [LinearMap.sub_apply, LinearMap.comp_apply] using
      LinearMap.congr_fun (circleLieDeriv_bracket V W) (inclZ P c)
  simp only [transferredBracket1, LinearMap.comp_apply] at h1 h2 ⊢
  rw [hlie, map_sub]
  calc
    (cochainD n (projZ P (circleLieDeriv V (homotopy P (circleLieDeriv W (inclZ P c))))) -
        cochainD n (projZ P (circleLieDeriv W (homotopy P (circleLieDeriv V (inclZ P c)))))) +
      (projZ P (circleLieDeriv V (homotopy P (circleLieDeriv W (inclZ P (cochainD n c))))) -
        projZ P (circleLieDeriv W (homotopy P (circleLieDeriv V (inclZ P (cochainD n c))))))
      = (cochainD n (projZ P (circleLieDeriv V (homotopy P (circleLieDeriv W (inclZ P c))))) +
          projZ P (circleLieDeriv V (homotopy P (circleLieDeriv W (inclZ P (cochainD n c)))))) -
        (cochainD n (projZ P (circleLieDeriv W (homotopy P (circleLieDeriv V (inclZ P c))))) +
          projZ P (circleLieDeriv W (homotopy P (circleLieDeriv V (inclZ P (cochainD n c)))))) := by
        abel
    _ = _ := by rw [h1, h2]; abel

end InducedAction

/-! ### 3. Concrete non-vacuity and single-field quadratic witnesses -/

/-- Non-vacuity witness on `CirclePartition.smoothBump 3`: `[v₁, v₋₂] = -3i v₋₁ ≠ 0` and
`(circleContraction P).homotopy` is nonzero on `e^{it} dt`. -/
theorem smoothBump_witt_witness :
    let P := CirclePartition.smoothBump 3
    ⁅wittGen 1, wittGen (-2)⁆ = (-3 * Complex.I) • wittGen (-1) ∧
      ⁅wittGen 1, wittGen (-2)⁆ ≠ 0 ∧
      (circleContraction P).homotopy
        (0, form1OfFun (wittGen 1) (wittGen 1).smooth (wittGen 1).periodic) ≠ 0 := by
  intro P
  have hbr : ⁅wittGen 1, wittGen (-2)⁆ = (-3 * Complex.I) • wittGen (-1) := by
    rw [lie_wittGen]; congr 1; norm_num; ring
  refine ⟨hbr, fun h0 ↦ ?_, fun hh ↦ ?_⟩
  · have hv := congrArg (fun V : CircleVectorField ↦ V 0) h0
    rw [hbr, CircleVectorField.smul_apply, wittGen_apply] at hv; simp at hv
  · let a₁ := form1OfFun (wittGen 1) (wittGen 1).smooth (wittGen 1).periodic
    have hh' : homotopy P (0, a₁) = 0 := by simpa [circleContraction_homotopy] using hh
    have h1 := congrArg (fun a : CircleForms ↦ coeff0 a.1 (Real.pi / 6)) hh'
    have hexp_pi6 : ∫ τ in (0 : ℝ)..Real.pi / 6, coeff1 a₁ τ =
        (Complex.exp (Complex.I * ↑(Real.pi / 6)) - 1) / Complex.I := by
      have hcoeff : coeff1 a₁ = fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)) := funext fun t ↦ by
        rw [coeff1_form1OfFun, wittGen_apply]; simp
      rw [hcoeff]
      have hder : ∀ x ∈ uIcc 0 (Real.pi / 6),
          HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ)) / Complex.I)
            (Complex.exp (Complex.I * (x : ℂ))) x := fun x _ ↦ by
        have hd1 : HasDerivAt (fun y : ℝ ↦ Complex.I * (y : ℂ)) Complex.I x := by
          simpa [Complex.ofRealCLM_apply] using
            (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul Complex.I
        simpa [mul_div_cancel_right₀ _ Complex.I_ne_zero] using hd1.cexp.div_const Complex.I
      have hcont : Continuous (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.ofRealCLM.continuous)
      simpa [sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        (hcont.intervalIntegrable 0 (Real.pi / 6))
    have hcell : ∀ j : Fin 3, ∫ τ in (0 : ℝ)..Real.pi / 6, (P.ϑ j τ : ℂ) = 0 := fun j ↦ by
      rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le (by positivity)]
      have hsub : ∫ τ in Ioc 0 (Real.pi / 6), P.ϑ j τ = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        rw [CirclePartition.smoothBump_vartheta]
        fin_cases j
        · beta_reduce
          simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero]
          rw [perBump_eq_of_Ioo (k := 0) (by simpa using hx.1.le)
              (by simpa using hx.2.trans_lt (by linarith [Real.pi_pos])),
            Int.cast_zero, zero_mul, sub_zero, normBump_eq,
            rawBump_zero_of_le (by positivity [Real.pi_pos]) (by linarith [hx.2]), zero_div]
        · rw [perBump_eq_of_Ioo (k := -1) (by push_cast; linarith [hx.1, Real.pi_pos])
            (by push_cast; linarith [hx.2, Real.pi_pos]), normBump_eq,
            rawBump_zero_of_ge (by positivity [Real.pi_pos])
              (by push_cast; linarith [hx.1, Real.pi_pos]), zero_div]
        · rw [perBump_eq_of_Ioo (k := -1) (by push_cast; linarith [hx.1, Real.pi_pos])
            (by push_cast; linarith [hx.2, Real.pi_pos]), normBump_eq,
            rawBump_zero_of_ge (by positivity [Real.pi_pos])
              (by push_cast; linarith [hx.1, Real.pi_pos]), zero_div]
      simp [hsub]
    simp only [coeff0_homotopy_fst, homotopy1Fun_eq, hcell, mul_zero,
      Finset.sum_const_zero, sub_zero, Prod.fst_zero, coeff0_zero] at h1
    rw [hexp_pi6] at h1
    rcases div_eq_zero_iff.mp h1 with hsub | hI
    · have hexp1 : Complex.exp (↑(Real.pi / 6) * Complex.I) = 1 := by
        simpa [mul_comm Complex.I _] using sub_eq_zero.mp hsub
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hexp1
      have hre : Real.cos (Real.pi / 6) = 1 := by simpa using congrArg Complex.re hexp1
      rw [Real.cos_pi_div_six] at hre
      nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    · exact Complex.I_ne_zero hI

/-- Active non-vacuity witness on `CirclePartition.trigTwo`: both `T₁(wittGen 0)` and
`T₂(wittGen 0, wittGen 1)` are nonzero. -/
theorem trigTwo_t1_t2_nonzero_witness :
    let P := CirclePartition.trigTwo
    transferredBracket1 P (wittGen 0) ≠ 0 ∧ transferredBracket2 P (wittGen 0) (wittGen 1) ≠ 0 := by
  intro P
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hv := congrArg (fun c : Cochains 2 ↦ c.1 0) (LinearMap.congr_fun h1 (Pi.single 0 1, 0))
    have hval : (transferredBracket1 P (wittGen 0) (Pi.single 0 1, 0)).1 0 = -1 / 2 := by
      simp only [transferredBracket1, LinearMap.comp_apply, inclZ_single_zero, projZ_apply]
      rw [pairAlpha_lieDeriv_alpha]
      simp [P, CirclePartition.betaVal_eq, CirclePartition.trigTwo_t,
        CirclePartition.trigTwo_vartheta]
      norm_num
    rw [hval] at hv; norm_num at hv
  · have hv := congrArg (fun c : Cochains 2 ↦ (c.1 0).im)
      (LinearMap.congr_fun h2 (0, Pi.single 0 1))
    rw [transferredBracket2_beta_coeff P (wittGen 0) (wittGen 1) 0 0] at hv
    have hbr : ⁅wittGen 0, wittGen 1⁆ (P.t 0) = Complex.I := by
      rw [lie_wittGen]; simp [P, CirclePartition.trigTwo_t]
    have hβ00 : P.betaVal 0 0 = 1 / (2 * Real.pi) + 1 / 4 := by
      simp [P, CirclePartition.betaVal_eq, CirclePartition.trigTwo_t,
        CirclePartition.trigTwo_vartheta]
    have hβ01 : P.betaVal 0 1 = 1 / (2 * Real.pi) - 1 / 4 := by
      have hcos3 : Real.cos (3 * Real.pi) = -1 := by
        rw [show 3 * Real.pi = ↑(3 : ℕ) * Real.pi by norm_num, Real.cos_nat_mul_pi]; norm_num
      simp [P, CirclePartition.betaVal_eq, CirclePartition.trigTwo_t,
        CirclePartition.trigTwo_vartheta, hcos3]; ring
    have hβ10 : P.betaVal 1 0 = 1 / (2 * Real.pi) - 1 / 4 := by
      simp [P, CirclePartition.betaVal_eq, CirclePartition.trigTwo_t,
        CirclePartition.trigTwo_vartheta]; ring
    have him_sum :
        (∑ m : Fin 2, ((wittGen 0 (P.t 0) * wittGen 1 (P.t m) -
            wittGen 1 (P.t 0) * wittGen 0 (P.t m)) * (P.betaVal 0 m : ℂ) *
            ((P.betaVal (m - 1) 0 : ℂ) - (P.betaVal m 0 : ℂ)))).im = 0 := by
      rw [Fin.sum_univ_two]
      have ht0 : P.t 0 = 0 := CirclePartition.trigTwo_t 0
      have ht1 : P.t 1 = Real.pi := CirclePartition.trigTwo_t 1
      simp [ht0, ht1, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    simp only [Complex.sub_im, hbr, hβ00, him_sum, sub_zero, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im, one_mul, LinearMap.zero_apply, Prod.fst_zero,
      Pi.zero_apply, Complex.zero_im] at hv
    linarith [show (0 : ℝ) < 1 / (2 * Real.pi) + 1 / 4 by positivity [Real.pi_pos]]

/-- Concrete single-field evaluation on `CirclePartition.trigTwo` with the commuting vector field
`V = wittGen 0 = ∂/∂t`: the symmetric single-field contribution `V(t₀)² ϑ'₀(t₀)` equals `1/4 ≠ 0`
(whereas upon antisymmetrization in `(V, W)`, matching Grassmann-odd coordinates `ν_c(t₀)² = 0`,
this term cancels identically by `transferredBracket2_beta_coeff`). -/
theorem trigTwo_singleField_quadratic_witness :
    let P := CirclePartition.trigTwo
    let V := wittGen 0
    let noThetaDerivRHS : ℂ :=
      V (P.t 0) * deriv V (P.t 0) * (P.betaVal 0 0 : ℂ) -
        V (P.t 0) * ∑ m : Fin 2, V (P.t m) * (P.betaVal 0 m : ℂ) *
          ((P.betaVal (m - 1) 0 : ℂ) - (P.betaVal m 0 : ℂ))
    pairAlpha P 0 (circleLieDeriv V (homotopy P (circleLieDeriv V (0, P.beta 0)))) -
        noThetaDerivRHS = (1 / 4 : ℂ) ∧
      pairAlpha P 0 (circleLieDeriv V (homotopy P (circleLieDeriv V (0, P.beta 0)))) ≠
        noThetaDerivRHS := by
  intro P V noThetaDerivRHS
  have hderiv : deriv (P.ϑ 0) (P.t 0) = 1 / 4 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 4 : ℝ) * Real.sin x) ((1 / 4 : ℝ) * Real.cos 0) 0 :=
      (Real.hasDerivAt_sin 0).const_mul (1 / 4)
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 / 4 : ℝ) * Real.cos (3 * x))
        ((1 / 4 : ℝ) * (-Real.sin (3 * 0) * 3)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul 3).cos).const_mul (1 / 4 : ℝ) |>.congr_deriv
        (by norm_num)
    have htot := (hasDerivAt_const (0 : ℝ) (1 / (2 * Real.pi))).fun_add
      ((h1.fun_add h2).const_mul 1)
    have hfn : P.ϑ 0 = fun x : ℝ ↦
        1 / (2 * Real.pi) + (1 : ℝ) * ((1 / 4 : ℝ) * Real.sin x + (1 / 4) * Real.cos (3 * x)) :=
      funext fun x ↦ by simp [P, CirclePartition.trigTwo_vartheta]
    rw [show P.t 0 = 0 by simp [P, CirclePartition.trigTwo_t], hfn]
    simpa using htot.deriv
  have hV0 : V (P.t 0) = 1 := by simp [V]
  have hdiff : pairAlpha P 0 (circleLieDeriv V (homotopy P (circleLieDeriv V (0, P.beta 0)))) -
      noThetaDerivRHS = (1 / 4 : ℂ) := by
    rw [pairAlpha_lieDeriv_homotopy_lieDeriv_beta P V 0 0]
    simp only [noThetaDerivRHS, Fin.sum_univ_two, hderiv, hV0, one_pow, one_mul]
    simp [P, CirclePartition.betaVal_eq, CirclePartition.trigTwo_t,
      CirclePartition.trigTwo_vartheta]
  refine ⟨hdiff, fun heq ↦ ?_⟩
  rw [sub_eq_zero.mpr heq] at hdiff; norm_num at hdiff

/-! ### 4. `DifferentialGraded.IsLInfinityModule` homotopy-transfer hierarchy and truncation -/

/-- Internal `ℤ`-grading on `CircleForms`, placing `0`-forms in degree `0` and `1`-forms in
degree `1`. -/
def circleFormsGrading (q : ℤ) : Submodule ℂ CircleForms :=
  if q = 0 then Submodule.prod ⊤ ⊥
  else if q = 1 then Submodule.prod ⊥ ⊤
  else ⊥

/-- Internal `ℤ`-grading on `Cochains n`, placing `0`-cochains in degree `0` and `1`-cochains in
degree `1`. -/
def cochainsGrading (n : ℕ) (q : ℤ) : Submodule ℂ (Cochains n) :=
  if q = 0 then Submodule.prod ⊤ ⊥
  else if q = 1 then Submodule.prod ⊥ ⊤
  else ⊥

/-- Additive decomposition homomorphism for `cochainsGrading n`. -/
def cochainsDecomposeAddHom (n : ℕ) :
    Cochains n →+ ⨁ q : ℤ, cochainsGrading n q where
  toFun c :=
    DirectSum.of (fun q ↦ cochainsGrading n q) 0
        ⟨(c.1, 0), by simp [cochainsGrading]⟩ +
      DirectSum.of (fun q ↦ cochainsGrading n q) 1
        ⟨(0, c.2), by simp [cochainsGrading]⟩
  map_zero' := by
    have h0 : (⟨((0 : Fin n → ℂ), (0 : Fin n → ℂ)), by simp [cochainsGrading]⟩ :
        cochainsGrading n 0) = 0 := rfl
    have h1 : (⟨((0 : Fin n → ℂ), (0 : Fin n → ℂ)), by simp [cochainsGrading]⟩ :
        cochainsGrading n 1) = 0 := rfl
    simp only [Prod.fst_zero, Prod.snd_zero]
    rw [h0, h1, map_zero, map_zero, add_zero]
  map_add' c₁ c₂ := by
    have h0 : (⟨(c₁.1 + c₂.1, (0 : Fin n → ℂ)), by simp [cochainsGrading]⟩ :
        cochainsGrading n 0) =
        ⟨(c₁.1, 0), by simp [cochainsGrading]⟩ + ⟨(c₂.1, 0), by simp [cochainsGrading]⟩ := by
      ext <;> simp
    have h1 : (⟨((0 : Fin n → ℂ), c₁.2 + c₂.2), by simp [cochainsGrading]⟩ :
        cochainsGrading n 1) =
        ⟨(0, c₁.2), by simp [cochainsGrading]⟩ + ⟨(0, c₂.2), by simp [cochainsGrading]⟩ := by
      ext <;> simp
    simp only [Prod.fst_add, Prod.snd_add]
    rw [h0, h1, map_add, map_add]
    abel

/-- Canonical direct-sum decomposition of `Cochains n` into degrees `0` and `1`. -/
instance instDecompositionCochainsGrading (n : ℕ) :
    DirectSum.Decomposition (cochainsGrading n) :=
  DirectSum.Decomposition.ofAddHom (cochainsGrading n) (cochainsDecomposeAddHom n)
    (AddMonoidHom.ext fun c ↦ by
      simp [cochainsDecomposeAddHom, DirectSum.coeAddMonoidHom_of])
    (DirectSum.addHom_ext fun q x ↦ by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, DirectSum.coeAddMonoidHom_of,
        cochainsDecomposeAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      by_cases h0 : q = 0
      · subst h0
        have hx := x.2
        simp only [cochainsGrading, ↓reduceIte, Submodule.mem_prod, Submodule.mem_top,
          Submodule.mem_bot, true_and] at hx
        have hx0 : (⟨(x.1.1, 0), by simp [cochainsGrading]⟩ : cochainsGrading n 0) = x :=
          Subtype.ext (Prod.ext rfl hx.symm)
        have hx1 : (⟨(0, x.1.2), by simp [cochainsGrading]⟩ : cochainsGrading n 1) = 0 :=
          Subtype.ext (Prod.ext rfl hx)
        rw [hx0, hx1, map_zero, add_zero]
      · by_cases h1 : q = 1
        · subst h1
          have hx := x.2
          simp only [cochainsGrading, one_ne_zero, ↓reduceIte, Submodule.mem_prod,
            Submodule.mem_bot, Submodule.mem_top, and_true] at hx
          have hx0 : (⟨(x.1.1, 0), by simp [cochainsGrading]⟩ : cochainsGrading n 0) = 0 :=
            Subtype.ext (Prod.ext hx rfl)
          have hx1 : (⟨(0, x.1.2), by simp [cochainsGrading]⟩ : cochainsGrading n 1) = x :=
            Subtype.ext (Prod.ext hx.symm rfl)
          rw [hx0, hx1, map_zero, zero_add]
        · have hx := x.2
          simp only [cochainsGrading, h0, h1, ↓reduceIte, Submodule.mem_bot] at hx
          have hx' : x = 0 := Subtype.ext hx
          subst hx'
          rw [ZeroMemClass.coe_zero, map_zero]
          exact (cochainsDecomposeAddHom n).map_zero)

private lemma cochainD_mem_cochainsGrading (n : ℕ) [NeZero n] ⦃q : ℤ⦄ ⦃y : Cochains n⦄
    (hy : y ∈ cochainsGrading n q) : cochainD n y ∈ cochainsGrading n (q + 1) := by
  by_cases h0 : q = 0
  · subst h0
    simp only [zero_add, cochainsGrading, one_ne_zero, ↓reduceIte, Submodule.mem_prod,
      Submodule.mem_bot, Submodule.mem_top, and_true, cochainD_apply]
  · have hbot : cochainD n y = 0 := by
      by_cases h1 : q = 1
      · subst h1
        simp only [cochainsGrading, one_ne_zero, ↓reduceIte, Submodule.mem_prod,
          Submodule.mem_bot, Submodule.mem_top, and_true] at hy
        exact Prod.ext rfl (funext fun i ↦ by simp [hy])
      · simp only [cochainsGrading, h0, h1, ↓reduceIte, Submodule.mem_bot] at hy
        subst hy; exact Prod.ext rfl (funext fun _ ↦ by simp)
    rw [hbot]; exact zero_mem _

private lemma inclZ_mem_circleFormsGrading {n : ℕ} [NeZero n] (P : CirclePartition n) ⦃q : ℤ⦄
    ⦃y : Cochains n⦄ (hy : y ∈ cochainsGrading n q) :
    (circleContraction P).toLinearContraction.incl y ∈ circleFormsGrading q := by
  by_cases h0 : q = 0
  · subst h0
    simp only [cochainsGrading, ↓reduceIte, Submodule.mem_prod, Submodule.mem_top,
      Submodule.mem_bot, true_and] at hy
    simp only [circleFormsGrading, ↓reduceIte, Submodule.mem_prod, Submodule.mem_top,
      Submodule.mem_bot, true_and]
    change (inclZ P y).2 = 0
    simp [inclZ_apply, hy]
  · by_cases h1 : q = 1
    · subst h1
      simp only [cochainsGrading, one_ne_zero, ↓reduceIte, Submodule.mem_prod,
        Submodule.mem_bot, Submodule.mem_top, and_true] at hy
      simp only [circleFormsGrading, one_ne_zero, ↓reduceIte, Submodule.mem_prod,
        Submodule.mem_bot, Submodule.mem_top, and_true]
      change (inclZ P y).1 = 0
      simp [inclZ_apply, hy]
    · simp only [cochainsGrading, h0, h1, ↓reduceIte, Submodule.mem_bot] at hy
      subst hy
      rw [_root_.map_zero]
      exact zero_mem _

private lemma projZ_mem_cochainsGrading {n : ℕ} [NeZero n] (P : CirclePartition n) ⦃q : ℤ⦄
    ⦃a : CircleForms⦄ (ha : a ∈ circleFormsGrading q) :
    (circleContraction P).toLinearContraction.proj a ∈ cochainsGrading n q := by
  by_cases h0 : q = 0
  · subst h0
    simp only [circleFormsGrading, ↓reduceIte, Submodule.mem_prod, Submodule.mem_top,
      Submodule.mem_bot, true_and] at ha
    simp only [cochainsGrading, ↓reduceIte, Submodule.mem_prod, Submodule.mem_top,
      Submodule.mem_bot, true_and]
    funext i
    change pairBeta P i a = 0
    simp [pairBeta_apply, ha]
  · by_cases h1 : q = 1
    · subst h1
      simp only [circleFormsGrading, one_ne_zero, ↓reduceIte, Submodule.mem_prod,
        Submodule.mem_bot, Submodule.mem_top, and_true] at ha
      simp only [cochainsGrading, one_ne_zero, ↓reduceIte, Submodule.mem_prod,
        Submodule.mem_bot, Submodule.mem_top, and_true]
      funext i
      change pairAlpha P i a = 0
      simp [pairAlpha_apply, ha]
    · simp only [circleFormsGrading, h0, h1, ↓reduceIte, Submodule.mem_bot] at ha
      subst ha
      rw [_root_.map_zero]
      exact zero_mem _

private lemma homotopy_mem_circleFormsGrading {n : ℕ} [NeZero n] (P : CirclePartition n) ⦃q : ℤ⦄
    ⦃a : CircleForms⦄ (ha : a ∈ circleFormsGrading q) :
    (circleContraction P).toLinearContraction.homotopy a ∈ circleFormsGrading (q - 1) := by
  by_cases h0 : q = 0
  · subst h0
    simp only [circleFormsGrading, ↓reduceIte, Submodule.mem_prod, Submodule.mem_top,
      Submodule.mem_bot, true_and] at ha
    have hc0 : (circleContraction P).toLinearContraction.homotopy a = 0 := by
      change homotopy P a = 0
      rw [show a = (a.1, 0) from Prod.ext rfl ha, homotopy_fst_zero]
    rw [hc0]; exact zero_mem _
  · by_cases h1 : q = 1
    · subst h1
      simp only [sub_self, circleFormsGrading, ↓reduceIte, Submodule.mem_prod,
        Submodule.mem_top, Submodule.mem_bot, true_and]
      rfl
    · simp only [circleFormsGrading, h0, h1, ↓reduceIte, Submodule.mem_bot] at ha
      subst ha; simp [zero_mem]

private lemma circleLieDerivHom_mem_circleFormsGrading (V : CircleVectorField) ⦃q : ℤ⦄
    ⦃a : CircleForms⦄ (ha : a ∈ circleFormsGrading q) :
    circleLieDerivHom V a ∈ circleFormsGrading q := by
  by_cases h0 : q = 0
  · subst h0
    simp only [circleFormsGrading, ↓reduceIte, Submodule.mem_prod, Submodule.mem_top,
      Submodule.mem_bot, true_and] at ha ⊢
    change (circleLieDeriv V a).2 = 0
    simp [circleLieDeriv_apply, ha]
  · by_cases h1 : q = 1
    · subst h1
      simp only [circleFormsGrading, one_ne_zero, ↓reduceIte, Submodule.mem_prod,
        Submodule.mem_bot, Submodule.mem_top, and_true] at ha ⊢
      change (circleLieDeriv V a).1 = 0
      simp [circleLieDeriv_apply, ha]
    · simp only [circleFormsGrading, h0, h1, ↓reduceIte, Submodule.mem_bot] at ha
      subst ha
      rw [_root_.map_zero]
      exact zero_mem _

private lemma circleD_comp_circleLieDerivHom (V : CircleVectorField) :
    circleD ∘ₗ circleLieDerivHom V = circleLieDerivHom V ∘ₗ circleD :=
  circleD_comp_circleLieDeriv V

/-- Full family of homotopy-transferred $L_\infty$-module brackets on circle cochains `Cochains n`
over `CircleVectorField`. -/
def transferredBrackets {n : ℕ} [NeZero n] (P : CirclePartition n) (p : ℕ) :
    AlternatingMap ℂ CircleVectorField (Module.End ℂ (Cochains n)) (Fin (p + 1)) :=
  DifferentialGraded.homotopyTransferBracket (circleContraction P).toLinearContraction
    circleLieDerivHom p

/-- Identification `transferredBrackets P 0 ![V] = transferredBracket1 P V`. -/
@[simp] theorem transferredBrackets_zero_eq {n : ℕ} [NeZero n] (P : CirclePartition n)
    (V : CircleVectorField) :
    transferredBrackets P 0 ![V] = transferredBracket1 P V := by
  rw [transferredBrackets, DifferentialGraded.homotopyTransferBracket_zero_apply]
  rfl

/-- Identification `transferredBrackets P 1 ![V, W] = transferredBracket2 P V W`. -/
@[simp] theorem transferredBrackets_one_eq {n : ℕ} [NeZero n] (P : CirclePartition n)
    (V W : CircleVectorField) :
    transferredBrackets P 1 ![V, W] = transferredBracket2 P V W := by
  rw [transferredBrackets, DifferentialGraded.homotopyTransferBracket_apply]
  have hfin : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap (0 : Fin 2) 1} := by
    decide
  rw [hfin, Finset.sum_insert (by decide), Finset.sum_singleton, Equiv.Perm.sign_one,
    Equiv.Perm.sign_swap (by decide), one_smul, Units.neg_smul, one_smul, ← sub_eq_add_neg]
  simp only [transferredBracket2, LinearMap.sub_comp, LinearMap.comp_sub]
  rfl

/-- The transferred brackets `transferredBrackets P` endow `(Cochains n, cochainD n)` with a
genuine `DifferentialGraded.IsLInfinityModule` structure over `CircleVectorField`. -/
theorem isLInfinityModule_transferredBrackets {n : ℕ} [NeZero n] (P : CirclePartition n) :
    DifferentialGraded.IsLInfinityModule (cochainsGrading n) (cochainD n)
      (transferredBrackets P) :=
  DifferentialGraded.isLInfinityModule_homotopyTransfer (circleContraction P).toLinearContraction
    (LinearMap.ext fun a ↦ Prod.ext (by simp) (by simp))
    circleFormsGrading (cochainsGrading n) (cochainD_mem_cochainsGrading n)
    (inclZ_mem_circleFormsGrading P) (projZ_mem_cochainsGrading P)
    (homotopy_mem_circleFormsGrading P) circleLieDerivHom
    circleLieDerivHom_mem_circleFormsGrading circleD_comp_circleLieDerivHom

/-- Higher-bracket vanishing on `S¹`: all transferred brackets with `p + 1 ≥ 3` vector-field
arguments (`2 ≤ p`) vanish identically on `Cochains n`. -/
theorem transferredBrackets_eq_zero_of_two_le {n : ℕ} [NeZero n] (P : CirclePartition n) {p : ℕ}
    (hp : 2 ≤ p) : transferredBrackets P p = 0 := by
  refine DifferentialGraded.homotopyTransferBracket_eq_zero_of_bounded
    (circleContraction P).toLinearContraction
    (LinearMap.ext fun a ↦ Prod.ext (by simp) (by simp))
    circleFormsGrading (cochainsGrading n) (cochainD_mem_cochainsGrading n)
    (inclZ_mem_circleFormsGrading P) (projZ_mem_cochainsGrading P)
    (homotopy_mem_circleFormsGrading P) circleLieDerivHom
    circleLieDerivHom_mem_circleFormsGrading circleD_comp_circleLieDerivHom
    (a := 0) (b := 1) (fun q _ ↦ ?_) (by omega)
  have h0 : q ≠ 0 := by omega
  have h1 : q ≠ 1 := by omega
  simp [cochainsGrading, h0, h1]

end Papers.arxiv_2406_17922.Circle

end
