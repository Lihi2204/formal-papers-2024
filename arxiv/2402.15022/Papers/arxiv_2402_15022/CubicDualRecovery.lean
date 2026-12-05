module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Ion Necoara, "Moving
   higher-order Taylor approximations method for smooth constrained minimization problems",
   arXiv:2402.15022, https://arxiv.org/abs/2402.15022. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Papers.arxiv_2402_15022.CubicSubproblem
public import Papers.arxiv_2402_15022.ModelCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Primal Recovery, Strong Duality, and Second-Order MTA Subproblem Bridge

Completes the formalization of Section 6 (`\label{sec:4}`, lines 1135–1257) of Yassine Nabou and
Ion Necoara, *Moving higher-order Taylor approximations method for smooth constrained minimization
problems* (`arXiv:2402.15022`, `ex_article_rev2.tex`):

- Weak and strong minimax duality (`iInf`/`sSup` in `EReal` and over the primal feasible set) and
  full primal recovery (Theorem 6.1 and Corollary 6.3) from any dual maximizer
  `(u^*, w^*) ∈ cubicDualDomain A` (covering both interior `w^* > 0` and boundary `w^* = 0`, and
  deriving primal feasibility and complementary slackness directly from multiplier directional
  stationarity without assuming them a priori).
- Exact identification of the second-order (`p = 2, q = 2` and `p = 2, q = 1`, `h = 0`) moving
  Taylor objective and constraint models `mtaObjModel` and `mtaConModel` on
  `EuclideanSpace ℝ (Fin n)` with `cubicModelTerm` using canonical `Optimization.hessianMatrix`,
  yielding global minimization of `mtaObjModel` over `mtaSubproblemFeasibleSet` and `IsMTADescent`
  via convex dual maximization.

## Main declarations

- `Papers.arxiv_2402_15022.cubic_dual_max_radius_eq`
- `Papers.arxiv_2402_15022.hasDerivAt_cubicDualObj_u`
- `Papers.arxiv_2402_15022.cubic_strong_duality`,
  `Papers.arxiv_2402_15022.cubic_minimax_weak_duality`,
  `Papers.arxiv_2402_15022.cubic_minimax_strong_duality`,
  `Papers.arxiv_2402_15022.counterexample_cubic_unattained_dual_max`
- `Papers.arxiv_2402_15022.isHermitian_hessianMatrix`,
  `Papers.arxiv_2402_15022.euclidQuadForm_hessianMatrix`
- `Papers.arxiv_2402_15022.cubicModelTerm_eq_mtaConModel`,
  `Papers.arxiv_2402_15022.cubicModelTerm_eq_mtaObjModel`,
  `Papers.arxiv_2402_15022.mta_cubic_subproblem_global_min_of_dual_max`,
  `Papers.arxiv_2402_15022.cubicModelTerm_eq_mtaConModel_one`,
  `Papers.arxiv_2402_15022.cubicModelTerm_eq_mtaObjModel_two_one`,
  `Papers.arxiv_2402_15022.mta_two_one_subproblem_global_min_of_dual_max`

## Source correspondence

Compiled TeX `ex_article_rev2.tex` (`arXiv:2402.15022`):
- Theorem 6.1 (lines 1192–1239): `cubic_dual_max_radius_eq`,
  `hasDerivAt_cubicDualObj_u`, `cubic_strong_duality`, `cubic_minimax_weak_duality`,
  `cubic_minimax_strong_duality`.
- Corollary 6.3, part 2 (lines 1252–1255): `cubic_strong_duality`.
- Section 6 connection to `(8)` for `p = q = 2` and `p = 2, q = 1` with `h = 0`
  (`\label{eq:c-sbp}`, lines 1136–1141 & 1256): `Optimization.hessianMatrix`,
  `isHermitian_hessianMatrix`, `euclidQuadForm_hessianMatrix`, `cubicModelTerm_eq_mtaConModel`,
  `cubicModelTerm_eq_mtaObjModel`, `mta_cubic_subproblem_global_min_of_dual_max`,
  `cubicModelTerm_eq_mtaConModel_one`, `cubicModelTerm_eq_mtaObjModel_two_one`,
  `mta_two_one_subproblem_global_min_of_dual_max`.

## Formalization Notes

See `README.md#formalization-notes`: `counterexample_cubic_unattained_dual_max` shows that
`sSup (β '' D)` can be finite yet unattained on `D` (since `H(u, w) ≻ 0` leaves `D` open at the
semidefinite boundary, explaining Corollary 6.3's explicit dual attainment hypothesis), and
`counterexample_cubic_dual_pos_M0_needed` in `CubicSubproblem.lean` shows why `0 < M 0`
(`∀ i, 0 ≤ M i`) is required.
-/

public section

open Set Finset Matrix Filter
open scoped BigOperators RealInnerProductSpace Topology Gradient

namespace Papers.arxiv_2402_15022

/-! ### 1. Multiplier Derivatives and Full Strong Duality -/

section DualDerivativesAndStrongDuality
variable {n m : ℕ}

private lemma isHermitian_smul_real {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) (c : ℝ) :
    (c • H).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hH.eq]

private lemma posDef_one_real : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one, fun v hv ↦ ?_⟩
  rw [Matrix.one_mulVec]; simp only [star_trivial, dotProduct]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma posDef_smul_real {H : Matrix (Fin n) (Fin n) ℝ} (hpos : H.PosDef) {c : ℝ}
    (hc : 0 < c) : (c • H).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hpos ⊢
  refine ⟨isHermitian_smul_real hpos.1 c, fun v hv ↦ ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; exact mul_pos hc (hpos.2 hv)

private lemma posDef_add_real {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (A + B).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hA hB ⊢
  refine ⟨hA.1.add hB.1, fun v hv ↦ ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]; exact add_pos (hA.2 hv) (hB.2 hv)

/-- At any maximizer `(uStar, wStar) ∈ cubicDualDomain A` of `cubicDualObj` (covering both
`wStar > 0` and the boundary `wStar = 0`) with `0 < cubicSubproblemM M uStar`, the primal step
`xStar = cubicPrimalPoint grad A x_k uStar wStar` satisfies
`‖xStar - x_k‖ = wStar / cubicSubproblemM M uStar` and has zero pointwise duality gap
`cubicPrimalLagrangian f grad A M x_k xStar uStar = cubicDualObj f grad A M uStar wStar`. -/
theorem cubic_dual_max_radius_eq {f : Fin (m + 1) → ℝ}
    {grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n)} {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {M : Fin (m + 1) → ℝ} {x_k : EuclideanSpace ℝ (Fin n)} {uStar : Fin (m + 1) → ℝ} {wStar : ℝ}
    (hD : (uStar, wStar) ∈ cubicDualDomain A) (hMu : 0 < cubicSubproblemM M uStar)
    (hmax : ∀ p ∈ cubicDualDomain A,
      cubicDualObj f grad A M p.1 p.2 ≤ cubicDualObj f grad A M uStar wStar) :
    let xStar := cubicPrimalPoint grad A x_k uStar wStar
    ‖xStar - x_k‖ = wStar / cubicSubproblemM M uStar ∧
    cubicPrimalLagrangian f grad A M x_k xStar uStar =
      cubicDualObj f grad A M uStar wStar := by
  intro xStar
  have hD_mem := mem_cubicDualDomain_iff.mp hD; dsimp only at hD_mem
  have hr_eq : ‖xStar - x_k‖ = wStar / cubicSubproblemM M uStar := by
    rcases eq_or_lt_of_le hD_mem.2.1 with hw0 | hw_pos
    · have hwStar0 : wStar = 0 := hw0.symm; subst hwStar0
      have hmem_pos : ∀ t : ℝ, 0 < t → (uStar, t) ∈ cubicDualDomain A := fun t ht ↦ by
        rw [mem_cubicDualDomain_iff]
        refine ⟨hD_mem.1, ht.le, hD_mem.2.2.1, ?_⟩
        change (cubicSubproblemH A uStar t).PosDef
        rw [show cubicSubproblemH A uStar t =
            cubicSubproblemH A uStar 0 + (t / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) by
          simp [cubicSubproblemH_eq]]
        exact posDef_add_real hD_mem.2.2.2 (posDef_smul_real posDef_one_real (half_pos ht))
      have hd := hasDerivAt_cubicDualObj_w (f := f) (grad := grad) x_k hD hMu
      have hslope_le : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          t⁻¹ • (cubicDualObj f grad A M uStar (0 + t) -
            cubicDualObj f grad A M uStar 0) ≤ 0 := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [zero_add, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le)
          (sub_nonpos.mpr (hmax (uStar, t) (hmem_pos t ht)))
      have hd_le := le_of_tendsto hd.tendsto_slope_zero_right hslope_le
      change (1 / 4 : ℝ) * (‖xStar - x_k‖ + 0 / cubicSubproblemM M uStar) *
        (‖xStar - x_k‖ - 0 / cubicSubproblemM M uStar) ≤ 0 at hd_le
      rw [zero_div, add_zero, sub_zero] at hd_le
      rw [zero_div]; nlinarith [norm_nonneg (xStar - x_k)]
    · let B : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
      obtain ⟨δ, _, hδ_pos, _, hpert⟩ := exists_posDef_and_inv_bound_add_smul hD_mem.2.2.2
        (isHermitian_smul_real Matrix.isHermitian_one (1 / 2))
      have hopen_w : ∀ᶠ t : ℝ in 𝓝 wStar, (uStar, t) ∈ cubicDualDomain A := by
        filter_upwards [Metric.ball_mem_nhds wStar (lt_min hδ_pos hw_pos)] with t ht
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have ht_δ : |t - wStar| < δ := ht.trans_le (min_le_left _ _)
        have ht_pos : 0 < t := by linarith [(abs_lt.mp (ht.trans_le (min_le_right _ _))).1]
        rw [mem_cubicDualDomain_iff]
        refine ⟨hD_mem.1, ht_pos.le, hD_mem.2.2.1, ?_⟩
        change (cubicSubproblemH A uStar t).PosDef
        rw [show cubicSubproblemH A uStar t = cubicSubproblemH A uStar wStar + (t - wStar) • B by
          ext r s
          simp only [cubicSubproblemH_eq, B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring]
        exact (hpert (t - wStar) ht_δ).1
      have hlocmax : IsLocalMax (fun t : ℝ ↦ cubicDualObj f grad A M uStar t) wStar := by
        rw [IsLocalMax, IsMaxFilter]
        filter_upwards [hopen_w] with t ht; exact hmax (uStar, t) ht
      have hd := hasDerivAt_cubicDualObj_w (f := f) (grad := grad) x_k hD hMu
      have hd0 : (1 / 4 : ℝ) * (‖xStar - x_k‖ + wStar / cubicSubproblemM M uStar) *
          (‖xStar - x_k‖ - wStar / cubicSubproblemM M uStar) = 0 := by
        have h1 := hlocmax.deriv_eq_zero; rw [hd.deriv] at h1; exact h1
      have hsum_pos : 0 < ‖xStar - x_k‖ + wStar / cubicSubproblemM M uStar :=
        add_pos_of_nonneg_of_pos (norm_nonneg _) (div_pos hw_pos hMu)
      have hmul : (‖xStar - x_k‖ + wStar / cubicSubproblemM M uStar) *
          (‖xStar - x_k‖ - wStar / cubicSubproblemM M uStar) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h1 | h2 <;> linarith
  refine ⟨hr_eq, ?_⟩
  have hgap := (cubic_duality_gap_identity (f := f) (grad := grad) (A := A) (M := M)
    (x_k := x_k) hD hMu).2
  change cubicPrimalLagrangian f grad A M x_k xStar uStar -
      cubicDualObj f grad A M uStar wStar = _ at hgap
  rw [hr_eq, sub_self, zero_pow two_ne_zero, mul_zero] at hgap; linarith

private lemma sum_update_add_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Fin (m + 1) → ℝ) (idx : Fin (m + 1)) (t : ℝ) (φ : Fin (m + 1) → V) :
    (∑ i : Fin (m + 1), Function.update u idx (u idx + t) i • φ i) =
      (∑ i : Fin (m + 1), u i • φ i) + t • φ idx := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
  simp only [Function.update_self, add_smul]
  rw [Finset.sum_congr rfl fun i hi ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]]
  abel

/-- Directional derivative of `cubicDualObj` with respect to the constraint multiplier `u j.succ`
at `(u, w) ∈ cubicDualDomain A` with `0 < cubicSubproblemM M u`: letting
`d = cubicPrimalPoint grad A x_k u w - x_k`, the derivative at `t = 0` equals
`f j.succ + ⟪grad j.succ, d⟫ + (1 / 2) * dᵀ (A j.succ) d + (M j.succ / 6) * (w / M̃(u)) ^ 3`. -/
theorem hasDerivAt_cubicDualObj_u {f : Fin (m + 1) → ℝ}
    {grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n)} {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {M : Fin (m + 1) → ℝ} (x_k : EuclideanSpace ℝ (Fin n)) (hA : ∀ i, (A i).IsHermitian)
    {u : Fin (m + 1) → ℝ} {w : ℝ} (hD : (u, w) ∈ cubicDualDomain A)
    (hMu : 0 < cubicSubproblemM M u) (j : Fin m) :
    let d := cubicPrimalPoint grad A x_k u w - x_k
    HasDerivAt
      (fun t : ℝ ↦ cubicDualObj f grad A M (Function.update u j.succ (u j.succ + t)) w)
      (f j.succ + ⟪grad j.succ, d⟫ + (1 / 2 : ℝ) * euclidQuadForm (A j.succ) d +
        (M j.succ / 6) * (w / cubicSubproblemM M u) ^ 3) 0 := by
  intro d
  have hD_mem := mem_cubicDualDomain_iff.mp hD; dsimp only at hD_mem
  let u_t : ℝ → Fin (m + 1) → ℝ := fun t ↦ Function.update u j.succ (u j.succ + t)
  have hL_eq : ∀ t : ℝ, cubicSubproblemL f (u_t t) = cubicSubproblemL f u + t * f j.succ :=
    fun t ↦ by simpa [cubicSubproblemL_def, u_t, smul_eq_mul] using sum_update_add_smul u j.succ t f
  have hG_eq : ∀ t : ℝ, cubicSubproblemG grad (u_t t) =
      cubicSubproblemG grad u + t • grad j.succ := fun t ↦ by
    rw [cubicSubproblemG_def, cubicSubproblemG_def]; exact sum_update_add_smul u j.succ t grad
  have hH_eq : ∀ t : ℝ, cubicSubproblemH A (u_t t) w =
      cubicSubproblemH A u w + t • A j.succ := fun t ↦ by
    rw [cubicSubproblemH_eq, cubicSubproblemH_eq, sum_update_add_smul u j.succ t A]; abel
  have hM_eq : ∀ t : ℝ, cubicSubproblemM M (u_t t) = cubicSubproblemM M u + t * M j.succ :=
    fun t ↦ by simpa [cubicSubproblemM_def, u_t, smul_eq_mul] using sum_update_add_smul u j.succ t M
  have hL_d : HasDerivAt (fun t : ℝ ↦ cubicSubproblemL f (u_t t)) (f j.succ) 0 := by
    simp_rw [hL_eq]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (f j.succ)).const_add (cubicSubproblemL f u)
  have hq_d : HasDerivAt
      (fun t : ℝ ↦ -(1 / 2 : ℝ) * euclidQuadForm
        (cubicSubproblemH A (u_t t) w)⁻¹ (cubicSubproblemG grad (u_t t)))
      (⟪grad j.succ, d⟫ + (1 / 2 : ℝ) * euclidQuadForm (A j.succ) d) 0 := by
    have hq0 := hasDerivAt_neg_half_euclidQuadForm_inv hD_mem.2.2.2 (hA j.succ)
      (cubicSubproblemG grad u) (grad j.succ)
    have hd_eq : -WithLp.toLp 2 ((cubicSubproblemH A u w)⁻¹.mulVec
        (cubicSubproblemG grad u).ofLp) = d := by
      simp only [d, cubicPrimalPoint_def, sub_sub_cancel_left]
    convert hq0 using 1
    · ext t; rw [hH_eq t, hG_eq t]
    · rw [hd_eq]
  have hcub_d : HasDerivAt
      (fun t : ℝ ↦ -(w ^ 3 / (12 * (cubicSubproblemM M (u_t t)) ^ 2)))
      ((M j.succ / 6) * (w / cubicSubproblemM M u) ^ 3) 0 := by
    simp_rw [hM_eq]
    set M₀ := cubicSubproblemM M u
    have hM₀_ne : M₀ ≠ 0 := hMu.ne'
    have hlin_d : HasDerivAt (fun t : ℝ ↦ M₀ + t * M j.succ) (M j.succ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (M j.succ)).const_add M₀
    have hdenom_d : HasDerivAt (fun t : ℝ ↦ 12 * (M₀ + t * M j.succ) ^ 2)
        (12 * ((2 : ℕ) * (M₀ + (0 : ℝ) * M j.succ) ^ (2 - 1) * M j.succ)) 0 :=
      (hlin_d.pow 2).const_mul 12
    have hdenom_ne : 12 * (M₀ + (0 : ℝ) * M j.succ) ^ 2 ≠ 0 := by
      simp only [zero_mul, add_zero]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hM₀_ne)
    convert ((hdenom_d.inv hdenom_ne).const_mul (w ^ 3)).neg using 1
    · ext t; simp [div_eq_mul_inv]
    · simp only [zero_mul, add_zero, Nat.cast_ofNat]; field_simp [hM₀_ne]; ring
  convert (hL_d.fun_add hq_d).fun_add hcub_d using 1
  · ext t; simp only [cubicDualObj_def]; ring
  · ring

/-- Strong duality, primal feasibility, complementary slackness, and global primal optimality for
the cubic-regularized constrained subproblem at any dual maximizer
`(uStar, wStar) ∈ cubicDualDomain A` when `0 < M 0`, `∀ i, 0 ≤ M i`, and `∀ i, (A i).IsHermitian`.
-/
theorem cubic_strong_duality {f : Fin (m + 1) → ℝ}
    {grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n)} {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {M : Fin (m + 1) → ℝ} {x_k : EuclideanSpace ℝ (Fin n)}
    (hM0 : 0 < M 0) (hM : ∀ i, 0 ≤ M i) (hA : ∀ i, (A i).IsHermitian)
    {uStar : Fin (m + 1) → ℝ} {wStar : ℝ} (hD : (uStar, wStar) ∈ cubicDualDomain A)
    (hmax : ∀ p ∈ cubicDualDomain A,
      cubicDualObj f grad A M p.1 p.2 ≤ cubicDualObj f grad A M uStar wStar) :
    let xStar := cubicPrimalPoint grad A x_k uStar wStar
    ‖xStar - x_k‖ = wStar / cubicSubproblemM M uStar ∧
    xStar ∈ cubicSubproblemFeasibleSet f grad A M x_k ∧
    (∀ j : Fin m,
      uStar j.succ * cubicModelTerm (f j.succ) (grad j.succ) (A j.succ) (M j.succ) x_k xStar =
        0) ∧
    cubicModelTerm (f 0) (grad 0) (A 0) (M 0) x_k xStar =
      cubicDualObj f grad A M uStar wStar ∧
    ∀ x ∈ cubicSubproblemFeasibleSet f grad A M x_k,
      cubicModelTerm (f 0) (grad 0) (A 0) (M 0) x_k xStar ≤
        cubicModelTerm (f 0) (grad 0) (A 0) (M 0) x_k x := by
  intro xStar
  have hMu := cubicSubproblemM_pos_of_mem_cubicDualDomain hM0 hM hD
  have hD_mem := mem_cubicDualDomain_iff.mp hD; dsimp only at hD_mem
  obtain ⟨hr_eq, hgap0⟩ := cubic_dual_max_radius_eq (x_k := x_k) hD hMu hmax
  have hfeas_comp : ∀ j : Fin m,
      cubicModelTerm (f j.succ) (grad j.succ) (A j.succ) (M j.succ) x_k xStar ≤ 0 ∧
      uStar j.succ * cubicModelTerm (f j.succ) (grad j.succ) (A j.succ) (M j.succ) x_k xStar =
        0 := by
    intro j
    let u_t : ℝ → Fin (m + 1) → ℝ := fun t ↦ Function.update uStar j.succ (uStar j.succ + t)
    have hd_val : f j.succ + ⟪grad j.succ, xStar - x_k⟫ +
          (1 / 2 : ℝ) * euclidQuadForm (A j.succ) (xStar - x_k) +
          (M j.succ / 6) * (wStar / cubicSubproblemM M uStar) ^ 3 =
        cubicModelTerm (f j.succ) (grad j.succ) (A j.succ) (M j.succ) x_k xStar := by
      rw [← hr_eq, cubicModelTerm_def]
    have hdu : HasDerivAt (fun t : ℝ ↦ cubicDualObj f grad A M (u_t t) wStar)
        (cubicModelTerm (f j.succ) (grad j.succ) (A j.succ) (M j.succ) x_k xStar) 0 := by
      rw [← hd_val]
      exact hasDerivAt_cubicDualObj_u (f := f) (grad := grad) (M := M) x_k hA hD hMu j
    obtain ⟨δ, _, hδ_pos, _, hpert⟩ :=
      exists_posDef_and_inv_bound_add_smul hD_mem.2.2.2 (hA j.succ)
    have hH_ut : ∀ t : ℝ, cubicSubproblemH A (u_t t) wStar =
        cubicSubproblemH A uStar wStar + t • A j.succ := fun t ↦ by
      rw [cubicSubproblemH_eq, cubicSubproblemH_eq, sum_update_add_smul uStar j.succ t A]; abel
    have hmem_right : ∀ t : ℝ, 0 < t → t < δ → (u_t t, wStar) ∈ cubicDualDomain A :=
      fun t ht0 htδ ↦ by
        rw [mem_cubicDualDomain_iff]
        refine ⟨fun i ↦ ?_, hD_mem.2.1, ?_, ?_⟩
        · by_cases hij : i = j.succ
          · subst hij; simp only [u_t, Function.update_self]; linarith [hD_mem.1 j.succ]
          · simp only [u_t, Function.update_of_ne hij]; exact hD_mem.1 i
        · simp only [u_t, Function.update_of_ne (Fin.succ_ne_zero j).symm]; exact hD_mem.2.2.1
        · change (cubicSubproblemH A (u_t t) wStar).PosDef
          rw [hH_ut t]; exact (hpert t (by rwa [abs_of_pos ht0])).1
    have hle_zero :
        cubicModelTerm (f j.succ) (grad j.succ) (A j.succ) (M j.succ) x_k xStar ≤ 0 := by
      have hslope : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          t⁻¹ • (cubicDualObj f grad A M (u_t (0 + t)) wStar -
            cubicDualObj f grad A M (u_t 0) wStar) ≤ 0 := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)] with t (ht0 : 0 < t) (htδ : t < δ)
        have hu0 : u_t 0 = uStar := by simp [u_t]
        rw [zero_add, hu0, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht0.le)
          (sub_nonpos.mpr (hmax (u_t t, wStar) (hmem_right t ht0 htδ)))
      exact le_of_tendsto hdu.tendsto_slope_zero_right hslope
    refine ⟨hle_zero, ?_⟩
    rcases eq_or_lt_of_le (hD_mem.1 j.succ) with huj0 | huj_pos
    · rw [← huj0, zero_mul]
    · have hopen_u : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (u_t t, wStar) ∈ cubicDualDomain A := by
        filter_upwards [Metric.ball_mem_nhds 0 (lt_min hδ_pos huj_pos)] with t ht
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        have ht_δ : |t| < δ := ht.trans_le (min_le_left _ _)
        have ht_u : |t| < uStar j.succ := ht.trans_le (min_le_right _ _)
        rw [mem_cubicDualDomain_iff]
        refine ⟨fun i ↦ ?_, hD_mem.2.1, ?_, ?_⟩
        · by_cases hij : i = j.succ
          · subst hij; simp only [u_t, Function.update_self]; linarith [(abs_lt.mp ht_u).1]
          · simp only [u_t, Function.update_of_ne hij]; exact hD_mem.1 i
        · simp only [u_t, Function.update_of_ne (Fin.succ_ne_zero j).symm]; exact hD_mem.2.2.1
        · change (cubicSubproblemH A (u_t t) wStar).PosDef
          rw [hH_ut t]; exact (hpert t ht_δ).1
      have hlocmax : IsLocalMax (fun t : ℝ ↦ cubicDualObj f grad A M (u_t t) wStar) 0 := by
        rw [IsLocalMax, IsMaxFilter]
        have hu0 : u_t 0 = uStar := by simp [u_t]
        filter_upwards [hopen_u] with t ht; rw [hu0]; exact hmax (u_t t, wStar) ht
      have hd0 : cubicModelTerm (f j.succ) (grad j.succ) (A j.succ) (M j.succ) x_k xStar = 0 := by
        have h1 := hlocmax.deriv_eq_zero; rw [hdu.deriv] at h1; exact h1
      rw [hd0, mul_zero]
  have hfeas : xStar ∈ cubicSubproblemFeasibleSet f grad A M x_k :=
    mem_cubicSubproblemFeasibleSet_iff.mpr fun j ↦ (hfeas_comp j).1
  have hcomp : ∀ j : Fin m,
      uStar j.succ * cubicModelTerm (f j.succ) (grad j.succ) (A j.succ) (M j.succ) x_k xStar =
        0 := fun j ↦ (hfeas_comp j).2
  have hobj_eq : cubicModelTerm (f 0) (grad 0) (A 0) (M 0) x_k xStar =
      cubicDualObj f grad A M uStar wStar := by
    have hsum := cubicPrimalLagrangian_eq_sum_cubicModelTerm f grad A M x_k xStar uStar
    rw [Fin.sum_univ_succ, hD_mem.2.2.1, one_mul,
      Finset.sum_eq_zero fun j _ ↦ hcomp j, add_zero] at hsum
    linarith
  refine ⟨hr_eq, hfeas, hcomp, hobj_eq, fun x hx ↦ ?_⟩
  have hx_feas := mem_cubicSubproblemFeasibleSet_iff.mp hx
  have hweak := cubic_weak_duality_pointwise (f := f) (grad := grad) (x_k := x_k) hD hMu x
  have hsum_x := cubicPrimalLagrangian_eq_sum_cubicModelTerm f grad A M x_k x uStar
  rw [Fin.sum_univ_succ, hD_mem.2.2.1, one_mul] at hsum_x
  have hsum_nonpos : ∑ j : Fin m,
      uStar j.succ * cubicModelTerm (f j.succ) (grad j.succ) (A j.succ) (M j.succ) x_k x ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hD_mem.1 j.succ) (hx_feas j)
  linarith

/-- Unconditional minimax weak duality in `EReal`:
`⨆ p ∈ cubicDualDomain A, β(p.1, p.2) ≤ ⨅ x, ⨆ u ∈ {u | u ≥ 0 ∧ u 0 = 1}, θ(x, u)`. -/
theorem cubic_minimax_weak_duality {f : Fin (m + 1) → ℝ}
    {grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n)} {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {M : Fin (m + 1) → ℝ} {x_k : EuclideanSpace ℝ (Fin n)}
    (hM0 : 0 < M 0) (hM : ∀ i, 0 ≤ M i) :
    (⨆ p ∈ cubicDualDomain A, (cubicDualObj f grad A M p.1 p.2 : EReal)) ≤
      ⨅ x : EuclideanSpace ℝ (Fin n),
        ⨆ u ∈ {u : Fin (m + 1) → ℝ | (∀ i, 0 ≤ u i) ∧ u 0 = 1},
          (cubicPrimalLagrangian f grad A M x_k x u : EReal) := by
  refine iSup₂_le fun p hp ↦ le_iInf fun x ↦ ?_
  have hp_mem := mem_cubicDualDomain_iff.mp hp
  have hMu := cubicSubproblemM_pos_of_mem_cubicDualDomain hM0 hM hp
  refine le_iSup₂_of_le p.1 ⟨hp_mem.1, hp_mem.2.2.1⟩ ?_
  exact EReal.coe_le_coe_iff.mpr (cubic_weak_duality_pointwise hp hMu x)

/-- Real `sSup ≤ sInf` weak duality between `cubicDualObj` over `cubicDualDomain A` and the
primal objective `cubicModelTerm (f 0)` over nonempty `cubicSubproblemFeasibleSet`. -/
theorem cubic_weak_duality_sSup_le_sInf {f : Fin (m + 1) → ℝ}
    {grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n)} {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {M : Fin (m + 1) → ℝ} {x_k : EuclideanSpace ℝ (Fin n)}
    (hM0 : 0 < M 0) (hM : ∀ i, 0 ≤ M i) (hA : ∀ i, (A i).IsHermitian)
    (hfeas_ne : (cubicSubproblemFeasibleSet f grad A M x_k).Nonempty) :
    sSup ((fun p : (Fin (m + 1) → ℝ) × ℝ ↦ cubicDualObj f grad A M p.1 p.2) ''
      cubicDualDomain A) ≤
    sInf ((fun x ↦ cubicModelTerm (f 0) (grad 0) (A 0) (M 0) x_k x) ''
      cubicSubproblemFeasibleSet f grad A M x_k) := by
  obtain ⟨p₀, hp₀⟩ := cubicDualDomain_nonempty hA
  obtain ⟨x₀, hx₀⟩ := hfeas_ne
  have hpt : ∀ p ∈ cubicDualDomain A, ∀ x ∈ cubicSubproblemFeasibleSet f grad A M x_k,
      cubicDualObj f grad A M p.1 p.2 ≤
        cubicModelTerm (f 0) (grad 0) (A 0) (M 0) x_k x := fun p hp x hx ↦ by
    have hMu := cubicSubproblemM_pos_of_mem_cubicDualDomain hM0 hM hp
    have hp_mem := mem_cubicDualDomain_iff.mp hp
    have hx_feas := mem_cubicSubproblemFeasibleSet_iff.mp hx
    have hweak := cubic_weak_duality_pointwise (f := f) (grad := grad) (x_k := x_k) hp hMu x
    have hsum := cubicPrimalLagrangian_eq_sum_cubicModelTerm f grad A M x_k x p.1
    rw [Fin.sum_univ_succ, hp_mem.2.2.1, one_mul] at hsum
    have hnonpos : ∑ j : Fin m,
        p.1 j.succ * cubicModelTerm (f j.succ) (grad j.succ) (A j.succ) (M j.succ) x_k x ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hp_mem.1 j.succ) (hx_feas j)
    linarith
  have hd_ne : ((fun p : (Fin (m + 1) → ℝ) × ℝ ↦ cubicDualObj f grad A M p.1 p.2) ''
      cubicDualDomain A).Nonempty := ⟨_, ⟨p₀, hp₀, rfl⟩⟩
  have hp_ne : ((fun x ↦ cubicModelTerm (f 0) (grad 0) (A 0) (M 0) x_k x) ''
      cubicSubproblemFeasibleSet f grad A M x_k).Nonempty := ⟨_, ⟨x₀, hx₀, rfl⟩⟩
  refine csSup_le hd_ne ?_
  rintro _ ⟨p, hp, rfl⟩
  exact le_csInf hp_ne (by rintro _ ⟨x, hx, rfl⟩; exact hpt p hp x hx)

/-- Minimax strong duality between `cubicPrimalLagrangian` and `cubicDualObj` at any dual maximizer
`(uStar, wStar) ∈ cubicDualDomain A`, establishing the `EReal` `iInf`/`iSup` minimax equality, the
real `sInf`/`sSup` primal-dual equality over `cubicSubproblemFeasibleSet`, and the saddle-point
inequalities at `xStar = cubicPrimalPoint grad A x_k uStar wStar`. -/
theorem cubic_minimax_strong_duality {f : Fin (m + 1) → ℝ}
    {grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n)} {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {M : Fin (m + 1) → ℝ} {x_k : EuclideanSpace ℝ (Fin n)}
    (hM0 : 0 < M 0) (hM : ∀ i, 0 ≤ M i) (hA : ∀ i, (A i).IsHermitian)
    {uStar : Fin (m + 1) → ℝ} {wStar : ℝ} (hD : (uStar, wStar) ∈ cubicDualDomain A)
    (hmax : ∀ p ∈ cubicDualDomain A,
      cubicDualObj f grad A M p.1 p.2 ≤ cubicDualObj f grad A M uStar wStar) :
    let xStar := cubicPrimalPoint grad A x_k uStar wStar
    (⨅ x : EuclideanSpace ℝ (Fin n),
      ⨆ u ∈ {u : Fin (m + 1) → ℝ | (∀ i, 0 ≤ u i) ∧ u 0 = 1},
        (cubicPrimalLagrangian f grad A M x_k x u : EReal)) =
      (⨆ p ∈ cubicDualDomain A, (cubicDualObj f grad A M p.1 p.2 : EReal)) ∧
    (⨆ p ∈ cubicDualDomain A, (cubicDualObj f grad A M p.1 p.2 : EReal)) =
      (cubicDualObj f grad A M uStar wStar : EReal) ∧
    sInf ((fun x ↦ cubicModelTerm (f 0) (grad 0) (A 0) (M 0) x_k x) ''
      cubicSubproblemFeasibleSet f grad A M x_k) =
      sSup ((fun p : (Fin (m + 1) → ℝ) × ℝ ↦ cubicDualObj f grad A M p.1 p.2) ''
        cubicDualDomain A) ∧
    sSup ((fun p : (Fin (m + 1) → ℝ) × ℝ ↦ cubicDualObj f grad A M p.1 p.2) ''
      cubicDualDomain A) = cubicDualObj f grad A M uStar wStar ∧
    cubicPrimalLagrangian f grad A M x_k xStar uStar =
      cubicDualObj f grad A M uStar wStar ∧
    (∀ u : Fin (m + 1) → ℝ, (∀ i, 0 ≤ u i) → u 0 = 1 →
      cubicPrimalLagrangian f grad A M x_k xStar u ≤
        cubicDualObj f grad A M uStar wStar) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), ∃ u : Fin (m + 1) → ℝ,
      (∀ i, 0 ≤ u i) ∧ u 0 = 1 ∧
      cubicDualObj f grad A M uStar wStar ≤ cubicPrimalLagrangian f grad A M x_k x u) := by
  intro xStar
  have hMu := cubicSubproblemM_pos_of_mem_cubicDualDomain hM0 hM hD
  have hD_mem := mem_cubicDualDomain_iff.mp hD; dsimp only at hD_mem
  obtain ⟨_, hgap0⟩ := cubic_dual_max_radius_eq (x_k := x_k) hD hMu hmax
  obtain ⟨_, hfeas, _, hobj_eq, hopt⟩ := cubic_strong_duality (x_k := x_k) hM0 hM hA hD hmax
  have hfeas_iff := mem_cubicSubproblemFeasibleSet_iff.mp hfeas
  have hsaddle_u : ∀ u : Fin (m + 1) → ℝ, (∀ i, 0 ≤ u i) → u 0 = 1 →
      cubicPrimalLagrangian f grad A M x_k xStar u ≤
        cubicDualObj f grad A M uStar wStar := fun u hu hu0 ↦ by
    rw [cubicPrimalLagrangian_eq_sum_cubicModelTerm, Fin.sum_univ_succ, hu0, one_mul, hobj_eq]
    have hsum_nonpos : ∑ j : Fin m,
        u j.succ * cubicModelTerm (f j.succ) (grad j.succ) (A j.succ) (M j.succ) x_k xStar ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hu j.succ) (hfeas_iff j)
    linarith
  have hdual_sup_ereal :
      (⨆ p ∈ cubicDualDomain A, (cubicDualObj f grad A M p.1 p.2 : EReal)) =
        (cubicDualObj f grad A M uStar wStar : EReal) :=
    le_antisymm (iSup₂_le fun p hp ↦ EReal.coe_le_coe_iff.mpr (hmax p hp))
      (le_iSup₂_of_le (uStar, wStar) hD le_rfl)
  have hminimax_ereal :
      (⨅ x : EuclideanSpace ℝ (Fin n),
        ⨆ u ∈ {u : Fin (m + 1) → ℝ | (∀ i, 0 ≤ u i) ∧ u 0 = 1},
          (cubicPrimalLagrangian f grad A M x_k x u : EReal)) =
        (⨆ p ∈ cubicDualDomain A, (cubicDualObj f grad A M p.1 p.2 : EReal)) := by
    refine le_antisymm ?_ (cubic_minimax_weak_duality hM0 hM)
    rw [hdual_sup_ereal]
    exact iInf_le_of_le xStar (iSup₂_le fun u hu ↦ EReal.coe_le_coe_iff.mpr (hsaddle_u u hu.1 hu.2))
  have hsSup_eq : sSup ((fun p : (Fin (m + 1) → ℝ) × ℝ ↦ cubicDualObj f grad A M p.1 p.2) ''
      cubicDualDomain A) = cubicDualObj f grad A M uStar wStar := by
    refine le_antisymm (csSup_le ⟨_, ⟨(uStar, wStar), hD, rfl⟩⟩ ?_)
      (le_csSup ⟨cubicDualObj f grad A M uStar wStar, by rintro _ ⟨p, hp, rfl⟩; exact hmax p hp⟩
        ⟨(uStar, wStar), hD, rfl⟩)
    rintro _ ⟨p, hp, rfl⟩; exact hmax p hp
  have hsInf_eq : sInf ((fun x ↦ cubicModelTerm (f 0) (grad 0) (A 0) (M 0) x_k x) ''
      cubicSubproblemFeasibleSet f grad A M x_k) =
      sSup ((fun p : (Fin (m + 1) → ℝ) × ℝ ↦ cubicDualObj f grad A M p.1 p.2) ''
        cubicDualDomain A) := by
    refine le_antisymm ?_ (cubic_weak_duality_sSup_le_sInf hM0 hM hA ⟨xStar, hfeas⟩)
    rw [hsSup_eq, ← hobj_eq]
    exact csInf_le ⟨cubicModelTerm (f 0) (grad 0) (A 0) (M 0) x_k xStar, by
      rintro _ ⟨x, hx, rfl⟩; exact hopt x hx⟩ ⟨xStar, hfeas, rfl⟩
  exact ⟨hminimax_ereal, hdual_sup_ereal, hsInf_eq, hsSup_eq, hgap0, hsaddle_u,
    fun x ↦ ⟨uStar, hD_mem.1, hD_mem.2.2.1, cubic_weak_duality_pointwise hD hMu x⟩⟩

/-- On `ℝ¹` with `m = 0`, `f_0 = 0`, `g_0 = 0`, `A_0 = -2 • 1`, and `M_0 = 1`, the dual domain is
`{(1, w) | 4 < w}` and `cubicDualObj` equals `-w^3 / 12` on `cubicDualDomain A`, so zero duality
gap holds (`sInf (primal) = sSup (dual) = -16 / 3`), yet the supremum `-16 / 3` is not attained on
`cubicDualDomain A`. -/
theorem counterexample_cubic_unattained_dual_max :
    let f : Fin 1 → ℝ := fun _ ↦ 0
    let grad : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ ↦ (-2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let M : Fin 1 → ℝ := fun _ ↦ 1
    0 < M 0 ∧ (∀ i, (A i).IsHermitian) ∧
    (∀ p ∈ cubicDualDomain A, cubicDualObj f grad A M p.1 p.2 < -16 / 3) ∧
    sInf ((fun x : EuclideanSpace ℝ (Fin 1) ↦
      cubicModelTerm (f 0) (grad 0) (A 0) (M 0) 0 x) ''
        cubicSubproblemFeasibleSet f grad A M 0) = -16 / 3 ∧
    sSup ((fun p : (Fin 1 → ℝ) × ℝ ↦ cubicDualObj f grad A M p.1 p.2) '' cubicDualDomain A) =
      -16 / 3 ∧
    ¬ ∃ pStar ∈ cubicDualDomain A, ∀ p ∈ cubicDualDomain A,
      cubicDualObj f grad A M p.1 p.2 ≤ cubicDualObj f grad A M pStar.1 pStar.2 := by
  intro f grad A M
  have hH_eval : ∀ w : ℝ, cubicSubproblemH A (fun _ ↦ 1) w =
      (w / 2 - 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun w ↦ by
    ext r s; fin_cases r; fin_cases s; simp [cubicSubproblemH_eq, A]; ring
  have hmem_iff : ∀ (u : Fin 1 → ℝ) (w : ℝ),
      (u, w) ∈ cubicDualDomain A ↔ u = (fun _ ↦ 1) ∧ 4 < w := by
    intro u w; simp only [mem_cubicDualDomain_iff]; refine ⟨fun ⟨_, _, hu0, hpos⟩ ↦ ?_, ?_⟩
    · have hu_eq : u = fun _ ↦ 1 := by ext i; fin_cases i; exact hu0
      subst hu_eq; refine ⟨rfl, ?_⟩; rw [hH_eval w, Matrix.posDef_iff_dotProduct_mulVec] at hpos
      have hv_ne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
      have h1 := hpos.2 hv_ne
      simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
        Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, mul_one, one_mul] at h1
      linarith
    · rintro ⟨rfl, hw4⟩; refine ⟨fun _ ↦ zero_le_one, by linarith, rfl, ?_⟩
      rw [hH_eval w]; exact posDef_smul_real posDef_one_real (by linarith)
  have hval : ∀ w : ℝ, cubicDualObj f grad A M (fun _ ↦ 1) w = -w ^ 3 / 12 := fun w ↦ by
    rw [cubicDualObj_def, show cubicSubproblemL f (fun _ ↦ 1) = 0 by simp [f],
      show cubicSubproblemG grad (fun _ ↦ 1) = 0 by simp [grad],
      show cubicSubproblemM M (fun _ ↦ 1) = 1 by simp [M],
      euclidQuadForm_def, WithLp.ofLp_zero, zero_dotProduct]; ring
  have hlt : ∀ p ∈ cubicDualDomain A, cubicDualObj f grad A M p.1 p.2 < -16 / 3 := by
    rintro ⟨u, w⟩ hp; obtain ⟨rfl, hw4⟩ := (hmem_iff u w).mp hp
    rw [hval w]; nlinarith [sq_nonneg (w - 4)]
  have hquad_one : ∀ x : EuclideanSpace ℝ (Fin 1),
      euclidQuadForm ((-2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x = -2 * ‖x‖ ^ 2 := fun x ↦ by
    rw [euclidQuadForm_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hprim_eval : ∀ x : EuclideanSpace ℝ (Fin 1),
      cubicModelTerm (f 0) (grad 0) (A 0) (M 0) 0 x = -‖x‖ ^ 2 + ‖x‖ ^ 3 / 6 := fun x ↦ by
    rw [cubicModelTerm_def, sub_zero]
    simp only [f, grad, A, M, inner_zero_left, zero_add, hquad_one]; ring
  have hprim_lb : ∀ x : EuclideanSpace ℝ (Fin 1),
      -16 / 3 ≤ cubicModelTerm (f 0) (grad 0) (A 0) (M 0) 0 x := fun x ↦ by
    rw [hprim_eval x]
    have hx_nn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith [sq_nonneg (‖x‖ - 4), mul_nonneg (by linarith : 0 ≤ ‖x‖ + 2) (sq_nonneg (‖x‖ - 4))]
  have hsInf_prim : sInf ((fun x : EuclideanSpace ℝ (Fin 1) ↦
      cubicModelTerm (f 0) (grad 0) (A 0) (M 0) 0 x) ''
        cubicSubproblemFeasibleSet f grad A M 0) = -16 / 3 := by
    let x4 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 4
    have hx4_norm : ‖x4‖ = 4 := by simp [x4]
    have hx4_feas : x4 ∈ cubicSubproblemFeasibleSet f grad A M 0 :=
      mem_cubicSubproblemFeasibleSet_iff.mpr fun j ↦ Fin.elim0 j
    have hx4_val : cubicModelTerm (f 0) (grad 0) (A 0) (M 0) 0 x4 = -16 / 3 := by
      rw [hprim_eval, hx4_norm]; norm_num
    exact le_antisymm
      (csInf_le ⟨-16 / 3, by rintro _ ⟨x, _, rfl⟩; exact hprim_lb x⟩ ⟨x4, hx4_feas, hx4_val⟩)
      (le_csInf ⟨_, ⟨x4, hx4_feas, rfl⟩⟩ (by rintro _ ⟨x, _, rfl⟩; exact hprim_lb x))
  refine ⟨zero_lt_one, fun _ ↦ isHermitian_smul_real Matrix.isHermitian_one (-2), hlt,
    hsInf_prim, ?_, ?_⟩
  · set S := (fun p : (Fin 1 → ℝ) × ℝ ↦ cubicDualObj f grad A M p.1 p.2) '' cubicDualDomain A
    have hS_ne : S.Nonempty := ⟨_, ⟨_, (hmem_iff _ 5).mpr ⟨rfl, by norm_num⟩, rfl⟩⟩
    have hS_bdd : BddAbove S := ⟨-16 / 3, by rintro _ ⟨p, hp, rfl⟩; exact (hlt p hp).le⟩
    refine le_antisymm (csSup_le hS_ne fun _ ⟨p, hp, hr⟩ ↦ hr ▸ (hlt p hp).le) ?_
    by_contra hlt_sup; push Not at hlt_sup
    set δ : ℝ := min 1 ((-16 / 3 - sSup S) / 10)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_le2 : δ ≤ (-16 / 3 - sSup S) / 10 := min_le_right _ _
    have hle_sup : cubicDualObj f grad A M (fun _ ↦ 1) (4 + δ) ≤ sSup S :=
      le_csSup hS_bdd ⟨((fun _ : Fin 1 ↦ (1 : ℝ)), 4 + δ),
        (hmem_iff _ (4 + δ)).mpr ⟨rfl, by linarith⟩, rfl⟩
    rw [hval (4 + δ)] at hle_sup
    have hδ2 : δ ^ 2 ≤ δ := by nlinarith
    have hδ3 : δ ^ 3 ≤ δ := by nlinarith
    linarith [show (4 + δ) ^ 3 ≤ 64 + 61 * δ by nlinarith]
  · rintro ⟨⟨uStar, wStar⟩, hpStar, hmax⟩
    obtain ⟨rfl, hwStar⟩ := (hmem_iff uStar wStar).mp hpStar
    let wMid : ℝ := (4 + wStar) / 2
    have hle := hmax _ ((hmem_iff _ wMid).mpr ⟨rfl, by dsimp [wMid]; linarith⟩)
    rw [hval wMid, hval wStar] at hle
    have hw_lt : wMid < wStar := by dsimp [wMid]; linarith
    have hwMid_pos : 0 < wMid := by dsimp [wMid]; linarith
    nlinarith [sq_nonneg (wStar - wMid), mul_pos hwMid_pos (sub_pos.mpr hw_lt)]

end DualDerivativesAndStrongDuality

/-! ### 2. Bridge to Second-Order Moving Taylor Models (`p = 2, q = 2`, `h = 0`) -/

section SecondOrderMTABridge
variable {n m : ℕ}

/-- Symmetry (`IsHermitian`) of `Optimization.hessianMatrix φ x` for any function `φ` that is `C^2`
at `x`. -/
theorem isHermitian_hessianMatrix {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x) :
    (Optimization.hessianMatrix φ x).IsHermitian := by
  ext r s
  simp only [Matrix.conjTranspose_apply, star_trivial]
  exact congrFun (congrFun (Optimization.hessianMatrix_isSymm hφ) r) s

/-- Evaluation of the quadratic form `euclidQuadForm (Optimization.hessianMatrix φ x) d` equals
the second directional derivative `Optimization.iteratedDirectionalDeriv φ 2 x d`. -/
theorem euclidQuadForm_hessianMatrix (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    euclidQuadForm (Optimization.hessianMatrix φ x) d =
      Optimization.iteratedDirectionalDeriv φ 2 x d := by
  rw [euclidQuadForm_def, ← Optimization.fderiv_fderiv_eq_dotProduct_mulVec,
    ← Optimization.iteratedDirectionalDeriv_two]

private lemma highOrderTaylorPoly_two_eq_quad {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x_k : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x_k)
    (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.highOrderTaylorPoly φ 2 x_k x =
      φ x_k + ⟪∇ φ x_k, x - x_k⟫ +
        (1 / 2 : ℝ) * euclidQuadForm (Optimization.hessianMatrix φ x_k) (x - x_k) := by
  have hdiff : DifferentiableAt ℝ φ x_k := hφ.differentiableAt (by norm_num)
  have h1 : Optimization.iteratedDirectionalDeriv φ 1 x_k (x - x_k) = ⟪∇ φ x_k, x - x_k⟫ := by
    rw [Optimization.iteratedDirectionalDeriv_one, hdiff.hasGradientAt.hasFDerivAt.fderiv,
      InnerProductSpace.toDual_apply_apply]
  rw [Optimization.highOrderTaylorPoly_succ φ 1 x_k x,
    Optimization.highOrderTaylorPoly_succ φ 0 x_k x,
    Optimization.highOrderTaylorPoly_zero, h1, ← euclidQuadForm_hessianMatrix]
  norm_num

/-- Exact identity between `cubicModelTerm` and the second-order regularized constraint model
`mtaConModel φ 2 M_q x x_k` for any `φ` that is `C^2` at `x_k`. -/
theorem cubicModelTerm_eq_mtaConModel {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x_k : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x_k)
    (M_q : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cubicModelTerm (φ x_k) (∇ φ x_k) (Optimization.hessianMatrix φ x_k) M_q x_k x =
      mtaConModel φ 2 M_q x x_k := by
  rw [mtaConModel_def, highOrderTaylorPoly_two_eq_quad hφ x, cubicModelTerm_def]; norm_num

/-- Exact identity between `cubicModelTerm` with regularizer `M_p + M_reg` and the second-order
doubly regularized objective model `mtaObjModel F₀ 2 2 M_p M_reg x x_k` for any `F₀` that is `C^2`
at `x_k`. -/
theorem cubicModelTerm_eq_mtaObjModel {F₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x_k : EuclideanSpace ℝ (Fin n)} (hF₀ : ContDiffAt ℝ 2 F₀ x_k)
    (M_p M_reg : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cubicModelTerm (F₀ x_k) (∇ F₀ x_k) (Optimization.hessianMatrix F₀ x_k) (M_p + M_reg) x_k x =
      mtaObjModel F₀ 2 2 M_p M_reg x x_k := by
  rw [mtaObjModel_def, highOrderTaylorPoly_two_eq_quad hF₀ x, cubicModelTerm_def]
  have hfac : ((2 + 1).factorial : ℝ) = 6 := by norm_num
  rw [hfac]; ring

/-- Global primal minimization of the second-order moving Taylor subproblem (`p = 2, q = 2`,
`h = 0`) via convex dual maximization: for `C^2` data `(F₀, F)` at `x_k` with `0 < M_p + M_reg` and
`∀ j, 0 ≤ M_q j`, any maximizer `(uStar, wStar)` of `cubicDualObj` over `cubicDualDomain` recovers
`x_next = cubicPrimalPoint ... uStar wStar` globally minimizing `y ↦ mtaObjModel F₀ 2 2 M_p M_reg y
x_k` over `mtaSubproblemFeasibleSet F 2 M_q x_k`, satisfying complementary slackness, and achieving
`IsMTADescent` whenever `x_k ∈ feasibleSet F`. -/
theorem mta_cubic_subproblem_global_min_of_dual_max
    {F₀ : EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {M_p M_reg : ℝ} {M_q : Fin m → ℝ} {x_k : EuclideanSpace ℝ (Fin n)}
    (hF₀ : ContDiffAt ℝ 2 F₀ x_k) (hF : ∀ j : Fin m, ContDiffAt ℝ 2 (F j) x_k)
    (hM0 : 0 < M_p + M_reg) (hMq : ∀ j : Fin m, 0 ≤ M_q j)
    {uStar : Fin (m + 1) → ℝ} {wStar : ℝ}
    (hD : (uStar, wStar) ∈ cubicDualDomain
      (Fin.cons (Optimization.hessianMatrix F₀ x_k)
        (fun j ↦ Optimization.hessianMatrix (F j) x_k)))
    (hmax : ∀ p ∈ cubicDualDomain
        (Fin.cons (Optimization.hessianMatrix F₀ x_k)
          (fun j ↦ Optimization.hessianMatrix (F j) x_k)),
      cubicDualObj (Fin.cons (F₀ x_k) (fun j ↦ F j x_k))
        (Fin.cons (∇ F₀ x_k) (fun j ↦ ∇ (F j) x_k))
        (Fin.cons (Optimization.hessianMatrix F₀ x_k)
          (fun j ↦ Optimization.hessianMatrix (F j) x_k))
        (Fin.cons (M_p + M_reg) M_q) p.1 p.2 ≤
      cubicDualObj (Fin.cons (F₀ x_k) (fun j ↦ F j x_k))
        (Fin.cons (∇ F₀ x_k) (fun j ↦ ∇ (F j) x_k))
        (Fin.cons (Optimization.hessianMatrix F₀ x_k)
          (fun j ↦ Optimization.hessianMatrix (F j) x_k))
        (Fin.cons (M_p + M_reg) M_q) uStar wStar) :
    let x_next := cubicPrimalPoint
      (Fin.cons (∇ F₀ x_k) (fun j ↦ ∇ (F j) x_k))
      (Fin.cons (Optimization.hessianMatrix F₀ x_k)
        (fun j ↦ Optimization.hessianMatrix (F j) x_k))
      x_k uStar wStar
    x_next ∈ mtaSubproblemFeasibleSet F 2 M_q x_k ∧
    (∀ j : Fin m, uStar j.succ * mtaConModel (F j) 2 (M_q j) x_next x_k = 0) ∧
    (∀ y ∈ mtaSubproblemFeasibleSet F 2 M_q x_k,
      mtaObjModel F₀ 2 2 M_p M_reg x_next x_k ≤ mtaObjModel F₀ 2 2 M_p M_reg y x_k) ∧
    (x_k ∈ feasibleSet F → IsMTADescent F₀ (fun _ ↦ 0) 2 2 M_p M_reg x_k x_next) := by
  intro x_next
  let f_vec : Fin (m + 1) → ℝ := Fin.cons (F₀ x_k) (fun j ↦ F j x_k)
  let g_vec : Fin (m + 1) → EuclideanSpace ℝ (Fin n) :=
    Fin.cons (∇ F₀ x_k) (fun j ↦ ∇ (F j) x_k)
  let A_vec : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ :=
    Fin.cons (Optimization.hessianMatrix F₀ x_k)
      (fun j ↦ Optimization.hessianMatrix (F j) x_k)
  let M_vec : Fin (m + 1) → ℝ := Fin.cons (M_p + M_reg) M_q
  have hM_all : ∀ i : Fin (m + 1), 0 ≤ M_vec i := Fin.cases hM0.le hMq
  have hA_herm : ∀ i : Fin (m + 1), (A_vec i).IsHermitian :=
    Fin.cases (isHermitian_hessianMatrix hF₀) (fun j ↦ isHermitian_hessianMatrix (hF j))
  obtain ⟨_, hfeas, hcomp, _, hopt⟩ :=
    cubic_strong_duality (f := f_vec) (grad := g_vec) (A := A_vec) (M := M_vec) (x_k := x_k)
      hM0 hM_all hA_herm hD hmax
  have hfeas_iff : ∀ y : EuclideanSpace ℝ (Fin n),
      y ∈ cubicSubproblemFeasibleSet f_vec g_vec A_vec M_vec x_k ↔
        y ∈ mtaSubproblemFeasibleSet F 2 M_q x_k := fun y ↦ by
    rw [mem_cubicSubproblemFeasibleSet_iff, mem_mtaSubproblemFeasibleSet_iff]
    refine forall_congr' fun j ↦ ?_
    simp only [f_vec, g_vec, A_vec, M_vec, Fin.cons_succ, cubicModelTerm_eq_mtaConModel (hF j)]
  have hnext_feas : x_next ∈ mtaSubproblemFeasibleSet F 2 M_q x_k := (hfeas_iff x_next).mp hfeas
  have hnext_comp : ∀ j : Fin m, uStar j.succ * mtaConModel (F j) 2 (M_q j) x_next x_k = 0 := by
    intro j; have h := hcomp j
    simp only [f_vec, g_vec, A_vec, M_vec, Fin.cons_succ, cubicModelTerm_eq_mtaConModel (hF j)] at h
    exact h
  have hnext_opt : ∀ y ∈ mtaSubproblemFeasibleSet F 2 M_q x_k,
      mtaObjModel F₀ 2 2 M_p M_reg x_next x_k ≤ mtaObjModel F₀ 2 2 M_p M_reg y x_k := by
    intro y hy; have h := hopt y ((hfeas_iff y).mpr hy)
    simp only [f_vec, g_vec, A_vec, M_vec, Fin.cons_zero, cubicModelTerm_eq_mtaObjModel hF₀] at h
    exact h
  refine ⟨hnext_feas, hnext_comp, hnext_opt, fun hxk ↦ ?_⟩
  rw [isMTADescent_iff, compositeObj_apply]
  have hxk_sub : x_k ∈ mtaSubproblemFeasibleSet F 2 M_q x_k :=
    mem_mtaSubproblemFeasibleSet_iff.mpr fun j ↦ by
      rw [mtaConModel_self]; exact mem_feasibleSet_iff.mp hxk j
  have hle := hnext_opt x_k hxk_sub; rw [mtaObjModel_self] at hle; linarith

private lemma euclidQuadForm_smul_one (c : ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    euclidQuadForm (c • (1 : Matrix (Fin n) (Fin n) ℝ)) d = c * ‖d‖ ^ 2 := by
  rw [euclidQuadForm_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- Identity between `cubicModelTerm` (`A = M_q • 1`, `M = 0`) and `mtaConModel φ 1 M_q x x_k`. -/
theorem cubicModelTerm_eq_mtaConModel_one {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x_k : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 1 φ x_k) (M_q : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    cubicModelTerm (φ x_k) (∇ φ x_k) (M_q • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 x_k x =
      mtaConModel φ 1 M_q x x_k := by
  have h1 : Optimization.iteratedDirectionalDeriv φ 1 x_k (x - x_k) = ⟪∇ φ x_k, x - x_k⟫ := by
    rw [Optimization.iteratedDirectionalDeriv_one,
      (hφ.differentiableAt one_ne_zero).hasGradientAt.hasFDerivAt.fderiv,
      InnerProductSpace.toDual_apply_apply]
  rw [mtaConModel_def, Optimization.highOrderTaylorPoly_succ φ 0 x_k x,
    Optimization.highOrderTaylorPoly_zero, h1, cubicModelTerm_def, euclidQuadForm_smul_one]
  norm_num; ring

/-- Identity between `cubicModelTerm` (`A = Optimization.hessianMatrix F₀ x_k + M_reg • 1`,
`M = M_p`) and `mtaObjModel F₀ 2 1 M_p M_reg x x_k`. -/
theorem cubicModelTerm_eq_mtaObjModel_two_one {F₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x_k : EuclideanSpace ℝ (Fin n)} (hF₀ : ContDiffAt ℝ 2 F₀ x_k) (M_p M_reg : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    cubicModelTerm (F₀ x_k) (∇ F₀ x_k)
        (Optimization.hessianMatrix F₀ x_k + M_reg • (1 : Matrix (Fin n) (Fin n) ℝ)) M_p x_k x =
      mtaObjModel F₀ 2 1 M_p M_reg x x_k := by
  rw [mtaObjModel_def, highOrderTaylorPoly_two_eq_quad hF₀ x, cubicModelTerm_def,
    euclidQuadForm_def, Matrix.add_mulVec, dotProduct_add, ← euclidQuadForm_def,
    ← euclidQuadForm_def, euclidQuadForm_smul_one]
  norm_num; ring

/-- Global primal minimization of the mixed moving Taylor subproblem (`p = 2, q = 1`, `h = 0`) via
convex dual maximization over `cubicDualDomain`. -/
theorem mta_two_one_subproblem_global_min_of_dual_max
    {F₀ : EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {M_p M_reg : ℝ} {M_q : Fin m → ℝ} {x_k : EuclideanSpace ℝ (Fin n)}
    (hF₀ : ContDiffAt ℝ 2 F₀ x_k) (hF : ∀ j : Fin m, ContDiffAt ℝ 1 (F j) x_k) (hMp : 0 < M_p)
    {uStar : Fin (m + 1) → ℝ} {wStar : ℝ}
    (hD : (uStar, wStar) ∈ cubicDualDomain (Fin.cons
      (Optimization.hessianMatrix F₀ x_k + M_reg • (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun j ↦ M_q j • (1 : Matrix (Fin n) (Fin n) ℝ))))
    (hmax : ∀ p ∈ cubicDualDomain (Fin.cons
        (Optimization.hessianMatrix F₀ x_k + M_reg • (1 : Matrix (Fin n) (Fin n) ℝ))
        (fun j ↦ M_q j • (1 : Matrix (Fin n) (Fin n) ℝ))),
      cubicDualObj (Fin.cons (F₀ x_k) (fun j ↦ F j x_k)) (Fin.cons (∇ F₀ x_k) (fun j ↦ ∇ (F j) x_k))
        (Fin.cons (Optimization.hessianMatrix F₀ x_k + M_reg • (1 : Matrix (Fin n) (Fin n) ℝ))
          (fun j ↦ M_q j • (1 : Matrix (Fin n) (Fin n) ℝ))) (Fin.cons M_p (fun _ ↦ 0)) p.1 p.2 ≤
      cubicDualObj (Fin.cons (F₀ x_k) (fun j ↦ F j x_k)) (Fin.cons (∇ F₀ x_k) (fun j ↦ ∇ (F j) x_k))
        (Fin.cons (Optimization.hessianMatrix F₀ x_k + M_reg • (1 : Matrix (Fin n) (Fin n) ℝ))
          (fun j ↦ M_q j • (1 : Matrix (Fin n) (Fin n) ℝ)))
        (Fin.cons M_p (fun _ ↦ 0)) uStar wStar) :
    let x_next := cubicPrimalPoint (Fin.cons (∇ F₀ x_k) (fun j ↦ ∇ (F j) x_k))
      (Fin.cons (Optimization.hessianMatrix F₀ x_k + M_reg • (1 : Matrix (Fin n) (Fin n) ℝ))
        (fun j ↦ M_q j • (1 : Matrix (Fin n) (Fin n) ℝ))) x_k uStar wStar
    x_next ∈ mtaSubproblemFeasibleSet F 1 M_q x_k ∧
    (∀ j : Fin m, uStar j.succ * mtaConModel (F j) 1 (M_q j) x_next x_k = 0) ∧
    (∀ y ∈ mtaSubproblemFeasibleSet F 1 M_q x_k,
      mtaObjModel F₀ 2 1 M_p M_reg x_next x_k ≤ mtaObjModel F₀ 2 1 M_p M_reg y x_k) ∧
    (x_k ∈ feasibleSet F → IsMTADescent F₀ (fun _ ↦ 0) 2 1 M_p M_reg x_k x_next) := by
  intro x_next
  obtain ⟨_, hfeas, hcomp, _, hopt⟩ := cubic_strong_duality
    (f := Fin.cons (F₀ x_k) (fun j ↦ F j x_k)) (grad := Fin.cons (∇ F₀ x_k) (fun j ↦ ∇ (F j) x_k))
    (A := Fin.cons (Optimization.hessianMatrix F₀ x_k + M_reg • (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun j ↦ M_q j • (1 : Matrix (Fin n) (Fin n) ℝ)))
    (M := Fin.cons M_p (fun _ ↦ 0)) (x_k := x_k) hMp (Fin.cases hMp.le (fun _ ↦ le_rfl))
    (Fin.cases ((isHermitian_hessianMatrix hF₀).add
      (isHermitian_smul_real Matrix.isHermitian_one M_reg))
      (fun j ↦ isHermitian_smul_real Matrix.isHermitian_one (M_q j))) hD hmax
  have hnext_opt : ∀ y ∈ mtaSubproblemFeasibleSet F 1 M_q x_k,
      mtaObjModel F₀ 2 1 M_p M_reg x_next x_k ≤ mtaObjModel F₀ 2 1 M_p M_reg y x_k := fun y hy ↦ by
    simpa only [Fin.cons_zero, cubicModelTerm_eq_mtaObjModel_two_one hF₀] using hopt y
      (mem_cubicSubproblemFeasibleSet_iff.mpr fun j ↦ by
        simpa only [Fin.cons_succ, cubicModelTerm_eq_mtaConModel_one (hF j)] using
          mem_mtaSubproblemFeasibleSet_iff.mp hy j)
  refine ⟨mem_mtaSubproblemFeasibleSet_iff.mpr fun j ↦ by
      simpa only [Fin.cons_succ, cubicModelTerm_eq_mtaConModel_one (hF j)] using
        mem_cubicSubproblemFeasibleSet_iff.mp hfeas j,
    fun j ↦ by simpa only [Fin.cons_succ, cubicModelTerm_eq_mtaConModel_one (hF j)] using hcomp j,
    hnext_opt, fun hxk ↦ ?_⟩
  rw [isMTADescent_iff, compositeObj_apply]
  have hle := hnext_opt x_k (mem_mtaSubproblemFeasibleSet_iff.mpr fun j ↦ by
    rw [mtaConModel_self]; exact mem_feasibleSet_iff.mp hxk j)
  rw [mtaObjModel_self] at hle; linarith

end SecondOrderMTABridge

end Papers.arxiv_2402_15022
