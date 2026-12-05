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

import PaperLib.NumericalAnalysis.SummationByParts.GaussLobattoSBP
import PaperLib.Topology.FixedPoint.TychonoffBox
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Space-Time Implicit DGSEM: Conservation, Existence, and Entropy Stability

Formalizes Section 4 of `arXiv:2406.14317` (standard Lean axioms only):
- Temporal SBP (`sum_spaceTimeTimeOp_eq`, `sum_entropyVar_mul_spaceTimeTimeOp_ge`) & cell
  conservation (`spaceTime_cellAverage_eq`).
- Lemma 4.1 (`spaceTime_noGV_entropy_ineq`, `spaceTime_noGV_entropy_ineq_global`).
- Theorem 4.2 (`exists_spaceTimeDGSEMSolution_mem_Icc`, `FixedPoint.exists_fixedPt_pi_Icc`).
- Theorem 4.4 & Kružkov (`spaceTimeDGSEMSolution_entropy_ineq`,
  `spaceTimeDGSEMSolution_entropy_ineq_global`, `spaceTimeDGSEMSolution_kruzkov_ineq`,
  `spaceTimeDGSEMSolution_kruzkov_ineq_of_consistent`,
  `spaceTimeDGSEMSolution_kruzkov_ineq_global`).

## Source correspondence
- `article_implicit_DGSEM_scalar_NL_eqn.tex` (`arXiv:2406.14317`):
  `eq:space_time_DGSEM`–`eq:EC_time_flux` (L820–840), cell avg (L848), Lemma 4.1
  `th:ES_stDGSEM_noGV` (L854–875), Theorem 4.2 `th:exist_uniq_sol_stDGSEM_GV` existence
  (L878–915), Theorem 4.4 `th:ES_sol_st_DGSEM` (L974–992), Kružkov remark (L995–998).

## Formalization Notes
See `Papers/arxiv-2406.14317/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2406_14317

open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin
open NumericalAnalysis.FiniteVolume

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)
private abbrev DGField (K : Type*) (p : ℕ) := K → Fin (p + 1) → Fin (p + 1) → ℝ
private abbrev STField (K : Type*) (p q : ℕ) := K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ

/-! ### 1. Temporal Identities and Cell-Average Conservation -/
private lemma sum_sbpBoundary_diag_mul_time {q : ℕ} (hq : 1 ≤ q)
    (G : Fin (q + 1) → Fin (q + 1) → ℝ) :
    ∑ r, ∑ m, sbpBoundaryOp (q + 1) r m * G r m = G (Fin.last q) (Fin.last q) - G 0 0 := by
  simp [sbpBoundaryOp_eq_outer_sub hq, Matrix.vecMulVec_apply, Pi.single_apply, sub_mul,
    Finset.sum_sub_distrib]
private lemma sum_stiffness_time_col {q : ℕ} (hq : 1 ≤ q) (m : Fin (q + 1)) :
    ∑ r : Fin (q + 1), stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) r m =
      (if m = Fin.last q then (1 : ℝ) else 0) - (if m = 0 then 1 else 0) := by
  have hsbp : ∀ r, stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) r m = sbpBoundaryOp
      (q + 1) r m - stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) m r := fun r ↦ by
    have h := congrArg (fun M : Matrix _ _ ℝ ↦ M r m) (gll_sbp_identity hq)
    simp only [Matrix.add_apply, Matrix.transpose_apply] at h; linarith
  simp_rw [hsbp, Finset.sum_sub_distrib, stiffnessMatrix_apply, ← Finset.mul_sum,
    sum_gllDiffMatrix_row, mul_zero, sub_zero]
  simp [sbpBoundaryOp_eq_outer_sub hq, Matrix.vecMulVec_apply, Pi.single_apply,
    Finset.sum_sub_distrib]
private lemma sum_swap_3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, F a b c) = ∑ c : γ, ∑ a : α, ∑ b : β, F a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
private lemma outerTrace_mem_Icc {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p) {m M : ℝ}
    {U : DGField K p} (hU : ∀ κ i j, U κ i j ∈ Set.Icc m M) (κ : K) (e : EdgeSide)
    (k : Fin (p + 1)) : outerTrace mesh U κ e k ∈ Set.Icc m M :=
  outerTrace_def (mesh := mesh) (U := U) (κ := κ) (e := e) (k := k) ▸ hU _ _ _

/-- Discrete conservation of the space-time temporal operator: summing `spaceTimeTimeOp` over all
temporal GLL nodes telescopes to `u (Fin.last q) - uPrev`. -/
theorem sum_spaceTimeTimeOp_eq {q : ℕ} (hq : 1 ≤ q) (uEc : ℝ → ℝ → ℝ) (dn uPrev : ℝ)
    (u : Fin (q + 1) → ℝ)
    (huEc_symm : ∀ r m : Fin (q + 1), uEc (u r) (u m) = uEc (u m) (u r))
    (huEc_cons : ∀ r : Fin (q + 1), uEc (u r) (u r) = u r) :
    ∑ r : Fin (q + 1), spaceTimeTimeOp q uEc dn uPrev u r = u (Fin.last q) - uPrev := by
  simp_rw [spaceTimeTimeOp_def, Finset.sum_add_distrib, gllStiffness_two_mul hq, add_mul,
    Finset.sum_add_distrib]
  rw [sum_skew_eq_zero _ fun r m ↦ by rw [huEc_symm r m]; ring, zero_add,
    sum_sbpBoundary_diag_mul_time hq fun r m ↦ uEc (u r) (u m), huEc_cons, huEc_cons,
    show ∑ r : Fin (q + 1), (if r = 0 then u 0 - uPrev else 0) = u 0 - uPrev by simp,
    show ∑ r, dn * gllRefWeights q r * ∑ m, gllRefWeights q m * (u r - u m) = 0 from by
      simp_rw [Finset.mul_sum]; exact sum_skew_eq_zero _ fun r m ↦ by ring]; ring

/-- Entropy-variable SBP lower bound for the inviscid (`dn = 0`) temporal operator
`spaceTimeTimeOp`:
`∑ r, entropyVar ϑ (u r) * spaceTimeTimeOp q uEc 0 uPrev u r ≥ ϑ (u (Fin.last q)) - ϑ uPrev`. -/
theorem sum_entropyVar_mul_spaceTimeTimeOp_ge {q : ℕ} (hq : 1 ≤ q) {ϑ : ℝ → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (uEc : ℝ → ℝ → ℝ) (uPrev : ℝ) (u : Fin (q + 1) → ℝ)
    (huEc_symm : ∀ r m : Fin (q + 1), uEc (u r) (u m) = uEc (u m) (u r))
    (huEc_cons : ∀ r : Fin (q + 1), uEc (u r) (u r) = u r)
    (huEc_ec : ∀ r m : Fin (q + 1),
      (entropyVar ϑ (u m) - entropyVar ϑ (u r)) * uEc (u r) (u m) =
        ecTimePotential ϑ (u m) - ecTimePotential ϑ (u r)) :
    ϑ (u (Fin.last q)) - ϑ uPrev ≤
      ∑ r : Fin (q + 1), entropyVar ϑ (u r) * spaceTimeTimeOp q uEc 0 uPrev u r := by
  let v := entropyVar ϑ; let ψ := ecTimePotential ϑ
  let Q := stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q)
  have hS : ∑ r, ∑ m, (Q r m - Q m r) * (v (u r) * uEc (u r) (u m)) =
      ψ (u 0) - ψ (u (Fin.last q)) := by
    have hdiff : ∑ r, ∑ m, (Q r m - Q m r) * (v (u r) * uEc (u r) (u m)) =
        (∑ r, ∑ m, Q r m * ψ (u r)) - ∑ r, ∑ m, Q r m * ψ (u m) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun r m ↦ Q m r * (v (u r) * uEc (u r) (u m)))]
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      have h0 := huEc_ec r m; rw [huEc_symm m r]; dsimp only [v, ψ] at h0 ⊢
      linear_combination -Q r m * h0
    rw [hdiff, show ∑ r, ∑ m, Q r m * ψ (u r) = 0 from Finset.sum_eq_zero fun r _ ↦ by
        simp_rw [← Finset.sum_mul, Q, stiffnessMatrix_apply, ← Finset.mul_sum,
          sum_gllDiffMatrix_row, mul_zero, zero_mul],
      show ∑ r, ∑ m, Q r m * ψ (u m) = ψ (u (Fin.last q)) - ψ (u 0) from by
        rw [Finset.sum_comm]; dsimp only [Q]; simp_rw [← Finset.sum_mul,
          sum_stiffness_time_col hq, sub_mul, Finset.sum_sub_distrib]; simp]; ring
  rw [show ∑ r, v (u r) * spaceTimeTimeOp q uEc 0 uPrev u r = (∑ r, ∑ m, 2 * Q r m *
      (v (u r) * uEc (u r) (u m))) + v (u 0) * (u 0 - uPrev) from by
    simp_rw [spaceTimeTimeOp_def, zero_mul, add_zero, mul_add, Finset.mul_sum,
      Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      ring) (by simp)]
  dsimp only [Q] at hS ⊢; simp_rw [gllStiffness_two_mul hq, add_mul, Finset.sum_add_distrib]
  rw [sum_sbpBoundary_diag_mul_time hq, huEc_cons, huEc_cons, hS]
  simp only [ψ, v, ecTimePotential_apply]; have hconv := entropy_sub_ge_mul hϑ (u 0) uPrev
  change entropyVar ϑ (u 0) * (uPrev - u 0) ≤ ϑ uPrev - ϑ (u 0) at hconv; linarith

private lemma jac_pos_of_mesh {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p) (κ : K)
    (i j : Fin (p + 1)) : 0 < mesh.jac κ i j :=
  lt_of_lt_of_le (by positivity [mesh.β_pos, mesh.h_pos]) (mesh.jac_lower κ i j)
private lemma cellVol_pos {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p) (κ : K)
    (i j : Fin (p + 1)) : 0 < gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j :=
  mul_pos (mul_pos (gllRefWeights_pos mesh.hp i) (gllRefWeights_pos mesh.hp j))
    (jac_pos_of_mesh mesh κ i j)
private lemma dgsemCellMeasure_mul_average_sub {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p) (κ : K)
    (A B : DGField K p) : dgsemCellMeasure mesh κ *
      (dgsemCellAverage mesh κ A - dgsemCellAverage mesh κ B) =
      ∑ i, ∑ j, gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j * (A κ i j - B κ i j) := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, dgsemCellAverage_def, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  all_goals field_simp [(dgsemCellMeasure_pos mesh κ).ne']

/-- Discrete element conservation for the space-time DGSEM scheme: summing over all space and time
DOFs in element `κ` gives the exact cell-average conservation identity (L848). -/
theorem spaceTime_cellAverage_eq {K : Type*} {p q : ℕ} (mesh : DGSEMMesh K p) (hq : 1 ≤ q)
    (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uEc : ℝ → ℝ → ℝ) (dt dn : ℝ) (d : K → ℝ)
    (UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ)
    (hSol : IsSpaceTimeDGSEMSolution mesh q f hEc hIf uEc dt dn d UPrev U) (κ : K)
    (hEc_symmX : ∀ r : Fin (q + 1), ∀ i k j : Fin (p + 1),
      hEc (U κ i j r) (U κ k j r) (mesh.nXi κ i k j) =
        hEc (U κ k j r) (U κ i j r) (mesh.nXi κ k i j))
    (hEc_symmY : ∀ r : Fin (q + 1), ∀ i j k : Fin (p + 1),
      hEc (U κ i j r) (U κ i k r) (mesh.nEta κ i j k) =
        hEc (U κ i k r) (U κ i j r) (mesh.nEta κ i k j))
    (hEc_cons : ∀ r : Fin (q + 1), ∀ i j : Fin (p + 1), ∀ n : EuclideanSpace ℝ (Fin 2),
      hEc (U κ i j r) (U κ i j r) n = ⟪f (U κ i j r), n⟫_ℝ)
    (huEc_symm : ∀ i j : Fin (p + 1), ∀ r m : Fin (q + 1),
      uEc (U κ i j r) (U κ i j m) = uEc (U κ i j m) (U κ i j r))
    (huEc_cons : ∀ i j : Fin (p + 1), ∀ r : Fin (q + 1),
      uEc (U κ i j r) (U κ i j r) = U κ i j r) :
    dgsemCellAverage mesh κ (fun κ' i j ↦ U κ' i j (Fin.last q)) =
      dgsemCellAverage mesh κ UPrev -
        (dt / dgsemCellMeasure mesh κ) *
          ∑ r : Fin (q + 1), (gllRefWeights q r / 2) *
            ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
              hIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
                (outerTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k)
                (mesh.faceNormal κ e k) := by
  have hsum : ∑ i, ∑ j, ∑ r, (gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j *
        spaceTimeTimeOp q uEc dn (UPrev κ i j) (U κ i j) r + (gllRefWeights q r * dt / 2) *
        (dgsemResidual mesh f hEc hIf (fun κ' i' j' ↦ U κ' i' j' r) κ i j +
          dgsemGraphViscosity mesh d (fun κ' i' j' ↦ U κ' i' j' r) κ i j)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r _ ↦
      (isSpaceTimeDGSEMSolution_iff mesh q f hEc hIf uEc dt dn d UPrev U).mp hSol κ i j r
  have hT : ∑ i, ∑ j, ∑ r, gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j *
        spaceTimeTimeOp q uEc dn (UPrev κ i j) (U κ i j) r = dgsemCellMeasure mesh κ *
      (dgsemCellAverage mesh κ (fun κ' i j ↦ U κ' i j (Fin.last q)) -
        dgsemCellAverage mesh κ UPrev) := by
    simp_rw [← Finset.mul_sum, sum_spaceTimeTimeOp_eq hq uEc dn _ _ (huEc_symm _ _)
      (huEc_cons _ _)]
    exact (dgsemCellMeasure_mul_average_sub mesh κ
      (fun κ' i j ↦ U κ' i j (Fin.last q)) UPrev).symm
  have hS : ∑ i, ∑ j, ∑ r, (gllRefWeights q r * dt / 2) *
        (dgsemResidual mesh f hEc hIf (fun κ' i' j' ↦ U κ' i' j' r) κ i j +
          dgsemGraphViscosity mesh d (fun κ' i' j' ↦ U κ' i' j' r) κ i j) =
      dt * ∑ r, (gllRefWeights q r / 2) * ∑ e, ∑ k, gllRefWeights p k * mesh.faceJac κ e k *
        hIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
          (outerTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k) (mesh.faceNormal κ e k) := by
    rw [sum_swap_3, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_dgsemGraphViscosity_eq_zero, add_zero]
    rw [sum_dgsemResidual_eq mesh f hEc hIf (fun κ' i' j' ↦ U κ' i' j' r) κ (hEc_symmX r)
      (hEc_symmY r) (hEc_cons r)]; ring
  simp_rw [Finset.sum_add_distrib] at hsum; rw [hT, hS] at hsum
  have hdiv := congrArg (· / dgsemCellMeasure mesh κ) hsum
  rw [zero_div, add_div, mul_div_cancel_left₀ _ (dgsemCellMeasure_pos mesh κ).ne',
    mul_div_right_comm] at hdiv; linarith

/-! ### 2. Unlimited Space-Time EC DGSEM Entropy Inequality (Lemma 4.1) -/

private lemma sum_opp_face_cancel {K : Type*} [Fintype K] {p : ℕ} (mesh : DGSEMMesh K p)
    (g : K → EdgeSide → Fin (p + 1) → ℝ) (hg : ∀ κ e k,
      g (mesh.opp (κ, e, k)).1 (mesh.opp (κ, e, k)).2.1 (mesh.opp (κ, e, k)).2.2 = -g κ e k) :
    ∑ κ : K, ∑ e : EdgeSide, ∑ k : Fin (p + 1), g κ e k = 0 := by
  have hswap : ∑ t : K × EdgeSide × Fin (p + 1), g t.1 t.2.1 t.2.2 =
      ∑ t : K × EdgeSide × Fin (p + 1), -g t.1 t.2.1 t.2.2 := by
    conv_lhs => rw [← Equiv.sum_comp (Function.Involutive.toPerm mesh.opp mesh.opp_involutive)]
    exact Finset.sum_congr rfl fun t _ ↦ hg t.1 t.2.1 t.2.2
  simp only [Finset.sum_neg_distrib, Fintype.sum_prod_type] at hswap; linarith
private lemma spaceTime_global_sum_of_cell_ineq {K : Type*} [Fintype K] {p q : ℕ}
    (mesh : DGSEMMesh K p) (dt : ℝ) (η : ℝ → ℝ) (QIf : ℝ → ℝ → Vec2 → ℝ) (UPrev : DGField K p)
    (U : STField K p q) (hcell : ∀ κ : K, dgsemCellAverage mesh κ (fun κ' i j ↦
      η (U κ' i j (Fin.last q))) ≤ dgsemCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) -
      (dt / dgsemCellMeasure mesh κ) * ∑ r : Fin (q + 1), (gllRefWeights q r / 2) *
        ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
          QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
            (outerTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k) (mesh.faceNormal κ e k))
    (hcons : ∀ κ e k (r : Fin (q + 1)), QIf (outerTrace mesh (fun κ' i' j' ↦ U κ' i' j' r)
      κ e k) (U κ (edgeNode p e k).1 (edgeNode p e k).2 r) (-mesh.faceNormal κ e k) =
      -QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
        (outerTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k) (mesh.faceNormal κ e k)) :
    ∑ κ : K, dgsemCellMeasure mesh κ * dgsemCellAverage mesh κ (fun κ' i j ↦
      η (U κ' i j (Fin.last q))) ≤ ∑ κ : K, dgsemCellMeasure mesh κ *
      dgsemCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) := by
  have hsum := Finset.sum_le_sum fun κ (_ : κ ∈ Finset.univ) ↦ by
    have hv := dgsemCellMeasure_pos mesh κ; have h := mul_le_mul_of_nonneg_left (hcell κ) hv.le
    rwa [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hv.ne'] at h
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hzero : ∑ κ : K, ∑ r : Fin (q + 1), (gllRefWeights q r / 2) *
      ∑ e, ∑ k, gllRefWeights p k * mesh.faceJac κ e k *
        QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
          (outerTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k) (mesh.faceNormal κ e k) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun r _ ↦ ?_; rw [← Finset.mul_sum]
    rw [sum_opp_face_cancel mesh _ fun κ e k ↦ by
      let t := mesh.opp (κ, e, k)
      have ho : outerTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) t.1 t.2.1 t.2.2 =
          U κ (edgeNode p e k).1 (edgeNode p e k).2 r := by
        rw [outerTrace_def]; exact congrArg (fun s : K × EdgeSide × Fin (p + 1) ↦
          U s.1 (edgeNode p s.2.1 s.2.2).1 (edgeNode p s.2.1 s.2.2).2 r) (mesh.opp_involutive _)
      have h1 : U t.1 (edgeNode p t.2.1 t.2.2).1 (edgeNode p t.2.1 t.2.2).2 r =
          outerTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k :=
        (outerTrace_def mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k).symm
      rw [mesh.opp_weight, mesh.opp_faceJac, mesh.opp_faceNormal, ho, h1, hcons κ e k r]; ring,
      mul_zero]
  rwa [hzero, mul_zero, sub_zero] at hsum

/-- **Lemma 4.1 (`th:ES_stDGSEM_noGV`)**: without artificial viscosity (`d = 0`, `dn = 0`), the
space-time DGSEM with EC spatial and temporal fluxes for `(ϑ, g)` satisfies the discrete cellwise
entropy inequality for `ϑ` with numerical entropy flux `ecNumEntropyFlux ϑ f hIf`. -/
theorem spaceTime_noGV_entropy_ineq {K : Type*} {p q : ℕ} (mesh : DGSEMMesh K p) (hq : 1 ≤ q)
    {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {m M L₁ L₂ dt : ℝ} (hdt : 0 ≤ dt) (hf : Continuous f)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    {UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    {U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ}
    (hU : ∀ κ' : K, ∀ i j : Fin (p + 1), ∀ r : Fin (q + 1), U κ' i j r ∈ Set.Icc m M)
    (hSol : IsSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ) dt 0 (fun _ ↦ 0)
      UPrev U) (κ : K) :
    dgsemCellAverage mesh κ (fun κ' i j ↦ ϑ (U κ' i j (Fin.last q))) ≤
      dgsemCellAverage mesh κ (fun κ' i j ↦ ϑ (UPrev κ' i j)) -
        (dt / dgsemCellMeasure mesh κ) *
          ∑ r : Fin (q + 1), (gllRefWeights q r / 2) *
            ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
              ecNumEntropyFlux ϑ f hIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
                (outerTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k)
                (mesh.faceNormal κ e k) := by
  let res r i j := dgsemResidual mesh f (ecFlux ϑ f) hIf (fun κ' i' j' ↦ U κ' i' j' r) κ i j
  have hsum : ∑ i, ∑ j, ∑ r, (entropyVar ϑ (U κ i j r) * (gllRefWeights p i * gllRefWeights p j *
        mesh.jac κ i j * spaceTimeTimeOp q (ecTimeFlux ϑ) 0 (UPrev κ i j) (U κ i j) r) +
      entropyVar ϑ (U κ i j r) * ((gllRefWeights q r * dt / 2) * res r i j)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r _ ↦ by
      have h0 := (isSpaceTimeDGSEMSolution_iff mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ) dt 0
        (fun _ ↦ 0) UPrev U).mp hSol κ i j r
      simp only [dgsemGraphViscosity_def, zero_mul, add_zero] at h0
      linear_combination entropyVar ϑ (U κ i j r) * h0
  have hT_ge : dgsemCellMeasure mesh κ * (dgsemCellAverage mesh κ (fun κ' i j ↦
      ϑ (U κ' i j (Fin.last q))) - dgsemCellAverage mesh κ (fun κ' i j ↦ ϑ (UPrev κ' i j))) ≤
      ∑ i, ∑ j, ∑ r, entropyVar ϑ (U κ i j r) * (gllRefWeights p i * gllRefWeights p j *
        mesh.jac κ i j * spaceTimeTimeOp q (ecTimeFlux ϑ) 0 (UPrev κ i j) (U κ i j) r) := by
    rw [dgsemCellMeasure_mul_average_sub]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hle := mul_le_mul_of_nonneg_left (sum_entropyVar_mul_spaceTimeTimeOp_ge hq hϑ
      (ecTimeFlux ϑ) (UPrev κ i j) (U κ i j) (fun _ _ ↦ ecTimeFlux_symm ϑ _ _)
      (fun _ ↦ ecTimeFlux_self hϑ _) (fun _ _ ↦ ecTimeFlux_ec hϑ _ _)) (cellVol_pos mesh κ i j).le
    rw [Finset.mul_sum] at hle; exact hle.trans_eq (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hS_ge : dt * ∑ r, (gllRefWeights q r / 2) * ∑ e, ∑ k, gllRefWeights p k *
        mesh.faceJac κ e k * ecNumEntropyFlux ϑ f hIf
          (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
          (outerTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k) (mesh.faceNormal κ e k) ≤
      ∑ i, ∑ j, ∑ r, entropyVar ϑ (U κ i j r) * ((gllRefWeights q r * dt / 2) * res r i j) := by
    rw [sum_swap_3, show ∑ r, ∑ i, ∑ j, entropyVar ϑ (U κ i j r) * ((gllRefWeights q r * dt / 2) *
        res r i j) = dt * ∑ r, (gllRefWeights q r / 2) * ∑ i, ∑ j, entropyVar ϑ (U κ i j r) *
        res r i j from by
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_
      (div_nonneg (gllRefWeights_pos hq r).le zero_le_two)) hdt
    rw [sum_entropyVar_mul_dgsemResidual_eq mesh f (ecFlux ϑ f) hIf (fun κ' i' j' ↦ U κ' i' j' r)
      κ (entropyVar ϑ) (fluxPotential ϑ f)
      (fun i k j ↦ by rw [mesh.nXi_symm κ i k j, ecFlux_symm])
      (fun i j k ↦ by rw [mesh.nEta_symm κ i j k, ecFlux_symm]) (fun _ _ _ ↦ ecFlux_self hϑ _ _ _)
      (fun _ _ _ ↦ ecFlux_eq_fluxPotential_sub hϑ hf _ _ _)
      (fun _ _ _ ↦ ecFlux_eq_fluxPotential_sub hϑ hf _ _ _)]
    refine Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (gllRefWeights_pos mesh.hp k).le (mesh.faceJac_pos κ e k).le)
    have hbd := ecNumEntropyFlux_sub_canonEntropyFlux_le hϑ hf hMono (mesh.faceNormal_norm κ e k)
      (hU κ (edgeNode p e k).1 (edgeNode p e k).2 r)
      (outerTrace_mem_Icc mesh (fun κ' i j ↦ hU κ' i j r) κ e k)
    simp only [canonEntropyFlux_apply, inner_sub_left, real_inner_smul_left] at hbd; linarith
  simp_rw [Finset.sum_add_distrib] at hsum; have hvol := dgsemCellMeasure_pos mesh κ
  refine (mul_le_mul_iff_of_pos_left hvol).mp ?_
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hvol.ne']; linarith

/-- Global discrete entropy stability for the unlimited space-time EC DGSEM on any finite
watertight mesh `[Fintype K]`. -/
theorem spaceTime_noGV_entropy_ineq_global {K : Type*} [Fintype K] {p q : ℕ}
    (mesh : DGSEMMesh K p) (hq : 1 ≤ q) {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {m M L₁ L₂ dt : ℝ} (hdt : 0 ≤ dt) (hf : Continuous f)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    {UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    {U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ}
    (hU : ∀ κ' : K, ∀ i j : Fin (p + 1), ∀ r : Fin (q + 1), U κ' i j r ∈ Set.Icc m M)
    (hSol : IsSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ) dt 0 (fun _ ↦ 0)
      UPrev U) :
    ∑ κ : K, dgsemCellMeasure mesh κ *
        dgsemCellAverage mesh κ (fun κ' i j ↦ ϑ (U κ' i j (Fin.last q))) ≤
      ∑ κ : K, dgsemCellMeasure mesh κ *
        dgsemCellAverage mesh κ (fun κ' i j ↦ ϑ (UPrev κ' i j)) :=
  spaceTime_global_sum_of_cell_ineq mesh dt ϑ (ecNumEntropyFlux ϑ f hIf) UPrev U
    (spaceTime_noGV_entropy_ineq mesh hq hϑ hdt hf hMono hU hSol) fun κ e k r ↦
      ecNumEntropyFlux_conservative hMono (mesh.faceNormal_norm κ e k) (hU _ _ _ r)
        (outerTrace_mem_Icc mesh (fun κ' i j ↦ hU κ' i j r) κ e k)

/-! ### 3. Smooth Fixed-Point Formulation, Existence (Theorem 4.2), and Stability (Theorem 4.4) -/

private lemma entropyVar_sub_eq_deriv2_mul_Icc {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {m M a b : ℝ} (ha : a ∈ Set.Icc m M) (hb : b ∈ Set.Icc m M) (hne : a ≠ b) :
    ∃ c ∈ Set.Icc m M, entropyVar ϑ a - entropyVar ϑ b = deriv (deriv ϑ) c * (a - b) := by
  wlog hlt : b < a generalizing a b
  · exact let ⟨c, hc, h⟩ := this hb ha hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne)
      ⟨c, hc, by linarith⟩
  obtain ⟨c, ho, hs⟩ := exists_hasDerivAt_eq_slope (entropyVar ϑ) (deriv (deriv ϑ)) hlt
    (continuous_entropyVar hϑ).continuousOn fun x _ ↦ hasDerivAt_entropyVar hϑ x
  exact ⟨c, ⟨hb.1.trans ho.1.le, ho.2.le.trans ha.2⟩,
    by rw [hs, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]⟩
private lemma exists_betaEC_lower_bound {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) {m M : ℝ}
    (hmM : m ≤ M) : ∃ βMin : ℝ, 0 < βMin ∧ βMin ≤ 1 / 4 ∧
      ∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M, βMin ≤ betaEC ϑ uL uR := by
  have hϑ2 := ((isStrictConvexEntropy_iff ϑ).mp hϑ).2
  obtain ⟨xmax, _, hxmax⟩ := isCompact_Icc.exists_isMaxOn ⟨m, left_mem_Icc.mpr hmM⟩
    (continuous_deriv2_entropy hϑ).continuousOn
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn ⟨m, left_mem_Icc.mpr hmM⟩
    (continuous_deriv2_entropy hϑ).continuousOn
  set cMax := deriv (deriv ϑ) xmax; set cMin := deriv (deriv ϑ) xmin
  have hcMin_pos : 0 < cMin := hϑ2 xmin
  have hcMax_pos : 0 < cMax := hcMin_pos.trans_le (hxmax hxmin_mem)
  have hβ_le : cMin / (4 * cMax) ≤ 1 / 4 := (div_le_iff₀ (by positivity)).mpr
    (by linarith [show cMin ≤ cMax from hxmax hxmin_mem])
  refine ⟨cMin / (4 * cMax), by positivity, hβ_le, fun uL huL uR huR ↦ ?_⟩
  by_cases heq : uL = uR; · subst heq; rw [betaEC_self]; exact hβ_le
  rw [betaEC_def, ite_eq_right_iff.mpr fun h ↦ absurd h heq]
  let wFn : ℝ → ℝ := fun θ ↦ entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) 1, θ * (cMin / cMax) ≤ (wFn θ - uL) / (uR - uL) := by
    intro θ hθ; rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
    · dsimp only [wFn]; simp only [zero_mul, sub_zero, one_mul, zero_add,
        entropyInv_entropyVar hϑ, sub_self, zero_div, le_refl]
    have hw_v : entropyVar ϑ (wFn θ) - entropyVar ϑ uL = θ * (entropyVar ϑ uR -
        entropyVar ϑ uL) := by dsimp only [wFn]; rw [entropyVar_entropyInv_convexComb
      (uL := uL) (uR := uR) hϑ hθ]; ring
    have hw_ne : wFn θ ≠ uL := fun h ↦ absurd hw_v.symm (by
      rw [h, sub_self]; exact mul_ne_zero hθ_pos.ne'
        (sub_ne_zero.mpr ((strictMono_entropyVar hϑ).injective.ne (Ne.symm heq))))
    obtain ⟨c1, hc1_m, hc1_e⟩ := entropyVar_sub_eq_deriv2_mul_Icc hϑ huR huL (Ne.symm heq)
    obtain ⟨c2, hc2_m, hc2_e⟩ := entropyVar_sub_eq_deriv2_mul_Icc hϑ
      (Set.uIcc_subset_Icc huL huR (entropyInv_mem_uIcc hϑ hθ)) huL hw_ne
    rw [show (wFn θ - uL) / (uR - uL) = θ * (deriv (deriv ϑ) c1 / deriv (deriv ϑ) c2) by
      rw [hc1_e, hc2_e] at hw_v
      field_simp [sub_ne_zero.mpr (Ne.symm heq), (hϑ2 c2).ne'] at hw_v ⊢; linarith]
    exact mul_le_mul_of_nonneg_left
      (div_le_div₀ (hϑ2 c1).le (hxmin hc1_m) (hϑ2 c2) (hxmax hc2_m)) hθ.1
  have hint_lin := (continuous_id.mul_const (cMin / cMax)).intervalIntegrable (μ := volume) 0 1
  have hint := intervalIntegral.integral_mono_on zero_le_one hint_lin
    ((((continuousOn_entropyInv_comp hϑ uL uR).sub continuousOn_const).div_const
      _).intervalIntegrable_of_Icc zero_le_one) hpt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ x * x / 2 * (cMin / cMax)) (fun x _ ↦ (((hasDerivAt_id x).mul
      (hasDerivAt_id x)).div_const 2 |>.mul_const _).congr_deriv (by dsimp; ring))
    hint_lin] at hint
  simp only [Pi.sub_apply, one_mul, zero_mul, zero_div, sub_zero] at hint
  exact (mul_le_mul_of_nonneg_left hint (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq' (by ring)
private lemma continuousOn_hIf_of_mono {f : ℝ → Vec2} {m M L₁ L₂ : ℝ} {hIf : ℝ → ℝ → Vec2 → ℝ}
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) {n : Vec2} (hn : ‖n‖ = 1) :
    ContinuousOn (fun x : ℝ × ℝ ↦ hIf x.1 x.2 n) (Set.Icc m M ×ˢ Set.Icc m M) := by
  have hS := hMono.toScalar hn; rw [Metric.continuousOn_iff]; intro x hx ε hε
  have hL : 0 < L₁ + L₂ + 1 := by linarith [hS.nonneg_left, hS.nonneg_right]
  refine ⟨ε / (L₁ + L₂ + 1), div_pos hε hL, fun {y} hy hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
  have htri := (abs_sub_le (hIf y.1 y.2 n) (hIf x.1 y.2 n) (hIf x.1 x.2 n)).trans
    (add_le_add (hS.lip_left hy.1 hx.1 hy.2) (hS.lip_right hx.1 hy.2 hx.2))
  have hlt := (mul_lt_mul_of_pos_right (lt_add_one (L₁ + L₂)) (div_pos hε hL)).trans_eq
    (mul_div_cancel₀ ε hL.ne')
  rw [Real.dist_eq]; nlinarith [hS.nonneg_left, hS.nonneg_right, hdist.1, hdist.2]
private lemma maxOffDiagDiffRatio_pos {p : ℕ} (hp : 1 ≤ p) : 0 < maxOffDiagDiffRatio p := by
  have hSBP := congrArg (fun M : Matrix _ _ ℝ ↦ M 0 0) (gll_sbp_identity hp)
  simp only [Matrix.add_apply, Matrix.transpose_apply, stiffnessMatrix_apply,
    sbpBoundaryOp_apply_of_two_le (by omega : 2 ≤ p + 1)] at hSBP
  have hex : ∃ l : Fin (p + 1), l ≠ 0 ∧ gllDiffMatrix p 0 l ≠ 0 := by
    by_contra hnone; push Not at hnone
    have h00 : gllDiffMatrix p 0 0 = 0 := (Finset.sum_eq_single 0 (fun l _ hl ↦ hnone l hl)
      (fun h ↦ absurd (Finset.mem_univ 0) h)).symm.trans (sum_gllDiffMatrix_row p 0)
    rw [h00] at hSBP; simp at hSBP
  obtain ⟨l, hl0, hDl⟩ := hex; exact (div_pos (abs_pos.mpr hDl)
    (gllRefWeights_pos hp l)).trans_le (div_le_maxOffDiagDiffRatio hp hl0.symm)
private lemma sgn_smul_props (D : ℝ) {n : Vec2} (hn : n ≠ 0) :
    let s : ℝ := if 0 ≤ D then 1 else -1; s * |D| = D ∧ s • n ≠ 0 ∧ ‖s • n‖ = ‖n‖ := by
  have hs : (if 0 ≤ D then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
  refine ⟨by split_ifs with h <;> [rw [one_mul, abs_of_nonneg h];
      rw [neg_one_mul, abs_of_neg (not_le.mp h), neg_neg]],
    smul_ne_zero hs hn, by rw [norm_smul, Real.norm_eq_abs]; split_ifs <;> simp⟩
private noncomputable def stCoeffT (q : ℕ) (dn : ℝ) (r k : Fin (q + 1)) : ℝ :=
  if k = r then 0 else gllRefWeights q r * (dn * gllRefWeights q k + 2 * |gllDiffMatrix q r k|)
private noncomputable def stDirCoeff (pref dk ωk βMin nNorm : ℝ) : ℝ :=
  pref * (dk * ωk * nNorm / (2 * βMin))
private noncomputable def stDirFrac (ϑ : ℝ → ℝ) (dk ωk nNorm D u uk : ℝ) : ℝ :=
  if dk = 0 then 0 else if D = 0 then (dk * ωk / 2) * nNorm
  else dk * ωk * nNorm / (2 * betaEC ϑ u uk)
private noncomputable def stDirWeight (ϑ : ℝ → ℝ) (pref dk ωk nNorm D βMin u uk : ℝ) : Bool → ℝ
  | false => stDirCoeff pref dk ωk βMin nNorm - pref * stDirFrac ϑ dk ωk nNorm D u uk
  | true => pref * stDirFrac ϑ dk ωk nNorm D u uk
private noncomputable def stDirPt (ϑ : ℝ → ℝ) (f : ℝ → Vec2) (dk ωk D u uk : ℝ) (n : Vec2) : ℝ :=
  if dk = 0 then u else if D = 0 then uk
  else calU ϑ f u uk ((if 0 ≤ D then (1 : ℝ) else -1) • n) ((dk * ωk) / (8 * betaEC ϑ u uk * |D|))
private noncomputable def stDirRes (ϑ : ℝ → ℝ) (f : ℝ → Vec2) (pref dk ωk βMin D : ℝ) (n : Vec2)
    (u uk : ℝ) : ℝ :=
  stDirCoeff pref dk ωk βMin ‖n‖ * u -
    pref * (2 * D * (ecFlux ϑ f u uk n - ⟪f u, n⟫_ℝ) + (dk * ωk / 2) * ‖n‖ * (u - uk))
private noncomputable def stCoeffB {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p) (αIf : ℝ) (q : ℕ)
    (dt : ℝ) (κ : K) (i j : Fin (p + 1)) (r : Fin (q + 1)) (e : EdgeSide)
    (k : Fin (p + 1)) : ℝ := if (i, j) = edgeNode p e k then
  (gllRefWeights q r * dt / (2 * gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j)) *
    (2 * αIf * gllRefWeights p k * mesh.faceJac κ e k) else 0
private noncomputable def stDenom {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p) (βMin αIf : ℝ)
    (q : ℕ) (dt dn : ℝ) (d : K → ℝ) (κ : K) (i j : Fin (p + 1)) (r : Fin (q + 1)) : ℝ :=
  let pref := gllRefWeights q r * dt / (2 * mesh.jac κ i j)
  (if r = 0 then (1 : ℝ) else 0) + 1 + (∑ m : Fin (q + 1), stCoeffT q dn r m) +
    (∑ k, if k = i then 0 else stDirCoeff pref (d κ) (gllRefWeights p k) βMin
      ‖mesh.nXi κ i k j‖) +
    (∑ k, if k = j then 0 else stDirCoeff pref (d κ) (gllRefWeights p k) βMin
      ‖mesh.nEta κ i j k‖) +
    (∑ e : EdgeSide, ∑ k : Fin (p + 1), stCoeffB mesh αIf q dt κ i j r e k)
private noncomputable def stStepOp {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p) (ϑ : ℝ → ℝ)
    (f : ℝ → Vec2) (hIf : ℝ → ℝ → Vec2 → ℝ) (βMin αIf : ℝ) (q : ℕ) (dt dn : ℝ) (d : K → ℝ)
    (UPrev : DGField K p) (U : STField K p q) (κ : K) (i j : Fin (p + 1))
    (r : Fin (q + 1)) : ℝ :=
  let u := U κ i j r; let pref := gllRefWeights q r * dt / (2 * mesh.jac κ i j)
  ((if r = 0 then UPrev κ i j else 0) + u + (∑ m, if m = r then 0 else stCoeffT q dn r m * u -
      gllRefWeights q r * (dn * gllRefWeights q m * (u - U κ i j m) + 2 * gllDiffMatrix q r m *
        (ecTimeFlux ϑ u (U κ i j m) - u))) +
    (∑ k, if k = i then 0 else stDirRes ϑ f pref (d κ) (gllRefWeights p k) βMin
      (gllDiffMatrix p i k) (mesh.nXi κ i k j) u (U κ k j r)) +
    (∑ k, if k = j then 0 else stDirRes ϑ f pref (d κ) (gllRefWeights p k) βMin
      (gllDiffMatrix p j k) (mesh.nEta κ i j k) u (U κ i k r)) +
    (∑ e, ∑ k, if (i, j) = edgeNode p e k then stCoeffB mesh αIf q dt κ i j r e k *
      threePointStep hIf u u (outerTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k)
        (mesh.faceNormal κ e k) αIf else 0)) / stDenom mesh βMin αIf q dt dn d κ i j r
private lemma stCoeff_nonneg {K : Type*} {p q : ℕ} (mesh : DGSEMMesh K p) (hq : 1 ≤ q)
    {βMin αIf dt dn : ℝ} (hβ : 0 < βMin) (hα : 0 < αIf) (hdt : 0 ≤ dt) (hdn : 0 ≤ dn)
    {d : K → ℝ} (hd : ∀ κ, 0 ≤ d κ) (κ : K) (i j : Fin (p + 1)) (r : Fin (q + 1)) :
    (∀ m, 0 ≤ stCoeffT q dn r m) ∧ (∀ e k, 0 ≤ stCoeffB mesh αIf q dt κ i j r e k) ∧
      1 ≤ stDenom mesh βMin αIf q dt dn d κ i j r := by
  have hjac := jac_pos_of_mesh mesh κ i j; have hwr := (gllRefWeights_pos hq r).le
  have hwi := (gllRefWeights_pos mesh.hp i).le; have hwj := (gllRefWeights_pos mesh.hp j).le
  have hT : ∀ m, 0 ≤ stCoeffT q dn r m := fun m ↦ by
    dsimp only [stCoeffT]; split_ifs <;> positivity [hwr, (gllRefWeights_pos hq m).le]
  have hB : ∀ e k, 0 ≤ stCoeffB mesh αIf q dt κ i j r e k := fun e k ↦ by
    dsimp only [stCoeffB]; split_ifs <;> positivity [hwr, hdt, hwi, hwj,
      (gllRefWeights_pos mesh.hp k).le, (mesh.faceJac_pos κ e k).le]
  refine ⟨hT, hB, ?_⟩; dsimp only [stDenom]
  have hr0 : (0 : ℝ) ≤ if r = 0 then 1 else 0 := by split_ifs <;> norm_num
  have hdir : ∀ (idx₀ : Fin (p + 1)) (n : Fin (p + 1) → Vec2), 0 ≤ ∑ k, if k = idx₀ then 0 else
      stDirCoeff (gllRefWeights q r * dt / (2 * mesh.jac κ i j)) (d κ) (gllRefWeights p k) βMin
        ‖n k‖ := fun _ n ↦ Finset.sum_nonneg fun k _ ↦ by
    dsimp only [stDirCoeff]; split_ifs <;> positivity [hd κ, (gllRefWeights_pos mesh.hp k).le]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun m _ ↦ hT m, hdir i (mesh.nXi κ i · j),
    hdir j (mesh.nEta κ i j), Finset.sum_nonneg (s := Finset.univ) fun e _ ↦
      Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ hB e k]
private lemma stDir_diff_scaled {p : ℕ} (ϑ : ℝ → ℝ) (hϑ : IsStrictConvexEntropy ϑ) (f : ℝ → Vec2)
    (βMin ωr dt dk ωi ωj jacκ : ℝ) (hwi : ωi ≠ 0) (hwj : ωj ≠ 0) (hjac : jacκ ≠ 0)
    (idx₀ : Fin (p + 1)) (D : Fin (p + 1) → ℝ) (n : Fin (p + 1) → Vec2) (uSeq : Fin (p + 1) → ℝ) :
    (∑ k, if k = idx₀ then 0 else stDirCoeff (ωr * dt / (2 * jacκ)) dk (gllRefWeights p k)
        βMin ‖n k‖) * uSeq idx₀ - (∑ k, if k = idx₀ then 0 else stDirRes ϑ f
        (ωr * dt / (2 * jacκ)) dk (gllRefWeights p k) βMin (D k) (n k) (uSeq idx₀) (uSeq k)) =
      (ωr * dt / 2) * ((ωi * ωj * jacκ)⁻¹ *
        (2 * (ωj * ∑ k, (ωi * D k) * ecFlux ϑ f (uSeq idx₀) (uSeq k) (n k)) +
          dk * ωi * ωj * ∑ k, (gllRefWeights p k / 2) * ‖n k‖ * (uSeq idx₀ - uSeq k))) -
        (ωr * dt / jacκ) * ∑ k, D k * ⟪f (uSeq idx₀), n k⟫_ℝ := by
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  trans ∑ k, ((ωr * dt / 2) * ((ωi * ωj * jacκ)⁻¹ *
      (2 * (ωj * ((ωi * D k) * ecFlux ϑ f (uSeq idx₀) (uSeq k) (n k))) +
        dk * ωi * ωj * ((gllRefWeights p k / 2) * ‖n k‖ * (uSeq idx₀ - uSeq k)))) -
      (ωr * dt / jacκ) * (D k * ⟪f (uSeq idx₀), n k⟫_ℝ))
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [stDirRes]; split_ifs with hk
    · simp only [hk, sub_self, mul_zero, add_zero, zero_mul]
      rw [ecFlux_self hϑ]; field_simp [hwi, hwj, hjac]; ring
    · field_simp [hwi, hwj, hjac]; ring
  · simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
private lemma stStepOp_fixedPt_iff {K : Type*} {p q : ℕ} (mesh : DGSEMMesh K p) (hq : 1 ≤ q)
    {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) {f : ℝ → Vec2} {hIf : ℝ → ℝ → Vec2 → ℝ}
    {m M L₁ L₂ βMin αIf dt dn : ℝ} (hβ : 0 < βMin) (hα : 0 < αIf) (hdt : 0 ≤ dt) (hdn : 0 ≤ dn)
    {d : K → ℝ} (hd : ∀ κ, 0 ≤ d κ) (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (UPrev : DGField K p) (U : STField K p q) (hU : ∀ κ i j r, U κ i j r ∈ Set.Icc m M) :
    (∀ κ i j r, stStepOp mesh ϑ f hIf βMin αIf q dt dn d UPrev U κ i j r = U κ i j r) ↔
      IsSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ) dt dn d UPrev U := by
  rw [isSpaceTimeDGSEMSolution_iff]; refine forall₄_congr fun κ i j r ↦ ?_
  have hden := zero_lt_one.trans_le (stCoeff_nonneg mesh hq hβ hα hdt hdn hd κ i j r).2.2
  have hvol := (cellVol_pos mesh κ i j).ne'; have hwi := (gllRefWeights_pos mesh.hp i).ne'
  have hwj := (gllRefWeights_pos mesh.hp j).ne'; have hjac := (jac_pos_of_mesh mesh κ i j).ne'
  have hT_diff : (if r = 0 then (1 : ℝ) else 0) * U κ i j r + (∑ k, stCoeffT q dn r k) *
        U κ i j r - ((if r = 0 then UPrev κ i j else 0) + ∑ k, if k = r then 0 else
          stCoeffT q dn r k * U κ i j r - gllRefWeights q r * (dn * gllRefWeights q k *
            (U κ i j r - U κ i j k) + 2 * gllDiffMatrix q r k *
            (ecTimeFlux ϑ (U κ i j r) (U κ i j k) - U κ i j r))) =
      spaceTimeTimeOp q (ecTimeFlux ϑ) dn (UPrev κ i j) (U κ i j) r := by
    let Q := stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q)
    have hD0 : ∑ k, 2 * Q r k * U κ i j r = 0 := by simp_rw [← Finset.sum_mul, Q,
      stiffnessMatrix_apply, ← mul_assoc, ← Finset.mul_sum, sum_gllDiffMatrix_row, mul_zero,
      zero_mul]
    have hT_sum : (∑ k, stCoeffT q dn r k) * U κ i j r - ∑ k, (if k = r then 0 else
          stCoeffT q dn r k * U κ i j r - gllRefWeights q r * (dn * gllRefWeights q k *
            (U κ i j r - U κ i j k) + 2 * gllDiffMatrix q r k *
            (ecTimeFlux ϑ (U κ i j r) (U κ i j k) - U κ i j r))) =
        (∑ k, 2 * Q r k * ecTimeFlux ϑ (U κ i j r) (U κ i j k)) +
          dn * gllRefWeights q r * ∑ k, gllRefWeights q k * (U κ i j r - U κ i j k) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      trans ∑ k, (2 * Q r k * (ecTimeFlux ϑ (U κ i j r) (U κ i j k) - U κ i j r) +
          dn * gllRefWeights q r * (gllRefWeights q k * (U κ i j r - U κ i j k)))
      · refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [stCoeffT, Q]
        rw [stiffnessMatrix_apply]; split_ifs with hkr
        · simp only [hkr, sub_self, mul_zero, add_zero]; rw [ecTimeFlux_self hϑ]; ring
        · ring
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp_rw [mul_sub, Finset.sum_sub_distrib]; rw [hD0, sub_zero]
    dsimp only [Q] at hT_sum; rw [spaceTimeTimeOp_def]
    split_ifs with hr <;> [simp [hr] at hT_sum ⊢; skip] <;> linarith
  have hX := stDir_diff_scaled ϑ hϑ f βMin (gllRefWeights q r) dt (d κ) (gllRefWeights p i)
    (gllRefWeights p j) (mesh.jac κ i j) hwi hwj hjac i (gllDiffMatrix p i)
    (mesh.nXi κ i · j) (U κ · j r)
  have hY := stDir_diff_scaled ϑ hϑ f βMin (gllRefWeights q r) dt (d κ) (gllRefWeights p j)
    (gllRefWeights p i) (mesh.jac κ i j) hwj hwi hjac j (gllDiffMatrix p j)
    (mesh.nEta κ i j) (U κ i · r); rw [mul_comm (gllRefWeights p j) (gllRefWeights p i)] at hY
  have hB : (∑ e, ∑ k, stCoeffB mesh αIf q dt κ i j r e k) * U κ i j r - (∑ e, ∑ k, if (i, j) =
        edgeNode p e k then stCoeffB mesh αIf q dt κ i j r e k * threePointStep hIf (U κ i j r)
        (U κ i j r) (outerTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k) (mesh.faceNormal κ e k)
        αIf else 0) = (gllRefWeights q r * dt / 2) * (gllRefWeights p i * gllRefWeights p j *
        mesh.jac κ i j)⁻¹ * ∑ e, ∑ k, if (i, j) = edgeNode p e k then gllRefWeights p k *
        mesh.faceJac κ e k * (hIf (U κ i j r) (outerTrace mesh (fun κ' i' j' ↦ U κ' i' j' r)
          κ e k) (mesh.faceNormal κ e k) - ⟪f (U κ i j r), mesh.faceNormal κ e k⟫_ℝ) else 0 := by
    simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [stCoeffB]; split_ifs with hij <;> [skip; ring]
    rw [threePointStep_apply, (hMono.toScalar (mesh.faceNormal_norm κ e k)).consistent
      (hU κ i j r)]; field_simp [hwi, hwj, hjac, hα.ne']; ring
  have hMet := congrArg (fun v ↦ ⟪f (U κ i j r), v⟫_ℝ) (mesh.metric_id κ i j)
  simp only [inner_add_right, inner_zero_right, inner_sum, inner_smul_right] at hMet
  dsimp only [stStepOp]; rw [div_eq_iff hden.ne', eq_comm, ← sub_eq_zero, mul_comm (U κ i j r)]
  rw [show stDenom mesh βMin αIf q dt dn d κ i j r * U κ i j r - _ =
      (gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j)⁻¹ *
        (gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j * spaceTimeTimeOp q
          (ecTimeFlux ϑ) dn (UPrev κ i j) (U κ i j) r + (gllRefWeights q r * dt / 2) *
          (dgsemResidual mesh f (ecFlux ϑ f) hIf (fun κ' i' j' ↦ U κ' i' j' r) κ i j +
            dgsemGraphViscosity mesh d (fun κ' i' j' ↦ U κ' i' j' r) κ i j)) from by
    dsimp only [stDenom] at hT_diff hX hY ⊢; rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hvol,
      one_mul, mul_left_comm _ (gllRefWeights q r * dt / 2), dgsemResidual_def,
      dgsemGraphViscosity_def, Finset.sum_add_distrib, mul_add]; simp only [stiffnessMatrix_apply]
    linear_combination hT_diff + hX + hY + hB - (gllRefWeights q r * dt / mesh.jac κ i j) * hMet]
  exact mul_eq_zero.trans (or_iff_right (inv_ne_zero hvol))
private abbrev STTerm (p q : ℕ) := Unit ⊕ Unit ⊕ (Fin (q + 1) × Bool) ⊕
  (Fin (p + 1) × Bool) ⊕ (Fin (p + 1) × Bool) ⊕ (EdgeSide × Fin (p + 1))
private lemma sum_stTerm {p q : ℕ} (F : STTerm p q → ℝ) :
    ∑ t : STTerm p q, F t = F (.inl ()) + F (.inr (.inl ())) +
      (∑ k, (F (.inr (.inr (.inl (k, true)))) + F (.inr (.inr (.inl (k, false)))))) +
      (∑ k, (F (.inr (.inr (.inr (.inl (k, true))))) +
        F (.inr (.inr (.inr (.inl (k, false))))))) +
      (∑ k, (F (.inr (.inr (.inr (.inr (.inl (k, true)))))) +
        F (.inr (.inr (.inr (.inr (.inl (k, false)))))))) +
      (∑ e, ∑ k, F (.inr (.inr (.inr (.inr (.inr (e, k))))))) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_bool]
  ring
private noncomputable def stWeight {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p) (ϑ : ℝ → ℝ)
    (βMin αIf : ℝ) (q : ℕ) (dt dn : ℝ) (d : K → ℝ) (U : STField K p q) (κ : K)
    (i j : Fin (p + 1)) (r : Fin (q + 1)) : STTerm p q → ℝ
  | .inl () => if r = 0 then 1 else 0
  | .inr (.inl ()) => 1
  | .inr (.inr (.inl (k, false))) => if k = r then 0 else stCoeffT q dn r k - gllRefWeights q r *
      (dn * gllRefWeights q k - 4 * gllDiffMatrix q r k * betaEC ϑ (U κ i j r) (U κ i j k))
  | .inr (.inr (.inl (k, true))) => if k = r then 0 else gllRefWeights q r *
      (dn * gllRefWeights q k - 4 * gllDiffMatrix q r k * betaEC ϑ (U κ i j r) (U κ i j k))
  | .inr (.inr (.inr (.inl (k, b)))) => if k = i then 0 else stDirWeight ϑ
      (gllRefWeights q r * dt / (2 * mesh.jac κ i j)) (d κ) (gllRefWeights p k) ‖mesh.nXi κ i k j‖
      (gllDiffMatrix p i k) βMin (U κ i j r) (U κ k j r) b
  | .inr (.inr (.inr (.inr (.inl (k, b))))) => if k = j then 0 else stDirWeight ϑ
      (gllRefWeights q r * dt / (2 * mesh.jac κ i j)) (d κ) (gllRefWeights p k)
      ‖mesh.nEta κ i j k‖ (gllDiffMatrix p j k) βMin (U κ i j r) (U κ i k r) b
  | .inr (.inr (.inr (.inr (.inr (e, k))))) => stCoeffB mesh αIf q dt κ i j r e k
private noncomputable def stPoint {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p) (ϑ : ℝ → ℝ)
    (f : ℝ → Vec2) (hIf : ℝ → ℝ → Vec2 → ℝ) (αIf : ℝ) (q : ℕ) (d : K → ℝ)
    (UPrev : DGField K p) (U : STField K p q) (κ : K) (i j : Fin (p + 1))
    (r : Fin (q + 1)) : STTerm p q → ℝ
  | .inl () => UPrev κ i j
  | .inr (.inl ()) => U κ i j r
  | .inr (.inr (.inl (_, false))) | .inr (.inr (.inr (.inl (_, false))))
  | .inr (.inr (.inr (.inr (.inl (_, false))))) => U κ i j r
  | .inr (.inr (.inl (k, true))) => U κ i j k
  | .inr (.inr (.inr (.inl (k, true)))) => if k = i then U κ i j r else stDirPt ϑ f (d κ)
      (gllRefWeights p k) (gllDiffMatrix p i k) (U κ i j r) (U κ k j r) (mesh.nXi κ i k j)
  | .inr (.inr (.inr (.inr (.inl (k, true))))) => if k = j then U κ i j r else stDirPt ϑ f (d κ)
      (gllRefWeights p k) (gllDiffMatrix p j k) (U κ i j r) (U κ i k r) (mesh.nEta κ i j k)
  | .inr (.inr (.inr (.inr (.inr (e, k))))) => threePointStep hIf (U κ i j r) (U κ i j r)
      (outerTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k) (mesh.faceNormal κ e k) αIf
private lemma flux_const_on_Icc_of_Lf_zero {f : ℝ → Vec2} {m M : ℝ}
    (hf : IsFluxLipschitzOn f m M 0) {a b : ℝ} (ha : a ∈ Set.Icc m M) (hb : b ∈ Set.Icc m M) :
    f a = f b := norm_sub_eq_zero_iff.mp <| le_antisymm
  ((norm_flux_sub_le_of_isFluxLipschitzOn hf hb ha).trans_eq (zero_mul _)) (norm_nonneg _)
private lemma qEC_const_on_Icc {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) {q : ℝ → Vec2}
    {m M a b : ℝ} (hq : ∀ w ∈ Set.Icc m M, q w = q a) (ha : a ∈ Set.Icc m M)
    (hb : b ∈ Set.Icc m M) (n : Vec2) : qEC ϑ q a b n = ⟪q a, n⟫_ℝ := by
  rw [qEC_apply, intervalIntegral.integral_congr (g := fun _ ↦ ⟪q a, n⟫_ℝ) fun θ hθ ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hθ
    rw [hq _ (Set.uIcc_subset_Icc ha hb (entropyInv_mem_uIcc hϑ hθ))]]; simp
private lemma stDir_cfl_bound {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {m M Lf dk ωk maxRat D u uk : ℝ} (hmM : m < M) (hdk : 0 < dk) (hωk : 0 < ωk)
    (hLf_nn : 0 ≤ Lf) (hmax_nn : 0 ≤ maxRat) (hrat : |D| ≤ maxRat * ωk)
    (hd_ge : 4 * Lf * entropyRatioBound ϑ m M * maxRat ≤ dk) (hD0 : D ≠ 0) :
    0 < (dk * ωk) / (8 * betaEC ϑ u uk * |D|) ∧ Lf ≤ (dk * ωk) / (8 * betaEC ϑ u uk * |D|) := by
  have hLu := one_le_entropyRatioBound hϑ hmM; have hβ := betaEC_pos_and_le_half hϑ u uk
  have hden : 0 < 8 * betaEC ϑ u uk * |D| := by positivity [hβ.1, abs_pos.mpr hD0]
  refine ⟨div_pos (mul_pos hdk hωk) hden, (le_div_iff₀ hden).mpr ?_⟩
  have h1 : 4 * Lf * maxRat ≤ dk := by
    nlinarith [mul_le_mul_of_nonneg_left hLu (by positivity : 0 ≤ 4 * Lf), hmax_nn, hd_ge]
  have h2 : 8 * betaEC ϑ u uk * |D| ≤ 4 * (maxRat * ωk) := by
    nlinarith [hβ.1, hβ.2, hrat, abs_nonneg D]
  nlinarith [mul_le_mul_of_nonneg_left h2 hLf_nn, hωk.le]
private lemma stDir_weights_nonneg_and_pt_mem {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f : ℝ → Vec2} {m M Lf βMin pref dk ωk maxRat D u uk : ℝ} (hmM : m < M) (hβ_pos : 0 < βMin)
    (hβ_le : βMin ≤ 1 / 4) (hβ_min : βMin ≤ betaEC ϑ u uk) (hpref : 0 ≤ pref) (hdk : 0 ≤ dk)
    (hωk : 0 < ωk) (hf : IsFluxLipschitzOn f m M Lf) (n : Vec2) (hn_pos : 0 < ‖n‖)
    (hmax_nn : 0 ≤ maxRat) (hrat : |D| ≤ maxRat * ωk)
    (hd_ge : 4 * Lf * entropyRatioBound ϑ m M * maxRat ≤ dk) (hu : u ∈ Set.Icc m M)
    (huk : uk ∈ Set.Icc m M) : (∀ b : Bool, 0 ≤ stDirWeight ϑ pref dk ωk ‖n‖ D βMin u uk b) ∧
      stDirPt ϑ f dk ωk D u uk n ∈ Set.Icc m M := by
  have hLf_nn := ((isFluxLipschitzOn_iff f m M Lf).mp hf).1
  have hnn : 0 ≤ dk * ωk * ‖n‖ := by positivity [norm_nonneg n]
  refine ⟨fun b ↦ ?_, ?_⟩
  · cases b <;> dsimp only [stDirWeight, stDirCoeff, stDirFrac]
    · split_ifs with hd0 hD0
      · rw [mul_zero, sub_zero]; positivity
      · rw [← mul_sub, show (dk * ωk / 2) * ‖n‖ = dk * ωk * ‖n‖ / 2 by ring]
        exact mul_nonneg hpref (sub_nonneg.mpr
          (div_le_div_of_nonneg_left hnn (mul_pos two_pos hβ_pos) (by linarith)))
      · rw [← mul_sub]; exact mul_nonneg hpref (sub_nonneg.mpr (div_le_div_of_nonneg_left hnn
          (mul_pos two_pos hβ_pos) (mul_le_mul_of_nonneg_left hβ_min zero_le_two)))
    · have := (betaEC_pos_and_le_half hϑ u uk).1; split_ifs <;> positivity [norm_nonneg n]
  · dsimp only [stDirPt]; by_cases hd0 : dk = 0; · simp [hd0, hu]
    by_cases hD0 : D = 0; · simp [hd0, hD0, huk]
    simp only [hd0, hD0, ↓reduceIte]
    obtain ⟨hα', hLf'⟩ := stDir_cfl_bound hϑ hmM (lt_of_le_of_ne hdk (Ne.symm hd0)) hωk
      hLf_nn hmax_nn hrat hd_ge hD0
    exact hec_over_fan_mpp hϑ hf (sgn_smul_props D (norm_pos_iff.mp hn_pos)).2.1 hα' hLf' hu huk
private lemma stDir_mul_pt {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) {f : ℝ → Vec2}
    {m M Lf βMin pref dk ωk D u uk : ℝ} (hf : IsFluxLipschitzOn f m M Lf) (n : Vec2)
    (hn_pos : 0 < ‖n‖) (hωk : 0 < ωk) (hd0_or : dk = 0 → Lf = 0 ∨ D = 0)
    (hu : u ∈ Set.Icc m M) (huk : uk ∈ Set.Icc m M) :
    stDirWeight ϑ pref dk ωk ‖n‖ D βMin u uk false * u +
        stDirWeight ϑ pref dk ωk ‖n‖ D βMin u uk true * stDirPt ϑ f dk ωk D u uk n =
      stDirRes ϑ f pref dk ωk βMin D n u uk := by
  dsimp only [stDirWeight, stDirRes]
  suffices hsub : (pref * stDirFrac ϑ dk ωk ‖n‖ D u uk) * (u - stDirPt ϑ f dk ωk D u uk n) =
      pref * (2 * D * (ecFlux ϑ f u uk n - ⟪f u, n⟫_ℝ) + (dk * ωk / 2) * ‖n‖ * (u - uk)) by
    linear_combination -hsub
  dsimp only [stDirFrac, stDirPt]; by_cases hd0 : dk = 0
  · simp only [hd0, ↓reduceIte, mul_zero, zero_mul, zero_div]
    rcases hd0_or hd0 with rfl | rfl <;> [rw [← qEC_eq_ecFlux, qEC_const_on_Icc hϑ
      (fun _ hw ↦ flux_const_on_Icc_of_Lf_zero hf hw hu) hu huk n]; skip] <;> simp
  by_cases hD0 : D = 0; · simp only [hd0, hD0, ↓reduceIte]; ring
  simp only [hd0, hD0, ↓reduceIte]; set s : ℝ := if 0 ≤ D then 1 else -1; set β := betaEC ϑ u uk
  have hβ_ne : β ≠ 0 := (betaEC_pos_and_le_half hϑ u uk).1.ne'
  obtain ⟨hDs, _, hns⟩ := sgn_smul_props D (norm_pos_iff.mp hn_pos)
  rw [calU_apply, hns, ecFlux_smul_dir, inner_smul_right, ← mul_sub]; conv_rhs => rw [← hDs]
  field_simp [hd0, hωk.ne', hβ_ne, abs_ne_zero.mpr hD0, hn_pos.ne']; ring
private lemma continuousOn_sum' {ι α : Type*} [Fintype ι] [TopologicalSpace α] {s : Set α}
    (g : ι → α → ℝ) (hg : ∀ i, ContinuousOn (g i) s) : ContinuousOn (fun x ↦ ∑ i, g i x) s := by
  classical
  have h := Finset.sum_induction (s := Finset.univ) g (fun f ↦ ContinuousOn f s)
    (fun _ _ a b ↦ a.add b) continuousOn_const fun i _ ↦ hg i
  rwa [show (∑ i, g i) = fun x ↦ ∑ i, g i x from funext fun x ↦ Finset.sum_apply x _ g] at h
private lemma stStepOp_continuousOn {K : Type*} {p q : ℕ} (mesh : DGSEMMesh K p) {ϑ : ℝ → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) {f : ℝ → Vec2} {hIf : ℝ → ℝ → Vec2 → ℝ}
    {m M L₁ L₂ βMin αIf dt dn : ℝ} {d : K → ℝ} (hf_cont : ContinuousOn f (Set.Icc m M))
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (UPrev : DGField K p) :
    ContinuousOn (fun (x : (K × Fin (p + 1) × Fin (p + 1) × Fin (q + 1)) → ℝ)
        (t : K × Fin (p + 1) × Fin (p + 1) × Fin (q + 1)) ↦ stStepOp mesh ϑ f hIf βMin αIf q dt dn
          d UPrev (fun κ i j r ↦ x (κ, i, j, r)) t.1 t.2.1 t.2.2.1 t.2.2.2)
      (Set.pi Set.univ fun _ ↦ Set.Icc m M) := by
  let ι := K × Fin (p + 1) × Fin (p + 1) × Fin (q + 1)
  let box : Set (ι → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc m M
  refine continuousOn_pi.mpr fun ⟨κ, i, j, r⟩ ↦ ContinuousOn.div_const ?_ _
  have hc (a : ι) : ContinuousOn (fun x : ι → ℝ ↦ x a) box := (continuous_apply a).continuousOn
  have hm : ∀ (a : ι) x, x ∈ box → x a ∈ Set.Icc m M := fun a _ hx ↦ hx a (Set.mem_univ a)
  have hc_dir : ∀ {idx₀ k : Fin (p + 1)} (D : ℝ) (n : Vec2) (a b : ι),
      ContinuousOn (fun x : ι → ℝ ↦ if k = idx₀ then 0 else stDirRes ϑ f
        (gllRefWeights q r * dt / (2 * mesh.jac κ i j)) (d κ) (gllRefWeights p k) βMin D n
        (x a) (x b)) box := fun {idx₀ k} D n a b ↦ by
    by_cases hk : k = idx₀; · simpa [hk] using continuousOn_const
    simp only [hk, ↓reduceIte, stDirRes]
    have hcf := (hf_cont.comp (hc a) (hm a)).inner (𝕜 := ℝ) (continuousOn_const (c := n))
    have hce := (ecFlux_continuousOn hϑ hf_cont n).comp ((hc a).prodMk (hc b))
      fun x hx ↦ ⟨hm a x hx, hm b x hx⟩
    exact (continuousOn_const.mul (hc a)).sub (continuousOn_const.mul
      ((continuousOn_const.mul (hce.sub hcf)).add (continuousOn_const.mul ((hc a).sub (hc b)))))
  refine ((((continuousOn_const.add (hc (κ, i, j, r))).add (continuousOn_sum' _ fun m' ↦ ?_)).add
    (continuousOn_sum' _ fun k ↦ hc_dir (gllDiffMatrix p i k) (mesh.nXi κ i k j) (κ, i, j, r)
      (κ, k, j, r))).add (continuousOn_sum' _ fun k ↦ hc_dir (gllDiffMatrix p j k)
      (mesh.nEta κ i j k) (κ, i, j, r) (κ, i, k, r))).add
    (continuousOn_sum' _ fun e ↦ continuousOn_sum' _ fun k ↦ ?_)
  · by_cases hmr : m' = r; · simpa [hmr] using continuousOn_const
    simp only [hmr, ↓reduceIte]; have hct := (ecTimeFlux_continuousOn hϑ m M).comp
      ((hc (κ, i, j, r)).prodMk (hc (κ, i, j, m'))) fun x hx ↦ ⟨hm _ x hx, hm _ x hx⟩
    exact (continuousOn_const.mul (hc _)).sub (continuousOn_const.mul ((continuousOn_const.mul
      ((hc _).sub (hc _))).add (continuousOn_const.mul (hct.sub (hc _)))))
  · by_cases hbp : (i, j) = edgeNode p e k; swap; · simpa [hbp] using continuousOn_const
    simp only [ite_eq_left_iff.mpr fun h ↦ absurd hbp h, threePointStep_apply, outerTrace_def]
    let t := mesh.opp (κ, e, k)
    have hc_If : ∀ a b, ContinuousOn (fun x : ι → ℝ ↦ hIf (x a) (x b) (mesh.faceNormal κ e k))
        box := fun a b ↦ (continuousOn_hIf_of_mono hMono (mesh.faceNormal_norm κ e k)).comp
      ((hc a).prodMk (hc b)) fun x hx ↦ ⟨hm a x hx, hm b x hx⟩
    exact continuousOn_const.mul ((hc _).sub (((hc_If _ (t.1, (edgeNode p t.2.1 t.2.2).1,
      (edgeNode p t.2.1 t.2.2).2, r)).sub (hc_If _ _)).div_const _))
private lemma stWeight_sum_eq_stDenom {K : Type*} {p q : ℕ} (mesh : DGSEMMesh K p) (ϑ : ℝ → ℝ)
    (βMin αIf dt dn : ℝ) (d : K → ℝ) (U : STField K p q) (κ : K) (i j : Fin (p + 1))
    (r : Fin (q + 1)) : ∑ t : STTerm p q, stWeight mesh ϑ βMin αIf q dt dn d U κ i j r t =
      stDenom mesh βMin αIf q dt dn d κ i j r := by
  rw [sum_stTerm]; dsimp only [stWeight, stDenom]
  set pref := gllRefWeights q r * dt / (2 * mesh.jac κ i j)
  have hDir : ∀ (idx₀ : Fin (p + 1)) (nNorm u D : Fin (p + 1) → ℝ), ∑ k, ((if k = idx₀ then 0
      else stDirWeight ϑ pref (d κ) (gllRefWeights p k) (nNorm k) (D k) βMin (U κ i j r) (u k)
        true) + (if k = idx₀ then 0 else stDirWeight ϑ pref (d κ) (gllRefWeights p k) (nNorm k)
        (D k) βMin (U κ i j r) (u k) false)) =
      ∑ k, if k = idx₀ then 0 else stDirCoeff pref (d κ) (gllRefWeights p k) βMin (nNorm k) :=
    fun _ _ _ _ ↦ Finset.sum_congr rfl fun k _ ↦ by dsimp only [stDirWeight]; split_ifs <;> ring
  simp only [add_assoc]; exact congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun k _ ↦ by dsimp only [stCoeffT]; split_ifs <;> ring)
    (congrArg₂ (· + ·) (hDir _ _ _ _) (congrArg₂ (· + ·) (hDir _ _ _ _) rfl))))
private lemma stViscosity_nonneg_and_Lf_zero {K : Type*} {p q : ℕ} (mesh : DGSEMMesh K p)
    {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) {m M Lf dn : ℝ} (hmM : m < M) (hLf : 0 ≤ Lf)
    {d : K → ℝ} (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * maxOffDiagDiffRatio q ≤ dn) :
    (∀ κ, 0 ≤ d κ) ∧ 0 ≤ dn ∧ (∀ κ, d κ = 0 → Lf = 0) := by
  have hLu := one_le_entropyRatioBound hϑ hmM; have hp := maxOffDiagDiffRatio_pos mesh.hp
  refine ⟨fun κ ↦ le_trans (by positivity) (hd κ), by nlinarith [maxOffDiagDiffRatio_nonneg q],
    fun κ h0 ↦ ?_⟩
  have h4 := hd κ; rw [h0] at h4; nlinarith [mul_pos (zero_lt_one.trans_le hLu) hp]
private lemma stWeight_nonneg_and_stPoint_mem {K : Type*} {p q : ℕ} (mesh : DGSEMMesh K p)
    (hq : 1 ≤ q) {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) {f : ℝ → Vec2}
    {hIf : ℝ → ℝ → Vec2 → ℝ} {m M Lf L₁ L₂ βMin αIf dt dn : ℝ} (hmM : m < M) (hβ_pos : 0 < βMin)
    (hβ_le : βMin ≤ 1 / 4) (hβ_min : ∀ a ∈ Set.Icc m M, ∀ b ∈ Set.Icc m M, βMin ≤ betaEC ϑ a b)
    (hα : 0 < αIf) (hCFL_If : L₁ + L₂ ≤ 2 * αIf) (hdt : 0 ≤ dt) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) {d : K → ℝ}
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * maxOffDiagDiffRatio q ≤ dn) (UPrev : DGField K p)
    (U : STField K p q) (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j r, U κ i j r ∈ Set.Icc m M) (κ : K) (i j : Fin (p + 1)) (r : Fin (q + 1)) :
    ∀ t : STTerm p q, 0 ≤ stWeight mesh ϑ βMin αIf q dt dn d U κ i j r t ∧
      stPoint mesh ϑ f hIf αIf q d UPrev U κ i j r t ∈ Set.Icc m M := by
  obtain ⟨hd_nn, hdn_nn, _⟩ := stViscosity_nonneg_and_Lf_zero mesh hϑ hmM
    ((isFluxLipschitzOn_iff f m M Lf).mp hf).1 hd hdn; have hLu := one_le_entropyRatioBound hϑ hmM
  have hpref : 0 ≤ gllRefWeights q r * dt / (2 * mesh.jac κ i j) := by
    have := gllRefWeights_pos hq r; have := jac_pos_of_mesh mesh κ i j; positivity
  have hdir : ∀ (idx₀ k : Fin (p + 1)) (D uk : ℝ) (n : Vec2) (b : Bool),
      (k ≠ idx₀ → |D| ≤ maxOffDiagDiffRatio p * gllRefWeights p k) → 0 < ‖n‖ → uk ∈ Set.Icc m M →
      0 ≤ (if k = idx₀ then 0 else stDirWeight ϑ (gllRefWeights q r * dt / (2 * mesh.jac κ i j))
        (d κ) (gllRefWeights p k) ‖n‖ D βMin (U κ i j r) uk b) ∧ (if b then (if k = idx₀ then
        U κ i j r else stDirPt ϑ f (d κ) (gllRefWeights p k) D (U κ i j r) uk n) else
        U κ i j r) ∈ Set.Icc m M := by
    intro idx₀ k D uk n b hrat hn huk; by_cases hk : k = idx₀; · cases b <;> simp [hk, hU κ i j r]
    have hw := stDir_weights_nonneg_and_pt_mem hϑ hmM hβ_pos hβ_le (hβ_min _ (hU κ i j r) _ huk)
      hpref (hd_nn κ) (gllRefWeights_pos mesh.hp k) hf n hn (maxOffDiagDiffRatio_nonneg p)
      (hrat hk) (hd κ) (hU κ i j r) huk
    cases b <;> simp only [hk, ↓reduceIte, Bool.false_eq_true]
    exacts [⟨hw.1 false, hU κ i j r⟩, ⟨hw.1 true, hw.2⟩]
  have hrat_p : ∀ {k idx₀ : Fin (p + 1)}, k ≠ idx₀ →
      |gllDiffMatrix p idx₀ k| ≤ maxOffDiagDiffRatio p * gllRefWeights p k := fun h ↦
    (div_le_iff₀ (gllRefWeights_pos mesh.hp _)).mp (div_le_maxOffDiagDiffRatio mesh.hp h.symm)
  have hT_bd : ∀ k ≠ r, |4 * gllDiffMatrix q r k * betaEC ϑ (U κ i j r) (U κ i j k)| ≤
      2 * |gllDiffMatrix q r k| ∧ 4 * gllDiffMatrix q r k * betaEC ϑ (U κ i j r) (U κ i j k) ≤
      dn * gllRefWeights q k := fun k hkr ↦ by
    have hβ := betaEC_pos_and_le_half hϑ (U κ i j r) (U κ i j k)
    have hrat : |gllDiffMatrix q r k| ≤ maxOffDiagDiffRatio q * gllRefWeights q k :=
      (div_le_iff₀ (gllRefWeights_pos hq k)).mp (div_le_maxOffDiagDiffRatio hq hkr.symm)
    have hbd : |4 * gllDiffMatrix q r k * betaEC ϑ (U κ i j r) (U κ i j k)| ≤
        2 * |gllDiffMatrix q r k| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hβ.1]
      nlinarith [abs_nonneg (gllDiffMatrix q r k), hβ.2]
    have h3 : 2 * maxOffDiagDiffRatio q ≤ dn := by nlinarith [maxOffDiagDiffRatio_nonneg q]
    exact ⟨hbd, (le_abs_self _).trans (hbd.trans (by nlinarith [(gllRefWeights_pos hq k).le]))⟩
  rintro (_ | _ | ⟨k, _ | _⟩ | ⟨k, b⟩ | ⟨k, b⟩ | ⟨e, k⟩)
  · exact ⟨by dsimp only [stWeight]; split_ifs <;> norm_num, hUPrev κ i j⟩
  · exact ⟨zero_le_one, hU κ i j r⟩
  · dsimp only [stWeight, stCoeffT, stPoint]; split_ifs with hkr
    exacts [⟨le_rfl, hU κ i j r⟩, ⟨(by
      rw [← mul_sub]; exact mul_nonneg (gllRefWeights_pos hq r).le
        (by linarith [(abs_le.mp (hT_bd k hkr).1).1])), hU κ i j r⟩]
  · dsimp only [stWeight, stPoint]; split_ifs with hkr; exacts [⟨le_rfl, hU κ i j k⟩,
      ⟨mul_nonneg (gllRefWeights_pos hq r).le (sub_nonneg.mpr (hT_bd k hkr).2), hU κ i j k⟩]
  · cases b <;> dsimp only [stWeight, stPoint] <;> exact hdir i k (gllDiffMatrix p i k)
      (U κ k j r) (mesh.nXi κ i k j) _ hrat_p (mesh.nXi_pos κ i k j) (hU κ k j r)
  · cases b <;> dsimp only [stWeight, stPoint] <;> exact hdir j k (gllDiffMatrix p j k)
      (U κ i k r) (mesh.nEta κ i j k) _ hrat_p (mesh.nEta_pos κ i j k) (hU κ i k r)
  · exact ⟨(stCoeff_nonneg mesh hq hβ_pos hα hdt hdn_nn hd_nn κ i j r).2.1 e k,
      threePointStep_mem_Icc (hMono.toScalar (mesh.faceNormal_norm κ e k)) hα hCFL_If
        (hU κ i j r) (hU κ i j r) (outerTrace_mem_Icc mesh (fun κ' i j ↦ hU κ' i j r) κ e k)⟩
private lemma stWeight_mul_stPoint_sum {K : Type*} {p q : ℕ} (mesh : DGSEMMesh K p) (hq : 1 ≤ q)
    {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) {f : ℝ → Vec2} {hIf : ℝ → ℝ → Vec2 → ℝ}
    {m M Lf βMin αIf dt dn : ℝ} (hmM : m < M) (hβ : 0 < βMin) (hα : 0 < αIf) (hdt : 0 ≤ dt)
    (hdn : 0 ≤ dn) (hf : IsFluxLipschitzOn f m M Lf) {d : K → ℝ}
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    (UPrev : DGField K p) (U : STField K p q) (hU : ∀ κ i j r, U κ i j r ∈ Set.Icc m M) (κ : K)
    (i j : Fin (p + 1)) (r : Fin (q + 1)) : ∑ t : STTerm p q,
      stWeight mesh ϑ βMin αIf q dt dn d U κ i j r t *
        stPoint mesh ϑ f hIf αIf q d UPrev U κ i j r t = stDenom mesh βMin αIf q dt dn d κ i j r *
      stStepOp mesh ϑ f hIf βMin αIf q dt dn d UPrev U κ i j r := by
  obtain ⟨hd_nn, _, hd0_Lf⟩ := stViscosity_nonneg_and_Lf_zero mesh (q := q) hϑ hmM
    ((isFluxLipschitzOn_iff f m M Lf).mp hf).1 hd (le_refl _)
  have hden := zero_lt_one.trans_le (stCoeff_nonneg mesh hq hβ hα hdt hdn hd_nn κ i j r).2.2
  set pref := gllRefWeights q r * dt / (2 * mesh.jac κ i j)
  rw [sum_stTerm]; dsimp only [stWeight, stPoint, stStepOp]; rw [mul_div_cancel₀ _ hden.ne']
  simp only [add_assoc]
  have hDir : ∀ (idx₀ : Fin (p + 1)) (D : Fin (p + 1) → ℝ) (n : Fin (p + 1) → Vec2)
      (uk : Fin (p + 1) → ℝ), (∀ k, 0 < ‖n k‖) → (∀ k, uk k ∈ Set.Icc m M) →
      ∑ k, ((if k = idx₀ then (0 : ℝ) else stDirWeight ϑ pref (d κ) (gllRefWeights p k) ‖n k‖
          (D k) βMin (U κ i j r) (uk k) true) * (if k = idx₀ then U κ i j r else stDirPt ϑ f
          (d κ) (gllRefWeights p k) (D k) (U κ i j r) (uk k) (n k)) + (if k = idx₀ then 0 else
          stDirWeight ϑ pref (d κ) (gllRefWeights p k) ‖n k‖ (D k) βMin (U κ i j r) (uk k)
            false) * U κ i j r) = ∑ k, if k = idx₀ then 0 else stDirRes ϑ f pref (d κ)
          (gllRefWeights p k) βMin (D k) (n k) (U κ i j r) (uk k) := fun idx₀ D n uk hn huk ↦
    Finset.sum_congr rfl fun k _ ↦ by
      split_ifs with hk; · simp
      exact (add_comm _ _).trans (stDir_mul_pt hϑ hf (n k) (hn k) (gllRefWeights_pos mesh.hp k)
        (fun h ↦ Or.inl (hd0_Lf κ h)) (hU κ i j r) (huk k))
  refine congrArg₂ (· + ·) (by split_ifs <;> simp) <| congrArg₂ (· + ·) (one_mul _) <|
    congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by
      split_ifs <;> [simp; (rw [ecTimeFlux_eq_betaEC hϑ]; ring)]) <|
    congrArg₂ (· + ·) (hDir i _ _ _ (mesh.nXi_pos κ i · j) (hU κ · j r)) <|
    congrArg₂ (· + ·) (hDir j _ _ _ (mesh.nEta_pos κ i j) (hU κ i · r))
      (Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [stCoeffB]; split_ifs <;> simp)

/-- **Theorem 4.2 (Existence, `th:exist_uniq_sol_stDGSEM_GV`)**: under the graph-viscosity
thresholds `hd` and `hdn`, the space-time implicit DGSEM admits a solution `U` taking all nodal
values in `[m, M]`. -/
theorem exists_spaceTimeDGSEMSolution_mem_Icc {K : Type*} {p q : ℕ} (mesh : DGSEMMesh K p)
    (hq : 1 ≤ q) {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {ϑ : ℝ → ℝ}
    {m M Lf L₁ L₂ dt dn : ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    (hf : IsFluxLipschitzOn f m M Lf) (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hdt : 0 ≤ dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * maxOffDiagDiffRatio q ≤ dn)
    (UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M) :
    ∃ U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ,
      (∀ κ i j r, U κ i j r ∈ Set.Icc m M) ∧
        IsSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ) dt dn d UPrev U := by
  by_cases hK : Nonempty K; swap
  · exact ⟨fun _ _ _ _ ↦ 0, fun κ ↦ False.elim (hK ⟨κ⟩),
      (isSpaceTimeDGSEMSolution_iff _ _ _ _ _ _ _ _ _ _ _).mpr fun κ ↦ False.elim (hK ⟨κ⟩)⟩
  obtain ⟨κ₀⟩ := hK; have hmM : m ≤ M := (hUPrev κ₀ 0 0).1.trans (hUPrev κ₀ 0 0).2
  by_cases hm_eq : m = M
  · subst hm_eq
    refine ⟨fun _ _ _ _ ↦ m, fun _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩,
      (isSpaceTimeDGSEMSolution_iff _ _ _ _ _ _ _ _ _ _ _).mpr fun κ i j r ↦ ?_⟩
    have hMet := congrArg (fun v ↦ ⟪f m, v⟫_ℝ) (mesh.metric_id κ i j)
    simp only [inner_add_right, inner_zero_right, inner_sum, inner_smul_right] at hMet
    have hT0 : spaceTimeTimeOp q (ecTimeFlux ϑ) dn (UPrev κ i j) (fun _ ↦ m) r = 0 := by
      rw [spaceTimeTimeOp_def, le_antisymm (hUPrev κ i j).2 (hUPrev κ i j).1]
      simp only [ecTimeFlux_self hϑ, sub_self, ite_self, mul_zero, Finset.sum_const_zero,
        add_zero, stiffnessMatrix_apply]
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_gllDiffMatrix_row, zero_mul,
        mul_zero]
    have hR0 : dgsemResidual mesh f (ecFlux ϑ f) hIf (fun _ _ _ ↦ m) κ i j = 0 := by
      rw [dgsemResidual_def]; simp only [ecFlux_self hϑ, outerTrace_def, (hMono.toScalar
        (mesh.faceNormal_norm κ _ _)).consistent ⟨le_rfl, le_rfl⟩, sub_self, mul_zero,
        Finset.sum_const_zero, ite_self, add_zero, stiffnessMatrix_apply]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      linear_combination 2 * gllRefWeights p i * gllRefWeights p j * hMet
    simp [hT0, hR0, dgsemGraphViscosity_def]
  have hm_lt : m < M := lt_of_le_of_ne hmM hm_eq
  obtain ⟨βMin, hβ_pos, hβ_le, hβ_min⟩ := exists_betaEC_lower_bound hϑ hmM
  let αIf : ℝ := max 1 ((L₁ + L₂) / 2)
  have hα_pos : 0 < αIf := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hCFL_If : L₁ + L₂ ≤ 2 * αIf := by linarith [le_max_right (1 : ℝ) ((L₁ + L₂) / 2)]
  obtain ⟨hd_nn, hdn_nn, _⟩ := stViscosity_nonneg_and_Lf_zero mesh hϑ hm_lt
    ((isFluxLipschitzOn_iff f m M Lf).mp hf).1 hd hdn
  let ι := K × Fin (p + 1) × Fin (p + 1) × Fin (q + 1)
  let T : (ι → ℝ) → (ι → ℝ) := fun x t ↦ stStepOp mesh ϑ f hIf βMin αIf q dt dn d UPrev
    (fun κ i j r ↦ x (κ, i, j, r)) t.1 t.2.1 t.2.2.1 t.2.2.2
  have hT_maps : Set.MapsTo T (Set.pi Set.univ fun _ ↦ Set.Icc m M)
      (Set.pi Set.univ fun _ ↦ Set.Icc m M) := fun x hx ⟨κ, i, j, r⟩ _ ↦ by
    let U := fun κ' i' j' r' ↦ x (κ', i', j', r')
    have hU : ∀ κ' i' j' r', U κ' i' j' r' ∈ Set.Icc m M := fun _ _ _ _ ↦ hx _ (Set.mem_univ _)
    have hden := zero_lt_one.trans_le (stCoeff_nonneg mesh hq hβ_pos hα_pos hdt hdn_nn hd_nn
      κ i j r).2.2
    have hwp := stWeight_nonneg_and_stPoint_mem mesh hq hϑ hm_lt hβ_pos hβ_le hβ_min hα_pos
      hCFL_If hdt hf hMono hd hdn UPrev U hUPrev hU κ i j r
    have hmul : T x (κ, i, j, r) * stDenom mesh βMin αIf q dt dn d κ i j r = ∑ t,
        stWeight mesh ϑ βMin αIf q dt dn d U κ i j r t * stPoint mesh ϑ f hIf αIf q d
          UPrev U κ i j r t := (mul_comm _ _).trans (stWeight_mul_stPoint_sum mesh hq hϑ
      hm_lt hβ_pos hα_pos hdt hdn_nn hf hd UPrev U hU κ i j r).symm
    have hsum := stWeight_sum_eq_stDenom mesh ϑ βMin αIf dt dn d U κ i j r
    constructor <;> refine (mul_le_mul_iff_of_pos_right hden).mp (by
      rw [hmul, ← hsum, Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ ↦ by nlinarith [(hwp t).1, (hwp t).2.1, (hwp t).2.2])
  obtain ⟨x, hx_mem, hx_fix⟩ := FixedPoint.exists_fixedPt_pi_Icc hmM
    (stStepOp_continuousOn mesh hϑ (continuousOn_of_isFluxLipschitzOn hf) hMono UPrev) hT_maps
  exact ⟨fun κ i j r ↦ x (κ, i, j, r), fun _ _ _ _ ↦ hx_mem _ (Set.mem_univ _),
    (stStepOp_fixedPt_iff mesh hq hϑ hβ_pos hα_pos hdt hdn_nn hd_nn hMono UPrev _ fun _ _ _ _ ↦
      hx_mem _ (Set.mem_univ _)).mp fun κ i j r ↦ congrFun hx_fix (κ, i, j, r)⟩

private lemma dgsemCellAverage_congr {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p) (κ : K)
    {U V : DGField K p} (h : ∀ i j, U κ i j = V κ i j) :
    dgsemCellAverage mesh κ U = dgsemCellAverage mesh κ V := by
  simp only [dgsemCellAverage_def, h]
private lemma smoothEntropy_q_eq_of_lipschitz_zero {f q : ℝ → Vec2} {m M : ℝ} {η : ℝ → ℝ}
    (hf : IsFluxLipschitzOn f m M 0) (hPair : IsSmoothEntropyPair f m M η q) {u v : ℝ}
    (hu : u ∈ Set.Icc m M) (hv : v ∈ Set.Icc m M) : q u = q v := by
  obtain ⟨hcd, _, hq⟩ := (isSmoothEntropyPair_iff f m M η q).mp hPair
  have hcd1 : ContDiff ℝ 1 (deriv η) := (contDiff_succ_iff_deriv.mp hcd).2.2
  have hqb := hq v hv u hu
  rw [flux_const_on_Icc_of_Lf_zero hf hu hv, intervalIntegral.integral_congr
      (g := fun w ↦ deriv (deriv η) w • f v) fun w hw ↦ by
        rw [flux_const_on_Icc_of_Lf_zero hf (Set.uIcc_subset_Icc hv hu hw) hv],
    intervalIntegral.integral_smul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun w _ ↦ (hcd1.differentiable one_ne_zero).differentiableAt.hasDerivAt)
      ((hcd1.continuous_deriv le_rfl).intervalIntegrable v u), sub_smul] at hqb
  exact sub_eq_zero.mp (by rw [hqb]; abel)
private lemma sum_ec_volume_flux_diff {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p) (q : ℝ → Vec2)
    (qEc : ℝ → ℝ → Vec2 → ℝ) (U : DGField K p) (κ : K)
    (hqEc_symm : ∀ a b n, qEc a b n = qEc b a n) (hqEc_cons : ∀ a n, qEc a a n = ⟪q a, n⟫_ℝ) :
    ∑ i, ∑ j, 2 * gllRefWeights p i * gllRefWeights p j *
        (∑ k, gllDiffMatrix p i k * (qEc (U κ i j) (U κ k j) (mesh.nXi κ i k j) -
            ⟪q (U κ i j), mesh.nXi κ i k j⟫_ℝ) +
          ∑ k, gllDiffMatrix p j k * (qEc (U κ i j) (U κ i k) (mesh.nEta κ i j k) -
            ⟪q (U κ i j), mesh.nEta κ i j k⟫_ℝ)) =
      ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
        ⟪q (U κ (edgeNode p e k).1 (edgeNode p e k).2), mesh.faceNormal κ e k⟫_ℝ := by
  rw [← sum_dgsemResidual_eq mesh q qEc (fun a _ n ↦ ⟪q a, n⟫_ℝ) U κ
    (fun i k j ↦ by rw [mesh.nXi_symm κ i k j, hqEc_symm])
    (fun i j k ↦ by rw [mesh.nEta_symm κ i j k, hqEc_symm]) (fun i j n ↦ hqEc_cons (U κ i j) n)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hMet := congrArg (fun v ↦ ⟪q (U κ i j), v⟫_ℝ) (mesh.metric_id κ i j)
  simp only [inner_add_right, inner_zero_right, inner_sum, inner_smul_right] at hMet
  rw [dgsemResidual_def]; simp only [sub_self, mul_zero, Finset.sum_const_zero, ite_self,
    add_zero, stiffnessMatrix_apply, mul_sub, Finset.sum_sub_distrib]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  linear_combination -2 * gllRefWeights p i * gllRefWeights p j * hMet
private lemma sum_face_const_flux_eq_zero {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p) (v : Vec2)
    (κ : K) : ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
      ⟪v, mesh.faceNormal κ e k⟫_ℝ = 0 := by
  simpa using (sum_ec_volume_flux_diff mesh (fun _ ↦ v) (fun _ _ n ↦ ⟪v, n⟫_ℝ)
    (fun _ _ _ ↦ 0) κ (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)).symm
private lemma convexOn_weighted_sum_le {ι : Type*} [Fintype ι] {m M D : ℝ}
    {η : ℝ → ℝ} (hη : ConvexOn ℝ (Set.Icc m M) η) (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, x i ∈ Set.Icc m M) (hsum : ∑ i, w i = D) (hD : 0 < D) :
    D * η ((∑ i, w i * x i) / D) ≤ ∑ i, w i * η (x i) := by
  have hjen := hη.map_sum_le (fun i _ ↦ div_nonneg (hw i) hD.le)
    (by rw [← Finset.sum_div, hsum, div_self hD.ne']) fun i _ ↦ hx i
  simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div] at hjen
  exact (le_div_iff₀ hD).mp hjen |>.trans_eq' (by ring)
private lemma time_betaEC_entropy_collapse {q : ℕ} (hq : 1 ≤ q) {ϑ : ℝ → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (dn : ℝ) (u ηu : Fin (q + 1) → ℝ) :
    ∑ r : Fin (q + 1), ∑ k : Fin (q + 1), gllRefWeights q r * (dn * gllRefWeights q k -
        4 * gllDiffMatrix q r k * betaEC ϑ (u r) (u k)) * (ηu k - ηu r) =
      ηu 0 - ηu (Fin.last q) := by
  let Q := stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q)
  have hdn0 : ∑ r, ∑ k, dn * gllRefWeights q r * gllRefWeights q k * (ηu k - ηu r) = 0 :=
    sum_skew_eq_zero _ fun r k ↦ by ring
  have h4 : ∑ r, ∑ k, 2 * Q r k * ηu r = 0 := Finset.sum_eq_zero fun r _ ↦ by
    simp_rw [← Finset.sum_mul, Q, stiffnessMatrix_apply, ← mul_assoc, ← Finset.mul_sum,
      sum_gllDiffMatrix_row, mul_zero, zero_mul]
  have h12 : ∑ r, ∑ k, 4 * Q r k * betaEC ϑ (u r) (u k) * (ηu k - ηu r) =
      (ηu (Fin.last q) - ηu 0) - (∑ r, ∑ k, 2 * Q r k * ηu r) := by
    rw [show ηu (Fin.last q) - ηu 0 = ∑ r, ∑ k, sbpBoundaryOp (q + 1) r k *
        (4 * betaEC ϑ (u k) (u r) * ηu r) from by
      rw [sum_sbpBoundary_diag_mul_time hq, betaEC_self, betaEC_self]; ring]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [show ∑ r, ∑ k, 4 * Q r k * betaEC ϑ (u r) (u k) * ηu k =
        ∑ r, ∑ k, 4 * Q k r * betaEC ϑ (u k) (u r) * ηu r from Finset.sum_comm]
    simp_rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    have hsbp : Q r k + Q k r = sbpBoundaryOp (q + 1) r k := by
      simpa [Q] using congrArg (fun M : Matrix _ _ ℝ ↦ M r k) (gll_sbp_identity hq)
    linear_combination (4 * betaEC ϑ (u k) (u r) * ηu r) * hsbp -
      (4 * Q r k * ηu r) * betaEC_symm_add hϑ (u r) (u k)
  trans (∑ r, ∑ k, dn * gllRefWeights q r * gllRefWeights q k * (ηu k - ηu r)) -
      ∑ r, ∑ k, 4 * Q r k * betaEC ϑ (u r) (u k) * (ηu k - ηu r)
  · simp_rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun k _ ↦ by dsimp only [Q]; rw [stiffnessMatrix_apply]; ring
  · rw [hdn0, h12, h4]; ring
private lemma stDir_entropy_le {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f qFlux : ℝ → Vec2} {η : ℝ → ℝ} {m M Lf pref dk ωk maxRat D u uk : ℝ} (hmM : m < M)
    (hpref : 0 ≤ pref) (hdk : 0 ≤ dk) (hωk : 0 < ωk) (hLf : 0 ≤ Lf) (n : Vec2)
    (hn_pos : 0 < ‖n‖) (hmax_nn : 0 ≤ maxRat) (hrat : |D| ≤ maxRat * ωk)
    (hd_ge : 4 * Lf * entropyRatioBound ϑ m M * maxRat ≤ dk) (hd0_or : dk = 0 → Lf = 0 ∨ D = 0)
    (hη_conv : ConvexOn ℝ (Set.Icc m M) η) (hη_cont : ContinuousOn η (Set.Icc m M))
    (hq_const : Lf = 0 → ∀ w ∈ Set.Icc m M, qFlux w = qFlux u) (hFan : ∀ α > 0, Lf ≤ α →
      ∀ nEff : Vec2, nEff ≠ 0 → ‖nEff‖ = ‖n‖ → η (calU ϑ f u uk nEff α) ≤ (η u +
        olEta ϑ η u uk) / 2 - (qEC ϑ qFlux u uk nEff - ⟪qFlux u, nEff⟫_ℝ) / (2 * α * ‖nEff‖))
    (hu : u ∈ Set.Icc m M) (huk : uk ∈ Set.Icc m M) : (pref * stDirFrac ϑ dk ωk ‖n‖ D u uk) *
      (η (stDirPt ϑ f dk ωk D u uk n) - η u) ≤ pref * ((dk * ωk / 2) * ‖n‖ * (η uk - η u) -
        2 * D * (qEC ϑ qFlux u uk n - ⟪qFlux u, n⟫_ℝ)) := by
  by_cases hd0 : dk = 0
  · simp only [stDirFrac, hd0, ↓reduceIte, mul_zero, zero_mul, zero_div]
    rcases hd0_or hd0 with rfl | rfl <;> [rw [qEC_const_on_Icc hϑ (hq_const rfl) hu huk n]; skip]
    all_goals simp
  by_cases hD0 : D = 0; · simp only [stDirFrac, stDirPt, hd0, hD0, ↓reduceIte]; ring_nf; rfl
  obtain ⟨hα_pos, hLf_le⟩ := stDir_cfl_bound hϑ hmM (lt_of_le_of_ne hdk (Ne.symm hd0)) hωk
    hLf hmax_nn hrat hd_ge hD0
  set s : ℝ := if 0 ≤ D then 1 else -1; set β := betaEC ϑ u uk; set α := dk * ωk / (8 * β * |D|)
  have hβ_pos := (betaEC_pos_and_le_half hϑ u uk).1
  obtain ⟨hDs, hs_ne, hns⟩ := sgn_smul_props D (norm_pos_iff.mp hn_pos)
  have hfan := hFan α hα_pos hLf_le (s • n) hs_ne hns
  rw [show qEC ϑ qFlux u uk (s • n) - ⟪qFlux u, s • n⟫_ℝ = s * (qEC ϑ qFlux u uk n -
      ⟪qFlux u, n⟫_ℝ) by simp only [qEC_eq_ecFlux, ecFlux_smul_dir, inner_smul_right]; ring,
    hns] at hfan
  have hsub : η (calU ϑ f u uk (s • n) α) - η u ≤ β * (η uk - η u) -
      s * (qEC ϑ qFlux u uk n - ⟪qFlux u, n⟫_ℝ) / (2 * α * ‖n‖) := by
    linarith [olEta_sub_le hϑ hη_conv hη_cont hu huk]
  simp only [stDirFrac, stDirPt, hd0, hD0, ↓reduceIte]
  refine (mul_le_mul_of_nonneg_left hsub (mul_nonneg hpref
    (by positivity [hdk, hωk.le, hβ_pos.le, norm_nonneg n]))).trans_eq ?_
  dsimp only [α]; conv_rhs => rw [← hDs]
  field_simp [hd0, hωk.ne', hβ_pos.ne', hn_pos.ne', abs_ne_zero.mpr hD0]; ring
private lemma spaceTime_convex_entropy_core {K : Type*} {p q : ℕ} (mesh : DGSEMMesh K p)
    (hq : 1 ≤ q) {f qFlux : ℝ → Vec2} {hIf QIf : ℝ → ℝ → Vec2 → ℝ} {ϑ η : ℝ → ℝ}
    {m M Lf L₁ L₂ dt dn : ℝ} (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 ≤ dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * maxOffDiagDiffRatio q ≤ dn)
    (hη_conv : ConvexOn ℝ (Set.Icc m M) η) (hη_cont : ContinuousOn η (Set.Icc m M))
    (hq_const : Lf = 0 → ∀ u ∈ Set.Icc m M, ∀ w ∈ Set.Icc m M, qFlux w = qFlux u)
    (hQIf_self : ∀ u ∈ Set.Icc m M, ∀ n : Vec2, ‖n‖ = 1 → QIf u u n = ⟪qFlux u, n⟫_ℝ)
    (hFan : ∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M, ∀ α > 0, Lf ≤ α → ∀ n : Vec2, n ≠ 0 →
      η (calU ϑ f uL uR n α) ≤ (η uL + olEta ϑ η uL uR) / 2 -
        (qEC ϑ qFlux uL uR n - ⟪qFlux uL, n⟫_ℝ) / (2 * α * ‖n‖))
    (hBdry : ∀ u ∈ Set.Icc m M, ∀ uExt ∈ Set.Icc m M, ∀ α > 0, L₁ + L₂ ≤ 2 * α → ∀ n : Vec2,
      ‖n‖ = 1 → η (threePointStep hIf u u uExt n α) ≤ η u - (QIf u uExt n - QIf u u n) / (2 * α))
    {UPrev : DGField K p} {U : STField K p q} (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j r, U κ i j r ∈ Set.Icc m M) (hSol : IsSpaceTimeDGSEMSolution mesh q f
      (ecFlux ϑ f) hIf (ecTimeFlux ϑ) dt dn d UPrev U) (κ : K) :
    dgsemCellAverage mesh κ (fun κ' i j ↦ η (U κ' i j (Fin.last q))) ≤ dgsemCellAverage mesh κ
      (fun κ' i j ↦ η (UPrev κ' i j)) - (dt / dgsemCellMeasure mesh κ) * ∑ r : Fin (q + 1),
      (gllRefWeights q r / 2) * ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k *
      mesh.faceJac κ e k * QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
      (outerTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k) (mesh.faceNormal κ e k) := by
  have hmM : m ≤ M := (hUPrev κ 0 0).1.trans (hUPrev κ 0 0).2; by_cases hm_eq : m = M
  · subst hm_eq
    have hQ : ∀ r e k, QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r) (outerTrace mesh
        (fun κ' i' j' ↦ U κ' i' j' r) κ e k) (mesh.faceNormal κ e k) =
        ⟪qFlux m, mesh.faceNormal κ e k⟫_ℝ := fun r e k ↦ by
      have h1 := le_antisymm (hU κ (edgeNode p e k).1 (edgeNode p e k).2 r).2 (hU _ _ _ _).1
      have h2 := outerTrace_mem_Icc mesh (fun κ' i j ↦ hU κ' i j r) κ e k
      rw [h1, le_antisymm h2.2 h2.1, hQIf_self m ⟨le_rfl, le_rfl⟩ _ (mesh.faceNormal_norm κ e k)]
    simp_rw [hQ, sum_face_const_flux_eq_zero mesh (qFlux m) κ, mul_zero, Finset.sum_const_zero,
      mul_zero, sub_zero]
    exact (dgsemCellAverage_congr mesh κ fun i j ↦ congrArg η <| (le_antisymm
      (hU κ i j (Fin.last q)).2 (hU _ _ _ _).1).trans (le_antisymm (hUPrev κ i j).2
      (hUPrev _ _ _).1).symm).le
  have hm_lt : m < M := lt_of_le_of_ne hmM hm_eq
  obtain ⟨βMin, hβ_pos, hβ_le, hβ_min⟩ := exists_betaEC_lower_bound hϑ hmM
  let αIf : ℝ := max 1 ((L₁ + L₂) / 2)
  have hα_pos : 0 < αIf := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hCFL_If : L₁ + L₂ ≤ 2 * αIf := by linarith [le_max_right (1 : ℝ) ((L₁ + L₂) / 2)]
  have hLf_nn := ((isFluxLipschitzOn_iff f m M Lf).mp hf).1
  obtain ⟨hd_nn, hdn_nn, hd0_Lf⟩ := stViscosity_nonneg_and_Lf_zero mesh hϑ hm_lt hLf_nn hd hdn
  have hfix := (stStepOp_fixedPt_iff mesh hq hϑ hβ_pos hα_pos hdt hdn_nn hd_nn hMono
    UPrev U hU).mpr hSol; have hrat_p : ∀ {k idx₀ : Fin (p + 1)}, k ≠ idx₀ →
      |gllDiffMatrix p idx₀ k| ≤ maxOffDiagDiffRatio p * gllRefWeights p k := fun h ↦
    (div_le_iff₀ (gllRefWeights_pos mesh.hp _)).mp (div_le_maxOffDiagDiffRatio mesh.hp h.symm)
  let tr r e k := outerTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k
  let vol (i j : Fin (p + 1)) := gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j
  let timeTerm i j r := ∑ k, gllRefWeights q r * (dn * gllRefWeights q k -
    4 * gllDiffMatrix q r k * betaEC ϑ (U κ i j r) (U κ i j k)) * (η (U κ i j k) - η (U κ i j r))
  let dirV (uk : Fin (p + 1) → ℝ) (n : Fin (p + 1) → Vec2) (u0 : ℝ) :=
    d κ * ∑ k, (gllRefWeights p k / 2) * ‖n k‖ * (η (uk k) - η u0)
  let dirQ (D uk : Fin (p + 1) → ℝ) (n : Fin (p + 1) → Vec2) (u0 : ℝ) :=
    ∑ k, D k * (qEC ϑ qFlux u0 (uk k) (n k) - ⟪qFlux u0, n k⟫_ℝ)
  let viscTerm i j r := dirV (U κ · j r) (mesh.nXi κ i · j) (U κ i j r) +
    dirV (U κ i · r) (mesh.nEta κ i j) (U κ i j r)
  let qecTerm i j r := dirQ (gllDiffMatrix p i) (U κ · j r) (mesh.nXi κ i · j) (U κ i j r) +
    dirQ (gllDiffMatrix p j) (U κ i · r) (mesh.nEta κ i j) (U κ i j r)
  let bdryTerm i j r := ∑ e, ∑ k, if (i, j) = edgeNode p e k then gllRefWeights p k *
    mesh.faceJac κ e k * (QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r) (tr r e k)
      (mesh.faceNormal κ e k) - ⟪qFlux (U κ (edgeNode p e k).1 (edgeNode p e k).2 r),
        mesh.faceNormal κ e k⟫_ℝ) else 0
  have hnode : ∀ i j : Fin (p + 1), ∀ r : Fin (q + 1), 0 ≤ (if r = 0 then vol i j *
      (η (UPrev κ i j) - η (U κ i j r)) else 0) + vol i j * timeTerm i j r +
      (gllRefWeights q r * dt / 2) * (gllRefWeights p i * gllRefWeights p j * viscTerm i j r -
        2 * gllRefWeights p i * gllRefWeights p j * qecTerm i j r - bdryTerm i j r) := by
    intro i j r; have hden : 0 < stDenom mesh βMin αIf q dt dn d κ i j r :=
      zero_lt_one.trans_le (stCoeff_nonneg mesh hq hβ_pos hα_pos hdt hdn_nn hd_nn κ i j r).2.2
    have hwp := stWeight_nonneg_and_stPoint_mem mesh hq hϑ hm_lt hβ_pos hβ_le hβ_min hα_pos
      hCFL_If hdt hf hMono hd hdn UPrev U hUPrev hU κ i j r
    have hjen := convexOn_weighted_sum_le hη_conv _ _ (fun t ↦ (hwp t).1) (fun t ↦ (hwp t).2)
      (stWeight_sum_eq_stDenom mesh ϑ βMin αIf dt dn d U κ i j r) hden
    rw [stWeight_mul_stPoint_sum mesh hq hϑ hm_lt hβ_pos hα_pos hdt hdn_nn hf hd UPrev U hU
        κ i j r, mul_div_cancel_left₀ _ hden.ne', hfix κ i j r, ← stWeight_sum_eq_stDenom mesh
        ϑ βMin αIf dt dn d U κ i j r, Finset.sum_mul, ← sub_nonneg, ← Finset.sum_sub_distrib]
      at hjen; simp_rw [← mul_sub, sum_stTerm, stWeight, stPoint] at hjen
    set pref := gllRefWeights q r * dt / (2 * mesh.jac κ i j)
    have hpref : 0 ≤ pref := div_nonneg (mul_nonneg (gllRefWeights_pos hq r).le hdt)
      (by linarith [jac_pos_of_mesh mesh κ i j])
    have hdir_sum : ∀ (idx₀ : Fin (p + 1)) (D uk : Fin (p + 1) → ℝ) (n : Fin (p + 1) → Vec2),
        (∀ k ≠ idx₀, |D k| ≤ maxOffDiagDiffRatio p * gllRefWeights p k) → (∀ k, 0 < ‖n k‖) →
        (∀ k, uk k ∈ Set.Icc m M) → uk idx₀ = U κ i j r →
        ∑ k, (if k = idx₀ then (0 : ℝ) else stDirWeight ϑ pref (d κ) (gllRefWeights p k) ‖n k‖
          (D k) βMin (U κ i j r) (uk k) true * (η (if k = idx₀ then U κ i j r else stDirPt ϑ f
            (d κ) (gllRefWeights p k) (D k) (U κ i j r) (uk k) (n k)) - η (U κ i j r))) ≤
          pref * (dirV uk n (U κ i j r) - 2 * dirQ D uk n (U κ i j r)) := fun idx₀ D uk n hrat
        hn huk huk0 ↦ by
      rw [show pref * (dirV uk n (U κ i j r) - 2 * dirQ D uk n (U κ i j r)) = ∑ k, pref *
          (d κ * gllRefWeights p k / 2 * ‖n k‖ * (η (uk k) - η (U κ i j r)) -
            2 * D k * (qEC ϑ qFlux (U κ i j r) (uk k) (n k) - ⟪qFlux (U κ i j r), n k⟫_ℝ)) by
        dsimp only [dirV, dirQ]; simp_rw [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      refine Finset.sum_le_sum fun k _ ↦ ?_; by_cases hk : k = idx₀
      · rw [hk, huk0, qEC_self hϑ]; simp
      simp only [hk, ↓reduceIte, stDirWeight]
      exact stDir_entropy_le hϑ hm_lt hpref (hd_nn κ) (gllRefWeights_pos mesh.hp k) hLf_nn (n k)
        (hn k) (maxOffDiagDiffRatio_nonneg p) (hrat k hk) (hd κ) (fun h ↦ Or.inl (hd0_Lf κ h))
        hη_conv hη_cont (fun h0 w hw ↦ hq_const h0 _ (hU κ i j r) w hw)
        (fun α hα hL nEff hnEff _ ↦ hFan _ (hU κ i j r) _ (huk k) α hα hL nEff hnEff)
        (hU κ i j r) (huk k)
    have hXY' := (add_le_add (hdir_sum i (gllDiffMatrix p i) (U κ · j r) (mesh.nXi κ i · j)
        (fun _ h ↦ hrat_p h) (mesh.nXi_pos κ i · j) (hU κ · j r) rfl)
      (hdir_sum j (gllDiffMatrix p j) (U κ i · r) (mesh.nEta κ i j) (fun _ h ↦ hrat_p h)
        (mesh.nEta_pos κ i j) (hU κ i · r) rfl)).trans_eq
      (c := pref * (viscTerm i j r - 2 * qecTerm i j r)) (by dsimp only [viscTerm, qecTerm]; ring)
    have hB : ∑ e, ∑ k, stCoeffB mesh αIf q dt κ i j r e k * (η (threePointStep hIf (U κ i j r)
        (U κ i j r) (tr r e k) (mesh.faceNormal κ e k) αIf) - η (U κ i j r)) ≤
        -((gllRefWeights q r * dt / (2 * vol i j)) * bdryTerm i j r) := by
      dsimp only [bdryTerm, vol]; simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hbp : (i, j) = edgeNode p e k; swap; · simp [stCoeffB, hbp]
      have ⟨h1, h2⟩ := Prod.ext_iff.mp hbp.symm
      have hb := hBdry (U κ i j r) (hU κ i j r) (tr r e k) (outerTrace_mem_Icc mesh
        (fun κ' i j ↦ hU κ' i j r) κ e k) αIf hα_pos hCFL_If (mesh.faceNormal κ e k)
        (mesh.faceNormal_norm κ e k)
      rw [hQIf_self _ (hU κ i j r) _ (mesh.faceNormal_norm κ e k)] at hb
      have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right hb (η (U κ i j r)))
        ((stCoeff_nonneg mesh hq hβ_pos hα_pos hdt hdn_nn hd_nn κ i j r).2.1 e k)
      simp only [stCoeffB, hbp, h1, h2, ↓reduceIte] at hm ⊢
      exact hm.trans_eq (by field_simp [hα_pos.ne', (gllRefWeights_pos mesh.hp i).ne',
        (gllRefWeights_pos mesh.hp j).ne', (jac_pos_of_mesh mesh κ i j).ne']; ring)
    dsimp only [tr] at hB; simp only [sub_self, mul_zero, add_zero, ite_mul, one_mul,
      zero_mul] at hjen
    rw [show (∑ k, if k = r then (0 : ℝ) else gllRefWeights q r * (dn * gllRefWeights q k -
        4 * gllDiffMatrix q r k * betaEC ϑ (U κ i j r) (U κ i j k)) * (η (U κ i j k) -
        η (U κ i j r))) = timeTerm i j r from Finset.sum_congr rfl fun k _ ↦ by
      split_ifs with h <;> simp [h]] at hjen
    have hvp : vol i j * pref = gllRefWeights p i * gllRefWeights p j * (gllRefWeights q r * dt /
        2) := by dsimp only [vol, pref]; field_simp [(jac_pos_of_mesh mesh κ i j).ne']
    have hvb : vol i j * (gllRefWeights q r * dt / (2 * vol i j)) =
        gllRefWeights q r * dt / 2 := by
      dsimp only [vol]; rw [mul_div_assoc', mul_comm _ (gllRefWeights q r * dt),
        mul_div_mul_right _ _ (cellVol_pos mesh κ i j).ne']
    refine (mul_nonneg (cellVol_pos mesh κ i j).le (by linarith :
        0 ≤ (if r = 0 then η (UPrev κ i j) - η (U κ i j r) else 0) + timeTerm i j r +
          pref * (viscTerm i j r - 2 * qecTerm i j r) -
          (gllRefWeights q r * dt / (2 * vol i j)) * bdryTerm i j r)).trans_eq ?_
    rw [mul_sub, mul_add, mul_add, ← mul_assoc (vol i j) pref, hvp,
      ← mul_assoc (vol i j) (_ / _), hvb]; dsimp only [vol]; split_ifs <;> ring
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ Finset.sum_le_sum (s := Finset.univ)
    fun j _ ↦ Finset.sum_le_sum (s := Finset.univ) fun r _ ↦ hnode i j r
  simp only [Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hsum
  have hT_all : (∑ i, ∑ j, vol i j * (η (UPrev κ i j) - η (U κ i j 0))) + (∑ i, ∑ j, ∑ r : Fin
        (q + 1), vol i j * timeTerm i j r) = dgsemCellMeasure mesh κ * (dgsemCellAverage mesh κ
        (fun κ' i j ↦ η (UPrev κ' i j)) - dgsemCellAverage mesh κ (fun κ' i j ↦
        η (U κ' i j (Fin.last q)))) := by
    rw [dgsemCellMeasure_mul_average_sub, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib.symm.trans
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [← Finset.mul_sum, time_betaEC_entropy_collapse hq hϑ]; dsimp only [vol]; ring
  have hS_all : ∑ i, ∑ j, ∑ r : Fin (q + 1), (gllRefWeights q r * dt / 2) * (gllRefWeights p i *
        gllRefWeights p j * viscTerm i j r - 2 * gllRefWeights p i * gllRefWeights p j *
        qecTerm i j r - bdryTerm i j r) = -(dt * ∑ r : Fin (q + 1), (gllRefWeights q r / 2) *
        ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
          QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r) (tr r e k)
            (mesh.faceNormal κ e k)) := by
    rw [sum_swap_3, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have hV0 : ∑ i, ∑ j, gllRefWeights p i * gllRefWeights p j * viscTerm i j r = 0 := by
      have h0 := congrArg ((1 / 2 : ℝ) * ·)
        (sum_graphViscosity_skew_diff_eq_zero mesh d (fun i j ↦ η (U κ i j r)) κ)
      rw [mul_zero] at h0; dsimp only [viscTerm, dirV]
      simp_rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum] at h0 ⊢
      exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring).trans h0
    have hQ0 := sum_ec_volume_flux_diff mesh qFlux (qEC ϑ qFlux) (fun κ' i j ↦ U κ' i j r) κ
      (fun _ _ _ ↦ qEC_symm ϑ qFlux _ _ _) (fun _ _ ↦ qEC_self hϑ qFlux _ _)
    dsimp only [qecTerm, dirQ, bdryTerm]; rw [hV0, hQ0]
    simp_rw [sum_ij_edgeSide_ite_eq, mul_sub, Finset.sum_sub_distrib]; ring
  rw [hT_all, hS_all] at hsum; have hvol := dgsemCellMeasure_pos mesh κ
  refine (mul_le_mul_iff_of_pos_left hvol).mp ?_
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hvol.ne']; linarith

/-- **Theorem 4.4 (`th:ES_sol_st_DGSEM`)**: every `[m, M]`-valued solution to the space-time
implicit DGSEM with graph viscosities `hd`, `hdn` satisfies the discrete cellwise entropy
inequality for every smooth convex entropy pair `(η, qFlux)` on `[m, M]`. -/
theorem spaceTimeDGSEMSolution_entropy_ineq {K : Type*} {p q : ℕ} (mesh : DGSEMMesh K p)
    (hq : 1 ≤ q) {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {ϑ η : ℝ → ℝ}
    {qFlux : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf L₁ L₂ dt dn : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hPair : IsSmoothEntropyPair f m M η qFlux) (hdt : 0 ≤ dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * maxOffDiagDiffRatio q ≤ dn)
    {UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    {U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j r, U κ i j r ∈ Set.Icc m M)
    (hSol : IsSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ) dt dn d UPrev U)
    (κ : K) :
    dgsemCellAverage mesh κ (fun κ' i j ↦ η (U κ' i j (Fin.last q))) ≤
      dgsemCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) -
        (dt / dgsemCellMeasure mesh κ) *
          ∑ r : Fin (q + 1), (gllRefWeights q r / 2) *
            ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
              numericalEntropyFlux f qFlux hIf η m M
                (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
                (outerTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k)
                (mesh.faceNormal κ e k) := by
  obtain ⟨hη_conv, hη_cont⟩ := convexOn_of_isSmoothEntropyPair hPair
  obtain ⟨hcd, hη''_nn, hq_ibp⟩ := (isSmoothEntropyPair_iff f m M η qFlux).mp hPair
  have hcd1 : ContDiff ℝ 1 (deriv η) := (contDiff_succ_iff_deriv.mp hcd).2.2
  have hη''_cont : ContinuousOn (deriv (deriv η)) (Set.Icc m M) :=
    (hcd1.continuous_deriv le_rfl).continuousOn
  refine spaceTime_convex_entropy_core mesh hq hϑ hf hMono hdt d hd hdn hη_conv hη_cont
    (fun h0 u hu w hw ↦ smoothEntropy_q_eq_of_lipschitz_zero (h0 ▸ hf) hPair hw hu)
    (fun u hu n hn ↦ numericalEntropyFlux_self_of_ibp (hMono.toScalar hn)
      (fun x _ ↦ (hcd1.differentiable one_ne_zero).differentiableAt.hasDerivAt.hasDerivWithinAt)
      hη''_cont hu ?_)
    (fun uL huL uR huR α hα hL n hn ↦ hec_over_fan_entropy hϑ hf hPair hn hα hL huL huR)
    (fun u hu uExt huExt α hα hCFL n hn ↦ threePointStep_entropy_le_of_contDiff
      (hMono.toScalar hn) hα hCFL hcd hη''_nn hu hu huExt) hUPrev hU hSol κ
  have hint : IntervalIntegrable (fun w ↦ deriv (deriv η) w • f w) volume m u :=
    ((hη''_cont.smul (continuousOn_of_isFluxLipschitzOn hf)).mono
      (Set.uIcc_subset_Icc ⟨le_rfl, hu.1.trans hu.2⟩ hu)).intervalIntegrable
  have hlin : ⟪∫ w in m..u, deriv (deriv η) w • f w, n⟫_ℝ =
      ∫ w in m..u, deriv (deriv η) w * ⟪f w, n⟫_ℝ := by
    have hcomp := (innerSL ℝ n).intervalIntegral_comp_comm hint
    simp only [innerSL_apply_apply] at hcomp; rw [real_inner_comm, ← hcomp]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      rw [real_inner_smul_right, real_inner_comm n]
  rw [hq_ibp m ⟨le_rfl, hu.1.trans hu.2⟩ u hu, inner_sub_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, hlin]

/-- Global discrete entropy stability for every smooth convex entropy pair `(η, qFlux)` on any
finite watertight mesh `[Fintype K]`. -/
theorem spaceTimeDGSEMSolution_entropy_ineq_global {K : Type*} [Fintype K] {p q : ℕ}
    (mesh : DGSEMMesh K p) (hq : 1 ≤ q) {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {ϑ η : ℝ → ℝ}
    {qFlux : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf L₁ L₂ dt dn : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hPair : IsSmoothEntropyPair f m M η qFlux) (hdt : 0 ≤ dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * maxOffDiagDiffRatio q ≤ dn)
    {UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    {U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j r, U κ i j r ∈ Set.Icc m M)
    (hSol : IsSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ) dt dn d UPrev U) :
    ∑ κ : K, dgsemCellMeasure mesh κ *
        dgsemCellAverage mesh κ (fun κ' i j ↦ η (U κ' i j (Fin.last q))) ≤
      ∑ κ : K, dgsemCellMeasure mesh κ *
        dgsemCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) :=
  spaceTime_global_sum_of_cell_ineq mesh dt η (numericalEntropyFlux f qFlux hIf η m M) UPrev U
    (spaceTimeDGSEMSolution_entropy_ineq mesh hq hϑ hf hMono hPair hdt d hd hdn hUPrev hU hSol)
    fun κ e k r ↦ numericalEntropyFlux_conservative (hMono.toScalar (mesh.faceNormal_norm κ e k))
      (hU _ _ _ r) (outerTrace_mem_Icc mesh (fun κ' i j ↦ hU κ' i j r) κ e k)

/-- **Kružkov entropy inequality (Section 4 remark, L995–998)**: for `Kval ∈ [m, M]`, any
`[m, M]` solution to the space-time implicit DGSEM with graph viscosities `hd`, `hdn` satisfies
the discrete Kružkov cellwise entropy inequality for `kruzkovEntropy Kval`. -/
theorem spaceTimeDGSEMSolution_kruzkov_ineq {K : Type*} {p q : ℕ} (mesh : DGSEMMesh K p)
    (hq : 1 ≤ q) {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {ϑ : ℝ → ℝ}
    {m M Lf L₁ L₂ dt dn : ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    (hf : IsFluxLipschitzOn f m M Lf) (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hdt : 0 ≤ dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * maxOffDiagDiffRatio q ≤ dn)
    {UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    {U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j r, U κ i j r ∈ Set.Icc m M)
    (hSol : IsSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ) dt dn d UPrev U)
    {Kval : ℝ} (hK : Kval ∈ Set.Icc m M) (κ : K) :
    dgsemCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (U κ' i j (Fin.last q))) ≤
      dgsemCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (UPrev κ' i j)) -
        (dt / dgsemCellMeasure mesh κ) *
          ∑ r : Fin (q + 1), (gllRefWeights q r / 2) *
            ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
              kruzkovNumericalFlux hIf Kval
                (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
                (outerTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k)
                (mesh.faceNormal κ e k) := by
  obtain ⟨hconv, hcont⟩ := convexOn_kruzkovEntropy m M Kval
  refine spaceTime_convex_entropy_core mesh hq hϑ hf hMono hdt d hd hdn hconv hcont
    (fun h0 u hu w hw ↦ by
      simp only [kruzkovFlux_apply, flux_const_on_Icc_of_Lf_zero (h0 ▸ hf) hw hK,
        flux_const_on_Icc_of_Lf_zero (h0 ▸ hf) hu hK, sub_self, smul_zero])
    (fun u hu n hn ↦ by
      simpa only [kruzkovFlux_apply] using kruzkovNumericalFlux_self (hMono.toScalar hn) hu hK)
    (fun uL huL uR huR α hα hL n hn ↦ hec_over_fan_kruzkov hϑ hf hn hα hL huL huR Kval)
    (fun u hu uExt huExt α hα hCFL n hn ↦ by
      simpa only [kruzkovEntropy_apply] using
        threePointStep_kruzkov_le (hMono.toScalar hn) hα hCFL hu hu huExt Kval) hUPrev hU hSol κ

private lemma kruzkov_outside_props (hIf : ℝ → ℝ → Vec2 → ℝ) {m M Kval : ℝ} (hmM : m ≤ M)
    (hK : Kval ∉ Set.Icc m M) : let c : ℝ := if Kval < m then 1 else -1
    (∀ u ∈ Set.Icc m M, kruzkovEntropy Kval u = c * (u - Kval)) ∧ (∀ u₁ ∈ Set.Icc m M,
      ∀ u₂ ∈ Set.Icc m M, ∀ n : Vec2, kruzkovNumericalFlux hIf Kval u₁ u₂ n =
        c * (hIf u₁ u₂ n - hIf Kval Kval n)) := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hK; rcases hK with hKm | hMK
  · simp only [hKm, ↓reduceIte, kruzkovEntropy_apply, kruzkovNumericalFlux_apply]
    refine ⟨fun u hu ↦ by rw [abs_of_nonneg (by linarith [hu.1]), one_mul],
      fun u₁ h1 u₂ h2 n ↦ ?_⟩
    rw [max_eq_left (by linarith [h1.1]), max_eq_left (by linarith [h2.1]),
      min_eq_right (by linarith [h1.1]), min_eq_right (by linarith [h2.1]), one_mul]
  · have hnot : ¬Kval < m := fun h ↦ by linarith
    simp only [hnot, ↓reduceIte, kruzkovEntropy_apply, kruzkovNumericalFlux_apply]
    refine ⟨fun u hu ↦ by rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.2])]; ring,
      fun u₁ h1 u₂ h2 n ↦ ?_⟩
    rw [max_eq_right (by linarith [h1.2]), max_eq_right (by linarith [h2.2]),
      min_eq_left (by linarith [h1.2]), min_eq_left (by linarith [h2.2])]; ring
private lemma spaceTime_kruzkov_outside_Icc {K : Type*} {p q : ℕ} (mesh : DGSEMMesh K p)
    (hq : 1 ≤ q) {f : ℝ → Vec2} {hIf QIf : ℝ → ℝ → Vec2 → ℝ} {ϑ : ℝ → ℝ} {m M dt dn : ℝ}
    {d : K → ℝ} (hϑ : IsStrictConvexEntropy ϑ) {UPrev : DGField K p} {U : STField K p q}
    (hSol : IsSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ) dt dn d UPrev U)
    (κ : K) (Kval c : ℝ) (v : Vec2)
    (hK_ord : ∀ u ∈ Set.Icc m M, kruzkovEntropy Kval u = c * (u - Kval))
    (hUPrev : ∀ κ' i j, UPrev κ' i j ∈ Set.Icc m M) (hU : ∀ κ' i j r, U κ' i j r ∈ Set.Icc m M)
    (hQ_eq : ∀ r e k, QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r) (outerTrace mesh
        (fun κ' i' j' ↦ U κ' i' j' r) κ e k) (mesh.faceNormal κ e k) = c * hIf (U κ
        (edgeNode p e k).1 (edgeNode p e k).2 r) (outerTrace mesh (fun κ' i' j' ↦ U κ' i' j' r)
        κ e k) (mesh.faceNormal κ e k) - ⟪v, mesh.faceNormal κ e k⟫_ℝ) :
    dgsemCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (U κ' i j (Fin.last q))) ≤
      dgsemCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (UPrev κ' i j)) -
        (dt / dgsemCellMeasure mesh κ) * ∑ r : Fin (q + 1), (gllRefWeights q r / 2) *
          ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
            QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r) (outerTrace mesh
              (fun κ' i' j' ↦ U κ' i' j' r) κ e k) (mesh.faceNormal κ e k) := by
  have hcell := spaceTime_cellAverage_eq mesh hq f (ecFlux ϑ f) hIf (ecTimeFlux ϑ) dt dn d UPrev
    U hSol κ (fun _ _ _ _ ↦ by rw [mesh.nXi_symm, ecFlux_symm]) (fun _ _ _ _ ↦ by
      rw [mesh.nEta_symm, ecFlux_symm]) (fun _ _ _ _ ↦ ecFlux_self hϑ _ _ _) (fun _ _ _ _ ↦
      ecTimeFlux_symm ϑ _ _) (fun _ _ _ ↦ ecTimeFlux_self hϑ _)
  have havg : ∀ A : DGField K p, (∀ i j, A κ i j ∈ Set.Icc m M) → dgsemCellAverage mesh κ
      (fun κ' i j ↦ kruzkovEntropy Kval (A κ' i j)) = c * (dgsemCellAverage mesh κ A - Kval) :=
    fun A hA ↦ by
      rw [dgsemCellAverage_congr mesh κ (U := fun κ' i j ↦ kruzkovEntropy Kval (A κ' i j))
          (V := c • (A - fun _ _ _ ↦ Kval)) fun i j ↦ (hK_ord _ (hA i j)).trans (by simp),
        dgsemCellAverage_smul, dgsemCellAverage_sub, dgsemCellAverage_const]
  rw [havg _ (fun i j ↦ hU κ i j (Fin.last q)), havg UPrev (fun i j ↦ hUPrev κ i j), hcell]
  simp_rw [hQ_eq, mul_sub, Finset.sum_sub_distrib, sum_face_const_flux_eq_zero mesh v κ,
    sub_zero, mul_left_comm (gllRefWeights p _ * mesh.faceJac κ _ _) c, ← Finset.mul_sum,
    mul_left_comm (gllRefWeights q _ / 2) c, ← Finset.mul_sum]; exact le_of_eq (by ring)

/-- Arbitrary-threshold cellwise Kružkov entropy inequality for any `Kval : ℝ`, assuming diagonal
consistency of `hIf` at `Kval`. -/
theorem spaceTimeDGSEMSolution_kruzkov_ineq_of_consistent {K : Type*} {p q : ℕ}
    (mesh : DGSEMMesh K p) (hq : 1 ≤ q) {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {ϑ : ℝ → ℝ}
    {m M Lf L₁ L₂ dt dn : ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    (hf : IsFluxLipschitzOn f m M Lf) (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hdt : 0 ≤ dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * maxOffDiagDiffRatio q ≤ dn)
    {UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    {U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j r, U κ i j r ∈ Set.Icc m M)
    (hSol : IsSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ) dt dn d UPrev U)
    (Kval : ℝ)
    (hKcons : ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → hIf Kval Kval n = ⟪f Kval, n⟫_ℝ)
    (κ : K) :
    dgsemCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (U κ' i j (Fin.last q))) ≤
      dgsemCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (UPrev κ' i j)) -
        (dt / dgsemCellMeasure mesh κ) *
          ∑ r : Fin (q + 1), (gllRefWeights q r / 2) *
            ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
              kruzkovNumericalFlux hIf Kval
                (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
                (outerTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k)
                (mesh.faceNormal κ e k) := by
  by_cases hK : Kval ∈ Set.Icc m M
  · exact spaceTimeDGSEMSolution_kruzkov_ineq mesh hq hϑ hf hMono hdt d hd hdn hUPrev hU hSol hK κ
  obtain ⟨hk1, hk2⟩ := kruzkov_outside_props hIf ((hUPrev κ 0 0).1.trans (hUPrev κ 0 0).2) hK
  refine spaceTime_kruzkov_outside_Icc mesh hq hϑ hSol κ Kval (if Kval < m then 1 else -1)
    ((if Kval < m then (1 : ℝ) else -1) • f Kval) hk1 hUPrev hU fun r e k ↦ ?_
  rw [hk2 _ (hU κ (edgeNode p e k).1 (edgeNode p e k).2 r) _
      (outerTrace_mem_Icc mesh (fun κ' i j ↦ hU κ' i j r) κ e k),
    hKcons _ (mesh.faceNormal_norm κ e k), real_inner_smul_left]; ring

/-- Global Kružkov entropy stability for any threshold `Kval : ℝ` on any finite watertight mesh
`[Fintype K]`, without requiring diagonal consistency outside `[m, M]`. -/
theorem spaceTimeDGSEMSolution_kruzkov_ineq_global {K : Type*} [Fintype K] {p q : ℕ}
    (mesh : DGSEMMesh K p) (hq : 1 ≤ q) {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {ϑ : ℝ → ℝ}
    {m M Lf L₁ L₂ dt dn : ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    (hf : IsFluxLipschitzOn f m M Lf) (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hdt : 0 ≤ dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * maxOffDiagDiffRatio q ≤ dn)
    {UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    {U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j r, U κ i j r ∈ Set.Icc m M)
    (hSol : IsSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ) dt dn d UPrev U)
    (Kval : ℝ) :
    ∑ κ : K, dgsemCellMeasure mesh κ *
        dgsemCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (U κ' i j (Fin.last q))) ≤
      ∑ κ : K, dgsemCellMeasure mesh κ *
        dgsemCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (UPrev κ' i j)) := by
  by_cases hK_ne : Nonempty K; swap
  · have := not_nonempty_iff.mp hK_ne; simp only [Finset.univ_eq_empty, Finset.sum_empty, le_refl]
  obtain ⟨κ₀⟩ := hK_ne; have hmM : m ≤ M := (hUPrev κ₀ 0 0).1.trans (hUPrev κ₀ 0 0).2
  by_cases hK : Kval ∈ Set.Icc m M
  · exact spaceTime_global_sum_of_cell_ineq mesh dt (kruzkovEntropy Kval)
      (kruzkovNumericalFlux hIf Kval) UPrev U (spaceTimeDGSEMSolution_kruzkov_ineq mesh hq hϑ hf
        hMono hdt d hd hdn hUPrev hU hSol hK) fun κ e k r ↦ kruzkovNumericalFlux_conservative
        (hMono.toScalar (mesh.faceNormal_norm κ e k)) (hU _ _ _ r)
        (outerTrace_mem_Icc mesh (fun κ' i j ↦ hU κ' i j r) κ e k) hK
  refine spaceTime_global_sum_of_cell_ineq mesh dt (kruzkovEntropy Kval)
    (fun a b n ↦ (if Kval < m then (1 : ℝ) else -1) * hIf a b n) UPrev U
    (fun κ ↦ spaceTime_kruzkov_outside_Icc mesh hq hϑ (QIf := fun a b n ↦
        (if Kval < m then (1 : ℝ) else -1) * hIf a b n) hSol κ Kval
      (if Kval < m then 1 else -1) 0 (kruzkov_outside_props hIf hmM hK).1 hUPrev hU
      fun _ _ _ ↦ by rw [inner_zero_left, sub_zero]) fun κ e k r ↦ by
    rw [(hMono.toScalar (mesh.faceNormal_norm κ e k)).conservative (hU _ _ _ r)
      (outerTrace_mem_Icc mesh (fun κ' i j ↦ hU κ' i j r) κ e k)]; ring

end Papers.arxiv_2406_14317
