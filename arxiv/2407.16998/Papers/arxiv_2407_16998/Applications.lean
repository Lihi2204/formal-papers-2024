module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard Heaton, "Proximal Projection Method
   for Stable Linearly Constrained Optimization", arXiv:2407.16998,
   https://arxiv.org/abs/2407.16998. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MatrixShrinkage
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Papers.arxiv_2407_16998.Algorithm

import PaperLib.Optimization.MonotoneOperator.DouglasRachford
import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
import PaperLib.Optimization.VariationalAnalysis.RelativeInteriorSubdiff

/-!
# Proximal Projection Applications: Basis Pursuit, SPCP, and Matrix Completion

Formalization of Sections 3.1, 3.2, and 3.4 and Appendix C.2 and C.4 of Howard Heaton, *Proximal
Projection Method for Stable Linearly Constrained Optimization* (`arXiv:2407.16998v2`), covering
Basis Pursuit (`(BP)`), Stable Principal Component Pursuit (`(SPCP)`, Lemma 1, Algorithm 3, and
the Line 6 and Appendix C.2 errata witnesses), and Stable Matrix Completion (`(SMC)`, Lemma 3 and
Algorithm 5), under standard Lean axioms.

## Main declarations

- **Basis Pursuit (Section 3.1)**: `bpObj`, `condC1_bpObj`, `isCoercive_bpObj`, `realSgn`,
  `shrinkScalar`, `shrinkScalar_eq_softThreshold`, `shrinkVec`, `shrinkVec_eq_softThreshold`,
  `proxOp_bpObj_eq_shrinkVec`, `ppBasisPursuitIterZ`, `ppBasisPursuitIterX`,
  `ppBasisPursuitIterZ_succ`, `tendsto_ppBasisPursuit`.
- **Matrix vectorization bridges**: `matToVec`, `matOfVec`, `spcpIdxEquiv`, `spcpToVec`,
  `spcpOfVec`, `spcpLin`, `spcpLinMat`, `smcMaskLin`, `smcMaskMat`.
- **Stable Principal Component Pursuit (Section 3.2)**: `matrixEntryL1`, `spcpObj`,
  `spcpConstraintSet`, `IsSpcpMinimizer`, `svt`, `svt_eq_svd`, `isMin_svt`, `shrinkMat`,
  `isMin_shrinkMat`, `spcpMu`, `spcpProjStep`, `spcpProjStep_mem_spcpConstraintSet`,
  `spcpProjStep_inner_nonpos`, `spcpProjStep_isMinOn`, `spcpProjStep_eq_projConstraint`,
  `ppSpcpIterZ`, `ppSpcpIter`, `ppSpcpIter_feasible`, `tendsto_ppSpcpIter`,
  `exists_counterexample_alg3_spcp_old_iterates`, `ppSpcpIterZ_succ_eq`,
  `exists_counterexample_spcp_eq43_and_pg`.
- **Stable Matrix Completion (Section 3.4)**: `projMask`, `projMaskCompl`,
  `projMask_add_projMaskCompl`, `frobenius_inner_projMask_projMaskCompl`, `smcConstraintSet`,
  `IsSmcMinimizer`, `smcProjStep`, `smcProjStep_mem_smcConstraintSet`,
  `smcProjStep_inner_nonpos`, `smcProjStep_isMinOn`, `smcProjStep_eq_projConstraint`,
  `ppSmcIterZ`, `ppSmcIter`, `ppSmcIter_feasible`, `tendsto_ppSmcIter`.

## Source correspondence

- `main-v2.tex`:
  - Section 3.1:
    - Eq. (11): `bpObj`, `condC1_bpObj`, `isCoercive_bpObj`.
    - Eq. (12): `realSgn`, `shrinkScalar`, `shrinkScalar_eq_softThreshold`,
      `shrinkVec`, `shrinkVec_eq_softThreshold`, `proxOp_bpObj_eq_shrinkVec`.
    - Algorithm 1 specialization: `ppBasisPursuitIterZ`,
      `ppBasisPursuitIterX`, `ppBasisPursuitIterZ_succ`, `tendsto_ppBasisPursuit`.
  - Section 3.2 & Appendix C.2:
    - Eq. (14): `matrixEntryL1`, `spcpObj`, `spcpConstraintSet`,
      `IsSpcpMinimizer`.
    - Eq. (15) & Eq. (41): `svt`, `svt_eq_svd`,
      `isMin_svt`, `shrinkMat`, `isMin_shrinkMat`.
    - Lemma 1: `spcpMu`, `spcpProjStep`,
      `spcpProjStep_mem_spcpConstraintSet`, `spcpProjStep_inner_nonpos`, `spcpProjStep_isMinOn`,
      `spcpProjStep_eq_projConstraint`.
    - Algorithm 3, Eqs. (43a)--(43b), Remark "Similarity of PP to Proximal
      Gradient": `ppSpcpIterZ`, `ppSpcpIter`, `ppSpcpIter_feasible`, `tendsto_ppSpcpIter`,
      `exists_counterexample_alg3_spcp_old_iterates`, `ppSpcpIterZ_succ_eq`,
      `exists_counterexample_spcp_eq43_and_pg`.
  - Section 3.4 & Appendix C.4:
    - Eq. (19)--(20): `projMask`,
      `projMaskCompl`, `projMask_add_projMaskCompl`, `frobenius_inner_projMask_projMaskCompl`,
      `smcConstraintSet`, `IsSmcMinimizer`.
    - Lemma 3: `smcProjStep`,
      `smcProjStep_mem_smcConstraintSet`, `smcProjStep_inner_nonpos`, `smcProjStep_isMinOn`,
      `smcProjStep_eq_projConstraint`.
    - Algorithm 5: `ppSmcIterZ`, `ppSmcIter`, `ppSmcIter_feasible`,
      `tendsto_ppSmcIter`.

## Formalization Notes

- Section 3.2, Algorithm 3, Line 6:
  computes $\mu$ using the prior iterates $X_L + X_S - M$ rather than the newly updated
  $Z_L + Z_S - M$ required by Lemma 1. Because $X_L + X_S - M$
  already satisfies $\|X_L + X_S - M\|_F \le \varepsilon$ (and vanishes at initialization
  $(Z_L, Z_S, X_L, X_S) = (M, 0, M, 0)$), the literal Line 6 formula sets $\mu = 0$ and produces
  infeasible iterates; see `exists_counterexample_alg3_spcp_old_iterates`.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_2407_16998

/-! ### Private Variational and Algebraic Helpers -/

section PrivateHelpers

private lemma continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have hgen : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦
    Finset.induction_on s (by simpa using continuous_const) fun a t hat ih ↦ by
      simp_rw [Finset.sum_insert hat]; exact (hf a).add ih
  exact hgen Finset.univ
private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
      have ht : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert hat, Finset.sum_insert hat, add_sq]
      nlinarith [hf a (Finset.mem_insert_self a t), Finset.sum_nonneg ht, ih ht]
private lemma condC1_of_continuous_convexOn {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hcont : Continuous g) (hconv : ConvexOn ℝ Set.univ g) : CondC1 (fun x ↦ (g x : EReal)) := by
  refine ⟨(continuous_coe_real_ereal.comp hcont).lowerSemicontinuous, ?_,
    ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩⟩
  rintro ⟨u, ru⟩ hu ⟨v, rv⟩ hv a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul] at hu hv ⊢
  exact (hconv.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb))
private lemma condC3_of_exists_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (hy : A.toEuclideanLin y = b) : CondC3 A b ε :=
  ⟨y, fun _ ↦ hy, fun hpos ↦ by rw [hy, sub_self, norm_zero]; exact hpos⟩
private lemma condC5_of_eq_univ {m n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ}
    (hdom : ∀ z, f z ≠ ⊤) (hC3 : CondC3 A b ε) : CondC5 f A b ε := by
  obtain ⟨y, hy0, hypos⟩ := hC3; refine ⟨y, ?_, hy0, hypos⟩
  rw [Set.eq_univ_of_forall (s := {z | f z ≠ ⊤}) hdom, mem_intrinsicInterior]
  exact ⟨⟨y, subset_affineSpan ℝ Set.univ (Set.mem_univ y)⟩,
    by rw [Set.preimage_univ, interior_univ]; trivial, rfl⟩
private lemma isCoercive_of_mul_norm_le {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    {c : ℝ} (hc : 0 < c) (hg : ∀ x : EuclideanSpace ℝ (Fin N), c * ‖x‖ ≤ g x) :
    VariationalAnalysis.IsCoercive (fun x ↦ (g x : EReal)) := by
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]; intro M
  refine ⟨max M 0 / c, fun x hx ↦ EReal.coe_le_coe_iff.2
    ((le_max_left M 0).trans (((div_le_iff₀' hc).1 hx).trans (hg x)))⟩
private lemma proxOp_coe_eq_of_isMin {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hC1 : CondC1 (fun x ↦ (g x : EReal))) {α : ℝ} (hα : 0 < α) {x u : EuclideanSpace ℝ (Fin N)}
    (hmin : ∀ z : EuclideanSpace ℝ (Fin N),
      α * g u + (1 / 2 : ℝ) * ‖u - x‖ ^ 2 ≤ α * g z + (1 / 2 : ℝ) * ‖z - x‖ ^ 2) :
    proxOp (fun z ↦ (g z : EReal)) α hα x = u := by
  symm; rw [eq_proxOp_iff_isMin hC1.1 hC1.2.1 hC1.2.2 hα, isMinOn_univ_iff]
  intro z; simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]; exact hmin z
private lemma half_norm_sq_sub_inner {m n : Type*} [Fintype m] [Fintype n] (x u z : Matrix m n ℝ) :
    (1 / 2 : ℝ) * ‖u - z‖ ^ 2 - ⟪x - u, z - u⟫_ℝ ≤ (1 / 2 : ℝ) * ‖x - z‖ ^ 2 := by
  have hsq : ‖x - z‖ ^ 2 = ‖x - u‖ ^ 2 - 2 * ⟪x - u, z - u⟫_ℝ + ‖z - u‖ ^ 2 := by
    rw [show x - z = (x - u) - (z - u) by abel, norm_sub_sq_real]
  rw [norm_sub_rev u z]; linarith [sq_nonneg ‖x - u‖]
private lemma inner_ball_sub_sq_nonpos {c ε d inn : ℝ} (hc : 0 ≤ c) (hpen : (1 - c) * d = ε)
    (hcs : inn ≤ ε * d) : c * (inn - (1 - c) * d ^ 2) ≤ 0 := by
  rw [show (1 - c) * d ^ 2 = ε * d by rw [sq, ← mul_assoc, hpen]]
  exact mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.2 hcs)
private lemma projConstraint_of_retract {H : Type*} [Sub H] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ}
    {toVec : H → EuclideanSpace ℝ (Fin n)} {ofVec : EuclideanSpace ℝ (Fin n) → H}
    (hinv : ∀ w, toVec (ofVec w) = w) (hsub : ∀ x y, toVec (x - y) = toVec x - toVec y)
    (inn : H → H → ℝ) (hin : ∀ x y, ⟪toVec x, toVec y⟫_ℝ = inn x y)
    {C : Set H} (hiff : ∀ x, toVec x ∈ constraintSet A b ε ↔ x ∈ C)
    {z u : H} (hu : u ∈ C) (hinner : ∀ x ∈ C, inn (x - u) (z - u) ≤ 0) :
    toVec u = projConstraint A b ε (toVec z) := by
  refine (eq_projConstraint_iff_inner_nonpos A b ε ⟨toVec u, (hiff u).2 hu⟩
    (toVec z) (toVec u)).2 ⟨(hiff u).2 hu, fun w hw ↦ ?_⟩
  rw [← hinv w, ← hsub, ← hsub, hin]; exact hinner (ofVec w) (by rwa [← hiff, hinv])
private lemma tendsto_pp_of_retract {H : Type*} [TopologicalSpace H]
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {ε α : ℝ} (hε : 0 ≤ ε) (hα : 0 < α)
    (toVec : H → EuclideanSpace ℝ (Fin n)) (ofVec : EuclideanSpace ℝ (Fin n) → H)
    (hcont : Continuous ofVec) (hinv1 : ∀ x, ofVec (toVec x) = x) (hinv2 : ∀ v, toVec (ofVec v) = v)
    (f : H → EReal) (C : Set H) (hiff : ∀ x, toVec x ∈ constraintSet A b ε ↔ x ∈ C)
    (hC1 : CondC1 (fun v ↦ f (ofVec v))) (hC2 : CondC2 A ε) (hC3 : CondC3 A b ε)
    (hC4 : CondC4 (fun v ↦ f (ofVec v)) A b ε) (hdom : ∀ v, f (ofVec v) ≠ ⊤)
    (z₀ : H) (iterZ iterX : ℕ → H)
    (hZ : ∀ k, toVec (iterZ k) = ppIterZ (fun v ↦ f (ofVec v)) A b ε α hα (toVec z₀) k)
    (hX : ∀ k, toVec (iterX k) = projConstraint A b ε (toVec (iterZ k)))
    (hfeas : ∀ k, iterX k ∈ C) :
    ∃ ZStar XStar : H, Tendsto iterZ atTop (𝓝 ZStar) ∧ Tendsto iterX atTop (𝓝 XStar) ∧
      (XStar ∈ C ∧ IsMinOn f C XStar) ∧ ∀ k : ℕ, iterX k ∈ C := by
  obtain ⟨zStar, xStar, hz, hx, hmin, _⟩ :=
    tendsto_ppIterZ_and_ppIterX hC1 hε hC2 hC3 hC4 (condC5_of_eq_univ hdom hC3) hα (toVec z₀)
  have hlimZ : Tendsto (fun k ↦ ofVec (toVec (iterZ k))) atTop (𝓝 (ofVec zStar)) :=
    (hcont.tendsto zStar).comp (hz.congr fun k ↦ (hZ k).symm)
  have hlimX : Tendsto (fun k ↦ ofVec (toVec (iterX k))) atTop (𝓝 (ofVec xStar)) :=
    (hcont.tendsto xStar).comp (hx.congr fun k ↦
      by rw [hX k, hZ k, ppIterX_eq_projConstraint hε hC2 hC3 hα (toVec z₀) k])
  refine ⟨ofVec zStar, ofVec xStar, by simpa only [hinv1] using hlimZ,
    by simpa only [hinv1] using hlimX, ?_, hfeas⟩
  rw [← hiff, hinv2]; refine ⟨hmin.1, isMinOn_iff.2 fun Y hY ↦ ?_⟩
  simpa only [hinv1] using isMinOn_iff.1 hmin.2 (toVec Y) ((hiff Y).2 hY)
private lemma rank_toEuclideanLin_symm_eq {m n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (hg : ∀ w, L (g w) = w) :
    (Matrix.toEuclideanLin.symm L).rank = m :=
  (surjective_toEuclideanLin_iff_rank_eq _).1 fun w ↦
    ⟨g w, by rw [Matrix.toEuclideanLin.apply_symm_apply, hg]⟩
private lemma frobenius_inner_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (X Y : Matrix m n ℝ) : ⟪X, c • Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
private lemma frobenius_inner_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (X Y : Matrix m n ℝ) : ⟪c • X, Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_right, real_inner_comm]

end PrivateHelpers

/-! ### Section 3.1: Basis Pursuit -/

section BasisPursuit

/-- The Basis Pursuit $\ell_1$ objective $f(x) = \sum_{i=1}^n |x_i|$ on $\mathbb{R}^n$. -/
def bpObj {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EReal := ((∑ i : Fin n, |x i| : ℝ) : EReal)

/-- Definitional unfolding of `bpObj`. -/
theorem bpObj_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    bpObj x = ((∑ i : Fin n, |x i| : ℝ) : EReal) := rfl

/-- Evaluation of `bpObj`. -/
@[simp, grind =] theorem bpObj_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    bpObj x = ((∑ i : Fin n, |x i| : ℝ) : EReal) := rfl

/-- The Basis Pursuit objective `bpObj` satisfies Condition `(C1)` (closed, convex, proper). -/
theorem condC1_bpObj (n : ℕ) : CondC1 (bpObj : EuclideanSpace ℝ (Fin n) → EReal) := by
  refine condC1_of_continuous_convexOn
    (continuous_sum_univ _ fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).abs)
    ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc |(a • u + b • v) i| = |a * u i + b * v i| := rfl
    _ ≤ |a * u i| + |b * v i| := abs_add_le _ _
    _ = a * |u i| + b * |v i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- The Basis Pursuit objective `bpObj` is coercive on $\mathbb{R}^n$. -/
theorem isCoercive_bpObj (n : ℕ) :
    VariationalAnalysis.IsCoercive (bpObj : EuclideanSpace ℝ (Fin n) → EReal) := by
  refine isCoercive_of_mul_norm_le (c := 1) zero_lt_one fun x ↦ ?_; rw [one_mul]
  have hsq : ‖x‖ ^ 2 ≤ (∑ i : Fin n, |x i|) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa only [Real.norm_eq_abs] using sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (x i)
  nlinarith [norm_nonneg x, Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ abs_nonneg (x i))]

/-- Real sign function taking `1` on `(0, ∞)`, `-1` on `(-∞, 0)`, and `0` at `0`. -/
noncomputable def realSgn (t : ℝ) : ℝ := if 0 < t then 1 else if t < 0 then -1 else 0

/-- Definitional unfolding of `realSgn`. -/
theorem realSgn_def (t : ℝ) : realSgn t = if 0 < t then 1 else if t < 0 then -1 else 0 := rfl

/-- Evaluation of `realSgn`. -/
@[simp, grind =] theorem realSgn_apply (t : ℝ) :
    realSgn t = if 0 < t then 1 else if t < 0 then -1 else 0 := rfl

/-- Scalar soft-thresholding `shrinkScalar x α = realSgn x * max (|x| - α) 0`. -/
noncomputable def shrinkScalar (x α : ℝ) : ℝ := realSgn x * max (|x| - α) 0

/-- Definitional unfolding of `shrinkScalar`. -/
theorem shrinkScalar_def (x α : ℝ) : shrinkScalar x α = realSgn x * max (|x| - α) 0 := rfl

/-- Evaluation of `shrinkScalar`. -/
@[simp, grind =] theorem shrinkScalar_apply (x α : ℝ) :
    shrinkScalar x α = realSgn x * max (|x| - α) 0 := rfl

/-- For `0 ≤ α`, `shrinkScalar x α` agrees with `Real.softThreshold α x`. -/
theorem shrinkScalar_eq_softThreshold {x α : ℝ} (hα : 0 ≤ α) :
    shrinkScalar x α = Real.softThreshold α x := by
  rw [shrinkScalar_def, realSgn_def, Real.softThreshold_def]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ite_eq_right (not_lt.2 hx.le), ite_eq_left hx, abs_of_neg hx,
      max_eq_right (by linarith : x - α ≤ 0)]; ring
  · simp [hα]
  · rw [ite_eq_left hx, abs_of_pos hx, max_eq_right (by linarith : -x - α ≤ 0)]; ring

/-- Entrywise vector soft-thresholding operator `shrinkVec x α` on $\mathbb{R}^n$. -/
noncomputable def shrinkVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ shrinkScalar (x i) α)

/-- Definitional unfolding of `shrinkVec`. -/
theorem shrinkVec_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    shrinkVec x α = WithLp.toLp 2 (fun i ↦ shrinkScalar (x i) α) := rfl

/-- Coordinatewise evaluation of `shrinkVec`. -/
@[simp, grind =] theorem shrinkVec_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (i : Fin n) : shrinkVec x α i = shrinkScalar (x i) α := rfl

/-- For `0 ≤ α`, `shrinkVec x α` agrees with `EuclideanSpace.softThreshold α x`. -/
theorem shrinkVec_eq_softThreshold {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : 0 ≤ α) : shrinkVec x α = EuclideanSpace.softThreshold α x := by
  ext i; rw [shrinkVec_apply, shrinkScalar_eq_softThreshold hα, EuclideanSpace.softThreshold_apply]

/-- For `0 < α`, the proximal operator `proxOp bpObj α hα x` equals `shrinkVec x α`. -/
theorem proxOp_bpObj_eq_shrinkVec {n : ℕ} {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin n)) : proxOp bpObj α hα x = shrinkVec x α := by
  rw [shrinkVec_eq_softThreshold x hα.le]
  refine proxOp_coe_eq_of_isMin (condC1_bpObj n) hα fun z ↦ ?_
  have hmin := isMinOn_univ_iff.1 (EuclideanSpace.isMinOn_proximal_softThreshold hα.le x) z
  rw [norm_sub_rev z x, norm_sub_rev (EuclideanSpace.softThreshold α x) x]; linarith

/-- Auxiliary sequence `{z^k}` generated by the zero-tolerance Proximal Projection method for
Basis Pursuit. -/
noncomputable def ppBasisPursuitIterZ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => z₀
  | k + 1 => let zk := ppBasisPursuitIterZ A b α z₀ k; let xk := ppStepXZero A b zk
      zk + shrinkVec ((2 : ℝ) • xk - zk) α - xk

/-- Initial iterate `ppBasisPursuitIterZ A b α z₀ 0 = z₀`. -/
@[simp, grind =] theorem ppBasisPursuitIterZ_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) :
    ppBasisPursuitIterZ A b α z₀ 0 = z₀ := rfl

/-- Recursive step for `ppBasisPursuitIterZ`. -/
@[simp] theorem ppBasisPursuitIterZ_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ppBasisPursuitIterZ A b α z₀ (k + 1) =
      let zk := ppBasisPursuitIterZ A b α z₀ k; let xk := ppStepXZero A b zk
      zk + shrinkVec ((2 : ℝ) • xk - zk) α - xk := rfl

/-- Primal sequence `{x^k}` generated by the zero-tolerance Proximal Projection method for
Basis Pursuit. -/
noncomputable def ppBasisPursuitIterX {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) := ppStepXZero A b (ppBasisPursuitIterZ A b α z₀ k)

/-- Definitional unfolding of `ppBasisPursuitIterX`. -/
theorem ppBasisPursuitIterX_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ppBasisPursuitIterX A b α z₀ k = ppStepXZero A b (ppBasisPursuitIterZ A b α z₀ k) := rfl
private lemma ppBasisPursuitIterZ_eq_ppZeroIterZ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α) (z₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ppBasisPursuitIterZ A b α z₀ k = ppZeroIterZ bpObj A b α hα z₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [ppBasisPursuitIterZ_succ, ppZeroIterZ_succ, ih]; dsimp only
      rw [proxOp_bpObj_eq_shrinkVec hα]

/-- Convergence of the Proximal Projection method for Basis Pursuit: whenever `A` has full row
rank `A.rank = m` and `0 < α`, `ppBasisPursuitIterZ` and `ppBasisPursuitIterX` converge to
limits `z^⋆` and `x^⋆`, with `x^⋆` an optimal solution to Basis Pursuit and `A x^k = b`. -/
theorem tendsto_ppBasisPursuit {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {α : ℝ}
    (hrank : A.rank = m) (hα : 0 < α) (z₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ zStar xStar : EuclideanSpace ℝ (Fin n),
      Tendsto (ppBasisPursuitIterZ A b α z₀) atTop (𝓝 zStar) ∧
      Tendsto (ppBasisPursuitIterX A b α z₀) atTop (𝓝 xStar) ∧
      IsProblemMinimizer bpObj A b 0 xStar ∧
      ∀ k : ℕ, A.toEuclideanLin (ppBasisPursuitIterX A b α z₀ k) = b := by
  obtain ⟨y, hy⟩ := (surjective_toEuclideanLin_iff_rank_eq A).2 hrank b
  have hC3 : CondC3 A b 0 := condC3_of_exists_eq A b 0 y hy
  obtain ⟨zStar, xStar, hz, hx, hmin, hfeas⟩ := tendsto_ppZeroIterZ_and_ppZeroIterX (condC1_bpObj n)
    hrank hC3 (Or.inl (isCoercive_bpObj n))
    (condC5_of_eq_univ (fun _ ↦ EReal.coe_ne_top _) hC3) hα z₀
  have hx_eq : ∀ k, ppBasisPursuitIterX A b α z₀ k = ppZeroIterX bpObj A b α hα z₀ k :=
    fun k ↦ by rw [ppBasisPursuitIterX_def, ppZeroIterX_def, ppBasisPursuitIterZ_eq_ppZeroIterZ]
  refine ⟨zStar, xStar, hz.congr fun k ↦ (ppBasisPursuitIterZ_eq_ppZeroIterZ A b hα z₀ k).symm,
    hx.congr fun k ↦ (hx_eq k).symm, hmin, fun k ↦ ?_⟩; rw [hx_eq]; exact hfeas k

end BasisPursuit

/-! ### Matrix-to-EuclideanSpace Vectorization Bridges -/

section MatrixVectorization

/-- Vectorization map sending an `n₁ × n₂` real matrix to `EuclideanSpace ℝ (Fin (n₁ * n₂))`. -/
def matToVec {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) : EuclideanSpace ℝ (Fin (n₁ * n₂)) :=
  WithLp.toLp 2 fun k ↦ X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Coordinate evaluation of `matToVec`. -/
@[simp, grind =] theorem matToVec_apply {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ)
    (k : Fin (n₁ * n₂)) : matToVec X k = X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 :=
  rfl

/-- Inverse vectorization map sending `EuclideanSpace ℝ (Fin (n₁ * n₂))` to an `n₁ × n₂` matrix.
-/
def matOfVec {n₁ n₂ : ℕ} (v : EuclideanSpace ℝ (Fin (n₁ * n₂))) : Matrix (Fin n₁) (Fin n₂) ℝ :=
  Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))

/-- Entrywise evaluation of `matOfVec`. -/
@[simp, grind =] theorem matOfVec_apply {n₁ n₂ : ℕ} (v : EuclideanSpace ℝ (Fin (n₁ * n₂)))
    (i : Fin n₁) (j : Fin n₂) : matOfVec v i j = v (finProdFinEquiv (i, j)) := rfl
@[simp] private lemma matOfVec_matToVec {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    matOfVec (matToVec X) = X := by ext i j; simp
@[simp] private lemma matToVec_matOfVec {n₁ n₂ : ℕ} (v : EuclideanSpace ℝ (Fin (n₁ * n₂))) :
    matToVec (matOfVec v) = v := by
  ext k; rw [matToVec_apply, matOfVec_apply, finProdFinEquiv.apply_symm_apply]
private lemma inner_matToVec {n₁ n₂ : ℕ} (X Y : Matrix (Fin n₁) (Fin n₂) ℝ) :
    ⟪matToVec X, matToVec Y⟫_ℝ = ⟪X, Y⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_equiv finProdFinEquiv.symm _
    (fun p : Fin n₁ × Fin n₂ ↦ X p.1 p.2 * Y p.1 p.2) (fun k ↦ by simp [mul_comm])]
  simp only [Fintype.sum_prod_type, Matrix.frobenius_real_inner_eq_sum_mul]
private lemma norm_matToVec {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) : ‖matToVec X‖ = ‖X‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_matToVec]

/-- Equivalence indexing the stacked pair `(L, S)` of `n₁ × n₂` matrices. -/
def spcpIdxEquiv (n₁ n₂ : ℕ) : (Fin n₁ × Fin n₂) ⊕ (Fin n₁ × Fin n₂) ≃ Fin (n₁ * n₂ + n₁ * n₂) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

/-- Vectorization map sending a pair `(L, S)` of `n₁ × n₂` matrices to
`EuclideanSpace ℝ (Fin (n₁ * n₂ + n₁ * n₂))`. -/
def spcpToVec {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ) :
    EuclideanSpace ℝ (Fin (n₁ * n₂ + n₁ * n₂)) :=
  WithLp.toLp 2 fun k ↦ match (spcpIdxEquiv n₁ n₂).symm k with
    | Sum.inl (i, j) => X.1 i j | Sum.inr (i, j) => X.2 i j

/-- Coordinate evaluation of `spcpToVec`. -/
@[simp, grind =] theorem spcpToVec_apply {n₁ n₂ : ℕ}
    (X : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ) (k : Fin (n₁ * n₂ + n₁ * n₂)) :
    spcpToVec X k = match (spcpIdxEquiv n₁ n₂).symm k with
      | Sum.inl (i, j) => X.1 i j | Sum.inr (i, j) => X.2 i j := rfl

/-- Inverse vectorization map sending `EuclideanSpace ℝ (Fin (n₁ * n₂ + n₁ * n₂))` to a pair
`(L, S)` of `n₁ × n₂` matrices. -/
def spcpOfVec {n₁ n₂ : ℕ} (v : EuclideanSpace ℝ (Fin (n₁ * n₂ + n₁ * n₂))) :
    Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ :=
  (Matrix.of fun i j ↦ v (spcpIdxEquiv n₁ n₂ (Sum.inl (i, j))),
   Matrix.of fun i j ↦ v (spcpIdxEquiv n₁ n₂ (Sum.inr (i, j))))

/-- First block evaluation of `spcpOfVec`. -/
@[simp, grind =] theorem spcpOfVec_fst_apply {n₁ n₂ : ℕ}
    (v : EuclideanSpace ℝ (Fin (n₁ * n₂ + n₁ * n₂))) (i : Fin n₁) (j : Fin n₂) :
    (spcpOfVec v).1 i j = v (spcpIdxEquiv n₁ n₂ (Sum.inl (i, j))) := rfl

/-- Second block evaluation of `spcpOfVec`. -/
@[simp, grind =] theorem spcpOfVec_snd_apply {n₁ n₂ : ℕ}
    (v : EuclideanSpace ℝ (Fin (n₁ * n₂ + n₁ * n₂))) (i : Fin n₁) (j : Fin n₂) :
    (spcpOfVec v).2 i j = v (spcpIdxEquiv n₁ n₂ (Sum.inr (i, j))) := rfl
@[simp] private lemma spcpOfVec_spcpToVec {n₁ n₂ : ℕ}
    (X : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ) :
    spcpOfVec (spcpToVec X) = X := by ext i j <;> simp
@[simp] private lemma spcpToVec_spcpOfVec {n₁ n₂ : ℕ}
    (v : EuclideanSpace ℝ (Fin (n₁ * n₂ + n₁ * n₂))) : spcpToVec (spcpOfVec v) = v := by
  ext k; rw [spcpToVec_apply]
  rcases h : (spcpIdxEquiv n₁ n₂).symm k with ⟨i, j⟩ | ⟨i, j⟩ <;> simp [← h]
private lemma spcpToVec_add {n₁ n₂ : ℕ}
    (X Y : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ) :
    spcpToVec (X + Y) = spcpToVec X + spcpToVec Y := by
  ext k; simp only [spcpToVec_apply, PiLp.add_apply, Prod.fst_add, Prod.snd_add, Matrix.add_apply]
  rcases (spcpIdxEquiv n₁ n₂).symm k with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl
private lemma spcpToVec_sub {n₁ n₂ : ℕ}
    (X Y : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ) :
    spcpToVec (X - Y) = spcpToVec X - spcpToVec Y := by
  ext k; simp only [spcpToVec_apply, PiLp.sub_apply, Prod.fst_sub, Prod.snd_sub, Matrix.sub_apply]
  rcases (spcpIdxEquiv n₁ n₂).symm k with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl
private lemma spcpToVec_smul {n₁ n₂ : ℕ} (c : ℝ)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ) :
    spcpToVec (c • X) = c • spcpToVec X := by
  ext k; simp only [spcpToVec_apply, PiLp.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd,
    Matrix.smul_apply]; rcases (spcpIdxEquiv n₁ n₂).symm k with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl
private lemma inner_spcpToVec {n₁ n₂ : ℕ}
    (X Y : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ) :
    ⟪spcpToVec X, spcpToVec Y⟫_ℝ = ⟪X.1, Y.1⟫_ℝ + ⟪X.2, Y.2⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_equiv (spcpIdxEquiv n₁ n₂).symm _
    (fun s ↦ match s with
      | Sum.inl (i, j) => X.1 i j * Y.1 i j | Sum.inr (i, j) => X.2 i j * Y.2 i j)
    (fun k ↦ by
      rw [spcpToVec_apply, spcpToVec_apply]
      rcases (spcpIdxEquiv n₁ n₂).symm k with ⟨i, j⟩ | ⟨i, j⟩ <;> exact mul_comm _ _)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.frobenius_real_inner_eq_sum_mul]
private lemma norm_sq_spcpToVec {n₁ n₂ : ℕ}
    (X : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ) :
    ‖spcpToVec X‖ ^ 2 = ‖X.1‖ ^ 2 + ‖X.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_spcpToVec, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
private lemma continuous_spcpOfVec {n₁ n₂ : ℕ} : Continuous (@spcpOfVec n₁ n₂) :=
  Continuous.prodMk (continuous_matrix fun _ _ ↦ PiLp.continuous_apply 2 _ _)
    (continuous_matrix fun _ _ ↦ PiLp.continuous_apply 2 _ _)

/-- Linear map representing `(L, S) ↦ L + S` on vectorized Euclidean space. -/
def spcpLin (n₁ n₂ : ℕ) :
    EuclideanSpace ℝ (Fin (n₁ * n₂ + n₁ * n₂)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n₁ * n₂)) where
  toFun v := matToVec ((spcpOfVec v).1 + (spcpOfVec v).2)
  map_add' _ _ := by ext k; simp [Matrix.add_apply]; ring
  map_smul' _ _ := by ext k; simp [Matrix.add_apply]; ring

/-- Matrix representation of `(L, S) ↦ L + S` on vectorized Euclidean space. -/
noncomputable def spcpLinMat (n₁ n₂ : ℕ) :
    Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂ + n₁ * n₂)) ℝ := Matrix.toEuclideanLin.symm (spcpLin n₁ n₂)

/-- Action of `spcpLinMat n₁ n₂` on `EuclideanSpace`. -/
theorem toEuclideanLin_spcpLinMat (n₁ n₂ : ℕ) (v : EuclideanSpace ℝ (Fin (n₁ * n₂ + n₁ * n₂))) :
    (spcpLinMat n₁ n₂).toEuclideanLin v = matToVec ((spcpOfVec v).1 + (spcpOfVec v).2) :=
  congrArg (fun f ↦ f v) (Matrix.toEuclideanLin.apply_symm_apply (spcpLin n₁ n₂))
private lemma rank_spcpLinMat (n₁ n₂ : ℕ) : (spcpLinMat n₁ n₂).rank = n₁ * n₂ :=
  rank_toEuclideanLin_symm_eq (spcpLin n₁ n₂) (fun w ↦ spcpToVec (matOfVec w, 0)) fun w ↦ by
    have h := toEuclideanLin_spcpLinMat n₁ n₂ (spcpToVec (matOfVec w, 0))
    rw [spcpLinMat, Matrix.toEuclideanLin.apply_symm_apply] at h
    rw [h, spcpOfVec_spcpToVec, add_zero, matToVec_matOfVec]

end MatrixVectorization

/-! ### Section 3.2: Stable Principal Component Pursuit (SPCP) -/

section StablePrincipalComponentPursuit

/-- Entrywise $\ell_1$ norm $\|S\|_1 = \sum_{i, j} |S_{ij}|$ of a real matrix `S`. -/
def matrixEntryL1 {m n : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, |S i j|

/-- Definitional unfolding of `matrixEntryL1`. -/
theorem matrixEntryL1_def {m n : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) :
    matrixEntryL1 S = ∑ i : m, ∑ j : n, |S i j| := rfl

/-- Evaluation of `matrixEntryL1`. -/
@[simp, grind =] theorem matrixEntryL1_apply {m n : Type*} [Fintype m] [Fintype n]
    (S : Matrix m n ℝ) : matrixEntryL1 S = ∑ i : m, ∑ j : n, |S i j| := rfl
private lemma matrixEntryL1_nonneg {m n : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) :
    0 ≤ matrixEntryL1 S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
private lemma convexOn_matrixEntryL1 {m n : Type*} [Fintype m] [Fintype n] :
    ConvexOn ℝ (Set.univ : Set (Matrix m n ℝ)) (matrixEntryL1 (m := m) (n := n)) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb _ ↦ ?_⟩
  simp only [matrixEntryL1_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  calc |(a • X + b • Y) i j| = |a * X i j + b * Y i j| := rfl
    _ ≤ |a * X i j| + |b * Y i j| := abs_add_le _ _
    _ = a * |X i j| + b * |Y i j| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
private lemma continuous_matrixEntryL1 {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (matrixEntryL1 (m := m) (n := n)) :=
  continuous_sum_univ _ fun i ↦ continuous_sum_univ _ fun j ↦
    ((continuous_apply j).comp (continuous_apply i)).abs
private lemma frobenius_norm_le_matrixEntryL1 {m n : Type*} [Fintype m] [Fintype n]
    (S : Matrix m n ℝ) : ‖S‖ ≤ matrixEntryL1 S := by
  have hsq : ‖S‖ ^ 2 ≤ matrixEntryL1 S ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, matrixEntryL1_apply,
      ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
      show (∑ x : m × n, S x.1 x.2 * S x.1 x.2) = ∑ x : m × n, |S x.1 x.2| ^ 2 from
        Finset.sum_congr rfl fun x _ ↦ by rw [sq_abs, sq]]
    exact sum_sq_le_sq_sum_of_nonneg fun x _ ↦ abs_nonneg (S x.1 x.2)
  nlinarith [norm_nonneg S, matrixEntryL1_nonneg S]

/-- Objective functional $\|L\|_\star + \lambda \|S\|_1$ for Stable Principal Component Pursuit. -/
noncomputable def spcpObj {n₁ n₂ : ℕ} (lam : ℝ)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ) : EReal :=
  ((Matrix.nuclearNorm X.1 + lam * matrixEntryL1 X.2 : ℝ) : EReal)

/-- Definitional unfolding of `spcpObj`. -/
theorem spcpObj_def {n₁ n₂ : ℕ} (lam : ℝ)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ) :
    spcpObj lam X = ((Matrix.nuclearNorm X.1 + lam * matrixEntryL1 X.2 : ℝ) : EReal) := rfl

/-- Evaluation of `spcpObj`. -/
@[simp, grind =] theorem spcpObj_apply {n₁ n₂ : ℕ} (lam : ℝ)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ) :
    spcpObj lam X = ((Matrix.nuclearNorm X.1 + lam * matrixEntryL1 X.2 : ℝ) : EReal) := rfl

/-- Feasible constraint set $\mathcal{C} = \{(L, S) \mid \|L + S - M\|_F \le \varepsilon\}$
for Stable Principal Component Pursuit. -/
def spcpConstraintSet {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ) (ε : ℝ) :
    Set (Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ) := {X | ‖X.1 + X.2 - M‖ ≤ ε}

/-- Definitional unfolding of `spcpConstraintSet`. -/
theorem spcpConstraintSet_def {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ) (ε : ℝ) :
    spcpConstraintSet M ε = {X | ‖X.1 + X.2 - M‖ ≤ ε} := rfl

/-- Membership characterization for `spcpConstraintSet`. -/
@[simp, grind =] theorem mem_spcpConstraintSet_iff {n₁ n₂ : ℕ} {M : Matrix (Fin n₁) (Fin n₂) ℝ}
    {ε : ℝ} {X : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ} :
    X ∈ spcpConstraintSet M ε ↔ ‖X.1 + X.2 - M‖ ≤ ε := Iff.rfl

/-- Predicate asserting that `X = (L, S)` is an optimal solution to Stable Principal Component
Pursuit. -/
def IsSpcpMinimizer {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ) (lam ε : ℝ)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ) : Prop :=
  X ∈ spcpConstraintSet M ε ∧ IsMinOn (spcpObj lam) (spcpConstraintSet M ε) X

/-- Definitional unfolding of `IsSpcpMinimizer`. -/
theorem isSpcpMinimizer_def {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ) (lam ε : ℝ)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ) : IsSpcpMinimizer M lam ε X =
      (X ∈ spcpConstraintSet M ε ∧ IsMinOn (spcpObj lam) (spcpConstraintSet M ε) X) := rfl

/-- Logical equivalence characterizing `IsSpcpMinimizer`. -/
@[simp, grind =] theorem isSpcpMinimizer_iff {n₁ n₂ : ℕ} {M : Matrix (Fin n₁) (Fin n₂) ℝ}
    {lam ε : ℝ} {X : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ} :
    IsSpcpMinimizer M lam ε X ↔
      X ∈ spcpConstraintSet M ε ∧ IsMinOn (spcpObj lam) (spcpConstraintSet M ε) X := Iff.rfl

/-- Matrix singular value thresholding operator `svt X α` (proximal operator of `α * ‖·‖_*`). -/
noncomputable def svt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) (α : ℝ) : Matrix m n ℝ := Matrix.singularValueThreshold α X

/-- Definitional unfolding of `svt`. -/
theorem svt_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) (α : ℝ) :
    svt X α = Matrix.singularValueThreshold α X := rfl

/-- SVD characterization of `svt`: for `0 ≤ α` and `X = U * diagonal σ * Vᵀ` with orthonormal
columns `U, V` and `0 ≤ σ`, `svt X α = U * diagonal (fun i ↦ max (σ i - α) 0) * Vᵀ`. -/
theorem svt_eq_svd {m n r : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ} {X : Matrix m n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hX : X = U * Matrix.diagonal σ * Vᵀ) {α : ℝ} (hα : 0 ≤ α) :
    svt X α = U * Matrix.diagonal (fun i ↦ max (σ i - α) 0) * Vᵀ :=
  Matrix.singularValueThreshold_eq_of_svd hU hV hσ hX hα

/-- Global proximal optimality of `svt Y α` for `0 ≤ α`: `svt Y α` minimizes
`X ↦ α * nuclearNorm X + (1 / 2) * ‖X - Y‖_F ^ 2` over all matrices `X`. -/
theorem isMin_svt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {α : ℝ} (hα : 0 ≤ α) (Y : Matrix m n ℝ) :
    IsMinOn (fun X : Matrix m n ℝ ↦ α * Matrix.nuclearNorm X + (1 / 2) * ‖X - Y‖ ^ 2)
      Set.univ (svt Y α) :=
  isMinOn_univ_iff.2 fun X ↦ Matrix.isMin_nuclearProxObj_singularValueThreshold hα Y X

/-- Entrywise matrix soft-thresholding operator `shrinkMat X ν`. -/
noncomputable def shrinkMat {m n : Type*} (X : Matrix m n ℝ) (ν : ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ shrinkScalar (X i j) ν

/-- Definitional unfolding of `shrinkMat`. -/
theorem shrinkMat_def {m n : Type*} (X : Matrix m n ℝ) (ν : ℝ) :
    shrinkMat X ν = Matrix.of fun i j ↦ shrinkScalar (X i j) ν := rfl

/-- Entrywise evaluation of `shrinkMat`. -/
@[simp, grind =] theorem shrinkMat_apply {m n : Type*} (X : Matrix m n ℝ) (ν : ℝ) (i : m) (j : n) :
    shrinkMat X ν i j = shrinkScalar (X i j) ν := rfl

/-- Global proximal optimality of `shrinkMat Y ν` for `0 ≤ ν`: `shrinkMat Y ν` minimizes
`X ↦ ν * matrixEntryL1 X + (1 / 2) * ‖X - Y‖_F ^ 2` over all matrices `X`. -/
theorem isMin_shrinkMat {m n : Type*} [Fintype m] [Fintype n]
    {ν : ℝ} (hν : 0 ≤ ν) (Y : Matrix m n ℝ) :
    IsMinOn (fun X : Matrix m n ℝ ↦ ν * matrixEntryL1 X + (1 / 2) * ‖X - Y‖ ^ 2)
      Set.univ (shrinkMat Y ν) := by
  rw [isMinOn_univ_iff]; intro X
  have hnorm : ∀ W : Matrix m n ℝ,
      (1 / 2 : ℝ) * ‖W - Y‖ ^ 2 = ∑ i : m, ∑ j : n, (1 / 2 : ℝ) * (Y i j - W i j) ^ 2 := fun W ↦ by
    rw [norm_sub_rev W Y, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [Finset.mul_sum, Matrix.sub_apply, sq]
  rw [hnorm (shrinkMat Y ν), hnorm X, matrixEntryL1_apply, matrixEntryL1_apply]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [shrinkMat_apply, shrinkScalar_eq_softThreshold hν]
  linarith [(Real.proximal_le_forall_iff_eq_softThreshold hν (Y i j)
    (Real.softThreshold ν (Y i j))).2 rfl (X i j)]

/-- Scalar step size $\mu_Z = \max(0, (\|Z_L + Z_S - M\|_F - \varepsilon) /
(2 \|Z_L + Z_S - M\|_F))$ for the closed-form SPCP constraint projection. -/
noncomputable def spcpMu {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ) (ε : ℝ)
    (Z : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ) : ℝ :=
  max 0 ((‖Z.1 + Z.2 - M‖ - ε) / (2 * ‖Z.1 + Z.2 - M‖))

/-- Definitional unfolding of `spcpMu`. -/
theorem spcpMu_def {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ) (ε : ℝ)
    (Z : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ) :
    spcpMu M ε Z = max 0 ((‖Z.1 + Z.2 - M‖ - ε) / (2 * ‖Z.1 + Z.2 - M‖)) := rfl

/-- Closed-form Euclidean projection onto `spcpConstraintSet M ε`:
`(Z_L - μ_Z (Z_L + Z_S - M), Z_S - μ_Z (Z_L + Z_S - M))`. -/
noncomputable def spcpProjStep {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ) (ε : ℝ)
    (Z : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ :=
  let R := Z.1 + Z.2 - M; let μ := spcpMu M ε Z; (Z.1 - μ • R, Z.2 - μ • R)

/-- Definitional unfolding of `spcpProjStep`. -/
theorem spcpProjStep_def {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ) (ε : ℝ)
    (Z : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ) : spcpProjStep M ε Z =
      (Z.1 - spcpMu M ε Z • (Z.1 + Z.2 - M), Z.2 - spcpMu M ε Z • (Z.1 + Z.2 - M)) := rfl
private lemma spcpMu_eq_zero_of_le {n₁ n₂ : ℕ} {M : Matrix (Fin n₁) (Fin n₂) ℝ} {ε : ℝ}
    {Z : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ}
    (hZ : ‖Z.1 + Z.2 - M‖ ≤ ε) : spcpMu M ε Z = 0 :=
  max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hZ)
    (mul_nonneg zero_le_two (norm_nonneg _)))
private lemma spcpMu_eq_of_lt {n₁ n₂ : ℕ} {M : Matrix (Fin n₁) (Fin n₂) ℝ} {ε : ℝ}
    {Z : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ}
    (hε : 0 ≤ ε) (hZ : ε < ‖Z.1 + Z.2 - M‖) :
    spcpMu M ε Z = (‖Z.1 + Z.2 - M‖ - ε) / (2 * ‖Z.1 + Z.2 - M‖) :=
  max_eq_right (div_nonneg (sub_nonneg.2 hZ.le) (by linarith))
private lemma spcpProjStep_residual {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ) (ε : ℝ)
    (Z : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ) :
    (spcpProjStep M ε Z).1 + (spcpProjStep M ε Z).2 - M =
      (1 - 2 * spcpMu M ε Z) • (Z.1 + Z.2 - M) := by
  rw [spcpProjStep_def]; ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Every projected pair `spcpProjStep M ε Z` belongs to `spcpConstraintSet M ε` for `0 ≤ ε`. -/
theorem spcpProjStep_mem_spcpConstraintSet {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (Z : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ) :
    spcpProjStep M ε Z ∈ spcpConstraintSet M ε := by
  rw [mem_spcpConstraintSet_iff, spcpProjStep_residual]
  rcases le_or_gt ‖Z.1 + Z.2 - M‖ ε with hle | hlt
  · rw [spcpMu_eq_zero_of_le hle, mul_zero, sub_zero, one_smul]; exact hle
  · have hpos : 0 < ‖Z.1 + Z.2 - M‖ := lt_of_le_of_lt hε hlt
    rw [spcpMu_eq_of_lt hε hlt,
      show 1 - 2 * ((‖Z.1 + Z.2 - M‖ - ε) / (2 * ‖Z.1 + Z.2 - M‖)) =
        ε / ‖Z.1 + Z.2 - M‖ by field_simp [hpos.ne']; ring,
      norm_smul, Real.norm_of_nonneg (div_nonneg hε hpos.le), div_mul_cancel₀ _ hpos.ne']

/-- Variational inner-product characterization of `spcpProjStep`: for `0 ≤ ε` and any feasible
`X ∈ spcpConstraintSet M ε`,
`⟪X.1 - U.1, Z.1 - U.1⟫_ℝ + ⟪X.2 - U.2, Z.2 - U.2⟫_ℝ ≤ 0` where `U = spcpProjStep M ε Z`. -/
theorem spcpProjStep_inner_nonpos {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (Z X : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ)
    (hX : X ∈ spcpConstraintSet M ε) : let U := spcpProjStep M ε Z
    ⟪X.1 - U.1, Z.1 - U.1⟫_ℝ + ⟪X.2 - U.2, Z.2 - U.2⟫_ℝ ≤ 0 := by
  intro U; rcases le_or_gt ‖Z.1 + Z.2 - M‖ ε with hle | hlt
  · have hU : U = Z := by
      dsimp [U]; rw [spcpProjStep_def, spcpMu_eq_zero_of_le hle, zero_smul, sub_zero, sub_zero]
    rw [hU, sub_self, sub_self, inner_zero_right, inner_zero_right, zero_add]
  · set R := Z.1 + Z.2 - M; set μ := spcpMu M ε Z
    have hpos : 0 < ‖R‖ := lt_of_le_of_lt hε hlt
    have hμ_eq : μ = (‖R‖ - ε) / (2 * ‖R‖) := spcpMu_eq_of_lt hε hlt
    have hZU1 : Z.1 - U.1 = μ • R := by dsimp [U]; rw [spcpProjStep_def]; exact sub_sub_cancel Z.1 _
    have hZU2 : Z.2 - U.2 = μ • R := by dsimp [U]; rw [spcpProjStep_def]; exact sub_sub_cancel Z.2 _
    have hsum_eq : (X.1 - U.1) + (X.2 - U.2) = (X.1 + X.2 - M) - (1 - 2 * μ) • R := by
      rw [(spcpProjStep_residual M ε Z).symm]; abel
    have hcs := (real_inner_le_norm (X.1 + X.2 - M) R).trans
      (mul_le_mul_of_nonneg_right (mem_spcpConstraintSet_iff.1 hX) (norm_nonneg R))
    have hpen : (1 - 2 * μ) * ‖R‖ = ε := by rw [hμ_eq]; field_simp [hpos.ne']; ring
    have hcore := inner_ball_sub_sq_nonpos (mul_nonneg zero_le_two
      (by rw [hμ_eq]; exact div_nonneg (sub_nonneg.2 hlt.le) (by positivity))) hpen hcs
    rw [hZU1, hZU2, ← inner_add_left, hsum_eq, inner_sub_left, frobenius_inner_smul_right,
      frobenius_inner_smul_left, frobenius_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith

/-- Variational projection optimality for `spcpProjStep`: for `0 ≤ ε`, `spcpProjStep M ε Z`
minimizes `X ↦ (1 / 2) * (‖X.1 - Z.1‖_F ^ 2 + ‖X.2 - Z.2‖_F ^ 2)` over
`spcpConstraintSet M ε`. -/
theorem spcpProjStep_isMinOn {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (Z : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ) : IsMinOn
      (fun X : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ ↦
        (1 / 2 : ℝ) * (‖X.1 - Z.1‖ ^ 2 + ‖X.2 - Z.2‖ ^ 2))
      (spcpConstraintSet M ε) (spcpProjStep M ε Z) := by
  refine isMinOn_iff.2 fun X hX ↦ ?_; set U := spcpProjStep M ε Z
  linarith [half_norm_sq_sub_inner X.1 U.1 Z.1, half_norm_sq_sub_inner X.2 U.2 Z.2,
    spcpProjStep_inner_nonpos M hε Z X hX]
private lemma mem_constraintSet_spcpToVec_iff {n₁ n₂ : ℕ} {M : Matrix (Fin n₁) (Fin n₂) ℝ} {ε : ℝ}
    {X : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ} :
    spcpToVec X ∈ constraintSet (spcpLinMat n₁ n₂) (matToVec M) ε ↔ X ∈ spcpConstraintSet M ε := by
  rw [mem_constraintSet_iff, toEuclideanLin_spcpLinMat, spcpOfVec_spcpToVec,
    show matToVec (X.1 + X.2) - matToVec M = matToVec (X.1 + X.2 - M) from rfl,
    norm_matToVec, mem_spcpConstraintSet_iff]

/-- Equivalence between `spcpProjStep M ε Z` and the vectorized Euclidean constraint projection
`projConstraint (spcpLinMat n₁ n₂) (matToVec M) ε (spcpToVec Z)`. -/
theorem spcpProjStep_eq_projConstraint {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (Z : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ) :
    spcpToVec (spcpProjStep M ε Z) =
      projConstraint (spcpLinMat n₁ n₂) (matToVec M) ε (spcpToVec Z) :=
  projConstraint_of_retract spcpToVec_spcpOfVec spcpToVec_sub
    (fun X Y ↦ ⟪X.1, Y.1⟫_ℝ + ⟪X.2, Y.2⟫_ℝ) inner_spcpToVec
    (fun _ ↦ mem_constraintSet_spcpToVec_iff) (spcpProjStep_mem_spcpConstraintSet M hε Z)
    (spcpProjStep_inner_nonpos M hε Z)

/-- Auxiliary sequence `{(Z_L^k, Z_S^k)}` generated by the repaired SPCP Proximal Projection
algorithm, initialized at `(M, 0)`. -/
noncomputable def ppSpcpIterZ {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ) (lam ε α : ℝ) :
    ℕ → Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ
  | 0 => (M, 0)
  | k + 1 =>
      let Zk := ppSpcpIterZ M lam ε α k; let Xk := spcpProjStep M ε Zk
      (Zk.1 + svt ((2 : ℝ) • Xk.1 - Zk.1) α - Xk.1,
       Zk.2 + shrinkMat ((2 : ℝ) • Xk.2 - Zk.2) (α * lam) - Xk.2)

/-- Initial auxiliary iterate `ppSpcpIterZ M lam ε α 0 = (M, 0)`. -/
theorem ppSpcpIterZ_zero {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ) (lam ε α : ℝ) :
    ppSpcpIterZ M lam ε α 0 = (M, 0) := rfl

/-- Recursive step for `ppSpcpIterZ`. -/
theorem ppSpcpIterZ_succ {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ) (lam ε α : ℝ) (k : ℕ) :
    ppSpcpIterZ M lam ε α (k + 1) = let Zk := ppSpcpIterZ M lam ε α k; let Xk := spcpProjStep M ε Zk
      (Zk.1 + svt ((2 : ℝ) • Xk.1 - Zk.1) α - Xk.1,
       Zk.2 + shrinkMat ((2 : ℝ) • Xk.2 - Zk.2) (α * lam) - Xk.2) := rfl

/-- Primal sequence `{(X_L^k, X_S^k)}` generated by the repaired SPCP Proximal Projection
algorithm. -/
noncomputable def ppSpcpIter {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ) (lam ε α : ℝ) (k : ℕ) :
    Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ :=
  spcpProjStep M ε (ppSpcpIterZ M lam ε α k)

/-- Definitional unfolding of `ppSpcpIter`. -/
theorem ppSpcpIter_def {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ) (lam ε α : ℝ) (k : ℕ) :
    ppSpcpIter M lam ε α k = spcpProjStep M ε (ppSpcpIterZ M lam ε α k) := rfl

/-- Initial primal iterate `ppSpcpIter M lam ε α 0 = (M, 0)` whenever `0 ≤ ε`. -/
theorem ppSpcpIter_zero {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (lam : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ) : ppSpcpIter M lam ε α 0 = (M, 0) := by
  have hle : ‖M + (0 : Matrix (Fin n₁) (Fin n₂) ℝ) - M‖ ≤ ε := by
    rw [add_zero, sub_self, norm_zero]; exact hε
  have hmu : spcpMu M ε (M, (0 : Matrix (Fin n₁) (Fin n₂) ℝ)) = 0 := spcpMu_eq_zero_of_le hle
  rw [ppSpcpIter_def, ppSpcpIterZ_zero, spcpProjStep_def, hmu]
  refine Prod.ext ?_ ?_ <;>
    · ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, sub_zero]

/-- Every primal iterate `(X_L^k, X_S^k)` of the repaired SPCP Proximal Projection algorithm
belongs to `spcpConstraintSet M ε` when `0 ≤ ε`. -/
theorem ppSpcpIter_feasible {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (lam : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ) (k : ℕ) :
    ppSpcpIter M lam ε α k ∈ spcpConstraintSet M ε :=
  spcpProjStep_mem_spcpConstraintSet M hε (ppSpcpIterZ M lam ε α k)
private lemma condC1_spcpVecObj {n₁ n₂ : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    CondC1 (fun v : EuclideanSpace ℝ (Fin (n₁ * n₂ + n₁ * n₂)) ↦ spcpObj lam (spcpOfVec v)) := by
  refine condC1_of_continuous_convexOn
    ((Matrix.continuous_nuclearNorm.comp (continuous_fst.comp continuous_spcpOfVec)).add
      (continuous_const.mul
        (continuous_matrixEntryL1.comp (continuous_snd.comp continuous_spcpOfVec))))
    ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have h1 := Matrix.convexOn_nuclearNorm.2 (Set.mem_univ (spcpOfVec u).1)
    (Set.mem_univ (spcpOfVec v).1) ha hb hab
  have h2 := convexOn_matrixEntryL1.2 (Set.mem_univ (spcpOfVec u).2)
    (Set.mem_univ (spcpOfVec v).2) ha hb hab
  have ha1 : (spcpOfVec (a • u + b • v)).1 = a • (spcpOfVec u).1 + b • (spcpOfVec v).1 := rfl
  have ha2 : (spcpOfVec (a • u + b • v)).2 = a • (spcpOfVec u).2 + b • (spcpOfVec v).2 := rfl
  dsimp only; rw [ha1, ha2]; simp only [smul_eq_mul] at h1 h2 ⊢; nlinarith
private lemma isCoercive_spcpVecObj {n₁ n₂ : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    VariationalAnalysis.IsCoercive
      (fun v : EuclideanSpace ℝ (Fin (n₁ * n₂ + n₁ * n₂)) ↦ spcpObj lam (spcpOfVec v)) := by
  refine isCoercive_of_mul_norm_le (c := min 1 lam) (lt_min zero_lt_one hlam) fun v ↦ ?_
  set X := spcpOfVec v
  have hv_sq : ‖v‖ ^ 2 ≤ (‖X.1‖ + ‖X.2‖) ^ 2 := by
    rw [← spcpToVec_spcpOfVec v, norm_sq_spcpToVec]; nlinarith [norm_nonneg X.1, norm_nonneg X.2]
  have hv_le : ‖v‖ ≤ Matrix.nuclearNorm X.1 + matrixEntryL1 X.2 :=
    (by nlinarith [norm_nonneg v, norm_nonneg X.1, norm_nonneg X.2] : ‖v‖ ≤ ‖X.1‖ + ‖X.2‖).trans
      (add_le_add (Matrix.frobenius_norm_le_nuclearNorm X.1) (frobenius_norm_le_matrixEntryL1 X.2))
  linarith [mul_le_mul_of_nonneg_left hv_le (lt_min zero_lt_one hlam).le,
    mul_le_of_le_one_left (Matrix.nuclearNorm_nonneg X.1) (min_le_left 1 lam),
    mul_le_mul_of_nonneg_right (min_le_right 1 lam) (matrixEntryL1_nonneg X.2)]
private lemma proxOp_spcpVecObj {n₁ n₂ : ℕ} {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (v : EuclideanSpace ℝ (Fin (n₁ * n₂ + n₁ * n₂))) :
    proxOp (fun u ↦ spcpObj lam (spcpOfVec u)) α hα v =
      spcpToVec (svt (spcpOfVec v).1 α, shrinkMat (spcpOfVec v).2 (α * lam)) := by
  set Z := spcpOfVec v; set U := (svt Z.1 α, shrinkMat Z.2 (α * lam))
  refine proxOp_coe_eq_of_isMin (condC1_spcpVecObj hlam.le) hα fun w ↦ ?_; set Y := spcpOfVec w
  have hnorm_U : ‖spcpToVec U - v‖ ^ 2 = ‖U.1 - Z.1‖ ^ 2 + ‖U.2 - Z.2‖ ^ 2 := by
    rw [← spcpToVec_spcpOfVec v, ← spcpToVec_sub, norm_sq_spcpToVec, Prod.fst_sub, Prod.snd_sub]
  have hnorm_w : ‖w - v‖ ^ 2 = ‖Y.1 - Z.1‖ ^ 2 + ‖Y.2 - Z.2‖ ^ 2 := by
    rw [← spcpToVec_spcpOfVec w, ← spcpToVec_spcpOfVec v, ← spcpToVec_sub, norm_sq_spcpToVec,
      Prod.fst_sub, Prod.snd_sub]
  have hmin1 := isMinOn_univ_iff.1 (isMin_svt hα.le Z.1) Y.1
  have hmin2 := isMinOn_univ_iff.1 (isMin_shrinkMat (mul_pos hα hlam).le Z.2) Y.2
  dsimp only [Y, U] at hnorm_U hnorm_w hmin1 hmin2 ⊢; simp only [spcpOfVec_spcpToVec]; linarith
private lemma condC3_spcp (n₁ n₂ : ℕ) (M : Matrix (Fin n₁) (Fin n₂) ℝ) (ε : ℝ) :
    CondC3 (spcpLinMat n₁ n₂) (matToVec M) ε :=
  condC3_of_exists_eq (spcpLinMat n₁ n₂) (matToVec M) ε (spcpToVec (M, 0))
    (by simp [toEuclideanLin_spcpLinMat])
private lemma spcpToVec_ppSpcpIterZ {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    {lam ε α : ℝ} (hlam : 0 < lam) (hε : 0 ≤ ε) (hα : 0 < α) (k : ℕ) :
    spcpToVec (ppSpcpIterZ M lam ε α k) =
      ppIterZ (fun v ↦ spcpObj lam (spcpOfVec v)) (spcpLinMat n₁ n₂) (matToVec M) ε α hα
        (spcpToVec (M, 0)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [ppSpcpIterZ_succ, ppIterZ_succ, ppStepZ_def, ← ih]; dsimp only
      have hx : spcpToVec (spcpProjStep M ε (ppSpcpIterZ M lam ε α k)) =
          ppStepX (spcpLinMat n₁ n₂) (matToVec M) ε (spcpToVec (ppSpcpIterZ M lam ε α k)) := by
        rw [spcpProjStep_eq_projConstraint M hε,
          ppStepX_eq_projConstraint hε (Or.inl (rank_spcpLinMat n₁ n₂)) (condC3_spcp n₁ n₂ M ε)]
      rw [← hx, ← spcpToVec_smul, ← spcpToVec_sub, proxOp_spcpVecObj hlam hα, spcpOfVec_spcpToVec,
        ← spcpToVec_add, ← spcpToVec_sub]; rfl

/-- Convergence of the repaired SPCP Proximal Projection algorithm: for any
`M : Matrix (Fin n₁) (Fin n₂) ℝ`, `0 < lam`, `0 ≤ ε`, and `0 < α`, `ppSpcpIterZ` and
`ppSpcpIter` converge to limits `Z^⋆` and `X^⋆`, with `X^⋆` an optimal solution to `(SPCP)`
and every iterate `X^k` feasible. -/
theorem tendsto_ppSpcpIter {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ) {lam ε α : ℝ}
    (hlam : 0 < lam) (hε : 0 ≤ ε) (hα : 0 < α) :
    ∃ ZStar XStar : Matrix (Fin n₁) (Fin n₂) ℝ × Matrix (Fin n₁) (Fin n₂) ℝ,
      Tendsto (ppSpcpIterZ M lam ε α) atTop (𝓝 ZStar) ∧
      Tendsto (ppSpcpIter M lam ε α) atTop (𝓝 XStar) ∧ IsSpcpMinimizer M lam ε XStar ∧
      ∀ k : ℕ, ppSpcpIter M lam ε α k ∈ spcpConstraintSet M ε :=
  tendsto_pp_of_retract hε hα spcpToVec spcpOfVec continuous_spcpOfVec spcpOfVec_spcpToVec
    spcpToVec_spcpOfVec (spcpObj lam) (spcpConstraintSet M ε)
    (fun _ ↦ mem_constraintSet_spcpToVec_iff) (condC1_spcpVecObj hlam.le)
    (Or.inl (rank_spcpLinMat n₁ n₂)) (condC3_spcp n₁ n₂ M ε)
    (Or.inl (isCoercive_spcpVecObj hlam)) (fun _ ↦ EReal.coe_ne_top _) (M, 0)
    (ppSpcpIterZ M lam ε α) (ppSpcpIter M lam ε α) (spcpToVec_ppSpcpIterZ M hlam hε hα)
    (fun k ↦ by rw [ppSpcpIter_def, spcpProjStep_eq_projConstraint M hε])
    (fun k ↦ ppSpcpIter_feasible M lam hε α k)
private lemma frobeniusNorm_sq_diagonal_fin_two (a b : ℝ) :
    ‖Matrix.diagonal ![a, b]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_two, Matrix.diagonal_apply]; norm_num; ring

/-- Witness for the SPCP Line 6 erratum: on non-degenerate `2 × 2` matrices
`M = diag(2, 0)` with `λ = 1`, `ε = 1 / 2`, `α = 1` and initial state `(M, 0, M, 0)`,
the literal Line 6 update using the prior `X_L + X_S - M` produces `μ = 0` and an infeasible
next iterate `(X_L', X_S') ∉ spcpConstraintSet M ε` with `‖X_L' + X_S' - M‖_F = 1 > 1 / 2`,
whereas the repaired update using `Z_L' + Z_S' - M` gives `μ = 1 / 4` and stays feasible. -/
theorem exists_counterexample_alg3_spcp_old_iterates :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (lam ε α : ℝ), 0 < lam ∧ 0 < ε ∧ 0 < α ∧
      let Z_L := M; let Z_S : Matrix (Fin 2) (Fin 2) ℝ := 0
      let X_L := M; let X_S : Matrix (Fin 2) (Fin 2) ℝ := 0
      let Z_L' := Z_L + svt ((2 : ℝ) • X_L - Z_L) α - X_L
      let Z_S' := Z_S + shrinkMat ((2 : ℝ) • X_S - Z_S) (α * lam) - X_S
      let μ_old := max ((‖X_L + X_S - M‖ - ε) / (2 * ‖X_L + X_S - M‖)) 0
      let X_L' := Z_L' - μ_old • (Z_L' + Z_S' - M)
      let X_S' := Z_S' - μ_old • (Z_L' + Z_S' - M)
      ‖X_L + X_S - M‖ = 0 ∧ μ_old = 0 ∧ ‖X_L' + X_S' - M‖ = 1 ∧
      ε < ‖X_L' + X_S' - M‖ ∧ (X_L', X_S') ∉ spcpConstraintSet M ε ∧
      spcpMu M ε (Z_L', Z_S') = 1 / 4 ∧
      spcpProjStep M ε (Z_L', Z_S') ∈ spcpConstraintSet M ε := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 0]
  refine ⟨M, 1, 1 / 2, 1, zero_lt_one, by norm_num, zero_lt_one, ?_⟩; dsimp only
  have hsvt : svt ((2 : ℝ) • M - M) 1 = Matrix.diagonal ![(1 : ℝ), 0] := by
    rw [show (2 : ℝ) • M - M = M by module, svt_def,
      Matrix.singularValueThreshold_diagonal_of_nonneg
        (fun i ↦ by fin_cases i <;> norm_num) zero_le_one]
    congr 1; funext i; fin_cases i <;> norm_num [Matrix.nonnegVecShrinkage_apply]
  have hshrink : shrinkMat ((2 : ℝ) • (0 : Matrix (Fin 2) (Fin 2) ℝ) - 0) (1 * 1) = 0 := by
    ext i j; simp [shrinkMat_apply, shrinkScalar_apply, realSgn_apply]
  have hZL' : M + svt ((2 : ℝ) • M - M) 1 - M = Matrix.diagonal ![(1 : ℝ), 0] := by rw [hsvt]; abel
  have hZS' : (0 : Matrix (Fin 2) (Fin 2) ℝ) +
      shrinkMat ((2 : ℝ) • (0 : Matrix (Fin 2) (Fin 2) ℝ) - 0) (1 * 1) - 0 = 0 := by
    rw [hshrink]; abel
  have hres_old : ‖M + (0 : Matrix (Fin 2) (Fin 2) ℝ) - M‖ = 0 := by
    rw [add_zero, sub_self, norm_zero]
  have hμ_old : max ((‖M + (0 : Matrix (Fin 2) (Fin 2) ℝ) - M‖ - 1 / 2) /
      (2 * ‖M + (0 : Matrix (Fin 2) (Fin 2) ℝ) - M‖)) 0 = 0 := by
    rw [hres_old, mul_zero, div_zero, max_self]
  have hres_new : ‖(M + svt ((2 : ℝ) • M - M) 1 - M) +
      ((0 : Matrix (Fin 2) (Fin 2) ℝ) +
        shrinkMat ((2 : ℝ) • (0 : Matrix (Fin 2) (Fin 2) ℝ) - 0) (1 * 1) - 0) - M‖ = 1 := by
    rw [hZL', hZS']
    have hdiff : Matrix.diagonal ![(1 : ℝ), 0] + 0 - M = Matrix.diagonal ![(-1 : ℝ), 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M]; norm_num
    nlinarith [show ‖Matrix.diagonal ![(1 : ℝ), 0] + 0 - M‖ ^ 2 = 1 ^ 2 by
      rw [hdiff, frobeniusNorm_sq_diagonal_fin_two]; norm_num,
      norm_nonneg (Matrix.diagonal ![(1 : ℝ), 0] + 0 - M)]
  refine ⟨hres_old, hμ_old, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hμ_old, zero_smul, sub_zero, sub_zero, hres_new]
  · rw [hμ_old, zero_smul, sub_zero, sub_zero, hres_new]; norm_num
  · rw [mem_spcpConstraintSet_iff, hμ_old, zero_smul, sub_zero, sub_zero, hres_new]; norm_num
  · rw [spcpMu_def, hres_new]; norm_num
  · exact spcpProjStep_mem_spcpConstraintSet M (by norm_num) _

/-- Expanded closed-form update for `ppSpcpIterZ` in terms of `R = Z_L^k + Z_S^k - M` and
`μ = spcpMu M ε Z^k`, showing the `+ μ • R` term omitted in Appendix C.2 Eqs. (43a)--(43b). -/
theorem ppSpcpIterZ_succ_eq {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (lam ε α : ℝ) (k : ℕ) :
    let Zk := ppSpcpIterZ M lam ε α k
    let R := Zk.1 + Zk.2 - M
    let μ := spcpMu M ε Zk
    ppSpcpIterZ M lam ε α (k + 1) =
      (svt (Zk.1 - (2 * μ) • R) α + μ • R,
       shrinkMat (Zk.2 - (2 * μ) • R) (α * lam) + μ • R) := by
  intro Zk R μ
  change (let Xk := spcpProjStep M ε Zk
    (Zk.1 + svt ((2 : ℝ) • Xk.1 - Zk.1) α - Xk.1,
     Zk.2 + shrinkMat ((2 : ℝ) • Xk.2 - Zk.2) (α * lam) - Xk.2)) = _
  rw [spcpProjStep_def]
  have h1 : (2 : ℝ) • (Zk.1 - μ • R) - Zk.1 = Zk.1 - (2 * μ) • R := by module
  have h2 : (2 : ℝ) • (Zk.2 - μ • R) - Zk.2 = Zk.2 - (2 * μ) • R := by module
  have h3 : Zk.1 + svt (Zk.1 - (2 * μ) • R) α - (Zk.1 - μ • R) =
      svt (Zk.1 - (2 * μ) • R) α + μ • R := by module
  have h4 : Zk.2 + shrinkMat (Zk.2 - (2 * μ) • R) (α * lam) - (Zk.2 - μ • R) =
      shrinkMat (Zk.2 - (2 * μ) • R) (α * lam) + μ • R := by module
  exact Prod.ext (by dsimp only; rw [h1, h3]) (by dsimp only; rw [h2, h4])

/-- Counterexample to Appendix C.2 Eqs. (43a)--(43b) and Section 3.2 Remark ("Similarity of PP
to Proximal Gradient"): on `M = diag(2) ∈ ℝ^{1 × 1}` with `λ = 1`, `ε = 0`, `α = 1` and initial
iterate `(M, 0)`, step `k = 1` gives `Z^1 = (diag(1), 0)` matching Proximal Gradient, but at step
`k = 2` the true PP auxiliary iterate is `Z^2 = (diag(1 / 2), diag(-1 / 2))`, whereas both the
truncated Appendix C.2 Eqs. (43a)--(43b) formula (omitting `+ μ_k R^k`) and the Proximal Gradient
iteration Eqs. (55a)--(55b) yield `(diag(1), 0)`. -/
theorem exists_counterexample_spcp_eq43_and_pg :
    ∃ (M : Matrix (Fin 1) (Fin 1) ℝ) (lam α : ℝ), 0 < lam ∧ 0 < α ∧
      let eq43Step (Z : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ) :=
        let R := Z.1 + Z.2 - M; let μ := spcpMu M 0 Z
        (svt (Z.1 - (2 * μ) • R) α, shrinkMat (Z.2 - (2 * μ) • R) (α * lam))
      let pgStep (Z : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ) :=
        (svt (M - Z.2) α, shrinkMat (M - Z.1) (α * lam))
      ppSpcpIterZ M lam 0 α 1 = (Matrix.diagonal ![(1 : ℝ)], 0) ∧
      pgStep (M, 0) = (Matrix.diagonal ![(1 : ℝ)], 0) ∧
      ppSpcpIterZ M lam 0 α 2 = (Matrix.diagonal ![(1 / 2 : ℝ)], Matrix.diagonal ![(-1 / 2 : ℝ)]) ∧
      eq43Step (ppSpcpIterZ M lam 0 α 1) = (Matrix.diagonal ![(1 : ℝ)], 0) ∧
      pgStep (pgStep (M, 0)) = (Matrix.diagonal ![(1 : ℝ)], 0) ∧
      ppSpcpIterZ M lam 0 α 2 ≠ eq43Step (ppSpcpIterZ M lam 0 α 1) ∧
      ppSpcpIterZ M lam 0 α 2 ≠ pgStep (pgStep (M, 0)) := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![(2 : ℝ)]
  refine ⟨M, 1, 1, zero_lt_one, zero_lt_one, ?_⟩
  dsimp only
  have hsvt2 : svt M 1 = Matrix.diagonal ![(1 : ℝ)] := by
    rw [svt_def, Matrix.singularValueThreshold_diagonal_of_nonneg
      (fun i ↦ by fin_cases i; norm_num) zero_le_one]
    congr 1; funext i; fin_cases i; norm_num [Matrix.nonnegVecShrinkage_apply]
  have hsh0 : shrinkMat (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 * 1) = 0 := by
    ext i j; simp [shrinkMat_apply, shrinkScalar_apply, realSgn_apply]
  have hsh1 : shrinkMat (Matrix.diagonal ![(1 : ℝ)]) (1 * 1) = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp only [shrinkMat_apply, Matrix.diagonal_apply, ↓reduceIte, shrinkScalar_apply,
      realSgn_apply]
    norm_num
  have hZ1 : ppSpcpIterZ M 1 0 1 1 = (Matrix.diagonal ![(1 : ℝ)], 0) := by
    rw [ppSpcpIterZ_succ_eq M 1 0 1 0, ppSpcpIterZ_zero]
    have hR0 : M + (0 : Matrix (Fin 1) (Fin 1) ℝ) - M = 0 := by module
    have hμ0 : spcpMu M 0 (M, (0 : Matrix (Fin 1) (Fin 1) ℝ)) = 0 := by
      rw [spcpMu_def, hR0, norm_zero, mul_zero, div_zero, max_self]
    dsimp only
    rw [hR0, hμ0, mul_zero, zero_smul, sub_zero, sub_zero, add_zero, add_zero, hsvt2, hsh0]
  have hPG1 : (svt (M - (0 : Matrix (Fin 1) (Fin 1) ℝ)) 1,
      shrinkMat (M - M) (1 * 1)) = (Matrix.diagonal ![(1 : ℝ)], 0) := by
    rw [sub_zero, sub_self, hsvt2, hsh0]
  have hR1 : Matrix.diagonal ![(1 : ℝ)] + (0 : Matrix (Fin 1) (Fin 1) ℝ) - M =
      Matrix.diagonal ![(-1 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j; simp [M]; norm_num
  have hR1_norm : ‖Matrix.diagonal ![(-1 : ℝ)]‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp
  have hμ1 : spcpMu M 0 (Matrix.diagonal ![(1 : ℝ)], (0 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 / 2 := by
    rw [spcpMu_def, hR1, hR1_norm]; norm_num
  have hargL : Matrix.diagonal ![(1 : ℝ)] -
      (2 * (1 / 2 : ℝ)) • Matrix.diagonal ![(-1 : ℝ)] = M := by
    ext i j; fin_cases i; fin_cases j; simp [M]; norm_num
  have hargS : (0 : Matrix (Fin 1) (Fin 1) ℝ) -
      (2 * (1 / 2 : ℝ)) • Matrix.diagonal ![(-1 : ℝ)] = Matrix.diagonal ![(1 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j; simp
  have hhalfL : Matrix.diagonal ![(1 : ℝ)] + (1 / 2 : ℝ) • Matrix.diagonal ![(-1 : ℝ)] =
      Matrix.diagonal ![(1 / 2 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hhalfS : (0 : Matrix (Fin 1) (Fin 1) ℝ) + (1 / 2 : ℝ) • Matrix.diagonal ![(-1 : ℝ)] =
      Matrix.diagonal ![(-1 / 2 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hZ2 : ppSpcpIterZ M 1 0 1 2 =
      (Matrix.diagonal ![(1 / 2 : ℝ)], Matrix.diagonal ![(-1 / 2 : ℝ)]) := by
    rw [ppSpcpIterZ_succ_eq M 1 0 1 1, hZ1]
    dsimp only; rw [hR1, hμ1, hargL, hargS, hsvt2, hsh1, hhalfL, hhalfS]
  have heq43 : (let Z := ppSpcpIterZ M 1 0 1 1
      let R := Z.1 + Z.2 - M; let μ := spcpMu M 0 Z
      (svt (Z.1 - (2 * μ) • R) 1, shrinkMat (Z.2 - (2 * μ) • R) (1 * 1))) =
      (Matrix.diagonal ![(1 : ℝ)], 0) := by
    dsimp only; rw [hZ1]; dsimp only; rw [hR1, hμ1, hargL, hargS, hsvt2, hsh1]
  have hPG2 : (svt (M - (svt (M - (0 : Matrix (Fin 1) (Fin 1) ℝ)) 1,
        shrinkMat (M - M) (1 * 1)).2) 1,
      shrinkMat (M - (svt (M - (0 : Matrix (Fin 1) (Fin 1) ℝ)) 1,
        shrinkMat (M - M) (1 * 1)).1) (1 * 1)) = (Matrix.diagonal ![(1 : ℝ)], 0) := by
    rw [hPG1]; dsimp only
    rw [sub_zero, hsvt2, show M - Matrix.diagonal ![(1 : ℝ)] = Matrix.diagonal ![(1 : ℝ)] by
      ext i j; fin_cases i; fin_cases j; simp [M]; norm_num, hsh1]
  have hne : (Matrix.diagonal ![(1 / 2 : ℝ)], Matrix.diagonal ![(-1 / 2 : ℝ)]) ≠
      (Matrix.diagonal ![(1 : ℝ)], (0 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    intro h
    have h00 := congrArg (fun p ↦ p.1 0 0) h
    norm_num at h00
  refine ⟨hZ1, hPG1, hZ2, heq43, hPG2, ?_, ?_⟩
  · rw [hZ2, heq43]; exact hne
  · rw [hZ2, hPG2]; exact hne

end StablePrincipalComponentPursuit

/-! ### Section 3.4: Stable Matrix Completion (SMC) -/

section StableMatrixCompletion

/-- Orthogonal projection $\mathcal{P}_\Omega(X)$ onto matrices supported on `Ω`:
`projMask Ω X i j = X i j` if `(i, j) ∈ Ω` and `0` otherwise. -/
def projMask {m n : Type*} [DecidableEq m] [DecidableEq n]
    (Ω : Finset (m × n)) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ if (i, j) ∈ Ω then X i j else 0

/-- Definitional unfolding of `projMask`. -/
theorem projMask_def {m n : Type*} [DecidableEq m] [DecidableEq n]
    (Ω : Finset (m × n)) (X : Matrix m n ℝ) :
    projMask Ω X = Matrix.of fun i j ↦ if (i, j) ∈ Ω then X i j else 0 := rfl

/-- Entrywise evaluation of `projMask`. -/
@[simp, grind =] theorem projMask_apply {m n : Type*} [DecidableEq m] [DecidableEq n]
    (Ω : Finset (m × n)) (X : Matrix m n ℝ) (i : m) (j : n) :
    projMask Ω X i j = if (i, j) ∈ Ω then X i j else 0 := rfl

/-- Complementary projection $\mathcal{P}_{\Omega^\perp}(X)$ onto matrices vanishing on `Ω`:
`projMaskCompl Ω X i j = X i j` if `(i, j) ∉ Ω` and `0` otherwise. -/
def projMaskCompl {m n : Type*} [DecidableEq m] [DecidableEq n]
    (Ω : Finset (m × n)) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ if (i, j) ∉ Ω then X i j else 0

/-- Definitional unfolding of `projMaskCompl`. -/
theorem projMaskCompl_def {m n : Type*} [DecidableEq m] [DecidableEq n]
    (Ω : Finset (m × n)) (X : Matrix m n ℝ) :
    projMaskCompl Ω X = Matrix.of fun i j ↦ if (i, j) ∉ Ω then X i j else 0 := rfl

/-- Entrywise evaluation of `projMaskCompl`. -/
@[simp, grind =] theorem projMaskCompl_apply {m n : Type*} [DecidableEq m] [DecidableEq n]
    (Ω : Finset (m × n)) (X : Matrix m n ℝ) (i : m) (j : n) :
    projMaskCompl Ω X i j = if (i, j) ∉ Ω then X i j else 0 := rfl

/-- Orthogonal direct-sum decomposition `projMask Ω X + projMaskCompl Ω X = X`. -/
theorem projMask_add_projMaskCompl {m n : Type*} [DecidableEq m] [DecidableEq n]
    (Ω : Finset (m × n)) (X : Matrix m n ℝ) : projMask Ω X + projMaskCompl Ω X = X := by
  ext i j; simp only [Matrix.add_apply, projMask_apply, projMaskCompl_apply]
  by_cases h : (i, j) ∈ Ω <;> simp [h]

/-- Frobenius orthogonality between `projMask Ω X` and `projMaskCompl Ω Y`. -/
theorem frobenius_inner_projMask_projMaskCompl {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (Ω : Finset (m × n)) (X Y : Matrix m n ℝ) :
    ⟪projMask Ω X, projMaskCompl Ω Y⟫_ℝ = 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [projMask_apply, projMaskCompl_apply]; by_cases h : (i, j) ∈ Ω <;> simp [h]
private lemma projMask_add {m n : Type*} [DecidableEq m] [DecidableEq n] (Ω : Finset (m × n))
    (X Y : Matrix m n ℝ) : projMask Ω (X + Y) = projMask Ω X + projMask Ω Y := by
  ext i j; simp only [projMask_apply, Matrix.add_apply]; split_ifs <;> simp
private lemma projMask_sub {m n : Type*} [DecidableEq m] [DecidableEq n] (Ω : Finset (m × n))
    (X Y : Matrix m n ℝ) : projMask Ω (X - Y) = projMask Ω X - projMask Ω Y := by
  ext i j; simp only [projMask_apply, Matrix.sub_apply]; split_ifs <;> simp
private lemma projMask_smul {m n : Type*} [DecidableEq m] [DecidableEq n] (Ω : Finset (m × n))
    (c : ℝ) (X : Matrix m n ℝ) : projMask Ω (c • X) = c • projMask Ω X := by
  ext i j; simp only [projMask_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
@[simp] private lemma projMask_projMask {m n : Type*} [DecidableEq m] [DecidableEq n]
    (Ω : Finset (m × n)) (X : Matrix m n ℝ) : projMask Ω (projMask Ω X) = projMask Ω X := by
  ext i j; simp only [projMask_apply]; split_ifs <;> rfl
@[simp] private lemma projMask_projMaskCompl {m n : Type*} [DecidableEq m] [DecidableEq n]
    (Ω : Finset (m × n)) (X : Matrix m n ℝ) : projMask Ω (projMaskCompl Ω X) = 0 := by
  ext i j; simp only [projMask_apply, projMaskCompl_apply, Matrix.zero_apply]
  by_cases h : (i, j) ∈ Ω <;> simp [h]
private lemma inner_projMask_right {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (Ω : Finset (m × n)) (X Y : Matrix m n ℝ) :
    ⟪X, projMask Ω Y⟫_ℝ = ⟪projMask Ω X, projMask Ω Y⟫_ℝ := by
  conv_lhs => rw [← projMask_add_projMaskCompl Ω X]
  rw [inner_add_left, show ⟪projMaskCompl Ω X, projMask Ω Y⟫_ℝ = 0 from
    by rw [real_inner_comm]; exact frobenius_inner_projMask_projMaskCompl Ω Y X, add_zero]

/-- Feasible set $\mathcal{C} = \{X \mid \|\mathcal{P}_\Omega(X - M)\|_F \le \varepsilon\}$
for Stable Matrix Completion. -/
def smcConstraintSet {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) (ε : ℝ) : Set (Matrix (Fin n₁) (Fin n₂) ℝ) :=
  {X | ‖projMask Ω (X - M)‖ ≤ ε}

/-- Definitional unfolding of `smcConstraintSet`. -/
theorem smcConstraintSet_def {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) (ε : ℝ) :
    smcConstraintSet M Ω ε = {X | ‖projMask Ω (X - M)‖ ≤ ε} := rfl

/-- Membership characterization for `smcConstraintSet`. -/
@[simp, grind =] theorem mem_smcConstraintSet_iff {n₁ n₂ : ℕ} {M : Matrix (Fin n₁) (Fin n₂) ℝ}
    {Ω : Finset (Fin n₁ × Fin n₂)} {ε : ℝ} {X : Matrix (Fin n₁) (Fin n₂) ℝ} :
    X ∈ smcConstraintSet M Ω ε ↔ ‖projMask Ω (X - M)‖ ≤ ε := Iff.rfl

/-- Predicate asserting that `X` is an optimal solution to Stable Matrix Completion. -/
def IsSmcMinimizer {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) (ε : ℝ) (X : Matrix (Fin n₁) (Fin n₂) ℝ) : Prop :=
  X ∈ smcConstraintSet M Ω ε ∧ IsMinOn Matrix.nuclearNorm (smcConstraintSet M Ω ε) X

/-- Definitional unfolding of `IsSmcMinimizer`. -/
theorem isSmcMinimizer_def {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) (ε : ℝ) (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    IsSmcMinimizer M Ω ε X =
      (X ∈ smcConstraintSet M Ω ε ∧ IsMinOn Matrix.nuclearNorm (smcConstraintSet M Ω ε) X) := rfl

/-- Logical equivalence characterizing `IsSmcMinimizer`. -/
@[simp, grind =] theorem isSmcMinimizer_iff {n₁ n₂ : ℕ} {M : Matrix (Fin n₁) (Fin n₂) ℝ}
    {Ω : Finset (Fin n₁ × Fin n₂)} {ε : ℝ} {X : Matrix (Fin n₁) (Fin n₂) ℝ} :
    IsSmcMinimizer M Ω ε X ↔
      X ∈ smcConstraintSet M Ω ε ∧ IsMinOn Matrix.nuclearNorm (smcConstraintSet M Ω ε) X := Iff.rfl

/-- Closed-form Euclidean projection onto `smcConstraintSet M Ω ε`: returns `Z` when
`‖P_Ω(Z - M)‖_F ≤ ε`, and `P_Ω(((d - ε) / d) • M + (ε / d) • Z) + P_{Ω^c}(Z)` otherwise,
where `d = ‖P_Ω(Z - M)‖_F`. -/
noncomputable def smcProjStep {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) (ε : ℝ) (Z : Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix (Fin n₁) (Fin n₂) ℝ :=
  let d := ‖projMask Ω (Z - M)‖
  if d ≤ ε then Z else projMask Ω (((d - ε) / d) • M + (ε / d) • Z) + projMaskCompl Ω Z

/-- Definitional unfolding of `smcProjStep`. -/
theorem smcProjStep_def {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) (ε : ℝ) (Z : Matrix (Fin n₁) (Fin n₂) ℝ) :
    smcProjStep M Ω ε Z = let d := ‖projMask Ω (Z - M)‖
      if d ≤ ε then Z
      else projMask Ω (((d - ε) / d) • M + (ε / d) • Z) + projMaskCompl Ω Z := rfl
private lemma projMask_smcProjStep_sub_of_lt {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) {ε : ℝ} (hε : 0 ≤ ε)
    {Z : Matrix (Fin n₁) (Fin n₂) ℝ} (hZ : ε < ‖projMask Ω (Z - M)‖) :
    projMask Ω (smcProjStep M Ω ε Z - M) = (ε / ‖projMask Ω (Z - M)‖) • projMask Ω (Z - M) := by
  set d := ‖projMask Ω (Z - M)‖; have hpos : 0 < d := lt_of_le_of_lt hε hZ
  have hU : smcProjStep M Ω ε Z =
      projMask Ω (((d - ε) / d) • M + (ε / d) • Z) + projMaskCompl Ω Z := by
    rw [smcProjStep_def]; exact ite_eq_right (not_le.2 hZ)
  rw [hU, projMask_sub, projMask_add, projMask_projMask, projMask_projMaskCompl, add_zero,
    ← projMask_sub, ← projMask_smul]
  congr 1; ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hpos.ne']; ring

/-- Every projected matrix `smcProjStep M Ω ε Z` belongs to `smcConstraintSet M Ω ε` for `0 ≤ ε`. -/
theorem smcProjStep_mem_smcConstraintSet {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) {ε : ℝ} (hε : 0 ≤ ε) (Z : Matrix (Fin n₁) (Fin n₂) ℝ) :
    smcProjStep M Ω ε Z ∈ smcConstraintSet M Ω ε := by
  rw [mem_smcConstraintSet_iff]
  rcases le_or_gt ‖projMask Ω (Z - M)‖ ε with hle | hlt
  · rw [smcProjStep_def, ite_eq_left hle]; exact hle
  · have hpos : 0 < ‖projMask Ω (Z - M)‖ := lt_of_le_of_lt hε hlt
    rw [projMask_smcProjStep_sub_of_lt M Ω hε hlt, norm_smul,
      Real.norm_of_nonneg (div_nonneg hε hpos.le), div_mul_cancel₀ _ hpos.ne']

/-- Variational inner-product characterization of `smcProjStep`: for `0 ≤ ε` and any feasible
`X ∈ smcConstraintSet M Ω ε`, `⟪X - smcProjStep M Ω ε Z, Z - smcProjStep M Ω ε Z⟫_ℝ ≤ 0`. -/
theorem smcProjStep_inner_nonpos {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) {ε : ℝ} (hε : 0 ≤ ε)
    (Z X : Matrix (Fin n₁) (Fin n₂) ℝ) (hX : X ∈ smcConstraintSet M Ω ε) :
    ⟪X - smcProjStep M Ω ε Z, Z - smcProjStep M Ω ε Z⟫_ℝ ≤ 0 := by
  rcases le_or_gt ‖projMask Ω (Z - M)‖ ε with hle | hlt
  · rw [smcProjStep_def, ite_eq_left hle, sub_self, inner_zero_right]
  · set R := projMask Ω (Z - M); set d := ‖R‖; have hpos : 0 < d := lt_of_le_of_lt hε hlt
    set U := smcProjStep M Ω ε Z
    have hU_eq : U = projMask Ω (((d - ε) / d) • M + (ε / d) • Z) + projMaskCompl Ω Z := by
      dsimp [U]; rw [smcProjStep_def]; exact ite_eq_right (not_le.2 hlt)
    have hZU : Z - U = ((d - ε) / d) • R := by
      rw [show Z - U = projMask Ω (Z - (((d - ε) / d) • M + (ε / d) • Z)) by
        conv_lhs => rw [← projMask_add_projMaskCompl Ω Z, hU_eq]
        rw [projMask_sub]; abel, ← projMask_smul]
      congr 1; ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hpos.ne']; ring
    have hXU_proj : projMask Ω (X - U) = projMask Ω (X - M) - (ε / d) • R := by
      rw [show X - U = (X - M) - (U - M) by abel, projMask_sub,
        projMask_smcProjStep_sub_of_lt M Ω hε hlt]
    have hcs := (real_inner_le_norm (projMask Ω (X - M)) R).trans
      (mul_le_mul_of_nonneg_right (mem_smcConstraintSet_iff.1 hX) (norm_nonneg R))
    rw [hZU, frobenius_inner_smul_right, inner_projMask_right, hXU_proj, inner_sub_left,
      frobenius_inner_smul_left, real_inner_self_eq_norm_sq,
      show (ε / d) * d ^ 2 = (1 - (d - ε) / d) * d ^ 2 by field_simp [hpos.ne']; ring]
    exact inner_ball_sub_sq_nonpos (div_nonneg (sub_nonneg.2 hlt.le) hpos.le)
      (by field_simp [hpos.ne']; ring) hcs

/-- Variational projection optimality for `smcProjStep`: for `0 ≤ ε`, `smcProjStep M Ω ε Z`
minimizes `X ↦ (1 / 2) * ‖X - Z‖_F ^ 2` over `smcConstraintSet M Ω ε`. -/
theorem smcProjStep_isMinOn {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) {ε : ℝ} (hε : 0 ≤ ε) (Z : Matrix (Fin n₁) (Fin n₂) ℝ) :
    IsMinOn (fun X : Matrix (Fin n₁) (Fin n₂) ℝ ↦ (1 / 2 : ℝ) * ‖X - Z‖ ^ 2)
      (smcConstraintSet M Ω ε) (smcProjStep M Ω ε Z) :=
  isMinOn_iff.2 fun X hX ↦ by
    linarith [half_norm_sq_sub_inner X (smcProjStep M Ω ε Z) Z,
      smcProjStep_inner_nonpos M Ω hε Z X hX]

/-- Linear map representing `X ↦ projMask Ω X` on vectorized Euclidean space. -/
def smcMaskLin (n₁ n₂ : ℕ) (Ω : Finset (Fin n₁ × Fin n₂)) :
    EuclideanSpace ℝ (Fin (n₁ * n₂)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n₁ * n₂)) where
  toFun v := matToVec (projMask Ω (matOfVec v))
  map_add' _ _ := by
    ext k; simp only [matToVec_apply, projMask_apply, matOfVec_apply, PiLp.add_apply]
    split_ifs <;> ring
  map_smul' _ _ := by
    ext k; simp only [matToVec_apply, projMask_apply, matOfVec_apply, PiLp.smul_apply,
      smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Matrix representation of the entrywise mask projection `X ↦ projMask Ω X` on vectorized
`(n₁ * n₂)`-dimensional Euclidean space. -/
noncomputable def smcMaskMat (n₁ n₂ : ℕ) (Ω : Finset (Fin n₁ × Fin n₂)) :
    Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) ℝ := Matrix.toEuclideanLin.symm (smcMaskLin n₁ n₂ Ω)

/-- Action of `smcMaskMat n₁ n₂ Ω` on `EuclideanSpace`. -/
theorem toEuclideanLin_smcMaskMat (n₁ n₂ : ℕ) (Ω : Finset (Fin n₁ × Fin n₂))
    (v : EuclideanSpace ℝ (Fin (n₁ * n₂))) :
    (smcMaskMat n₁ n₂ Ω).toEuclideanLin v = matToVec (projMask Ω (matOfVec v)) :=
  congrArg (fun f ↦ f v) (Matrix.toEuclideanLin.apply_symm_apply (smcMaskLin n₁ n₂ Ω))
private lemma mem_constraintSet_matToVec_smc_iff {n₁ n₂ : ℕ}
    {M : Matrix (Fin n₁) (Fin n₂) ℝ} {Ω : Finset (Fin n₁ × Fin n₂)} {ε : ℝ}
    {X : Matrix (Fin n₁) (Fin n₂) ℝ} :
    matToVec X ∈ constraintSet (smcMaskMat n₁ n₂ Ω) (matToVec (projMask Ω M)) ε ↔
      X ∈ smcConstraintSet M Ω ε := by
  rw [mem_constraintSet_iff, toEuclideanLin_smcMaskMat, matOfVec_matToVec,
    show matToVec (projMask Ω X) - matToVec (projMask Ω M) =
      matToVec (projMask Ω (X - M)) from by rw [projMask_sub]; rfl,
    norm_matToVec, mem_smcConstraintSet_iff]

/-- Equivalence between `smcProjStep M Ω ε Z` and the vectorized Euclidean constraint projection
`projConstraint (smcMaskMat n₁ n₂ Ω) (matToVec (projMask Ω M)) ε (matToVec Z)`. -/
theorem smcProjStep_eq_projConstraint {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) {ε : ℝ} (hε : 0 ≤ ε) (Z : Matrix (Fin n₁) (Fin n₂) ℝ) :
    matToVec (smcProjStep M Ω ε Z) =
      projConstraint (smcMaskMat n₁ n₂ Ω) (matToVec (projMask Ω M)) ε (matToVec Z) :=
  projConstraint_of_retract matToVec_matOfVec (fun _ _ ↦ rfl) (fun X Y ↦ ⟪X, Y⟫_ℝ) inner_matToVec
    (fun _ ↦ mem_constraintSet_matToVec_smc_iff) (smcProjStep_mem_smcConstraintSet M Ω hε Z)
    (smcProjStep_inner_nonpos M Ω hε Z)

/-- Auxiliary sequence `{Z^k}` generated by the Stable Matrix Completion Proximal Projection
algorithm, initialized at `projMask Ω M`. -/
noncomputable def ppSmcIterZ {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) (ε α : ℝ) : ℕ → Matrix (Fin n₁) (Fin n₂) ℝ
  | 0 => projMask Ω M
  | k + 1 =>
      let Zk := ppSmcIterZ M Ω ε α k; let Xk := smcProjStep M Ω ε Zk
      Zk + svt ((2 : ℝ) • Xk - Zk) α - Xk

/-- Initial auxiliary iterate `ppSmcIterZ M Ω ε α 0 = projMask Ω M`. -/
theorem ppSmcIterZ_zero {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) (ε α : ℝ) : ppSmcIterZ M Ω ε α 0 = projMask Ω M := rfl

/-- Recursive step for `ppSmcIterZ`. -/
theorem ppSmcIterZ_succ {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) (ε α : ℝ) (k : ℕ) : ppSmcIterZ M Ω ε α (k + 1) =
      let Zk := ppSmcIterZ M Ω ε α k; let Xk := smcProjStep M ε (Ω := Ω) Zk
      Zk + svt ((2 : ℝ) • Xk - Zk) α - Xk := rfl

/-- Primal sequence `{X^k}` generated by the Stable Matrix Completion Proximal Projection
algorithm. -/
noncomputable def ppSmcIter {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) (ε α : ℝ) (k : ℕ) : Matrix (Fin n₁) (Fin n₂) ℝ :=
  smcProjStep M Ω ε (ppSmcIterZ M Ω ε α k)

/-- Definitional unfolding of `ppSmcIter`. -/
theorem ppSmcIter_def {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) (ε α : ℝ) (k : ℕ) :
    ppSmcIter M Ω ε α k = smcProjStep M Ω ε (ppSmcIterZ M Ω ε α k) := rfl

/-- Initial primal iterate `ppSmcIter M Ω ε α 0 = projMask Ω M` whenever `0 ≤ ε`. -/
theorem ppSmcIter_zero {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ) :
    ppSmcIter M Ω ε α 0 = projMask Ω M := by
  rw [ppSmcIter_def, ppSmcIterZ_zero, smcProjStep_def]
  exact ite_eq_left (by rw [projMask_sub, projMask_projMask, sub_self, norm_zero]; exact hε)

/-- Every primal iterate `X^k` of the Stable Matrix Completion Proximal Projection algorithm
belongs to `smcConstraintSet M Ω ε` when `0 ≤ ε`. -/
theorem ppSmcIter_feasible {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ) (k : ℕ) :
    ppSmcIter M Ω ε α k ∈ smcConstraintSet M Ω ε :=
  smcProjStep_mem_smcConstraintSet M Ω hε (ppSmcIterZ M Ω ε α k)
private lemma condC1_smcVecObj (n₁ n₂ : ℕ) : CondC1 (fun v : EuclideanSpace ℝ (Fin (n₁ * n₂)) ↦
      (Matrix.nuclearNorm (matOfVec v) : EReal)) := by
  refine condC1_of_continuous_convexOn
    (Matrix.continuous_nuclearNorm.comp (continuous_matrix fun _ _ ↦ PiLp.continuous_apply 2 _ _))
    ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hadd : matOfVec (a • u + b • v) = a • matOfVec u + b • matOfVec v := rfl
  dsimp only; rw [hadd]
  exact Matrix.convexOn_nuclearNorm.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
private lemma isCoercive_smcVecObj (n₁ n₂ : ℕ) : VariationalAnalysis.IsCoercive
      (fun v : EuclideanSpace ℝ (Fin (n₁ * n₂)) ↦ (Matrix.nuclearNorm (matOfVec v) : EReal)) := by
  refine isCoercive_of_mul_norm_le (c := 1) zero_lt_one fun v ↦ ?_
  rw [one_mul]; conv_lhs => rw [← matToVec_matOfVec v]
  rw [norm_matToVec]; exact Matrix.frobenius_norm_le_nuclearNorm (matOfVec v)
private lemma proxOp_smcVecObj {n₁ n₂ : ℕ} {α : ℝ} (hα : 0 < α)
    (v : EuclideanSpace ℝ (Fin (n₁ * n₂))) :
    proxOp (fun u ↦ (Matrix.nuclearNorm (matOfVec u) : EReal)) α hα v =
      matToVec (svt (matOfVec v) α) := by
  refine proxOp_coe_eq_of_isMin (condC1_smcVecObj n₁ n₂) hα fun w ↦ ?_
  have h1 : matToVec (svt (matOfVec v) α) - v = matToVec (svt (matOfVec v) α - matOfVec v) := by
    ext k; simp only [PiLp.sub_apply, matToVec_apply, matOfVec_apply, Matrix.sub_apply,
      finProdFinEquiv.apply_symm_apply]
  have h2 : w - v = matToVec (matOfVec w - matOfVec v) := by
    ext k; simp only [PiLp.sub_apply, matToVec_apply, matOfVec_apply, Matrix.sub_apply,
      finProdFinEquiv.apply_symm_apply]
  rw [matOfVec_matToVec, h1, h2, norm_matToVec, norm_matToVec]
  exact isMinOn_univ_iff.1 (isMin_svt hα.le (matOfVec v)) (matOfVec w)
private noncomputable def smcIdxEquiv (n₁ n₂ : ℕ) (Ω : Finset (Fin n₁ × Fin n₂)) :
    Ω ≃ Fin Ω.card := (Fintype.equivFin Ω).trans (finCongr (Fintype.card_coe Ω))
private noncomputable def smcRestrictVec {n₁ n₂ : ℕ} (Ω : Finset (Fin n₁ × Fin n₂))
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) : EuclideanSpace ℝ (Fin Ω.card) :=
  WithLp.toLp 2 fun k ↦ X ((smcIdxEquiv n₁ n₂ Ω).symm k).1.1 ((smcIdxEquiv n₁ n₂ Ω).symm k).1.2
private lemma norm_smcRestrictVec {n₁ n₂ : ℕ} (Ω : Finset (Fin n₁ × Fin n₂))
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) : ‖smcRestrictVec Ω X‖ = ‖projMask Ω X‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
    ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, ← Fintype.sum_prod_type']
  simp only [Real.norm_eq_abs, sq_abs]
  rw [show (∑ k : Fin Ω.card, (smcRestrictVec Ω X k) ^ 2) =
      ∑ k : Fin Ω.card, X ((smcIdxEquiv n₁ n₂ Ω).symm k).1.1
        ((smcIdxEquiv n₁ n₂ Ω).symm k).1.2 ^ 2 from rfl,
    Fintype.sum_equiv (smcIdxEquiv n₁ n₂ Ω).symm _ (fun p : Ω ↦ X p.1.1 p.1.2 ^ 2)
      (fun _ ↦ rfl), Finset.univ_eq_attach,
    Finset.sum_attach Ω (fun p : Fin n₁ × Fin n₂ ↦ X p.1 p.2 ^ 2),
    show (∑ p : Fin n₁ × Fin n₂, projMask Ω X p.1 p.2 * projMask Ω X p.1 p.2) =
      ∑ p ∈ Finset.univ.filter (· ∈ Ω), X p.1 p.2 ^ 2 from by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hp : p ∈ Ω <;> simp [projMask_apply, hp, sq],
    Finset.filter_univ_mem]
private noncomputable def smcRestrictLin (n₁ n₂ : ℕ) (Ω : Finset (Fin n₁ × Fin n₂)) :
    EuclideanSpace ℝ (Fin (n₁ * n₂)) →ₗ[ℝ] EuclideanSpace ℝ (Fin Ω.card) where
  toFun v := smcRestrictVec Ω (matOfVec v)
  map_add' _ _ := by ext k; simp [smcRestrictVec]
  map_smul' _ _ := by ext k; simp [smcRestrictVec]
private noncomputable def smcRestrictMat (n₁ n₂ : ℕ) (Ω : Finset (Fin n₁ × Fin n₂)) :
    Matrix (Fin Ω.card) (Fin (n₁ * n₂)) ℝ := Matrix.toEuclideanLin.symm (smcRestrictLin n₁ n₂ Ω)
private lemma toEuclideanLin_smcRestrictMat (n₁ n₂ : ℕ) (Ω : Finset (Fin n₁ × Fin n₂))
    (v : EuclideanSpace ℝ (Fin (n₁ * n₂))) :
    (smcRestrictMat n₁ n₂ Ω).toEuclideanLin v = smcRestrictVec Ω (matOfVec v) :=
  congrArg (fun f ↦ f v) (Matrix.toEuclideanLin.apply_symm_apply (smcRestrictLin n₁ n₂ Ω))
private lemma rank_smcRestrictMat (n₁ n₂ : ℕ) (Ω : Finset (Fin n₁ × Fin n₂)) :
    (smcRestrictMat n₁ n₂ Ω).rank = Ω.card := by
  refine rank_toEuclideanLin_symm_eq (smcRestrictLin n₁ n₂ Ω)
    (fun w ↦ matToVec (Matrix.of fun i j ↦
      if h : (i, j) ∈ Ω then w (smcIdxEquiv n₁ n₂ Ω ⟨(i, j), h⟩) else 0)) fun w ↦ ?_
  have h := toEuclideanLin_smcRestrictMat n₁ n₂ Ω (matToVec (Matrix.of fun i j ↦
    if h : (i, j) ∈ Ω then w (smcIdxEquiv n₁ n₂ Ω ⟨(i, j), h⟩) else 0))
  rw [smcRestrictMat, Matrix.toEuclideanLin.apply_symm_apply] at h; rw [h, matOfVec_matToVec]
  ext k; have hk : ((smcIdxEquiv n₁ n₂ Ω).symm k).1 ∈ Ω := ((smcIdxEquiv n₁ n₂ Ω).symm k).2
  rw [smcRestrictVec, PiLp.toLp_apply, Matrix.of_apply, dite_eq_left hk]
  exact congrArg w ((smcIdxEquiv n₁ n₂ Ω).apply_symm_apply k)
private lemma mem_constraintSet_restrict_iff {n₁ n₂ : ℕ}
    {M : Matrix (Fin n₁) (Fin n₂) ℝ} {Ω : Finset (Fin n₁ × Fin n₂)} {ε : ℝ}
    {X : Matrix (Fin n₁) (Fin n₂) ℝ} :
    matToVec X ∈ constraintSet (smcRestrictMat n₁ n₂ Ω) (smcRestrictVec Ω M) ε ↔
      X ∈ smcConstraintSet M Ω ε := by
  have hsub : smcRestrictVec Ω X - smcRestrictVec Ω M = smcRestrictVec Ω (X - M) := rfl
  rw [mem_constraintSet_iff, toEuclideanLin_smcRestrictMat, matOfVec_matToVec, hsub,
    norm_smcRestrictVec, mem_smcConstraintSet_iff]
private lemma smcProjStep_eq_projConstraint_restrict {n₁ n₂ : ℕ}
    (M : Matrix (Fin n₁) (Fin n₂) ℝ) (Ω : Finset (Fin n₁ × Fin n₂)) {ε : ℝ} (hε : 0 ≤ ε)
    (Z : Matrix (Fin n₁) (Fin n₂) ℝ) : matToVec (smcProjStep M Ω ε Z) =
      projConstraint (smcRestrictMat n₁ n₂ Ω) (smcRestrictVec Ω M) ε (matToVec Z) :=
  projConstraint_of_retract matToVec_matOfVec (fun _ _ ↦ rfl) (fun X Y ↦ ⟪X, Y⟫_ℝ) inner_matToVec
    (fun _ ↦ mem_constraintSet_restrict_iff) (smcProjStep_mem_smcConstraintSet M Ω hε Z)
    (smcProjStep_inner_nonpos M Ω hε Z)
private lemma condC3_smcRestrict (n₁ n₂ : ℕ) (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) (ε : ℝ) :
    CondC3 (smcRestrictMat n₁ n₂ Ω) (smcRestrictVec Ω M) ε :=
  condC3_of_exists_eq (smcRestrictMat n₁ n₂ Ω) (smcRestrictVec Ω M) ε (matToVec M)
    (by rw [toEuclideanLin_smcRestrictMat, matOfVec_matToVec])
private lemma matToVec_ppSmcIterZ {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) {ε α : ℝ} (hε : 0 ≤ ε) (hα : 0 < α) (k : ℕ) :
    matToVec (ppSmcIterZ M Ω ε α k) = ppIterZ (fun u ↦ (Matrix.nuclearNorm (matOfVec u) : EReal))
        (smcRestrictMat n₁ n₂ Ω) (smcRestrictVec Ω M) ε α hα (matToVec (projMask Ω M)) k := by
  have hC2 : CondC2 (smcRestrictMat n₁ n₂ Ω) ε := Or.inl (rank_smcRestrictMat n₁ n₂ Ω)
  have hC3 := condC3_smcRestrict n₁ n₂ M Ω ε
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [ppSmcIterZ_succ, ppIterZ_succ, ppStepZ_def, ← ih]
      have hx : matToVec (smcProjStep M Ω ε (ppSmcIterZ M Ω ε α k)) =
          ppStepX (smcRestrictMat n₁ n₂ Ω) (smcRestrictVec Ω M) ε
            (matToVec (ppSmcIterZ M Ω ε α k)) := by
        rw [smcProjStep_eq_projConstraint_restrict M Ω hε, ppStepX_eq_projConstraint hε hC2 hC3]
      rw [← hx, show (2 : ℝ) • matToVec (smcProjStep M Ω ε (ppSmcIterZ M Ω ε α k)) -
          matToVec (ppSmcIterZ M Ω ε α k) =
          matToVec ((2 : ℝ) • smcProjStep M Ω ε (ppSmcIterZ M Ω ε α k) -
            ppSmcIterZ M Ω ε α k) from rfl,
        proxOp_smcVecObj hα, matOfVec_matToVec]; rfl

/-- Convergence of the Stable Matrix Completion Proximal Projection algorithm:
for any `M : Matrix (Fin n₁) (Fin n₂) ℝ`, `Ω : Finset (Fin n₁ × Fin n₂)`, `0 ≤ ε`,
and `0 < α`, `ppSmcIterZ` and `ppSmcIter` converge to limits `Z^⋆` and `X^⋆`, with `X^⋆`
an optimal solution to `(SMC)` and every iterate `X^k` feasible. -/
theorem tendsto_ppSmcIter {n₁ n₂ : ℕ}
    (M : Matrix (Fin n₁) (Fin n₂) ℝ) (Ω : Finset (Fin n₁ × Fin n₂)) {ε α : ℝ}
    (hε : 0 ≤ ε) (hα : 0 < α) : ∃ ZStar XStar : Matrix (Fin n₁) (Fin n₂) ℝ,
      Tendsto (ppSmcIterZ M Ω ε α) atTop (𝓝 ZStar) ∧ Tendsto (ppSmcIter M Ω ε α) atTop (𝓝 XStar) ∧
      IsSmcMinimizer M Ω ε XStar ∧ ∀ k : ℕ, ppSmcIter M Ω ε α k ∈ smcConstraintSet M Ω ε := by
  obtain ⟨ZStar, XStar, hz, hx, ⟨hmem, hmin⟩, hfeas⟩ :=
    tendsto_pp_of_retract hε hα matToVec matOfVec
      (continuous_matrix fun _ _ ↦ PiLp.continuous_apply 2 _ _) matOfVec_matToVec
      matToVec_matOfVec (fun X : Matrix (Fin n₁) (Fin n₂) ℝ ↦ (Matrix.nuclearNorm X : EReal))
      (smcConstraintSet M Ω ε) (fun _ ↦ mem_constraintSet_restrict_iff) (condC1_smcVecObj n₁ n₂)
      (Or.inl (rank_smcRestrictMat n₁ n₂ Ω)) (condC3_smcRestrict n₁ n₂ M Ω ε)
      (Or.inl (isCoercive_smcVecObj n₁ n₂)) (fun _ ↦ EReal.coe_ne_top _) (projMask Ω M)
      (ppSmcIterZ M Ω ε α) (ppSmcIter M Ω ε α) (matToVec_ppSmcIterZ M Ω hε hα)
      (fun k ↦ by rw [ppSmcIter_def, smcProjStep_eq_projConstraint_restrict M Ω hε])
      (fun k ↦ ppSmcIter_feasible M Ω hε α k)
  refine ⟨ZStar, XStar, hz, hx, ⟨hmem, isMinOn_iff.2 fun Y hY ↦ ?_⟩, hfeas⟩
  exact EReal.coe_le_coe_iff.1 (isMinOn_iff.1 hmin Y hY)

end StableMatrixCompletion

end Papers.arxiv_2407_16998
