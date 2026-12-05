module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Kuo Chen, Arnab Sen, Qiang Wu, "Joint
   parameter estimations for spin glasses", arXiv:2406.10760, https://arxiv.org/abs/2406.10760.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10760.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.Concentration.SubgaussianConvex
import PaperLib.Probability.RandomMatrix.SubgaussianOpNorm
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Operator-Norm Bounds and Concentration for Disordered Coupling Matrices (Section 3)

Formalization of Section 3 and Theorem 1.4 (`thm:J-norm`) of `arXiv:2406.10760` for the
graph-modulated sub-Gaussian coupling matrix $J = d^{-1/2} (A_{\mathcal{G}} \odot G)$:

- **Lemma 3.2 (`lem:mean-oper-norm`, `main.tex` L1475–1483)**:
  `integral_l2_opNorm_disorderCouplingMatrix_le`,
  `integral_l2_opNorm_disorderCouplingMatrix_le_of_degree_le`.
- **Lemma 3.3 (`lem:Jnorm-conc`, `main.tex` L1487–1514)**: `l2_opNorm_le_frobenius`,
  `prob_abs_l2_opNorm_disorderCouplingMatrix_sub_mean_ge_le` ($\kappa^2$ form, $\kappa > 0$), and
  `prob_abs_l2_opNorm_disorderCouplingMatrix_sub_mean_ge_le_kappa_pow_four` ($\kappa^4$,
  $1 \le \kappa$).
- **Theorem 1.4 (`thm:J-norm`, `main.tex` L360–368, L1516–1522)**:
  `prob_l2_opNorm_disorderCouplingMatrix_ge_le_single`,
  `tendsto_card_and_averageDegree_of_graphAssumptions`, `thm_J_norm`, and
  `tendsto_prob_l2_opNorm_le_one`.

## Formalization Notes

None for Section 3. Lemma 3.3 (`main.tex` line 1488) prints $\kappa^4$ in the denominator while
applying Proposition A.1 of [CDG23] with $K^2$; we provide both the sharper $\kappa^2$ bound for
all $\kappa > 0$ and the printed $\kappa^4$ form for $1 \le \kappa$.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal NNReal Topology BigOperators Matrix.Norms.L2Operator

namespace Papers.arxiv_2406_10760

/-! ### 1. Edge-Coordinate Matrix Reconstruction, Frobenius Bound, and Measurability -/

section EdgeMatrixHelpers

/-- Symmetric zero-diagonal matrix reconstructed from an upper-triangular edge-weight vector
`x : {p : V × V // p.1 < p.2 ∧ Γ.Adj p.1 p.2} → ℝ`. -/
def symmFromEdgeVec {V : Type*} [LinearOrder V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (x : {p : V × V // p.1 < p.2 ∧ Γ.Adj p.1 p.2} → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if hij : i < j then if hadj : Γ.Adj i j then x ⟨(i, j), hij, hadj⟩ else 0
    else if hji : j < i then if hadj : Γ.Adj j i then x ⟨(j, i), hji, hadj⟩ else 0
    else 0

/-- Definitional unfolding of `symmFromEdgeVec`. -/
theorem symmFromEdgeVec_def {V : Type*} [LinearOrder V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (x : {p : V × V // p.1 < p.2 ∧ Γ.Adj p.1 p.2} → ℝ) :
    symmFromEdgeVec Γ x = Matrix.of fun i j ↦
      if hij : i < j then if hadj : Γ.Adj i j then x ⟨(i, j), hij, hadj⟩ else 0
      else if hji : j < i then if hadj : Γ.Adj j i then x ⟨(j, i), hji, hadj⟩ else 0
      else 0 := by rfl

/-- Entrywise evaluation of `symmFromEdgeVec`. -/
@[simp, grind =]
theorem symmFromEdgeVec_apply {V : Type*} [LinearOrder V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (x : {p : V × V // p.1 < p.2 ∧ Γ.Adj p.1 p.2} → ℝ) (i j : V) :
    symmFromEdgeVec Γ x i j =
      if hij : i < j then if hadj : Γ.Adj i j then x ⟨(i, j), hij, hadj⟩ else 0
      else if hji : j < i then if hadj : Γ.Adj j i then x ⟨(j, i), hji, hadj⟩ else 0
      else 0 := by rfl

private noncomputable def edgeLinearMap {V : Type*} [Fintype V] [LinearOrder V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    ({p : V × V // p.1 < p.2 ∧ Γ.Adj p.1 p.2} → ℝ) →ₗ[ℝ] Matrix V V ℝ where
  toFun x := disorderCouplingMatrix Γ (symmFromEdgeVec Γ x)
  map_add' x y := by
    ext i j; simp only [disorderCouplingMatrix_apply, symmFromEdgeVec_apply, Matrix.add_apply,
      Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext i j; simp only [disorderCouplingMatrix_apply, symmFromEdgeVec_apply, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private lemma disorderCouplingMatrix_symmFromEdgeVec_eval {V : Type*} [Fintype V] [LinearOrder V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {G : Matrix V V ℝ} (hG : G.IsSymm) :
    disorderCouplingMatrix Γ (symmFromEdgeVec Γ fun e ↦ G e.1.1 e.1.2) =
      disorderCouplingMatrix Γ G := by
  ext i j; simp only [disorderCouplingMatrix_apply, symmFromEdgeVec_apply]
  by_cases hadj : Γ.Adj i j
  · rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hadj]
    · exact False.elim (Γ.ne_of_adj hadj rfl)
    · simp [not_lt.mpr hji.le, hji, hadj.symm, hadj, hG.apply i j]
  · simp [hadj]

private lemma card_edgeIdx_eq_card_edgeFinset {V : Type*} [Fintype V] [LinearOrder V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    Fintype.card {p : V × V // p.1 < p.2 ∧ Γ.Adj p.1 p.2} = Γ.edgeFinset.card := by
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun e _ ↦ s(e.1.1, e.1.2))
    (fun e _ ↦ SimpleGraph.mem_edgeFinset.mpr e.2.2) ?_ ?_
  · intro e₁ _ e₂ _ h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · exact False.elim (lt_asymm e₁.2.1 (h1 ▸ h2 ▸ e₂.2.1))
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : Γ.Adj u v := he
      rcases lt_or_gt_of_ne (Γ.ne_of_adj huv) with hlt | hlt
      · exact ⟨⟨(u, v), hlt, huv⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨(v, u), hlt, huv.symm⟩, Finset.mem_univ _, Sym2.eq_swap⟩

/-- Frobenius-norm upper bound on the $\ell^2$ operator norm of a real square matrix:
$\|A\|_2 \le \sqrt{\sum_{i, j} A_{i, j}^2}$. -/
theorem l2_opNorm_le_frobenius {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    ‖A‖ ≤ Real.sqrt (∑ i : V, ∑ j : V, A i j ^ 2) := by
  have hF_nn : 0 ≤ ∑ i : V, ∑ j : V, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hx_sq : ‖x‖ ^ 2 = ∑ j : V, x.ofLp j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun j _ ↦ by simp [sq_abs]
  have hAx_sq : ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A x‖ ^ 2 =
      ∑ i : V, (∑ j : V, A i j * x.ofLp j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, sq_abs]
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))
  calc ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A x‖ ^ 2
      = ∑ i : V, (∑ j : V, A i j * x.ofLp j) ^ 2 := hAx_sq
    _ ≤ ∑ i : V, (∑ j : V, A i j ^ 2) * ∑ j : V, x.ofLp j ^ 2 := Finset.sum_le_sum fun i _ ↦
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x.ofLp j)
    _ = (∑ i : V, ∑ j : V, A i j ^ 2) * ∑ j : V, x.ofLp j ^ 2 := (Finset.sum_mul _ _ _).symm
    _ = (Real.sqrt (∑ i : V, ∑ j : V, A i j ^ 2) * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hF_nn, hx_sq]

private lemma frobenius_sq_disorderCouplingMatrix_symmFromEdgeVec {V : Type*} [Fintype V]
    [LinearOrder V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (z : {p : V × V // p.1 < p.2 ∧ Γ.Adj p.1 p.2} → ℝ) :
    ∑ i : V, ∑ j : V, disorderCouplingMatrix Γ (symmFromEdgeVec Γ z) i j ^ 2 =
      (2 / Γ.averageDegree) * ∑ e : {p : V × V // p.1 < p.2 ∧ Γ.Adj p.1 p.2}, z e ^ 2 := by
  let g : V → V → ℝ := fun i j ↦
    if hij : i < j then if hadj : Γ.Adj i j then z ⟨(i, j), hij, hadj⟩ ^ 2 else 0 else 0
  have hterm (i j : V) :
      disorderCouplingMatrix Γ (symmFromEdgeVec Γ z) i j ^ 2 =
        (1 / Γ.averageDegree) * (g i j + g j i) := by
    rw [disorderCouplingMatrix_apply, symmFromEdgeVec_apply]
    by_cases hadj : Γ.Adj i j
    · rcases lt_trichotomy i j with hij | rfl | hji
      · simp [g, hij, hadj, not_lt.mpr hij.le, mul_pow,
          Real.sq_sqrt (SimpleGraph.averageDegree_nonneg Γ)]
      · exact False.elim (Γ.ne_of_adj hadj rfl)
      · simp [g, not_lt.mpr hji.le, hji, hadj.symm, hadj, mul_pow,
          Real.sq_sqrt (SimpleGraph.averageDegree_nonneg Γ)]
    · simp [g, hadj, show ¬ Γ.Adj j i from fun h ↦ hadj h.symm]
  have hupper : ∑ i : V, ∑ j : V, g i j =
      ∑ e : {p : V × V // p.1 < p.2 ∧ Γ.Adj p.1 p.2}, z e ^ 2 := by
    rw [← Fintype.sum_prod_type (fun p : V × V ↦ g p.1 p.2)]
    rw [(Finset.sum_filter_of_ne (p := fun p : V × V ↦ p.1 < p.2 ∧ Γ.Adj p.1 p.2) fun p _ hne ↦ by
      by_contra hnot; simp only [not_and] at hnot
      by_cases h1 : p.1 < p.2
      · exact hne (by simp [g, h1, hnot h1])
      · exact hne (by simp [g, h1])).symm]
    refine Finset.sum_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun e _ ↦ ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩)
      fun p hp ↦ by obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2; simp [g, h1, h2]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ g j i), hupper]
  ring

private lemma edgeLinearMap_norm_lip {V : Type*} [Fintype V] [LinearOrder V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (x y : {p : V × V // p.1 < p.2 ∧ Γ.Adj p.1 p.2} → ℝ) :
    |‖edgeLinearMap Γ x‖ - ‖edgeLinearMap Γ y‖| ≤
      Real.sqrt (2 / Γ.averageDegree) *
        Real.sqrt (∑ e : {p : V × V // p.1 < p.2 ∧ Γ.Adj p.1 p.2}, (x e - y e) ^ 2) := by
  have htri : |‖edgeLinearMap Γ x‖ - ‖edgeLinearMap Γ y‖| ≤ ‖edgeLinearMap Γ (x - y)‖ := by
    rw [map_sub]; exact abs_norm_sub_norm_le (edgeLinearMap Γ x) (edgeLinearMap Γ y)
  refine htri.trans ((l2_opNorm_le_frobenius (edgeLinearMap Γ (x - y))).trans_eq ?_)
  change Real.sqrt (∑ i : V, ∑ j : V,
      disorderCouplingMatrix Γ (symmFromEdgeVec Γ (x - y)) i j ^ 2) = _
  rw [frobenius_sq_disorderCouplingMatrix_symmFromEdgeVec,
    Real.sqrt_mul (div_nonneg zero_le_two (SimpleGraph.averageDegree_nonneg Γ))]
  rfl

private lemma measurable_l2_opNorm_disorderCouplingMatrix
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [LinearOrder V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {G : Ω → Matrix V V ℝ}
    (hG_symm : ∀ ω, (G ω).IsSymm) (hG_meas : ∀ i j, Measurable (fun ω ↦ G ω i j)) :
    Measurable (fun ω ↦ ‖disorderCouplingMatrix Γ (G ω)‖) := by
  let ι := {p : V × V // p.1 < p.2 ∧ Γ.Adj p.1 p.2}
  have hcont : Continuous (fun x : ι → ℝ ↦ ‖edgeLinearMap Γ x‖) :=
    Metric.continuous_iff.mpr fun x ε hε ↦ by
      let M : ℝ := Real.sqrt (2 / Γ.averageDegree) * Real.sqrt (Fintype.card ι : ℝ) + 1
      have hM : 0 < M := by positivity
      refine ⟨ε / M, div_pos hε hM, fun y hy ↦ ?_⟩
      have hsum : ∑ e : ι, (y e - x e) ^ 2 ≤ (Fintype.card ι : ℝ) * dist y x ^ 2 := by
        refine (Finset.sum_le_sum (g := fun _ ↦ dist y x ^ 2) fun e _ ↦ ?_).trans_eq
          (by simp [nsmul_eq_mul])
        have hde : |y e - x e| ≤ dist y x := by simpa [Real.dist_eq] using dist_le_pi_dist y x e
        nlinarith [sq_abs (y e - x e), abs_nonneg (y e - x e), dist_nonneg (x := y) (y := x)]
      have hsq : Real.sqrt (∑ e : ι, (y e - x e) ^ 2) ≤ Real.sqrt (Fintype.card ι : ℝ) * dist y x :=
        (Real.sqrt_le_sqrt hsum).trans_eq <| by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq dist_nonneg]
      have hlip := (edgeLinearMap_norm_lip Γ y x).trans
        (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _))
      have hMlt : M * dist y x < ε := by
        simpa [mul_div_cancel₀ ε hM.ne'] using mul_lt_mul_of_pos_left hy hM
      rw [Real.dist_eq]
      nlinarith [dist_nonneg (x := y) (y := x)]
  rw [show (fun ω ↦ ‖disorderCouplingMatrix Γ (G ω)‖) =
      fun ω ↦ ‖edgeLinearMap Γ (fun e : ι ↦ G ω e.1.1 e.1.2)‖ from funext fun ω ↦
        (congrArg norm (disorderCouplingMatrix_symmFromEdgeVec_eval Γ (hG_symm ω))).symm]
  exact hcont.measurable.comp (measurable_pi_iff.mpr fun e ↦ hG_meas e.1.1 e.1.2)

private lemma averageDegree_le_card {V : Type*} [Fintype V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (hV : 0 < Fintype.card V) :
    Γ.averageDegree ≤ (Fintype.card V : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp hV
  have hsum := SimpleGraph.averageDegree_mul_card_eq_sum_degrees Γ
  have hsum_le : ∑ v : V, (Γ.degree v : ℝ) ≤ (Fintype.card V : ℝ) * (Fintype.card V : ℝ) :=
    (Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr (Γ.degree_lt_card_verts v).le).trans_eq <| by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV
  nlinarith

end EdgeMatrixHelpers

/-! ### 2. Lemma 3.2: Expected Operator Norm Bound -/

/-- **Lemma 3.2 (`lem:mean-oper-norm`, `main.tex` lines 1475–1483)**: for a finite simple graph `Γ`
on `|V| ≥ 2` vertices with `d = Γ.averageDegree > 0` and a symmetric zero-diagonal
$\kappa^2$-sub-Gaussian disorder matrix `G`, $\|J\|$ is integrable and
$$\mathbb{E}\|J\| \le 9216\,\kappa \left(\sqrt{\frac{\log |V|}{d}} +
\sqrt{\frac{d_{\max}}{d}}\right).$$ -/
theorem integral_l2_opNorm_disorderCouplingMatrix_le
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [LinearOrder V]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    {G : Ω → Matrix V V ℝ} {κ : ℝ≥0}
    (hV : 2 ≤ Fintype.card V) (hd : 0 < Γ.averageDegree)
    (hG : IsSubgaussianSymmMatrix P G κ) :
    Integrable (fun ω ↦ ‖disorderCouplingMatrix Γ (G ω)‖) P ∧
      ∫ ω, ‖disorderCouplingMatrix Γ (G ω)‖ ∂P ≤
        9216 * (κ : ℝ) *
          (Real.sqrt (Real.log (Fintype.card V : ℝ) / Γ.averageDegree) +
            Real.sqrt
              (Finset.univ.sup'
                  (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))
                  (fun i : V ↦ (Γ.degree i : ℝ)) /
                Γ.averageDegree)) := by
  let b : Matrix V V ℝ := (1 / Real.sqrt Γ.averageDegree) • Γ.adjMatrix ℝ
  have hJ_eq (ω : Ω) : disorderCouplingMatrix Γ (G ω) = Matrix.hadamard b (G ω) := by
    ext i j
    simp only [disorderCouplingMatrix_apply, Matrix.hadamard_apply, b, Matrix.smul_apply,
      SimpleGraph.adjMatrix_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs <;> ring
  obtain ⟨hG_symm, hG_diag, hG_meas, hG_indep, hG_subG⟩ := isSubgaussianSymmMatrix_iff.mp hG
  obtain ⟨hint, hle⟩ := ProbabilityTheory.integral_l2_opNorm_hadamard_subgaussian_zeroDiag_le
    (by simp [b] : b.IsSymm) hV hG_symm hG_diag hG_meas hG_indep hG_subG
  simp_rw [← hJ_eq] at hint hle
  refine ⟨hint, hle.trans_eq ?_⟩
  have hne : (Finset.univ : Finset V).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
  have hne2 : (Finset.univ : Finset (V × V)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ((Fintype.card_pos_iff.mp (by omega)).map fun v ↦ (v, v))
  have hrow_sup :
      Finset.univ.sup' hne (fun i : V ↦ Real.sqrt (∑ j : V, b i j ^ 2)) =
        Real.sqrt (Finset.univ.sup' hne (fun i : V ↦ (Γ.degree i : ℝ)) / Γ.averageDegree) := by
    have hrow (i : V) :
        Real.sqrt (∑ j : V, b i j ^ 2) = Real.sqrt ((Γ.degree i : ℝ) / Γ.averageDegree) := by
      congr 1
      have hsq_b (j : V) : b i j ^ 2 = if Γ.Adj i j then 1 / Γ.averageDegree else 0 := by
        simp only [b, Matrix.smul_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
        split_ifs <;> simp [Real.sq_sqrt hd.le]
      simp_rw [hsq_b, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
      rw [show (Finset.univ.filter fun j : V ↦ Γ.Adj i j).card = Γ.degree i by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext j; simp [SimpleGraph.mem_neighborFinset], mul_one_div]
    simp_rw [hrow]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ Real.sqrt_le_sqrt <| div_le_div_of_nonneg_right
      (Finset.le_sup' (f := fun k : V ↦ (Γ.degree k : ℝ)) (Finset.mem_univ i)) hd.le) ?_
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i : V ↦ (Γ.degree i : ℝ))
    rw [hi₀]; exact Finset.le_sup' (f := fun k : V ↦ Real.sqrt ((Γ.degree k : ℝ) / Γ.averageDegree))
      (Finset.mem_univ i₀)
  have hmax_sup :
      Finset.univ.sup' hne2 (fun p : V × V ↦ |b p.1 p.2|) *
          Real.sqrt (Real.log (Fintype.card V : ℝ)) =
        Real.sqrt (Real.log (Fintype.card V : ℝ) / Γ.averageDegree) := by
    have hpos_deg : 0 < Γ.edgeFinset.card := by
      by_contra h0
      have hd0 : Γ.averageDegree = 0 := by
        rw [SimpleGraph.averageDegree_def, show Γ.edgeFinset.card = 0 by omega]; simp
      linarith
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos_deg
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : Γ.Adj u v := he
      have hsup_eq : Finset.univ.sup' hne2 (fun p : V × V ↦ |b p.1 p.2|) =
          1 / Real.sqrt Γ.averageDegree := by
        refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ ?_) ?_
        · simp only [b, Matrix.smul_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
          split_ifs
          · rw [mul_one, abs_of_nonneg (by positivity)]
          · simp
        · rw [← show |b u v| = 1 / Real.sqrt Γ.averageDegree by simp [b, huv]]
          exact Finset.le_sup' (f := fun p : V × V ↦ |b p.1 p.2|) (Finset.mem_univ (u, v))
      rw [hsup_eq, one_div_mul_eq_div, ← Real.sqrt_div (Real.log_nonneg (by
        exact_mod_cast (by omega : 1 ≤ Fintype.card V)))]
  rw [hrow_sup, hmax_sup, add_comm]

/-- **Lemma 3.2 (`lem:mean-oper-norm`, bounded-degree-ratio corollary)**: when
$\max_{i \in V} \deg(i) \le C_{\mathrm{deg}}\, d$,
$$\mathbb{E}\|J\| \le 9216\,\kappa \left(\sqrt{\frac{\log |V|}{d}} +
\sqrt{C_{\mathrm{deg}}}\right).$$ -/
theorem integral_l2_opNorm_disorderCouplingMatrix_le_of_degree_le
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [LinearOrder V]
    {P : Measure Ω} [IsProbabilityMeasure P] (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    {G : Ω → Matrix V V ℝ} {κ : ℝ≥0} {C_deg : ℝ}
    (hV : 2 ≤ Fintype.card V) (hd : 0 < Γ.averageDegree)
    (hdeg : ∀ i : V, (Γ.degree i : ℝ) ≤ C_deg * Γ.averageDegree)
    (hG : IsSubgaussianSymmMatrix P G κ) :
    ∫ ω, ‖disorderCouplingMatrix Γ (G ω)‖ ∂P ≤
      9216 * (κ : ℝ) *
        (Real.sqrt (Real.log (Fintype.card V : ℝ) / Γ.averageDegree) + Real.sqrt C_deg) := by
  refine (integral_l2_opNorm_disorderCouplingMatrix_le Γ hV hd hG).2.trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.sqrt_le_sqrt ?_)) (by positivity)
  rw [div_le_iff₀ hd]
  exact Finset.sup'_le _ _ fun i _ ↦ hdeg i

/-! ### 3. Lemma 3.3: Concentration of `‖J‖` Around Its Mean -/

private lemma card_pos_and_averageDegree_pos_of_two_le_edges
    {V : Type*} [Fintype V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (hE : 2 ≤ Γ.edgeFinset.card) :
    2 ≤ Fintype.card V ∧ 0 < Γ.averageDegree ∧
      4 ≤ (Fintype.card V : ℝ) * Γ.averageDegree := by
  have hle_choose := Γ.card_edgeFinset_le_card_choose_two
  have hV2 : 2 ≤ Fintype.card V := by
    by_contra hlt
    have hch : (Fintype.card V).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hprod : (Fintype.card V : ℝ) * Γ.averageDegree = 2 * (Γ.edgeFinset.card : ℝ) := by
    rw [mul_comm]; exact SimpleGraph.averageDegree_mul_card_eq_two_mul_card_edgeFinset Γ
  have hE_real : (2 : ℝ) ≤ (Γ.edgeFinset.card : ℝ) := by exact_mod_cast hE
  have hd_pos : 0 < Γ.averageDegree := by
    rw [SimpleGraph.averageDegree_def]
    exact div_pos (by linarith) (by exact_mod_cast (by omega : 0 < Fintype.card V))
  exact ⟨hV2, hd_pos, by linarith⟩

/-- **Lemma 3.3 (`lem:Jnorm-conc`, `main.tex` L1487–1514, sharp $\kappa^2$ form)**:
for any finite simple graph `Γ` with $|E| \ge 2$ and symmetric zero-diagonal $\kappa^2$-sub-Gaussian
disorder `G` ($\kappa > 0$), for every $t \ge 0$,
$$P\bigl(\bigl|\|J\| - \mathbb{E}\|J\|\bigr| \ge t\bigr) \le
2 \exp\left(-\frac{d t^2}{20000\,\kappa^2 \log(|V| d)}\right).$$ -/
theorem prob_abs_l2_opNorm_disorderCouplingMatrix_sub_mean_ge_le
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [LinearOrder V]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    {G : Ω → Matrix V V ℝ} {κ : ℝ≥0}
    (hE : 2 ≤ Γ.edgeFinset.card) (hκ : 0 < (κ : ℝ))
    (hG : IsSubgaussianSymmMatrix P G κ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |‖disorderCouplingMatrix Γ (G ω)‖ -
        ∫ ω', ‖disorderCouplingMatrix Γ (G ω')‖ ∂P|} ≤
      2 * Real.exp
        (-(Γ.averageDegree * t ^ 2) /
          (20000 * (κ : ℝ) ^ 2 * Real.log ((Fintype.card V : ℝ) * Γ.averageDegree))) := by
  let ι := {p : V × V // p.1 < p.2 ∧ Γ.Adj p.1 p.2}
  obtain ⟨hV2, hd_pos, hNd_ge4⟩ := card_pos_and_averageDegree_pos_of_two_le_edges Γ hE
  obtain ⟨hG_symm, _, hG_meas, hG_indep, hG_subG⟩ := isSubgaussianSymmMatrix_iff.mp hG
  let forget : ι → {p : V × V // p.1 < p.2} := fun e ↦ ⟨e.1, e.2.1⟩
  have hforget_inj : Function.Injective forget := fun _ _ h ↦
    Subtype.ext (congrArg (fun q : {p : V × V // p.1 < p.2} ↦ q.1) h)
  have hcard_ι : Fintype.card ι = Γ.edgeFinset.card := card_edgeIdx_eq_card_edgeFinset Γ
  have hι_ge2 : 2 ≤ Fintype.card ι := by omega
  let L : ℝ := Real.sqrt (2 / Γ.averageDegree)
  have hconc := ProbabilityTheory.subgaussian_convex_lipschitz_mean_two_sided
    hι_ge2 (fun e ↦ hG_meas e.1.1 e.1.2) (hG_indep.precomp hforget_inj) hκ
    (fun e ↦ hG_subG (forget e))
    ((convexOn_univ_norm (E := Matrix V V ℝ)).comp_linearMap (edgeLinearMap Γ))
    (Real.sqrt_pos.mpr (by positivity)) (edgeLinearMap_norm_lip Γ) ht
  have hfX (ω : Ω) :
      ‖edgeLinearMap Γ (fun e : ι ↦ G ω e.1.1 e.1.2)‖ = ‖disorderCouplingMatrix Γ (G ω)‖ :=
    congrArg norm (disorderCouplingMatrix_symmFromEdgeVec_eval Γ (hG_symm ω))
  dsimp only [Function.comp_apply] at hconc
  simp_rw [hfX] at hconc
  refine hconc.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hcard_prod : (Fintype.card ι : ℝ) = (Fintype.card V : ℝ) * Γ.averageDegree / 2 := by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rw [hcard_ι, mul_comm, SimpleGraph.averageDegree_mul_card_eq_two_mul_card_edgeFinset Γ]; ring
  have hlog_le : Real.log (Fintype.card ι : ℝ) ≤
      Real.log ((Fintype.card V : ℝ) * Γ.averageDegree) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < Fintype.card ι)) (by linarith)
  have hlog_pos_ι : 0 < Real.log (Fintype.card ι : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card ι))
  have hden_le : 10000 * L ^ 2 * (κ : ℝ) ^ 2 * Real.log (Fintype.card ι : ℝ) ≤
      20000 * (κ : ℝ) ^ 2 * Real.log ((Fintype.card V : ℝ) * Γ.averageDegree) /
        Γ.averageDegree := by
    rw [show L ^ 2 = 2 / Γ.averageDegree from Real.sq_sqrt (by positivity),
      show 10000 * (2 / Γ.averageDegree) * (κ : ℝ) ^ 2 * Real.log (Fintype.card ι : ℝ) =
        20000 * (κ : ℝ) ^ 2 * Real.log (Fintype.card ι : ℝ) / Γ.averageDegree by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by positivity)) hd_pos.le
  rw [show -(Γ.averageDegree * t ^ 2) /
      (20000 * (κ : ℝ) ^ 2 * Real.log ((Fintype.card V : ℝ) * Γ.averageDegree)) =
      -(t ^ 2 / (20000 * (κ : ℝ) ^ 2 * Real.log ((Fintype.card V : ℝ) * Γ.averageDegree) /
        Γ.averageDegree)) by field_simp [hd_pos.ne'], neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg t)
    (show 0 < 10000 * L ^ 2 * (κ : ℝ) ^ 2 * Real.log (Fintype.card ι : ℝ) by positivity) hden_le)

/-- **Lemma 3.3 (`lem:Jnorm-conc`, printed $\kappa^4$ form for $1 \le \kappa$)**:
$$P\bigl(\bigl|\|J\| - \mathbb{E}\|J\|\bigr| \ge t\bigr) \le
2 \exp\left(-\frac{d t^2}{20000\,\kappa^4 \log(|V| d)}\right).$$ -/
theorem prob_abs_l2_opNorm_disorderCouplingMatrix_sub_mean_ge_le_kappa_pow_four
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [LinearOrder V]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    {G : Ω → Matrix V V ℝ} {κ : ℝ≥0}
    (hE : 2 ≤ Γ.edgeFinset.card) (hκ : 1 ≤ (κ : ℝ))
    (hG : IsSubgaussianSymmMatrix P G κ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |‖disorderCouplingMatrix Γ (G ω)‖ -
        ∫ ω', ‖disorderCouplingMatrix Γ (G ω')‖ ∂P|} ≤
      2 * Real.exp
        (-(Γ.averageDegree * t ^ 2) /
          (20000 * (κ : ℝ) ^ 4 * Real.log ((Fintype.card V : ℝ) * Γ.averageDegree))) := by
  have hκ_pos : 0 < (κ : ℝ) := lt_of_lt_of_le zero_lt_one hκ
  refine (prob_abs_l2_opNorm_disorderCouplingMatrix_sub_mean_ge_le Γ hE hκ_pos hG ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  obtain ⟨_, hd_pos, hNd_ge4⟩ := card_pos_and_averageDegree_pos_of_two_le_edges Γ hE
  have hlog_pos : 0 < Real.log ((Fintype.card V : ℝ) * Γ.averageDegree) :=
    Real.log_pos (by linarith)
  have hκ2_le_κ4 : (κ : ℝ) ^ 2 ≤ (κ : ℝ) ^ 4 := by
    have : 1 ≤ (κ : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (κ : ℝ)]
  rw [neg_div, neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left (mul_nonneg hd_pos.le (sq_nonneg t)) (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ2_le_κ4 (by norm_num)) hlog_pos.le))

/-! ### 4. Theorem 1.4: High-Probability Operator-Norm Boundedness -/

/-- **Single-$N$ quantitative form of Theorem 1.4 (`thm:J-norm`)**: if $|V| \ge 2$, $|E| \ge 2$,
$d > 0$, $\log |V| / d \le M_{\log}$, $\max_i \deg(i) \le C_{\mathrm{deg}}\, d$, and $G$ is
$\kappa^2$-sub-Gaussian ($\kappa > 0$), then for
$C_{\mathrm{op}} = 9216\,\kappa(\sqrt{M_{\log}} + \sqrt{C_{\mathrm{deg}}}) + 200\,\kappa$,
$$P(\|J\| \ge C_{\mathrm{op}}) \le 2 \exp(-d / \log |V|).$$ -/
theorem prob_l2_opNorm_disorderCouplingMatrix_ge_le_single
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [LinearOrder V]
    {P : Measure Ω} [IsProbabilityMeasure P] (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    {G : Ω → Matrix V V ℝ} {κ : ℝ≥0} {M_log C_deg : ℝ}
    (hV : 2 ≤ Fintype.card V) (hE : 2 ≤ Γ.edgeFinset.card) (hd : 0 < Γ.averageDegree)
    (hM_log : Real.log (Fintype.card V : ℝ) / Γ.averageDegree ≤ M_log)
    (hdeg : ∀ i : V, (Γ.degree i : ℝ) ≤ C_deg * Γ.averageDegree)
    (hκ : 0 < (κ : ℝ)) (hG : IsSubgaussianSymmMatrix P G κ) :
    let C_op : ℝ := 9216 * (κ : ℝ) * (Real.sqrt M_log + Real.sqrt C_deg) + 200 * (κ : ℝ)
    P.real {ω | C_op ≤ ‖disorderCouplingMatrix Γ (G ω)‖} ≤
      2 * Real.exp (-(Γ.averageDegree / Real.log (Fintype.card V : ℝ))) := by
  intro C_op
  have hmean_le : ∫ ω, ‖disorderCouplingMatrix Γ (G ω)‖ ∂P ≤
      9216 * (κ : ℝ) * (Real.sqrt M_log + Real.sqrt C_deg) :=
    (integral_l2_opNorm_disorderCouplingMatrix_le_of_degree_le Γ hV hd hdeg hG).trans
      (mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt hM_log) le_rfl) (by positivity))
  have hsub : {ω | C_op ≤ ‖disorderCouplingMatrix Γ (G ω)‖} ⊆
      {ω | 200 * (κ : ℝ) ≤ |‖disorderCouplingMatrix Γ (G ω)‖ -
        ∫ ω', ‖disorderCouplingMatrix Γ (G ω')‖ ∂P|} := fun ω hω ↦ by
    have hω' : 9216 * (κ : ℝ) * (Real.sqrt M_log + Real.sqrt C_deg) + 200 * (κ : ℝ) ≤
        ‖disorderCouplingMatrix Γ (G ω)‖ := hω
    exact (by linarith : 200 * (κ : ℝ) ≤ ‖disorderCouplingMatrix Γ (G ω)‖ -
      ∫ ω', ‖disorderCouplingMatrix Γ (G ω')‖ ∂P).trans (le_abs_self _)
  refine (measureReal_mono hsub).trans
    ((prob_abs_l2_opNorm_disorderCouplingMatrix_sub_mean_ge_le Γ hE hκ hG
      (t := 200 * (κ : ℝ)) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)))
  have hd_le_card : Γ.averageDegree ≤ (Fintype.card V : ℝ) := averageDegree_le_card Γ (by omega)
  have hNd_pos : 0 < (Fintype.card V : ℝ) * Γ.averageDegree :=
    mul_pos (by exact_mod_cast (by omega : 0 < Fintype.card V)) hd
  have hlog_Nd_le :
      Real.log ((Fintype.card V : ℝ) * Γ.averageDegree) ≤ 2 * Real.log (Fintype.card V : ℝ) := by
    rw [← show Real.log ((Fintype.card V : ℝ) ^ 2) = 2 * Real.log (Fintype.card V : ℝ) by
      rw [Real.log_pow]; norm_num]
    exact Real.log_le_log hNd_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)])
  have hlogN_pos : 0 < Real.log (Fintype.card V : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card V))
  have hlogNd_pos : 0 < Real.log ((Fintype.card V : ℝ) * Γ.averageDegree) :=
    Real.log_pos (by linarith [(card_pos_and_averageDegree_pos_of_two_le_edges Γ hE).2.2])
  rw [neg_div]; refine neg_le_neg ?_
  rw [show Γ.averageDegree * (200 * (κ : ℝ)) ^ 2 /
      (20000 * (κ : ℝ) ^ 2 * Real.log ((Fintype.card V : ℝ) * Γ.averageDegree)) =
      Γ.averageDegree * 2 / Real.log ((Fintype.card V : ℝ) * Γ.averageDegree) by
    field_simp [hκ.ne', hlogNd_pos.ne']; ring, div_le_div_iff₀ hlogN_pos hlogNd_pos]
  nlinarith [hlog_Nd_le, hd]

/-- From `SatisfiesSpinGlassGraphAssumptions l Γ C_deg` alone, $|V_n| \to \infty$, $d_n \to \infty$,
and eventually $|V_n| \ge 2$ and $|E_n| \ge 2$. -/
theorem tendsto_card_and_averageDegree_of_graphAssumptions
    {ι : Type*} {l : Filter ι} {V : ι → Type*} [∀ n, Fintype (V n)]
    (Γ : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (Γ n).Adj] {C_deg : ℝ}
    (hgraph : SatisfiesSpinGlassGraphAssumptions l Γ C_deg) :
    (∀ᶠ n in l, 2 ≤ Fintype.card (V n)) ∧
      Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) l atTop ∧
      Tendsto (fun n ↦ (Γ n).averageDegree) l atTop ∧
      (∀ᶠ n in l, 2 ≤ (Γ n).edgeFinset.card) := by
  obtain ⟨_, hratio, _⟩ := satisfiesSpinGlassGraphAssumptions_iff.mp hgraph
  have hratio_pos : ∀ᶠ n in l, 1 ≤ (Γ n).averageDegree / Real.log (Fintype.card (V n) : ℝ) :=
    hratio.eventually (eventually_ge_atTop 1)
  have hev_V : ∀ᶠ n in l, 2 ≤ Fintype.card (V n) := hratio_pos.mono fun n hn ↦ by
    by_contra hlt
    have hle1 : Fintype.card (V n) ≤ 1 := by omega
    have hlog0 : Real.log (Fintype.card (V n) : ℝ) = 0 := by
      interval_cases Fintype.card (V n) <;> simp
    rw [hlog0, div_zero] at hn; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hV_tend : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) l atTop := by
    have hbound : ∀ᶠ n in l,
        (Γ n).averageDegree / Real.log (Fintype.card (V n) : ℝ) ≤
          (Fintype.card (V n) : ℝ) / Real.log 2 := hev_V.mono fun n hV ↦
      div_le_div₀ (Nat.cast_nonneg _) (averageDegree_le_card (Γ n) (by omega)) hlog2_pos
        (Real.log_le_log two_pos (by exact_mod_cast hV))
    simpa [div_mul_cancel₀ _ hlog2_pos.ne'] using
      (tendsto_atTop_mono' l hbound hratio).atTop_mul_const hlog2_pos
  have hd_tend : Tendsto (fun n ↦ (Γ n).averageDegree) l atTop := by
    have hge_log2 : ∀ᶠ n in l,
        Real.log 2 * ((Γ n).averageDegree / Real.log (Fintype.card (V n) : ℝ)) ≤
          (Γ n).averageDegree := (hev_V.and hratio_pos).mono fun n ⟨hV, hrat⟩ ↦ by
      have hlog_ge : Real.log 2 ≤ Real.log (Fintype.card (V n) : ℝ) :=
        Real.log_le_log two_pos (by exact_mod_cast hV)
      have hlog_pos : 0 < Real.log (Fintype.card (V n) : ℝ) := lt_of_lt_of_le hlog2_pos hlog_ge
      exact (mul_le_mul_of_nonneg_right hlog_ge (by linarith)).trans_eq
        (mul_div_cancel₀ _ hlog_pos.ne')
    exact tendsto_atTop_mono' l hge_log2 (hratio.const_mul_atTop hlog2_pos)
  have hev_E : ∀ᶠ n in l, 2 ≤ (Γ n).edgeFinset.card :=
    (hev_V.and (hd_tend.eventually (eventually_ge_atTop 4))).mono fun n ⟨hV, hd⟩ ↦ by
      have : Nonempty (V n) := Fintype.card_pos_iff.mp (by omega)
      have hV1 : (1 : ℝ) ≤ (Fintype.card (V n) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ Fintype.card (V n))
      have hprod := SimpleGraph.averageDegree_mul_card_eq_two_mul_card_edgeFinset (Γ n)
      exact_mod_cast (by nlinarith : (2 : ℝ) ≤ ((Γ n).edgeFinset.card : ℝ))
  exact ⟨hev_V, hV_tend, hd_tend, hev_E⟩

/-- **Theorem 1.4 (`thm:J-norm`, `main.tex` lines 360–368 and 1516–1522)**: under Assumption
`ass:graph` and symmetric zero-diagonal $\kappa^2$-sub-Gaussian disorder ($\kappa > 0$), there
exist $C, K > 0$ such that for all $n \in \mathbb{N}$,
$$\mathbb{P}(\|J_n\| \ge C) \le K \exp\left(-\frac{d_n}{\log |V_n|}\right).$$ -/
theorem thm_J_norm
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, LinearOrder (V n)]
    (Γ : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (Γ n).Adj] {C_deg : ℝ}
    (hgraph : SatisfiesSpinGlassGraphAssumptions atTop Γ C_deg)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G : ∀ n, Ω n → Matrix (V n) (V n) ℝ} {κ : ℝ≥0}
    (hκ : 0 < (κ : ℝ)) (hG : ∀ n, IsSubgaussianSymmMatrix (P n) (G n) κ) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      (P n).real {ω | C ≤ ‖disorderCouplingMatrix (Γ n) (G n ω)‖} ≤
        K * Real.exp (-((Γ n).averageDegree / Real.log (Fintype.card (V n) : ℝ))) := by
  obtain ⟨_, hratio, hdeg_ev⟩ := satisfiesSpinGlassGraphAssumptions_iff.mp hgraph
  obtain ⟨hev_V, _, _, hev_E⟩ := tendsto_card_and_averageDegree_of_graphAssumptions Γ hgraph
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hev_V.and (hev_E.and (hdeg_ev.and (hratio.eventually (eventually_ge_atTop 1)))))
  let C : ℝ := 9216 * (κ : ℝ) * (Real.sqrt 1 + Real.sqrt C_deg) + 200 * (κ : ℝ)
  let K : ℝ := max 2 ((Finset.range (N₀ + 1)).sup' Finset.nonempty_range_add_one
    fun n ↦ Real.exp ((Γ n).averageDegree / Real.log (Fintype.card (V n) : ℝ)))
  refine ⟨C, by dsimp only [C]; positivity, K, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    fun n ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · obtain ⟨hVn, hEn, hdegn, hratn⟩ := hN₀ n hn
    obtain ⟨_, hd_pos, _⟩ := card_pos_and_averageDegree_pos_of_two_le_edges (Γ n) hEn
    have hlogN_pos : 0 < Real.log (Fintype.card (V n) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card (V n)))
    exact (prob_l2_opNorm_disorderCouplingMatrix_ge_le_single (Γ n) hVn hEn hd_pos
      ((div_le_one hd_pos).mpr ((one_le_div hlogN_pos).mp hratn)) hdegn hκ (hG n)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hK_ge : Real.exp ((Γ n).averageDegree / Real.log (Fintype.card (V n) : ℝ)) ≤ K :=
      (Finset.le_sup' (f := fun m ↦ Real.exp ((Γ m).averageDegree /
        Real.log (Fintype.card (V m) : ℝ))) (Finset.mem_range.mpr (by omega))).trans
        (le_max_right _ _)
    refine (measureReal_le_one.trans_eq ?_).trans
      (mul_le_mul_of_nonneg_right hK_ge (Real.exp_pos _).le)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- **High-probability boundedness of $\|J_n\|$**: under the hypotheses of Theorem 1.4
(`thm_J_norm`), there exists $C > 0$ such that $\mathbb{P}(\|J_n\| \le C) \to 1$ as
$n \to \infty$. -/
theorem tendsto_prob_l2_opNorm_le_one
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, LinearOrder (V n)]
    (Γ : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (Γ n).Adj] {C_deg : ℝ}
    (hgraph : SatisfiesSpinGlassGraphAssumptions atTop Γ C_deg)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G : ∀ n, Ω n → Matrix (V n) (V n) ℝ} {κ : ℝ≥0}
    (hκ : 0 < (κ : ℝ)) (hG : ∀ n, IsSubgaussianSymmMatrix (P n) (G n) κ) :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun n ↦ (P n).real {ω | ‖disorderCouplingMatrix (Γ n) (G n ω)‖ ≤ C})
        atTop (𝓝 1) := by
  obtain ⟨C, hC_pos, K, _, htail⟩ := thm_J_norm Γ hgraph hκ hG
  refine ⟨C, hC_pos, ?_⟩
  obtain ⟨_, hratio, _⟩ := satisfiesSpinGlassGraphAssumptions_iff.mp hgraph
  have hexp_zero : Tendsto
      (fun n ↦ K * Real.exp (-((Γ n).averageDegree / Real.log (Fintype.card (V n) : ℝ))))
      atTop (𝓝 0) := by
    simpa [mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hratio)).const_mul K
  have htail_zero : Tendsto
      (fun n ↦ (P n).real {ω | C < ‖disorderCouplingMatrix (Γ n) (G n ω)‖}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_zero
      (fun _ ↦ measureReal_nonneg) fun n ↦
        (measureReal_mono (s₁ := {ω | C < ‖disorderCouplingMatrix (Γ n) (G n ω)‖})
          (s₂ := {ω | C ≤ ‖disorderCouplingMatrix (Γ n) (G n ω)‖})
          fun _ (hω : C < _) ↦ hω.le).trans (htail n)
  have hcompl_eq :
      (fun n ↦ (P n).real {ω | ‖disorderCouplingMatrix (Γ n) (G n ω)‖ ≤ C}) =
        fun n ↦ 1 - (P n).real {ω | C < ‖disorderCouplingMatrix (Γ n) (G n ω)‖} := funext fun n ↦ by
    obtain ⟨hG_symm, _, hG_meas, _, _⟩ := isSubgaussianSymmMatrix_iff.mp (hG n)
    have hm_set : NullMeasurableSet {ω | C < ‖disorderCouplingMatrix (Γ n) (G n ω)‖} (P n) :=
      (measurableSet_lt measurable_const
        (measurable_l2_opNorm_disorderCouplingMatrix (Γ n) hG_symm hG_meas)).nullMeasurableSet
    rw [← show ({ω | C < ‖disorderCouplingMatrix (Γ n) (G n ω)‖})ᶜ =
      {ω | ‖disorderCouplingMatrix (Γ n) (G n ω)‖ ≤ C} by ext ω; simp [not_lt]]
    exact probReal_compl_eq_one_sub₀ (μ := P n) hm_set
  rw [hcompl_eq]
  simpa using tendsto_const_nhds.sub htail_zero

end Papers.arxiv_2406_10760
