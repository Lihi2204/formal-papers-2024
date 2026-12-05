module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linxin Yang, Bingheng Li, Tian Ding,
   Jianghua Wu, Akang Wang, Yuyi Wang, Jiliang Tang, Ruoyu Sun, Xiaodong Luo, "An Efficient
   Unsupervised Framework for Convex Quadratic Programs via Deep Unrolling", arXiv:2412.01051,
   https://arxiv.org/abs/2412.01051. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01051.Defs
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# KKT Optimality, Dual Residual Derivation, Unsupervised Loss, and Primal-Dual Gap Bounds

Karush–Kuhn–Tucker (KKT) necessity and sufficiency, constrained saddle-point optimality, the
four-case reduced-cost violation derivation, zero-residual characterizations for the KKT-informed
unsupervised loss, and primal-dual gap perturbation bounds for `arXiv:2412.01051v1`
(`iclr2025_conference.tex`), proved under standard Lean axioms.

## Main declarations

- KKT necessity, sufficiency, and saddle-point optimality:
  `QPInstance.IsKKTPoint.comp_slack_terms`, `QPInstance.isPrimalOptimal_of_isKKTPoint`,
  `QPInstance.exists_isKKTPoint_of_isPrimalOptimal`,
  `QPInstance.isPrimalOptimal_iff_exists_isKKTPoint`,
  `QPInstance.isSaddlePoint_saddleLagrangian_iff`.
- Dual residual (`RCV`) derivation and stationarity equivalence:
  `QPInstance.reducedCostViol_of_unbounded`, `QPInstance.reducedCostViol_of_upperOnly`,
  `QPInstance.reducedCostViol_of_lowerOnly`, `QPInstance.reducedCostViol_of_twoSided`,
  `QPInstance.exists_boundMultipliers_iff_reducedCostViol_eq_zero`.
- Residuals, `RCC` identity, complementarity slackness, and unsupervised KKT loss:
  `QPInstance.boundsViol_eq_zero_iff`, `QPInstance.constraintsViol_eq_zero_iff`,
  `QPInstance.primalRes_eq_zero_iff`, `QPInstance.dualVarViol_eq_zero_iff`,
  `QPInstance.dualRes_eq_zero_iff`, `QPInstance.reducedCostContrib_eq_dotProduct`,
  `QPInstance.primalObj_sub_surrogateDualObj_sub_rcc_eq`,
  `QPInstance.primalDualGap_eq_zero_iff_comp_slack`, `QPInstance.IsKKTPoint.to_canonical`,
  `QPInstance.exists_isKKTPoint_iff_canonical`, `QPInstance.primalDualGap_eq_zero_of_isKKTPoint`,
  `QPInstance.exists_isKKTPoint_iff_residuals_eq_zero`,
  `QPInstance.unsupervisedKKTLoss_eq_zero_of_isKKTPoint`,
  `QPInstance.unsupervisedKKTLoss_nonneg`, `QPInstance.unsupervisedKKTLoss_eq_zero_iff`,
  `QPInstance.isPrimalOptimal_of_unsupervisedKKTLoss_eq_zero`,
  `exists_literalConstraintsViol_counterexample_fin2`.
- Primal-dual gap bounds and witnesses: `QPInstance.abs_primalObj_sub_le`,
  `QPInstance.abs_surrogateDualObj_sub_le`, `QPInstance.primalDualGap_le_of_isKKTPoint`,
  `QPInstance.primalDualGap_le_norm_mul_of_isKKTPoint`,
  `QPInstance.primalDualGap_le_literal_of_mulVec_eq_zero`,
  `QPInstance.relPrimalDualGap_le_of_isKKTPoint`,
  `exists_primalDualGap_literal_bound_counterexample_fin2`,
  `exists_literalEq3Gap_counterexample_fin2`, `exists_boxIneq_qp_kkt_witness_fin2`.

## Source correspondence

- Sections 2.2 & 3.3: KKT & saddle-point optimality.
- Appendix H (`\label{app:dr}`, lines 1658–1699): four-case `RCV` derivation and stationarity.
- Section 3.3 & Appendix G (`\label{app:loss}`, lines 1615–1656): residuals, `RCC`, KKT loss.
- Section 3.2 (`\label{prop:gap}`, lines 340–347) & Appendix C (lines 1402–1461): gap bounds.

## Formalization Notes

1. Proposition 3.3 (`\label{prop:gap}`, lines 340–347) and Appendix C (lines 1433, 1438) omit the
   Hessian Taylor term $Q x^*$, writing $\|c\| \|x_0 - x^*\|$ instead of
   $\|c + 2 Q x^*\| \|x_0 - x^*\|$ (`exists_primalDualGap_literal_bound_counterexample_fin2`).
2. Equation (3) (`\label{eq:duality_gap_defi}`, line 401) prints $c^\top y$ instead of $c^\top x$
   (corrected in Appendix C line 1407 and Appendix G line 1647;
   `exists_literalEq3Gap_counterexample_fin2`).
3. Appendix G (`\label{app:loss}`, line 1625) prints $Ax - b + \mathrm{ReLU}(b - Ax)\mathcal{I}_y$
   (`literalConstraintsViol`, refuted in `exists_literalConstraintsViol_counterexample_fin2`).
-/

public section

namespace Papers.arxiv_2412_01051

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

private lemma boolInd_nonneg (b : Bool) : 0 ≤ boolInd b := by cases b <;> simp

namespace QPInstance

/-! ### 1. KKT Necessity, Sufficiency, and Constrained Saddle-Point Optimality -/

section KKTOptimality
variable {n m : ℕ} {M : QPInstance n m}

private lemma isSymm_of_posSemidef (hQ : M.Q.PosSemidef) : M.Q.IsSymm := by
  ext i j; simpa [Matrix.conjTranspose] using congr_fun (congr_fun hQ.isHermitian.eq i) j

private lemma constraint_slack_nonneg {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} (hx : M.SatisfiesLinearConstraints x)
    (hy : M.IsDualVarFeasible y) (j : Fin m) : 0 ≤ y j * ((M.A *ᵥ x.ofLp) j - M.b j) := by
  have hxj := M.satisfiesLinearConstraints_iff.mp hx j
  cases hb : M.isIneq j
  · simp only [hb, Bool.false_eq_true, ite_false] at hxj; simp [hxj]
  · simp only [hb, ite_true] at hxj
    exact mul_nonneg (M.isDualVarFeasible_iff.mp hy j hb) (sub_nonneg.mpr hxj)

private lemma lower_slack_nonneg {x : EuclideanSpace ℝ (Fin n)} {lam : Fin n → ℝ}
    (hx : M.InPrimalBox x) (hlam : ∀ i, 0 ≤ lam i)
    (hlam0 : ∀ i, M.hasLower i = false → lam i = 0) (i : Fin n) :
    0 ≤ lam i * (x i - M.l i) := by
  cases hb : M.hasLower i
  · simp [hlam0 i hb]
  · exact mul_nonneg (hlam i) (sub_nonneg.mpr ((M.inPrimalBox_iff.mp hx).1 i hb))

private lemma upper_slack_nonneg {x : EuclideanSpace ℝ (Fin n)} {mu : Fin n → ℝ}
    (hx : M.InPrimalBox x) (hmu : ∀ i, 0 ≤ mu i)
    (hmu0 : ∀ i, M.hasUpper i = false → mu i = 0) (i : Fin n) :
    0 ≤ mu i * (M.u i - x i) := by
  cases hb : M.hasUpper i
  · simp [hmu0 i hb]
  · exact mul_nonneg (hmu i) (sub_nonneg.mpr ((M.inPrimalBox_iff.mp hx).2 i hb))

private lemma dotProduct_transpose_mulVec_eq (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (d : Fin n → ℝ) : (Aᵀ *ᵥ y) ⬝ᵥ d = y ⬝ᵥ (A *ᵥ d) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-- Vanishing of aggregate and coordinatewise complementarity-slackness terms at a KKT point. -/
theorem IsKKTPoint.comp_slack_terms {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    {lam mu : Fin n → ℝ} (h : M.IsKKTPoint x y lam mu) :
    y.ofLp ⬝ᵥ (M.A *ᵥ x.ofLp - M.b.ofLp) = 0 ∧ lam ⬝ᵥ (x.ofLp - M.l) = 0 ∧
      mu ⬝ᵥ (M.u - x.ofLp) = 0 ∧ (∀ j, y j * ((M.A *ᵥ x.ofLp) j - M.b j) = 0) ∧
      (∀ i, lam i * (x i - M.l i) = 0) ∧ (∀ i, mu i * (M.u i - x i) = 0) := by
  rcases (M.isKKTPoint_iff x y).mp h with ⟨hFeas, ⟨hy, hlam, hlam0, hmu, hmu0⟩, _, hComp⟩
  rcases M.isPrimalFeasible_iff.mp hFeas with ⟨hBox, hLin⟩
  have h1 : 0 ≤ y.ofLp ⬝ᵥ (M.A *ᵥ x.ofLp - M.b.ofLp) :=
    Finset.sum_nonneg fun j _ ↦ constraint_slack_nonneg hLin hy j
  have h2 : 0 ≤ lam ⬝ᵥ (x.ofLp - M.l) :=
    Finset.sum_nonneg fun i _ ↦ lower_slack_nonneg hBox hlam hlam0 i
  have h3 : 0 ≤ mu ⬝ᵥ (M.u - x.ofLp) :=
    Finset.sum_nonneg fun i _ ↦ upper_slack_nonneg hBox hmu hmu0 i
  have hd1 : y.ofLp ⬝ᵥ (M.A *ᵥ x.ofLp - M.b.ofLp) = 0 := by linarith
  have hd2 : lam ⬝ᵥ (x.ofLp - M.l) = 0 := by linarith
  have hd3 : mu ⬝ᵥ (M.u - x.ofLp) = 0 := by linarith
  exact ⟨hd1, hd2, hd3,
    fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      constraint_slack_nonneg hLin hy k).mp hd1 j (Finset.mem_univ j),
    fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      lower_slack_nonneg hBox hlam hlam0 k).mp hd2 i (Finset.mem_univ i),
    fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      upper_slack_nonneg hBox hmu hmu0 k).mp hd3 i (Finset.mem_univ i)⟩

/-- KKT sufficiency: under $Q \succeq 0$, any KKT point is globally primal optimal. -/
theorem isPrimalOptimal_of_isKKTPoint {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {lam mu : Fin n → ℝ} (hQ : M.Q.PosSemidef)
    (hKKT : M.IsKKTPoint x y lam mu) : M.IsPrimalOptimal x := by
  have hTerms := hKKT.comp_slack_terms
  rcases (M.isKKTPoint_iff x y).mp hKKT with ⟨hFeas, ⟨hy, hlam, hlam0, hmu, hmu0⟩, hStat, _⟩
  refine M.isPrimalOptimal_iff.mpr ⟨hFeas, fun x' hx' ↦ ?_⟩
  rcases M.isPrimalFeasible_iff.mp hx' with ⟨hBox', hLin'⟩
  have hSub := Optimization.qpObj_sub_eq (isSymm_of_posSemidef hQ) M.c.ofLp x.ofLp x'.ofLp
  rw [← M.primalObj_def, ← M.primalObj_def] at hSub
  have hGrad : M.c.ofLp + M.Q *ᵥ x.ofLp = M.Aᵀ *ᵥ y.ofLp + lam - mu := by
    ext i; have hi := congr_fun hStat i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢; linarith
  have hQuad : 0 ≤ (x'.ofLp - x.ofLp) ⬝ᵥ (M.Q *ᵥ (x'.ofLp - x.ofLp)) := by
    simpa using hQ.dotProduct_mulVec_nonneg (x'.ofLp - x.ofLp)
  have hLinT : 0 ≤ (M.Aᵀ *ᵥ y.ofLp) ⬝ᵥ (x'.ofLp - x.ofLp) := by
    rw [dotProduct_transpose_mulVec_eq, Matrix.mulVec_sub]
    have heq : y.ofLp ⬝ᵥ (M.A *ᵥ x'.ofLp - M.A *ᵥ x.ofLp) =
        y.ofLp ⬝ᵥ (M.A *ᵥ x'.ofLp - M.b.ofLp) - y.ofLp ⬝ᵥ (M.A *ᵥ x.ofLp - M.b.ofLp) := by
      simp only [dotProduct_sub]; ring
    linarith [show 0 ≤ y.ofLp ⬝ᵥ (M.A *ᵥ x'.ofLp - M.b.ofLp) from
      Finset.sum_nonneg fun j _ ↦ constraint_slack_nonneg hLin' hy j, hTerms.1]
  have hLamT : 0 ≤ lam ⬝ᵥ (x'.ofLp - x.ofLp) := by
    have heq : lam ⬝ᵥ (x'.ofLp - x.ofLp) = lam ⬝ᵥ (x'.ofLp - M.l) - lam ⬝ᵥ (x.ofLp - M.l) := by
      simp only [dotProduct_sub]; ring
    linarith [show 0 ≤ lam ⬝ᵥ (x'.ofLp - M.l) from
      Finset.sum_nonneg fun i _ ↦ lower_slack_nonneg hBox' hlam hlam0 i, hTerms.2.1]
  have hMuT : 0 ≤ -(mu ⬝ᵥ (x'.ofLp - x.ofLp)) := by
    have heq : -(mu ⬝ᵥ (x'.ofLp - x.ofLp)) = mu ⬝ᵥ (M.u - x'.ofLp) - mu ⬝ᵥ (M.u - x.ofLp) := by
      simp only [dotProduct_sub]; ring
    linarith [show 0 ≤ mu ⬝ᵥ (M.u - x'.ofLp) from
      Finset.sum_nonneg fun i _ ↦ upper_slack_nonneg hBox' hmu hmu0 i, hTerms.2.2.1]
  rw [hGrad, sub_dotProduct, add_dotProduct] at hSub; linarith

private def stdMat (M : QPInstance n m) :
    Matrix ((Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n)) (Fin n) ℝ
  | Sum.inl (Sum.inl j), k => -M.A j k
  | Sum.inl (Sum.inr j), k => if M.isIneq j then 0 else M.A j k
  | Sum.inr (Sum.inl i), k => if M.hasLower i then (if k = i then -1 else 0) else 0
  | Sum.inr (Sum.inr i), k => if M.hasUpper i then (if k = i then 1 else 0) else 0

private def stdRhs (M : QPInstance n m) : (Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n) → ℝ
  | Sum.inl (Sum.inl j) => -M.b j
  | Sum.inl (Sum.inr j) => if M.isIneq j then 0 else M.b j
  | Sum.inr (Sum.inl i) => if M.hasLower i then -M.l i else 0
  | Sum.inr (Sum.inr i) => if M.hasUpper i then M.u i else 0

private lemma isQPFeasible_stdMat_iff (M : QPInstance n m) (p : Fin n → ℝ) :
    Optimization.IsQPFeasible (stdMat M) (stdRhs M) p ↔
      M.IsPrimalFeasible (WithLp.toLp 2 p) := by
  rw [Optimization.isQPFeasible_iff, M.isPrimalFeasible_iff, M.inPrimalBox_iff,
    M.satisfiesLinearConstraints_iff]
  refine ⟨fun h ↦ ⟨⟨fun i hb ↦ ?_, fun i hb ↦ ?_⟩, fun j ↦ ?_⟩, ?_⟩
  · have hi := h (Sum.inr (Sum.inl i))
    simp [Matrix.mulVec, dotProduct, stdMat, stdRhs, hb] at hi; linarith
  · simpa [Matrix.mulVec, dotProduct, stdMat, stdRhs, hb] using h (Sum.inr (Sum.inr i))
  · have hj1 := h (Sum.inl (Sum.inl j)); have hj2 := h (Sum.inl (Sum.inr j))
    simp only [Matrix.mulVec, dotProduct, stdMat, stdRhs, neg_mul,
      Finset.sum_neg_distrib] at hj1 hj2 ⊢
    cases hb : M.isIneq j
    · simp only [hb, Bool.false_eq_true, ite_false] at hj2 ⊢; linarith
    · simp only [ite_true]; linarith
  · rintro ⟨⟨hL, hU⟩, hLin⟩ ((j | j) | (i | i))
    · have hj := hLin j
      simp only [Matrix.mulVec, dotProduct, stdMat, stdRhs, neg_mul,
        Finset.sum_neg_distrib] at hj ⊢
      cases hb : M.isIneq j
      · simp only [hb, Bool.false_eq_true, ite_false] at hj; linarith
      · simp only [hb, ite_true] at hj; linarith
    · have hj := hLin j; simp only [Matrix.mulVec, dotProduct, stdMat, stdRhs] at hj ⊢
      cases hb : M.isIneq j
      · simp only [hb, Bool.false_eq_true, ite_false] at hj ⊢; linarith
      · simp only [ite_true, zero_mul, Finset.sum_const_zero]; exact le_rfl
    · cases hb : M.hasLower i <;> simp [Matrix.mulVec, dotProduct, stdMat, stdRhs, hb]
      linarith [hL i hb]
    · cases hb : M.hasUpper i
      · simp [Matrix.mulVec, dotProduct, stdMat, stdRhs, hb]
      · simpa [Matrix.mulVec, dotProduct, stdMat, stdRhs, hb] using hU i hb

/-- KKT necessity: for symmetric $Q$, every primal optimal point admits KKT multipliers. -/
theorem exists_isKKTPoint_of_isPrimalOptimal {x : EuclideanSpace ℝ (Fin n)}
    (hSymm : M.Q.IsSymm) (hOpt : M.IsPrimalOptimal x) :
    ∃ (y : EuclideanSpace ℝ (Fin m)) (lam mu : Fin n → ℝ), M.IsKKTPoint x y lam mu := by
  rw [M.isPrimalOptimal_iff] at hOpt
  have hpOpt : Optimization.IsQPPrimalOpt M.Q M.c.ofLp (stdMat M) (stdRhs M) x.ofLp :=
    Optimization.isQPPrimalOpt_iff.mpr ⟨(isQPFeasible_stdMat_iff M x.ofLp).mpr hOpt.1,
      fun q hq ↦ by
        have h := hOpt.2 (WithLp.toLp 2 q) ((isQPFeasible_stdMat_iff M q).mp hq)
        rwa [M.primalObj_def, M.primalObj_def] at h⟩
  obtain ⟨ν, hKKT⟩ := Optimization.exists_isQPKKT_of_isQPPrimalOpt hSymm hpOpt
  rcases Optimization.isQPKKT_iff.mp hKKT with ⟨_, hν_nn, hν_cs, hν_stat⟩
  let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j ↦
    ν (Sum.inl (Sum.inl j)) - if M.isIneq j then 0 else ν (Sum.inl (Sum.inr j))
  let lam : Fin n → ℝ := fun i ↦ if M.hasLower i then ν (Sum.inr (Sum.inl i)) else 0
  let mu : Fin n → ℝ := fun i ↦ if M.hasUpper i then ν (Sum.inr (Sum.inr i)) else 0
  refine ⟨y, lam, mu, (M.isKKTPoint_iff x y).mpr ⟨hOpt.1, ?_, ?_, ?_⟩⟩
  · refine ⟨M.isDualVarFeasible_iff.mpr fun j hb ↦ ?_,
      fun i ↦ by dsimp [lam]; split_ifs <;> [exact hν_nn _; exact le_rfl],
      fun i hb ↦ by simp [lam, hb],
      fun i ↦ by dsimp [mu]; split_ifs <;> [exact hν_nn _; exact le_rfl],
      fun i hb ↦ by simp [mu, hb]⟩
    change 0 ≤ ν (Sum.inl (Sum.inl j)) - if M.isIneq j then 0 else ν (Sum.inl (Sum.inr j))
    simpa [hb] using hν_nn (Sum.inl (Sum.inl j))
  · ext k; have hk := congr_fun hν_stat k
    have hTrans : ((stdMat M)ᵀ *ᵥ ν) k = -(M.Aᵀ *ᵥ y.ofLp) k - lam k + mu k := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type, stdMat,
        y, lam, mu]
      have hL : (∑ i : Fin n, (if M.hasLower i = true then if k = i then (-1 : ℝ) else 0 else 0) *
          ν (Sum.inr (Sum.inl i))) =
            -(if M.hasLower k = true then ν (Sum.inr (Sum.inl k)) else 0) := by
        rw [Finset.sum_eq_single k]; · cases M.hasLower k <;> simp
        · intro b _ hb; simp [hb.symm]
        · intro hk'; exact absurd (Finset.mem_univ k) hk'
      have hU : (∑ i : Fin n, (if M.hasUpper i = true then if k = i then (1 : ℝ) else 0 else 0) *
          ν (Sum.inr (Sum.inr i))) =
            if M.hasUpper k = true then ν (Sum.inr (Sum.inr k)) else 0 := by
        rw [Finset.sum_eq_single k]; · cases M.hasUpper k <;> simp
        · intro b _ hb; simp [hb.symm]
        · intro hk'; exact absurd (Finset.mem_univ k) hk'
      have hA : (∑ j : Fin m, -M.A j k * ν (Sum.inl (Sum.inl j))) +
          (∑ j : Fin m, (if M.isIneq j = true then 0 else M.A j k) * ν (Sum.inl (Sum.inr j))) =
          -∑ j : Fin m, M.A j k * (ν (Sum.inl (Sum.inl j)) -
            if M.isIneq j = true then 0 else ν (Sum.inl (Sum.inr j))) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; cases M.isIneq j <;> simp; ring
      rw [hL, hU]; linarith
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hk ⊢; linarith
  · have hy_cs : y.ofLp ⬝ᵥ (M.A *ᵥ x.ofLp - M.b.ofLp) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj := M.satisfiesLinearConstraints_iff.mp (M.isPrimalFeasible_iff.mp hOpt.1).2 j
      cases hb : M.isIneq j
      · simp only [hb, Bool.false_eq_true, ite_false] at hj; simp [hj]
      · rcases mul_eq_zero.mp (hν_cs (Sum.inl (Sum.inl j))) with h0 | h0
        · simp [y, hb, h0]
        · simp only [Matrix.mulVec, dotProduct, stdMat, stdRhs, neg_mul,
            Finset.sum_neg_distrib] at h0
          have hxj : (M.A *ᵥ x.ofLp) j - M.b j = 0 := by
            simp only [Matrix.mulVec, dotProduct]; linarith
          simp [hxj]
    have hlam_cs : lam ⬝ᵥ (x.ofLp - M.l) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      cases hb : M.hasLower i
      · simp [lam, hb]
      · rcases mul_eq_zero.mp (hν_cs (Sum.inr (Sum.inl i))) with h0 | h0
        · simp [lam, hb, h0]
        · have hxi : x.ofLp i - M.l i = 0 := by
            simp [Matrix.mulVec, dotProduct, stdMat, stdRhs, hb] at h0; linarith
          simp [Pi.sub_apply, hxi]
    have hmu_cs : mu ⬝ᵥ (M.u - x.ofLp) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      cases hb : M.hasUpper i
      · simp [mu, hb]
      · rcases mul_eq_zero.mp (hν_cs (Sum.inr (Sum.inr i))) with h0 | h0
        · simp [mu, hb, h0]
        · have hxi : M.u i - x.ofLp i = 0 := by
            simp [Matrix.mulVec, dotProduct, stdMat, stdRhs, hb] at h0; linarith
          simp [Pi.sub_apply, hxi]
    linarith

/-- Equivalence between global primal optimality and existence of KKT multipliers when
$Q \succeq 0$. -/
theorem isPrimalOptimal_iff_exists_isKKTPoint {x : EuclideanSpace ℝ (Fin n)}
    (hQ : M.Q.PosSemidef) :
    M.IsPrimalOptimal x ↔
      ∃ (y : EuclideanSpace ℝ (Fin m)) (lam mu : Fin n → ℝ), M.IsKKTPoint x y lam mu :=
  ⟨exists_isKKTPoint_of_isPrimalOptimal (isSymm_of_posSemidef hQ),
    fun ⟨_, _, _, hKKT⟩ ↦ isPrimalOptimal_of_isKKTPoint hQ hKKT⟩

/-- Equivalence between constrained saddle points of $\mathcal{L}(x, y)$ over the primal box and
dual cone and KKT points when $Q \succeq 0$. -/
theorem isSaddlePoint_saddleLagrangian_iff {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} (hQ : M.Q.PosSemidef) :
    (M.InPrimalBox x ∧ M.IsDualVarFeasible y ∧
      ∀ x', M.InPrimalBox x' → ∀ y', M.IsDualVarFeasible y' →
        M.saddleLagrangian x y' ≤ M.saddleLagrangian x' y) ↔
      ∃ lam mu : Fin n → ℝ, M.IsKKTPoint x y lam mu := by
  let Mbox : QPInstance n 0 :=
    ⟨M.Q, 0, 0, WithLp.toLp 2 (M.c.ofLp - M.Aᵀ *ᵥ y.ofLp), M.l, M.u, M.hasLower, M.hasUpper,
      Fin.elim0⟩
  have hBoxIff : ∀ z : EuclideanSpace ℝ (Fin n), Mbox.IsPrimalFeasible z ↔ M.InPrimalBox z := by
    intro z; rw [Mbox.isPrimalFeasible_iff, Mbox.inPrimalBox_iff, M.inPrimalBox_iff,
      Mbox.satisfiesLinearConstraints_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun j ↦ Fin.elim0 j⟩⟩
  have hSaddleEq : ∀ x' : EuclideanSpace ℝ (Fin n),
      M.saddleLagrangian x' y = Mbox.primalObj x' + y.ofLp ⬝ᵥ M.b.ofLp := by
    intro x'; rw [M.saddleLagrangian_def, M.primalObj_eq_inner, Mbox.primalObj_eq_inner]
    simp only [Mbox, sub_dotProduct, dotProduct_sub]; rw [dotProduct_transpose_mulVec_eq]; ring
  constructor
  · rintro ⟨hBox, hy, hSaddle⟩
    have hMax : ∀ y', M.IsDualVarFeasible y' →
        y.ofLp ⬝ᵥ (M.A *ᵥ x.ofLp - M.b.ofLp) ≤ y'.ofLp ⬝ᵥ (M.A *ᵥ x.ofLp - M.b.ofLp) := by
      intro y' hy'; have h := hSaddle x hBox y' hy'
      simp only [M.saddleLagrangian_def] at h; linarith
    have hLin : M.SatisfiesLinearConstraints x := by
      rw [M.satisfiesLinearConstraints_iff]; intro j
      cases hb : M.isIneq j
      · simp only [Bool.false_eq_true, ite_false]
        have hpos : ∀ t : ℝ, M.IsDualVarFeasible (y + WithLp.toLp 2 (Pi.single j t)) := by
          intro t; rw [M.isDualVarFeasible_iff]; intro k hk
          by_cases hkj : k = j
          · subst hkj; rw [hb] at hk; cases hk
          · simpa [hkj] using M.isDualVarFeasible_iff.mp hy k hk
        have h1 := hMax _ (hpos 1); have h2 := hMax _ (hpos (-1))
        simp only [WithLp.ofLp_add, add_dotProduct, single_dotProduct, one_mul, neg_one_mul,
          Pi.sub_apply] at h1 h2; linarith
      · simp only [ite_true]
        have hpos : M.IsDualVarFeasible (y + WithLp.toLp 2 (Pi.single j (1 : ℝ))) := by
          rw [M.isDualVarFeasible_iff]; intro k hk
          have hyk := M.isDualVarFeasible_iff.mp hy k hk
          by_cases hkj : k = j
          · subst hkj; simp; linarith
          · simpa [hkj] using hyk
        have h1 := hMax _ hpos
        simp only [WithLp.ofLp_add, add_dotProduct, single_dotProduct, one_mul,
          Pi.sub_apply] at h1; linarith
    have hCompY : y.ofLp ⬝ᵥ (M.A *ᵥ x.ofLp - M.b.ofLp) = 0 := by
      have hle := hMax 0 (M.isDualVarFeasible_iff.mpr fun _ _ ↦ le_rfl)
      simp only [WithLp.ofLp_zero, zero_dotProduct] at hle
      have hnn : 0 ≤ y.ofLp ⬝ᵥ (M.A *ᵥ x.ofLp - M.b.ofLp) :=
        Finset.sum_nonneg fun j _ ↦ constraint_slack_nonneg hLin hy j
      linarith
    have hBoxOpt : Mbox.IsPrimalOptimal x := Mbox.isPrimalOptimal_iff.mpr
      ⟨(hBoxIff x).mpr hBox, fun x' hx' ↦ by
        have hle := hSaddle x' ((hBoxIff x').mp hx') y hy
        rw [hSaddleEq x, hSaddleEq x'] at hle; linarith⟩
    obtain ⟨y0, lam, mu, hBoxKKT⟩ :=
      Mbox.exists_isKKTPoint_of_isPrimalOptimal (isSymm_of_posSemidef hQ) hBoxOpt
    rcases (Mbox.isKKTPoint_iff x y0).mp hBoxKKT with
      ⟨_, ⟨_, hlam, hlam0, hmu, hmu0⟩, hStatB, hCompB⟩
    have hA0 : Mbox.Aᵀ *ᵥ y0.ofLp = 0 := by simp [Mbox]
    have hy0_dot : y0.ofLp ⬝ᵥ (Mbox.A *ᵥ x.ofLp - Mbox.b.ofLp) = 0 := by simp [Mbox]
    refine ⟨lam, mu, (M.isKKTPoint_iff x y).mpr ⟨M.isPrimalFeasible_iff.mpr ⟨hBox, hLin⟩,
      ⟨hy, hlam, hlam0, hmu, hmu0⟩, ?_, ?_⟩⟩
    · ext i; have hi := congr_fun hStatB i; rw [hA0] at hi
      simp only [Mbox, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢; linarith
    · rw [hy0_dot, zero_add] at hCompB; linarith
  · rintro ⟨lam, mu, hKKT⟩
    have hTerms := hKKT.comp_slack_terms
    rcases (M.isKKTPoint_iff x y).mp hKKT with ⟨hFeas, ⟨hy, hlam, hlam0, hmu, hmu0⟩, hStat, _⟩
    rcases M.isPrimalFeasible_iff.mp hFeas with ⟨hBox, hLin⟩
    have hBoxKKT : Mbox.IsKKTPoint x 0 lam mu := by
      refine (Mbox.isKKTPoint_iff x 0).mpr ⟨(hBoxIff x).mpr hBox,
        ⟨Mbox.isDualVarFeasible_iff.mpr fun j ↦ Fin.elim0 j, hlam, hlam0, hmu, hmu0⟩, ?_, ?_⟩
      · ext i; have hi := congr_fun hStat i
        simp only [Mbox, WithLp.ofLp_zero, Matrix.mulVec_zero, Pi.add_apply, Pi.sub_apply,
          Pi.zero_apply] at hi ⊢; linarith
      · simp only [Mbox, WithLp.ofLp_zero, zero_dotProduct, zero_add]
        linarith [hTerms.2.1, hTerms.2.2.1]
    have hBoxOpt := Mbox.isPrimalOptimal_iff.mp (Mbox.isPrimalOptimal_of_isKKTPoint hQ hBoxKKT)
    refine ⟨hBox, hy, fun x' hx' y' hy' ↦ ?_⟩
    have hLeft : M.saddleLagrangian x y' ≤ M.saddleLagrangian x y := by
      rw [M.saddleLagrangian_def, M.saddleLagrangian_def, hTerms.1, sub_zero]
      have hnn : 0 ≤ y'.ofLp ⬝ᵥ (M.A *ᵥ x.ofLp - M.b.ofLp) :=
        Finset.sum_nonneg fun j _ ↦ constraint_slack_nonneg hLin hy' j
      linarith
    have hRight : M.saddleLagrangian x y ≤ M.saddleLagrangian x' y := by
      rw [hSaddleEq x, hSaddleEq x']; linarith [hBoxOpt.2 x' ((hBoxIff x').mpr hx')]
    exact le_trans hLeft hRight

end KKTOptimality

/-! ### 2. Dual Residual (`RCV`) Four-Case Derivation and Stationarity Equivalence -/

section DualResidualDerivation
variable {n m : ℕ} (M : QPInstance n m) (x : EuclideanSpace ℝ (Fin n))
  (y : EuclideanSpace ℝ (Fin m))

/-- Unbounded primal coordinate (`hasLower = false`, `hasUpper = false`):
$\mathbf{RCV}_i = \zeta_i$. -/
theorem reducedCostViol_of_unbounded {i : Fin n} (hL : M.hasLower i = false)
    (hU : M.hasUpper i = false) : M.reducedCostViol x y i = M.primalGrad x y i := by
  simp [hL, hU]

/-- Upper-bounded-only coordinate (`hasLower = false`, `hasUpper = true`):
$\mathbf{RCV}_i = \max(\zeta_i, 0)$. -/
theorem reducedCostViol_of_upperOnly {i : Fin n} (hL : M.hasLower i = false)
    (hU : M.hasUpper i = true) : M.reducedCostViol x y i = max (M.primalGrad x y i) 0 := by
  rw [M.reducedCostViol_apply, hL, hU, boolInd_false, boolInd_true, mul_zero, mul_one, sub_zero]
  rcases le_total 0 (M.primalGrad x y i) with hz | hz
  · rw [min_eq_left hz, max_eq_left hz, sub_zero]
  · rw [min_eq_right hz, max_eq_right hz, sub_self]

/-- Lower-bounded-only coordinate (`hasLower = true`, `hasUpper = false`):
$\mathbf{RCV}_i = \min(\zeta_i, 0)$. -/
theorem reducedCostViol_of_lowerOnly {i : Fin n} (hL : M.hasLower i = true)
    (hU : M.hasUpper i = false) : M.reducedCostViol x y i = min (M.primalGrad x y i) 0 := by
  rw [M.reducedCostViol_apply, hL, hU, boolInd_true, boolInd_false, mul_one, mul_zero, sub_zero,
    NeuralNetwork.relu_def]
  rcases le_total 0 (M.primalGrad x y i) with hz | hz
  · rw [max_eq_left hz, min_eq_right hz, sub_self]
  · rw [max_eq_right hz, min_eq_left hz, sub_zero]

/-- Two-sided bounded coordinate (`hasLower = true`, `hasUpper = true`):
$\mathbf{RCV}_i = 0$. -/
theorem reducedCostViol_of_twoSided {i : Fin n} (hL : M.hasLower i = true)
    (hU : M.hasUpper i = true) : M.reducedCostViol x y i = 0 := by
  rw [M.reducedCostViol_apply, hL, hU, boolInd_true, mul_one, mul_one, NeuralNetwork.relu_def]
  rcases le_total 0 (M.primalGrad x y i) with hz | hz
  · rw [max_eq_left hz, min_eq_left hz]; ring
  · rw [max_eq_right hz, min_eq_right hz]; ring

/-- Nonnegativity of `canonicalLam`. -/
theorem canonicalLam_nonneg (i : Fin n) : 0 ≤ M.canonicalLam x y i := by
  rw [M.canonicalLam_apply]; exact mul_nonneg (NeuralNetwork.relu_nonneg _) (boolInd_nonneg _)

/-- Vanishing of `canonicalLam` when `hasLower i = false`. -/
theorem canonicalLam_eq_zero_of_hasLower_false {i : Fin n} (hL : M.hasLower i = false) :
    M.canonicalLam x y i = 0 := by simp [hL]

/-- Nonnegativity of `canonicalMu`. -/
theorem canonicalMu_nonneg (i : Fin n) : 0 ≤ M.canonicalMu x y i := by
  rw [M.canonicalMu_apply]
  exact mul_nonneg (neg_nonneg.mpr (min_le_left 0 _)) (boolInd_nonneg _)

/-- Vanishing of `canonicalMu` when `hasUpper i = false`. -/
theorem canonicalMu_eq_zero_of_hasUpper_false {i : Fin n} (hU : M.hasUpper i = false) :
    M.canonicalMu x y i = 0 := by simp [hU]

private lemma reducedCost_eq_canonicalLam_sub_canonicalMu (i : Fin n) :
    M.reducedCost x y i = M.canonicalLam x y i - M.canonicalMu x y i := by
  rw [M.reducedCost_apply, M.canonicalLam_apply, M.canonicalMu_apply]; ring

private lemma reducedCostViol_eq_primalGrad_sub_canonical (i : Fin n) :
    M.reducedCostViol x y i = M.primalGrad x y i - M.canonicalLam x y i + M.canonicalMu x y i := by
  rw [M.reducedCostViol_apply, M.canonicalLam_apply, M.canonicalMu_apply]; ring

private lemma canonicalLam_mul_canonicalMu_eq_zero (i : Fin n) :
    M.canonicalLam x y i * M.canonicalMu x y i = 0 := by
  rw [M.canonicalLam_apply, M.canonicalMu_apply, NeuralNetwork.relu_def]
  rcases le_total 0 (M.primalGrad x y i) with hz | hz
  · rw [min_eq_left hz]; ring
  · rw [max_eq_right hz]; ring

/-- When `reducedCostViol x y = 0`, the canonical multipliers satisfy KKT stationarity. -/
theorem stationarity_canonical_of_reducedCostViol_eq_zero
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    (hRCV : M.reducedCostViol x y = 0) :
    M.Q *ᵥ x.ofLp + M.c.ofLp - M.Aᵀ *ᵥ y.ofLp - M.canonicalLam x y + M.canonicalMu x y = 0 := by
  ext i; have hi := congr_fun hRCV i
  rw [M.reducedCostViol_eq_primalGrad_sub_canonical, M.primalGrad_apply] at hi
  simpa [Pi.add_apply, Pi.sub_apply] using hi

/-- Existence of nonnegative masked bound multipliers satisfying KKT stationarity is equivalent to
`M.reducedCostViol x y = 0`. -/
theorem exists_boundMultipliers_iff_reducedCostViol_eq_zero
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    (∃ lam mu : Fin n → ℝ,
      (∀ i, 0 ≤ lam i) ∧ (∀ i, M.hasLower i = false → lam i = 0) ∧
      (∀ i, 0 ≤ mu i) ∧ (∀ i, M.hasUpper i = false → mu i = 0) ∧
      M.Q *ᵥ x.ofLp + M.c.ofLp - M.Aᵀ *ᵥ y.ofLp - lam + mu = 0) ↔
      M.reducedCostViol x y = 0 := by
  refine ⟨?_, fun hRCV ↦ ⟨M.canonicalLam x y, M.canonicalMu x y, M.canonicalLam_nonneg x y,
    fun _ ↦ M.canonicalLam_eq_zero_of_hasLower_false x y, M.canonicalMu_nonneg x y,
    fun _ ↦ M.canonicalMu_eq_zero_of_hasUpper_false x y,
    M.stationarity_canonical_of_reducedCostViol_eq_zero hRCV⟩⟩
  rintro ⟨lam, mu, hlam, hlam0, hmu, hmu0, hStat⟩; ext i
  have hi := congr_fun hStat i; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi
  have hGrad : M.primalGrad x y i = lam i - mu i := by rw [M.primalGrad_apply]; linarith
  cases hbL : M.hasLower i <;> cases hbU : M.hasUpper i
  · rw [M.reducedCostViol_of_unbounded x y hbL hbU, hGrad, hlam0 i hbL, hmu0 i hbU, sub_self,
      Pi.zero_apply]
  · rw [M.reducedCostViol_of_upperOnly x y hbL hbU, hGrad, hlam0 i hbL, zero_sub, Pi.zero_apply]
    exact max_eq_right (by linarith [hmu i])
  · rw [M.reducedCostViol_of_lowerOnly x y hbL hbU, hGrad, hmu0 i hbU, sub_zero, Pi.zero_apply]
    exact min_eq_right (hlam i)
  · rw [M.reducedCostViol_of_twoSided x y hbL hbU, Pi.zero_apply]

end DualResidualDerivation

/-! ### 3. Feasibility Residuals, `RCC` Identity, Complementarity, and Unsupervised Loss -/

section UnsupervisedLoss
variable {n m : ℕ} (M : QPInstance n m)

private lemma max_norm_eq_zero_iff {α β : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] (a : α) (b : β) :
    max ‖a‖ ‖b‖ = 0 ↔ ‖a‖ = 0 ∧ ‖b‖ = 0 :=
  ⟨fun h ↦ ⟨le_antisymm (h ▸ le_max_left _ _) (norm_nonneg a),
    le_antisymm (h ▸ le_max_right _ _) (norm_nonneg b)⟩, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩

/-- `M.boundsViol x = 0` iff $x$ lies in the active primal box of `M`. -/
theorem boundsViol_eq_zero_iff {x : EuclideanSpace ℝ (Fin n)} :
    M.boundsViol x = 0 ↔ M.InPrimalBox x := by
  rw [funext_iff, M.inPrimalBox_iff]
  refine ⟨fun h ↦ ⟨fun i hbL ↦ ?_, fun i hbU ↦ ?_⟩, ?_⟩
  · have hi := h i; rw [M.boundsViol_apply, hbL, boolInd_true, mul_one, Pi.zero_apply] at hi
    have hRelu : NeuralNetwork.relu (M.l i - x i) ≤ 0 := by
      linarith [mul_nonneg (NeuralNetwork.relu_nonneg (x i - M.u i))
        (boolInd_nonneg (M.hasUpper i))]
    rw [NeuralNetwork.relu_def] at hRelu; linarith [le_max_left (M.l i - x i) 0]
  · have hi := h i; rw [M.boundsViol_apply, hbU, boolInd_true, mul_one, Pi.zero_apply] at hi
    have hRelu : NeuralNetwork.relu (x i - M.u i) ≤ 0 := by
      linarith [mul_nonneg (NeuralNetwork.relu_nonneg (M.l i - x i))
        (boolInd_nonneg (M.hasLower i))]
    rw [NeuralNetwork.relu_def] at hRelu; linarith [le_max_left (x i - M.u i) 0]
  · rintro ⟨hL, hU⟩ i
    rw [M.boundsViol_apply, Pi.zero_apply]
    have h1 : NeuralNetwork.relu (M.l i - x i) * boolInd (M.hasLower i) = 0 := by
      cases hb : M.hasLower i <;> simp [hb, NeuralNetwork.relu_eq_zero_of_nonpos, hL i]
    have h2 : NeuralNetwork.relu (x i - M.u i) * boolInd (M.hasUpper i) = 0 := by
      cases hb : M.hasUpper i <;> simp [hb, NeuralNetwork.relu_eq_zero_of_nonpos, hU i]
    linarith

/-- `M.constraintsViol x = 0` iff $x$ satisfies all linear inequality and equality constraints. -/
theorem constraintsViol_eq_zero_iff {x : EuclideanSpace ℝ (Fin n)} :
    M.constraintsViol x = 0 ↔ M.SatisfiesLinearConstraints x := by
  rw [funext_iff, M.satisfiesLinearConstraints_iff]
  refine forall_congr' fun j ↦ ?_
  rw [M.constraintsViol_apply, Pi.zero_apply]
  cases hb : M.isIneq j
  · simp [sub_eq_zero]
  · simp only [boolInd_true, mul_one, ite_true, NeuralNetwork.relu_def]
    refine ⟨fun h ↦ ?_, fun hle ↦ by rw [max_eq_left (sub_nonneg.mpr hle), sub_self]⟩
    by_contra hlt; push Not at hlt
    have hs : (M.A *ᵥ x.ofLp) j - M.b j < 0 := sub_lt_zero.mpr hlt
    rw [max_eq_right hs.le, sub_zero] at h; linarith

/-- `M.primalRes x = 0` iff $x$ is primal feasible. -/
theorem primalRes_eq_zero_iff {x : EuclideanSpace ℝ (Fin n)} :
    M.primalRes x = 0 ↔ M.IsPrimalFeasible x := by
  rw [M.primalRes_def, max_norm_eq_zero_iff, norm_eq_zero, norm_eq_zero, M.boundsViol_eq_zero_iff,
    M.constraintsViol_eq_zero_iff, M.isPrimalFeasible_iff]

/-- `M.dualVarViol y = 0` iff $y$ is dual sign-feasible. -/
theorem dualVarViol_eq_zero_iff {y : EuclideanSpace ℝ (Fin m)} :
    M.dualVarViol y = 0 ↔ M.IsDualVarFeasible y := by
  rw [funext_iff, M.isDualVarFeasible_iff]
  refine forall_congr' fun j ↦ ?_
  rw [M.dualVarViol_apply, Pi.zero_apply]
  cases hb : M.isIneq j
  · simp
  · simp only [boolInd_true, mul_one, true_implies, NeuralNetwork.relu_def]
    exact ⟨fun h ↦ by linarith [le_max_left (-y j) 0], fun h ↦ max_eq_right (neg_nonpos.mpr h)⟩

/-- `M.dualRes x y = 0` iff $y$ is dual sign-feasible and `M.reducedCostViol x y = 0`. -/
theorem dualRes_eq_zero_iff {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    M.dualRes x y = 0 ↔ M.IsDualVarFeasible y ∧ M.reducedCostViol x y = 0 := by
  rw [M.dualRes_def, max_norm_eq_zero_iff, norm_eq_zero, norm_eq_zero, M.dualVarViol_eq_zero_iff,
    and_comm]

/-- Exact linear dot-product identity $\mathbf{RCC}(x, y) = l^\top \lambda(x, y) -
u^\top \mu(x, y)$ in terms of the canonical multipliers, valid for all $(x, y)$. -/
theorem reducedCostContrib_eq_dotProduct (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    M.reducedCostContrib x y = M.l ⬝ᵥ M.canonicalLam x y - M.u ⬝ᵥ M.canonicalMu x y := by
  rw [M.reducedCostContrib_def, dotProduct, dotProduct, ← sub_neg_eq_add, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [M.reducedCost_eq_canonicalLam_sub_canonicalMu]
    rcases eq_or_lt_of_le (M.canonicalLam_nonneg x y i) with h0 | hPos
    · rw [← h0, ite_eq_right_iff.mpr fun hlt ↦ by linarith [M.canonicalMu_nonneg x y i], mul_zero]
    · have hMu0 := (mul_eq_zero.mp (M.canonicalLam_mul_canonicalMu_eq_zero x y i)).resolve_left
        hPos.ne'
      rw [hMu0, sub_zero, ite_eq_left_iff.mpr fun hn ↦ absurd hPos hn]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [M.reducedCost_eq_canonicalLam_sub_canonicalMu]
    rcases eq_or_lt_of_le (M.canonicalMu_nonneg x y i) with h0 | hPos
    · rw [← h0, ite_eq_right_iff.mpr fun hlt ↦ by linarith [M.canonicalLam_nonneg x y i],
        mul_zero, neg_zero]
    · have hLam0 := (mul_eq_zero.mp (M.canonicalLam_mul_canonicalMu_eq_zero x y i)).resolve_right
        hPos.ne'
      rw [hLam0, zero_sub, ite_eq_left_iff.mpr fun hn ↦ absurd (neg_lt_zero.mpr hPos) hn]; ring

/-- Under KKT stationarity (`reducedCostViol x y = 0`), $P(x) - D(x, y) - \mathbf{RCC}(x, y)$
equals the complementarity-slackness sum evaluated at the canonical bound multipliers. -/
theorem primalObj_sub_surrogateDualObj_sub_rcc_eq {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} (hRCV : M.reducedCostViol x y = 0) :
    M.primalObj x - M.surrogateDualObj x y - M.reducedCostContrib x y =
      y.ofLp ⬝ᵥ (M.A *ᵥ x.ofLp - M.b.ofLp) + M.canonicalLam x y ⬝ᵥ (x.ofLp - M.l) +
        M.canonicalMu x y ⬝ᵥ (M.u - x.ofLp) := by
  have hStat := M.stationarity_canonical_of_reducedCostViol_eq_zero hRCV
  have hDot : x.ofLp ⬝ᵥ (M.Q *ᵥ x.ofLp + M.c.ofLp - M.Aᵀ *ᵥ y.ofLp -
      M.canonicalLam x y + M.canonicalMu x y) = 0 := by simp [hStat]
  simp only [dotProduct_add, dotProduct_sub] at hDot
  have hAT : x.ofLp ⬝ᵥ (M.Aᵀ *ᵥ y.ofLp) = y.ofLp ⬝ᵥ (M.A *ᵥ x.ofLp) := by
    rw [dotProduct_comm, dotProduct_transpose_mulVec_eq]
  rw [M.primalObj_eq_inner, M.surrogateDualObj_def, M.reducedCostContrib_eq_dotProduct]
  simp only [dotProduct_sub]
  rw [dotProduct_comm M.c.ofLp x.ofLp, dotProduct_comm M.b.ofLp y.ofLp,
    dotProduct_comm M.l (M.canonicalLam x y), dotProduct_comm M.u (M.canonicalMu x y),
    dotProduct_comm (M.canonicalLam x y) x.ofLp, dotProduct_comm (M.canonicalMu x y) x.ofLp]
  linarith

/-- Under stationarity (`reducedCostViol x y = 0`), `M.primalDualGap x y = 0` iff the
complementarity-slackness sum with canonical bound multipliers vanishes. -/
theorem primalDualGap_eq_zero_iff_comp_slack {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} (hRCV : M.reducedCostViol x y = 0) :
    M.primalDualGap x y = 0 ↔
      y.ofLp ⬝ᵥ (M.A *ᵥ x.ofLp - M.b.ofLp) + M.canonicalLam x y ⬝ᵥ (x.ofLp - M.l) +
        M.canonicalMu x y ⬝ᵥ (M.u - x.ofLp) = 0 := by
  rw [M.primalDualGap_def, M.primalObj_sub_surrogateDualObj_sub_rcc_eq hRCV, abs_eq_zero]

/-- Any KKT point $(x, y, \lambda, \mu)$ remains a KKT point with canonical bound multipliers. -/
theorem IsKKTPoint.to_canonical {M : QPInstance n m} {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {lam mu : Fin n → ℝ} (hKKT : M.IsKKTPoint x y lam mu) :
    M.IsKKTPoint x y (M.canonicalLam x y) (M.canonicalMu x y) := by
  have hTerms := hKKT.comp_slack_terms
  rcases (M.isKKTPoint_iff x y).mp hKKT with ⟨hFeas, ⟨hy, hlam, hlam0, hmu, hmu0⟩, hStat, _⟩
  have hRCV := M.exists_boundMultipliers_iff_reducedCostViol_eq_zero.mp
    ⟨lam, mu, hlam, hlam0, hmu, hmu0, hStat⟩
  refine (M.isKKTPoint_iff x y).mpr ⟨hFeas, ⟨hy, M.canonicalLam_nonneg x y,
    fun _ ↦ M.canonicalLam_eq_zero_of_hasLower_false x y, M.canonicalMu_nonneg x y,
    fun _ ↦ M.canonicalMu_eq_zero_of_hasUpper_false x y⟩,
    M.stationarity_canonical_of_reducedCostViol_eq_zero hRCV, ?_⟩
  have hLamCS : M.canonicalLam x y ⬝ᵥ (x.ofLp - M.l) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hxi : x i - M.l i = 0
    · simp [Pi.sub_apply, hxi]
    · have hlam_i := (mul_eq_zero.mp (hTerms.2.2.2.2.1 i)).resolve_right hxi
      have hi := congr_fun hStat i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi
      have hz : M.primalGrad x y i ≤ 0 := by rw [M.primalGrad_apply]; linarith [hmu i]
      rw [M.canonicalLam_apply, NeuralNetwork.relu_eq_zero_of_nonpos hz, zero_mul, zero_mul]
  have hMuCS : M.canonicalMu x y ⬝ᵥ (M.u - x.ofLp) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hxi : M.u i - x i = 0
    · simp [Pi.sub_apply, hxi]
    · have hmu_i := (mul_eq_zero.mp (hTerms.2.2.2.2.2 i)).resolve_right hxi
      have hi := congr_fun hStat i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi
      have hz : 0 ≤ M.primalGrad x y i := by rw [M.primalGrad_apply]; linarith [hlam i]
      rw [M.canonicalMu_apply, min_eq_left hz, neg_zero, zero_mul, zero_mul]
  linarith [hTerms.1]

/-- Existence of KKT bound multipliers at $(x, y)$ is equivalent to `M.IsKKTPoint` at
`(M.canonicalLam x y, M.canonicalMu x y)`. -/
theorem exists_isKKTPoint_iff_canonical {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} :
    (∃ lam mu : Fin n → ℝ, M.IsKKTPoint x y lam mu) ↔
      M.IsKKTPoint x y (M.canonicalLam x y) (M.canonicalMu x y) :=
  ⟨fun ⟨_, _, h⟩ ↦ h.to_canonical, fun h ↦ ⟨_, _, h⟩⟩

/-- At any KKT point $(x^*, y^*, \lambda, \mu)$, the unnormalized primal-dual gap vanishes. -/
theorem primalDualGap_eq_zero_of_isKKTPoint {xStar : EuclideanSpace ℝ (Fin n)}
    {yStar : EuclideanSpace ℝ (Fin m)} {lam mu : Fin n → ℝ}
    (hKKT : M.IsKKTPoint xStar yStar lam mu) : M.primalDualGap xStar yStar = 0 := by
  rcases (M.isKKTPoint_iff xStar yStar).mp hKKT.to_canonical with
    ⟨_, ⟨_, hlam, hlam0, hmu, hmu0⟩, hStat, hComp⟩
  exact (M.primalDualGap_eq_zero_iff_comp_slack
    (M.exists_boundMultipliers_iff_reducedCostViol_eq_zero.mp
      ⟨_, _, hlam, hlam0, hmu, hmu0, hStat⟩)).mpr hComp

/-- Unnormalized KKT zero-residual equivalence: $(x, y)$ admits KKT bound multipliers iff
`primalRes`, `dualRes`, and `primalDualGap` all vanish. -/
theorem exists_isKKTPoint_iff_residuals_eq_zero {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} :
    (∃ lam mu : Fin n → ℝ, M.IsKKTPoint x y lam mu) ↔
      (M.primalRes x = 0 ∧ M.dualRes x y = 0 ∧ M.primalDualGap x y = 0) := by
  rw [M.exists_isKKTPoint_iff_canonical, M.primalRes_eq_zero_iff, M.dualRes_eq_zero_iff]
  constructor
  · intro hCan
    have hGap := M.primalDualGap_eq_zero_of_isKKTPoint hCan
    rcases (M.isKKTPoint_iff x y).mp hCan with ⟨hFeas, ⟨hy, hlam, hlam0, hmu, hmu0⟩, hStat, _⟩
    exact ⟨hFeas, ⟨hy, M.exists_boundMultipliers_iff_reducedCostViol_eq_zero.mp
      ⟨_, _, hlam, hlam0, hmu, hmu0, hStat⟩⟩, hGap⟩
  · rintro ⟨hFeas, ⟨hy, hRCV⟩, hGap⟩
    exact (M.isKKTPoint_iff x y).mpr ⟨hFeas, ⟨hy, M.canonicalLam_nonneg x y,
      fun _ ↦ M.canonicalLam_eq_zero_of_hasLower_false x y, M.canonicalMu_nonneg x y,
      fun _ ↦ M.canonicalMu_eq_zero_of_hasUpper_false x y⟩,
      M.stationarity_canonical_of_reducedCostViol_eq_zero hRCV,
      (M.primalDualGap_eq_zero_iff_comp_slack hRCV).mp hGap⟩

/-- The normalized unsupervised KKT loss vanishes at every KKT point for every $\varepsilon$. -/
theorem unsupervisedKKTLoss_eq_zero_of_isKKTPoint {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {lam mu : Fin n → ℝ} (ε : ℝ)
    (hKKT : M.IsKKTPoint x y lam mu) : M.unsupervisedKKTLoss ε x y = 0 := by
  rcases M.exists_isKKTPoint_iff_residuals_eq_zero.mp ⟨lam, mu, hKKT⟩ with ⟨hP, hD, hG⟩
  simp [M.unsupervisedKKTLoss_def, M.relPrimalRes_def, M.relDualRes_def, M.relPrimalDualGap_def,
    hP, hD, hG]

private lemma primalRes_nonneg (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ M.primalRes x := by
  rw [M.primalRes_def]; exact le_trans (norm_nonneg _) (le_max_left _ _)

private lemma dualRes_nonneg (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    0 ≤ M.dualRes x y := by rw [M.dualRes_def]; exact le_trans (norm_nonneg _) (le_max_left _ _)

private lemma primalDualGap_nonneg (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    0 ≤ M.primalDualGap x y := by rw [M.primalDualGap_def]; exact abs_nonneg _

private lemma dualDenom_pos {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    0 < ε + max ‖M.c.ofLp‖ (max ‖M.Q *ᵥ x.ofLp‖ ‖M.Aᵀ *ᵥ y.ofLp‖) :=
  add_pos_of_pos_of_nonneg hε (le_trans (norm_nonneg _) (le_max_left _ _))

/-- Nonnegativity of `unsupervisedKKTLoss` under positive normalization denominators. -/
theorem unsupervisedKKTLoss_nonneg {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} (hDenP : 0 < max ‖M.b.ofLp‖ ‖M.A *ᵥ x.ofLp‖)
    (hε : 0 < ε) (hDenG : 0 < ε + max (M.primalObj x) (M.surrogateDualObj x y)) :
    0 ≤ M.unsupervisedKKTLoss ε x y := by
  rw [M.unsupervisedKKTLoss_def, M.relPrimalRes_def, M.relDualRes_def, M.relPrimalDualGap_def]
  exact add_nonneg (add_nonneg (div_nonneg (M.primalRes_nonneg x) hDenP.le)
    (div_nonneg (M.dualRes_nonneg x y) (M.dualDenom_pos hε x y).le))
    (div_nonneg (M.primalDualGap_nonneg x y) hDenG.le)

/-- Under positive normalization denominators, `M.unsupervisedKKTLoss ε x y = 0` iff $(x, y)$
admits bound multipliers forming a KKT point. -/
theorem unsupervisedKKTLoss_eq_zero_iff {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} (hDenP : 0 < max ‖M.b.ofLp‖ ‖M.A *ᵥ x.ofLp‖)
    (hε : 0 < ε) (hDenG : 0 < ε + max (M.primalObj x) (M.surrogateDualObj x y)) :
    M.unsupervisedKKTLoss ε x y = 0 ↔ ∃ lam mu : Fin n → ℝ, M.IsKKTPoint x y lam mu := by
  refine ⟨fun hLoss ↦ ?_, fun ⟨_, _, hKKT⟩ ↦ M.unsupervisedKKTLoss_eq_zero_of_isKKTPoint ε hKKT⟩
  rw [M.unsupervisedKKTLoss_def, M.relPrimalRes_def, M.relDualRes_def,
    M.relPrimalDualGap_def] at hLoss
  have hDenD := M.dualDenom_pos hε x y
  have h1 := div_nonneg (M.primalRes_nonneg x) hDenP.le
  have h2 := div_nonneg (M.dualRes_nonneg x y) hDenD.le
  have h3 := div_nonneg (M.primalDualGap_nonneg x y) hDenG.le
  have hz1 : M.primalRes x / max ‖M.b.ofLp‖ ‖M.A *ᵥ x.ofLp‖ = 0 := by linarith
  have hz2 : M.dualRes x y /
      (ε + max ‖M.c.ofLp‖ (max ‖M.Q *ᵥ x.ofLp‖ ‖M.Aᵀ *ᵥ y.ofLp‖)) = 0 := by linarith
  have hz3 : M.primalDualGap x y / (ε + max (M.primalObj x) (M.surrogateDualObj x y)) = 0 := by
    linarith
  exact M.exists_isKKTPoint_iff_residuals_eq_zero.mpr
    ⟨(div_eq_zero_iff.mp hz1).resolve_right hDenP.ne',
      (div_eq_zero_iff.mp hz2).resolve_right hDenD.ne',
      (div_eq_zero_iff.mp hz3).resolve_right hDenG.ne'⟩

/-- For convex QPs ($Q \succeq 0$) under positive normalization denominators, vanishing of the
unsupervised KKT loss certifies global primal optimality of $x$. -/
theorem isPrimalOptimal_of_unsupervisedKKTLoss_eq_zero {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} (hQ : M.Q.PosSemidef)
    (hDenP : 0 < max ‖M.b.ofLp‖ ‖M.A *ᵥ x.ofLp‖) (hε : 0 < ε)
    (hDenG : 0 < ε + max (M.primalObj x) (M.surrogateDualObj x y))
    (hLoss : M.unsupervisedKKTLoss ε x y = 0) : M.IsPrimalOptimal x := by
  obtain ⟨lam, mu, hKKT⟩ := (M.unsupervisedKKTLoss_eq_zero_iff hDenP hε hDenG).mp hLoss
  exact isPrimalOptimal_of_isKKTPoint hQ hKKT

end UnsupervisedLoss

/-! ### 4. Second-Order Taylor Bounds and Repaired Primal-Dual Gap Bound -/

section PrimalDualGapBounds
variable {n m : ℕ} (M : QPInstance n m)

private lemma abs_dotProduct_le_norm {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    |u.ofLp ⬝ᵥ v.ofLp| ≤ ‖u‖ * ‖v‖ := by
  have hInner : inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp := by
    rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm (v i) (u i)
  exact hInner ▸ abs_real_inner_le_norm u v

private lemma abs_quad_le_opNorm {k : ℕ} (H : Matrix (Fin k) (Fin k) ℝ)
    (d : EuclideanSpace ℝ (Fin k)) : |d.ofLp ⬝ᵥ (H *ᵥ d.ofLp)| ≤ ‖H‖ * ‖d‖ ^ 2 := by
  calc |d.ofLp ⬝ᵥ (H *ᵥ d.ofLp)|
      ≤ ‖d‖ * ‖WithLp.toLp 2 (H *ᵥ d.ofLp)‖ :=
        abs_dotProduct_le_norm d (WithLp.toLp 2 (H *ᵥ d.ofLp))
    _ ≤ ‖d‖ * (‖H‖ * ‖d‖) :=
        mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec H d) (norm_nonneg d)
    _ = ‖H‖ * ‖d‖ ^ 2 := by ring

/-- Second-order Taylor perturbation bound for $P(x_0) - P(x^*)$ when $Q$ is symmetric. -/
theorem abs_primalObj_sub_le {x₀ xStar : EuclideanSpace ℝ (Fin n)} (hSymm : M.Q.IsSymm) :
    |M.primalObj x₀ - M.primalObj xStar| ≤
      ‖WithLp.toLp 2 (M.c.ofLp + M.Q *ᵥ xStar.ofLp)‖ * ‖x₀ - xStar‖ +
        (1 / 2 : ℝ) * ‖M.Q‖ * ‖x₀ - xStar‖ ^ 2 := by
  have hSub := Optimization.qpObj_sub_eq hSymm M.c.ofLp xStar.ofLp x₀.ofLp
  rw [← M.primalObj_def, ← M.primalObj_def] at hSub
  have h1 := abs_dotProduct_le_norm (WithLp.toLp 2 (M.c.ofLp + M.Q *ᵥ xStar.ofLp)) (x₀ - xStar)
  have h2 := abs_quad_le_opNorm M.Q (x₀ - xStar)
  have hTri := abs_add_le ((M.c.ofLp + M.Q *ᵥ xStar.ofLp) ⬝ᵥ (x₀ - xStar).ofLp)
    ((1 / 2 : ℝ) * ((x₀ - xStar).ofLp ⬝ᵥ (M.Q *ᵥ (x₀ - xStar).ofLp)))
  have hHalf : |(1 / 2 : ℝ) * ((x₀ - xStar).ofLp ⬝ᵥ (M.Q *ᵥ (x₀ - xStar).ofLp))| =
      (1 / 2 : ℝ) * |(x₀ - xStar).ofLp ⬝ᵥ (M.Q *ᵥ (x₀ - xStar).ofLp)| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [hSub]; change |(M.c.ofLp + M.Q *ᵥ xStar.ofLp) ⬝ᵥ (x₀ - xStar).ofLp +
    (1 / 2 : ℝ) * ((x₀ - xStar).ofLp ⬝ᵥ (M.Q *ᵥ (x₀ - xStar).ofLp))| ≤ _; linarith

/-- Second-order Taylor perturbation bound for $D(x_0, y_0) - D(x^*, y^*)$ when $Q$ is
symmetric. -/
theorem abs_surrogateDualObj_sub_le {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    {y₀ yStar : EuclideanSpace ℝ (Fin m)} (hSymm : M.Q.IsSymm) :
    |M.surrogateDualObj x₀ y₀ - M.surrogateDualObj xStar yStar| ≤
      ‖M.b‖ * ‖y₀ - yStar‖ + ‖WithLp.toLp 2 (M.Q *ᵥ xStar.ofLp)‖ * ‖x₀ - xStar‖ +
        (1 / 2 : ℝ) * ‖M.Q‖ * ‖x₀ - xStar‖ ^ 2 := by
  have hQuadSub := Optimization.qpObj_sub_eq hSymm 0 xStar.ofLp x₀.ofLp
  simp only [Optimization.qpObj_zero_grad, zero_add] at hQuadSub
  have hId : M.surrogateDualObj x₀ y₀ - M.surrogateDualObj xStar yStar =
      M.b.ofLp ⬝ᵥ (y₀ - yStar).ofLp - ((M.Q *ᵥ xStar.ofLp) ⬝ᵥ (x₀ - xStar).ofLp +
        (1 / 2 : ℝ) * ((x₀ - xStar).ofLp ⬝ᵥ (M.Q *ᵥ (x₀ - xStar).ofLp))) := by
    rw [M.surrogateDualObj_def, M.surrogateDualObj_def]
    have hb : M.b.ofLp ⬝ᵥ y₀.ofLp - M.b.ofLp ⬝ᵥ yStar.ofLp = M.b.ofLp ⬝ᵥ (y₀ - yStar).ofLp :=
      (dotProduct_sub _ _ _).symm
    change (M.b.ofLp ⬝ᵥ y₀.ofLp - (1 / 2 : ℝ) * (x₀.ofLp ⬝ᵥ (M.Q *ᵥ x₀.ofLp))) -
      (M.b.ofLp ⬝ᵥ yStar.ofLp - (1 / 2 : ℝ) * (xStar.ofLp ⬝ᵥ (M.Q *ᵥ xStar.ofLp))) =
      M.b.ofLp ⬝ᵥ (y₀ - yStar).ofLp - ((M.Q *ᵥ xStar.ofLp) ⬝ᵥ (x₀.ofLp - xStar.ofLp) +
        (1 / 2 : ℝ) * ((x₀.ofLp - xStar.ofLp) ⬝ᵥ (M.Q *ᵥ (x₀.ofLp - xStar.ofLp))))
    linarith
  rw [hId]
  have h1 := abs_dotProduct_le_norm M.b (y₀ - yStar)
  have h2 := abs_dotProduct_le_norm (WithLp.toLp 2 (M.Q *ᵥ xStar.ofLp)) (x₀ - xStar)
  have h3 := abs_quad_le_opNorm M.Q (x₀ - xStar)
  have hT1 := abs_sub (M.b.ofLp ⬝ᵥ (y₀ - yStar).ofLp)
    ((M.Q *ᵥ xStar.ofLp) ⬝ᵥ (x₀ - xStar).ofLp +
      (1 / 2 : ℝ) * ((x₀ - xStar).ofLp ⬝ᵥ (M.Q *ᵥ (x₀ - xStar).ofLp)))
  have hT2 := abs_add_le ((M.Q *ᵥ xStar.ofLp) ⬝ᵥ (x₀ - xStar).ofLp)
    ((1 / 2 : ℝ) * ((x₀ - xStar).ofLp ⬝ᵥ (M.Q *ᵥ (x₀ - xStar).ofLp)))
  have hHalf : |(1 / 2 : ℝ) * ((x₀ - xStar).ofLp ⬝ᵥ (M.Q *ᵥ (x₀ - xStar).ofLp))| =
      (1 / 2 : ℝ) * |(x₀ - xStar).ofLp ⬝ᵥ (M.Q *ᵥ (x₀ - xStar).ofLp)| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

/-- Sharp repaired upper bound on the primal-dual gap $r_{\mathrm{gap}}(x_0, y_0)$ relative to a
KKT-optimal pair $(x^*, y^*)$ of a convex QP. -/
theorem primalDualGap_le_of_isKKTPoint {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    {y₀ yStar : EuclideanSpace ℝ (Fin m)} {lam mu : Fin n → ℝ} (hConv : M.IsConvex)
    (hKKT : M.IsKKTPoint xStar yStar lam mu) :
    M.primalDualGap x₀ y₀ ≤
      ‖M.Q‖ * ‖x₀ - xStar‖ ^ 2 +
        ‖WithLp.toLp 2 (M.c.ofLp + (2 : ℝ) • (M.Q *ᵥ xStar.ofLp))‖ * ‖x₀ - xStar‖ +
        ‖M.b‖ * ‖y₀ - yStar‖ +
        |M.reducedCostContrib x₀ y₀ - M.reducedCostContrib xStar yStar| := by
  have hGapStar := M.primalDualGap_eq_zero_of_isKKTPoint hKKT
  rw [M.primalDualGap_def, abs_eq_zero] at hGapStar
  have hSubP := Optimization.qpObj_sub_eq hConv.isSymm M.c.ofLp xStar.ofLp x₀.ofLp
  rw [← M.primalObj_def, ← M.primalObj_def] at hSubP
  have hSubQ := Optimization.qpObj_sub_eq hConv.isSymm 0 xStar.ofLp x₀.ofLp
  simp only [Optimization.qpObj_zero_grad, zero_add] at hSubQ
  have hDecomp : M.primalObj x₀ - M.surrogateDualObj x₀ y₀ - M.reducedCostContrib x₀ y₀ =
      ((x₀ - xStar).ofLp ⬝ᵥ (M.Q *ᵥ (x₀ - xStar).ofLp) +
        (M.c.ofLp + (2 : ℝ) • (M.Q *ᵥ xStar.ofLp)) ⬝ᵥ (x₀ - xStar).ofLp -
        M.b.ofLp ⬝ᵥ (y₀ - yStar).ofLp) -
        (M.reducedCostContrib x₀ y₀ - M.reducedCostContrib xStar yStar) := by
    rw [M.surrogateDualObj_def]; rw [M.surrogateDualObj_def] at hGapStar
    have hb : M.b.ofLp ⬝ᵥ y₀.ofLp - M.b.ofLp ⬝ᵥ yStar.ofLp = M.b.ofLp ⬝ᵥ (y₀ - yStar).ofLp :=
      (dotProduct_sub _ _ _).symm
    have hc : (M.c.ofLp + (2 : ℝ) • (M.Q *ᵥ xStar.ofLp)) ⬝ᵥ (x₀.ofLp - xStar.ofLp) =
        (M.c.ofLp + M.Q *ᵥ xStar.ofLp) ⬝ᵥ (x₀.ofLp - xStar.ofLp) +
          (M.Q *ᵥ xStar.ofLp) ⬝ᵥ (x₀.ofLp - xStar.ofLp) := by
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    change M.primalObj x₀ - (M.b.ofLp ⬝ᵥ y₀.ofLp - (1 / 2 : ℝ) * (x₀.ofLp ⬝ᵥ (M.Q *ᵥ x₀.ofLp))) -
      M.reducedCostContrib x₀ y₀ = ((x₀.ofLp - xStar.ofLp) ⬝ᵥ (M.Q *ᵥ (x₀.ofLp - xStar.ofLp)) +
        (M.c.ofLp + (2 : ℝ) • (M.Q *ᵥ xStar.ofLp)) ⬝ᵥ (x₀.ofLp - xStar.ofLp) -
        M.b.ofLp ⬝ᵥ (y₀ - yStar).ofLp) - _; linarith
  rw [M.primalDualGap_def, hDecomp]
  have hQ := abs_quad_le_opNorm M.Q (x₀ - xStar)
  have hL := abs_dotProduct_le_norm
    (WithLp.toLp 2 (M.c.ofLp + (2 : ℝ) • (M.Q *ᵥ xStar.ofLp))) (x₀ - xStar)
  have hB := abs_dotProduct_le_norm M.b (y₀ - yStar)
  have hT1 := abs_sub ((x₀ - xStar).ofLp ⬝ᵥ (M.Q *ᵥ (x₀ - xStar).ofLp) +
    (M.c.ofLp + (2 : ℝ) • (M.Q *ᵥ xStar.ofLp)) ⬝ᵥ (x₀ - xStar).ofLp -
    M.b.ofLp ⬝ᵥ (y₀ - yStar).ofLp)
    (M.reducedCostContrib x₀ y₀ - M.reducedCostContrib xStar yStar)
  have hT2 := abs_sub ((x₀ - xStar).ofLp ⬝ᵥ (M.Q *ᵥ (x₀ - xStar).ofLp) +
    (M.c.ofLp + (2 : ℝ) • (M.Q *ᵥ xStar.ofLp)) ⬝ᵥ (x₀ - xStar).ofLp)
    (M.b.ofLp ⬝ᵥ (y₀ - yStar).ofLp)
  have hT3 := abs_add_le ((x₀ - xStar).ofLp ⬝ᵥ (M.Q *ᵥ (x₀ - xStar).ofLp))
    ((M.c.ofLp + (2 : ℝ) • (M.Q *ᵥ xStar.ofLp)) ⬝ᵥ (x₀ - xStar).ofLp)
  linarith

/-- Norm-factored repaired primal-dual gap bound with linear coefficient
$\|c\| + 2 \|Q\| \|x^*\|$. -/
theorem primalDualGap_le_norm_mul_of_isKKTPoint {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    {y₀ yStar : EuclideanSpace ℝ (Fin m)} {lam mu : Fin n → ℝ} (hConv : M.IsConvex)
    (hKKT : M.IsKKTPoint xStar yStar lam mu) :
    M.primalDualGap x₀ y₀ ≤
      ‖M.Q‖ * ‖x₀ - xStar‖ ^ 2 + (‖M.c‖ + 2 * ‖M.Q‖ * ‖xStar‖) * ‖x₀ - xStar‖ +
        ‖M.b‖ * ‖y₀ - yStar‖ +
        |M.reducedCostContrib x₀ y₀ - M.reducedCostContrib xStar yStar| := by
  have hSharp := M.primalDualGap_le_of_isKKTPoint hConv hKKT (x₀ := x₀) (y₀ := y₀)
  have hVec : WithLp.toLp 2 (M.c.ofLp + (2 : ℝ) • (M.Q *ᵥ xStar.ofLp)) =
      M.c + (2 : ℝ) • WithLp.toLp 2 (M.Q *ᵥ xStar.ofLp) := by ext i; rfl
  have hNorm : ‖WithLp.toLp 2 (M.c.ofLp + (2 : ℝ) • (M.Q *ᵥ xStar.ofLp))‖ ≤
      ‖M.c‖ + 2 * ‖M.Q‖ * ‖xStar‖ := by
    rw [hVec, mul_assoc]
    have h1 := norm_add_le M.c ((2 : ℝ) • WithLp.toLp 2 (M.Q *ᵥ xStar.ofLp))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have h2 : ‖WithLp.toLp 2 (M.Q *ᵥ xStar.ofLp)‖ ≤ ‖M.Q‖ * ‖xStar‖ :=
      Matrix.l2_opNorm_mulVec M.Q xStar
    linarith
  linarith [mul_le_mul_of_nonneg_right hNorm (norm_nonneg (x₀ - xStar))]

/-- When $Q x^* = 0$, the literal linear term $\|c\| \cdot \|x_0 - x^*\|$ holds. -/
theorem primalDualGap_le_literal_of_mulVec_eq_zero {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    {y₀ yStar : EuclideanSpace ℝ (Fin m)} {lam mu : Fin n → ℝ} (hConv : M.IsConvex)
    (hKKT : M.IsKKTPoint xStar yStar lam mu) (hKer : M.Q *ᵥ xStar.ofLp = 0) :
    M.primalDualGap x₀ y₀ ≤
      ‖M.Q‖ * ‖x₀ - xStar‖ ^ 2 + ‖M.c‖ * ‖x₀ - xStar‖ + ‖M.b‖ * ‖y₀ - yStar‖ +
        |M.reducedCostContrib x₀ y₀ - M.reducedCostContrib xStar yStar| := by
  have hSharp := M.primalDualGap_le_of_isKKTPoint hConv hKKT (x₀ := x₀) (y₀ := y₀)
  have hEq : WithLp.toLp 2 (M.c.ofLp + (2 : ℝ) • (M.Q *ᵥ xStar.ofLp)) = M.c := by
    rw [hKer, smul_zero, add_zero]
  simpa [hEq] using hSharp

/-- Repaired upper bound on the relative primal-dual gap $\widehat{r}_{\mathrm{gap}}(x_0, y_0)$
when the normalization denominator $\varepsilon + \max(P(x_0), D(x_0, y_0))$ is positive. -/
theorem relPrimalDualGap_le_of_isKKTPoint {ε : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    {y₀ yStar : EuclideanSpace ℝ (Fin m)} {lam mu : Fin n → ℝ} (hConv : M.IsConvex)
    (hKKT : M.IsKKTPoint xStar yStar lam mu)
    (hDen : 0 < ε + max (M.primalObj x₀) (M.surrogateDualObj x₀ y₀)) :
    M.relPrimalDualGap ε x₀ y₀ ≤
      (‖M.Q‖ * ‖x₀ - xStar‖ ^ 2 + (‖M.c‖ + 2 * ‖M.Q‖ * ‖xStar‖) * ‖x₀ - xStar‖ +
        ‖M.b‖ * ‖y₀ - yStar‖ +
        |M.reducedCostContrib x₀ y₀ - M.reducedCostContrib xStar yStar|) /
        (ε + max (M.primalObj x₀) (M.surrogateDualObj x₀ y₀)) := by
  rw [M.relPrimalDualGap_def]
  exact div_le_div_of_nonneg_right
    (M.primalDualGap_le_norm_mul_of_isKKTPoint hConv hKKT) hDen.le

end PrimalDualGapBounds

end QPInstance

/-! ### 5. Source Discrepancy Counterexamples and Joint Non-Vacuity Witness -/

private lemma posDef_one {n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  simp only [star_trivial, Matrix.one_mulVec, dotProduct]
  exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (x k))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- Concrete strictly convex `Fin 2` box-and-inequality QP showing that `literalConstraintsViol`
vanishes at an infeasible point yet is nonzero at a strictly feasible KKT optimum. -/
theorem exists_literalConstraintsViol_counterexample_fin2 :
    ∃ (M : QPInstance 2 2) (xInfeas xOpt : EuclideanSpace ℝ (Fin 2)),
      M.IsConvex ∧ M.Q.PosDef ∧ M.isIneq = (fun _ ↦ true) ∧
      ¬ M.SatisfiesLinearConstraints xInfeas ∧ M.literalConstraintsViol xInfeas = 0 ∧
      (∃ (yOpt : EuclideanSpace ℝ (Fin 2)) (lam mu : Fin 2 → ℝ),
        M.IsKKTPoint xOpt yOpt lam mu) ∧ M.literalConstraintsViol xOpt ≠ 0 := by
  let M : QPInstance 2 2 :=
    QPInstance.mkStandardBoxQP 1 1 !₂[1, 1] !₂[-2, -2] (fun _ ↦ 0) (fun _ ↦ 3)
  let xInfeas : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let xOpt : EuclideanSpace ℝ (Fin 2) := !₂[2, 2]
  have hQ : M.Q.PosDef := by rw [show M.Q = 1 by simp [M]]; exact posDef_one
  have hConv : M.IsConvex :=
    M.isConvex_iff.mpr ⟨hQ.posSemidef, M.isWellFormed_iff.mpr fun _ _ _ ↦ by norm_num [M]⟩
  refine ⟨M, xInfeas, xOpt, hConv, hQ, by ext j; simp [M], ?_, ?_, ⟨0, 0, 0, ?_⟩, ?_⟩
  · rw [M.satisfiesLinearConstraints_iff]; intro h
    have h0 := h 0; simp [M, xInfeas] at h0; linarith
  · ext j; fin_cases j <;> simp [M, xInfeas, NeuralNetwork.relu_def]
  · rw [M.isKKTPoint_iff, M.isPrimalFeasible_iff, M.inPrimalBox_iff,
      M.satisfiesLinearConstraints_iff, M.isDualVarFeasible_iff]
    refine ⟨⟨⟨fun i _ ↦ by fin_cases i <;> norm_num [M, xOpt],
      fun i _ ↦ by fin_cases i <;> norm_num [M, xOpt]⟩,
      fun j ↦ by fin_cases j <;> simp [M, xOpt]⟩,
      ⟨fun _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ h ↦ by simp [M] at h,
        fun _ ↦ le_rfl, fun _ h ↦ by simp [M] at h⟩,
      by ext i; fin_cases i <;> simp [M, xOpt], by simp⟩
  · intro hZero; have h0 := congr_fun hZero 0
    simp [M, xOpt, NeuralNetwork.relu_def] at h0; linarith

/-- Concrete strictly convex `Fin 2` equality-constrained QP showing that both `primalDualGap` and
`relPrimalDualGap` strictly exceed the literal bound omitting $2 Q x^*$. -/
theorem exists_primalDualGap_literal_bound_counterexample_fin2 :
    ∃ (M : QPInstance 2 2) (xStar x₀ : EuclideanSpace ℝ (Fin 2))
      (yStar y₀ : EuclideanSpace ℝ (Fin 2)) (ε : ℝ),
      M.IsConvex ∧ M.Q.PosDef ∧ M.IsKKTPoint xStar yStar 0 0 ∧ 0 < ε ∧
      0 < ε + max (M.primalObj x₀) (M.surrogateDualObj x₀ y₀) ∧
      ‖M.Q‖ * ‖x₀ - xStar‖ ^ 2 + ‖M.c‖ * ‖x₀ - xStar‖ + ‖M.b‖ * ‖y₀ - yStar‖ +
        |M.reducedCostContrib x₀ y₀ - M.reducedCostContrib xStar yStar| <
        M.primalDualGap x₀ y₀ ∧
      ‖M.Q‖ * ‖x₀ - xStar‖ ^ 2 + ‖M.c‖ * ‖x₀ - xStar‖ + ‖M.b‖ * ‖y₀ - yStar‖ +
        |M.reducedCostContrib x₀ y₀ - M.reducedCostContrib xStar yStar| <
        M.relPrimalDualGap ε x₀ y₀ := by
  let M : QPInstance 2 2 := QPInstance.mkEqQP 1 1 !₂[1, 0] 0
  let xStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; let yStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[5 / 4, 0]; let y₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hQ : M.Q.PosDef := by rw [show M.Q = 1 by simp [M]]; exact posDef_one
  have hConv : M.IsConvex :=
    M.isConvex_iff.mpr ⟨hQ.posSemidef, M.isWellFormed_iff.mpr fun _ h _ ↦ by simp [M] at h⟩
  have hKKT : M.IsKKTPoint xStar yStar 0 0 := by
    rw [M.isKKTPoint_iff, M.isPrimalFeasible_iff, M.inPrimalBox_iff,
      M.satisfiesLinearConstraints_iff, M.isDualVarFeasible_iff]
    refine ⟨⟨⟨fun _ h ↦ by simp [M] at h, fun _ h ↦ by simp [M] at h⟩,
      fun j ↦ by fin_cases j <;> simp [M, xStar]⟩,
      ⟨fun _ h ↦ by simp [M] at h, fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ ↦ le_rfl, fun _ _ ↦ rfl⟩,
      by ext i; fin_cases i <;> simp [M, xStar, yStar], by simp [M, xStar, yStar]⟩
  have hPrimal : M.primalObj x₀ = 25 / 32 := by
    rw [M.primalObj_eq_inner]; simp [M, x₀, Fin.sum_univ_two, dotProduct]; norm_num
  have hDual : M.surrogateDualObj x₀ y₀ = 7 / 32 := by
    rw [M.surrogateDualObj_def]; simp [M, x₀, y₀, Fin.sum_univ_two, dotProduct]; norm_num
  have hRCC0 : M.reducedCostContrib x₀ y₀ = 0 := by simp [M.reducedCostContrib_def, M]
  have hRCCStar : M.reducedCostContrib xStar yStar = 0 := by simp [M.reducedCostContrib_def, M]
  have hGap : M.primalDualGap x₀ y₀ = 9 / 16 := by
    rw [M.primalDualGap_def, hPrimal, hDual, hRCC0]; norm_num
  have hRelGap : M.relPrimalDualGap (1 / 4) x₀ y₀ = 6 / 11 := by
    rw [M.relPrimalDualGap_def, hGap, hPrimal, hDual]; norm_num
  have hNormXSq : ‖x₀ - xStar‖ ^ 2 = 1 / 16 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [x₀, xStar, Fin.sum_univ_two]; norm_num
  have hQNorm : ‖M.Q‖ ≤ 1 := by rw [show M.Q = 1 by simp [M]]; exact Matrix.l2_opNorm_one_le
  have hRHSLe : ‖M.Q‖ * ‖x₀ - xStar‖ ^ 2 + ‖M.c‖ * ‖x₀ - xStar‖ + ‖M.b‖ * ‖y₀ - yStar‖ +
      |M.reducedCostContrib x₀ y₀ - M.reducedCostContrib xStar yStar| ≤ 1 / 16 := by
    have hc0 : ‖M.c‖ = 0 := by simp [M]
    have hy0 : ‖y₀ - yStar‖ = 0 := by simp [y₀, yStar]
    rw [hNormXSq, hc0, hy0, hRCC0, hRCCStar]; linarith
  refine ⟨M, xStar, x₀, yStar, y₀, 1 / 4, hConv, hQ, hKKT, by norm_num,
    by rw [hPrimal, hDual]; norm_num, by linarith, by linarith⟩

/-- Non-degenerate `Fin 2` box-and-inequality QP witness with strictly positive active linear
inequality and box-bound multipliers jointly satisfying `IsKKTPoint`, all three positive
normalization-denominator guards, `unsupervisedKKTLoss = 0`, and global primal optimality. -/
theorem exists_boxIneq_qp_kkt_witness_fin2 :
    ∃ (M : QPInstance 2 2) (xStar yStar : EuclideanSpace ℝ (Fin 2)) (lam mu : Fin 2 → ℝ) (ε : ℝ),
      M.IsConvex ∧ M.Q.PosDef ∧ M.b ≠ 0 ∧ 0 < yStar 0 ∧ 0 < lam 1 ∧
      M.IsKKTPoint xStar yStar lam mu ∧ 0 < max ‖M.b.ofLp‖ ‖M.A *ᵥ xStar.ofLp‖ ∧ 0 < ε ∧
      0 < ε + max (M.primalObj xStar) (M.surrogateDualObj xStar yStar) ∧
      M.unsupervisedKKTLoss ε xStar yStar = 0 ∧ M.IsPrimalOptimal xStar := by
  let M : QPInstance 2 2 :=
    QPInstance.mkStandardBoxQP 1 1 !₂[2, 0] !₂[0, 2] (fun _ ↦ 1) (fun _ ↦ 3)
  let xStar : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]; let yStar : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
  let lam : Fin 2 → ℝ := ![0, 3]
  have hQ : M.Q.PosDef := by rw [show M.Q = 1 by simp [M]]; exact posDef_one
  have hConv : M.IsConvex :=
    M.isConvex_iff.mpr ⟨hQ.posSemidef, M.isWellFormed_iff.mpr fun _ _ _ ↦ by norm_num [M]⟩
  have hKKT : M.IsKKTPoint xStar yStar lam 0 := by
    rw [M.isKKTPoint_iff, M.isPrimalFeasible_iff, M.inPrimalBox_iff,
      M.satisfiesLinearConstraints_iff, M.isDualVarFeasible_iff]
    refine ⟨⟨⟨fun i _ ↦ by fin_cases i <;> norm_num [M, xStar],
      fun i _ ↦ by fin_cases i <;> norm_num [M, xStar]⟩,
      fun j ↦ by fin_cases j <;> simp [M, xStar]⟩,
      ⟨fun j _ ↦ by fin_cases j <;> norm_num [yStar],
        fun i ↦ by fin_cases i <;> norm_num [lam], fun _ h ↦ by simp [M] at h,
        fun _ ↦ le_rfl, fun _ h ↦ by simp [M] at h⟩,
      by ext i; fin_cases i <;> simp [M, xStar, yStar, lam]; norm_num,
      by simp [M, xStar, yStar, lam, Fin.sum_univ_two, dotProduct]⟩
  have hbNe : M.b ≠ 0 := by
    intro h0; have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [M] at h
  have hDenP : 0 < max ‖M.b.ofLp‖ ‖M.A *ᵥ xStar.ofLp‖ := by
    have hb2 : (2 : ℝ) ≤ ‖M.b.ofLp‖ := by simpa [M] using (norm_le_pi_norm M.b.ofLp 0)
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_trans hb2 (le_max_left _ _))
  have hPrimal : M.primalObj xStar = 9 / 2 := by
    rw [M.primalObj_eq_inner]; simp [M, xStar, Fin.sum_univ_two, dotProduct]; norm_num
  have hDenG : 0 < 1 + max (M.primalObj xStar) (M.surrogateDualObj xStar yStar) := by
    linarith [show (9 / 2 : ℝ) ≤ max (M.primalObj xStar) (M.surrogateDualObj xStar yStar) from
      hPrimal ▸ le_max_left _ _]
  refine ⟨M, xStar, yStar, lam, 0, 1, hConv, hQ, hbNe, by simp [yStar], by simp [lam], hKKT,
    hDenP, by norm_num, hDenG, M.unsupervisedKKTLoss_eq_zero_of_isKKTPoint 1 hKKT,
    M.isPrimalOptimal_of_isKKTPoint hQ.posSemidef hKKT⟩

/-- Concrete strictly convex `Fin 2` equality-constrained QP counterexample showing that the
literal Equation (3) expression $x^\top Q x + c^\top y - y^\top b - \lambda^\top l + \mu^\top u$
(`iclr2025_conference.tex` line 401, with $c^\top y$ in place of $c^\top x$) is nonzero even at an
exact KKT optimal point `(xStar, yStar)` where the true `primalDualGap` vanishes. -/
theorem exists_literalEq3Gap_counterexample_fin2 :
    ∃ (M : QPInstance 2 2) (xStar yStar : EuclideanSpace ℝ (Fin 2)),
      M.IsConvex ∧ M.Q.PosDef ∧ M.IsKKTPoint xStar yStar 0 0 ∧
      M.primalDualGap xStar yStar = 0 ∧
      xStar.ofLp ⬝ᵥ (M.Q *ᵥ xStar.ofLp) + M.c.ofLp ⬝ᵥ yStar.ofLp - yStar.ofLp ⬝ᵥ M.b.ofLp -
        (0 : Fin 2 → ℝ) ⬝ᵥ M.l + (0 : Fin 2 → ℝ) ⬝ᵥ M.u ≠ 0 := by
  let M : QPInstance 2 2 := QPInstance.mkEqQP 1 1 !₂[-1, 0] !₂[2, 0]
  let xStar : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
  let yStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hQ : M.Q.PosDef := by rw [show M.Q = 1 by simp [M]]; exact posDef_one
  have hConv : M.IsConvex :=
    M.isConvex_iff.mpr ⟨hQ.posSemidef, M.isWellFormed_iff.mpr fun _ h _ ↦ by simp [M] at h⟩
  have hKKT : M.IsKKTPoint xStar yStar 0 0 := by
    rw [M.isKKTPoint_iff, M.isPrimalFeasible_iff, M.inPrimalBox_iff,
      M.satisfiesLinearConstraints_iff, M.isDualVarFeasible_iff]
    refine ⟨⟨⟨fun _ h ↦ by simp [M] at h, fun _ h ↦ by simp [M] at h⟩,
      fun j ↦ by fin_cases j <;> simp [M, xStar]⟩,
      ⟨fun _ h ↦ by simp [M] at h, fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ ↦ le_rfl,
        fun _ _ ↦ rfl⟩,
      by
        ext i; fin_cases i
        · simp [M, xStar, yStar]; norm_num
        · simp [M, xStar, yStar],
      by simp [M, xStar, yStar]⟩
  have hLitNe : xStar.ofLp ⬝ᵥ (M.Q *ᵥ xStar.ofLp) + M.c.ofLp ⬝ᵥ yStar.ofLp -
      yStar.ofLp ⬝ᵥ M.b.ofLp - (0 : Fin 2 → ℝ) ⬝ᵥ M.l + (0 : Fin 2 → ℝ) ⬝ᵥ M.u ≠ 0 := by
    simp [M, xStar, yStar, Fin.sum_univ_two, dotProduct]
    norm_num
  exact ⟨M, xStar, yStar, hConv, hQ, hKKT, M.primalDualGap_eq_zero_of_isKKTPoint hKKT, hLitNe⟩

end Papers.arxiv_2412_01051
