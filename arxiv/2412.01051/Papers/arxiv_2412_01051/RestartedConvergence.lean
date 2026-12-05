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

public import PaperLib.Optimization.FirstOrder.RestartedPDHG
public import Papers.arxiv_2412_01051.ProjectionAndAlignment
public import Mathlib.Analysis.Asymptotics.Defs

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Restarted Accelerated PDHG Convergence and Unrolled Complexity for Equality-Constrained QPs

KKT-to-saddle-point bridge for equality-constrained convex quadratic programs (`QPInstance.mkEqQP`),
linear convergence and logarithmic restart complexity of restarted accelerated PDHG, and the
restarted unrolled primal-dual network architecture `RestartedAPDHGNet` achieving $\epsilon$-KKT
accuracy with $\mathcal{O}(\log(1/\epsilon))$ neurons and parameters for `arXiv:2412.01051v1`
(*An Efficient Unsupervised Framework for Convex Quadratic Programs via Deep Unrolling*,
`iclr2025_conference.tex`, `PDQP.tex`, `PDQP-Net.tex`), proved under standard Lean axioms.

## Main declarations

- Joint primal-dual embedding and equality-constrained KKT bridge: `toJointLP`, `eqQPKKTSet`,
  `QPInstance.mkEqQP_isConvex`, `mkEqQP_isKKTPoint_iff_mem_qpEqSaddleSet`,
  `mkEqQP_exists_isKKTPoint_iff`, `mem_eqQPKKTSet_iff_mem_qpEqSaddleSet`, `eqQPKKTSet_mkEqQP_eq`.
- Restarted accelerated PDHG linear convergence on `QPInstance.mkEqQP`:
  `mkEqQP_restartedAPDHG_linear_convergence`, `infDist_restartedAPDHG_mkEqQP_le_of_eps`.
- Restarted unrolled network architecture and exact alignment: `APDHGNetLayerParams`,
  `APDHGNetState`, `apdhgNetLayerStep`, `RestartedAPDHGNet`, `RestartedAPDHGNet.embedPrimal`,
  `RestartedAPDHGNet.embedDual`, `RestartedAPDHGNet.decodePrimal`, `RestartedAPDHGNet.decodeDual`,
  `RestartedAPDHGNet.epochStateSeq`, `RestartedAPDHGNet.epochOut`, `RestartedAPDHGNet.outerSeq`,
  `RestartedAPDHGNet.eval`, `RestartedAPDHGNet.neuronCount`, `RestartedAPDHGNet.paramCount`,
  `apdhgAlignedLayerParams`, `mkRestartedAPDHGNet`, `apdhgStateToNetState`,
  `apdhgNetLayerStep_mkEqQP_aligned`, `mkRestartedAPDHGNet_epochStateSeq_eq`,
  `mkRestartedAPDHGNet_epochOut_eq`, `mkRestartedAPDHGNet_outerSeq_eq`, `restartedAPDHGNet_eval_eq`.
- Linear convergence and $\mathcal{O}(\log(1/\epsilon))$ complexity of `RestartedAPDHGNet`:
  `restartedAPDHGNet_linear_convergence`, `restartCount`,
  `restartedAPDHGNet_eps_accuracy_and_log_complexity`.
- Concrete `Fin 2` witnesses and step-schedule discrepancy: `apdhgSchedule`,
  `exists_mkEqQP_restarted_convergence_witness_fin2`, `exists_pdqpStep_ne_apdhgInnerStep_fin2`.

## Source correspondence

From `{iclr2025_conference.tex,PDQP.tex,PDQP-Net.tex}`:
- Appendix B (`\label{the:luhaihao}`, lines 1297–1350, citing Lu and Yang 2024 / Applegate,
  Hinder, Lu, and Lubin 2022): `mkEqQP_restartedAPDHG_linear_convergence` and
  `infDist_restartedAPDHG_mkEqQP_le_of_eps`.
- Section 3.1 (`\label{sec:pdqpnet}`, Proposition 3.2 `\label{prop:con}`, Remark 3.1,
  lines 319–330) and Appendix B (lines 1270–1379): `RestartedAPDHGNet`, `mkRestartedAPDHGNet`,
  `restartedAPDHGNet_eval_eq`, `restartedAPDHGNet_linear_convergence`, and
  `restartedAPDHGNet_eps_accuracy_and_log_complexity`.

## Formalization Notes

1. Appendix B (`\label{the:luhaihao}`, lines 1297–1321) invokes the restarted accelerated PDHG
   method of Lu and Yang (2024) for equality-constrained QPs, which updates $y^{k+1}$ first from
   $x^k + \theta_k(x^k - x^{k-1})$, averages with the reciprocal weight $\beta_k^{-1} = 2/(k+2)$,
   updates $x^{k+1}$ using $y^{k+1}$, and restarts from $(\bar{x}^K, \bar{y}^K)$ every $K$ inner
   steps. By contrast, Algorithm 1 and Algorithm 2
   update $x^{k+1}$ first using $y^k$, apply $(1 - \beta^k)\bar{x}^k + \beta^k x^k$ with
   un-inverted $\beta^k = (k+2)/2 > 1$ for $k \ge 1$, and omit outer restarts
   (`exists_pdqpStep_ne_apdhgInnerStep_fin2`).
-/

public section

namespace Papers.arxiv_2412_01051

open Matrix Set
open scoped BigOperators InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Joint Primal-Dual Space Embedding and Equality-Constrained QP KKT Bridge -/

section JointEmbeddingAndKKT

/-- Embeds a primal-dual pair $(x, y) \in \mathbb{R}^n \times \mathbb{R}^m$ into the joint
Euclidean product Hilbert space `WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))`.
-/
def toJointLP {n m : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  WithLp.toLp 2 (x, y)

theorem toJointLP_def {n m : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    toJointLP x y = WithLp.toLp 2 (x, y) := by rfl
@[simp, grind =] lemma toJointLP_fst {n m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : (toJointLP x y).fst = x := by rfl
@[simp, grind =] lemma toJointLP_snd {n m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : (toJointLP x y).snd = y := by rfl
@[simp, grind =] lemma toJointLP_zero {n m : ℕ} :
    toJointLP (0 : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin m)) = 0 := by rfl

@[simp, grind =]
lemma toJointLP_fst_snd {n m : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    toJointLP z.fst z.snd = z := by
  apply (WithLp.equiv 2 _).injective
  rfl

/-- Squared Euclidean norm identity $\| (x, y) \|_2^2 = \|x\|_2^2 + \|y\|_2^2$ on `toJointLP`. -/
@[simp, grind =]
theorem norm_toJointLP_sq {n m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖toJointLP x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- Set of primal-dual KKT points $(x, y)$ in the joint Hilbert space
`WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))` for a `QPInstance`. -/
def eqQPKKTSet {n m : ℕ} (M : QPInstance n m) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :=
  {z | ∃ lam mu, M.IsKKTPoint z.fst z.snd lam mu}

theorem eqQPKKTSet_def {n m : ℕ} (M : QPInstance n m) :
    eqQPKKTSet M = {z | ∃ lam mu, M.IsKKTPoint z.fst z.snd lam mu} := by rfl

@[simp, grind =]
theorem mem_eqQPKKTSet_iff {n m : ℕ} {M : QPInstance n m}
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))} :
    z ∈ eqQPKKTSet M ↔ ∃ lam mu, M.IsKKTPoint z.fst z.snd lam mu := by rfl

/-- Any equality-constrained QP `QPInstance.mkEqQP Q A b c` with `Q.PosSemidef` is convex. -/
theorem QPInstance.mkEqQP_isConvex {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) :
    (QPInstance.mkEqQP Q A b c).IsConvex := by
  rw [QPInstance.isConvex_iff, QPInstance.mkEqQP_Q, QPInstance.isWellFormed_iff]
  refine ⟨hQ, fun i hL _ ↦ ?_⟩
  simp at hL

/-- Under `Q.PosSemidef`, $(x, y, 0, 0)$ is a KKT point of `QPInstance.mkEqQP Q A b c` if and
only if `(x, y)` lies in the equality-constrained saddle set `Optimization.qpEqSaddleSet Q c A b`.
-/
theorem mkEqQP_isKKTPoint_iff_mem_qpEqSaddleSet {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    (QPInstance.mkEqQP Q A b c).IsKKTPoint x y 0 0 ↔
      toJointLP x y ∈ Optimization.qpEqSaddleSet Q c A b := by
  rw [Optimization.mem_qpEqSaddleSet_iff, Optimization.isQPEqSaddlePoint_iff hQ,
    QPInstance.isKKTPoint_iff]
  simp only [QPInstance.mkEqQP_Q, QPInstance.mkEqQP_A, QPInstance.mkEqQP_b, QPInstance.mkEqQP_c,
    QPInstance.mkEqQP_l, QPInstance.mkEqQP_u, QPInstance.mkEqQP_hasLower,
    QPInstance.mkEqQP_hasUpper, QPInstance.isPrimalFeasible_iff, QPInstance.inPrimalBox_iff,
    QPInstance.satisfiesLinearConstraints_iff, QPInstance.isDualVarFeasible_iff,
    QPInstance.mkEqQP_isIneq, Bool.false_eq_true, IsEmpty.forall_iff, true_and, ite_false,
    Pi.zero_apply, le_refl, implies_true, and_self, sub_zero, add_zero, zero_dotProduct,
    toJointLP_fst, toJointLP_snd]
  constructor
  · rintro ⟨hAx, hStat, _⟩
    exact ⟨funext hAx, hStat⟩
  · rintro ⟨hAx, hStat⟩
    refine ⟨fun j ↦ congr_fun hAx j, hStat, ?_⟩
    rw [hAx, sub_self, dotProduct_zero]

/-- Under `Q.PosSemidef`, `(x, y)` admits KKT bound multipliers `(lam, mu)` for
`QPInstance.mkEqQP Q A b c` if and only if `(x, y)` lies in `Optimization.qpEqSaddleSet Q c A b`.
-/
theorem mkEqQP_exists_isKKTPoint_iff {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    (∃ lam mu, (QPInstance.mkEqQP Q A b c).IsKKTPoint x y lam mu) ↔
      toJointLP x y ∈ Optimization.qpEqSaddleSet Q c A b := by
  rw [← mkEqQP_isKKTPoint_iff_mem_qpEqSaddleSet hQ A b c x y]
  constructor
  · rintro ⟨lam, mu, hKKT⟩
    have hparts := (QPInstance.isKKTPoint_iff _ _ _).mp hKKT
    have hlam : lam = 0 := funext fun i ↦ hparts.2.1.2.2.1 i (by simp)
    have hmu : mu = 0 := funext fun i ↦ hparts.2.1.2.2.2.2 i (by simp)
    rwa [hlam, hmu] at hKKT
  · intro hKKT
    exact ⟨0, 0, hKKT⟩

/-- Membership equivalence between `eqQPKKTSet (QPInstance.mkEqQP Q A b c)` and
`Optimization.qpEqSaddleSet Q c A b` when `Q` is positive semidefinite. -/
theorem mem_eqQPKKTSet_iff_mem_qpEqSaddleSet {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n))
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    z ∈ eqQPKKTSet (QPInstance.mkEqQP Q A b c) ↔ z ∈ Optimization.qpEqSaddleSet Q c A b := by
  rw [mem_eqQPKKTSet_iff, mkEqQP_exists_isKKTPoint_iff hQ A b c z.fst z.snd, toJointLP_fst_snd]

/-- Set equality `eqQPKKTSet (QPInstance.mkEqQP Q A b c) = Optimization.qpEqSaddleSet Q c A b`
under `Q.PosSemidef`. -/
theorem eqQPKKTSet_mkEqQP_eq {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) :
    eqQPKKTSet (QPInstance.mkEqQP Q A b c) = Optimization.qpEqSaddleSet Q c A b := by
  ext z
  exact mem_eqQPKKTSet_iff_mem_qpEqSaddleSet hQ A b c z

end JointEmbeddingAndKKT

/-! ### 2. Restarted Accelerated PDHG Linear Convergence on Equality-Constrained QPs -/

section RestartedConvergenceOnEqQP

/-- Simultaneous ball containment and linear convergence rate $\exp(-r)$ of restarted accelerated
PDHG (`Optimization.restartedAPDHG`) toward the KKT solution set `eqQPKKTSet` of
`QPInstance.mkEqQP Q A b c` under local quadratic growth of the proximal-smoothed duality gap. -/
theorem mkEqQP_restartedAPDHG_linear_convergence {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)}
    (hKKT : (eqQPKKTSet (QPInstance.mkEqQP Q A b c)).Nonempty)
    (hA : 0 < ‖A‖) {K : ℕ} (hK_pos : 1 ≤ K) {ξ α : ℝ}
    {z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hGrowth : Optimization.HasSmoothedGapQuadGrowth Q c A b ξ α
      (Metric.closedBall z₀
        ((3 / (1 - Real.exp (-1))) *
          Metric.infDist z₀ (eqQPKKTSet (QPInstance.mkEqQP Q A b c)))))
    (hK : max (32 * Real.exp 1 ^ 2 * ‖Q‖ / α)
      (max (32 * Real.exp 1 ^ 2 * ‖A‖ / α)
        (max (64 * ‖Q‖ / ξ) (max (64 * ‖A‖ / ξ) (‖Q‖ / ‖A‖)))) ≤ (K : ℝ))
    (r : ℕ) :
    let M := QPInstance.mkEqQP Q A b c
    ‖Optimization.restartedAPDHG M.Q M.c M.A M.b K z₀ r - z₀‖ ≤
        (3 / (1 - Real.exp (-1))) * Metric.infDist z₀ (eqQPKKTSet M) ∧
      Metric.infDist (Optimization.restartedAPDHG M.Q M.c M.A M.b K z₀ r) (eqQPKKTSet M) ≤
        Real.exp (-(r : ℝ)) * Metric.infDist z₀ (eqQPKKTSet M) := by
  have heq := eqQPKKTSet_mkEqQP_eq hQ A b c
  dsimp only
  rw [QPInstance.mkEqQP_Q, QPInstance.mkEqQP_c, QPInstance.mkEqQP_A, QPInstance.mkEqQP_b, heq]
  rw [heq] at hKKT hGrowth
  exact Optimization.restartedAPDHG_linear_convergence hQ hKKT hA hK_pos hGrowth hK r

/-- Logarithmic outer restart complexity bound on `QPInstance.mkEqQP Q A b c`: for any target
accuracy $0 < \epsilon$, $\lceil \log(\mathrm{dist}(z_0, Z^*) / \epsilon) \rceil$ restarts suffice
to reach $\mathrm{dist}(z_r, Z^*) \le \epsilon$. -/
theorem infDist_restartedAPDHG_mkEqQP_le_of_eps {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)}
    (hKKT : (eqQPKKTSet (QPInstance.mkEqQP Q A b c)).Nonempty)
    (hA : 0 < ‖A‖) {K : ℕ} (hK_pos : 1 ≤ K) {ξ α : ℝ}
    {z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hGrowth : Optimization.HasSmoothedGapQuadGrowth Q c A b ξ α
      (Metric.closedBall z₀
        ((3 / (1 - Real.exp (-1))) *
          Metric.infDist z₀ (eqQPKKTSet (QPInstance.mkEqQP Q A b c)))))
    (hK : max (32 * Real.exp 1 ^ 2 * ‖Q‖ / α)
      (max (32 * Real.exp 1 ^ 2 * ‖A‖ / α)
        (max (64 * ‖Q‖ / ξ) (max (64 * ‖A‖ / ξ) (‖Q‖ / ‖A‖)))) ≤ (K : ℝ))
    {ε : ℝ} (hε : 0 < ε) {r : ℕ}
    (hr : Nat.ceil (Real.log
      (Metric.infDist z₀ (eqQPKKTSet (QPInstance.mkEqQP Q A b c)) / ε)) ≤ r) :
    let M := QPInstance.mkEqQP Q A b c
    Metric.infDist (Optimization.restartedAPDHG M.Q M.c M.A M.b K z₀ r) (eqQPKKTSet M) ≤ ε := by
  have heq := eqQPKKTSet_mkEqQP_eq hQ A b c
  dsimp only
  rw [QPInstance.mkEqQP_Q, QPInstance.mkEqQP_c, QPInstance.mkEqQP_A, QPInstance.mkEqQP_b, heq]
  rw [heq] at hKKT hGrowth hr
  exact Optimization.infDist_restartedAPDHG_le_of_eps hQ hKKT hA hK_pos hGrowth hK hε hr

end RestartedConvergenceOnEqQP

/-! ### 3. Restarted Unrolled Network Architecture and Trajectory Alignment -/

/-- Learnable parameters of a single channel-expanded accelerated PDHG unrolled layer with
channel widths $(d_x, d_y)$. -/
@[ext]
structure APDHGNetLayerParams (dx dy : ℕ) where
  /-- Ergodic averaging weight $w_k \in \mathbb{R}$. -/ w : ℝ
  /-- Primal step size $\eta_k \in \mathbb{R}$. -/ eta : ℝ
  /-- Primal extrapolation coefficient $\theta_k \in \mathbb{R}$. -/ theta : ℝ
  /-- Dual step size $\tau_k \in \mathbb{R}$. -/ tau : ℝ
  /-- Primal channel-mixing weight $W_{\bar{x}}^k$. -/ wXBar : Matrix (Fin dx) (Fin dx) ℝ
  /-- Dual-to-primal channel-mixing weight $W_y^k$. -/ wY : Matrix (Fin dy) (Fin dx) ℝ
  /-- Primal-to-dual channel-mixing weight $W_\theta^k$. -/ wTheta : Matrix (Fin dx) (Fin dy) ℝ

/-- Channel-expanded hidden state $(X^k, X^{k-1}, \bar{X}^k, Y^k, \bar{Y}^k)$ inside an unrolled
accelerated PDHG epoch. -/
@[ext]
structure APDHGNetState (n m dx dy : ℕ) where
  /-- Current primal channel matrix $X^k \in \mathbb{R}^{n \times d_x}$. -/
  X : Matrix (Fin n) (Fin dx) ℝ
  /-- Previous primal channel matrix $X^{k-1} \in \mathbb{R}^{n \times d_x}$. -/
  XPrev : Matrix (Fin n) (Fin dx) ℝ
  /-- Ergodic primal average matrix $\bar{X}^k \in \mathbb{R}^{n \times d_x}$. -/
  XBar : Matrix (Fin n) (Fin dx) ℝ
  /-- Current dual channel matrix $Y^k \in \mathbb{R}^{m \times d_y}$. -/
  Y : Matrix (Fin m) (Fin dy) ℝ
  /-- Ergodic dual average matrix $\bar{Y}^k \in \mathbb{R}^{m \times d_y}$. -/
  YBar : Matrix (Fin m) (Fin dy) ℝ

/-- Single dual-first ReLU-projected channel-expanded accelerated PDHG layer step on `M`. -/
noncomputable def apdhgNetLayerStep {n m dx dy : ℕ} (M : QPInstance n m)
    (P : APDHGNetLayerParams dx dy) (S : APDHGNetState n m dx dy) :
    APDHGNetState n m dx dy :=
  let cOnes : Matrix (Fin n) (Fin dx) ℝ := Matrix.of fun i _ ↦ M.c i
  let bOnes : Matrix (Fin m) (Fin dy) ℝ := Matrix.of fun j _ ↦ M.b j
  let XExtrap := S.X + P.theta • (S.X - S.XPrev)
  let YNext := M.reluDualProjMat (S.Y + P.tau • (bOnes - M.A * XExtrap * P.wTheta))
  let XMd := (1 - P.w) • S.XBar + P.w • S.X
  let XNext := M.reluBoxProjMat
    (S.X - P.eta • (M.Q * XMd * P.wXBar + cOnes - M.Aᵀ * YNext * P.wY))
  let XBarNext := (1 - P.w) • S.XBar + P.w • XNext
  let YBarNext := (1 - P.w) • S.YBar + P.w • YNext
  { X := XNext, XPrev := S.X, XBar := XBarNext, Y := YNext, YBar := YBarNext }

theorem apdhgNetLayerStep_def {n m dx dy : ℕ} (M : QPInstance n m)
    (P : APDHGNetLayerParams dx dy) (S : APDHGNetState n m dx dy) :
    apdhgNetLayerStep M P S =
      let cOnes : Matrix (Fin n) (Fin dx) ℝ := Matrix.of fun i _ ↦ M.c i
      let bOnes : Matrix (Fin m) (Fin dy) ℝ := Matrix.of fun j _ ↦ M.b j
      let XExtrap := S.X + P.theta • (S.X - S.XPrev)
      let YNext := M.reluDualProjMat (S.Y + P.tau • (bOnes - M.A * XExtrap * P.wTheta))
      let XMd := (1 - P.w) • S.XBar + P.w • S.X
      let XNext := M.reluBoxProjMat
        (S.X - P.eta • (M.Q * XMd * P.wXBar + cOnes - M.Aᵀ * YNext * P.wY))
      let XBarNext := (1 - P.w) • S.XBar + P.w • XNext
      let YBarNext := (1 - P.w) • S.YBar + P.w • YNext
      { X := XNext, XPrev := S.X, XBar := XBarNext, Y := YNext, YBar := YBarNext } := by rfl

@[simp] lemma apdhgNetLayerStep_Y {n m dx dy : ℕ} (M : QPInstance n m)
    (P : APDHGNetLayerParams dx dy) (S : APDHGNetState n m dx dy) :
    (apdhgNetLayerStep M P S).Y =
      let XExtrap := S.X + P.theta • (S.X - S.XPrev)
      let bOnes : Matrix (Fin m) (Fin dy) ℝ := Matrix.of fun j _ ↦ M.b j
      M.reluDualProjMat (S.Y + P.tau • (bOnes - M.A * XExtrap * P.wTheta)) := by rfl

@[simp] lemma apdhgNetLayerStep_X {n m dx dy : ℕ} (M : QPInstance n m)
    (P : APDHGNetLayerParams dx dy) (S : APDHGNetState n m dx dy) :
    (apdhgNetLayerStep M P S).X =
      let XMd := (1 - P.w) • S.XBar + P.w • S.X
      let cOnes : Matrix (Fin n) (Fin dx) ℝ := Matrix.of fun i _ ↦ M.c i
      M.reluBoxProjMat
        (S.X - P.eta •
          (M.Q * XMd * P.wXBar + cOnes - M.Aᵀ * (apdhgNetLayerStep M P S).Y * P.wY)) := by
  rfl

@[simp] lemma apdhgNetLayerStep_XPrev {n m dx dy : ℕ} (M : QPInstance n m)
    (P : APDHGNetLayerParams dx dy) (S : APDHGNetState n m dx dy) :
    (apdhgNetLayerStep M P S).XPrev = S.X := by rfl
@[simp] lemma apdhgNetLayerStep_XBar {n m dx dy : ℕ} (M : QPInstance n m)
    (P : APDHGNetLayerParams dx dy) (S : APDHGNetState n m dx dy) :
    (apdhgNetLayerStep M P S).XBar =
      (1 - P.w) • S.XBar + P.w • (apdhgNetLayerStep M P S).X := by rfl
@[simp] lemma apdhgNetLayerStep_YBar {n m dx dy : ℕ} (M : QPInstance n m)
    (P : APDHGNetLayerParams dx dy) (S : APDHGNetState n m dx dy) :
    (apdhgNetLayerStep M P S).YBar =
      (1 - P.w) • S.YBar + P.w • (apdhgNetLayerStep M P S).Y := by rfl

/-- Restarted primal-dual unrolled network architecture comprising `N` outer epochs of `K`
channel-expanded accelerated PDHG layers with channel widths `(dx, dy)` and nodewise ReLU
encoder/decoder MLPs `(fx, fy, gx, gy)`. -/
structure RestartedAPDHGNet (dx dy K N : ℕ) where
  /-- Layer parameters at outer epoch `r` and inner step `k`. -/
  layers : Fin N → Fin K → APDHGNetLayerParams dx dy
  /-- Nodewise primal input embedding MLP $f_x$. -/ fx : NeuralNetwork.ANN
  /-- Input dimension compatibility of $f_x$. -/ hfx_in : fx.inDim = 1
  /-- Output dimension compatibility of $f_x$. -/ hfx_out : fx.outDim = dx
  /-- Nodewise dual input embedding MLP $f_y$. -/ fy : NeuralNetwork.ANN
  /-- Input dimension compatibility of $f_y$. -/ hfy_in : fy.inDim = 1
  /-- Output dimension compatibility of $f_y$. -/ hfy_out : fy.outDim = dy
  /-- Nodewise primal output decoding MLP $g_x$. -/ gx : NeuralNetwork.ANN
  /-- Input dimension compatibility of $g_x$. -/ hgx_in : gx.inDim = dx
  /-- Output dimension compatibility of $g_x$. -/ hgx_out : gx.outDim = 1
  /-- Nodewise dual output decoding MLP $g_y$. -/ gy : NeuralNetwork.ANN
  /-- Input dimension compatibility of $g_y$. -/ hgy_in : gy.inDim = dy
  /-- Output dimension compatibility of $g_y$. -/ hgy_out : gy.outDim = 1

namespace RestartedAPDHGNet

variable {dx dy K N n m : ℕ} (net : RestartedAPDHGNet dx dy K N)

/-- Nodewise primal input embedding $X^0 = f_x(x) \in \mathbb{R}^{n \times d_x}$ under ReLU. -/
noncomputable def embedPrimal (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin dx) ℝ :=
  Matrix.of fun i r ↦ net.fx.realizeAt NeuralNetwork.relu net.hfx_in net.hfx_out (fun _ ↦ x i) r

theorem embedPrimal_def (x : EuclideanSpace ℝ (Fin n)) : net.embedPrimal x =
    Matrix.of fun i r ↦
      net.fx.realizeAt NeuralNetwork.relu net.hfx_in net.hfx_out (fun _ ↦ x i) r := by rfl

@[simp, grind =] lemma embedPrimal_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (r : Fin dx) :
    net.embedPrimal x i r =
      net.fx.realizeAt NeuralNetwork.relu net.hfx_in net.hfx_out (fun _ ↦ x i) r := by rfl

/-- Nodewise dual input embedding $Y^0 = f_y(y) \in \mathbb{R}^{m \times d_y}$ under ReLU. -/
noncomputable def embedDual (y : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin dy) ℝ :=
  Matrix.of fun j s ↦ net.fy.realizeAt NeuralNetwork.relu net.hfy_in net.hfy_out (fun _ ↦ y j) s

theorem embedDual_def (y : EuclideanSpace ℝ (Fin m)) : net.embedDual y =
    Matrix.of fun j s ↦
      net.fy.realizeAt NeuralNetwork.relu net.hfy_in net.hfy_out (fun _ ↦ y j) s := by rfl

@[simp, grind =] lemma embedDual_apply (y : EuclideanSpace ℝ (Fin m)) (j : Fin m) (s : Fin dy) :
    net.embedDual y j s =
      net.fy.realizeAt NeuralNetwork.relu net.hfy_in net.hfy_out (fun _ ↦ y j) s := by rfl

/-- Nodewise primal output decoding $g_x(X) \in \mathbb{R}^n$ under ReLU. -/
noncomputable def decodePrimal (X : Matrix (Fin n) (Fin dx) ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    net.gx.realizeAt NeuralNetwork.relu net.hgx_in net.hgx_out (fun r ↦ X i r) 0

theorem decodePrimal_def (X : Matrix (Fin n) (Fin dx) ℝ) : net.decodePrimal X =
    WithLp.toLp 2 fun i ↦
      net.gx.realizeAt NeuralNetwork.relu net.hgx_in net.hgx_out (fun r ↦ X i r) 0 := by rfl

@[simp, grind =] lemma decodePrimal_apply (X : Matrix (Fin n) (Fin dx) ℝ) (i : Fin n) :
    net.decodePrimal X i =
      net.gx.realizeAt NeuralNetwork.relu net.hgx_in net.hgx_out (fun r ↦ X i r) 0 := by rfl

/-- Nodewise dual output decoding $g_y(Y) \in \mathbb{R}^m$ under ReLU. -/
noncomputable def decodeDual (Y : Matrix (Fin m) (Fin dy) ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦
    net.gy.realizeAt NeuralNetwork.relu net.hgy_in net.hgy_out (fun s ↦ Y j s) 0

theorem decodeDual_def (Y : Matrix (Fin m) (Fin dy) ℝ) : net.decodeDual Y =
    WithLp.toLp 2 fun j ↦
      net.gy.realizeAt NeuralNetwork.relu net.hgy_in net.hgy_out (fun s ↦ Y j s) 0 := by rfl

@[simp, grind =] lemma decodeDual_apply (Y : Matrix (Fin m) (Fin dy) ℝ) (j : Fin m) :
    net.decodeDual Y j =
      net.gy.realizeAt NeuralNetwork.relu net.hgy_in net.hgy_out (fun s ↦ Y j s) 0 := by rfl

/-- Inner hidden-state trajectory across `K` unrolled layers within one restart epoch starting
from primal-dual point `z` (stationary for `k ≥ K`). -/
noncomputable def epochStateSeq (M : QPInstance n m)
    (epochLayers : Fin K → APDHGNetLayerParams dx dy)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    ℕ → APDHGNetState n m dx dy
  | 0 =>
      let X₀ := net.embedPrimal z.fst
      let Y₀ := net.embedDual z.snd
      { X := X₀, XPrev := X₀, XBar := X₀, Y := Y₀, YBar := Y₀ }
  | k + 1 =>
      if hk : k < K then
        apdhgNetLayerStep M (epochLayers ⟨k, hk⟩) (epochStateSeq M epochLayers z k)
      else epochStateSeq M epochLayers z k

@[simp, grind =] lemma epochStateSeq_zero (M : QPInstance n m)
    (epochLayers : Fin K → APDHGNetLayerParams dx dy)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    net.epochStateSeq M epochLayers z 0 =
      { X := net.embedPrimal z.fst, XPrev := net.embedPrimal z.fst,
        XBar := net.embedPrimal z.fst, Y := net.embedDual z.snd,
        YBar := net.embedDual z.snd } := by rfl

theorem epochStateSeq_succ (M : QPInstance n m)
    (epochLayers : Fin K → APDHGNetLayerParams dx dy)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) (k : ℕ) :
    net.epochStateSeq M epochLayers z (k + 1) =
      if hk : k < K then
        apdhgNetLayerStep M (epochLayers ⟨k, hk⟩) (net.epochStateSeq M epochLayers z k)
      else net.epochStateSeq M epochLayers z k := by rfl

@[simp] lemma epochStateSeq_succ_of_lt (M : QPInstance n m)
    (epochLayers : Fin K → APDHGNetLayerParams dx dy)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    {k : ℕ} (hk : k < K) :
    net.epochStateSeq M epochLayers z (k + 1) =
      apdhgNetLayerStep M (epochLayers ⟨k, hk⟩) (net.epochStateSeq M epochLayers z k) := by
  rw [epochStateSeq_succ, dite_eq_left_of_eq_true (eq_true hk)]

@[simp] lemma epochStateSeq_succ_of_ge (M : QPInstance n m)
    (epochLayers : Fin K → APDHGNetLayerParams dx dy)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    {k : ℕ} (hk : K ≤ k) :
    net.epochStateSeq M epochLayers z (k + 1) = net.epochStateSeq M epochLayers z k := by
  rw [epochStateSeq_succ, dite_eq_right_of_eq_false (eq_false (not_lt.mpr hk))]

/-- Decoded primal-dual output `(decodePrimal XBar_K, decodeDual YBar_K)` of a single `K`-layer
epoch initialized at `z`. -/
noncomputable def epochOut (M : QPInstance n m)
    (epochLayers : Fin K → APDHGNetLayerParams dx dy)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  let SK := net.epochStateSeq M epochLayers z K
  toJointLP (net.decodePrimal SK.XBar) (net.decodeDual SK.YBar)

theorem epochOut_def (M : QPInstance n m)
    (epochLayers : Fin K → APDHGNetLayerParams dx dy)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    net.epochOut M epochLayers z =
      let SK := net.epochStateSeq M epochLayers z K
      toJointLP (net.decodePrimal SK.XBar) (net.decodeDual SK.YBar) := by rfl

/-- Outer restart trajectory across `N` epochs of `K` unrolled layers initialized at `z₀`
(stationary for `r ≥ N`). -/
noncomputable def outerSeq (M : QPInstance n m)
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
  | 0 => z₀
  | r + 1 =>
      if hr : r < N then net.epochOut M (net.layers ⟨r, hr⟩) (outerSeq M z₀ r)
      else outerSeq M z₀ r

@[simp, grind =] lemma outerSeq_zero (M : QPInstance n m)
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    net.outerSeq M z₀ 0 = z₀ := by rfl

theorem outerSeq_succ (M : QPInstance n m)
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) (r : ℕ) :
    net.outerSeq M z₀ (r + 1) =
      if hr : r < N then net.epochOut M (net.layers ⟨r, hr⟩) (net.outerSeq M z₀ r)
      else net.outerSeq M z₀ r := by rfl

@[simp] lemma outerSeq_succ_of_lt (M : QPInstance n m)
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    {r : ℕ} (hr : r < N) :
    net.outerSeq M z₀ (r + 1) = net.epochOut M (net.layers ⟨r, hr⟩) (net.outerSeq M z₀ r) := by
  rw [outerSeq_succ, dite_eq_left_of_eq_true (eq_true hr)]

@[simp] lemma outerSeq_succ_of_ge (M : QPInstance n m)
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    {r : ℕ} (hr : N ≤ r) :
    net.outerSeq M z₀ (r + 1) = net.outerSeq M z₀ r := by
  rw [outerSeq_succ, dite_eq_right_of_eq_false (eq_false (not_lt.mpr hr))]

/-- Final primal-dual prediction of `net` after `N` outer epochs of `K` unrolled layers
starting from `z₀`. -/
noncomputable def eval (M : QPInstance n m)
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  net.outerSeq M z₀ N

theorem eval_def (M : QPInstance n m)
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    net.eval M z₀ = net.outerSeq M z₀ N := by rfl

/-- Total neuron count of `net` instantiated on a QP of dimensions `(n, m)`. -/
def neuronCount (n m : ℕ) : ℕ :=
  n * net.fx.dims.sum + m * net.fy.dims.sum + N * K * (2 * n * dx + m * dy) +
    n * net.gx.dims.sum + m * net.gy.dims.sum

theorem neuronCount_def (n m : ℕ) : net.neuronCount n m =
    n * net.fx.dims.sum + m * net.fy.dims.sum + N * K * (2 * n * dx + m * dy) +
      n * net.gx.dims.sum + m * net.gy.dims.sum := by rfl

/-- Total problem-size-independent learnable parameter count of `net`. -/
def paramCount : ℕ :=
  net.fx.paramCount + net.fy.paramCount + net.gx.paramCount + net.gy.paramCount +
    N * K * (4 + dx * dx + dy * dx + dx * dy)

theorem paramCount_def : net.paramCount =
    net.fx.paramCount + net.fy.paramCount + net.gx.paramCount + net.gy.paramCount +
      N * K * (4 + dx * dx + dy * dx + dx * dy) := by rfl

end RestartedAPDHGNet

/-- Explicit 1-channel layer parameter assignment matching inner step `k` of accelerated PDHG
on `(Q, A)` over an epoch of length `K`. -/
noncomputable def apdhgAlignedLayerParams {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K k : ℕ) : APDHGNetLayerParams 1 1 where
  w := (Optimization.apdhgBeta k)⁻¹
  eta := Optimization.apdhgEta Q A K k
  theta := Optimization.apdhgTheta k
  tau := Optimization.apdhgTau A K k
  wXBar := 1
  wY := 1
  wTheta := 1

theorem apdhgAlignedLayerParams_def {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K k : ℕ) :
    apdhgAlignedLayerParams Q A K k =
      { w := (Optimization.apdhgBeta k)⁻¹, eta := Optimization.apdhgEta Q A K k,
        theta := Optimization.apdhgTheta k, tau := Optimization.apdhgTau A K k,
        wXBar := 1, wY := 1, wTheta := 1 } := by rfl
@[simp, grind =] lemma apdhgAlignedLayerParams_w {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K k : ℕ) :
    (apdhgAlignedLayerParams Q A K k).w = (Optimization.apdhgBeta k)⁻¹ := by rfl
@[simp, grind =] lemma apdhgAlignedLayerParams_eta {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K k : ℕ) :
    (apdhgAlignedLayerParams Q A K k).eta = Optimization.apdhgEta Q A K k := by rfl
@[simp, grind =] lemma apdhgAlignedLayerParams_theta {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K k : ℕ) :
    (apdhgAlignedLayerParams Q A K k).theta = Optimization.apdhgTheta k := by rfl
@[simp, grind =] lemma apdhgAlignedLayerParams_tau {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K k : ℕ) :
    (apdhgAlignedLayerParams Q A K k).tau = Optimization.apdhgTau A K k := by rfl
@[simp, grind =] lemma apdhgAlignedLayerParams_wXBar {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K k : ℕ) :
    (apdhgAlignedLayerParams Q A K k).wXBar = 1 := by rfl
@[simp, grind =] lemma apdhgAlignedLayerParams_wY {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K k : ℕ) :
    (apdhgAlignedLayerParams Q A K k).wY = 1 := by rfl
@[simp, grind =] lemma apdhgAlignedLayerParams_wTheta {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K k : ℕ) :
    (apdhgAlignedLayerParams Q A K k).wTheta = 1 := by rfl

/-- Explicit `N`-epoch, `K`-layer-per-epoch 1-channel `RestartedAPDHGNet` realizing `N` outer
restarts of `K`-step accelerated PDHG via `apdhgAlignedLayerParams` and `NeuralNetwork.ANN.idRelu₁`.
-/
noncomputable def mkRestartedAPDHGNet {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (_c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (_b : EuclideanSpace ℝ (Fin m)) (K N : ℕ) : RestartedAPDHGNet 1 1 K N where
  layers := fun _ k ↦ apdhgAlignedLayerParams Q A K k.val
  fx := NeuralNetwork.ANN.idRelu₁
  hfx_in := NeuralNetwork.ANN.inDim_idRelu₁
  hfx_out := NeuralNetwork.ANN.outDim_idRelu₁
  fy := NeuralNetwork.ANN.idRelu₁
  hfy_in := NeuralNetwork.ANN.inDim_idRelu₁
  hfy_out := NeuralNetwork.ANN.outDim_idRelu₁
  gx := NeuralNetwork.ANN.idRelu₁
  hgx_in := NeuralNetwork.ANN.inDim_idRelu₁
  hgx_out := NeuralNetwork.ANN.outDim_idRelu₁
  gy := NeuralNetwork.ANN.idRelu₁
  hgy_in := NeuralNetwork.ANN.inDim_idRelu₁
  hgy_out := NeuralNetwork.ANN.outDim_idRelu₁

theorem mkRestartedAPDHGNet_def {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K N : ℕ) :
    mkRestartedAPDHGNet Q c A b K N =
      { layers := fun _ k ↦ apdhgAlignedLayerParams Q A K k.val
        fx := NeuralNetwork.ANN.idRelu₁, hfx_in := NeuralNetwork.ANN.inDim_idRelu₁
        hfx_out := NeuralNetwork.ANN.outDim_idRelu₁, fy := NeuralNetwork.ANN.idRelu₁
        hfy_in := NeuralNetwork.ANN.inDim_idRelu₁, hfy_out := NeuralNetwork.ANN.outDim_idRelu₁
        gx := NeuralNetwork.ANN.idRelu₁, hgx_in := NeuralNetwork.ANN.inDim_idRelu₁
        hgx_out := NeuralNetwork.ANN.outDim_idRelu₁, gy := NeuralNetwork.ANN.idRelu₁
        hgy_in := NeuralNetwork.ANN.inDim_idRelu₁
        hgy_out := NeuralNetwork.ANN.outDim_idRelu₁ } := by rfl
@[simp, grind =] lemma mkRestartedAPDHGNet_layers {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {K N : ℕ} (r : Fin N) :
    (mkRestartedAPDHGNet Q c A b K N).layers r =
      fun k ↦ apdhgAlignedLayerParams Q A K k.val := by rfl
@[simp, grind =] lemma mkRestartedAPDHGNet_fx {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K N : ℕ) :
    (mkRestartedAPDHGNet Q c A b K N).fx = NeuralNetwork.ANN.idRelu₁ := by rfl
@[simp, grind =] lemma mkRestartedAPDHGNet_fy {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K N : ℕ) :
    (mkRestartedAPDHGNet Q c A b K N).fy = NeuralNetwork.ANN.idRelu₁ := by rfl
@[simp, grind =] lemma mkRestartedAPDHGNet_gx {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K N : ℕ) :
    (mkRestartedAPDHGNet Q c A b K N).gx = NeuralNetwork.ANN.idRelu₁ := by rfl
@[simp, grind =] lemma mkRestartedAPDHGNet_gy {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K N : ℕ) :
    (mkRestartedAPDHGNet Q c A b K N).gy = NeuralNetwork.ANN.idRelu₁ := by rfl

/-- Exact total neuron count $8n + 8m + N K (2n + m)$ of `mkRestartedAPDHGNet Q c A b K N`. -/
@[simp]
theorem mkRestartedAPDHGNet_neuronCount {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K N : ℕ) :
    (mkRestartedAPDHGNet Q c A b K N).neuronCount n m = 8 * n + 8 * m + N * K * (2 * n + m) := by
  rw [RestartedAPDHGNet.neuronCount_def]
  simp only [mkRestartedAPDHGNet_fx, mkRestartedAPDHGNet_fy, mkRestartedAPDHGNet_gx,
    mkRestartedAPDHGNet_gy, NeuralNetwork.ANN.dims_idRelu₁, List.sum_cons, List.sum_nil]
  ring

/-- Exact learnable parameter count $28 + 7 N K$ of `mkRestartedAPDHGNet Q c A b K N`. -/
@[simp]
theorem mkRestartedAPDHGNet_paramCount {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K N : ℕ) :
    (mkRestartedAPDHGNet Q c A b K N).paramCount = 28 + 7 * (N * K) := by
  rw [RestartedAPDHGNet.paramCount_def]
  simp only [mkRestartedAPDHGNet_fx, mkRestartedAPDHGNet_fy, mkRestartedAPDHGNet_gx,
    mkRestartedAPDHGNet_gy, NeuralNetwork.ANN.paramCount_idRelu₁]
  ring

/-- Canonical 1-channel matrix embedding of an `Optimization.APDHGState`. -/
def apdhgStateToNetState {n m : ℕ} (s : Optimization.APDHGState (Fin n) (Fin m)) :
    APDHGNetState n m 1 1 where
  X := Matrix.of fun i _ ↦ s.x i
  XPrev := Matrix.of fun i _ ↦ s.xPrev i
  XBar := Matrix.of fun i _ ↦ s.xBar i
  Y := Matrix.of fun j _ ↦ s.y j
  YBar := Matrix.of fun j _ ↦ s.yBar j

theorem apdhgStateToNetState_def {n m : ℕ} (s : Optimization.APDHGState (Fin n) (Fin m)) :
    apdhgStateToNetState s =
      { X := Matrix.of fun i _ ↦ s.x i, XPrev := Matrix.of fun i _ ↦ s.xPrev i,
        XBar := Matrix.of fun i _ ↦ s.xBar i, Y := Matrix.of fun j _ ↦ s.y j,
        YBar := Matrix.of fun j _ ↦ s.yBar j } := by rfl
@[simp, grind =] lemma apdhgStateToNetState_X {n m : ℕ}
    (s : Optimization.APDHGState (Fin n) (Fin m)) :
    (apdhgStateToNetState s).X = Matrix.of fun i _ ↦ s.x i := by rfl
@[simp, grind =] lemma apdhgStateToNetState_XPrev {n m : ℕ}
    (s : Optimization.APDHGState (Fin n) (Fin m)) :
    (apdhgStateToNetState s).XPrev = Matrix.of fun i _ ↦ s.xPrev i := by rfl
@[simp, grind =] lemma apdhgStateToNetState_XBar {n m : ℕ}
    (s : Optimization.APDHGState (Fin n) (Fin m)) :
    (apdhgStateToNetState s).XBar = Matrix.of fun i _ ↦ s.xBar i := by rfl
@[simp, grind =] lemma apdhgStateToNetState_Y {n m : ℕ}
    (s : Optimization.APDHGState (Fin n) (Fin m)) :
    (apdhgStateToNetState s).Y = Matrix.of fun j _ ↦ s.y j := by rfl
@[simp, grind =] lemma apdhgStateToNetState_YBar {n m : ℕ}
    (s : Optimization.APDHGState (Fin n) (Fin m)) :
    (apdhgStateToNetState s).YBar = Matrix.of fun j _ ↦ s.yBar j := by rfl

@[simp]
private lemma mkEqQP_reluBoxProjMat {n m dx : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) (X : Matrix (Fin n) (Fin dx) ℝ) :
    (QPInstance.mkEqQP Q A b c).reluBoxProjMat X = X := by
  ext i r; simp

@[simp]
private lemma mkEqQP_reluDualProjMat {n m dy : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) (Y : Matrix (Fin m) (Fin dy) ℝ) :
    (QPInstance.mkEqQP Q A b c).reluDualProjMat Y = Y := by
  ext j s; simp

/-- Single-layer unrolling alignment on `QPInstance.mkEqQP`: `apdhgNetLayerStep` with
`apdhgAlignedLayerParams` commutes with `apdhgStateToNetState` and `Optimization.apdhgInnerStep`.
-/
theorem apdhgNetLayerStep_mkEqQP_aligned {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) (K k : ℕ)
    (s : Optimization.APDHGState (Fin n) (Fin m)) :
    apdhgNetLayerStep (QPInstance.mkEqQP Q A b c) (apdhgAlignedLayerParams Q A K k)
        (apdhgStateToNetState s) =
      apdhgStateToNetState (Optimization.apdhgInnerStep Q c A b K k s) := by
  let M := QPInstance.mkEqQP Q A b c
  let P := apdhgAlignedLayerParams Q A K k
  let S := apdhgStateToNetState s
  let s' := Optimization.apdhgInnerStep Q c A b K k s
  have hw : (2 : ℝ) / ((k : ℝ) + 2) = (Optimization.apdhgBeta k)⁻¹ :=
    (Optimization.inv_apdhgBeta k).symm
  have hY : (apdhgNetLayerStep M P S).Y = (apdhgStateToNetState s').Y := by
    rw [apdhgNetLayerStep_Y, apdhgStateToNetState_Y]
    dsimp only [M, P, S, s']
    rw [mkEqQP_reluDualProjMat, Optimization.apdhgInnerStep_def]
    ext j r; fin_cases r
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hX : (apdhgNetLayerStep M P S).X = (apdhgStateToNetState s').X := by
    rw [apdhgNetLayerStep_X, hY, apdhgStateToNetState_X]
    dsimp only [M, P, S, s']
    rw [mkEqQP_reluBoxProjMat, Optimization.apdhgInnerStep_def]
    ext i r; fin_cases r
    simp [hw, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.mulVec, dotProduct]
  have hXPrev : (apdhgNetLayerStep M P S).XPrev = (apdhgStateToNetState s').XPrev := by
    rw [apdhgNetLayerStep_XPrev, apdhgStateToNetState_X, apdhgStateToNetState_XPrev,
      Optimization.apdhgInnerStep_xPrev]
  have hXBar : (apdhgNetLayerStep M P S).XBar = (apdhgStateToNetState s').XBar := by
    rw [apdhgNetLayerStep_XBar, hX, apdhgStateToNetState_XBar]
    dsimp only [P, S, s']; rw [Optimization.apdhgInnerStep_def]
    ext i r; fin_cases r; simp [hw]
  have hYBar : (apdhgNetLayerStep M P S).YBar = (apdhgStateToNetState s').YBar := by
    rw [apdhgNetLayerStep_YBar, hY, apdhgStateToNetState_YBar]
    dsimp only [P, S, s']; rw [Optimization.apdhgInnerStep_def]
    ext j r; fin_cases r; simp [hw]; ring
  exact APDHGNetState.ext hX hXPrev hXBar hY hYBar

/-- Inner-epoch hidden-state alignment: for every $k \le K$, the $k$-th hidden state of
`mkRestartedAPDHGNet Q c A b K N` within an epoch initialized at `z` equals `apdhgStateToNetState`
of `Optimization.apdhgInnerIter Q c A b K z k`. -/
theorem mkRestartedAPDHGNet_epochStateSeq_eq {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K N : ℕ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    {k : ℕ} (hk : k ≤ K) :
    (mkRestartedAPDHGNet Q c A b K N).epochStateSeq (QPInstance.mkEqQP Q A b c)
        (fun j ↦ apdhgAlignedLayerParams Q A K j.val) z k =
      apdhgStateToNetState (Optimization.apdhgInnerIter Q c A b K z k) := by
  induction k with
  | zero =>
    ext i r <;>
      simp [RestartedAPDHGNet.embedPrimal_apply, RestartedAPDHGNet.embedDual_apply]
  | succ k ih =>
    have hk_lt : k < K := Nat.lt_of_succ_le hk
    rw [RestartedAPDHGNet.epochStateSeq_succ_of_lt _ _ _ _ hk_lt, ih hk_lt.le,
      apdhgNetLayerStep_mkEqQP_aligned, Optimization.apdhgInnerIter_succ]

/-- Single-epoch output alignment: `epochOut` of `mkRestartedAPDHGNet Q c A b K N` coincides
with `Optimization.apdhgEpoch Q c A b K`. -/
theorem mkRestartedAPDHGNet_epochOut_eq {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K N : ℕ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    (mkRestartedAPDHGNet Q c A b K N).epochOut (QPInstance.mkEqQP Q A b c)
        (fun j ↦ apdhgAlignedLayerParams Q A K j.val) z =
      Optimization.apdhgEpoch Q c A b K z := by
  rw [RestartedAPDHGNet.epochOut_def, mkRestartedAPDHGNet_epochStateSeq_eq Q c A b K N z le_rfl,
    Optimization.apdhgEpoch_def, toJointLP_def]
  congr 1
  ext i <;>
    simp [RestartedAPDHGNet.decodePrimal_apply, RestartedAPDHGNet.decodeDual_apply]

/-- Outer-restart trajectory alignment: for every $r \le N$, `outerSeq` of
`mkRestartedAPDHGNet Q c A b K N` equals `Optimization.restartedAPDHG Q c A b K z₀ r`. -/
theorem mkRestartedAPDHGNet_outerSeq_eq {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K N : ℕ)
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    {r : ℕ} (hr : r ≤ N) :
    (mkRestartedAPDHGNet Q c A b K N).outerSeq (QPInstance.mkEqQP Q A b c) z₀ r =
      Optimization.restartedAPDHG Q c A b K z₀ r := by
  induction r with
  | zero =>
    rw [RestartedAPDHGNet.outerSeq_zero, Optimization.restartedAPDHG_zero]
  | succ r ih =>
    have hr_lt : r < N := Nat.lt_of_succ_le hr
    rw [RestartedAPDHGNet.outerSeq_succ_of_lt _ _ _ hr_lt, ih hr_lt.le,
      mkRestartedAPDHGNet_layers, mkRestartedAPDHGNet_epochOut_eq,
      Optimization.restartedAPDHG_succ]

/-- Exact alignment of `mkRestartedAPDHGNet Q c A b K N` with `Optimization.restartedAPDHG` at
outer restart index `N`. -/
@[simp]
theorem restartedAPDHGNet_eval_eq {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (K N : ℕ)
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    (mkRestartedAPDHGNet Q c A b K N).eval (QPInstance.mkEqQP Q A b c) z₀ =
      Optimization.restartedAPDHG Q c A b K z₀ N := by
  rw [RestartedAPDHGNet.eval_def]
  exact mkRestartedAPDHGNet_outerSeq_eq Q c A b K N z₀ le_rfl

/-! ### 4. Linear Convergence and Logarithmic Complexity of `RestartedAPDHGNet` -/

/-- Ball containment and linear convergence $\mathrm{dist}(z_N, Z^*) \le e^{-N} \mathrm{dist}(z_0,
Z^*)$ for the restarted unrolled network `mkRestartedAPDHGNet Q c A b K N`. -/
theorem restartedAPDHGNet_linear_convergence {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)}
    (hKKT : (eqQPKKTSet (QPInstance.mkEqQP Q A b c)).Nonempty)
    (hA : 0 < ‖A‖) {K : ℕ} (hK_pos : 1 ≤ K) {ξ α : ℝ}
    {z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hGrowth : Optimization.HasSmoothedGapQuadGrowth Q c A b ξ α
      (Metric.closedBall z₀
        ((3 / (1 - Real.exp (-1))) *
          Metric.infDist z₀ (eqQPKKTSet (QPInstance.mkEqQP Q A b c)))))
    (hK : max (32 * Real.exp 1 ^ 2 * ‖Q‖ / α)
      (max (32 * Real.exp 1 ^ 2 * ‖A‖ / α)
        (max (64 * ‖Q‖ / ξ) (max (64 * ‖A‖ / ξ) (‖Q‖ / ‖A‖)))) ≤ (K : ℝ))
    (N : ℕ) :
    let M := QPInstance.mkEqQP Q A b c
    let net := mkRestartedAPDHGNet Q c A b K N
    ‖net.eval M z₀ - z₀‖ ≤
        (3 / (1 - Real.exp (-1))) * Metric.infDist z₀ (eqQPKKTSet M) ∧
      Metric.infDist (net.eval M z₀) (eqQPKKTSet M) ≤
        Real.exp (-(N : ℝ)) * Metric.infDist z₀ (eqQPKKTSet M) := by
  dsimp only
  rw [restartedAPDHGNet_eval_eq]
  have h := mkEqQP_restartedAPDHG_linear_convergence hQ hKKT hA hK_pos hGrowth hK N
  dsimp only at h
  rwa [QPInstance.mkEqQP_Q, QPInstance.mkEqQP_c, QPInstance.mkEqQP_A, QPInstance.mkEqQP_b] at h

/-- Outer restart count $\lceil \log(D_0 / \epsilon) \rceil$ required to reach distance $\le
\epsilon$ from initial distance $D_0$. -/
noncomputable def restartCount (D₀ ε : ℝ) : ℕ := Nat.ceil (Real.log (D₀ / ε))

theorem restartCount_def (D₀ ε : ℝ) :
    restartCount D₀ ε = Nat.ceil (Real.log (D₀ / ε)) := by rfl

private lemma one_le_log_one_div_of_le_exp_neg_one {ε : ℝ} (hε : 0 < ε)
    (hε_le : ε ≤ Real.exp (-1)) : 1 ≤ Real.log (1 / ε) := by
  have hexp_mul : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]; norm_num
  have h1 : Real.exp 1 ≤ 1 / ε := by
    rw [le_div_iff₀ hε]
    calc Real.exp 1 * ε ≤ Real.exp 1 * Real.exp (-1) :=
          mul_le_mul_of_nonneg_left hε_le (Real.exp_pos 1).le
      _ = 1 := by linarith [hexp_mul]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (1 / ε) := Real.log_le_log (Real.exp_pos 1) h1

private lemma natCast_restartCount_le {D₀ ε : ℝ} (hD₀ : 0 ≤ D₀) (hε : 0 < ε)
    (hε_le : ε ≤ Real.exp (-1)) :
    (restartCount D₀ ε : ℝ) ≤ (max 0 (Real.log D₀) + 2) * Real.log (1 / ε) := by
  have hlog1 : 1 ≤ Real.log (1 / ε) := one_le_log_one_div_of_le_exp_neg_one hε hε_le
  have hL_nonneg : 0 ≤ max 0 (Real.log D₀) + 2 := by
    linarith [le_max_left (0 : ℝ) (Real.log D₀)]
  rw [restartCount_def]
  rcases le_or_gt (Real.log (D₀ / ε)) 0 with hlog_le | hlog_pos
  · rw [Nat.ceil_eq_zero.mpr hlog_le, Nat.cast_zero]
    exact mul_nonneg hL_nonneg (zero_le_one.trans hlog1)
  · have hceil_le : (Nat.ceil (Real.log (D₀ / ε)) : ℝ) ≤ Real.log (D₀ / ε) + 1 :=
      (Nat.ceil_lt_add_one hlog_pos.le).le
    have hlog_div : Real.log (D₀ / ε) ≤ max 0 (Real.log D₀) + Real.log (1 / ε) := by
      rcases eq_or_lt_of_le hD₀ with rfl | hD₀_pos
      · rw [zero_div, Real.log_zero] at hlog_pos
        exact absurd hlog_pos (lt_irrefl 0)
      · have hmul_eq : D₀ / ε = D₀ * (1 / ε) := by ring
        rw [hmul_eq, Real.log_mul hD₀_pos.ne' (one_div_pos.mpr hε).ne']
        linarith [le_max_right (0 : ℝ) (Real.log D₀)]
    have hmax_mul : max 0 (Real.log D₀) ≤ max 0 (Real.log D₀) * Real.log (1 / ε) := by
      calc max 0 (Real.log D₀) = max 0 (Real.log D₀) * 1 := (mul_one _).symm
        _ ≤ max 0 (Real.log D₀) * Real.log (1 / ε) :=
            mul_le_mul_of_nonneg_left hlog1 (le_max_left 0 _)
    calc (Nat.ceil (Real.log (D₀ / ε)) : ℝ)
        ≤ Real.log (D₀ / ε) + 1 := hceil_le
      _ ≤ max 0 (Real.log D₀) + Real.log (1 / ε) + 1 := by linarith
      _ ≤ max 0 (Real.log D₀) * Real.log (1 / ε) + Real.log (1 / ε) + Real.log (1 / ε) := by
          linarith
      _ = (max 0 (Real.log D₀) + 2) * Real.log (1 / ε) := by ring

/-- Epsilon-accuracy and $\mathcal{O}(\log(1/\epsilon))$ neuron and parameter complexity for
`mkRestartedAPDHGNet` on equality-constrained QPs: choosing `N = restartCount D₀ ε` guarantees
$\mathrm{dist}(z_N, Z^*) \le \epsilon$ for all $\epsilon > 0$, explicit $C \log(1/\epsilon)$
bounds for $\epsilon \le e^{-1}$, and `Asymptotics.IsBigO` scaling as $\epsilon \to 0^+$. -/
theorem restartedAPDHGNet_eps_accuracy_and_log_complexity {n m : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)}
    (hKKT : (eqQPKKTSet (QPInstance.mkEqQP Q A b c)).Nonempty)
    (hA : 0 < ‖A‖) {K : ℕ} (hK_pos : 1 ≤ K) {ξ α : ℝ}
    {z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hGrowth : Optimization.HasSmoothedGapQuadGrowth Q c A b ξ α
      (Metric.closedBall z₀
        ((3 / (1 - Real.exp (-1))) *
          Metric.infDist z₀ (eqQPKKTSet (QPInstance.mkEqQP Q A b c)))))
    (hK : max (32 * Real.exp 1 ^ 2 * ‖Q‖ / α)
      (max (32 * Real.exp 1 ^ 2 * ‖A‖ / α)
        (max (64 * ‖Q‖ / ξ) (max (64 * ‖A‖ / ξ) (‖Q‖ / ‖A‖)))) ≤ (K : ℝ)) :
    let M := QPInstance.mkEqQP Q A b c
    let D₀ := Metric.infDist z₀ (eqQPKKTSet M)
    let netOf : (ε : ℝ) → RestartedAPDHGNet 1 1 K (restartCount D₀ ε) :=
      fun ε ↦ mkRestartedAPDHGNet Q c A b K (restartCount D₀ ε)
    (∀ ε : ℝ, 0 < ε → Metric.infDist ((netOf ε).eval M z₀) (eqQPKKTSet M) ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ Real.exp (-1) →
      ((netOf ε).neuronCount n m : ℝ) ≤
        ((8 * n + 8 * m : ℝ) + (max 0 (Real.log D₀) + 2) * (K * (2 * n + m) : ℝ)) *
          Real.log (1 / ε)) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ Real.exp (-1) →
      ((netOf ε).paramCount : ℝ) ≤
        (28 + (max 0 (Real.log D₀) + 2) * (7 * K : ℝ)) * Real.log (1 / ε)) ∧
    ((fun ε : ℝ ↦ ((netOf ε).neuronCount n m : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ε ↦ Real.log (1 / ε)) ∧
    ((fun ε : ℝ ↦ ((netOf ε).paramCount : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ε ↦ Real.log (1 / ε)) := by
  dsimp only
  let M := QPInstance.mkEqQP Q A b c
  let D₀ := Metric.infDist z₀ (eqQPKKTSet M)
  have hD₀ : 0 ≤ D₀ := Metric.infDist_nonneg
  have hAcc : ∀ ε : ℝ, 0 < ε →
      Metric.infDist ((mkRestartedAPDHGNet Q c A b K (restartCount D₀ ε)).eval M z₀)
        (eqQPKKTSet M) ≤ ε := by
    intro ε hε
    rw [restartedAPDHGNet_eval_eq]
    have h := infDist_restartedAPDHG_mkEqQP_le_of_eps hQ hKKT hA hK_pos hGrowth hK hε le_rfl
    dsimp only at h
    rwa [QPInstance.mkEqQP_Q, QPInstance.mkEqQP_c, QPInstance.mkEqQP_A, QPInstance.mkEqQP_b] at h
  have hNeurLe : ∀ ε : ℝ, 0 < ε → ε ≤ Real.exp (-1) →
      ((mkRestartedAPDHGNet Q c A b K (restartCount D₀ ε)).neuronCount n m : ℝ) ≤
        ((8 * n + 8 * m : ℝ) + (max 0 (Real.log D₀) + 2) * (K * (2 * n + m) : ℝ)) *
          Real.log (1 / ε) := by
    intro ε hε hε_le
    have hlog1 : 1 ≤ Real.log (1 / ε) := one_le_log_one_div_of_le_exp_neg_one hε hε_le
    have hN : (restartCount D₀ ε : ℝ) ≤ (max 0 (Real.log D₀) + 2) * Real.log (1 / ε) :=
      natCast_restartCount_le hD₀ hε hε_le
    rw [mkRestartedAPDHGNet_neuronCount]
    push_cast
    have hbase : (8 * (n : ℝ) + 8 * (m : ℝ)) ≤ (8 * (n : ℝ) + 8 * (m : ℝ)) * Real.log (1 / ε) := by
      calc (8 * (n : ℝ) + 8 * (m : ℝ)) = (8 * (n : ℝ) + 8 * (m : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (8 * (n : ℝ) + 8 * (m : ℝ)) * Real.log (1 / ε) :=
            mul_le_mul_of_nonneg_left hlog1 (by positivity)
    have hstep : (restartCount D₀ ε : ℝ) * ((K : ℝ) * (2 * (n : ℝ) + (m : ℝ))) ≤
        ((max 0 (Real.log D₀) + 2) * ((K : ℝ) * (2 * (n : ℝ) + (m : ℝ)))) * Real.log (1 / ε) := by
      calc (restartCount D₀ ε : ℝ) * ((K : ℝ) * (2 * (n : ℝ) + (m : ℝ)))
          ≤ ((max 0 (Real.log D₀) + 2) * Real.log (1 / ε)) *
              ((K : ℝ) * (2 * (n : ℝ) + (m : ℝ))) :=
            mul_le_mul_of_nonneg_right hN (by positivity)
        _ = ((max 0 (Real.log D₀) + 2) * ((K : ℝ) * (2 * (n : ℝ) + (m : ℝ)))) *
              Real.log (1 / ε) := by ring
    linarith
  have hParamLe : ∀ ε : ℝ, 0 < ε → ε ≤ Real.exp (-1) →
      ((mkRestartedAPDHGNet Q c A b K (restartCount D₀ ε)).paramCount : ℝ) ≤
        (28 + (max 0 (Real.log D₀) + 2) * (7 * K : ℝ)) * Real.log (1 / ε) := by
    intro ε hε hε_le
    have hlog1 : 1 ≤ Real.log (1 / ε) := one_le_log_one_div_of_le_exp_neg_one hε hε_le
    have hN : (restartCount D₀ ε : ℝ) ≤ (max 0 (Real.log D₀) + 2) * Real.log (1 / ε) :=
      natCast_restartCount_le hD₀ hε hε_le
    rw [mkRestartedAPDHGNet_paramCount]
    push_cast
    have hbase : (28 : ℝ) ≤ 28 * Real.log (1 / ε) := by linarith
    have hstep : 7 * ((restartCount D₀ ε : ℝ) * (K : ℝ)) ≤
        ((max 0 (Real.log D₀) + 2) * (7 * (K : ℝ))) * Real.log (1 / ε) := by
      calc 7 * ((restartCount D₀ ε : ℝ) * (K : ℝ))
          ≤ 7 * (((max 0 (Real.log D₀) + 2) * Real.log (1 / ε)) * (K : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN (by positivity)) (by norm_num)
        _ = ((max 0 (Real.log D₀) + 2) * (7 * (K : ℝ))) * Real.log (1 / ε) := by ring
    linarith
  have hEv : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε ∧ ε ≤ Real.exp (-1) := by
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with ε hε
    exact ⟨hε.1, hε.2.le⟩
  refine ⟨hAcc, hNeurLe, hParamLe, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(8 * n + 8 * m : ℝ) + (max 0 (Real.log D₀) + 2) * (K * (2 * n + m) : ℝ), ?_⟩
    filter_upwards [hEv] with ε ⟨hε, hε_le⟩
    have hlog1 := one_le_log_one_div_of_le_exp_neg_one hε hε_le
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (zero_le_one.trans hlog1)]
    exact hNeurLe ε hε hε_le
  · rw [Asymptotics.isBigO_iff]
    refine ⟨28 + (max 0 (Real.log D₀) + 2) * (7 * K : ℝ), ?_⟩
    filter_upwards [hEv] with ε ⟨hε, hε_le⟩
    have hlog1 := one_le_log_one_div_of_le_exp_neg_one hε hε_le
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (zero_le_one.trans hlog1)]
    exact hParamLe ε hε hε_le

/-! ### 5. Concrete `Fin 2` Non-Vacuity and Step-Schedule Discrepancy Witnesses -/

/-- Step-size schedule `PDQPStepSchedule` populated with the parameter formulas
$\beta_k, \eta_k, \theta_k, \tau_k$ of accelerated PDHG. -/
noncomputable def apdhgSchedule {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K : ℕ) : PDQPStepSchedule where
  beta := Optimization.apdhgBeta
  eta := Optimization.apdhgEta Q A K
  theta := Optimization.apdhgTheta
  tau := Optimization.apdhgTau A K

theorem apdhgSchedule_def {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K : ℕ) :
    apdhgSchedule Q A K =
      { beta := Optimization.apdhgBeta, eta := Optimization.apdhgEta Q A K,
        theta := Optimization.apdhgTheta, tau := Optimization.apdhgTau A K } := by rfl
@[simp, grind =] lemma apdhgSchedule_beta {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K k : ℕ) :
    (apdhgSchedule Q A K).beta k = Optimization.apdhgBeta k := by rfl
@[simp, grind =] lemma apdhgSchedule_eta {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K k : ℕ) :
    (apdhgSchedule Q A K).eta k = Optimization.apdhgEta Q A K k := by rfl
@[simp, grind =] lemma apdhgSchedule_theta {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K k : ℕ) :
    (apdhgSchedule Q A K).theta k = Optimization.apdhgTheta k := by rfl
@[simp, grind =] lemma apdhgSchedule_tau {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K k : ℕ) :
    (apdhgSchedule Q A K).tau k = Optimization.apdhgTau A K k := by rfl

private lemma norm_one_fin2 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
  apply le_antisymm Matrix.l2_opNorm_one_le
  calc (1 : ℝ) = ‖(1 : ℝ)‖ := (norm_one (α := ℝ)).symm
    _ = ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0‖ := by rw [Matrix.one_apply_eq]
    _ ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := Matrix.norm_apply_le_l2_opNorm _ 0 0

/-- Joint non-vacuity witness on `Fin 2`: on `M = QPInstance.mkEqQP 1 1 0 0` at a non-KKT
starting point `z₀ ≠ 0`, all hypotheses of `mkEqQP_restartedAPDHG_linear_convergence` and
`restartedAPDHGNet_eps_accuracy_and_log_complexity` hold jointly with `ξ = 1` and `α = 1 / 4`. -/
theorem exists_mkEqQP_restarted_convergence_witness_fin2 :
    ∃ (K : ℕ) (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
      let M := QPInstance.mkEqQP (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 0
      M.IsConvex ∧
      (eqQPKKTSet M).Nonempty ∧
      0 < ‖M.A‖ ∧
      1 ≤ K ∧
      z₀ ≠ 0 ∧
      z₀ ∉ eqQPKKTSet M ∧
      Optimization.HasSmoothedGapQuadGrowth M.Q M.c M.A M.b 1 (1 / 4)
        (Metric.closedBall z₀
          ((3 / (1 - Real.exp (-1))) * Metric.infDist z₀ (eqQPKKTSet M))) ∧
      max (32 * Real.exp 1 ^ 2 * ‖M.Q‖ / (1 / 4))
        (max (32 * Real.exp 1 ^ 2 * ‖M.A‖ / (1 / 4))
          (max (64 * ‖M.Q‖ / 1) (max (64 * ‖M.A‖ / 1) (‖M.Q‖ / ‖M.A‖)))) ≤ (K : ℝ) ∧
      (∀ N : ℕ,
        Metric.infDist ((mkRestartedAPDHGNet M.Q M.c M.A M.b K N).eval M z₀) (eqQPKKTSet M) ≤
          Real.exp (-(N : ℝ)) * Metric.infDist z₀ (eqQPKKTSet M)) ∧
      (∀ ε : ℝ, 0 < ε →
        Metric.infDist
          ((mkRestartedAPDHGNet M.Q M.c M.A M.b K
            (restartCount (Metric.infDist z₀ (eqQPKKTSet M)) ε)).eval M z₀)
          (eqQPKKTSet M) ≤ ε) := by
  obtain ⟨Q, A, c, b, rfl, rfl, rfl, rfl, hQ, hsaddle_eq, hGrowth_univ⟩ :=
    Optimization.exists_hasSmoothedGapQuadGrowth_fin2
  let M := QPInstance.mkEqQP (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  have heq : eqQPKKTSet M =
      Optimization.qpEqSaddleSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 0 :=
    eqQPKKTSet_mkEqQP_eq hQ 1 0 0
  have hKKT : (eqQPKKTSet M).Nonempty := by
    rw [heq, hsaddle_eq]; exact Set.singleton_nonempty 0
  have hA_one : 0 < ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by rw [norm_one_fin2]; norm_num
  have hA_pos : 0 < ‖M.A‖ := by simp [M]
  let Bmax : ℝ := max (32 * Real.exp 1 ^ 2 * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ / (1 / 4))
    (max (32 * Real.exp 1 ^ 2 * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ / (1 / 4))
      (max (64 * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ / 1)
        (max (64 * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ / 1)
          (‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ / ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖))))
  let K : ℕ := max 1 (Nat.ceil Bmax)
  have hK_pos : 1 ≤ K := le_max_left 1 _
  have hK_bound : Bmax ≤ (K : ℝ) := by
    calc Bmax ≤ (Nat.ceil Bmax : ℝ) := Nat.le_ceil Bmax
      _ ≤ (K : ℝ) := by exact_mod_cast le_max_right 1 (Nat.ceil Bmax)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let z₀ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := toJointLP x₀ 0
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0
    have : z₀.fst 0 = (0 : WithLp 2
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))).fst 0 := by rw [h0]
    change (1 : ℝ) = 0 at this
    norm_num at this
  have hz₀_not : z₀ ∉ eqQPKKTSet M := by
    rw [heq, hsaddle_eq, Set.mem_singleton_iff]
    exact hz₀_ne
  have hGrowth_ball' : Optimization.HasSmoothedGapQuadGrowth (1 : Matrix (Fin 2) (Fin 2) ℝ)
      0 1 0 1 (1 / 4)
      (Metric.closedBall z₀
        ((3 / (1 - Real.exp (-1))) * Metric.infDist z₀ (eqQPKKTSet M))) := by
    have hgu := Optimization.hasSmoothedGapQuadGrowth_iff.mp hGrowth_univ
    exact Optimization.hasSmoothedGapQuadGrowth_iff.mpr
      ⟨hgu.1, hgu.2.1, fun z _ zStar hzStar ↦ hgu.2.2 z (Set.mem_univ z) zStar hzStar⟩
  have hGrowth_ball : Optimization.HasSmoothedGapQuadGrowth M.Q M.c M.A M.b 1 (1 / 4)
      (Metric.closedBall z₀
        ((3 / (1 - Real.exp (-1))) * Metric.infDist z₀ (eqQPKKTSet M))) := by
    simpa [M] using hGrowth_ball'
  have hComp := restartedAPDHGNet_eps_accuracy_and_log_complexity hQ hKKT hA_one hK_pos
    hGrowth_ball' hK_bound
  exact ⟨K, z₀, QPInstance.mkEqQP_isConvex hQ 1 0 0, hKKT, hA_pos, hK_pos, hz₀_ne, hz₀_not,
    hGrowth_ball,
    by rw [QPInstance.mkEqQP_Q, QPInstance.mkEqQP_A]; exact hK_bound,
    fun N ↦ by simpa [M] using
      (restartedAPDHGNet_linear_convergence hQ hKKT hA_one hK_pos hGrowth_ball' hK_bound N).2,
    fun ε hε ↦ by simpa [M] using hComp.1 ε hε⟩

/-- Concrete `Fin 2` discrepancy witness distinguishing primal-first `pdqpIter` with un-inverted
$\beta_k = (k+2)/2$ from dual-first `Optimization.apdhgInnerIter` with reciprocal weight
$\beta_k^{-1} = 2/(k+2)$: on the convex equality-constrained QP `QPInstance.mkEqQP 1 1 b 0` with
$b = (1, 0)$, the iterates diverge at steps $1$ and $2$, and `xBar` at step $2$ leaves the convex
hull of `xBar` at step $1$ and `x` at step $2$. -/
theorem exists_pdqpStep_ne_apdhgInnerStep_fin2 :
    ∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (c : EuclideanSpace ℝ (Fin 2)),
      let M := QPInstance.mkEqQP Q A b c
      let sched := apdhgSchedule Q A 1
      M.IsConvex ∧
      (eqQPKKTSet M).Nonempty ∧
      0 < ‖A‖ ∧
      (pdqpIter M sched 1).x ≠ (Optimization.apdhgInnerIter Q c A b 1 0 1).x ∧
      (pdqpIter M sched 2).x ≠ (Optimization.apdhgInnerIter Q c A b 1 0 2).x ∧
      max ((pdqpIter M sched 1).xBar 0) ((pdqpIter M sched 2).x 0) <
        (pdqpIter M sched 2).xBar 0 := by
  obtain ⟨Q, _, _, _, rfl, _, _, _, hQ, _, _⟩ := Optimization.exists_hasSmoothedGapQuadGrowth_fin2
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
  let M := QPInstance.mkEqQP (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 b 0
  let sched := apdhgSchedule (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
  have hA_pos : 0 < ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by rw [norm_one_fin2]; norm_num
  have hKKT : (eqQPKKTSet M).Nonempty := by
    refine ⟨toJointLP b b, ?_⟩
    dsimp only [M]
    rw [mem_eqQPKKTSet_iff_mem_qpEqSaddleSet hQ 1 b 0, Optimization.mem_qpEqSaddleSet_iff,
      Optimization.isQPEqSaddlePoint_iff hQ]
    exact ⟨by ext i; simp, by ext i; simp⟩
  have hbeta1 : sched.beta 1 = 3 / 2 := by
    rw [apdhgSchedule_beta, Optimization.apdhgBeta_def]; norm_num
  have heta0 : sched.eta 0 = 1 / 4 := by
    rw [apdhgSchedule_eta, Optimization.apdhgEta_def]
    change ((0 : ℕ) + 1 : ℝ) / (2 * (‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ +
      ((1 : ℕ) : ℝ) * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖)) = 1 / 4
    rw [norm_one_fin2]; norm_num
  have heta1 : sched.eta 1 = 1 / 2 := by
    rw [apdhgSchedule_eta, Optimization.apdhgEta_def]
    change ((1 : ℕ) + 1 : ℝ) / (2 * (‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ +
      ((1 : ℕ) : ℝ) * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖)) = 1 / 2
    rw [norm_one_fin2]; norm_num
  have htau0 : sched.tau 0 = 1 / 2 := by
    rw [apdhgSchedule_tau, Optimization.apdhgTau_def]
    change ((0 : ℕ) + 1 : ℝ) / (2 * ((1 : ℕ) : ℝ) * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖) = 1 / 2
    rw [norm_one_fin2]; norm_num
  have htau1 : sched.tau 1 = 1 := by
    rw [apdhgSchedule_tau, Optimization.apdhgTau_def]
    change ((1 : ℕ) + 1 : ℝ) / (2 * ((1 : ℕ) : ℝ) * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖) = 1
    rw [norm_one_fin2]; norm_num
  have hpd1_x : (pdqpIter M sched 1).x = 0 := by
    rw [pdqpIter_succ, pdqpStep_x_eq_reluBoxProj]
    ext i; fin_cases i <;>
      simp [M, sched, pdqpMidpoint_def]
  have hpd1_y : (pdqpIter M sched 1).y = (1 / 2 : ℝ) • b := by
    rw [pdqpIter_succ, pdqpStep_y_eq_reluDualProj]
    dsimp only
    rw [← pdqpIter_succ, hpd1_x, apdhgSchedule_theta, Optimization.apdhgTheta_zero, htau0]
    ext i; fin_cases i <;> simp [M, b]
  have hpd1_xBar : (pdqpIter M sched 1).xBar = 0 := by
    rw [pdqpIter_succ, pdqpStep_xBar, ← pdqpIter_succ, hpd1_x]; simp
  have hpd2_x : (pdqpIter M sched 2).x = (1 / 4 : ℝ) • b := by
    rw [pdqpIter_succ, pdqpStep_x_eq_reluBoxProj, pdqpMidpoint_def, hpd1_x, hpd1_xBar, hpd1_y,
      heta1]
    ext i; fin_cases i <;> simp [M, b]; norm_num
  have hpd2_xBar : (pdqpIter M sched 2).xBar = (3 / 8 : ℝ) • b := by
    rw [pdqpIter_succ, pdqpStep_xBar, ← pdqpIter_succ, hpd1_xBar, hpd2_x, hbeta1]
    ext i; fin_cases i <;> simp [b]; norm_num
  have hap1 : Optimization.apdhgInnerIter (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 b 1 0 1 =
      { x := (1 / 8 : ℝ) • b, xPrev := 0, xBar := (1 / 8 : ℝ) • b,
        y := (1 / 2 : ℝ) • b, yBar := (1 / 2 : ℝ) • b } := by
    rw [Optimization.apdhgInnerIter_succ, Optimization.apdhgInnerIter_zero,
      Optimization.apdhgInnerStep_def]
    dsimp only
    have he0 : Optimization.apdhgEta (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 0 = 1 / 4 := heta0
    have ht0 : Optimization.apdhgTau (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 / 2 := htau0
    rw [he0, ht0]
    ext i <;> fin_cases i <;>
      simp [b] <;> norm_num
  have hap2_x0 :
      (Optimization.apdhgInnerIter (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 b 1 0 2).x 0 = 23 / 32 := by
    rw [Optimization.apdhgInnerIter_succ, hap1, Optimization.apdhgInnerStep_def]
    dsimp only
    have he1 : Optimization.apdhgEta (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 = 1 / 2 := heta1
    have ht1 : Optimization.apdhgTau (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := htau1
    rw [he1, ht1, Optimization.apdhgTheta_def]
    simp [b]
    norm_num
  refine ⟨1, 1, b, 0, QPInstance.mkEqQP_isConvex hQ 1 b 0, hKKT, hA_pos, ?_, ?_, ?_⟩
  · intro hEq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
    rw [hpd1_x, hap1] at h0
    simp [b] at h0
  · intro hEq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
    rw [hpd2_x, hap2_x0] at h0
    simp [b] at h0
    norm_num at h0
  · rw [hpd1_xBar, hpd2_x, hpd2_xBar]
    simp [b]
    norm_num

end Papers.arxiv_2412_01051
