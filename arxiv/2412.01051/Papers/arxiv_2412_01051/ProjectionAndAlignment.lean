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

/-!
# ReLU Projection Validation and PDQP-Net Trajectory Alignment

Scalar and coordinatewise validation of the ReLU-based extended-box projection operators, the
explicit 1-channel PDQP-aligned network construction, and exact primal-dual trajectory alignment
between PDQP-Net and the PDQP algorithm for `arXiv:2412.01051v1` (*An Efficient Unsupervised
Framework for Convex Quadratic Programs via Deep Unrolling*, `iclr2025_conference.tex`,
`PDQP.tex`, `PDQP-Net.tex`), proved under standard Lean axioms.

## Main declarations

- Scalar ReLU projection case analyses and `BoxProjection.extendedScalarBoxProj` bridges:
  `reluLowerScalar_eq_self_of_le`, `reluLowerScalar_true_of_le`, `reluLowerScalar_true_eq_max`,
  `reluLowerScalar_eq_extendedScalarBoxProj`, `reluUpperScalar_true_of_ge`,
  `reluUpperScalar_eq_self_of_le`, `reluUpperScalar_true_eq_min`,
  `reluUpperScalar_eq_extendedScalarBoxProj`, `reluBoxScalar_true_true_eq_max_min`,
  `reluBoxScalar_true_true_of_ge`, `reluBoxScalar_eq_self_of_mem`, `reluBoxScalar_true_of_le`,
  `reluBoxScalar_eq_extendedScalarBoxProj`, `reluDualScalar_eq_self_of_nonneg`,
  `reluDualScalar_true_of_nonpos`, `reluDualScalar_true_eq_max`,
  `reluDualScalar_eq_extendedScalarBoxProj`.
- Coordinatewise vector projection bridges and variational/metric properties:
  `QPInstance.reluLowerProj_eq_extendedEuclideanBoxProj`,
  `QPInstance.reluUpperProj_eq_extendedEuclideanBoxProj`,
  `QPInstance.reluBoxProj_eq_extendedEuclideanBoxProj`,
  `QPInstance.reluDualProj_eq_extendedEuclideanBoxProj`, `QPInstance.inPrimalBox_reluBoxProj`,
  `QPInstance.reluBoxProj_eq_self`, `QPInstance.reluBoxProj_idem`,
  `QPInstance.reluBoxProj_eq_hilbertProjection`, `QPInstance.norm_reluBoxProj_sub_le`,
  `QPInstance.isDualVarFeasible_reluDualProj`, `QPInstance.reluDualProj_eq_self`,
  `QPInstance.reluDualProj_idem`, `QPInstance.reluDualProj_eq_hilbertProjection`,
  `QPInstance.norm_reluDualProj_sub_le`, `QPInstance.mkEqQP_reluBoxProj`,
  `QPInstance.mkEqQP_reluDualProj`, `pdqpStep_x_eq_reluBoxProj`, `pdqpStep_y_eq_reluDualProj`.
- Source-errata discrepancy analysis and counterexample:
  `literalReluBoxScalar_true_true_sub_reluBoxScalar`,
  `exists_literalReluBoxProj_counterexample_fin2`.
- Explicit PDQP-aligned unrolled architecture and exact trajectory alignment:
  `pdqpAlignedLayerParams`, `pdqpAlignedNet`, `pdqpAlignedNet_embedPrimal_apply`,
  `pdqpAlignedNet_embedDual_apply`, `pdqpAlignedNet_decodePrimal_col`,
  `pdqpAlignedNet_decodeDual_col`, `pdqpAlignedNet_neuronCount`, `pdqpAlignedNet_paramCount`,
  `pdqpStateToNetState`, `pdqpNetLayerStep_pdqpAlignedLayerParams`,
  `pdqpAlignedNet_stateSeqFrom_eq`, `pdqpAlignedNet_stateSeq_eq`, `pdqpAlignedNet_predict_eq`,
  `exists_pdqpNet_aligning_pdqp`, `exists_uniform_pdqpNet_aligning_pdqp`.

## Source correspondence

From `{iclr2025_conference.tex,PDQP.tex,PDQP-Net.tex}`:
- Appendix F (`\label{app:proja}`, lines 1573–1612): scalar case-by-case validation of
  $\Pi^x_{[l, \infty]}$, $\Pi^x_{[-\infty, u]}$, $\Pi^x_{[l, u]}$, and $\Pi^y_{[0, +\infty]}$,
  together with unconditional coordinatewise identification with
  `BoxProjection.extendedEuclideanBoxProj` across active and unbounded coordinates.
- Section 3.1, Algorithm 1, Algorithm 2, Theorem 3.1 (`\label{alignment}`, lines 312–315), and
  Appendix A
  (lines 1167–1268): explicit 1-channel parameter assignment $\Theta_{\mathrm{PDQP}}$ using
  depth-2 ReLU identity MLPs (`NeuralNetwork.ANN.idRelu₁`) and inductive proof that PDQP-Net
  reproduces the primal-dual iterate sequence $(x^k, y^k)_{k \le K}$ of PDQP.

## Formalization Notes

1. Lines 282 and 1599 display the two-sided ReLU box projection formula as
   $x + \mathcal{I}_l \cdot \mathrm{ReLU}(l - (x - \mathcal{I}_u \cdot \mathrm{ReLU}(x - u)))$
   (`literalReluBoxScalar`, `QPInstance.literalReluBoxProj`), omitting the outer subtraction
   $-\mathcal{I}_u \cdot \mathrm{ReLU}(x - u)$ required for Appendix F Case 1 ($x \ge u$). When
   both bounds are active, `literalReluBoxScalar_true_true_sub_reluBoxScalar` shows the literal
   expression exceeds the true box projection by $\mathrm{ReLU}(x - u)$, and
   `exists_literalReluBoxProj_counterexample_fin2` constructs a strictly convex two-variable QP
   instance where `QPInstance.literalReluBoxProj` violates the upper bound while
   `QPInstance.reluBoxProj` equals `BoxProjection.extendedEuclideanBoxProj`.
-/

public section

namespace Papers.arxiv_2412_01051

open Matrix
open scoped BigOperators

/-! ### 1. Scalar ReLU Projection Case Analysis and Extended-Scalar Bridges -/

section ScalarProjections

/-- When $l \le t$, the lower-bound ReLU clamping operator leaves $t$ unchanged regardless of the
mask bit `hasL`. -/
theorem reluLowerScalar_eq_self_of_le {hasL : Bool} {l t : ℝ} (h : l ≤ t) :
    reluLowerScalar hasL l t = t := by
  rw [reluLowerScalar_def, NeuralNetwork.relu_eq_zero_of_nonpos (sub_nonpos.mpr h),
    mul_zero, add_zero]

/-- On an active lower bound (`hasL = true`), inputs $t \le l$ are clamped up to $l$. -/
theorem reluLowerScalar_true_of_le {l t : ℝ} (h : t ≤ l) :
    reluLowerScalar true l t = l := by
  rw [reluLowerScalar_true, NeuralNetwork.relu_eq_self_of_nonneg (sub_nonneg.mpr h)]
  ring

/-- On an active lower bound (`hasL = true`), `reluLowerScalar true l t` equals $\max(t, l)$. -/
theorem reluLowerScalar_true_eq_max (l t : ℝ) :
    reluLowerScalar true l t = max t l := by
  rcases le_total l t with h | h
  · rw [reluLowerScalar_eq_self_of_le h, max_eq_left h]
  · rw [reluLowerScalar_true_of_le h, max_eq_right h]

/-- `reluLowerScalar` agrees unconditionally with `BoxProjection.extendedScalarBoxProj` for the
lower-ray interval $[l, +\infty]$ (or $(-\infty, +\infty)$ when `hasL = false`). -/
theorem reluLowerScalar_eq_extendedScalarBoxProj (hasL : Bool) (l t : ℝ) :
    reluLowerScalar hasL l t =
      BoxProjection.extendedScalarBoxProj (if hasL then (l : EReal) else ⊥) ⊤ t := by
  cases hasL <;> simp [reluLowerScalar_true_eq_max]

/-- On an active upper bound (`hasU = true`), inputs $t \ge u$ are clamped down to $u$. -/
theorem reluUpperScalar_true_of_ge {u t : ℝ} (h : u ≤ t) :
    reluUpperScalar true u t = u := by
  rw [reluUpperScalar_true, NeuralNetwork.relu_eq_self_of_nonneg (sub_nonneg.mpr h)]
  ring

/-- When $t \le u$, the upper-bound ReLU clamping operator leaves $t$ unchanged regardless of the
mask bit `hasU`. -/
theorem reluUpperScalar_eq_self_of_le {hasU : Bool} {u t : ℝ} (h : t ≤ u) :
    reluUpperScalar hasU u t = t := by
  rw [reluUpperScalar_def, NeuralNetwork.relu_eq_zero_of_nonpos (sub_nonpos.mpr h),
    mul_zero, sub_zero]

/-- On an active upper bound (`hasU = true`), `reluUpperScalar true u t` equals $\min(t, u)$. -/
theorem reluUpperScalar_true_eq_min (u t : ℝ) :
    reluUpperScalar true u t = min t u := by
  rcases le_total t u with h | h
  · rw [reluUpperScalar_eq_self_of_le h, min_eq_left h]
  · rw [reluUpperScalar_true_of_ge h, min_eq_right h]

/-- `reluUpperScalar` agrees unconditionally with `BoxProjection.extendedScalarBoxProj` for the
upper-ray interval $[-\infty, u]$ (or $(-\infty, +\infty)$ when `hasU = false`). -/
theorem reluUpperScalar_eq_extendedScalarBoxProj (hasU : Bool) (u t : ℝ) :
    reluUpperScalar hasU u t =
      BoxProjection.extendedScalarBoxProj ⊥ (if hasU then (u : EReal) else ⊤) t := by
  cases hasU <;> simp [reluUpperScalar_true_eq_min]

/-- When `hasL = false`, `reluBoxScalar` reduces to `reluUpperScalar`. -/
theorem reluBoxScalar_false_left (hasU : Bool) (l u t : ℝ) :
    reluBoxScalar false hasU l u t = reluUpperScalar hasU u t := by
  simp [reluBoxScalar_def]

/-- When `hasU = false`, `reluBoxScalar` reduces to `reluLowerScalar`. -/
theorem reluBoxScalar_false_right (hasL : Bool) (l u t : ℝ) :
    reluBoxScalar hasL false l u t = reluLowerScalar hasL l t := by
  simp [reluBoxScalar_def]

/-- When both bounds are active, `reluBoxScalar true true l u t` equals $\max(\min(t, u), l)$. -/
theorem reluBoxScalar_true_true_eq_max_min (l u t : ℝ) :
    reluBoxScalar true true l u t = max (min t u) l := by
  rw [reluBoxScalar_def, reluUpperScalar_true_eq_min, reluLowerScalar_true_eq_max]

/-- Two-sided ReLU clamping onto $[l, u]$ maps inputs $t \ge u$ (with $l \le u$) to $u$. -/
theorem reluBoxScalar_true_true_of_ge {l u t : ℝ} (hlu : l ≤ u) (hut : u ≤ t) :
    reluBoxScalar true true l u t = u := by
  rw [reluBoxScalar_true_true_eq_max_min, min_eq_right hut, max_eq_left hlu]

/-- Two-sided ReLU clamping fixes every point $t \in [l, u]$ for arbitrary bound masks. -/
theorem reluBoxScalar_eq_self_of_mem {hasL hasU : Bool} {l u t : ℝ} (hlt : l ≤ t) (htu : t ≤ u) :
    reluBoxScalar hasL hasU l u t = t := by
  rw [reluBoxScalar_def, reluUpperScalar_eq_self_of_le htu, reluLowerScalar_eq_self_of_le hlt]

/-- With an active lower bound and $l \le u$, inputs $t \le l$ are mapped to $l$ regardless of
whether the upper bound is active. -/
theorem reluBoxScalar_true_of_le {hasU : Bool} {l u t : ℝ} (htl : t ≤ l) (hlu : l ≤ u) :
    reluBoxScalar true hasU l u t = l := by
  rw [reluBoxScalar_def, reluUpperScalar_eq_self_of_le (htl.trans hlu),
    reluLowerScalar_true_of_le htl]

/-- `reluBoxScalar` agrees unconditionally with `BoxProjection.extendedScalarBoxProj` across all
four combinations of lower and upper bound activity masks. -/
theorem reluBoxScalar_eq_extendedScalarBoxProj (hasL hasU : Bool) (l u t : ℝ) :
    reluBoxScalar hasL hasU l u t =
      BoxProjection.extendedScalarBoxProj
        (if hasL then (l : EReal) else ⊥) (if hasU then (u : EReal) else ⊤) t := by
  cases hasL <;> cases hasU <;>
    simp [reluBoxScalar_def, reluLowerScalar_true_eq_max, reluUpperScalar_true_eq_min]

/-- Nonnegative dual inputs $t \ge 0$ are fixed by `reluDualScalar` for any row mask `isIn`. -/
theorem reluDualScalar_eq_self_of_nonneg {isIn : Bool} {t : ℝ} (ht : 0 ≤ t) :
    reluDualScalar isIn t = t := by
  rw [reluDualScalar_def, NeuralNetwork.relu_eq_zero_of_nonpos (neg_nonpos.mpr ht),
    mul_zero, add_zero]

/-- On inequality rows (`isIn = true`), nonpositive dual inputs $t \le 0$ are mapped to $0$. -/
theorem reluDualScalar_true_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    reluDualScalar true t = 0 := by
  rw [reluDualScalar_true, NeuralNetwork.relu_eq_zero_of_nonpos ht]

/-- On inequality rows (`isIn = true`), `reluDualScalar true t` equals $\max(t, 0)$. -/
theorem reluDualScalar_true_eq_max (t : ℝ) :
    reluDualScalar true t = max t 0 := by
  rw [reluDualScalar_true, NeuralNetwork.relu_def]

/-- `reluDualScalar` agrees unconditionally with `BoxProjection.extendedScalarBoxProj` for the
dual cone $[0, +\infty)$ (`isIn = true`) and the unconstrained line $(-\infty, +\infty)$
(`isIn = false`). -/
theorem reluDualScalar_eq_extendedScalarBoxProj (isIn : Bool) (t : ℝ) :
    reluDualScalar isIn t =
      BoxProjection.extendedScalarBoxProj (if isIn then (0 : EReal) else ⊥) ⊤ t := by
  cases isIn <;> simp [reluDualScalar_true_eq_max]

end ScalarProjections

/-! ### 2. Coordinatewise Extended-Box Projection Bridges and Corollaries -/

namespace QPInstance

section VectorProjections
variable {n m : ℕ}

/-- Coordinatewise ReLU lower-bound projection `M.reluLowerProj` coincides unconditionally with
`BoxProjection.extendedEuclideanBoxProj M.extLower (fun _ ↦ ⊤)`. -/
theorem reluLowerProj_eq_extendedEuclideanBoxProj (M : QPInstance n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    M.reluLowerProj x = BoxProjection.extendedEuclideanBoxProj M.extLower (fun _ ↦ ⊤) x := by
  ext i
  simp [reluLowerScalar_eq_extendedScalarBoxProj]

/-- Coordinatewise ReLU upper-bound projection `M.reluUpperProj` coincides unconditionally with
`BoxProjection.extendedEuclideanBoxProj (fun _ ↦ ⊥) M.extUpper`. -/
theorem reluUpperProj_eq_extendedEuclideanBoxProj (M : QPInstance n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    M.reluUpperProj x = BoxProjection.extendedEuclideanBoxProj (fun _ ↦ ⊥) M.extUpper x := by
  ext i
  simp [reluUpperScalar_eq_extendedScalarBoxProj]

/-- Coordinatewise two-sided ReLU box projection `M.reluBoxProj` coincides unconditionally with
`BoxProjection.extendedEuclideanBoxProj M.extLower M.extUpper`. -/
theorem reluBoxProj_eq_extendedEuclideanBoxProj (M : QPInstance n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    M.reluBoxProj x = BoxProjection.extendedEuclideanBoxProj M.extLower M.extUpper x := by
  ext i
  simp [reluBoxScalar_eq_extendedScalarBoxProj]

/-- Coordinatewise ReLU dual projection `M.reluDualProj` coincides unconditionally with
`BoxProjection.extendedEuclideanBoxProj M.dualExtLower M.dualExtUpper`. -/
theorem reluDualProj_eq_extendedEuclideanBoxProj (M : QPInstance n m)
    (y : EuclideanSpace ℝ (Fin m)) :
    M.reluDualProj y =
      BoxProjection.extendedEuclideanBoxProj M.dualExtLower M.dualExtUpper y := by
  ext j
  simp [reluDualScalar_eq_extendedScalarBoxProj]

/-- For a well-formed QP instance, `M.reluBoxProj x` always lies in the primal box. -/
theorem inPrimalBox_reluBoxProj {M : QPInstance n m} (h : M.IsWellFormed)
    (x : EuclideanSpace ℝ (Fin n)) :
    M.InPrimalBox (M.reluBoxProj x) := by
  rw [inPrimalBox_iff_mem_extendedBox, M.reluBoxProj_eq_extendedEuclideanBoxProj]
  exact BoxProjection.extendedEuclideanBoxProj_mem (M.isExtendedBox_extBounds h) x

/-- Every vector already inside the primal box is a fixed point of `M.reluBoxProj`. -/
theorem reluBoxProj_eq_self {M : QPInstance n m} {x : EuclideanSpace ℝ (Fin n)}
    (hx : M.InPrimalBox x) :
    M.reluBoxProj x = x := by
  rw [M.reluBoxProj_eq_extendedEuclideanBoxProj]
  exact BoxProjection.extendedEuclideanBoxProj_eq_self (M.inPrimalBox_iff_mem_extendedBox.mp hx)

/-- Idempotence of `M.reluBoxProj` on any well-formed QP instance. -/
theorem reluBoxProj_idem {M : QPInstance n m} (h : M.IsWellFormed)
    (x : EuclideanSpace ℝ (Fin n)) :
    M.reluBoxProj (M.reluBoxProj x) = M.reluBoxProj x :=
  M.reluBoxProj_eq_self (M.inPrimalBox_reluBoxProj h x)

/-- Hilbert-projection characterization of `M.reluBoxProj` onto the closed convex primal box
`BoxProjection.extendedBox M.extLower M.extUpper` when `M` is well-formed. -/
theorem reluBoxProj_eq_hilbertProjection {M : QPInstance n m} (h : M.IsWellFormed)
    (x : EuclideanSpace ℝ (Fin n)) :
    M.reluBoxProj x =
      GameTheory.hilbertProjection
        (BoxProjection.extendedBox M.extLower M.extUpper)
        (BoxProjection.nonempty_extendedBox_iff.mpr (M.isExtendedBox_extBounds h))
        (BoxProjection.isComplete_extendedBox M.extLower M.extUpper)
        (BoxProjection.convex_extendedBox M.extLower M.extUpper) x := by
  rw [M.reluBoxProj_eq_extendedEuclideanBoxProj]
  exact BoxProjection.extendedEuclideanBoxProj_eq_hilbertProjection
    (M.isExtendedBox_extBounds h) x

/-- Euclidean non-expansiveness ($1$-Lipschitz continuity) of `M.reluBoxProj`. -/
theorem norm_reluBoxProj_sub_le (M : QPInstance n m) (x x' : EuclideanSpace ℝ (Fin n)) :
    ‖M.reluBoxProj x - M.reluBoxProj x'‖ ≤ ‖x - x'‖ := by
  rw [M.reluBoxProj_eq_extendedEuclideanBoxProj, M.reluBoxProj_eq_extendedEuclideanBoxProj]
  exact BoxProjection.norm_extendedEuclideanBoxProj_sub_le M.extLower M.extUpper x x'

/-- Unconditional dual sign feasibility of `M.reluDualProj y` for every `M` and `y`. -/
theorem isDualVarFeasible_reluDualProj (M : QPInstance n m) (y : EuclideanSpace ℝ (Fin m)) :
    M.IsDualVarFeasible (M.reluDualProj y) := by
  rw [isDualVarFeasible_iff_mem_extendedBox, M.reluDualProj_eq_extendedEuclideanBoxProj]
  exact BoxProjection.extendedEuclideanBoxProj_mem M.isExtendedBox_dualExtBounds y

/-- Every dual-feasible vector is a fixed point of `M.reluDualProj`. -/
theorem reluDualProj_eq_self {M : QPInstance n m} {y : EuclideanSpace ℝ (Fin m)}
    (hy : M.IsDualVarFeasible y) :
    M.reluDualProj y = y := by
  rw [M.reluDualProj_eq_extendedEuclideanBoxProj]
  exact BoxProjection.extendedEuclideanBoxProj_eq_self
    (M.isDualVarFeasible_iff_mem_extendedBox.mp hy)

/-- Unconditional idempotence of `M.reluDualProj`. -/
@[simp]
theorem reluDualProj_idem (M : QPInstance n m) (y : EuclideanSpace ℝ (Fin m)) :
    M.reluDualProj (M.reluDualProj y) = M.reluDualProj y :=
  M.reluDualProj_eq_self (M.isDualVarFeasible_reluDualProj y)

/-- Hilbert-projection characterization of `M.reluDualProj` onto the closed convex dual cone
`BoxProjection.extendedBox M.dualExtLower M.dualExtUpper`. -/
theorem reluDualProj_eq_hilbertProjection (M : QPInstance n m) (y : EuclideanSpace ℝ (Fin m)) :
    M.reluDualProj y =
      GameTheory.hilbertProjection
        (BoxProjection.extendedBox M.dualExtLower M.dualExtUpper)
        (BoxProjection.nonempty_extendedBox_iff.mpr M.isExtendedBox_dualExtBounds)
        (BoxProjection.isComplete_extendedBox M.dualExtLower M.dualExtUpper)
        (BoxProjection.convex_extendedBox M.dualExtLower M.dualExtUpper) y := by
  rw [M.reluDualProj_eq_extendedEuclideanBoxProj]
  exact BoxProjection.extendedEuclideanBoxProj_eq_hilbertProjection
    M.isExtendedBox_dualExtBounds y

/-- Euclidean non-expansiveness ($1$-Lipschitz continuity) of `M.reluDualProj`. -/
theorem norm_reluDualProj_sub_le (M : QPInstance n m) (y y' : EuclideanSpace ℝ (Fin m)) :
    ‖M.reluDualProj y - M.reluDualProj y'‖ ≤ ‖y - y'‖ := by
  rw [M.reluDualProj_eq_extendedEuclideanBoxProj, M.reluDualProj_eq_extendedEuclideanBoxProj]
  exact BoxProjection.norm_extendedEuclideanBoxProj_sub_le M.dualExtLower M.dualExtUpper y y'

/-- On an equality-constrained unbounded QP (`mkEqQP`), `reluBoxProj` is the identity map. -/
@[simp]
theorem mkEqQP_reluBoxProj (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    (mkEqQP Q A b c).reluBoxProj x = x := by
  ext i
  simp

/-- On an equality-constrained unbounded QP (`mkEqQP`), `reluDualProj` is the identity map. -/
@[simp]
theorem mkEqQP_reluDualProj (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    (mkEqQP Q A b c).reluDualProj y = y := by
  ext j
  simp

/-- On an equality-constrained unbounded QP (`mkEqQP`), the primal `extendedEuclideanBoxProj` is
the identity map. -/
theorem mkEqQP_extendedEuclideanBoxProj_primal (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    BoxProjection.extendedEuclideanBoxProj
      (mkEqQP Q A b c).extLower (mkEqQP Q A b c).extUpper x = x := by
  rw [← (mkEqQP Q A b c).reluBoxProj_eq_extendedEuclideanBoxProj, mkEqQP_reluBoxProj]

/-- On an equality-constrained unbounded QP (`mkEqQP`), the dual `extendedEuclideanBoxProj` is
the identity map. -/
theorem mkEqQP_extendedEuclideanBoxProj_dual (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    BoxProjection.extendedEuclideanBoxProj
      (mkEqQP Q A b c).dualExtLower (mkEqQP Q A b c).dualExtUpper y = y := by
  rw [← (mkEqQP Q A b c).reluDualProj_eq_extendedEuclideanBoxProj, mkEqQP_reluDualProj]

end VectorProjections

end QPInstance

/-- Primal update of `pdqpStep` expressed directly via `QPInstance.reluBoxProj`. -/
theorem pdqpStep_x_eq_reluBoxProj {n m : ℕ} (M : QPInstance n m) (sched : PDQPStepSchedule)
    (k : ℕ) (s : PDQPState n m) :
    (pdqpStep M sched k s).x = M.reluBoxProj (s.x - sched.eta k •
      WithLp.toLp 2
        (M.Q *ᵥ (pdqpMidpoint (sched.beta k) s).ofLp + M.c.ofLp - M.Aᵀ *ᵥ s.y.ofLp)) := by
  rw [pdqpStep_x, M.reluBoxProj_eq_extendedEuclideanBoxProj]

/-- Dual update of `pdqpStep` expressed directly via `QPInstance.reluDualProj`. -/
theorem pdqpStep_y_eq_reluDualProj {n m : ℕ} (M : QPInstance n m) (sched : PDQPStepSchedule)
    (k : ℕ) (s : PDQPState n m) :
    (pdqpStep M sched k s).y =
      let xNext := (pdqpStep M sched k s).x
      let xExtrap := sched.theta k • (xNext - s.x) + xNext
      M.reluDualProj (s.y + sched.tau k • WithLp.toLp 2 (M.b.ofLp - M.A *ᵥ xExtrap.ofLp)) := by
  rw [pdqpStep_y, M.reluDualProj_eq_extendedEuclideanBoxProj]

/-! ### 3. Discrepancy and Counterexample for the Literal Two-Sided ReLU Formula -/

/-- Exact discrepancy between `literalReluBoxScalar` and `reluBoxScalar` when both lower and
upper bounds are active: omitting the outer upper-bound subtraction adds $\mathrm{ReLU}(t - u)$. -/
theorem literalReluBoxScalar_true_true_sub_reluBoxScalar (l u t : ℝ) :
    literalReluBoxScalar true true l u t - reluBoxScalar true true l u t =
      NeuralNetwork.relu (t - u) := by
  simp only [literalReluBoxScalar_def, reluBoxScalar_def, reluLowerScalar_true,
    reluUpperScalar_true, boolInd_true, one_mul]
  ring

/-- Counterexample on a strictly convex two-variable box-constrained QP showing that
`QPInstance.literalReluBoxProj` fails to equal `BoxProjection.extendedEuclideanBoxProj` and leaves
the primal box $[0, 1]^2$, whereas `QPInstance.reluBoxProj` projects into the primal box. -/
theorem exists_literalReluBoxProj_counterexample_fin2 :
    ∃ (M : QPInstance 2 2) (x : EuclideanSpace ℝ (Fin 2)),
      M.IsConvex ∧ M.Q.PosDef ∧
        M.literalReluBoxProj x ≠
          BoxProjection.extendedEuclideanBoxProj M.extLower M.extUpper x ∧
        ¬ M.InPrimalBox (M.literalReluBoxProj x) ∧
        M.InPrimalBox (M.reluBoxProj x) := by
  let M : QPInstance 2 2 :=
    QPInstance.mkStandardBoxQP (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      0 0 0 (fun _ ↦ 1)
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then (2 : ℝ) else 0
  have hQ : M.Q.PosDef := by
    rw [show M.Q = (1 : Matrix (Fin 2) (Fin 2) ℝ) from by simp [M],
      Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one, fun v hv ↦ ?_⟩
    have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      ext i
      fin_cases i <;> simp [h.1, h.2]
    simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, star_trivial]
    rcases hv01 with h0 | h1
    · have : 0 < v 0 * v 0 := mul_self_pos.mpr h0
      nlinarith [mul_self_nonneg (v 1)]
    · have : 0 < v 1 * v 1 := mul_self_pos.mpr h1
      nlinarith [mul_self_nonneg (v 0)]
  have hwf : M.IsWellFormed := by
    rw [QPInstance.isWellFormed_iff]; intro i _ _; simp [M]
  have hlit0 : M.literalReluBoxProj x 0 = 2 := by
    simp [M, x, literalReluBoxScalar_def, NeuralNetwork.relu_def]
  have hproj0 : BoxProjection.extendedEuclideanBoxProj M.extLower M.extUpper x 0 = 1 := by
    rw [BoxProjection.extendedEuclideanBoxProj_apply]
    simp only [M, x, QPInstance.extLower_apply, QPInstance.extUpper_apply,
      QPInstance.mkStandardBoxQP_hasLower, QPInstance.mkStandardBoxQP_hasUpper,
      QPInstance.mkStandardBoxQP_l, QPInstance.mkStandardBoxQP_u, Pi.zero_apply, ↓reduceIte,
      BoxProjection.extendedScalarBoxProj_coe_coe]
    norm_num
  refine ⟨M, x, QPInstance.isConvex_iff.mpr ⟨hQ.posSemidef, hwf⟩, hQ, ?_, ?_,
    M.inPrimalBox_reluBoxProj hwf x⟩
  · intro hEq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
    linarith [hlit0, hproj0]
  · intro hBox
    have hu0 : M.literalReluBoxProj x 0 ≤ M.u 0 :=
      (QPInstance.inPrimalBox_iff.mp hBox).2 0 (by simp [M])
    have hu_val : M.u 0 = 1 := by simp [M]
    linarith [hlit0, hu0, hu_val]

/-! ### 4. Explicit 1-Channel PDQP-Aligned Network and Trajectory Alignment -/

/-- Explicit 1-channel layer parameter assignment $\Theta_{\mathrm{PDQP}}^k$ matching step $k$ of a
PDQP step-size schedule with $1 \times 1$ identity channel-mixing weights. -/
def pdqpAlignedLayerParams (sched : PDQPStepSchedule) (k : ℕ) : PDQPNetLayerParams 1 1 where
  beta := sched.beta k
  eta := sched.eta k
  theta := sched.theta k
  tau := sched.tau k
  wXBar := 1
  wY := 1
  wTheta := 1

theorem pdqpAlignedLayerParams_def (sched : PDQPStepSchedule) (k : ℕ) :
    pdqpAlignedLayerParams sched k =
      { beta := sched.beta k, eta := sched.eta k, theta := sched.theta k, tau := sched.tau k,
        wXBar := 1, wY := 1, wTheta := 1 } := by rfl
@[simp, grind =] lemma pdqpAlignedLayerParams_beta (sched : PDQPStepSchedule) (k : ℕ) :
    (pdqpAlignedLayerParams sched k).beta = sched.beta k := by rfl
@[simp, grind =] lemma pdqpAlignedLayerParams_eta (sched : PDQPStepSchedule) (k : ℕ) :
    (pdqpAlignedLayerParams sched k).eta = sched.eta k := by rfl
@[simp, grind =] lemma pdqpAlignedLayerParams_theta (sched : PDQPStepSchedule) (k : ℕ) :
    (pdqpAlignedLayerParams sched k).theta = sched.theta k := by rfl
@[simp, grind =] lemma pdqpAlignedLayerParams_tau (sched : PDQPStepSchedule) (k : ℕ) :
    (pdqpAlignedLayerParams sched k).tau = sched.tau k := by rfl
@[simp, grind =] lemma pdqpAlignedLayerParams_wXBar (sched : PDQPStepSchedule) (k : ℕ) :
    (pdqpAlignedLayerParams sched k).wXBar = 1 := by rfl
@[simp, grind =] lemma pdqpAlignedLayerParams_wY (sched : PDQPStepSchedule) (k : ℕ) :
    (pdqpAlignedLayerParams sched k).wY = 1 := by rfl
@[simp, grind =] lemma pdqpAlignedLayerParams_wTheta (sched : PDQPStepSchedule) (k : ℕ) :
    (pdqpAlignedLayerParams sched k).wTheta = 1 := by rfl

/-- Explicit $K$-layer 1-channel `PDQPNet` realizing $K$ iterations of `PDQP` via
`pdqpAlignedLayerParams` and exact depth-2 ReLU identity MLPs (`NeuralNetwork.ANN.idRelu₁`). -/
noncomputable def pdqpAlignedNet (sched : PDQPStepSchedule) (K : ℕ) : PDQPNet 1 1 K where
  layers := fun k ↦ pdqpAlignedLayerParams sched k.val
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

theorem pdqpAlignedNet_def (sched : PDQPStepSchedule) (K : ℕ) :
    pdqpAlignedNet sched K =
      { layers := fun k ↦ pdqpAlignedLayerParams sched k.val
        fx := NeuralNetwork.ANN.idRelu₁, hfx_in := NeuralNetwork.ANN.inDim_idRelu₁
        hfx_out := NeuralNetwork.ANN.outDim_idRelu₁, fy := NeuralNetwork.ANN.idRelu₁
        hfy_in := NeuralNetwork.ANN.inDim_idRelu₁, hfy_out := NeuralNetwork.ANN.outDim_idRelu₁
        gx := NeuralNetwork.ANN.idRelu₁, hgx_in := NeuralNetwork.ANN.inDim_idRelu₁
        hgx_out := NeuralNetwork.ANN.outDim_idRelu₁, gy := NeuralNetwork.ANN.idRelu₁
        hgy_in := NeuralNetwork.ANN.inDim_idRelu₁
        hgy_out := NeuralNetwork.ANN.outDim_idRelu₁ } := by rfl
@[simp, grind =] lemma pdqpAlignedNet_layers (sched : PDQPStepSchedule) {K : ℕ} (k : Fin K) :
    (pdqpAlignedNet sched K).layers k = pdqpAlignedLayerParams sched k.val := by rfl
@[simp, grind =] lemma pdqpAlignedNet_fx (sched : PDQPStepSchedule) (K : ℕ) :
    (pdqpAlignedNet sched K).fx = NeuralNetwork.ANN.idRelu₁ := by rfl
@[simp, grind =] lemma pdqpAlignedNet_fy (sched : PDQPStepSchedule) (K : ℕ) :
    (pdqpAlignedNet sched K).fy = NeuralNetwork.ANN.idRelu₁ := by rfl
@[simp, grind =] lemma pdqpAlignedNet_gx (sched : PDQPStepSchedule) (K : ℕ) :
    (pdqpAlignedNet sched K).gx = NeuralNetwork.ANN.idRelu₁ := by rfl
@[simp, grind =] lemma pdqpAlignedNet_gy (sched : PDQPStepSchedule) (K : ℕ) :
    (pdqpAlignedNet sched K).gy = NeuralNetwork.ANN.idRelu₁ := by rfl

private lemma idRelu₁_realizeAt_apply (x : Fin 1 → ℝ) (r : Fin 1) :
    NeuralNetwork.ANN.idRelu₁.realizeAt NeuralNetwork.relu
      NeuralNetwork.ANN.inDim_idRelu₁ NeuralNetwork.ANN.outDim_idRelu₁ x r = x r :=
  congr_fun ((NeuralNetwork.ANN.realizeAt_rfl NeuralNetwork.ANN.idRelu₁ NeuralNetwork.relu x).trans
    (NeuralNetwork.ANN.realize_idRelu₁ x)) r

/-- Primal input embedding of `pdqpAlignedNet` at column `0` recovers `x₀` coordinatewise. -/
theorem pdqpAlignedNet_embedPrimal_apply (sched : PDQPStepSchedule) (K : ℕ) {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (pdqpAlignedNet sched K).embedPrimal x₀ i 0 = x₀ i := by
  rw [PDQPNet.embedPrimal_apply]; exact idRelu₁_realizeAt_apply (fun _ ↦ x₀ i) 0

/-- Primal input embedding of `pdqpAlignedNet` as an $n \times 1$ column matrix. -/
theorem pdqpAlignedNet_embedPrimal (sched : PDQPStepSchedule) (K : ℕ) {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (pdqpAlignedNet sched K).embedPrimal x₀ = Matrix.of fun i _ ↦ x₀ i := by
  ext i r; fin_cases r; simp

/-- Dual input embedding of `pdqpAlignedNet` at column `0` recovers `y₀` coordinatewise. -/
theorem pdqpAlignedNet_embedDual_apply (sched : PDQPStepSchedule) (K : ℕ) {m : ℕ}
    (y₀ : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (pdqpAlignedNet sched K).embedDual y₀ j 0 = y₀ j := by
  rw [PDQPNet.embedDual_apply]; exact idRelu₁_realizeAt_apply (fun _ ↦ y₀ j) 0

/-- Dual input embedding of `pdqpAlignedNet` as an $m \times 1$ column matrix. -/
theorem pdqpAlignedNet_embedDual (sched : PDQPStepSchedule) (K : ℕ) {m : ℕ}
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    (pdqpAlignedNet sched K).embedDual y₀ = Matrix.of fun j _ ↦ y₀ j := by
  ext j s; fin_cases s; simp

/-- Primal output decoder of `pdqpAlignedNet` extracts column `0` coordinatewise. -/
theorem pdqpAlignedNet_decodePrimal_col (sched : PDQPStepSchedule) (K : ℕ) {n : ℕ}
    (X : Matrix (Fin n) (Fin 1) ℝ) (i : Fin n) :
    (pdqpAlignedNet sched K).decodePrimal X i = X i 0 := by
  rw [PDQPNet.decodePrimal_apply]; exact idRelu₁_realizeAt_apply (fun r ↦ X i r) 0

/-- Primal output decoder of `pdqpAlignedNet` on an $n \times 1$ matrix. -/
theorem pdqpAlignedNet_decodePrimal (sched : PDQPStepSchedule) (K : ℕ) {n : ℕ}
    (X : Matrix (Fin n) (Fin 1) ℝ) :
    (pdqpAlignedNet sched K).decodePrimal X = WithLp.toLp 2 fun i ↦ X i 0 := by
  ext i; simp

/-- Dual output decoder of `pdqpAlignedNet` extracts column `0` coordinatewise. -/
theorem pdqpAlignedNet_decodeDual_col (sched : PDQPStepSchedule) (K : ℕ) {m : ℕ}
    (Y : Matrix (Fin m) (Fin 1) ℝ) (j : Fin m) :
    (pdqpAlignedNet sched K).decodeDual Y j = Y j 0 := by
  rw [PDQPNet.decodeDual_apply]; exact idRelu₁_realizeAt_apply (fun s ↦ Y j s) 0

/-- Dual output decoder of `pdqpAlignedNet` on an $m \times 1$ matrix. -/
theorem pdqpAlignedNet_decodeDual (sched : PDQPStepSchedule) (K : ℕ) {m : ℕ}
    (Y : Matrix (Fin m) (Fin 1) ℝ) :
    (pdqpAlignedNet sched K).decodeDual Y = WithLp.toLp 2 fun j ↦ Y j 0 := by
  ext j; simp

/-- Exact total neuron count $8n + 8m + K(2n + m)$ of `pdqpAlignedNet sched K` on a QP of
dimensions $(n, m)$. -/
@[simp]
theorem pdqpAlignedNet_neuronCount (sched : PDQPStepSchedule) (K n m : ℕ) :
    (pdqpAlignedNet sched K).neuronCount n m = 8 * n + 8 * m + K * (2 * n + m) := by
  rw [PDQPNet.neuronCount_def]
  simp only [pdqpAlignedNet_fx, pdqpAlignedNet_fy, pdqpAlignedNet_gx, pdqpAlignedNet_gy,
    NeuralNetwork.ANN.dims_idRelu₁, List.sum_cons, List.sum_nil]
  ring

/-- Exact learnable parameter count $28 + 7K$ of `pdqpAlignedNet sched K` (four 7-parameter
`idRelu₁` MLPs plus 7 scalar/1x1 parameters per unrolled layer). -/
@[simp]
theorem pdqpAlignedNet_paramCount (sched : PDQPStepSchedule) (K : ℕ) :
    (pdqpAlignedNet sched K).paramCount = 28 + 7 * K := by
  rw [PDQPNet.paramCount_def]
  simp only [pdqpAlignedNet_fx, pdqpAlignedNet_fy, pdqpAlignedNet_gx, pdqpAlignedNet_gy,
    NeuralNetwork.ANN.paramCount_idRelu₁]
  ring

/-- Canonical 1-channel matrix embedding of a PDQP vector state $(x, y, \bar{x})$. -/
def pdqpStateToNetState {n m : ℕ} (s : PDQPState n m) : PDQPNetState n m 1 1 where
  X := Matrix.of fun i _ ↦ s.x i
  Y := Matrix.of fun j _ ↦ s.y j
  XBar := Matrix.of fun i _ ↦ s.xBar i

theorem pdqpStateToNetState_def {n m : ℕ} (s : PDQPState n m) :
    pdqpStateToNetState s =
      { X := Matrix.of fun i _ ↦ s.x i, Y := Matrix.of fun j _ ↦ s.y j,
        XBar := Matrix.of fun i _ ↦ s.xBar i } := by rfl
@[simp, grind =] lemma pdqpStateToNetState_X {n m : ℕ} (s : PDQPState n m) :
    (pdqpStateToNetState s).X = Matrix.of fun i _ ↦ s.x i := by rfl
@[simp, grind =] lemma pdqpStateToNetState_Y {n m : ℕ} (s : PDQPState n m) :
    (pdqpStateToNetState s).Y = Matrix.of fun j _ ↦ s.y j := by rfl
@[simp, grind =] lemma pdqpStateToNetState_XBar {n m : ℕ} (s : PDQPState n m) :
    (pdqpStateToNetState s).XBar = Matrix.of fun i _ ↦ s.xBar i := by rfl

/-- Decoding an $n \times 1$ column matrix constructed from `v` recovers `v`. -/
@[simp]
theorem pdqpAlignedNet_decodePrimal_of_col (sched : PDQPStepSchedule) (K : ℕ) {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) :
    (pdqpAlignedNet sched K).decodePrimal (Matrix.of fun i _ ↦ v i) = v := by
  ext i; simp

/-- Decoding an $m \times 1$ column matrix constructed from `v` recovers `v`. -/
@[simp]
theorem pdqpAlignedNet_decodeDual_of_col (sched : PDQPStepSchedule) (K : ℕ) {m : ℕ}
    (v : EuclideanSpace ℝ (Fin m)) :
    (pdqpAlignedNet sched K).decodeDual (Matrix.of fun j _ ↦ v j) = v := by
  ext j; simp

/-- Decoding the primal channel of `pdqpStateToNetState s` recovers `s.x`. -/
theorem pdqpAlignedNet_decodePrimal_pdqpStateToNetState (sched : PDQPStepSchedule) (K : ℕ)
    {n m : ℕ} (s : PDQPState n m) :
    (pdqpAlignedNet sched K).decodePrimal (pdqpStateToNetState s).X = s.x := by simp

/-- Decoding the dual channel of `pdqpStateToNetState s` recovers `s.y`. -/
theorem pdqpAlignedNet_decodeDual_pdqpStateToNetState (sched : PDQPStepSchedule) (K : ℕ)
    {n m : ℕ} (s : PDQPState n m) :
    (pdqpAlignedNet sched K).decodeDual (pdqpStateToNetState s).Y = s.y := by simp

/-- Single-layer unrolling alignment: applying `pdqpNetLayerStep` with `pdqpAlignedLayerParams`
commutes exactly with `pdqpStateToNetState` and `pdqpStep`. -/
theorem pdqpNetLayerStep_pdqpAlignedLayerParams {n m : ℕ} (M : QPInstance n m)
    (sched : PDQPStepSchedule) (k : ℕ) (s : PDQPState n m) :
    pdqpNetLayerStep M (pdqpAlignedLayerParams sched k) (pdqpStateToNetState s) =
      pdqpStateToNetState (pdqpStep M sched k s) := by
  have hX : (pdqpNetLayerStep M (pdqpAlignedLayerParams sched k) (pdqpStateToNetState s)).X =
      (pdqpStateToNetState (pdqpStep M sched k s)).X := by
    rw [pdqpNetLayerStep_X, pdqpStateToNetState_X]
    dsimp only
    ext i r
    fin_cases r
    simp only [Fin.zero_eta, Fin.isValue, QPInstance.reluBoxProjMat_apply, Matrix.of_apply,
      pdqpStep_x_eq_reluBoxProj, QPInstance.reluBoxProj_apply, pdqpAlignedLayerParams_eta,
      pdqpAlignedLayerParams_beta, pdqpAlignedLayerParams_wXBar, pdqpAlignedLayerParams_wY,
      pdqpStateToNetState_X, pdqpStateToNetState_XBar, pdqpStateToNetState_Y, Matrix.mul_one]
    congr 1
    simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mulVec,
      dotProduct]
  have hY : (pdqpNetLayerStep M (pdqpAlignedLayerParams sched k) (pdqpStateToNetState s)).Y =
      (pdqpStateToNetState (pdqpStep M sched k s)).Y := by
    rw [pdqpNetLayerStep_Y, hX, pdqpStateToNetState_Y]
    dsimp only
    ext j r
    fin_cases r
    simp only [Fin.zero_eta, Fin.isValue, QPInstance.reluDualProjMat_apply, Matrix.of_apply,
      pdqpStep_y_eq_reluDualProj, QPInstance.reluDualProj_apply, pdqpAlignedLayerParams_tau,
      pdqpAlignedLayerParams_theta, pdqpAlignedLayerParams_wTheta, pdqpStateToNetState_X,
      pdqpStateToNetState_Y, Matrix.mul_one]
    congr 1
  have hXBar : (pdqpNetLayerStep M (pdqpAlignedLayerParams sched k) (pdqpStateToNetState s)).XBar =
      (pdqpStateToNetState (pdqpStep M sched k s)).XBar := by
    rw [pdqpNetLayerStep_XBar, hX]
    ext i r; fin_cases r; simp
  exact PDQPNetState.ext hX hY hXBar

/-- Inductive trajectory alignment from any initial primal-dual pair $(x_0, y_0)$: for every
$k \le K$, the $k$-th hidden state of `pdqpAlignedNet sched K` equals `pdqpStateToNetState` of the
$k$-th PDQP iterate. -/
theorem pdqpAlignedNet_stateSeqFrom_eq {n m : ℕ} (M : QPInstance n m)
    (sched : PDQPStepSchedule) {K : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) {k : ℕ} (hk : k ≤ K) :
    (pdqpAlignedNet sched K).stateSeqFrom M x₀ y₀ k =
      pdqpStateToNetState (pdqpIterFrom M sched x₀ y₀ k) := by
  induction k with
  | zero => ext <;> simp [pdqpAlignedNet_embedPrimal, pdqpAlignedNet_embedDual]
  | succ k ih =>
    have hk_lt : k < K := Nat.lt_of_succ_le hk
    rw [PDQPNet.stateSeqFrom_succ_of_lt _ _ _ _ hk_lt, ih hk_lt.le, pdqpAlignedNet_layers,
      pdqpNetLayerStep_pdqpAlignedLayerParams, pdqpIterFrom_succ]

/-- Zero-initialized inductive trajectory alignment: for every $k \le K$, the $k$-th hidden state
of `pdqpAlignedNet sched K` equals `pdqpStateToNetState` of `pdqpIter M sched k`. -/
theorem pdqpAlignedNet_stateSeq_eq {n m : ℕ} (M : QPInstance n m) (sched : PDQPStepSchedule)
    {K k : ℕ} (hk : k ≤ K) :
    (pdqpAlignedNet sched K).stateSeq M k = pdqpStateToNetState (pdqpIter M sched k) := by
  rw [PDQPNet.stateSeq_def, pdqpIter_def]
  exact pdqpAlignedNet_stateSeqFrom_eq M sched 0 0 hk

/-- Decoded primal-dual iterate alignment from arbitrary $(x_0, y_0)$ at every step $k \le K$. -/
theorem pdqpAlignedNet_decode_stateSeqFrom_eq {n m : ℕ} (M : QPInstance n m)
    (sched : PDQPStepSchedule) {K : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) {k : ℕ} (hk : k ≤ K) :
    ((pdqpAlignedNet sched K).decodePrimal ((pdqpAlignedNet sched K).stateSeqFrom M x₀ y₀ k).X,
      (pdqpAlignedNet sched K).decodeDual ((pdqpAlignedNet sched K).stateSeqFrom M x₀ y₀ k).Y) =
      ((pdqpIterFrom M sched x₀ y₀ k).x, (pdqpIterFrom M sched x₀ y₀ k).y) := by
  rw [pdqpAlignedNet_stateSeqFrom_eq M sched x₀ y₀ hk]; simp

/-- Decoded primal-dual iterate alignment from zero initialization at every step $k \le K$. -/
theorem pdqpAlignedNet_decode_stateSeq_eq {n m : ℕ} (M : QPInstance n m)
    (sched : PDQPStepSchedule) {K k : ℕ} (hk : k ≤ K) :
    ((pdqpAlignedNet sched K).decodePrimal ((pdqpAlignedNet sched K).stateSeq M k).X,
      (pdqpAlignedNet sched K).decodeDual ((pdqpAlignedNet sched K).stateSeq M k).Y) =
      ((pdqpIter M sched k).x, (pdqpIter M sched k).y) := by
  rw [pdqpAlignedNet_stateSeq_eq M sched hk]; simp

/-- Decoded final prediction of `pdqpAlignedNet sched K` equals the $K$-th PDQP primal-dual
iterate `((pdqpIter M sched K).x, (pdqpIter M sched K).y)`. -/
@[simp]
theorem pdqpAlignedNet_predict_eq {n m : ℕ} (M : QPInstance n m) (sched : PDQPStepSchedule)
    (K : ℕ) :
    (pdqpAlignedNet sched K).predict M = ((pdqpIter M sched K).x, (pdqpIter M sched K).y) := by
  rw [PDQPNet.predict_def, pdqpAlignedNet_stateSeq_eq M sched le_rfl]; simp

/-- Exact alignment of PDQP-Net with the PDQP algorithm: for any QP instance `M`, step-size
schedule `sched`, and horizon `K`, there exists a $K$-layer 1-channel `PDQPNet` whose decoded
trajectory reproduces the entire primal-dual iterate sequence of PDQP from zero initialization as
well as from any initial primal-dual pair $(x_0, y_0)$. -/
theorem exists_pdqpNet_aligning_pdqp {n m : ℕ} (M : QPInstance n m) (sched : PDQPStepSchedule)
    (K : ℕ) :
    ∃ net : PDQPNet 1 1 K,
      (∀ k ≤ K,
        (net.decodePrimal (net.stateSeq M k).X, net.decodeDual (net.stateSeq M k).Y) =
          ((pdqpIter M sched k).x, (pdqpIter M sched k).y)) ∧
      net.predict M = ((pdqpIter M sched K).x, (pdqpIter M sched K).y) ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ), k ≤ K →
        (net.decodePrimal (net.stateSeqFrom M x₀ y₀ k).X,
          net.decodeDual (net.stateSeqFrom M x₀ y₀ k).Y) =
          ((pdqpIterFrom M sched x₀ y₀ k).x, (pdqpIterFrom M sched x₀ y₀ k).y)) :=
  ⟨pdqpAlignedNet sched K, fun _ hk ↦ pdqpAlignedNet_decode_stateSeq_eq M sched hk,
    pdqpAlignedNet_predict_eq M sched K,
    fun x₀ y₀ _ hk ↦ pdqpAlignedNet_decode_stateSeqFrom_eq M sched x₀ y₀ hk⟩

/-- Dimension-independent alignment: for any schedule `sched` and horizon `K`, a single fixed
`PDQPNet 1 1 K` simultaneously reproduces the $K$-step PDQP trajectory across all problem
dimensions $(n, m)$, all QP instances `M`, and all initializations $(x_0, y_0)$. -/
theorem exists_uniform_pdqpNet_aligning_pdqp (sched : PDQPStepSchedule) (K : ℕ) :
    ∃ net : PDQPNet 1 1 K,
      ∀ (n m : ℕ) (M : QPInstance n m),
        (∀ k ≤ K,
          (net.decodePrimal (net.stateSeq M k).X, net.decodeDual (net.stateSeq M k).Y) =
            ((pdqpIter M sched k).x, (pdqpIter M sched k).y)) ∧
        net.predict M = ((pdqpIter M sched K).x, (pdqpIter M sched K).y) ∧
        (∀ (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ), k ≤ K →
          (net.decodePrimal (net.stateSeqFrom M x₀ y₀ k).X,
            net.decodeDual (net.stateSeqFrom M x₀ y₀ k).Y) =
            ((pdqpIterFrom M sched x₀ y₀ k).x, (pdqpIterFrom M sched x₀ y₀ k).y)) :=
  ⟨pdqpAlignedNet sched K, fun _ _ M ↦
    ⟨fun _ hk ↦ pdqpAlignedNet_decode_stateSeq_eq M sched hk,
      pdqpAlignedNet_predict_eq M sched K,
      fun x₀ y₀ _ hk ↦ pdqpAlignedNet_decode_stateSeqFrom_eq M sched x₀ y₀ hk⟩⟩

end Papers.arxiv_2412_01051
