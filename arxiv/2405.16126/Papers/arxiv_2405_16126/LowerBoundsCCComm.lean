module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, Haishan Ye, Luo Luo,
   "Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity",
   arXiv:2405.16126, https://arxiv.org/abs/2405.16126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16126.LowerBoundsCCRounds
public import Papers.arxiv_2405_16126.LowerBoundsCC
public import Papers.arxiv_2405_16126.Basic
public import Papers.arxiv_2405_16126.DFOBatchTrace
public import Papers.arxiv_2405_16126.LowerBoundsDirectSum
public import Papers.arxiv_2405_16126.LowerBoundsCCGrad

import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Convex-Concave Communication and Gradient Lower Bound (Theorem 4)

Formalization of Theorem 4 (`\label{thm:lowerboundVG1cc}`, Appendix E.2) for distributed
convex-concave minimax optimization under mean-squared $\delta$-second-order similarity,
establishing both the communication-complexity and unconditional expected local-gradient lower
bounds via direct-sum splitting with `lem_lowerboundG2cc_batch` (from `LowerBoundsCCGrad.lean`;
Theorem 5 lives in `LowerBoundsCCCombined.lean`).

## Main declarations
- `rowOwner`, `rowProj`, `rowSplitLowerMul`, `rowSplitUpperMul`: cyclic client row partition
  $B = \sum_{i=1}^{n-1} B_i$ and adjoints $B_i^\top$ with $\sum_i \|B_i y\|^2 \le 4\|y\|^2$.
- `ccCommLocalObj`, `prop_lowerccrounds2`, `lem_coordinatebound`: Proposition 3 and
  Lemma `\label{lem:coordinatebound}` for the row-split hard instance.
- `RowSplitInv`, `rowSplitLevel`, `lem_coordinate`: bottleneck invariant and
  Lemma `\label{lem:coordinate}` ($\mathbb{E}[\text{level}] \le 2 V / n$), using the batch DFO
  execution model (`LocalGradClosure`, `BatchDFORoundStep`, `BatchDFOExecution`) imported from
  `Papers.arxiv_2405_16126.DFOBatchTrace`.
- `thm_lowerboundVG1cc`: Theorem 4 ($\Omega(n + \sqrt{n}\delta D^2/\varepsilon)$ total
  communication and unconditional expected local gradient calls for all $\varepsilon > 0$
  (generalizing $0 < \varepsilon \le \delta D^2 / (16\sqrt{2 n})$), combining `lem_coordinate` /
  `twoNodeObj` with `lem_lowerboundG2cc_batch` from `LowerBoundsCCGrad.lean` via
  `LowerBoundsDirectSum.lean`; `thm_lowerboundGcc` lives in `LowerBoundsCCCombined.lean`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.16126`):
- Section 5.1 (`\label{thm:lowerboundVG1cc}`, lines 560–575).
- Appendix E.2 (`\label{def:ficc2}`–`\label{lem:coordinate}`, proof of Theorem 4, lines 1592–1667).

## Formalization notes

See `Papers/arxiv_2405_16126/README.md` (`## Formalization Notes`, Notes 4 and 6):
1. **Lower-bidiagonal orientation** (Note 4): uses $B = A^\top$ (`lowerBidiagMul`) so that
   server $e_0$ unlocks $x_0$, client `rowOwner 0` unlocks $y_0$, and each subsequent client
   `rowOwner k` unlocks $(x_k, y_k)$ in turn.
2. **Smoothness, $n \ge 2$, and mean-squared similarity** (Note 6): for $n \ge 3$, consecutive
   rows belong to distinct clients (`rowOwner (j + 1) ≠ rowOwner j`); for $n = 2$, an even/odd
   parity split (`twoNodeObj`) achieves the same lower bound; both require
   $L \ge \sqrt{n}\delta / 4$ (matching Proposition 3, line 1612) and establish
   `IsMeanSquaredSimilar`. Unconditional local-gradient lower bounds follow by taking a direct sum
   with `lem_lowerboundG2cc_batch` (when $\varepsilon \le \delta D^2/(512\sqrt{2 n})$) or using
   `coordLinObj` directly (when $\delta D^2/(512\sqrt{2 n}) < \varepsilon$).
3. **Radius vs. diameter scaling**: uses balls of radius $R = D / (2\sqrt{2})$ (or
   $D_1 = D_2 = D / \sqrt{2}$ in the direct-sum regime) so
   $\mathrm{diam}(\mathcal{X} \times \mathcal{Y}) \le D$ holds exactly.
-/

public section
open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators
namespace Papers.arxiv_2405_16126
/-! ### Row-Split Bidiagonal Operators and Pythagorean Norm Bounds -/
section RowSplitCore

/-- Cyclic client owner of coordinate row `j : ℕ` among the `n - 1` clients `1, ..., n - 1`
(never equal to server `0`). -/
@[expose] def rowOwner {n : ℕ} (hn : 2 ≤ n) (j : ℕ) : Fin n :=
  ⟨1 + j % (n - 1), by have hlt := Nat.mod_lt j (by omega : 0 < n - 1); omega⟩
/-- Definitional unfolding of `rowOwner`. -/
theorem rowOwner_val {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    (rowOwner hn j).val = 1 + j % (n - 1) := rfl
/-- `rowOwner` never returns the server index `0`. -/
theorem rowOwner_ne_zero {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    rowOwner hn j ≠ ⟨0, by omega⟩ := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [rowOwner_val] at hv; omega
/-- For $n \ge 3$, consecutive rows are owned by strictly distinct clients. -/
theorem rowOwner_succ_ne {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    rowOwner (by omega : 2 ≤ n) (j + 1) ≠ rowOwner (by omega : 2 ≤ n) j := fun h ↦ by
  have hv := congrArg Fin.val h
  simp only [rowOwner_val] at hv
  have hmod : (j + 1) % (n - 1) = j % (n - 1) := by omega
  have h1 : (j + 1) % (n - 1) = (j % (n - 1) + 1) % (n - 1) := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n - 1)]
  rw [h1] at hmod
  have hlt := Nat.mod_lt j (by omega : 0 < n - 1)
  by_cases htop : j % (n - 1) + 1 < n - 1
  · rw [Nat.mod_eq_of_lt htop] at hmod; omega
  · have heq : j % (n - 1) + 1 = n - 1 := by omega
    rw [heq, Nat.mod_self] at hmod; omega
/-- Coordinate projection onto rows owned by node `i : Fin n`. -/
@[expose] def rowProj {n d : ℕ} (hn : 2 ≤ n) (i : Fin n) (v : Vec d) : Vec d :=
  WithLp.toLp 2 fun j : Fin d ↦ if rowOwner hn j.val = i then v.ofLp j else 0
/-- Coordinatewise evaluation of `rowProj`. -/
@[simp] theorem rowProj_apply {n d : ℕ} (hn : 2 ≤ n) (i : Fin n) (v : Vec d) (j : Fin d) :
    (rowProj hn i v).ofLp j = if rowOwner hn j.val = i then v.ofLp j else 0 := rfl
/-- `rowProj` is zero on the server index `0`. -/
theorem rowProj_zero {n d : ℕ} (hn : 2 ≤ n) (v : Vec d) :
    rowProj hn ⟨0, by omega⟩ v = 0 := by
  apply WithLp.ofLp_injective 2; ext j
  simp only [rowProj_apply, rowOwner_ne_zero hn j.val, ↓reduceIte]; rfl
/-- `rowProj` is self-adjoint. -/
theorem inner_rowProj {n d : ℕ} (hn : 2 ≤ n) (i : Fin n) (x y : Vec d) :
    inner ℝ x (rowProj hn i y) = inner ℝ (rowProj hn i x) y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, rowProj_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
/-- Coordinatewise partition of unity $\sum_{i=0}^{n-1} P_i v = v$. -/
theorem sum_rowProj {n d : ℕ} (hn : 2 ≤ n) (v : Vec d) :
    ∑ i : Fin n, rowProj hn i v = v := by
  apply WithLp.ofLp_injective 2; ext j
  have hsum : (∑ i : Fin n, rowProj hn i v).ofLp j = ∑ i : Fin n, (rowProj hn i v).ofLp j := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (rowProj hn a v).ofLp j + (∑ i ∈ s, rowProj hn i v).ofLp j = _
      rw [ih]
  rw [hsum]
  simp only [rowProj_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
/-- Orthogonal Pythagorean identity $\sum_{i=0}^{n-1} \|P_i v\|^2 = \|v\|^2$. -/
theorem sum_norm_sq_rowProj {n d : ℕ} (hn : 2 ≤ n) (v : Vec d) :
    ∑ i : Fin n, ‖rowProj hn i v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, rowProj_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq : ∀ i : Fin n, (if rowOwner hn j.val = i then v.ofLp j else 0) ^ 2 =
      if rowOwner hn j.val = i then (v.ofLp j) ^ 2 else 0 := fun i ↦ by split_ifs <;> ring
  simp_rw [hsq]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
/-- Norm contraction $\|P_i v\| \le \|v\|$. -/
theorem norm_rowProj_le {n d : ℕ} (hn : 2 ≤ n) (i : Fin n) (v : Vec d) :
    ‖rowProj hn i v‖ ≤ ‖v‖ := by
  have hsq : ‖rowProj hn i v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← sum_norm_sq_rowProj hn v]
    exact Finset.single_le_sum (f := fun j : Fin n ↦ ‖rowProj hn j v‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (rowProj hn i v), norm_nonneg v]
/-- Row-split lower-bidiagonal operator $B_i y = P_i (B y)$. -/
@[expose] def rowSplitLowerMul {n d : ℕ} (hn : 2 ≤ n) (i : Fin n) (y : Vec d) : Vec d :=
  rowProj hn i (lowerBidiagMul y)
/-- Adjoint row-split upper-bidiagonal operator $B_i^\top x = B^\top (P_i x)$. -/
@[expose] def rowSplitUpperMul {n d : ℕ} (hn : 2 ≤ n) (i : Fin n) (x : Vec d) : Vec d :=
  upperBidiagMul (rowProj hn i x)
/-- Adjoint identity $\langle x, B_i y \rangle = \langle B_i^\top x, y \rangle$. -/
theorem inner_rowSplitLowerMul {n d : ℕ} (hn : 2 ≤ n) (i : Fin n) (x y : Vec d) :
    inner ℝ x (rowSplitLowerMul hn i y) = inner ℝ (rowSplitUpperMul hn i x) y := by
  rw [rowSplitLowerMul, rowSplitUpperMul, inner_rowProj, inner_lowerBidiagMul]
/-- Sum identity $\sum_{i=0}^{n-1} B_i y = B y$. -/
theorem sum_rowSplitLowerMul {n d : ℕ} (hn : 2 ≤ n) (y : Vec d) :
    ∑ i : Fin n, rowSplitLowerMul hn i y = lowerBidiagMul y :=
  sum_rowProj hn (lowerBidiagMul y)
/-- Sum-of-squares bound $\sum_i \|B_i y\|^2 \le 4 \|y\|^2$. -/
theorem sum_norm_sq_rowSplitLowerMul_le {n d : ℕ} (hn : 2 ≤ n) (y : Vec d) :
    ∑ i : Fin n, ‖rowSplitLowerMul hn i y‖ ^ 2 ≤ 4 * ‖y‖ ^ 2 := by
  rw [show (∑ i : Fin n, ‖rowSplitLowerMul hn i y‖ ^ 2) = ‖lowerBidiagMul y‖ ^ 2 from
    sum_norm_sq_rowProj hn (lowerBidiagMul y)]
  nlinarith [norm_lowerBidiagMul_le y, norm_nonneg (lowerBidiagMul y), norm_nonneg y]
/-- Sum-of-squares bound $\sum_i \|B_i^\top x\|^2 \le 4 \|x\|^2$. -/
theorem sum_norm_sq_rowSplitUpperMul_le {n d : ℕ} (hn : 2 ≤ n) (x : Vec d) :
    ∑ i : Fin n, ‖rowSplitUpperMul hn i x‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
  calc ∑ i : Fin n, ‖rowSplitUpperMul hn i x‖ ^ 2
      ≤ ∑ i : Fin n, 4 * ‖rowProj hn i x‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [rowSplitUpperMul]
          have h := norm_upperBidiagMul_le (rowProj hn i x)
          nlinarith [norm_nonneg (upperBidiagMul (rowProj hn i x)), norm_nonneg (rowProj hn i x)]
    _ = 4 * ∑ i : Fin n, ‖rowProj hn i x‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = 4 * ‖x‖ ^ 2 := by rw [sum_norm_sq_rowProj hn x]
/-- Operator norm bound $\|B_i y\| \le 2 \|y\|$. -/
theorem norm_rowSplitLowerMul_le {n d : ℕ} (hn : 2 ≤ n) (i : Fin n) (y : Vec d) :
    ‖rowSplitLowerMul hn i y‖ ≤ 2 * ‖y‖ :=
  le_trans (norm_rowProj_le hn i (lowerBidiagMul y)) (norm_lowerBidiagMul_le y)
/-- Operator norm bound $\|B_i^\top x\| \le 2 \|x\|$. -/
theorem norm_rowSplitUpperMul_le {n d : ℕ} (hn : 2 ≤ n) (i : Fin n) (x : Vec d) :
    ‖rowSplitUpperMul hn i x‖ ≤ 2 * ‖x‖ :=
  le_trans (norm_upperBidiagMul_le (rowProj hn i x)) (by linarith [norm_rowProj_le hn i x])
/-- `rowSplitLowerMul` as a continuous linear map on `Vec d`. -/
@[expose] noncomputable def rowSplitLowerCLM {n : ℕ} (hn : 2 ≤ n) (d : ℕ) (i : Fin n) :
    Vec d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap
    { toFun := rowSplitLowerMul hn i
      map_add' := fun u v ↦ WithLp.ofLp_injective 2 <| by
        ext j; simp only [rowSplitLowerMul, rowProj_apply, lowerBidiagMul_apply, PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := fun c u ↦ WithLp.ofLp_injective 2 <| by
        ext j; simp only [rowSplitLowerMul, rowProj_apply, lowerBidiagMul_apply, PiLp.smul_apply,
          smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
/-- `rowSplitUpperMul` as a continuous linear map on `Vec d`. -/
@[expose] noncomputable def rowSplitUpperCLM {n : ℕ} (hn : 2 ≤ n) (d : ℕ) (i : Fin n) :
    Vec d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap
    { toFun := rowSplitUpperMul hn i
      map_add' := fun u v ↦ WithLp.ofLp_injective 2 <| by
        ext j; simp only [rowSplitUpperMul, upperBidiagMul_apply, rowProj_apply, PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := fun c u ↦ WithLp.ofLp_injective 2 <| by
        ext j; simp only [rowSplitUpperMul, upperBidiagMul_apply, rowProj_apply, PiLp.smul_apply,
          smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
/-- Evaluation of `rowSplitLowerCLM` on a vector `y : Vec d`. -/
theorem rowSplitLowerCLM_apply {n d : ℕ} (hn : 2 ≤ n) (i : Fin n) (y : Vec d) :
    rowSplitLowerCLM hn d i y = rowSplitLowerMul hn i y := rfl
/-- Evaluation of `rowSplitUpperCLM` on a vector `x : Vec d`. -/
theorem rowSplitUpperCLM_apply {n d : ℕ} (hn : 2 ≤ n) (i : Fin n) (x : Vec d) :
    rowSplitUpperCLM hn d i x = rowSplitUpperMul hn i x := rfl

end RowSplitCore
/-! ### Row-Split Hard Instance, Proposition 3, and Coordinate Bound -/
section Prop3AndCoordBound

/-- Local linear operator $\frac{\sqrt{n}\delta}{8} B_i$ for Theorem 4. -/
@[expose] noncomputable def ccCommOp {n : ℕ} (hn : 2 ≤ n) (d : ℕ) (δ : ℝ) (i : Fin n) :
    Vec d →L[ℝ] Vec d :=
  (Real.sqrt n * δ / 8) • rowSplitLowerCLM hn d i

/-- Adjoint local linear operator $\frac{\sqrt{n}\delta}{8} B_i^\top$ for Theorem 4. -/
@[expose] noncomputable def ccCommOpAdj {n : ℕ} (hn : 2 ≤ n) (d : ℕ) (δ : ℝ) (i : Fin n) :
    Vec d →L[ℝ] Vec d :=
  (Real.sqrt n * δ / 8) • rowSplitUpperCLM hn d i
/-- Linear shift vector for `ccCommLocalObj`: $\frac{\sqrt{n}\delta R_y}{8\sqrt{d}} e_0$ on
server `i = 0`, and $0$ on all clients. -/
@[expose] noncomputable def ccCommShift {n : ℕ} (hn : 2 ≤ n) (d : ℕ) (δ Ry : ℝ) (i : Fin n) :
    Vec d :=
  if i = ⟨0, by omega⟩ then (Real.sqrt n * δ * Ry / (8 * Real.sqrt d)) • stdBasis0 d else 0
/-- Local objective $f_i$ for Theorem 4 (`\label{def:ficc2}`, transposed). -/
@[expose] noncomputable def ccCommLocalObj {n : ℕ} (hn : 2 ≤ n) (d : ℕ) (δ Ry : ℝ) (i : Fin n) :
    SaddleSpace (Vec d) (Vec d) → ℝ :=
  bilinearObj (ccCommOp hn d δ i) (ccCommShift hn d δ Ry i)
/-- Definitional unfolding of `ccCommLocalObj`. -/
theorem ccCommLocalObj_def {n : ℕ} (hn : 2 ≤ n) (d : ℕ) (δ Ry : ℝ) (i : Fin n) :
    ccCommLocalObj hn d δ Ry i = bilinearObj (ccCommOp hn d δ i) (ccCommShift hn d δ Ry i) := rfl
/-- Local $x$-gradient oracle for `ccCommLocalObj`. -/
@[expose] noncomputable def ccCommGradX {n : ℕ} (hn : 2 ≤ n) (d : ℕ) (δ Ry : ℝ) (i : Fin n)
    (_x y : Vec d) : Vec d :=
  ccCommOp hn d δ i y - ccCommShift hn d δ Ry i
/-- Local $y$-gradient oracle for `ccCommLocalObj`. -/
@[expose] noncomputable def ccCommGradY {n : ℕ} (hn : 2 ≤ n) (d : ℕ) (δ : ℝ) (i : Fin n)
    (x _y : Vec d) : Vec d :=
  ccCommOpAdj hn d δ i x
/-- Adjoint identity between `ccCommOp` and `ccCommOpAdj`. -/
theorem inner_ccCommOp {n d : ℕ} (hn : 2 ≤ n) (δ : ℝ) (i : Fin n) (x y : Vec d) :
    inner ℝ x (ccCommOp hn d δ i y) = inner ℝ (ccCommOpAdj hn d δ i x) y := by
  simp only [ccCommOp, ccCommOpAdj, smul_apply, rowSplitLowerCLM_apply, rowSplitUpperCLM_apply,
    inner_smul_right, inner_smul_left, conj_trivial, inner_rowSplitLowerMul]

/-- Exact average objective of `ccCommLocalObj` (`\label{def:fcc2}`, transposed):
$f(x, y) = \frac{\delta}{8\sqrt{n}} \langle x, B y \rangle -
\frac{\delta R_y}{8\sqrt{n d}} \langle e_0, x \rangle$. -/
theorem avgObjective_ccCommLocalObj {n d : ℕ} (hn : 2 ≤ n) (δ Ry : ℝ)
    (z : SaddleSpace (Vec d) (Vec d)) :
    avgObjective (ccCommLocalObj hn d δ Ry) z =
      (δ / (8 * Real.sqrt n)) * inner ℝ z.fst (lowerBidiagMul z.snd) -
      ((δ / (8 * Real.sqrt n)) * Ry / Real.sqrt d) * inner ℝ (stdBasis0 d) z.fst := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  rw [avgObjective_def]
  have hsum : ∑ i : Fin n, ccCommLocalObj hn d δ Ry i z =
      (Real.sqrt n * δ / 8) * inner ℝ z.fst (lowerBidiagMul z.snd) -
      (Real.sqrt n * δ * Ry / (8 * Real.sqrt d)) * inner ℝ (stdBasis0 d) z.fst := by
    simp only [ccCommLocalObj_def, bilinearObj_def, Finset.sum_sub_distrib]
    congr 1
    · simp only [ccCommOp, smul_apply, rowSplitLowerCLM_apply, inner_smul_right,
        ← Finset.mul_sum, ← inner_sum, sum_rowSplitLowerMul]
    · rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp only [ccCommShift, ↓reduceIte, inner_smul_left, conj_trivial]
      · intro i _ hi; simp only [ccCommShift, hi, ↓reduceIte, inner_zero_left]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  have h1 : (n : ℝ)⁻¹ * (Real.sqrt n * δ / 8) = δ / (8 * Real.sqrt n) := by
    field_simp [hn_pos.ne', hsn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]
  have h2 : (n : ℝ)⁻¹ * (Real.sqrt n * δ * Ry / (8 * Real.sqrt d)) =
      (δ / (8 * Real.sqrt n)) * Ry / Real.sqrt d := by
    by_cases hd0 : Real.sqrt d = 0
    · simp [hd0]
    · field_simp [hn_pos.ne', hsn_pos.ne', hd0]; rw [Real.sq_sqrt hn_pos.le]
  rw [mul_sub, ← mul_assoc, h1, ← mul_assoc, h2]

private theorem hilbert_variance_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) (v : Fin n → E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i - ((n : ℝ)⁻¹) • ∑ j : Fin n, v j‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2 := by
  set vbar : E := ((n : ℝ)⁻¹) • ∑ j : Fin n, v j
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_v : ∑ i : Fin n, v i = (n : ℝ) • vbar := by
    dsimp only [vbar]; rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
  have hexp : ∑ i : Fin n, ‖v i - vbar‖ ^ 2 = (∑ i : Fin n, ‖v i‖ ^ 2) - (n : ℝ) * ‖vbar‖ ^ 2 := by
    have hpt : ∀ i : Fin n, ‖v i - vbar‖ ^ 2 = ‖v i‖ ^ 2 - 2 * inner ℝ (v i) vbar + ‖vbar‖ ^ 2 :=
      fun i ↦ norm_sub_sq_real (v i) vbar
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
      hsum_v, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hexp]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
  nlinarith [sq_nonneg ‖vbar‖]

/-- **Proposition 3**: for $n \ge 2$, $d \ge 1$, $\delta > 0$,
$L \ge \sqrt{n}\delta / 4$, and $R_x, R_y > 0$, the row-split objectives `ccCommLocalObj` are
$L$-smooth, convex-concave, and satisfy mean-squared $\delta$-second-order similarity
(`IsMeanSquaredSimilar`), with duality gap at least
$\frac{\delta R_x R_y}{8\sqrt{n d (k + 1)}}$ on $\mathcal{F}_k$. -/
theorem prop_lowerccrounds2 {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    {δ L Rx Ry : ℝ} (hδ : 0 < δ) (hL : Real.sqrt n * δ / 4 ≤ L) (hRx : 0 < Rx) (hRy : 0 < Ry) :
    let f := ccCommLocalObj hn d δ Ry
    let F := fun i ↦ canonicalSaddleOp (f i)
    let Xset := Metric.closedBall (0 : Vec d) Rx
    let Yset := Metric.closedBall (0 : Vec d) Ry
    (∀ i, IsSmoothOp (F i) L) ∧
    (∀ i, IsConvexConcave (f i) (F i)) ∧
    IsMeanSquaredSimilar F δ ∧
    (∀ {k : ℕ}, k < d → ∀ {x y : Vec d}, x ∈ Xset → y ∈ Yset → inZeroChain k y →
      δ * Rx * Ry / (8 * Real.sqrt ((n : ℝ) * (d : ℝ) * ((k : ℝ) + 1))) ≤
        dualityGap Xset Yset (avgObjective f) (mkZ x y)) := by
  intro f F Xset Yset
  have hn_pos : (0 : ℝ) < n := by positivity
  have hL_nn : 0 ≤ L := le_trans (by positivity) hL
  refine ⟨fun i ↦ isSmoothOp_bilinearObj _ _ _ (inner_ccCommOp hn δ i) hL_nn
      (fun y ↦ by
        simp only [ccCommOp, smul_apply, rowSplitLowerCLM_apply, norm_smul,
          Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt n * δ / 8)]
        calc Real.sqrt n * δ / 8 * ‖rowSplitLowerMul hn i y‖
            ≤ Real.sqrt n * δ / 8 * (2 * ‖y‖) :=
              mul_le_mul_of_nonneg_left (norm_rowSplitLowerMul_le hn i y) (by positivity)
          _ = Real.sqrt n * δ / 4 * ‖y‖ := by ring
          _ ≤ L * ‖y‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg y))
      (fun x ↦ by
        simp only [ccCommOpAdj, smul_apply, rowSplitUpperCLM_apply, norm_smul,
          Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt n * δ / 8)]
        calc Real.sqrt n * δ / 8 * ‖rowSplitUpperMul hn i x‖
            ≤ Real.sqrt n * δ / 8 * (2 * ‖x‖) :=
              mul_le_mul_of_nonneg_left (norm_rowSplitUpperMul_le hn i x) (by positivity)
          _ = Real.sqrt n * δ / 4 * ‖x‖ := by ring
          _ ≤ L * ‖x‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg x)),
    fun i ↦ isConvexConcave_bilinearObj _ _ _ (inner_ccCommOp hn δ i), ?_,
    fun {k} hk {x y} hx hy hy_chain ↦ ?_⟩
  · intro z₁ z₂
    let Δ : Fin n → SaddleSpace (Vec d) (Vec d) := fun i ↦ F i z₁ - F i z₂
    have hdiff : ∀ i : Fin n,
        (F i z₁ - avgOp F z₁) - (F i z₂ - avgOp F z₂) =
        Δ i - ((n : ℝ)⁻¹) • ∑ j : Fin n, Δ j := fun i ↦ by
      simp only [Δ, avgOp_def, Finset.sum_sub_distrib, smul_sub]; abel
    simp_rw [hdiff]
    have hvar := hilbert_variance_le (by omega : 0 < n) Δ
    have hΔ_sq : ∀ i : Fin n, ‖Δ i‖ ^ 2 =
        (n : ℝ) * δ ^ 2 / 64 * (‖rowSplitLowerMul hn i (z₁ - z₂).snd‖ ^ 2 +
          ‖rowSplitUpperMul hn i (z₁ - z₂).fst‖ ^ 2) := fun i ↦ by
      dsimp only [Δ, F, f]
      rw [ccCommLocalObj_def, canonicalSaddleOp_bilinearObj _ _ _ (inner_ccCommOp hn δ i),
        canonicalSaddleOp_bilinearObj _ _ _ (inner_ccCommOp hn δ i), mkZ_sub, norm_mkZ_sq]
      have h1 : ccCommOp hn d δ i z₁.snd - ccCommShift hn d δ Ry i -
          (ccCommOp hn d δ i z₂.snd - ccCommShift hn d δ Ry i) =
          (Real.sqrt n * δ / 8) • rowSplitLowerMul hn i (z₁ - z₂).snd := by
        have hs : ccCommOp hn d δ i z₁.snd - ccCommOp hn d δ i z₂.snd =
            ccCommOp hn d δ i (z₁.snd - z₂.snd) := (map_sub _ _ _).symm
        calc _ = ccCommOp hn d δ i z₁.snd - ccCommOp hn d δ i z₂.snd := by abel
          _ = ccCommOp hn d δ i (z₁ - z₂).snd := hs
          _ = _ := rfl
      have h2 : -ccCommOpAdj hn d δ i z₁.fst - -ccCommOpAdj hn d δ i z₂.fst =
          -((Real.sqrt n * δ / 8) • rowSplitUpperMul hn i (z₁ - z₂).fst) := by
        have hs : ccCommOpAdj hn d δ i z₁.fst - ccCommOpAdj hn d δ i z₂.fst =
            ccCommOpAdj hn d δ i (z₁.fst - z₂.fst) := (map_sub _ _ _).symm
        calc _ = -(ccCommOpAdj hn d δ i z₁.fst - ccCommOpAdj hn d δ i z₂.fst) := by abel
          _ = -ccCommOpAdj hn d δ i (z₁ - z₂).fst := by rw [hs]; rfl
          _ = _ := rfl
      rw [h1, h2, norm_neg, norm_smul, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt n * δ / 8), mul_pow, mul_pow]
      have hsq : (Real.sqrt n * δ / 8) ^ 2 = (n : ℝ) * δ ^ 2 / 64 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
      rw [hsq]; ring
    have hsum_Δ : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δ i‖ ^ 2 ≤ δ ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
      simp_rw [hΔ_sq, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hlow := sum_norm_sq_rowSplitLowerMul_le hn (z₁ - z₂).snd
      have hup := sum_norm_sq_rowSplitUpperMul_le hn (z₁ - z₂).fst
      have hnorm : ‖z₁ - z₂‖ ^ 2 = ‖(z₁ - z₂).fst‖ ^ 2 + ‖(z₁ - z₂).snd‖ ^ 2 := norm_sq_eq _
      have hcancel : (n : ℝ)⁻¹ * ((n : ℝ) * δ ^ 2 / 64) = δ ^ 2 / 64 := by
        field_simp [hn_pos.ne']
      rw [← mul_assoc, hcancel, hnorm]
      nlinarith [sq_nonneg δ]
    exact le_trans hvar hsum_Δ
  · set c : ℝ := δ / (8 * Real.sqrt n)
    have hgap := lowerBidiag_closedBall_dualityGap_ge hd hk (by positivity : 0 < c) hRx hRy
      (fun z ↦ avgObjective_ccCommLocalObj hn δ Ry z) hx hy hy_chain
    have hsqrt_mul : Real.sqrt n * Real.sqrt ((d : ℝ) * ((k : ℝ) + 1)) =
        Real.sqrt ((n : ℝ) * (d : ℝ) * ((k : ℝ) + 1)) := by
      rw [← Real.sqrt_mul hn_pos.le, mul_assoc]
    have hlhs : c * Rx * Ry / Real.sqrt ((d : ℝ) * ((k : ℝ) + 1)) =
        δ * Rx * Ry / (8 * Real.sqrt ((n : ℝ) * (d : ℝ) * ((k : ℝ) + 1))) := by
      dsimp only [c]; rw [← hsqrt_mul]; ring
    linarith

/-- **Lemma**: explicit dimension $d \ge 3$ and threshold
$M \ge \delta D^2 / (192\sqrt{2 n}\varepsilon_0)$ forcing $\mathrm{Gap}(x, y) \ge \varepsilon_0$
for all $(x, y) \in (X \times Y) \cap (\mathbb{R}^d \times \mathcal{F}_M)$. -/
theorem lem_coordinatebound {n : ℕ} (hn : 2 ≤ n) {δ D ε₀ : ℝ}
    (hδ : 0 < δ) (hD : 0 < D) (hε₀ : 0 < ε₀)
    (hε₀_le : ε₀ ≤ δ * D ^ 2 / (128 * Real.sqrt 2 * Real.sqrt n)) :
    let d : ℕ := Nat.floor (δ * D ^ 2 / (32 * Real.sqrt 2 * Real.sqrt n * ε₀)) - 1
    let M : ℕ := (d - 1) / 2
    let R : ℝ := D / (2 * Real.sqrt 2)
    3 ≤ d ∧ 1 ≤ M ∧ M < d ∧
      δ * D ^ 2 / (192 * Real.sqrt 2 * Real.sqrt n * ε₀) ≤ (M : ℝ) ∧
      ∀ {k : ℕ}, k ≤ M → ∀ {x y : Vec d},
        x ∈ Metric.closedBall (0 : Vec d) R → y ∈ Metric.closedBall (0 : Vec d) R →
        inZeroChain k y →
        ε₀ ≤ dualityGap (Metric.closedBall 0 R) (Metric.closedBall 0 R)
          (avgObjective (ccCommLocalObj hn d δ R)) (mkZ x y) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  set α : ℝ := δ * D ^ 2 / (64 * Real.sqrt n)
  have hα : 0 < α := by positivity
  have hα_s2 : α * Real.sqrt 2 = δ * D ^ 2 / (32 * Real.sqrt 2 * Real.sqrt n) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    dsimp only [α]
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
    calc δ * D ^ 2 * Real.sqrt 2 * (32 * Real.sqrt 2 * Real.sqrt n)
        = δ * D ^ 2 * 32 * Real.sqrt n * (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = δ * D ^ 2 * (64 * Real.sqrt n) := by rw [h2]; ring
  have hratio_eq : α * Real.sqrt 2 / ε₀ = δ * D ^ 2 / (32 * Real.sqrt 2 * Real.sqrt n * ε₀) := by
    rw [hα_s2]; ring
  have hbound : ε₀ ≤ α * Real.sqrt 2 / 4 := by
    rw [hα_s2]; linarith [show δ * D ^ 2 / (32 * Real.sqrt 2 * Real.sqrt n) / 4 =
      δ * D ^ 2 / (128 * Real.sqrt 2 * Real.sqrt n) by ring]
  obtain ⟨hd3, hM1, hMd, hM_ge, hgap_k⟩ := coord_scaling_of_alpha hα hε₀ hbound
  rw [hratio_eq] at hd3 hM1 hMd hM_ge hgap_k
  refine ⟨hd3, hM1, hMd, ?_, fun {k} hk {x y} hx hy hy_chain ↦ ?_⟩
  · have : α * Real.sqrt 2 / (6 * ε₀) = δ * D ^ 2 / (192 * Real.sqrt 2 * Real.sqrt n * ε₀) := by
      rw [hα_s2]; ring
    linarith
  · set d : ℕ := Nat.floor (δ * D ^ 2 / (32 * Real.sqrt 2 * Real.sqrt n * ε₀)) - 1
    set R : ℝ := D / (2 * Real.sqrt 2)
    have hR : 0 < R := by positivity
    have h1 := (prop_lowerccrounds2 hn (by omega : 0 < d) hδ le_rfl hR hR).2.2.2
      (lt_of_le_of_lt hk hMd) hx hy hy_chain
    have hsqrt_mul : Real.sqrt ((n : ℝ) * (d : ℝ) * ((k : ℝ) + 1)) =
        Real.sqrt n * Real.sqrt ((d : ℝ) * ((k : ℝ) + 1)) := by
      rw [mul_assoc, Real.sqrt_mul hn_pos.le]
    have heq : δ * R * R / (8 * Real.sqrt ((n : ℝ) * (d : ℝ) * ((k : ℝ) + 1))) =
        α / Real.sqrt ((d : ℝ) * ((k : ℝ) + 1)) := by
      rw [mul_assoc δ R R, halfSqrtTwo_sq D, hsqrt_mul]; dsimp only [α]; ring
    linarith [hgap_k k hk]

end Prop3AndCoordBound
/-! ### Randomized Batch DFO Execution, Lemma `\label{lem:coordinate}`, and Theorem 4 -/
section RandomizedBatchProtocol

/-- Frontier invariant at level `k : ℕ` for the row-split hard instance: every node other than the
bottleneck client `rowOwner hn k` (including server `0`) lies in $\mathcal{F}_{\max(k, 1)} \times
\mathcal{F}_k$, while `rowOwner hn k` lies in $\mathcal{F}_{k+1} \times \mathcal{F}_{k+1}$. -/
@[expose] def RowSplitInv {n d : ℕ} (hn : 2 ≤ n) (k : ℕ) (M : DFOMemory n d) : Prop :=
  (∀ i : Fin n, i ≠ rowOwner hn k →
    M.memX i ≤ zeroChainSubspace d (max k 1) ∧ M.memY i ≤ zeroChainSubspace d k) ∧
  (M.memX (rowOwner hn k) ≤ zeroChainSubspace d (k + 1) ∧
    M.memY (rowOwner hn k) ≤ zeroChainSubspace d (k + 1))

private theorem rowSplitInv_localGradCall {n d : ℕ} (hn3 : 3 ≤ n) (δ Ry : ℝ) {k : ℕ}
    {M : DFOMemory n d} (hinv : RowSplitInv (by omega) k M)
    (i : Fin n) {x' y' : Vec d} (hx : x' ∈ M.memX i) (hy : y' ∈ M.memY i) :
    RowSplitInv (by omega) k
      (M.localGradCall (ccCommGradX (by omega) d δ Ry) (ccCommGradY (by omega) d δ) i x' y') := by
  have hn : 2 ≤ n := by omega
  have hgradX_mem : ∀ {r : ℕ} (hneq : i ≠ rowOwner hn r) {v : Vec d},
      inZeroChain r v → inZeroChain (max r 1) (ccCommGradX hn d δ Ry i x' v) := by
    intro r hneq v hv
    unfold ccCommGradX ccCommOp
    rw [smul_apply, rowSplitLowerCLM_apply]
    refine inZeroChain_sub ?_ ?_
    · refine inZeroChain_smul _ fun j hj ↦ ?_
      simp only [rowSplitLowerMul, rowProj_apply, lowerBidiagMul_apply]
      split_ifs with ho h0
      · exfalso
        by_cases hr : r = 0
        · rw [hr] at hneq; exact hneq (by rw [← ho, h0])
        · omega
      · by_cases hjeq : j.val = r
        · exfalso; exact hneq (by rw [← ho, hjeq])
        · have hj1 : r ≤ (⟨j.val - 1, by omega⟩ : Fin d).val := by dsimp; omega
          rw [hv j (by omega), hv ⟨j.val - 1, by omega⟩ hj1]; ring
      · rfl
    · unfold ccCommShift; split_ifs
      · refine inZeroChain_smul _ fun j hj ↦ ?_
        have hne : j.val ≠ 0 := by omega
        simp only [stdBasis0_apply, hne, ↓reduceIte]
      · exact inZeroChain_zero _
  have hgradY_mem : ∀ {r : ℕ} (hneq : i ≠ rowOwner hn r) {u : Vec d},
      inZeroChain (max r 1) u → inZeroChain r (ccCommGradY hn d δ i u y') := by
    intro r hneq u hu
    unfold ccCommGradY ccCommOpAdj
    rw [smul_apply, rowSplitUpperCLM_apply]
    refine inZeroChain_smul _ fun j hj ↦ ?_
    simp only [rowSplitUpperMul, upperBidiagMul_apply, rowProj_apply]
    split_ifs with hlt ho1 ho2 ho3
    · by_cases hjeq : j.val = 0 ∧ r = 0
      · exfalso; exact hneq (by rw [← ho1, hjeq.1, hjeq.2])
      · have hj1 : max r 1 ≤ (⟨j.val + 1, hlt⟩ : Fin d).val := by dsimp; omega
        rw [hu j (by omega), hu ⟨j.val + 1, hlt⟩ hj1]; ring
    · by_cases hjeq : j.val = 0 ∧ r = 0
      · exfalso; exact hneq (by rw [← ho1, hjeq.1, hjeq.2])
      · rw [hu j (by omega)]; ring
    · have hj1 : max r 1 ≤ (⟨j.val + 1, hlt⟩ : Fin d).val := by dsimp; omega
      rw [hu ⟨j.val + 1, hlt⟩ hj1]; ring
    · ring
    · by_cases hjeq : j.val = 0 ∧ r = 0
      · rename_i ho3; exfalso; exact hneq (by rw [← ho3, hjeq.1, hjeq.2])
      · exact hu j (by omega)
    · rfl
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · simp only [DFOMemory.localGradCall_memX, DFOMemory.localGradCall_memY]
    split_ifs with hji
    · subst hji
      have hsub := hinv.1 j hj
      exact ⟨sup_le hsub.1 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (hgradX_mem hj (hsub.2 hy)))),
        sup_le hsub.2 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (hgradY_mem hj (hsub.1 hx))))⟩
    · exact hinv.1 j hj
  · simp only [DFOMemory.localGradCall_memX, DFOMemory.localGradCall_memY]
    split_ifs with hji
    · subst hji
      have hne_succ : rowOwner hn k ≠ rowOwner hn (k + 1) := (rowOwner_succ_ne hn3 k).symm
      have hX := hgradX_mem hne_succ (hinv.2.2 hy)
      have hmax : max (k + 1) 1 = k + 1 := by omega
      rw [hmax] at hX
      have hY := hgradY_mem hne_succ
        (show inZeroChain (max (k + 1) 1) x' by rw [hmax]; exact hinv.2.1 hx)
      exact ⟨sup_le hinv.2.1 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hX)),
        sup_le hinv.2.2 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hY))⟩
    · exact hinv.2

private theorem rowSplitInv_localGradClosure {n d : ℕ} (hn3 : 3 ≤ n) (δ Ry : ℝ) {k c : ℕ}
    {M₁ M₂ : DFOMemory n d} (hinv : RowSplitInv (by omega) k M₁)
    (hclos : LocalGradClosure (ccCommGradX (by omega) d δ Ry) (ccCommGradY (by omega) d δ)
      M₁ M₂ c) :
    RowSplitInv (by omega) k M₂ := by
  induction hclos with
  | refl => exact hinv
  | step i x' y' hx hy _ ih => exact rowSplitInv_localGradCall hn3 δ Ry ih i hx hy

private theorem rowSplitInv_roundStep {n d : ℕ} (hn3 : 3 ≤ n) (δ Ry : ℝ) {k c : ℕ}
    {S : Finset (Fin n)} {M₁ M₂ : DFOMemory n d} (hinv : RowSplitInv (by omega) k M₁)
    (hstep : BatchDFORoundStep (by omega : 0 < n)
      (ccCommGradX (by omega) d δ Ry) (ccCommGradY (by omega) d δ) S M₁ M₂ c) :
    RowSplitInv (by omega) (if rowOwner (by omega) k ∈ S then k + 1 else k) M₂ := by
  have hn : 2 ≤ n := by omega
  have hall_of : ∀ {M : DFOMemory n d}, RowSplitInv hn k M →
      ∀ i : Fin n, M.memX i ≤ zeroChainSubspace d (k + 1) ∧
        M.memY i ≤ zeroChainSubspace d (k + 1) := fun {M} hM i ↦ by
    by_cases hi : i = rowOwner hn k
    · subst hi; exact hM.2
    · exact ⟨le_trans (hM.1 i hi).1 (fun _ hv ↦ inZeroChain_mono (by omega) hv),
        le_trans (hM.1 i hi).2 (fun _ hv ↦ inZeroChain_mono (Nat.le_succ k) hv)⟩
  have hS2C : ∀ {M : DFOMemory n d}, RowSplitInv hn k M →
      RowSplitInv hn k (M.commServerToClient (by omega) S) := fun {M} hM ↦ by
    have h0 := hM.1 ⟨0, by omega⟩ (rowOwner_ne_zero hn k).symm
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simp only [DFOMemory.commServerToClient_memX, DFOMemory.commServerToClient_memY]
      split_ifs
      · exact ⟨sup_le (hM.1 i hi).1 h0.1, sup_le (hM.1 i hi).2 h0.2⟩
      · exact hM.1 i hi
    · simp only [DFOMemory.commServerToClient_memX, DFOMemory.commServerToClient_memY]
      split_ifs
      · exact ⟨sup_le hM.2.1 (le_trans h0.1 (fun _ hv ↦ inZeroChain_mono (by omega) hv)),
          sup_le hM.2.2 (le_trans h0.2 (fun _ hv ↦ inZeroChain_mono (Nat.le_succ k) hv))⟩
      · exact hM.2
  have hC2S : ∀ {M : DFOMemory n d}, RowSplitInv hn k M →
      RowSplitInv hn (if rowOwner hn k ∈ S then k + 1 else k)
        (M.commClientToServer (by omega) S) := fun {M} hM ↦ by
    by_cases hmem : rowOwner hn k ∈ S
    · simp only [hmem, ↓reduceIte, RowSplitInv, show max (k + 1) 1 = k + 1 by omega]
      have hall := hall_of hM
      have hall' : ∀ i : Fin n, (M.commClientToServer (by omega) S).memX i ≤
            zeroChainSubspace d (k + 1) ∧
          (M.commClientToServer (by omega) S).memY i ≤ zeroChainSubspace d (k + 1) := fun i ↦ by
        simp only [DFOMemory.commClientToServer_memX, DFOMemory.commClientToServer_memY]
        split_ifs
        · exact ⟨sup_le (hall _).1 (Finset.sup_le fun j _ ↦ (hall j).1),
            sup_le (hall _).2 (Finset.sup_le fun j _ ↦ (hall j).2)⟩
        · exact hall i
      exact ⟨fun i _ ↦ hall' i,
        ⟨le_trans (hall' _).1 (fun _ hv ↦ inZeroChain_mono (Nat.le_succ _) hv),
         le_trans (hall' _).2 (fun _ hv ↦ inZeroChain_mono (Nat.le_succ _) hv)⟩⟩
    · simp only [hmem, ↓reduceIte]
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · simp only [DFOMemory.commClientToServer_memX, DFOMemory.commClientToServer_memY]
        split_ifs
        · exact ⟨sup_le (hM.1 _ (rowOwner_ne_zero hn k).symm).1
              (Finset.sup_le fun j hj ↦ (hM.1 j (fun h ↦ hmem (h ▸ hj))).1),
            sup_le (hM.1 _ (rowOwner_ne_zero hn k).symm).2
              (Finset.sup_le fun j hj ↦ (hM.1 j (fun h ↦ hmem (h ▸ hj))).2)⟩
        · exact hM.1 i hi
      · simp only [DFOMemory.commClientToServer_memX, DFOMemory.commClientToServer_memY,
          rowOwner_ne_zero hn k, ↓reduceIte]
        exact hM.2
  have hmono : ∀ {M : DFOMemory n d}, RowSplitInv hn k M →
      RowSplitInv hn (if rowOwner hn k ∈ S then k + 1 else k) M := fun {M} hM ↦ by
    by_cases hmem : rowOwner hn k ∈ S
    · simp only [hmem, ↓reduceIte, RowSplitInv, show max (k + 1) 1 = k + 1 by omega]
      have hall := hall_of hM
      exact ⟨fun i _ ↦ hall i,
        ⟨le_trans (hall _).1 (fun _ hv ↦ inZeroChain_mono (Nat.le_succ _) hv),
         le_trans (hall _).2 (fun _ hv ↦ inZeroChain_mono (Nat.le_succ _) hv)⟩⟩
    · simp only [hmem, ↓reduceIte]; exact hM
  cases hstep with
  | clientToServer hclos => exact rowSplitInv_localGradClosure hn3 δ Ry (hC2S hinv) hclos
  | serverToClient hclos =>
    exact hmono (rowSplitInv_localGradClosure hn3 δ Ry (hS2C hinv) hclos)
  | bidirectional h1 h2 =>
    exact rowSplitInv_localGradClosure hn3 δ Ry
      (hC2S (rowSplitInv_localGradClosure hn3 δ Ry (hS2C hinv) h1)) h2

/-- Prefix-adapted frontier coordinate counter for an $R$-round batch DFO outcome: increments by
$1$ at round `r` precisely when the bottleneck client `rowOwner hn (level r)` is sampled in
`ω r`. -/
@[expose] def rowSplitLevel {n R : ℕ} (hn : 2 ≤ n) (bs : Fin R → ℕ)
    (ω : BatchDFOOutcome (by omega : 0 < n) bs) : (r : ℕ) → r ≤ R → ℕ
  | 0, _ => 0
  | r + 1, hr =>
      let prev := rowSplitLevel hn bs ω r (by omega)
      if rowOwner hn prev ∈ (ω ⟨r, hr⟩).val then prev + 1 else prev

private theorem rowSplitLevel_prefix_dep {n R : ℕ} (hn : 2 ≤ n) (bs : Fin R → ℕ)
    (r : ℕ) (hr : r ≤ R) {ω₁ ω₂ : BatchDFOOutcome (by omega : 0 < n) bs}
    (hpre : ∀ j : Fin R, j.val < r → ω₁ j = ω₂ j) :
    rowSplitLevel hn bs ω₁ r hr = rowSplitLevel hn bs ω₂ r hr := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [rowSplitLevel]
    rw [ih (by omega) (fun j hj ↦ hpre j (by omega)), hpre ⟨r, hr⟩ (Nat.lt_succ_self r)]

private theorem rowSplitLevel_cast_eq_sum {n R : ℕ} (hn : 2 ≤ n) (bs : Fin R → ℕ)
    (ω : BatchDFOOutcome (by omega : 0 < n) bs) (r : ℕ) (hr : r ≤ R) :
    (rowSplitLevel hn bs ω r hr : ℝ) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ j.val < r),
        if rowOwner hn (rowSplitLevel hn bs ω j.val (le_of_lt j.isLt)) ∈ (ω j).val
        then (1 : ℝ) else 0 := by
  induction r with
  | zero => simp [rowSplitLevel]
  | succ r ih =>
    have hfilt : Finset.univ.filter (fun j : Fin R ↦ j.val < r + 1) =
        insert ⟨r, hr⟩ (Finset.univ.filter (fun j : Fin R ↦ j.val < r)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hj; by_cases h : j.val = r
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (by omega)
      · rintro (rfl | hj)
        · exact Nat.lt_succ_self r
        · omega
    have hnot : (⟨r, hr⟩ : Fin R) ∉ Finset.univ.filter (fun j : Fin R ↦ j.val < r) := by simp
    rw [hfilt, Finset.sum_insert hnot, ← ih (by omega)]
    simp only [rowSplitLevel]
    split_ifs <;> push_cast <;> ring

/-- **Lemma**: For $n \ge 3$ and any $R$-round randomized batch DFO
execution on `ccCommLocalObj` with batch sizes $1 \le b_r \le n$, on every outcome `ω` the
server's final $y$-memory lies in $\mathcal{F}_{\mathrm{rowSplitLevel}(\omega)}$, and
$\mathbb{E}[\mathrm{rowSplitLevel}] \le \frac{2}{n} \sum_{r=0}^{R-1} b_r$. -/
theorem lem_coordinate {n d R : ℕ} (hn : 3 ≤ n) (δ Ry : ℝ) (bs : Fin R → ℕ)
    (hbs1 : ∀ r, 1 ≤ bs r) (hbsn : ∀ r, bs r ≤ n)
    (exec : BatchDFOExecution (by omega : 0 < n) bs
      (ccCommGradX (by omega) d δ Ry) (ccCommGradY (by omega) d δ)) :
    (∀ ω : BatchDFOOutcome (by omega : 0 < n) bs,
      (exec.mem R le_rfl ω).memY ⟨0, by omega⟩ ≤
        zeroChainSubspace d (rowSplitLevel (by omega) bs ω R le_rfl)) ∧
    batchDFOExp (by omega : 0 < n) bs
      (fun ω ↦ (rowSplitLevel (by omega) bs ω R le_rfl : ℝ)) ≤
      2 * (∑ r : Fin R, (bs r : ℝ)) / (n : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  refine ⟨fun ω ↦ ?_, ?_⟩
  · have hinv : ∀ r (hr : r ≤ R),
        RowSplitInv hn2 (rowSplitLevel hn2 bs ω r hr) (exec.mem r hr ω) := by
      intro r; induction r with
      | zero =>
        intro _
        have h0 : RowSplitInv hn2 0 (DFOMemory.init n d) :=
          ⟨fun _ _ ↦ ⟨bot_le, bot_le⟩, ⟨bot_le, bot_le⟩⟩
        exact rowSplitInv_localGradClosure hn δ Ry h0 (exec.hinit ω)
      | succ r ih =>
        intro hr
        exact rowSplitInv_roundStep hn δ Ry (ih (by omega)) (exec.hstep ⟨r, hr⟩ ω)
    exact ((hinv R le_rfl).1 ⟨0, by omega⟩ (rowOwner_ne_zero hn2 _).symm).2
  · have hsum_eq : (fun ω : BatchDFOOutcome (by omega : 0 < n) bs ↦
        (rowSplitLevel hn2 bs ω R le_rfl : ℝ)) =
      fun ω ↦ ∑ r : Fin R,
        if rowOwner hn2 (rowSplitLevel hn2 bs ω r.val (le_of_lt r.isLt)) ∈ (ω r).val
        then (1 : ℝ) else 0 := by
      funext ω
      rw [rowSplitLevel_cast_eq_sum hn2 bs ω R le_rfl]
      have hfilt : Finset.univ.filter (fun j : Fin R ↦ j.val < R) = Finset.univ := by
        ext j; simp
      rw [hfilt]
    rw [hsum_eq]
    exact batchDFOExp_sum_adapted_hits_le hn2 bs hbs1 hbsn
      (fun r ω ↦ rowOwner hn2 (rowSplitLevel hn2 bs ω r.val (le_of_lt r.isLt)))
      (fun _ _ ↦ rowOwner_ne_zero hn2 _)
      (fun r ω₁ ω₂ hpre ↦ congrArg (rowOwner hn2)
        (rowSplitLevel_prefix_dep hn2 bs r.val (le_of_lt r.isLt) hpre))

private noncomputable def twoNodeOp (d : ℕ) (c : ℝ) (i : Fin 2) : Vec d →L[ℝ] Vec d :=
  if i.val = 0 then c • lowerBidiagParCLM 0 d else c • lowerBidiagParCLM 1 d
private noncomputable def twoNodeOpAdj (d : ℕ) (c : ℝ) (i : Fin 2) : Vec d →L[ℝ] Vec d :=
  if i.val = 0 then c • upperBidiagParCLM 0 d else c • upperBidiagParCLM 1 d
private noncomputable def twoNodeShift (d : ℕ) (c Ry : ℝ) (i : Fin 2) : Vec d :=
  if i.val = 0 then (2 * c * Ry / Real.sqrt d) • stdBasis0 d else 0
private noncomputable def twoNodeObj (d : ℕ) (c Ry : ℝ) (i : Fin 2) :
    SaddleSpace (Vec d) (Vec d) → ℝ :=
  bilinearObj (twoNodeOp d c i) (twoNodeShift d c Ry i)
private lemma inner_twoNodeOp (d : ℕ) (c : ℝ) (i : Fin 2) (x y : Vec d) :
    inner ℝ x (twoNodeOp d c i y) = inner ℝ (twoNodeOpAdj d c i x) y := by
  unfold twoNodeOp twoNodeOpAdj
  split_ifs <;>
    simp only [smul_apply, lowerBidiagParCLM_apply, upperBidiagParCLM_apply,
      inner_smul_right, inner_smul_left, conj_trivial, inner_lowerBidiagParMul]
private lemma avgObjective_twoNodeObj (d : ℕ) (c Ry : ℝ)
    (z : SaddleSpace (Vec d) (Vec d)) :
    avgObjective (twoNodeObj d c Ry) z =
      bilinearObj (c • lowerBidiagCLM d) ((c * Ry / Real.sqrt d) • stdBasis0 d) z := by
  rw [avgObjective_def, Fin.sum_univ_two]
  simp only [twoNodeObj, twoNodeOp, twoNodeShift, bilinearObj_def, Fin.val_zero, ↓reduceIte,
    Fin.val_one, one_ne_zero, inner_zero_left, sub_zero, smul_apply, lowerBidiagParCLM_apply,
    lowerBidiagCLM_apply, inner_smul_right, inner_smul_left, conj_trivial]
  have hadd : inner ℝ z.fst (lowerBidiagEvenMul z.snd) +
      inner ℝ z.fst (lowerBidiagOddMul z.snd) = 2 * inner ℝ z.fst (lowerBidiagMul z.snd) := by
    rw [← inner_add_right, lowerBidiagEvenMul_add_oddMul, inner_smul_right]
  change (2 : ℝ)⁻¹ * ((c * inner ℝ z.fst (lowerBidiagEvenMul z.snd) -
      2 * c * Ry / Real.sqrt d * inner ℝ (stdBasis0 d) z.fst) +
      c * inner ℝ z.fst (lowerBidiagOddMul z.snd)) = _
  linear_combination (2 : ℝ)⁻¹ * c * hadd

private lemma twoNodeObj_assumptions {d : ℕ} (hd : 0 < d) {c L δ Rx Ry : ℝ}
    (hc : 0 < c) (hL : (5 / 2 : ℝ) * c ≤ L) (hδ : (9 / 2 : ℝ) * c ≤ δ)
    (hRx : 0 < Rx) (hRy : 0 < Ry) :
    let f := twoNodeObj d c Ry
    let F := fun i ↦ canonicalSaddleOp (f i)
    let Xset := Metric.closedBall (0 : Vec d) Rx
    let Yset := Metric.closedBall (0 : Vec d) Ry
    (∀ i, IsSmoothOp (F i) L) ∧
    (∀ i, IsConvexConcave (f i) (F i)) ∧
    IsMeanSquaredSimilar F δ ∧
    (∀ {k : ℕ}, k < d → ∀ {x y : Vec d}, x ∈ Xset → y ∈ Yset → inZeroChain k y →
      c * Rx * Ry / Real.sqrt ((d : ℝ) * ((k : ℝ) + 1)) ≤
        dualityGap Xset Yset (avgObjective f) (mkZ x y)) := by
  intro f F Xset Yset
  have hnorm_op : ∀ i (y : Vec d), ‖twoNodeOp d c i y‖ ≤ (5 / 2 : ℝ) * c * ‖y‖ := by
    intro i y; unfold twoNodeOp; split_ifs
    · rw [smul_apply, norm_smul, Real.norm_of_nonneg hc.le, lowerBidiagParCLM_apply]
      nlinarith [norm_lowerBidiagParMul_le (p := 0) y]
    · rw [smul_apply, norm_smul, Real.norm_of_nonneg hc.le, lowerBidiagParCLM_apply]
      nlinarith [norm_lowerBidiagParMul_le (p := 1) y]
  have hnorm_adj : ∀ i (x : Vec d), ‖twoNodeOpAdj d c i x‖ ≤ (5 / 2 : ℝ) * c * ‖x‖ := by
    intro i x; unfold twoNodeOpAdj; split_ifs
    · rw [smul_apply, norm_smul, Real.norm_of_nonneg hc.le, upperBidiagParCLM_apply]
      nlinarith [norm_upperBidiagParMul_le (p := 0) x]
    · rw [smul_apply, norm_smul, Real.norm_of_nonneg hc.le, upperBidiagParCLM_apply]
      nlinarith [norm_upperBidiagParMul_le (p := 1) x]
  have hL_nn : 0 ≤ L := le_trans (by positivity) hL
  have hsmooth : ∀ i, IsSmoothOp (F i) L := fun i ↦
    isSmoothOp_bilinearObj _ _ _ (inner_twoNodeOp d c i) hL_nn
      (fun y ↦ le_trans (hnorm_op i y) (mul_le_mul_of_nonneg_right hL (norm_nonneg y)))
      (fun x ↦ le_trans (hnorm_adj i x) (mul_le_mul_of_nonneg_right hL (norm_nonneg x)))
  have hcc : ∀ i, IsConvexConcave (f i) (F i) := fun i ↦
    isConvexConcave_bilinearObj _ _ _ (inner_twoNodeOp d c i)
  have hadj_avg : ∀ x y : Vec d,
      inner ℝ x ((c • lowerBidiagCLM d) y) = inner ℝ ((c • upperBidiagCLM d) x) y := fun x y ↦ by
    simp only [smul_apply, lowerBidiagCLM_apply, upperBidiagCLM_apply,
      inner_smul_right, inner_smul_left, conj_trivial, inner_lowerBidiagMul]
  have hss : IsSecondOrderSimilar f δ := by
    refine ⟨fun i ↦ differentiable_bilinearObj _ _ _ (inner_twoNodeOp d c i),
      fun i ↦ differentiable_gradient_bilinearObj _ _ _ (inner_twoNodeOp d c i), fun i z ↦ ?_⟩
    have havg_fn : avgObjective f =
        bilinearObj (c • lowerBidiagCLM d) ((c * Ry / Real.sqrt d) • stdBasis0 d) :=
      funext (avgObjective_twoNodeObj d c Ry)
    dsimp only [f]
    rw [twoNodeObj, hessianOp_bilinearObj _ _ _ (inner_twoNodeOp d c i), havg_fn,
      hessianOp_bilinearObj _ _ _ hadj_avg]
    have h1 := norm_bilinearHessianCLM_le _ _ (by positivity : (0 : ℝ) ≤ (5 / 2) * c)
      (hnorm_op i) (hnorm_adj i)
    have h2 : ‖bilinearHessianCLM (c • lowerBidiagCLM d) (c • upperBidiagCLM d)‖ ≤ 2 * c :=
      norm_bilinearHessianCLM_le _ _ (by positivity)
        (fun y ↦ by
          rw [smul_apply, norm_smul, Real.norm_of_nonneg hc.le, lowerBidiagCLM_apply]
          nlinarith [norm_lowerBidiagMul_le y, norm_nonneg y])
        (fun x ↦ by
          rw [smul_apply, norm_smul, Real.norm_of_nonneg hc.le, upperBidiagCLM_apply]
          nlinarith [norm_upperBidiagMul_le x, norm_nonneg x])
    have htri := norm_sub_le (bilinearHessianCLM (twoNodeOp d c i) (twoNodeOpAdj d c i))
      (bilinearHessianCLM (c • lowerBidiagCLM d) (c • upperBidiagCLM d))
    linarith
  refine ⟨hsmooth, hcc, isMeanSquaredSimilar_of_secondOrderSimilar (by norm_num : 0 < 2) hss,
    fun {k} hk {x y} hx hy hy_chain ↦ ?_⟩
  exact lowerBidiag_closedBall_dualityGap_ge hd hk hc hRx hRy
    (fun z ↦ by
      have h := avgObjective_twoNodeObj d c Ry z
      simp only [bilinearObj_def, smul_apply, lowerBidiagCLM_apply, inner_smul_right,
        inner_smul_left, conj_trivial] at h
      exact h)
    hx hy hy_chain

private lemma twoNode_zero_chain {d k : ℕ} (c Ry : ℝ) (i : Fin 2) {x y : Vec d}
    (hx : inZeroChain k x) (hy : inZeroChain k y) :
    inZeroChain (if (i.val = 0 ∧ k % 2 = 0) ∨ (i.val ≠ 0 ∧ k % 2 = 1) then k + 1 else k)
      (gradient (twoNodeObj d c Ry i) (mkZ x y)).fst ∧
    inZeroChain (if (i.val = 0 ∧ k % 2 = 0) ∨ (i.val ≠ 0 ∧ k % 2 = 1) then k + 1 else k)
      (gradient (twoNodeObj d c Ry i) (mkZ x y)).snd := by
  rw [twoNodeObj, gradient_bilinearObj _ _ _ (inner_twoNodeOp d c i)]
  simp only [mkZ_fst, mkZ_snd]
  have hupper : ∀ p, inZeroChain k (upperBidiagParMul p x) := fun p j hj ↦ by
    simp only [upperBidiagParMul_apply]; split_ifs with h
    · rw [hx j hj, hx ⟨j.val + 1, h.1⟩ (by dsimp; omega)]; ring
    · exact hx j hj
  have hlower : ∀ p r, (k % 2 = p → k + 1 ≤ r) → (k % 2 ≠ p → k ≤ r) →
      inZeroChain r (lowerBidiagParMul p y) := fun p r h1 h2 j hj ↦ by
    simp only [lowerBidiagParMul_apply]; split_ifs with h
    · have hge : k ≤ j.val := by
        by_cases hkp : k % 2 = p <;> [have := h1 hkp; have := h2 hkp] <;> omega
      have hj1 : k ≤ (⟨j.val - 1, by omega⟩ : Fin d).val := by
        dsimp; by_cases hkp : k % 2 = p <;> [have := h1 hkp; have := h2 hkp] <;> omega
      rw [hy j hge, hy ⟨j.val - 1, by omega⟩ hj1]; ring
    · exact hy j (by by_cases hkp : k % 2 = p <;> [have := h1 hkp; have := h2 hkp] <;> omega)
  have he0 : ∀ r, 1 ≤ r → inZeroChain r (stdBasis0 d) := fun r hr j hj ↦ by
    simp only [stdBasis0_apply, show j.val ≠ 0 by omega, ↓reduceIte]
  unfold twoNodeOp twoNodeOpAdj twoNodeShift
  split_ifs with hact hi0 hi0'
  · simp only [smul_apply, lowerBidiagParCLM_apply, upperBidiagParCLM_apply]
    exact ⟨inZeroChain_sub (inZeroChain_smul _ (hlower 0 (k + 1) (fun _ ↦ le_rfl) (by omega)))
        (inZeroChain_smul _ (he0 (k + 1) (by omega))),
      inZeroChain_smul _ (inZeroChain_mono (Nat.le_succ k) (hupper 0))⟩
  · simp only [sub_zero, smul_apply, lowerBidiagParCLM_apply, upperBidiagParCLM_apply]
    exact ⟨inZeroChain_smul _ (hlower 1 (k + 1) (fun _ ↦ le_rfl) (by omega)),
      inZeroChain_smul _ (inZeroChain_mono (Nat.le_succ k) (hupper 1))⟩
  · have hkp : k % 2 ≠ 0 := fun h ↦ hact (Or.inl ⟨hi0', h⟩)
    have hge1 : 1 ≤ k := by omega
    simp only [smul_apply, lowerBidiagParCLM_apply, upperBidiagParCLM_apply]
    exact ⟨inZeroChain_sub (inZeroChain_smul _ (hlower 0 k (fun h ↦ absurd h hkp) (fun _ ↦ le_rfl)))
        (inZeroChain_smul _ (he0 k hge1)),
      inZeroChain_smul _ (hupper 0)⟩
  · have hkp : k % 2 ≠ 1 := fun h ↦ hact (Or.inr ⟨hi0', h⟩)
    simp only [sub_zero, smul_apply, lowerBidiagParCLM_apply, upperBidiagParCLM_apply]
    exact ⟨inZeroChain_smul _ (hlower 1 k (fun h ↦ absurd h hkp) (fun _ ↦ le_rfl)),
      inZeroChain_smul _ (hupper 1)⟩

private lemma twoNode_localGradClosure {d : ℕ} (c Ry : ℝ) {M₁ M₂ : DFOMemory 2 d} {cnt : ℕ}
    (k : ℕ)
    (hM₁ : ∀ j : Fin 2, M₁.memX j ≤ zeroChainSubspace d k ∧ M₁.memY j ≤ zeroChainSubspace d k)
    (hc : LocalGradClosure
      (fun i x y ↦ (gradient (twoNodeObj d c Ry i) (mkZ x y)).fst)
      (fun i x y ↦ (gradient (twoNodeObj d c Ry i) (mkZ x y)).snd) M₁ M₂ cnt) :
    ∀ j : Fin 2, M₂.memX j ≤ zeroChainSubspace d (k + 1) ∧
      M₂.memY j ≤ zeroChainSubspace d (k + 1) := by
  let tgt : ℕ → Fin 2 → ℕ := fun m j ↦ if (m % 2 = 0 ↔ j.val = 0) then m + 1 else m
  have hinv : ∀ j : Fin 2, M₂.memX j ≤ zeroChainSubspace d (tgt k j) ∧
      M₂.memY j ≤ zeroChainSubspace d (tgt k j) := by
    induction hc with
    | refl => exact fun j ↦
        ⟨le_trans (hM₁ j).1 (fun _ hv ↦ inZeroChain_mono (by dsimp [tgt]; split_ifs <;> omega) hv),
         le_trans (hM₁ j).2 (fun _ hv ↦ inZeroChain_mono (by dsimp [tgt]; split_ifs <;> omega) hv)⟩
    | @step B' cnt'' i x' y' hx hy _ ih =>
      intro j; simp only [DFOMemory.localGradCall_memX, DFOMemory.localGradCall_memY]
      split_ifs with hji
      · subst hji
        have hzc := twoNode_zero_chain (d := d) (k := tgt k j) c Ry j
          ((ih j).1 hx) ((ih j).2 hy)
        have hnot : ¬((j.val = 0 ∧ tgt k j % 2 = 0) ∨ (j.val ≠ 0 ∧ tgt k j % 2 = 1)) := by
          dsimp [tgt]; split_ifs <;> omega
        simp only [hnot, ↓reduceIte] at hzc
        exact ⟨sup_le (ih j).1 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzc.1)),
          sup_le (ih j).2 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzc.2))⟩
      · exact ih j
  exact fun j ↦
    ⟨le_trans (hinv j).1 (fun _ hv ↦ inZeroChain_mono (by dsimp [tgt]; split_ifs <;> omega) hv),
     le_trans (hinv j).2 (fun _ hv ↦ inZeroChain_mono (by dsimp [tgt]; split_ifs <;> omega) hv)⟩

private lemma twoNode_roundStep {d : ℕ} (c Ry : ℝ) {S : Finset (Fin 2)}
    {M₁ M₂ : DFOMemory 2 d} {cnt : ℕ} (m : ℕ)
    (hM₁ : ∀ j : Fin 2, M₁.memX j ≤ zeroChainSubspace d m ∧ M₁.memY j ≤ zeroChainSubspace d m)
    (hstep : BatchDFORoundStep (by norm_num : 0 < 2)
      (fun i x y ↦ (gradient (twoNodeObj d c Ry i) (mkZ x y)).fst)
      (fun i x y ↦ (gradient (twoNodeObj d c Ry i) (mkZ x y)).snd) S M₁ M₂ cnt) :
    ∀ j : Fin 2, M₂.memX j ≤ zeroChainSubspace d (m + 2) ∧
      M₂.memY j ≤ zeroChainSubspace d (m + 2) := by
  have hcomm : ∀ {k : ℕ} {A : DFOMemory 2 d},
      (∀ j : Fin 2, A.memX j ≤ zeroChainSubspace d k ∧ A.memY j ≤ zeroChainSubspace d k) →
      (∀ j : Fin 2, (A.commClientToServer (by norm_num : 0 < 2) S).memX j ≤
          zeroChainSubspace d k ∧
        (A.commClientToServer (by norm_num : 0 < 2) S).memY j ≤ zeroChainSubspace d k) ∧
      (∀ j : Fin 2, (A.commServerToClient (by norm_num : 0 < 2) S).memX j ≤
          zeroChainSubspace d k ∧
        (A.commServerToClient (by norm_num : 0 < 2) S).memY j ≤ zeroChainSubspace d k) :=
    fun hA ↦ ⟨fun j ↦ by
        simp only [DFOMemory.commClientToServer_memX, DFOMemory.commClientToServer_memY]; split_ifs
        · exact ⟨sup_le (hA _).1 (Finset.sup_le fun l _ ↦ (hA l).1),
            sup_le (hA _).2 (Finset.sup_le fun l _ ↦ (hA l).2)⟩
        · exact hA j,
      fun j ↦ by
        simp only [DFOMemory.commServerToClient_memX, DFOMemory.commServerToClient_memY]; split_ifs
        · exact ⟨sup_le (hA j).1 (hA _).1, sup_le (hA j).2 (hA _).2⟩
        · exact hA j⟩
  have hmono : ∀ {k : ℕ} {A : DFOMemory 2 d},
      (∀ j : Fin 2, A.memX j ≤ zeroChainSubspace d (k + 1) ∧
        A.memY j ≤ zeroChainSubspace d (k + 1)) →
      ∀ j : Fin 2, A.memX j ≤ zeroChainSubspace d (k + 2) ∧
        A.memY j ≤ zeroChainSubspace d (k + 2) := fun hA j ↦
    ⟨le_trans (hA j).1 (fun _ hv ↦ inZeroChain_mono (by omega) hv),
     le_trans (hA j).2 (fun _ hv ↦ inZeroChain_mono (by omega) hv)⟩
  cases hstep with
  | clientToServer hc => exact hmono (twoNode_localGradClosure c Ry m (hcomm hM₁).1 hc)
  | serverToClient hc => exact hmono (twoNode_localGradClosure c Ry m (hcomm hM₁).2 hc)
  | bidirectional h1 h2 =>
    exact twoNode_localGradClosure c Ry (m + 1)
      (hcomm (twoNode_localGradClosure c Ry m (hcomm hM₁).2 h1)).1 h2

private lemma twoNode_batchDFO_mem {d R : ℕ} (c Ry : ℝ) (bs : Fin R → ℕ)
    (exec : BatchDFOExecution (by norm_num : 0 < 2) bs
      (fun i x y ↦ (gradient (twoNodeObj d c Ry i) (mkZ x y)).fst)
      (fun i x y ↦ (gradient (twoNodeObj d c Ry i) (mkZ x y)).snd))
    (ω : BatchDFOOutcome (by norm_num : 0 < 2) bs) :
    ∀ (r : ℕ) (hr : r ≤ R) (j : Fin 2),
      (exec.mem r hr ω).memX j ≤ zeroChainSubspace d (2 * r + 1) ∧
      (exec.mem r hr ω).memY j ≤ zeroChainSubspace d (2 * r + 1) := by
  intro r; induction r with
  | zero =>
    intro _
    exact twoNode_localGradClosure c Ry 0 (fun _ ↦ ⟨bot_le, bot_le⟩) (exec.hinit ω)
  | succ r ih =>
    intro hr
    simpa only [show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by omega] using
      twoNode_roundStep c Ry (2 * r + 1) (ih (by omega)) (exec.hstep ⟨r, hr⟩ ω)

private lemma batchDFOExp_le {n R : ℕ} (hn : 0 < n) (bs : Fin R → ℕ)
    {g h : BatchDFOOutcome hn bs → ℝ} (hle : ∀ ω, g ω ≤ h ω) :
    batchDFOExp hn bs g ≤ batchDFOExp hn bs h := by
  have hprod_pos : 0 < ∏ r : Fin R, ((batchSampleSpace hn (bs r)).card : ℝ) :=
    Finset.prod_pos fun r _ ↦ Nat.cast_pos.mpr (batchSampleSpace_card_pos hn)
  rw [batchDFOExp_def, batchDFOExp_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ hle ω)
    (inv_nonneg.mpr hprod_pos.le)

private lemma coordLin_totalGrads_mem {n d R : ℕ} (hn : 0 < n) (hd : n ≤ d) (M : ℝ)
    (bs : Fin R → ℕ)
    (exec : BatchDFOExecution hn bs
      (fun i x y ↦ (gradient (coordLinObj d hd M i) (mkZ x y)).fst)
      (fun i x y ↦ (gradient (coordLinObj d hd M i) (mkZ x y)).snd))
    (ω : BatchDFOOutcome hn bs) :
    ∃ S : Finset (Fin n), S.card ≤ exec.totalGrads ω ∧
      ∀ j : Fin n, (exec.mem R le_rfl ω).memX j ≤
        Submodule.span ℝ (S.image (coordLinBasis d hd)) := by
  let P : ℕ → DFOMemory n d → Prop := fun m Mem ↦ ∃ S : Finset (Fin n), S.card ≤ m ∧
    ∀ j : Fin n, Mem.memX j ≤ Submodule.span ℝ (S.image (coordLinBasis d hd))
  have hclos : ∀ {m c : ℕ} {M₁ M₂ : DFOMemory n d}, P m M₁ →
      LocalGradClosure (fun i x y ↦ (gradient (coordLinObj d hd M i) (mkZ x y)).fst)
        (fun i x y ↦ (gradient (coordLinObj d hd M i) (mkZ x y)).snd) M₁ M₂ c →
      P (m + c) M₂ := fun hM hc ↦ by
    induction hc with
    | refl => simpa using hM
    | @step _ _ i _ _ _ _ _ ih =>
      obtain ⟨S, _, hmem⟩ := ih
      refine ⟨insert i S, le_trans (Finset.card_insert_le i S) (by omega), fun j ↦ ?_⟩
      have hmono := Submodule.span_mono (R := ℝ) (M := Vec d) (Finset.coe_subset.mpr
        (Finset.image_subset_image (f := coordLinBasis d hd) (Finset.subset_insert i S)))
      simp only [DFOMemory.localGradCall_memX]; split_ifs with hji
      · subst hji; refine sup_le (le_trans (hmem j) hmono)
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
        rw [gradient_coordLinObj, mkZ_fst]
        exact Submodule.smul_mem _ M
          (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_insert_self j S)))
      · exact le_trans (hmem j) hmono
  have hcomm : ∀ {m : ℕ} {Mem : DFOMemory n d} (S_c : Finset (Fin n)), P m Mem →
      P m (Mem.commClientToServer hn S_c) ∧ P m (Mem.commServerToClient hn S_c) :=
    fun _ ⟨S, hcard, hmem⟩ ↦ ⟨⟨S, hcard, fun j ↦ by
        simp only [DFOMemory.commClientToServer_memX]; split_ifs
        · exact sup_le (hmem _) (Finset.sup_le fun l _ ↦ hmem l)
        · exact hmem j⟩, ⟨S, hcard, fun j ↦ by
        simp only [DFOMemory.commServerToClient_memX]; split_ifs
        · exact sup_le (hmem j) (hmem _)
        · exact hmem j⟩⟩
  have hround : ∀ {m cnt : ℕ} {S : Finset (Fin n)} {M₁ M₂ : DFOMemory n d}, P m M₁ →
      BatchDFORoundStep hn (fun i x y ↦ (gradient (coordLinObj d hd M i) (mkZ x y)).fst)
        (fun i x y ↦ (gradient (coordLinObj d hd M i) (mkZ x y)).snd) S M₁ M₂ cnt →
      P (m + cnt) M₂ := fun hM hstep ↦ by
    cases hstep with
    | clientToServer hc => exact hclos (hcomm _ hM).1 hc
    | serverToClient hc => exact hclos (hcomm _ hM).2 hc
    | bidirectional h1 h2 =>
      simpa [add_assoc] using hclos (hcomm _ (hclos (hcomm _ hM).2 h1)).1 h2
  have hind : ∀ r (hr : r ≤ R), P (exec.initGrads ω +
      ∑ s ∈ Finset.univ.filter (fun s : Fin R ↦ s.val < r), exec.roundGrads s ω)
      (exec.mem r hr ω) := by
    intro r; induction r with
    | zero =>
      intro _; simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, add_zero]
      simpa only [zero_add] using
        hclos (⟨∅, by simp, fun _ ↦ bot_le⟩ : P 0 (DFOMemory.init n d)) (exec.hinit ω)
    | succ r ih =>
      intro hr
      have hfilt : Finset.univ.filter (fun s : Fin R ↦ s.val < r + 1) =
          insert ⟨r, hr⟩ (Finset.univ.filter (fun s : Fin R ↦ s.val < r)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun _ ↦ if h : s.val = r then Or.inl (Fin.ext h) else Or.inr (by omega),
          fun h ↦ h.elim (fun h ↦ h ▸ Nat.lt_succ_self r) (fun _ ↦ by omega)⟩
      rw [hfilt, Finset.sum_insert (by simp)]
      rw [show exec.initGrads ω + (exec.roundGrads ⟨r, hr⟩ ω +
            ∑ s ∈ Finset.univ.filter (fun s : Fin R ↦ s.val < r), exec.roundGrads s ω) =
          (exec.initGrads ω +
            ∑ s ∈ Finset.univ.filter (fun s : Fin R ↦ s.val < r), exec.roundGrads s ω) +
          exec.roundGrads ⟨r, hr⟩ ω by omega]
      exact hround (ih (by omega)) (exec.hstep ⟨r, hr⟩ ω)
  have hfilt : Finset.univ.filter (fun s : Fin R ↦ s.val < R) = Finset.univ :=
    Finset.filter_eq_self.mpr fun s _ ↦ s.isLt
  simpa only [BatchDFOExecution.totalGrads_def, hfilt] using hind R le_rfl

private lemma directSum_comm_grad_lowerbound {n d₁ d₂ : ℕ} (hn : 0 < n)
    {δ L D₁ D₂ D T ε : ℝ} (hδ : 0 ≤ δ) (hD : 0 ≤ D) (hsq : D₁ ^ 2 + D₂ ^ 2 ≤ D ^ 2) (hd₁ : 3 ≤ d₁)
    {f₁ : Fin n → SaddleSpace (Vec d₁) (Vec d₁) → ℝ} {X₁ Y₁ : Set (Vec d₁)}
    (hf₁ : ∀ i, Differentiable ℝ (f₁ i))
    (hX₁ne : X₁.Nonempty) (hX₁cl : IsClosed X₁) (hX₁cv : Convex ℝ X₁)
    (hY₁ne : Y₁.Nonempty) (hY₁cl : IsClosed Y₁) (hY₁cv : Convex ℝ Y₁)
    (hD₁ : HasDiameterBound (prodConstraint X₁ Y₁) D₁)
    (hsm₁ : ∀ i, IsSmoothOp (canonicalSaddleOp (f₁ i)) L)
    (hcc₁ : ∀ i, IsConvexConcave (f₁ i) (canonicalSaddleOp (f₁ i)))
    (hmss₁ : IsMeanSquaredSimilar (fun i ↦ canonicalSaddleOp (f₁ i)) δ)
    {f₂ : Fin n → SaddleSpace (Vec d₂) (Vec d₂) → ℝ} {X₂ Y₂ : Set (Vec d₂)}
    (hf₂ : ∀ i, Differentiable ℝ (f₂ i))
    (hX₂ne : X₂.Nonempty) (hX₂cl : IsClosed X₂) (hX₂cv : Convex ℝ X₂)
    (hY₂ne : Y₂.Nonempty) (hY₂cl : IsClosed Y₂) (hY₂cv : Convex ℝ Y₂)
    (hD₂ : HasDiameterBound (prodConstraint X₂ Y₂) D₂)
    (hsm₂ : ∀ i, IsSmoothOp (canonicalSaddleOp (f₂ i)) L)
    (hcc₂ : ∀ i, IsConvexConcave (f₂ i) (canonicalSaddleOp (f₂ i)))
    (hmss₂ : IsMeanSquaredSimilar (fun i ↦ canonicalSaddleOp (f₂ i)) 0)
    (hbound₁ : ∀ {R : ℕ} (bs : Fin R → ℕ), (∀ r, 1 ≤ bs r) → (∀ r, bs r ≤ n) →
      ∀ (exec₁ : BatchDFOExecution hn bs (fun i x y ↦ (gradient (f₁ i) (mkZ x y)).fst)
          (fun i x y ↦ (gradient (f₁ i) (mkZ x y)).snd))
        (out₁ : BatchDFOOutcome hn bs → SaddleSpace (Vec d₁) (Vec d₁)),
        (∀ ω, out₁ ω ∈ prodConstraint X₁ Y₁) →
        (∀ ω, (out₁ ω).fst ∈ (exec₁.mem R le_rfl ω).memX ⟨0, hn⟩) →
        (∀ ω, (out₁ ω).snd ∈ (exec₁.mem R le_rfl ω).memY ⟨0, hn⟩) → (∑ r : Fin R, (bs r : ℝ)) ≤ T →
        ε ≤ batchDFOExp hn bs (fun ω ↦ dualityGap X₁ Y₁ (avgObjective f₁) (out₁ ω)))
    (hbound₂ : ∀ {R : ℕ} (bs : Fin R → ℕ)
      (exec₂ : BatchDFOExecution hn bs (fun i x y ↦ (gradient (f₂ i) (mkZ x y)).fst)
        (fun i x y ↦ (gradient (f₂ i) (mkZ x y)).snd))
      (out₂ : BatchDFOOutcome hn bs → SaddleSpace (Vec d₂) (Vec d₂)),
      (∀ ω, out₂ ω ∈ prodConstraint X₂ Y₂) →
      (∀ ω, (out₂ ω).fst ∈ (exec₂.mem R le_rfl ω).memX ⟨0, hn⟩) →
      (∀ ω, (out₂ ω).snd ∈ (exec₂.mem R le_rfl ω).memY ⟨0, hn⟩) →
      batchDFOExp hn bs (fun ω ↦ (exec₂.totalGrads ω : ℝ)) ≤ T →
      ε ≤ batchDFOExp hn bs (fun ω ↦ dualityGap X₂ Y₂ (avgObjective f₂) (out₂ ω))) :
    ∃ (d : ℕ) (f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ) (Xset Yset : Set (Vec d)),
      3 ≤ d ∧ Xset.Nonempty ∧ IsClosed Xset ∧ Convex ℝ Xset ∧
      Yset.Nonempty ∧ IsClosed Yset ∧ Convex ℝ Yset ∧
      HasDiameterBound (prodConstraint Xset Yset) D ∧
      (∀ i, Differentiable ℝ (f i)) ∧
      (∀ i, IsSmoothOp (canonicalSaddleOp (f i)) L) ∧
      (∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i))) ∧
      IsMeanSquaredSimilar (fun i ↦ canonicalSaddleOp (f i)) δ ∧
      (∀ {R : ℕ} (bs : Fin R → ℕ), (∀ r, 1 ≤ bs r) → (∀ r, bs r ≤ n) →
        ∀ (exec : BatchDFOExecution hn bs (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
            (fun i x y ↦ (gradient (f i) (mkZ x y)).snd))
          (out : BatchDFOOutcome hn bs → SaddleSpace (Vec d) (Vec d)),
          (∀ ω, out ω ∈ prodConstraint Xset Yset) →
          (∀ ω, (out ω).fst ∈ (exec.mem R le_rfl ω).memX ⟨0, hn⟩) →
          (∀ ω, (out ω).snd ∈ (exec.mem R le_rfl ω).memY ⟨0, hn⟩) →
          (((∑ r : Fin R, (bs r : ℝ)) ≤ T →
            ε ≤ batchDFOExp hn bs (fun ω ↦ dualityGap Xset Yset (avgObjective f) (out ω))) ∧
          (batchDFOExp hn bs (fun ω ↦ (exec.totalGrads ω : ℝ)) ≤ T →
            ε ≤ batchDFOExp hn bs (fun ω ↦ dualityGap Xset Yset (avgObjective f) (out ω))))) := by
  let f : Fin n → SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂)) → ℝ :=
    fun i ↦ directSumObj (f₁ i) (f₂ i)
  let Xset : Set (Vec (d₁ + d₂)) := directSumSet X₁ X₂
  let Yset : Set (Vec (d₁ + d₂)) := directSumSet Y₁ Y₂
  have hmss : IsMeanSquaredSimilar (fun i ↦ canonicalSaddleOp (f i)) δ := by
    simpa only [max_eq_left hδ] using
      isMeanSquaredSimilar_directSumObj hf₁ hf₂ hmss₁ hmss₂ hδ le_rfl
  refine ⟨d₁ + d₂, f, Xset, Yset, by omega,
    directSumSet_nonempty hX₁ne hX₂ne, directSumSet_isClosed hX₁cl hX₂cl,
    directSumSet_convex hX₁cv hX₂cv, directSumSet_nonempty hY₁ne hY₂ne,
    directSumSet_isClosed hY₁cl hY₂cl, directSumSet_convex hY₁cv hY₂cv,
    directSumSet_hasDiameterBound hD₁ hD₂ hD hsq,
    fun i ↦ ((hf₁ i).comp (saddleSplitFst d₁ d₂).differentiable).add
      ((hf₂ i).comp (saddleSplitSnd d₁ d₂).differentiable),
    fun i ↦ isSmoothOp_directSumObj (hf₁ i) (hf₂ i) (hsm₁ i) (hsm₂ i),
    fun i ↦ isConvexConcave_directSumObj (hf₁ i) (hf₂ i) (hcc₁ i) (hcc₂ i),
    hmss, fun {R} bs hbs1 hbsn exec out hout houtX houtY ↦ ?_⟩
  have havg : avgObjective f = directSumObj (avgObjective f₁) (avgObjective f₂) :=
    funext (avgObjective_directSumObj f₁ f₂)
  have havg_cc₁ := isConvexConcave_avgObjective hcc₁
  have havg_cc₂ := isConvexConcave_avgObjective hcc₂
  have hgap_split : ∀ ω, dualityGap Xset Yset (avgObjective f) (out ω) =
      dualityGap X₁ Y₁ (avgObjective f₁) (saddleSplitFst d₁ d₂ (out ω)) +
      dualityGap X₂ Y₂ (avgObjective f₂) (saddleSplitSnd d₁ d₂ (out ω)) := fun ω ↦ by
    rw [havg]
    exact dualityGap_directSumObj_eq havg_cc₁ havg_cc₂ hX₁ne hY₁ne hX₂ne hY₂ne hD₁ hD₂ (out ω)
  have hgap₁_nn : ∀ ω, 0 ≤ dualityGap X₁ Y₁ (avgObjective f₁) (saddleSplitFst d₁ d₂ (out ω)) :=
    fun ω ↦ dualityGap_nonneg_of_convexConcave_bounded havg_cc₁ hD₁
      ⟨by rw [saddleSplitFst_fst]; exact (hout ω).1.1,
       by rw [saddleSplitFst_snd]; exact (hout ω).2.1⟩
  have hgap₂_nn : ∀ ω, 0 ≤ dualityGap X₂ Y₂ (avgObjective f₂) (saddleSplitSnd d₁ d₂ (out ω)) :=
    fun ω ↦ dualityGap_nonneg_of_convexConcave_bounded havg_cc₂ hD₂
      ⟨by rw [saddleSplitSnd_fst]; exact (hout ω).1.2,
       by rw [saddleSplitSnd_snd]; exact (hout ω).2.2⟩
  have hsplitFst_grad : ∀ i x y, saddleSplitFst d₁ d₂ (gradient (f i) (mkZ x y)) =
      gradient (f₁ i) (mkZ (splitFst d₁ d₂ x) (splitFst d₁ d₂ y)) := fun i x y ↦ by
    change saddleSplitFst d₁ d₂ (gradient (directSumObj (f₁ i) (f₂ i)) (mkZ x y)) = _
    rw [gradient_directSumObj (hf₁ i) (hf₂ i), map_add, saddleSplitFst_saddleEmbedFst,
      saddleSplitFst_saddleEmbedSnd, add_zero, saddleSplitFst_mkZ]
  have hsplitSnd_grad : ∀ i x y, saddleSplitSnd d₁ d₂ (gradient (f i) (mkZ x y)) =
      gradient (f₂ i) (mkZ (splitSnd d₁ d₂ x) (splitSnd d₁ d₂ y)) := fun i x y ↦ by
    change saddleSplitSnd d₁ d₂ (gradient (directSumObj (f₁ i) (f₂ i)) (mkZ x y)) = _
    rw [gradient_directSumObj (hf₁ i) (hf₂ i), map_add, saddleSplitSnd_saddleEmbedFst,
      saddleSplitSnd_saddleEmbedSnd, zero_add, saddleSplitSnd_mkZ]
  refine ⟨fun hV ↦ ?_, fun hC ↦ ?_⟩
  · have h₁ := hbound₁ bs hbs1 hbsn
      (exec.mapSplitFst (g₁X := fun i x y ↦ (gradient (f₁ i) (mkZ x y)).fst)
        (g₁Y := fun i x y ↦ (gradient (f₁ i) (mkZ x y)).snd)
        (fun i x y ↦ by
          rw [← saddleSplitFst_fst]; exact congrArg WithLp.fst (hsplitFst_grad i x y))
        (fun i x y ↦ by
          rw [← saddleSplitFst_snd]; exact congrArg WithLp.snd (hsplitFst_grad i x y)))
      (fun ω ↦ saddleSplitFst d₁ d₂ (out ω))
      (fun ω ↦ by
        rw [mem_prodConstraint_iff, saddleSplitFst_fst, saddleSplitFst_snd]
        exact ⟨(hout ω).1.1, (hout ω).2.1⟩)
      (fun ω ↦ by
        rw [saddleSplitFst_fst, BatchDFOExecution.mapSplitFst_mem, DFOMemory.mapSplitFst_memX]
        exact Submodule.mem_map_of_mem (houtX ω))
      (fun ω ↦ by
        rw [saddleSplitFst_snd, BatchDFOExecution.mapSplitFst_mem, DFOMemory.mapSplitFst_memY]
        exact Submodule.mem_map_of_mem (houtY ω)) hV
    exact le_trans h₁ (batchDFOExp_le hn bs fun ω ↦ by rw [hgap_split ω]; linarith [hgap₂_nn ω])
  · have h₂ := hbound₂ bs
      (exec.mapSplitSnd (g₂X := fun i x y ↦ (gradient (f₂ i) (mkZ x y)).fst)
        (g₂Y := fun i x y ↦ (gradient (f₂ i) (mkZ x y)).snd)
        (fun i x y ↦ by
          rw [← saddleSplitSnd_fst]; exact congrArg WithLp.fst (hsplitSnd_grad i x y))
        (fun i x y ↦ by
          rw [← saddleSplitSnd_snd]; exact congrArg WithLp.snd (hsplitSnd_grad i x y)))
      (fun ω ↦ saddleSplitSnd d₁ d₂ (out ω))
      (fun ω ↦ by
        rw [mem_prodConstraint_iff, saddleSplitSnd_fst, saddleSplitSnd_snd]
        exact ⟨(hout ω).1.2, (hout ω).2.2⟩)
      (fun ω ↦ by
        rw [saddleSplitSnd_fst, BatchDFOExecution.mapSplitSnd_mem, DFOMemory.mapSplitSnd_memX]
        exact Submodule.mem_map_of_mem (houtX ω))
      (fun ω ↦ by
        rw [saddleSplitSnd_snd, BatchDFOExecution.mapSplitSnd_mem, DFOMemory.mapSplitSnd_memY]
        exact Submodule.mem_map_of_mem (houtY ω))
      (by rw [BatchDFOExecution.mapSplitSnd_totalGrads]; exact hC)
    exact le_trans h₂ (batchDFOExp_le hn bs fun ω ↦ by rw [hgap_split ω]; linarith [hgap₁_nn ω])

/-- **Theorem 4**: For $n \ge 2$, $\delta > 0$,
$L \ge \sqrt{n}\delta / 4$, $D > 0$, and $\varepsilon > 0$ (generalizing the source assumption
$0 < \varepsilon \le \delta D^2 / (16\sqrt{2 n})$ to all $\varepsilon > 0$),
there exists a differentiable (`Differentiable ℝ (f i)`) hard instance satisfying
$L$-smoothness, convex-concavity, diameter $\le D$, and `IsMeanSquaredSimilar F δ`, such that any
randomized batch DFO execution with total communication or expected local gradient calls at most
$n/8 + \sqrt{n}\delta D^2 / (3072\sqrt{2}\varepsilon) = \Omega(n + \sqrt{n}\delta D^2 /
\varepsilon)$ incurs expected duality gap at least $\varepsilon$. -/
theorem thm_lowerboundVG1cc {n : ℕ} (hn : 2 ≤ n) {δ L D ε : ℝ}
    (hδ : 0 < δ) (hL : Real.sqrt n * δ / 4 ≤ L) (hD : 0 < D) (hε : 0 < ε) :
    ∃ (d : ℕ) (f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ)
      (Xset Yset : Set (Vec d)),
      3 ≤ d ∧
      Xset.Nonempty ∧ IsClosed Xset ∧ Convex ℝ Xset ∧
      Yset.Nonempty ∧ IsClosed Yset ∧ Convex ℝ Yset ∧
      HasDiameterBound (prodConstraint Xset Yset) D ∧
      (∀ i, Differentiable ℝ (f i)) ∧
      (∀ i, IsSmoothOp (canonicalSaddleOp (f i)) L) ∧
      (∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i))) ∧
      IsMeanSquaredSimilar (fun i ↦ canonicalSaddleOp (f i)) δ ∧
      (∀ {R : ℕ} (bs : Fin R → ℕ), (∀ r, 1 ≤ bs r) → (∀ r, bs r ≤ n) →
        ∀ (exec : BatchDFOExecution (by omega : 0 < n) bs
            (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
            (fun i x y ↦ (gradient (f i) (mkZ x y)).snd))
          (out : BatchDFOOutcome (by omega : 0 < n) bs → SaddleSpace (Vec d) (Vec d)),
          (∀ ω, out ω ∈ prodConstraint Xset Yset) →
          (∀ ω, (out ω).fst ∈ (exec.mem R le_rfl ω).memX ⟨0, by omega⟩) →
          (∀ ω, (out ω).snd ∈ (exec.mem R le_rfl ω).memY ⟨0, by omega⟩) →
          (((∑ r : Fin R, (bs r : ℝ)) ≤
              (n : ℝ) / 8 + Real.sqrt n * δ * D ^ 2 / (3072 * Real.sqrt 2 * ε) →
            ε ≤ batchDFOExp (by omega : 0 < n) bs
              (fun ω ↦ dualityGap Xset Yset (avgObjective f) (out ω))) ∧
          (batchDFOExp (by omega : 0 < n) bs (fun ω ↦ (exec.totalGrads ω : ℝ)) ≤
              (n : ℝ) / 8 + Real.sqrt n * δ * D ^ 2 / (3072 * Real.sqrt 2 * ε) →
            ε ≤ batchDFOExp (by omega : 0 < n) bs
              (fun ω ↦ dualityGap Xset Yset (avgObjective f) (out ω))))) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  by_cases hε_band : δ * D ^ 2 / (512 * Real.sqrt 2 * Real.sqrt n) < ε
  · set d : ℕ := max n 3
    have hd_n : n ≤ d := le_max_left n 3
    set Rrad : ℝ := D / (2 * Real.sqrt 2)
    have hR : 0 < Rrad := by positivity
    set M : ℝ := 4 * (n : ℝ) * Real.sqrt n * ε / Rrad
    obtain ⟨hsmooth, hcc, hss⟩ := coordLinObj_assumptions d hd_n (M := M) hL_pos.le hδ.le
    refine ⟨d, coordLinObj d hd_n M, Metric.closedBall 0 Rrad, Metric.closedBall 0 Rrad,
      le_max_right n 3, Metric.nonempty_closedBall.mpr hR.le, Metric.isClosed_closedBall,
      convex_closedBall 0 Rrad, Metric.nonempty_closedBall.mpr hR.le, Metric.isClosed_closedBall,
      convex_closedBall 0 Rrad, closedBall_prod_hasDiameterBound hD,
      fun i ↦ differentiable_bilinearObj 0 0 _ (fun _ _ ↦ by simp), hsmooth, hcc,
      isMeanSquaredSimilar_of_secondOrderSimilar (by omega : 0 < n) hss,
      fun {R} bs _ hbsn exec out hout houtX _ ↦ ?_⟩
    have hT_lt : (n : ℝ) / 8 + Real.sqrt n * δ * D ^ 2 / (3072 * Real.sqrt 2 * ε) <
        (7 / 24 : ℝ) * (n : ℝ) := by
      have h1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity)).mp hε_band) hsn_pos
      have hsqn : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have hmul2 : Real.sqrt n * δ * D ^ 2 < ((n : ℝ) / 6) * (3072 * Real.sqrt 2 * ε) := by
        linear_combination h1 + (512 * Real.sqrt 2 * ε) * hsqn
      linarith [(div_lt_iff₀ (by positivity : 0 < 3072 * Real.sqrt 2 * ε)).mpr hmul2]
    have hM_eq : M * Rrad / (2 * (n : ℝ) * Real.sqrt n) = 2 * ε := by
      dsimp only [M]; field_simp [hR.ne', hn_pos.ne', hsn_pos.ne']; ring
    refine ⟨fun hV ↦ ?_, fun hC ↦ ?_⟩
    · have h1V_nat : 1 + ∑ r : Fin R, bs r < n := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact_mod_cast (by push_cast; linarith : ((1 + ∑ r : Fin R, bs r : ℕ) : ℝ) < (n : ℝ))
      refine batchDFOExp_const_le (by omega : 0 < n) bs fun ω ↦ ?_
      obtain ⟨T_set, hcard, hmem⟩ :=
        batchDFO_coordLin_comm_mem (by omega : 0 < n) hd_n M bs hbsn exec ω
      have hgap := coordLin_dualityGap_ge (by omega : 0 < n) d hd_n (by positivity : 0 < M) hR
        (hout ω).1 (hout ω).2 (lt_of_le_of_lt hcard h1V_nat) (hmem (houtX ω))
      have h2ε : 2 * ε ≤ dualityGap (Metric.closedBall 0 Rrad) (Metric.closedBall 0 Rrad)
          (avgObjective (coordLinObj d hd_n M)) (out ω) := by
        simpa only [mkZ_eta] using le_trans hM_eq.symm.le hgap
      linarith
    · let loss : BatchDFOOutcome (by omega : 0 < n) bs → ℝ := fun ω ↦
        dualityGap (Metric.closedBall 0 Rrad) (Metric.closedBall 0 Rrad)
          (avgObjective (coordLinObj d hd_n M)) (out ω)
      have hpt : ∀ ω : BatchDFOOutcome (by omega : 0 < n) bs,
          2 * ε ≤ loss ω + (2 * ε / (n : ℝ)) * (exec.totalGrads ω : ℝ) := fun ω ↦ by
        have hnn : 0 ≤ loss ω := by
          simpa only [loss, mkZ_eta] using coordLin_dualityGap_nonneg d hd_n M Rrad (hout ω)
        by_cases hlt : exec.totalGrads ω < n
        · obtain ⟨S, hcard, hmem⟩ := coordLin_totalGrads_mem (by omega : 0 < n) hd_n M bs exec ω
          have hgap := coordLin_dualityGap_ge (by omega : 0 < n) d hd_n (by positivity : 0 < M) hR
            (hout ω).1 (hout ω).2 (lt_of_le_of_lt hcard hlt) (hmem ⟨0, by omega⟩ (houtX ω))
          have h2ε : 2 * ε ≤ loss ω := by simpa only [mkZ_eta] using le_trans hM_eq.symm.le hgap
          linarith [show 0 ≤ (2 * ε / (n : ℝ)) * (exec.totalGrads ω : ℝ) by positivity]
        · push Not at hlt
          have hle_n : (n : ℝ) ≤ (exec.totalGrads ω : ℝ) := by exact_mod_cast hlt
          have h2ε : 2 * ε ≤ (2 * ε / (n : ℝ)) * (exec.totalGrads ω : ℝ) := by
            rw [← mul_div_right_comm]
            exact (le_div_iff₀ hn_pos).mpr (mul_le_mul_of_nonneg_left hle_n (by positivity))
          linarith
      have hexp_le := batchDFOExp_const_le (by omega : 0 < n) bs hpt
      have hR_exp : batchDFOExp (by omega : 0 < n) bs
          (fun ω ↦ loss ω + (2 * ε / (n : ℝ)) * (exec.totalGrads ω : ℝ)) =
          batchDFOExp (by omega : 0 < n) bs loss + (2 * ε / (n : ℝ)) *
            batchDFOExp (by omega : 0 < n) bs (fun ω ↦ (exec.totalGrads ω : ℝ)) := by
        simp only [batchDFOExp_def, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      have hbound : (2 * ε / (n : ℝ)) *
          batchDFOExp (by omega : 0 < n) bs (fun ω ↦ (exec.totalGrads ω : ℝ)) ≤ ε :=
        calc (2 * ε / (n : ℝ)) * batchDFOExp (by omega : 0 < n) bs (fun ω ↦ (exec.totalGrads ω : ℝ))
            ≤ (2 * ε / (n : ℝ)) * ((n : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ε := by field_simp [hn_pos.ne']
      rw [hR_exp] at hexp_le; linarith
  · push Not at hε_band
    set D₁ : ℝ := D / Real.sqrt 2
    set D₂ : ℝ := D / Real.sqrt 2
    have hD₁ : 0 < D₁ := by positivity
    have hD₂ : 0 < D₂ := by positivity
    have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hD₁_sq : D₁ ^ 2 = D ^ 2 / 2 := by
      dsimp only [D₁]; rw [div_pow, Real.sq_sqrt (by norm_num)]
    have hD₂_sq : D₂ ^ 2 = D ^ 2 / 2 := hD₁_sq
    have hD_sq : D₁ ^ 2 + D₂ ^ 2 ≤ D ^ 2 := by rw [hD₁_sq]; linarith
    have hε_L : ε ≤ L * D₂ ^ 2 / (64 * Real.sqrt 2) := by
      have hsn1 : (1 : ℝ) ≤ Real.sqrt n :=
        Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
      have h1 : δ * D ^ 2 / (512 * Real.sqrt 2 * Real.sqrt n) ≤
          Real.sqrt n * δ * D ^ 2 / (512 * Real.sqrt 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show 0 ≤ δ * D ^ 2 * (512 * Real.sqrt 2) by positivity,
          show 1 ≤ Real.sqrt n * Real.sqrt n by nlinarith]
      have h2 : Real.sqrt n * δ * D ^ 2 / (512 * Real.sqrt 2) ≤
          L * D₂ ^ 2 / (64 * Real.sqrt 2) := by
        rw [hD₂_sq, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show 0 ≤ D ^ 2 * Real.sqrt 2 by positivity]
      linarith
    obtain ⟨d₂, f₂, X₂, Y₂, _, hX₂ne, hX₂cl, hX₂cv, hY₂ne, hY₂cl, hY₂cv,
        hdiam₂, hsm₂, hcc₂, hss₂, hmain₂⟩ :=
      lem_lowerboundG2cc_batch (by omega : 0 < n) hL_pos le_rfl hD₂ hε hε_L
    have hf₂ : ∀ i, Differentiable ℝ (f₂ i) := hss₂.1
    have hmss₂ : IsMeanSquaredSimilar (fun i ↦ canonicalSaddleOp (f₂ i)) 0 :=
      isMeanSquaredSimilar_of_secondOrderSimilar (by omega : 0 < n) hss₂
    have hT_le_T₂ : (n : ℝ) / 8 + Real.sqrt n * δ * D ^ 2 / (3072 * Real.sqrt 2 * ε) ≤
        (n : ℝ) / 4 + L * D₂ ^ 2 / (384 * Real.sqrt 2 * ε) := by
      have hterm2 : Real.sqrt n * δ * D ^ 2 / (3072 * Real.sqrt 2 * ε) ≤
          L * D₂ ^ 2 / (384 * Real.sqrt 2 * ε) := by
        rw [hD₂_sq, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show 0 ≤ D ^ 2 * Real.sqrt 2 * ε by positivity]
      linarith
    by_cases hn3 : 3 ≤ n
    · have hn2 : 2 ≤ n := by omega
      have h2ε_le : 2 * ε ≤ δ * D₁ ^ 2 / (128 * Real.sqrt 2 * Real.sqrt n) := by
        rw [hD₁_sq]
        linarith [show δ * (D ^ 2 / 2) / (128 * Real.sqrt 2 * Real.sqrt n) =
          2 * (δ * D ^ 2 / (512 * Real.sqrt 2 * Real.sqrt n)) by ring]
      obtain ⟨hd₁3, _, _, _, hgap_M⟩ := lem_coordinatebound hn2 hδ hD₁ (by positivity) h2ε_le
      set N₁ : ℕ := Nat.floor (δ * D₁ ^ 2 / (32 * Real.sqrt 2 * Real.sqrt n * (2 * ε)))
      set d₁ : ℕ := N₁ - 1
      set M₀ : ℕ := (d₁ - 1) / 2
      set Rrad : ℝ := D₁ / (2 * Real.sqrt 2)
      have hR : 0 < Rrad := by positivity
      obtain ⟨hsmooth₁, hcc₁, hmss₁, _⟩ := prop_lowerccrounds2 hn2 (by omega : 0 < d₁) hδ hL hR hR
      have hf₁ : ∀ i, Differentiable ℝ (ccCommLocalObj hn2 d₁ δ Rrad i) :=
        fun i ↦ differentiable_bilinearObj _ _ _ (inner_ccCommOp hn2 δ i)
      refine directSum_comm_grad_lowerbound (by omega : 0 < n) hδ.le hD.le hD_sq hd₁3
        hf₁ (Metric.nonempty_closedBall.mpr hR.le) Metric.isClosed_closedBall
        (convex_closedBall 0 Rrad) (Metric.nonempty_closedBall.mpr hR.le)
        Metric.isClosed_closedBall (convex_closedBall 0 Rrad)
        (closedBall_prod_hasDiameterBound hD₁) hsmooth₁ hcc₁ hmss₁
        hf₂ hX₂ne hX₂cl hX₂cv hY₂ne hY₂cl hY₂cv hdiam₂ hsm₂ hcc₂ hmss₂
        (fun {R} bs hbs1 hbsn exec₁ out₁ hout₁ _ houtY₁ hV ↦ ?_)
        (fun {R} bs exec₂ out₂ hout₂ houtX₂ houtY₂ hC ↦
          hmain₂ bs exec₂ out₂ hout₂ houtX₂ houtY₂ (le_trans hC hT_le_T₂))
      have hgradX : (fun i x y ↦ (gradient (ccCommLocalObj hn2 d₁ δ Rrad i) (mkZ x y)).fst) =
          ccCommGradX hn2 d₁ δ Rrad := by
        funext i x y; rw [ccCommLocalObj_def, gradient_bilinearObj _ _ _ (inner_ccCommOp hn2 δ i)]
        rfl
      have hgradY : (fun i x y ↦ (gradient (ccCommLocalObj hn2 d₁ δ Rrad i) (mkZ x y)).snd) =
          ccCommGradY hn2 d₁ δ := by
        funext i x y; rw [ccCommLocalObj_def, gradient_bilinearObj _ _ _ (inner_ccCommOp hn2 δ i)]
        rfl
      have hcoord := lem_coordinate hn3 δ Rrad bs hbs1 hbsn (exec₁.congr hgradX hgradY)
      have havg_bi : avgObjective (ccCommLocalObj hn2 d₁ δ Rrad) =
          bilinearObj ((δ / (8 * Real.sqrt n)) • lowerBidiagCLM d₁)
            (((δ / (8 * Real.sqrt n)) * Rrad / Real.sqrt d₁) • stdBasis0 d₁) := by
        ext w; rw [avgObjective_ccCommLocalObj hn2 δ Rrad w, bilinearObj_def, smul_apply,
          lowerBidiagCLM_apply, inner_smul_right, inner_smul_left, conj_trivial]
      have hloss_nn : ∀ ω, 0 ≤ dualityGap (Metric.closedBall 0 Rrad)
          (Metric.closedBall 0 Rrad) (avgObjective (ccCommLocalObj hn2 d₁ δ Rrad))
          (out₁ ω) := fun ω ↦ by rw [havg_bi]; exact dualityGap_bilinearObj_nonneg _ _ (hout₁ ω)
      have hloss_ge : ∀ ω, rowSplitLevel hn2 bs ω R le_rfl ≤ M₀ →
          2 * ε ≤ dualityGap (Metric.closedBall 0 Rrad) (Metric.closedBall 0 Rrad)
            (avgObjective (ccCommLocalObj hn2 d₁ δ Rrad)) (out₁ ω) := fun ω hle ↦ by
        simpa only [mkZ_eta] using hgap_M hle (hout₁ ω).1 (hout₁ ω).2 (hcoord.1 ω (houtY₁ ω))
      have hN₁ : 4 ≤ N₁ := Nat.le_floor <| by
        rw [le_div_iff₀ (by positivity)]
        have hmul := (le_div_iff₀ (by positivity)).mp h2ε_le
        linarith [show ((4 : ℕ) : ℝ) * (32 * Real.sqrt 2 * Real.sqrt n * (2 * ε)) =
          2 * ε * (128 * Real.sqrt 2 * Real.sqrt n) by norm_num; ring]
      have h2M1 : 2 ≤ M₀ + 1 := by dsimp only [M₀, d₁]; omega
      have hN1_3M : N₁ + 1 ≤ 3 * (M₀ + 1) := by dsimp only [M₀, d₁]; omega
      have hM_succ_ge : δ * D ^ 2 / (384 * Real.sqrt 2 * Real.sqrt n * ε) ≤
          ((M₀ + 1 : ℕ) : ℝ) := by
        have hlt := Nat.lt_floor_add_one (δ * D₁ ^ 2 / (32 * Real.sqrt 2 * Real.sqrt n * (2 * ε)))
        have hc : (N₁ : ℝ) + 1 ≤ 3 * ((M₀ + 1 : ℕ) : ℝ) := by exact_mod_cast hN1_3M
        rw [show δ * D ^ 2 / (384 * Real.sqrt 2 * Real.sqrt n * ε) =
          (δ * D₁ ^ 2 / (32 * Real.sqrt 2 * Real.sqrt n * (2 * ε))) / 3 by rw [hD₁_sq]; ring]
        dsimp only [N₁] at hc; linarith
      have hV_le_M : 2 * (∑ r : Fin R, (bs r : ℝ)) / (n : ℝ) ≤ ((M₀ + 1 : ℕ) : ℝ) / 2 := by
        have h1 : (n : ℝ) / 8 ≤ (n : ℝ) / 4 * (((M₀ + 1 : ℕ) : ℝ) / 4) := by
          have : (2 : ℝ) ≤ ((M₀ + 1 : ℕ) : ℝ) := by exact_mod_cast h2M1
          nlinarith
        have h2 : Real.sqrt n * δ * D ^ 2 / (3072 * Real.sqrt 2 * ε) ≤
            (n : ℝ) / 4 * (((M₀ + 1 : ℕ) : ℝ) / 2) := by
          have hmul := mul_le_mul_of_nonneg_left hM_succ_ge (show 0 ≤ (n : ℝ) / 8 by positivity)
          have heq : (n : ℝ) / 8 * (δ * D ^ 2 / (384 * Real.sqrt 2 * Real.sqrt n * ε)) =
              Real.sqrt n * δ * D ^ 2 / (3072 * Real.sqrt 2 * ε) := by
            field_simp [hsn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]; ring
          linarith
        have hV4 : (∑ r : Fin R, (bs r : ℝ)) ≤ (n : ℝ) / 4 * ((M₀ + 1 : ℕ) : ℝ) := by
          have hnn : (0 : ℝ) ≤ (n : ℝ) * ((M₀ + 1 : ℕ) : ℝ) := by positivity
          linarith
        rw [div_le_iff₀ hn_pos]; linarith
      have hmarkov := batchDFOExp_markov_lower_succ (by omega : 0 < n) bs
        (by positivity : 0 ≤ 2 * ε) (fun ω ↦ rowSplitLevel hn2 bs ω R le_rfl)
        (fun ω ↦ dualityGap (Metric.closedBall 0 Rrad) (Metric.closedBall 0 Rrad)
          (avgObjective (ccCommLocalObj hn2 d₁ δ Rrad)) (out₁ ω))
        hloss_nn hloss_ge (le_trans hcoord.2 hV_le_M)
      linarith
    · have hn2 : n = 2 := by omega
      subst hn2
      set c : ℝ := (Real.sqrt 2 / 10) * δ
      have hc_pos : 0 < c := by positivity
      have hc_L : (5 / 2 : ℝ) * c ≤ L := by
        linarith [show (5 / 2 : ℝ) * c = Real.sqrt ((2 : ℕ) : ℝ) * δ / 4 by
          simp only [c, Nat.cast_ofNat]; ring]
      have hc_δ : (9 / 2 : ℝ) * c ≤ δ := by
        have hsq : (9 * Real.sqrt 2) ^ 2 < (20 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        have hs2_lt : 9 * Real.sqrt 2 < 20 := by nlinarith [Real.sqrt_nonneg 2]
        dsimp only [c]; nlinarith
      set α : ℝ := c * D₁ ^ 2 / 8
      have hα_pos : 0 < α := by positivity
      have hα_s2 : α * Real.sqrt 2 = δ * D ^ 2 / 80 := by
        dsimp only [α, c]; rw [hD₁_sq]; linear_combination (δ * D ^ 2 / 160) * hs2_sq
      have hbound : ε ≤ α * Real.sqrt 2 / 4 := by
        have h1024 : (512 : ℝ) * Real.sqrt 2 * Real.sqrt ((2 : ℕ) : ℝ) = 1024 := by
          simp only [Nat.cast_ofNat]; linear_combination 512 * hs2_sq
        rw [h1024] at hε_band; rw [hα_s2]; linarith
      obtain ⟨hd₁3, _, hMd, hM_ge, hgap_k⟩ := coord_scaling_of_alpha hα_pos hε hbound
      set d₁ : ℕ := Nat.floor (α * Real.sqrt 2 / ε) - 1
      set M₀ : ℕ := (d₁ - 1) / 2
      set Rrad : ℝ := D₁ / (2 * Real.sqrt 2)
      have hR : 0 < Rrad := by positivity
      obtain ⟨hsmooth₁, hcc₁, hmss₁, hgap₁⟩ :=
        twoNodeObj_assumptions (by omega : 0 < d₁) hc_pos hc_L hc_δ hR hR
      have hf₁ : ∀ i, Differentiable ℝ (twoNodeObj d₁ c Rrad i) :=
        fun i ↦ differentiable_bilinearObj _ _ _ (inner_twoNodeOp d₁ c i)
      refine directSum_comm_grad_lowerbound (by omega : 0 < 2) hδ.le hD.le hD_sq hd₁3
        hf₁ (Metric.nonempty_closedBall.mpr hR.le) Metric.isClosed_closedBall
        (convex_closedBall 0 Rrad) (Metric.nonempty_closedBall.mpr hR.le)
        Metric.isClosed_closedBall (convex_closedBall 0 Rrad)
        (closedBall_prod_hasDiameterBound hD₁) hsmooth₁ hcc₁ hmss₁
        hf₂ hX₂ne hX₂cl hX₂cv hY₂ne hY₂cl hY₂cv hdiam₂ hsm₂ hcc₂ hmss₂
        (fun {R} bs hbs1 _ exec₁ out₁ hout₁ _ houtY₁ hV ↦ ?_)
        (fun {R} bs exec₂ out₂ hout₂ houtX₂ houtY₂ hC ↦
          hmain₂ bs exec₂ out₂ hout₂ houtX₂ houtY₂ (le_trans hC hT_le_T₂))
      have hV_simp : (∑ r : Fin R, (bs r : ℝ)) ≤ 1 / 4 + δ * D ^ 2 / (3072 * ε) := by
        have heq : ((2 : ℕ) : ℝ) / 8 +
            Real.sqrt ((2 : ℕ) : ℝ) * δ * D ^ 2 / (3072 * Real.sqrt 2 * ε) =
            1 / 4 + δ * D ^ 2 / (3072 * ε) := by
          simp only [Nat.cast_ofNat]; field_simp [hs2_pos.ne', hε.ne']; ring
        linarith
      have hR_le_V : (R : ℝ) ≤ ∑ r : Fin R, (bs r : ℝ) := by
        simpa using Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦
          show (1 : ℝ) ≤ (bs r : ℝ) by exact_mod_cast hbs1 r
      have h2R1_le : 2 * R + 1 ≤ M₀ := by
        rcases Nat.eq_zero_or_pos R with rfl | hR_pos
        · omega
        · have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_pos
          have hX_ge : 2304 ≤ δ * D ^ 2 / ε := by
            have h1 : (3 / 4 : ℝ) ≤ δ * D ^ 2 / (3072 * ε) := by linarith
            rw [le_div_iff₀ (by positivity)] at h1 ⊢; linarith
          have hM_lb : δ * D ^ 2 / (480 * ε) ≤ (M₀ : ℝ) := by
            have heq : α * Real.sqrt 2 / (6 * ε) = δ * D ^ 2 / (480 * ε) := by rw [hα_s2]; ring
            linarith [hM_ge, heq]
          have hreal : ((2 * R + 1 : ℕ) : ℝ) ≤ (M₀ : ℝ) := by
            push_cast
            have hdiv : δ * D ^ 2 / (3072 * ε) = (δ * D ^ 2 / ε) / 3072 := by ring
            have hC : (δ * D ^ 2 / ε) / 480 = δ * D ^ 2 / (480 * ε) := by ring
            linarith
          exact_mod_cast hreal
      refine batchDFOExp_const_le (by omega : 0 < 2) bs fun ω ↦ ?_
      have hy_chain : inZeroChain (2 * R + 1) (out₁ ω).snd :=
        (twoNode_batchDFO_mem c Rrad bs exec₁ ω R le_rfl 0).2 (houtY₁ ω)
      have hgap_pt1 := hgap₁ (lt_of_le_of_lt h2R1_le hMd) (hout₁ ω).1 (hout₁ ω).2 hy_chain
      have hgap_pt2 := hgap_k (2 * R + 1) h2R1_le
      have hRR : Rrad * Rrad = D₁ ^ 2 / 8 := halfSqrtTwo_sq D₁
      have heq : c * Rrad * Rrad = α := by
        rw [mul_assoc c Rrad Rrad, hRR]; dsimp only [α]; ring
      have hgap_pt : ε ≤ dualityGap (Metric.closedBall 0 Rrad) (Metric.closedBall 0 Rrad)
          (avgObjective (twoNodeObj d₁ c Rrad)) (mkZ (out₁ ω).fst (out₁ ω).snd) := by
        calc ε ≤ α / Real.sqrt ((d₁ : ℝ) * (((2 * R + 1 : ℕ) : ℝ) + 1)) := hgap_pt2
          _ = (c * Rrad * Rrad) / Real.sqrt ((d₁ : ℝ) * (((2 * R + 1 : ℕ) : ℝ) + 1)) := by
              rw [heq]
          _ ≤ dualityGap (Metric.closedBall 0 Rrad) (Metric.closedBall 0 Rrad)
                (avgObjective (twoNodeObj d₁ c Rrad)) (mkZ (out₁ ω).fst (out₁ ω).snd) :=
              hgap_pt1
      simpa only [mkZ_eta] using hgap_pt

end RandomizedBatchProtocol

end Papers.arxiv_2405_16126
