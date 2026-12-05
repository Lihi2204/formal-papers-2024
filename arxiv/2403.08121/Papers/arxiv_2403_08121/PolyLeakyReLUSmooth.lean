module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Early
   Directional Convergence in Deep Homogeneous Neural Networks for Small Initializations",
   arXiv:2403.08121 (v1), https://arxiv.org/abs/2403.08121. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08121.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Polynomial Leaky ReLU Smoothness, KKT Bridges, Layer Euler, and Node Balance

$C^1$ regularity, Euler homogeneity identities, sphere KKT equivalence bridges, layerwise Euler
identity, and nodewise norm-balance identity for deep feed-forward networks with polynomial Leaky
ReLU activation $\sigma(x) = \max(x, \alpha x)^p$ ($p \ge 2$) in Akshay Kumar and Jarvis Haupt,
*"Early Directional Convergence in Deep Homogeneous Neural Networks for Small Initializations"*,
`arXiv:2403.08121v1` (2025), verified under standard Lean axioms.

## Main declarations

- Homogeneity & derivatives: `polyLeakyReLU_smul_pos`, `polyLeakyReLU_one_mul`,
  `deriv_polyLeakyReLU_mul_self`, `deriv_polyLeakyReLU_mul_nonneg`, `deriv_polyLeakyReLU_one_mul`.
- $C^1$ regularity & KKT equivalence: `contDiff_polyLeakyReLU_of_two_le`,
  `contDiff_iterate_polyLeakyReLU`, `contDiff_ffNCF_polyLeakyReLU`,
  `contDiff_reducedNCF_polyLeakyReLU`,
  `isNonzeroClarkeSphereKKTPoint_ffNCF_polyLeakyReLU_iff`,
  `isNonzeroClarkeSphereKKTPoint_reducedNCF_polyLeakyReLU_iff`.
- Layerwise Euler & node balance: `layer_euler_ffNCF`, `node_balance_ffNCF`.

## Source correspondence

- Smoothness & norm-balance preliminaries for Theorem 4
  (`main.tex`, lines 305–325 and 1514–1600):
  `layer_euler_ffNCF`, `node_balance_ffNCF`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace Matrix

namespace Papers.arxiv_2403_08121

private abbrev ES (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. $C^1$ Smoothness, Homogeneity Calculus, and KKT Bridges for `polyLeakyReLU` -/

/-- Positive $p$-homogeneity of `polyLeakyReLU`: $\sigma(c x) = c^p \sigma(x)$ for all $c \ge 0$
and $x \in \mathbb{R}$. -/
theorem polyLeakyReLU_smul_pos (α : ℝ) (p : ℕ) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    polyLeakyReLU α p (c * x) = c ^ p * polyLeakyReLU α p x := by
  rw [polyLeakyReLU_apply, polyLeakyReLU_apply,
    show α * (c * x) = c * (α * x) by ring, ← mul_max_of_nonneg x (α * x) hc, mul_pow]

/-- Two-sided $p$-homogeneity of `polyLeakyReLU 1 p`: $\sigma(c x) = c^p \sigma(x)$ for all
$c, x \in \mathbb{R}$. -/
theorem polyLeakyReLU_one_mul (p : ℕ) (c x : ℝ) :
    polyLeakyReLU 1 p (c * x) = c ^ p * polyLeakyReLU 1 p x := by
  rw [polyLeakyReLU_one_slope, polyLeakyReLU_one_slope, mul_pow]

private lemma polyLeakyReLU_of_nonneg (α : ℝ) (p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    polyLeakyReLU α p x = max 1 α ^ p * x ^ p := by
  rw [polyLeakyReLU_apply, ← mul_pow, mul_comm]; congr 1
  simpa [mul_comm] using (mul_max_of_nonneg (1 : ℝ) α hx).symm

private lemma polyLeakyReLU_of_nonpos (α : ℝ) (p : ℕ) {x : ℝ} (hx : x ≤ 0) :
    polyLeakyReLU α p x = min 1 α ^ p * x ^ p := by
  rw [polyLeakyReLU_apply, ← mul_pow]; congr 1
  rw [show max x (α * x) = -min (-x * 1) (-x * α) by simp [min_neg_neg, mul_comm],
    ← mul_min_of_nonneg (1 : ℝ) α (neg_nonneg.mpr hx)]; ring

private noncomputable def polyLeakyReLUDeriv (α : ℝ) (p : ℕ) (x : ℝ) : ℝ :=
  (p : ℝ) * (if 0 ≤ x then max 1 α ^ p else min 1 α ^ p) * x ^ (p - 1)

private lemma hasDerivAt_polyLeakyReLU_ne_zero (α : ℝ) (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (polyLeakyReLU α p) (polyLeakyReLUDeriv α p x) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · refine (((hasDerivAt_pow p x).const_mul (min 1 α ^ p)).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hlt) fun _ hy ↦
        polyLeakyReLU_of_nonpos α p hy.le)).congr_deriv
      (by simp [polyLeakyReLUDeriv, not_le_of_gt hlt]; ring)
  · refine (((hasDerivAt_pow p x).const_mul (max 1 α ^ p)).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hgt) fun _ hy ↦
        polyLeakyReLU_of_nonneg α p hy.le)).congr_deriv
      (by simp [polyLeakyReLUDeriv, hgt.le]; ring)

private lemma hasDerivAt_polyLeakyReLU (α : ℝ) {p : ℕ} (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (polyLeakyReLU α p) (polyLeakyReLUDeriv α p x) x := by
  rcases ne_or_eq x 0 with hx | rfl
  · exact hasDerivAt_polyLeakyReLU_ne_zero α p hx
  · have hp0 : p ≠ 0 := by omega
    have hp1 : p - 1 ≠ 0 := by omega
    rw [show polyLeakyReLUDeriv α p 0 = 0 by simp [polyLeakyReLUDeriv, zero_pow hp1],
      hasDerivAt_iff_tendsto_slope_zero]
    let M : ℝ := max (|max 1 α| ^ p) (|min 1 α| ^ p)
    refine squeeze_zero_norm (fun t ↦ ?_) (by
      simpa [zero_pow hp1] using (((continuous_const : Continuous fun _ : ℝ ↦ M).mul
        (continuous_abs.pow (p - 1))).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    rw [zero_add, polyLeakyReLU_apply, polyLeakyReLU_apply, mul_zero, max_self, zero_pow hp0,
      sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    rcases eq_or_ne t 0 with rfl | ht
    · simp [zero_pow hp1]
    · have hbd (c : ℝ) (hcm : |c| ^ p ≤ M) (heq : polyLeakyReLU α p t = c ^ p * t ^ p) :
          |t|⁻¹ * |max t (α * t) ^ p| ≤ M * |t| ^ (p - 1) := by
        rw [← polyLeakyReLU_apply α p t, heq, abs_mul, abs_pow, abs_pow,
          show |t| ^ p = |t| * |t| ^ (p - 1) by
            conv_lhs => rw [show p = 1 + (p - 1) by omega, pow_add, pow_one],
          show |t|⁻¹ * (|c| ^ p * (|t| * |t| ^ (p - 1))) =
            (|t|⁻¹ * |t|) * |c| ^ p * |t| ^ (p - 1) by ring,
          inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]
        exact mul_le_mul_of_nonneg_right hcm (by positivity)
      exact le_total 0 t |>.elim (fun h ↦ hbd _ (le_max_left _ _) (polyLeakyReLU_of_nonneg α p h))
        (fun h ↦ hbd _ (le_max_right _ _) (polyLeakyReLU_of_nonpos α p h))

/-- Scalar Euler identity $x \sigma'(x) = p \sigma(x)$ for `polyLeakyReLU`. -/
theorem deriv_polyLeakyReLU_mul_self (α : ℝ) (p : ℕ) (x : ℝ) :
    x * deriv (polyLeakyReLU α p) x = (p : ℝ) * polyLeakyReLU α p x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases eq_or_ne p 0 with rfl | hp <;> simp [polyLeakyReLU_apply, zero_pow, *]
  · rcases eq_or_ne p 0 with rfl | hp0
    · rw [(hasDerivAt_polyLeakyReLU_ne_zero α 0 hx).deriv]; simp [polyLeakyReLUDeriv]
    · rw [(hasDerivAt_polyLeakyReLU_ne_zero α p hx).deriv]
      have hpow : x * x ^ (p - 1) = x ^ p := by
        conv_rhs => rw [show p = 1 + (p - 1) by omega, pow_add, pow_one]
      rcases le_total 0 x with hxn | hxn
      · simp only [polyLeakyReLUDeriv, hxn, ↓reduceIte, polyLeakyReLU_of_nonneg α p hxn]
        linear_combination (p : ℝ) * max 1 α ^ p * hpow
      · simp only [polyLeakyReLUDeriv, not_le_of_gt (lt_of_le_of_ne hxn hx), ↓reduceIte,
          polyLeakyReLU_of_nonpos α p hxn]; linear_combination (p : ℝ) * min 1 α ^ p * hpow

/-- Positive $(p - 1)$-homogeneity of $\sigma'$ for `polyLeakyReLU α p` when $p \ge 2$:
$\sigma'(c x) = c^{p-1} \sigma'(x)$ for all $c \ge 0$ and $x \in \mathbb{R}$. -/
theorem deriv_polyLeakyReLU_mul_nonneg (α : ℝ) {p : ℕ} (hp : 2 ≤ p) {c : ℝ} (hc : 0 ≤ c)
    (x : ℝ) :
    deriv (polyLeakyReLU α p) (c * x) = c ^ (p - 1) * deriv (polyLeakyReLU α p) x := by
  rw [(hasDerivAt_polyLeakyReLU α hp (c * x)).deriv, (hasDerivAt_polyLeakyReLU α hp x).deriv]
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [polyLeakyReLUDeriv, zero_pow (by omega : p - 1 ≠ 0)]
  · simp only [polyLeakyReLUDeriv, mul_nonneg_iff_of_pos_left hc_pos]
    split_ifs <;> rw [mul_pow] <;> ring

/-- Two-sided $(p - 1)$-homogeneity of $\sigma'$ for `polyLeakyReLU 1 p`:
$\sigma'(c x) = c^{p-1} \sigma'(x)$ for all $c, x \in \mathbb{R}$. -/
theorem deriv_polyLeakyReLU_one_mul (p : ℕ) (c x : ℝ) :
    deriv (polyLeakyReLU 1 p) (c * x) = c ^ (p - 1) * deriv (polyLeakyReLU 1 p) x := by
  rw [show polyLeakyReLU 1 p = fun y : ℝ ↦ y ^ p from funext (polyLeakyReLU_one_slope p),
    deriv_pow_field p, deriv_pow_field p, mul_pow]; ring

/-- Polynomial Leaky ReLU $\sigma(x) = \max(x, \alpha x)^p$ is $C^1$ on $\mathbb{R}$ whenever
$p \ge 2$. -/
theorem contDiff_polyLeakyReLU_of_two_le (α : ℝ) {p : ℕ} (hp : 2 ≤ p) :
    ContDiff ℝ 1 (polyLeakyReLU α p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_polyLeakyReLU α hp x).differentiableAt, ?_⟩
  rw [show deriv (polyLeakyReLU α p) = fun x : ℝ ↦ if (0 : ℝ) ≤ x then
        (p : ℝ) * max 1 α ^ p * x ^ (p - 1) else (p : ℝ) * min 1 α ^ p * x ^ (p - 1) by
      ext x; rw [(hasDerivAt_polyLeakyReLU α hp x).deriv]; dsimp [polyLeakyReLUDeriv]
      split_ifs <;> ring]
  refine Continuous.if_le (continuous_const.mul (continuous_id.pow (p - 1)))
    (continuous_const.mul (continuous_id.pow (p - 1))) continuous_const continuous_id
    fun x hx ↦ ?_
  subst hx; simp [zero_pow (by omega : p - 1 ≠ 0)]

/-- Any $q$-fold iterate $\sigma^{[q]}$ of `polyLeakyReLU α p` ($p \ge 2$) is $C^1$ on
$\mathbb{R}$. -/
theorem contDiff_iterate_polyLeakyReLU (α : ℝ) {p : ℕ} (hp : 2 ≤ p) (q : ℕ) :
    ContDiff ℝ 1 ((polyLeakyReLU α p)^[q]) := by
  induction q with
  | zero => exact contDiff_id
  | succ q ih =>
      rw [Function.iterate_succ']; exact (contDiff_polyLeakyReLU_of_two_le α hp).comp ih

private lemma contDiff_ofLp_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {f : E → ES d} (hf : ContDiff ℝ 1 f) (i : Fin d) :
    ContDiff ℝ 1 (fun w ↦ (f w).ofLp i) :=
  ((ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap).contDiff.comp hf

private lemma contDiff_ffWeights_mat_entry {L : ℕ} {dims : Fin (L + 1) → ℕ} (l : Fin L)
    (r : Fin (dims l.succ)) (c : Fin (dims l.castSucc)) :
    ContDiff ℝ 1 (fun W : FFWeights dims ↦ W.mat l r c) := by
  let cleW := PiLp.continuousLinearEquiv 2 ℝ
    (fun l' : Fin L ↦ EuclideanSpace ℝ (Fin (dims l'.succ) × Fin (dims l'.castSucc)))
  let cleM := PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (dims l.succ) × Fin (dims l.castSucc) ↦ ℝ)
  let clm : FFWeights dims →L[ℝ] ℝ := (ContinuousLinearMap.proj (r, c)).comp
    (cleM.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj l).comp cleW.toContinuousLinearMap))
  exact (show (fun W : FFWeights dims ↦ W.mat l r c) = clm from
    funext fun W ↦ FFWeights.mat_apply W l r c) ▸ clm.contDiff

private lemma contDiff_ffHiddenAct {L : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    {dims : Fin (L + 1) → ℕ} (x : ES (dims 0)) :
    ∀ l : Fin (L + 1), ContDiff ℝ 1 (fun W : FFWeights dims ↦ ffHiddenAct σ W x l) := by
  refine Fin.induction (by simp [contDiff_const]) fun l ih ↦ ?_
  rw [show (fun W : FFWeights dims ↦ ffHiddenAct σ W x l.succ) =
      fun W ↦ vecMap σ (matVec (W.mat l) (ffHiddenAct σ W x l.castSucc)) from
    funext fun W ↦ ffHiddenAct_succ σ W x l]
  refine (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin (dims l.succ) ↦ ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun r ↦ ?_)
  rw [show (fun W : FFWeights dims ↦ (vecMap σ (matVec (W.mat l)
      (ffHiddenAct σ W x l.castSucc))).ofLp r) = fun W ↦
      σ (∑ c, W.mat l r c * (ffHiddenAct σ W x l.castSucc).ofLp c) by
    ext W; simp [Matrix.mulVec, dotProduct]]
  exact hσ.comp (ContDiff.sum fun c _ ↦
    (contDiff_ffWeights_mat_entry l r c).mul (contDiff_ofLp_coord ih c))

/-- Feed-forward NCF `ffNCF (polyLeakyReLU α p) X y` is $C^1$ on `FFWeights dims` for any
$(m + 1)$-layer architecture whenever $p \ge 2$. -/
theorem contDiff_ffNCF_polyLeakyReLU {m n : ℕ} (α : ℝ) {p : ℕ} (hp : 2 ≤ p)
    {dims : Fin (m + 1 + 1) → ℕ} (X : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : EuclideanSpace ℝ (Fin n)) : ContDiff ℝ 1 (ffNCF (polyLeakyReLU α p) X y) := by
  rw [ffNCF_def]; refine ContDiff.sum fun i _ ↦ contDiff_const.mul ?_
  rw [show (fun W : FFWeights dims ↦ ffNet (polyLeakyReLU α p) W (X i)) = fun W ↦
      ∑ r, ∑ c, W.mat (Fin.last m) r c *
        (ffHiddenAct (polyLeakyReLU α p) W (X i) (Fin.last m).castSucc).ofLp c
    by ext W; simp [ffNet_succ, ffPreAct_def, Matrix.mulVec, dotProduct]]
  exact ContDiff.sum fun r _ ↦ ContDiff.sum fun c _ ↦
    (contDiff_ffWeights_mat_entry (Fin.last m) r c).mul (contDiff_ofLp_coord
      (contDiff_ffHiddenAct (contDiff_polyLeakyReLU_of_two_le α hp) (X i) (Fin.last m).castSucc)
      c)

/-- Reduced single-vector objective `reducedNCF (polyLeakyReLU α p) numIter X y` is $C^1$ whenever
$p \ge 2$. -/
theorem contDiff_reducedNCF_polyLeakyReLU {d n : ℕ} (α : ℝ) {p : ℕ} (hp : 2 ≤ p) (numIter : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (reducedNCF (polyLeakyReLU α p) numIter X y) := by
  rw [reducedNCF_def]; exact ContDiff.sum fun i _ ↦ contDiff_const.mul
    ((contDiff_iterate_polyLeakyReLU α hp numIter).comp (innerSL ℝ (X i)).contDiff)

private lemma isClarkeSphereKKTPoint_iff_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {R : ℝ} {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (u : E) : IsClarkeSphereKKTPoint R f u ↔ IsSphereKKTPoint R f u :=
  isClarkeSphereKKTPoint_iff_isSphereKKTPoint
    (Eventually.of_forall (hf.differentiable one_ne_zero))
    (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (hf.continuous_fderiv one_ne_zero)).continuousAt)

/-- For `polyLeakyReLU α p` ($p \ge 2$), nonsmooth `IsNonzeroClarkeSphereKKTPoint` coincides with
smooth `IsNonzeroSphereKKTPoint` on `ffNCF` for any $(m + 1)$-layer feed-forward network. -/
theorem isNonzeroClarkeSphereKKTPoint_ffNCF_polyLeakyReLU_iff {m n : ℕ} (R α : ℝ) {p : ℕ}
    (hp : 2 ≤ p) {dims : Fin (m + 1 + 1) → ℕ} (X : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : EuclideanSpace ℝ (Fin n)) (W : FFWeights dims) :
    IsNonzeroClarkeSphereKKTPoint R (ffNCF (polyLeakyReLU α p) X y) W ↔
      IsNonzeroSphereKKTPoint R (ffNCF (polyLeakyReLU α p) X y) W := by
  rw [isNonzeroClarkeSphereKKTPoint_iff, isNonzeroSphereKKTPoint_iff,
    isClarkeSphereKKTPoint_iff_of_contDiff (contDiff_ffNCF_polyLeakyReLU α hp X y) W]

/-- For `polyLeakyReLU α p` ($p \ge 2$), nonsmooth `IsNonzeroClarkeSphereKKTPoint` coincides with
smooth `IsNonzeroSphereKKTPoint` on `reducedNCF`. -/
theorem isNonzeroClarkeSphereKKTPoint_reducedNCF_polyLeakyReLU_iff {d n : ℕ} (R α : ℝ) {p : ℕ}
    (hp : 2 ≤ p) (numIter : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin d)) :
    IsNonzeroClarkeSphereKKTPoint R (reducedNCF (polyLeakyReLU α p) numIter X y) u ↔
      IsNonzeroSphereKKTPoint R (reducedNCF (polyLeakyReLU α p) numIter X y) u := by
  rw [isNonzeroClarkeSphereKKTPoint_iff, isNonzeroSphereKKTPoint_iff,
    isClarkeSphereKKTPoint_iff_of_contDiff (contDiff_reducedNCF_polyLeakyReLU α hp numIter X y) u]

/-! ### 2. Layerwise Euler and Nodewise Norm Balance for `polyLeakyReLU` ($p \ge 2$) -/

private lemma hasDerivAt_comp_eq_inner_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {γ : ℝ → E} {v : E} {t₀ : ℝ}
    (hf : DifferentiableAt ℝ f (γ t₀)) (hγ : HasDerivAt γ v t₀) :
    HasDerivAt (fun t ↦ f (γ t)) ⟪gradient f (γ t₀), v⟫_ℝ t₀ :=
  ((hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).comp_hasDerivAt t₀ hγ).congr_deriv
    (by simp)

section LayerMask

variable {L : ℕ} {dims : Fin (L + 1) → ℕ}

private lemma mat_add (W₁ W₂ : FFWeights dims) (l : Fin L) :
    (W₁ + W₂).mat l = W₁.mat l + W₂.mat l := by ext r c; simp

private lemma mat_smul (t : ℝ) (W : FFWeights dims) (l : Fin L) :
    (t • W).mat l = t • W.mat l := by ext r c; simp

private noncomputable def maskLayer (l₀ : Fin L) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (W : FFWeights dims) : FFWeights dims :=
  FFWeights.ofMat fun k ↦ Matrix.of fun r c ↦ if k = l₀ ∧ P r.1 c.1 then W.mat k r c else 0

private lemma maskLayer_mat_apply (l₀ k : Fin L) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (W : FFWeights dims) (r : Fin (dims k.succ)) (c : Fin (dims k.castSucc)) :
    (maskLayer l₀ P W).mat k r c = if k = l₀ ∧ P r.1 c.1 then W.mat k r c else 0 := by
  rw [maskLayer, FFWeights.mat_ofMat, Matrix.of_apply]

private lemma inner_maskLayer (l₀ : Fin L) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (W₁ W₂ : FFWeights dims) : ⟪W₁, maskLayer l₀ P W₂⟫_ℝ =
      ∑ r, ∑ c, if P r.1 c.1 then W₁.mat l₀ r c * W₂.mat l₀ r c else 0 := by
  rw [FFWeights.inner_eq, Finset.sum_eq_single l₀ (fun k _ hk ↦ Finset.sum_eq_zero fun r _ ↦
      Finset.sum_eq_zero fun c _ ↦ by rw [maskLayer_mat_apply]; simp [hk])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by
    rw [maskLayer_mat_apply]; by_cases hp : P r.1 c.1 <;> simp [hp]

private noncomputable def scaleLayerCurve (l₀ : Fin L) (W : FFWeights dims) (t : ℝ) :
    FFWeights dims := W + (t - 1) • maskLayer l₀ (fun _ _ ↦ True) W

private lemma scaleLayerCurve_mat_apply (l₀ l : Fin L) (W : FFWeights dims) (t : ℝ)
    (r : Fin (dims l.succ)) (c : Fin (dims l.castSucc)) :
    (scaleLayerCurve l₀ W t).mat l r c = (if l = l₀ then t else 1) * W.mat l r c := by
  rw [scaleLayerCurve, mat_add, mat_smul, Matrix.add_apply, Matrix.smul_apply,
    maskLayer_mat_apply, smul_eq_mul]
  by_cases hl : l = l₀ <;> [ (simp [hl]; ring); simp [hl] ]

private lemma ffHiddenAct_scaleLayerCurve (α : ℝ) (p : ℕ) (l₀ : Fin L) (W : FFWeights dims)
    (x : ES (dims 0)) {t : ℝ} (ht : 0 ≤ t) :
    ∀ k : Fin (L + 1), ffHiddenAct (polyLeakyReLU α p) (scaleLayerCurve l₀ W t) x k =
      (if l₀.1 < k.1 then t ^ (p ^ (k.1 - l₀.1)) else 1) •
        ffHiddenAct (polyLeakyReLU α p) W x k := by
  refine Fin.induction (by simp) fun k ih ↦ ?_; rw [ffHiddenAct_succ, ffHiddenAct_succ, ih]; ext r
  simp only [vecMap_ofLp, matVec_ofLp, Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul]
  rw [show (∑ c, (scaleLayerCurve l₀ W t).mat k r c *
      ((if l₀.1 < k.castSucc.1 then t ^ (p ^ (k.castSucc.1 - l₀.1)) else 1) *
        (ffHiddenAct (polyLeakyReLU α p) W x k.castSucc).ofLp c)) =
      ((if k = l₀ then t else 1) * (if l₀.1 < k.1 then t ^ (p ^ (k.1 - l₀.1)) else 1)) *
        ∑ c, W.mat k r c * (ffHiddenAct (polyLeakyReLU α p) W x k.castSucc).ofLp c by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by
        rw [scaleLayerCurve_mat_apply]; simp only [Fin.val_castSucc]; ring,
    polyLeakyReLU_smul_pos α p
      (mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity))]
  congr 1; simp only [Fin.val_succ]
  rcases lt_trichotomy k.1 l₀.1 with hlt | heq | hgt
  · simp [show k ≠ l₀ from fun h ↦ by omega, show ¬ l₀.1 < k.1 by omega,
      show ¬ l₀.1 < k.1 + 1 by omega]
  · simp [Fin.ext heq]
  · simp [show k ≠ l₀ from fun h ↦ by have := congrArg Fin.val h; omega, hgt,
      show l₀.1 < k.1 + 1 by omega, show k.1 + 1 - l₀.1 = (k.1 - l₀.1) + 1 by omega,
      pow_succ, pow_mul]

end LayerMask

/-- Layerwise Euler identity: for `polyLeakyReLU α p` ($p \ge 2$), the Frobenius inner product of
the `l₀`-th layer gradient of `ffNCF` with `W.mat l₀` equals $p^{L - 1 - l_0}$ times `ffNCF`. -/
theorem layer_euler_ffNCF {m n : ℕ} (α : ℝ) {p : ℕ} (hp : 2 ≤ p)
    {dims : Fin (m + 2 + 1) → ℕ} (X : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : EuclideanSpace ℝ (Fin n)) (W : FFWeights dims) (l₀ : Fin (m + 2)) :
    (∑ r, ∑ c, (gradient (ffNCF (polyLeakyReLU α p) X y) W).mat l₀ r c * W.mat l₀ r c) =
      (p : ℝ) ^ (m + 1 - l₀.1) * ffNCF (polyLeakyReLU α p) X y W := by
  let f := ffNCF (polyLeakyReLU α p) X y; let γ := scaleLayerCurve l₀ W
  let E := maskLayer l₀ (fun _ _ ↦ True) W
  have hd_lhs := hasDerivAt_comp_eq_inner_gradient
    ((contDiff_ffNCF_polyLeakyReLU α hp X y).differentiable one_ne_zero (γ 1))
    ((by simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).smul_const E) :
      HasDerivAt (fun t : ℝ ↦ (t - 1) • E) E 1).const_add W)
  rw [show γ 1 = W by simp [γ, scaleLayerCurve], inner_maskLayer] at hd_lhs
  have hEq : (fun t ↦ f (γ t)) =ᶠ[𝓝 (1 : ℝ)] fun t ↦ t ^ (p ^ (m + 1 - l₀.1)) * f W := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    simp only [f, ffNCF_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm (t ^ (p ^ (m + 1 - l₀.1))) (y.ofLp i)]; congr 1
    rw [ffNet_succ, ffNet_succ, ffPreAct_def, ffPreAct_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [matVec_ofLp, matVec_ofLp, ffHiddenAct_scaleLayerCurve α p l₀ W (X i) ht.le]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [scaleLayerCurve_mat_apply]
    rcases eq_or_ne l₀ (Fin.last (m + 1)) with rfl | hne
    · simp [mul_assoc]
    · simp [hne.symm, lt_of_le_of_ne (Nat.le_of_lt_succ l₀.2) fun hv ↦ hne (Fin.ext hv),
        mul_left_comm]
  have hrhs0 : HasDerivAt (fun t : ℝ ↦ t ^ (p ^ (m + 1 - l₀.1)) * f W)
      ((p ^ (m + 1 - l₀.1) : ℕ) * (1 : ℝ) ^ (p ^ (m + 1 - l₀.1) - 1) * f W) 1 :=
    (hasDerivAt_pow (p ^ (m + 1 - l₀.1)) (1 : ℝ)).mul_const (f W)
  have hfin := hd_lhs.unique
    ((hrhs0.congr_deriv (by rw [one_pow, mul_one, Nat.cast_pow])).congr_of_eventuallyEq hEq)
  simpa only [ite_true] using hfin

private noncomputable def scaleNodeCurve {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ} (p : ℕ)
    (l : Fin (m + 1)) (jVal : ℕ) (W : FFWeights dims) (t : ℝ) : FFWeights dims :=
  W + (t - 1) • maskLayer l.castSucc (fun r _ ↦ r = jVal) W +
    ((t⁻¹) ^ p - 1) • maskLayer l.succ (fun _ c ↦ c = jVal) W

private lemma scaleNodeCurve_mat_apply {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ} (p : ℕ)
    (l : Fin (m + 1)) (jVal : ℕ) (W : FFWeights dims) (t : ℝ) (k : Fin (m + 2))
    (r : Fin (dims k.succ)) (c : Fin (dims k.castSucc)) :
    (scaleNodeCurve p l jVal W t).mat k r c = (if k = l.castSucc ∧ r.1 = jVal then t
        else if k = l.succ ∧ c.1 = jVal then (t⁻¹) ^ p else 1) * W.mat k r c := by
  have hne : l.castSucc ≠ l.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
  rw [scaleNodeCurve, mat_add, mat_add, mat_smul, mat_smul]
  simp only [Matrix.add_apply, Matrix.smul_apply, maskLayer_mat_apply, smul_eq_mul]
  by_cases h1 : k = l.castSucc ∧ r.1 = jVal
  · simp only [h1.1, h1.2, hne, false_and, ↓reduceIte, true_and]; ring
  · by_cases h2 : k = l.succ ∧ c.1 = jVal
    · simp only [h2.1, h2.2, hne.symm, false_and, ↓reduceIte, true_and]; ring
    · simp only [h1, h2, ↓reduceIte]; ring

private lemma ffHiddenAct_scaleNodeCurve_le {m : ℕ} (α : ℝ) (p : ℕ)
    {dims : Fin (m + 2 + 1) → ℕ} (l : Fin (m + 1)) (jVal : ℕ) (W : FFWeights dims)
    (x : ES (dims 0)) (t : ℝ) :
    ∀ k : Fin (m + 2 + 1), k.1 ≤ l.1 →
      ffHiddenAct (polyLeakyReLU α p) (scaleNodeCurve p l jVal W t) x k =
        ffHiddenAct (polyLeakyReLU α p) W x k := by
  refine Fin.induction (fun _ ↦ by simp) fun k ih hle ↦ ?_; simp only [Fin.val_succ] at hle
  rw [ffHiddenAct_succ, ffHiddenAct_succ, ih (by simp only [Fin.val_castSucc]; omega)]
  congr 2; ext r c; rw [scaleNodeCurve_mat_apply]
  simp [show k ≠ l.castSucc from fun h ↦ by have := congrArg Fin.val h; simp at this; omega,
    show k ≠ l.succ from fun h ↦ by have := congrArg Fin.val h; simp at this; omega]

private lemma ffPreAct_scaleNodeCurve_ge {m : ℕ} (α : ℝ) (p : ℕ) {dims : Fin (m + 2 + 1) → ℕ}
    (l : Fin (m + 1)) (jVal : ℕ) (W : FFWeights dims) (x : ES (dims 0)) {t : ℝ} (ht : 0 < t) :
    ∀ k : Fin (m + 2), l.1 + 1 ≤ k.1 →
      ffPreAct (polyLeakyReLU α p) (scaleNodeCurve p l jVal W t) x k =
        ffPreAct (polyLeakyReLU α p) W x k := by
  refine Fin.induction (fun h0 ↦ by simp at h0) fun k ih hle ↦ ?_; simp only [Fin.val_succ] at hle
  rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hle) with heq | hlt
  · rw [show k.succ = l.succ from Fin.ext (by simp [heq]), ffPreAct_def, ffPreAct_def]; ext r
    simp only [matVec_ofLp, Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hne : l.succ ≠ l.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this
    rw [scaleNodeCurve_mat_apply]; simp only [hne, false_and, ↓reduceIte, true_and]
    have hact : (ffHiddenAct (polyLeakyReLU α p) (scaleNodeCurve p l jVal W t) x
        l.succ.castSucc).ofLp c = (if c.1 = jVal then t ^ p else 1) *
          (ffHiddenAct (polyLeakyReLU α p) W x l.succ.castSucc).ofLp c := by
      change (ffHiddenAct (polyLeakyReLU α p) (scaleNodeCurve p l jVal W t) x
        l.castSucc.succ).ofLp c = _ * (ffHiddenAct (polyLeakyReLU α p) W x l.castSucc.succ).ofLp c
      rw [ffHiddenAct_succ, ffHiddenAct_succ,
        ffHiddenAct_scaleNodeCurve_le α p l jVal W x t l.castSucc.castSucc (by simp)]
      simp only [vecMap_ofLp, matVec_ofLp, Matrix.mulVec, dotProduct]
      rw [show (∑ c', (scaleNodeCurve p l jVal W t).mat l.castSucc c c' *
          (ffHiddenAct (polyLeakyReLU α p) W x l.castSucc.castSucc).ofLp c') =
          (if c.1 = jVal then t else 1) * ∑ c', W.mat l.castSucc c c' *
            (ffHiddenAct (polyLeakyReLU α p) W x l.castSucc.castSucc).ofLp c' by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c' _ ↦ by
            rw [scaleNodeCurve_mat_apply]
            simp only [true_and, hne.symm, false_and, ↓reduceIte]; ring,
        polyLeakyReLU_smul_pos α p (by split_ifs <;> positivity)]
      congr 1; split_ifs <;> simp
    rw [hact]; by_cases hcj : c.1 = jVal
    · simp only [hcj, ↓reduceIte]
      linear_combination W.mat l.succ r c * (ffHiddenAct (polyLeakyReLU α p) W x
        l.succ.castSucc).ofLp c * (by rw [← mul_pow, inv_mul_cancel₀ ht.ne', one_pow] :
        (t⁻¹) ^ p * t ^ p = 1)
    · simp only [hcj, ↓reduceIte, one_mul]
  · have heq_in : ffHiddenAct (polyLeakyReLU α p) (scaleNodeCurve p l jVal W t) x k.succ.castSucc =
        ffHiddenAct (polyLeakyReLU α p) W x k.succ.castSucc := by
      change ffHiddenAct (polyLeakyReLU α p) (scaleNodeCurve p l jVal W t) x k.castSucc.succ =
        ffHiddenAct (polyLeakyReLU α p) W x k.castSucc.succ
      rw [← vecMap_ffPreAct, ← vecMap_ffPreAct, ih (by simp only [Fin.val_castSucc]; exact hlt)]
    rw [ffPreAct_def, ffPreAct_def, heq_in]; congr 1; ext r c; rw [scaleNodeCurve_mat_apply]
    simp [show k.succ ≠ l.castSucc from fun h ↦ by have := congrArg Fin.val h; simp at this; omega,
      show k.succ ≠ l.succ from fun h ↦ by have := congrArg Fin.val h; simp at this; omega]

/-- Nodewise norm balance for smooth polynomial Leaky ReLU networks ($p \ge 2$): when the
gradient at `W` equals `μ • W` with `μ ≠ 0`, incoming squared row norm at neuron `j₁` of layer `l`
equals `p` times the outgoing squared column norm at layer `l + 1`. -/
theorem node_balance_ffNCF {m n : ℕ} (α : ℝ) {p : ℕ} (hp : 2 ≤ p)
    {dims : Fin (m + 2 + 1) → ℕ} (X : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : EuclideanSpace ℝ (Fin n)) (W : FFWeights dims)
    {μ : ℝ} (hμ : μ ≠ 0) (hgrad : gradient (ffNCF (polyLeakyReLU α p) X y) W = μ • W)
    (l : Fin (m + 1)) (j₁ : Fin (dims l.castSucc.succ)) (j₂ : Fin (dims l.succ.castSucc))
    (hj : j₁.1 = j₂.1) :
    (∑ c, (W.mat l.castSucc j₁ c) ^ 2) = (p : ℝ) * ∑ r, (W.mat l.succ r j₂) ^ 2 := by
  let f := ffNCF (polyLeakyReLU α p) X y; let γ := scaleNodeCurve p l j₁.1 W
  let R := maskLayer l.castSucc (fun r _ ↦ r = j₁.1) W
  let C := maskLayer l.succ (fun _ c ↦ c = j₁.1) W
  have hγd : HasDerivAt γ (R - (p : ℝ) • C) 1 := by
    have hd1 := (by simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).smul_const R) :
      HasDerivAt (fun t : ℝ ↦ (t - 1) • R) R 1).const_add W
    have hd2 : HasDerivAt (fun t : ℝ ↦ (t⁻¹) ^ p - 1) (-(p : ℝ)) 1 := by
      simpa using (((hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).pow p).sub_const 1)
    exact (hd1.add (hd2.smul_const C |>.congr_deriv (neg_smul (p : ℝ) C))).congr_deriv
      (by simp [sub_eq_add_neg])
  have hd_lhs := hasDerivAt_comp_eq_inner_gradient
    ((contDiff_ffNCF_polyLeakyReLU α hp X y).differentiable one_ne_zero (γ 1)) hγd
  rw [show γ 1 = W by simp [γ, scaleNodeCurve], hgrad] at hd_lhs
  have hEq : (fun t ↦ f (γ t)) =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ f W := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    simp only [f, ffNCF_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ffNet_succ, ffNet_succ,
      ffPreAct_scaleNodeCurve_ge α p l j₁.1 W (X i) ht (Fin.last (m + 1)) (by simp; omega)]
  have hzero := hd_lhs.unique ((hasDerivAt_const (1 : ℝ) (f W)).congr_of_eventuallyEq hEq)
  rw [real_inner_smul_left, mul_eq_zero] at hzero; have hsub := hzero.resolve_left hμ
  rw [inner_sub_right, real_inner_smul_right, sub_eq_zero,
    show ⟪W, R⟫_ℝ = ∑ c, (W.mat l.castSucc j₁ c) ^ 2 by
      rw [inner_maskLayer, Finset.sum_eq_single j₁ (fun r _ hr ↦ by
        simp [show r.1 ≠ j₁.1 from fun h ↦ hr (Fin.ext h)]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      exact Finset.sum_congr rfl fun c _ ↦ by simp [sq],
    show ⟪W, C⟫_ℝ = ∑ r, (W.mat l.succ r j₂) ^ 2 by
      rw [inner_maskLayer]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single j₂ (fun c _ hc ↦ by
        simp [show c.1 ≠ j₁.1 from fun h ↦ hc (Fin.ext (h.trans hj))])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [← hj, sq]] at hsub; exact hsub

end Papers.arxiv_2403_08121
