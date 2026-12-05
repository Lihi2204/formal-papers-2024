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

public import Papers.arxiv_2405_16126.LowerBoundsCC
public import Papers.arxiv_2405_16126.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Convex-Concave Communication-Round and Smoothness Gradient Lower Bounds

Formalization of Theorem 3 (`\label{thm:lowerboundKcc}`, Appendix E.1) and Lemma 3
(`\label{lem:lowerboundG2cc}`, Appendix E.3) for distributed convex-concave minimax optimization
under $\delta$-second-order similarity, together with the bilinear and coordinate-linear calculus
APIs reused in `Papers.arxiv_2405_16126.LowerBoundsCCComm`.

## Main declarations

- `bilinearObj`, `bilinearHessianCLM`, `lowerBidiagParMul`, `upperBidiagParMul`:
  bilinear-plus-linear calculus and even/odd lower-bidiagonal split $B_1 + B_2 = 2 B$.
- `ccRoundsLocalObj`, `prop_lowerccrounds`, `lem_zero_chain`, `thm_lowerboundKcc`:
  Proposition 2, Lemma `\label{lem:zero-chain}`, and Theorem 3 ($\Omega(\delta D^2/\varepsilon)$
  communication rounds).
- `ccIdenticalLocalObj`, `lem_zero_chain2`, `prop_lowerccrounds3`, `lem_coordinatebound2`,
  `coordLinBasis`, `coordLinObj`, `lem_lowerboundG2cc`: Proposition 4, Lemmas
  `\label{lem:zero-chain2}` and `\label{lem:coordinatebound2}`, coordinate-linear lower bound, and
  Lemma 3 ($\Omega(n + L D^2 / \varepsilon)$ local gradient calls).

## Formalization notes

See `Papers/arxiv_2405_16126/README.md` (`## Formalization Notes`, Notes 4–6) for details:
1. **Lower- vs. upper-bidiagonal orientation** (Note 4): uses $B = A^\top$ (`lowerBidiagMul`).
2. **Balanced 3-group partition for $3 \nmid n$** (Note 5): assigns $\lfloor n / 3 \rfloor$
   clients per active group, matching $\delta/6$ when $3 \mid n$.
3. **Radius vs. diameter scaling**: balls of radius $R = D / (2\sqrt{2})$ have diameter $\le D$.
4. **Smoothness parameter in Lemma 3 and `\label{lem:coordinatebound2}`** (Note 6): uses
   smoothness $L$ rather than $\delta$ in $d$ and $\varepsilon$, and includes the $\Omega(n)$
   linear-coordinate term via `coordLinObj`.
-/

@[expose] public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Bilinear Objectives, Calculus, Diameter Bounds, and Coordinate Scaling -/

section BilinearCore

/-- $\mathcal{F}_k$ is closed under subtraction. -/
theorem inZeroChain_sub {d k : ℕ} {u v : Vec d}
    (hu : inZeroChain k u) (hv : inZeroChain k v) : inZeroChain k (u - v) := fun j hj ↦ by
  change u.ofLp j - v.ofLp j = 0; rw [hu j hj, hv j hj, sub_zero]
/-- Continuous linear first projection `(x, y) ↦ x` on `SaddleSpace (Vec d) (Vec d)`. -/
def saddleFstCLM (d : ℕ) : SaddleSpace (Vec d) (Vec d) →L[ℝ] Vec d :=
  { toFun := fun z ↦ z.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (Vec d) (Vec d)) }
/-- Continuous linear second projection `(x, y) ↦ y` on `SaddleSpace (Vec d) (Vec d)`. -/
def saddleSndCLM (d : ℕ) : SaddleSpace (Vec d) (Vec d) →L[ℝ] Vec d :=
  { toFun := fun z ↦ z.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (Vec d) (Vec d)) }
/-- Bilinear-plus-linear minimax objective
$f(x, y) = \langle x, M y \rangle - \langle b, x \rangle$ on `SaddleSpace (Vec d) (Vec d)`. -/
noncomputable def bilinearObj {d : ℕ} (M : Vec d →L[ℝ] Vec d) (b : Vec d)
    (z : SaddleSpace (Vec d) (Vec d)) : ℝ :=
  inner ℝ z.fst (M z.snd) - inner ℝ b z.fst
/-- Definitional unfolding of `bilinearObj`. -/
theorem bilinearObj_def {d : ℕ} (M : Vec d →L[ℝ] Vec d) (b : Vec d)
    (z : SaddleSpace (Vec d) (Vec d)) :
    bilinearObj M b z = inner ℝ z.fst (M z.snd) - inner ℝ b z.fst := rfl
/-- Constant Hessian operator $(x, y) \mapsto (M y, M^\top x)$ of `bilinearObj M b`. -/
def bilinearHessianCLM {d : ℕ} (M MT : Vec d →L[ℝ] Vec d) :
    SaddleSpace (Vec d) (Vec d) →L[ℝ] SaddleSpace (Vec d) (Vec d) where
  toFun z := mkZ (M z.snd) (MT z.fst)
  map_add' z₁ z₂ := saddleSpace_ext (map_add M z₁.snd z₂.snd) (map_add MT z₁.fst z₂.fst)
  map_smul' c z := saddleSpace_ext (map_smul M c z.snd) (map_smul MT c z.fst)
  cont := (WithLp.prod_continuous_toLp 2 (Vec d) (Vec d)).comp
    ((M.continuous.comp (saddleSndCLM d).continuous).prodMk
      (MT.continuous.comp (saddleFstCLM d).continuous))
@[simp] theorem bilinearHessianCLM_apply {d : ℕ} (M MT : Vec d →L[ℝ] Vec d)
    (z : SaddleSpace (Vec d) (Vec d)) :
    bilinearHessianCLM M MT z = mkZ (M z.snd) (MT z.fst) := rfl

/-- Exact gradient of `bilinearObj M b` when `MT` is the Hilbert adjoint of `M`. -/
theorem hasGradientAt_bilinearObj {d : ℕ} (M MT : Vec d →L[ℝ] Vec d) (b : Vec d)
    (hadj : ∀ x y, inner ℝ x (M y) = inner ℝ (MT x) y) (z : SaddleSpace (Vec d) (Vec d)) :
    HasGradientAt (bilinearObj M b) (mkZ (M z.snd - b) (MT z.fst)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := ((saddleFstCLM d).hasFDerivAt (x := z)).inner ℝ
    ((M.comp (saddleSndCLM d)).hasFDerivAt (x := z))
  have h2 := (hasFDerivAt_const b z).inner ℝ ((saddleFstCLM d).hasFDerivAt (x := z))
  have hder :
      (fderivInnerCLM ℝ (z.fst, M z.snd)).comp ((saddleFstCLM d).prod (M.comp (saddleSndCLM d))) -
      (fderivInnerCLM ℝ (b, z.fst)).comp
        ((0 : SaddleSpace (Vec d) (Vec d) →L[ℝ] Vec d).prod (saddleFstCLM d)) =
      InnerProductSpace.toDual ℝ (SaddleSpace (Vec d) (Vec d)) (mkZ (M z.snd - b) (MT z.fst)) := by
    ext h
    simp only [InnerProductSpace.toDual_apply_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, zero_apply, fderivInnerCLM_apply, inner_zero_left, add_zero]
    rw [inner_eq, mkZ_fst, mkZ_snd, inner_sub_left]
    change inner ℝ z.fst (M h.snd) + inner ℝ h.fst (M z.snd) - inner ℝ b h.fst = _
    rw [hadj z.fst h.snd, real_inner_comm (M z.snd) h.fst]; ring
  rw [← hder]; exact h1.sub h2

/-- Differentiability of `bilinearObj M b`. -/
theorem differentiable_bilinearObj {d : ℕ} (M MT : Vec d →L[ℝ] Vec d) (b : Vec d)
    (hadj : ∀ x y, inner ℝ x (M y) = inner ℝ (MT x) y) : Differentiable ℝ (bilinearObj M b) :=
  fun z ↦ (hasGradientAt_bilinearObj M MT b hadj z).differentiableAt
/-- Explicit gradient formula for `bilinearObj M b`. -/
theorem gradient_bilinearObj {d : ℕ} (M MT : Vec d →L[ℝ] Vec d) (b : Vec d)
    (hadj : ∀ x y, inner ℝ x (M y) = inner ℝ (MT x) y) (z : SaddleSpace (Vec d) (Vec d)) :
    gradient (bilinearObj M b) z = mkZ (M z.snd - b) (MT z.fst) :=
  (hasGradientAt_bilinearObj M MT b hadj z).gradient
/-- Explicit canonical saddle operator of `bilinearObj M b`. -/
theorem canonicalSaddleOp_bilinearObj {d : ℕ} (M MT : Vec d →L[ℝ] Vec d) (b : Vec d)
    (hadj : ∀ x y, inner ℝ x (M y) = inner ℝ (MT x) y) (z : SaddleSpace (Vec d) (Vec d)) :
    canonicalSaddleOp (bilinearObj M b) z = mkZ (M z.snd - b) (-MT z.fst) := by
  rw [canonicalSaddleOp_def, gradient_bilinearObj M MT b hadj, signFlip_def]; rfl
/-- Constant Fréchet derivative of `gradient (bilinearObj M b)`. -/
theorem hasFDerivAt_gradient_bilinearObj {d : ℕ} (M MT : Vec d →L[ℝ] Vec d) (b : Vec d)
    (hadj : ∀ x y, inner ℝ x (M y) = inner ℝ (MT x) y) (z : SaddleSpace (Vec d) (Vec d)) :
    HasFDerivAt (gradient (bilinearObj M b)) (bilinearHessianCLM M MT) z := by
  have heq : gradient (bilinearObj M b) =
    fun w ↦ bilinearHessianCLM M MT w - mkZ b (0 : Vec d) := by
    ext w; rw [gradient_bilinearObj M MT b hadj, bilinearHessianCLM_apply, mkZ_sub, sub_zero]
  rw [heq]; simpa using (bilinearHessianCLM M MT).hasFDerivAt.sub_const (mkZ b (0 : Vec d))
/-- Differentiability of `gradient (bilinearObj M b)`. -/
theorem differentiable_gradient_bilinearObj {d : ℕ} (M MT : Vec d →L[ℝ] Vec d) (b : Vec d)
    (hadj : ∀ x y, inner ℝ x (M y) = inner ℝ (MT x) y) :
    Differentiable ℝ (gradient (bilinearObj M b)) :=
  fun z ↦ (hasFDerivAt_gradient_bilinearObj M MT b hadj z).differentiableAt
/-- Constant Hessian operator of `bilinearObj M b`. -/
theorem hessianOp_bilinearObj {d : ℕ} (M MT : Vec d →L[ℝ] Vec d) (b : Vec d)
    (hadj : ∀ x y, inner ℝ x (M y) = inner ℝ (MT x) y) (z : SaddleSpace (Vec d) (Vec d)) :
    hessianOp (bilinearObj M b) z = bilinearHessianCLM M MT :=
  (hasFDerivAt_gradient_bilinearObj M MT b hadj z).fderiv

/-- Operator norm bound for `bilinearHessianCLM M MT`. -/
theorem norm_bilinearHessianCLM_le {d : ℕ} (M MT : Vec d →L[ℝ] Vec d) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ y, ‖M y‖ ≤ C * ‖y‖) (hMT : ∀ x, ‖MT x‖ ≤ C * ‖x‖) :
    ‖bilinearHessianCLM M MT‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun z ↦ ?_
  have hsq : ‖bilinearHessianCLM M MT z‖ ^ 2 ≤ (C * ‖z‖) ^ 2 := by
    rw [bilinearHessianCLM_apply, norm_mkZ_sq, mul_pow, norm_sq_eq]
    nlinarith [hM z.snd, hMT z.fst, norm_nonneg (M z.snd), norm_nonneg (MT z.fst),
      norm_nonneg z.snd, norm_nonneg z.fst]
  nlinarith [norm_nonneg (bilinearHessianCLM M MT z), mul_nonneg hC (norm_nonneg z)]

/-- $L$-smoothness of `canonicalSaddleOp (bilinearObj M b)`. -/
theorem isSmoothOp_bilinearObj {d : ℕ} (M MT : Vec d →L[ℝ] Vec d) (b : Vec d)
    (hadj : ∀ x y, inner ℝ x (M y) = inner ℝ (MT x) y)
    {L : ℝ} (hL : 0 ≤ L) (hM : ∀ y, ‖M y‖ ≤ L * ‖y‖) (hMT : ∀ x, ‖MT x‖ ≤ L * ‖x‖) :
    IsSmoothOp (canonicalSaddleOp (bilinearObj M b)) L := fun z₁ z₂ ↦ by
  rw [canonicalSaddleOp_bilinearObj M MT b hadj, canonicalSaddleOp_bilinearObj M MT b hadj, mkZ_sub]
  have h1 : M z₁.snd - b - (M z₂.snd - b) = M (z₁ - z₂).snd := by
    change _ = M (z₁.snd - z₂.snd); rw [map_sub]; abel
  have h2 : -MT z₁.fst - -MT z₂.fst = -MT (z₁ - z₂).fst := by
    change _ = -MT (z₁.fst - z₂.fst); rw [map_sub]; abel
  have hnorm : ‖mkZ (M (z₁ - z₂).snd) (-MT (z₁ - z₂).fst)‖ =
      ‖bilinearHessianCLM M MT (z₁ - z₂)‖ := by
    have hsq : ‖mkZ (M (z₁ - z₂).snd) (-MT (z₁ - z₂).fst)‖ ^ 2 =
        ‖bilinearHessianCLM M MT (z₁ - z₂)‖ ^ 2 := by
      rw [bilinearHessianCLM_apply, norm_mkZ_sq, norm_mkZ_sq, norm_neg]
    nlinarith [norm_nonneg (mkZ (M (z₁ - z₂).snd) (-MT (z₁ - z₂).fst)),
      norm_nonneg (bilinearHessianCLM M MT (z₁ - z₂))]
  rw [h1, h2, hnorm]
  exact le_trans ((bilinearHessianCLM M MT).le_opNorm _)
    (mul_le_mul_of_nonneg_right (norm_bilinearHessianCLM_le M MT hL hM hMT) (norm_nonneg _))

/-- Convexity-concavity of `bilinearObj M b`. -/
theorem isConvexConcave_bilinearObj {d : ℕ} (M MT : Vec d →L[ℝ] Vec d) (b : Vec d)
    (hadj : ∀ x y, inner ℝ x (M y) = inner ℝ (MT x) y) :
    IsConvexConcave (bilinearObj M b) (canonicalSaddleOp (bilinearObj M b)) :=
  ⟨fun x x' y ↦ by
    rw [bilinearObj_def, bilinearObj_def, canonicalSaddleOp_bilinearObj M MT b hadj]
    simp only [mkZ_fst, mkZ_snd, inner_sub_left, inner_sub_right]
    rw [real_inner_comm (M y) x, real_inner_comm (M y) x']; linarith,
   fun x y y' ↦ by
    rw [bilinearObj_def, bilinearObj_def, canonicalSaddleOp_bilinearObj M MT b hadj]
    simp only [mkZ_fst, mkZ_snd, inner_neg_left, inner_sub_right]
    rw [← hadj x y, ← hadj x y']; linarith⟩

/-- Nonnegativity of the duality gap of `bilinearObj M b` on closed Euclidean balls. -/
theorem dualityGap_bilinearObj_nonneg {d : ℕ} (M : Vec d →L[ℝ] Vec d) (b : Vec d)
    {Rx Ry : ℝ} {z : SaddleSpace (Vec d) (Vec d)}
    (hz : z ∈ prodConstraint (Metric.closedBall (0 : Vec d) Rx)
      (Metric.closedBall (0 : Vec d) Ry)) :
    0 ≤ dualityGap (Metric.closedBall (0 : Vec d) Rx)
      (Metric.closedBall (0 : Vec d) Ry) (bilinearObj M b) z := by
  refine dualityGap_nonneg hz ⟨‖z.fst‖ * (‖M‖ * Ry) + ‖b‖ * ‖z.fst‖, ?_⟩
    ⟨-Rx * ‖M z.snd - b‖, ?_⟩
  · rintro _ ⟨y', hy', rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hy'
    dsimp only; rw [bilinearObj_def, mkZ_fst, mkZ_snd]
    have h1 := le_trans (le_abs_self _) (abs_real_inner_le_norm z.fst (M y'))
    have h2 := le_trans (M.le_opNorm y') (mul_le_mul_of_nonneg_left hy' (norm_nonneg M))
    have h3 := le_trans (neg_le_abs _) (abs_real_inner_le_norm b z.fst)
    linarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg z.fst)]
  · rintro _ ⟨x', hx', rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx'
    dsimp only; rw [bilinearObj_def, mkZ_fst, mkZ_snd, real_inner_comm x' b, ← inner_sub_right]
    linarith [le_trans (neg_le_abs _) (abs_real_inner_le_norm x' (M z.snd - b)),
      mul_le_mul_of_nonneg_right hx' (norm_nonneg (M z.snd - b))]

/-- Product of closed Euclidean balls of radius $R = D / (2\sqrt{2})$ has diameter $\le D$. -/
theorem closedBall_prod_hasDiameterBound {d : ℕ} {D : ℝ} (hD : 0 < D) :
    HasDiameterBound
      (prodConstraint (Metric.closedBall (0 : Vec d) (D / (2 * Real.sqrt 2)))
        (Metric.closedBall (0 : Vec d) (D / (2 * Real.sqrt 2)))) D := fun z₁ hz₁ z₂ hz₂ ↦ by
  have hbound : ∀ {u v : Vec d}, u ∈ Metric.closedBall (0 : Vec d) (D / (2 * Real.sqrt 2)) →
      v ∈ Metric.closedBall (0 : Vec d) (D / (2 * Real.sqrt 2)) → ‖u - v‖ ^ 2 ≤ D ^ 2 / 2 := by
    intro u v hu hv
    rw [Metric.mem_closedBall, dist_zero_right] at hu hv
    have hsub : ‖u - v‖ ≤ D / Real.sqrt 2 :=
      le_trans (norm_sub_le u v)
        (by linarith [show D / (2 * Real.sqrt 2) + D / (2 * Real.sqrt 2) = D / Real.sqrt 2 by ring])
    have hsq := sq_le_sq' (by linarith [norm_nonneg (u - v)]) hsub
    rwa [div_pow, Real.sq_sqrt (by norm_num)] at hsq
  have hsq : ‖z₁ - z₂‖ ^ 2 ≤ D ^ 2 := by
    rw [norm_sq_eq]
    have hx := hbound hz₁.1 hz₂.1
    have hy := hbound hz₁.2 hz₂.2
    change ‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2 ≤ D ^ 2
    linarith
  nlinarith [norm_nonneg (z₁ - z₂)]

/-- Radius-squared identity $(D / (2\sqrt{2}))^2 = D^2 / 8$. -/
theorem halfSqrtTwo_sq (D : ℝ) : (D / (2 * Real.sqrt 2)) * (D / (2 * Real.sqrt 2)) = D ^ 2 / 8 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [div_mul_div_comm, show (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = 8 by nlinarith]; ring

/-- Closed-ball wrapper around `lowerBidiag_dualityGap_ge`. -/
theorem lowerBidiag_closedBall_dualityGap_ge {d k : ℕ} (hd : 0 < d) (hk : k < d)
    {c Rx Ry : ℝ} (hc : 0 < c) (hRx : 0 < Rx) (hRy : 0 < Ry)
    {f : SaddleSpace (Vec d) (Vec d) → ℝ}
    (hf : ∀ z, f z = c * inner ℝ z.fst (lowerBidiagMul z.snd) -
      (c * Ry / Real.sqrt d) * inner ℝ (stdBasis0 d) z.fst)
    {x y : Vec d} (hx : x ∈ Metric.closedBall (0 : Vec d) Rx)
    (hy : y ∈ Metric.closedBall (0 : Vec d) Ry) (hy_chain : inZeroChain k y) :
    c * Rx * Ry / Real.sqrt ((d : ℝ) * ((k : ℝ) + 1)) ≤
      dualityGap (Metric.closedBall 0 Rx) (Metric.closedBall 0 Ry) f (mkZ x y) := by
  have hball : ∀ r : ℝ, ({u : Vec d | ‖u‖ ≤ r} : Set (Vec d)) = Metric.closedBall 0 r :=
    fun r ↦ by ext u; simp [Metric.mem_closedBall, dist_zero_right]
  have hgap := lowerBidiag_dualityGap_ge hd hk hc hRx hRy
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hy) hy_chain
  rwa [hball Rx, hball Ry, show (fun z : SaddleSpace (Vec d) (Vec d) ↦
    c * inner ℝ z.fst (lowerBidiagMul z.snd) -
    (c * Ry / Real.sqrt d) * inner ℝ (stdBasis0 d) z.fst) = f from funext fun z ↦ (hf z).symm]
    at hgap

/-- Universal dimension/coordinate scaling lemma: for $\alpha > 0$ and $0 < \varepsilon_0 \le
\alpha \sqrt{2} / 4$, setting $d = \lfloor \alpha \sqrt{2} / \varepsilon_0 \rfloor - 1 \ge 3$ and
$M = \lfloor (d - 1) / 2 \rfloor \ge 1$ ensures $\alpha / \sqrt{d(k + 1)} \ge \varepsilon_0$ for
all $k \le M$ and $(M : \mathbb{R}) \ge \alpha \sqrt{2} / (6 \varepsilon_0)$. -/
theorem coord_scaling_of_alpha {α ε₀ : ℝ} (hα : 0 < α) (hε₀ : 0 < ε₀)
    (hbound : ε₀ ≤ α * Real.sqrt 2 / 4) :
    let d : ℕ := Nat.floor (α * Real.sqrt 2 / ε₀) - 1
    let M : ℕ := (d - 1) / 2
    3 ≤ d ∧ 1 ≤ M ∧ M < d ∧
      α * Real.sqrt 2 / (6 * ε₀) ≤ (M : ℝ) ∧
      ∀ k ≤ M, ε₀ ≤ α / Real.sqrt ((d : ℝ) * ((k : ℝ) + 1)) := by
  intro d M
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hN4 : 4 ≤ Nat.floor (α * Real.sqrt 2 / ε₀) :=
    Nat.le_floor (show (4 : ℝ) ≤ α * Real.sqrt 2 / ε₀ from (le_div_iff₀ hε₀).mpr (by linarith))
  have hd3 : 3 ≤ d := by dsimp only [d]; omega
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hMd : M < d := by dsimp only [M]; omega
  have hd1_le : (d : ℝ) + 1 ≤ α * Real.sqrt 2 / ε₀ := by
    have h := Nat.floor_le (a := α * Real.sqrt 2 / ε₀) (by positivity)
    have hc : (d : ℝ) + 1 = (Nat.floor (α * Real.sqrt 2 / ε₀) : ℝ) := by
      exact_mod_cast (show d + 1 = Nat.floor (α * Real.sqrt 2 / ε₀) by dsimp only [d]; omega)
    linarith
  have hlt_N1 : α * Real.sqrt 2 / ε₀ < ((d + 2 : ℕ) : ℝ) := by
    have h := Nat.lt_floor_add_one (α * Real.sqrt 2 / ε₀)
    have hc : ((d + 2 : ℕ) : ℝ) = (Nat.floor (α * Real.sqrt 2 / ε₀) : ℝ) + 1 := by
      exact_mod_cast (show d + 2 = Nat.floor (α * Real.sqrt 2 / ε₀) + 1 by dsimp only [d]; omega)
    linarith
  have hM_ge : α * Real.sqrt 2 / (6 * ε₀) ≤ (M : ℝ) := by
    have h6M : ((d + 2 : ℕ) : ℝ) ≤ 6 * (M : ℝ) := by
      exact_mod_cast (show d + 2 ≤ 6 * M by dsimp only [M]; omega)
    rw [div_le_iff₀ (by positivity)]; nlinarith [(div_lt_iff₀ hε₀).mp hlt_N1]
  refine ⟨hd3, hM1, hMd, hM_ge, fun k hk ↦ ?_⟩
  have h2kR : 2 * ((k : ℝ) + 1) ≤ (d : ℝ) + 1 := by
    exact_mod_cast (show 2 * (k + 1) ≤ d + 1 by dsimp only [M] at hk; omega)
  have hdk_pos : (0 : ℝ) < (d : ℝ) * ((k : ℝ) + 1) := by positivity
  have hsqrt_le : Real.sqrt ((d : ℝ) * ((k : ℝ) + 1)) ≤ ((d : ℝ) + 1) / Real.sqrt 2 := by
    have hsq : Real.sqrt ((d : ℝ) * ((k : ℝ) + 1)) ^ 2 ≤ (((d : ℝ) + 1) / Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt hdk_pos.le, div_pow, Real.sq_sqrt (by norm_num)]; nlinarith
    nlinarith [Real.sqrt_nonneg ((d : ℝ) * ((k : ℝ) + 1)),
      div_pos (show (0 : ℝ) < (d : ℝ) + 1 by positivity) hs2]
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hdk_pos)]
  have h1 := mul_le_mul_of_nonneg_left hsqrt_le hε₀.le
  have h3 : ε₀ * (((d : ℝ) + 1) / Real.sqrt 2) ≤ α := by
    rw [← mul_div_assoc, div_le_iff₀ hs2]; linarith [(le_div_iff₀ hε₀).mp hd1_le]
  linarith

/-- `lowerBidiagMul` as a continuous linear map on `Vec d`. -/
noncomputable def lowerBidiagCLM (d : ℕ) : Vec d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap
    { toFun := lowerBidiagMul
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 <| by
        ext j; simp only [lowerBidiagMul_apply, PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 <| by
        ext j; simp only [lowerBidiagMul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

/-- `upperBidiagMul` as a continuous linear map on `Vec d`. -/
noncomputable def upperBidiagCLM (d : ℕ) : Vec d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap
    { toFun := upperBidiagMul
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 <| by
        ext j; simp only [upperBidiagMul_apply, PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 <| by
        ext j; simp only [upperBidiagMul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

@[simp] theorem lowerBidiagCLM_apply {d : ℕ} (y : Vec d) : lowerBidiagCLM d y = lowerBidiagMul y :=
  rfl
@[simp] theorem upperBidiagCLM_apply {d : ℕ} (x : Vec d) : upperBidiagCLM d x = upperBidiagMul x :=
  rfl

end BilinearCore

/-! ### Even/Odd Lower-Bidiagonal Split Operators ($B_1, B_2$ and $A_1, A_2$) -/

section BidiagSplit

/-- Parity-filtered lower-bidiagonal operator: subtracts $2 y_{j-1}$ at $j > 0$ with
$j \equiv p \pmod 2$ ($p = 0$ gives $B_1 = A_1^\top$; $p = 1$ gives $B_2 = A_2^\top$). -/
def lowerBidiagParMul (p : ℕ) {d : ℕ} (y : Vec d) : Vec d :=
  WithLp.toLp 2 fun j : Fin d ↦
    if 0 < j.val ∧ j.val % 2 = p then y.ofLp j - 2 * y.ofLp ⟨j.val - 1, by omega⟩ else y.ofLp j
/-- Transpose of `lowerBidiagParMul p`. -/
def upperBidiagParMul (p : ℕ) {d : ℕ} (x : Vec d) : Vec d :=
  WithLp.toLp 2 fun j : Fin d ↦
    if h : j.val + 1 < d ∧ (j.val + 1) % 2 = p then x.ofLp j - 2 * x.ofLp ⟨j.val + 1, h.1⟩
    else x.ofLp j
/-- Even-subdiagonal operator $B_1 = A_1^\top$. -/
abbrev lowerBidiagEvenMul {d : ℕ} : Vec d → Vec d := lowerBidiagParMul 0
/-- Odd-subdiagonal operator $B_2 = A_2^\top$. -/
abbrev lowerBidiagOddMul {d : ℕ} : Vec d → Vec d := lowerBidiagParMul 1
/-- Transpose $A_1 = B_1^\top$. -/
abbrev upperBidiagEvenMul {d : ℕ} : Vec d → Vec d := upperBidiagParMul 0
/-- Transpose $A_2 = B_2^\top$. -/
abbrev upperBidiagOddMul {d : ℕ} : Vec d → Vec d := upperBidiagParMul 1
@[simp] theorem lowerBidiagParMul_apply (p : ℕ) {d : ℕ} (y : Vec d) (j : Fin d) :
    (lowerBidiagParMul p y).ofLp j =
      if 0 < j.val ∧ j.val % 2 = p then y.ofLp j - 2 * y.ofLp ⟨j.val - 1, by omega⟩
      else y.ofLp j := rfl
@[simp] theorem upperBidiagParMul_apply (p : ℕ) {d : ℕ} (x : Vec d) (j : Fin d) :
    (upperBidiagParMul p x).ofLp j =
      if h : j.val + 1 < d ∧ (j.val + 1) % 2 = p then x.ofLp j - 2 * x.ofLp ⟨j.val + 1, h.1⟩
      else x.ofLp j := rfl
/-- Sum identity $B_1 y + B_2 y = 2 B y$. -/
theorem lowerBidiagEvenMul_add_oddMul {d : ℕ} (y : Vec d) :
    lowerBidiagEvenMul y + lowerBidiagOddMul y = (2 : ℝ) • lowerBidiagMul y := by
  apply WithLp.ofLp_injective 2; ext j
  change (lowerBidiagParMul 0 y).ofLp j + (lowerBidiagParMul 1 y).ofLp j =
    2 * (lowerBidiagMul y).ofLp j
  simp only [lowerBidiagParMul_apply, lowerBidiagMul_apply]; split_ifs <;> first | omega | ring
private theorem sum_shift_par {d : ℕ} (p : ℕ) (g : Fin d → Fin d → ℝ) :
    (∑ j : Fin d, if h : 0 < j.val ∧ j.val % 2 = p then g ⟨j.val - 1, by omega⟩ j else 0) =
      ∑ j : Fin d, if h : j.val + 1 < d ∧ (j.val + 1) % 2 = p then g j ⟨j.val + 1, h.1⟩ else 0 := by
  cases d with
  | zero => simp
  | succ d' =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0L : (if h : 0 < (0 : Fin (d' + 1)).val ∧ (0 : Fin (d' + 1)).val % 2 = p then
        g ⟨(0 : Fin (d' + 1)).val - 1, by omega⟩ 0 else 0) = 0 := by simp
    have hlastR : (if h : (Fin.last d').val + 1 < d' + 1 ∧ ((Fin.last d').val + 1) % 2 = p then
        g (Fin.last d') ⟨(Fin.last d').val + 1, h.1⟩ else 0) = 0 := by simp
    rw [h0L, zero_add, hlastR, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hiff : (0 < (k.succ).val ∧ (k.succ).val % 2 = p) ↔
        ((k.castSucc).val + 1 < d' + 1 ∧ ((k.castSucc).val + 1) % 2 = p) := by
      simp only [Fin.val_succ, Fin.val_castSucc]; omega
    by_cases hc : (k.castSucc).val + 1 < d' + 1 ∧ ((k.castSucc).val + 1) % 2 = p
    · have hc' := hiff.mpr hc
      have hp : (⟨(k.succ).val - 1, by omega⟩ : Fin (d' + 1)) = k.castSucc := Fin.ext (by simp)
      have hs : (⟨(k.castSucc).val + 1, hc.1⟩ : Fin (d' + 1)) = k.succ := Fin.ext (by simp)
      simp only [hc, hc', and_self, ↓reduceDIte, hp, hs]
    · simp only [hc, mt hiff.mp hc, ↓reduceDIte]
/-- Adjoint identity $\langle x, B_p y \rangle = \langle A_p x, y \rangle$. -/
theorem inner_lowerBidiagParMul (p : ℕ) {d : ℕ} (x y : Vec d) :
    inner ℝ x (lowerBidiagParMul p y) = inner ℝ (upperBidiagParMul p x) y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    lowerBidiagParMul_apply, upperBidiagParMul_apply]
  have h1 : ∑ j : Fin d, (if 0 < j.val ∧ j.val % 2 = p then
        y.ofLp j - 2 * y.ofLp ⟨j.val - 1, by omega⟩ else y.ofLp j) * x.ofLp j =
      (∑ j : Fin d, y.ofLp j * x.ofLp j) - ∑ j : Fin d, if h : 0 < j.val ∧ j.val % 2 = p then
        2 * y.ofLp ⟨j.val - 1, by omega⟩ * x.ofLp j else 0 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
  have h2 : ∑ j : Fin d, y.ofLp j * (if h : j.val + 1 < d ∧ (j.val + 1) % 2 = p then
        x.ofLp j - 2 * x.ofLp ⟨j.val + 1, h.1⟩ else x.ofLp j) =
      (∑ j : Fin d, y.ofLp j * x.ofLp j) - ∑ j : Fin d,
        if h : j.val + 1 < d ∧ (j.val + 1) % 2 = p then
          2 * y.ofLp j * x.ofLp ⟨j.val + 1, h.1⟩ else 0 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
  rw [h1, h2, sum_shift_par p (fun a b ↦ 2 * y.ofLp a * x.ofLp b)]
/-- Operator norm bound $\|B_p y\| \le \frac{5}{2} \|y\|$. -/
theorem norm_lowerBidiagParMul_le {p d : ℕ} (y : Vec d) :
    ‖lowerBidiagParMul p y‖ ≤ (5 / 2 : ℝ) * ‖y‖ := by
  have hsq : ‖lowerBidiagParMul p y‖ ^ 2 ≤ ((5 / 2 : ℝ) * ‖y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, lowerBidiagParMul_apply]
    have hterm : ∀ j : Fin d,
        (if 0 < j.val ∧ j.val % 2 = p then
          y.ofLp j - 2 * y.ofLp ⟨j.val - 1, by omega⟩ else y.ofLp j) ^ 2 ≤
        (if j.val % 2 = p then 5 * (y.ofLp j) ^ 2 else (y.ofLp j) ^ 2) +
        (if h : 0 < j.val ∧ j.val % 2 = p then 5 * (y.ofLp ⟨j.val - 1, by omega⟩) ^ 2 else 0) :=
      fun j ↦ by
        split_ifs <;> first | omega | nlinarith [sq_nonneg (2 * y.ofLp j +
          y.ofLp ⟨j.val - 1, by omega⟩)]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm j
    rw [Finset.sum_add_distrib, sum_shift_par p (fun a _ ↦ 5 * (y.ofLp a) ^ 2),
      ← Finset.sum_add_distrib] at hsum
    have hcomb : ∑ j : Fin d, ((if j.val % 2 = p then 5 * (y.ofLp j) ^ 2 else (y.ofLp j) ^ 2) +
          if h : j.val + 1 < d ∧ (j.val + 1) % 2 = p then 5 * (y.ofLp j) ^ 2 else 0) ≤
        6 * ∑ j : Fin d, (y.ofLp j) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs <;> first | omega | nlinarith [sq_nonneg (y.ofLp j)]
    nlinarith [show 0 ≤ ∑ j : Fin d, (y.ofLp j) ^ 2 from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  nlinarith [norm_nonneg (lowerBidiagParMul p y), norm_nonneg y]
/-- Adjoint norm bound $\|A_p x\| \le \frac{5}{2} \|x\|$. -/
theorem norm_upperBidiagParMul_le {p d : ℕ} (x : Vec d) :
    ‖upperBidiagParMul p x‖ ≤ (5 / 2 : ℝ) * ‖x‖ := by
  have hinner : ‖upperBidiagParMul p x‖ ^ 2 ≤ (5 / 2 : ℝ) * ‖x‖ * ‖upperBidiagParMul p x‖ :=
    calc ‖upperBidiagParMul p x‖ ^ 2
        = inner ℝ x (lowerBidiagParMul p (upperBidiagParMul p x)) := by
            rw [inner_lowerBidiagParMul, real_inner_self_eq_norm_sq]
      _ ≤ ‖x‖ * ‖lowerBidiagParMul p (upperBidiagParMul p x)‖ :=
            le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
      _ ≤ ‖x‖ * ((5 / 2 : ℝ) * ‖upperBidiagParMul p x‖) :=
            mul_le_mul_of_nonneg_left (norm_lowerBidiagParMul_le _) (norm_nonneg x)
      _ = (5 / 2 : ℝ) * ‖x‖ * ‖upperBidiagParMul p x‖ := by ring
  nlinarith [norm_nonneg (upperBidiagParMul p x), norm_nonneg x]
/-- Continuous linear map for `lowerBidiagParMul p`. -/
noncomputable def lowerBidiagParCLM (p d : ℕ) : Vec d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap
    { toFun := lowerBidiagParMul p
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 <| by
        ext j; simp only [lowerBidiagParMul_apply, PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 <| by
        ext j; simp only [lowerBidiagParMul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
/-- Continuous linear map for `upperBidiagParMul p`. -/
noncomputable def upperBidiagParCLM (p d : ℕ) : Vec d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap
    { toFun := upperBidiagParMul p
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 <| by
        ext j; simp only [upperBidiagParMul_apply, PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 <| by
        ext j; simp only [upperBidiagParMul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

@[simp] theorem lowerBidiagParCLM_apply (p : ℕ) {d : ℕ} (y : Vec d) :
    lowerBidiagParCLM p d y = lowerBidiagParMul p y := rfl
@[simp] theorem upperBidiagParCLM_apply (p : ℕ) {d : ℕ} (x : Vec d) :
    upperBidiagParCLM p d x = upperBidiagParMul p x := rfl

end BidiagSplit

/-! ### Part 1: Theorem 3 (Communication-Round Lower Bound, Appendix E.1) -/

section Theorem3Rounds

/-- Linear operator $M_i$ in the balanced 3-group construction. -/
noncomputable def ccRoundsOp (n d : ℕ) (δ : ℝ) (i : Fin n) : Vec d →L[ℝ] Vec d :=
  if 1 ≤ i.val ∧ i.val ≤ n / 3 then (δ / 4) • lowerBidiagParCLM 0 d
  else if n / 3 + 1 ≤ i.val ∧ i.val ≤ 2 * (n / 3) then (δ / 4) • lowerBidiagParCLM 1 d
  else 0
/-- Adjoint operator $M_i^\top$ for `ccRoundsOp`. -/
noncomputable def ccRoundsOpAdj (n d : ℕ) (δ : ℝ) (i : Fin n) : Vec d →L[ℝ] Vec d :=
  if 1 ≤ i.val ∧ i.val ≤ n / 3 then (δ / 4) • upperBidiagParCLM 0 d
  else if n / 3 + 1 ≤ i.val ∧ i.val ≤ 2 * (n / 3) then (δ / 4) • upperBidiagParCLM 1 d
  else 0
/-- Linear shift $b_i$ for `ccRoundsLocalObj`. -/
noncomputable def ccRoundsShift (n d : ℕ) (δ Ry : ℝ) (i : Fin n) : Vec d :=
  if 1 ≤ i.val ∧ i.val ≤ n / 3 then (δ * Ry / (2 * Real.sqrt d)) • stdBasis0 d else 0
/-- Local objective $f_i$ for Theorem 3 (`\label{def:ficc}`, transposed and balanced). -/
noncomputable def ccRoundsLocalObj (n d : ℕ) (δ Ry : ℝ) (i : Fin n) :
    SaddleSpace (Vec d) (Vec d) → ℝ :=
  bilinearObj (ccRoundsOp n d δ i) (ccRoundsShift n d δ Ry i)
/-- Definitional unfolding of `ccRoundsLocalObj`. -/
theorem ccRoundsLocalObj_def (n d : ℕ) (δ Ry : ℝ) (i : Fin n) :
    ccRoundsLocalObj n d δ Ry i =
      bilinearObj (ccRoundsOp n d δ i) (ccRoundsShift n d δ Ry i) := rfl
/-- Local $x$-gradient oracle for `ccRoundsLocalObj`. -/
noncomputable def ccRoundsGradX (n d : ℕ) (δ Ry : ℝ) (i : Fin n) (_x y : Vec d) : Vec d :=
  ccRoundsOp n d δ i y - ccRoundsShift n d δ Ry i
/-- Local $y$-gradient oracle for `ccRoundsLocalObj`. -/
noncomputable def ccRoundsGradY (n d : ℕ) (δ : ℝ) (i : Fin n) (x _y : Vec d) : Vec d :=
  ccRoundsOpAdj n d δ i x
/-- Adjoint identity for `ccRoundsOp` and `ccRoundsOpAdj`. -/
theorem inner_ccRoundsOp (n d : ℕ) (δ : ℝ) (i : Fin n) (x y : Vec d) :
    inner ℝ x (ccRoundsOp n d δ i y) = inner ℝ (ccRoundsOpAdj n d δ i x) y := by
  unfold ccRoundsOp ccRoundsOpAdj
  split_ifs <;> simp only [smul_apply, zero_apply, lowerBidiagParCLM_apply, upperBidiagParCLM_apply,
    inner_smul_right, inner_smul_left, conj_trivial, inner_zero_right, inner_zero_left,
    inner_lowerBidiagParMul]

private theorem card_filter_block {n a m : ℕ} (h : a + m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < a + m).card = m := by
  let S := Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < a + m
  let e : Fin m ≃ {i : Fin n // i ∈ S} :=
    { toFun := fun k ↦ ⟨⟨a + k.val, by omega⟩, by simp [S]⟩
      invFun := fun i ↦ ⟨i.val.val - a, by have := (Finset.mem_filter.mp i.2).2; omega⟩
      left_inv := fun _ ↦ Fin.ext (by simp)
      right_inv := fun i ↦ Subtype.ext (Fin.ext (by
        have := (Finset.mem_filter.mp i.2).2; simp; omega)) }
  rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]

/-- Exact formula for `avgObjective (ccRoundsLocalObj n d δ Ry)`. -/
theorem avgObjective_ccRoundsLocalObj {n d : ℕ} (hn : 3 ≤ n) (δ Ry : ℝ)
    (z : SaddleSpace (Vec d) (Vec d)) :
    avgObjective (ccRoundsLocalObj n d δ Ry) z =
      (((n / 3 : ℕ) : ℝ) / (n : ℝ) * (δ / 2)) * inner ℝ z.fst (lowerBidiagMul z.snd) -
      ((((n / 3 : ℕ) : ℝ) / (n : ℝ) * (δ / 2)) * Ry / Real.sqrt d) *
        inner ℝ (stdBasis0 d) z.fst := by
  set m := n / 3
  let g1 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < 1 + m
  let g2 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ m + 1 ≤ i.val ∧ i.val < m + 1 + m
  have hterm : ∀ i : Fin n, ccRoundsLocalObj n d δ Ry i z =
      (if i ∈ g1 then (δ / 4) * inner ℝ z.fst (lowerBidiagEvenMul z.snd) -
        (δ * Ry / (2 * Real.sqrt d)) * inner ℝ (stdBasis0 d) z.fst else 0) +
      (if i ∈ g2 then (δ / 4) * inner ℝ z.fst (lowerBidiagOddMul z.snd) else 0) := fun i ↦ by
    rw [ccRoundsLocalObj_def, bilinearObj_def]; unfold ccRoundsOp ccRoundsShift
    have hg1 : i ∈ g1 ↔ 1 ≤ i.val ∧ i.val ≤ n / 3 := by simp [g1, m]; omega
    have hg2 : i ∈ g2 ↔ n / 3 + 1 ≤ i.val ∧ i.val ≤ 2 * (n / 3) := by simp [g2, m]; omega
    simp only [hg1, hg2]
    split_ifs <;> first | omega | simp only [add_zero, zero_add, sub_zero, smul_apply, zero_apply,
      lowerBidiagParCLM_apply, inner_smul_right, inner_smul_left, conj_trivial, inner_zero_right,
      inner_zero_left]
  have hcard1 : g1.card = m := card_filter_block (by omega)
  have hcard2 : g2.card = m := card_filter_block (by omega)
  rw [avgObjective_def]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    hcard1, hcard2, nsmul_eq_mul]
  have hadd : inner ℝ z.fst (lowerBidiagEvenMul z.snd) +
      inner ℝ z.fst (lowerBidiagOddMul z.snd) = 2 * inner ℝ z.fst (lowerBidiagMul z.snd) := by
    rw [← inner_add_right, lowerBidiagEvenMul_add_oddMul, inner_smul_right]
  linear_combination (n : ℝ)⁻¹ * (m : ℝ) * (δ / 4) * hadd

/-- **Proposition 2**: `ccRoundsLocalObj` is $L$-smooth,
convex-concave, and $\delta$-second-order similar, with duality gap at least
$\frac{\lfloor n/3 \rfloor}{n} \frac{\delta R_x R_y}{2\sqrt{d(k+1)}}$ on $\mathcal{F}_k$. -/
theorem prop_lowerccrounds {n d : ℕ} (hn : 3 ≤ n) (hd : 0 < d)
    {δ L Rx Ry : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L) (hRx : 0 < Rx) (hRy : 0 < Ry) :
    let f := ccRoundsLocalObj n d δ Ry
    let F := fun i ↦ canonicalSaddleOp (f i)
    let Xset := Metric.closedBall (0 : Vec d) Rx
    let Yset := Metric.closedBall (0 : Vec d) Ry
    (∀ i, IsSmoothOp (F i) L) ∧
    (∀ i, IsConvexConcave (f i) (F i)) ∧
    IsSecondOrderSimilar f δ ∧
    (∀ {k : ℕ}, k < d → ∀ {x y : Vec d}, x ∈ Xset → y ∈ Yset → inZeroChain k y →
      (((n / 3 : ℕ) : ℝ) / (n : ℝ)) * δ * Rx * Ry /
          (2 * Real.sqrt ((d : ℝ) * ((k : ℝ) + 1))) ≤
        dualityGap Xset Yset (avgObjective f) (mkZ x y)) := by
  intro f F Xset Yset
  have hnorm_op : ∀ i (y : Vec d), ‖ccRoundsOp n d δ i y‖ ≤ (5 / 8 : ℝ) * δ * ‖y‖ := fun i y ↦ by
    unfold ccRoundsOp; split_ifs
    · rw [smul_apply, norm_smul, Real.norm_of_nonneg (by positivity), lowerBidiagParCLM_apply]
      nlinarith [norm_lowerBidiagParMul_le (p := 0) y]
    · rw [smul_apply, norm_smul, Real.norm_of_nonneg (by positivity), lowerBidiagParCLM_apply]
      nlinarith [norm_lowerBidiagParMul_le (p := 1) y]
    · simp only [zero_apply, norm_zero]; positivity
  have hnorm_adj : ∀ i (x : Vec d), ‖ccRoundsOpAdj n d δ i x‖ ≤ (5 / 8 : ℝ) * δ * ‖x‖ :=
    fun i x ↦ by
    unfold ccRoundsOpAdj; split_ifs
    · rw [smul_apply, norm_smul, Real.norm_of_nonneg (by positivity), upperBidiagParCLM_apply]
      nlinarith [norm_upperBidiagParMul_le (p := 0) x]
    · rw [smul_apply, norm_smul, Real.norm_of_nonneg (by positivity), upperBidiagParCLM_apply]
      nlinarith [norm_upperBidiagParMul_le (p := 1) x]
    · simp only [zero_apply, norm_zero]; positivity
  set c : ℝ := ((n / 3 : ℕ) : ℝ) / (n : ℝ) * (δ / 2)
  refine ⟨fun i ↦ isSmoothOp_bilinearObj _ _ _ (inner_ccRoundsOp n d δ i) (by linarith)
      (fun y ↦ le_trans (hnorm_op i y) (by nlinarith [norm_nonneg y]))
      (fun x ↦ le_trans (hnorm_adj i x) (by nlinarith [norm_nonneg x])),
    fun i ↦ isConvexConcave_bilinearObj _ _ _ (inner_ccRoundsOp n d δ i),
    ⟨fun i ↦ differentiable_bilinearObj _ _ _ (inner_ccRoundsOp n d δ i),
     fun i ↦ differentiable_gradient_bilinearObj _ _ _ (inner_ccRoundsOp n d δ i), fun i z ↦ ?_⟩,
    fun {k} hk {x y} hx hy hy_chain ↦ ?_⟩
  · have havg_eq : avgObjective f =
        bilinearObj (c • lowerBidiagCLM d) ((c * Ry / Real.sqrt d) • stdBasis0 d) := by
      ext w; rw [avgObjective_ccRoundsLocalObj hn δ Ry w, bilinearObj_def, smul_apply,
        lowerBidiagCLM_apply, inner_smul_right, inner_smul_left, conj_trivial]
    have hadj_avg : ∀ x y, inner ℝ x ((c • lowerBidiagCLM d) y) =
        inner ℝ ((c • upperBidiagCLM d) x) y := fun x y ↦ by
      simp only [smul_apply, lowerBidiagCLM_apply, upperBidiagCLM_apply,
        inner_smul_right, inner_smul_left, conj_trivial, inner_lowerBidiagMul]
    dsimp only [f]
    rw [ccRoundsLocalObj_def, hessianOp_bilinearObj _ _ _ (inner_ccRoundsOp n d δ i), havg_eq,
      hessianOp_bilinearObj _ _ _ hadj_avg]
    have h1 := norm_bilinearHessianCLM_le _ _ (by positivity : (0 : ℝ) ≤ (5 / 8) * δ)
      (hnorm_op i) (hnorm_adj i)
    have hc_le : 2 * c ≤ δ / 3 := by
      have hm3R : 3 * ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 3
      have hdiv : ((n / 3 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      dsimp only [c]; nlinarith
    have hc_nn : 0 ≤ c := by positivity
    have h2 : ‖bilinearHessianCLM (c • lowerBidiagCLM d) (c • upperBidiagCLM d)‖ ≤ δ / 3 :=
      norm_bilinearHessianCLM_le _ _ (by positivity)
        (fun y ↦ by rw [smul_apply, norm_smul, Real.norm_of_nonneg hc_nn, lowerBidiagCLM_apply]
                    nlinarith [norm_lowerBidiagMul_le y, norm_nonneg y])
        (fun x ↦ by rw [smul_apply, norm_smul, Real.norm_of_nonneg hc_nn, upperBidiagCLM_apply]
                    nlinarith [norm_upperBidiagMul_le x, norm_nonneg x])
    linarith [norm_sub_le (bilinearHessianCLM (ccRoundsOp n d δ i) (ccRoundsOpAdj n d δ i))
      (bilinearHessianCLM (c • lowerBidiagCLM d) (c • upperBidiagCLM d))]
  · have hm_pos : 0 < n / 3 := Nat.div_pos hn (by norm_num)
    have hgap := lowerBidiag_closedBall_dualityGap_ge hd hk (by positivity : 0 < c) hRx hRy
      (fun z ↦ avgObjective_ccRoundsLocalObj hn δ Ry z) hx hy hy_chain
    linarith [show c * Rx * Ry / Real.sqrt ((d : ℝ) * ((k : ℝ) + 1)) =
      (((n / 3 : ℕ) : ℝ) / (n : ℝ)) * δ * Rx * Ry /
        (2 * Real.sqrt ((d : ℝ) * ((k : ℝ) + 1))) by dsimp only [c]; ring]

/-- **Lemma**: zero-chain step for `ccRoundsLocalObj`. -/
theorem lem_zero_chain {n d k : ℕ} (δ Ry : ℝ) (i : Fin n) {x y : Vec d}
    (hx : inZeroChain k x) (hy : inZeroChain k y) :
    inZeroChain (if (1 ≤ i.val ∧ i.val ≤ n / 3 ∧ k % 2 = 0) ∨
        (n / 3 + 1 ≤ i.val ∧ i.val ≤ 2 * (n / 3) ∧ k % 2 = 1) then k + 1 else k)
      (ccRoundsGradX n d δ Ry i x y) ∧
    inZeroChain (if (1 ≤ i.val ∧ i.val ≤ n / 3 ∧ k % 2 = 0) ∨
        (n / 3 + 1 ≤ i.val ∧ i.val ≤ 2 * (n / 3) ∧ k % 2 = 1) then k + 1 else k)
      (ccRoundsGradY n d δ i x y) := by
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
  unfold ccRoundsGradX ccRoundsGradY ccRoundsOp ccRoundsOpAdj ccRoundsShift
  split_ifs with hact hg1 hg2
  · simp only [smul_apply, lowerBidiagParCLM_apply, upperBidiagParCLM_apply]
    exact ⟨inZeroChain_sub (inZeroChain_smul _ (hlower 0 (k + 1) (fun _ ↦ le_rfl) (by omega)))
        (inZeroChain_smul _ (he0 (k + 1) (by omega))),
      inZeroChain_smul _ (inZeroChain_mono (Nat.le_succ k) (hupper 0))⟩
  · simp only [sub_zero, smul_apply, lowerBidiagParCLM_apply, upperBidiagParCLM_apply]
    exact ⟨inZeroChain_smul _ (hlower 1 (k + 1) (fun _ ↦ le_rfl) (by omega)),
      inZeroChain_smul _ (inZeroChain_mono (Nat.le_succ k) (hupper 1))⟩
  · omega
  · simp only [smul_apply, lowerBidiagParCLM_apply, upperBidiagParCLM_apply]
    exact ⟨inZeroChain_sub (inZeroChain_smul _ (hlower 0 k (by omega) (fun _ ↦ le_rfl)))
        (inZeroChain_smul _ (he0 k (by omega))), inZeroChain_smul _ (hupper 0)⟩
  · simp only [sub_zero, smul_apply, lowerBidiagParCLM_apply, upperBidiagParCLM_apply]
    exact ⟨inZeroChain_smul _ (hlower 1 k (by omega) (fun _ ↦ le_rfl)),
      inZeroChain_smul _ (hupper 1)⟩
  · simp only [zero_apply, sub_zero]; exact ⟨inZeroChain_zero _, inZeroChain_zero _⟩

/-- Communication-round subspace invariant for Theorem 3. -/
def ccRoundsInv {n d : ℕ} (r : ℕ) (M : DFOMemory n d) : Prop :=
  (∀ i : Fin n, M.memX i ≤ zeroChainSubspace d (r + 1) ∧
    M.memY i ≤ zeroChainSubspace d (r + 1)) ∧
  (∀ i : Fin n,
    (r % 2 = 0 → ¬(1 ≤ i.val ∧ i.val ≤ n / 3)) →
    (r % 2 = 1 → ¬(n / 3 + 1 ≤ i.val ∧ i.val ≤ 2 * (n / 3))) →
    M.memX i ≤ zeroChainSubspace d r ∧ M.memY i ≤ zeroChainSubspace d r)

private theorem span_singleton_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Submodule ℝ E} {v : E} (h : v ∈ S) : Submodule.span ℝ {v} ≤ S :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)

/-- Any `DFOTrace` for `ccRoundsLocalObj` keeps server `0`'s memory inside
$\mathcal{F}_{\mathrm{rounds}} \times \mathcal{F}_{\mathrm{rounds}}$. -/
theorem dfoTrace_ccRounds_server_mem {n d : ℕ} (hn : 3 ≤ n) (δ Ry : ℝ)
    {M : DFOMemory n d} {rounds comm grads : ℕ}
    (htr : DFOTrace (by omega : 0 < n) (ccRoundsGradX n d δ Ry) (ccRoundsGradY n d δ)
      M rounds comm grads) :
    M.memX ⟨0, by omega⟩ ≤ zeroChainSubspace d rounds ∧
    M.memY ⟨0, by omega⟩ ≤ zeroChainSubspace d rounds := by
  have hinv : ccRoundsInv rounds M := by
    have hstep_comm : ∀ {r : ℕ} {M' : DFOMemory n d},
        (∀ i, M'.memX i ≤ zeroChainSubspace d (r + 1) ∧ M'.memY i ≤ zeroChainSubspace d (r + 1)) →
        ccRoundsInv (r + 1) M' := fun {r M'} hall ↦
      ⟨fun i ↦ ⟨le_trans (hall i).1 (fun _ hv ↦ inZeroChain_mono (Nat.le_succ _) hv),
        le_trans (hall i).2 (fun _ hv ↦ inZeroChain_mono (Nat.le_succ _) hv)⟩, fun i _ _ ↦ hall i⟩
    induction htr with
    | init => exact ⟨fun _ ↦ ⟨bot_le, bot_le⟩, fun _ _ _ ↦ ⟨bot_le, bot_le⟩⟩
    | @clientToServer M r _ _ S _ ih =>
      refine hstep_comm fun i ↦ ?_
      simp only [DFOMemory.commClientToServer_memX, DFOMemory.commClientToServer_memY]; split_ifs
      · exact ⟨sup_le (ih.1 _).1 (Finset.sup_le fun j _ ↦ (ih.1 j).1),
          sup_le (ih.1 _).2 (Finset.sup_le fun j _ ↦ (ih.1 j).2)⟩
      · exact ih.1 i
    | @serverToClient M r _ _ S _ ih =>
      refine hstep_comm fun i ↦ ?_
      simp only [DFOMemory.commServerToClient_memX, DFOMemory.commServerToClient_memY]; split_ifs
      · exact ⟨sup_le (ih.1 i).1 (ih.1 _).1, sup_le (ih.1 i).2 (ih.1 _).2⟩
      · exact ih.1 i
    | @localCall M r _ _ i x' y' hx' hy' _ ih =>
      refine ⟨fun j ↦ ?_, fun j hj0 hj1 ↦ ?_⟩
      · simp only [DFOMemory.localGradCall_memX, DFOMemory.localGradCall_memY]; split_ifs with hji
        · subst hji
          by_cases hact : (r % 2 = 0 ∧ 1 ≤ j.val ∧ j.val ≤ n / 3) ∨
              (r % 2 = 1 ∧ n / 3 + 1 ≤ j.val ∧ j.val ≤ 2 * (n / 3))
          · have hzc := lem_zero_chain (k := r + 1) δ Ry j ((ih.1 j).1 hx') ((ih.1 j).2 hy')
            simp only [show ¬((1 ≤ j.val ∧ j.val ≤ n / 3 ∧ (r + 1) % 2 = 0) ∨
              (n / 3 + 1 ≤ j.val ∧ j.val ≤ 2 * (n / 3) ∧ (r + 1) % 2 = 1)) by omega,
              ↓reduceIte] at hzc
            exact ⟨sup_le (ih.1 j).1 (span_singleton_le hzc.1),
              sup_le (ih.1 j).2 (span_singleton_le hzc.2)⟩
          · have hsub := ih.2 j (fun h0 h ↦ hact (Or.inl ⟨h0, h⟩))
              (fun h1 h ↦ hact (Or.inr ⟨h1, h⟩))
            have hzc := lem_zero_chain (k := r) δ Ry j (hsub.1 hx') (hsub.2 hy')
            simp only [show ¬((1 ≤ j.val ∧ j.val ≤ n / 3 ∧ r % 2 = 0) ∨
              (n / 3 + 1 ≤ j.val ∧ j.val ≤ 2 * (n / 3) ∧ r % 2 = 1)) by omega, ↓reduceIte] at hzc
            exact ⟨sup_le (ih.1 j).1 (span_singleton_le (inZeroChain_mono (Nat.le_succ r) hzc.1)),
              sup_le (ih.1 j).2 (span_singleton_le (inZeroChain_mono (Nat.le_succ r) hzc.2))⟩
        · exact ih.1 j
      · simp only [DFOMemory.localGradCall_memX, DFOMemory.localGradCall_memY]; split_ifs with hji
        · subst hji
          have hsub := ih.2 j hj0 hj1
          have hzc := lem_zero_chain (k := r) δ Ry j (hsub.1 hx') (hsub.2 hy')
          have hinact : ¬((1 ≤ j.val ∧ j.val ≤ n / 3 ∧ r % 2 = 0) ∨
              (n / 3 + 1 ≤ j.val ∧ j.val ≤ 2 * (n / 3) ∧ r % 2 = 1)) := by
            rintro (⟨h1, h2, h0⟩ | ⟨h1, h2, h3⟩) <;> [exact hj0 h0 ⟨h1, h2⟩; exact hj1 h3 ⟨h1, h2⟩]
          simp only [hinact, ↓reduceIte] at hzc
          exact ⟨sup_le hsub.1 (span_singleton_le hzc.1), sup_le hsub.2 (span_singleton_le hzc.2)⟩
        · exact ih.2 j hj0 hj1
  exact hinv.2 ⟨0, by omega⟩ (fun _ ⟨h, _⟩ ↦ by change 1 ≤ 0 at h; omega)
    (fun _ ⟨h, _⟩ ↦ by change n / 3 + 1 ≤ 0 at h; omega)

private noncomputable def coord0CLM3 : Vec 3 →L[ℝ] Vec 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (v.ofLp ⟨0, by decide⟩) • stdBasis0 3
      map_add' := fun u v ↦ by simp only [PiLp.add_apply, add_smul]
      map_smul' := fun c u ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul] }

@[simp] private lemma coord0CLM3_apply (v : Vec 3) :
    coord0CLM3 v = (v.ofLp ⟨0, by decide⟩) • stdBasis0 3 := rfl

private lemma inner_coord0CLM3 (x y : Vec 3) :
    inner ℝ x (coord0CLM3 y) = inner ℝ (coord0CLM3 x) y := by
  have hx := inner_stdBasis0 (by decide : 0 < 3) x
  have hy := inner_stdBasis0 (by decide : 0 < 3) y
  rw [real_inner_comm] at hx
  simp only [coord0CLM3_apply, inner_smul_right, inner_smul_left, conj_trivial, hx, hy, mul_comm]

private lemma norm_stdBasis0_three : ‖stdBasis0 3‖ = 1 := by
  nlinarith [norm_nonneg (stdBasis0 3), show ‖stdBasis0 3‖ ^ 2 = 1 from by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [stdBasis0_apply]]

private lemma norm_coord0CLM3_le (v : Vec 3) : ‖coord0CLM3 v‖ ≤ ‖v‖ := by
  rw [coord0CLM3_apply, norm_smul, Real.norm_eq_abs, norm_stdBasis0_three, mul_one]
  have hsq : |v.ofLp ⟨0, by decide⟩| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [sq_abs, EuclideanSpace.norm_sq_eq]
    simpa using Finset.single_le_sum (f := fun j : Fin 3 ↦ (v.ofLp j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ⟨0, by decide⟩)
  nlinarith [abs_nonneg (v.ofLp ⟨0, by decide⟩), norm_nonneg v]

private lemma dfoTrace_rounds_zero_mem_bot {n d : ℕ} (hn : 0 < n)
    {gradX gradY : Fin n → Vec d → Vec d → Vec d}
    (h0 : gradX ⟨0, hn⟩ 0 0 = 0 ∧ gradY ⟨0, hn⟩ 0 0 = 0)
    {M : DFOMemory n d} {rounds comm grads : ℕ}
    (htr : DFOTrace hn gradX gradY M rounds comm grads) (hr : rounds = 0) :
    M.memX ⟨0, hn⟩ = ⊥ ∧ M.memY ⟨0, hn⟩ = ⊥ := by
  induction htr with
  | init => exact ⟨rfl, rfl⟩
  | clientToServer _ _ => omega
  | serverToClient _ _ => omega
  | @localCall M' r' c' g' i x' y' hx' hy' _ ih =>
    obtain ⟨ihX, ihY⟩ := ih hr
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; rw [ihX, Submodule.mem_bot] at hx'; rw [ihY, Submodule.mem_bot] at hy'
      subst hx'; subst hy'
      simp only [DFOMemory.localGradCall_memX, DFOMemory.localGradCall_memY, ↓reduceIte,
        h0.1, h0.2, Submodule.span_zero_singleton, sup_bot_eq]
      exact ⟨ihX, ihY⟩
    · simp only [DFOMemory.localGradCall_memX, DFOMemory.localGradCall_memY, Ne.symm hi,
        ↓reduceIte]
      exact ⟨ihX, ihY⟩

private lemma coord0_dualityGap_zero_ge {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    c * R ^ 2 ≤ dualityGap (Metric.closedBall (0 : Vec 3) R) (Metric.closedBall (0 : Vec 3) R)
      (bilinearObj (c • coord0CLM3) ((c * R) • stdBasis0 3)) (mkZ 0 0) := by
  set fAvg := bilinearObj (c • coord0CLM3) ((c * R) • stdBasis0 3)
  set Xset : Set (Vec 3) := Metric.closedBall 0 R
  have hf_eval : ∀ x' y' : Vec 3,
      fAvg (mkZ x' y') = c * x'.ofLp ⟨0, by decide⟩ * y'.ofLp ⟨0, by decide⟩ -
        c * R * x'.ofLp ⟨0, by decide⟩ := fun x' y' ↦ by
    simp only [fAvg, bilinearObj_def, mkZ_fst, mkZ_snd, smul_apply, coord0CLM3_apply,
      inner_smul_right, inner_smul_left, conj_trivial]
    rw [real_inner_comm (stdBasis0 3) x', inner_stdBasis0 (by decide : 0 < 3)]
    ring
  have hYbdd : BddAbove ((fun y' ↦ fAvg (mkZ 0 y')) '' Xset) :=
    ⟨0, by rintro _ ⟨y', _, rfl⟩; dsimp only; rw [hf_eval]; simp⟩
  have hsup : 0 ≤ sSup ((fun y' ↦ fAvg (mkZ 0 y')) '' Xset) :=
    (show fAvg (mkZ 0 0) = 0 by rw [hf_eval]; simp) ▸
      le_csSup hYbdd ⟨0, Metric.mem_closedBall_self hR.le, rfl⟩
  have hXbdd : BddBelow ((fun x' ↦ fAvg (mkZ x' 0)) '' Xset) := by
    refine ⟨-(c * R ^ 2), ?_⟩; rintro _ ⟨x', hx', rfl⟩
    have hxR : ‖x'‖ ≤ R := by simpa [Xset, Metric.mem_closedBall, dist_zero_right] using hx'
    have hx0 : |x'.ofLp ⟨0, by decide⟩| ≤ R := by
      have h1 := norm_coord0CLM3_le x'
      rw [coord0CLM3_apply, norm_smul, Real.norm_eq_abs, norm_stdBasis0_three, mul_one] at h1
      exact le_trans h1 hxR
    dsimp only; rw [hf_eval]; simp only [PiLp.zero_apply, mul_zero, zero_sub]
    nlinarith [le_trans (le_abs_self _) hx0, show 0 ≤ c * R by positivity]
  have hxStar_mem : R • stdBasis0 3 ∈ Xset := by
    simp [Xset, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hR.le, norm_stdBasis0_three]
  have hinf : sInf ((fun x' ↦ fAvg (mkZ x' 0)) '' Xset) ≤ -(c * R ^ 2) :=
    (show fAvg (mkZ (R • stdBasis0 3) 0) = -(c * R ^ 2) by
      rw [hf_eval]; simp [stdBasis0_apply]; ring) ▸
      csInf_le hXbdd ⟨R • stdBasis0 3, hxStar_mem, rfl⟩
  have hgap_def : dualityGap Xset Xset fAvg (mkZ 0 0) =
      sSup ((fun y' ↦ fAvg (mkZ 0 y')) '' Xset) -
        sInf ((fun x' ↦ fAvg (mkZ x' 0)) '' Xset) := rfl
  linarith

/-- **Theorem 3**: For $0 < \delta \le L$, $n \ge 3$, $D > 0$,
and $0 < \varepsilon \le \delta D^2 / (12 \sqrt{2})$, any DFO trace using at most
$\delta D^2 / (240 \sqrt{2} \varepsilon) = \Omega(\delta D^2 / \varepsilon)$ communication rounds
incurs duality gap at least $\varepsilon$. -/
theorem thm_lowerboundKcc {n : ℕ} (hn : 3 ≤ n) {δ L D ε : ℝ}
    (hδ : 0 < δ) (hδL : δ ≤ L) (hD : 0 < D) (hε : 0 < ε)
    (hε_le : ε ≤ δ * D ^ 2 / (12 * Real.sqrt 2)) :
    ∃ (d : ℕ) (f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ)
      (Xset Yset : Set (Vec d)),
      3 ≤ d ∧
      Xset.Nonempty ∧ IsClosed Xset ∧ Convex ℝ Xset ∧
      Yset.Nonempty ∧ IsClosed Yset ∧ Convex ℝ Yset ∧
      HasDiameterBound (prodConstraint Xset Yset) D ∧
      (∀ i, IsSmoothOp (canonicalSaddleOp (f i)) L) ∧
      (∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i))) ∧
      IsSecondOrderSimilar f δ ∧
      (∀ {M : DFOMemory n d} {rounds comm grads : ℕ},
        DFOTrace (by omega : 0 < n)
          (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
          (fun i x y ↦ (gradient (f i) (mkZ x y)).snd)
          M rounds comm grads →
        (rounds : ℝ) ≤ δ * D ^ 2 / (240 * Real.sqrt 2 * ε) →
        ∀ {x y : Vec d}, x ∈ Xset → y ∈ Yset →
          x ∈ M.memX ⟨0, by omega⟩ → y ∈ M.memY ⟨0, by omega⟩ →
          ε ≤ dualityGap Xset Yset (avgObjective f) (mkZ x y)) := by
  by_cases hε_small : ε ≤ δ * D ^ 2 / (160 * Real.sqrt 2)
  · set α : ℝ := δ * D ^ 2 / 80
    have hα_s2 : α * Real.sqrt 2 = δ * D ^ 2 / (40 * Real.sqrt 2) := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      dsimp only [α]; rw [div_mul_eq_mul_div, div_eq_div_iff (by norm_num) (by positivity)]
      linear_combination δ * D ^ 2 * 40 * h2
    have hbound : ε ≤ α * Real.sqrt 2 / 4 := by
      rw [hα_s2]
      linarith [show δ * D ^ 2 / (40 * Real.sqrt 2) / 4 = δ * D ^ 2 / (160 * Real.sqrt 2) by ring]
    obtain ⟨hd3, _, hMd, _, hgap_k⟩ := coord_scaling_of_alpha (by positivity : 0 < α) hε hbound
    set d : ℕ := Nat.floor (α * Real.sqrt 2 / ε) - 1
    set M₀ : ℕ := (d - 1) / 2
    set R : ℝ := D / (2 * Real.sqrt 2)
    have hR : 0 < R := by positivity
    obtain ⟨hsmooth, hcc, hss, hgap⟩ := prop_lowerccrounds hn (by omega : 0 < d) hδ hδL hR hR
    refine ⟨d, ccRoundsLocalObj n d δ R, Metric.closedBall 0 R, Metric.closedBall 0 R,
      hd3, Metric.nonempty_closedBall.mpr hR.le, Metric.isClosed_closedBall,
      convex_closedBall 0 R, Metric.nonempty_closedBall.mpr hR.le, Metric.isClosed_closedBall,
      convex_closedBall 0 R, closedBall_prod_hasDiameterBound hD, hsmooth, hcc, hss,
      fun {Mem rounds comm grads} htr hrounds {x y} hx hy _ hyM ↦ ?_⟩
    have hgradX : (fun i x y ↦ (gradient (ccRoundsLocalObj n d δ R i) (mkZ x y)).fst) =
        ccRoundsGradX n d δ R := funext fun i ↦ funext fun x ↦ funext fun y ↦ by
      rw [ccRoundsLocalObj_def, gradient_bilinearObj _ _ _ (inner_ccRoundsOp n d δ i)]; rfl
    have hgradY : (fun i x y ↦ (gradient (ccRoundsLocalObj n d δ R i) (mkZ x y)).snd) =
        ccRoundsGradY n d δ := funext fun i ↦ funext fun x ↦ funext fun y ↦ by
      rw [ccRoundsLocalObj_def, gradient_bilinearObj _ _ _ (inner_ccRoundsOp n d δ i)]; rfl
    rw [hgradX, hgradY] at htr
    have hserv := dfoTrace_ccRounds_server_mem hn δ R htr
    have hrounds_le_M : rounds ≤ M₀ := by
      have h1 : α * Real.sqrt 2 / (6 * ε) = δ * D ^ 2 / (240 * Real.sqrt 2 * ε) := by
        rw [hα_s2]; ring
      exact_mod_cast (show (rounds : ℝ) ≤ (M₀ : ℝ) by linarith)
    have hgap1 := hgap (lt_of_le_of_lt hrounds_le_M hMd) hx hy (hserv.2 hyM)
    have hmn : (1 / 5 : ℝ) ≤ ((n / 3 : ℕ) : ℝ) / (n : ℝ) := by
      have h5m : (n : ℝ) ≤ 5 * ((n / 3 : ℕ) : ℝ) := by
        exact_mod_cast (show n ≤ 5 * (n / 3) by omega)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hden : 0 < Real.sqrt ((d : ℝ) * ((rounds : ℝ) + 1)) := by positivity
    have halpha_le : α / Real.sqrt ((d : ℝ) * ((rounds : ℝ) + 1)) ≤
        (((n / 3 : ℕ) : ℝ) / (n : ℝ)) * δ * R * R /
          (2 * Real.sqrt ((d : ℝ) * ((rounds : ℝ) + 1))) := by
      rw [div_le_div_iff₀ hden (by positivity)]
      have hnum : α * 2 ≤ (((n / 3 : ℕ) : ℝ) / (n : ℝ)) * (δ * (R * R)) := by
        rw [halfSqrtTwo_sq D]; dsimp only [α]
        linarith [mul_le_mul_of_nonneg_right hmn (by positivity : 0 ≤ δ * (D ^ 2 / 8))]
      nlinarith
    exact le_trans (hgap_k rounds hrounds_le_M) (le_trans halpha_le hgap1)
  · push Not at hε_small
    set R : ℝ := D / (2 * Real.sqrt 2)
    have hR : 0 < R := by positivity
    let Mi : Fin n → Vec 3 →L[ℝ] Vec 3 := fun i ↦ if i.val = 0 then 0 else δ • coord0CLM3
    let bi : Fin n → Vec 3 := fun i ↦ if i.val = 0 then 0 else (δ * R) • stdBasis0 3
    let f : Fin n → SaddleSpace (Vec 3) (Vec 3) → ℝ := fun i ↦ bilinearObj (Mi i) (bi i)
    have hadj : ∀ i (x y : Vec 3), inner ℝ x (Mi i y) = inner ℝ (Mi i x) y := fun i x y ↦ by
      dsimp only [Mi]; split_ifs
      · simp
      · simp only [smul_apply, inner_smul_right, inner_smul_left, conj_trivial, inner_coord0CLM3]
    have hnorm_op : ∀ i (v : Vec 3), ‖Mi i v‖ ≤ δ * ‖v‖ := fun i v ↦ by
      dsimp only [Mi]; split_ifs
      · simp only [zero_apply, norm_zero]; positivity
      · rw [smul_apply, norm_smul, Real.norm_of_nonneg hδ.le]
        exact mul_le_mul_of_nonneg_left (norm_coord0CLM3_le v) hδ.le
    have hn_pos : (0 : ℝ) < n := by positivity
    set c : ℝ := ((n - 1 : ℕ) : ℝ) / (n : ℝ) * δ
    have hc_pos : 0 < c := mul_pos (div_pos (Nat.cast_pos.mpr (by omega)) hn_pos) hδ
    have hc_le : c ≤ δ :=
      mul_le_of_le_one_left hδ.le ((div_le_one hn_pos).mpr (by exact_mod_cast Nat.sub_le n 1))
    have havg_eq : avgObjective f = bilinearObj (c • coord0CLM3) ((c * R) • stdBasis0 3) := by
      ext z
      have hsum_ind : ∑ i : Fin n, (if i.val = 0 then (0 : ℝ) else (1 : ℝ)) =
          ((n - 1 : ℕ) : ℝ) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
        simp only [↓reduceIte, zero_add]
        rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (Fin.ext h) (Finset.mem_erase.mp hi).1,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hterm : ∀ i : Fin n, f i z = (if i.val = 0 then (0 : ℝ) else (1 : ℝ)) *
          (δ * inner ℝ z.fst (coord0CLM3 z.snd) - (δ * R) * inner ℝ (stdBasis0 3) z.fst) :=
        fun i ↦ by
          dsimp only [f, Mi, bi]
          split_ifs
          · simp [bilinearObj_def]
          · simp only [bilinearObj_def, smul_apply, inner_smul_right, inner_smul_left, conj_trivial]
            ring
      rw [avgObjective_def, bilinearObj_def]
      simp_rw [hterm, ← Finset.sum_mul, hsum_ind, smul_apply, inner_smul_right, inner_smul_left,
        conj_trivial]
      dsimp only [c]; ring
    have hadj_avg : ∀ x y : Vec 3,
        inner ℝ x ((c • coord0CLM3) y) = inner ℝ ((c • coord0CLM3) x) y := fun x y ↦ by
      simp only [smul_apply, inner_smul_right, inner_smul_left, conj_trivial, inner_coord0CLM3]
    refine ⟨3, f, Metric.closedBall 0 R, Metric.closedBall 0 R, le_rfl,
      Metric.nonempty_closedBall.mpr hR.le, Metric.isClosed_closedBall, convex_closedBall 0 R,
      Metric.nonempty_closedBall.mpr hR.le, Metric.isClosed_closedBall, convex_closedBall 0 R,
      closedBall_prod_hasDiameterBound hD,
      fun i ↦ isSmoothOp_bilinearObj (Mi i) (Mi i) (bi i) (hadj i) (by linarith)
        (fun y ↦ le_trans (hnorm_op i y) (mul_le_mul_of_nonneg_right hδL (norm_nonneg y)))
        (fun x ↦ le_trans (hnorm_op i x) (mul_le_mul_of_nonneg_right hδL (norm_nonneg x))),
      fun i ↦ isConvexConcave_bilinearObj (Mi i) (Mi i) (bi i) (hadj i),
      ⟨fun i ↦ differentiable_bilinearObj _ _ _ (hadj i),
       fun i ↦ differentiable_gradient_bilinearObj _ _ _ (hadj i), fun i z ↦ ?_⟩,
      fun {Mem rounds comm grads} htr hrounds {x y} hx hy hxM hyM ↦ ?_⟩
    · dsimp only [f]
      rw [hessianOp_bilinearObj _ _ _ (hadj i), havg_eq, hessianOp_bilinearObj _ _ _ hadj_avg]
      have hdiff_op : ∀ v : Vec 3, ‖(Mi i - c • coord0CLM3) v‖ ≤ δ * ‖v‖ := fun v ↦ by
        dsimp only [Mi]; split_ifs
        · rw [sub_apply, zero_apply, zero_sub, norm_neg, smul_apply, norm_smul,
            Real.norm_of_nonneg hc_pos.le]
          exact le_trans (mul_le_mul_of_nonneg_left (norm_coord0CLM3_le v) hc_pos.le)
            (mul_le_mul_of_nonneg_right hc_le (norm_nonneg v))
        · have heq : (δ • coord0CLM3 - c • coord0CLM3) v = (δ - c) • coord0CLM3 v := by
            simp only [sub_apply, smul_apply]; rw [sub_smul]
          rw [heq, norm_smul, Real.norm_of_nonneg (by linarith)]
          exact le_trans (mul_le_mul_of_nonneg_right (by linarith : δ - c ≤ δ)
            (norm_nonneg (coord0CLM3 v))) (mul_le_mul_of_nonneg_left (norm_coord0CLM3_le v) hδ.le)
      rw [show bilinearHessianCLM (Mi i) (Mi i) -
          bilinearHessianCLM (c • coord0CLM3) (c • coord0CLM3) =
          bilinearHessianCLM (Mi i - c • coord0CLM3) (Mi i - c • coord0CLM3) from by
        ext w; simp only [sub_apply, bilinearHessianCLM_apply, mkZ_sub]]
      exact norm_bilinearHessianCLM_le _ _ hδ.le hdiff_op hdiff_op
    · rcases Nat.eq_zero_or_pos rounds with hr0 | hr_pos
      · have h0_grad : (gradient (f ⟨0, by omega⟩) (mkZ 0 0)).fst = 0 ∧
            (gradient (f ⟨0, by omega⟩) (mkZ 0 0)).snd = 0 := by
          dsimp only [f]; rw [gradient_bilinearObj _ _ _ (hadj ⟨0, by omega⟩)]
          dsimp only [Mi, bi]; simp
        obtain ⟨hbotX, hbotY⟩ := dfoTrace_rounds_zero_mem_bot (by omega : 0 < n) h0_grad htr hr0
        rw [hbotX, Submodule.mem_bot] at hxM; rw [hbotY, Submodule.mem_bot] at hyM
        subst hxM; subst hyM
        have hgap0 := coord0_dualityGap_zero_ge hc_pos hR
        rw [← havg_eq] at hgap0
        have hmn : (2 / 3 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
          have h3 : 2 * (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * 3 := by
            exact_mod_cast (show 2 * n ≤ (n - 1) * 3 by omega)
          rw [div_le_div_iff₀ (by norm_num) hn_pos]; exact h3
        have hcR2 : δ * D ^ 2 / 12 ≤ c * R ^ 2 := by
          rw [show R ^ 2 = D ^ 2 / 8 by rw [sq, halfSqrtTwo_sq D]]; dsimp only [c]
          linarith [mul_le_mul_of_nonneg_right hmn (by positivity : 0 ≤ δ * (D ^ 2 / 8))]
        have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
        have hε_12 : ε ≤ δ * D ^ 2 / 12 :=
          le_trans hε_le (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
        linarith
      · exfalso
        have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have h1 : δ * D ^ 2 / (240 * Real.sqrt 2 * ε) < 2 / 3 := by
          rw [div_lt_iff₀ (by positivity)]
          linarith [(div_lt_iff₀ (by positivity : 0 < 160 * Real.sqrt 2)).mp hε_small]
        have h2 : (1 : ℝ) ≤ (rounds : ℝ) := by exact_mod_cast hr_pos
        linarith

end Theorem3Rounds

/-! ### Part 2: Lemma 3 (Smoothness-Dependent Gradient Lower Bound, Appendix E.3) -/

section Lemma3Identical

/-- Identical local objectives $f_i(x, y) = \frac{L}{2} \langle x, B y \rangle -
\frac{L R_y}{2\sqrt{d}} \langle e_0, x \rangle$ for Lemma 3 (`\label{def:fcc3}`, transposed). -/
noncomputable def ccIdenticalLocalObj (n d : ℕ) (L Ry : ℝ) (_i : Fin n) :
    SaddleSpace (Vec d) (Vec d) → ℝ :=
  bilinearObj ((L / 2) • lowerBidiagCLM d) ((L * Ry / (2 * Real.sqrt d)) • stdBasis0 d)
/-- Definitional unfolding of `ccIdenticalLocalObj`. -/
theorem ccIdenticalLocalObj_def (n d : ℕ) (L Ry : ℝ) (i : Fin n) :
    ccIdenticalLocalObj n d L Ry i =
      bilinearObj ((L / 2) • lowerBidiagCLM d) ((L * Ry / (2 * Real.sqrt d)) • stdBasis0 d) := rfl
/-- Local $x$-gradient oracle for `ccIdenticalLocalObj`. -/
noncomputable def ccIdenticalGradX (n d : ℕ) (L Ry : ℝ) (_i : Fin n) (_x y : Vec d) : Vec d :=
  (L / 2) • lowerBidiagMul y - (L * Ry / (2 * Real.sqrt d)) • stdBasis0 d
/-- Local $y$-gradient oracle for `ccIdenticalLocalObj`. -/
noncomputable def ccIdenticalGradY (n d : ℕ) (L : ℝ) (_i : Fin n) (x _y : Vec d) : Vec d :=
  (L / 2) • upperBidiagMul x
/-- Adjoint identity for `(L / 2) • lowerBidiagCLM d`. -/
theorem inner_ccIdenticalOp (d : ℕ) (L : ℝ) (x y : Vec d) :
    inner ℝ x (((L / 2) • lowerBidiagCLM d) y) =
      inner ℝ (((L / 2) • upperBidiagCLM d) x) y := by
  simp only [smul_apply, lowerBidiagCLM_apply, upperBidiagCLM_apply,
    inner_smul_right, inner_smul_left, conj_trivial, inner_lowerBidiagMul]

/-- Average objective of `ccIdenticalLocalObj` equals the common objective. -/
theorem avgObjective_ccIdenticalLocalObj {n d : ℕ} (hn : 0 < n) (L Ry : ℝ)
    (z : SaddleSpace (Vec d) (Vec d)) :
    avgObjective (ccIdenticalLocalObj n d L Ry) z =
      (L / 2) * inner ℝ z.fst (lowerBidiagMul z.snd) -
      ((L / 2) * Ry / Real.sqrt d) * inner ℝ (stdBasis0 d) z.fst := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [avgObjective_def]
  simp only [ccIdenticalLocalObj_def, bilinearObj_def, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, smul_apply, lowerBidiagCLM_apply, inner_smul_right,
    inner_smul_left, conj_trivial]
  field_simp [hnR.ne']

/-- **Lemma**: for `ccIdenticalLocalObj`, $(x, y) \in \mathcal{F}_k^2$
implies $\nabla f_i(x, y) \in \mathcal{F}_{k+1}^2$. -/
theorem lem_zero_chain2 {n d k : ℕ} (L Ry : ℝ) (i : Fin n) {x y : Vec d}
    (hx : inZeroChain k x) (hy : inZeroChain k y) :
    inZeroChain (k + 1) (ccIdenticalGradX n d L Ry i x y) ∧
    inZeroChain (k + 1) (ccIdenticalGradY n d L i x y) :=
  ⟨inZeroChain_sub
      (inZeroChain_smul _ fun j hj ↦ by
        simp only [lowerBidiagMul_apply]; split_ifs
        · omega
        · rw [hy j (by omega), hy ⟨j.val - 1, by omega⟩ (by dsimp; omega)]; ring)
      (inZeroChain_smul _ fun j hj ↦ by simp only [stdBasis0_apply, show j.val ≠
        0 by omega, ↓reduceIte]),
    inZeroChain_smul _ fun j hj ↦ by
      simp only [upperBidiagMul_apply]; split_ifs with hlt
      · rw [hx j (by omega), hx ⟨j.val + 1, hlt⟩ (by dsimp; omega)]; ring
      · exact hx j (by omega)⟩

/-- **Proposition 4**: `ccIdenticalLocalObj` is $L$-smooth,
convex-concave, and $\delta$-second-order similar for every $\delta \ge 0$, with duality gap at
least $\frac{L R_x R_y}{2\sqrt{d(k+1)}}$ on $\mathcal{F}_k$. -/
theorem prop_lowerccrounds3 {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {L δ Rx Ry : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) (hRx : 0 < Rx) (hRy : 0 < Ry) :
    let f := ccIdenticalLocalObj n d L Ry
    let F := fun i ↦ canonicalSaddleOp (f i)
    let Xset := Metric.closedBall (0 : Vec d) Rx
    let Yset := Metric.closedBall (0 : Vec d) Ry
    (∀ i, IsSmoothOp (F i) L) ∧
    (∀ i, IsConvexConcave (f i) (F i)) ∧
    IsSecondOrderSimilar f δ ∧
    (∀ {k : ℕ}, k < d → ∀ {x y : Vec d}, x ∈ Xset → y ∈ Yset → inZeroChain k y →
      L * Rx * Ry / (2 * Real.sqrt ((d : ℝ) * ((k : ℝ) + 1))) ≤
        dualityGap Xset Yset (avgObjective f) (mkZ x y)) := by
  intro f F Xset Yset
  refine ⟨fun _ ↦ isSmoothOp_bilinearObj _ _ _ (inner_ccIdenticalOp d L) hL.le
      (fun y ↦ by rw [smul_apply, norm_smul, Real.norm_of_nonneg (by positivity),
        lowerBidiagCLM_apply]
                  nlinarith [norm_lowerBidiagMul_le y, norm_nonneg y])
      (fun x ↦ by rw [smul_apply, norm_smul, Real.norm_of_nonneg (by positivity),
        upperBidiagCLM_apply]
                  nlinarith [norm_upperBidiagMul_le x, norm_nonneg x]),
    fun _ ↦ isConvexConcave_bilinearObj _ _ _ (inner_ccIdenticalOp d L),
    ⟨fun _ ↦ differentiable_bilinearObj _ _ _ (inner_ccIdenticalOp d L),
     fun _ ↦ differentiable_gradient_bilinearObj _ _ _ (inner_ccIdenticalOp d L), fun i z ↦ by
      have havg : avgObjective f = f i := by
        ext w; dsimp only [f]
        rw [avgObjective_ccIdenticalLocalObj hn L Ry w, ccIdenticalLocalObj_def, bilinearObj_def,
          smul_apply, lowerBidiagCLM_apply, inner_smul_right, inner_smul_left, conj_trivial]; ring
      rw [havg, sub_self, norm_zero]; exact hδ⟩,
    fun {k} hk {x y} hx hy hy_chain ↦ by
      have hgap := lowerBidiag_closedBall_dualityGap_ge hd hk (by positivity : 0 < L / 2) hRx hRy
        (fun z ↦ avgObjective_ccIdenticalLocalObj hn L Ry z) hx hy hy_chain
      linarith [show (L / 2) * Rx * Ry / Real.sqrt ((d : ℝ) * ((k : ℝ) + 1)) =
        L * Rx * Ry / (2 * Real.sqrt ((d : ℝ) * ((k : ℝ) + 1))) by ring]⟩

/-- **Lemma (`\label{lem:coordinatebound2}`, repaired $L$ for $\delta$ typo)**: explicit dimension
$d \ge 3$ and threshold $M \ge L D^2 / (48\sqrt{2}\varepsilon_0)$ forcing
$\mathrm{Gap}(x, y) \ge \varepsilon_0$ on $\mathcal{F}_M$. -/
theorem lem_coordinatebound2 {n : ℕ} (hn : 0 < n) {L D ε₀ : ℝ}
    (hL : 0 < L) (hD : 0 < D) (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ L * D ^ 2 / (32 * Real.sqrt 2)) :
    let d : ℕ := Nat.floor (L * D ^ 2 / (8 * Real.sqrt 2 * ε₀)) - 1
    let M : ℕ := (d - 1) / 2
    let R : ℝ := D / (2 * Real.sqrt 2)
    3 ≤ d ∧ 1 ≤ M ∧ M < d ∧
      L * D ^ 2 / (48 * Real.sqrt 2 * ε₀) ≤ (M : ℝ) ∧
      ∀ {k : ℕ}, k ≤ M → ∀ {x y : Vec d},
        x ∈ Metric.closedBall (0 : Vec d) R → y ∈ Metric.closedBall (0 : Vec d) R →
        inZeroChain k y →
        ε₀ ≤ dualityGap (Metric.closedBall 0 R) (Metric.closedBall 0 R)
          (avgObjective (ccIdenticalLocalObj n d L R)) (mkZ x y) := by
  set α : ℝ := L * D ^ 2 / 16
  have hα_s2 : α * Real.sqrt 2 = L * D ^ 2 / (8 * Real.sqrt 2) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    dsimp only [α]; rw [div_mul_eq_mul_div, div_eq_div_iff (by norm_num) (by positivity)]
    linear_combination L * D ^ 2 * 8 * h2
  have hratio_eq : α * Real.sqrt 2 / ε₀ = L * D ^ 2 / (8 * Real.sqrt 2 * ε₀) := by rw [hα_s2]; ring
  have hbound : ε₀ ≤ α * Real.sqrt 2 / 4 := by
    rw [hα_s2]
    linarith [show L * D ^ 2 / (8 * Real.sqrt 2) / 4 = L * D ^ 2 / (32 * Real.sqrt 2) by ring]
  obtain ⟨hd3, hM1, hMd, hM_ge, hgap_k⟩ := coord_scaling_of_alpha (by positivity : 0 < α) hε₀ hbound
  rw [hratio_eq] at hd3 hM1 hMd hM_ge hgap_k
  refine ⟨hd3, hM1, hMd, by linarith [show α * Real.sqrt 2 / (6 * ε₀) =
      L * D ^ 2 / (48 * Real.sqrt 2 * ε₀) by rw [hα_s2]; ring],
    fun {k} hk {x y} hx hy hy_chain ↦ ?_⟩
  set d : ℕ := Nat.floor (L * D ^ 2 / (8 * Real.sqrt 2 * ε₀)) - 1
  set R : ℝ := D / (2 * Real.sqrt 2)
  have h1 := (prop_lowerccrounds3 hn (by omega : 0 < d) hL le_rfl (by positivity : 0 < R)
    (by positivity : 0 < R)).2.2.2 (lt_of_le_of_lt hk hMd) hx hy hy_chain
  have heq : L * R * R / (2 * Real.sqrt ((d : ℝ) * ((k : ℝ) + 1))) =
      α / Real.sqrt ((d : ℝ) * ((k : ℝ) + 1)) := by
    rw [mul_assoc L R R, halfSqrtTwo_sq D]; dsimp only [α]; ring
  linarith [hgap_k k hk]

/-- Any `DFOTrace` for `ccIdenticalLocalObj` with `grads` local calls keeps all memories inside
$\mathcal{F}_{\mathrm{grads}} \times \mathcal{F}_{\mathrm{grads}}$. -/
theorem dfoTrace_ccIdentical_mem {n d : ℕ} (hn : 0 < n) (L Ry : ℝ)
    {M : DFOMemory n d} {rounds comm grads : ℕ}
    (htr : DFOTrace hn (ccIdenticalGradX n d L Ry) (ccIdenticalGradY n d L)
      M rounds comm grads) :
    ∀ i : Fin n, M.memX i ≤ zeroChainSubspace d grads ∧ M.memY i ≤ zeroChainSubspace d grads := by
  induction htr with
  | init => exact fun _ ↦ ⟨bot_le, bot_le⟩
  | @clientToServer M _ _ g S _ ih =>
    intro i; simp only [DFOMemory.commClientToServer_memX,
      DFOMemory.commClientToServer_memY]; split_ifs
    · exact ⟨sup_le (ih _).1 (Finset.sup_le fun j _ ↦ (ih j).1),
        sup_le (ih _).2 (Finset.sup_le fun j _ ↦ (ih j).2)⟩
    · exact ih i
  | @serverToClient M _ _ g S _ ih =>
    intro i; simp only [DFOMemory.commServerToClient_memX,
      DFOMemory.commServerToClient_memY]; split_ifs
    · exact ⟨sup_le (ih i).1 (ih _).1, sup_le (ih i).2 (ih _).2⟩
    · exact ih i
  | @localCall M _ _ g i x' y' hx' hy' _ ih =>
    intro j
    have hm : zeroChainSubspace d g ≤ zeroChainSubspace d (g + 1) :=
      fun _ hv ↦ inZeroChain_mono (Nat.le_succ g) hv
    simp only [DFOMemory.localGradCall_memX, DFOMemory.localGradCall_memY]; split_ifs with hji
    · subst hji
      have hzc := lem_zero_chain2 (k := g) L Ry j ((ih j).1 hx') ((ih j).2 hy')
      exact ⟨sup_le (le_trans (ih j).1 hm) (span_singleton_le hzc.1),
        sup_le (le_trans (ih j).2 hm) (span_singleton_le hzc.2)⟩
    · exact ⟨le_trans (ih j).1 hm, le_trans (ih j).2 hm⟩

/-- Coordinate basis vector $e_i \in \mathbb{R}^d$ for `i : Fin n` ($n \le d$). -/
noncomputable def coordLinBasis {n : ℕ} (d : ℕ) (hd : n ≤ d) (i : Fin n) : Vec d :=
  EuclideanSpace.single (⟨i.val, by omega⟩ : Fin d) (1 : ℝ)
@[simp] theorem coordLinBasis_apply {n : ℕ} (d : ℕ) (hd : n ≤ d) (i : Fin n) (j : Fin d) :
    (coordLinBasis d hd i).ofLp j = if j.val = i.val then (1 : ℝ) else 0 := by
  simp [coordLinBasis, EuclideanSpace.single, PiLp.single_apply, Fin.ext_iff]
@[simp] theorem inner_coordLinBasis {n : ℕ} (d : ℕ) (hd : n ≤ d) (i : Fin n) (v : Vec d) :
    inner ℝ (coordLinBasis d hd i) v = v.ofLp ⟨i.val, by omega⟩ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, coordLinBasis_apply]
  rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
  · simp
  · intro j _ hj; simp [show j.val ≠ i.val from fun h ↦ hj (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h
/-- Linear coordinate objective $f_i(x, y) = M x_i$ for the $\Omega(n)$ gradient lower bound. -/
noncomputable def coordLinObj {n : ℕ} (d : ℕ) (hd : n ≤ d) (M : ℝ) (i : Fin n) :
    SaddleSpace (Vec d) (Vec d) → ℝ :=
  bilinearObj (0 : Vec d →L[ℝ] Vec d) ((-M) • coordLinBasis d hd i)
@[simp] theorem coordLinObj_apply {n : ℕ} (d : ℕ) (hd : n ≤ d) (M : ℝ) (i : Fin n)
    (z : SaddleSpace (Vec d) (Vec d)) :
    coordLinObj d hd M i z = M * inner ℝ (coordLinBasis d hd i) z.fst := by
  simp only [coordLinObj, bilinearObj_def, zero_apply, inner_zero_right, zero_sub,
    inner_smul_left, conj_trivial]; ring
theorem gradient_coordLinObj {n : ℕ} (d : ℕ) (hd : n ≤ d) (M : ℝ) (i : Fin n)
    (z : SaddleSpace (Vec d) (Vec d)) :
    gradient (coordLinObj d hd M i) z = mkZ (M • coordLinBasis d hd i) 0 := by
  rw [coordLinObj, gradient_bilinearObj 0 0 _ (fun _ _ ↦ by simp)]; simp
theorem avgObjective_coordLinObj {n : ℕ} (d : ℕ) (hd : n ≤ d) (M : ℝ) :
    avgObjective (coordLinObj d hd M) =
      bilinearObj (0 : Vec d →L[ℝ] Vec d) ((-M / (n : ℝ)) • ∑ i : Fin n, coordLinBasis d hd i) := by
  ext z; rw [avgObjective_def, bilinearObj_def]
  simp only [coordLinObj_apply, zero_apply, inner_zero_right, zero_sub, inner_smul_left,
    conj_trivial]
  rw [← Finset.mul_sum, ← sum_inner]; ring
/-- Smoothness, convexity-concavity, and $\delta$-second-order similarity of `coordLinObj`. -/
theorem coordLinObj_assumptions {n : ℕ} (d : ℕ) (hd : n ≤ d)
    {M L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) :
    (∀ i, IsSmoothOp (canonicalSaddleOp (coordLinObj d hd M i)) L) ∧
    (∀ i, IsConvexConcave (coordLinObj d hd M i) (canonicalSaddleOp (coordLinObj d hd M i))) ∧
    IsSecondOrderSimilar (coordLinObj d hd M) δ := by
  have hadj0 : ∀ x y : Vec d, inner ℝ x ((0 : Vec d →L[ℝ] Vec d) y) =
      inner ℝ ((0 : Vec d →L[ℝ] Vec d) x) y := fun _ _ ↦ by simp
  have hdiff : ∀ i, Differentiable ℝ (coordLinObj d hd M i) :=
    fun i ↦ differentiable_bilinearObj 0 0 _ hadj0
  have hdiff_grad : ∀ i, Differentiable ℝ (gradient (coordLinObj d hd M i)) :=
    fun i ↦ differentiable_gradient_bilinearObj 0 0 _ hadj0
  refine ⟨fun i ↦ isSmoothOp_bilinearObj 0 0 _ hadj0 hL
      (fun y ↦ by simp only [zero_apply, norm_zero]; positivity)
      (fun x ↦ by simp only [zero_apply, norm_zero]; positivity),
    fun i ↦ isConvexConcave_bilinearObj 0 0 _ hadj0, hdiff, hdiff_grad, fun i z ↦ ?_⟩
  have h0clm : bilinearHessianCLM (0 : Vec d →L[ℝ] Vec d) 0 = 0 := by
    ext w; simp only [bilinearHessianCLM_apply, zero_apply, mkZ_zero]
  rw [coordLinObj, hessianOp_bilinearObj 0 0 _ hadj0, h0clm,
    hessianOp_avgObjective hdiff hdiff_grad]
  simp [coordLinObj, hessianOp_bilinearObj 0 0 _ hadj0, h0clm, hδ]
/-- Nonnegativity of the duality gap of `avgObjective (coordLinObj d hd M)` on closed balls. -/
theorem coordLin_dualityGap_nonneg {n : ℕ} (d : ℕ) (hd : n ≤ d) (M R : ℝ)
    {z : SaddleSpace (Vec d) (Vec d)}
    (hz : z ∈ prodConstraint (Metric.closedBall (0 : Vec d) R)
      (Metric.closedBall (0 : Vec d) R)) :
    0 ≤ dualityGap (Metric.closedBall 0 R) (Metric.closedBall 0 R)
      (avgObjective (coordLinObj d hd M)) z := by
  rw [avgObjective_coordLinObj]; exact dualityGap_bilinearObj_nonneg 0 _ hz

private lemma dfoTrace_coordLin_mem {n : ℕ} (hn : 0 < n) (d : ℕ) (hd : n ≤ d) (M : ℝ)
    {Mem : DFOMemory n d} {rounds comm grads : ℕ}
    (htr : DFOTrace hn
      (fun i x y ↦ (gradient (coordLinObj d hd M i) (mkZ x y)).fst)
      (fun i x y ↦ (gradient (coordLinObj d hd M i) (mkZ x y)).snd)
      Mem rounds comm grads) :
    ∃ S : Finset (Fin n), S.card ≤ grads ∧
      ∀ j : Fin n, Mem.memX j ≤ Submodule.span ℝ (S.image (coordLinBasis d hd)) := by
  induction htr with
  | init => exact ⟨∅, by simp, fun _ ↦ bot_le⟩
  | clientToServer Sc _ ih =>
    obtain ⟨S, hcard, hmem⟩ := ih; refine ⟨S, hcard, fun j ↦ ?_⟩
    simp only [DFOMemory.commClientToServer_memX]; split_ifs
    · exact sup_le (hmem _) (Finset.sup_le fun l _ ↦ hmem l)
    · exact hmem j
  | serverToClient Sc _ ih =>
    obtain ⟨S, hcard, hmem⟩ := ih; refine ⟨S, hcard, fun j ↦ ?_⟩
    simp only [DFOMemory.commServerToClient_memX]; split_ifs
    · exact sup_le (hmem j) (hmem _)
    · exact hmem j
  | @localCall M' r' c' g' i x' y' _ _ _ ih =>
    obtain ⟨S, hcard, hmem⟩ := ih
    refine ⟨insert i S, le_trans (Finset.card_insert_le i S) (by omega), fun j ↦ ?_⟩
    have hmono : Submodule.span ℝ (S.image (coordLinBasis d hd) : Set (Vec d)) ≤
        Submodule.span ℝ ((insert i S).image (coordLinBasis d hd) : Set (Vec d)) := by
      refine Submodule.span_le.mpr fun v hv ↦ Submodule.subset_span ?_
      rw [Finset.mem_coe] at hv ⊢
      exact Finset.image_subset_image (Finset.subset_insert i S) hv
    simp only [DFOMemory.localGradCall_memX]; split_ifs with hji
    · subst hji; refine sup_le (le_trans (hmem j) hmono) (span_singleton_le ?_)
      rw [gradient_coordLinObj, mkZ_fst]
      exact Submodule.smul_mem _ M
        (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_insert_self j S)))
    · exact le_trans (hmem j) hmono

theorem coordSpan_zero_of_notMem {n : ℕ} (d : ℕ) (hd : n ≤ d) {S : Finset (Fin n)}
    {i₀ : Fin n} (hi₀ : i₀ ∉ S) {v : Vec d}
    (hv : v ∈ Submodule.span ℝ (S.image (coordLinBasis d hd))) :
    v.ofLp ⟨i₀.val, by omega⟩ = 0 := by
  induction hv using Submodule.span_induction with
  | mem y hy =>
    rcases Finset.mem_image.mp hy with ⟨i, hiS, rfl⟩
    rw [coordLinBasis_apply]; simp [show i₀.val ≠ i.val from fun h ↦ hi₀ (Fin.ext h ▸ hiS)]
  | zero => rfl
  | add u w _ _ ihu ihw =>
    change u.ofLp ⟨i₀.val, by omega⟩ + w.ofLp ⟨i₀.val, by omega⟩ = 0; rw [ihu, ihw, add_zero]
  | smul a u _ ihu =>
    change a * u.ofLp ⟨i₀.val, by omega⟩ = 0; rw [ihu, mul_zero]

/-- If $x$ lies in the span of fewer than $n$ coordinate basis vectors, then `coordLinObj` has
duality gap at least $\frac{M R}{2 n \sqrt{n}}$. -/
theorem coordLin_dualityGap_ge {n : ℕ} (hn : 0 < n) (d : ℕ) (hd : n ≤ d)
    {M R : ℝ} (hM : 0 < M) (hR : 0 < R) {x y : Vec d}
    (hx : x ∈ Metric.closedBall (0 : Vec d) R) (hy : y ∈ Metric.closedBall (0 : Vec d) R)
    {S : Finset (Fin n)} (hcard : S.card < n)
    (hxS : x ∈ Submodule.span ℝ (S.image (coordLinBasis d hd))) :
    M * R / (2 * (n : ℝ) * Real.sqrt n) ≤
      dualityGap (Metric.closedBall 0 R) (Metric.closedBall 0 R)
        (avgObjective (coordLinObj d hd M)) (mkZ x y) := by
  have hex : ∃ i₀ : Fin n, i₀ ∉ S := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ S := fun i _ ↦ hall i
    have hle := Finset.card_le_card hsub; simp at hle; omega
  obtain ⟨i₀, hi₀⟩ := hex
  have hx_zero : x.ofLp ⟨i₀.val, by omega⟩ = 0 := coordSpan_zero_of_notMem d hd hi₀ hxS
  let gVec : Vec d := (M / (n : ℝ)) • ∑ i : Fin n, coordLinBasis d hd i
  have havg_eq : ∀ x' y' : Vec d,
      avgObjective (coordLinObj d hd M) (mkZ x' y') = inner ℝ x' gVec := fun x' y' ↦ by
    rw [avgObjective_coordLinObj, bilinearObj_def, mkZ_fst, zero_apply, inner_zero_right,
      zero_sub, inner_smul_left, conj_trivial, real_inner_comm x']
    simp only [gVec, inner_smul_right]; ring
  set Xset : Set (Vec d) := Metric.closedBall 0 R
  have hYbdd : BddAbove ((fun y' ↦ avgObjective (coordLinObj d hd M) (mkZ x y')) '' Xset) :=
    ⟨inner ℝ x gVec, by rintro _ ⟨y', _, rfl⟩; dsimp only; rw [havg_eq]⟩
  have hsup : inner ℝ x gVec ≤
      sSup ((fun y' ↦ avgObjective (coordLinObj d hd M) (mkZ x y')) '' Xset) :=
    (havg_eq x y) ▸ le_csSup hYbdd ⟨y, hy, rfl⟩
  have hXbdd : BddBelow ((fun x' ↦ avgObjective (coordLinObj d hd M) (mkZ x' y)) '' Xset) := by
    refine ⟨-(R * ‖gVec‖), ?_⟩; rintro _ ⟨x', hx', rfl⟩
    have hx'R : ‖x'‖ ≤ R := by simpa [Xset, Metric.mem_closedBall, dist_zero_right] using hx'
    dsimp only; rw [havg_eq]
    linarith [le_trans (neg_le_abs _) (abs_real_inner_le_norm x' gVec),
      mul_le_mul_of_nonneg_right hx'R (norm_nonneg gVec)]
  let xStar : Vec d := WithLp.toLp 2 fun j : Fin d ↦ if j.val < n then -(R / Real.sqrt n) else 0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hxStar_mem : xStar ∈ Xset := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖xStar‖ ^ 2 = R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ j : Fin d, ‖xStar.ofLp j‖ ^ 2 =
          if j.val < n then R ^ 2 / (n : ℝ) else 0 := fun j ↦ by
        have hj : xStar.ofLp j = if j.val < n then -(R / Real.sqrt n) else 0 := rfl
        rw [hj, Real.norm_eq_abs, sq_abs]
        split_ifs <;> [rw [neg_sq, div_pow, Real.sq_sqrt hn_pos.le]; norm_num]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have himg : Finset.univ.filter (fun j : Fin d ↦ j.val < n) =
          Finset.univ.image (fun i : Fin n ↦ (⟨i.val, by omega⟩ : Fin d)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
      rw [himg, Finset.card_image_of_injective _ fun a b h ↦ Fin.ext (Fin.mk.inj h),
        Finset.card_univ, Fintype.card_fin]; field_simp [hn_pos.ne']
    nlinarith [norm_nonneg xStar]
  have hxStar_val : avgObjective (coordLinObj d hd M) (mkZ xStar y) =
      -(M * R * Real.sqrt n / (n : ℝ)) := by
    rw [avgObjective_def]
    simp_rw [fun i : Fin n ↦ show coordLinObj d hd M i (mkZ xStar y) = -(M * R / Real.sqrt n)
      from by
        simp only [coordLinObj_apply, mkZ_fst, inner_coordLinBasis]
        change M * (if (⟨i.val, by omega⟩ : Fin d).val < n then -(R / Real.sqrt n) else 0) = _
        simp [i.isLt]; ring,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']; nlinarith
  have hinf : sInf ((fun x' ↦ avgObjective (coordLinObj d hd M) (mkZ x' y)) '' Xset) ≤
      -(M * R * Real.sqrt n / (n : ℝ)) :=
    hxStar_val ▸ csInf_le hXbdd ⟨xStar, hxStar_mem, rfl⟩
  have hsum_x : (∑ i : Fin n, x.ofLp ⟨i.val, by omega⟩) ^ 2 ≤ ((n - 1 : ℕ) : ℝ) * R ^ 2 := by
    rw [show ∑ i : Fin n, x.ofLp ⟨i.val, by omega⟩ =
        ∑ i ∈ Finset.univ.erase i₀, x.ofLp ⟨i.val, by omega⟩ from by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hx_zero, zero_add]]
    have hcs := sq_sum_le_card_mul_sum_sq
      (s := Finset.univ.erase i₀) (f := fun i : Fin n ↦ x.ofLp ⟨i.val, by omega⟩)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcs
    have himg_sum : ∑ j ∈ Finset.univ.image (fun i : Fin n ↦ (⟨i.val, by omega⟩ : Fin d)),
          (x.ofLp j) ^ 2 = ∑ i : Fin n, (x.ofLp ⟨i.val, by omega⟩) ^ 2 :=
      Finset.sum_image fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h)
    have hsub_sq : ∑ i ∈ Finset.univ.erase i₀, (x.ofLp ⟨i.val, by omega⟩) ^ 2 ≤ R ^ 2 :=
      calc ∑ i ∈ Finset.univ.erase i₀, (x.ofLp ⟨i.val, by omega⟩) ^ 2
          ≤ ∑ i : Fin n, (x.ofLp ⟨i.val, by omega⟩) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ sq_nonneg _
        _ = ∑ j ∈ Finset.univ.image (fun i : Fin n ↦ (⟨i.val, by omega⟩ : Fin d)),
              (x.ofLp j) ^ 2 := himg_sum.symm
        _ ≤ ∑ j : Fin d, (x.ofLp j) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ = ‖x‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        _ ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg x])
              (by simpa [Xset, Metric.mem_closedBall, dist_zero_right] using hx)
    exact le_trans hcs (mul_le_mul_of_nonneg_left hsub_sq (Nat.cast_nonneg _))
  have hsq_rad : (Real.sqrt ((n - 1 : ℕ) : ℝ) * R) ^ 2 = ((n - 1 : ℕ) : ℝ) * R ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hnn_rad : 0 ≤ Real.sqrt ((n - 1 : ℕ) : ℝ) * R := by positivity
  have hsum_lb : -(Real.sqrt ((n - 1 : ℕ) : ℝ) * R) ≤ ∑ i : Fin n, x.ofLp ⟨i.val, by omega⟩ := by
    nlinarith
  have hinner_eq : inner ℝ x gVec = (M / (n : ℝ)) * ∑ i : Fin n, x.ofLp ⟨i.val, by omega⟩ := by
    simp only [gVec, inner_smul_right]; rw [inner_sum]
    refine congrArg (M / (n : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [real_inner_comm, inner_coordLinBasis]
  have hinner_lb : -(M * R * Real.sqrt ((n - 1 : ℕ) : ℝ) / (n : ℝ)) ≤ inner ℝ x gVec := by
    have hmul := mul_le_mul_of_nonneg_left hsum_lb (show 0 ≤ M / (n : ℝ) by positivity)
    rw [hinner_eq]; linarith [show M / (n : ℝ) * -(Real.sqrt ((n - 1 : ℕ) : ℝ) * R) =
      -(M * R * Real.sqrt ((n - 1 : ℕ) : ℝ) / (n : ℝ)) by ring]
  have hgap_def : dualityGap Xset Xset (avgObjective (coordLinObj d hd M)) (mkZ x y) =
      sSup ((fun y' ↦ avgObjective (coordLinObj d hd M) (mkZ x y')) '' Xset) -
        sInf ((fun x' ↦ avgObjective (coordLinObj d hd M) (mkZ x' y)) '' Xset) := rfl
  have hgap_raw : M * R * (Real.sqrt n - Real.sqrt ((n - 1 : ℕ) : ℝ)) / (n : ℝ) ≤
      dualityGap Xset Xset (avgObjective (coordLinObj d hd M)) (mkZ x y) := by
    rw [hgap_def]; linarith [show inner ℝ x gVec - -(M * R * Real.sqrt n / (n : ℝ)) =
      (inner ℝ x gVec - -(M * R * Real.sqrt ((n - 1 : ℕ) : ℝ) / (n : ℝ))) +
      M * R * (Real.sqrt n - Real.sqrt ((n - 1 : ℕ) : ℝ)) / (n : ℝ) by ring]
  have hdiff_sqrt : 1 / (2 * Real.sqrt n) ≤ Real.sqrt n - Real.sqrt ((n - 1 : ℕ) : ℝ) := by
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hle : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt n :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)
    have hdiff_sq : Real.sqrt n ^ 2 - Real.sqrt ((n - 1 : ℕ) : ℝ) ^ 2 = 1 := by
      rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_sub hn]; ring
    exact (div_le_iff₀ (by positivity)).mpr
      ((by linarith : (Real.sqrt n - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
        (Real.sqrt n + Real.sqrt ((n - 1 : ℕ) : ℝ)) = 1) ▸
        mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hmul := mul_le_mul_of_nonneg_left hdiff_sqrt (show 0 ≤ M * R / (n : ℝ) by positivity)
  rw [show M * R / (n : ℝ) * (1 / (2 * Real.sqrt n)) = M * R / (2 * (n : ℝ) * Real.sqrt n) by ring,
    show M * R / (n : ℝ) * (Real.sqrt n - Real.sqrt ((n - 1 : ℕ) : ℝ)) =
      M * R * (Real.sqrt n - Real.sqrt ((n - 1 : ℕ) : ℝ)) / (n : ℝ) by ring] at hmul
  exact le_trans hmul hgap_raw

/-- **Lemma 3**: For $L > 0$, $\delta \ge 0$, $n \ge 1$, $D > 0$,
and $0 < \varepsilon \le L D^2 / (32\sqrt{2})$, any DFO trace making at most
$n / 2 + L D^2 / (96\sqrt{2}\varepsilon) = \Omega(n + L D^2 / \varepsilon)$ local gradient calls
yields duality gap at least $\varepsilon$. -/
theorem lem_lowerboundG2cc {n : ℕ} (hn : 0 < n) {L δ D ε : ℝ}
    (hL : 0 < L) (hδ : 0 ≤ δ) (hD : 0 < D) (hε : 0 < ε)
    (hε_le : ε ≤ L * D ^ 2 / (32 * Real.sqrt 2)) :
    ∃ (d : ℕ) (f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ)
      (Xset Yset : Set (Vec d)),
      3 ≤ d ∧
      Xset.Nonempty ∧ IsClosed Xset ∧ Convex ℝ Xset ∧
      Yset.Nonempty ∧ IsClosed Yset ∧ Convex ℝ Yset ∧
      HasDiameterBound (prodConstraint Xset Yset) D ∧
      (∀ i, IsSmoothOp (canonicalSaddleOp (f i)) L) ∧
      (∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i))) ∧
      IsSecondOrderSimilar f δ ∧
      (∀ {M : DFOMemory n d} {rounds comm grads : ℕ},
        DFOTrace hn
          (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
          (fun i x y ↦ (gradient (f i) (mkZ x y)).snd)
          M rounds comm grads →
        (grads : ℝ) ≤ (n : ℝ) / 2 + L * D ^ 2 / (96 * Real.sqrt 2 * ε) →
        ∀ {x y : Vec d}, x ∈ Xset → y ∈ Yset →
          x ∈ M.memX ⟨0, hn⟩ → y ∈ M.memY ⟨0, hn⟩ →
          ε ≤ dualityGap Xset Yset (avgObjective f) (mkZ x y)) := by
  by_cases hcase : (n : ℝ) / 2 ≤ L * D ^ 2 / (96 * Real.sqrt 2 * ε)
  · obtain ⟨hd3, _, _, hM_ge, hgap_M⟩ := lem_coordinatebound2 hn hL hD hε hε_le
    set d : ℕ := Nat.floor (L * D ^ 2 / (8 * Real.sqrt 2 * ε)) - 1
    set R : ℝ := D / (2 * Real.sqrt 2)
    have hR : 0 < R := by positivity
    obtain ⟨hsmooth, hcc, hss, _⟩ := prop_lowerccrounds3 hn (by omega : 0 < d) hL hδ hR hR
    refine ⟨d, ccIdenticalLocalObj n d L R, Metric.closedBall 0 R, Metric.closedBall 0 R,
      hd3, Metric.nonempty_closedBall.mpr hR.le, Metric.isClosed_closedBall,
      convex_closedBall 0 R, Metric.nonempty_closedBall.mpr hR.le, Metric.isClosed_closedBall,
      convex_closedBall 0 R, closedBall_prod_hasDiameterBound hD, hsmooth, hcc, hss,
      fun {Mem rounds comm grads} htr hgrads {x y} hx hy _ hyM ↦ ?_⟩
    have hgradX : (fun i x y ↦ (gradient (ccIdenticalLocalObj n d L R i) (mkZ x y)).fst) =
        ccIdenticalGradX n d L R := funext fun i ↦ funext fun x ↦ funext fun y ↦ by
      rw [ccIdenticalLocalObj_def, gradient_bilinearObj _ _ _ (inner_ccIdenticalOp d L)]; rfl
    have hgradY : (fun i x y ↦ (gradient (ccIdenticalLocalObj n d L R i) (mkZ x y)).snd) =
        ccIdenticalGradY n d L := funext fun i ↦ funext fun x ↦ funext fun y ↦ by
      rw [ccIdenticalLocalObj_def, gradient_bilinearObj _ _ _ (inner_ccIdenticalOp d L)]; rfl
    rw [hgradX, hgradY] at htr
    have hgrads_L : (grads : ℝ) ≤ L * D ^ 2 / (48 * Real.sqrt 2 * ε) := by
      linarith [show L * D ^ 2 / (96 * Real.sqrt 2 * ε) + L * D ^ 2 / (96 * Real.sqrt 2 * ε) =
        L * D ^ 2 / (48 * Real.sqrt 2 * ε) by ring]
    exact hgap_M (by exact_mod_cast le_trans hgrads_L hM_ge) hx hy
      ((dfoTrace_ccIdentical_mem hn L R htr ⟨0, hn⟩).2 hyM)
  · push Not at hcase
    set d : ℕ := max n 3
    have hd_n : n ≤ d := le_max_left n 3
    set R : ℝ := D / (2 * Real.sqrt 2)
    have hR : 0 < R := by positivity
    set M : ℝ := 4 * (n : ℝ) * Real.sqrt n * ε / R
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    obtain ⟨hsmooth, hcc, hss⟩ := coordLinObj_assumptions d hd_n (M := M) hL.le hδ
    refine ⟨d, coordLinObj d hd_n M, Metric.closedBall 0 R, Metric.closedBall 0 R,
      le_max_right n 3, Metric.nonempty_closedBall.mpr hR.le, Metric.isClosed_closedBall,
      convex_closedBall 0 R, Metric.nonempty_closedBall.mpr hR.le, Metric.isClosed_closedBall,
      convex_closedBall 0 R, closedBall_prod_hasDiameterBound hD, hsmooth, hcc, hss,
      fun {Mem rounds comm grads} htr hgrads {x y} hx hy hxM _ ↦ ?_⟩
    obtain ⟨S, hcard, hmem⟩ := dfoTrace_coordLin_mem hn d hd_n M htr
    have hgap := coordLin_dualityGap_ge hn d hd_n (by positivity : 0 < M) hR hx hy
      (lt_of_le_of_lt hcard (by exact_mod_cast (by linarith : (grads : ℝ) < (n : ℝ))))
      (hmem ⟨0, hn⟩ hxM)
    linarith [show M * R / (2 * (n : ℝ) * Real.sqrt n) = 2 * ε by
      dsimp only [M]; field_simp [hR.ne', hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']; ring]

end Lemma3Identical
end Papers.arxiv_2405_16126
