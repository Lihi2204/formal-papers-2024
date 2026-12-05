module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuming Chen, Vitali Vougalter, "Solvability
   of a class of systems of quadratic integral equations", arXiv:2403.07119,
   https://arxiv.org/abs/2403.07119v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_07119/README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2403_07119.Setup

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Existence and Uniqueness of the Perturbed Solution (Theorem 1.3)

This module formalizes Section 2 and Theorem 1.3 of Yuming Chen and Vitali Vougalter,
*"Solvability of a class of systems of quadratic integral equations"* (`arXiv:2403.07119v1`),
under standard Lean axioms:
1. Self-mapping estimates (\ref{auxub})–(\ref{urvf}) showing $\tau_g \colon B_\rho \to B_\rho$
   under $c_a M (\|u_0\|_{H^1(\mathbb{R}, \mathbb{R}^N)} + 1)^2 Q \le \rho / 2$.
2. Contraction estimates (\ref{u1mu2})–(\ref{sigm}) showing
   $\|\tau_g v_1 - \tau_g v_2\|_{H^1(\mathbb{R}, \mathbb{R}^N)} \le \sigma \|v_1 - v_2\|$
   with $\sigma := 2 c_a Q M (\|u_0\|_{H^1(\mathbb{R}, \mathbb{R}^N)} + 1) \in (0, 1)$.
3. Theorem 1.3 (`theorem_1_3`, and `theorem_1_3_sqrt_two` for the explicit algebra constant
   $c_a = \sqrt{2}$): existence and uniqueness of the fixed point $u_p \in B_\rho$ of $\tau_g$,
   uniqueness of $u_p$ as a solution of the perturbative system (\ref{pert}) in $B_\rho$,
   solvability of the original quadratic integral system (\ref{p}) by $u = u_0 + u_p$, and
   nontriviality $u \ne 0$ (`resultingSolution_ne_zero`).

## Main declarations

- `Papers.arxiv_2403_07119.IsH1AlgebraConst`,
  `Papers.arxiv_2403_07119.isH1AlgebraConst_sqrt_two`: admissibility of the $H^1(\mathbb{R})$
  Banach-algebra constant $c_a > 0$ and its concrete value $c_a = \sqrt{2}$.
- `Papers.arxiv_2403_07119.norm_tauOp_apply_le`,
  `Papers.arxiv_2403_07119.norm_tauOp_le`,
  `Papers.arxiv_2403_07119.mapsTo_tauOp_h1VecClosedBall`: invariance of the closed ball $B_\rho$
  under $\tau_g$.
- `Papers.arxiv_2403_07119.sigmaConst`,
  `Papers.arxiv_2403_07119.sigmaConst_pos`,
  `Papers.arxiv_2403_07119.sigmaConst_lt_one`,
  `Papers.arxiv_2403_07119.norm_tauOp_sub_le`,
  `Papers.arxiv_2403_07119.contractingWith_tauOpOnBall`: contraction constant $\sigma \in (0, 1)$
  and strict contraction of $\tau_g$ on $B_\rho$.
- `Papers.arxiv_2403_07119.perturbedFixedPoint`,
  `Papers.arxiv_2403_07119.theorem_1_3`,
  `Papers.arxiv_2403_07119.theorem_1_3_sqrt_two`,
  `Papers.arxiv_2403_07119.resultingSolution_ne_zero`: Theorem 1.3 and nontriviality of
  $u = u_0 + u_p$.

## Source correspondence

Corresponds to Theorem 1.3 and Section 2 of `main.tex`
(`arXiv:2403.07119v1`):
- `\label{alg}` (lines 211–215): `Papers.arxiv_2403_07119.IsH1AlgebraConst`,
  `Papers.arxiv_2403_07119.isH1AlgebraConst_sqrt_two`.
- `\label{rub}` (lines 320–323): `Papers.arxiv_2403_07119.SmallnessCondition`.
- Theorem 1.3 (lines 319–327): `Papers.arxiv_2403_07119.theorem_1_3`,
  `Papers.arxiv_2403_07119.theorem_1_3_sqrt_two`.
- Nontriviality of $u = u_0 + u_p$ (lines 332–335):
  `Papers.arxiv_2403_07119.resultingSolution_ne_zero`.
- `\label{sig}` (lines 342–343): `Papers.arxiv_2403_07119.sigmaConst`,
  `Papers.arxiv_2403_07119.sigmaConst_pos`.
- `\label{auxub}`–`\label{urvf}` (lines 390–480):
  `Papers.arxiv_2403_07119.norm_tauOp_apply_le_prod`,
  `Papers.arxiv_2403_07119.norm_tauOp_apply_le`,
  `Papers.arxiv_2403_07119.norm_tauOp_le`,
  `Papers.arxiv_2403_07119.mapsTo_tauOp_h1VecClosedBall`.
- `\label{u1mu2}`–`\label{sigm}` (lines 506–631):
  `Papers.arxiv_2403_07119.norm_compLp2_sub_le`,
  `Papers.arxiv_2403_07119.norm_tauOp_sub_apply_le`,
  `Papers.arxiv_2403_07119.norm_tauOp_sub_le`,
  `Papers.arxiv_2403_07119.sigmaConst_lt_one`,
  `Papers.arxiv_2403_07119.contractingWith_tauOpOnBall`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2403_07119

open TauCeti TauCeti.W1p

local instance instFactOneLeNNRealTwoExistence : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instFactOneLeENNRealTwoExistence : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### 1. Algebra constant $c_a$, smallness hypothesis (\ref{rub}), and contraction rate $\sigma$
-/

section Constants

variable {N : ℕ}

/-- A constant $c_a > 0$ satisfying the one-dimensional Sobolev Banach-algebra inequality
$\|\phi_1 \phi_2\|_{H^1(\mathbb{R})} \le c_a \|\phi_1\|_{H^1(\mathbb{R})}
\|\phi_2\|_{H^1(\mathbb{R})}$ (\ref{alg}). -/
structure IsH1AlgebraConst (c_a : ℝ) : Prop where
  /-- Positivity $c_a > 0$. -/
  pos : 0 < c_a
  /-- Multiplicative Sobolev norm bound (\ref{alg}). -/
  mul_le : ∀ φ₁ φ₂ : W1p (volume : Measure ℝ) ⊤ 2,
    ‖W1p.mul (p := (2 : ℝ≥0)) (by simp) φ₁ φ₂‖ ≤ c_a * ‖φ₁‖ * ‖φ₂‖

/-- The explicit constant $c_a = \sqrt{2}$ satisfies `IsH1AlgebraConst`. -/
theorem isH1AlgebraConst_sqrt_two : IsH1AlgebraConst (Real.sqrt 2) where
  pos := Real.sqrt_pos.mpr (by norm_num)
  mul_le := norm_mul_le_sqrt_two

/-- The smallness condition (\ref{rub}) of Theorem 1.3:
$c_a M (\|u_0\|_{H^1(\mathbb{R}, \mathbb{R}^N)} + 1)^2 Q \le \rho / 2$. -/
@[expose] def SmallnessCondition (c_a : ℝ) (N : ℕ) (K : Fin N → W1p (volume : Measure ℝ) ⊤ 1)
    (u₀ : H1Vec N)
    (T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2))
    (ρ M : ℝ) : Prop :=
  c_a * M * (‖u₀‖ + 1) ^ 2 * constQ N K T ≤ ρ / 2

/-- Definitional unfolding of `SmallnessCondition`. -/
theorem SmallnessCondition_def (c_a : ℝ) (N : ℕ) (K : Fin N → W1p (volume : Measure ℝ) ⊤ 1)
    (u₀ : H1Vec N)
    (T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2))
    (ρ M : ℝ) :
    SmallnessCondition c_a N K u₀ T ρ M ↔
      c_a * M * (‖u₀‖ + 1) ^ 2 * constQ N K T ≤ ρ / 2 :=
  Iff.rfl

/-- The contraction rate $\sigma := 2 c_a Q M (\|u_0\|_{H^1(\mathbb{R}, \mathbb{R}^N)} + 1)$
defined in (\ref{sig}). -/
@[expose] def sigmaConst (c_a : ℝ) (N : ℕ) (K : Fin N → W1p (volume : Measure ℝ) ⊤ 1)
    (u₀ : H1Vec N)
    (T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2))
    (M : ℝ) : ℝ :=
  2 * c_a * constQ N K T * M * (‖u₀‖ + 1)

/-- Definitional unfolding of `sigmaConst`. -/
theorem sigmaConst_def (c_a : ℝ) (N : ℕ) (K : Fin N → W1p (volume : Measure ℝ) ⊤ 1)
    (u₀ : H1Vec N)
    (T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2))
    (M : ℝ) :
    sigmaConst c_a N K u₀ T M = 2 * c_a * constQ N K T * M * (‖u₀‖ + 1) :=
  rfl

/-- Under Assumptions 1.1 and 1.2 and $c_a > 0$, $\sigma > 0$ (\ref{sig}). -/
theorem sigmaConst_pos {c_a : ℝ} (hc_a : IsH1AlgebraConst c_a)
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {M : ℝ} {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ}
    (h1 : Assumption1_1 N K u₀ T) (h2 : Assumption1_2 N u₀ M g) :
    0 < sigmaConst c_a N K u₀ T M := by
  have hc := hc_a.pos
  have hQ := constQ_pos_of_assumption1_1 h1
  have hM := pos_M_of_assumption1_2 h2
  rw [sigmaConst_def]
  positivity

/-- Under Assumptions 1.1 and 1.2, $\rho \le 1$, and the smallness condition (\ref{rub}),
$\sigma < 1$ (\ref{sigm}). -/
theorem sigmaConst_lt_one {c_a : ℝ} (hc_a : IsH1AlgebraConst c_a)
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {ρ M : ℝ} {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ}
    (h1 : Assumption1_1 N K u₀ T) (h2 : Assumption1_2 N u₀ M g)
    (hρ : ρ ≤ 1) (hrub : SmallnessCondition c_a N K u₀ T ρ M) :
    sigmaConst c_a N K u₀ T M < 1 := by
  have hc := hc_a.pos
  have hQ := constQ_pos_of_assumption1_1 h1
  have hM := pos_M_of_assumption1_2 h2
  have hu₀ : 0 < ‖u₀‖ := norm_base_pos_of_assumption1_1 h1
  have hsq : ‖u₀‖ + 1 < (‖u₀‖ + 1) ^ 2 := by nlinarith
  have hprod : 0 < 2 * c_a * constQ N K T * M := by positivity
  have hlt : sigmaConst c_a N K u₀ T M < 2 * (c_a * M * (‖u₀‖ + 1) ^ 2 * constQ N K T) := by
    rw [sigmaConst_def]
    calc 2 * c_a * constQ N K T * M * (‖u₀‖ + 1)
        < 2 * c_a * constQ N K T * M * (‖u₀‖ + 1) ^ 2 :=
          mul_lt_mul_of_pos_left hsq hprod
      _ = 2 * (c_a * M * (‖u₀‖ + 1) ^ 2 * constQ N K T) := by ring
  rw [SmallnessCondition_def] at hrub
  linarith [hrub]

end Constants

/-! ### 2. Self-mapping estimates on $B_\rho$ (\ref{auxub})–(\ref{urvf}) -/

section SelfMapping

variable {N : ℕ}

/-- Componentwise operator norm bound (\ref{tov}) and (\ref{tu0v2h1}): for $v \in B_\rho$ with
$\rho \le 1$, $\|T_m(u_{0, m} + v_m)\|_{H^1(\mathbb{R})} \le \|T_m\| (\|u_0\| + 1)$. -/
theorem norm_op_add_le
    (T : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)
    (u₀ v : H1Vec N) {ρ : ℝ} (hv : v ∈ h1VecClosedBall N ρ) (hρ : ρ ≤ 1) (m : Fin N) :
    ‖T (u₀ m + v m)‖ ≤ ‖T‖ * (‖u₀‖ + 1) := by
  have hv_le : ‖v‖ ≤ 1 := (mem_h1VecClosedBall_iff.mp hv).trans hρ
  have hcomp : ‖u₀ m + v m‖ ≤ ‖u₀‖ + 1 := by
    calc ‖u₀ m + v m‖
        ≤ ‖u₀ m‖ + ‖v m‖ := norm_add_le _ _
      _ ≤ ‖u₀‖ + ‖v‖ := add_le_add (norm_comp_le_norm_h1Vec u₀ m) (norm_comp_le_norm_h1Vec v m)
      _ ≤ ‖u₀‖ + 1 := add_le_add_right hv_le ‖u₀‖
  exact (T.le_opNorm (u₀ m + v m)).trans (mul_le_mul_of_nonneg_left hcomp (norm_nonneg T))

/-- Componentwise product bound (\ref{auxub}) for $(\tau_g v)_m$ when $v \in B_\rho$. -/
theorem norm_tauOp_apply_le_prod {c_a : ℝ} (hc_a : IsH1AlgebraConst c_a)
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {ρ M : ℝ} (hρ : ρ ≤ 1)
    (hg : Assumption1_2 N u₀ M g) {v : H1Vec N} (hv : v ∈ h1VecClosedBall N ρ) (m : Fin N) :
    ‖tauOp N K u₀ T g ρ M hρ hg v m‖ ≤
      c_a * ‖T m (u₀ m + v m)‖ *
        ‖w11ConvH1L (K m) (compLp2 u₀ v hv hρ hg m)‖ := by
  let u' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := T m (u₀ m + v m)
  let w' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) :=
    w11ConvH1L (K m) (compLp2 u₀ v hv hρ hg m)
  rw [tauOp_apply_of_mem hρ hg hv m, W1p.mulL_apply (by simp) u' w']
  exact hc_a.mul_le u' w'

/-- Componentwise $H^1(\mathbb{R})$ estimate (\ref{ur}) for $(\tau_g v)_m$ when $v \in B_\rho$. -/
theorem norm_tauOp_apply_le {c_a : ℝ} (hc_a : IsH1AlgebraConst c_a)
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {ρ M : ℝ} (hρ : ρ ≤ 1)
    (hg : Assumption1_2 N u₀ M g) {v : H1Vec N} (hv : v ∈ h1VecClosedBall N ρ) (m : Fin N) :
    ‖tauOp N K u₀ T g ρ M hρ hg v m‖ ≤
      c_a * M * (‖u₀‖ + 1) ^ 2 * ‖T m‖ * w1SumNorm (K m) := by
  have hc := hc_a.pos.le
  have hM := (pos_M_of_assumption1_2 hg).le
  have h1 := norm_tauOp_apply_le_prod (K := K) (T := T) hc_a hρ hg hv m
  have h2 := norm_op_add_le (T m) u₀ v hv hρ m
  have h3 : ‖w11ConvH1L (K m) (compLp2 u₀ v hv hρ hg m)‖ ≤
      w1SumNorm (K m) * (M * (‖u₀‖ + 1)) :=
    (norm_w11ConvH1L_le (K m) (compLp2 u₀ v hv hρ hg m)).trans
      (mul_le_mul_of_nonneg_left (norm_compLp2_le u₀ v hv hρ hg m) (w1SumNorm_nonneg (K m)))
  have hprod : c_a * ‖T m (u₀ m + v m)‖ * ‖w11ConvH1L (K m) (compLp2 u₀ v hv hρ hg m)‖ ≤
      c_a * (‖T m‖ * (‖u₀‖ + 1)) * (w1SumNorm (K m) * (M * (‖u₀‖ + 1))) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left h2 hc) h3 (norm_nonneg _) ?_
    positivity
  exact h1.trans (hprod.trans_eq (by ring))

/-- Vector $H^1(\mathbb{R}, \mathbb{R}^N)$ norm bound (\ref{urvf}) for $\tau_g v$ when
$v \in B_\rho$:
$\|\tau_g v\|_{H^1(\mathbb{R}, \mathbb{R}^N)} \le c_a M (\|u_0\|_{H^1(\mathbb{R}, \mathbb{R}^N)}
+ 1)^2 Q$. -/
theorem norm_tauOp_le {c_a : ℝ} (hc_a : IsH1AlgebraConst c_a)
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {ρ M : ℝ} (hρ : ρ ≤ 1)
    (hg : Assumption1_2 N u₀ M g) {v : H1Vec N} (hv : v ∈ h1VecClosedBall N ρ) :
    ‖tauOp N K u₀ T g ρ M hρ hg v‖ ≤
      c_a * M * (‖u₀‖ + 1) ^ 2 * constQ N K T := by
  have hc := hc_a.pos.le
  have hM := (pos_M_of_assumption1_2 hg).le
  set A : ℝ := c_a * M * (‖u₀‖ + 1) ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsq : ‖tauOp N K u₀ T g ρ M hρ hg v‖ ^ 2 ≤ (A * constQ N K T) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, constQ_def,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity), Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hm := norm_tauOp_apply_le (K := K) (T := T) hc_a hρ hg hv m
    have hmsq : ‖tauOp N K u₀ T g ρ M hρ hg v m‖ ^ 2 ≤
        (A * (‖T m‖ * w1SumNorm (K m))) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      exact hm.trans_eq (by dsimp [A]; ring)
    exact hmsq.trans_eq (by ring)
  have hQ_nn : 0 ≤ constQ N K T := Real.sqrt_nonneg _
  nlinarith [norm_nonneg (tauOp N K u₀ T g ρ M hρ hg v), mul_nonneg hA hQ_nn]

/-- Under $0 < \rho \le 1$ and the smallness condition (\ref{rub}), $\tau_g$ maps $B_\rho$ into
$B_\rho$. -/
theorem mapsTo_tauOp_h1VecClosedBall {c_a : ℝ} (hc_a : IsH1AlgebraConst c_a)
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {ρ M : ℝ}
    (_hρ_pos : 0 < ρ) (hρ : ρ ≤ 1)
    (hg : Assumption1_2 N u₀ M g) (hrub : SmallnessCondition c_a N K u₀ T ρ M) :
    Set.MapsTo (tauOp N K u₀ T g ρ M hρ hg) (h1VecClosedBall N ρ) (h1VecClosedBall N ρ) := by
  intro v hv
  rw [mem_h1VecClosedBall_iff]
  have h1 := norm_tauOp_le (K := K) (T := T) hc_a hρ hg hv
  rw [SmallnessCondition_def] at hrub
  linarith [hrub]

end SelfMapping

/-! ### 3. Contraction estimates (\ref{u1mu2})–(\ref{sigm}) -/

section Contraction

variable {N : ℕ}

/-- $L^2(\mathbb{R})$ Lipschitz bound (\ref{gu0v12n}) for $y \mapsto g_m(u_0(y) + v(y))$:
$\|g_m(u_0 + v_1) - g_m(u_0 + v_2)\|_{L^2(\mathbb{R})} \le M \|v_1 - v_2\|_{H^1(\mathbb{R},
\mathbb{R}^N)}$. -/
theorem norm_compLp2_sub_le (u₀ v₁ v₂ : H1Vec N) {ρ M : ℝ}
    (hv₁ : v₁ ∈ h1VecClosedBall N ρ) (hv₂ : v₂ ∈ h1VecClosedBall N ρ) (hρ : ρ ≤ 1)
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} (hg : Assumption1_2 N u₀ M g)
    (m : Fin N) :
    ‖compLp2 u₀ v₁ hv₁ hρ hg m - compLp2 u₀ v₂ hv₂ hρ hg m‖ ≤ M * ‖v₁ - v₂‖ := by
  have hM_nn : 0 ≤ M := (pos_M_of_assumption1_2 hg).le
  have hmem := (memLp_comp_h1VecEval_add u₀ v₁ hv₁ hρ hg m).sub
    (memLp_comp_h1VecEval_add u₀ v₂ hv₂ hρ hg m)
  have hdiff_ae : (⇑(compLp2 u₀ v₁ hv₁ hρ hg m - compLp2 u₀ v₂ hv₂ hρ hg m)) =ᵐ[volume]
      fun y : ℝ ↦ g (h1VecEval (u₀ + v₁) y) m - g (h1VecEval (u₀ + v₂) y) m := by
    filter_upwards [Lp.coeFn_sub (compLp2 u₀ v₁ hv₁ hρ hg m) (compLp2 u₀ v₂ hv₂ hρ hg m),
      compLp2_ae_eq u₀ v₁ hv₁ hρ hg m, compLp2_ae_eq u₀ v₂ hv₂ hρ hg m] with y hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  have hsq : ‖compLp2 u₀ v₁ hv₁ hρ hg m - compLp2 u₀ v₂ hv₂ hρ hg m‖ ^ 2 ≤
      (M * ‖v₁ - v₂‖) ^ 2 := by
    have hnorm_sq : ‖compLp2 u₀ v₁ hv₁ hρ hg m - compLp2 u₀ v₂ hv₂ hρ hg m‖ ^ 2 =
        ∫ y : ℝ, |g (h1VecEval (u₀ + v₁) y) m - g (h1VecEval (u₀ + v₂) y) m| ^ 2 := by
      have hcongr : (compLp2 u₀ v₁ hv₁ hρ hg m - compLp2 u₀ v₂ hv₂ hρ hg m) =
          hmem.toLp _ := by
        refine Lp.ext ?_
        filter_upwards [hdiff_ae, hmem.coeFn_toLp] with y hy1 hy2
        exact hy1.trans hy2.symm
      rw [hcongr, MemLp.norm_toLp_sq]
      simp [Real.norm_eq_abs]
    rw [hnorm_sq]
    have hpt : ∀ y : ℝ, |g (h1VecEval (u₀ + v₁) y) m - g (h1VecEval (u₀ + v₂) y) m| ^ 2 ≤
        M ^ 2 * ∑ k : Fin N, |realLineEval ((v₁ - v₂) k) y| ^ 2 := by
      intro y
      have hlip := abs_comp_sub_le_of_mem_c1VecClosedBall (baseEuclidBallRadius_pos u₀)
        hg.mem_ball (h1VecEval_add_mem_baseEuclidBall u₀ v₁ hv₁ hρ y)
        (h1VecEval_add_mem_baseEuclidBall u₀ v₂ hv₂ hρ y) m
      have hsub_eval : h1VecEval (u₀ + v₁) y - h1VecEval (u₀ + v₂) y =
          h1VecEval (v₁ - v₂) y := by
        rw [← h1VecEval_sub]
        congr 1
        abel
      rw [hsub_eval] at hlip
      have hsq' : |g (h1VecEval (u₀ + v₁) y) m - g (h1VecEval (u₀ + v₂) y) m| ^ 2 ≤
          (M * ‖h1VecEval (v₁ - v₂) y‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hlip 2
      rw [mul_pow, PiLp.norm_sq_eq_of_L2] at hsq'
      simpa only [Real.norm_eq_abs, h1VecEval_apply] using hsq'
    have hcomp_int : Integrable
        (fun y : ℝ ↦ |g (h1VecEval (u₀ + v₁) y) m - g (h1VecEval (u₀ + v₂) y) m| ^ 2) volume := by
      simpa [Real.norm_eq_abs] using
        hmem.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
    have hk_int : ∀ k : Fin N,
        Integrable (fun y : ℝ ↦ |realLineEval ((v₁ - v₂) k) y| ^ 2) volume := by
      intro k
      have hmem_val : MemLp (W1p.value ((v₁ - v₂) k) : ℝ → ℝ) 2 volume :=
        (Lp.memLp _).mono_measure (by rw [Opens.coe_top, Measure.restrict_univ])
      have hae_sq : (fun y : ℝ ↦ ‖W1p.value ((v₁ - v₂) k) y‖ ^ 2) =ᵐ[volume]
          fun y : ℝ ↦ |realLineEval ((v₁ - v₂) k) y| ^ 2 := by
        filter_upwards [value_ae_eq_realLineEval ((v₁ - v₂) k)] with y hy
        rw [hy, Real.norm_eq_abs]
      exact (hmem_val.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top).congr
        (by simpa using hae_sq)
    have hsum_int : Integrable
        (fun y : ℝ ↦ M ^ 2 * ∑ k : Fin N, |realLineEval ((v₁ - v₂) k) y| ^ 2) volume :=
      Integrable.const_mul (MeasureTheory.integrable_finsetSum _ fun k _ ↦ hk_int k) (M ^ 2)
    have hint_le : (∫ y : ℝ,
          |g (h1VecEval (u₀ + v₁) y) m - g (h1VecEval (u₀ + v₂) y) m| ^ 2) ≤
        M ^ 2 * ∑ k : Fin N, ‖h1ValueL ((v₁ - v₂) k)‖ ^ 2 := by
      calc ∫ y : ℝ, |g (h1VecEval (u₀ + v₁) y) m - g (h1VecEval (u₀ + v₂) y) m| ^ 2
          ≤ ∫ y : ℝ, M ^ 2 * ∑ k : Fin N, |realLineEval ((v₁ - v₂) k) y| ^ 2 :=
              integral_mono hcomp_int hsum_int hpt
        _ = M ^ 2 * ∫ y : ℝ, ∑ k : Fin N, |realLineEval ((v₁ - v₂) k) y| ^ 2 :=
              MeasureTheory.integral_const_mul _ _
        _ = M ^ 2 * ∑ k : Fin N, ∫ y : ℝ, |realLineEval ((v₁ - v₂) k) y| ^ 2 := by
              rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ hk_int k]
        _ = M ^ 2 * ∑ k : Fin N, ‖h1ValueL ((v₁ - v₂) k)‖ ^ 2 := by
              congr 1
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hval_sq := W1p.integral_value_sq_eq_norm_value_sq ((v₁ - v₂) k)
              have htop : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by
                rw [Opens.coe_top, Measure.restrict_univ]
              have hval_sq' : ∫ x : ℝ, (W1p.value ((v₁ - v₂) k) : ℝ → ℝ) x ^ 2 =
                  ‖h1ValueL ((v₁ - v₂) k)‖ ^ 2 := by
                rw [← norm_h1ValueL ((v₁ - v₂) k)] at hval_sq
                simpa [htop] using hval_sq
              rw [← hval_sq']
              refine integral_congr_ae ?_
              filter_upwards [value_ae_eq_realLineEval ((v₁ - v₂) k)] with y hy
              rw [hy, sq_abs]
    have hnorm_sum : ∑ k : Fin N, ‖h1ValueL ((v₁ - v₂) k)‖ ^ 2 ≤ ‖v₁ - v₂‖ ^ 2 := by
      rw [norm_h1Vec_sq]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc ∫ y : ℝ, |g (h1VecEval (u₀ + v₁) y) m - g (h1VecEval (u₀ + v₂) y) m| ^ 2
        ≤ M ^ 2 * ∑ k : Fin N, ‖h1ValueL ((v₁ - v₂) k)‖ ^ 2 := hint_le
      _ ≤ M ^ 2 * ‖v₁ - v₂‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm_sum (sq_nonneg M)
      _ = (M * ‖v₁ - v₂‖) ^ 2 := by ring
  have hrhs_nn : 0 ≤ M * ‖v₁ - v₂‖ := mul_nonneg hM_nn (norm_nonneg _)
  nlinarith [norm_nonneg (compLp2 u₀ v₁ hv₁ hρ hg m - compLp2 u₀ v₂ hv₂ hρ hg m), hrhs_nn]

private lemma mulL_sub_mulL_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hbil : E →L[ℝ] E →L[ℝ] E) (A₁ A₂ B₁ B₂ : E) :
    hbil A₁ B₁ - hbil A₂ B₂ = hbil (A₁ - A₂) B₁ + hbil A₂ (B₁ - B₂) := by
  have h1 : hbil (A₁ - A₂) B₁ = hbil A₁ B₁ - hbil A₂ B₁ := map_sub (hbil.flip B₁) A₁ A₂
  have h2 : hbil A₂ (B₁ - B₂) = hbil A₂ B₁ - hbil A₂ B₂ := map_sub (hbil A₂) B₁ B₂
  rw [h1, h2, sub_add_sub_cancel]

/-- Componentwise difference bound (\ref{u1mu2})–(\ref{catv12km}) for
$(\tau_g v_1)_m - (\tau_g v_2)_m$ when $v_1, v_2 \in B_\rho$. -/
theorem norm_tauOp_sub_apply_le {c_a : ℝ} (hc_a : IsH1AlgebraConst c_a)
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {ρ M : ℝ} (hρ : ρ ≤ 1)
    (hg : Assumption1_2 N u₀ M g) {v₁ v₂ : H1Vec N}
    (hv₁ : v₁ ∈ h1VecClosedBall N ρ) (hv₂ : v₂ ∈ h1VecClosedBall N ρ) (m : Fin N) :
    ‖tauOp N K u₀ T g ρ M hρ hg v₁ m - tauOp N K u₀ T g ρ M hρ hg v₂ m‖ ≤
      2 * c_a * ‖T m‖ * ‖v₁ - v₂‖ * w1SumNorm (K m) * M * (‖u₀‖ + 1) := by
  have hc := hc_a.pos.le
  have hM := (pos_M_of_assumption1_2 hg).le
  let A₁ : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := T m (u₀ m + v₁ m)
  let A₂ : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := T m (u₀ m + v₂ m)
  let B₁ : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) :=
    w11ConvH1L (K m) (compLp2 u₀ v₁ hv₁ hρ hg m)
  let B₂ : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) :=
    w11ConvH1L (K m) (compLp2 u₀ v₂ hv₂ hρ hg m)
  let hbil := W1p.mulL (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) (by simp)
  have hsplit : (tauOp N K u₀ T g ρ M hρ hg v₁ m - tauOp N K u₀ T g ρ M hρ hg v₂ m :
        W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞)) =
      hbil (A₁ - A₂) B₁ + hbil A₂ (B₁ - B₂) := by
    have ht1 : (tauOp N K u₀ T g ρ M hρ hg v₁ m :
          W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞)) = hbil A₁ B₁ :=
      tauOp_apply_of_mem hρ hg hv₁ m
    have ht2 : (tauOp N K u₀ T g ρ M hρ hg v₂ m :
          W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞)) = hbil A₂ B₂ :=
      tauOp_apply_of_mem hρ hg hv₂ m
    rw [ht1, ht2]
    exact mulL_sub_mulL_split hbil A₁ A₂ B₁ B₂
  have hA_diff : ‖A₁ - A₂‖ ≤ ‖T m‖ * ‖v₁ - v₂‖ := by
    have heq : A₁ - A₂ = T m ((v₁ - v₂) m) := by
      change T m (u₀ m + v₁ m) - T m (u₀ m + v₂ m) = T m (v₁ m - v₂ m)
      rw [← map_sub]
      congr 1
      abel
    rw [heq]
    exact ((T m).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_comp_le_norm_h1Vec (v₁ - v₂) m) (norm_nonneg _))
  have hB₁ : ‖B₁‖ ≤ w1SumNorm (K m) * (M * (‖u₀‖ + 1)) := by
    have hconv := norm_w11ConvH1L_le (K m) (compLp2 u₀ v₁ hv₁ hρ hg m)
    have hcomp := norm_compLp2_le u₀ v₁ hv₁ hρ hg m
    exact hconv.trans (mul_le_mul_of_nonneg_left hcomp (w1SumNorm_nonneg (K m)))
  have hA₂ : ‖A₂‖ ≤ ‖T m‖ * (‖u₀‖ + 1) := norm_op_add_le (T m) u₀ v₂ hv₂ hρ m
  have hB_diff : ‖B₁ - B₂‖ ≤ w1SumNorm (K m) * (M * ‖v₁ - v₂‖) := by
    have heq : B₁ - B₂ =
        w11ConvH1L (K m) (compLp2 u₀ v₁ hv₁ hρ hg m - compLp2 u₀ v₂ hv₂ hρ hg m) := by
      change w11ConvH1L (K m) (compLp2 u₀ v₁ hv₁ hρ hg m) -
          w11ConvH1L (K m) (compLp2 u₀ v₂ hv₂ hρ hg m) =
        w11ConvH1L (K m) (compLp2 u₀ v₁ hv₁ hρ hg m - compLp2 u₀ v₂ hv₂ hρ hg m)
      exact (map_sub (w11ConvH1L (K m)) _ _).symm
    have hconv := norm_w11ConvH1L_le (K m)
      (compLp2 u₀ v₁ hv₁ hρ hg m - compLp2 u₀ v₂ hv₂ hρ hg m)
    have hcomp := norm_compLp2_sub_le u₀ v₁ v₂ hv₁ hv₂ hρ hg m
    rw [heq]
    exact hconv.trans (mul_le_mul_of_nonneg_left hcomp (w1SumNorm_nonneg (K m)))
  have hterm1 : ‖hbil (A₁ - A₂) B₁‖ ≤
      c_a * ‖T m‖ * ‖v₁ - v₂‖ * w1SumNorm (K m) * M * (‖u₀‖ + 1) := by
    have hmul : ‖hbil (A₁ - A₂) B₁‖ ≤ c_a * ‖A₁ - A₂‖ * ‖B₁‖ := by
      dsimp only [hbil]
      rw [W1p.mulL_apply]
      exact hc_a.mul_le (A₁ - A₂) B₁
    have hp : c_a * ‖A₁ - A₂‖ * ‖B₁‖ ≤
        c_a * (‖T m‖ * ‖v₁ - v₂‖) * (w1SumNorm (K m) * (M * (‖u₀‖ + 1))) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hA_diff hc) hB₁ (norm_nonneg _) ?_
      positivity
    exact hmul.trans (hp.trans_eq (by ring))
  have hterm2 : ‖hbil A₂ (B₁ - B₂)‖ ≤
      c_a * ‖T m‖ * ‖v₁ - v₂‖ * w1SumNorm (K m) * M * (‖u₀‖ + 1) := by
    have hmul : ‖hbil A₂ (B₁ - B₂)‖ ≤ c_a * ‖A₂‖ * ‖B₁ - B₂‖ := by
      dsimp only [hbil]
      rw [W1p.mulL_apply]
      exact hc_a.mul_le A₂ (B₁ - B₂)
    have hp : c_a * ‖A₂‖ * ‖B₁ - B₂‖ ≤
        c_a * (‖T m‖ * (‖u₀‖ + 1)) * (w1SumNorm (K m) * (M * ‖v₁ - v₂‖)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hA₂ hc) hB_diff (norm_nonneg _) ?_
      positivity
    exact hmul.trans (hp.trans_eq (by ring))
  have hgoal_eq :
      ‖(tauOp N K u₀ T g ρ M hρ hg v₁ m - tauOp N K u₀ T g ρ M hρ hg v₂ m :
        W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞))‖ =
      ‖tauOp N K u₀ T g ρ M hρ hg v₁ m - tauOp N K u₀ T g ρ M hρ hg v₂ m‖ := rfl
  rw [← hgoal_eq, hsplit]
  exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- Contraction inequality (\ref{u12v12h1}) and (\ref{tgv12}) on $B_\rho$:
$\|\tau_g v_1 - \tau_g v_2\|_{H^1(\mathbb{R}, \mathbb{R}^N)} \le
\sigma \|v_1 - v_2\|_{H^1(\mathbb{R}, \mathbb{R}^N)}$. -/
theorem norm_tauOp_sub_le {c_a : ℝ} (hc_a : IsH1AlgebraConst c_a)
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {ρ M : ℝ} (hρ : ρ ≤ 1)
    (hg : Assumption1_2 N u₀ M g) {v₁ v₂ : H1Vec N}
    (hv₁ : v₁ ∈ h1VecClosedBall N ρ) (hv₂ : v₂ ∈ h1VecClosedBall N ρ) :
    ‖tauOp N K u₀ T g ρ M hρ hg v₁ - tauOp N K u₀ T g ρ M hρ hg v₂‖ ≤
      sigmaConst c_a N K u₀ T M * ‖v₁ - v₂‖ := by
  have hc := hc_a.pos.le
  have hM := (pos_M_of_assumption1_2 hg).le
  set C : ℝ := 2 * c_a * M * (‖u₀‖ + 1) * ‖v₁ - v₂‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsq : ‖tauOp N K u₀ T g ρ M hρ hg v₁ - tauOp N K u₀ T g ρ M hρ hg v₂‖ ^ 2 ≤
      (sigmaConst c_a N K u₀ T M * ‖v₁ - v₂‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, sigmaConst_def, mul_pow, mul_pow, mul_pow, mul_pow, constQ_def,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    have hmul_sum :
        ((2 * c_a) ^ 2 * ∑ m : Fin N, ‖T m‖ ^ 2 * w1SumNorm (K m) ^ 2) * M ^ 2 *
          (‖u₀‖ + 1) ^ 2 * ‖v₁ - v₂‖ ^ 2 =
        ∑ m : Fin N, (C * (‖T m‖ * w1SumNorm (K m))) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [C]
      ring
    rw [hmul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    simp only [PiLp.sub_apply]
    have hm := norm_tauOp_sub_apply_le (K := K) (T := T) hc_a hρ hg hv₁ hv₂ m
    have hmsq : ‖tauOp N K u₀ T g ρ M hρ hg v₁ m - tauOp N K u₀ T g ρ M hρ hg v₂ m‖ ^ 2 ≤
        (C * (‖T m‖ * w1SumNorm (K m))) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      exact hm.trans_eq (by dsimp [C]; ring)
    exact hmsq
  have hQ_nn : 0 ≤ constQ N K T := Real.sqrt_nonneg _
  have hsig_nn : 0 ≤ sigmaConst c_a N K u₀ T M * ‖v₁ - v₂‖ := by
    rw [sigmaConst_def]; positivity
  nlinarith [norm_nonneg (tauOp N K u₀ T g ρ M hρ hg v₁ - tauOp N K u₀ T g ρ M hρ hg v₂)]

/-- Restriction of $\tau_g$ to the closed ball $B_\rho$ as a self-map. -/
def tauOpOnBall {c_a : ℝ} (hc_a : IsH1AlgebraConst c_a)
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {ρ M : ℝ}
    (hρ_pos : 0 < ρ) (hρ : ρ ≤ 1)
    (hg : Assumption1_2 N u₀ M g) (hrub : SmallnessCondition c_a N K u₀ T ρ M) :
    h1VecClosedBall N ρ → h1VecClosedBall N ρ :=
  (mapsTo_tauOp_h1VecClosedBall hc_a hρ_pos hρ hg hrub).restrict _ _ _

/-- Under the assumptions of Theorem 1.3, the restricted operator `tauOpOnBall` on $B_\rho$ is
strictly contracting with Lipschitz constant $\sigma \in (0, 1)$. -/
theorem contractingWith_tauOpOnBall {c_a : ℝ} (hc_a : IsH1AlgebraConst c_a)
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {ρ M : ℝ}
    (hρ_pos : 0 < ρ) (hρ : ρ ≤ 1)
    (h1 : Assumption1_1 N K u₀ T) (h2 : Assumption1_2 N u₀ M g)
    (hrub : SmallnessCondition c_a N K u₀ T ρ M) :
    ContractingWith
      ⟨sigmaConst c_a N K u₀ T M, (sigmaConst_pos hc_a h1 h2).le⟩
      (tauOpOnBall hc_a hρ_pos hρ h2 hrub) where
  left := sigmaConst_lt_one hc_a h1 h2 hρ hrub
  right := LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact norm_tauOp_sub_le hc_a hρ h2 v₁.2 v₂.2

end Contraction

/-! ### 4. Main Result: Theorem 1.3 and Nontriviality of $u = u_0 + u_p$ -/

section MainTheorem1_3

variable {N : ℕ}

/-- **Theorem 1.3** (Chen--Vougalter, `arXiv:2403.07119v1`, Theorem 1.3):
Let Assumptions 1.1 and 1.2 hold, let $0 < \rho \le 1$, and suppose
$c_a M (\|u_0\|_{H^1(\mathbb{R}, \mathbb{R}^N)} + 1)^2 Q \le \rho / 2$. Then:
1. $\tau_g$ maps $B_\rho$ into $B_\rho$ and is a strict contraction with rate $\sigma < 1$.
2. There exists a unique fixed point $u_p \in B_\rho$ of $\tau_g$.
3. $u_p$ is the unique solution of the perturbative system (\ref{pert}) in $B_\rho$.
4. $u := u_0 + u_p \in H^1(\mathbb{R}, \mathbb{R}^N)$ solves the original quadratic integral
   system (\ref{p}) pointwise everywhere on $\mathbb{R}$. -/
theorem theorem_1_3 {c_a : ℝ} (hc_a : IsH1AlgebraConst c_a)
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {ρ M : ℝ}
    (hρ_pos : 0 < ρ) (hρ : ρ ≤ 1)
    (h1 : Assumption1_1 N K u₀ T) (h2 : Assumption1_2 N u₀ M g)
    (hrub : SmallnessCondition c_a N K u₀ T ρ M) :
    ∃! u_p : H1Vec N,
      u_p ∈ h1VecClosedBall N ρ ∧
      tauOp N K u₀ T g ρ M hρ h2 u_p = u_p ∧
      IsPerturbativeSolutionPointwise N K u₀ T g u_p ∧
      IsQuadraticSystemSolutionPointwise N K u₀ T g (u₀ + u_p) := by
  have : CompleteSpace (h1VecClosedBall N ρ) := (isComplete_h1VecClosedBall N ρ).completeSpace_coe
  let x₀ : h1VecClosedBall N ρ := ⟨0, zero_mem_h1VecClosedBall hρ_pos.le⟩
  have hcontr := contractingWith_tauOpOnBall hc_a hρ_pos hρ h1 h2 hrub
  obtain ⟨⟨u_p, hu_p_mem⟩, hfix_sub, _, _⟩ := hcontr.exists_fixedPoint x₀ (edist_ne_top _ _)
  have hfix : tauOp N K u₀ T g ρ M hρ h2 u_p = u_p := congrArg Subtype.val hfix_sub
  have hpert : IsPerturbativeSolutionPointwise N K u₀ T g u_p :=
    (isPerturbativeSolutionPointwise_iff_fixedPoint_tauOp hρ h2 hu_p_mem).mpr hfix
  have hquad : IsQuadraticSystemSolutionPointwise N K u₀ T g (u₀ + u_p) :=
    (isQuadraticSystemSolutionPointwise_add_iff_isPerturbativeSolution u_p).mpr hpert
  refine ⟨u_p, ⟨hu_p_mem, hfix, hpert, hquad⟩, ?_⟩
  rintro v ⟨hv_mem, hv_fix, _, _⟩
  have hv_sub : tauOpOnBall hc_a hρ_pos hρ h2 hrub ⟨v, hv_mem⟩ = ⟨v, hv_mem⟩ :=
    Subtype.ext hv_fix
  exact congrArg Subtype.val (hcontr.fixedPoint_unique' hv_sub hfix_sub)

/-- Specialization of Theorem 1.3 to the explicit $H^1(\mathbb{R})$ Banach-algebra constant
$c_a = \sqrt{2}$. -/
theorem theorem_1_3_sqrt_two
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {ρ M : ℝ}
    (hρ_pos : 0 < ρ) (hρ : ρ ≤ 1)
    (h1 : Assumption1_1 N K u₀ T) (h2 : Assumption1_2 N u₀ M g)
    (hrub : SmallnessCondition (Real.sqrt 2) N K u₀ T ρ M) :
    ∃! u_p : H1Vec N,
      u_p ∈ h1VecClosedBall N ρ ∧
      tauOp N K u₀ T g ρ M hρ h2 u_p = u_p ∧
      IsPerturbativeSolutionPointwise N K u₀ T g u_p ∧
      IsQuadraticSystemSolutionPointwise N K u₀ T g (u₀ + u_p) :=
  theorem_1_3 isH1AlgebraConst_sqrt_two hρ_pos hρ h1 h2 hrub

/-- The unique perturbed solution $u_p \in B_\rho$ guaranteed by Theorem 1.3. -/
def perturbedFixedPoint {c_a : ℝ} (hc_a : IsH1AlgebraConst c_a)
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {ρ M : ℝ}
    (hρ_pos : 0 < ρ) (hρ : ρ ≤ 1)
    (h1 : Assumption1_1 N K u₀ T) (h2 : Assumption1_2 N u₀ M g)
    (hrub : SmallnessCondition c_a N K u₀ T ρ M) : H1Vec N :=
  (theorem_1_3 hc_a hρ_pos hρ h1 h2 hrub).choose

/-- Specification of `perturbedFixedPoint`: membership in $B_\rho$, fixed-point equation, and
pointwise solvability of (\ref{pert}) and (\ref{p}). -/
theorem perturbedFixedPoint_spec {c_a : ℝ} (hc_a : IsH1AlgebraConst c_a)
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {ρ M : ℝ}
    (hρ_pos : 0 < ρ) (hρ : ρ ≤ 1)
    (h1 : Assumption1_1 N K u₀ T) (h2 : Assumption1_2 N u₀ M g)
    (hrub : SmallnessCondition c_a N K u₀ T ρ M) :
    let u_p := perturbedFixedPoint hc_a hρ_pos hρ h1 h2 hrub
    u_p ∈ h1VecClosedBall N ρ ∧
      tauOp N K u₀ T g ρ M hρ h2 u_p = u_p ∧
      IsPerturbativeSolutionPointwise N K u₀ T g u_p ∧
      IsQuadraticSystemSolutionPointwise N K u₀ T g (u₀ + u_p) :=
  (theorem_1_3 hc_a hρ_pos hρ h1 h2 hrub).choose_spec.1

/-- Uniqueness characterization of `perturbedFixedPoint`: any $v \in B_\rho$ solving (\ref{pert})
pointwise equals `perturbedFixedPoint`. -/
theorem eq_perturbedFixedPoint_of_isPerturbativeSolutionPointwise {c_a : ℝ}
    (hc_a : IsH1AlgebraConst c_a)
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {ρ M : ℝ}
    (hρ_pos : 0 < ρ) (hρ : ρ ≤ 1)
    (h1 : Assumption1_1 N K u₀ T) (h2 : Assumption1_2 N u₀ M g)
    (hrub : SmallnessCondition c_a N K u₀ T ρ M)
    {v : H1Vec N} (hv : v ∈ h1VecClosedBall N ρ)
    (hpert : IsPerturbativeSolutionPointwise N K u₀ T g v) :
    v = perturbedFixedPoint hc_a hρ_pos hρ h1 h2 hrub := by
  have hfix : tauOp N K u₀ T g ρ M hρ h2 v = v :=
    (isPerturbativeSolutionPointwise_iff_fixedPoint_tauOp hρ h2 hv).mp hpert
  exact (theorem_1_3 hc_a hρ_pos hρ h1 h2 hrub).choose_spec.2 v ⟨hv, hfix, hpert,
    (isQuadraticSystemSolutionPointwise_add_iff_isPerturbativeSolution v).mpr hpert⟩

/-- **Nontriviality of the resulting solution** (Chen--Vougalter, `arXiv:2403.07119v1`,
lines 332–335): under Assumptions 1.1 and 1.2, any solution $u = u_0 + u_p$ of system (\ref{p})
does not vanish identically on $\mathbb{R}$, because $T_m$ is linear and $u_{0, m} \ne 0$ for
some $1 \le m \le N$. -/
theorem resultingSolution_ne_zero
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ u_p : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ}
    (h1 : Assumption1_1 N K u₀ T)
    (hquad : IsQuadraticSystemSolutionPointwise N K u₀ T g (u₀ + u_p)) :
    u₀ + u_p ≠ 0 := by
  intro hzero
  have hu₀_zero : u₀ = 0 := by
    refine PiLp.ext fun m ↦ ?_
    refine realLineEval_injective (funext fun x ↦ ?_)
    have hmx : realLineEval ((u₀ + u_p) m) x =
        realLineEval (u₀ m) x +
          realLineEval (T m ((u₀ + u_p) m)) x *
            ∫ y : ℝ, W1p.value (K m) (x - y) * g (h1VecEval (u₀ + u_p) y) m :=
      hquad m x
    have hcomp : (u₀ + u_p) m = 0 := by
      rw [hzero]
      rfl
    have h0m : (0 : H1Vec N) m = 0 := rfl
    rw [hcomp, realLineEval_zero, map_zero, realLineEval_zero, MulZeroClass.zero_mul, add_zero]
      at hmx
    rw [h0m, realLineEval_zero]
    exact hmx.symm
  exact base_ne_zero_of_assumption1_1 h1 hu₀_zero

end MainTheorem1_3

end Papers.arxiv_2403_07119
