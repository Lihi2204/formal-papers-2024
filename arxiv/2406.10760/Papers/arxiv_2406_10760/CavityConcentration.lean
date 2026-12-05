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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Papers.arxiv_2406_10760.Pseudolikelihood
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Cavity Concentration for Spin-Glass Linear Statistics and Score Functions

Formalization of Section 2.1 of `arXiv:2406.10760`:

- **Single-site conditional Gibbs expectation**: `condLocalExpect` ($L_i(\sigma)$), its hyperbolic
  tangent representation `condLocalExpect_eq_sigmoid_combo`, and exact conditional-expectation
  orthogonality `spinGlassExpect_sub_condLocalExpect_mul_eq_zero`.
- **Matrix $\ell^2$ operator-norm bounds**: `sum_localField_sq_le`, `abs_sum_mul_matrix_le`,
  `sum_sq_matrix_entry_le`, `abs_matrix_entry_le_norm`, and `sum_sq_matrix_entry_mul_le`.
- **Lemma 2.1 (`lem:new-concent`)**: `spinGlassExpect_sq_sum_sub_condLocalExpect_le`, bounding the
  second moment of $\sum_{i \in V} (f_i(\tau_i, m_i(\tau)) - L_i(\tau))$ uniformly across all
  finite vertex types $V$, symmetric zero-diagonal couplings $J$, and external fields $h$.
- **Corollary 2.2 (`cor:conc_score`)**: quantitative $O(N)$ second-moment bounds
  `spinGlassExpect_scoreBeta_sq_le` and `spinGlassExpect_scoreField_sq_le`, together with their
  $O_p(\sqrt{N})$ sequential tightness corollaries `isTightRatio_abs_scoreBeta_sqrt` and
  `isTightRatio_abs_scoreField_sqrt`.

## Main declarations

- `Papers.arxiv_2406_10760.condLocalExpect`
- `Papers.arxiv_2406_10760.condLocalExpect_eq_sigmoid_combo`
- `Papers.arxiv_2406_10760.spinGlassExpect_sub_condLocalExpect_mul_eq_zero`
- `Papers.arxiv_2406_10760.sum_localField_sq_le`
- `Papers.arxiv_2406_10760.abs_sum_mul_matrix_le`
- `Papers.arxiv_2406_10760.sum_sq_matrix_entry_le`
- `Papers.arxiv_2406_10760.abs_matrix_entry_le_norm`
- `Papers.arxiv_2406_10760.sum_sq_matrix_entry_mul_le`
- `Papers.arxiv_2406_10760.spinGlassExpect_sq_sum_sub_condLocalExpect_le`
- `Papers.arxiv_2406_10760.spinGlassExpect_scoreBeta_sq_le`
- `Papers.arxiv_2406_10760.spinGlassExpect_scoreField_sq_le`
- `Papers.arxiv_2406_10760.isTightRatio_abs_scoreBeta_sqrt`
- `Papers.arxiv_2406_10760.isTightRatio_abs_scoreField_sqrt`

## Source correspondence

In `main.tex` (`arXiv:2406.10760`, Section 2.1, lines 549–688):
- Definition of $L_i(\sigma)$ (lines 552–558): `condLocalExpect`.
- Lemma 2.1 (`\label{lem:new-concent}`, lines 563–677):
  `spinGlassExpect_sq_sum_sub_condLocalExpect_le`.
- Corollary 2.2 (`\label{cor:conc_score}`, lines 679–687): `spinGlassExpect_scoreBeta_sq_le`,
  `spinGlassExpect_scoreField_sq_le`, `isTightRatio_abs_scoreBeta_sqrt`,
  `isTightRatio_abs_scoreField_sqrt`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology BigOperators Matrix.Norms.L2Operator

namespace Papers.arxiv_2406_10760

/-! ### 1. Single-Site Conditional Gibbs Expectation -/

section CondLocalExpect

variable {V : Type*} [Fintype V]

/-- Single-site conditional Gibbs expectation
$L_i(\sigma) = \langle f_i(\tau_i, m_i(\tau)) \mid \tau_l = \sigma_l\ \forall l \ne i \rangle$
(Section 2.1, lines 553–556). -/
noncomputable def condLocalExpect (J : Matrix V V ℝ) (β h : ℝ)
    (f : V → Bool → ℝ → ℝ) (σ : V → Bool) (i : V) : ℝ :=
  let u := β * localField J σ i + h
  (Real.exp u * f i true (localField J σ i) + Real.exp (-u) * f i false (localField J σ i)) /
    (Real.exp u + Real.exp (-u))

/-- Definitional unfolding of `condLocalExpect`. -/
theorem condLocalExpect_def (J : Matrix V V ℝ) (β h : ℝ)
    (f : V → Bool → ℝ → ℝ) (σ : V → Bool) (i : V) :
    condLocalExpect J β h f σ i =
      (Real.exp (β * localField J σ i + h) * f i true (localField J σ i) +
          Real.exp (-(β * localField J σ i + h)) * f i false (localField J σ i)) /
        (Real.exp (β * localField J σ i + h) + Real.exp (-(β * localField J σ i + h))) := by
  rfl

/-- Hyperbolic-tangent convex combination formula for `condLocalExpect`. -/
theorem condLocalExpect_eq_sigmoid_combo (J : Matrix V V ℝ) (β h : ℝ)
    (f : V → Bool → ℝ → ℝ) (σ : V → Bool) (i : V) :
    condLocalExpect J β h f σ i =
      ((1 + Real.tanh (β * localField J σ i + h)) / 2) * f i true (localField J σ i) +
        ((1 - Real.tanh (β * localField J σ i + h)) / 2) * f i false (localField J σ i) := by
  rw [condLocalExpect_def]
  set u := β * localField J σ i + h
  have hden : Real.exp u + Real.exp (-u) ≠ 0 := by positivity
  have htanh : Real.tanh u = (Real.exp u - Real.exp (-u)) / (Real.exp u + Real.exp (-u)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]; field_simp
  rw [htanh]; field_simp [hden]; ring

/-- Updating coordinate $i$ leaves `condLocalExpect J β h f σ i` invariant when $J_{k, k} = 0$. -/
theorem condLocalExpect_update_self [DecidableEq V] {J : Matrix V V ℝ} (hJdiag : ∀ k, J k k = 0)
    (β h : ℝ) (f : V → Bool → ℝ → ℝ) (σ : V → Bool) (i : V) (b : Bool) :
    condLocalExpect J β h f (Function.update σ i b) i = condLocalExpect J β h f σ i := by
  simp only [condLocalExpect_def, localField_update_self hJdiag]

/-- Exact single-site conditional-expectation orthogonality under `spinGlassGibbsMeasure`:
for any symmetric zero-diagonal coupling $J$ and any observable $g$ independent of coordinate $i$,
$\langle (f_i(\tau_i, m_i(\tau)) - L_i(\tau))\, g(\tau) \rangle_{\beta, h} = 0$. -/
theorem spinGlassExpect_sub_condLocalExpect_mul_eq_zero [DecidableEq V] {J : Matrix V V ℝ}
    (hJsymm : J.IsSymm) (hJdiag : ∀ k, J k k = 0) (β h : ℝ) (f : V → Bool → ℝ → ℝ) (i : V)
    {g : (V → Bool) → ℝ} (hg : ∀ τ b, g (Function.update τ i b) = g τ) :
    spinGlassExpect J β h
      (fun τ ↦ (f i (τ i) (localField J τ i) - condLocalExpect J β h f τ i) * g τ) = 0 := by
  rw [spinGlassExpect_eq_sum]
  set F : (V → Bool) → ℝ := fun τ ↦ (spinGlassGibbsMeasure J β h).real {τ} *
    ((f i (τ i) (localField J τ i) - condLocalExpect J β h f τ i) * g τ)
  let flip : (V → Bool) ≃ (V → Bool) :=
    { toFun := fun τ ↦ Function.update τ i (!τ i)
      invFun := fun τ ↦ Function.update τ i (!τ i)
      left_inv := fun τ ↦ by ext k; by_cases hk : k = i <;> simp [hk]
      right_inv := fun τ ↦ by ext k; by_cases hk : k = i <;> simp [hk] }
  have hpair : ∀ τ : V → Bool, F τ + F (flip τ) = 0 := fun τ ↦ by
    set τt := Function.update τ i true
    set τf := Function.update τ i false
    have hsplit : F τ + F (flip τ) = F τt + F τf := by
      cases hτ : τ i
      · have h1 : τ = τf := by ext k; by_cases hk : k = i <;> simp [τf, hk, hτ]
        have h2 : flip τ = τt := by ext k; by_cases hk : k = i <;> simp [flip, τt, hk, hτ]
        rw [h2, h1, add_comm]
      · have h1 : τ = τt := by ext k; by_cases hk : k = i <;> simp [τt, hk, hτ]
        have h2 : flip τ = τf := by ext k; by_cases hk : k = i <;> simp [flip, τf, hk, hτ]
        rw [h2, h1]
    rw [hsplit]
    set pt := (spinGlassGibbsMeasure J β h).real {τt}
    set pf := (spinGlassGibbsMeasure J β h).real {τf}
    set S := pt + pf
    set u := β * localField J τ i + h
    have hS_pos : 0 < S := add_pos
      (by simp only [pt, spinGlassGibbsMeasure_real_singleton]
          exact div_pos (Real.exp_pos _) (spinGlassPartition_pos J β h))
      (by simp only [pf, spinGlassGibbsMeasure_real_singleton]
          exact div_pos (Real.exp_pos _) (spinGlassPartition_pos J β h))
    have hcosh : 2 * Real.cosh u = Real.exp u + Real.exp (-u) := by rw [Real.cosh_eq]; ring
    have hcond : ∀ b : Bool, (spinGlassGibbsMeasure J β h).real {Function.update τ i b} =
        S * (Real.exp (isingSpin b * u) / (Real.exp u + Real.exp (-u))) := fun b ↦ by
      have h1 := spinGlassCondSingletonProb_eq hJsymm hJdiag β h (Function.update τ i b) i
      have hu : ∀ c, Function.update (Function.update τ i b) i c = Function.update τ i c :=
        fun c ↦ by ext k; by_cases hk : k = i <;> simp [hk]
      rw [spinGlassCondSingletonProb_def, hu true, hu false, localField_update_self hJdiag] at h1
      simp only [Function.update_self] at h1
      have hc : (spinGlassGibbsMeasure J β h).real {Function.update τ i b} / S =
          Real.exp (isingSpin b * u) / (Real.exp u + Real.exp (-u)) := by
        simpa only [S, pt, pf, τt, τf, u, hcosh] using h1
      rw [← hc]; field_simp [hS_pos.ne']
    have hpt_eq : pt = S * (Real.exp u / (Real.exp u + Real.exp (-u))) := by
      simpa [pt, τt, isingSpin_true] using hcond true
    have hpf_eq : pf = S * (Real.exp (-u) / (Real.exp u + Real.exp (-u))) := by
      simpa [pf, τf, isingSpin_false] using hcond false
    have hexp_ne : Real.exp u + Real.exp (-u) ≠ 0 := by positivity
    have hFt : F τt =
        pt * ((f i true (localField J τ i) - condLocalExpect J β h f τ i) * g τ) := by
      simp only [F, pt, τt, Function.update_self, localField_update_self hJdiag,
        condLocalExpect_update_self hJdiag, hg]
    have hFf : F τf =
        pf * ((f i false (localField J τ i) - condLocalExpect J β h f τ i) * g τ) := by
      simp only [F, pf, τf, Function.update_self, localField_update_self hJdiag,
        condLocalExpect_update_self hJdiag, hg]
    rw [hFt, hFf, condLocalExpect_def]
    change pt * ((f i true (localField J τ i) - (Real.exp u * f i true (localField J τ i) +
        Real.exp (-u) * f i false (localField J τ i)) / (Real.exp u + Real.exp (-u))) * g τ) +
      pf * ((f i false (localField J τ i) - (Real.exp u * f i true (localField J τ i) +
        Real.exp (-u) * f i false (localField J τ i)) / (Real.exp u + Real.exp (-u))) * g τ) = 0
    rw [hpt_eq, hpf_eq]; field_simp [hexp_ne]; ring
  have htwo : 2 * ∑ τ : V → Bool, F τ = 0 := by
    calc 2 * ∑ τ : V → Bool, F τ
        = (∑ τ : V → Bool, F τ) + ∑ τ : V → Bool, F (flip τ) := by
          rw [two_mul, Fintype.sum_equiv flip _ _ fun _ ↦ rfl]
      _ = ∑ τ : V → Bool, (F τ + F (flip τ)) := by rw [Finset.sum_add_distrib]
      _ = 0 := Finset.sum_eq_zero fun τ _ ↦ hpair τ
  linarith

end CondLocalExpect

/-! ### 2. Matrix $\ell^2$ Operator-Norm Helpers -/

section MatrixL2Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_mulVec_sq_le (J : Matrix V V ℝ) (v : V → ℝ) :
    ∑ i : V, (J.mulVec v i) ^ 2 ≤ ‖J‖ ^ 2 * ∑ j : V, v j ^ 2 := by
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 v
  have hx : ‖x‖ ^ 2 = ∑ j : V, v j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [x, Real.norm_eq_abs, sq_abs]
  have hJx : ‖J.toEuclideanLin x‖ ^ 2 = ∑ i : V, (J.mulVec v i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, x, Real.norm_eq_abs, sq_abs]
  have hop : ‖J.toEuclideanLin x‖ ≤ ‖J‖ * ‖x‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.le_opNorm
      ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := V) (n := V)).trans
        LinearMap.toContinuousLinearMap J) x
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hop 2
  rwa [hJx, mul_pow, hx] at hsq

/-- Pointwise $\ell^2$ bound on local fields:
$\sum_{i \in V} m_i(\sigma)^2 \le |V| \cdot \|J\|^2$ for every spin configuration $\sigma$. -/
theorem sum_localField_sq_le (J : Matrix V V ℝ) (σ : V → Bool) :
    ∑ i : V, localField J σ i ^ 2 ≤ (Fintype.card V : ℝ) * ‖J‖ ^ 2 := by
  have hmul : ∀ i : V, localField J σ i = J.mulVec (fun j ↦ isingSpin (σ j)) i := fun i ↦ by
    simp [localField_apply, Matrix.mulVec, dotProduct]
  simp_rw [hmul]
  have h1 := sum_mulVec_sq_le J (fun j ↦ isingSpin (σ j))
  have hspin : (∑ j : V, isingSpin (σ j) ^ 2) = (Fintype.card V : ℝ) := by simp [isingSpin_sq]
  rwa [hspin, mul_comm] at h1

/-- Bilinear $\ell^2$ operator-norm bound:
$\bigl|\sum_{i, j \in V} J_{i, j} u_i v_j\bigr| \le \|J\| \sqrt{\sum_i u_i^2}\sqrt{\sum_j v_j^2}$.
-/
theorem abs_sum_mul_matrix_le (J : Matrix V V ℝ) (u v : V → ℝ) :
    |∑ i : V, ∑ j : V, J i j * u i * v j| ≤
      ‖J‖ * Real.sqrt (∑ i : V, u i ^ 2) * Real.sqrt (∑ j : V, v j ^ 2) := by
  have hrew : (∑ i : V, ∑ j : V, J i j * u i * v j) = ∑ i : V, u i * J.mulVec v i :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew]
  have hu : 0 ≤ ∑ i : V, u i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv : 0 ≤ ∑ j : V, v j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : (∑ i : V, u i * J.mulVec v i) ^ 2 ≤
      (‖J‖ * Real.sqrt (∑ i : V, u i ^ 2) * Real.sqrt (∑ j : V, v j ^ 2)) ^ 2 := by
    calc (∑ i : V, u i * J.mulVec v i) ^ 2
        ≤ (∑ i : V, u i ^ 2) * ∑ i : V, (J.mulVec v i) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun i ↦ J.mulVec v i)
      _ ≤ (∑ i : V, u i ^ 2) * (‖J‖ ^ 2 * ∑ j : V, v j ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_mulVec_sq_le J v) hu
      _ = (‖J‖ * Real.sqrt (∑ i : V, u i ^ 2) * Real.sqrt (∑ j : V, v j ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]; ring
  exact abs_le_of_sq_le_sq hsq (by positivity)

/-- Row $\ell^2$-norm bound for a symmetric matrix: $\sum_{j \in V} J_{i, j}^2 \le \|J\|^2$. -/
theorem sum_sq_matrix_entry_le {J : Matrix V V ℝ} (hJsymm : J.IsSymm) (i : V) :
    ∑ j : V, J i j ^ 2 ≤ ‖J‖ ^ 2 := by
  let e : V → ℝ := Pi.single i (1 : ℝ)
  have h1 := sum_mulVec_sq_le J e
  have hcol : ∀ k : V, J.mulVec e k = J k i := fun k ↦ by
    simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hunit : (∑ j : V, e j ^ 2) = 1 := by simp [e, Pi.single_apply]
  simp_rw [hcol, hunit, mul_one] at h1
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ by rw [hJsymm.apply j i])) h1

/-- Entrywise bound $|J_{i, j}| \le \|J\|$ for a symmetric matrix $J$. -/
theorem abs_matrix_entry_le_norm {J : Matrix V V ℝ} (hJsymm : J.IsSymm) (i j : V) :
    |J i j| ≤ ‖J‖ :=
  abs_le_of_sq_le_sq (le_trans (Finset.single_le_sum (fun k _ ↦ sq_nonneg (J i k))
    (Finset.mem_univ j)) (sum_sq_matrix_entry_le hJsymm i)) (norm_nonneg J)

/-- Hadamard-square bilinear bound for a symmetric matrix $J$:
$\sum_{i, j \in V} J_{i, j}^2 |u_i| |v_j| \le \|J\|^2 \sqrt{\sum_i u_i^2} \sqrt{\sum_j v_j^2}$.
-/
theorem sum_sq_matrix_entry_mul_le {J : Matrix V V ℝ} (hJsymm : J.IsSymm) (u v : V → ℝ) :
    ∑ i : V, ∑ j : V, J i j ^ 2 * |u i| * |v j| ≤
      ‖J‖ ^ 2 * Real.sqrt (∑ i : V, u i ^ 2) * Real.sqrt (∑ j : V, v j ^ 2) := by
  have hrow : ∀ w : V → ℝ, (∑ i : V, ∑ j : V, (|J i j| * |w i|) ^ 2) ≤ ‖J‖ ^ 2 * ∑ i : V, w i ^ 2 :=
    fun w ↦ by
      calc ∑ i : V, ∑ j : V, (|J i j| * |w i|) ^ 2
          = ∑ i : V, w i ^ 2 * ∑ j : V, J i j ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, sq_abs, sq_abs]; ring
        _ ≤ ∑ i : V, w i ^ 2 * ‖J‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (sum_sq_matrix_entry_le hJsymm i) (sq_nonneg _)
        _ = ‖J‖ ^ 2 * ∑ i : V, w i ^ 2 := by rw [← Finset.sum_mul, mul_comm]
  have hrew : (∑ i : V, ∑ j : V, J i j ^ 2 * |u i| * |v j|) =
      ∑ p : V × V, (|J p.1 p.2| * |u p.1|) * (|J p.1 p.2| * |v p.2|) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      have hsq : |J i j| * |J i j| = J i j ^ 2 := by rw [← sq, sq_abs]
      rw [← hsq]; ring
  have hleft : (∑ p : V × V, (|J p.1 p.2| * |u p.1|) ^ 2) ≤ ‖J‖ ^ 2 * ∑ i : V, u i ^ 2 := by
    rw [Fintype.sum_prod_type]; exact hrow u
  have hright : (∑ p : V × V, (|J p.1 p.2| * |v p.2|) ^ 2) ≤ ‖J‖ ^ 2 * ∑ j : V, v j ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine le_trans (le_of_eq ?_) (hrow v)
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hJsymm.apply j i]
  have hu : 0 ≤ ∑ i : V, u i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv : 0 ≤ ∑ j : V, v j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn : 0 ≤ ∑ i : V, ∑ j : V, J i j ^ 2 * |u i| * |v j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsq : (∑ i : V, ∑ j : V, J i j ^ 2 * |u i| * |v j|) ^ 2 ≤
      (‖J‖ ^ 2 * Real.sqrt (∑ i : V, u i ^ 2) * Real.sqrt (∑ j : V, v j ^ 2)) ^ 2 := by
    rw [hrew]
    calc (∑ p : V × V, (|J p.1 p.2| * |u p.1|) * (|J p.1 p.2| * |v p.2|)) ^ 2
        ≤ (∑ p : V × V, (|J p.1 p.2| * |u p.1|) ^ 2) * ∑ p : V × V, (|J p.1 p.2| * |v p.2|) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ ≤ (‖J‖ ^ 2 * ∑ i : V, u i ^ 2) * (‖J‖ ^ 2 * ∑ j : V, v j ^ 2) :=
          mul_le_mul hleft hright (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (‖J‖ ^ 2 * Real.sqrt (∑ i : V, u i ^ 2) * Real.sqrt (∑ j : V, v j ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]; ring
  have habs := abs_le_of_sq_le_sq hsq (by positivity)
  rwa [abs_of_nonneg hnn] at habs

end MatrixL2Helpers

/-! ### 3. Second-Order Taylor Remainder and Conditional-Profile Derivatives -/

section TaylorAndDerivatives

private lemma sq_add_two_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma sq_add_three_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private lemma taylor_second_order_bound {g g' g'' : ℝ → ℝ}
    (hg1 : ∀ z, HasDerivAt g (g' z) z) (hg2 : ∀ z, HasDerivAt g' (g'' z) z)
    (y Δ B : ℝ) (hB : ∀ z ∈ Set.uIcc y (y + Δ), |g'' z| ≤ B) :
    |g (y + Δ) - g y - Δ * g' y| ≤ (1 / 2 : ℝ) * Δ ^ 2 * B := by
  by_cases hΔ : Δ = 0
  · subst hΔ; simp
  let φ : ℝ → ℝ := fun t ↦ g (y + t * Δ) - g y - t * Δ * g' y
  have hφ_d : ∀ t : ℝ, HasDerivAt φ (Δ * (g' (y + t * Δ) - g' y)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ y + s * Δ) Δ t := by
      simpa using ((hasDerivAt_id t).mul_const Δ).const_add y
    have h2 : HasDerivAt (fun s : ℝ ↦ s * Δ * g' y) (Δ * g' y) t := by
      simpa using ((hasDerivAt_id t).mul_const Δ).mul_const (g' y)
    exact (((hg1 (y + t * Δ)).comp t hlin).sub_const (g y) |>.sub h2).congr_deriv (by ring)
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ
    (fun t ↦ Δ * (g' (y + t * Δ) - g' y)) zero_lt_one
    (Differentiable.continuous fun t ↦ (hφ_d t).differentiableAt).continuousOn (fun t _ ↦ hφ_d t)
    (fun s : ℝ ↦ s ^ 2) (fun t ↦ 2 * t) (continuous_pow 2).continuousOn
    (fun t _ ↦ by simpa using hasDerivAt_pow 2 t)
  simp only [φ, zero_mul, add_zero, sub_self, sub_zero, zero_pow two_ne_zero, one_pow,
    one_mul] at hratio
  have hη_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ g' (y + s * Δ)) (Δ * g'' (y + t * Δ)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ y + s * Δ) Δ t := by
      simpa using ((hasDerivAt_id t).mul_const Δ).const_add y
    exact ((hg2 (y + t * Δ)).comp t hlin).congr_deriv (by ring)
  obtain ⟨d, hd, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ g' (y + s * Δ))
    (fun t ↦ Δ * g'' (y + t * Δ)) hc.1
    (Differentiable.continuous fun t ↦ (hη_d t).differentiableAt).continuousOn (fun t _ ↦ hη_d t)
  have hη_diff : g' (y + c * Δ) - g' y = c * Δ * g'' (y + d * Δ) := by
    have h1 : (g' (y + c * Δ) - g' y) / c = Δ * g'' (y + d * Δ) := by
      simpa [sub_zero] using hslope.symm
    linarith [(div_eq_iff hc.1.ne').mp h1]
  have hrem : g (y + Δ) - g y - Δ * g' y = (1 / 2 : ℝ) * Δ ^ 2 * g'' (y + d * Δ) := by
    rw [hη_diff] at hratio
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hc.1.ne') (by linarith)
  have hd_mem : y + d * Δ ∈ Set.uIcc y (y + Δ) := by
    have hd0 : 0 ≤ d := hd.1.le; have hd1 : d ≤ 1 := le_trans hd.2.le hc.2.le
    rcases le_total 0 Δ with hnn | hnp
    · rw [Set.uIcc_of_le (by linarith)]; exact ⟨by nlinarith, by nlinarith⟩
    · rw [Set.uIcc_of_ge (by linarith)]; exact ⟨by nlinarith, by nlinarith⟩
  rw [hrem, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
    abs_of_nonneg (sq_nonneg Δ)]
  exact mul_le_mul_of_nonneg_left (hB _ hd_mem) (by positivity)

private lemma contDiff_two_hasDerivAt {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    (∀ z, HasDerivAt g (deriv g z) z) ∧ (∀ z, HasDerivAt (deriv g) (deriv (deriv g) z) z) := by
  have h2 : ContDiff ℝ (1 + 1) g := hg
  exact ⟨fun z ↦ (hg.differentiable (by norm_num) z).hasDerivAt,
    fun z ↦ ((contDiff_succ_iff_deriv.mp h2).2.2.differentiable (by norm_num) z).hasDerivAt⟩

private lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_le_one (Real.cosh_pos x)]
  exact abs_le_of_sq_le_sq (by linarith [Real.cosh_sq_sub_sinh_sq x]) (Real.cosh_pos x).le

private lemma one_sub_tanh_sq_bounds (x : ℝ) :
    0 ≤ 1 - Real.tanh x ^ 2 ∧ 1 - Real.tanh x ^ 2 ≤ 1 := by
  have ht := abs_tanh_le_one x
  have hsq : Real.tanh x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (Real.tanh x)]
  exact ⟨by linarith, by nlinarith [sq_nonneg (Real.tanh x)]⟩

private lemma hasDerivAt_tanh_affine (β h y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.tanh (β * z + h))
      (β * (1 - Real.tanh (β * y + h) ^ 2)) y := by
  have ht : ∀ x : ℝ, HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := fun x ↦ by
    have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have hd : HasDerivAt (fun z ↦ Real.sinh z / Real.cosh z) (1 - Real.tanh x ^ 2) x := by
      refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc).congr_deriv ?_
      have hcs := Real.cosh_sq_sub_sinh_sq x
      rw [Real.tanh_eq_sinh_div_cosh, div_pow]; field_simp [hc]
    simpa only [← Real.tanh_eq_sinh_div_cosh] using hd
  have hlin : HasDerivAt (fun z : ℝ ↦ β * z + h) β y := by
    simpa using ((hasDerivAt_id y).const_mul β).add_const h
  refine ((ht (β * y + h)).comp y hlin).congr_deriv ?_
  ring

private lemma hasDerivAt_deriv_tanh_affine (β h y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ β * (1 - Real.tanh (β * z + h) ^ 2))
      (-2 * β ^ 2 * Real.tanh (β * y + h) * (1 - Real.tanh (β * y + h) ^ 2)) y := by
  have hsq : HasDerivAt (fun z : ℝ ↦ Real.tanh (β * z + h) ^ 2)
      (2 * Real.tanh (β * y + h) * (β * (1 - Real.tanh (β * y + h) ^ 2))) y := by
    simpa [pow_one] using (hasDerivAt_tanh_affine β h y).fun_pow 2
  refine (((hasDerivAt_const y (1 : ℝ)).sub hsq).const_mul β).congr_deriv ?_
  ring

private noncomputable def condProfile (β h : ℝ) (g₁ g₀ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ((g₁ y + g₀ y) / 2) + ((g₁ y - g₀ y) / 2) * Real.tanh (β * y + h)

private lemma condLocalExpect_eq_condProfile {V : Type*} [Fintype V] (J : Matrix V V ℝ)
    (β h : ℝ) (f : V → Bool → ℝ → ℝ) (σ : V → Bool) (i : V) :
    condLocalExpect J β h f σ i = condProfile β h (f i true) (f i false) (localField J σ i) := by
  rw [condLocalExpect_eq_sigmoid_combo, condProfile]; ring

private lemma abs_avg_le {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |(x + y) / 2| ≤ M ∧ |(x - y) / 2| ≤ M := by
  rw [abs_div, abs_div, abs_two]
  exact ⟨by linarith [abs_add_le x y], by linarith [abs_sub x y]⟩

private lemma condProfile_derivs_and_bounds {β h C df d2f : ℝ} (hβ : 0 < β) {g₁ g₀ : ℝ → ℝ}
    (hb : ∀ y, |g₁ y| ≤ C * (1 + |y|) ∧ |g₀ y| ≤ C * (1 + |y|))
    (hc₁ : ContDiff ℝ 2 g₁) (hc₀ : ContDiff ℝ 2 g₀)
    (hd1 : ∀ y, |deriv g₁ y| ≤ df ∧ |deriv g₀ y| ≤ df)
    (hd2 : ∀ y, |deriv (deriv g₁) y| ≤ d2f ∧ |deriv (deriv g₀) y| ≤ d2f) :
    ∃ Φ' Φ'' : ℝ → ℝ,
      (∀ y, HasDerivAt (condProfile β h g₁ g₀) (Φ' y) y) ∧
      (∀ y, HasDerivAt Φ' (Φ'' y) y) ∧
      (∀ y, |Φ' y| ≤ 2 * df + β * C * (1 + |y|)) ∧
      (∀ y, |Φ'' y| ≤ 2 * d2f + 2 * β * df + 2 * β ^ 2 * C * (1 + |y|)) := by
  obtain ⟨h1a, h1b⟩ := contDiff_two_hasDerivAt hc₁
  obtain ⟨h0a, h0b⟩ := contDiff_two_hasDerivAt hc₀
  let T : ℝ → ℝ := fun y ↦ Real.tanh (β * y + h)
  let T' : ℝ → ℝ := fun y ↦ β * (1 - Real.tanh (β * y + h) ^ 2)
  let T'' : ℝ → ℝ := fun y ↦ -2 * β ^ 2 * Real.tanh (β * y + h) * (1 - Real.tanh (β * y + h) ^ 2)
  let Φ' : ℝ → ℝ := fun y ↦ (deriv g₁ y + deriv g₀ y) / 2 +
    (((deriv g₁ y - deriv g₀ y) / 2) * T y + ((g₁ y - g₀ y) / 2) * T' y)
  let Φ'' : ℝ → ℝ := fun y ↦ (deriv (deriv g₁) y + deriv (deriv g₀) y) / 2 +
    (((deriv (deriv g₁) y - deriv (deriv g₀) y) / 2) * T y +
      2 * ((deriv g₁ y - deriv g₀ y) / 2) * T' y + ((g₁ y - g₀ y) / 2) * T'' y)
  have hT'b : ∀ y, |T' y| ≤ β := fun y ↦ by
    have hs := one_sub_tanh_sq_bounds (β * y + h)
    rw [show T' y = β * (1 - Real.tanh (β * y + h) ^ 2) from rfl,
      abs_of_nonneg (mul_nonneg hβ.le hs.1)]; nlinarith
  have hT''b : ∀ y, |T'' y| ≤ 2 * β ^ 2 := fun y ↦ by
    have hs := one_sub_tanh_sq_bounds (β * y + h)
    have ht := abs_tanh_le_one (β * y + h)
    have habs : |T'' y| =
        2 * β ^ 2 * |Real.tanh (β * y + h)| * (1 - Real.tanh (β * y + h) ^ 2) := by
      simp only [T'', abs_mul, abs_neg, abs_two, abs_of_nonneg (sq_nonneg β), abs_of_nonneg hs.1]
    rw [habs]
    have h1 : |Real.tanh (β * y + h)| * (1 - Real.tanh (β * y + h) ^ 2) ≤ 1 := by
      nlinarith [abs_nonneg (Real.tanh (β * y + h))]
    nlinarith [sq_nonneg β]
  refine ⟨Φ', Φ'', fun y ↦ (((h1a y).add (h0a y)).div_const 2).add
      ((((h1a y).sub (h0a y)).div_const 2).mul (hasDerivAt_tanh_affine β h y)),
    fun y ↦ ((((h1b y).add (h0b y)).div_const 2).add
      (((((h1b y).sub (h0b y)).div_const 2).mul (hasDerivAt_tanh_affine β h y)).add
        ((((h1a y).sub (h0a y)).div_const 2).mul (hasDerivAt_deriv_tanh_affine β h y)))).congr_deriv
      (by dsimp only [T, T', T'', Φ'', Pi.sub_apply]; ring), fun y ↦ ?_, fun y ↦ ?_⟩
  · have hby := (abs_avg_le (hb y).1 (hb y).2).2
    have ha'y := (abs_avg_le (hd1 y).1 (hd1 y).2).1
    have hb'y := (abs_avg_le (hd1 y).1 (hd1 y).2).2
    have h1 : |((deriv g₁ y - deriv g₀ y) / 2) * T y| ≤ df := by
      rw [abs_mul]; nlinarith [abs_tanh_le_one (β * y + h),
        abs_nonneg ((deriv g₁ y - deriv g₀ y) / 2), abs_nonneg (T y)]
    have h2 : |((g₁ y - g₀ y) / 2) * T' y| ≤ β * C * (1 + |y|) := by
      rw [abs_mul]
      linarith [mul_le_mul hby (hT'b y) (abs_nonneg _) (le_trans (abs_nonneg _) (hb y).1)]
    linarith [abs_add_le ((deriv g₁ y + deriv g₀ y) / 2)
        (((deriv g₁ y - deriv g₀ y) / 2) * T y + ((g₁ y - g₀ y) / 2) * T' y),
      abs_add_le (((deriv g₁ y - deriv g₀ y) / 2) * T y) (((g₁ y - g₀ y) / 2) * T' y)]
  · have hby := (abs_avg_le (hb y).1 (hb y).2).2
    have hb'y := (abs_avg_le (hd1 y).1 (hd1 y).2).2
    have ha''y := (abs_avg_le (hd2 y).1 (hd2 y).2).1
    have hb''y := (abs_avg_le (hd2 y).1 (hd2 y).2).2
    have h1 : |((deriv (deriv g₁) y - deriv (deriv g₀) y) / 2) * T y| ≤ d2f := by
      rw [abs_mul]; nlinarith [abs_tanh_le_one (β * y + h),
        abs_nonneg ((deriv (deriv g₁) y - deriv (deriv g₀) y) / 2), abs_nonneg (T y)]
    have h2 : |2 * ((deriv g₁ y - deriv g₀ y) / 2) * T' y| ≤ 2 * β * df := by
      rw [abs_mul, abs_mul, abs_two]
      linarith [mul_le_mul hb'y (hT'b y) (abs_nonneg _) (le_trans (abs_nonneg _) (hd1 y).1)]
    have h3 : |((g₁ y - g₀ y) / 2) * T'' y| ≤ 2 * β ^ 2 * C * (1 + |y|) := by
      rw [abs_mul]
      linarith [mul_le_mul hby (hT''b y) (abs_nonneg _) (le_trans (abs_nonneg _) (hb y).1)]
    linarith [abs_add_le ((deriv (deriv g₁) y + deriv (deriv g₀) y) / 2)
        (((deriv (deriv g₁) y - deriv (deriv g₀) y) / 2) * T y +
          2 * ((deriv g₁ y - deriv g₀ y) / 2) * T' y + ((g₁ y - g₀ y) / 2) * T'' y),
      abs_add_le (((deriv (deriv g₁) y - deriv (deriv g₀) y) / 2) * T y +
        2 * ((deriv g₁ y - deriv g₀ y) / 2) * T' y) (((g₁ y - g₀ y) / 2) * T'' y),
      abs_add_le (((deriv (deriv g₁) y - deriv (deriv g₀) y) / 2) * T y)
        (2 * ((deriv g₁ y - deriv g₀ y) / 2) * T' y)]

end TaylorAndDerivatives

/-! ### 4. Lemma 2.1: Cavity Concentration for Linear Statistics -/

section Lemma21

private lemma spinGlassExpect_le_const {V : Type*} [Fintype V] (J : Matrix V V ℝ) (β h : ℝ)
    {F : (V → Bool) → ℝ} {M : ℝ} (hF : ∀ τ, F τ ≤ M) : spinGlassExpect J β h F ≤ M := by
  rw [spinGlassExpect_eq_integral]
  calc ∫ τ, F τ ∂spinGlassGibbsMeasure J β h
      ≤ ∫ _, M ∂spinGlassGibbsMeasure J β h :=
        integral_mono Integrable.of_finite (integrable_const M) hF
    _ = M := by simp

private lemma spinGlassExpect_add {V : Type*} [Fintype V] (J : Matrix V V ℝ) (β h : ℝ)
    (F G : (V → Bool) → ℝ) :
    spinGlassExpect J β h (fun τ ↦ F τ + G τ) =
      spinGlassExpect J β h F + spinGlassExpect J β h G := by
  classical simp_rw [spinGlassExpect_eq_sum, mul_add, Finset.sum_add_distrib]

private lemma spinGlassExpect_sum {V ι : Type*} [Fintype V] (J : Matrix V V ℝ) (β h : ℝ)
    (s : Finset ι) (F : ι → (V → Bool) → ℝ) :
    spinGlassExpect J β h (fun τ ↦ ∑ i ∈ s, F i τ) = ∑ i ∈ s, spinGlassExpect J β h (F i) := by
  classical simp_rw [spinGlassExpect_eq_sum, Finset.mul_sum]; exact Finset.sum_comm

private lemma bilinear_taylor_bound {V : Type*} [Fintype V] [DecidableEq V] {C : ℝ} (hC : 0 < C)
    {J : Matrix V V ℝ} (hJsymm : J.IsSymm) (τ : V → Bool) (X W B : V → ℝ) (R : V → V → ℝ)
    {Msq α₁ α₂ : ℝ} (hMsq : 0 ≤ Msq) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hB_nn : ∀ j, 0 ≤ B j)
    (hX_sq : Real.sqrt (∑ i : V, X i ^ 2) ≤ 3 * C * Real.sqrt Msq)
    (hW_sq : ∑ j : V, W j ^ 2 ≤ α₁ * Msq) (hB_sq : ∑ j : V, B j ^ 2 ≤ α₂ * Msq)
    (hR : ∀ i j, |R i j| ≤ (1 / 2 : ℝ) * J i j ^ 2 * B j) :
    (∑ i : V, ∑ j : V, J i j * (X i * isingSpin (τ i)) * W j) + ∑ i : V, ∑ j : V, X i * R i j ≤
      3 * C * Real.sqrt α₁ * ‖J‖ * Msq + 2 * C * Real.sqrt α₂ * ‖J‖ ^ 2 * Msq := by
  have hXs : (∑ i : V, (X i * isingSpin (τ i)) ^ 2) = ∑ i : V, X i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, isingSpin_sq, mul_one]
  have h1 : (∑ i : V, ∑ j : V, J i j * (X i * isingSpin (τ i)) * W j) ≤
      3 * C * Real.sqrt α₁ * ‖J‖ * Msq := by
    have hb := le_trans (le_abs_self _) (abs_sum_mul_matrix_le J (fun i ↦ X i * isingSpin (τ i)) W)
    rw [hXs] at hb
    have hw : Real.sqrt (∑ j : V, W j ^ 2) ≤ Real.sqrt α₁ * Real.sqrt Msq := by
      rw [← Real.sqrt_mul hα₁]; exact Real.sqrt_le_sqrt hW_sq
    calc ∑ i : V, ∑ j : V, J i j * (X i * isingSpin (τ i)) * W j
        ≤ ‖J‖ * Real.sqrt (∑ i : V, X i ^ 2) * Real.sqrt (∑ j : V, W j ^ 2) := hb
      _ ≤ ‖J‖ * (3 * C * Real.sqrt Msq) * (Real.sqrt α₁ * Real.sqrt Msq) := by gcongr
      _ = 3 * C * Real.sqrt α₁ * ‖J‖ * (Real.sqrt Msq * Real.sqrt Msq) := by ring
      _ = 3 * C * Real.sqrt α₁ * ‖J‖ * Msq := by rw [Real.mul_self_sqrt hMsq]
  have h2 : (∑ i : V, ∑ j : V, X i * R i j) ≤ 2 * C * Real.sqrt α₂ * ‖J‖ ^ 2 * Msq := by
    have hpt : ∑ i : V, ∑ j : V, X i * R i j ≤
        (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, J i j ^ 2 * |X i| * |B j| := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have ha : X i * R i j ≤ |X i| * |R i j| := by rw [← abs_mul]; exact le_abs_self _
      have hb := mul_le_mul_of_nonneg_left (hR i j) (abs_nonneg (X i))
      rw [abs_of_nonneg (hB_nn j)]; linarith
    have hBrt : Real.sqrt (∑ j : V, B j ^ 2) ≤ Real.sqrt α₂ * Real.sqrt Msq := by
      rw [← Real.sqrt_mul hα₂]; exact Real.sqrt_le_sqrt hB_sq
    have hnn : 0 ≤ C * Real.sqrt α₂ * ‖J‖ ^ 2 * Msq := by positivity
    calc ∑ i : V, ∑ j : V, X i * R i j
        ≤ (1 / 2 : ℝ) * (‖J‖ ^ 2 * Real.sqrt (∑ i : V, X i ^ 2) * Real.sqrt (∑ j : V, B j ^ 2)) :=
          le_trans hpt (mul_le_mul_of_nonneg_left (sum_sq_matrix_entry_mul_le hJsymm X B)
            (by positivity))
      _ ≤ (1 / 2 : ℝ) * (‖J‖ ^ 2 * (3 * C * Real.sqrt Msq) * (Real.sqrt α₂ * Real.sqrt Msq)) := by
          gcongr
      _ = (3 / 2 : ℝ) * C * Real.sqrt α₂ * ‖J‖ ^ 2 * (Real.sqrt Msq * Real.sqrt Msq) := by ring
      _ = (3 / 2 : ℝ) * C * Real.sqrt α₂ * ‖J‖ ^ 2 * Msq := by rw [Real.mul_self_sqrt hMsq]
      _ ≤ 2 * C * Real.sqrt α₂ * ‖J‖ ^ 2 * Msq := by linarith
  linarith

private lemma pointwise_cavity_bound {V : Type*} [Fintype V] [DecidableEq V]
    {β C : ℝ} (hβ : 0 < β) (hC : 0 < C) {J : Matrix V V ℝ} (hJsymm : J.IsSymm) (h : ℝ)
    {f : V → Bool → ℝ → ℝ} {df d2f : V → ℝ} (hdf : ∀ i, 0 ≤ df i) (hd2f : ∀ i, 0 ≤ d2f i)
    (hf_bdd : ∀ i b y, |f i b y| ≤ C * (1 + |y|)) (hf_smooth : ∀ i b, ContDiff ℝ 2 (f i b))
    (hf_d1 : ∀ i b y, |deriv (f i b) y| ≤ df i)
    (hf_d2 : ∀ i b y, |deriv (deriv (f i b)) y| ≤ d2f i) (τ : V → Bool) :
    let X : V → ℝ := fun i ↦ f i (τ i) (localField J τ i) - condLocalExpect J β h f τ i
    let mCav : V → V → ℝ := fun i j ↦ localField J τ j - J j i * isingSpin (τ i)
    let Msq : ℝ := (Fintype.card V : ℝ) + (Fintype.card V : ℝ) * ‖J‖ ^ 2 +
      (∑ i : V, df i ^ 2) + ∑ i : V, d2f i ^ 2
    (∑ i : V, X i ^ 2) +
      (∑ i : V, ∑ j : V, X i * (f j (τ j) (localField J τ j) - f j (τ j) (mCav i j))) +
      (∑ i : V, ∑ j : V, X i * (condProfile β h (f j true) (f j false) (mCav i j) -
        condProfile β h (f j true) (f j false) (localField J τ j))) ≤
      (8 * C ^ 2 + 6 * C + 3 * C * Real.sqrt (8 + 4 * β ^ 2 * C ^ 2) +
        2 * C * Real.sqrt (12 + 12 * β ^ 2 + 72 * β ^ 4 * C ^ 2)) *
        (1 + ‖J‖ + ‖J‖ ^ 2) * Msq := by
  intro X mCav Msq
  set m : V → ℝ := fun i ↦ localField J τ i; set s : V → ℝ := fun i ↦ isingSpin (τ i)
  have hN : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hNJ : 0 ≤ (Fintype.card V : ℝ) * ‖J‖ ^ 2 := by positivity
  have hdf_nn : 0 ≤ ∑ i : V, df i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd2f_nn : 0 ≤ ∑ i : V, d2f i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hMsq : 0 ≤ Msq := by dsimp only [Msq]; linarith
  have hdf_le : ∑ i : V, df i ^ 2 ≤ Msq := by dsimp only [Msq]; linarith
  have hd2f_le : ∑ i : V, d2f i ^ 2 ≤ Msq := by dsimp only [Msq]; linarith
  have hone_m : ∑ i : V, (1 + |m i|) ^ 2 ≤ 2 * Msq := by
    calc ∑ i : V, (1 + |m i|) ^ 2
        ≤ ∑ i : V, (2 + 2 * m i ^ 2) := Finset.sum_le_sum fun i _ ↦ by
          have := sq_add_two_le 1 |m i|; rw [sq_abs] at this; linarith
      _ = 2 * (Fintype.card V : ℝ) + 2 * ∑ i : V, m i ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum]; ring
      _ ≤ 2 * Msq := by dsimp only [Msq]; linarith [sum_localField_sq_le J τ]
  have hX_abs : ∀ i : V, |X i| ≤ 2 * C * (1 + |m i|) := fun i ↦ by
    have hL : |condLocalExpect J β h f τ i| ≤ C * (1 + |m i|) := by
      rw [condLocalExpect_eq_sigmoid_combo]; set t := Real.tanh (β * m i + h)
      have ht := abs_le.mp (abs_tanh_le_one (β * m i + h))
      have hp : 0 ≤ (1 + t) / 2 := by linarith
      have hq : 0 ≤ (1 - t) / 2 := by linarith
      calc |((1 + t) / 2) * f i true (m i) + ((1 - t) / 2) * f i false (m i)|
          ≤ ((1 + t) / 2) * |f i true (m i)| + ((1 - t) / 2) * |f i false (m i)| := by
            have := abs_add_le (((1 + t) / 2) * f i true (m i)) (((1 - t) / 2) * f i false (m i))
            rwa [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq] at this
        _ ≤ ((1 + t) / 2) * (C * (1 + |m i|)) + ((1 - t) / 2) * (C * (1 + |m i|)) := by
            gcongr; · exact hf_bdd i true (m i)
            · exact hf_bdd i false (m i)
        _ = C * (1 + |m i|) := by ring
    linarith [abs_sub (f i (τ i) (m i)) (condLocalExpect J β h f τ i), hf_bdd i (τ i) (m i)]
  have hX_sq : ∑ i : V, X i ^ 2 ≤ 8 * C ^ 2 * Msq := by
    calc ∑ i : V, X i ^ 2
        ≤ ∑ i : V, (2 * C * (1 + |m i|)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hX_abs i) 2
      _ = 4 * C ^ 2 * ∑ i : V, (1 + |m i|) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ 8 * C ^ 2 * Msq := by
          linarith [mul_le_mul_of_nonneg_left hone_m (by positivity : 0 ≤ 4 * C ^ 2)]
  have hX_rt : Real.sqrt (∑ i : V, X i ^ 2) ≤ 3 * C * Real.sqrt Msq :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      rw [mul_pow, mul_pow, Real.sq_sqrt hMsq]; nlinarith [sq_nonneg C]⟩
  have hA : ∑ i : V, ∑ j : V, X i * (f j (τ j) (m j) - f j (τ j) (mCav i j)) ≤
      3 * C * ‖J‖ * Msq + 2 * C * ‖J‖ ^ 2 * Msq := by
    let R₁ : V → V → ℝ := fun i j ↦
      (f j (τ j) (m j) - f j (τ j) (mCav i j)) - J i j * s i * deriv (f j (τ j)) (m j)
    have hsp : (∑ i : V, ∑ j : V, X i * (f j (τ j) (m j) - f j (τ j) (mCav i j))) =
        (∑ i : V, ∑ j : V, J i j * (X i * s i) * deriv (f j (τ j)) (m j)) +
          ∑ i : V, ∑ j : V, X i * R₁ i j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [R₁]; ring
    rw [hsp]
    simpa only [Real.sqrt_one, mul_one] using
      bilinear_taylor_bound hC hJsymm τ X (fun j ↦ deriv (f j (τ j)) (m j)) d2f R₁ hMsq
        zero_le_one zero_le_one hd2f hX_rt
        (by simpa only [one_mul] using le_trans (Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_d1 j (τ j) (m j)) 2) hdf_le)
        (by simpa only [one_mul] using hd2f_le)
        (fun i j ↦ by
          obtain ⟨h1, h2⟩ := contDiff_two_hasDerivAt (hf_smooth j (τ j))
          have hΔ : mCav i j = m j + (-(J i j * s i)) := by
            simp only [mCav, m, s, hJsymm.apply j i]; ring
          have ht := taylor_second_order_bound h1 h2 (m j) (-(J i j * s i)) (d2f j)
            (fun z _ ↦ hf_d2 j (τ j) z)
          have hrew : R₁ i j = -(f j (τ j) (m j + (-(J i j * s i))) - f j (τ j) (m j) -
              (-(J i j * s i)) * deriv (f j (τ j)) (m j)) := by dsimp [R₁]; rw [hΔ]; ring
          have hΔsq : (-(J i j * s i)) ^ 2 = J i j ^ 2 := by
            rw [neg_sq, mul_pow, show s i ^ 2 = 1 from isingSpin_sq (τ i), mul_one]
          rw [hrew, abs_neg]; simpa only [hΔsq] using ht)
  have hB : ∑ i : V, ∑ j : V, X i * (condProfile β h (f j true) (f j false) (mCav i j) -
        condProfile β h (f j true) (f j false) (m j)) ≤
      3 * C * Real.sqrt (8 + 4 * β ^ 2 * C ^ 2) * ‖J‖ * Msq +
        2 * C * Real.sqrt (12 + 12 * β ^ 2 + 72 * β ^ 4 * C ^ 2) * ‖J‖ ^ 2 * Msq := by
    have hex : ∀ j : V, ∃ Φ' Φ'' : ℝ → ℝ,
        (∀ y, HasDerivAt (condProfile β h (f j true) (f j false)) (Φ' y) y) ∧
        (∀ y, HasDerivAt Φ' (Φ'' y) y) ∧
        (∀ y, |Φ' y| ≤ 2 * df j + β * C * (1 + |y|)) ∧
        (∀ y, |Φ'' y| ≤ 2 * d2f j + 2 * β * df j + 2 * β ^ 2 * C * (1 + |y|)) :=
      fun j ↦ condProfile_derivs_and_bounds hβ
        (fun y ↦ ⟨hf_bdd j true y, hf_bdd j false y⟩) (hf_smooth j true) (hf_smooth j false)
        (fun y ↦ ⟨hf_d1 j true y, hf_d1 j false y⟩) (fun y ↦ ⟨hf_d2 j true y, hf_d2 j false y⟩)
    choose Φ' Φ'' hΦ1 hΦ2 hΦ'b hΦ''b using hex
    let Kt : V → ℝ := fun j ↦ 2 * d2f j + 2 * β * df j + 2 * β ^ 2 * C * (1 + |m j| + ‖J‖)
    let R₂ : V → V → ℝ := fun i j ↦ (condProfile β h (f j true) (f j false) (mCav i j) -
      condProfile β h (f j true) (f j false) (m j)) - (-(J i j * s i)) * Φ' j (m j)
    have hsp : (∑ i : V, ∑ j : V, X i * (condProfile β h (f j true) (f j false) (mCav i j) -
          condProfile β h (f j true) (f j false) (m j))) =
        (∑ i : V, ∑ j : V, J i j * (X i * s i) * (-(Φ' j (m j)))) +
          ∑ i : V, ∑ j : V, X i * R₂ i j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [R₂]; ring
    rw [hsp]
    have hW_sq : ∑ j : V, (-(Φ' j (m j))) ^ 2 ≤ (8 + 4 * β ^ 2 * C ^ 2) * Msq := by
      calc ∑ j : V, (-(Φ' j (m j))) ^ 2
          ≤ ∑ j : V, (2 * df j + β * C * (1 + |m j|)) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [neg_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΦ'b j (m j)) 2
        _ ≤ ∑ j : V, (8 * df j ^ 2 + 2 * β ^ 2 * C ^ 2 * (1 + |m j|) ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ by
              have := sq_add_two_le (2 * df j) (β * C * (1 + |m j|)); linarith
        _ = 8 * (∑ j : V, df j ^ 2) + 2 * β ^ 2 * C ^ 2 * ∑ j : V, (1 + |m j|) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (8 + 4 * β ^ 2 * C ^ 2) * Msq := by
            linarith [mul_le_mul_of_nonneg_left hone_m (by positivity : 0 ≤ 2 * β ^ 2 * C ^ 2)]
    have hsum_1mJ : ∑ j : V, (1 + |m j| + ‖J‖) ^ 2 ≤ 6 * Msq := by
      calc ∑ j : V, (1 + |m j| + ‖J‖) ^ 2
          ≤ ∑ j : V, (3 + 3 * m j ^ 2 + 3 * ‖J‖ ^ 2) := Finset.sum_le_sum fun j _ ↦ by
            have := sq_add_three_le 1 |m j| ‖J‖; rw [sq_abs] at this; linarith
        _ = 3 * (Fintype.card V : ℝ) + 3 * (∑ j : V, m j ^ 2) +
              3 * (Fintype.card V : ℝ) * ‖J‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum]; ring
        _ ≤ 6 * Msq := by dsimp only [Msq]; linarith [sum_localField_sq_le J τ]
    have hKt_sq : ∑ j : V, Kt j ^ 2 ≤ (12 + 12 * β ^ 2 + 72 * β ^ 4 * C ^ 2) * Msq := by
      calc ∑ j : V, Kt j ^ 2
          ≤ ∑ j : V, (12 * d2f j ^ 2 + 12 * β ^ 2 * df j ^ 2 +
              12 * β ^ 4 * C ^ 2 * (1 + |m j| + ‖J‖) ^ 2) := Finset.sum_le_sum fun j _ ↦ by
            have := sq_add_three_le (2 * d2f j) (2 * β * df j) (2 * β ^ 2 * C * (1 + |m j| + ‖J‖))
            dsimp only [Kt]; linarith
        _ = 12 * (∑ j : V, d2f j ^ 2) + 12 * β ^ 2 * (∑ j : V, df j ^ 2) +
              12 * β ^ 4 * C ^ 2 * ∑ j : V, (1 + |m j| + ‖J‖) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              ← Finset.mul_sum]
        _ ≤ (12 + 12 * β ^ 2 + 72 * β ^ 4 * C ^ 2) * Msq := by
            linarith [mul_le_mul_of_nonneg_left hdf_le (by positivity : 0 ≤ 12 * β ^ 2),
              mul_le_mul_of_nonneg_left hsum_1mJ (by positivity : 0 ≤ 12 * β ^ 4 * C ^ 2)]
    exact bilinear_taylor_bound hC hJsymm τ X (fun j ↦ -(Φ' j (m j))) Kt R₂ hMsq (by positivity)
      (by positivity) (fun j ↦ by have := hd2f j; have := hdf j; dsimp [Kt]; positivity)
      hX_rt hW_sq hKt_sq (fun i j ↦ by
        have hΔ : mCav i j = m j + (-(J i j * s i)) := by
          simp only [mCav, m, s, hJsymm.apply j i]; ring
        have hJij : |J i j| ≤ ‖J‖ := abs_matrix_entry_le_norm hJsymm i j
        have hz : ∀ z ∈ Set.uIcc (m j) (m j + (-(J i j * s i))), |z| ≤ |m j| + ‖J‖ := fun z hz ↦ by
          have hend : |m j + (-(J i j * s i))| ≤ |m j| + ‖J‖ := by
            calc |m j + (-(J i j * s i))| ≤ |m j| + |-(J i j * s i)| := abs_add_le _ _
              _ = |m j| + |J i j| := by
                  rw [abs_neg, abs_mul, show |s i| = 1 from abs_isingSpin (τ i), mul_one]
              _ ≤ |m j| + ‖J‖ := by linarith
          exact abs_le.mpr ⟨le_trans (le_min (by linarith [neg_abs_le (m j), norm_nonneg J])
              (by linarith [(abs_le.mp hend).1])) hz.1,
            le_trans hz.2 (max_le (by linarith [le_abs_self (m j), norm_nonneg J])
              (abs_le.mp hend).2)⟩
        have ht := taylor_second_order_bound (hΦ1 j) (hΦ2 j) (m j) (-(J i j * s i)) (Kt j)
          (fun z hzm ↦ by
            have := hΦ''b j z; dsimp [Kt]
            nlinarith [mul_le_mul_of_nonneg_left (hz z hzm) (by positivity : 0 ≤ 2 * β ^ 2 * C)])
        have hΔsq : (-(J i j * s i)) ^ 2 = J i j ^ 2 := by
          rw [neg_sq, mul_pow, show s i ^ 2 = 1 from isingSpin_sq (τ i), mul_one]
        dsimp only [R₂]; rw [hΔ]; simpa only [hΔsq] using ht)
  have h0 : 0 ≤ ‖J‖ := norm_nonneg J
  have h1 : 0 ≤ 8 * C ^ 2 * Msq := by positivity
  have h2 : 0 ≤ (3 * C + 3 * C * Real.sqrt (8 + 4 * β ^ 2 * C ^ 2)) * Msq := by positivity
  have h3 : 0 ≤ (2 * C + 2 * C * Real.sqrt (12 + 12 * β ^ 2 + 72 * β ^ 4 * C ^ 2)) * Msq := by
    positivity
  have h4 : 0 ≤ C * (1 + ‖J‖ + ‖J‖ ^ 2) * Msq := by positivity
  nlinarith [sq_nonneg ‖J‖]

/-- **Lemma 2.1 (`lem:new-concent`)**: Cavity concentration bound for linear statistics of
$(\tau_i, m_i(\tau))_{i \in V}$ under the spin-glass Gibbs measure $P_{\beta, h}$. For any
$\beta > 0$ and $C > 0$, there exists a universal constant $K > 0$ depending only on $\beta$ and
$C$ (uniform in $V$, symmetric zero-diagonal $J$, $h \in \mathbb{R}$, and $C^2$ observables $f_i$)
such that
$$\Bigl\langle \Bigl(\sum_{i \in V} (f_i(\tau_i, m_i(\tau)) - L_i(\tau))\Bigr)^2 \Bigr\rangle
\le K (1 + \|J\| + \|J\|^2)\Bigl(|V| + |V|\|J\|^2 + \sum_{i \in V} \|\partial_y f_i\|_\infty^2 +
\sum_{i \in V} \|\partial_y^2 f_i\|_\infty^2\Bigr).$$ -/
theorem spinGlassExpect_sq_sum_sub_condLocalExpect_le {β C : ℝ} (hβ : 0 < β) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}
        (_hJsymm : J.IsSymm) (_hJdiag : ∀ k, J k k = 0) (h : ℝ)
        (f : V → Bool → ℝ → ℝ) (df d2f : V → ℝ),
        (∀ i, 0 ≤ df i) →
        (∀ i, 0 ≤ d2f i) →
        (∀ i b y, |f i b y| ≤ C * (1 + |y|)) →
        (∀ i b, ContDiff ℝ 2 (f i b)) →
        (∀ i b y, |deriv (f i b) y| ≤ df i) →
        (∀ i b y, |deriv (deriv (f i b)) y| ≤ d2f i) →
        spinGlassExpect J β h (fun τ ↦
            (∑ i : V, (f i (τ i) (localField J τ i) - condLocalExpect J β h f τ i)) ^ 2) ≤
          K * (1 + ‖J‖ + ‖J‖ ^ 2) *
            ((Fintype.card V : ℝ) + (Fintype.card V : ℝ) * ‖J‖ ^ 2 +
              (∑ i : V, df i ^ 2) + ∑ i : V, d2f i ^ 2) := by
  let K : ℝ := 8 * C ^ 2 + 6 * C + 3 * C * Real.sqrt (8 + 4 * β ^ 2 * C ^ 2) +
    2 * C * Real.sqrt (12 + 12 * β ^ 2 + 72 * β ^ 4 * C ^ 2)
  refine ⟨K, by dsimp only [K]; positivity, fun {V} _ _ {J} hJsymm hJdiag h f df d2f hdf hd2f
    hf_bdd hf_smooth hf_d1 hf_d2 ↦ ?_⟩
  let X : (V → Bool) → V → ℝ := fun τ i ↦
    f i (τ i) (localField J τ i) - condLocalExpect J β h f τ i
  let mCav : (V → Bool) → V → V → ℝ := fun τ i j ↦ localField J τ j - J j i * isingSpin (τ i)
  let A : V → V → (V → Bool) → ℝ := fun i j τ ↦
    X τ i * (f j (τ j) (localField J τ j) - f j (τ j) (mCav τ i j))
  let B : V → V → (V → Bool) → ℝ := fun i j τ ↦
    X τ i * (condProfile β h (f j true) (f j false) (mCav τ i j) -
      condProfile β h (f j true) (f j false) (localField J τ j))
  have hmCav_indep : ∀ i j τ b, mCav (Function.update τ i b) i j = mCav τ i j := fun i j τ b ↦ by
    simp only [mCav, localField_apply]
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ J j k * isingSpin (Function.update τ i b k))
        (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun k ↦ J j k * isingSpin (τ k)) (Finset.mem_univ i)]
    simp only [Function.update_self, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun k hk ↦ by
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hdecomp_ij : ∀ i j : V, i ≠ j →
      spinGlassExpect J β h (fun τ ↦ X τ i * X τ j) =
        spinGlassExpect J β h (A i j) + spinGlassExpect J β h (B i j) := fun i j hij ↦ by
    have horth := spinGlassExpect_sub_condLocalExpect_mul_eq_zero hJsymm hJdiag β h f i
      (g := fun τ ↦ f j (τ j) (mCav τ i j) - condProfile β h (f j true) (f j false) (mCav τ i j))
      (fun τ b ↦ by simp only [Function.update_of_ne hij.symm, hmCav_indep])
    have hpt : (fun τ ↦ X τ i * X τ j) = fun τ ↦ (A i j τ + B i j τ) +
        X τ i * (f j (τ j) (mCav τ i j) - condProfile β h (f j true) (f j false) (mCav τ i j)) :=
      funext fun τ ↦ by simp only [A, B, X, condLocalExpect_eq_condProfile]; ring
    rw [hpt, spinGlassExpect_add, horth, add_zero, spinGlassExpect_add]
  have htotal : spinGlassExpect J β h (fun τ ↦ (∑ i : V, X τ i) ^ 2) =
      spinGlassExpect J β h (fun τ ↦
        (∑ i : V, X τ i ^ 2) + (∑ i : V, ∑ j : V, A i j τ) + ∑ i : V, ∑ j : V, B i j τ) := by
    have hsq : (fun τ ↦ (∑ i : V, X τ i) ^ 2) = fun τ ↦
        ∑ i : V, (X τ i ^ 2 + ∑ j ∈ Finset.univ.erase i, X τ i * X τ j) := funext fun τ ↦ by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
    have hoff : (∑ i : V, ∑ j ∈ Finset.univ.erase i, spinGlassExpect J β h (fun τ ↦ X τ i * X τ j))
        = (∑ i : V, ∑ j : V, spinGlassExpect J β h (A i j)) +
            ∑ i : V, ∑ j : V, spinGlassExpect J β h (B i j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag0 : spinGlassExpect J β h (A i i) + spinGlassExpect J β h (B i i) = 0 := by
        have hm : ∀ τ, mCav τ i i = localField J τ i := fun τ ↦ by simp [mCav, hJdiag i]
        simp [A, B, hm, spinGlassExpect_eq_sum]
      rw [hdiag0, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ hdecomp_ij i j (Finset.ne_of_mem_erase hj).symm
    calc spinGlassExpect J β h (fun τ ↦ (∑ i : V, X τ i) ^ 2)
        = ∑ i : V, (spinGlassExpect J β h (fun τ ↦ X τ i ^ 2) +
            ∑ j ∈ Finset.univ.erase i, spinGlassExpect J β h (fun τ ↦ X τ i * X τ j)) := by
          rw [hsq, spinGlassExpect_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [spinGlassExpect_add, spinGlassExpect_sum]
      _ = (∑ i : V, spinGlassExpect J β h (fun τ ↦ X τ i ^ 2)) +
            (∑ i : V, ∑ j : V, spinGlassExpect J β h (A i j)) +
            (∑ i : V, ∑ j : V, spinGlassExpect J β h (B i j)) := by
          rw [Finset.sum_add_distrib, hoff, add_assoc]
      _ = spinGlassExpect J β h (fun τ ↦
            (∑ i : V, X τ i ^ 2) + (∑ i : V, ∑ j : V, A i j τ) + ∑ i : V, ∑ j : V, B i j τ) := by
          rw [spinGlassExpect_add, spinGlassExpect_add, spinGlassExpect_sum, spinGlassExpect_sum,
            spinGlassExpect_sum]
          simp_rw [spinGlassExpect_sum]
  rw [htotal]
  exact spinGlassExpect_le_const J β h fun τ ↦
    pointwise_cavity_bound hβ hC hJsymm h hdf hd2f hf_bdd hf_smooth hf_d1 hf_d2 τ

end Lemma21

/-! ### 5. Corollary 2.2: Second-Moment and $O_p(\sqrt{N})$ Bounds for Score Functions -/

section Corollary22

/-- **Corollary 2.2 (`cor:conc_score`, external-field score)**: For any $\beta > 0$ and $M_J \ge 0$,
there exists $C > 0$ depending only on $\beta$ and $M_J$ such that for every finite vertex type $V$,
symmetric zero-diagonal coupling $J$ with $\|J\| \le M_J$, and every $h \in \mathbb{R}$,
$\langle Q(\beta, h \mid \tau)^2 \rangle_{\beta, h} \le C |V|$. -/
theorem spinGlassExpect_scoreField_sq_le {β M_J : ℝ} (hβ : 0 < β) (hM : 0 ≤ M_J) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}
        (_hJsymm : J.IsSymm) (_hJdiag : ∀ k, J k k = 0) (_hJnorm : ‖J‖ ≤ M_J) (h : ℝ),
        spinGlassExpect J β h (fun τ ↦ scoreField J τ β h ^ 2) ≤ C * (Fintype.card V : ℝ) := by
  obtain ⟨K, hK_pos, hlem⟩ := spinGlassExpect_sq_sum_sub_condLocalExpect_le hβ zero_lt_one
  refine ⟨K * (1 + M_J + M_J ^ 2) * (1 + M_J ^ 2), by positivity,
    fun {V} _ _ {J} hJsymm hJdiag hJnorm h ↦ ?_⟩
  let f : V → Bool → ℝ → ℝ := fun _ b _ ↦ isingSpin b
  have hQ : ∀ τ : V → Bool, scoreField J τ β h =
      ∑ i : V, (f i (τ i) (localField J τ i) - condLocalExpect J β h f τ i) := fun τ ↦ by
    rw [scoreField_def]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [condLocalExpect_eq_sigmoid_combo]; simp only [f, isingSpin_true, isingSpin_false]; ring
  simp_rw [hQ]
  have h1 := hlem hJsymm hJdiag h f (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ b y ↦ by simp only [f, abs_isingSpin, one_mul]; linarith [abs_nonneg y])
    (fun _ _ ↦ contDiff_const) (fun _ _ _ ↦ by simp [f]) (fun _ _ _ ↦ by simp [f])
  have hJsq : ‖J‖ ^ 2 ≤ M_J ^ 2 := pow_le_pow_left₀ (norm_nonneg J) hJnorm 2
  have hfac2 : (Fintype.card V : ℝ) + (Fintype.card V : ℝ) * ‖J‖ ^ 2 +
      (∑ _ : V, (0 : ℝ) ^ 2) + ∑ _ : V, (0 : ℝ) ^ 2 ≤ (1 + M_J ^ 2) * (Fintype.card V : ℝ) := by
    simp only [zero_pow two_ne_zero, Finset.sum_const_zero, add_zero]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  calc spinGlassExpect J β h (fun τ ↦ (∑ i : V, (f i (τ i) (localField J τ i) -
          condLocalExpect J β h f τ i)) ^ 2)
      ≤ K * (1 + ‖J‖ + ‖J‖ ^ 2) * ((Fintype.card V : ℝ) + (Fintype.card V : ℝ) * ‖J‖ ^ 2 +
          (∑ _ : V, (0 : ℝ) ^ 2) + ∑ _ : V, (0 : ℝ) ^ 2) := h1
    _ ≤ K * (1 + M_J + M_J ^ 2) * ((1 + M_J ^ 2) * (Fintype.card V : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hK_pos.le) hfac2
          (by positivity) (by positivity)
    _ = K * (1 + M_J + M_J ^ 2) * (1 + M_J ^ 2) * (Fintype.card V : ℝ) := by ring

/-- **Corollary 2.2 (`cor:conc_score`, inverse-temperature score)**: For any $\beta > 0$ and
$M_J \ge 0$, there exists $C > 0$ depending only on $\beta$ and $M_J$ such that for every finite
vertex type $V$, symmetric zero-diagonal coupling $J$ with $\|J\| \le M_J$, and every
$h \in \mathbb{R}$, $\langle S(\beta, h \mid \tau)^2 \rangle_{\beta, h} \le C |V|$. -/
theorem spinGlassExpect_scoreBeta_sq_le {β M_J : ℝ} (hβ : 0 < β) (hM : 0 ≤ M_J) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}
        (_hJsymm : J.IsSymm) (_hJdiag : ∀ k, J k k = 0) (_hJnorm : ‖J‖ ≤ M_J) (h : ℝ),
        spinGlassExpect J β h (fun τ ↦ scoreBeta J τ β h ^ 2) ≤ C * (Fintype.card V : ℝ) := by
  obtain ⟨K, hK_pos, hlem⟩ := spinGlassExpect_sq_sum_sub_condLocalExpect_le hβ zero_lt_one
  refine ⟨K * (1 + M_J + M_J ^ 2) * (2 + M_J ^ 2), by positivity,
    fun {V} _ _ {J} hJsymm hJdiag hJnorm h ↦ ?_⟩
  let f : V → Bool → ℝ → ℝ := fun _ b y ↦ isingSpin b * y
  have hS : ∀ τ : V → Bool, scoreBeta J τ β h =
      ∑ i : V, (f i (τ i) (localField J τ i) - condLocalExpect J β h f τ i) := fun τ ↦ by
    rw [scoreBeta_def]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [condLocalExpect_eq_sigmoid_combo]; simp only [f, isingSpin_true, isingSpin_false]; ring
  simp_rw [hS]
  have hd1 : ∀ (i : V) (b : Bool), deriv (f i b) = fun _ ↦ isingSpin b := fun i b ↦
    funext fun y ↦ (by simpa using (hasDerivAt_id y).const_mul (isingSpin b) :
      HasDerivAt (f i b) (isingSpin b) y).deriv
  have h1 := hlem hJsymm hJdiag h f (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    (fun _ b y ↦ by simp only [f, abs_mul, abs_isingSpin, one_mul]; linarith)
    (fun _ _ ↦ contDiff_const.mul contDiff_id)
    (fun i b _ ↦ by rw [hd1 i b, abs_isingSpin]) (fun i b _ ↦ by rw [hd1 i b]; simp)
  have hJsq : ‖J‖ ^ 2 ≤ M_J ^ 2 := pow_le_pow_left₀ (norm_nonneg J) hJnorm 2
  have hfac2 : (Fintype.card V : ℝ) + (Fintype.card V : ℝ) * ‖J‖ ^ 2 +
      (∑ _ : V, (1 : ℝ) ^ 2) + ∑ _ : V, (0 : ℝ) ^ 2 ≤ (2 + M_J ^ 2) * (Fintype.card V : ℝ) := by
    simp only [one_pow, zero_pow two_ne_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, mul_zero, add_zero]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  calc spinGlassExpect J β h (fun τ ↦ (∑ i : V, (f i (τ i) (localField J τ i) -
          condLocalExpect J β h f τ i)) ^ 2)
      ≤ K * (1 + ‖J‖ + ‖J‖ ^ 2) * ((Fintype.card V : ℝ) + (Fintype.card V : ℝ) * ‖J‖ ^ 2 +
          (∑ _ : V, (1 : ℝ) ^ 2) + ∑ _ : V, (0 : ℝ) ^ 2) := h1
    _ ≤ K * (1 + M_J + M_J ^ 2) * ((2 + M_J ^ 2) * (Fintype.card V : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hK_pos.le) hfac2
          (by positivity) (by positivity)
    _ = K * (1 + M_J + M_J ^ 2) * (2 + M_J ^ 2) * (Fintype.card V : ℝ) := by ring

private lemma isTightRatio_of_second_moment_le {ι : Type*} {l : Filter ι} {V : ι → Type*}
    [∀ n, Fintype (V n)] {J : ∀ n, Matrix (V n) (V n) ℝ} {β h : ℝ} {X : ∀ n, (V n → Bool) → ℝ}
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hzero : ∀ n, IsEmpty (V n) → ∀ τ, X n τ = 0)
    (hmom : ∀ᶠ n in l,
      spinGlassExpect (J n) β h (fun τ ↦ X n τ ^ 2) ≤ C₀ * (Fintype.card (V n) : ℝ)) :
    IsTightRatio (fun n ↦ spinGlassGibbsMeasure (J n) β h) l
      (fun n τ ↦ |X n τ|) (fun n _ ↦ Real.sqrt (Fintype.card (V n) : ℝ)) := by
  refine isTightRatio_of_tail_le (Filter.Eventually.of_forall fun _ _ ↦ abs_nonneg _) fun ε hε ↦ ?_
  let M : ℝ := Real.sqrt (C₀ / ε) + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  refine ⟨M, hM_pos.le, hmom.mono fun n hn ↦ ⟨(MeasurableSet.of_discrete).nullMeasurableSet, ?_⟩⟩
  rcases isEmpty_or_nonempty (V n) with hE | hNE
  · have hempty : {τ : V n → Bool | M * Real.sqrt (Fintype.card (V n) : ℝ) < |X n τ|} = ∅ := by
      ext τ; simp [hzero n hE τ, Fintype.card_eq_zero]
    rw [hempty, measureReal_empty]; exact hε.le
  · set N : ℝ := (Fintype.card (V n) : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    set A : Set (V n → Bool) := {τ | M * Real.sqrt N < |X n τ|}
    have hmarkov : (M ^ 2 * N) * (spinGlassGibbsMeasure (J n) β h).real A ≤
        spinGlassExpect (J n) β h (fun τ ↦ X n τ ^ 2) := by
      rw [spinGlassExpect_eq_integral]
      calc (M ^ 2 * N) * (spinGlassGibbsMeasure (J n) β h).real A
          = ∫ _ in A, (M ^ 2 * N) ∂spinGlassGibbsMeasure (J n) β h := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ τ in A, X n τ ^ 2 ∂spinGlassGibbsMeasure (J n) β h :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
              Integrable.of_finite.integrableOn MeasurableSet.of_discrete fun τ hτ ↦ by
                have hlt : M * Real.sqrt N < |X n τ| := hτ
                have hsq := pow_le_pow_left₀ (by positivity) hlt.le 2
                rwa [mul_pow, Real.sq_sqrt hN_pos.le, sq_abs] at hsq
        _ ≤ ∫ τ, X n τ ^ 2 ∂spinGlassGibbsMeasure (J n) β h :=
            setIntegral_le_integral Integrable.of_finite
              (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hMsq : C₀ / ε < M ^ 2 := by
      have h2 := pow_lt_pow_left₀ (by dsimp only [M]; linarith : Real.sqrt (C₀ / ε) < M)
        (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hprob : (spinGlassGibbsMeasure (J n) β h).real A ≤ C₀ / M ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hM_pos)]
      exact le_of_mul_le_mul_right (by linarith [le_trans hmarkov hn]) hN_pos
    have hdiv : C₀ / M ^ 2 ≤ ε := by
      rw [div_le_iff₀ (sq_pos_of_pos hM_pos)]; linarith [(div_lt_iff₀ hε).mp hMsq]
    exact le_trans hprob hdiv

/-- Sequential $O_p(\sqrt{N})$ concentration for the external-field score $Q(\beta, h \mid \tau)$
whenever $\|J_n\| = O(1)$ along a filter `l`. -/
theorem isTightRatio_abs_scoreField_sqrt {ι : Type*} {l : Filter ι} {V : ι → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    {J : ∀ n, Matrix (V n) (V n) ℝ} {β h : ℝ} (hβ : 0 < β)
    (hJsymm : ∀ᶠ n in l, (J n).IsSymm) (hJdiag : ∀ᶠ n in l, ∀ k, J n k k = 0)
    (hJnorm : ∃ M : ℝ, ∀ᶠ n in l, ‖J n‖ ≤ M) :
    IsTightRatio (fun n ↦ spinGlassGibbsMeasure (J n) β h) l
      (fun n τ ↦ |scoreField (J n) τ β h|) (fun n _ ↦ Real.sqrt (Fintype.card (V n) : ℝ)) := by
  obtain ⟨M, hM_ev⟩ := hJnorm
  obtain ⟨C₀, hC₀_pos, hbound⟩ := spinGlassExpect_scoreField_sq_le hβ (le_max_right M 0)
  refine isTightRatio_of_second_moment_le hC₀_pos
    (fun n hE τ ↦ by rw [scoreField_def]; exact Finset.sum_eq_zero fun i _ ↦ hE.elim i) ?_
  filter_upwards [hJsymm, hJdiag, hM_ev] with n hsymm hdiag hnorm
  exact hbound hsymm hdiag (le_trans hnorm (le_max_left M 0)) h

/-- Sequential $O_p(\sqrt{N})$ concentration for the inverse-temperature score
$S(\beta, h \mid \tau)$ whenever $\|J_n\| = O(1)$ along a filter `l`. -/
theorem isTightRatio_abs_scoreBeta_sqrt {ι : Type*} {l : Filter ι} {V : ι → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    {J : ∀ n, Matrix (V n) (V n) ℝ} {β h : ℝ} (hβ : 0 < β)
    (hJsymm : ∀ᶠ n in l, (J n).IsSymm) (hJdiag : ∀ᶠ n in l, ∀ k, J n k k = 0)
    (hJnorm : ∃ M : ℝ, ∀ᶠ n in l, ‖J n‖ ≤ M) :
    IsTightRatio (fun n ↦ spinGlassGibbsMeasure (J n) β h) l
      (fun n τ ↦ |scoreBeta (J n) τ β h|) (fun n _ ↦ Real.sqrt (Fintype.card (V n) : ℝ)) := by
  obtain ⟨M, hM_ev⟩ := hJnorm
  obtain ⟨C₀, hC₀_pos, hbound⟩ := spinGlassExpect_scoreBeta_sq_le hβ (le_max_right M 0)
  refine isTightRatio_of_second_moment_le hC₀_pos
    (fun n hE τ ↦ by rw [scoreBeta_def]; exact Finset.sum_eq_zero fun i _ ↦ hE.elim i) ?_
  filter_upwards [hJsymm, hJdiag, hM_ev] with n hsymm hdiag hnorm
  exact hbound hsymm hdiag (le_trans hnorm (le_max_left M 0)) h

end Corollary22

end Papers.arxiv_2406_10760
