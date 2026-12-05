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

public import Papers.arxiv_2412_01051.ProjectionAndAlignment
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Strongly Convex Unrolling Convergence and Source-Errata Witnesses for PDQP-Net

Spectral strong-convexity and smoothness contraction bounds, linear convergence and
$\mathcal{O}(\log(1 / \varepsilon))$ neuron and parameter complexity for unmodified single-loop
1-channel `PDQPNet` on strongly convex box-constrained QPs, and concrete two-variable witnesses
documenting source discrepancies in `arXiv:2412.01051v1`, proved under standard Lean axioms.

## Main declarations

- Spectral strong-convexity and Polyak/Nesterov gradient contraction: `QPInstance.IsSpecBounded`,
  `QPInstance.isSpecBounded_def`, `QPInstance.isSpecBounded_iff`, `QPInstance.IsSpecBounded.posDef`,
  `QPInstance.IsSpecBounded.isConvex`, `inner_mulVec_sq_le_of_isSymm`, `norm_sub_smul_mulVec_le`.
- Unmodified single-loop `PDQPNet 1 1 K` convergence and $\mathcal{O}(\log(1/\varepsilon))$
  complexity: `constPDQPSchedule`, `existsUnique_isPrimalOptimal_of_isSpecBounded`,
  `reluBoxProj_sub_smul_grad_eq_self_of_isPrimalOptimal`,
  `norm_pdqpIterFrom_x_sub_le_of_isSpecBounded`, `pdqpIterFrom_y_const_of_tau_zero`,
  `pdqpAlignedNet_predict_linear_convergence_of_isSpecBounded`, `boxPDQPNetDepth`,
  `pdqpAlignedNet_boxPDQPNetDepth_le_eps`, `boxPDQPNetDepth_le_linear_log`,
  `pdqpAlignedNet_neuronCount_isBigO_log`, `pdqpAlignedNet_paramCount_isBigO_log`.
- Source-errata witnesses: `literalAppendixBSchedule`, `anisotropicBoxQP_fin2_nonvacuous`,
  `exists_literalAppendixB_xBar_escape_fin2`,
  `not_tendsto_literalAppendixB_eqQP_fin2`, `exists_literal_step_count_counterexample`,
  `sharp_step_count_le_eps`.

## Source correspondence

From `iclr2025_conference.tex`:
- Section 3.1 (`\label{prop:con}`, Remark 3.1) and Appendix B (line 1274):
  `QPInstance.IsSpecBounded`, `constPDQPSchedule`,
  `pdqpAlignedNet_predict_linear_convergence_of_isSpecBounded`, `boxPDQPNetDepth`,
  `pdqpAlignedNet_neuronCount_isBigO_log`, and `pdqpAlignedNet_paramCount_isBigO_log`.
- Appendix B (lines 1308, 1356, 1370): `literalAppendixBSchedule` and the source-errata witness
  theorems below.

## Formalization Notes

1. Line 1308 writes $\beta_k = (k + 2)/2 > 1$ (`literalAppendixBSchedule`), under which the
   averaged momentum iterate $\bar{x}^2$ can leave the primal box $[0, 1]^2$ even on a strictly
   convex box-constrained QP (`exists_literalAppendixB_xBar_escape_fin2`).
2. Lines 1308 and 1356 transcribe the inner-loop schedule from a restarted PDHG algorithm without
   restarts; at $K = 1$ on the strictly convex equality-constrained instance
   `QPInstance.mkEqQP 1 1 !₂[1, 0] 0`, the un-restarted single-loop trajectory remains $\le 0$ in
   coordinate $0$ for all $k \ge 13$ rather than converging to $(x^*, y^*) = (!₂[1, 0], !₂[1, 0])$
   (`not_tendsto_literalAppendixB_eqQP_fin2`).
3. Line 1370 writes $k(\varepsilon) = \lfloor \frac{1}{C} \log_\rho \varepsilon \rfloor + 1$ for
   $C \rho^k \le \varepsilon$, omitting the prefactor $C$ inside the logarithm and placing $1/C$
   outside (`exists_literal_step_count_counterexample`, `sharp_step_count_le_eps`).
-/

public section

namespace Papers.arxiv_2412_01051

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### 1. Spectral Strong-Convexity and Gradient Contraction -/

section SpectralStrongConvexity

/-- Spectral strong-convexity and smoothness bounds $\mu \|v\|^2 \le v^\top Q v \le L \|v\|^2$
with $0 < \mu \le L$ and symmetric $Q$. -/
def QPInstance.IsSpecBounded {n m : ℕ} (M : QPInstance n m) (μ L : ℝ) : Prop :=
  0 < μ ∧ μ ≤ L ∧ M.Q.IsSymm ∧
    ∀ v : EuclideanSpace ℝ (Fin n),
      μ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (M.Q *ᵥ v.ofLp) ∧ v.ofLp ⬝ᵥ (M.Q *ᵥ v.ofLp) ≤ L * ‖v‖ ^ 2

theorem QPInstance.isSpecBounded_def {n m : ℕ} (M : QPInstance n m) (μ L : ℝ) :
    M.IsSpecBounded μ L = (0 < μ ∧ μ ≤ L ∧ M.Q.IsSymm ∧
      ∀ v : EuclideanSpace ℝ (Fin n),
        μ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (M.Q *ᵥ v.ofLp) ∧
          v.ofLp ⬝ᵥ (M.Q *ᵥ v.ofLp) ≤ L * ‖v‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem QPInstance.isSpecBounded_iff {n m : ℕ} {M : QPInstance n m} {μ L : ℝ} :
    M.IsSpecBounded μ L ↔ (0 < μ ∧ μ ≤ L ∧ M.Q.IsSymm ∧
      ∀ v : EuclideanSpace ℝ (Fin n),
        μ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (M.Q *ᵥ v.ofLp) ∧
          v.ofLp ⬝ᵥ (M.Q *ᵥ v.ofLp) ≤ L * ‖v‖ ^ 2) := by
  rfl

private lemma euclidean_norm_sq_eq_dot {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma inner_symm_mulVec {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (u v : Fin n → ℝ) : u ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ (H *ᵥ u) := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hH.eq, dotProduct_comm]

/-- Positive definiteness of $Q$ under `QPInstance.IsSpecBounded`. -/
theorem QPInstance.IsSpecBounded.posDef {n m : ℕ} {M : QPInstance n m} {μ L : ℝ}
    (h : M.IsSpecBounded μ L) : M.Q.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    simpa [Matrix.conjTranspose] using congr_fun (congr_fun h.2.2.1.eq i) j
  · let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hw : w ≠ 0 := fun h0 ↦ hv (congr_arg WithLp.ofLp h0)
    have hw_pos : 0 < μ * ‖w‖ ^ 2 := mul_pos h.1 (sq_pos_of_pos (norm_pos_iff.mpr hw))
    have hq := (h.2.2.2 w).1
    simpa [w, star_trivial] using lt_of_lt_of_le hw_pos hq

/-- Convexity of a well-formed spectrally bounded QP instance. -/
theorem QPInstance.IsSpecBounded.isConvex {n m : ℕ} {M : QPInstance n m} {μ L : ℝ}
    (h : M.IsSpecBounded μ L) (hwf : M.IsWellFormed) : M.IsConvex :=
  QPInstance.isConvex_iff.mpr ⟨h.posDef.posSemidef, hwf⟩

/-- Elementary cocoercivity inequality $\|Hv\|^2 \le B (v^\top H v)$ for a symmetric positive
semidefinite matrix $H$ bounded above by $B \ge 0$. -/
theorem inner_mulVec_sq_le_of_isSymm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ v : EuclideanSpace ℝ (Fin n),
      0 ≤ v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) ∧ v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) ≤ B * ‖v‖ ^ 2)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (H *ᵥ v.ofLp)‖ ^ 2 ≤ B * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)) := by
  let hv : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (H *ᵥ v.ofLp)
  have hnorm_hv : ‖hv‖ ^ 2 = (H *ᵥ v.ofLp) ⬝ᵥ (H *ᵥ v.ofLp) := euclidean_norm_sq_eq_dot hv
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · have h_zero : ∀ t : ℝ, 0 ≤ v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) + 2 * t * ‖hv‖ ^ 2 +
        t ^ 2 * ((H *ᵥ v.ofLp) ⬝ᵥ (H *ᵥ (H *ᵥ v.ofLp))) := by
      intro t
      have ht := (hbound (v + t • hv)).1
      have hsym : v.ofLp ⬝ᵥ (H *ᵥ (H *ᵥ v.ofLp)) = (H *ᵥ v.ofLp) ⬝ᵥ (H *ᵥ v.ofLp) :=
        inner_symm_mulVec hH v.ofLp (H *ᵥ v.ofLp)
      have hexp : (v + t • hv).ofLp ⬝ᵥ (H *ᵥ (v + t • hv).ofLp) =
          v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) + 2 * t * ‖hv‖ ^ 2 +
            t ^ 2 * ((H *ᵥ v.ofLp) ⬝ᵥ (H *ᵥ (H *ᵥ v.ofLp))) := by
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
          dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, hnorm_hv, hv]
        rw [hsym]
        ring
      linarith
    have hv0 : v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) = 0 := by
      linarith [(hbound v).1, (hbound v).2]
    have h_quad : ∀ t : ℝ, 0 ≤ 2 * t * ‖hv‖ ^ 2 +
        t ^ 2 * ((H *ᵥ v.ofLp) ⬝ᵥ (H *ᵥ (H *ᵥ v.ofLp))) := by
      intro t; linarith [h_zero t, hv0]
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ‖hv‖ ^ 2 := by linarith
    let a := (H *ᵥ v.ofLp) ⬝ᵥ (H *ᵥ (H *ᵥ v.ofLp))
    have ha : 0 ≤ a := (hbound hv).1
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · have hneg1 := h_quad (-1)
      have ha0' : (H *ᵥ v.ofLp) ⬝ᵥ (H *ᵥ (H *ᵥ v.ofLp)) = 0 := ha0.symm
      rw [ha0'] at hneg1
      linarith
    · have hspec := h_quad (-(‖hv‖ ^ 2 / a))
      have hcalc : 2 * (-(‖hv‖ ^ 2 / a)) * ‖hv‖ ^ 2 +
          (-(‖hv‖ ^ 2 / a)) ^ 2 * a = -(‖hv‖ ^ 2) ^ 2 / a := by
        field_simp [ne_of_gt hapos]; ring
      change 0 ≤ 2 * (-(‖hv‖ ^ 2 / a)) * ‖hv‖ ^ 2 + (-(‖hv‖ ^ 2 / a)) ^ 2 * a at hspec
      rw [hcalc] at hspec
      have hneg : -(‖hv‖ ^ 2) ^ 2 / a < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hpos)) hapos
      linarith
  · let w : EuclideanSpace ℝ (Fin n) := v - (1 / B) • hv
    have hw := (hbound w).2
    have hw_norm : B * ‖w‖ ^ 2 =
        B * (v.ofLp ⬝ᵥ v.ofLp) - 2 * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)) +
          (1 / B) * ((H *ᵥ v.ofLp) ⬝ᵥ (H *ᵥ v.ofLp)) := by
      rw [euclidean_norm_sq_eq_dot w]
      simp only [w, hv, WithLp.ofLp_sub, WithLp.ofLp_smul, dotProduct_sub, sub_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul]
      field_simp [ne_of_gt hBpos]
      rw [dotProduct_comm (H *ᵥ v.ofLp) v.ofLp]
      ring
    have hw_quad : w.ofLp ⬝ᵥ (H *ᵥ w.ofLp) =
        v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) - (2 / B) * ((H *ᵥ v.ofLp) ⬝ᵥ (H *ᵥ v.ofLp)) +
          (1 / B ^ 2) * ((H *ᵥ v.ofLp) ⬝ᵥ (H *ᵥ (H *ᵥ v.ofLp))) := by
      simp only [w, hv, WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
        dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      have hsym : v.ofLp ⬝ᵥ (H *ᵥ (H *ᵥ v.ofLp)) = (H *ᵥ v.ofLp) ⬝ᵥ (H *ᵥ v.ofLp) :=
        inner_symm_mulVec hH v.ofLp (H *ᵥ v.ofLp)
      field_simp [ne_of_gt hBpos]
      rw [hsym]
      ring
    have hhv_le : (H *ᵥ v.ofLp) ⬝ᵥ (H *ᵥ (H *ᵥ v.ofLp)) ≤ B * ‖hv‖ ^ 2 := (hbound hv).2
    have hq_nonneg : 0 ≤ w.ofLp ⬝ᵥ (H *ᵥ w.ofLp) := (hbound w).1
    rw [hw_quad] at hq_nonneg
    have hmul := mul_nonneg (sq_nonneg B) hq_nonneg
    have hdiv : B ^ 2 * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) -
        (2 / B) * ((H *ᵥ v.ofLp) ⬝ᵥ (H *ᵥ v.ofLp)) +
        (1 / B ^ 2) * ((H *ᵥ v.ofLp) ⬝ᵥ (H *ᵥ (H *ᵥ v.ofLp)))) =
        B ^ 2 * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)) - 2 * B * ‖hv‖ ^ 2 +
          (H *ᵥ v.ofLp) ⬝ᵥ (H *ᵥ (H *ᵥ v.ofLp)) := by
      rw [hnorm_hv]
      field_simp [ne_of_gt hBpos]
    rw [hdiv] at hmul
    have hfin2 : B * ‖hv‖ ^ 2 ≤ B * (B * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp))) := by linarith
    nlinarith [hBpos]

/-- Exact Polyak/Nesterov linear contraction bound for $I - \frac{2}{\mu + L} Q$ under
`QPInstance.IsSpecBounded`. -/
theorem norm_sub_smul_mulVec_le {n m : ℕ} {M : QPInstance n m} {μ L : ℝ}
    (h : M.IsSpecBounded μ L) (v : EuclideanSpace ℝ (Fin n)) :
    ‖v - (2 / (μ + L)) • WithLp.toLp 2 (M.Q *ᵥ v.ofLp)‖ ≤ ((L - μ) / (L + μ)) * ‖v‖ := by
  let H : Matrix (Fin n) (Fin n) ℝ := M.Q - μ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hH_symm : H.IsSymm := by
    ext i j
    simp only [H, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, h.2.2.1.apply i j]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hH_bound : ∀ u : EuclideanSpace ℝ (Fin n),
      0 ≤ u.ofLp ⬝ᵥ (H *ᵥ u.ofLp) ∧ u.ofLp ⬝ᵥ (H *ᵥ u.ofLp) ≤ (L - μ) * ‖u‖ ^ 2 := by
    intro u
    have hu := h.2.2.2 u
    have hquad : u.ofLp ⬝ᵥ (H *ᵥ u.ofLp) = u.ofLp ⬝ᵥ (M.Q *ᵥ u.ofLp) - μ * ‖u‖ ^ 2 := by
      simp only [H, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, euclidean_norm_sq_eq_dot]
    rw [hquad]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcoc := inner_mulVec_sq_le_of_isSymm hH_symm (sub_nonneg.mpr h.2.1) hH_bound v
  have hcoc_exp : ‖WithLp.toLp 2 (M.Q *ᵥ v.ofLp)‖ ^ 2 ≤
      (μ + L) * (v.ofLp ⬝ᵥ (M.Q *ᵥ v.ofLp)) - μ * L * ‖v‖ ^ 2 := by
    have h1 : ‖WithLp.toLp 2 (H *ᵥ v.ofLp)‖ ^ 2 =
        ‖WithLp.toLp 2 (M.Q *ᵥ v.ofLp)‖ ^ 2 -
          2 * μ * (v.ofLp ⬝ᵥ (M.Q *ᵥ v.ofLp)) + μ ^ 2 * ‖v‖ ^ 2 := by
      rw [euclidean_norm_sq_eq_dot, euclidean_norm_sq_eq_dot, euclidean_norm_sq_eq_dot]
      simp only [H, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [dotProduct_comm (M.Q *ᵥ v.ofLp) v.ofLp]
      ring
    have h2 : v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (M.Q *ᵥ v.ofLp) - μ * ‖v‖ ^ 2 := by
      simp only [H, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, euclidean_norm_sq_eq_dot]
    rw [h1, h2] at hcoc
    linarith
  have hsum_pos : 0 < μ + L := by linarith [h.1, h.2.1]
  have hLsum_pos : 0 < L + μ := by linarith [h.1, h.2.1]
  let η : ℝ := 2 / (μ + L)
  have hsq : ‖v - η • WithLp.toLp 2 (M.Q *ᵥ v.ofLp)‖ ^ 2 ≤
      (((L - μ) / (L + μ)) * ‖v‖) ^ 2 := by
    rw [euclidean_norm_sq_eq_dot]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (M.Q *ᵥ v.ofLp) v.ofLp]
    have hqv_sq : (M.Q *ᵥ v.ofLp) ⬝ᵥ (M.Q *ᵥ v.ofLp) = ‖WithLp.toLp 2 (M.Q *ᵥ v.ofLp)‖ ^ 2 :=
      (euclidean_norm_sq_eq_dot (WithLp.toLp 2 (M.Q *ᵥ v.ofLp))).symm
    have hv_sq : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := (euclidean_norm_sq_eq_dot v).symm
    rw [hqv_sq, hv_sq]
    have h_diff : ‖v‖ ^ 2 - 2 * η * (v.ofLp ⬝ᵥ (M.Q *ᵥ v.ofLp)) +
        η ^ 2 * ‖WithLp.toLp 2 (M.Q *ᵥ v.ofLp)‖ ^ 2 =
        (((L - μ) / (L + μ)) * ‖v‖) ^ 2 +
          η ^ 2 * (‖WithLp.toLp 2 (M.Q *ᵥ v.ofLp)‖ ^ 2 -
            ((μ + L) * (v.ofLp ⬝ᵥ (M.Q *ᵥ v.ofLp)) - μ * L * ‖v‖ ^ 2)) := by
      dsimp [η]
      field_simp [ne_of_gt hsum_pos, ne_of_gt hLsum_pos]
      ring
    nlinarith [sq_nonneg η, hcoc_exp]
  have hrhs_nonneg : 0 ≤ ((L - μ) / (L + μ)) * ‖v‖ :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr h.2.1) (by linarith)) (norm_nonneg v)
  exact (sq_le_sq₀ (norm_nonneg _) hrhs_nonneg).mp hsq

end SpectralStrongConvexity

/-! ### 2. Unmodified Single-Loop PDQP-Net Convergence and O(log(1/ε)) Complexity -/

section SingleLoopBoxConvergence

/-- Constant projected-gradient PDQP schedule ($\beta_k = 1$, $\eta_k = \eta$, $\theta_k = 0$,
$\tau_k = 0$). -/
def constPDQPSchedule (η : ℝ) : PDQPStepSchedule where
  beta := fun _ ↦ 1
  eta := fun _ ↦ η
  theta := fun _ ↦ 0
  tau := fun _ ↦ 0

theorem constPDQPSchedule_def (η : ℝ) : constPDQPSchedule η =
    { beta := fun _ ↦ 1, eta := fun _ ↦ η, theta := fun _ ↦ 0, tau := fun _ ↦ 0 } := by rfl
@[simp, grind =] lemma constPDQPSchedule_beta (η : ℝ) (k : ℕ) :
    (constPDQPSchedule η).beta k = 1 := by rfl
@[simp, grind =] lemma constPDQPSchedule_eta (η : ℝ) (k : ℕ) :
    (constPDQPSchedule η).eta k = η := by rfl
@[simp, grind =] lemma constPDQPSchedule_theta (η : ℝ) (k : ℕ) :
    (constPDQPSchedule η).theta k = 0 := by rfl
@[simp, grind =] lemma constPDQPSchedule_tau (η : ℝ) (k : ℕ) :
    (constPDQPSchedule η).tau k = 0 := by rfl

private lemma inner_eq_dotProduct {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u v = v.ofLp ⬝ᵥ u.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct_comm]

private lemma norm_mulVec_le_of_isSpecBounded {n m : ℕ} {M : QPInstance n m} {μ L : ℝ}
    (h : M.IsSpecBounded μ L) (v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (M.Q *ᵥ v.ofLp)‖ ≤ L * ‖v‖ := by
  have h1 := norm_sub_smul_mulVec_le h v
  have hsum : 0 < μ + L := by linarith [h.1, h.2.1]
  have hLsum : 0 < L + μ := by linarith [h.1, h.2.1]
  have h2 : (2 / (μ + L)) * ‖WithLp.toLp 2 (M.Q *ᵥ v.ofLp)‖ =
      ‖(2 / (μ + L)) • WithLp.toLp 2 (M.Q *ᵥ v.ofLp)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have htri : ‖(2 / (μ + L)) • WithLp.toLp 2 (M.Q *ᵥ v.ofLp)‖ ≤
      ‖v - (2 / (μ + L)) • WithLp.toLp 2 (M.Q *ᵥ v.ofLp)‖ + ‖v‖ := by
    have hs := norm_sub_le v (v - (2 / (μ + L)) • WithLp.toLp 2 (M.Q *ᵥ v.ofLp))
    simpa [sub_sub_cancel, add_comm] using hs
  have h3 : (2 / (μ + L)) * ‖WithLp.toLp 2 (M.Q *ᵥ v.ofLp)‖ ≤
      ((L - μ) / (L + μ) + 1) * ‖v‖ := by linarith
  have h4 : (L - μ) / (L + μ) + 1 = (2 / (μ + L)) * L := by
    field_simp [ne_of_gt hsum, ne_of_gt hLsum]; ring
  rw [h4, mul_assoc] at h3
  exact le_of_mul_le_mul_left h3 (by positivity)

private lemma primalObj_sub_eq_inner {n m : ℕ} {M : QPInstance n m} (hSymm : M.Q.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) :
    M.primalObj y - M.primalObj x =
      inner ℝ (WithLp.toLp 2 (M.Q *ᵥ x.ofLp + M.c.ofLp)) (y - x) +
        (1 / 2 : ℝ) * ((y - x).ofLp ⬝ᵥ (M.Q *ᵥ (y - x).ofLp)) := by
  rw [QPInstance.primalObj_eq_inner, QPInstance.primalObj_eq_inner, inner_eq_dotProduct]
  simp only [WithLp.ofLp_sub, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, dotProduct_add]
  have hsym := inner_symm_mulVec hSymm y.ofLp x.ofLp
  rw [hsym, dotProduct_comm y.ofLp M.c.ofLp, dotProduct_comm x.ofLp M.c.ofLp]
  ring

private lemma isPrimalOptimal_iff_vi_of_A_zero {n m : ℕ} {M : QPInstance n m} {μ L : ℝ}
    (hspec : M.IsSpecBounded μ L) (hA : M.A = 0)
    (hfeas0 : M.SatisfiesLinearConstraints 0) (x : EuclideanSpace ℝ (Fin n)) :
    M.IsPrimalOptimal x ↔
      GameTheory.IsVariationalInequalitySol
        (BoxProjection.extendedBox M.extLower M.extUpper)
        (fun z ↦ WithLp.toLp 2 (M.Q *ᵥ z.ofLp + M.c.ofLp)) x := by
  have hlin : ∀ z, M.SatisfiesLinearConstraints z := fun z ↦ by
    rw [QPInstance.satisfiesLinearConstraints_iff]
    intro j
    simpa [QPInstance.satisfiesLinearConstraints_iff, hA] using
      (QPInstance.satisfiesLinearConstraints_iff.mp hfeas0) j
  have hfeas_iff : ∀ z, M.IsPrimalFeasible z ↔
      z ∈ BoxProjection.extendedBox M.extLower M.extUpper := fun z ↦ by
    rw [QPInstance.isPrimalFeasible_iff, QPInstance.inPrimalBox_iff_mem_extendedBox]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hlin z⟩⟩
  rw [QPInstance.isPrimalOptimal_iff, GameTheory.isVariationalInequalitySol_iff, hfeas_iff]
  refine ⟨fun ⟨hx, hmin⟩ ↦ ⟨hx, fun y hy ↦ ?_⟩, fun ⟨hx, hvi⟩ ↦ ⟨hx, fun x' hx' ↦ ?_⟩⟩
  · by_contra hlt
    push Not at hlt
    let d := y - x
    let q : ℝ := d.ofLp ⬝ᵥ (M.Q *ᵥ d.ofLp)
    have hq_nonneg : 0 ≤ q := le_trans (mul_nonneg hspec.1.le (sq_nonneg ‖d‖)) (hspec.2.2.2 d).1
    have hq_pos : 0 < q + 1 := by linarith
    let t : ℝ := min 1 ((-inner ℝ (WithLp.toLp 2 (M.Q *ᵥ x.ofLp + M.c.ofLp)) d) / (q + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) hq_pos)
    have ht_le : t ≤ 1 := min_le_left _ _
    have hmem : x + t • d ∈ BoxProjection.extendedBox M.extLower M.extUpper := by
      have hconv := BoxProjection.convex_extendedBox M.extLower M.extUpper hx hy
        (sub_nonneg.mpr ht_le) ht_pos.le (by ring : (1 - t) + t = 1)
      have heq : (1 - t) • x + t • y = x + t • d := by
        dsimp [d]; module
      rwa [heq] at hconv
    have hle := hmin (x + t • d) ((hfeas_iff _).mpr hmem)
    have hdiff : M.primalObj (x + t • d) - M.primalObj x =
        t * inner ℝ (WithLp.toLp 2 (M.Q *ᵥ x.ofLp + M.c.ofLp)) d + (1 / 2 : ℝ) * t ^ 2 * q := by
      rw [primalObj_sub_eq_inner hspec.2.2.1]
      simp only [add_sub_cancel_left, inner_smul_right, smul_eq_mul, WithLp.ofLp_smul,
        Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, q]
      ring
    have hquad_neg : t * inner ℝ (WithLp.toLp 2 (M.Q *ᵥ x.ofLp + M.c.ofLp)) d +
        (1 / 2 : ℝ) * t ^ 2 * q < 0 := by
      have ht_bound : t * (q + 1) ≤ -inner ℝ (WithLp.toLp 2 (M.Q *ᵥ x.ofLp + M.c.ofLp)) d :=
        (le_div_iff₀ hq_pos).mp (min_le_right _ _)
      have ht2 : t * (inner ℝ (WithLp.toLp 2 (M.Q *ᵥ x.ofLp + M.c.ofLp)) d +
          (1 / 2 : ℝ) * t * q) < 0 := by
        nlinarith [ht_pos, hq_nonneg]
      linarith
    linarith
  · have hq : 0 ≤ (x' - x).ofLp ⬝ᵥ (M.Q *ᵥ (x' - x).ofLp) :=
      le_trans (mul_nonneg hspec.1.le (sq_nonneg _)) (hspec.2.2.2 (x' - x)).1
    have hdiff := primalObj_sub_eq_inner hspec.2.2.1 x x'
    have hvi' := hvi x' ((hfeas_iff x').mp hx')
    linarith

/-- Existence and uniqueness of the primal optimal solution for a well-formed, spectrally bounded,
box-constrained QP ($A = 0$). -/
theorem existsUnique_isPrimalOptimal_of_isSpecBounded {n m : ℕ} {M : QPInstance n m} {μ L : ℝ}
    (hwf : M.IsWellFormed) (hspec : M.IsSpecBounded μ L) (hA : M.A = 0)
    (hfeas0 : M.SatisfiesLinearConstraints 0) :
    ∃! xStar, M.IsPrimalOptimal xStar := by
  let K := BoxProjection.extendedBox M.extLower M.extUpper
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ WithLp.toLp 2 (M.Q *ᵥ z.ofLp + M.c.ofLp)
  have hne : K.Nonempty :=
    BoxProjection.nonempty_extendedBox_iff.mpr (M.isExtendedBox_extBounds hwf)
  have hcomp : IsComplete K := BoxProjection.isComplete_extendedBox M.extLower M.extUpper
  have hconv : Convex ℝ K := BoxProjection.convex_extendedBox M.extLower M.extUpper
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn K μ G := by
    rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
    intro x _ y _
    rw [inner_eq_dotProduct]
    have hdiff : G x - G y = WithLp.toLp 2 (M.Q *ᵥ (x - y).ofLp) := by
      ext i; simp [G, Matrix.mulVec_sub]
    rw [hdiff]
    exact (hspec.2.2.2 (x - y)).1
  have hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖ := by
    intro x _ y _
    have hdiff : G x - G y = WithLp.toLp 2 (M.Q *ᵥ (x - y).ofLp) := by
      ext i; simp [G, Matrix.mulVec_sub]
    rw [hdiff]
    exact norm_mulVec_le_of_isSpecBounded hspec (x - y)
  obtain ⟨xStar, hxStar, huniq⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      hne hcomp hconv hspec.1 hspec.2.1 hstrong hlip
  refine ⟨xStar, (isPrimalOptimal_iff_vi_of_A_zero hspec hA hfeas0 xStar).mpr hxStar,
    fun x hx ↦ huniq x ((isPrimalOptimal_iff_vi_of_A_zero hspec hA hfeas0 x).mp hx)⟩

/-- Projected-gradient fixed-point characterization of a primal optimal solution on a box QP
($A = 0$). -/
theorem reluBoxProj_sub_smul_grad_eq_self_of_isPrimalOptimal {n m : ℕ} {M : QPInstance n m}
    {μ L η : ℝ} (hwf : M.IsWellFormed) (hspec : M.IsSpecBounded μ L) (hA : M.A = 0)
    (hfeas0 : M.SatisfiesLinearConstraints 0) (hη : 0 < η)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : M.IsPrimalOptimal xStar) :
    M.reluBoxProj (xStar - η • WithLp.toLp 2 (M.Q *ᵥ xStar.ofLp + M.c.ofLp)) = xStar := by
  have hvi := (isPrimalOptimal_iff_vi_of_A_zero hspec hA hfeas0 xStar).mp hxStar
  have hproj := M.reluBoxProj_eq_hilbertProjection hwf
    (xStar - η • WithLp.toLp 2 (M.Q *ᵥ xStar.ofLp + M.c.ofLp))
  have hsol := (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq
    (BoxProjection.nonempty_extendedBox_iff.mpr (M.isExtendedBox_extBounds hwf))
    (BoxProjection.isComplete_extendedBox M.extLower M.extUpper)
    (BoxProjection.convex_extendedBox M.extLower M.extUpper) hη).mp hvi
  exact hproj.trans hsol

/-- When $\tau_k = 0$ for all $k$, the dual iterates of `pdqpIterFrom` remain constant. -/
theorem pdqpIterFrom_y_const_of_tau_zero {n m : ℕ} (M : QPInstance n m)
    {sched : PDQPStepSchedule} (htau : ∀ k, sched.tau k = 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} {y₀ : EuclideanSpace ℝ (Fin m)}
    (hy₀ : M.IsDualVarFeasible y₀) (k : ℕ) :
    (pdqpIterFrom M sched x₀ y₀ k).y = y₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pdqpIterFrom_succ, pdqpStep_y_eq_reluDualProj]
    dsimp only
    rw [ih, htau k, zero_smul, add_zero]
    exact M.reluDualProj_eq_self hy₀

/-- Linear contraction of `pdqpIterFrom` under `constPDQPSchedule (2 / (μ + L))` on spectrally
bounded box-constrained QPs ($A = 0$). -/
theorem norm_pdqpIterFrom_x_sub_le_of_isSpecBounded {n m : ℕ} {M : QPInstance n m} {μ L : ℝ}
    (hwf : M.IsWellFormed) (hspec : M.IsSpecBounded μ L) (hA : M.A = 0)
    (hfeas0 : M.SatisfiesLinearConstraints 0) {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : M.IsPrimalOptimal xStar) (k : ℕ) :
    ‖(pdqpIterFrom M (constPDQPSchedule (2 / (μ + L))) x₀ 0 k).x - xStar‖ ≤
      ((L - μ) / (L + μ)) ^ k * ‖x₀ - xStar‖ := by
  let sched := constPDQPSchedule (2 / (μ + L))
  have hη : 0 < 2 / (μ + L) := by
    have : 0 < μ + L := by linarith [hspec.1, hspec.2.1]
    positivity
  have hfix := reluBoxProj_sub_smul_grad_eq_self_of_isPrimalOptimal hwf hspec hA hfeas0 hη hxStar
  have hy0_feas : M.IsDualVarFeasible 0 :=
    QPInstance.isDualVarFeasible_iff.mpr fun _ _ ↦ le_rfl
  have hy0 : ∀ j, (pdqpIterFrom M sched x₀ 0 j).y = 0 := fun j ↦
    pdqpIterFrom_y_const_of_tau_zero M (constPDQPSchedule_tau _) hy0_feas j
  induction k with
  | zero => simp
  | succ k ih =>
    let s := pdqpIterFrom M sched x₀ 0 k
    have hstep_x : (pdqpIterFrom M sched x₀ 0 (k + 1)).x =
        M.reluBoxProj (s.x - (2 / (μ + L)) • WithLp.toLp 2 (M.Q *ᵥ s.x.ofLp + M.c.ofLp)) := by
      rw [pdqpIterFrom_succ, pdqpStep_x_eq_reluBoxProj]
      congr 1
      ext i
      have hmid : pdqpMidpoint (sched.beta k) s = s.x := by
        ext j; simp [sched, pdqpMidpoint_apply]
      have hyk : s.y = 0 := hy0 k
      change (s.x - sched.eta k • WithLp.toLp 2
          (M.Q *ᵥ (pdqpMidpoint (sched.beta k) s).ofLp + M.c.ofLp - M.Aᵀ *ᵥ s.y.ofLp)).ofLp i =
        s.x.ofLp i - 2 / (μ + L) * ((M.Q *ᵥ s.x.ofLp) i + M.c.ofLp i)
      rw [hmid, hyk]
      simp [sched, hA]
      ring
    rw [hstep_x]
    calc
      ‖M.reluBoxProj (s.x - (2 / (μ + L)) • WithLp.toLp 2 (M.Q *ᵥ s.x.ofLp + M.c.ofLp)) -
          xStar‖ =
          ‖M.reluBoxProj (s.x - (2 / (μ + L)) • WithLp.toLp 2 (M.Q *ᵥ s.x.ofLp + M.c.ofLp)) -
            M.reluBoxProj (xStar - (2 / (μ + L)) •
              WithLp.toLp 2 (M.Q *ᵥ xStar.ofLp + M.c.ofLp))‖ := by
        rw [hfix]
      _ ≤ ‖(s.x - (2 / (μ + L)) • WithLp.toLp 2 (M.Q *ᵥ s.x.ofLp + M.c.ofLp)) -
            (xStar - (2 / (μ + L)) • WithLp.toLp 2 (M.Q *ᵥ xStar.ofLp + M.c.ofLp))‖ :=
        M.norm_reluBoxProj_sub_le _ _
      _ = ‖(s.x - xStar) - (2 / (μ + L)) • WithLp.toLp 2 (M.Q *ᵥ (s.x - xStar).ofLp)‖ := by
        congr 1
        ext i
        simp [Matrix.mulVec_sub]
        ring
      _ ≤ ((L - μ) / (L + μ)) * ‖s.x - xStar‖ := norm_sub_smul_mulVec_le hspec (s.x - xStar)
      _ ≤ ((L - μ) / (L + μ)) * (((L - μ) / (L + μ)) ^ k * ‖x₀ - xStar‖) :=
        mul_le_mul_of_nonneg_left ih
          (div_nonneg (sub_nonneg.mpr hspec.2.1) (by linarith [hspec.1, hspec.2.1]))
      _ = ((L - μ) / (L + μ)) ^ (k + 1) * ‖x₀ - xStar‖ := by ring

/-- Exact linear convergence of the unmodified single-loop 1-channel `pdqpAlignedNet` on strongly
convex box-constrained QPs ($A = 0$). -/
theorem pdqpAlignedNet_predict_linear_convergence_of_isSpecBounded {n m : ℕ}
    {M : QPInstance n m} {μ L : ℝ} (hwf : M.IsWellFormed) (hspec : M.IsSpecBounded μ L)
    (hA : M.A = 0) (hfeas0 : M.SatisfiesLinearConstraints 0)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : M.IsPrimalOptimal xStar) (K : ℕ) :
    ‖((pdqpAlignedNet (constPDQPSchedule (2 / (μ + L))) K).predict M).1 - xStar‖ +
        ‖((pdqpAlignedNet (constPDQPSchedule (2 / (μ + L))) K).predict M).2 - 0‖ ≤
      ((L - μ) / (L + μ)) ^ K * ‖xStar‖ := by
  rw [pdqpAlignedNet_predict_eq, pdqpIter_def]
  have hy0_feas : M.IsDualVarFeasible 0 :=
    QPInstance.isDualVarFeasible_iff.mpr fun _ _ ↦ le_rfl
  have hy : (pdqpIterFrom M (constPDQPSchedule (2 / (μ + L))) 0 0 K).y = 0 :=
    pdqpIterFrom_y_const_of_tau_zero M (constPDQPSchedule_tau _) hy0_feas K
  have hx := norm_pdqpIterFrom_x_sub_le_of_isSpecBounded hwf hspec hA hfeas0 (x₀ := 0) hxStar K
  dsimp only
  rw [hy, sub_zero, norm_zero, add_zero]
  simpa using hx

/-- Explicit depth $K(\varepsilon)$ for $\varepsilon$-accurate single-loop `pdqpAlignedNet` on
spectrally bounded box-constrained QPs. -/
noncomputable def boxPDQPNetDepth (μ L R ε : ℝ) : ℕ :=
  if 0 < μ ∧ μ < L ∧ 0 < R ∧ 0 < ε then
    Nat.ceil (Real.log (R / ε) / Real.log ((L + μ) / (L - μ)))
  else 1

theorem boxPDQPNetDepth_def (μ L R ε : ℝ) : boxPDQPNetDepth μ L R ε =
    if 0 < μ ∧ μ < L ∧ 0 < R ∧ 0 < ε then
      Nat.ceil (Real.log (R / ε) / Real.log ((L + μ) / (L - μ)))
    else 1 := by rfl

private lemma rpow_depth_mul_le_eps {μ L R ε : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hR : 0 ≤ R) (hε : 0 < ε) :
    ((L - μ) / (L + μ)) ^ (boxPDQPNetDepth μ L R ε) * R ≤ ε := by
  by_cases hcond : 0 < μ ∧ μ < L ∧ 0 < R ∧ 0 < ε
  · rw [boxPDQPNetDepth_def, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
    rcases hcond with ⟨_, hlt, hRpos, _⟩
    let r : ℝ := (L + μ) / (L - μ)
    have hr_gt : 1 < r := by
      dsimp [r]
      rw [one_lt_div (sub_pos.mpr hlt)]
      linarith
    have hr_pos : 0 < r := zero_lt_one.trans hr_gt
    have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt
    set K := Nat.ceil (Real.log (R / ε) / Real.log r)
    have hK_real : Real.log (R / ε) / Real.log r ≤ (K : ℝ) := Nat.le_ceil _
    have hK_mul : Real.log (R / ε) ≤ (K : ℝ) * Real.log r :=
      (div_le_iff₀ hlogr_pos).mp hK_real
    have hlog_pow : Real.log (R / ε) ≤ Real.log (r ^ K) := by
      rwa [Real.log_pow]
    have hpow_ge : R / ε ≤ r ^ K :=
      (Real.log_le_log_iff (div_pos hRpos hε) (pow_pos hr_pos K)).mp hlog_pow
    have hrho_eq : (L - μ) / (L + μ) = r⁻¹ := by
      dsimp [r]; rw [inv_div]
    rw [hrho_eq, inv_pow, mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ (pow_pos hr_pos K)).mpr
      (by nlinarith [hε, (div_le_iff₀ hε).mp hpow_ge])
  · rw [boxPDQPNetDepth_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
    have hcases : μ = L ∨ R = 0 := by
      push Not at hcond
      rcases eq_or_lt_of_le hμL with rfl | hlt
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le hR with hR0 | hRpos
        · exact Or.inr hR0.symm
        · exact absurd hε (not_lt.mpr (hcond hμ hlt hRpos))
    rcases hcases with rfl | rfl <;> simp [hε.le]

/-- Explicit $\varepsilon$-accuracy guarantee for `pdqpAlignedNet` at depth `boxPDQPNetDepth`. -/
theorem pdqpAlignedNet_boxPDQPNetDepth_le_eps {n m : ℕ} {M : QPInstance n m} {μ L ε : ℝ}
    (hwf : M.IsWellFormed) (hspec : M.IsSpecBounded μ L) (hA : M.A = 0)
    (hfeas0 : M.SatisfiesLinearConstraints 0) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : M.IsPrimalOptimal xStar) (hε : 0 < ε) :
    ‖((pdqpAlignedNet (constPDQPSchedule (2 / (μ + L)))
        (boxPDQPNetDepth μ L ‖xStar‖ ε)).predict M).1 - xStar‖ +
      ‖((pdqpAlignedNet (constPDQPSchedule (2 / (μ + L)))
        (boxPDQPNetDepth μ L ‖xStar‖ ε)).predict M).2 - 0‖ ≤ ε := by
  exact (pdqpAlignedNet_predict_linear_convergence_of_isSpecBounded
    hwf hspec hA hfeas0 hxStar _).trans
    (rpow_depth_mul_le_eps hspec.1 hspec.2.1 (norm_nonneg xStar) hε)

/-- Explicit logarithmic upper bound on `boxPDQPNetDepth μ L R ε` for all
$0 < \varepsilon \le 1/2$. -/
theorem boxPDQPNetDepth_le_linear_log (μ L R : ℝ) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ 1 / 2 → (boxPDQPNetDepth μ L R ε : ℝ) ≤ C * Real.log (1 / ε) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : ∀ ε, 0 < ε → ε ≤ 1 / 2 → Real.log 2 ≤ Real.log (1 / ε) := by
    intro ε hε hle
    exact Real.log_le_log two_pos (by rw [le_div_iff₀ hε]; linarith)
  by_cases hcond : 0 < μ ∧ μ < L ∧ 0 < R
  · rcases hcond with ⟨hμpos, hlt, hRpos⟩
    let r : ℝ := (L + μ) / (L - μ)
    have hr_gt : 1 < r := by
      dsimp [r]; rw [one_lt_div (sub_pos.mpr hlt)]; linarith
    have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt
    let C : ℝ := 1 / Real.log r + (max (Real.log R / Real.log r) 0 + 1) / Real.log 2
    refine ⟨C, by positivity, fun ε hε hle ↦ ?_⟩
    rw [boxPDQPNetDepth_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hμpos, hlt, hRpos, hε⟩ h)]
    have hceil : (Nat.ceil (Real.log (R / ε) / Real.log r) : ℝ) ≤
        max (Real.log (R / ε) / Real.log r) 0 + 1 := by
      rcases le_total (Real.log (R / ε) / Real.log r) 0 with hneg | hnn
      · rw [Nat.ceil_eq_zero.mpr hneg, max_eq_right hneg]; norm_num
      · exact (Nat.ceil_lt_add_one hnn).le.trans (by rw [max_eq_left hnn])
    have hsplit : Real.log (R / ε) / Real.log r =
        Real.log R / Real.log r + Real.log (1 / ε) / Real.log r := by
      rw [show R / ε = R * (1 / ε) by ring, Real.log_mul hRpos.ne' (one_div_pos.mpr hε).ne',
        add_div]
    have hmax_le : max (Real.log (R / ε) / Real.log r) 0 + 1 ≤
        (1 / Real.log r) * Real.log (1 / ε) + (max (Real.log R / Real.log r) 0 + 1) := by
      have hl_nn : 0 ≤ (1 / Real.log r) * Real.log (1 / ε) :=
        mul_nonneg (div_nonneg zero_le_one hlogr_pos.le) (hlog2.le.trans (hlog_ge ε hε hle))
      have h1 : Real.log (R / ε) / Real.log r ≤
          max (Real.log R / Real.log r) 0 + (1 / Real.log r) * Real.log (1 / ε) := by
        rw [hsplit, div_eq_inv_mul (Real.log (1 / ε)), ← one_div]
        exact add_le_add_left (le_max_left (Real.log R / Real.log r) 0) _
      have h2 : max (Real.log (R / ε) / Real.log r) 0 ≤
          (1 / Real.log r) * Real.log (1 / ε) + max (Real.log R / Real.log r) 0 := by
        rw [add_comm]
        exact max_le h1 (add_nonneg (le_max_right _ _) hl_nn)
      linarith
    have hconst_le : max (Real.log R / Real.log r) 0 + 1 ≤
        ((max (Real.log R / Real.log r) 0 + 1) / Real.log 2) * Real.log (1 / ε) := by
      have h1 : 1 ≤ Real.log (1 / ε) / Real.log 2 := (one_le_div hlog2).mpr (hlog_ge ε hε hle)
      calc
        max (Real.log R / Real.log r) 0 + 1 =
            (max (Real.log R / Real.log r) 0 + 1) * 1 := (mul_one _).symm
        _ ≤ (max (Real.log R / Real.log r) 0 + 1) * (Real.log (1 / ε) / Real.log 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((max (Real.log R / Real.log r) 0 + 1) / Real.log 2) * Real.log (1 / ε) := by ring
    calc
      (Nat.ceil (Real.log (R / ε) / Real.log r) : ℝ)
        ≤ max (Real.log (R / ε) / Real.log r) 0 + 1 := hceil
      _ ≤ (1 / Real.log r) * Real.log (1 / ε) + (max (Real.log R / Real.log r) 0 + 1) := hmax_le
      _ ≤ (1 / Real.log r) * Real.log (1 / ε) +
            ((max (Real.log R / Real.log r) 0 + 1) / Real.log 2) * Real.log (1 / ε) :=
          add_le_add_right hconst_le _
      _ = C * Real.log (1 / ε) := by dsimp [C]; ring
  · refine ⟨1 / Real.log 2, by positivity, fun ε hε hle ↦ ?_⟩
    rw [boxPDQPNetDepth_def, ite_eq_right_iff.mpr (fun h ↦ absurd ⟨h.1, h.2.1, h.2.2.1⟩ hcond)]
    simp only [Nat.cast_one]
    rw [one_div_mul_eq_div, one_le_div hlog2]
    exact hlog_ge ε hε hle

/-- Canonical asymptotic $\mathcal{O}(\log(1/\varepsilon))$ neuron complexity of single-loop
`pdqpAlignedNet` at depth `boxPDQPNetDepth`. -/
theorem pdqpAlignedNet_neuronCount_isBigO_log (μ L R : ℝ) (n m : ℕ) :
    (fun ε : ℝ ↦ ((pdqpAlignedNet (constPDQPSchedule (2 / (μ + L)))
        (boxPDQPNetDepth μ L R ε)).neuronCount n m : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε ↦ Real.log (1 / ε)) := by
  obtain ⟨C, hC, hbound⟩ := boxPDQPNetDepth_le_linear_log μ L R
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Asymptotics.isBigO_iff]
  refine ⟨(8 * (n : ℝ) + 8 * (m : ℝ)) / Real.log 2 + C * (2 * (n : ℝ) + (m : ℝ)), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε ⟨hε0, hε_half⟩
  have hlog_ge : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log two_pos (by rw [le_div_iff₀ hε0]; linarith)
  have hlog_pos : 0 < Real.log (1 / ε) := hlog2.trans_le hlog_ge
  have hdepth := hbound ε hε0 hε_half.le
  rw [pdqpAlignedNet_neuronCount, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg hlog_pos.le]
  push_cast
  have hconst : (8 * (n : ℝ) + 8 * (m : ℝ)) ≤
      ((8 * (n : ℝ) + 8 * (m : ℝ)) / Real.log 2) * Real.log (1 / ε) := by
    have h1 : 1 ≤ Real.log (1 / ε) / Real.log 2 := (one_le_div hlog2).mpr hlog_ge
    calc
      8 * (n : ℝ) + 8 * (m : ℝ) = (8 * (n : ℝ) + 8 * (m : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (8 * (n : ℝ) + 8 * (m : ℝ)) * (Real.log (1 / ε) / Real.log 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((8 * (n : ℝ) + 8 * (m : ℝ)) / Real.log 2) * Real.log (1 / ε) := by ring
  nlinarith [show (0 : ℝ) ≤ 2 * (n : ℝ) + (m : ℝ) by positivity]

/-- Canonical asymptotic $\mathcal{O}(\log(1/\varepsilon))$ parameter complexity of single-loop
`pdqpAlignedNet` at depth `boxPDQPNetDepth`. -/
theorem pdqpAlignedNet_paramCount_isBigO_log (μ L R : ℝ) :
    (fun ε : ℝ ↦ ((pdqpAlignedNet (constPDQPSchedule (2 / (μ + L)))
        (boxPDQPNetDepth μ L R ε)).paramCount : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε ↦ Real.log (1 / ε)) := by
  obtain ⟨C, hC, hbound⟩ := boxPDQPNetDepth_le_linear_log μ L R
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Asymptotics.isBigO_iff]
  refine ⟨28 / Real.log 2 + 7 * C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε ⟨hε0, hε_half⟩
  have hlog_ge : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log two_pos (by rw [le_div_iff₀ hε0]; linarith)
  have hlog_pos : 0 < Real.log (1 / ε) := hlog2.trans_le hlog_ge
  have hdepth := hbound ε hε0 hε_half.le
  rw [pdqpAlignedNet_paramCount, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg hlog_pos.le]
  push_cast
  have hconst : (28 : ℝ) ≤ (28 / Real.log 2) * Real.log (1 / ε) := by
    have h1 : 1 ≤ Real.log (1 / ε) / Real.log 2 := (one_le_div hlog2).mpr hlog_ge
    calc
      (28 : ℝ) = 28 * 1 := (mul_one _).symm
      _ ≤ 28 * (Real.log (1 / ε) / Real.log 2) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (28 / Real.log 2) * Real.log (1 / ε) := by ring
  linarith

end SingleLoopBoxConvergence

/-! ### 3. Source-Errata Witnesses and Non-Vacuous Anisotropic Box QP -/

section SourceErrataWitnesses

/-- Literal Appendix B inner-loop step-size schedule (`iclr2025_conference.tex` line 1308):
$\beta_k = (k+2)/2$, $\eta_k = (k+1)/(2(\|Q\| + K\|A\|))$, $\theta_k = k/(k+1)$,
$\tau_k = (k+1)/(2 K \|A\|)$. -/
noncomputable def literalAppendixBSchedule {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K : ℕ) : PDQPStepSchedule where
  beta := fun k ↦ ((k : ℝ) + 2) / 2
  eta := fun k ↦ ((k : ℝ) + 1) / (2 * (‖Q‖ + (K : ℝ) * ‖A‖))
  theta := fun k ↦ (k : ℝ) / ((k : ℝ) + 1)
  tau := fun k ↦ ((k : ℝ) + 1) / (2 * (K : ℝ) * ‖A‖)

theorem literalAppendixBSchedule_def {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K : ℕ) :
    literalAppendixBSchedule Q A K =
      { beta := fun k ↦ ((k : ℝ) + 2) / 2
        eta := fun k ↦ ((k : ℝ) + 1) / (2 * (‖Q‖ + (K : ℝ) * ‖A‖))
        theta := fun k ↦ (k : ℝ) / ((k : ℝ) + 1)
        tau := fun k ↦ ((k : ℝ) + 1) / (2 * (K : ℝ) * ‖A‖) } := by
  rfl

@[simp, grind =] lemma literalAppendixBSchedule_beta {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K k : ℕ) :
    (literalAppendixBSchedule Q A K).beta k = ((k : ℝ) + 2) / 2 := by rfl

@[simp, grind =] lemma literalAppendixBSchedule_eta {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K k : ℕ) :
    (literalAppendixBSchedule Q A K).eta k =
      ((k : ℝ) + 1) / (2 * (‖Q‖ + (K : ℝ) * ‖A‖)) := by rfl

@[simp, grind =] lemma literalAppendixBSchedule_theta {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K k : ℕ) :
    (literalAppendixBSchedule Q A K).theta k = (k : ℝ) / ((k : ℝ) + 1) := by rfl

@[simp, grind =] lemma literalAppendixBSchedule_tau {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (K k : ℕ) :
    (literalAppendixBSchedule Q A K).tau k = ((k : ℝ) + 1) / (2 * (K : ℝ) * ‖A‖) := by rfl

private lemma norm_one_fin2 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
  apply le_antisymm Matrix.l2_opNorm_one_le
  calc (1 : ℝ) = ‖(1 : ℝ)‖ := (norm_one (α := ℝ)).symm
    _ = ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0‖ := by rw [Matrix.one_apply_eq]
    _ ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := Matrix.norm_apply_le_l2_opNorm _ 0 0

private lemma posDef_one_fin2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  simp only [star_trivial, Matrix.one_mulVec, dotProduct]
  exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (x k))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- Joint non-vacuity witness on `Fin 2` for an anisotropic (`μ = 1 < L = 2`) strongly convex box
QP $M$ on $[0, 1]^2$ with active upper-bound optimum $x^* = (1, 1/2) \ne 0$, verifying all
hypotheses and conclusions of `pdqpAlignedNet_predict_linear_convergence_of_isSpecBounded` and
`pdqpAlignedNet_boxPDQPNetDepth_le_eps`. -/
theorem anisotropicBoxQP_fin2_nonvacuous :
    ∃ (M : QPInstance 2 2) (xStar : EuclideanSpace ℝ (Fin 2)),
      M.IsWellFormed ∧ M.IsSpecBounded 1 2 ∧ M.IsConvex ∧ M.A = 0 ∧
      M.SatisfiesLinearConstraints 0 ∧ M.IsPrimalOptimal xStar ∧ xStar ≠ 0 ∧
      xStar 0 = M.u 0 ∧
      (∀ K : ℕ,
        ‖((pdqpAlignedNet (constPDQPSchedule (2 / (1 + 2))) K).predict M).1 - xStar‖ +
            ‖((pdqpAlignedNet (constPDQPSchedule (2 / (1 + 2))) K).predict M).2 - 0‖ ≤
          ((2 - 1) / (2 + 1)) ^ K * ‖xStar‖) ∧
      (∀ ε : ℝ, 0 < ε →
        ‖((pdqpAlignedNet (constPDQPSchedule (2 / (1 + 2)))
              (boxPDQPNetDepth 1 2 ‖xStar‖ ε)).predict M).1 - xStar‖ +
            ‖((pdqpAlignedNet (constPDQPSchedule (2 / (1 + 2)))
              (boxPDQPNetDepth 1 2 ‖xStar‖ ε)).predict M).2 - 0‖ ≤ ε) := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let M : QPInstance 2 2 :=
    QPInstance.mkStandardBoxQP Q 0 0 !₂[-2, -1] (fun _ ↦ 0) (fun _ ↦ 1)
  let xStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 1 / 2]
  have hwf : M.IsWellFormed := M.isWellFormed_iff.mpr fun _ _ _ ↦ by norm_num [M]
  have hQ_symm : Q.IsSymm := Matrix.diagonal_transpose _
  have hspec : M.IsSpecBounded 1 2 := by
    rw [M.isSpecBounded_iff]
    refine ⟨by norm_num, by norm_num, ?_, fun v ↦ ?_⟩
    · simpa [M] using hQ_symm
    · have hnorm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
        rw [euclidean_norm_sq_eq_dot, dotProduct, Fin.sum_univ_two]; ring
      have hquad : v.ofLp ⬝ᵥ (M.Q *ᵥ v.ofLp) = v 0 ^ 2 + 2 * v 1 ^ 2 := by
        simp [M, Q, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; ring
      rw [hnorm, hquad]
      constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hConv : M.IsConvex := hspec.isConvex hwf
  have hA : M.A = 0 := by simp [M]
  have hfeas0 : M.SatisfiesLinearConstraints 0 := by
    rw [M.satisfiesLinearConstraints_iff]; intro j; simp [M]
  have hxStar_feas : M.IsPrimalFeasible xStar := by
    rw [M.isPrimalFeasible_iff, M.inPrimalBox_iff, M.satisfiesLinearConstraints_iff]
    refine ⟨⟨fun i _ ↦ by fin_cases i <;> norm_num [M, xStar],
      fun i _ ↦ by fin_cases i <;> norm_num [M, xStar]⟩, fun j ↦ by simp [M]⟩
  have hxStar_opt : M.IsPrimalOptimal xStar := by
    rw [M.isPrimalOptimal_iff]
    refine ⟨hxStar_feas, fun x' hx' ↦ ?_⟩
    have hx'U := (M.inPrimalBox_iff.mp (M.isPrimalFeasible_iff.mp hx').1).2 0 (by simp [M])
    have hx'0_le : x' 0 ≤ 1 := by simpa [M] using hx'U
    have hObjStar : M.primalObj xStar = -7 / 4 := by
      rw [M.primalObj_eq_inner]
      simp [M, Q, xStar, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
      norm_num
    have hObjX' : M.primalObj x' =
        (1 / 2 : ℝ) * (x' 0 ^ 2 + 2 * x' 1 ^ 2) + (-2 * x' 0 - x' 1) := by
      rw [M.primalObj_eq_inner]
      simp [M, Q, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
      ring
    have hDiff : M.primalObj x' - M.primalObj xStar =
        (1 / 2 : ℝ) * (x' 0 - 1) ^ 2 + (x' 1 - 1 / 2) ^ 2 + (1 - x' 0) := by
      rw [hObjStar, hObjX']; ring
    linarith [sq_nonneg (x' 0 - 1), sq_nonneg (x' 1 - 1 / 2), sub_nonneg.mpr hx'0_le]
  have hxStar_ne : xStar ≠ 0 := by
    intro h0
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [xStar] at h
  exact ⟨M, xStar, hwf, hspec, hConv, hA, hfeas0, hxStar_opt, hxStar_ne, by simp [M, xStar],
    fun K ↦ pdqpAlignedNet_predict_linear_convergence_of_isSpecBounded
      hwf hspec hA hfeas0 hxStar_opt K,
    fun ε hε ↦ pdqpAlignedNet_boxPDQPNetDepth_le_eps hwf hspec hA hfeas0 hxStar_opt hε⟩

/-- Concrete strictly convex `[0, 1]^2` box-constrained QP showing that under the literal Appendix B
schedule `literalAppendixBSchedule` ($\beta_1 = 3 / 2 > 1$), the momentum average $\bar{x}^2$
escapes the primal box $[0, 1]^2$ at step $2$. -/
theorem exists_literalAppendixB_xBar_escape_fin2 :
    ∃ (M : QPInstance 2 2) (xStar yStar : EuclideanSpace ℝ (Fin 2)) (lam mu : Fin 2 → ℝ),
      let sched := literalAppendixBSchedule M.Q M.A 1
      M.IsConvex ∧ M.Q.PosDef ∧ 0 < ‖M.A‖ ∧
      M.IsKKTPoint xStar yStar lam mu ∧
      (pdqpIter M sched 2).xBar 0 = 5 / 4 ∧
      M.u 0 < (pdqpIter M sched 2).xBar 0 ∧
      ¬ M.InPrimalBox (pdqpIter M sched 2).xBar := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let M : QPInstance 2 2 :=
    QPInstance.mkStandardBoxQP Q A 0 !₂[-2, 0] (fun _ ↦ 0) (fun _ ↦ 1)
  let xStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let mu : Fin 2 → ℝ := ![1, 0]
  let sched := literalAppendixBSchedule M.Q M.A 1
  have hQ : M.Q.PosDef := by rw [show M.Q = 1 by simp [M, Q]]; exact posDef_one_fin2
  have hConv : M.IsConvex :=
    M.isConvex_iff.mpr ⟨hQ.posSemidef, M.isWellFormed_iff.mpr fun _ _ _ ↦ by norm_num [M]⟩
  have hA_pos : 0 < ‖M.A‖ := by rw [show M.A = 1 by simp [M, A], norm_one_fin2]; norm_num
  have hKKT : M.IsKKTPoint xStar 0 0 mu := by
    rw [M.isKKTPoint_iff, M.isPrimalFeasible_iff, M.inPrimalBox_iff,
      M.satisfiesLinearConstraints_iff, M.isDualVarFeasible_iff]
    refine ⟨⟨⟨fun i _ ↦ by fin_cases i <;> norm_num [M, xStar],
      fun i _ ↦ by fin_cases i <;> norm_num [M, xStar]⟩,
      fun j ↦ by fin_cases j <;> simp [M, A, xStar]⟩,
      ⟨fun _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ h ↦ by simp [M] at h,
        fun i ↦ by fin_cases i <;> norm_num [mu], fun _ h ↦ by simp [M] at h⟩,
      by ext i; fin_cases i <;> simp [M, Q, xStar, mu]; norm_num,
      by simp [M, xStar, mu, Fin.sum_univ_two, dotProduct]⟩
  have hQ_norm : ‖M.Q‖ = 1 := by rw [show M.Q = 1 by simp [M, Q], norm_one_fin2]
  have hA_norm : ‖M.A‖ = 1 := by rw [show M.A = 1 by simp [M, A], norm_one_fin2]
  have hbeta0 : sched.beta 0 = 1 := by
    rw [literalAppendixBSchedule_beta]; norm_num
  have hbeta1 : sched.beta 1 = 3 / 2 := by
    rw [literalAppendixBSchedule_beta]; norm_num
  have heta0 : sched.eta 0 = 1 / 4 := by
    rw [literalAppendixBSchedule_eta, hQ_norm, hA_norm]; norm_num
  have heta1 : sched.eta 1 = 1 / 2 := by
    rw [literalAppendixBSchedule_eta, hQ_norm, hA_norm]; norm_num
  have htau0 : sched.tau 0 = 1 / 2 := by
    rw [literalAppendixBSchedule_tau, hA_norm]; norm_num
  have htheta0 : sched.theta 0 = 0 := by
    rw [literalAppendixBSchedule_theta]; norm_num
  have hs1_x : (pdqpIter M sched 1).x = !₂[1 / 2, 0] := by
    rw [pdqpIter_succ, pdqpStep_x_eq_reluBoxProj]
    have harg : (pdqpIter M sched 0).x - sched.eta 0 • WithLp.toLp 2
        (M.Q *ᵥ (pdqpMidpoint (sched.beta 0) (pdqpIter M sched 0)).ofLp + M.c.ofLp -
          M.Aᵀ *ᵥ (pdqpIter M sched 0).y.ofLp) = !₂[1 / 2, 0] := by
      ext i
      rw [pdqpIter_zero]
      fin_cases i
      · simp [M, Q, A, pdqpMidpoint_def, heta0]; norm_num
      · simp [M, Q, A, pdqpMidpoint_def, heta0]
    rw [harg]
    ext i
    rw [QPInstance.reluBoxProj_apply]
    fin_cases i
    · simp only [M, QPInstance.mkStandardBoxQP_hasLower, QPInstance.mkStandardBoxQP_hasUpper,
        QPInstance.mkStandardBoxQP_l, QPInstance.mkStandardBoxQP_u]
      rw [reluBoxScalar_eq_self_of_mem (by simp) (by simp; norm_num)]
    · simp only [M, QPInstance.mkStandardBoxQP_hasLower, QPInstance.mkStandardBoxQP_hasUpper,
        QPInstance.mkStandardBoxQP_l, QPInstance.mkStandardBoxQP_u]
      rw [reluBoxScalar_eq_self_of_mem (by simp) (by simp)]
  have hs1_y : (pdqpIter M sched 1).y = 0 := by
    rw [pdqpIter_succ, pdqpStep_y_eq_reluDualProj]
    dsimp only
    rw [← pdqpIter_succ, hs1_x, pdqpIter_zero, htheta0, htau0]
    have harg : (0 : EuclideanSpace ℝ (Fin 2)) + (1 / 2 : ℝ) • WithLp.toLp 2
        (M.b.ofLp - M.A *ᵥ ((0 : ℝ) • ((!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) - 0) +
          (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))).ofLp) = !₂[-1 / 4, 0] := by
      ext j
      fin_cases j
      · simp [M, A]; norm_num
      · simp [M, A]
    rw [harg]
    ext j
    rw [QPInstance.reluDualProj_apply]
    fin_cases j
    · simp only [M, QPInstance.mkStandardBoxQP_isIneq]
      rw [reluDualScalar_true_of_nonpos (by simp; norm_num)]
      simp
    · simp only [M, QPInstance.mkStandardBoxQP_isIneq]
      rw [reluDualScalar_true_of_nonpos (by simp)]
      simp
  have hs1_xBar : (pdqpIter M sched 1).xBar = !₂[1 / 2, 0] := by
    rw [pdqpIter_succ, pdqpStep_xBar, ← pdqpIter_succ, hs1_x, pdqpIter_zero, hbeta0]
    ext i; fin_cases i <;> simp
  have hs2_x : (pdqpIter M sched 2).x = !₂[1, 0] := by
    rw [pdqpIter_succ, pdqpStep_x_eq_reluBoxProj]
    have hmd : pdqpMidpoint (sched.beta 1) (pdqpIter M sched 1) = !₂[1 / 2, 0] := by
      ext j
      rw [pdqpMidpoint_apply, hs1_xBar, hs1_x]
      fin_cases j <;> simp
      ring
    have harg : (pdqpIter M sched 1).x - sched.eta 1 • WithLp.toLp 2
        (M.Q *ᵥ (pdqpMidpoint (sched.beta 1) (pdqpIter M sched 1)).ofLp + M.c.ofLp -
          M.Aᵀ *ᵥ (pdqpIter M sched 1).y.ofLp) = !₂[5 / 4, 0] := by
      rw [hmd, hs1_x, hs1_y, heta1]
      ext i
      fin_cases i
      · simp [M, Q]; norm_num
      · simp [M, Q]
    rw [harg]
    ext i
    rw [QPInstance.reluBoxProj_apply]
    fin_cases i
    · simp only [M, QPInstance.mkStandardBoxQP_hasLower, QPInstance.mkStandardBoxQP_hasUpper,
        QPInstance.mkStandardBoxQP_l, QPInstance.mkStandardBoxQP_u]
      rw [reluBoxScalar_true_true_of_ge (by simp) (by simp; norm_num)]
      simp
    · simp only [M, QPInstance.mkStandardBoxQP_hasLower, QPInstance.mkStandardBoxQP_hasUpper,
        QPInstance.mkStandardBoxQP_l, QPInstance.mkStandardBoxQP_u]
      rw [reluBoxScalar_eq_self_of_mem (by simp) (by simp)]
      simp
  have hs2_xBar0 : (pdqpIter M sched 2).xBar 0 = 5 / 4 := by
    rw [pdqpIter_succ, pdqpStep_xBar, ← pdqpIter_succ, hs1_xBar, hs2_x, hbeta1]
    simp; norm_num
  have hNotBox : ¬ M.InPrimalBox (pdqpIter M sched 2).xBar := by
    intro hBox
    have h0 := (M.inPrimalBox_iff.mp hBox).2 0 (by simp [M])
    simp only [M, QPInstance.mkStandardBoxQP_u] at h0
    linarith
  exact ⟨M, xStar, 0, 0, mu, hConv, hQ, hA_pos, hKKT, hs2_xBar0,
    by rw [hs2_xBar0]; norm_num [M], hNotBox⟩

private def literalAppBZStep (k : ℕ) (st : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (u, v, w, d) := st
  let kZ : Int := k
  let umd : Int := (-kZ) * w + (kZ + 2) * u
  let u1 : Int := 8 * u - (kZ + 1) * (umd - 2 * v)
  (2 * u1,
   16 * v - ((2 * kZ + 1) * u1 - 8 * kZ * u),
   8 * ((-kZ) * w) + (kZ + 2) * u1,
   16 * d)

private def literalAppBZSeq : ℕ → Int × Int × Int × Int
  | 0 => (-1, -1, -1, 1)
  | k + 1 => literalAppBZStep k (literalAppBZSeq k)

private lemma literalAppBZSeq_d_pos (k : ℕ) : 0 < (literalAppBZSeq k).2.2.2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 0 < 16 * (literalAppBZSeq k).2.2.2
    linarith

private lemma literalAppBZSeq_13_cone :
    let (u, v, w, d) := literalAppBZSeq 13
    u ≤ -d ∧ 0 < v ∧ w ≤ 3 * u ∧ v ≤ -3 * w := by
  decide

private lemma pdqpIter_mkEqQP_eq_literalAppBZSeq (k : ℕ) :
    let M := QPInstance.mkEqQP (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      !₂[1, 0] 0
    let sched := literalAppendixBSchedule (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
    let s := pdqpIter M sched k
    let (u, v, w, d) := literalAppBZSeq k
    s.x 0 - 1 = (u : ℝ) / (d : ℝ) ∧
    s.y 0 - 1 = (v : ℝ) / (d : ℝ) ∧
    s.xBar 0 - 1 = (w : ℝ) / (d : ℝ) := by
  induction k with
  | zero =>
    simp [literalAppBZSeq]
  | succ k ih =>
    dsimp only at ih ⊢
    rcases ih with ⟨ihx, ihy, ihxBar⟩
    set M := QPInstance.mkEqQP (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      !₂[1, 0] 0
    set sched := literalAppendixBSchedule (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
    set s := pdqpIter M sched k
    set st := literalAppBZSeq k
    have hd_pos : (0 : ℝ) < (st.2.2.2 : ℝ) := by
      exact_mod_cast literalAppBZSeq_d_pos k
    have hd_ne : (st.2.2.2 : ℝ) ≠ 0 := hd_pos.ne'
    have hbeta : sched.beta k = ((k : ℝ) + 2) / 2 := literalAppendixBSchedule_beta _ _ _ _
    have heta : sched.eta k = ((k : ℝ) + 1) / 4 := by
      rw [literalAppendixBSchedule_eta, norm_one_fin2]; ring
    have htheta : sched.theta k = (k : ℝ) / ((k : ℝ) + 1) :=
      literalAppendixBSchedule_theta _ _ _ _
    have htau : sched.tau k = ((k : ℝ) + 1) / 2 := by
      rw [literalAppendixBSchedule_tau, norm_one_fin2]; ring
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hx_next : (pdqpIter M sched (k + 1)).x 0 - 1 =
        (s.x 0 - 1) - (((k : ℝ) + 1) / 4) *
          (((-(k : ℝ) / 2) * (s.xBar 0 - 1) + (((k : ℝ) + 2) / 2) * (s.x 0 - 1)) -
            (s.y 0 - 1)) := by
      rw [pdqpIter_succ, pdqpStep_x_eq_reluBoxProj, QPInstance.mkEqQP_reluBoxProj]
      change s.x 0 - sched.eta k * ((M.Q *ᵥ (pdqpMidpoint (sched.beta k) s).ofLp) 0 +
        M.c 0 - (M.Aᵀ *ᵥ s.y.ofLp) 0) - 1 = _
      simp only [M, QPInstance.mkEqQP_Q, QPInstance.mkEqQP_c, QPInstance.mkEqQP_A,
        Matrix.one_mulVec, Matrix.transpose_one, PiLp.zero_apply, add_zero]
      rw [pdqpMidpoint_apply, hbeta, heta]
      ring
    have hy_next : (pdqpIter M sched (k + 1)).y 0 - 1 =
        (s.y 0 - 1) - (((k : ℝ) + 1) / 2) *
          (((k : ℝ) / ((k : ℝ) + 1)) * (((pdqpIter M sched (k + 1)).x 0 - 1) - (s.x 0 - 1)) +
            ((pdqpIter M sched (k + 1)).x 0 - 1)) := by
      rw [pdqpIter_succ, pdqpStep_y_eq_reluDualProj, QPInstance.mkEqQP_reluDualProj]
      dsimp only
      rw [← pdqpIter_succ]
      change s.y 0 + sched.tau k * (M.b 0 - (M.A *ᵥ (sched.theta k •
        ((pdqpIter M sched (k + 1)).x - s.x) + (pdqpIter M sched (k + 1)).x).ofLp) 0) - 1 = _
      simp only [M, QPInstance.mkEqQP_b, QPInstance.mkEqQP_A, Matrix.one_mulVec,
        WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Fin.isValue]
      change s.y 0 + sched.tau k * (1 - (sched.theta k * ((pdqpIter M sched (k + 1)).x 0 - s.x 0) +
        (pdqpIter M sched (k + 1)).x 0)) - 1 = _
      rw [htau, htheta]
      ring
    have hxBar_next : (pdqpIter M sched (k + 1)).xBar 0 - 1 =
        (-(k : ℝ) / 2) * (s.xBar 0 - 1) +
          (((k : ℝ) + 2) / 2) * ((pdqpIter M sched (k + 1)).x 0 - 1) := by
      rw [pdqpIter_succ, pdqpStep_xBar, ← pdqpIter_succ]
      change (1 - sched.beta k) * s.xBar 0 +
        sched.beta k * (pdqpIter M sched (k + 1)).x 0 - 1 = _
      rw [hbeta]
      ring
    have hstep_eq : literalAppBZSeq (k + 1) = literalAppBZStep k st := rfl
    rcases st with ⟨u, v, w, d⟩
    dsimp only at ihx ihy ihxBar hd_ne
    rw [hstep_eq]
    dsimp only [literalAppBZStep]
    have hx' : (pdqpIter M sched (k + 1)).x 0 - 1 =
        ((2 * (8 * u - ((k : Int) + 1) * ((-k : Int) * w + ((k : Int) + 2) * u - 2 * v)) : Int) :
          ℝ) / ((16 * d : Int) : ℝ) := by
      rw [hx_next, ihx, ihy, ihxBar]
      push_cast
      field_simp [hd_ne]
      ring
    refine ⟨hx', ?_, ?_⟩
    · rw [hy_next, hx', ihx, ihy]
      push_cast
      field_simp [hd_ne, hk1_ne]
      ring
    · rw [hxBar_next, hx', ihxBar]
      push_cast
      field_simp [hd_ne]
      ring

private lemma literalAppB_real_cone_step {k u v w unext vnext wnext : ℝ} (hk_ge : 13 ≤ k)
    (ihx : u ≤ -1) (ihy : 0 < v) (ihw : w ≤ 3 * u) (ihvw : v ≤ -3 * w)
    (hx_next : unext = u - (k + 1) / 4 * ((-k / 2 * w + (k + 2) / 2 * u) - v))
    (hvnext_eq : vnext = v - (1 / 2 : ℝ) * ((2 * k + 1) * unext - k * u))
    (hxBar_next : wnext = (-k / 2) * w + ((k + 2) / 2) * unext) :
    unext ≤ -1 ∧ 0 < vnext ∧ wnext ≤ 3 * unext ∧ vnext ≤ -3 * wnext := by
  have hw_le3 : w ≤ -3 := by linarith
  have humd_ge : (k - 1) / 3 * (-w) ≤ (-k / 2) * w + ((k + 2) / 2) * u := by
    have hku : ((k + 2) / 2) * (3 * u) ≤ ((k + 2) / 2) * 0 := by nlinarith
    nlinarith
  have hdiff_ge : (k - 10) / 3 * (-w) ≤ ((-k / 2) * w + ((k + 2) / 2) * u) - v := by nlinarith
  have hcoeff_pos : 0 < (k + 1) / 4 * ((k - 10) / 3) := by
    have : 0 < k + 1 := by linarith
    have : 0 < k - 10 := by linarith
    positivity
  have hunext_bound : -unext ≥ -u + (k + 1) / 4 * ((k - 10) / 3) * (-w) := by
    have h1 : (k + 1) / 4 * ((k - 10) / 3 * (-w)) ≤
        (k + 1) / 4 * (((-k / 2) * w + ((k + 2) / 2) * u) - v) :=
      mul_le_mul_of_nonneg_left hdiff_ge (by linarith)
    linarith
  have hunext_le : unext ≤ -1 := by
    have h1 : 0 ≤ (k + 1) / 4 * ((k - 10) / 3) * (-w) := mul_nonneg hcoeff_pos.le (by linarith)
    linarith
  have hpoly : 12 * (3 * k + 6) ≤ (k + 5) * (k + 1) * (k - 10) := by
    have h1 : 0 ≤ (k - 13) ^ 3 + 35 * (k - 13) ^ 2 + 312 * (k - 13) + 216 := by
      have h13 : 0 ≤ k - 13 := sub_nonneg.mpr hk_ge
      positivity
    linarith
  have hmul_w : (3 * k + 6) * (-w) ≤ (k + 5) * (-unext) := by
    have hkp5 : 0 < k + 5 := by linarith
    have h2 : 12 * (k + 5) * (-unext) ≥ 12 * (k + 5) * ((k + 1) / 4 * ((k - 10) / 3) * (-w)) := by
      have hsub : (k + 1) / 4 * ((k - 10) / 3) * (-w) ≤ -unext := by linarith
      nlinarith
    have h3 : 12 * (k + 5) * ((k + 1) / 4 * ((k - 10) / 3) * (-w)) =
        (k + 5) * (k + 1) * (k - 10) * (-w) := by ring
    have h4 : 12 * (3 * k + 6) * (-w) ≤ (k + 5) * (k + 1) * (k - 10) * (-w) :=
      mul_le_mul_of_nonneg_right hpoly (by linarith)
    nlinarith
  have hunext_2w : 2 * (-w) ≤ -unext := by
    have hcoef : 2 ≤ (k + 1) / 4 * ((k - 10) / 3) := by
      have h1 : 0 ≤ (k - 13) ^ 2 + 17 * (k - 13) + 18 := by
        have h13 : 0 ≤ k - 13 := sub_nonneg.mpr hk_ge
        positivity
      linarith
    nlinarith
  have hvnext_pos : 0 < vnext := by
    have hu_lt : 0 < u - unext := by nlinarith
    have hku : (2 * k + 1) * unext - k * u < 0 := by nlinarith
    linarith
  have hwnext_le3 : wnext ≤ 3 * unext := by
    have hk2_unext : (k + 2) / 2 * (-unext) - k / 2 * (-w) ≥ 3 * (-unext) := by
      have : k / 2 * (-w) ≤ k / 4 * (-unext) := by nlinarith
      nlinarith
    linarith
  have hvnext_le3w : vnext ≤ -3 * wnext := by
    have hv_bound : vnext ≤ 3 * (-w) + ((2 * k + 1) / 2) * (-unext) := by
      have : k * (-u) ≥ 0 := mul_nonneg (by linarith) (by linarith)
      linarith
    have hrhs : 3 * (-w) + ((2 * k + 1) / 2) * (-unext) ≤ -3 * wnext := by
      linarith [hmul_w, hxBar_next]
    exact hv_bound.trans hrhs
  exact ⟨hunext_le, hvnext_pos, hwnext_le3, hvnext_le3w⟩

private lemma literalAppBZ_cone_invariant (m : ℕ) :
    let M := QPInstance.mkEqQP (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      !₂[1, 0] 0
    let sched := literalAppendixBSchedule (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
    let s := pdqpIter M sched (m + 13)
    s.x 0 - 1 ≤ -1 ∧ 0 < s.y 0 - 1 ∧ s.xBar 0 - 1 ≤ 3 * (s.x 0 - 1) ∧
      s.y 0 - 1 ≤ -3 * (s.xBar 0 - 1) := by
  induction m with
  | zero =>
    have h13 := pdqpIter_mkEqQP_eq_literalAppBZSeq 13
    have hcone := literalAppBZSeq_13_cone
    have hd_pos : (0 : ℝ) < ((literalAppBZSeq 13).2.2.2 : ℝ) := by
      exact_mod_cast literalAppBZSeq_d_pos 13
    dsimp only at h13 hcone ⊢
    rcases h13 with ⟨hx, hy, hxBar⟩
    rcases hcone with ⟨hu, hv, hw, hvw⟩
    have huR : ((literalAppBZSeq 13).1 : ℝ) ≤ -((literalAppBZSeq 13).2.2.2 : ℝ) := by
      exact_mod_cast hu
    have hvR : (0 : ℝ) < ((literalAppBZSeq 13).2.1 : ℝ) := by exact_mod_cast hv
    have hwR : ((literalAppBZSeq 13).2.2.1 : ℝ) ≤ 3 * ((literalAppBZSeq 13).1 : ℝ) := by
      exact_mod_cast hw
    have hvwR : ((literalAppBZSeq 13).2.1 : ℝ) ≤ -3 * ((literalAppBZSeq 13).2.2.1 : ℝ) := by
      exact_mod_cast hvw
    rw [hx, hy, hxBar]
    refine ⟨?_, div_pos hvR hd_pos, ?_, ?_⟩
    · exact (div_le_iff₀ hd_pos).mpr (by linarith)
    · rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hwR hd_pos.le
    · rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hvwR hd_pos.le
  | succ m ih =>
    rcases ih with ⟨ihx, ihy, ihw, ihvw⟩
    let M := QPInstance.mkEqQP (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      !₂[1, 0] 0
    let sched := literalAppendixBSchedule (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
    let k : ℕ := m + 13
    let s := pdqpIter M sched k
    have hbeta : sched.beta k = ((k : ℝ) + 2) / 2 := literalAppendixBSchedule_beta _ _ _ _
    have heta : sched.eta k = ((k : ℝ) + 1) / 4 := by
      rw [literalAppendixBSchedule_eta, norm_one_fin2]; ring
    have htheta : sched.theta k = (k : ℝ) / ((k : ℝ) + 1) :=
      literalAppendixBSchedule_theta _ _ _ _
    have htau : sched.tau k = ((k : ℝ) + 1) / 2 := by
      rw [literalAppendixBSchedule_tau, norm_one_fin2]; ring
    have hk_ge : (13 : ℝ) ≤ (k : ℝ) := by
      have : 13 ≤ k := Nat.le_add_left 13 m
      exact_mod_cast this
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by linarith
    have hx_next : (pdqpIter M sched (k + 1)).x 0 - 1 =
        (s.x 0 - 1) - (((k : ℝ) + 1) / 4) *
          (((-(k : ℝ) / 2) * (s.xBar 0 - 1) + (((k : ℝ) + 2) / 2) * (s.x 0 - 1)) -
            (s.y 0 - 1)) := by
      rw [pdqpIter_succ, pdqpStep_x_eq_reluBoxProj, QPInstance.mkEqQP_reluBoxProj]
      change s.x 0 - sched.eta k * ((M.Q *ᵥ (pdqpMidpoint (sched.beta k) s).ofLp) 0 +
        M.c 0 - (M.Aᵀ *ᵥ s.y.ofLp) 0) - 1 = _
      simp only [M, QPInstance.mkEqQP_Q, QPInstance.mkEqQP_c, QPInstance.mkEqQP_A,
        Matrix.one_mulVec, Matrix.transpose_one, PiLp.zero_apply, add_zero]
      rw [pdqpMidpoint_apply, hbeta, heta]
      ring
    have hy_next : (pdqpIter M sched (k + 1)).y 0 - 1 =
        (s.y 0 - 1) - (((k : ℝ) + 1) / 2) *
          (((k : ℝ) / ((k : ℝ) + 1)) * (((pdqpIter M sched (k + 1)).x 0 - 1) - (s.x 0 - 1)) +
            ((pdqpIter M sched (k + 1)).x 0 - 1)) := by
      rw [pdqpIter_succ, pdqpStep_y_eq_reluDualProj, QPInstance.mkEqQP_reluDualProj]
      dsimp only
      rw [← pdqpIter_succ]
      change s.y 0 + sched.tau k * (M.b 0 - (M.A *ᵥ (sched.theta k •
        ((pdqpIter M sched (k + 1)).x - s.x) + (pdqpIter M sched (k + 1)).x).ofLp) 0) - 1 = _
      simp only [M, QPInstance.mkEqQP_b, QPInstance.mkEqQP_A, Matrix.one_mulVec,
        WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Fin.isValue]
      change s.y 0 + sched.tau k * (1 - (sched.theta k * ((pdqpIter M sched (k + 1)).x 0 - s.x 0) +
        (pdqpIter M sched (k + 1)).x 0)) - 1 = _
      rw [htau, htheta]
      ring
    have hvnext_eq : (pdqpIter M sched (k + 1)).y 0 - 1 =
        (s.y 0 - 1) - (1 / 2 : ℝ) *
          ((2 * (k : ℝ) + 1) * ((pdqpIter M sched (k + 1)).x 0 - 1) - (k : ℝ) * (s.x 0 - 1)) := by
      rw [hy_next]
      field_simp [hk1_ne]
      ring
    have hxBar_next : (pdqpIter M sched (k + 1)).xBar 0 - 1 =
        (-(k : ℝ) / 2) * (s.xBar 0 - 1) +
          (((k : ℝ) + 2) / 2) * ((pdqpIter M sched (k + 1)).x 0 - 1) := by
      rw [pdqpIter_succ, pdqpStep_xBar, ← pdqpIter_succ]
      change (1 - sched.beta k) * s.xBar 0 +
        sched.beta k * (pdqpIter M sched (k + 1)).x 0 - 1 = _
      rw [hbeta]
      ring
    exact literalAppB_real_cone_step hk_ge ihx ihy ihw ihvw hx_next hvnext_eq hxBar_next

/-- Concrete strictly convex equality-constrained QP showing that on
`QPInstance.mkEqQP 1 1 !₂[1, 0] 0` with unique KKT solution `(!₂[1, 0], !₂[1, 0])`, the
un-restarted single-loop `pdqpIter` trajectory under `literalAppendixBSchedule` with $K = 1$
fails to converge to $(x^*, y^*)$ (remaining $\le 0$ in coordinate $0$ for all $k \ge 13$). -/
theorem not_tendsto_literalAppendixB_eqQP_fin2 :
    ∃ (M : QPInstance 2 2) (K : ℕ) (xStar yStar : EuclideanSpace ℝ (Fin 2)),
      M.IsConvex ∧ M.Q.PosDef ∧ 0 < ‖M.A‖ ∧ 1 ≤ K ∧ ‖M.Q‖ / ‖M.A‖ ≤ (K : ℝ) ∧
      M.IsKKTPoint xStar yStar 0 0 ∧ M.IsPrimalOptimal xStar ∧
      (∀ k : ℕ, 13 ≤ k → (pdqpIter M (literalAppendixBSchedule M.Q M.A K) k).x 0 ≤ 0) ∧
      ¬ Filter.Tendsto
        (fun k ↦ ((pdqpIter M (literalAppendixBSchedule M.Q M.A K) k).x,
                  (pdqpIter M (literalAppendixBSchedule M.Q M.A K) k).y))
        Filter.atTop (nhds (xStar, yStar)) := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let M : QPInstance 2 2 := QPInstance.mkEqQP Q A b 0
  let xStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let yStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hQ : M.Q.PosDef := by rw [show M.Q = 1 by simp [M, Q]]; exact posDef_one_fin2
  have hConv : M.IsConvex :=
    M.isConvex_iff.mpr ⟨hQ.posSemidef, M.isWellFormed_iff.mpr fun _ h _ ↦ by simp [M] at h⟩
  have hA_pos : 0 < ‖M.A‖ := by rw [show M.A = 1 by simp [M, A], norm_one_fin2]; norm_num
  have hQA_le : ‖M.Q‖ / ‖M.A‖ ≤ ((1 : ℕ) : ℝ) := by
    rw [show M.Q = 1 by simp [M, Q], show M.A = 1 by simp [M, A], norm_one_fin2]; norm_num
  have hKKT : M.IsKKTPoint xStar yStar 0 0 := by
    rw [M.isKKTPoint_iff, M.isPrimalFeasible_iff, M.inPrimalBox_iff,
      M.satisfiesLinearConstraints_iff, M.isDualVarFeasible_iff]
    refine ⟨⟨⟨fun _ h ↦ by simp [M] at h, fun _ h ↦ by simp [M] at h⟩,
      fun j ↦ by fin_cases j <;> simp [M, A, b, xStar]⟩,
      ⟨fun _ h ↦ by simp [M] at h, fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ ↦ le_rfl,
        fun _ _ ↦ rfl⟩,
      by ext i; fin_cases i <;> simp [M, Q, A, xStar, yStar],
      by simp [M, A, b, xStar, yStar]⟩
  have hOpt : M.IsPrimalOptimal xStar := by
    rw [M.isPrimalOptimal_iff]
    refine ⟨((M.isKKTPoint_iff xStar yStar).mp hKKT).1, fun x' hx' ↦ ?_⟩
    have hAx0 := (M.satisfiesLinearConstraints_iff.mp (M.isPrimalFeasible_iff.mp hx').2) 0
    simp only [M, QPInstance.mkEqQP_isIneq, Bool.false_eq_true, ite_false, QPInstance.mkEqQP_A,
      QPInstance.mkEqQP_b, A, b, Matrix.one_mulVec] at hAx0
    have hx'0 : x' 0 = 1 := by simpa using hAx0
    rw [M.primalObj_eq_inner, M.primalObj_eq_inner]
    simp only [M, QPInstance.mkEqQP_Q, QPInstance.mkEqQP_c, Q, Matrix.one_mulVec,
      WithLp.ofLp_zero, Fin.sum_univ_two, dotProduct, Pi.zero_apply, zero_mul, add_zero, xStar]
    have h0 : (x' 0) ^ 2 = 1 := by rw [hx'0]; ring
    have hxStar0 : (![1, 0] : Fin 2 → ℝ) 0 = 1 := rfl
    have hxStar1 : (![1, 0] : Fin 2 → ℝ) 1 = 0 := rfl
    rw [hxStar0, hxStar1]
    nlinarith [sq_nonneg (x' 1)]
  have hLe0 : ∀ k : ℕ, 13 ≤ k → (pdqpIter M (literalAppendixBSchedule M.Q M.A 1) k).x 0 ≤ 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hcone := (literalAppBZ_cone_invariant m).1
    have hMeq : M = QPInstance.mkEqQP (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) !₂[1, 0] 0 := rfl
    have hQeq : M.Q = (1 : Matrix (Fin 2) (Fin 2) ℝ) := QPInstance.mkEqQP_Q _ _ _ _
    have hAeq : M.A = (1 : Matrix (Fin 2) (Fin 2) ℝ) := QPInstance.mkEqQP_A _ _ _ _
    rw [hMeq, hQeq, hAeq]
    linarith
  have hNotTen : ¬ Filter.Tendsto
      (fun k ↦ ((pdqpIter M (literalAppendixBSchedule M.Q M.A 1) k).x,
                (pdqpIter M (literalAppendixBSchedule M.Q M.A 1) k).y))
      Filter.atTop (nhds (xStar, yStar)) := by
    intro hTen
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hTen 1 one_pos
    have hge1 : 1 ≤ dist ((pdqpIter M (literalAppendixBSchedule M.Q M.A 1) (max N 13)).x,
        (pdqpIter M (literalAppendixBSchedule M.Q M.A 1) (max N 13)).y) (xStar, yStar) := by
      have hx0 := hLe0 (max N 13) (le_max_right N 13)
      have hcoord : 1 ≤ ‖((pdqpIter M (literalAppendixBSchedule M.Q M.A 1)
          (max N 13)).x - xStar) 0‖ := by
        rw [Real.norm_eq_abs, PiLp.sub_apply]
        have hxS : xStar 0 = 1 := by simp [xStar]
        rw [hxS]
        exact le_abs.mpr (Or.inr (by linarith))
      have hx_norm : ‖((pdqpIter M (literalAppendixBSchedule M.Q M.A 1)
          (max N 13)).x - xStar) 0‖ ≤
          ‖(pdqpIter M (literalAppendixBSchedule M.Q M.A 1) (max N 13)).x - xStar‖ :=
        PiLp.norm_apply_le _ 0
      have hprod : ‖(pdqpIter M (literalAppendixBSchedule M.Q M.A 1) (max N 13)).x - xStar‖ ≤
          ‖((pdqpIter M (literalAppendixBSchedule M.Q M.A 1) (max N 13)).x,
            (pdqpIter M (literalAppendixBSchedule M.Q M.A 1) (max N 13)).y) -
            (xStar, yStar)‖ :=
        le_max_left _ _
      rw [dist_eq_norm]
      linarith
    have hlt1 := hN (max N 13) (le_max_left N 13)
    linarith
  exact ⟨M, 1, xStar, yStar, hConv, hQ, hA_pos, le_rfl, hQA_le, hKKT, hOpt, hLe0, hNotTen⟩

/-- Counterexample refuting the literal iteration-complexity formula
$k(\varepsilon) = \lfloor \frac{1}{C} \log_\rho \varepsilon \rfloor + 1$ at Appendix B line 1370:
for $C = 2$, $\rho = 1 / 2$, and $\varepsilon = 1 / 2$, the literal formula outputs $k = 1$, yet
$C \rho^1 = 1 > 1 / 2 = \varepsilon$. -/
theorem exists_literal_step_count_counterexample :
    ∃ (C ρ ε : ℝ), 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < ε ∧ ε < 1 ∧
      ε < C * ρ ^ (Int.toNat ⌊(1 / C) * Real.logb ρ ε⌋ + 1) := by
  refine ⟨2, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hlog : Real.logb (1 / 2 : ℝ) (1 / 2 : ℝ) = 1 := by
    rw [Real.logb, div_self (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))]
  rw [hlog]
  norm_num

/-- Sharp iteration-count bound repairing Appendix B line 1370: for $C > 0$, $0 < \rho < 1$, and
$0 < \varepsilon$, every $k \ge \lceil \log_\rho(\varepsilon / C) \rceil$ satisfies
$C \rho^k \le \varepsilon$. -/
theorem sharp_step_count_le_eps {C ρ ε : ℝ} (hC : 0 < C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hε : 0 < ε) {k : ℕ} (hk : Nat.ceil (Real.logb ρ (ε / C)) ≤ k) :
    C * ρ ^ k ≤ ε := by
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hlog_inv_pos : 0 < -Real.log ρ := neg_pos.mpr hlogρ_neg
  have hceil : Real.logb ρ (ε / C) ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hlog_eq : Real.logb ρ (ε / C) = Real.log (ε / C) / Real.log ρ := rfl
  rw [hlog_eq] at hceil
  have hmul : (k : ℝ) * Real.log ρ ≤ Real.log (ε / C) := by
    have h1 : -(Real.log (ε / C)) / (-Real.log ρ) ≤ (k : ℝ) := by
      calc -(Real.log (ε / C)) / (-Real.log ρ)
          = Real.log (ε / C) / Real.log ρ := by ring
        _ ≤ (k : ℝ) := hceil
    have h2 : -(Real.log (ε / C)) ≤ (k : ℝ) * (-Real.log ρ) := (div_le_iff₀ hlog_inv_pos).mp h1
    linarith
  have hlog_pow : Real.log (ρ ^ k) ≤ Real.log (ε / C) := by
    rwa [Real.log_pow]
  have hpow_le : ρ ^ k ≤ ε / C :=
    (Real.log_le_log_iff (pow_pos hρ0 k) (div_pos hε hC)).mp hlog_pow
  exact (le_div_iff₀' hC).mp hpow_le

end SourceErrataWitnesses

end Papers.arxiv_2412_01051
