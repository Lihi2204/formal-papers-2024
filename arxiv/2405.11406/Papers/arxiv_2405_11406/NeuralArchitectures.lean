module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingdong Zhang, Luan Yang, Qunxi Zhu, Wei
   Lin, "FESSNC: Fast Exponentially Stable and Safe Neural Controller", arXiv:2405.11406,
   https://arxiv.org/abs/2405.11406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2405_11406.ModelsDefs
import Papers.arxiv_2405_11406.Defs

/-!
# Canonical Neural Architecture Guarantees and Counterexamples (`arXiv:2405.11406`)

Smoothness, convexity, class-`K`, non-class-`K` failure certificates, and bounded-domain
Lipschitz guarantees for the neural parameterizations on `Optimization.Ficnn` and
`TauCeti.Neuromanifold.MLPSpec` in `arXiv:2405.11406` (*"FESSNC: Fast Exponentially Stable and
Safe Neural Controller"*), under standard Lean axioms.

## Main declarations

- **Activations**: `continuous_eluActivation`, `strictMono_eluActivation`,
  `gt_neg_one_eluActivation`, `eluActivation_add_one_pos`, `lipschitzWith_relu`,
  `lipschitzWith_eluActivation`.
- **ICNN potentials**: `icnnPotential_zero`, `icnnPotential_eq_last_hidden`,
  `icnnPotential_lower_bound`, `icnnPotential_nonneg`,
  `convexOn_icnnPotential_coord`, `convexOn_icnnPotential`, `contDiff_icnnPotential`.
- **Monotonic integral class-`K` architectures**: `hasStrictDerivAt_monotonicIntegralClassK`,
  `isClassK_monotonicIntegralClassK`, `isClassK_umnnClassK`, `mlpClassK_zero_param`,
  `mlpClassK_neg_bias_not_isClassK`.
- **Zero-equilibrium masked MLP controllers**: `maskedZeroEquilibriumControl_zero`,
  `mlpZeroEquilibriumControl_zero`, `lipschitzOnWith_maskedZeroEquilibriumControl`,
  `lipschitzWith_mlp_evalPrefix`, `lipschitzOnWith_mlpZeroEquilibriumControl`.

## Source correspondence & formalization notes

Anchored to `main.tex` (`arXiv:2405.11406`): Section 4.1 and Appendix B.1. `icnnPotential` uses the
canonical `Optimization.Ficnn` carrier (whose affine output layer strictly generalizes
`main.tex:978`'s `p(x) ≡ z_k`, specialized verbatim in `icnnPotential_eq_last_hidden`).
`mlpClassK_zero_param` and `mlpClassK_neg_bias_not_isClassK` certify that Appendix B.1
(`main.tex:989`) omits the `+ 1` shift on `ELU` needed for `ODE.IsClassK` (`isClassK_umnnClassK`
verifies the positive integrand of Section 4.1 `main.tex:434`); see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_11406

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Gradient Topology Matrix RealInnerProductSpace

section NeuralArchitectureProperties

/-- Global continuity of `eluActivation`. -/
theorem continuous_eluActivation : Continuous eluActivation := by
  rw [show eluActivation = fun s : ℝ ↦ if 0 ≤ s then s else Real.exp s - 1 from
    funext eluActivation_def]
  exact Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    fun s hs ↦ by subst hs; simp

/-- Strict monotonicity of `eluActivation` across all of `ℝ`. -/
theorem strictMono_eluActivation : StrictMono eluActivation := fun a b hab ↦ by
  by_cases ha : 0 ≤ a
  · rw [eluActivation_of_nonneg ha, eluActivation_of_nonneg (ha.trans hab.le)]; exact hab
  · push Not at ha; by_cases hb : 0 ≤ b
    · rw [eluActivation_of_neg ha, eluActivation_of_nonneg hb]
      linarith [show Real.exp a < 1 by simpa using Real.exp_lt_exp.mpr ha]
    · push Not at hb; rw [eluActivation_of_neg ha, eluActivation_of_neg hb]
      linarith [Real.exp_lt_exp.mpr hab]

/-- Strict lower bound `-1 < eluActivation s` for every `s : ℝ`. -/
theorem gt_neg_one_eluActivation (s : ℝ) : -1 < eluActivation s := by
  by_cases hs : 0 ≤ s
  · rw [eluActivation_of_nonneg hs]; linarith
  · push Not at hs; rw [eluActivation_of_neg hs]; linarith [Real.exp_pos s]

/-- Strict positivity `0 < eluActivation s + 1` of the shifted ELU integrand everywhere. -/
theorem eluActivation_add_one_pos (s : ℝ) : 0 < eluActivation s + 1 := by
  linarith [gt_neg_one_eluActivation s]

/-- Global `1`-Lipschitz property of `Real.relu`. -/
theorem lipschitzWith_relu : LipschitzWith 1 Real.relu := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.relu_def, Real.relu_def, NNReal.coe_one, one_mul]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · simp only [max_eq_right hx, max_eq_right hy]; exact le_rfl
  · simp only [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx]
    exact le_trans (by linarith) (le_abs_self (x - y))
  · simp only [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy]
    exact le_trans (by linarith) (neg_le_abs (x - y))
  · simp only [max_eq_left hx, max_eq_left hy, sub_self, abs_zero, abs_nonneg]

/-- Global `1`-Lipschitz property of `eluActivation`. -/
theorem lipschitzWith_eluActivation : LipschitzWith 1 eluActivation := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  wlog hab : a ≤ b
  · rw [abs_sub_comm (eluActivation a), abs_sub_comm a]
    exact this b a (le_of_not_ge hab)
  have hmono : eluActivation a ≤ eluActivation b := strictMono_eluActivation.monotone hab
  rw [abs_of_nonpos (sub_nonpos.mpr hmono), abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]
  by_cases ha : 0 ≤ a
  · rw [eluActivation_of_nonneg ha, eluActivation_of_nonneg (ha.trans hab)]
  · push Not at ha; by_cases hb : 0 ≤ b
    · rw [eluActivation_of_neg ha, eluActivation_of_nonneg hb]
      linarith [Real.add_one_le_exp a]
    · push Not at hb; rw [eluActivation_of_neg ha, eluActivation_of_neg hb]
      have hsub_le : 1 - Real.exp (a - b) ≤ b - a := by linarith [Real.add_one_le_exp (a - b)]
      have hsub_nn : 0 ≤ 1 - Real.exp (a - b) := by
        linarith [Real.exp_le_one_iff.mpr (sub_nonpos.mpr hab)]
      have hexp_le : Real.exp b ≤ 1 := Real.exp_le_one_iff.mpr hb.le
      have hfact : Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
      nlinarith [Real.exp_pos b]

/-- Zero-anchoring `icnnPotential σ ε net 0 = 0` whenever `σ 0 = 0`. -/
theorem icnnPotential_zero {k d : ℕ} {width : Fin (k + 1) → ℕ} {σ : ℝ → ℝ} (hσ0 : σ 0 = 0)
    (ε : ℝ) (net : Optimization.Ficnn d 1 width) : icnnPotential σ ε net 0 = 0 := by
  rw [icnnPotential_apply, show (0 : EuclideanSpace ℝ (Fin d)).ofLp = 0 from rfl, sub_self, hσ0,
    norm_zero]; ring

/-- Exact specialization of `icnnPotential` to `main.tex:978`'s `p(x) ≡ z_k` when the affine output
layer of `Optimization.Ficnn` has unit weight, zero skip matrix, and zero bias. -/
theorem icnnPotential_eq_last_hidden {k d : ℕ} {width : Fin (k + 1) → ℕ}
    (hlast : width (Fin.last k) = 1) (σ : ℝ → ℝ) (ε : ℝ) (net : Optimization.Ficnn d 1 width)
    (houtW : net.outWeight = fun _ _ ↦ 1) (houtS : net.outSkip = 0) (houtB : net.outBias = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    icnnPotential σ ε net x =
      σ (net.evalHidden σ x.ofLp (Fin.last k) (Fin.cast hlast.symm 0) -
        net.evalHidden σ 0 (Fin.last k) (Fin.cast hlast.symm 0)) + ε * ‖x‖ ^ 2 := by
  have heval : ∀ y : Fin d → ℝ, net.evalScalar σ y =
      net.evalHidden σ y (Fin.last k) (Fin.cast hlast.symm 0) := fun y ↦ by
    rw [Optimization.Ficnn.evalScalar_def, Optimization.Ficnn.eval_apply, houtW, houtS, houtB]
    simp only [Matrix.zero_mulVec, add_zero, Pi.add_apply, Pi.zero_apply, Matrix.mulVec,
      dotProduct]
    have hsum : ∀ f : Fin (width (Fin.last k)) → ℝ,
        (∑ j, 1 * f j) = f (Fin.cast hlast.symm 0) := fun f ↦ by
      rw [← Equiv.sum_comp (finCongr hlast).symm]
      simp [finCongr]
    exact hsum _
  rw [icnnPotential_apply, heval, heval]

/-- Quadratic lower bound `ε * ‖x‖ ^ 2 ≤ icnnPotential σ ε net x` when `σ` is nonnegative. -/
theorem icnnPotential_lower_bound {k d : ℕ} {width : Fin (k + 1) → ℕ} {σ : ℝ → ℝ}
    (hσ : ∀ s, 0 ≤ σ s) (ε : ℝ) (net : Optimization.Ficnn d 1 width)
    (x : EuclideanSpace ℝ (Fin d)) : ε * ‖x‖ ^ 2 ≤ icnnPotential σ ε net x := by
  rw [icnnPotential_apply]; linarith [hσ (net.evalScalar σ x.ofLp - net.evalScalar σ 0)]

/-- Nonnegativity of `icnnPotential` for nonnegative `σ` and `0 ≤ ε`. -/
theorem icnnPotential_nonneg {k d : ℕ} {width : Fin (k + 1) → ℕ} {σ : ℝ → ℝ}
    (hσ : ∀ s, 0 ≤ σ s) {ε : ℝ} (hε : 0 ≤ ε) (net : Optimization.Ficnn d 1 width)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ icnnPotential σ ε net x :=
  (mul_nonneg hε (sq_nonneg ‖x‖)).trans (icnnPotential_lower_bound hσ ε net x)

private theorem convexOn_sq_real : ConvexOn ℝ Set.univ (fun s : ℝ ↦ s ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    linear_combination (a * x ^ 2 + b * y ^ 2) * hab.symm
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-- Coordinate-space convexity of `icnnPotential` on `Fin d → ℝ`. -/
theorem convexOn_icnnPotential_coord {k d : ℕ} {width : Fin (k + 1) → ℕ}
    {σ : ℝ → ℝ} {ε : ℝ} {net : Optimization.Ficnn d 1 width}
    (hW : net.IsNonnegWeights) (hσ_conv : ConvexOn ℝ Set.univ σ) (hσ_mono : Monotone σ)
    (hε : 0 ≤ ε) : ConvexOn ℝ Set.univ
      (fun x : Fin d → ℝ ↦ icnnPotential σ ε net ((WithLp.equiv 2 (Fin d → ℝ)).symm x)) := by
  have hev := net.convexOn_evalScalar hW hσ_conv hσ_mono
  have hsub : ConvexOn ℝ Set.univ (fun x : Fin d → ℝ ↦ net.evalScalar σ x - net.evalScalar σ 0) :=
    ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ by
      have h1 := hev.2 hx hy ha hb hab
      have hc : a * net.evalScalar σ 0 + b * net.evalScalar σ 0 = net.evalScalar σ 0 := by
        linear_combination net.evalScalar σ 0 * hab
      simp only [smul_eq_mul] at h1 ⊢; linarith⟩
  have hsq : ConvexOn ℝ Set.univ (fun x : Fin d → ℝ ↦ ∑ i : Fin d, x i ^ 2) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
      refine (Finset.sum_le_sum fun i _ ↦ convexOn_sq_real.2 trivial trivial ha hb hab).trans_eq ?_
      simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]⟩
  have heq : (fun x : Fin d → ℝ ↦ icnnPotential σ ε net ((WithLp.equiv 2 (Fin d → ℝ)).symm x)) =
      fun x ↦ σ (net.evalScalar σ x - net.evalScalar σ 0) + ε * ∑ i : Fin d, x i ^ 2 := by
    ext x; rw [icnnPotential_apply, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [heq]; exact (Optimization.convexOn_comp_monotone hσ_conv hσ_mono hsub).add (hsq.smul hε)

/-- Convexity of `icnnPotential` directly on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_icnnPotential {k d : ℕ} {width : Fin (k + 1) → ℕ}
    {σ : ℝ → ℝ} {ε : ℝ} {net : Optimization.Ficnn d 1 width}
    (hW : net.IsNonnegWeights) (hσ_conv : ConvexOn ℝ Set.univ σ) (hσ_mono : Monotone σ)
    (hε : 0 ≤ ε) : ConvexOn ℝ Set.univ (icnnPotential σ ε net) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := (convexOn_icnnPotential_coord hW hσ_conv hσ_mono hε).2
    (x := x.ofLp) trivial (y := y.ofLp) trivial ha hb hab
  dsimp only at h
  rwa [show (WithLp.equiv 2 (Fin d → ℝ)).symm (a • x.ofLp + b • y.ofLp) = a • x + b • y from rfl,
    show (WithLp.equiv 2 (Fin d → ℝ)).symm x.ofLp = x from rfl,
    show (WithLp.equiv 2 (Fin d → ℝ)).symm y.ofLp = y from rfl] at h

private theorem contDiff_ficnn_evalHidden {k d nOut : ℕ} {width : Fin (k + 1) → ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (net : Optimization.Ficnn d nOut width)
    (l : Fin (k + 1)) : ContDiff ℝ 2 (fun x : Fin d → ℝ ↦ net.evalHidden σ x l) := by
  induction l using Fin.induction with
  | zero => rw [contDiff_pi]; intro i
            simp only [Optimization.Ficnn.evalHidden_zero, Pi.add_apply, Matrix.mulVec, dotProduct]
            fun_prop
  | succ l ih =>
    rw [contDiff_pi]; intro i; have ih_coord := contDiff_pi.mp ih
    simp only [Optimization.Ficnn.evalHidden_succ, Pi.add_apply, Matrix.mulVec, dotProduct]
    fun_prop

/-- `C²` regularity of `icnnPotential` whenever the activation `σ` is `C²`. -/
theorem contDiff_icnnPotential {k d : ℕ} {width : Fin (k + 1) → ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (ε : ℝ) (net : Optimization.Ficnn d 1 width) :
    ContDiff ℝ 2 (icnnPotential σ ε net) := by
  have hh := contDiff_pi.mp (contDiff_ficnn_evalHidden hσ net (Fin.last k))
  have heval_coord : ContDiff ℝ 2 (net.evalScalar σ) := by
    rw [show net.evalScalar σ = fun x : Fin d → ℝ ↦
      (net.outWeight *ᵥ net.evalHidden σ x (Fin.last k) + net.outSkip *ᵥ x + net.outBias) 0 by
        ext x; rw [Optimization.Ficnn.evalScalar_def, Optimization.Ficnn.eval_apply]]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]; fun_prop
  have heval : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ net.evalScalar σ x.ofLp) := by
    change ContDiff ℝ 2 (net.evalScalar σ ∘ (EuclideanSpace.equiv (Fin d) ℝ))
    exact heval_coord.comp (EuclideanSpace.equiv (Fin d) ℝ).contDiff
  have hnorm : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) =
      fun x ↦ ∑ i : Fin d, ((EuclideanSpace.equiv (Fin d) ℝ x) i) ^ 2 by
        ext x; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]]; fun_prop
  rw [icnnPotential_def]; fun_prop

/-- Strict derivative of `monotonicIntegralClassK q` equals `q` everywhere for continuous `q`. -/
theorem hasStrictDerivAt_monotonicIntegralClassK {q : ℝ → ℝ} (hq : Continuous q) (x : ℝ) :
    HasStrictDerivAt (monotonicIntegralClassK q) (q x) x := by
  rw [monotonicIntegralClassK_def]; exact hq.integral_hasStrictDerivAt 0 x

/-- Class-`K`, `C¹` smoothness, and local upper-linear growth of `monotonicIntegralClassK q` for
any continuous integrand `q` that is strictly positive on `[0, ∞)`. -/
theorem isClassK_monotonicIntegralClassK {q : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_pos : ∀ s ≥ 0, 0 < q s) :
    ODE.IsClassK (monotonicIntegralClassK q) ∧ ContDiff ℝ 1 (monotonicIntegralClassK q) ∧
      ∀ R : ℝ, 0 < R → ∃ K : ℝ, 0 < K ∧ ∀ s ∈ Set.Icc 0 R,
        monotonicIntegralClassK q s ≤ K * s := by
  have hderiv : ∀ x, HasDerivAt (monotonicIntegralClassK q) (q x) x := fun x ↦
    (hasStrictDerivAt_monotonicIntegralClassK hq_cont x).hasDerivAt
  have hdiff : Differentiable ℝ (monotonicIntegralClassK q) := fun x ↦ (hderiv x).differentiableAt
  have hderiv_eq : deriv (monotonicIntegralClassK q) = q := funext fun x ↦ (hderiv x).deriv
  have hC1 : ContDiff ℝ 1 (monotonicIntegralClassK q) :=
    contDiff_one_iff_deriv.mpr ⟨hdiff, hderiv_eq.symm ▸ hq_cont⟩
  have hzero : monotonicIntegralClassK q 0 = 0 := by simp
  have hstrict : StrictMonoOn (monotonicIntegralClassK q) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hdiff.continuous.continuousOn fun x hx ↦ by
      rw [interior_Ici] at hx; rw [hderiv_eq]; exact hq_pos x hx.le
  refine ⟨⟨hdiff.continuous.continuousOn, hzero, hstrict⟩, hC1, fun R hR ↦ ?_⟩
  obtain ⟨xMax, hxMax_mem, hxMax_ge⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), Set.left_mem_Icc.mpr hR.le⟩ hq_cont.continuousOn
  refine ⟨q xMax, hq_pos xMax hxMax_mem.1, fun s hs ↦ ?_⟩
  let g : ℝ → ℝ := (fun t ↦ q xMax * t) - monotonicIntegralClassK q
  have hg_deriv : ∀ t, HasDerivAt g (q xMax - q t) t := fun t ↦
    (by simpa [mul_one] using (hasDerivAt_id t).const_mul (q xMax) :
      HasDerivAt (fun r : ℝ ↦ q xMax * r) (q xMax) t).sub (hderiv t)
  have hg0 : g 0 ≤ g s := monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hg_deriv t).deriv]; exact sub_nonneg.mpr (hxMax_ge (interior_subset ht)))
    (Set.left_mem_Icc.mpr hR.le) hs hs.1
  simp only [g, Pi.sub_apply, mul_zero, hzero, sub_zero] at hg0; linarith

private theorem continuous_mlp_evalPrefix {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hact : ∀ j : Fin (L - 1), Continuous (A.activation j))
    (θ : A.Parameters) (i : Fin (L + 1)) :
    Continuous (fun x : Fin (A.width 0) → ℝ ↦ A.evalPrefix θ x i) := by
  induction i using Fin.induction with
  | zero => simp only [TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero]; fun_prop
  | succ i ih =>
    have hlayer : Continuous (A.layerActivation i) := by
      by_cases hi : i.val + 1 < L
      · rw [TauCeti.Neuromanifold.MLPSpec.layerActivation_of_lt A i hi]; exact hact ⟨i.1, by omega⟩
      · rw [TauCeti.Neuromanifold.MLPSpec.layerActivation_of_val_add_one_eq A i (by omega)]
        exact continuous_id
    rw [continuous_pi_iff]; intro j; have ih_c := continuous_pi_iff.mp ih
    simp only [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ, Matrix.mulVec, dotProduct]; fun_prop

/-- Every `umnnClassK` network on canonical `TauCeti.Neuromanifold.MLPSpec` with continuous hidden
activations is a `C¹` global class-`K` function (`ODE.IsClassK`) with local upper-linear bounds. -/
theorem isClassK_umnnClassK (L : ℕ) (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1))
    (hIn : A.width 0 = 1) (hOut : A.width (Fin.last (L + 1)) = 1)
    (hact : ∀ j : Fin L, Continuous (A.activation j)) (θ : A.Parameters) :
    ODE.IsClassK (umnnClassK L A hIn hOut θ) ∧ ContDiff ℝ 1 (umnnClassK L A hIn hOut θ) ∧
      ∀ R : ℝ, 0 < R → ∃ K : ℝ, 0 < K ∧ ∀ s ∈ Set.Icc 0 R,
        umnnClassK L A hIn hOut θ s ≤ K * s := by
  rw [umnnClassK_def]
  have hin : Continuous (fun s : ℝ ↦ (![s] : Fin 1 → ℝ) ∘ Fin.cast hIn) := by
    rw [continuous_pi_iff]; intro i
    simp only [Function.comp_apply, Subsingleton.elim (Fin.cast hIn i) 0, Matrix.cons_val_zero]
    fun_prop
  have hlast := continuous_pi_iff.mp
    (continuous_mlp_evalPrefix A (fun j ↦ hact ⟨j.1, by omega⟩) θ (Fin.last (L + 1)))
    (Fin.cast hOut.symm 0)
  have hreal : Continuous (fun s : ℝ ↦
      A.realize θ ((![s] : Fin 1 → ℝ) ∘ Fin.cast hIn) (Fin.cast hOut.symm 0)) := by
    simp only [TauCeti.Neuromanifold.MLPSpec.realize_def]; exact hlast.comp hin
  have hcont := continuous_eluActivation
  exact isClassK_monotonicIntegralClassK (by fun_prop) fun s _ ↦ eluActivation_add_one_pos _

/-- **Appendix B.1 zero-parameter failure for `mlpClassK` (`main.tex:989`)**: without the `+ 1`
shift inside `ELU`, at `θ = 0` we have `mlpClassK L A hIn hOut 0 x = 0` identically, so
`¬ ODE.IsClassK (mlpClassK L A hIn hOut 0)`. -/
theorem mlpClassK_zero_param (L : ℕ) (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1))
    (hIn : A.width 0 = 1) (hOut : A.width (Fin.last (L + 1)) = 1) :
    (∀ x : ℝ, mlpClassK L A hIn hOut 0 x = 0) ∧ ¬ ODE.IsClassK (mlpClassK L A hIn hOut 0) := by
  have hval : ∀ x : ℝ, mlpClassK L A hIn hOut 0 x = 0 := fun x ↦ by
    have hreal : ∀ s : ℝ,
        A.realize (0 : A.Parameters) (![s] ∘ Fin.cast hIn) (Fin.cast hOut.symm 0) = 0 := fun s ↦ by
      rw [TauCeti.Neuromanifold.MLPSpec.realize_succ]; simp
    simp [mlpClassK_apply, monotonicIntegralClassK_apply, hreal]
  refine ⟨hval, fun hK ↦ ?_⟩
  have hpos := hK.pos zero_lt_one
  rw [hval] at hpos; exact lt_irrefl 0 hpos

/-- **Appendix B.1 negative-bias failure for `mlpClassK` (`main.tex:989`)**: choosing `0` weights
and output bias `-1` makes `mlpClassK L A hIn hOut θ x = (exp (-1) - 1) * x`, which is strictly
decreasing across `ℝ` and fails `ODE.IsClassK`. -/
theorem mlpClassK_neg_bias_not_isClassK (L : ℕ) (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1))
    (hIn : A.width 0 = 1) (hOut : A.width (Fin.last (L + 1)) = 1) :
    let θ : A.Parameters := fun _ ↦ (0, fun _ ↦ -1)
    (∀ x : ℝ, mlpClassK L A hIn hOut θ x = (Real.exp (-1) - 1) * x) ∧
      StrictAnti (mlpClassK L A hIn hOut θ) ∧ ¬ ODE.IsClassK (mlpClassK L A hIn hOut θ) := by
  intro θ
  have hval : ∀ x : ℝ, mlpClassK L A hIn hOut θ x = (Real.exp (-1) - 1) * x := fun x ↦ by
    have hreal : ∀ s : ℝ,
        A.realize θ (![s] ∘ Fin.cast hIn) (Fin.cast hOut.symm 0) = -1 := fun s ↦ by
      rw [TauCeti.Neuromanifold.MLPSpec.realize_succ]; simp [θ]
    simp [mlpClassK_apply, monotonicIntegralClassK_apply, hreal]; ring
  have hneg : Real.exp (-1) - 1 < 0 := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  refine ⟨hval, fun a b hab ↦ ?_, fun hK ↦ ?_⟩
  · rw [hval, hval]; exact mul_lt_mul_of_neg_left hab hneg
  · have hpos := hK.pos zero_lt_one
    rw [hval, mul_one] at hpos; linarith

/-- Unconditional zero-equilibrium preservation `maskedZeroEquilibriumControl nn 0 = 0`. -/
@[simp] theorem maskedZeroEquilibriumControl_zero {d : ℕ}
    (nn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    maskedZeroEquilibriumControl nn 0 = 0 := by ext i; simp

/-- Unconditional zero-equilibrium preservation for `mlpZeroEquilibriumControl`. -/
@[simp] theorem mlpZeroEquilibriumControl_zero {d : ℕ} (L : ℕ)
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1)) (hIn : A.width 0 = d)
    (hOut : A.width (Fin.last (L + 1)) = d) (θ : A.Parameters) :
    mlpZeroEquilibriumControl L A hIn hOut θ 0 = 0 := by ext i; simp

private theorem norm_hadamard_le {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ u i * v i)‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ u i * v i)‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hv : (v i) ^ 2 ≤ ∑ j : Fin d, ‖v j‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖v j‖)) (Finset.mem_univ i)
    rwa [← EuclideanSpace.norm_sq_eq] at hv
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg u) (norm_nonneg v))).2

/-- Quantitative local Lipschitz bound for `maskedZeroEquilibriumControl` on a bounded set `S`. -/
theorem lipschitzOnWith_maskedZeroEquilibriumControl {d : ℕ}
    {nn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d))} {R M K : ℝ≥0}
    (hS : ∀ x ∈ S, ‖x‖ ≤ R) (hM : ∀ x ∈ S, ‖nn x‖ ≤ M)
    (hLip : LipschitzOnWith K nn S) :
    LipschitzOnWith (M + R * K) (maskedZeroEquilibriumControl nn) S := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hdecomp : maskedZeroEquilibriumControl nn x - maskedZeroEquilibriumControl nn y =
      (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ (x - y) i * nn x i) +
        (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ y i * (nn x - nn y) i) := by ext i; simp; ring
  rw [hdecomp]
  have hnn : ‖nn x - nn y‖ ≤ K * ‖x - y‖ := by
    simpa [dist_eq_norm] using hLip.dist_le_mul x hx y hy
  calc ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ (x - y) i * nn x i) +
          (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ y i * (nn x - nn y) i)‖
      ≤ ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ (x - y) i * nn x i)‖ +
          ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ y i * (nn x - nn y) i)‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ * ‖nn x‖ + ‖y‖ * ‖nn x - nn y‖ :=
        add_le_add (norm_hadamard_le _ _) (norm_hadamard_le _ _)
    _ ≤ ‖x - y‖ * M + R * (K * ‖x - y‖) := by
        gcongr
        · exact hM x hx
        · exact hS y hy
    _ = ↑(M + R * K) * ‖x - y‖ := by push_cast; ring

/-- Global Lipschitz continuity of every `TauCeti.Neuromanifold.MLPSpec` prefix evaluation map
when hidden activations are Lipschitz. -/
theorem lipschitzWith_mlp_evalPrefix {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (Kact : Fin (L - 1) → ℝ≥0) (hact : ∀ j : Fin (L - 1), LipschitzWith (Kact j) (A.activation j))
    (θ : A.Parameters) (i : Fin (L + 1)) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x : Fin (A.width 0) → ℝ ↦ A.evalPrefix θ x i) := by
  induction i using Fin.induction with
  | zero =>
    refine ⟨1, fun x y ↦ ?_⟩
    simp [TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero]
  | succ i ih =>
    obtain ⟨Kprev, hKprev⟩ := ih
    have hlayer : ∃ Klay : ℝ≥0, LipschitzWith Klay (A.layerActivation i) := by
      by_cases hi : i.val + 1 < L
      · exact ⟨Kact ⟨i.1, by omega⟩,
          (TauCeti.Neuromanifold.MLPSpec.layerActivation_of_lt A i hi).symm ▸
            hact ⟨i.1, by omega⟩⟩
      · exact ⟨1, (TauCeti.Neuromanifold.MLPSpec.layerActivation_of_val_add_one_eq A i
          (by omega)).symm ▸ LipschitzWith.id⟩
    obtain ⟨Klay, hKlay⟩ := hlayer
    let Mᵢ : ℝ≥0 := Finset.univ.sup fun j : Fin (A.width i.succ) ↦
      ∑ k : Fin (A.width i.castSucc), ‖(θ i).1 j k‖₊
    have haff : LipschitzWith Mᵢ
        (fun y : Fin (A.width i.castSucc) → ℝ ↦ fun j ↦ ((θ i).1 *ᵥ y) j + (θ i).2 j) := by
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
      rw [dist_pi_le_iff (mul_nonneg Mᵢ.coe_nonneg dist_nonneg)]
      intro j
      rw [Real.dist_eq]
      have hsub : ((θ i).1 *ᵥ y₁) j + (θ i).2 j - (((θ i).1 *ᵥ y₂) j + (θ i).2 j) =
          ∑ k : Fin (A.width i.castSucc), (θ i).1 j k * (y₁ k - y₂ k) := by
        simp only [Matrix.mulVec, dotProduct]
        rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      rw [hsub]
      calc |∑ k : Fin (A.width i.castSucc), (θ i).1 j k * (y₁ k - y₂ k)|
          ≤ ∑ k : Fin (A.width i.castSucc), |(θ i).1 j k * (y₁ k - y₂ k)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin (A.width i.castSucc), ‖(θ i).1 j k‖ * dist (y₁ k) (y₂ k) := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, Real.norm_eq_abs, Real.dist_eq]
        _ ≤ ∑ k : Fin (A.width i.castSucc), ‖(θ i).1 j k‖ * dist y₁ y₂ :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (dist_le_pi_dist y₁ y₂ k)
              (norm_nonneg _)
        _ = (∑ k : Fin (A.width i.castSucc), ‖(θ i).1 j k‖) * dist y₁ y₂ :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (Mᵢ : ℝ) * dist y₁ y₂ := by
            refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
            have hle : (∑ k : Fin (A.width i.castSucc), ‖(θ i).1 j k‖₊) ≤ Mᵢ :=
              Finset.le_sup (f := fun j ↦ ∑ k : Fin (A.width i.castSucc), ‖(θ i).1 j k‖₊)
                (Finset.mem_univ j)
            simpa using NNReal.coe_le_coe.mpr hle
    have hcomp_coord : LipschitzWith (Klay * Mᵢ) (fun y : Fin (A.width i.castSucc) → ℝ ↦
        fun j ↦ A.layerActivation i (((θ i).1 *ᵥ y) j + (θ i).2 j)) := by
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
      rw [dist_pi_le_iff (mul_nonneg (Klay * Mᵢ).coe_nonneg dist_nonneg)]
      intro j
      calc dist (A.layerActivation i (((θ i).1 *ᵥ y₁) j + (θ i).2 j))
              (A.layerActivation i (((θ i).1 *ᵥ y₂) j + (θ i).2 j))
          ≤ (Klay : ℝ) * dist (((θ i).1 *ᵥ y₁) j + (θ i).2 j)
              (((θ i).1 *ᵥ y₂) j + (θ i).2 j) := hKlay.dist_le_mul _ _
        _ ≤ (Klay : ℝ) * ((Mᵢ : ℝ) * dist y₁ y₂) :=
            mul_le_mul_of_nonneg_left ((dist_le_pi_dist _ _ j).trans (haff.dist_le_mul y₁ y₂))
              Klay.coe_nonneg
        _ = ↑(Klay * Mᵢ) * dist y₁ y₂ := by push_cast; ring
    refine ⟨Klay * Mᵢ * Kprev, fun x y ↦ ?_⟩
    simpa [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ] using (hcomp_coord.comp hKprev) x y

/-- Bounded-domain Lipschitz continuity of `mlpZeroEquilibriumControl` for any `MLPSpec` with
Lipschitz hidden activations and arbitrary parameter vector `θ`. -/
theorem lipschitzOnWith_mlpZeroEquilibriumControl {d L : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1)) (hIn : A.width 0 = d)
    (hOut : A.width (Fin.last (L + 1)) = d) (Kact : Fin L → ℝ≥0)
    (hact : ∀ j : Fin L, LipschitzWith (Kact j) (A.activation j)) (θ : A.Parameters)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S) :
    ∃ K : ℝ≥0, LipschitzOnWith K (mlpZeroEquilibriumControl L A hIn hOut θ) S := by
  let nn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦
    (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
      A.realize θ (y.ofLp ∘ Fin.cast hIn) (Fin.cast hOut.symm i)
  have hact' : ∀ j : Fin (L + 1 - 1), LipschitzWith (Kact ⟨j.1, by omega⟩) (A.activation j) :=
    fun j ↦ hact ⟨j.1, by omega⟩
  obtain ⟨Kmlp, hKmlp⟩ := lipschitzWith_mlp_evalPrefix A _ hact' θ (Fin.last (L + 1))
  have hin : LipschitzWith 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp ∘ Fin.cast hIn) := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]; intro i
    rw [Function.comp_apply, Function.comp_apply, Real.dist_eq, dist_eq_norm]
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y₁ - y₂) (Fin.cast hIn i)
  let Kout : ℝ≥0 := Real.toNNReal (Real.sqrt d)
  have hout : LipschitzWith Kout (fun v : Fin (A.width (Fin.last (L + 1))) → ℝ ↦
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ v (Fin.cast hOut.symm i)) := by
    refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
    rw [dist_eq_norm]
    have hsq : ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ v₁ (Fin.cast hOut.symm i)) -
          (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ v₂ (Fin.cast hOut.symm i))‖ ^ 2 ≤
        ((Kout : ℝ) * dist v₁ v₂) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖v₁ (Fin.cast hOut.symm i) - v₂ (Fin.cast hOut.symm i)‖ ^ 2
          ≤ ∑ _i : Fin d, (dist v₁ v₂) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs, ← Real.dist_eq]
            exact pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist v₁ v₂ (Fin.cast hOut.symm i)) 2
        _ = (d : ℝ) * (dist v₁ v₂) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ((Kout : ℝ) * dist v₁ v₂) ^ 2 := by
            rw [mul_pow, Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg d)]
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg Kout.coe_nonneg dist_nonneg)).2
  have hnn_lip : LipschitzWith (Kout * (Kmlp * 1)) nn := fun x y ↦ by
    simpa [nn, TauCeti.Neuromanifold.MLPSpec.realize_def] using (hout.comp (hKmlp.comp hin)) x y
  obtain ⟨R₀, hR₀⟩ := hS.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ≥0 := Real.toNNReal (max 0 R₀)
  let M : ℝ≥0 := ‖nn 0‖₊ + (Kout * (Kmlp * 1)) * R
  have hS_norm : ∀ x ∈ S, ‖x‖ ≤ R := fun x hx ↦ by
    have hb := Metric.mem_closedBall.mp (hR₀ hx)
    rw [dist_zero_right] at hb
    rw [Real.coe_toNNReal _ (le_max_left _ _)]
    exact hb.trans (le_max_right _ _)
  have hM_norm : ∀ x ∈ S, ‖nn x‖ ≤ M := fun x hx ↦ by
    have hd := hnn_lip.dist_le_mul x 0
    rw [dist_eq_norm, dist_zero_right] at hd
    have htri : ‖nn x‖ ≤ ‖nn 0‖ + ‖nn x - nn 0‖ := by
      simpa using norm_add_le (nn 0) (nn x - nn 0)
    have h1 := htri.trans (add_le_add le_rfl (hd.trans
      (mul_le_mul_of_nonneg_left (hS_norm x hx) (Kout * (Kmlp * 1)).coe_nonneg)))
    simpa [M] using h1
  refine ⟨M + R * (Kout * (Kmlp * 1)), ?_⟩
  simpa [mlpZeroEquilibriumControl_def, nn] using
    lipschitzOnWith_maskedZeroEquilibriumControl hS_norm hM_norm hnn_lip.lipschitzOnWith

end NeuralArchitectureProperties

end

end Papers.arxiv_2405_11406

end
