module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliy A. Es'kin, Alexey O. Malkhanov,
   Mikhail E. Smorkalov, "Are Two Hidden Layers Still Enough for the Physics-Informed Neural
   Networks?", arXiv:2412.19235, https://arxiv.org/abs/2412.19235, DOI:
   https://doi.org/10.1016/j.jcp.2025.114085. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2412_19235.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Loss Modifications, Causal Weighting, and Multi-Scale Schemes (`arXiv:2412.19235v1`, Section 3)

Formalization of all five training loss modifications developed in Section 3 of Vasiliy A. Es'kin,
Alexey O. Malkhanov, and Mikhail E. Smorkalov, *Are Two Hidden Layers Still Enough for the
Physics-Informed Neural Networks?* (`arXiv:2412.19235v1`,
`Eskin_tinyPINN_2024_arxiv.tex`), under standard Lean axioms:

1. **Right-hand side detaching (`stop_gradient`) and output-layer convexity**: `detachedResidual`,
   `detachedResidualLoss`, and `detachedCompResidualLoss`, diagonal agreement with `odeResidual`
   and `systemResidualLoss`, exact `HasFDerivAt` stop-gradient derivative isolating `∂_x u_θ`
   without differentiating `N_op`, and global convexity (`ConvexOn ℝ Set.univ`) on output-layer
   parameters under frozen hidden weights for any (possibly nonlinear or non-smooth) `N_op`.
2. **Componentwise loss decomposition and `δ`-causal training**: `weightedSystemLoss` and reduction
   to `systemCompositeLoss`, `causalBeta` and `causalICWeight`, `causalPrefixMean`, `causalWeight`
   (`= 1` at index `0`, strictly positive, `≤ 1` for `0 ≤ ε`, and antitone in `ε`),
   `causalUpdateEps`, and exact zero-loss preservation of `causalCompResidualLoss`.
3. **Gradient normalization (GN1 & GN2) and GN2 discrepancy analysis**: parameter Fréchet gradient
   norms `icGradNorm` and `resGradNorm` on `SystemParamSpace n N`, `gn1HatIC`, `gn1HatR`, `emaStep`,
   and the exact GN1 balance identity; `gn2TermGrad` and `gn2HatR`, the repaired GN2 balance
   theorem, general impossibility of the unscaled sum relation for all `n ≥ 1`, and a concrete
   counterexample on a genuine `Real.sigmoid` `SystemPINN 2 1` for `harmonicOp 1 1`.
4. **Second-derivative (`D²`) residual weighting**: `d2WeightFactor`, `d2CausalCompResidualLoss`,
   and `d2VanillaCompResidualLoss`, domination over `causalCompResidualLoss`, reduction at `ε = 0`,
   and exact zero-loss characterizations.
5. **Predicted-solution-based weighting (PSBW) and relative residuals (RR)**: `emaTrajectory` with
   geometric closed form, nonnegativity, strict denominator positivity, stationary convergence for
   `|γ| < 1`, trackers `psbwICScale`, `psbwResScale`, and `rrScale`, and guarded zero-loss
   equivalences and exact scale invariance at `ε₀ = 0` of `psbwICLoss`, `psbwResidualLoss`, and
   `rrResidualLoss`.

## Main declarations

- `Papers.arxiv_2412_19235.detachedResidual`, `Papers.arxiv_2412_19235.detachedResidualLoss`,
  `Papers.arxiv_2412_19235.detachedCompResidualLoss`,
  `Papers.arxiv_2412_19235.detachedResidual_self`,
  `Papers.arxiv_2412_19235.detachedResidualLoss_self`,
  `Papers.arxiv_2412_19235.hasFDerivAt_detachedPointLoss`,
  `Papers.arxiv_2412_19235.convexOn_detachedResidualLoss_withOutParam`.
- `Papers.arxiv_2412_19235.weightedSystemLoss`,
  `Papers.arxiv_2412_19235.weightedSystemLoss_const_eq_systemCompositeLoss`,
  `Papers.arxiv_2412_19235.causalBeta`, `Papers.arxiv_2412_19235.causalICWeight`,
  `Papers.arxiv_2412_19235.causalPrefixMean`, `Papers.arxiv_2412_19235.causalWeight`,
  `Papers.arxiv_2412_19235.causalCompResidualLoss`, `Papers.arxiv_2412_19235.causalWeight_zero`,
  `Papers.arxiv_2412_19235.causalWeight_pos`, `Papers.arxiv_2412_19235.causalWeight_le_one`,
  `Papers.arxiv_2412_19235.antitoneOn_causalWeight`, `Papers.arxiv_2412_19235.causalUpdateEps`,
  `Papers.arxiv_2412_19235.causalCompResidualLoss_eq_zero_iff`.
- `Papers.arxiv_2412_19235.icGradNorm`, `Papers.arxiv_2412_19235.resGradNorm`,
  `Papers.arxiv_2412_19235.icGradNorm_pos_of_eval_ne`, `Papers.arxiv_2412_19235.gn1HatIC`,
  `Papers.arxiv_2412_19235.gn1HatR`, `Papers.arxiv_2412_19235.emaStep`,
  `Papers.arxiv_2412_19235.gn1_balance`, `Papers.arxiv_2412_19235.gn2TermGrad`,
  `Papers.arxiv_2412_19235.gn2HatR`, `Papers.arxiv_2412_19235.gn2_balance_repaired`,
  `Papers.arxiv_2412_19235.gn2HatR_mul_ne_sum`, `Papers.arxiv_2412_19235.gn2HarmonicWitnessPINN`,
  `Papers.arxiv_2412_19235.gn2_harmonic_counterexample`.
- `Papers.arxiv_2412_19235.d2WeightFactor`, `Papers.arxiv_2412_19235.d2CausalCompResidualLoss`,
  `Papers.arxiv_2412_19235.d2VanillaCompResidualLoss`,
  `Papers.arxiv_2412_19235.causalCompResidualLoss_le_d2CausalCompResidualLoss`,
  `Papers.arxiv_2412_19235.d2CausalCompResidualLoss_zero_eps`,
  `Papers.arxiv_2412_19235.d2CausalCompResidualLoss_eq_zero_iff`,
  `Papers.arxiv_2412_19235.d2VanillaCompResidualLoss_eq_zero_iff`.
- `Papers.arxiv_2412_19235.emaTrajectory`, `Papers.arxiv_2412_19235.emaTrajectory_eq_geom_sum`,
  `Papers.arxiv_2412_19235.tendsto_emaTrajectory_const`, `Papers.arxiv_2412_19235.psbwICScale`,
  `Papers.arxiv_2412_19235.psbwResScale`, `Papers.arxiv_2412_19235.rrScale`,
  `Papers.arxiv_2412_19235.psbwICLoss`, `Papers.arxiv_2412_19235.psbwResidualLoss`,
  `Papers.arxiv_2412_19235.rrResidualLoss`, `Papers.arxiv_2412_19235.psbwICLoss_scale_invariant`,
  `Papers.arxiv_2412_19235.psbwResidualLoss_scale_invariant`,
  `Papers.arxiv_2412_19235.rrResidualLoss_scale_invariant`.

## Source correspondence

- Section 3.1 (Eq. (21), lines 841–847): `detachedResidual`, `detachedResidualLoss`,
  `detachedCompResidualLoss`, `detachedResidual_self`, `detachedResidualLoss_self`,
  `hasFDerivAt_detachedPointLoss`, `convexOn_detachedResidualLoss_withOutParam`.
- Section 3.2 (Eqs. (22)–(30), lines 848–873): `weightedSystemLoss`, `causalBeta`,
  `causalICWeight`, `causalPrefixMean`, `causalWeight`, `causalCompResidualLoss`,
  `causalUpdateEps`, `causalCompResidualLoss_eq_zero_iff`.
- Section 3.3 (Eqs. (31)–(35), lines 874–903): `icGradNorm`, `resGradNorm`,
  `gn1HatIC`, `gn1HatR`, `emaStep`, `gn1_balance`, `gn2TermGrad`, `gn2HatR`,
  `gn2_balance_repaired`, `gn2HatR_mul_ne_sum`, `gn2_harmonic_counterexample`.
- Section 3.4 (Eqs. (36)–(37), lines 906–915): `d2WeightFactor`,
  `d2CausalCompResidualLoss`, `d2VanillaCompResidualLoss`, `d2CausalCompResidualLoss_eq_zero_iff`.
- Section 3.6 (Eqs. (41)–(46), lines 1195–1221): `emaTrajectory`,
  `emaTrajectory_eq_geom_sum`, `tendsto_emaTrajectory_const`, `psbwICLoss`, `psbwResidualLoss`,
  `rrResidualLoss`, `psbwICLoss_scale_invariant`, `psbwResidualLoss_scale_invariant`,
  `rrResidualLoss_scale_invariant`.

## Formalization notes

- **Section 3.3, Gradient Normalization GN2 (Eq. (34), lines 895 & 900–901)**: Line 895
  defines `λ̂_r^p` with denominator `2 K (β^p ‖∇_θ L_{ic}^p‖ + ‖∇_θ L_r^p‖)`. Lines 900–901 state
  that each product `λ̂_r^p (β^p ‖∇_θ L_{ic}^p‖ + ‖∇_θ L_r^p‖)` equals the full sum
  `∑_{k=1}^K (β^k ‖∇_θ L_{ic}^k‖ + ‖∇_θ L_r^k‖)`. While pairwise component equalization holds,
  each weighted term actually equals `(1 / (2 K)) ∑_{k=1}^K (...)` and their sum across
  `p = 1, ..., K` equals `(1 / 2) ∑_{k=1}^K (...)` (`gn2_balance_repaired`), so equality with the
  unscaled sum never holds when all `K ≥ 1` terms are positive (`gn2HatR_mul_ne_sum`,
  `gn2_harmonic_counterexample`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2412_19235

section Detaching

/-- Anchored detached ODE residual `∂_x u_Θ(x) + N_op(u_{Θ₀}(x), x)` evaluating `N_op` at `Θ₀`. -/
@[expose] noncomputable def detachedResidual {n N : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (Θ₀ Θ : SystemPINN n N) (x : ℝ) : EuclideanSpace ℝ (Fin n) :=
  deriv (evalSystem Θ) x + N_op (evalSystem Θ₀ x) x
lemma detachedResidual_def {n N : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (Θ₀ Θ : SystemPINN n N) (x : ℝ) :
    detachedResidual N_op Θ₀ Θ x = deriv (evalSystem Θ) x + N_op (evalSystem Θ₀ x) x := rfl
@[simp, grind =] lemma detachedResidual_coord {n N : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (Θ₀ Θ : SystemPINN n N) (x : ℝ) (l : Fin n) :
    detachedResidual N_op Θ₀ Θ x l = deriv (Θ l).eval x + N_op (evalSystem Θ₀ x) x l := by
  simp [detachedResidual_def]

/-- Mean-squared collocation residual loss with `N_op` detached at anchor `Θ₀`. -/
@[expose] noncomputable def detachedResidualLoss {n N : ℕ} {ι : Type*} [Fintype ι]
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : ι → ℝ) (Θ₀ Θ : SystemPINN n N) : ℝ :=
  (∑ i : ι, ‖detachedResidual N_op Θ₀ Θ (pts i)‖ ^ 2) / (Fintype.card ι : ℝ)
lemma detachedResidualLoss_def {n N : ℕ} {ι : Type*} [Fintype ι]
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : ι → ℝ) (Θ₀ Θ : SystemPINN n N) :
    detachedResidualLoss N_op pts Θ₀ Θ =
      (∑ i : ι, ‖detachedResidual N_op Θ₀ Θ (pts i)‖ ^ 2) / (Fintype.card ι : ℝ) := rfl

/-- Componentwise mean-squared collocation residual loss with `N_op` detached at anchor `Θ₀`. -/
@[expose] noncomputable def detachedCompResidualLoss {n N : ℕ} {ι : Type*} [Fintype ι]
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : ι → ℝ) (l : Fin n) (Θ₀ Θ : SystemPINN n N) : ℝ :=
  (∑ i : ι, (detachedResidual N_op Θ₀ Θ (pts i) l) ^ 2) / (Fintype.card ι : ℝ)
lemma detachedCompResidualLoss_def {n N : ℕ} {ι : Type*} [Fintype ι]
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : ι → ℝ) (l : Fin n) (Θ₀ Θ : SystemPINN n N) :
    detachedCompResidualLoss N_op pts l Θ₀ Θ =
      (∑ i : ι, (detachedResidual N_op Θ₀ Θ (pts i) l) ^ 2) / (Fintype.card ι : ℝ) := rfl

/-- Componentwise decomposition of `detachedResidualLoss` into `∑ l, detachedCompResidualLoss`. -/
theorem detachedResidualLoss_eq_sum_detachedCompResidualLoss {n N : ℕ} {ι : Type*} [Fintype ι]
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : ι → ℝ) (Θ₀ Θ : SystemPINN n N) :
    detachedResidualLoss N_op pts Θ₀ Θ =
      ∑ l : Fin n, detachedCompResidualLoss N_op pts l Θ₀ Θ := by
  simp_rw [detachedResidualLoss_def, detachedCompResidualLoss_def, ← Finset.sum_div]
  congr 1; rw [← Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ EuclideanSpace.real_norm_sq_eq (detachedResidual N_op Θ₀ Θ _)

/-- Diagonal agreement: on the anchor `Θ = Θ₀`, `detachedResidual` coincides with `odeResidual`. -/
theorem detachedResidual_self {n N : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (Θ₀ : SystemPINN n N)
    (x : ℝ) : detachedResidual N_op Θ₀ Θ₀ x = odeResidual N_op (evalSystem Θ₀) x := by
  rw [detachedResidual_def, odeResidual_def]

/-- Diagonal agreement for componentwise detached loss at `Θ = Θ₀`. -/
theorem detachedCompResidualLoss_self {n N : ℕ} {ι : Type*} [Fintype ι]
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : ι → ℝ) (l : Fin n) (Θ₀ : SystemPINN n N) :
    detachedCompResidualLoss N_op pts l Θ₀ Θ₀ = compResidualLoss N_op pts l Θ₀ := by
  rw [detachedCompResidualLoss_def, compResidualLoss_def]; rfl

/-- Diagonal agreement for system detached loss: at `Θ = Θ₀`, `detachedResidualLoss` coincides with
`systemResidualLoss`. -/
theorem detachedResidualLoss_self {n N : ℕ} {ι : Type*} [Fintype ι]
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : ι → ℝ) (Θ₀ : SystemPINN n N) :
    detachedResidualLoss N_op pts Θ₀ Θ₀ = systemResidualLoss N_op pts Θ₀ := by
  rw [detachedResidualLoss_eq_sum_detachedCompResidualLoss,
    systemResidualLoss_eq_sum_compResidualLoss]
  exact Finset.sum_congr rfl fun l _ ↦ detachedCompResidualLoss_self N_op pts l Θ₀

/-- Exact stop-gradient Fréchet derivative on `ParamSpace N` at `p₀ = (Θ₀ l).toParam`, isolating
the derivative of `p ↦ deriv (SingleHiddenPINN.ofParam p).eval x` without differentiating `N_op`. -/
theorem hasFDerivAt_detachedPointLoss {n N : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (Θ₀ : SystemPINN n N) (l : Fin n) (x : ℝ) :
    HasFDerivAt
      (fun p : ParamSpace N ↦
        (deriv (SingleHiddenPINN.ofParam p).eval x + N_op (evalSystem Θ₀ x) x l) ^ 2)
      ((2 * compResidual N_op l (evalSystem Θ₀) x) •
        fderiv ℝ (fun p : ParamSpace N ↦ deriv (SingleHiddenPINN.ofParam p).eval x)
          ((Θ₀ l).toParam))
      ((Θ₀ l).toParam) := by
  let g : ParamSpace N → ℝ := fun p ↦ deriv (SingleHiddenPINN.ofParam p).eval x
  let c : ℝ := N_op (evalSystem Θ₀ x) x l
  let p₀ : ParamSpace N := (Θ₀ l).toParam
  have hg : DifferentiableAt ℝ g p₀ :=
    ((SingleHiddenPINN.contDiff_deriv_eval_ofParam (N := N) (k := 1) x).contDiffAt).differentiableAt
      one_ne_zero
  have hadd : HasFDerivAt (fun p ↦ g p + c) (fderiv ℝ g p₀) p₀ := hg.hasFDerivAt.add_const c
  have hp₀ : g p₀ + c = compResidual N_op l (evalSystem Θ₀) x := by simp [g, c, p₀]
  convert hadd.mul hadd using 1
  · ext p; exact sq (g p + c)
  · rw [hp₀, two_mul, add_smul]

private lemma sq_convex_comb_le {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
  have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    linear_combination -(a * x ^ 2 + b * y ^ 2) * hab
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-- Output-layer convexity under frozen hidden weights: for any (possibly nonlinear or non-smooth)
`N_op`, anchor `Θ₀`, and frozen `w1, b1`, `detachedResidualLoss` is globally convex on
`Fin n → OutParamSpace N`. -/
theorem convexOn_detachedResidualLoss_withOutParam {n N : ℕ} {ι : Type*} [Fintype ι]
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : ι → ℝ) (Θ₀ : SystemPINN n N) (w1 b1 : Fin n → Fin N → ℝ) :
    ConvexOn ℝ Set.univ (fun q : Fin n → OutParamSpace N ↦
      detachedResidualLoss N_op pts Θ₀ (fun l ↦ withOutParam (w1 l) (b1 l) (q l))) := by
  refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab ↦ ?_⟩
  simp only [detachedResidualLoss_eq_sum_detachedCompResidualLoss, detachedCompResidualLoss_def,
    detachedResidual_coord, ← derivOutCLM_apply]
  simp_rw [← Finset.sum_div, smul_eq_mul, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let L := derivOutCLM (w1 l) (b1 l) (pts i)
  let c := N_op (evalSystem Θ₀ (pts i)) (pts i) l
  have hlin : L ((a • q₁ + b • q₂) l) + c = a * (L (q₁ l) + c) + b * (L (q₂ l) + c) := by
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_eq_mul]
    linear_combination -c * hab
  change (L ((a • q₁ + b • q₂) l) + c) ^ 2 ≤ a * (L (q₁ l) + c) ^ 2 + b * (L (q₂ l) + c) ^ 2
  rw [hlin]; exact sq_convex_comb_le ha hb hab

end Detaching

section CausalTraining

/-- Componentwise weighted composite PINN loss across all `n` state components. -/
@[expose] noncomputable def weightedSystemLoss {n N : ℕ} {ι : Type*} [Fintype ι]
    (lam_ic lam_r : Fin n → ℝ) (x₀ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (Θ : SystemPINN n N) : ℝ :=
  ∑ k : Fin n, (lam_ic k * compICLoss x₀ g k Θ + lam_r k * compResidualLoss N_op pts k Θ)
lemma weightedSystemLoss_def {n N : ℕ} {ι : Type*} [Fintype ι] (lam_ic lam_r : Fin n → ℝ)
    (x₀ : ℝ) (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (Θ : SystemPINN n N) :
    weightedSystemLoss lam_ic lam_r x₀ N_op g pts Θ =
      ∑ k : Fin n,
        (lam_ic k * compICLoss x₀ g k Θ + lam_r k * compResidualLoss N_op pts k Θ) := rfl

/-- Reduction of `weightedSystemLoss` to `systemCompositeLoss` under constant component weights. -/
theorem weightedSystemLoss_const_eq_systemCompositeLoss {n N : ℕ} {ι : Type*} [Fintype ι]
    (c_ic c_r x₀ : ℝ) (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (Θ : SystemPINN n N) :
    weightedSystemLoss (fun _ ↦ c_ic) (fun _ ↦ c_r) x₀ N_op g pts Θ =
      systemCompositeLoss c_ic c_r x₀ N_op g pts Θ := by
  rw [weightedSystemLoss_def, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← systemICLoss_eq_sum_compICLoss, ← systemResidualLoss_eq_sum_compResidualLoss,
    systemCompositeLoss_def]

/-- Initial-to-residual weight ratio `max(N_r / X, max(1 / σ_half, 1 / σ_two))`. -/
@[expose] noncomputable def causalBeta (N_r : ℕ) (X σ_half σ_two : ℝ) : ℝ :=
  max ((N_r : ℝ) / X) (max (1 / σ_half) (1 / σ_two))
lemma causalBeta_def (N_r : ℕ) (X σ_half σ_two : ℝ) :
    causalBeta N_r X σ_half σ_two = max ((N_r : ℝ) / X) (max (1 / σ_half) (1 / σ_two)) := rfl

/-- Coupled initial-condition penalty weight `λ_{ic}^k = β^k * λ_r^k`. -/
@[expose] def causalICWeight {n : ℕ} (β lam_r : Fin n → ℝ) (k : Fin n) : ℝ := β k * lam_r k
lemma causalICWeight_def {n : ℕ} (β lam_r : Fin n → ℝ) (k : Fin n) :
    causalICWeight β lam_r k = β k * lam_r k := rfl
@[simp, grind =] lemma causalICWeight_apply {n : ℕ} (β lam_r : Fin n → ℝ) (k : Fin n) :
    causalICWeight β lam_r k = β k * lam_r k := rfl

/-- Prefix mean residual `s_i^k = (∑_{m < i} compPointLoss N_op k Θ (pts m)) / (i.val + 1)`. -/
@[expose] noncomputable def causalPrefixMean {n N N_r : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : Fin N_r → ℝ) (Θ : SystemPINN n N) (i : Fin N_r) (k : Fin n) : ℝ :=
  (∑ m ∈ Finset.univ.filter (· < i), compPointLoss N_op k Θ (pts m)) / ((i.val : ℝ) + 1)
lemma causalPrefixMean_def {n N N_r : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : Fin N_r → ℝ) (Θ : SystemPINN n N) (i : Fin N_r) (k : Fin n) :
    causalPrefixMean N_op pts Θ i k =
      (∑ m ∈ Finset.univ.filter (· < i), compPointLoss N_op k Θ (pts m)) / ((i.val : ℝ) + 1) := rfl

/-- `δ`-causal collocation point weight `w_i = max_{k : Fin n} exp(-ε * (s_i^k)^2)` for `0 < n`. -/
@[expose] noncomputable def causalWeight {n N N_r : ℕ} (hn : 0 < n) (ε : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : Fin N_r → ℝ) (Θ : SystemPINN n N) (i : Fin N_r) : ℝ :=
  (Finset.univ : Finset (Fin n)).sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
    fun k ↦ Real.exp (-ε * (causalPrefixMean N_op pts Θ i k) ^ 2)
lemma causalWeight_def {n N N_r : ℕ} (hn : 0 < n) (ε : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : Fin N_r → ℝ) (Θ : SystemPINN n N) (i : Fin N_r) :
    causalWeight hn ε N_op pts Θ i =
      (Finset.univ : Finset (Fin n)).sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        fun k ↦ Real.exp (-ε * (causalPrefixMean N_op pts Θ i k) ^ 2) := rfl

/-- `δ`-causal componentwise residual collocation loss on an ordered grid `pts : Fin N_r → ℝ`. -/
@[expose] noncomputable def causalCompResidualLoss {n N N_r : ℕ} (hn : 0 < n) (ε : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : Fin N_r → ℝ) (k : Fin n) (Θ : SystemPINN n N) : ℝ :=
  (∑ i : Fin N_r, causalWeight hn ε N_op pts Θ i * compPointLoss N_op k Θ (pts i)) / (N_r : ℝ)
lemma causalCompResidualLoss_def {n N N_r : ℕ} (hn : 0 < n) (ε : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : Fin N_r → ℝ) (k : Fin n) (Θ : SystemPINN n N) :
    causalCompResidualLoss hn ε N_op pts k Θ =
      (∑ i : Fin N_r, causalWeight hn ε N_op pts Θ i * compPointLoss N_op k Θ (pts i)) /
        (N_r : ℝ) := rfl

/-- At the initial grid node `⟨0, hNr⟩`, `causalPrefixMean` vanishes. -/
@[simp, grind =]
theorem causalPrefixMean_zero {n N N_r : ℕ} (hNr : 0 < N_r)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : Fin N_r → ℝ) (Θ : SystemPINN n N) (k : Fin n) :
    causalPrefixMean N_op pts Θ ⟨0, hNr⟩ k = 0 := by
  rw [causalPrefixMean_def]
  have hempty : Finset.univ.filter (· < (⟨0, hNr⟩ : Fin N_r)) = ∅ := by ext m; simp [Fin.lt_def]
  simp [hempty]

/-- At the initial grid node `⟨0, hNr⟩`, `causalWeight` equals `1`. -/
@[simp, grind =]
theorem causalWeight_zero {n N N_r : ℕ} (hn : 0 < n) (hNr : 0 < N_r) (ε : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : Fin N_r → ℝ) (Θ : SystemPINN n N) :
    causalWeight hn ε N_op pts Θ ⟨0, hNr⟩ = 1 := by rw [causalWeight_def]; simp

/-- At `ε = 0`, every causal weight equals `1`. -/
theorem causalWeight_zero_eps {n N N_r : ℕ} (hn : 0 < n)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : Fin N_r → ℝ) (Θ : SystemPINN n N) (i : Fin N_r) :
    causalWeight hn 0 N_op pts Θ i = 1 := by rw [causalWeight_def]; simp

/-- Strict positivity `0 < causalWeight hn ε N_op pts Θ i` at every collocation node and any `ε`. -/
theorem causalWeight_pos {n N N_r : ℕ} (hn : 0 < n) (ε : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : Fin N_r → ℝ) (Θ : SystemPINN n N) (i : Fin N_r) :
    0 < causalWeight hn ε N_op pts Θ i := by
  obtain ⟨k₀⟩ := Fin.pos_iff_nonempty.mp hn
  rw [causalWeight_def]
  exact (Real.exp_pos _).trans_le
    (Finset.le_sup' (fun k ↦ Real.exp (-ε * (causalPrefixMean N_op pts Θ i k) ^ 2))
      (Finset.mem_univ k₀))

/-- For `0 ≤ ε`, every causal weight satisfies `causalWeight hn ε N_op pts Θ i ≤ 1`. -/
theorem causalWeight_le_one {n N N_r : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : Fin N_r → ℝ) (Θ : SystemPINN n N) (i : Fin N_r) :
    causalWeight hn ε N_op pts Θ i ≤ 1 := by
  rw [causalWeight_def, Finset.sup'_le_iff]
  intro k _; rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (causalPrefixMean N_op pts Θ i k)]

/-- `ε ↦ causalWeight hn ε N_op pts Θ i` is antitone on `Set.Ici 0`. -/
theorem antitoneOn_causalWeight {n N N_r : ℕ} (hn : 0 < n)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : Fin N_r → ℝ) (Θ : SystemPINN n N) (i : Fin N_r) :
    AntitoneOn (fun ε : ℝ ↦ causalWeight hn ε N_op pts Θ i) (Set.Ici 0) := by
  intro ε₁ _ ε₂ _ hle; dsimp only
  rw [causalWeight_def, causalWeight_def, Finset.sup'_le_iff]
  intro k _
  refine (Real.exp_le_exp.mpr ?_).trans
    (Finset.le_sup' (fun j ↦ Real.exp (-ε₁ * (causalPrefixMean N_op pts Θ i j) ^ 2))
      (Finset.mem_univ k))
  nlinarith [sq_nonneg (causalPrefixMean N_op pts Θ i k)]

/-- Adaptive causal-parameter doubling rule when the minimum causal weight exceeds `δ_w`. -/
@[expose] noncomputable def causalUpdateEps (ε δ_w minW : ℝ) : ℝ := if δ_w < minW then 2 * ε else ε
lemma causalUpdateEps_def (ε δ_w minW : ℝ) :
    causalUpdateEps ε δ_w minW = if δ_w < minW then 2 * ε else ε := rfl

/-- `causalUpdateEps` preserves strict positivity `0 < ε` and satisfies `ε ≤ causalUpdateEps`. -/
theorem causalUpdateEps_pos {ε : ℝ} (hε : 0 < ε) (δ_w minW : ℝ) :
    0 < causalUpdateEps ε δ_w minW ∧ ε ≤ causalUpdateEps ε δ_w minW := by
  rw [causalUpdateEps_def]; split_ifs <;> constructor <;> linarith

/-- Exact zero-loss preservation: for `0 < n` and `0 < N_r`, `causalCompResidualLoss` vanishes iff
`compResidual` vanishes at every collocation node `pts i`. -/
theorem causalCompResidualLoss_eq_zero_iff {n N N_r : ℕ} (hn : 0 < n) (hNr : 0 < N_r) (ε : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : Fin N_r → ℝ) (k : Fin n) (Θ : SystemPINN n N) :
    causalCompResidualLoss hn ε N_op pts k Θ = 0 ↔
      ∀ i : Fin N_r, compResidual N_op k (evalSystem Θ) (pts i) = 0 := by
  have hNr_ne : (N_r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNr.ne'
  rw [causalCompResidualLoss_def, div_eq_zero_iff, or_iff_left hNr_ne,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (causalWeight_pos hn ε N_op pts Θ i).le (by rw [compPointLoss_def]; positivity)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by rw [compPointLoss_def, h i, sq, mul_zero, mul_zero]⟩
  have hi := h i (Finset.mem_univ i)
  rwa [compPointLoss_def, mul_eq_zero,
    or_iff_right (causalWeight_pos hn ε N_op pts Θ i).ne', sq_eq_zero_iff] at hi

end CausalTraining

section GradientNormalization

/-- Operator norm on `SystemParamSpace n N` of the parameter Fréchet derivative of `compICLoss`. -/
@[expose] noncomputable def icGradNorm {n N : ℕ} (x₀ : ℝ) (g : EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (Θ : SystemPINN n N) : ℝ :=
  ‖fderiv ℝ (fun P : SystemParamSpace n N ↦ compICLoss x₀ g k (ofSystemParam P)) (toSystemParam Θ)‖
lemma icGradNorm_def {n N : ℕ} (x₀ : ℝ) (g : EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (Θ : SystemPINN n N) :
    icGradNorm x₀ g k Θ =
      ‖fderiv ℝ (fun P : SystemParamSpace n N ↦ compICLoss x₀ g k (ofSystemParam P))
        (toSystemParam Θ)‖ := rfl

/-- Operator norm on `SystemParamSpace n N` of the parameter Fréchet derivative of
`compResidualLoss`. -/
@[expose] noncomputable def resGradNorm {n N : ℕ} {ι : Type*} [Fintype ι]
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (k : Fin n)
    (Θ : SystemPINN n N) : ℝ :=
  ‖fderiv ℝ (fun P : SystemParamSpace n N ↦ compResidualLoss N_op pts k (ofSystemParam P))
    (toSystemParam Θ)‖
lemma resGradNorm_def {n N : ℕ} {ι : Type*} [Fintype ι]
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (k : Fin n)
    (Θ : SystemPINN n N) :
    resGradNorm N_op pts k Θ =
      ‖fderiv ℝ (fun P : SystemParamSpace n N ↦ compResidualLoss N_op pts k (ofSystemParam P))
        (toSystemParam Θ)‖ := rfl

private lemma contDiff_compICLoss_ofSystemParam {n N : ℕ} {r : WithTop ℕ∞} (x₀ : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    ContDiff ℝ r (fun P : SystemParamSpace n N ↦ compICLoss x₀ g k (ofSystemParam P)) := by
  let e₁ := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × ((Fin N × Fin 3) ⊕ Unit) ↦ ℝ)
  let e₂ := PiLp.continuousLinearEquiv 2 ℝ (fun _ : (Fin N × Fin 3) ⊕ Unit ↦ ℝ)
  let proj : (Fin n × ((Fin N × Fin 3) ⊕ Unit) → ℝ) →L[ℝ] (((Fin N × Fin 3) ⊕ Unit) → ℝ) :=
    ContinuousLinearMap.pi fun idx ↦ ContinuousLinearMap.proj (k, idx)
  let slice : SystemParamSpace n N →L[ℝ] ParamSpace N :=
    e₂.symm.toContinuousLinearMap.comp (proj.comp e₁.toContinuousLinearMap)
  have heval : ContDiff ℝ r (fun P : SystemParamSpace n N ↦ (ofSystemParam P k).eval x₀) :=
    (SingleHiddenPINN.contDiff_eval_ofParam x₀).comp slice.contDiff
  change ContDiff ℝ r (fun P : SystemParamSpace n N ↦ ((ofSystemParam P k).eval x₀ - g k) ^ 2)
  exact (heval.sub contDiff_const).pow 2

/-- Whenever `(Θ k).eval x₀ ≠ g k`, the parameter gradient norm `icGradNorm x₀ g k Θ` is strictly
positive. -/
theorem icGradNorm_pos_of_eval_ne {n N : ℕ} {x₀ : ℝ} {g : EuclideanSpace ℝ (Fin n)} {k : Fin n}
    {Θ : SystemPINN n N} (hne : (Θ k).eval x₀ ≠ g k) : 0 < icGradNorm x₀ g k Θ := by
  let F : SystemParamSpace n N → ℝ := fun P ↦ compICLoss x₀ g k (ofSystemParam P)
  let v : SystemParamSpace n N :=
    WithLp.toLp 2 fun | (_, Sum.inr ()) => 1 | (_, Sum.inl _) => 0
  let Θ_s : ℝ → SystemPINN n N := fun t m ↦ { (Θ m) with b2 := (Θ m).b2 + t }
  have hparam : ∀ t : ℝ, toSystemParam (Θ_s t) = toSystemParam Θ + t • v := fun t ↦ by
    ext ⟨m, idx⟩; rcases idx with ⟨j, r⟩ | ⟨⟩
    · fin_cases r
      · change (Θ m).w1 j = (Θ m).w1 j + t * 0; ring
      · change (Θ m).b1 j = (Θ m).b1 j + t * 0; ring
      · change (Θ m).w2 j = (Θ m).w2 j + t * 0; ring
    · change (Θ m).b2 + t = (Θ m).b2 + t * 1; ring
  have hF_diff : DifferentiableAt ℝ F (toSystemParam Θ) :=
    ((contDiff_compICLoss_ofSystemParam (r := 1) x₀ g k).contDiffAt).differentiableAt one_ne_zero
  have hγ : HasDerivAt (fun t : ℝ ↦ toSystemParam Θ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (toSystemParam Θ)
  have h0 : toSystemParam Θ + (0 : ℝ) • v = toSystemParam Θ := by simp
  have hfderiv : HasFDerivAt F (fderiv ℝ F (toSystemParam Θ)) (toSystemParam Θ + (0 : ℝ) • v) := by
    rw [h0]; exact hF_diff.hasFDerivAt
  have hd1 := hfderiv.comp_hasDerivAt (0 : ℝ) hγ
  have hF_eq : (F ∘ fun t : ℝ ↦ toSystemParam Θ + t • v) =
      fun t ↦ ((Θ k).eval x₀ - g k + t) * ((Θ k).eval x₀ - g k + t) := by
    ext t; rw [Function.comp_apply, ← hparam t]
    simp only [F, ofSystemParam_toSystemParam, compICLoss_def, Θ_s, SingleHiddenPINN.eval_mk]
    rw [(Θ k).eval_def]; ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ ((Θ k).eval x₀ - g k + t) * ((Θ k).eval x₀ - g k + t))
      (2 * ((Θ k).eval x₀ - g k)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (Θ k).eval x₀ - g k + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add ((Θ k).eval x₀ - g k)
    exact (hlin.mul hlin).congr_deriv (by ring)
  rw [hF_eq] at hd1
  have hval : fderiv ℝ F (toSystemParam Θ) v = 2 * ((Θ k).eval x₀ - g k) := hd1.unique hd2
  rw [icGradNorm_def, norm_pos_iff]; intro hzero
  rw [hzero, zero_apply] at hval; exact sub_ne_zero.mpr hne (by linarith)

/-- GN1 target initial-condition weight `λ̂_{ic}`. -/
@[expose] noncomputable def gn1HatIC {n N : ℕ} {ι : Type*} [Fintype ι] (x₀ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (Θ : SystemPINN n N) : ℝ :=
  (∑ k : Fin n, (icGradNorm x₀ g k Θ + resGradNorm N_op pts k Θ)) /
    (∑ k : Fin n, icGradNorm x₀ g k Θ)
lemma gn1HatIC_def {n N : ℕ} {ι : Type*} [Fintype ι] (x₀ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (Θ : SystemPINN n N) :
    gn1HatIC x₀ N_op g pts Θ =
      (∑ k : Fin n, (icGradNorm x₀ g k Θ + resGradNorm N_op pts k Θ)) /
        (∑ k : Fin n, icGradNorm x₀ g k Θ) := rfl

/-- GN1 target residual weight `λ̂_r`. -/
@[expose] noncomputable def gn1HatR {n N : ℕ} {ι : Type*} [Fintype ι] (x₀ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (Θ : SystemPINN n N) : ℝ :=
  (∑ k : Fin n, (icGradNorm x₀ g k Θ + resGradNorm N_op pts k Θ)) /
    (∑ k : Fin n, resGradNorm N_op pts k Θ)
lemma gn1HatR_def {n N : ℕ} {ι : Type*} [Fintype ι] (x₀ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (Θ : SystemPINN n N) :
    gn1HatR x₀ N_op g pts Θ =
      (∑ k : Fin n, (icGradNorm x₀ g k Θ + resGradNorm N_op pts k Θ)) /
        (∑ k : Fin n, resGradNorm N_op pts k Θ) := rfl

/-- Single exponential moving-average update step `α * old + (1 - α) * target`. -/
@[expose] def emaStep (α old target : ℝ) : ℝ := α * old + (1 - α) * target
lemma emaStep_def (α old target : ℝ) : emaStep α old target = α * old + (1 - α) * target := rfl
@[simp, grind =] lemma emaStep_apply (α old target : ℝ) :
    emaStep α old target = α * old + (1 - α) * target := rfl

/-- Exact GN1 gradient-norm balance identity whenever both aggregate gradient norms are positive. -/
theorem gn1_balance {n N : ℕ} {ι : Type*} [Fintype ι] {x₀ : ℝ}
    {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n)} {pts : ι → ℝ} {Θ : SystemPINN n N}
    (hic : 0 < ∑ k : Fin n, icGradNorm x₀ g k Θ) (hr : 0 < ∑ k : Fin n, resGradNorm N_op pts k Θ) :
    gn1HatIC x₀ N_op g pts Θ * (∑ k : Fin n, icGradNorm x₀ g k Θ) =
        ∑ k : Fin n, (icGradNorm x₀ g k Θ + resGradNorm N_op pts k Θ) ∧
      gn1HatR x₀ N_op g pts Θ * (∑ k : Fin n, resGradNorm N_op pts k Θ) =
        ∑ k : Fin n, (icGradNorm x₀ g k Θ + resGradNorm N_op pts k Θ) :=
  ⟨by rw [gn1HatIC_def, div_mul_cancel₀ _ hic.ne'],
   by rw [gn1HatR_def, div_mul_cancel₀ _ hr.ne']⟩

/-- Combined component gradient-norm term `β k * icGradNorm + resGradNorm` in GN2. -/
@[expose] noncomputable def gn2TermGrad {n N : ℕ} {ι : Type*} [Fintype ι] (β : Fin n → ℝ) (x₀ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (k : Fin n) (Θ : SystemPINN n N) : ℝ :=
  β k * icGradNorm x₀ g k Θ + resGradNorm N_op pts k Θ
lemma gn2TermGrad_def {n N : ℕ} {ι : Type*} [Fintype ι] (β : Fin n → ℝ) (x₀ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (k : Fin n) (Θ : SystemPINN n N) :
    gn2TermGrad β x₀ N_op g pts k Θ =
      β k * icGradNorm x₀ g k Θ + resGradNorm N_op pts k Θ := rfl

/-- GN2 target residual weight `λ̂_r^p = (∑ k, gn2TermGrad k) / (2 * n * gn2TermGrad p)`. -/
@[expose] noncomputable def gn2HatR {n N : ℕ} {ι : Type*} [Fintype ι] (β : Fin n → ℝ) (x₀ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (p : Fin n) (Θ : SystemPINN n N) : ℝ :=
  (∑ k : Fin n, gn2TermGrad β x₀ N_op g pts k Θ) /
    (2 * (n : ℝ) * gn2TermGrad β x₀ N_op g pts p Θ)
lemma gn2HatR_def {n N : ℕ} {ι : Type*} [Fintype ι] (β : Fin n → ℝ) (x₀ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (p : Fin n) (Θ : SystemPINN n N) :
    gn2HatR β x₀ N_op g pts p Θ =
      (∑ k : Fin n, gn2TermGrad β x₀ N_op g pts k Θ) /
        (2 * (n : ℝ) * gn2TermGrad β x₀ N_op g pts p Θ) := rfl

/-- Sharp repaired GN2 balance theorem: for `0 < n` and positive `gn2TermGrad`, each weighted
product equals `(∑ k, gn2TermGrad k) / (2 * n)`, components are pairwise equalized, and their sum
across `p : Fin n` is `(1 / 2) * ∑ k, gn2TermGrad k`. -/
theorem gn2_balance_repaired {n N : ℕ} {ι : Type*} [Fintype ι] (hn : 0 < n)
    {β : Fin n → ℝ} {x₀ : ℝ} {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n)} {pts : ι → ℝ} {Θ : SystemPINN n N}
    (hpos : ∀ p : Fin n, 0 < gn2TermGrad β x₀ N_op g pts p Θ) :
    (∀ p : Fin n,
      gn2HatR β x₀ N_op g pts p Θ * gn2TermGrad β x₀ N_op g pts p Θ =
        (∑ k : Fin n, gn2TermGrad β x₀ N_op g pts k Θ) / (2 * (n : ℝ))) ∧
    (∀ p q : Fin n,
      gn2HatR β x₀ N_op g pts p Θ * gn2TermGrad β x₀ N_op g pts p Θ =
        gn2HatR β x₀ N_op g pts q Θ * gn2TermGrad β x₀ N_op g pts q Θ) ∧
    (∑ p : Fin n, gn2HatR β x₀ N_op g pts p Θ * gn2TermGrad β x₀ N_op g pts p Θ =
      (1 / 2) * ∑ k : Fin n, gn2TermGrad β x₀ N_op g pts k Θ) := by
  have h1 : ∀ p : Fin n,
      gn2HatR β x₀ N_op g pts p Θ * gn2TermGrad β x₀ N_op g pts p Θ =
        (∑ k : Fin n, gn2TermGrad β x₀ N_op g pts k Θ) / (2 * (n : ℝ)) := fun p ↦ by
    rw [gn2HatR_def]; have hp_ne := (hpos p).ne'; field_simp [hp_ne]
  refine ⟨h1, fun p q ↦ by rw [h1 p, h1 q], ?_⟩
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn_ne]

/-- General impossibility of the unscaled GN2 sum identity whenever all `gn2TermGrad` terms are
strictly positive. -/
theorem gn2HatR_mul_ne_sum {n N : ℕ} {ι : Type*} [Fintype ι] {β : Fin n → ℝ} {x₀ : ℝ}
    {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n)} {pts : ι → ℝ} {Θ : SystemPINN n N}
    (hpos : ∀ q : Fin n, 0 < gn2TermGrad β x₀ N_op g pts q Θ) (p : Fin n) :
    gn2HatR β x₀ N_op g pts p Θ * gn2TermGrad β x₀ N_op g pts p Θ ≠
      ∑ k : Fin n, gn2TermGrad β x₀ N_op g pts k Θ := by
  rw [(gn2_balance_repaired p.pos hpos).1 p]
  have hS : 0 < ∑ k : Fin n, gn2TermGrad β x₀ N_op g pts k Θ :=
    Finset.sum_pos (fun q _ ↦ hpos q) ⟨p, Finset.mem_univ p⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.succ_le_of_lt p.pos)
  exact (div_lt_self hS (by linarith)).ne

/-- Explicit two-component `Real.sigmoid` `SystemPINN 2 1` witnessing strictly positive
`gn2TermGrad` on the harmonic oscillator (`harmonicOp 1 1`). -/
@[expose]
def gn2HarmonicWitnessPINN : SystemPINN 2 1 := fun p ↦ if p = 0 then ⟨0, 0, 0, 2⟩ else ⟨0, 0, 0, 1⟩
lemma gn2HarmonicWitnessPINN_def (p : Fin 2) :
    gn2HarmonicWitnessPINN p = if p = 0 then ⟨0, 0, 0, 2⟩ else ⟨0, 0, 0, 1⟩ := rfl

/-- Concrete counterexample on `harmonicOp 1 1` (`x₀ = 0`, `g = vec2 1 0`, `pts = const 0`,
`β = const 1`): `gn2HarmonicWitnessPINN` has strictly positive `gn2TermGrad` on both components and
`gn2HatR * gn2TermGrad ≠ ∑ k : Fin 2, gn2TermGrad`. -/
theorem gn2_harmonic_counterexample :
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let pts : Fin 1 → ℝ := fun _ ↦ 0
    (∀ p : Fin 2,
      0 < gn2TermGrad β 0 (harmonicOp 1 1) (vec2 1 0) pts p gn2HarmonicWitnessPINN) ∧
    gn2HatR β 0 (harmonicOp 1 1) (vec2 1 0) pts 0 gn2HarmonicWitnessPINN *
        gn2TermGrad β 0 (harmonicOp 1 1) (vec2 1 0) pts 0 gn2HarmonicWitnessPINN ≠
      ∑ k : Fin 2, gn2TermGrad β 0 (harmonicOp 1 1) (vec2 1 0) pts k gn2HarmonicWitnessPINN := by
  intro β pts
  have hpos : ∀ p : Fin 2,
      0 < gn2TermGrad β 0 (harmonicOp 1 1) (vec2 1 0) pts p gn2HarmonicWitnessPINN := fun p ↦ by
    rw [gn2TermGrad_def]
    have hres : 0 ≤ resGradNorm (harmonicOp 1 1) pts p gn2HarmonicWitnessPINN := by
      rw [resGradNorm_def]; exact norm_nonneg _
    have hic : 0 < icGradNorm 0 (vec2 1 0) p gn2HarmonicWitnessPINN := by
      refine icGradNorm_pos_of_eval_ne ?_; fin_cases p <;> simp [gn2HarmonicWitnessPINN_def]
    linarith [show β p = 1 from rfl]
  exact ⟨hpos, gn2HatR_mul_ne_sum hpos 0⟩

end GradientNormalization

section SecondDerivativeWeighting

/-- Pointwise second-derivative residual weight `M_r^{(t), k}(x, Θ) = |∂_x R^k[u_Θ](x)|^2`. -/
@[expose] noncomputable def d2WeightFactor {n N : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (k : Fin n) (Θ : SystemPINN n N) (x : ℝ) : ℝ :=
  (deriv (compResidual N_op k (evalSystem Θ)) x) ^ 2
lemma d2WeightFactor_def {n N : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (k : Fin n) (Θ : SystemPINN n N) (x : ℝ) :
    d2WeightFactor N_op k Θ x = (deriv (compResidual N_op k (evalSystem Θ)) x) ^ 2 := rfl

/-- `D²`-weighted `δ`-causal componentwise residual collocation loss. -/
@[expose] noncomputable def d2CausalCompResidualLoss {n N N_r : ℕ} (hn : 0 < n) (ε : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : Fin N_r → ℝ) (k : Fin n) (Θ : SystemPINN n N) : ℝ :=
  (∑ i : Fin N_r,
    (1 + d2WeightFactor N_op k Θ (pts i)) * causalWeight hn ε N_op pts Θ i *
      compPointLoss N_op k Θ (pts i)) / (N_r : ℝ)
lemma d2CausalCompResidualLoss_def {n N N_r : ℕ} (hn : 0 < n) (ε : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : Fin N_r → ℝ) (k : Fin n) (Θ : SystemPINN n N) :
    d2CausalCompResidualLoss hn ε N_op pts k Θ =
      (∑ i : Fin N_r,
        (1 + d2WeightFactor N_op k Θ (pts i)) * causalWeight hn ε N_op pts Θ i *
          compPointLoss N_op k Θ (pts i)) / (N_r : ℝ) := rfl

/-- Vanilla (`w_i = 1`) `D²`-weighted componentwise residual collocation loss. -/
@[expose] noncomputable def d2VanillaCompResidualLoss {n N : ℕ} {ι : Type*} [Fintype ι]
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : ι → ℝ) (k : Fin n) (Θ : SystemPINN n N) : ℝ :=
  (∑ i : ι, (1 + d2WeightFactor N_op k Θ (pts i)) * compPointLoss N_op k Θ (pts i)) /
    (Fintype.card ι : ℝ)
lemma d2VanillaCompResidualLoss_def {n N : ℕ} {ι : Type*} [Fintype ι]
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : ι → ℝ) (k : Fin n) (Θ : SystemPINN n N) :
    d2VanillaCompResidualLoss N_op pts k Θ =
      (∑ i : ι, (1 + d2WeightFactor N_op k Θ (pts i)) * compPointLoss N_op k Θ (pts i)) /
        (Fintype.card ι : ℝ) := rfl

/-- `d2WeightFactor` is nonnegative and `1 ≤ 1 + d2WeightFactor`. -/
theorem d2WeightFactor_nonneg_and_one_le {n N : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (k : Fin n) (Θ : SystemPINN n N) (x : ℝ) :
    0 ≤ d2WeightFactor N_op k Θ x ∧ 1 ≤ 1 + d2WeightFactor N_op k Θ x := by
  rw [d2WeightFactor_def]
  exact ⟨sq_nonneg _, by linarith [sq_nonneg (deriv (compResidual N_op k (evalSystem Θ)) x)]⟩

/-- `d2CausalCompResidualLoss` dominates `causalCompResidualLoss`. -/
theorem causalCompResidualLoss_le_d2CausalCompResidualLoss {n N N_r : ℕ} (hn : 0 < n) (ε : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : Fin N_r → ℝ) (k : Fin n) (Θ : SystemPINN n N) :
    causalCompResidualLoss hn ε N_op pts k Θ ≤ d2CausalCompResidualLoss hn ε N_op pts k Θ := by
  rw [causalCompResidualLoss_def, d2CausalCompResidualLoss_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
  have hnonneg : 0 ≤ causalWeight hn ε N_op pts Θ i * compPointLoss N_op k Θ (pts i) :=
    mul_nonneg (causalWeight_pos hn ε N_op pts Θ i).le (by rw [compPointLoss_def]; positivity)
  nlinarith [(d2WeightFactor_nonneg_and_one_le N_op k Θ (pts i)).2]

/-- At `ε = 0`, `d2CausalCompResidualLoss` reduces to `d2VanillaCompResidualLoss`. -/
theorem d2CausalCompResidualLoss_zero_eps {n N N_r : ℕ} (hn : 0 < n)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : Fin N_r → ℝ) (k : Fin n) (Θ : SystemPINN n N) :
    d2CausalCompResidualLoss hn 0 N_op pts k Θ = d2VanillaCompResidualLoss N_op pts k Θ := by
  rw [d2CausalCompResidualLoss_def, d2VanillaCompResidualLoss_def, Fintype.card_fin]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [causalWeight_zero_eps, mul_one]

/-- Exact zero-loss characterization for `d2CausalCompResidualLoss` when `0 < n` and `0 < N_r`. -/
theorem d2CausalCompResidualLoss_eq_zero_iff {n N N_r : ℕ} (hn : 0 < n) (hNr : 0 < N_r) (ε : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : Fin N_r → ℝ) (k : Fin n) (Θ : SystemPINN n N) :
    d2CausalCompResidualLoss hn ε N_op pts k Θ = 0 ↔
      ∀ i : Fin N_r, compResidual N_op k (evalSystem Θ) (pts i) = 0 := by
  have hNr_ne : (N_r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNr.ne'
  have hw_pos : ∀ i : Fin N_r,
      0 < (1 + d2WeightFactor N_op k Θ (pts i)) * causalWeight hn ε N_op pts Θ i := fun i ↦
    mul_pos (by linarith [(d2WeightFactor_nonneg_and_one_le N_op k Θ (pts i)).2])
      (causalWeight_pos hn ε N_op pts Θ i)
  rw [d2CausalCompResidualLoss_def, div_eq_zero_iff, or_iff_left hNr_ne,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hw_pos i).le (by rw [compPointLoss_def]; positivity)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by rw [compPointLoss_def, h i, sq, mul_zero, mul_zero]⟩
  have hi := h i (Finset.mem_univ i)
  rwa [compPointLoss_def, mul_eq_zero, or_iff_right (hw_pos i).ne', sq_eq_zero_iff] at hi

/-- Exact zero-loss characterization for `d2VanillaCompResidualLoss` on `[Nonempty ι]`. -/
theorem d2VanillaCompResidualLoss_eq_zero_iff {n N : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : ι → ℝ) (k : Fin n) (Θ : SystemPINN n N) :
    d2VanillaCompResidualLoss N_op pts k Θ = 0 ↔
      ∀ i : ι, compResidual N_op k (evalSystem Θ) (pts i) = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw_pos : ∀ i : ι, 0 < 1 + d2WeightFactor N_op k Θ (pts i) := fun i ↦ by
    linarith [(d2WeightFactor_nonneg_and_one_le N_op k Θ (pts i)).2]
  rw [d2VanillaCompResidualLoss_def, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hw_pos i).le (by rw [compPointLoss_def]; positivity)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by rw [compPointLoss_def, h i, sq, mul_zero, mul_zero]⟩
  have hi := h i (Finset.mem_univ i)
  rwa [compPointLoss_def, mul_eq_zero, or_iff_right (hw_pos i).ne', sq_eq_zero_iff] at hi

end SecondDerivativeWeighting

section MultiScaleWeighting

/-- Discrete exponential moving-average trajectory `v_0 = v₀`,
`v_{k + 1} = γ * v_k + (1 - γ) * obs k`. -/
@[expose] def emaTrajectory (γ v₀ : ℝ) (obs : ℕ → ℝ) : ℕ → ℝ
  | 0 => v₀
  | k + 1 => γ * emaTrajectory γ v₀ obs k + (1 - γ) * obs k
@[simp, grind =] lemma emaTrajectory_zero (γ v₀ : ℝ) (obs : ℕ → ℝ) :
    emaTrajectory γ v₀ obs 0 = v₀ := rfl
@[simp, grind =] lemma emaTrajectory_succ (γ v₀ : ℝ) (obs : ℕ → ℝ) (k : ℕ) :
    emaTrajectory γ v₀ obs (k + 1) = γ * emaTrajectory γ v₀ obs k + (1 - γ) * obs k := rfl

/-- Closed-form geometric expansion of `emaTrajectory`. -/
theorem emaTrajectory_eq_geom_sum (γ v₀ : ℝ) (obs : ℕ → ℝ) (k : ℕ) :
    emaTrajectory γ v₀ obs k =
      γ ^ k * v₀ + (1 - γ) * ∑ j ∈ Finset.range k, γ ^ (k - 1 - j) * obs j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [emaTrajectory_succ, ih, Finset.sum_range_succ]
    have hsum : ∑ j ∈ Finset.range k, γ ^ (k - j) * obs j =
        γ * ∑ j ∈ Finset.range k, γ ^ (k - 1 - j) * obs j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlt : j < k := Finset.mem_range.mp hj
      rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ']; ring
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, hsum, pow_succ']; ring

/-- Nonnegativity of `emaTrajectory` when `0 ≤ γ ≤ 1`, `0 ≤ v₀`, and `∀ j, 0 ≤ obs j`. -/
theorem emaTrajectory_nonneg {γ v₀ : ℝ} {obs : ℕ → ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hv₀ : 0 ≤ v₀) (hobs : ∀ j, 0 ≤ obs j) (k : ℕ) : 0 ≤ emaTrajectory γ v₀ obs k := by
  induction k with
  | zero => exact hv₀
  | succ k ih =>
    exact add_nonneg (mul_nonneg hγ0 ih) (mul_nonneg (sub_nonneg.mpr hγ1) (hobs k))

/-- Strict denominator positivity `0 < emaTrajectory γ v₀ obs k + ε₀` when `0 < ε₀`. -/
theorem emaTrajectory_add_pos {γ v₀ ε₀ : ℝ} {obs : ℕ → ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hv₀ : 0 ≤ v₀) (hobs : ∀ j, 0 ≤ obs j) (hε₀ : 0 < ε₀) (k : ℕ) :
    0 < emaTrajectory γ v₀ obs k + ε₀ := by linarith [emaTrajectory_nonneg hγ0 hγ1 hv₀ hobs k]

/-- On a constant stream `fun _ ↦ c`, `emaTrajectory γ v₀ (fun _ ↦ c) k = c + γ ^ k * (v₀ - c)`. -/
theorem emaTrajectory_const (γ v₀ c : ℝ) (k : ℕ) :
    emaTrajectory γ v₀ (fun _ ↦ c) k = c + γ ^ k * (v₀ - c) := by
  induction k with
  | zero => simp
  | succ k ih => rw [emaTrajectory_succ, ih, pow_succ']; ring

/-- Stationary fixed-point convergence of `emaTrajectory` to `c` for `|γ| < 1`. -/
theorem tendsto_emaTrajectory_const {γ : ℝ} (hγ : |γ| < 1) (v₀ c : ℝ) :
    Filter.Tendsto (emaTrajectory γ v₀ (fun _ ↦ c)) Filter.atTop (nhds c) := by
  rw [funext (emaTrajectory_const γ v₀ c)]
  simpa using ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hγ).mul_const (v₀ - c)).const_add c

/-- Linear homogeneity of `emaTrajectory` under `(v₀, obs) ↦ (c * v₀, c * obs)`. -/
theorem emaTrajectory_smul (γ c v₀ : ℝ) (obs : ℕ → ℝ) (k : ℕ) :
    emaTrajectory γ (c * v₀) (fun j ↦ c * obs j) k = c * emaTrajectory γ v₀ obs k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [emaTrajectory_succ, emaTrajectory_succ, ih]; ring

/-- PSBW initial-condition scale tracker `(v_l^{(ic)})_k` driven by `|u_seq m x₀ l|`. -/
@[expose] def psbwICScale {n : ℕ} (γ v₀ x₀ : ℝ) (l : Fin n)
    (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  emaTrajectory γ v₀ (fun m ↦ |u_seq m x₀ l|) k
lemma psbwICScale_def {n : ℕ} (γ v₀ x₀ : ℝ) (l : Fin n)
    (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    psbwICScale γ v₀ x₀ l u_seq k = emaTrajectory γ v₀ (fun m ↦ |u_seq m x₀ l|) k := rfl

/-- PSBW collocation residual scale tracker `(v_{l; i}^{(r)})_k` driven by `|u_seq m (pts i) l|`. -/
@[expose] def psbwResScale {n : ℕ} {ι : Type*} (γ : ℝ) (v₀ : ι → ℝ) (pts : ι → ℝ) (l : Fin n)
    (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (i : ι) : ℝ :=
  emaTrajectory γ (v₀ i) (fun m ↦ |u_seq m (pts i) l|) k
lemma psbwResScale_def {n : ℕ} {ι : Type*} (γ : ℝ) (v₀ : ι → ℝ) (pts : ι → ℝ) (l : Fin n)
    (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (i : ι) :
    psbwResScale γ v₀ pts l u_seq k i = emaTrajectory γ (v₀ i) (fun m ↦ |u_seq m (pts i) l|) k :=
  rfl

/-- Relative-Residuals (RR) scale tracker `(ν_{l; i}^{(r)})_k` driven by
`|N_op (u_seq m (pts i)) (pts i) l|`. -/
@[expose] def rrScale {n : ℕ} {ι : Type*} (γ : ℝ) (ν₀ : ι → ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : ι → ℝ) (l : Fin n) (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (i : ι) : ℝ :=
  emaTrajectory γ (ν₀ i) (fun m ↦ |N_op (u_seq m (pts i)) (pts i) l|) k
lemma rrScale_def {n : ℕ} {ι : Type*} (γ : ℝ) (ν₀ : ι → ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : ι → ℝ) (l : Fin n) (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (i : ι) :
    rrScale γ ν₀ N_op pts l u_seq k i =
      emaTrajectory γ (ν₀ i) (fun m ↦ |N_op (u_seq m (pts i)) (pts i) l|) k := rfl

/-- PSBW initial-condition loss `(u x₀ l - g l)^2 / (v_ic + ε₀)^2`. -/
@[expose]
noncomputable def psbwICLoss {n : ℕ} (v_ic ε₀ x₀ : ℝ) (g : EuclideanSpace ℝ (Fin n)) (l : Fin n)
    (u : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ := (u x₀ l - g l) ^ 2 / (v_ic + ε₀) ^ 2
lemma psbwICLoss_def {n : ℕ} (v_ic ε₀ x₀ : ℝ) (g : EuclideanSpace ℝ (Fin n)) (l : Fin n)
    (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    psbwICLoss v_ic ε₀ x₀ g l u = (u x₀ l - g l) ^ 2 / (v_ic + ε₀) ^ 2 := rfl

/-- PSBW collocation residual loss `(∑ i, (compResidual)^2 / (v_r i + ε₀)^2) / |ι|`. -/
@[expose] noncomputable def psbwResidualLoss {n : ℕ} {ι : Type*} [Fintype ι] (v_r : ι → ℝ) (ε₀ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : ι → ℝ) (l : Fin n) (u : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : ι, (compResidual N_op l u (pts i)) ^ 2 / (v_r i + ε₀) ^ 2) / (Fintype.card ι : ℝ)
lemma psbwResidualLoss_def {n : ℕ} {ι : Type*} [Fintype ι] (v_r : ι → ℝ) (ε₀ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : ι → ℝ) (l : Fin n) (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    psbwResidualLoss v_r ε₀ N_op pts l u =
      (∑ i : ι, (compResidual N_op l u (pts i)) ^ 2 / (v_r i + ε₀) ^ 2) / (Fintype.card ι : ℝ) :=
  rfl

/-- Relative-Residuals (RR) collocation loss weighted by `rrScale γ ν₀ N_op pts l u_seq k`. -/
@[expose]
noncomputable def rrResidualLoss {n : ℕ} {ι : Type*} [Fintype ι] (γ : ℝ) (ν₀ : ι → ℝ) (ε₀ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : ι → ℝ) (l : Fin n) (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  psbwResidualLoss (rrScale γ ν₀ N_op pts l u_seq k) ε₀ N_op pts l u
lemma rrResidualLoss_def {n : ℕ} {ι : Type*} [Fintype ι] (γ : ℝ) (ν₀ : ι → ℝ) (ε₀ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : ι → ℝ) (l : Fin n) (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    rrResidualLoss γ ν₀ ε₀ N_op pts l u_seq k u =
      psbwResidualLoss (rrScale γ ν₀ N_op pts l u_seq k) ε₀ N_op pts l u := rfl

/-- Nonnegativity of `psbwICLoss`, `psbwResidualLoss`, and `rrResidualLoss`. -/
theorem psbw_and_rr_nonneg {n : ℕ} {ι : Type*} [Fintype ι] (v_ic : ℝ) (v_r ν₀ : ι → ℝ)
    (γ ε₀ x₀ : ℝ) (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (l : Fin n)
    (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    0 ≤ psbwICLoss v_ic ε₀ x₀ g l u ∧
      0 ≤ psbwResidualLoss v_r ε₀ N_op pts l u ∧
      0 ≤ rrResidualLoss γ ν₀ ε₀ N_op pts l u_seq k u :=
  ⟨div_nonneg (sq_nonneg _) (sq_nonneg _),
   div_nonneg (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
     (Nat.cast_nonneg _),
   div_nonneg (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
     (Nat.cast_nonneg _)⟩

/-- Guarded zero-loss characterization for `psbwICLoss` when `0 < v_ic + ε₀`. -/
theorem psbwICLoss_eq_zero_iff {n : ℕ} {v_ic ε₀ : ℝ} (hv : 0 < v_ic + ε₀) (x₀ : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (l : Fin n) (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    psbwICLoss v_ic ε₀ x₀ g l u = 0 ↔ u x₀ l = g l := by
  rw [psbwICLoss_def, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hv.ne'), sq_eq_zero_iff,
    sub_eq_zero]

/-- Guarded zero-loss characterization for `psbwResidualLoss` on `[Nonempty ι]` when
`∀ i, 0 < v_r i + ε₀`. -/
theorem psbwResidualLoss_eq_zero_iff {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {v_r : ι → ℝ} {ε₀ : ℝ} (hv : ∀ i, 0 < v_r i + ε₀)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : ι → ℝ) (l : Fin n) (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    psbwResidualLoss v_r ε₀ N_op pts l u = 0 ↔
      ∀ i : ι, compResidual N_op l u (pts i) = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [psbwResidualLoss_def, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by simp [h i]⟩
  have hi := h i (Finset.mem_univ i)
  rwa [div_eq_zero_iff, or_iff_left (pow_ne_zero 2 (hv i).ne'), sq_eq_zero_iff] at hi

/-- Guarded zero-loss characterization for `rrResidualLoss` on `[Nonempty ι]` when `0 ≤ γ ≤ 1`,
`∀ i, 0 ≤ ν₀ i`, and `0 < ε₀`. -/
theorem rrResidualLoss_eq_zero_iff {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {γ : ℝ} {ν₀ : ι → ℝ} {ε₀ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hν₀ : ∀ i, 0 ≤ ν₀ i)
    (hε₀ : 0 < ε₀) (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (pts : ι → ℝ) (l : Fin n) (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    rrResidualLoss γ ν₀ ε₀ N_op pts l u_seq k u = 0 ↔
      ∀ i : ι, compResidual N_op l u (pts i) = 0 :=
  psbwResidualLoss_eq_zero_iff
    (fun i ↦ emaTrajectory_add_pos hγ0 hγ1 (hν₀ i) (fun _ ↦ abs_nonneg _) hε₀ k) N_op pts l u

/-- Scale covariance (`v ↦ c * v`) of `psbwICScale`, `psbwResScale`, and `rrScale` under `0 < c`
and `1`-homogeneous `N_op (c • w) x = c • N_op w x`. -/
theorem multiScale_trackers_smul {n : ℕ} {ι : Type*} {c : ℝ} (hc : 0 < c) (γ v₀_ic x₀ : ℝ)
    (v₀ ν₀ : ι → ℝ) {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hN : ∀ w x, N_op (c • w) x = c • N_op w x) (pts : ι → ℝ) (l : Fin n)
    (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (i : ι) :
    psbwICScale γ (c * v₀_ic) x₀ l (fun m ↦ c • u_seq m) k =
        c * psbwICScale γ v₀_ic x₀ l u_seq k ∧
      psbwResScale γ (c • v₀) pts l (fun m ↦ c • u_seq m) k i =
        c * psbwResScale γ v₀ pts l u_seq k i ∧
      rrScale γ (c • ν₀) N_op pts l (fun m ↦ c • u_seq m) k i =
        c * rrScale γ ν₀ N_op pts l u_seq k i := by
  have habs_c : |c| = c := abs_of_pos hc
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [psbwICScale_def, psbwResScale_def, rrScale_def, Pi.smul_apply, hN, PiLp.smul_apply,
      smul_eq_mul, abs_mul, habs_c, emaTrajectory_smul]

private lemma compResidual_smul {n : ℕ} (c : ℝ)
    {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hN : ∀ w x, N_op (c • w) x = c • N_op w x) (l : Fin n)
    (u : ℝ → EuclideanSpace ℝ (Fin n)) (x : ℝ) :
    compResidual N_op l (c • u) x = c * compResidual N_op l u x := by
  rw [compResidual_def, compResidual_def, odeResidual_def, odeResidual_def,
    deriv_const_smul_field, Pi.smul_apply, hN]
  simp [mul_add]

/-- Exact scale invariance of `psbwICLoss` at `ε₀ = 0` for `0 < c`. -/
theorem psbwICLoss_scale_invariant {n : ℕ} {c : ℝ} (hc : 0 < c) (v_ic x₀ : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (l : Fin n) (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    psbwICLoss (c * v_ic) 0 x₀ (c • g) l (c • u) = psbwICLoss v_ic 0 x₀ g l u := by
  rw [psbwICLoss_def, psbwICLoss_def]
  simp only [add_zero, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, ← mul_sub, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')

/-- Exact scale invariance of `psbwResidualLoss` at `ε₀ = 0` for `0 < c` and `1`-homogeneous
`N_op`. -/
theorem psbwResidualLoss_scale_invariant {n : ℕ} {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (v_r : ι → ℝ) {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hN : ∀ w x, N_op (c • w) x = c • N_op w x) (pts : ι → ℝ) (l : Fin n)
    (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    psbwResidualLoss (c • v_r) 0 N_op pts l (c • u) = psbwResidualLoss v_r 0 N_op pts l u := by
  rw [psbwResidualLoss_def, psbwResidualLoss_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [add_zero, Pi.smul_apply, smul_eq_mul, compResidual_smul c hN, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')

/-- Exact scale invariance of `rrResidualLoss` at `ε₀ = 0` for `0 < c` and `1`-homogeneous
`N_op`. -/
theorem rrResidualLoss_scale_invariant {n : ℕ} {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (γ : ℝ) (ν₀ : ι → ℝ) {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hN : ∀ w x, N_op (c • w) x = c • N_op w x) (pts : ι → ℝ) (l : Fin n)
    (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    rrResidualLoss γ (c • ν₀) 0 N_op pts l (fun m ↦ c • u_seq m) k (c • u) =
      rrResidualLoss γ ν₀ 0 N_op pts l u_seq k u := by
  rw [rrResidualLoss_def, rrResidualLoss_def]
  have hscale : rrScale γ (c • ν₀) N_op pts l (fun m ↦ c • u_seq m) k =
      c • rrScale γ ν₀ N_op pts l u_seq k :=
    funext fun i ↦ (multiScale_trackers_smul hc γ 0 0 ν₀ ν₀ hN pts l u_seq k i).2.2
  rw [hscale]
  exact psbwResidualLoss_scale_invariant hc (rrScale γ ν₀ N_op pts l u_seq k) hN pts l u

end MultiScaleWeighting

end Papers.arxiv_2412_19235
