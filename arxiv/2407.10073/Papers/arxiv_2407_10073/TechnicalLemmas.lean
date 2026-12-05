module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Guigues, Jiaming Liang, Renato D.
   C. Monteiro, "Universal subgradient and proximal bundle methods for convex and strongly
   convex hybrid composite optimization", arXiv:2407.10073 (v4),
   https://arxiv.org/abs/2407.10073. Original paper copyright (c) 2024-2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Optimization.FirstOrder.VariableMetricProx
public import PaperLib.Optimization.FirstOrder.ProximalBundle.Subdifferential

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Technical Lemmas for Approximate Subdifferentials, Recurrences, and FSCO Rates

Technical results underlying the convergence and complexity analysis of the functional framework
for strongly convex optimization (FSCO) and its hybrid composite instances in `arXiv:2407.10073v4`:

1. **Weighted quadratic lower bounds from $\eta$-subgradients**: exact convex-combination identity
   for squared `Matrix.weightedNorm` under `Matrix.PosSemidef`, real-valued and global `EReal`
   quadratic lower bounds for functions whose difference with $(\xi / 2)\|\cdot\|_Q^2$ is convex,
   and the Euclidean $\zeta \in [0, 1)$ specialization.
2. **Telescoping contraction recurrence and iteration threshold**: weighted telescoping bound on
   $\min_{1 \le j \le k} \eta_j$ for sequences satisfying
   $\gamma_j \eta_j \le \alpha_{j-1} - (1 + \sigma)\alpha_j + \gamma_j \delta$, the complexity
   threshold `recurComplexityBound` with its right-hand limit as $\sigma \to 0^+$, and the
   $2\delta$ attainment bound.
3. **FSCO contraction modulus and complexity formula**: `fscoSigma`, its positivity, two-sided
   bounds, step-size and model-convexity monotonicity, reciprocal-ratio bounds, and the
   domain-guarded complexity formula `fscoComplexityBound` with its bridge from
   `recurComplexityBound` and antitonicity in $\lambda$ and $\nu$.

## Main declarations

- `weightedNorm_smul_add_smul_sq_of_posSemidef`,
  `toReal_ge_add_inner_sub_add_weightedNorm_sq_of_mem_approxSubdifferential`,
  `ereal_ge_of_mem_approxSubdifferential_weightedNorm`,
  `toReal_ge_of_mem_approxSubdifferential_zeta`,
  `toReal_ge_of_isStrongConvexEReal_of_mem_approxSubdifferential_zeta`.
- `inf_Icc_le_of_contraction_recurrence`, `exists_mem_Icc_le_of_contraction_recurrence`,
  `recurComplexityBound`, `recurComplexityBound_def`, `recurComplexityBound_zero`,
  `recurComplexityBound_of_ne_zero`, `recurComplexityBound_le_div`,
  `tendsto_one_add_div_mul_log_nhdsGT_zero`, `tendsto_recurComplexityBound_nhdsGT_zero`,
  `inf_Icc_le_two_mul_of_ge_recurComplexityBound`,
  `exists_mem_Icc_le_two_mul_of_ge_recurComplexityBound`.
- `fscoSigma`, `fscoSigma_def`, `fscoSigma_denom_pos`, `fscoSigma_zero_mu`, `fscoSigma_self`,
  `fscoSigma_nonneg`, `fscoSigma_pos_of_chi_pos`, `fscoSigma_pos_of_nu_pos`, `le_fscoSigma`,
  `fscoSigma_le_mul_convexComb`, `fscoSigma_lt_mul_convexComb`,
  `not_mul_convexComb_le_fscoSigma_counterexample`, `fscoSigma_le_mul`, `mul_le_fscoSigma`,
  `fscoSigma_mono_lam`, `fscoSigma_mono_nu`, `one_add_div_fscoSigma_eq`,
  `one_add_div_fscoSigma_le_left`, `one_add_div_fscoSigma_le_right`,
  `one_add_div_fscoSigma_le_min`.
- `fscoComplexityBound`, `fscoComplexityBound_def`, `fscoComplexityBound_zero_mu`,
  `fscoComplexityBound_of_le_zero`, `fscoComplexityBound_of_pos_pos`,
  `fscoComplexityBound_of_chi_pos`, `fscoComplexityBound_of_nu_pos`,
  `fscoComplexityBound_le_div`, `fscoComplexityBound_nonneg`,
  `recurComplexityBound_fscoSigma_le_fscoComplexityBound`, `fscoComplexityBound_anti_lam`,
  `fscoComplexityBound_anti_nu`.

## Source correspondence

Anchored to `arXiv:2407.10073v4` (`version4-JOTA_revision.tex`):

- Appendix A.1:
  - `\label{lem:app}`, `\label{ineq:app}`: `weightedNorm_smul_add_smul_sq_of_posSemidef`,
    `toReal_ge_add_inner_sub_add_weightedNorm_sq_of_mem_approxSubdifferential`,
    `ereal_ge_of_mem_approxSubdifferential_weightedNorm`.
  - `\label{lm:easyrecur1}`, `\label{ineq:eta}`:
    `inf_Icc_le_of_contraction_recurrence`, `exists_mem_Icc_le_of_contraction_recurrence`,
    `recurComplexityBound`, `recurComplexityBound_def`, `recurComplexityBound_zero`,
    `recurComplexityBound_of_ne_zero`, `recurComplexityBound_le_div`,
    `tendsto_one_add_div_mul_log_nhdsGT_zero`, `tendsto_recurComplexityBound_nhdsGT_zero`,
    `inf_Icc_le_two_mul_of_ge_recurComplexityBound`,
    `exists_mem_Icc_le_two_mul_of_ge_recurComplexityBound`.
  - `\label{lem:sigma}`, `\label{ineq:combine}`: `fscoSigma`, `fscoSigma_def`,
    `fscoSigma_denom_pos`, `fscoSigma_zero_mu`, `fscoSigma_self`, `fscoSigma_nonneg`,
    `fscoSigma_pos_of_chi_pos`, `fscoSigma_pos_of_nu_pos`, `le_fscoSigma`,
    `fscoSigma_le_mul_convexComb`, `fscoSigma_lt_mul_convexComb`,
    `not_mul_convexComb_le_fscoSigma_counterexample`, `fscoSigma_le_mul`, `mul_le_fscoSigma`,
    `fscoSigma_mono_lam`, `fscoSigma_mono_nu`, `one_add_div_fscoSigma_eq`,
    `one_add_div_fscoSigma_le_left`, `one_add_div_fscoSigma_le_right`,
    `one_add_div_fscoSigma_le_min`.
- Section 3:
  - `\label{lem:zeta}`, `\label{ineq:direct}`:
    `toReal_ge_of_mem_approxSubdifferential_zeta`,
    `toReal_ge_of_isStrongConvexEReal_of_mem_approxSubdifferential_zeta`.
  - `\label{eq:sigma}`, `\label{complprimal}`: `fscoComplexityBound`,
    `fscoComplexityBound_def`, `fscoComplexityBound_zero_mu`, `fscoComplexityBound_of_le_zero`,
    `fscoComplexityBound_of_pos_pos`, `fscoComplexityBound_of_chi_pos`,
    `fscoComplexityBound_of_nu_pos`, `fscoComplexityBound_le_div`,
    `fscoComplexityBound_nonneg`, `recurComplexityBound_fscoSigma_le_fscoComplexityBound`,
    `fscoComplexityBound_anti_lam`, `fscoComplexityBound_anti_nu`.

## Formalization Notes

- In `arXiv:2407.10073v4`, Appendix A.1, `\label{lem:sigma}`(a), the proof writes
  $\sigma - \lambda \mu = \frac{\lambda(\mu - \nu)(1 + \lambda \mu)(\chi - 1)}{1 + \mu \lambda +
  \chi \lambda(\nu - \mu)} \ge \frac{\lambda(\mu - \nu)(1 + \lambda \mu)(\chi - 1)}{1 + \mu
  \lambda} = \lambda(\mu - \nu)(\chi - 1)$ to deduce $\lambda[\chi \mu + (1 - \chi)\nu] \le
  \sigma$. Because $\chi - 1 < 0$ while $0 < 1 + \mu \lambda + \chi \lambda(\nu - \mu) \le
  1 + \mu \lambda$, replacing the denominator by $1 + \mu \lambda$ reverses the inequality:
  in fact $\sigma - \lambda[\chi \mu + (1 - \chi)\nu] = -\frac{\chi(1 - \chi)\lambda^2(\mu -
  \nu)^2}{1 + \mu \lambda + \chi \lambda(\nu - \mu)} \le 0$, which is strictly negative whenever
  $0 < \chi < 1$, $\lambda > 0$, and $0 \le \nu < \mu$ (for example at $\chi = 1/2$, $\lambda = 1$,
  $\mu = 2$, $\nu = 0$, where $\sigma = 1/2 < 1 = \lambda[\chi \mu + (1 - \chi)\nu]$; see
  `fscoSigma_lt_mul_convexComb` and `not_mul_convexComb_le_fscoSigma_counterexample`). Dividing the
  nonnegative numerator of $\sigma$ by $1 + \mu \lambda$ instead yields the sharp lower bound
  $\frac{\lambda[\chi \mu + (1 - \chi)\nu]}{1 + \mu \lambda} \le \sigma$ (`le_fscoSigma`), while
  both $\sigma \le \lambda \mu$ (`fscoSigma_le_mul`) and $\lambda \nu \le \sigma$
  (`mul_le_fscoSigma`), as well as parts (b) and (c), hold as stated, so all complexity results in
  Sections 2–4 are unaffected.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_10073

open Filter PaperLib.Optimization Set Topology
open scoped InnerProductSpace RealInnerProductSpace Matrix

/-! ### Weighted quadratic lower bounds from approximate subgradients -/

section ApproxSubdiffQuadraticLowerBound

/-- Exact convex-combination identity for the squared weighted norm `Matrix.weightedNorm Q` of a
positive-semidefinite matrix `Q` when `a + b = 1`. -/
theorem weightedNorm_smul_add_smul_sq_of_posSemidef {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    {a b : ℝ} (hab : a + b = 1) (x y : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedNorm Q (a • x + b • y) ^ 2 =
      a * Matrix.weightedNorm Q x ^ 2 + b * Matrix.weightedNorm Q y ^ 2 -
        a * b * Matrix.weightedNorm Q (x - y) ^ 2 := by
  simp only [hQ.weightedNorm_eq_norm_choleskyLower, map_add, map_smul, map_sub]
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  have hb : b = 1 - a := by linarith
  subst hb
  ring

/-- Approximate `ε`-subdifferential `∂_{B, ε} f(x)`, matching
`TauCeti.epsSubdifferential B f ε x`. -/
abbrev approxSubdifferential {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (ε : ℝ) (f : E → EReal) (x : E) :
    Set F :=
  TauCeti.epsSubdifferential B f ε x

/-- Quadratic lower bound on `(ψ u).toReal` from an `η`-approximate subgradient `v` at `y` when
`x ↦ (ψ x).toReal - (ξ / 2) * Matrix.weightedNorm Q x ^ 2` is convex on `{x | ψ x ≠ ⊤}`, `Q` is
positive definite, and `0 < τ` (valid for any modulus `ξ : ℝ`, including `0 ≤ ξ` and `0 < ξ`). -/
theorem toReal_ge_add_inner_sub_add_weightedNorm_sq_of_mem_approxSubdifferential {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {ξ η τ : ℝ} {y v u : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ {x | ψ x ≠ ⊤}
      (fun x ↦ (ψ x).toReal - (ξ / 2) * Matrix.weightedNorm Q x ^ 2))
    (hv : v ∈ approxSubdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) η ψ y)
    (hτ : 0 < τ) (hu : ψ u ≠ ⊤) :
    (ψ y).toReal + ⟪v, u - y⟫_ℝ - (1 + τ⁻¹) * η +
      ((1 + τ)⁻¹ * ξ / 2) * Matrix.weightedNorm Q (u - y) ^ 2 ≤ (ψ u).toReal := by
  have hy : ψ y ≠ ⊤ := TauCeti.ne_top_of_mem_epsSubdifferential _ hv
  have h1τ : 0 < 1 + τ := by linarith
  let α : ℝ := τ / (1 + τ)
  have hα_pos : 0 < α := div_pos hτ h1τ
  have h1α : 1 - α = (1 + τ)⁻¹ := by
    dsimp only [α]
    field_simp [h1τ.ne']
    ring
  have h1α_nonneg : 0 ≤ 1 - α := by
    rw [h1α]
    exact inv_nonneg.2 h1τ.le
  let z : EuclideanSpace ℝ (Fin n) := (1 - α) • y + α • u
  have hz : ψ z ≠ ⊤ := hconv.1 hy hu h1α_nonneg hα_pos.le (sub_add_cancel 1 α)
  have hsub := TauCeti.toReal_add_sub_le_toReal_of_mem_epsSubdifferential _ hv hz
  have hzy : z - y = α • (u - y) := by
    dsimp only [z]
    module
  rw [innerₗ_apply_apply, hzy, real_inner_smul_left, real_inner_comm v (u - y)] at hsub
  have hc := hconv.2 hy hu h1α_nonneg hα_pos.le (sub_add_cancel 1 α)
  simp only [smul_eq_mul] at hc
  have hquad := weightedNorm_smul_add_smul_sq_of_posSemidef hQ.posSemidef
    (sub_add_cancel 1 α) y u
  have hneg : Matrix.weightedNorm Q (y - u) = Matrix.weightedNorm Q (u - y) := by
    rw [← neg_sub u y, Matrix.weightedNorm_neg]
  rw [hneg] at hquad
  change (ψ z).toReal - (ξ / 2) * Matrix.weightedNorm Q z ^ 2 ≤ _ at hc
  rw [hquad] at hc
  have hα_inv : α * (1 + τ⁻¹) = 1 := by
    dsimp only [α]
    field_simp [hτ.ne', h1τ.ne']
    ring
  have hmul : α * ((ψ y).toReal + ⟪v, u - y⟫_ℝ - (1 + τ⁻¹) * η +
      ((1 + τ)⁻¹ * ξ / 2) * Matrix.weightedNorm Q (u - y) ^ 2) ≤ α * (ψ u).toReal := by
    calc α * ((ψ y).toReal + ⟪v, u - y⟫_ℝ - (1 + τ⁻¹) * η +
          ((1 + τ)⁻¹ * ξ / 2) * Matrix.weightedNorm Q (u - y) ^ 2)
        = α * (ψ y).toReal + α * ⟪v, u - y⟫_ℝ - (α * (1 + τ⁻¹)) * η +
            α * ((1 - α) * ξ / 2) * Matrix.weightedNorm Q (u - y) ^ 2 := by
          rw [← h1α]
          ring
      _ = α * (ψ y).toReal + α * ⟪v, u - y⟫_ℝ - η +
            α * ((1 - α) * ξ / 2) * Matrix.weightedNorm Q (u - y) ^ 2 := by
          rw [hα_inv, one_mul]
      _ ≤ α * (ψ u).toReal := by linarith
  exact le_of_mul_le_mul_left hmul hα_pos

/-- Global extended-real weighted quadratic lower bound on `ψ u` for all
`u : EuclideanSpace ℝ (Fin n)` from an `η`-approximate subgradient `v` at `y` when `Q` is positive
definite, `0 < τ`, and `x ↦ (ψ x).toReal - (ξ / 2) * Matrix.weightedNorm Q x ^ 2` is convex on
`{x | ψ x ≠ ⊤}`. -/
theorem ereal_ge_of_mem_approxSubdifferential_weightedNorm {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {ξ η τ : ℝ} {y v : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ {x | ψ x ≠ ⊤}
      (fun x ↦ (ψ x).toReal - (ξ / 2) * Matrix.weightedNorm Q x ^ 2))
    (hv : v ∈ approxSubdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) η ψ y)
    (hτ : 0 < τ) (u : EuclideanSpace ℝ (Fin n)) :
    ψ y + ((⟪v, u - y⟫_ℝ - (1 + τ⁻¹) * η +
      ((1 + τ)⁻¹ * ξ / 2) * Matrix.weightedNorm Q (u - y) ^ 2 : ℝ) : EReal) ≤ ψ u := by
  rcases eq_or_ne (ψ u) ⊤ with hu | hu
  · rw [hu]
    exact le_top
  · have hy_top := TauCeti.ne_top_of_mem_epsSubdifferential _ hv
    have hy_bot := TauCeti.ne_bot_of_mem_epsSubdifferential _ hv
    have hu_bot := TauCeti.apply_ne_bot_of_mem_epsSubdifferential _ hv u
    rw [← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_toReal hu hu_bot, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    have hreal := toReal_ge_add_inner_sub_add_weightedNorm_sq_of_mem_approxSubdifferential
      hQ hconv hv hτ hu
    linarith

/-- Euclidean specialization (`Q = 1`) of the approximate-subdifferential quadratic lower bound
parameterized by `ζ ∈ [0, 1)` (corresponding to `τ = (1 - ζ) / ζ` for `0 < ζ` and the plain
`η`-subgradient inequality at `ζ = 0`). -/
theorem toReal_ge_of_mem_approxSubdifferential_zeta {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} {ξ η ζ : ℝ}
    {y v u : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ {x | ψ x ≠ ⊤} (fun x ↦ (ψ x).toReal - (ξ / 2) * ‖x‖ ^ 2))
    (hv : v ∈ approxSubdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) η ψ y)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (hu : ψ u ≠ ⊤) :
    (ψ y).toReal + ⟪v, u - y⟫_ℝ - η / (1 - ζ) + (ζ * ξ / 2) * ‖u - y‖ ^ 2 ≤ (ψ u).toReal := by
  rcases eq_or_lt_of_le hζ0 with rfl | hζ_pos
  · have hsub := TauCeti.toReal_add_sub_le_toReal_of_mem_epsSubdifferential _ hv hu
    rw [innerₗ_apply_apply, real_inner_comm v (u - y)] at hsub
    simpa using hsub
  · have h1ζ : 0 < 1 - ζ := sub_pos.2 hζ1
    let τ : ℝ := (1 - ζ) / ζ
    have hτ : 0 < τ := div_pos h1ζ hζ_pos
    have hconv' : ConvexOn ℝ {x | ψ x ≠ ⊤}
        (fun x ↦ (ψ x).toReal - (ξ / 2) *
          Matrix.weightedNorm (1 : Matrix (Fin n) (Fin n) ℝ) x ^ 2) := by
      simpa only [Matrix.weightedNorm_one] using hconv
    have h1_pos : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef :=
      (Matrix.isUnit_iff_posDef_of_transpose_mul_self
        (by simp : (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * 1 = 1)).mp isUnit_one
    have hmain := toReal_ge_add_inner_sub_add_weightedNorm_sq_of_mem_approxSubdifferential
      h1_pos hconv' hv hτ hu
    rw [Matrix.weightedNorm_one] at hmain
    have h1τ : (1 + τ)⁻¹ = ζ := by
      dsimp only [τ]
      field_simp [hζ_pos.ne']
      ring
    have h1τ_inv : (1 + τ⁻¹) * η = η / (1 - ζ) := by
      dsimp only [τ]
      field_simp [hζ_pos.ne', h1ζ.ne']
      ring
    rw [h1τ, h1τ_inv] at hmain
    exact hmain

/-- Companion to `toReal_ge_of_mem_approxSubdifferential_zeta` stated directly in terms of
`TauCeti.IsStrongConvexEReal ξ ψ`. -/
theorem toReal_ge_of_isStrongConvexEReal_of_mem_approxSubdifferential_zeta {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} {ξ η ζ : ℝ}
    {y v u : EuclideanSpace ℝ (Fin n)}
    (hψ : TauCeti.IsStrongConvexEReal ξ ψ)
    (hv : v ∈ approxSubdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) η ψ y)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (hu : ψ u ≠ ⊤) :
    (ψ y).toReal + ⟪v, u - y⟫_ℝ - η / (1 - ζ) + (ζ * ξ / 2) * ‖u - y‖ ^ 2 ≤ (ψ u).toReal :=
  toReal_ge_of_mem_approxSubdifferential_zeta
    (strongConvexOn_iff_convex.mp ((TauCeti.isStrongConvexEReal_iff.mp hψ).2)) hv hζ0 hζ1 hu

end ApproxSubdiffQuadraticLowerBound

/-! ### Contraction recurrence and complexity threshold -/

section ContractionRecurrence

private lemma sum_Icc_contraction_telescope (α : ℕ → ℝ) (σ : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (1 + σ) ^ (j - 1) * (α (j - 1) - (1 + σ) * α j) =
      α 0 - (1 + σ) ^ k * α k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ih, Nat.add_sub_cancel]
    ring

private lemma mul_sum_Icc_one_add_pow (σ : ℝ) (k : ℕ) :
    σ * ∑ j ∈ Finset.Icc 1 k, (1 + σ) ^ (j - 1) = (1 + σ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), mul_add, ih, Nat.add_sub_cancel]
    ring

private lemma exp_div_one_add_le {σ : ℝ} (hσ : 0 ≤ σ) :
    Real.exp (σ / (1 + σ)) ≤ 1 + σ := by
  have h1σ : 0 < 1 + σ := by linarith
  have hexp : 0 < Real.exp (σ / (1 + σ)) := Real.exp_pos _
  have hle := Real.add_one_le_exp (-(σ / (1 + σ)))
  have hlhs : (-(σ / (1 + σ)) + 1) * (1 + σ) = 1 := by
    field_simp [h1σ.ne']
    ring
  have hrhs : Real.exp (-(σ / (1 + σ))) * Real.exp (σ / (1 + σ)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hmul : (-(σ / (1 + σ)) + 1) * ((1 + σ) * Real.exp (σ / (1 + σ))) ≤
      Real.exp (-(σ / (1 + σ))) * ((1 + σ) * Real.exp (σ / (1 + σ))) :=
    mul_le_mul_of_nonneg_right hle (mul_pos h1σ hexp).le
  have hl : (-(σ / (1 + σ)) + 1) * ((1 + σ) * Real.exp (σ / (1 + σ))) =
      Real.exp (σ / (1 + σ)) := by
    calc (-(σ / (1 + σ)) + 1) * ((1 + σ) * Real.exp (σ / (1 + σ)))
        = ((-(σ / (1 + σ)) + 1) * (1 + σ)) * Real.exp (σ / (1 + σ)) := by ring
      _ = Real.exp (σ / (1 + σ)) := by rw [hlhs, one_mul]
  have hr : Real.exp (-(σ / (1 + σ))) * ((1 + σ) * Real.exp (σ / (1 + σ))) = 1 + σ := by
    calc Real.exp (-(σ / (1 + σ))) * ((1 + σ) * Real.exp (σ / (1 + σ)))
        = (Real.exp (-(σ / (1 + σ))) * Real.exp (σ / (1 + σ))) * (1 + σ) := by ring
      _ = 1 + σ := by rw [hrhs, one_mul]
  linarith

/-- Weighted telescoping upper bound on `min_{1 ≤ j ≤ k} η j` for sequences satisfying
`γ j * η j ≤ α (j - 1) - (1 + σ) * α j + γ j * δ` with `0 ≤ σ` and `0 < γLow ≤ γ j`. -/
theorem inf_Icc_le_of_contraction_recurrence {γ η α : ℕ → ℝ} {σ δ γLow : ℝ}
    (hσ : 0 ≤ σ) (hγLow : 0 < γLow) (hγ : ∀ j, 1 ≤ j → γLow ≤ γ j)
    (hrec : ∀ j, 1 ≤ j → γ j * η j ≤ α (j - 1) - (1 + σ) * α j + γ j * δ)
    {k : ℕ} (hk : 1 ≤ k) :
    (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) η ≤
      (α 0 - (1 + σ) ^ k * α k) /
        (∑ j ∈ Finset.Icc 1 k, (1 + σ) ^ (j - 1) * γ j) + δ := by
  let m := (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) η
  let S := ∑ j ∈ Finset.Icc 1 k, (1 + σ) ^ (j - 1) * γ j
  have h1σ : 0 < 1 + σ := by linarith
  have hw_pos : ∀ j ∈ Finset.Icc 1 k, 0 < (1 + σ) ^ (j - 1) * γ j := fun j hj ↦
    mul_pos (pow_pos h1σ _) (hγLow.trans_le (hγ j (Finset.mem_Icc.mp hj).1))
  have hS_pos : 0 < S :=
    Finset.sum_pos hw_pos (Finset.nonempty_Icc.mpr hk)
  have hsum_le : S * m ≤ α 0 - (1 + σ) ^ k * α k + S * δ := by
    calc S * m
        = ∑ j ∈ Finset.Icc 1 k, (1 + σ) ^ (j - 1) * γ j * m := Finset.sum_mul _ _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 k, (1 + σ) ^ (j - 1) * γ j * η j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le η hj)
          (mul_nonneg (pow_nonneg h1σ.le _) (hγLow.le.trans (hγ j (Finset.mem_Icc.mp hj).1)))
      _ ≤ ∑ j ∈ Finset.Icc 1 k,
            (1 + σ) ^ (j - 1) * (α (j - 1) - (1 + σ) * α j + γ j * δ) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hrec j (Finset.mem_Icc.mp hj).1) (pow_nonneg h1σ.le _)
      _ = (∑ j ∈ Finset.Icc 1 k, (1 + σ) ^ (j - 1) * (α (j - 1) - (1 + σ) * α j)) +
            ∑ j ∈ Finset.Icc 1 k, (1 + σ) ^ (j - 1) * γ j * δ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = α 0 - (1 + σ) ^ k * α k + S * δ := by
        rw [sum_Icc_contraction_telescope, ← Finset.sum_mul]
  have hdiv : m ≤ (α 0 - (1 + σ) ^ k * α k + S * δ) / S :=
    (le_div_iff₀ hS_pos).2 (by rw [mul_comm]; exact hsum_le)
  have hsplit : (α 0 - (1 + σ) ^ k * α k + S * δ) / S =
      (α 0 - (1 + σ) ^ k * α k) / S + δ := by
    rw [add_div, mul_div_cancel_left₀ δ hS_pos.ne']
  linarith

/-- Existential attainment form of `inf_Icc_le_of_contraction_recurrence`. -/
theorem exists_mem_Icc_le_of_contraction_recurrence {γ η α : ℕ → ℝ} {σ δ γLow : ℝ}
    (hσ : 0 ≤ σ) (hγLow : 0 < γLow) (hγ : ∀ j, 1 ≤ j → γLow ≤ γ j)
    (hrec : ∀ j, 1 ≤ j → γ j * η j ≤ α (j - 1) - (1 + σ) * α j + γ j * δ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ j ∈ Finset.Icc 1 k,
      η j ≤ (α 0 - (1 + σ) ^ k * α k) /
        (∑ i ∈ Finset.Icc 1 k, (1 + σ) ^ (i - 1) * γ i) + δ := by
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_Icc.mpr hk) η
  exact ⟨j, hj, hjeq ▸ inf_Icc_le_of_contraction_recurrence hσ hγLow hγ hrec hk⟩

/-- Iteration-complexity threshold associated with the contraction recurrence
`γ_j * η_j ≤ α_{j-1} - (1 + σ) * α_j + γ_j * δ`: equals `α₀ / (γLow * δ)` when `σ = 0`, and
`min (((1 + σ) / σ) * Real.log (σ * α₀ / (γLow * δ) + 1)) (α₀ / (γLow * δ))` otherwise. -/
def recurComplexityBound (σ α₀ γLow δ : ℝ) : ℝ :=
  if σ = 0 then α₀ / (γLow * δ)
  else min (((1 + σ) / σ) * Real.log (σ * α₀ / (γLow * δ) + 1)) (α₀ / (γLow * δ))

/-- Definitional unfolding of `recurComplexityBound`. -/
theorem recurComplexityBound_def (σ α₀ γLow δ : ℝ) :
    recurComplexityBound σ α₀ γLow δ =
      if σ = 0 then α₀ / (γLow * δ)
      else min (((1 + σ) / σ) * Real.log (σ * α₀ / (γLow * δ) + 1)) (α₀ / (γLow * δ)) := rfl

/-- Evaluation of `recurComplexityBound` at zero contraction modulus `σ = 0`. -/
@[simp]
theorem recurComplexityBound_zero (α₀ γLow δ : ℝ) :
    recurComplexityBound 0 α₀ γLow δ = α₀ / (γLow * δ) := by
  simp [recurComplexityBound_def]

/-- Evaluation of `recurComplexityBound` for nonzero contraction modulus `σ ≠ 0`. -/
theorem recurComplexityBound_of_ne_zero {σ : ℝ} (hσ : σ ≠ 0) (α₀ γLow δ : ℝ) :
    recurComplexityBound σ α₀ γLow δ =
      min (((1 + σ) / σ) * Real.log (σ * α₀ / (γLow * δ) + 1)) (α₀ / (γLow * δ)) := by
  simp [recurComplexityBound_def, hσ]

/-- Universal sublinear upper bound `recurComplexityBound σ α₀ γLow δ ≤ α₀ / (γLow * δ)`. -/
theorem recurComplexityBound_le_div (σ α₀ γLow δ : ℝ) :
    recurComplexityBound σ α₀ γLow δ ≤ α₀ / (γLow * δ) := by
  rw [recurComplexityBound_def]
  split_ifs
  · exact le_rfl
  · exact min_le_right _ _

/-- As `σ → 0⁺`, the logarithmic complexity term
`((1 + σ) / σ) * Real.log (σ * α₀ / (γLow * δ) + 1)` converges to `α₀ / (γLow * δ)`. -/
theorem tendsto_one_add_div_mul_log_nhdsGT_zero (α₀ γLow δ : ℝ) :
    Tendsto (fun σ : ℝ ↦ ((1 + σ) / σ) * Real.log (σ * α₀ / (γLow * δ) + 1))
      (𝓝[>] 0) (𝓝 (α₀ / (γLow * δ))) := by
  let c : ℝ := α₀ / (γLow * δ)
  have hderiv : HasDerivAt (fun σ : ℝ ↦ Real.log (σ * c + 1)) c 0 := by
    have hlin : HasDerivAt (fun σ : ℝ ↦ σ * c + 1) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const c |>.add_const (1 : ℝ)
    simpa using hlin.log (by norm_num)
  have hslope : Tendsto (fun σ : ℝ ↦ σ⁻¹ * Real.log (σ * c + 1)) (𝓝[≠] 0) (𝓝 c) := by
    simpa [slope_def_field] using hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have hslope_gt : Tendsto (fun σ : ℝ ↦ σ⁻¹ * Real.log (σ * c + 1)) (𝓝[>] 0) (𝓝 c) :=
    hslope.mono_left (nhdsWithin_mono 0 fun _ hgt ↦ ne_of_gt hgt)
  have hc : ContinuousWithinAt (fun σ : ℝ ↦ 1 + σ) (Ioi 0) 0 :=
    (continuous_const.add continuous_id).continuousWithinAt
  have h1 : Tendsto (fun σ : ℝ ↦ 1 + σ) (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using hc.tendsto
  have hprod := h1.mul hslope_gt
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ _
  dsimp only [c]
  rw [mul_div_assoc]
  ring

/-- Right-continuity of `recurComplexityBound` at `σ = 0`: as `σ → 0⁺`,
`recurComplexityBound σ α₀ γLow δ` converges to `α₀ / (γLow * δ)`. -/
theorem tendsto_recurComplexityBound_nhdsGT_zero (α₀ γLow δ : ℝ) :
    Tendsto (fun σ : ℝ ↦ recurComplexityBound σ α₀ γLow δ)
      (𝓝[>] 0) (𝓝 (α₀ / (γLow * δ))) := by
  have hlog := tendsto_one_add_div_mul_log_nhdsGT_zero α₀ γLow δ
  have hmin : Tendsto
      (fun σ : ℝ ↦ min (((1 + σ) / σ) * Real.log (σ * α₀ / (γLow * δ) + 1)) (α₀ / (γLow * δ)))
      (𝓝[>] 0) (𝓝 (α₀ / (γLow * δ))) := by
    simpa only [min_self] using hlog.min (tendsto_const_nhds (x := α₀ / (γLow * δ)))
  refine hmin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  exact (recurComplexityBound_of_ne_zero hσ.ne' α₀ γLow δ).symm

/-- Whenever `0 ≤ α j`, `0 < δ`, and `recurComplexityBound σ (α 0) γLow δ ≤ k`, the contraction
recurrence guarantees `min_{1 ≤ j ≤ k} η j ≤ 2 * δ`. -/
theorem inf_Icc_le_two_mul_of_ge_recurComplexityBound {γ η α : ℕ → ℝ} {σ δ γLow : ℝ}
    (hσ : 0 ≤ σ) (hδ : 0 < δ) (hγLow : 0 < γLow) (hγ : ∀ j, 1 ≤ j → γLow ≤ γ j)
    (hrec : ∀ j, 1 ≤ j → γ j * η j ≤ α (j - 1) - (1 + σ) * α j + γ j * δ)
    (hα : ∀ j, 0 ≤ α j) {k : ℕ} (hk : 1 ≤ k)
    (hk_bound : recurComplexityBound σ (α 0) γLow δ ≤ (k : ℝ)) :
    (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) η ≤ 2 * δ := by
  have hpart_a := inf_Icc_le_of_contraction_recurrence hσ hγLow hγ hrec hk
  let S := ∑ j ∈ Finset.Icc 1 k, (1 + σ) ^ (j - 1) * γ j
  let G := ∑ j ∈ Finset.Icc 1 k, (1 + σ) ^ (j - 1)
  have h1σ : 1 ≤ 1 + σ := by linarith
  have hk_le_G : (k : ℝ) ≤ G := by
    calc (k : ℝ)
        = ∑ _j ∈ Finset.Icc 1 k, (1 : ℝ) := by simp [Nat.card_Icc]
      _ ≤ G := Finset.sum_le_sum fun j _ ↦ one_le_pow₀ h1σ
  have hG_pos : 0 < G := by
    have hk_pos : (0 : ℝ) < k :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk))
    exact hk_pos.trans_le hk_le_G
  have hγG_le_S : γLow * G ≤ S := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hγ j (Finset.mem_Icc.mp hj).1)
      (pow_nonneg (zero_le_one.trans h1σ) _)
  have hγG_pos : 0 < γLow * G := mul_pos hγLow hG_pos
  have hS_pos : 0 < S := hγG_pos.trans_le hγG_le_S
  have hnum_le : α 0 - (1 + σ) ^ k * α k ≤ α 0 := by
    have hnonneg : 0 ≤ (1 + σ) ^ k * α k :=
      mul_nonneg (pow_nonneg (zero_le_one.trans h1σ) k) (hα k)
    linarith
  have hfrac_le : (α 0 - (1 + σ) ^ k * α k) / S ≤ α 0 / (γLow * G) :=
    (div_le_div_of_nonneg_right hnum_le hS_pos.le).trans
      (div_le_div_of_nonneg_left (hα 0) hγG_pos hγG_le_S)
  suffices hgoal : α 0 ≤ γLow * δ * G by
    have hdiv_le_δ : α 0 / (γLow * G) ≤ δ := by
      rw [div_le_iff₀ hγG_pos]
      linarith
    linarith
  have hγδ_pos : 0 < γLow * δ := mul_pos hγLow hδ
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · rw [recurComplexityBound_zero, div_le_iff₀ hγδ_pos] at hk_bound
    nlinarith
  · rw [recurComplexityBound_of_ne_zero hσ_pos.ne', min_le_iff] at hk_bound
    rcases hk_bound with hlog_le | hsub_le
    · have h1σ_pos : 0 < 1 + σ := by linarith
      have hlog_bound : Real.log (σ * α 0 / (γLow * δ) + 1) ≤ (k : ℝ) * (σ / (1 + σ)) := by
        have hmul := mul_le_mul_of_nonneg_right hlog_le (div_pos hσ_pos h1σ_pos).le
        have hcancel : ((1 + σ) / σ) * (σ / (1 + σ)) = 1 := by
          field_simp [hσ_pos.ne', h1σ_pos.ne']
        rwa [mul_right_comm, hcancel, one_mul] at hmul
      have harg_pos : 0 < σ * α 0 / (γLow * δ) + 1 := by
        have : 0 ≤ σ * α 0 / (γLow * δ) := div_nonneg (mul_nonneg hσ_pos.le (hα 0)) hγδ_pos.le
        linarith
      have hexp_le : σ * α 0 / (γLow * δ) + 1 ≤ (1 + σ) ^ k := by
        calc σ * α 0 / (γLow * δ) + 1
            = Real.exp (Real.log (σ * α 0 / (γLow * δ) + 1)) := (Real.exp_log harg_pos).symm
          _ ≤ Real.exp ((k : ℝ) * (σ / (1 + σ))) := Real.exp_le_exp.mpr hlog_bound
          _ = (Real.exp (σ / (1 + σ))) ^ k := Real.exp_nat_mul _ k
          _ ≤ (1 + σ) ^ k := pow_le_pow_left₀ (Real.exp_nonneg _) (exp_div_one_add_le hσ_pos.le) k
      have hgeom : σ * G = (1 + σ) ^ k - 1 := mul_sum_Icc_one_add_pow σ k
      have hσ_mul : σ * α 0 / (γLow * δ) ≤ σ * G := by linarith
      rw [div_le_iff₀ hγδ_pos] at hσ_mul
      have hmul_comm : σ * (γLow * δ * G) = σ * G * (γLow * δ) := by ring
      exact le_of_mul_le_mul_left (by linarith) hσ_pos
    · rw [div_le_iff₀ hγδ_pos] at hsub_le
      calc α 0 ≤ (k : ℝ) * (γLow * δ) := hsub_le
        _ ≤ G * (γLow * δ) := mul_le_mul_of_nonneg_right hk_le_G hγδ_pos.le
        _ = γLow * δ * G := by ring

/-- Existential attainment form of `inf_Icc_le_two_mul_of_ge_recurComplexityBound`. -/
theorem exists_mem_Icc_le_two_mul_of_ge_recurComplexityBound {γ η α : ℕ → ℝ} {σ δ γLow : ℝ}
    (hσ : 0 ≤ σ) (hδ : 0 < δ) (hγLow : 0 < γLow) (hγ : ∀ j, 1 ≤ j → γLow ≤ γ j)
    (hrec : ∀ j, 1 ≤ j → γ j * η j ≤ α (j - 1) - (1 + σ) * α j + γ j * δ)
    (hα : ∀ j, 0 ≤ α j) {k : ℕ} (hk : 1 ≤ k)
    (hk_bound : recurComplexityBound σ (α 0) γLow δ ≤ (k : ℝ)) :
    ∃ j ∈ Finset.Icc 1 k, η j ≤ 2 * δ := by
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_Icc.mpr hk) η
  exact ⟨j, hj, hjeq ▸
    inf_Icc_le_two_mul_of_ge_recurComplexityBound hσ hδ hγLow hγ hrec hα hk hk_bound⟩

end ContractionRecurrence

/-! ### FSCO contraction modulus and complexity formula -/

section FscoSigmaAndComplexity

/-- The FSCO proximal contraction modulus
`λ * (ν * (1 + μ * λ) + χ * (μ - ν)) / (1 + μ * λ + χ * λ * (ν - μ))`. -/
def fscoSigma (χ lam μ ν : ℝ) : ℝ :=
  lam * (ν * (1 + μ * lam) + χ * (μ - ν)) / (1 + μ * lam + χ * lam * (ν - μ))

/-- Definitional unfolding of `fscoSigma`. -/
theorem fscoSigma_def (χ lam μ ν : ℝ) :
    fscoSigma χ lam μ ν =
      lam * (ν * (1 + μ * lam) + χ * (μ - ν)) / (1 + μ * lam + χ * lam * (ν - μ)) := rfl

/-- Positivity of the denominator `1 + μ * lam + χ * lam * (ν - μ)` of `fscoSigma` whenever
`χ < 1`, `0 < lam`, and `0 ≤ ν ≤ μ`. -/
theorem fscoSigma_denom_pos {χ lam μ ν : ℝ}
    (hχ1 : χ < 1) (hlam : 0 < lam) (hν0 : 0 ≤ ν) (hνμ : ν ≤ μ) :
    0 < 1 + μ * lam + χ * lam * (ν - μ) := by
  have h1 : 0 ≤ (1 - χ) * lam * (μ - ν) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 hχ1.le) hlam.le) (sub_nonneg.2 hνμ)
  have h2 : 0 ≤ lam * ν := mul_nonneg hlam.le hν0
  have hid : 1 + μ * lam + χ * lam * (ν - μ) = 1 + (1 - χ) * lam * (μ - ν) + lam * ν := by ring
  linarith

/-- At `(μ, ν) = (0, 0)`, `fscoSigma` vanishes identically. -/
@[simp]
theorem fscoSigma_zero_mu (χ lam : ℝ) : fscoSigma χ lam 0 0 = 0 := by
  simp [fscoSigma_def]

/-- When `ν = μ ≥ 0` and `0 < lam`, `fscoSigma χ lam μ μ = lam * μ`. -/
theorem fscoSigma_self (χ : ℝ) {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) :
    fscoSigma χ lam μ μ = lam * μ := by
  have hpos : 0 < 1 + μ * lam := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hμ hlam.le)
  rw [fscoSigma_def, sub_self, mul_zero, mul_zero, add_zero, add_zero, div_eq_iff hpos.ne']
  ring

/-- Nonnegativity of `fscoSigma` for `0 ≤ χ < 1`, `0 < lam`, and `0 ≤ ν ≤ μ`. -/
theorem fscoSigma_nonneg {χ lam μ ν : ℝ}
    (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hlam : 0 < lam) (hν0 : 0 ≤ ν) (hνμ : ν ≤ μ) :
    0 ≤ fscoSigma χ lam μ ν := by
  rw [fscoSigma_def]
  have hμ0 : 0 ≤ μ := hν0.trans hνμ
  have hnum : 0 ≤ lam * (ν * (1 + μ * lam) + χ * (μ - ν)) :=
    mul_nonneg hlam.le (add_nonneg
      (mul_nonneg hν0 (by linarith [mul_nonneg hμ0 hlam.le]))
      (mul_nonneg hχ0 (sub_nonneg.2 hνμ)))
  exact div_nonneg hnum (fscoSigma_denom_pos hχ1 hlam hν0 hνμ).le

private lemma fscoSigma_inner_pos_of_chi_pos {χ lam μ ν : ℝ}
    (hχ0 : 0 < χ) (hχ1 : χ < 1) (hlam : 0 < lam) (hμ : 0 < μ) (hν0 : 0 ≤ ν) :
    0 < ν * (1 + μ * lam) + χ * (μ - ν) := by
  have h1 : 0 ≤ ν * (μ * lam) := mul_nonneg hν0 (mul_pos hμ hlam).le
  have h2 : 0 ≤ (1 - χ) * ν := mul_nonneg (sub_pos.2 hχ1).le hν0
  have h3 : 0 < χ * μ := mul_pos hχ0 hμ
  have hid : ν * (1 + μ * lam) + χ * (μ - ν) = ν * (μ * lam) + (1 - χ) * ν + χ * μ := by ring
  linarith

private lemma fscoSigma_inner_pos_of_nu_pos {χ lam μ ν : ℝ}
    (hχ0 : 0 ≤ χ) (hlam : 0 < lam) (hν0 : 0 < ν) (hνμ : ν ≤ μ) :
    0 < ν * (1 + μ * lam) + χ * (μ - ν) :=
  add_pos_of_pos_of_nonneg (mul_pos hν0 (by linarith [mul_pos (hν0.trans_le hνμ) hlam]))
    (mul_nonneg hχ0 (sub_nonneg.2 hνμ))

/-- Strict positivity of `fscoSigma` when `0 < χ < 1`, `0 < lam`, `0 < μ`, and `0 ≤ ν ≤ μ`. -/
theorem fscoSigma_pos_of_chi_pos {χ lam μ ν : ℝ}
    (hχ0 : 0 < χ) (hχ1 : χ < 1) (hlam : 0 < lam) (hμ : 0 < μ) (hν0 : 0 ≤ ν) (hνμ : ν ≤ μ) :
    0 < fscoSigma χ lam μ ν := by
  rw [fscoSigma_def]
  exact div_pos (mul_pos hlam (fscoSigma_inner_pos_of_chi_pos hχ0 hχ1 hlam hμ hν0))
    (fscoSigma_denom_pos hχ1 hlam hν0 hνμ)

/-- Strict positivity of `fscoSigma` when `0 ≤ χ < 1`, `0 < lam`, and `0 < ν ≤ μ`. -/
theorem fscoSigma_pos_of_nu_pos {χ lam μ ν : ℝ}
    (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hlam : 0 < lam) (hν0 : 0 < ν) (hνμ : ν ≤ μ) :
    0 < fscoSigma χ lam μ ν := by
  rw [fscoSigma_def]
  exact div_pos (mul_pos hlam (fscoSigma_inner_pos_of_nu_pos hχ0 hlam hν0 hνμ))
    (fscoSigma_denom_pos hχ1 hlam hν0.le hνμ)

/-- Sharp lower bound `lam * (χ * μ + (1 - χ) * ν) / (1 + μ * lam) ≤ fscoSigma χ lam μ ν`
obtained by bounding the positive denominator `1 + μ * lam + χ * lam * (ν - μ)` above by
`1 + μ * lam`. -/
theorem le_fscoSigma {χ lam μ ν : ℝ}
    (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hlam : 0 < lam) (hν0 : 0 ≤ ν) (hνμ : ν ≤ μ) :
    lam * (χ * μ + (1 - χ) * ν) / (1 + μ * lam) ≤ fscoSigma χ lam μ ν := by
  rw [fscoSigma_def]
  have hD := fscoSigma_denom_pos hχ1 hlam hν0 hνμ
  have hμ0 : 0 ≤ μ := hν0.trans hνμ
  have h1μ : 0 < 1 + μ * lam := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hμ0 hlam.le)
  rw [div_le_div_iff₀ h1μ hD]
  have hnum_ge : lam * (χ * μ + (1 - χ) * ν) ≤ lam * (ν * (1 + μ * lam) + χ * (μ - ν)) := by
    have hextra : 0 ≤ lam * (ν * (μ * lam)) :=
      mul_nonneg hlam.le (mul_nonneg hν0 (mul_nonneg hμ0 hlam.le))
    linarith
  have hden_le : 1 + μ * lam + χ * lam * (ν - μ) ≤ 1 + μ * lam := by
    have : 0 ≤ χ * lam * (μ - ν) := mul_nonneg (mul_nonneg hχ0 hlam.le) (sub_nonneg.2 hνμ)
    linarith
  have hcomb_nonneg : 0 ≤ lam * (χ * μ + (1 - χ) * ν) :=
    mul_nonneg hlam.le (add_nonneg (mul_nonneg hχ0 hμ0)
      (mul_nonneg (sub_nonneg.2 hχ1.le) hν0))
  calc lam * (χ * μ + (1 - χ) * ν) * (1 + μ * lam + χ * lam * (ν - μ))
      ≤ lam * (χ * μ + (1 - χ) * ν) * (1 + μ * lam) :=
        mul_le_mul_of_nonneg_left hden_le hcomb_nonneg
    _ ≤ lam * (ν * (1 + μ * lam) + χ * (μ - ν)) * (1 + μ * lam) :=
        mul_le_mul_of_nonneg_right hnum_ge h1μ.le

/-- Exact convex-combination upper bound `fscoSigma χ lam μ ν ≤ lam * (χ * μ + (1 - χ) * ν)`
for `0 ≤ χ < 1`, `0 < lam`, and `0 ≤ ν ≤ μ`. -/
theorem fscoSigma_le_mul_convexComb {χ lam μ ν : ℝ}
    (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hlam : 0 < lam) (hν0 : 0 ≤ ν) (hνμ : ν ≤ μ) :
    fscoSigma χ lam μ ν ≤ lam * (χ * μ + (1 - χ) * ν) := by
  rw [fscoSigma_def, div_le_iff₀ (fscoSigma_denom_pos hχ1 hlam hν0 hνμ)]
  have hdiff : lam * (χ * μ + (1 - χ) * ν) * (1 + μ * lam + χ * lam * (ν - μ)) -
      lam * (ν * (1 + μ * lam) + χ * (μ - ν)) =
        χ * (1 - χ) * lam ^ 2 * (μ - ν) ^ 2 := by ring
  have hnonneg : 0 ≤ χ * (1 - χ) * lam ^ 2 * (μ - ν) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hχ0 (sub_nonneg.2 hχ1.le)) (sq_nonneg lam))
      (sq_nonneg (μ - ν))
  linarith

/-- Whenever `0 < χ < 1`, `0 < lam`, and `0 ≤ ν < μ`, `fscoSigma χ lam μ ν` is strictly smaller
than `lam * (χ * μ + (1 - χ) * ν)`. -/
theorem fscoSigma_lt_mul_convexComb {χ lam μ ν : ℝ}
    (hχ0 : 0 < χ) (hχ1 : χ < 1) (hlam : 0 < lam) (hν0 : 0 ≤ ν) (hνμ : ν < μ) :
    fscoSigma χ lam μ ν < lam * (χ * μ + (1 - χ) * ν) := by
  rw [fscoSigma_def, div_lt_iff₀ (fscoSigma_denom_pos hχ1 hlam hν0 hνμ.le)]
  have hdiff : lam * (χ * μ + (1 - χ) * ν) * (1 + μ * lam + χ * lam * (ν - μ)) -
      lam * (ν * (1 + μ * lam) + χ * (μ - ν)) =
        χ * (1 - χ) * lam ^ 2 * (μ - ν) ^ 2 := by ring
  have hpos : 0 < χ * (1 - χ) * lam ^ 2 * (μ - ν) ^ 2 :=
    mul_pos (mul_pos (mul_pos hχ0 (sub_pos.2 hχ1)) (sq_pos_of_pos hlam))
      (sq_pos_of_pos (sub_pos.2 hνμ))
  linarith

/-- Explicit numerical witness `(χ, lam, μ, ν) = (1 / 2, 1, 2, 0)` satisfying `0 ≤ χ < 1`,
`0 < lam`, `0 < μ`, and `0 ≤ ν ≤ μ` for which `fscoSigma χ lam μ ν = 1 / 2 < 1 =
lam * (χ * μ + (1 - χ) * ν)`. -/
theorem not_mul_convexComb_le_fscoSigma_counterexample :
    ∃ χ lam μ ν : ℝ, 0 ≤ χ ∧ χ < 1 ∧ 0 < lam ∧ 0 < μ ∧ 0 ≤ ν ∧ ν ≤ μ ∧
      ¬ (lam * (χ * μ + (1 - χ) * ν) ≤ fscoSigma χ lam μ ν) := by
  refine ⟨1 / 2, 1, 2, 0, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  rw [fscoSigma_def]
  norm_num

/-- Upper bound `fscoSigma χ lam μ ν ≤ lam * μ` for `χ < 1`, `0 < lam`, and `0 ≤ ν ≤ μ`. -/
theorem fscoSigma_le_mul {χ lam μ ν : ℝ}
    (hχ1 : χ < 1) (hlam : 0 < lam) (hν0 : 0 ≤ ν) (hνμ : ν ≤ μ) :
    fscoSigma χ lam μ ν ≤ lam * μ := by
  rw [fscoSigma_def, div_le_iff₀ (fscoSigma_denom_pos hχ1 hlam hν0 hνμ)]
  have hdiff : lam * μ * (1 + μ * lam + χ * lam * (ν - μ)) -
      lam * (ν * (1 + μ * lam) + χ * (μ - ν)) =
        lam * (μ - ν) * (1 + μ * lam) * (1 - χ) := by ring
  have hμ0 : 0 ≤ μ := hν0.trans hνμ
  have hnonneg : 0 ≤ lam * (μ - ν) * (1 + μ * lam) * (1 - χ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hlam.le (sub_nonneg.2 hνμ))
      (by linarith [mul_nonneg hμ0 hlam.le])) (sub_nonneg.2 hχ1.le)
  linarith

/-- Lower bound `lam * ν ≤ fscoSigma χ lam μ ν` for `0 ≤ χ < 1`, `0 < lam`, and `0 ≤ ν ≤ μ`. -/
theorem mul_le_fscoSigma {χ lam μ ν : ℝ}
    (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hlam : 0 < lam) (hν0 : 0 ≤ ν) (hνμ : ν ≤ μ) :
    lam * ν ≤ fscoSigma χ lam μ ν := by
  rw [fscoSigma_def, le_div_iff₀ (fscoSigma_denom_pos hχ1 hlam hν0 hνμ)]
  have hdiff : lam * (ν * (1 + μ * lam) + χ * (μ - ν)) -
      lam * ν * (1 + μ * lam + χ * lam * (ν - μ)) =
        χ * lam * (μ - ν) * (1 + lam * ν) := by ring
  have hnonneg : 0 ≤ χ * lam * (μ - ν) * (1 + lam * ν) :=
    mul_nonneg (mul_nonneg (mul_nonneg hχ0 hlam.le) (sub_nonneg.2 hνμ))
      (by linarith [mul_nonneg hlam.le hν0])
  linarith

/-- Monotonicity of `fscoSigma χ lam μ ν` in the step-size parameter `lam > 0`. -/
theorem fscoSigma_mono_lam {χ lam₁ lam₂ μ ν : ℝ}
    (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hν0 : 0 ≤ ν) (hνμ : ν ≤ μ)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂) :
    fscoSigma χ lam₁ μ ν ≤ fscoSigma χ lam₂ μ ν := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans_le hlam
  rw [fscoSigma_def, fscoSigma_def,
    div_le_div_iff₀ (fscoSigma_denom_pos hχ1 hlam₁ hν0 hνμ)
      (fscoSigma_denom_pos hχ1 hlam₂ hν0 hνμ)]
  have hdiff :
      lam₂ * (ν * (1 + μ * lam₂) + χ * (μ - ν)) * (1 + μ * lam₁ + χ * lam₁ * (ν - μ)) -
      lam₁ * (ν * (1 + μ * lam₁) + χ * (μ - ν)) * (1 + μ * lam₂ + χ * lam₂ * (ν - μ)) =
      (lam₂ - lam₁) * ((ν + χ * (μ - ν)) + ν * μ * (lam₁ + lam₂) +
        ν * μ * lam₁ * lam₂ * ((1 - χ) * μ + χ * ν)) := by ring
  have hμ0 : 0 ≤ μ := hν0.trans hνμ
  have hterm1 : 0 ≤ ν + χ * (μ - ν) := add_nonneg hν0 (mul_nonneg hχ0 (sub_nonneg.2 hνμ))
  have hterm2 : 0 ≤ ν * μ * (lam₁ + lam₂) :=
    mul_nonneg (mul_nonneg hν0 hμ0) (by linarith)
  have hterm3 : 0 ≤ ν * μ * lam₁ * lam₂ * ((1 - χ) * μ + χ * ν) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hν0 hμ0) hlam₁.le) hlam₂.le)
      (add_nonneg (mul_nonneg (sub_nonneg.2 hχ1.le) hμ0) (mul_nonneg hχ0 hν0))
  have hprod : 0 ≤ (lam₂ - lam₁) * ((ν + χ * (μ - ν)) + ν * μ * (lam₁ + lam₂) +
      ν * μ * lam₁ * lam₂ * ((1 - χ) * μ + χ * ν)) :=
    mul_nonneg (sub_nonneg.2 hlam) (add_nonneg (add_nonneg hterm1 hterm2) hterm3)
  linarith

/-- Monotonicity of `fscoSigma χ lam μ ν` in the model strong-convexity modulus `ν ∈ [0, μ]`. -/
theorem fscoSigma_mono_nu {χ lam μ ν₁ ν₂ : ℝ}
    (hχ1 : χ < 1) (hlam : 0 < lam) (hν₁ : 0 ≤ ν₁) (hν : ν₁ ≤ ν₂) (hν₂ : ν₂ ≤ μ) :
    fscoSigma χ lam μ ν₁ ≤ fscoSigma χ lam μ ν₂ := by
  rw [fscoSigma_def, fscoSigma_def,
    div_le_div_iff₀ (fscoSigma_denom_pos hχ1 hlam hν₁ (hν.trans hν₂))
      (fscoSigma_denom_pos hχ1 hlam (hν₁.trans hν) hν₂)]
  have hdiff :
      lam * (ν₂ * (1 + μ * lam) + χ * (μ - ν₂)) * (1 + μ * lam + χ * lam * (ν₁ - μ)) -
      lam * (ν₁ * (1 + μ * lam) + χ * (μ - ν₁)) * (1 + μ * lam + χ * lam * (ν₂ - μ)) =
      lam * (ν₂ - ν₁) * (1 - χ) * (1 + μ * lam) ^ 2 := by ring
  have hnonneg : 0 ≤ lam * (ν₂ - ν₁) * (1 - χ) * (1 + μ * lam) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hlam.le (sub_nonneg.2 hν)) (sub_nonneg.2 hχ1.le))
      (sq_nonneg _)
  linarith

/-- Factored rational identity for `(1 + fscoSigma χ lam μ ν) / fscoSigma χ lam μ ν` whenever
the denominator of `fscoSigma` and its numerator are nonzero. -/
theorem one_add_div_fscoSigma_eq {χ lam μ ν : ℝ}
    (hD : 1 + μ * lam + χ * lam * (ν - μ) ≠ 0)
    (hN : lam * (ν * (1 + μ * lam) + χ * (μ - ν)) ≠ 0) :
    (1 + fscoSigma χ lam μ ν) / fscoSigma χ lam μ ν =
      (1 + ν * lam) * (1 + μ * lam) / (lam * (ν * (1 + μ * lam) + χ * (μ - ν))) := by
  rw [fscoSigma_def, div_eq_iff (div_ne_zero hN hD), one_add_div hD, div_mul_div_cancel₀ hN]
  congr 1
  ring

/-- First reciprocal-ratio upper bound: for `0 < χ < 1`, `0 < lam`, `0 < μ`, and `0 ≤ ν ≤ μ`,
`(1 + fscoSigma χ lam μ ν) / fscoSigma χ lam μ ν ≤ (1 / χ) * (1 + 1 / (lam * μ))`. -/
theorem one_add_div_fscoSigma_le_left {χ lam μ ν : ℝ}
    (hχ0 : 0 < χ) (hχ1 : χ < 1) (hlam : 0 < lam) (hμ : 0 < μ) (hν0 : 0 ≤ ν) (hνμ : ν ≤ μ) :
    (1 + fscoSigma χ lam μ ν) / fscoSigma χ lam μ ν ≤
      (1 / χ) * (1 + 1 / (lam * μ)) := by
  have hD := fscoSigma_denom_pos hχ1 hlam hν0 hνμ
  have hN : 0 < lam * (ν * (1 + μ * lam) + χ * (μ - ν)) :=
    mul_pos hlam (fscoSigma_inner_pos_of_chi_pos hχ0 hχ1 hlam hμ hν0)
  rw [one_add_div_fscoSigma_eq hD.ne' hN.ne']
  have hrhs : (1 / χ) * (1 + 1 / (lam * μ)) = (1 + μ * lam) / (χ * lam * μ) := by
    rw [one_add_div (mul_ne_zero hlam.ne' hμ.ne'), one_div_mul_eq_div, div_div]
    congr 1 <;> ring
  rw [hrhs, div_le_div_iff₀ hN (mul_pos (mul_pos hχ0 hlam) hμ)]
  have hdiff : (1 + μ * lam) * (lam * (ν * (1 + μ * lam) + χ * (μ - ν))) -
      (1 + ν * lam) * (1 + μ * lam) * (χ * lam * μ) =
        lam * (1 - χ) * ν * (1 + μ * lam) ^ 2 := by ring
  have hnonneg : 0 ≤ lam * (1 - χ) * ν * (1 + μ * lam) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hlam.le (sub_pos.2 hχ1).le) hν0) (sq_nonneg _)
  linarith

/-- Second reciprocal-ratio upper bound: for `0 ≤ χ < 1`, `0 < lam`, and `0 < ν ≤ μ`,
`(1 + fscoSigma χ lam μ ν) / fscoSigma χ lam μ ν ≤ 1 + 1 / (lam * ν)`. -/
theorem one_add_div_fscoSigma_le_right {χ lam μ ν : ℝ}
    (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hlam : 0 < lam) (hν0 : 0 < ν) (hνμ : ν ≤ μ) :
    (1 + fscoSigma χ lam μ ν) / fscoSigma χ lam μ ν ≤ 1 + 1 / (lam * ν) := by
  have hD := fscoSigma_denom_pos hχ1 hlam hν0.le hνμ
  have hN : 0 < lam * (ν * (1 + μ * lam) + χ * (μ - ν)) :=
    mul_pos hlam (fscoSigma_inner_pos_of_nu_pos hχ0 hlam hν0 hνμ)
  rw [one_add_div_fscoSigma_eq hD.ne' hN.ne']
  have hrhs : 1 + 1 / (lam * ν) = (1 + ν * lam) / (lam * ν) := by
    rw [one_add_div (mul_ne_zero hlam.ne' hν0.ne')]
    congr 1
    ring
  rw [hrhs, div_le_div_iff₀ hN (mul_pos hlam hν0)]
  have hdiff : (1 + ν * lam) * (lam * (ν * (1 + μ * lam) + χ * (μ - ν))) -
      (1 + ν * lam) * (1 + μ * lam) * (lam * ν) =
        (1 + ν * lam) * lam * χ * (μ - ν) := by ring
  have hnonneg : 0 ≤ (1 + ν * lam) * lam * χ * (μ - ν) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith [mul_pos hν0 hlam]) hlam.le) hχ0)
      (sub_nonneg.2 hνμ)
  linarith

/-- Combined reciprocal-ratio upper bound when both `0 < χ < 1` and `0 < ν ≤ μ`. -/
theorem one_add_div_fscoSigma_le_min {χ lam μ ν : ℝ}
    (hχ0 : 0 < χ) (hχ1 : χ < 1) (hlam : 0 < lam) (hν0 : 0 < ν) (hνμ : ν ≤ μ) :
    (1 + fscoSigma χ lam μ ν) / fscoSigma χ lam μ ν ≤
      min ((1 / χ) * (1 + 1 / (lam * μ))) (1 + 1 / (lam * ν)) :=
  le_min (one_add_div_fscoSigma_le_left hχ0 hχ1 hlam (hν0.trans_le hνμ) hν0.le hνμ)
    (one_add_div_fscoSigma_le_right hχ0.le hχ1 hlam hν0 hνμ)

/-- Domain-guarded FSCO primal iteration-complexity bound, handling the boundary regimes
`μ ≤ 0`, `χ = 0`, and `ν = 0` without division-by-zero artifacts. -/
def fscoComplexityBound (χ lam μ ν d₀ εBar : ℝ) : ℝ :=
  if μ ≤ 0 then d₀ ^ 2 / (lam * εBar)
  else if 0 < χ ∧ 0 < ν then
    min (min ((1 / χ) * (1 + 1 / (lam * μ))) (1 + 1 / (lam * ν)) *
      Real.log (1 + μ * d₀ ^ 2 / εBar)) (d₀ ^ 2 / (lam * εBar))
  else if 0 < χ then
    min (((1 / χ) * (1 + 1 / (lam * μ))) *
      Real.log (1 + μ * d₀ ^ 2 / εBar)) (d₀ ^ 2 / (lam * εBar))
  else if 0 < ν then
    min ((1 + 1 / (lam * ν)) *
      Real.log (1 + μ * d₀ ^ 2 / εBar)) (d₀ ^ 2 / (lam * εBar))
  else d₀ ^ 2 / (lam * εBar)

/-- Definitional unfolding of `fscoComplexityBound`. -/
theorem fscoComplexityBound_def (χ lam μ ν d₀ εBar : ℝ) :
    fscoComplexityBound χ lam μ ν d₀ εBar =
      if μ ≤ 0 then d₀ ^ 2 / (lam * εBar)
      else if 0 < χ ∧ 0 < ν then
        min (min ((1 / χ) * (1 + 1 / (lam * μ))) (1 + 1 / (lam * ν)) *
          Real.log (1 + μ * d₀ ^ 2 / εBar)) (d₀ ^ 2 / (lam * εBar))
      else if 0 < χ then
        min (((1 / χ) * (1 + 1 / (lam * μ))) *
          Real.log (1 + μ * d₀ ^ 2 / εBar)) (d₀ ^ 2 / (lam * εBar))
      else if 0 < ν then
        min ((1 + 1 / (lam * ν)) *
          Real.log (1 + μ * d₀ ^ 2 / εBar)) (d₀ ^ 2 / (lam * εBar))
      else d₀ ^ 2 / (lam * εBar) := rfl

/-- At `μ = 0`, `fscoComplexityBound` reduces to the sublinear bound `d₀ ^ 2 / (lam * εBar)`. -/
@[simp]
theorem fscoComplexityBound_zero_mu (χ lam ν d₀ εBar : ℝ) :
    fscoComplexityBound χ lam 0 ν d₀ εBar = d₀ ^ 2 / (lam * εBar) := by
  simp [fscoComplexityBound_def]

/-- Evaluation of `fscoComplexityBound` when `μ ≤ 0`. -/
theorem fscoComplexityBound_of_le_zero {μ : ℝ} (hμ : μ ≤ 0) (χ lam ν d₀ εBar : ℝ) :
    fscoComplexityBound χ lam μ ν d₀ εBar = d₀ ^ 2 / (lam * εBar) := by
  simp [fscoComplexityBound_def, hμ]

/-- Evaluation of `fscoComplexityBound` in the generic strongly convex regime `0 < μ`, `0 < χ`,
`0 < ν`. -/
theorem fscoComplexityBound_of_pos_pos {χ μ ν : ℝ} (hμ : 0 < μ) (hχ : 0 < χ) (hν : 0 < ν)
    (lam d₀ εBar : ℝ) :
    fscoComplexityBound χ lam μ ν d₀ εBar =
      min (min ((1 / χ) * (1 + 1 / (lam * μ))) (1 + 1 / (lam * ν)) *
        Real.log (1 + μ * d₀ ^ 2 / εBar)) (d₀ ^ 2 / (lam * εBar)) := by
  rw [fscoComplexityBound_def]
  simp only [not_le.mpr hμ, hχ, hν, and_self, ↓reduceIte]

/-- Evaluation of `fscoComplexityBound` when `0 < μ`, `0 < χ`, and `ν ≤ 0`. -/
theorem fscoComplexityBound_of_chi_pos {χ μ ν : ℝ} (hμ : 0 < μ) (hχ : 0 < χ) (hν : ν ≤ 0)
    (lam d₀ εBar : ℝ) :
    fscoComplexityBound χ lam μ ν d₀ εBar =
      min (((1 / χ) * (1 + 1 / (lam * μ))) *
        Real.log (1 + μ * d₀ ^ 2 / εBar)) (d₀ ^ 2 / (lam * εBar)) := by
  rw [fscoComplexityBound_def]
  simp only [not_le.mpr hμ, not_lt.mpr hν, hχ, and_false, ↓reduceIte]

/-- Evaluation of `fscoComplexityBound` when `0 < μ`, `χ ≤ 0`, and `0 < ν`. -/
theorem fscoComplexityBound_of_nu_pos {χ μ ν : ℝ} (hμ : 0 < μ) (hχ : χ ≤ 0) (hν : 0 < ν)
    (lam d₀ εBar : ℝ) :
    fscoComplexityBound χ lam μ ν d₀ εBar =
      min ((1 + 1 / (lam * ν)) *
        Real.log (1 + μ * d₀ ^ 2 / εBar)) (d₀ ^ 2 / (lam * εBar)) := by
  rw [fscoComplexityBound_def]
  simp only [not_le.mpr hμ, not_lt.mpr hχ, hν, false_and, ↓reduceIte]

/-- Universal sublinear upper bound
`fscoComplexityBound χ lam μ ν d₀ εBar ≤ d₀ ^ 2 / (lam * εBar)`. -/
theorem fscoComplexityBound_le_div (χ lam μ ν d₀ εBar : ℝ) :
    fscoComplexityBound χ lam μ ν d₀ εBar ≤ d₀ ^ 2 / (lam * εBar) := by
  rw [fscoComplexityBound_def]
  split_ifs <;> first | exact le_rfl | exact min_le_right _ _

private lemma log_one_add_mul_div_nonneg {μ εBar : ℝ} (hμ : 0 < μ) (hε : 0 < εBar) (d₀ : ℝ) :
    0 ≤ Real.log (1 + μ * d₀ ^ 2 / εBar) :=
  Real.log_nonneg (by
    have : 0 ≤ μ * d₀ ^ 2 / εBar := div_nonneg (mul_nonneg hμ.le (sq_nonneg d₀)) hε.le
    linarith)

private lemma log_fscoSigma_mul_div_add_one_bounds {χ lam μ ν d₀ εBar : ℝ}
    (hχ1 : χ < 1) (hlam : 0 < lam) (hν0 : 0 ≤ ν) (hνμ : ν ≤ μ)
    (hσ_pos : 0 < fscoSigma χ lam μ ν) (hε : 0 < εBar) :
    0 ≤ Real.log (fscoSigma χ lam μ ν * d₀ ^ 2 / (lam * εBar) + 1) ∧
      Real.log (fscoSigma χ lam μ ν * d₀ ^ 2 / (lam * εBar) + 1) ≤
        Real.log (1 + μ * d₀ ^ 2 / εBar) := by
  have hterm : 0 ≤ fscoSigma χ lam μ ν * d₀ ^ 2 / (lam * εBar) :=
    div_nonneg (mul_nonneg hσ_pos.le (sq_nonneg d₀)) (mul_pos hlam hε).le
  refine ⟨Real.log_nonneg (by linarith), Real.log_le_log (by linarith) ?_⟩
  have hσ_le := fscoSigma_le_mul hχ1 hlam hν0 hνμ
  have h1 : fscoSigma χ lam μ ν * d₀ ^ 2 / (lam * εBar) ≤ (lam * μ) * d₀ ^ 2 / (lam * εBar) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hσ_le (sq_nonneg d₀))
      (mul_pos hlam hε).le
  have h2 : (lam * μ) * d₀ ^ 2 / (lam * εBar) = μ * d₀ ^ 2 / εBar := by
    field_simp [hlam.ne', hε.ne']
  linarith

/-- Nonnegativity of `fscoComplexityBound` for `0 < lam` and `0 < εBar`. -/
theorem fscoComplexityBound_nonneg {lam εBar : ℝ} (hlam : 0 < lam) (hε : 0 < εBar)
    (χ μ ν d₀ : ℝ) :
    0 ≤ fscoComplexityBound χ lam μ ν d₀ εBar := by
  have hsub : 0 ≤ d₀ ^ 2 / (lam * εBar) := div_nonneg (sq_nonneg d₀) (mul_pos hlam hε).le
  rw [fscoComplexityBound_def]
  split_ifs with hμ hχν hχ hν
  · exact hsub
  · have hμ_pos : 0 < μ := lt_of_not_ge hμ
    have hA : 0 ≤ (1 / χ) * (1 + 1 / (lam * μ)) :=
      mul_nonneg (one_div_nonneg.2 hχν.1.le)
        (add_nonneg zero_le_one (one_div_nonneg.2 (mul_pos hlam hμ_pos).le))
    have hB : 0 ≤ 1 + 1 / (lam * ν) :=
      add_nonneg zero_le_one (one_div_nonneg.2 (mul_pos hlam hχν.2).le)
    exact le_min (mul_nonneg (le_min hA hB) (log_one_add_mul_div_nonneg hμ_pos hε d₀)) hsub
  · have hμ_pos : 0 < μ := lt_of_not_ge hμ
    have hA : 0 ≤ (1 / χ) * (1 + 1 / (lam * μ)) :=
      mul_nonneg (one_div_nonneg.2 hχ.le)
        (add_nonneg zero_le_one (one_div_nonneg.2 (mul_pos hlam hμ_pos).le))
    exact le_min (mul_nonneg hA (log_one_add_mul_div_nonneg hμ_pos hε d₀)) hsub
  · have hB : 0 ≤ 1 + 1 / (lam * ν) :=
      add_nonneg zero_le_one (one_div_nonneg.2 (mul_pos hlam hν).le)
    exact le_min (mul_nonneg hB (log_one_add_mul_div_nonneg (lt_of_not_ge hμ) hε d₀)) hsub
  · exact hsub

/-- Bridge from the abstract contraction-recurrence threshold `recurComplexityBound` at
`(σ, α₀, γLow, δ) = (fscoSigma χ lam μ ν, d₀ ^ 2, 2 * lam, εBar / 2)` to `fscoComplexityBound`. -/
theorem recurComplexityBound_fscoSigma_le_fscoComplexityBound {χ lam μ ν d₀ εBar : ℝ}
    (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hlam : 0 < lam) (hν0 : 0 ≤ ν) (hνμ : ν ≤ μ)
    (hε : 0 < εBar) :
    recurComplexityBound (fscoSigma χ lam μ ν) (d₀ ^ 2) (2 * lam) (εBar / 2) ≤
      fscoComplexityBound χ lam μ ν d₀ εBar := by
  have hprod : 2 * lam * (εBar / 2) = lam * εBar := by ring
  have hsub_le : recurComplexityBound (fscoSigma χ lam μ ν) (d₀ ^ 2) (2 * lam) (εBar / 2) ≤
      d₀ ^ 2 / (lam * εBar) := by
    simpa only [hprod] using
      recurComplexityBound_le_div (fscoSigma χ lam μ ν) (d₀ ^ 2) (2 * lam) (εBar / 2)
  rw [fscoComplexityBound_def]
  split_ifs with hμ hχν hχ hν
  · exact hsub_le
  · have hμ_pos : 0 < μ := lt_of_not_ge hμ
    have hσ_pos := fscoSigma_pos_of_chi_pos hχν.1 hχ1 hlam hμ_pos hν0 hνμ
    obtain ⟨hlog0, hlog_le⟩ :=
      log_fscoSigma_mul_div_add_one_bounds hχ1 hlam hν0 hνμ hσ_pos hε (d₀ := d₀)
    have hratio := one_add_div_fscoSigma_le_min hχν.1 hχ1 hlam hχν.2 hνμ
    rw [recurComplexityBound_of_ne_zero hσ_pos.ne', hprod]
    exact min_le_min_right _
      (mul_le_mul hratio hlog_le hlog0 ((div_pos (by linarith) hσ_pos).le.trans hratio))
  · have hμ_pos : 0 < μ := lt_of_not_ge hμ
    have hσ_pos := fscoSigma_pos_of_chi_pos hχ hχ1 hlam hμ_pos hν0 hνμ
    obtain ⟨hlog0, hlog_le⟩ :=
      log_fscoSigma_mul_div_add_one_bounds hχ1 hlam hν0 hνμ hσ_pos hε (d₀ := d₀)
    have hratio := one_add_div_fscoSigma_le_left hχ hχ1 hlam hμ_pos hν0 hνμ
    rw [recurComplexityBound_of_ne_zero hσ_pos.ne', hprod]
    exact min_le_min_right _
      (mul_le_mul hratio hlog_le hlog0 ((div_pos (by linarith) hσ_pos).le.trans hratio))
  · have hσ_pos := fscoSigma_pos_of_nu_pos hχ0 hχ1 hlam hν hνμ
    obtain ⟨hlog0, hlog_le⟩ :=
      log_fscoSigma_mul_div_add_one_bounds hχ1 hlam hν0 hνμ hσ_pos hε (d₀ := d₀)
    have hratio := one_add_div_fscoSigma_le_right hχ0 hχ1 hlam hν hνμ
    rw [recurComplexityBound_of_ne_zero hσ_pos.ne', hprod]
    exact min_le_min_right _
      (mul_le_mul hratio hlog_le hlog0 ((div_pos (by linarith) hσ_pos).le.trans hratio))
  · exact hsub_le

/-- Antitonicity of `fscoComplexityBound` in the step-size lower bound `lam > 0`. -/
theorem fscoComplexityBound_anti_lam {χ lam₁ lam₂ μ ν d₀ εBar : ℝ}
    (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂) (hε : 0 < εBar) :
    fscoComplexityBound χ lam₂ μ ν d₀ εBar ≤ fscoComplexityBound χ lam₁ μ ν d₀ εBar := by
  have hsub : d₀ ^ 2 / (lam₂ * εBar) ≤ d₀ ^ 2 / (lam₁ * εBar) :=
    div_le_div_of_nonneg_left (sq_nonneg d₀) (mul_pos hlam₁ hε)
      (mul_le_mul_of_nonneg_right hlam hε.le)
  rw [fscoComplexityBound_def, fscoComplexityBound_def]
  split_ifs with hμ hχν hχ hν
  · exact hsub
  · have hμ_pos : 0 < μ := lt_of_not_ge hμ
    have hA : (1 / χ) * (1 + 1 / (lam₂ * μ)) ≤ (1 / χ) * (1 + 1 / (lam₁ * μ)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right
        (one_div_le_one_div_of_le (mul_pos hlam₁ hμ_pos)
          (mul_le_mul_of_nonneg_right hlam hμ_pos.le)) 1)
        (one_div_nonneg.2 hχν.1.le)
    have hB : 1 + 1 / (lam₂ * ν) ≤ 1 + 1 / (lam₁ * ν) :=
      add_le_add_right (one_div_le_one_div_of_le (mul_pos hlam₁ hχν.2)
        (mul_le_mul_of_nonneg_right hlam hχν.2.le)) 1
    exact min_le_min (mul_le_mul_of_nonneg_right (min_le_min hA hB)
      (log_one_add_mul_div_nonneg hμ_pos hε d₀)) hsub
  · have hμ_pos : 0 < μ := lt_of_not_ge hμ
    have hA : (1 / χ) * (1 + 1 / (lam₂ * μ)) ≤ (1 / χ) * (1 + 1 / (lam₁ * μ)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right
        (one_div_le_one_div_of_le (mul_pos hlam₁ hμ_pos)
          (mul_le_mul_of_nonneg_right hlam hμ_pos.le)) 1)
        (one_div_nonneg.2 hχ.le)
    exact min_le_min (mul_le_mul_of_nonneg_right hA
      (log_one_add_mul_div_nonneg hμ_pos hε d₀)) hsub
  · have hB : 1 + 1 / (lam₂ * ν) ≤ 1 + 1 / (lam₁ * ν) :=
      add_le_add_right (one_div_le_one_div_of_le (mul_pos hlam₁ hν)
        (mul_le_mul_of_nonneg_right hlam hν.le)) 1
    exact min_le_min (mul_le_mul_of_nonneg_right hB
      (log_one_add_mul_div_nonneg (lt_of_not_ge hμ) hε d₀)) hsub
  · exact hsub

/-- Antitonicity of `fscoComplexityBound` in the model strong-convexity parameter `ν`. -/
theorem fscoComplexityBound_anti_nu {χ lam μ ν₁ ν₂ d₀ εBar : ℝ}
    (hν : ν₁ ≤ ν₂) (hlam : 0 < lam) (hε : 0 < εBar) :
    fscoComplexityBound χ lam μ ν₂ d₀ εBar ≤ fscoComplexityBound χ lam μ ν₁ d₀ εBar := by
  rw [fscoComplexityBound_def, fscoComplexityBound_def]
  by_cases hμ : μ ≤ 0
  · simp [hμ]
  · simp only [hμ, ↓reduceIte]
    have hlog := log_one_add_mul_div_nonneg (lt_of_not_ge hμ) hε d₀
    by_cases hν₁ : 0 < ν₁
    · have hν₂ : 0 < ν₂ := hν₁.trans_le hν
      have hB : 1 + 1 / (lam * ν₂) ≤ 1 + 1 / (lam * ν₁) :=
        add_le_add_right (one_div_le_one_div_of_le (mul_pos hlam hν₁)
          (mul_le_mul_of_nonneg_left hν hlam.le)) 1
      by_cases hχ : 0 < χ
      · simp only [hχ, hν₂, hν₁, and_self, ↓reduceIte]
        exact min_le_min_right _ (mul_le_mul_of_nonneg_right (min_le_min_left _ hB) hlog)
      · simp only [hχ, hν₂, hν₁, false_and, ↓reduceIte]
        exact min_le_min_right _ (mul_le_mul_of_nonneg_right hB hlog)
    · by_cases hν₂ : 0 < ν₂
      · by_cases hχ : 0 < χ
        · simp only [hχ, hν₂, hν₁, and_self, and_false, ↓reduceIte]
          exact min_le_min_right _ (mul_le_mul_of_nonneg_right (min_le_left _ _) hlog)
        · simp only [hχ, hν₂, hν₁, false_and, ↓reduceIte]
          exact min_le_right _ _
      · by_cases hχ : 0 < χ
        · simp only [hχ, hν₂, hν₁, and_false, ↓reduceIte]
          exact le_rfl
        · simp only [hχ, hν₂, hν₁, false_and, ↓reduceIte]
          exact le_rfl

end FscoSigmaAndComplexity

end Papers.arxiv_2407_10073

end

end
