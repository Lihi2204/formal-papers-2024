module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob W. Knaup, Panagiotis Tsiotras,
   "Recursively Feasible Stochastic Model Predictive Control for Time-Varying Linear Systems
   Subject to Unbounded Disturbances", arXiv:2410.11107, https://arxiv.org/abs/2410.11107.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11107.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Projections, Affine Pushforwards, and Chance-Constraint Reformulations

This module proves the Gaussian projection law, one-step affine-Gaussian state pushforward, and
deterministic quantile reformulation of linear half-space chance constraints for `arXiv:2410.11107`.

## Main declarations

- `stdNormalQuantile_nonneg`: Nonnegativity of `Φ⁻¹(1 - p)` for `0 < p ≤ 1 / 2`.
- `multivariateGaussian_map_dotProduct`: One-dimensional linear projection `αᵀ X` of `𝒩(μ, S)` has
  law `𝒩(αᵀ μ, αᵀ S α)`.
- `satisfiesLinearChance_iff_quantile`: Exact deterministic quantile equivalence
  `Pr(αᵀ X ≤ β) ≥ 1 - p ↔ αᵀ μ + √(αᵀ S α) Φ⁻¹(1 - p) ≤ β`.
- `satisfiesLinearChance_mono_cov`: Monotonicity of linear chance constraints under the Loewner
  covariance order `S₁ ⪯ S₂`.
- `satisfiesLinearChance_of_mem_stateSafeSet`, `satisfiesLinearChance_of_mem_controlSafeSet`:
  Satisfaction of state and control chance constraints on the tightened safe sets.
- `multivariateGaussian_affine_pushforward`: Exact Gaussian law of `A x + B ρ(x) + D w + r` when
  `x ~ 𝒩(μ, S)` and `w ~ 𝒩(0, I)` are independent.

## Source correspondence

- `main.tex`:
  - `eq:moment_dynamics`: `nextCov_posSemidef`, `multivariateGaussian_affine_pushforward`.
  - `eq:state_safe_set`, `eq:state_safe_tightening`, `eq:control_safe_set`,
    `eq:control_safe_tightening`: `satisfiesLinearChance_iff_quantile`,
    `satisfiesLinearChance_mono_cov`, `satisfiesLinearChance_of_mem_stateSafeSet`,
    `satisfiesLinearChance_of_mem_controlSafeSet`.
-/

namespace Papers.arxiv_2410_11107

open scoped Matrix NNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory

public section

/-- For any violation probability `0 < p ≤ 1 / 2`, the standard normal `(1 - p)`-quantile
`Φ⁻¹(1 - p)` is nonnegative. -/
theorem stdNormalQuantile_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    0 ≤ stdNormalQuantile (1 - p) := by
  by_contra hlt
  push Not at hlt
  have hcdf_lt :
      cdf (gaussianReal 0 1) (stdNormalQuantile (1 - p)) < cdf (gaussianReal 0 1) 0 :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hlt
  rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hcdf_lt
  have hnot : ¬ (1 - p ≤ cdf (gaussianReal 0 1) (stdNormalQuantile (1 - p))) := by
    linarith
  rw [stdNormalQuantile_def] at hnot
  exact hnot ((MeasureTheory.Measure.quantile_le_iff (gaussianReal 0 1)
    (by linarith) (by linarith)).mp le_rfl)

private theorem inner_euclideanSpace_eq_dotProduct {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

private theorem continuous_toEucl (n : ℕ) : Continuous (@toEucl n) := by
  have h : (@toEucl n) = WithLp.toLp 2 := by
    funext v
    ext i
    rw [ofLp_toEucl]
  rw [h]
  exact PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)

/-- Pushing forward a multivariate Gaussian `𝒩(μ, S)` along `x ↦ αᵀ x` yields the univariate
Gaussian `𝒩(αᵀ μ, αᵀ S α)`. -/
theorem multivariateGaussian_map_dotProduct {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (μ α : EuclideanSpace ℝ (Fin n)) :
    (multivariateGaussian μ S).map (fun x : EuclideanSpace ℝ (Fin n) ↦ α.ofLp ⬝ᵥ x.ofLp) =
      gaussianReal (α.ofLp ⬝ᵥ μ.ofLp)
        ⟨α.ofLp ⬝ᵥ (S *ᵥ α.ofLp), hS.dotProduct_mulVec_nonneg α.ofLp⟩ := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ α.ofLp ⬝ᵥ x.ofLp
  let v : ℝ≥0 := ⟨α.ofLp ⬝ᵥ (S *ᵥ α.ofLp), hS.dotProduct_mulVec_nonneg α.ofLp⟩
  change (multivariateGaussian μ S).map f = gaussianReal (α.ofLp ⬝ᵥ μ.ofLp) v
  have hf_cont : Continuous f := by
    dsimp [f, dotProduct]
    fun_prop
  have hf_meas : Measurable f := hf_cont.measurable
  refine MeasureTheory.Measure.ext_of_charFun ?_
  ext t
  rw [charFun_apply_real, integral_map hf_meas.aemeasurable
    (by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (↑t * ↑y * Complex.I)).aestronglyMeasurable]
  have h_inner :
      (∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (↑t * ↑(f x) * Complex.I)
        ∂multivariateGaussian μ S) =
      charFun (multivariateGaussian μ S) (t • α) := by
    rw [charFun_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hdot : t * f x = ⟪x, t • α⟫ := by
      rw [inner_smul_right, inner_euclideanSpace_eq_dotProduct, dotProduct_comm]
    have hdotC : (↑t : ℂ) * ↑(f x) = ↑⟪x, t • α⟫ := by
      exact_mod_cast hdot
    dsimp only
    rw [hdotC]
  rw [h_inner, charFun_multivariateGaussian hS (t • α), charFun_gaussianReal t]
  congr 1
  have hmean : ⟪t • α, μ⟫ = t * (α.ofLp ⬝ᵥ μ.ofLp) := by
    rw [inner_smul_left, inner_euclideanSpace_eq_dotProduct]
    simp
  have hvar :
      (t • α).ofLp ⬝ᵥ (S *ᵥ (t • α).ofLp) = (α.ofLp ⬝ᵥ (S *ᵥ α.ofLp)) * t ^ 2 := by
    change (t • α.ofLp) ⬝ᵥ (S *ᵥ (t • α.ofLp)) = (α.ofLp ⬝ᵥ (S *ᵥ α.ofLp)) * t ^ 2
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hmeanC : (↑⟪t • α, μ⟫ : ℂ) = ↑t * ↑(α.ofLp ⬝ᵥ μ.ofLp) := by
    exact_mod_cast hmean
  have hv_coe : ((v : ℝ) : ℂ) = ↑(α.ofLp ⬝ᵥ (S *ᵥ α.ofLp)) := rfl
  rw [hmeanC, hv_coe]
  congr 2
  exact_mod_cast hvar

/-- Exact deterministic quantile reformulation of a linear Gaussian half-space chance constraint
for `0 < p ≤ 1 / 2`: `Pr_{X ~ 𝒩(μ, S)}(αᵀ X ≤ β) ≥ 1 - p` holds if and only if
`αᵀ μ + √(αᵀ S α) Φ⁻¹(1 - p) ≤ β`. -/
theorem satisfiesLinearChance_iff_quantile {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {α : EuclideanSpace ℝ (Fin n)} {β p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (μ : EuclideanSpace ℝ (Fin n)) :
    SatisfiesLinearChance α β p μ S ↔
      α.ofLp ⬝ᵥ μ.ofLp +
        Real.sqrt (α.ofLp ⬝ᵥ (S *ᵥ α.ofLp)) * stdNormalQuantile (1 - p) ≤ β := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ α.ofLp ⬝ᵥ x.ofLp
  have hf_cont : Continuous f := by
    dsimp [f, dotProduct]
    fun_prop
  have hf_meas : Measurable f := hf_cont.measurable
  let v : ℝ≥0 := ⟨α.ofLp ⬝ᵥ (S *ᵥ α.ofLp), hS.dotProduct_mulVec_nonneg α.ofLp⟩
  have hprob :
      (multivariateGaussian μ S).real {x | α.ofLp ⬝ᵥ x.ofLp ≤ β} =
        cdf (gaussianReal (α.ofLp ⬝ᵥ μ.ofLp) v) β := by
    have hset : {x : EuclideanSpace ℝ (Fin n) | α.ofLp ⬝ᵥ x.ofLp ≤ β} = f ⁻¹' Set.Iic β := rfl
    rw [cdf_eq_real, ← multivariateGaussian_map_dotProduct hS μ α, hset,
      Measure.real, Measure.real]
    dsimp only [f]
    rw [Measure.map_apply hf_meas measurableSet_Iic]
  rw [satisfiesLinearChance_iff, hprob]
  by_cases hv : v = 0
  · have hv0 : α.ofLp ⬝ᵥ (S *ᵥ α.ofLp) = 0 := congrArg Subtype.val hv
    rw [hv, TauCeti.Probability.cdf_gaussianReal_zero, hv0, Real.sqrt_zero, zero_mul, add_zero]
    split_ifs with hle
    · constructor
      · intro _; exact hle
      · intro _; linarith
    · constructor
      · intro h; exfalso; linarith
      · intro h; exact absurd h hle
  · have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hσ_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_pos
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (α.ofLp ⬝ᵥ μ.ofLp) hv β,
      ← MeasureTheory.Measure.quantile_le_iff (gaussianReal 0 1)
        (by linarith) (by linarith),
      ← stdNormalQuantile_def, le_div_iff₀ hσ_pos]
    change stdNormalQuantile (1 - p) * Real.sqrt (α.ofLp ⬝ᵥ (S *ᵥ α.ofLp)) ≤
      β - α.ofLp ⬝ᵥ μ.ofLp ↔ _
    constructor <;> intro h <;> linarith

/-- Monotonicity of linear Gaussian half-space chance constraints with respect to the Loewner
covariance order `S₁ ⪯ S₂` when `0 < p ≤ 1 / 2`. -/
theorem satisfiesLinearChance_mono_cov {n : ℕ} {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.PosSemidef) (hdiff : (S₂ - S₁).PosSemidef)
    {α : EuclideanSpace ℝ (Fin n)} {β p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    {μ : EuclideanSpace ℝ (Fin n)} (h2 : SatisfiesLinearChance α β p μ S₂) :
    SatisfiesLinearChance α β p μ S₁ := by
  have hS₂ : S₂.PosSemidef := by
    simpa only [add_sub_cancel] using hS₁.add hdiff
  rw [satisfiesLinearChance_iff_quantile hS₂ hp0 hp1] at h2
  rw [satisfiesLinearChance_iff_quantile hS₁ hp0 hp1]
  have hquad : α.ofLp ⬝ᵥ (S₁ *ᵥ α.ofLp) ≤ α.ofLp ⬝ᵥ (S₂ *ᵥ α.ofLp) := by
    have hnonneg : 0 ≤ α.ofLp ⬝ᵥ ((S₂ - S₁) *ᵥ α.ofLp) :=
      hdiff.dotProduct_mulVec_nonneg α.ofLp
    rw [Matrix.sub_mulVec, dotProduct_sub] at hnonneg
    linarith
  have hsqrt :
      Real.sqrt (α.ofLp ⬝ᵥ (S₁ *ᵥ α.ofLp)) ≤ Real.sqrt (α.ofLp ⬝ᵥ (S₂ *ᵥ α.ofLp)) :=
    Real.sqrt_le_sqrt hquad
  have hq : 0 ≤ stdNormalQuantile (1 - p) := stdNormalQuantile_nonneg hp0 hp1
  have hmul :
      Real.sqrt (α.ofLp ⬝ᵥ (S₁ *ᵥ α.ofLp)) * stdNormalQuantile (1 - p) ≤
        Real.sqrt (α.ofLp ⬝ᵥ (S₂ *ᵥ α.ofLp)) * stdNormalQuantile (1 - p) :=
    mul_le_mul_of_nonneg_right hsqrt hq
  linarith

/-- Predicted control covariance `Σ_u = L Σ Lᵀ` is positive semidefinite whenever `Σ ⪰ 0`. -/
theorem controlCov_posSemidef {nx nu : ℕ} {S : Matrix (Fin nx) (Fin nx) ℝ}
    (hS : S.PosSemidef) (L : Matrix (Fin nu) (Fin nx) ℝ) :
    (controlCov S L).PosSemidef := by
  rw [controlCov_def]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same L

/-- One-step propagated state covariance `Σ⁺ = (A + B L) Σ (A + B L)ᵀ + D Dᵀ` is positive
semidefinite whenever `Σ ⪰ 0`. -/
theorem nextCov_posSemidef {nx nu nw : ℕ} {S : Matrix (Fin nx) (Fin nx) ℝ}
    (hS : S.PosSemidef) (S_tup : SystemTuple nx nu nw) (L : Matrix (Fin nu) (Fin nx) ℝ) :
    (nextCov S_tup S L).PosSemidef := by
  rw [nextCov_def]
  refine Matrix.PosSemidef.add ?_ ?_
  · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same (S_tup.1 + S_tup.2.1 * L)
  · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self S_tup.2.2.1ᵀ

/-- Any mean `μ` in the tightened state safe set `𝒳_safe(Σ_f)` satisfies all state half-space
chance constraints for every covariance `0 ⪯ Σ ⪯ Σ_f`. -/
theorem satisfiesLinearChance_of_mem_stateSafeSet {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    {S Sf : Matrix (Fin nx) (Fin nx) ℝ}
    (hwp : setup.statePoly.IsWellPosed) (hS : S.PosSemidef) (hdiff : (Sf - S).PosSemidef)
    {μ : EuclideanSpace ℝ (Fin nx)} (hμ : μ ∈ stateSafeSet setup.statePoly Sf) :
    ∀ i : Fin Nx,
      SatisfiesLinearChance (setup.statePoly.α i) (setup.statePoly.β i)
        (setup.statePoly.p i) μ S := by
  rw [PolytopeConstraints.isWellPosed_iff] at hwp
  have hSf : Sf.PosSemidef := by
    simpa only [add_sub_cancel] using hS.add hdiff
  intro i
  have h2 :
      SatisfiesLinearChance (setup.statePoly.α i) (setup.statePoly.β i)
        (setup.statePoly.p i) μ Sf := by
    rw [satisfiesLinearChance_iff_quantile hSf (hwp i).1 (hwp i).2]
    have hμi := (mem_stateSafeSet_iff setup.statePoly Sf μ).mp hμ i
    linarith
  exact satisfiesLinearChance_mono_cov hS hdiff (hwp i).1 (hwp i).2 h2

/-- Any nominal control `v` in the tightened control safe set `𝒰_safe(Σ_u)` satisfies all input
half-space chance constraints for every state covariance `Σ ⪰ 0` with `L Σ Lᵀ ⪯ Σ_u`. -/
theorem satisfiesLinearChance_of_mem_controlSafeSet {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    {S : Matrix (Fin nx) (Fin nx) ℝ} {Su : Matrix (Fin nu) (Fin nu) ℝ}
    (L : Matrix (Fin nu) (Fin nx) ℝ)
    (hwp : setup.controlPoly.IsWellPosed) (hS : S.PosSemidef)
    (hdiff : (Su - controlCov S L).PosSemidef)
    {v : EuclideanSpace ℝ (Fin nu)} (hv : v ∈ controlSafeSet setup.controlPoly Su) :
    ∀ j : Fin Nu,
      SatisfiesLinearChance (setup.controlPoly.α j) (setup.controlPoly.β j)
        (setup.controlPoly.p j) v (controlCov S L) := by
  rw [PolytopeConstraints.isWellPosed_iff] at hwp
  have hSu : Su.PosSemidef := by
    simpa only [add_sub_cancel] using (controlCov_posSemidef hS L).add hdiff
  intro j
  have h2 :
      SatisfiesLinearChance (setup.controlPoly.α j) (setup.controlPoly.β j)
        (setup.controlPoly.p j) v Su := by
    rw [satisfiesLinearChance_iff_quantile hSu (hwp j).1 (hwp j).2]
    have hvj := (mem_controlSafeSet_iff setup.controlPoly Su v).mp hv j
    linarith
  exact satisfiesLinearChance_mono_cov (controlCov_posSemidef hS L) hdiff
    (hwp j).1 (hwp j).2 h2

private theorem inner_toEucl_mulVec {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (z : EuclideanSpace ℝ (Fin k)) (t : EuclideanSpace ℝ (Fin m)) :
    ⟪toEucl (M *ᵥ z.ofLp), t⟫ = ⟪z, toEucl (Mᵀ *ᵥ t.ofLp)⟫ := by
  rw [inner_euclideanSpace_eq_dotProduct, inner_euclideanSpace_eq_dotProduct, ofLp_toEucl,
    ofLp_toEucl, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem quadForm_transpose_mulVec {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (t : EuclideanSpace ℝ (Fin m)) :
    (toEucl (Mᵀ *ᵥ t.ofLp)).ofLp ⬝ᵥ (Q *ᵥ (toEucl (Mᵀ *ᵥ t.ofLp)).ofLp) =
      t.ofLp ⬝ᵥ ((M * Q * Mᵀ) *ᵥ t.ofLp) := by
  rw [ofLp_toEucl, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    dotProduct_comm]

/-- One-step affine-Gaussian state pushforward: if `x ~ 𝒩(μ, S)` and `w ~ 𝒩(0, I)` are
independent and `u = π.eval μ x = v + L (x - μ)`, then `A x + B u + D w + r` has distribution
`𝒩(nextMean S_tup μ π.v, nextCov S_tup S π.L)`. -/
theorem multivariateGaussian_affine_pushforward {nx nu nw : ℕ}
    {S : Matrix (Fin nx) (Fin nx) ℝ} (hS : S.PosSemidef)
    (S_tup : SystemTuple nx nu nw) (μ : EuclideanSpace ℝ (Fin nx))
    (π : AffinePolicy nx nu) :
    ((multivariateGaussian μ S).prod (multivariateGaussian 0 1)).map
        (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nw) ↦
          toEucl (S_tup.1 *ᵥ p.1.ofLp + S_tup.2.1 *ᵥ (π.eval μ p.1).ofLp +
            S_tup.2.2.1 *ᵥ p.2.ofLp) + S_tup.2.2.2) =
      multivariateGaussian (nextMean S_tup μ π.v) (nextCov S_tup S π.L) := by
  let P := (multivariateGaussian μ S).prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin nw)) 1)
  let f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx) :=
    fun p ↦
      toEucl (S_tup.1 *ᵥ p.1.ofLp + S_tup.2.1 *ᵥ (π.eval μ p.1).ofLp +
        S_tup.2.2.1 *ᵥ p.2.ofLp) + S_tup.2.2.2
  change P.map f = multivariateGaussian (nextMean S_tup μ π.v) (nextCov S_tup S π.L)
  have hto_nx : Continuous (@toEucl nx) := continuous_toEucl nx
  have hto_nu : Continuous (@toEucl nu) := continuous_toEucl nu
  have hf_cont : Continuous f := by
    dsimp [f]
    simp only [AffinePolicy.eval_def]
    fun_prop
  have hf_meas : Measurable f := hf_cont.measurable
  refine MeasureTheory.Measure.ext_of_charFun ?_
  ext t
  let K : Matrix (Fin nx) (Fin nx) ℝ := S_tup.1 + S_tup.2.1 * π.L
  let c : EuclideanSpace ℝ (Fin nx) :=
    toEucl (S_tup.2.1 *ᵥ π.v.ofLp - S_tup.2.1 *ᵥ (π.L *ᵥ μ.ofLp)) + S_tup.2.2.2
  let tx : EuclideanSpace ℝ (Fin nx) := toEucl (Kᵀ *ᵥ t.ofLp)
  let tw : EuclideanSpace ℝ (Fin nw) := toEucl (S_tup.2.2.1ᵀ *ᵥ t.ofLp)
  have hf_decomp : ∀ p, f p = toEucl (K *ᵥ p.1.ofLp) + toEucl (S_tup.2.2.1 *ᵥ p.2.ofLp) + c := by
    intro p
    ext i
    dsimp [f, K, c]
    rw [AffinePolicy.eval_def]
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, ofLp_toEucl, Pi.add_apply, Pi.sub_apply,
      Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    ring
  have hc_mean : c + toEucl (K *ᵥ μ.ofLp) = nextMean S_tup μ π.v := by
    ext i
    dsimp [c, K]
    rw [nextMean_def]
    simp only [WithLp.ofLp_add, ofLp_toEucl, Pi.add_apply, Pi.sub_apply, Matrix.add_mulVec,
      Matrix.mulVec_mulVec]
    ring
  have h_inner_p :
      ∀ p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nw),
        ⟪f p, t⟫ = ⟪c, t⟫ + ⟪WithLp.toLp 2 p, WithLp.toLp 2 (tx, tw)⟫ := by
    intro p
    rw [hf_decomp p, inner_add_left, inner_add_left, inner_toEucl_mulVec K p.1 t,
      inner_toEucl_mulVec S_tup.2.2.1 p.2 t, WithLp.prod_inner_apply]
    dsimp [tx, tw]
    ring
  have htoLp_meas :
      Measurable (WithLp.toLp 2 :
        EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nw) →
          WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nw))) :=
    (WithLp.prod_continuous_toLp 2 _ _).measurable
  rw [charFun_apply, integral_map hf_meas.aemeasurable
    (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin nx) ↦
      Complex.exp (⟪y, t⟫ * Complex.I)).aestronglyMeasurable]
  have h_int :
      (∫ p, Complex.exp (⟪f p, t⟫ * Complex.I) ∂P) =
        Complex.exp (⟪c, t⟫ * Complex.I) *
          charFun (P.map (WithLp.toLp 2)) (WithLp.toLp 2 (tx, tw)) := by
    rw [charFun_apply, integral_map htoLp_meas.aemeasurable
      (by fun_prop : Continuous fun z : WithLp 2
        (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nw)) ↦
          Complex.exp (⟪z, WithLp.toLp 2 (tx, tw)⟫ * Complex.I)).aestronglyMeasurable,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    have h1 : (↑⟪f p, t⟫ : ℂ) * Complex.I =
        (↑⟪c, t⟫ : ℂ) * Complex.I +
          (↑⟪WithLp.toLp 2 p, WithLp.toLp 2 (tx, tw)⟫ : ℂ) * Complex.I := by
      have hr : ⟪f p, t⟫ = ⟪c, t⟫ + ⟪WithLp.toLp 2 p, WithLp.toLp 2 (tx, tw)⟫ := h_inner_p p
      have hc : (↑⟪f p, t⟫ : ℂ) = ↑⟪c, t⟫ + ↑⟪WithLp.toLp 2 p, WithLp.toLp 2 (tx, tw)⟫ := by
        exact_mod_cast hr
      rw [hc, add_mul]
    dsimp only
    rw [h1, Complex.exp_add]
  rw [h_int, MeasureTheory.charFun_prod (WithLp.toLp 2 (tx, tw)),
    charFun_multivariateGaussian hS tx,
    charFun_multivariateGaussian Matrix.PosSemidef.one tw,
    charFun_multivariateGaussian (nextCov_posSemidef hS S_tup π.L) t,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hmean_real : ⟪c, t⟫ + ⟪tx, μ⟫ + ⟪tw, 0⟫ = ⟪t, nextMean S_tup μ π.v⟫ := by
    rw [inner_zero_right, add_zero, real_inner_comm t c, real_inner_comm μ tx,
      ← inner_toEucl_mulVec K μ t, real_inner_comm t (toEucl (K *ᵥ μ.ofLp)),
      ← inner_add_right, hc_mean]
  have hcov_real :
      tx.ofLp ⬝ᵥ (S *ᵥ tx.ofLp) +
        tw.ofLp ⬝ᵥ ((1 : Matrix (Fin nw) (Fin nw) ℝ) *ᵥ tw.ofLp) =
      t.ofLp ⬝ᵥ (nextCov S_tup S π.L *ᵥ t.ofLp) := by
    dsimp [tx, tw]
    rw [quadForm_transpose_mulVec K S t, quadForm_transpose_mulVec S_tup.2.2.1 1 t,
      Matrix.mul_one, ← dotProduct_add, ← Matrix.add_mulVec, nextCov_def]
  have hmean_C :
      (↑⟪c, t⟫ : ℂ) + ↑⟪tx, μ⟫ + ↑⟪tw, 0⟫ = ↑⟪t, nextMean S_tup μ π.v⟫ := by
    exact_mod_cast hmean_real
  have hcov_C :
      (↑(tx.ofLp ⬝ᵥ (S *ᵥ tx.ofLp)) : ℂ) +
        ↑(tw.ofLp ⬝ᵥ ((1 : Matrix (Fin nw) (Fin nw) ℝ) *ᵥ tw.ofLp)) =
      ↑(t.ofLp ⬝ᵥ (nextCov S_tup S π.L *ᵥ t.ofLp)) := by
    exact_mod_cast hcov_real
  linear_combination Complex.I * hmean_C - (1 / 2 : ℂ) * hcov_C

end

end Papers.arxiv_2410_11107
