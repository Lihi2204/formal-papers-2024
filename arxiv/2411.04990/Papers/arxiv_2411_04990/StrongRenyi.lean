module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Yury Polyanskiy, Philippe
   Rigollet, "Clustering in Causal Attention Masking", arXiv:2411.04990 (v1),
   https://arxiv.org/abs/2411.04990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.CapAreaExact
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2411_04990.InteractionPotential

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Lattice
import TauCeti.Geometry.Euclidean.Circle

/-!
# Polar Reduction, Strong Rényi Metastability, and Expected Center Counts

Two-dimensional polar-coordinate reduction of causal self-attention (`\eqref{eqn:csa-2d}`),
metastable stationarity of strong Rényi centers (`Lemma \ref{lemma:meta}` and its parameter
remark), and the expected number of strong Rényi parking centers for general i.i.d. spherical
sequences and uniform laws in dimensions two and three (Appendix D.4) from Karagodin, Polyanskiy,
and Rigollet (`arXiv:2411.04990v1`).

## Main declarations

- `Papers.«arxiv-2411.04990».polarSphere2D`, `Papers.«arxiv-2411.04990».polarTangent2D`,
  `Papers.«arxiv-2411.04990».causalAttention2DField_eq_sum_Iio`,
  `Papers.«arxiv-2411.04990».causalAttentionField_polarSphere2D`,
  `Papers.«arxiv-2411.04990».isCausalAttentionSolution_polarSphere2D_iff`,
  `Papers.«arxiv-2411.04990».exists_polar_lift_of_isCausalAttentionSolution`.
- `Papers.«arxiv-2411.04990».lemma_meta_sphericalDist`, `Papers.«arxiv-2411.04990».lemma_meta`,
  `Papers.«arxiv-2411.04990».lemma_meta_subseq`,
  `Papers.«arxiv-2411.04990».remark_meta_c_of_one_lt`,
  `Papers.«arxiv-2411.04990».remark_meta_time_bd`.
- `Papers.«arxiv-2411.04990».strongRenyiSelectedSet`,
  `Papers.«arxiv-2411.04990».measure_strongRenyiSelectedSet`,
  `Papers.«arxiv-2411.04990».lintegral_strongRenyiCount_eq`,
  `Papers.«arxiv-2411.04990».lintegral_strongRenyiCount_uniform`,
  `Papers.«arxiv-2411.04990».lintegral_strongRenyiCount_finrank_two`,
  `Papers.«arxiv-2411.04990».lintegral_strongRenyiCount_finrank_three`,
  `Papers.«arxiv-2411.04990».strongRenyi_dim_three_counterexample`.

## Source correspondence & errata

Corresponds to Section 5 (`\eqref{eqn:csa-2d}`, lines 570–584), Section 5.1 & Appendix C.1
(`Lemma \ref{lemma:meta}` and Remark, lines 634–691, 1467–1519), and Appendix D.4 (lines
1816–1842) of `main_arxiv.tex`. In Appendix D.4 (line 1822), the
$d = 3$ inverse cap measure is written $(3\sin^2(\delta/2))^{-1}$; since
$\sigma^2(B_\delta) = \sin^2(\delta/2)$, the exact value is $(\sin^2(\delta/2))^{-1}$
(`lintegral_strongRenyiCount_finrank_three`, separated at $\delta = \pi/2$ by
`strongRenyi_dim_three_counterexample`).
-/

public section

namespace Papers.arxiv_2411_04990

open MeasureTheory Metric ProbabilityTheory Real Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

/-! ### Section 1: 2D Polar Coordinate Reduction (`\eqref{eqn:csa-2d}`) -/

section PolarReduction

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Unit vector $(\cos\theta, \sin\theta) \in \mathbb{S}^1 \subseteq \mathbb{R}^2$. -/
noncomputable def polarSphere2D (θ : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]⟩

/-- Definitional unfolding of `polarSphere2D`. -/
theorem polarSphere2D_def (θ : ℝ) :
    (polarSphere2D θ : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  simp [polarSphere2D]

@[simp, grind =]
theorem polarSphere2D_coe_apply_zero (θ : ℝ) :
    (polarSphere2D θ : EuclideanSpace ℝ (Fin 2)) 0 = Real.cos θ := by
  simp [polarSphere2D_def]

@[simp, grind =]
theorem polarSphere2D_coe_apply_one (θ : ℝ) :
    (polarSphere2D θ : EuclideanSpace ℝ (Fin 2)) 1 = Real.sin θ := by
  simp [polarSphere2D_def]

/-- Unit tangent vector $(-\sin\theta, \cos\theta) \in \mathbb{R}^2$ orthogonal to
`polarSphere2D θ`. -/
noncomputable def polarTangent2D (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

/-- Definitional unfolding of `polarTangent2D`. -/
theorem polarTangent2D_def (θ : ℝ) :
    polarTangent2D θ = WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] := by
  simp [polarTangent2D]

@[simp, grind =]
theorem polarTangent2D_apply_zero (θ : ℝ) : polarTangent2D θ 0 = -Real.sin θ := by
  simp [polarTangent2D_def]

@[simp, grind =]
theorem polarTangent2D_apply_one (θ : ℝ) : polarTangent2D θ 1 = Real.cos θ := by
  simp [polarTangent2D_def]

/-- `polarTangent2D θ` has unit Euclidean norm. -/
@[simp]
theorem norm_polarTangent2D (θ : ℝ) : ‖polarTangent2D θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.sin_sq_add_cos_sq]

/-- `polarTangent2D θ` is nonzero for every angle `θ`. -/
theorem polarTangent2D_ne_zero (θ : ℝ) : polarTangent2D θ ≠ 0 := fun h ↦
  one_ne_zero ((norm_polarTangent2D θ).symm.trans (by simp [h]))

/-- Inner product of two polar unit vectors equals $\cos(\alpha - \gamma)$. -/
@[simp]
theorem inner_polarSphere2D (α γ : ℝ) :
    ⟪(polarSphere2D α : EuclideanSpace ℝ (Fin 2)),
      (polarSphere2D γ : EuclideanSpace ℝ (Fin 2))⟫_ℝ = Real.cos (α - γ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [polarSphere2D_def, Real.cos_sub]; ring

/-- Inner product of `polarSphere2D α` with `polarTangent2D γ` equals $\sin(\alpha - \gamma)$. -/
@[simp]
theorem inner_polarSphere2D_polarTangent2D (α γ : ℝ) :
    ⟪(polarSphere2D α : EuclideanSpace ℝ (Fin 2)), polarTangent2D γ⟫_ℝ = Real.sin (α - γ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [polarSphere2D_def, polarTangent2D_def, Real.sin_sub]; ring

/-- `polarSphere2D θ` and `polarTangent2D θ` are orthogonal. -/
theorem inner_polarSphere2D_polarTangent2D_self (θ : ℝ) :
    ⟪(polarSphere2D θ : EuclideanSpace ℝ (Fin 2)), polarTangent2D θ⟫_ℝ = 0 := by
  rw [inner_polarSphere2D_polarTangent2D, sub_self, Real.sin_zero]

/-- Surjectivity of `polarSphere2D` onto the unit circle in `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_polarSphere2D_eq (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ θ : ℝ, polarSphere2D θ = u := by
  let a : AddCircle (2 * Real.pi) := TauCeti.circleSphereHomeomorph.symm u
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective a
  refine ⟨θ, Subtype.ext ?_⟩
  have h1 : TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi)) = u := by
    rw [hθ]; exact TauCeti.circleSphereHomeomorph.apply_symm_apply u
  rw [← h1]
  change (polarSphere2D θ : E2) =
    (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi)) : E2)
  rw [TauCeti.circleSphereHomeomorph_coe, polarSphere2D_def]

/-- Chain rule for `polarSphere2D`: differentiating `s ↦ polarSphere2D (f s)` yields
`df • polarTangent2D (f t)`. -/
theorem hasDerivAt_polarSphere2D {f : ℝ → ℝ} {df t : ℝ} (hf : HasDerivAt f df t) :
    HasDerivAt (fun s : ℝ ↦ (polarSphere2D (f s) : EuclideanSpace ℝ (Fin 2)))
      (df • polarTangent2D (f t)) t := by
  let e₀ : E2 := EuclideanSpace.single 0 1
  let e₁ : E2 := EuclideanSpace.single 1 1
  have hdecomp : ∀ θ : ℝ, (polarSphere2D θ : E2) = Real.cos θ • e₀ + Real.sin θ • e₁ :=
    fun θ ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [e₀, e₁, polarSphere2D_def]
  have htdecomp : df • polarTangent2D (f t) =
      (-Real.sin (f t) * df) • e₀ + (Real.cos (f t) * df) • e₁ :=
    PiLp.ext fun i ↦ by fin_cases i <;> simp [e₀, e₁, polarTangent2D_def, mul_comm]
  rw [show (fun s : ℝ ↦ (polarSphere2D (f s) : E2)) =
      fun s ↦ Real.cos (f s) • e₀ + Real.sin (f s) • e₁ from funext fun s ↦ hdecomp (f s), htdecomp]
  exact (((Real.hasDerivAt_cos (f t)).comp t hf).smul_const e₀).add
    (((Real.hasDerivAt_sin (f t)).comp t hf).smul_const e₁)

/-- Orthogonal tangent projection of `polarSphere2D α` onto the tangent line at `polarSphere2D γ`
equals $\sin(\alpha - \gamma) \cdot \mathrm{polarTangent2D}(\gamma)$. -/
theorem tangentProj_polarSphere2D (γ α : ℝ) :
    tangentProj (polarSphere2D γ : EuclideanSpace ℝ (Fin 2))
      (polarSphere2D α : EuclideanSpace ℝ (Fin 2)) = Real.sin (α - γ) • polarTangent2D γ := by
  rw [tangentProj_of_norm_eq_one (norm_eq_of_mem_sphere (polarSphere2D γ)),
    inner_polarSphere2D γ α, Real.cos_sub]
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, polarSphere2D_def, polarTangent2D_def,
      Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Real.sin_sub]
    linear_combination -Real.cos α * Real.cos_sq_add_sin_sq γ
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, polarSphere2D_def, polarTangent2D_def,
      Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Real.sin_sub]
    linear_combination -Real.sin α * Real.cos_sq_add_sin_sq γ

/-- Dropping the diagonal $j = k$ term in `causalAttention2DField` (`\eqref{eqn:csa-2d}`):
summing over $j \le k$ equals summing over $j < k$ because $h(0) = 0$. -/
theorem causalAttention2DField_eq_sum_Iio (β : ℝ) {n : ℕ} (φ : Fin n → ℝ) (k : Fin n) :
    causalAttention2DField β φ k =
      (causalAttention2DZ β φ k)⁻¹ * ∑ j ∈ Finset.Iio k, interactionH β (φ j - φ k) := by
  rw [causalAttention2DField_def]; congr 1
  have hsplit : Finset.Iic k = insert k (Finset.Iio k) := by ext j; simp [le_iff_eq_or_lt]
  rw [hsplit, Finset.sum_insert (by simp), sub_self, interactionH_zero, zero_add]

/-- Normalizing factor identity $Z_k(x) = e^\beta Z_k^{2\mathrm{D}}(\phi)$ for $Q = K = I_2$. -/
theorem causalAttentionZ_polarSphere2D (β : ℝ) {n : ℕ} (φ : Fin n → ℝ) (k : Fin n) :
    causalAttentionZ β 1 1 (fun i ↦ (polarSphere2D (φ i) : EuclideanSpace ℝ (Fin 2))) k =
      Real.exp β * causalAttention2DZ β φ k := by
  rw [causalAttentionZ_def, causalAttention2DZ_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [matrixToCLM_one, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
    inner_polarSphere2D, ← Real.exp_add]
  congr 1; ring

private lemma tangentProj_smul_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (c : ℝ) : tangentProj x (c • y) = c • tangentProj x y := by
  rw [tangentProj_def, tangentProj_def, inner_smul_right, mul_div_assoc, smul_sub, smul_smul]

private lemma tangentProj_sum_right {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (s : Finset ι) (f : ι → E) :
    tangentProj x (∑ i ∈ s, f i) = ∑ i ∈ s, tangentProj x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tangentProj_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, tangentProj_def, tangentProj_def,
      tangentProj_def, inner_add_right, add_div, add_smul]
    abel

/-- **Polar vector-field reduction (`\eqref{eqn:csa-2d}`)**: for $d = 2$ and $Q = K = V = I_2$,
evaluating `causalAttentionField` at $x_i = (\cos\phi_i, \sin\phi_i)$ gives
`causalAttention2DField β φ k • polarTangent2D (φ k)`. -/
theorem causalAttentionField_polarSphere2D (β : ℝ) {n : ℕ} (φ : Fin n → ℝ) (k : Fin n) :
    causalAttentionField β 1 1 1
      (fun i ↦ (polarSphere2D (φ i) : EuclideanSpace ℝ (Fin 2))) k =
      causalAttention2DField β φ k • polarTangent2D (φ k) := by
  rw [causalAttentionField_def, causalAttentionZ_polarSphere2D, tangentProj_smul_right,
    tangentProj_sum_right]
  have hsum : (∑ j ∈ Finset.Iic k, tangentProj (polarSphere2D (φ k) : E2)
        (Real.exp (β * ⟪matrixToCLM 1 (polarSphere2D (φ k) : E2),
            matrixToCLM 1 (polarSphere2D (φ j) : E2)⟫_ℝ) •
          matrixToCLM 1 (polarSphere2D (φ j) : E2))) =
      Real.exp β • (∑ j ∈ Finset.Iic k, interactionH β (φ j - φ k)) • polarTangent2D (φ k) := by
    rw [Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [matrixToCLM_one, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
      inner_polarSphere2D, tangentProj_smul_right, tangentProj_polarSphere2D, smul_smul,
      smul_smul, interactionH_apply, show Real.cos (φ k - φ j) = Real.cos (φ j - φ k) by
        rw [← Real.cos_neg, neg_sub]]
    congr 1; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hsum, smul_smul, smul_smul, causalAttention2DField_def]; congr 1
  have hexp : Real.exp β ≠ 0 := (Real.exp_pos β).ne'
  field_simp [hexp]

/-- **Polar ODE trajectory equivalence (`\eqref{eqn:csa-2d}`)**: if `φ : ℝ → Fin n → ℝ` has
pointwise derivative `dφ`, then `t ↦ fun k ↦ polarSphere2D (φ t k)` solves the 2D causal
attention ODE with $Q = K = V = I_2$ if and only if `dφ t k = causalAttention2DField β (φ t) k`. -/
theorem isCausalAttentionSolution_polarSphere2D_iff (β : ℝ) {n : ℕ} {φ dφ : ℝ → Fin n → ℝ}
    (hφ : ∀ (t : ℝ) (k : Fin n), HasDerivAt (fun s : ℝ ↦ φ s k) (dφ t k) t) :
    IsCausalAttentionSolution β 1 1 1 (fun t k ↦ polarSphere2D (φ t k)) ↔
      ∀ (t : ℝ) (k : Fin n), dφ t k = causalAttention2DField β (φ t) k := by
  rw [isCausalAttentionSolution_iff]
  refine ⟨fun hsol t k ↦ ?_, fun heq t k ↦ ?_⟩
  · have hd2 := hsol t k
    rw [causalAttentionField_polarSphere2D] at hd2
    exact smul_left_injective ℝ (polarTangent2D_ne_zero (φ t k))
      ((hasDerivAt_polarSphere2D (hφ t k)).unique hd2)
  · rw [causalAttentionField_polarSphere2D, ← heq t k]; exact hasDerivAt_polarSphere2D (hφ t k)

private lemma exp_cos_sub_one_le (β u : ℝ) :
    Real.exp (β * (Real.cos u - 1)) ≤ Real.exp (2 * |β|) := by
  apply Real.exp_le_exp.mpr
  have hcos : |Real.cos u - 1| ≤ 2 :=
    abs_le.mpr ⟨by linarith [Real.neg_one_le_cos u], by linarith [Real.cos_le_one u]⟩
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (by linarith [mul_le_mul_of_nonneg_left hcos (abs_nonneg β)]))

private lemma lipschitzWith_exp_cos_sub_one (β : ℝ) :
    LipschitzWith (Real.toNNReal (|β| * Real.exp (2 * |β|)))
      (fun u : ℝ ↦ Real.exp (β * (Real.cos u - 1))) := by
  refine lipschitzWith_of_nnNorm_deriv_le (by fun_prop) fun u ↦ ?_
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (β * (Real.cos s - 1)))
      (Real.exp (β * (Real.cos u - 1)) * (β * (-Real.sin u))) u :=
    (Real.hasDerivAt_exp _).comp u (((Real.hasDerivAt_cos u).sub_const 1).const_mul β)
  rw [← NNReal.coe_le_coe, coe_nnNorm, hd.deriv, Real.norm_eq_abs,
    Real.coe_toNNReal _ (by positivity)]
  simp only [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul (exp_cos_sub_one_le β u)
    (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one u) (abs_nonneg β))
    (by positivity) (Real.exp_pos _).le).trans_eq (by ring)

private lemma lipschitzWith_interactionH (β : ℝ) :
    LipschitzWith (Real.toNNReal ((1 + |β|) * Real.exp (2 * |β|))) (interactionH β) := by
  refine lipschitzWith_of_nnNorm_deriv_le
      (fun u ↦ (hasDerivAt_interactionH β u).differentiableAt) fun u ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, (hasDerivAt_interactionH β u).deriv, Real.norm_eq_abs,
    Real.coe_toNNReal _ (by positivity)]
  simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hfac : |Real.cos u - β * Real.sin u ^ 2| ≤ 1 + |β| := by
    refine (abs_sub _ _).trans ((add_le_add (Real.abs_cos_le_one u) ?_).trans_eq (by ring))
    rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sin u))]
    exact (mul_le_mul_of_nonneg_left (Real.sin_sq_le_one u) (abs_nonneg β)).trans_eq (mul_one _)
  exact (mul_le_mul (exp_cos_sub_one_le β u) hfac (abs_nonneg _)
    (Real.exp_pos _).le).trans_eq (mul_comm _ _)

/-- `causalAttention2DField β` is globally Lipschitz on `Fin n → ℝ`. -/
theorem exists_lipschitzWith_causalAttention2DField (β : ℝ) (n : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (causalAttention2DField β (n := n)) := by
  let Lh : ℝ := (1 + |β|) * Real.exp (2 * |β|)
  let Lz : ℝ := |β| * Real.exp (2 * |β|)
  let Mh : ℝ := Real.exp (2 * |β|)
  let C : ℝ := (n : ℝ) * (2 * Lh + (n : ℝ) * Mh * (2 * Lz))
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨Real.toNNReal C, lipschitzWith_iff_dist_le_mul.mpr fun φ ψ ↦ ?_⟩
  rw [Real.coe_toNNReal C hC_nonneg]
  refine dist_pi_le_iff (mul_nonneg hC_nonneg dist_nonneg) |>.mpr fun k ↦ ?_
  rw [Real.dist_eq, causalAttention2DField_def, causalAttention2DField_def]
  set Zφ := causalAttention2DZ β φ k; set Zψ := causalAttention2DZ β ψ k
  set Nφ := ∑ j ∈ Finset.Iic k, interactionH β (φ j - φ k)
  set Nψ := ∑ j ∈ Finset.Iic k, interactionH β (ψ j - ψ k)
  have hZφ1 : 1 ≤ Zφ := one_le_causalAttention2DZ β φ k
  have hZψ1 : 1 ≤ Zψ := one_le_causalAttention2DZ β ψ k
  have hdiff_angle : ∀ j : Fin n, |(φ j - φ k) - (ψ j - ψ k)| ≤ 2 * dist φ ψ := fun j ↦ by
    refine (show |(φ j - φ k) - (ψ j - ψ k)| = |(φ j - ψ j) - (φ k - ψ k)| by ring_nf).trans_le ?_
    refine (abs_sub _ _).trans ?_
    rw [← Real.dist_eq, ← Real.dist_eq]
    linarith [dist_le_pi_dist φ ψ j, dist_le_pi_dist φ ψ k]
  have hcard : ((Finset.Iic k).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_univ (Finset.Iic k)).trans_eq (Fintype.card_fin n)
  have hN_diff : |Nφ - Nψ| ≤ (n : ℝ) * (2 * Lh * dist φ ψ) := by
    rw [← Finset.sum_sub_distrib]
    have hs : ∑ j ∈ Finset.Iic k, |interactionH β (φ j - φ k) - interactionH β (ψ j - ψ k)| ≤
        ∑ _j ∈ Finset.Iic k, Lh * (2 * dist φ ψ) := Finset.sum_le_sum fun j _ ↦ by
      have hl := (lipschitzWith_interactionH β).dist_le_mul (φ j - φ k) (ψ j - ψ k)
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at hl
      exact hl.trans (mul_le_mul_of_nonneg_left (hdiff_angle j) (by positivity))
    refine (Finset.abs_sum_le_sum_abs _ _).trans (hs.trans ?_)
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  have hNψ_abs : |Nψ| ≤ (n : ℝ) * Mh := by
    have hs : ∑ j ∈ Finset.Iic k, |interactionH β (ψ j - ψ k)| ≤ ∑ _j ∈ Finset.Iic k, Mh :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [interactionH_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul (exp_cos_sub_one_le β (ψ j - ψ k)) (Real.abs_sin_le_one _)
          (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (hs.trans ?_)
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hZ_diff : |Zφ - Zψ| ≤ (n : ℝ) * (2 * Lz * dist φ ψ) := by
    dsimp only [Zφ, Zψ]
    rw [causalAttention2DZ_def, causalAttention2DZ_def, ← Finset.sum_sub_distrib]
    have hs : ∑ j ∈ Finset.Iic k, |Real.exp (β * (Real.cos (φ k - φ j) - 1)) -
          Real.exp (β * (Real.cos (ψ k - ψ j) - 1))| ≤
        ∑ _j ∈ Finset.Iic k, Lz * (2 * dist φ ψ) := Finset.sum_le_sum fun j _ ↦ by
      have hl := (lipschitzWith_exp_cos_sub_one β).dist_le_mul (φ k - φ j) (ψ k - ψ j)
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at hl
      have hda : |(φ k - φ j) - (ψ k - ψ j)| ≤ 2 * dist φ ψ := by
        rw [show (φ k - φ j) - (ψ k - ψ j) = -((φ j - φ k) - (ψ j - ψ k)) by ring, abs_neg]
        exact hdiff_angle j
      exact hl.trans (mul_le_mul_of_nonneg_left hda (by positivity))
    refine (Finset.abs_sum_le_sum_abs _ _).trans (hs.trans ?_)
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  have hinv_diff : |Zφ⁻¹ - Zψ⁻¹| ≤ |Zφ - Zψ| := by
    have hZφ_pos : 0 < Zφ := zero_lt_one.trans_le hZφ1
    have hZψ_pos : 0 < Zψ := zero_lt_one.trans_le hZψ1
    rw [show Zφ⁻¹ - Zψ⁻¹ = (Zψ - Zφ) / (Zφ * Zψ) by field_simp [hZφ_pos.ne', hZψ_pos.ne'],
      abs_div, abs_sub_comm, abs_of_pos (mul_pos hZφ_pos hZψ_pos)]
    exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hZφ1 hZψ1)
  have hZφ_inv_le : |Zφ⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hZφ1))]; exact inv_le_one_of_one_le₀ hZφ1
  calc
    |Zφ⁻¹ * Nφ - Zψ⁻¹ * Nψ| = |Zφ⁻¹ * (Nφ - Nψ) + (Zφ⁻¹ - Zψ⁻¹) * Nψ| := by ring_nf
    _ ≤ |Zφ⁻¹| * |Nφ - Nψ| + |Zφ⁻¹ - Zψ⁻¹| * |Nψ| := by
      simpa only [abs_mul] using abs_add_le (Zφ⁻¹ * (Nφ - Nψ)) ((Zφ⁻¹ - Zψ⁻¹) * Nψ)
    _ ≤ 1 * ((n : ℝ) * (2 * Lh * dist φ ψ)) +
          ((n : ℝ) * (2 * Lz * dist φ ψ)) * ((n : ℝ) * Mh) :=
      add_le_add (mul_le_mul hZφ_inv_le hN_diff (abs_nonneg _) zero_le_one)
        (mul_le_mul (hinv_diff.trans hZ_diff) hNψ_abs (abs_nonneg _) (by positivity))
    _ = C * dist φ ψ := by dsimp only [C]; ring

private lemma lipschitzOnWith_causalAttentionField_unitSphere {d n : ℕ} (β : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (causalAttentionField β (1 : Matrix (Fin d) (Fin d) ℝ) 1 1)
      {y : Fin n → EuclideanSpace ℝ (Fin d) | ∀ i : Fin n, ‖y i‖ = 1} := by
  let Ed := EuclideanSpace ℝ (Fin d)
  let W : (Fin n → Ed) → Fin n → Ed := fun y k ↦ (causalAttentionZ β 1 1 y k)⁻¹ •
    ∑ j ∈ Finset.Iic k, Real.exp (β * ⟪matrixToCLM 1 (y k), matrixToCLM 1 (y j)⟫_ℝ) •
      matrixToCLM 1 (y j)
  let F : (Fin n → Ed) → Fin n → Ed := fun y k ↦ W y k - ⟪y k, W y k⟫_ℝ • y k
  have hpair : ∀ k j : Fin n, ContDiff ℝ 1
      (fun y : Fin n → Ed ↦ Real.exp (β * ⟪matrixToCLM 1 (y k), matrixToCLM 1 (y j)⟫_ℝ)) :=
    fun k j ↦ Real.contDiff_exp.comp (contDiff_const.mul (ContDiff.inner ℝ
      ((matrixToCLM 1).contDiff.comp (contDiff_apply ℝ _ k))
      ((matrixToCLM 1).contDiff.comp (contDiff_apply ℝ _ j))))
  have hZ_smooth : ∀ k : Fin n, ContDiff ℝ 1 (fun y : Fin n → Ed ↦ causalAttentionZ β 1 1 y k) :=
    fun k ↦ by
      rw [show (fun y : Fin n → Ed ↦ causalAttentionZ β 1 1 y k) = _ from
        funext fun y ↦ causalAttentionZ_def β 1 1 y k]
      exact ContDiff.sum fun j _ ↦ hpair k j
  have hW_smooth : ∀ k : Fin n, ContDiff ℝ 1 (fun y : Fin n → Ed ↦ W y k) := fun k ↦
    ((hZ_smooth k).fun_inv (fun y ↦ (causalAttentionZ_pos β 1 1 y k).ne')).smul
      (ContDiff.sum fun j _ ↦ (hpair k j).smul
        ((matrixToCLM 1).contDiff.comp (contDiff_apply ℝ _ j)))
  have hF_smooth : ContDiff ℝ 1 F := contDiff_pi.mpr fun k ↦
    (hW_smooth k).sub ((ContDiff.inner ℝ (contDiff_apply ℝ _ k) (hW_smooth k)).smul
      (contDiff_apply ℝ _ k))
  let S : Set (Fin n → Ed) := {y : Fin n → Ed | ∀ i : Fin n, ‖y i‖ = 1}
  have hS_compact : IsCompact S := by
    rw [show S = Set.univ.pi (fun _ : Fin n ↦ Metric.sphere (0 : Ed) 1) by ext y; simp [S]]
    exact isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : Ed) 1
  obtain ⟨K, hK⟩ :=
    hF_smooth.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hS_compact
  refine ⟨K, fun x hx y hy ↦ ?_⟩
  have hFx : causalAttentionField β 1 1 1 x = F x :=
    funext fun k ↦ by rw [causalAttentionField_def, tangentProj_of_norm_eq_one (hx k)]
  have hFy : causalAttentionField β 1 1 1 y = F y :=
    funext fun k ↦ by rw [causalAttentionField_def, tangentProj_of_norm_eq_one (hy k)]
  rw [hFx, hFy]; exact hK hx hy

/-- **Global polar lifting for 2D causal self-attention**: every global solution `x` of
`IsCausalAttentionSolution β 1 1 1 x` on $\mathbb{S}^1$ lifts globally to a differentiable angle
trajectory `φ : ℝ → Fin n → ℝ` solving `\dot{φ}_k = causalAttention2DField β (φ t) k` with
`x t k = polarSphere2D (φ t k)` for all `t` and `k`. -/
theorem exists_polar_lift_of_isCausalAttentionSolution (β : ℝ) {n : ℕ}
    {x : ℝ → Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hx : IsCausalAttentionSolution β 1 1 1 x) :
    ∃ φ : ℝ → Fin n → ℝ,
      (∀ (t : ℝ) (k : Fin n), polarSphere2D (φ t k) = x t k) ∧
      (∀ (t : ℝ) (k : Fin n),
        HasDerivAt (fun s : ℝ ↦ φ s k) (causalAttention2DField β (φ t) k) t) := by
  choose φ₀ hφ₀ using fun k : Fin n ↦ exists_polarSphere2D_eq (x 0 k)
  obtain ⟨K2, hLip2⟩ := exists_lipschitzWith_causalAttention2DField β n
  let φ : ℝ → Fin n → ℝ := fun t ↦ TauCeti.flowOfLipschitz (causalAttention2DField β) hLip2 t φ₀
  have hφ_deriv : ∀ (t : ℝ) (k : Fin n),
      HasDerivAt (fun s : ℝ ↦ φ s k) (causalAttention2DField β (φ t) k) t := fun t k ↦
    (hasDerivAt_pi.mp (TauCeti.hasDerivAt_flowOfLipschitz hLip2 φ₀ t)) k
  have hpol_sol : IsCausalAttentionSolution β 1 1 1 (fun t k ↦ polarSphere2D (φ t k)) :=
    (isCausalAttentionSolution_polarSphere2D_iff β hφ_deriv).mpr fun _ _ ↦ rfl
  obtain ⟨KS, hLipS⟩ := lipschitzOnWith_causalAttentionField_unitSphere (d := 2) (n := n) β
  let f : ℝ → Fin n → E2 := fun t k ↦ (polarSphere2D (φ t k) : E2)
  let g : ℝ → Fin n → E2 := fun t k ↦ (x t k : E2)
  have hf : ∀ t : ℝ, HasDerivAt f (causalAttentionField β 1 1 1 (f t)) t ∧
      f t ∈ {y : Fin n → E2 | ∀ i : Fin n, ‖y i‖ = 1} := fun t ↦
    ⟨hasDerivAt_pi.mpr fun k ↦ (isCausalAttentionSolution_iff β 1 1 1 _).mp hpol_sol t k,
      fun i ↦ norm_eq_of_mem_sphere (polarSphere2D (φ t i))⟩
  have hg : ∀ t : ℝ, HasDerivAt g (causalAttentionField β 1 1 1 (g t)) t ∧
      g t ∈ {y : Fin n → E2 | ∀ i : Fin n, ‖y i‖ = 1} := fun t ↦
    ⟨hasDerivAt_pi.mpr fun k ↦ (isCausalAttentionSolution_iff β 1 1 1 _).mp hx t k,
      fun i ↦ norm_eq_of_mem_sphere (x t i)⟩
  have hfg0 : f 0 = g 0 := by funext k; dsimp only [f, g, φ]; rw [Flow.map_zero_apply, hφ₀ k]
  have hfg : f = g := ODE_solution_unique_univ (fun _ ↦ hLipS) hf hg hfg0
  exact ⟨φ, fun t k ↦ Subtype.ext (congr_fun (congr_fun hfg t) k), hφ_deriv⟩

end PolarReduction

/-! ### Section 2: Metastability of Strong Rényi Centers (`Lemma \ref{lemma:meta}`) -/

section MetaStability

/-- Chordal Euclidean distance on any unit sphere is bounded above by intrinsic geodesic
distance. -/
theorem norm_sub_le_sphericalDist_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : Metric.sphere (0 : E) 1) :
    ‖(u : E) - (v : E)‖ ≤ Metric.sphericalDist 1 u v := by
  set θ : ℝ := Metric.sphericalDist 1 u v
  have hθ0 : 0 ≤ θ := Metric.sphericalDist_nonneg zero_le_one u v
  have hθpi : θ ≤ Real.pi := by
    simpa only [one_mul] using Metric.sphericalDist_le_mul_pi zero_le_one u v
  have hcos : Real.cos θ = ⟪(u : E), (v : E)⟫_ℝ := by
    rw [show θ = Metric.sphericalDist 1 u v from rfl, Metric.sphericalDist_one,
      InnerProductGeometry.cos_angle, norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v,
      mul_one, div_one]
  have hsq : ‖(u : E) - (v : E)‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v, ← hcos]
    have hdouble : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    linarith
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨div_nonneg hθ0 zero_le_two, by linarith⟩
  have hsin_le : 2 * Real.sin (θ / 2) ≤ θ := by
    linarith [Real.sin_le (div_nonneg hθ0 zero_le_two)]
  have hsq_le : ‖(u : E) - (v : E)‖ ^ 2 ≤ θ ^ 2 := by
    rw [hsq]; exact pow_le_pow_left₀ (by positivity) hsin_le 2
  exact (sq_le_sq₀ (norm_nonneg _) hθ0).mp hsq_le

private lemma sphericalDist_one_eq_arccos_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : Metric.sphere (0 : E) 1) :
    Metric.sphericalDist 1 u v = Real.arccos ⟪(u : E), (v : E)⟫_ℝ := by
  have h0 : 0 ≤ Metric.sphericalDist 1 u v := Metric.sphericalDist_nonneg zero_le_one u v
  have hpi : Metric.sphericalDist 1 u v ≤ Real.pi := by
    simpa only [one_mul] using Metric.sphericalDist_le_mul_pi zero_le_one u v
  have hcos : Real.cos (Metric.sphericalDist 1 u v) = ⟪(u : E), (v : E)⟫_ℝ := by
    rw [Metric.sphericalDist_one, InnerProductGeometry.cos_angle, norm_eq_of_mem_sphere u,
      norm_eq_of_mem_sphere v, mul_one, div_one]
  rw [← hcos, Real.arccos_cos h0 hpi]

/-- Geodesic distance between `polarSphere2D α` and `polarSphere2D γ` equals
$\arccos(\cos(\alpha - \gamma))$. -/
theorem sphericalDist_polarSphere2D_eq_arccos_cos (α γ : ℝ) :
    Metric.sphericalDist 1 (polarSphere2D α) (polarSphere2D γ) =
      Real.arccos (Real.cos (α - γ)) := by
  rw [sphericalDist_one_eq_arccos_inner, inner_polarSphere2D]

/-- Geodesic distance between `polarSphere2D α` and `polarSphere2D γ` is at most
$|\alpha - \gamma|$. -/
theorem sphericalDist_polarSphere2D_le_abs_sub (α γ : ℝ) :
    Metric.sphericalDist 1 (polarSphere2D α) (polarSphere2D γ) ≤ |α - γ| := by
  rw [sphericalDist_polarSphere2D_eq_arccos_cos]
  rcases le_or_gt |α - γ| Real.pi with hle | hgt
  · rw [← Real.cos_abs, Real.arccos_cos (abs_nonneg _) hle]
  · exact (Real.arccos_le_pi _).trans hgt.le

private noncomputable def wrapAngle (u : ℝ) : ℝ :=
  u - 2 * Real.pi * (⌊(u + Real.pi) / (2 * Real.pi)⌋ : ℝ)

private lemma wrapAngle_mem_Ico (u : ℝ) : wrapAngle u ∈ Set.Ico (-Real.pi) Real.pi := by
  dsimp only [wrapAngle]
  have h1 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((u + Real.pi) / (2 * Real.pi)))
  have h2 := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one ((u + Real.pi) / (2 * Real.pi)))
  exact ⟨by linarith, by linarith⟩

private lemma wrapAngle_add_int_mul_two_pi (u : ℝ) (m : ℤ) :
    wrapAngle (u + 2 * Real.pi * (m : ℝ)) = wrapAngle u := by
  dsimp only [wrapAngle]
  rw [show (u + 2 * Real.pi * (m : ℝ) + Real.pi) / (2 * Real.pi) =
      (u + Real.pi) / (2 * Real.pi) + m by field_simp [Real.two_pi_pos.ne']; ring,
    Int.floor_add_intCast, Int.cast_add]
  ring

private lemma wrapAngle_eq_self_of_mem_Ico {u : ℝ} (hu : u ∈ Set.Ico (-Real.pi) Real.pi) :
    wrapAngle u = u := by
  dsimp only [wrapAngle]
  have h0 : 0 ≤ (u + Real.pi) / (2 * Real.pi) :=
    div_nonneg (by linarith [hu.1]) Real.two_pi_pos.le
  have h1 : (u + Real.pi) / (2 * Real.pi) < 1 :=
    (div_lt_one Real.two_pi_pos).mpr (by linarith [hu.2])
  have hfl : ⌊(u + Real.pi) / (2 * Real.pi)⌋ = 0 := by
    rw [Int.floor_eq_iff]; norm_num; exact ⟨h0, h1⟩
  rw [hfl]; simp

private lemma cos_wrapAngle (u : ℝ) : Real.cos (wrapAngle u) = Real.cos u := by
  dsimp only [wrapAngle]; simpa [sub_eq_add_neg, mul_comm (2 * Real.pi)] using
    (Real.cos_periodic.int_mul (-⌊(u + Real.pi) / (2 * Real.pi)⌋)) u

private lemma sin_wrapAngle (u : ℝ) : Real.sin (wrapAngle u) = Real.sin u := by
  dsimp only [wrapAngle]; simpa [sub_eq_add_neg, mul_comm (2 * Real.pi)] using
    (Real.sin_periodic.int_mul (-⌊(u + Real.pi) / (2 * Real.pi)⌋)) u

private lemma interactionH_wrapAngle (β u : ℝ) :
    interactionH β (wrapAngle u) = interactionH β u := by
  dsimp only [wrapAngle]; simpa [sub_eq_add_neg, mul_comm (2 * Real.pi)] using
    ((interactionH_periodic β).int_mul (-⌊(u + Real.pi) / (2 * Real.pi)⌋)) u

private lemma arccos_cos_eq_abs_wrapAngle (u : ℝ) :
    Real.arccos (Real.cos u) = |wrapAngle u| := by
  have hw := wrapAngle_mem_Ico u
  rw [← cos_wrapAngle u, ← Real.cos_abs,
    Real.arccos_cos (abs_nonneg _) (abs_le.mpr ⟨by linarith [hw.1], hw.2.le⟩)]

private lemma card_Iio_fin {n : ℕ} (idx : Fin n) : (Finset.Iio idx).card = (idx : ℕ) := by
  have heq : Finset.Iio idx = (Finset.range (idx : ℕ)).attach.map
      ⟨fun j ↦ ⟨j.1, (Finset.mem_range.mp j.2).trans idx.2⟩,
        fun a b h ↦ Subtype.ext (Fin.mk.inj_iff.mp h)⟩ := by
    ext k
    simp only [Finset.mem_Iio, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_range, Fin.ext_iff, Fin.lt_def]
    exact ⟨fun hk ↦ ⟨k.1, hk, rfl⟩, fun ⟨m, hm, hmk⟩ ↦ hmk ▸ hm⟩
  rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]

private lemma abs_causalAttention2DField_le {β : ℝ} {n : ℕ} {φ : Fin n → ℝ} {idx : Fin n}
    {Δ : ℝ} (hΔ : Δ ∈ Set.Icc (tauStar β) Real.pi)
    (hmin : ∀ j : Fin n, j < idx →
      Δ ≤ Metric.sphericalDist 1 (polarSphere2D (φ idx)) (polarSphere2D (φ j))) :
    |causalAttention2DField β φ idx| ≤ ((idx : ℕ) : ℝ) * interactionH β Δ := by
  rw [causalAttention2DField_eq_sum_Iio, abs_mul]
  have hZ1 : 1 ≤ causalAttention2DZ β φ idx := one_le_causalAttention2DZ β φ idx
  have hZinv : |(causalAttention2DZ β φ idx)⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hZ1))]; exact inv_le_one_of_one_le₀ hZ1
  have hs : ∑ j ∈ Finset.Iio idx, |interactionH β (φ j - φ idx)| ≤
      ∑ _j ∈ Finset.Iio idx, interactionH β Δ := Finset.sum_le_sum fun j hj ↦ by
    rw [Finset.mem_Iio] at hj
    let w : ℝ := wrapAngle (φ j - φ idx)
    have hw_mem := wrapAngle_mem_Ico (φ j - φ idx)
    have hw_abs_pi : |w| ≤ Real.pi := abs_le.mpr ⟨by linarith [hw_mem.1], hw_mem.2.le⟩
    have hw_dist : |w| =
        Metric.sphericalDist 1 (polarSphere2D (φ idx)) (polarSphere2D (φ j)) := by
      rw [Metric.sphericalDist_comm, sphericalDist_polarSphere2D_eq_arccos_cos,
        arccos_cos_eq_abs_wrapAngle]
    have hΔw : Δ ≤ |w| := hw_dist ▸ hmin j hj
    have habs_h : |interactionH β (φ j - φ idx)| = interactionH β |w| := by
      rw [← interactionH_wrapAngle β (φ j - φ idx)]
      change |interactionH β w| = interactionH β |w|
      rcases le_or_gt 0 w with hw0 | hw0
      · rw [abs_of_nonneg hw0,
          abs_of_nonneg (interactionH_nonneg_of_mem_Icc β w ⟨hw0, hw_mem.2.le⟩)]
      · have hpos_h : 0 ≤ interactionH β (-w) :=
          interactionH_nonneg_of_mem_Icc β (-w) ⟨by linarith, by linarith [hw_mem.1]⟩
        rw [abs_of_neg hw0, show interactionH β w = -interactionH β (-w) by
            rw [← interactionH_neg, neg_neg],
          abs_neg, abs_of_nonneg hpos_h]
    rw [habs_h]
    exact (strictAntiOn_interactionH_Icc_tauStar_pi β).antitoneOn hΔ
      ⟨hΔ.1.trans hΔw, hw_abs_pi⟩ hΔw
  have hsum : |∑ j ∈ Finset.Iio idx, interactionH β (φ j - φ idx)| ≤
      ((idx : ℕ) : ℝ) * interactionH β Δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (hs.trans ?_)
    rw [Finset.sum_const, card_Iio_fin, nsmul_eq_mul]
  exact (mul_le_mul hZinv hsum (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma interactionH_le_of_circle_minimizer {β Δ α γ ψ : ℝ}
    (hΔ : Δ ∈ Set.Ioo (tauStar β) Real.pi) (hw : wrapAngle (γ - α) = Δ)
    (hψ : Δ ≤ Real.arccos (Real.cos (ψ - α))) :
    interactionH β (γ - ψ) ≤ interactionH β Δ := by
  have hΔ_pos : 0 < Δ := (tauStar_mem_Ioo_zero_pi β).1.trans hΔ.1
  have hΔ_nonneg : 0 ≤ interactionH β Δ :=
    interactionH_nonneg_of_mem_Icc β Δ ⟨hΔ_pos.le, hΔ.2.le⟩
  let θ : ℝ := wrapAngle (γ - ψ)
  have hθ_mem := wrapAngle_mem_Ico (γ - ψ)
  rw [← interactionH_wrapAngle β (γ - ψ)]
  change interactionH β θ ≤ interactionH β Δ
  rcases le_or_gt θ 0 with hθ0 | hθ0
  · have hnθ : -θ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith [hθ_mem.1]⟩
    have hnonpos : interactionH β θ ≤ 0 := by
      rw [show θ = -(-θ) by ring, interactionH_neg]
      linarith [interactionH_nonneg_of_mem_Icc β (-θ) hnθ]
    exact hnonpos.trans hΔ_nonneg
  · have hdiff_abs : |Δ - θ| ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hθ_mem.2], by linarith [hΔ.2]⟩⟩
    let k₁ : ℤ := ⌊(γ - α + Real.pi) / (2 * Real.pi)⌋
    let k₂ : ℤ := ⌊(γ - ψ + Real.pi) / (2 * Real.pi)⌋
    have hrel : ψ - α = (Δ - θ) + 2 * Real.pi * ((k₁ - k₂ : ℤ) : ℝ) := by
      have h1 : γ - α - 2 * Real.pi * (k₁ : ℝ) = Δ := hw
      have h2 : γ - ψ - 2 * Real.pi * (k₂ : ℝ) = θ := rfl
      push_cast; linarith
    have harc : Real.arccos (Real.cos (ψ - α)) = |Δ - θ| := by
      rw [hrel, mul_comm (2 * Real.pi), (Real.cos_periodic.int_mul (k₁ - k₂)) (Δ - θ),
        ← Real.cos_abs, Real.arccos_cos hdiff_abs.1 hdiff_abs.2]
    rw [harc] at hψ
    have hΔθ : Δ ≤ θ := by
      rcases le_or_gt 0 (Δ - θ) with hge | hlt
      · rw [abs_of_nonneg hge] at hψ; linarith
      · rw [abs_of_neg hlt] at hψ; linarith
    exact (strictAntiOn_interactionH_Icc_tauStar_pi β).antitoneOn
      ⟨hΔ.1.le, hΔ.2.le⟩ ⟨hΔ.1.le.trans hΔθ, hθ_mem.2.le⟩ hΔθ

private lemma neg_causalAttention2DField_minimizer_le {β Δ : ℝ} {n : ℕ} {ψ : Fin n → ℝ}
    {idx r : Fin n} (hr : r < idx) (hΔ : Δ ∈ Set.Ioo (tauStar β) Real.pi)
    (hw : wrapAngle (ψ r - ψ idx) = Δ)
    (hmin : ∀ j : Fin n, j < idx → Δ ≤ Real.arccos (Real.cos (ψ j - ψ idx))) :
    -causalAttention2DField β ψ r ≤ ((idx : ℕ) : ℝ) * interactionH β Δ := by
  have hΔ_pos : 0 < Δ := (tauStar_mem_Ioo_zero_pi β).1.trans hΔ.1
  have hΔ_nonneg : 0 ≤ interactionH β Δ :=
    interactionH_nonneg_of_mem_Icc β Δ ⟨hΔ_pos.le, hΔ.2.le⟩
  have hZr1 : 1 ≤ causalAttention2DZ β ψ r := one_le_causalAttention2DZ β ψ r
  have hr_le_idx : ((r : ℕ) : ℝ) ≤ ((idx : ℕ) : ℝ) := Nat.cast_le.mpr hr.le
  rw [causalAttention2DField_eq_sum_Iio, ← mul_neg, ← Finset.sum_neg_distrib]
  have hsum_le : (∑ j ∈ Finset.Iio r, -interactionH β (ψ j - ψ r)) ≤
      ((r : ℕ) : ℝ) * interactionH β Δ := by
    rw [show (∑ j ∈ Finset.Iio r, -interactionH β (ψ j - ψ r)) =
        ∑ j ∈ Finset.Iio r, interactionH β (ψ r - ψ j) from Finset.sum_congr rfl fun j _ ↦ by
      rw [← interactionH_neg, neg_sub]]
    refine (Finset.sum_le_sum fun j hj ↦
      interactionH_le_of_circle_minimizer hΔ hw (hmin j ((Finset.mem_Iio.mp hj).trans hr))).trans ?_
    rw [Finset.sum_const, card_Iio_fin, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (zero_le_one.trans hZr1))).trans
    ((mul_le_mul (inv_le_one_of_one_le₀ hZr1)
      (mul_le_mul_of_nonneg_right hr_le_idx hΔ_nonneg) (by positivity) zero_le_one).trans_eq
      (one_mul _))

private lemma causalAttention2DField_neg {β : ℝ} {n : ℕ} (ψ : Fin n → ℝ) (k : Fin n) :
    causalAttention2DField β (-ψ) k = -causalAttention2DField β ψ k := by
  have hZ : causalAttention2DZ β (-ψ) k = causalAttention2DZ β ψ k :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [Pi.neg_apply, show -ψ k - -ψ j = -(ψ k - ψ j) by ring, Real.cos_neg]
  rw [causalAttention2DField_def, causalAttention2DField_def, hZ, ← mul_neg,
    ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.neg_apply, show -ψ j - -ψ k = -(ψ j - ψ k) by ring, interactionH_neg]

private lemma hasDerivAt_sphericalDist_minimizer {β : ℝ} {n : ℕ} {φ : ℝ → Fin n → ℝ}
    (hφ : ∀ (t : ℝ) (k : Fin n),
      HasDerivAt (fun s : ℝ ↦ φ s k) (causalAttention2DField β (φ t) k) t)
    {idx r : Fin n} (hr : r < idx) {t : ℝ}
    (hΔ : Metric.sphericalDist 1 (polarSphere2D (φ t idx)) (polarSphere2D (φ t r)) ∈
      Set.Ioo (tauStar β) Real.pi)
    (hmin : ∀ j : Fin n, j < idx →
      Metric.sphericalDist 1 (polarSphere2D (φ t idx)) (polarSphere2D (φ t r)) ≤
        Metric.sphericalDist 1 (polarSphere2D (φ t idx)) (polarSphere2D (φ t j))) :
    ∃ df : ℝ,
      HasDerivAt (fun s : ℝ ↦
        Metric.sphericalDist 1 (polarSphere2D (φ s idx)) (polarSphere2D (φ s r))) df t ∧
      -2 * ((idx : ℕ) : ℝ) *
        interactionH β (Metric.sphericalDist 1 (polarSphere2D (φ t idx)) (polarSphere2D (φ t r))) ≤
        df := by
  set Δ : ℝ := Metric.sphericalDist 1 (polarSphere2D (φ t idx)) (polarSphere2D (φ t r))
  have hΔ_pos : 0 < Δ := (tauStar_mem_Ioo_zero_pi β).1.trans hΔ.1
  let w : ℝ := wrapAngle (φ t r - φ t idx)
  have hw_abs : |w| = Δ := by
    dsimp only [w, Δ]
    rw [Metric.sphericalDist_comm, sphericalDist_polarSphere2D_eq_arccos_cos,
      arccos_cos_eq_abs_wrapAngle]
  have hcos_eq : Real.cos (φ t r - φ t idx) = Real.cos Δ := by
    rw [← cos_wrapAngle (φ t r - φ t idx), ← Real.cos_abs, hw_abs]
  have hsin_pos : 0 < Real.sin Δ := Real.sin_pos_of_mem_Ioo ⟨hΔ_pos, hΔ.2⟩
  have hcos_lt1 : Real.cos (φ t r - φ t idx) < 1 := by
    rw [hcos_eq, ← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hΔ_pos.le, hΔ.2.le⟩ hΔ_pos
  have hcos_gt_neg1 : -1 < Real.cos (φ t r - φ t idx) := by
    rw [hcos_eq, ← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨hΔ_pos.le, hΔ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hΔ.2
  have hd_cos : HasDerivAt (fun s : ℝ ↦ Real.cos (φ s r - φ s idx))
      (-Real.sin (φ t r - φ t idx) *
        (causalAttention2DField β (φ t) r - causalAttention2DField β (φ t) idx)) t :=
    ((hφ t r).sub (hφ t idx)).cos
  have hd_arc : HasDerivAt (fun s : ℝ ↦ Real.arccos (Real.cos (φ s r - φ s idx)))
      (-(1 / √(1 - Real.cos (φ t r - φ t idx) ^ 2)) *
        (-Real.sin (φ t r - φ t idx) *
          (causalAttention2DField β (φ t) r - causalAttention2DField β (φ t) idx))) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_arccos hcos_gt_neg1.ne' hcos_lt1.ne).comp t hd_cos
  have hfeq : (fun s : ℝ ↦
      Metric.sphericalDist 1 (polarSphere2D (φ s idx)) (polarSphere2D (φ s r))) =
      fun s : ℝ ↦ Real.arccos (Real.cos (φ s r - φ s idx)) := by
    funext s; rw [Metric.sphericalDist_comm, sphericalDist_polarSphere2D_eq_arccos_cos]
  rw [← hfeq] at hd_arc
  have hsqrt : √(1 - Real.cos (φ t r - φ t idx) ^ 2) = Real.sin Δ := by
    rw [hcos_eq, show 1 - Real.cos Δ ^ 2 = Real.sin Δ ^ 2 by linarith [Real.cos_sq_add_sin_sq Δ],
      Real.sqrt_sq hsin_pos.le]
  have hd_idx_abs : |causalAttention2DField β (φ t) idx| ≤ ((idx : ℕ) : ℝ) * interactionH β Δ :=
    abs_causalAttention2DField_le ⟨hΔ.1.le, hΔ.2.le⟩ hmin
  have hmin_arc : ∀ j : Fin n, j < idx → Δ ≤ Real.arccos (Real.cos (φ t j - φ t idx)) :=
    fun j hj ↦ by
      have hm := hmin j hj
      rwa [Metric.sphericalDist_comm 1 (polarSphere2D (φ t idx)) (polarSphere2D (φ t j)),
        sphericalDist_polarSphere2D_eq_arccos_cos] at hm
  rcases le_or_gt 0 w with hw0 | hw0
  · have hw_eq : w = Δ := by rwa [abs_of_nonneg hw0] at hw_abs
    have hsin_eq : Real.sin (φ t r - φ t idx) = Real.sin Δ := by
      rw [← sin_wrapAngle (φ t r - φ t idx)]; exact congr_arg Real.sin hw_eq
    refine ⟨causalAttention2DField β (φ t) r - causalAttention2DField β (φ t) idx,
      hd_arc.congr_deriv (by rw [hsqrt, hsin_eq]; field_simp [hsin_pos.ne']), ?_⟩
    linarith [neg_causalAttention2DField_minimizer_le hr hΔ hw_eq hmin_arc,
      (abs_le.mp hd_idx_abs).2]
  · have hw_eq : w = -Δ := by rw [abs_of_neg hw0] at hw_abs; linarith
    have hsin_eq : Real.sin (φ t r - φ t idx) = -Real.sin Δ := by
      rw [← sin_wrapAngle (φ t r - φ t idx), show wrapAngle (φ t r - φ t idx) = -Δ from hw_eq,
        Real.sin_neg]
    have hw_neg : wrapAngle ((-φ t) r - (-φ t) idx) = Δ := by
      let k₀ : ℤ := ⌊(φ t r - φ t idx + Real.pi) / (2 * Real.pi)⌋
      have h1 : φ t r - φ t idx - 2 * Real.pi * (k₀ : ℝ) = -Δ := hw_eq
      have h2 : (-φ t) r - (-φ t) idx = Δ + 2 * Real.pi * ((-k₀ : ℤ) : ℝ) := by
        simp only [Pi.neg_apply]; push_cast; linarith
      rw [h2, wrapAngle_add_int_mul_two_pi,
        wrapAngle_eq_self_of_mem_Ico ⟨by linarith [Real.pi_pos], hΔ.2⟩]
    have hmin_neg : ∀ j : Fin n, j < idx →
        Δ ≤ Real.arccos (Real.cos ((-φ t) j - (-φ t) idx)) := fun j hj ↦ by
      simpa only [Pi.neg_apply, show -φ t j - -φ t idx = -(φ t j - φ t idx) by ring,
        Real.cos_neg] using hmin_arc j hj
    have hr_bd : causalAttention2DField β (φ t) r ≤ ((idx : ℕ) : ℝ) * interactionH β Δ := by
      have h := neg_causalAttention2DField_minimizer_le hr hΔ hw_neg hmin_neg
      rwa [causalAttention2DField_neg, neg_neg] at h
    refine ⟨causalAttention2DField β (φ t) idx - causalAttention2DField β (φ t) r,
      hd_arc.congr_deriv (by rw [hsqrt, hsin_eq]; field_simp [hsin_pos.ne']; ring), ?_⟩
    linarith [(abs_le.mp hd_idx_abs).1]

private lemma finset_inf_sub_le_of_deriv_ge {ι : Type*} {I : Finset ι} (hne : I.Nonempty)
    {f : ι → ℝ → ℝ} (hf_cont : ∀ i ∈ I, Continuous (f i)) {t₀ t₁ M : ℝ} (ht : t₀ < t₁)
    (hderiv : ∀ t ∈ Set.Ico t₀ t₁, ∀ i ∈ I, f i t = I.inf' hne (fun j ↦ f j t) →
      ∃ df : ℝ, HasDerivAt (f i) df t ∧ -M ≤ df) :
    ∀ η : ℝ, 0 < η →
      I.inf' hne (fun j ↦ f j t₀) - I.inf' hne (fun j ↦ f j t₁) ≤ (M + η) * (t₁ - t₀) := by
  intro η hη
  let Δ : ℝ → ℝ := fun t ↦ I.inf' hne (fun j ↦ f j t)
  let g : ℝ → ℝ := fun t ↦ Δ t + (M + η) * (t - t₀)
  have hg_cont : Continuous g := (Continuous.finset_inf'_apply hne hf_cont).add
    (continuous_const.mul (continuous_id.sub continuous_const))
  obtain ⟨tStar, htStar_mem, htStar_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le) hg_cont.continuousOn
  have htStar_eq : tStar = t₁ := by
    by_contra hne_t1
    have htStar_lt : tStar < t₁ := lt_of_le_of_ne htStar_mem.2 hne_t1
    have hev_all : ∀ i ∈ I, ∀ᶠ s : ℝ in 𝓝[>] tStar,
        g tStar < f i s + (M + η) * (s - t₀) := fun i hi ↦ by
      rcases (Finset.inf'_le (fun j ↦ f j tStar) hi).eq_or_lt with heq | hlt
      · obtain ⟨df, hdf, hMdf⟩ := hderiv tStar ⟨htStar_mem.1, htStar_lt⟩ i hi heq.symm
        let hi_fn : ℝ → ℝ := fun s ↦ f i s + (M + η) * (s - t₀)
        have hhd : HasDerivAt hi_fn (df + (M + η)) tStar :=
          hdf.add (by simpa using ((hasDerivAt_id tStar).sub_const t₀).const_mul (M + η))
        have hev_pos : ∀ᶠ s : ℝ in 𝓝[>] tStar, 0 < slope hi_fn tStar s :=
          ((hasDerivAt_iff_tendsto_slope.mp hhd).mono_left (nhdsGT_le_nhdsNE tStar)).eventually
            (Ioi_mem_nhds (by linarith))
        filter_upwards [hev_pos, self_mem_nhdsWithin] with s hs_slope hs_gt
        rw [mem_Ioi] at hs_gt; rw [slope_def_field] at hs_slope
        have hgt := sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hs_gt)).mp hs_slope)
        dsimp only [hi_fn] at hgt
        dsimp only [g, Δ]; linarith
      · have hgt0 : g tStar < f i tStar + (M + η) * (tStar - t₀) := by dsimp only [g]; linarith
        exact ((((hf_cont i hi).add (continuous_const.mul
          (continuous_id.sub continuous_const))).tendsto tStar).eventually
            (Ioi_mem_nhds hgt0)).filter_mono nhdsWithin_le_nhds
    have hev_fin : ∀ᶠ s : ℝ in 𝓝[>] tStar,
        s ∈ Set.Ioo tStar t₁ ∧ ∀ i ∈ I, g tStar < f i s + (M + η) * (s - t₀) := by
      filter_upwards [Ioo_mem_nhdsGT htStar_lt, (eventually_all_finset I).mpr hev_all] with s
        hs1 hs2
      exact ⟨hs1, hs2⟩
    obtain ⟨s, hs_oo, hs_all⟩ := hev_fin.exists
    obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun j ↦ f j s)
    have hgt_g : g tStar < g s := by dsimp only [g, Δ]; rw [hi₀_eq]; exact hs_all i₀ hi₀
    exact lt_irrefl _ (hgt_g.trans_le (htStar_max ⟨htStar_mem.1.trans hs_oo.1.le, hs_oo.2.le⟩))
  have hle_max : g t₀ ≤ g tStar := htStar_max ⟨le_rfl, ht.le⟩
  rw [htStar_eq] at hle_max; dsimp only [g, Δ] at hle_max; linarith

/-- **Strong Rényi center metastability in geodesic distance (`Lemma \ref{lemma:meta}`)**:
for $d = 2$ and $Q = K = V = I_2$, if token `idx` initially lies at spherical geodesic distance
strictly exceeding $c (1 + 2\varepsilon) \beta^{-1/2}$ from all preceding tokens $i < \mathrm{idx}$,
with $c > \beta^{1/2} \tau_\beta^*$ and
$T (\mathrm{idx} + 1) h(c \beta^{-1/2}) < \varepsilon c \beta^{-1/2}$, then both its spherical
geodesic displacement and its Euclidean chordal displacement on $[0, T]$ are strictly less than
$\varepsilon c \beta^{-1/2}$. -/
theorem lemma_meta_sphericalDist {n : ℕ} {β c ε T : ℝ}
    (hβ : 0 < β) (hc : 0 < c) (hε : 0 < ε)
    {x : ℝ → Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hx : IsCausalAttentionSolution β 1 1 1 x) (idx : Fin n)
    (hsep : ∀ i : Fin n, i < idx →
      c * (1 + 2 * ε) * β ^ (-(1 / 2 : ℝ)) < Metric.sphericalDist 1 (x 0 idx) (x 0 i))
    (hc_tau :
      β ^ (1 / 2 : ℝ) * Real.arccos ((-1 + Real.sqrt (4 * β ^ 2 + 1)) / (2 * β)) < c)
    (htime :
      T * (((idx : ℕ) + 1 : ℝ)) * interactionH β (c * β ^ (-(1 / 2 : ℝ))) <
        ε * c * β ^ (-(1 / 2 : ℝ))) :
    ∀ t ∈ Set.Icc 0 T,
      Metric.sphericalDist 1 (x t idx) (x 0 idx) < ε * c * β ^ (-(1 / 2 : ℝ)) ∧
        ‖(x t idx : EuclideanSpace ℝ (Fin 2)) - (x 0 idx : EuclideanSpace ℝ (Fin 2))‖ <
          ε * c * β ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨φ, hφ_eq, hφ_deriv⟩ := exists_polar_lift_of_isCausalAttentionSolution β hx
  have hrpow_pos : 0 < β ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hβ _
  have hrpow_mul : β ^ (-(1 / 2 : ℝ)) * β ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hβ, neg_add_cancel, Real.rpow_zero]
  set δ₀ : ℝ := c * β ^ (-(1 / 2 : ℝ))
  have hεδ₀_pos : 0 < ε * c * β ^ (-(1 / 2 : ℝ)) := mul_pos (mul_pos hε hc) hrpow_pos
  have htau_lt_δ₀ : tauStar β < δ₀ := by
    rw [← tauStar_def] at hc_tau
    calc
      tauStar β = tauStar β * (β ^ (-(1 / 2 : ℝ)) * β ^ (1 / 2 : ℝ)) := by rw [hrpow_mul, mul_one]
      _ = (β ^ (1 / 2 : ℝ) * tauStar β) * β ^ (-(1 / 2 : ℝ)) := by ring
      _ < δ₀ := mul_lt_mul_of_pos_right hc_tau hrpow_pos
  intro t ht
  suffices hgeo : Metric.sphericalDist 1 (x t idx) (x 0 idx) < ε * c * β ^ (-(1 / 2 : ℝ)) from
    ⟨hgeo, (norm_sub_le_sphericalDist_one (x t idx) (x 0 idx)).trans_lt hgeo⟩
  rcases Nat.eq_zero_or_pos (idx : ℕ) with hidx0 | hidx_pos
  · have hderiv0 : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ φ u idx) 0 s := fun s ↦ by
      have hd := hφ_deriv s idx
      have hemp : Finset.Iio idx = ∅ := by ext j; simp [Fin.lt_def, hidx0]
      rwa [causalAttention2DField_eq_sum_Iio, hemp, Finset.sum_empty, mul_zero] at hd
    have hconst : φ t idx = φ 0 idx :=
      is_const_of_deriv_eq_zero (fun s ↦ (hderiv0 s).differentiableAt)
        (fun s ↦ (hderiv0 s).deriv) t 0
    rw [← hφ_eq t idx, ← hφ_eq 0 idx, hconst, Metric.sphericalDist_self zero_le_one]
    exact hεδ₀_pos
  · let i₀ : Fin n := ⟨0, hidx_pos.trans idx.2⟩
    have hi₀_lt : i₀ < idx := hidx_pos
    let I : Finset (Fin n) := Finset.Iio idx
    have hIne : I.Nonempty := ⟨i₀, Finset.mem_Iio.mpr hi₀_lt⟩
    let f : Fin n → ℝ → ℝ := fun i s ↦
      Metric.sphericalDist 1 (polarSphere2D (φ s idx)) (polarSphere2D (φ s i))
    have hf_eq_x : ∀ (i : Fin n) (s : ℝ), f i s = Metric.sphericalDist 1 (x s idx) (x s i) :=
      fun i s ↦ by dsimp only [f]; rw [hφ_eq s idx, hφ_eq s i]
    have hφ_cont : ∀ k : Fin n, Continuous (fun s : ℝ ↦ φ s k) :=
      fun k ↦ Differentiable.continuous fun s ↦ (hφ_deriv s k).differentiableAt
    have hf_cont : ∀ i ∈ I, Continuous (f i) := fun i _ ↦ by
      rw [show f i = fun s ↦ Real.arccos (Real.cos (φ s idx - φ s i)) from
        funext fun s ↦ sphericalDist_polarSphere2D_eq_arccos_cos (φ s idx) (φ s i)]
      exact Real.continuous_arccos.comp (Real.continuous_cos.comp ((hφ_cont idx).sub (hφ_cont i)))
    let Δ : ℝ → ℝ := fun s ↦ I.inf' hIne (fun i ↦ f i s)
    have hΔ_cont : Continuous Δ := Continuous.finset_inf'_apply hIne hf_cont
    have hΔ_le_pi : ∀ s : ℝ, Δ s ≤ Real.pi := fun s ↦
      (Finset.inf'_le (fun i ↦ f i s) (Finset.mem_Iio.mpr hi₀_lt)).trans
        (by simpa only [f, one_mul] using Metric.sphericalDist_le_mul_pi zero_le_one _ _)
    have hΔ0_gt : c * (1 + 2 * ε) * β ^ (-(1 / 2 : ℝ)) < Δ 0 :=
      (Finset.lt_inf'_iff hIne).mpr fun i hi ↦ hf_eq_x i 0 ▸ hsep i (Finset.mem_Iio.mp hi)
    have hδ₀_lt_sep : δ₀ < c * (1 + 2 * ε) * β ^ (-(1 / 2 : ℝ)) := by
      dsimp only [δ₀]; nlinarith [mul_pos hc hrpow_pos]
    have hδ₀_lt_pi : δ₀ < Real.pi := (hδ₀_lt_sep.trans hΔ0_gt).trans_le (hΔ_le_pi 0)
    have hhδ₀_pos : 0 < interactionH β δ₀ :=
      interactionH_pos_of_mem_Ioo β δ₀ ⟨(tauStar_mem_Ioo hβ).1.trans htau_lt_δ₀, hδ₀_lt_pi⟩
    have hΔ_gt_on : ∀ s ∈ Set.Icc 0 T, δ₀ < Δ s := by
      by_contra hnot; push Not at hnot
      obtain ⟨s_bad, hs_bad_mem, hs_bad_le⟩ := hnot
      let S₁ : Set ℝ := {s ∈ Set.Icc 0 T | Δ s ≤ δ₀}
      have hS₁_bdd : BddBelow S₁ := ⟨0, fun _ hs ↦ hs.1.1⟩
      let t₁ : ℝ := sInf S₁
      have ht₁_mem : t₁ ∈ S₁ :=
        (isClosed_Icc.inter (isClosed_le hΔ_cont continuous_const)).csInf_mem
          ⟨s_bad, hs_bad_mem, hs_bad_le⟩ hS₁_bdd
      have h0_lt_t₁ : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0eq ↦ by
        have h0S : (0 : ℝ) ∈ S₁ := h0eq ▸ ht₁_mem
        linarith [hδ₀_lt_sep.trans hΔ0_gt, h0S.2]
      have hΔ_ge_before : ∀ s ∈ Set.Ico 0 t₁, δ₀ < Δ s := fun s hs ↦ by
        by_contra hle; push Not at hle
        exact not_lt_of_ge (csInf_le hS₁_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hle⟩) hs.2
      have hΔ_t₁ : Δ t₁ = δ₀ := by
        have htend : Tendsto Δ (𝓝[<] t₁) (𝓝 (Δ t₁)) :=
          (hΔ_cont.tendsto t₁).mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ s : ℝ in 𝓝[<] t₁, δ₀ ≤ Δ s := by
          filter_upwards [Ioo_mem_nhdsLT h0_lt_t₁] with s hs
          exact (hΔ_ge_before s ⟨hs.1.le, hs.2⟩).le
        have : (𝓝[<] t₁).NeBot := nhdsLT_neBot t₁
        exact le_antisymm ht₁_mem.2 (ge_of_tendsto htend hev)
      let B : ℝ := (c * (1 + 2 * ε) * β ^ (-(1 / 2 : ℝ)) + Δ 0) / 2
      have hB_gt : c * (1 + 2 * ε) * β ^ (-(1 / 2 : ℝ)) < B := by dsimp only [B]; linarith
      have hB_lt_Δ0 : B < Δ 0 := by dsimp only [B]; linarith
      have hB_lt_pi : B < Real.pi := hB_lt_Δ0.trans_le (hΔ_le_pi 0)
      let S₀ : Set ℝ := {s ∈ Set.Icc 0 t₁ | B ≤ Δ s}
      have hS₀_bdd : BddAbove S₀ := ⟨t₁, fun _ hs ↦ hs.1.2⟩
      let t₀ : ℝ := sSup S₀
      have ht₀_mem : t₀ ∈ S₀ :=
        (isClosed_Icc.inter (isClosed_le continuous_const hΔ_cont)).csSup_mem
          ⟨0, ⟨le_rfl, h0_lt_t₁.le⟩, hB_lt_Δ0.le⟩ hS₀_bdd
      have ht₀_lt_t₁ : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.1.2 fun heq1 ↦ by
        have ht₁S₀ : t₁ ∈ S₀ := heq1 ▸ ht₀_mem
        linarith [ht₁S₀.2, hΔ_t₁, hδ₀_lt_sep.trans hB_gt]
      have hΔ_lt_after : ∀ s ∈ Set.Ioc t₀ t₁, Δ s < B := fun s hs ↦ by
        by_contra hge; push Not at hge
        exact not_lt_of_ge (le_csSup hS₀_bdd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, hge⟩) hs.1
      have hΔ_t₀ : Δ t₀ = B := by
        have htend : Tendsto Δ (𝓝[>] t₀) (𝓝 (Δ t₀)) :=
          (hΔ_cont.tendsto t₀).mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ s : ℝ in 𝓝[>] t₀, Δ s ≤ B := by
          filter_upwards [Ioo_mem_nhdsGT ht₀_lt_t₁] with s hs
          exact (hΔ_lt_after s ⟨hs.1, hs.2.le⟩).le
        have : (𝓝[>] t₀).NeBot := nhdsGT_neBot t₀
        exact le_antisymm (le_of_tendsto htend hev) ht₀_mem.2
      let M : ℝ := 2 * ((idx : ℕ) : ℝ) * interactionH β δ₀
      have hderiv_on : ∀ s ∈ Set.Ico t₀ t₁, ∀ i ∈ I,
          f i s = Δ s → ∃ df : ℝ, HasDerivAt (f i) df s ∧ -M ≤ df := by
        intro s hs i hi hfi_eq
        have hs_gt_δ₀ : δ₀ < Δ s := hΔ_ge_before s ⟨ht₀_mem.1.1.trans hs.1, hs.2⟩
        have hs_le_B : Δ s ≤ B := by
          rcases hs.1.eq_or_lt with rfl | hs_gt
          · exact hΔ_t₀.le
          · exact (hΔ_lt_after s ⟨hs_gt, hs.2.le⟩).le
        have hΔs_ioo : f i s ∈ Set.Ioo (tauStar β) Real.pi := by
          rw [hfi_eq]; exact ⟨htau_lt_δ₀.trans hs_gt_δ₀, hs_le_B.trans_lt hB_lt_pi⟩
        have hmin_s : ∀ j : Fin n, j < idx → f i s ≤ f j s := fun j hj ↦ by
          rw [hfi_eq]; exact Finset.inf'_le (fun k ↦ f k s) (Finset.mem_Iio.mpr hj)
        obtain ⟨df, hdf, hdf_ge⟩ :=
          hasDerivAt_sphericalDist_minimizer hφ_deriv (Finset.mem_Iio.mp hi) hΔs_ioo hmin_s
        have hh_le : interactionH β (f i s) ≤ interactionH β δ₀ :=
          (strictAntiOn_interactionH_Icc_tauStar_pi β).antitoneOn
            ⟨htau_lt_δ₀.le, hδ₀_lt_pi.le⟩ ⟨hΔs_ioo.1.le, hΔs_ioo.2.le⟩
            (hfi_eq.symm ▸ hs_gt_δ₀.le)
        refine ⟨df, hdf, (?_ : -M ≤ -2 * ((idx : ℕ) : ℝ) * interactionH β (f i s)).trans hdf_ge⟩
        dsimp only [M]; nlinarith [Nat.cast_nonneg (α := ℝ) (idx : ℕ)]
      have hMdt_lt : M * (t₁ - t₀) < B - δ₀ := by
        have hp1 : ((idx : ℕ) : ℝ) * (t₁ - t₀) ≤ (((idx : ℕ) + 1 : ℝ)) * T :=
          mul_le_mul (by linarith) (by linarith [ht₀_mem.1.1, ht₁_mem.1.2])
            (sub_pos.mpr ht₀_lt_t₁).le (by positivity)
        have h1 : M * (t₁ - t₀) ≤ 2 * (T * (((idx : ℕ) + 1 : ℝ)) * interactionH β δ₀) := by
          dsimp only [M]
          calc
            2 * ((idx : ℕ) : ℝ) * interactionH β δ₀ * (t₁ - t₀)
                = (2 * interactionH β δ₀) * (((idx : ℕ) : ℝ) * (t₁ - t₀)) := by ring
            _ ≤ (2 * interactionH β δ₀) * ((((idx : ℕ) + 1 : ℝ)) * T) :=
              mul_le_mul_of_nonneg_left hp1 (by positivity)
            _ = 2 * (T * (((idx : ℕ) + 1 : ℝ)) * interactionH β δ₀) := by ring
        linarith [htime, show 2 * (ε * c * β ^ (-(1 / 2 : ℝ))) < B - δ₀ by
          dsimp only [δ₀]; linarith [hB_gt]]
      let η : ℝ := ((B - δ₀) - M * (t₁ - t₀)) / (2 * (t₁ - t₀))
      have hbd := finset_inf_sub_le_of_deriv_ge hIne hf_cont ht₀_lt_t₁ hderiv_on η
        (div_pos (sub_pos.mpr hMdt_lt) (by linarith))
      change Δ t₀ - Δ t₁ ≤ (M + η) * (t₁ - t₀) at hbd
      rw [hΔ_t₀, hΔ_t₁] at hbd
      have hcalc : (M + η) * (t₁ - t₀) = (M * (t₁ - t₀) + (B - δ₀)) / 2 := by
        dsimp only [η]; field_simp [(sub_pos.mpr ht₀_lt_t₁).ne']; ring
      linarith
    have hspeed : ∀ s ∈ Set.Icc 0 t,
        ‖causalAttention2DField β (φ s) idx‖ ≤ ((idx : ℕ) : ℝ) * interactionH β δ₀ := by
      intro s hs; rw [Real.norm_eq_abs]
      have hΔs_gt : δ₀ < Δ s := hΔ_gt_on s ⟨hs.1, hs.2.trans ht.2⟩
      have habs := abs_causalAttention2DField_le ⟨(htau_lt_δ₀.trans hΔs_gt).le, hΔ_le_pi s⟩
        fun j hj ↦ Finset.inf'_le (fun k ↦ f k s) (Finset.mem_Iio.mpr hj)
      have hh_le : interactionH β (Δ s) ≤ interactionH β δ₀ :=
        (strictAntiOn_interactionH_Icc_tauStar_pi β).antitoneOn
          ⟨htau_lt_δ₀.le, hδ₀_lt_pi.le⟩ ⟨(htau_lt_δ₀.trans hΔs_gt).le, hΔ_le_pi s⟩ hΔs_gt.le
      exact habs.trans (mul_le_mul_of_nonneg_left hh_le (Nat.cast_nonneg _))
    have hmvt : ‖φ t idx - φ 0 idx‖ ≤ (((idx : ℕ) : ℝ) * interactionH β δ₀) * ‖t - 0‖ :=
      (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ ↦ (hφ_deriv s idx).hasDerivWithinAt) hspeed ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
    rw [Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg ht.1] at hmvt
    have hstrict : (((idx : ℕ) : ℝ) * interactionH β δ₀) * t < ε * c * β ^ (-(1 / 2 : ℝ)) := by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · simpa using hεδ₀_pos
      · have h1 : (((idx : ℕ) : ℝ) * interactionH β δ₀) * t <
            ((((idx : ℕ) + 1 : ℝ)) * interactionH β δ₀) * t :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hhδ₀_pos) ht_pos
        have h2 : ((((idx : ℕ) + 1 : ℝ)) * interactionH β δ₀) * t ≤
            T * (((idx : ℕ) + 1 : ℝ)) * interactionH β δ₀ := by
          rw [show ((((idx : ℕ) + 1 : ℝ)) * interactionH β δ₀) * t =
            t * (((idx : ℕ) + 1 : ℝ)) * interactionH β δ₀ by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ht.2 (by positivity)) hhδ₀_pos.le
        exact (h1.trans_le h2).trans htime
    calc
      Metric.sphericalDist 1 (x t idx) (x 0 idx)
          = Metric.sphericalDist 1 (polarSphere2D (φ t idx)) (polarSphere2D (φ 0 idx)) := by
        rw [hφ_eq t idx, hφ_eq 0 idx]
      _ ≤ |φ t idx - φ 0 idx| := sphericalDist_polarSphere2D_le_abs_sub _ _
      _ ≤ (((idx : ℕ) : ℝ) * interactionH β δ₀) * t := hmvt
      _ < ε * c * β ^ (-(1 / 2 : ℝ)) := hstrict

/-- **Strong Rényi center metastability in Euclidean chordal norm (`Lemma \ref{lemma:meta}`)**:
for $d = 2$ and $Q = K = V = I_2$, if token `idx` satisfies the literal chordal separation
`\eqref{eq:renyi}` against all $i < \mathrm{idx}$, together with `\eqref{eq:c}` and
`\eqref{eq:time_bd}`, then its Euclidean displacement (and spherical geodesic displacement) on
$[0, T]$ is strictly less than $\varepsilon c \beta^{-1/2}$. -/
theorem lemma_meta {n : ℕ} {β c ε T : ℝ}
    (hβ : 0 < β) (hc : 0 < c) (hε : 0 < ε)
    {x : ℝ → Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hx : IsCausalAttentionSolution β 1 1 1 x) (idx : Fin n)
    (hsep : ∀ i : Fin n, i < idx →
      c * (1 + 2 * ε) * β ^ (-(1 / 2 : ℝ)) <
        ‖(x 0 idx : EuclideanSpace ℝ (Fin 2)) - (x 0 i : EuclideanSpace ℝ (Fin 2))‖)
    (hc_tau :
      β ^ (1 / 2 : ℝ) * Real.arccos ((-1 + Real.sqrt (4 * β ^ 2 + 1)) / (2 * β)) < c)
    (htime :
      T * (((idx : ℕ) + 1 : ℝ)) * interactionH β (c * β ^ (-(1 / 2 : ℝ))) <
        ε * c * β ^ (-(1 / 2 : ℝ))) :
    ∀ t ∈ Set.Icc 0 T,
      ‖(x t idx : EuclideanSpace ℝ (Fin 2)) - (x 0 idx : EuclideanSpace ℝ (Fin 2))‖ <
        ε * c * β ^ (-(1 / 2 : ℝ)) ∧
      Metric.sphericalDist 1 (x t idx) (x 0 idx) < ε * c * β ^ (-(1 / 2 : ℝ)) := by
  have hsep_geo : ∀ i : Fin n, i < idx →
      c * (1 + 2 * ε) * β ^ (-(1 / 2 : ℝ)) < Metric.sphericalDist 1 (x 0 idx) (x 0 i) :=
    fun i hi ↦ (hsep i hi).trans_le (norm_sub_le_sphericalDist_one (x 0 idx) (x 0 i))
  intro t ht
  exact (lemma_meta_sphericalDist hβ hc hε hx idx hsep_geo hc_tau htime t ht).symm

/-- Subsequence formulation of `Lemma \ref{lemma:meta}` for $x_{s_1}, \ldots, x_{s_m}$. -/
theorem lemma_meta_subseq {m n : ℕ} {β c ε : ℝ} {T : Fin m → ℝ}
    (hβ : 0 < β) (hc : 0 < c) (hε : 0 < ε)
    {x : ℝ → Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hx : IsCausalAttentionSolution β 1 1 1 x) (s : Fin m → Fin n)
    (hsep : ∀ (j : Fin m) (i : Fin n), i < s j →
      c * (1 + 2 * ε) * β ^ (-(1 / 2 : ℝ)) <
        ‖(x 0 (s j) : EuclideanSpace ℝ (Fin 2)) - (x 0 i : EuclideanSpace ℝ (Fin 2))‖)
    (hc_tau :
      β ^ (1 / 2 : ℝ) * Real.arccos ((-1 + Real.sqrt (4 * β ^ 2 + 1)) / (2 * β)) < c)
    (htime : ∀ j : Fin m,
      T j * (((s j : ℕ) + 1 : ℝ)) * interactionH β (c * β ^ (-(1 / 2 : ℝ))) <
        ε * c * β ^ (-(1 / 2 : ℝ))) :
    ∀ (j : Fin m), ∀ t ∈ Set.Icc 0 (T j),
      ‖(x t (s j) : EuclideanSpace ℝ (Fin 2)) - (x 0 (s j) : EuclideanSpace ℝ (Fin 2))‖ <
        ε * c * β ^ (-(1 / 2 : ℝ)) := fun j t ht ↦
  (lemma_meta hβ hc hε hx (s j) (hsep j) hc_tau (htime j) t ht).1

/-- **Remark after `Lemma \ref{lemma:meta}` (item 1)**: for $\beta > 1$, $c > 1$ suffices for
`\eqref{eq:c}`. -/
theorem remark_meta_c_of_one_lt {β c : ℝ} (hβ : 1 < β) (hc : 1 < c) :
    β ^ (1 / 2 : ℝ) * Real.arccos ((-1 + Real.sqrt (4 * β ^ 2 + 1)) / (2 * β)) < c := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have htau : tauStar β < β ^ (-(1 / 2 : ℝ)) := by
    simpa only [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring] using tauStar_lt_rpow_neg_half hβ.le
  rw [← tauStar_def]
  calc
    β ^ (1 / 2 : ℝ) * tauStar β < β ^ (1 / 2 : ℝ) * β ^ (-(1 / 2 : ℝ)) :=
      mul_lt_mul_of_pos_left htau (Real.rpow_pos_of_pos hβ0 _)
    _ = 1 := by rw [← Real.rpow_add hβ0, add_neg_cancel, Real.rpow_zero]
    _ < c := hc

/-- **Remark after `Lemma \ref{lemma:meta}` (item 2)**: for $\beta > 0$, $c > 0$, $\varepsilon > 0$,
and $T \ge 0$, $T (\mathrm{idx} + 1) < e^{c^2 / 2 - c^4 / (24\beta)} \varepsilon$ suffices for
`\eqref{eq:time_bd}`. -/
theorem remark_meta_time_bd {n : ℕ} {β c ε T : ℝ}
    (hβ : 0 < β) (hc : 0 < c) (hε : 0 < ε) (hT : 0 ≤ T) (idx : Fin n)
    (hbd : T * (((idx : ℕ) + 1 : ℝ)) < Real.exp (c ^ 2 / 2 - c ^ 4 / (24 * β)) * ε) :
    T * (((idx : ℕ) + 1 : ℝ)) * interactionH β (c * β ^ (-(1 / 2 : ℝ))) <
      ε * c * β ^ (-(1 / 2 : ℝ)) := by
  set z : ℝ := c * β ^ (-(1 / 2 : ℝ))
  have hrpow_pos : 0 < β ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hβ _
  have hz_pos : 0 < z := mul_pos hc hrpow_pos
  rcases hT.eq_or_lt with rfl | hT_pos
  · simpa [z] using mul_pos (mul_pos hε hc) hrpow_pos
  · have hTs_pos : 0 < T * (((idx : ℕ) + 1 : ℝ)) := mul_pos hT_pos (by positivity)
    rcases le_or_gt (interactionH β z) 0 with hh_le | hh_pos
    · exact (mul_nonpos_of_nonneg_of_nonpos hTs_pos.le hh_le).trans_lt
        (mul_pos (mul_pos hε hc) hrpow_pos)
    · have hh_lt := interactionH_lt_of_pos hβ.le hz_pos
      have hz_sq : z ^ 2 = c ^ 2 * β⁻¹ := by
        dsimp only [z]
        rw [mul_pow, ← Real.rpow_natCast (β ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hβ.le,
          show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      have hz_four : z ^ 4 = c ^ 4 * (β ^ 2)⁻¹ := by
        rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, hz_sq, mul_pow, ← inv_pow]; ring
      rw [show -β * z ^ 2 / 2 + β * z ^ 4 / 24 = -(c ^ 2 / 2 - c ^ 4 / (24 * β)) by
        rw [hz_sq, hz_four]; field_simp [hβ.ne']; ring] at hh_lt
      calc
        T * (((idx : ℕ) + 1 : ℝ)) * interactionH β z
            < (Real.exp (c ^ 2 / 2 - c ^ 4 / (24 * β)) * ε) *
                (Real.exp (-(c ^ 2 / 2 - c ^ 4 / (24 * β))) * z) :=
          mul_lt_mul'' hbd hh_lt hTs_pos.le hh_pos.le
        _ = (Real.exp (c ^ 2 / 2 - c ^ 4 / (24 * β)) *
              Real.exp (-(c ^ 2 / 2 - c ^ 4 / (24 * β)))) * (ε * z) := by ring
        _ = ε * c * β ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]; dsimp only [z]; ring

end MetaStability

/-! ### Section 3: Expected Strong Rényi Center Count (Appendix D.4) -/

section StrongRenyiCount

/-- Event `{ω | ∀ j < k, δ < Metric.sphericalDist 1 (X k ω) (X j ω)}` that the $k$-th point $X_k$
is selected by greedy strong Rényi parking at separation threshold $\delta$. -/
def strongRenyiSelectedSet {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ℕ → Ω → Metric.sphere (0 : E) 1) (δ : ℝ) (k : ℕ) : Set Ω :=
  {ω : Ω | ∀ j < k, δ < Metric.sphericalDist 1 (X k ω) (X j ω)}

/-- Definitional unfolding of `strongRenyiSelectedSet`. -/
theorem strongRenyiSelectedSet_def {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ℕ → Ω → Metric.sphere (0 : E) 1) (δ : ℝ) (k : ℕ) :
    strongRenyiSelectedSet X δ k =
      {ω : Ω | ∀ j < k, δ < Metric.sphericalDist 1 (X k ω) (X j ω)} := by rfl

@[simp, grind =]
theorem mem_strongRenyiSelectedSet_iff {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : ℕ → Ω → Metric.sphere (0 : E) 1} {δ : ℝ} {k : ℕ} {ω : Ω} :
    ω ∈ strongRenyiSelectedSet X δ k ↔
      ∀ j < k, δ < Metric.sphericalDist 1 (X k ω) (X j ω) := by rfl

/-- At index $k = 0$, the strong Rényi condition holds vacuously for every sample $\omega$. -/
@[simp]
theorem strongRenyiSelectedSet_zero {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ℕ → Ω → Metric.sphere (0 : E) 1) (δ : ℝ) :
    strongRenyiSelectedSet X δ 0 = Set.univ := by ext ω; simp

/-- Sample-path connection between `IsStrongRenyiCenterSubseq` (`Defs.lean`) and
`strongRenyiSelectedSet`. -/
theorem isStrongRenyiCenterSubseq_iff_forall_mem_strongRenyiSelectedSet
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ℕ → Ω → Metric.sphere (0 : E) 1) (δ : ℝ) (ω : Ω) (s : ℕ → ℕ) :
    IsStrongRenyiCenterSubseq (fun k ↦ X k ω) δ s ↔
      StrictMono s ∧ ∀ j : ℕ, ω ∈ strongRenyiSelectedSet X δ (s j) := by
  rw [isStrongRenyiCenterSubseq_iff]; rfl

/-- Pointwise identity equating the indicator series $\sum_{k=0}^\infty \mathbf{1}_{A_k}(\omega)$
with `Measure.count {k | ω ∈ strongRenyiSelectedSet X δ k}`. -/
theorem tsum_indicator_strongRenyiSelectedSet_eq_count
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ℕ → Ω → Metric.sphere (0 : E) 1) (δ : ℝ) (ω : Ω) :
    (∑' k : ℕ, (strongRenyiSelectedSet X δ k).indicator (1 : Ω → ℝ≥0∞) ω) =
      Measure.count {k : ℕ | ω ∈ strongRenyiSelectedSet X δ k} := by
  have heq : (fun k : ℕ ↦ (strongRenyiSelectedSet X δ k).indicator (1 : Ω → ℝ≥0∞) ω) =
      ({k : ℕ | ω ∈ strongRenyiSelectedSet X δ k} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞) := by
    funext k
    by_cases hk : ω ∈ strongRenyiSelectedSet X δ k
    · have hk' : k ∈ {k : ℕ | ω ∈ strongRenyiSelectedSet X δ k} := hk
      rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk']
      simp only [Pi.one_apply]
    · have hk' : k ∉ {k : ℕ | ω ∈ strongRenyiSelectedSet X δ k} := hk
      rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk']
  rw [heq, ← lintegral_count, lintegral_indicator_one MeasurableSet.of_discrete]

private lemma continuous_sphericalDist_one_prod {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    Continuous (fun p : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 ↦
      Metric.sphericalDist 1 p.1 p.2) := by
  rw [show (fun p : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 ↦
      Metric.sphericalDist 1 p.1 p.2) = fun p ↦ Real.arccos ⟪(p.1 : E), (p.2 : E)⟫_ℝ from
    funext fun p ↦ sphericalDist_one_eq_arccos_inner p.1 p.2]
  exact Real.continuous_arccos.comp (continuous_fst.subtype_val.inner continuous_snd.subtype_val)

private lemma measurableSet_strongRenyiSelectedSet {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {X : ℕ → Ω → Metric.sphere (0 : E) 1}
    (hMeas : ∀ k : ℕ, Measurable (X k)) (δ : ℝ) (k : ℕ) :
    MeasurableSet (strongRenyiSelectedSet X δ k) := by
  rw [show strongRenyiSelectedSet X δ k =
      ⋂ j ∈ Finset.range k, {ω : Ω | δ < Metric.sphericalDist 1 (X k ω) (X j ω)} by
    ext ω; simp [mem_strongRenyiSelectedSet_iff]]
  exact Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_lt measurable_const
    (continuous_sphericalDist_one_prod.measurable.comp ((hMeas k).prodMk (hMeas j)))

/-- **Strong Rényi selection probability (Appendix D.4, lines 1831–1836)**: for an i.i.d. sequence
`X : ℕ → Ω → Metric.sphere (0 : E) 1` with common law `μ` on `(Ω, P)`, the probability that `X k`
passes the strong Rényi separation test at radius `δ` is
$\int_{\mathbb{S}(E)} (1 - \mu(\overline{B}_S(x, \delta)))^k\, d\mu(x)$. -/
theorem measure_strongRenyiSelectedSet {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ℕ → Ω → Metric.sphere (0 : E) 1} {μ : Measure (Metric.sphere (0 : E) 1)}
    (hIndep : ProbabilityTheory.iIndepFun X P) (hMeas : ∀ k : ℕ, Measurable (X k))
    (hLaw : ∀ k : ℕ, Measure.map (X k) P = μ) (δ : ℝ) (k : ℕ) :
    P (strongRenyiSelectedSet X δ k) =
      ∫⁻ x : Metric.sphere (0 : E) 1,
        (1 - μ {y : Metric.sphere (0 : E) 1 | Metric.sphericalDist 1 x y ≤ δ}) ^ k ∂μ := by
  let S := Metric.sphere (0 : E) 1
  have : IsProbabilityMeasure μ := by
    rw [← hLaw 0]; exact (Measure.isProbabilityMeasure_map_iff (hMeas 0).aemeasurable).mpr ‹_›
  let Ik : Finset ℕ := Finset.range k
  let Y : Ω → (Ik → S) := fun ω j ↦ X j.1 ω
  have hY_meas : Measurable Y := measurable_pi_iff.mpr fun j ↦ hMeas j.1
  have hY_indep : ProbabilityTheory.iIndepFun (Ik.restrict X) P :=
    ProbabilityTheory.iIndepFun_iff_finset.mp hIndep Ik
  have hpi := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (f := Ik.restrict X)
    (fun j ↦ (hMeas j.1).aemeasurable)).mp hY_indep
  have hY_law : Measure.map Y P = Measure.pi (fun _ : Ik ↦ μ) := by
    change Measure.map (fun ω i ↦ Ik.restrict X i ω) P = Measure.pi (fun _ : Ik ↦ μ)
    rw [hpi]; congr 1; funext j; exact hLaw j.1
  have hindep_kY : ProbabilityTheory.IndepFun (X k) Y P := by
    have hcomp := (hIndep.indepFun_finset ({k} : Finset ℕ) Ik (by simp [Ik]) hMeas).comp
      (measurable_pi_apply ⟨k, Finset.mem_singleton_self k⟩) measurable_id
    exact hcomp
  have hprod_map : Measure.map (fun ω ↦ (X k ω, Y ω)) P = μ.prod (Measure.pi (fun _ : Ik ↦ μ)) := by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (hMeas k).aemeasurable hY_meas.aemeasurable).mp hindep_kY, hLaw k, hY_law]
  let Uk : Set (S × (Ik → S)) :=
    {p : S × (Ik → S) | ∀ j : Ik, δ < Metric.sphericalDist 1 p.1 (p.2 j)}
  have hUk_open : IsOpen Uk := by
    rw [show Uk = ⋂ j : Ik, {p : S × (Ik → S) | δ < Metric.sphericalDist 1 p.1 (p.2 j)} by
      ext p; simp [Uk]]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const
      (continuous_sphericalDist_one_prod.comp
        (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)))
  have hpre : (fun ω ↦ (X k ω, Y ω)) ⁻¹' Uk = strongRenyiSelectedSet X δ k := by
    ext ω; simp only [mem_preimage, Uk, Subtype.forall, Ik, Finset.mem_range,
      mem_strongRenyiSelectedSet_iff, Y]
    rfl
  rw [← hpre, ← Measure.map_apply ((hMeas k).prodMk hY_meas) hUk_open.measurableSet,
    hprod_map, Measure.prod_apply hUk_open.measurableSet]
  refine lintegral_congr fun x ↦ ?_
  have hslice : Prod.mk x ⁻¹' Uk =
      Set.univ.pi (fun _ : Ik ↦ {y : S | δ < Metric.sphericalDist 1 x y}) := by ext v; simp [Uk]
  have hclosed_ball : IsClosed {y : S | Metric.sphericalDist 1 x y ≤ δ} :=
    isClosed_le (continuous_sphericalDist_one_prod.comp (continuous_const.prodMk continuous_id))
      continuous_const
  rw [hslice, Measure.pi_pi, Finset.prod_const, show Finset.univ.card = k by
      rw [Finset.card_univ, Fintype.card_coe, Finset.card_range],
    show {y : S | δ < Metric.sphericalDist 1 x y} = ({y : S | Metric.sphericalDist 1 x y ≤ δ})ᶜ by
      ext y; simp [not_le],
    prob_compl_eq_one_sub hclosed_ball.measurableSet]

/-- **Expected strong Rényi center count for general i.i.d. spherical distributions
(Appendix D.4, lines 1838–1840)**: for any i.i.d. sequence `X : ℕ → Ω → Metric.sphere (0 : E) 1`
with common Borel probability law `μ`, the expected total number of strong Rényi centers equals
$\int_{\mathbb{S}(E)} \mu(\overline{B}_S(x, \delta))^{-1}\, d\mu(x)$ in $[0, \infty]$. -/
theorem lintegral_strongRenyiCount_eq {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ℕ → Ω → Metric.sphere (0 : E) 1} {μ : Measure (Metric.sphere (0 : E) 1)}
    (hIndep : ProbabilityTheory.iIndepFun X P) (hMeas : ∀ k : ℕ, Measurable (X k))
    (hLaw : ∀ k : ℕ, Measure.map (X k) P = μ) (δ : ℝ) :
    ∫⁻ ω : Ω, ∑' k : ℕ, (strongRenyiSelectedSet X δ k).indicator 1 ω ∂P =
      ∫⁻ x : Metric.sphere (0 : E) 1,
        (μ {y : Metric.sphere (0 : E) 1 | Metric.sphericalDist 1 x y ≤ δ})⁻¹ ∂μ := by
  let S := Metric.sphere (0 : E) 1
  have : IsProbabilityMeasure μ := by
    rw [← hLaw 0]; exact (Measure.isProbabilityMeasure_map_iff (hMeas 0).aemeasurable).mpr ‹_›
  have hmeas_ind : ∀ k : ℕ,
      AEMeasurable ((strongRenyiSelectedSet X δ k).indicator (1 : Ω → ℝ≥0∞)) P := fun k ↦
    (measurable_const.indicator (measurableSet_strongRenyiSelectedSet hMeas δ k)).aemeasurable
  have hball_meas : Measurable (fun x : S ↦ μ {y : S | Metric.sphericalDist 1 x y ≤ δ}) :=
    measurable_measure_prodMk_left
      (isClosed_le continuous_sphericalDist_one_prod continuous_const).measurableSet
  have hpow_meas : ∀ k : ℕ,
      AEMeasurable (fun x : S ↦ (1 - μ {y : S | Metric.sphericalDist 1 x y ≤ δ}) ^ k) μ :=
    fun k ↦ ((measurable_const.sub hball_meas).pow_const k).aemeasurable
  rw [lintegral_tsum hmeas_ind, show (fun k : ℕ ↦
      ∫⁻ ω : Ω, (strongRenyiSelectedSet X δ k).indicator 1 ω ∂P) = fun k : ℕ ↦
      ∫⁻ x : S, (1 - μ {y : S | Metric.sphericalDist 1 x y ≤ δ}) ^ k ∂μ from funext fun k ↦ by
    rw [lintegral_indicator_one (measurableSet_strongRenyiSelectedSet hMeas δ k),
      measure_strongRenyiSelectedSet P hIndep hMeas hLaw δ k], ← lintegral_tsum hpow_meas]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

/-- Orthogonal-invariance of geodesic ball measure under `uniformSphereMeasure E`. -/
theorem uniformSphereMeasure_sphericalDist_le_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (x a : Metric.sphere (0 : E) 1) (δ : ℝ) :
    TauCeti.Probability.uniformSphereMeasure E
        {y : Metric.sphere (0 : E) 1 | Metric.sphericalDist 1 x y ≤ δ} =
      TauCeti.Probability.uniformSphereMeasure E
        {y : Metric.sphere (0 : E) 1 | Metric.sphericalDist 1 a y ≤ δ} := by
  let R : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ ((x : E) - (a : E)))ᗮ
  have hRx_coe : R (x : E) = (a : E) := Submodule.reflection_sub
    (by rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere])
  let f : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map R fun u hu ↦ by simpa using hu
  have hf_eq : f = R.sphereEquiv 1 := by funext u; apply Subtype.ext; simp [f]
  have hf_x : R.sphereEquiv 1 x = a := Subtype.ext (by simp [hRx_coe])
  have hpre : f ⁻¹' {y : Metric.sphere (0 : E) 1 | Metric.sphericalDist 1 a y ≤ δ} =
      {y : Metric.sphere (0 : E) 1 | Metric.sphericalDist 1 x y ≤ δ} := by
    ext y; simp only [mem_preimage, mem_ofPred_eq, hf_eq, ← hf_x, Metric.sphericalDist_sphereEquiv]
  have hmeas_set : MeasurableSet {y : Metric.sphere (0 : E) 1 | Metric.sphericalDist 1 a y ≤ δ} :=
    (isClosed_le (continuous_sphericalDist_one_prod.comp (continuous_const.prodMk continuous_id))
      continuous_const).measurableSet
  rw [← hpre, ← Measure.map_apply (R.continuous.measurable.subtype_map _) hmeas_set,
    R.map_uniformSphereMeasure]

/-- **Uniform-sphere expected strong Rényi center count (Appendix D.4, line 1840)**: when `X` is
i.i.d. uniform on $\mathbb{S}(E)$, the expected number of strong Rényi centers equals
$\sigma_E(\overline{B}_S(a, \delta))^{-1}$ around any unit vector $a \in \mathbb{S}(E)$. -/
theorem lintegral_strongRenyiCount_uniform {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → Metric.sphere (0 : E) 1}
    (hIndep : ProbabilityTheory.iIndepFun X P) (hMeas : ∀ k : ℕ, Measurable (X k))
    (hLaw : ∀ k : ℕ, Measure.map (X k) P = TauCeti.Probability.uniformSphereMeasure E)
    (a : Metric.sphere (0 : E) 1) (δ : ℝ) :
    ∫⁻ ω : Ω, ∑' k : ℕ, (strongRenyiSelectedSet X δ k).indicator 1 ω ∂P =
      (TauCeti.Probability.uniformSphereMeasure E
        {y : Metric.sphere (0 : E) 1 | Metric.sphericalDist 1 a y ≤ δ})⁻¹ := by
  have : Nontrivial E := ⟨(a : E), 0, ne_zero_of_mem_sphere one_ne_zero a⟩
  rw [lintegral_strongRenyiCount_eq P hIndep hMeas hLaw δ]
  have hconst : (fun x : Metric.sphere (0 : E) 1 ↦
      (TauCeti.Probability.uniformSphereMeasure E
        {y : Metric.sphere (0 : E) 1 | Metric.sphericalDist 1 x y ≤ δ})⁻¹) =
      fun _ ↦ (TauCeti.Probability.uniformSphereMeasure E
        {y : Metric.sphere (0 : E) 1 | Metric.sphericalDist 1 a y ≤ δ})⁻¹ :=
    funext fun x ↦ congr_arg Inv.inv (uniformSphereMeasure_sphericalDist_le_eq x a δ)
  rw [hconst, lintegral_const, measure_univ, mul_one]

/-- **Dimension $d = 2$ evaluation (Appendix D.4, line 1821)**: for i.i.d. uniform points on the
unit circle ($\dim_{\mathbb{R}} E = 2$) and $\delta \in (0, \pi]$, the expected number of strong
Rényi centers is $\pi \delta^{-1}$. -/
theorem lintegral_strongRenyiCount_finrank_two {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hd : Module.finrank ℝ E = 2)
    {X : ℕ → Ω → Metric.sphere (0 : E) 1}
    (hIndep : ProbabilityTheory.iIndepFun X P) (hMeas : ∀ k : ℕ, Measurable (X k))
    (hLaw : ∀ k : ℕ, Measure.map (X k) P = TauCeti.Probability.uniformSphereMeasure E)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 Real.pi) :
    ∫⁻ ω : Ω, ∑' k : ℕ, (strongRenyiSelectedSet X δ k).indicator 1 ω ∂P =
      ENNReal.ofReal (Real.pi * δ⁻¹) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  let b := stdOrthonormalBasis ℝ E
  let a : Metric.sphere (0 : E) 1 :=
    ⟨b ⟨0, by omega⟩, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 _)⟩
  rw [lintegral_strongRenyiCount_uniform P hIndep hMeas hLaw a δ,
    show {y : Metric.sphere (0 : E) 1 | Metric.sphericalDist 1 a y ≤ δ} =
      {y : Metric.sphere (0 : E) 1 | Metric.sphericalDist 1 y a ≤ δ} by
      ext y; simp only [mem_ofPred_eq]; rw [Metric.sphericalDist_comm],
    MeasureTheory.uniformSphereMeasure_sphericalDist_le_finrank_two hd a ⟨hδ.1.le, hδ.2⟩,
    ← ENNReal.ofReal_inv_of_pos (div_pos hδ.1 Real.pi_pos)]
  congr 1; field_simp [hδ.1.ne', Real.pi_pos.ne']

/-- **Repaired dimension $d = 3$ evaluation (Appendix D.4, line 1822)**: for i.i.d. uniform points
on $\mathbb{S}^2$ ($\dim_{\mathbb{R}} E = 3$) and $\delta \in (0, \pi]$, the expected number of
strong Rényi centers is $(\sin^2(\delta / 2))^{-1}$. -/
theorem lintegral_strongRenyiCount_finrank_three {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hd : Module.finrank ℝ E = 3)
    {X : ℕ → Ω → Metric.sphere (0 : E) 1}
    (hIndep : ProbabilityTheory.iIndepFun X P) (hMeas : ∀ k : ℕ, Measurable (X k))
    (hLaw : ∀ k : ℕ, Measure.map (X k) P = TauCeti.Probability.uniformSphereMeasure E)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 Real.pi) :
    ∫⁻ ω : Ω, ∑' k : ℕ, (strongRenyiSelectedSet X δ k).indicator 1 ω ∂P =
      ENNReal.ofReal ((Real.sin (δ / 2) ^ 2)⁻¹) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  let b := stdOrthonormalBasis ℝ E
  let a : Metric.sphere (0 : E) 1 :=
    ⟨b ⟨0, by omega⟩, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 _)⟩
  have hsin_pos : 0 < Real.sin (δ / 2) ^ 2 :=
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (half_pos hδ.1) (by linarith [hδ.2, Real.pi_pos]))
  rw [lintegral_strongRenyiCount_uniform P hIndep hMeas hLaw a δ,
    show {y : Metric.sphere (0 : E) 1 | Metric.sphericalDist 1 a y ≤ δ} =
      {y : Metric.sphere (0 : E) 1 | Metric.sphericalDist 1 y a ≤ δ} by
      ext y; simp only [mem_ofPred_eq]; rw [Metric.sphericalDist_comm],
    MeasureTheory.uniformSphereMeasure_sphericalDist_le_finrank_three hd a ⟨hδ.1.le, hδ.2⟩,
    ENNReal.ofReal_inv_of_pos hsin_pos]

/-- **Genuine-carrier counterexample to the $d = 3$ prefactor in Appendix D.4 (line 1822)**:
for the canonical i.i.d. uniform sequence on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`
under `Measure.infinitePi` at $\delta = \pi / 2 \in (0, \pi]$, all hypotheses of the Appendix D.4
lemma hold, and the expected number of strong Rényi centers equals $2$, whereas the literal
formula $(3 \sin^2(\delta / 2))^{-1}$ evaluates to $2 / 3 \ne 2$. -/
theorem strongRenyi_dim_three_counterexample :
    let E := EuclideanSpace ℝ (Fin 3)
    let μ := TauCeti.Probability.uniformSphereMeasure E
    let P : Measure (ℕ → Metric.sphere (0 : E) 1) := Measure.infinitePi (fun _ : ℕ ↦ μ)
    let X : ℕ → (ℕ → Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 := fun k ω ↦ ω k
    let δ : ℝ := Real.pi / 2
    IsProbabilityMeasure P ∧
      ProbabilityTheory.iIndepFun X P ∧
      (∀ k : ℕ, Measurable (X k)) ∧
      (∀ k : ℕ, Measure.map (X k) P = μ) ∧
      δ ∈ Set.Ioc 0 Real.pi ∧
      (∫⁻ ω, ∑' k : ℕ, (strongRenyiSelectedSet X δ k).indicator 1 ω ∂P) = 2 ∧
      (∫⁻ ω, ∑' k : ℕ, (strongRenyiSelectedSet X δ k).indicator 1 ω ∂P) ≠
        ENNReal.ofReal ((3 * Real.sin (δ / 2) ^ 2)⁻¹) ∧
      (3 * Real.sin (δ / 2) ^ 2)⁻¹ = 2 / 3 := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 3)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let P : Measure (ℕ → Metric.sphere (0 : E) 1) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let X : ℕ → (ℕ → Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 := fun k ω ↦ ω k
  let δ : ℝ := Real.pi / 2
  have hMeas : ∀ k : ℕ, Measurable (X k) := fun k ↦ measurable_pi_apply k
  have hIndep : ProbabilityTheory.iIndepFun X P :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ)
      (X := fun _ (u : Metric.sphere (0 : E) 1) ↦ u) (fun _ ↦ measurable_id)
  have hLaw : ∀ k : ℕ, Measure.map (X k) P = μ :=
    fun k ↦ (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ μ) k).map_eq
  have hδ : δ ∈ Set.Ioc 0 Real.pi := ⟨half_pos Real.pi_pos, half_le_self Real.pi_pos.le⟩
  have hsin_sq : Real.sin (δ / 2) ^ 2 = 1 / 2 := by
    rw [show δ / 2 = Real.pi / 4 by dsimp [δ]; ring, Real.sin_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hexp_eq : (∫⁻ ω, ∑' k : ℕ, (strongRenyiSelectedSet X δ k).indicator 1 ω ∂P) = 2 := by
    rw [lintegral_strongRenyiCount_finrank_three P (by simp [E]) hIndep hMeas hLaw hδ, hsin_sq]
    norm_num
  have hwrong_val : (3 * Real.sin (δ / 2) ^ 2)⁻¹ = 2 / 3 := by rw [hsin_sq]; norm_num
  refine ⟨inferInstance, hIndep, hMeas, hLaw, hδ, hexp_eq, ?_, hwrong_val⟩
  rw [hexp_eq, hwrong_val]
  intro h
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by norm_num)] at hreal
  norm_num at hreal

end StrongRenyiCount

end Papers.arxiv_2411_04990
