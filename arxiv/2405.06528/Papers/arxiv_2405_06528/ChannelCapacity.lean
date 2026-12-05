module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikrant Malik, Taylan Kargin, Victoria
   Kostina, Babak Hassibi, "A Distributionally Robust Approach to Shannon Limits using the
   Wasserstein Distance", arXiv:2405.06528 (v1), https://arxiv.org/abs/2405.06528. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06528.GaussianChannelExt
public import Papers.arxiv_2405_06528.RateDistortion

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Distributionally Robust Channel Capacity Under the 2-Wasserstein Ambiguity Set

Formalization of Section II.B and Appendix B of `arXiv:2405.06528v1` (compiled IEEEtran equation
numbers `(1)–(54)`):

1. **Single-channel and compound capacity-cost definitions** (`\eqref{eq:wccap}` Eq. `(14)`,
   Eq. `(15)`, `\eqref{eq:Cs}` Eq. `(16)`, Eq. `(17)`, `\eqref{eq:comp_cap_dual_lemm}` Eq. `(19)`,
   `\eqref{eq:app_cap_dual}` Eq. `(52)`): `additiveChannelCapacity`,
   `additiveChannelCapacityMoment`, `gaussianChannelCapacity` (regularized over $\delta > 0$ with
   the $\frac{1}{2}$ prefactor so singular $S_Z \succeq 0$ is handled faithfully),
   `primalCompoundCapacity`, `dualCompoundCapacity`, `markovDualCompoundCapacity`.
2. **Lemma B.1 and Lemma B.2** (`\label{lem:multi_cap}`, `\label{lem:B1}`, `\eqref{eq:Cgauss}`
   Eq. `(45)`, Eq. `(46)`, `\eqref{eq:idk}` Eq. `(47)`, `\eqref{eq:41}` Eq. `(48)`,
   `\eqref{eq:ineqsss0}`–`\eqref{eq:ineqsss}` Eqs. `(49)–(50)`, `\eqref{eq:ineqsss90}` Eq. `(51)`):
   proved for all $S_Z \succeq 0$ and all $P_Z \in \mathcal{P}_2(\mathbb{R}^d)$, together with
   `det_one_add_inv_sqrt_mul_eq_det_add_div` and `lemma_B_1_missing_half_factor_counterexample`.
3. **Lemma II.4 and Theorem II.3** (`\label{lem:cdual}`, `\label{th:main_cap}`,
   `\eqref{eq:capsup2}` Eq. `(18)`, `\eqref{eq:comp_cap_dual_lemm}` Eq. `(19)`,
   `\eqref{eq:app_cap_dual}` Eq. `(52)`, `\eqref{eq:gaussian_minimises_cap0}`–
   `\eqref{eq:gaussian_minimises_cap}` Eqs. `(53)–(54)`): dual equivalence, non-Gaussian-center
   clarification `lemma_II_4_non_gaussian_center_no_gaussian_in_ball`, zero-radius reductions, and
   the Bures–Wasserstein reduction `dualCompoundCapacity_multivariateGaussian_eq` over
   $S_Z \succeq 0$.
4. **Section II.B Scalar Case and Figure 1** (`\eqref{eq:scalar_cap_w2}` Eq. `(20)`,
   Eqs. `(21)–(23)`, `\label{fig:drccf}`): `scalarGaussianCapacity`,
   `dualCompoundCapacity_fin_one_eq`, `primalCompoundCapacity_fin_one_eq`, Figure 1 monotonicity
   and required-power properties (clarifying that Figure 1 plots $\log(1 + B / (1 + r)^2)$
   omitting the $1/2$ factor of Eqs. `(20)–(23)`), and
   `scalar_capacity_literal_subscript_typo_counterexample`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter InformationTheory TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2405_06528

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### 1. Single-channel and compound capacity-cost definitions -/

omit [DecidableEq ι] in
/-- Translation invariance of `TauCeti.covMatrix`: shifting a square-integrable probability measure
$P_X$ on $\mathbb{R}^d$ by a constant vector $c \in \mathbb{R}^d$ preserves its covariance
matrix. -/
theorem covMatrix_map_add_const
    {P_X : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P_X] (hX : MemLp id 2 P_X)
    (c : EuclideanSpace ℝ ι) :
    TauCeti.covMatrix (P_X.map fun x ↦ x + c) = TauCeti.covMatrix P_X := by
  have hcoord (k : ι) : Integrable (fun x : EuclideanSpace ℝ ι ↦ x k) P_X :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hX).integrable one_le_two
  ext i j
  rw [TauCeti.covMatrix_apply, TauCeti.covMatrix_apply,
    covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
  change cov[fun x : EuclideanSpace ℝ ι ↦ x i + c i, fun x ↦ x j + c j; P_X] = _
  rw [covariance_add_const_left (hcoord i), covariance_add_const_right (hcoord j)]

private lemma additiveChannelMutualInfo_map_add_const_le (H : Matrix ι ι ℝ)
    (P_X P_Z : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Z]
    (c : EuclideanSpace ℝ ι) :
    additiveChannelMutualInfo H (P_X.map fun x ↦ x + c) P_Z ≤
      additiveChannelMutualInfo H P_X P_Z := by
  have hjoint : additiveChannelJoint H (P_X.map fun x ↦ x + c) P_Z =
      (additiveChannelJoint H P_X P_Z).map
        (Prod.map (fun x ↦ x + c) fun y ↦ y + H.toEuclideanLin c) := by
    rw [additiveChannelJoint_def, additiveChannelJoint_def]
    nth_rw 1 [← Measure.map_id (μ := P_Z)]
    rw [Measure.map_prod_map P_X P_Z (by fun_prop) measurable_id,
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext p; simp only [Function.comp_apply, Prod.map, id_eq, map_add]; ext <;> abel_nf
  rw [additiveChannelMutualInfo_eq_mutualInfo, additiveChannelMutualInfo_eq_mutualInfo, hjoint]
  exact mutualInfo_map_prodMap_le _ (by fun_prop) (by fun_prop)

/-- Translation invariance of `additiveChannelMutualInfo`: shifting the input distribution $P_X$ by
a constant vector $c \in \mathbb{R}^d$ leaves $I(X; H X + Z)$ unchanged. -/
theorem additiveChannelMutualInfo_map_add_const (H : Matrix ι ι ℝ)
    (P_X P_Z : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Z]
    (c : EuclideanSpace ℝ ι) :
    additiveChannelMutualInfo H (P_X.map fun x ↦ x + c) P_Z =
      additiveChannelMutualInfo H P_X P_Z := by
  apply le_antisymm (additiveChannelMutualInfo_map_add_const_le H P_X P_Z c)
  have hcancel : (P_X.map fun x ↦ x + c).map (fun x ↦ x + (-c)) = P_X := by
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      show ((fun x : EuclideanSpace ℝ ι ↦ x + -c) ∘ fun x ↦ x + c) = id by funext x; simp,
      Measure.map_id]
  simpa only [hcancel] using additiveChannelMutualInfo_map_add_const_le H
    (P_X.map fun x ↦ x + c) P_Z (-c)

/-- The **single-channel capacity-cost function** $C_{P_Z}(B)$ under the covariance-trace constraint
$\mathrm{tr}(\mathrm{Cov}(P_X)) \le B$ (`\eqref{eq:wccap}`, Eq. `(14)`):
$$C_{P_Z}(B) = \sup_{\substack{P_X \in \mathcal{P}_2(\mathbb{R}^d) \colon \\
  \mathrm{tr}(\mathrm{Cov}(P_X)) \le B}} I(X; H X + Z).$$ -/
def additiveChannelCapacity (H : Matrix ι ι ℝ) (P_Z : Measure (EuclideanSpace ℝ ι)) (B : ℝ) :
    ℝ≥0∞ :=
  ⨆ (P_X : Measure (EuclideanSpace ℝ ι)) (_ : IsProbabilityMeasure P_X) (_ : MemLp id 2 P_X)
    (_ : (TauCeti.covMatrix P_X).trace ≤ B),
    additiveChannelMutualInfo H P_X P_Z

/-- Definitional unfolding of `additiveChannelCapacity`. -/
theorem additiveChannelCapacity_def (H : Matrix ι ι ℝ) (P_Z : Measure (EuclideanSpace ℝ ι))
    (B : ℝ) :
    additiveChannelCapacity H P_Z B =
      ⨆ (P_X : Measure (EuclideanSpace ℝ ι)) (_ : IsProbabilityMeasure P_X) (_ : MemLp id 2 P_X)
        (_ : (TauCeti.covMatrix P_X).trace ≤ B),
        additiveChannelMutualInfo H P_X P_Z := rfl

/-- The **single-channel capacity-cost function** under the second-moment power constraint
$\mathbb{E}[\|X\|^2] \le B$ (`\eqref{eq:comp_cap_dual_lemm}` Eq. `(19)`, `\eqref{eq:ineqsss90}`
Eq. `(51)`):
$$C_{P_Z}^{\mathrm{mom}}(B) = \sup_{\substack{P_X \in \mathcal{P}_2(\mathbb{R}^d) \colon \\
  \int \|x\|^2\,dP_X \le B}} I(X; H X + Z).$$ -/
def additiveChannelCapacityMoment (H : Matrix ι ι ℝ) (P_Z : Measure (EuclideanSpace ℝ ι)) (B : ℝ) :
    ℝ≥0∞ :=
  ⨆ (P_X : Measure (EuclideanSpace ℝ ι)) (_ : IsProbabilityMeasure P_X) (_ : MemLp id 2 P_X)
    (_ : (∫ x, ‖x‖ ^ 2 ∂P_X) ≤ B),
    additiveChannelMutualInfo H P_X P_Z

/-- Definitional unfolding of `additiveChannelCapacityMoment`. -/
theorem additiveChannelCapacityMoment_def (H : Matrix ι ι ℝ) (P_Z : Measure (EuclideanSpace ℝ ι))
    (B : ℝ) :
    additiveChannelCapacityMoment H P_Z B =
      ⨆ (P_X : Measure (EuclideanSpace ℝ ι)) (_ : IsProbabilityMeasure P_X) (_ : MemLp id 2 P_X)
        (_ : (∫ x, ‖x‖ ^ 2 ∂P_X) ≤ B),
        additiveChannelMutualInfo H P_X P_Z := rfl

/-- **Equivalence of the second-moment and covariance-trace capacity-cost formulations**
(connecting `\eqref{eq:wccap}` Eq. `(14)` and `\eqref{eq:comp_cap_dual_lemm}` Eq. `(19)` /
`\eqref{eq:ineqsss90}` Eq. `(51)`): centering $X \mapsto X - \mathbb{E}[X]$ preserves
$\mathrm{Cov}(P_X)$ and $I(X; H X + Z)$ while reducing $\mathbb{E}[\|X\|^2]$ to
$\mathrm{tr}(\mathrm{Cov}(P_X))$. -/
theorem additiveChannelCapacityMoment_eq_additiveChannelCapacity (H : Matrix ι ι ℝ)
    (P_Z : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P_Z] (B : ℝ) :
    additiveChannelCapacityMoment H P_Z B = additiveChannelCapacity H P_Z B := by
  apply le_antisymm
  · exact iSup₂_le fun P_X hPX ↦ iSup₂_le fun hX hmom ↦
      le_iSup₂_of_le P_X hPX (le_iSup₂_of_le hX
        ((trace_covMatrix_le_integral_norm_sq hX).trans hmom) le_rfl)
  · refine iSup₂_le fun P_X hPX ↦ iSup₂_le fun hX htr ↦ ?_
    set m_X := ∫ x, x ∂P_X
    let P_X' := P_X.map (fun x ↦ x + (-m_X))
    have hPX' : IsProbabilityMeasure P_X' := by dsimp [P_X']; infer_instance
    have hX' : MemLp id 2 P_X' := (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr
      (hX.add (memLp_const (-m_X)))
    have hmean' : ∫ x, x ∂P_X' = 0 := by
      have hintX : Integrable (fun x : EuclideanSpace ℝ ι ↦ x) P_X := hX.integrable one_le_two
      rw [integral_map (by fun_prop) (by fun_prop),
        integral_add hintX (integrable_const (-m_X)),
        integral_const, probReal_univ, one_smul, add_neg_cancel]
    have hmom' : (∫ x, ‖x‖ ^ 2 ∂P_X') ≤ B := by
      rw [integral_norm_sq_eq_trace_covMatrix_add_norm_integral_sq hX',
        covMatrix_map_add_const hX (-m_X), hmean', norm_zero, sq, mul_zero, add_zero]
      exact htr
    rw [← additiveChannelMutualInfo_map_add_const H P_X P_Z (-m_X)]
    exact le_iSup₂_of_le P_X' hPX' (le_iSup₂_of_le hX' hmom' le_rfl)

/-- The **Gaussian vector channel capacity-cost formula** $C_{\mathcal{N}(0, S_Z)}(B)$
(Eq. `(17)` and `\eqref{eq:Cgauss}` Eq. `(45)`, with the standard $\frac{1}{2}$ factor from
`\eqref{eq:gaussian_mutual}` Eq. `(40)` and `\eqref{eq:scalar_cap_w2}` Eq. `(20)`):
$$C_{\mathcal{N}(0, S_Z)}(B) = \sup_{\substack{S \succeq 0 \colon \\ \mathrm{tr}(S) \le B}}
  \sup_{\delta > 0}
  \frac{1}{2} \log \frac{\det(S_Z + \delta I + H S H^T)}{\det(S_Z + \delta I)}.$$
The $\delta \downarrow 0^+$ regularization agrees with the classical ratio
$\frac{1}{2} \log \frac{\det(S_Z + H S H^T)}{\det S_Z}$ whenever $S_Z \succ 0$ and faithfully
captures singular noise covariances $S_Z \succeq 0$ (yielding $+\infty$ when $B > 0$ and
$\ker S_Z \not\subseteq \ker H^T$, and the reduced positive-definite capacity otherwise). -/
def gaussianChannelCapacity (H : Matrix ι ι ℝ) (SZ : Matrix ι ι ℝ) (B : ℝ) :
    ℝ≥0∞ :=
  ⨆ (S : Matrix ι ι ℝ) (_ : S.PosSemidef) (_ : S.trace ≤ B) (δ : ℝ) (_ : 0 < δ),
    ENNReal.ofReal (2⁻¹ * Real.log ((SZ + δ • 1 + H * S * Hᵀ).det / (SZ + δ • 1).det))

/-- Definitional unfolding of `gaussianChannelCapacity`. -/
theorem gaussianChannelCapacity_def (H : Matrix ι ι ℝ) (SZ : Matrix ι ι ℝ)
    (B : ℝ) :
    gaussianChannelCapacity H SZ B =
      ⨆ (S : Matrix ι ι ℝ) (_ : S.PosSemidef) (_ : S.trace ≤ B) (δ : ℝ) (_ : 0 < δ),
        ENNReal.ofReal (2⁻¹ * Real.log ((SZ + δ • 1 + H * S * Hᵀ).det / (SZ + δ • 1).det)) := rfl

/-- Any positive-semidefinite input covariance $S \succeq 0$ with $\mathrm{tr}(S) \le B$ and
regularization $\delta > 0$ gives a lower bound on `gaussianChannelCapacity H SZ B`. -/
theorem le_gaussianChannelCapacity_of_pos (H : Matrix ι ι ℝ) (SZ : Matrix ι ι ℝ)
    {B : ℝ} {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (htr : S.trace ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (2⁻¹ * Real.log ((SZ + δ • 1 + H * S * Hᵀ).det / (SZ + δ • 1).det)) ≤
      gaussianChannelCapacity H SZ B :=
  le_iSup₂_of_le S hS (le_iSup_of_le htr (le_iSup₂_of_le δ hδ le_rfl))

private lemma continuous_det_add_smul {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℝ) :
    Continuous fun δ : ℝ ↦ (A + δ • (1 : Matrix κ κ ℝ)).det := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine continuous_finsetSum _ fun σ _ ↦ continuous_const.mul
    (continuous_finsetProd _ fun i _ ↦ ?_)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact continuous_const.add (continuous_id.mul continuous_const)

private lemma ofReal_half_log_det_div_le_of_forall_pos {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M Q : Matrix κ κ ℝ} (hM : M.PosDef) (hQ : Q.PosSemidef) {c : ℝ≥0∞}
    (hle : ∀ δ : ℝ, 0 < δ →
      ENNReal.ofReal (2⁻¹ * Real.log ((M + δ • 1 + Q).det / (M + δ • 1).det)) ≤ c) :
    ENNReal.ofReal (2⁻¹ * Real.log ((M + Q).det / M.det)) ≤ c := by
  let f : ℝ → ℝ≥0∞ := fun δ ↦
    ENNReal.ofReal (2⁻¹ * Real.log ((M + δ • 1 + Q).det / (M + δ • 1).det))
  have hnum : Continuous fun δ : ℝ ↦ (M + δ • 1 + Q).det := by
    simpa only [add_right_comm M (_ • 1) Q] using continuous_det_add_smul (M + Q)
  have hden : Continuous fun δ : ℝ ↦ (M + δ • 1).det := continuous_det_add_smul M
  have hden_ne : (M + (0 : ℝ) • 1).det ≠ 0 := by simp [hM.det_pos.ne']
  have hdiv_ne : (M + (0 : ℝ) • 1 + Q).det / (M + (0 : ℝ) • 1).det ≠ 0 := by
    simp only [zero_smul, add_zero]
    exact div_ne_zero (hM.add_posSemidef hQ).det_pos.ne' hM.det_pos.ne'
  have hcont : ContinuousAt f 0 :=
    ENNReal.continuous_ofReal.continuousAt.comp <|
      continuousAt_const.mul ((hnum.continuousAt.div hden.continuousAt hden_ne).log hdiv_ne)
  have hmem : ∀ δ ∈ Set.Ioi (0 : ℝ), f δ ≤ c := fun δ hδ ↦ hle δ hδ
  simpa only [f, zero_smul, add_zero] using le_of_tendsto
    (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
    (eventually_nhdsWithin_of_forall hmem)

/-- When $S_Z \succ 0$ is strictly positive definite, `gaussianChannelCapacity H SZ B` simplifies
to the classical unregularized determinant-ratio supremum (Eq. `(17)`, `\eqref{eq:Cgauss}`
Eq. `(45)`). -/
theorem gaussianChannelCapacity_eq_of_posDef (H : Matrix ι ι ℝ) {SZ : Matrix ι ι ℝ}
    (hSZ : SZ.PosDef) (B : ℝ) :
    gaussianChannelCapacity H SZ B =
      ⨆ (S : Matrix ι ι ℝ) (_ : S.PosSemidef) (_ : S.trace ≤ B),
        ENNReal.ofReal (2⁻¹ * Real.log ((SZ + H * S * Hᵀ).det / SZ.det)) := by
  apply le_antisymm
  · refine iSup₂_le fun S hS ↦ iSup_le fun htr ↦ iSup₂_le fun δ hδ ↦ ?_
    have hHSH : (H * S * Hᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS.mul_mul_conjTranspose_same H
    have hanti := det_add_delta_div_anti hSZ hHSH le_rfl hδ.le
    simp only [zero_smul, add_zero] at hanti
    have hSZδ : (SZ + δ • 1).PosDef := hSZ.add_posSemidef (Matrix.PosSemidef.one.smul hδ.le)
    have hpos : 0 < (SZ + δ • 1 + H * S * Hᵀ).det / (SZ + δ • 1).det :=
      div_pos (hSZδ.add_posSemidef hHSH).det_pos hSZδ.det_pos
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.log_le_log hpos hanti) (by positivity))).trans
      (le_iSup₂_of_le S hS (le_iSup_of_le htr le_rfl))
  · refine iSup₂_le fun S hS ↦ iSup_le fun htr ↦ ?_
    have hHSH : (H * S * Hᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS.mul_mul_conjTranspose_same H
    exact ofReal_half_log_det_div_le_of_forall_pos hSZ hHSH fun δ hδ ↦
      le_gaussianChannelCapacity_of_pos H SZ hS htr hδ

/-- For $S_Z \succ 0$, any positive-semidefinite input covariance $S \succeq 0$ with
$\mathrm{tr}(S) \le B$ gives a lower bound on `gaussianChannelCapacity H SZ B`. -/
theorem le_gaussianChannelCapacity (H : Matrix ι ι ℝ) {SZ : Matrix ι ι ℝ} (hSZ : SZ.PosDef)
    {B : ℝ} {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (htr : S.trace ≤ B) :
    ENNReal.ofReal (2⁻¹ * Real.log ((SZ + H * S * Hᵀ).det / SZ.det)) ≤
      gaussianChannelCapacity H SZ B := by
  rw [gaussianChannelCapacity_eq_of_posDef H hSZ B]
  exact le_iSup₂_of_le S hS (le_iSup_of_le htr le_rfl)

private lemma det_add_col_mul_transpose_div {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (A : Matrix ι (Fin 1) ℝ) :
    (M + A * Aᵀ).det / M.det = 1 + (fun i ↦ A i 0) ⬝ᵥ (M⁻¹ *ᵥ fun i ↦ A i 0) := by
  have hM_mul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hfact : M + A * Aᵀ = M * (1 + (M⁻¹ * A) * Aᵀ) := by
    rw [mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hM_mul, Matrix.one_mul]
  rw [hfact, Matrix.det_mul, mul_div_cancel_left₀ _ hM.det_pos.ne',
    Matrix.det_one_add_mul_comm, Matrix.det_fin_one]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, Matrix.mulVec]

/-- **Infinite Gaussian channel capacity under noiseless signal direction**: if $B > 0$,
$S_Z \succeq 0$, and there exists $v \in \ker S_Z$ with $H^T v \neq 0$, then a positive-power
signal can be transmitted along $H^T v$ with zero noise along $v$, so
`gaussianChannelCapacity H SZ B = ⊤`. -/
theorem gaussianChannelCapacity_eq_top_of_ker_not_sub (H : Matrix ι ι ℝ) {SZ : Matrix ι ι ℝ}
    {B : ℝ} (hB : 0 < B) (hSZ : SZ.PosSemidef) {v : ι → ℝ} (hv : SZ *ᵥ v = 0)
    (hHv : Hᵀ *ᵥ v ≠ 0) :
    gaussianChannelCapacity H SZ B = ⊤ := by
  let w : ι → ℝ := Hᵀ *ᵥ v
  have hv_ne : v ≠ 0 := fun h0 ↦ hHv (by rw [h0, Matrix.mulVec_zero])
  have hw_pos : 0 < w ⬝ᵥ w := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hHv
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (w i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hv_pos : 0 < v ⬝ᵥ v := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  let c : ℝ := B / (w ⬝ᵥ w)
  have hc_pos : 0 < c := div_pos hB hw_pos
  let A : Matrix ι (Fin 1) ℝ := Matrix.of fun i _ ↦ Real.sqrt c * w i
  let S : Matrix ι ι ℝ := A * Aᵀ
  have hS : S.PosSemidef := by
    simpa only [S, Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.one (n := Fin 1) (R := ℝ)).mul_mul_conjTranspose_same A
  have htr : S.trace ≤ B := by
    have htr_eq : S.trace = B := by
      simp only [Matrix.trace, Matrix.diag, S, A, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hterm (i : ι) : Real.sqrt c * w i * (Real.sqrt c * w i) = c * (w i * w i) := by
        calc Real.sqrt c * w i * (Real.sqrt c * w i)
            = (Real.sqrt c * Real.sqrt c) * (w i * w i) := by ring
          _ = c * (w i * w i) := by rw [Real.mul_self_sqrt hc_pos.le]
      simp_rw [hterm, ← Finset.mul_sum]
      exact div_mul_cancel₀ B hw_pos.ne'
    exact htr_eq.le
  let a : ι → ℝ := H *ᵥ w
  have hHSH : H * S * Hᵀ = (H * A) * (H * A)ᵀ := by
    simp only [S, Matrix.transpose_mul, Matrix.mul_assoc]
  have hHA_col : (fun i ↦ (H * A) i 0) = Real.sqrt c • a := by
    ext i
    simp only [Matrix.mul_apply, A, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, a,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hva : v ⬝ᵥ a = w ⬝ᵥ w := by
    dsimp [a, w]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  let K : ℝ := B * (w ⬝ᵥ w) / (v ⬝ᵥ v)
  have hK_pos : 0 < K := div_pos (mul_pos hB hw_pos) hv_pos
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  let δ : ℝ := K / Real.exp (2 * (r : ℝ))
  have hδ : 0 < δ := div_pos hK_pos (Real.exp_pos _)
  set M : Matrix ι ι ℝ := SZ + δ • 1
  have hM : M.PosDef := by
    rw [show M = δ • 1 + SZ from add_comm SZ (δ • 1)]
    exact (Matrix.PosDef.one.smul hδ).add_posSemidef hSZ
  have hMinv_v : M⁻¹ *ᵥ v = δ⁻¹ • v := by
    have hMv : M *ᵥ v = δ • v := by
      dsimp [M]; rw [Matrix.add_mulVec, hv, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hinv : M⁻¹ * M = 1 :=
      Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
    calc M⁻¹ *ᵥ v = M⁻¹ *ᵥ (δ⁻¹ • (δ • v)) := by rw [inv_smul_smul₀ hδ.ne']
      _ = δ⁻¹ • ((M⁻¹ * M) *ᵥ v) := by rw [← hMv, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = δ⁻¹ • v := by rw [hinv, Matrix.one_mulVec]
  have hMinv_symm : M⁻¹ᵀ = M⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.inv.isHermitian.eq
  have haMinv_v : a ⬝ᵥ (M⁻¹ *ᵥ v) = v ⬝ᵥ (M⁻¹ *ᵥ a) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMinv_symm, dotProduct_comm]
  have hcs : (w ⬝ᵥ w) ^ 2 / (δ * (v ⬝ᵥ v)) ≤ a ⬝ᵥ (M⁻¹ *ᵥ a) := by
    let t : ℝ := (w ⬝ᵥ w) / (v ⬝ᵥ v)
    have hnn : 0 ≤ (a - t • v) ⬝ᵥ (M⁻¹ *ᵥ (a - t • v)) := by
      simpa only [star_trivial] using hM.inv.posSemidef.dotProduct_mulVec_nonneg (a - t • v)
    have hexp : (a - t • v) ⬝ᵥ (M⁻¹ *ᵥ (a - t • v)) =
        a ⬝ᵥ (M⁻¹ *ᵥ a) - 2 * t * (a ⬝ᵥ (M⁻¹ *ᵥ v)) + t ^ 2 * (v ⬝ᵥ (M⁻¹ *ᵥ v)) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, ← haMinv_v]; ring
    have h1 : a ⬝ᵥ (M⁻¹ *ᵥ v) = δ⁻¹ * (w ⬝ᵥ w) := by
      rw [hMinv_v, dotProduct_smul, smul_eq_mul, dotProduct_comm, hva]
    have h2 : v ⬝ᵥ (M⁻¹ *ᵥ v) = δ⁻¹ * (v ⬝ᵥ v) := by
      rw [hMinv_v, dotProduct_smul, smul_eq_mul]
    rw [hexp, h1, h2] at hnn
    have halg : 2 * t * (δ⁻¹ * (w ⬝ᵥ w)) - t ^ 2 * (δ⁻¹ * (v ⬝ᵥ v)) =
        (w ⬝ᵥ w) ^ 2 / (δ * (v ⬝ᵥ v)) := by
      dsimp [t]; field_simp [hδ.ne', hv_pos.ne']; ring
    linarith
  have hdet_eq : (M + H * S * Hᵀ).det / M.det = 1 + c * (a ⬝ᵥ (M⁻¹ *ᵥ a)) := by
    rw [hHSH, det_add_col_mul_transpose_div hM (H * A), hHA_col, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.mul_self_sqrt hc_pos.le]
  have hratio_ge : Real.exp (2 * (r : ℝ)) ≤ (M + H * S * Hᵀ).det / M.det := by
    rw [hdet_eq]
    have hK_eq : K / δ = c * ((w ⬝ᵥ w) ^ 2 / (δ * (v ⬝ᵥ v))) := by
      dsimp [K, c]; field_simp [hw_pos.ne', hv_pos.ne', hδ.ne']
    have hmul : K / δ ≤ c * (a ⬝ᵥ (M⁻¹ *ᵥ a)) := hK_eq ▸ mul_le_mul_of_nonneg_left hcs hc_pos.le
    have hKδ : K / δ = Real.exp (2 * (r : ℝ)) := by dsimp [δ]; rw [div_div_cancel₀ hK_pos.ne']
    linarith
  have hlog : (r : ℝ) ≤ 2⁻¹ * Real.log ((M + H * S * Hᵀ).det / M.det) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hratio_ge
    rw [Real.log_exp] at h1; linarith
  calc (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal (2⁻¹ * Real.log ((M + H * S * Hᵀ).det / M.det)) :=
        ENNReal.ofReal_le_ofReal hlog
    _ ≤ gaussianChannelCapacity H SZ B := le_gaussianChannelCapacity_of_pos H SZ hS htr hδ

/-- The **primal (Blackwell) compound capacity-cost function**
$C_{P_\circ}^{\mathrm{primal}}(B, r)$ over the 2-Wasserstein ambiguity ball of additive channel
noises (`\eqref{eq:wccap}`, `\eqref{eq:Cs}`, Eqs. `(14)–(16)`):
$$C_{P_\circ}^{\mathrm{primal}}(B, r) =
  \sup_{\substack{P_X \in \mathcal{P}_2(\mathbb{R}^d) \colon \\
    \mathrm{tr}(\mathrm{Cov}(P_X)) \le B}}
  \inf_{P_Z \in \mathcal{W}_r(P_\circ)} I(X; H X + Z).$$ -/
def primalCompoundCapacity (H : Matrix ι ι ℝ) (P₀ : Measure (EuclideanSpace ℝ ι)) (r B : ℝ) :
    ℝ≥0∞ :=
  ⨆ (P_X : Measure (EuclideanSpace ℝ ι)) (_ : IsProbabilityMeasure P_X) (_ : MemLp id 2 P_X)
    (_ : (TauCeti.covMatrix P_X).trace ≤ B),
    ⨅ (P_Z : Measure (EuclideanSpace ℝ ι)) (_ : IsProbabilityMeasure P_Z)
      (_ : TauCeti.wassersteinEDist 2 P_Z P₀ ≤ ENNReal.ofReal r),
      additiveChannelMutualInfo H P_X P_Z

/-- The **dual compound capacity-cost function** $C_{P_\circ}(B, r)$ over the 2-Wasserstein
ambiguity ball of additive channel noises (`\eqref{eq:app_cap_dual}`, Eq. `(52)`):
$$C_{P_\circ}(B, r) = \inf_{P_Z \in \mathcal{W}_r(P_\circ)} C_{P_Z}(B).$$ -/
def dualCompoundCapacity (H : Matrix ι ι ℝ) (P₀ : Measure (EuclideanSpace ℝ ι)) (r B : ℝ) :
    ℝ≥0∞ :=
  ⨅ (P_Z : Measure (EuclideanSpace ℝ ι)) (_ : IsProbabilityMeasure P_Z)
    (_ : TauCeti.wassersteinEDist 2 P_Z P₀ ≤ ENNReal.ofReal r),
    additiveChannelCapacity H P_Z B

/-- The **Markov-kernel transport dual compound capacity-cost function** from Lemma II.4
(`\eqref{eq:comp_cap_dual_lemm}`, Eq. `(19)`):
$$\inf_{\substack{\kappa_\circ \colon \mathbb{R}^d \leadsto \mathbb{R}^d \\
  \kappa_\circ \circ_m P_\circ \in \mathcal{P}_2(\mathbb{R}^d) \\
  \mathbb{E}_{P_\circ \otimes_m \kappa_\circ}[\|Z - Z_\circ\|^2] \le r^2}}
  \sup_{\substack{P_X \in \mathcal{P}_2(\mathbb{R}^d) \colon \\ \mathbb{E}[\|X\|^2] \le B}}
  I(X; H X + Z).$$ -/
def markovDualCompoundCapacity (H : Matrix ι ι ℝ) (P₀ : Measure (EuclideanSpace ℝ ι)) (r B : ℝ) :
    ℝ≥0∞ :=
  ⨅ (κ₀ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) (_ : IsMarkovKernel κ₀)
    (_ : MemLp id 2 (κ₀ ∘ₘ P₀))
    (_ : Integrable (fun z ↦ ‖z.2 - z.1‖ ^ 2) (P₀ ⊗ₘ κ₀) ∧
      (∫ z, ‖z.2 - z.1‖ ^ 2 ∂(P₀ ⊗ₘ κ₀)) ≤ r ^ 2),
    additiveChannelCapacityMoment H (κ₀ ∘ₘ P₀) B

/-! ### 2. Lemma B.1 (`\label{lem:multi_cap}`) and Lemma B.2 (`\label{lem:B1}`) -/

/-- **Lemma B.2 (`\label{lem:B1}`, `\eqref{eq:41}` Eq. `(48)`, `\eqref{eq:ineqsss90}` Eq. `(51)`,
`appendix.tex:87-109`)**: for any channel matrix $H \in \mathbb{R}^{d \times d}$, any
square-integrable noise distribution $P_Z \in \mathcal{P}_2(\mathbb{R}^d)$ with covariance
$S_Z = \mathrm{Cov}(P_Z) \succeq 0$, and any power budget $B \in \mathbb{R}$, Gaussian noise
$\mathcal{N}(0, S_Z)$ minimizes the capacity of the additive channel $Y = H X + Z$:
$$C_{\mathcal{N}(0, S_Z)}(B) \le C_{P_Z}(B).$$ -/
theorem gaussianChannelCapacity_le_additiveChannelCapacity (H : Matrix ι ι ℝ)
    {P_Z : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P_Z] (hZ : MemLp id 2 P_Z)
    (B : ℝ) :
    gaussianChannelCapacity H (TauCeti.covMatrix P_Z) B ≤
      additiveChannelCapacity H P_Z B := by
  refine iSup₂_le fun S hS ↦ iSup_le fun htr ↦ iSup₂_le fun δ hδ ↦ ?_
  let P_X := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  have htr_X : (TauCeti.covMatrix P_X).trace ≤ B := by
    rw [covMatrix_multivariateGaussian 0 hS]; exact htr
  have hSZ_δ : (TauCeti.covMatrix P_Z + δ • 1).PosDef := by
    rw [add_comm]
    exact (Matrix.PosDef.one.smul hδ).add_posSemidef (TauCeti.posSemidef_covMatrix P_Z hZ)
  have hdc := multivariateGaussian_le_additiveChannelMutualInfo_add_delta H hS hZ hδ
  rw [additiveChannelMutualInfo_multivariateGaussian H 0 hS hSZ_δ,
    add_comm (H * S * Hᵀ) (TauCeti.covMatrix P_Z + δ • 1)] at hdc
  exact hdc.trans (le_iSup₂_of_le P_X inferInstance
    (le_iSup₂_of_le IsGaussian.memLp_two_id htr_X le_rfl))

omit [DecidableEq ι] in
private lemma eq_dirac_of_covMatrix_eq_zero {P_X : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P_X] (hX : MemLp id 2 P_X) (hcov : TauCeti.covMatrix P_X = 0) :
    P_X = Measure.dirac (∫ x, x ∂P_X) := by
  set m := ∫ x, x ∂P_X
  have hzero : ∫ x, ‖x - m‖ ^ 2 ∂P_X = 0 := by
    rw [TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix P_X hX m,
      sub_self, norm_zero, zero_pow two_ne_zero, zero_add, hcov, Matrix.trace_zero]
  have hae : ∀ᵐ x ∂P_X, x = m := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      (hX.sub (memLp_const m)).norm.integrable_sq).mp hzero] with x hx
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))
  ext s hs
  rw [← lintegral_indicator_one hs, Measure.dirac_apply' m hs]
  have hcongr : (fun x : EuclideanSpace ℝ ι ↦ s.indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞) x) =ᵐ[P_X]
      fun _ ↦ s.indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞) m := by
    filter_upwards [hae] with x hx; rw [hx]
  rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]

private lemma additiveChannelMutualInfo_dirac_left (H : Matrix ι ι ℝ)
    (m : EuclideanSpace ℝ ι) (P_Z : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P_Z] :
    additiveChannelMutualInfo H (Measure.dirac m) P_Z = 0 := by
  let κ := additiveChannelKernel H P_Z
  have hcomp : κ ∘ₘ Measure.dirac m = κ m := Measure.dirac_bind κ.measurable m
  rw [additiveChannelMutualInfo_def, channelMutualInfo_eq_lintegral_klDiv,
    lintegral_dirac' _ (by
      simpa only [Kernel.const_apply] using
        ProbabilityTheory.Kernel.measurable_klDiv κ (Kernel.const _ (κ ∘ₘ Measure.dirac m))),
    hcomp, klDiv_self]

private lemma covMatrix_map_toEuclideanLin {κ : Type*} [Finite κ]
    {P_X : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P_X] (hX : MemLp id 2 P_X)
    (L : Matrix κ ι ℝ) :
    TauCeti.covMatrix (P_X.map L.toEuclideanLin) = L * TauCeti.covMatrix P_X * Lᵀ := by
  have := Fintype.ofFinite κ; classical
  have hproj (k : ι) : MemLp (fun x : EuclideanSpace ℝ ι ↦ x k) 2 P_X :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hX
  have hL_sum (i : κ) (x : EuclideanSpace ℝ ι) : (L.toEuclideanLin x) i = ∑ k : ι, L i k * x k := by
    simpa only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using
      congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) L x) i
  ext i j
  rw [TauCeti.covMatrix_apply,
    covariance_map (by fun_prop) (by fun_prop)
      (by fun_prop : Measurable L.toEuclideanLin).aemeasurable]
  change cov[fun x ↦ (L.toEuclideanLin x) i, fun x ↦ (L.toEuclideanLin x) j; P_X] = _
  simp_rw [hL_sum i, hL_sum j,
    covariance_fun_sum_fun_sum (fun k ↦ (hproj k).const_mul (L i k))
      (fun l ↦ (hproj l).const_mul (L j l)),
    Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, ← TauCeti.covMatrix_apply]; ring

private lemma mutualInfo_rect_eq_additiveChannelMutualInfo_one {κ : Type*} [Fintype κ]
    [DecidableEq κ] (H' : Matrix κ ι ℝ) (P_X : Measure (EuclideanSpace ℝ ι))
    (P_Z : Measure (EuclideanSpace ℝ κ)) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Z] :
    mutualInfo ((P_X.prod P_Z).map fun p ↦ (p.1, H'.toEuclideanLin p.1 + p.2)) =
      additiveChannelMutualInfo (1 : Matrix κ κ ℝ) (P_X.map H'.toEuclideanLin) P_Z := by
  classical
  let κ_1 := additiveChannelKernel (1 : Matrix κ κ ℝ) P_Z
  let κ_H' : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ) :=
    (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ ι) P_Z).map
      fun p ↦ H'.toEuclideanLin p.1 + p.2
  have _ : IsMarkovKernel κ_H' := Kernel.IsMarkovKernel.map _ (by fun_prop)
  have hκ_apply (x : EuclideanSpace ℝ ι) : κ_H' x = κ_1 (H'.toEuclideanLin x) := by
    rw [additiveChannelKernel_apply]; dsimp [κ_H']
    rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
    have hdir : (Measure.dirac x).prod P_Z = P_Z.map (Prod.mk x) := by
      refine Measure.prod_eq fun s t hs ht ↦ ?_
      rw [Measure.map_apply (by fun_prop) (hs.prod ht),
        show Prod.mk x ⁻¹' (s ×ˢ t) = if x ∈ s then t else ∅ by
          ext z; by_cases hx : x ∈ s <;> simp [hx], Measure.dirac_apply' x hs]
      by_cases hx : x ∈ s <;> simp [hx]
    rw [hdir, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext z; simp [Matrix.toLpLin_one]
  have hcp : P_X ⊗ₘ κ_H' = (P_X.prod P_Z).map fun p ↦ (p.1, H'.toEuclideanLin p.1 + p.2) := by
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply (by fun_prop) hs,
      Measure.prod_apply (hs.preimage (by fun_prop))]
    refine lintegral_congr fun x ↦ ?_
    rw [hκ_apply x, additiveChannelKernel_apply,
      Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
    simp only [Matrix.toLpLin_one, LinearMap.id_coe, id_eq]; rfl
  have hcomp : κ_H' ∘ₘ P_X = κ_1 ∘ₘ (P_X.map H'.toEuclideanLin) := by
    ext s hs
    rw [Measure.bind_apply hs κ_H'.aemeasurable, Measure.bind_apply hs κ_1.aemeasurable,
      lintegral_map (Kernel.measurable_coe κ_1 hs) (by fun_prop)]
    exact lintegral_congr fun x ↦ by rw [hκ_apply]
  rw [← hcp, ← channelMutualInfo_def, additiveChannelMutualInfo_def,
    channelMutualInfo_eq_lintegral_klDiv P_X κ_H',
    channelMutualInfo_eq_lintegral_klDiv (P_X.map H'.toEuclideanLin) κ_1, hcomp,
    lintegral_map (by
      simpa only [Kernel.const_apply] using
        ProbabilityTheory.Kernel.measurable_klDiv κ_1
          (Kernel.const _ (κ_1 ∘ₘ (P_X.map H'.toEuclideanLin)))) (by fun_prop)]
  exact lintegral_congr fun x ↦ by rw [hκ_apply]

private lemma additiveChannelMutualInfo_le_gaussianChannelCapacity_of_ker_sub
    (H : Matrix ι ι ℝ) {SZ : Matrix ι ι ℝ} (hSZ : SZ.PosSemidef)
    (hsub : ∀ v : ι → ℝ, SZ *ᵥ v = 0 → Hᵀ *ᵥ v = 0)
    {P_X : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P_X] (hX : MemLp id 2 P_X)
    {B : ℝ} (htr : (TauCeti.covMatrix P_X).trace ≤ B) :
    additiveChannelMutualInfo H P_X (multivariateGaussian 0 SZ) ≤
      gaussianChannelCapacity H SZ B := by
  classical
  let hH : SZ.IsHermitian := hSZ.isHermitian
  let U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  let lam : ι → ℝ := hH.eigenvalues
  have hU_mul : U * Uᵀ = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop)
  have hUT_mul : Uᵀ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop)
  have hSZ_spec : SZ = U * Matrix.diagonal lam * Uᵀ := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.id_comp] using hH.spectral_theorem
  let ι_pos := {i : ι // 0 < lam i}
  let ι_zero := {i : ι // ¬ 0 < lam i}
  let P : Matrix ι_pos ι ℝ := Matrix.of fun a j ↦ U j a.1
  let SZ_pos : Matrix ι_pos ι_pos ℝ := Matrix.diagonal fun a ↦ lam a.1
  have hSZ_pos : SZ_pos.PosDef := Matrix.PosDef.diagonal fun a ↦ a.2
  have hlam_zero (i : ι) (hi : ¬ 0 < lam i) : lam i = 0 :=
    le_antisymm (not_lt.mp hi) (hSZ.eigenvalues_nonneg i)
  have hSZ_factor : Pᵀ * SZ_pos * P = SZ := by
    rw [hSZ_spec]; ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, P, SZ_pos,
      Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    trans ∑ i ∈ Finset.univ.filter (fun i : ι ↦ 0 < lam i), U j i * lam i * U k i
    · exact (Finset.sum_subtype (Finset.univ.filter fun i : ι ↦ 0 < lam i)
        (p := fun i : ι ↦ 0 < lam i) (f := fun i ↦ U j i * lam i * U k i) (fun _ ↦ by simp)).symm
    · refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hlam_zero i hi, mul_zero, zero_mul]
  have hUT_H_zero (i : ι) (hi : ¬ 0 < lam i) (k : ι) : (Uᵀ * H) i k = 0 := by
    let u : ι → ℝ := fun j ↦ U j i
    have hUu : U *ᵥ Pi.single i (1 : ℝ) = u := by
      ext j; simp [u, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hSZu : SZ *ᵥ u = 0 := by
      rw [hSZ_spec, ← hUu, Matrix.mulVec_mulVec, Matrix.mul_assoc (U * Matrix.diagonal lam),
        hUT_mul, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      have h0 : Matrix.diagonal lam *ᵥ Pi.single i (1 : ℝ) = 0 := by
        ext m; rw [Matrix.mulVec_diagonal]; by_cases hm : m = i
        · subst hm; simp [hlam_zero m hi]
        · simp [hm]
      rw [h0, Matrix.mulVec_zero]
    have hHtu := congrFun (hsub u hSZu) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Pi.zero_apply, u] at hHtu ⊢
    simpa only [mul_comm] using hHtu
  let H' : Matrix ι_pos ι ℝ := P * H
  have hH_factor : Pᵀ * H' = H := by
    ext j k
    simp only [H', Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply]
    have hsum : ∑ a : ι_pos, U j a.1 * ∑ l : ι, U l a.1 * H l k =
        ∑ i : ι, U j i * (Uᵀ * H) i k := by
      change ∑ a : ι_pos, U j a.1 * (Uᵀ * H) a.1 k = _
      trans ∑ i ∈ Finset.univ.filter (fun i : ι ↦ 0 < lam i), U j i * (Uᵀ * H) i k
      · exact (Finset.sum_subtype (Finset.univ.filter fun i : ι ↦ 0 < lam i)
          (p := fun i : ι ↦ 0 < lam i) (f := fun i ↦ U j i * (Uᵀ * H) i k)
          (fun _ ↦ by simp)).symm
      · refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [hUT_H_zero i hi k, mul_zero]
    rw [hsum]
    exact congrFun (congrFun (by rw [← Matrix.mul_assoc, hU_mul, Matrix.one_mul] :
      U * (Uᵀ * H) = H) j) k
  set P_Zpos := multivariateGaussian (0 : EuclideanSpace ℝ ι_pos) SZ_pos
  have hZ_map : multivariateGaussian 0 SZ = P_Zpos.map Pᵀ.toEuclideanLin := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ι_pos) hSZ_pos.posSemidef Pᵀ 0
    simp only [map_zero, add_zero, Matrix.transpose_transpose, hSZ_factor] at h
    exact h.symm
  let ρ_pos := (P_X.prod P_Zpos).map fun p ↦ (p.1, H'.toEuclideanLin p.1 + p.2)
  have hjoint : additiveChannelJoint H P_X (multivariateGaussian 0 SZ) =
      ρ_pos.map (Prod.map id Pᵀ.toEuclideanLin) := by
    rw [additiveChannelJoint_def, hZ_map]
    nth_rw 1 [← Measure.map_id (μ := P_X)]
    rw [Measure.map_prod_map P_X P_Zpos measurable_id (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext p
    simp only [Function.comp_apply, Prod.map, id_eq, map_add, ← hH_factor]
    congr 1; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hmi_le : additiveChannelMutualInfo H P_X (multivariateGaussian 0 SZ) ≤
      additiveChannelMutualInfo (1 : Matrix ι_pos ι_pos ℝ)
        (P_X.map H'.toEuclideanLin) P_Zpos := by
    rw [additiveChannelMutualInfo_eq_mutualInfo, hjoint,
      ← mutualInfo_rect_eq_additiveChannelMutualInfo_one H' P_X P_Zpos]
    exact mutualInfo_map_prodMap_le ρ_pos measurable_id (by fun_prop)
  set S := TauCeti.covMatrix P_X
  have hS : S.PosSemidef := TauCeti.posSemidef_covMatrix P_X hX
  have hHS' : (H' * S * H'ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same H'
  have hX' : MemLp id 2 (P_X.map H'.toEuclideanLin) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr
      (H'.toEuclideanLin.toContinuousLinearMap.comp_memLp' hX)
  have hgauss_le : additiveChannelMutualInfo (1 : Matrix ι_pos ι_pos ℝ)
        (P_X.map H'.toEuclideanLin) P_Zpos ≤
      ENNReal.ofReal (2⁻¹ * Real.log ((SZ_pos + H' * S * H'ᵀ).det / SZ_pos.det)) := by
    have h1 := additiveChannelMutualInfo_le_multivariateGaussian
      (1 : Matrix ι_pos ι_pos ℝ) hX' hSZ_pos
    rw [covMatrix_map_toEuclideanLin hX H',
      additiveChannelMutualInfo_multivariateGaussian 1 0 hHS' hSZ_pos] at h1
    simpa only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, add_comm (H' * S * H'ᵀ)]
      using h1
  refine (hmi_le.trans hgauss_le).trans
    (ofReal_half_log_det_div_le_of_forall_pos hSZ_pos hHS' fun δ hδ ↦ ?_)
  let e : ι_pos ⊕ ι_zero ≃ ι := Equiv.sumCompl fun i : ι ↦ 0 < lam i
  have he_inl (a : ι_pos) : e (Sum.inl a) = a.1 := rfl
  have he_inr (b : ι_zero) : e (Sum.inr b) = b.1 := rfl
  have hUT_H_sum (i : ι) (hi : ¬ 0 < lam i) (k : ι) : ∑ j : ι, U j i * H j k = 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using hUT_H_zero i hi k
  have hU_det_sq : U.det * U.det = 1 := by
    nth_rw 1 [← Matrix.det_transpose U]; rw [← Matrix.det_mul, hUT_mul, Matrix.det_one]
  have hconj_det (A : Matrix ι ι ℝ) : (Uᵀ * A * U).det = A.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm, hU_det_sq, one_mul]
  have hblock_den : (Uᵀ * (SZ + δ • 1) * U).reindex e.symm e.symm =
      Matrix.fromBlocks (SZ_pos + δ • 1) 0 0 (δ • (1 : Matrix ι_zero ι_zero ℝ)) := by
    have hdiag : Uᵀ * (SZ + δ • 1) * U = Matrix.diagonal lam + δ • 1 := by
      rw [hSZ_spec, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hUT_mul]
      have hmid : Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U = Matrix.diagonal lam := by
        calc Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U
            = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal lam := by rw [hUT_mul, Matrix.one_mul, Matrix.mul_one]
      rw [hmid]
    rw [hdiag]; ext (a | a) (b | b)
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, he_inl,
        Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
        Matrix.one_apply, SZ_pos, Subtype.coe_inj]
    · simp [e]
    · simp [e]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, he_inr,
        Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
        Matrix.one_apply, Subtype.coe_inj, hlam_zero a.1 a.2, ite_self, zero_add]
  have hblock_num : (Uᵀ * (SZ + δ • 1 + H * S * Hᵀ) * U).reindex e.symm e.symm =
      Matrix.fromBlocks (SZ_pos + δ • 1 + H' * S * H'ᵀ) 0 0
        (δ • (1 : Matrix ι_zero ι_zero ℝ)) := by
    have hsplit : Uᵀ * (SZ + δ • 1 + H * S * Hᵀ) * U =
        Uᵀ * (SZ + δ • 1) * U + (Uᵀ * H) * S * (Uᵀ * H)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]; noncomm_ring
    have hquad_block : ((Uᵀ * H) * S * (Uᵀ * H)ᵀ).reindex e.symm e.symm =
        Matrix.fromBlocks (H' * S * H'ᵀ) 0 0 0 := by
      ext (a | a) (b | b)
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, he_inl,
          Matrix.fromBlocks_apply₁₁, Matrix.mul_apply, Matrix.transpose_apply, H', P,
          Matrix.of_apply]
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, he_inl, he_inr,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hUT_H_sum b.1 b.2 k, mul_zero]
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, he_inr, he_inl,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_eq_zero fun k _ ↦ by
          rw [Finset.sum_eq_zero fun l _ ↦ by rw [hUT_H_sum a.1 a.2 l, zero_mul], zero_mul]
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, he_inr,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hUT_H_sum b.1 b.2 k, mul_zero]
    rw [hsplit]
    have hre : (Uᵀ * (SZ + δ • 1) * U + (Uᵀ * H) * S * (Uᵀ * H)ᵀ).reindex e.symm e.symm =
        (Uᵀ * (SZ + δ • 1) * U).reindex e.symm e.symm +
          ((Uᵀ * H) * S * (Uᵀ * H)ᵀ).reindex e.symm e.symm := by
      ext i j; simp
    rw [hre, hblock_den, hquad_block, Matrix.fromBlocks_add, add_zero, add_zero, add_zero]
  have hden_eq : (SZ + δ • 1).det =
      (SZ_pos + δ • 1).det * (δ • (1 : Matrix ι_zero ι_zero ℝ)).det := by
    rw [← hconj_det, ← Matrix.det_reindex_self e.symm, hblock_den, Matrix.det_fromBlocks_zero₁₂]
  have hnum_eq : (SZ + δ • 1 + H * S * Hᵀ).det =
      (SZ_pos + δ • 1 + H' * S * H'ᵀ).det * (δ • (1 : Matrix ι_zero ι_zero ℝ)).det := by
    rw [← hconj_det, ← Matrix.det_reindex_self e.symm, hblock_num, Matrix.det_fromBlocks_zero₁₂]
  have hδ_ne : (δ • (1 : Matrix ι_zero ι_zero ℝ)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]; exact pow_ne_zero _ hδ.ne'
  have hratio : (SZ_pos + δ • 1 + H' * S * H'ᵀ).det / (SZ_pos + δ • 1).det =
      (SZ + δ • 1 + H * S * Hᵀ).det / (SZ + δ • 1).det := by
    rw [hnum_eq, hden_eq, mul_div_mul_right _ _ hδ_ne]
  rw [hratio]
  exact le_gaussianChannelCapacity_of_pos H SZ hS htr hδ

/-- **Lemma B.1 (`\label{lem:multi_cap}`, `\eqref{eq:Cgauss}` Eq. `(45)`, `appendix.tex:65-72`)**:
for any channel matrix $H \in \mathbb{R}^{d \times d}$, positive-semidefinite Gaussian noise
covariance $S_Z \succeq 0$, and power budget $B \in \mathbb{R}$, the capacity-cost function of the
AWGN vector channel $Y = H X + Z_g$ with $Z_g \sim \mathcal{N}(0, S_Z)$ is given by
`gaussianChannelCapacity H SZ B`. -/
theorem additiveChannelCapacity_multivariateGaussian (H : Matrix ι ι ℝ) {SZ : Matrix ι ι ℝ}
    (hSZ : SZ.PosSemidef) (B : ℝ) :
    additiveChannelCapacity H (multivariateGaussian 0 SZ) B =
      gaussianChannelCapacity H SZ B := by
  apply le_antisymm
  · rcases lt_trichotomy B 0 with hB_neg | rfl | hB_pos
    · refine iSup₂_le fun P_X _ ↦ iSup₂_le fun hX htr ↦ ?_
      have hnn : 0 ≤ (TauCeti.covMatrix P_X).trace :=
        Finset.sum_nonneg fun _ _ ↦ (TauCeti.posSemidef_covMatrix P_X hX).diag_nonneg
      linarith
    · refine iSup₂_le fun P_X _ ↦ iSup₂_le fun hX htr ↦ ?_
      have hcov0 := posSemidef_eq_zero_of_trace_le_zero (TauCeti.posSemidef_covMatrix P_X hX) htr
      rw [eq_dirac_of_covMatrix_eq_zero hX hcov0, additiveChannelMutualInfo_dirac_left]
      exact bot_le
    · by_cases hsub : ∀ v : ι → ℝ, SZ *ᵥ v = 0 → Hᵀ *ᵥ v = 0
      · exact iSup₂_le fun P_X _ ↦ iSup₂_le fun hX htr ↦
          additiveChannelMutualInfo_le_gaussianChannelCapacity_of_ker_sub H hSZ hsub hX htr
      · push Not at hsub
        obtain ⟨v, hv, hHv⟩ := hsub
        rw [gaussianChannelCapacity_eq_top_of_ker_not_sub H hB_pos hSZ hv hHv]
        exact le_top
  · have hle := gaussianChannelCapacity_le_additiveChannelCapacity H
      (P_Z := multivariateGaussian 0 SZ) IsGaussian.memLp_two_id B
    rwa [covMatrix_multivariateGaussian 0 hSZ] at hle

/-- Second-moment power-constraint form of Lemma B.1 (`\label{lem:multi_cap}`, Eq. `(45)`). -/
theorem additiveChannelCapacityMoment_multivariateGaussian (H : Matrix ι ι ℝ) {SZ : Matrix ι ι ℝ}
    (hSZ : SZ.PosSemidef) (B : ℝ) :
    additiveChannelCapacityMoment H (multivariateGaussian 0 SZ) B =
      gaussianChannelCapacity H SZ B := by
  rw [additiveChannelCapacityMoment_eq_additiveChannelCapacity,
    additiveChannelCapacity_multivariateGaussian H hSZ B]

/-- **Whitened determinant identity in the proof of Lemma B.1 (`\eqref{eq:idk}` Eq. `(47)`,
`appendix.tex:78-84`)**: for any positive-definite noise covariance $S_Z \succ 0$, channel matrix
$H \in \mathbb{R}^{d \times d}$, and input covariance $S \in \mathbb{R}^{d \times d}$,
$$\det\!\left(I + S_Z^{-1/2} H S H^T S_Z^{-1/2}\right) =
  \frac{\det(S_Z + H S H^T)}{\det S_Z}.$$ -/
theorem det_one_add_inv_sqrt_mul_eq_det_add_div (H S : Matrix ι ι ℝ) {SZ : Matrix ι ι ℝ}
    (hSZ : SZ.PosDef) :
    (1 + (CFC.sqrt SZ)⁻¹ * H * S * Hᵀ * (CFC.sqrt SZ)⁻¹).det =
      (SZ + H * S * Hᵀ).det / SZ.det := by
  set L := CFC.sqrt SZ
  have hLL : L * L = SZ := CFC.sqrt_mul_sqrt_self SZ hSZ.posSemidef.nonneg
  have hL_det_sq : L.det * L.det = SZ.det := by rw [← Matrix.det_mul, hLL]
  have hL_ne : L.det ≠ 0 := fun h0 ↦ hSZ.det_pos.ne' (by rw [← hL_det_sq, h0, mul_zero])
  have hprod : L * (1 + L⁻¹ * H * S * Hᵀ * L⁻¹) * L = SZ + H * S * Hᵀ := by
    calc L * (1 + L⁻¹ * H * S * Hᵀ * L⁻¹) * L
        = L * L + (L * L⁻¹) * (H * S * Hᵀ) * (L⁻¹ * L) := by noncomm_ring
      _ = SZ + H * S * Hᵀ := by
          rw [hLL, Matrix.mul_nonsing_inv L (isUnit_iff_ne_zero.mpr hL_ne),
            Matrix.nonsing_inv_mul L (isUnit_iff_ne_zero.mpr hL_ne), Matrix.one_mul, Matrix.mul_one]
  have hdet : (SZ + H * S * Hᵀ).det = (1 + L⁻¹ * H * S * Hᵀ * L⁻¹).det * SZ.det := by
    rw [← hprod, Matrix.det_mul, Matrix.det_mul, mul_right_comm, mul_comm, hL_det_sq]
  rw [hdet, mul_div_cancel_right₀ _ hSZ.det_pos.ne']

/-- **Counterexample to the omitted factor $\frac{1}{2}$ in compiled Eqs. `(17)` and `(45)–(47)`
(`preliminaries.tex:171`, `appendix.tex:69, 76, 80`)**: in compiled Eqs. `(17)` and `(45)–(47)`,
the prefactor $\frac{1}{2}$ before $\log$ is omitted (whereas it is present in the scalar formula
Eq. `(20)` `\eqref{eq:scalar_cap_w2}` and in Appendix A Eq. `(40)` `\eqref{eq:gaussian_mutual}`).
For $d = 1$ (`Fin 1`), $H = I_1$, $S_Z = I_1$, and $B = 1$, the true AWGN channel capacity is
$\frac{1}{2} \log 2$, strictly smaller than the literal un-halved formula $\log 2$. -/
theorem lemma_B_1_missing_half_factor_counterexample :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let SZ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : ℝ := 1
    additiveChannelCapacity H (multivariateGaussian 0 SZ) B =
      ENNReal.ofReal (2⁻¹ * Real.log 2) ∧
    (⨆ (S : Matrix (Fin 1) (Fin 1) ℝ) (_ : S.PosSemidef) (_ : S.trace ≤ B),
      ENNReal.ofReal (Real.log ((SZ + H * S * Hᵀ).det / SZ.det))) =
      ENNReal.ofReal (Real.log 2) ∧
    additiveChannelCapacity H (multivariateGaussian 0 SZ) B ≠
      (⨆ (S : Matrix (Fin 1) (Fin 1) ℝ) (_ : S.PosSemidef) (_ : S.trace ≤ B),
        ENNReal.ofReal (Real.log ((SZ + H * S * Hᵀ).det / SZ.det))) := by
  dsimp only
  have htr1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).trace ≤ 1 := by simp
  have hval : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 * 1 * 1ᵀ).det /
      (1 : Matrix (Fin 1) (Fin 1) ℝ).det = 2 := by simp; norm_num
  have htrue : additiveChannelCapacity (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 =
      ENNReal.ofReal (2⁻¹ * Real.log 2) := by
    rw [additiveChannelCapacity_multivariateGaussian 1 Matrix.PosSemidef.one 1,
      gaussianChannelCapacity_eq_of_posDef 1 Matrix.PosDef.one 1]
    apply le_antisymm
    · refine iSup₂_le fun S hS ↦ iSup_le fun htr ↦ ENNReal.ofReal_le_ofReal ?_
      have hs_le : S 0 0 ≤ 1 := by simpa [Matrix.trace] using htr
      have hs_nn : 0 ≤ S 0 0 := hS.diag_nonneg (i := 0)
      have hdet : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 * S * 1ᵀ).det /
          (1 : Matrix (Fin 1) (Fin 1) ℝ).det = 1 + S 0 0 := by simp
      rw [hdet]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by positivity)
    · rw [← hval]; exact le_iSup₂_of_le 1 Matrix.PosSemidef.one (le_iSup_of_le htr1 le_rfl)
  have hlit : (⨆ (S : Matrix (Fin 1) (Fin 1) ℝ) (_ : S.PosSemidef) (_ : S.trace ≤ (1 : ℝ)),
      ENNReal.ofReal (Real.log (((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 * S * 1ᵀ).det /
        (1 : Matrix (Fin 1) (Fin 1) ℝ).det))) = ENNReal.ofReal (Real.log 2) := by
    apply le_antisymm
    · refine iSup₂_le fun S hS ↦ iSup_le fun htr ↦ ENNReal.ofReal_le_ofReal ?_
      have hs_le : S 0 0 ≤ 1 := by simpa [Matrix.trace] using htr
      have hs_nn : 0 ≤ S 0 0 := hS.diag_nonneg (i := 0)
      have hdet : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 * S * 1ᵀ).det /
          (1 : Matrix (Fin 1) (Fin 1) ℝ).det = 1 + S 0 0 := by simp
      rw [hdet]
      exact Real.log_le_log (by linarith) (by linarith)
    · rw [← hval]; exact le_iSup₂_of_le 1 Matrix.PosSemidef.one (le_iSup_of_le htr1 le_rfl)
  refine ⟨htrue, hlit, ?_⟩
  rw [htrue, hlit]
  exact ((ENNReal.ofReal_lt_ofReal_iff (Real.log_pos one_lt_two)).mpr
    (by linarith [Real.log_pos one_lt_two])).ne

/-- Measure-level statement of Lemma B.2 (`\label{lem:B1}`, `\eqref{eq:41}` Eq. `(48)`):
for every square-integrable noise distribution $P_Z \in \mathcal{P}_2(\mathbb{R}^d)$,
$C_{\mathcal{N}(0, \mathrm{Cov}(P_Z))}(B) \le C_{P_Z}(B)$, with equality when
$P_Z = \mathcal{N}(0, S_Z)$. -/
theorem additiveChannelCapacity_multivariateGaussian_le (H : Matrix ι ι ℝ)
    {P_Z : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P_Z] (hZ : MemLp id 2 P_Z)
    (B : ℝ) :
    additiveChannelCapacity H (multivariateGaussian 0 (TauCeti.covMatrix P_Z)) B ≤
      additiveChannelCapacity H P_Z B := by
  rw [additiveChannelCapacity_multivariateGaussian H (TauCeti.posSemidef_covMatrix P_Z hZ) B]
  exact gaussianChannelCapacity_le_additiveChannelCapacity H hZ B

/-! ### 3. Lemma II.4 (`\label{lem:cdual}`) and Theorem II.3 (`\label{th:main_cap}`) -/

/-- **Lemma II.4 Equivalence (`\label{lem:cdual}`, `\eqref{eq:comp_cap_dual_lemm}` Eq. `(19)` =
`\eqref{eq:app_cap_dual}` Eq. `(52)`, `preliminaries.tex:190-204`, `appendix.tex:113-118`)**: for
any square-integrable nominal noise distribution $P_\circ \in \mathcal{P}_2(\mathbb{R}^d)$ and any
radius $r \ge 0$, the Markov-kernel transport dual compound capacity `\eqref{eq:comp_cap_dual_lemm}`
equals the Wasserstein-ball dual compound capacity `\eqref{eq:app_cap_dual}`. -/
theorem markovDualCompoundCapacity_eq_dualCompoundCapacity (H : Matrix ι ι ℝ)
    {P₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P₀] (hP₀ : MemLp id 2 P₀)
    {r : ℝ} (hr : 0 ≤ r) (B : ℝ) :
    markovDualCompoundCapacity H P₀ r B = dualCompoundCapacity H P₀ r B := by
  apply le_antisymm
  · refine le_iInf₂ fun P_Z hPZ ↦ le_iInf fun hW ↦ ?_
    have hZ : MemLp id 2 P_Z := memLp_two_of_wassersteinEDist_le hP₀ hW
    obtain ⟨κ₀, hκ₀, rfl, hint, hdist⟩ :=
      (wassersteinEDist_le_iff_exists_markovKernel hP₀ hr).mp hW
    rw [← additiveChannelCapacityMoment_eq_additiveChannelCapacity H (κ₀ ∘ₘ P₀) B]
    exact iInf₂_le_of_le κ₀ hκ₀ (iInf₂_le_of_le hZ ⟨hint, hdist⟩ le_rfl)
  · refine le_iInf₂ fun κ₀ hκ₀ ↦ le_iInf₂ fun _ ⟨hint, hdist⟩ ↦ ?_
    have hW := (wassersteinEDist_le_iff_exists_markovKernel hP₀ hr).mpr ⟨κ₀, hκ₀, rfl, hint, hdist⟩
    rw [additiveChannelCapacityMoment_eq_additiveChannelCapacity H (κ₀ ∘ₘ P₀) B]
    exact iInf₂_le_of_le (κ₀ ∘ₘ P₀) inferInstance (iInf_le_of_le hW le_rfl)

/-- **Weak minimax duality for compound channel capacity**
(`\eqref{eq:wccap}` Eq. `(14)` vs `\eqref{eq:app_cap_dual}` Eq. `(52)`): the primal max-min
compound capacity $\sup_{P_X} \inf_{P_Z}$ is bounded above by the dual min-max compound capacity
$\inf_{P_Z} \sup_{P_X}$. -/
theorem primalCompoundCapacity_le_dualCompoundCapacity (H : Matrix ι ι ℝ)
    (P₀ : Measure (EuclideanSpace ℝ ι)) (r B : ℝ) :
    primalCompoundCapacity H P₀ r B ≤ dualCompoundCapacity H P₀ r B :=
  iSup₂_le fun P_X hPX ↦ iSup₂_le fun hX htr ↦ le_iInf₂ fun P_Z hPZ ↦ le_iInf fun hW ↦
    (iInf₂_le_of_le P_Z hPZ (iInf_le_of_le hW le_rfl)).trans
      (le_iSup₂_of_le P_X hPX (le_iSup₂_of_le hX htr le_rfl))

/-- **Zero-radius reduction for dual compound capacity**: when $r = 0$, the dual compound capacity
reduces to the single-channel capacity $C_{P_\circ}(B)$ for every probability measure $P_\circ$. -/
@[simp]
theorem dualCompoundCapacity_zero (H : Matrix ι ι ℝ)
    {P₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P₀] (B : ℝ) :
    dualCompoundCapacity H P₀ 0 B = additiveChannelCapacity H P₀ B := by
  apply le_antisymm
  · exact iInf₂_le_of_le P₀ inferInstance
      (iInf_le_of_le (by simp [TauCeti.wassersteinEDist_self]) le_rfl)
  · refine le_iInf₂ fun P_Z _ ↦ le_iInf fun hW ↦ ?_
    simp only [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hW
    rw [TauCeti.eq_of_wassersteinEDist_eq_zero two_ne_zero P_Z P₀ hW]

/-- **Zero-radius reduction for primal compound capacity**: when $r = 0$, the primal compound
capacity also reduces to $C_{P_\circ}(B)$ for every probability measure $P_\circ$. -/
@[simp]
theorem primalCompoundCapacity_zero (H : Matrix ι ι ℝ)
    {P₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P₀] (B : ℝ) :
    primalCompoundCapacity H P₀ 0 B = additiveChannelCapacity H P₀ B := by
  apply le_antisymm
  · simpa only [dualCompoundCapacity_zero H B] using
      primalCompoundCapacity_le_dualCompoundCapacity H P₀ 0 B
  · refine iSup₂_le fun P_X hPX ↦ iSup₂_le fun hX htr ↦ ?_
    have hval : (⨅ (P_Z : Measure (EuclideanSpace ℝ ι)) (_ : IsProbabilityMeasure P_Z)
        (_ : TauCeti.wassersteinEDist 2 P_Z P₀ ≤ ENNReal.ofReal 0),
        additiveChannelMutualInfo H P_X P_Z) = additiveChannelMutualInfo H P_X P₀ :=
      le_antisymm (iInf₂_le_of_le P₀ inferInstance
          (iInf_le_of_le (by simp [TauCeti.wassersteinEDist_self]) le_rfl))
        (le_iInf₂ fun P_Z _ ↦ le_iInf fun hW ↦ by
          simp only [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hW
          rw [TauCeti.eq_of_wassersteinEDist_eq_zero two_ne_zero P_Z P₀ hW])
    rw [← hval]
    exact le_iSup₂_of_le P_X hPX (le_iSup₂_of_le hX htr le_rfl)

/-- **Clarification of Lemma II.4 (`\label{lem:cdual}`, `preliminaries.tex:199`)**: the remark
*"where the $\inf$ is achieved by a Gaussian noise distribution"* requires a Gaussian nominal
center $P_\circ$ (as in Theorem II.3). For the symmetric two-point nominal distribution
$P_\circ = \frac{1}{2} \delta_{-e_0} + \frac{1}{2} \delta_{e_0} \in \mathcal{P}_2(\mathbb{R})$
on `Fin 1` at radius $r = 0$, the ambiguity ball $\{P_Z \mid \mathrm{W}_2(P_Z, P_\circ) \le 0\} =
\{P_\circ\}$ contains no Gaussian distribution $\mathcal{N}(m, S)$. -/
theorem lemma_II_4_non_gaussian_center_no_gaussian_in_ball :
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let P₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (-e₀) + (2⁻¹ : ℝ≥0∞) • Measure.dirac e₀
    IsProbabilityMeasure P₀ ∧ MemLp id 2 P₀ ∧
      ∀ (m : EuclideanSpace ℝ (Fin 1)) (S : Matrix (Fin 1) (Fin 1) ℝ),
        ¬ (TauCeti.wassersteinEDist 2 (multivariateGaussian m S) P₀ ≤ ENNReal.ofReal 0) := by
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let P₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (-e₀) + (2⁻¹ : ℝ≥0∞) • Measure.dirac e₀
  have hinv_ne_top : (2⁻¹ : ℝ≥0∞) ≠ ∞ := ENNReal.inv_ne_top.mpr two_ne_zero
  have hprob : IsProbabilityMeasure P₀ := ⟨by
    dsimp [P₀]; simp [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  have hmem : MemLp id 2 P₀ :=
    ((memLp_dirac (p := 2) (by simp : ‖id (-e₀)‖ₑ < ∞)).smul_measure hinv_ne_top).add_measure
      ((memLp_dirac (p := 2) (by simp : ‖id e₀‖ₑ < ∞)).smul_measure hinv_ne_top)
  refine ⟨hprob, hmem, fun m S hW ↦ ?_⟩
  simp only [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hW
  have heq : multivariateGaussian m S = P₀ :=
    TauCeti.eq_of_wassersteinEDist_eq_zero two_ne_zero _ _ hW
  have hne : (-e₀) ≠ e₀ := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h; norm_num [e₀] at h0
  have hP₀_atom : P₀ {e₀} = 2⁻¹ := by
    dsimp [P₀]; simp [Measure.dirac_apply' _ (measurableSet_singleton e₀), hne.symm]
  have hdirac_contra : ∀ μ : Measure (EuclideanSpace ℝ (Fin 1)),
      μ = Measure.dirac m → μ = P₀ → False := fun μ hdir hP ↦ by
    have h := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 1)) ↦ ν {e₀}) (hdir.symm.trans hP)
    rw [Measure.dirac_apply' _ (measurableSet_singleton e₀), hP₀_atom] at h
    by_cases hm : m = e₀
    · simp only [Set.mem_singleton_iff, hm, Set.indicator_of_mem, Pi.one_apply] at h
      have := congrArg ENNReal.toReal h; norm_num at this
    · simp only [Set.mem_singleton_iff, hm, not_false_eq_true, Set.indicator_of_notMem] at h
      exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top h.symm
  by_cases hS : S.PosSemidef
  · rcases eq_or_lt_of_le (hS.diag_nonneg (i := (0 : Fin 1))) with hs0 | hs_pos
    · have hS0 : S = 0 := by ext i j; fin_cases i; fin_cases j; exact hs0.symm
      exact hdirac_contra _ (by rw [hS0, TauCeti.Probability.multivariateGaussian_zero_right]) heq
    · have hSpd : S.PosDef :=
        hS.posDef_iff_det_ne_zero.mpr (by simpa [Matrix.det_fin_one] using hs_pos.ne')
      have h0 : multivariateGaussian m S {e₀} = 0 := by
        rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hSpd m,
          withDensity_apply _ (measurableSet_singleton e₀),
          setLIntegral_measure_zero _ _ (measure_singleton e₀)]
      rw [heq, hP₀_atom] at h0
      exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top h0
  · exact hdirac_contra _ (ProbabilityTheory.multivariateGaussian_of_not_posSemidef m hS) heq

/-- **Appendix B Eq. `(53)` (`\eqref{eq:gaussian_minimises_cap0}`, `appendix.tex:122`)**: by the
Gelbrich bound `\eqref{eq:w2bwineq}` (Eq. `(29)`), for any square-integrable nominal noise
distribution $P_\circ \in \mathcal{P}_2(\mathbb{R}^d)$ with covariance
$S_\circ = \mathrm{Cov}(P_\circ)$ and $r \ge 0$, the dual compound capacity is lower-bounded by
the infimum of $C_P(B)$ over all square-integrable probability measures $P$ with
$\mathrm{BW}(\mathrm{Cov}(P), S_\circ) \le r$. -/
theorem iInf_buresWasserstein_le_dualCompoundCapacity (H : Matrix ι ι ℝ)
    {P₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P₀] (hP₀ : MemLp id 2 P₀)
    {r : ℝ} (hr : 0 ≤ r) (B : ℝ) :
    (⨅ (P : Measure (EuclideanSpace ℝ ι)) (_ : IsProbabilityMeasure P) (_ : MemLp id 2 P)
      (_ : buresWasserstein (TauCeti.covMatrix P) (TauCeti.covMatrix P₀) ≤ r),
      additiveChannelCapacity H P B) ≤
      dualCompoundCapacity H P₀ r B := by
  refine le_iInf₂ fun P_Z hPZ ↦ le_iInf fun hW ↦ ?_
  have hZ : MemLp id 2 P_Z := memLp_two_of_wassersteinEDist_le hP₀ hW
  have hbw : buresWasserstein (TauCeti.covMatrix P_Z) (TauCeti.covMatrix P₀) ≤ r :=
    (ENNReal.ofReal_le_ofReal_iff hr).mp
      ((buresWasserstein_covMatrix_le_wassersteinEDist hZ hP₀).trans hW)
  exact iInf₂_le_of_le P_Z hPZ (iInf₂_le_of_le hZ hbw le_rfl)

/-- **Appendix B Eq. `(54)` (`\eqref{eq:gaussian_minimises_cap}`, `appendix.tex:123`)**: for any
square-integrable nominal noise distribution $P_\circ \in \mathcal{P}_2(\mathbb{R}^d)$ with
covariance $S_\circ = \mathrm{Cov}(P_\circ)$ and $r \ge 0$, combining Gelbrich's bound
`\eqref{eq:w2bwineq}` (Eq. `(29)`) and Lemma B.2 (`\label{lem:B1}`, Eq. `(48)`) gives the
converse lower bound
$$\inf_{\substack{S_Z \succeq 0 \colon \\ \mathrm{BW}(S_Z, S_\circ) \le r}}
  C_{\mathcal{N}(0, S_Z)}(B) \le C_{P_\circ}(B, r).$$ -/
theorem iInf_gaussianChannelCapacity_le_dualCompoundCapacity (H : Matrix ι ι ℝ)
    {P₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P₀] (hP₀ : MemLp id 2 P₀)
    {r : ℝ} (hr : 0 ≤ r) (B : ℝ) :
    (⨅ (SZ : Matrix ι ι ℝ) (_ : SZ.PosSemidef)
      (_ : buresWasserstein SZ (TauCeti.covMatrix P₀) ≤ r),
      gaussianChannelCapacity H SZ B) ≤
      dualCompoundCapacity H P₀ r B := by
  refine le_trans ?_ (iInf_buresWasserstein_le_dualCompoundCapacity H hP₀ hr B)
  refine le_iInf₂ fun P _ ↦ le_iInf₂ fun hP_mem hbw ↦ ?_
  exact (iInf₂_le_of_le (TauCeti.covMatrix P) (TauCeti.posSemidef_covMatrix P hP_mem)
    (iInf_le_of_le hbw le_rfl)).trans
    (gaussianChannelCapacity_le_additiveChannelCapacity H hP_mem B)

/-- **Theorem II.3 (`\label{th:main_cap}`, `\eqref{eq:capsup2}` Eq. `(18)`,
`preliminaries.tex:173-185`, `appendix.tex:111-128`)**: for a Gaussian nominal noise distribution
$P_\circ = \mathcal{N}(0, S_\circ)$ ($S_\circ \succeq 0$) and $r \ge 0$, the dual compound
capacity-cost function over the 2-Wasserstein ball equals the Bures–Wasserstein infimum of Gaussian
vector channel capacities:
$$C_{\mathcal{N}(0, S_\circ)}(B, r) =
  \inf_{\substack{S_Z \succeq 0 \colon \\ \mathrm{BW}(S_Z, S_\circ) \le r}}
  C_{\mathcal{N}(0, S_Z)}(B).$$ -/
theorem dualCompoundCapacity_multivariateGaussian_eq (H : Matrix ι ι ℝ)
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) {r : ℝ} (hr : 0 ≤ r) (B : ℝ) :
    dualCompoundCapacity H (multivariateGaussian 0 S₀) r B =
      ⨅ (SZ : Matrix ι ι ℝ) (_ : SZ.PosSemidef) (_ : buresWasserstein SZ S₀ ≤ r),
        gaussianChannelCapacity H SZ B := by
  apply le_antisymm
  · refine le_iInf₂ fun SZ hSZ ↦ le_iInf fun hbw ↦ ?_
    rw [← additiveChannelCapacity_multivariateGaussian H hSZ B]
    exact iInf₂_le_of_le (multivariateGaussian 0 SZ) inferInstance
      (iInf_le_of_le (gaussian_mem_wassersteinBall_of_buresWasserstein_le hSZ hS₀ hbw) le_rfl)
  · have hle := iInf_gaussianChannelCapacity_le_dualCompoundCapacity H
      (P₀ := multivariateGaussian 0 S₀) IsGaussian.memLp_two_id hr B
    rwa [covMatrix_multivariateGaussian 0 hS₀] at hle

/-- **Theorem II.3 Upper Bound for Primal Compound Capacity (`\label{th:main_cap}`,
`\eqref{eq:wccap}` Eq. `(14)`, `\eqref{eq:capsup2}` Eq. `(18)`)**: for
$P_\circ = \mathcal{N}(0, S_\circ)$ ($S_\circ \succeq 0$) and $r \ge 0$, the primal compound
capacity is bounded above by the Bures–Wasserstein infimum of Gaussian channel capacities. -/
theorem primalCompoundCapacity_multivariateGaussian_le (H : Matrix ι ι ℝ)
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) {r : ℝ} (hr : 0 ≤ r) (B : ℝ) :
    primalCompoundCapacity H (multivariateGaussian 0 S₀) r B ≤
      ⨅ (SZ : Matrix ι ι ℝ) (_ : SZ.PosSemidef) (_ : buresWasserstein SZ S₀ ≤ r),
        gaussianChannelCapacity H SZ B := by
  rw [← dualCompoundCapacity_multivariateGaussian_eq H hS₀ hr B]
  exact primalCompoundCapacity_le_dualCompoundCapacity H (multivariateGaussian 0 S₀) r B

/-! ### 4. Section II.B Scalar Case and Figure 1 (`\eqref{eq:scalar_cap_w2}`, Eqs. `(20)–(23)`) -/

/-- The **scalar Gaussian channel capacity-cost function** (`\eqref{eq:scalar_cap_w2}`, Eq. `(20)`):
$$C_{\mathcal{N}(0, \sigma^2)}(B) = \frac{1}{2} \log\!\left(1 + \frac{B}{\sigma^2}\right).$$ -/
def scalarGaussianCapacity (σsq B : ℝ) : ℝ :=
  2⁻¹ * Real.log (1 + B / σsq)

/-- Definitional unfolding of `scalarGaussianCapacity`. -/
theorem scalarGaussianCapacity_def (σsq B : ℝ) :
    scalarGaussianCapacity σsq B = 2⁻¹ * Real.log (1 + B / σsq) := rfl

/-- When $\sigma^2 > 0$ and $B \ge 0$, `scalarGaussianCapacity σsq B ≥ 0`. -/
theorem scalarGaussianCapacity_nonneg {σsq B : ℝ} (hσ : 0 < σsq) (hB : 0 ≤ B) :
    0 ≤ scalarGaussianCapacity σsq B := by
  rw [scalarGaussianCapacity_def]
  exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [div_nonneg hB hσ.le]))

/-- `scalarGaussianCapacity` is antitone in the noise variance $\sigma^2 \in (0, \infty)$ for
$B \ge 0$. -/
theorem scalarGaussianCapacity_anti_left {σ₁sq σ₂sq B : ℝ} (hσ₁ : 0 < σ₁sq) (hB : 0 ≤ B)
    (hle : σ₁sq ≤ σ₂sq) :
    scalarGaussianCapacity σ₂sq B ≤ scalarGaussianCapacity σ₁sq B := by
  rw [scalarGaussianCapacity_def, scalarGaussianCapacity_def]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log
    (by linarith [div_nonneg hB (hσ₁.trans_le hle).le])
    (by linarith [div_le_div_of_nonneg_left hB hσ₁ hle])) (by positivity)

/-- `scalarGaussianCapacity` is strictly antitone in $\sigma^2 \in (0, \infty)$ when $B > 0$. -/
theorem scalarGaussianCapacity_strictAnti_left {σ₁sq σ₂sq B : ℝ} (hσ₁ : 0 < σ₁sq) (hB : 0 < B)
    (hlt : σ₁sq < σ₂sq) :
    scalarGaussianCapacity σ₂sq B < scalarGaussianCapacity σ₁sq B := by
  rw [scalarGaussianCapacity_def, scalarGaussianCapacity_def]
  refine mul_lt_mul_of_pos_left (Real.log_lt_log
    (by linarith [div_pos hB (hσ₁.trans hlt)])
    (by linarith [div_lt_div_of_pos_left hB hσ₁ hlt])) (by positivity)

/-- **Dimension-$1$ consistency of `gaussianChannelCapacity` and `scalarGaussianCapacity`**
(connecting `\eqref{eq:Cgauss}` Eq. `(45)` and `\eqref{eq:scalar_cap_w2}` Eq. `(20)`): on `Fin 1`,
for $H = I_1$, $\sigma > 0$, and $B \ge 0$,
$$C_{\mathcal{N}(0, \sigma^2 I_1)}(B) =
  \mathrm{ENNReal.ofReal}\left(\frac{1}{2} \log\!\left(1 + \frac{B}{\sigma^2}\right)\right).$$ -/
theorem gaussianChannelCapacity_fin_one {σ B : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B) :
    gaussianChannelCapacity (1 : Matrix (Fin 1) (Fin 1) ℝ)
        ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) B =
      ENNReal.ofReal (scalarGaussianCapacity (σ ^ 2) B) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  rw [gaussianChannelCapacity_eq_of_posDef 1 (Matrix.PosDef.one.smul hσ2) B,
    scalarGaussianCapacity_def]
  apply le_antisymm
  · refine iSup₂_le fun S hS ↦ iSup_le fun htr ↦ ENNReal.ofReal_le_ofReal ?_
    have hs_le : S 0 0 ≤ B := by simpa [Matrix.trace] using htr
    have hs_nn : 0 ≤ S 0 0 := hS.diag_nonneg (i := 0)
    have hdet : (((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) + 1 * S * 1ᵀ).det /
        ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = 1 + S 0 0 / σ ^ 2 := by
      simp [add_div, div_self hσ2.ne']
    rw [hdet]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (by linarith [div_le_div_of_nonneg_right hs_le hσ2.le])) (by positivity)
  · let S : Matrix (Fin 1) (Fin 1) ℝ := B • 1
    rw [show 1 + B / σ ^ 2 = (((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) + 1 * S * 1ᵀ).det /
        ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det by
      dsimp [S]; simp [add_div, div_self hσ2.ne']]
    exact le_iSup₂_of_le S (Matrix.PosSemidef.one.smul hB) (le_iSup_of_le (by simp [S]) le_rfl)

/-- **Scalar Compound Capacity Infimum Formula (Eqs. `(21)–(23)`, `preliminaries.tex:212-216`,
repaired with $\sigma^2$ in the infimand and $\sigma_\circ + r$ in the closed form)**: for any
$\sigma_\circ > 0$, $r \ge 0$, and $B \ge 0$,
$$\inf_{\substack{\sigma > 0 \colon \\ |\sigma - \sigma_\circ| \le r}}
  \frac{1}{2} \log\!\left(1 + \frac{B}{\sigma^2}\right) =
  \frac{1}{2} \log\!\left(1 + \frac{B}{(\sigma_\circ + r)^2}\right).$$ -/
theorem scalarCompoundCapacity_inf_eq {σ₀ r B : ℝ} (hσ₀ : 0 < σ₀) (hr : 0 ≤ r) (hB : 0 ≤ B) :
    (⨅ (σ : ℝ) (_ : 0 < σ) (_ : |σ - σ₀| ≤ r),
      ENNReal.ofReal (scalarGaussianCapacity (σ ^ 2) B)) =
      ENNReal.ofReal (scalarGaussianCapacity ((σ₀ + r) ^ 2) B) := by
  apply le_antisymm
  · exact iInf₂_le_of_le (σ₀ + r) (by linarith)
      (iInf_le_of_le (by rw [add_sub_cancel_left, abs_of_nonneg hr]) le_rfl)
  · refine le_iInf₂ fun σ hσ ↦ le_iInf fun habs ↦ ENNReal.ofReal_le_ofReal ?_
    have hsq : σ ^ 2 ≤ (σ₀ + r) ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_pos hσ, abs_of_pos (by linarith)]; linarith [(abs_le.mp habs).2])
    exact scalarGaussianCapacity_anti_left (sq_pos_of_pos hσ) hB hsq

/-- **Scalar Dual Compound Capacity Closed Form (Eqs. `(21)–(23)`, `preliminaries.tex:212-216`)**:
on `Fin 1`, for $H = I_1$, Gaussian nominal center $P_\circ = \mathcal{N}(0, \sigma_\circ^2 I_1)$
with $\sigma_\circ > 0$, $r \ge 0$, and $B \ge 0$ (including $r \ge \sigma_\circ$, where zero noise
covariance $S_Z = 0$ lies inside the Bures–Wasserstein ball),
$$C_{\mathcal{N}(0, \sigma_\circ^2 I_1)}(B, r) =
  \mathrm{ENNReal.ofReal}\left(
    \frac{1}{2} \log\!\left(1 + \frac{B}{(\sigma_\circ + r)^2}\right)\right).$$ -/
theorem dualCompoundCapacity_fin_one_eq {σ₀ r B : ℝ} (hσ₀ : 0 < σ₀) (hr : 0 ≤ r) (hB : 0 ≤ B) :
    dualCompoundCapacity (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (multivariateGaussian 0 ((σ₀ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) r B =
      ENNReal.ofReal (scalarGaussianCapacity ((σ₀ + r) ^ 2) B) := by
  have hS₀ : ((σ₀ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ₀)
  rw [dualCompoundCapacity_multivariateGaussian_eq 1 hS₀ hr B]
  apply le_antisymm
  · have hσ_pos : 0 < σ₀ + r := by linarith
    let SZ : Matrix (Fin 1) (Fin 1) ℝ := ((σ₀ + r) ^ 2) • 1
    rw [← gaussianChannelCapacity_fin_one hσ_pos hB]
    exact iInf₂_le_of_le SZ (Matrix.PosSemidef.one.smul (sq_nonneg _))
      (iInf_le_of_le (by
        dsimp [SZ]
        rw [buresWasserstein_fin_one hσ_pos.le hσ₀.le, add_sub_cancel_left, abs_of_nonneg hr])
        le_rfl)
  · refine le_iInf₂ fun SZ hSZ ↦ le_iInf fun hbw ↦ ?_
    rcases eq_or_lt_of_le (hSZ.diag_nonneg (i := (0 : Fin 1))) with hs0 | hs_pos
    · rcases eq_or_lt_of_le hB with rfl | hB_pos
      · simp [scalarGaussianCapacity_def]
      · have hSZ0 : SZ = 0 := by ext i j; fin_cases i; fin_cases j; exact hs0.symm
        let v : Fin 1 → ℝ := fun _ ↦ 1
        have hHv : (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ v ≠ 0 := fun h0 ↦ by
          have := congrFun h0 0; simp [v] at this
        rw [gaussianChannelCapacity_eq_top_of_ker_not_sub 1 hB_pos hSZ
          (by rw [hSZ0, Matrix.zero_mulVec]) hHv]
        exact le_top
    · let σ : ℝ := Real.sqrt (SZ 0 0)
      have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hs_pos
      have hSZ_eq : SZ = (σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j; fin_cases i; fin_cases j; simp [σ, Real.sq_sqrt hs_pos.le]
      rw [hSZ_eq] at hbw ⊢
      rw [buresWasserstein_fin_one hσ_pos.le hσ₀.le] at hbw
      have hsq : σ ^ 2 ≤ (σ₀ + r) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_pos hσ_pos, abs_of_pos (by linarith)]; linarith [(abs_le.mp hbw).2])
      rw [gaussianChannelCapacity_fin_one hσ_pos hB]
      exact ENNReal.ofReal_le_ofReal
        (scalarGaussianCapacity_anti_left (sq_pos_of_pos hσ_pos) hB hsq)

/-- **Scalar Primal (Max-Min) Compound Capacity Closed Form (`\eqref{eq:wccap}` Eq. `(14)`,
Eqs. `(21)–(23)`)**: in dimension $d = 1$ (`Fin 1`), for all $\sigma_\circ > 0$, $r \ge 0$, and
$B \ge 0$, the Gaussian input $X_g^* \sim \mathcal{N}(0, B I_1)$ and the worst-case Gaussian noise
$Z_g^* \sim \mathcal{N}(0, (\sigma_\circ + r)^2 I_1)$ form a global minimax saddle point, so the
primal compound capacity $\sup_{P_X} \inf_{P_Z} I(X; X + Z)$ also equals
$\mathrm{ENNReal.ofReal}(\frac{1}{2} \log(1 + \frac{B}{(\sigma_\circ + r)^2}))$. -/
theorem primalCompoundCapacity_fin_one_eq {σ₀ r B : ℝ} (hσ₀ : 0 < σ₀) (hr : 0 ≤ r) (hB : 0 ≤ B) :
    primalCompoundCapacity (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (multivariateGaussian 0 ((σ₀ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) r B =
      ENNReal.ofReal (scalarGaussianCapacity ((σ₀ + r) ^ 2) B) := by
  apply le_antisymm
  · rw [← dualCompoundCapacity_fin_one_eq hσ₀ hr hB]
    exact primalCompoundCapacity_le_dualCompoundCapacity 1 _ r B
  · let SX : Matrix (Fin 1) (Fin 1) ℝ := B • 1
    have hSX : SX.PosSemidef := Matrix.PosSemidef.one.smul hB
    let P_X := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) SX
    have htr_X : (TauCeti.covMatrix P_X).trace ≤ B := by
      rw [covMatrix_multivariateGaussian 0 hSX]; simp [SX]
    refine le_trans ?_
      (le_iSup₂_of_le P_X inferInstance (le_iSup₂_of_le IsGaussian.memLp_two_id htr_X le_rfl))
    refine le_iInf₂ fun P_Z _ ↦ le_iInf fun hW ↦ ?_
    have hZ : MemLp id 2 P_Z := memLp_two_of_wassersteinEDist_le IsGaussian.memLp_two_id hW
    have hS₀ : ((σ₀ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sq_nonneg σ₀)
    have hbw : buresWasserstein (TauCeti.covMatrix P_Z)
        ((σ₀ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ≤ r := by
      refine (ENNReal.ofReal_le_ofReal_iff hr).mp ?_
      rw [← covMatrix_multivariateGaussian (ι := Fin 1) 0 hS₀]
      exact (buresWasserstein_covMatrix_le_wassersteinEDist hZ IsGaussian.memLp_two_id).trans hW
    let s : ℝ := (TauCeti.covMatrix P_Z) 0 0
    have hs_nn : 0 ≤ s := (TauCeti.posSemidef_covMatrix P_Z hZ).diag_nonneg (i := 0)
    have hSZ_eq : TauCeti.covMatrix P_Z = (Real.sqrt s ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j
      simp only [Fin.zero_eta, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact (Real.sq_sqrt hs_nn).symm
    rw [hSZ_eq, buresWasserstein_fin_one (Real.sqrt_nonneg s) hσ₀.le] at hbw
    have hsq : s ≤ (σ₀ + r) ^ 2 := by
      rw [← Real.sq_sqrt hs_nn]
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (Real.sqrt_nonneg s), abs_of_pos (by linarith)]
        linarith [(abs_le.mp hbw).2])
    have hσr_pos : 0 < (σ₀ + r) ^ 2 := sq_pos_of_pos (by linarith)
    have hgauss_val : additiveChannelMutualInfo (1 : Matrix (Fin 1) (Fin 1) ℝ) P_X
        (multivariateGaussian 0 (((σ₀ + r) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
        ENNReal.ofReal (scalarGaussianCapacity ((σ₀ + r) ^ 2) B) := by
      dsimp [P_X]
      rw [additiveChannelMutualInfo_multivariateGaussian 1 0 hSX (Matrix.PosDef.one.smul hσr_pos)]
      dsimp [SX]
      have hdet : ((1 : Matrix (Fin 1) (Fin 1) ℝ) * (B • 1) * 1ᵀ + ((σ₀ + r) ^ 2) • 1).det /
          (((σ₀ + r) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = 1 + B / (σ₀ + r) ^ 2 := by
        simp [add_comm B ((σ₀ + r) ^ 2), add_div, div_self hσr_pos.ne']
      rw [hdet, scalarGaussianCapacity_def]
    rcases eq_or_lt_of_le hsq with hs_eq | hs_lt
    · have hcov_eq : TauCeti.covMatrix P_Z = ((σ₀ + r) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rw [hSZ_eq, Real.sq_sqrt hs_nn, hs_eq]
      have hdc := multivariateGaussian_le_additiveChannelMutualInfo
        (1 : Matrix (Fin 1) (Fin 1) ℝ) hSX hZ (hcov_eq.symm ▸ Matrix.PosDef.one.smul hσr_pos)
      rwa [hcov_eq, hgauss_val] at hdc
    · let δ : ℝ := (σ₀ + r) ^ 2 - s
      have hcov_add : TauCeti.covMatrix P_Z + δ • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
          ((σ₀ + r) ^ 2) • 1 := by ext i j; fin_cases i; fin_cases j; simp [δ, s]
      have hdc := multivariateGaussian_le_additiveChannelMutualInfo_add_delta
        (1 : Matrix (Fin 1) (Fin 1) ℝ) hSX hZ (sub_pos.mpr hs_lt)
      rwa [hcov_add, hgauss_val] at hdc

/-- **Figure 1 zero-radius reduction (`\label{fig:drccf}`, `preliminaries.tex:129`)**: for
$P_\circ = \mathcal{N}(0, 1)$ ($\sigma_\circ = 1$) at $r = 0$, the scalar compound capacity equals
the classical Shannon capacity $\frac{1}{2} \log(1 + B)$ (note that Figure 1 plots
$\log(1 + B / (1 + r)^2)$, omitting the $1/2$ factor as in compiled Eqs. `(17)` and `(45)–(47)`,
whereas Eqs. `(20)–(23)` include the $1/2$ factor). -/
theorem scalarCompoundCapacity_zero (σ₀ B : ℝ) :
    scalarGaussianCapacity ((σ₀ + 0) ^ 2) B = scalarGaussianCapacity (σ₀ ^ 2) B := by
  rw [add_zero]

/-- At $r = 0$, the scalar compound capacity on `Fin 1` equals the Shannon capacity
$\mathrm{ENNReal.ofReal}(\frac{1}{2} \log(1 + \frac{B}{\sigma_\circ^2}))$ of
$P_\circ = \mathcal{N}(0, \sigma_\circ^2 I_1)$ (`\label{fig:drccf}`, `preliminaries.tex:129`,
Eqs. `(20)–(23)`). -/
theorem dualCompoundCapacity_fin_one_zero {σ₀ B : ℝ} (hσ₀ : 0 < σ₀) (hB : 0 ≤ B) :
    dualCompoundCapacity (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (multivariateGaussian 0 ((σ₀ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) 0 B =
      ENNReal.ofReal (scalarGaussianCapacity (σ₀ ^ 2) B) := by
  rw [dualCompoundCapacity_fin_one_eq hσ₀ le_rfl hB, add_zero]

/-- **Monotone decrease of scalar compound capacity with the ambiguity radius $r$
(`preliminaries.tex:218`, Figure 1 `\label{fig:drccf}`)**: as the radius $r \ge 0$ of the
2-Wasserstein ambiguity ball increases, the scalar compound channel capacity
$\frac{1}{2} \log(1 + \frac{B}{(\sigma_\circ + r)^2})$ (and likewise the un-halved curve
$\log(1 + \frac{B}{(1 + r)^2})$ plotted in Figure 1) decreases. -/
theorem scalarCompoundCapacity_anti_radius {σ₀ r₁ r₂ B : ℝ} (hσ₀ : 0 < σ₀) (hr₁ : 0 ≤ r₁)
    (hB : 0 ≤ B) (hle : r₁ ≤ r₂) :
    scalarGaussianCapacity ((σ₀ + r₂) ^ 2) B ≤ scalarGaussianCapacity ((σ₀ + r₁) ^ 2) B := by
  have h1 : 0 < σ₀ + r₁ := by linarith
  exact scalarGaussianCapacity_anti_left (sq_pos_of_pos h1) hB
    (sq_le_sq.mpr (by rw [abs_of_pos h1, abs_of_pos (by linarith)]; linarith))

/-- **Strict decrease of scalar compound capacity with the ambiguity radius $r$ for positive input
power $B > 0$ (`preliminaries.tex:218`, Figure 1 `\label{fig:drccf}`)**: for any $\sigma_\circ > 0$,
$B > 0$, and $0 \le r_1 < r_2$ (such as the plotted curves $r = 0$, $r = 0.5$, and $r = 3$ in
Figure 1, which plots $\log(1 + B / (1 + r)^2)$ omitting the $1/2$ factor of Eqs. `(20)–(23)`),
$C_{\mathcal{N}(0, \sigma_\circ^2)}(B, r_2) < C_{\mathcal{N}(0, \sigma_\circ^2)}(B, r_1)$. -/
theorem scalarCompoundCapacity_strictAnti_radius {σ₀ r₁ r₂ B : ℝ} (hσ₀ : 0 < σ₀) (hr₁ : 0 ≤ r₁)
    (hB : 0 < B) (hlt : r₁ < r₂) :
    scalarGaussianCapacity ((σ₀ + r₂) ^ 2) B < scalarGaussianCapacity ((σ₀ + r₁) ^ 2) B := by
  have h1 : 0 < σ₀ + r₁ := by linarith
  exact scalarGaussianCapacity_strictAnti_left (sq_pos_of_pos h1) hB
    (sq_lt_sq.mpr (by rw [abs_of_pos h1, abs_of_pos (by linarith)]; linarith))

/-- The **required input power** $B(\sigma_\circ, r, c) = (\sigma_\circ + r)^2 (e^{2c} - 1)$ needed
to achieve target scalar compound capacity $c \ge 0$ (under the Eqs. `(20)–(23)` convention with
the $1/2$ factor; Figure 1 plots the un-halved curve $\log(1 + B / (1 + r)^2)$ with required power
$(1 + r)^2 (e^c - 1)$) at ambiguity radius $r \ge 0$ (`preliminaries.tex:129`, Figure 1 caption
`\label{fig:drccf}`). -/
def scalarRequiredPower (σ₀ r c : ℝ) : ℝ :=
  (σ₀ + r) ^ 2 * (Real.exp (2 * c) - 1)

/-- `scalarRequiredPower σ₀ r c` achieves exact scalar compound capacity $c$ for
$\sigma_\circ > 0$ and $r \ge 0$. -/
theorem scalarGaussianCapacity_scalarRequiredPower {σ₀ r : ℝ} (hσ₀ : 0 < σ₀) (hr : 0 ≤ r)
    (c : ℝ) :
    scalarGaussianCapacity ((σ₀ + r) ^ 2) (scalarRequiredPower σ₀ r c) = c := by
  have hpos : 0 < (σ₀ + r) ^ 2 := sq_pos_of_pos (by linarith)
  rw [scalarGaussianCapacity_def, scalarRequiredPower, mul_div_cancel_left₀ _ hpos.ne',
    add_sub_cancel, Real.log_exp]; ring

/-- **Figure 1 Caption Property (`\label{fig:drccf}`, `preliminaries.tex:129`)**: *"As the radius of
the ambiguity set increases, the required input power $B$ to achieve the same capacity increases."*
For any $\sigma_\circ > 0$, target capacity $c > 0$, and $0 \le r_1 < r_2$,
`scalarRequiredPower σ₀ r₁ c < scalarRequiredPower σ₀ r₂ c` (the same monotonicity holds for the
un-halved Figure 1 scaling $\log(1 + B / (1 + r)^2)$). -/
theorem scalarRequiredPower_strictMono_radius {σ₀ r₁ r₂ c : ℝ} (hσ₀ : 0 < σ₀) (hr₁ : 0 ≤ r₁)
    (hc : 0 < c) (hlt : r₁ < r₂) :
    scalarRequiredPower σ₀ r₁ c < scalarRequiredPower σ₀ r₂ c := by
  rw [scalarRequiredPower, scalarRequiredPower]
  have h1 : 0 < σ₀ + r₁ := by linarith
  exact mul_lt_mul_of_pos_right
    (sq_lt_sq.mpr (by rw [abs_of_pos h1, abs_of_pos (by linarith)]; linarith))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))

/-- **Counterexample to the literal subscript typos in compiled Eqs. `(20)–(23)`
(`preliminaries.tex:208, 213, 215`)**: in compiled Eq. `(20)` (`\eqref{eq:scalar_cap_w2}`) and
Eq. `(21)` (`preliminaries.tex:213`), the argument of $C$ is printed with fixed subscript
$\sigma_\circ^2$ ($C_{\mathcal{N}(0, \sigma_\circ^2)}(B)$) while the RHS of Eq. `(20)` and
Eq. `(22)` (`preliminaries.tex:214`) use $\sigma^2$; and in Eq. `(23)` (`preliminaries.tex:215`),
the closed form is printed with un-subscripted $(\sigma + r)^2$ instead of $(\sigma_\circ + r)^2$
(compare Figure 1 caption `preliminaries.tex:129`, which correctly states
$\mathcal{N}(0, (1 + r)^2)$ for $\sigma_\circ = 1$). For $\sigma_\circ = 1$, $r = 1$, and $B = 3$,
the literal constant-infimand expression evaluates to $\frac{1}{2} \log 4$, whereas the true scalar
compound capacity is $\frac{1}{2} \log(7/4)$. -/
theorem scalar_capacity_literal_subscript_typo_counterexample :
    let σ₀ : ℝ := 1
    let r : ℝ := 1
    let B : ℝ := 3
    (⨅ (σ : ℝ) (_ : 0 < σ) (_ : |σ - σ₀| ≤ r),
      ENNReal.ofReal (scalarGaussianCapacity (σ₀ ^ 2) B)) =
      ENNReal.ofReal (2⁻¹ * Real.log 4) ∧
    dualCompoundCapacity (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (multivariateGaussian 0 ((σ₀ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) r B =
      ENNReal.ofReal (2⁻¹ * Real.log (7 / 4)) ∧
    (⨅ (σ : ℝ) (_ : 0 < σ) (_ : |σ - σ₀| ≤ r),
      ENNReal.ofReal (scalarGaussianCapacity (σ₀ ^ 2) B)) ≠
      dualCompoundCapacity (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (multivariateGaussian 0 ((σ₀ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) r B := by
  dsimp only
  have hconst : (⨅ (σ : ℝ) (_ : 0 < σ) (_ : |σ - (1 : ℝ)| ≤ 1),
      ENNReal.ofReal (scalarGaussianCapacity ((1 : ℝ) ^ 2) 3)) =
      ENNReal.ofReal (2⁻¹ * Real.log 4) := by
    rw [show scalarGaussianCapacity ((1 : ℝ) ^ 2) 3 = 2⁻¹ * Real.log 4 by
      rw [scalarGaussianCapacity_def]; norm_num]
    exact le_antisymm (iInf₂_le_of_le 1 zero_lt_one (iInf_le_of_le (by norm_num) le_rfl))
      (le_iInf₂ fun _ _ ↦ le_iInf fun _ ↦ le_rfl)
  have htrue : dualCompoundCapacity (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (multivariateGaussian 0 (((1 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) 1 3 =
      ENNReal.ofReal (2⁻¹ * Real.log (7 / 4)) := by
    rw [dualCompoundCapacity_fin_one_eq zero_lt_one zero_le_one (by norm_num),
      scalarGaussianCapacity_def]; norm_num
  refine ⟨hconst, htrue, ?_⟩
  rw [hconst, htrue]
  have hlog_pos : 0 < 2⁻¹ * Real.log 4 := mul_pos (by positivity) (Real.log_pos (by norm_num))
  exact ((ENNReal.ofReal_lt_ofReal_iff hlog_pos).mpr
    (mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by positivity))).ne'

end Papers.arxiv_2405_06528

end
