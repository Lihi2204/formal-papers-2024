module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Crowley, Inaki Esnaola,
   "Submodularity of Mutual Information for Multivariate Gaussian Sources with Additive Noise",
   arXiv:2409.03541 (v1), https://arxiv.org/abs/2409.03541. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.GaussianMutualInfo
public import Papers.arxiv_2409_03541.ObservationMatrices
public import TauCeti.Probability.Distributions.Gaussian.Affine

import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Probabilistic AWGN Multivariate Gaussian Channel Identities

Probabilistic bridge connecting the random-variable mutual information $I(X^n; H X^n + Z^k)$ of
genuine independent multivariate Gaussian random vectors to the determinant formulas of George
Crowley and Iñaki Esnaola, *Submodularity of Mutual Information for Multivariate Gaussian Sources
with Additive Noise* (`arXiv:2409.03541v1`):

1. **Equivalence with i.i.d. scalar AWGN coordinates (`main.tex:35`)**:
   `multivariateGaussian_smul_one_eq_map_pi` shows that
   $\mathcal{N}(0, \sigma^2 I_m)$ is the pushforward of the product of i.i.d. one-dimensional
   Gaussians $\mathcal{N}(0, \sigma^2)$.
2. **Distribution of linear AWGN observations (`\label{dam1}`, `main.tex:68, 76-78`)**:
   `hasLaw_awgnLinearObs_multivariateGaussian` proves that $Y = H X + Z$ has law
   $\mathcal{N}(H \mu, H \Sigma H^\top + \sigma^2 I_m)$.
3. **Exact information-theoretic mutual information (`\label{AWGN}`, `\label{eq_max}`)**:
   `mutualInfoRV_linear_add_multivariateGaussian`,
   `mutualInfoRV_awgnLinearObs_eq_ofReal_matrixMutualInfo`,
   `toReal_mutualInfoRV_awgnLinearObs_eq_matrixMutualInfo`,
   `mutualInfoRV_awgnLinearObs_fin_zero`, and `toReal_mutualInfoRV_subsetObs_eq_sensorMutualInfo`
   prove $I(X^n; H X^n + Z^k) = \mathrm{matrixMutualInfo}\,\Sigma\,\sigma\,H$ and
   $I(X^n; (X_i + Z_i)_{i \in \mathcal{S}}) =
   \mathrm{sensorMutualInfo}\,\Sigma\,\sigma\,\mathcal{S}$
   directly for `InformationTheory.mutualInfoRV`.
4. **Joint Gaussian distribution of $(H_\Gamma X^n, H_{\mathcal{S}} X^n + Z^s)$ (`\label{53}`,
   `main.tex:432-445`)**: `hasLaw_jointSignalObs_multivariateGaussian` establishes the exact block
   covariance matrix used in the proof of Condition (3).
5. **Probabilistic non-vacuity (`exists_awgnGaussianNetwork`)**: explicit construction of a
   probability space carrying independent $X \sim \mathcal{N}(\mu, \Sigma)$ and
   $Z \sim \mathcal{N}(0, \sigma^2 I_V)$ for any $(\mu, \Sigma, \sigma)$.

## Main declarations

* `Papers.arxiv_2409_03541.multivariateGaussian_smul_one_eq_map_pi`: i.i.d. AWGN coordinate
  equivalence (`main.tex:35`).
* `Papers.arxiv_2409_03541.hasLaw_awgnLinearObs_multivariateGaussian`: law of $Y = H X + Z$
  (Equation (4), `main.tex:68, 76-78`).
* `Papers.arxiv_2409_03541.mutualInfoRV_linear_add_multivariateGaussian`,
  `Papers.arxiv_2409_03541.mutualInfoRV_awgnLinearObs_eq_ofReal_matrixMutualInfo`,
  `Papers.arxiv_2409_03541.toReal_mutualInfoRV_awgnLinearObs_eq_matrixMutualInfo`,
  `Papers.arxiv_2409_03541.mutualInfoRV_awgnLinearObs_fin_zero`,
  `Papers.arxiv_2409_03541.toReal_mutualInfoRV_subsetObs_eq_sensorMutualInfo`: exact
  random-variable mutual information identities (Equations (1) and (6), `main.tex:76-87`).
* `Papers.arxiv_2409_03541.hasLaw_jointSignalObs_multivariateGaussian`: Equation (53)
  (`main.tex:432-445`).
* `Papers.arxiv_2409_03541.exists_awgnGaussianNetwork`: non-vacuity witness for the
  probabilistic AWGN sensor network.

## Source correspondence

* Section 1, Equations (1)–(2) (`\label{AWGN}`, `\label{vec_AWGN}`, `main.tex:35-45`) and
  Equation (4) (`\label{dam1}`, `main.tex:66-69`): `multivariateGaussian_smul_one_eq_map_pi`,
  `hasLaw_awgnLinearObs_multivariateGaussian`.
* Section 1, Equation (6) (`\label{eq_max}`, `main.tex:76-82`) and Condition (1) (`main.tex:87,
  142-144`): `mutualInfoRV_linear_add_multivariateGaussian`,
  `mutualInfoRV_awgnLinearObs_eq_ofReal_matrixMutualInfo`,
  `toReal_mutualInfoRV_awgnLinearObs_eq_matrixMutualInfo`,
  `toReal_mutualInfoRV_subsetObs_eq_sensorMutualInfo`, `mutualInfoRV_awgnLinearObs_fin_zero`.
* Section 3, Equation (53) (`\label{53}`, `main.tex:432-445`):
  `hasLaw_jointSignalObs_multivariateGaussian`.
-/

public section

open Matrix MeasureTheory ProbabilityTheory Real InformationTheory
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2409_03541

section ProbabilisticAWGNChannel

universe u

private lemma measurable_toEuclideanLin {V m : Type*} [Fintype V] [DecidableEq V]
    [Finite m] (H : Matrix m V ℝ) :
    Measurable H.toEuclideanLin := by
  cases nonempty_fintype m
  exact H.toEuclideanLin.continuous_of_finiteDimensional.measurable

private lemma toEuclideanLin_coord {V m : Type*} [Fintype V] [DecidableEq V]
    (H : Matrix m V ℝ) (x : EuclideanSpace ℝ V) (j : m) :
    H.toEuclideanLin x j = (H *ᵥ WithLp.ofLp x) j := by
  simp [Matrix.toEuclideanLin]

private lemma toEuclideanLin_one_apply {m : Type*} [Fintype m] [DecidableEq m]
    (u : EuclideanSpace ℝ m) :
    (1 : Matrix m m ℝ).toEuclideanLin u = u := by
  ext j
  rw [toEuclideanLin_coord]
  simp

variable {V : Type u} {m : Type*} [Fintype V] [DecidableEq V] [Fintype m] [DecidableEq m]

/-- **Equivalence with i.i.d. scalar AWGN coordinates** (`main.tex:35`): the isotropic multivariate
Gaussian $\mathcal{N}(0, \sigma^2 I_m)$ is the `WithLp.toLp 2` pushforward of the product of i.i.d.
one-dimensional Gaussians $Z_j \sim \mathcal{N}(0, \sigma^2)$. -/
theorem multivariateGaussian_smul_one_eq_map_pi (σ : ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ m) (σ ^ 2 • (1 : Matrix m m ℝ)) =
      (Measure.pi fun _ : m ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map
        (WithLp.toLp 2) := by
  have hscale :
      multivariateGaussian (0 : EuclideanSpace ℝ m) (σ ^ 2 • (1 : Matrix m m ℝ)) =
        (multivariateGaussian (0 : EuclideanSpace ℝ m) (1 : Matrix m m ℝ)).map (fun z ↦ σ • z) := by
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ m) PosSemidef.one 0 σ
    simpa only [zero_add, smul_zero] using h.symm
  have hpi_scale :
      (Measure.pi fun _ : m ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) =
        (Measure.pi fun _ : m ↦ gaussianReal 0 1).map (fun x : m → ℝ ↦ fun j ↦ σ * x j) := by
    have hcoord : ∀ _j : m,
        gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) =
          (gaussianReal 0 1).map (fun t : ℝ ↦ σ * t) := fun _ ↦ by
      have hg := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 0 σ
      simpa only [zero_add, mul_zero, mul_one] using hg.symm
    have hsf : ∀ _j : m, SigmaFinite ((gaussianReal 0 1).map (fun t : ℝ ↦ σ * t)) := fun j ↦ by
      rw [← hcoord j]
      infer_instance
    have hfun : (fun _ : m ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) =
        fun _ : m ↦ (gaussianReal 0 1).map (fun t : ℝ ↦ σ * t) :=
      funext hcoord
    rw [hfun]
    exact (Measure.pi_map_pi (μ := fun _ : m ↦ gaussianReal 0 1)
      (f := fun (_ : m) (t : ℝ) ↦ σ * t)
      (fun _ ↦ (measurable_const.mul measurable_id).aemeasurable)).symm
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (m → ℝ) → EuclideanSpace ℝ m) :=
    (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.toContinuousLinearEquiv.continuous.measurable
  have hmeas_smul : Measurable (fun z : EuclideanSpace ℝ m ↦ σ • z) :=
    continuous_const_smul σ |>.measurable
  have hmeas_mul : Measurable (fun x : m → ℝ ↦ fun j ↦ σ * x j) :=
    measurable_pi_iff.mpr fun j ↦ measurable_const.mul (measurable_pi_apply j)
  rw [hscale, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0, hpi_scale,
    Measure.map_map hmeas_smul hmeas_toLp, Measure.map_map hmeas_toLp hmeas_mul]
  rfl

/-- **Distribution of linear AWGN observations** (`\label{dam1}`, `main.tex:68, 76-78`): if
$X \sim \mathcal{N}(\mu, \Sigma)$ (`K.PosSemidef`) and $Z \sim \mathcal{N}(0, \sigma^2 I_m)$ are
independent, then $Y = H X + Z$ has multivariate Gaussian law
$\mathcal{N}(H \mu, H \Sigma H^\top + \sigma^2 I_m)$. -/
theorem hasLaw_awgnLinearObs_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ V} {Z : Ω → EuclideanSpace ℝ m}
    {μ : EuclideanSpace ℝ V} {K : Matrix V V ℝ} (hK : K.PosSemidef)
    (σ : ℝ) (H : Matrix m V ℝ)
    (hX : HasLaw X (multivariateGaussian μ K) P)
    (hZ : HasLaw Z (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix m m ℝ))) P)
    (hXZ : IndepFun X Z P) :
    HasLaw (fun ω ↦ H.toEuclideanLin (X ω) + Z ω)
      (multivariateGaussian (H.toEuclideanLin μ) (obsCov K σ H)) P := by
  have hH_meas : Measurable H.toEuclideanLin := measurable_toEuclideanLin H
  have hHX_law : HasLaw (fun ω ↦ H.toEuclideanLin (X ω))
      (multivariateGaussian (H.toEuclideanLin μ) (H * K * Hᵀ)) P := by
    have hmap : (multivariateGaussian μ K).map H.toEuclideanLin =
        multivariateGaussian (H.toEuclideanLin μ) (H * K * Hᵀ) := by
      simpa only [add_zero] using TauCeti.Probability.map_affine_multivariateGaussian μ hK H 0
    refine ⟨hH_meas.comp_aemeasurable hX.aemeasurable, ?_⟩
    change P.map (H.toEuclideanLin ∘ X) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hH_meas.aemeasurable hX.aemeasurable,
      hX.map_eq, hmap]
  have hHX_Z : IndepFun (fun ω ↦ H.toEuclideanLin (X ω)) Z P :=
    hXZ.comp hH_meas measurable_id
  have hHKH : (H * K * Hᵀ).PosSemidef := posSemidef_mul_mul_transpose_of_posSemidef hK H
  have hN_psd : (σ ^ 2 • (1 : Matrix m m ℝ)).PosSemidef :=
    PosSemidef.one.smul (sq_nonneg σ)
  simpa only [add_zero, obsCov_def] using
    hasLaw_add_of_indepFun_multivariateGaussian hHKH hN_psd hHX_law hZ hHX_Z

private noncomputable def linearAddGaussianKernel (H : Matrix m V ℝ)
    (mZ : EuclideanSpace ℝ m) (SN : Matrix m m ℝ) :
    Kernel (EuclideanSpace ℝ V) (EuclideanSpace ℝ m) where
  toFun x := multivariateGaussian (H.toEuclideanLin x + mZ) SN
  measurable' := measurable_multivariateGaussian.comp
    (((measurable_toEuclideanLin H).add_const mZ).prodMk measurable_const)

private lemma linearAddGaussianKernel_apply (H : Matrix m V ℝ)
    (mZ : EuclideanSpace ℝ m) (SN : Matrix m m ℝ) (x : EuclideanSpace ℝ V) :
    linearAddGaussianKernel H mZ SN x = multivariateGaussian (H.toEuclideanLin x + mZ) SN := rfl

private lemma isMarkovKernel_linearAddGaussianKernel (H : Matrix m V ℝ)
    (mZ : EuclideanSpace ℝ m) (SN : Matrix m m ℝ) :
    IsMarkovKernel (linearAddGaussianKernel H mZ SN) where
  isProbabilityMeasure x := by
    rw [linearAddGaussianKernel_apply]
    infer_instance

private lemma compProd_linearAddGaussianKernel_eq_map (H : Matrix m V ℝ)
    (μ : EuclideanSpace ℝ V) (mZ : EuclideanSpace ℝ m) (K : Matrix V V ℝ)
    {SN : Matrix m m ℝ} (hSN : SN.PosSemidef) :
    (multivariateGaussian μ K) ⊗ₘ (linearAddGaussianKernel H mZ SN) =
      ((multivariateGaussian μ K).prod (multivariateGaussian mZ SN)).map
        (fun p ↦ (p.1, H.toEuclideanLin p.1 + p.2)) := by
  have _ : IsMarkovKernel (linearAddGaussianKernel H mZ SN) :=
    isMarkovKernel_linearAddGaussianKernel H mZ SN
  ext s hs
  have hmap_add : ∀ x : EuclideanSpace ℝ V,
      (multivariateGaussian mZ SN).map (fun z ↦ H.toEuclideanLin x + z) =
        multivariateGaussian (H.toEuclideanLin x + mZ) SN := fun x ↦ by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian mZ hSN 1 (H.toEuclideanLin x)
    have h1 : ∀ z : EuclideanSpace ℝ m,
        (1 : Matrix m m ℝ).toEuclideanLin z + H.toEuclideanLin x = H.toEuclideanLin x + z :=
      fun z ↦ by rw [toEuclideanLin_one_apply, add_comm]
    have h2 : (1 : Matrix m m ℝ).toEuclideanLin mZ + H.toEuclideanLin x =
        H.toEuclideanLin x + mZ := by
      rw [toEuclideanLin_one_apply, add_comm]
    have h3 : (1 : Matrix m m ℝ) * SN * (1 : Matrix m m ℝ)ᵀ = SN := by simp
    simpa only [h1, h2, h3] using haff
  have hmeas_pair : Measurable fun p : EuclideanSpace ℝ V × EuclideanSpace ℝ m ↦
      (p.1, H.toEuclideanLin p.1 + p.2) :=
    measurable_fst.prodMk (((measurable_toEuclideanLin H).comp measurable_fst).add measurable_snd)
  rw [Measure.compProd_apply hs, Measure.map_apply hmeas_pair hs,
    Measure.prod_apply (hs.preimage hmeas_pair)]
  refine lintegral_congr fun x ↦ ?_
  rw [linearAddGaussianKernel_apply, ← hmap_add x,
    Measure.map_apply (measurable_const_add (H.toEuclideanLin x))
      (hs.preimage measurable_prodMk_left)]
  rfl

/-- **Exact mutual information for a linear additive Gaussian channel**: if
$X \sim \mathcal{N}(\mu, \Sigma)$ (`K.PosSemidef`) and $Z \sim \mathcal{N}(m_Z, \Sigma_Z)$
(`SN.PosDef`) are independent, then for any linear observation matrix
$H : \mathrm{Matrix}\,m\,V\,\mathbb{R}$,
$$I(X; H X + Z) = \frac{1}{2} \log \frac{\det(H \Sigma H^\top + \Sigma_Z)}{\det(\Sigma_Z)}.$$ -/
theorem mutualInfoRV_linear_add_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ V} {Z : Ω → EuclideanSpace ℝ m}
    {μ : EuclideanSpace ℝ V} {mZ : EuclideanSpace ℝ m}
    {K : Matrix V V ℝ} {SN : Matrix m m ℝ} (hK : K.PosSemidef) (hSN : SN.PosDef)
    (H : Matrix m V ℝ)
    (hX : HasLaw X (multivariateGaussian μ K) P)
    (hZ : HasLaw Z (multivariateGaussian mZ SN) P)
    (hXZ : IndepFun X Z P) :
    mutualInfoRV X (fun ω ↦ H.toEuclideanLin (X ω) + Z ω) P =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log ((H * K * Hᵀ + SN).det / SN.det)) := by
  have _ : IsMarkovKernel (linearAddGaussianKernel H mZ SN) :=
    isMarkovKernel_linearAddGaussianKernel H mZ SN
  have _ : IsMarkovKernel (linearAddGaussianKernel (1 : Matrix m m ℝ) mZ SN) :=
    isMarkovKernel_linearAddGaussianKernel (1 : Matrix m m ℝ) mZ SN
  have hH_meas : Measurable H.toEuclideanLin := measurable_toEuclideanLin H
  have hHX_law : HasLaw (fun ω ↦ H.toEuclideanLin (X ω))
      (multivariateGaussian (H.toEuclideanLin μ) (H * K * Hᵀ)) P := by
    have hmap : (multivariateGaussian μ K).map H.toEuclideanLin =
        multivariateGaussian (H.toEuclideanLin μ) (H * K * Hᵀ) := by
      simpa only [add_zero] using TauCeti.Probability.map_affine_multivariateGaussian μ hK H 0
    refine ⟨hH_meas.comp_aemeasurable hX.aemeasurable, ?_⟩
    change P.map (H.toEuclideanLin ∘ X) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hH_meas.aemeasurable hX.aemeasurable,
      hX.map_eq, hmap]
  have hHX_Z : IndepFun (fun ω ↦ H.toEuclideanLin (X ω)) Z P :=
    hXZ.comp hH_meas measurable_id
  have hHKH : (H * K * Hᵀ).PosSemidef := posSemidef_mul_mul_transpose_of_posSemidef hK H
  have hY_law : HasLaw (fun ω ↦ H.toEuclideanLin (X ω) + Z ω)
      (multivariateGaussian (H.toEuclideanLin μ + mZ) (H * K * Hᵀ + SN)) P :=
    hasLaw_add_of_indepFun_multivariateGaussian hHKH hSN.posSemidef hHX_law hZ hHX_Z
  have hpair_prod : P.map (fun ω ↦ (X ω, Z ω)) =
      (multivariateGaussian μ K).prod (multivariateGaussian mZ SN) := by
    rw [hXZ.map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable, hX.map_eq, hZ.map_eq]
  have hmeas_pair : Measurable fun p : EuclideanSpace ℝ V × EuclideanSpace ℝ m ↦
      (p.1, H.toEuclideanLin p.1 + p.2) :=
    measurable_fst.prodMk ((hH_meas.comp measurable_fst).add measurable_snd)
  have hjoint : P.map (fun ω ↦ (X ω, H.toEuclideanLin (X ω) + Z ω)) =
      (multivariateGaussian μ K) ⊗ₘ (linearAddGaussianKernel H mZ SN) := by
    have hjoint_map : P.map (fun ω ↦ (X ω, H.toEuclideanLin (X ω) + Z ω)) =
        ((multivariateGaussian μ K).prod (multivariateGaussian mZ SN)).map
          (fun p ↦ (p.1, H.toEuclideanLin p.1 + p.2)) := by
      have hcomp : (fun ω ↦ (X ω, H.toEuclideanLin (X ω) + Z ω)) =
          (fun p : EuclideanSpace ℝ V × EuclideanSpace ℝ m ↦
            (p.1, H.toEuclideanLin p.1 + p.2)) ∘ (fun ω ↦ (X ω, Z ω)) := rfl
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmeas_pair.aemeasurable
        (hX.aemeasurable.prodMk hZ.aemeasurable), hpair_prod]
    exact hjoint_map.trans (compProd_linearAddGaussianKernel_eq_map H μ mZ K hSN.posSemidef).symm
  have hcomp_eq : (linearAddGaussianKernel H mZ SN) ∘ₘ (multivariateGaussian μ K) =
      multivariateGaussian (H.toEuclideanLin μ + mZ) (H * K * Hᵀ + SN) := by
    have hpair_meas : AEMeasurable (fun ω ↦ (X ω, H.toEuclideanLin (X ω) + Z ω)) P :=
      hX.aemeasurable.prodMk hY_law.aemeasurable
    rw [← Measure.snd_compProd, ← hjoint, Measure.snd,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpair_meas]
    exact hY_law.map_eq
  have hjoint_HX : P.map (fun ω ↦ (H.toEuclideanLin (X ω), H.toEuclideanLin (X ω) + Z ω)) =
      (multivariateGaussian (H.toEuclideanLin μ) (H * K * Hᵀ)) ⊗ₘ
        (linearAddGaussianKernel (1 : Matrix m m ℝ) mZ SN) := by
    have hpair_HX : P.map (fun ω ↦ (H.toEuclideanLin (X ω), Z ω)) =
        (multivariateGaussian (H.toEuclideanLin μ) (H * K * Hᵀ)).prod
          (multivariateGaussian mZ SN) := by
      rw [hHX_Z.map_prod_eq_prod_map_map hHX_law.aemeasurable hZ.aemeasurable,
        hHX_law.map_eq, hZ.map_eq]
    have hmeas1 : Measurable fun p : EuclideanSpace ℝ m × EuclideanSpace ℝ m ↦
        (p.1, (1 : Matrix m m ℝ).toEuclideanLin p.1 + p.2) :=
      measurable_fst.prodMk
        (((measurable_toEuclideanLin (1 : Matrix m m ℝ)).comp measurable_fst).add measurable_snd)
    have hmap1 : P.map (fun ω ↦ (H.toEuclideanLin (X ω), H.toEuclideanLin (X ω) + Z ω)) =
        ((multivariateGaussian (H.toEuclideanLin μ) (H * K * Hᵀ)).prod
          (multivariateGaussian mZ SN)).map
          (fun p ↦ (p.1, (1 : Matrix m m ℝ).toEuclideanLin p.1 + p.2)) := by
      have hcomp : (fun ω ↦ (H.toEuclideanLin (X ω), H.toEuclideanLin (X ω) + Z ω)) =
          (fun p : EuclideanSpace ℝ m × EuclideanSpace ℝ m ↦
            (p.1, (1 : Matrix m m ℝ).toEuclideanLin p.1 + p.2)) ∘
            (fun ω ↦ (H.toEuclideanLin (X ω), Z ω)) := by
        ext ω <;> simp
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmeas1.aemeasurable
        (hHX_law.aemeasurable.prodMk hZ.aemeasurable), hpair_HX]
    exact hmap1.trans (compProd_linearAddGaussianKernel_eq_map (1 : Matrix m m ℝ)
      (H.toEuclideanLin μ) mZ (H * K * Hᵀ) hSN.posSemidef).symm
  have hcomp_HX : (linearAddGaussianKernel (1 : Matrix m m ℝ) mZ SN) ∘ₘ
      (multivariateGaussian (H.toEuclideanLin μ) (H * K * Hᵀ)) =
      multivariateGaussian (H.toEuclideanLin μ + mZ) (H * K * Hᵀ + SN) := by
    have hpair_meas : AEMeasurable
        (fun ω ↦ (H.toEuclideanLin (X ω), H.toEuclideanLin (X ω) + Z ω)) P :=
      hHX_law.aemeasurable.prodMk hY_law.aemeasurable
    rw [← Measure.snd_compProd, ← hjoint_HX, Measure.snd,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpair_meas]
    exact hY_law.map_eq
  have hmap_law : (multivariateGaussian μ K).map H.toEuclideanLin =
      multivariateGaussian (H.toEuclideanLin μ) (H * K * Hᵀ) := by
    simpa only [add_zero] using TauCeti.Probability.map_affine_multivariateGaussian μ hK H 0
  have hY_pd : (H * K * Hᵀ + SN).PosDef := hSN.posSemidef_add hHKH
  have hmi_eq : mutualInfoRV X (fun ω ↦ H.toEuclideanLin (X ω) + Z ω) P =
      mutualInfoRV (fun ω ↦ H.toEuclideanLin (X ω)) (fun ω ↦ H.toEuclideanLin (X ω) + Z ω) P := by
    rw [mutualInfoRV_def, hjoint, ← channelMutualInfo_def, channelMutualInfo_eq_lintegral_klDiv,
      hcomp_eq, mutualInfoRV_def, hjoint_HX, ← channelMutualInfo_def,
      channelMutualInfo_eq_lintegral_klDiv, hcomp_HX, ← hmap_law]
    have hkl_eq : (fun u : EuclideanSpace ℝ m ↦
        klDiv (linearAddGaussianKernel (1 : Matrix m m ℝ) mZ SN u)
          (multivariateGaussian (H.toEuclideanLin μ + mZ) (H * K * Hᵀ + SN))) =
        fun u : EuclideanSpace ℝ m ↦
          ENNReal.ofReal (2⁻¹ * (Real.log ((H * K * Hᵀ + SN).det / SN.det) -
            (Fintype.card m : ℝ) + ((H * K * Hᵀ + SN)⁻¹ * SN).trace +
            inner ℝ ((H.toEuclideanLin μ + mZ) - (u + mZ))
              ((H * K * Hᵀ + SN)⁻¹.toEuclideanLin ((H.toEuclideanLin μ + mZ) - (u + mZ))))) := by
      ext u
      simp only [linearAddGaussianKernel_apply, toEuclideanLin_one_apply]
      exact klDiv_multivariateGaussian (u + mZ) (H.toEuclideanLin μ + mZ) hSN hY_pd
    have hmeas_kl : Measurable (fun u : EuclideanSpace ℝ m ↦
        klDiv (linearAddGaussianKernel (1 : Matrix m m ℝ) mZ SN u)
          (multivariateGaussian (H.toEuclideanLin μ + mZ) (H * K * Hᵀ + SN))) := by
      rw [hkl_eq]
      have hcont_lin : Continuous (H * K * Hᵀ + SN)⁻¹.toEuclideanLin :=
        (H * K * Hᵀ + SN)⁻¹.toEuclideanLin.continuous_of_finiteDimensional
      have hcont : Continuous fun u : EuclideanSpace ℝ m ↦
          2⁻¹ * (Real.log ((H * K * Hᵀ + SN).det / SN.det) - (Fintype.card m : ℝ) +
            ((H * K * Hᵀ + SN)⁻¹ * SN).trace +
            inner ℝ ((H.toEuclideanLin μ + mZ) - (u + mZ))
              ((H * K * Hᵀ + SN)⁻¹.toEuclideanLin ((H.toEuclideanLin μ + mZ) - (u + mZ)))) := by
        have hdiff : Continuous fun u : EuclideanSpace ℝ m ↦
            (H.toEuclideanLin μ + mZ) - (u + mZ) :=
          continuous_const.sub (continuous_id.add continuous_const)
        exact continuous_const.mul (continuous_const.add
          (Continuous.inner hdiff (hcont_lin.comp hdiff)))
      exact ENNReal.continuous_ofReal.measurable.comp hcont.measurable
    rw [lintegral_map hmeas_kl hH_meas]
    refine lintegral_congr fun x ↦ ?_
    simp [linearAddGaussianKernel_apply]
  rw [hmi_eq, mutualInfoRV_add_multivariateGaussian hHKH hSN hHX_law hZ hHX_Z]

private lemma klDiv_map_measurableEquiv_ch {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma mutualInfoRV_comp_measurableEquiv_ch {Ω α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace β₁] [MeasurableSpace β₂] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α₁} {Y : Ω → α₂} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (e₁ : α₁ ≃ᵐ β₁) (e₂ : α₂ ≃ᵐ β₂) :
    mutualInfoRV (fun ω ↦ e₁ (X ω)) (fun ω ↦ e₂ (Y ω)) P = mutualInfoRV X Y P := by
  let ρ : Measure (α₁ × α₂) := P.map (fun ω ↦ (X ω, Y ω))
  let e : α₁ × α₂ ≃ᵐ β₁ × β₂ := e₁.prodCongr e₂
  have hmap : P.map (fun ω ↦ (e₁ (X ω), e₂ (Y ω))) = ρ.map e := by
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable (hX.prodMk hY)]
    rfl
  have hfst : (ρ.map e).fst = ρ.fst.map e₁ := by
    rw [Measure.fst, Measure.map_map measurable_fst e.measurable,
      show Prod.fst ∘ e = e₁ ∘ Prod.fst from rfl, ← Measure.map_map e₁.measurable measurable_fst,
      ← Measure.fst]
  have hsnd : (ρ.map e).snd = ρ.snd.map e₂ := by
    rw [Measure.snd, Measure.map_map measurable_snd e.measurable,
      show Prod.snd ∘ e = e₂ ∘ Prod.snd from rfl, ← Measure.map_map e₂.measurable measurable_snd,
      ← Measure.snd]
  rw [mutualInfoRV_def, mutualInfoRV_def]
  change mutualInfo (P.map fun ω ↦ (e₁ (X ω), e₂ (Y ω))) = mutualInfo ρ
  rw [hmap, mutualInfo_def, mutualInfo_def, hfst, hsnd,
    Measure.map_prod_map _ _ e₁.measurable e₂.measurable]
  exact klDiv_map_measurableEquiv_ch ρ (ρ.fst.prod ρ.snd) e

/-- **Equation (6) (`\label{eq_max}`, `main.tex:78`) in `ℝ≥0∞`**: for independent coordinate-space
Gaussian state $X^n \sim \mathcal{N}(\mu, \Sigma)$ (`K.PosSemidef`) and i.i.d. AWGN
$Z^k \sim \mathcal{N}(0, \sigma^2 I_k)$ (`0 < σ`), the information-theoretic mutual information
$I(X^n; H X^n + Z^k)$ equals `ENNReal.ofReal (matrixMutualInfo K σ H)`. -/
theorem mutualInfoRV_awgnLinearObs_eq_ofReal_matrixMutualInfo
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → ℝ} {Z : Ω → m → ℝ}
    {μ : EuclideanSpace ℝ V} {K : Matrix V V ℝ} (hK : K.PosSemidef)
    {σ : ℝ} (hσ : 0 < σ) (H : Matrix m V ℝ)
    (hX : HasLaw (WithLp.toLp 2 ∘ X) (multivariateGaussian μ K) P)
    (hZ : HasLaw (WithLp.toLp 2 ∘ Z) (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix m m ℝ))) P)
    (hXZ : IndepFun X Z P) :
    mutualInfoRV X (fun ω ↦ awgnLinearObs H (X ω) (Z ω)) P =
      ENNReal.ofReal (matrixMutualInfo K σ H) := by
  let eV : EuclideanSpace ℝ V ≃ᵐ (V → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (V → ℝ)).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let em : EuclideanSpace ℝ m ≃ᵐ (m → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (m → ℝ)).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hX' : IndepFun (WithLp.toLp 2 ∘ X) (WithLp.toLp 2 ∘ Z) P :=
    hXZ.comp eV.symm.measurable em.symm.measurable
  have hY_eq : (fun ω ↦ awgnLinearObs H (X ω) (Z ω)) =
      fun ω ↦ em (H.toEuclideanLin ((WithLp.toLp 2 ∘ X) ω) + (WithLp.toLp 2 ∘ Z) ω) := by
    ext ω j
    rw [awgnLinearObs_def]
    change (H *ᵥ X ω) j + Z ω j = H.toEuclideanLin (WithLp.toLp 2 (X ω)) j + Z ω j
    rw [toEuclideanLin_coord]
  have hY_meas : AEMeasurable
      (fun ω ↦ H.toEuclideanLin ((WithLp.toLp 2 ∘ X) ω) + (WithLp.toLp 2 ∘ Z) ω) P :=
    ((measurable_toEuclideanLin H).comp_aemeasurable hX.aemeasurable).fun_add hZ.aemeasurable
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hSN : (σ ^ 2 • (1 : Matrix m m ℝ)).PosDef := PosDef.one.smul hσ2
  have hdetSN : (σ ^ 2 • (1 : Matrix m m ℝ)).det = (σ ^ 2) ^ Fintype.card m := by
    rw [det_smul, det_one, mul_one]
  rw [hY_eq]
  change mutualInfoRV (fun ω ↦ eV ((WithLp.toLp 2 ∘ X) ω))
      (fun ω ↦ em (H.toEuclideanLin ((WithLp.toLp 2 ∘ X) ω) + (WithLp.toLp 2 ∘ Z) ω)) P = _
  rw [mutualInfoRV_comp_measurableEquiv_ch hX.aemeasurable hY_meas eV em,
    mutualInfoRV_linear_add_multivariateGaussian hK hSN H hX hZ hX',
    matrixMutualInfo_def, obsCov_def, hdetSN]
  congr 2
  rw [one_div_mul_eq_div]

/-- **Equation (6) (`\label{eq_max}`, `main.tex:78`) in `ℝ`**: for independent Gaussian state
$X^n \sim \mathcal{N}(\mu, \Sigma)$ (`K.PosSemidef`) and i.i.d. AWGN
$Z^k \sim \mathcal{N}(0, \sigma^2 I_k)$ (`0 < σ`),
`(mutualInfoRV X (fun ω ↦ awgnLinearObs H (X ω) (Z ω)) P).toReal = matrixMutualInfo K σ H`. -/
theorem toReal_mutualInfoRV_awgnLinearObs_eq_matrixMutualInfo
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → ℝ} {Z : Ω → m → ℝ}
    {μ : EuclideanSpace ℝ V} {K : Matrix V V ℝ} (hK : K.PosSemidef)
    {σ : ℝ} (hσ : 0 < σ) (H : Matrix m V ℝ)
    (hX : HasLaw (WithLp.toLp 2 ∘ X) (multivariateGaussian μ K) P)
    (hZ : HasLaw (WithLp.toLp 2 ∘ Z) (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix m m ℝ))) P)
    (hXZ : IndepFun X Z P) :
    (mutualInfoRV X (fun ω ↦ awgnLinearObs H (X ω) (Z ω)) P).toReal =
      matrixMutualInfo K σ H := by
  rw [mutualInfoRV_awgnLinearObs_eq_ofReal_matrixMutualInfo hK hσ H hX hZ hXZ]
  apply ENNReal.toReal_ofReal
  rw [matrixMutualInfo_def, obsCov_def]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hSN : (σ ^ 2 • (1 : Matrix m m ℝ)).PosSemidef := PosSemidef.one.smul hσ2.le
  have hHKH : (H * K * Hᵀ).PosSemidef := posSemidef_mul_mul_transpose_of_posSemidef hK H
  have hdet_ge : (σ ^ 2) ^ Fintype.card m ≤ (H * K * Hᵀ + σ ^ 2 • (1 : Matrix m m ℝ)).det := by
    have hle := hSN.det_le_det_add hHKH
    rw [add_comm, det_smul, det_one, mul_one] at hle
    exact hle
  have hpow_pos : 0 < (σ ^ 2) ^ Fintype.card m := pow_pos hσ2 (Fintype.card m)
  have hge1 : 1 ≤ 1 / (σ ^ 2) ^ Fintype.card m *
      (H * K * Hᵀ + σ ^ 2 • (1 : Matrix m m ℝ)).det := by
    rw [one_div_mul_eq_div, one_le_div hpow_pos]
    exact hdet_ge
  exact mul_nonneg (by norm_num) (Real.log_nonneg hge1)

/-- **Probabilistic Theorem 1, Condition (1) (`main.tex:87, 142-144`)**: for any
$H \in \mathcal{H}_0$, $I(X^n; H X^n + Z^0) = 0$. -/
theorem mutualInfoRV_awgnLinearObs_fin_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → ℝ} {Z : Ω → Fin 0 → ℝ}
    {μ : EuclideanSpace ℝ V} {K : Matrix V V ℝ} (hK : K.PosSemidef)
    {σ : ℝ} (hσ : 0 < σ) (H : Matrix (Fin 0) V ℝ)
    (hX : HasLaw (WithLp.toLp 2 ∘ X) (multivariateGaussian μ K) P)
    (hZ : HasLaw (WithLp.toLp 2 ∘ Z)
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin 0) (Fin 0) ℝ))) P)
    (hXZ : IndepFun X Z P) :
    mutualInfoRV X (fun ω ↦ awgnLinearObs H (X ω) (Z ω)) P = 0 := by
  rw [mutualInfoRV_awgnLinearObs_eq_ofReal_matrixMutualInfo hK hσ H hX hZ hXZ,
    matrixMutualInfo_fin_zero, ENNReal.ofReal_zero]

/-- **Probabilistic subset mutual information formula (`\label{AWGN}`, `\label{eq_max}`)**: given a
single Gaussian state vector $X \sim \mathcal{N}(\mu, \Sigma)$ (`K.PosSemidef`) and independent
node-wise i.i.d. AWGN $Z \sim \mathcal{N}(0, \sigma^2 I_V)$ (`0 < σ`), the noisy sensor readings
$Y_i = X_i + Z_i$ restricted to any subset $\mathcal{S} \subseteq \mathcal{V}$ have mutual
information
`(mutualInfoRV X (fun ω (i : S) ↦ X ω i + Z ω i) P).toReal = sensorMutualInfo K σ S`. -/
theorem toReal_mutualInfoRV_subsetObs_eq_sensorMutualInfo
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → V → ℝ}
    {μ : EuclideanSpace ℝ V} {K : Matrix V V ℝ} (hK : K.PosSemidef)
    {σ : ℝ} (hσ : 0 < σ)
    (hX : HasLaw (WithLp.toLp 2 ∘ X) (multivariateGaussian μ K) P)
    (hZ : HasLaw (WithLp.toLp 2 ∘ Z) (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix V V ℝ))) P)
    (hXZ : IndepFun X Z P) (S : Finset V) :
    (mutualInfoRV X (fun ω (i : S) ↦ X ω i + Z ω i) P).toReal = sensorMutualInfo K σ S := by
  let ZS : Ω → S → ℝ := fun ω i ↦ Z ω (i : V)
  have hZS_law : HasLaw (WithLp.toLp 2 ∘ ZS)
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix S S ℝ))) P := by
    have hmap := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ V) (PosSemidef.one.smul (sq_nonneg σ)) (fun i : S ↦ (i : V))
    have hsub : (σ ^ 2 • (1 : Matrix V V ℝ)).submatrix (fun i : S ↦ (i : V))
        (fun j : S ↦ (j : V)) = σ ^ 2 • (1 : Matrix S S ℝ) := by
      ext i j
      simp [Matrix.one_apply]
    have hzero : (WithLp.toLp 2 fun i : S ↦ (0 : EuclideanSpace ℝ V) (i : V)) = 0 := by
      ext i; rfl
    rw [hsub, hzero] at hmap
    let proj : EuclideanSpace ℝ V → EuclideanSpace ℝ S :=
      fun z ↦ WithLp.toLp 2 fun i : S ↦ z (i : V)
    have hproj_meas : Measurable proj := by
      have hcont : Continuous proj :=
        (WithLp.linearEquiv 2 ℝ (S → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
          (continuous_pi fun i : S ↦ (PiLp.continuous_apply 2 (fun _ : V ↦ ℝ) (i : V)))
      exact hcont.measurable
    have hcomp : WithLp.toLp 2 ∘ ZS = proj ∘ (WithLp.toLp 2 ∘ Z) := rfl
    refine ⟨hproj_meas.comp_aemeasurable hZ.aemeasurable, ?_⟩
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hproj_meas.aemeasurable hZ.aemeasurable,
      hZ.map_eq, hmap]
  have hX_ZS : IndepFun X ZS P :=
    hXZ.comp measurable_id (measurable_pi_iff.mpr fun i : S ↦ measurable_pi_apply (i : V))
  have hY_eq : (fun ω (i : S) ↦ X ω i + Z ω i) =
      fun ω ↦ awgnLinearObs (subsetObsMatrix S) (X ω) (ZS ω) := by
    ext ω i
    simp [ZS]
  rw [hY_eq, toReal_mutualInfoRV_awgnLinearObs_eq_matrixMutualInfo hK hσ (subsetObsMatrix S)
      hX hZS_law hX_ZS,
    ← sensorMutualInfo_eq_matrixMutualInfo]

/-- **Equation (53) (`\label{53}`, `main.tex:432-445`)**: for independent
$X \sim \mathcal{N}(\mu, \Sigma)$ (`K.PosSemidef`) and $Z \sim \mathcal{N}(0, \sigma^2 I_V)$, and
any subsets $\mathcal{S}, \Gamma \subseteq \mathcal{V}$, the joint vector
$(H_\Gamma X, H_{\mathcal{S}} X + Z_{\mathcal{S}})$ in `EuclideanSpace ℝ (Γ ⊕ S)` has
multivariate Gaussian distribution with mean
$(H_\Gamma \mu, H_{\mathcal{S}} \mu)$ and block covariance matrix
$\begin{pmatrix} H_\Gamma \Sigma H_\Gamma^\top & H_\Gamma \Sigma H_{\mathcal{S}}^\top \\
H_{\mathcal{S}} \Sigma H_\Gamma^\top & H_{\mathcal{S}} \Sigma H_{\mathcal{S}}^\top + \sigma^2 I_s
\end{pmatrix}$. -/
theorem hasLaw_jointSignalObs_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ V} {Z : Ω → EuclideanSpace ℝ V}
    {μ : EuclideanSpace ℝ V} {K : Matrix V V ℝ} (hK : K.PosSemidef)
    (σ : ℝ)
    (hX : HasLaw X (multivariateGaussian μ K) P)
    (hZ : HasLaw Z (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix V V ℝ))) P)
    (hXZ : IndepFun X Z P) (S Γ : Finset V) :
    let e := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Γ) (κ := S)).symm
    let B := subsetObsMatrix S * K * (subsetObsMatrix Γ)ᵀ
    HasLaw
      (fun ω ↦ e ((subsetObsMatrix Γ).toEuclideanLin (X ω),
        (subsetObsMatrix S).toEuclideanLin (X ω) + (subsetObsMatrix S).toEuclideanLin (Z ω)))
      (multivariateGaussian
        (e ((subsetObsMatrix Γ).toEuclideanLin μ, (subsetObsMatrix S).toEuclideanLin μ))
        (fromBlocks (subsetObsMatrix Γ * K * (subsetObsMatrix Γ)ᵀ) Bᵀ B (subsetObsCov K σ S)))
      P := by
  dsimp only
  let eqv := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Γ) (κ := S)
  let e := eqv.symm
  set B := subsetObsMatrix S * K * (subsetObsMatrix Γ)ᵀ
  let H1 : Matrix (Γ ⊕ S) V ℝ := fromRows (subsetObsMatrix Γ) (subsetObsMatrix S)
  let H2 : Matrix (Γ ⊕ S) V ℝ := fromRows (0 : Matrix Γ V ℝ) (subsetObsMatrix S)
  have hH1_meas : Measurable H1.toEuclideanLin := measurable_toEuclideanLin H1
  have hH2_meas : Measurable H2.toEuclideanLin := measurable_toEuclideanLin H2
  have hK_symm : K.IsSymm := hK.isHermitian
  have h1_law : HasLaw (fun ω ↦ H1.toEuclideanLin (X ω))
      (multivariateGaussian (H1.toEuclideanLin μ) (H1 * K * H1ᵀ)) P := by
    have hmap : (multivariateGaussian μ K).map H1.toEuclideanLin =
        multivariateGaussian (H1.toEuclideanLin μ) (H1 * K * H1ᵀ) := by
      simpa only [add_zero] using TauCeti.Probability.map_affine_multivariateGaussian μ hK H1 0
    refine ⟨hH1_meas.comp_aemeasurable hX.aemeasurable, ?_⟩
    change P.map (H1.toEuclideanLin ∘ X) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hH1_meas.aemeasurable hX.aemeasurable,
      hX.map_eq, hmap]
  have h2_law : HasLaw (fun ω ↦ H2.toEuclideanLin (Z ω))
      (multivariateGaussian 0 (H2 * (σ ^ 2 • (1 : Matrix V V ℝ)) * H2ᵀ)) P := by
    have hmap : (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix V V ℝ))).map H2.toEuclideanLin =
        multivariateGaussian 0 (H2 * (σ ^ 2 • (1 : Matrix V V ℝ)) * H2ᵀ) := by
      simpa only [map_zero, add_zero] using
        TauCeti.Probability.map_affine_multivariateGaussian
          (0 : EuclideanSpace ℝ V) (PosSemidef.one.smul (sq_nonneg σ)) H2 0
    refine ⟨hH2_meas.comp_aemeasurable hZ.aemeasurable, ?_⟩
    change P.map (H2.toEuclideanLin ∘ Z) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hH2_meas.aemeasurable hZ.aemeasurable,
      hZ.map_eq, hmap]
  have h12_indep : IndepFun (fun ω ↦ H1.toEuclideanLin (X ω)) (fun ω ↦ H2.toEuclideanLin (Z ω)) P :=
    hXZ.comp hH1_meas hH2_meas
  have hsum := hasLaw_add_of_indepFun_multivariateGaussian
    (posSemidef_mul_mul_transpose_of_posSemidef hK H1)
    (posSemidef_mul_mul_transpose_of_posSemidef (PosSemidef.one.smul (sq_nonneg σ)) H2)
    h1_law h2_law h12_indep
  have hfun_eq : (fun ω ↦ H1.toEuclideanLin (X ω) + H2.toEuclideanLin (Z ω)) =
      fun ω ↦ e ((subsetObsMatrix Γ).toEuclideanLin (X ω),
        (subsetObsMatrix S).toEuclideanLin (X ω) + (subsetObsMatrix S).toEuclideanLin (Z ω)) := by
    funext ω
    apply eqv.injective
    simp only [e, ContinuousLinearEquiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · ext g
      change (H1.toEuclideanLin (X ω) + H2.toEuclideanLin (Z ω)) (Sum.inl g) =
        (subsetObsMatrix Γ).toEuclideanLin (X ω) g
      simp [H1, H2, toEuclideanLin_coord, mulVec, dotProduct]
    · ext s
      change (H1.toEuclideanLin (X ω) + H2.toEuclideanLin (Z ω)) (Sum.inr s) =
        (subsetObsMatrix S).toEuclideanLin (X ω) s + (subsetObsMatrix S).toEuclideanLin (Z ω) s
      simp [H1, H2, toEuclideanLin_coord, mulVec, dotProduct]
  have hmean_eq : H1.toEuclideanLin μ + 0 =
      e ((subsetObsMatrix Γ).toEuclideanLin μ, (subsetObsMatrix S).toEuclideanLin μ) := by
    apply eqv.injective
    simp only [e, ContinuousLinearEquiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · ext g
      change (H1.toEuclideanLin μ + 0) (Sum.inl g) = (subsetObsMatrix Γ).toEuclideanLin μ g
      simp [H1, toEuclideanLin_coord, mulVec, dotProduct]
    · ext s
      change (H1.toEuclideanLin μ + 0) (Sum.inr s) = (subsetObsMatrix S).toEuclideanLin μ s
      simp [H1, toEuclideanLin_coord, mulVec, dotProduct]
  have hcov_eq : H1 * K * H1ᵀ + H2 * (σ ^ 2 • (1 : Matrix V V ℝ)) * H2ᵀ =
      fromBlocks (subsetObsMatrix Γ * K * (subsetObsMatrix Γ)ᵀ) Bᵀ B (subsetObsCov K σ S) := by
    ext (g₁ | s₁) (g₂ | s₂)
    · simp [H1, H2, Matrix.mul_apply, subsetObsMatrix_apply]
    · have hsym : K (s₂ : V) (g₁ : V) = K (g₁ : V) (s₂ : V) :=
        (congrFun (congrFun hK_symm (s₂ : V)) (g₁ : V)).symm
      simp [H1, H2, B, Matrix.mul_apply, subsetObsMatrix_apply, hsym]
    · simp [H1, H2, B, Matrix.mul_apply, subsetObsMatrix_apply]
    · simp [H1, H2, subsetObsCov_apply, Matrix.mul_apply, subsetObsMatrix_apply, eq_comm]
  rw [hfun_eq, hmean_eq, hcov_eq] at hsum
  exact hsum

/-- **Non-vacuity of the probabilistic AWGN Gaussian sensor network**: for any mean
$\mu \in \mathbb{R}^V$, covariance matrix $\Sigma : \mathrm{Matrix}\,V\,V\,\mathbb{R}$, and noise
standard deviation $\sigma \in \mathbb{R}$, there exists a probability space carrying independent
$X \sim \mathcal{N}(\mu, \Sigma)$ and i.i.d. AWGN $Z \sim \mathcal{N}(0, \sigma^2 I_V)$. -/
theorem exists_awgnGaussianNetwork
    (μ : EuclideanSpace ℝ V) (K : Matrix V V ℝ) (σ : ℝ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Z : Ω → V → ℝ),
      HasLaw (WithLp.toLp 2 ∘ X) (multivariateGaussian μ K) P ∧
      HasLaw (WithLp.toLp 2 ∘ Z) (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix V V ℝ))) P ∧
      IndepFun X Z P := by
  let μX : Measure (EuclideanSpace ℝ V) := multivariateGaussian μ K
  let μZ : Measure (EuclideanSpace ℝ V) := multivariateGaussian 0 (σ ^ 2 • (1 : Matrix V V ℝ))
  let P : Measure (EuclideanSpace ℝ V × EuclideanSpace ℝ V) := μX.prod μZ
  let X : EuclideanSpace ℝ V × EuclideanSpace ℝ V → V → ℝ := fun p ↦ WithLp.ofLp p.1
  let Z : EuclideanSpace ℝ V × EuclideanSpace ℝ V → V → ℝ := fun p ↦ WithLp.ofLp p.2
  have _ : IsProbabilityMeasure μX := inferInstance
  have _ : IsProbabilityMeasure μZ := inferInstance
  have _ : IsProbabilityMeasure P := inferInstance
  refine ⟨EuclideanSpace ℝ V × EuclideanSpace ℝ V, inferInstance, P, inferInstance, X, Z,
    ?_, ?_, ?_⟩
  · refine ⟨measurable_fst.aemeasurable, ?_⟩
    change (μX.prod μZ).map Prod.fst = μX
    simpa only [measure_univ, one_smul] using (Measure.map_fst_prod (μ := μX) (ν := μZ))
  · refine ⟨measurable_snd.aemeasurable, ?_⟩
    change (μX.prod μZ).map Prod.snd = μZ
    simpa only [measure_univ, one_smul] using (Measure.map_snd_prod (μ := μX) (ν := μZ))
  · have hindep_id : IndepFun (Prod.fst : EuclideanSpace ℝ V × EuclideanSpace ℝ V → _)
        Prod.snd P := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable]
      simp [P, Measure.map_fst_prod, Measure.map_snd_prod]
    exact hindep_id.comp
      (WithLp.linearEquiv 2 ℝ (V → ℝ)).toContinuousLinearEquiv.continuous.measurable
      (WithLp.linearEquiv 2 ℝ (V → ℝ)).toContinuousLinearEquiv.continuous.measurable

end ProbabilisticAWGNChannel

end Papers.arxiv_2409_03541
