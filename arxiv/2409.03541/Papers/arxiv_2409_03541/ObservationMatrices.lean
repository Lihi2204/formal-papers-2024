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

public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import Papers.arxiv_2409_03541.BlockMatrix

import Mathlib.Tactic.Ring

/-!
# Linear Observation Matrices and the Gaussian Mutual Information Objective

Formalization of the linear observation model and mutual information objective from Section 1
("Introduction") and Section 3 of George Crowley and Iñaki Esnaola, *Submodularity of Mutual
Information for Multivariate Gaussian Sources with Additive Noise* (`arXiv:2409.03541v1`):

1. **Linear observation matrices (Definition 1, `\label{def_linear_obs}`)**:
   standard node basis vectors $e_i$ (`stdBasisVec`), row-selection matrices (`tupleObsMatrix`),
   the families $\mathcal{H}_k(\mathcal{A})$ (`linearObsMatricesOn`, `\label{H_k_aux}`) and
   $\mathcal{H}_k$ (`linearObsMatrices`, `\label{H_k}`), canonical subset observation matrices
   $H_{\mathcal{S}}$ (`subsetObsMatrix`, `finSubsetObsMatrix`), and the AWGN linear measurement
   operator $Y^k = H X^n + Z^k$ (`awgnLinearObs`, `\label{AWGN}`, `\label{vec_AWGN}`,
   `\label{dam1}`).
2. **Mutual information objective and ordering invariance (`\label{eq_max}`)**:
   the observation covariance $H \Sigma H^\top + \sigma^2 I_m$ (`obsCov`, `subsetObsCov`),
   the matrix objective
   $f(H) = \frac{1}{2} \log\left(\sigma^{-2k} \det(H \Sigma H^\top + \sigma^2 I_k)\right)$
   (`matrixMutualInfo`), the subset objective $z(\mathcal{S}) = f(H_{\mathcal{S}})$
   (`sensorMutualInfo`), ordering invariance over every bijection `e : m ≃ S`
   (`sensorMutualInfo_eq_matrixMutualInfo_of_equiv`), and the differential-entropy derivation
   (`multivariateDiffEntropy_obs_sub_noise_eq_matrixMutualInfo`).

## Main declarations

* `Papers.arxiv_2409_03541.stdBasisVec`, `Papers.arxiv_2409_03541.tupleObsMatrix`,
  `Papers.arxiv_2409_03541.linearObsMatricesOn`, `Papers.arxiv_2409_03541.linearObsMatrices`,
  `Papers.arxiv_2409_03541.subsetObsMatrix`, `Papers.arxiv_2409_03541.finSubsetObsMatrix`,
  `Papers.arxiv_2409_03541.awgnLinearObs`: Definition 1 and Equations (1)–(4).
* `Papers.arxiv_2409_03541.obsCov`, `Papers.arxiv_2409_03541.subsetObsCov`,
  `Papers.arxiv_2409_03541.matrixMutualInfo`, `Papers.arxiv_2409_03541.sensorMutualInfo`,
  `Papers.arxiv_2409_03541.sensorMutualInfo_eq_matrixMutualInfo_of_equiv`,
  `Papers.arxiv_2409_03541.multivariateDiffEntropy_obs_sub_noise_eq_matrixMutualInfo`,
  `Papers.arxiv_2409_03541.matrixMutualInfo_fin_zero`,
  `Papers.arxiv_2409_03541.sensorMutualInfo_empty`: Equation (6), Equation (8)
  (`main.tex:137`), and Theorem 1.1, Condition (1) (`main.tex:87, 142-144`).

## Source correspondence

* Section 1, Equations (1)–(2) (`\label{AWGN}`, `\label{vec_AWGN}`, `main.tex:35-45`) and
  Equation (4) (`\label{dam1}`, `main.tex:66-69`): `awgnLinearObs`.
* Section 1, Definition 1 (`\label{def_linear_obs}`, `\label{H_k}`, `\label{H_k_aux}`,
  `main.tex:46-64`) and Section 3 (`main.tex:131-140`): `stdBasisVec`, `tupleObsMatrix`,
  `linearObsMatricesOn`, `linearObsMatrices`, `subsetObsMatrix`, `finSubsetObsMatrix`.
* Section 1, Equation (6) (`\label{eq_max}`, `main.tex:76-82`), Section 3 Equation (8)
  (`main.tex:137`), and Condition (1) (`main.tex:87, 142-144`): `obsCov`, `subsetObsCov`,
  `matrixMutualInfo`, `sensorMutualInfo`, `sensorMutualInfo_eq_matrixMutualInfo_of_equiv`,
  `multivariateDiffEntropy_obs_sub_noise_eq_matrixMutualInfo`, `matrixMutualInfo_fin_zero`,
  `sensorMutualInfo_empty`.
-/

public section

open Matrix ProbabilityTheory Real InformationTheory
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2409_03541

/-! ### 1. Linear observation matrices and AWGN measurement model -/

section LinearObservationMatrices

variable {V : Type*}

/-- The $i$-th standard basis vector $e_i \in \{0, 1\}^V$, taking value $1$ at node $i$ and $0$
elsewhere (`main.tex:63`). -/
def stdBasisVec [DecidableEq V] (i : V) : V → ℝ :=
  Pi.single i 1

/-- Definitional formula for `stdBasisVec`. -/
theorem stdBasisVec_def [DecidableEq V] (i : V) :
    stdBasisVec i = Pi.single i (1 : ℝ) := by rfl

/-- Evaluating `stdBasisVec i` at $i$ yields $1$. -/
@[simp, grind =]
theorem stdBasisVec_self [DecidableEq V] (i : V) :
    stdBasisVec i i = 1 := by
  exact Pi.single_eq_same (M := fun _ ↦ ℝ) i (1 : ℝ)

/-- Evaluating `stdBasisVec i` at $v \ne i$ yields $0$. -/
theorem stdBasisVec_of_ne [DecidableEq V] {i v : V} (h : v ≠ i) :
    stdBasisVec i v = 0 := by
  exact Pi.single_eq_of_ne (M := fun _ ↦ ℝ) h (1 : ℝ)

/-- The row-selection linear observation matrix
$H = \begin{pmatrix} e_{i_1}^\top, \dots, e_{i_m}^\top \end{pmatrix}^\top$ associated with a
sensor index tuple $\mathrm{sel} : m \to V$ (`\label{def_linear_obs}`). -/
def tupleObsMatrix {m : Type*} [DecidableEq V] (sel : m → V) : Matrix m V ℝ :=
  Matrix.of fun j v ↦ stdBasisVec (sel j) v

/-- Definitional formula for `tupleObsMatrix`. -/
theorem tupleObsMatrix_def {m : Type*} [DecidableEq V] (sel : m → V) :
    tupleObsMatrix sel = Matrix.of fun j v ↦ stdBasisVec (sel j) v := by rfl

/-- Entrywise evaluation of `tupleObsMatrix`. -/
@[simp, grind =]
theorem tupleObsMatrix_apply {m : Type*} [DecidableEq V] (sel : m → V) (j : m) (v : V) :
    tupleObsMatrix sel j v = if v = sel j then 1 else 0 := by
  simp [tupleObsMatrix, stdBasisVec, Pi.single_apply]

/-- The set $\mathcal{H}_k(\mathcal{A})$ of $k \times n$ linear observation matrices whose row
basis indices belong to $\mathcal{A} \subseteq \mathcal{V}$ (`\label{H_k_aux}`,
`main.tex:60-62`). -/
def linearObsMatricesOn [DecidableEq V] (A : Finset V) (k : ℕ) : Set (Matrix (Fin k) V ℝ) :=
  {H | ∃ sel : Fin k → V, (∀ j : Fin k, sel j ∈ A) ∧ H = tupleObsMatrix sel}

/-- Definitional formula for `linearObsMatricesOn`. -/
theorem linearObsMatricesOn_def [DecidableEq V] (A : Finset V) (k : ℕ) :
    linearObsMatricesOn A k =
      {H | ∃ sel : Fin k → V, (∀ j : Fin k, sel j ∈ A) ∧ H = tupleObsMatrix sel} := by rfl

/-- Membership characterization for $\mathcal{H}_k(\mathcal{A})$. -/
@[simp, grind =]
theorem mem_linearObsMatricesOn_iff [DecidableEq V] {A : Finset V} {k : ℕ}
    {H : Matrix (Fin k) V ℝ} :
    H ∈ linearObsMatricesOn A k ↔
      ∃ sel : Fin k → V, (∀ j : Fin k, sel j ∈ A) ∧ H = tupleObsMatrix sel := by
  exact Iff.rfl

/-- The set $\mathcal{H}_k = \bigcup_{\mathcal{A} \subseteq \mathcal{V},\, |\mathcal{A}| = k}
\mathcal{H}_k(\mathcal{A})$ of $k$-sensor linear observation matrices (`\label{H_k}`,
`main.tex:54-56`). -/
def linearObsMatrices (V : Type*) [DecidableEq V] (k : ℕ) :
    Set (Matrix (Fin k) V ℝ) :=
  ⋃ (A : Finset V) (_ : A.card = k), linearObsMatricesOn A k

/-- Definitional formula for `linearObsMatrices`. -/
theorem linearObsMatrices_def [DecidableEq V] (k : ℕ) :
    linearObsMatrices V k = ⋃ (A : Finset V) (_ : A.card = k), linearObsMatricesOn A k := by rfl

/-- Membership characterization for $\mathcal{H}_k$. -/
@[simp, grind =]
theorem mem_linearObsMatrices_iff [DecidableEq V] {k : ℕ} {H : Matrix (Fin k) V ℝ} :
    H ∈ linearObsMatrices V k ↔
      ∃ A : Finset V, A.card = k ∧ H ∈ linearObsMatricesOn A k := by
  simp [linearObsMatrices]

/-- The $0$-sensor observation family $\mathcal{H}_0$ is nonempty (containing the unique
`Fin 0 × V` observation matrix). -/
theorem linearObsMatrices_zero_nonempty [DecidableEq V] :
    (linearObsMatrices V 0).Nonempty := by
  exact ⟨tupleObsMatrix Fin.elim0, mem_linearObsMatrices_iff.mpr
    ⟨∅, Finset.card_empty, ⟨Fin.elim0, fun j ↦ j.elim0, rfl⟩⟩⟩

/-- The canonical subset observation matrix
$H_{\mathcal{S}} : \mathrm{Matrix}\,\mathcal{S}\,V\,\mathbb{R}$ whose row indexed by
$i \in \mathcal{S}$ is the standard basis vector $e_i^\top$ (`main.tex:131-140`). -/
def subsetObsMatrix [DecidableEq V] (S : Finset V) : Matrix S V ℝ :=
  tupleObsMatrix (fun i : S ↦ (i : V))

/-- Definitional formula for `subsetObsMatrix`. -/
theorem subsetObsMatrix_def [DecidableEq V] (S : Finset V) :
    subsetObsMatrix S = tupleObsMatrix (fun i : S ↦ (i : V)) := by rfl

/-- Entrywise evaluation of `subsetObsMatrix`. -/
@[simp, grind =]
theorem subsetObsMatrix_apply [DecidableEq V] (S : Finset V) (i : S) (v : V) :
    subsetObsMatrix S i v = if v = (i : V) then 1 else 0 := by
  exact tupleObsMatrix_apply (fun i : S ↦ (i : V)) i v

/-- The `Fin S.card`-indexed subset observation matrix
$H_{\mathcal{S}} \in \{0, 1\}^{|\mathcal{S}| \times n}$ obtained by enumerating $\mathcal{S}$ in
increasing order (`main.tex:140`). -/
def finSubsetObsMatrix [LinearOrder V] (S : Finset V) : Matrix (Fin S.card) V ℝ :=
  tupleObsMatrix (fun j : Fin S.card ↦ ((S.orderIsoOfFin rfl j : S) : V))

/-- Definitional formula for `finSubsetObsMatrix`. -/
theorem finSubsetObsMatrix_def [LinearOrder V] (S : Finset V) :
    finSubsetObsMatrix S =
      tupleObsMatrix (fun j : Fin S.card ↦ ((S.orderIsoOfFin rfl j : S) : V)) := by rfl

/-- The ordered subset observation matrix `finSubsetObsMatrix S` belongs to
$\mathcal{H}_{|\mathcal{S}|}(\mathcal{S})$. -/
theorem finSubsetObsMatrix_mem_linearObsMatricesOn [LinearOrder V] (S : Finset V) :
    finSubsetObsMatrix S ∈ linearObsMatricesOn S S.card := by
  exact ⟨fun j ↦ ((S.orderIsoOfFin rfl j : S) : V), fun j ↦ (S.orderIsoOfFin rfl j).2, rfl⟩

/-- The ordered subset observation matrix `finSubsetObsMatrix S` belongs to
$\mathcal{H}_{|\mathcal{S}|}$. -/
theorem finSubsetObsMatrix_mem_linearObsMatrices [LinearOrder V] (S : Finset V) :
    finSubsetObsMatrix S ∈ linearObsMatrices V S.card := by
  exact mem_linearObsMatrices_iff.mpr ⟨S, rfl, finSubsetObsMatrix_mem_linearObsMatricesOn S⟩

/-- Reindexing `subsetObsMatrix S` along the order isomorphism `S.orderIsoOfFin rfl` yields
`finSubsetObsMatrix S`. -/
theorem finSubsetObsMatrix_eq_submatrix [LinearOrder V] (S : Finset V) :
    finSubsetObsMatrix S = (subsetObsMatrix S).submatrix (S.orderIsoOfFin rfl) id := by rfl

/-- The AWGN linear observation model $Y^k = H X^n + Z^k$ (`\label{AWGN}`, `\label{vec_AWGN}`,
`\label{dam1}`, `main.tex:37, 42, 68`). -/
def awgnLinearObs {m : Type*} [Fintype V] (H : Matrix m V ℝ) (x : V → ℝ) (z : m → ℝ) : m → ℝ :=
  H *ᵥ x + z

/-- Definitional formula for `awgnLinearObs`. -/
theorem awgnLinearObs_def {m : Type*} [Fintype V] (H : Matrix m V ℝ) (x : V → ℝ) (z : m → ℝ) :
    awgnLinearObs H x z = H *ᵥ x + z := by rfl

/-- Coordinatewise formula for `awgnLinearObs` on `subsetObsMatrix S`: sensor $i \in \mathcal{S}$
measures $Y_i = X_i + Z_i$ (`\label{AWGN}`, `main.tex:37`). -/
@[simp, grind =]
theorem awgnLinearObs_subsetObsMatrix_apply [Fintype V] [DecidableEq V] (S : Finset V)
    (x : V → ℝ) (z : S → ℝ) (i : S) :
    awgnLinearObs (subsetObsMatrix S) x z i = x (i : V) + z i := by
  simp [awgnLinearObs, mulVec, dotProduct]

/-- For any two sensor index tuples $\mathrm{sel}_1, \mathrm{sel}_2 : m \to V$ and any matrix
$\Sigma : \mathrm{Matrix}\,V\,V\,\mathbb{R}$,
$(H_{\mathrm{sel}_1} \Sigma H_{\mathrm{sel}_2}^\top)_{a, b} = \Sigma_{\mathrm{sel}_1(a),
\mathrm{sel}_2(b)}$ (`main.tex:266-267`). -/
@[simp, grind =]
theorem tupleObsMatrix_mul_mul_transpose [Fintype V] [DecidableEq V] {m₁ m₂ : Type*}
    (sel₁ : m₁ → V) (sel₂ : m₂ → V) (K : Matrix V V ℝ) :
    tupleObsMatrix sel₁ * K * (tupleObsMatrix sel₂)ᵀ = K.submatrix sel₁ sel₂ := by
  ext a b
  simp [Matrix.mul_apply]

/-- The cross-covariance matrix $H_{\mathcal{S}} \Sigma H_{\mathcal{T}}^\top$ of two subset
observations is the submatrix of $\Sigma$ restricted to $\mathcal{S} \times \mathcal{T}$
(`main.tex:266-273`). -/
@[simp, grind =]
theorem subsetObsMatrix_mul_mul_transpose [Fintype V] [DecidableEq V] (S T : Finset V)
    (K : Matrix V V ℝ) :
    subsetObsMatrix S * K * (subsetObsMatrix T)ᵀ =
      K.submatrix (fun i : S ↦ (i : V)) (fun j : T ↦ (j : V)) := by
  exact tupleObsMatrix_mul_mul_transpose (fun i : S ↦ (i : V)) (fun j : T ↦ (j : V)) K

/-- The rows of `subsetObsMatrix S` are orthonormal:
$H_{\mathcal{S}} H_{\mathcal{S}}^\top = I_{\mathcal{S}}$. -/
@[simp, grind =]
theorem subsetObsMatrix_mul_transpose [Fintype V] [DecidableEq V] (S : Finset V) :
    subsetObsMatrix S * (subsetObsMatrix S)ᵀ = (1 : Matrix S S ℝ) := by
  have h := subsetObsMatrix_mul_mul_transpose S S (1 : Matrix V V ℝ)
  rw [Matrix.mul_one] at h
  rw [h]
  ext i j
  simp only [submatrix_apply, Matrix.one_apply, Subtype.coe_inj]

end LinearObservationMatrices

/-! ### 2. Mutual information objective and Gaussian differential-entropy bridge -/

section MatrixObservationObjective

variable {V : Type*} [Fintype V]

/-- The noisy observation covariance matrix $H \Sigma H^\top + \sigma^2 I_m$ for an observation
matrix $H : \mathrm{Matrix}\,m\,V\,\mathbb{R}$ and AWGN variance $\sigma^2$ (`\label{eq_max}`). -/
def obsCov {m : Type*} [DecidableEq m] (K : Matrix V V ℝ) (σ : ℝ) (H : Matrix m V ℝ) :
    Matrix m m ℝ :=
  H * K * Hᵀ + σ ^ 2 • (1 : Matrix m m ℝ)

/-- Definitional formula for `obsCov`. -/
theorem obsCov_def {m : Type*} [DecidableEq m] (K : Matrix V V ℝ) (σ : ℝ) (H : Matrix m V ℝ) :
    obsCov K σ H = H * K * Hᵀ + σ ^ 2 • (1 : Matrix m m ℝ) := by rfl

/-- For $\Sigma \succeq 0$ and $\sigma > 0$, the noisy observation covariance matrix
$H \Sigma H^\top + \sigma^2 I_m$ is positive definite for every observation matrix $H$. -/
theorem posDef_obsCov_of_posSemidef {m : Type*} [Finite m] [DecidableEq m] {K : Matrix V V ℝ}
    (hK : K.PosSemidef) {σ : ℝ} (hσ : 0 < σ) (H : Matrix m V ℝ) :
    (obsCov K σ H).PosDef := by
  cases nonempty_fintype m
  rw [obsCov_def]
  have hH : (H * K * Hᵀ).PosSemidef := posSemidef_mul_mul_transpose_of_posSemidef hK H
  have hI : (σ ^ 2 • (1 : Matrix m m ℝ)).PosDef := PosDef.one.smul (sq_pos_of_pos hσ)
  exact hI.posSemidef_add hH

/-- For $\Sigma \succ 0$ and $\sigma > 0$, the noisy observation covariance matrix
$H \Sigma H^\top + \sigma^2 I_m$ is positive definite for every observation matrix $H$. -/
theorem posDef_obsCov {m : Type*} [Finite m] [DecidableEq m] {K : Matrix V V ℝ} (hK : K.PosDef)
    {σ : ℝ} (hσ : 0 < σ) (H : Matrix m V ℝ) :
    (obsCov K σ H).PosDef :=
  posDef_obsCov_of_posSemidef hK.posSemidef hσ H

/-- The mutual information objective function
$f(H) = \frac{1}{2} \log\left(\frac{1}{\sigma^{2k}} \det(H \Sigma H^\top + \sigma^2 I_k)\right)$
from Equation (6) (`\label{eq_max}`, `main.tex:78`). -/
noncomputable def matrixMutualInfo (K : Matrix V V ℝ) (σ : ℝ) {m : Type*} [Fintype m]
    [DecidableEq m] (H : Matrix m V ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 / (σ ^ 2) ^ Fintype.card m * (obsCov K σ H).det)

/-- Definitional formula for `matrixMutualInfo`. -/
theorem matrixMutualInfo_def (K : Matrix V V ℝ) (σ : ℝ) {m : Type*} [Fintype m]
    [DecidableEq m] (H : Matrix m V ℝ) :
    matrixMutualInfo K σ H =
      (1 / 2 : ℝ) * Real.log (1 / (σ ^ 2) ^ Fintype.card m * (obsCov K σ H).det) := by rfl

/-- **Gaussian differential-entropy derivation of Equation (6)** (`\label{eq_max}`, `main.tex:78`):
for $\Sigma \succ 0$ and $\sigma > 0$, the mutual information
$I(X^n; H X^n + Z^k) = h(H X^n + Z^k) - h(Z^k)$ between the state vector $X^n \sim
\mathcal{N}(\mu, \Sigma)$ and noisy observations $Y^k = H X^n + Z^k \sim \mathcal{N}(\mu_Y,
H \Sigma H^\top + \sigma^2 I_k)$ with $Z^k \sim \mathcal{N}(\mu_Z, \sigma^2 I_k)$ equals
`matrixMutualInfo K σ H`. -/
theorem multivariateDiffEntropy_obs_sub_noise_eq_matrixMutualInfo {m : Type*} [Fintype m]
    [DecidableEq m] {K : Matrix V V ℝ} (hK : K.PosDef) {σ : ℝ} (hσ : 0 < σ)
    (H : Matrix m V ℝ) (μY μZ : EuclideanSpace ℝ m) :
    multivariateDiffEntropy (multivariateGaussian μY (obsCov K σ H)) -
        multivariateDiffEntropy (multivariateGaussian μZ (σ ^ 2 • (1 : Matrix m m ℝ))) =
      ((matrixMutualInfo K σ H : ℝ) : EReal) := by
  have hY : (obsCov K σ H).PosDef := posDef_obsCov hK hσ H
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hZ : (σ ^ 2 • (1 : Matrix m m ℝ)).PosDef := PosDef.one.smul hσ2
  have hdetZ : (σ ^ 2 • (1 : Matrix m m ℝ)).det = (σ ^ 2) ^ Fintype.card m := by
    rw [det_smul, det_one, mul_one]
  have hpow_pos : 0 < (σ ^ 2) ^ Fintype.card m := pow_pos hσ2 (Fintype.card m)
  have hlog :
      Real.log (1 / (σ ^ 2) ^ Fintype.card m * (obsCov K σ H).det) =
        Real.log (obsCov K σ H).det - Real.log ((σ ^ 2) ^ Fintype.card m) := by
    rw [one_div_mul_eq_div, Real.log_div hY.det_pos.ne' hpow_pos.ne']
  rw [multivariateDiffEntropy_multivariateGaussian μY hY,
    multivariateDiffEntropy_multivariateGaussian μZ hZ,
    ← EReal.coe_sub, EReal.coe_eq_coe_iff, hdetZ, matrixMutualInfo_def, hlog]
  ring

/-- **Theorem 1, Condition (1) on empty index types** (`\label{th1}`, `main.tex:87, 142-144`):
for any observation matrix $H$ with an empty row index type, $f(H) = 0$. -/
@[simp]
theorem matrixMutualInfo_of_isEmpty {m : Type*} [Fintype m] [DecidableEq m] [IsEmpty m]
    (K : Matrix V V ℝ) (σ : ℝ) (H : Matrix m V ℝ) :
    matrixMutualInfo K σ H = 0 := by
  simp [matrixMutualInfo_def]

/-- **Theorem 1, Condition (1) on $\mathcal{H}_0$** (`\label{th1}`, `main.tex:87, 142-144`):
for every $H : \mathrm{Matrix}\,(\mathrm{Fin}\,0)\,V\,\mathbb{R}$, $f(H) = 0$. -/
theorem matrixMutualInfo_fin_zero (K : Matrix V V ℝ) (σ : ℝ) (H : Matrix (Fin 0) V ℝ) :
    matrixMutualInfo K σ H = 0 :=
  matrixMutualInfo_of_isEmpty K σ H

/-- **Theorem 1, Condition (1) phrased via $\mathcal{H}_0$ membership** (`\label{th1}`,
`main.tex:87`): for every $H \in \mathcal{H}_0$, $f(H) = 0$. -/
theorem matrixMutualInfo_of_mem_linearObsMatrices_zero [DecidableEq V] (K : Matrix V V ℝ) (σ : ℝ)
    {H : Matrix (Fin 0) V ℝ} (_hH : H ∈ linearObsMatrices V 0) :
    matrixMutualInfo K σ H = 0 :=
  matrixMutualInfo_fin_zero K σ H

end MatrixObservationObjective

section SubsetObservationObjective

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The noisy observation covariance matrix
$W_{\mathcal{S}} = H_{\mathcal{S}} \Sigma H_{\mathcal{S}}^\top + \sigma^2 I_{\mathcal{S}}$ for a
sensor subset $\mathcal{S} \subseteq \mathcal{V}$ (`main.tex:137`). -/
def subsetObsCov (K : Matrix V V ℝ) (σ : ℝ) (S : Finset V) : Matrix S S ℝ :=
  obsCov K σ (subsetObsMatrix S)

/-- Definitional formula for `subsetObsCov`. -/
theorem subsetObsCov_def (K : Matrix V V ℝ) (σ : ℝ) (S : Finset V) :
    subsetObsCov K σ S =
      subsetObsMatrix S * K * (subsetObsMatrix S)ᵀ + σ ^ 2 • (1 : Matrix S S ℝ) := by rfl

/-- `subsetObsCov K σ S` is the principal submatrix of $\Sigma + \sigma^2 I_V$ on
$\mathcal{S} \times \mathcal{S}$. -/
theorem subsetObsCov_eq_submatrix (K : Matrix V V ℝ) (σ : ℝ) (S : Finset V) :
    subsetObsCov K σ S =
      (K + σ ^ 2 • (1 : Matrix V V ℝ)).submatrix (fun i : S ↦ (i : V)) (fun j : S ↦ (j : V)) := by
  ext i j
  simp [subsetObsCov_def, Matrix.one_apply]

/-- Entrywise evaluation of `subsetObsCov`. -/
@[simp, grind =]
theorem subsetObsCov_apply (K : Matrix V V ℝ) (σ : ℝ) (S : Finset V) (i j : S) :
    subsetObsCov K σ S i j = K (i : V) (j : V) + if i = j then σ ^ 2 else 0 := by
  rw [subsetObsCov_eq_submatrix]
  simp [Matrix.one_apply]

/-- For $\Sigma \succ 0$ and $\sigma > 0$, the subset observation covariance matrix
$H_{\mathcal{S}} \Sigma H_{\mathcal{S}}^\top + \sigma^2 I_{\mathcal{S}}$ is positive definite. -/
theorem posDef_subsetObsCov {K : Matrix V V ℝ} (hK : K.PosDef) {σ : ℝ} (hσ : 0 < σ)
    (S : Finset V) :
    (subsetObsCov K σ S).PosDef :=
  posDef_obsCov hK hσ (subsetObsMatrix S)

/-- For $\Sigma \succ 0$ and $\sigma > 0$,
$\det(H_{\mathcal{S}} \Sigma H_{\mathcal{S}}^\top + \sigma^2 I_{\mathcal{S}}) > 0$
(`main.tex:247`). -/
theorem det_subsetObsCov_pos {K : Matrix V V ℝ} (hK : K.PosDef) {σ : ℝ} (hσ : 0 < σ)
    (S : Finset V) :
    0 < (subsetObsCov K σ S).det :=
  (posDef_subsetObsCov hK hσ S).det_pos

/-- The set-function mutual information cost function
$z(\mathcal{S}) = f(H_{\mathcal{S}}) = \frac{1}{2} \log\left(\frac{1}{\sigma^{2s}}
\det(H_{\mathcal{S}} \Sigma H_{\mathcal{S}}^\top + \sigma^2 I_s)\right)$ from Equation (8)
(`main.tex:137`). -/
noncomputable def sensorMutualInfo (K : Matrix V V ℝ) (σ : ℝ) (S : Finset V) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 / (σ ^ 2) ^ S.card * (subsetObsCov K σ S).det)

/-- Definitional formula for `sensorMutualInfo`. -/
theorem sensorMutualInfo_def (K : Matrix V V ℝ) (σ : ℝ) (S : Finset V) :
    sensorMutualInfo K σ S =
      (1 / 2 : ℝ) * Real.log (1 / (σ ^ 2) ^ S.card * (subsetObsCov K σ S).det) := by rfl

/-- `sensorMutualInfo K σ S` equals `matrixMutualInfo K σ (subsetObsMatrix S)`. -/
theorem sensorMutualInfo_eq_matrixMutualInfo (K : Matrix V V ℝ) (σ : ℝ) (S : Finset V) :
    sensorMutualInfo K σ S = matrixMutualInfo K σ (subsetObsMatrix S) := by
  simp [sensorMutualInfo_def, matrixMutualInfo_def, subsetObsCov]

/-- **Ordering invariance of $f(H_{\mathcal{S}})$** (`main.tex:131-140`): for *any* bijection
`e : m ≃ S` enumerating $\mathcal{S}$, the matrix objective
`matrixMutualInfo K σ (tupleObsMatrix (fun j ↦ (e j : V)))` equals `sensorMutualInfo K σ S`,
confirming that $z(\mathcal{S}) = f(H_{\mathcal{S}})$ depends only on the subset $\mathcal{S}$ and
not on the ordering of its sensors. -/
theorem sensorMutualInfo_eq_matrixMutualInfo_of_equiv {m : Type*} [Fintype m] [DecidableEq m]
    (K : Matrix V V ℝ) (σ : ℝ) (S : Finset V) (e : m ≃ S) :
    sensorMutualInfo K σ S = matrixMutualInfo K σ (tupleObsMatrix fun j ↦ (e j : V)) := by
  have hcard : Fintype.card m = S.card := by
    rw [Fintype.card_congr e, Fintype.card_coe]
  have hcov : obsCov K σ (tupleObsMatrix fun j ↦ (e j : V)) =
      (subsetObsCov K σ S).submatrix e e := by
    ext i j
    simp [obsCov_def, subsetObsCov_apply, Matrix.one_apply]
  rw [sensorMutualInfo_def, matrixMutualInfo_def, hcard, hcov, det_submatrix_equiv_self e]

/-- **Theorem 1, Condition (1) for the subset cost function** (`\label{th1}`, `main.tex:87`):
$z(\emptyset) = 0$. -/
@[simp, grind =]
theorem sensorMutualInfo_empty (K : Matrix V V ℝ) (σ : ℝ) :
    sensorMutualInfo K σ ∅ = 0 := by
  rw [sensorMutualInfo_def]
  simp

end SubsetObservationObjective

section FinSubsetMutualInformation

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- `sensorMutualInfo K σ S` also agrees with `matrixMutualInfo K σ (finSubsetObsMatrix S)` on the
`Fin S.card`-indexed observation matrix
$H_{\mathcal{S}} \in \mathcal{H}_{|\mathcal{S}|}(\mathcal{S})$. -/
theorem sensorMutualInfo_eq_matrixMutualInfo_finSubsetObsMatrix
    (K : Matrix V V ℝ) (σ : ℝ) (S : Finset V) :
    sensorMutualInfo K σ S = matrixMutualInfo K σ (finSubsetObsMatrix S) :=
  sensorMutualInfo_eq_matrixMutualInfo_of_equiv K σ S (S.orderIsoOfFin rfl).toEquiv

end FinSubsetMutualInformation

end Papers.arxiv_2409_03541
