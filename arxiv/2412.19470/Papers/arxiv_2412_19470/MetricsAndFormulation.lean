module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Xiaodan Shao,
   Bingli Jiao, Rui Zhang, "Movable Antenna-Aided Near-Field Integrated Sensing and
   Communication", arXiv:2412.19470 (v2), https://arxiv.org/abs/2412.19470, DOI:
   https://doi.org/10.1109/TWC.2025.3584833. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19470.ChannelModel
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Sensing/Communication Performance Metrics and Problem Formulations

This module formalizes Sections II-C and II-D of `arXiv:2412.19470v2` (*Movable Antenna-Aided
Near-Field Integrated Sensing and Communication*), defining the sensing and uplink
interference-plus-noise covariance matrices, the sensing, uplink, and downlink SINR and rate
metrics (9)--(12), the weighted sum-rate (WSR) objectives (13) and (21), and the constraint
families C1--C7 and C3a--C3c of problems (14), (15), (20), and (21), together with positive
definiteness and nonnegativity guarantees under feasible transmit powers and positive AWGN
variances.

## Main declarations

- `Papers.arxiv_2412_19470.scaledUlChannel`, `sensingInterfCov`, `ulInterfCov`: power-scaled UL
  channels $\tilde{\mathbf{f}}_j$ and interference-plus-noise covariances, with
  `posDef_sensingInterfCov` and `posDef_ulInterfCov`.
- `Papers.arxiv_2412_19470.sensingSINR`, `sensingRate`, `ulSINR`, `ulRate`, `dlSINR`,
  `dlSINRMat`, `dlRate`, `dlRateMat`: SINR and rate metrics (9)--(12).
- `Papers.arxiv_2412_19470.weightedSumRate`, `weightedSumRateMat`, `jointWSR`: WSR objectives
  (13) and (14).
- `Papers.arxiv_2412_19470.IsSimplexWeightTriplet`, `IsUnitNormFamily`,
  `IsFeasibleDLBeamforming`, `IsFeasibleDLCovariance`, `IsRankOneFamily`, `IsFeasibleULPower`,
  `IsFeasiblePositionArray`, `IsFeasibleInner`, `IsFeasibleJoint`: constraints C1--C7 and
  C3a--C3c.

## Source correspondence

- Section II-C, `MA_ISAC.tex:116-135`, equations (9)--(12): sensing, UL, and DL SINRs and rates.
- Section II-D, `MA_ISAC.tex:136-152`, equations (13)--(14):
  WSR objective and constraints C1--C7.
- Section III-A, `MA_ISAC.tex:156-200`, equations (15), (20), (21): inner-layer and
  matrix-lifted constraints C3a--C3c.

## Formalization Notes

None in Sections II-C and II-D (covariance positive semidefiniteness $\mathbf{S}_l \succeq
\mathbf{0}$ from $\mathbf{S}_l = \mathbb{E}\{\mathbf{s}_l \mathbf{s}_l^H\}$ at `MA_ISAC.tex:105` is
included explicitly in `IsFeasibleDLBeamforming` and `IsFeasibleDLCovariance`).
-/

public section

namespace Papers.arxiv_2412_19470

open Matrix Complex BigOperators
open scoped ComplexOrder ComplexInnerProductSpace

noncomputable section

/-! ### Interference-Plus-Noise Covariance Matrices -/

/-- Power-scaled uplink channel vector
$\tilde{\mathbf{f}}_j = \sqrt{p_j}\,\mathbf{f}_j \in \mathbb{C}^M$. -/
def scaledUlChannel {M J : ℕ} (p : Fin J → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (j : Fin J) : EuclideanSpace ℂ (Fin M) :=
  (Real.sqrt (p j) : ℂ) • f j

@[simp]
theorem scaledUlChannel_def {M J : ℕ} (p : Fin J → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (j : Fin J) :
    scaledUlChannel p f j = (Real.sqrt (p j) : ℂ) • f j := by
  rfl

theorem outerProd_scaledUlChannel_self {M J : ℕ} {p : Fin J → ℝ} (j : Fin J) (hp : 0 ≤ p j)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) :
    outerProd (scaledUlChannel p f j) (scaledUlChannel p f j) =
      (p j : ℂ) • outerProd (f j) (f j) := by
  rw [scaledUlChannel_def, outerProd_smul_left, outerProd_smul_right, smul_smul]
  congr 1
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt hp]

/-- Sensing interference-plus-noise covariance matrix
$\sum_{j \in \mathcal{J}} p_j \mathbf{f}_j \mathbf{f}_j^H + \mathbf{A}_l \mathbf{R} \mathbf{A}_l^H +
\sigma_{\mathrm{BS}}^2 \mathbf{I}_M$ for sensing target $l$. -/
def sensingInterfCov {N M J L : ℕ} (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (p : Fin J → ℝ) (sigmaBS_sq : ℝ) (l : Fin L) :
    Matrix (Fin M) (Fin M) ℂ :=
  (∑ j, (p j : ℂ) • outerProd (f j) (f j)) +
    sensingInterfChannel G H_SI l * R * (sensingInterfChannel G H_SI l)ᴴ +
    (sigmaBS_sq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)

theorem sensingInterfCov_def {N M J L : ℕ} (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (p : Fin J → ℝ) (sigmaBS_sq : ℝ) (l : Fin L) :
    sensingInterfCov f G H_SI R p sigmaBS_sq l =
      (∑ j, (p j : ℂ) • outerProd (f j) (f j)) +
        sensingInterfChannel G H_SI l * R * (sensingInterfChannel G H_SI l)ᴴ +
        (sigmaBS_sq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  rfl

/-- Uplink interference-plus-noise covariance matrix
$\sum_{i \in \mathcal{J} \setminus \{j\}} p_i \mathbf{f}_i \mathbf{f}_i^H +
\mathbf{A} \mathbf{R} \mathbf{A}^H + \sigma_{\mathrm{BS}}^2 \mathbf{I}_M$ for uplink user $j$. -/
def ulInterfCov {N M J L : ℕ} (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (p : Fin J → ℝ) (sigmaBS_sq : ℝ) (j : Fin J) :
    Matrix (Fin M) (Fin M) ℂ :=
  (∑ i ∈ Finset.univ.erase j, (p i : ℂ) • outerProd (f i) (f i)) +
    totalEchoChannel G H_SI * R * (totalEchoChannel G H_SI)ᴴ +
    (sigmaBS_sq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)

theorem ulInterfCov_def {N M J L : ℕ} (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (p : Fin J → ℝ) (sigmaBS_sq : ℝ) (j : Fin J) :
    ulInterfCov f G H_SI R p sigmaBS_sq j =
      (∑ i ∈ Finset.univ.erase j, (p i : ℂ) • outerProd (f i) (f i)) +
        totalEchoChannel G H_SI * R * (totalEchoChannel G H_SI)ᴴ +
        (sigmaBS_sq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  rfl

private lemma posSemidef_finset_sum' {m ι : Type*} (s : Finset ι)
    (A : ι → Matrix m m ℂ) (hA : ∀ i ∈ s, (A i).PosSemidef) :
    (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hA i (Finset.mem_insert_of_mem hi))

private lemma posSemidef_real_smul {m : Type*} {A : Matrix m m ℂ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : ((c : ℂ) • A).PosSemidef := by
  have hsmul : ((c : ℂ) • A) = c • A := by
    ext i j
    simp [Complex.real_smul]
  rw [hsmul]
  exact hA.smul hc

private lemma posDef_real_smul_one {m : Type*} [DecidableEq m]
    {c : ℝ} (hc : 0 < c) : ((c : ℂ) • (1 : Matrix m m ℂ)).PosDef := by
  have hsmul : ((c : ℂ) • (1 : Matrix m m ℂ)) = c • (1 : Matrix m m ℂ) := by
    ext i j
    simp [Complex.real_smul]
  rw [hsmul]
  exact Matrix.PosDef.one.smul hc

/-- When $\mathbf{R} \succeq \mathbf{0}$, $p_j \ge 0$, and $\sigma_{\mathrm{BS}}^2 > 0$, the
sensing interference-plus-noise covariance matrix is strictly positive definite. -/
theorem posDef_sensingInterfCov {N M J L : ℕ} (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) {p : Fin J → ℝ}
    (hp : ∀ j, 0 ≤ p j) {sigmaBS_sq : ℝ} (hsigma : 0 < sigmaBS_sq) (l : Fin L) :
    (sensingInterfCov f G H_SI R p sigmaBS_sq l).PosDef := by
  have h1 : (∑ j, (p j : ℂ) • outerProd (f j) (f j)).PosSemidef :=
    posSemidef_finset_sum' Finset.univ _ fun j _ =>
      posSemidef_real_smul (posSemidef_outerProd_self (f j)) (hp j)
  have h2 : (sensingInterfChannel G H_SI l * R * (sensingInterfChannel G H_SI l)ᴴ).PosSemidef :=
    hR.mul_mul_conjTranspose_same _
  exact PosDef.posSemidef_add (h1.add h2) (posDef_real_smul_one hsigma)

/-- When $\mathbf{R} \succeq \mathbf{0}$, $p_i \ge 0$, and $\sigma_{\mathrm{BS}}^2 > 0$, the
uplink interference-plus-noise covariance matrix is strictly positive definite. -/
theorem posDef_ulInterfCov {N M J L : ℕ} (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) {p : Fin J → ℝ}
    (hp : ∀ i, 0 ≤ p i) {sigmaBS_sq : ℝ} (hsigma : 0 < sigmaBS_sq) (j : Fin J) :
    (ulInterfCov f G H_SI R p sigmaBS_sq j).PosDef := by
  have h1 : (∑ i ∈ Finset.univ.erase j, (p i : ℂ) • outerProd (f i) (f i)).PosSemidef :=
    posSemidef_finset_sum' (Finset.univ.erase j) _ fun i _ =>
      posSemidef_real_smul (posSemidef_outerProd_self (f i)) (hp i)
  have h2 : (totalEchoChannel G H_SI * R * (totalEchoChannel G H_SI)ᴴ).PosSemidef :=
    hR.mul_mul_conjTranspose_same _
  exact PosDef.posSemidef_add (h1.add h2) (posDef_real_smul_one hsigma)

/-! ### Sensing and Communication Performance Metrics (Section II-C & II-D) -/

/-- Sensing output SINR $\gamma_{\mathrm{S}_l}$ for target $l$ under BS receive beamformer
$\mathbf{u}_l$. -/
def sensingSINR {N M J L : ℕ} (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (p : Fin J → ℝ) (sigmaBS_sq : ℝ) (l : Fin L)
    (u_l : EuclideanSpace ℂ (Fin M)) : ℝ :=
  quadForm (G l * R * (G l)ᴴ) u_l / quadForm (sensingInterfCov f G H_SI R p sigmaBS_sq l) u_l

theorem sensingSINR_def {N M J L : ℕ} (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (p : Fin J → ℝ) (sigmaBS_sq : ℝ) (l : Fin L)
    (u_l : EuclideanSpace ℂ (Fin M)) :
    sensingSINR f G H_SI R p sigmaBS_sq l u_l =
      quadForm (G l * R * (G l)ᴴ) u_l /
        quadForm (sensingInterfCov f G H_SI R p sigmaBS_sq l) u_l := by
  rfl

/-- Sensing mutual-information rate $R_{\mathrm{S}_l} = \log_2(1 + \gamma_{\mathrm{S}_l})$ for
target $l$. -/
def sensingRate {N M J L : ℕ} (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (p : Fin J → ℝ) (sigmaBS_sq : ℝ) (l : Fin L)
    (u_l : EuclideanSpace ℂ (Fin M)) : ℝ :=
  Real.logb 2 (1 + sensingSINR f G H_SI R p sigmaBS_sq l u_l)

theorem sensingRate_def {N M J L : ℕ} (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (p : Fin J → ℝ) (sigmaBS_sq : ℝ) (l : Fin L)
    (u_l : EuclideanSpace ℂ (Fin M)) :
    sensingRate f G H_SI R p sigmaBS_sq l u_l =
      Real.logb 2 (1 + sensingSINR f G H_SI R p sigmaBS_sq l u_l) := by
  rfl

/-- Uplink receive SINR $\gamma_{\mathrm{U}_j}$ of uplink user $j$ under BS receive beamformer
$\mathbf{b}_j$. -/
def ulSINR {N M J L : ℕ} (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (p : Fin J → ℝ) (sigmaBS_sq : ℝ) (j : Fin J)
    (b_j : EuclideanSpace ℂ (Fin M)) : ℝ :=
  (p j * quadForm (outerProd (f j) (f j)) b_j) /
    quadForm (ulInterfCov f G H_SI R p sigmaBS_sq j) b_j

theorem ulSINR_def {N M J L : ℕ} (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (p : Fin J → ℝ) (sigmaBS_sq : ℝ) (j : Fin J)
    (b_j : EuclideanSpace ℂ (Fin M)) :
    ulSINR f G H_SI R p sigmaBS_sq j b_j =
      (p j * quadForm (outerProd (f j) (f j)) b_j) /
        quadForm (ulInterfCov f G H_SI R p sigmaBS_sq j) b_j := by
  rfl

/-- Uplink communication rate $R_{\mathrm{U}_j} = \log_2(1 + \gamma_{\mathrm{U}_j})$ of user
$j$. -/
def ulRate {N M J L : ℕ} (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (p : Fin J → ℝ) (sigmaBS_sq : ℝ) (j : Fin J)
    (b_j : EuclideanSpace ℂ (Fin M)) : ℝ :=
  Real.logb 2 (1 + ulSINR f G H_SI R p sigmaBS_sq j b_j)

theorem ulRate_def {N M J L : ℕ} (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (p : Fin J → ℝ) (sigmaBS_sq : ℝ) (j : Fin J)
    (b_j : EuclideanSpace ℂ (Fin M)) :
    ulRate f G H_SI R p sigmaBS_sq j b_j =
      Real.logb 2 (1 + ulSINR f G H_SI R p sigmaBS_sq j b_j) := by
  rfl

/-- Downlink SINR $\gamma_{\mathrm{D}_k}$ of downlink user $k$ in transmit beamforming form. -/
def dlSINR {N K L : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (k : Fin K) : ℝ :=
  ‖inner ℂ (h k) (w k)‖ ^ 2 /
    ((∑ i ∈ Finset.univ.erase k, ‖inner ℂ (h k) (w i)‖ ^ 2) +
      (∑ l, quadForm (S l) (h k)) + sigmaD_sq k)

theorem dlSINR_def {N K L : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (k : Fin K) :
    dlSINR h S w sigmaD_sq k =
      ‖inner ℂ (h k) (w k)‖ ^ 2 /
        ((∑ i ∈ Finset.univ.erase k, ‖inner ℂ (h k) (w i)‖ ^ 2) +
          (∑ l, quadForm (S l) (h k)) + sigmaD_sq k) := by
  rfl

/-- Matrix-lifted downlink SINR $\gamma_{\mathrm{D}_k}$ expressed in terms of lifted covariance
matrices $\mathbf{W}_k \in \mathbb{C}^{N \times N}$. -/
def dlSINRMat {N K L : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (sigmaD_sq : Fin K → ℝ) (k : Fin K) : ℝ :=
  quadForm (W k) (h k) /
    ((∑ i ∈ Finset.univ.erase k, quadForm (W i) (h k)) + (∑ l, quadForm (S l) (h k)) + sigmaD_sq k)

theorem dlSINRMat_def {N K L : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (sigmaD_sq : Fin K → ℝ) (k : Fin K) :
    dlSINRMat h S W sigmaD_sq k =
      quadForm (W k) (h k) /
        ((∑ i ∈ Finset.univ.erase k, quadForm (W i) (h k)) +
          (∑ l, quadForm (S l) (h k)) + sigmaD_sq k) := by
  rfl

@[simp]
theorem dlSINRMat_outerProd {N K L : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (k : Fin K) :
    dlSINRMat h S (fun i => outerProd (w i) (w i)) sigmaD_sq k = dlSINR h S w sigmaD_sq k := by
  rw [dlSINRMat_def, dlSINR_def]
  simp only [quadForm_outerProd_self, norm_inner_symm (w _) (h k)]

/-- Downlink communication rate $R_{\mathrm{D}_k} = \log_2(1 + \gamma_{\mathrm{D}_k})$ of user
$k$. -/
def dlRate {N K L : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + dlSINR h S w sigmaD_sq k)

theorem dlRate_def {N K L : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (k : Fin K) :
    dlRate h S w sigmaD_sq k = Real.logb 2 (1 + dlSINR h S w sigmaD_sq k) := by
  rfl

/-- Matrix-lifted downlink communication rate $R_{\mathrm{D}_k}$ for $\mathbf{W}_k$. -/
def dlRateMat {N K L : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (sigmaD_sq : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + dlSINRMat h S W sigmaD_sq k)

theorem dlRateMat_def {N K L : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (sigmaD_sq : Fin K → ℝ) (k : Fin K) :
    dlRateMat h S W sigmaD_sq k = Real.logb 2 (1 + dlSINRMat h S W sigmaD_sq k) := by
  rfl

@[simp]
theorem dlRateMat_outerProd {N K L : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (k : Fin K) :
    dlRateMat h S (fun i => outerProd (w i) (w i)) sigmaD_sq k = dlRate h S w sigmaD_sq k := by
  simp [dlRateMat_def, dlRate_def]

/-- Weighted sum of sensing and communication rates (WSR) for fixed channels. -/
def weightedSumRate {N M K J L : ℕ}
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (p : Fin J → ℝ) : ℝ :=
  (∑ l, wS l * sensingRate f G H_SI (txCovariance S w) p sigmaBS_sq l (u l)) +
    (∑ j, wU j * ulRate f G H_SI (txCovariance S w) p sigmaBS_sq j (b j)) +
    (∑ k, wD k * dlRate h S w sigmaD_sq k)

theorem weightedSumRate_def {N M K J L : ℕ}
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (p : Fin J → ℝ) :
    weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b S w p =
      (∑ l, wS l * sensingRate f G H_SI (txCovariance S w) p sigmaBS_sq l (u l)) +
        (∑ j, wU j * ulRate f G H_SI (txCovariance S w) p sigmaBS_sq j (b j)) +
        (∑ k, wD k * dlRate h S w sigmaD_sq k) := by
  rfl

/-- Matrix-lifted WSR objective expressed over lifted downlink covariance matrices
$\mathbf{W}_k \in \mathbb{C}^{N \times N}$. -/
def weightedSumRateMat {N M K J L : ℕ}
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (p : Fin J → ℝ) : ℝ :=
  (∑ l, wS l * sensingRate f G H_SI (txCovarianceMat S W) p sigmaBS_sq l (u l)) +
    (∑ j, wU j * ulRate f G H_SI (txCovarianceMat S W) p sigmaBS_sq j (b j)) +
    (∑ k, wD k * dlRateMat h S W sigmaD_sq k)

theorem weightedSumRateMat_def {N M K J L : ℕ}
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (p : Fin J → ℝ) :
    weightedSumRateMat wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b S W p =
      (∑ l, wS l * sensingRate f G H_SI (txCovarianceMat S W) p sigmaBS_sq l (u l)) +
        (∑ j, wU j * ulRate f G H_SI (txCovarianceMat S W) p sigmaBS_sq j (b j)) +
        (∑ k, wD k * dlRateMat h S W sigmaD_sq k) := by
  rfl

@[simp]
theorem weightedSumRateMat_outerProd {N M K J L : ℕ}
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (p : Fin J → ℝ) :
    weightedSumRateMat wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b S
        (fun k => outerProd (w k) (w k)) p =
      weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b S w p := by
  simp [weightedSumRateMat_def, weightedSumRate_def]

/-- Joint WSR objective as a function of receive beamformers, sensing covariances, downlink
beamformers, uplink powers, and transmit/receive MA positions $(\mathbf{t}, \mathbf{r})$ under
the USW near-field channel model. -/
def jointWSR {N M K J L : ℕ}
    (lam rhoSI : ℝ) (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
    (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (p : Fin J → ℝ)
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (r : Fin M → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  weightedSumRate wS wU wD
    (fun j => ulChannel lam (rhoU j) (qU j) r)
    (fun k => dlChannel lam (rhoD k) (qD k) t)
    (fun l => sensingChannel lam (rhoS l) (qS l) t r)
    (siChannel lam rhoSI t r)
    sigmaBS_sq sigmaD_sq u b S w p

theorem jointWSR_def {N M K J L : ℕ}
    (lam rhoSI : ℝ) (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
    (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (p : Fin J → ℝ)
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (r : Fin M → EuclideanSpace ℝ (Fin 3)) :
    jointWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq u b S w p t r =
      weightedSumRate wS wU wD
        (fun j => ulChannel lam (rhoU j) (qU j) r)
        (fun k => dlChannel lam (rhoD k) (qD k) t)
        (fun l => sensingChannel lam (rhoS l) (qS l) t r)
        (siChannel lam rhoSI t r)
        sigmaBS_sq sigmaD_sq u b S w p := by
  rfl

/-! ### Constraints C1--C7, C3a--C3c, and Simplex Rate Weights (Section II-D & III-A2) -/

/-- Simplex rate-weight condition $\varpi_{\mathrm{S}_l}, \varpi_{\mathrm{U}_j},
\varpi_{\mathrm{D}_k} \ge 0$ and $\sum \varpi_{\mathrm{S}_l} + \sum \varpi_{\mathrm{U}_j} +
\sum \varpi_{\mathrm{D}_k} = 1$. -/
def IsSimplexWeightTriplet {L J K : ℕ} (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ) :
    Prop :=
  (∀ l, 0 ≤ wS l) ∧ (∀ j, 0 ≤ wU j) ∧ (∀ k, 0 ≤ wD k) ∧
    (∑ l, wS l) + (∑ j, wU j) + (∑ k, wD k) = 1

@[simp]
theorem isSimplexWeightTriplet_iff {L J K : ℕ}
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ) :
    IsSimplexWeightTriplet wS wU wD ↔
      (∀ l, 0 ≤ wS l) ∧ (∀ j, 0 ≤ wU j) ∧ (∀ k, 0 ≤ wD k) ∧
        (∑ l, wS l) + (∑ j, wU j) + (∑ k, wD k) = 1 := by
  rfl

/-- Unit Euclidean norm constraint $\|\mathbf{v}_i\|_2^2 = 1$ for receive beamformer families
(constraints C1 and C2). -/
def IsUnitNormFamily {m ι : Type*} [Fintype m] (v : ι → EuclideanSpace ℂ m) : Prop :=
  ∀ i, ‖v i‖ ^ 2 = 1

@[simp]
theorem isUnitNormFamily_iff {m ι : Type*} [Fintype m] (v : ι → EuclideanSpace ℂ m) :
    IsUnitNormFamily v ↔ ∀ i, ‖v i‖ ^ 2 = 1 := by
  rfl

theorem IsUnitNormFamily.ne_zero {m ι : Type*} [Fintype m] {v : ι → EuclideanSpace ℂ m}
    (hv : IsUnitNormFamily v) (i : ι) : v i ≠ 0 := by
  intro h0
  have h1 := hv i
  rw [h0, norm_zero, zero_pow two_ne_zero] at h1
  norm_num at h1

/-- Downlink transmit power and positive semidefinite sensing covariance constraint C3:
$\mathbf{S}_l \succeq \mathbf{0}$ and $\sum_{l \in \mathcal{L}} \mathrm{Tr}\{\mathbf{S}_l\} +
\sum_{k \in \mathcal{K}} \|\mathbf{w}_k\|_2^2 \le P_{\mathrm{D}}^{\max}$. -/
def IsFeasibleDLBeamforming {N K L : ℕ} (P_D_max : ℝ)
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → EuclideanSpace ℂ (Fin N)) : Prop :=
  (∀ l, (S l).PosSemidef) ∧
    (∑ l, RCLike.re (S l).trace) + (∑ k, ‖w k‖ ^ 2) ≤ P_D_max

@[simp]
theorem isFeasibleDLBeamforming_iff {N K L : ℕ} (P_D_max : ℝ)
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → EuclideanSpace ℂ (Fin N)) :
    IsFeasibleDLBeamforming P_D_max S w ↔
      (∀ l, (S l).PosSemidef) ∧
        (∑ l, RCLike.re (S l).trace) + (∑ k, ‖w k‖ ^ 2) ≤ P_D_max := by
  rfl

/-- Semidefinite-relaxed downlink covariance constraints C3a and C3b:
$\mathbf{S}_l \succeq \mathbf{0}$, $\mathbf{W}_k \succeq \mathbf{0}$, and
$\sum_{l \in \mathcal{L}} \mathrm{Tr}\{\mathbf{S}_l\} +
\sum_{k \in \mathcal{K}} \mathrm{Tr}\{\mathbf{W}_k\} \le P_{\mathrm{D}}^{\max}$. -/
def IsFeasibleDLCovariance {N K L : ℕ} (P_D_max : ℝ)
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (∀ l, (S l).PosSemidef) ∧ (∀ k, (W k).PosSemidef) ∧
    (∑ l, RCLike.re (S l).trace) + (∑ k, RCLike.re (W k).trace) ≤ P_D_max

@[simp]
theorem isFeasibleDLCovariance_iff {N K L : ℕ} (P_D_max : ℝ)
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    IsFeasibleDLCovariance P_D_max S W ↔
      (∀ l, (S l).PosSemidef) ∧ (∀ k, (W k).PosSemidef) ∧
        (∑ l, RCLike.re (S l).trace) + (∑ k, RCLike.re (W k).trace) ≤ P_D_max := by
  rfl

/-- Rank-at-most-one constraint C3c: $\mathrm{Rank}\{\mathbf{W}_k\} \le 1$ for all
$k \in \mathcal{K}$. -/
def IsRankOneFamily {N K : ℕ} (W : Fin K → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ k, (W k).rank ≤ 1

@[simp]
theorem isRankOneFamily_iff {N K : ℕ} (W : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    IsRankOneFamily W ↔ ∀ k, (W k).rank ≤ 1 := by
  rfl

/-- Uplink per-user transmit power constraint C4: $0 \le p_j \le P_{\mathrm{U}}^{\max}$. -/
def IsFeasibleULPower {J : ℕ} (P_U_max : ℝ) (p : Fin J → ℝ) : Prop :=
  ∀ j, 0 ≤ p j ∧ p j ≤ P_U_max

@[simp]
theorem isFeasibleULPower_iff {J : ℕ} (P_U_max : ℝ) (p : Fin J → ℝ) :
    IsFeasibleULPower P_U_max p ↔ ∀ j, 0 ≤ p j ∧ p j ≤ P_U_max := by
  rfl

/-- Moving-region containment and minimum inter-antenna distance constraint for an MA array
(constraints C5+C6 for transmit MAs and C5+C7 for receive MAs). -/
def IsFeasiblePositionArray {N : ℕ} (C_reg : Set (EuclideanSpace ℝ (Fin 3))) (D : ℝ)
    (pos : Fin N → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ a, pos a ∈ C_reg) ∧ Pairwise fun a a' => D ≤ ‖pos a - pos a'‖

@[simp]
theorem isFeasiblePositionArray_iff {N : ℕ} (C_reg : Set (EuclideanSpace ℝ (Fin 3))) (D : ℝ)
    (pos : Fin N → EuclideanSpace ℝ (Fin 3)) :
    IsFeasiblePositionArray C_reg D pos ↔
      (∀ a, pos a ∈ C_reg) ∧ Pairwise fun a a' => D ≤ ‖pos a - pos a'‖ := by
  rfl

/-- Inner-layer feasibility predicate C1--C4 over receive beamformers, sensing covariances,
downlink beamformers, and uplink powers. -/
def IsFeasibleInner {N M K J L : ℕ} (P_D_max P_U_max : ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (p : Fin J → ℝ) : Prop :=
  IsUnitNormFamily u ∧ IsUnitNormFamily b ∧
    IsFeasibleDLBeamforming P_D_max S w ∧ IsFeasibleULPower P_U_max p

@[simp]
theorem isFeasibleInner_iff {N M K J L : ℕ} (P_D_max P_U_max : ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (p : Fin J → ℝ) :
    IsFeasibleInner P_D_max P_U_max u b S w p ↔
      IsUnitNormFamily u ∧ IsUnitNormFamily b ∧
        IsFeasibleDLBeamforming P_D_max S w ∧ IsFeasibleULPower P_U_max p := by
  rfl

/-- Full joint feasibility predicate C1--C7 over receive beamformers, sensing covariances,
downlink beamformers, uplink powers, and transmit/receive MA position arrays. -/
def IsFeasibleJoint {N M K J L : ℕ}
    (C_t C_r : Set (EuclideanSpace ℝ (Fin 3))) (D P_D_max P_U_max : ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (p : Fin J → ℝ)
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (r : Fin M → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsFeasibleInner P_D_max P_U_max u b S w p ∧
    IsFeasiblePositionArray C_t D t ∧ IsFeasiblePositionArray C_r D r

@[simp]
theorem isFeasibleJoint_iff {N M K J L : ℕ}
    (C_t C_r : Set (EuclideanSpace ℝ (Fin 3))) (D P_D_max P_U_max : ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (p : Fin J → ℝ)
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (r : Fin M → EuclideanSpace ℝ (Fin 3)) :
    IsFeasibleJoint C_t C_r D P_D_max P_U_max u b S w p t r ↔
      IsFeasibleInner P_D_max P_U_max u b S w p ∧
        IsFeasiblePositionArray C_t D t ∧ IsFeasiblePositionArray C_r D r := by
  rfl

/-! ### Nonnegativity of SINRs under Feasible Resources -/

theorem sensingSINR_nonneg {N M J L : ℕ} (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) {p : Fin J → ℝ}
    (hp : ∀ j, 0 ≤ p j) {sigmaBS_sq : ℝ} (hsigma : 0 ≤ sigmaBS_sq) (l : Fin L)
    (u_l : EuclideanSpace ℂ (Fin M)) :
    0 ≤ sensingSINR f G H_SI R p sigmaBS_sq l u_l := by
  rw [sensingSINR_def]
  refine div_nonneg (quadForm_nonneg_of_posSemidef (hR.mul_mul_conjTranspose_same _) u_l) ?_
  have h1 : (∑ j, (p j : ℂ) • outerProd (f j) (f j)).PosSemidef :=
    posSemidef_finset_sum' Finset.univ _ fun j _ =>
      posSemidef_real_smul (posSemidef_outerProd_self (f j)) (hp j)
  have h2 : (sensingInterfChannel G H_SI l * R * (sensingInterfChannel G H_SI l)ᴴ).PosSemidef :=
    hR.mul_mul_conjTranspose_same _
  have h3 : ((sigmaBS_sq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef :=
    posSemidef_real_smul PosSemidef.one hsigma
  exact quadForm_nonneg_of_posSemidef ((h1.add h2).add h3) u_l

theorem ulSINR_nonneg {N M J L : ℕ} (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) {p : Fin J → ℝ}
    (hp : ∀ i, 0 ≤ p i) {sigmaBS_sq : ℝ} (hsigma : 0 ≤ sigmaBS_sq) (j : Fin J)
    (b_j : EuclideanSpace ℂ (Fin M)) :
    0 ≤ ulSINR f G H_SI R p sigmaBS_sq j b_j := by
  rw [ulSINR_def]
  refine div_nonneg (mul_nonneg (hp j)
    (quadForm_nonneg_of_posSemidef (posSemidef_outerProd_self (f j)) b_j)) ?_
  have h1 : (∑ i ∈ Finset.univ.erase j, (p i : ℂ) • outerProd (f i) (f i)).PosSemidef :=
    posSemidef_finset_sum' (Finset.univ.erase j) _ fun i _ =>
      posSemidef_real_smul (posSemidef_outerProd_self (f i)) (hp i)
  have h2 : (totalEchoChannel G H_SI * R * (totalEchoChannel G H_SI)ᴴ).PosSemidef :=
    hR.mul_mul_conjTranspose_same _
  have h3 : ((sigmaBS_sq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef :=
    posSemidef_real_smul PosSemidef.one hsigma
  exact quadForm_nonneg_of_posSemidef ((h1.add h2).add h3) b_j

theorem dlSINRMat_nonneg {N K L : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    {S : Fin L → Matrix (Fin N) (Fin N) ℂ} (hS : ∀ l, (S l).PosSemidef)
    {W : Fin K → Matrix (Fin N) (Fin N) ℂ} (hW : ∀ i, (W i).PosSemidef)
    {sigmaD_sq : Fin K → ℝ} (hsigma : ∀ i, 0 ≤ sigmaD_sq i) (k : Fin K) :
    0 ≤ dlSINRMat h S W sigmaD_sq k := by
  rw [dlSINRMat_def]
  refine div_nonneg (quadForm_nonneg_of_posSemidef (hW k) (h k)) ?_
  have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase k, quadForm (W i) (h k) :=
    Finset.sum_nonneg fun i _ => quadForm_nonneg_of_posSemidef (hW i) (h k)
  have h2 : 0 ≤ ∑ l, quadForm (S l) (h k) :=
    Finset.sum_nonneg fun l _ => quadForm_nonneg_of_posSemidef (hS l) (h k)
  linarith [hsigma k]

theorem dlSINR_nonneg {N K L : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    {S : Fin L → Matrix (Fin N) (Fin N) ℂ} (hS : ∀ l, (S l).PosSemidef)
    (w : Fin K → EuclideanSpace ℂ (Fin N))
    {sigmaD_sq : Fin K → ℝ} (hsigma : ∀ i, 0 ≤ sigmaD_sq i) (k : Fin K) :
    0 ≤ dlSINR h S w sigmaD_sq k := by
  rw [← dlSINRMat_outerProd]
  exact dlSINRMat_nonneg h hS (fun i => posSemidef_outerProd_self (w i)) hsigma k

end

end Papers.arxiv_2412_19470
