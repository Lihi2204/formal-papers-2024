module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Symeon Chatzinotas, Dimitra I. Kaklamani, Iakovos S. Venieris, "Achievable Rate
   Optimization for Large Stacked Intelligent Metasurfaces Based on Statistical CSI",
   arXiv:2405.18920 (v1), https://arxiv.org/abs/2405.18920v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# System Model for Large Stacked Intelligent Metasurfaces (SIM)

This module formalizes Section II and the geometric channel parameters of
Section V of `arXiv:2405.18920v1`:

1. **Meta-atom phase shifts and diagonal layer matrices**:
   - Unit-modulus complex phase shift $\phi_n^l = e^{j \theta_n^l}$ (`phaseCoeff`) with
     $\theta_n^l \in [0, 2\pi)$ and diagonal layer transfer matrix
     $\mathbf{\Phi}_l = \mathrm{diag}(\boldsymbol{\phi}^l) \in \mathbb{C}^{N \times N}$
     (`layerPhaseMatrix`).
   - Unit-modulus constraints `IsUnitModulusVec` and `IsUnitModulusSIM`, together with unitarity
     of $\mathbf{\Phi}_l$.
2. **Inter-layer Rayleigh-Sommerfeld diffraction matrix**:
   - Entrywise transmission coefficient $w_{n,\tilde{n}}^l$ (`interLayerCoeff`, Eq. (1)) and
     matrix $\mathbf{W}^l \in \mathbb{C}^{N \times N}$ (`interLayerMatrix`).
3. **Multi-layer SIM wave-domain transfer matrix and layer factorization**:
   - Total SIM matrix $\mathbf{G} = \mathbf{\Phi}_L \mathbf{W}^L \cdots \mathbf{\Phi}_2
     \mathbf{W}^2 \mathbf{\Phi}_1$ (`simMatrix`, Eq. (2)).
   - Left and right partial product matrices $\mathbf{A}_l$ (`simUpperMatrix`) and $\mathbf{C}_l$
     (`simLowerMatrix`) from Proposition 2 and Appendix A, together with the exact decomposition
     $\mathbf{G} = \mathbf{A}_l \mathbf{\Phi}_l \mathbf{C}_l$
     (`simMatrix_eq_upper_mul_phase_mul_lower`) and single-layer update invariance.
4. **Correlated Rician fading channel and meta-atom grid coordinates**:
   - Rician fading channel vector $\mathbf{h}_k$ (`ricianChannel`, Eq. (3)).
   - Meta-atom 3D coordinates $\mathbf{u}_n$ (`metaAtomPosition`, Eq. (4)).
     (The normalized-sinc spatial correlation matrix $\mathbf{R}_{\mathrm{SIM}}$ and its positive
     semidefiniteness are formalized in `SpatialCorrelation.lean`.)
5. **Section V geometric propagation formulas**:
   - In-plane and inter-layer distances $d_{n,\tilde{n}}$ and $d_{n,\tilde{n}}^l$
     (`inPlaneMetaAtomDist`, `interLayerMetaAtomDist`, Eq. (29)), cosine angle factor
     $\cos x_{n,\tilde{n}}^l = d_{\mathrm{SIM}} / d_{n,\tilde{n}}^l$ (`interLayerCosAngle`),
     first-layer antenna-to-meta-atom distance $d_{\tilde{n},m}^1$ (`firstLayerAntennaDist`,
     Eq. (30)), and path-loss law $\tilde{\beta}_k = C_0 (d_k / \hat{d})^{-\alpha}$
     (`pathLossGain`, Eq. (31)).

## Main declarations

- `Papers.arxiv_2405_18920.phaseCoeff`
- `Papers.arxiv_2405_18920.IsUnitModulusVec`
- `Papers.arxiv_2405_18920.IsUnitModulusSIM`
- `Papers.arxiv_2405_18920.layerPhaseMatrix`
- `Papers.arxiv_2405_18920.interLayerCoeff`
- `Papers.arxiv_2405_18920.interLayerMatrix`
- `Papers.arxiv_2405_18920.simMatrix`
- `Papers.arxiv_2405_18920.simUpperMatrix`
- `Papers.arxiv_2405_18920.simLowerMatrix`
- `Papers.arxiv_2405_18920.simMatrix_eq_upper_mul_phase_mul_lower`
- `Papers.arxiv_2405_18920.vecNormSq_simMatrix_mulVec_le`
- `Papers.arxiv_2405_18920.ricianChannel`
- `Papers.arxiv_2405_18920.metaAtomPosition`
- `Papers.arxiv_2405_18920.inPlaneMetaAtomDist`
- `Papers.arxiv_2405_18920.interLayerMetaAtomDist`
- `Papers.arxiv_2405_18920.firstLayerAntennaDist`
- `Papers.arxiv_2405_18920.pathLossGain`

## Source correspondence

- `LargeSIMRateDouble.tex:110` — $\phi_n^l = e^{j\theta_n^l}$,
  $\mathbf{\Phi}_l = \mathrm{diag}(\boldsymbol{\phi}^l)$
- `LargeSIMRateDouble.tex:112` — Eq. (1), $w_{n,\tilde{n}}^l$
- `LargeSIMRateDouble.tex:116` — Eq. (2),
  $\mathbf{G} = \mathbf{\Phi}_L \mathbf{W}^L \cdots \mathbf{\Phi}_2 \mathbf{W}^2 \mathbf{\Phi}_1$
- `LargeSIMRateDouble.tex:146` — Eq. (3), Rician channel $\mathbf{h}_k$
- `LargeSIMRateDouble.tex:152` — meta-atom coordinates $\mathbf{u}_n$
- `LargeSIMRateDouble.tex:282,416` — partial products $\mathbf{A}_l$ and $\mathbf{C}_l$ with
  $\mathbf{G} = \mathbf{A}_l \mathbf{\Phi}_l \mathbf{C}_l$
- `LargeSIMRateDouble.tex:351-365` — Eqs. (29)–(31), distances and path loss

## Formalization Notes

None in Section II or Section V.
-/

@[expose] public section

namespace Papers.arxiv_2405_18920

open Matrix Complex
open scoped Matrix ComplexOrder

/-! ### 1. Meta-Atom Phase Shifts and Diagonal Layer Matrices -/

/-- Complex phase-shift coefficient $\phi_n^l = e^{j \theta_n^l}$ for phase angle
$\theta \in \mathbb{R}$ (`LargeSIMRateDouble.tex:110`). -/
noncomputable def phaseCoeff (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I)

theorem phaseCoeff_def (θ : ℝ) :
    phaseCoeff θ = Complex.exp ((θ : ℂ) * Complex.I) := rfl

@[simp]
theorem phaseCoeff_zero : phaseCoeff 0 = 1 := by
  simp [phaseCoeff]

@[simp]
theorem norm_phaseCoeff (θ : ℝ) : ‖phaseCoeff θ‖ = 1 := by
  simp [phaseCoeff]

@[simp]
theorem phaseCoeff_ne_zero (θ : ℝ) : phaseCoeff θ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_phaseCoeff]
  exact one_ne_zero

@[simp]
theorem star_phaseCoeff (θ : ℝ) : star (phaseCoeff θ) = phaseCoeff (-θ) := by
  unfold phaseCoeff
  rw [RCLike.star_def, ← Complex.exp_conj]
  simp

theorem star_mul_self_phaseCoeff (θ : ℝ) : star (phaseCoeff θ) * phaseCoeff θ = 1 := by
  rw [star_phaseCoeff, phaseCoeff, phaseCoeff, ← Complex.exp_add]
  push_cast
  ring_nf
  exact Complex.exp_zero

theorem mul_star_self_phaseCoeff (θ : ℝ) : phaseCoeff θ * star (phaseCoeff θ) = 1 := by
  rw [mul_comm, star_mul_self_phaseCoeff]

/-- Predicate asserting that a complex vector $\boldsymbol{\phi}^l \in \mathbb{C}^N$ satisfies the
unit-modulus constraint $|\phi_n^l| = 1$ for every meta-atom $n \in \mathcal{N}$
(`LargeSIMRateDouble.tex:110,210,233`). -/
def IsUnitModulusVec {N : ℕ} (ϕ : Fin N → ℂ) : Prop :=
  ∀ n : Fin N, ‖ϕ n‖ = 1

@[simp]
theorem isUnitModulusVec_iff {N : ℕ} (ϕ : Fin N → ℂ) :
    IsUnitModulusVec ϕ ↔ ∀ n : Fin N, ‖ϕ n‖ = 1 := Iff.rfl

/-- Any vector of phase coefficients $\phi_n = e^{j \theta_n}$ satisfies the unit-modulus
constraint. -/
theorem isUnitModulusVec_phaseCoeff {N : ℕ} (θ : Fin N → ℝ) :
    IsUnitModulusVec (fun n ↦ phaseCoeff (θ n)) := by
  intro n
  exact norm_phaseCoeff (θ n)

theorem IsUnitModulusVec.star_mul_self {N : ℕ} {ϕ : Fin N → ℂ}
    (hϕ : IsUnitModulusVec ϕ) (n : Fin N) :
    star (ϕ n) * ϕ n = 1 := by
  rw [RCLike.star_def, Complex.conj_mul', hϕ n]
  norm_num

theorem IsUnitModulusVec.mul_star_self {N : ℕ} {ϕ : Fin N → ℂ}
    (hϕ : IsUnitModulusVec ϕ) (n : Fin N) :
    ϕ n * star (ϕ n) = 1 := by
  rw [mul_comm, hϕ.star_mul_self n]

/-- Predicate asserting that an $L$-layer SIM phase configuration
$\boldsymbol{\phi} = (\boldsymbol{\phi}^1, \dots, \boldsymbol{\phi}^L)$ satisfies
$|\phi_n^l| = 1$ for all $l \in \mathcal{L}$ and $n \in \mathcal{N}$
(`LargeSIMRateDouble.tex:210`). -/
def IsUnitModulusSIM {L N : ℕ} (ϕ : Fin L → Fin N → ℂ) : Prop :=
  ∀ l : Fin L, IsUnitModulusVec (ϕ l)

@[simp]
theorem isUnitModulusSIM_iff {L N : ℕ} (ϕ : Fin L → Fin N → ℂ) :
    IsUnitModulusSIM ϕ ↔ ∀ (l : Fin L) (n : Fin N), ‖ϕ l n‖ = 1 := Iff.rfl

theorem isUnitModulusSIM_phaseCoeff {L N : ℕ} (θ : Fin L → Fin N → ℝ) :
    IsUnitModulusSIM (fun l n ↦ phaseCoeff (θ l n)) := by
  intro l n
  exact norm_phaseCoeff (θ l n)

/-- Diagonal transmission matrix $\mathbf{\Phi}_l = \mathrm{diag}(\boldsymbol{\phi}^l) \in
\mathbb{C}^{N \times N}$ of metasurface layer $l$
(`LargeSIMRateDouble.tex:110,208,231`). -/
def layerPhaseMatrix {N : ℕ} (ϕ_l : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal ϕ_l

theorem layerPhaseMatrix_def {N : ℕ} (ϕ_l : Fin N → ℂ) :
    layerPhaseMatrix ϕ_l = Matrix.diagonal ϕ_l := rfl

@[simp]
theorem layerPhaseMatrix_apply_eq {N : ℕ} (ϕ_l : Fin N → ℂ) (n : Fin N) :
    layerPhaseMatrix ϕ_l n n = ϕ_l n :=
  Matrix.diagonal_apply_eq ϕ_l n

@[simp]
theorem layerPhaseMatrix_apply_ne {N : ℕ} (ϕ_l : Fin N → ℂ) {n m : Fin N} (h : n ≠ m) :
    layerPhaseMatrix ϕ_l n m = 0 :=
  Matrix.diagonal_apply_ne ϕ_l h

@[simp]
theorem layerPhaseMatrix_diag {N : ℕ} (ϕ_l : Fin N → ℂ) :
    Matrix.diag (layerPhaseMatrix ϕ_l) = ϕ_l :=
  Matrix.diag_diagonal ϕ_l

@[simp]
theorem layerPhaseMatrix_transpose {N : ℕ} (ϕ_l : Fin N → ℂ) :
    (layerPhaseMatrix ϕ_l)ᵀ = layerPhaseMatrix ϕ_l :=
  Matrix.diagonal_transpose ϕ_l

@[simp]
theorem layerPhaseMatrix_conjTranspose {N : ℕ} (ϕ_l : Fin N → ℂ) :
    (layerPhaseMatrix ϕ_l)ᴴ = layerPhaseMatrix (star ϕ_l) :=
  Matrix.diagonal_conjTranspose ϕ_l

/-- Under the unit-modulus constraint $|\phi_n^l| = 1$, the metasurface layer matrix
$\mathbf{\Phi}_l$ is unitary: $\mathbf{\Phi}_l^{\mathsf{H}} \mathbf{\Phi}_l = \mathbf{I}_N$. -/
theorem layerPhaseMatrix_conjTranspose_mul_self {N : ℕ} {ϕ_l : Fin N → ℂ}
    (hϕ : IsUnitModulusVec ϕ_l) :
    (layerPhaseMatrix ϕ_l)ᴴ * layerPhaseMatrix ϕ_l = 1 := by
  rw [layerPhaseMatrix_conjTranspose, layerPhaseMatrix, layerPhaseMatrix,
    Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext n
  exact hϕ.star_mul_self n

/-- Under the unit-modulus constraint $|\phi_n^l| = 1$,
$\mathbf{\Phi}_l \mathbf{\Phi}_l^{\mathsf{H}} = \mathbf{I}_N$. -/
theorem layerPhaseMatrix_mul_conjTranspose_self {N : ℕ} {ϕ_l : Fin N → ℂ}
    (hϕ : IsUnitModulusVec ϕ_l) :
    layerPhaseMatrix ϕ_l * (layerPhaseMatrix ϕ_l)ᴴ = 1 := by
  rw [layerPhaseMatrix_conjTranspose, layerPhaseMatrix, layerPhaseMatrix,
    Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext n
  exact hϕ.mul_star_self n

/-! ### 2. Inter-Layer Rayleigh-Sommerfeld Propagation Matrix -/

/-- Rayleigh-Sommerfeld diffraction coefficient $w_{n,\tilde{n}}^l$ from meta-atom $\tilde{n}$ on
layer $(l-1)$ to meta-atom $n$ on layer $l$ (`LargeSIMRateDouble.tex:112`):
$$w_{n,\tilde{n}}^l = \frac{A_t \cos x_{n,\tilde{n}}^l}{r_{n,\tilde{n}}^l}
  \left(\frac{1}{2\pi r_{n,\tilde{n}}^l} - j \frac{1}{\lambda}\right)
  e^{j 2\pi r_{n,\tilde{n}}^l / \lambda}.$$ -/
noncomputable def interLayerCoeff (A_t x r lam : ℝ) : ℂ :=
  (((A_t * Real.cos x / r : ℝ) : ℂ) *
    (((1 / (2 * Real.pi * r) : ℝ) : ℂ) - ((1 / lam : ℝ) : ℂ) * Complex.I)) *
    phaseCoeff (2 * Real.pi * r / lam)

theorem interLayerCoeff_def (A_t x r lam : ℝ) :
    interLayerCoeff A_t x r lam =
      (((A_t * Real.cos x / r : ℝ) : ℂ) *
        (((1 / (2 * Real.pi * r) : ℝ) : ℂ) - ((1 / lam : ℝ) : ℂ) * Complex.I)) *
        phaseCoeff (2 * Real.pi * r / lam) := rfl

/-- Squared modulus of the Rayleigh-Sommerfeld inter-layer diffraction entry $w_{n,\tilde{n}}^l$,
leveraging $|e^{j 2\pi r / \lambda}| = 1$. -/
theorem normSq_interLayerCoeff (A_t x r lam : ℝ) :
    Complex.normSq (interLayerCoeff A_t x r lam) =
      (A_t * Real.cos x / r) ^ 2 *
        ((1 / (2 * Real.pi * r)) ^ 2 + (1 / lam) ^ 2) := by
  unfold interLayerCoeff
  have hphase : Complex.normSq (phaseCoeff (2 * Real.pi * r / lam)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_phaseCoeff, one_pow]
  rw [map_mul, hphase, mul_one, map_mul, Complex.normSq_ofReal]
  have hrect :
      Complex.normSq
          (((1 / (2 * Real.pi * r) : ℝ) : ℂ) - ((1 / lam : ℝ) : ℂ) * Complex.I) =
        (1 / (2 * Real.pi * r)) ^ 2 + (1 / lam) ^ 2 := by
    rw [Complex.normSq_apply]
    simp [sq]
  rw [hrect]
  ring

/-- Inter-layer propagation matrix $\mathbf{W}^l \in \mathbb{C}^{N \times N}$ with entries
$w_{n,\tilde{n}}^l$ (`LargeSIMRateDouble.tex:110-114`). -/
noncomputable def interLayerMatrix {N : ℕ} (A_t lam : ℝ)
    (x r : Fin N → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun n n_tilde ↦ interLayerCoeff A_t (x n n_tilde) (r n n_tilde) lam

@[simp]
theorem interLayerMatrix_apply {N : ℕ} (A_t lam : ℝ)
    (x r : Fin N → Fin N → ℝ) (n n_tilde : Fin N) :
    interLayerMatrix A_t lam x r n n_tilde =
      interLayerCoeff A_t (x n n_tilde) (r n n_tilde) lam := rfl

/-! ### 3. Multi-Layer SIM Transfer Matrix and Layer Factorization -/

/-- Auxiliary product of factors $(\mathbf{W}^{m+1} \mathbf{\Phi}_m)$ over the first $k$
interfaces below layer $k$, yielding the lower partial matrix
$\mathbf{C}_l = \mathbf{W}^l \mathbf{\Phi}_{l-1} \mathbf{W}^{l-1} \cdots \mathbf{\Phi}_1$
(`LargeSIMRateDouble.tex:282,416`). -/
def simLowerAux {L N : ℕ} (ϕ : Fin L → Fin N → ℂ)
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    (k : ℕ) → (hk : k < L) → Matrix (Fin N) (Fin N) ℂ
  | 0, _ => 1
  | k + 1, hk =>
      W ⟨k + 1, hk⟩ * layerPhaseMatrix (ϕ ⟨k, Nat.lt_of_succ_lt hk⟩) *
        simLowerAux ϕ W k (Nat.lt_of_succ_lt hk)

/-- Lower partial SIM matrix $\mathbf{C}_l = \mathbf{W}^l \mathbf{\Phi}_{l-1} \mathbf{W}^{l-1}
\cdots \mathbf{\Phi}_1 \in \mathbb{C}^{N \times N}$ up to layer $l \in \mathcal{L}$
(`LargeSIMRateDouble.tex:282,416`), with $\mathbf{C}_1 = \mathbf{I}_N$. -/
def simLowerMatrix {L N : ℕ} (ϕ : Fin L → Fin N → ℂ)
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (l : Fin L) :
    Matrix (Fin N) (Fin N) ℂ :=
  simLowerAux ϕ W l.val l.isLt

@[simp]
theorem simLowerAux_zero {L N : ℕ} (ϕ : Fin L → Fin N → ℂ)
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (h0 : 0 < L) :
    simLowerAux ϕ W 0 h0 = 1 := rfl

@[simp]
theorem simLowerAux_succ {L N : ℕ} (ϕ : Fin L → Fin N → ℂ)
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (k : ℕ) (hk : k + 1 < L) :
    simLowerAux ϕ W (k + 1) hk =
      W ⟨k + 1, hk⟩ * layerPhaseMatrix (ϕ ⟨k, Nat.lt_of_succ_lt hk⟩) *
        simLowerAux ϕ W k (Nat.lt_of_succ_lt hk) := rfl

/-- Auxiliary product of factors $(\mathbf{\Phi}_m \mathbf{W}^m)$ over layers strictly above
$k$, yielding $\mathbf{A}_l = \mathbf{\Phi}_L \mathbf{W}^L \cdots \mathbf{\Phi}_{l+1}
\mathbf{W}^{l+1}$ (`LargeSIMRateDouble.tex:282,416`). -/
def simUpperFrom {L N : ℕ} (ϕ : Fin L → Fin N → ℂ)
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    (k m : ℕ) → (hkm : k + m < L) → Matrix (Fin N) (Fin N) ℂ
  | _, 0, _ => 1
  | k, m + 1, hkm =>
      simUpperFrom ϕ W (k + 1) m (by omega) *
        (layerPhaseMatrix (ϕ ⟨k + 1, by omega⟩) * W ⟨k + 1, by omega⟩)

/-- Upper partial SIM matrix $\mathbf{A}_l = \mathbf{\Phi}_L \mathbf{W}^L \cdots
\mathbf{\Phi}_{l+1} \mathbf{W}^{l+1} \in \mathbb{C}^{N \times N}$ above layer $l \in \mathcal{L}$
(`LargeSIMRateDouble.tex:282,416`), with $\mathbf{A}_L = \mathbf{I}_N$. -/
def simUpperMatrix {L N : ℕ} (ϕ : Fin L → Fin N → ℂ)
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (l : Fin L) :
    Matrix (Fin N) (Fin N) ℂ :=
  simUpperFrom ϕ W l.val (L - 1 - l.val) (by omega)

/-- Total SIM wave-domain transfer matrix
$\mathbf{G} = \mathbf{\Phi}_L \mathbf{W}^L \cdots \mathbf{\Phi}_2 \mathbf{W}^2 \mathbf{\Phi}_1
\in \mathbb{C}^{N \times N}$ (`LargeSIMRateDouble.tex:116`). -/
def simMatrix {L N : ℕ} (ϕ : Fin L → Fin N → ℂ)
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  if hL : 0 < L then
    layerPhaseMatrix (ϕ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) *
      simLowerAux ϕ W (L - 1) (Nat.sub_lt hL Nat.one_pos)
  else
    1

private lemma phase_mul_simLowerAux_congr {L N : ℕ}
    (ϕ : Fin L → Fin N → ℂ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ)
    {k₁ k₂ : ℕ} (h : k₁ = k₂) (hk₁ : k₁ < L) (hk₂ : k₂ < L) :
    layerPhaseMatrix (ϕ ⟨k₁, hk₁⟩) * simLowerAux ϕ W k₁ hk₁ =
      layerPhaseMatrix (ϕ ⟨k₂, hk₂⟩) * simLowerAux ϕ W k₂ hk₂ := by
  subst h
  rfl

private lemma simUpperFrom_mul_phase_mul_lowerAux {L N : ℕ}
    (ϕ : Fin L → Fin N → ℂ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    ∀ (m k : ℕ) (hkm : k + m < L),
      simUpperFrom ϕ W k m hkm * layerPhaseMatrix (ϕ ⟨k, by omega⟩) *
        simLowerAux ϕ W k (by omega) =
      layerPhaseMatrix (ϕ ⟨k + m, hkm⟩) * simLowerAux ϕ W (k + m) hkm
  | 0, k, hkm => by
      simp [simUpperFrom]
  | m + 1, k, hkm => by
      have hkm' : (k + 1) + m < L := by omega
      have ih := simUpperFrom_mul_phase_mul_lowerAux ϕ W m (k + 1) hkm'
      calc
        simUpperFrom ϕ W k (m + 1) hkm * layerPhaseMatrix (ϕ ⟨k, by omega⟩) *
            simLowerAux ϕ W k (by omega)
            = simUpperFrom ϕ W (k + 1) m hkm' *
                layerPhaseMatrix (ϕ ⟨k + 1, by omega⟩) *
                (W ⟨k + 1, by omega⟩ * layerPhaseMatrix (ϕ ⟨k, by omega⟩) *
                  simLowerAux ϕ W k (by omega)) := by
              simp only [simUpperFrom, Matrix.mul_assoc]
        _ = simUpperFrom ϕ W (k + 1) m hkm' *
              layerPhaseMatrix (ϕ ⟨k + 1, by omega⟩) *
              simLowerAux ϕ W (k + 1) (by omega) := rfl
        _ = layerPhaseMatrix (ϕ ⟨(k + 1) + m, hkm'⟩) *
              simLowerAux ϕ W ((k + 1) + m) hkm' := ih
        _ = layerPhaseMatrix (ϕ ⟨k + (m + 1), hkm⟩) *
              simLowerAux ϕ W (k + (m + 1)) hkm :=
              phase_mul_simLowerAux_congr ϕ W (by omega) hkm' hkm

/-- Fundamental layer factorization of the SIM transfer matrix
(`LargeSIMRateDouble.tex:282,416`): for every layer $l \in \mathcal{L}$,
$$\mathbf{G} = \mathbf{A}_l \mathbf{\Phi}_l \mathbf{C}_l,$$
where $\mathbf{A}_l = \mathbf{\Phi}_L \mathbf{W}^L \cdots \mathbf{\Phi}_{l+1} \mathbf{W}^{l+1}$
and $\mathbf{C}_l = \mathbf{W}^l \mathbf{\Phi}_{l-1} \mathbf{W}^{l-1} \cdots \mathbf{\Phi}_1$. -/
theorem simMatrix_eq_upper_mul_phase_mul_lower {L N : ℕ}
    (ϕ : Fin L → Fin N → ℂ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (l : Fin L) :
    simMatrix ϕ W =
      simUpperMatrix ϕ W l * layerPhaseMatrix (ϕ l) * simLowerMatrix ϕ W l := by
  have hL : 0 < L := Nat.zero_lt_of_lt l.isLt
  unfold simMatrix simUpperMatrix simLowerMatrix
  simp only [hL, ↓reduceDIte]
  have hkm : l.val + (L - 1 - l.val) < L := by omega
  have hmain := simUpperFrom_mul_phase_mul_lowerAux ϕ W (L - 1 - l.val) l.val hkm
  rw [hmain]
  exact phase_mul_simLowerAux_congr ϕ W (by omega) (Nat.sub_lt hL Nat.one_pos) hkm

/-- Explicit formula for a 1-layer SIM ($L = 1$): $\mathbf{G} = \mathbf{\Phi}_1$. -/
@[simp]
theorem simMatrix_fin_one {N : ℕ} (ϕ : Fin 1 → Fin N → ℂ)
    (W : Fin 1 → Matrix (Fin N) (Fin N) ℂ) :
    simMatrix ϕ W = layerPhaseMatrix (ϕ 0) := by
  simp [simMatrix]

/-- Explicit formula for a 2-layer SIM ($L = 2$):
$\mathbf{G} = \mathbf{\Phi}_2 \mathbf{W}^2 \mathbf{\Phi}_1$. -/
theorem simMatrix_fin_two {N : ℕ} (ϕ : Fin 2 → Fin N → ℂ)
    (W : Fin 2 → Matrix (Fin N) (Fin N) ℂ) :
    simMatrix ϕ W =
      layerPhaseMatrix (ϕ 1) * W 1 * layerPhaseMatrix (ϕ 0) := by
  simp [simMatrix, simLowerAux, Matrix.mul_assoc]

/-- Explicit formula for a 3-layer SIM ($L = 3$):
$\mathbf{G} = \mathbf{\Phi}_3 \mathbf{W}^3 \mathbf{\Phi}_2 \mathbf{W}^2 \mathbf{\Phi}_1$. -/
theorem simMatrix_fin_three {N : ℕ} (ϕ : Fin 3 → Fin N → ℂ)
    (W : Fin 3 → Matrix (Fin N) (Fin N) ℂ) :
    simMatrix ϕ W =
      layerPhaseMatrix (ϕ 2) * W 2 * layerPhaseMatrix (ϕ 1) * W 1 * layerPhaseMatrix (ϕ 0) := by
  change layerPhaseMatrix (ϕ 2) *
      (W 2 * layerPhaseMatrix (ϕ 1) * (W 1 * layerPhaseMatrix (ϕ 0) * 1)) =
    layerPhaseMatrix (ϕ 2) * W 2 * layerPhaseMatrix (ϕ 1) * W 1 * layerPhaseMatrix (ϕ 0)
  simp only [Matrix.mul_one, Matrix.mul_assoc]

private lemma simLowerAux_update_of_le {L N : ℕ}
    (ϕ : Fin L → Fin N → ℂ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (l : Fin L) (ψ : Fin N → ℂ) :
    ∀ (k : ℕ) (hk : k < L) (_ : k ≤ l.val),
      simLowerAux (Function.update ϕ l ψ) W k hk = simLowerAux ϕ W k hk
  | 0, _, _ => rfl
  | k + 1, hk, hkl => by
      simp only [simLowerAux]
      have hne : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin L) ≠ l := by
        intro h
        have : k = l.val := congrArg Fin.val h
        omega
      rw [Function.update_of_ne hne,
        simLowerAux_update_of_le ϕ W l ψ k (Nat.lt_of_succ_lt hk) (by omega)]

/-- The lower partial matrix $\mathbf{C}_l$ does not depend on the phase shifts
$\boldsymbol{\phi}^l$ of layer $l$ itself. -/
@[simp]
theorem simLowerMatrix_update_self {L N : ℕ}
    (ϕ : Fin L → Fin N → ℂ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (l : Fin L) (ψ : Fin N → ℂ) :
    simLowerMatrix (Function.update ϕ l ψ) W l = simLowerMatrix ϕ W l :=
  simLowerAux_update_of_le ϕ W l ψ l.val l.isLt (le_refl _)

private lemma simUpperFrom_update_of_le {L N : ℕ}
    (ϕ : Fin L → Fin N → ℂ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (l : Fin L) (ψ : Fin N → ℂ) :
    ∀ (m k : ℕ) (hkm : k + m < L) (_ : l.val ≤ k),
      simUpperFrom (Function.update ϕ l ψ) W k m hkm = simUpperFrom ϕ W k m hkm
  | 0, _, _, _ => rfl
  | m + 1, k, hkm, hlk => by
      simp only [simUpperFrom]
      have hne : (⟨k + 1, by omega⟩ : Fin L) ≠ l := by
        intro h
        have : k + 1 = l.val := congrArg Fin.val h
        omega
      rw [Function.update_of_ne hne,
        simUpperFrom_update_of_le ϕ W l ψ m (k + 1) (by omega) (by omega)]

/-- The upper partial matrix $\mathbf{A}_l$ does not depend on the phase shifts
$\boldsymbol{\phi}^l$ of layer $l$ itself. -/
@[simp]
theorem simUpperMatrix_update_self {L N : ℕ}
    (ϕ : Fin L → Fin N → ℂ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (l : Fin L) (ψ : Fin N → ℂ) :
    simUpperMatrix (Function.update ϕ l ψ) W l = simUpperMatrix ϕ W l :=
  simUpperFrom_update_of_le ϕ W l ψ (L - 1 - l.val) l.val (by omega) (le_refl _)

/-- Updating layer $l$'s phase vector in $\mathbf{G}$ to $\boldsymbol{\psi}$ while keeping all
other layers fixed yields $\mathbf{A}_l \, \mathrm{diag}(\boldsymbol{\psi}) \, \mathbf{C}_l$. -/
theorem simMatrix_update_layer {L N : ℕ}
    (ϕ : Fin L → Fin N → ℂ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (l : Fin L) (ψ : Fin N → ℂ) :
    simMatrix (Function.update ϕ l ψ) W =
      simUpperMatrix ϕ W l * layerPhaseMatrix ψ * simLowerMatrix ϕ W l := by
  rw [simMatrix_eq_upper_mul_phase_mul_lower (Function.update ϕ l ψ) W l,
    simUpperMatrix_update_self, simLowerMatrix_update_self, Function.update_self]

/-- Squared Euclidean $\ell_2$ norm $\sum_{n=1}^N |x_n|^2$ of a complex vector. -/
def vecNormSq {N : ℕ} (x : Fin N → ℂ) : ℝ :=
  ∑ n : Fin N, Complex.normSq (x n)

theorem vecNormSq_def {N : ℕ} (x : Fin N → ℂ) :
    vecNormSq x = ∑ n : Fin N, Complex.normSq (x n) := rfl

theorem vecNormSq_apply {N : ℕ} (x : Fin N → ℂ) :
    vecNormSq x = ∑ n : Fin N, Complex.normSq (x n) := rfl

@[simp]
theorem vecNormSq_zero {N : ℕ} : vecNormSq (0 : Fin N → ℂ) = 0 := by
  simp [vecNormSq]

theorem vecNormSq_nonneg {N : ℕ} (x : Fin N → ℂ) : 0 ≤ vecNormSq x :=
  Finset.sum_nonneg fun n _ ↦ Complex.normSq_nonneg (x n)

/-- Squared Frobenius norm $\sum_{i,j} |M_{i,j}|^2$ of a complex matrix. -/
def matFrobNormSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, Complex.normSq (M i j)

theorem matFrobNormSq_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    matFrobNormSq M = ∑ i : Fin m, ∑ j : Fin n, Complex.normSq (M i j) := rfl

theorem matFrobNormSq_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    matFrobNormSq M = ∑ i : Fin m, ∑ j : Fin n, Complex.normSq (M i j) := rfl

theorem matFrobNormSq_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    0 ≤ matFrobNormSq M :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (M i j)

/-- A unit-modulus metasurface layer matrix preserves the squared $\ell_2$ norm of every vector. -/
theorem vecNormSq_layerPhaseMatrix_mulVec {N : ℕ} {ϕ_l : Fin N → ℂ}
    (hϕ : IsUnitModulusVec ϕ_l) (x : Fin N → ℂ) :
    vecNormSq (layerPhaseMatrix ϕ_l *ᵥ x) = vecNormSq x := by
  simp only [vecNormSq]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hmul : (layerPhaseMatrix ϕ_l *ᵥ x) n = ϕ_l n * x n := by
    rw [layerPhaseMatrix, Matrix.mulVec_diagonal]
  rw [hmul, map_mul, Complex.normSq_eq_norm_sq, hϕ n, one_pow, one_mul]

/-- Cauchy-Schwarz inequality for squared complex inner products:
$|\mathbf{u}^{\mathsf{H}} \mathbf{v}|^2 \le \|\mathbf{u}\|_2^2 \|\mathbf{v}\|_2^2$. -/
theorem normSq_dotProduct_le {N : ℕ} (u v : Fin N → ℂ) :
    Complex.normSq (u ⬝ᵥ v) ≤ vecNormSq u * vecNormSq v := by
  have htri : ‖u ⬝ᵥ v‖ ≤ ∑ n : Fin N, ‖u n‖ * ‖v n‖ := by
    rw [dotProduct]
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [norm_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun n ↦ ‖u n‖) (fun n ↦ ‖v n‖)
  have hsq : ‖u ⬝ᵥ v‖ ^ 2 ≤ (∑ n : Fin N, ‖u n‖ * ‖v n‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hle := hsq.trans hcs
  simpa only [vecNormSq, Complex.normSq_eq_norm_sq] using hle

/-- Frobenius norm submultiplicativity for matrix-vector products:
$\|\mathbf{M}\mathbf{x}\|_2^2 \le \|\mathbf{M}\|_{\mathrm{F}}^2 \|\mathbf{x}\|_2^2$. -/
theorem vecNormSq_mulVec_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ) :
    vecNormSq (M *ᵥ x) ≤ matFrobNormSq M * vecNormSq x := by
  simp only [vecNormSq, matFrobNormSq]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : (M *ᵥ x) i = M i ⬝ᵥ x := rfl
  rw [hi]
  exact normSq_dotProduct_le (M i) x

/-- Product of squared Frobenius norms across the $L - 1$ inter-layer propagation matrices
$\mathbf{W}^2, \dots, \mathbf{W}^L$, bounding $\|\mathbf{G}\mathbf{x}\|_2^2$ uniformly over all
unit-modulus phase configurations. -/
def simEnergyGainBound {L N : ℕ} (W : Fin L → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  if hL : 0 < L then ∏ m : Fin (L - 1), matFrobNormSq (W ⟨m.val + 1, by omega⟩) else 1

theorem simEnergyGainBound_nonneg {L N : ℕ} (W : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ simEnergyGainBound W := by
  unfold simEnergyGainBound
  split_ifs
  · exact Finset.prod_nonneg fun m _ ↦ matFrobNormSq_nonneg _
  · exact zero_le_one

private lemma vecNormSq_simLowerAux_mulVec_le {L N : ℕ} {ϕ : Fin L → Fin N → ℂ}
    (hϕ : IsUnitModulusSIM ϕ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℂ) :
    ∀ (k : ℕ) (hk : k < L),
      vecNormSq (simLowerAux ϕ W k hk *ᵥ x) ≤
        (∏ m : Fin k, matFrobNormSq (W ⟨m.val + 1, by omega⟩)) * vecNormSq x
  | 0, _ => by
      simp [simLowerAux]
  | k + 1, hk => by
      have hk' : k < L := Nat.lt_of_succ_lt hk
      have ih := vecNormSq_simLowerAux_mulVec_le hϕ W x k hk'
      rw [simLowerAux_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hW := vecNormSq_mulVec_le (W ⟨k + 1, hk⟩)
        (layerPhaseMatrix (ϕ ⟨k, hk'⟩) *ᵥ (simLowerAux ϕ W k hk' *ᵥ x))
      rw [vecNormSq_layerPhaseMatrix_mulVec (hϕ ⟨k, hk'⟩)] at hW
      have hmul : matFrobNormSq (W ⟨k + 1, hk⟩) * vecNormSq (simLowerAux ϕ W k hk' *ᵥ x) ≤
          matFrobNormSq (W ⟨k + 1, hk⟩) *
            ((∏ m : Fin k, matFrobNormSq (W ⟨m.val + 1, by omega⟩)) * vecNormSq x) :=
        mul_le_mul_of_nonneg_left ih (matFrobNormSq_nonneg _)
      have hprod : (∏ m : Fin (k + 1), matFrobNormSq (W ⟨m.val + 1, by omega⟩)) =
          matFrobNormSq (W ⟨k + 1, hk⟩) *
            ∏ m : Fin k, matFrobNormSq (W ⟨m.val + 1, by omega⟩) := by
        rw [Fin.prod_univ_castSucc, mul_comm]
        simp only [Fin.val_castSucc, Fin.val_last]
      rw [hprod]
      linarith

/-- Uniform energy bound on the SIM wave-domain transfer matrix: for every unit-modulus phase
configuration $\boldsymbol{\phi}$,
$\|\mathbf{G}(\boldsymbol{\phi})\mathbf{x}\|_2^2 \le C(\mathbf{W}) \|\mathbf{x}\|_2^2$. -/
theorem vecNormSq_simMatrix_mulVec_le {L N : ℕ} {ϕ : Fin L → Fin N → ℂ}
    (hϕ : IsUnitModulusSIM ϕ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℂ) :
    vecNormSq (simMatrix ϕ W *ᵥ x) ≤ simEnergyGainBound W * vecNormSq x := by
  unfold simMatrix simEnergyGainBound
  split_ifs with hL
  · rw [← Matrix.mulVec_mulVec, vecNormSq_layerPhaseMatrix_mulVec (hϕ _)]
    exact vecNormSq_simLowerAux_mulVec_le hϕ W x (L - 1) (Nat.sub_lt hL Nat.one_pos)
  · simp

/-! ### 4. Correlated Rician Fading Channel and Meta-Atom Grid Coordinates -/

/-- Correlated Rician fading channel vector $\mathbf{h}_k \in \mathbb{C}^N$ between the last SIM
layer and UE $k$ (`LargeSIMRateDouble.tex:146`):
$$\mathbf{h}_k = \sqrt{\beta_k}\left(\sqrt{\frac{\kappa_k}{1+\kappa_k}} \mathbf{h}_{k,\mathrm{LoS}}
  + \sqrt{\frac{1}{1+\kappa_k}} \mathbf{h}_{k,\mathrm{NLoS}}\right).$$ -/
noncomputable def ricianChannel {N : ℕ} (β_k κ_k : ℝ)
    (h_LoS h_NLoS : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ ((Real.sqrt β_k : ℝ) : ℂ) *
    (((Real.sqrt (κ_k / (1 + κ_k)) : ℝ) : ℂ) * h_LoS n +
      ((Real.sqrt (1 / (1 + κ_k)) : ℝ) : ℂ) * h_NLoS n)

@[simp]
theorem ricianChannel_apply {N : ℕ} (β_k κ_k : ℝ)
    (h_LoS h_NLoS : Fin N → ℂ) (n : Fin N) :
    ricianChannel β_k κ_k h_LoS h_NLoS n =
      ((Real.sqrt β_k : ℝ) : ℂ) *
        (((Real.sqrt (κ_k / (1 + κ_k)) : ℝ) : ℂ) * h_LoS n +
          ((Real.sqrt (1 / (1 + κ_k)) : ℝ) : ℂ) * h_NLoS n) := rfl

/-- When the Rician factor $\kappa_k = 0$, the Rician channel reduces to the pure NLoS
Rayleigh channel $\sqrt{\beta_k} \mathbf{h}_{k,\mathrm{NLoS}}$. -/
@[simp]
theorem ricianChannel_zero_kappa {N : ℕ} (β_k : ℝ)
    (h_LoS h_NLoS : Fin N → ℂ) :
    ricianChannel β_k 0 h_LoS h_NLoS =
      fun n ↦ ((Real.sqrt β_k : ℝ) : ℂ) * h_NLoS n := by
  funext n
  simp [ricianChannel]

/-- Horizontal grid index $i(n) = \mathrm{mod}(n-1, N_x)$ of 0-indexed meta-atom
$n \in \mathrm{Fin}\ N$ (`LargeSIMRateDouble.tex:152`). -/
def metaAtomHorizIndex {N : ℕ} (N_x : ℕ) (n : Fin N) : ℕ :=
  n.val % N_x

/-- Vertical grid index $j(n) = \lfloor (n-1) / N_x \rfloor$ of 0-indexed meta-atom
$n \in \mathrm{Fin}\ N$ (`LargeSIMRateDouble.tex:152`). -/
def metaAtomVertIndex {N : ℕ} (N_x : ℕ) (n : Fin N) : ℕ :=
  n.val / N_x

/-- Euclidean division decomposition $n = j(n) N_x + i(n)$ for the meta-atom grid indices. -/
theorem metaAtomVertIndex_mul_add_horizIndex {N : ℕ} (N_x : ℕ) (n : Fin N) :
    N_x * metaAtomVertIndex N_x n + metaAtomHorizIndex N_x n = n.val :=
  Nat.div_add_mod n.val N_x

/-- Three-dimensional position vector
$\mathbf{u}_n = [0, i(n) d_{\mathrm{H}}, j(n) d_{\mathrm{V}}]^{\mathsf{T}}$
of meta-atom $n$ on a rectangular metasurface (`LargeSIMRateDouble.tex:152`). -/
noncomputable def metaAtomPosition {N : ℕ} (N_x : ℕ) (d_H d_V : ℝ) (n : Fin N) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, (metaAtomHorizIndex N_x n : ℝ) * d_H,
    (metaAtomVertIndex N_x n : ℝ) * d_V]

theorem metaAtomPosition_def {N : ℕ} (N_x : ℕ) (d_H d_V : ℝ) (n : Fin N) :
    metaAtomPosition N_x d_H d_V n =
      WithLp.toLp 2 ![0, (metaAtomHorizIndex N_x n : ℝ) * d_H,
        (metaAtomVertIndex N_x n : ℝ) * d_V] := rfl

@[simp]
theorem metaAtomPosition_zero_spacing {N : ℕ} (N_x : ℕ) (n : Fin N) :
    metaAtomPosition N_x 0 0 n = 0 := by
  ext i
  fin_cases i <;> simp [metaAtomPosition]

/-! ### 5. Section V Physical Geometry and Path-Loss Formulas -/

/-- Inter-layer spacing $d_{\mathrm{SIM}} = T_{\mathrm{SIM}} / L$ for a SIM of thickness
$T_{\mathrm{SIM}}$ with $L$ metasurface layers (`LargeSIMRateDouble.tex:347`). -/
noncomputable def simLayerSpacing (T_SIM : ℝ) (L : ℕ) : ℝ :=
  T_SIM / (L : ℝ)

/-- In-plane distance $d_{n,\tilde{n}}$ between meta-atoms $n$ and $\tilde{n}$ with $\lambda / 2$
element spacing (`LargeSIMRateDouble.tex:351`, Eq. (29)):
$$d_{n,\tilde{n}} = \frac{\lambda}{2} \sqrt{\lfloor |n - \tilde{n}| / N_x \rfloor^2 +
  (\mathrm{mod}(|n - \tilde{n}|, N_x))^2}.$$ -/
noncomputable def inPlaneMetaAtomDist {N : ℕ} (lam : ℝ) (N_x : ℕ) (n n_tilde : Fin N) : ℝ :=
  let diff := Int.natAbs ((n.val : ℤ) - (n_tilde.val : ℤ))
  (lam / 2) * Real.sqrt (((diff / N_x : ℕ) : ℝ) ^ 2 + ((diff % N_x : ℕ) : ℝ) ^ 2)

@[simp]
theorem inPlaneMetaAtomDist_self {N : ℕ} (lam : ℝ) (N_x : ℕ) (n : Fin N) :
    inPlaneMetaAtomDist lam N_x n n = 0 := by
  simp [inPlaneMetaAtomDist]

theorem inPlaneMetaAtomDist_comm {N : ℕ} (lam : ℝ) (N_x : ℕ) (n n_tilde : Fin N) :
    inPlaneMetaAtomDist lam N_x n n_tilde = inPlaneMetaAtomDist lam N_x n_tilde n := by
  unfold inPlaneMetaAtomDist
  have h : Int.natAbs ((n.val : ℤ) - (n_tilde.val : ℤ)) =
      Int.natAbs ((n_tilde.val : ℤ) - (n.val : ℤ)) := by
    rw [← Int.natAbs_neg, neg_sub]
  simp only [h]

theorem inPlaneMetaAtomDist_nonneg {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (N_x : ℕ) (n n_tilde : Fin N) :
    0 ≤ inPlaneMetaAtomDist lam N_x n n_tilde := by
  unfold inPlaneMetaAtomDist
  positivity

/-- Three-dimensional distance $d_{n,\tilde{n}}^l = \sqrt{d_{\mathrm{SIM}}^2 + d_{n,\tilde{n}}^2}$
between the $\tilde{n}$-th meta-atom of layer $(l-1)$ and the $n$-th meta-atom of layer $l$
(`LargeSIMRateDouble.tex:349`). -/
noncomputable def interLayerMetaAtomDist {N : ℕ} (d_SIM lam : ℝ) (N_x : ℕ)
    (n n_tilde : Fin N) : ℝ :=
  Real.sqrt (d_SIM ^ 2 + (inPlaneMetaAtomDist lam N_x n n_tilde) ^ 2)

theorem interLayerMetaAtomDist_pos {N : ℕ} {d_SIM : ℝ} (hd : 0 < d_SIM)
    (lam : ℝ) (N_x : ℕ) (n n_tilde : Fin N) :
    0 < interLayerMetaAtomDist d_SIM lam N_x n n_tilde := by
  unfold interLayerMetaAtomDist
  apply Real.sqrt_pos.mpr
  have : 0 < d_SIM ^ 2 := sq_pos_of_pos hd
  have : 0 ≤ (inPlaneMetaAtomDist lam N_x n n_tilde) ^ 2 := sq_nonneg _
  linarith

/-- Cosine propagation angle factor $\cos x_{n,\tilde{n}}^l = d_{\mathrm{SIM}} / d_{n,\tilde{n}}^l$
between adjacent metasurface layers (`LargeSIMRateDouble.tex:353`). -/
noncomputable def interLayerCosAngle {N : ℕ} (d_SIM lam : ℝ) (N_x : ℕ)
    (n n_tilde : Fin N) : ℝ :=
  d_SIM / interLayerMetaAtomDist d_SIM lam N_x n n_tilde

theorem interLayerCosAngle_pos {N : ℕ} {d_SIM : ℝ} (hd : 0 < d_SIM)
    (lam : ℝ) (N_x : ℕ) (n n_tilde : Fin N) :
    0 < interLayerCosAngle d_SIM lam N_x n n_tilde :=
  div_pos hd (interLayerMetaAtomDist_pos hd lam N_x n n_tilde)

theorem interLayerCosAngle_le_one {N : ℕ} {d_SIM : ℝ} (hd : 0 < d_SIM)
    (lam : ℝ) (N_x : ℕ) (n n_tilde : Fin N) :
    interLayerCosAngle d_SIM lam N_x n n_tilde ≤ 1 := by
  unfold interLayerCosAngle interLayerMetaAtomDist
  rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
  calc
    d_SIM = Real.sqrt (d_SIM ^ 2) := (Real.sqrt_sq hd.le).symm
    _ ≤ Real.sqrt (d_SIM ^ 2 + (inPlaneMetaAtomDist lam N_x n n_tilde) ^ 2) := by
      apply Real.sqrt_le_sqrt
      linarith [sq_nonneg (inPlaneMetaAtomDist lam N_x n n_tilde)]

/-- Transmission distance $d_{\tilde{n},m}^1$ between the $m$-th BS antenna and the $\tilde{n}$-th
meta-atom on the first metasurface layer (`LargeSIMRateDouble.tex:357`,
Eq. (30)). -/
noncomputable def firstLayerAntennaDist {N N_t : ℕ} (d_SIM lam : ℝ) (N_x N_y : ℕ)
    (n_tilde : Fin N) (m : Fin N_t) : ℝ :=
  let col : ℝ := ((n_tilde.val % N_x : ℕ) : ℝ) - ((N_x : ℝ) - 1) / 2
  let ant : ℝ := ((m.val + 1 : ℕ) : ℝ) - ((N_t : ℝ) + 1) / 2
  let row : ℝ := ((n_tilde.val / N_x + 1 : ℕ) : ℝ) - ((N_y : ℝ) + 1) / 2
  Real.sqrt (d_SIM ^ 2 + (col * (lam / 2) - ant * (lam / 2)) ^ 2 + row ^ 2 * (lam ^ 2 / 4))

theorem firstLayerAntennaDist_pos {N N_t : ℕ} {d_SIM : ℝ} (hd : 0 < d_SIM)
    (lam : ℝ) (N_x N_y : ℕ) (n_tilde : Fin N) (m : Fin N_t) :
    0 < firstLayerAntennaDist d_SIM lam N_x N_y n_tilde m := by
  unfold firstLayerAntennaDist
  apply Real.sqrt_pos.mpr
  have : 0 < d_SIM ^ 2 := sq_pos_of_pos hd
  positivity

/-- Distance-dependent path-loss gain $\tilde{\beta}_k = C_0 (d_k / \hat{d})^{-\alpha}$
(`LargeSIMRateDouble.tex:364`, Eq. (31)). -/
noncomputable def pathLossGain (C_0 d_k d_hat α : ℝ) : ℝ :=
  C_0 * (d_k / d_hat) ^ (-α)

theorem pathLossGain_pos {C_0 d_k d_hat : ℝ} (hC : 0 < C_0) (hd : 0 < d_k)
    (hdhat : 0 < d_hat) (α : ℝ) :
    0 < pathLossGain C_0 d_k d_hat α := by
  unfold pathLossGain
  exact mul_pos hC (Real.rpow_pos_of_pos (div_pos hd hdhat) (-α))

end Papers.arxiv_2405_18920
