module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuan Liu, Ruichen Zhang, Ruihong Jiang, Yongdong Zhu, Huimin Hu, Qiang Ni, Zesong Fei, and
Dusit Niyato, "STAR-RIS Enabled ISAC Systems: Joint Rate Splitting and Beamforming
Optimization", arXiv:2411.09154 (v1), https://arxiv.org/abs/2411.09154v1. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.ChannelCapacity.ArrayChannel.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# STAR-RIS Energy-Splitting Elements, Network Channels, and Active RSMA Precoders

Formalization of polar phase normalization in $[0, 2\pi)$, STAR-RIS energy-splitting transmission
and reflection diagonal matrices and energy conservation, ISAC network channel parameters, active
RSMA + radar precoders, half-wavelength ULA steering vectors, and effective direct-plus-STAR-RIS
channels from Section II-A and Section II-B of `arXiv:2411.09154v1`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09154.phaseInTwoPi`,
  `Papers.arxiv_2411_09154.sqrt_normSq_mul_exp_phaseInTwoPi`: canonical phase representative in
  $[0, 2\pi)$ and polar reconstruction of complex numbers.
- `Papers.arxiv_2411_09154.StarRisElements`,
  `Papers.arxiv_2411_09154.StarRisElements.transMatrix`,
  `Papers.arxiv_2411_09154.StarRisElements.reflMatrix`,
  `Papers.arxiv_2411_09154.StarRisElements.EnergyConserving`,
  `StarRisElements.EnergyConserving.conjTranspose_transMatrix_mul_add_reflMatrix`:
  STAR-RIS energy-splitting element parameters, diagonal transmission/reflection matrices, energy
  conservation, and unitary-contraction identities.
- `Papers.arxiv_2411_09154.IsacNetwork`, `Papers.arxiv_2411_09154.IsacNetwork.WellPosed`,
  `Papers.arxiv_2411_09154.RsmaPrecoders`,
  `Papers.arxiv_2411_09154.RsmaPrecoders.transmitCov`,
  `Papers.arxiv_2411_09154.RsmaPrecoders.totalPower`: network channel parameters and RSMA + radar
  active beamforming vectors.
- `Papers.arxiv_2411_09154.ulaSteering`, `Papers.arxiv_2411_09154.targetResponse`,
  `Papers.arxiv_2411_09154.effectiveGtChannel`,
  `Papers.arxiv_2411_09154.effectiveTargetChannel`,
  `Papers.arxiv_2411_09154.effectiveScatterChannel`: ULA steering vectors, target/scatterer
  response matrices, and effective direct-plus-STAR-RIS channels.

## Source correspondence

- Eq. `(1)`, `(8e)`, `(8f)` (`TCCN-double_column.tex:537-552`, `714-715`): `StarRisElements`,
  `transMatrix`, `reflMatrix`, `EnergyConserving`.
- Section II-A, II-B & II-C (`TCCN-double_column.tex:483-593`, `629-684`): `IsacNetwork`,
  `RsmaPrecoders`, `ulaSteering`, `targetResponse`, `effectiveGtChannel`,
  `effectiveTargetChannel`, `effectiveScatterChannel`.

## Source notes

None in this module.
-/

public section

namespace Papers.arxiv_2411_09154

open PaperLib
open scoped Matrix ComplexConjugate ComplexOrder

/-! ### 1. Polar phase normalization in `[0, 2π)` -/

/-- Canonical phase representative in `[0, 2π)` of a complex number `z`. -/
noncomputable def phaseInTwoPi (z : ℂ) : ℝ :=
  if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi

lemma phaseInTwoPi_def (z : ℂ) :
    phaseInTwoPi z = if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi := by
  rfl

/-- `phaseInTwoPi z` lies in `[0, 2π)` for every `z : ℂ`. -/
theorem phaseInTwoPi_mem_Ico (z : ℂ) : phaseInTwoPi z ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [phaseInTwoPi_def, Set.mem_Ico]
  split_ifs with h
  · exact ⟨h, Complex.arg_le_pi z |>.trans_lt (by linarith [Real.pi_pos])⟩
  · push Not at h
    exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩

/-- Polar reconstruction `√(normSq z) * exp (j * phaseInTwoPi z) = z`. -/
theorem sqrt_normSq_mul_exp_phaseInTwoPi (z : ℂ) :
    (Real.sqrt (Complex.normSq z) : ℂ) * Complex.exp ((phaseInTwoPi z : ℂ) * Complex.I) = z := by
  have hnorm : Real.sqrt (Complex.normSq z) = ‖z‖ := by
    rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
  have hexp : Complex.exp ((phaseInTwoPi z : ℂ) * Complex.I) =
      Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
    rw [phaseInTwoPi_def]
    split_ifs
    · rfl
    · push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hnorm, hexp, Complex.norm_mul_exp_arg_mul_I]

/-! ### 2. STAR-RIS Energy-Splitting Elements and Conservation -/

/-- Energy-splitting transmission and reflection parameters for an `M`-element STAR-RIS,
storing transmission/reflection energy ratios `betaT, betaR` and phase shifts `thetaT, thetaR`. -/
@[ext]
structure StarRisElements (M : ℕ) where
  /-- Transmission energy splitting coefficients $\beta_m^{\mathrm{t}}$. -/
  betaT : Fin M → ℝ
  /-- Reflection energy splitting coefficients $\beta_m^{\mathrm{r}}$. -/
  betaR : Fin M → ℝ
  /-- Transmission phase shifts $\theta_m^{\mathrm{t}}$. -/
  thetaT : Fin M → ℝ
  /-- Reflection phase shifts $\theta_m^{\mathrm{r}}$. -/
  thetaR : Fin M → ℝ

namespace StarRisElements

variable {M : ℕ}

/-- `m`-th diagonal entry $\sqrt{\beta_m^{\mathrm{t}}} e^{j \theta_m^{\mathrm{t}}}$ of the
STAR-RIS transmission matrix. -/
noncomputable def transDiag (Φ : StarRisElements M) (m : Fin M) : ℂ :=
  (Real.sqrt (Φ.betaT m) : ℂ) * Complex.exp ((Φ.thetaT m : ℂ) * Complex.I)

/-- `m`-th diagonal entry $\sqrt{\beta_m^{\mathrm{r}}} e^{j \theta_m^{\mathrm{r}}}$ of the
STAR-RIS reflection matrix. -/
noncomputable def reflDiag (Φ : StarRisElements M) (m : Fin M) : ℂ :=
  (Real.sqrt (Φ.betaR m) : ℂ) * Complex.exp ((Φ.thetaR m : ℂ) * Complex.I)

/-- Diagonal STAR-RIS transmission matrix $\mathbf{\Phi}_{\mathrm{t}} \in \mathbb{C}^{M \times M}$.
-/
noncomputable def transMatrix (Φ : StarRisElements M) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal Φ.transDiag

/-- Diagonal STAR-RIS reflection matrix $\mathbf{\Phi}_{\mathrm{r}} \in \mathbb{C}^{M \times M}$.
-/
noncomputable def reflMatrix (Φ : StarRisElements M) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal Φ.reflDiag

lemma transDiag_def (Φ : StarRisElements M) :
    Φ.transDiag = fun m ↦
      (Real.sqrt (Φ.betaT m) : ℂ) * Complex.exp ((Φ.thetaT m : ℂ) * Complex.I) := by
  rfl

lemma reflDiag_def (Φ : StarRisElements M) :
    Φ.reflDiag = fun m ↦
      (Real.sqrt (Φ.betaR m) : ℂ) * Complex.exp ((Φ.thetaR m : ℂ) * Complex.I) := by
  rfl

@[simp, grind =] lemma transDiag_apply (Φ : StarRisElements M) (m : Fin M) :
    Φ.transDiag m = (Real.sqrt (Φ.betaT m) : ℂ) * Complex.exp ((Φ.thetaT m : ℂ) * Complex.I) := by
  rfl

@[simp, grind =] lemma reflDiag_apply (Φ : StarRisElements M) (m : Fin M) :
    Φ.reflDiag m = (Real.sqrt (Φ.betaR m) : ℂ) * Complex.exp ((Φ.thetaR m : ℂ) * Complex.I) := by
  rfl

lemma transMatrix_def (Φ : StarRisElements M) :
    Φ.transMatrix = Matrix.diagonal Φ.transDiag := by
  rfl

lemma reflMatrix_def (Φ : StarRisElements M) :
    Φ.reflMatrix = Matrix.diagonal Φ.reflDiag := by
  rfl

@[simp, grind =] lemma transMatrix_apply (Φ : StarRisElements M) (i j : Fin M) :
    Φ.transMatrix i j = if i = j then Φ.transDiag i else 0 := by
  exact Matrix.diagonal_apply _ _ _

@[simp, grind =] lemma reflMatrix_apply (Φ : StarRisElements M) (i j : Fin M) :
    Φ.reflMatrix i j = if i = j then Φ.reflDiag i else 0 := by
  exact Matrix.diagonal_apply _ _ _

/-- Energy conservation and permissible amplitude/phase bounds on every STAR-RIS element:
$\beta_m^{\mathrm{t}} + \beta_m^{\mathrm{r}} = 1$, $\beta_m^p \in [0, 1]$, and
$\theta_m^p \in [0, 2\pi)$ for $p \in \{\mathrm{t}, \mathrm{r}\}$. -/
def EnergyConserving (Φ : StarRisElements M) : Prop :=
  ∀ m : Fin M,
    Φ.betaT m + Φ.betaR m = 1 ∧
      0 ≤ Φ.betaT m ∧ 0 ≤ Φ.betaR m ∧
      0 ≤ Φ.thetaT m ∧ Φ.thetaT m < 2 * Real.pi ∧
      0 ≤ Φ.thetaR m ∧ Φ.thetaR m < 2 * Real.pi

lemma energyConserving_def (Φ : StarRisElements M) :
    Φ.EnergyConserving =
      ∀ m : Fin M,
        Φ.betaT m + Φ.betaR m = 1 ∧
          0 ≤ Φ.betaT m ∧ 0 ≤ Φ.betaR m ∧
          0 ≤ Φ.thetaT m ∧ Φ.thetaT m < 2 * Real.pi ∧
          0 ≤ Φ.thetaR m ∧ Φ.thetaR m < 2 * Real.pi := by
  rfl

@[simp, grind =] theorem energyConserving_iff {Φ : StarRisElements M} :
    Φ.EnergyConserving ↔
      ∀ m : Fin M,
        Φ.betaT m + Φ.betaR m = 1 ∧
          0 ≤ Φ.betaT m ∧ 0 ≤ Φ.betaR m ∧
          0 ≤ Φ.thetaT m ∧ Φ.thetaT m < 2 * Real.pi ∧
          0 ≤ Φ.thetaR m ∧ Φ.thetaR m < 2 * Real.pi := by
  rfl

/-- Equivalence between `EnergyConserving` and the explicit square-root amplitude and phase
interval form: $\beta_m^{\mathrm{t}} + \beta_m^{\mathrm{r}} = 1$,
$\sqrt{\beta_m^p} \in [0, 1]$, and $\theta_m^p \in [0, 2\pi)$. -/
theorem energyConserving_iff_sqrt {Φ : StarRisElements M} :
    Φ.EnergyConserving ↔
      ∀ m : Fin M,
        Φ.betaT m + Φ.betaR m = 1 ∧
          0 ≤ Φ.betaT m ∧ 0 ≤ Φ.betaR m ∧
          Real.sqrt (Φ.betaT m) ∈ Set.Icc 0 1 ∧
          Real.sqrt (Φ.betaR m) ∈ Set.Icc 0 1 ∧
          Φ.thetaT m ∈ Set.Ico 0 (2 * Real.pi) ∧
          Φ.thetaR m ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [energyConserving_iff]
  refine forall_congr' fun m ↦ ⟨fun ⟨hsum, hbt, hbr, ht0, ht2, hr0, hr2⟩ ↦
    ⟨hsum, hbt, hbr,
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by linarith)⟩,
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by linarith)⟩,
      ⟨ht0, ht2⟩, ⟨hr0, hr2⟩⟩,
    fun ⟨hsum, hbt, hbr, _, _, ⟨ht0, ht2⟩, ⟨hr0, hr2⟩⟩ ↦
      ⟨hsum, hbt, hbr, ht0, ht2, hr0, hr2⟩⟩

namespace EnergyConserving

variable {Φ : StarRisElements M}

/-- Transmission energy ratio lies in `[0, 1]`. -/
theorem betaT_mem_Icc (h : Φ.EnergyConserving) (m : Fin M) : Φ.betaT m ∈ Set.Icc 0 1 := by
  rcases h m with ⟨hsum, hbt, hbr, _⟩
  exact ⟨hbt, by linarith⟩

/-- Reflection energy ratio lies in `[0, 1]`. -/
theorem betaR_mem_Icc (h : Φ.EnergyConserving) (m : Fin M) : Φ.betaR m ∈ Set.Icc 0 1 := by
  rcases h m with ⟨hsum, hbt, hbr, _⟩
  exact ⟨hbr, by linarith⟩

/-- Transmission amplitude $\sqrt{\beta_m^{\mathrm{t}}}$ lies in `[0, 1]`. -/
theorem sqrt_betaT_mem_Icc (h : Φ.EnergyConserving) (m : Fin M) :
    Real.sqrt (Φ.betaT m) ∈ Set.Icc 0 1 :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (h.betaT_mem_Icc m).2⟩

/-- Reflection amplitude $\sqrt{\beta_m^{\mathrm{r}}}$ lies in `[0, 1]`. -/
theorem sqrt_betaR_mem_Icc (h : Φ.EnergyConserving) (m : Fin M) :
    Real.sqrt (Φ.betaR m) ∈ Set.Icc 0 1 :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (h.betaR_mem_Icc m).2⟩

/-- Squared modulus of the `m`-th transmission diagonal entry equals $\beta_m^{\mathrm{t}}$. -/
theorem normSq_transDiag (h : Φ.EnergyConserving) (m : Fin M) :
    Complex.normSq (Φ.transDiag m) = Φ.betaT m := by
  rw [transDiag_apply, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one,
    Real.mul_self_sqrt (h m).2.1]

/-- Squared modulus of the `m`-th reflection diagonal entry equals $\beta_m^{\mathrm{r}}$. -/
theorem normSq_reflDiag (h : Φ.EnergyConserving) (m : Fin M) :
    Complex.normSq (Φ.reflDiag m) = Φ.betaR m := by
  rw [reflDiag_apply, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one,
    Real.mul_self_sqrt (h m).2.2.1]

/-- Matrix energy conservation identity:
$\mathbf{\Phi}_{\mathrm{t}}^H \mathbf{\Phi}_{\mathrm{t}} +
\mathbf{\Phi}_{\mathrm{r}}^H \mathbf{\Phi}_{\mathrm{r}} = \mathbf{I}_M$. -/
theorem conjTranspose_transMatrix_mul_add_reflMatrix :
    Φ.EnergyConserving → Φ.transMatrixᴴ * Φ.transMatrix + Φ.reflMatrixᴴ * Φ.reflMatrix = 1 := by
  intro h
  ext i j
  rw [transMatrix_def, reflMatrix_def]
  simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have ht : star (Φ.transDiag i) * Φ.transDiag i = (Φ.betaT i : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, h.normSq_transDiag i]
    have hr : star (Φ.reflDiag i) * Φ.reflDiag i = (Φ.betaR i : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, h.normSq_reflDiag i]
    simp only [↓reduceIte, Pi.star_apply]
    rw [ht, hr, ← Complex.ofReal_add, (h i).1, Complex.ofReal_one]
  · simp [hij]

/-- Transmission matrix does not increase squared Euclidean norm:
$\|\mathbf{\Phi}_{\mathrm{t}} \mathbf{v}\|_2^2 \le \|\mathbf{v}\|_2^2$. -/
theorem sum_normSq_transMatrix_mulVec_le (h : Φ.EnergyConserving) (v : Fin M → ℂ) :
    (∑ m : Fin M, Complex.normSq ((Φ.transMatrix *ᵥ v) m)) ≤
      ∑ m : Fin M, Complex.normSq (v m) := by
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hdiag : (Φ.transMatrix *ᵥ v) m = Φ.transDiag m * v m := by
    rw [transMatrix_def, Matrix.mulVec_diagonal]
  rw [hdiag, Complex.normSq_mul, h.normSq_transDiag m]
  exact mul_le_of_le_one_left (Complex.normSq_nonneg _) (h.betaT_mem_Icc m).2

/-- Reflection matrix does not increase squared Euclidean norm:
$\|\mathbf{\Phi}_{\mathrm{r}} \mathbf{v}\|_2^2 \le \|\mathbf{v}\|_2^2$. -/
theorem sum_normSq_reflMatrix_mulVec_le (h : Φ.EnergyConserving) (v : Fin M → ℂ) :
    (∑ m : Fin M, Complex.normSq ((Φ.reflMatrix *ᵥ v) m)) ≤
      ∑ m : Fin M, Complex.normSq (v m) := by
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hdiag : (Φ.reflMatrix *ᵥ v) m = Φ.reflDiag m * v m := by
    rw [reflMatrix_def, Matrix.mulVec_diagonal]
  rw [hdiag, Complex.normSq_mul, h.normSq_reflDiag m]
  exact mul_le_of_le_one_left (Complex.normSq_nonneg _) (h.betaR_mem_Icc m).2

end EnergyConserving

end StarRisElements

/-! ### 3. ISAC Network Channels, Active RSMA Precoders, and Steering Vectors -/

/-- Physical channel and system parameters for a STAR-RIS enabled ISAC network with `N` BS
transmit/receive antennas, `M` STAR-RIS elements, `K` ground terminals (GTs), one sensing
target, and `I` uncorrelated clutter scatterers. -/
@[ext]
structure IsacNetwork (N M K I : ℕ) where
  /-- Direct BS-to-GT communication channels $\mathbf{h}_{\mathrm{b}k} \in \mathbb{C}^N$. -/
  hBk : Fin K → Fin N → ℂ
  /-- STAR-RIS-to-GT communication channels $\mathbf{h}_{\mathrm{r}k} \in \mathbb{C}^M$. -/
  hRk : Fin K → Fin M → ℂ
  /-- BS-to-STAR-RIS MIMO channel matrix $\mathbf{H}_{\mathrm{br}} \in \mathbb{C}^{N \times M}$. -/
  Hbr : Matrix (Fin N) (Fin M) ℂ
  /-- Direct BS-to-target channel $\mathbf{h}_{\mathrm{bt}} \in \mathbb{C}^N$. -/
  hBt : Fin N → ℂ
  /-- STAR-RIS-to-target channel $\mathbf{h}_{\mathrm{rt}} \in \mathbb{C}^M$. -/
  hRt : Fin M → ℂ
  /-- Direct BS-to-scatterer channels $\mathbf{h}_{\mathrm{bi}} \in \mathbb{C}^N$. -/
  hBi : Fin I → Fin N → ℂ
  /-- STAR-RIS-to-scatterer channels $\mathbf{h}_{\mathrm{ri}} \in \mathbb{C}^M$. -/
  hRi : Fin I → Fin M → ℂ
  /-- Sensing target angle $\theta_0$. -/
  theta0 : ℝ
  /-- Complex target reflection coefficient $\beta_0 \in \mathbb{C}$. -/
  beta0 : ℂ
  /-- Scatterer angles $\theta_i$ ($i \in \mathrm{Fin}\, I$). -/
  thetaI : Fin I → ℝ
  /-- Complex scatterer reflection coefficients $\beta_i \in \mathbb{C}$. -/
  betaI : Fin I → ℂ
  /-- AWGN noise powers $\sigma_k^2$ at the ground terminals. -/
  sigmaSq : Fin K → ℝ
  /-- AWGN noise power $\sigma_s^2$ at the BS radar receiver. -/
  sigmaSqr : ℝ
  /-- Maximum available BS transmit power $P_{\max}$. -/
  pMax : ℝ
  /-- Minimum communication rate thresholds $R_k^{\mathrm{th}}$ for each GT. -/
  rateTh : Fin K → ℝ

namespace IsacNetwork

variable {N M K I : ℕ}

/-- Standing physical well-posedness conditions on an `IsacNetwork`: positive AWGN noise
powers $\sigma_k^2 > 0$ and $\sigma_s^2 > 0$, positive transmit power budget $P_{\max} > 0$, and
distinct scatterer angles $\theta_i \neq \theta_0$. -/
def WellPosed (net : IsacNetwork N M K I) : Prop :=
  (∀ k : Fin K, 0 < net.sigmaSq k) ∧
    0 < net.sigmaSqr ∧
    0 < net.pMax ∧
    (∀ i : Fin I, net.thetaI i ≠ net.theta0)

lemma wellPosed_def (net : IsacNetwork N M K I) :
    net.WellPosed =
      ((∀ k : Fin K, 0 < net.sigmaSq k) ∧
        0 < net.sigmaSqr ∧
        0 < net.pMax ∧
        (∀ i : Fin I, net.thetaI i ≠ net.theta0)) := by
  rfl

@[simp, grind =] lemma wellPosed_iff {net : IsacNetwork N M K I} :
    net.WellPosed ↔
      (∀ k : Fin K, 0 < net.sigmaSq k) ∧
        0 < net.sigmaSqr ∧
        0 < net.pMax ∧
        (∀ i : Fin I, net.thetaI i ≠ net.theta0) := by
  rfl

end IsacNetwork

/-- Active BS transmit beamforming vectors $\{\bm{\varpi}_c, \bm{\varpi}_{\mathrm{p},k},
\bm{\varpi}_0\}$ and common-stream rate allocation $\{c_k\}$ for RSMA-ISAC downlink. -/
@[ext]
structure RsmaPrecoders (N K : ℕ) where
  /-- Common-stream beamforming vector $\bm{\varpi}_c \in \mathbb{C}^N$. -/
  wC : Fin N → ℂ
  /-- Private-stream beamforming vectors $\bm{\varpi}_{\mathrm{p},k} \in \mathbb{C}^N$. -/
  wP : Fin K → Fin N → ℂ
  /-- Dedicated radar sensing beamforming vector $\bm{\varpi}_0 \in \mathbb{C}^N$. -/
  w0 : Fin N → ℂ
  /-- Common rate allocation $c_k \in \mathbb{R}$ assigned to GT $k$. -/
  c : Fin K → ℝ

namespace RsmaPrecoders

variable {N K : ℕ}

/-- BS transmit covariance matrix
$\mathbf{Q} = \bm{\varpi}_c \bm{\varpi}_c^H + \sum_{k=1}^K \bm{\varpi}_{\mathrm{p},k}
\bm{\varpi}_{\mathrm{p},k}^H + \bm{\varpi}_0 \bm{\varpi}_0^H$. -/
noncomputable def transmitCov (prec : RsmaPrecoders N K) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.vecMulVec prec.wC (star prec.wC) +
    (∑ k : Fin K, Matrix.vecMulVec (prec.wP k) (star (prec.wP k))) +
    Matrix.vecMulVec prec.w0 (star prec.w0)

lemma transmitCov_def (prec : RsmaPrecoders N K) :
    prec.transmitCov =
      Matrix.vecMulVec prec.wC (star prec.wC) +
        (∑ k : Fin K, Matrix.vecMulVec (prec.wP k) (star (prec.wP k))) +
        Matrix.vecMulVec prec.w0 (star prec.w0) := by
  rfl

/-- Total BS transmit power $\mathrm{Tr}(\mathbf{Q})$. -/
noncomputable def totalPower (prec : RsmaPrecoders N K) : ℝ :=
  (prec.transmitCov.trace).re

lemma totalPower_def (prec : RsmaPrecoders N K) :
    prec.totalPower = (prec.transmitCov.trace).re := by
  rfl

/-- `prec.transmitCov` is positive semidefinite. -/
theorem posSemidef_transmitCov (prec : RsmaPrecoders N K) : prec.transmitCov.PosSemidef := by
  rw [transmitCov_def]
  refine ((Matrix.posSemidef_vecMulVec_self_star prec.wC).add ?_).add
    (Matrix.posSemidef_vecMulVec_self_star prec.w0)
  exact Matrix.posSemidef_sum Finset.univ fun k _ ↦ Matrix.posSemidef_vecMulVec_self_star _

/-- `prec.transmitCov` is Hermitian. -/
theorem isHermitian_transmitCov (prec : RsmaPrecoders N K) : prec.transmitCov.IsHermitian :=
  prec.posSemidef_transmitCov.isHermitian

/-- Trace of `vecMulVec x (star x)` equals the squared Euclidean norm $\sum_n |x_n|^2$. -/
theorem trace_vecMulVec_self_star (x : Fin N → ℂ) :
    (Matrix.vecMulVec x (star x)).trace = ((∑ n : Fin N, Complex.normSq (x n) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    RCLike.star_def, Complex.mul_conj, Complex.ofReal_sum]

/-- Total transmit power equals $\|\bm{\varpi}_c\|_2^2 + \sum_k \|\bm{\varpi}_{\mathrm{p},k}\|_2^2
+ \|\bm{\varpi}_0\|_2^2$. -/
theorem totalPower_eq_sum_normSq (prec : RsmaPrecoders N K) :
    prec.totalPower =
      (∑ n : Fin N, Complex.normSq (prec.wC n)) +
        (∑ k : Fin K, ∑ n : Fin N, Complex.normSq (prec.wP k n)) +
        (∑ n : Fin N, Complex.normSq (prec.w0 n)) := by
  rw [totalPower_def, transmitCov_def, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sum]
  simp only [trace_vecMulVec_self_star, ← Complex.ofReal_sum, ← Complex.ofReal_add,
    Complex.ofReal_re]

/-- Total transmit power is nonnegative. -/
theorem totalPower_nonneg (prec : RsmaPrecoders N K) : 0 ≤ prec.totalPower := by
  rw [totalPower_eq_sum_normSq]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Finset.sum_nonneg fun n _ ↦ Complex.normSq_nonneg _
  · exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun n _ ↦ Complex.normSq_nonneg _
  · exact Finset.sum_nonneg fun n _ ↦ Complex.normSq_nonneg _

end RsmaPrecoders

/-! ### 4. ULA Steering Vectors and Effective Channels -/

/-- Half-wavelength uniform linear array (ULA) steering vector
$\mathbf{a}(\theta) = [1, e^{j \pi \sin \theta}, \dots,
e^{j \pi (N-1) \sin \theta}]^T \in \mathbb{C}^N$. -/
noncomputable def ulaSteering (N : ℕ) (θ : ℝ) : Fin N → ℂ :=
  InformationTheory.steeringVector (-Real.sin θ) N

lemma ulaSteering_def (N : ℕ) (θ : ℝ) :
    ulaSteering N θ =
      fun n ↦ Complex.exp ((Real.pi * (n.val : ℝ) * Real.sin θ : ℝ) * Complex.I) := by
  ext n
  rw [ulaSteering, InformationTheory.steeringVector_apply]
  congr 1
  push_cast
  ring

@[simp, grind =] lemma ulaSteering_apply (N : ℕ) (θ : ℝ) (n : Fin N) :
    ulaSteering N θ n =
      Complex.exp ((Real.pi * (n.val : ℝ) * Real.sin θ : ℝ) * Complex.I) := by
  rw [ulaSteering_def]

/-- Each entry of `ulaSteering N θ` has unit squared modulus. -/
theorem normSq_ulaSteering_apply (N : ℕ) (θ : ℝ) (n : Fin N) :
    Complex.normSq (ulaSteering N θ n) = 1 :=
  InformationTheory.normSq_steeringVector (-Real.sin θ) N n

/-- Squared Euclidean norm of `ulaSteering N θ` equals `N`. -/
theorem sum_normSq_ulaSteering (N : ℕ) (θ : ℝ) :
    (∑ n : Fin N, Complex.normSq (ulaSteering N θ n)) = N := by
  simp only [normSq_ulaSteering_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- Radar target or scatterer response matrix
$\mathbf{A}(\theta) = \beta \mathbf{a}(\theta) \mathbf{a}(\theta)^H \in \mathbb{C}^{N \times N}$. -/
noncomputable def targetResponse (N : ℕ) (β : ℂ) (θ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  β • Matrix.vecMulVec (ulaSteering N θ) (star (ulaSteering N θ))

lemma targetResponse_def (N : ℕ) (β : ℂ) (θ : ℝ) :
    targetResponse N β θ = β • Matrix.vecMulVec (ulaSteering N θ) (star (ulaSteering N θ)) := by
  rfl

@[simp, grind =] lemma targetResponse_apply (N : ℕ) (β : ℂ) (θ : ℝ) (i j : Fin N) :
    targetResponse N β θ i j = β * (ulaSteering N θ i * star (ulaSteering N θ j)) := by
  rfl

/-- Effective BS-to-GT communication channel
$\mathbf{h}_k = \mathbf{h}_{\mathrm{b}k} + \mathbf{H}_{\mathrm{br}} \mathbf{\Phi}_{\mathrm{r}}
\mathbf{h}_{\mathrm{r}k} \in \mathbb{C}^N$. -/
noncomputable def effectiveGtChannel {N M K I : ℕ} (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (k : Fin K) : Fin N → ℂ :=
  net.hBk k + net.Hbr *ᵥ (Φ.reflMatrix *ᵥ net.hRk k)

/-- Effective BS-to-target sensing channel
$\mathbf{h}_{\mathrm{t}} = \mathbf{h}_{\mathrm{bt}} + \mathbf{H}_{\mathrm{br}}
\mathbf{\Phi}_{\mathrm{t}} \mathbf{h}_{\mathrm{rt}} \in \mathbb{C}^N$. -/
noncomputable def effectiveTargetChannel {N M K I : ℕ} (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) : Fin N → ℂ :=
  net.hBt + net.Hbr *ᵥ (Φ.transMatrix *ᵥ net.hRt)

/-- Effective BS-to-scatterer channel
$\mathbf{h}_i = \mathbf{h}_{\mathrm{bi}} + \mathbf{H}_{\mathrm{br}} \mathbf{\Phi}_{\mathrm{t}}
\mathbf{h}_{\mathrm{ri}} \in \mathbb{C}^N$. -/
noncomputable def effectiveScatterChannel {N M K I : ℕ} (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (i : Fin I) : Fin N → ℂ :=
  net.hBi i + net.Hbr *ᵥ (Φ.transMatrix *ᵥ net.hRi i)

lemma effectiveGtChannel_def {N M K I : ℕ} (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (k : Fin K) :
    effectiveGtChannel net Φ k = net.hBk k + net.Hbr *ᵥ (Φ.reflMatrix *ᵥ net.hRk k) := by
  rfl

lemma effectiveTargetChannel_def {N M K I : ℕ} (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) :
    effectiveTargetChannel net Φ = net.hBt + net.Hbr *ᵥ (Φ.transMatrix *ᵥ net.hRt) := by
  rfl

lemma effectiveScatterChannel_def {N M K I : ℕ} (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (i : Fin I) :
    effectiveScatterChannel net Φ i = net.hBi i + net.Hbr *ᵥ (Φ.transMatrix *ᵥ net.hRi i) := by
  rfl

@[simp, grind =] lemma effectiveGtChannel_apply {N M K I : ℕ} (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (k : Fin K) (n : Fin N) :
    effectiveGtChannel net Φ k n =
      net.hBk k n + (net.Hbr *ᵥ (Φ.reflMatrix *ᵥ net.hRk k)) n := by
  rfl

@[simp, grind =] lemma effectiveTargetChannel_apply {N M K I : ℕ} (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (n : Fin N) :
    effectiveTargetChannel net Φ n =
      net.hBt n + (net.Hbr *ᵥ (Φ.transMatrix *ᵥ net.hRt)) n := by
  rfl

@[simp, grind =] lemma effectiveScatterChannel_apply {N M K I : ℕ} (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (i : Fin I) (n : Fin N) :
    effectiveScatterChannel net Φ i n =
      net.hBi i n + (net.Hbr *ᵥ (Φ.transMatrix *ᵥ net.hRi i)) n := by
  rfl

/-- Hermitian inner product with the effective GT channel expands as
$\mathbf{h}_k^H \mathbf{x} = \mathbf{h}_{\mathrm{b}k}^H \mathbf{x} +
\mathbf{h}_{\mathrm{r}k}^H \mathbf{\Phi}_{\mathrm{r}}^H \mathbf{H}_{\mathrm{br}}^H \mathbf{x}$. -/
theorem star_effectiveGtChannel_dotProduct {N M K I : ℕ} (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (k : Fin K) (x : Fin N → ℂ) :
    star (effectiveGtChannel net Φ k) ⬝ᵥ x =
      star (net.hBk k) ⬝ᵥ x + star (net.hRk k) ⬝ᵥ (Φ.reflMatrixᴴ *ᵥ (net.Hbrᴴ *ᵥ x)) := by
  rw [effectiveGtChannel_def, star_add, add_dotProduct, Matrix.star_mulVec,
    Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.dotProduct_mulVec]

end Papers.arxiv_2411_09154
