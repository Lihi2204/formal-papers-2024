module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Touboul, Bruno Lombard, Raphaël
   Assier, Sébastien Guenneau, Richard Craster, "Propagation and non-reciprocity in
   time-modulated diffusion through the lens of high-order homogenization", arXiv:2407.08456
   (v1), https://arxiv.org/abs/2407.08456, DOI: https://doi.org/10.1098/rspa.2024.0513. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08456.FloquetFactorization
public import Papers.arxiv_2407_08456.HarmonicDispersion
public import Papers.arxiv_2407_08456.Model2Analysis

/-!
# Floquet-Bloch Small-$h$ $O(|h|^4)$ and $O(|h|^6)$ Dispersion Validations

Formalizes the rigorous small-$h$ Taylor-expansion validations of Sections 5.3
(Prsa5-HAL.tex, L827 & L829) and 6.2 (Prsa5-HAL.tex, L974) under standard Lean axioms, using the
hyperbolic factorization and uniform bound machinery in `FloquetFactorization.lean`.

## Main declarations

* `Papers.arxiv_2407_08456.det_floquetMatrixModel1_leadingDispersion_bound`:
  Section 5.3 $O(|h|^4)$ Taylor residual bound at the leading-order diffusive frequency
  $\Omega_0(\kappa) = \mathrm{i}\frac{\bar\sigma_0}{\bar\gamma}\kappa^2$ (L827).
* `Papers.arxiv_2407_08456.det_floquetMatrixModel1_effectiveDispersion_bound`: Section 5.3
  $O(|h|^6)$ Taylor residual bound at the second-order effective dispersion frequency
  `effectiveDispersionOmega` (L829).
* `Papers.arxiv_2407_08456.det_floquetMatrixModel2_effectiveDispersion_bound`: Section 6.2
  $O(|h|^6)$ Taylor residual bound at `advDispersionOmega` (L974).

## Source correspondence

* `Prsa5-HAL.tex` (`arXiv:2407.08456v1`):
  * Section 5.3 (L827–L829): small-$h$ Taylor expansion validation of `\eqref{eq:DD_order2}`.
  * Section 6.2 (L974): small-$h$ Taylor expansion validation of Model 2 dispersion.
-/

public section

namespace Papers.arxiv_2407_08456

open Complex

section FloquetAsymptotics

private lemma brPolyCoeff2_model1 {sigmaA sigmaB gamma : ℝ} (hσA : sigmaA ≠ 0) (hσB : sigmaB ≠ 0)
    (vm phi kappa : ℝ) (hD : phi * sigmaB + (1 - phi) * sigmaA ≠ 0) (Om : ℂ) :
    let D1 : ℝ := phi * sigmaB + (1 - phi) * sigmaA
    let sigma0Bar : ℝ := sigmaA * sigmaB / D1
    brPolyCoeff2 sigmaA sigmaB gamma gamma vm phi kappa (Om - vm * kappa) =
      -(D1 : ℂ) * (Complex.I * gamma * Om + (sigma0Bar : ℂ) * kappa ^ 2) := by
  intro D1 sigma0Bar
  rw [brPolyCoeff2_def]
  dsimp only [D1, sigma0Bar]
  have hσAc : (sigmaA : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσA
  have hσBc : (sigmaB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσB
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hgen :
      (sigmaA : ℂ) * sigmaB *
          (((-((vm * (phi * gamma + (1 - phi) * gamma) : ℝ) : ℂ) / (2 * sigmaA)) * phi +
              (-((vm * (phi * gamma + (1 - phi) * gamma) : ℝ) : ℂ) / (2 * sigmaB)) * (1 - phi) +
                Complex.I * kappa) ^ 2 -
            ((-((vm * (phi * gamma + (1 - phi) * gamma) : ℝ) : ℂ) / (2 * sigmaA)) ^ 2 +
              Complex.I * gamma * (Om - vm * kappa) / sigmaA) * (phi : ℂ) ^ 2 -
            ((-((vm * (phi * gamma + (1 - phi) * gamma) : ℝ) : ℂ) / (2 * sigmaB)) ^ 2 +
              Complex.I * gamma * (Om - vm * kappa) / sigmaB) * ((1 - phi : ℝ) : ℂ) ^ 2) -
        (((-((vm * (phi * gamma + (1 - phi) * gamma) : ℝ) : ℂ) / (2 * sigmaA)) ^ 2 +
            Complex.I * gamma * (Om - vm * kappa) / sigmaA) * sigmaA ^ 2 +
          ((-((vm * (phi * gamma + (1 - phi) * gamma) : ℝ) : ℂ) / (2 * sigmaB)) ^ 2 +
            Complex.I * gamma * (Om - vm * kappa) / sigmaB) * sigmaB ^ 2) * phi * (1 - phi) =
      -((phi * sigmaB + (1 - phi) * sigmaA : ℝ) : ℂ) * (Complex.I * gamma * Om) -
        (sigmaA : ℂ) * sigmaB * kappa ^ 2 := by
    push_cast; field_simp
    linear_combination (sigmaA : ℂ) ^ 2 * sigmaB ^ 2 * kappa ^ 2 * 4 * hI2
  have hmul : (phi * sigmaB + (1 - phi) * sigmaA) *
      (sigmaA * sigmaB / (phi * sigmaB + (1 - phi) * sigmaA)) = sigmaA * sigmaB :=
    mul_div_cancel₀ _ hD
  have hmul_c : ((phi * sigmaB + (1 - phi) * sigmaA : ℝ) : ℂ) *
      ((sigmaA * sigmaB / (phi * sigmaB + (1 - phi) * sigmaA) : ℝ) : ℂ) =
      sigmaA * sigmaB := by exact_mod_cast hmul
  rw [show -((phi * sigmaB + (1 - phi) * sigmaA : ℝ) : ℂ) *
      (Complex.I * gamma * Om +
        ((sigmaA * sigmaB / (phi * sigmaB + (1 - phi) * sigmaA) : ℝ) : ℂ) * kappa ^ 2) =
    -((phi * sigmaB + (1 - phi) * sigmaA : ℝ) : ℂ) * (Complex.I * gamma * Om) -
      (sigmaA : ℂ) * sigmaB * kappa ^ 2 by linear_combination -kappa ^ 2 * hmul_c]
  exact hgen

private lemma poly4_diff_quad_factor
    (C0 D1 dA0 dB0 uA uB sA sB p q Om0 Om linC quadC : ℂ)
    (hhat : C0 + (sA * sB * (D1 - dA0 ^ 2 * p ^ 4 / 12 - dB0 ^ 2 * q ^ 4 / 12 -
        dA0 * dB0 * p ^ 2 * q ^ 2 / 2) -
      (dA0 * sA ^ 2 + dB0 * sB ^ 2) * p * q * (dA0 * p ^ 2 + dB0 * q ^ 2) / 6) = 0)
    (hlin : linC = -(sA * sB * (2 * dA0 * uA * p ^ 4 / 12 + 2 * dB0 * uB * q ^ 4 / 12 +
        (dA0 * uB + dB0 * uA) * p ^ 2 * q ^ 2 / 2)) -
      ((dA0 * sA ^ 2 + dB0 * sB ^ 2) * (uA * p ^ 2 + uB * q ^ 2) +
        (uA * sA ^ 2 + uB * sB ^ 2) * (dA0 * p ^ 2 + dB0 * q ^ 2)) * p * q / 6)
    (hquad : quadC = -(sA * sB * (uA ^ 2 * p ^ 4 / 12 + uB ^ 2 * q ^ 4 / 12 +
        uA * uB * p ^ 2 * q ^ 2 / 2)) -
      (uA * sA ^ 2 + uB * sB ^ 2) * p * q * (uA * p ^ 2 + uB * q ^ 2) / 6) (kTerm : ℂ) :
    (C0 + (Om - Om0) * kTerm) + (sA * sB * (D1 - (dA0 + (Om - Om0) * uA) ^ 2 * p ^ 4 / 12 -
        (dB0 + (Om - Om0) * uB) ^ 2 * q ^ 4 / 12 -
        (dA0 + (Om - Om0) * uA) * (dB0 + (Om - Om0) * uB) * p ^ 2 * q ^ 2 / 2) -
      ((dA0 + (Om - Om0) * uA) * sA ^ 2 + (dB0 + (Om - Om0) * uB) * sB ^ 2) * p * q *
        ((dA0 + (Om - Om0) * uA) * p ^ 2 + (dB0 + (Om - Om0) * uB) * q ^ 2) / 6) =
      (Om - Om0) * (quadC * Om + (kTerm + linC - Om0 * quadC)) := by
  have hid : (C0 + (Om - Om0) * kTerm) + (sA * sB * (D1 - (dA0 + (Om - Om0) * uA) ^ 2 * p ^ 4 / 12 -
        (dB0 + (Om - Om0) * uB) ^ 2 * q ^ 4 / 12 -
        (dA0 + (Om - Om0) * uA) * (dB0 + (Om - Om0) * uB) * p ^ 2 * q ^ 2 / 2) -
      ((dA0 + (Om - Om0) * uA) * sA ^ 2 + (dB0 + (Om - Om0) * uB) * sB ^ 2) * p * q *
        ((dA0 + (Om - Om0) * uA) * p ^ 2 + (dB0 + (Om - Om0) * uB) * q ^ 2) / 6) =
      (C0 + (sA * sB * (D1 - dA0 ^ 2 * p ^ 4 / 12 - dB0 ^ 2 * q ^ 4 / 12 -
          dA0 * dB0 * p ^ 2 * q ^ 2 / 2) -
        (dA0 * sA ^ 2 + dB0 * sB ^ 2) * p * q * (dA0 * p ^ 2 + dB0 * q ^ 2) / 6)) +
      (Om - Om0) * (quadC * Om + (kTerm + linC - Om0 * quadC)) := by
    rw [hlin, hquad]; ring
  rw [hid, hhat, zero_add]

private lemma brPolyCoeff4_model1_diff {sigmaA sigmaB gamma : ℝ} (hσA : sigmaA ≠ 0)
    (hσB : sigmaB ≠ 0) (hγ : gamma ≠ 0) (vm phi kappa : ℝ)
    (hD : phi * sigmaB + (1 - phi) * sigmaA ≠ 0) :
    let D1 : ℝ := phi * sigmaB + (1 - phi) * sigmaA
    let sigma0Bar : ℝ := sigmaA * sigmaB / D1
    let b1 : ℝ := (sigmaA - sigmaB) ^ 2 * (1 - phi) ^ 2 * phi ^ 2 / (12 * D1 ^ 2)
    let b2 : ℝ := (sigmaA - sigmaB) ^ 2 * (1 - phi) ^ 2 * phi ^ 2 / (12 * sigmaA * sigmaB * D1)
    let Om0 : ℂ := Complex.I * ((sigma0Bar / gamma : ℝ) : ℂ) * kappa ^ 2
    ∃ A1 A2 : ℂ, ∀ Om : ℂ,
      let rem1 : ℂ := kappa ^ 2 * ((vm ^ 2 * gamma ^ 2 * b2 : ℝ) -
        2 * vm * gamma * b1 * Complex.I * kappa + gamma * b1 * Complex.I * Om)
      (D1 : ℂ) * rem1 +
          brPolyCoeff4 sigmaA sigmaB gamma gamma vm phi kappa (Om - vm * kappa) =
        (Om - Om0) * (A1 * Om + A2) := by
  intro D1 sigma0Bar b1 b2 Om0
  have hσAc : (sigmaA : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσA
  have hσBc : (sigmaB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσB
  have hγc : (gamma : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have hDc : (D1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  set qC : ℂ := 1 - (phi : ℂ)
  set w0 : ℂ := Om0 - vm * kappa
  set dA2_0 : ℂ := (-((vm * (phi * gamma + (1 - phi) * gamma) : ℝ) : ℂ) / (2 * sigmaA)) ^ 2 +
    Complex.I * gamma * w0 / sigmaA
  set dB2_0 : ℂ := (-((vm * (phi * gamma + (1 - phi) * gamma) : ℝ) : ℂ) / (2 * sigmaB)) ^ 2 +
    Complex.I * gamma * w0 / sigmaB
  set L : ℂ :=
    (-((vm * (phi * gamma + (1 - phi) * gamma) : ℝ) : ℂ) / (2 * sigmaA)) * phi +
    (-((vm * (phi * gamma + (1 - phi) * gamma) : ℝ) : ℂ) / (2 * sigmaB)) * qC +
      Complex.I * kappa
  set uA : ℂ := Complex.I * gamma / sigmaA
  set uB : ℂ := Complex.I * gamma / sigmaB
  set linC : ℂ := -(sigmaA * sigmaB * (2 * dA2_0 * uA * (phi : ℂ) ^ 4 / 12 +
      2 * dB2_0 * uB * qC ^ 4 / 12 +
      (dA2_0 * uB + dB2_0 * uA) * (phi : ℂ) ^ 2 * qC ^ 2 / 2)) -
    ((dA2_0 * (sigmaA : ℂ) ^ 2 + dB2_0 * (sigmaB : ℂ) ^ 2) *
        (uA * (phi : ℂ) ^ 2 + uB * qC ^ 2) +
      (uA * (sigmaA : ℂ) ^ 2 + uB * (sigmaB : ℂ) ^ 2) *
        (dA2_0 * (phi : ℂ) ^ 2 + dB2_0 * qC ^ 2)) * phi * qC / 6
  set quadC : ℂ := -(sigmaA * sigmaB * (uA ^ 2 * (phi : ℂ) ^ 4 / 12 +
      uB ^ 2 * qC ^ 4 / 12 + uA * uB * (phi : ℂ) ^ 2 * qC ^ 2 / 2)) -
    (uA * (sigmaA : ℂ) ^ 2 + uB * (sigmaB : ℂ) ^ 2) * phi * qC *
      (uA * (phi : ℂ) ^ 2 + uB * qC ^ 2) / 6
  refine ⟨quadC, (D1 : ℂ) * kappa ^ 2 * gamma * b1 * Complex.I + linC - Om0 * quadC, fun Om ↦ ?_⟩
  intro rem1
  have hdA_step : (-((vm * (phi * gamma + (1 - phi) * gamma) : ℝ) : ℂ) / (2 * sigmaA)) ^ 2 +
      Complex.I * gamma * (Om - vm * kappa) / sigmaA = dA2_0 + (Om - Om0) * uA := by
    dsimp only [dA2_0, uA, w0]; ring
  have hdB_step : (-((vm * (phi * gamma + (1 - phi) * gamma) : ℝ) : ℂ) / (2 * sigmaB)) ^ 2 +
      Complex.I * gamma * (Om - vm * kappa) / sigmaB = dB2_0 + (Om - Om0) * uB := by
    dsimp only [dB2_0, uB, w0]; ring
  have hrem_split : (D1 : ℂ) * rem1 =
      (D1 : ℂ) * (kappa ^ 2 * ((vm ^ 2 * gamma ^ 2 * b2 : ℝ) -
        2 * vm * gamma * b1 * Complex.I * kappa + gamma * b1 * Complex.I * Om0)) +
      (Om - Om0) * ((D1 : ℂ) * kappa ^ 2 * gamma * b1 * Complex.I) := by dsimp only [rem1]; ring
  have hat0 : (D1 : ℂ) * (kappa ^ 2 * ((vm ^ 2 * gamma ^ 2 * b2 : ℝ) -
        2 * vm * gamma * b1 * Complex.I * kappa + gamma * b1 * Complex.I * Om0)) +
      ((sigmaA : ℂ) * sigmaB * (L ^ 4 / 12 - dA2_0 ^ 2 * (phi : ℂ) ^ 4 / 12 -
          dB2_0 ^ 2 * qC ^ 4 / 12 -
          dA2_0 * dB2_0 * (phi : ℂ) ^ 2 * qC ^ 2 / 2) -
        (dA2_0 * (sigmaA : ℂ) ^ 2 + dB2_0 * (sigmaB : ℂ) ^ 2) * phi * qC *
          (dA2_0 * (phi : ℂ) ^ 2 + dB2_0 * qC ^ 2) / 6) = 0 := by
    have hD1_eq : (D1 : ℂ) = phi * sigmaB + (1 - phi) * sigmaA := by dsimp only [D1]; push_cast; rfl
    have hb1_eq : (b1 : ℂ) = ((sigmaA : ℂ) - sigmaB) ^ 2 * (1 - phi) ^ 2 * phi ^ 2 /
        (12 * (D1 : ℂ) ^ 2) := by dsimp only [b1]; push_cast; rfl
    have hb2_eq : (b2 : ℂ) = ((sigmaA : ℂ) - sigmaB) ^ 2 * (1 - phi) ^ 2 * phi ^ 2 /
        (12 * sigmaA * sigmaB * D1) := by dsimp only [b2]; push_cast; rfl
    have hOm0_eq : Om0 = Complex.I * ((sigmaA : ℂ) * sigmaB / (D1 * gamma)) * kappa ^ 2 := by
      dsimp only [Om0, sigma0Bar]; push_cast; rw [div_div]
    have hat0_abs : ∀ (sA sB g vm p q k D : ℂ), sA ≠ 0 → sB ≠ 0 → g ≠ 0 → D ≠ 0 →
        q = 1 - p → D = p * sB + q * sA →
        let mA := -(vm * g) / (2 * sA); let mB := -(vm * g) / (2 * sB)
        let Om0' := Complex.I * (sA * sB / (D * g)) * k ^ 2; let w0' := Om0' - vm * k
        let dA2 := mA ^ 2 + Complex.I * g * w0' / sA
        let dB2 := mB ^ 2 + Complex.I * g * w0' / sB
        let L' := mA * p + mB * q + Complex.I * k
        let b1' := (sA - sB) ^ 2 * q ^ 2 * p ^ 2 / (12 * D ^ 2)
        let b2' := (sA - sB) ^ 2 * q ^ 2 * p ^ 2 / (12 * sA * sB * D)
        D * (k ^ 2 * (vm ^ 2 * g ^ 2 * b2' - 2 * vm * g * b1' * Complex.I * k +
            g * b1' * Complex.I * Om0')) +
          (sA * sB * (L' ^ 4 / 12 - dA2 ^ 2 * p ^ 4 / 12 - dB2 ^ 2 * q ^ 4 / 12 -
              dA2 * dB2 * p ^ 2 * q ^ 2 / 2) -
            (dA2 * sA ^ 2 + dB2 * sB ^ 2) * p * q * (dA2 * p ^ 2 + dB2 * q ^ 2) / 6) = 0 := by
      intro sA sB g vm p q k D hsA hsB hg hD' hq hDeq
      have hI2' : Complex.I ^ 2 = -1 := Complex.I_sq
      have hpoly : D * (k ^ 2 * (vm ^ 2 * g ^ 2 *
              ((sA - sB) ^ 2 * q ^ 2 * p ^ 2 / (12 * sA * sB * D)) -
            2 * vm * g * ((sA - sB) ^ 2 * q ^ 2 * p ^ 2 / (12 * D ^ 2)) * Complex.I * k +
            g * ((sA - sB) ^ 2 * q ^ 2 * p ^ 2 / (12 * D ^ 2)) * Complex.I *
              (Complex.I * (sA * sB / (D * g)) * k ^ 2))) +
          (sA * sB * ((-(vm * g) / (2 * sA) * p + -(vm * g) / (2 * sB) * q +
                Complex.I * k) ^ 4 / 12 -
              ((-(vm * g) / (2 * sA)) ^ 2 + Complex.I * g *
                (Complex.I * (sA * sB / (D * g)) * k ^ 2 - vm * k) / sA) ^ 2 * p ^ 4 / 12 -
              ((-(vm * g) / (2 * sB)) ^ 2 + Complex.I * g *
                (Complex.I * (sA * sB / (D * g)) * k ^ 2 - vm * k) / sB) ^ 2 * q ^ 4 / 12 -
              ((-(vm * g) / (2 * sA)) ^ 2 + Complex.I * g *
                (Complex.I * (sA * sB / (D * g)) * k ^ 2 - vm * k) / sA) *
                ((-(vm * g) / (2 * sB)) ^ 2 + Complex.I * g *
                (Complex.I * (sA * sB / (D * g)) * k ^ 2 - vm * k) / sB) *
                p ^ 2 * q ^ 2 / 2) -
            (((-(vm * g) / (2 * sA)) ^ 2 + Complex.I * g *
                (Complex.I * (sA * sB / (D * g)) * k ^ 2 - vm * k) / sA) * sA ^ 2 +
              ((-(vm * g) / (2 * sB)) ^ 2 + Complex.I * g *
                (Complex.I * (sA * sB / (D * g)) * k ^ 2 - vm * k) / sB) * sB ^ 2) * p * q *
              (((-(vm * g) / (2 * sA)) ^ 2 + Complex.I * g *
                (Complex.I * (sA * sB / (D * g)) * k ^ 2 - vm * k) / sA) * p ^ 2 +
              ((-(vm * g) / (2 * sB)) ^ 2 + Complex.I * g *
                (Complex.I * (sA * sB / (D * g)) * k ^ 2 - vm * k) / sB) * q ^ 2) / 6) =
          (Complex.I ^ 2 + 1) * (k ^ 2 * p ^ 2 * q ^ 2 * (sA - sB) ^ 2 *
            (Complex.I * k * sA * sB - g * vm * D) ^ 2 / (12 * sA * sB * D ^ 2)) := by
        field_simp
        rw [hDeq, hq]
        ring
      dsimp only
      rw [hpoly, hI2']
      ring
    have hg_eq' : ((phi : ℂ) * gamma + (1 - phi) * gamma) = gamma := by ring
    dsimp only [dA2_0, dB2_0, L, w0, qC]; push_cast; rw [hOm0_eq, hb1_eq, hb2_eq, hg_eq']
    exact hat0_abs sigmaA sigmaB gamma vm phi (1 - phi) kappa D1 hσAc hσBc hγc hDc
      rfl (by rw [hD1_eq])
  have hbr4 := brPolyCoeff4_def sigmaA sigmaB gamma gamma vm phi kappa (Om - vm * kappa)
  dsimp only at hbr4
  rw [hbr4, hdA_step, hdB_step, hrem_split, Complex.ofReal_sub, Complex.ofReal_one]
  exact poly4_diff_quad_factor
    ((D1 : ℂ) * (kappa ^ 2 * ((vm ^ 2 * gamma ^ 2 * b2 : ℝ) -
      2 * vm * gamma * b1 * Complex.I * kappa + gamma * b1 * Complex.I * Om0)))
    (L ^ 4 / 12) dA2_0 dB2_0 uA uB sigmaA sigmaB phi qC Om0 Om linC quadC hat0 rfl rfl
    ((D1 : ℂ) * kappa ^ 2 * gamma * b1 * Complex.I)

/-- Leading-order Floquet-Bloch Taylor validation (L827 & L829): evaluating the $4 \times 4$
Floquet-Bloch determinant (for both Model 1 and Model 2 when $\bar\gamma_A = \bar\gamma_B =
\bar\gamma$) at the leading-order diffusive frequency $\Omega_0(\kappa) =
\mathrm{i}\frac{\bar\sigma_0}{\bar\gamma}\kappa^2$ annihilates the $O(h^2)$ coefficient,
giving $\det\boldsymbol{M}(\kappa, \Omega_0(\kappa) - v_m\kappa) = O(|h|^4)$ as $h \to 0$. -/
theorem det_floquetMatrixModel1_leadingDispersion_bound
    {sigmaA sigmaB gamma phi : ℝ} (hσA : 0 < sigmaA) (hσB : 0 < sigmaB) (hγ : 0 < gamma)
    (hphi0 : 0 < phi) (hphi1 : phi < 1) (vm kappa : ℝ) :
    let D1 : ℝ := phi * sigmaB + (1 - phi) * sigmaA
    let sigma0Bar : ℝ := sigmaA * sigmaB / D1
    let Om0 : ℂ := Complex.I * ((sigma0Bar / gamma : ℝ) : ℂ) * kappa ^ 2
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, |h| ≤ 1 →
      ‖(floquetMatrixModel1 sigmaA sigmaB gamma gamma vm phi h kappa
          (movingFrameOmega vm kappa Om0)).det‖ ≤ C * |h| ^ 4 := by
  intro D1 sigma0Bar Om0
  have hD1 : 0 < D1 := add_pos (mul_pos hphi0 hσB) (mul_pos (sub_pos.mpr hphi1) hσA)
  set w0 : ℂ := movingFrameOmega vm kappa Om0
  have hbr2 : brPolyCoeff2 sigmaA sigmaB gamma gamma vm phi kappa w0 = 0 := by
    dsimp only [w0]
    rw [movingFrameOmega_def, brPolyCoeff2_model1 hσA.ne' hσB.ne' vm phi kappa hD1.ne']
    have hγc : (gamma : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
    dsimp only [Om0]
    have h1 : Complex.I * (gamma : ℂ) *
        (Complex.I * ((sigma0Bar / gamma : ℝ) : ℂ) * kappa ^ 2) +
        (sigma0Bar : ℂ) * kappa ^ 2 = 0 := by
      rw [Complex.ofReal_div]
      field_simp [hγc]
      linear_combination (sigma0Bar : ℂ) * kappa ^ 2 * Complex.I_sq
    rw [h1, mul_zero]
  set C4 := ‖brPolyCoeff4 sigmaA sigmaB gamma gamma vm phi kappa w0‖
  have h24_bnd : ∀ h : ℝ, |h| ≤ 1 →
      ‖brPolyCoeff2 sigmaA sigmaB gamma gamma vm phi kappa w0 * (h : ℂ) ^ 2 +
        brPolyCoeff4 sigmaA sigmaB gamma gamma vm phi kappa w0 * (h : ℂ) ^ 4‖ ≤
          C4 * |h| ^ 4 := fun h _ ↦ by
    rw [hbr2, zero_mul, zero_add, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨C, hCnn, hC⟩ := det_floquetMatrixModel2_pow_bound hσA.ne' hσB.ne' gamma gamma vm phi
    kappa (fun _ ↦ w0) (by decide : 4 ≤ 6) (norm_nonneg _) (fun _ _ ↦ le_rfl) h24_bnd
  exact ⟨C, hCnn, fun h hh1 ↦ by
    rw [det_floquetMatrixModel1_eq_model2]; exact hC h hh1⟩

/-- Second-order Model 1 Floquet-Bloch Taylor validation (Section 5.3, L829):
when $\bar\gamma_A = \bar\gamma_B = \bar\gamma > 0$ and $\bar\sigma_A, \bar\sigma_B > 0$ with
$\varphi \in (0, 1)$, substituting the second-order effective dispersion frequency
$\Omega_{\mathrm{eff}}(\kappa)$ (`effectiveDispersionOmega`) and moving-frame shift
$\tilde\Omega = \Omega_{\mathrm{eff}}(\kappa) - v_m\kappa$ into the exact $4 \times 4$
Floquet-Bloch dispersion determinant annihilates both the $O(h^2)$ and $O(h^4)$ Taylor terms,
giving
$$\left|\det \boldsymbol{M}_1(\kappa, \Omega_{\mathrm{eff}}(\kappa) - v_m\kappa)\right| \le
C |h|^6 \qquad \text{for all } |h| \le 1.$$ -/
theorem det_floquetMatrixModel1_effectiveDispersion_bound
    {sigmaA sigmaB gamma phi : ℝ} (hσA : 0 < sigmaA) (hσB : 0 < sigmaB) (hγ : 0 < gamma)
    (hphi0 : 0 < phi) (hphi1 : phi < 1) (vm kappa : ℝ) :
    let D1 : ℝ := phi * sigmaB + (1 - phi) * sigmaA
    let sigma0Bar : ℝ := sigmaA * sigmaB / D1
    let b1 : ℝ := (sigmaA - sigmaB) ^ 2 * (1 - phi) ^ 2 * phi ^ 2 / (12 * D1 ^ 2)
    let b2 : ℝ := (sigmaA - sigmaB) ^ 2 * (1 - phi) ^ 2 * phi ^ 2 / (12 * sigmaA * sigmaB * D1)
    let Om : ℝ → ℂ := fun h ↦ effectiveDispersionOmega sigma0Bar gamma h vm b1 b2 kappa
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, |h| ≤ 1 →
      ‖(floquetMatrixModel1 sigmaA sigmaB gamma gamma vm phi h kappa
          (movingFrameOmega vm kappa (Om h))).det‖ ≤ C * |h| ^ 6 := by
  intro D1 sigma0Bar b1 b2 Om
  have hD1 : 0 < D1 := add_pos (mul_pos hphi0 hσB) (mul_pos (sub_pos.mpr hphi1) hσA)
  have hσ0 : 0 < sigma0Bar := div_pos (mul_pos hσA hσB) hD1
  have hb1 : 0 ≤ b1 := by dsimp only [b1]; positivity
  have hb2 : 0 ≤ b2 := by dsimp only [b2]; positivity
  set R_Om : ℝ :=
    (2 * |vm| * b1 * |kappa| ^ 3) +
      ((sigma0Bar + vm ^ 2 * gamma ^ 2 * b2) * kappa ^ 2) / gamma
  set R_w : ℝ := R_Om + |vm * kappa|
  have hOm_bnd : ∀ h : ℝ, |h| ≤ 1 → ‖Om h‖ ≤ R_Om := by
    intro h hh1
    have hh2 : h ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one h).mpr hh1
    have hden1 : 1 ≤ 1 + h ^ 2 * b1 * kappa ^ 2 := le_add_of_nonneg_right (by positivity)
    have hden1_pos : 0 < 1 + h ^ 2 * b1 * kappa ^ 2 := by positivity
    have hden2 : gamma ≤ gamma + h ^ 2 * gamma * b1 * kappa ^ 2 :=
      le_add_of_nonneg_right (by positivity)
    have hden2_pos : 0 < gamma + h ^ 2 * gamma * b1 * kappa ^ 2 :=
      add_pos_of_pos_of_nonneg hγ (by positivity)
    have hre : |(Om h).re| ≤ 2 * |vm| * b1 * |kappa| ^ 3 := by
      rw [effectiveDispersionOmega_re, abs_div, abs_of_pos hden1_pos]
      refine div_le_of_le_mul₀ hden1_pos.le (by positivity) ?_
      simp only [abs_mul, abs_pow, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg hb1, sq_abs]
      calc 2 * |vm| * h ^ 2 * b1 * |kappa| ^ 3
          ≤ 2 * |vm| * 1 * b1 * |kappa| ^ 3 := by gcongr
        _ ≤ (2 * |vm| * b1 * |kappa| ^ 3) * (1 + h ^ 2 * b1 * kappa ^ 2) := by
            rw [mul_one]; exact le_mul_of_one_le_right (by positivity) hden1
    have him : |(Om h).im| ≤ (sigma0Bar + vm ^ 2 * gamma ^ 2 * b2) * kappa ^ 2 / gamma := by
      rw [effectiveDispersionOmega_im, abs_div, abs_of_pos hden2_pos]
      refine div_le_div₀ (by positivity) ?_ hγ hden2
      rw [abs_of_nonneg (by positivity)]
      calc (sigma0Bar + h ^ 2 * vm ^ 2 * gamma ^ 2 * b2) * kappa ^ 2
          ≤ (sigma0Bar + 1 * vm ^ 2 * gamma ^ 2 * b2) * kappa ^ 2 := by gcongr
        _ = (sigma0Bar + vm ^ 2 * gamma ^ 2 * b2) * kappa ^ 2 := by ring
    exact (Complex.norm_le_abs_re_add_abs_im (Om h)).trans (add_le_add hre him)
  set wT : ℝ → ℂ := fun h ↦ movingFrameOmega vm kappa (Om h)
  have hw_bnd : ∀ h : ℝ, |h| ≤ 1 → ‖wT h‖ ≤ R_w := fun h hh1 ↦ by
    dsimp only [wT]; rw [movingFrameOmega_def]
    refine (norm_sub_le _ _).trans (add_le_add (hOm_bnd h hh1) ?_)
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul]
  set Om0 : ℂ := Complex.I * ((sigma0Bar / gamma : ℝ) : ℂ) * kappa ^ 2
  have hbnd_rem : ∀ h : ℝ, |h| ≤ 1 →
      ‖kappa ^ 2 * ((vm ^ 2 * gamma ^ 2 * b2 : ℝ) -
        2 * vm * gamma * b1 * Complex.I * kappa + gamma * b1 * Complex.I * Om h)‖ ≤
        kappa ^ 2 * (vm ^ 2 * gamma ^ 2 * b2 + 2 * |vm| * gamma * b1 * |kappa| +
          gamma * b1 * R_Om) := fun h hh1 ↦ by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Real.norm_eq_abs, abs_of_pos hγ, abs_of_nonneg hb1, mul_one]; rfl
    · simp only [norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
        abs_of_pos hγ, abs_of_nonneg hb1, mul_one]
      exact mul_le_mul_of_nonneg_left (hOm_bnd h hh1) (by positivity)
  set R_rem : ℝ :=
    kappa ^ 2 * (vm ^ 2 * gamma ^ 2 * b2 + 2 * |vm| * gamma * b1 * |kappa| + gamma * b1 * R_Om)
  obtain ⟨A1, A2, hpoly_all⟩ :=
    brPolyCoeff4_model1_diff hσA.ne' hσB.ne' hγ.ne' vm phi kappa hD1.ne'
  set C24 : ℝ := (R_rem / gamma) * (‖A1‖ * R_Om + ‖A2‖)
  have h24_bnd : ∀ h : ℝ, |h| ≤ 1 →
      ‖brPolyCoeff2 sigmaA sigmaB gamma gamma vm phi kappa (wT h) * (h : ℂ) ^ 2 +
        brPolyCoeff4 sigmaA sigmaB gamma gamma vm phi kappa (wT h) * (h : ℂ) ^ 4‖ ≤
          C24 * |h| ^ 6 := by
    intro h hh1
    set rem1 : ℂ := kappa ^ 2 * ((vm ^ 2 * gamma ^ 2 * b2 : ℝ) -
      2 * vm * gamma * b1 * Complex.I * kappa + gamma * b1 * Complex.I * Om h)
    have hdisp : Complex.I * gamma * Om h + (sigma0Bar : ℂ) * kappa ^ 2 = -(h : ℂ) ^ 2 * rem1 := by
      have hp := (effectiveDispersionPoly_eq_zero_iff (sigma0Bar := sigma0Bar) (h := h) (vm := vm)
        (beta1 := b1) (beta2 := b2) (kappa := kappa) hγ hb1 (Om h)).mpr rfl
      rw [effectiveDispersionPoly_def] at hp
      dsimp only [rem1]
      push_cast at hp ⊢
      linear_combination hp
    have hdiff_Om : Om h - Om0 = -((h : ℂ) ^ 2 * rem1) / (Complex.I * gamma) := by
      have hγc : (gamma : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
      have hIc : Complex.I * (gamma : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hγc
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have h1 : Complex.I * gamma * (Om h - Om0) = -(h : ℂ) ^ 2 * rem1 := by
        dsimp only [Om0]; rw [Complex.ofReal_div]
        field_simp [hγc]
        linear_combination hdisp - (sigma0Bar : ℂ) * kappa ^ 2 * hI2
      field_simp; linear_combination h1
    have hc2 : brPolyCoeff2 sigmaA sigmaB gamma gamma vm phi kappa (wT h) =
        (D1 : ℂ) * (h : ℂ) ^ 2 * rem1 := by
      dsimp only [wT]
      rw [movingFrameOmega_def, brPolyCoeff2_model1 hσA.ne' hσB.ne' vm phi kappa hD1.ne', hdisp]
      ring
    have hpoly_h : (D1 : ℂ) * rem1 +
        brPolyCoeff4 sigmaA sigmaB gamma gamma vm phi kappa (wT h) =
        (Om h - Om0) * (A1 * Om h + A2) := by
      dsimp only [wT]; rw [movingFrameOmega_def]; exact hpoly_all (Om h)
    have hsum_eq : brPolyCoeff2 sigmaA sigmaB gamma gamma vm phi kappa (wT h) * (h : ℂ) ^ 2 +
        brPolyCoeff4 sigmaA sigmaB gamma gamma vm phi kappa (wT h) * (h : ℂ) ^ 4 =
        (h : ℂ) ^ 4 * ((Om h - Om0) * (A1 * Om h + A2)) := by
      rw [← hpoly_h, hc2]; ring
    rw [hsum_eq, hdiff_Om]
    simp only [norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_real, Complex.norm_I,
      Real.norm_eq_abs, one_mul, abs_of_pos hγ]
    have hA_bnd : ‖A1 * Om h + A2‖ ≤ ‖A1‖ * R_Om + ‖A2‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hOm_bnd h hh1) (norm_nonneg _)
    calc |h| ^ 4 * (|h| ^ 2 * ‖rem1‖ / gamma * ‖A1 * Om h + A2‖)
        ≤ |h| ^ 4 * (|h| ^ 2 * R_rem / gamma * (‖A1‖ * R_Om + ‖A2‖)) := by
          gcongr; exact hbnd_rem h hh1
      _ = C24 * |h| ^ 6 := by dsimp only [C24]; ring
  obtain ⟨C, hCnn, hC⟩ := det_floquetMatrixModel2_pow_bound hσA.ne' hσB.ne' gamma gamma vm phi
    kappa wT le_rfl (by positivity) hw_bnd h24_bnd
  exact ⟨C, hCnn, fun h hh1 ↦ by
    rw [det_floquetMatrixModel1_eq_model2]; exact hC h hh1⟩

private lemma brPolyCoeff2_model2 {cBar sigmaBar rhoA rhoB : ℝ} (hs : sigmaBar ≠ 0)
    (vm phi kappa : ℝ) (Om : ℂ) :
    let gamma0Bar : ℝ := cBar * (phi * rhoA + (1 - phi) * rhoB)
    brPolyCoeff2 sigmaBar sigmaBar (cBar * rhoA) (cBar * rhoB) vm phi kappa (Om - vm * kappa) =
      -(sigmaBar : ℂ) * (Complex.I * gamma0Bar * Om + (sigmaBar : ℂ) * kappa ^ 2) := by
  intro gamma0Bar
  rw [brPolyCoeff2_def]
  dsimp only [gamma0Bar]
  have hsc : (sigmaBar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  field_simp
  linear_combination (sigmaBar : ℂ) ^ 2 * kappa ^ 2 * 4 * hI2

private lemma brPolyCoeff4_model2_diff {cBar sigmaBar rhoA rhoB : ℝ} (hc : cBar ≠ 0)
    (hs : sigmaBar ≠ 0) (vm phi kappa : ℝ) (hr0 : phi * rhoA + (1 - phi) * rhoB ≠ 0) :
    let rho0Bar : ℝ := phi * rhoA + (1 - phi) * rhoB
    let gamma0Bar : ℝ := cBar * rho0Bar
    let b3 : ℝ := (rhoA - rhoB) ^ 2 * (1 - phi) ^ 2 * phi ^ 2 / 12
    let Om0 : ℂ := Complex.I * ((sigmaBar / gamma0Bar : ℝ) : ℂ) * kappa ^ 2
    ∃ A1 A2 : ℂ, ∀ Om : ℂ,
      let rem2 : ℂ := kappa ^ 2 * ((vm ^ 2 * (cBar ^ 2 / sigmaBar) * b3 : ℝ) -
        2 * vm * (cBar / rho0Bar) * b3 * Complex.I * kappa +
        ((cBar / rho0Bar) * b3 : ℝ) * Complex.I * Om)
      (sigmaBar : ℂ) * rem2 +
          brPolyCoeff4 sigmaBar sigmaBar (cBar * rhoA) (cBar * rhoB) vm phi kappa
            (Om - vm * kappa) =
        (Om - Om0) * (A1 * Om + A2) := by
  intro rho0Bar gamma0Bar b3 Om0
  have hcc : (cBar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hsc : (sigmaBar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hr0c : (rho0Bar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
  have hg0c : (gamma0Bar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hc hr0)
  set qC : ℂ := 1 - (phi : ℂ)
  set gA : ℝ := cBar * rhoA
  set gB : ℝ := cBar * rhoB
  set g0 : ℝ := phi * gA + (1 - phi) * gB
  set mS : ℂ := -((vm * g0 : ℝ) : ℂ) / (2 * sigmaBar)
  set w0 : ℂ := Om0 - vm * kappa
  set dA2_0 : ℂ := mS ^ 2 + Complex.I * gA * w0 / sigmaBar
  set dB2_0 : ℂ := mS ^ 2 + Complex.I * gB * w0 / sigmaBar
  set L : ℂ := mS * phi + mS * qC + Complex.I * kappa
  set uA : ℂ := Complex.I * gA / sigmaBar
  set uB : ℂ := Complex.I * gB / sigmaBar
  set linC : ℂ := -(sigmaBar * sigmaBar * (2 * dA2_0 * uA * (phi : ℂ) ^ 4 / 12 +
      2 * dB2_0 * uB * qC ^ 4 / 12 +
      (dA2_0 * uB + dB2_0 * uA) * (phi : ℂ) ^ 2 * qC ^ 2 / 2)) -
    ((dA2_0 * (sigmaBar : ℂ) ^ 2 + dB2_0 * (sigmaBar : ℂ) ^ 2) *
        (uA * (phi : ℂ) ^ 2 + uB * qC ^ 2) +
      (uA * (sigmaBar : ℂ) ^ 2 + uB * (sigmaBar : ℂ) ^ 2) *
        (dA2_0 * (phi : ℂ) ^ 2 + dB2_0 * qC ^ 2)) * phi * qC / 6
  set quadC : ℂ := -(sigmaBar * sigmaBar * (uA ^ 2 * (phi : ℂ) ^ 4 / 12 +
      uB ^ 2 * qC ^ 4 / 12 + uA * uB * (phi : ℂ) ^ 2 * qC ^ 2 / 2)) -
    (uA * (sigmaBar : ℂ) ^ 2 + uB * (sigmaBar : ℂ) ^ 2) * phi * qC *
      (uA * (phi : ℂ) ^ 2 + uB * qC ^ 2) / 6
  refine ⟨quadC, (sigmaBar : ℂ) * kappa ^ 2 * ((cBar / rho0Bar) * b3 : ℝ) * Complex.I +
    linC - Om0 * quadC, fun Om ↦ ?_⟩
  intro rem2
  have hdA_step : mS ^ 2 + Complex.I * gA * (Om - vm * kappa) / sigmaBar =
      dA2_0 + (Om - Om0) * uA := by dsimp only [dA2_0, uA, w0]; ring
  have hdB_step : mS ^ 2 + Complex.I * gB * (Om - vm * kappa) / sigmaBar =
      dB2_0 + (Om - Om0) * uB := by dsimp only [dB2_0, uB, w0]; ring
  have hrem_split : (sigmaBar : ℂ) * rem2 =
      (sigmaBar : ℂ) * (kappa ^ 2 * ((vm ^ 2 * (cBar ^ 2 / sigmaBar) * b3 : ℝ) -
        2 * vm * (cBar / rho0Bar) * b3 * Complex.I * kappa +
        ((cBar / rho0Bar) * b3 : ℝ) * Complex.I * Om0)) +
      (Om - Om0) * ((sigmaBar : ℂ) * kappa ^ 2 * ((cBar / rho0Bar) * b3 : ℝ) * Complex.I) := by
    dsimp only [rem2]; ring
  have hat0 : (sigmaBar : ℂ) * (kappa ^ 2 * ((vm ^ 2 * (cBar ^ 2 / sigmaBar) * b3 : ℝ) -
        2 * vm * (cBar / rho0Bar) * b3 * Complex.I * kappa +
        ((cBar / rho0Bar) * b3 : ℝ) * Complex.I * Om0)) +
      ((sigmaBar : ℂ) * sigmaBar * (L ^ 4 / 12 - dA2_0 ^ 2 * (phi : ℂ) ^ 4 / 12 -
          dB2_0 ^ 2 * qC ^ 4 / 12 -
          dA2_0 * dB2_0 * (phi : ℂ) ^ 2 * qC ^ 2 / 2) -
        (dA2_0 * (sigmaBar : ℂ) ^ 2 + dB2_0 * (sigmaBar : ℂ) ^ 2) * phi * qC *
          (dA2_0 * (phi : ℂ) ^ 2 + dB2_0 * qC ^ 2) / 6) = 0 := by
    have hr0_eq : (rho0Bar : ℂ) = phi * rhoA + (1 - phi) * rhoB := by
      dsimp only [rho0Bar]; push_cast; rfl
    have hb3_eq : (b3 : ℂ) = (rhoA - rhoB) ^ 2 * (1 - phi) ^ 2 * phi ^ 2 / 12 := by
      dsimp only [b3]; push_cast; rfl
    have hOm0_eq : Om0 = Complex.I * ((sigmaBar : ℂ) / (cBar * rho0Bar)) * kappa ^ 2 := by
      dsimp only [Om0, gamma0Bar]; push_cast; rfl
    have hat0_abs : ∀ (c s rA rB vm p q k r0 : ℂ), c ≠ 0 → s ≠ 0 → r0 ≠ 0 →
        q = 1 - p → r0 = p * rA + q * rB →
        let mS' := -(vm * (c * r0)) / (2 * s)
        let Om0' := Complex.I * (s / (c * r0)) * k ^ 2; let w0' := Om0' - vm * k
        let dA2 := mS' ^ 2 + Complex.I * (c * rA) * w0' / s
        let dB2 := mS' ^ 2 + Complex.I * (c * rB) * w0' / s
        let L' := mS' * p + mS' * q + Complex.I * k
        let b3' := (rA - rB) ^ 2 * q ^ 2 * p ^ 2 / 12
        s * (k ^ 2 * (vm ^ 2 * (c ^ 2 / s) * b3' - 2 * vm * (c / r0) * b3' * Complex.I * k +
            (c / r0 * b3') * Complex.I * Om0')) +
          (s * s * (L' ^ 4 / 12 - dA2 ^ 2 * p ^ 4 / 12 - dB2 ^ 2 * q ^ 4 / 12 -
              dA2 * dB2 * p ^ 2 * q ^ 2 / 2) -
            (dA2 * s ^ 2 + dB2 * s ^ 2) * p * q * (dA2 * p ^ 2 + dB2 * q ^ 2) / 6) = 0 := by
      intro c s rA rB vm p q k r0 hc' hs' hr0' hq hr0eq
      have hI2' : Complex.I ^ 2 = -1 := Complex.I_sq
      have hpoly : s * (k ^ 2 * (vm ^ 2 * (c ^ 2 / s) * ((rA - rB) ^ 2 * q ^ 2 * p ^ 2 / 12) -
              2 * vm * (c / r0) * ((rA - rB) ^ 2 * q ^ 2 * p ^ 2 / 12) * Complex.I * k +
              (c / r0 * ((rA - rB) ^ 2 * q ^ 2 * p ^ 2 / 12)) * Complex.I *
                (Complex.I * (s / (c * r0)) * k ^ 2))) +
          (s * s * ((-(vm * (c * r0)) / (2 * s) * p + -(vm * (c * r0)) / (2 * s) * q +
                Complex.I * k) ^ 4 / 12 -
              ((-(vm * (c * r0)) / (2 * s)) ^ 2 + Complex.I * (c * rA) *
                (Complex.I * (s / (c * r0)) * k ^ 2 - vm * k) / s) ^ 2 * p ^ 4 / 12 -
              ((-(vm * (c * r0)) / (2 * s)) ^ 2 + Complex.I * (c * rB) *
                (Complex.I * (s / (c * r0)) * k ^ 2 - vm * k) / s) ^ 2 * q ^ 4 / 12 -
              ((-(vm * (c * r0)) / (2 * s)) ^ 2 + Complex.I * (c * rA) *
                (Complex.I * (s / (c * r0)) * k ^ 2 - vm * k) / s) *
                ((-(vm * (c * r0)) / (2 * s)) ^ 2 + Complex.I * (c * rB) *
                (Complex.I * (s / (c * r0)) * k ^ 2 - vm * k) / s) *
                p ^ 2 * q ^ 2 / 2) -
            (((-(vm * (c * r0)) / (2 * s)) ^ 2 + Complex.I * (c * rA) *
                (Complex.I * (s / (c * r0)) * k ^ 2 - vm * k) / s) * s ^ 2 +
              ((-(vm * (c * r0)) / (2 * s)) ^ 2 + Complex.I * (c * rB) *
                (Complex.I * (s / (c * r0)) * k ^ 2 - vm * k) / s) * s ^ 2) * p * q *
              (((-(vm * (c * r0)) / (2 * s)) ^ 2 + Complex.I * (c * rA) *
                (Complex.I * (s / (c * r0)) * k ^ 2 - vm * k) / s) * p ^ 2 +
              ((-(vm * (c * r0)) / (2 * s)) ^ 2 + Complex.I * (c * rB) *
                (Complex.I * (s / (c * r0)) * k ^ 2 - vm * k) / s) * q ^ 2) / 6) =
          (Complex.I ^ 2 + 1) * (k ^ 2 * p ^ 2 * q ^ 2 * (rA - rB) ^ 2 *
            (Complex.I * k * s - c * vm * r0) ^ 2 / (12 * r0 ^ 2)) := by
        field_simp
        rw [hr0eq, hq]
        ring
      dsimp only
      rw [hpoly, hI2']
      ring
    have hg0_eq' : ((phi : ℂ) * (cBar * rhoA) + (1 - phi) * (cBar * rhoB)) = cBar * rho0Bar := by
      rw [hr0_eq]; ring
    dsimp only [dA2_0, dB2_0, L, mS, g0, gA, gB, w0, qC]
    push_cast; rw [hOm0_eq, hb3_eq, hg0_eq']
    exact hat0_abs cBar sigmaBar rhoA rhoB vm phi (1 - phi) kappa rho0Bar hcc hsc hr0c
      rfl (by rw [hr0_eq])
  have hbr4 := brPolyCoeff4_def sigmaBar sigmaBar (cBar * rhoA) (cBar * rhoB) vm phi kappa
    (Om - vm * kappa)
  dsimp only at hbr4
  rw [hbr4]
  dsimp only [gA, gB, g0, mS] at hdA_step hdB_step ⊢
  rw [hdA_step, hdB_step, hrem_split, Complex.ofReal_sub, Complex.ofReal_one]
  exact poly4_diff_quad_factor
    ((sigmaBar : ℂ) * (kappa ^ 2 * ((vm ^ 2 * (cBar ^ 2 / sigmaBar) * b3 : ℝ) -
      2 * vm * (cBar / rho0Bar) * b3 * Complex.I * kappa +
      ((cBar / rho0Bar) * b3 : ℝ) * Complex.I * Om0)))
    (L ^ 4 / 12) dA2_0 dB2_0 uA uB sigmaBar sigmaBar phi qC Om0 Om linC quadC hat0 rfl rfl
    ((sigmaBar : ℂ) * kappa ^ 2 * ((cBar / rho0Bar) * b3 : ℝ) * Complex.I)

/-- Second-order Model 2 Floquet-Bloch Taylor validation (Section 6.2, L974):
for constant $\bar\sigma > 0$, $\bar c > 0$, $\bar\rho_A, \bar\rho_B > 0$, and $\varphi \in (0, 1)$,
evaluating the exact $4 \times 4$ Model 2 Floquet-Bloch determinant
`floquetMatrixModel2 sigmaBar sigmaBar (cBar * rhoA) (cBar * rhoB) ...` at
$\tilde\Omega = \Omega_{\mathrm{adv}}(\kappa) - v_m\kappa$ (`advDispersionOmega`)
annihilates both the $O(h^2)$ and $O(h^4)$ Taylor terms, giving
$$\left|\det \boldsymbol{M}_2(\kappa, \Omega_{\mathrm{adv}}(\kappa) - v_m\kappa)\right| \le
C |h|^6 \qquad \text{for all } |h| \le 1.$$ -/
theorem det_floquetMatrixModel2_effectiveDispersion_bound
    {cBar sigmaBar rhoA rhoB phi : ℝ}
    (hc : 0 < cBar) (hs : 0 < sigmaBar) (hρA : 0 < rhoA) (hρB : 0 < rhoB)
    (hphi0 : 0 < phi) (hphi1 : phi < 1) (vm kappa : ℝ) :
    let rho0Bar : ℝ := phi * rhoA + (1 - phi) * rhoB
    let gamma0Bar : ℝ := cBar * rho0Bar
    let b3 : ℝ := (rhoA - rhoB) ^ 2 * (1 - phi) ^ 2 * phi ^ 2 / 12
    let Om : ℝ → ℂ := fun h ↦ advDispersionOmega cBar gamma0Bar sigmaBar rho0Bar vm h b3 kappa
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, |h| ≤ 1 →
      ‖(floquetMatrixModel2 sigmaBar sigmaBar (cBar * rhoA) (cBar * rhoB) vm phi h kappa
          (movingFrameOmega vm kappa (Om h))).det‖ ≤ C * |h| ^ 6 := by
  intro rho0Bar gamma0Bar b3 Om
  have hρ0 : 0 < rho0Bar := add_pos (mul_pos hphi0 hρA) (mul_pos (sub_pos.mpr hphi1) hρB)
  have hγ0 : 0 < gamma0Bar := mul_pos hc hρ0
  have hb3 : 0 ≤ b3 := by dsimp only [b3]; positivity
  set R_Om : ℝ :=
    2 * |vm| * (cBar / rho0Bar) * b3 * |kappa| ^ 3 / gamma0Bar +
      (sigmaBar + vm ^ 2 * (cBar ^ 2 / sigmaBar) * b3) * kappa ^ 2 / gamma0Bar
  set R_w : ℝ := R_Om + |vm * kappa|
  have hOm_bnd : ∀ h : ℝ, |h| ≤ 1 → ‖Om h‖ ≤ R_Om := by
    intro h hh1
    have hh2 : h ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one h).mpr hh1
    have hden : gamma0Bar ≤ gamma0Bar + h ^ 2 * (cBar / rho0Bar) * b3 * kappa ^ 2 :=
      le_add_of_nonneg_right (by positivity)
    have hden_pos : 0 < gamma0Bar + h ^ 2 * (cBar / rho0Bar) * b3 * kappa ^ 2 := by positivity
    have hre : |(Om h).re| ≤
        2 * |vm| * (cBar / rho0Bar) * b3 * |kappa| ^ 3 / gamma0Bar := by
      rw [advDispersionOmega_re, abs_div, abs_of_pos hden_pos]
      refine div_le_div₀ (by positivity) ?_ hγ0 hden
      simp only [abs_mul, abs_pow, abs_of_pos (two_pos : (0 : ℝ) < 2),
        abs_of_pos (div_pos hc hρ0), abs_of_nonneg hb3, sq_abs]
      calc 2 * h ^ 2 * |vm| * (cBar / rho0Bar) * b3 * |kappa| ^ 3
          ≤ 2 * 1 * |vm| * (cBar / rho0Bar) * b3 * |kappa| ^ 3 := by gcongr
        _ = 2 * |vm| * (cBar / rho0Bar) * b3 * |kappa| ^ 3 := by ring
    have him : |(Om h).im| ≤
        (sigmaBar + vm ^ 2 * (cBar ^ 2 / sigmaBar) * b3) * kappa ^ 2 / gamma0Bar := by
      rw [advDispersionOmega_im, abs_div, abs_of_pos hden_pos]
      refine div_le_div₀ (by positivity) ?_ hγ0 hden
      rw [abs_of_nonneg (by positivity)]
      calc (sigmaBar + h ^ 2 * vm ^ 2 * (cBar ^ 2 / sigmaBar) * b3) * kappa ^ 2
          ≤ (sigmaBar + 1 * vm ^ 2 * (cBar ^ 2 / sigmaBar) * b3) * kappa ^ 2 := by gcongr
        _ = (sigmaBar + vm ^ 2 * (cBar ^ 2 / sigmaBar) * b3) * kappa ^ 2 := by ring
    exact (Complex.norm_le_abs_re_add_abs_im (Om h)).trans (add_le_add hre him)
  set wT : ℝ → ℂ := fun h ↦ movingFrameOmega vm kappa (Om h)
  have hw_bnd : ∀ h : ℝ, |h| ≤ 1 → ‖wT h‖ ≤ R_w := fun h hh1 ↦ by
    dsimp only [wT]; rw [movingFrameOmega_def]
    refine (norm_sub_le _ _).trans (add_le_add (hOm_bnd h hh1) ?_)
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul]
  set Om0 : ℂ := Complex.I * ((sigmaBar / gamma0Bar : ℝ) : ℂ) * kappa ^ 2
  have hbnd_rem : ∀ h : ℝ, |h| ≤ 1 →
      ‖kappa ^ 2 * ((vm ^ 2 * (cBar ^ 2 / sigmaBar) * b3 : ℝ) -
        2 * vm * (cBar / rho0Bar) * b3 * Complex.I * kappa +
        ((cBar / rho0Bar) * b3 : ℝ) * Complex.I * Om h)‖ ≤
        kappa ^ 2 * (vm ^ 2 * (cBar ^ 2 / sigmaBar) * b3 +
          2 * |vm| * (cBar / rho0Bar) * b3 * |kappa| + (cBar / rho0Bar) * b3 * R_Om) := by
    intro h hh1
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_div, Complex.norm_ofNat,
        Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hc, abs_of_pos hρ0, abs_of_nonneg hb3, mul_one]
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (div_pos hc hρ0).le hb3), mul_one]
      exact mul_le_mul_of_nonneg_left (hOm_bnd h hh1) (by positivity)
  set R_rem : ℝ :=
    kappa ^ 2 * (vm ^ 2 * (cBar ^ 2 / sigmaBar) * b3 +
      2 * |vm| * (cBar / rho0Bar) * b3 * |kappa| + (cBar / rho0Bar) * b3 * R_Om)
  obtain ⟨A1, A2, hpoly_all⟩ :=
    brPolyCoeff4_model2_diff hc.ne' hs.ne' vm phi kappa hρ0.ne'
  set C24 : ℝ := (R_rem / gamma0Bar) * (‖A1‖ * R_Om + ‖A2‖)
  have h24_bnd : ∀ h : ℝ, |h| ≤ 1 →
      ‖brPolyCoeff2 sigmaBar sigmaBar (cBar * rhoA) (cBar * rhoB) vm phi kappa (wT h) *
          (h : ℂ) ^ 2 +
        brPolyCoeff4 sigmaBar sigmaBar (cBar * rhoA) (cBar * rhoB) vm phi kappa (wT h) *
          (h : ℂ) ^ 4‖ ≤ C24 * |h| ^ 6 := by
    intro h hh1
    set rem2 : ℂ := kappa ^ 2 * ((vm ^ 2 * (cBar ^ 2 / sigmaBar) * b3 : ℝ) -
      2 * vm * (cBar / rho0Bar) * b3 * Complex.I * kappa +
      ((cBar / rho0Bar) * b3 : ℝ) * Complex.I * Om h)
    have hdenom : gamma0Bar + h ^ 2 * (cBar / rho0Bar) * b3 * kappa ^ 2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg hγ0 (by positivity)).ne'
    have hdisp : Complex.I * gamma0Bar * Om h + (sigmaBar : ℂ) * kappa ^ 2 =
        -(h : ℂ) ^ 2 * rem2 := by
      have hp := dispersionAdvSigmaOne_iff.mp
        ((dispersionAdvSigmaOne_re_im (cBar := cBar) (gamma0Bar := gamma0Bar)
          (sigmaBar := sigmaBar) (rho0Bar := rho0Bar) (vm := vm) (h := h)
          (beta3Val := b3) (Omega := Om h) (kappa := kappa) hdenom).mpr
          ⟨by rw [advDispersionOmega_re], by rw [advDispersionOmega_im]⟩)
      dsimp only [rem2]
      push_cast at hp ⊢
      linear_combination hp
    have hdiff_Om : Om h - Om0 = -((h : ℂ) ^ 2 * rem2) / (Complex.I * gamma0Bar) := by
      have hγ0c : (gamma0Bar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ0.ne'
      have hIc : Complex.I * (gamma0Bar : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hγ0c
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have h1 : Complex.I * gamma0Bar * (Om h - Om0) = -(h : ℂ) ^ 2 * rem2 := by
        dsimp only [Om0]; rw [Complex.ofReal_div]
        field_simp [hγ0c]
        linear_combination hdisp - (sigmaBar : ℂ) * kappa ^ 2 * hI2
      field_simp; linear_combination h1
    have hc2 : brPolyCoeff2 sigmaBar sigmaBar (cBar * rhoA) (cBar * rhoB) vm phi kappa (wT h) =
        (sigmaBar : ℂ) * (h : ℂ) ^ 2 * rem2 := by
      dsimp only [wT]; rw [movingFrameOmega_def, brPolyCoeff2_model2 hs.ne', hdisp]; ring
    have hpoly_h : (sigmaBar : ℂ) * rem2 +
        brPolyCoeff4 sigmaBar sigmaBar (cBar * rhoA) (cBar * rhoB) vm phi kappa (wT h) =
        (Om h - Om0) * (A1 * Om h + A2) := by
      dsimp only [wT]; rw [movingFrameOmega_def]; exact hpoly_all (Om h)
    have hsum_eq :
        brPolyCoeff2 sigmaBar sigmaBar (cBar * rhoA) (cBar * rhoB) vm phi kappa (wT h) *
            (h : ℂ) ^ 2 +
          brPolyCoeff4 sigmaBar sigmaBar (cBar * rhoA) (cBar * rhoB) vm phi kappa (wT h) *
            (h : ℂ) ^ 4 =
        (h : ℂ) ^ 4 * ((Om h - Om0) * (A1 * Om h + A2)) := by
      rw [← hpoly_h, hc2]; ring
    rw [hsum_eq, hdiff_Om]
    simp only [norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_real, Complex.norm_I,
      Real.norm_eq_abs, one_mul, abs_of_pos hγ0]
    have hA_bnd : ‖A1 * Om h + A2‖ ≤ ‖A1‖ * R_Om + ‖A2‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hOm_bnd h hh1) (norm_nonneg _)
    calc |h| ^ 4 * (|h| ^ 2 * ‖rem2‖ / gamma0Bar * ‖A1 * Om h + A2‖)
        ≤ |h| ^ 4 * (|h| ^ 2 * R_rem / gamma0Bar * (‖A1‖ * R_Om + ‖A2‖)) := by
          gcongr; exact hbnd_rem h hh1
      _ = C24 * |h| ^ 6 := by dsimp only [C24]; ring
  exact det_floquetMatrixModel2_pow_bound hs.ne' hs.ne' (cBar * rhoA) (cBar * rhoB) vm phi
    kappa wT le_rfl (by positivity) hw_bnd h24_bnd

end FloquetAsymptotics

end Papers.arxiv_2407_08456
