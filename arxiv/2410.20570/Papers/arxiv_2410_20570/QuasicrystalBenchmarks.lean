module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Benzi, Daniele La Pegna, Paolo
   Maria Mariano, "Spectra and pseudospectra in the evaluation of material stability in phase
   field schemes", arXiv:2410.20570 (v3), https://arxiv.org/abs/2410.20570. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20570.Constitutive
public import Papers.arxiv_2410_20570.QuasicrystalRouthHurwitz

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Al-Pd-Mn Quasicrystal Spectral Benchmarks and Thresholds

SI-unit icosahedral Al-Pd-Mn quasicrystal carriers and Section 7 spectral benchmarks of Benzi, La
Pegna, and Mariano (`arXiv:2410.20570v3`, `MB_DLP_PMM.tex` lines 882–1201): Section 7.1 (no
self-action, Table 1), Section 7.2 (conservative self-action, Table 2, and simple-body limit),
Sections 7.3–7.4 (dissipative and complete $9 \times 9$ spectra, Tables 3–6), Errata Note 4
(spectral radius vs. spectral abscissa at line 1044), and Errata Note 5 (static zero-eigenvalue
vs. Hopf transition at line 1177), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_20570.alPdMnRho`, `alPdMnSIModuli`,
  `alPdMnSIModuli_isStrictlyPositiveModuli`, `alPdMnWaveMatrix6NoSelf`,
  `alPdMnWaveMatrix6Conservative`, `alPdMnWaveMatrix9Dissipative`, `alPdMnWaveMatrix9Complete`:
  SI-scaled Al-Pd-Mn carriers.
- `Papers.arxiv_2410_20570.alPdMn_noSelf_isSpectrallyStable_iff`,
  `alPdMn_noSelf_table1_stability_and_instability`: Section 7.1 thresholds and Table 1 bounds.
- `Papers.arxiv_2410_20570.alPdMn_conservative_isSpectrallyStable_iff`,
  `alPdMn_conservative_stable_for_all_k0`, `alPdMn_conservative_thresholds`,
  `alPdMn_conservative_tendsto_simpleBody`: Section 7.2 thresholds and limits.
- `Papers.arxiv_2410_20570.alPdMn_dissipative_table3_stability`,
  `alPdMn_table4_real_root_bounds`, `alPdMn_complete_table5_table6_stability`: Sections 7.3–7.4
  eigenvalue localization and Tables 3–6 benchmarks.
- `Papers.arxiv_2410_20570.alPdMn_spectralRadius_not_tendsto_zero_phi_atTop`,
  `alPdMn_k0_001_transition_real_not_hopf`: formal disproofs for Errata Notes 4 and 5.

## Source correspondence

- `MB_DLP_PMM.tex` (`arXiv:2410.20570v3`), Section 7 (lines 882–1201, Tables 1–6), and
  `README.md#formalization-notes` Notes 4–5.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_20570

open Filter Matrix Polynomial Set
open scoped Topology

/-! ### SI Al-Pd-Mn Quasicrystal Carriers -/

/-- Mass density $\rho = 5100\ \mathrm{kg/m^3}$ of icosahedral Al-Pd-Mn (`MB_DLP_PMM.tex`,
line 889). -/
def alPdMnRho : ℝ := 5100

theorem alPdMnRho_def : alPdMnRho = 5100 := by rfl

@[simp]
theorem alPdMnRho_eq : alPdMnRho = 5100 := by rfl

/-- SI-unit (`Pa = N/m^2`) icosahedral Al-Pd-Mn constitutive moduli parameterized in `GPa`. -/
def alPdMnSIModuli (chiGPa alphaGPa k0GPa : ℝ) : ElasticPhasonModuli :=
  let g := icosahedralAlPdMnModuli chiGPa alphaGPa k0GPa
  { lam := (10 ^ 9 : ℝ) * g.lam
    mu := (10 ^ 9 : ℝ) * g.mu
    k0 := (10 ^ 9 : ℝ) * g.k0
    k1 := (10 ^ 9 : ℝ) * g.k1
    k2 := (10 ^ 9 : ℝ) * g.k2
    k2Prime := (10 ^ 9 : ℝ) * g.k2Prime
    k3 := (10 ^ 9 : ℝ) * g.k3
    k3Prime := (10 ^ 9 : ℝ) * g.k3Prime }

theorem alPdMnSIModuli_def (chiGPa alphaGPa k0GPa : ℝ) :
    alPdMnSIModuli chiGPa alphaGPa k0GPa =
      { lam := (10 ^ 9 : ℝ) * (icosahedralAlPdMnModuli chiGPa alphaGPa k0GPa).lam
        mu := (10 ^ 9 : ℝ) * (icosahedralAlPdMnModuli chiGPa alphaGPa k0GPa).mu
        k0 := (10 ^ 9 : ℝ) * (icosahedralAlPdMnModuli chiGPa alphaGPa k0GPa).k0
        k1 := (10 ^ 9 : ℝ) * (icosahedralAlPdMnModuli chiGPa alphaGPa k0GPa).k1
        k2 := (10 ^ 9 : ℝ) * (icosahedralAlPdMnModuli chiGPa alphaGPa k0GPa).k2
        k2Prime := (10 ^ 9 : ℝ) * (icosahedralAlPdMnModuli chiGPa alphaGPa k0GPa).k2Prime
        k3 := (10 ^ 9 : ℝ) * (icosahedralAlPdMnModuli chiGPa alphaGPa k0GPa).k3
        k3Prime := (10 ^ 9 : ℝ) * (icosahedralAlPdMnModuli chiGPa alphaGPa k0GPa).k3Prime } := by
  rfl

@[simp]
theorem alPdMnSIModuli_lam (chiGPa alphaGPa k0GPa : ℝ) :
    (alPdMnSIModuli chiGPa alphaGPa k0GPa).lam = (10 ^ 9 : ℝ) * 85 := by
  norm_num [alPdMnSIModuli]

@[simp]
theorem alPdMnSIModuli_mu (chiGPa alphaGPa k0GPa : ℝ) :
    (alPdMnSIModuli chiGPa alphaGPa k0GPa).mu = (10 ^ 9 : ℝ) * 65 := by
  norm_num [alPdMnSIModuli]

@[simp]
theorem alPdMnSIModuli_k0 (chiGPa alphaGPa k0GPa : ℝ) :
    (alPdMnSIModuli chiGPa alphaGPa k0GPa).k0 = (10 ^ 9 : ℝ) * k0GPa := by
  simp only [alPdMnSIModuli, icosahedralAlPdMnModuli_k0]

@[simp]
theorem alPdMnSIModuli_k1 (chiGPa alphaGPa k0GPa : ℝ) :
    (alPdMnSIModuli chiGPa alphaGPa k0GPa).k1 = 0 := by
  norm_num [alPdMnSIModuli]

@[simp]
theorem alPdMnSIModuli_k2 (chiGPa alphaGPa k0GPa : ℝ) :
    (alPdMnSIModuli chiGPa alphaGPa k0GPa).k2 = (10 ^ 9 : ℝ) * (319 / 10000) := by
  norm_num [alPdMnSIModuli]

@[simp]
theorem alPdMnSIModuli_k2Prime (chiGPa alphaGPa k0GPa : ℝ) :
    (alPdMnSIModuli chiGPa alphaGPa k0GPa).k2Prime = (10 ^ 9 : ℝ) * (121 / 10000) := by
  norm_num [alPdMnSIModuli]

theorem alPdMnSIModuli_zeta (chiGPa alphaGPa k0GPa : ℝ) :
    (alPdMnSIModuli chiGPa alphaGPa k0GPa).zeta = (10 ^ 9 : ℝ) * (44 / 1000) := by
  norm_num [alPdMnSIModuli]

theorem alPdMnSIModuli_gamma (chiGPa alphaGPa k0GPa : ℝ) :
    (alPdMnSIModuli chiGPa alphaGPa k0GPa).gamma = (10 ^ 9 : ℝ) * (198 / 10000) := by
  norm_num [alPdMnSIModuli]

theorem alPdMnSIModuli_chi (chiGPa alphaGPa k0GPa : ℝ) :
    (alPdMnSIModuli chiGPa alphaGPa k0GPa).chi = (10 ^ 9 : ℝ) * chiGPa := by
  simp only [alPdMnSIModuli, ElasticPhasonModuli.chi_def, icosahedralAlPdMnModuli_k3Prime]
  ring

theorem alPdMnSIModuli_alpha (chiGPa alphaGPa k0GPa : ℝ) :
    (alPdMnSIModuli chiGPa alphaGPa k0GPa).alpha = (10 ^ 9 : ℝ) * alphaGPa := by
  simp only [alPdMnSIModuli, ElasticPhasonModuli.alpha_def, icosahedralAlPdMnModuli_k3,
    icosahedralAlPdMnModuli_k3Prime]
  ring

/-- SI Al-Pd-Mn moduli satisfy `IsStrictlyPositiveModuli` for `k0GPa ≥ 0`, `alphaGPa = 0`, and
`|chiGPa| < √(65 * 0.0319)`. -/
theorem alPdMnSIModuli_isStrictlyPositiveModuli {chiGPa k0GPa : ℝ} (hk0 : 0 ≤ k0GPa)
    (hchi : |chiGPa| < Real.sqrt (65 * (319 / 10000))) :
    IsStrictlyPositiveModuli (alPdMnSIModuli chiGPa 0 k0GPa) := by
  have hbase := isStrictlyPositiveModuli_icosahedralAlPdMnModuli_alpha_zero hk0 hchi
  rw [isStrictlyPositiveModuli_iff] at hbase ⊢
  rcases hbase with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hc : (0 : ℝ) < 10 ^ 9 := by positivity
  simp only [alPdMnSIModuli, icosahedralAlPdMnModuli_mu, icosahedralAlPdMnModuli_k2,
    icosahedralAlPdMnModuli_lam, icosahedralAlPdMnModuli_k1, icosahedralAlPdMnModuli_k2Prime,
    icosahedralAlPdMnModuli_k0, icosahedralAlPdMnModuli_k3, icosahedralAlPdMnModuli_k3Prime] at *
  have hm1 : (10 ^ 9 : ℝ) * 65 * ((10 ^ 9 : ℝ) * (319 / 10000)) =
      (10 ^ 9 : ℝ) ^ 2 * (65 * (319 / 10000)) := by ring
  have hm2 : (2 * ((10 ^ 9 : ℝ) * 65) + 3 * ((10 ^ 9 : ℝ) * 85)) *
      (2 * ((10 ^ 9 : ℝ) * (319 / 10000)) + 3 * ((10 ^ 9 : ℝ) * 0)) =
      (10 ^ 9 : ℝ) ^ 2 * ((2 * 65 + 3 * 85) * (2 * (319 / 10000) + 3 * 0)) := by ring
  refine ⟨mul_pos hc h1, mul_pos hc h2, by nlinarith, by nlinarith, mul_pos hc h5,
    mul_nonneg hc.le h6, ?_, ?_⟩
  · rw [show (10 ^ 9 : ℝ) * (2 * chiGPa) = 10 ^ 9 * (2 * chiGPa) by ring, abs_mul,
      abs_of_pos hc, hm1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]
    nlinarith
  · rw [show 3 * ((10 ^ 9 : ℝ) * (0 - chiGPa)) + (10 ^ 9 : ℝ) * (2 * chiGPa) =
        10 ^ 9 * (3 * (0 - chiGPa) + 2 * chiGPa) by ring, abs_mul, abs_of_pos hc, hm2,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]
    nlinarith

/-- SI $6 \times 6$ wave matrix without phason self-action (`Section 7.1`). -/
def alPdMnWaveMatrix6NoSelf (chiGPa alphaGPa k : ℝ) (n : Vec3) : Mat6 :=
  let m := alPdMnSIModuli chiGPa alphaGPa 0
  waveMatrix6 (stiffnessNoSelf m.lam m.mu m.zeta m.gamma m.chi m.alpha alPdMnRho k n)

theorem alPdMnWaveMatrix6NoSelf_def (chiGPa alphaGPa k : ℝ) (n : Vec3) :
    alPdMnWaveMatrix6NoSelf chiGPa alphaGPa k n =
      waveMatrix6
        (stiffnessNoSelf (alPdMnSIModuli chiGPa alphaGPa 0).lam
          (alPdMnSIModuli chiGPa alphaGPa 0).mu (alPdMnSIModuli chiGPa alphaGPa 0).zeta
          (alPdMnSIModuli chiGPa alphaGPa 0).gamma (alPdMnSIModuli chiGPa alphaGPa 0).chi
          (alPdMnSIModuli chiGPa alphaGPa 0).alpha alPdMnRho k n) := by rfl

/-- SI $6 \times 6$ wave matrix with purely conservative self-action (`Section 7.2`). -/
def alPdMnWaveMatrix6Conservative (chiGPa alphaGPa k0GPa k : ℝ) (n : Vec3) : Mat6 :=
  let m := alPdMnSIModuli chiGPa alphaGPa k0GPa
  waveMatrix6
    (stiffnessConservative m.lam m.mu m.zeta m.gamma m.chi m.alpha m.k0 alPdMnRho k n)

theorem alPdMnWaveMatrix6Conservative_def (chiGPa alphaGPa k0GPa k : ℝ) (n : Vec3) :
    alPdMnWaveMatrix6Conservative chiGPa alphaGPa k0GPa k n =
      waveMatrix6
        (stiffnessConservative (alPdMnSIModuli chiGPa alphaGPa k0GPa).lam
          (alPdMnSIModuli chiGPa alphaGPa k0GPa).mu
          (alPdMnSIModuli chiGPa alphaGPa k0GPa).zeta
          (alPdMnSIModuli chiGPa alphaGPa k0GPa).gamma
          (alPdMnSIModuli chiGPa alphaGPa k0GPa).chi
          (alPdMnSIModuli chiGPa alphaGPa k0GPa).alpha
          (alPdMnSIModuli chiGPa alphaGPa k0GPa).k0 alPdMnRho k n) := by rfl

/-- SI $9 \times 9$ wave-diffusion matrix with purely dissipative self-action (`Section 7.3`). -/
def alPdMnWaveMatrix9Dissipative (chiGPa alphaGPa ς k : ℝ) (n : Vec3) : Mat9 :=
  let m := alPdMnSIModuli chiGPa alphaGPa 0
  waveMatrix9Dissipative m.lam m.mu m.zeta m.gamma m.chi m.alpha alPdMnRho ς k n

theorem alPdMnWaveMatrix9Dissipative_def (chiGPa alphaGPa ς k : ℝ) (n : Vec3) :
    alPdMnWaveMatrix9Dissipative chiGPa alphaGPa ς k n =
      waveMatrix9Dissipative (alPdMnSIModuli chiGPa alphaGPa 0).lam
        (alPdMnSIModuli chiGPa alphaGPa 0).mu (alPdMnSIModuli chiGPa alphaGPa 0).zeta
        (alPdMnSIModuli chiGPa alphaGPa 0).gamma (alPdMnSIModuli chiGPa alphaGPa 0).chi
        (alPdMnSIModuli chiGPa alphaGPa 0).alpha alPdMnRho ς k n := by rfl

/-- SI $9 \times 9$ wave-diffusion matrix with complete self-action (`Section 7.4`). -/
def alPdMnWaveMatrix9Complete (chiGPa alphaGPa k0GPa ς k : ℝ) (n : Vec3) : Mat9 :=
  let m := alPdMnSIModuli chiGPa alphaGPa k0GPa
  waveMatrix9Complete m.lam m.mu m.zeta m.gamma m.chi m.alpha m.k0 alPdMnRho ς k n

theorem alPdMnWaveMatrix9Complete_def (chiGPa alphaGPa k0GPa ς k : ℝ) (n : Vec3) :
    alPdMnWaveMatrix9Complete chiGPa alphaGPa k0GPa ς k n =
      waveMatrix9Complete (alPdMnSIModuli chiGPa alphaGPa k0GPa).lam
        (alPdMnSIModuli chiGPa alphaGPa k0GPa).mu (alPdMnSIModuli chiGPa alphaGPa k0GPa).zeta
        (alPdMnSIModuli chiGPa alphaGPa k0GPa).gamma (alPdMnSIModuli chiGPa alphaGPa k0GPa).chi
        (alPdMnSIModuli chiGPa alphaGPa k0GPa).alpha
        (alPdMnSIModuli chiGPa alphaGPa k0GPa).k0 alPdMnRho ς k n := by rfl

@[simp]
theorem alPdMnWaveMatrix9Complete_zero (chiGPa alphaGPa ς k : ℝ) (n : Vec3) :
    alPdMnWaveMatrix9Complete chiGPa alphaGPa 0 ς k n =
      alPdMnWaveMatrix9Dissipative chiGPa alphaGPa ς k n := by
  simp only [alPdMnWaveMatrix9Complete_def, alPdMnWaveMatrix9Dissipative_def, alPdMnSIModuli_k0,
    mul_zero, waveMatrix9Complete_zero, alPdMnSIModuli_lam, alPdMnSIModuli_mu,
    alPdMnSIModuli_zeta, alPdMnSIModuli_gamma, alPdMnSIModuli_chi, alPdMnSIModuli_alpha]

/-! ### Section 7.1: No Phason Self-Action (`Table 1`) -/

/-- Exact Section 7.1 spectral stability threshold for Al-Pd-Mn with $\alpha = 0$ and $\mathbf{z}
= 0$: stable iff $\chi^2 \le 65 \times 0.044 = 2.86\ \mathrm{GPa}^2$ ($\chi \le 1.69115\dots$). -/
theorem alPdMn_noSelf_isSpectrallyStable_iff {chiGPa k : ℝ} (hk : k ≠ 0) {n : Vec3}
    (hn : ‖n‖ = 1) :
    IsSpectrallyStable (alPdMnWaveMatrix6NoSelf chiGPa 0 k n) ↔ chiGPa ^ 2 ≤ 65 * (44 / 1000) := by
  rw [alPdMnWaveMatrix6NoSelf_def,
    waveMatrix6_stiffnessNoSelf_isSpectrallyStable_iff (by simp) hk
      (by rw [alPdMnSIModuli_zeta]; norm_num)
      (by rw [alPdMnSIModuli_zeta, alPdMnSIModuli_gamma]; norm_num) hn]
  simp only [alPdMnSIModuli_chi, alPdMnSIModuli_mu, alPdMnSIModuli_zeta, alPdMnSIModuli_alpha,
    alPdMnSIModuli_lam, alPdMnSIModuli_gamma, mul_zero, zero_add]
  have h1 : ((10 ^ 9 : ℝ) * chiGPa) ^ 2 ≤ (10 ^ 9 : ℝ) * 65 * ((10 ^ 9 : ℝ) * (44 / 1000)) ↔
      chiGPa ^ 2 ≤ 65 * (44 / 1000) := by
    have hs : (0 : ℝ) < (10 ^ 9 : ℝ) ^ 2 := by positivity
    rw [show ((10 ^ 9 : ℝ) * chiGPa) ^ 2 = (10 ^ 9 : ℝ) ^ 2 * chiGPa ^ 2 by ring,
      show (10 ^ 9 : ℝ) * 65 * ((10 ^ 9 : ℝ) * (44 / 1000)) =
        (10 ^ 9 : ℝ) ^ 2 * (65 * (44 / 1000)) by ring]
    exact mul_le_mul_iff_right₀ hs
  have h2 : ((10 ^ 9 : ℝ) * chiGPa) ^ 2 ≤
      ((10 ^ 9 : ℝ) * 85 + 2 * ((10 ^ 9 : ℝ) * 65)) *
        ((10 ^ 9 : ℝ) * (44 / 1000) + (10 ^ 9 : ℝ) * (198 / 10000)) ↔
      chiGPa ^ 2 ≤ 215 * (638 / 10000) := by
    have hs : (0 : ℝ) < (10 ^ 9 : ℝ) ^ 2 := by positivity
    rw [show ((10 ^ 9 : ℝ) * chiGPa) ^ 2 = (10 ^ 9 : ℝ) ^ 2 * chiGPa ^ 2 by ring,
      show ((10 ^ 9 : ℝ) * 85 + 2 * ((10 ^ 9 : ℝ) * 65)) *
        ((10 ^ 9 : ℝ) * (44 / 1000) + (10 ^ 9 : ℝ) * (198 / 10000)) =
        (10 ^ 9 : ℝ) ^ 2 * (215 * (638 / 10000)) by ring]
    exact mul_le_mul_iff_right₀ hs
  rw [h1, h2]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith⟩⟩

private lemma noSelf_pureImag_of_chi {chiGPa : ℝ} {n : Vec3} (hn : ‖n‖ = 1)
    (hchi : chiGPa ^ 2 < 65 * (44 / 1000)) :
    ∀ z ∈ spectrum ℂ (alPdMnWaveMatrix6NoSelf chiGPa 0 1 n).toComplex, z.re = 0 := by
  refine waveMatrix6_noSelf_pure_imag_spectrum hn ?_ ?_ <;>
    simp only [alPdMnSIModuli_lam, alPdMnSIModuli_mu, alPdMnSIModuli_zeta, alPdMnSIModuli_gamma,
      alPdMnSIModuli_chi, alPdMnSIModuli_alpha, alPdMnRho_eq, mul_zero, zero_add, one_pow]
  · nlinarith
  · nlinarith

private lemma noSelf_pos_root_bounds {chiGPa a b : ℝ} {n : Vec3} (hn : ‖n‖ = 1)
    (ha : a ^ 2 < -((1 ^ 2 / 5100 : ℝ) *
      ((10 ^ 9 : ℝ) * 65 - ((10 ^ 9 : ℝ) * chiGPa) ^ 2 / ((10 ^ 9 : ℝ) * (44 / 1000)))))
    (hb0 : 0 ≤ b) (hb : -((1 ^ 2 / 5100 : ℝ) *
      ((10 ^ 9 : ℝ) * 65 - ((10 ^ 9 : ℝ) * chiGPa) ^ 2 / ((10 ^ 9 : ℝ) * (44 / 1000)))) <
      b ^ 2) :
    ∃ r : ℝ, r ∈ Set.Ioo a b ∧
      (r : ℂ) ∈ spectrum ℂ (alPdMnWaveMatrix6NoSelf chiGPa 0 1 n).toComplex := by
  let eigT : ℝ := -(1 ^ 2 / 5100 : ℝ) *
    ((10 ^ 9 : ℝ) * 65 - ((10 ^ 9 : ℝ) * chiGPa) ^ 2 / ((10 ^ 9 : ℝ) * (44 / 1000)))
  have heigT_pos : 0 < eigT := by dsimp [eigT]; linarith [sq_nonneg a]
  have hsq_eig : Real.sqrt eigT ^ 2 = eigT := Real.sq_sqrt heigT_pos.le
  have ha' : a ^ 2 < Real.sqrt eigT ^ 2 := by rw [hsq_eig]; dsimp [eigT]; linarith
  have hb' : Real.sqrt eigT ^ 2 < b ^ 2 := by rw [hsq_eig]; dsimp [eigT]; linarith
  refine ⟨Real.sqrt eigT,
    ⟨lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) ha',
      lt_of_pow_lt_pow_left₀ 2 hb0 hb'⟩, ?_⟩
  rw [alPdMnWaveMatrix6NoSelf_def, spectrum_waveMatrix6_toComplex]
  change ((Real.sqrt eigT : ℂ)) ^ 2 ∈ spectrum ℂ _
  rw [← Complex.ofReal_pow, hsq_eig, spectrum_stiffnessNoSelf_toComplex _ _ _ _ _ _ _ _ hn]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Complex.ofReal_inj]
  left
  simp only [alPdMnSIModuli_mu, alPdMnSIModuli_chi, alPdMnSIModuli_zeta, alPdMnRho_eq, eigT]

/-- Section 7.1 Table 1 verification (`MB_DLP_PMM.tex`, lines 915–941): purely imaginary spectra
for $\chi \in \{0.05, 0.5, 1.6\}\ \mathrm{GPa}$, instability with exact stiffness eigenvalues
at $\chi = 1.6912\ \mathrm{GPa}$ and positive roots in `(26.48, 26.50)` and `(365.63, 365.64)`. -/
theorem alPdMn_noSelf_table1_stability_and_instability {n : Vec3} (hn : ‖n‖ = 1) :
    (∀ chiGPa ∈ ({5 / 100, 1 / 2, 16 / 10} : Finset ℝ),
      IsSpectrallyStable (alPdMnWaveMatrix6NoSelf chiGPa 0 1 n) ∧
      ∀ z ∈ spectrum ℂ (alPdMnWaveMatrix6NoSelf chiGPa 0 1 n).toComplex, z.re = 0) ∧
    IsSpectrallyUnstable (alPdMnWaveMatrix6NoSelf (16912 / 10000) 0 1 n) ∧
    IsSpectrallyUnstable (alPdMnWaveMatrix6NoSelf (17 / 10) 0 1 n) ∧
    ((-(1 ^ 2 / alPdMnRho) * ((alPdMnSIModuli (16912 / 10000) 0 0).mu -
        (alPdMnSIModuli (16912 / 10000) 0 0).chi ^ 2 /
          (alPdMnSIModuli (16912 / 10000) 0 0).zeta)) ∈ Set.Ioo (701.60 : ℝ) 701.61 ∧
      (-(1 ^ 2 / alPdMnRho) * ((alPdMnSIModuli (16912 / 10000) 0 0).lam +
        2 * (alPdMnSIModuli (16912 / 10000) 0 0).mu -
        (0 + (alPdMnSIModuli (16912 / 10000) 0 0).chi) ^ 2 /
          ((alPdMnSIModuli (16912 / 10000) 0 0).zeta +
            (alPdMnSIModuli (16912 / 10000) 0 0).gamma))) ∈ Set.Ioo (-33400000 : ℝ) (-33300000)) ∧
    (∃ r ∈ Set.Ioo (26.48 : ℝ) 26.50,
      (r : ℂ) ∈ spectrum ℂ (alPdMnWaveMatrix6NoSelf (16912 / 10000) 0 1 n).toComplex) ∧
    (∃ r ∈ Set.Ioo (365.63 : ℝ) 365.64,
      (r : ℂ) ∈ spectrum ℂ (alPdMnWaveMatrix6NoSelf (17 / 10) 0 1 n).toComplex) := by
  refine ⟨fun chi hchi ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hchi
    rcases hchi with rfl | rfl | rfl
    · exact ⟨(alPdMn_noSelf_isSpectrallyStable_iff one_ne_zero hn).mpr (by norm_num),
        noSelf_pureImag_of_chi hn (by norm_num)⟩
    · exact ⟨(alPdMn_noSelf_isSpectrallyStable_iff one_ne_zero hn).mpr (by norm_num),
        noSelf_pureImag_of_chi hn (by norm_num)⟩
    · exact ⟨(alPdMn_noSelf_isSpectrallyStable_iff one_ne_zero hn).mpr (by norm_num),
        noSelf_pureImag_of_chi hn (by norm_num)⟩
  · rw [← not_isSpectrallyStable_iff, alPdMn_noSelf_isSpectrallyStable_iff one_ne_zero hn]
    norm_num
  · rw [← not_isSpectrallyStable_iff, alPdMn_noSelf_isSpectrallyStable_iff one_ne_zero hn]
    norm_num
  · simp only [Set.mem_Ioo, alPdMnSIModuli_lam, alPdMnSIModuli_mu, alPdMnSIModuli_zeta,
      alPdMnSIModuli_gamma, alPdMnSIModuli_chi, alPdMnRho_eq]
    constructor <;> constructor <;> norm_num
  · exact noSelf_pos_root_bounds hn (by norm_num) (by norm_num) (by norm_num)
  · exact noSelf_pos_root_bounds hn (by norm_num) (by norm_num) (by norm_num)

/-! ### Section 7.2: Purely Conservative Self-Action (`Table 2`) -/

/-- Exact Section 7.2 spectral stability threshold for Al-Pd-Mn with conservative self-action
($\mathbf{z} = k_0 \nu$, $k_0 \ge 0$, $\alpha = 0$). -/
theorem alPdMn_conservative_isSpectrallyStable_iff {chiGPa k0GPa k : ℝ} (hk : k ≠ 0)
    (hk0 : 0 ≤ k0GPa) {n : Vec3} (hn : ‖n‖ = 1) :
    IsSpectrallyStable (alPdMnWaveMatrix6Conservative chiGPa 0 k0GPa k n) ↔
      chiGPa ^ 2 ≤ 65 * (44 / 1000 + k0GPa / k ^ 2) := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hz1 : 0 < (alPdMnSIModuli chiGPa 0 k0GPa).k0 +
      (alPdMnSIModuli chiGPa 0 k0GPa).zeta * k ^ 2 := by
    simp only [alPdMnSIModuli_k0, alPdMnSIModuli_zeta]; positivity
  have hz2 : 0 < (alPdMnSIModuli chiGPa 0 k0GPa).k0 +
      k ^ 2 * ((alPdMnSIModuli chiGPa 0 k0GPa).zeta +
        (alPdMnSIModuli chiGPa 0 k0GPa).gamma) := by
    simp only [alPdMnSIModuli_k0, alPdMnSIModuli_zeta, alPdMnSIModuli_gamma]; positivity
  rw [alPdMnWaveMatrix6Conservative_def,
    waveMatrix6_stiffnessConservative_isSpectrallyStable_iff (by simp) hk hz1 hz2 hn]
  simp only [alPdMnSIModuli_lam, alPdMnSIModuli_mu, alPdMnSIModuli_zeta, alPdMnSIModuli_gamma,
    alPdMnSIModuli_chi, alPdMnSIModuli_alpha, alPdMnSIModuli_k0, mul_zero, zero_add]
  have hs : (0 : ℝ) < (10 ^ 9 : ℝ) ^ 2 := by positivity
  have h1 : ((10 ^ 9 : ℝ) * chiGPa) ^ 2 ≤
      (10 ^ 9 : ℝ) * 65 * ((10 ^ 9 : ℝ) * (44 / 1000) + (10 ^ 9 : ℝ) * k0GPa / k ^ 2) ↔
      chiGPa ^ 2 ≤ 65 * (44 / 1000 + k0GPa / k ^ 2) := by
    rw [show ((10 ^ 9 : ℝ) * chiGPa) ^ 2 = (10 ^ 9 : ℝ) ^ 2 * chiGPa ^ 2 by ring,
      show (10 ^ 9 : ℝ) * 65 * ((10 ^ 9 : ℝ) * (44 / 1000) + (10 ^ 9 : ℝ) * k0GPa / k ^ 2) =
        (10 ^ 9 : ℝ) ^ 2 * (65 * (44 / 1000 + k0GPa / k ^ 2)) by ring]
    exact mul_le_mul_iff_right₀ hs
  have h2 : ((10 ^ 9 : ℝ) * chiGPa) ^ 2 ≤
      ((10 ^ 9 : ℝ) * 85 + 2 * ((10 ^ 9 : ℝ) * 65)) *
        ((10 ^ 9 : ℝ) * (44 / 1000) + (10 ^ 9 : ℝ) * (198 / 10000) +
          (10 ^ 9 : ℝ) * k0GPa / k ^ 2) ↔
      chiGPa ^ 2 ≤ 215 * (638 / 10000 + k0GPa / k ^ 2) := by
    rw [show ((10 ^ 9 : ℝ) * chiGPa) ^ 2 = (10 ^ 9 : ℝ) ^ 2 * chiGPa ^ 2 by ring,
      show ((10 ^ 9 : ℝ) * 85 + 2 * ((10 ^ 9 : ℝ) * 65)) *
        ((10 ^ 9 : ℝ) * (44 / 1000) + (10 ^ 9 : ℝ) * (198 / 10000) +
          (10 ^ 9 : ℝ) * k0GPa / k ^ 2) =
        (10 ^ 9 : ℝ) ^ 2 * (215 * (638 / 10000 + k0GPa / k ^ 2)) by ring]
    exact mul_le_mul_iff_right₀ hs
  rw [h1, h2]
  have hk0k : 0 ≤ k0GPa / k ^ 2 := div_nonneg hk0 hk2.le
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by nlinarith⟩⟩

/-- For $\chi \in [0, 1.6]\ \mathrm{GPa}$, the conservative Al-Pd-Mn system is spectrally stable
for every $k_0 \ge 0$ (`MB_DLP_PMM.tex`, line 950). -/
theorem alPdMn_conservative_stable_for_all_k0 {chiGPa k0GPa k : ℝ} (hk : k ≠ 0)
    (hk0 : 0 ≤ k0GPa) (hchi0 : 0 ≤ chiGPa) (hchi1 : chiGPa ≤ 16 / 10) {n : Vec3}
    (hn : ‖n‖ = 1) :
    IsSpectrallyStable (alPdMnWaveMatrix6Conservative chiGPa 0 k0GPa k n) := by
  rw [alPdMn_conservative_isSpectrallyStable_iff hk hk0 hn]
  have hk0k : 0 ≤ k0GPa / k ^ 2 := div_nonneg hk0 (sq_nonneg k)
  nlinarith

/-- Conservative self-action stability thresholds of Section 7.2 (`MB_DLP_PMM.tex`, line 977)
for $k_0 \in \{0.01, 0.1, 1\}\ \mathrm{GPa/m^2}$ ($k = 1$). -/
theorem alPdMn_conservative_thresholds {n : Vec3} (hn : ‖n‖ = 1) :
    (IsSpectrallyStable (alPdMnWaveMatrix6Conservative (187 / 100) 0 (1 / 100) 1 n) ∧
      ∀ chiGPa : ℝ, 188 / 100 ≤ chiGPa →
        IsSpectrallyUnstable (alPdMnWaveMatrix6Conservative chiGPa 0 (1 / 100) 1 n)) ∧
    (IsSpectrallyStable (alPdMnWaveMatrix6Conservative (305 / 100) 0 (1 / 10) 1 n) ∧
      ∀ chiGPa : ℝ, 306 / 100 ≤ chiGPa →
        IsSpectrallyUnstable (alPdMnWaveMatrix6Conservative chiGPa 0 (1 / 10) 1 n)) ∧
    (IsSpectrallyStable (alPdMnWaveMatrix6Conservative (823 / 100) 0 1 1 n) ∧
      ∀ chiGPa : ℝ, 824 / 100 ≤ chiGPa →
        IsSpectrallyUnstable (alPdMnWaveMatrix6Conservative chiGPa 0 1 1 n)) := by
  refine ⟨⟨?_, fun c hc ↦ ?_⟩, ⟨?_, fun c hc ↦ ?_⟩, ⟨?_, fun c hc ↦ ?_⟩⟩
  · exact (alPdMn_conservative_isSpectrallyStable_iff one_ne_zero (by norm_num) hn).mpr
      (by norm_num)
  · rw [← not_isSpectrallyStable_iff,
      alPdMn_conservative_isSpectrallyStable_iff one_ne_zero (by norm_num) hn]
    nlinarith
  · exact (alPdMn_conservative_isSpectrallyStable_iff one_ne_zero (by norm_num) hn).mpr
      (by norm_num)
  · rw [← not_isSpectrallyStable_iff,
      alPdMn_conservative_isSpectrallyStable_iff one_ne_zero (by norm_num) hn]
    nlinarith
  · exact (alPdMn_conservative_isSpectrallyStable_iff one_ne_zero zero_le_one hn).mpr
      (by norm_num)
  · rw [← not_isSpectrallyStable_iff,
      alPdMn_conservative_isSpectrallyStable_iff one_ne_zero zero_le_one hn]
    nlinarith

/-- Small-$k_0$ (`z = 0`) and large-$k_0$ (simple body `waveK1`) asymptotic limits of conservative
Al-Pd-Mn stiffness (`MB_DLP_PMM.tex`, line 950). -/
theorem alPdMn_conservative_tendsto_simpleBody (chiGPa alphaGPa : ℝ) {k : ℝ} (hk : k ≠ 0)
    (n : Vec3) :
    Tendsto
      (fun k0GPa : ℝ ↦
        let m := alPdMnSIModuli chiGPa alphaGPa k0GPa
        stiffnessConservative m.lam m.mu m.zeta m.gamma m.chi m.alpha m.k0 alPdMnRho k n)
      (𝓝[>] 0)
      (𝓝 (let m := alPdMnSIModuli chiGPa alphaGPa 0
        stiffnessNoSelf m.lam m.mu m.zeta m.gamma m.chi m.alpha alPdMnRho k n)) ∧
    Tendsto
      (fun k0GPa : ℝ ↦
        let m := alPdMnSIModuli chiGPa alphaGPa k0GPa
        stiffnessConservative m.lam m.mu m.zeta m.gamma m.chi m.alpha m.k0 alPdMnRho k n)
      atTop
      (𝓝 (waveK1 ((10 ^ 9 : ℝ) * 85) ((10 ^ 9 : ℝ) * 65) alPdMnRho k n)) := by
  dsimp only
  simp only [alPdMnSIModuli_lam, alPdMnSIModuli_mu, alPdMnSIModuli_zeta, alPdMnSIModuli_gamma,
    alPdMnSIModuli_chi, alPdMnSIModuli_alpha, alPdMnSIModuli_k0]
  have hc0 : Tendsto (fun k0GPa : ℝ ↦ (10 ^ 9 : ℝ) * k0GPa) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_const_mul (10 ^ 9 : ℝ)).tendsto' 0 0 (mul_zero _)).mono_left
          nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ mul_pos (by positivity) hx⟩
  have hcT : Tendsto (fun k0GPa : ℝ ↦ (10 ^ 9 : ℝ) * k0GPa) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  refine ⟨(tendsto_stiffnessConservative_nhdsGT_zero _ _ _ _ _ _ alPdMnRho hk
    (by norm_num) (by norm_num) n).comp hc0,
    (tendsto_stiffnessConservative_atTop _ _ _ _ _ _ alPdMnRho k n).comp hcT⟩

/-! ### Sections 7.3–7.4: Dissipative/Complete Spectra (`Tables 3–6`) and Notes 4–5 -/

private lemma exp_nat_bounds (m : ℕ) :
    (2718281828 / 1000000000 : ℝ) ^ m ≤ Real.exp m ∧
      Real.exp m ≤ (2718281829 / 1000000000 : ℝ) ^ m := by
  have h1 : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have h2 : Real.exp 1 < (2718281829 / 1000000000 : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have hexp : Real.exp (m : ℝ) = Real.exp 1 ^ m := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp]
  exact ⟨pow_le_pow_left₀ (by norm_num) h1.le m,
    pow_le_pow_left₀ (Real.exp_pos 1).le h2.le m⟩

private lemma exp19_bounds :
    (178482300 : ℝ) ≤ Real.exp 19 ∧ Real.exp 19 ≤ (178482302 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := exp_nat_bounds 19
  exact ⟨le_trans (by norm_num) hlo, hhi.trans (by norm_num)⟩

private lemma exp18_bounds :
    (65659968 : ℝ) ≤ Real.exp 18 ∧ Real.exp 18 ≤ (65659970 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := exp_nat_bounds 18
  exact ⟨le_trans (by norm_num) hlo, hhi.trans (by norm_num)⟩

private lemma exp20_bounds :
    (485165193 : ℝ) ≤ Real.exp 20 ∧ Real.exp 20 ≤ (485165198 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := exp_nat_bounds 20
  exact ⟨le_trans (by norm_num) hlo, hhi.trans (by norm_num)⟩

private lemma modeBlock_real_root_in_Ioo_of_bounds
    (c₁ c₂ d₃ rho : ℝ) {ς ς_lo ς_hi a b : ℝ} (hς_pos : 0 < ς) (hς_lo : ς_lo ≤ ς)
    (hς_hi : ς ≤ ς_hi) (hς_lo_pos : 0 < ς_lo) (hab : a < b)
    (ha : a * (a ^ 2 - c₁) + max ((d₃ * (a ^ 2 - c₁) - c₂ ^ 2 / rho) / ς_lo)
      ((d₃ * (a ^ 2 - c₁) - c₂ ^ 2 / rho) / ς_hi) < 0)
    (hb : 0 < b * (b ^ 2 - c₁) + min ((d₃ * (b ^ 2 - c₁) - c₂ ^ 2 / rho) / ς_lo)
      ((d₃ * (b ^ 2 - c₁) - c₂ ^ 2 / rho) / ς_hi)) :
    ∃ r ∈ Set.Ioo a b,
      (cubicCharPoly (-(-d₃ / ς)) (-c₁) (c₁ * (-d₃ / ς) - c₂ ^ 2 / (rho * ς))).eval r = 0 ∧
      (r : ℂ) ∈ spectrum ℂ (quasicrystalModeBlock c₁ c₂ (-d₃ / ς) rho ς).toComplex := by
  have hdiv_le (num : ℝ) : num / ς ≤ max (num / ς_lo) (num / ς_hi) := by
    by_cases hn : 0 ≤ num
    · exact (div_le_div_of_nonneg_left hn hς_lo_pos hς_lo).trans (le_max_left _ _)
    · push Not at hn
      have hneg := div_le_div_of_nonneg_left (neg_pos.mpr hn).le hς_pos hς_hi
      have h1 : num / ς ≤ num / ς_hi := by
        linarith [show num / ς = -((-num) / ς) by ring,
          show num / ς_hi = -((-num) / ς_hi) by ring]
      exact h1.trans (le_max_right _ _)
  have hle_div (num : ℝ) : min (num / ς_lo) (num / ς_hi) ≤ num / ς := by
    by_cases hn : 0 ≤ num
    · exact (min_le_right _ _).trans (div_le_div_of_nonneg_left hn hς_pos hς_hi)
    · push Not at hn
      have hneg := div_le_div_of_nonneg_left (neg_pos.mpr hn).le hς_lo_pos hς_lo
      have h1 : num / ς_lo ≤ num / ς := by
        linarith [show num / ς = -((-num) / ς) by ring,
          show num / ς_lo = -((-num) / ς_lo) by ring]
      exact (min_le_left _ _).trans h1
  have hev (x : ℝ) :
      x ^ 3 - (-d₃ / ς) * x ^ 2 - c₁ * x + (c₁ * (-d₃ / ς) - c₂ ^ 2 / (rho * ς)) =
        x * (x ^ 2 - c₁) + (d₃ * (x ^ 2 - c₁) - c₂ ^ 2 / rho) / ς := by
    field_simp [hς_pos.ne']; ring
  refine quasicrystalModeBlock_real_root_in_Ioo hab ?_ ?_
  · rw [hev]; linarith [hdiv_le (d₃ * (a ^ 2 - c₁) - c₂ ^ 2 / rho)]
  · rw [hev]; linarith [hle_div (d₃ * (b ^ 2 - c₁) - c₂ ^ 2 / rho)]

private lemma alPdMn_split_spectra (chiGPa k0GPa ς : ℝ) {n : Vec3} (hn : ‖n‖ = 1) :
    let A := alPdMnWaveMatrix9Complete chiGPa 0 k0GPa ς 1 n
    let c₁L := -((10 ^ 9 : ℝ) * 215 / 5100)
    let c₁T := -((10 ^ 9 : ℝ) * 65 / 5100)
    let c₂ := -((10 ^ 9 : ℝ) * chiGPa)
    let d₃L := (10 ^ 9 : ℝ) * (638 / 10000 + k0GPa)
    let d₃T := (10 ^ 9 : ℝ) * (44 / 1000 + k0GPa)
    spectrum ℂ A.toComplex =
      spectrum ℂ (quasicrystalModeBlock c₁L c₂ (-d₃L / ς) 5100 ς).toComplex ∪
      spectrum ℂ (quasicrystalModeBlock c₁T c₂ (-d₃T / ς) 5100 ς).toComplex := by
  have hs := (waveMatrix9Complete_spectral_and_pseudospectrum_split
    ((10 ^ 9 : ℝ) * 85) ((10 ^ 9 : ℝ) * 65) ((10 ^ 9 : ℝ) * (44 / 1000))
    ((10 ^ 9 : ℝ) * (198 / 10000)) ((10 ^ 9 : ℝ) * chiGPa) 0 ((10 ^ 9 : ℝ) * k0GPa)
    5100 ς 1 hn 1).2.1
  dsimp only at hs ⊢
  rw [alPdMnWaveMatrix9Complete_def]
  simp only [alPdMnSIModuli_lam, alPdMnSIModuli_mu, alPdMnSIModuli_zeta, alPdMnSIModuli_gamma,
    alPdMnSIModuli_chi, alPdMnSIModuli_alpha, alPdMnSIModuli_k0, alPdMnRho_eq, mul_zero]
  have hL : quasicrystalModeBlock (-((10 ^ 9 : ℝ) * 215 / 5100)) (-((10 ^ 9 : ℝ) * chiGPa))
      (-((10 ^ 9 : ℝ) * (638 / 10000 + k0GPa)) / ς) 5100 ς =
      quasicrystalModeBlock
        (-(1 ^ 2) * (((10 ^ 9 : ℝ) * 85 + 2 * ((10 ^ 9 : ℝ) * 65)) / 5100))
        (-(1 ^ 2) * ((10 ^ 9 : ℝ) * chiGPa + 0))
        (-(1 ^ 2) * (((10 ^ 9 : ℝ) * (44 / 1000) + (10 ^ 9 : ℝ) * (198 / 10000) +
          (10 ^ 9 : ℝ) * k0GPa / 1 ^ 2) / ς)) 5100 ς := by
    congr 1 <;> ring
  have hT : quasicrystalModeBlock (-((10 ^ 9 : ℝ) * 65 / 5100)) (-((10 ^ 9 : ℝ) * chiGPa))
      (-((10 ^ 9 : ℝ) * (44 / 1000 + k0GPa)) / ς) 5100 ς =
      quasicrystalModeBlock (-(1 ^ 2) * (((10 ^ 9 : ℝ) * 65) / 5100))
        (-(1 ^ 2) * ((10 ^ 9 : ℝ) * chiGPa))
        (-(1 ^ 2) * (((10 ^ 9 : ℝ) * (44 / 1000) + (10 ^ 9 : ℝ) * k0GPa / 1 ^ 2) / ς))
        5100 ς := by
    congr 1 <;> ring
  rw [hL, hT]; exact hs

/-- Section 7.3 `Table 3` verification (`MB_DLP_PMM.tex`, lines 1001–1027) at $\phi = 19$:
Hurwitz stability for $\chi \in \{0.05, 0.5, 1.6\}$, instability at $\chi = 1.7$, and real
root localization matching `-0.28` and `+0.003`. -/
theorem alPdMn_dissipative_table3_stability {n : Vec3} (hn : ‖n‖ = 1) :
    (∀ chiGPa ∈ ({5 / 100, 1 / 2, 16 / 10} : Finset ℝ),
      (alPdMnWaveMatrix9Dissipative chiGPa 0 (Real.exp 19) 1 n).IsHurwitzStable ∧
      IsSpectrallyStable (alPdMnWaveMatrix9Dissipative chiGPa 0 (Real.exp 19) 1 n)) ∧
    IsSpectrallyUnstable (alPdMnWaveMatrix9Dissipative (17 / 10) 0 (Real.exp 19) 1 n) ∧
    (∃ r ∈ Set.Ioo (-0.283 : ℝ) (-0.281),
      (r : ℂ) ∈ spectrum ℂ
        (alPdMnWaveMatrix9Dissipative (17 / 10) 0 (Real.exp 19) 1 n).toComplex) ∧
    (∃ r ∈ Set.Ioo (0.002 : ℝ) 0.003,
      (r : ℂ) ∈ spectrum ℂ
        (alPdMnWaveMatrix9Dissipative (17 / 10) 0 (Real.exp 19) 1 n).toComplex) := by
  have hς := Real.exp_pos 19
  have hsp := alPdMn_split_spectra (17 / 10) 0 (Real.exp 19) hn
  rw [alPdMnWaveMatrix9Complete_zero] at hsp
  refine ⟨fun c hc ↦ ?_, ?_, ?_, ?_⟩
  · have hH : (alPdMnWaveMatrix9Dissipative c 0 (Real.exp 19) 1 n).IsHurwitzStable := by
      rw [alPdMnWaveMatrix9Dissipative_def,
        waveMatrix9Dissipative_isHurwitzStable_iff (by simp) hς one_ne_zero
          (by rw [alPdMnSIModuli_zeta]; norm_num)
          (by rw [alPdMnSIModuli_zeta, alPdMnSIModuli_gamma]; norm_num) hn]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      simp only [alPdMnSIModuli_chi, alPdMnSIModuli_alpha, alPdMnSIModuli_mu,
        alPdMnSIModuli_zeta, alPdMnSIModuli_lam, alPdMnSIModuli_gamma, mul_zero, add_zero]
      rcases hc with rfl | rfl | rfl <;> refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    exact ⟨hH, isSpectrallyStable_of_isHurwitzStable hH⟩
  · rw [alPdMnWaveMatrix9Dissipative_def, ← waveMatrix9Complete_zero,
      waveMatrix9Complete_isSpectrallyUnstable_iff (by simp) hς one_ne_zero
        (by rw [alPdMnSIModuli_mu]; norm_num)
        (by rw [alPdMnSIModuli_lam, alPdMnSIModuli_mu]; norm_num)
        (by rw [alPdMnSIModuli_zeta]; norm_num)
        (by rw [alPdMnSIModuli_zeta, alPdMnSIModuli_gamma]; norm_num) hn]
    simp only [alPdMnSIModuli_chi, alPdMnSIModuli_mu, alPdMnSIModuli_zeta, zero_div, add_zero]
    left; norm_num
  · obtain ⟨r, hr_mem, _, hr_spec⟩ := modeBlock_real_root_in_Ioo_of_bounds
      (-((10 ^ 9 : ℝ) * 215 / 5100)) (-((10 ^ 9 : ℝ) * (17 / 10)))
      ((10 ^ 9 : ℝ) * (638 / 10000 + 0)) 5100
      hς exp19_bounds.1 exp19_bounds.2 (by norm_num) (by norm_num)
      (a := -0.283) (b := -0.281) (by norm_num) (by norm_num)
    exact ⟨r, hr_mem, hsp ▸ Set.mem_union_left _ hr_spec⟩
  · obtain ⟨r, hr_mem, _, hr_spec⟩ := modeBlock_real_root_in_Ioo_of_bounds
      (-((10 ^ 9 : ℝ) * 65 / 5100)) (-((10 ^ 9 : ℝ) * (17 / 10)))
      ((10 ^ 9 : ℝ) * (44 / 1000 + 0)) 5100
      hς exp19_bounds.1 exp19_bounds.2 (by norm_num) (by norm_num)
      (a := 0.002) (b := 0.003) (by norm_num) (by norm_num)
    exact ⟨r, hr_mem, hsp ▸ Set.mem_union_right _ hr_spec⟩

/-- Section 7.3 `Table 4` verification (`MB_DLP_PMM.tex`, lines 1046–1070) at $\chi = 0.1$ GPa,
$\alpha = 0$, $k_0 = 0$: exact longitudinal and transverse negative real eigenvalue brackets for
$\phi \in \{18, 19, 20\}$ matching `-0.971` and `-0.668`, `-0.357` and `-0.246`, and
`-0.131` and `-0.090`. -/
theorem alPdMn_table4_real_root_bounds {n : Vec3} (hn : ‖n‖ = 1) :
    ((∃ rL ∈ Set.Ioo (-0.972 : ℝ) (-0.970),
        (rL : ℂ) ∈ spectrum ℂ
          (alPdMnWaveMatrix9Dissipative (1 / 10) 0 (Real.exp 18) 1 n).toComplex) ∧
      (∃ rT ∈ Set.Ioo (-0.669 : ℝ) (-0.667),
        (rT : ℂ) ∈ spectrum ℂ
          (alPdMnWaveMatrix9Dissipative (1 / 10) 0 (Real.exp 18) 1 n).toComplex)) ∧
    ((∃ rL ∈ Set.Ioo (-0.358 : ℝ) (-0.356),
        (rL : ℂ) ∈ spectrum ℂ
          (alPdMnWaveMatrix9Dissipative (1 / 10) 0 (Real.exp 19) 1 n).toComplex) ∧
      (∃ rT ∈ Set.Ioo (-0.247 : ℝ) (-0.245),
        (rT : ℂ) ∈ spectrum ℂ
          (alPdMnWaveMatrix9Dissipative (1 / 10) 0 (Real.exp 19) 1 n).toComplex)) ∧
    ((∃ rL ∈ Set.Ioo (-0.132 : ℝ) (-0.130),
        (rL : ℂ) ∈ spectrum ℂ
          (alPdMnWaveMatrix9Dissipative (1 / 10) 0 (Real.exp 20) 1 n).toComplex) ∧
      (∃ rT ∈ Set.Ioo (-0.091 : ℝ) (-0.089),
        (rT : ℂ) ∈ spectrum ℂ
          (alPdMnWaveMatrix9Dissipative (1 / 10) 0 (Real.exp 20) 1 n).toComplex)) := by
  have s18 := alPdMn_split_spectra (1 / 10) 0 (Real.exp 18) hn
  have s19 := alPdMn_split_spectra (1 / 10) 0 (Real.exp 19) hn
  have s20 := alPdMn_split_spectra (1 / 10) 0 (Real.exp 20) hn
  rw [alPdMnWaveMatrix9Complete_zero] at s18 s19 s20
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨r, hr, _, hs⟩ := modeBlock_real_root_in_Ioo_of_bounds
      (-((10 ^ 9 : ℝ) * 215 / 5100)) (-((10 ^ 9 : ℝ) * (1 / 10)))
      ((10 ^ 9 : ℝ) * (638 / 10000 + 0)) 5100
      (Real.exp_pos 18) exp18_bounds.1 exp18_bounds.2 (by norm_num) (by norm_num)
      (a := -0.972) (b := -0.970) (by norm_num) (by norm_num)
    exact ⟨r, hr, s18 ▸ Set.mem_union_left _ hs⟩
  · obtain ⟨r, hr, _, hs⟩ := modeBlock_real_root_in_Ioo_of_bounds
      (-((10 ^ 9 : ℝ) * 65 / 5100)) (-((10 ^ 9 : ℝ) * (1 / 10)))
      ((10 ^ 9 : ℝ) * (44 / 1000 + 0)) 5100
      (Real.exp_pos 18) exp18_bounds.1 exp18_bounds.2 (by norm_num) (by norm_num)
      (a := -0.669) (b := -0.667) (by norm_num) (by norm_num)
    exact ⟨r, hr, s18 ▸ Set.mem_union_right _ hs⟩
  · obtain ⟨r, hr, _, hs⟩ := modeBlock_real_root_in_Ioo_of_bounds
      (-((10 ^ 9 : ℝ) * 215 / 5100)) (-((10 ^ 9 : ℝ) * (1 / 10)))
      ((10 ^ 9 : ℝ) * (638 / 10000 + 0)) 5100
      (Real.exp_pos 19) exp19_bounds.1 exp19_bounds.2 (by norm_num) (by norm_num)
      (a := -0.358) (b := -0.356) (by norm_num) (by norm_num)
    exact ⟨r, hr, s19 ▸ Set.mem_union_left _ hs⟩
  · obtain ⟨r, hr, _, hs⟩ := modeBlock_real_root_in_Ioo_of_bounds
      (-((10 ^ 9 : ℝ) * 65 / 5100)) (-((10 ^ 9 : ℝ) * (1 / 10)))
      ((10 ^ 9 : ℝ) * (44 / 1000 + 0)) 5100
      (Real.exp_pos 19) exp19_bounds.1 exp19_bounds.2 (by norm_num) (by norm_num)
      (a := -0.247) (b := -0.245) (by norm_num) (by norm_num)
    exact ⟨r, hr, s19 ▸ Set.mem_union_right _ hs⟩
  · obtain ⟨r, hr, _, hs⟩ := modeBlock_real_root_in_Ioo_of_bounds
      (-((10 ^ 9 : ℝ) * 215 / 5100)) (-((10 ^ 9 : ℝ) * (1 / 10)))
      ((10 ^ 9 : ℝ) * (638 / 10000 + 0)) 5100
      (Real.exp_pos 20) exp20_bounds.1 exp20_bounds.2 (by norm_num) (by norm_num)
      (a := -0.132) (b := -0.130) (by norm_num) (by norm_num)
    exact ⟨r, hr, s20 ▸ Set.mem_union_left _ hs⟩
  · obtain ⟨r, hr, _, hs⟩ := modeBlock_real_root_in_Ioo_of_bounds
      (-((10 ^ 9 : ℝ) * 65 / 5100)) (-((10 ^ 9 : ℝ) * (1 / 10)))
      ((10 ^ 9 : ℝ) * (44 / 1000 + 0)) 5100
      (Real.exp_pos 20) exp20_bounds.1 exp20_bounds.2 (by norm_num) (by norm_num)
      (a := -0.091) (b := -0.089) (by norm_num) (by norm_num)
    exact ⟨r, hr, s20 ▸ Set.mem_union_right _ hs⟩

/-- Section 7.4 `Tables 5–6` verification (`MB_DLP_PMM.tex`, lines 1103–1154) at $\phi = 19$:
for $k_0 = 0.01\ \mathrm{GPa/m^2}$, stable at $\chi \in \{0.5, 1, 1.7\}$ and unstable at
$\chi \in \{1.9, 3\}$; for $k_0 = 0.1\ \mathrm{GPa/m^2}$, stability is recovered through $\chi = 3$
with exact real-root localization matching Table 6 (`-0.683` and `-0.031`). -/
theorem alPdMn_complete_table5_table6_stability {n : Vec3} (hn : ‖n‖ = 1) :
    (∀ chiGPa ∈ ({1 / 2, 1, 17 / 10} : Finset ℝ),
      (alPdMnWaveMatrix9Complete chiGPa 0 (1 / 100) (Real.exp 19) 1 n).IsHurwitzStable) ∧
    (∀ chiGPa ∈ ({19 / 10, 3} : Finset ℝ),
      IsSpectrallyUnstable (alPdMnWaveMatrix9Complete chiGPa 0 (1 / 100) (Real.exp 19) 1 n)) ∧
    (∀ chiGPa ∈ ({1 / 2, 1, 19 / 10, 3} : Finset ℝ),
      (alPdMnWaveMatrix9Complete chiGPa 0 (1 / 10) (Real.exp 19) 1 n).IsHurwitzStable) ∧
    (∃ r ∈ Set.Ioo (0.008 : ℝ) 0.009,
      (r : ℂ) ∈ spectrum ℂ
        (alPdMnWaveMatrix9Complete (19 / 10) 0 (1 / 100) (Real.exp 19) 1 n).toComplex) ∧
    (∃ r ∈ Set.Ioo (-0.684 : ℝ) (-0.682),
      (r : ℂ) ∈ spectrum ℂ
        (alPdMnWaveMatrix9Complete 3 0 (1 / 10) (Real.exp 19) 1 n).toComplex) ∧
    (∃ r ∈ Set.Ioo (-0.032 : ℝ) (-0.030),
      (r : ℂ) ∈ spectrum ℂ
        (alPdMnWaveMatrix9Complete 3 0 (1 / 10) (Real.exp 19) 1 n).toComplex) := by
  have hς := Real.exp_pos 19
  have h19 := alPdMn_split_spectra (19 / 10) (1 / 100) (Real.exp 19) hn
  have h30 := alPdMn_split_spectra 3 (1 / 10) (Real.exp 19) hn
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_, fun c hc ↦ ?_, ?_, ?_, ?_⟩
  · rw [alPdMnWaveMatrix9Complete_def,
      waveMatrix9Complete_isHurwitzStable_iff (by simp) hς one_ne_zero
        (by rw [alPdMnSIModuli_zeta, alPdMnSIModuli_k0]; norm_num)
        (by rw [alPdMnSIModuli_zeta, alPdMnSIModuli_gamma, alPdMnSIModuli_k0]; norm_num) hn]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    simp only [alPdMnSIModuli_chi, alPdMnSIModuli_alpha, alPdMnSIModuli_mu,
      alPdMnSIModuli_zeta, alPdMnSIModuli_k0, alPdMnSIModuli_lam, alPdMnSIModuli_gamma,
      mul_zero, add_zero, one_pow, div_one]
    rcases hc with rfl | rfl | rfl <;> norm_num
  · rw [alPdMnWaveMatrix9Complete_def,
      waveMatrix9Complete_isSpectrallyUnstable_iff (by simp) hς one_ne_zero
        (by rw [alPdMnSIModuli_mu]; norm_num)
        (by rw [alPdMnSIModuli_lam, alPdMnSIModuli_mu]; norm_num)
        (by rw [alPdMnSIModuli_zeta, alPdMnSIModuli_k0]; norm_num)
        (by rw [alPdMnSIModuli_zeta, alPdMnSIModuli_gamma, alPdMnSIModuli_k0]; norm_num) hn]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    simp only [alPdMnSIModuli_chi, alPdMnSIModuli_mu, alPdMnSIModuli_zeta, alPdMnSIModuli_k0,
      one_pow, div_one]
    rcases hc with rfl | rfl <;> left <;> norm_num
  · rw [alPdMnWaveMatrix9Complete_def,
      waveMatrix9Complete_isHurwitzStable_iff (by simp) hς one_ne_zero
        (by rw [alPdMnSIModuli_zeta, alPdMnSIModuli_k0]; norm_num)
        (by rw [alPdMnSIModuli_zeta, alPdMnSIModuli_gamma, alPdMnSIModuli_k0]; norm_num) hn]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    simp only [alPdMnSIModuli_chi, alPdMnSIModuli_alpha, alPdMnSIModuli_mu,
      alPdMnSIModuli_zeta, alPdMnSIModuli_k0, alPdMnSIModuli_lam, alPdMnSIModuli_gamma,
      mul_zero, add_zero, one_pow, div_one]
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num
  · obtain ⟨r, hr, _, hs⟩ := modeBlock_real_root_in_Ioo_of_bounds
      (-((10 ^ 9 : ℝ) * 65 / 5100)) (-((10 ^ 9 : ℝ) * (19 / 10)))
      ((10 ^ 9 : ℝ) * (44 / 1000 + 1 / 100)) 5100
      hς exp19_bounds.1 exp19_bounds.2 (by norm_num) (by norm_num)
      (a := 0.008) (b := 0.009) (by norm_num) (by norm_num)
    exact ⟨r, hr, h19 ▸ Set.mem_union_right _ hs⟩
  · obtain ⟨r, hr, _, hs⟩ := modeBlock_real_root_in_Ioo_of_bounds
      (-((10 ^ 9 : ℝ) * 215 / 5100)) (-((10 ^ 9 : ℝ) * 3))
      ((10 ^ 9 : ℝ) * (638 / 10000 + 1 / 10)) 5100
      hς exp19_bounds.1 exp19_bounds.2 (by norm_num) (by norm_num)
      (a := -0.684) (b := -0.682) (by norm_num) (by norm_num)
    exact ⟨r, hr, h30 ▸ Set.mem_union_left _ hs⟩
  · obtain ⟨r, hr, _, hs⟩ := modeBlock_real_root_in_Ioo_of_bounds
      (-((10 ^ 9 : ℝ) * 65 / 5100)) (-((10 ^ 9 : ℝ) * 3))
      ((10 ^ 9 : ℝ) * (44 / 1000 + 1 / 10)) 5100
      hς exp19_bounds.1 exp19_bounds.2 (by norm_num) (by norm_num)
      (a := -0.032) (b := -0.030) (by norm_num) (by norm_num)
    exact ⟨r, hr, h30 ▸ Set.mem_union_right _ hs⟩

/-- **Errata Note 4** (`MB_DLP_PMM.tex`, line 1044): as $\phi \to +\infty$, the spectral abscissa
of `alPdMnWaveMatrix9Dissipative (1 / 10) 0 (Real.exp phi) 1 n` converges to $0$, whereas its
spectral radius stays bounded uniformly away from $0$ (`3748 ≤ √(215·10⁹ / 15300) ≤ ‖z‖` for all
`phi : ℝ`, and `6492 ≤ ‖z‖` for all `15 ≤ phi`), so the spectral radius does not tend to $0$. -/
theorem alPdMn_spectralRadius_not_tendsto_zero_phi_atTop {n : Vec3} (hn : ‖n‖ = 1) :
    Tendsto
      (fun phi : ℝ ↦ (alPdMnWaveMatrix9Dissipative (1 / 10) 0 (Real.exp phi) 1 n).spectralAbscissa)
      atTop (𝓝 0) ∧
    (∀ phi : ℝ, ∃ z ∈ spectrum ℂ
        (alPdMnWaveMatrix9Dissipative (1 / 10) 0 (Real.exp phi) 1 n).toComplex,
      (3748 : ℝ) ≤ Real.sqrt ((215 * 10 ^ 9 : ℝ) / (3 * 5100)) ∧
        Real.sqrt ((215 * 10 ^ 9 : ℝ) / (3 * 5100)) ≤ ‖z‖) ∧
    (∀ phi : ℝ, 15 ≤ phi → ∃ z ∈ spectrum ℂ
        (alPdMnWaveMatrix9Dissipative (1 / 10) 0 (Real.exp phi) 1 n).toComplex,
      (6492 : ℝ) ≤ ‖z‖) ∧
    ¬ Tendsto
      (fun phi : ℝ ↦ sSup ((fun z : ℂ ↦ ‖z‖) ''
        spectrum ℂ (alPdMnWaveMatrix9Dissipative (1 / 10) 0 (Real.exp phi) 1 n).toComplex))
      atTop (𝓝 0) := by
  have htend : Tendsto
      (fun phi : ℝ ↦ (alPdMnWaveMatrix9Dissipative (1 / 10) 0 (Real.exp phi) 1 n).spectralAbscissa)
      atTop (𝓝 0) := by
    simp only [alPdMnWaveMatrix9Dissipative_def, ← waveMatrix9Complete_zero, alPdMnSIModuli_lam,
      alPdMnSIModuli_mu, alPdMnSIModuli_zeta, alPdMnSIModuli_gamma, alPdMnSIModuli_chi,
      alPdMnSIModuli_alpha, alPdMnRho_eq]
    exact tendsto_spectralAbscissa_waveMatrix9Complete_phi_atTop (by norm_num) one_ne_zero
      (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hvieta : ∀ phi : ℝ, ∃ z ∈ spectrum ℂ
      (alPdMnWaveMatrix9Dissipative (1 / 10) 0 (Real.exp phi) 1 n).toComplex,
      (3748 : ℝ) ≤ Real.sqrt ((215 * 10 ^ 9 : ℝ) / (3 * 5100)) ∧
        Real.sqrt ((215 * 10 ^ 9 : ℝ) / (3 * 5100)) ≤ ‖z‖ := fun phi ↦ by
    have hsp := alPdMn_split_spectra (1 / 10) 0 (Real.exp phi) hn
    rw [alPdMnWaveMatrix9Complete_zero] at hsp
    set c₁L : ℝ := -((10 ^ 9 : ℝ) * 215 / 5100)
    obtain ⟨z, hz, hz_norm⟩ := quasicrystalModeBlock_exists_mem_spectrum_norm_ge
      (c₂ := -((10 ^ 9 : ℝ) * (1 / 10)))
      (c₃ := -((10 ^ 9 : ℝ) * (638 / 10000 + 0)) / Real.exp phi) (rho := 5100) (ς := Real.exp phi)
      (show c₁L < 0 by norm_num [c₁L])
    have hce : -c₁L / 3 = (215 * 10 ^ 9 : ℝ) / (3 * 5100) := by dsimp [c₁L]; ring
    have hlb : (3748 : ℝ) ≤ Real.sqrt ((215 * 10 ^ 9 : ℝ) / (3 * 5100)) :=
      (le_of_eq (Real.sqrt_sq (by norm_num)).symm).trans (Real.sqrt_le_sqrt (by norm_num))
    exact ⟨z, hsp ▸ Set.mem_union_left _ hz, hlb, hce ▸ hz_norm⟩
  have hlarge : ∀ phi : ℝ, 15 ≤ phi → ∃ z ∈ spectrum ℂ
      (alPdMnWaveMatrix9Dissipative (1 / 10) 0 (Real.exp phi) 1 n).toComplex,
      (6492 : ℝ) ≤ ‖z‖ := fun phi hphi ↦ by
    have hsp := alPdMn_split_spectra (1 / 10) 0 (Real.exp phi) hn
    rw [alPdMnWaveMatrix9Complete_zero] at hsp
    have hς : 0 < Real.exp phi := Real.exp_pos phi
    have hexp15 : (3000000 : ℝ) ≤ Real.exp phi := by
      have h15 : (3000000 : ℝ) ≤ (2718281828 / 1000000000 : ℝ) ^ 15 := by norm_num
      exact (h15.trans (exp_nat_bounds 15).1).trans (Real.exp_le_exp.mpr hphi)
    set c₁L : ℝ := -((10 ^ 9 : ℝ) * 215 / 5100)
    set c₂ : ℝ := -((10 ^ 9 : ℝ) * (1 / 10))
    set c₃L : ℝ := -((10 ^ 9 : ℝ) * (638 / 10000 + 0)) / Real.exp phi
    have hc₃_neg : 0 < -c₃L := by
      dsimp [c₃L]; rw [neg_div, neg_neg]; positivity
    have hc₃_le : -c₃L ≤ 22 := by
      dsimp [c₃L]; rw [neg_div, neg_neg, div_le_iff₀ hς]; nlinarith
    have hp₀_pos : 0 < c₁L * c₃L - c₂ ^ 2 / (5100 * Real.exp phi) := by
      dsimp [c₁L, c₂, c₃L]
      have hnum : 0 < ((10 ^ 9 : ℝ) * 215 / 5100) * ((10 ^ 9 : ℝ) * (638 / 10000 + 0)) -
          ((10 ^ 9 : ℝ) * (1 / 10)) ^ 2 / 5100 := by norm_num
      have heq : -((10 ^ 9 : ℝ) * 215 / 5100) *
            (-((10 ^ 9 : ℝ) * (638 / 10000 + 0)) / Real.exp phi) -
          (-((10 ^ 9 : ℝ) * (1 / 10))) ^ 2 / (5100 * Real.exp phi) =
          (((10 ^ 9 : ℝ) * 215 / 5100) * ((10 ^ 9 : ℝ) * (638 / 10000 + 0)) -
            ((10 ^ 9 : ℝ) * (1 / 10)) ^ 2 / 5100) / Real.exp phi := by ring
      rw [heq]; exact div_pos hnum hς
    have hrouth : c₁L * c₃L - c₂ ^ 2 / (5100 * Real.exp phi) < (-c₃L) * (-c₁L) := by
      have hpos : 0 < c₂ ^ 2 / (5100 * Real.exp phi) :=
        div_pos (sq_pos_of_ne_zero (by norm_num [c₂])) (mul_pos (by norm_num) hς)
      linarith
    obtain ⟨r, ⟨hr_gt, hr_lt⟩, hr⟩ := cubicCharPoly_exists_real_root_in_Ioo hc₃_neg hp₀_pos hrouth
    set B : ℝ := r - c₃L
    set C : ℝ := -c₁L + r * (r - c₃L)
    have hC_ge : 6492 ^ 2 < C := by
      have h1 : (22 : ℝ) ^ 2 / 4 = 121 := by norm_num
      have h2 : (-c₃L) ^ 2 ≤ 22 ^ 2 := by nlinarith
      have h3 : 4 * (r * (r - c₃L)) ≥ -((-c₃L) ^ 2) := by
        nlinarith [sq_nonneg (2 * r - c₃L)]
      dsimp [C, c₁L] at *
      linarith
    have hB_le : B ^ 2 < 4 * C := by
      have hB_pos : 0 < B := by dsimp [B]; linarith
      have hB_lt : B < 22 := by dsimp [B]; linarith
      have hB_sq : B ^ 2 < 22 ^ 2 := by nlinarith
      linarith
    have hdef := (quasicrystalModeBlock_deflated_roots_of_real_root hr).2 hB_le
    set zPlus : ℂ := ⟨-B / 2, Real.sqrt (4 * C - B ^ 2) / 2⟩
    have hz_norm_sq : ‖zPlus‖ ^ 2 = C := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hs : Real.sqrt (4 * C - B ^ 2) ^ 2 = 4 * C - B ^ 2 := Real.sq_sqrt (by linarith)
      dsimp [zPlus]
      nlinarith
    have hz_ge : (6492 : ℝ) ≤ ‖zPlus‖ :=
      le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg zPlus) (by rw [hz_norm_sq]; exact hC_ge.le)
    exact ⟨zPlus, hsp ▸ Set.mem_union_left _ hdef.1, hz_ge⟩
  refine ⟨htend, hvieta, hlarge, fun hconv ↦ ?_⟩
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hconv 1 one_pos
  obtain ⟨z, hz, hlb, hnorm⟩ := hvieta (max R 15)
  have hmem_im : ‖z‖ ∈ (fun w : ℂ ↦ ‖w‖) ''
      spectrum ℂ (alPdMnWaveMatrix9Dissipative (1 / 10) 0 (Real.exp (max R 15)) 1 n).toComplex :=
    ⟨z, hz, rfl⟩
  have hbdd : BddAbove ((fun w : ℂ ↦ ‖w‖) ''
      spectrum ℂ (alPdMnWaveMatrix9Dissipative (1 / 10) 0 (Real.exp (max R 15)) 1 n).toComplex) :=
    ((Matrix.finite_spectrum _).image _).bddAbove
  have hle_sup := le_csSup hbdd hmem_im
  have hdist : dist (sSup ((fun w : ℂ ↦ ‖w‖) ''
      spectrum ℂ (alPdMnWaveMatrix9Dissipative (1 / 10) 0 (Real.exp (max R 15)) 1 n).toComplex))
      0 < 1 := hR (max R 15) (le_max_left R 15)
  rw [Real.dist_eq, sub_zero, abs_lt] at hdist
  linarith

/-- **Errata Note 5** (`MB_DLP_PMM.tex`, line 1177): at $k_0 = 0.01\ \mathrm{GPa/m^2}$,
$\alpha = 0$, $k = 1$, and any $\varsigma > 0$, the transition at $\chi_{\mathrm{crit}} =
\sqrt{65 \times 0.054} = \sqrt{3.51} \approx 1.8735\ \mathrm{GPa}$ occurs via a real zero
eigenvalue (`0 ∈ spectrum ℂ A.toComplex`) while all non-real eigenvalues (`z.im ≠ 0`) satisfy
`z.re < 0`; beyond threshold at $\chi = 1.9\ \mathrm{GPa}$ ($\varsigma = e^{19}$), the same
non-Hopf real crossing holds with longitudinal real eigenvalue `< -0.3` and positive transverse
real eigenvalue in `(0.008, 0.009)`. -/
theorem alPdMn_k0_001_transition_real_not_hopf {n : Vec3} (hn : ‖n‖ = 1) :
    let chiCrit := Real.sqrt (65 * (54 / 1000))
    chiCrit ∈ Set.Ioo (1.873 : ℝ) 1.874 ∧
    (∀ ς : ℝ, 0 < ς →
      (0 : ℂ) ∈ spectrum ℂ (alPdMnWaveMatrix9Complete chiCrit 0 (1 / 100) ς 1 n).toComplex ∧
      (∀ z ∈ spectrum ℂ (alPdMnWaveMatrix9Complete chiCrit 0 (1 / 100) ς 1 n).toComplex,
        z.im ≠ 0 → z.re < 0)) ∧
    (∀ z ∈ spectrum ℂ
        (alPdMnWaveMatrix9Complete (19 / 10) 0 (1 / 100) (Real.exp 19) 1 n).toComplex,
      z.im ≠ 0 → z.re < 0) ∧
    (∃ rL ∈ Set.Ioo (-0.33 : ℝ) (-0.31),
      (rL : ℂ) ∈ spectrum ℂ
        (alPdMnWaveMatrix9Complete (19 / 10) 0 (1 / 100) (Real.exp 19) 1 n).toComplex) ∧
    (∃ rT ∈ Set.Ioo (0.008 : ℝ) 0.009,
      (rT : ℂ) ∈ spectrum ℂ
        (alPdMnWaveMatrix9Complete (19 / 10) 0 (1 / 100) (Real.exp 19) 1 n).toComplex) := by
  dsimp only
  let chiCrit : ℝ := Real.sqrt (65 * (54 / 1000))
  have hcrit_sq : chiCrit ^ 2 = 65 * (54 / 1000) := Real.sq_sqrt (by norm_num)
  have hcrit_mem : chiCrit ∈ Set.Ioo (1.873 : ℝ) 1.874 :=
    ⟨lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by rw [hcrit_sq]; norm_num),
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hcrit_sq]; norm_num)⟩
  have hc_nonreal : ∀ (ς : ℝ), 0 < ς →
      (0 : ℂ) ∈ spectrum ℂ (alPdMnWaveMatrix9Complete chiCrit 0 (1 / 100) ς 1 n).toComplex ∧
      (∀ z ∈ spectrum ℂ (alPdMnWaveMatrix9Complete chiCrit 0 (1 / 100) ς 1 n).toComplex,
        z.im ≠ 0 → z.re < 0) := fun ς hς ↦ by
    have hsp := alPdMn_split_spectra chiCrit (1 / 100) ς hn
    set c₁L : ℝ := -((10 ^ 9 : ℝ) * 215 / 5100)
    set c₁T : ℝ := -((10 ^ 9 : ℝ) * 65 / 5100)
    set c₂ : ℝ := -((10 ^ 9 : ℝ) * chiCrit)
    set c₃L : ℝ := -((10 ^ 9 : ℝ) * (638 / 10000 + 1 / 100)) / ς
    set c₃T : ℝ := -((10 ^ 9 : ℝ) * (44 / 1000 + 1 / 100)) / ς
    set M_L := quasicrystalModeBlock c₁L c₂ c₃L 5100 ς
    set M_T := quasicrystalModeBlock c₁T c₂ c₃T 5100 ς
    have hp₀T : c₁T * c₃T - c₂ ^ 2 / (5100 * ς) = 0 := by
      dsimp [c₁T, c₂, c₃T]
      rw [show (-((10 ^ 9 : ℝ) * chiCrit)) ^ 2 = (10 ^ 9 : ℝ) ^ 2 * chiCrit ^ 2 by ring,
        hcrit_sq]
      field_simp [hς.ne']; ring
    have h0T : (0 : ℂ) ∈ spectrum ℂ M_T.toComplex := by
      rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero,
        charpoly_quasicrystalModeBlock_eq_cubicCharPoly, hp₀T, aeval_cubicCharPoly]
      simp
    have hL_hurw : M_L.IsHurwitzStable := by
      rw [quasicrystalModeBlock_isHurwitzStable_iff (by norm_num) hς]
      refine ⟨by dsimp [c₃L]; rw [neg_div, neg_lt_zero]; positivity,
        by
          dsimp [c₂]
          exact neg_ne_zero.mpr (mul_ne_zero (by positivity) (by linarith [hcrit_mem.1])),
        ?_⟩
      dsimp [c₁L, c₂, c₃L]
      rw [show (-((10 ^ 9 : ℝ) * chiCrit)) ^ 2 = (10 ^ 9 : ℝ) ^ 2 * chiCrit ^ 2 by ring, hcrit_sq]
      have hnum : (10 ^ 9 : ℝ) ^ 2 * (65 * (54 / 1000)) / 5100 <
          ((10 ^ 9 : ℝ) * 215 / 5100) * ((10 ^ 9 : ℝ) * (638 / 10000 + 1 / 100)) := by norm_num
      have heq1 : (10 ^ 9 : ℝ) ^ 2 * (65 * (54 / 1000)) / (5100 * ς) =
          ((10 ^ 9 : ℝ) ^ 2 * (65 * (54 / 1000)) / 5100) / ς := by ring
      have heq2 : -((10 ^ 9 : ℝ) * 215 / 5100) *
            (-((10 ^ 9 : ℝ) * (638 / 10000 + 1 / 100)) / ς) =
          (((10 ^ 9 : ℝ) * 215 / 5100) * ((10 ^ 9 : ℝ) * (638 / 10000 + 1 / 100))) / ς := by ring
      rw [heq1, heq2]; exact div_lt_div_of_pos_right hnum hς
    refine ⟨hsp ▸ Set.mem_union_right _ h0T, fun z hz hzim ↦ ?_⟩
    rcases hsp ▸ hz with hzL | hzT
    · exact ((Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero _).mp hL_hurw).trans_le'
        (Matrix.re_le_spectralAbscissa hzL)
    · rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero,
        charpoly_quasicrystalModeBlock_eq_cubicCharPoly, hp₀T, cubicCharPoly_def] at hzT
      have hfac : X ^ 3 + C (-c₃T) * X ^ 2 + C (-c₁T) * X + C 0 =
          X * (X ^ 2 + C (-c₃T) * X + C (-c₁T)) := by simp; ring
      rw [hfac, map_mul, mul_eq_zero] at hzT
      rcases hzT with hz0 | hquad
      · exfalso; apply hzim; have : z = 0 := by simpa using hz0
        simp [this]
      · have hq : z ^ 2 + (-c₃T : ℂ) * z + (-c₁T : ℂ) = 0 := by
          simpa only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap,
            Complex.ofReal_neg, add_assoc] using hquad
        have him : (2 * z.re - c₃T) * z.im = 0 := by
          have h := congrArg Complex.im hq
          rw [pow_two] at h
          simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at h
          linarith
        have hc₃_neg : c₃T < 0 := by dsimp [c₃T]; rw [neg_div, neg_lt_zero]; positivity
        have hre0 : 2 * z.re - c₃T = 0 := (mul_eq_zero.mp him).resolve_right hzim
        linarith
  have h19 := alPdMn_split_spectra (19 / 10) (1 / 100) (Real.exp 19) hn
  have hς19 := Real.exp_pos 19
  obtain ⟨rL, hrL, hrL_ev, hrL_spec⟩ := modeBlock_real_root_in_Ioo_of_bounds
    (-((10 ^ 9 : ℝ) * 215 / 5100)) (-((10 ^ 9 : ℝ) * (19 / 10)))
    ((10 ^ 9 : ℝ) * (638 / 10000 + 1 / 100)) 5100
    hς19 exp19_bounds.1 exp19_bounds.2 (by norm_num) (by norm_num)
    (a := -0.33) (b := -0.31) (by norm_num) (by norm_num)
  obtain ⟨rT, hrT, hrT_ev, hrT_spec⟩ := modeBlock_real_root_in_Ioo_of_bounds
    (-((10 ^ 9 : ℝ) * 65 / 5100)) (-((10 ^ 9 : ℝ) * (19 / 10)))
    ((10 ^ 9 : ℝ) * (44 / 1000 + 1 / 100)) 5100
    hς19 exp19_bounds.1 exp19_bounds.2 (by norm_num) (by norm_num)
    (a := 0.008) (b := 0.009) (by norm_num) (by norm_num)
  refine ⟨hcrit_mem, hc_nonreal, fun z hz hzim ↦ ?_,
    ⟨rL, hrL, h19 ▸ Set.mem_union_left _ hrL_spec⟩,
    ⟨rT, hrT, h19 ▸ Set.mem_union_right _ hrT_spec⟩⟩
  rcases h19 ▸ hz with hzL | hzT
  · have hL_hurw : (quasicrystalModeBlock (-((10 ^ 9 : ℝ) * 215 / 5100))
        (-((10 ^ 9 : ℝ) * (19 / 10)))
        (-((10 ^ 9 : ℝ) * (638 / 10000 + 1 / 100)) / Real.exp 19) 5100
        (Real.exp 19)).IsHurwitzStable := by
      rw [quasicrystalModeBlock_isHurwitzStable_iff (by norm_num) hς19]
      refine ⟨by rw [neg_div, neg_lt_zero]; positivity, by norm_num, ?_⟩
      have heq1 : (-((10 ^ 9 : ℝ) * (19 / 10))) ^ 2 / (5100 * Real.exp 19) =
          ((10 ^ 9 : ℝ) * (19 / 10)) ^ 2 / 5100 / Real.exp 19 := by ring
      have heq2 : -((10 ^ 9 : ℝ) * 215 / 5100) *
            (-((10 ^ 9 : ℝ) * (638 / 10000 + 1 / 100)) / Real.exp 19) =
          (((10 ^ 9 : ℝ) * 215 / 5100) * ((10 ^ 9 : ℝ) * (638 / 10000 + 1 / 100))) /
            Real.exp 19 := by ring
      rw [heq1, heq2]; exact div_lt_div_of_pos_right (by norm_num) hς19
    exact ((Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero _).mp hL_hurw).trans_le'
      (Matrix.re_le_spectralAbscissa hzL)
  · set c₁T : ℝ := -((10 ^ 9 : ℝ) * 65 / 5100)
    set c₂ : ℝ := -((10 ^ 9 : ℝ) * (19 / 10))
    set c₃T : ℝ := -((10 ^ 9 : ℝ) * (44 / 1000 + 1 / 100)) / Real.exp 19
    have hc₃_lo : -0.35 < c₃T := by
      dsimp [c₃T]; rw [neg_div, lt_neg, div_lt_iff₀ hς19]
      nlinarith [exp19_bounds.1]
    have hc₃_neg : c₃T < 0 := by dsimp [c₃T]; rw [neg_div, neg_lt_zero]; positivity
    have hfac := cubicCharPoly_factor (-c₃T) (-c₁T) (c₁T * c₃T - c₂ ^ 2 / (5100 * Real.exp 19)) rT
      hrT_ev
    rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero,
      charpoly_quasicrystalModeBlock_eq_cubicCharPoly, hfac, map_mul, mul_eq_zero] at hzT
    rcases hzT with hzr | hquad
    · exfalso; apply hzim
      have : z = (rT : ℂ) := sub_eq_zero.mp (by simpa using hzr)
      simp [this]
    · set B : ℝ := rT - c₃T
      set C : ℝ := -c₁T + rT * (rT - c₃T)
      have hq : z ^ 2 + (B : ℂ) * z + (C : ℂ) = 0 := by
        convert hquad using 1
        simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap, add_assoc]
        dsimp [B, C]; push_cast; ring
      have him : (2 * z.re + B) * z.im = 0 := by
        have h := congrArg Complex.im hq
        rw [pow_two] at h
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_im] at h
        linarith
      have hB_pos : 0 < B := by dsimp [B]; linarith [hrT.1]
      have hre0 : 2 * z.re + B = 0 := (mul_eq_zero.mp him).resolve_right hzim
      linarith

end Papers.arxiv_2410_20570

end
