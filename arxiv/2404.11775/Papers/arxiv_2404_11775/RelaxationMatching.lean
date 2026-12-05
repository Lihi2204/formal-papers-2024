module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Habbershaw, Cory D. Hauck, Jingwei Hu,
   Jeffrey R. Haack, "A Nonlinear, Conservative, Entropic Fokker-Planck Model for Multi-Species
   Collisions", arXiv:2404.11775 (v1), https://arxiv.org/abs/2404.11775. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11775.Defs

/-!
# Boltzmann-Coulomb Relaxation Rate Matching and Tunable Collision Frequencies

Pairwise momentum and temperature relaxation rates for the Boltzmann collision operator with
Coulomb potential and for the multi-species space-homogeneous Lenard-Bernstein (M-LB) model,
explicit parameter-matching formulas for $(\alpha_{i,j}, \beta_{i,j}, \gamma_{i,j})$, physical
admissibility bounds, and tunable collision frequencies $\lambda_{i,j} = \kappa_{i,j}\xi_{i,j}/n_i$
guaranteeing parameter bounds and pairwise conservation symmetries (`arXiv:2404.11775v1`,
Section 5).

## Main declarations

* `Papers.arxiv_2404_11775.coulombXi`, `Papers.arxiv_2404_11775.coulombXi_symm`,
  `Papers.arxiv_2404_11775.coulombXi_pos`, `Papers.arxiv_2404_11775.boltzCMomentumRate`,
  `Papers.arxiv_2404_11775.boltzCTemperatureRate`, `Papers.arxiv_2404_11775.mlbMomentumRate`,
  and `Papers.arxiv_2404_11775.mlbTemperatureRate`: Boltzmann-Coulomb interaction coefficient
  $\xi_{i,j}$ and pairwise momentum and temperature relaxation rates.
* `Papers.arxiv_2404_11775.IsRateMatchedPair`, `Papers.arxiv_2404_11775.matchedAlpha`,
  `Papers.arxiv_2404_11775.matchedBeta`, `Papers.arxiv_2404_11775.matchedGamma`,
  `Papers.arxiv_2404_11775.matchedBeta_eq_of_matchedAlpha`,
  `Papers.arxiv_2404_11775.matchedGamma_eq_of_matchedAlpha`,
  `Papers.arxiv_2404_11775.isRateMatchedPair_iff_eq_matched`,
  `Papers.arxiv_2404_11775.relaxationRates_eq_iff_isRateMatchedPair`,
  `Papers.arxiv_2404_11775.isRateMatchedPair_symm`,
  `Papers.arxiv_2404_11775.beta_gamma_bounds_of_alpha_mem_Icc`, and
  `Papers.arxiv_2404_11775.isPhysicallyAdmissibleParams_matched`: algebraic rate-matching
  equivalence, symmetry transfer across species swaps, and physical parameter bounds.
* `Papers.arxiv_2404_11775.proposedCollisionFreq`, `Papers.arxiv_2404_11775.massThresholdMu`,
  `Papers.arxiv_2404_11775.matchedAlpha_proposedCollisionFreq`,
  `Papers.arxiv_2404_11775.matchedBeta_proposedCollisionFreq`,
  `Papers.arxiv_2404_11775.matchedGamma_proposedCollisionFreq`,
  `Papers.arxiv_2404_11775.matchedAlpha_nonneg_iff_massThresholdMu_le`,
  `Papers.arxiv_2404_11775.proposedCollisionFreq_bounds_and_symmetries`, and
  `Papers.arxiv_2404_11775.coulombXi_proposedCollisionFreq_matching`: tunable collision
  frequencies $\kappa_{i,j}\xi_{i,j}/n_i$, mass-ratio threshold $\mu_{i,j}$, admissibility bounds,
  and pairwise conservation symmetries.

## Source correspondence

* `main.tex` (`arXiv:2404.11775v1`):
  Section 5, and `\label{thm:c}`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2404_11775

open Real
open scoped RealInnerProductSpace

/-! ### 1. Boltzmann-Coulomb Interaction Coefficient and Relaxation Rates -/

section RelaxationRates
variable {N : ℕ}

/-- Pairwise Boltzmann-Coulomb interaction coefficient
$$\xi_{i,j} = \frac{2}{3(2\pi)^{3/2}\epsilon_0^2}
  \frac{|\log\Lambda_{i,j}| (q_i q_j)^2 n_i n_j}{m_i m_j (T_i / m_i + T_j / m_j)^{3/2}}.$$ -/
def coulombXi (eps0 : ℝ) (logLambda : Fin N → Fin N → ℝ) (q m n T : Fin N → ℝ)
    (i j : Fin N) : ℝ :=
  (2 / (3 * (2 * π) ^ ((3 : ℝ) / 2) * eps0 ^ 2)) *
    (|logLambda i j| * (q i * q j) ^ 2 * n i * n j) /
    (m i * m j * (T i / m i + T j / m j) ^ ((3 : ℝ) / 2))
theorem coulombXi_def (eps0 : ℝ) (logLambda : Fin N → Fin N → ℝ) (q m n T : Fin N → ℝ)
    (i j : Fin N) :
    coulombXi eps0 logLambda q m n T i j =
      (2 / (3 * (2 * π) ^ ((3 : ℝ) / 2) * eps0 ^ 2)) *
        (|logLambda i j| * (q i * q j) ^ 2 * n i * n j) /
        (m i * m j * (T i / m i + T j / m j) ^ ((3 : ℝ) / 2)) := rfl

/-- Symmetry $\xi_{i,j} = \xi_{j,i}$ of `coulombXi` whenever
$|\log\Lambda_{i,j}| = |\log\Lambda_{j,i}|$. -/
theorem coulombXi_symm {eps0 : ℝ} {logLambda : Fin N → Fin N → ℝ} {q m n T : Fin N → ℝ}
    {i j : Fin N} (hlog : |logLambda i j| = |logLambda j i|) :
    coulombXi eps0 logLambda q m n T i j = coulombXi eps0 logLambda q m n T j i := by
  rw [coulombXi_def, coulombXi_def, hlog, add_comm (T i / m i) (T j / m j)]; ring

/-- Nonnegativity of `coulombXi` for nonnegative species masses, number densities, and
temperatures. -/
theorem coulombXi_nonneg {eps0 : ℝ} {logLambda : Fin N → Fin N → ℝ} {q m n T : Fin N → ℝ}
    {i j : Fin N} (hmi : 0 ≤ m i) (hmj : 0 ≤ m j) (hni : 0 ≤ n i) (hnj : 0 ≤ n j)
    (hTi : 0 ≤ T i) (hTj : 0 ≤ T j) :
    0 ≤ coulombXi eps0 logLambda q m n T i j := by
  rw [coulombXi_def]; positivity

/-- Strict positivity of `coulombXi` when the permittivity, Coulomb logarithm, and species charges
are nonzero and species masses, number densities, and temperatures are strictly positive. -/
theorem coulombXi_pos {eps0 : ℝ} {logLambda : Fin N → Fin N → ℝ} {q m n T : Fin N → ℝ}
    {i j : Fin N} (heps0 : eps0 ≠ 0) (hlog : logLambda i j ≠ 0) (hqi : q i ≠ 0) (hqj : q j ≠ 0)
    (hmi : 0 < m i) (hmj : 0 < m j) (hni : 0 < n i) (hnj : 0 < n j)
    (hTi : 0 < T i) (hTj : 0 < T j) :
    0 < coulombXi eps0 logLambda q m n T i j := by
  have hq : q i * q j ≠ 0 := mul_ne_zero hqi hqj
  rw [coulombXi_def]; positivity

/-- Pairwise momentum-difference relaxation rate
$\xi_{i,j}(m_i + m_j)(\mathbf{u}_j - \mathbf{u}_i)$ for the Boltzmann collision operator with
Coulomb potential. -/
def boltzCMomentumRate {d : ℕ} (xi : Fin N → Fin N → ℝ) (m : Fin N → ℝ)
    (u : Fin N → Vel d) (i j : Fin N) : Vel d :=
  (xi i j * (m i + m j)) • (u j - u i)
theorem boltzCMomentumRate_def {d : ℕ} (xi : Fin N → Fin N → ℝ) (m : Fin N → ℝ)
    (u : Fin N → Vel d) (i j : Fin N) :
    boltzCMomentumRate xi m u i j = (xi i j * (m i + m j)) • (u j - u i) := rfl

@[simp] theorem boltzCMomentumRate_self {d : ℕ} (xi : Fin N → Fin N → ℝ) (m : Fin N → ℝ)
    (u : Fin N → Vel d) (i : Fin N) : boltzCMomentumRate xi m u i i = 0 := by
  rw [boltzCMomentumRate_def, sub_self, smul_zero]

/-- Pairwise thermal-energy-difference relaxation rate
$\xi_{i,j}\left[d(T_j - T_i) + \frac{m_j - m_i}{2}\|\mathbf{u}_i - \mathbf{u}_j\|^2\right]$
for the Boltzmann collision operator with Coulomb potential. -/
def boltzCTemperatureRate (d : ℕ) (xi : Fin N → Fin N → ℝ) (m : Fin N → ℝ)
    (u : Fin N → Vel d) (T : Fin N → ℝ) (i j : Fin N) : ℝ :=
  xi i j * ((d : ℝ) * (T j - T i) + ((m j - m i) / 2) * ‖u i - u j‖ ^ 2)
theorem boltzCTemperatureRate_def (d : ℕ) (xi : Fin N → Fin N → ℝ) (m : Fin N → ℝ)
    (u : Fin N → Vel d) (T : Fin N → ℝ) (i j : Fin N) :
    boltzCTemperatureRate d xi m u T i j =
      xi i j * ((d : ℝ) * (T j - T i) + ((m j - m i) / 2) * ‖u i - u j‖ ^ 2) := rfl

@[simp] theorem boltzCTemperatureRate_self (d : ℕ) (xi : Fin N → Fin N → ℝ) (m : Fin N → ℝ)
    (u : Fin N → Vel d) (T : Fin N → ℝ) (i : Fin N) :
    boltzCTemperatureRate d xi m u T i i = 0 := by
  rw [boltzCTemperatureRate_def, sub_self, sub_self]; ring

/-- Pairwise momentum-difference relaxation rate
$2 m_i n_i \lambda_{i,j} (1 - \alpha_{i,j})(\mathbf{u}_j - \mathbf{u}_i)$ for the multi-species
Lenard-Bernstein (M-LB) model. -/
def mlbMomentumRate {d : ℕ} (m n : Fin N → ℝ) (lam α : Fin N → Fin N → ℝ)
    (u : Fin N → Vel d) (i j : Fin N) : Vel d :=
  (2 * m i * n i * lam i j * (1 - α i j)) • (u j - u i)
theorem mlbMomentumRate_def {d : ℕ} (m n : Fin N → ℝ) (lam α : Fin N → Fin N → ℝ)
    (u : Fin N → Vel d) (i j : Fin N) :
    mlbMomentumRate m n lam α u i j =
      (2 * m i * n i * lam i j * (1 - α i j)) • (u j - u i) := rfl

@[simp] theorem mlbMomentumRate_self {d : ℕ} (m n : Fin N → ℝ) (lam α : Fin N → Fin N → ℝ)
    (u : Fin N → Vel d) (i : Fin N) : mlbMomentumRate m n lam α u i i = 0 := by
  rw [mlbMomentumRate_def, sub_self, smul_zero]

/-- Expression of `mlbMomentumRate` in terms of `deltaParam`:
`mlbMomentumRate m n lam α u i j = (2 * deltaParam m n lam α i j) • (u j - u i)`. -/
theorem mlbMomentumRate_eq_two_deltaParam_smul {d : ℕ} (m n : Fin N → ℝ)
    (lam α : Fin N → Fin N → ℝ) (u : Fin N → Vel d) (i j : Fin N) :
    mlbMomentumRate m n lam α u i j = (2 * deltaParam m n lam α i j) • (u j - u i) := by
  rw [mlbMomentumRate_def, deltaParam_def]; congr 1; ring

/-- Pairwise thermal-energy-difference relaxation rate
$2 d n_i \lambda_{i,j} (1 - \beta_{i,j})(T_j - T_i) +
(2 n_i \lambda_{i,j}\gamma_{i,j} - \delta_{i,j})\|\mathbf{u}_i - \mathbf{u}_j\|^2$ for the
multi-species Lenard-Bernstein (M-LB) model. -/
def mlbTemperatureRate (d : ℕ) (m n : Fin N → ℝ) (lam α β γ : Fin N → Fin N → ℝ)
    (u : Fin N → Vel d) (T : Fin N → ℝ) (i j : Fin N) : ℝ :=
  2 * (d : ℝ) * n i * lam i j * (1 - β i j) * (T j - T i) +
    (2 * n i * lam i j * γ i j - deltaParam m n lam α i j) * ‖u i - u j‖ ^ 2
theorem mlbTemperatureRate_def (d : ℕ) (m n : Fin N → ℝ) (lam α β γ : Fin N → Fin N → ℝ)
    (u : Fin N → Vel d) (T : Fin N → ℝ) (i j : Fin N) :
    mlbTemperatureRate d m n lam α β γ u T i j =
      2 * (d : ℝ) * n i * lam i j * (1 - β i j) * (T j - T i) +
        (2 * n i * lam i j * γ i j - deltaParam m n lam α i j) * ‖u i - u j‖ ^ 2 := rfl

@[simp] theorem mlbTemperatureRate_self (d : ℕ) (m n : Fin N → ℝ)
    (lam α β γ : Fin N → Fin N → ℝ) (u : Fin N → Vel d) (T : Fin N → ℝ) (i : Fin N) :
    mlbTemperatureRate d m n lam α β γ u T i i = 0 := by
  rw [mlbTemperatureRate_def, sub_self, sub_self, norm_zero]; ring

end RelaxationRates

/-! ### 2. Parameter Matching Conditions, Symmetry Transfer, and Admissibility Bounds -/

section ParameterMatching
variable {N : ℕ}

/-- Pairwise coefficient-matching conditions equating the M-LB momentum and thermal relaxation
rates to the Boltzmann-Coulomb relaxation rates for ordered species pair `(i, j)`. -/
def IsRateMatchedPair (d : ℕ) (m n : Fin N → ℝ) (xi lam α β γ : Fin N → Fin N → ℝ)
    (i j : Fin N) : Prop :=
  (2 * m i * n i * lam i j * (1 - α i j) = xi i j * (m i + m j)) ∧
    (2 * (d : ℝ) * n i * lam i j * (1 - β i j) = (d : ℝ) * xi i j) ∧
    (2 * n i * lam i j * γ i j - deltaParam m n lam α i j = xi i j * ((m j - m i) / 2))

@[simp] theorem isRateMatchedPair_iff (d : ℕ) (m n : Fin N → ℝ)
    (xi lam α β γ : Fin N → Fin N → ℝ) (i j : Fin N) :
    IsRateMatchedPair d m n xi lam α β γ i j ↔
      (2 * m i * n i * lam i j * (1 - α i j) = xi i j * (m i + m j)) ∧
        (2 * (d : ℝ) * n i * lam i j * (1 - β i j) = (d : ℝ) * xi i j) ∧
        (2 * n i * lam i j * γ i j - deltaParam m n lam α i j =
          xi i j * ((m j - m i) / 2)) := Iff.rfl

/-- Matched mixture bulk-velocity weight
$\alpha_{i,j} = 1 - \frac{1}{2}\frac{m_i + m_j}{m_i}\frac{\xi_{i,j}}{n_i \lambda_{i,j}}$. -/
def matchedAlpha (m n : Fin N → ℝ) (xi lam : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  1 - (1 / 2) * ((m i + m j) / m i) * (xi i j / (n i * lam i j))
theorem matchedAlpha_def (m n : Fin N → ℝ) (xi lam : Fin N → Fin N → ℝ) (i j : Fin N) :
    matchedAlpha m n xi lam i j =
      1 - (1 / 2) * ((m i + m j) / m i) * (xi i j / (n i * lam i j)) := rfl

/-- Matched mixture temperature weight
$\beta_{i,j} = 1 - \frac{1}{2}\frac{\xi_{i,j}}{n_i \lambda_{i,j}}$. -/
def matchedBeta (n : Fin N → ℝ) (xi lam : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  1 - (1 / 2) * (xi i j / (n i * lam i j))
theorem matchedBeta_def (n : Fin N → ℝ) (xi lam : Fin N → Fin N → ℝ) (i j : Fin N) :
    matchedBeta n xi lam i j = 1 - (1 / 2) * (xi i j / (n i * lam i j)) := rfl

/-- Matched mixture friction-heating coefficient
$\gamma_{i,j} = \frac{1}{2}\frac{1}{n_i \lambda_{i,j}}
\left[\xi_{i,j}\frac{m_j - m_i}{2} + \delta_{i,j}\right]$. -/
def matchedGamma (m n : Fin N → ℝ) (xi lam α : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  (1 / 2) * (1 / (n i * lam i j)) * (xi i j * ((m j - m i) / 2) + deltaParam m n lam α i j)
theorem matchedGamma_def (m n : Fin N → ℝ) (xi lam α : Fin N → Fin N → ℝ) (i j : Fin N) :
    matchedGamma m n xi lam α i j =
      (1 / 2) * (1 / (n i * lam i j)) *
        (xi i j * ((m j - m i) / 2) + deltaParam m n lam α i j) := rfl

/-- Secondary algebraic expression for `matchedBeta` in terms of `matchedAlpha`:
$\beta_{i,j} = 1 - \frac{m_i}{m_i + m_j}(1 - \alpha_{i,j})$ when $m_i \neq 0$ and
$m_i + m_j \neq 0$. -/
theorem matchedBeta_eq_of_matchedAlpha {m n : Fin N → ℝ} {xi lam : Fin N → Fin N → ℝ}
    {i j : Fin N} (hm : m i ≠ 0) (hsum : m i + m j ≠ 0) :
    matchedBeta n xi lam i j =
      1 - (m i / (m i + m j)) * (1 - matchedAlpha m n xi lam i j) := by
  rw [matchedBeta_def, matchedAlpha_def]
  set r : ℝ := xi i j / (n i * lam i j)
  field_simp [hm, hsum]; ring

/-- Secondary algebraic expression for `matchedGamma` evaluated at `matchedAlpha`:
$\gamma_{i,j} = \frac{m_i m_j}{m_i + m_j}(1 - \alpha_{i,j})$ when $m_i \neq 0$,
$m_i + m_j \neq 0$, $n_i \neq 0$, and $\lambda_{i,j} \neq 0$. -/
theorem matchedGamma_eq_of_matchedAlpha {m n : Fin N → ℝ} {xi lam : Fin N → Fin N → ℝ}
    {i j : Fin N} (hm : m i ≠ 0) (hsum : m i + m j ≠ 0) (hn : n i ≠ 0) (hlam : lam i j ≠ 0) :
    matchedGamma m n xi lam (matchedAlpha m n xi lam) i j =
      (m i * m j / (m i + m j)) * (1 - matchedAlpha m n xi lam i j) := by
  rw [matchedGamma_def, deltaParam_def, matchedAlpha_def]
  field_simp [hm, hsum, hn, hlam]; ring

/-- Under `matchedAlpha` and `matchedBeta` with `m i ≠ 0`, the momentum-exchange coupling
satisfies $\delta_{i,j} = n_i \lambda_{i,j} (1 - \beta_{i,j}) (m_i + m_j)$. -/
theorem deltaParam_matchedAlpha_eq {m n : Fin N → ℝ} {xi lam : Fin N → Fin N → ℝ}
    {i j : Fin N} (hm : m i ≠ 0) :
    deltaParam m n lam (matchedAlpha m n xi lam) i j =
      n i * lam i j * (1 - matchedBeta n xi lam i j) * (m i + m j) := by
  rw [deltaParam_def, matchedAlpha_def, matchedBeta_def]
  set r : ℝ := xi i j / (n i * lam i j)
  field_simp [hm]; ring

/-- Under `matchedAlpha` with `m i ≠ 0`, `n i ≠ 0`, and `lam i j ≠ 0`, the momentum-exchange
coupling simplifies to $\delta_{i,j} = \frac{1}{2}\xi_{i,j}(m_i + m_j)$. -/
theorem deltaParam_matchedAlpha_eq_xi {m n : Fin N → ℝ} {xi lam : Fin N → Fin N → ℝ}
    {i j : Fin N} (hm : m i ≠ 0) (hn : n i ≠ 0) (hlam : lam i j ≠ 0) :
    deltaParam m n lam (matchedAlpha m n xi lam) i j = (1 / 2) * xi i j * (m i + m j) := by
  rw [deltaParam_def, matchedAlpha_def]
  field_simp [hm, hn, hlam]; ring

/-- Under `matchedAlpha`, `matchedBeta`, and `matchedGamma` with `m i ≠ 0`, `n i ≠ 0`, and
`lam i j ≠ 0`, the friction-heating factor satisfies
$n_i \lambda_{i,j} \gamma_{i,j} = n_i \lambda_{i,j} (1 - \beta_{i,j}) m_j$. -/
theorem mul_matchedGamma_matchedAlpha_eq {m n : Fin N → ℝ} {xi lam : Fin N → Fin N → ℝ}
    {i j : Fin N} (hm : m i ≠ 0) (hn : n i ≠ 0) (hlam : lam i j ≠ 0) :
    n i * lam i j * matchedGamma m n xi lam (matchedAlpha m n xi lam) i j =
      n i * lam i j * (1 - matchedBeta n xi lam i j) * m j := by
  rw [matchedGamma_def, deltaParam_def, matchedAlpha_def, matchedBeta_def]
  field_simp [hm, hn, hlam]; ring

/-- For nonzero dimension `d ≠ 0`, species mass `m i ≠ 0`, number density `n i ≠ 0`, and
collision frequency `lam i j ≠ 0`, the pairwise matching predicate `IsRateMatchedPair` holds if
and only if `(α i j, β i j, γ i j)` equal `(matchedAlpha, matchedBeta, matchedGamma)`. -/
theorem isRateMatchedPair_iff_eq_matched {d : ℕ} (hd : d ≠ 0) {m n : Fin N → ℝ}
    {xi lam α β γ : Fin N → Fin N → ℝ} {i j : Fin N}
    (hm : m i ≠ 0) (hn : n i ≠ 0) (hlam : lam i j ≠ 0) :
    IsRateMatchedPair d m n xi lam α β γ i j ↔
      α i j = matchedAlpha m n xi lam i j ∧
        β i j = matchedBeta n xi lam i j ∧
        γ i j = matchedGamma m n xi lam α i j := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [isRateMatchedPair_iff, matchedAlpha_def, matchedBeta_def, matchedGamma_def]
  refine ⟨fun ⟨hα, hβ, hγ⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hα, hβ, hγ⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · field_simp [hm, hn, hlam]; ring_nf at hα ⊢; linarith
  · have hβ' : 2 * n i * lam i j * (1 - β i j) = xi i j :=
      mul_left_cancel₀ hd_ne (by ring_nf at hβ ⊢; linarith)
    field_simp [hn, hlam]; ring_nf at hβ' ⊢; linarith
  · field_simp [hn, hlam]; ring_nf at hγ ⊢; linarith
  · rw [hα]; field_simp [hm, hn, hlam]; ring
  · rw [hβ]; field_simp [hn, hlam]; ring
  · rw [hγ]; field_simp [hn, hlam]; ring

/-- The parameter triple `(matchedAlpha, matchedBeta, matchedGamma)` satisfies
`IsRateMatchedPair` in every velocity dimension `d` whenever `m i ≠ 0`, `n i ≠ 0`, and
`lam i j ≠ 0`. -/
theorem isRateMatchedPair_matched (d : ℕ) {m n : Fin N → ℝ} {xi lam : Fin N → Fin N → ℝ}
    {i j : Fin N} (hm : m i ≠ 0) (hn : n i ≠ 0) (hlam : lam i j ≠ 0) :
    IsRateMatchedPair d m n xi lam (matchedAlpha m n xi lam) (matchedBeta n xi lam)
      (matchedGamma m n xi lam (matchedAlpha m n xi lam)) i j := by
  rw [isRateMatchedPair_iff, matchedAlpha_def, matchedBeta_def, matchedGamma_def]
  refine ⟨by field_simp [hm, hn, hlam]; ring, by field_simp [hn, hlam]; ring,
    by field_simp [hn, hlam]; ring⟩

/-- Whenever `IsRateMatchedPair d m n xi lam α β γ i j` holds, the pairwise M-LB momentum and
temperature relaxation rates coincide identically with the Boltzmann-Coulomb relaxation rates for
all velocity profiles `u` and temperature profiles `T`. -/
theorem relaxationRates_eq_of_isRateMatchedPair {d : ℕ} {m n : Fin N → ℝ}
    {xi lam α β γ : Fin N → Fin N → ℝ} {i j : Fin N}
    (h : IsRateMatchedPair d m n xi lam α β γ i j) (u : Fin N → Vel d) (T : Fin N → ℝ) :
    mlbMomentumRate m n lam α u i j = boltzCMomentumRate xi m u i j ∧
      mlbTemperatureRate d m n lam α β γ u T i j = boltzCTemperatureRate d xi m u T i j := by
  rcases h with ⟨hα, hβ, hγ⟩
  exact ⟨by rw [mlbMomentumRate_def, boltzCMomentumRate_def, hα],
    by rw [mlbTemperatureRate_def, boltzCTemperatureRate_def, hβ, hγ]; ring⟩

/-- In positive velocity dimension `0 < d`, the M-LB momentum and temperature relaxation rates
agree with the Boltzmann-Coulomb relaxation rates across all bulk velocities `u` and temperatures
`T` if and only if either `i = j` or `IsRateMatchedPair d m n xi lam α β γ i j` holds. -/
theorem relaxationRates_eq_iff_isRateMatchedPair {d : ℕ} (hd : 0 < d)
    (m n : Fin N → ℝ) (xi lam α β γ : Fin N → Fin N → ℝ) (i j : Fin N) :
    (∀ (u : Fin N → Vel d) (T : Fin N → ℝ),
      mlbMomentumRate m n lam α u i j = boltzCMomentumRate xi m u i j ∧
        mlbTemperatureRate d m n lam α β γ u T i j = boltzCTemperatureRate d xi m u T i j) ↔
      (i = j ∨ IsRateMatchedPair d m n xi lam α β γ i j) := by
  refine ⟨fun hall ↦ ?_, fun h u T ↦ ?_⟩
  · by_cases hij : i = j
    · exact Or.inl hij
    · let e0 : Vel d := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩
      have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 ⟨0, hd⟩
      let u1 : Fin N → Vel d := fun k ↦ if k = j then e0 else 0
      have hu_ji : u1 j - u1 i = e0 := by simp [u1, hij]
      have hu_ij : u1 i - u1 j = -e0 := by simp [u1, hij]
      refine Or.inr ⟨?_, ?_, ?_⟩
      · have hm := congrArg (fun w : Vel d ↦ ⟪e0, w⟫) (hall u1 0).1
        rw [mlbMomentumRate_def, boltzCMomentumRate_def, hu_ji, real_inner_smul_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, he0_norm] at hm
        linarith
      · let T1 : Fin N → ℝ := fun k ↦ if k = j then 1 else 0
        have hT := (hall 0 T1).2
        simp only [mlbTemperatureRate_def, boltzCTemperatureRate_def, T1, hij, ↓reduceIte,
          sub_zero, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, add_zero, mul_one] at hT
        linarith
      · have hT := (hall u1 0).2
        rw [mlbTemperatureRate_def, boltzCTemperatureRate_def, hu_ij, norm_neg, he0_norm] at hT
        simp only [Pi.zero_apply, sub_self, one_pow] at hT
        linarith
  · rcases h with rfl | hmatch
    · simp
    · exact relaxationRates_eq_of_isRateMatchedPair hmatch u T

/-- Under the pairwise model conservation symmetries `IsModelSymmetric m n lam α β γ` and
interaction symmetry `xi i j = xi j i`, rate matching for `(i, j)` transfers to `(j, i)`. -/
theorem isRateMatchedPair_symm {d : ℕ} {m n : Fin N → ℝ} {xi lam α β γ : Fin N → Fin N → ℝ}
    {i j : Fin N} (hsym : IsModelSymmetric m n lam α β γ) (hxi : xi i j = xi j i)
    (h : IsRateMatchedPair d m n xi lam α β γ i j) :
    IsRateMatchedPair d m n xi lam α β γ j i := by
  rcases h with ⟨hα, hβ, hγ⟩
  have hδ := hsym.delta_symm i j
  have hβs := hsym.beta_symm i j
  have hγs := hsym.gamma_symm i j
  rw [deltaParam_def, deltaParam_def] at hδ
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -2 * hδ + hα + (m i + m j) * hxi
  · linear_combination -2 * (d : ℝ) * hβs + hβ + (d : ℝ) * hxi
  · rw [hxi] at hγ; linarith

/-- For positive species masses `0 < m i` and `0 < m j`, if `β i j` and `γ i j` are given by the
rate-matched algebraic relations in terms of `α i j` with `0 ≤ α i j ≤ 1`, then
`0 ≤ β i j ≤ 1` and `0 ≤ γ i j`. -/
theorem beta_gamma_bounds_of_alpha_mem_Icc {m : Fin N → ℝ} {α β γ : Fin N → Fin N → ℝ}
    {i j : Fin N} (hmi : 0 < m i) (hmj : 0 < m j)
    (hβ : β i j = 1 - (m i / (m i + m j)) * (1 - α i j))
    (hγ : γ i j = (m i * m j / (m i + m j)) * (1 - α i j))
    (hα : 0 ≤ α i j ∧ α i j ≤ 1) :
    (0 ≤ β i j ∧ β i j ≤ 1) ∧ 0 ≤ γ i j := by
  have hsum : 0 < m i + m j := add_pos hmi hmj
  have h1α_nonneg : 0 ≤ 1 - α i j := sub_nonneg.mpr hα.2
  have hfrac_le_one : m i / (m i + m j) ≤ 1 := (div_le_one hsum).mpr (by linarith)
  have hprod_le_one : (m i / (m i + m j)) * (1 - α i j) ≤ 1 := by
    calc (m i / (m i + m j)) * (1 - α i j)
        ≤ 1 * 1 := mul_le_mul hfrac_le_one (by linarith [hα.1]) h1α_nonneg zero_le_one
      _ = 1 := mul_one 1
  have hprod_nonneg : 0 ≤ (m i / (m i + m j)) * (1 - α i j) := by positivity
  exact ⟨⟨by linarith, by linarith⟩, by rw [hγ]; positivity⟩

/-- If `0 < m i` for all species, `n i ≠ 0`, `lam i j ≠ 0`, and `0 ≤ matchedAlpha ≤ 1` for all
pairs `(i, j)`, then `(matchedAlpha, matchedBeta, matchedGamma)` satisfies
`IsPhysicallyAdmissibleParams`. -/
theorem isPhysicallyAdmissibleParams_matched {m n : Fin N → ℝ} {xi lam : Fin N → Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (hn : ∀ i, n i ≠ 0) (hlam : ∀ i j, lam i j ≠ 0)
    (hα : ∀ i j, 0 ≤ matchedAlpha m n xi lam i j ∧ matchedAlpha m n xi lam i j ≤ 1) :
    IsPhysicallyAdmissibleParams (matchedAlpha m n xi lam) (matchedBeta n xi lam)
      (matchedGamma m n xi lam (matchedAlpha m n xi lam)) := by
  rw [isPhysicallyAdmissibleParams_iff]
  intro i j
  have hsum : m i + m j ≠ 0 := (add_pos (hm i) (hm j)).ne'
  exact ⟨hα i j, beta_gamma_bounds_of_alpha_mem_Icc (hm i) (hm j)
    (matchedBeta_eq_of_matchedAlpha (hm i).ne' hsum)
    (matchedGamma_eq_of_matchedAlpha (hm i).ne' hsum (hn i) (hlam i j)) (hα i j)⟩

/-- Strict parameter inequalities: for `0 < m i`, `0 < m j`, and `α i j < 1`, the rate-matched
expressions yield `β i j < 1` and `0 < γ i j`. -/
theorem beta_lt_one_and_gamma_pos_of_alpha_lt_one {m : Fin N → ℝ} {α β γ : Fin N → Fin N → ℝ}
    {i j : Fin N} (hmi : 0 < m i) (hmj : 0 < m j)
    (hβ : β i j = 1 - (m i / (m i + m j)) * (1 - α i j))
    (hγ : γ i j = (m i * m j / (m i + m j)) * (1 - α i j))
    (hα : α i j < 1) :
    β i j < 1 ∧ 0 < γ i j := by
  have h1α : 0 < 1 - α i j := sub_pos.mpr hα
  have hβ_term : 0 < (m i / (m i + m j)) * (1 - α i j) := by positivity
  exact ⟨by linarith, by rw [hγ]; positivity⟩

end ParameterMatching

/-! ### 3. Tunable Collision Frequencies and Pairwise Conservation Symmetries -/

section TunableCollisionFrequencies
variable {N : ℕ}

/-- Proposed tunable collision frequency $\lambda_{i,j} = \frac{\kappa_{i,j}\xi_{i,j}}{n_i}$. -/
def proposedCollisionFreq (n : Fin N → ℝ) (kappa xi : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  kappa i j * xi i j / n i
theorem proposedCollisionFreq_def (n : Fin N → ℝ) (kappa xi : Fin N → Fin N → ℝ) (i j : Fin N) :
    proposedCollisionFreq n kappa xi i j = kappa i j * xi i j / n i := rfl

/-- Nonvanishing of `proposedCollisionFreq` when `n i ≠ 0`, `kappa i j ≠ 0`, and `xi i j ≠ 0`. -/
theorem proposedCollisionFreq_ne_zero {n : Fin N → ℝ} {kappa xi : Fin N → Fin N → ℝ}
    {i j : Fin N} (hn : n i ≠ 0) (hkappa : kappa i j ≠ 0) (hxi : xi i j ≠ 0) :
    proposedCollisionFreq n kappa xi i j ≠ 0 := by
  rw [proposedCollisionFreq_def]; exact div_ne_zero (mul_ne_zero hkappa hxi) hn

/-- Positivity of `proposedCollisionFreq` when `0 < n i`, `0 < kappa i j`, and `0 < xi i j`. -/
theorem proposedCollisionFreq_pos {n : Fin N → ℝ} {kappa xi : Fin N → Fin N → ℝ}
    {i j : Fin N} (hn : 0 < n i) (hkappa : 0 < kappa i j) (hxi : 0 < xi i j) :
    0 < proposedCollisionFreq n kappa xi i j := by
  rw [proposedCollisionFreq_def]; positivity

/-- Mass-ratio threshold $\mu_{i,j} = \frac{m_i + m_j}{2 m_i}$ governing nonnegativity of the
matched velocity weight $\alpha_{i,j}$. -/
def massThresholdMu (m : Fin N → ℝ) (i j : Fin N) : ℝ := (m i + m j) / (2 * m i)
theorem massThresholdMu_def (m : Fin N → ℝ) (i j : Fin N) :
    massThresholdMu m i j = (m i + m j) / (2 * m i) := rfl

/-- For positive species masses `0 < m i` and `0 < m j`, the threshold `massThresholdMu m i j`
strictly exceeds `1 / 2`. -/
theorem one_half_lt_massThresholdMu {m : Fin N → ℝ} {i j : Fin N}
    (hmi : 0 < m i) (hmj : 0 < m j) : (1 / 2 : ℝ) < massThresholdMu m i j := by
  rw [massThresholdMu_def]
  have hsplit : (m i + m j) / (2 * m i) = 1 / 2 + m j / (2 * m i) := by field_simp [hmi.ne']
  have hpos : 0 < m j / (2 * m i) := by positivity
  linarith

/-- Strict positivity of `massThresholdMu m i j` for positive species masses `0 < m i` and
`0 < m j`. -/
theorem massThresholdMu_pos {m : Fin N → ℝ} {i j : Fin N} (hmi : 0 < m i) (hmj : 0 < m j) :
    0 < massThresholdMu m i j := by linarith [one_half_lt_massThresholdMu hmi hmj]

/-- Under `proposedCollisionFreq`, `matchedAlpha` simplifies to
$1 - \frac{\mu_{i,j}}{\kappa_{i,j}}$ whenever `n i ≠ 0`, `xi i j ≠ 0`, and `kappa i j ≠ 0`. -/
theorem matchedAlpha_proposedCollisionFreq {m n : Fin N → ℝ}
    {kappa xi : Fin N → Fin N → ℝ} {i j : Fin N}
    (hn : n i ≠ 0) (hxi : xi i j ≠ 0) (hkappa : kappa i j ≠ 0) :
    matchedAlpha m n xi (proposedCollisionFreq n kappa xi) i j =
      1 - massThresholdMu m i j / kappa i j := by
  have hcancel : xi i j / (n i * proposedCollisionFreq n kappa xi i j) = 1 / kappa i j := by
    rw [proposedCollisionFreq_def]; field_simp [hn, hxi, hkappa]
  rw [matchedAlpha_def, hcancel, massThresholdMu_def, div_mul_eq_div_div_swap]; ring

/-- Under `proposedCollisionFreq`, `matchedBeta` simplifies to $1 - \frac{1}{2\kappa_{i,j}}$
whenever `n i ≠ 0`, `xi i j ≠ 0`, and `kappa i j ≠ 0`. -/
theorem matchedBeta_proposedCollisionFreq {n : Fin N → ℝ} {kappa xi : Fin N → Fin N → ℝ}
    {i j : Fin N} (hn : n i ≠ 0) (hxi : xi i j ≠ 0) (hkappa : kappa i j ≠ 0) :
    matchedBeta n xi (proposedCollisionFreq n kappa xi) i j = 1 - 1 / (2 * kappa i j) := by
  rw [matchedBeta_def, proposedCollisionFreq_def]; field_simp [hn, hxi, hkappa]

/-- Under `proposedCollisionFreq`, `matchedGamma` evaluated at `matchedAlpha` simplifies to
$\frac{m_j}{2\kappa_{i,j}}$ whenever `m i ≠ 0`, `n i ≠ 0`, `xi i j ≠ 0`, and
`kappa i j ≠ 0`. -/
theorem matchedGamma_proposedCollisionFreq {m n : Fin N → ℝ} {kappa xi : Fin N → Fin N → ℝ}
    {i j : Fin N} (hm : m i ≠ 0) (hn : n i ≠ 0) (hxi : xi i j ≠ 0) (hkappa : kappa i j ≠ 0) :
    matchedGamma m n xi (proposedCollisionFreq n kappa xi)
      (matchedAlpha m n xi (proposedCollisionFreq n kappa xi)) i j =
      m j / (2 * kappa i j) := by
  rw [matchedGamma_def, deltaParam_def, matchedAlpha_def, proposedCollisionFreq_def]
  field_simp [hm, hn, hxi, hkappa]; ring

/-- For `0 < m i`, `0 < m j`, `n i ≠ 0`, `xi i j ≠ 0`, and `0 < kappa i j`, the matched velocity
weight under `proposedCollisionFreq` satisfies `matchedAlpha < 1`. -/
theorem matchedAlpha_lt_one_proposedCollisionFreq {m n : Fin N → ℝ}
    {kappa xi : Fin N → Fin N → ℝ} {i j : Fin N}
    (hmi : 0 < m i) (hmj : 0 < m j) (hn : n i ≠ 0) (hxi : xi i j ≠ 0) (hkappa : 0 < kappa i j) :
    matchedAlpha m n xi (proposedCollisionFreq n kappa xi) i j < 1 := by
  rw [matchedAlpha_proposedCollisionFreq hn hxi hkappa.ne']
  linarith [div_pos (massThresholdMu_pos hmi hmj) hkappa]

/-- For `m i ≠ 0`, `n i ≠ 0`, `xi i j ≠ 0`, and `0 < kappa i j`, nonnegativity of `matchedAlpha`
under `proposedCollisionFreq` is equivalent to the threshold bound
`massThresholdMu m i j ≤ kappa i j`. -/
theorem matchedAlpha_nonneg_iff_massThresholdMu_le {m n : Fin N → ℝ}
    {kappa xi : Fin N → Fin N → ℝ} {i j : Fin N}
    (hm : m i ≠ 0) (hn : n i ≠ 0) (hxi : xi i j ≠ 0) (hkappa : 0 < kappa i j) :
    0 ≤ matchedAlpha m n xi (proposedCollisionFreq n kappa xi) i j ↔
      massThresholdMu m i j ≤ kappa i j := by
  have heq : matchedAlpha m n xi (proposedCollisionFreq n kappa xi) i j =
      1 - (m i + m j) / (2 * m i * kappa i j) := by
    rw [matchedAlpha_def, proposedCollisionFreq_def]; field_simp [hm, hn, hxi, hkappa.ne']
  rw [heq, massThresholdMu_def, div_mul_eq_div_div, sub_nonneg, div_le_one hkappa]

/-- For `0 < m i`, `0 < m j`, `n i ≠ 0`, `xi i j ≠ 0`, and `0 < kappa i j`, the unit-interval
membership `0 ≤ matchedAlpha ∧ matchedAlpha ≤ 1` under `proposedCollisionFreq` is equivalent to
`massThresholdMu m i j ≤ kappa i j`. -/
theorem matchedAlpha_mem_Icc_iff_massThresholdMu_le {m n : Fin N → ℝ}
    {kappa xi : Fin N → Fin N → ℝ} {i j : Fin N}
    (hmi : 0 < m i) (hmj : 0 < m j) (hn : n i ≠ 0) (hxi : xi i j ≠ 0) (hkappa : 0 < kappa i j) :
    (0 ≤ matchedAlpha m n xi (proposedCollisionFreq n kappa xi) i j ∧
      matchedAlpha m n xi (proposedCollisionFreq n kappa xi) i j ≤ 1) ↔
      massThresholdMu m i j ≤ kappa i j :=
  ⟨fun h ↦ (matchedAlpha_nonneg_iff_massThresholdMu_le hmi.ne' hn hxi hkappa).mp h.1,
    fun hμ ↦ ⟨(matchedAlpha_nonneg_iff_massThresholdMu_le hmi.ne' hn hxi hkappa).mpr hμ,
      (matchedAlpha_lt_one_proposedCollisionFreq hmi hmj hn hxi hkappa).le⟩⟩

/-- Under `proposedCollisionFreq` and `matchedAlpha` with `m i ≠ 0`, `n i ≠ 0`, `xi i j ≠ 0`,
and `kappa i j ≠ 0`, the momentum-exchange coupling equals $\xi_{i,j}\frac{m_i + m_j}{2}$. -/
theorem deltaParam_proposedCollisionFreq {m n : Fin N → ℝ} {kappa xi : Fin N → Fin N → ℝ}
    {i j : Fin N} (hm : m i ≠ 0) (hn : n i ≠ 0) (hxi : xi i j ≠ 0) (hkappa : kappa i j ≠ 0) :
    deltaParam m n (proposedCollisionFreq n kappa xi)
      (matchedAlpha m n xi (proposedCollisionFreq n kappa xi)) i j =
      xi i j * ((m i + m j) / 2) := by
  rw [deltaParam_matchedAlpha_eq_xi hm hn (proposedCollisionFreq_ne_zero hn hkappa hxi)]; ring

/-- Under `proposedCollisionFreq` and `matchedBeta` with `n i ≠ 0`, `xi i j ≠ 0`, and
`kappa i j ≠ 0`, the thermal-exchange weight satisfies
$n_i \lambda_{i,j} (1 - \beta_{i,j}) = \frac{\xi_{i,j}}{2}$. -/
theorem mul_one_sub_matchedBeta_proposedCollisionFreq {n : Fin N → ℝ}
    {kappa xi : Fin N → Fin N → ℝ} {i j : Fin N}
    (hn : n i ≠ 0) (hxi : xi i j ≠ 0) (hkappa : kappa i j ≠ 0) :
    n i * proposedCollisionFreq n kappa xi i j *
      (1 - matchedBeta n xi (proposedCollisionFreq n kappa xi) i j) =
      xi i j / 2 := by
  rw [matchedBeta_proposedCollisionFreq hn hxi hkappa, proposedCollisionFreq_def]
  field_simp [hn, hxi, hkappa]; ring

/-- Under `proposedCollisionFreq`, `matchedAlpha`, and `matchedGamma` with `m i ≠ 0`, `n i ≠ 0`,
`xi i j ≠ 0`, and `kappa i j ≠ 0`, the friction-heating asymmetry combination equals
$\delta_{i,j} - 2 n_i \lambda_{i,j} \gamma_{i,j} = \xi_{i,j}\frac{m_i - m_j}{2}$. -/
theorem deltaParam_sub_two_mul_matchedGamma_proposedCollisionFreq {m n : Fin N → ℝ}
    {kappa xi : Fin N → Fin N → ℝ} {i j : Fin N}
    (hm : m i ≠ 0) (hn : n i ≠ 0) (hxi : xi i j ≠ 0) (hkappa : kappa i j ≠ 0) :
    let lam := proposedCollisionFreq n kappa xi
    let α := matchedAlpha m n xi lam
    deltaParam m n lam α i j - 2 * n i * lam i j * matchedGamma m n xi lam α i j =
      xi i j * ((m i - m j) / 2) := by
  dsimp only
  rw [deltaParam_proposedCollisionFreq hm hn hxi hkappa,
    matchedGamma_proposedCollisionFreq hm hn hxi hkappa, proposedCollisionFreq_def]
  field_simp [hn, hkappa]; ring

/-- When collision frequencies are given by `proposedCollisionFreq n kappa xi` with positive
masses `0 < m i`, positive number densities `0 < n i`, symmetric nonvanishing interaction
coefficients `xi i j = xi j i ≠ 0`, and tunable parameters satisfying
`massThresholdMu m i j ≤ kappa i j`, the matched parameters `(α, β, γ)` satisfy
`0 ≤ α i j ≤ 1`, full physical admissibility `IsPhysicallyAdmissibleParams α β γ`, strict bounds
`α i j < 1`, `β i j < 1`, and `0 < γ i j`, positivity `0 < xi i j → 0 < lam i j`, and all three
pairwise conservation symmetries `IsModelSymmetric m n lam α β γ`. -/
theorem proposedCollisionFreq_bounds_and_symmetries {m n : Fin N → ℝ}
    {kappa xi : Fin N → Fin N → ℝ} (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    (hxi_symm : ∀ i j, xi i j = xi j i) (hxi_ne : ∀ i j, xi i j ≠ 0)
    (hkappa : ∀ i j, massThresholdMu m i j ≤ kappa i j) :
    let lam := proposedCollisionFreq n kappa xi
    let α := matchedAlpha m n xi lam
    let β := matchedBeta n xi lam
    let γ := matchedGamma m n xi lam α
    (∀ i j, 0 ≤ α i j ∧ α i j ≤ 1) ∧
      IsPhysicallyAdmissibleParams α β γ ∧
      (∀ i j, α i j < 1 ∧ β i j < 1 ∧ 0 < γ i j) ∧
      (∀ i j, 0 < xi i j → 0 < lam i j) ∧
      IsModelSymmetric m n lam α β γ := by
  intro lam α β γ
  have hkappa_pos : ∀ i j, 0 < kappa i j := fun i j ↦
    lt_of_lt_of_le (massThresholdMu_pos (hm i) (hm j)) (hkappa i j)
  have hlam_ne : ∀ i j, lam i j ≠ 0 := fun i j ↦
    proposedCollisionFreq_ne_zero (hn i).ne' (hkappa_pos i j).ne' (hxi_ne i j)
  have hα_Icc : ∀ i j, 0 ≤ α i j ∧ α i j ≤ 1 := fun i j ↦
    (matchedAlpha_mem_Icc_iff_massThresholdMu_le (hm i) (hm j) (hn i).ne' (hxi_ne i j)
      (hkappa_pos i j)).mpr (hkappa i j)
  have hadm : IsPhysicallyAdmissibleParams α β γ :=
    isPhysicallyAdmissibleParams_matched hm (fun i ↦ (hn i).ne') hlam_ne hα_Icc
  have hstrict : ∀ i j, α i j < 1 ∧ β i j < 1 ∧ 0 < γ i j := fun i j ↦ by
    have hα_lt : α i j < 1 := matchedAlpha_lt_one_proposedCollisionFreq (hm i) (hm j) (hn i).ne'
      (hxi_ne i j) (hkappa_pos i j)
    have hsum : m i + m j ≠ 0 := (add_pos (hm i) (hm j)).ne'
    exact ⟨hα_lt, beta_lt_one_and_gamma_pos_of_alpha_lt_one (hm i) (hm j)
      (matchedBeta_eq_of_matchedAlpha (hm i).ne' hsum)
      (matchedGamma_eq_of_matchedAlpha (hm i).ne' hsum (hn i).ne' (hlam_ne i j)) hα_lt⟩
  have hsym : IsModelSymmetric m n lam α β γ := by
    rw [isModelSymmetric_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [deltaParam_proposedCollisionFreq (hm i).ne' (hn i).ne' (hxi_ne i j)
        (hkappa_pos i j).ne', deltaParam_proposedCollisionFreq (hm j).ne' (hn j).ne' (hxi_ne j i)
        (hkappa_pos j i).ne', hxi_symm i j, add_comm]
    · rw [mul_one_sub_matchedBeta_proposedCollisionFreq (hn i).ne' (hxi_ne i j)
        (hkappa_pos i j).ne', mul_one_sub_matchedBeta_proposedCollisionFreq (hn j).ne' (hxi_ne j i)
        (hkappa_pos j i).ne', hxi_symm i j]
    · have h1 := deltaParam_sub_two_mul_matchedGamma_proposedCollisionFreq (hm i).ne' (hn i).ne'
        (hxi_ne i j) (hkappa_pos i j).ne'
      have h2 := deltaParam_sub_two_mul_matchedGamma_proposedCollisionFreq (hm j).ne' (hn j).ne'
        (hxi_ne j i) (hkappa_pos j i).ne'
      dsimp only at h1 h2
      change deltaParam m n lam α i j - 2 * n i * lam i j * γ i j =
        2 * n j * lam j i * γ j i - deltaParam m n lam α j i
      rw [hxi_symm i j] at h1; linarith
  exact ⟨hα_Icc, hadm, hstrict,
    fun i j hxi_pos ↦ proposedCollisionFreq_pos (hn i) (hkappa_pos i j) hxi_pos, hsym⟩

/-- End-to-end Boltzmann-Coulomb rate matching for a multi-species plasma: for nonzero
permittivity `eps0 ≠ 0`, symmetric nonzero Coulomb logarithms, nonzero species charges, strictly
positive species masses, number densities, and temperatures, and tunable collision-frequency
multipliers `massThresholdMu m i j ≤ kappa i j`, the Coulomb interaction matrix `coulombXi` and
proposed collision frequencies `proposedCollisionFreq` yield strictly positive `xi` and `lam`,
physically admissible parameters `(α, β, γ)` with `α i j < 1`, `β i j < 1`, `0 < γ i j`, full
pairwise conservation symmetries `IsModelSymmetric`, and exact momentum and thermal relaxation
rate matching across every velocity dimension `d`. -/
theorem coulombXi_proposedCollisionFreq_matching {eps0 : ℝ} {logLambda : Fin N → Fin N → ℝ}
    {q m n T : Fin N → ℝ} {kappa : Fin N → Fin N → ℝ}
    (heps0 : eps0 ≠ 0) (hlog_symm : ∀ i j, |logLambda i j| = |logLambda j i|)
    (hlog_ne : ∀ i j, logLambda i j ≠ 0) (hq : ∀ i, q i ≠ 0)
    (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i) (hT : ∀ i, 0 < T i)
    (hkappa : ∀ i j, massThresholdMu m i j ≤ kappa i j) :
    let xi := coulombXi eps0 logLambda q m n T
    let lam := proposedCollisionFreq n kappa xi
    let α := matchedAlpha m n xi lam
    let β := matchedBeta n xi lam
    let γ := matchedGamma m n xi lam α
    (∀ i j, 0 < xi i j ∧ 0 < lam i j) ∧
      IsPhysicallyAdmissibleParams α β γ ∧
      (∀ i j, α i j < 1 ∧ β i j < 1 ∧ 0 < γ i j) ∧
      IsModelSymmetric m n lam α β γ ∧
      ∀ (d : ℕ) (i j : Fin N), IsRateMatchedPair d m n xi lam α β γ i j := by
  intro xi lam α β γ
  have hxi_pos : ∀ i j, 0 < xi i j := fun i j ↦
    coulombXi_pos heps0 (hlog_ne i j) (hq i) (hq j) (hm i) (hm j) (hn i) (hn j) (hT i) (hT j)
  have hxi_symm : ∀ i j, xi i j = xi j i := fun i j ↦ coulombXi_symm (hlog_symm i j)
  rcases proposedCollisionFreq_bounds_and_symmetries hm hn hxi_symm
      (fun i j ↦ (hxi_pos i j).ne') hkappa with
    ⟨_, hadm, hstrict, hlam_pos, hsym⟩
  exact ⟨fun i j ↦ ⟨hxi_pos i j, hlam_pos i j (hxi_pos i j)⟩, hadm, hstrict, hsym,
    fun d i j ↦ isRateMatchedPair_matched d (hm i).ne' (hn i).ne'
      (hlam_pos i j (hxi_pos i j)).ne'⟩

/-- Concrete three-dimensional two-species unequal-mass Coulomb plasma witness confirming joint
satisfiability of positivity, physical admissibility, conservation symmetries, and
Boltzmann-Coulomb relaxation-rate matching. -/
theorem exists_twoSpecies_coulombRateMatched :
    ∃ (m n T q : Fin 2 → ℝ) (xi lam α β γ : Fin 2 → Fin 2 → ℝ),
      m 0 ≠ m 1 ∧ q 0 = -q 1 ∧ T 0 ≠ T 1 ∧ (∀ i, 0 < m i ∧ 0 < n i ∧ 0 < T i ∧ q i ≠ 0) ∧
      (∀ i j, 0 < xi i j ∧ 0 < lam i j) ∧ IsPhysicallyAdmissibleParams α β γ ∧
      IsModelSymmetric m n lam α β γ ∧ ∀ i j, IsRateMatchedPair 3 m n xi lam α β γ i j := by
  let m : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 1 else 2
  let n : Fin 2 → ℝ := fun _ ↦ 1
  let T : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 2 else 1
  let q : Fin 2 → ℝ := fun i ↦ if i.val = 0 then -1 else 1
  let xi := coulombXi 1 (fun _ _ ↦ 10) q m n T
  let lam := proposedCollisionFreq n (massThresholdMu m) xi
  have hm : ∀ i, 0 < m i := fun i ↦ by dsimp [m]; split_ifs <;> norm_num
  have hn : ∀ i, 0 < n i := fun _ ↦ zero_lt_one
  have hT : ∀ i, 0 < T i := fun i ↦ by dsimp [T]; split_ifs <;> norm_num
  have hq : ∀ i, q i ≠ 0 := fun i ↦ by dsimp [q]; split_ifs <;> norm_num
  rcases coulombXi_proposedCollisionFreq_matching (N := 2) (logLambda := fun _ _ ↦ 10)
      (kappa := massThresholdMu m) one_ne_zero (fun _ _ ↦ rfl) (fun _ _ ↦ by norm_num)
      hq hm hn hT (fun _ _ ↦ le_rfl) with
    ⟨hpos, hadm, _, hsym, hmatch⟩
  exact ⟨m, n, T, q, xi, lam, matchedAlpha m n xi lam, matchedBeta n xi lam,
    matchedGamma m n xi lam (matchedAlpha m n xi lam), by norm_num [m], by norm_num [q],
    by norm_num [T], fun i ↦ ⟨hm i, hn i, hT i, hq i⟩, hpos, hadm, hsym, hmatch 3⟩

end TunableCollisionFrequencies
end Papers.arxiv_2404_11775
