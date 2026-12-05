module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitay Derei, Shmuel Balberg, Shay I.
   Heizler, Elad Steinberg, Ryan G. McClarren, Menahem Krief, "The non-equilibrium Marshak wave
   problem in non-homogeneous media", arXiv:2411.14891 (v1), https://arxiv.org/abs/2411.14891v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14891.Defs
public import PaperLib.LinearAlgebra.Matrix.BuckinghamPi
public import Mathlib.Tactic

/-!
# Buckingham Pi Dimensional Analysis and Similarity Exponents

Formalization of the Buckingham $\Pi$ dimensional analysis, self-similar variable reduction,
compatibility equations for `(tau, omega)`, similarity propagation exponent `delta`, and the
homogeneous `beta = 4` specialization for the non-equilibrium Marshak wave problem
(`arXiv:2411.14891v1`).

## Main declarations

- `refDimMatrix`, `quantDimMatrix`, `refDimMatrix_det`, `isUnit_refDimMatrix_iff`:
  dimensional exponent matrices for `(E_0, K, t)` and `(x, E, U, M, P)` from Table IV.
- `piExponents_refDimMatrix`, `existsUnique_selfSimilar_reduction`,
  `existsUnique_selfSimilar_profile_map`: explicit Buckingham $\Pi$ exponent matrix and unique
  self-similar reduction via `PaperLib.LinearAlgebra.Matrix.BuckinghamPi`.
- `RadCompatibilityCond`, `MatCompatibilityCond`, `radCompatibility_system_iff`,
  `matCompatibility_system_iff`: linear Appendix A systems (`manuscript.tex:1881-1919`, Eqs.
  `(A3)`–`(A6)`) for `\mathcal{A}` and `\mathcal{B}`.
- `compatibility_system_roots`, `eq_tau_omega_of_compatibility`,
  `degenerate_mu_one_beta_four_family`: complete root classification of `(A3)` and `(A5)`,
  uniqueness of `(m.tau, m.omega)`, and the `mu = 1, beta = 4` one-parameter family.
- `delta_eq_deltaAlt`, `delta_eq_one_of_equal_opacities`, `delta_eq_one_of_alpha_eq_beta_four`:
  identities for the similarity propagation exponent `\delta` (Eq. `(24)`).
- `beta_four_tau_omega`, `erratum2_beta_four_dimB_ne`, `erratum2_beta_four_dimB_counterexample`:
  specialization `\beta = 4` and counterexample for the omitted `\rho_0^{1-\mu}` factor in
  `manuscript.tex:499-500`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2411.14891v1`):
- Section 3, Eqs. `(17)`–`(24)`, `manuscript.tex:427-465`,
  `498-501`.
- Appendix A, Table IV, Eqs. `(A1)`–`(A9)`, and the unnumbered linear
  systems at `manuscript.tex:1881-1949`.

## Formalization Notes

- In `manuscript.tex:499-500`, the specialization `\beta = 4` states
  `\mathcal{B} = \epsilon \mathcal{A}` with `\epsilon = a / \mathcal{F}`, omitting the factor
  `\rho_0^{1 - \mu}` in the denominator (`\epsilon = a / (\mathcal{F} \rho_0^{1 - \mu})`).
  `beta_four_tau_omega` proves the corrected identity, and
  `erratum2_beta_four_dimB_counterexample` refutes the printed formula whenever `\rho_0 \ne 1`
  and `\mu < 1`.
-/

namespace Papers.arxiv_2411_14891

public section

/-! ### 1. Compatibility Conditions and Homogeneous Linear Systems (Eqs. `(A3)`–`(A6)`) -/

/-- Compatibility equation `(A3)` ensuring existence of the dimensionless
radiation-coupling parameter `\mathcal{A} = E_0^n K^k M^m`. -/
def RadCompatibilityCond (m : MaterialModel) (omega tau : ℝ) : Prop :=
  omega * (1 + m.lam') * (1 + m.alpha * tau) = (1 - m.alpha' * tau) * (2 - omega * (1 + m.lam))

/-- Definitional formula for `RadCompatibilityCond`. -/
theorem radCompatibilityCond_def (m : MaterialModel) (omega tau : ℝ) :
    RadCompatibilityCond m omega tau =
      (omega * (1 + m.lam') * (1 + m.alpha * tau) =
        (1 - m.alpha' * tau) * (2 - omega * (1 + m.lam))) := by rfl

/-- Definitional equivalence for `RadCompatibilityCond`. -/
lemma radCompatibilityCond_iff (m : MaterialModel) (omega tau : ℝ) :
    RadCompatibilityCond m omega tau ↔
      omega * (1 + m.lam') * (1 + m.alpha * tau) =
        (1 - m.alpha' * tau) * (2 - omega * (1 + m.lam)) := by rfl

/-- Compatibility equation `(A5)` ensuring existence of the dimensionless
material-coupling parameter `\mathcal{B} = E_0^{n'} K^{k'} P^p`. -/
def MatCompatibilityCond (m : MaterialModel) (omega tau : ℝ) : Prop :=
  (1 - (m.alpha' + m.beta - 4) * tau) * (2 - omega * (1 + m.lam)) -
    omega * (1 + m.alpha * tau) * (m.lam' + m.mu) = 0

/-- Definitional formula for `MatCompatibilityCond`. -/
theorem matCompatibilityCond_def (m : MaterialModel) (omega tau : ℝ) :
    MatCompatibilityCond m omega tau =
      ((1 - (m.alpha' + m.beta - 4) * tau) * (2 - omega * (1 + m.lam)) -
        omega * (1 + m.alpha * tau) * (m.lam' + m.mu) = 0) := by rfl

/-- Definitional equivalence for `MatCompatibilityCond`. -/
lemma matCompatibilityCond_iff (m : MaterialModel) (omega tau : ℝ) :
    MatCompatibilityCond m omega tau ↔
      (1 - (m.alpha' + m.beta - 4) * tau) * (2 - omega * (1 + m.lam)) -
        omega * (1 + m.alpha * tau) * (m.lam' + m.mu) = 0 := by rfl

/-- Homogeneous linear dimensional system (`manuscript.tex:1881-1885`) requiring
`E_0^n K^k M^{mExp}` to be dimensionless across `[E]`, `[L]`, and `[T]`. -/
def RadDimSystem (m : MaterialModel) (omega tau n k mExp : ℝ) : Prop :=
  n - (m.alpha / 4) * k + (m.alpha' / 4) * mExp = 0 ∧
    k * (2 - omega * (1 + m.lam)) + mExp * omega * (1 + m.lam') = 0 ∧
    4 * tau * n + k + mExp = 0

/-- Definitional formula for `RadDimSystem`. -/
theorem radDimSystem_def (m : MaterialModel) (omega tau n k mExp : ℝ) :
    RadDimSystem m omega tau n k mExp =
      (n - (m.alpha / 4) * k + (m.alpha' / 4) * mExp = 0 ∧
        k * (2 - omega * (1 + m.lam)) + mExp * omega * (1 + m.lam') = 0 ∧
        4 * tau * n + k + mExp = 0) := by rfl

/-- Definitional equivalence for `RadDimSystem`. -/
lemma radDimSystem_iff (m : MaterialModel) (omega tau n k mExp : ℝ) :
    RadDimSystem m omega tau n k mExp ↔
      n - (m.alpha / 4) * k + (m.alpha' / 4) * mExp = 0 ∧
        k * (2 - omega * (1 + m.lam)) + mExp * omega * (1 + m.lam') = 0 ∧
        4 * tau * n + k + mExp = 0 := by rfl

/-- Homogeneous linear dimensional system (`manuscript.tex:1903-1907`) requiring
`E_0^{n'} K^{k'} P^{pExp}` to be dimensionless across `[E]`, `[L]`, and `[T]`. -/
def MatDimSystem (m : MaterialModel) (omega tau n' k' pExp : ℝ) : Prop :=
  n' - (m.alpha / 4) * k' + ((m.alpha' + m.beta) / 4 - 1) * pExp = 0 ∧
    k' * (2 - omega * (1 + m.lam)) + omega * pExp * (m.lam' + m.mu) = 0 ∧
    4 * tau * n' + k' + pExp = 0

/-- Definitional formula for `MatDimSystem`. -/
theorem matDimSystem_def (m : MaterialModel) (omega tau n' k' pExp : ℝ) :
    MatDimSystem m omega tau n' k' pExp =
      (n' - (m.alpha / 4) * k' + ((m.alpha' + m.beta) / 4 - 1) * pExp = 0 ∧
        k' * (2 - omega * (1 + m.lam)) + omega * pExp * (m.lam' + m.mu) = 0 ∧
        4 * tau * n' + k' + pExp = 0) := by rfl

/-- Definitional equivalence for `MatDimSystem`. -/
lemma matDimSystem_iff (m : MaterialModel) (omega tau n' k' pExp : ℝ) :
    MatDimSystem m omega tau n' k' pExp ↔
      n' - (m.alpha / 4) * k' + ((m.alpha' + m.beta) / 4 - 1) * pExp = 0 ∧
        k' * (2 - omega * (1 + m.lam)) + omega * pExp * (m.lam' + m.mu) = 0 ∧
        4 * tau * n' + k' + pExp = 0 := by rfl

private lemma radDimSystem_elim {m : MaterialModel} {omega tau n k mExp : ℝ}
    (h : RadDimSystem m omega tau n k mExp) :
    (1 + m.alpha * tau) * k = -(1 - m.alpha' * tau) * mExp ∧
      mExp * (omega * (1 + m.lam') * (1 + m.alpha * tau) -
        (1 - m.alpha' * tau) * (2 - omega * (1 + m.lam))) = 0 := by
  rcases (radDimSystem_iff m omega tau n k mExp).mp h with ⟨h1, h2, h3⟩
  have hn : n = (m.alpha / 4) * k - (m.alpha' / 4) * mExp := by linarith
  have hk : (1 + m.alpha * tau) * k = -(1 - m.alpha' * tau) * mExp := by
    rw [hn] at h3
    linarith
  refine ⟨hk, ?_⟩
  have h2' := congr_arg (fun z ↦ (1 + m.alpha * tau) * z) h2
  simp only [mul_zero] at h2'
  have hcalc : (1 + m.alpha * tau) * (k * (2 - omega * (1 + m.lam)) +
      mExp * omega * (1 + m.lam')) =
      ((1 + m.alpha * tau) * k) * (2 - omega * (1 + m.lam)) +
        mExp * omega * (1 + m.lam') * (1 + m.alpha * tau) := by ring
  rw [hcalc, hk] at h2'
  linarith

private lemma matDimSystem_elim {m : MaterialModel} {omega tau n' k' pExp : ℝ}
    (h : MatDimSystem m omega tau n' k' pExp) :
    (1 + m.alpha * tau) * k' = -(1 - (m.alpha' + m.beta - 4) * tau) * pExp ∧
      pExp * ((1 - (m.alpha' + m.beta - 4) * tau) * (2 - omega * (1 + m.lam)) -
        omega * (1 + m.alpha * tau) * (m.lam' + m.mu)) = 0 := by
  rcases (matDimSystem_iff m omega tau n' k' pExp).mp h with ⟨h1, h2, h3⟩
  have hn : n' = (m.alpha / 4) * k' - ((m.alpha' + m.beta) / 4 - 1) * pExp := by linarith
  have hk : (1 + m.alpha * tau) * k' = -(1 - (m.alpha' + m.beta - 4) * tau) * pExp := by
    rw [hn] at h3
    linarith
  refine ⟨hk, ?_⟩
  have h2' := congr_arg (fun z ↦ (1 + m.alpha * tau) * z) h2
  simp only [mul_zero] at h2'
  have hcalc : (1 + m.alpha * tau) * (k' * (2 - omega * (1 + m.lam)) +
      omega * pExp * (m.lam' + m.mu)) =
      ((1 + m.alpha * tau) * k') * (2 - omega * (1 + m.lam)) +
        pExp * omega * (1 + m.alpha * tau) * (m.lam' + m.mu) := by ring
  rw [hcalc, hk] at h2'
  linarith

/-- Linear system equivalence (`manuscript.tex:1881-1895`, Eq. `(A3)`): when
`1 + m.alpha * tau ≠ 0`, a solution `(n, k, mExp)` of `RadDimSystem` with `mExp ≠ 0` exists iff
`RadCompatibilityCond m omega tau` holds. -/
theorem radCompatibility_system_iff {m : MaterialModel} {omega tau : ℝ}
    (hs : 1 + m.alpha * tau ≠ 0) :
    (∃ n k mExp : ℝ, mExp ≠ 0 ∧ RadDimSystem m omega tau n k mExp) ↔
      RadCompatibilityCond m omega tau := by
  constructor
  · rintro ⟨n, k, mExp, hm0, hsys⟩
    have hprod := (radDimSystem_elim hsys).2
    rw [radCompatibilityCond_iff]
    rcases mul_eq_zero.mp hprod with rfl | hzero
    · exact absurd rfl hm0
    · linarith
  · intro hcond
    rw [radCompatibilityCond_iff] at hcond
    set S := 1 + m.alpha * tau
    have hS : S ≠ 0 := hs
    refine ⟨-(m.alpha + m.alpha') / (4 * S), (m.alpha' * tau - 1) / S, 1, one_ne_zero, ?_⟩
    rw [radDimSystem_iff]
    refine ⟨by field_simp [hS]; ring,
      by field_simp [hS]; dsimp only [S]; linear_combination hcond,
      by field_simp [hS]; dsimp only [S]; ring⟩

/-- Normalized (`mExp = 1`) solution of `RadDimSystem` recovers the exponents of `dimA` in Eq.
`(A4)`. -/
theorem radCompatibility_unit_sol_iff {m : MaterialModel} {omega tau n k : ℝ}
    (hs : 1 + m.alpha * tau ≠ 0) :
    RadDimSystem m omega tau n k 1 ↔
      RadCompatibilityCond m omega tau ∧
        n = -(m.alpha + m.alpha') / (4 * (m.alpha * tau + 1)) ∧
        k = (m.alpha' * tau - 1) / (m.alpha * tau + 1) := by
  set S := m.alpha * tau + 1
  have hS : S ≠ 0 := by dsimp only [S]; rw [add_comm]; exact hs
  constructor
  · intro hsys
    obtain ⟨hk, hprod⟩ := radDimSystem_elim hsys
    rw [mul_one] at hk
    rw [one_mul] at hprod
    have hcond : RadCompatibilityCond m omega tau := by
      rw [radCompatibilityCond_iff]
      linarith
    have hkval : k = (m.alpha' * tau - 1) / S := by
      apply mul_left_cancel₀ hs
      have h1 : (1 + m.alpha * tau) * ((m.alpha' * tau - 1) / S) = -(1 - m.alpha' * tau) := by
        field_simp [hS]
        dsimp only [S]
        ring
      rw [hk, h1]
    have hnval : n = -(m.alpha + m.alpha') / (4 * S) := by
      rcases (radDimSystem_iff m omega tau n k 1).mp hsys with ⟨h1, _, _⟩
      have hn1 : n = (m.alpha / 4) * k - m.alpha' / 4 := by linarith
      rw [hn1, hkval]
      field_simp [hS]
      dsimp only [S]
      ring
    exact ⟨hcond, hnval, hkval⟩
  · rintro ⟨hcond, rfl, rfl⟩
    rw [radCompatibilityCond_iff] at hcond
    rw [radDimSystem_iff]
    refine ⟨by field_simp [hS]; dsimp only [S]; ring,
      by field_simp [hS]; dsimp only [S]; linear_combination hcond,
      by field_simp [hS]; dsimp only [S]; ring⟩

/-- Linear system equivalence (`manuscript.tex:1903-1919`, Eq. `(A5)`): when
`1 + m.alpha * tau ≠ 0`, a solution `(n', k', pExp)` of `MatDimSystem` with `pExp ≠ 0` exists iff
`MatCompatibilityCond m omega tau` holds. -/
theorem matCompatibility_system_iff {m : MaterialModel} {omega tau : ℝ}
    (hs : 1 + m.alpha * tau ≠ 0) :
    (∃ n' k' pExp : ℝ, pExp ≠ 0 ∧ MatDimSystem m omega tau n' k' pExp) ↔
      MatCompatibilityCond m omega tau := by
  constructor
  · rintro ⟨n', k', pExp, hp0, hsys⟩
    have hprod := (matDimSystem_elim hsys).2
    rw [matCompatibilityCond_iff]
    rcases mul_eq_zero.mp hprod with rfl | hzero
    · exact absurd rfl hp0
    · exact hzero
  · intro hcond
    rw [matCompatibilityCond_iff] at hcond
    set S := 1 + m.alpha * tau
    have hS : S ≠ 0 := hs
    refine ⟨(4 - m.beta - m.alpha - m.alpha') / (4 * S),
      ((m.alpha' + m.beta - 4) * tau - 1) / S, 1, one_ne_zero, ?_⟩
    rw [matDimSystem_iff]
    refine ⟨by field_simp [hS]; ring,
      by field_simp [hS]; dsimp only [S]; linear_combination -hcond,
      by field_simp [hS]; dsimp only [S]; ring⟩

/-- Normalized (`pExp = 1`) solution of `MatDimSystem` recovers the exponents of `dimB` in Eq.
`(A6)`. -/
theorem matCompatibility_unit_sol_iff {m : MaterialModel} {omega tau n' k' : ℝ}
    (hs : 1 + m.alpha * tau ≠ 0) :
    MatDimSystem m omega tau n' k' 1 ↔
      MatCompatibilityCond m omega tau ∧
        n' = (4 - m.beta - m.alpha - m.alpha') / (4 * (m.alpha * tau + 1)) ∧
        k' = ((m.alpha' + m.beta - 4) * tau - 1) / (m.alpha * tau + 1) := by
  set S := m.alpha * tau + 1
  have hS : S ≠ 0 := by dsimp only [S]; rw [add_comm]; exact hs
  constructor
  · intro hsys
    obtain ⟨hk, hprod⟩ := matDimSystem_elim hsys
    rw [mul_one] at hk
    rw [one_mul] at hprod
    have hcond : MatCompatibilityCond m omega tau := by
      rw [matCompatibilityCond_iff]
      exact hprod
    have hkval : k' = ((m.alpha' + m.beta - 4) * tau - 1) / S := by
      apply mul_left_cancel₀ hs
      have h1 : (1 + m.alpha * tau) * (((m.alpha' + m.beta - 4) * tau - 1) / S) =
          -(1 - (m.alpha' + m.beta - 4) * tau) := by
        field_simp [hS]
        dsimp only [S]
        ring
      rw [hk, h1]
    have hnval : n' = (4 - m.beta - m.alpha - m.alpha') / (4 * S) := by
      rcases (matDimSystem_iff m omega tau n' k' 1).mp hsys with ⟨h1, _, _⟩
      have hn1 : n' = (m.alpha / 4) * k' - ((m.alpha' + m.beta) / 4 - 1) := by linarith
      rw [hn1, hkval]
      field_simp [hS]
      dsimp only [S]
      ring
    exact ⟨hcond, hnval, hkval⟩
  · rintro ⟨hcond, rfl, rfl⟩
    rw [matCompatibilityCond_iff] at hcond
    rw [matDimSystem_iff]
    refine ⟨by field_simp [hS]; dsimp only [S]; ring,
      by field_simp [hS]; dsimp only [S]; linear_combination -hcond,
      by field_simp [hS]; dsimp only [S]; ring⟩

/-! ### 2. Buckingham Pi Dimensional Matrix Formalization (Table IV, Eqs. `(A7)`–`(A9)`) -/

/-- `3 × 3` dimensional exponent matrix for the reference basis `(E_0, K, t)` over `[E], [L], [T]`
(Table IV). -/
noncomputable def refDimMatrix (m : MaterialModel) (omega tau : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, -m.alpha / 4, 0], ![0, 2 - omega * (1 + m.lam), 0], ![-4 * tau, -1, 1]]

/-- Definitional formula for `refDimMatrix`. -/
theorem refDimMatrix_def (m : MaterialModel) (omega tau : ℝ) :
    refDimMatrix m omega tau =
      Matrix.of ![![1, -m.alpha / 4, 0], ![0, 2 - omega * (1 + m.lam), 0], ![-4 * tau, -1, 1]] :=
  by rfl

/-- `3 × 5` dimensional exponent matrix for `(x, E, U, M, P)` over `[E], [L], [T]` (Table IV). -/
noncomputable def quantDimMatrix (m : MaterialModel) (omega : ℝ) : Matrix (Fin 3) (Fin 5) ℝ :=
  Matrix.of
    ![![0, 1, 1, m.alpha' / 4, (m.alpha' + m.beta) / 4 - 1],
      ![1, 0, 0, omega * (1 + m.lam'), omega * (m.lam' + m.mu)],
      ![0, 0, 0, -1, -1]]

/-- Definitional formula for `quantDimMatrix`. -/
theorem quantDimMatrix_def (m : MaterialModel) (omega : ℝ) :
    quantDimMatrix m omega =
      Matrix.of
        ![![0, 1, 1, m.alpha' / 4, (m.alpha' + m.beta) / 4 - 1],
          ![1, 0, 0, omega * (1 + m.lam'), omega * (m.lam' + m.mu)],
          ![0, 0, 0, -1, -1]] := by rfl

/-- `3 × 3` input dimensional matrix for `(x, M, P)` (columns `0, 3, 4` of `quantDimMatrix`). -/
noncomputable def inQuantDimMatrix (m : MaterialModel) (omega : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![0, m.alpha' / 4, (m.alpha' + m.beta) / 4 - 1],
      ![1, omega * (1 + m.lam'), omega * (m.lam' + m.mu)],
      ![0, -1, -1]]

/-- Definitional formula for `inQuantDimMatrix`. -/
theorem inQuantDimMatrix_def (m : MaterialModel) (omega : ℝ) :
    inQuantDimMatrix m omega =
      Matrix.of
        ![![0, m.alpha' / 4, (m.alpha' + m.beta) / 4 - 1],
          ![1, omega * (1 + m.lam'), omega * (m.lam' + m.mu)],
          ![0, -1, -1]] := by rfl

/-- `3 × 2` output dimensional matrix for `(E, U)` (columns `1, 2` of `quantDimMatrix`). -/
noncomputable def outQuantDimMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![0, 0], ![0, 0]]

/-- Definitional formula for `outQuantDimMatrix`. -/
theorem outQuantDimMatrix_def :
    outQuantDimMatrix = Matrix.of ![![1, 1], ![0, 0], ![0, 0]] := by rfl

/-- Determinant of `refDimMatrix m omega tau` equals `2 - omega * (1 + m.lam)`. -/
theorem refDimMatrix_det (m : MaterialModel) (omega tau : ℝ) :
    Matrix.det (refDimMatrix m omega tau) = 2 - omega * (1 + m.lam) := by
  rw [refDimMatrix_def, Matrix.det_fin_three]
  simp

/-- `refDimMatrix m omega tau` is invertible if and only if `2 - omega * (1 + m.lam) ≠ 0`. -/
theorem isUnit_refDimMatrix_iff (m : MaterialModel) (omega tau : ℝ) :
    IsUnit (refDimMatrix m omega tau) ↔ 2 - omega * (1 + m.lam) ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, refDimMatrix_det, isUnit_iff_ne_zero]

/-- Explicit Buckingham $\Pi$ exponent matrix `-(refDimMatrix⁻¹ * quantDimMatrix)` whenever
`2 - omega * (1 + m.lam) ≠ 0`. -/
theorem piExponents_refDimMatrix (m : MaterialModel) {omega tau : ℝ}
    (hnd : 2 - omega * (1 + m.lam) ≠ 0) :
    let d := 2 - omega * (1 + m.lam)
    Matrix.piExponents (refDimMatrix m omega tau) (quantDimMatrix m omega) =
      Matrix.of
        ![![-m.alpha / (4 * d), -1, -1,
            -(m.alpha / 4) * (omega * (1 + m.lam') / d) - m.alpha' / 4,
            -(m.alpha / 4) * (omega * (m.lam' + m.mu) / d) - ((m.alpha' + m.beta) / 4 - 1)],
          ![-1 / d, 0, 0, -(omega * (1 + m.lam')) / d, -(omega * (m.lam' + m.mu)) / d],
          ![-(1 + m.alpha * tau) / d, -4 * tau, -4 * tau,
            1 - m.alpha' * tau - (1 + m.alpha * tau) * (omega * (1 + m.lam')) / d,
            1 - (m.alpha' + m.beta - 4) * tau -
              (1 + m.alpha * tau) * (omega * (m.lam' + m.mu)) / d]] := by
  intro d
  rw [eq_comm, Matrix.eq_piExponents_iff ((isUnit_refDimMatrix_iff m omega tau).mpr hnd)]
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp only [d] <;>
    simp [refDimMatrix_def, quantDimMatrix_def] <;> field_simp [hnd] <;> ring

private theorem piExponents_inQuantDimMatrix (m : MaterialModel) {omega tau : ℝ}
    (hnd : 2 - omega * (1 + m.lam) ≠ 0) :
    let d := 2 - omega * (1 + m.lam)
    Matrix.piExponents (refDimMatrix m omega tau) (inQuantDimMatrix m omega) =
      Matrix.of
        ![![-m.alpha / (4 * d),
            -(m.alpha / 4) * (omega * (1 + m.lam') / d) - m.alpha' / 4,
            -(m.alpha / 4) * (omega * (m.lam' + m.mu) / d) - ((m.alpha' + m.beta) / 4 - 1)],
          ![-1 / d, -(omega * (1 + m.lam')) / d, -(omega * (m.lam' + m.mu)) / d],
          ![-(1 + m.alpha * tau) / d,
            1 - m.alpha' * tau - (1 + m.alpha * tau) * (omega * (1 + m.lam')) / d,
            1 - (m.alpha' + m.beta - 4) * tau -
              (1 + m.alpha * tau) * (omega * (m.lam' + m.mu)) / d]] := by
  intro d
  rw [eq_comm, Matrix.eq_piExponents_iff ((isUnit_refDimMatrix_iff m omega tau).mpr hnd)]
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp only [d] <;>
    simp [refDimMatrix_def, inQuantDimMatrix_def] <;> field_simp [hnd] <;> ring

private theorem piExponents_outQuantDimMatrix (m : MaterialModel) {omega tau : ℝ}
    (hnd : 2 - omega * (1 + m.lam) ≠ 0) :
    Matrix.piExponents (refDimMatrix m omega tau) outQuantDimMatrix =
      Matrix.of ![![-1, -1], ![0, 0], ![-4 * tau, -4 * tau]] := by
  rw [eq_comm, Matrix.eq_piExponents_iff ((isUnit_refDimMatrix_iff m omega tau).mpr hnd)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [refDimMatrix_def, outQuantDimMatrix_def]

/-- Column `3` (`M`) of `piExponents` has zero time exponent iff Eq. `(A3)` holds, and then its
`(E_0, K)` exponents agree with `dimA` (Eq. `(A4)`). -/
theorem piExponents_M_iff (m : MaterialModel) {omega tau : ℝ}
    (hnd : 2 - omega * (1 + m.lam) ≠ 0) :
    (Matrix.piExponents (refDimMatrix m omega tau) (quantDimMatrix m omega) 2 3 = 0 ↔
      RadCompatibilityCond m omega tau) ∧
    (RadCompatibilityCond m omega tau → 1 + m.alpha * tau ≠ 0 →
      Matrix.piExponents (refDimMatrix m omega tau) (quantDimMatrix m omega) 0 3 =
        -(m.alpha + m.alpha') / (4 * (m.alpha * tau + 1)) ∧
      Matrix.piExponents (refDimMatrix m omega tau) (quantDimMatrix m omega) 1 3 =
        (m.alpha' * tau - 1) / (m.alpha * tau + 1)) := by
  have hpi := piExponents_refDimMatrix m (tau := tau) hnd
  rw [hpi]
  constructor
  · rw [radCompatibilityCond_iff]
    change 1 - m.alpha' * tau -
        (1 + m.alpha * tau) * (omega * (1 + m.lam')) / (2 - omega * (1 + m.lam)) = 0 ↔
      omega * (1 + m.lam') * (1 + m.alpha * tau) = (1 - m.alpha' * tau) * (2 - omega * (1 + m.lam))
    rw [← mul_eq_zero_iff_right hnd, sub_mul, div_mul_cancel₀ _ hnd]
    constructor <;> intro h <;> linear_combination -h
  · intro hcond hs
    rw [radCompatibilityCond_iff] at hcond
    set d := 2 - omega * (1 + m.lam)
    set S := m.alpha * tau + 1
    have hd : d ≠ 0 := hnd
    have hS : S ≠ 0 := by dsimp only [S]; rw [add_comm]; exact hs
    change -(m.alpha / 4) * (omega * (1 + m.lam') / d) - m.alpha' / 4 =
        -(m.alpha + m.alpha') / (4 * S) ∧
      -(omega * (1 + m.lam')) / d = (m.alpha' * tau - 1) / S
    constructor
    · field_simp [hd, hS]
      dsimp only [d, S]
      linear_combination -m.alpha * hcond
    · field_simp [hd, hS]
      dsimp only [d, S]
      linear_combination -hcond

/-- Column `4` (`P`) of `piExponents` has zero time exponent iff Eq. `(A5)` holds, and then its
`(E_0, K)` exponents agree with `dimB` (Eq. `(A6)`). -/
theorem piExponents_P_iff (m : MaterialModel) {omega tau : ℝ}
    (hnd : 2 - omega * (1 + m.lam) ≠ 0) :
    (Matrix.piExponents (refDimMatrix m omega tau) (quantDimMatrix m omega) 2 4 = 0 ↔
      MatCompatibilityCond m omega tau) ∧
    (MatCompatibilityCond m omega tau → 1 + m.alpha * tau ≠ 0 →
      Matrix.piExponents (refDimMatrix m omega tau) (quantDimMatrix m omega) 0 4 =
        (4 - m.beta - m.alpha - m.alpha') / (4 * (m.alpha * tau + 1)) ∧
      Matrix.piExponents (refDimMatrix m omega tau) (quantDimMatrix m omega) 1 4 =
        ((m.alpha' + m.beta - 4) * tau - 1) / (m.alpha * tau + 1)) := by
  have hpi := piExponents_refDimMatrix m (tau := tau) hnd
  rw [hpi]
  constructor
  · rw [matCompatibilityCond_iff]
    change 1 - (m.alpha' + m.beta - 4) * tau -
        (1 + m.alpha * tau) * (omega * (m.lam' + m.mu)) / (2 - omega * (1 + m.lam)) = 0 ↔
      (1 - (m.alpha' + m.beta - 4) * tau) * (2 - omega * (1 + m.lam)) -
        omega * (1 + m.alpha * tau) * (m.lam' + m.mu) = 0
    rw [← mul_eq_zero_iff_right hnd, sub_mul, div_mul_cancel₀ _ hnd]
    constructor <;> intro h <;> linear_combination h
  · intro hcond hs
    rw [matCompatibilityCond_iff] at hcond
    set d := 2 - omega * (1 + m.lam)
    set S := m.alpha * tau + 1
    have hd : d ≠ 0 := hnd
    have hS : S ≠ 0 := by dsimp only [S]; rw [add_comm]; exact hs
    change -(m.alpha / 4) * (omega * (m.lam' + m.mu) / d) - ((m.alpha' + m.beta) / 4 - 1) =
        (4 - m.beta - m.alpha - m.alpha') / (4 * S) ∧
      -(omega * (m.lam' + m.mu)) / d = ((m.alpha' + m.beta - 4) * tau - 1) / S
    constructor
    · field_simp [hd, hS]
      dsimp only [d, S]
      linear_combination m.alpha * hcond
    · field_simp [hd, hS]
      dsimp only [d, S]
      linear_combination hcond

private lemma piGroupScale_col0_eq_simCoord {m : MaterialModel} (hm : m.IsPhysical)
    {omega tau x t : ℝ} (ht : 0 < t) (hnd : 2 - omega * (1 + m.lam) ≠ 0) :
    Matrix.piGroupScale (refDimMatrix m omega tau) (quantDimMatrix m omega)
      ![m.E0, m.diffCoeffK, t] 0 * x =
      m.simCoord omega ((1 + m.alpha * tau) / (2 - omega * (1 + m.lam))) x t := by
  rw [Matrix.piGroupScale_apply, Fin.prod_univ_three, piExponents_refDimMatrix m hnd]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, MaterialModel.simCoord_def, MaterialModel.simScale_def]
  have hE0 : 0 < m.E0 := MaterialModel.E0_pos hm
  have hK : 0 < m.diffCoeffK := MaterialModel.diffCoeffK_pos hm
  set d := 2 - omega * (1 + m.lam)
  have h1 : m.E0 ^ (-m.alpha / (4 * d)) = (m.E0 ^ (m.alpha / 4)) ^ (-1 / d) := by
    rw [← Real.rpow_mul hE0.le]
    congr 1
    ring
  have h2 : (m.diffCoeffK * m.E0 ^ (m.alpha / 4)) ^ (1 / d) =
      m.diffCoeffK ^ (1 / d) * (m.E0 ^ (m.alpha / 4)) ^ (1 / d) :=
    Real.mul_rpow hK.le (Real.rpow_pos_of_pos hE0 _).le
  have h3 : (m.E0 ^ (m.alpha / 4)) ^ (-1 / d) =
      ((m.E0 ^ (m.alpha / 4)) ^ (1 / d))⁻¹ := by
    rw [← Real.rpow_neg (Real.rpow_pos_of_pos hE0 _).le]
    congr 1
    ring
  have h4 : m.diffCoeffK ^ (-1 / d) = (m.diffCoeffK ^ (1 / d))⁻¹ := by
    rw [← Real.rpow_neg hK.le]
    congr 1
    ring
  have h5 : t ^ (-(1 + m.alpha * tau) / d) = (t ^ ((1 + m.alpha * tau) / d))⁻¹ := by
    rw [← Real.rpow_neg ht.le]
    congr 1
    ring
  rw [h1, h2, h3, h4, h5]
  ring

private lemma piGroupScale_col1_eq {m : MaterialModel}
    {omega tau v t : ℝ} (ht : 0 < t) (hnd : 2 - omega * (1 + m.lam) ≠ 0) :
    Matrix.piGroupScale (refDimMatrix m omega tau) (quantDimMatrix m omega)
      ![m.E0, m.diffCoeffK, t] 1 * v = v / (m.E0 * t ^ (4 * tau)) := by
  rw [Matrix.piGroupScale_apply, Fin.prod_univ_three, piExponents_refDimMatrix m hnd]
  change m.E0 ^ (-1 : ℝ) * m.diffCoeffK ^ (0 : ℝ) * t ^ (-4 * tau) * v =
    v / (m.E0 * t ^ (4 * tau))
  rw [Real.rpow_neg_one, Real.rpow_zero, show (-4 : ℝ) * tau = -(4 * tau) by ring,
    Real.rpow_neg ht.le, mul_one]
  ring

private lemma piGroupScale_col2_eq {m : MaterialModel}
    {omega tau v t : ℝ} (ht : 0 < t) (hnd : 2 - omega * (1 + m.lam) ≠ 0) :
    Matrix.piGroupScale (refDimMatrix m omega tau) (quantDimMatrix m omega)
      ![m.E0, m.diffCoeffK, t] 2 * v = v / (m.E0 * t ^ (4 * tau)) := by
  rw [Matrix.piGroupScale_apply, Fin.prod_univ_three, piExponents_refDimMatrix m hnd]
  change m.E0 ^ (-1 : ℝ) * m.diffCoeffK ^ (0 : ℝ) * t ^ (-4 * tau) * v =
    v / (m.E0 * t ^ (4 * tau))
  rw [Real.rpow_neg_one, Real.rpow_zero, show (-4 : ℝ) * tau = -(4 * tau) by ring,
    Real.rpow_neg ht.le, mul_one]
  ring

private lemma piGroupScale_col3_eq_dimA {m : MaterialModel} {t : ℝ}
    (hnd : 2 - m.omega * (1 + m.lam) ≠ 0) (hs : 1 + m.alpha * m.tau ≠ 0)
    (hcond : RadCompatibilityCond m m.omega m.tau) :
    Matrix.piGroupScale (refDimMatrix m m.omega m.tau) (quantDimMatrix m m.omega)
      ![m.E0, m.diffCoeffK, t] 3 * m.absCoeffM = m.dimA := by
  obtain ⟨ht0, he⟩ := piExponents_M_iff m hnd
  obtain ⟨hn, hk⟩ := he hcond hs
  have hzero := ht0.mpr hcond
  rw [Matrix.piGroupScale_apply, Fin.prod_univ_three, hn, hk, hzero, Real.rpow_zero, mul_one,
    MaterialModel.dimA_def]
  rfl

private lemma piGroupScale_col4_eq_dimB {m : MaterialModel} {t : ℝ}
    (hnd : 2 - m.omega * (1 + m.lam) ≠ 0) (hs : 1 + m.alpha * m.tau ≠ 0)
    (hcond : MatCompatibilityCond m m.omega m.tau) :
    Matrix.piGroupScale (refDimMatrix m m.omega m.tau) (quantDimMatrix m m.omega)
      ![m.E0, m.diffCoeffK, t] 4 * m.matCoeffP = m.dimB := by
  obtain ⟨ht0, he⟩ := piExponents_P_iff m hnd
  obtain ⟨hn, hk⟩ := he hcond hs
  have hzero := ht0.mpr hcond
  rw [Matrix.piGroupScale_apply, Fin.prod_univ_three, hn, hk, hzero, Real.rpow_zero, mul_one,
    MaterialModel.dimB_def]
  rfl

/-! ### 3. Complete Root Classification of `(A3)` & `(A5)` and Unique `(τ, ω)` -/

/-- Complete algebraic classification of all real solutions `(omega, tau)` of the compatibility
equations `(A3)` and `(A5)`: either the degenerate root `2 - omega * (1 + m.lam) = 0 ∧
1 + m.alpha * tau = 0` (excluded by non-degeneracy of `\xi`), or the linear equations
`m.tauDenom * tau = 1 - m.mu ∧ m.omegaDenom * omega = 2 * (m.beta - 4)`. -/
theorem compatibility_system_roots (m : MaterialModel) (omega tau : ℝ) :
    (RadCompatibilityCond m omega tau ∧ MatCompatibilityCond m omega tau) →
      (2 - omega * (1 + m.lam) = 0 ∧ 1 + m.alpha * tau = 0) ∨
        (m.tauDenom * tau = 1 - m.mu ∧ m.omegaDenom * omega = 2 * (m.beta - 4)) := by
  rintro ⟨h57, h61⟩
  rw [radCompatibilityCond_iff] at h57
  rw [matCompatibilityCond_iff] at h61
  set d := 2 - omega * (1 + m.lam)
  set s := 1 + m.alpha * tau
  by_cases hd0 : d = 0
  · by_cases hs0 : s = 0
    · exact Or.inl ⟨hd0, hs0⟩
    · refine Or.inr ?_
      have hωne : omega ≠ 0 := by
        intro h0
        dsimp [d] at hd0
        rw [h0] at hd0
        norm_num at hd0
      have h1 : 1 + m.lam' = 0 := by
        have hmul : omega * (1 + m.lam') * s = 0 := by
          change omega * (1 + m.lam') * (1 + m.alpha * tau) = 0
          rw [h57, hd0, mul_zero]
        rcases mul_eq_zero.mp (mul_eq_zero.mp hmul |>.resolve_right hs0) with h0 | h0
        · exact absurd h0 hωne
        · exact h0
      have h2 : m.lam' + m.mu = 0 := by
        have hmul : omega * s * (m.lam' + m.mu) = 0 := by
          dsimp [d, s] at hd0 h61 ⊢
          linear_combination -h61 + (1 - (m.alpha' + m.beta - 4) * tau) * hd0
        rcases mul_eq_zero.mp hmul with h0 | h0
        · rcases mul_eq_zero.mp h0 with h0' | h0'
          · exact absurd h0' hωne
          · exact absurd h0' hs0
        · exact h0
      have hmu1 : m.mu = 1 := by linarith
      rw [MaterialModel.tauDenom_def, MaterialModel.omegaDenom_def, h1, hmu1]
      have hωlam : omega * (2 + m.lam + m.lam') = 2 := by
        have hlam' : m.lam' = -1 := by linarith
        rw [hlam']
        dsimp [d] at hd0
        linarith
      refine ⟨by ring, ?_⟩
      calc
        ((m.beta - 4) * (2 + m.lam + m.lam') + (m.alpha + m.alpha') * (1 - 1)) * omega =
            (m.beta - 4) * (omega * (2 + m.lam + m.lam')) := by ring
        _ = 2 * (m.beta - 4) := by rw [hωlam]; ring
  · refine Or.inr ?_
    have htau_prod : d * (m.tauDenom * tau - (1 - m.mu)) = 0 := by
      rw [MaterialModel.tauDenom_def]
      dsimp [d]
      linear_combination -(1 + m.lam') * h61 - (m.lam' + m.mu) * h57
    have htau_eq : m.tauDenom * tau = 1 - m.mu := by
      rcases mul_eq_zero.mp htau_prod with h0 | h0
      · exact absurd h0 hd0
      · linarith
    refine ⟨htau_eq, ?_⟩
    have hDtau : ((m.beta - 4) * (1 + m.lam') + m.alpha' * (1 - m.mu)) * tau = 1 - m.mu := by
      simpa [MaterialModel.tauDenom_def] using htau_eq
    have homega_1 : (1 + m.lam') * (m.omegaDenom * omega - 2 * (m.beta - 4)) = 0 := by
      rw [MaterialModel.omegaDenom_def]
      linear_combination
        ((m.beta - 4) * (1 + m.lam') + m.alpha' * (1 - m.mu)) * h57 -
          (2 * m.alpha' + omega * (m.alpha * (1 + m.lam') - m.alpha' * (1 + m.lam))) * hDtau
    have homega_2 : (m.lam' + m.mu) * (m.omegaDenom * omega - 2 * (m.beta - 4)) = 0 := by
      rw [MaterialModel.omegaDenom_def]
      linear_combination
        -((m.beta - 4) * (1 + m.lam') + m.alpha' * (1 - m.mu)) * h61 +
          (omega * ((m.alpha' + m.beta - 4) * (1 + m.lam) - m.alpha * (m.lam' + m.mu)) -
            2 * (m.alpha' + m.beta - 4)) * hDtau
    by_cases h1 : 1 + m.lam' = 0
    · by_cases h2 : m.lam' + m.mu = 0
      · have halpha_tau : 1 - m.alpha' * tau = 0 := by
          have : (1 - m.alpha' * tau) * d = 0 := by
            dsimp [d]
            linear_combination -h57 + omega * (1 + m.alpha * tau) * h1
          exact (mul_eq_zero.mp this).resolve_right hd0
        have hbeta_tau : (m.beta - 4) * tau = 0 := by
          have : (1 - (m.alpha' + m.beta - 4) * tau) * d = 0 := by
            dsimp [d]
            linear_combination h61 + omega * (1 + m.alpha * tau) * h2
          have h3 := (mul_eq_zero.mp this).resolve_right hd0
          linarith
        have htaune : tau ≠ 0 := by
          intro h0
          rw [h0, mul_zero, sub_zero] at halpha_tau
          exact one_ne_zero halpha_tau
        have hbeta4 : m.beta = 4 := by
          have := (mul_eq_zero.mp hbeta_tau).resolve_right htaune
          linarith
        have hmu1 : m.mu = 1 := by linarith
        rw [MaterialModel.omegaDenom_def, hbeta4, hmu1]
        ring
      · linarith [(mul_eq_zero.mp homega_2).resolve_left h2]
    · linarith [(mul_eq_zero.mp homega_1).resolve_left h1]

/-- Whenever `m.tauDenom ≠ 0` and `m.omegaDenom ≠ 0`, the similarity exponents `(m.tau, m.omega)`
satisfy both compatibility equations `(A3)` and `(A5)`. -/
theorem compatibility_of_tau_omega {m : MaterialModel} (hτ : m.tauDenom ≠ 0)
    (hω : m.omegaDenom ≠ 0) :
    RadCompatibilityCond m m.omega m.tau ∧ MatCompatibilityCond m m.omega m.tau := by
  rw [radCompatibilityCond_iff, matCompatibilityCond_iff, MaterialModel.tau_def,
    MaterialModel.omega_def]
  set D := m.tauDenom
  set W := m.omegaDenom
  have hD : D ≠ 0 := hτ
  have hW : W ≠ 0 := hω
  constructor <;>
    · field_simp [hD, hW]
      rw [show D = (m.beta - 4) * (1 + m.lam') + m.alpha' * (1 - m.mu) from
          MaterialModel.tauDenom_def m,
        show W = (m.beta - 4) * (2 + m.lam + m.lam') + (m.alpha + m.alpha') * (1 - m.mu) from
          MaterialModel.omegaDenom_def m]
      ring

/-- Equivalence `(A3) ∧ (A5) ↔ tau = m.tau ∧ omega = m.omega` when `m.tauDenom ≠ 0`,
`m.omegaDenom ≠ 0`, and the degenerate root `2 - omega * (1 + m.lam) = 0 ∧ 1 + m.alpha * tau = 0`
is excluded. -/
theorem eq_tau_omega_of_compatibility {m : MaterialModel} {omega tau : ℝ}
    (hτ : m.tauDenom ≠ 0) (hω : m.omegaDenom ≠ 0)
    (hnd : 2 - omega * (1 + m.lam) ≠ 0 ∨ 1 + m.alpha * tau ≠ 0) :
    (RadCompatibilityCond m omega tau ∧ MatCompatibilityCond m omega tau) ↔
      (tau = m.tau ∧ omega = m.omega) := by
  constructor
  · intro hcomp
    rcases compatibility_system_roots m omega tau hcomp with ⟨hd, hs⟩ | ⟨ht, hw⟩
    · exfalso
      rcases hnd with hd' | hs'
      · exact hd' hd
      · exact hs' hs
    · constructor
      · rw [MaterialModel.tau_def]
        exact eq_div_of_mul_eq hτ (by rw [mul_comm]; exact ht)
      · rw [MaterialModel.omega_def]
        exact eq_div_of_mul_eq hω (by rw [mul_comm]; exact hw)
  · rintro ⟨rfl, rfl⟩
    exact compatibility_of_tau_omega hτ hω

/-- In the special case `m.mu = 1` and `m.beta = 4`, both `tauDenom` and `omegaDenom` vanish,
Eq. `(A5)` reduces identically to Eq. `(A3)`, and any `(tau, omega)` along the resulting
one-parameter curve solves the compatibility system. -/
theorem degenerate_mu_one_beta_four_family (m : MaterialModel) (hmu : m.mu = 1)
    (hbeta : m.beta = 4) :
    m.tauDenom = 0 ∧ m.omegaDenom = 0 ∧
      (∀ omega tau : ℝ, MatCompatibilityCond m omega tau ↔ RadCompatibilityCond m omega tau) ∧
      (∀ tau : ℝ,
        let denom := (1 + m.lam') * (1 + m.alpha * tau) + (1 + m.lam) * (1 - m.alpha' * tau)
        denom ≠ 0 →
        let omega := 2 * (1 - m.alpha' * tau) / denom
        RadCompatibilityCond m omega tau ∧ MatCompatibilityCond m omega tau ∧
          2 - omega * (1 + m.lam) = 2 * (1 + m.lam') * (1 + m.alpha * tau) / denom) := by
  have hD : m.tauDenom = 0 := by rw [MaterialModel.tauDenom_def, hmu, hbeta]; ring
  have hW : m.omegaDenom = 0 := by rw [MaterialModel.omegaDenom_def, hmu, hbeta]; ring
  have heqv : ∀ omega tau : ℝ,
      MatCompatibilityCond m omega tau ↔ RadCompatibilityCond m omega tau := by
    intro omega tau
    rw [matCompatibilityCond_iff, radCompatibilityCond_iff, hmu, hbeta]
    constructor <;> intro h <;> linarith
  refine ⟨hD, hW, heqv, fun tau ↦ ?_⟩
  intro denom hdenom omega
  have homega : omega = 2 * (1 - m.alpha' * tau) / denom := rfl
  have h1 : omega * denom = 2 * (1 - m.alpha' * tau) := by
    rw [homega, div_mul_cancel₀ _ hdenom]
  have hrad : RadCompatibilityCond m omega tau := by
    rw [radCompatibilityCond_iff]
    apply mul_right_cancel₀ hdenom
    have h2 : omega * (1 + m.lam') * (1 + m.alpha * tau) * denom =
        (omega * denom) * (1 + m.lam') * (1 + m.alpha * tau) := by ring
    have h3 : (1 - m.alpha' * tau) * (2 - omega * (1 + m.lam)) * denom =
        (1 - m.alpha' * tau) * (2 * denom - (omega * denom) * (1 + m.lam)) := by ring
    rw [h2, h3, h1]
    dsimp only [denom]
    ring
  refine ⟨hrad, (heqv omega tau).mpr hrad, ?_⟩
  apply mul_right_cancel₀ hdenom
  rw [sub_mul, mul_assoc omega, mul_comm (1 + m.lam) denom, ← mul_assoc omega, h1,
    div_mul_cancel₀ _ hdenom]
  dsimp only [denom]
  ring

/-! ### 4. Unique Self-Similar Buckingham Pi Reduction -/

/-- **Relational self-similar reduction**: via `Matrix.existsUnique_buckingham_pi_rel`, any
unit-invariant relation `R` in `(E_0, K, t)` and `(x, E, U, M, P)` reduces uniquely to a relation
`R_pi` on the five Buckingham $\Pi$ invariants, which at `(E_0, K, t)` and `(m.omega, m.tau)`
are `(xi, E/(E_0 t^{4\tau}), U/(E_0 t^{4\tau}), dimA, dimB)`. -/
theorem existsUnique_selfSimilar_reduction {m : MaterialModel} (hm : m.IsPhysical)
    (hτ : m.tauDenom ≠ 0) (hω : m.omegaDenom ≠ 0)
    (hnd : 2 - m.omega * (1 + m.lam) ≠ 0) (hs : 1 + m.alpha * m.tau ≠ 0)
    {R : (Fin 3 → ℝ) → (Fin 5 → ℝ) → Prop}
    (hR : Matrix.IsUnitInvariantRel (refDimMatrix m m.omega m.tau) (quantDimMatrix m m.omega) R) :
    ∃! R_pi : (Fin 5 → ℝ) → Prop,
      (∀ b : Fin 3 → ℝ, (∀ i, 0 < b i) → ∀ v : Fin 5 → ℝ,
        R b v ↔
          R_pi (fun j ↦
            Matrix.piGroupScale (refDimMatrix m m.omega m.tau) (quantDimMatrix m m.omega) b j *
              v j)) ∧
      (∀ x E U t : ℝ, 0 < t →
        (R ![m.E0, m.diffCoeffK, t] ![x, E, U, m.absCoeffM, m.matCoeffP] ↔
          R_pi ![m.simCoord m.omega m.delta x t, E / (m.E0 * t ^ (4 * m.tau)),
            U / (m.E0 * t ^ (4 * m.tau)), m.dimA, m.dimB])) := by
  have hunit := (isUnit_refDimMatrix_iff m m.omega m.tau).mpr hnd
  obtain ⟨R_pi, hspec, huniq⟩ :=
    Matrix.existsUnique_buckingham_pi_rel hunit (quantDimMatrix m m.omega) hR
  obtain ⟨h57, h61⟩ := compatibility_of_tau_omega hτ hω
  refine ⟨R_pi, ⟨hspec, ?_⟩, fun R' hR' ↦ huniq R' hR'.1⟩
  intro x E U t ht
  have hb : ∀ i : Fin 3, 0 < (![m.E0, m.diffCoeffK, t] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i
    · exact MaterialModel.E0_pos hm
    · exact MaterialModel.diffCoeffK_pos hm
    · exact ht
  have harg : (fun j : Fin 5 ↦
      Matrix.piGroupScale (refDimMatrix m m.omega m.tau) (quantDimMatrix m m.omega)
        ![m.E0, m.diffCoeffK, t] j * ![x, E, U, m.absCoeffM, m.matCoeffP] j) =
      ![m.simCoord m.omega m.delta x t, E / (m.E0 * t ^ (4 * m.tau)),
        U / (m.E0 * t ^ (4 * m.tau)), m.dimA, m.dimB] := by
    ext j
    fin_cases j
    · rw [MaterialModel.delta_def, add_comm m.lam 1]
      exact piGroupScale_col0_eq_simCoord hm ht hnd
    · exact piGroupScale_col1_eq ht hnd
    · exact piGroupScale_col2_eq ht hnd
    · exact piGroupScale_col3_eq_dimA hnd hs h57
    · exact piGroupScale_col4_eq_dimB hnd hs h61
  rw [hspec _ hb _, harg]

/-- **Functional self-similar profile reduction**: via `Matrix.buckingham_pi_map_iff` and
`Matrix.existsUnique_buckingham_pi_map`, any unit-covariant physical solution map
`Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 2 → ℝ)` taking `(x, M, P)` and basis `(E_0, K, t)` to
`(E, U)` factors uniquely through a dimensionless map `Φ_pi`, yielding the self-similar forms
`E(x, t) = E_0 t^{4\tau} f(\xi)` and `U(x, t) = E_0 t^{4\tau} g(\xi)` (Eqs. `(21)`–`(22)` and
`(A8)`–`(A9)`). -/
theorem existsUnique_selfSimilar_profile_map {m : MaterialModel} (hm : m.IsPhysical)
    (hτ : m.tauDenom ≠ 0) (hω : m.omegaDenom ≠ 0)
    (hnd : 2 - m.omega * (1 + m.lam) ≠ 0) (hs : 1 + m.alpha * m.tau ≠ 0)
    (Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 2 → ℝ)) :
    (Matrix.IsUnitCovariantMap (refDimMatrix m m.omega m.tau) (inQuantDimMatrix m m.omega)
      outQuantDimMatrix Φ ↔
      ∃ Φ_pi : (Fin 3 → ℝ) → (Fin 2 → ℝ), ∀ (xVec b : Fin 3 → ℝ), (∀ i, 0 < b i) →
        Φ xVec b = fun j ↦
          (Matrix.piGroupScale (refDimMatrix m m.omega m.tau) outQuantDimMatrix b j)⁻¹ *
            Φ_pi (fun i ↦
              Matrix.piGroupScale (refDimMatrix m m.omega m.tau)
                (inQuantDimMatrix m m.omega) b i * xVec i) j) ∧
    (Matrix.IsUnitCovariantMap (refDimMatrix m m.omega m.tau) (inQuantDimMatrix m m.omega)
      outQuantDimMatrix Φ →
      ∃! Φ_pi : (Fin 3 → ℝ) → (Fin 2 → ℝ),
        (∀ (xVec b : Fin 3 → ℝ), (∀ i, 0 < b i) →
          Φ xVec b = fun j ↦
            (Matrix.piGroupScale (refDimMatrix m m.omega m.tau) outQuantDimMatrix b j)⁻¹ *
              Φ_pi (fun i ↦
                Matrix.piGroupScale (refDimMatrix m m.omega m.tau)
                  (inQuantDimMatrix m m.omega) b i * xVec i) j) ∧
        (let f := fun xi ↦ Φ_pi ![xi, m.dimA, m.dimB] 0
         let g := fun xi ↦ Φ_pi ![xi, m.dimA, m.dimB] 1
         ∀ x t : ℝ, 0 < t →
          Φ ![x, m.absCoeffM, m.matCoeffP] ![m.E0, m.diffCoeffK, t] 0 =
            m.radSimAnsatz m.tau m.omega m.delta f x t ∧
          Φ ![x, m.absCoeffM, m.matCoeffP] ![m.E0, m.diffCoeffK, t] 1 =
            m.matSimAnsatz m.tau m.omega m.delta g x t)) := by
  have hunit := (isUnit_refDimMatrix_iff m m.omega m.tau).mpr hnd
  refine ⟨Matrix.buckingham_pi_map_iff hunit (inQuantDimMatrix m m.omega) outQuantDimMatrix Φ,
    fun hcov ↦ ?_⟩
  obtain ⟨Φ_pi, hspec, huniq⟩ :=
    Matrix.existsUnique_buckingham_pi_map hunit (inQuantDimMatrix m m.omega) outQuantDimMatrix hcov
  obtain ⟨h57, h61⟩ := compatibility_of_tau_omega hτ hω
  refine ⟨Φ_pi, ⟨hspec, ?_⟩, fun Ψ hΨ ↦ huniq Ψ hΨ.1⟩
  intro f g x t ht
  have hb : ∀ i : Fin 3, 0 < (![m.E0, m.diffCoeffK, t] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i
    · exact MaterialModel.E0_pos hm
    · exact MaterialModel.diffCoeffK_pos hm
    · exact ht
  have hpi_in_out :
      (fun i : Fin 3 ↦
        Matrix.piGroupScale (refDimMatrix m m.omega m.tau) (inQuantDimMatrix m m.omega)
          ![m.E0, m.diffCoeffK, t] i * ![x, m.absCoeffM, m.matCoeffP] i) =
        ![m.simCoord m.omega m.delta x t, m.dimA, m.dimB] := by
    have hEqExp : ∀ (jIn : Fin 3) (jQ : Fin 5),
        (∀ r : Fin 3,
          Matrix.piExponents (refDimMatrix m m.omega m.tau) (inQuantDimMatrix m m.omega) r jIn =
          Matrix.piExponents (refDimMatrix m m.omega m.tau) (quantDimMatrix m m.omega) r jQ) →
        Matrix.piGroupScale (refDimMatrix m m.omega m.tau) (inQuantDimMatrix m m.omega)
          ![m.E0, m.diffCoeffK, t] jIn =
        Matrix.piGroupScale (refDimMatrix m m.omega m.tau) (quantDimMatrix m m.omega)
          ![m.E0, m.diffCoeffK, t] jQ := by
      intro jIn jQ hr
      simp only [Matrix.piGroupScale_apply]
      exact Finset.prod_congr rfl fun r _ ↦ by rw [hr r]
    have h0 := hEqExp 0 0 (fun r ↦ by
      rw [piExponents_inQuantDimMatrix m hnd, piExponents_refDimMatrix m hnd]
      fin_cases r <;> rfl)
    have h1 := hEqExp 1 3 (fun r ↦ by
      rw [piExponents_inQuantDimMatrix m hnd, piExponents_refDimMatrix m hnd]
      fin_cases r <;> rfl)
    have h2 := hEqExp 2 4 (fun r ↦ by
      rw [piExponents_inQuantDimMatrix m hnd, piExponents_refDimMatrix m hnd]
      fin_cases r <;> rfl)
    ext i
    fin_cases i
    · change Matrix.piGroupScale (refDimMatrix m m.omega m.tau) (inQuantDimMatrix m m.omega)
          ![m.E0, m.diffCoeffK, t] 0 * x = m.simCoord m.omega m.delta x t
      rw [h0, MaterialModel.delta_def, add_comm m.lam 1]
      exact piGroupScale_col0_eq_simCoord hm ht hnd
    · change Matrix.piGroupScale (refDimMatrix m m.omega m.tau) (inQuantDimMatrix m m.omega)
          ![m.E0, m.diffCoeffK, t] 1 * m.absCoeffM = m.dimA
      rw [h1]
      exact piGroupScale_col3_eq_dimA hnd hs h57
    · change Matrix.piGroupScale (refDimMatrix m m.omega m.tau) (inQuantDimMatrix m m.omega)
          ![m.E0, m.diffCoeffK, t] 2 * m.matCoeffP = m.dimB
      rw [h2]
      exact piGroupScale_col4_eq_dimB hnd hs h61
  have hout0 :
      (Matrix.piGroupScale (refDimMatrix m m.omega m.tau) outQuantDimMatrix
        ![m.E0, m.diffCoeffK, t] 0)⁻¹ = m.E0 * t ^ (4 * m.tau) := by
    rw [Matrix.piGroupScale_apply, Fin.prod_univ_three, piExponents_outQuantDimMatrix m hnd]
    change (m.E0 ^ (-1 : ℝ) * m.diffCoeffK ^ (0 : ℝ) * t ^ (-4 * m.tau))⁻¹ =
      m.E0 * t ^ (4 * m.tau)
    rw [Real.rpow_neg_one, Real.rpow_zero, show (-4 : ℝ) * m.tau = -(4 * m.tau) by ring,
      Real.rpow_neg ht.le, mul_one, mul_inv, inv_inv, inv_inv]
  have hout1 :
      (Matrix.piGroupScale (refDimMatrix m m.omega m.tau) outQuantDimMatrix
        ![m.E0, m.diffCoeffK, t] 1)⁻¹ = m.E0 * t ^ (4 * m.tau) := by
    rw [Matrix.piGroupScale_apply, Fin.prod_univ_three, piExponents_outQuantDimMatrix m hnd]
    change (m.E0 ^ (-1 : ℝ) * m.diffCoeffK ^ (0 : ℝ) * t ^ (-4 * m.tau))⁻¹ =
      m.E0 * t ^ (4 * m.tau)
    rw [Real.rpow_neg_one, Real.rpow_zero, show (-4 : ℝ) * m.tau = -(4 * m.tau) by ring,
      Real.rpow_neg ht.le, mul_one, mul_inv, inv_inv, inv_inv]
  have heval := hspec ![x, m.absCoeffM, m.matCoeffP] ![m.E0, m.diffCoeffK, t] hb
  have h0 := congr_fun heval 0
  have h1 := congr_fun heval 1
  rw [hpi_in_out, hout0] at h0
  rw [hpi_in_out, hout1] at h1
  exact ⟨by simpa [MaterialModel.radSimAnsatz_def, f] using h0,
    by simpa [MaterialModel.matSimAnsatz_def, g] using h1⟩

/-! ### 5. Similarity Exponent `δ` Identities (Eq. `(24)`) -/

/-- Equivalence between the two expressions for `\delta` in Eq. `(24)`,
`m.delta = m.deltaAlt`. -/
theorem delta_eq_deltaAlt {m : MaterialModel} (hτ : m.tauDenom ≠ 0) (hω : m.omegaDenom ≠ 0)
    (hnd : 2 - m.omega * (1 + m.lam) ≠ 0) : m.delta = m.deltaAlt := by
  set D := m.tauDenom
  set W := m.omegaDenom
  set C := (m.beta - 4) * (1 + m.lam') + (m.alpha + m.alpha') * (1 - m.mu)
  have hD : D ≠ 0 := hτ
  have hW : W ≠ 0 := hω
  have hc : C ≠ 0 := by
    intro h0
    apply hnd
    rw [MaterialModel.omega_def]
    change 2 - 2 * (m.beta - 4) / W * (1 + m.lam) = 0
    field_simp [hW]
    rw [show W = (m.beta - 4) * (2 + m.lam + m.lam') + (m.alpha + m.alpha') * (1 - m.mu) from
      MaterialModel.omegaDenom_def m]
    rw [show C = (m.beta - 4) * (1 + m.lam') + (m.alpha + m.alpha') * (1 - m.mu) from rfl] at h0
    linear_combination 2 * h0
  have hnum : 1 + m.alpha * ((1 - m.mu) / D) = C / D := by
    field_simp [hD]
    rw [show D = (m.beta - 4) * (1 + m.lam') + m.alpha' * (1 - m.mu) from
      MaterialModel.tauDenom_def m]
    dsimp only [C]
    ring
  have hden : 2 - 2 * (m.beta - 4) / W * (m.lam + 1) = (2 * C) / W := by
    field_simp [hW]
    rw [show W = (m.beta - 4) * (2 + m.lam + m.lam') + (m.alpha + m.alpha') * (1 - m.mu) from
      MaterialModel.omegaDenom_def m]
    dsimp only [C]
    ring
  have hrhs : m.alpha' * (1 - m.mu) + (m.beta - 4) * (1 + m.lam') = D := by
    dsimp only [D]
    rw [MaterialModel.tauDenom_def, add_comm]
  rw [MaterialModel.delta_def, MaterialModel.deltaAlt_def, MaterialModel.tau_def,
    MaterialModel.omega_def]
  change (1 + m.alpha * ((1 - m.mu) / D)) / (2 - 2 * (m.beta - 4) / W * (m.lam + 1)) =
    (1 / 2 : ℝ) * (1 + (m.alpha * (1 - m.mu) + (m.beta - 4) * (1 + m.lam)) /
      (m.alpha' * (1 - m.mu) + (m.beta - 4) * (1 + m.lam')))
  rw [hnum, hden, hrhs]
  field_simp [hD, hW, hc]
  dsimp only [W, D]
  rw [MaterialModel.omegaDenom_def, MaterialModel.tauDenom_def]
  ring

/-- When total and absorption opacities share the same temperature and density exponents
(`m.alpha = m.alpha'` and `m.lam = m.lam'`), the similarity propagation exponent satisfies
`m.delta = 1` (`manuscript.tex:474-477`). -/
theorem delta_eq_one_of_equal_opacities {m : MaterialModel} (hα : m.alpha = m.alpha')
    (hlam : m.lam = m.lam') (hτ : m.tauDenom ≠ 0) (hnd : 2 - m.omega * (1 + m.lam) ≠ 0) :
    m.delta = 1 := by
  have hω : m.omegaDenom ≠ 0 := by
    intro h0
    apply hτ
    rw [MaterialModel.omegaDenom_def, hα, hlam] at h0
    rw [MaterialModel.tauDenom_def]
    linarith
  rw [delta_eq_deltaAlt hτ hω hnd, MaterialModel.deltaAlt_def, hα, hlam]
  set D' := m.alpha' * (1 - m.mu) + (m.beta - 4) * (1 + m.lam')
  have hτ' : D' ≠ 0 := by
    intro h0
    apply hτ
    rw [MaterialModel.tauDenom_def]
    dsimp only [D'] at h0
    linarith
  rw [show (1 / 2 : ℝ) * (1 + (m.alpha' * (1 - m.mu) + (m.beta - 4) * (1 + m.lam')) / D') =
      (1 / 2 : ℝ) * (1 + D' / D') from rfl]
  rw [div_self hτ']
  norm_num

/-- When `m.alpha = m.alpha'` and `m.beta = 4` (with `m.alpha' ≠ 0` and `1 - m.mu ≠ 0`),
`m.delta = 1` (`manuscript.tex:474-477`). -/
theorem delta_eq_one_of_alpha_eq_beta_four {m : MaterialModel} (hα : m.alpha = m.alpha')
    (hbeta : m.beta = 4) (hα' : m.alpha' ≠ 0) (hmu : 1 - m.mu ≠ 0) :
    m.delta = 1 := by
  have hτ : m.tauDenom ≠ 0 := by
    rw [MaterialModel.tauDenom_def, hbeta]
    simpa [zero_mul, zero_add] using mul_ne_zero hα' hmu
  have hω : m.omegaDenom ≠ 0 := by
    rw [MaterialModel.omegaDenom_def, hbeta, hα]
    have h2 : (m.alpha' + m.alpha') * (1 - m.mu) ≠ 0 := by
      have h2a : m.alpha' + m.alpha' ≠ 0 := by
        rw [← two_mul]
        exact mul_ne_zero two_ne_zero hα'
      exact mul_ne_zero h2a hmu
    simpa [zero_mul, zero_add] using h2
  have homega0 : m.omega = 0 := by rw [MaterialModel.omega_def, hbeta]; norm_num
  have hnd : 2 - m.omega * (1 + m.lam) ≠ 0 := by rw [homega0]; norm_num
  rw [delta_eq_deltaAlt hτ hω hnd, MaterialModel.deltaAlt_def, hα, hbeta]
  set D' := m.alpha' * (1 - m.mu)
  have hτ' : D' ≠ 0 := mul_ne_zero hα' hmu
  change (1 / 2 : ℝ) * (1 + (D' + (4 - 4) * (1 + m.lam)) / (D' + (4 - 4) * (1 + m.lam'))) = 1
  simp only [sub_self, zero_mul, add_zero]
  rw [div_self hτ']
  norm_num

/-! ### 6. Specialization `β = 4` and Erratum 2 (`manuscript.tex:499-500`) -/

/-- Exact relation between `dimB` and `dimA` when `m.beta = 4` under physical positivity of `a`
and `rho0`: `\mathcal{B} = (a / (\mathcal{F} \rho_0^{1-\mu})) \mathcal{A}`. -/
theorem dimB_eq_of_beta_four {m : MaterialModel} (ha : 0 < m.a) (hrho : 0 < m.rho0)
    (hbeta : m.beta = 4) :
    m.dimB = (m.a / (m.Fmat * m.rho0 ^ (1 - m.mu))) * m.dimA := by
  rw [MaterialModel.dimB_def, MaterialModel.dimA_def, MaterialModel.matCoeffP_def,
    MaterialModel.absCoeffM_def, hbeta]
  have he1 : (4 - 4 - m.alpha - m.alpha') / (4 * (m.alpha * m.tau + 1)) =
      -(m.alpha + m.alpha') / (4 * (m.alpha * m.tau + 1)) := by ring
  have he2 : ((m.alpha' + 4 - 4) * m.tau - 1) / (m.alpha * m.tau + 1) =
      (m.alpha' * m.tau - 1) / (m.alpha * m.tau + 1) := by ring
  have ha_pow : m.a ^ ((m.alpha' + 4) / 4) = m.a ^ (m.alpha' / 4) * m.a := by
    have hexp : (m.alpha' + 4) / 4 = m.alpha' / 4 + 1 := by ring
    rw [hexp, Real.rpow_add ha, Real.rpow_one]
  have hrho_pow : m.rho0 ^ (m.lam' + m.mu) =
      m.rho0 ^ (1 + m.lam') / m.rho0 ^ (1 - m.mu) := by
    have hexp : m.lam' + m.mu = (1 + m.lam') - (1 - m.mu) := by ring
    rw [hexp, Real.rpow_sub hrho]
  rw [he1, he2, ha_pow, hrho_pow]
  have hrho_ne : m.rho0 ^ (1 - m.mu) ≠ 0 := (Real.rpow_pos_of_pos hrho _).ne'
  ring

/-- Specialization `m.beta = 4`: when `m.IsPhysical`, `m.alpha' ≠ 0`, and `m.mu < 1`, both
denominators `tauDenom` and `omegaDenom` are nonzero, `m.omega = 0`, `m.tau = 1 / m.alpha'`, and
`m.dimB = (m.a / (m.Fmat * m.rho0 ^ (1 - m.mu))) * m.dimA` (`manuscript.tex:439-440, 499-500`).
-/
theorem beta_four_tau_omega {m : MaterialModel} (hm : m.IsPhysical) (hbeta : m.beta = 4)
    (hα' : m.alpha' ≠ 0) (hmu : m.mu < 1) :
    m.tauDenom ≠ 0 ∧ m.omegaDenom ≠ 0 ∧ m.omega = 0 ∧ m.tau = 1 / m.alpha' ∧
      m.dimB = (m.a / (m.Fmat * m.rho0 ^ (1 - m.mu))) * m.dimA := by
  have hα'_pos : 0 < m.alpha' := lt_of_le_of_ne hm.alpha'_nonneg hα'.symm
  have hmu_pos : 0 < 1 - m.mu := sub_pos.mpr hmu
  have hτ : m.tauDenom ≠ 0 := by
    rw [MaterialModel.tauDenom_def, hbeta]
    nlinarith
  have hω : m.omegaDenom ≠ 0 := by
    rw [MaterialModel.omegaDenom_def, hbeta]
    have hsum_pos : 0 < m.alpha + m.alpha' := add_pos_of_nonneg_of_pos hm.alpha_nonneg hα'_pos
    nlinarith
  have homega : m.omega = 0 := by rw [MaterialModel.omega_def, hbeta]; norm_num
  have htau : m.tau = 1 / m.alpha' := by
    rw [MaterialModel.tau_def, MaterialModel.tauDenom_def, hbeta]
    have h1 : m.alpha' * (1 - m.mu) ≠ 0 := mul_ne_zero hα' hmu_pos.ne'
    change (1 - m.mu) / ((4 - 4) * (1 + m.lam') + m.alpha' * (1 - m.mu)) = 1 / m.alpha'
    simp only [sub_self, zero_mul, zero_add]
    field_simp [hα', h1]
  exact ⟨hτ, hω, homega, htau, dimB_eq_of_beta_four hm.a_pos hm.rho0_pos hbeta⟩

/-- **Erratum 2 (general refutation)**: for any physical `MaterialModel` with `m.beta = 4`,
`m.rho0 ≠ 1`, and `m.mu < 1`, the corrected identity `m.dimB = (m.a / (m.Fmat * m.rho0 ^
(1 - m.mu))) * m.dimA` holds, whereas the printed formula `m.dimB = (m.a / m.Fmat) * m.dimA` in
`manuscript.tex:499-500` fails. -/
theorem erratum2_beta_four_dimB_ne {m : MaterialModel} (hm : m.IsPhysical) (hbeta : m.beta = 4)
    (hrho : m.rho0 ≠ 1) (hmu : m.mu < 1) :
    m.dimB = (m.a / (m.Fmat * m.rho0 ^ (1 - m.mu))) * m.dimA ∧
      m.dimB ≠ (m.a / m.Fmat) * m.dimA := by
  have hcorr := dimB_eq_of_beta_four hm.a_pos hm.rho0_pos hbeta
  refine ⟨hcorr, ?_⟩
  rw [hcorr]
  intro heq
  have hA : m.dimA ≠ 0 := (MaterialModel.dimA_pos hm).ne'
  have ha : m.a ≠ 0 := hm.a_pos.ne'
  have hF : m.Fmat ≠ 0 := hm.Fmat_pos.ne'
  have hrho_pow : m.rho0 ^ (1 - m.mu) = 1 := by
    have h1 : m.a / (m.Fmat * m.rho0 ^ (1 - m.mu)) = m.a / m.Fmat := mul_right_cancel₀ hA heq
    have h2 : (m.Fmat * m.rho0 ^ (1 - m.mu))⁻¹ = m.Fmat⁻¹ := by
      apply mul_left_cancel₀ ha
      simpa [div_eq_mul_inv] using h1
    have h3 : m.Fmat * m.rho0 ^ (1 - m.mu) = m.Fmat := inv_injective h2
    apply mul_left_cancel₀ hF
    simpa [mul_one] using h3
  rcases lt_or_gt_of_ne hrho with hlt | hgt
  · exact (Real.rpow_lt_one hm.rho0_pos.le hlt (sub_pos.mpr hmu)).ne hrho_pow
  · exact (Real.one_lt_rpow hgt (sub_pos.mpr hmu)).ne' hrho_pow

/-- Sharpness of Erratum 2: when `m.beta = 4` and either `m.rho0 = 1` or `m.mu = 1`, the
printed identity `m.dimB = (m.a / m.Fmat) * m.dimA` holds. -/
theorem beta_four_dimB_eq_printed_iff {m : MaterialModel} (hm : m.IsPhysical)
    (hbeta : m.beta = 4) :
    m.dimB = (m.a / m.Fmat) * m.dimA ↔ (m.rho0 = 1 ∨ m.mu = 1) := by
  have hcorr := dimB_eq_of_beta_four hm.a_pos hm.rho0_pos hbeta
  rw [hcorr]
  constructor
  · intro heq
    by_contra hnot
    push Not at hnot
    have hmu : m.mu < 1 := lt_of_le_of_ne hm.mu_le_one hnot.2
    exact (erratum2_beta_four_dimB_ne hm hbeta hnot.1 hmu).2 (hcorr.trans heq)
  · rintro (hrho1 | hmu1)
    · rw [hrho1, Real.one_rpow, mul_one]
    · rw [hmu1, sub_self, Real.rpow_zero, mul_one]

/-- **Erratum 2 (explicit non-vacuous counterexample)**: there exists a physical `MaterialModel`
with `m.beta = 4`, `m.rho0 = 2`, `m.mu = 0`, `m.alpha' = 1`, and nonzero denominators `tauDenom`
and `omegaDenom` satisfying `m.dimB = (m.a / (2 * m.Fmat)) * m.dimA` and
`m.dimB ≠ (m.a / m.Fmat) * m.dimA`, refuting `manuscript.tex:499-500`. -/
theorem erratum2_beta_four_dimB_counterexample :
    ∃ m : MaterialModel, m.IsPhysical ∧ m.beta = 4 ∧ m.rho0 = 2 ∧ m.mu = 0 ∧ m.alpha' = 1 ∧
      m.tauDenom ≠ 0 ∧ m.omegaDenom ≠ 0 ∧
      m.dimB = (m.a / (2 * m.Fmat)) * m.dimA ∧ m.dimB ≠ (m.a / m.Fmat) * m.dimA := by
  let m : MaterialModel :=
    { c := 30, a := 1, G := 1, G' := 1, Fmat := 1, rho0 := 2, T0 := 1,
      alpha := 1, alpha' := 1, lam := 0, lam' := 0, beta := 4, mu := 0 }
  have hm : m.IsPhysical :=
    { c_pos := by norm_num [m]
      a_pos := by norm_num [m]
      G_pos := by norm_num [m]
      G'_pos := by norm_num [m]
      Fmat_pos := by norm_num [m]
      rho0_pos := by norm_num [m]
      T0_pos := by norm_num [m]
      alpha_nonneg := by norm_num [m]
      alpha'_nonneg := by norm_num [m]
      lam_nonneg := by norm_num [m]
      lam'_nonneg := by norm_num [m]
      beta_nonneg := by norm_num [m]
      mu_nonneg := by norm_num [m]
      mu_le_one := by norm_num [m] }
  have hspec := beta_four_tau_omega hm rfl (by norm_num [m]) (by norm_num [m])
  have hne := erratum2_beta_four_dimB_ne hm rfl (by norm_num [m]) (by norm_num [m])
  have hpow : m.rho0 ^ (1 - m.mu) = 2 := by norm_num [m]
  refine ⟨m, hm, rfl, rfl, rfl, rfl, hspec.1, hspec.2.1, ?_, hne.2⟩
  rw [hspec.2.2.2.2, hpow, mul_comm m.Fmat 2]

end

end Papers.arxiv_2411_14891
