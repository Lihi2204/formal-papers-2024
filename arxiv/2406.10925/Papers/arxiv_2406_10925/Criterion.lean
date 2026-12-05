module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Ru Lee, "Determination of the
   Hamiltonian from the Equations of Motion with Illustration from Examples", arXiv:2406.10925
   (v1), https://arxiv.org/abs/2406.10925. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_10925/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SkewSymmetricProduct
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Papers.arxiv_2406_10925.Defs
public import Papers.arxiv_2406_10925.EvolutionDefs
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg

/-!
# Hamiltonian Criterion, Characteristic Polynomial Parity, Damped Oscillator, and RCF Recurrence

Formalization of `main.tex` lines 122–142 (damped oscillator), lines 231–236 and 276–285
(Theorem 2.1 and characteristic-polynomial parity), and lines 289–344 (Section 3 RCF companion
factorization and recurrence) for Chung-Ru Lee, *Determination of the Hamiltonian from the
Equations of Motion with Illustration from Examples* (`arXiv:2406.10925v1`).

## Formalization Notes

- `main.tex` line 235 (`thm:main`): invertibility of $M$ is unnecessary for the forward implication
  (`freeParticleMatrix`), whereas `singularFourMatrix` ($J_3(0) \oplus J_1(0)$) satisfies
  $M \sim -M$ without allowing any Hamiltonian.
- `main.tex` line 341: the printed RHS $-a_{2r_k - 2 - 2m}$ is a shifted-index typo; the true
  index is $-a_{2r_k - 2m}$ (`evenCompanionPair_recurrence_coeff`), witnessed at $r = 2, m = 1$
  for $p(X) = X^4 + X^2 + 2$ (`rcfRecurrence_typo_counterexample`).
-/

public section

namespace Papers.arxiv_2406_10925

open Matrix Polynomial

/-! ### Section 2 & 3: Main Hamiltonian Criterion (Theorem 2.1) -/

/-- Congruence invariance of `AllowsHamiltonian` (`main.tex` lines 290–292): if `M` allows a
quadratic Hamiltonian with constant symplectic form and `N` is conjugate to `M`, then `N` also
allows a Hamiltonian. -/
theorem allowsHamiltonian_of_isConj {n : ℕ}
    {M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : AllowsHamiltonian M) (hconj : IsConj M N) :
    AllowsHamiltonian N := by
  rw [allowsHamiltonian_iff_exists_isAlternating_isUnit_isSymm] at hM ⊢
  exact Matrix.exists_isAlternating_isUnit_isSymm_mul_eq_of_isConj hconj hM

/-- General forward direction of Theorem 2.1 (`main.tex` lines 232–236): every linear evolution
matrix `M` allowing a Hamiltonian (even if singular) is conjugate to `-M`. -/
theorem isConj_neg_of_allowsHamiltonian {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : AllowsHamiltonian M) :
    IsConj M (-M) := by
  obtain ⟨A, S, hAalt, hAu, hS, hEq⟩ :=
    (allowsHamiltonian_iff_exists_isAlternating_isUnit_isSymm M).mp hM
  exact Matrix.isConj_neg_of_isAlternating_isUnit_isSymm_mul hAalt hAu hS hEq

/-- Theorem 2.1 (`main.tex` lines 232–236) for invertible matrices: if
$M \in \mathrm{GL}_{2n}(\mathbb{R})$, then $\dot{\xi} = M\xi$ allows a quadratic Hamiltonian with
constant symplectic form if and only if `M` is conjugate to `-M`. -/
theorem allowsHamiltonian_iff_isConj_neg_of_isUnit {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : IsUnit M) :
    AllowsHamiltonian M ↔ IsConj M (-M) :=
  (allowsHamiltonian_iff_exists_isAlternating_isUnit_isSymm M).trans
    (Matrix.exists_isAlternating_isUnit_isSymm_mul_eq_iff_isConj_neg
      (two_ne_zero : (2 : ℝ) ≠ 0) hM)

/-- Group-valued statement of Theorem 2.1 (`main.tex` line 235) for
$M \in \mathrm{GL}_{2n}(\mathbb{R})$. -/
theorem allowsHamiltonian_gl_iff_isConj_neg {n : ℕ} (M : GL (Fin n ⊕ Fin n) ℝ) :
    AllowsHamiltonian (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) ↔
      IsConj (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
        (-(M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) :=
  allowsHamiltonian_iff_isConj_neg_of_isUnit M.isUnit

/-- Evolution matrix of the 1D free particle ($\dot{p} = 0$, $\dot{x} = p$,
$H = \frac{1}{2} p^2$, $\omega = dp \wedge dx$). -/
def freeParticleMatrix : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  fromBlocks 0 0 1 0

theorem freeParticleMatrix_def :
    freeParticleMatrix = fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 0 := by rfl

/-- The 1D free particle allows the canonical Hamiltonian $H = \frac{1}{2}p^2$ even though
`freeParticleMatrix` is singular, showing `IsUnit M` is not necessary for `AllowsHamiltonian M`. -/
theorem freeParticleMatrix_allowsHamiltonian_and_not_isUnit :
    AllowsHamiltonian freeParticleMatrix ∧ ¬ IsUnit freeParticleMatrix := by
  refine ⟨?_, ?_⟩
  · refine AllowsCanonicalHamiltonian.allowsHamiltonian ?_
    rw [allowsCanonicalHamiltonian_iff]
    refine ⟨fromBlocks 1 0 0 0, ?_, by simp [freeParticleMatrix, fromBlocks_multiply]⟩
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp
  · have hfp : freeParticleMatrix = stdEvolutionMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 := by
      rw [freeParticleMatrix_def, stdEvolutionMatrix_def]
    rw [hfp, isUnit_stdEvolutionMatrix_iff]
    exact not_isUnit_zero

/-- The singular $4 \times 4$ nilpotent Jordan matrix $J_3(0) \oplus J_1(0)$ on `Fin 2 ⊕ Fin 2`,
reindexed along `finSumFinEquiv` so entries `(inl 0, inl 1)` and `(inl 1, inr 0)` are `1`. -/
def singularFourMatrix : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if (i = Sum.inl 0 ∧ j = Sum.inl 1) ∨ (i = Sum.inl 1 ∧ j = Sum.inr 0) then 1 else 0

theorem singularFourMatrix_def :
    singularFourMatrix = Matrix.of fun i j : Fin 2 ⊕ Fin 2 ↦
      if (i = Sum.inl 0 ∧ j = Sum.inl 1) ∨ (i = Sum.inl 1 ∧ j = Sum.inr 0) then 1 else 0 := by
  rfl

@[simp]
theorem singularFourMatrix_apply (i j : Fin 2 ⊕ Fin 2) :
    singularFourMatrix i j =
      if (i = Sum.inl 0 ∧ j = Sum.inl 1) ∨ (i = Sum.inl 1 ∧ j = Sum.inr 0) then 1 else 0 := by
  rfl

/-- Sharpness witness for Theorem 2.1 (`main.tex` line 235): `singularFourMatrix` ($J_3(0) \oplus
J_1(0)$) is conjugate to its negative, yet admits no quadratic Hamiltonian with constant symplectic
structure. -/
theorem singularFourMatrix_isConj_neg_and_not_allowsHamiltonian :
    IsConj singularFourMatrix (-singularFourMatrix) ∧ ¬ AllowsHamiltonian singularFourMatrix := by
  refine ⟨?_, ?_⟩
  · let P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      Matrix.diagonal fun i ↦ if i = Sum.inl 1 then (-1 : ℝ) else 1
    have hPP : P * P = 1 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp [P]
    refine ⟨⟨P, P, hPP, hPP⟩, ?_⟩
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;> simp [P, singularFourMatrix]
  · intro h
    obtain ⟨A, S, hAalt, hAu, hS, hEq⟩ :=
      (allowsHamiltonian_iff_exists_isAlternating_isUnit_isSymm singularFourMatrix).mp h
    let B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := A⁻¹
    have hAu' : IsUnit A := hAu
    obtain ⟨U, hU⟩ := hAu'
    have hinvU : A⁻¹ = (↑U⁻¹ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) := by
      rw [← hU]; exact inv_eq_right_inv U.mul_inv
    have hBA : B * A = 1 := by rw [show B = A⁻¹ from rfl, hinvU, ← hU]; exact U.inv_mul
    have hAB : A * B = 1 := by rw [show B = A⁻¹ from rfl, hinvU, ← hU]; exact U.mul_inv
    have hBalt : B.IsAlternating := isAlternating_inv_of_isUnit hAalt hAu
    have hBM : B * singularFourMatrix = S := by
      rw [hEq, ← Matrix.mul_assoc, hBA, Matrix.one_mul]
    let e0 : Fin 2 ⊕ Fin 2 := Sum.inl 0
    let e1 : Fin 2 ⊕ Fin 2 := Sum.inl 1
    let e2 : Fin 2 ⊕ Fin 2 := Sum.inr 0
    let e3 : Fin 2 ⊕ Fin 2 := Sum.inr 1
    have hS0 : ∀ i, S i e0 = 0 := fun i ↦ by
      rw [← hBM, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by rcases k with k | k <;> fin_cases k <;> simp [e0]
    have hS3 : ∀ i, S i e3 = 0 := fun i ↦ by
      rw [← hBM, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by rcases k with k | k <;> fin_cases k <;> simp [e3]
    have hS1 : ∀ i, S i e1 = B i e0 := fun i ↦ by
      rw [← hBM, Matrix.mul_apply, Finset.sum_eq_single e0]
      · simp [e0, e1]
      · intro k _ hk; rcases k with k | k <;> fin_cases k <;>
          first | exact (hk rfl).elim | simp [e1]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hS2 : ∀ i, S i e2 = B i e1 := fun i ↦ by
      rw [← hBM, Matrix.mul_apply, Finset.sum_eq_single e1]
      · simp [e1, e2]
      · intro k _ hk; rcases k with k | k <;> fin_cases k <;>
          first | exact (hk rfl).elim | simp [e2]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hB10 : B e1 e0 = 0 := by
      have h01 : B e0 e1 = 0 := by rw [← hS2 e0, hS.apply, hS0 e2]
      rw [hBalt.apply_symm e0 e1, h01, neg_zero]
    have hB20 : B e2 e0 = 0 := by rw [← hS1 e2, hS.apply, hS2 e1, hBalt.diag_eq_zero e1]
    have hB30 : B e3 e0 = 0 := by rw [← hS1 e3, hS.apply, hS3 e1]
    have hcol0 : B *ᵥ Pi.single e0 1 = 0 := by
      ext i; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single e0]
      · simp only [Pi.single_eq_same, mul_one]
        rcases i with i | i <;> fin_cases i
        · exact hBalt.diag_eq_zero e0
        · exact hB10
        · exact hB20
        · exact hB30
      · intro k _ hk; rw [Pi.single_eq_of_ne hk, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hunit : (A * B) *ᵥ Pi.single e0 1 = Pi.single e0 1 := by rw [hAB, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, hcol0, Matrix.mulVec_zero] at hunit
    exact absurd (congrFun hunit e0) (by simp)

/-! ### Section 2: Characteristic Polynomial Evenness -/

/-- Every linear evolution matrix `M` allowing a Hamiltonian (whether invertible or singular) has
an even characteristic polynomial (`main.tex` lines 276–279). -/
theorem isEven_charpoly_of_allowsHamiltonian {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h : AllowsHamiltonian M) :
    M.charpoly.IsEven := by
  obtain ⟨P, hP⟩ := isConj_neg_of_allowsHamiltonian h
  have hPinv : (P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)⁻¹ =
      (↑P⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := inv_eq_right_inv P.mul_inv
  have hconj_eq : (P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * M *
      (P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)⁻¹ = -M := by
    rw [hPinv, hP.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have hcp_neg : (-M).charpoly = M.charpoly := by
    rw [← hconj_eq]; exact Matrix.charpoly_units_conj P M
  rw [Matrix.charpoly_neg] at hcp_neg
  have heven_card : Even (Fintype.card (Fin n ⊕ Fin n)) := by
    rw [Fintype.card_sum, Fintype.card_fin, ← two_mul]; exact even_two_mul n
  rw [heven_card.neg_one_pow, one_mul] at hcp_neg
  exact Polynomial.isEven_of_comp_neg_X hcp_neg

/-- Even-degree expansion of the characteristic polynomial of any matrix allowing a Hamiltonian
(`main.tex` eq. (278)): $\det(t I_{2n} - M) = \sum_{m=0}^n a_{2m} t^{2m}$. -/
theorem charpoly_eq_sum_even_of_allowsHamiltonian {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h : AllowsHamiltonian M) :
    M.charpoly =
      ∑ m : Fin (n + 1), Polynomial.C (M.charpoly.coeff (2 * m.1)) * Polynomial.X ^ (2 * m.1) := by
  have heven : M.charpoly.IsEven := isEven_charpoly_of_allowsHamiltonian h
  have hdeg : M.charpoly.natDegree = 2 * n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum, Fintype.card_fin, two_mul]
  ext k; rw [Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_C_mul_X_pow]
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · by_cases hk_le : k ≤ 2 * n
    · obtain ⟨q, hq⟩ := hk_even
      have hq2 : k = 2 * q := by omega
      subst hq2
      let m0 : Fin (n + 1) := ⟨q, by omega⟩
      rw [Finset.sum_eq_single m0]
      · simp [m0]
      · intro m _ hm
        exact ite_eq_right_iff.mpr fun he ↦ False.elim (hm (Fin.ext (by dsimp [m0]; omega)))
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · have hlt : M.charpoly.natDegree < k := by rw [hdeg]; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      exact (Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun he ↦ by omega).symm
  · rw [heven k hk_odd]
    exact (Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun he ↦
      absurd hk_odd (Nat.not_odd_iff_even.mpr ⟨m.1, by omega⟩)).symm

/-! ### Section 1 & 2: Damped Harmonic Oscillator -/

/-- First-order evolution matrix $M = \begin{pmatrix} -\gamma & -1 \\ 1 & 0 \end{pmatrix}$ of
the damped harmonic oscillator $\ddot{x} + \gamma \dot{x} + x = 0$ (`main.tex` lines 281–284). -/
def dampedOscillatorMatrix (γ : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  stdEvolutionMatrix (Matrix.of fun _ _ ↦ -γ) (-1)

theorem dampedOscillatorMatrix_def (γ : ℝ) :
    dampedOscillatorMatrix γ = stdEvolutionMatrix (Matrix.of fun _ _ ↦ -γ) (-1) := by rfl

@[simp] theorem block11_dampedOscillatorMatrix (γ : ℝ) :
    block11 (dampedOscillatorMatrix γ) = Matrix.of fun _ _ ↦ -γ := by
  rw [dampedOscillatorMatrix_def, block11_stdEvolutionMatrix]

@[simp] theorem block12_dampedOscillatorMatrix (γ : ℝ) :
    block12 (dampedOscillatorMatrix γ) = -1 := by
  rw [dampedOscillatorMatrix_def, block12_stdEvolutionMatrix]

@[simp] theorem block21_dampedOscillatorMatrix (γ : ℝ) :
    block21 (dampedOscillatorMatrix γ) = 1 := by
  rw [dampedOscillatorMatrix_def, block21_stdEvolutionMatrix]

@[simp] theorem block22_dampedOscillatorMatrix (γ : ℝ) :
    block22 (dampedOscillatorMatrix γ) = 0 := by
  rw [dampedOscillatorMatrix_def, block22_stdEvolutionMatrix]

/-- Characteristic polynomial of the damped oscillator evolution matrix (`main.tex` line 285):
$\det(t I_2 - M) = t^2 + \gamma t + 1$. -/
theorem charpoly_dampedOscillatorMatrix (γ : ℝ) :
    (dampedOscillatorMatrix γ).charpoly =
      Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 := by
  rw [← Matrix.charpoly_reindex finSumFinEquiv (dampedOscillatorMatrix γ),
    Matrix.charpoly, Matrix.det_fin_two]
  have h0 : (finSumFinEquiv.symm (0 : Fin 2) : Fin 1 ⊕ Fin 1) = Sum.inl 0 := by decide
  have h1 : (finSumFinEquiv.symm (1 : Fin 2) : Fin 1 ⊕ Fin 1) = Sum.inr 0 := by decide
  simp [Matrix.charmatrix, dampedOscillatorMatrix_def, stdEvolutionMatrix_def, h0, h1]; ring

/-- The damped harmonic oscillator allows a quadratic Hamiltonian (with some constant symplectic
structure) if and only if the damping coefficient vanishes ($\gamma = 0$) (`main.tex` line 285). -/
theorem allowsHamiltonian_dampedOscillator_iff (γ : ℝ) :
    AllowsHamiltonian (dampedOscillatorMatrix γ) ↔ γ = 0 := by
  constructor
  · intro h
    have hev := isEven_charpoly_of_allowsHamiltonian h
    rw [charpoly_dampedOscillatorMatrix] at hev
    simpa [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_one] using hev 1 odd_one
  · rintro rfl
    refine AllowsCanonicalHamiltonian.allowsHamiltonian ?_
    rw [allowsCanonicalHamiltonian_iff]
    refine ⟨1, isSymm_one, ?_⟩; rw [Matrix.mul_one]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [dampedOscillatorMatrix_def, stdEvolutionMatrix_def]

/-- Total mechanical energy $E(t) = \frac{1}{2}(\dot{x}(t)^2 + x(t)^2)$ of the damped oscillator
(`main.tex` lines 127–130). -/
noncomputable def dampedEnergy (x x' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x' t ^ 2 + x t ^ 2)

theorem dampedEnergy_def (x x' : ℝ → ℝ) (t : ℝ) :
    dampedEnergy x x' t = (1 / 2 : ℝ) * (x' t ^ 2 + x t ^ 2) := by rfl

/-- Mechanical energy dissipation identity (`main.tex` line 130): along any trajectory solving
$\ddot{x} + \gamma \dot{x} + x = 0$, $\frac{d}{dt}\left(\frac{1}{2}\dot{x}^2 +
\frac{1}{2}x^2\right) = -\gamma \dot{x}^2$. -/
theorem hasDerivAt_dampedEnergy {γ t : ℝ} {x x' : ℝ → ℝ}
    (hx : HasDerivAt x (x' t) t) (hx' : HasDerivAt x' (-γ * x' t - x t) t) :
    HasDerivAt (dampedEnergy x x') (-γ * x' t ^ 2) t := by
  exact (((hx'.pow 2).add (hx.pow 2)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)

/-- When $\gamma > 0$ and $\dot{x}(t) \neq 0$, mechanical energy strictly decreases (`main.tex`
line 130). -/
theorem dampedEnergy_deriv_neg {γ : ℝ} (hγ : 0 < γ) {v : ℝ} (hv : v ≠ 0) :
    -γ * v ^ 2 < 0 := by
  have hpos : 0 < γ * v ^ 2 := mul_pos hγ (sq_pos_of_ne_zero hv); linarith

private noncomputable def dampedOscillatorOneFormCLM (γ : ℝ) :
    PhaseSpace 1 →L[ℝ] (PhaseSpace 1 →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ LinearMap.toContinuousLinearMap
        ((canonicalSymplecticForm 1).toBilinForm (dampedOscillatorMatrix γ *ᵥ ξ))
      map_add' := fun ξ₁ ξ₂ ↦ by
        ext u; simp only [LinearMap.coe_toContinuousLinearMap', add_apply, Matrix.mulVec_add]
        exact LinearMap.congr_fun ((canonicalSymplecticForm 1).toBilinForm.map_add
          (dampedOscillatorMatrix γ *ᵥ ξ₁) (dampedOscillatorMatrix γ *ᵥ ξ₂)) u
      map_smul' := fun c ξ ↦ by
        ext u; simp only [LinearMap.coe_toContinuousLinearMap', RingHom.id_apply, smul_apply,
          smul_eq_mul, Matrix.mulVec_smul]
        exact LinearMap.congr_fun ((canonicalSymplecticForm 1).toBilinForm.map_smul c
          (dampedOscillatorMatrix γ *ᵥ ξ)) u }

/-- The 1-form $i_{\mathbf{X}}\omega_{\mathrm{can}}$ on `PhaseSpace 1` associated to the damped
oscillator vector field $\mathbf{X}(\xi) = M\xi$ (`main.tex` line 141:
$-p\,dp - x\,dx - \gamma p\,dx$). -/
noncomputable def dampedOscillatorOneForm (γ : ℝ) (ξ : PhaseSpace 1) :
    (PhaseSpace 1) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (PhaseSpace 1) ℝ (0 : Fin 1)
    (dampedOscillatorOneFormCLM γ ξ)

theorem dampedOscillatorOneForm_def (γ : ℝ) (ξ : PhaseSpace 1) :
    dampedOscillatorOneForm γ ξ =
      ContinuousAlternatingMap.ofSubsingleton ℝ (PhaseSpace 1) ℝ (0 : Fin 1)
        (LinearMap.toContinuousLinearMap
          ((canonicalSymplecticForm 1).toBilinForm (dampedOscillatorMatrix γ *ᵥ ξ))) := by
  ext v; rfl

@[simp] theorem dampedOscillatorOneForm_apply (γ : ℝ) (ξ : PhaseSpace 1)
    (v : Fin 1 → PhaseSpace 1) :
    dampedOscillatorOneForm γ ξ v =
      canonicalSymplecticForm 1 (dampedOscillatorMatrix γ *ᵥ ξ) (v 0) := by rfl

/-- Coordinate formula $-p\,dp - x\,dx - \gamma p\,dx$ for $i_{\mathbf{X}}\omega_{\mathrm{can}}$
(`main.tex` line 141). -/
theorem canonicalSymplecticForm_dampedOscillatorMatrix_mulVec (γ : ℝ) (ξ u : PhaseSpace 1) :
    canonicalSymplecticForm 1 (dampedOscillatorMatrix γ *ᵥ ξ) u =
      -ξ (Sum.inl 0) * u (Sum.inl 0) - ξ (Sum.inr 0) * u (Sum.inr 0) -
        γ * ξ (Sum.inl 0) * u (Sum.inr 0) := by
  rw [← phaseVec_momentum_position ξ, ← phaseVec_momentum_position u, dampedOscillatorMatrix_def,
    stdEvolutionMatrix_def, fromBlocks_mulVec_phaseVec, canonicalSymplecticForm_phaseVec]
  simp [dotProduct, Matrix.mulVec]; ring

private lemma dampedOscillatorOneForm_eq_clm (γ : ℝ) :
    dampedOscillatorOneForm γ =
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := PhaseSpace 1) (F := ℝ)
          (0 : Fin 1)).toContinuousLinearMap.comp (dampedOscillatorOneFormCLM γ) := by
  ext ξ v; rfl

private lemma eval_dampedOscillatorOneForm_clm (γ : ℝ) (v : Fin 1 → PhaseSpace 1) :
    ∃ L : PhaseSpace 1 →L[ℝ] ℝ, ∀ η, dampedOscillatorOneForm γ η v = L η := by
  refine ⟨LinearMap.toContinuousLinearMap
    { toFun := fun η ↦ canonicalSymplecticForm 1 (dampedOscillatorMatrix γ *ᵥ η) (v 0)
      map_add' := fun η₁ η₂ ↦ by
        simp only [canonicalSymplecticForm_dampedOscillatorMatrix_mulVec, Pi.add_apply]; ring
      map_smul' := fun c η ↦ by
        simp only [canonicalSymplecticForm_dampedOscillatorMatrix_mulVec, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]; ring }, fun η ↦ dampedOscillatorOneForm_apply γ η v⟩

/-- Exterior derivative of `dampedOscillatorOneForm γ` evaluated on the coordinate basis vectors
$(\partial_p, \partial_x)$ equals $-\gamma$ (`main.tex` line 141). -/
theorem extDeriv_dampedOscillatorOneForm_basis (γ : ℝ) (ξ : PhaseSpace 1) :
    extDeriv (dampedOscillatorOneForm γ) ξ
        ![Pi.single (Sum.inl (0 : Fin 1)) 1, Pi.single (Sum.inr (0 : Fin 1)) 1] = -γ := by
  have hdiff : DifferentiableAt ℝ (dampedOscillatorOneForm γ) ξ := by
    rw [dampedOscillatorOneForm_eq_clm]; exact ContinuousLinearMap.differentiableAt _
  let v : Fin 2 → PhaseSpace 1 :=
    ![Pi.single (Sum.inl (0 : Fin 1)) 1, Pi.single (Sum.inr (0 : Fin 1)) 1]
  change extDeriv (dampedOscillatorOneForm γ) ξ v = -γ
  rw [extDeriv_apply hdiff, Fin.sum_univ_two]
  obtain ⟨L0, hL0⟩ := eval_dampedOscillatorOneForm_clm γ (Fin.removeNth 0 v)
  obtain ⟨L1, hL1⟩ := eval_dampedOscillatorOneForm_clm γ (Fin.removeNth 1 v)
  have hf0 : (fun η ↦ dampedOscillatorOneForm γ η (Fin.removeNth 0 v)) = L0 := funext hL0
  have hf1 : (fun η ↦ dampedOscillatorOneForm γ η (Fin.removeNth 1 v)) = L1 := funext hL1
  rw [hf0, hf1, L0.fderiv, L1.fderiv, ← hL0, ← hL1]
  have hr0 : Fin.removeNth 0 v = ![Pi.single (Sum.inr (0 : Fin 1)) (1 : ℝ)] := by
    ext i j; fin_cases i; rfl
  have hr1 : Fin.removeNth 1 v = ![Pi.single (Sum.inl (0 : Fin 1)) (1 : ℝ)] := by
    ext i j; fin_cases i; rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, hr0, hr1, dampedOscillatorOneForm_apply,
    canonicalSymplecticForm_dampedOscillatorMatrix_mulVec, v]
  simp

/-- For nonzero damping $\gamma \neq 0$, `dampedOscillatorOneForm γ` is not closed (`main.tex`
line 141). -/
theorem extDeriv_dampedOscillatorOneForm_ne_zero {γ : ℝ} (hγ : γ ≠ 0) (ξ : PhaseSpace 1) :
    extDeriv (dampedOscillatorOneForm γ) ξ ≠ 0 := by
  intro h0
  have hev := congrArg
    (fun α ↦ α ![Pi.single (Sum.inl (0 : Fin 1)) 1, Pi.single (Sum.inr (0 : Fin 1)) 1]) h0
  rw [extDeriv_dampedOscillatorOneForm_basis] at hev; exact hγ (neg_eq_zero.mp hev)

/-- Non-existence of any $C^2$ Hamiltonian $H : \mathrm{PhaseSpace}\,1 \to \mathbb{R}$ generating
the damped oscillator under the canonical symplectic form when $\gamma \neq 0$ (`main.tex` lines
135–141). -/
theorem not_exists_contDiff_hamiltonian_dampedOscillator {γ : ℝ} (hγ : γ ≠ 0) :
    ¬ ∃ H : PhaseSpace 1 → ℝ, ContDiff ℝ 2 H ∧
      ∀ ξ u : PhaseSpace 1,
        canonicalSymplecticForm 1 (dampedOscillatorMatrix γ *ᵥ ξ) u = -fderiv ℝ H ξ u := by
  rintro ⟨H, hH, hEq⟩
  let φ : PhaseSpace 1 → (PhaseSpace 1) [⋀^Fin 0]→L[ℝ] ℝ :=
    fun η ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (PhaseSpace 1) (Fin 0) (H η)
  have hφ : ContDiff ℝ 2 φ :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (PhaseSpace 1) ℝ
      (Fin 0)).toContinuousLinearMap.contDiff.comp hH
  have hω : dampedOscillatorOneForm γ = (-1 : ℝ) • extDeriv φ := by
    ext η v
    rw [dampedOscillatorOneForm_apply, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, extDeriv_constOfIsEmpty,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, hEq]; ring
  have hd : extDeriv (dampedOscillatorOneForm γ) 0 = 0 := by
    rw [hω, extDeriv_smul, extDeriv_extDeriv_apply hφ.contDiffAt (by simp), smul_zero]
  exact extDeriv_dampedOscillatorOneForm_ne_zero hγ 0 hd

/-- Vector-field form of `not_exists_contDiff_hamiltonian_dampedOscillator` (`main.tex` lines
135–141): when $\gamma \neq 0$, no $C^2$ function $H$ has canonical Hamiltonian vector field
$\mathbf{X}_H(\xi) = M\xi$. -/
theorem not_exists_contDiff_hamiltonianVec_dampedOscillator {γ : ℝ} (hγ : γ ≠ 0) :
    ¬ ∃ H : PhaseSpace 1 → ℝ, ContDiff ℝ 2 H ∧
      ∀ ξ : PhaseSpace 1,
        hamiltonianVec (canonicalSymplecticForm 1) H ξ = dampedOscillatorMatrix γ *ᵥ ξ := by
  rintro ⟨H, hH, hvec⟩
  refine not_exists_contDiff_hamiltonian_dampedOscillator hγ ⟨H, hH, fun ξ u ↦ ?_⟩
  rw [← hvec ξ, apply_hamiltonianVec]

/-! ### Section 3: Rational Canonical Form Companion Factorization and Recurrence -/

/-- The transpose of `PaperLib.Matrix.companion (2 * r) p` equals the matrix $M_k^t$ in
`main.tex` lines 297–303 with last row $a_j = -p.\mathrm{coeff}\,j$. -/
theorem companion_transpose_eq_paperForm {r : ℕ} (p : ℝ[X]) :
    (PaperLib.Matrix.companion (2 * r) p)ᵀ =
      Matrix.of fun i j : Fin (2 * r) ↦
        if i.1 + 1 < 2 * r then (if j.1 = i.1 + 1 then 1 else 0) else -p.coeff j.1 := by
  ext i j
  rw [Matrix.transpose_apply, PaperLib.Matrix.companion_apply, Matrix.of_apply]

/-- When `p` is even, the last row of `(PaperLib.Matrix.companion (2 * r) p)ᵀ` vanishes at odd
indices, matching $(a_0, 0, a_2, 0, \dots, a_{2r_k - 2}, 0)$ in `main.tex` line 302. -/
theorem companion_transpose_eq_paperForm_of_isEven {r : ℕ} {p : ℝ[X]} (hpEven : p.IsEven) :
    (PaperLib.Matrix.companion (2 * r) p)ᵀ =
      Matrix.of fun i j : Fin (2 * r) ↦
        if i.1 + 1 < 2 * r then (if j.1 = i.1 + 1 then 1 else 0)
        else if Even j.1 then -p.coeff j.1 else 0 := by
  rw [companion_transpose_eq_paperForm]
  ext i j
  simp only [Matrix.of_apply]
  by_cases hlt : i.1 + 1 < 2 * r
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    split_ifs with heven
    · rfl
    · rw [hpEven j.1 (Nat.not_even_iff_odd.mp heven), neg_zero]

/-- Explicit alternating-times-symmetric factorization $M_k = A_k S_k$ of the even-degree even
companion matrix (`main.tex` lines 306–332). -/
theorem evenCompanion_factorization (r : ℕ) (p : ℝ[X]) (hp0 : p.coeff 0 ≠ 0)
    (hpEven : p.IsEven) :
    (Matrix.evenCompanionSkew r p hp0).IsAlternating ∧
      IsUnit (Matrix.evenCompanionSkew r p hp0) ∧
      (Matrix.evenCompanionSymm r p hp0).IsSymm ∧
      Matrix.evenCompanionSkew r p hp0 * Matrix.evenCompanionSymm r p hp0 =
        PaperLib.Matrix.companion (2 * r) p :=
  ⟨Matrix.isAlternating_evenCompanionSkew r p hp0,
    Matrix.isUnit_evenCompanionSkew r p hp0,
    Matrix.isSymm_evenCompanionSymm r p hp0,
    Matrix.evenCompanionSkew_mul_evenCompanionSymm r p hp0 hpEven⟩

private lemma evenCompanionSkew_ge2 {r : ℕ} {p : ℝ[X]} (hp0 : p.coeff 0 ≠ 0)
    {i j : Fin (2 * r)} (hi : 2 ≤ i.1) (hj : 2 ≤ j.1) :
    Matrix.evenCompanionSkew r p hp0 i j =
      if (i.1 - 2 + (j.1 - 2)) % 2 = 1 ∧ i.1 - 2 + (j.1 - 2) ≤ 2 * r - 3 then
        (-1 : ℝ) ^ (i.1 - 2 + 1) *
          (Matrix.evenCompanionPair r p hp0 (r - 2 - (i.1 - 2 + (j.1 - 2) - 1) / 2)).2
      else 0 := by
  rw [Matrix.evenCompanionSkew_apply, ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hi, hj⟩ h)]

private lemma evenCompanionSkew_eq_zero {r : ℕ} {p : ℝ[X]} (hp0 : p.coeff 0 ≠ 0)
    (i j : Fin (2 * r)) (h0 : ¬ (i.1 < 2 ∧ j.1 < 2))
    (h1 : ¬ (2 ≤ i.1 ∧ 2 ≤ j.1 ∧ (i.1 - 2 + (j.1 - 2)) % 2 = 1 ∧
      i.1 - 2 + (j.1 - 2) ≤ 2 * r - 3)) :
    Matrix.evenCompanionSkew r p hp0 i j = 0 := by
  rw [Matrix.evenCompanionSkew_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
  by_cases hge : 2 ≤ i.1 ∧ 2 ≤ j.1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hge h),
      ite_eq_right_iff.mpr (fun h ↦ absurd ⟨hge.1, hge.2, h⟩ h1)]
  · exact ite_eq_right_iff.mpr (fun h ↦ absurd h hge)

private lemma evenCompanionSymm_ge1 {r : ℕ} {p : ℝ[X]} (hp0 : p.coeff 0 ≠ 0)
    {i j : Fin (2 * r)} (hi : 1 ≤ i.1) (hj : 1 ≤ j.1) :
    Matrix.evenCompanionSymm r p hp0 i j =
      if 2 * (r - 1) ≤ i.1 - 1 + (j.1 - 1) ∧ (i.1 - 1 + (j.1 - 1)) % 2 = 0 then
        (-1 : ℝ) ^ (i.1 - 1) *
          (if (i.1 - 1 + (j.1 - 1) - 2 * (r - 1)) / 2 = 0 then
            -(Matrix.evenCompanionPair r p hp0 0).1
          else (Matrix.evenCompanionPair r p hp0 ((i.1 - 1 + (j.1 - 1) - 2 * (r - 1)) / 2)).1)
      else 0 := by
  rw [Matrix.evenCompanionSymm_apply, ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hi, hj⟩ h)]

private lemma evenCompanionSymm_eq_zero {r : ℕ} {p : ℝ[X]} (hp0 : p.coeff 0 ≠ 0)
    (i j : Fin (2 * r)) (h0 : ¬ (i.1 = 0 ∧ j.1 = 0))
    (h1 : ¬ (1 ≤ i.1 ∧ 1 ≤ j.1 ∧ 2 * (r - 1) ≤ i.1 - 1 + (j.1 - 1) ∧
      (i.1 - 1 + (j.1 - 1)) % 2 = 0)) :
    Matrix.evenCompanionSymm r p hp0 i j = 0 := by
  rw [Matrix.evenCompanionSymm_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
  by_cases hge : 1 ≤ i.1 ∧ 1 ≤ j.1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hge h),
      ite_eq_right_iff.mpr (fun h ↦ absurd ⟨hge.1, hge.2, h⟩ h1)]
  · exact ite_eq_right_iff.mpr (fun h ↦ absurd h hge)

/-- First initial equation of `main.tex` line 335: $b_0 = a_0 = -p.\mathrm{coeff}\,0$
(extracted for $r \ge 1$ and even $p$ from `Matrix.evenCompanionSkew_mul_evenCompanionSymm`). -/
theorem evenCompanionPair_b_zero {r : ℕ} (hr : 1 ≤ r) {p : ℝ[X]} (hp0 : p.coeff 0 ≠ 0)
    (hpEven : p.IsEven) : (Matrix.evenCompanionPair r p hp0 0).1 = -p.coeff 0 := by
  have hmul := congrFun (congrFun (Matrix.evenCompanionSkew_mul_evenCompanionSymm r p hp0 hpEven)
    ⟨0, by omega⟩) ⟨2 * r - 1, by omega⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨1, by omega⟩] at hmul
  · have hA : Matrix.evenCompanionSkew r p hp0 ⟨0, by omega⟩ ⟨1, by omega⟩ = -1 := by
      rw [Matrix.evenCompanionSkew_apply]; simp
    have hS : Matrix.evenCompanionSymm r p hp0 ⟨1, by omega⟩ ⟨2 * r - 1, by omega⟩ =
        -(Matrix.evenCompanionPair r p hp0 0).1 := by
      rw [evenCompanionSymm_ge1 hp0 le_rfl (by dsimp; omega)]; dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega :
          (1 - 1 + (2 * r - 1 - 1) - 2 * (r - 1)) / 2 = 0) h)]
      simp
    have hC : PaperLib.Matrix.companion (2 * r) p ⟨0, by omega⟩ ⟨2 * r - 1, by omega⟩ =
        -p.coeff 0 := by
      rw [PaperLib.Matrix.companion_apply]
      exact ite_eq_right_iff.mpr fun h ↦ by dsimp at h; omega
    rw [hA, hS, hC] at hmul; linarith
  · intro k _ hk
    have hk1 : k.1 ≠ 1 := fun h ↦ hk (Fin.ext h)
    have hA0 : Matrix.evenCompanionSkew r p hp0 ⟨0, by omega⟩ k = 0 := by
      rw [Matrix.evenCompanionSkew_apply]; dsimp only
      by_cases hk2 : k.1 < 2
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, hk2⟩ h),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hk1 h.2)),
          ite_eq_right_iff.mpr (fun h ↦ by omega)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
    rw [hA0, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Second initial equation of `main.tex` line 336: $y_0 b_0 = 1$ (for $r \ge 2$ and even $p$). -/
theorem evenCompanionPair_y_zero_mul_b_zero {r : ℕ} (hr : 2 ≤ r) {p : ℝ[X]} (hp0 : p.coeff 0 ≠ 0)
    (hpEven : p.IsEven) :
    (Matrix.evenCompanionPair r p hp0 0).2 * (Matrix.evenCompanionPair r p hp0 0).1 = 1 := by
  have hmul := congrFun (congrFun (Matrix.evenCompanionSkew_mul_evenCompanionSymm r p hp0 hpEven)
    ⟨2 * r - 1, by omega⟩) ⟨2 * r - 2, by omega⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨2, by omega⟩] at hmul
  · have hA : Matrix.evenCompanionSkew r p hp0 ⟨2 * r - 1, by omega⟩ ⟨2, by omega⟩ =
        (Matrix.evenCompanionPair r p hp0 0).2 := by
      rw [evenCompanionSkew_ge2 hp0 (by dsimp; omega) le_rfl]; dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
        show 2 * r - 1 - 2 + 1 = 2 * (r - 1) by omega, (even_two_mul (r - 1)).neg_one_pow, one_mul,
        show r - 2 - (2 * r - 1 - 2 + (2 - 2) - 1) / 2 = 0 by omega]
    have hS : Matrix.evenCompanionSymm r p hp0 ⟨2, by omega⟩ ⟨2 * r - 2, by omega⟩ =
        (Matrix.evenCompanionPair r p hp0 0).1 := by
      rw [evenCompanionSymm_ge1 hp0 (by dsimp; omega) (by dsimp; omega)]; dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega :
          (2 - 1 + (2 * r - 2 - 1) - 2 * (r - 1)) / 2 = 0) h)]
      norm_num
    have hC :
        PaperLib.Matrix.companion (2 * r) p ⟨2 * r - 1, by omega⟩ ⟨2 * r - 2, by omega⟩ = 1 := by
      rw [PaperLib.Matrix.companion_apply]; dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ by omega)]
    rw [hA, hS, hC] at hmul; exact hmul
  · intro k _ hk
    have hk2 : k.1 ≠ 2 := fun h ↦ hk (Fin.ext h)
    rw [evenCompanionSkew_eq_zero hp0 ⟨2 * r - 1, by omega⟩ k (by dsimp; omega) (by dsimp; omega),
      zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- First recurrence equation of `main.tex` line 340:
$b_0 y_m - \sum_{l=1}^m b_l y_{m-l} = 0$ for $1 \le m \le r - 2$. -/
theorem evenCompanionPair_recurrence_y {r m : ℕ} (hm1 : 1 ≤ m) (hmr : m ≤ r - 2)
    {p : ℝ[X]} (hp0 : p.coeff 0 ≠ 0) (hpEven : p.IsEven) :
    (Matrix.evenCompanionPair r p hp0 0).1 * (Matrix.evenCompanionPair r p hp0 m).2 -
      ∑ l ∈ Finset.Icc 1 m,
        (Matrix.evenCompanionPair r p hp0 l).1 * (Matrix.evenCompanionPair r p hp0 (m - l)).2 =
      0 := by
  have hmul := congrFun (congrFun (Matrix.evenCompanionSkew_mul_evenCompanionSymm r p hp0 hpEven)
    ⟨2 * r - 1 - 2 * m, by omega⟩) ⟨2 * r - 2, by omega⟩
  have hC : PaperLib.Matrix.companion (2 * r) p
      ⟨2 * r - 1 - 2 * m, by omega⟩ ⟨2 * r - 2, by omega⟩ = 0 := by
    rw [PaperLib.Matrix.companion_apply]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
  rw [hC, Matrix.mul_apply] at hmul
  have hterm : ∀ k : Fin (2 * r),
      Matrix.evenCompanionSkew r p hp0 ⟨2 * r - 1 - 2 * m, by omega⟩ k *
        Matrix.evenCompanionSymm r p hp0 k ⟨2 * r - 2, by omega⟩ =
      if 2 ≤ k.1 ∧ k.1 % 2 = 0 ∧ (k.1 - 2) / 2 ≤ m then
        if k.1 = 2 then (Matrix.evenCompanionPair r p hp0 0).1 *
            (Matrix.evenCompanionPair r p hp0 m).2
        else -((Matrix.evenCompanionPair r p hp0 ((k.1 - 2) / 2)).1 *
          (Matrix.evenCompanionPair r p hp0 (m - (k.1 - 2) / 2)).2)
      else 0 := fun k ↦ by
    by_cases hk : 2 ≤ k.1 ∧ k.1 % 2 = 0 ∧ (k.1 - 2) / 2 ≤ m
    · have hA : Matrix.evenCompanionSkew r p hp0 ⟨2 * r - 1 - 2 * m, by omega⟩ k =
          (Matrix.evenCompanionPair r p hp0 (m - (k.1 - 2) / 2)).2 := by
        rw [evenCompanionSkew_ge2 hp0 (by dsimp; omega) hk.1]; dsimp only
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
          show 2 * r - 1 - 2 * m - 2 + 1 = 2 * (r - 1 - m) by omega,
          (even_two_mul (r - 1 - m)).neg_one_pow, one_mul,
          show r - 2 - (2 * r - 1 - 2 * m - 2 + (k.1 - 2) - 1) / 2 = m - (k.1 - 2) / 2 by omega]
      have hS : Matrix.evenCompanionSymm r p hp0 k ⟨2 * r - 2, by omega⟩ =
          if k.1 = 2 then (Matrix.evenCompanionPair r p hp0 0).1
          else -(Matrix.evenCompanionPair r p hp0 ((k.1 - 2) / 2)).1 := by
        rw [evenCompanionSymm_ge1 hp0 (by omega) (by dsimp; omega)]; dsimp only
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
          (Nat.odd_iff.mpr (by omega : (k.1 - 1) % 2 = 1)).neg_one_pow,
          show (k.1 - 1 + (2 * r - 2 - 1) - 2 * (r - 1)) / 2 = (k.1 - 2) / 2 by omega]
        by_cases hk2 : k.1 = 2
        · rw [hk2]; simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hk2 h))]; ring
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), hA, hS]
      split_ifs with hk2
      · rw [hk2]; simp [mul_comm]
      · ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
      by_cases hpar : k.1 < 2 ∨ k.1 % 2 = 1
      · rw [evenCompanionSymm_eq_zero hp0 k ⟨2 * r - 2, by omega⟩ (by dsimp; omega)
          (by dsimp; omega), mul_zero]
      · rw [evenCompanionSkew_eq_zero hp0 ⟨2 * r - 1 - 2 * m, by omega⟩ k (by dsimp; omega)
          (by dsimp; omega), zero_mul]
  simp_rw [hterm, ← Finset.sum_filter] at hmul
  have hbij : (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * r) ↦
        2 ≤ k.1 ∧ k.1 % 2 = 0 ∧ (k.1 - 2) / 2 ≤ m),
        if k.1 = 2 then (Matrix.evenCompanionPair r p hp0 0).1 *
            (Matrix.evenCompanionPair r p hp0 m).2
        else -((Matrix.evenCompanionPair r p hp0 ((k.1 - 2) / 2)).1 *
          (Matrix.evenCompanionPair r p hp0 (m - (k.1 - 2) / 2)).2)) =
      ∑ l ∈ Finset.range (m + 1),
        if l = 0 then (Matrix.evenCompanionPair r p hp0 0).1 *
            (Matrix.evenCompanionPair r p hp0 m).2
        else -((Matrix.evenCompanionPair r p hp0 l).1 *
          (Matrix.evenCompanionPair r p hp0 (m - l)).2) := by
    refine Finset.sum_nbij (fun k : Fin (2 * r) ↦ (k.1 - 2) / 2)
      (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have := (Finset.mem_filter.mp hk₁).2; have := (Finset.mem_filter.mp hk₂).2
        dsimp only at heq; exact Fin.ext (by omega))
      (fun l hl ↦ by
        have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        exact ⟨⟨2 * l + 2, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
      fun k hk ↦ by
        have := (Finset.mem_filter.mp hk).2
        by_cases hk2 : k.1 = 2
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk2)),
            ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (k.1 - 2) / 2 = 0) h)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk2 h)),
            ite_eq_right_iff.mpr (fun h ↦ by omega)]
  rw [hbij, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m),
    show Finset.Ico 1 (m + 1) = Finset.Icc 1 m from Finset.Ico_succ_right_eq_Icc 1 m] at hmul
  simp only [↓reduceIte] at hmul
  rw [← hmul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun l hl ↦
    (ite_eq_right_iff.mpr fun h ↦ False.elim (Nat.ne_of_gt (Finset.mem_Icc.mp hl).1 h)).symm

/-- Repaired second recurrence equation of `main.tex` line 341:
$\sum_{l=1}^m b_l y_{m-l} = -(-p.\mathrm{coeff}(2r - 2m)) = p.\mathrm{coeff}(2r - 2m)$ for
$1 \le m \le r - 1$ (correcting the printed index $-a_{2r_k - 2 - 2m}$ to $-a_{2r_k - 2m}$). -/
theorem evenCompanionPair_recurrence_coeff {r m : ℕ} (hm1 : 1 ≤ m) (hmr : m ≤ r - 1)
    {p : ℝ[X]} (hp0 : p.coeff 0 ≠ 0) (hpEven : p.IsEven) :
    (∑ l ∈ Finset.Icc 1 m,
        (Matrix.evenCompanionPair r p hp0 l).1 * (Matrix.evenCompanionPair r p hp0 (m - l)).2) =
      -(-p.coeff (2 * r - 2 * m)) := by
  have hmul := congrFun (congrFun (Matrix.evenCompanionSkew_mul_evenCompanionSymm r p hp0 hpEven)
    ⟨2 * r - 2 * m, by omega⟩) ⟨2 * r - 1, by omega⟩
  have hC : PaperLib.Matrix.companion (2 * r) p ⟨2 * r - 2 * m, by omega⟩ ⟨2 * r - 1, by omega⟩ =
      -p.coeff (2 * r - 2 * m) := by
    rw [PaperLib.Matrix.companion_apply]; dsimp only; exact ite_eq_right_iff.mpr fun h ↦ by omega
  rw [hC, Matrix.mul_apply] at hmul
  have hterm : ∀ k : Fin (2 * r),
      Matrix.evenCompanionSkew r p hp0 ⟨2 * r - 2 * m, by omega⟩ k *
        Matrix.evenCompanionSymm r p hp0 k ⟨2 * r - 1, by omega⟩ =
      if 3 ≤ k.1 ∧ k.1 % 2 = 1 ∧ (k.1 - 1) / 2 ≤ m then
        -((Matrix.evenCompanionPair r p hp0 ((k.1 - 1) / 2)).1 *
          (Matrix.evenCompanionPair r p hp0 (m - (k.1 - 1) / 2)).2)
      else 0 := fun k ↦ by
    by_cases hk : 3 ≤ k.1 ∧ k.1 % 2 = 1 ∧ (k.1 - 1) / 2 ≤ m
    · have hA : Matrix.evenCompanionSkew r p hp0 ⟨2 * r - 2 * m, by omega⟩ k =
          -(Matrix.evenCompanionPair r p hp0 (m - (k.1 - 1) / 2)).2 := by
        rw [evenCompanionSkew_ge2 hp0 (by dsimp; omega) (by omega)]; dsimp only
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
          (Nat.odd_iff.mpr (by omega : (2 * r - 2 * m - 2 + 1) % 2 = 1)).neg_one_pow,
          show r - 2 - (2 * r - 2 * m - 2 + (k.1 - 2) - 1) / 2 = m - (k.1 - 1) / 2 by omega]
        ring
      have hS : Matrix.evenCompanionSymm r p hp0 k ⟨2 * r - 1, by omega⟩ =
          (Matrix.evenCompanionPair r p hp0 ((k.1 - 1) / 2)).1 := by
        rw [evenCompanionSymm_ge1 hp0 (by omega) (by dsimp; omega)]; dsimp only
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
          (Nat.even_iff.mpr (by omega : (k.1 - 1) % 2 = 0)).neg_one_pow, one_mul,
          show (k.1 - 1 + (2 * r - 1 - 1) - 2 * (r - 1)) / 2 = (k.1 - 1) / 2 by omega,
          ite_eq_right_iff.mpr (fun h ↦ by omega)]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), hA, hS]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
      by_cases hpar : k.1 = 0 ∨ k.1 % 2 = 0
      · rw [evenCompanionSymm_eq_zero hp0 k ⟨2 * r - 1, by omega⟩ (by dsimp; omega)
          (by dsimp; omega), mul_zero]
      · rw [evenCompanionSkew_eq_zero hp0 ⟨2 * r - 2 * m, by omega⟩ k (by dsimp; omega)
          (by dsimp; omega), zero_mul]
  simp_rw [hterm, ← Finset.sum_filter] at hmul
  have hbij : (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * r) ↦
        3 ≤ k.1 ∧ k.1 % 2 = 1 ∧ (k.1 - 1) / 2 ≤ m),
        -((Matrix.evenCompanionPair r p hp0 ((k.1 - 1) / 2)).1 *
          (Matrix.evenCompanionPair r p hp0 (m - (k.1 - 1) / 2)).2)) =
      -(∑ l ∈ Finset.Icc 1 m,
        (Matrix.evenCompanionPair r p hp0 l).1 * (Matrix.evenCompanionPair r p hp0 (m - l)).2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun k : Fin (2 * r) ↦ (k.1 - 1) / 2)
      (fun k hk ↦ Finset.mem_Icc.mpr (by have := (Finset.mem_filter.mp hk).2; omega))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have := (Finset.mem_filter.mp hk₁).2; have := (Finset.mem_filter.mp hk₂).2
        dsimp only at heq; exact Fin.ext (by omega))
      (fun l hl ↦ by
        rcases Finset.mem_Icc.mp hl with ⟨hl1, hlm⟩
        exact ⟨⟨2 * l + 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
      fun k _ ↦ rfl
  rw [hbij] at hmul; linarith

/-- Explicit counterexample to the shifted-index typo $-a_{2r_k - 2 - 2m}$ in `main.tex` line 341:
for $r = 2$, $m = 1$, and $p(X) = X^4 + X^2 + 2$ ($a_0 = -2, a_2 = -1$), the true recurrence gives
$b_1 y_0 = -a_2 = 1 \neq 2 = -a_0 = -a_{2 \cdot 2 - 2 - 2 \cdot 1}$. -/
theorem rcfRecurrence_typo_counterexample :
    let p : ℝ[X] := Polynomial.X ^ 4 + Polynomial.X ^ 2 + 2
    have hp0 : p.coeff 0 ≠ 0 := by simp [p]
    (Matrix.evenCompanionPair 2 p hp0 1).1 * (Matrix.evenCompanionPair 2 p hp0 0).2 =
        -(-p.coeff (2 * 2 - 2 * 1)) ∧
      (Matrix.evenCompanionPair 2 p hp0 1).1 * (Matrix.evenCompanionPair 2 p hp0 0).2 ≠
        -(-p.coeff (2 * 2 - 2 - 2 * 1)) := by
  dsimp only
  let p : ℝ[X] := Polynomial.X ^ 4 + Polynomial.X ^ 2 + 2
  have hp0 : p.coeff 0 ≠ 0 := by simp [p]
  have hpEven : p.IsEven := ((Polynomial.isEven_X_pow_of_even (by decide : Even 4)).add
    (Polynomial.isEven_X_pow_of_even even_two)).add (Polynomial.isEven_C 2)
  have hrec := evenCompanionPair_recurrence_coeff (r := 2) (m := 1) le_rfl (by decide) hp0 hpEven
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self] at hrec
  refine ⟨hrec, ?_⟩
  rw [hrec]
  have hc2 : p.coeff (2 * 2 - 2 * 1) = 1 := by simp [p, Polynomial.coeff_X_pow]
  have hc0 : p.coeff (2 * 2 - 2 - 2 * 1) = 2 := by simp [p, Polynomial.coeff_X_pow]
  rw [hc2, hc0]; norm_num

end Papers.arxiv_2406_10925
