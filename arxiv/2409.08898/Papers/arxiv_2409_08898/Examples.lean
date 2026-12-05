module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Appelo, Yingda Cheng, "Kraus is
   King: High-order Completely Positive and Trace Preserving (CPTP) Low Rank Method for the
   Lindblad Master Equation", arXiv:2409.08898, https://arxiv.org/abs/2409.08898. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08898.IFScheme
public import Papers.arxiv_2409_08898.TruncatedSVDCP
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Numerical Benchmark Models: Riesch–Jirauschek Oscillator and Jaynes–Cummings Cavity QED

Formalizes the concrete quantum mechanical models and complete-positivity benchmarks from the
*Numerical Examples* section of `arXiv:2409.08898`:

1. **Riesch–Jirauschek Harmonic Oscillator with Decoherence**:
   - The $m \times m$ bosonic lowering (annihilation) matrix $a_{l, l+1} = \sqrt{l}$
     (`loweringMatrix`) and the number-operator identity $a^\dagger a = \mathrm{diag}(0, 1, \ldots,
     m-1)$ (`loweringMatrix_conjTranspose_mul_self`).
   - The 6-level decoherence jump operators $L_1 = \frac{1}{\sqrt{2}} 10^5 a$ and
     $L_2 = 10^5 a^\dagger a$, finite Kraus closure of $\mathcal{L}_{L_1} + \mathcal{L}_{L_2}$,
     complete positivity of the 4-stage IF-RK4 superoperator (`rieschIF4_isCompletelyPositive`),
     and density-matrix preservation under trace normalization (`rieschIF4CPTP_isDensityMatrix`).
   - An explicit $2 \times 2$ amplitude-damping positivity-failure witness
     (`exists_explicitEuler_not_posSemidef`) showing that forward Euler loses positive
     semidefiniteness for every $\Delta t > 1$ from the pure excited state
     $\rho_0 = |1\rangle\langle 1|$, whereas IF-RK4 remains positive semidefinite for all
     $\Delta t \ge 0$.

2. **Jaynes–Cummings Cavity QED Model**:
   - Composite qubit-cavity operators $b = I_2 \otimes \hat{b}$, $\sigma^+$, and $\sigma^-$ on
     $\mathbb{C}^2 \otimes \mathbb{C}^m$, the adjoint relations $(\sigma^+)^\dagger = \sigma^-$ and
     $(\sigma^-)^\dagger = \sigma^+$, the Hermitian Jaynes–Cummings interaction Hamiltonian
     $H = \lambda(b\sigma^+ + b^\dagger\sigma^-)$, and the cavity damping jump operator
     $L = \sqrt{\kappa} b$.
   - The coherent-cavity / excited-qubit initial state $\rho = V V^\dagger$ with
     $V = \binom{0}{1} \otimes \frac{\mathbf{v}}{\|\mathbf{v}\|}$, proof that $\|\mathbf{v}\| > 0$,
     $\rho$ is a rank-$1$ density matrix, the revival time $t_r = 2\pi|v|/\lambda$, and complete
     positivity of IF-RK4 for all $\Delta t \ge 0$.

## Main declarations

- `Papers.arxiv_2409_08898.loweringMatrix`,
  `Papers.arxiv_2409_08898.loweringMatrix_conjTranspose_mul_self`: $m \times m$ annihilation
  matrix and number-operator identity $a^\dagger a = \mathrm{diag}(0, \ldots, m-1)$.
- `Papers.arxiv_2409_08898.rieschJumpOp₁`, `Papers.arxiv_2409_08898.rieschJumpOp₂`,
  `Papers.arxiv_2409_08898.rieschJumpSuperop`,
  `Papers.arxiv_2409_08898.rieschJumpSuperop_isFiniteNonnegKraus`,
  `Papers.arxiv_2409_08898.rieschIF4_isCompletelyPositive`,
  `Papers.arxiv_2409_08898.rieschIF4CPTP_isDensityMatrix`: Riesch–Jirauschek 6-level decoherence
  operators and IF-RK4 complete positivity / CPTP density-matrix preservation.
- `Papers.arxiv_2409_08898.exists_explicitEuler_not_posSemidef`: positivity failure of explicit
  Euler for $\Delta t > 1$ contrasted with unconditional positivity preservation of IF-RK4.
- `Papers.arxiv_2409_08898.cavityLowering`, `Papers.arxiv_2409_08898.qubitSigmaPlus`,
  `Papers.arxiv_2409_08898.qubitSigmaMinus`,
  `Papers.arxiv_2409_08898.jaynesCummingsHamiltonian`,
  `Papers.arxiv_2409_08898.jaynesCummingsHamiltonian_isHermitian`,
  `Papers.arxiv_2409_08898.jaynesCummingsJumpOp`: Jaynes–Cummings Hamiltonian and Lindblad
  damping operator on `Fin 2 × Fin m`.
- `Papers.arxiv_2409_08898.coherentCavityVec`, `Papers.arxiv_2409_08898.coherentCavityNorm`,
  `Papers.arxiv_2409_08898.coherentCavityNorm_pos`,
  `Papers.arxiv_2409_08898.jaynesCummingsInitFactor`,
  `Papers.arxiv_2409_08898.jaynesCummingsInitDensity`,
  `Papers.arxiv_2409_08898.jaynesCummingsInitDensity_isDensityMatrix`,
  `Papers.arxiv_2409_08898.jaynesCummingsInitDensity_rank`,
  `Papers.arxiv_2409_08898.revivalTime`,
  `Papers.arxiv_2409_08898.jaynesCummingsIF4_isCompletelyPositive`: coherent initial state,
  unit-trace rank-1 density matrix properties, revival time, and IF-RK4 complete positivity.

## Source correspondence

Compiled source `numerical_examples.tex` (`arXiv:2409.08898`):
- Subsection *Confirmation of CPTP* (lines 7–25): `loweringMatrix`,
  `loweringMatrix_conjTranspose_mul_self`, `rieschJumpOp₁`, `rieschJumpOp₂`, `rieschJumpSuperop`,
  `rieschJumpSuperop_isFiniteNonnegKraus`, `rieschIF4_isCompletelyPositive`,
  `rieschIF4CPTP_isDensityMatrix`, and `exists_explicitEuler_not_posSemidef`.
- Subsection *Oscillation Revival in the Jaynes-Cumming Model* (lines 28–112): `cavityLowering`,
  `qubitSigmaPlus`, `qubitSigmaMinus`, `qubitSigmaPlus_conjTranspose`,
  `qubitSigmaMinus_conjTranspose`, `jaynesCummingsHamiltonian`,
  `jaynesCummingsHamiltonian_isHermitian`, `jaynesCummingsJumpOp`, `coherentCavityVec`,
  `coherentCavityNorm`, `coherentCavityNorm_pos`, `jaynesCummingsInitFactor`,
  `jaynesCummingsInitDensity`, `jaynesCummingsInitDensity_isDensityMatrix`,
  `jaynesCummingsInitDensity_rank`, `revivalTime`, and `jaynesCummingsIF4_isCompletelyPositive`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2409_08898

section LoweringMatrix

/-- The $m \times m$ bosonic lowering (annihilation) matrix $a$ with superdiagonal entries
$a_{l, l+1} = \sqrt{l + 1}$ in $0$-based indexing ($a_{l, l+1} = \sqrt{l}$ for $l = 1, \ldots,
m - 1$ in $1$-based indexing). -/
def loweringMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j : Fin m ↦ if i.1 + 1 = j.1 then (Real.sqrt (i.1 + 1) : ℂ) else 0

@[simp, grind =]
theorem loweringMatrix_apply (m : ℕ) (i j : Fin m) :
    loweringMatrix m i j = if i.1 + 1 = j.1 then (Real.sqrt (i.1 + 1) : ℂ) else 0 := by
  unfold loweringMatrix
  rfl

private theorem loweringMatrix_conjTranspose_apply (m : ℕ) (i j : Fin m) :
    (loweringMatrix m)ᴴ i j = if j.1 + 1 = i.1 then (Real.sqrt (j.1 + 1) : ℂ) else 0 := by
  rw [Matrix.conjTranspose_apply, loweringMatrix_apply]
  split_ifs <;> simp

/-- Number-operator identity $a^\dagger a = \mathrm{diag}(0, 1, \ldots, m - 1)$ for the
$m \times m$ lowering matrix. -/
theorem loweringMatrix_conjTranspose_mul_self (m : ℕ) :
    (loweringMatrix m)ᴴ * loweringMatrix m = Matrix.diagonal (fun i : Fin m ↦ (i.1 : ℂ)) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp_rw [loweringMatrix_conjTranspose_apply, loweringMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    cases hi : i.1 with
    | zero =>
      simp
    | succ l =>
      have hl : l < m := by omega
      let k₀ : Fin m := ⟨l, hl⟩
      rw [Finset.sum_eq_single k₀]
      · have hcond : k₀.1 + 1 = l + 1 := rfl
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
          ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
          Nat.cast_succ, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
      · intro k _ hkne
        have hnot : ¬ (k.1 + 1 = l + 1) := by
          intro h
          exact hkne (Fin.ext (by simp [k₀]; omega))
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_mul]
      · intro hk
        exact absurd (Finset.mem_univ k₀) hk
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    by_cases hki : k.1 + 1 = i.1
    · have hkj : ¬ (k.1 + 1 = j.1) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkj), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hki), zero_mul]

end LoweringMatrix

section RieschJirauschek

/-- First decoherence Lindblad operator $L_1 = \frac{1}{\sqrt{2}} 10^5 a$ on $\mathbb{C}^6$
from the Riesch–Jirauschek benchmark. -/
def rieschJumpOp₁ : Matrix (Fin 6) (Fin 6) ℂ :=
  ((1 / Real.sqrt 2 * (10 : ℝ) ^ 5 : ℝ) : ℂ) • loweringMatrix 6

theorem rieschJumpOp₁_def :
    rieschJumpOp₁ = ((1 / Real.sqrt 2 * (10 : ℝ) ^ 5 : ℝ) : ℂ) • loweringMatrix 6 := by
  unfold rieschJumpOp₁
  rfl

/-- Second decoherence Lindblad operator $L_2 = 10^5 a^\dagger a$ on $\mathbb{C}^6$
from the Riesch–Jirauschek benchmark. -/
def rieschJumpOp₂ : Matrix (Fin 6) (Fin 6) ℂ :=
  (((10 : ℝ) ^ 5 : ℝ) : ℂ) • ((loweringMatrix 6)ᴴ * loweringMatrix 6)

theorem rieschJumpOp₂_def :
    rieschJumpOp₂ = (((10 : ℝ) ^ 5 : ℝ) : ℂ) • ((loweringMatrix 6)ᴴ * loweringMatrix 6) := by
  unfold rieschJumpOp₂
  rfl

/-- Total jump superoperator $\mathcal{L}_{L_1} + \mathcal{L}_{L_2}$ for the two-channel
Riesch–Jirauschek decoherence model. -/
def rieschJumpSuperop : Module.End ℂ (Matrix (Fin 6) (Fin 6) ℂ) :=
  jumpSuperop rieschJumpOp₁ + jumpSuperop rieschJumpOp₂

theorem rieschJumpSuperop_def :
    rieschJumpSuperop = jumpSuperop rieschJumpOp₁ + jumpSuperop rieschJumpOp₂ := by
  unfold rieschJumpSuperop
  rfl

@[simp, grind =]
theorem rieschJumpSuperop_apply (ρ : Matrix (Fin 6) (Fin 6) ℂ) :
    rieschJumpSuperop ρ = jumpSuperop rieschJumpOp₁ ρ + jumpSuperop rieschJumpOp₂ ρ := by
  unfold rieschJumpSuperop
  rfl

/-- The two-channel Riesch–Jirauschek jump superoperator admits a two-operator finite Kraus
representation with Kraus operators `![rieschJumpOp₁, rieschJumpOp₂]`. -/
theorem rieschJumpSuperop_isFiniteNonnegKraus :
    IsFiniteNonnegKraus rieschJumpSuperop := by
  have heq : rieschJumpSuperop = krausMap ![rieschJumpOp₁, rieschJumpOp₂] := by
    refine LinearMap.ext fun ρ ↦ ?_
    simp [rieschJumpSuperop_apply, Fin.sum_univ_two]
  rw [heq]
  exact IsFiniteNonnegKraus.of_krausMap ![rieschJumpOp₁, rieschJumpOp₂]

/-- Complete positivity of the 4-stage IF-RK4 superoperator for the Riesch–Jirauschek
decoherence model for any flow propagator $U$ and timestep $\Delta t \ge 0$. -/
theorem rieschIF4_isCompletelyPositive (U : ℝ → Matrix (Fin 6) (Fin 6) ℂ)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    Matrix.IsCompletelyPositive (ifRKSuperop U rieschJumpSuperop rk4Tableau Δt) :=
  ifRK4_isCompletelyPositive U rieschJumpSuperop_isFiniteNonnegKraus hΔt

/-- Complete positivity of the IF-RK4 scheme with exact exponential flow for the
Riesch–Jirauschek decoherence model. -/
theorem rieschIF4_exactFlow_isCompletelyPositive (J : Matrix (Fin 6) (Fin 6) ℂ)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    Matrix.IsCompletelyPositive (ifRKSuperop (exactFlow J) rieschJumpSuperop rk4Tableau Δt) :=
  rieschIF4_isCompletelyPositive (exactFlow J) hΔt

/-- Complete positivity of the IF-RK4 scheme with 6th-order Taylor flow approximation for the
Riesch–Jirauschek decoherence model. -/
theorem rieschIF4_taylor6_isCompletelyPositive (J : Matrix (Fin 6) (Fin 6) ℂ)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    Matrix.IsCompletelyPositive
      (ifRKSuperop (taylorFlow J 6) rieschJumpSuperop rk4Tableau Δt) :=
  rieschIF4_isCompletelyPositive (taylorFlow J 6) hΔt

/-- Density-matrix preservation of the trace-normalized IF-RK4 step for the Riesch–Jirauschek
decoherence model whenever $\rho_0 \succeq 0$, $\Delta t \ge 0$, and the unnormalized output
has strictly positive real trace. -/
theorem rieschIF4CPTP_isDensityMatrix (U : ℝ → Matrix (Fin 6) (Fin 6) ℂ)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {ρ₀ : Matrix (Fin 6) (Fin 6) ℂ} (hρ₀ : ρ₀.PosSemidef)
    (htr : 0 < (ifRKStep U rieschJumpSuperop rk4Tableau Δt ρ₀).trace.re) :
    (ifRKCPTPStep U rieschJumpSuperop rk4Tableau Δt ρ₀).IsDensityMatrix :=
  ifRKCPTPStep_isDensityMatrix U rieschJumpSuperop_isFiniteNonnegKraus
    rk4Tableau_isNonneg hΔt hρ₀ htr

private theorem single_excited_isDensityMatrix :
    (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ)).IsDensityMatrix := by
  let v : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  have hfac : Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) = v * vᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [v, Matrix.mul_apply]
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨hfac ▸ Matrix.posSemidef_self_mul_conjTranspose v, ?_⟩
  simp [Matrix.trace]

private theorem gkls_amplitudeDamping_excited_apply_one_one :
    Matrix.gklsGenerator (0 : Matrix (Fin 2) (Fin 2) ℂ)
      (fun _ : Unit ↦ loweringMatrix 2)
      (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ)) 1 1 = -1 := by
  rw [Matrix.gklsGenerator_apply, Fintype.sum_unique]
  simp only [zero_mul, mul_zero, sub_self, smul_zero, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    loweringMatrix_conjTranspose_apply, loweringMatrix_apply, Matrix.single_apply, smul_eq_mul]
  norm_num

/-- **Positivity failure of explicit Euler vs. unconditional positivity of IF-RK4**:
On the two-level amplitude-damping system ($H = 0$, $L = \mathrm{loweringMatrix}\,2$) initialized
in the pure excited density matrix $\rho_0 = |1\rangle\langle 1|$, the forward-Euler step
$\rho_0 + \Delta t \, \mathcal{L}_{0, L}(\rho_0)$ fails to be positive semidefinite for every
$\Delta t > 1$ (its $(1, 1)$ population becomes $1 - \Delta t < 0$), whereas the 4-stage IF-RK4
step remains positive semidefinite for every $\Delta t \ge 0$. -/
theorem exists_explicitEuler_not_posSemidef :
    ∃ (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ),
      ρ₀.IsDensityMatrix ∧
      (∀ {Δt : ℝ}, 1 < Δt →
        ¬ (ρ₀ + (Δt : ℂ) •
            Matrix.gklsGenerator 0 (fun _ : Unit ↦ loweringMatrix 2) ρ₀).PosSemidef) ∧
      (∀ {Δt : ℝ}, 0 ≤ Δt →
        (ifRKStep (exactFlow (effectiveGenerator 0 (loweringMatrix 2)))
          (jumpSuperop (loweringMatrix 2)) rk4Tableau Δt ρ₀).PosSemidef) := by
  refine ⟨Matrix.single 1 1 1, single_excited_isDensityMatrix, ?_, ?_⟩
  · intro Δt hΔt hpsd
    have hdiag :
        0 ≤ star (Pi.single (1 : Fin 2) (1 : ℂ)) ⬝ᵥ
          ((Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) +
              (Δt : ℂ) • Matrix.gklsGenerator 0 (fun _ : Unit ↦ loweringMatrix 2)
                (Matrix.single 1 1 1)) *ᵥ Pi.single 1 1) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (Pi.single 1 1)
    have hentry :
        star (Pi.single (1 : Fin 2) (1 : ℂ)) ⬝ᵥ
          ((Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) +
              (Δt : ℂ) • Matrix.gklsGenerator 0 (fun _ : Unit ↦ loweringMatrix 2)
                (Matrix.single 1 1 1)) *ᵥ Pi.single 1 1) =
        ((1 - Δt : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
        Matrix.single_apply, smul_eq_mul, Pi.single_apply,
        gkls_amplitudeDamping_excited_apply_one_one, sub_eq_add_neg, Complex.ofReal_add,
        Complex.ofReal_one, Complex.ofReal_neg]
      norm_num
    rw [hentry, Complex.zero_le_real] at hdiag
    linarith
  · intro Δt hΔt
    exact ifRKStep_posSemidef
      (exactFlow (effectiveGenerator 0 (loweringMatrix 2)))
      (isFiniteNonnegKraus_jumpSuperop (loweringMatrix 2))
      rk4Tableau_isNonneg hΔt single_excited_isDensityMatrix.posSemidef

end RieschJirauschek

section JaynesCummings

/-- Cavity lowering operator $b = I_{2 \times 2} \otimes \hat{b}$ on the composite qubit-cavity
Hilbert space $\mathbb{C}^2 \otimes \mathbb{C}^m$. -/
def cavityLowering (m : ℕ) : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (loweringMatrix m)

theorem cavityLowering_def (m : ℕ) :
    cavityLowering m =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (loweringMatrix m) := by
  unfold cavityLowering
  rfl

@[simp, grind =]
theorem cavityLowering_apply (m : ℕ) (p q : Fin 2 × Fin m) :
    cavityLowering m p q =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) p.1 q.1 * loweringMatrix m p.2 q.2 := by
  unfold cavityLowering
  rfl

/-- Qubit raising operator $\sigma^+ = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix} \otimes
I_{m \times m}$ on $\mathbb{C}^2 \otimes \mathbb{C}^m$. -/
def qubitSigmaPlus (m : ℕ) : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ :=
  Matrix.kroneckerMap (· * ·) (Matrix.single 1 0 (1 : ℂ)) (1 : Matrix (Fin m) (Fin m) ℂ)

theorem qubitSigmaPlus_def (m : ℕ) :
    qubitSigmaPlus m =
      Matrix.kroneckerMap (· * ·) (Matrix.single 1 0 (1 : ℂ)) (1 : Matrix (Fin m) (Fin m) ℂ) := by
  unfold qubitSigmaPlus
  rfl

@[simp, grind =]
theorem qubitSigmaPlus_apply (m : ℕ) (p q : Fin 2 × Fin m) :
    qubitSigmaPlus m p q =
      Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ) p.1 q.1 *
        (1 : Matrix (Fin m) (Fin m) ℂ) p.2 q.2 := by
  unfold qubitSigmaPlus
  rfl

/-- Qubit lowering operator $\sigma^- = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix} \otimes
I_{m \times m}$ on $\mathbb{C}^2 \otimes \mathbb{C}^m$. -/
def qubitSigmaMinus (m : ℕ) : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ :=
  Matrix.kroneckerMap (· * ·) (Matrix.single 0 1 (1 : ℂ)) (1 : Matrix (Fin m) (Fin m) ℂ)

theorem qubitSigmaMinus_def (m : ℕ) :
    qubitSigmaMinus m =
      Matrix.kroneckerMap (· * ·) (Matrix.single 0 1 (1 : ℂ)) (1 : Matrix (Fin m) (Fin m) ℂ) := by
  unfold qubitSigmaMinus
  rfl

@[simp, grind =]
theorem qubitSigmaMinus_apply (m : ℕ) (p q : Fin 2 × Fin m) :
    qubitSigmaMinus m p q =
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) p.1 q.1 *
        (1 : Matrix (Fin m) (Fin m) ℂ) p.2 q.2 := by
  unfold qubitSigmaMinus
  rfl

private theorem kroneckerMap_mul_conjTranspose {l₁ m₁ l₂ m₂ : Type*}
    (A : Matrix l₁ m₁ ℂ) (B : Matrix l₂ m₂ ℂ) :
    (Matrix.kroneckerMap (· * ·) A B)ᴴ = Matrix.kroneckerMap (· * ·) Aᴴ Bᴴ := by
  ext p q
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul, mul_comm]

/-- Adjoint identity $(\sigma^+)^\dagger = \sigma^-$. -/
theorem qubitSigmaPlus_conjTranspose (m : ℕ) :
    (qubitSigmaPlus m)ᴴ = qubitSigmaMinus m := by
  rw [qubitSigmaPlus_def, kroneckerMap_mul_conjTranspose, qubitSigmaMinus_def]
  congr 1
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · exact Matrix.conjTranspose_one

/-- Adjoint identity $(\sigma^-)^\dagger = \sigma^+$. -/
theorem qubitSigmaMinus_conjTranspose (m : ℕ) :
    (qubitSigmaMinus m)ᴴ = qubitSigmaPlus m := by
  rw [← qubitSigmaPlus_conjTranspose, Matrix.conjTranspose_conjTranspose]

private theorem kronecker_one_left_comm_one_right {p q : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (A : Matrix p p ℂ) (B : Matrix q q ℂ) :
    Matrix.kroneckerMap (· * ·) (1 : Matrix p p ℂ) B *
      Matrix.kroneckerMap (· * ·) A (1 : Matrix q q ℂ) =
    Matrix.kroneckerMap (· * ·) A (1 : Matrix q q ℂ) *
      Matrix.kroneckerMap (· * ·) (1 : Matrix p p ℂ) B := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_eq_single x.1]
  · rw [Finset.sum_eq_single y.2]
    · have hR :
          (∑ a : p, ∑ b : q,
            (A x.1 a * (if x.2 = b then (1 : ℂ) else 0)) *
              ((if a = y.1 then (1 : ℂ) else 0) * B b y.2)) =
          A x.1 y.1 * B x.2 y.2 := by
        rw [Finset.sum_eq_single y.1]
        · rw [Finset.sum_eq_single x.2]
          · simp
          · intro b _ hb
            simp [Ne.symm hb]
          · intro hx2
            exact absurd (Finset.mem_univ x.2) hx2
        · intro a _ ha
          simp [ha]
        · intro hy1
          exact absurd (Finset.mem_univ y.1) hy1
      rw [hR]
      simp [mul_comm]
    · intro b _ hb
      simp [hb]
    · intro hy2
      exact absurd (Finset.mem_univ y.2) hy2
  · intro a _ ha
    simp [Ne.symm ha]
  · intro hx1
    exact absurd (Finset.mem_univ x.1) hx1

/-- Jaynes–Cummings interaction Hamiltonian $H = \lambda (b \sigma^+ + b^\dagger \sigma^-)$
under the rotating-wave transformation at exact resonance. -/
def jaynesCummingsHamiltonian (m : ℕ) (lam : ℝ) :
    Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ :=
  (lam : ℂ) • (cavityLowering m * qubitSigmaPlus m + (cavityLowering m)ᴴ * qubitSigmaMinus m)

theorem jaynesCummingsHamiltonian_def (m : ℕ) (lam : ℝ) :
    jaynesCummingsHamiltonian m lam =
      (lam : ℂ) •
        (cavityLowering m * qubitSigmaPlus m + (cavityLowering m)ᴴ * qubitSigmaMinus m) := by
  unfold jaynesCummingsHamiltonian
  rfl

@[simp, grind =]
theorem jaynesCummingsHamiltonian_apply (m : ℕ) (lam : ℝ) (p q : Fin 2 × Fin m) :
    jaynesCummingsHamiltonian m lam p q =
      (lam : ℂ) *
        ((cavityLowering m * qubitSigmaPlus m +
            (cavityLowering m)ᴴ * qubitSigmaMinus m) p q) := by
  unfold jaynesCummingsHamiltonian
  rfl

/-- The Jaynes–Cummings interaction Hamiltonian $H = \lambda(b\sigma^+ + b^\dagger\sigma^-)$ is
Hermitian for every real coupling $\lambda \in \mathbb{R}$. -/
theorem jaynesCummingsHamiltonian_isHermitian (m : ℕ) (lam : ℝ) :
    (jaynesCummingsHamiltonian m lam).IsHermitian := by
  have hcomm1 : cavityLowering m * qubitSigmaPlus m = qubitSigmaPlus m * cavityLowering m :=
    kronecker_one_left_comm_one_right _ _
  have hcomm2 :
      (cavityLowering m)ᴴ * qubitSigmaMinus m = qubitSigmaMinus m * (cavityLowering m)ᴴ := by
    rw [cavityLowering_def, kroneckerMap_mul_conjTranspose, Matrix.conjTranspose_one]
    exact kronecker_one_left_comm_one_right _ _
  rw [Matrix.IsHermitian, jaynesCummingsHamiltonian_def, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, qubitSigmaPlus_conjTranspose,
    qubitSigmaMinus_conjTranspose, Complex.star_def, Complex.conj_ofReal, hcomm1, hcomm2,
    add_comm]

/-- Cavity photon-loss Lindblad jump operator $L = \sqrt{\kappa} b$ for the damped
Jaynes–Cummings model. -/
def jaynesCummingsJumpOp (m : ℕ) (κ : ℝ) : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ :=
  (Real.sqrt κ : ℂ) • cavityLowering m

theorem jaynesCummingsJumpOp_def (m : ℕ) (κ : ℝ) :
    jaynesCummingsJumpOp m κ = (Real.sqrt κ : ℂ) • cavityLowering m := by
  unfold jaynesCummingsJumpOp
  rfl

@[simp, grind =]
theorem jaynesCummingsJumpOp_apply (m : ℕ) (κ : ℝ) (p q : Fin 2 × Fin m) :
    jaynesCummingsJumpOp m κ p q = (Real.sqrt κ : ℂ) * cavityLowering m p q := by
  unfold jaynesCummingsJumpOp
  rfl

/-- Unnormalized truncated coherent-state vector $\mathbf{v} = \sum_{n=0}^{m-1}
\frac{|v|^n}{\sqrt{n!}} \mathbf{e}_n \in \mathbb{C}^m$. -/
def coherentCavityVec (m : ℕ) (v : ℝ) : Fin m → ℂ :=
  fun n ↦ ((|v| ^ n.1 / Real.sqrt (n.1.factorial : ℝ) : ℝ) : ℂ)

theorem coherentCavityVec_def (m : ℕ) (v : ℝ) :
    coherentCavityVec m v = fun n ↦ ((|v| ^ n.1 / Real.sqrt (n.1.factorial : ℝ) : ℝ) : ℂ) := by
  unfold coherentCavityVec
  rfl

@[simp, grind =]
theorem coherentCavityVec_apply (m : ℕ) (v : ℝ) (n : Fin m) :
    coherentCavityVec m v n = ((|v| ^ n.1 / Real.sqrt (n.1.factorial : ℝ) : ℝ) : ℂ) := by
  unfold coherentCavityVec
  rfl

/-- Euclidean norm $\|\mathbf{v}\| = \sqrt{\sum_{n=0}^{m-1} |v_n|^2}$ of the truncated
coherent-state vector. -/
def coherentCavityNorm (m : ℕ) (v : ℝ) : ℝ :=
  Real.sqrt (∑ n : Fin m, ‖coherentCavityVec m v n‖ ^ 2)

theorem coherentCavityNorm_def (m : ℕ) (v : ℝ) :
    coherentCavityNorm m v = Real.sqrt (∑ n : Fin m, ‖coherentCavityVec m v n‖ ^ 2) := by
  unfold coherentCavityNorm
  rfl

/-- For every $m \ge 1$ and $v \in \mathbb{R}$, the truncated coherent-state norm $\|\mathbf{v}\|$
is strictly positive because the $n = 0$ vacuum amplitude equals $1$. -/
theorem coherentCavityNorm_pos {m : ℕ} [NeZero m] (v : ℝ) : 0 < coherentCavityNorm m v := by
  let n₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  have hterm₀ : ‖coherentCavityVec m v n₀‖ ^ 2 = 1 := by
    simp [n₀, coherentCavityVec_apply]
  have hle : (1 : ℝ) ≤ ∑ n : Fin m, ‖coherentCavityVec m v n‖ ^ 2 := by
    calc
      (1 : ℝ) = ‖coherentCavityVec m v n₀‖ ^ 2 := hterm₀.symm
      _ ≤ ∑ n : Fin m, ‖coherentCavityVec m v n‖ ^ 2 :=
        Finset.single_le_sum (f := fun n : Fin m ↦ ‖coherentCavityVec m v n‖ ^ 2)
          (fun n _ ↦ sq_nonneg _) (Finset.mem_univ n₀)
  rw [coherentCavityNorm_def]
  exact Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hle)

/-- Initial rank-one Cholesky factor $V = \begin{pmatrix} 0 \\ 1 \end{pmatrix} \otimes
\frac{\mathbf{v}}{\|\mathbf{v}\|} \in \mathbb{C}^{(2m) \times 1}$ representing an excited
qubit tensored with a normalized coherent cavity state. -/
def jaynesCummingsInitFactor (m : ℕ) (v : ℝ) : Matrix (Fin 2 × Fin m) (Fin 1) ℂ :=
  fun p _ ↦
    (if p.1 = 1 then (1 : ℂ) else 0) *
      (((coherentCavityNorm m v)⁻¹ : ℝ) : ℂ) * coherentCavityVec m v p.2

theorem jaynesCummingsInitFactor_def (m : ℕ) (v : ℝ) :
    jaynesCummingsInitFactor m v =
      fun p _ ↦
        (if p.1 = 1 then (1 : ℂ) else 0) *
          (((coherentCavityNorm m v)⁻¹ : ℝ) : ℂ) * coherentCavityVec m v p.2 := by
  unfold jaynesCummingsInitFactor
  rfl

@[simp, grind =]
theorem jaynesCummingsInitFactor_apply (m : ℕ) (v : ℝ) (p : Fin 2 × Fin m) (k : Fin 1) :
    jaynesCummingsInitFactor m v p k =
      (if p.1 = 1 then (1 : ℂ) else 0) *
        (((coherentCavityNorm m v)⁻¹ : ℝ) : ℂ) * coherentCavityVec m v p.2 := by
  unfold jaynesCummingsInitFactor
  rfl

/-- Initial pure-state density matrix $\rho_0 = V V^\dagger$ for the Jaynes–Cummings revival
experiment. -/
def jaynesCummingsInitDensity (m : ℕ) (v : ℝ) :
    Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ :=
  jaynesCummingsInitFactor m v * (jaynesCummingsInitFactor m v)ᴴ

theorem jaynesCummingsInitDensity_def (m : ℕ) (v : ℝ) :
    jaynesCummingsInitDensity m v =
      jaynesCummingsInitFactor m v * (jaynesCummingsInitFactor m v)ᴴ := by
  unfold jaynesCummingsInitDensity
  rfl

/-- Quantum revival time $t_r = 2\pi |v| / \lambda$ of atomic population oscillations in the
Jaynes–Cummings model. -/
def revivalTime (v lam : ℝ) : ℝ :=
  2 * Real.pi * |v| / lam

theorem revivalTime_def (v lam : ℝ) :
    revivalTime v lam = 2 * Real.pi * |v| / lam := by
  unfold revivalTime
  rfl

/-- For every $m \ge 1$ and $v \in \mathbb{R}$, the initial Jaynes–Cummings state
$\rho_0 = V V^\dagger$ is a valid unit-trace density matrix. -/
theorem jaynesCummingsInitDensity_isDensityMatrix {m : ℕ} [NeZero m] (v : ℝ) :
    (jaynesCummingsInitDensity m v).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.posSemidef_self_mul_conjTranspose (jaynesCummingsInitFactor m v), ?_⟩
  have hnorm_pos : 0 < coherentCavityNorm m v := coherentCavityNorm_pos v
  have hsq : coherentCavityNorm m v ^ 2 = ∑ n : Fin m, ‖coherentCavityVec m v n‖ ^ 2 := by
    rw [coherentCavityNorm_def]
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have htr :
      (jaynesCummingsInitDensity m v).trace =
        (((coherentCavityNorm m v)⁻¹ ^ 2 *
            ∑ n : Fin m, ‖coherentCavityVec m v n‖ ^ 2 : ℝ) : ℂ) := by
    simp only [jaynesCummingsInitDensity_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
      jaynesCummingsInitFactor_apply, zero_ne_one, ↓reduceIte, zero_mul, star_zero, mul_zero,
      Finset.sum_const_zero, one_mul, zero_add]
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [coherentCavityVec_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (pow_nonneg (abs_nonneg v) _) (Real.sqrt_nonneg _)),
      ← Complex.ofReal_mul, RCLike.star_def, Complex.conj_ofReal]
    push_cast
    ring
  rw [htr, ← hsq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hnorm_pos.ne'), Complex.ofReal_one]

/-- The initial Jaynes–Cummings density matrix $\rho_0 = V V^\dagger$ has rank $1$. -/
theorem jaynesCummingsInitDensity_rank {m : ℕ} [NeZero m] (v : ℝ) :
    (jaynesCummingsInitDensity m v).rank = 1 := by
  rw [jaynesCummingsInitDensity_def, Matrix.rank_self_mul_conjTranspose]
  have hle : (jaynesCummingsInitFactor m v).rank ≤ 1 := by
    simpa [Matrix.rank] using
      LinearMap.finrank_range_le (Matrix.mulVecLin (jaynesCummingsInitFactor m v))
  have hne : jaynesCummingsInitFactor m v ≠ 0 := by
    intro hzero
    let n₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
    have hentry := congrFun (congrFun hzero (1, n₀)) 0
    simp only [jaynesCummingsInitFactor_apply, ↓reduceIte, one_mul, Matrix.zero_apply,
      mul_eq_zero, Complex.ofReal_eq_zero, inv_eq_zero] at hentry
    rcases hentry with hnorm0 | hvec0
    · exact (coherentCavityNorm_pos v).ne' hnorm0
    · simp [n₀, coherentCavityVec_apply] at hvec0
  have hpos : 0 < (jaynesCummingsInitFactor m v).rank := by
    refine Nat.pos_of_ne_zero fun hr0 ↦ hne ?_
    have hbot : LinearMap.range (Matrix.mulVecLin (jaynesCummingsInitFactor m v)) = ⊥ :=
      Submodule.finrank_eq_zero.mp hr0
    ext p k
    fin_cases k
    have hmem :
        (jaynesCummingsInitFactor m v) *ᵥ Pi.single 0 (1 : ℂ) ∈
          LinearMap.range (Matrix.mulVecLin (jaynesCummingsInitFactor m v)) :=
      ⟨Pi.single 0 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have hp := congrFun hmem p
    simpa [Matrix.mulVec, Fin.sum_univ_one] using hp
  omega

/-- Complete positivity of the 4-stage IF-RK4 superoperator for the damped Jaynes–Cummings
model for any flow propagator $U$, cavity decay rate $\kappa \in \mathbb{R}$, and timestep
$\Delta t \ge 0$. -/
theorem jaynesCummingsIF4_isCompletelyPositive (m : ℕ) (κ : ℝ)
    (U : ℝ → Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    Matrix.IsCompletelyPositive
      (ifRKSuperop U (jumpSuperop (jaynesCummingsJumpOp m κ)) rk4Tableau Δt) :=
  ifRK4_isCompletelyPositive U (isFiniteNonnegKraus_jumpSuperop (jaynesCummingsJumpOp m κ)) hΔt

/-- Complete positivity of the IF-RK4 scheme with exact exponential flow for the damped
Jaynes–Cummings model. -/
theorem jaynesCummingsIF4_exactFlow_isCompletelyPositive (m : ℕ) (lam κ : ℝ)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    Matrix.IsCompletelyPositive
      (ifRKSuperop
        (exactFlow (effectiveGenerator (jaynesCummingsHamiltonian m lam)
          (jaynesCummingsJumpOp m κ)))
        (jumpSuperop (jaynesCummingsJumpOp m κ)) rk4Tableau Δt) :=
  jaynesCummingsIF4_isCompletelyPositive m κ _ hΔt

/-- Complete positivity of the IF-RK4 scheme with 4th-order Taylor flow approximation for the
damped Jaynes–Cummings model. -/
theorem jaynesCummingsIF4_taylor4_isCompletelyPositive (m : ℕ) (lam κ : ℝ)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    Matrix.IsCompletelyPositive
      (ifRKSuperop
        (taylorFlow (effectiveGenerator (jaynesCummingsHamiltonian m lam)
          (jaynesCummingsJumpOp m κ)) 4)
        (jumpSuperop (jaynesCummingsJumpOp m κ)) rk4Tableau Δt) :=
  jaynesCummingsIF4_isCompletelyPositive m κ _ hΔt

end JaynesCummings

end Papers.arxiv_2409_08898
