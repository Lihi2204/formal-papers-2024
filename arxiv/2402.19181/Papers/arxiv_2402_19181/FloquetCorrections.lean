module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin M. Brown, Luke T. Peterson, Damennick
   B. Henry, Daniel J. Scheeres, "Structure of Periodic Orbit Families in the Hill Restricted
   4-Body Problem", arXiv:2402.19181, https://arxiv.org/abs/2402.19181, DOI:
   https://doi.org/10.1137/24m1637301. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19181.OrbitSymmetries
public import Papers.arxiv_2402_19181.VariationalSolution

/-!
# Floquet Monodromy Powers and Modified Periodic-Orbit Corrections Jacobian

This module proves the Floquet monodromy power theorem `Φ(n_B T) = Φ(T)^n_B` for the HR4BP
variational system via Dyson-series uniqueness along `T = b π` periodic orbits, constructs the
isometric 7D augmented state equivalence and `6 × 7` modified corrections Jacobian `[DB]`, and
exhibits a non-degenerate positive-`m` periodic monodromy witness (`arXiv:2402.19181`, Section 3.3).

## Main declarations

- **Floquet monodromy power theorem**: `hr4bpJacobianA_periodic_along_orbit`,
  `IsHr4bpSolution.hr4bpStateTransition_add_period`,
  `IsHr4bpSolution.hr4bpStateTransition_nat_mul_period`,
  `IsHr4bpVariationalSolution.phi_add_period`, `IsHr4bpVariationalSolution.phi_nat_mul_period`.
- **Augmented 7-space equivalence and `6 × 7` Jacobian `[DB]`**: `augStateEquiv7`,
  `norm_sq_augStateEquiv7`, `correctionsJacobianDB`, `variationalCorrectionsJacobianDB`,
  `toEuclideanLin_correctionsJacobianDB_augStateEquiv7`,
  `IsHr4bpSolution.variationalCorrectionsJacobianDB_eq`,
  `IsHr4bpSolution.variationalCorrectionsJacobianDB_two`,
  `IsHr4bpVariationalSolution.variationalCorrectionsJacobianDB_eq`,
  `IsHr4bpVariationalSolution.variationalCorrectionsJacobianDB_two`.
- **Non-degenerate witness**: `exists_pos_m_periodic_hr4bp_monodromy_witness`.

## Source correspondence

- `3_3_GHPO.tex`: `\label{eqn:CJmod}` and `n_B T` monodromy power
  reduction (lines 3-7).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_19181

/-! ### 1. Floquet Monodromy Power Theorem for the HR4BP Variational System -/

/-- Along any $T$-periodic spatial trajectory $\bm{r}$ with $T = b\pi$ ($b \in \mathbb{Z}$),
$\tau \mapsto [A(\tau, \bm{r}(\tau))]$ is $T$-periodic. -/
theorem hr4bpJacobianA_periodic_along_orbit {μ m T : ℝ} {r : ℝ → EuclideanSpace ℝ (Fin 3)}
    {b : ℤ} (hr : Function.Periodic r T) (hT : T = (b : ℝ) * Real.pi) :
    Function.Periodic (fun τ ↦ hr4bpJacobianA μ m τ (r τ)) T := by
  intro τ; dsimp only; rw [hr τ, hT, hr4bpJacobianA_add_int_mul_pi]

/-- **Floquet translation identity**: along any $T$-periodic HR4BP solution with $T = b\pi$
($b \in \mathbb{Z}$), the canonical state transition matrix from $\tau_0 = 0$ satisfies
$\Phi(\tau + T) = \Phi(\tau)\Phi(T)$ for all $\tau \in \mathbb{R}$. -/
theorem IsHr4bpSolution.hr4bpStateTransition_add_period {μ m T : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {b : ℤ} (hsol : IsHr4bpSolution μ m r v)
    (hr : Function.Periodic r T) (hT : T = (b : ℝ) * Real.pi) (τ : ℝ) :
    hr4bpStateTransition μ m 0 r (τ + T) =
      hr4bpStateTransition μ m 0 r τ * hr4bpStateTransition μ m 0 r T := by
  have hAper := hr4bpJacobianA_periodic_along_orbit (μ := μ) (m := m) hr hT
  let Φtilde : ℝ → Matrix (Fin 6) (Fin 6) ℝ := fun t ↦ hr4bpStateTransition μ m T r (t + T)
  have hvar : IsHr4bpVariationalSolution μ m 0 r v Φtilde (hr4bpParamSensitivity μ m 0 r v) := by
    rw [isHr4bpVariationalSolution_def]
    refine ⟨hsol, ?_, hr4bpParamSensitivity_init μ m 0 r v, fun t i j ↦ ?_,
      hasDerivAt_hr4bpParamSensitivity hsol⟩
    · dsimp only [Φtilde]
      rw [zero_add]
      exact hr4bpStateTransition_init hsol
    · refine ((hasDerivAt_hr4bpStateTransition (τ₀ := T) hsol (t + T) i j).scomp t
        ((hasDerivAt_id' t).add_const T)).congr_deriv ?_
      have hAt : hr4bpJacobianA μ m (t + T) (r (t + T)) = hr4bpJacobianA μ m t (r t) := hAper t
      dsimp only [Φtilde]; rw [hAt, one_smul]
  have hshift : hr4bpStateTransition μ m T r (τ + T) = hr4bpStateTransition μ m 0 r τ :=
    congr_fun hvar.eq_hr4bpStateTransition τ
  rw [← hshift]
  exact (hr4bpStateTransition_mul hsol (τ + T) T 0).symm

/-- **Floquet monodromy power theorem**: along any $T$-periodic HR4BP solution with period
$T = b\pi$ ($b \in \mathbb{Z}$) and $\tau_0 = 0$, $\Phi(n_B T) = \Phi(T)^{n_B}$ for all
$n_B \in \mathbb{N}$. -/
theorem IsHr4bpSolution.hr4bpStateTransition_nat_mul_period {μ m T : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {b : ℤ} (hsol : IsHr4bpSolution μ m r v)
    (hr : Function.Periodic r T) (hT : T = (b : ℝ) * Real.pi) (nB : ℕ) :
    hr4bpStateTransition μ m 0 r ((nB : ℝ) * T) = (hr4bpStateTransition μ m 0 r T) ^ nB := by
  induction nB with
  | zero => simp [hr4bpStateTransition_init hsol]
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_one_mul,
      hsol.hr4bpStateTransition_add_period hr hT, ih, pow_succ]

/-- **Floquet translation identity**: if $(\bm{r}, \bm{v}, \Phi, \Psi)$ solves the HR4BP
variational system from $\tau_0 = 0$ and $\bm{r}$ is $T$-periodic with $T = b\pi$
($b \in \mathbb{Z}$), then $\Phi(\tau + T) = \Phi(\tau)\Phi(T)$ for all $\tau \in \mathbb{R}$. -/
theorem IsHr4bpVariationalSolution.phi_add_period {μ m T : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {Φ : ℝ → Matrix (Fin 6) (Fin 6) ℝ}
    {Ψ : ℝ → Matrix (Fin 6) (Fin 2) ℝ} {b : ℤ} (hvar : IsHr4bpVariationalSolution μ m 0 r v Φ Ψ)
    (hr : Function.Periodic r T) (hT : T = (b : ℝ) * Real.pi) (τ : ℝ) :
    Φ (τ + T) = Φ τ * Φ T := by
  rw [hvar.eq_hr4bpStateTransition]
  exact hvar.solution.hr4bpStateTransition_add_period hr hT τ

/-- **Floquet monodromy power theorem**: along any $T$-periodic HR4BP orbit with period $T = b\pi$
($b \in \mathbb{Z}$) and $\tau_0 = 0$, $\Phi(n_B T) = \Phi(T)^{n_B}$ for all
$n_B \in \mathbb{N}$. -/
theorem IsHr4bpVariationalSolution.phi_nat_mul_period {μ m T : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {Φ : ℝ → Matrix (Fin 6) (Fin 6) ℝ}
    {Ψ : ℝ → Matrix (Fin 6) (Fin 2) ℝ} {b : ℤ} (hvar : IsHr4bpVariationalSolution μ m 0 r v Φ Ψ)
    (hr : Function.Periodic r T) (hT : T = (b : ℝ) * Real.pi) (nB : ℕ) :
    Φ ((nB : ℝ) * T) = (Φ T) ^ nB := by
  rw [hvar.eq_hr4bpStateTransition]
  exact hvar.solution.hr4bpStateTransition_nat_mul_period hr hT nB

/-! ### 2. Augmented $7$-Space Equivalence and Modified $6 \times 7$ Corrections Jacobian $[DB]$ -/

private def augStateLinearEquiv7 :
    (EuclideanSpace ℝ (Fin 6) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 7) where
  toFun p := WithLp.toLp 2 (Fin.lastCases p.2 (WithLp.ofLp p.1))
  map_add' _ _ := by ext j; fin_cases j <;> rfl
  map_smul' _ _ := by ext j; fin_cases j <;> rfl
  invFun V := (WithLp.toLp 2 (fun i ↦ V (Fin.castSucc i)), V (Fin.last 6))
  left_inv := fun ⟨_, _⟩ ↦ by refine Prod.ext ?_ rfl; ext i; fin_cases i <;> rfl
  right_inv _ := by ext j; fin_cases j <;> rfl

/-- Continuous linear equivalence between $(\delta\bm{X}, \delta m) \in \mathbb{R}^6 \times
\mathbb{R}$ and $[\delta\bm{X}^T, \delta m]^T \in \mathbb{R}^7$ (`EuclideanSpace ℝ (Fin 7)`). -/
def augStateEquiv7 : (EuclideanSpace ℝ (Fin 6) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 7) where
  toLinearEquiv := augStateLinearEquiv7
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    fin_cases j <;> dsimp [augStateLinearEquiv7] <;>
      first | exact (PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) _).comp continuous_fst
            | exact continuous_snd
  continuous_invFun := Continuous.prodMk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ PiLp.continuous_apply 2 _ _))
    (PiLp.continuous_apply 2 _ (Fin.last 6))

lemma augStateEquiv7_apply (X : EuclideanSpace ℝ (Fin 6)) (m : ℝ) :
    augStateEquiv7 (X, m) = WithLp.toLp 2 (Fin.lastCases m (WithLp.ofLp X)) := by rfl
@[simp] lemma augStateEquiv7_apply_castSucc (X : EuclideanSpace ℝ (Fin 6)) (m : ℝ) (i : Fin 6) :
    augStateEquiv7 (X, m) (Fin.castSucc i) = X i := by simp [augStateEquiv7_apply]
@[simp] lemma augStateEquiv7_apply_six (X : EuclideanSpace ℝ (Fin 6)) (m : ℝ) :
    augStateEquiv7 (X, m) 6 = m := by rfl
lemma augStateEquiv7_apply_last (X : EuclideanSpace ℝ (Fin 6)) (m : ℝ) :
    augStateEquiv7 (X, m) (Fin.last 6) = m := by rfl
@[simp] lemma augStateEquiv7_symm_fst_apply (V : EuclideanSpace ℝ (Fin 7)) (i : Fin 6) :
    (augStateEquiv7.symm V).1 i = V (Fin.castSucc i) := by rfl
@[simp] lemma augStateEquiv7_symm_snd (V : EuclideanSpace ℝ (Fin 7)) :
    (augStateEquiv7.symm V).2 = V 6 := by rfl
lemma augStateEquiv7_symm_snd_last (V : EuclideanSpace ℝ (Fin 7)) :
    (augStateEquiv7.symm V).2 = V (Fin.last 6) := by rfl

/-- Squared Euclidean norm identity $\|[\delta\bm{X}^T, \delta m]^T\|^2 = \|\delta\bm{X}\|^2 +
\delta m^2$ under `augStateEquiv7`. -/
theorem norm_sq_augStateEquiv7 (X : EuclideanSpace ℝ (Fin 6)) (m : ℝ) :
    ‖augStateEquiv7 (X, m)‖ ^ 2 = ‖X‖ ^ 2 + m ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]; simp

/-- Modified $6 \times 7$ corrections Jacobian matrix $[DB] = [\Phi(T)^{n_B} - I_6 \;\; \Psi_m]$. -/
def correctionsJacobianDB (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    Matrix (Fin 6) (Fin 7) ℝ := Matrix.of fun i ↦ Fin.lastCases (Ψm i) ((ΦT ^ nB - 1) i)
lemma correctionsJacobianDB_def (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ) :
    correctionsJacobianDB ΦT nB Ψm = Matrix.of fun i ↦ Fin.lastCases (Ψm i) ((ΦT ^ nB - 1) i) := by
  rfl
@[simp] lemma correctionsJacobianDB_apply_castSucc (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ)
    (Ψm : Fin 6 → ℝ) (i k : Fin 6) :
    correctionsJacobianDB ΦT nB Ψm i (Fin.castSucc k) = (ΦT ^ nB - 1) i k := by
  simp [correctionsJacobianDB_def]
@[simp] lemma correctionsJacobianDB_apply_six (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ)
    (Ψm : Fin 6 → ℝ) (i : Fin 6) : correctionsJacobianDB ΦT nB Ψm i 6 = Ψm i := by rfl
lemma correctionsJacobianDB_apply_last (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ)
    (Ψm : Fin 6 → ℝ) (i : Fin 6) : correctionsJacobianDB ΦT nB Ψm i (Fin.last 6) = Ψm i := by rfl

/-- Explicit column-index characterization of `correctionsJacobianDB`. -/
theorem correctionsJacobianDB_apply (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ)
    (Ψm : Fin 6 → ℝ) (i : Fin 6) (j : Fin 7) :
    correctionsJacobianDB ΦT nB Ψm i j =
      if h : (j : ℕ) < 6 then (ΦT ^ nB - 1) i ⟨j, h⟩ else Ψm i := by
  refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [Fin.val_castSucc]

/-- Specialization of `correctionsJacobianDB` to $(\Phi, \Psi)$ over horizon $n_B T$. -/
def variationalCorrectionsJacobianDB (Φ : ℝ → Matrix (Fin 6) (Fin 6) ℝ)
    (Ψ : ℝ → Matrix (Fin 6) (Fin 2) ℝ) (T : ℝ) (nB : ℕ) : Matrix (Fin 6) (Fin 7) ℝ :=
  correctionsJacobianDB (Φ T) nB (fun i ↦ Ψ ((nB : ℝ) * T) i 0)
lemma variationalCorrectionsJacobianDB_def (Φ : ℝ → Matrix (Fin 6) (Fin 6) ℝ)
    (Ψ : ℝ → Matrix (Fin 6) (Fin 2) ℝ) (T : ℝ) (nB : ℕ) :
    variationalCorrectionsJacobianDB Φ Ψ T nB =
      correctionsJacobianDB (Φ T) nB (fun i ↦ Ψ ((nB : ℝ) * T) i 0) := by rfl
@[simp] lemma variationalCorrectionsJacobianDB_one (Φ : ℝ → Matrix (Fin 6) (Fin 6) ℝ)
    (Ψ : ℝ → Matrix (Fin 6) (Fin 2) ℝ) (T : ℝ) :
    variationalCorrectionsJacobianDB Φ Ψ T 1 =
      correctionsJacobianDB (Φ T) 1 (fun i ↦ Ψ T i 0) := by
  simp [variationalCorrectionsJacobianDB_def]

/-- Block-matrix action of `correctionsJacobianDB` on `augStateEquiv7 (δX, δm)`. -/
theorem toEuclideanLin_correctionsJacobianDB_augStateEquiv7
    (ΦT : Matrix (Fin 6) (Fin 6) ℝ) (nB : ℕ) (Ψm : Fin 6 → ℝ)
    (δX : EuclideanSpace ℝ (Fin 6)) (δm : ℝ) :
    Matrix.toEuclideanLin (correctionsJacobianDB ΦT nB Ψm) (augStateEquiv7 (δX, δm)) =
      Matrix.toEuclideanLin (ΦT ^ nB - 1) δX + δm • WithLp.toLp 2 Ψm := by
  ext i; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_castSucc, correctionsJacobianDB_apply_castSucc, augStateEquiv7_apply_castSucc,
    correctionsJacobianDB_apply_last, augStateEquiv7_apply_last, PiLp.add_apply, PiLp.smul_apply,
    PiLp.toLp_apply, smul_eq_mul]; ring

/-- Along any $T = b\pi$-periodic HR4BP solution from $\tau_0 = 0$, the $n_B$-fold monodromy
corrections Jacobian $[\Phi(T)^{n_B} - I_6, \Psi_m(n_B T)]$ equals the single-shooting corrections
Jacobian $[\Phi(n_B T) - I_6, \Psi_m(n_B T)]$. -/
theorem IsHr4bpSolution.variationalCorrectionsJacobianDB_eq {μ m T : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {b : ℤ} (hsol : IsHr4bpSolution μ m r v)
    (hr : Function.Periodic r T) (hT : T = (b : ℝ) * Real.pi) (nB : ℕ) :
    variationalCorrectionsJacobianDB (hr4bpStateTransition μ m 0 r)
        (hr4bpParamSensitivity μ m 0 r v) T nB =
      correctionsJacobianDB (hr4bpStateTransition μ m 0 r ((nB : ℝ) * T)) 1
        (fun i ↦ hr4bpParamSensitivity μ m 0 r v ((nB : ℝ) * T) i 0) := by
  rw [variationalCorrectionsJacobianDB_def, correctionsJacobianDB_def, correctionsJacobianDB_def,
    hsol.hr4bpStateTransition_nat_mul_period hr hT nB, pow_one]

/-- Period-doubling ($n_B = 2$) specialization of
`IsHr4bpSolution.variationalCorrectionsJacobianDB_eq`. -/
theorem IsHr4bpSolution.variationalCorrectionsJacobianDB_two {μ m T : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {b : ℤ} (hsol : IsHr4bpSolution μ m r v)
    (hr : Function.Periodic r T) (hT : T = (b : ℝ) * Real.pi) :
    variationalCorrectionsJacobianDB (hr4bpStateTransition μ m 0 r)
        (hr4bpParamSensitivity μ m 0 r v) T 2 =
      correctionsJacobianDB (hr4bpStateTransition μ m 0 r (2 * T)) 1
        (fun i ↦ hr4bpParamSensitivity μ m 0 r v (2 * T) i 0) := by
  simpa using hsol.variationalCorrectionsJacobianDB_eq hr hT 2

/-- Along any $T = b\pi$-periodic HR4BP variational solution from $\tau_0 = 0$, the $n_B$-fold
monodromy corrections Jacobian $[\Phi(T)^{n_B} - I_6, \Psi_m(n_B T)]$ equals the single-shooting
corrections Jacobian $[\Phi(n_B T) - I_6, \Psi_m(n_B T)]$. -/
theorem IsHr4bpVariationalSolution.variationalCorrectionsJacobianDB_eq
    {μ m T : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {Φ : ℝ → Matrix (Fin 6) (Fin 6) ℝ} {Ψ : ℝ → Matrix (Fin 6) (Fin 2) ℝ} {b : ℤ}
    (hvar : IsHr4bpVariationalSolution μ m 0 r v Φ Ψ)
    (hr : Function.Periodic r T) (hT : T = (b : ℝ) * Real.pi) (nB : ℕ) :
    variationalCorrectionsJacobianDB Φ Ψ T nB =
      correctionsJacobianDB (Φ ((nB : ℝ) * T)) 1 (fun i ↦ Ψ ((nB : ℝ) * T) i 0) := by
  rw [hvar.eq_hr4bpStateTransition, hvar.eq_hr4bpParamSensitivity]
  exact hvar.solution.variationalCorrectionsJacobianDB_eq hr hT nB

/-- Period-doubling ($n_B = 2$) specialization of `variationalCorrectionsJacobianDB_eq`. -/
theorem IsHr4bpVariationalSolution.variationalCorrectionsJacobianDB_two
    {μ m T : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {Φ : ℝ → Matrix (Fin 6) (Fin 6) ℝ} {Ψ : ℝ → Matrix (Fin 6) (Fin 2) ℝ} {b : ℤ}
    (hvar : IsHr4bpVariationalSolution μ m 0 r v Φ Ψ)
    (hr : Function.Periodic r T) (hT : T = (b : ℝ) * Real.pi) :
    variationalCorrectionsJacobianDB Φ Ψ T 2 =
      correctionsJacobianDB (Φ (2 * T)) 1 (fun i ↦ Ψ (2 * T) i 0) := by
  rw [hvar.eq_hr4bpStateTransition, hvar.eq_hr4bpParamSensitivity]
  exact hvar.solution.variationalCorrectionsJacobianDB_two hr hT

/-! ### 3. Concrete Non-Degenerate Periodic Monodromy and `[DB]` Witness -/

/-- Non-degenerate positive-`m` witness: along the $\pi$-periodic barycentric equilibrium at
$\mu = 1 / 2$, there exists $0 < m \le 1 / 2$ whose canonical variational flow $(\Phi, \Psi)$
satisfies the Floquet monodromy identities $\Phi(\tau + \pi) = \Phi(\tau)\Phi(\pi)$ and
$\Phi(n_B \pi) = \Phi(\pi)^{n_B}$, the $[DB]$ corrections Jacobian reduction, everywhere
invertibility, and non-triviality ($\exists \tau, \Phi(\tau) \neq I_6$). -/
theorem exists_pos_m_periodic_hr4bp_monodromy_witness :
    ∃ m > 0, m ≤ 1 / 2 ∧
      let r : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
      let v : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
      let Φ := hr4bpStateTransition (1 / 2) m 0 r
      let Ψ := hr4bpParamSensitivity (1 / 2) m 0 r v
      IsHr4bpSolution (1 / 2) m r v ∧
        Function.Periodic r Real.pi ∧
        IsHr4bpVariationalSolution (1 / 2) m 0 r v Φ Ψ ∧
        (∀ τ, Φ (τ + Real.pi) = Φ τ * Φ Real.pi) ∧
        (∀ nB : ℕ, Φ ((nB : ℝ) * Real.pi) = (Φ Real.pi) ^ nB) ∧
        (∀ nB : ℕ,
          variationalCorrectionsJacobianDB Φ Ψ Real.pi nB =
            correctionsJacobianDB (Φ ((nB : ℝ) * Real.pi)) 1
              (fun i ↦ Ψ ((nB : ℝ) * Real.pi) i 0)) ∧
        (∀ τ, IsUnit (Φ τ)) ∧
        (∃ τ, Φ τ ≠ 1) := by
  obtain ⟨m, hm0, hm_half, Φ₀, Ψ₀, hvar₀, _, hne₀⟩ := exists_pos_m_isHr4bpVariationalSolution
  have hsol : IsHr4bpSolution (1 / 2) m (fun _ ↦ 0) (fun _ ↦ 0) := hvar₀.solution
  have hΦ₀ : Φ₀ = hr4bpStateTransition (1 / 2) m 0 (fun _ ↦ 0) := hvar₀.eq_hr4bpStateTransition
  have hr_per : Function.Periodic (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 3))) Real.pi :=
    fun _ ↦ rfl
  have hT : Real.pi = ((1 : ℤ) : ℝ) * Real.pi := by simp
  refine ⟨m, hm0, hm_half, hsol, hr_per, isHr4bpVariationalSolution_constructed hsol,
    hsol.hr4bpStateTransition_add_period hr_per hT,
    hsol.hr4bpStateTransition_nat_mul_period hr_per hT,
    hsol.variationalCorrectionsJacobianDB_eq hr_per hT,
    isUnit_hr4bpStateTransition hsol, ?_⟩
  rwa [← hΦ₀]

end Papers.arxiv_2402_19181

end

end
