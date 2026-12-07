module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Iterative
   approximations of periodic trajectories for nonlinear systems with discontinuous inputs",
   arXiv:2401.00310 (v4), https://arxiv.org/abs/2401.00310v4, DOI:
   https://doi.org/10.1109/LCSYS.2025.3579409. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00310.DefectInverse
public import Papers.arxiv_2401_00310.NewtonBounds
public import Papers.arxiv_2401_00310.NewtonDerivatives
public import Papers.arxiv_2401_00310.NewtonKantorovichModified
public import Papers.arxiv_2401_00310.SimpleIteration

/-!
# Newton–Kantorovich Theorem for Periodic Trajectories

This module formalizes Section 3 (equations (3.2)–(3.3) and (3.16)–(3.19)), **Theorem 3.4**, and
the concluding Appendix proof of Zuyev and Benner (`arXiv:2401.00310v4`):

- The modified and classical Newton iteration schemes (3.2)–(3.3) (`periodicModifiedNewtonStep`,
  `periodicModifiedNewtonSeq`, `periodicClassicalNewtonSeq`) and their exact recurrence identities.
- The Theorem 3.4 Kantorovich parameters $\eta$, $K$, $h$, $r_0$, and $r_1$ (`newtonEta`,
  `newtonK`, `newtonKantorovichH`, `newtonRadiusR0`, `newtonRadiusR1`) and their equivalence with
  `kantorovichSmallerRoot` and `kantorovichLargerRoot`.
- Verification of the affine-covariant Kantorovich condition for the periodic defect operator $P$
  (`hasKantorovichConditionOn_periodicDefectOperator`).
- **Theorem 3.4 (`\label{thm_NK}`, `newton_kantorovich_periodic`)**: existence of a periodic
  Carathéodory solution $x^* \in \overline{B_{r_0}(x^{(0)})}$, convergence of both the classical
  and modified Newton schemes to $x^*$, the quadratic rate estimate (3.18), the geometric rate
  estimate (3.19), and both uniqueness regimes ($h < 1/2$ and $h = 1/2$).

All results are proved under standard Lean axioms.
-/

public section

open Filter PaperLib.Optimization Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2401_00310

/-! ### Part 1: Modified and Classical Newton Schemes (Equations (3.2)–(3.3)) -/

/-- One step of the modified Newton scheme (3.2) for the periodic defect operator:
$x \mapsto x - [P'(x^{(0)})]^{-1} P(x)$. -/
noncomputable def periodicModifiedNewtonStep {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n)
    (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ) (u : ℝ → StateVec n)
    (x₀ x : TrajSpace n τ) : TrajSpace n τ :=
  x - periodicDefectDerivInvCLM hτ A g' x₀ (periodicDefectOperator hτ A g u x)

theorem periodicModifiedNewtonStep_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n)
    (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ) (u : ℝ → StateVec n)
    (x₀ x : TrajSpace n τ) :
    periodicModifiedNewtonStep hτ A g g' u x₀ x =
      x - periodicDefectDerivInvCLM hτ A g' x₀ (periodicDefectOperator hτ A g u x) := by rfl

/-- **Equation (3.2)**: the modified Newton iteration sequence
$x^{(k+1)} = x^{(k)} - [P'(x^{(0)})]^{-1} P(x^{(k)})$ starting from $x^{(0)}$. -/
noncomputable def periodicModifiedNewtonSeq {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n)
    (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ) (u : ℝ → StateVec n)
    (x₀ : TrajSpace n τ) : ℕ → TrajSpace n τ
  | 0 => x₀
  | k + 1 =>
    periodicModifiedNewtonStep hτ A g g' u x₀ (periodicModifiedNewtonSeq hτ A g g' u x₀ k)

@[simp]
theorem periodicModifiedNewtonSeq_zero {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n)
    (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ) (u : ℝ → StateVec n)
    (x₀ : TrajSpace n τ) :
    periodicModifiedNewtonSeq hτ A g g' u x₀ 0 = x₀ := by rfl

/-- Exact recurrence identity matching equation (3.2) for `periodicModifiedNewtonSeq`. -/
theorem periodicModifiedNewtonSeq_succ {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n)
    (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ) (u : ℝ → StateVec n)
    (x₀ : TrajSpace n τ) (k : ℕ) :
    periodicModifiedNewtonSeq hτ A g g' u x₀ (k + 1) =
      periodicModifiedNewtonSeq hτ A g g' u x₀ k -
        periodicDefectDerivInvCLM hτ A g' x₀
          (periodicDefectOperator hτ A g u (periodicModifiedNewtonSeq hτ A g g' u x₀ k)) := by
  rfl

/-- Identification of `periodicModifiedNewtonSeq` with `modifiedNewtonIter` for the invertible
derivative `periodicDefectDerivEquiv` at $x^{(0)}$. -/
theorem periodicModifiedNewtonSeq_eq_modifiedNewtonIter {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n)
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} (u : ℝ → StateVec n) {x₀ : TrajSpace n τ}
    (hA1 : HasNonresonantPeriod A τ)
    (hcont : Continuous (fun s ↦ g' (trajAt hτ x₀ s)))
    (hM : (variationalMatrix hτ A g' x₀).det ≠ 0) (k : ℕ) :
    periodicModifiedNewtonSeq hτ A g g' u x₀ k =
      modifiedNewtonIter (periodicDefectDerivEquiv hτ A hA1 hcont hM)
        (periodicDefectOperator hτ A g u) x₀ k := by
  induction k with
  | zero => rw [periodicModifiedNewtonSeq_zero, modifiedNewtonIter_zero]
  | succ k ih =>
    rw [periodicModifiedNewtonSeq_succ, modifiedNewtonIter_succ, modifiedNewtonStep_def, ih,
      ← ContinuousLinearEquiv.coe_coe, periodicDefectDerivEquiv_symm_toCLM]

/-- **Equation (3.3)**: the classical Newton iteration sequence
$\tilde x^{(k+1)} = \tilde x^{(k)} - [P'(\tilde x^{(k)})]^{-1} P(\tilde x^{(k)})$ starting from
$\tilde x^{(0)} = x^{(0)}$. -/
noncomputable def periodicClassicalNewtonSeq {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n)
    (u : ℝ → StateVec n) (x₀ : TrajSpace n τ) : ℕ → TrajSpace n τ :=
  newtonIter (periodicDefectOperator hτ A g u) x₀

theorem periodicClassicalNewtonSeq_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n)
    (u : ℝ → StateVec n) (x₀ : TrajSpace n τ) (k : ℕ) :
    periodicClassicalNewtonSeq hτ A g u x₀ k =
      newtonIter (periodicDefectOperator hτ A g u) x₀ k := by rfl

@[simp]
theorem periodicClassicalNewtonSeq_zero {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n)
    (u : ℝ → StateVec n) (x₀ : TrajSpace n τ) :
    periodicClassicalNewtonSeq hτ A g u x₀ 0 = x₀ := by rfl

/-- Exact recurrence identity matching equation (3.3) at any step `k` where $\tilde x^{(k)} \in X_D$
and the variational matrix $M_{\tilde x^{(k)}}$ is nonsingular. -/
theorem periodicClassicalNewtonSeq_succ {n : ℕ} {τ L : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} {D : Set (StateVec n)} (hD_open : IsOpen D)
    {g : StateVec n → StateVec n} {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → StateVec n} (hA1 : HasNonresonantPeriod A τ)
    (hA2_jac : HasJacobianBoundOn D g g' L) (hu : IsAdmissibleControl τ u)
    (x₀ : TrajSpace n τ) (k : ℕ)
    (hxk : TrajectoryInDomain D (periodicClassicalNewtonSeq hτ A g u x₀ k))
    (hMk : (variationalMatrix hτ A g' (periodicClassicalNewtonSeq hτ A g u x₀ k)).det ≠ 0) :
    periodicClassicalNewtonSeq hτ A g u x₀ (k + 1) =
      periodicClassicalNewtonSeq hτ A g u x₀ k -
        periodicDefectDerivInvCLM hτ A g' (periodicClassicalNewtonSeq hτ A g u x₀ k)
          (periodicDefectOperator hτ A g u (periodicClassicalNewtonSeq hτ A g u x₀ k)) := by
  have hcont : Continuous (fun s ↦ g' (trajAt hτ (periodicClassicalNewtonSeq hτ A g u x₀ k) s)) :=
    (hasJacobianBoundOn_iff.mp hA2_jac).2.1.comp_continuous (continuous_trajAt hτ _) fun s ↦
      hxk.trajAt_mem hτ s
  have hderiv : HasFDerivAt (periodicDefectOperator hτ A g u)
      ((periodicDefectDerivEquiv hτ A hA1 hcont hMk : TrajSpace n τ ≃L[ℝ] TrajSpace n τ) :
        TrajSpace n τ →L[ℝ] TrajSpace n τ)
      (periodicClassicalNewtonSeq hτ A g u x₀ k) := by
    rw [periodicDefectDerivEquiv_toCLM]
    exact hasFDerivAt_periodicDefectOperator hτ hD_open hA1 hA2_jac hu hxk
  rw [periodicClassicalNewtonSeq_def, newtonIter_succ, ← periodicClassicalNewtonSeq_def,
    hderiv.newtonStep_eq, ← ContinuousLinearEquiv.coe_coe, periodicDefectDerivEquiv_symm_toCLM]

/-! ### Part 2: Theorem 3.4 Kantorovich Constants (Equations (3.16)–(3.17)) -/

/-- Initial Kantorovich displacement constant $\eta = \rho_0(x, u) \rho_1$. -/
noncomputable def newtonEta {n : ℕ} {τ : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n)
    (u : ℝ → StateVec n) (x : TrajSpace n τ) (M L ω : ℝ) : ℝ :=
  newtonBoundRho0 A g u x M ω * newtonBoundRho1 n A τ M L ω

theorem newtonEta_def {n : ℕ} {τ : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n)
    (u : ℝ → StateVec n) (x : TrajSpace n τ) (M L ω : ℝ) :
    newtonEta A g u x M L ω =
      newtonBoundRho0 A g u x M ω * newtonBoundRho1 n A τ M L ω := by rfl

/-- Affine-covariant Kantorovich Lipschitz constant $K = \rho_1 \rho_2$. -/
noncomputable def newtonK (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (τ M L Hbar ω : ℝ) : ℝ :=
  newtonBoundRho1 n A τ M L ω * newtonBoundRho2 n A τ Hbar M ω

theorem newtonK_def (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (τ M L Hbar ω : ℝ) :
    newtonK n A τ M L Hbar ω =
      newtonBoundRho1 n A τ M L ω * newtonBoundRho2 n A τ Hbar M ω := by rfl

/-- **Equation (3.16)**: Kantorovich convergence parameter
$h = \rho_0(x, u) \rho_1^2 \rho_2$. -/
noncomputable def newtonKantorovichH {n : ℕ} {τ : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n)
    (u : ℝ → StateVec n) (x : TrajSpace n τ) (M L Hbar ω : ℝ) : ℝ :=
  newtonBoundRho0 A g u x M ω * (newtonBoundRho1 n A τ M L ω) ^ 2 *
    newtonBoundRho2 n A τ Hbar M ω

theorem newtonKantorovichH_def {n : ℕ} {τ : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n)
    (u : ℝ → StateVec n) (x : TrajSpace n τ) (M L Hbar ω : ℝ) :
    newtonKantorovichH A g u x M L Hbar ω =
      newtonBoundRho0 A g u x M ω * (newtonBoundRho1 n A τ M L ω) ^ 2 *
        newtonBoundRho2 n A τ Hbar M ω := by rfl

theorem newtonK_mul_newtonEta {n : ℕ} {τ : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n)
    (u : ℝ → StateVec n) (x : TrajSpace n τ) (M L Hbar ω : ℝ) :
    newtonK n A τ M L Hbar ω * newtonEta A g u x M L ω =
      newtonKantorovichH A g u x M L Hbar ω := by
  rw [newtonK_def, newtonEta_def, newtonKantorovichH_def]
  ring

/-- **Equation (3.17)**: smaller Kantorovich convergence radius
$r_0 = \frac{1 - \sqrt{1 - 2h}}{h} \eta$. -/
noncomputable def newtonRadiusR0 (h η : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 2 * h)) / h * η

theorem newtonRadiusR0_def (h η : ℝ) :
    newtonRadiusR0 h η = (1 - Real.sqrt (1 - 2 * h)) / h * η := by rfl

/-- Larger Kantorovich uniqueness radius $r_1 = \frac{1 + \sqrt{1 - 2h}}{h} \eta$. -/
noncomputable def newtonRadiusR1 (h η : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - 2 * h)) / h * η

theorem newtonRadiusR1_def (h η : ℝ) :
    newtonRadiusR1 h η = (1 + Real.sqrt (1 - 2 * h)) / h * η := by rfl

/-- Algebraic equivalence between the paper formula (3.17) for $r_0$ and
`kantorovichSmallerRoot η K` for all $\eta \ge 0$ and $K > 0$ (including $h = 0$). -/
theorem newtonRadiusR0_eq_kantorovichSmallerRoot {η K : ℝ} (hη : 0 ≤ η) (hK : 0 < K) :
    newtonRadiusR0 (K * η) η = kantorovichSmallerRoot η K := by
  rw [newtonRadiusR0_def, kantorovichSmallerRoot_def]
  rcases eq_or_lt_of_le hη with rfl | hη_pos
  · simp
  · have hmul : 2 * (K * η) = 2 * K * η := by ring
    rw [hmul]
    field_simp [hK.ne', hη_pos.ne']

/-- Algebraic equivalence between the paper formula for $r_1$ and
`kantorovichLargerRoot η K` whenever $h = K \eta > 0$. -/
theorem newtonRadiusR1_eq_kantorovichLargerRoot {η K : ℝ} (hh_pos : 0 < K * η) (hK : 0 < K) :
    newtonRadiusR1 (K * η) η = kantorovichLargerRoot η K := by
  have hη_ne : η ≠ 0 := right_ne_zero_of_mul hh_pos.ne'
  rw [newtonRadiusR1_def, kantorovichLargerRoot_def]
  have hmul : 2 * (K * η) = 2 * K * η := by ring
  rw [hmul]
  field_simp [hK.ne', hη_ne]

/-- Comparison $r_1(K\eta, \eta) \le t_{\star\star}(\eta, K)$ valid for all $\eta \ge 0$ and
$K > 0$ (with equality whenever $K \eta > 0$). -/
theorem newtonRadiusR1_le_kantorovichLargerRoot {η K : ℝ} (hη : 0 ≤ η) (hK : 0 < K) :
    newtonRadiusR1 (K * η) η ≤ kantorovichLargerRoot η K := by
  rcases eq_or_lt_of_le hη with rfl | hη_pos
  · rw [mul_zero, newtonRadiusR1_def, kantorovichLargerRoot_zero_left]
    simp only [div_zero, zero_mul]
    positivity
  · exact (newtonRadiusR1_eq_kantorovichLargerRoot (mul_pos hK hη_pos) hK).le

/-! ### Part 3: Kantorovich Condition Bridge for the Periodic Defect Operator -/

private lemma continuous_g'_trajAt_of_mem {n : ℕ} {τ L : ℝ} (hτ : 0 ≤ τ)
    {D : Set (StateVec n)} {g : StateVec n → StateVec n}
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    (hA2_jac : HasJacobianBoundOn D g g' L) {x : TrajSpace n τ} (hx : TrajectoryInDomain D x) :
    Continuous (fun s ↦ g' (trajAt hτ x s)) :=
  (hasJacobianBoundOn_iff.mp hA2_jac).2.1.comp_continuous (continuous_trajAt hτ x) fun s ↦
    hx.trajAt_mem hτ s

private lemma norm_g'_trajAt_le_of_mem {n : ℕ} {τ L : ℝ} (hτ : 0 ≤ τ)
    {D : Set (StateVec n)} {g : StateVec n → StateVec n}
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    (hA2_jac : HasJacobianBoundOn D g g' L) {x : TrajSpace n τ} (hx : TrajectoryInDomain D x) :
    ∀ s ∈ Set.Icc 0 τ, ‖g' (trajAt hτ x s)‖ ≤ L := fun s _ ↦
  ((hasJacobianBoundOn_iff.mp hA2_jac).2.2 (trajAt hτ x s) (hx.trajAt_mem hτ s)).2

/-- Verification of the affine-covariant Kantorovich condition (`HasKantorovichConditionOn`)
for the periodic defect operator $P(x) = \mathcal{F}(x) - x$ on $\overline{B_r(x^{(0)})}$ under the
hypotheses of Theorem 3.4. -/
theorem hasKantorovichConditionOn_periodicDefectOperator {n : ℕ} {τ M ω L Hbar r : ℝ}
    (hτ : 0 ≤ τ) {A : Matrix (Fin n) (Fin n) ℝ} {D : Set (StateVec n)} (hD_open : IsOpen D)
    {g : StateVec n → StateVec n} {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n}
    {u : ℝ → StateVec n} {x₀ : TrajSpace n τ}
    (hA1 : HasNonresonantPeriod A τ)
    (hA2_exp : HasExpGrowthBound A τ M ω)
    (hA2_jac : HasJacobianBoundOn D g g' L)
    (hA5 : neumannThresholdS n A τ M L ω < 1)
    (hA6 : HasHessianBoundOn D g g' g'' Hbar)
    (hu : IsAdmissibleControl τ u)
    (hx₀ : TrajectoryInDomain D x₀)
    (hr : 0 < r)
    (hball : Metric.closedBall x₀ r ⊆ {x : TrajSpace n τ | TrajectoryInDomain D x})
    (hρ₂_pos : 0 < newtonBoundRho2 n A τ Hbar M ω)
    (hh : newtonKantorovichH A g u x₀ M L Hbar ω ≤ 1 / 2)
    (hr₀ : newtonRadiusR0 (newtonKantorovichH A g u x₀ M L Hbar ω)
      (newtonEta A g u x₀ M L ω) ≤ r)
    (hcont₀ : Continuous (fun s ↦ g' (trajAt hτ x₀ s)))
    (hM₀ : (variationalMatrix hτ A g' x₀).det ≠ 0) :
    HasKantorovichConditionOn (Metric.closedBall x₀ r) x₀
      (periodicDefectDerivEquiv hτ A hA1 hcont₀ hM₀)
      (newtonEta A g u x₀ M L ω)
      (newtonK n A τ M L Hbar ω)
      (periodicDefectOperator hτ A g u) := by
  rcases hasExpGrowthBound_iff.mp hA2_exp with ⟨hM, hω, hexp⟩
  have hL : 0 ≤ L := (hasJacobianBoundOn_iff.mp hA2_jac).1
  have hρ₁_ge : 1 ≤ newtonBoundRho1 n A τ M L ω :=
    one_le_newtonBoundRho1 n A hτ hL hM hω hA5
  have hρ₁_pos : 0 < newtonBoundRho1 n A τ M L ω := by linarith
  have hg_cont : ContinuousOn g (Set.range x₀) :=
    hA2_jac.continuousOn_nonlinearity.mono fun _ ⟨t, ht⟩ ↦ ht ▸ trajectoryInDomain_iff.mp hx₀ t
  have hρ₀_nn : 0 ≤ newtonBoundRho0 A g u x₀ M ω :=
    newtonBoundRho0_nonneg hτ A u hg_cont hM hω
  have hη_nn : 0 ≤ newtonEta A g u x₀ M L ω := by
    rw [newtonEta_def]
    exact mul_nonneg hρ₀_nn hρ₁_pos.le
  have hK_pos : 0 < newtonK n A τ M L Hbar ω := by
    rw [newtonK_def]
    exact mul_pos hρ₁_pos hρ₂_pos
  have hKη_eq : newtonK n A τ M L Hbar ω * newtonEta A g u x₀ M L ω =
      newtonKantorovichH A g u x₀ M L Hbar ω :=
    newtonK_mul_newtonEta A g u x₀ M L Hbar ω
  have hKη_le : newtonK n A τ M L Hbar ω * newtonEta A g u x₀ M L ω ≤ 1 / 2 :=
    hKη_eq.le.trans hh
  have hr₀_eq : kantorovichSmallerRoot (newtonEta A g u x₀ M L ω)
      (newtonK n A τ M L Hbar ω) =
      newtonRadiusR0 (newtonKantorovichH A g u x₀ M L Hbar ω) (newtonEta A g u x₀ M L ω) := by
    rw [← hKη_eq]
    exact (newtonRadiusR0_eq_kantorovichSmallerRoot hη_nn hK_pos).symm
  have hinv_norm : ‖periodicDefectDerivInvCLM hτ A g' x₀‖ ≤ newtonBoundRho1 n A τ M L ω :=
    norm_periodicDefectDerivInvCLM_le hτ hL hM hω A hA1 hexp hcont₀
      (norm_g'_trajAt_le_of_mem hτ hA2_jac hx₀) hA5
  refine ⟨convex_closedBall x₀ r, Metric.mem_closedBall_self hr.le, hη_nn, hK_pos, hKη_le, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hr₀_eq]
    exact Metric.closedBall_subset_closedBall hr₀
  · intro x hx
    exact (hasFDerivAt_periodicDefectOperator hτ hD_open hA1 hA2_jac hu (hball hx)).differentiableAt
  · rw [periodicDefectDerivEquiv_toCLM]
    exact (hasFDerivAt_periodicDefectOperator hτ hD_open hA1 hA2_jac hu hx₀).fderiv
  · rw [← ContinuousLinearEquiv.coe_coe, periodicDefectDerivEquiv_symm_toCLM, newtonEta_def]
    calc ‖periodicDefectDerivInvCLM hτ A g' x₀ (periodicDefectOperator hτ A g u x₀)‖
        ≤ ‖periodicDefectDerivInvCLM hτ A g' x₀‖ * ‖periodicDefectOperator hτ A g u x₀‖ :=
          (periodicDefectDerivInvCLM hτ A g' x₀).le_opNorm _
      _ ≤ newtonBoundRho1 n A τ M L ω * newtonBoundRho0 A g u x₀ M ω :=
          mul_le_mul hinv_norm
            (norm_periodicDefectOperator_le_newtonBoundRho0 hτ hA1 hA2_exp hg_cont hu)
            (norm_nonneg _) hρ₁_pos.le
      _ = newtonBoundRho0 A g u x₀ M ω * newtonBoundRho1 n A τ M L ω := mul_comm _ _
  · intro x hx y hy
    have hfx : fderiv ℝ (periodicDefectOperator hτ A g u) x = periodicDefectDerivCLM hτ A g' x :=
      (hasFDerivAt_periodicDefectOperator hτ hD_open hA1 hA2_jac hu (hball hx)).fderiv
    have hfy : fderiv ℝ (periodicDefectOperator hτ A g u) y = periodicDefectDerivCLM hτ A g' y :=
      (hasFDerivAt_periodicDefectOperator hτ hD_open hA1 hA2_jac hu (hball hy)).fderiv
    rw [periodicDefectDerivEquiv_symm_toCLM, hfx, hfy, newtonK_def]
    have hsub := norm_periodicDefectDerivCLM_sub_le hτ hD_open hA1 hA2_exp hA6
      (convex_closedBall x₀ r) hball hx hy
    calc ‖(periodicDefectDerivInvCLM hτ A g' x₀).comp
            (periodicDefectDerivCLM hτ A g' y - periodicDefectDerivCLM hτ A g' x)‖
        ≤ ‖periodicDefectDerivInvCLM hτ A g' x₀‖ *
            ‖periodicDefectDerivCLM hτ A g' y - periodicDefectDerivCLM hτ A g' x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ newtonBoundRho1 n A τ M L ω * (newtonBoundRho2 n A τ Hbar M ω * ‖y - x‖) :=
          mul_le_mul hinv_norm hsub (norm_nonneg _) hρ₁_pos.le
      _ = (newtonBoundRho1 n A τ M L ω * newtonBoundRho2 n A τ Hbar M ω) * ‖y - x‖ := by ring

/-! ### Part 4: Theorem 3.4 -/

private lemma quadratic_rate_eq_paper_form (h η : ℝ) (k : ℕ) :
    (2 * h) ^ (2 ^ k - 1) * (2 * η / (2 : ℝ) ^ k) =
      (2 : ℝ) ^ (1 - (k : ℤ)) * (2 * h) ^ (2 ^ k - 1) * η := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  rw [zpow_sub₀ h2ne, zpow_one, zpow_natCast]
  ring

/-- Under the hypotheses of Theorem 3.4, every classical Newton iterate remains inside
$\overline{B_{r_0}(x^{(0)})} \subseteq X_D$ and satisfies the exact recurrence (3.3). -/
theorem periodicClassicalNewtonSeq_succ_of_kantorovich {n : ℕ} {τ M ω L Hbar r : ℝ}
    (hτ : 0 ≤ τ) {A : Matrix (Fin n) (Fin n) ℝ} {D : Set (StateVec n)} (hD_open : IsOpen D)
    {g : StateVec n → StateVec n} {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n}
    {u : ℝ → StateVec n} {x₀ : TrajSpace n τ}
    (hA1 : HasNonresonantPeriod A τ)
    (hA2_exp : HasExpGrowthBound A τ M ω)
    (hA2_jac : HasJacobianBoundOn D g g' L)
    (hA5 : neumannThresholdS n A τ M L ω < 1)
    (hA6 : HasHessianBoundOn D g g' g'' Hbar)
    (hu : IsAdmissibleControl τ u)
    (hx₀ : TrajectoryInDomain D x₀)
    (hr : 0 < r)
    (hball : Metric.closedBall x₀ r ⊆ {x : TrajSpace n τ | TrajectoryInDomain D x})
    (hρ₂_pos : 0 < newtonBoundRho2 n A τ Hbar M ω)
    (hh : newtonKantorovichH A g u x₀ M L Hbar ω ≤ 1 / 2)
    (hr₀ : newtonRadiusR0 (newtonKantorovichH A g u x₀ M L Hbar ω)
      (newtonEta A g u x₀ M L ω) ≤ r) (k : ℕ) :
    periodicClassicalNewtonSeq hτ A g u x₀ (k + 1) =
      periodicClassicalNewtonSeq hτ A g u x₀ k -
        periodicDefectDerivInvCLM hτ A g' (periodicClassicalNewtonSeq hτ A g u x₀ k)
          (periodicDefectOperator hτ A g u (periodicClassicalNewtonSeq hτ A g u x₀ k)) := by
  rcases hasExpGrowthBound_iff.mp hA2_exp with ⟨hM, hω, hexp⟩
  have hL : 0 ≤ L := (hasJacobianBoundOn_iff.mp hA2_jac).1
  have hcont₀ := continuous_g'_trajAt_of_mem hτ hA2_jac hx₀
  have hM₀ : (variationalMatrix hτ A g' x₀).det ≠ 0 :=
    det_variationalMatrix_ne_zero hτ hL hM hω A hA1 hexp hcont₀
      (norm_g'_trajAt_le_of_mem hτ hA2_jac hx₀) hA5
  have hK := hasKantorovichConditionOn_periodicDefectOperator hτ hD_open hA1 hA2_exp hA2_jac hA5
    hA6 hu hx₀ hr hball hρ₂_pos hh hr₀ hcont₀ hM₀
  have hxk_ball : periodicClassicalNewtonSeq hτ A g u x₀ k ∈ Metric.closedBall x₀ r :=
    hK.closedBall_subset (hK.newtonIter_mem_closedBall k)
  have hxk_dom : TrajectoryInDomain D (periodicClassicalNewtonSeq hτ A g u x₀ k) := hball hxk_ball
  have hcont_k := continuous_g'_trajAt_of_mem hτ hA2_jac hxk_dom
  have hMk : (variationalMatrix hτ A g' (periodicClassicalNewtonSeq hτ A g u x₀ k)).det ≠ 0 :=
    det_variationalMatrix_ne_zero hτ hL hM hω A hA1 hexp hcont_k
      (norm_g'_trajAt_le_of_mem hτ hA2_jac hxk_dom) hA5
  exact periodicClassicalNewtonSeq_succ hτ hD_open hA1 hA2_jac hu x₀ k hxk_dom hMk

/-- **Theorem 3.4**: under assumptions $(A1)$, $(A2)$, $(A5)$, and $(A6)$ on an
open domain $D \subseteq \mathbb{R}^n$, given $x^{(0)} \in X_D$, $u \in L^\infty([0, \tau];
\mathbb{R}^n)$, and $r > 0$ with $\overline{B_r(x^{(0)})} \subseteq X_D$ such that
$h = \rho_0(x^{(0)}, u) \rho_1^2 \rho_2 \le 1/2$ and $r_0 \le r$ (with $\rho_2 > 0$):
1. There exists $x^* \in \overline{B_{r_0}(x^{(0)})}$ with $P(x^*) = 0$, which is a $\tau$-periodic
   Carathéodory solution of (1.1)–(1.2).
2. Both the classical Newton sequence (3.3) and the modified Newton sequence (3.2) converge to
   $x^*$ as $k \to \infty$.
3. The classical Newton iterates satisfy the quadratic error bound (3.18):
   $\|\tilde x^{(k)} - x^*\| \le 2^{1-k} (2h)^{2^k - 1} \eta$.
4. The modified Newton iterates satisfy the geometric error bound (3.19):
   $\|x^{(k)} - x^*\| \le (1 - \sqrt{1 - 2h})^{k+1} / (\rho_1 \rho_2)$, and for $h > 0$,
   $\|x^{(k)} - x^*\| \le (\eta / h) (1 - \sqrt{1 - 2h})^{k+1}$.
5. If $h < 1/2$, then $x^*$ is the unique zero of $P$ in
   $B_r(x^{(0)}) \cap B_{(1 + \sqrt{1 - 2h}) / (\rho_1 \rho_2)}(x^{(0)})$ (which remains
   non-degenerate with radius $2 / (\rho_1 \rho_2) > 0$ even when $h = 0$), and whenever
   $0 < h < 1/2$, $x^*$ is the unique zero of $P$ in $B_r(x^{(0)}) \cap B_{r_1}(x^{(0)})$;
   if $h = 1/2$, then $x^*$ is the unique zero of $P$ in $\overline{B_{r_0}(x^{(0)})}$. -/
theorem newton_kantorovich_periodic {n : ℕ} {τ M ω L Hbar r : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} {D : Set (StateVec n)} (hD_open : IsOpen D)
    {g : StateVec n → StateVec n} {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n}
    {u : ℝ → StateVec n} {x₀ : TrajSpace n τ}
    (hA1 : HasNonresonantPeriod A τ)
    (hA2_exp : HasExpGrowthBound A τ M ω)
    (hA2_jac : HasJacobianBoundOn D g g' L)
    (hA5 : neumannThresholdS n A τ M L ω < 1)
    (hA6 : HasHessianBoundOn D g g' g'' Hbar)
    (hu : IsAdmissibleControl τ u)
    (hx₀ : TrajectoryInDomain D x₀)
    (hr : 0 < r)
    (hball : Metric.closedBall x₀ r ⊆ {x : TrajSpace n τ | TrajectoryInDomain D x})
    (hρ₂_pos : 0 < newtonBoundRho2 n A τ Hbar M ω)
    (hh : newtonKantorovichH A g u x₀ M L Hbar ω ≤ 1 / 2)
    (hr₀ : newtonRadiusR0 (newtonKantorovichH A g u x₀ M L Hbar ω)
      (newtonEta A g u x₀ M L ω) ≤ r) :
    ∃ x_star ∈ Metric.closedBall x₀
        (newtonRadiusR0 (newtonKantorovichH A g u x₀ M L Hbar ω) (newtonEta A g u x₀ M L ω)),
      periodicDefectOperator hτ A g u x_star = 0 ∧
      IsCaratheodorySolution hτ A g u x_star ∧
      SatisfiesPeriodicBC hτ x_star ∧
      Tendsto (periodicClassicalNewtonSeq hτ A g u x₀) atTop (𝓝 x_star) ∧
      Tendsto (periodicModifiedNewtonSeq hτ A g g' u x₀) atTop (𝓝 x_star) ∧
      (∀ k : ℕ, ‖periodicClassicalNewtonSeq hτ A g u x₀ k - x_star‖ ≤
        (2 : ℝ) ^ (1 - (k : ℤ)) *
          (2 * newtonKantorovichH A g u x₀ M L Hbar ω) ^ (2 ^ k - 1) *
          newtonEta A g u x₀ M L ω) ∧
      (∀ k : ℕ, ‖periodicModifiedNewtonSeq hτ A g g' u x₀ k - x_star‖ ≤
        (1 - Real.sqrt (1 - 2 * newtonKantorovichH A g u x₀ M L Hbar ω)) ^ (k + 1) /
          (newtonBoundRho1 n A τ M L ω * newtonBoundRho2 n A τ Hbar M ω)) ∧
      (0 < newtonKantorovichH A g u x₀ M L Hbar ω →
        ∀ k : ℕ, ‖periodicModifiedNewtonSeq hτ A g g' u x₀ k - x_star‖ ≤
          (newtonEta A g u x₀ M L ω / newtonKantorovichH A g u x₀ M L Hbar ω) *
            (1 - Real.sqrt (1 - 2 * newtonKantorovichH A g u x₀ M L Hbar ω)) ^ (k + 1)) ∧
      (newtonKantorovichH A g u x₀ M L Hbar ω < 1 / 2 →
        ∀ y : TrajSpace n τ,
          y ∈ Metric.ball x₀ r →
          y ∈ Metric.ball x₀
            ((1 + Real.sqrt (1 - 2 * newtonKantorovichH A g u x₀ M L Hbar ω)) /
              (newtonBoundRho1 n A τ M L ω * newtonBoundRho2 n A τ Hbar M ω)) →
          periodicDefectOperator hτ A g u y = 0 → y = x_star) ∧
      (0 < newtonKantorovichH A g u x₀ M L Hbar ω →
        newtonKantorovichH A g u x₀ M L Hbar ω < 1 / 2 →
        ∀ y : TrajSpace n τ,
          y ∈ Metric.ball x₀ r →
          y ∈ Metric.ball x₀
            (newtonRadiusR1 (newtonKantorovichH A g u x₀ M L Hbar ω)
              (newtonEta A g u x₀ M L ω)) →
          periodicDefectOperator hτ A g u y = 0 → y = x_star) ∧
      (newtonKantorovichH A g u x₀ M L Hbar ω = 1 / 2 →
        ∀ y : TrajSpace n τ,
          y ∈ Metric.closedBall x₀
            (newtonRadiusR0 (newtonKantorovichH A g u x₀ M L Hbar ω)
              (newtonEta A g u x₀ M L ω)) →
          periodicDefectOperator hτ A g u y = 0 → y = x_star) := by
  rcases hasExpGrowthBound_iff.mp hA2_exp with ⟨hM, hω, hexp⟩
  have hL : 0 ≤ L := (hasJacobianBoundOn_iff.mp hA2_jac).1
  have hcont₀ := continuous_g'_trajAt_of_mem hτ hA2_jac hx₀
  have hM₀ : (variationalMatrix hτ A g' x₀).det ≠ 0 :=
    det_variationalMatrix_ne_zero hτ hL hM hω A hA1 hexp hcont₀
      (norm_g'_trajAt_le_of_mem hτ hA2_jac hx₀) hA5
  have hK := hasKantorovichConditionOn_periodicDefectOperator hτ hD_open hA1 hA2_exp hA2_jac hA5
    hA6 hu hx₀ hr hball hρ₂_pos hh hr₀ hcont₀ hM₀
  set η := newtonEta A g u x₀ M L ω
  set K := newtonK n A τ M L Hbar ω
  set h := newtonKantorovichH A g u x₀ M L Hbar ω
  have hKη_eq : K * η = h := newtonK_mul_newtonEta A g u x₀ M L Hbar ω
  have hr₀_eq : kantorovichSmallerRoot η K = newtonRadiusR0 h η := by
    rw [← hKη_eq]
    exact (newtonRadiusR0_eq_kantorovichSmallerRoot hK.eta_nonneg hK.lip_pos).symm
  set x_star := kantorovichLimit (periodicDefectOperator hτ A g u) x₀
  have hx_star_ball : x_star ∈ Metric.closedBall x₀ (newtonRadiusR0 h η) := by
    rw [← hr₀_eq]
    exact hK.kantorovichLimit_mem_closedBall
  have hx_star_zero : periodicDefectOperator hτ A g u x_star = 0 := hK.apply_kantorovichLimit
  have hx_star_dom : TrajectoryInDomain D x_star :=
    hball (Metric.closedBall_subset_closedBall hr₀ hx_star_ball)
  have hint_star := hA2_jac.integrableOn_add_control hτ Set.Subset.rfl hx_star_dom hu
  have hsol_star :=
    (periodicDefectOperator_eq_zero_iff_periodic_solution hτ hA1 hint_star).mp hx_star_zero
  have hmod_eq : periodicModifiedNewtonSeq hτ A g g' u x₀ =
      modifiedNewtonIter (periodicDefectDerivEquiv hτ A hA1 hcont₀ hM₀)
        (periodicDefectOperator hτ A g u) x₀ :=
    funext (periodicModifiedNewtonSeq_eq_modifiedNewtonIter hτ A g u hA1 hcont₀ hM₀)
  refine ⟨x_star, hx_star_ball, hx_star_zero, hsol_star.1, hsol_star.2, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact hK.tendsto_newtonIter
  · rw [hmod_eq]
    exact tendsto_modifiedNewtonIter hK
  · intro k
    have hq := hK.norm_kantorovichLimit_sub_newtonIter_le_quadratic k
    rw [norm_sub_rev, hKη_eq, quadratic_rate_eq_paper_form h η k] at hq
    exact hq
  · intro k
    rw [hmod_eq]
    have hgeom := norm_modifiedNewtonIter_sub_kantorovichLimit_le_geom hK k
    have h2 : 2 * K * η = 2 * h := by rw [← hKη_eq]; ring
    rw [h2] at hgeom
    exact hgeom
  · intro hh_pos k
    rw [hmod_eq]
    have hp := norm_modifiedNewtonIter_sub_kantorovichLimit_le_paper hK (hKη_eq.symm ▸ hh_pos) k
    rwa [hKη_eq] at hp
  · intro _ y hy_r hy_rad hy_zero
    have hy_mem : y ∈ Metric.closedBall x₀ r := Metric.ball_subset_closedBall hy_r
    have hy_lt : ‖y - x₀‖ < kantorovichLargerRoot η K := by
      rw [kantorovichLargerRoot_def, show 2 * K * η = 2 * h by rw [← hKη_eq]; ring,
        show K = newtonBoundRho1 n A τ M L ω * newtonBoundRho2 n A τ Hbar M ω from
          newtonK_def n A τ M L Hbar ω]
      rwa [Metric.mem_ball, dist_eq_norm] at hy_rad
    exact hK.eq_kantorovichLimit_of_apply_eq_zero hy_mem hy_zero hy_lt
  · intro hh_pos _ y hy_r hy_r1 hy_zero
    have hy_mem : y ∈ Metric.closedBall x₀ r := Metric.ball_subset_closedBall hy_r
    have hy_lt : ‖y - x₀‖ < kantorovichLargerRoot η K := by
      rw [← hKη_eq] at hh_pos
      rw [← newtonRadiusR1_eq_kantorovichLargerRoot hh_pos hK.lip_pos, hKη_eq]
      rwa [Metric.mem_ball, dist_eq_norm] at hy_r1
    exact hK.eq_kantorovichLimit_of_apply_eq_zero hy_mem hy_zero hy_lt
  · intro hh_eq y hy_r0 hy_zero
    have hy_mem : y ∈ Metric.closedBall x₀ (kantorovichSmallerRoot η K) := by
      rwa [hr₀_eq]
    exact hK.eq_kantorovichLimit_of_mem_closedBall_of_mul_eq_half
      (hKη_eq.trans hh_eq) hy_mem hy_zero

end Papers.arxiv_2401_00310
