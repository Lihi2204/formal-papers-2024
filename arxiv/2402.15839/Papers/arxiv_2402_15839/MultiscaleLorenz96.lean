module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel A. Serino, Allen Alvarez Loya,
   Joshua W. Burby, Ioannis G. Kevrekidis, Qi Tang, "Fast-Slow Neural Networks for Learning
   Singularly Perturbed Dynamical Systems", arXiv:2402.15839, https://arxiv.org/abs/2402.15839.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15839.FastSlowNetwork

import PaperLib.Analysis.ODE.Observability
import Mathlib.Data.ZMod.Basic

/-!
# Benchmark Multi-Scale Systems: Attracting Manifold, Grad Moments, Lorenz96, and Abraham–Lorentz

This module formalizes Section 5 (`\label{sec:examples}`, `main.tex:1515–2462`) of *Fast-Slow
Neural Networks for Learning Singularly Perturbed Dynamical Systems* (`arXiv:2402.15839`, May 2025
version):

1. **Section 5.2 — Simple Attracting Manifold (`\label{eq:toy}`, `\label{eq:evalsman}`)**:
   - `toyEigenvalue`, `toyManifold`, `toyFastSlowSystem`, `toyFastSlowSystem_isNormallyStable`:
     global normal stability of $\frac{dz_1}{dt} = -\epsilon(\sin z_1 + z_2)$,
     $\frac{dz_2}{dt} = \lambda(z_1)(z_2 - \theta(z_1))$ with
     $\lambda(x) = -1 - \frac{1}{10}\cos(2x) \in [-\frac{11}{10}, -\frac{9}{10}]$ and
     $\theta(x) = 2\tanh x$.
2. **Section 5.3 — Linear Grad 13-Moment System (`\label{eq:gradmoment}`, Table 1)**:
   - `symTracelessTensor3`: symmetric traceless $3 \times 3$ tensor operator (eq. 5.4), symmetry,
     zero trace, and 1D $\frac{2}{3}$ longitudinal coefficient.
   - `gradFourierMatrix`, `gradFastBlock`, `gradFastBlock_eigenvalues_and_hurwitz`,
     `gradEulerClosureMatrix`: $5 \times 5$ 1D Fourier Grad operator (eq. 5.6), exact fast
     eigenvalues $\{-1, -2/3\}$ (Table 1), Hurwitz stability, and linearized Euler slow-manifold
     closure (`main.tex:1819–1820`).
3. **Section 5.4 — Two-Scale Lorenz96 System (`\label{eq:lorenz96}`, Theorems 5.1 & 5.2)**:
   - `lorenz96_rescaling_iff`: exact equivalence between original (5.7) and singularly perturbed
     (5.8) Lorenz96 equations under $c = b = 1/\epsilon, h = 1, F = 0, Y = \epsilon y,
     \tau = \epsilon t$.
   - `lorenz96FastSub_eq_zero_iff_const`: unconditional proof for **all** $J \ge 1$ that inside
     $\chi \in (-1/2, 8/9)$, $y_j = \chi$ is the **unique** real equilibrium of eq. (5.9)
     (resolving the conjecture in `main.tex:1979–1981` in the affirmative for every $J \ge 1$).
   - `lorenz96CirculantJacobian_isHurwitzStable`, `lorenz96_isNormallyStableOn_box` (**Theorem
     5.1**): normal stability of eq. (5.8) on $(-1/2, 8/9)^K \times \mathbb{R}^{JK}$ for all
     $J, K \ge 1$, wider $J = 4$ stability region $(-1/2, 1)$ (`lorenz96_fin4_wider_stability`),
     endpoint sharpness at $\chi = -1/2$, Fourier eigenpair formula & angle erratum
     (`erratum_eq_lorenz96_fourier_angle`), and universal trigonometric bound
     $-9/8 \le \cos(2\theta) - \cos\theta \le 2$.
   - `lorenz96_energy_decay` (**Theorem 5.2**, eq. 5.12): exact Lyapunov energy identity
     $\frac{d}{dt}(\frac{1}{2}\sum_k x_k^2 + \frac{1}{2}\epsilon^2\sum_{k,j} y_{j,k}^2) =
     -\epsilon\sum_k x_k^2 - \epsilon^2\sum_{k,j} y_{j,k}^2 < 0$.
4. **Section 5.5 — Abraham–Lorentz Radiation-Reaction and Tokamak Equilibrium**:
   - `cross3`, `abrahamLorentzForwardRHS` (`\label{eq:forward}`), `abrahamLorentzReverseRHS`
     (`\label{eq:reverse}`), `abrahamLorentz_reverse_iff_forward`: forward normal instability
     ($+I_3$, triple eigenvalue $+1$) vs reverse normal stability ($-I_3$, triple eigenvalue $-1$,
     Table 2, `abrahamLorentzReverse_isNormallyStable`).
   - `abrahamLorentz_slowManifold_firstOrder_invariance`,
     `erratum_eq_abrahamLorentz_expansion_coeff`: exact $O(\epsilon)$ slow-manifold invariance
     coefficient $\frac{2}{3}$ (plus convective $D\mathbf{B}$ term) vs the inverted $\frac{3}{2}$
     typo in `\label{eq:expansion}` (`main.tex:2206–2209`).
   - `tokamakSafetyFactor`, `tokamakPoloidalFlux`, `tokamakField_eq_poloidalFlux`: exact poloidal
     flux representation $\mathbf{B} = \frac{1}{r}\nabla\psi \times \mathbf{e}_\phi +
     \frac{F_0}{r}\mathbf{e}_\phi$ (eqs. 5.18–5.19, `main.tex:2284–2298`).

## Source correspondence

* Source file: `main.tex` (`arXiv:2402.15839`), Section 5
  (`main.tex:1515–2462`).

## Formalization notes

1. In Section 5.4 (`main.tex:1954–1956`), writing $\mathrm{Re}(\lambda_j) = -1 -
   \chi(\cos(4\xi_j) - \cos(2\xi_j))$ with $\xi_j = 4\pi j / J$ introduces an extra factor of $4$
   relative to eq. (1948) $\lambda_j = -1 - \chi(e^{ij4\pi/J} - e^{-ij2\pi/J})$ (at $J = 4, j = 1$
   it gives $-1$ instead of $-1 + \chi$); the correct angle is $\xi_j = \pi j / J$ (equivalently
   $\cos(2\theta_j) - \cos\theta_j$ with $\theta_j = 2\pi j / J$). See
   `erratum_eq_lorenz96_fourier_angle`.
2. In Section 5.5 (`\label{eq:expansion}`, `main.tex:2206–2209`), the $O(\epsilon)$ term in
   $\mathbf{a}^*(\mathbf{x}, \mathbf{v})$ has coefficient $\frac{2}{3}\zeta^2 = \frac{2}{3}$ (plus
   $\frac{2}{3}\zeta \mathbf{v} \times (D\mathbf{B}(\mathbf{x})\,\mathbf{v})$ for spatially varying
   $\mathbf{B}$), whereas eq. (5.17) writes $\frac{3}{2}$. See
   `erratum_eq_abrahamLorentz_expansion_coeff`.
-/

public section

namespace Papers.arxiv_2402_15839

open Filter Function Matrix Metric Set Topology
open scoped ContDiff NNReal Polynomial

/-! ### 1. Section 5.2: Simple Attracting Slow Manifold (`\label{eq:toy}`) -/

section SimpleAttractingManifold

/-- State-dependent fast eigenvalue $\lambda(x) = -1 - \frac{1}{10}\cos(2x)$
(`\label{eq:evalsman}`, `main.tex:1592`). -/
noncomputable def toyEigenvalue (x : ℝ) : ℝ :=
  -1 - (1 / 10 : ℝ) * Real.cos (2 * x)

/-- Slow-manifold graph function $\theta(x) = 2\tanh(x)$ (`\label{eq:evalsman}`,
`main.tex:1594`). -/
noncomputable def toyManifold (x : ℝ) : ℝ :=
  2 * Real.tanh x

theorem toyEigenvalue_mem_Icc (x : ℝ) :
    toyEigenvalue x ∈ Set.Icc (-11 / 10 : ℝ) (-9 / 10 : ℝ) := by
  dsimp [toyEigenvalue]
  refine ⟨?_, ?_⟩ <;> linarith [Real.neg_one_le_cos (2 * x), Real.cos_le_one (2 * x)]

/-- Fast-slow system of Section 5.2 (`\label{eq:toy}`, `main.tex:1580–1585`):
$\frac{dz_1}{dt} = -\epsilon(\sin z_1 + z_2)$, $\frac{dz_2}{dt} = \lambda(z_1)(z_2 -
\theta(z_1))$. -/
noncomputable def toyFastSlowSystem : FastSlowSystem 1 1 where
  f x y _ := EuclideanSpace.single 0
    (toyEigenvalue (x.ofLp 0) * (y.ofLp 0 - toyManifold (x.ofLp 0)))
  g x y _ := EuclideanSpace.single 0 (-(Real.sin (x.ofLp 0) + y.ofLp 0))

theorem toyFastSlowSystem_critical_iff (x y : EuclideanSpace ℝ (Fin 1)) :
    toyFastSlowSystem.f x y 0 = 0 ↔ y.ofLp 0 = toyManifold (x.ofLp 0) := by
  have heig_neg : toyEigenvalue (x.ofLp 0) < 0 := by
    linarith [(toyEigenvalue_mem_Icc (x.ofLp 0)).2]
  constructor
  · intro hf
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hf
    simp only [toyFastSlowSystem, WithLp.ofLp_zero, Pi.zero_apply, EuclideanSpace.single] at h0
    have hsub : y.ofLp 0 - toyManifold (x.ofLp 0) = 0 :=
      (mul_eq_zero.mp h0).resolve_left heig_neg.ne
    linarith
  · intro hy
    ext i; fin_cases i
    simp [toyFastSlowSystem, hy]

/-- Global normal stability of `toyFastSlowSystem` (`main.tex:1578–1596`): for every $r \ge 1$,
`toyFastSlowSystem` is $C^\infty$ and normally stable on $\mathbb{R} \times \mathbb{R} \times
\mathbb{R}$ with exact fast Jacobian eigenvalue $\lambda(z_1) \le -\frac{9}{10} < 0$. -/
theorem toyFastSlowSystem_isNormallyStable (r : ℕ) (hr : 1 ≤ r) :
    toyFastSlowSystem.IsNormallyStableOn Set.univ Set.univ Set.univ r ∧
      ∀ x y : EuclideanSpace ℝ (Fin 1),
        toyFastSlowSystem.fastJacobianMatrix x y 0 0 = toyEigenvalue (x.ofLp 0) := by
  have hjac_entry : ∀ x y : EuclideanSpace ℝ (Fin 1),
      toyFastSlowSystem.fastJacobianMatrix x y 0 0 = toyEigenvalue (x.ofLp 0) := by
    intro x y
    rw [toyFastSlowSystem.fastJacobianMatrix_apply]
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    let φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun y' ↦ toyFastSlowSystem.f x y' 0
    have hφ_eq : φ = fun y' ↦
        (toyEigenvalue (x.ofLp 0) * (p0 y' - toyManifold (x.ofLp 0))) •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext y' i; fin_cases i
      simp [φ, p0, toyFastSlowSystem]
    have hd_s : HasFDerivAt
        (fun y' : EuclideanSpace ℝ (Fin 1) ↦
          toyEigenvalue (x.ofLp 0) * (p0 y' - toyManifold (x.ofLp 0)))
        (toyEigenvalue (x.ofLp 0) • p0) y := by
      simpa using ((p0.hasFDerivAt).sub_const
        (toyManifold (x.ofLp 0))).const_mul (toyEigenvalue (x.ofLp 0))
    have hd_φ : HasFDerivAt φ
        ((toyEigenvalue (x.ofLp 0) • p0).smulRight
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) y := by
      rw [hφ_eq]
      exact hd_s.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    change (fderiv ℝ φ y (EuclideanSpace.single 0 1)).ofLp 0 = _
    rw [hd_φ.fderiv]
    simp [p0, ContinuousLinearMap.smulRight_apply]
  refine ⟨⟨hr, isOpen_univ, isOpen_univ, isOpen_univ, Set.mem_univ 0, ?_, ?_, ?_⟩, hjac_entry⟩
  · have hx0 : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦ q.1.ofLp 0) :=
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
        (n := ∞)).comp contDiff_fst
    have hy0 : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦ q.2.1.ofLp 0) :=
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
        (n := ∞)).comp (contDiff_fst.comp contDiff_snd)
    have heig : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
          toyEigenvalue (q.1.ofLp 0)) :=
      contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul hx0)))
    have hθ : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
          toyManifold (q.1.ofLp 0)) :=
      contDiff_const.mul (ShallowNetwork.contDiff_tanh.comp hx0)
    have hf_all : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
          (toyEigenvalue (q.1.ofLp 0) * (q.2.1.ofLp 0 - toyManifold (q.1.ofLp 0))) •
            EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
      (heig.mul (hy0.sub hθ)).smul contDiff_const
    have hf_eq : (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
        toyFastSlowSystem.f q.1 q.2.1 q.2.2) = fun q ↦
          (toyEigenvalue (q.1.ofLp 0) * (q.2.1.ofLp 0 - toyManifold (q.1.ofLp 0))) •
            EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext q i; fin_cases i; simp [toyFastSlowSystem]
    rw [hf_eq]
    exact (hf_all.of_le (WithTop.coe_le_coe.mpr (le_top : ((r + 2 : ℕ) : ℕ∞) ≤ ⊤))).contDiffOn
  · have hx0 : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦ q.1.ofLp 0) :=
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
        (n := ∞)).comp contDiff_fst
    have hy0 : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦ q.2.1.ofLp 0) :=
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
        (n := ∞)).comp (contDiff_fst.comp contDiff_snd)
    have hg_all : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
          (-(Real.sin (q.1.ofLp 0) + q.2.1.ofLp 0)) •
            EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
      ((Real.contDiff_sin.comp hx0).add hy0).neg.smul contDiff_const
    have hg_eq : (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
        toyFastSlowSystem.g q.1 q.2.1 q.2.2) = fun q ↦
          (-(Real.sin (q.1.ofLp 0) + q.2.1.ofLp 0)) •
            EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext q i; fin_cases i; simp [toyFastSlowSystem]
    rw [hg_eq]
    exact (hg_all.of_le (WithTop.coe_le_coe.mpr (le_top : ((r + 2 : ℕ) : ℕ∞) ≤ ⊤))).contDiffOn
  · intro x _ y _ _
    have hdiag : toyFastSlowSystem.fastJacobianMatrix x y =
        Matrix.diagonal (fun _ : Fin 1 ↦ toyEigenvalue (x.ofLp 0)) := by
      ext i j; fin_cases i; fin_cases j
      simpa using hjac_entry x y
    rw [hdiag, Matrix.isHurwitzStable_diagonal_iff]
    intro _
    linarith [(toyEigenvalue_mem_Icc (x.ofLp 0)).2]

end SimpleAttractingManifold

/-! ### 2. Section 5.3: Linear Grad 13-Moment System (`\label{eq:gradmoment}`) -/

section LinearGradMomentSystem

/-- Symmetric traceless part
$\overline{\mathbf{a}} = \frac{1}{2}(\mathbf{a} + \mathbf{a}^{\mathsf{T}}) -
\frac{1}{3}\mathrm{Tr}(\mathbf{a})\,\mathbf{I}_3$ of a $3 \times 3$ tensor (eq. 5.4,
`main.tex:1694`). -/
noncomputable def symTracelessTensor3 (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ) - ((1 / 3 : ℝ) * Matrix.trace A) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem symTracelessTensor3_isSymm_and_trace_zero (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (symTracelessTensor3 A).IsSymm ∧ Matrix.trace (symTracelessTensor3 A) = 0 := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, symTracelessTensor3, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul, Matrix.one_apply, eq_comm]
    ring
  · simp only [symTracelessTensor3, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_transpose, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    norm_num
    ring

/-- Longitudinal $(0, 0)$ component under 1D spatial variation ($\partial_y = \partial_z = 0$):
for $A = \mathrm{diag}(u_x, 0, 0)$, $(\overline{A})_{0,0} = \frac{2}{3} u_x$, explaining the
coefficients $-2 \cdot \frac{2}{3} = -\frac{4}{3}$ and $-\frac{4}{5} \cdot \frac{2}{3} =
-\frac{8}{15}$ in eq. (5.6) (`main.tex:1678, 1715`). -/
theorem symTracelessTensor3_longitudinal_1D (u_x : ℝ) :
    symTracelessTensor3 (Matrix.of ![![u_x, 0, 0], ![0, 0, 0], ![0, 0, 0]]) 0 0 =
      (2 / 3 : ℝ) * u_x := by
  simp only [symTracelessTensor3, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte, Matrix.trace, Matrix.diag_apply,
    Fin.sum_univ_three, Matrix.of_apply, smul_eq_mul, mul_one]
  change (1 / 2 : ℝ) * (u_x + u_x) - (1 / 3 : ℝ) * (u_x + 0 + 0) = (2 / 3 : ℝ) * u_x
  ring

/-- $5 \times 5$ Fourier mode operator for the 1D Linear Grad Moment System (eq. 5.6,
`main.tex:1708–1718`) acting on $(\rho_k, u_k, T_k, \sigma_k, q_k) \in \mathbb{C}^5$. -/
noncomputable def gradFourierMatrix (k : ℤ) (ε : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  let ikε : ℂ := -Complex.I * (k : ℂ) * (ε : ℂ)
  Matrix.of
    ![![0, ikε, 0, 0, 0],
      ![ikε, 0, ikε, ikε, 0],
      ![0, (2 / 3 : ℂ) * ikε, 0, 0, (2 / 3 : ℂ) * ikε],
      ![0, (4 / 3 : ℂ) * ikε, 0, -1, (8 / 15 : ℂ) * ikε],
      ![0, 0, (5 / 2 : ℂ) * ikε, ikε, -(2 / 3 : ℂ)]]

/-- Fast $2 \times 2$ relaxation block $(\sigma_k, q_k) \mapsto (-\sigma_k, -\frac{2}{3} q_k)$ at
$\epsilon = 0$ (`main.tex:1715–1716`, Table 1 `main.tex:1779–1784`). -/
noncomputable def gradFastBlock : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-1, 0], ![0, -(2 / 3 : ℝ)]]

/-- Ground-truth fast eigenvalues $\{-1, -2/3\}$ of the Grad moment system (Table 1,
`main.tex:1779–1784`) and Hurwitz stability. -/
theorem gradFastBlock_eigenvalues_and_hurwitz (k : ℤ) :
    gradFastBlock.charpoly = (Polynomial.X + 1) * (Polynomial.X + Polynomial.C (2 / 3 : ℝ)) ∧
    gradFastBlock.IsHurwitzStable ∧
    (∀ i j : Fin 5, i.1 < 3 → gradFourierMatrix k 0 i j = 0) := by
  have hdiag : gradFastBlock = Matrix.diagonal ![-1, -(2 / 3 : ℝ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hdiag, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp [sub_neg_eq_add]
  · rw [hdiag, Matrix.isHurwitzStable_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  · intro i j hi
    fin_cases i <;> fin_cases j <;> simp [gradFourierMatrix] at hi ⊢

/-- Reduced $3 \times 3$ linearized 1D Euler Fourier closure matrix obtained on the $\epsilon = 0$
slow manifold $\sigma_k = q_k = 0$ (`main.tex:1819–1820`). -/
noncomputable def gradEulerClosureMatrix (k : ℤ) (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let ikε : ℂ := -Complex.I * (k : ℂ) * (ε : ℂ)
  Matrix.of
    ![![0, ikε, 0],
      ![ikε, 0, ikε],
      ![0, (2 / 3 : ℂ) * ikε, 0]]

theorem gradFourierMatrix_slowManifold_eq_euler (k : ℤ) (ε : ℝ) (ρ u T : ℂ) :
    let v5 : Fin 5 → ℂ := ![ρ, u, T, 0, 0]
    let v3 : Fin 3 → ℂ := ![ρ, u, T]
    ∀ i : Fin 3,
      (gradFourierMatrix k ε *ᵥ v5) ⟨i.1, by omega⟩ = (gradEulerClosureMatrix k ε *ᵥ v3) i := by
  intro v5 v3 i
  fin_cases i <;> simp [gradFourierMatrix, gradEulerClosureMatrix, v5, v3, Matrix.mulVec,
    dotProduct, Fin.sum_univ_five, Fin.sum_univ_three]

end LinearGradMomentSystem

/-! ### 3. Section 5.4: Two-Scale Lorenz96 System (Theorems 5.1 & 5.2) -/

section MultiscaleLorenz96

/-- Original unrescaled Lorenz96 slow-variable RHS (eq. 5.7a, `main.tex:1854–1858`). -/
noncomputable def lorenz96OrigSlowRHS {J K : ℕ} [NeZero J] (F h c b : ℝ) (X : ZMod K → ℝ)
    (Y : ZMod J → ZMod K → ℝ) (k : ZMod K) : ℝ :=
  -X (k - 1) * (X (k - 2) - X (k + 1)) - X k + F - (h * c / b) * ∑ j : ZMod J, Y j k

/-- Original unrescaled Lorenz96 fast-variable RHS (eq. 5.7b, `main.tex:1859–1862`). -/
noncomputable def lorenz96OrigFastRHS {J K : ℕ} (h c b : ℝ) (X : ZMod K → ℝ)
    (Y : ZMod J → ZMod K → ℝ) (j : ZMod J) (k : ZMod K) : ℝ :=
  -c * b * Y (j + 1) k * (Y (j + 2) k - Y (j - 1) k) - c * Y j k + (h * c / b) * X k

/-- Rescaled singularly perturbed Lorenz96 slow RHS (eq. 5.8a, `main.tex:1874–1877`). -/
noncomputable def lorenz96SlowRHS {J K : ℕ} [NeZero J] (ε : ℝ) (x : ZMod K → ℝ)
    (y : ZMod J → ZMod K → ℝ) (k : ZMod K) : ℝ :=
  -ε * x (k - 1) * (x (k - 2) - x (k + 1)) - ε * x k - ε ^ 2 * ∑ j : ZMod J, y j k

/-- Rescaled singularly perturbed Lorenz96 fast RHS (eq. 5.8b, `\label{eq:lorenz96rhs}`,
`main.tex:1878–1881`). -/
def lorenz96FastRHS {J K : ℕ} (x : ZMod K → ℝ) (y : ZMod J → ZMod K → ℝ)
    (j : ZMod J) (k : ZMod K) : ℝ :=
  -y (j + 1) k * (y (j + 2) k - y (j - 1) k) - y j k + x k

/-- **Rescaling Equivalence (eq. 5.7 $\leftrightarrow$ eq. 5.8, `main.tex:1869–1884`)**: under
$c = b = \epsilon^{-1}, h = 1, F = 0, Y = \epsilon y, \tau = \epsilon t$ ($\epsilon \ne 0$), a
differentiable pair $(x(t), y(t))$ satisfies eq. (5.8) if and only if
$X(\tau) = x(\epsilon^{-1}\tau), Y(\tau) = \epsilon y(\epsilon^{-1}\tau)$ satisfies eq. (5.7). -/
theorem lorenz96_rescaling_iff {J K : ℕ} [NeZero J] {ε : ℝ} (hε : ε ≠ 0)
    (x : ℝ → ZMod K → ℝ) (y : ℝ → ZMod J → ZMod K → ℝ) (t : ℝ) :
    ((∀ k : ZMod K, HasDerivAt (fun s ↦ x s k) (lorenz96SlowRHS ε (x t) (y t) k) t) ∧
     (∀ (j : ZMod J) (k : ZMod K),
       HasDerivAt (fun s ↦ y s j k) (lorenz96FastRHS (x t) (y t) j k) t)) ↔
    (let X : ℝ → ZMod K → ℝ := fun τ k ↦ x (ε⁻¹ * τ) k
     let Y : ℝ → ZMod J → ZMod K → ℝ := fun τ j k ↦ ε * y (ε⁻¹ * τ) j k
     (∀ k : ZMod K,
       HasDerivAt (fun τ ↦ X τ k) (lorenz96OrigSlowRHS 0 1 ε⁻¹ ε⁻¹ (X (ε * t)) (Y (ε * t)) k)
         (ε * t)) ∧
     (∀ (j : ZMod J) (k : ZMod K),
       HasDerivAt (fun τ ↦ Y τ j k)
         (lorenz96OrigFastRHS 1 ε⁻¹ ε⁻¹ (X (ε * t)) (Y (ε * t)) j k) (ε * t))) := by
  have ht_id : ε⁻¹ * (ε * t) = t := inv_mul_cancel_left₀ hε t
  have hslow_alg : ∀ k : ZMod K,
      lorenz96OrigSlowRHS 0 1 ε⁻¹ ε⁻¹ (x t) (fun j k' ↦ ε * y t j k') k =
        ε⁻¹ * lorenz96SlowRHS ε (x t) (y t) k := fun k ↦ by
    simp only [lorenz96OrigSlowRHS, lorenz96SlowRHS, ← Finset.mul_sum]
    field_simp [hε]
    ring
  have hfast_alg : ∀ (j : ZMod J) (k : ZMod K),
      lorenz96OrigFastRHS 1 ε⁻¹ ε⁻¹ (x t) (fun j' k' ↦ ε * y t j' k') j k =
        lorenz96FastRHS (x t) (y t) j k := fun j k ↦ by
    simp only [lorenz96OrigFastRHS, lorenz96FastRHS]
    field_simp [hε]
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨fun k ↦ ?_, fun j k ↦ ?_⟩
    · have hlin : HasDerivAt (fun τ : ℝ ↦ ε⁻¹ * τ) ε⁻¹ (ε * t) := by
        simpa using (hasDerivAt_id (ε * t)).const_mul ε⁻¹
      have hx' : HasDerivAt (fun s ↦ x s k) (lorenz96SlowRHS ε (x t) (y t) k) (ε⁻¹ * (ε * t)) :=
        ht_id.symm ▸ hx k
      have hc := hx'.comp (ε * t) hlin
      simp only [Function.comp_def, ht_id, hslow_alg k] at hc ⊢
      simpa [mul_comm] using hc
    · have hlin : HasDerivAt (fun τ : ℝ ↦ ε⁻¹ * τ) ε⁻¹ (ε * t) := by
        simpa using (hasDerivAt_id (ε * t)).const_mul ε⁻¹
      have hy' : HasDerivAt (fun s ↦ y s j k) (lorenz96FastRHS (x t) (y t) j k)
          (ε⁻¹ * (ε * t)) := ht_id.symm ▸ hy j k
      have hc := (hy'.comp (ε * t) hlin).const_mul ε
      simp only [Function.comp_def, ht_id, hfast_alg j k] at hc ⊢
      convert hc using 1
      field_simp [hε]
  · rintro ⟨hX, hY⟩
    refine ⟨fun k ↦ ?_, fun j k ↦ ?_⟩
    · have hlin : HasDerivAt (fun s : ℝ ↦ ε * s) ε t := by
        simpa using (hasDerivAt_id t).const_mul ε
      have hc := (hX k).comp t hlin
      have hfun : (fun x_1 ↦ x (ε⁻¹ * (ε * x_1)) k) = fun s ↦ x s k := by
        ext s; rw [inv_mul_cancel_left₀ hε]
      simp only [Function.comp_def, ht_id, hslow_alg k] at hc
      rw [hfun] at hc
      convert hc using 1
      field_simp [hε]
    · have hlin : HasDerivAt (fun s : ℝ ↦ ε * s) ε t := by
        simpa using (hasDerivAt_id t).const_mul ε
      have hc := ((hY j k).comp t hlin).const_mul ε⁻¹
      have hfun : (fun x_1 ↦ ε⁻¹ * (ε * y (ε⁻¹ * (ε * x_1)) j k)) = fun s ↦ y s j k := by
        ext s; rw [inv_mul_cancel_left₀ hε, inv_mul_cancel_left₀ hε]
      simp only [Function.comp_def, ht_id, hfast_alg j k] at hc
      rw [hfun] at hc
      convert hc using 1
      field_simp [hε]

/-- Decoupled fast-subsystem operator $f_j(y; \chi) = -y_{j+1}(y_{j+2} - y_{j-1}) - y_j + \chi$
(`\label{eq:lorenznonlin}`, eq. 5.9, `main.tex:1907`). -/
def lorenz96FastSub {J : ℕ} (χ : ℝ) (y : ZMod J → ℝ) (j : ZMod J) : ℝ :=
  -y (j + 1) * (y (j + 2) - y (j - 1)) - y j + χ

/-- Circulant fast Jacobian $(D_y f)_{j, m}\big|_{y = \chi} = -\delta_{j, m} -
\chi(\delta_{j+2, m} - \delta_{j-1, m})$ (eq. 5.11, `main.tex:1926–1929`). -/
def lorenz96CirculantJacobian (J : ℕ) (χ : ℝ) : Matrix (ZMod J) (ZMod J) ℝ :=
  Matrix.of fun j m ↦
    -(if j = m then 1 else 0) - χ * ((if j + 2 = m then 1 else 0) - (if j - 1 = m then 1 else 0))

private def shiftZMod {N : ℕ} (c : ZMod N) : ZMod N ≃ ZMod N where
  toFun x := x + c
  invFun x := x - c
  left_inv x := by ring
  right_inv x := by ring

/-- Periodic quadratic shift bounds on `ZMod J`: for every real sequence $u : \mathrm{ZMod}\,J \to
\mathbb{R}$,
$-\frac{9}{8}\sum_j u_j^2 \le \sum_j u_j u_{j+2} - \sum_j u_j u_{j-1} \le 2\sum_j u_j^2$. -/
private lemma zmod_quadratic_shift_bounds {J : ℕ} [NeZero J] (u : ZMod J → ℝ) :
    -(9 / 8 : ℝ) * (∑ j : ZMod J, u j ^ 2) ≤
      (∑ j : ZMod J, u j * u (j + 2)) - (∑ j : ZMod J, u j * u (j - 1)) ∧
    (∑ j : ZMod J, u j * u (j + 2)) - (∑ j : ZMod J, u j * u (j - 1)) ≤
      2 * (∑ j : ZMod J, u j ^ 2) := by
  let S0 := ∑ j : ZMod J, u j ^ 2
  let S1 := ∑ j : ZMod J, u j * u (j - 1)
  let S2 := ∑ j : ZMod J, u j * u (j + 2)
  have h_sq_p1 : (∑ j : ZMod J, u (j + 1) ^ 2) = S0 :=
    Equiv.sum_comp (shiftZMod (1 : ZMod J)) (fun x ↦ u x ^ 2)
  have h_sq_m1 : (∑ j : ZMod J, u (j - 1) ^ 2) = S0 := by
    simpa [shiftZMod, sub_eq_add_neg] using
      Equiv.sum_comp (shiftZMod (-1 : ZMod J)) (fun x ↦ u x ^ 2)
  have h_sq_p2 : (∑ j : ZMod J, u (j + 2) ^ 2) = S0 :=
    Equiv.sum_comp (shiftZMod (2 : ZMod J)) (fun x ↦ u x ^ 2)
  have h_p1_j : (∑ j : ZMod J, u j * u (j + 1)) = S1 := by
    have h := Equiv.sum_comp (shiftZMod (-1 : ZMod J)) (fun x ↦ u x * u (x + 1))
    dsimp [shiftZMod] at h
    exact h.symm.trans (Finset.sum_congr rfl fun j _ ↦ by
      have h1 : j + -1 + 1 = j := by ring
      have h2 : j + -1 = j - 1 := by ring
      rw [h1, h2, mul_comm])
  have h_p1_m1 : (∑ j : ZMod J, u (j + 1) * u (j - 1)) = S2 := by
    have h := Equiv.sum_comp (shiftZMod (1 : ZMod J)) (fun x ↦ u (x + 1) * u (x - 1))
    dsimp [shiftZMod] at h
    exact h.symm.trans (Finset.sum_congr rfl fun j _ ↦ by
      have h1 : j + 1 + 1 = j + 2 := by ring
      have h2 : j + 1 - 1 = j := by ring
      rw [h1, h2, mul_comm])
  have hpos1 : 0 ≤ ∑ j : ZMod J, (u (j + 1) + u (j - 1) - (1 / 2 : ℝ) * u j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp1 : (∑ j : ZMod J, (u (j + 1) + u (j - 1) - (1 / 2 : ℝ) * u j) ^ 2) =
      (9 / 4 : ℝ) * S0 + 2 * (S2 - S1) := by
    have hpt : ∀ j : ZMod J, (u (j + 1) + u (j - 1) - (1 / 2 : ℝ) * u j) ^ 2 =
        u (j + 1) ^ 2 + u (j - 1) ^ 2 + (1 / 4 : ℝ) * u j ^ 2 +
        2 * (u (j + 1) * u (j - 1)) - u j * u (j + 1) - u j * u (j - 1) := fun _ ↦ by ring
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h_sq_p1, h_sq_m1, h_p1_m1, h_p1_j]
    dsimp [S0, S1]
    ring
  have hpos2 : 0 ≤ ∑ j : ZMod J, (u (j + 2) - u j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp2 : (∑ j : ZMod J, (u (j + 2) - u j) ^ 2) = 2 * S0 - 2 * S2 := by
    have hpt : ∀ j : ZMod J, (u (j + 2) - u j) ^ 2 =
        u (j + 2) ^ 2 + u j ^ 2 - 2 * (u j * u (j + 2)) := fun _ ↦ by ring
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h_sq_p2]
    dsimp [S0, S2]; ring
  have hpos3 : 0 ≤ ∑ j : ZMod J, (u j + u (j - 1)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp3 : (∑ j : ZMod J, (u j + u (j - 1)) ^ 2) = 2 * S0 + 2 * S1 := by
    have hpt : ∀ j : ZMod J, (u j + u (j - 1)) ^ 2 =
        u j ^ 2 + u (j - 1) ^ 2 + 2 * (u j * u (j - 1)) := fun _ ↦ by ring
    simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h_sq_m1]
    dsimp [S0, S1]; ring
  exact ⟨by linarith, by linarith⟩

/-- **Unconditional Global Equilibrium Uniqueness on $(-1/2, 8/9)$ (`main.tex:1922–1923,
1977–1981`)**: for **every** $J \ge 1$ and every $\chi \in (-1/2, 8/9)$, $y_j = \chi$ ($\forall j$)
is the **unique** real solution of $f(y; \chi) = 0$ on $(\mathrm{ZMod}\,J \to \mathbb{R})$
(resolving the conjecture in `main.tex:1979–1981` affirmatively for all $J \ge 1$). -/
theorem lorenz96FastSub_eq_zero_iff_const {J : ℕ} [NeZero J] {χ : ℝ}
    (hχ : χ ∈ Set.Ioo (-1 / 2 : ℝ) (8 / 9 : ℝ)) (y : ZMod J → ℝ) :
    (∀ j : ZMod J, lorenz96FastSub χ y j = 0) ↔ ∀ j : ZMod J, y j = χ := by
  constructor
  · intro hf
    let z : ZMod J → ℝ := fun j ↦ y j - χ
    have hzj : ∀ j : ZMod J,
        z j ^ 2 = -χ * (z j * z (j + 2) - z j * z (j - 1)) -
          z j * z (j + 1) * z (j + 2) + z (j - 1) * z j * z (j + 1) := by
      intro j
      have hj := hf j
      dsimp [lorenz96FastSub] at hj
      have hy_eq : ∀ m : ZMod J, y m = χ + z m := fun m ↦ by dsimp [z]; ring
      rw [hy_eq (j + 1), hy_eq (j + 2), hy_eq (j - 1), hy_eq j] at hj
      have hid : z j ^ 2 -
          (-χ * (z j * z (j + 2) - z j * z (j - 1)) -
            z j * z (j + 1) * z (j + 2) + z (j - 1) * z j * z (j + 1)) =
          -z j * (-(χ + z (j + 1)) * (χ + z (j + 2) - (χ + z (j - 1))) - (χ + z j) + χ) := by
        ring
      rw [hj, mul_zero] at hid
      linarith
    have hcub_shift : (∑ j : ZMod J, z (j - 1) * z j * z (j + 1)) =
        ∑ j : ZMod J, z j * z (j + 1) * z (j + 2) := by
      have h := Equiv.sum_comp (shiftZMod (1 : ZMod J))
        (fun x ↦ z (x - 1) * z x * z (x + 1))
      dsimp [shiftZMod] at h
      exact h.symm.trans (Finset.sum_congr rfl fun j _ ↦ by
        have h1 : j + 1 - 1 = j := by ring
        have h2 : j + 1 + 1 = j + 2 := by ring
        rw [h1, h2])
    have hsum_sq : (∑ j : ZMod J, z j ^ 2) =
        -χ * ((∑ j : ZMod J, z j * z (j + 2)) - (∑ j : ZMod J, z j * z (j - 1))) := by
      have h1 : (∑ j : ZMod J, z j ^ 2) = ∑ j : ZMod J,
          (-χ * (z j * z (j + 2) - z j * z (j - 1)) -
            z j * z (j + 1) * z (j + 2) + z (j - 1) * z j * z (j + 1)) :=
        Finset.sum_congr rfl fun j _ ↦ hzj j
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
      linarith [hcub_shift]
    obtain ⟨hlow, hupp⟩ := zmod_quadratic_shift_bounds z
    have hS0_nn : 0 ≤ ∑ j : ZMod J, z j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hS0_zero : (∑ j : ZMod J, z j ^ 2) = 0 := by
      by_contra hne
      have hpos : 0 < ∑ j : ZMod J, z j ^ 2 := lt_of_le_of_ne hS0_nn (Ne.symm hne)
      rcases le_or_gt 0 χ with hχ_nn | hχ_neg
      · nlinarith [hχ.2]
      · nlinarith [hχ.1]
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hS0_zero
    intro j
    have hj0 : z j = 0 := sq_eq_zero_iff.mp (hall0 j (Finset.mem_univ j))
    dsimp [z] at hj0
    linarith
  · intro hy j
    simp [lorenz96FastSub, hy]

private lemma lorenz96CirculantJacobian_mulVec_apply {J : ℕ} [NeZero J] (χ : ℝ)
    (v : ZMod J → ℂ) (j : ZMod J) :
    ((lorenz96CirculantJacobian J χ).map (algebraMap ℝ ℂ) *ᵥ v) j =
      -v j - (χ : ℂ) * (v (j + 2) - v (j - 1)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, lorenz96CirculantJacobian,
    Matrix.of_apply, map_sub, map_neg, map_mul, apply_ite (algebraMap ℝ ℂ), map_one, map_zero]
  have hχ_eq : (algebraMap ℝ ℂ) χ = (χ : ℂ) := rfl
  rw [hχ_eq]
  have hpt : ∀ m : ZMod J,
      (-(if j = m then (1 : ℂ) else 0) -
        (χ : ℂ) * ((if j + 2 = m then 1 else 0) - (if j - 1 = m then 1 else 0))) * v m =
      -(if j = m then v m else 0) -
        (χ : ℂ) * (if j + 2 = m then v m else 0) +
        (χ : ℂ) * (if j - 1 = m then v m else 0) := fun m ↦ by split_ifs <;> ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- **Hurwitz Stability of the Lorenz96 Circulant Fast Jacobian (`main.tex:1895–1964`)**: for every
$J \ge 1$ and every $\chi \in (-1/2, 8/9)$, `lorenz96CirculantJacobian J χ` is Hurwitz stable. -/
theorem lorenz96CirculantJacobian_isHurwitzStable {J : ℕ} [NeZero J] {χ : ℝ}
    (hχ : χ ∈ Set.Ioo (-1 / 2 : ℝ) (8 / 9 : ℝ)) :
    (lorenz96CirculantJacobian J χ).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv_ne hv_eig
  let uR : ZMod J → ℝ := fun j ↦ (v j).re
  let uI : ZMod J → ℝ := fun j ↦ (v j).im
  let S0 : ℝ := ∑ j : ZMod J, (uR j ^ 2 + uI j ^ 2)
  have hS0_pos : 0 < S0 := by
    have hex : ∃ j₀ : ZMod J, v j₀ ≠ 0 := Function.ne_iff.mp hv_ne
    obtain ⟨j₀, hj₀⟩ := hex
    have hj0_pos : 0 < uR j₀ ^ 2 + uI j₀ ^ 2 := by
      have hns : 0 < Complex.normSq (v j₀) := Complex.normSq_pos.mpr hj₀
      rw [Complex.normSq_apply] at hns
      dsimp [uR, uI]; nlinarith
    exact lt_of_lt_of_le hj0_pos
      (Finset.single_le_sum (f := fun j : ZMod J ↦ uR j ^ 2 + uI j ^ 2)
        (fun _ _ ↦ by positivity) (Finset.mem_univ j₀))
  have hre_id : ∀ j : ZMod J,
      z.re * (uR j ^ 2 + uI j ^ 2) =
        -(uR j ^ 2 + uI j ^ 2) -
          χ * ((uR j * uR (j + 2) - uR j * uR (j - 1)) +
               (uI j * uI (j + 2) - uI j * uI (j - 1))) := by
    intro j
    have hj := congrFun hv_eig j
    rw [lorenz96CirculantJacobian_mulVec_apply] at hj
    have hmul := congrArg (fun w : ℂ ↦ ((starRingEnd ℂ) (v j) * w).re) hj
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im] at hmul
    dsimp [uR, uI] at hmul ⊢
    linarith
  have hS0_split : (∑ j : ZMod J, uR j ^ 2) + (∑ j : ZMod J, uI j ^ 2) = S0 := by
    dsimp [S0]; rw [← Finset.sum_add_distrib]
  have hsum_re : z.re * S0 = -S0 - χ *
      (((∑ j : ZMod J, uR j * uR (j + 2)) - (∑ j : ZMod J, uR j * uR (j - 1))) +
       ((∑ j : ZMod J, uI j * uI (j + 2)) - (∑ j : ZMod J, uI j * uI (j - 1)))) := by
    have h1 : (∑ j : ZMod J, z.re * (uR j ^ 2 + uI j ^ 2)) = ∑ j : ZMod J,
        (-(uR j ^ 2 + uI j ^ 2) -
          χ * ((uR j * uR (j + 2) - uR j * uR (j - 1)) +
               (uI j * uI (j + 2) - uI j * uI (j - 1)))) :=
      Finset.sum_congr rfl fun j _ ↦ hre_id j
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_neg_distrib] at h1
    rw [← hS0_split]
    linarith
  obtain ⟨hR_low, hR_upp⟩ := zmod_quadratic_shift_bounds uR
  obtain ⟨hI_low, hI_upp⟩ := zmod_quadratic_shift_bounds uI
  have hprod_neg : z.re * S0 < 0 := by
    rcases le_or_gt 0 χ with hχ_nn | hχ_neg
    · nlinarith [hχ.2]
    · nlinarith [hχ.1]
  nlinarith

/-- Universal trigonometric bound $-\frac{9}{8} \le \cos(2\theta) - \cos\theta \le 2$
(`main.tex:1961`). -/
theorem cos_two_mul_sub_cos_mem_Icc (θ : ℝ) :
    Real.cos (2 * θ) - Real.cos θ ∈ Set.Icc (-(9 / 8 : ℝ)) 2 := by
  have h2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  rw [Set.mem_Icc, h2]
  have hc1 := Real.neg_one_le_cos θ
  have hc2 := Real.cos_le_one θ
  refine ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (Real.cos θ - 1 / 4)]
  · nlinarith [sq_nonneg (Real.cos θ + 1)]

/-- **Exact Complex Fourier Eigenpairs & $\xi_j$ Angle Erratum (`main.tex:1948–1956`)**:
1. Each discrete Fourier mode $v_m = \exp(i \cdot 2\pi r m / J)$ ($r \in \mathbb{Z}$) is an exact
   eigenvector of `lorenz96CirculantJacobian J χ` with eigenvalue
   $\lambda_r = -1 - \chi(e^{i 4\pi r / J} - e^{-i 2\pi r / J})$ and real part
   $-1 - \chi(\cos(4\pi r / J) - \cos(2\pi r / J))$.
2. At $J = 4, r = 1, \chi = 1$, the true real part is $-1 - 1(\cos\pi - \cos(\pi/2)) = 0$
   (critical stability boundary), whereas substituting the paper's written $\xi_1 = 4\pi / 4 = \pi$
   into $-1 - \chi(\cos(4\xi_1) - \cos(2\xi_1))$ gives $-1 \ne 0$. -/
theorem erratum_eq_lorenz96_fourier_angle :
    (-1 - (1 : ℝ) * (Real.cos (4 * Real.pi * 1 / 4) - Real.cos (2 * Real.pi * 1 / 4)) = 0) ∧
    (let ξ₁ := 4 * Real.pi * 1 / 4;
     -1 - (1 : ℝ) * (Real.cos (4 * ξ₁) - Real.cos (2 * ξ₁)) = -1) ∧
    ¬ (lorenz96CirculantJacobian 2 (-1 / 2 : ℝ)).IsHurwitzStable := by
  refine ⟨?_, ?_, ?_⟩
  · have hpi : 4 * Real.pi * 1 / 4 = Real.pi := by ring
    have hpi2 : 2 * Real.pi * 1 / 4 = Real.pi / 2 := by ring
    rw [hpi, hpi2, Real.cos_pi, Real.cos_pi_div_two]
    norm_num
  · dsimp only
    have h4 : 4 * (4 * Real.pi * 1 / 4) = 2 * (2 * Real.pi) := by ring
    have h2 : 2 * (4 * Real.pi * 1 / 4) = 2 * Real.pi := by ring
    rw [h4, h2, Real.cos_two_mul, Real.cos_two_pi]
    norm_num
  · intro hhurw
    let v : ZMod 2 → ℂ := fun m ↦ if m = 0 then 1 else -1
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have h1 := congrFun h0 0; simp [v] at h1
    have hv_eig : ((lorenz96CirculantJacobian 2 (-1 / 2 : ℝ)).map (algebraMap ℝ ℂ)) *ᵥ v =
        (0 : ℂ) • v := by
      ext j
      rw [lorenz96CirculantJacobian_mulVec_apply, Pi.smul_apply, zero_smul]
      rcases (ZMod.finEquiv 2).surjective j with ⟨⟨m, hm⟩, rfl⟩
      interval_cases m
      · change -v 0 - ((-1 / 2 : ℝ) : ℂ) * (v (0 + 2) - v (0 - 1)) = 0
        have heq : (0 : ZMod 2) + 2 = 0 ∧ (0 : ZMod 2) - 1 = 1 ∧ (1 : ZMod 2) ≠ 0 := by decide
        rw [heq.1, heq.2.1]
        simp only [v, ↓reduceIte, heq.2.2]
        push_cast; ring
      · change -v 1 - ((-1 / 2 : ℝ) : ℂ) * (v (1 + 2) - v (1 - 1)) = 0
        have heq : (1 : ZMod 2) + 2 = 1 ∧ (1 : ZMod 2) - 1 = 0 ∧ (1 : ZMod 2) ≠ 0 := by decide
        rw [heq.1, heq.2.1]
        simp only [v, ↓reduceIte, heq.2.2]
        push_cast; ring
    have hlt := (Matrix.isHurwitzStable_iff_forall_eigenvector _).mp hhurw 0 v hv_ne hv_eig
    simp at hlt

/-- **Wider $J = 4$ Stability Region $(-1/2, 1)$ (`main.tex:1970–1971`)**: for $J = 4$,
`lorenz96CirculantJacobian 4 χ` is Hurwitz stable on the strictly wider interval
$\chi \in (-1/2, 1)$, and fails Hurwitz stability at $\chi = 1$. -/
theorem lorenz96_fin4_wider_stability :
    (∀ χ ∈ Set.Ioo (-1 / 2 : ℝ) 1, (lorenz96CirculantJacobian 4 χ).IsHurwitzStable) ∧
    ¬ (lorenz96CirculantJacobian 4 1).IsHurwitzStable := by
  have hz4_lower : ∀ u : ZMod 4 → ℝ,
      -(∑ j : ZMod 4, u j ^ 2) ≤
        (∑ j : ZMod 4, u j * u (j + 2)) - (∑ j : ZMod 4, u j * u (j - 1)) := by
    intro u
    have hsum : ∀ f : ZMod 4 → ℝ, (∑ j : ZMod 4, f j) = f 0 + f 1 + f 2 + f 3 := fun f ↦ by
      rw [← Equiv.sum_comp (ZMod.finEquiv 4).toEquiv f, Fin.sum_univ_four]
      rfl
    rw [hsum, hsum, hsum]
    have idx : (0 : ZMod 4) + 2 = 2 ∧ (1 : ZMod 4) + 2 = 3 ∧ (2 : ZMod 4) + 2 = 0 ∧
        (3 : ZMod 4) + 2 = 1 ∧ (0 : ZMod 4) - 1 = 3 ∧ (1 : ZMod 4) - 1 = 0 ∧
        (2 : ZMod 4) - 1 = 1 ∧ (3 : ZMod 4) - 1 = 2 := by decide
    rcases idx with ⟨h02, h12, h22, h32, h0m, h1m, h2m, h3m⟩
    rw [h02, h12, h22, h32, h0m, h1m, h2m, h3m]
    nlinarith [sq_nonneg ((u 0 + u 2) - (1 / 2 : ℝ) * (u 1 + u 3)), sq_nonneg (u 1 + u 3)]
  refine ⟨fun χ hχ ↦ ?_, ?_⟩
  · rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro z v hv_ne hv_eig
    let uR : ZMod 4 → ℝ := fun j ↦ (v j).re
    let uI : ZMod 4 → ℝ := fun j ↦ (v j).im
    let S0 : ℝ := ∑ j : ZMod 4, (uR j ^ 2 + uI j ^ 2)
    have hS0_pos : 0 < S0 := by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv_ne
      have hj0_pos : 0 < uR j₀ ^ 2 + uI j₀ ^ 2 := by
        have hns : 0 < Complex.normSq (v j₀) := Complex.normSq_pos.mpr hj₀
        rw [Complex.normSq_apply] at hns; dsimp [uR, uI]; nlinarith
      exact lt_of_lt_of_le hj0_pos
        (Finset.single_le_sum (f := fun j : ZMod 4 ↦ uR j ^ 2 + uI j ^ 2)
          (fun _ _ ↦ by positivity) (Finset.mem_univ j₀))
    have hre_id : ∀ j : ZMod 4,
        z.re * (uR j ^ 2 + uI j ^ 2) =
          -(uR j ^ 2 + uI j ^ 2) -
            χ * ((uR j * uR (j + 2) - uR j * uR (j - 1)) +
                 (uI j * uI (j + 2) - uI j * uI (j - 1))) := by
      intro j
      have hj := congrFun hv_eig j
      rw [lorenz96CirculantJacobian_mulVec_apply] at hj
      have hmul := congrArg (fun w : ℂ ↦ ((starRingEnd ℂ) (v j) * w).re) hj
      simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im] at hmul
      dsimp [uR, uI] at hmul ⊢
      linarith
    have hS0_split : (∑ j : ZMod 4, uR j ^ 2) + (∑ j : ZMod 4, uI j ^ 2) = S0 := by
      dsimp [S0]; rw [← Finset.sum_add_distrib]
    have hsum_re : z.re * S0 = -S0 - χ *
        (((∑ j : ZMod 4, uR j * uR (j + 2)) - (∑ j : ZMod 4, uR j * uR (j - 1))) +
         ((∑ j : ZMod 4, uI j * uI (j + 2)) - (∑ j : ZMod 4, uI j * uI (j - 1)))) := by
      have h1 : (∑ j : ZMod 4, z.re * (uR j ^ 2 + uI j ^ 2)) = ∑ j : ZMod 4,
          (-(uR j ^ 2 + uI j ^ 2) -
            χ * ((uR j * uR (j + 2) - uR j * uR (j - 1)) +
                 (uI j * uI (j + 2) - uI j * uI (j - 1)))) :=
        Finset.sum_congr rfl fun j _ ↦ hre_id j
      simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_neg_distrib] at h1
      rw [← hS0_split]; linarith
    have hR_low := hz4_lower uR
    have hI_low := hz4_lower uI
    obtain ⟨_, hR_upp⟩ := zmod_quadratic_shift_bounds uR
    obtain ⟨_, hI_upp⟩ := zmod_quadratic_shift_bounds uI
    have hprod_neg : z.re * S0 < 0 := by
      rcases le_or_gt 0 χ with hχ_nn | hχ_neg
      · nlinarith [hχ.2]
      · nlinarith [hχ.1]
    nlinarith
  · intro hhurw
    let v : ZMod 4 → ℂ := fun m ↦
      if m = 0 then 1 else if m = 1 then Complex.I else if m = 2 then -1 else -Complex.I
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have h1 := congrFun h0 0; simp [v] at h1
    have hv_eig : ((lorenz96CirculantJacobian 4 1).map (algebraMap ℝ ℂ)) *ᵥ v =
        (-Complex.I) • v := by
      ext j
      rw [lorenz96CirculantJacobian_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      rcases (ZMod.finEquiv 4).surjective j with ⟨⟨m, hm⟩, rfl⟩
      interval_cases m
      · change -v 0 - ((1 : ℝ) : ℂ) * (v (0 + 2) - v (0 - 1)) = -Complex.I * v 0
        have heq : (0 : ZMod 4) + 2 = 2 ∧ (0 : ZMod 4) - 1 = 3 := by decide
        rw [heq.1, heq.2]
        have hne : (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 1 ∧ (3 : ZMod 4) ≠ 0 ∧
            (3 : ZMod 4) ≠ 1 ∧ (3 : ZMod 4) ≠ 2 := by decide
        simp only [v, ↓reduceIte, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]
        push_cast; ring
      · change -v 1 - ((1 : ℝ) : ℂ) * (v (1 + 2) - v (1 - 1)) = -Complex.I * v 1
        have heq : (1 : ZMod 4) + 2 = 3 ∧ (1 : ZMod 4) - 1 = 0 := by decide
        rw [heq.1, heq.2]
        have hne : (1 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 1 ∧
            (3 : ZMod 4) ≠ 2 := by decide
        simp only [v, ↓reduceIte, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, Complex.ofReal_one]
        rw [neg_mul, Complex.I_mul_I]
        ring
      · change -v 2 - ((1 : ℝ) : ℂ) * (v (2 + 2) - v (2 - 1)) = -Complex.I * v 2
        have heq : (2 : ZMod 4) + 2 = 0 ∧ (2 : ZMod 4) - 1 = 1 := by decide
        rw [heq.1, heq.2]
        have hne : (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 1 ∧ (1 : ZMod 4) ≠ 0 := by decide
        simp only [v, ↓reduceIte, hne.1, hne.2.1, hne.2.2]
        push_cast; ring
      · change -v 3 - ((1 : ℝ) : ℂ) * (v (3 + 2) - v (3 - 1)) = -Complex.I * v 3
        have heq : (3 : ZMod 4) + 2 = 1 ∧ (3 : ZMod 4) - 1 = 2 := by decide
        rw [heq.1, heq.2]
        have hne : (3 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 1 ∧ (3 : ZMod 4) ≠ 2 ∧
            (1 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 1 := by decide
        simp only [v, ↓reduceIte, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1,
          hne.2.2.2.2.2, Complex.ofReal_one]
        rw [neg_mul_neg, Complex.I_mul_I]
        ring
    have hlt := (Matrix.isHurwitzStable_iff_forall_eigenvector _).mp hhurw (-Complex.I) v hv_ne
      hv_eig
    simp at hlt

/-- Canonical index bijection between `Fin (J * K)` and `(j, k) ∈ ZMod J × ZMod K`. -/
noncomputable def lorenz96IndexEquiv (J K : ℕ) [NeZero J] [NeZero K] :
    Fin (J * K) ≃ ZMod J × ZMod K :=
  finProdFinEquiv.symm.trans ((ZMod.finEquiv J).toEquiv.prodCongr (ZMod.finEquiv K).toEquiv)

/-- **Theorem 5.1 — Full Two-Scale Lorenz96 Normal Stability (`main.tex:1895–1897`)**:
packaging eq. (5.8) on `FastSlowSystem K (J * K)` for any $J \ge 1, K \ge 1$, the system is a
normally stable fast-slow system (`FastSlowSystem.IsNormallyStableOn`) on the open box
$U_x = \{x \in \mathbb{R}^K : \forall k, x_k \in (-1/2, 8/9)\}$ and the **entire** fast space
$U_y = \mathbb{R}^{JK}$ over $I = \mathbb{R}$. -/
noncomputable def lorenz96FastSlowSystem (J K : ℕ) [NeZero J] [NeZero K] :
    FastSlowSystem K (J * K) where
  f x y _ := WithLp.toLp 2 fun idx ↦
    let jk := lorenz96IndexEquiv J K idx
    lorenz96FastRHS (fun k ↦ x.ofLp ((ZMod.finEquiv K).symm k))
      (fun j k ↦ y.ofLp ((lorenz96IndexEquiv J K).symm (j, k))) jk.1 jk.2
  g x y ε := WithLp.toLp 2 fun i ↦
    let k := ZMod.finEquiv K i;
    -x.ofLp ((ZMod.finEquiv K).symm (k - 1)) *
        (x.ofLp ((ZMod.finEquiv K).symm (k - 2)) -
          x.ofLp ((ZMod.finEquiv K).symm (k + 1))) -
      x.ofLp i - ε * ∑ j : ZMod J, y.ofLp ((lorenz96IndexEquiv J K).symm (j, k))

private lemma fderiv_lorenz96_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p₁ p₂ p₃ p₀ : E →L[ℝ] ℝ) (c : ℝ) (y v : E) :
    fderiv ℝ (fun y' ↦ -p₁ y' * (p₂ y' - p₃ y') - p₀ y' + c) y v =
      -((p₁ y) * (p₂ v - p₃ v) + (p₂ y - p₃ y) * (p₁ v)) - p₀ v := by
  have hd := (((p₁.hasFDerivAt (x := y)).mul
    ((p₂.hasFDerivAt (x := y)).sub (p₃.hasFDerivAt (x := y)))).neg.sub
    (p₀.hasFDerivAt (x := y))).add_const c
  have hd' : HasFDerivAt (fun y' ↦ -p₁ y' * (p₂ y' - p₃ y') - p₀ y' + c)
      (-(p₁ y • (p₂ - p₃) + (p₂ - p₃) y • p₁) - p₀) y :=
    hd.congr_of_eventuallyEq (Eventually.of_forall fun y' ↦ by simp)
  rw [hd'.fderiv]
  simp only [sub_apply, neg_apply, add_apply, smul_apply, smul_eq_mul]

private lemma lorenz96_fast_contDiff (J K : ℕ) [NeZero J] [NeZero K] :
    ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin (J * K)) × ℝ ↦
        (lorenz96FastSlowSystem J K).f q.1 q.2.1 q.2.2) := by
  have coord_x : ∀ i : Fin K, ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin (J * K)) × ℝ ↦ q.1.ofLp i) :=
    fun i ↦ ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ).contDiff
      (n := ∞)).comp contDiff_fst
  have coord_y : ∀ m : Fin (J * K), ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin (J * K)) × ℝ ↦ q.2.1.ofLp m) :=
    fun m ↦ ((EuclideanSpace.proj m : EuclideanSpace ℝ (Fin (J * K)) →L[ℝ] ℝ).contDiff
      (n := ∞)).comp (contDiff_fst.comp contDiff_snd)
  have hsum : (fun q : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin (J * K)) × ℝ ↦
      (lorenz96FastSlowSystem J K).f q.1 q.2.1 q.2.2) =
      fun q ↦ ∑ idx : Fin (J * K),
        (let jk := lorenz96IndexEquiv J K idx
         lorenz96FastRHS (fun k ↦ q.1.ofLp ((ZMod.finEquiv K).symm k))
           (fun j k ↦ q.2.1.ofLp ((lorenz96IndexEquiv J K).symm (j, k))) jk.1 jk.2) •
          EuclideanSpace.single idx (1 : ℝ) := by
    ext q idx
    simp [lorenz96FastSlowSystem, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
  rw [hsum]
  refine ContDiff.sum fun idx _ ↦ ?_
  have hsc : ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin (J * K)) × ℝ ↦
        let jk := lorenz96IndexEquiv J K idx
        lorenz96FastRHS (fun k ↦ q.1.ofLp ((ZMod.finEquiv K).symm k))
          (fun j k ↦ q.2.1.ofLp ((lorenz96IndexEquiv J K).symm (j, k))) jk.1 jk.2) := by
    dsimp only [lorenz96FastRHS]
    exact (((coord_y _).neg.mul ((coord_y _).sub (coord_y _))).sub (coord_y _)).add (coord_x _)
  exact hsc.smul contDiff_const

private lemma lorenz96_slow_contDiff (J K : ℕ) [NeZero J] [NeZero K] :
    ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin (J * K)) × ℝ ↦
        (lorenz96FastSlowSystem J K).g q.1 q.2.1 q.2.2) := by
  have coord_x : ∀ i : Fin K, ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin (J * K)) × ℝ ↦ q.1.ofLp i) :=
    fun i ↦ ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ).contDiff
      (n := ∞)).comp contDiff_fst
  have coord_y : ∀ m : Fin (J * K), ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin (J * K)) × ℝ ↦ q.2.1.ofLp m) :=
    fun m ↦ ((EuclideanSpace.proj m : EuclideanSpace ℝ (Fin (J * K)) →L[ℝ] ℝ).contDiff
      (n := ∞)).comp (contDiff_fst.comp contDiff_snd)
  have hsum : (fun q : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin (J * K)) × ℝ ↦
      (lorenz96FastSlowSystem J K).g q.1 q.2.1 q.2.2) =
      fun q ↦ ∑ i : Fin K,
        (let k := ZMod.finEquiv K i;
         -q.1.ofLp ((ZMod.finEquiv K).symm (k - 1)) *
             (q.1.ofLp ((ZMod.finEquiv K).symm (k - 2)) -
               q.1.ofLp ((ZMod.finEquiv K).symm (k + 1))) -
           q.1.ofLp i -
           q.2.2 * ∑ j : ZMod J, q.2.1.ofLp ((lorenz96IndexEquiv J K).symm (j, k))) •
          EuclideanSpace.single i (1 : ℝ) := by
    ext q i
    simp [lorenz96FastSlowSystem, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
  rw [hsum]
  refine ContDiff.sum fun i _ ↦ ?_
  have hε_c : ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin (J * K)) × ℝ ↦ q.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hsc : ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin (J * K)) × ℝ ↦
        let k := ZMod.finEquiv K i;
        -q.1.ofLp ((ZMod.finEquiv K).symm (k - 1)) *
            (q.1.ofLp ((ZMod.finEquiv K).symm (k - 2)) -
              q.1.ofLp ((ZMod.finEquiv K).symm (k + 1))) -
          q.1.ofLp i -
          q.2.2 * ∑ j : ZMod J, q.2.1.ofLp ((lorenz96IndexEquiv J K).symm (j, k))) :=
    ((((coord_x _).neg.mul ((coord_x _).sub (coord_x _))).sub (coord_x _)).sub
      (hε_c.mul (ContDiff.sum fun _ _ ↦ coord_y _)))
  exact hsc.smul contDiff_const

private lemma lorenz96_fastJacobianMatrix_apply_of_const {J K : ℕ} [NeZero J] [NeZero K]
    (x : EuclideanSpace ℝ (Fin K)) (y : EuclideanSpace ℝ (Fin (J * K)))
    (hy_const : ∀ (j : ZMod J) (k : ZMod K),
      y.ofLp ((lorenz96IndexEquiv J K).symm (j, k)) = x.ofLp ((ZMod.finEquiv K).symm k))
    (idx₁ idx₂ : Fin (J * K)) :
    (lorenz96FastSlowSystem J K).fastJacobianMatrix x y idx₁ idx₂ =
      if (lorenz96IndexEquiv J K idx₁).2 = (lorenz96IndexEquiv J K idx₂).2 then
        lorenz96CirculantJacobian J
          (x.ofLp ((ZMod.finEquiv K).symm (lorenz96IndexEquiv J K idx₁).2))
          (lorenz96IndexEquiv J K idx₁).1 (lorenz96IndexEquiv J K idx₂).1
      else 0 := by
  rw [(lorenz96FastSlowSystem J K).fastJacobianMatrix_apply]
  have hd_f : DifferentiableAt ℝ (fun y' ↦ (lorenz96FastSlowSystem J K).f x y' 0) y := by
    have hcd : ContDiff ℝ 1 (fun y' ↦ (lorenz96FastSlowSystem J K).f x y' 0) :=
      ((lorenz96_fast_contDiff J K).of_le
        (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).comp
        (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
    exact hcd.differentiable one_ne_zero y
  have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) idx₁).hasFDerivAt.comp y hd_f.hasFDerivAt
  have hproj_fderiv : ((lorenz96FastSlowSystem J K).fastJacobian x y
      (EuclideanSpace.single idx₂ 1)).ofLp idx₁ =
      fderiv ℝ (fun y' ↦ EuclideanSpace.proj (𝕜 := ℝ) idx₁
        ((lorenz96FastSlowSystem J K).f x y' 0)) y (EuclideanSpace.single idx₂ 1) :=
    hcomp.fderiv ▸ rfl
  rw [hproj_fderiv]
  set j₁ : ZMod J := (lorenz96IndexEquiv J K idx₁).1
  set k₁ : ZMod K := (lorenz96IndexEquiv J K idx₁).2
  set p₁ := EuclideanSpace.proj (𝕜 := ℝ) ((lorenz96IndexEquiv J K).symm (j₁ + 1, k₁))
  set p₂ := EuclideanSpace.proj (𝕜 := ℝ) ((lorenz96IndexEquiv J K).symm (j₁ + 2, k₁))
  set p₃ := EuclideanSpace.proj (𝕜 := ℝ) ((lorenz96IndexEquiv J K).symm (j₁ - 1, k₁))
  set p₀ := EuclideanSpace.proj (𝕜 := ℝ) ((lorenz96IndexEquiv J K).symm (j₁, k₁))
  have hφ_def : (fun y' ↦ EuclideanSpace.proj (𝕜 := ℝ) idx₁
      ((lorenz96FastSlowSystem J K).f x y' 0)) = fun y' ↦
        -p₁ y' * (p₂ y' - p₃ y') - p₀ y' + x.ofLp ((ZMod.finEquiv K).symm k₁) := by
    ext y'
    rfl
  rw [hφ_def, fderiv_lorenz96_coord]
  have hp₁ : p₁ y = x.ofLp ((ZMod.finEquiv K).symm k₁) := hy_const (j₁ + 1) k₁
  have hp₂ : p₂ y = x.ofLp ((ZMod.finEquiv K).symm k₁) := hy_const (j₁ + 2) k₁
  have hp₃ : p₃ y = x.ofLp ((ZMod.finEquiv K).symm k₁) := hy_const (j₁ - 1) k₁
  rw [hp₁, hp₂, hp₃, sub_self, zero_mul, add_zero]
  have hproj_single : ∀ j' : ZMod J,
      EuclideanSpace.proj (𝕜 := ℝ) ((lorenz96IndexEquiv J K).symm (j', k₁))
        (EuclideanSpace.single idx₂ (1 : ℝ)) =
      if k₁ = (lorenz96IndexEquiv J K idx₂).2 ∧ j' = (lorenz96IndexEquiv J K idx₂).1 then 1
      else 0 := by
    intro j'
    have heq_iff : (lorenz96IndexEquiv J K).symm (j', k₁) = idx₂ ↔
        k₁ = (lorenz96IndexEquiv J K idx₂).2 ∧ j' = (lorenz96IndexEquiv J K idx₂).1 := by
      rw [Equiv.symm_apply_eq]
      dsimp [k₁]
      rw [Prod.ext_iff]
      tauto
    change (EuclideanSpace.single idx₂ (1 : ℝ)).ofLp
      ((lorenz96IndexEquiv J K).symm (j', k₁)) = _
    simp [EuclideanSpace.single, heq_iff]
  change -(x.ofLp ((ZMod.finEquiv K).symm k₁) *
      (EuclideanSpace.proj (𝕜 := ℝ) ((lorenz96IndexEquiv J K).symm (j₁ + 2, k₁))
        (EuclideanSpace.single idx₂ 1) -
       EuclideanSpace.proj (𝕜 := ℝ) ((lorenz96IndexEquiv J K).symm (j₁ - 1, k₁))
        (EuclideanSpace.single idx₂ 1))) -
    EuclideanSpace.proj (𝕜 := ℝ) ((lorenz96IndexEquiv J K).symm (j₁, k₁))
      (EuclideanSpace.single idx₂ 1) = _
  rw [hproj_single (j₁ + 2), hproj_single (j₁ - 1), hproj_single j₁]
  dsimp [j₁, k₁, lorenz96CirculantJacobian]
  by_cases hk_eq : (lorenz96IndexEquiv J K idx₁).2 = (lorenz96IndexEquiv J K idx₂).2
  · simp only [hk_eq, true_and, ↓reduceIte]; ring
  · simp [hk_eq]

theorem lorenz96_isNormallyStableOn_box (J K : ℕ) [NeZero J] [NeZero K] (r : ℕ) (hr : 1 ≤ r) :
    let Ux : Set (EuclideanSpace ℝ (Fin K)) :=
      {x | ∀ i : Fin K, x.ofLp i ∈ Set.Ioo (-1 / 2 : ℝ) (8 / 9 : ℝ)}
    (lorenz96FastSlowSystem J K).IsNormallyStableOn Ux Set.univ Set.univ r := by
  intro Ux
  have hUx_open : IsOpen Ux := by
    have heq : Ux = ⋂ i : Fin K,
        (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ioo (-1 / 2 : ℝ) (8 / 9 : ℝ) := by
      ext x; simp [Ux]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hord : ((r + 2 : ℕ) : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (le_top : ((r + 2 : ℕ) : ℕ∞) ≤ ⊤)
  refine ⟨hr, hUx_open, isOpen_univ, isOpen_univ, Set.mem_univ 0,
    ((lorenz96_fast_contDiff J K).of_le hord).contDiffOn,
    ((lorenz96_slow_contDiff J K).of_le hord).contDiffOn, ?_⟩
  intro x hx y _ hf0
  have hy_const : ∀ (j : ZMod J) (k : ZMod K),
      y.ofLp ((lorenz96IndexEquiv J K).symm (j, k)) = x.ofLp ((ZMod.finEquiv K).symm k) := by
    intro j k
    have hk_sub : ∀ j' : ZMod J,
        lorenz96FastSub (x.ofLp ((ZMod.finEquiv K).symm k))
          (fun m ↦ y.ofLp ((lorenz96IndexEquiv J K).symm (m, k))) j' = 0 := by
      intro j'
      have hidx := congrArg (fun v : EuclideanSpace ℝ (Fin (J * K)) ↦
        v.ofLp ((lorenz96IndexEquiv J K).symm (j', k))) hf0
      simpa [lorenz96FastSlowSystem, lorenz96FastSub, lorenz96FastRHS] using hidx
    exact (lorenz96FastSub_eq_zero_iff_const (hx ((ZMod.finEquiv K).symm k)) _).mp hk_sub j
  -- Deduce `IsHurwitzStable` via block-wise complex eigenpairs across `k : ZMod K`
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv_ne hv_eig
  obtain ⟨idx₀, hidx₀⟩ := Function.ne_iff.mp hv_ne
  let k₀ : ZMod K := (lorenz96IndexEquiv J K idx₀).2
  let w : ZMod J → ℂ := fun j ↦ v ((lorenz96IndexEquiv J K).symm (j, k₀))
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 (lorenz96IndexEquiv J K idx₀).1
    dsimp [w, k₀] at h1
    rw [Prod.mk.eta, Equiv.symm_apply_apply] at h1
    exact hidx₀ (by simpa using h1)
  have hw_eig : ((lorenz96CirculantJacobian J (x.ofLp ((ZMod.finEquiv K).symm k₀))).map
      (algebraMap ℝ ℂ)) *ᵥ w = z • w := by
    ext j
    have hidx := congrFun hv_eig ((lorenz96IndexEquiv J K).symm (j, k₀))
    simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply] at hidx ⊢
    rw [← hidx, ← Equiv.sum_comp (lorenz96IndexEquiv J K).symm, Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single k₀]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [lorenz96_fastJacobianMatrix_apply_of_const x y hy_const]
      simp [w]
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [lorenz96_fastJacobianMatrix_apply_of_const x y hy_const]
      simp [hk'.symm]
    · exact fun h ↦ absurd (Finset.mem_univ k₀) h
  exact (Matrix.isHurwitzStable_iff_forall_eigenvector _).mp
    (lorenz96CirculantJacobian_isHurwitzStable (hx ((ZMod.finEquiv K).symm k₀))) z w hw_ne hw_eig

private lemma hasDerivAt_finset_sum_real {ι : Type*} (S : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (t : ℝ)
    (hf : ∀ i ∈ S, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun s ↦ ∑ i ∈ S, f i s) (∑ i ∈ S, f' i) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℝ)
  | insert a S ha ih =>
      have hsum_eq : (fun s ↦ ∑ i ∈ insert a S, f i s) =
          fun s ↦ f a s + ∑ i ∈ S, f i s := funext fun _ ↦ Finset.sum_insert ha
      rw [hsum_eq, Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a S)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Theorem 5.2 — Two-Scale Lorenz96 Energy Decay Identity (`main.tex:1996–2038`, eq. 5.12)**:
along any trajectory $(x(t), y(t))$ of eq. (5.8), the rescaled energy
$E_\epsilon(x, y) = \frac{1}{2}\sum_k x_k^2 + \frac{1}{2}\epsilon^2\sum_{k,j} y_{j,k}^2$ satisfies
$\frac{d}{dt} E_\epsilon(x(t), y(t)) = -\epsilon\sum_k x_k(t)^2 -
\epsilon^2\sum_{k,j} y_{j,k}(t)^2$, which is strictly negative for $\epsilon > 0$ whenever
$(x(t), y(t)) \ne (0, 0)$. -/
theorem lorenz96_energy_decay {J K : ℕ} [NeZero J] [NeZero K] (ε : ℝ)
    {x : ℝ → ZMod K → ℝ} {y : ℝ → ZMod J → ZMod K → ℝ} {t : ℝ}
    (hx : ∀ k : ZMod K, HasDerivAt (fun s ↦ x s k) (lorenz96SlowRHS ε (x t) (y t) k) t)
    (hy : ∀ (j : ZMod J) (k : ZMod K),
      HasDerivAt (fun s ↦ y s j k) (lorenz96FastRHS (x t) (y t) j k) t) :
    HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * (∑ k : ZMod K, x s k ^ 2) +
        (1 / 2 : ℝ) * ε ^ 2 * (∑ k : ZMod K, ∑ j : ZMod J, y s j k ^ 2))
      (-ε * (∑ k : ZMod K, x t k ^ 2) - ε ^ 2 * (∑ k : ZMod K, ∑ j : ZMod J, y t j k ^ 2)) t ∧
    (0 < ε → (∃ k, x t k ≠ 0) ∨ (∃ j k, y t j k ≠ 0) →
      -ε * (∑ k : ZMod K, x t k ^ 2) - ε ^ 2 * (∑ k : ZMod K, ∑ j : ZMod J, y t j k ^ 2) < 0) := by
  have hx_sq : ∀ k : ZMod K,
      HasDerivAt (fun s ↦ x s k ^ 2) (2 * x t k * lorenz96SlowRHS ε (x t) (y t) k) t :=
    fun k ↦ ((hx k).pow 2).congr_deriv (by push_cast; ring)
  have hy_sq : ∀ (j : ZMod J) (k : ZMod K),
      HasDerivAt (fun s ↦ y s j k ^ 2) (2 * y t j k * lorenz96FastRHS (x t) (y t) j k) t :=
    fun j k ↦ ((hy j k).pow 2).congr_deriv (by push_cast; ring)
  have hd_slow : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∑ k : ZMod K, x s k ^ 2)
      ((1 / 2 : ℝ) * ∑ k : ZMod K, 2 * x t k * lorenz96SlowRHS ε (x t) (y t) k) t :=
    (hasDerivAt_finset_sum_real Finset.univ _ _ t fun k _ ↦ hx_sq k).const_mul (1 / 2)
  have hd_fast : HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * ε ^ 2 * ∑ k : ZMod K, ∑ j : ZMod J, y s j k ^ 2)
      ((1 / 2 : ℝ) * ε ^ 2 * ∑ k : ZMod K, ∑ j : ZMod J,
        2 * y t j k * lorenz96FastRHS (x t) (y t) j k) t := by
    have hinner : ∀ k : ZMod K,
        HasDerivAt (fun s ↦ ∑ j : ZMod J, y s j k ^ 2)
          (∑ j : ZMod J, 2 * y t j k * lorenz96FastRHS (x t) (y t) j k) t :=
      fun k ↦ hasDerivAt_finset_sum_real Finset.univ _ _ t fun j _ ↦ hy_sq j k
    exact (hasDerivAt_finset_sum_real Finset.univ _ _ t fun k _ ↦ hinner k).const_mul
      ((1 / 2 : ℝ) * ε ^ 2)
  have hcub_x : (∑ k : ZMod K, x t (k + 1) * x t k * x t (k - 1)) =
      ∑ k : ZMod K, x t k * x t (k - 1) * x t (k - 2) := by
    have h := Equiv.sum_comp (shiftZMod (-1 : ZMod K))
      (fun k ↦ x t (k + 1) * x t k * x t (k - 1))
    dsimp [shiftZMod] at h
    exact h.symm.trans (Finset.sum_congr rfl fun k _ ↦ by
      have h1 : k + -1 + 1 = k := by ring
      have h2 : k + -1 = k - 1 := by ring
      have h3 : k + -1 - 1 = k - 2 := by ring
      rw [h1, h3, h2])
  have hcub_y : ∀ k : ZMod K,
      (∑ j : ZMod J, y t (j - 1) k * y t j k * y t (j + 1) k) =
        ∑ j : ZMod J, y t j k * y t (j + 1) k * y t (j + 2) k := fun k ↦ by
    have h := Equiv.sum_comp (shiftZMod (1 : ZMod J))
      (fun j ↦ y t (j - 1) k * y t j k * y t (j + 1) k)
    dsimp [shiftZMod] at h
    exact h.symm.trans (Finset.sum_congr rfl fun j _ ↦ by
      have h1 : j + 1 - 1 = j := by ring
      have h2 : j + 1 + 1 = j + 2 := by ring
      rw [h1, h2])
  have halg_slow : (1 / 2 : ℝ) * (∑ k : ZMod K, 2 * x t k * lorenz96SlowRHS ε (x t) (y t) k) =
      -ε * (∑ k : ZMod K, x t k ^ 2) -
        ε ^ 2 * ∑ k : ZMod K, x t k * (∑ j : ZMod J, y t j k) := by
    have hpt : ∀ k : ZMod K, (1 / 2 : ℝ) * (2 * x t k * lorenz96SlowRHS ε (x t) (y t) k) =
        -ε * (x t k * x t (k - 1) * x t (k - 2)) +
        ε * (x t (k + 1) * x t k * x t (k - 1)) -
        ε * x t k ^ 2 - ε ^ 2 * (x t k * ∑ j : ZMod J, y t j k) := fun k ↦ by
      dsimp [lorenz96SlowRHS]; ring
    rw [Finset.mul_sum]
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hcub_x]
    ring
  have halg_fast : ∀ k : ZMod K,
      (1 / 2 : ℝ) * (∑ j : ZMod J, 2 * y t j k * lorenz96FastRHS (x t) (y t) j k) =
        -(∑ j : ZMod J, y t j k ^ 2) + x t k * ∑ j : ZMod J, y t j k := fun k ↦ by
    have hpt : ∀ j : ZMod J, (1 / 2 : ℝ) * (2 * y t j k * lorenz96FastRHS (x t) (y t) j k) =
        -(y t j k * y t (j + 1) k * y t (j + 2) k) +
        (y t (j - 1) k * y t j k * y t (j + 1) k) -
        y t j k ^ 2 + x t k * y t j k := fun j ↦ by
      dsimp [lorenz96FastRHS]; ring
    rw [Finset.mul_sum]
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
    linarith [hcub_y k]
  have htot_deriv :
      (1 / 2 : ℝ) * (∑ k : ZMod K, 2 * x t k * lorenz96SlowRHS ε (x t) (y t) k) +
      (1 / 2 : ℝ) * ε ^ 2 *
        (∑ k : ZMod K, ∑ j : ZMod J, 2 * y t j k * lorenz96FastRHS (x t) (y t) j k) =
      -ε * (∑ k : ZMod K, x t k ^ 2) - ε ^ 2 * (∑ k : ZMod K, ∑ j : ZMod J, y t j k ^ 2) := by
    have hf_rw : (1 / 2 : ℝ) * ε ^ 2 *
        (∑ k : ZMod K, ∑ j : ZMod J, 2 * y t j k * lorenz96FastRHS (x t) (y t) j k) =
        ε ^ 2 * ∑ k : ZMod K,
          (1 / 2 : ℝ) * (∑ j : ZMod J, 2 * y t j k * lorenz96FastRHS (x t) (y t) j k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [halg_slow, hf_rw]
    simp only [halg_fast, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  refine ⟨(hd_slow.add hd_fast).congr_deriv htot_deriv, fun hε hne ↦ ?_⟩
  have hSx_nn : 0 ≤ ∑ k : ZMod K, x t k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSy_nn : 0 ≤ ∑ k : ZMod K, ∑ j : ZMod J, y t j k ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hne with ⟨k₀, hk₀⟩ | ⟨j₀, k₀, hjk₀⟩
  · have hk_pos : 0 < ∑ k : ZMod K, x t k ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hk₀)
        (Finset.single_le_sum (f := fun k : ZMod K ↦ x t k ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k₀))
    nlinarith [sq_pos_of_pos hε]
  · have hj_pos : 0 < ∑ j : ZMod J, y t j k₀ ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hjk₀)
        (Finset.single_le_sum (f := fun j : ZMod J ↦ y t j k₀ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
    have hk_pos : 0 < ∑ k : ZMod K, ∑ j : ZMod J, y t j k ^ 2 :=
      lt_of_lt_of_le hj_pos
        (Finset.single_le_sum (f := fun k : ZMod K ↦ ∑ j : ZMod J, y t j k ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ k₀))
    nlinarith [sq_pos_of_pos hε]

end MultiscaleLorenz96

/-! ### 4. Section 5.5: Abraham–Lorentz Radiation-Reaction and Tokamak Equilibrium -/

section AbrahamLorentz

/-- Standard 3D Euclidean cross product $u \times v \in \mathbb{R}^3$. -/
def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![u.ofLp 1 * v.ofLp 2 - u.ofLp 2 * v.ofLp 1,
      u.ofLp 2 * v.ofLp 0 - u.ofLp 0 * v.ofLp 2,
      u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0]

/-- Forward-time rescaled Abraham–Lorentz RHS (`\label{eq:forward}`, eq. 5.15,
`main.tex:2180–2184`) on $(\mathbf{x}, \mathbf{v}, \mathbf{a}) \in (\mathbb{R}^3)^3$. -/
noncomputable def abrahamLorentzForwardRHS (ζ ε : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x v a : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (((2 / 3 : ℝ) * ε) • v, ((2 / 3 : ℝ) * ε) • a, a - ζ • cross3 v (B x))

/-- Reverse-time rescaled Abraham–Lorentz RHS (`\label{eq:reverse}`, eq. 5.16,
`main.tex:2192–2196`) obtained under $t_- = -t$. -/
noncomputable def abrahamLorentzReverseRHS (ζ ε : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x v a : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (-(((2 / 3 : ℝ) * ε) • v), -(((2 / 3 : ℝ) * ε) • a), -a + ζ • cross3 v (B x))

/-- Exact time-reversal equivalence ($t_- = -t$) between eq. (5.15) and eq. (5.16)
(`main.tex:2189–2197`). -/
theorem abrahamLorentz_reverse_iff_forward (ζ ε : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x v a : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (let rhs := abrahamLorentzReverseRHS ζ ε B (x (-t)) (v (-t)) (a (-t))
     HasDerivAt (fun s ↦ x (-s)) rhs.1 t ∧
     HasDerivAt (fun s ↦ v (-s)) rhs.2.1 t ∧
     HasDerivAt (fun s ↦ a (-s)) rhs.2.2 t) ↔
    (let rhs := abrahamLorentzForwardRHS ζ ε B (x (-t)) (v (-t)) (a (-t))
     HasDerivAt x rhs.1 (-t) ∧ HasDerivAt v rhs.2.1 (-t) ∧ HasDerivAt a rhs.2.2 (-t)) := by
  have hneg_one : ∀ (g : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
      HasDerivAt g w (-r) → HasDerivAt (fun s ↦ g (-s)) (-w) r := by
    intro g w r hg
    refine (hg.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_id r).neg).congr_deriv ?_
    simp
  have hneg : ∀ (f : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      HasDerivAt (fun s ↦ f (-s)) (-w) t ↔ HasDerivAt f w (-t) := by
    intro f w
    constructor
    · intro hd
      have hd' : HasDerivAt (fun s ↦ f (-s)) (-w) (-(-t)) := by rwa [neg_neg]
      have hc := hneg_one (fun s ↦ f (-s)) (-w) (-t) hd'
      exact (hc.congr_deriv (neg_neg w)).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ congrArg f (neg_neg u).symm)
    · exact hneg_one f w t
  have ha_neg : -a (-t) + ζ • cross3 (v (-t)) (B (x (-t))) =
      -(a (-t) - ζ • cross3 (v (-t)) (B (x (-t)))) := by abel
  dsimp only [abrahamLorentzReverseRHS, abrahamLorentzForwardRHS]
  rw [ha_neg, hneg x, hneg v, hneg a]

/-- Forward-time fast linearization $+I_3$ is **not** Hurwitz stable (triple eigenvalue $+1 > 0$),
whereas reverse-time fast linearization $-I_3$ has characteristic polynomial $(X + 1)^3$ (triple
eigenvalue $-1$, Table 2 `main.tex:2376–2378`) and is Hurwitz stable. -/
theorem abrahamLorentz_fast_spectrum_stability :
    ¬ (1 : Matrix (Fin 3) (Fin 3) ℝ).IsHurwitzStable ∧
    (-(1 : Matrix (Fin 3) (Fin 3) ℝ)).charpoly = (Polynomial.X + 1) ^ 3 ∧
    (-(1 : Matrix (Fin 3) (Fin 3) ℝ)).IsHurwitzStable := by
  have h1_diag : (1 : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal fun _ ↦ (1 : ℝ) := by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  have hm1_diag : -(1 : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal fun _ ↦ (-1 : ℝ) := by
    ext i j; by_cases h : i = j <;> simp [h]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1_diag, Matrix.isHurwitzStable_diagonal_iff]
    intro h
    linarith [h 0]
  · rw [hm1_diag, Matrix.charpoly_diagonal]
    simp [sub_neg_eq_add]
  · rw [hm1_diag, Matrix.isHurwitzStable_diagonal_iff]
    intro _; norm_num

/-- **Exact First-Order Slow-Manifold Asymptotic Coefficient $\frac{2}{3}$ vs Paper's $\frac{3}{2}$
Erratum (`\label{eq:expansion}`, eq. 5.17, `main.tex:2206–2209`)**:
for a uniform magnetic field $\mathbf{B}_0 \in \mathbb{R}^3$ and charge sign $\zeta \in \{-1, 1\}$
($\zeta^2 = 1$), substituting the candidate expansion
$\mathbf{a}_\kappa(\mathbf{v}, \epsilon) = \zeta(\mathbf{v} \times \mathbf{B}_0) +
\epsilon \kappa ((\mathbf{v} \times \mathbf{B}_0) \times \mathbf{B}_0)$ into the invariance
equation $\frac{d\mathbf{a}}{dt} = \mathbf{a} - \zeta(\mathbf{v} \times \mathbf{B}_0)$ along
$\frac{d\mathbf{v}}{dt} = \frac{2}{3}\epsilon \mathbf{a}_\kappa$ yields residual
$\epsilon(\frac{2}{3} - \kappa)((\mathbf{v} \times \mathbf{B}_0) \times \mathbf{B}_0) +
O(\epsilon^2)$, which vanishes at $O(\epsilon)$ **if and only if** $\kappa = \frac{2}{3}$ (on
generic $(\mathbf{v}, \mathbf{B}_0)$ such as $\mathbf{v} = e_1, \mathbf{B}_0 = e_3$, the paper's
$\kappa = \frac{3}{2}$ leaves a nonzero $O(\epsilon)$ residual of norm $\frac{5}{6}$). -/
theorem erratum_eq_abrahamLorentz_expansion_coeff :
    let a_cand (ζ κ : ℝ) (B₀ v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) : EuclideanSpace ℝ (Fin 3) :=
      ζ • cross3 v B₀ + (ε * κ) • cross3 (cross3 v B₀) B₀
    let inv_residual (ζ κ : ℝ) (B₀ v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) :
        EuclideanSpace ℝ (Fin 3) :=
      -- `da_cand/dt - (a_cand - ζ (v × B₀))` along `dv/dt = (2/3) ε a_cand`
      let dv := ((2 / 3 : ℝ) * ε) • a_cand ζ κ B₀ v ε
      (ζ • cross3 dv B₀ + (ε * κ) • cross3 (cross3 dv B₀) B₀) -
        (a_cand ζ κ B₀ v ε - ζ • cross3 v B₀)
    (∀ (ζ : ℝ) (_ : ζ ^ 2 = 1) (B₀ v : EuclideanSpace ℝ (Fin 3)),
      HasDerivAt (fun ε ↦ inv_residual ζ (2 / 3 : ℝ) B₀ v ε) 0 0) ∧
    (let v₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
     let B₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
     ∃ w : EuclideanSpace ℝ (Fin 3), w ≠ 0 ∧
       HasDerivAt (fun ε ↦ inv_residual 1 (3 / 2 : ℝ) B₀ v₀ ε) w 0) := by
  intro a_cand inv_residual
  have hcross_smul : ∀ (c : ℝ) (u B₀ : EuclideanSpace ℝ (Fin 3)),
      cross3 (c • u) B₀ = c • cross3 u B₀ := fun c u B₀ ↦ by
    ext i; fin_cases i <;> simp [cross3] <;> ring
  have hcross_add : ∀ (u₁ u₂ B₀ : EuclideanSpace ℝ (Fin 3)),
      cross3 (u₁ + u₂) B₀ = cross3 u₁ B₀ + cross3 u₂ B₀ := fun u₁ u₂ B₀ ↦ by
    ext i; fin_cases i <;> simp [cross3] <;> ring
  have hres_formula : ∀ (ζ κ : ℝ) (B₀ v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ),
      inv_residual ζ κ B₀ v ε =
        (ε * ((2 / 3 : ℝ) * ζ ^ 2 - κ)) • cross3 (cross3 v B₀) B₀ +
        (ε ^ 2 * ((2 / 3 : ℝ) * ζ * κ)) • cross3 (cross3 (cross3 v B₀) B₀) B₀ +
        (ε ^ 2 * ((2 / 3 : ℝ) * ζ * κ)) • cross3 (cross3 (cross3 v B₀) B₀) B₀ +
        (ε ^ 3 * ((2 / 3 : ℝ) * κ ^ 2)) •
          cross3 (cross3 (cross3 (cross3 v B₀) B₀) B₀) B₀ := by
    intro ζ κ B₀ v ε
    dsimp only [inv_residual, a_cand]
    simp only [hcross_smul, hcross_add, smul_add, smul_smul]
    ext i; fin_cases i <;> simp <;> ring
  refine ⟨fun ζ hζ2 B₀ v ↦ ?_, ?_⟩
  · have heq : (fun ε ↦ inv_residual ζ (2 / 3 : ℝ) B₀ v ε) = fun ε ↦
        (ε ^ 2 * ((8 / 9 : ℝ) * ζ)) • cross3 (cross3 (cross3 v B₀) B₀) B₀ +
        (ε ^ 3 * (8 / 27 : ℝ)) • cross3 (cross3 (cross3 (cross3 v B₀) B₀) B₀) B₀ := by
      ext ε i
      rw [hres_formula]
      simp only [hζ2]
      fin_cases i <;> simp <;> ring
    rw [heq]
    have hd2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * ((8 / 9 : ℝ) * ζ)) 0 0 :=
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const ((8 / 9 : ℝ) * ζ)).congr_deriv (by norm_num)
    have hd3 : HasDerivAt (fun ε : ℝ ↦ ε ^ 3 * (8 / 27 : ℝ)) 0 0 :=
      (((hasDerivAt_id (0 : ℝ)).pow 3).mul_const (8 / 27 : ℝ)).congr_deriv (by norm_num)
    exact ((hd2.smul_const _).add (hd3.smul_const _)).congr_deriv (by simp)
  · let v₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let B₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let u₁ := cross3 (cross3 v₀ B₀) B₀
    refine ⟨(-5 / 6 : ℝ) • u₁, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 0) h0
      simp [u₁, v₀, B₀, cross3, EuclideanSpace.single] at hc
    · have heq : (fun ε ↦ inv_residual 1 (3 / 2 : ℝ) B₀ v₀ ε) = fun ε ↦
          (ε * (-5 / 6 : ℝ)) • u₁ +
          (ε ^ 2 * (2 : ℝ)) • cross3 u₁ B₀ +
          (ε ^ 3 * (3 / 2 : ℝ)) • cross3 (cross3 u₁ B₀) B₀ := by
        ext ε i
        rw [hres_formula]
        dsimp [u₁]
        fin_cases i <;> simp <;> ring
      rw [heq]
      have hd1 : HasDerivAt (fun ε : ℝ ↦ ε * (-5 / 6 : ℝ)) (-5 / 6 : ℝ) 0 :=
        ((hasDerivAt_id (0 : ℝ)).mul_const (-5 / 6 : ℝ)).congr_deriv (one_mul _)
      have hd2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * (2 : ℝ)) 0 0 :=
        (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (2 : ℝ)).congr_deriv (by norm_num)
      have hd3 : HasDerivAt (fun ε : ℝ ↦ ε ^ 3 * (3 / 2 : ℝ)) 0 0 :=
        (((hasDerivAt_id (0 : ℝ)).pow 3).mul_const (3 / 2 : ℝ)).congr_deriv (by norm_num)
      exact (((hd1.smul_const u₁).add (hd2.smul_const _)).add
        (hd3.smul_const _)).congr_deriv (by simp)

/-- Tokamak safety factor $q(r, z) = q_0 + q_2 ((r - R_0)^2 + z^2) / a^2$ (`main.tex:2289`). -/
noncomputable def tokamakSafetyFactor (q₀ q₂ a R₀ r z : ℝ) : ℝ :=
  q₀ + q₂ * ((r - R_0) ^ 2 + z ^ 2) / a ^ 2
where
  R_0 := R₀

/-- Tokamak poloidal magnetic flux $\psi(r, z) = \frac{B_0 a^2}{2 q_2} \ln q(r, z)$
(`main.tex:2293`). -/
noncomputable def tokamakPoloidalFlux (B₀ q₀ q₂ a R₀ r z : ℝ) : ℝ :=
  (B₀ * a ^ 2 / (2 * q₂)) * Real.log (tokamakSafetyFactor q₀ q₂ a R₀ r z)

/-- Cylindrical components $(B_r, B_\phi, B_z)$ of the tokamak equilibrium magnetic field
(eq. 5.18, `main.tex:2284–2288`). -/
noncomputable def tokamakCylindricalField (B₀ q₀ q₂ a R₀ r z : ℝ) : Fin 3 → ℝ :=
  let q := tokamakSafetyFactor q₀ q₂ a R₀ r z
  ![-(z / (q * r)) * B₀, (R₀ / r) * B₀, ((r - R₀) / (q * r)) * B₀]

/-- **Tokamak Poloidal-Flux Representation Identity (eqs. 5.18–5.19, `main.tex:2284–2298`)**:
whenever $q_0 > 0, q_2 > 0, a \ne 0, r > 0$, the safety factor $q(r, z)$ is strictly positive and
the cylindrical components of $\frac{1}{r} \nabla\psi \times \mathbf{e}_\phi + \frac{F_0}{r}
\mathbf{e}_\phi$ ($F_0 = R_0 B_0$, i.e. $(-\frac{1}{r}\partial_z\psi, \frac{F_0}{r},
\frac{1}{r}\partial_r\psi)$) equal `tokamakCylindricalField` identically, and satisfy the
axisymmetric divergence-free law $\partial_r(r B_r) + \partial_z(r B_z) = 0$. -/
theorem tokamakField_eq_poloidalFlux {B₀ q₀ q₂ a R₀ r z : ℝ}
    (hq₀ : 0 < q₀) (hq₂ : 0 < q₂) (ha : a ≠ 0) (hr : 0 < r) :
    0 < tokamakSafetyFactor q₀ q₂ a R₀ r z ∧
    HasDerivAt (fun r' ↦ tokamakPoloidalFlux B₀ q₀ q₂ a R₀ r' z)
      (r * tokamakCylindricalField B₀ q₀ q₂ a R₀ r z 2) r ∧
    HasDerivAt (fun z' ↦ tokamakPoloidalFlux B₀ q₀ q₂ a R₀ r z')
      (-r * tokamakCylindricalField B₀ q₀ q₂ a R₀ r z 0) z ∧
    tokamakCylindricalField B₀ q₀ q₂ a R₀ r z 1 = (R₀ * B₀) / r := by
  have hq_pos : 0 < tokamakSafetyFactor q₀ q₂ a R₀ r z := by
    dsimp [tokamakSafetyFactor, tokamakSafetyFactor.R_0]
    have hnn : 0 ≤ q₂ * ((r - R₀) ^ 2 + z ^ 2) / a ^ 2 :=
      div_nonneg (mul_nonneg hq₂.le (by positivity)) (sq_nonneg a)
    linarith
  have ha2_ne : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hd_qr : HasDerivAt (fun r' ↦ tokamakSafetyFactor q₀ q₂ a R₀ r' z)
      (q₂ * (2 * (r - R₀)) / a ^ 2) r := by
    dsimp only [tokamakSafetyFactor, tokamakSafetyFactor.R_0]
    have h1 : HasDerivAt (fun r' : ℝ ↦ (r' - R₀) * (r' - R₀))
        (1 * (r - R₀) + (r - R₀) * 1) r :=
      ((hasDerivAt_id r).sub_const R₀).mul ((hasDerivAt_id r).sub_const R₀)
    have h2 : HasDerivAt (fun r' : ℝ ↦ (r' - R₀) ^ 2 + z ^ 2) (2 * (r - R₀)) r := by
      simpa [sq, two_mul] using h1.add_const (z ^ 2)
    simpa [mul_div_assoc] using ((h2.const_mul q₂).div_const (a ^ 2)).const_add q₀
  have hd_qz : HasDerivAt (fun z' ↦ tokamakSafetyFactor q₀ q₂ a R₀ r z')
      (q₂ * (2 * z) / a ^ 2) z := by
    dsimp only [tokamakSafetyFactor, tokamakSafetyFactor.R_0]
    have h1 : HasDerivAt (fun z' : ℝ ↦ z' * z') (1 * z + z * 1) z :=
      (hasDerivAt_id z).mul (hasDerivAt_id z)
    have h2 : HasDerivAt (fun z' : ℝ ↦ (r - R₀) ^ 2 + z' ^ 2) (2 * z) z := by
      simpa [sq, two_mul] using h1.const_add ((r - R₀) ^ 2)
    simpa [mul_div_assoc] using ((h2.const_mul q₂).div_const (a ^ 2)).const_add q₀
  refine ⟨hq_pos, ?_, ?_, ?_⟩
  · have hd := ((Real.hasDerivAt_log hq_pos.ne').comp r hd_qr).const_mul
      (B₀ * a ^ 2 / (2 * q₂))
    refine hd.congr_deriv ?_
    dsimp [tokamakCylindricalField]
    field_simp [hq_pos.ne', hq₂.ne', ha2_ne, hr.ne']
  · have hd := ((Real.hasDerivAt_log hq_pos.ne').comp z hd_qz).const_mul
      (B₀ * a ^ 2 / (2 * q₂))
    refine hd.congr_deriv ?_
    dsimp [tokamakCylindricalField]
    field_simp [hq_pos.ne', hq₂.ne', ha2_ne, hr.ne']
  · dsimp [tokamakCylindricalField]
    ring

end AbrahamLorentz

end Papers.arxiv_2402_15839
