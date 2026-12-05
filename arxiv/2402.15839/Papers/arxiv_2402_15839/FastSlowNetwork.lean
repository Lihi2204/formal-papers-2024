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

public import Papers.arxiv_2402_15839.CouplingFlowApproximation
public import Papers.arxiv_2402_15839.IMEXConvergence
public import Papers.arxiv_2402_15839.SchurBilinearNetwork

/-!
# Fast-Slow Neural Networks (FSNNs), Data-Driven Closure, and Training Losses

This module formalizes Section 3.0 (Definition 3.1 and Theorem 3.2), the Section 3.4 data-driven
slow-manifold closure procedure (`main.tex:1364–1370`), and Section 4 (trajectory and slow-manifold
training loss functionals, eqs. 4.1–4.4) of *Fast-Slow Neural Networks for Learning Singularly
Perturbed Dynamical Systems* (`arXiv:2402.15839`, May 2025 version):

1. **Coordinate Splitting and Matrix/State Packing (`CoordinateHelpers`)**:
   - `projFast`, `projSlow`, `joinFastSlow`, `packStateParam`, `unpackStateParam`, `vecToMatrix`,
     `matrixToVec`.
2. **Section 3.0 & Section 3.4 — FSNN Architecture and Data-Driven Closure**:
   - `FSNNModel`, `FSNNModel.toSchurData`, `FSNNModel.toSchurData_isCanonical_and_hurwitz`:
     bundles the invertible coupling flow network (`inn`), negative Schur form network (`θT`),
     low-rank bilinear map network (`θB`), feedforward MLPs (`θC`, `θg`), and IMEX Butcher tableau
     (`tab`).
   - `FSNNModel.predictFastSlow`, `FSNNModel.predictSeries` (`\label{def:fsnn}`, eq. 3.1),
     `FSNNModel.predictSeries_zero`, `FSNNModel.predictSlowClosureSeries` (`main.tex:1364–1370`),
     `FSNNModel.predictSeries_eq_slowClosure_of_projFast_zero`.
3. **Theorem 3.2 — FSNN Universal Trajectory Approximation (`\label{thm:fsnnapprox}`)**:
   - `fsnn_universal_approx`, `fsnn_universal_approx_const_fastLinearization`,
     `exists_fsnn_universal_approx_witness`.
4. **Section 4 — Training Loss Functionals (`\label{sec:numerical}`, eqs. 4.1–4.4)**:
   - `trapezoidalSqError`, `TrajectorySample`, `ManifoldSample`, `fsnnSystemLoss`, `fsnnFastLoss`,
     `fsnnSlowLoss`, `fsnnManifoldLoss`, `fsnnTotalLoss`, `fsnnTotalLoss_nonneg`,
     `fsnnTotalLoss_eq_zero_iff`.

## Source correspondence

* Source file: `main.tex` (`arXiv:2402.15839`).
* Section 3.0 (`\label{def:fsnn}`, `\label{thm:fsnnapprox}`, `main.tex:694–761`): `FSNNModel`,
  `FSNNModel.predictSeries`, `fsnn_universal_approx`,
  `fsnn_universal_approx_const_fastLinearization`.
* Section 3.4 (`main.tex:1364–1370`): `FSNNModel.predictSlowClosureSeries`,
  `FSNNModel.predictSeries_eq_slowClosure_of_projFast_zero`.
* Section 4 (`\label{sec:numerical}`, `main.tex:1425–1501`): `trapezoidalSqError`,
  `fsnnSystemLoss`, `fsnnFastLoss`, `fsnnSlowLoss`, `fsnnManifoldLoss`, `fsnnTotalLoss`,
  `fsnnTotalLoss_nonneg`, `fsnnTotalLoss_eq_zero_iff`.

## Formalization notes

* Inherited from Section 3.1 (`erratum_def_coupling_dim_one`) and Section 3.2: ambient dimension
  satisfies $N_y + N_x \ge 2$ so the invertible coupling flow network admits a nontrivial split
  $1 \le d < N_y + N_x$, and the target fast linearization $T(x)$ lies in canonical real Schur
  form (`NegativeSchurParams`).
-/

public section

namespace Papers.arxiv_2402_15839

open Filter Function Matrix Metric Set Topology
open scoped ContDiff NNReal Polynomial

/-! ### 1. Coordinate Splitting and Matrix/State Packing Helpers -/

section CoordinateHelpers

/-- Projects $w = (y, x) \in \mathbb{R}^{N_y + N_x}$ onto its fast component
$y \in \mathbb{R}^{N_y}$ (`main.tex:296`, `715–717`). -/
def projFast {Nx Ny : ℕ} (w : EuclideanSpace ℝ (Fin (Ny + Nx))) :
    EuclideanSpace ℝ (Fin Ny) :=
  WithLp.toLp 2 fun i : Fin Ny ↦ w.ofLp (Fin.castAdd Nx i)

/-- Projects $w = (y, x) \in \mathbb{R}^{N_y + N_x}$ onto its slow component
$x \in \mathbb{R}^{N_x}$ (`main.tex:296`, `715–717`). -/
def projSlow {Nx Ny : ℕ} (w : EuclideanSpace ℝ (Fin (Ny + Nx))) :
    EuclideanSpace ℝ (Fin Nx) :=
  WithLp.toLp 2 fun j : Fin Nx ↦ w.ofLp (Fin.natAdd Ny j)

/-- Concatenates fast coordinates $y \in \mathbb{R}^{N_y}$ and slow coordinates
$x \in \mathbb{R}^{N_x}$ into $(y, x) \in \mathbb{R}^{N_y + N_x}$ (`main.tex:715–717`). -/
def joinFastSlow {Nx Ny : ℕ} (y : EuclideanSpace ℝ (Fin Ny)) (x : EuclideanSpace ℝ (Fin Nx)) :
    EuclideanSpace ℝ (Fin (Ny + Nx)) :=
  WithLp.toLp 2 (Fin.addCases y.ofLp x.ofLp)

@[simp]
theorem projFast_joinFastSlow {Nx Ny : ℕ} (y : EuclideanSpace ℝ (Fin Ny))
    (x : EuclideanSpace ℝ (Fin Nx)) :
    projFast (joinFastSlow y x) = y := by
  ext i; simp [projFast, joinFastSlow]

@[simp]
theorem projSlow_joinFastSlow {Nx Ny : ℕ} (y : EuclideanSpace ℝ (Fin Ny))
    (x : EuclideanSpace ℝ (Fin Nx)) :
    projSlow (joinFastSlow y x) = x := by
  ext j; simp [projSlow, joinFastSlow]

@[simp]
theorem joinFastSlow_proj {Nx Ny : ℕ} (w : EuclideanSpace ℝ (Fin (Ny + Nx))) :
    joinFastSlow (projFast w) (projSlow w) = w := by
  ext k
  refine Fin.addCases (m := Ny) (n := Nx) (motive := fun idx ↦
    (joinFastSlow (projFast w) (projSlow w)).ofLp idx = w.ofLp idx)
    (fun i ↦ by simp [joinFastSlow, projFast])
    (fun j ↦ by simp [joinFastSlow, projSlow]) k

theorem projFast_sub {Nx Ny : ℕ} (u v : EuclideanSpace ℝ (Fin (Ny + Nx))) :
    projFast u - projFast v = projFast (u - v) := by
  ext i; rfl

theorem projSlow_sub {Nx Ny : ℕ} (u v : EuclideanSpace ℝ (Fin (Ny + Nx))) :
    projSlow u - projSlow v = projSlow (u - v) := by
  ext j; rfl

theorem joinFastSlow_sub {Nx Ny : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin Ny))
    (x₁ x₂ : EuclideanSpace ℝ (Fin Nx)) :
    joinFastSlow y₁ x₁ - joinFastSlow y₂ x₂ = joinFastSlow (y₁ - y₂) (x₁ - x₂) := by
  ext k
  refine Fin.addCases (m := Ny) (n := Nx) (motive := fun idx ↦
    (joinFastSlow y₁ x₁ - joinFastSlow y₂ x₂).ofLp idx =
      (joinFastSlow (y₁ - y₂) (x₁ - x₂)).ofLp idx)
    (fun i ↦ by simp [joinFastSlow])
    (fun j ↦ by simp [joinFastSlow]) k

theorem norm_sq_joinFastSlow {Nx Ny : ℕ} (y : EuclideanSpace ℝ (Fin Ny))
    (x : EuclideanSpace ℝ (Fin Nx)) :
    ‖joinFastSlow y x‖ ^ 2 = ‖y‖ ^ 2 + ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_add]
  simp [joinFastSlow]

theorem norm_joinFastSlow_le {Nx Ny : ℕ} (y : EuclideanSpace ℝ (Fin Ny))
    (x : EuclideanSpace ℝ (Fin Nx)) :
    ‖joinFastSlow y x‖ ≤ ‖y‖ + ‖x‖ := by
  have hsq : ‖joinFastSlow y x‖ ^ 2 ≤ (‖y‖ + ‖x‖) ^ 2 := by
    rw [norm_sq_joinFastSlow]
    nlinarith [norm_nonneg y, norm_nonneg x]
  nlinarith [norm_nonneg (joinFastSlow y x), norm_nonneg y, norm_nonneg x]

theorem norm_projFast_le {Nx Ny : ℕ} (w : EuclideanSpace ℝ (Fin (Ny + Nx))) :
    ‖projFast w‖ ≤ ‖w‖ := by
  have hsq : ‖projFast w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have heq := norm_sq_joinFastSlow (projFast w) (projSlow w)
    rw [joinFastSlow_proj] at heq
    nlinarith [sq_nonneg ‖projSlow w‖]
  nlinarith [norm_nonneg (projFast w), norm_nonneg w]

theorem norm_projSlow_le {Nx Ny : ℕ} (w : EuclideanSpace ℝ (Fin (Ny + Nx))) :
    ‖projSlow w‖ ≤ ‖w‖ := by
  have hsq : ‖projSlow w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have heq := norm_sq_joinFastSlow (projFast w) (projSlow w)
    rw [joinFastSlow_proj] at heq
    nlinarith [sq_nonneg ‖projFast w‖]
  nlinarith [norm_nonneg (projSlow w), norm_nonneg w]

theorem continuous_projFast {Nx Ny : ℕ} :
    Continuous (projFast (Nx := Nx) (Ny := Ny)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    (continuous_apply (Fin.castAdd Nx i)).comp (PiLp.continuous_ofLp 2 _))

theorem continuous_projSlow {Nx Ny : ℕ} :
    Continuous (projSlow (Nx := Nx) (Ny := Ny)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
    (continuous_apply (Fin.natAdd Ny j)).comp (PiLp.continuous_ofLp 2 _))

theorem continuous_joinFastSlow {Nx Ny : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin Ny) × EuclideanSpace ℝ (Fin Nx) ↦
      joinFastSlow p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦ ?_)
  by_cases h : idx.1 < Ny
  · rw [show idx = Fin.castAdd Nx ⟨idx.1, h⟩ from Fin.ext rfl]
    simp only [Fin.addCases_left]
    exact (EuclideanSpace.proj (⟨idx.1, h⟩ : Fin Ny)).continuous.comp continuous_fst
  · rw [show idx = Fin.natAdd Ny ⟨idx.1 - Ny, by omega⟩ from Fin.ext (by simp; omega)]
    simp only [Fin.addCases_right]
    exact (EuclideanSpace.proj (⟨idx.1 - Ny, by omega⟩ : Fin Nx)).continuous.comp continuous_snd

/-- Packs $(x, y, \epsilon) \in \mathbb{R}^{N_x} \times \mathbb{R}^{N_y} \times \mathbb{R}$ into a
single vector in $\mathbb{R}^{N_x + N_y + 1}$ for MLP evaluation. -/
def packStateParam {Nx Ny : ℕ} (x : EuclideanSpace ℝ (Fin Nx)) (y : EuclideanSpace ℝ (Fin Ny))
    (ε : ℝ) : EuclideanSpace ℝ (Fin (Nx + Ny + 1)) :=
  WithLp.toLp 2 (Fin.addCases (Fin.addCases x.ofLp y.ofLp) (fun _ : Fin 1 ↦ ε))

/-- Unpacks $q \in \mathbb{R}^{N_x + N_y + 1}$ into $(x, y, \epsilon)$. -/
def unpackStateParam {Nx Ny : ℕ} (q : EuclideanSpace ℝ (Fin (Nx + Ny + 1))) :
    EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ :=
  (WithLp.toLp 2 fun i : Fin Nx ↦ q.ofLp (Fin.castAdd 1 (Fin.castAdd Ny i)),
   WithLp.toLp 2 fun j : Fin Ny ↦ q.ofLp (Fin.castAdd 1 (Fin.natAdd Nx j)),
   q.ofLp (Fin.natAdd (Nx + Ny) 0))

@[simp]
theorem unpackStateParam_packStateParam {Nx Ny : ℕ} (x : EuclideanSpace ℝ (Fin Nx))
    (y : EuclideanSpace ℝ (Fin Ny)) (ε : ℝ) :
    unpackStateParam (packStateParam x y ε) = (x, y, ε) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i; simp [unpackStateParam, packStateParam]
  · ext j; simp [unpackStateParam, packStateParam]
  · simp [unpackStateParam, packStateParam]

theorem continuous_packStateParam {Nx Ny : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) × ℝ ↦
      packStateParam p.1 p.2.1 p.2.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦ ?_)
  by_cases h1 : idx.1 < Nx + Ny
  · by_cases h2 : idx.1 < Nx
    · rw [show idx = Fin.castAdd 1 (Fin.castAdd Ny ⟨idx.1, h2⟩) from Fin.ext rfl]
      simp only [Fin.addCases_left]
      exact (EuclideanSpace.proj (⟨idx.1, h2⟩ : Fin Nx)).continuous.comp continuous_fst
    · rw [show idx = Fin.castAdd 1 (Fin.natAdd Nx ⟨idx.1 - Nx, by omega⟩) from
          Fin.ext (by simp; omega)]
      simp only [Fin.addCases_left, Fin.addCases_right]
      exact (EuclideanSpace.proj (⟨idx.1 - Nx, by omega⟩ : Fin Ny)).continuous.comp
        (continuous_fst.comp continuous_snd)
  · rw [show idx = Fin.natAdd (Nx + Ny) ⟨idx.1 - (Nx + Ny), by omega⟩ from
        Fin.ext (by simp; omega)]
    simp only [Fin.addCases_right]
    exact continuous_snd.comp continuous_snd

theorem continuous_unpackStateParam {Nx Ny : ℕ} :
    Continuous (unpackStateParam (Nx := Nx) (Ny := Ny)) := by
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (continuous_apply _).comp (PiLp.continuous_ofLp 2 _))
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      (continuous_apply _).comp (PiLp.continuous_ofLp 2 _))
  · exact (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)

/-- Reshapes a flat vector in $\mathbb{R}^{N_y^2}$ into an $N_y \times N_y$ real matrix. -/
def vecToMatrix (Ny : ℕ) (v : EuclideanSpace ℝ (Fin (Ny * Ny))) : Matrix (Fin Ny) (Fin Ny) ℝ :=
  Matrix.of fun i j ↦ v.ofLp ⟨i.1 * Ny + j.1, by
    have hi := i.2; have hj := j.2
    calc i.1 * Ny + j.1 < i.1 * Ny + Ny := by omega
      _ = (i.1 + 1) * Ny := by ring
      _ ≤ Ny * Ny := Nat.mul_le_mul_right Ny hi⟩

/-- Flattens an $N_y \times N_y$ real matrix into $\mathbb{R}^{N_y^2}$. -/
def matrixToVec (Ny : ℕ) (M : Matrix (Fin Ny) (Fin Ny) ℝ) :
    EuclideanSpace ℝ (Fin (Ny * Ny)) :=
  WithLp.toLp 2 fun idx ↦
    if h : idx.1 / Ny < Ny ∧ idx.1 % Ny < Ny then
      M ⟨idx.1 / Ny, h.1⟩ ⟨idx.1 % Ny, h.2⟩
    else 0

@[simp]
theorem vecToMatrix_matrixToVec {Ny : ℕ} (M : Matrix (Fin Ny) (Fin Ny) ℝ) :
    vecToMatrix Ny (matrixToVec Ny M) = M := by
  ext i j
  have hNy : 0 < Ny := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 i
  have hdiv : (i.1 * Ny + j.1) / Ny = i.1 := by
    rw [mul_comm, Nat.mul_add_div hNy, Nat.div_eq_of_lt j.2, add_zero]
  have hmod : (i.1 * Ny + j.1) % Ny = j.1 := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  have hok : (i.1 * Ny + j.1) / Ny < Ny ∧ (i.1 * Ny + j.1) % Ny < Ny := by
    rw [hdiv, hmod]; exact ⟨i.2, j.2⟩
  dsimp only [vecToMatrix, Matrix.of_apply, matrixToVec, WithLp.ofLp_toLp]
  rw [dite_eq_left hok]
  have hi_eq : (⟨(i.1 * Ny + j.1) / Ny, hok.1⟩ : Fin Ny) = i := Fin.ext hdiv
  have hj_eq : (⟨(i.1 * Ny + j.1) % Ny, hok.2⟩ : Fin Ny) = j := Fin.ext hmod
  rw [hi_eq, hj_eq]

theorem abs_vecToMatrix_sub_le_norm {Ny : ℕ} (u v : EuclideanSpace ℝ (Fin (Ny * Ny)))
    (i j : Fin Ny) :
    |vecToMatrix Ny u i j - vecToMatrix Ny v i j| ≤ ‖u - v‖ := by
  let idx : Fin (Ny * Ny) := ⟨i.1 * Ny + j.1, by
    have hi := i.2; have hj := j.2
    calc i.1 * Ny + j.1 < i.1 * Ny + Ny := by omega
      _ = (i.1 + 1) * Ny := by ring
      _ ≤ Ny * Ny := Nat.mul_le_mul_right Ny hi⟩
  have heq : vecToMatrix Ny u i j - vecToMatrix Ny v i j = (u - v).ofLp idx := rfl
  rw [heq]
  have hsq : ((u - v).ofLp idx) ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have ht : ((u - v).ofLp idx) ^ 2 = ‖(u - v).ofLp idx‖ ^ 2 := by simp [Real.norm_eq_abs]
    rw [ht]
    exact Finset.single_le_sum (f := fun k : Fin (Ny * Ny) ↦ ‖(u - v).ofLp k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ idx)
  nlinarith [abs_nonneg ((u - v).ofLp idx), sq_abs ((u - v).ofLp idx), norm_nonneg (u - v)]

end CoordinateHelpers

/-! ### 2. Fast-Slow Neural Network Architecture (Definition 3.1) and Closure -/

section FSNNArchitecture

/-- **Fast-Slow Neural Network (`FSNNModel`, Definition 3.1, `\label{def:fsnn}`,
`main.tex:694–722`)**: packages an $\epsilon$-indexed invertible coupling flow network (`inn`),
a negative Schur form MLP (`θT`), a low-rank bilinear map MLP (`θB`), feedforward MLPs (`θC`,
`θg`), and a diagonally implicit-explicit Runge–Kutta Butcher tableau (`tab`). -/
structure FSNNModel (Nx Ny K_inn W_T R_B W_B W_C W_g s_rk : ℕ) where
  /-- Invertible coupling flow network representing $h(\cdot; \epsilon)$ (`eval`) and
  $h^{-1}(\cdot; \epsilon)$ (`invEval`). -/
  inn : ℝ → MLPInvertibleCouplingFlowNet (Ny + Nx) K_inn
  /-- Single-hidden-layer $\tanh$-MLP parameters for the negative Schur form network $T(x)$. -/
  θT : (ShallowNetwork.singleHiddenLayerSpec Nx W_T
    ((Ny / 2) * 4 + 1 + Ny * Ny) Real.tanh).Parameters
  /-- Single-hidden-layer $\tanh$-MLP parameters for the rank-$R_B$ bilinear map network
  $B(x, y, \epsilon)$. -/
  θB : (ShallowNetwork.singleHiddenLayerSpec (Nx + Ny + 1) W_B
    (R_B * Ny * Ny + R_B * Ny * Ny) Real.tanh).Parameters
  /-- Single-hidden-layer $\tanh$-MLP parameters for the matrix network $C(x, y, \epsilon)$. -/
  θC : (ShallowNetwork.singleHiddenLayerSpec (Nx + Ny + 1) W_C (Ny * Ny) Real.tanh).Parameters
  /-- Single-hidden-layer $\tanh$-MLP parameters for the slow RHS network $g(x, y, \epsilon)$. -/
  θg : (ShallowNetwork.singleHiddenLayerSpec (Nx + Ny + 1) W_g Nx Real.tanh).Parameters
  /-- Diagonally implicit-explicit Runge–Kutta Butcher tableau. -/
  tab : IMEXButcherTableau s_rk

/-- Decodes the inner ODE neural subnetworks of `model` into `SchurNormalFormData Nx Ny`
(`main.tex:705–712`). -/
noncomputable def FSNNModel.toSchurData {Nx Ny K_inn W_T R_B W_B W_C W_g s_rk : ℕ}
    (model : FSNNModel Nx Ny K_inn W_T R_B W_B W_C W_g s_rk) :
    SchurNormalFormData Nx Ny where
  T x :=
    (NegativeSchurParams.ofFlatVec Ny
      (WithLp.toLp 2 ((ShallowNetwork.singleHiddenLayerSpec Nx W_T
        ((Ny / 2) * 4 + 1 + Ny * Ny) Real.tanh).realize model.θT x.ofLp))).toMatrix
  B x y ε :=
    (LowRankBilinearNet.ofFlatVec Ny Ny Ny R_B
      (WithLp.toLp 2 ((ShallowNetwork.singleHiddenLayerSpec (Nx + Ny + 1) W_B
        (R_B * Ny * Ny + R_B * Ny * Ny) Real.tanh).realize model.θB
        (packStateParam x y ε).ofLp))).toCLM
  C x y ε :=
    vecToMatrix Ny
      (WithLp.toLp 2 ((ShallowNetwork.singleHiddenLayerSpec (Nx + Ny + 1) W_C
        (Ny * Ny) Real.tanh).realize model.θC (packStateParam x y ε).ofLp))
  g x y ε :=
    WithLp.toLp 2 ((ShallowNetwork.singleHiddenLayerSpec (Nx + Ny + 1) W_g
      Nx Real.tanh).realize model.θg (packStateParam x y ε).ofLp)

/-- Every `FSNNModel` structurally enforces canonical $2 \times 2$ block real Schur form and
Hurwitz stability of $T(x)$ at all $x \in \mathbb{R}^{N_x}$. -/
theorem FSNNModel.toSchurData_isCanonical_and_hurwitz {Nx Ny K_inn W_T R_B W_B W_C W_g s_rk : ℕ}
    (model : FSNNModel Nx Ny K_inn W_T R_B W_B W_C W_g s_rk)
    (x : EuclideanSpace ℝ (Fin Nx)) :
    (model.toSchurData.T x).IsCanonicalRealSchurForm ∧
      (model.toSchurData.T x).IsHurwitzStable := by
  have h := negativeSchurMatrix_isCanonical_and_hurwitz
    (NegativeSchurParams.ofFlatVec Ny
      (WithLp.toLp 2 ((ShallowNetwork.singleHiddenLayerSpec Nx W_T
        ((Ny / 2) * 4 + 1 + Ny * Ny) Real.tanh).realize model.θT x.ofLp)))
  exact ⟨h.1, h.2.2⟩

/-- Latent fast-slow rollout $\{(\tilde{x}_n, \tilde{y}_n)\}_{n=0}^{N_t}$ generated by `model` from
initial state $z_0 \in \mathbb{R}^{N_y + N_x}$ (`main.tex:701–708`, `1440–1445`). -/
noncomputable def FSNNModel.predictFastSlow {Nx Ny K_inn W_T R_B W_B W_C W_g s_rk Nt : ℕ}
    (model : FSNNModel Nx Ny K_inn W_T R_B W_B W_C W_g s_rk)
    (ε : ℝ) (t : Fin (Nt + 1) → ℝ) (z₀ : EuclideanSpace ℝ (Fin (Ny + Nx))) :
    Fin (Nt + 1) → EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) :=
  let w₀ := (model.inn ε).toNet.eval z₀
  imexRollout model.tab model.toSchurData ε t (projSlow w₀, projFast w₀)

/-- Predicted original-coordinate time series $\{\tilde{z}_n\}_{n=0}^{N_t}$ via eq. (3.1)
(`\label{def:fsnn}`, `main.tex:714–720`). -/
noncomputable def FSNNModel.predictSeries {Nx Ny K_inn W_T R_B W_B W_C W_g s_rk Nt : ℕ}
    (model : FSNNModel Nx Ny K_inn W_T R_B W_B W_C W_g s_rk)
    (ε : ℝ) (t : Fin (Nt + 1) → ℝ) (z₀ : EuclideanSpace ℝ (Fin (Ny + Nx)))
    (n : Fin (Nt + 1)) : EuclideanSpace ℝ (Fin (Ny + Nx)) :=
  let xy := model.predictFastSlow ε t z₀ n
  (model.inn ε).toNet.invEval (joinFastSlow xy.2 xy.1)

/-- Exact reconstruction at $n = 0$: `model.predictSeries ε t z₀ 0 = z₀`. -/
@[simp]
theorem FSNNModel.predictSeries_zero {Nx Ny K_inn W_T R_B W_B W_C W_g s_rk Nt : ℕ}
    (model : FSNNModel Nx Ny K_inn W_T R_B W_B W_C W_g s_rk)
    (ε : ℝ) (t : Fin (Nt + 1) → ℝ) (z₀ : EuclideanSpace ℝ (Fin (Ny + Nx))) :
    model.predictSeries ε t z₀ 0 = z₀ := by
  simp [FSNNModel.predictSeries, FSNNModel.predictFastSlow, joinFastSlow_proj]

/-- **Data-Driven Slow-Manifold Closure Procedure (`main.tex:1364–1370`)**: maps $z_0 \mapsto x_0 =
\mathrm{projSlow}(h(z_0; \epsilon))$, projects onto $y = 0$, integrates $x_n$ explicitly via eq.
(3.22) (`imexSlowRollout`), and lifts $(0, x_n)$ back via $h^{-1}(\cdot; \epsilon)$. -/
noncomputable def FSNNModel.predictSlowClosureSeries
    {Nx Ny K_inn W_T R_B W_B W_C W_g s_rk Nt : ℕ}
    (model : FSNNModel Nx Ny K_inn W_T R_B W_B W_C W_g s_rk)
    (ε : ℝ) (t : Fin (Nt + 1) → ℝ) (z₀ : EuclideanSpace ℝ (Fin (Ny + Nx)))
    (n : Fin (Nt + 1)) : EuclideanSpace ℝ (Fin (Ny + Nx)) :=
  let x₀ := projSlow ((model.inn ε).toNet.eval z₀)
  let x_n := imexSlowRollout model.tab model.toSchurData ε t x₀ n
  (model.inn ε).toNet.invEval (joinFastSlow 0 x_n)

/-- Whenever $z_0$ maps onto the rectified slow manifold $y_0 = 0$, full FSNN rollout
`predictSeries` coincides **identically** with `predictSlowClosureSeries` at every step $n$. -/
theorem FSNNModel.predictSeries_eq_slowClosure_of_projFast_zero
    {Nx Ny K_inn W_T R_B W_B W_C W_g s_rk Nt : ℕ}
    (model : FSNNModel Nx Ny K_inn W_T R_B W_B W_C W_g s_rk)
    (ε : ℝ) (t : Fin (Nt + 1) → ℝ) (z₀ : EuclideanSpace ℝ (Fin (Ny + Nx)))
    (hy₀ : projFast ((model.inn ε).toNet.eval z₀) = 0) (n : Fin (Nt + 1)) :
    model.predictSeries ε t z₀ n = model.predictSlowClosureSeries ε t z₀ n := by
  dsimp only [FSNNModel.predictSeries, FSNNModel.predictFastSlow,
    FSNNModel.predictSlowClosureSeries]
  rw [hy₀, imexRollout_zero_fast]

end FSNNArchitecture

/-! ### 3. FSNN Universal Trajectory Approximation (Theorem 3.2) -/

section FSNNUniversalApproximation

/-- **Universal Trajectory Approximation Theorem for Fast-Slow Neural Networks (Theorem 3.2,
`\label{thm:fsnnapprox}`, `main.tex:732–761`)**: let $N_y + N_x \ge 2$, let `tab` be a consistent
`IMEXButcherTableau`, let $(h, h_{\mathrm{inv}})$ be a $C^1$-diffeomorphism transforming original
coordinates $z \in \mathbb{R}^{N_y + N_x}$ into modified Fenichel–Schur coordinates $(y, x)$
governed by a $C^1$ `SchurNormalFormData` `snf` with continuous canonical Hurwitz parameterization
`pT`, and let $K_z \subseteq \mathbb{R}^{N_y + N_x}$ be a compact region near the slow manifold.
Then for every tolerance $\eta > 0$, there exist network dimensions, an `FSNNModel`, and a
step-size threshold $\delta_t > 0$ such that for every trajectory $z(t)$ in $K_z$ on $[t_0, t_f]$
and every monotone grid with $\max_n (t_n - t_{n-1}) < \delta_t$,
$\|\mathrm{model.predictSeries}\,\epsilon\,t\,(z(t_0))\,n - z(t_n)\| < \eta$ for all $n$. -/
theorem fsnn_universal_approx {Nx Ny s_rk : ℕ} (hdim : 2 ≤ Ny + Nx)
    (tab : IMEXButcherTableau s_rk) (hcons : tab.IsFirstOrderConsistent)
    {h h_inv : EuclideanSpace ℝ (Fin (Ny + Nx)) → EuclideanSpace ℝ (Fin (Ny + Nx))}
    (hh_cd : ContDiff ℝ 1 h) (hh_inv_cd : ContDiff ℝ 1 h_inv)
    (hh_left : LeftInverse h_inv h) (hh_right : RightInverse h_inv h)
    (snf : SchurNormalFormData Nx Ny) (ε : ℝ)
    {t₀ tf : ℝ} (ht : t₀ ≤ tf)
    {pT : EuclideanSpace ℝ (Fin Nx) → NegativeSchurParams Ny}
    (hpT_eq : ∀ x, snf.T x = (pT x).toMatrix)
    (hpT_cont : Continuous (fun x ↦ (pT x).toFlatVec))
    (hT_cd : ∀ i j : Fin Ny, ContDiff ℝ 1 (fun x ↦ snf.T x i j))
    (hB_cd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦
      snf.B p.1 p.2 ε))
    (hC_cd : ∀ i j : Fin Ny, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦ snf.C p.1 p.2 ε i j))
    (hg_cd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦
      snf.g p.1 p.2 ε))
    {Kz : Set (EuclideanSpace ℝ (Fin (Ny + Nx)))} (hKz : IsCompact Kz)
    {η : ℝ} (hη : 0 < η) :
    ∃ (K_inn W_T W_B W_C W_g : ℕ)
      (model : FSNNModel Nx Ny K_inn W_T (min Ny Ny) W_B W_C W_g s_rk) (δ_t : ℝ),
      0 < δ_t ∧
      ∀ (z_tr : ℝ → EuclideanSpace ℝ (Fin (Ny + Nx))),
        (∀ τ ∈ Set.Icc t₀ tf, z_tr τ ∈ Kz) →
        snf.IsFastTrajectory ε (fun τ ↦ projSlow (h (z_tr τ)))
          (fun τ ↦ projFast (h (z_tr τ))) (Set.Icc t₀ tf) →
      ∀ {Nt : ℕ} (t : Fin (Nt + 1) → ℝ),
        t 0 = t₀ → t (Fin.last Nt) = tf →
        (∀ n : Fin Nt, t n.castSucc ≤ t n.succ ∧ t n.succ - t n.castSucc < δ_t) →
      ∀ n : Fin (Nt + 1),
        ‖model.predictSeries ε t (z_tr t₀) n - z_tr (t n)‖ < η := by
  let Kw := h '' Kz
  have hKw : IsCompact Kw := hKz.image hh_cd.continuous
  let Kx := projSlow '' Kw
  let Ky := projFast '' Kw
  have hKx : IsCompact Kx := hKw.image continuous_projSlow
  have hKy : IsCompact Ky := hKw.image continuous_projFast
  obtain ⟨Rw0, hKw_sub⟩ := hKw.isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin (Ny + Nx)))
  let Kw_big := Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Ny + Nx))) (max Rw0 0 + 2)
  have hKw_big_comp : IsCompact Kw_big := ProperSpace.isCompact_closedBall 0 (max Rw0 0 + 2)
  have hh_inv_uc : UniformContinuousOn h_inv Kw_big :=
    hKw_big_comp.uniformContinuousOn_of_continuous hh_inv_cd.continuous.continuousOn
  obtain ⟨δ_w0, hδ_w0_pos, hδ_w0⟩ :=
    Metric.uniformContinuousOn_iff.mp hh_inv_uc (η / 2) (half_pos hη)
  let δ_w : ℝ := min 1 δ_w0
  have hδ_w_pos : 0 < δ_w := lt_min zero_lt_one hδ_w0_pos
  have hT_hurw : ∀ x, (snf.T x).IsHurwitzStable := fun x ↦ by
    rw [hpT_eq x]
    exact (negativeSchurMatrix_isCanonical_and_hurwitz (pT x)).2.2
  obtain ⟨R_tube, δ_model, δ_init, δ_t, hR_tube, hδ_model, hδ_init, hδ_t, _, hroll_approx⟩ :=
    imexRollout_approx_trajectory tab hcons snf ε ht hKx hKy hT_hurw hT_cd hB_cd hC_cd hg_cd
      (div_pos hδ_w_pos (by norm_num : (0 : ℝ) < 3))
  -- 1. Invertible coupling flow network `inn_ε` approximating `h` on `Kz` and `h_inv` on `Kw_big`
  obtain ⟨K_inn, inn_ε, _, _, hinn_fwd, hinn_inv⟩ :=
    invertibleCouplingFlowNet_universal_approx_symm hdim hh_cd hh_inv_cd hh_left hh_right
      hKz hKw_big_comp (lt_min hδ_init (half_pos hη))
  -- 2. Negative Schur form network `θT` on `closedBall 0 R_tube`
  obtain ⟨W_T, _, θT, _, hθT_err⟩ :=
    exists_negativeSchur_mlp_approx (ProperSpace.isCompact_closedBall 0 R_tube)
      hpT_cont.continuousOn hδ_model
  -- Compact packed domain `K_pack ⊆ ℝ^{Nx + Ny + 1}` (nonempty since `0 ∈ closedBall 0 R_tube`)
  let Box_tube := Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_tube ×ˢ
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin Ny)) R_tube
  have hBox_comp : IsCompact Box_tube :=
    (ProperSpace.isCompact_closedBall 0 R_tube).prod (ProperSpace.isCompact_closedBall 0 R_tube)
  let K_pack := (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦
    packStateParam p.1 p.2 ε) '' Box_tube
  have hK_pack : IsCompact K_pack := hBox_comp.image
    (continuous_packStateParam.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
  -- 3. Low-rank bilinear map network `θB` on `K_pack`
  let B_target (q : EuclideanSpace ℝ (Fin (Nx + Ny + 1))) :=
    let u := unpackStateParam q
    snf.B u.1 u.2.1 ε
  have hB_target_cont : Continuous B_target :=
    hB_cd.continuous.comp
      ((continuous_fst.comp continuous_unpackStateParam).prodMk
        ((continuous_fst.comp continuous_snd).comp continuous_unpackStateParam))
  obtain ⟨W_B, _, θB, hθB_err⟩ :=
    exists_stateDependent_lowRankBilinear_mlp_approx hK_pack hB_target_cont.continuousOn hδ_model
  -- 4. Feedforward MLP `θC` for `C` on `K_pack`
  let C_target (q : EuclideanSpace ℝ (Fin (Nx + Ny + 1))) :
      EuclideanSpace ℝ (Fin (Ny * Ny)) :=
    let u := unpackStateParam q
    matrixToVec Ny (snf.C u.1 u.2.1 ε)
  have hC_target_cont : Continuous C_target := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦ ?_)
    dsimp only [C_target, matrixToVec]
    split_ifs with hok
    · exact (hC_cd ⟨idx.1 / Ny, hok.1⟩ ⟨idx.1 % Ny, hok.2⟩).continuous.comp
        ((continuous_fst.comp continuous_unpackStateParam).prodMk
          ((continuous_fst.comp continuous_snd).comp continuous_unpackStateParam))
    · exact continuous_const
  let fC_map : C(K_pack, EuclideanSpace ℝ (Fin (Ny * Ny))) :=
    ⟨fun q ↦ C_target q.1, hC_target_cont.comp continuous_subtype_val⟩
  obtain ⟨W_C, _, θC, hθC_err, -, -⟩ :=
    ShallowNetwork.exists_mlp_realize_sub_lt_of_continuous_not_polynomial
      ShallowNetwork.contDiff_tanh.continuous not_polynomial_tanh hK_pack fC_map hδ_model
  -- 5. Feedforward MLP `θg` for `g` on `K_pack`
  let g_target (q : EuclideanSpace ℝ (Fin (Nx + Ny + 1))) : EuclideanSpace ℝ (Fin Nx) :=
    let u := unpackStateParam q
    snf.g u.1 u.2.1 ε
  have hg_target_cont : Continuous g_target :=
    hg_cd.continuous.comp
      ((continuous_fst.comp continuous_unpackStateParam).prodMk
        ((continuous_fst.comp continuous_snd).comp continuous_unpackStateParam))
  let fg_map : C(K_pack, EuclideanSpace ℝ (Fin Nx)) :=
    ⟨fun q ↦ g_target q.1, hg_target_cont.comp continuous_subtype_val⟩
  obtain ⟨W_g, _, θg, hθg_err, -, -⟩ :=
    ShallowNetwork.exists_mlp_realize_sub_lt_of_continuous_not_polynomial
      ShallowNetwork.contDiff_tanh.continuous not_polynomial_tanh hK_pack fg_map hδ_model
  let model : FSNNModel Nx Ny K_inn W_T (min Ny Ny) W_B W_C W_g s_rk :=
    { inn := fun _ ↦ inn_ε
      θT := θT
      θB := θB
      θC := θC
      θg := θg
      tab := tab }
  refine ⟨K_inn, W_T, W_B, W_C, W_g, model, δ_t, hδ_t,
    fun z_tr hz_mem htraj {Nt} t ht0 htf hgrid n ↦ ?_⟩
  -- Verify `model.toSchurData` approximates `snf` within `δ_model` on `closedBall 0 R_tube`
  have hT_app : ∀ x ∈ Metric.closedBall 0 R_tube, ∀ i j : Fin Ny,
      |model.toSchurData.T x i j - snf.T x i j| ≤ δ_model := fun x hx i j ↦ by
    rw [hpT_eq x]
    exact (hθT_err x hx i j).le
  have hBCg_app : ∀ x ∈ Metric.closedBall 0 R_tube, ∀ y ∈ Metric.closedBall 0 R_tube,
      ‖model.toSchurData.B x y ε - snf.B x y ε‖ ≤ δ_model ∧
      (∀ i j : Fin Ny, |model.toSchurData.C x y ε i j - snf.C x y ε i j| ≤ δ_model) ∧
      ‖model.toSchurData.g x y ε - snf.g x y ε‖ ≤ δ_model := by
    intro x hx y hy
    have hpack_mem : packStateParam x y ε ∈ K_pack := ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · have hb := (hθB_err (packStateParam x y ε) hpack_mem).le
      simpa [FSNNModel.toSchurData, model, B_target] using hb
    · intro i j
      have hc := (hθC_err ⟨packStateParam x y ε, hpack_mem⟩).le
      have hij := abs_vecToMatrix_sub_le_norm
        (WithLp.toLp 2 ((ShallowNetwork.singleHiddenLayerSpec (Nx + Ny + 1) W_C
          (Ny * Ny) Real.tanh).realize θC (packStateParam x y ε).ofLp))
        (C_target (packStateParam x y ε)) i j
      have hC_eval : vecToMatrix Ny (C_target (packStateParam x y ε)) = snf.C x y ε := by
        simp [C_target]
      rw [hC_eval] at hij
      exact hij.trans hc
    · have hg := (hθg_err ⟨packStateParam x y ε, hpack_mem⟩).le
      have hg_eq : fg_map ⟨packStateParam x y ε, hpack_mem⟩ = snf.g x y ε := by
        simp [fg_map, g_target]
      rw [hg_eq] at hg
      exact hg
  -- Initial condition error in `(x, y)` coordinates is `< δ_init`
  have hz0_Kz : z_tr t₀ ∈ Kz := hz_mem t₀ ⟨le_rfl, ht⟩
  let w₀_app := inn_ε.toNet.eval (z_tr t₀)
  have hw0_err : ‖w₀_app - h (z_tr t₀)‖ < δ_init :=
    (hinn_fwd (z_tr t₀) hz0_Kz).trans_le (min_le_left _ _)
  have hxy0_err : ‖(projSlow w₀_app, projFast w₀_app) -
      (projSlow (h (z_tr t₀)), projFast (h (z_tr t₀)))‖ < δ_init := by
    rw [Prod.norm_def]
    change max ‖projSlow w₀_app - projSlow (h (z_tr t₀))‖
      ‖projFast w₀_app - projFast (h (z_tr t₀))‖ < δ_init
    rw [projSlow_sub, projFast_sub]
    exact max_lt ((norm_projSlow_le _).trans_lt hw0_err) ((norm_projFast_le _).trans_lt hw0_err)
  have htr_xy : ∀ τ ∈ Set.Icc t₀ tf,
      projSlow (h (z_tr τ)) ∈ Kx ∧ projFast (h (z_tr τ)) ∈ Ky := fun τ hτ ↦
    ⟨⟨h (z_tr τ), ⟨z_tr τ, hz_mem τ hτ, rfl⟩, rfl⟩,
     ⟨h (z_tr τ), ⟨z_tr τ, hz_mem τ hτ, rfl⟩, rfl⟩⟩
  have hroll_n := hroll_approx model.toSchurData hT_app hBCg_app
    (fun τ ↦ projSlow (h (z_tr τ))) (fun τ ↦ projFast (h (z_tr τ))) htraj htr_xy
    (projSlow w₀_app, projFast w₀_app) hxy0_err t ht0 htf hgrid n
  -- Lift `(x_n, y_n)` back via `inn_ε.toNet.invEval`
  let xy_n := model.predictFastSlow ε t (z_tr t₀) n
  let w_n := joinFastSlow xy_n.2 xy_n.1
  have htn_mem : t n ∈ Set.Icc t₀ tf := by
    have hmono : Monotone t := Fin.monotone_iff_le_succ.mpr fun k ↦ (hgrid k).1
    exact ⟨ht0 ▸ hmono (Fin.zero_le n), htf ▸ hmono (Fin.le_last n)⟩
  have hwn_diff : ‖w_n - h (z_tr (t n))‖ < δ_w := by
    have h1 : ‖xy_n.1 - projSlow (h (z_tr (t n)))‖ ≤
        ‖xy_n - (projSlow (h (z_tr (t n))), projFast (h (z_tr (t n))))‖ := le_max_left _ _
    have h2 : ‖xy_n.2 - projFast (h (z_tr (t n)))‖ ≤
        ‖xy_n - (projSlow (h (z_tr (t n))), projFast (h (z_tr (t n))))‖ := le_max_right _ _
    have hjoin : w_n - h (z_tr (t n)) =
        joinFastSlow (xy_n.2 - projFast (h (z_tr (t n))))
          (xy_n.1 - projSlow (h (z_tr (t n)))) := by
      rw [← joinFastSlow_sub, joinFastSlow_proj]
    rw [hjoin]
    have hle := norm_joinFastSlow_le (xy_n.2 - projFast (h (z_tr (t n))))
      (xy_n.1 - projSlow (h (z_tr (t n))))
    have hr : ‖xy_n - (projSlow (h (z_tr (t n))), projFast (h (z_tr (t n))))‖ < δ_w / 3 := hroll_n
    linarith
  have hw_true_mem : h (z_tr (t n)) ∈ Kw_big := by
    have hm := hKw_sub ⟨z_tr (t n), hz_mem (t n) htn_mem, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hm ⊢
    linarith [le_max_left Rw0 0]
  have hwn_mem : w_n ∈ Kw_big := by
    have hm := hKw_sub ⟨z_tr (t n), hz_mem (t n) htn_mem, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hm ⊢
    have htri := norm_add_le (w_n - h (z_tr (t n))) (h (z_tr (t n)))
    rw [sub_add_cancel] at htri
    linarith [le_max_left Rw0 0, hwn_diff.le.trans (min_le_left 1 δ_w0)]
  have herr_inv1 : ‖inn_ε.toNet.invEval w_n - h_inv w_n‖ < η / 2 :=
    (hinn_inv w_n hwn_mem).trans_le (min_le_right _ _)
  have herr_inv2 : ‖h_inv w_n - z_tr (t n)‖ < η / 2 := by
    have huc := hδ_w0 w_n hwn_mem (h (z_tr (t n))) hw_true_mem
      (by rw [dist_eq_norm]; exact hwn_diff.trans_le (min_le_right 1 δ_w0))
    simpa [dist_eq_norm, hh_left (z_tr (t n))] using huc
  change ‖inn_ε.toNet.invEval w_n - z_tr (t n)‖ < η
  calc ‖inn_ε.toNet.invEval w_n - z_tr (t n)‖
      = ‖(inn_ε.toNet.invEval w_n - h_inv w_n) + (h_inv w_n - z_tr (t n))‖ := by congr 1; abel
    _ ≤ ‖inn_ε.toNet.invEval w_n - h_inv w_n‖ + ‖h_inv w_n - z_tr (t n)‖ := norm_add_le _ _
    _ < η / 2 + η / 2 := add_lt_add herr_inv1 herr_inv2
    _ = η := add_halves η

/-- **Parameter-Free Corollary of Theorem 3.2 for Constant Fast Linearization**: when $T(x) \equiv
T_0$ is a constant canonical real Schur Hurwitz matrix,
`surjective_negativeSchurMatrix_canonicalHurwitz` constructs the unconstrained `NegativeSchurParams`
automatically. -/
theorem fsnn_universal_approx_const_fastLinearization {Nx Ny s_rk : ℕ} (hdim : 2 ≤ Ny + Nx)
    (tab : IMEXButcherTableau s_rk) (hcons : tab.IsFirstOrderConsistent)
    {h h_inv : EuclideanSpace ℝ (Fin (Ny + Nx)) → EuclideanSpace ℝ (Fin (Ny + Nx))}
    (hh_cd : ContDiff ℝ 1 h) (hh_inv_cd : ContDiff ℝ 1 h_inv)
    (hh_left : LeftInverse h_inv h) (hh_right : RightInverse h_inv h)
    (snf : SchurNormalFormData Nx Ny) (ε : ℝ)
    {t₀ tf : ℝ} (ht : t₀ ≤ tf)
    {T₀ : Matrix (Fin Ny) (Fin Ny) ℝ} (hT_const : ∀ x, snf.T x = T₀)
    (hT₀_can : T₀.IsCanonicalRealSchurForm) (hT₀_hurw : T₀.IsHurwitzStable)
    (hB_cd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦
      snf.B p.1 p.2 ε))
    (hC_cd : ∀ i j : Fin Ny, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦ snf.C p.1 p.2 ε i j))
    (hg_cd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦
      snf.g p.1 p.2 ε))
    {Kz : Set (EuclideanSpace ℝ (Fin (Ny + Nx)))} (hKz : IsCompact Kz)
    {η : ℝ} (hη : 0 < η) :
    ∃ (K_inn W_T W_B W_C W_g : ℕ)
      (model : FSNNModel Nx Ny K_inn W_T (min Ny Ny) W_B W_C W_g s_rk) (δ_t : ℝ),
      0 < δ_t ∧
      ∀ (z_tr : ℝ → EuclideanSpace ℝ (Fin (Ny + Nx))),
        (∀ τ ∈ Set.Icc t₀ tf, z_tr τ ∈ Kz) →
        snf.IsFastTrajectory ε (fun τ ↦ projSlow (h (z_tr τ)))
          (fun τ ↦ projFast (h (z_tr τ))) (Set.Icc t₀ tf) →
      ∀ {Nt : ℕ} (t : Fin (Nt + 1) → ℝ),
        t 0 = t₀ → t (Fin.last Nt) = tf →
        (∀ n : Fin Nt, t n.castSucc ≤ t n.succ ∧ t n.succ - t n.castSucc < δ_t) →
      ∀ n : Fin (Nt + 1),
        ‖model.predictSeries ε t (z_tr t₀) n - z_tr (t n)‖ < η := by
  obtain ⟨p₀, hp₀⟩ := surjective_negativeSchurMatrix_canonicalHurwitz hT₀_can hT₀_hurw
  have hT_cd : ∀ i j : Fin Ny, ContDiff ℝ 1 (fun x ↦ snf.T x i j) := fun i j ↦ by
    have heq : (fun x ↦ snf.T x i j) = fun _ ↦ T₀ i j := funext fun x ↦ by rw [hT_const x]
    rw [heq]
    exact contDiff_const
  exact fsnn_universal_approx hdim tab hcons hh_cd hh_inv_cd hh_left hh_right snf ε ht
    (pT := fun _ ↦ p₀) (fun x ↦ by rw [hT_const x, hp₀]) continuous_const hT_cd hB_cd hC_cd hg_cd
    hKz hη

/-- Unconditional non-equilibrium witness ($N_x = 1, N_y = 1$, $y(t) = e^{-t}, x(t) = \frac{1}{10}
t$) certifying joint satisfiability of all hypotheses of `fsnn_universal_approx`. -/
theorem exists_fsnn_universal_approx_witness :
    ∃ (snf : SchurNormalFormData 1 1) (z_tr : ℝ → EuclideanSpace ℝ (Fin (1 + 1)))
      (K_inn W_T W_B W_C W_g : ℕ)
      (model : FSNNModel 1 1 K_inn W_T (min 1 1) W_B W_C W_g 1) (δ_t : ℝ),
      0 < δ_t ∧ z_tr 0 ≠ z_tr 1 ∧
      snf.IsFastTrajectory (1 / 10) (fun τ ↦ projSlow (z_tr τ))
        (fun τ ↦ projFast (z_tr τ)) (Set.Icc 0 1) ∧
      ∀ {Nt : ℕ} (t : Fin (Nt + 1) → ℝ),
        t 0 = 0 → t (Fin.last Nt) = 1 →
        (∀ n : Fin Nt, t n.castSucc ≤ t n.succ ∧ t n.succ - t n.castSucc < δ_t) →
      ∀ n : Fin (Nt + 1),
        ‖model.predictSeries (1 / 10) t (z_tr 0) n - z_tr (t n)‖ < 1 / 10 := by
  let T₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (-1 : ℝ)
  have hT₀_can : T₀.IsCanonicalRealSchurForm := by
    rw [Matrix.isCanonicalRealSchurForm_iff, Matrix.isUpperBlockTriangularBy_iff]
    intro i j hlt
    fin_cases i; fin_cases j
    exact False.elim (lt_irrefl _ hlt)
  have hT₀_hurw : T₀.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_diagonal_iff]
    intro _; norm_num
  let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let snf : SchurNormalFormData 1 1 :=
    { T := fun _ ↦ T₀
      B := fun _ _ _ ↦ 0
      C := fun _ _ _ ↦ 0
      g := fun _ _ _ ↦ e₁ }
  let z_tr (τ : ℝ) : EuclideanSpace ℝ (Fin (1 + 1)) :=
    joinFastSlow (Real.exp (-τ) • e₁) (((1 / 10 : ℝ) * τ) • e₁)
  have htraj : snf.IsFastTrajectory (1 / 10) (fun τ ↦ projSlow (z_tr τ))
      (fun τ ↦ projFast (z_tr τ)) (Set.Icc 0 1) := by
    intro τ _
    simp only [z_tr, projSlow_joinFastSlow, projFast_joinFastSlow]
    refine ⟨?_, ?_⟩
    · have hd : HasDerivAt (fun s : ℝ ↦ (1 / 10 : ℝ) * s) (1 / 10 : ℝ) τ :=
        ((hasDerivAt_id τ).const_mul (1 / 10)).congr_deriv (mul_one _)
      exact hd.smul_const e₁
    · have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-τ)) τ :=
        ((Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_id τ).neg).congr_deriv (by ring)
      have hrhs : snf.fastRHS (((1 / 10 : ℝ) * τ) • e₁) (Real.exp (-τ) • e₁) (1 / 10) =
          (-Real.exp (-τ)) • e₁ := by
        rw [snf.fastRHS_eq_add_nonlinear, snf.nonlinearFastRHS_def]
        ext i; fin_cases i
        simp [snf, T₀, e₁]
      rw [hrhs]
      exact hd.smul_const e₁
  let Kz := z_tr '' Set.Icc 0 1
  have hz_cont : Continuous z_tr :=
    continuous_joinFastSlow.comp
      (((Real.continuous_exp.comp continuous_neg).smul continuous_const).prodMk
        ((continuous_const.mul continuous_id).smul continuous_const))
  have hKz : IsCompact Kz := isCompact_Icc.image hz_cont
  obtain ⟨K_inn, W_T, W_B, W_C, W_g, model, δ_t, hδ_t, happrox⟩ :=
    fsnn_universal_approx_const_fastLinearization (by decide : 2 ≤ 1 + 1) imexEulerTableau
      imexEulerTableau_isFirstOrderConsistent (h := id) (h_inv := id) contDiff_id contDiff_id
      (fun _ ↦ rfl) (fun _ ↦ rfl) snf (1 / 10) (by norm_num : (0 : ℝ) ≤ 1) (fun _ ↦ rfl)
      hT₀_can hT₀_hurw contDiff_const (fun _ _ ↦ contDiff_const) contDiff_const hKz
      (by norm_num : (0 : ℝ) < 1 / 10)
  have hne01 : z_tr 0 ≠ z_tr 1 := by
    intro heq
    have hs := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) (congrArg projSlow heq)
    simp [z_tr, e₁] at hs
  exact ⟨snf, z_tr, K_inn, W_T, W_B, W_C, W_g, model, δ_t, hδ_t, hne01, htraj,
    fun t ht0 htf hgrid n ↦ happrox z_tr (fun τ hτ ↦ ⟨τ, hτ, rfl⟩) htraj t ht0 htf hgrid n⟩

end FSNNUniversalApproximation

/-! ### 4. Section 4: Trajectory and Slow-Manifold Training Loss Functionals -/

section TrainingLosses

/-- Trapezoidal quadrature approximation to the time integral of squared Euclidean error
(eq. 4.2, `main.tex:1454–1460`):
$L(t, u, \tilde{u}) = \sum_{n=0}^{N_t - 1} \frac{1}{2} (\|u_{n+1} - \tilde{u}_{n+1}\|^2 +
\|u_n - \tilde{u}_n\|^2) (t_{n+1} - t_n)$. -/
noncomputable def trapezoidalSqError {d Nt : ℕ} (t : Fin (Nt + 1) → ℝ)
    (u u_tilde : Fin (Nt + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ n : Fin Nt,
    (1 / 2 : ℝ) * (‖u n.succ - u_tilde n.succ‖ ^ 2 + ‖u n.castSucc - u_tilde n.castSucc‖ ^ 2) *
      (t n.succ - t n.castSucc)

theorem trapezoidalSqError_nonneg {d Nt : ℕ} {t : Fin (Nt + 1) → ℝ}
    (ht : ∀ n : Fin Nt, t n.castSucc ≤ t n.succ)
    (u u_tilde : Fin (Nt + 1) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ trapezoidalSqError t u u_tilde := by
  refine Finset.sum_nonneg fun n _ ↦ ?_
  have hdt : 0 ≤ t n.succ - t n.castSucc := sub_nonneg.mpr (ht n)
  positivity

theorem trapezoidalSqError_eq_zero_iff {d Nt : ℕ} (hNt : 0 < Nt) {t : Fin (Nt + 1) → ℝ}
    (ht : ∀ n : Fin Nt, t n.castSucc < t n.succ)
    (u u_tilde : Fin (Nt + 1) → EuclideanSpace ℝ (Fin d)) :
    trapezoidalSqError t u u_tilde = 0 ↔ ∀ n : Fin (Nt + 1), u n = u_tilde n := by
  constructor
  · intro hzero
    have hterm_nn : ∀ n ∈ (Finset.univ : Finset (Fin Nt)),
        0 ≤ (1 / 2 : ℝ) * (‖u n.succ - u_tilde n.succ‖ ^ 2 +
          ‖u n.castSucc - u_tilde n.castSucc‖ ^ 2) * (t n.succ - t n.castSucc) := fun n _ ↦ by
      have hdt : 0 ≤ t n.succ - t n.castSucc := (sub_pos.mpr (ht n)).le
      positivity
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hzero
    intro idx
    refine Fin.cases ?_ (fun k ↦ ?_) idx
    · let n0 : Fin Nt := ⟨0, hNt⟩
      have hz0 := hall n0 (Finset.mem_univ n0)
      have hdt : 0 < t n0.succ - t n0.castSucc := sub_pos.mpr (ht n0)
      have hsum_sq : ‖u n0.succ - u_tilde n0.succ‖ ^ 2 +
          ‖u n0.castSucc - u_tilde n0.castSucc‖ ^ 2 = 0 := by nlinarith
      have hsq0 : ‖u n0.castSucc - u_tilde n0.castSucc‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖u n0.succ - u_tilde n0.succ‖,
          sq_nonneg ‖u n0.castSucc - u_tilde n0.castSucc‖]
      have hn0 : ‖u 0 - u_tilde 0‖ = 0 := by
        have hc : n0.castSucc = 0 := rfl
        rw [hc] at hsq0
        exact sq_eq_zero_iff.mp hsq0
      exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
    · have hzk := hall k (Finset.mem_univ k)
      have hdt : 0 < t k.succ - t k.castSucc := sub_pos.mpr (ht k)
      have hsum_sq : ‖u k.succ - u_tilde k.succ‖ ^ 2 +
          ‖u k.castSucc - u_tilde k.castSucc‖ ^ 2 = 0 := by nlinarith
      have hsq0 : ‖u k.succ - u_tilde k.succ‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖u k.succ - u_tilde k.succ‖,
          sq_nonneg ‖u k.castSucc - u_tilde k.castSucc‖]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  · intro heq
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    simp [heq n.succ, heq n.castSucc]

/-- Single trajectory training sample $(t^{(k)}, z^{(k)}, \epsilon^{(k)}) \in \mathcal{D}$
(`main.tex:1405–1411`). -/
structure TrajectorySample (N Nt : ℕ) where
  /-- Discrete sample times $t_0^{(k)}, \dots, t_{N_t}^{(k)}$. -/
  t : Fin (Nt + 1) → ℝ
  /-- Sampled full-state trajectory $z_0^{(k)}, \dots, z_{N_t}^{(k)} \in \mathbb{R}^N$. -/
  z : Fin (Nt + 1) → EuclideanSpace ℝ (Fin N)
  /-- Singular perturbation parameter $\epsilon^{(k)}$. -/
  ε : ℝ

/-- Single slow-manifold training sample $(z^{(k)}, \epsilon^{(k)}) \in \mathcal{M}$
(`main.tex:1412–1416`). -/
structure ManifoldSample (N : ℕ) where
  /-- State vector $z^{(k)} \in \mathbb{R}^N$ lying on the slow manifold. -/
  z : EuclideanSpace ℝ (Fin N)
  /-- Singular perturbation parameter $\epsilon^{(k)}$. -/
  ε : ℝ

/-- Original-coordinate trajectory loss $\mathcal{L}_{\mathrm{system}}$ (eq. 4.3a,
`main.tex:1465–1466`). -/
noncomputable def fsnnSystemLoss {Nx Ny K_inn W_T R_B W_B W_C W_g s_rk Nt Nd : ℕ}
    (model : FSNNModel Nx Ny K_inn W_T R_B W_B W_C W_g s_rk)
    (D : Fin Nd → TrajectorySample (Ny + Nx) Nt) : ℝ :=
  (1 / (Nd : ℝ)) * ∑ k : Fin Nd,
    trapezoidalSqError (D k).t (D k).z (model.predictSeries (D k).ε (D k).t ((D k).z 0))

/-- Fast-coordinate trajectory loss $\mathcal{L}_{\mathrm{fast}}$ (eq. 4.3b,
`main.tex:1467–1468`). -/
noncomputable def fsnnFastLoss {Nx Ny K_inn W_T R_B W_B W_C W_g s_rk Nt Nd : ℕ}
    (model : FSNNModel Nx Ny K_inn W_T R_B W_B W_C W_g s_rk)
    (D : Fin Nd → TrajectorySample (Ny + Nx) Nt) : ℝ :=
  (1 / (Nd : ℝ)) * ∑ k : Fin Nd,
    let y_data := fun n ↦ projFast ((model.inn (D k).ε).toNet.eval ((D k).z n))
    let y_pred := fun n ↦ (model.predictFastSlow (D k).ε (D k).t ((D k).z 0) n).2
    trapezoidalSqError (D k).t y_data y_pred

/-- $\epsilon$-weighted slow-coordinate trajectory loss $\mathcal{L}_{\mathrm{slow}}$ (eq. 4.3c,
`main.tex:1469–1471`). -/
noncomputable def fsnnSlowLoss {Nx Ny K_inn W_T R_B W_B W_C W_g s_rk Nt Nd : ℕ}
    (model : FSNNModel Nx Ny K_inn W_T R_B W_B W_C W_g s_rk)
    (D : Fin Nd → TrajectorySample (Ny + Nx) Nt) : ℝ :=
  (1 / (Nd : ℝ)) * ∑ k : Fin Nd,
    let x_data := fun n ↦ projSlow ((model.inn (D k).ε).toNet.eval ((D k).z n))
    let x_pred := fun n ↦ (model.predictFastSlow (D k).ε (D k).t ((D k).z 0) n).1
    trapezoidalSqError (D k).t x_data x_pred / (D k).ε

/-- Slow-manifold penalty loss $\mathcal{L}_{\mathrm{manifold}} = \frac{1}{N_m} \sum_{k=1}^{N_m}
\|y^{(k)}\|^2$ (eq. 4.4, `main.tex:1497–1500`). -/
noncomputable def fsnnManifoldLoss {Nx Ny K_inn W_T R_B W_B W_C W_g s_rk Nm : ℕ}
    (model : FSNNModel Nx Ny K_inn W_T R_B W_B W_C W_g s_rk)
    (M : Fin Nm → ManifoldSample (Ny + Nx)) : ℝ :=
  (1 / (Nm : ℝ)) * ∑ k : Fin Nm,
    ‖projFast ((model.inn (M k).ε).toNet.eval (M k).z)‖ ^ 2

/-- Combined FSNN training objective $\mathcal{L} = \mathcal{L}_{\mathrm{system}} +
\mathcal{L}_{\mathrm{fast}} + \mathcal{L}_{\mathrm{slow}} + \mathcal{L}_{\mathrm{manifold}}$
(eq. 4.1, `main.tex:1426–1433`). -/
noncomputable def fsnnTotalLoss {Nx Ny K_inn W_T R_B W_B W_C W_g s_rk Nt Nd Nm : ℕ}
    (model : FSNNModel Nx Ny K_inn W_T R_B W_B W_C W_g s_rk)
    (D : Fin Nd → TrajectorySample (Ny + Nx) Nt)
    (M : Fin Nm → ManifoldSample (Ny + Nx)) : ℝ :=
  fsnnSystemLoss model D + fsnnFastLoss model D + fsnnSlowLoss model D + fsnnManifoldLoss model M

theorem fsnnTotalLoss_nonneg {Nx Ny K_inn W_T R_B W_B W_C W_g s_rk Nt Nd Nm : ℕ}
    (model : FSNNModel Nx Ny K_inn W_T R_B W_B W_C W_g s_rk)
    (D : Fin Nd → TrajectorySample (Ny + Nx) Nt)
    (M : Fin Nm → ManifoldSample (Ny + Nx))
    (ht : ∀ k : Fin Nd, ∀ n : Fin Nt, (D k).t n.castSucc ≤ (D k).t n.succ)
    (hε : ∀ k : Fin Nd, 0 < (D k).ε) :
    0 ≤ fsnnTotalLoss model D M := by
  have hsys : 0 ≤ fsnnSystemLoss model D :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ trapezoidalSqError_nonneg (ht k) _ _)
  have hfast : 0 ≤ fsnnFastLoss model D :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ trapezoidalSqError_nonneg (ht k) _ _)
  have hslow : 0 ≤ fsnnSlowLoss model D :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
      div_nonneg (trapezoidalSqError_nonneg (ht k) _ _) (hε k).le)
  have hman : 0 ≤ fsnnManifoldLoss model M :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  dsimp [fsnnTotalLoss]
  linarith

/-- **Exact Zero-Loss Characterization (`main.tex:1426–1500`)**: for nonempty datasets with
strictly increasing time grids and positive $\epsilon^{(k)} > 0$, `fsnnTotalLoss model D M = 0`
holds if and only if `model.predictSeries` reproduces every sampled trajectory identically and
`model.inn` maps every slow-manifold sample onto $y^{(k)} = 0$. -/
theorem fsnnTotalLoss_eq_zero_iff {Nx Ny K_inn W_T R_B W_B W_C W_g s_rk Nt Nd Nm : ℕ}
    (hNt : 0 < Nt) (hNd : 0 < Nd) (hNm : 0 < Nm)
    (model : FSNNModel Nx Ny K_inn W_T R_B W_B W_C W_g s_rk)
    (D : Fin Nd → TrajectorySample (Ny + Nx) Nt)
    (M : Fin Nm → ManifoldSample (Ny + Nx))
    (ht : ∀ k : Fin Nd, ∀ n : Fin Nt, (D k).t n.castSucc < (D k).t n.succ)
    (hε : ∀ k : Fin Nd, 0 < (D k).ε) :
    fsnnTotalLoss model D M = 0 ↔
      (∀ k : Fin Nd, ∀ n : Fin (Nt + 1),
        model.predictSeries (D k).ε (D k).t ((D k).z 0) n = (D k).z n) ∧
      (∀ m : Fin Nm, projFast ((model.inn (M m).ε).toNet.eval (M m).z) = 0) := by
  have ht_le : ∀ k : Fin Nd, ∀ n : Fin Nt, (D k).t n.castSucc ≤ (D k).t n.succ :=
    fun k n ↦ (ht k n).le
  have hsys_nn : 0 ≤ fsnnSystemLoss model D :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ ↦ trapezoidalSqError_nonneg (ht_le k) _ _)
  have hfast_nn : 0 ≤ fsnnFastLoss model D :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ ↦ trapezoidalSqError_nonneg (ht_le k) _ _)
  have hslow_nn : 0 ≤ fsnnSlowLoss model D :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
      div_nonneg (trapezoidalSqError_nonneg (ht_le k) _ _) (hε k).le)
  have hman_nn : 0 ≤ fsnnManifoldLoss model M :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  constructor
  · intro htot
    dsimp [fsnnTotalLoss] at htot
    have hsys0 : fsnnSystemLoss model D = 0 := by linarith
    have hman0 : fsnnManifoldLoss model M = 0 := by linarith
    have hNd_pos : (0 : ℝ) < 1 / (Nd : ℝ) := by positivity
    have hNm_pos : (0 : ℝ) < 1 / (Nm : ℝ) := by positivity
    have hsum_sys : ∑ k : Fin Nd,
        trapezoidalSqError (D k).t (D k).z (model.predictSeries (D k).ε (D k).t ((D k).z 0)) = 0 :=
      (mul_eq_zero.mp hsys0).resolve_left hNd_pos.ne'
    have hsum_man : ∑ m : Fin Nm,
        ‖projFast ((model.inn (M m).ε).toNet.eval (M m).z)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hman0).resolve_left hNm_pos.ne'
    have hk_all := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ trapezoidalSqError_nonneg (ht_le k) _ _)).mp hsum_sys
    have hm_all := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ sq_nonneg _)).mp hsum_man
    refine ⟨fun k n ↦ ?_, fun m ↦ ?_⟩
    · exact ((trapezoidalSqError_eq_zero_iff hNt (ht k) _ _).mp
        (hk_all k (Finset.mem_univ k)) n).symm
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hm_all m (Finset.mem_univ m)))
  · rintro ⟨hz_match, hm_zero⟩
    have hxy_match : ∀ k : Fin Nd, ∀ n : Fin (Nt + 1),
        (model.inn (D k).ε).toNet.eval ((D k).z n) =
          joinFastSlow (model.predictFastSlow (D k).ε (D k).t ((D k).z 0) n).2
            (model.predictFastSlow (D k).ε (D k).t ((D k).z 0) n).1 := by
      intro k n
      rw [← hz_match k n]
      dsimp [FSNNModel.predictSeries]
      exact InvertibleCouplingFlowNet.eval_invEval _ _
    have hsys0 : fsnnSystemLoss model D = 0 := by
      dsimp [fsnnSystemLoss]
      rw [Finset.sum_eq_zero fun k _ ↦
        (trapezoidalSqError_eq_zero_iff hNt (ht k) _ _).mpr fun n ↦ (hz_match k n).symm,
        mul_zero]
    have hfast0 : fsnnFastLoss model D = 0 := by
      dsimp [fsnnFastLoss]
      rw [Finset.sum_eq_zero fun k _ ↦
        (trapezoidalSqError_eq_zero_iff hNt (ht k) _ _).mpr fun n ↦ by
          rw [hxy_match k n, projFast_joinFastSlow],
        mul_zero]
    have hslow0 : fsnnSlowLoss model D = 0 := by
      dsimp [fsnnSlowLoss]
      rw [Finset.sum_eq_zero fun k _ ↦ by
        rw [(trapezoidalSqError_eq_zero_iff hNt (ht k) _ _).mpr fun n ↦ by
          rw [hxy_match k n, projSlow_joinFastSlow], zero_div],
        mul_zero]
    have hman0 : fsnnManifoldLoss model M = 0 := by
      dsimp [fsnnManifoldLoss]
      rw [Finset.sum_eq_zero fun m _ ↦ by rw [hm_zero m, norm_zero, zero_pow two_ne_zero],
        mul_zero]
    dsimp [fsnnTotalLoss]
    linarith

end TrainingLosses

end Papers.arxiv_2402_15839
