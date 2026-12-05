module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio J. del Razo, Luigi Delle Site,
   "Dynamics of systems with varying number of particles: from Liouville equations to general
   master equations for open systems", arXiv:2403.14517 (v1), https://arxiv.org/abs/2403.14517,
   DOI: https://doi.org/10.21468/SciPostPhys.18.1.001. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2403_14517.GeneralMasterEquation

/-!
# Canonical Phase Space, Hamiltonian, and Liouville Operator

This module formalizes the closed-universe Hamiltonian and Liouville operator foundations from
Section III.A (`\label{sec:LiouvilleEqns1}`) of del Razo and Delle Site (`arXiv:2403.14517v1`,
*SciPost Phys.* 18, 001 (2025)):

* Canonical $n$-particle phase space $(\mathbb{R}^d \times \mathbb{R}^d)^n$ on
  `EuclideanSpace ℝ (Fin d)` ($d = 3$ in physical space), pair-potential interaction energy
  $V_{\mathrm{tot}}$, and classical Hamiltonian $H_n$ (`\label{uh}`, `\label{hamom}`).
* Coordinate position and momentum partial derivatives, divergences, canonical Poisson bracket
  $\{F, H\}$, exact pair-potential force formula for even potentials, and proof of the
  divergence-form Liouville operator identity `\label{eq:Liouvillope}`.
* Conservation of phase-space density along Hamiltonian trajectories and an explicit
  counterexample to the sign convention in `\label{liuovu}` ($\partial_t F_N = \Lambda_N F_N$ vs
  $\partial_t F_N = -\Lambda_N F_N$).

## Main declarations

* `Papers.arxiv_2403_14517.PhasePoint`, `Papers.arxiv_2403_14517.ConfigN`,
  `Papers.arxiv_2403_14517.PhaseN`: canonical Euclidean position-momentum phase spaces.
* `Papers.arxiv_2403_14517.partialQ`, `Papers.arxiv_2403_14517.partialP`,
  `Papers.arxiv_2403_14517.divQ`, `Papers.arxiv_2403_14517.divP`: coordinate derivatives and
  divergences.
* `Papers.arxiv_2403_14517.poissonBracket`, `Papers.arxiv_2403_14517.pairPotentialEnergy`,
  `Papers.arxiv_2403_14517.hamiltonian`, `Papers.arxiv_2403_14517.liouvilleOp`: canonical
  Hamiltonian and Liouville operators.
* `Papers.arxiv_2403_14517.poissonBracket_hamiltonian_eq_liouvilleOp`: proof of
  `\label{eq:Liouvillope}`.
* `Papers.arxiv_2403_14517.liouville_trajectory_conservation`,
  `Papers.arxiv_2403_14517.liuovu_sign_counterexample`: trajectory conservation and counterexample
  for `\label{liuovu}`.

## Source correspondence

Corresponds to `dynamics_open_systems.tex` (`arXiv:2403.14517v1`):
* `\label{sec:LiouvilleEqns1}`, `\label{uh}`, `\label{liuovu}`, `\label{eq:Liouvillope}`,
  `\label{hamom}`.

## Formalization notes

See `README.md#formalization-notes` item 1 for the sign in `\label{liuovu}`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2403_14517

/-! ### Phase Space, Coordinate Derivatives, and Poisson Bracket -/

/-- Single-particle phase space $\mathbb{R}^d \times \mathbb{R}^d$ consisting of position
$\mathbf{q}$ and momentum $\mathbf{p}$ (`d = 3` in physical space). -/
abbrev PhasePoint (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

/-- Configuration space $(\mathbb{R}^d)^n$ of $n$ particle positions. -/
abbrev ConfigN (d n : ℕ) : Type :=
  Fin n → EuclideanSpace ℝ (Fin d)

/-- Phase space $(\mathbb{R}^d \times \mathbb{R}^d)^n$ of $n$ particle positions and momenta. -/
abbrev PhaseN (d n : ℕ) : Type :=
  Fin n → PhasePoint d

/-- Partial derivative $\partial_{q_{i,\alpha}} \varphi(\mathbf{x})$ with respect to coordinate
$\alpha$ of particle $i$'s position. -/
def partialQ {d n : ℕ} (φ : PhaseN d n → ℝ) (i : Fin n) (α : Fin d)
    (x : PhaseN d n) : ℝ :=
  fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) ↦ φ (Function.update x i (q, (x i).2)))
    (x i).1 (EuclideanSpace.single α 1)

/-- Unfolding lemma for `partialQ`. -/
theorem partialQ_def {d n : ℕ} (φ : PhaseN d n → ℝ) (i : Fin n) (α : Fin d)
    (x : PhaseN d n) :
    partialQ φ i α x =
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) ↦ φ (Function.update x i (q, (x i).2)))
        (x i).1 (EuclideanSpace.single α 1) :=
  rfl

/-- Partial derivative $\partial_{p_{i,\alpha}} \varphi(\mathbf{x})$ with respect to coordinate
$\alpha$ of particle $i$'s momentum. -/
def partialP {d n : ℕ} (φ : PhaseN d n → ℝ) (i : Fin n) (α : Fin d)
    (x : PhaseN d n) : ℝ :=
  fderiv ℝ (fun p : EuclideanSpace ℝ (Fin d) ↦ φ (Function.update x i ((x i).1, p)))
    (x i).2 (EuclideanSpace.single α 1)

/-- Unfolding lemma for `partialP`. -/
theorem partialP_def {d n : ℕ} (φ : PhaseN d n → ℝ) (i : Fin n) (α : Fin d)
    (x : PhaseN d n) :
    partialP φ i α x =
      fderiv ℝ (fun p : EuclideanSpace ℝ (Fin d) ↦ φ (Function.update x i ((x i).1, p)))
        (x i).2 (EuclideanSpace.single α 1) :=
  rfl

/-- Position-space divergence $\nabla_{\mathbf{q}_i} \cdot \mathbf{w}(\mathbf{x}) =
\sum_{\alpha=1}^d \partial_{q_{i,\alpha}} w_\alpha(\mathbf{x})$ of a vector field
$\mathbf{w} : (\mathbb{R}^{2d})^n \to \mathbb{R}^d$. -/
def divQ {d n : ℕ} (w : PhaseN d n → EuclideanSpace ℝ (Fin d)) (i : Fin n)
    (x : PhaseN d n) : ℝ :=
  ∑ α : Fin d,
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) ↦ w (Function.update x i (q, (x i).2)) α)
      (x i).1 (EuclideanSpace.single α 1)

/-- Momentum-space divergence $\nabla_{\mathbf{p}_i} \cdot \mathbf{w}(\mathbf{x}) =
\sum_{\alpha=1}^d \partial_{p_{i,\alpha}} w_\alpha(\mathbf{x})$ of a vector field
$\mathbf{w} : (\mathbb{R}^{2d})^n \to \mathbb{R}^d$. -/
def divP {d n : ℕ} (w : PhaseN d n → EuclideanSpace ℝ (Fin d)) (i : Fin n)
    (x : PhaseN d n) : ℝ :=
  ∑ α : Fin d,
    fderiv ℝ (fun p : EuclideanSpace ℝ (Fin d) ↦ w (Function.update x i ((x i).1, p)) α)
      (x i).2 (EuclideanSpace.single α 1)

/-- Canonical Poisson bracket $\{F, H\}(\mathbf{x}) = \sum_{i=1}^n \sum_{\alpha=1}^d
(\partial_{q_{i,\alpha}} F \, \partial_{p_{i,\alpha}} H -
\partial_{p_{i,\alpha}} F \, \partial_{q_{i,\alpha}} H)$ from `\label{eq:Liouvillope}`. -/
def poissonBracket {d n : ℕ} (F H : PhaseN d n → ℝ) (x : PhaseN d n) : ℝ :=
  ∑ i : Fin n, ∑ α : Fin d,
    (partialQ F i α x * partialP H i α x - partialP F i α x * partialQ H i α x)

/-- Unfolding lemma for `poissonBracket`. -/
theorem poissonBracket_def {d n : ℕ} (F H : PhaseN d n → ℝ) (x : PhaseN d n) :
    poissonBracket F H x =
      ∑ i : Fin n, ∑ α : Fin d,
        (partialQ F i α x * partialP H i α x - partialP F i α x * partialQ H i α x) :=
  rfl

/-- Product rule for `divQ` when multiplying a scalar density `F` by a vector field `u` that does
not depend on particle $i$'s position. -/
theorem divQ_const_smul {d n : ℕ} (u : PhaseN d n → EuclideanSpace ℝ (Fin d))
    (F : PhaseN d n → ℝ) (i : Fin n) (x : PhaseN d n)
    (hu : ∀ q : EuclideanSpace ℝ (Fin d), u (Function.update x i (q, (x i).2)) = u x)
    (hF : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin d) ↦ F (Function.update x i (q, (x i).2))) (x i).1) :
    divQ (fun y ↦ F y • u y) i x = ∑ α : Fin d, u x α * partialQ F i α x := by
  rw [divQ]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hfn : (fun q : EuclideanSpace ℝ (Fin d) ↦
      (F (Function.update x i (q, (x i).2)) • u (Function.update x i (q, (x i).2))) α) =
      fun q ↦ u x α * F (Function.update x i (q, (x i).2)) := by
    ext q
    rw [hu q]
    simp [mul_comm]
  rw [hfn, fderiv_const_mul hF]
  simp [partialQ]

/-- Product rule for `divP` when multiplying a scalar density `F` by a vector field `w` that does
not depend on particle $i$'s momentum. -/
theorem divP_const_smul {d n : ℕ} (w : PhaseN d n → EuclideanSpace ℝ (Fin d))
    (F : PhaseN d n → ℝ) (i : Fin n) (x : PhaseN d n)
    (hw : ∀ p : EuclideanSpace ℝ (Fin d), w (Function.update x i ((x i).1, p)) = w x)
    (hF : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin d) ↦ F (Function.update x i ((x i).1, p))) (x i).2) :
    divP (fun y ↦ F y • w y) i x = ∑ α : Fin d, w x α * partialP F i α x := by
  rw [divP]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hfn : (fun p : EuclideanSpace ℝ (Fin d) ↦
      (F (Function.update x i ((x i).1, p)) • w (Function.update x i ((x i).1, p))) α) =
      fun p ↦ w x α * F (Function.update x i ((x i).1, p)) := by
    ext p
    rw [hw p]
    simp [mul_comm]
  rw [hfn, fderiv_const_mul hF]
  simp [partialP]

/-! ### Pair-Potential Hamiltonian, Forces, and Liouville Operator (`\label{eq:Liouvillope}`) -/

/-- Total two-body interaction potential energy
$V_{\mathrm{tot}}(\mathbf{q}^n) = \sum_{i=1}^n \sum_{j \neq i} \frac{1}{2} V(\mathbf{q}_j -
\mathbf{q}_i)$ from `\label{uh}`. -/
def pairPotentialEnergy {d n : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ConfigN d n) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (1 / 2 : ℝ) * V (q j - q i)

/-- Unfolding lemma for `pairPotentialEnergy`. -/
theorem pairPotentialEnergy_def {d n : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ConfigN d n) :
    pairPotentialEnergy V q =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (1 / 2 : ℝ) * V (q j - q i) :=
  rfl

/-- Classical $n$-particle Hamiltonian
$H_n(\mathbf{q}^n, \mathbf{p}^n) = \sum_{i=1}^n \frac{\|\mathbf{p}_i\|^2}{2M} +
V_{\mathrm{tot}}(\mathbf{q}^n)$ from `\label{uh}` and `\label{hamom}`. -/
def hamiltonian {d n : ℕ} (M : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : PhaseN d n) : ℝ :=
  (∑ i : Fin n, ‖(x i).2‖ ^ 2 / (2 * M)) + pairPotentialEnergy V (fun i ↦ (x i).1)

/-- Unfolding lemma for `hamiltonian`. -/
theorem hamiltonian_def {d n : ℕ} (M : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : PhaseN d n) :
    hamiltonian M V x =
      (∑ i : Fin n, ‖(x i).2‖ ^ 2 / (2 * M)) + pairPotentialEnergy V (fun i ↦ (x i).1) :=
  rfl

/-- Coordinate $\alpha$ of the net pair-potential force
$\mathbf{F}_i = -\sum_{j \neq i} \nabla_{\mathbf{q}_i} V(\mathbf{q}_i - \mathbf{q}_j)$ acting
on particle $i$ (line 231). -/
def totalForceCoord {d n : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (q : ConfigN d n)
    (i : Fin n) (α : Fin d) : ℝ :=
  -∑ j ∈ Finset.univ.erase i, fderiv ℝ V (q i - q j) (EuclideanSpace.single α 1)

/-- Net pair-potential force vector $\mathbf{F}_i(\mathbf{q}) \in \mathbb{R}^d$ acting on
particle $i$. -/
def totalForceVec {d n : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (q : ConfigN d n)
    (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  ∑ α : Fin d, totalForceCoord V q i α • EuclideanSpace.single α 1

/-- Coordinate evaluation of `totalForceVec`. -/
@[simp] theorem totalForceVec_apply {d n : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ConfigN d n) (i : Fin n) (α : Fin d) :
    totalForceVec V q i α = totalForceCoord V q i α := by
  simp [totalForceVec, EuclideanSpace.single, Pi.single_apply]

/-- Exact force identity for an even differentiable pair potential $V(-\mathbf{r}) = V(\mathbf{r})$:
$-\partial_{q_{i,\alpha}} V_{\mathrm{tot}}(\mathbf{q}) =
-\sum_{j \neq i} \partial_{q_{i,\alpha}} V(\mathbf{q}_i - \mathbf{q}_j)$ (line 231). -/
theorem neg_partialQ_pairPotentialEnergy_eq_totalForceCoord {d n : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV_diff : Differentiable ℝ V)
    (hV_even : ∀ r : EuclideanSpace ℝ (Fin d), V (-r) = V r)
    (q : ConfigN d n) (i : Fin n) (α : Fin d) :
    -fderiv ℝ (fun qi : EuclideanSpace ℝ (Fin d) ↦
        pairPotentialEnergy V (Function.update q i qi)) (q i) (EuclideanSpace.single α 1) =
      totalForceCoord V q i α := by
  have hsplit : ∀ qi : EuclideanSpace ℝ (Fin d),
      pairPotentialEnergy V (Function.update q i qi) =
        (∑ j ∈ Finset.univ.erase i, V (qi - q j)) +
          ∑ k ∈ Finset.univ.erase i, ∑ j ∈ (Finset.univ.erase k).erase i,
            (1 / 2 : ℝ) * V (q j - q k) := by
    intro qi
    rw [pairPotentialEnergy, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hi_term :
        (∑ j ∈ Finset.univ.erase i,
          (1 / 2 : ℝ) * V (Function.update q i qi j - Function.update q i qi i)) =
        ∑ j ∈ Finset.univ.erase i, (1 / 2 : ℝ) * V (qi - q j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [Function.update_self, Function.update_of_ne hji, ← hV_even (qi - q j), neg_sub]
    have hother :
        (∑ k ∈ Finset.univ.erase i, ∑ j ∈ Finset.univ.erase k,
          (1 / 2 : ℝ) * V (Function.update q i qi j - Function.update q i qi k)) =
        (∑ k ∈ Finset.univ.erase i, (1 / 2 : ℝ) * V (qi - q k)) +
          ∑ k ∈ Finset.univ.erase i, ∑ j ∈ (Finset.univ.erase k).erase i,
            (1 / 2 : ℝ) * V (q j - q k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have hik : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩
      rw [← Finset.add_sum_erase _ _ hik]
      congr 1
      · rw [Function.update_self, Function.update_of_ne hki]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [Function.update_of_ne hji, Function.update_of_ne hki]
    rw [hi_term, hother, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hfn : (fun qi : EuclideanSpace ℝ (Fin d) ↦
      pairPotentialEnergy V (Function.update q i qi)) =
      fun qi ↦ (∑ j ∈ Finset.univ.erase i, V (qi - q j)) +
        ∑ k ∈ Finset.univ.erase i, ∑ j ∈ (Finset.univ.erase k).erase i,
          (1 / 2 : ℝ) * V (q j - q k) :=
    funext hsplit
  rw [hfn, fderiv_add_const, totalForceCoord]
  have hderiv_sum : HasFDerivAt
      (fun qi : EuclideanSpace ℝ (Fin d) ↦ ∑ j ∈ Finset.univ.erase i, V (qi - q j))
      (∑ j ∈ Finset.univ.erase i, fderiv ℝ V (q i - q j)) (q i) := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hsub : HasFDerivAt (fun qi : EuclideanSpace ℝ (Fin d) ↦ qi - q j)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (q i) :=
      (hasFDerivAt_id (q i)).sub_const (q j)
    simpa [Function.comp_def] using (hV_diff (q i - q j)).hasFDerivAt.comp (q i) hsub
  rw [hderiv_sum.fderiv, sum_apply]

/-- Momentum partial derivative of `hamiltonian M V`:
$\partial_{p_{i,\alpha}} H_n(\mathbf{x}) = p_{i,\alpha} / M = v_{i,\alpha}$. -/
theorem partialP_hamiltonian {d n : ℕ} {M : ℝ} (hM : M ≠ 0)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : PhaseN d n) (i : Fin n) (α : Fin d) :
    partialP (hamiltonian M V) i α x = (1 / M) * (x i).2 α := by
  rw [partialP]
  have hsplit : ∀ p : EuclideanSpace ℝ (Fin d),
      hamiltonian M V (Function.update x i ((x i).1, p)) =
        (‖p‖ ^ 2 / (2 * M)) +
          ((∑ k ∈ Finset.univ.erase i, ‖(x k).2‖ ^ 2 / (2 * M)) +
            pairPotentialEnergy V (fun k ↦ (x k).1)) := by
    intro p
    rw [hamiltonian, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hq : (fun k : Fin n ↦ (Function.update x i ((x i).1, p) k).1) = fun k ↦ (x k).1 := by
      ext k
      by_cases hki : k = i <;> simp [hki]
    have hp_other :
        (∑ k ∈ Finset.univ.erase i, ‖(Function.update x i ((x i).1, p) k).2‖ ^ 2 / (2 * M)) =
        ∑ k ∈ Finset.univ.erase i, ‖(x k).2‖ ^ 2 / (2 * M) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [hki]
    rw [hq, hp_other]
    simp [add_assoc]
  have hfn : (fun p : EuclideanSpace ℝ (Fin d) ↦
      hamiltonian M V (Function.update x i ((x i).1, p))) =
      fun p ↦ (‖p‖ ^ 2 / (2 * M)) +
        ((∑ k ∈ Finset.univ.erase i, ‖(x k).2‖ ^ 2 / (2 * M)) +
          pairPotentialEnergy V (fun k ↦ (x k).1)) :=
    funext hsplit
  rw [hfn, fderiv_add_const]
  have hd : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) ↦ ‖p‖ ^ 2 / (2 * M))
      (((2 * M)⁻¹) • (2 • innerSL ℝ (x i).2)) (x i).2 := by
    simpa [div_eq_inv_mul] using
      ((hasStrictFDerivAt_norm_sq (x i).2).hasFDerivAt).const_mul ((2 * M)⁻¹)
  rw [hd.fderiv]
  simp only [smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  field_simp [hM]

/-- Position partial derivative of `hamiltonian M V`:
$-\partial_{q_{i,\alpha}} H_n(\mathbf{x}) = F_{i,\alpha}(\mathbf{q})$. -/
theorem neg_partialQ_hamiltonian {d n : ℕ} (M : ℝ)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV_diff : Differentiable ℝ V)
    (hV_even : ∀ r : EuclideanSpace ℝ (Fin d), V (-r) = V r)
    (x : PhaseN d n) (i : Fin n) (α : Fin d) :
    -partialQ (hamiltonian M V) i α x =
      totalForceCoord V (fun k ↦ (x k).1) i α := by
  rw [partialQ]
  have hsplit : ∀ q : EuclideanSpace ℝ (Fin d),
      hamiltonian M V (Function.update x i (q, (x i).2)) =
        pairPotentialEnergy V (Function.update (fun k ↦ (x k).1) i q) +
          ∑ k : Fin n, ‖(x k).2‖ ^ 2 / (2 * M) := by
    intro q
    rw [hamiltonian, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2
      by_cases hji : j = i <;> by_cases hki : k = i <;> simp [hji, hki]
    · congr 1
      ext k
      by_cases hki : k = i <;> simp [hki]
  have hfn : (fun q : EuclideanSpace ℝ (Fin d) ↦
      hamiltonian M V (Function.update x i (q, (x i).2))) =
      fun q ↦ pairPotentialEnergy V (Function.update (fun k ↦ (x k).1) i q) +
        ∑ k : Fin n, ‖(x k).2‖ ^ 2 / (2 * M) :=
    funext hsplit
  rw [hfn, fderiv_add_const]
  exact neg_partialQ_pairPotentialEnergy_eq_totalForceCoord hV_diff hV_even
    (fun k ↦ (x k).1) i α

/-- The $n$-particle Liouville operator `\label{eq:Liouvillope}`:
$\Lambda_n F_n = \sum_{i=1}^n [\nabla_{\mathbf{q}_i} \cdot (\mathbf{v}_i F_n) +
\nabla_{\mathbf{p}_i} \cdot (\mathbf{F}_i F_n)]$, where $\mathbf{v}_i = \mathbf{p}_i / M$. -/
def liouvilleOp {d n : ℕ} (M : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : PhaseN d n → ℝ) (x : PhaseN d n) : ℝ :=
  ∑ i : Fin n,
    (divQ (fun y ↦ F y • ((1 / M) • (y i).2)) i x +
      divP (fun y ↦ F y • totalForceVec V (fun k ↦ (y k).1) i) i x)

/-- Unfolding lemma for `liouvilleOp`. -/
theorem liouvilleOp_def {d n : ℕ} (M : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : PhaseN d n → ℝ) (x : PhaseN d n) :
    liouvilleOp M V F x =
      ∑ i : Fin n,
        (divQ (fun y ↦ F y • ((1 / M) • (y i).2)) i x +
          divP (fun y ↦ F y • totalForceVec V (fun k ↦ (y k).1) i) i x) :=
  rfl

/-- Proof of `\label{eq:Liouvillope}`: for any differentiable density $F_n$ and differentiable
even pair potential $V$ with $M \neq 0$, the canonical Poisson bracket $\{F_n, H_n\}$ equals
the divergence-form Liouville operator $\Lambda_n F_n$. -/
theorem poissonBracket_hamiltonian_eq_liouvilleOp {d n : ℕ} {M : ℝ} (hM : M ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV_diff : Differentiable ℝ V)
    (hV_even : ∀ r : EuclideanSpace ℝ (Fin d), V (-r) = V r)
    {F : PhaseN d n → ℝ} (hF : Differentiable ℝ F) (x : PhaseN d n) :
    poissonBracket F (hamiltonian M V) x = liouvilleOp M V F x := by
  rw [poissonBracket, liouvilleOp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hq_diff : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin d) ↦ F (Function.update x i (q, (x i).2))) (x i).1 :=
    (hF _).comp (x i).1 (differentiableAt_pi.mpr fun k ↦ by
      by_cases hki : k = i
      · subst hki
        simp only [Function.update_self]
        exact differentiableAt_id.prodMk (differentiableAt_const _)
      · simp [hki])
  have hp_diff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin d) ↦ F (Function.update x i ((x i).1, p))) (x i).2 :=
    (hF _).comp (x i).2 (differentiableAt_pi.mpr fun k ↦ by
      by_cases hki : k = i
      · subst hki
        simp only [Function.update_self]
        exact (differentiableAt_const _).prodMk differentiableAt_id
      · simp [hki])
  rw [divQ_const_smul _ F i x (fun q ↦ by simp) hq_diff,
    divP_const_smul _ F i x (fun p ↦ by
      congr 1
      ext k
      by_cases hki : k = i <;> simp [hki]) hp_diff,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [partialP_hamiltonian hM V x i α]
  have hneg := neg_partialQ_hamiltonian M hV_diff hV_even x i α
  have hqH : partialQ (hamiltonian M V) i α x =
      -totalForceCoord V (fun k ↦ (x k).1) i α := by linarith
  rw [hqH]
  simp only [PiLp.smul_apply, smul_eq_mul, totalForceVec_apply]
  ring

/-! ### Trajectory Conservation and Counterexample to `\label{liuovu}` Sign -/

/-- Along any differentiable Hamiltonian trajectory $\mathbf{x}(t) = (\mathbf{q}(t),
\mathbf{p}(t))$ satisfying $\dot{\mathbf{q}}_i = \mathbf{p}_i / M$ and
$\dot{\mathbf{p}}_i = \mathbf{F}_i(\mathbf{q})$, the density $F(t, \mathbf{x}(t))$ has zero
total time derivative if and only if $\partial_t F + \Lambda_n F = 0$, i.e.,
$\partial_t F = -\Lambda_n F$. -/
theorem liouville_trajectory_conservation {d n : ℕ} {M : ℝ} (hM : M ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV_diff : Differentiable ℝ V)
    (hV_even : ∀ r : EuclideanSpace ℝ (Fin d), V (-r) = V r)
    {F : ℝ → PhaseN d n → ℝ} (hF : Differentiable ℝ (Function.uncurry F))
    {x : ℝ → PhaseN d n} {t : ℝ}
    (hq_dot : ∀ i : Fin n,
      HasDerivAt (fun s ↦ (x s i).1) ((1 / M) • (x t i).2) t)
    (hp_dot : ∀ i : Fin n,
      HasDerivAt (fun s ↦ (x s i).2) (totalForceVec V (fun k ↦ (x t k).1) i) t) :
    HasDerivAt (fun s ↦ F s (x s)) 0 t ↔
      deriv (fun s ↦ F s (x t)) t = -liouvilleOp M V (F t) (x t) := by
  have hx_dot : HasDerivAt x
      (fun i : Fin n ↦ ((1 / M) • (x t i).2, totalForceVec V (fun k ↦ (x t k).1) i)) t := by
    have hpi : HasFDerivAt x
        (ContinuousLinearMap.pi fun i : Fin n ↦
          ((ContinuousLinearMap.id ℝ ℝ).smulRight ((1 / M) • (x t i).2)).prod
            ((ContinuousLinearMap.id ℝ ℝ).smulRight (totalForceVec V (fun k ↦ (x t k).1) i))) t :=
      (hasFDerivAt_pi (𝕜 := ℝ)).mpr fun i ↦ (hq_dot i).prodMk (hp_dot i)
    rw [hasDerivAt_iff_hasFDerivAt]
    convert hpi using 1
    ext r i <;> simp
  have hcomp : HasDerivAt (fun s ↦ F s (x s))
      (fderiv ℝ (Function.uncurry F) (t, x t)
        (1, fun i : Fin n ↦ ((1 / M) • (x t i).2, totalForceVec V (fun k ↦ (x t k).1) i))) t := by
    have hpair : HasDerivAt (fun s : ℝ ↦ (s, x s))
        ((1 : ℝ), fun i : Fin n ↦ ((1 / M) • (x t i).2, totalForceVec V (fun k ↦ (x t k).1) i)) t :=
      (hasDerivAt_id t).prodMk hx_dot
    exact (hF (t, x t)).hasFDerivAt.comp_hasDerivAt t hpair
  have hdt : HasDerivAt (fun s ↦ F s (x t))
      (fderiv ℝ (Function.uncurry F) (t, x t) (1, 0)) t := by
    have hpair0 : HasDerivAt (fun s : ℝ ↦ (s, x t)) ((1 : ℝ), 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (x t))
    exact (hF (t, x t)).hasFDerivAt.comp_hasDerivAt t hpair0
  have hFt_diff : Differentiable ℝ (F t) := fun y ↦
    (hF (t, y)).comp y ((hasFDerivAt_const (t : ℝ) y).prodMk (hasFDerivAt_id y)).differentiableAt
  have hdecomp :
      fderiv ℝ (Function.uncurry F) (t, x t)
        (1, fun i : Fin n ↦ ((1 / M) • (x t i).2, totalForceVec V (fun k ↦ (x t k).1) i)) =
      deriv (fun s ↦ F s (x t)) t + liouvilleOp M V (F t) (x t) := by
    have hdt_val : fderiv ℝ (Function.uncurry F) (t, x t) (1, 0) =
        deriv (fun s ↦ F s (x t)) t := hdt.deriv.symm
    have hliouv_eq : liouvilleOp M V (F t) (x t) =
        poissonBracket (F t) (hamiltonian M V) (x t) :=
      (poissonBracket_hamiltonian_eq_liouvilleOp hM hV_diff hV_even hFt_diff (x t)).symm
    have hsplit_vec :
        ((1 : ℝ),
          fun i : Fin n ↦ ((1 / M) • (x t i).2, totalForceVec V (fun k ↦ (x t k).1) i)) =
        ((1 : ℝ), (0 : PhaseN d n)) +
          ((0 : ℝ),
            fun i : Fin n ↦ ((1 / M) • (x t i).2, totalForceVec V (fun k ↦ (x t k).1) i)) := by
      ext <;> simp
    rw [hsplit_vec, map_add, hdt_val, hliouv_eq]
    congr 1
    rw [poissonBracket]
    have hspatial : HasFDerivAt (fun y : PhaseN d n ↦ F t y)
        ((fderiv ℝ (Function.uncurry F) (t, x t)).comp
          (ContinuousLinearMap.inr ℝ ℝ (PhaseN d n))) (x t) :=
      (hF (t, x t)).hasFDerivAt.comp (x t)
        ((hasFDerivAt_const (t : ℝ) (x t)).prodMk (hasFDerivAt_id (x t)))
    have hvec_sum :
        (fun i : Fin n ↦ ((1 / M) • (x t i).2, totalForceVec V (fun k ↦ (x t k).1) i)) =
          ∑ i : Fin n, ∑ α : Fin d,
            (((1 / M) * (x t i).2 α) •
                (Pi.single i (EuclideanSpace.single α (1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) :
                  PhaseN d n) +
              (totalForceVec V (fun k ↦ (x t k).1) i α) •
                (Pi.single i ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single α (1 : ℝ)) :
                  PhaseN d n)) := by
      ext i β
      · simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
        rw [Finset.sum_eq_single i]
        · simp [Prod.fst_sum, EuclideanSpace.single, Pi.single_apply]
        · intro k _ hki
          simp [hki]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      · simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
        rw [Finset.sum_eq_single i]
        · simp [Prod.snd_sum, EuclideanSpace.single, Pi.single_apply]
        · intro k _ hki
          simp [hki]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
    have hlin := DFunLike.congr_fun hspatial.fderiv
      (fun i : Fin n ↦ ((1 / M) • (x t i).2, totalForceVec V (fun k ↦ (x t k).1) i))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hlin
    rw [← hlin, hvec_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_add, map_smul, map_smul, partialP_hamiltonian hM V (x t) i α]
    have hqH : partialQ (hamiltonian M V) i α (x t) =
        -totalForceCoord V (fun k ↦ (x t k).1) i α := by
      linarith [neg_partialQ_hamiltonian M hV_diff hV_even (x t) i α]
    rw [hqH, totalForceVec_apply]
    have hFt_at : HasFDerivAt (fun y : PhaseN d n ↦ F t y)
        (fderiv ℝ (fun y : PhaseN d n ↦ F t y) (x t)) (x t) :=
      (hFt_diff (x t)).hasFDerivAt
    have hFt_upd : HasFDerivAt (fun y : PhaseN d n ↦ F t y)
        (fderiv ℝ (fun y : PhaseN d n ↦ F t y) (x t))
        (Function.update (x t) i ((x t i).1, (x t i).2)) := by
      rwa [Function.update_eq_self]
    have hbasisQ : fderiv ℝ (fun y : PhaseN d n ↦ F t y) (x t)
        (Pi.single i (EuclideanSpace.single α 1, 0)) = partialQ (F t) i α (x t) := by
      rw [partialQ]
      have hupd :
          (fun q : EuclideanSpace ℝ (Fin d) ↦ F t (Function.update (x t) i (q, (x t i).2))) =
          (fun y : PhaseN d n ↦ F t y) ∘ (fun q ↦ Function.update (x t) i (q, (x t i).2)) := rfl
      have hup_deriv : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin d) ↦
          Function.update (x t) i (q, (x t i).2))
          (ContinuousLinearMap.pi fun k : Fin n ↦
            if hki : k = i then
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod 0
            else 0) (x t i).1 := by
        refine (hasFDerivAt_pi (𝕜 := ℝ)).mpr fun k ↦ ?_
        by_cases hki : k = i
        · subst hki
          simp only [↓reduceDIte, Function.update_self]
          exact (hasFDerivAt_id (x t k).1).prodMk (hasFDerivAt_const (x t k).2 (x t k).1)
        · simp only [hki, ↓reduceDIte]
          have hne_fn : (fun q : EuclideanSpace ℝ (Fin d) ↦
              Function.update (x t) i (q, (x t i).2) k) = fun _ ↦ x t k := by
            ext q <;> rw [Function.update_of_ne hki]
          rw [hne_fn]
          exact hasFDerivAt_const (x t k) (x t i).1
      rw [hupd, (hFt_upd.comp (x t i).1 hup_deriv).fderiv, ContinuousLinearMap.comp_apply]
      congr 1
      ext k α'
      · by_cases hki : k = i
        · subst hki; simp [EuclideanSpace.single]
        · simp [hki]
      · by_cases hki : k = i
        · subst hki; simp
        · simp [hki]
    have hbasisP : fderiv ℝ (fun y : PhaseN d n ↦ F t y) (x t)
        (Pi.single i (0, EuclideanSpace.single α 1)) = partialP (F t) i α (x t) := by
      rw [partialP]
      have hupd :
          (fun p : EuclideanSpace ℝ (Fin d) ↦ F t (Function.update (x t) i ((x t i).1, p))) =
          (fun y : PhaseN d n ↦ F t y) ∘ (fun p ↦ Function.update (x t) i ((x t i).1, p)) := rfl
      have hup_deriv : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) ↦
          Function.update (x t) i ((x t i).1, p))
          (ContinuousLinearMap.pi fun k : Fin n ↦
            if hki : k = i then
              (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).prod
                (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
            else 0) (x t i).2 := by
        refine (hasFDerivAt_pi (𝕜 := ℝ)).mpr fun k ↦ ?_
        by_cases hki : k = i
        · subst hki
          simp only [↓reduceDIte, Function.update_self]
          exact (hasFDerivAt_const (x t k).1 (x t k).2).prodMk (hasFDerivAt_id (x t k).2)
        · simp only [hki, ↓reduceDIte]
          have hne_fn : (fun p : EuclideanSpace ℝ (Fin d) ↦
              Function.update (x t) i ((x t i).1, p) k) = fun _ ↦ x t k := by
            ext p <;> rw [Function.update_of_ne hki]
          rw [hne_fn]
          exact hasFDerivAt_const (x t k) (x t i).2
      rw [hupd, (hFt_upd.comp (x t i).2 hup_deriv).fderiv, ContinuousLinearMap.comp_apply]
      congr 1
      ext k α'
      · by_cases hki : k = i
        · subst hki; simp
        · simp [hki]
      · by_cases hki : k = i
        · subst hki; simp [EuclideanSpace.single]
        · simp [hki]
    rw [hbasisQ, hbasisP]
    simp only [smul_eq_mul]
    ring
  rw [hdecomp] at hcomp
  constructor
  · intro h0
    have heq := hcomp.unique h0
    linarith
  · intro heq
    have hzero : deriv (fun s ↦ F s (x t)) t + liouvilleOp M V (F t) (x t) = 0 := by linarith
    rwa [hzero] at hcomp

/-- Counterexample to the sign in `\label{liuovu}` ($\partial_t F_N = \Lambda_N F_N$, line 216):
for a free single particle ($N = 1, d = 3, M = 1, V = 0$) with traveling Gaussian density
$F_1(t, \mathbf{q}, \mathbf{p}) = \exp(-\|\mathbf{q} - t\mathbf{p}\|^2 - \|\mathbf{p}\|^2)$,
$F_1$ satisfies the physical Liouville equation $\partial_t F_1 = -\Lambda_1 F_1$, whereas at
$t = 0, \mathbf{q}_0 = (1, 0, 0), \mathbf{p}_0 = (1, 0, 0)$ we have
$\partial_t F_1(0, \mathbf{x}_0) = 2 e^{-2} \neq -2 e^{-2} = (\Lambda_1 F_1)(0, \mathbf{x}_0)$. -/
theorem liuovu_sign_counterexample :
    let F : ℝ → PhaseN 3 1 → ℝ := fun t x ↦
      Real.exp (-‖(x 0).1 - t • (x 0).2‖ ^ 2 - ‖(x 0).2‖ ^ 2)
    let x₀ : PhaseN 3 1 := fun _ ↦ (EuclideanSpace.single 0 1, EuclideanSpace.single 0 1)
    deriv (fun s ↦ F s x₀) 0 = -liouvilleOp 1 (fun _ ↦ 0) (F 0) x₀ ∧
      deriv (fun s ↦ F s x₀) 0 ≠ liouvilleOp 1 (fun _ ↦ 0) (F 0) x₀ := by
  intro F x₀
  have hp : ‖(x₀ 0).2‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x₀]
  have hdt : HasDerivAt (fun s : ℝ ↦ F s x₀) (2 * Real.exp (-2)) 0 := by
    have hnorm : ∀ s : ℝ, ‖(x₀ 0).1 - s • (x₀ 0).2‖ ^ 2 = (1 - s) ^ 2 := by
      intro s
      rw [EuclideanSpace.norm_sq_eq]
      simp [x₀]
      simp [Fin.sum_univ_three]
    have hfn : (fun s : ℝ ↦ F s x₀) = fun s ↦ Real.exp (-(1 - s) ^ 2 - 1) := by
      ext s
      simp only [F, hnorm s, hp]
    rw [hfn]
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - 0) ^ 1 * (-1)) 0 :=
      h1.pow 2
    have h3 : HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ 2 - 1) 2 0 := by
      convert (h2.fun_neg).sub_const (1 : ℝ) using 1
      ring_nf
    have hexp := (Real.hasDerivAt_exp (-(1 - (0 : ℝ)) ^ 2 - 1)).comp 0 h3
    rw [show (fun s : ℝ ↦ Real.exp (-(1 - s) ^ 2 - 1)) =
      Real.exp ∘ fun s ↦ -(1 - s) ^ 2 - 1 from rfl]
    convert hexp using 1
    norm_num
    ring
  have hliouv : liouvilleOp 1 (fun _ ↦ 0) (F 0) x₀ = -(2 * Real.exp (-2)) := by
    rw [liouvilleOp, Fin.sum_univ_one]
    have hF0_diff : Differentiable ℝ (F 0) := by
      intro y
      have h0 : DifferentiableAt ℝ (fun z : PhaseN 3 1 ↦ (z 0).1) y :=
        (differentiable_pi.mp differentiable_id 0 y).fst
      have h1 : DifferentiableAt ℝ (fun z : PhaseN 3 1 ↦ (z 0).2) y :=
        (differentiable_pi.mp differentiable_id 0 y).snd
      have hfn0 : F 0 = fun z : PhaseN 3 1 ↦ Real.exp (-‖(z 0).1‖ ^ 2 - ‖(z 0).2‖ ^ 2) := by
        ext z; simp [F]
      rw [hfn0]
      exact (((h0.norm_sq (𝕜 := ℝ)).neg).sub (h1.norm_sq (𝕜 := ℝ))).exp
    have hq_diff : DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin 3) ↦ F 0 (Function.update x₀ 0 (q, (x₀ 0).2))) (x₀ 0).1 :=
      (hF0_diff _).comp (x₀ 0).1 (differentiableAt_pi.mpr fun k ↦ by
        fin_cases k
        simp)
    have hp_diff : DifferentiableAt ℝ
        (fun p : EuclideanSpace ℝ (Fin 3) ↦ F 0 (Function.update x₀ 0 ((x₀ 0).1, p))) (x₀ 0).2 :=
      (hF0_diff _).comp (x₀ 0).2 (differentiableAt_pi.mpr fun k ↦ by
        fin_cases k
        exact (differentiableAt_const _).prodMk differentiableAt_id)
    rw [divQ_const_smul _ (F 0) 0 x₀ (fun q ↦ by simp) hq_diff,
      divP_const_smul _ (F 0) 0 x₀ (fun p ↦ by congr 1; ext k; fin_cases k; simp) hp_diff]
    have hforce0 : totalForceVec (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ))
        (fun k ↦ (x₀ k).1) 0 = 0 := by
      ext α
      simp [totalForceVec, totalForceCoord]
    rw [hforce0]
    simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Fin.sum_univ_three]
    have hq_deriv : ∀ α : Fin 3,
        partialQ (F 0) 0 α x₀ =
          Real.exp (-2) * (-(2 * (x₀ 0).1 α)) := by
      intro α
      rw [partialQ]
      have hfn : (fun q : EuclideanSpace ℝ (Fin 3) ↦ F 0 (Function.update x₀ 0 (q, (x₀ 0).2))) =
          fun q ↦ Real.exp (-‖q‖ ^ 2 - 1) := by
        ext q
        simp [F, hp]
      rw [hfn]
      have hd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖q‖ ^ 2 - 1))
          (Real.exp (-‖(x₀ 0).1‖ ^ 2 - 1) • (-((2 : ℝ) • innerSL ℝ (x₀ 0).1))) (x₀ 0).1 := by
        convert (((hasStrictFDerivAt_norm_sq (x₀ 0).1).hasFDerivAt).fun_neg.sub_const 1).exp using 1
        ext v
        simp
      rw [hd.fderiv]
      have hqnorm : ‖(x₀ 0).1‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [x₀]
      rw [hqnorm]
      simp only [smul_apply, neg_apply, innerSL_apply_apply,
        EuclideanSpace.inner_single_right, conj_trivial, one_mul, smul_eq_mul]
      norm_num
    rw [hq_deriv 0, hq_deriv 1, hq_deriv 2]
    simp [x₀]
    ring
  rw [hdt.deriv, hliouv]
  refine ⟨by ring, ?_⟩
  have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos _
  linarith

end Papers.arxiv_2403_14517
