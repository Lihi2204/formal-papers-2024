module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bahia Hadj Ali, Ania Adil, Fazia Bedouhene,
   "Modulating function-based fast convergent observer for the Coupled Tanks system",
   arXiv:2412.18471 (v1), https://arxiv.org/abs/2412.18471. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.FeedbackLinearization.Brunovsky
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Preliminaries for Modulating-Function-Based Fast Convergent Observers

This module formalizes the preliminaries in Section 2 (`sec_prelim`) of Bahia Hadj Ali,
Ania Adil, and Fazia Bedouhene, *"Modulating function-based fast convergent observer for the
Coupled Tanks system"* (`arXiv:2412.18471v1`), under standard Lean axioms.

## Main declarations

* **Brunovsky observable canonical form**:
  `brunovskyA`, `brunovskyA_eq_matrix_brunovskyA`, `brunovskyC`, `brunovskyB0`, `psiVec`, their
  `_def`/`_apply`/`_mulVec` APIs, and unconditional Kalman observability `isObservable_brunovsky`
  (`Assumption 1(1)`).
* **System trajectories, growth/input bounds, and fast convergence**:
  `hasDerivAt_ofLp_iff`, `outputOf`, `IsBrunovskySystemTrajectory`,
  `IsAffineLipschitzBound`, `IsNonnegAffineBound`, `IsBoundedInputFrom`,
  `IsKappaFastConvergent`, `IsExactFastConvergent`, `IsUniformKappaFastConvergent`,
  `IsObserverKappaFastConvergent`, and `IsObserverExactFastConvergent`.
* **Modulating functions and source erratum**:
  `IsLiteralModulatingFunction`, the vacuity theorem
  `not_exists_isLiteralModulatingFunction_of_three_le` showing that no `C^{m-1}([t₀, ∞))` function
  with `m ≥ 3` can have all derivatives `j < m` simultaneously bounded, vanishing at `t₀`, and
  nowhere vanishing on `(t₀, ∞)` (alongside `m = 1, 2` witnesses showing `3 ≤ m` is sharp), the
  non-vacuous modulating function predicate `IsModulatingFunction`, and the canonical exponential
  modulating function `expModulating` with `expModulatingBound`, `expModulatingTightBound`, and
  `isModulatingFunction_expModulating`.
* **Intended-domain non-vacuity**:
  `exists_fin_two_brunovsky_witness` exhibiting a concrete `Fin 2` nonlinear system trajectory,
  affine-Lipschitz nonlinearities, bounded input, modulating function, and fast-convergent bound.

## Source correspondence

Corresponds to `moad.tex`, Section `\label{sec_prelim}`:
* Canonical system `\eqref{equ: z-coordinates}`: `brunovskyA`, `brunovskyC`, `brunovskyB0`,
  `psiVec`, `outputOf`, `IsBrunovskySystemTrajectory`.
* `\label{assump}`: item (1) `isObservable_brunovsky`; item (2) `IsAffineLipschitzBound`;
  item (3) `\label{assump4}` `IsBoundedInputFrom`.
* Definition 1 ($\kappa$-fast and exact-fast convergence): `IsKappaFastConvergent`,
  `IsExactFastConvergent`, `IsUniformKappaFastConvergent`, `IsObserverKappaFastConvergent`,
  `IsObserverExactFastConvergent`.
* Definition 2 (`\label{MF}`, modulating function): `IsLiteralModulatingFunction`,
  `IsModulatingFunction`, `expModulating`, `isModulatingFunction_expModulating`.

## Formalization Notes

* **`moad.tex`, Section 2, Definition 2**: the third condition requires
  $\mu^{(j)}(t) \neq 0$ for all $t > t_0$ and all $j = 0, 1, \dots, m - 1$, alongside
  $\mu \in \mathcal{C}^{m-1}([t_0, \infty[)$, $\mu^{(j)}(t_0) = 0$, and
  $\sup_{t \ge t_0} |\mu^{(j)}(t)| \le M_j$. For any $m \ge 3$, no such function exists
  (`not_exists_isLiteralModulatingFunction_of_three_le`): monotonicity of $\mu'$ forces unbounded
  growth of $\mu$. In particular, the paper's canonical example
  $\mu(t) = (1 - e^{-(t - t_0)})^n$ violates $\mu^{(2)}(t) \neq 0$ whenever $n \ge 2$, and
  Section 3 further differentiates $\mu$ up to order $n$ in $G_n$. The non-vacuous predicate
  `IsModulatingFunction` retains $\mu \in \mathcal{C}^n([t_0, \infty[)$, $\mu^{(j)}(t_0) = 0$
  for $j < n$, $\mu(t) \neq 0$ for $t > t_0$, and $|\mu^{(j)}(t)| \le M_j$ for $j \le n$.
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2412_18471

/-! ### Brunovsky Observable Canonical Matrices and System Vector Field -/

section BrunovskyMatrices

/-- The `n × n` Brunovsky observable canonical state matrix with ones on the superdiagonal
and zeros elsewhere. -/
def brunovskyA (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  TauCeti.superdiagonalShift n

/-- Definitional unfolding of `brunovskyA`. -/
theorem brunovskyA_def (n : ℕ) :
    brunovskyA n = TauCeti.superdiagonalShift n := rfl

/-- Entrywise evaluation of `brunovskyA`. -/
@[simp, grind =]
theorem brunovskyA_apply (n : ℕ) (i j : Fin n) :
    brunovskyA n i j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 :=
  TauCeti.superdiagonalShift_apply n i j

/-- The last row of `brunovskyA (d + 1)` vanishes identically. -/
theorem brunovskyA_last_apply (d : ℕ) (j : Fin (d + 1)) :
    brunovskyA (d + 1) (Fin.last d) j = 0 :=
  TauCeti.superdiagonalShift_last_apply d j

/-- Entrywise action of `brunovskyA n` on a vector `v : Fin n → ℝ`. -/
theorem brunovskyA_mulVec_apply (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    (brunovskyA n *ᵥ v) i = if h : (i : ℕ) + 1 < n then v ⟨(i : ℕ) + 1, h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, brunovskyA_apply]
  split_ifs with h
  · have hi' : (⟨(i : ℕ) + 1, h⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, h⟩]
    · simp
    · intro j _ hj
      have hne : (j : ℕ) ≠ (i : ℕ) + 1 := fun heq ↦ hj (Fin.ext heq)
      simp [hne]
    · exact fun hmem ↦ False.elim (hmem hi')
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (j : ℕ) ≠ (i : ℕ) + 1 := by
      have hj : (j : ℕ) < n := j.isLt
      omega
    simp [hne]

/-- Vector action of `brunovskyA n` on `v : Fin n → ℝ`. -/
theorem brunovskyA_mulVec (n : ℕ) (v : Fin n → ℝ) :
    brunovskyA n *ᵥ v = fun i : Fin n ↦ if h : (i : ℕ) + 1 < n then v ⟨(i : ℕ) + 1, h⟩ else 0 :=
  funext (brunovskyA_mulVec_apply n v)

/-- On non-terminal coordinates `i.castSucc`, `brunovskyA (d + 1) *ᵥ v` shifts `v` up by one
index. -/
@[simp]
theorem brunovskyA_mulVec_castSucc {d : ℕ} (v : Fin (d + 1) → ℝ) (i : Fin d) :
    (brunovskyA (d + 1) *ᵥ v) i.castSucc = v i.succ := by
  rw [brunovskyA_mulVec_apply]
  have h : (i.castSucc : ℕ) + 1 < d + 1 := by
    rw [Fin.val_castSucc]
    exact Nat.succ_lt_succ i.isLt
  rw [dite_eq_left h]
  congr 1

/-- On the last coordinate `Fin.last d`, `brunovskyA (d + 1) *ᵥ v` vanishes. -/
@[simp]
theorem brunovskyA_mulVec_last {d : ℕ} (v : Fin (d + 1) → ℝ) :
    (brunovskyA (d + 1) *ᵥ v) (Fin.last d) = 0 := by
  rw [brunovskyA_mulVec_apply]
  simp

/-- Equality between `brunovskyA n` (`TauCeti.superdiagonalShift n`) and `Matrix.brunovskyA n`. -/
theorem brunovskyA_eq_matrix_brunovskyA (n : ℕ) :
    brunovskyA n = Matrix.brunovskyA n := by
  ext i j
  rw [brunovskyA_apply, Matrix.brunovskyA_apply]
  congr 1
  exact propext eq_comm

/-- The `1 × n` Brunovsky output matrix selecting the first state coordinate, defined via the
canonical `Matrix.brunovskyCRow n` carrier. -/
def brunovskyC (n : ℕ) : Matrix (Fin 1) (Fin n) ℝ :=
  Matrix.brunovskyCRow n

/-- Definitional unfolding of `brunovskyC`. -/
theorem brunovskyC_def (n : ℕ) :
    brunovskyC n = Matrix.brunovskyCRow n := rfl

/-- Entrywise evaluation of `brunovskyC`. -/
@[simp, grind =]
theorem brunovskyC_apply (n : ℕ) (r : Fin 1) (j : Fin n) :
    brunovskyC n r j = if (j : ℕ) = 0 then 1 else 0 :=
  Matrix.brunovskyCRow_apply n r j

/-- Entrywise action of `brunovskyC n` on a vector `v : Fin n → ℝ`. -/
theorem brunovskyC_mulVec_apply (n : ℕ) (v : Fin n → ℝ) (r : Fin 1) :
    (brunovskyC n *ᵥ v) r = if h : 0 < n then v ⟨0, h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, brunovskyC_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨0, h⟩]
    · simp
    · intro j _ hj
      have hne : (j : ℕ) ≠ 0 := fun heq ↦ hj (Fin.ext heq)
      simp [hne]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hlt : (j : ℕ) < n := j.isLt
    omega

/-- Vector action of `brunovskyC n` on `v : Fin n → ℝ`. -/
theorem brunovskyC_mulVec (n : ℕ) (v : Fin n → ℝ) :
    brunovskyC n *ᵥ v = fun _ ↦ if h : 0 < n then v ⟨0, h⟩ else 0 :=
  funext (brunovskyC_mulVec_apply n v)

/-- For dimension `d + 1`, `brunovskyC (d + 1) *ᵥ v` returns the first coordinate `v 0`. -/
@[simp]
theorem brunovskyC_mulVec_succ {d : ℕ} (v : Fin (d + 1) → ℝ) (r : Fin 1) :
    (brunovskyC (d + 1) *ᵥ v) r = v 0 := by
  rw [brunovskyC_mulVec_apply, dite_eq_left (Nat.succ_pos d)]
  rfl

/-- The `n × 1` input-channel column matrix with `1` in the last coordinate and `0` elsewhere,
defined via the canonical `Matrix.brunovskyBCol n` carrier. -/
def brunovskyB0 (n : ℕ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.brunovskyBCol n

/-- Definitional unfolding of `brunovskyB0`. -/
theorem brunovskyB0_def (n : ℕ) :
    brunovskyB0 n = Matrix.brunovskyBCol n := rfl

/-- Entrywise evaluation of `brunovskyB0`. -/
@[simp, grind =]
theorem brunovskyB0_apply (n : ℕ) (i : Fin n) (c : Fin 1) :
    brunovskyB0 n i c = if (i : ℕ) + 1 = n then 1 else 0 :=
  Matrix.brunovskyBCol_apply n i c

/-- Entrywise action of `brunovskyB0 n` on a scalar-indexed vector `w : Fin 1 → ℝ`. -/
theorem brunovskyB0_mulVec_apply (n : ℕ) (w : Fin 1 → ℝ) (i : Fin n) :
    (brunovskyB0 n *ᵥ w) i = if (i : ℕ) + 1 = n then w 0 else 0 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, brunovskyB0_apply]
  split_ifs <;> simp

/-- Vector action of `brunovskyB0 n` on `w : Fin 1 → ℝ`. -/
theorem brunovskyB0_mulVec (n : ℕ) (w : Fin 1 → ℝ) :
    brunovskyB0 n *ᵥ w = fun i : Fin n ↦ if (i : ℕ) + 1 = n then w 0 else 0 :=
  funext (brunovskyB0_mulVec_apply n w)

/-- On non-terminal coordinates `i.castSucc`, `brunovskyB0 (d + 1) *ᵥ w` vanishes. -/
@[simp]
theorem brunovskyB0_mulVec_castSucc {d : ℕ} (w : Fin 1 → ℝ) (i : Fin d) :
    (brunovskyB0 (d + 1) *ᵥ w) i.castSucc = 0 := by
  rw [brunovskyB0_mulVec_apply, Fin.val_castSucc]
  exact ite_eq_right_iff.2 fun h ↦ absurd h (by have := i.isLt; omega)

/-- On the last coordinate `Fin.last d`, `brunovskyB0 (d + 1) *ᵥ w` equals `w 0`. -/
@[simp]
theorem brunovskyB0_mulVec_last {d : ℕ} (w : Fin 1 → ℝ) :
    (brunovskyB0 (d + 1) *ᵥ w) (Fin.last d) = w 0 := by
  rw [brunovskyB0_mulVec_apply]
  simp

/-- Multiplying `brunovskyC n` on the right by `(brunovskyA n) ^ k` selects coordinate `k`. -/
theorem brunovskyC_mul_brunovskyA_pow_apply (n k : ℕ) (r : Fin 1) (j : Fin n) :
    (brunovskyC n * (brunovskyA n) ^ k) r j = if (j : ℕ) = k then 1 else 0 := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero, Matrix.mul_one, brunovskyC_apply]
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply]
    by_cases hk : k < n
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · rw [ih ⟨k, hk⟩]
        simp [brunovskyA_apply]
      · intro m _ hm
        rw [ih m]
        have hne : (m : ℕ) ≠ k := fun heq ↦ hm (Fin.ext heq)
        simp [hne]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
    · have hne_j : (j : ℕ) ≠ k + 1 := by
        have hj : (j : ℕ) < n := j.isLt
        omega
      rw [ite_eq_right_iff.2 fun h ↦ absurd h hne_j]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [ih m]
      have hne_m : (m : ℕ) ≠ k := by
        have hm : (m : ℕ) < n := m.isLt
        omega
      simp [hne_m]

/-- The Brunovsky pair `(brunovskyA n, brunovskyC n)` is unconditionally Kalman observable
for every dimension `n : ℕ`. -/
theorem isObservable_brunovsky (n : ℕ) :
    Matrix.IsObservable (brunovskyA n) (brunovskyC n) := by
  rw [brunovskyA_eq_matrix_brunovskyA, brunovskyC_def]
  exact Matrix.isObservable_brunovsky n

/-- The input-affine nonlinearity vector `Ψ(z, u)` in Brunovsky observable canonical
coordinates, having `f z + g z * u` in the last component and `0` elsewhere. -/
def psiVec (n : ℕ) (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (u : ℝ) : Fin n → ℝ :=
  fun i ↦ if (i : ℕ) + 1 = n then f z + g z * u else 0

/-- Definitional unfolding of `psiVec`. -/
theorem psiVec_def (n : ℕ) (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    psiVec n f g z u = fun i : Fin n ↦ if (i : ℕ) + 1 = n then f z + g z * u else 0 := rfl

/-- Entrywise evaluation of `psiVec`. -/
@[simp, grind =]
theorem psiVec_apply (n : ℕ) (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (u : ℝ) (i : Fin n) :
    psiVec n f g z u i = if (i : ℕ) + 1 = n then f z + g z * u else 0 := rfl

/-- On non-terminal coordinates `i.castSucc`, `psiVec (d + 1)` vanishes. -/
theorem psiVec_castSucc {d : ℕ} (f g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) (u : ℝ) (i : Fin d) :
    psiVec (d + 1) f g z u i.castSucc = 0 := by
  rw [psiVec_apply, Fin.val_castSucc]
  exact ite_eq_right (by have := i.isLt; omega)

/-- On the last coordinate `Fin.last d`, `psiVec (d + 1)` evaluates to `f z + g z * u`. -/
theorem psiVec_last {d : ℕ} (f g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) (u : ℝ) :
    psiVec (d + 1) f g z u (Fin.last d) = f z + g z * u := by
  rw [psiVec_apply]
  simp

/-- Expression of `psiVec` as a scalar multiple of the single column of `brunovskyB0`. -/
theorem psiVec_eq_mulVec (n : ℕ) (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    psiVec n f g z u = (f z + g z * u) • fun i ↦ brunovskyB0 n i 0 := by
  ext i
  simp only [psiVec_apply, Pi.smul_apply, smul_eq_mul, brunovskyB0_apply]
  split_ifs <;> ring

/-- Matrix-vector factorization `psiVec n f g z u = brunovskyB0 n *ᵥ fun _ ↦ f z + g z * u`. -/
theorem psiVec_eq_brunovskyB0_mulVec (n : ℕ) (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    psiVec n f g z u = brunovskyB0 n *ᵥ fun _ ↦ f z + g z * u := by
  ext i
  rw [psiVec_apply, brunovskyB0_mulVec_apply]

end BrunovskyMatrices

/-! ### System Trajectories, Growth/Input Bounds, and Fast Convergence -/

section SystemDefinitions

/-- Equivalence between differentiation of a curve `z : ℝ → EuclideanSpace ℝ (Fin n)` and
differentiation of its underlying coordinate vector `s ↦ (z s).ofLp`. -/
theorem hasDerivAt_ofLp_iff {n : ℕ} {z : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : Fin n → ℝ} {t : ℝ} :
    HasDerivAt (fun s ↦ (z s).ofLp) v t ↔ HasDerivAt z (WithLp.toLp 2 v) t := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  constructor
  · intro hz
    have hcomp := e.symm.hasFDerivAt.comp_hasDerivAt t hz
    change HasDerivAt (fun s ↦ e.symm (z s).ofLp) (e.symm v) t at hcomp
    exact hcomp
  · intro hz
    have hcomp := e.hasFDerivAt.comp_hasDerivAt t hz
    change HasDerivAt (fun s ↦ e (z s)) (e (WithLp.toLp 2 v)) t at hcomp
    exact hcomp

/-- Measured scalar output `y(t) = (C z(t))_0` of a canonical state trajectory `z`. -/
def outputOf {n : ℕ} (z : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  (brunovskyC n *ᵥ (z t).ofLp) 0

/-- Definitional unfolding of `outputOf`. -/
theorem outputOf_def {n : ℕ} (z : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    outputOf z t = (brunovskyC n *ᵥ (z t).ofLp) 0 := rfl

/-- Evaluation of `outputOf` in terms of the first state coordinate. -/
@[simp, grind =]
theorem outputOf_apply {n : ℕ} (z : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    outputOf z t = if h : 0 < n then z t ⟨0, h⟩ else 0 :=
  brunovskyC_mulVec_apply n (z t).ofLp 0

/-- For state dimension `d + 1`, `outputOf z t` equals the first coordinate `z t 0`. -/
theorem outputOf_succ {d : ℕ} (z : ℝ → EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    outputOf z t = z t 0 :=
  brunovskyC_mulVec_succ (z t).ofLp 0

/-- A curve `z : ℝ → EuclideanSpace ℝ (Fin n)` is a trajectory on `[t₀, ∞)` of the canonical
SISO input-affine Brunovsky system with nonlinearities `(f, g)` and input `u` if
`z'(t) = A z(t) + Ψ(z(t), u(t))` for every `t ≥ t₀`. -/
def IsBrunovskySystemTrajectory (n : ℕ) (t₀ : ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → ℝ) (z : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t ≥ t₀,
    HasDerivAt (fun s ↦ (z s).ofLp) (brunovskyA n *ᵥ (z t).ofLp + psiVec n f g (z t) (u t)) t

/-- Definitional unfolding of `IsBrunovskySystemTrajectory`. -/
theorem isBrunovskySystemTrajectory_def (n : ℕ) (t₀ : ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → ℝ) (z : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsBrunovskySystemTrajectory n t₀ f g u z =
      (∀ t ≥ t₀,
        HasDerivAt (fun s ↦ (z s).ofLp)
          (brunovskyA n *ᵥ (z t).ofLp + psiVec n f g (z t) (u t)) t) := rfl

/-- Characterization of `IsBrunovskySystemTrajectory`. -/
@[simp, grind =]
theorem isBrunovskySystemTrajectory_iff {n : ℕ} {t₀ : ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ → ℝ} {z : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsBrunovskySystemTrajectory n t₀ f g u z ↔
      ∀ t ≥ t₀,
        HasDerivAt (fun s ↦ (z s).ofLp)
          (brunovskyA n *ᵥ (z t).ofLp + psiVec n f g (z t) (u t)) t := Iff.rfl

/-- Extracting the derivative identity at `t ≥ t₀` from `IsBrunovskySystemTrajectory`. -/
theorem IsBrunovskySystemTrajectory.hasDerivAt {n : ℕ} {t₀ : ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ → ℝ} {z : ℝ → EuclideanSpace ℝ (Fin n)}
    (hz : IsBrunovskySystemTrajectory n t₀ f g u z) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivAt (fun s ↦ (z s).ofLp) (brunovskyA n *ᵥ (z t).ofLp + psiVec n f g (z t) (u t)) t :=
  hz t ht

/-- On non-terminal coordinates `i.castSucc`, a `(d + 1)`-dimensional Brunovsky system
trajectory satisfies `d/dt (z_i(t)) = z_{i+1}(t)` for all `t ≥ t₀`. -/
theorem IsBrunovskySystemTrajectory.hasDerivAt_castSucc {d : ℕ} {t₀ : ℝ}
    {f g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {u : ℝ → ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin (d + 1))}
    (hz : IsBrunovskySystemTrajectory (d + 1) t₀ f g u z) {t : ℝ} (ht : t₀ ≤ t) (i : Fin d) :
    HasDerivAt (fun s ↦ z s i.castSucc) (z t i.succ) t := by
  have hcoord := (hasDerivAt_pi.1 (hz.hasDerivAt ht)) i.castSucc
  rw [Pi.add_apply, brunovskyA_mulVec_castSucc, psiVec_castSucc, add_zero] at hcoord
  exact hcoord

/-- On the last coordinate `Fin.last d`, a `(d + 1)`-dimensional Brunovsky system trajectory
satisfies `d/dt (z_d(t)) = f(z(t)) + g(z(t)) u(t)` for all `t ≥ t₀`. -/
theorem IsBrunovskySystemTrajectory.hasDerivAt_last {d : ℕ} {t₀ : ℝ}
    {f g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {u : ℝ → ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin (d + 1))}
    (hz : IsBrunovskySystemTrajectory (d + 1) t₀ f g u z) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivAt (fun s ↦ z s (Fin.last d)) (f (z t) + g (z t) * u t) t := by
  have hcoord := (hasDerivAt_pi.1 (hz.hasDerivAt ht)) (Fin.last d)
  rw [Pi.add_apply, brunovskyA_mulVec_last, psiVec_last, zero_add] at hcoord
  exact hcoord

/-- Affine-Lipschitz quadratic growth bound with strictly positive constants `γ > 0` and `δ > 0`:
`(f z₁ - f z₂) ^ 2 ≤ γ ^ 2 * ‖z₁ - z₂‖ ^ 2 + δ ^ 2` for all `z₁, z₂ ∈ ℝⁿ`. -/
def IsAffineLipschitzBound {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ δ : ℝ) : Prop :=
  0 < γ ∧ 0 < δ ∧ ∀ z₁ z₂, (f z₁ - f z₂) ^ 2 ≤ γ ^ 2 * ‖z₁ - z₂‖ ^ 2 + δ ^ 2

/-- Definitional unfolding of `IsAffineLipschitzBound`. -/
theorem isAffineLipschitzBound_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ δ : ℝ) :
    IsAffineLipschitzBound f γ δ =
      (0 < γ ∧ 0 < δ ∧ ∀ z₁ z₂, (f z₁ - f z₂) ^ 2 ≤ γ ^ 2 * ‖z₁ - z₂‖ ^ 2 + δ ^ 2) := rfl

/-- Characterization of `IsAffineLipschitzBound`. -/
@[simp, grind =]
theorem isAffineLipschitzBound_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ δ : ℝ} :
    IsAffineLipschitzBound f γ δ ↔
      0 < γ ∧ 0 < δ ∧ ∀ z₁ z₂, (f z₁ - f z₂) ^ 2 ≤ γ ^ 2 * ‖z₁ - z₂‖ ^ 2 + δ ^ 2 := Iff.rfl

/-- Weakened affine-Lipschitz quadratic growth bound allowing `γ = 0` or `δ = 0` (`0 ≤ γ`,
`0 ≤ δ`), useful for exact-fast convergence with zero additive offset. -/
def IsNonnegAffineBound {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ δ : ℝ) : Prop :=
  0 ≤ γ ∧ 0 ≤ δ ∧ ∀ z₁ z₂, (f z₁ - f z₂) ^ 2 ≤ γ ^ 2 * ‖z₁ - z₂‖ ^ 2 + δ ^ 2

/-- Definitional unfolding of `IsNonnegAffineBound`. -/
theorem isNonnegAffineBound_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ δ : ℝ) :
    IsNonnegAffineBound f γ δ =
      (0 ≤ γ ∧ 0 ≤ δ ∧ ∀ z₁ z₂, (f z₁ - f z₂) ^ 2 ≤ γ ^ 2 * ‖z₁ - z₂‖ ^ 2 + δ ^ 2) := rfl

/-- Characterization of `IsNonnegAffineBound`. -/
@[simp, grind =]
theorem isNonnegAffineBound_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ δ : ℝ} :
    IsNonnegAffineBound f γ δ ↔
      0 ≤ γ ∧ 0 ≤ δ ∧ ∀ z₁ z₂, (f z₁ - f z₂) ^ 2 ≤ γ ^ 2 * ‖z₁ - z₂‖ ^ 2 + δ ^ 2 := Iff.rfl

/-- Every strict `IsAffineLipschitzBound` implies `IsNonnegAffineBound`. -/
theorem IsAffineLipschitzBound.isNonnegAffineBound {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ δ : ℝ} (hf : IsAffineLipschitzBound f γ δ) :
    IsNonnegAffineBound f γ δ :=
  ⟨hf.1.le, hf.2.1.le, hf.2.2⟩

/-- Extracting the quadratic inequality from `IsAffineLipschitzBound`. -/
theorem IsAffineLipschitzBound.sq_sub_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ δ : ℝ}
    (hf : IsAffineLipschitzBound f γ δ) (z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    (f z₁ - f z₂) ^ 2 ≤ γ ^ 2 * ‖z₁ - z₂‖ ^ 2 + δ ^ 2 :=
  hf.2.2 z₁ z₂

/-- Extracting the quadratic inequality from `IsNonnegAffineBound`. -/
theorem IsNonnegAffineBound.sq_sub_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ δ : ℝ}
    (hf : IsNonnegAffineBound f γ δ) (z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    (f z₁ - f z₂) ^ 2 ≤ γ ^ 2 * ‖z₁ - z₂‖ ^ 2 + δ ^ 2 :=
  hf.2.2 z₁ z₂

/-- Global Lipschitz condition `|f z₁ - f z₂| ≤ γ * ‖z₁ - z₂‖` yields `IsNonnegAffineBound f γ 0`
whenever `0 ≤ γ`. -/
theorem isNonnegAffineBound_of_lipschitz {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hf : ∀ z₁ z₂, |f z₁ - f z₂| ≤ γ * ‖z₁ - z₂‖) :
    IsNonnegAffineBound f γ 0 := by
  refine ⟨hγ, le_rfl, fun z₁ z₂ ↦ ?_⟩
  have hsq : |f z₁ - f z₂| ^ 2 ≤ (γ * ‖z₁ - z₂‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (hf z₁ z₂) 2
  simpa [sq_abs, mul_pow] using hsq

/-- Uniform bound `0 < M_u` and `|u t| ≤ M_u` for all `t ≥ t₀` on a scalar input `u`. -/
def IsBoundedInputFrom (t₀ : ℝ) (u : ℝ → ℝ) (M_u : ℝ) : Prop :=
  0 < M_u ∧ ∀ t ≥ t₀, |u t| ≤ M_u

/-- Definitional unfolding of `IsBoundedInputFrom`. -/
theorem isBoundedInputFrom_def (t₀ : ℝ) (u : ℝ → ℝ) (M_u : ℝ) :
    IsBoundedInputFrom t₀ u M_u = (0 < M_u ∧ ∀ t ≥ t₀, |u t| ≤ M_u) := rfl

/-- Characterization of `IsBoundedInputFrom`. -/
@[simp, grind =]
theorem isBoundedInputFrom_iff {t₀ : ℝ} {u : ℝ → ℝ} {M_u : ℝ} :
    IsBoundedInputFrom t₀ u M_u ↔ 0 < M_u ∧ ∀ t ≥ t₀, |u t| ≤ M_u := Iff.rfl

/-- Pointwise absolute bound `|u t| ≤ M_u` for `t ≥ t₀`. -/
theorem IsBoundedInputFrom.abs_le {t₀ : ℝ} {u : ℝ → ℝ} {M_u : ℝ}
    (hu : IsBoundedInputFrom t₀ u M_u) {t : ℝ} (ht : t₀ ≤ t) : |u t| ≤ M_u :=
  hu.2 t ht

/-- Pointwise squared bound `u t ^ 2 ≤ M_u ^ 2` for `t ≥ t₀`. -/
theorem IsBoundedInputFrom.sq_le {t₀ : ℝ} {u : ℝ → ℝ} {M_u : ℝ}
    (hu : IsBoundedInputFrom t₀ u M_u) {t : ℝ} (ht : t₀ ≤ t) : u t ^ 2 ≤ M_u ^ 2 := by
  have h : |u t| ^ 2 ≤ M_u ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hu.2 t ht) 2
  simpa [sq_abs] using h

/-- A pair `(z, zHat)` of state and estimate trajectories exhibits `κ`-fast convergence from
prescribed finite activation time `tₐ ≥ t₀` if `0 < κ` and `‖z t - zHat t‖ ≤ κ` for all
`t ≥ tₐ`. -/
def IsKappaFastConvergent {n : ℕ} (t₀ tₐ κ : ℝ)
    (z zHat : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  t₀ ≤ tₐ ∧ 0 < κ ∧ ∀ t ≥ tₐ, ‖z t - zHat t‖ ≤ κ

/-- Definitional unfolding of `IsKappaFastConvergent`. -/
theorem isKappaFastConvergent_def {n : ℕ} (t₀ tₐ κ : ℝ)
    (z zHat : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsKappaFastConvergent t₀ tₐ κ z zHat =
      (t₀ ≤ tₐ ∧ 0 < κ ∧ ∀ t ≥ tₐ, ‖z t - zHat t‖ ≤ κ) := rfl

/-- Characterization of `IsKappaFastConvergent`. -/
@[simp, grind =]
theorem isKappaFastConvergent_iff {n : ℕ} {t₀ tₐ κ : ℝ}
    {z zHat : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsKappaFastConvergent t₀ tₐ κ z zHat ↔
      t₀ ≤ tₐ ∧ 0 < κ ∧ ∀ t ≥ tₐ, ‖z t - zHat t‖ ≤ κ := Iff.rfl

/-- Exact-fast convergence (`κ = 0`) from finite time `tₐ ≥ t₀`: `‖z t - zHat t‖ = 0` for all
`t ≥ tₐ`. -/
def IsExactFastConvergent {n : ℕ} (t₀ tₐ : ℝ)
    (z zHat : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  t₀ ≤ tₐ ∧ ∀ t ≥ tₐ, ‖z t - zHat t‖ = 0

/-- Definitional unfolding of `IsExactFastConvergent`. -/
theorem isExactFastConvergent_def {n : ℕ} (t₀ tₐ : ℝ)
    (z zHat : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsExactFastConvergent t₀ tₐ z zHat =
      (t₀ ≤ tₐ ∧ ∀ t ≥ tₐ, ‖z t - zHat t‖ = 0) := rfl

/-- Characterization of `IsExactFastConvergent`. -/
@[simp, grind =]
theorem isExactFastConvergent_iff {n : ℕ} {t₀ tₐ : ℝ}
    {z zHat : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsExactFastConvergent t₀ tₐ z zHat ↔
      t₀ ≤ tₐ ∧ ∀ t ≥ tₐ, ‖z t - zHat t‖ = 0 := Iff.rfl

/-- Equivalence between `IsExactFastConvergent` and exact state agreement `z t = zHat t` for all
`t ≥ tₐ`. -/
theorem isExactFastConvergent_iff_eq {n : ℕ} {t₀ tₐ : ℝ}
    {z zHat : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsExactFastConvergent t₀ tₐ z zHat ↔ t₀ ≤ tₐ ∧ ∀ t ≥ tₐ, z t = zHat t := by
  simp only [isExactFastConvergent_iff, norm_eq_zero, sub_eq_zero]

/-- Exact-fast convergence implies `κ`-fast convergence for every `κ > 0`. -/
theorem IsExactFastConvergent.isKappaFastConvergent {n : ℕ} {t₀ tₐ κ : ℝ}
    {z zHat : ℝ → EuclideanSpace ℝ (Fin n)} (h : IsExactFastConvergent t₀ tₐ z zHat)
    (hκ : 0 < κ) : IsKappaFastConvergent t₀ tₐ κ z zHat :=
  ⟨h.1, hκ, fun t ht ↦ by rw [h.2 t ht]; exact hκ.le⟩

/-- Uniform `κ`-fast convergence over a parameterized family `e : ι → ℝ → EuclideanSpace ℝ (Fin n)`
of estimation-error trajectories: there exists `κ > 0` independent of the parameter `p : ι` such
that `‖e p t‖ ≤ κ` for all `p` and `t ≥ tₐ`. -/
def IsUniformKappaFastConvergent {n : ℕ} {ι : Type*} (t₀ tₐ : ℝ)
    (e : ι → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  t₀ ≤ tₐ ∧ ∃ κ > 0, ∀ p t, t ≥ tₐ → ‖e p t‖ ≤ κ

/-- Definitional unfolding of `IsUniformKappaFastConvergent`. -/
theorem isUniformKappaFastConvergent_def {n : ℕ} {ι : Type*} (t₀ tₐ : ℝ)
    (e : ι → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsUniformKappaFastConvergent t₀ tₐ e =
      (t₀ ≤ tₐ ∧ ∃ κ > 0, ∀ p t, t ≥ tₐ → ‖e p t‖ ≤ κ) := rfl

/-- Characterization of `IsUniformKappaFastConvergent`. -/
@[simp, grind =]
theorem isUniformKappaFastConvergent_iff {n : ℕ} {ι : Type*} {t₀ tₐ : ℝ}
    {e : ι → ℝ → EuclideanSpace ℝ (Fin n)} :
    IsUniformKappaFastConvergent t₀ tₐ e ↔
      t₀ ≤ tₐ ∧ ∃ κ > 0, ∀ p t, t ≥ tₐ → ‖e p t‖ ≤ κ := Iff.rfl

/-- An observer vector field `F (zHat, u, y)` is `κ`-fast convergent for the Brunovsky system
`(f, g, u)` at prescribed finite time `tₐ ≥ t₀` if there exists `κ > 0`, independent of initial
conditions `z₀ ≠ zHat₀`, such that every system trajectory `z` from `z₀` and observer trajectory
`zHat` from `zHat₀` satisfy `IsKappaFastConvergent t₀ tₐ κ z zHat`. -/
def IsObserverKappaFastConvergent {n : ℕ} (t₀ tₐ : ℝ)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) (u : ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → Fin n → ℝ) : Prop :=
  t₀ ≤ tₐ ∧ ∃ κ > 0,
    ∀ z₀ zHat₀ : EuclideanSpace ℝ (Fin n), z₀ ≠ zHat₀ →
      ∀ z zHat : ℝ → EuclideanSpace ℝ (Fin n),
        IsBrunovskySystemTrajectory n t₀ f g u z → z t₀ = z₀ →
        (∀ t ≥ t₀, HasDerivAt (fun s ↦ (zHat s).ofLp) (F (zHat t) (u t) (outputOf z t)) t) →
        zHat t₀ = zHat₀ →
        IsKappaFastConvergent t₀ tₐ κ z zHat

/-- Definitional unfolding of `IsObserverKappaFastConvergent`. -/
theorem isObserverKappaFastConvergent_def {n : ℕ} (t₀ tₐ : ℝ)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) (u : ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → Fin n → ℝ) :
    IsObserverKappaFastConvergent t₀ tₐ f g u F =
      (t₀ ≤ tₐ ∧ ∃ κ > 0,
        ∀ z₀ zHat₀ : EuclideanSpace ℝ (Fin n), z₀ ≠ zHat₀ →
          ∀ z zHat : ℝ → EuclideanSpace ℝ (Fin n),
            IsBrunovskySystemTrajectory n t₀ f g u z → z t₀ = z₀ →
            (∀ t ≥ t₀,
              HasDerivAt (fun s ↦ (zHat s).ofLp) (F (zHat t) (u t) (outputOf z t)) t) →
            zHat t₀ = zHat₀ →
            IsKappaFastConvergent t₀ tₐ κ z zHat) := rfl

/-- Characterization of `IsObserverKappaFastConvergent`. -/
@[simp, grind =]
theorem isObserverKappaFastConvergent_iff {n : ℕ} {t₀ tₐ : ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → Fin n → ℝ} :
    IsObserverKappaFastConvergent t₀ tₐ f g u F ↔
      t₀ ≤ tₐ ∧ ∃ κ > 0,
        ∀ z₀ zHat₀ : EuclideanSpace ℝ (Fin n), z₀ ≠ zHat₀ →
          ∀ z zHat : ℝ → EuclideanSpace ℝ (Fin n),
            IsBrunovskySystemTrajectory n t₀ f g u z → z t₀ = z₀ →
            (∀ t ≥ t₀,
              HasDerivAt (fun s ↦ (zHat s).ofLp) (F (zHat t) (u t) (outputOf z t)) t) →
            zHat t₀ = zHat₀ →
            IsKappaFastConvergent t₀ tₐ κ z zHat := Iff.rfl

/-- An observer vector field `F (zHat, u, y)` is exact-fast convergent for `(f, g, u)` at
prescribed finite time `tₐ ≥ t₀` if for all initial conditions `z₀ ≠ zHat₀`, every system
trajectory `z` from `z₀` and observer trajectory `zHat` from `zHat₀` satisfy
`IsExactFastConvergent t₀ tₐ z zHat`. -/
def IsObserverExactFastConvergent {n : ℕ} (t₀ tₐ : ℝ)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) (u : ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → Fin n → ℝ) : Prop :=
  t₀ ≤ tₐ ∧
    ∀ z₀ zHat₀ : EuclideanSpace ℝ (Fin n), z₀ ≠ zHat₀ →
      ∀ z zHat : ℝ → EuclideanSpace ℝ (Fin n),
        IsBrunovskySystemTrajectory n t₀ f g u z → z t₀ = z₀ →
        (∀ t ≥ t₀, HasDerivAt (fun s ↦ (zHat s).ofLp) (F (zHat t) (u t) (outputOf z t)) t) →
        zHat t₀ = zHat₀ →
        IsExactFastConvergent t₀ tₐ z zHat

/-- Definitional unfolding of `IsObserverExactFastConvergent`. -/
theorem isObserverExactFastConvergent_def {n : ℕ} (t₀ tₐ : ℝ)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) (u : ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → Fin n → ℝ) :
    IsObserverExactFastConvergent t₀ tₐ f g u F =
      (t₀ ≤ tₐ ∧
        ∀ z₀ zHat₀ : EuclideanSpace ℝ (Fin n), z₀ ≠ zHat₀ →
          ∀ z zHat : ℝ → EuclideanSpace ℝ (Fin n),
            IsBrunovskySystemTrajectory n t₀ f g u z → z t₀ = z₀ →
            (∀ t ≥ t₀,
              HasDerivAt (fun s ↦ (zHat s).ofLp) (F (zHat t) (u t) (outputOf z t)) t) →
            zHat t₀ = zHat₀ →
            IsExactFastConvergent t₀ tₐ z zHat) := rfl

/-- Characterization of `IsObserverExactFastConvergent`. -/
@[simp, grind =]
theorem isObserverExactFastConvergent_iff {n : ℕ} {t₀ tₐ : ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → Fin n → ℝ} :
    IsObserverExactFastConvergent t₀ tₐ f g u F ↔
      t₀ ≤ tₐ ∧
        ∀ z₀ zHat₀ : EuclideanSpace ℝ (Fin n), z₀ ≠ zHat₀ →
          ∀ z zHat : ℝ → EuclideanSpace ℝ (Fin n),
            IsBrunovskySystemTrajectory n t₀ f g u z → z t₀ = z₀ →
            (∀ t ≥ t₀,
              HasDerivAt (fun s ↦ (zHat s).ofLp) (F (zHat t) (u t) (outputOf z t)) t) →
            zHat t₀ = zHat₀ →
            IsExactFastConvergent t₀ tₐ z zHat := Iff.rfl

/-- Exact-fast observer convergence implies `κ`-fast observer convergence. -/
theorem IsObserverExactFastConvergent.isObserverKappaFastConvergent {n : ℕ} {t₀ tₐ : ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → Fin n → ℝ}
    (h : IsObserverExactFastConvergent t₀ tₐ f g u F) :
    IsObserverKappaFastConvergent t₀ tₐ f g u F :=
  ⟨h.1, 1, zero_lt_one, fun z₀ zHat₀ hne z zHat hz hz0 hzHat hzHat0 ↦
    (h.2 z₀ zHat₀ hne z zHat hz hz0 hzHat hzHat0).isKappaFastConvergent zero_lt_one⟩

end SystemDefinitions

/-! ### Modulating Functions, Literal-Definition Vacuity, and Exponential Example -/

section ModulatingFunctions

/-- Literal modulating-function predicate matching all four conditions stated verbatim in the
source definition: `μ ∈ C^{m-1}([t₀, ∞))`, `μ^{(j)}(t₀) = 0` for `j < m`, `μ^{(j)}(t) ≠ 0`
for all `t > t₀` and all `j < m`, and `|μ^{(j)}(t)| ≤ M j` for all `t ≥ t₀` and `j < m`.
This predicate is vacuous for `m ≥ 3`; see `not_exists_isLiteralModulatingFunction_of_three_le`.
-/
def IsLiteralModulatingFunction (m : ℕ) (t₀ : ℝ) (μ : ℝ → ℝ) (M : ℕ → ℝ) : Prop :=
  1 ≤ m ∧
    ContDiffOn ℝ (m - 1) μ (Set.Ici t₀) ∧
    (∀ j < m, iteratedDerivWithin j μ (Set.Ici t₀) t₀ = 0) ∧
    (∀ j < m, ∀ t > t₀, iteratedDerivWithin j μ (Set.Ici t₀) t ≠ 0) ∧
    (∀ j < m, ∀ t ≥ t₀, |iteratedDerivWithin j μ (Set.Ici t₀) t| ≤ M j)

/-- Definitional unfolding of `IsLiteralModulatingFunction`. -/
theorem isLiteralModulatingFunction_def (m : ℕ) (t₀ : ℝ) (μ : ℝ → ℝ) (M : ℕ → ℝ) :
    IsLiteralModulatingFunction m t₀ μ M =
      (1 ≤ m ∧
        ContDiffOn ℝ (m - 1) μ (Set.Ici t₀) ∧
        (∀ j < m, iteratedDerivWithin j μ (Set.Ici t₀) t₀ = 0) ∧
        (∀ j < m, ∀ t > t₀, iteratedDerivWithin j μ (Set.Ici t₀) t ≠ 0) ∧
        (∀ j < m, ∀ t ≥ t₀, |iteratedDerivWithin j μ (Set.Ici t₀) t| ≤ M j)) := rfl

/-- Characterization of `IsLiteralModulatingFunction`. -/
@[simp, grind =]
theorem isLiteralModulatingFunction_iff {m : ℕ} {t₀ : ℝ} {μ : ℝ → ℝ} {M : ℕ → ℝ} :
    IsLiteralModulatingFunction m t₀ μ M ↔
      1 ≤ m ∧
        ContDiffOn ℝ (m - 1) μ (Set.Ici t₀) ∧
        (∀ j < m, iteratedDerivWithin j μ (Set.Ici t₀) t₀ = 0) ∧
        (∀ j < m, ∀ t > t₀, iteratedDerivWithin j μ (Set.Ici t₀) t ≠ 0) ∧
        (∀ j < m, ∀ t ≥ t₀, |iteratedDerivWithin j μ (Set.Ici t₀) t| ≤ M j) := Iff.rfl

private lemma pos_on_Ioi_of_continuousOn_of_ne_zero {t₀ t₁ : ℝ} (ht₁ : t₀ < t₁)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ici t₀))
    (hg_ne : ∀ t > t₀, g t ≠ 0) (hg_pos : 0 < g t₁) :
    ∀ t > t₀, 0 < g t := by
  intro t ht
  by_contra hle
  push Not at hle
  have hlt : g t < 0 := lt_of_le_of_ne hle (hg_ne t ht)
  rcases le_total t t₁ with hle_t | hle_t
  · have hsub : Icc t t₁ ⊆ Ici t₀ := fun _ hx ↦ ht.le.trans hx.1
    obtain ⟨c, hc, hzc⟩ := intermediate_value_Icc hle_t (hg_cont.mono hsub)
      ⟨hlt.le, hg_pos.le⟩
    exact hg_ne c (lt_of_lt_of_le ht hc.1) hzc
  · have hsub : Icc t₁ t ⊆ Ici t₀ := fun _ hx ↦ ht₁.le.trans hx.1
    obtain ⟨c, hc, hzc⟩ := intermediate_value_Icc' hle_t (hg_cont.mono hsub)
      ⟨hlt.le, hg_pos.le⟩
    exact hg_ne c (lt_of_lt_of_le ht₁ hc.1) hzc

private lemma hasDerivAt_iteratedDerivWithin_of_gt {m k : ℕ} {t₀ : ℝ} {μ : ℝ → ℝ}
    (hcd : ContDiffOn ℝ m μ (Set.Ici t₀)) (hk : k < m) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (iteratedDerivWithin k μ (Set.Ici t₀))
      (iteratedDerivWithin (k + 1) μ (Set.Ici t₀) t) t := by
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin k μ (Set.Ici t₀)) (Set.Ici t₀) :=
    hcd.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hk) (uniqueDiffOn_Ici t₀)
  have hnhds : Set.Ici t₀ ∈ nhds t := Ici_mem_nhds ht
  have hdat : DifferentiableAt ℝ (iteratedDerivWithin k μ (Set.Ici t₀)) t :=
    (hdiff t ht.le).differentiableAt hnhds
  rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds hnhds]
  exact hdat.hasDerivAt

private lemma false_of_isLiteralModulating_pos {m : ℕ} (hm : 3 ≤ m) {t₀ : ℝ}
    {μ : ℝ → ℝ} {M : ℕ → ℝ} (h : IsLiteralModulatingFunction m t₀ μ M)
    (h1_pos : 0 < iteratedDerivWithin 1 μ (Set.Ici t₀) (t₀ + 1)) : False := by
  have hcd : ContDiffOn ℝ (m - 1 : ℕ) μ (Set.Ici t₀) := h.2.1
  have hu : UniqueDiffOn ℝ (Set.Ici t₀) := uniqueDiffOn_Ici t₀
  have hcont0 : ContinuousOn μ (Set.Ici t₀) := hcd.continuousOn
  have hcont1 : ContinuousOn (iteratedDerivWithin 1 μ (Set.Ici t₀)) (Set.Ici t₀) :=
    hcd.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr (by omega)) hu
  have hcont2 : ContinuousOn (iteratedDerivWithin 2 μ (Set.Ici t₀)) (Set.Ici t₀) :=
    hcd.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr (by omega)) hu
  have hderiv0 : ∀ t > t₀, HasDerivAt μ (iteratedDerivWithin 1 μ (Set.Ici t₀) t) t := by
    intro t ht
    simpa [iteratedDerivWithin_zero] using
      hasDerivAt_iteratedDerivWithin_of_gt hcd (by omega : 0 < m - 1) ht
  have hderiv1 : ∀ t > t₀,
      HasDerivAt (iteratedDerivWithin 1 μ (Set.Ici t₀))
        (iteratedDerivWithin 2 μ (Set.Ici t₀) t) t :=
    fun t ht ↦ hasDerivAt_iteratedDerivWithin_of_gt hcd (by omega : 1 < m - 1) ht
  have hpos1 : ∀ t > t₀, 0 < iteratedDerivWithin 1 μ (Set.Ici t₀) t :=
    pos_on_Ioi_of_continuousOn_of_ne_zero (by linarith) hcont1
      (h.2.2.2.1 1 (by omega)) h1_pos
  obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope (iteratedDerivWithin 1 μ (Set.Ici t₀))
    (iteratedDerivWithin 2 μ (Set.Ici t₀)) (by linarith : t₀ < t₀ + 1)
    (hcont1.mono (Icc_subset_Ici_self)) (fun x hx ↦ hderiv1 x hx.1)
  have hμ1_t0 : iteratedDerivWithin 1 μ (Set.Ici t₀) t₀ = 0 := h.2.2.1 1 (by omega)
  have hc_pos : 0 < iteratedDerivWithin 2 μ (Set.Ici t₀) c := by
    rw [hmc, hμ1_t0]
    simpa using h1_pos
  have hpos2 : ∀ t > t₀, 0 < iteratedDerivWithin 2 μ (Set.Ici t₀) t :=
    pos_on_Ioi_of_continuousOn_of_ne_zero hc.1 hcont2 (h.2.2.2.1 2 (by omega)) hc_pos
  have hmono1 : MonotoneOn (iteratedDerivWithin 1 μ (Set.Ici t₀)) (Set.Ici t₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₀) hcont1
      (f' := iteratedDerivWithin 2 μ (Set.Ici t₀)) ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      exact (hderiv1 x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hpos2 x hx).le
  let δ : ℝ := iteratedDerivWithin 1 μ (Set.Ici t₀) (t₀ + 1)
  have hδ : 0 < δ := h1_pos
  let T : ℝ := t₀ + 1 + (max 0 (M 0 - μ (t₀ + 1)) + 1) / δ
  have hnum_pos : 0 < max 0 (M 0 - μ (t₀ + 1)) + 1 := by
    linarith [le_max_left (0 : ℝ) (M 0 - μ (t₀ + 1))]
  have hdiv_pos : 0 < (max 0 (M 0 - μ (t₀ + 1)) + 1) / δ := div_pos hnum_pos hδ
  have htT : t₀ + 1 < T := by
    dsimp [T]
    linarith
  have ht0_le_T : t₀ ≤ T := by linarith
  obtain ⟨ξ, hξ, hmξ⟩ := exists_hasDerivAt_eq_slope μ (iteratedDerivWithin 1 μ (Set.Ici t₀))
    htT (hcont0.mono fun _ hx ↦ le_trans (by linarith) hx.1)
    (fun x hx ↦ hderiv0 x (by linarith [hx.1]))
  have hδ_le : δ ≤ (μ T - μ (t₀ + 1)) / (T - (t₀ + 1)) := by
    rw [← hmξ]
    exact hmono1 (show t₀ ≤ t₀ + 1 by linarith) (show t₀ ≤ ξ by linarith [hξ.1]) hξ.1.le
  have hsub_pos : 0 < T - (t₀ + 1) := sub_pos.2 htT
  have hlower : μ (t₀ + 1) + δ * (T - (t₀ + 1)) ≤ μ T := by
    have := (le_div_iff₀ hsub_pos).1 hδ_le
    linarith
  have hT_sub : T - (t₀ + 1) = (max 0 (M 0 - μ (t₀ + 1)) + 1) / δ := by
    dsimp [T]
    ring
  rw [hT_sub, mul_div_cancel₀ _ hδ.ne'] at hlower
  have hmax : M 0 - μ (t₀ + 1) ≤ max 0 (M 0 - μ (t₀ + 1)) := le_max_right _ _
  have hbound : μ T ≤ M 0 := le_trans (le_abs_self (μ T))
    (by simpa [iteratedDerivWithin_zero] using h.2.2.2.2 0 (by omega) T ht0_le_T)
  linarith

/-- **Source erratum (vacuity of the literal modulating-function definition for `m ≥ 3`)**:
no function `μ : ℝ → ℝ` on `[t₀, ∞)` can satisfy `IsLiteralModulatingFunction m t₀ μ M`
when `3 ≤ m`. -/
theorem not_exists_isLiteralModulatingFunction_of_three_le {m : ℕ} (hm : 3 ≤ m) (t₀ : ℝ) :
    ¬ ∃ (μ : ℝ → ℝ) (M : ℕ → ℝ), IsLiteralModulatingFunction m t₀ μ M := by
  rintro ⟨μ, M, h⟩
  have hne : iteratedDerivWithin 1 μ (Set.Ici t₀) (t₀ + 1) ≠ 0 :=
    h.2.2.2.1 1 (by omega) (t₀ + 1) (by linarith)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hneg_mod : IsLiteralModulatingFunction m t₀ (-μ) M := by
      refine ⟨h.1, h.2.1.neg, fun j hj ↦ ?_, fun j hj t ht ↦ ?_, fun j hj t ht ↦ ?_⟩
      · rw [iteratedDerivWithin_neg, h.2.2.1 j hj, neg_zero]
      · rw [iteratedDerivWithin_neg, neg_ne_zero]
        exact h.2.2.2.1 j hj t ht
      · rw [iteratedDerivWithin_neg, abs_neg]
        exact h.2.2.2.2 j hj t ht
    have h1_neg_pos : 0 < iteratedDerivWithin 1 (-μ) (Set.Ici t₀) (t₀ + 1) := by
      rw [iteratedDerivWithin_neg]
      linarith
    exact false_of_isLiteralModulating_pos hm hneg_mod h1_neg_pos
  · exact false_of_isLiteralModulating_pos hm h hpos

/-- Sharp, non-vacuous `n`-th order modulating-function predicate on `[t₀, ∞)`:
`1 ≤ n`, `μ ∈ C^n([t₀, ∞))`, `μ^{(j)}(t₀) = 0` for all `j < n`, `μ(t) ≠ 0` for all `t > t₀`,
and `|μ^{(j)}(t)| ≤ M j` for all `j ≤ n` and `t ≥ t₀`. -/
def IsModulatingFunction (n : ℕ) (t₀ : ℝ) (μ : ℝ → ℝ) (M : ℕ → ℝ) : Prop :=
  1 ≤ n ∧
    ContDiffOn ℝ n μ (Set.Ici t₀) ∧
    (∀ j < n, iteratedDerivWithin j μ (Set.Ici t₀) t₀ = 0) ∧
    (∀ t > t₀, μ t ≠ 0) ∧
    (∀ j ≤ n, ∀ t ≥ t₀, |iteratedDerivWithin j μ (Set.Ici t₀) t| ≤ M j)

/-- Definitional unfolding of `IsModulatingFunction`. -/
theorem isModulatingFunction_def (n : ℕ) (t₀ : ℝ) (μ : ℝ → ℝ) (M : ℕ → ℝ) :
    IsModulatingFunction n t₀ μ M =
      (1 ≤ n ∧
        ContDiffOn ℝ n μ (Set.Ici t₀) ∧
        (∀ j < n, iteratedDerivWithin j μ (Set.Ici t₀) t₀ = 0) ∧
        (∀ t > t₀, μ t ≠ 0) ∧
        (∀ j ≤ n, ∀ t ≥ t₀, |iteratedDerivWithin j μ (Set.Ici t₀) t| ≤ M j)) := rfl

/-- Characterization of `IsModulatingFunction`. -/
@[simp, grind =]
theorem isModulatingFunction_iff {n : ℕ} {t₀ : ℝ} {μ : ℝ → ℝ} {M : ℕ → ℝ} :
    IsModulatingFunction n t₀ μ M ↔
      1 ≤ n ∧
        ContDiffOn ℝ n μ (Set.Ici t₀) ∧
        (∀ j < n, iteratedDerivWithin j μ (Set.Ici t₀) t₀ = 0) ∧
        (∀ t > t₀, μ t ≠ 0) ∧
        (∀ j ≤ n, ∀ t ≥ t₀, |iteratedDerivWithin j μ (Set.Ici t₀) t| ≤ M j) := Iff.rfl

/-- Convenience constructor for `IsModulatingFunction` from global `ContDiff ℝ n μ` and global
`iteratedDeriv`. -/
theorem IsModulatingFunction.of_contDiff {n : ℕ} {t₀ : ℝ} {μ : ℝ → ℝ} {M : ℕ → ℝ}
    (hn : 1 ≤ n) (hcd : ContDiff ℝ n μ)
    (ht0 : ∀ j < n, iteratedDeriv j μ t₀ = 0) (hne : ∀ t > t₀, μ t ≠ 0)
    (hbdd : ∀ j ≤ n, ∀ t ≥ t₀, |iteratedDeriv j μ t| ≤ M j) :
    IsModulatingFunction n t₀ μ M := by
  have hu : UniqueDiffOn ℝ (Set.Ici t₀) := uniqueDiffOn_Ici t₀
  have heq : ∀ j ≤ n, ∀ t ≥ t₀,
      iteratedDerivWithin j μ (Set.Ici t₀) t = iteratedDeriv j μ t := by
    intro j hj t ht
    exact iteratedDerivWithin_eq_iteratedDeriv hu
      (hcd.contDiffAt.of_le (Nat.cast_le.mpr hj)) ht
  refine ⟨hn, hcd.contDiffOn, ?_, hne, ?_⟩
  · intro j hj
    rw [heq j hj.le t₀ le_rfl]
    exact ht0 j hj
  · intro j hj t ht
    rw [heq j hj t ht]
    exact hbdd j hj t ht

/-- Extracting `1 ≤ n` from `IsModulatingFunction`. -/
theorem IsModulatingFunction.one_le {n : ℕ} {t₀ : ℝ} {μ : ℝ → ℝ} {M : ℕ → ℝ}
    (h : IsModulatingFunction n t₀ μ M) : 1 ≤ n := h.1

/-- Extracting `ContDiffOn ℝ n μ (Set.Ici t₀)` from `IsModulatingFunction`. -/
theorem IsModulatingFunction.contDiffOn {n : ℕ} {t₀ : ℝ} {μ : ℝ → ℝ} {M : ℕ → ℝ}
    (h : IsModulatingFunction n t₀ μ M) : ContDiffOn ℝ n μ (Set.Ici t₀) := h.2.1

/-- Extracting initial vanishing `iteratedDerivWithin j μ (Set.Ici t₀) t₀ = 0` for `j < n`. -/
theorem IsModulatingFunction.iteratedDerivWithin_t0_eq_zero {n : ℕ} {t₀ : ℝ} {μ : ℝ → ℝ}
    {M : ℕ → ℝ} (h : IsModulatingFunction n t₀ μ M) {j : ℕ} (hj : j < n) :
    iteratedDerivWithin j μ (Set.Ici t₀) t₀ = 0 := h.2.2.1 j hj

/-- Extracting `μ t₀ = 0` from `IsModulatingFunction`. -/
theorem IsModulatingFunction.apply_t0 {n : ℕ} {t₀ : ℝ} {μ : ℝ → ℝ} {M : ℕ → ℝ}
    (h : IsModulatingFunction n t₀ μ M) : μ t₀ = 0 := by
  simpa [iteratedDerivWithin_zero] using h.2.2.1 0 h.1

/-- Extracting `μ t ≠ 0` for `t > t₀` from `IsModulatingFunction`. -/
theorem IsModulatingFunction.ne_zero {n : ℕ} {t₀ : ℝ} {μ : ℝ → ℝ} {M : ℕ → ℝ}
    (h : IsModulatingFunction n t₀ μ M) {t : ℝ} (ht : t₀ < t) : μ t ≠ 0 := h.2.2.2.1 t ht

/-- Extracting the derivative bound `|iteratedDerivWithin j μ (Set.Ici t₀) t| ≤ M j` for
`j ≤ n` and `t ≥ t₀`. -/
theorem IsModulatingFunction.abs_iteratedDerivWithin_le {n : ℕ} {t₀ : ℝ} {μ : ℝ → ℝ}
    {M : ℕ → ℝ} (h : IsModulatingFunction n t₀ μ M) {j : ℕ} (hj : j ≤ n)
    {t : ℝ} (ht : t₀ ≤ t) :
    |iteratedDerivWithin j μ (Set.Ici t₀) t| ≤ M j := h.2.2.2.2 j hj t ht

/-- Extracting `|μ t| ≤ M 0` for `t ≥ t₀` from `IsModulatingFunction`. -/
theorem IsModulatingFunction.abs_le {n : ℕ} {t₀ : ℝ} {μ : ℝ → ℝ} {M : ℕ → ℝ}
    (h : IsModulatingFunction n t₀ μ M) {t : ℝ} (ht : t₀ ≤ t) : |μ t| ≤ M 0 := by
  simpa [iteratedDerivWithin_zero] using h.2.2.2.2 0 (Nat.zero_le n) t ht

/-- For `j ≤ n`, the bound constant `M j` of a modulating function is nonnegative. -/
theorem IsModulatingFunction.M_nonneg {n : ℕ} {t₀ : ℝ} {μ : ℝ → ℝ} {M : ℕ → ℝ}
    (h : IsModulatingFunction n t₀ μ M) {j : ℕ} (hj : j ≤ n) : 0 ≤ M j :=
  le_trans (abs_nonneg _) (h.abs_iteratedDerivWithin_le hj le_rfl)

/-- On the open half-line `(t₀, ∞)`, `iteratedDerivWithin j μ (Set.Ici t₀)` agrees with the
two-sided `iteratedDeriv j μ` for every `j ≤ n`. -/
theorem IsModulatingFunction.iteratedDerivWithin_eq_iteratedDeriv {n : ℕ} {t₀ : ℝ} {μ : ℝ → ℝ}
    {M : ℕ → ℝ} (h : IsModulatingFunction n t₀ μ M) {j : ℕ} (hj : j ≤ n)
    {t : ℝ} (ht : t₀ < t) :
    iteratedDerivWithin j μ (Set.Ici t₀) t = iteratedDeriv j μ t :=
  _root_.iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici t₀)
    ((h.contDiffOn.contDiffAt (Ici_mem_nhds ht)).of_le (Nat.cast_le.mpr hj)) ht.le

/-- Derivative bound `|iteratedDeriv j μ t| ≤ M j` for `j ≤ n` and `t > t₀`. -/
theorem IsModulatingFunction.abs_iteratedDeriv_le {n : ℕ} {t₀ : ℝ} {μ : ℝ → ℝ} {M : ℕ → ℝ}
    (h : IsModulatingFunction n t₀ μ M) {j : ℕ} (hj : j ≤ n) {t : ℝ} (ht : t₀ < t) :
    |iteratedDeriv j μ t| ≤ M j := by
  rw [← h.iteratedDerivWithin_eq_iteratedDeriv hj ht]
  exact h.abs_iteratedDerivWithin_le hj ht.le

/-- Continuity of `iteratedDerivWithin j μ (Set.Ici t₀)` on `[t₀, ∞)` for `j ≤ n`. -/
theorem IsModulatingFunction.continuousOn_iteratedDerivWithin {n : ℕ} {t₀ : ℝ} {μ : ℝ → ℝ}
    {M : ℕ → ℝ} (h : IsModulatingFunction n t₀ μ M) {j : ℕ} (hj : j ≤ n) :
    ContinuousOn (iteratedDerivWithin j μ (Set.Ici t₀)) (Set.Ici t₀) :=
  h.contDiffOn.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr hj) (uniqueDiffOn_Ici t₀)

/-- On `(t₀, ∞)`, `iteratedDerivWithin j μ (Set.Ici t₀)` has classical derivative
`iteratedDerivWithin (j + 1) μ (Set.Ici t₀) t` for every `j < n`. -/
theorem IsModulatingFunction.hasDerivAt_iteratedDerivWithin {n : ℕ} {t₀ : ℝ} {μ : ℝ → ℝ}
    {M : ℕ → ℝ} (h : IsModulatingFunction n t₀ μ M) {j : ℕ} (hj : j < n)
    {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (iteratedDerivWithin j μ (Set.Ici t₀))
      (iteratedDerivWithin (j + 1) μ (Set.Ici t₀) t) t :=
  hasDerivAt_iteratedDerivWithin_of_gt h.contDiffOn hj ht

/-- On `(t₀, ∞)`, `iteratedDeriv j μ` has classical derivative `iteratedDeriv (j + 1) μ t` for
every `j < n`. -/
theorem IsModulatingFunction.hasDerivAt_iteratedDeriv {n : ℕ} {t₀ : ℝ} {μ : ℝ → ℝ} {M : ℕ → ℝ}
    (h : IsModulatingFunction n t₀ μ M) {j : ℕ} (hj : j < n) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (iteratedDeriv j μ) (iteratedDeriv (j + 1) μ t) t := by
  have heq : iteratedDeriv j μ =ᶠ[𝓝 t] iteratedDerivWithin j μ (Set.Ici t₀) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (h.iteratedDerivWithin_eq_iteratedDeriv hj.le hs).symm
  rw [← h.iteratedDerivWithin_eq_iteratedDeriv hj ht]
  exact (h.hasDerivAt_iteratedDerivWithin hj ht).congr_of_eventuallyEq heq

/-- Canonical exponential modulating function `μ(t) = (1 - exp(-(t - t₀))) ^ n`. -/
noncomputable def expModulating (n : ℕ) (t₀ t : ℝ) : ℝ :=
  (1 - Real.exp (-(t - t₀))) ^ n

/-- Definitional unfolding of `expModulating`. -/
theorem expModulating_def (n : ℕ) (t₀ : ℝ) :
    expModulating n t₀ = fun t ↦ (1 - Real.exp (-(t - t₀))) ^ n := rfl

/-- Pointwise evaluation of `expModulating`. -/
@[simp, grind =]
theorem expModulating_apply (n : ℕ) (t₀ t : ℝ) :
    expModulating n t₀ t = (1 - Real.exp (-(t - t₀))) ^ n := rfl

/-- Upper bound `∑ k ≤ n, C(n, k) * k ^ j` on `|μ^{(j)}(t)|` for `expModulating n t₀` on
`[t₀, ∞)`. -/
def expModulatingBound (n j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (k : ℝ) ^ j

/-- Definitional unfolding of `expModulatingBound`. -/
theorem expModulatingBound_def (n j : ℕ) :
    expModulatingBound n j =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (k : ℝ) ^ j := rfl

/-- Evaluation of `expModulatingBound`. -/
@[simp, grind =]
theorem expModulatingBound_apply (n j : ℕ) :
    expModulatingBound n j =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (k : ℝ) ^ j := rfl

/-- Tight derivative bound sequence for `expModulating n t₀`, taking the sharp value `1` at
`j = 0` and `expModulatingBound n j` for `j ≥ 1`. -/
def expModulatingTightBound (n j : ℕ) : ℝ :=
  if j = 0 then 1 else expModulatingBound n j

/-- Definitional unfolding of `expModulatingTightBound`. -/
theorem expModulatingTightBound_def (n j : ℕ) :
    expModulatingTightBound n j = if j = 0 then 1 else expModulatingBound n j := rfl

/-- Evaluation of `expModulatingTightBound`. -/
@[simp, grind =]
theorem expModulatingTightBound_apply (n j : ℕ) :
    expModulatingTightBound n j = if j = 0 then 1 else expModulatingBound n j := rfl

/-- The canonical exponential modulating function `expModulating n t₀` is `C^∞` on `ℝ`. -/
theorem contDiff_expModulating (n : ℕ) (t₀ : ℝ) :
    ContDiff ℝ ⊤ (expModulating n t₀) := by
  unfold expModulating
  fun_prop

private lemma expModulating_eq_sum (n : ℕ) (t₀ t : ℝ) :
    expModulating n t₀ t =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * Real.exp (-(k : ℝ) * (t - t₀)) := by
  rw [expModulating_apply, sub_eq_add_neg, add_comm, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, neg_pow, ← Real.exp_nat_mul]
  ring_nf

private lemma iteratedDeriv_exp_neg_mul_sub (k j : ℕ) (t₀ t : ℝ) :
    iteratedDeriv j (fun s ↦ Real.exp (-(k : ℝ) * (s - t₀))) t =
      (-(k : ℝ)) ^ j * Real.exp (-(k : ℝ) * (t - t₀)) := by
  have hcomp := congrFun (iteratedDeriv_comp_sub_const j (fun τ ↦ Real.exp (-(k : ℝ) * τ)) t₀) t
  rw [iteratedDeriv_exp_const_mul] at hcomp
  exact hcomp

/-- Explicit finite-sum formula for the `j`-th derivative of `expModulating n t₀`. -/
theorem iteratedDeriv_expModulating_eq_sum (n j : ℕ) (t₀ t : ℝ) :
    iteratedDeriv j (expModulating n t₀) t =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * (-(k : ℝ)) ^ j * Real.exp (-(k : ℝ) * (t - t₀)) :=
  by
  have hfn :
      expModulating n t₀ =
        ∑ k ∈ Finset.range (n + 1),
          fun s ↦ (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * Real.exp (-(k : ℝ) * (s - t₀)) := by
    ext s
    simpa [Finset.sum_apply] using expModulating_eq_sum n t₀ s
  rw [hfn, iteratedDeriv_sum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcd : ContDiffAt ℝ j (fun s ↦ Real.exp (-(k : ℝ) * (s - t₀))) t :=
      (by fun_prop : ContDiff ℝ ⊤ (fun s ↦ Real.exp (-(k : ℝ) * (s - t₀)))).contDiffAt.of_le
        le_top
    rw [iteratedDeriv_const_mul _ hcd, iteratedDeriv_exp_neg_mul_sub]
    ring
  · intro k _
    exact (by fun_prop : ContDiff ℝ ⊤
      (fun s ↦ (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) *
        Real.exp (-(k : ℝ) * (s - t₀)))).contDiffAt.of_le le_top

private lemma iteratedDeriv_pow_eq_zero_of_lt {g : ℝ → ℝ} {t₀ : ℝ}
    (hg : ContDiff ℝ ⊤ g) (hg0 : g t₀ = 0) :
    ∀ {n j : ℕ}, j < n → iteratedDeriv j (fun t ↦ g t ^ n) t₀ = 0 := by
  intro n
  induction n with
  | zero =>
    intro j hj
    exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    intro j hj
    have hpow : (fun t ↦ g t ^ (n + 1)) = g * fun t ↦ g t ^ n := by
      ext t
      exact pow_succ' (g t) n
    rw [hpow, iteratedDeriv_mul (hg.contDiffAt.of_le le_top)
      ((hg.pow n).contDiffAt.of_le le_top)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hi0 : i = 0
    · subst hi0
      simp [hg0]
    · have hij : j - i < n := by omega
      rw [ih hij, mul_zero]

/-- All derivatives of `expModulating n t₀` of order `j < n` vanish at `t₀`. -/
theorem iteratedDeriv_expModulating_eq_zero_of_lt {n j : ℕ} (hj : j < n) (t₀ : ℝ) :
    iteratedDeriv j (expModulating n t₀) t₀ = 0 := by
  have hg : ContDiff ℝ ⊤ (fun t ↦ 1 - Real.exp (-(t - t₀))) := by fun_prop
  have hg0 : (1 - Real.exp (-(t₀ - t₀))) = 0 := by simp
  simpa [expModulating_def] using iteratedDeriv_pow_eq_zero_of_lt hg hg0 hj

/-- For `t > t₀`, `expModulating n t₀ t` is strictly positive. -/
theorem expModulating_pos_of_gt (n : ℕ) {t₀ t : ℝ} (ht : t₀ < t) :
    0 < expModulating n t₀ t := by
  rw [expModulating_apply]
  have hexp : Real.exp (-(t - t₀)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  exact pow_pos (sub_pos.2 hexp) n

/-- For `t > t₀`, `expModulating n t₀ t` is nonzero. -/
theorem expModulating_ne_zero_of_gt (n : ℕ) {t₀ t : ℝ} (ht : t₀ < t) :
    expModulating n t₀ t ≠ 0 :=
  (expModulating_pos_of_gt n ht).ne'

/-- For `t ≥ t₀`, `expModulating n t₀ t` is nonnegative. -/
theorem expModulating_nonneg (n : ℕ) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    0 ≤ expModulating n t₀ t := by
  rw [expModulating_apply]
  have hexp : Real.exp (-(t - t₀)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  exact pow_nonneg (sub_nonneg.2 hexp) n

/-- For `t ≥ t₀`, `expModulating n t₀ t ≤ 1`. -/
theorem expModulating_le_one (n : ℕ) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    expModulating n t₀ t ≤ 1 := by
  rw [expModulating_apply]
  have hexp_pos : 0 < Real.exp (-(t - t₀)) := Real.exp_pos _
  have hexp_le : Real.exp (-(t - t₀)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  exact pow_le_one₀ (sub_nonneg.2 hexp_le) (by linarith)

/-- For `t ≥ t₀`, `|expModulating n t₀ t| ≤ 1`. -/
theorem abs_expModulating_le_one (n : ℕ) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    |expModulating n t₀ t| ≤ 1 := by
  rw [abs_of_nonneg (expModulating_nonneg n ht)]
  exact expModulating_le_one n ht

/-- For `t ≥ t₀`, the `j`-th derivative of `expModulating n t₀` is bounded in absolute value
by `expModulatingBound n j`. -/
theorem abs_iteratedDeriv_expModulating_le (n j : ℕ) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    |iteratedDeriv j (expModulating n t₀) t| ≤ expModulatingBound n j := by
  rw [iteratedDeriv_expModulating_eq_sum, expModulatingBound_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have hexp_pos : 0 < Real.exp (-(k : ℝ) * (t - t₀)) := Real.exp_pos _
  have hexp_le : Real.exp (-(k : ℝ) * (t - t₀)) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg k))
      (sub_nonneg.2 ht))
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos hexp_pos]
  exact mul_le_of_le_one_right (by positivity) hexp_le

/-- The canonical exponential function `expModulating n t₀` is an `n`-th order modulating
function (`IsModulatingFunction`) with derivative bounds `expModulatingBound n` whenever `1 ≤ n`.
-/
theorem isModulatingFunction_expModulating {n : ℕ} (hn : 1 ≤ n) (t₀ : ℝ) :
    IsModulatingFunction n t₀ (expModulating n t₀) (expModulatingBound n) :=
  IsModulatingFunction.of_contDiff hn ((contDiff_expModulating n t₀).of_le le_top)
    (fun _ hj ↦ iteratedDeriv_expModulating_eq_zero_of_lt hj t₀)
    (fun _ ht ↦ expModulating_ne_zero_of_gt n ht)
    (fun j _ _ ht ↦ abs_iteratedDeriv_expModulating_le n j ht)

/-- Tight-bound version of `isModulatingFunction_expModulating` with `M 0 = 1`. -/
theorem isModulatingFunction_expModulating_tight {n : ℕ} (hn : 1 ≤ n) (t₀ : ℝ) :
    IsModulatingFunction n t₀ (expModulating n t₀) (expModulatingTightBound n) := by
  refine IsModulatingFunction.of_contDiff hn ((contDiff_expModulating n t₀).of_le le_top)
    (fun _ hj ↦ iteratedDeriv_expModulating_eq_zero_of_lt hj t₀)
    (fun _ ht ↦ expModulating_ne_zero_of_gt n ht) fun j _ t ht ↦ ?_
  by_cases hj0 : j = 0
  · subst hj0
    simpa [expModulatingTightBound_apply] using abs_expModulating_le_one n ht
  · rw [expModulatingTightBound_apply, ite_eq_right hj0]
    exact abs_iteratedDeriv_expModulating_le n j ht

/-- Sharpness witness for `m = 1`: `expModulating 1 t₀` satisfies `IsLiteralModulatingFunction 1`
with bound constant `1`. -/
theorem isLiteralModulatingFunction_expModulating_one (t₀ : ℝ) :
    IsLiteralModulatingFunction 1 t₀ (expModulating 1 t₀) (fun _ ↦ 1) := by
  have hcd : ContDiff ℝ (1 - 1 : ℕ) (expModulating 1 t₀) :=
    (contDiff_expModulating 1 t₀).of_le le_top
  refine ⟨le_rfl, hcd.contDiffOn, ?_, ?_, ?_⟩
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [iteratedDerivWithin_zero]
  · intro j hj t ht
    have hj0 : j = 0 := by omega
    subst hj0
    simpa [iteratedDerivWithin_zero] using expModulating_ne_zero_of_gt 1 ht
  · intro j hj t ht
    have hj0 : j = 0 := by omega
    subst hj0
    simpa [iteratedDerivWithin_zero] using abs_expModulating_le_one 1 ht

/-- Sharpness witness for `m = 2`: `expModulating 2 t₀` satisfies `IsLiteralModulatingFunction 2`
with `M 0 = 1` and `M 1 = 2`, showing that the threshold `3 ≤ m` in
`not_exists_isLiteralModulatingFunction_of_three_le` is best possible. -/
theorem isLiteralModulatingFunction_expModulating_two (t₀ : ℝ) :
    IsLiteralModulatingFunction 2 t₀ (expModulating 2 t₀) (fun j ↦ if j = 0 then 1 else 2) := by
  have hu : UniqueDiffOn ℝ (Set.Ici t₀) := uniqueDiffOn_Ici t₀
  have hcd : ContDiff ℝ ⊤ (expModulating 2 t₀) := contDiff_expModulating 2 t₀
  have heq : ∀ j : ℕ, ∀ t ≥ t₀,
      iteratedDerivWithin j (expModulating 2 t₀) (Set.Ici t₀) t =
        iteratedDeriv j (expModulating 2 t₀) t := fun j t ht ↦
    _root_.iteratedDerivWithin_eq_iteratedDeriv hu (hcd.contDiffAt.of_le le_top) ht
  have hderiv1 : ∀ t : ℝ,
      iteratedDeriv 1 (expModulating 2 t₀) t =
        2 * Real.exp (-(t - t₀)) * (1 - Real.exp (-(t - t₀))) := by
    intro t
    rw [iteratedDeriv_expModulating_eq_sum 2 1 t₀ t, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hexp2 : Real.exp (-(2 * (t - t₀))) = Real.exp (-(t - t₀)) ^ 2 := by
      rw [show -(2 * (t - t₀)) = (-(t - t₀)) + (-(t - t₀)) by ring, Real.exp_add, sq]
    norm_num [Nat.choose]
    rw [show t₀ - t = -(t - t₀) by ring, hexp2]
    ring
  refine ⟨by omega, (hcd.of_le le_top).contDiffOn, ?_, ?_, ?_⟩
  · intro j hj
    rw [heq j t₀ le_rfl]
    exact iteratedDeriv_expModulating_eq_zero_of_lt hj t₀
  · intro j hj t ht
    rw [heq j t ht.le]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simpa using expModulating_ne_zero_of_gt 2 ht
    · rw [hderiv1 t]
      have hexp_pos : 0 < Real.exp (-(t - t₀)) := Real.exp_pos _
      have hexp_lt : Real.exp (-(t - t₀)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      exact ne_of_gt (mul_pos (mul_pos zero_lt_two hexp_pos) (sub_pos.2 hexp_lt))
  · intro j hj t ht
    rw [heq j t ht]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simpa using abs_expModulating_le_one 2 ht
    · rw [hderiv1 t]
      have hexp_pos : 0 < Real.exp (-(t - t₀)) := Real.exp_pos _
      have hexp_le : Real.exp (-(t - t₀)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have hnonneg : 0 ≤ 2 * Real.exp (-(t - t₀)) * (1 - Real.exp (-(t - t₀))) :=
        mul_nonneg (mul_nonneg zero_lt_two.le hexp_pos.le) (sub_nonneg.2 hexp_le)
      dsimp only
      rw [ite_eq_right one_ne_zero, abs_of_nonneg hnonneg]
      nlinarith

end ModulatingFunctions

/-! ### Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Joint intended-domain non-vacuity witness on `Fin 2`: there exist genuinely time-varying
non-constant system trajectories, non-constant affine-Lipschitz nonlinearities `(f, g)`, a
time-varying bounded input `u`, a second-order modulating function `expModulating 2 0`, and a
`κ`-fast convergence bound all holding simultaneously. -/
theorem exists_fin_two_brunovsky_witness :
    ∃ (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (u : ℝ → ℝ)
      (z zHat : ℝ → EuclideanSpace ℝ (Fin 2)),
      IsBrunovskySystemTrajectory 2 0 f g u z ∧
      IsAffineLipschitzBound f 2 1 ∧
      IsAffineLipschitzBound g 1 1 ∧
      IsBoundedInputFrom 0 u 2 ∧
      IsModulatingFunction 2 0 (expModulating 2 0) (expModulatingTightBound 2) ∧
      IsKappaFastConvergent 0 0 2 z zHat ∧
      z 0 ≠ z 1 ∧ f (z 0) ≠ f (z 1) ∧ g (z 0) ≠ g (z 1) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ -2 * z 1
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 1 / (1 + (z 0) ^ 2)
  let u : ℝ → ℝ := fun t ↦ -Real.exp (-t) * (1 + Real.exp (-t) ^ 2)
  let z : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![Real.exp (-t), -Real.exp (-t)]
  let zHat : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  refine ⟨f, g, u, z, zHat, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> dsimp only
    · have hd : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
      have hrhs : (brunovskyA 2 *ᵥ (z t).ofLp + psiVec 2 f g (z t) (u t)) 0 = -Real.exp (-t) := by
        have hz0 : (z t).ofLp 1 = -Real.exp (-t) := rfl
        have hA0 : (brunovskyA 2 *ᵥ (z t).ofLp) (0 : Fin 1).castSucc = (z t).ofLp 1 :=
          brunovskyA_mulVec_castSucc (d := 1) (z t).ofLp 0
        have hP0 : psiVec 2 f g (z t) (u t) (0 : Fin 1).castSucc = 0 :=
          psiVec_castSucc (d := 1) f g (z t) (u t) 0
        change (brunovskyA 2 *ᵥ (z t).ofLp) (0 : Fin 1).castSucc +
            psiVec 2 f g (z t) (u t) (0 : Fin 1).castSucc = -Real.exp (-t)
        rw [hA0, hP0, hz0, add_zero]
      change HasDerivAt (fun s ↦ Real.exp (-s))
        ((brunovskyA 2 *ᵥ (z t).ofLp + psiVec 2 f g (z t) (u t)) 0) t
      rw [hrhs]
      exact hd
    · have hd : HasDerivAt (fun s ↦ -Real.exp (-s)) (Real.exp (-t)) t :=
        (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg).congr_deriv (by ring)
      have hrhs : (brunovskyA 2 *ᵥ (z t).ofLp + psiVec 2 f g (z t) (u t)) 1 = Real.exp (-t) := by
        have hA1 : (brunovskyA 2 *ᵥ (z t).ofLp) (Fin.last 1) = 0 :=
          brunovskyA_mulVec_last (d := 1) (z t).ofLp
        have hP1 : psiVec 2 f g (z t) (u t) (Fin.last 1) = f (z t) + g (z t) * u t :=
          psiVec_last (d := 1) f g (z t) (u t)
        change (brunovskyA 2 *ᵥ (z t).ofLp) (Fin.last 1) +
            psiVec 2 f g (z t) (u t) (Fin.last 1) = Real.exp (-t)
        rw [hA1, hP1, zero_add]
        dsimp [f, g, u, z]
        have hpos : 0 < 1 + Real.exp (-t) ^ 2 := by positivity
        field_simp [hpos.ne']
        ring
      change HasDerivAt (fun s ↦ -Real.exp (-s))
        ((brunovskyA 2 *ᵥ (z t).ofLp + psiVec 2 f g (z t) (u t)) 1) t
      rw [hrhs]
      exact hd
  · refine ⟨by norm_num, by norm_num, fun z₁ z₂ ↦ ?_⟩
    have hnorm : ‖z₁ - z₂‖ ^ 2 = (z₁ 0 - z₂ 0) ^ 2 + (z₁ 1 - z₂ 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp
    have hsub : (f z₁ - f z₂) ^ 2 = 4 * (z₁ 1 - z₂ 1) ^ 2 := by
      dsimp [f]
      ring
    nlinarith [sq_nonneg (z₁ 0 - z₂ 0)]
  · refine ⟨by norm_num, by norm_num, fun z₁ z₂ ↦ ?_⟩
    have hg01 : ∀ w : EuclideanSpace ℝ (Fin 2), 0 ≤ g w ∧ g w ≤ 1 := fun w ↦ by
      dsimp [g]
      have hpos : 0 < 1 + w 0 ^ 2 := by positivity
      exact ⟨div_nonneg zero_le_one hpos.le, div_le_one_of_le₀ (by linarith [sq_nonneg (w 0)])
        hpos.le⟩
    have h1 := hg01 z₁
    have h2 := hg01 z₂
    have hsq : (g z₁ - g z₂) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖z₁ - z₂‖]
  · refine ⟨by norm_num, fun t ht ↦ ?_⟩
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    dsimp [u]
    rw [abs_mul, abs_neg, abs_of_pos hexp_pos,
      abs_of_pos (show 0 < 1 + Real.exp (-t) ^ 2 by positivity)]
    nlinarith [sq_nonneg (Real.exp (-t))]
  · exact isModulatingFunction_expModulating_tight (by omega : 1 ≤ 2) 0
  · refine ⟨le_rfl, by norm_num, fun t ht ↦ ?_⟩
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hsq : ‖z t - zHat t‖ ^ 2 ≤ 2 ^ 2 := by
      rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hz0 : z t 0 = Real.exp (-t) := rfl
      have hz1 : z t 1 = -Real.exp (-t) := rfl
      rw [hz0, hz1]
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 hsq
  · intro h
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    have hexp : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    simp [z] at h0
    linarith
  · intro h
    have hexp : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    have hf0 : f (z 0) = 2 := by
      change -2 * (-Real.exp (-0)) = 2
      simp
    have hf1 : f (z 1) = 2 * Real.exp (-1) := by
      change -2 * (-Real.exp (-1)) = 2 * Real.exp (-1)
      ring
    linarith
  · intro h
    have hg0 : g (z 0) = 1 / 2 := by
      change 1 / (1 + (Real.exp (-0)) ^ 2) = 1 / 2
      norm_num
    have hg1 : g (z 1) = 1 / (1 + Real.exp (-1 : ℝ) ^ 2) := rfl
    rw [hg0, hg1] at h
    have hexp_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos (-1)
    have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    have hpos : 0 < 1 + Real.exp (-1 : ℝ) ^ 2 := by positivity
    rw [div_eq_div_iff (by norm_num) hpos.ne'] at h
    nlinarith

end NonVacuityWitness

end Papers.arxiv_2412_18471
