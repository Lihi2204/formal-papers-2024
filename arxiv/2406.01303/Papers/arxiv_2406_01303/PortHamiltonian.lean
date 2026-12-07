module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Kirchhoff, "A behavioural approach to
   port-controlled systems", arXiv:2406.01303, https://arxiv.org/abs/2406.01303v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01303.PortControlled
public import Papers.arxiv_2406_01303.PortPotential
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Port-Hamiltonian Systems on Euclidean Space

This module formalizes finite-dimensional dissipative port-Hamiltonian systems on $\mathbb{R}^n$,
their differential passivity and energy-dissipation laws, the extended dissipative Hamiltonian
enclosing continuous interval sheaf $\mathfrak{B}$ with time-varying auxiliary port potentials
$H_\alpha \in \mathcal{C}^{0,1}([0, \tau] \times \mathbb{R}^m, \mathbb{R})$, the integral
closed-system monomorphism $A : \mathfrak{B}_0 \hookrightarrow \mathfrak{B}$, the enclosing
interface machine $(\mathfrak{B}, \mathfrak{E}, \mathfrak{A}, \xi)$ and port-Hamiltonian machine
$(\widehat{\mathfrak{B}}, \widehat{\mathfrak{E}}, \widehat{\mathfrak{A}}, \psi)$, the theorem that
every port-Hamiltonian system is a port-controlled dissipative Hamiltonian system, source-errata
counterexamples, and the damped/undamped planar mass-spring witness from Section 4.1 of Jonas
Kirchhoff, *"A behavioural approach to port-controlled systems"* (`arXiv:2406.01303v1`), building
on `Papers.arxiv_2406_01303.PortControlled` and `Papers.arxiv_2406_01303.PortPotential`, in
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_01303.PortHamiltonianStructure`,
  `Papers.arxiv_2406_01303.PortHamiltonianStructure.closedDrift`,
  `Papers.arxiv_2406_01303.PortHamiltonianStructure.portDrift`,
  `Papers.arxiv_2406_01303.PortHamiltonianStructure.portOutput`: dissipative port-Hamiltonian
  data $(J, R, B, H)$ on $\mathbb{R}^n$ with port space $\mathbb{R}^m$, drifts, and passive output.
- `Papers.arxiv_2406_01303.PortHamiltonianStructure.hasDerivAt_hamiltonian_along_port`,
  `Papers.arxiv_2406_01303.PortHamiltonianStructure.power_balance_le`,
  `Papers.arxiv_2406_01303.PortHamiltonianStructure.closed_dissipation_le_zero`: differential
  power-balance and passivity laws along controlled and closed trajectories.
- `Papers.arxiv_2406_01303.PortHamiltonianStructure.extJ`,
  `Papers.arxiv_2406_01303.PortHamiltonianStructure.extR`,
  `Papers.arxiv_2406_01303.EnclosingHamiltonianSection`,
  `Papers.arxiv_2406_01303.PortHamiltonianStructure.enclosingHamiltonianSheaf`: extended
  structure matrices $\mathcal{J}, \mathcal{R}$ and gauge-normalized enclosing sheaf $\mathfrak{B}$.
- `Papers.arxiv_2406_01303.PortHamiltonianStructure.closedHamiltonianSheaf`,
  `Papers.arxiv_2406_01303.PortHamiltonianStructure.enclosingHamiltonianMachine`,
  `Papers.arxiv_2406_01303.PortHamiltonianStructure.portHamiltonianMachine`,
  `Papers.arxiv_2406_01303.PortHamiltonianStructure.closedToEnclosingEmb`,
  `Papers.arxiv_2406_01303.PortHamiltonianStructure.portToEnclosingSheafEmb`,
  `Papers.arxiv_2406_01303.PortHamiltonianStructure.portToEnclosingHom`,
  `Papers.arxiv_2406_01303.PortHamiltonianStructure.closedToPortSheafEmb`,
  `Papers.arxiv_2406_01303.PortHamiltonianStructure.closedToPortHom`,
  `Papers.arxiv_2406_01303.PortHamiltonianStructure.isPortControlledSystem`: behavioural
  embeddings $A$, $\Xi$, $\Psi$ proving that every port-Hamiltonian machine is port-controlled.
- `Papers.arxiv_2406_01303.unitIntegratorPH`, `Papers.arxiv_2406_01303.linearPotentialPH`,
  `Papers.arxiv_2406_01303.raw_integral_embedding_not_shift_commuting`,
  `Papers.arxiv_2406_01303.pointwise_output_image_not_gluing`,
  `Papers.arxiv_2406_01303.double_shift_auxPot_discrepancy`,
  `Papers.arxiv_2406_01303.massSpringPortHamiltonian`,
  `Papers.arxiv_2406_01303.massSpringPortHamiltonian_nondegenerate`: Section 4.1 counterexamples
  and non-degenerate planar mass-spring witness.

## Source correspondence

- Equation (4.1) (`Behavioural_arxiv.tex:421-446`): `PortHamiltonianStructure`, `closedDrift`,
  `portDrift`, `portOutput`, `closedHamiltonianSheaf`, `extJ`, `extR`.
- Enclosing sheaf $\mathfrak{B}$ and embedding $A : \mathfrak{B}_0 \hookrightarrow \mathfrak{B}$
  (`Behavioural_arxiv.tex:447-468`): `EnclosingHamiltonianSection`, `enclosingHamiltonianSheaf`,
  `closedToEnclosingEmb`, `mono_closedToEnclosingEmb`.
- Machines and diagram of embeddings $\Psi, \Xi$ (`Behavioural_arxiv.tex:469-496`):
  `enclosingHamiltonianMachine`, `portHamiltonianMachine`, `portToEnclosingHom`, `closedToPortHom`,
  `isPortControlledSystem`.

## Formalization Notes

- **Section 4.1, lines 449 and 453 (`arXiv:2406.01303v1`)**: $H_\alpha \in \mathcal{C}^{0,1}([0,
  \tau] \times \mathbb{R}^m, \mathbb{R})$ is defined only on $[0, \tau] \times \mathbb{R}^m$, yet
  the ODE writes $H_\alpha(t - \vartheta, \cdot)$ while restricting both $\vartheta \mapsto
  \vartheta - \sigma$ and $H_\alpha \mapsto H_\alpha(\cdot + \sigma, \cdot)$, yielding a double
  shift $H_\alpha(t - \vartheta + 2\sigma, \cdot) \neq H_\alpha(t + \sigma - \vartheta, \cdot)$
  (`double_shift_auxPot_discrepancy`). Evaluating $H_\alpha(t, \cdot)$ directly on $[0, \tau]$ is
  well-typed and restriction-invariant. (Line 447 also prints $\mathbb{R}^n$ instead of
  $\mathbb{R}^{n+m}$.)
- **Section 4.1, lines 453, 457, and 493 (`arXiv:2406.01303v1`)**: Because $\zeta(t) =
  -\int_0^t B(x(w))^\top \nabla H(x(w))\,\mathrm{d}w$ vanishes at $t = 0$, unnormalized restriction
  $\xi \mapsto \xi(\cdot + \sigma)$ fails to commute with $A$ and $\Xi_0$
  (`raw_integral_embedding_not_shift_commuting`). Imposing $\zeta(0) = 0$ and $H_\alpha(t, 0) = 0$
  with `TimeVaryingPortPotential.shiftGauge` makes $\mathfrak{B}$ a sheaf and $A, \Xi_0$ natural.
- **Section 4.1, lines 469--482 (`arXiv:2406.01303v1`)**: The sectionwise image of
  $\varphi_{\widehat{\mathfrak{E}}}$ need not satisfy gluing (`pointwise_output_image_not_gluing` on
  `unitIntegratorPH`); using `contCurveSheaf m` gives genuine continuous interval sheaves. On
  $A(x, \vartheta)$, $\varphi_{\mathfrak{A}} \circ A = 0$ while $\varphi_{\mathfrak{E}} \circ A =
  B(x)^\top \nabla H(x)$, so $\Psi$ is a `swapped` morphism of continuous machines.
-/

public section

namespace Papers.arxiv_2406_01303

open CategoryTheory Opposite
open scoped Matrix

private theorem continuous_matrix_mulVec {X : Type*} [TopologicalSpace X] {a b : ℕ}
    {M : X → Matrix (Fin a) (Fin b) ℝ} {v : X → Fin b → ℝ}
    (hM : Continuous M) (hv : Continuous v) : Continuous (fun p ↦ M p *ᵥ v p) :=
  continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
    (((continuous_apply j).comp ((continuous_apply i).comp hM)).mul ((continuous_apply j).comp hv))

private theorem continuous_matrix_transpose {X : Type*} [TopologicalSpace X] {a b : ℕ}
    {M : X → Matrix (Fin a) (Fin b) ℝ} (hM : Continuous M) : Continuous (fun p ↦ (M p)ᵀ) :=
  continuous_pi fun j ↦ continuous_pi fun i ↦
    (continuous_apply j).comp ((continuous_apply i).comp hM)

@[simp] private theorem contCurve_zero_apply {n : ℕ} {τ : ContInterval}
    (t : Set.Icc (0 : ℝ) τ.val) : (0 : ContCurve n τ) t = 0 := rfl
@[simp] private theorem contCurve_zero_shift {n : ℕ} {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁) :
    (0 : ContCurve n τ₁).shift s = 0 := ContCurve.ext_apply fun _ ↦ rfl
private theorem posSemidef_zero_matrix (n : ℕ) : (0 : Matrix (Fin n) (Fin n) ℝ).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by simp [Matrix.IsHermitian]) fun _ ↦ by simp
private theorem mono_id_sheaf (F : ContIntervalSheaf) : CategoryTheory.Mono (𝟙 F) :=
  (ContIntervalSheaf.mono_iff_injective (𝟙 F)).mpr fun _ _ _ h ↦ h

private theorem neg_antiderivCurve_shift_eq {m : ℕ} {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁)
    (v : ContCurve m τ₁) (t : Set.Icc (0 : ℝ) τ₀.val) :
    -antiderivCurve v ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩ -
      -antiderivCurve v ⟨s.offset, s.offset_nonneg, by linarith [s.offset_le, τ₀.nonneg]⟩ =
      -antiderivCurve (v.shift s) t := by
  rw [← antiderivCurve_shift_sub s v t]; abel

/-! ### Dissipative port-Hamiltonian structures, passivity, and extended structure matrices -/

/-- Finite-dimensional dissipative port-Hamiltonian structure $(J, R, B, H)$ on $\mathbb{R}^n$
with port space $\mathbb{R}^m$, where $J(x)^\top = -J(x)$, $R(x) = R(x)^\top \ge 0$, $J, R, B$ are
continuous, and $H \in \mathcal{C}^1(\mathbb{R}^n, \mathbb{R})$. -/
structure PortHamiltonianStructure (n m : ℕ) where
  /-- Skew-symmetric interconnection matrix field $J \in \mathcal{C}(\mathbb{R}^n,
  \mathbb{R}^{n \times n})$. -/
  J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- Symmetric positive-semidefinite dissipation matrix field $R \in \mathcal{C}(\mathbb{R}^n,
  \mathbb{R}^{n \times n})$. -/
  R : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- Input-port matrix field $B \in \mathcal{C}(\mathbb{R}^n, \mathbb{R}^{n \times m})$. -/
  B : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ
  /-- Continuously differentiable Hamiltonian $H \in \mathcal{C}^1(\mathbb{R}^n, \mathbb{R})$. -/
  H : (Fin n → ℝ) → ℝ
  /-- Continuity of $J$. -/
  continuous_J : Continuous J
  /-- Continuity of $R$. -/
  continuous_R : Continuous R
  /-- Continuity of $B$. -/
  continuous_B : Continuous B
  /-- $C^1$ regularity of $H$. -/
  contDiff_H : ContDiff ℝ 1 H
  /-- Pointwise skew-symmetry $J(x)^\top = -J(x)$. -/
  skew_J : ∀ x, (J x)ᵀ = -J x
  /-- Pointwise positive semidefiniteness $R(x) = R(x)^\top \ge 0$. -/
  posSemidef_R : ∀ x, (R x).PosSemidef

namespace PortHamiltonianStructure

variable {n m : ℕ}

/-- Pointwise symmetry $R(x)^\top = R(x)$ of the dissipation matrix field. -/
theorem transpose_R (S : PortHamiltonianStructure n m) (x : Fin n → ℝ) : (S.R x)ᵀ = S.R x := by
  simpa [Matrix.IsHermitian] using (S.posSemidef_R x).1

/-- Global differentiability of the Hamiltonian $H$. -/
theorem differentiable_H (S : PortHamiltonianStructure n m) : Differentiable ℝ S.H :=
  S.contDiff_H.differentiable one_ne_zero

/-- Continuity of the coordinate gradient $\nabla H : \mathbb{R}^n \to \mathbb{R}^n$. -/
theorem continuous_grad_H (S : PortHamiltonianStructure n m) : Continuous (Dynamics.grad S.H) :=
  continuous_grad_of_contDiff_one S.contDiff_H

/-- Closed dissipative Hamiltonian vector field $f_0(x) = (J(x) - R(x)) \nabla H(x)$. -/
@[expose] noncomputable def closedDrift (S : PortHamiltonianStructure n m) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  (S.J x - S.R x) *ᵥ Dynamics.grad S.H x
/-- Definitional unfolding of `closedDrift`. -/
theorem closedDrift_def (S : PortHamiltonianStructure n m) (x : Fin n → ℝ) :
    S.closedDrift x = (S.J x - S.R x) *ᵥ Dynamics.grad S.H x := rfl
/-- Continuity of `closedDrift`. -/
theorem continuous_closedDrift (S : PortHamiltonianStructure n m) : Continuous S.closedDrift :=
  continuous_matrix_mulVec (S.continuous_J.sub S.continuous_R) S.continuous_grad_H

/-- Controlled port-Hamiltonian drift $f(x, u) = (J(x) - R(x)) \nabla H(x) + B(x) u$. -/
@[expose] noncomputable def portDrift (S : PortHamiltonianStructure n m) (x : Fin n → ℝ)
    (u : Fin m → ℝ) : Fin n → ℝ := S.closedDrift x + S.B x *ᵥ u
/-- Definitional unfolding of `portDrift`. -/
theorem portDrift_def (S : PortHamiltonianStructure n m) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    S.portDrift x u = S.closedDrift x + S.B x *ᵥ u := rfl
/-- At zero control input $u = 0$, `portDrift` reduces to `closedDrift`. -/
@[simp, grind =] theorem portDrift_zero_right (S : PortHamiltonianStructure n m) (x : Fin n → ℝ) :
    S.portDrift x 0 = S.closedDrift x := by simp [portDrift]
/-- Joint continuity of $(x, u) \mapsto f(x, u)$ on $\mathbb{R}^n \times \mathbb{R}^m$. -/
theorem continuous_portDrift (S : PortHamiltonianStructure n m) :
    Continuous (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ S.portDrift p.1 p.2) :=
  (S.continuous_closedDrift.comp continuous_fst).add
    (continuous_matrix_mulVec (S.continuous_B.comp continuous_fst) continuous_snd)

/-- Passive port output map $y(x) = B(x)^\top \nabla H(x)$. -/
@[expose] noncomputable def portOutput (S : PortHamiltonianStructure n m) (x : Fin n → ℝ) :
    Fin m → ℝ :=
  (S.B x)ᵀ *ᵥ Dynamics.grad S.H x
/-- Definitional unfolding of `portOutput`. -/
theorem portOutput_def (S : PortHamiltonianStructure n m) (x : Fin n → ℝ) :
    S.portOutput x = (S.B x)ᵀ *ᵥ Dynamics.grad S.H x := rfl
/-- Continuity of the passive port output map $x \mapsto B(x)^\top \nabla H(x)$. -/
theorem continuous_portOutput (S : PortHamiltonianStructure n m) : Continuous S.portOutput :=
  continuous_matrix_mulVec (continuous_matrix_transpose S.continuous_B) S.continuous_grad_H

/-- Exact instantaneous power-balance identity along any trajectory with velocity
`S.portDrift (xExt t) u`:
$\frac{\mathrm{d}}{\mathrm{d}t} H(x(t)) = y(x(t)) \cdot u - \nabla H(x(t))^\top R(x(t))
\nabla H(x(t))$. -/
theorem hasDerivAt_hamiltonian_along_port (S : PortHamiltonianStructure n m)
    {xExt : ℝ → (Fin n → ℝ)} {u : Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt xExt (S.portDrift (xExt t) u) t) :
    HasDerivAt (S.H ∘ xExt)
      (S.portOutput (xExt t) ⬝ᵥ u -
        Dynamics.grad S.H (xExt t) ⬝ᵥ (S.R (xExt t) *ᵥ Dynamics.grad S.H (xExt t))) t := by
  refine (hasDerivAt_comp_grad S.contDiff_H hx).congr_deriv ?_
  let g := Dynamics.grad S.H (xExt t)
  have hskew := Dynamics.dotProduct_mulVec_self_of_transpose_eq_neg (S.skew_J (xExt t)) g
  have hport : g ⬝ᵥ (S.B (xExt t) *ᵥ u) = S.portOutput (xExt t) ⬝ᵥ u := by
    rw [portOutput_def, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  change g ⬝ᵥ ((S.J (xExt t) - S.R (xExt t)) *ᵥ g + S.B (xExt t) *ᵥ u) =
    S.portOutput (xExt t) ⬝ᵥ u - g ⬝ᵥ (S.R (xExt t) *ᵥ g)
  rw [dotProduct_add, Matrix.sub_mulVec, dotProduct_sub, hskew, hport]; ring

/-- Instantaneous energy-dissipation identity along any trajectory of the closed dissipative
Hamiltonian system. -/
theorem hasDerivAt_hamiltonian_along_closed (S : PortHamiltonianStructure n m)
    {xExt : ℝ → (Fin n → ℝ)} {t : ℝ} (hx : HasDerivAt xExt (S.closedDrift (xExt t)) t) :
    HasDerivAt (S.H ∘ xExt)
      (-(Dynamics.grad S.H (xExt t) ⬝ᵥ (S.R (xExt t) *ᵥ Dynamics.grad S.H (xExt t)))) t := by
  have hx0 : HasDerivAt xExt (S.portDrift (xExt t) 0) t := by simpa using hx
  simpa using S.hasDerivAt_hamiltonian_along_port hx0

/-- Differential passivity inequality $\frac{\mathrm{d}}{\mathrm{d}t} H(x(t)) \le y(x(t)) \cdot u$
along any port-Hamiltonian trajectory. -/
theorem power_balance_le (S : PortHamiltonianStructure n m)
    {xExt : ℝ → (Fin n → ℝ)} {u : Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt xExt (S.portDrift (xExt t) u) t) :
    deriv (S.H ∘ xExt) t ≤ S.portOutput (xExt t) ⬝ᵥ u := by
  rw [(S.hasDerivAt_hamiltonian_along_port hx).deriv]
  have hdiss : 0 ≤
      Dynamics.grad S.H (xExt t) ⬝ᵥ (S.R (xExt t) *ᵥ Dynamics.grad S.H (xExt t)) := by
    simpa [star_trivial] using
      (S.posSemidef_R (xExt t)).dotProduct_mulVec_nonneg (Dynamics.grad S.H (xExt t))
  linarith

/-- Along any closed dissipative Hamiltonian trajectory ($u = 0$), $\frac{\mathrm{d}}{\mathrm{d}t}
H(x(t)) \le 0$. -/
theorem closed_dissipation_le_zero (S : PortHamiltonianStructure n m)
    {xExt : ℝ → (Fin n → ℝ)} {t : ℝ} (hx : HasDerivAt xExt (S.closedDrift (xExt t)) t) :
    deriv (S.H ∘ xExt) t ≤ 0 := by
  have hx0 : HasDerivAt xExt (S.portDrift (xExt t) 0) t := by simpa using hx
  simpa using S.power_balance_le hx0

/-- Extended skew-symmetric matrix field $\mathcal{J}(x, \zeta) = \begin{bmatrix} J(x) & B(x) \\
-B(x)^\top & 0 \end{bmatrix}$ on $\mathbb{R}^{n+m}$. -/
@[expose] def extJ (S : PortHamiltonianStructure n m) (ξ : Fin (n + m) → ℝ) :
    Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  blockMatrix (S.J (fstVec ξ)) (S.B (fstVec ξ)) (-(S.B (fstVec ξ))ᵀ) 0
/-- Definitional unfolding of `extJ`. -/
theorem extJ_def (S : PortHamiltonianStructure n m) (ξ : Fin (n + m) → ℝ) :
    S.extJ ξ = blockMatrix (S.J (fstVec ξ)) (S.B (fstVec ξ)) (-(S.B (fstVec ξ))ᵀ) 0 := rfl

/-- Extended positive-semidefinite matrix field $\mathcal{R}(x, \zeta) = \begin{bmatrix} R(x) & 0
\\ 0 & 0 \end{bmatrix}$ on $\mathbb{R}^{n+m}$. -/
@[expose] def extR (S : PortHamiltonianStructure n m) (ξ : Fin (n + m) → ℝ) :
    Matrix (Fin (n + m)) (Fin (n + m)) ℝ := blockMatrix (S.R (fstVec ξ)) 0 0 0
/-- Definitional unfolding of `extR`. -/
theorem extR_def (S : PortHamiltonianStructure n m) (ξ : Fin (n + m) → ℝ) :
    S.extR ξ = blockMatrix (S.R (fstVec ξ)) 0 0 0 := rfl

/-- Pointwise skew-symmetry $\mathcal{J}(\xi)^\top = -\mathcal{J}(\xi)$. -/
theorem skew_extJ (S : PortHamiltonianStructure n m) (ξ : Fin (n + m) → ℝ) :
    (S.extJ ξ)ᵀ = -S.extJ ξ := blockMatrix_skewSymmetric (S.skew_J (fstVec ξ)) (by simp)
/-- Pointwise positive semidefiniteness $\mathcal{R}(\xi) = \mathcal{R}(\xi)^\top \ge 0$. -/
theorem posSemidef_extR (S : PortHamiltonianStructure n m) (ξ : Fin (n + m) → ℝ) :
    (S.extR ξ).PosSemidef := blockMatrix_posSemidef_zero (S.posSemidef_R (fstVec ξ))
/-- Continuity of $\mathcal{J}$. -/
theorem continuous_extJ (S : PortHamiltonianStructure n m) : Continuous S.extJ :=
  continuous_blockMatrix (S.continuous_J.comp continuous_fstVec)
    (S.continuous_B.comp continuous_fstVec)
    (continuous_matrix_transpose (S.continuous_B.comp continuous_fstVec)).neg continuous_const
/-- Continuity of $\mathcal{R}$. -/
theorem continuous_extR (S : PortHamiltonianStructure n m) : Continuous S.extR :=
  continuous_blockMatrix (S.continuous_R.comp continuous_fstVec)
    continuous_const continuous_const continuous_const

/-- Direct-sum gradient decomposition $\nabla (H \oplus H_\alpha(t, \cdot))(\xi) =
(\nabla H(x), \nabla_z H_\alpha(t, \zeta))$. -/
theorem grad_directSum_auxPot (S : PortHamiltonianStructure n m) {τ : ContInterval}
    (P : TimeVaryingPortPotential m τ) (t : Set.Icc (0 : ℝ) τ.val) (ξ : Fin (n + m) → ℝ) :
    Dynamics.grad (fun η : Fin (n + m) → ℝ ↦ S.H (fstVec η) + P.toFun (t, sndVec η)) ξ =
      joinVec (Dynamics.grad S.H (fstVec ξ)) (P.spatialGrad t (sndVec ξ)) := by
  rw [P.spatialGrad_def]; exact grad_directSum S.differentiable_H (P.differentiable_space t) ξ

/-- Action of $(\mathcal{J}(\xi) - \mathcal{R}(\xi))$ on $(\nabla H(x), w)$. -/
theorem extJR_sub_mulVec_joinVec (S : PortHamiltonianStructure n m)
    (ξ : Fin (n + m) → ℝ) (w : Fin m → ℝ) :
    (S.extJ ξ - S.extR ξ) *ᵥ joinVec (Dynamics.grad S.H (fstVec ξ)) w =
      joinVec (S.portDrift (fstVec ξ) w) (-S.portOutput (fstVec ξ)) := by
  rw [extJ_def, extR_def, blockMatrix_sub, sub_zero, sub_zero, blockMatrix_mulVec]
  simp [portDrift_def, closedDrift_def, portOutput_def, Matrix.neg_mulVec]

/-! ### Closed behaviour $\mathfrak{B}_0$ and enclosing Hamiltonian sheaf $\mathfrak{B}$ -/

/-- Closed dissipative Hamiltonian behaviour sheaf $\mathfrak{B}_0$ of solutions $(x, \vartheta)$
to $\dot{x}(t) = (J(x(t)) - R(x(t))) \nabla H(x(t))$. -/
@[expose] noncomputable def closedHamiltonianSheaf (S : PortHamiltonianStructure n m) :
    ContIntervalSheaf :=
  odeBehaviourSheaf n (fun p ↦ S.closedDrift p.2)
    (by exact S.continuous_closedDrift.comp continuous_snd)
/-- Object sections of `closedHamiltonianSheaf` over $\tau$. -/
theorem closedHamiltonianSheaf_obj (S : PortHamiltonianStructure n m) (τ : ContInterval) :
    S.closedHamiltonianSheaf.presheaf.obj (op τ) =
      ODEBehaviourSection n (fun p ↦ S.closedDrift p.2) τ := rfl
/-- Restriction maps of `closedHamiltonianSheaf` act by `ODEBehaviourSection.shift`. -/
@[simp] theorem closedHamiltonianSheaf_map_apply (S : PortHamiltonianStructure n m)
    {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁)
    (p : ODEBehaviourSection n (fun q ↦ S.closedDrift q.2) τ₁) :
    S.closedHamiltonianSheaf.presheaf.map s.op p = p.shift s := rfl

/-- Passive output curve $t \mapsto B(x(t))^\top \nabla H(x(t))$ along a closed section. -/
@[expose] noncomputable def closedOutputCurve (S : PortHamiltonianStructure n m) {τ : ContInterval}
    (p : ODEBehaviourSection n (fun q ↦ S.closedDrift q.2) τ) : ContCurve m τ where
  toFun t := S.portOutput (p.curve t)
  continuous_toFun := by exact S.continuous_portOutput.comp p.isSol.continuous
/-- Evaluation of `closedOutputCurve`. -/
@[simp] theorem closedOutputCurve_apply (S : PortHamiltonianStructure n m) {τ : ContInterval}
    (p : ODEBehaviourSection n (fun q ↦ S.closedDrift q.2) τ) (t : Set.Icc (0 : ℝ) τ.val) :
    S.closedOutputCurve p t = S.portOutput (p.curve t) := rfl

/-- Block-coordinate characterization of the extended dissipative Hamiltonian ODE on $\xi = (x,
\zeta)$: `traj` solves the extended system if and only if $x$ solves $\dot{x} = (J(x) - R(x))
\nabla H(x) + B(x) \nabla_z H_\alpha(t, \zeta)$ and $\zeta$ solves $\dot{\zeta} = -B(x)^\top
\nabla H(x)$. -/
theorem isC1TimeVaryingODESol_enclosing_iff (S : PortHamiltonianStructure n m)
    {τ : ContInterval} (P : TimeVaryingPortPotential m τ)
    (traj : Set.Icc (0 : ℝ) τ.val → (Fin (n + m) → ℝ)) :
    IsC1TimeVaryingODESol (n + m) τ
      (fun p ↦ (S.extJ p.2 - S.extR p.2) *ᵥ
        joinVec (Dynamics.grad S.H (fstVec p.2)) (P.spatialGrad p.1 (sndVec p.2))) traj ↔
      IsC1TimeVaryingODESol n τ
        (fun p ↦ S.portDrift p.2 (P.spatialGrad p.1 (sndVec (traj p.1))))
        (fun t ↦ fstVec (traj t)) ∧
      IsC1TimeVaryingODESol m τ
        (fun p ↦ -S.portOutput (fstVec (traj p.1))) (fun t ↦ sndVec (traj t)) := by
  have htraj : traj = fun t ↦ joinVec (fstVec (traj t)) (sndVec (traj t)) :=
    funext fun t ↦ (joinVec_fstVec_sndVec (traj t)).symm
  conv_lhs => rw [htraj]
  rw [isC1TimeVaryingODESol_joinVec_iff]
  have hfst : (fun p : Set.Icc (0 : ℝ) τ.val × (Fin n → ℝ) ↦
      fstVec ((S.extJ (joinVec p.2 (sndVec (traj p.1))) -
          S.extR (joinVec p.2 (sndVec (traj p.1)))) *ᵥ
        joinVec (Dynamics.grad S.H (fstVec (joinVec p.2 (sndVec (traj p.1)))))
          (P.spatialGrad p.1 (sndVec (joinVec p.2 (sndVec (traj p.1))))))) =
      fun p ↦ S.portDrift p.2 (P.spatialGrad p.1 (sndVec (traj p.1))) := by
    funext p; rw [S.extJR_sub_mulVec_joinVec]; simp
  have hsnd : (fun p : Set.Icc (0 : ℝ) τ.val × (Fin m → ℝ) ↦
      sndVec ((S.extJ (joinVec (fstVec (traj p.1)) p.2) -
          S.extR (joinVec (fstVec (traj p.1)) p.2)) *ᵥ
        joinVec (Dynamics.grad S.H (fstVec (joinVec (fstVec (traj p.1)) p.2)))
          (P.spatialGrad p.1 (sndVec (joinVec (fstVec (traj p.1)) p.2))))) =
      fun p ↦ -S.portOutput (fstVec (traj p.1)) := by
    funext p; rw [S.extJR_sub_mulVec_joinVec]; simp
  rw [hfst, hsnd]

end PortHamiltonianStructure

/-- Gauge-normalized section $(\xi, \vartheta, H_\alpha)$ of the enclosing dissipative Hamiltonian
sheaf $\mathfrak{B}(\tau)$, with $\xi(t) = (x(t), \zeta(t))$, $\zeta(0) = 0$, and $H_\alpha \in
\mathcal{C}^{0,1}([0, \tau] \times \mathbb{R}^m, \mathbb{R})$. -/
@[ext]
structure EnclosingHamiltonianSection {n m : ℕ} (S : PortHamiltonianStructure n m)
    (τ : ContInterval) where
  /-- Extended state-and-port trajectory $\xi = (x, \zeta) : [0, \tau] \to \mathbb{R}^{n+m}$. -/
  traj : Set.Icc (0 : ℝ) τ.val → (Fin (n + m) → ℝ)
  /-- Time-reference shift parameter $\vartheta \in \mathbb{R}$. -/
  shiftTime : ℝ
  /-- Gauge-normalized auxiliary time-varying port potential $H_\alpha$. -/
  auxPot : TimeVaryingPortPotential m τ
  /-- Initial port-coordinate gauge normalization $\zeta(0) = 0$. -/
  port_zero_at_start : sndVec (traj ⟨0, le_refl 0, τ.nonneg⟩) = 0
  /-- Proof that `traj` solves the extended dissipative Hamiltonian ODE on $[0, \tau]$. -/
  isSol : IsC1TimeVaryingODESol (n + m) τ
    (fun p ↦ (S.extJ p.2 - S.extR p.2) *ᵥ
      joinVec (Dynamics.grad S.H (fstVec p.2)) (auxPot.spatialGrad p.1 (sndVec p.2))) traj

namespace EnclosingHamiltonianSection

variable {n m : ℕ} {S : PortHamiltonianStructure n m}

/-- Pointwise extensionality for `EnclosingHamiltonianSection`. -/
theorem ext_apply {τ : ContInterval} {p q : EnclosingHamiltonianSection S τ}
    (hξ : ∀ t : Set.Icc (0 : ℝ) τ.val, p.traj t = q.traj t)
    (hϑ : p.shiftTime = q.shiftTime) (hP : p.auxPot = q.auxPot) : p = q :=
  EnclosingHamiltonianSection.ext (funext hξ) hϑ hP

/-- Continuity of the extended trajectory $\xi$ on $[0, \tau]$. -/
theorem continuous_traj {τ : ContInterval} (p : EnclosingHamiltonianSection S τ) :
    Continuous p.traj := p.isSol.isC1CurveOn.continuous

/-- Bundled port-coordinate curve $t \mapsto \zeta(t)$ of an enclosing section. -/
@[expose] def portCurve {τ : ContInterval} (p : EnclosingHamiltonianSection S τ) :
    ContCurve m τ where
  toFun t := sndVec (p.traj t)
  continuous_toFun := by exact Continuous.sndVec p.continuous_traj

/-- Bundled input port curve $t \mapsto \nabla_z H_\alpha(t, \zeta(t))$ of an enclosing section. -/
@[expose] noncomputable def inputCurve {τ : ContInterval} (p : EnclosingHamiltonianSection S τ) :
    ContCurve m τ := p.auxPot.spatialGradCurve p.portCurve
/-- Evaluation of `inputCurve`. -/
@[simp] theorem inputCurve_apply {τ : ContInterval} (p : EnclosingHamiltonianSection S τ)
    (t : Set.Icc (0 : ℝ) τ.val) : p.inputCurve t = p.auxPot.spatialGrad t (sndVec (p.traj t)) :=
  rfl

/-- Bundled passive output curve $t \mapsto B(x(t))^\top \nabla H(x(t))$ of an enclosing section.
-/
@[expose] noncomputable def outputCurve {τ : ContInterval} (p : EnclosingHamiltonianSection S τ) :
    ContCurve m τ where
  toFun t := S.portOutput (fstVec (p.traj t))
  continuous_toFun := by exact S.continuous_portOutput.comp (Continuous.fstVec p.continuous_traj)
/-- Evaluation of `outputCurve`. -/
@[simp] theorem outputCurve_apply {τ : ContInterval} (p : EnclosingHamiltonianSection S τ)
    (t : Set.Icc (0 : ℝ) τ.val) : p.outputCurve t = S.portOutput (fstVec (p.traj t)) := rfl

/-- The state block $x = p_1 \circ \xi$ solves $\dot{x} = f(x, \nabla_z H_\alpha(t, \zeta))$. -/
theorem isSol_fstVec {τ : ContInterval} (p : EnclosingHamiltonianSection S τ) :
    IsC1TimeVaryingODESol n τ
      (fun q ↦ S.portDrift q.2 (p.auxPot.spatialGrad q.1 (sndVec (p.traj q.1))))
      (fun t ↦ fstVec (p.traj t)) :=
  ((S.isC1TimeVaryingODESol_enclosing_iff p.auxPot p.traj).mp p.isSol).1

/-- The port block $\zeta = p_2 \circ \xi$ solves $\dot{\zeta} = -B(x)^\top \nabla H(x)$. -/
theorem isSol_sndVec {τ : ContInterval} (p : EnclosingHamiltonianSection S τ) :
    IsC1TimeVaryingODESol m τ
      (fun q ↦ -S.portOutput (fstVec (p.traj q.1))) (fun t ↦ sndVec (p.traj t)) :=
  ((S.isC1TimeVaryingODESol_enclosing_iff p.auxPot p.traj).mp p.isSol).2

/-- Integral representation $\zeta(t) = -\int_0^t B(x(w))^\top \nabla H(x(w))\,\mathrm{d}w$. -/
theorem sndVec_traj_eq_neg_antiderivCurve {τ : ContInterval}
    (p : EnclosingHamiltonianSection S τ) (t : Set.Icc (0 : ℝ) τ.val) :
    sndVec (p.traj t) = -antiderivCurve p.outputCurve t := by
  have hsol : IsC1TimeVaryingODESol m τ (fun q ↦ (-p.outputCurve) q.1)
      (fun r ↦ sndVec (p.traj r)) := p.isSol_sndVec
  have hval := congr_fun
    (eq_antiderivCurve_of_isC1TimeVaryingODESol (-p.outputCurve) p.port_zero_at_start hsol) t
  rwa [antiderivCurve_neg] at hval

/-- On $[0, \tau]$ with $0 < \tau$, every $C^1$ extension $\xi_{\mathrm{ext}}$ of `p.traj` on
$(-\varepsilon, \tau + \varepsilon)$ satisfies
$-\mathrm{derivWithin}(p_2 \circ \xi_{\mathrm{ext}}, [0, \tau], t) = B(x(t))^\top \nabla H(x(t))$.
-/
theorem neg_derivWithin_sndVec_eq_portOutput {τ : ContInterval} (hτ : 0 < τ.val)
    (p : EnclosingHamiltonianSection S τ) {ε : ℝ} (hε : 0 < ε) {ξExt : ℝ → (Fin (n + m) → ℝ)}
    (hC1 : ContDiffOn ℝ 1 ξExt (Set.Ioo (-ε) (τ.val + ε)))
    (heq : ∀ s : Set.Icc (0 : ℝ) τ.val, ξExt s.1 = p.traj s) (t : Set.Icc (0 : ℝ) τ.val) :
    -derivWithin (sndVec ∘ ξExt) (Set.Icc 0 τ.val) t.1 = S.portOutput (fstVec (p.traj t)) := by
  obtain ⟨_, _, zExt, _, hzEq, hzDeriv⟩ := p.isSol_sndVec
  have hdiff : DifferentiableAt ℝ ξExt t.1 :=
    (hC1.contDiffAt
      (Ioo_mem_nhds (by linarith [t.2.1, hε]) (by linarith [t.2.2, hε]))).differentiableAt
      one_ne_zero
  have hd₁ : HasDerivAt (sndVec ∘ ξExt) (sndVec (deriv ξExt t.1)) t.1 :=
    HasDerivAt.sndVec hdiff.hasDerivAt
  have heq₁ : ∀ s : Set.Icc (0 : ℝ) τ.val, (sndVec ∘ ξExt) s.1 = sndVec (p.traj s) :=
    fun s ↦ congr_arg sndVec (heq s)
  have huniq := hasDerivWithinAt_Icc_unique_of_pos hτ heq₁ hzEq hd₁ (hzDeriv t)
  rw [huniq.2, huniq.1, neg_neg]

/-- Gauge-normalized restriction of an `EnclosingHamiltonianSection` along $s : \tau_0 \to \tau_1$,
subtracting $\zeta(s.\mathrm{offset})$ and applying `shiftGauge` to $H_\alpha$. -/
@[expose] noncomputable def shift {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁)
    (p : EnclosingHamiltonianSection S τ₁) : EnclosingHamiltonianSection S τ₀ :=
  let sOff : Set.Icc (0 : ℝ) τ₁.val :=
    ⟨s.offset, s.offset_nonneg, by linarith [s.offset_le, τ₀.nonneg]⟩
  let c : Fin m → ℝ := sndVec (p.traj sOff)
  { traj := fun t ↦ joinVec (fstVec (p.traj ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩))
      (sndVec (p.traj ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩) - c)
    shiftTime := p.shiftTime - s.offset
    auxPot := p.auxPot.shiftGauge s c
    port_zero_at_start := by
      rw [sndVec_joinVec]
      exact sub_eq_zero.mpr
        (congr_arg (fun u ↦ sndVec (p.traj u)) (Subtype.ext (zero_add s.offset)))
    isSol := by
      rw [S.isC1TimeVaryingODESol_enclosing_iff]
      refine ⟨?_, ?_⟩
      · have hF_eq : (fun q : Set.Icc (0 : ℝ) τ₀.val × (Fin n → ℝ) ↦
            S.portDrift q.2 ((p.auxPot.shiftGauge s c).spatialGrad q.1
              (sndVec (joinVec (fstVec (p.traj ⟨q.1.1 + s.offset, s.add_offset_mem_Icc q.1.2⟩))
                (sndVec (p.traj ⟨q.1.1 + s.offset, s.add_offset_mem_Icc q.1.2⟩) - c))))) =
            fun q ↦ S.portDrift q.2
              (p.auxPot.spatialGrad ⟨q.1.1 + s.offset, s.add_offset_mem_Icc q.1.2⟩
                (sndVec (p.traj ⟨q.1.1 + s.offset, s.add_offset_mem_Icc q.1.2⟩))) := by
          funext q; simp [TimeVaryingPortPotential.shiftGauge_spatialGrad, sub_add_cancel]
        have hx_eq : (fun t : Set.Icc (0 : ℝ) τ₀.val ↦
            fstVec (joinVec (fstVec (p.traj ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩))
              (sndVec (p.traj ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩) - c))) =
            fun t ↦ fstVec (p.traj ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩) := by
          funext t; simp
        rw [hF_eq, hx_eq]; exact p.isSol_fstVec.shift s
      · obtain ⟨ε, hε, zExt, hC1, heq, hderiv⟩ := p.isSol_sndVec.shift s
        refine ⟨ε, hε, fun r ↦ zExt r - c, hC1.sub contDiffOn_const,
          fun t ↦ by simp [heq t], fun t ↦ by simpa using (hderiv t).sub_const c⟩ }

/-- Trajectory component of `EnclosingHamiltonianSection.shift`. -/
@[simp] theorem shift_traj {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁)
    (p : EnclosingHamiltonianSection S τ₁) (t : Set.Icc (0 : ℝ) τ₀.val) :
    (p.shift s).traj t =
      joinVec (fstVec (p.traj ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩))
        (sndVec (p.traj ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩) -
          sndVec (p.traj ⟨s.offset, s.offset_nonneg, by linarith [s.offset_le, τ₀.nonneg]⟩)) := rfl
/-- Time-shift component of `EnclosingHamiltonianSection.shift`. -/
@[simp] theorem shift_shiftTime {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁)
    (p : EnclosingHamiltonianSection S τ₁) : (p.shift s).shiftTime = p.shiftTime - s.offset := rfl
/-- Auxiliary-potential component of `EnclosingHamiltonianSection.shift`. -/
@[simp] theorem shift_auxPot {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁)
    (p : EnclosingHamiltonianSection S τ₁) :
    (p.shift s).auxPot = p.auxPot.shiftGauge s
      (sndVec (p.traj ⟨s.offset, s.offset_nonneg, by linarith [s.offset_le, τ₀.nonneg]⟩)) := rfl

/-- Shifting an `EnclosingHamiltonianSection` along the identity morphism leaves it unchanged. -/
@[simp] theorem shift_id {τ : ContInterval} (p : EnclosingHamiltonianSection S τ) :
    p.shift (𝟙 τ) = p := by
  have hc0 : sndVec (p.traj ⟨(𝟙 τ : τ ⟶ τ).offset, (𝟙 τ : τ ⟶ τ).offset_nonneg,
      by linarith [(𝟙 τ : τ ⟶ τ).offset_le, τ.nonneg]⟩) = 0 :=
    (congr_arg (fun u ↦ sndVec (p.traj u)) (Subtype.ext rfl)).trans p.port_zero_at_start
  refine ext_apply (fun t ↦ ?_) (sub_zero p.shiftTime)
    (by rw [shift_auxPot, hc0, TimeVaryingPortPotential.shiftGauge_id])
  have ht : p.traj ⟨t.1 + (𝟙 τ : τ ⟶ τ).offset, (𝟙 τ : τ ⟶ τ).add_offset_mem_Icc t.2⟩ = p.traj t :=
    congr_arg p.traj (Subtype.ext (add_zero t.1))
  rw [shift_traj, hc0, sub_zero, ht, joinVec_fstVec_sndVec]

/-- Shifting an `EnclosingHamiltonianSection` along a composite morphism acts contravariantly. -/
@[simp] theorem shift_comp {τ₂ τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁) (r : τ₁ ⟶ τ₂)
    (p : EnclosingHamiltonianSection S τ₂) : p.shift (s ≫ r) = (p.shift r).shift s := by
  have hsr : p.traj ⟨s.offset + r.offset, r.add_offset_mem_Icc
      ⟨s.offset_nonneg, by linarith [s.offset_le, τ₀.nonneg]⟩⟩ =
      p.traj ⟨(s ≫ r).offset, (s ≫ r).offset_nonneg,
        by linarith [(s ≫ r).offset_le, τ₀.nonneg]⟩ := congr_arg p.traj (Subtype.ext rfl)
  refine ext_apply (fun t ↦ ?_)
    (by change p.shiftTime - (s.offset + r.offset) = p.shiftTime - r.offset - s.offset; ring) ?_
  · have ht : p.traj ⟨(t.1 + s.offset) + r.offset,
        r.add_offset_mem_Icc (s.add_offset_mem_Icc t.2)⟩ =
        p.traj ⟨t.1 + (s ≫ r).offset, (s ≫ r).add_offset_mem_Icc t.2⟩ :=
      congr_arg p.traj (Subtype.ext (add_assoc t.1 s.offset r.offset))
    simp only [shift_traj, fstVec_joinVec, sndVec_joinVec]; rw [ht, hsr]; congr 1; abel
  · rw [shift_auxPot, shift_auxPot, shift_auxPot, shift_traj, sndVec_joinVec, hsr,
      TimeVaryingPortPotential.shiftGauge_comp, sub_add_cancel]

private theorem shift_leftHom_traj {t τ : ContInterval} (h : τ.val ≤ t.val)
    (p : EnclosingHamiltonianSection S t) (s : Set.Icc (0 : ℝ) τ.val) :
    (p.shift (leftHom τ t h)).traj s = p.traj ⟨s.1, s.2.1, s.2.2.trans h⟩ := by
  have hc0 : sndVec (p.traj ⟨(leftHom τ t h).offset, (leftHom τ t h).offset_nonneg,
      by linarith [(leftHom τ t h).offset_le, τ.nonneg]⟩) = 0 :=
    (congr_arg (fun u ↦ sndVec (p.traj u)) (Subtype.ext rfl)).trans p.port_zero_at_start
  have hs : p.traj ⟨s.1 + (leftHom τ t h).offset, (leftHom τ t h).add_offset_mem_Icc s.2⟩ =
      p.traj ⟨s.1, s.2.1, s.2.2.trans h⟩ := congr_arg p.traj (Subtype.ext (add_zero s.1))
  rw [shift_traj, hc0, sub_zero, hs, joinVec_fstVec_sndVec]

private theorem shift_leftHom_auxPot {t τ : ContInterval} (h : τ.val ≤ t.val)
    (p : EnclosingHamiltonianSection S t) :
    (p.shift (leftHom τ t h)).auxPot = p.auxPot.shiftGauge (leftHom τ t h) 0 := by
  have hc0 : sndVec (p.traj ⟨(leftHom τ t h).offset, (leftHom τ t h).offset_nonneg,
      by linarith [(leftHom τ t h).offset_le, τ.nonneg]⟩) = 0 :=
    (congr_arg (fun u ↦ sndVec (p.traj u)) (Subtype.ext rfl)).trans p.port_zero_at_start
  rw [shift_auxPot, hc0]

private theorem shift_rightHom_traj {t τ : ContInterval} (h : τ.val ≤ t.val)
    (p : EnclosingHamiltonianSection S t) (s : Set.Icc (0 : ℝ) (subInterval t τ h).val) :
    (p.shift (rightHom τ t h)).traj s =
      joinVec (fstVec (p.traj ⟨s.1 + τ.val, (rightHom τ t h).add_offset_mem_Icc s.2⟩))
        (sndVec (p.traj ⟨s.1 + τ.val, (rightHom τ t h).add_offset_mem_Icc s.2⟩) -
          sndVec (p.traj ⟨τ.val, τ.nonneg, h⟩)) := by
  have hc := congr_arg (fun u ↦ sndVec (p.traj u))
    (Subtype.ext (rfl : (rightHom τ t h).offset = τ.val) :
      (⟨(rightHom τ t h).offset, (rightHom τ t h).offset_nonneg,
        by linarith [(rightHom τ t h).offset_le, (subInterval t τ h).nonneg]⟩ :
          Set.Icc (0 : ℝ) t.val) = ⟨τ.val, τ.nonneg, h⟩)
  have hs : p.traj ⟨s.1 + (rightHom τ t h).offset, (rightHom τ t h).add_offset_mem_Icc s.2⟩ =
      p.traj ⟨s.1 + τ.val, (rightHom τ t h).add_offset_mem_Icc s.2⟩ :=
    congr_arg p.traj (Subtype.ext rfl)
  rw [shift_traj, hc, hs]

private theorem shift_rightHom_auxPot {t τ : ContInterval} (h : τ.val ≤ t.val)
    (p : EnclosingHamiltonianSection S t) :
    (p.shift (rightHom τ t h)).auxPot =
      p.auxPot.shiftGauge (rightHom τ t h) (sndVec (p.traj ⟨τ.val, τ.nonneg, h⟩)) := by
  have hc := congr_arg (fun u ↦ sndVec (p.traj u))
    (Subtype.ext (rfl : (rightHom τ t h).offset = τ.val) :
      (⟨(rightHom τ t h).offset, (rightHom τ t h).offset_nonneg,
        by linarith [(rightHom τ t h).offset_le, (subInterval t τ h).nonneg]⟩ :
          Set.Icc (0 : ℝ) t.val) = ⟨τ.val, τ.nonneg, h⟩)
  rw [shift_auxPot, hc]

private theorem shift_startPtHom_auxPot {τ : ContInterval} (p : EnclosingHamiltonianSection S τ) :
    (p.shift (startPtHom τ)).auxPot = p.auxPot.shiftGauge (startPtHom τ) 0 := by
  have hc0 : sndVec (p.traj ⟨(startPtHom τ).offset, (startPtHom τ).offset_nonneg,
      by linarith [(startPtHom τ).offset_le, zeroInterval.nonneg]⟩) = 0 :=
    (congr_arg (fun u ↦ sndVec (p.traj u)) (Subtype.ext rfl)).trans p.port_zero_at_start
  rw [shift_auxPot, hc0]

private theorem shift_endPtHom_auxPot {τ : ContInterval} (p : EnclosingHamiltonianSection S τ) :
    (p.shift (endPtHom τ)).auxPot =
      p.auxPot.shiftGauge (endPtHom τ) (sndVec (p.traj ⟨τ.val, τ.nonneg, le_refl τ.val⟩)) := by
  have hc := congr_arg (fun u ↦ sndVec (p.traj u))
    (Subtype.ext (rfl : (endPtHom τ).offset = τ.val) :
      (⟨(endPtHom τ).offset, (endPtHom τ).offset_nonneg,
        by linarith [(endPtHom τ).offset_le, zeroInterval.nonneg]⟩ :
          Set.Icc (0 : ℝ) τ.val) = ⟨τ.val, τ.nonneg, le_refl τ.val⟩)
  rw [shift_auxPot, hc]

end EnclosingHamiltonianSection

namespace PortHamiltonianStructure

variable {n m : ℕ}

/-- Continuous interval sheaf $\mathfrak{B}$ of gauge-normalized extended dissipative Hamiltonian
trajectories $(\xi, \vartheta, H_\alpha)$ with time-varying port potentials. -/
@[expose] noncomputable def enclosingHamiltonianSheaf (S : PortHamiltonianStructure n m) :
    ContIntervalSheaf where
  presheaf :=
    { obj := fun A ↦ EnclosingHamiltonianSection S A.unop
      map := fun s ↦ TypeCat.ofHom (EnclosingHamiltonianSection.shift s.unop)
      map_id := by intro _; apply TypeCat.homEquiv.injective; funext p; exact p.shift_id
      map_comp := by
        intro _ _ _ s₁ s₂; apply TypeCat.homEquiv.injective; funext p
        exact p.shift_comp s₂.unop s₁.unop }
  isSheaf :=
    { locality := fun t τ h p q hleft hright ↦ by
        change p.shift (leftHom τ t h) = q.shift (leftHom τ t h) at hleft
        change p.shift (rightHom τ t h) = q.shift (rightHom τ t h) at hright
        have hϑ : p.shiftTime = q.shiftTime := by
          simpa using congr_arg EnclosingHamiltonianSection.shiftTime hleft
        have htraj_τ : p.traj ⟨τ.val, τ.nonneg, h⟩ = q.traj ⟨τ.val, τ.nonneg, h⟩ := by
          have hv := congr_arg
            (fun r : EnclosingHamiltonianSection S τ ↦ r.traj ⟨τ.val, τ.nonneg, le_refl τ.val⟩)
            hleft
          rwa [p.shift_leftHom_traj h, q.shift_leftHom_traj h] at hv
        let c : Fin m → ℝ := sndVec (p.traj ⟨τ.val, τ.nonneg, h⟩)
        have hc_q : sndVec (q.traj ⟨τ.val, τ.nonneg, h⟩) = c := congr_arg sndVec htraj_τ.symm
        have hP_left : p.auxPot.shiftGauge (leftHom τ t h) 0 =
            q.auxPot.shiftGauge (leftHom τ t h) 0 := by
          have hv := congr_arg EnclosingHamiltonianSection.auxPot hleft
          rwa [p.shift_leftHom_auxPot h, q.shift_leftHom_auxPot h] at hv
        have hP_right : p.auxPot.shiftGauge (rightHom τ t h) c =
            q.auxPot.shiftGauge (rightHom τ t h) c := by
          have hv := congr_arg EnclosingHamiltonianSection.auxPot hright
          rwa [p.shift_rightHom_auxPot h, q.shift_rightHom_auxPot h, hc_q] at hv
        refine EnclosingHamiltonianSection.ext_apply (fun s ↦ ?_) hϑ
          (TimeVaryingPortPotential.eq_of_shiftGauge_left_right h c hP_left hP_right)
        rcases le_total s.1 τ.val with hs | hs
        · have hv := congr_arg
            (fun r : EnclosingHamiltonianSection S τ ↦ r.traj ⟨s.1, s.2.1, hs⟩) hleft
          rwa [p.shift_leftHom_traj h, q.shift_leftHom_traj h] at hv
        · let sR : Set.Icc (0 : ℝ) (subInterval t τ h).val :=
            ⟨s.1 - τ.val, sub_nonneg.mpr hs, by simp [subInterval_val, s.2.2]⟩
          have hv := congr_arg (fun r : EnclosingHamiltonianSection S _ ↦ r.traj sR) hright
          rw [p.shift_rightHom_traj h, q.shift_rightHom_traj h, hc_q, joinVec_inj] at hv
          have hpt_p : p.traj ⟨sR.1 + τ.val, (rightHom τ t h).add_offset_mem_Icc sR.2⟩ =
              p.traj s := congr_arg p.traj (Subtype.ext (sub_add_cancel s.1 τ.val))
          have hpt_q : q.traj ⟨sR.1 + τ.val, (rightHom τ t h).add_offset_mem_Icc sR.2⟩ =
              q.traj s := congr_arg q.traj (Subtype.ext (sub_add_cancel s.1 τ.val))
          rw [hpt_p, hpt_q] at hv
          rw [← joinVec_fstVec_sndVec (p.traj s), ← joinVec_fstVec_sndVec (q.traj s),
            hv.1, sub_left_inj.mp hv.2]
      gluing := fun t τ h p₁ p₂ hcompat ↦ by
        let τR := subInterval t τ h
        change p₂.shift (startPtHom τR) = p₁.shift (endPtHom τ) at hcompat
        change ∃ p₀ : EnclosingHamiltonianSection S t,
          p₀.shift (leftHom τ t h) = p₁ ∧ p₀.shift (rightHom τ t h) = p₂
        let sτ : Set.Icc (0 : ℝ) τ.val := ⟨τ.val, τ.nonneg, le_refl τ.val⟩
        let s0R : Set.Icc (0 : ℝ) τR.val := ⟨0, le_refl 0, τR.nonneg⟩
        let c : Fin m → ℝ := sndVec (p₁.traj sτ)
        have hϑ : p₂.shiftTime = p₁.shiftTime - τ.val := by
          simpa using congr_arg EnclosingHamiltonianSection.shiftTime hcompat
        have hP_compat : p₂.auxPot.shiftGauge (startPtHom τR) 0 =
            p₁.auxPot.shiftGauge (endPtHom τ) c := by
          have hv := congr_arg EnclosingHamiltonianSection.auxPot hcompat
          rwa [p₂.shift_startPtHom_auxPot, p₁.shift_endPtHom_auxPot] at hv
        obtain ⟨P₀, hP_left, hP_right⟩ :=
          TimeVaryingPortPotential.exists_glued h c p₁.auxPot p₂.auxPot hP_compat
        have hfst_match : fstVec (p₂.traj s0R) = fstVec (p₁.traj sτ) := by
          have hv := congr_arg (fun r : EnclosingHamiltonianSection S zeroInterval ↦
            fstVec (r.traj ⟨0, le_refl 0, le_refl 0⟩)) hcompat
          simp only [EnclosingHamiltonianSection.shift_traj, fstVec_joinVec] at hv
          have hL : p₂.traj ⟨0 + (startPtHom τR).offset,
              (startPtHom τR).add_offset_mem_Icc ⟨le_refl 0, le_refl 0⟩⟩ = p₂.traj s0R :=
            congr_arg p₂.traj (Subtype.ext (add_zero 0))
          have hR : p₁.traj ⟨0 + (endPtHom τ).offset,
              (endPtHom τ).add_offset_mem_Icc ⟨le_refl 0, le_refl 0⟩⟩ = p₁.traj sτ :=
            congr_arg p₁.traj (Subtype.ext (zero_add τ.val))
          rwa [hL, hR] at hv
        let F : Set.Icc (0 : ℝ) t.val × (Fin (n + m) → ℝ) → (Fin (n + m) → ℝ) := fun q ↦
          (S.extJ q.2 - S.extR q.2) *ᵥ
            joinVec (Dynamics.grad S.H (fstVec q.2)) (P₀.spatialGrad q.1 (sndVec q.2))
        have hF_cont : Continuous F :=
          continuous_matrix_mulVec ((S.continuous_extJ.sub S.continuous_extR).comp continuous_snd)
            (Continuous.joinVec (S.continuous_grad_H.comp (continuous_fstVec.comp continuous_snd))
              (P₀.continuous_spatialGrad.comp
                (continuous_fst.prodMk (continuous_sndVec.comp continuous_snd))))
        have hx₁ : IsC1TimeVaryingODESol (n + m) τ
            (fun q ↦ F (⟨q.1.1, q.1.2.1, q.1.2.2.trans h⟩, q.2)) p₁.traj := by
          have heqF₁ : (fun q : Set.Icc (0 : ℝ) τ.val × (Fin (n + m) → ℝ) ↦
              F (⟨q.1.1, q.1.2.1, q.1.2.2.trans h⟩, q.2)) =
              fun q ↦ (S.extJ q.2 - S.extR q.2) *ᵥ
                joinVec (Dynamics.grad S.H (fstVec q.2))
                  (p₁.auxPot.spatialGrad q.1 (sndVec q.2)) := funext fun q ↦ by
            have hgrad : P₀.spatialGrad ⟨q.1.1, q.1.2.1, q.1.2.2.trans h⟩ (sndVec q.2) =
                p₁.auxPot.spatialGrad q.1 (sndVec q.2) := by
              rw [← hP_left, TimeVaryingPortPotential.shiftGauge_spatialGrad]
              simp [leftHom_offset, add_zero]
            dsimp [F]; rw [hgrad]
          rw [heqF₁]; exact p₁.isSol
        let ξ₂_c : Set.Icc (0 : ℝ) τR.val → (Fin (n + m) → ℝ) := fun r ↦ p₂.traj r + joinVec 0 c
        have hx₂ : IsC1TimeVaryingODESol (n + m) τR
            (fun q ↦ F (⟨q.1.1 + τ.val, (rightHom τ t h).add_offset_mem_Icc q.1.2⟩, q.2))
            ξ₂_c := by
          obtain ⟨ε, hε, yExt, hC1, heq, hderiv⟩ := p₂.isSol
          refine ⟨ε, hε, fun r ↦ yExt r + joinVec 0 c, hC1.add contDiffOn_const,
            fun r ↦ by simp [ξ₂_c, heq r], fun r ↦ ?_⟩
          have hd : HasDerivAt (fun w ↦ yExt w + joinVec 0 c)
              ((S.extJ (p₂.traj r) - S.extR (p₂.traj r)) *ᵥ
                joinVec (Dynamics.grad S.H (fstVec (p₂.traj r)))
                  (p₂.auxPot.spatialGrad r (sndVec (p₂.traj r)))) r.1 := by
            simpa using (hderiv r).add_const (joinVec (0 : Fin n → ℝ) c)
          have hJ_eq : S.extJ (ξ₂_c r) = S.extJ (p₂.traj r) := by simp [extJ_def, ξ₂_c]
          have hR_eq : S.extR (ξ₂_c r) = S.extR (p₂.traj r) := by simp [extR_def, ξ₂_c]
          have hgrad : P₀.spatialGrad
              ⟨r.1 + τ.val, (rightHom τ t h).add_offset_mem_Icc r.2⟩ (sndVec (ξ₂_c r)) =
              p₂.auxPot.spatialGrad r (sndVec (p₂.traj r)) := by
            rw [← hP_right, TimeVaryingPortPotential.shiftGauge_spatialGrad]
            simp [ξ₂_c, rightHom_offset]
          dsimp [F]; rw [hJ_eq, hR_eq, hgrad]; simpa [ξ₂_c] using hd
        have hmatch_ξ : ξ₂_c s0R = p₁.traj sτ := by
          rw [← joinVec_fstVec_sndVec (ξ₂_c s0R), ← joinVec_fstVec_sndVec (p₁.traj sτ)]
          simp [ξ₂_c, s0R, p₂.port_zero_at_start, hfst_match, c]
        obtain ⟨ξ₀, hξ₀_sol, hξ_left, hξ_right⟩ :=
          gluing_c1_ode_with_target t τ h F hF_cont p₁.traj ξ₂_c hx₁ hx₂ hmatch_ξ
        have hξ₀_zero : sndVec (ξ₀ ⟨0, le_refl 0, t.nonneg⟩) = 0 := by
          have h0 := hξ_left ⟨0, le_refl 0, τ.nonneg⟩
          have hpt : ξ₀ ⟨0 + (leftHom τ t h).offset,
              (leftHom τ t h).add_offset_mem_Icc ⟨le_refl 0, τ.nonneg⟩⟩ =
              ξ₀ ⟨0, le_refl 0, t.nonneg⟩ := congr_arg ξ₀ (Subtype.ext (add_zero 0))
          rw [hpt] at h0; rw [h0, p₁.port_zero_at_start]
        have hξ₀_τ : sndVec (ξ₀ ⟨τ.val, τ.nonneg, h⟩) = c := by
          have hτ_eq := hξ_left sτ
          have hpt : ξ₀ ⟨sτ.1 + (leftHom τ t h).offset,
              (leftHom τ t h).add_offset_mem_Icc sτ.2⟩ = ξ₀ ⟨τ.val, τ.nonneg, h⟩ :=
            congr_arg ξ₀ (Subtype.ext (add_zero τ.val))
          rw [hpt] at hτ_eq; exact congr_arg sndVec hτ_eq
        let p₀ : EnclosingHamiltonianSection S t := ⟨ξ₀, p₁.shiftTime, P₀, hξ₀_zero, hξ₀_sol⟩
        refine ⟨p₀, EnclosingHamiltonianSection.ext_apply (fun s ↦ ?_) (sub_zero p₁.shiftTime)
            (by rw [p₀.shift_leftHom_auxPot h]; exact hP_left),
          EnclosingHamiltonianSection.ext_apply (fun s ↦ ?_) hϑ.symm ?_⟩
        · rw [p₀.shift_leftHom_traj h]
          exact (congr_arg ξ₀ (Subtype.ext (add_zero s.1).symm)).trans (hξ_left s)
        · rw [p₀.shift_rightHom_traj h]
          change joinVec (fstVec (ξ₀ _)) (sndVec (ξ₀ _) - sndVec (ξ₀ ⟨τ.val, τ.nonneg, h⟩)) =
            p₂.traj s
          have hpt : ξ₀ ⟨s.1 + τ.val, (rightHom τ t h).add_offset_mem_Icc s.2⟩ = ξ₂_c s :=
            hξ_right s
          rw [hpt, hξ₀_τ]; simp [ξ₂_c]
        · rw [p₀.shift_rightHom_auxPot h]
          change P₀.shiftGauge (rightHom τ t h) (sndVec (ξ₀ ⟨τ.val, τ.nonneg, h⟩)) = p₂.auxPot
          rw [hξ₀_τ]; exact hP_right }
/-- Object sections of `enclosingHamiltonianSheaf` over $\tau$. -/
theorem enclosingHamiltonianSheaf_obj (S : PortHamiltonianStructure n m) (τ : ContInterval) :
    S.enclosingHamiltonianSheaf.presheaf.obj (op τ) = EnclosingHamiltonianSection S τ := rfl
/-- Restriction maps of `enclosingHamiltonianSheaf` act by `EnclosingHamiltonianSection.shift`. -/
@[simp] theorem enclosingHamiltonianSheaf_map_apply (S : PortHamiltonianStructure n m)
    {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁) (p : EnclosingHamiltonianSection S τ₁) :
    S.enclosingHamiltonianSheaf.presheaf.map s.op p = p.shift s := rfl

/-! ### Interface machine, port-Hamiltonian machine, embeddings, and main theorem -/

/-- Enclosing dissipative Hamiltonian continuous machine
$(\mathfrak{B}, \mathfrak{E}, \mathfrak{A}, \xi)$ over $\mathbf{Int}$, with input projection
$\varphi_{\mathfrak{A}}(\xi, \vartheta, H_\alpha)(t) = \nabla_z H_\alpha(t, \zeta(t))$ and output
projection $\varphi_{\mathfrak{E}}(\xi, \vartheta, H_\alpha)(t) = B(x(t))^\top \nabla H(x(t))$. -/
@[expose] noncomputable def enclosingHamiltonianMachine (S : PortHamiltonianStructure n m) :
    ContMachine :=
  ContMachine.ofProjections S.enclosingHamiltonianSheaf (contCurveSheaf m) (contCurveSheaf m)
    { natTrans :=
        { app := fun _ ↦ TypeCat.ofHom EnclosingHamiltonianSection.inputCurve
          naturality := fun {X _} r ↦ by
            ext (p : EnclosingHamiltonianSection S X.unop)
            change (p.shift r.unop).inputCurve = p.inputCurve.shift r.unop
            exact ContCurve.ext_apply fun _ ↦ by
              simp [TimeVaryingPortPotential.shiftGauge_spatialGrad, sub_add_cancel] } }
    { natTrans :=
        { app := fun _ ↦ TypeCat.ofHom EnclosingHamiltonianSection.outputCurve
          naturality := fun {X _} r ↦ by
            ext (p : EnclosingHamiltonianSection S X.unop)
            change (p.shift r.unop).outputCurve = p.outputCurve.shift r.unop
            exact ContCurve.ext_apply fun _ ↦ by simp } }
/-- Input projection of `enclosingHamiltonianMachine` evaluated on a section. -/
@[simp] theorem enclosingHamiltonianMachine_φA_app (S : PortHamiltonianStructure n m)
    (τ : ContInterval) (p : EnclosingHamiltonianSection S τ) :
    S.enclosingHamiltonianMachine.φA.app (op τ) p = p.inputCurve := rfl
/-- Output projection of `enclosingHamiltonianMachine` evaluated on a section. -/
@[simp] theorem enclosingHamiltonianMachine_φE_app (S : PortHamiltonianStructure n m)
    (τ : ContInterval) (p : EnclosingHamiltonianSection S τ) :
    S.enclosingHamiltonianMachine.φE.app (op τ) p = p.outputCurve := rfl

/-- Section-level integral embedding sending $(x, \vartheta) \in \mathfrak{B}_0(\tau)$ to
$((x, -\int_0^\cdot B(x(w))^\top \nabla H(x(w))\,\mathrm{d}w), \vartheta, 0) \in
\mathfrak{B}(\tau)$. -/
noncomputable def closedToEnclosingSection (S : PortHamiltonianStructure n m) {τ : ContInterval}
    (p : ODEBehaviourSection n (fun q ↦ S.closedDrift q.2) τ) :
    EnclosingHamiltonianSection S τ where
  traj t := joinVec (p.curve t) (-antiderivCurve (S.closedOutputCurve p) t)
  shiftTime := p.shiftTime
  auxPot := 0
  port_zero_at_start := by simp
  isSol := by
    rw [S.isC1TimeVaryingODESol_enclosing_iff]
    refine ⟨?_, by simpa using isC1TimeVaryingODESol_neg_antiderivCurve (S.closedOutputCurve p)⟩
    simpa using (isODESolCurve_iff_isC1TimeVaryingODESol n (fun q ↦ S.closedDrift q.2) τ
      p.curve p.shiftTime).mp p.isSol

/-- Closed-to-enclosing integral behaviour monomorphism $A : \mathfrak{B}_0 \hookrightarrow
\mathfrak{B}$. -/
@[expose] noncomputable def closedToEnclosingEmb (S : PortHamiltonianStructure n m) :
    S.closedHamiltonianSheaf ⟶ S.enclosingHamiltonianMachine.B where
  natTrans :=
    { app := fun _ ↦ TypeCat.ofHom S.closedToEnclosingSection
      naturality := fun {X _} r ↦ by
        ext (p : ODEBehaviourSection n (fun q ↦ S.closedDrift q.2) X.unop)
        change S.closedToEnclosingSection (p.shift r.unop) =
          (S.closedToEnclosingSection p).shift r.unop
        refine EnclosingHamiltonianSection.ext_apply (fun t ↦ ?_) rfl
          (by simp [closedToEnclosingSection])
        simp only [EnclosingHamiltonianSection.shift_traj, closedToEnclosingSection,
          fstVec_joinVec, sndVec_joinVec, ODEBehaviourSection.shift_curve]
        congr 1
        have hcurve : S.closedOutputCurve (p.shift r.unop) =
            (S.closedOutputCurve p).shift r.unop := ContCurve.ext_apply fun _ ↦ rfl
        rw [hcurve, ← neg_antiderivCurve_shift_eq] }
/-- Evaluation of `closedToEnclosingEmb` on a closed-system section. -/
@[simp] theorem closedToEnclosingEmb_app (S : PortHamiltonianStructure n m) (τ : ContInterval)
    (p : ODEBehaviourSection n (fun q ↦ S.closedDrift q.2) τ) :
    S.closedToEnclosingEmb.app (op τ) p = S.closedToEnclosingSection p := rfl
/-- The closed-to-enclosing integral sheaf morphism $A$ is a categorical monomorphism. -/
theorem mono_closedToEnclosingEmb (S : PortHamiltonianStructure n m) :
    CategoryTheory.Mono S.closedToEnclosingEmb := by
  rw [ContIntervalSheaf.mono_iff_injective]
  intro τ p₁ p₂ h
  change S.closedToEnclosingSection p₁ = S.closedToEnclosingSection p₂ at h
  refine ODEBehaviourSection.ext_apply (fun t ↦ ?_)
    (congr_arg EnclosingHamiltonianSection.shiftTime h)
  have ht := congr_arg (fun q : EnclosingHamiltonianSection S τ ↦ fstVec (q.traj t)) h
  simpa [closedToEnclosingSection] using ht
instance (S : PortHamiltonianStructure n m) : CategoryTheory.Mono S.closedToEnclosingEmb :=
  S.mono_closedToEnclosingEmb

/-- Passive output curve $t \mapsto B(x(t))^\top \nabla H(x(t))$ of a port-Hamiltonian ISO section.
-/
@[expose] noncomputable def portISOOutputCurve (S : PortHamiltonianStructure n m) {τ : ContInterval}
    (s : ISOBehaviourSection n m (fun p ↦ S.portDrift p.2.1 p.2.2) τ) : ContCurve m τ where
  toFun t := S.portOutput (s.state t)
  continuous_toFun := by exact S.continuous_portOutput.comp s.isSol.isC1CurveOn.continuous
/-- Evaluation of `portISOOutputCurve`. -/
@[simp] theorem portISOOutputCurve_apply (S : PortHamiltonianStructure n m) {τ : ContInterval}
    (s : ISOBehaviourSection n m (fun p ↦ S.portDrift p.2.1 p.2.2) τ)
    (t : Set.Icc (0 : ℝ) τ.val) : S.portISOOutputCurve s t = S.portOutput (s.state t) := rfl

/-- Continuous machine $(\widehat{\mathfrak{B}}, \widehat{\mathfrak{E}}, \widehat{\mathfrak{A}},
\psi)$ representing the port-Hamiltonian system on $\mathbb{R}^n$. -/
@[expose] noncomputable def portHamiltonianMachine (S : PortHamiltonianStructure n m) :
    ContMachine :=
  ContMachine.ofProjections
    (isoBehaviourSheaf n m (fun p ↦ S.portDrift p.2.1 p.2.2)
      (by exact S.continuous_portDrift.comp continuous_snd))
    (contCurveSheaf m) (contCurveSheaf m)
    { natTrans :=
        { app := fun _ ↦ TypeCat.ofHom fun s ↦ s.control, naturality := fun {_ _} _ ↦ rfl } }
    { natTrans :=
        { app := fun _ ↦ TypeCat.ofHom S.portISOOutputCurve
          naturality := fun {X _} _ ↦ by
            ext (s : ISOBehaviourSection n m (fun p ↦ S.portDrift p.2.1 p.2.2) X.unop)
            exact ContCurve.ext_apply fun _ ↦ rfl } }
/-- Input projection of `portHamiltonianMachine` evaluated on a section. -/
@[simp] theorem portHamiltonianMachine_φA_app (S : PortHamiltonianStructure n m) (τ : ContInterval)
    (s : ISOBehaviourSection n m (fun p ↦ S.portDrift p.2.1 p.2.2) τ) :
    S.portHamiltonianMachine.φA.app (op τ) s = s.control := rfl
/-- Output projection of `portHamiltonianMachine` evaluated on a section. -/
@[simp] theorem portHamiltonianMachine_φE_app (S : PortHamiltonianStructure n m) (τ : ContInterval)
    (s : ISOBehaviourSection n m (fun p ↦ S.portDrift p.2.1 p.2.2) τ) :
    S.portHamiltonianMachine.φE.app (op τ) s = S.portISOOutputCurve s := rfl

/-- Section-level port-to-enclosing integral map $\Xi_0(x, u, \vartheta)$. -/
noncomputable def portToEnclosingSection (S : PortHamiltonianStructure n m) {τ : ContInterval}
    (s : ISOBehaviourSection n m (fun p ↦ S.portDrift p.2.1 p.2.2) τ) :
    EnclosingHamiltonianSection S τ where
  traj t := joinVec (s.state t) (-antiderivCurve (S.portISOOutputCurve s) t)
  shiftTime := s.shiftTime
  auxPot := linearPortPotential s.control
  port_zero_at_start := by simp
  isSol := by
    rw [S.isC1TimeVaryingODESol_enclosing_iff]
    exact ⟨by simpa using s.isSol,
      by simpa using isC1TimeVaryingODESol_neg_antiderivCurve (S.portISOOutputCurve s)⟩

/-- Behaviour-sheaf monomorphism $\Xi_0 : \widehat{\mathfrak{B}} \hookrightarrow \mathfrak{B}$
embedding port-Hamiltonian trajectories via linear port potentials. -/
@[expose] noncomputable def portToEnclosingSheafEmb (S : PortHamiltonianStructure n m) :
    S.portHamiltonianMachine.B ⟶ S.enclosingHamiltonianSheaf where
  natTrans :=
    { app := fun _ ↦ TypeCat.ofHom S.portToEnclosingSection
      naturality := fun {X _} r ↦ by
        ext (s : ISOBehaviourSection n m (fun p ↦ S.portDrift p.2.1 p.2.2) X.unop)
        change S.portToEnclosingSection (s.shift r.unop) =
          (S.portToEnclosingSection s).shift r.unop
        refine EnclosingHamiltonianSection.ext_apply (fun t ↦ ?_) rfl
          (by simp [portToEnclosingSection])
        simp only [EnclosingHamiltonianSection.shift_traj, portToEnclosingSection,
          fstVec_joinVec, sndVec_joinVec, ISOBehaviourSection.shift_state]
        congr 1
        have hcurve : S.portISOOutputCurve (s.shift r.unop) =
            (S.portISOOutputCurve s).shift r.unop := ContCurve.ext_apply fun _ ↦ rfl
        rw [hcurve, ← neg_antiderivCurve_shift_eq] }
/-- Evaluation of `portToEnclosingSheafEmb` on a port-Hamiltonian section. -/
@[simp] theorem portToEnclosingSheafEmb_app (S : PortHamiltonianStructure n m) (τ : ContInterval)
    (s : ISOBehaviourSection n m (fun p ↦ S.portDrift p.2.1 p.2.2) τ) :
    S.portToEnclosingSheafEmb.app (op τ) s = S.portToEnclosingSection s := rfl
/-- The port-to-enclosing sheaf morphism $\Xi_0$ is a categorical monomorphism. -/
theorem mono_portToEnclosingSheafEmb (S : PortHamiltonianStructure n m) :
    CategoryTheory.Mono S.portToEnclosingSheafEmb := by
  rw [ContIntervalSheaf.mono_iff_injective]
  intro τ s₁ s₂ h
  change S.portToEnclosingSection s₁ = S.portToEnclosingSection s₂ at h
  refine ISOBehaviourSection.ext_apply (fun t ↦ ?_)
    (linearPortPotential_injective (congr_arg EnclosingHamiltonianSection.auxPot h))
    (congr_arg EnclosingHamiltonianSection.shiftTime h)
  have ht := congr_arg (fun q : EnclosingHamiltonianSection S τ ↦ fstVec (q.traj t)) h
  simpa [portToEnclosingSection] using ht
instance (S : PortHamiltonianStructure n m) : CategoryTheory.Mono S.portToEnclosingSheafEmb :=
  S.mono_portToEnclosingSheafEmb

/-- Direct machine morphism $\Xi : \widehat{\mathcal{M}} \hookrightarrow \mathcal{M}$ embedding
`portHamiltonianMachine` into `enclosingHamiltonianMachine`. -/
@[expose] noncomputable def portToEnclosingHom (S : PortHamiltonianStructure n m) :
    S.portHamiltonianMachine ⟶ S.enclosingHamiltonianMachine :=
  ContMachineHom.direct S.portToEnclosingSheafEmb (𝟙 (contCurveSheaf m)) (𝟙 (contCurveSheaf m))
    (by
      ext τ (s : ISOBehaviourSection n m (fun p ↦ S.portDrift p.2.1 p.2.2) τ)
      refine ContCurve.ext_apply fun t ↦ ?_
      change S.portOutput (fstVec ((S.portToEnclosingSection s).traj t)) = S.portOutput (s.state t)
      simp [portToEnclosingSection])
    (by
      ext τ (s : ISOBehaviourSection n m (fun p ↦ S.portDrift p.2.1 p.2.2) τ)
      refine ContCurve.ext_apply fun t ↦ ?_
      change (S.portToEnclosingSection s).auxPot.spatialGrad t
          (sndVec ((S.portToEnclosingSection s).traj t)) = s.control t
      simp [portToEnclosingSection])
/-- The port-to-enclosing machine morphism $\Xi$ is a categorical monomorphism in `ContMachine`. -/
theorem mono_portToEnclosingHom (S : PortHamiltonianStructure n m) :
    CategoryTheory.Mono S.portToEnclosingHom :=
  (ContMachine.mono_direct_iff _ _ _ _ _).mpr
    ⟨S.mono_portToEnclosingSheafEmb, mono_id_sheaf _, mono_id_sheaf _⟩
instance (S : PortHamiltonianStructure n m) : CategoryTheory.Mono S.portToEnclosingHom :=
  S.mono_portToEnclosingHom

/-- Zero-curve sheaf monomorphism $\underline{\mathrm{PUnit}} \hookrightarrow
\mathcal{C}(\cdot, \mathbb{R}^m)$ selecting the zero input curve on each interval. -/
def zeroCurveFromPUnitHom (m : ℕ) : constSheaf PUnit ⟶ contCurveSheaf m where
  natTrans :=
    { app := fun A ↦ TypeCat.ofHom fun _ ↦ (0 : ContCurve m A.unop)
      naturality := fun {_ _} r ↦ by ext _; exact (contCurve_zero_shift r.unop).symm }
/-- `zeroCurveFromPUnitHom m` is a categorical monomorphism of continuous interval sheaves. -/
theorem mono_zeroCurveFromPUnitHom (m : ℕ) : CategoryTheory.Mono (zeroCurveFromPUnitHom m) := by
  rw [ContIntervalSheaf.mono_iff_injective]
  intro _ (x₁ : PUnit) (x₂ : PUnit) _; exact Subsingleton.elim x₁ x₂
instance : CategoryTheory.Mono (zeroCurveFromPUnitHom m) := mono_zeroCurveFromPUnitHom m

/-- Passive output port morphism $\mathfrak{B}_0 \to \mathcal{C}(\cdot, \mathbb{R}^m)$ on the
closed dissipative Hamiltonian behaviour. -/
noncomputable def closedPortOutputHom (S : PortHamiltonianStructure n m) :
    S.closedHamiltonianSheaf ⟶ contCurveSheaf m where
  natTrans :=
    { app := fun _ ↦ TypeCat.ofHom S.closedOutputCurve
      naturality := fun {X _} _ ↦ by
        ext (p : ODEBehaviourSection n (fun q ↦ S.closedDrift q.2) X.unop)
        exact ContCurve.ext_apply fun _ ↦ rfl }

/-- Closed dissipative Hamiltonian machine $(\mathfrak{B}_0, \underline{\mathrm{PUnit}},
\mathcal{C}(\cdot, \mathbb{R}^m), \varphi_0)$ with singleton zero-input port and passive output. -/
@[expose] noncomputable def closedHamiltonianMachine (S : PortHamiltonianStructure n m) :
    ContMachine :=
  ContMachine.ofProjections S.closedHamiltonianSheaf (constSheaf PUnit) (contCurveSheaf m)
    S.closedPortOutputHom (constPUnitHom S.closedHamiltonianSheaf)

/-- Section-level zero-input inclusion sending $(x, \vartheta) \mapsto (x, 0, \vartheta)$. -/
def closedToPortSection (S : PortHamiltonianStructure n m) {τ : ContInterval}
    (p : ODEBehaviourSection n (fun q ↦ S.closedDrift q.2) τ) :
    ISOBehaviourSection n m (fun q ↦ S.portDrift q.2.1 q.2.2) τ where
  state := p.curve
  control := 0
  shiftTime := p.shiftTime
  isSol := by
    simpa using (isODESolCurve_iff_isC1TimeVaryingODESol n (fun q ↦ S.closedDrift q.2) τ
      p.curve p.shiftTime).mp p.isSol

/-- Behaviour-sheaf monomorphism $\mathfrak{B}_0 \hookrightarrow \widehat{\mathfrak{B}}$ sending
$(x, \vartheta) \mapsto (x, 0, \vartheta)$. -/
@[expose] noncomputable def closedToPortSheafEmb (S : PortHamiltonianStructure n m) :
    S.closedHamiltonianSheaf ⟶ S.portHamiltonianMachine.B where
  natTrans :=
    { app := fun _ ↦ TypeCat.ofHom S.closedToPortSection
      naturality := fun {X _} r ↦ by
        ext (p : ODEBehaviourSection n (fun q ↦ S.closedDrift q.2) X.unop)
        exact ISOBehaviourSection.ext_apply (fun _ ↦ rfl) (contCurve_zero_shift r.unop).symm rfl }
/-- Evaluation of `closedToPortSheafEmb` on a closed-system section. -/
@[simp] theorem closedToPortSheafEmb_app (S : PortHamiltonianStructure n m) (τ : ContInterval)
    (p : ODEBehaviourSection n (fun q ↦ S.closedDrift q.2) τ) :
    S.closedToPortSheafEmb.app (op τ) p = S.closedToPortSection p := rfl
/-- `closedToPortSheafEmb` is a categorical monomorphism. -/
theorem mono_closedToPortSheafEmb (S : PortHamiltonianStructure n m) :
    CategoryTheory.Mono S.closedToPortSheafEmb := by
  rw [ContIntervalSheaf.mono_iff_injective]
  intro _ _ _ h
  exact ODEBehaviourSection.ext_apply
    (fun t ↦ congr_fun (congr_arg ISOBehaviourSection.state h) t)
    (congr_arg ISOBehaviourSection.shiftTime h)
instance (S : PortHamiltonianStructure n m) : CategoryTheory.Mono S.closedToPortSheafEmb :=
  S.mono_closedToPortSheafEmb

/-- Swapped machine morphism $\Psi : \mathcal{M}_0 \hookrightarrow \widehat{\mathcal{M}}$ embedding
`closedHamiltonianMachine` into `portHamiltonianMachine` at zero control input. -/
@[expose] noncomputable def closedToPortHom (S : PortHamiltonianStructure n m) :
    S.closedHamiltonianMachine ⟶ S.portHamiltonianMachine :=
  ContMachineHom.swapped S.closedToPortSheafEmb (zeroCurveFromPUnitHom m) (𝟙 (contCurveSheaf m))
    (by ext _ _; exact ContCurve.ext_apply fun _ ↦ rfl)
    (by ext _ _; exact ContCurve.ext_apply fun _ ↦ rfl)
/-- The closed-to-port machine morphism $\Psi$ is a categorical monomorphism in `ContMachine`. -/
theorem mono_closedToPortHom (S : PortHamiltonianStructure n m) :
    CategoryTheory.Mono S.closedToPortHom :=
  (ContMachine.mono_swapped_iff _ _ _ _ _).mpr
    ⟨S.mono_closedToPortSheafEmb, mono_zeroCurveFromPUnitHom m, mono_id_sheaf _⟩
instance (S : PortHamiltonianStructure n m) : CategoryTheory.Mono S.closedToPortHom :=
  S.mono_closedToPortHom

/-- Commutativity of the underlying behaviour embeddings: $\Psi.\beta \gg \Xi.\beta = A$. -/
theorem closedToPort_comp_portToEnclosing_β (S : PortHamiltonianStructure n m) :
    S.closedToPortHom.β ≫ S.portToEnclosingHom.β = S.closedToEnclosingEmb := by
  ext _ p
  change S.portToEnclosingSection (S.closedToPortSection p) = S.closedToEnclosingSection p
  exact EnclosingHamiltonianSection.ext_apply (fun _ ↦ rfl) rfl
    (by simp [portToEnclosingSection, closedToPortSection, closedToEnclosingSection])

/-- Every Euclidean dissipative port-Hamiltonian continuous machine
$(\widehat{\mathfrak{B}}, \widehat{\mathfrak{E}}, \widehat{\mathfrak{A}}, \psi)$ is a
port-controlled $\mathfrak{B}_0$-system with enclosing time-varying Hamiltonian interface
$((\mathfrak{B}, \mathfrak{E}, \mathfrak{A}, \xi), A)$. -/
theorem isPortControlledSystem (S : PortHamiltonianStructure n m) :
    IsPortControlledSystem S.closedHamiltonianSheaf S.closedToEnclosingEmb
      S.portHamiltonianMachine :=
  IsPortControlledSystem.mk_of_punit (contCurveSheaf m) S.closedPortOutputHom
    S.closedToPortHom S.portToEnclosingHom
    S.closedToPort_comp_portToEnclosing_β S.mono_closedToPortHom S.mono_portToEnclosingHom

/-- Every port-Hamiltonian continuous machine is a categorical subsystem of its enclosing
dissipative Hamiltonian interface machine. -/
theorem isSubsystem_enclosingHamiltonianMachine (S : PortHamiltonianStructure n m) :
    S.portHamiltonianMachine.IsSubsystem S.enclosingHamiltonianMachine :=
  S.isPortControlledSystem.isSubsystem_interface

end PortHamiltonianStructure

/-! ### Counterexamples for gauge normalization, output gluing, and time shifts (`n = m = 1`) -/

/-- Scalar unit-integrator port-Hamiltonian structure on $\mathbb{R}^1$ ($J = 0$, $R = 0$, $B = 1$,
$H(x) = x_0^2 / 2$), realizing $\dot{x} = u$ and $y = x$. -/
noncomputable def unitIntegratorPH : PortHamiltonianStructure 1 1 where
  J _ := 0
  R _ := 0
  B _ := 1
  H x := (x 0) ^ 2 / 2
  continuous_J := by exact continuous_const
  continuous_R := by exact continuous_const
  continuous_B := by exact continuous_const
  contDiff_H := by exact ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).pow 2).div_const 2
  skew_J _ := by simp
  posSemidef_R _ := by exact posSemidef_zero_matrix 1

@[simp]
private theorem unitIntegratorPH_grad_H (x : Fin 1 → ℝ) :
    Dynamics.grad unitIntegratorPH.H x = x := by
  have hH : unitIntegratorPH.H = fun y : Fin 1 → ℝ ↦ (1 / 2 : ℝ) * (y 0 * y 0) := by
    ext y; change (y 0) ^ 2 / 2 = (1 / 2 : ℝ) * (y 0 * y 0); ring
  have h0 : Dynamics.grad unitIntegratorPH.H x 0 = x 0 := by
    rw [Dynamics.grad_apply, hH, Dynamics.partialDeriv_const_mul,
      Dynamics.partialDeriv_mul 0 (differentiableAt_apply (0 : Fin 1) x)
        (differentiableAt_apply (0 : Fin 1) x), Dynamics.partialDeriv_coord_self]; ring
  ext i; fin_cases i; exact h0

@[simp]
private theorem unitIntegratorPH_closedDrift (x : Fin 1 → ℝ) :
    unitIntegratorPH.closedDrift x = 0 := by
  rw [PortHamiltonianStructure.closedDrift_def, unitIntegratorPH_grad_H]; simp [unitIntegratorPH]

@[simp]
private theorem unitIntegratorPH_portDrift (x u : Fin 1 → ℝ) :
    unitIntegratorPH.portDrift x u = u := by
  rw [PortHamiltonianStructure.portDrift_def, unitIntegratorPH_closedDrift]; simp [unitIntegratorPH]

@[simp]
private theorem unitIntegratorPH_portOutput (x : Fin 1 → ℝ) :
    unitIntegratorPH.portOutput x = x := by
  rw [PortHamiltonianStructure.portOutput_def, unitIntegratorPH_grad_H]; simp [unitIntegratorPH]

/-- Scalar linear-potential port-Hamiltonian structure on $\mathbb{R}^1$ ($J = 0$, $R = 0$,
$B = 1$, $H(x) = x_0$), realizing $\dot{x} = u$ and constant passive output $y = 1$. -/
noncomputable def linearPotentialPH : PortHamiltonianStructure 1 1 where
  J _ := 0
  R _ := 0
  B _ := 1
  H x := x 0
  continuous_J := by exact continuous_const
  continuous_R := by exact continuous_const
  continuous_B := by exact continuous_const
  contDiff_H := by exact contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0
  skew_J _ := by simp
  posSemidef_R _ := by exact posSemidef_zero_matrix 1

@[simp]
private theorem linearPotentialPH_grad_H (x : Fin 1 → ℝ) :
    Dynamics.grad linearPotentialPH.H x = fun _ ↦ 1 := by
  have h0 : Dynamics.grad linearPotentialPH.H x 0 = 1 := by
    change Dynamics.grad (fun y : Fin 1 → ℝ ↦ y 0) x 0 = 1; rw [Dynamics.grad_coord]; simp
  ext i; fin_cases i; exact h0

@[simp]
private theorem linearPotentialPH_closedDrift (x : Fin 1 → ℝ) :
    linearPotentialPH.closedDrift x = 0 := by
  rw [PortHamiltonianStructure.closedDrift_def, linearPotentialPH_grad_H]; simp [linearPotentialPH]

@[simp]
private theorem linearPotentialPH_portOutput (x : Fin 1 → ℝ) :
    linearPotentialPH.portOutput x = fun _ ↦ 1 := by
  rw [PortHamiltonianStructure.portOutput_def, linearPotentialPH_grad_H]
  ext i; fin_cases i; simp [linearPotentialPH, Matrix.mulVec, dotProduct]

/-- Without subtracting the initial port offset $\zeta(\sigma)$ under restriction, the integral
embedding $\zeta(t) = -\int_0^t B(x(w))^\top \nabla H(x(w))\,\mathrm{d}w$ fails to commute with
restriction morphisms in $\mathbf{Int}$ on `linearPotentialPH`. -/
theorem raw_integral_embedding_not_shift_commuting :
    let τ₂ : ContInterval := ⟨2, by norm_num⟩
    let τ₁ : ContInterval := ⟨1, zero_le_one⟩
    let s : τ₁ ⟶ τ₂ := ⟨1, zero_le_one, by norm_num⟩
    let rawPort : ∀ (τ : ContInterval),
        ODEBehaviourSection 1 (fun q ↦ linearPotentialPH.closedDrift q.2) τ →
        Set.Icc (0 : ℝ) τ.val → (Fin 1 → ℝ) :=
      fun _ p t ↦ -antiderivCurve (linearPotentialPH.closedOutputCurve p) t
    ∃ p : ODEBehaviourSection 1 (fun q ↦ linearPotentialPH.closedDrift q.2) τ₂,
      (fun t : Set.Icc (0 : ℝ) τ₁.val ↦ rawPort τ₂ p ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩) ≠
        rawPort τ₁ (p.shift s) := by
  intro τ₂ τ₁ s rawPort
  let p : ODEBehaviourSection 1 (fun q ↦ linearPotentialPH.closedDrift q.2) τ₂ :=
    ⟨0, 0, ⟨1, zero_lt_one, 0, contDiffOn_const, fun _ ↦ rfl, fun _ ↦ by simp⟩⟩
  refine ⟨p, fun h ↦ ?_⟩
  let t0 : Set.Icc (0 : ℝ) τ₁.val := ⟨0, le_refl 0, τ₁.nonneg⟩
  have hval := congr_fun (congr_fun h t0) 0
  change (-antiderivCurve (linearPotentialPH.closedOutputCurve p)
      ⟨t0.1 + s.offset, s.add_offset_mem_Icc t0.2⟩) 0 =
    (-antiderivCurve (linearPotentialPH.closedOutputCurve (p.shift s)) t0) 0 at hval
  have hRHS : (-antiderivCurve (linearPotentialPH.closedOutputCurve (p.shift s)) t0) 0 = 0 := by
    have hz : t0 = ⟨0, le_refl 0, τ₁.nonneg⟩ := rfl
    rw [hz, Pi.neg_apply, antiderivCurve_zero_pt, Pi.zero_apply, neg_zero]
  have hLHS : (-antiderivCurve (linearPotentialPH.closedOutputCurve p)
      ⟨t0.1 + s.offset, s.add_offset_mem_Icc t0.2⟩) 0 = -1 := by
    rw [Pi.neg_apply, antiderivCurve_apply]; simp only [t0, s]
    have hfn : (fun w : ℝ ↦ linearPotentialPH.closedOutputCurve p
        (Set.projIcc 0 τ₂.val τ₂.nonneg w) 0) = fun _ ↦ (1 : ℝ) := by ext w; simp
    rw [hfn]; norm_num
  linarith

/-- The sectionwise image presheaf of $\varphi_{\widehat{\mathfrak{E}}}$ on
`unitIntegratorPH.portHamiltonianMachine` fails the sheaf gluing axiom across $[0, 2] = [0, 1] \cup
[1, 2]$ because the glued output $r \mapsto |r - 1|$ is not differentiable at $r = 1$. -/
theorem pointwise_output_image_not_gluing :
    let M := unitIntegratorPH.portHamiltonianMachine
    let t : ContInterval := ⟨2, by norm_num⟩
    let τ : ContInterval := ⟨1, zero_le_one⟩
    let h : τ.val ≤ t.val := by norm_num
    ∃ (s₁ : M.B.presheaf.obj (op τ)) (s₂ : M.B.presheaf.obj (op (subInterval t τ h))),
      let y₁ := M.φE.app (op τ) s₁
      let y₂ := M.φE.app (op (subInterval t τ h)) s₂
      M.E.presheaf.map (startPtHom (subInterval t τ h)).op y₂ =
        M.E.presheaf.map (endPtHom τ).op y₁ ∧
      ¬ ∃ s₀ : M.B.presheaf.obj (op t),
          M.E.presheaf.map (leftHom τ t h).op (M.φE.app (op t) s₀) = y₁ ∧
          M.E.presheaf.map (rightHom τ t h).op (M.φE.app (op t) s₀) = y₂ := by
  intro M t τ h
  let s₁ : ISOBehaviourSection 1 1 (fun p ↦ unitIntegratorPH.portDrift p.2.1 p.2.2) τ :=
    { state := fun r _ ↦ 1 - r.1
      control := ⟨fun _ _ ↦ -1, continuous_const⟩
      shiftTime := 0
      isSol := ⟨1, zero_lt_one, fun r _ ↦ 1 - r,
        (contDiff_pi.mpr fun _ ↦ contDiff_const.sub contDiff_id).contDiffOn,
        fun _ ↦ rfl, fun r ↦ hasDerivAt_pi.mpr fun _ ↦ by
          simpa using (hasDerivAt_id r.1).const_sub (1 : ℝ)⟩ }
  let s₂ : ISOBehaviourSection 1 1 (fun p ↦ unitIntegratorPH.portDrift p.2.1 p.2.2)
      (subInterval t τ h) :=
    { state := fun r _ ↦ r.1
      control := ⟨fun _ _ ↦ 1, continuous_const⟩
      shiftTime := -1
      isSol := ⟨1, zero_lt_one, fun r _ ↦ r,
        (contDiff_pi.mpr fun _ ↦ contDiff_id).contDiffOn,
        fun _ ↦ rfl, fun r ↦ hasDerivAt_pi.mpr fun _ ↦ by
          simpa using (hasDerivAt_id r.1).add_const (0 : ℝ)⟩ }
  refine ⟨s₁, s₂, ?_, ?_⟩
  · refine ContCurve.ext_apply fun r ↦ ?_
    ext i; fin_cases i
    change unitIntegratorPH.portOutput
        (s₂.state ⟨r.1 + (startPtHom (subInterval t τ h)).offset,
          (startPtHom (subInterval t τ h)).add_offset_mem_Icc r.2⟩) 0 =
      unitIntegratorPH.portOutput
        (s₁.state ⟨r.1 + (endPtHom τ).offset, (endPtHom τ).add_offset_mem_Icc r.2⟩) 0
    simp only [unitIntegratorPH_portOutput, startPtHom_offset, endPtHom_offset]
    change r.1 + 0 = 1 - (r.1 + 1)
    have hr0 : r.1 = 0 := le_antisymm (by simpa using r.2.2) r.2.1
    linarith
  · rintro ⟨s₀ : ISOBehaviourSection 1 1 (fun p ↦ unitIntegratorPH.portDrift p.2.1 p.2.2) t,
      hL, hR⟩
    obtain ⟨_, _, xExt, _, heq, hderiv⟩ := s₀.isSol
    let t₁ : Set.Icc (0 : ℝ) t.val := ⟨1, zero_le_one, by norm_num [t]⟩
    let fExt : ℝ → ℝ := fun r ↦ xExt r 0
    let v : ℝ := unitIntegratorPH.portDrift (s₀.state t₁) (s₀.control t₁) 0
    have hfDeriv : HasDerivAt fExt v 1 := hasDerivAt_pi.mp (hderiv t₁) 0
    have hf_left : ∀ r ∈ Set.Icc (0 : ℝ) 1, fExt r = 1 - r := fun r hr ↦ by
      have hrt : r ∈ Set.Icc (0 : ℝ) t.val := ⟨hr.1, by linarith [hr.2]⟩
      have h1 : fExt r = s₀.state ⟨r, hrt⟩ 0 := congr_fun (heq ⟨r, hrt⟩) 0
      have h2 := congr_fun (congr_arg (fun c : ContCurve 1 τ ↦ c ⟨r, hr⟩) hL) 0
      change unitIntegratorPH.portOutput
          (s₀.state ⟨r + (leftHom τ t h).offset, (leftHom τ t h).add_offset_mem_Icc hr⟩) 0 =
        unitIntegratorPH.portOutput (s₁.state ⟨r, hr⟩) 0 at h2
      simp only [unitIntegratorPH_portOutput, leftHom_offset, add_zero] at h2
      exact h1.trans h2
    have hf_right : ∀ r ∈ Set.Icc (1 : ℝ) 2, fExt r = r - 1 := fun r hr ↦ by
      have hrt : r ∈ Set.Icc (0 : ℝ) t.val := ⟨by linarith [hr.1], hr.2⟩
      have hr_sub : r - 1 ∈ Set.Icc (0 : ℝ) (subInterval t τ h).val :=
        ⟨by linarith [hr.1], by simp [subInterval_val, t, τ]; linarith [hr.2]⟩
      have h1 : fExt r = s₀.state ⟨r, hrt⟩ 0 := congr_fun (heq ⟨r, hrt⟩) 0
      have h2 := congr_fun
        (congr_arg (fun c : ContCurve 1 (subInterval t τ h) ↦ c ⟨r - 1, hr_sub⟩) hR) 0
      change unitIntegratorPH.portOutput
          (s₀.state ⟨(r - 1) + (rightHom τ t h).offset,
            (rightHom τ t h).add_offset_mem_Icc hr_sub⟩) 0 =
        unitIntegratorPH.portOutput (s₂.state ⟨r - 1, hr_sub⟩) 0 at h2
      simp only [unitIntegratorPH_portOutput, rightHom_offset] at h2
      have hpt : s₀.state ⟨(r - 1) + τ.val,
          (rightHom τ t h).add_offset_mem_Icc hr_sub⟩ = s₀.state ⟨r, hrt⟩ :=
        congr_arg s₀.state (Subtype.ext (by simp [τ]))
      rw [hpt] at h2; exact h1.trans h2
    have huniqL := uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_refl 1⟩
    have hwL₂ : HasDerivWithinAt fExt (-1) (Set.Icc 0 1) 1 := by
      have hd : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).const_sub 1
      exact hd.hasDerivWithinAt.congr (fun r hr ↦ hf_left r hr)
        (hf_left 1 ⟨zero_le_one, le_refl 1⟩)
    have hv_neg : v = -1 :=
      (hfDeriv.hasDerivWithinAt.derivWithin huniqL).symm.trans (hwL₂.derivWithin huniqL)
    have huniqR := uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2) 1 ⟨le_refl 1, by norm_num⟩
    have hwR₂ : HasDerivWithinAt fExt 1 (Set.Icc 1 2) 1 := by
      have hd : HasDerivAt (fun r : ℝ ↦ r - 1) 1 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).sub_const 1
      exact hd.hasDerivWithinAt.congr (fun r hr ↦ hf_right r hr)
        (hf_right 1 ⟨le_refl 1, by norm_num⟩)
    have hv_pos : v = 1 :=
      (hfDeriv.hasDerivWithinAt.derivWithin huniqR).symm.trans (hwR₂.derivWithin huniqR)
    linarith

/-- Evaluating $H_\alpha(t - \vartheta, z)$ while shifting both $\vartheta \mapsto \vartheta -
\sigma$ and $H_\alpha \mapsto H_\alpha(\cdot + \sigma, \cdot)$ produces the double time shift
$H_\alpha(t - \vartheta + 2\sigma, z) \neq H_\alpha(t + \sigma - \vartheta, z)$. -/
theorem double_shift_auxPot_discrepancy (t ϑ : ℝ) :
    let H_α : ℝ × (Fin 1 → ℝ) → ℝ := fun p ↦ p.1 * p.2 0
    let σ : ℝ := 1
    let z : Fin 1 → ℝ := fun _ ↦ 1
    let H_α_shifted : ℝ × (Fin 1 → ℝ) → ℝ := fun p ↦ H_α (p.1 + σ, p.2)
    H_α_shifted (t - (ϑ - σ), z) = H_α (t - ϑ + 2 * σ, z) ∧
      H_α_shifted (t - (ϑ - σ), z) ≠ H_α ((t + σ) - ϑ, z) := by
  intro H_α σ z H_α_shifted
  refine ⟨by dsimp [H_α_shifted, H_α, σ, z]; ring, fun h ↦ ?_⟩
  dsimp [H_α_shifted, H_α, σ, z] at h; linarith

/-! ### Non-degenerate planar mass-spring port-Hamiltonian witness (`n = 2, m = 1`) -/

private theorem posSemidef_diagonal_zero_gamma {γ : ℝ} (hγ : 0 ≤ γ) :
    (Matrix.diagonal ![(0 : ℝ), γ]).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by simp [Matrix.IsHermitian]) fun z ↦ ?_
  rw [star_trivial]
  simp only [Matrix.mulVec, Matrix.diagonal_apply, dotProduct, Fin.sum_univ_two, Fin.isValue,
    ite_true, Fin.zero_eq_one_iff, Nat.succ_succ_ne_one, ite_false, Fin.one_eq_zero_iff,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero,
    mul_zero, zero_add]
  have hsq : z 1 * (γ * z 1) = γ * (z 1) ^ 2 := by ring
  rw [hsq]; positivity

private theorem massSpringJ2_skew : massSpringJ2ᵀ = -massSpringJ2 := by
  have hJ : massSpringJ2 = Matrix.of ![![(0 : ℝ), 1], ![-1, 0]] := rfl
  rw [hJ]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Damped/undamped planar mass-spring port-Hamiltonian structure on $\mathbb{R}^2$ with scalar
force port $\mathbb{R}^1$, spring stiffness $k$, mass $m$, and viscous damping $\gamma \ge 0$. -/
noncomputable def massSpringPortHamiltonian (k m γ : ℝ) (hγ : 0 ≤ γ) :
    PortHamiltonianStructure 2 1 where
  J _ := massSpringJ2
  R _ := Matrix.diagonal ![0, γ]
  B _ := Matrix.of ![![0], ![1]]
  H := massSpringEnergy k m
  continuous_J := by exact continuous_const
  continuous_R := by exact continuous_const
  continuous_B := by exact continuous_const
  contDiff_H := by
    have hE : massSpringEnergy k m =
        fun y : Fin 2 → ℝ ↦ (k / 2) * (y 0 * y 0) + (1 / (2 * m)) * (y 1 * y 1) := by
      ext y; rw [massSpringEnergy_def]; ring
    rw [hE]
    exact (contDiff_const.mul
        ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).mul
          (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0))).add
      (contDiff_const.mul
        ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).mul
          (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)))
  skew_J _ := by exact massSpringJ2_skew
  posSemidef_R _ := by exact posSemidef_diagonal_zero_gamma hγ

/-- The gradient of `massSpringEnergy k m` agrees with multiplication by `massSpringQ2 k m` for
$m \neq 0$. -/
theorem massSpringPortHamiltonian_grad_H (k m : ℝ) (hm : m ≠ 0) (z : Fin 2 → ℝ) :
    Dynamics.grad (massSpringEnergy k m) z = massSpringQ2 k m *ᵥ z := by
  have hE : massSpringEnergy k m =
      fun y : Fin 2 → ℝ ↦ (k / 2) * (y 0 * y 0) + (1 / (2 * m)) * (y 1 * y 1) := by
    ext y; rw [massSpringEnergy_def]; ring
  have hQ : massSpringQ2 k m = Matrix.diagonal ![k, m⁻¹] := rfl
  have hc0 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 0) z := differentiableAt_apply (0 : Fin 2) z
  have hc1 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 1) z := differentiableAt_apply (1 : Fin 2) z
  have hd0 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 0 * y 0) z := hc0.mul hc0
  have hd1 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 1 * y 1) z := hc1.mul hc1
  have h0 : Dynamics.grad (massSpringEnergy k m) z 0 = (massSpringQ2 k m *ᵥ z) 0 := by
    rw [Dynamics.grad_apply, hE,
      Dynamics.partialDeriv_add 0 (hd0.const_mul _) (hd1.const_mul _),
      Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_const_mul,
      Dynamics.partialDeriv_mul 0 hc0 hc0, Dynamics.partialDeriv_mul 0 hc1 hc1,
      Dynamics.partialDeriv_coord_self,
      Dynamics.partialDeriv_coord_of_ne (by decide : (0 : Fin 2) ≠ 1), hQ]
    simp only [Matrix.mulVec, Matrix.diagonal_apply, dotProduct, Fin.sum_univ_two, Fin.isValue,
      ite_true, Fin.zero_eq_one_iff, Nat.succ_succ_ne_one, ite_false, Matrix.cons_val_zero,
      zero_mul, add_zero]; ring
  have h1 : Dynamics.grad (massSpringEnergy k m) z 1 = (massSpringQ2 k m *ᵥ z) 1 := by
    rw [Dynamics.grad_apply, hE,
      Dynamics.partialDeriv_add 1 (hd0.const_mul _) (hd1.const_mul _),
      Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_const_mul,
      Dynamics.partialDeriv_mul 1 hc0 hc0, Dynamics.partialDeriv_mul 1 hc1 hc1,
      Dynamics.partialDeriv_coord_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Dynamics.partialDeriv_coord_self, hQ]
    simp only [Matrix.mulVec, Matrix.diagonal_apply, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Fin.one_eq_zero_iff, Nat.succ_succ_ne_one, ite_false, ite_true, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, zero_add]
    field_simp [hm]; ring
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- At zero damping $\gamma = 0$ and $m \neq 0$, the closed drift of `massSpringPortHamiltonian`
recovers `(massSpringJ2 * massSpringQ2 k m) *ᵥ z`. -/
theorem massSpringPortHamiltonian_closedDrift_zero_damping (k m : ℝ) (hm : m ≠ 0) (z : Fin 2 → ℝ) :
    (massSpringPortHamiltonian k m 0 le_rfl).closedDrift z =
      (massSpringJ2 * massSpringQ2 k m) *ᵥ z := by
  have hR0 : Matrix.diagonal ![(0 : ℝ), 0] = (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [PortHamiltonianStructure.closedDrift_def]
  change (massSpringJ2 - Matrix.diagonal ![(0 : ℝ), 0]) *ᵥ Dynamics.grad (massSpringEnergy k m) z =
    (massSpringJ2 * massSpringQ2 k m) *ᵥ z
  rw [hR0, sub_zero, massSpringPortHamiltonian_grad_H k m hm z, Matrix.mulVec_mulVec]

/-- At zero damping $\gamma = 0$ and $m \neq 0$, the controlled drift of `massSpringPortHamiltonian`
recovers `(massSpringJ2 * massSpringQ2 k m) *ᵥ z + ![0, u 0]`. -/
theorem massSpringPortHamiltonian_portDrift_zero_damping (k m : ℝ) (hm : m ≠ 0) (z : Fin 2 → ℝ)
    (u : Fin 1 → ℝ) :
    (massSpringPortHamiltonian k m 0 le_rfl).portDrift z u =
      (massSpringJ2 * massSpringQ2 k m) *ᵥ z + ![0, u 0] := by
  rw [PortHamiltonianStructure.portDrift_def,
    massSpringPortHamiltonian_closedDrift_zero_damping k m hm z]
  congr 1; ext i; fin_cases i <;> simp [massSpringPortHamiltonian, Matrix.mulVec, dotProduct]

/-- For $m \neq 0$, the passive output of `massSpringPortHamiltonian` is the mass velocity
$p / m$. -/
theorem massSpringPortHamiltonian_portOutput (k m γ : ℝ) (hm : m ≠ 0) (hγ : 0 ≤ γ)
    (z : Fin 2 → ℝ) :
    (massSpringPortHamiltonian k m γ hγ).portOutput z = ![z 1 / m] := by
  have hQ : massSpringQ2 k m = Matrix.diagonal ![k, m⁻¹] := rfl
  rw [PortHamiltonianStructure.portOutput_def]
  change (Matrix.of ![![(0 : ℝ)], ![1]])ᵀ *ᵥ Dynamics.grad (massSpringEnergy k m) z = ![z 1 / m]
  rw [massSpringPortHamiltonian_grad_H k m hm z, hQ]; ext i; fin_cases i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]

/-- Joint intended-domain non-degeneracy of `massSpringPortHamiltonian`: for $k > 0$, $m > 0$, and
$\gamma \ge 0$, the planar mass-spring port-Hamiltonian system has $J \neq 0$, $B \neq 0$, strictly
positive Hamiltonian energy outside the origin, nonzero velocity output, and forms a
port-controlled dissipative Hamiltonian system. -/
theorem massSpringPortHamiltonian_nondegenerate (k m γ : ℝ)
    (hk : 0 < k) (hm : 0 < m) (hγ : 0 ≤ γ) :
    let S := massSpringPortHamiltonian k m γ hγ
    S.J 0 ≠ 0 ∧ S.B 0 ≠ 0 ∧ (∀ z : Fin 2 → ℝ, z ≠ 0 → 0 < S.H z) ∧
      S.portOutput ![0, 1] ≠ 0 ∧
      IsPortControlledSystem S.closedHamiltonianSheaf S.closedToEnclosingEmb
        S.portHamiltonianMachine := by
  intro S
  refine ⟨?_, ?_, ?_, ?_, S.isPortControlledSystem⟩
  · intro hJ0
    have h01 : (massSpringJ2 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 1 := rfl
    have hz : massSpringJ2 0 1 = 0 := congr_fun (congr_fun hJ0 0) 1
    linarith
  · intro hB0
    have h10 : S.B 0 1 0 = 1 := rfl
    have hz : S.B 0 1 0 = 0 := congr_fun (congr_fun hB0 1) 0
    linarith
  · intro z hz
    change 0 < massSpringEnergy k m z
    rw [massSpringEnergy_def]
    by_cases hz0 : z 0 = 0
    · have hz1 : z 1 ≠ 0 := fun h1 ↦ hz (by ext i; fin_cases i <;> assumption)
      have hpos1 : 0 < (z 1) ^ 2 / (2 * m) := div_pos (sq_pos_of_ne_zero hz1) (by positivity)
      linarith [show 0 ≤ (k / 2) * (z 0) ^ 2 by positivity]
    · have hpos0 : 0 < (k / 2) * (z 0) ^ 2 := mul_pos (half_pos hk) (sq_pos_of_ne_zero hz0)
      linarith [show 0 ≤ (z 1) ^ 2 / (2 * m) by positivity]
  · intro hy0
    have hv := congr_fun (massSpringPortHamiltonian_portOutput k m γ hm.ne' hγ ![0, 1]) 0
    rw [hy0] at hv
    exact one_div_ne_zero hm.ne' (by simpa using hv.symm)

end Papers.arxiv_2406_01303
