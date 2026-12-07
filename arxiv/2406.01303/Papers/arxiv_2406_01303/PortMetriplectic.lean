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
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Metriplectic and Port-Metriplectic Systems

This module formalizes closed metriplectic systems, port-metriplectic (port-GENERIC) systems,
thermodynamic energy conservation and Clausius--Duhem entropy production laws, the enclosing
time-varying metriplectic interface sheaf and continuous machine, and the theorem that every
port-metriplectic system is a port-controlled metriplectic system from Section 4.2
(Definitions 4.1--4.2, equations (4.2)--(4.4)) of Jonas Kirchhoff, *"A behavioural approach to
port-controlled systems"* (`arXiv:2406.01303v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_01303.MetriplecticStructure`, `MetriplecticStructure.closedDrift`,
  `MetriplecticStructure.hasDerivAt_energy_zero`,
  `MetriplecticStructure.hasDerivAt_entropy_and_nonneg`: closed metriplectic systems and the First
  and Second Laws of Thermodynamics.
- `Papers.arxiv_2406_01303.PortMetriplecticStructure`, `PortMetriplecticStructure.extJ`,
  `PortMetriplecticStructure.extG`, `PortMetriplecticStructure.portDrift`,
  `PortMetriplecticStructure.portOutput`, `PortMetriplecticStructure.IsAdmissiblePortControl`,
  `PortMetriplecticStructure.ext_noninteraction_iff_admissible`,
  `PortMetriplecticStructure.hasDerivAt_energy_balance`,
  `PortMetriplecticStructure.clausius_duhem_entropy_inequality`: port-metriplectic systems,
  extended block matrices, admissible port controls, power balance, and the Clausius--Duhem
  entropy inequality.
- `Papers.arxiv_2406_01303.EnclosingMetriplecticSection`,
  `PortMetriplecticStructure.closedMetriplecticSheaf`,
  `PortMetriplecticStructure.enclosingMetriplecticSheaf`,
  `PortMetriplecticStructure.closedToEnclosingMetriplecticEmb`,
  `PortMetriplecticStructure.enclosingMetriplecticMachine`: closed and enclosing metriplectic
  behaviour sheaves, closed-system monomorphism, and interface machine.
- `Papers.arxiv_2406_01303.PortMetriplecticSection`,
  `PortMetriplecticStructure.portMetriplecticSheaf`,
  `PortMetriplecticStructure.portMetriplecticMachine`,
  `PortMetriplecticStructure.isPortControlledSystem`: port-metriplectic continuous machine and
  port-controlled metriplectic system theorem.
- `Papers.arxiv_2406_01303.strong_noninteraction_necessary_for_closed_embedding`,
  `Papers.arxiv_2406_01303.thermoMechanicalOscillator`: strong-noninteraction necessity
  counterexample and non-degenerate 3-state, 2-port thermo-mechanical oscillator witness.

## Source correspondence

- Section 4.2, Definition 4.1 (Eq. (4.2), `Behavioural_arxiv.tex:501-510`):
  `MetriplecticStructure`, `MetriplecticStructure.closedDrift`,
  `MetriplecticStructure.hasDerivAt_energy_zero`,
  `MetriplecticStructure.hasDerivAt_entropy_and_nonneg`.
- Section 4.2, enclosing and port-controlled metriplectic behaviours
  (`Behavioural_arxiv.tex:512-560`): `PortMetriplecticStructure.closedMetriplecticSheaf`,
  `EnclosingMetriplecticSection`, `PortMetriplecticStructure.enclosingMetriplecticSheaf`,
  `PortMetriplecticStructure.closedToEnclosingMetriplecticEmb`,
  `PortMetriplecticStructure.enclosingMetriplecticMachine`, `PortMetriplecticSection`,
  `PortMetriplecticStructure.portMetriplecticSheaf`,
  `PortMetriplecticStructure.portMetriplecticMachine`,
  `PortMetriplecticStructure.isPortControlledSystem`.
- Section 4.2, Definition 4.2 (Eq. (4.4), `Behavioural_arxiv.tex:562-585`):
  `PortMetriplecticStructure`, `PortMetriplecticStructure.portDrift`,
  `PortMetriplecticStructure.portOutput`, `PortMetriplecticStructure.IsAdmissiblePortControl`,
  `PortMetriplecticStructure.ext_noninteraction_iff_admissible`,
  `PortMetriplecticStructure.hasDerivAt_energy_balance`,
  `PortMetriplecticStructure.clausius_duhem_entropy_inequality`.

## Formalization Notes

- **Section 4.2, line 533 (`arXiv:2406.01303v1`)**: The enclosing metriplectic noninteraction
  condition prints $\widetilde{J}(\cdot)\nabla(H\oplus H_\alpha)(\cdot) =
  \widetilde{G}(\cdot)\nabla(S\oplus S_\alpha)(\cdot) \equiv 0$, multiplying $m \times m$ matrices
  $\widetilde{J}, \widetilde{G}$ by $(n + m)$-dimensional gradients and pairing the Poisson block
  with $H \oplus H_\alpha$ rather than $S \oplus S_\alpha$. `EnclosingMetriplecticSection` repairs
  this to $\mathcal{J}(\xi)\nabla(S \oplus S_\alpha)(\xi) =
  \mathcal{G}(\xi)\nabla(H \oplus H_\alpha)(\xi) = 0$.
- **Section 4.2, lines 536--538 and 560 (`arXiv:2406.01303v1`)**: Strong noninteraction
  $B(\cdot)^\top\nabla S(\cdot) = A(\cdot)^\top\nabla H(\cdot) \equiv 0$ is introduced on line 560
  as an optional specialization, whereas it is already needed on line 536 so that $A(x, \vartheta)$
  (with $H_\alpha = 0, S_\alpha = 0$) satisfies extended noninteraction; included in
  `PortMetriplecticStructure` and witnessed by
  `strong_noninteraction_necessary_for_closed_embedding`.
- **Section 4.2, line 552 (`arXiv:2406.01303v1`)**: In the expanded block noninteraction equations
  for $\widetilde{\mathfrak{B}}$, the first equation prints $G(\cdot)u \equiv 0$ instead of
  $A(\cdot)u \equiv 0$ (where $G(x)$ is $n \times n$ while $u(t) \in \mathbb{R}^m$); under strong
  noninteraction the expanded equations reduce to `IsAdmissiblePortControl`
  (`ext_noninteraction_iff_admissible`), matching lines 579 and 583.
-/

public section

namespace Papers.arxiv_2406_01303

open CategoryTheory Opposite
open scoped Matrix

/-! ### Closed metriplectic systems and thermodynamic laws -/

/-- A closed finite-dimensional metriplectic system $M(J, G, H, S)$ on $\mathbb{R}^n$, consisting
of a continuous skew-symmetric Poisson matrix field $J$, a continuous symmetric positive
semidefinite dissipative matrix field $G$, and $C^1$ energy and entropy potentials $H, S$
satisfying the degeneracy conditions $J(x)\nabla S(x) = 0$ and $G(x)\nabla H(x) = 0$. -/
structure MetriplecticStructure (n : ℕ) where
  /-- Poisson interconnection matrix field $J : \mathbb{R}^n \to \mathbb{R}^{n \times n}$. -/
  J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- Metric/dissipative matrix field $G : \mathbb{R}^n \to \mathbb{R}^{n \times n}$. -/
  G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- Hamiltonian (total energy) potential $H : \mathbb{R}^n \to \mathbb{R}$. -/
  H : (Fin n → ℝ) → ℝ
  /-- Entropy potential $S : \mathbb{R}^n \to \mathbb{R}$. -/
  S : (Fin n → ℝ) → ℝ
  /-- Continuity of the Poisson matrix field $J$. -/
  continuous_J : Continuous J
  /-- Continuity of the dissipative matrix field $G$. -/
  continuous_G : Continuous G
  /-- $C^1$ regularity of the energy potential $H$. -/
  contDiff_H : ContDiff ℝ 1 H
  /-- $C^1$ regularity of the entropy potential $S$. -/
  contDiff_S : ContDiff ℝ 1 S
  /-- Pointwise skew-symmetry $J(x)^\top = -J(x)$. -/
  skew_J : ∀ x, (J x)ᵀ = -J x
  /-- Pointwise symmetry and positive semidefiniteness of $G(x)$. -/
  posSemidef_G : ∀ x, (G x).PosSemidef
  /-- Entropy Casimir degeneracy $J(x)\nabla S(x) = 0$. -/
  noninteraction_J_S : ∀ x, J x *ᵥ Dynamics.grad S x = 0
  /-- Energy metric degeneracy $G(x)\nabla H(x) = 0$. -/
  noninteraction_G_H : ∀ x, G x *ᵥ Dynamics.grad H x = 0

namespace MetriplecticStructure

/-- Pointwise symmetry $G(x)^\top = G(x)$ of the dissipative matrix field. -/
theorem transpose_G {n : ℕ} (M : MetriplecticStructure n) (x : Fin n → ℝ) : (M.G x)ᵀ = M.G x := by
  simpa [Matrix.IsHermitian] using (M.posSemidef_G x).1

/-- Closed metriplectic drift vector field $J(x)\nabla H(x) + G(x)\nabla S(x)$ on $\mathbb{R}^n$. -/
@[expose] noncomputable def closedDrift {n : ℕ} (M : MetriplecticStructure n) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  M.J x *ᵥ Dynamics.grad M.H x + M.G x *ᵥ Dynamics.grad M.S x

/-- Definitional unfolding of `MetriplecticStructure.closedDrift`. -/
theorem closedDrift_def {n : ℕ} (M : MetriplecticStructure n) (x : Fin n → ℝ) :
    M.closedDrift x = M.J x *ᵥ Dynamics.grad M.H x + M.G x *ᵥ Dynamics.grad M.S x := rfl

/-- Continuity of matrix-vector multiplication on Euclidean space. -/
private theorem continuous_mulVec_pair {X : Type*} [TopologicalSpace X] {k l : ℕ}
    {A : X → Matrix (Fin k) (Fin l) ℝ} {v : X → Fin l → ℝ} (hA : Continuous A) (hv : Continuous v) :
    Continuous (fun p ↦ A p *ᵥ v p) :=
  continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
    (((continuous_apply j).comp ((continuous_apply i).comp hA)).mul ((continuous_apply j).comp hv))

/-- Continuity of matrix transposition on Euclidean space. -/
private theorem continuous_transpose_mat {X : Type*} [TopologicalSpace X] {k l : ℕ}
    {A : X → Matrix (Fin k) (Fin l) ℝ} (hA : Continuous A) : Continuous (fun p ↦ (A p)ᵀ) :=
  continuous_pi fun j ↦ continuous_pi fun i ↦
    (continuous_apply j).comp ((continuous_apply i).comp hA)

/-- The closed metriplectic drift vector field `M.closedDrift` is continuous on $\mathbb{R}^n$. -/
theorem continuous_closedDrift {n : ℕ} (M : MetriplecticStructure n) : Continuous M.closedDrift :=
  (continuous_mulVec_pair M.continuous_J (continuous_grad_of_contDiff_one M.contDiff_H)).add
    (continuous_mulVec_pair M.continuous_G (continuous_grad_of_contDiff_one M.contDiff_S))

/-- Pointwise orthogonality $\nabla H(x) \cdot (J(x)\nabla H(x) + G(x)\nabla S(x)) = 0$. -/
theorem grad_H_dot_closedDrift {n : ℕ} (M : MetriplecticStructure n) (x : Fin n → ℝ) :
    Dynamics.grad M.H x ⬝ᵥ M.closedDrift x = 0 := by
  rw [closedDrift_def, dotProduct_add,
    Dynamics.dotProduct_mulVec_self_of_transpose_eq_neg (M.skew_J x), zero_add,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, M.transpose_G x,
    M.noninteraction_G_H x, zero_dotProduct]

/-- Pointwise entropy dissipation rate
$\nabla S(x) \cdot (J(x)\nabla H(x) + G(x)\nabla S(x)) = \nabla S(x) \cdot (G(x)\nabla S(x))$. -/
theorem grad_S_dot_closedDrift {n : ℕ} (M : MetriplecticStructure n) (x : Fin n → ℝ) :
    Dynamics.grad M.S x ⬝ᵥ M.closedDrift x =
      Dynamics.grad M.S x ⬝ᵥ (M.G x *ᵥ Dynamics.grad M.S x) := by
  rw [closedDrift_def, dotProduct_add,
    Dynamics.dotProduct_mulVec_eq_zero_of_mulVec_eq_zero (M.skew_J x) (M.noninteraction_J_S x),
    zero_add]

/-- First Law of Thermodynamics for closed metriplectic trajectories: total energy $H$ has zero
time derivative along every trajectory of $\dot{x} = J(x)\nabla H(x) + G(x)\nabla S(x)$. -/
theorem hasDerivAt_energy_zero {n : ℕ} (M : MetriplecticStructure n)
    {xExt : ℝ → (Fin n → ℝ)} {t : ℝ} (hx : HasDerivAt xExt (M.closedDrift (xExt t)) t) :
    HasDerivAt (M.H ∘ xExt) 0 t := by
  have hd := hasDerivAt_comp_grad M.contDiff_H hx; rwa [M.grad_H_dot_closedDrift] at hd

/-- Second Law of Thermodynamics for closed metriplectic trajectories: along every trajectory of
$\dot{x} = J(x)\nabla H(x) + G(x)\nabla S(x)$, the entropy production rate equals
$\nabla S(x(t)) \cdot (G(x(t))\nabla S(x(t))) \ge 0$. -/
theorem hasDerivAt_entropy_and_nonneg {n : ℕ} (M : MetriplecticStructure n)
    {xExt : ℝ → (Fin n → ℝ)} {t : ℝ} (hx : HasDerivAt xExt (M.closedDrift (xExt t)) t) :
    HasDerivAt (M.S ∘ xExt)
        (Dynamics.grad M.S (xExt t) ⬝ᵥ (M.G (xExt t) *ᵥ Dynamics.grad M.S (xExt t))) t ∧
      0 ≤ deriv (M.S ∘ xExt) t := by
  have hd : HasDerivAt (M.S ∘ xExt)
      (Dynamics.grad M.S (xExt t) ⬝ᵥ (M.G (xExt t) *ᵥ Dynamics.grad M.S (xExt t))) t := by
    have h0 := hasDerivAt_comp_grad M.contDiff_S hx; rwa [M.grad_S_dot_closedDrift] at h0
  refine ⟨hd, ?_⟩; rw [hd.deriv]
  simpa [star_trivial] using
    (M.posSemidef_G (xExt t)).dotProduct_mulVec_nonneg (Dynamics.grad M.S (xExt t))

end MetriplecticStructure

/-! ### Port-metriplectic systems, extended block matrices, and open thermodynamic laws -/

/-- A port-metriplectic system structure on state space $\mathbb{R}^n$ with $m$-dimensional
reversible and irreversible ports, extending a closed `MetriplecticStructure n` by port input
matrices $B, A$ and port feedthrough matrices $\widetilde{J}, \widetilde{G}$ subject to skew
feedthrough $\widetilde{J}(x)^\top = -\widetilde{J}(x)$, joint positive semidefiniteness of the
extended dissipative block matrix, and strong noninteraction $B(x)^\top \nabla S(x) = 0$ and
$A(x)^\top \nabla H(x) = 0$. -/
structure PortMetriplecticStructure (n m : ℕ) extends MetriplecticStructure n where
  /-- Reversible port input matrix field $B : \mathbb{R}^n \to \mathbb{R}^{n\times m}$. -/
  B : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ
  /-- Irreversible port input matrix field $A : \mathbb{R}^n \to \mathbb{R}^{n\times m}$. -/
  A : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ
  /-- Reversible feedthrough field $\widetilde{J} : \mathbb{R}^n \to \mathbb{R}^{m\times m}$. -/
  portJ : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ
  /-- Irreversible feedthrough field $\widetilde{G} : \mathbb{R}^n \to \mathbb{R}^{m\times m}$. -/
  portG : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ
  /-- Continuity of $B$. -/
  continuous_B : Continuous B
  /-- Continuity of $A$. -/
  continuous_A : Continuous A
  /-- Continuity of $\widetilde{J}$. -/
  continuous_J_port : Continuous portJ
  /-- Continuity of $\widetilde{G}$. -/
  continuous_G_port : Continuous portG
  /-- Pointwise skew-symmetry $\widetilde{J}(x)^\top = -\widetilde{J}(x)$. -/
  skew_J_port : ∀ x, (portJ x)ᵀ = -portJ x
  /-- Pointwise positive semidefiniteness of the extended dissipative block matrix. -/
  posSemidef_extG : ∀ x, (blockMatrix (G x) (A x) (A x)ᵀ (portG x)).PosSemidef
  /-- Strong noninteraction $B(x)^\top \nabla S(x) = 0$. -/
  strong_noninteraction_B_S : ∀ x, (B x)ᵀ *ᵥ Dynamics.grad S x = 0
  /-- Strong noninteraction $A(x)^\top \nabla H(x) = 0$. -/
  strong_noninteraction_A_H : ∀ x, (A x)ᵀ *ᵥ Dynamics.grad H x = 0

namespace PortMetriplecticStructure

/-- Extended $(n + m) \times (n + m)$ Poisson block matrix $\mathcal{J}(x, \zeta)$. -/
@[expose] def extJ {n m : ℕ} (M : PortMetriplecticStructure n m) (ξ : Fin (n + m) → ℝ) :
    Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  blockMatrix (M.J (fstVec ξ)) (M.B (fstVec ξ)) (-(M.B (fstVec ξ))ᵀ) (M.portJ (fstVec ξ))

/-- Definitional unfolding of `PortMetriplecticStructure.extJ`. -/
theorem extJ_def {n m : ℕ} (M : PortMetriplecticStructure n m) (ξ : Fin (n + m) → ℝ) :
    M.extJ ξ = blockMatrix (M.J (fstVec ξ)) (M.B (fstVec ξ))
      (-(M.B (fstVec ξ))ᵀ) (M.portJ (fstVec ξ)) := rfl

/-- Extended $(n + m) \times (n + m)$ dissipative block matrix $\mathcal{G}(x, \zeta)$. -/
@[expose] def extG {n m : ℕ} (M : PortMetriplecticStructure n m) (ξ : Fin (n + m) → ℝ) :
    Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  blockMatrix (M.G (fstVec ξ)) (M.A (fstVec ξ)) (M.A (fstVec ξ))ᵀ (M.portG (fstVec ξ))

/-- Definitional unfolding of `PortMetriplecticStructure.extG`. -/
theorem extG_def {n m : ℕ} (M : PortMetriplecticStructure n m) (ξ : Fin (n + m) → ℝ) :
    M.extG ξ = blockMatrix (M.G (fstVec ξ)) (M.A (fstVec ξ))
      (M.A (fstVec ξ))ᵀ (M.portG (fstVec ξ)) := rfl

/-- `M.extJ` depends only on the state block `fstVec ξ`. -/
theorem extJ_joinVec {n m : ℕ} (M : PortMetriplecticStructure n m) (x : Fin n → ℝ) (z : Fin m → ℝ) :
    M.extJ (joinVec x z) = blockMatrix (M.J x) (M.B x) (-(M.B x)ᵀ) (M.portJ x) := by
  simp [M.extJ_def]

/-- `M.extG` depends only on the state block `fstVec ξ`. -/
theorem extG_joinVec {n m : ℕ} (M : PortMetriplecticStructure n m) (x : Fin n → ℝ) (z : Fin m → ℝ) :
    M.extG (joinVec x z) = blockMatrix (M.G x) (M.A x) (M.A x)ᵀ (M.portG x) := by
  simp [M.extG_def]

/-- Pointwise skew-symmetry of the extended Poisson block matrix `M.extJ`. -/
theorem skew_extJ {n m : ℕ} (M : PortMetriplecticStructure n m) (ξ : Fin (n + m) → ℝ) :
    (M.extJ ξ)ᵀ = -M.extJ ξ :=
  blockMatrix_skewSymmetric (M.skew_J (fstVec ξ)) (M.skew_J_port (fstVec ξ))

/-- Pointwise positive semidefiniteness of the port feedthrough matrix `M.portG x`. -/
theorem posSemidef_G_port {n m : ℕ} (M : PortMetriplecticStructure n m) (x : Fin n → ℝ) :
    (M.portG x).PosSemidef := PosSemidef.snd_of_blockMatrix (M.posSemidef_extG x)

/-- Pointwise symmetry `(M.portG x)ᵀ = M.portG x` of the port feedthrough matrix. -/
theorem transpose_G_port {n m : ℕ} (M : PortMetriplecticStructure n m) (x : Fin n → ℝ) :
    (M.portG x)ᵀ = M.portG x := PosSemidef.snd_transpose_of_blockMatrix (M.posSemidef_extG x)

/-- Continuity of `M.extJ` on $\mathbb{R}^{n+m}$. -/
theorem continuous_extJ {n m : ℕ} (M : PortMetriplecticStructure n m) : Continuous M.extJ :=
  continuous_blockMatrix (M.continuous_J.comp continuous_fstVec)
    (M.continuous_B.comp continuous_fstVec)
    (MetriplecticStructure.continuous_transpose_mat (M.continuous_B.comp continuous_fstVec)).neg
    (M.continuous_J_port.comp continuous_fstVec)

/-- Continuity of `M.extG` on $\mathbb{R}^{n+m}$. -/
theorem continuous_extG {n m : ℕ} (M : PortMetriplecticStructure n m) : Continuous M.extG :=
  continuous_blockMatrix (M.continuous_G.comp continuous_fstVec)
    (M.continuous_A.comp continuous_fstVec)
    (MetriplecticStructure.continuous_transpose_mat (M.continuous_A.comp continuous_fstVec))
    (M.continuous_G_port.comp continuous_fstVec)

/-- Controlled state drift $J(x)\nabla H(x) + G(x)\nabla S(x) + B(x)u + A(x)\tau_p$. -/
@[expose] noncomputable def portDrift {n m : ℕ} (M : PortMetriplecticStructure n m)
    (x : Fin n → ℝ) (u τ_p : Fin m → ℝ) : Fin n → ℝ :=
  M.closedDrift x + M.B x *ᵥ u + M.A x *ᵥ τ_p

/-- Definitional unfolding of `PortMetriplecticStructure.portDrift`. -/
theorem portDrift_def {n m : ℕ} (M : PortMetriplecticStructure n m)
    (x : Fin n → ℝ) (u τ_p : Fin m → ℝ) :
    M.portDrift x u τ_p = M.closedDrift x + M.B x *ᵥ u + M.A x *ᵥ τ_p := rfl

/-- At zero port controls $u = 0, \tau_p = 0$, `portDrift` reduces to `closedDrift`. -/
@[simp] theorem portDrift_zero_zero {n m : ℕ} (M : PortMetriplecticStructure n m) (x : Fin n → ℝ) :
    M.portDrift x 0 0 = M.closedDrift x := by simp [M.portDrift_def]

/-- Collocated output $y = B(x)^\top\nabla H(x) - A(x)^\top\nabla S(x) - \widetilde{J}(x)u -
\widetilde{G}(x)\tau_p$. -/
@[expose] noncomputable def portOutput {n m : ℕ} (M : PortMetriplecticStructure n m)
    (x : Fin n → ℝ) (u τ_p : Fin m → ℝ) : Fin m → ℝ :=
  (M.B x)ᵀ *ᵥ Dynamics.grad M.H x - (M.A x)ᵀ *ᵥ Dynamics.grad M.S x -
    M.portJ x *ᵥ u - M.portG x *ᵥ τ_p

/-- Definitional unfolding of `PortMetriplecticStructure.portOutput`. -/
theorem portOutput_def {n m : ℕ} (M : PortMetriplecticStructure n m)
    (x : Fin n → ℝ) (u τ_p : Fin m → ℝ) :
    M.portOutput x u τ_p = (M.B x)ᵀ *ᵥ Dynamics.grad M.H x - (M.A x)ᵀ *ᵥ Dynamics.grad M.S x -
      M.portJ x *ᵥ u - M.portG x *ᵥ τ_p := rfl

/-- Continuity of `t ↦ M.portDrift (x t) (u t) (τ_p t)` for continuous curves `x, u, τ_p`. -/
theorem continuous_portDrift_comp {X : Type*} [TopologicalSpace X] {n m : ℕ}
    (M : PortMetriplecticStructure n m) {x : X → Fin n → ℝ} {u τ_p : X → Fin m → ℝ}
    (hx : Continuous x) (hu : Continuous u) (hτ : Continuous τ_p) :
    Continuous (fun t ↦ M.portDrift (x t) (u t) (τ_p t)) :=
  ((M.continuous_closedDrift.comp hx).add
    (MetriplecticStructure.continuous_mulVec_pair (M.continuous_B.comp hx) hu)).add
    (MetriplecticStructure.continuous_mulVec_pair (M.continuous_A.comp hx) hτ)

/-- Continuity of `t ↦ M.portOutput (x t) (u t) (τ_p t)` for continuous curves `x, u, τ_p`. -/
theorem continuous_portOutput_comp {X : Type*} [TopologicalSpace X] {n m : ℕ}
    (M : PortMetriplecticStructure n m) {x : X → Fin n → ℝ} {u τ_p : X → Fin m → ℝ}
    (hx : Continuous x) (hu : Continuous u) (hτ : Continuous τ_p) :
    Continuous (fun t ↦ M.portOutput (x t) (u t) (τ_p t)) :=
  (((MetriplecticStructure.continuous_mulVec_pair
      (MetriplecticStructure.continuous_transpose_mat (M.continuous_B.comp hx))
      ((continuous_grad_of_contDiff_one M.contDiff_H).comp hx)).sub
    (MetriplecticStructure.continuous_mulVec_pair
      (MetriplecticStructure.continuous_transpose_mat (M.continuous_A.comp hx))
      ((continuous_grad_of_contDiff_one M.contDiff_S).comp hx))).sub
    (MetriplecticStructure.continuous_mulVec_pair (M.continuous_J_port.comp hx) hu)).sub
    (MetriplecticStructure.continuous_mulVec_pair (M.continuous_G_port.comp hx) hτ)

/-- Extended metriplectic drift evaluates to `(portDrift, -portOutput)`. -/
theorem extDrift_eq_joinVec {n m : ℕ} (M : PortMetriplecticStructure n m)
    (ξ : Fin (n + m) → ℝ) (u τ_p : Fin m → ℝ) :
    M.extJ ξ *ᵥ joinVec (Dynamics.grad M.H (fstVec ξ)) u +
      M.extG ξ *ᵥ joinVec (Dynamics.grad M.S (fstVec ξ)) τ_p =
      joinVec (M.portDrift (fstVec ξ) u τ_p) (-M.portOutput (fstVec ξ) u τ_p) := by
  rw [M.extJ_def, M.extG_def, blockMatrix_mulVec, blockMatrix_mulVec, joinVec_add]; congr 1
  · ext i; simp only [portDrift_def, MetriplecticStructure.closedDrift_def, Pi.add_apply]; ring
  · ext j
    simp only [Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, portOutput_def, Pi.sub_apply]; ring

/-- Noninteraction admissibility of mechanical input `u` and thermal input `τ_p` at state `x`. -/
def IsAdmissiblePortControl {n m : ℕ} (M : PortMetriplecticStructure n m)
    (x : Fin n → ℝ) (u τ_p : Fin m → ℝ) : Prop :=
  M.B x *ᵥ τ_p = 0 ∧ M.A x *ᵥ u = 0 ∧ M.portJ x *ᵥ τ_p = 0 ∧ M.portG x *ᵥ u = 0

/-- Definitional unfolding of `PortMetriplecticStructure.IsAdmissiblePortControl`. -/
theorem IsAdmissiblePortControl_def {n m : ℕ} (M : PortMetriplecticStructure n m)
    (x : Fin n → ℝ) (u τ_p : Fin m → ℝ) :
    M.IsAdmissiblePortControl x u τ_p ↔
      M.B x *ᵥ τ_p = 0 ∧ M.A x *ᵥ u = 0 ∧ M.portJ x *ᵥ τ_p = 0 ∧ M.portG x *ᵥ u = 0 := by rfl

/-- Zero port inputs `(0, 0)` are admissible at every state `x`. -/
@[simp] theorem isAdmissiblePortControl_zero {n m : ℕ} (M : PortMetriplecticStructure n m)
    (x : Fin n → ℝ) : M.IsAdmissiblePortControl x 0 0 := by simp [IsAdmissiblePortControl]

/-- Equivalence between extended block noninteraction and `IsAdmissiblePortControl`. -/
theorem ext_noninteraction_iff_admissible {n m : ℕ} (M : PortMetriplecticStructure n m)
    (ξ : Fin (n + m) → ℝ) (u τ_p : Fin m → ℝ) :
    (M.extJ ξ *ᵥ joinVec (Dynamics.grad M.S (fstVec ξ)) τ_p = 0 ∧
      M.extG ξ *ᵥ joinVec (Dynamics.grad M.H (fstVec ξ)) u = 0) ↔
      M.IsAdmissiblePortControl (fstVec ξ) u τ_p := by
  rw [extJ_def, extG_def, blockMatrix_mulVec, blockMatrix_mulVec, Matrix.neg_mulVec,
    M.noninteraction_J_S (fstVec ξ), M.strong_noninteraction_B_S (fstVec ξ),
    M.noninteraction_G_H (fstVec ξ), M.strong_noninteraction_A_H (fstVec ξ),
    zero_add, neg_zero, zero_add, zero_add, zero_add, ← joinVec_zero_zero,
    joinVec_inj, joinVec_inj, IsAdmissiblePortControl_def]; tauto

/-- First Law of Thermodynamics (power balance) for open port-metriplectic systems: along any state
trajectory of $\dot{x} = \mathrm{portDrift}(x, u, \tau_p)$ driven by admissible port controls
$(u, \tau_p)$, the rate of change of total energy $H$ equals the reversible port power supply
$y \cdot u$. -/
theorem hasDerivAt_energy_balance {n m : ℕ} (M : PortMetriplecticStructure n m)
    {xExt : ℝ → (Fin n → ℝ)} {u τ_p : Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt xExt (M.portDrift (xExt t) u τ_p) t)
    (hadm : M.IsAdmissiblePortControl (xExt t) u τ_p) :
    HasDerivAt (M.H ∘ xExt) (M.portOutput (xExt t) u τ_p ⬝ᵥ u) t := by
  obtain ⟨_, hAu, _, hGu⟩ := hadm
  refine (hasDerivAt_comp_grad M.contDiff_H hx).congr_deriv ?_
  have hdrift : Dynamics.grad M.H (xExt t) ⬝ᵥ M.portDrift (xExt t) u τ_p =
      ((M.B (xExt t))ᵀ *ᵥ Dynamics.grad M.H (xExt t)) ⬝ᵥ u := by
    rw [portDrift_def, dotProduct_add, dotProduct_add, M.grad_H_dot_closedDrift, zero_add,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, M.strong_noninteraction_A_H (xExt t), zero_dotProduct, add_zero]
  have hout : M.portOutput (xExt t) u τ_p ⬝ᵥ u =
      ((M.B (xExt t))ᵀ *ᵥ Dynamics.grad M.H (xExt t)) ⬝ᵥ u := by
    have hAS : ((M.A (xExt t))ᵀ *ᵥ Dynamics.grad M.S (xExt t)) ⬝ᵥ u = 0 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hAu, zero_dotProduct]
    have hJu : (M.portJ (xExt t) *ᵥ u) ⬝ᵥ u = 0 := by
      rw [dotProduct_comm]
      exact Dynamics.dotProduct_mulVec_self_of_transpose_eq_neg (M.skew_J_port (xExt t)) u
    have hGτ : (M.portG (xExt t) *ᵥ τ_p) ⬝ᵥ u = 0 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        M.transpose_G_port (xExt t), hGu, zero_dotProduct]
    rw [portOutput_def, sub_dotProduct, sub_dotProduct, sub_dotProduct, hAS, hJu, hGτ,
      sub_zero, sub_zero, sub_zero]
  rw [hdrift, hout]

/-- Second Law of Thermodynamics (Clausius--Duhem entropy inequality) for open port-metriplectic
systems: along any trajectory of $\dot{x} = \mathrm{portDrift}(x, u, \tau_p)$ with admissible port
controls $(u, \tau_p)$, the rate of change of entropy decomposes into the external thermal entropy
flux $y \cdot \tau_p$ plus the nonnegative extended dissipative quadratic form, yielding
$y \cdot \tau_p \le \dot{S}$. -/
theorem clausius_duhem_entropy_inequality {n m : ℕ} (M : PortMetriplecticStructure n m)
    {xExt : ℝ → (Fin n → ℝ)} {u τ_p : Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt xExt (M.portDrift (xExt t) u τ_p) t)
    (hadm : M.IsAdmissiblePortControl (xExt t) u τ_p) :
    HasDerivAt (M.S ∘ xExt)
        (M.portOutput (xExt t) u τ_p ⬝ᵥ τ_p +
          joinVec (Dynamics.grad M.S (xExt t)) τ_p ⬝ᵥ
            (M.extG (joinVec (xExt t) 0) *ᵥ joinVec (Dynamics.grad M.S (xExt t)) τ_p)) t ∧
      M.portOutput (xExt t) u τ_p ⬝ᵥ τ_p ≤ deriv (M.S ∘ xExt) t := by
  obtain ⟨hBτ, _, hJτ, _⟩ := hadm
  let x := xExt t
  have hAτ : Dynamics.grad M.S x ⬝ᵥ (M.A x *ᵥ τ_p) = τ_p ⬝ᵥ ((M.A x)ᵀ *ᵥ Dynamics.grad M.S x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hrate : Dynamics.grad M.S x ⬝ᵥ M.portDrift x u τ_p =
      M.portOutput x u τ_p ⬝ᵥ τ_p + joinVec (Dynamics.grad M.S x) τ_p ⬝ᵥ
        (M.extG (joinVec x 0) *ᵥ joinVec (Dynamics.grad M.S x) τ_p) := by
    have hdrift : Dynamics.grad M.S x ⬝ᵥ M.portDrift x u τ_p =
        Dynamics.grad M.S x ⬝ᵥ (M.G x *ᵥ Dynamics.grad M.S x) +
          τ_p ⬝ᵥ ((M.A x)ᵀ *ᵥ Dynamics.grad M.S x) := by
      rw [portDrift_def, dotProduct_add, dotProduct_add, M.grad_S_dot_closedDrift,
        Matrix.dotProduct_mulVec (Dynamics.grad M.S x) (M.B x), ← Matrix.mulVec_transpose,
        M.strong_noninteraction_B_S x, zero_dotProduct, add_zero, hAτ]
    have hout : M.portOutput x u τ_p ⬝ᵥ τ_p =
        -(τ_p ⬝ᵥ ((M.A x)ᵀ *ᵥ Dynamics.grad M.S x)) - τ_p ⬝ᵥ (M.portG x *ᵥ τ_p) := by
      have hBH : ((M.B x)ᵀ *ᵥ Dynamics.grad M.H x) ⬝ᵥ τ_p = 0 := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hBτ,
          zero_dotProduct]
      have hJu : (M.portJ x *ᵥ u) ⬝ᵥ τ_p = 0 := by
        rw [dotProduct_comm]
        exact Dynamics.dotProduct_mulVec_eq_zero_of_mulVec_eq_zero (M.skew_J_port x) hJτ u
      rw [portOutput_def, sub_dotProduct, sub_dotProduct, sub_dotProduct, hBH, hJu, zero_sub,
        sub_zero, dotProduct_comm ((M.A x)ᵀ *ᵥ Dynamics.grad M.S x),
        dotProduct_comm (M.portG x *ᵥ τ_p)]
    have hquad : joinVec (Dynamics.grad M.S x) τ_p ⬝ᵥ
        (M.extG (joinVec x 0) *ᵥ joinVec (Dynamics.grad M.S x) τ_p) =
        Dynamics.grad M.S x ⬝ᵥ (M.G x *ᵥ Dynamics.grad M.S x) +
          2 * (τ_p ⬝ᵥ ((M.A x)ᵀ *ᵥ Dynamics.grad M.S x)) + τ_p ⬝ᵥ (M.portG x *ᵥ τ_p) := by
      rw [extG_joinVec, blockMatrix_mulVec, dotProduct_joinVec, dotProduct_add, dotProduct_add, hAτ]
      ring
    rw [hdrift, hout, hquad]; ring
  have hd := (hasDerivAt_comp_grad M.contDiff_S hx).congr_deriv hrate
  refine ⟨hd, ?_⟩
  rw [hd.deriv]
  have hnonneg : 0 ≤ joinVec (Dynamics.grad M.S x) τ_p ⬝ᵥ
      (M.extG (joinVec x 0) *ᵥ joinVec (Dynamics.grad M.S x) τ_p) := by
    simpa [star_trivial, extG, fstVec_joinVec] using
      (M.posSemidef_extG x).dotProduct_mulVec_nonneg (joinVec (Dynamics.grad M.S x) τ_p)
  linarith

/-- Closed metriplectic behaviour sheaf $\mathfrak{B}_0$ of `M`, realizing the autonomous ODE
$\dot{x}(t) = J(x(t))\nabla H(x(t)) + G(x(t))\nabla S(x(t))$. -/
@[expose] noncomputable def closedMetriplecticSheaf {n m : ℕ} (M : PortMetriplecticStructure n m) :
    ContIntervalSheaf :=
  odeBehaviourSheaf n (fun p ↦ M.closedDrift p.2) (M.continuous_closedDrift.comp continuous_snd)

end PortMetriplecticStructure

/-! ### Enclosing metriplectic behaviour sheaf, closed embedding, and interface machine -/

/-- Section $(\xi, \vartheta, H_\alpha, S_\alpha)$ of the enclosing time-varying metriplectic
behaviour $\mathfrak{B}(\tau)$ with gauge-normalized port coordinate $\zeta(0) = 0$. -/
@[ext] structure EnclosingMetriplecticSection {n m : ℕ}
    (M : PortMetriplecticStructure n m) (τ : ContInterval) where
  /-- Extended state-and-port trajectory $\xi = (x, \zeta) : [0, \tau] \to \mathbb{R}^{n+m}$. -/
  traj : Set.Icc (0 : ℝ) τ.val → (Fin (n + m) → ℝ)
  /-- Time-reference shift parameter $\vartheta \in \mathbb{R}$. -/
  shiftTime : ℝ
  /-- Auxiliary time-varying Hamiltonian port potential $H_\alpha$. -/
  auxH : TimeVaryingPortPotential m τ
  /-- Auxiliary time-varying entropy port potential $S_\alpha$. -/
  auxS : TimeVaryingPortPotential m τ
  /-- Port-coordinate gauge normalization $\zeta(0) = 0$ at the left endpoint. -/
  port_zero_at_start : sndVec (traj ⟨0, le_refl 0, τ.nonneg⟩) = 0
  /-- Extended metriplectic ODE solution condition on $[0, \tau]$. -/
  isSol : IsC1TimeVaryingODESol (n + m) τ
    (fun p ↦ M.extJ p.2 *ᵥ
        joinVec (Dynamics.grad M.H (fstVec p.2)) (auxH.spatialGrad p.1 (sndVec p.2)) +
      M.extG p.2 *ᵥ
        joinVec (Dynamics.grad M.S (fstVec p.2)) (auxS.spatialGrad p.1 (sndVec p.2))) traj
  /-- Extended metriplectic block noninteraction along the trajectory. -/
  noninteraction : ∀ t : Set.Icc (0 : ℝ) τ.val,
    M.extJ (traj t) *ᵥ
        joinVec (Dynamics.grad M.S (fstVec (traj t))) (auxS.spatialGrad t (sndVec (traj t))) = 0 ∧
      M.extG (traj t) *ᵥ
        joinVec (Dynamics.grad M.H (fstVec (traj t))) (auxH.spatialGrad t (sndVec (traj t))) = 0

namespace EnclosingMetriplecticSection

/-- Pointwise extensionality for `EnclosingMetriplecticSection`. -/
theorem ext_apply {n m : ℕ} {M : PortMetriplecticStructure n m} {τ : ContInterval}
    {p q : EnclosingMetriplecticSection M τ} (htraj : ∀ t, p.traj t = q.traj t)
    (hϑ : p.shiftTime = q.shiftTime) (hH : p.auxH = q.auxH) (hS : p.auxS = q.auxS) : p = q :=
  EnclosingMetriplecticSection.ext (funext htraj) hϑ hH hS

/-- Continuity of the enclosing time-varying metriplectic vector field induced by `(auxH, auxS)`. -/
private theorem continuous_enclosingVecField {n m : ℕ} (M : PortMetriplecticStructure n m)
    {τ : ContInterval} (auxH auxS : TimeVaryingPortPotential m τ) :
    Continuous (fun p : Set.Icc (0 : ℝ) τ.val × (Fin (n + m) → ℝ) ↦
      M.extJ p.2 *ᵥ joinVec (Dynamics.grad M.H (fstVec p.2)) (auxH.spatialGrad p.1 (sndVec p.2)) +
        M.extG p.2 *ᵥ
          joinVec (Dynamics.grad M.S (fstVec p.2)) (auxS.spatialGrad p.1 (sndVec p.2))) := by
  have hg : Continuous (fun p : Set.Icc (0 : ℝ) τ.val × (Fin (n + m) → ℝ) ↦ (p.1, sndVec p.2)) :=
    continuous_fst.prodMk (Continuous.sndVec continuous_snd)
  exact (MetriplecticStructure.continuous_mulVec_pair (M.continuous_extJ.comp continuous_snd)
      (Continuous.joinVec
        ((continuous_grad_of_contDiff_one M.contDiff_H).comp (Continuous.fstVec continuous_snd))
        (auxH.continuous_spatialGrad.comp hg))).add
    (MetriplecticStructure.continuous_mulVec_pair (M.continuous_extG.comp continuous_snd)
      (Continuous.joinVec
        ((continuous_grad_of_contDiff_one M.contDiff_S).comp (Continuous.fstVec continuous_snd))
        (auxS.continuous_spatialGrad.comp hg)))

/-- Gauge offset `sndVec (p.traj ⟨s.offset, ...⟩)` used when restricting `p` along `s : τ₀ ⟶ τ₁`. -/
def gaugeOffset {n m : ℕ} {M : PortMetriplecticStructure n m} {τ₁ τ₀ : ContInterval}
    (s : τ₀ ⟶ τ₁) (p : EnclosingMetriplecticSection M τ₁) : Fin m → ℝ :=
  sndVec (p.traj ⟨s.offset, s.offset_nonneg, by linarith [s.offset_le, τ₀.nonneg]⟩)

/-- Gauge-normalized restriction of `EnclosingMetriplecticSection` along $s : \tau_0 \to \tau_1$. -/
@[expose] noncomputable def shift {n m : ℕ} {M : PortMetriplecticStructure n m}
    {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁) (p : EnclosingMetriplecticSection M τ₁) :
    EnclosingMetriplecticSection M τ₀ where
  traj t := p.traj ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩ - joinVec 0 (p.gaugeOffset s)
  shiftTime := p.shiftTime - s.offset
  auxH := p.auxH.shiftGauge s (p.gaugeOffset s)
  auxS := p.auxS.shiftGauge s (p.gaugeOffset s)
  port_zero_at_start := by simp [gaugeOffset]
  isSol := by
    obtain ⟨ε, hε, yExt, hC1, heq, hderiv⟩ := p.isSol.shift s
    let c := p.gaugeOffset s
    refine ⟨ε, hε, fun r ↦ yExt r - joinVec 0 c, hC1.sub contDiffOn_const,
      fun t ↦ congr_arg (fun v ↦ v - joinVec 0 c) (heq t), fun t ↦ ?_⟩
    let t' : Set.Icc (0 : ℝ) τ₁.val := ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩
    convert (hderiv t).sub_const (joinVec 0 c) using 1
    simp [PortMetriplecticStructure.extJ, PortMetriplecticStructure.extG, c, t',
      show fstVec (p.traj t' - joinVec 0 c) = fstVec (p.traj t') by simp]
  noninteraction t := by
    let c := p.gaugeOffset s
    let t' : Set.Icc (0 : ℝ) τ₁.val := ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩
    simpa [PortMetriplecticStructure.extJ, PortMetriplecticStructure.extG, c, t',
      show fstVec (p.traj t' - joinVec 0 c) = fstVec (p.traj t') by simp] using p.noninteraction t'

/-- Trajectory component of `EnclosingMetriplecticSection.shift`. -/
@[simp] theorem shift_traj {n m : ℕ} {M : PortMetriplecticStructure n m} {τ₁ τ₀ : ContInterval}
    (s : τ₀ ⟶ τ₁) (p : EnclosingMetriplecticSection M τ₁) (t : Set.Icc (0 : ℝ) τ₀.val) :
    (p.shift s).traj t =
      p.traj ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩ - joinVec 0 (p.gaugeOffset s) := rfl

/-- First block of `(p.shift s).traj` shifts purely by time translation. -/
theorem fstVec_shift_traj {n m : ℕ} {M : PortMetriplecticStructure n m}
    {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁) (p : EnclosingMetriplecticSection M τ₁)
    (t : Set.Icc (0 : ℝ) τ₀.val) :
    fstVec ((p.shift s).traj t) = fstVec (p.traj ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩) := by
  simp [shift_traj]

/-- Shift-time component of `EnclosingMetriplecticSection.shift`. -/
@[simp] theorem shift_shiftTime {n m : ℕ} {M : PortMetriplecticStructure n m} {τ₁ τ₀ : ContInterval}
    (s : τ₀ ⟶ τ₁) (p : EnclosingMetriplecticSection M τ₁) :
    (p.shift s).shiftTime = p.shiftTime - s.offset := rfl

/-- Auxiliary Hamiltonian potential of `EnclosingMetriplecticSection.shift`. -/
@[simp] theorem shift_auxH {n m : ℕ} {M : PortMetriplecticStructure n m} {τ₁ τ₀ : ContInterval}
    (s : τ₀ ⟶ τ₁) (p : EnclosingMetriplecticSection M τ₁) :
    (p.shift s).auxH = p.auxH.shiftGauge s (p.gaugeOffset s) := rfl

/-- Auxiliary entropy potential of `EnclosingMetriplecticSection.shift`. -/
@[simp] theorem shift_auxS {n m : ℕ} {M : PortMetriplecticStructure n m} {τ₁ τ₀ : ContInterval}
    (s : τ₀ ⟶ τ₁) (p : EnclosingMetriplecticSection M τ₁) :
    (p.shift s).auxS = p.auxS.shiftGauge s (p.gaugeOffset s) := rfl

/-- When `s.offset = 0`, `p.gaugeOffset s = 0` by `p.port_zero_at_start`. -/
theorem gaugeOffset_of_offset_eq_zero {n m : ℕ} {M : PortMetriplecticStructure n m}
    {τ₁ τ₀ : ContInterval} {s : τ₀ ⟶ τ₁} (hs : s.offset = 0)
    (p : EnclosingMetriplecticSection M τ₁) : p.gaugeOffset s = 0 := by
  have hpt : (⟨s.offset, s.offset_nonneg, by linarith [s.offset_le, τ₀.nonneg]⟩ :
      Set.Icc (0 : ℝ) τ₁.val) = ⟨0, le_refl 0, τ₁.nonneg⟩ := Subtype.ext hs
  rw [gaugeOffset, hpt, p.port_zero_at_start]

/-- Shifting an `EnclosingMetriplecticSection` along the identity morphism leaves it unchanged. -/
@[simp] theorem shift_id {n m : ℕ} {M : PortMetriplecticStructure n m} {τ : ContInterval}
    (p : EnclosingMetriplecticSection M τ) : p.shift (𝟙 τ) = p := by
  have hc : p.gaugeOffset (𝟙 τ) = 0 := p.gaugeOffset_of_offset_eq_zero rfl
  refine ext_apply (fun t ↦ ?_) (sub_zero p.shiftTime)
    (by rw [shift_auxH, hc, TimeVaryingPortPotential.shiftGauge_id])
    (by rw [shift_auxS, hc, TimeVaryingPortPotential.shiftGauge_id])
  rw [shift_traj, hc, joinVec_zero_zero, sub_zero]
  exact congr_arg p.traj (Subtype.ext (add_zero t.1))

/-- Shifting an `EnclosingMetriplecticSection` along a composite morphism acts contravariantly. -/
@[simp] theorem shift_comp {n m : ℕ} {M : PortMetriplecticStructure n m} {τ₂ τ₁ τ₀ : ContInterval}
    (f : τ₀ ⟶ τ₁) (g : τ₁ ⟶ τ₂) (p : EnclosingMetriplecticSection M τ₂) :
    p.shift (f ≫ g) = (p.shift g).shift f := by
  have hc_sum : (p.shift g).gaugeOffset f + p.gaugeOffset g = p.gaugeOffset (f ≫ g) := by
    rw [gaugeOffset, shift_traj, sndVec_sub, sndVec_joinVec, sub_add_cancel]
    exact congr_arg (fun t ↦ sndVec (p.traj t)) (Subtype.ext rfl)
  refine ext_apply (fun t ↦ ?_)
    (by change p.shiftTime - (f.offset + g.offset) = p.shiftTime - g.offset - f.offset; ring)
    (by rw [shift_auxH, shift_auxH, shift_auxH, TimeVaryingPortPotential.shiftGauge_comp, hc_sum])
    (by rw [shift_auxS, shift_auxS, shift_auxS, TimeVaryingPortPotential.shiftGauge_comp, hc_sum])
  rw [shift_traj, shift_traj, shift_traj]
  have hpt : (⟨t.1 + (f ≫ g).offset, (f ≫ g).add_offset_mem_Icc t.2⟩ : Set.Icc (0 : ℝ) τ₂.val) =
      ⟨t.1 + f.offset + g.offset, g.add_offset_mem_Icc (f.add_offset_mem_Icc t.2)⟩ :=
    Subtype.ext (add_assoc t.1 f.offset g.offset).symm
  rw [hpt, ← hc_sum, sub_sub, add_comm ((p.shift g).gaugeOffset f) (p.gaugeOffset g),
    joinVec_add, zero_add]

end EnclosingMetriplecticSection

namespace PortMetriplecticStructure

/-- Enclosing time-varying metriplectic behaviour sheaf $\mathfrak{B}$ of `M`. -/
@[expose] noncomputable def enclosingMetriplecticSheaf {n m : ℕ}
    (M : PortMetriplecticStructure n m) :
    ContIntervalSheaf where
  presheaf :=
    { obj := fun A ↦ EnclosingMetriplecticSection M A.unop
      map := fun s ↦ TypeCat.ofHom (EnclosingMetriplecticSection.shift s.unop)
      map_id := by intro A; apply TypeCat.homEquiv.injective; funext p; exact p.shift_id
      map_comp := by
        intro A B C s₁ s₂; apply TypeCat.homEquiv.injective; funext p
        exact p.shift_comp s₂.unop s₁.unop }
  isSheaf :=
    { locality := fun t τ h x y hleft hright ↦ by
        change x.shift (leftHom τ t h) = y.shift (leftHom τ t h) at hleft
        change x.shift (rightHom τ t h) = y.shift (rightHom τ t h) at hright
        have hϑ : x.shiftTime = y.shiftTime := by
          simpa using congr_arg EnclosingMetriplecticSection.shiftTime hleft
        have hcL_x := x.gaugeOffset_of_offset_eq_zero (leftHom_offset τ t h)
        have hcL_y := y.gaugeOffset_of_offset_eq_zero (leftHom_offset τ t h)
        have htraj_left : ∀ s : Set.Icc (0 : ℝ) τ.val,
            x.traj ⟨s.1, s.2.1, s.2.2.trans h⟩ = y.traj ⟨s.1, s.2.1, s.2.2.trans h⟩ := fun s ↦ by
          have hv := congr_arg (fun p : EnclosingMetriplecticSection M τ ↦ p.traj s) hleft
          simp only [EnclosingMetriplecticSection.shift_traj, hcL_x, hcL_y,
            joinVec_zero_zero, sub_zero] at hv
          rwa [(Subtype.ext (add_zero s.1) : (⟨s.1 + (leftHom τ t h).offset,
            (leftHom τ t h).add_offset_mem_Icc s.2⟩ : Set.Icc (0 : ℝ) t.val) =
            ⟨s.1, s.2.1, s.2.2.trans h⟩)] at hv
        let c : Fin m → ℝ := sndVec (x.traj ⟨τ.val, τ.nonneg, h⟩)
        have hcR_x : x.gaugeOffset (rightHom τ t h) = c :=
          congr_arg (fun r ↦ sndVec (x.traj r)) (Subtype.ext (rightHom_offset τ t h))
        have hcR_y : y.gaugeOffset (rightHom τ t h) = c :=
          (congr_arg (fun r ↦ sndVec (y.traj r)) (Subtype.ext (rightHom_offset τ t h))).trans
            (congr_arg sndVec (htraj_left ⟨τ.val, τ.nonneg, le_refl τ.val⟩).symm)
        refine EnclosingMetriplecticSection.ext_apply (fun s ↦ ?_) hϑ
          (TimeVaryingPortPotential.eq_of_shiftGauge_left_right h c
            (by simpa [hcL_x, hcL_y] using congr_arg EnclosingMetriplecticSection.auxH hleft)
            (by simpa [hcR_x, hcR_y] using congr_arg EnclosingMetriplecticSection.auxH hright))
          (TimeVaryingPortPotential.eq_of_shiftGauge_left_right h c
            (by simpa [hcL_x, hcL_y] using congr_arg EnclosingMetriplecticSection.auxS hleft)
            (by simpa [hcR_x, hcR_y] using congr_arg EnclosingMetriplecticSection.auxS hright))
        rcases le_total s.1 τ.val with hs | hs
        · exact htraj_left ⟨s.1, s.2.1, hs⟩
        · let sR : Set.Icc (0 : ℝ) (subInterval t τ h).val :=
            ⟨s.1 - τ.val, sub_nonneg.mpr hs, by simp [subInterval_val, s.2.2]⟩
          have hv := congr_arg
            (fun p : EnclosingMetriplecticSection M (subInterval t τ h) ↦ p.traj sR) hright
          simp only [EnclosingMetriplecticSection.shift_traj, hcR_x, hcR_y, sub_left_inj] at hv
          rwa [(Subtype.ext (by simp [sR, sub_add_cancel]) : (⟨sR.1 + (rightHom τ t h).offset,
            (rightHom τ t h).add_offset_mem_Icc sR.2⟩ : Set.Icc (0 : ℝ) t.val) = s)] at hv
      gluing := fun t τ h p₁ p₂ hcompat ↦ by
        change p₂.shift (startPtHom (subInterval t τ h)) = p₁.shift (endPtHom τ) at hcompat
        have hϑ : p₂.shiftTime = p₁.shiftTime - τ.val := by
          simpa using congr_arg EnclosingMetriplecticSection.shiftTime hcompat
        let c : Fin m → ℝ := sndVec (p₁.traj ⟨τ.val, τ.nonneg, le_refl τ.val⟩)
        have hc2 := p₂.gaugeOffset_of_offset_eq_zero (startPtHom_offset (subInterval t τ h))
        have hc1 : p₁.gaugeOffset (endPtHom τ) = c :=
          congr_arg (fun r ↦ sndVec (p₁.traj r)) (Subtype.ext (endPtHom_offset τ))
        obtain ⟨H₀, hH_left, hH_right⟩ :=
          TimeVaryingPortPotential.exists_glued h c p₁.auxH p₂.auxH
            (by simpa [hc2, hc1] using congr_arg EnclosingMetriplecticSection.auxH hcompat)
        obtain ⟨S₀, hS_left, hS_right⟩ :=
          TimeVaryingPortPotential.exists_glued h c p₁.auxS p₂.auxS
            (by simpa [hc2, hc1] using congr_arg EnclosingMetriplecticSection.auxS hcompat)
        have hmatch_traj : p₂.traj ⟨0, le_refl 0, (subInterval t τ h).nonneg⟩ + joinVec 0 c =
            p₁.traj ⟨τ.val, τ.nonneg, le_refl τ.val⟩ := by
          let z0 : Set.Icc (0 : ℝ) zeroInterval.val := ⟨0, le_refl 0, zeroInterval.nonneg⟩
          have hv := congr_arg
            (fun q : EnclosingMetriplecticSection M zeroInterval ↦ q.traj z0) hcompat
          simp only [EnclosingMetriplecticSection.shift_traj, hc2, hc1,
            joinVec_zero_zero, sub_zero] at hv
          have hL : (⟨z0.1 + (startPtHom (subInterval t τ h)).offset,
              (startPtHom (subInterval t τ h)).add_offset_mem_Icc z0.2⟩ :
              Set.Icc (0 : ℝ) (subInterval t τ h).val) =
              ⟨0, le_refl 0, (subInterval t τ h).nonneg⟩ := Subtype.ext (add_zero 0)
          have hR : (⟨z0.1 + (endPtHom τ).offset, (endPtHom τ).add_offset_mem_Icc z0.2⟩ :
              Set.Icc (0 : ℝ) τ.val) = ⟨τ.val, τ.nonneg, le_refl τ.val⟩ :=
            Subtype.ext (zero_add τ.val)
          rw [hL, hR] at hv; rw [hv, sub_add_cancel]
        have hgradL : ∀ {P : TimeVaryingPortPotential m t} {Q : TimeVaryingPortPotential m τ},
            P.shiftGauge (leftHom τ t h) 0 = Q → ∀ (s : Set.Icc (0 : ℝ) τ.val) (z : Fin m → ℝ),
              Q.spatialGrad s z = P.spatialGrad ⟨s.1, s.2.1, s.2.2.trans h⟩ z := by
          intro P Q hPQ s z
          have hg := congr_arg (fun R : TimeVaryingPortPotential m τ ↦ R.spatialGrad s z) hPQ.symm
          have hpt : (⟨s.1 + (leftHom τ t h).offset,
              (leftHom τ t h).add_offset_mem_Icc s.2⟩ : Set.Icc (0 : ℝ) t.val) =
              ⟨s.1, s.2.1, s.2.2.trans h⟩ := Subtype.ext (add_zero s.1)
          simpa only [TimeVaryingPortPotential.shiftGauge_spatialGrad, add_zero, hpt] using hg
        have hgradR : ∀ {P : TimeVaryingPortPotential m t}
            {Q : TimeVaryingPortPotential m (subInterval t τ h)},
            P.shiftGauge (rightHom τ t h) c = Q →
            ∀ (s : Set.Icc (0 : ℝ) (subInterval t τ h).val) (z : Fin m → ℝ),
              Q.spatialGrad s z =
                P.spatialGrad ⟨s.1 + τ.val, (rightHom τ t h).add_offset_mem_Icc s.2⟩ (z + c) := by
          intro P Q hPQ s z
          simpa only [TimeVaryingPortPotential.shiftGauge_spatialGrad, rightHom_offset] using
            congr_arg
              (fun R : TimeVaryingPortPotential m (subInterval t τ h) ↦ R.spatialGrad s z) hPQ.symm
        let F : Set.Icc (0 : ℝ) t.val × (Fin (n + m) → ℝ) → (Fin (n + m) → ℝ) := fun q ↦
          M.extJ q.2 *ᵥ joinVec (Dynamics.grad M.H (fstVec q.2)) (H₀.spatialGrad q.1 (sndVec q.2)) +
            M.extG q.2 *ᵥ joinVec (Dynamics.grad M.S (fstVec q.2)) (S₀.spatialGrad q.1 (sndVec q.2))
        have hp₁_sol : IsC1TimeVaryingODESol (n + m) τ
            (fun q ↦ F (⟨q.1.1, q.1.2.1, q.1.2.2.trans h⟩, q.2)) p₁.traj := by
          convert p₁.isSol using 1; funext q; dsimp [F]; rw [hgradL hH_left, hgradL hS_left]
        let ξ₂ : Set.Icc (0 : ℝ) (subInterval t τ h).val → (Fin (n + m) → ℝ) :=
          fun s ↦ p₂.traj s + joinVec 0 c
        have hp₂_sol : IsC1TimeVaryingODESol (n + m) (subInterval t τ h)
            (fun q ↦ F (⟨q.1.1 + τ.val, (rightHom τ t h).add_offset_mem_Icc q.1.2⟩, q.2)) ξ₂ := by
          obtain ⟨ε, hε, yExt, hC1, heq, hderiv⟩ := p₂.isSol
          refine ⟨ε, hε, fun r ↦ yExt r + joinVec 0 c, hC1.add contDiffOn_const,
            fun s ↦ congr_arg (fun v ↦ v + joinVec 0 c) (heq s), fun s ↦ ?_⟩
          have hf : fstVec (ξ₂ s) = fstVec (p₂.traj s) := by simp [ξ₂]
          have hsnd : sndVec (ξ₂ s) = sndVec (p₂.traj s) + c := by simp [ξ₂]
          convert (hderiv s).add_const (joinVec 0 c) using 1; dsimp [F]
          simp only [extJ_def, extG_def, hf, hsnd, ← hgradR hH_right, ← hgradR hS_right]
        obtain ⟨ξ₀, hξ₀_sol, hξ_left, hξ_right⟩ := gluing_c1_ode_with_target t τ h F
          (EnclosingMetriplecticSection.continuous_enclosingVecField M H₀ S₀)
          p₁.traj ξ₂ hp₁_sol hp₂_sol hmatch_traj
        have hξ₀_zero : sndVec (ξ₀ ⟨0, le_refl 0, t.nonneg⟩) = 0 := by
          have h0 := hξ_left ⟨0, le_refl 0, τ.nonneg⟩
          have hpt : (⟨(0 : ℝ) + (leftHom τ t h).offset,
              (leftHom τ t h).add_offset_mem_Icc ⟨le_refl 0, τ.nonneg⟩⟩ : Set.Icc (0 : ℝ) t.val) =
              ⟨0, le_refl 0, t.nonneg⟩ := Subtype.ext (add_zero 0)
          rw [hpt] at h0; rw [h0, p₁.port_zero_at_start]
        have hξ₀_nonint : ∀ s : Set.Icc (0 : ℝ) t.val,
            M.extJ (ξ₀ s) *ᵥ
                joinVec (Dynamics.grad M.S (fstVec (ξ₀ s))) (S₀.spatialGrad s (sndVec (ξ₀ s))) =
              0 ∧
              M.extG (ξ₀ s) *ᵥ
                joinVec (Dynamics.grad M.H (fstVec (ξ₀ s))) (H₀.spatialGrad s (sndVec (ξ₀ s))) =
              0 := fun s ↦ by
          rcases le_total s.1 τ.val with hs | hs
          · let sL : Set.Icc (0 : ℝ) τ.val := ⟨s.1, s.2.1, hs⟩
            have hpt : (⟨sL.1 + (leftHom τ t h).offset,
                (leftHom τ t h).add_offset_mem_Icc sL.2⟩ : Set.Icc (0 : ℝ) t.val) = s :=
              Subtype.ext (add_zero s.1)
            have hξs : ξ₀ s = p₁.traj sL := by rw [← hpt]; exact hξ_left sL
            have hs_eq : (⟨sL.1, sL.2.1, sL.2.2.trans h⟩ : Set.Icc (0 : ℝ) t.val) = s := rfl
            rw [hξs, ← hs_eq, ← hgradL hS_left, ← hgradL hH_left]; exact p₁.noninteraction sL
          · let sR : Set.Icc (0 : ℝ) (subInterval t τ h).val :=
              ⟨s.1 - τ.val, sub_nonneg.mpr hs, by simp [subInterval_val, s.2.2]⟩
            have hpt : (⟨sR.1 + (rightHom τ t h).offset,
                (rightHom τ t h).add_offset_mem_Icc sR.2⟩ : Set.Icc (0 : ℝ) t.val) = s :=
              Subtype.ext (by simp [sR, sub_add_cancel])
            have hξs : ξ₀ s = p₂.traj sR + joinVec 0 c := by rw [← hpt]; exact hξ_right sR
            have hs_eq : (⟨sR.1 + τ.val, (rightHom τ t h).add_offset_mem_Icc sR.2⟩ :
                Set.Icc (0 : ℝ) t.val) = s := hpt
            rw [extJ_def, extG_def, show fstVec (ξ₀ s) = fstVec (p₂.traj sR) by simp [hξs],
              show sndVec (ξ₀ s) = sndVec (p₂.traj sR) + c by simp [hξs], ← hs_eq,
              ← hgradR hS_right, ← hgradR hH_right]
            exact p₂.noninteraction sR
        let p₀ : EnclosingMetriplecticSection M t :=
          ⟨ξ₀, p₁.shiftTime, H₀, S₀, hξ₀_zero, hξ₀_sol, hξ₀_nonint⟩
        have hcL := p₀.gaugeOffset_of_offset_eq_zero (leftHom_offset τ t h)
        have hcR : p₀.gaugeOffset (rightHom τ t h) = c := by
          have hτ := hξ_left ⟨τ.val, τ.nonneg, le_refl τ.val⟩
          have hpt : (⟨τ.val + (leftHom τ t h).offset,
              (leftHom τ t h).add_offset_mem_Icc ⟨τ.nonneg, le_refl τ.val⟩⟩ :
              Set.Icc (0 : ℝ) t.val) =
              ⟨(rightHom τ t h).offset, (rightHom τ t h).offset_nonneg,
                by linarith [(rightHom τ t h).offset_le, (subInterval t τ h).nonneg]⟩ :=
            Subtype.ext (by simp)
          rw [EnclosingMetriplecticSection.gaugeOffset, ← hpt]; exact congr_arg sndVec hτ
        refine ⟨p₀, ?_, ?_⟩
        · change p₀.shift (leftHom τ t h) = p₁
          refine EnclosingMetriplecticSection.ext_apply (fun s ↦ ?_) (sub_zero p₁.shiftTime)
            (by simpa [hcL] using hH_left) (by simpa [hcL] using hS_left)
          rw [EnclosingMetriplecticSection.shift_traj, hcL, joinVec_zero_zero, sub_zero]
          exact hξ_left s
        · change p₀.shift (rightHom τ t h) = p₂
          refine EnclosingMetriplecticSection.ext_apply (fun s ↦ ?_) hϑ.symm
            (by simpa [hcR] using hH_right) (by simpa [hcR] using hS_right)
          rw [EnclosingMetriplecticSection.shift_traj, hcR]
          change ξ₀ ⟨s.1 + (rightHom τ t h).offset,
              (rightHom τ t h).add_offset_mem_Icc s.2⟩ - joinVec 0 c = p₂.traj s
          rw [hξ_right s]; simp [ξ₂] }

/-- Continuity of the trajectory of an `EnclosingMetriplecticSection`. -/
theorem continuous_traj_of_enclosing {n m : ℕ} {M : PortMetriplecticStructure n m}
    {τ : ContInterval} (p : EnclosingMetriplecticSection M τ) : Continuous p.traj := by
  obtain ⟨ε, hε, xExt, hC1, heq, _⟩ := p.isSol; exact IsC1CurveOn.continuous ⟨ε, hε, xExt, hC1, heq⟩

/-- Continuous port-output curve of an `EnclosingMetriplecticSection`. -/
@[expose] noncomputable def enclosingOutputCurve {n m : ℕ} (M : PortMetriplecticStructure n m)
    {τ : ContInterval} (p : EnclosingMetriplecticSection M τ) : ContCurve m τ where
  toFun t := M.portOutput (fstVec (p.traj t))
    (p.auxH.spatialGrad t (sndVec (p.traj t))) (p.auxS.spatialGrad t (sndVec (p.traj t)))
  continuous_toFun := by
    have hξ : Continuous p.traj := continuous_traj_of_enclosing p
    exact M.continuous_portOutput_comp (Continuous.fstVec hξ)
      (p.auxH.continuous_spatialGrad_comp (Continuous.sndVec hξ))
      (p.auxS.continuous_spatialGrad_comp (Continuous.sndVec hξ))

/-- Pointwise evaluation of `M.enclosingOutputCurve`. -/
@[simp] theorem enclosingOutputCurve_apply {n m : ℕ} (M : PortMetriplecticStructure n m)
    {τ : ContInterval} (p : EnclosingMetriplecticSection M τ) (t : Set.Icc (0 : ℝ) τ.val) :
    M.enclosingOutputCurve p t = M.portOutput (fstVec (p.traj t))
      (p.auxH.spatialGrad t (sndVec (p.traj t))) (p.auxS.spatialGrad t (sndVec (p.traj t))) := rfl

/-- Enclosing metriplectic interface continuous machine $\mathcal{M}_{\mathrm{int}} =
(\mathfrak{B}, \mathfrak{E}, \mathfrak{A}, \varphi)$. -/
@[expose] noncomputable def enclosingMetriplecticMachine {n m : ℕ}
    (M : PortMetriplecticStructure n m) :
    ContMachine :=
  ContMachine.ofProjections M.enclosingMetriplecticSheaf
    (contCurveSheaf m) ((contCurveSheaf m).prod (contCurveSheaf m))
    { natTrans :=
        { app := fun _ ↦ TypeCat.ofHom fun p ↦
            (p.auxH.spatialGradCurve ⟨fun t ↦ sndVec (p.traj t),
                Continuous.sndVec (continuous_traj_of_enclosing p)⟩,
             p.auxS.spatialGradCurve ⟨fun t ↦ sndVec (p.traj t),
                Continuous.sndVec (continuous_traj_of_enclosing p)⟩)
          naturality := fun {X _} r ↦ by
            ext (p : EnclosingMetriplecticSection M X.unop); let s := r.unop
            refine Prod.ext (ContCurve.ext_apply fun t ↦ ?_) (ContCurve.ext_apply fun t ↦ ?_)
            · change (p.shift s).auxH.spatialGrad t (sndVec ((p.shift s).traj t)) =
                p.auxH.spatialGrad ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩
                  (sndVec (p.traj ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩)); simp
            · change (p.shift s).auxS.spatialGrad t (sndVec ((p.shift s).traj t)) =
                p.auxS.spatialGrad ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩
                  (sndVec (p.traj ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩)); simp } }
    { natTrans :=
        { app := fun _ ↦ TypeCat.ofHom M.enclosingOutputCurve
          naturality := fun {X _} r ↦ by
            ext (p : EnclosingMetriplecticSection M X.unop); let s := r.unop
            refine ContCurve.ext_apply fun t ↦ ?_
            change M.enclosingOutputCurve (p.shift s) t = (M.enclosingOutputCurve p).shift s t
            dsimp [enclosingOutputCurve]; simp } }

/-- On any nondegenerate interval $0 < \tau$, the output port reading $\varphi_{\mathfrak{E}}(p)$
equals $-\frac{\mathrm{d}}{\mathrm{d}t}(p_2 \circ \xi)$ (`-derivWithin (sndVec ∘ ξExt) (Set.Icc 0
τ.val) t.1`) for every extension `ξExt` of `p.traj`. -/
theorem enclosingMetriplecticMachine_φE_eq_neg_derivWithin {n m : ℕ}
    (M : PortMetriplecticStructure n m) {τ : ContInterval} (hτ : 0 < τ.val)
    (p : EnclosingMetriplecticSection M τ) {ξExt : ℝ → (Fin (n + m) → ℝ)}
    (heq : ∀ s : Set.Icc (0 : ℝ) τ.val, ξExt s.1 = p.traj s) (t : Set.Icc (0 : ℝ) τ.val) :
    ContCurve.toFun (M.enclosingMetriplecticMachine.φE.app (op τ) p) t =
      -derivWithin (sndVec ∘ ξExt) (Set.Icc 0 τ.val) t.1 := by
  obtain ⟨ε, _, ξExt₀, _, heq₀, hderiv₀⟩ := p.isSol
  have hd := HasDerivAt.sndVec (hderiv₀ t)
  dsimp only at hd; rw [M.extDrift_eq_joinVec, sndVec_joinVec] at hd
  have hw : HasDerivWithinAt (sndVec ∘ ξExt) _ (Set.Icc 0 τ.val) t.1 :=
    hd.hasDerivWithinAt.congr
      (fun r hr ↦ by simp [Function.comp_apply, heq ⟨r, hr⟩, heq₀ ⟨r, hr⟩])
      (by simp [Function.comp_apply, heq t, heq₀ t])
  rw [hw.derivWithin (uniqueDiffOn_Icc hτ t.1 t.2), neg_neg]; rfl

/-- Auxiliary integrand curve
$w \mapsto -B(x(w))^\top\nabla H(x(w)) + A(x(w))^\top\nabla S(x(w))$ for $A : \mathfrak{B}_0
\hookrightarrow \mathfrak{B}$. -/
noncomputable def closedPortIntegrandCurve {n m : ℕ} (M : PortMetriplecticStructure n m)
    {τ : ContInterval} (p : ODEBehaviourSection n (fun q ↦ M.closedDrift q.2) τ) :
    ContCurve m τ where
  toFun w := -(M.B (p.curve w))ᵀ *ᵥ Dynamics.grad M.H (p.curve w) +
    (M.A (p.curve w))ᵀ *ᵥ Dynamics.grad M.S (p.curve w)
  continuous_toFun := by
    obtain ⟨ε, hε, xExt, hC1, heq, _⟩ := p.isSol
    have hx : Continuous p.curve := IsC1CurveOn.continuous ⟨ε, hε, xExt, hC1, heq⟩
    exact (MetriplecticStructure.continuous_mulVec_pair
      (MetriplecticStructure.continuous_transpose_mat (M.continuous_B.comp hx)).neg
      ((continuous_grad_of_contDiff_one M.contDiff_H).comp hx)).add
      (MetriplecticStructure.continuous_mulVec_pair
        (MetriplecticStructure.continuous_transpose_mat (M.continuous_A.comp hx))
        ((continuous_grad_of_contDiff_one M.contDiff_S).comp hx))

/-- Sectionwise closed-to-enclosing metriplectic embedding sending $(x, \vartheta)$ to
$((x, \int_0^\cdot (-B(x)^\top\nabla H(x) + A(x)^\top\nabla S(x))), \vartheta, 0, 0)$. -/
@[expose] noncomputable def closedToEnclosingSection {n m : ℕ} (M : PortMetriplecticStructure n m)
    {τ : ContInterval} (p : ODEBehaviourSection n (fun q ↦ M.closedDrift q.2) τ) :
    EnclosingMetriplecticSection M τ where
  traj t := joinVec (p.curve t) (antiderivCurve (M.closedPortIntegrandCurve p) t)
  shiftTime := p.shiftTime
  auxH := 0
  auxS := 0
  port_zero_at_start := by simp
  isSol := by
    rw [isC1TimeVaryingODESol_joinVec_iff]; refine ⟨?_, ?_⟩
    · convert (isODESolCurve_iff_isC1TimeVaryingODESol n
        (fun q : ℝ × (Fin n → ℝ) ↦ M.closedDrift q.2) τ p.curve p.shiftTime).mp p.isSol using 1
      funext q; rw [TimeVaryingPortPotential.zero_spatialGrad, M.extDrift_eq_joinVec]; simp
    · convert isC1TimeVaryingODESol_antiderivCurve (M.closedPortIntegrandCurve p) using 1
      funext q; rw [TimeVaryingPortPotential.zero_spatialGrad, M.extDrift_eq_joinVec,
        sndVec_joinVec, fstVec_joinVec]; ext j
      simp only [closedPortIntegrandCurve, ContCurve.mk_apply, portOutput_def, Matrix.mulVec_zero,
        sub_zero, Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring
  noninteraction _ := by
    rw [TimeVaryingPortPotential.zero_spatialGrad, M.ext_noninteraction_iff_admissible]
    exact M.isAdmissiblePortControl_zero _

/-- Closed-behaviour monomorphism $A : \mathfrak{B}_0 \hookrightarrow \mathfrak{B}$ with
$H_\alpha = 0$, $S_\alpha = 0$. -/
@[expose] noncomputable def closedToEnclosingMetriplecticEmb {n m : ℕ}
    (M : PortMetriplecticStructure n m) :
    M.closedMetriplecticSheaf ⟶ M.enclosingMetriplecticMachine.B where
  natTrans :=
    { app := fun X ↦ TypeCat.ofHom (M.closedToEnclosingSection (τ := X.unop))
      naturality := fun {X _} r ↦ by
        ext (p : ODEBehaviourSection n (fun q ↦ M.closedDrift q.2) X.unop); let s := r.unop
        change M.closedToEnclosingSection (p.shift s) = (M.closedToEnclosingSection p).shift s
        refine EnclosingMetriplecticSection.ext_apply (fun t ↦ ?_) rfl
          (by simp [closedToEnclosingSection]) (by simp [closedToEnclosingSection])
        dsimp [closedToEnclosingSection, EnclosingMetriplecticSection.shift,
          EnclosingMetriplecticSection.gaugeOffset]
        have hsh : (M.closedPortIntegrandCurve p).shift s =
            M.closedPortIntegrandCurve (p.shift s) := rfl
        rw [sndVec_joinVec, joinVec_sub, sub_zero, ← hsh, antiderivCurve_shift_sub] }

/-- `M.closedToEnclosingMetriplecticEmb` is a monomorphism in `ContIntervalSheaf`. -/
instance mono_closedToEnclosingMetriplecticEmb {n m : ℕ} (M : PortMetriplecticStructure n m) :
    CategoryTheory.Mono M.closedToEnclosingMetriplecticEmb := by
  rw [ContIntervalSheaf.mono_iff_injective]; intro τ p₁ p₂ heq
  change M.closedToEnclosingSection p₁ = M.closedToEnclosingSection p₂ at heq
  refine ODEBehaviourSection.ext_apply (fun t ↦ ?_)
    (congr_arg EnclosingMetriplecticSection.shiftTime heq)
  simpa [closedToEnclosingSection] using
    congr_arg (fun q : EnclosingMetriplecticSection M τ ↦ fstVec (q.traj t)) heq

end PortMetriplecticStructure

/-! ### Port-metriplectic continuous machine and port-controlled theorem -/

/-- Section $(x, u, \tau_p, \vartheta)$ of the port-metriplectic behaviour
$\widetilde{\mathfrak{B}}(\tau)$ satisfying `IsAdmissiblePortControl`. -/
@[ext] structure PortMetriplecticSection {n m : ℕ}
    (M : PortMetriplecticStructure n m) (τ : ContInterval) where
  /-- State trajectory $x : [0, \tau] \to \mathbb{R}^n$. -/
  state : Set.Icc (0 : ℝ) τ.val → (Fin n → ℝ)
  /-- Reversible port input curve $u \in \mathcal{C}([0, \tau], \mathbb{R}^m)$. -/
  controlH : ContCurve m τ
  /-- Irreversible port input curve $\tau_p \in \mathcal{C}([0, \tau], \mathbb{R}^m)$. -/
  controlS : ContCurve m τ
  /-- Time-reference shift parameter $\vartheta \in \mathbb{R}$. -/
  shiftTime : ℝ
  /-- Controlled metriplectic state ODE solution condition on $[0, \tau]$. -/
  isSol : IsC1TimeVaryingODESol n τ (fun q ↦ M.portDrift q.2 (controlH q.1) (controlS q.1)) state
  /-- Pointwise noninteraction admissibility of $(u(t), \tau_p(t))$ at $x(t)$. -/
  admissible : ∀ t : Set.Icc (0 : ℝ) τ.val,
    M.IsAdmissiblePortControl (state t) (controlH t) (controlS t)

namespace PortMetriplecticSection

/-- Pointwise extensionality for `PortMetriplecticSection`. -/
theorem ext_apply {n m : ℕ} {M : PortMetriplecticStructure n m} {τ : ContInterval}
    {p q : PortMetriplecticSection M τ} (hx : ∀ t, p.state t = q.state t)
    (hu : p.controlH = q.controlH) (hv : p.controlS = q.controlS)
    (hϑ : p.shiftTime = q.shiftTime) : p = q :=
  PortMetriplecticSection.ext (funext hx) hu hv hϑ

/-- Continuity of the state trajectory of a `PortMetriplecticSection`. -/
theorem continuous_state {n m : ℕ} {M : PortMetriplecticStructure n m} {τ : ContInterval}
    (p : PortMetriplecticSection M τ) : Continuous p.state := by
  obtain ⟨ε, hε, xExt, hC1, heq, _⟩ := p.isSol; exact IsC1CurveOn.continuous ⟨ε, hε, xExt, hC1, heq⟩

/-- Restriction of a `PortMetriplecticSection` along $s : \tau_0 \to \tau_1$ in $\mathbf{Int}$. -/
@[expose] def shift {n m : ℕ} {M : PortMetriplecticStructure n m} {τ₁ τ₀ : ContInterval}
    (s : τ₀ ⟶ τ₁) (p : PortMetriplecticSection M τ₁) : PortMetriplecticSection M τ₀ where
  state t := p.state ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩
  controlH := p.controlH.shift s
  controlS := p.controlS.shift s
  shiftTime := p.shiftTime - s.offset
  isSol := by exact p.isSol.shift s
  admissible t := by exact p.admissible ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩

/-- Shifting along `𝟙 τ` acts as the identity on `PortMetriplecticSection`. -/
@[simp] theorem shift_id {n m : ℕ} {M : PortMetriplecticStructure n m} {τ : ContInterval}
    (p : PortMetriplecticSection M τ) : p.shift (𝟙 τ) = p :=
  ext_apply (fun t ↦ congr_arg p.state (Subtype.ext (add_zero t.1)))
    p.controlH.shift_id p.controlS.shift_id (sub_zero p.shiftTime)

/-- Shifting along a composite morphism acts contravariantly on `PortMetriplecticSection`. -/
@[simp] theorem shift_comp {n m : ℕ} {M : PortMetriplecticStructure n m} {τ₂ τ₁ τ₀ : ContInterval}
    (f : τ₀ ⟶ τ₁) (g : τ₁ ⟶ τ₂) (p : PortMetriplecticSection M τ₂) :
    p.shift (f ≫ g) = (p.shift g).shift f :=
  ext_apply (fun t ↦ congr_arg p.state (Subtype.ext (add_assoc t.1 f.offset g.offset).symm))
    (p.controlH.shift_comp f g) (p.controlS.shift_comp f g)
    (by change p.shiftTime - (f.offset + g.offset) = p.shiftTime - g.offset - f.offset; ring)

end PortMetriplecticSection

namespace PortMetriplecticStructure

/-- Port-metriplectic behaviour sheaf $\widetilde{\mathfrak{B}}$ of `M`. -/
@[expose] noncomputable def portMetriplecticSheaf {n m : ℕ} (M : PortMetriplecticStructure n m) :
    ContIntervalSheaf where
  presheaf :=
    { obj := fun A ↦ PortMetriplecticSection M A.unop
      map := fun s ↦ TypeCat.ofHom (PortMetriplecticSection.shift s.unop)
      map_id := by intro A; apply TypeCat.homEquiv.injective; funext p; exact p.shift_id
      map_comp := by
        intro A B C s₁ s₂; apply TypeCat.homEquiv.injective; funext p
        exact p.shift_comp s₂.unop s₁.unop }
  isSheaf :=
    { locality := fun t τ h x y hleft hright ↦ by
        change x.shift (leftHom τ t h) = y.shift (leftHom τ t h) at hleft
        change x.shift (rightHom τ t h) = y.shift (rightHom τ t h) at hright
        refine PortMetriplecticSection.ext_apply (fun s ↦ ?_)
          ((contCurveSheaf m).isSheaf.locality t τ h x.controlH y.controlH
            (congr_arg PortMetriplecticSection.controlH hleft)
            (congr_arg PortMetriplecticSection.controlH hright))
          ((contCurveSheaf m).isSheaf.locality t τ h x.controlS y.controlS
            (congr_arg PortMetriplecticSection.controlS hleft)
            (congr_arg PortMetriplecticSection.controlS hright))
          (by simpa [PortMetriplecticSection.shift] using
            congr_arg PortMetriplecticSection.shiftTime hleft)
        rcases le_total s.1 τ.val with hs | hs
        · simpa [PortMetriplecticSection.shift] using
            congr_arg (fun p : PortMetriplecticSection M τ ↦ p.state ⟨s.1, s.2.1, hs⟩) hleft
        · let sR : Set.Icc (0 : ℝ) (subInterval t τ h).val :=
            ⟨s.1 - τ.val, sub_nonneg.mpr hs, by simp [subInterval_val, s.2.2]⟩
          have hv := congr_arg
            (fun p : PortMetriplecticSection M (subInterval t τ h) ↦ p.state sR) hright
          change x.state ⟨sR.1 + (rightHom τ t h).offset,
              (rightHom τ t h).add_offset_mem_Icc sR.2⟩ =
            y.state ⟨sR.1 + (rightHom τ t h).offset,
              (rightHom τ t h).add_offset_mem_Icc sR.2⟩ at hv
          rwa [(Subtype.ext (by simp [sR, sub_add_cancel]) : (⟨sR.1 + (rightHom τ t h).offset,
            (rightHom τ t h).add_offset_mem_Icc sR.2⟩ : Set.Icc (0 : ℝ) t.val) = s)] at hv
      gluing := fun t τ h p₁ p₂ hcompat ↦ by
        change p₂.shift (startPtHom (subInterval t τ h)) = p₁.shift (endPtHom τ) at hcompat
        have hϑ : p₂.shiftTime = p₁.shiftTime - τ.val := by
          simpa [PortMetriplecticSection.shift] using
            congr_arg PortMetriplecticSection.shiftTime hcompat
        let z0 : Set.Icc (0 : ℝ) zeroInterval.val := ⟨0, le_refl 0, zeroInterval.nonneg⟩
        have hL0 : (⟨z0.1 + (startPtHom (subInterval t τ h)).offset,
            (startPtHom (subInterval t τ h)).add_offset_mem_Icc z0.2⟩ :
            Set.Icc (0 : ℝ) (subInterval t τ h).val) =
            ⟨0, le_refl 0, (subInterval t τ h).nonneg⟩ := Subtype.ext (add_zero 0)
        have hR0 : (⟨z0.1 + (endPtHom τ).offset, (endPtHom τ).add_offset_mem_Icc z0.2⟩ :
            Set.Icc (0 : ℝ) τ.val) = ⟨τ.val, τ.nonneg, le_refl τ.val⟩ :=
          Subtype.ext (zero_add τ.val)
        obtain ⟨u₀, huL, huR⟩ := exists_glued_continuous_curve t τ h p₁.controlH p₂.controlH (by
          have hv := congr_arg
            (fun q : PortMetriplecticSection M zeroInterval ↦ q.controlH z0) hcompat
          change p₂.controlH ⟨z0.1 + (startPtHom (subInterval t τ h)).offset, _⟩ =
            p₁.controlH ⟨z0.1 + (endPtHom τ).offset, _⟩ at hv; rwa [hL0, hR0] at hv)
        obtain ⟨v₀, hvL, hvR⟩ := exists_glued_continuous_curve t τ h p₁.controlS p₂.controlS (by
          have hv := congr_arg
            (fun q : PortMetriplecticSection M zeroInterval ↦ q.controlS z0) hcompat
          change p₂.controlS ⟨z0.1 + (startPtHom (subInterval t τ h)).offset, _⟩ =
            p₁.controlS ⟨z0.1 + (endPtHom τ).offset, _⟩ at hv; rwa [hL0, hR0] at hv)
        have hmatch : p₂.state ⟨0, le_refl 0, (subInterval t τ h).nonneg⟩ =
            p₁.state ⟨τ.val, τ.nonneg, le_refl τ.val⟩ := by
          have hv := congr_arg (fun q : PortMetriplecticSection M zeroInterval ↦ q.state z0) hcompat
          change p₂.state ⟨z0.1 + (startPtHom (subInterval t τ h)).offset, _⟩ =
            p₁.state ⟨z0.1 + (endPtHom τ).offset, _⟩ at hv; rwa [hL0, hR0] at hv
        let F : Set.Icc (0 : ℝ) t.val × (Fin n → ℝ) → (Fin n → ℝ) :=
          fun q ↦ M.portDrift q.2 (u₀ q.1) (v₀ q.1)
        have hptL : ∀ {c₀ : ContCurve m t} {c₁ : ContCurve m τ},
            c₀.shift (leftHom τ t h) = c₁ → ∀ s : Set.Icc (0 : ℝ) τ.val,
              c₀ ⟨s.1, s.2.1, s.2.2.trans h⟩ = c₁ s := fun hL s ↦ by
          have hv := congr_arg (fun c : ContCurve m τ ↦ c s) hL
          rwa [ContCurve.shift_apply, (Subtype.ext (add_zero s.1) :
            (⟨s.1 + (leftHom τ t h).offset, (leftHom τ t h).add_offset_mem_Icc s.2⟩ :
              Set.Icc (0 : ℝ) t.val) = ⟨s.1, s.2.1, s.2.2.trans h⟩)] at hv
        have hptR : ∀ {c₀ : ContCurve m t} {c₂ : ContCurve m (subInterval t τ h)},
            c₀.shift (rightHom τ t h) = c₂ → ∀ s : Set.Icc (0 : ℝ) (subInterval t τ h).val,
              c₀ ⟨s.1 + τ.val, (rightHom τ t h).add_offset_mem_Icc s.2⟩ = c₂ s := fun hR s ↦ by
          simpa only [ContCurve.shift_apply, rightHom_offset] using
            congr_arg (fun c : ContCurve m (subInterval t τ h) ↦ c s) hR
        have hx₁ : IsC1TimeVaryingODESol n τ
            (fun q ↦ F (⟨q.1.1, q.1.2.1, q.1.2.2.trans h⟩, q.2)) p₁.state := by
          convert p₁.isSol using 1; funext q; dsimp [F]; rw [hptL huL q.1, hptL hvL q.1]
        have hx₂ : IsC1TimeVaryingODESol n (subInterval t τ h)
            (fun q ↦ F (⟨q.1.1 + τ.val, (rightHom τ t h).add_offset_mem_Icc q.1.2⟩, q.2))
            p₂.state := by
          convert p₂.isSol using 1; funext q; dsimp [F]; rw [hptR huR q.1, hptR hvR q.1]
        obtain ⟨x₀, hx₀, hxL, hxR⟩ := gluing_c1_ode_with_target t τ h F
          (M.continuous_portDrift_comp continuous_snd (u₀.continuous_toFun.comp continuous_fst)
            (v₀.continuous_toFun.comp continuous_fst))
          p₁.state p₂.state hx₁ hx₂ hmatch
        have hadm₀ : ∀ s : Set.Icc (0 : ℝ) t.val,
            M.IsAdmissiblePortControl (x₀ s) (u₀ s) (v₀ s) := fun s ↦ by
          rcases le_total s.1 τ.val with hs | hs
          · let sL : Set.Icc (0 : ℝ) τ.val := ⟨s.1, s.2.1, hs⟩
            have hpt : (⟨sL.1 + (leftHom τ t h).offset,
                (leftHom τ t h).add_offset_mem_Icc sL.2⟩ : Set.Icc (0 : ℝ) t.val) = s :=
              Subtype.ext (add_zero s.1)
            have hs_eq : (⟨sL.1, sL.2.1, sL.2.2.trans h⟩ : Set.Icc (0 : ℝ) t.val) = s := rfl
            rw [← hpt, hxL sL, hpt, ← hs_eq, hptL huL sL, hptL hvL sL]; exact p₁.admissible sL
          · let sR : Set.Icc (0 : ℝ) (subInterval t τ h).val :=
              ⟨s.1 - τ.val, sub_nonneg.mpr hs, by simp [subInterval_val, s.2.2]⟩
            have hpt : (⟨sR.1 + (rightHom τ t h).offset,
                (rightHom τ t h).add_offset_mem_Icc sR.2⟩ : Set.Icc (0 : ℝ) t.val) = s :=
              Subtype.ext (by simp [sR, sub_add_cancel])
            have hs_eq : (⟨sR.1 + τ.val, (rightHom τ t h).add_offset_mem_Icc sR.2⟩ :
                Set.Icc (0 : ℝ) t.val) = s := hpt
            rw [← hpt, hxR sR, hpt, ← hs_eq, hptR huR sR, hptR hvR sR]; exact p₂.admissible sR
        exact ⟨⟨x₀, u₀, v₀, p₁.shiftTime, hx₀, hadm₀⟩,
          PortMetriplecticSection.ext_apply hxL huL hvL (sub_zero p₁.shiftTime),
          PortMetriplecticSection.ext_apply hxR huR hvR hϑ.symm⟩ }

/-- Continuous collocated output curve of a `PortMetriplecticSection`. -/
@[expose] noncomputable def portSectionOutputCurve {n m : ℕ} (M : PortMetriplecticStructure n m)
    {τ : ContInterval} (p : PortMetriplecticSection M τ) : ContCurve m τ where
  toFun t := M.portOutput (p.state t) (p.controlH t) (p.controlS t)
  continuous_toFun :=
    M.continuous_portOutput_comp p.continuous_state p.controlH.continuous_toFun
      p.controlS.continuous_toFun

/-- Port-metriplectic continuous machine $\widetilde{\mathcal{M}} =
(\widetilde{\mathfrak{B}}, \mathfrak{E}, \mathfrak{A}, \widetilde{\varphi})$. -/
@[expose] noncomputable def portMetriplecticMachine {n m : ℕ}
    (M : PortMetriplecticStructure n m) :
    ContMachine :=
  ContMachine.ofProjections M.portMetriplecticSheaf
    (contCurveSheaf m) ((contCurveSheaf m).prod (contCurveSheaf m))
    { natTrans := { app := fun _ ↦ TypeCat.ofHom fun p ↦ (p.controlH, p.controlS)
                    naturality := fun {_ _} _ ↦ rfl } }
    { natTrans := { app := fun _ ↦ TypeCat.ofHom M.portSectionOutputCurve
                    naturality := fun {_ _} _ ↦ by ext p; exact ContCurve.ext_apply fun _ ↦ rfl } }

/-- Sectionwise embedding $\Xi_0 : \widetilde{\mathfrak{B}}(\tau) \to \mathfrak{B}(\tau)$ with
linear port potentials $H_\alpha = u^\top \zeta$, $S_\alpha = \tau_p^\top \zeta$ and port
coordinate $\zeta = -\int_0^\cdot y(w)\,\mathrm{d}w$. -/
@[expose] noncomputable def portToEnclosingSection {n m : ℕ} (M : PortMetriplecticStructure n m)
    {τ : ContInterval} (p : PortMetriplecticSection M τ) : EnclosingMetriplecticSection M τ where
  traj t := joinVec (p.state t) (-antiderivCurve (M.portSectionOutputCurve p) t)
  shiftTime := p.shiftTime
  auxH := linearPortPotential p.controlH
  auxS := linearPortPotential p.controlS
  port_zero_at_start := by simp
  isSol := by
    rw [isC1TimeVaryingODESol_joinVec_iff]; refine ⟨?_, ?_⟩
    · convert p.isSol using 1; funext q
      rw [linearPortPotential_spatialGrad, linearPortPotential_spatialGrad, M.extDrift_eq_joinVec]
      simp
    · convert isC1TimeVaryingODESol_neg_antiderivCurve (M.portSectionOutputCurve p) using 1
      funext q
      rw [linearPortPotential_spatialGrad, linearPortPotential_spatialGrad, M.extDrift_eq_joinVec,
        sndVec_joinVec, fstVec_joinVec]; rfl
  noninteraction t := by
    rw [linearPortPotential_spatialGrad, linearPortPotential_spatialGrad,
      M.ext_noninteraction_iff_admissible, fstVec_joinVec]
    exact p.admissible t

/-- Sheaf monomorphism $\Xi_0 : \widetilde{\mathfrak{B}} \hookrightarrow \mathfrak{B}$. -/
@[expose] noncomputable def portToEnclosingSheafHom {n m : ℕ}
    (M : PortMetriplecticStructure n m) :
    M.portMetriplecticSheaf ⟶ M.enclosingMetriplecticSheaf where
  natTrans :=
    { app := fun X ↦ TypeCat.ofHom (M.portToEnclosingSection (τ := X.unop))
      naturality := fun {X _} r ↦ by
        ext (p : PortMetriplecticSection M X.unop); let s := r.unop
        change M.portToEnclosingSection (p.shift s) = (M.portToEnclosingSection p).shift s
        refine EnclosingMetriplecticSection.ext_apply (fun t ↦ ?_) rfl
          (by simp [portToEnclosingSection, PortMetriplecticSection.shift])
          (by simp [portToEnclosingSection, PortMetriplecticSection.shift])
        rw [EnclosingMetriplecticSection.shift_traj, EnclosingMetriplecticSection.gaugeOffset]
        dsimp only [portToEnclosingSection]
        have hst : (p.shift s).state t = p.state ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩ := rfl
        have hsh : (M.portSectionOutputCurve p).shift s =
            M.portSectionOutputCurve (p.shift s) := rfl
        rw [hst, sndVec_joinVec, joinVec_sub, sub_zero, sub_neg_eq_add, ← hsh,
          ← antiderivCurve_shift_sub, neg_sub, sub_eq_neg_add] }

/-- `M.portToEnclosingSheafHom` is a monomorphism in `ContIntervalSheaf`. -/
instance mono_portToEnclosingSheafHom {n m : ℕ} (M : PortMetriplecticStructure n m) :
    CategoryTheory.Mono M.portToEnclosingSheafHom := by
  rw [ContIntervalSheaf.mono_iff_injective]; intro τ p₁ p₂ heq
  change M.portToEnclosingSection p₁ = M.portToEnclosingSection p₂ at heq
  refine PortMetriplecticSection.ext_apply (fun t ↦ ?_)
    (linearPortPotential_injective (congr_arg EnclosingMetriplecticSection.auxH heq))
    (linearPortPotential_injective (congr_arg EnclosingMetriplecticSection.auxS heq))
    (congr_arg EnclosingMetriplecticSection.shiftTime heq)
  have ht := congr_arg (fun q : EnclosingMetriplecticSection M τ ↦ fstVec (q.traj t)) heq
  dsimp only [portToEnclosingSection] at ht; rwa [fstVec_joinVec, fstVec_joinVec] at ht

/-- Direct continuous-machine monomorphism $\Xi : \widetilde{\mathcal{M}} \hookrightarrow
\mathcal{M}_{\mathrm{int}}$. -/
@[expose] noncomputable def portToEnclosingHom {n m : ℕ} (M : PortMetriplecticStructure n m) :
    M.portMetriplecticMachine ⟶ M.enclosingMetriplecticMachine :=
  ContMachineHom.direct M.portToEnclosingSheafHom
    (𝟙 M.portMetriplecticMachine.E) (𝟙 M.portMetriplecticMachine.A)
    (by ext τ (p : PortMetriplecticSection M τ); refine ContCurve.ext_apply fun t ↦ ?_
        change M.enclosingOutputCurve (M.portToEnclosingSection p) t = M.portSectionOutputCurve p t
        dsimp only [enclosingOutputCurve, portToEnclosingSection, portSectionOutputCurve]
        rw [fstVec_joinVec, linearPortPotential_spatialGrad, linearPortPotential_spatialGrad])
    (by ext τ (p : PortMetriplecticSection M τ)
        exact Prod.ext (ContCurve.ext_apply fun t ↦ linearPortPotential_spatialGrad p.controlH t _)
          (ContCurve.ext_apply fun t ↦ linearPortPotential_spatialGrad p.controlS t _))

/-- Embedding a closed metriplectic section $(x, \vartheta)$ into $\widetilde{\mathfrak{B}}(\tau)$
with zero port controls $(0, 0)$. -/
@[expose] def closedToPortSection {n m : ℕ} (M : PortMetriplecticStructure n m) {τ : ContInterval}
    (p : ODEBehaviourSection n (fun q ↦ M.closedDrift q.2) τ) : PortMetriplecticSection M τ where
  state := p.curve
  controlH := 0
  controlS := 0
  shiftTime := p.shiftTime
  isSol := by
    convert (isODESolCurve_iff_isC1TimeVaryingODESol n
      (fun q : ℝ × (Fin n → ℝ) ↦ M.closedDrift q.2) τ p.curve p.shiftTime).mp p.isSol using 1
    funext q; exact M.portDrift_zero_zero q.2
  admissible t := M.isAdmissiblePortControl_zero (p.curve t)

/-- Sheaf monomorphism embedding `M.closedMetriplecticSheaf` into `M.portMetriplecticSheaf`. -/
@[expose] def closedToPortSheafHom {n m : ℕ} (M : PortMetriplecticStructure n m) :
    M.closedMetriplecticSheaf ⟶ M.portMetriplecticSheaf where
  natTrans := { app := fun X ↦ TypeCat.ofHom (M.closedToPortSection (τ := X.unop))
                naturality := fun {_ _} _ ↦ by
                  ext p; exact PortMetriplecticSection.ext_apply (fun _ ↦ rfl)
                    (ContCurve.ext_apply fun _ ↦ rfl) (ContCurve.ext_apply fun _ ↦ rfl) rfl }

/-- `M.closedToPortSheafHom` is a monomorphism in `ContIntervalSheaf`. -/
instance mono_closedToPortSheafHom {n m : ℕ} (M : PortMetriplecticStructure n m) :
    CategoryTheory.Mono M.closedToPortSheafHom := by
  rw [ContIntervalSheaf.mono_iff_injective]; intro τ p₁ p₂ heq
  change M.closedToPortSection p₁ = M.closedToPortSection p₂ at heq
  exact ODEBehaviourSection.ext_apply
    (fun t ↦ congr_fun (congr_arg PortMetriplecticSection.state heq) t)
    (congr_arg PortMetriplecticSection.shiftTime heq)

/-- Constant zero-control morphism $\underline{\{*\}} \hookrightarrow \mathfrak{A}$. -/
private def zeroControlPairHom (m : ℕ) :
    constSheaf PUnit ⟶ (contCurveSheaf m).prod (contCurveSheaf m) where
  natTrans :=
    { app := fun X ↦ TypeCat.ofHom fun _ ↦ ((0 : ContCurve m X.unop), (0 : ContCurve m X.unop))
      naturality := fun {_ _} _ ↦ by
        ext _; exact Prod.ext (ContCurve.ext_apply fun _ ↦ rfl) (ContCurve.ext_apply fun _ ↦ rfl) }

/-- Every port-metriplectic continuous machine $\widetilde{\mathcal{M}}$ is a port-controlled
metriplectic system for $\mathfrak{B}_0$ with enclosing interface $(\mathcal{M}_{\mathrm{int}}, A)$.
-/
theorem isPortControlledSystem {n m : ℕ} (M : PortMetriplecticStructure n m) :
    IsPortControlledSystem M.closedMetriplecticSheaf
      M.closedToEnclosingMetriplecticEmb M.portMetriplecticMachine := by
  let φA₀ : M.closedMetriplecticSheaf ⟶ contCurveSheaf m :=
    M.closedToPortSheafHom ≫ M.portMetriplecticMachine.φE
  have hη_mono : CategoryTheory.Mono (zeroControlPairHom m) := by
    rw [ContIntervalSheaf.mono_iff_injective]; intro _ u₁ u₂ _; exact PUnit.ext u₁ u₂
  have hid1 : CategoryTheory.Mono (𝟙 (contCurveSheaf m)) := by
    rw [ContIntervalSheaf.mono_iff_injective]; intro _ _ _ h; exact h
  have hid2 : CategoryTheory.Mono (𝟙 ((contCurveSheaf m).prod (contCurveSheaf m))) := by
    rw [ContIntervalSheaf.mono_iff_injective]; intro _ _ _ h; exact h
  let Ψ : ContMachine.ofProjections M.closedMetriplecticSheaf (constSheaf PUnit)
      (contCurveSheaf m) φA₀ (constPUnitHom M.closedMetriplecticSheaf) ⟶
      M.portMetriplecticMachine :=
    ContMachineHom.swapped M.closedToPortSheafHom (zeroControlPairHom m) (𝟙 (contCurveSheaf m))
      (by ext τ p; exact Prod.ext (ContCurve.ext_apply fun _ ↦ rfl)
            (ContCurve.ext_apply fun _ ↦ rfl))
      (CategoryTheory.Category.comp_id φA₀).symm
  refine IsPortControlledSystem.mk_of_punit (contCurveSheaf m) φA₀ Ψ M.portToEnclosingHom ?_
    ((ContMachine.mono_swapped_iff _ _ _ _ _).mpr ⟨M.mono_closedToPortSheafHom, hη_mono, hid1⟩)
    ((ContMachine.mono_direct_iff _ _ _ _ _).mpr ⟨M.mono_portToEnclosingSheafHom, hid1, hid2⟩)
  change (M.closedToPortSheafHom ≫ M.portToEnclosingSheafHom :
      M.closedMetriplecticSheaf ⟶ M.enclosingMetriplecticSheaf) = M.closedToEnclosingMetriplecticEmb
  refine ContIntervalSheaf.hom_ext fun τ p ↦ ?_
  rw [ContIntervalSheaf.comp_app_apply]
  change M.portToEnclosingSection (M.closedToPortSection p) = M.closedToEnclosingSection p
  refine EnclosingMetriplecticSection.ext_apply (fun t ↦ ?_) rfl
    (by simp [portToEnclosingSection, closedToPortSection, closedToEnclosingSection])
    (by simp [portToEnclosingSection, closedToPortSection, closedToEnclosingSection])
  dsimp only [portToEnclosingSection, closedToEnclosingSection]
  have hcurv : -M.portSectionOutputCurve (M.closedToPortSection p) =
      M.closedPortIntegrandCurve p := by
    refine ContCurve.ext_apply fun w ↦ ?_; ext j
    have h0 : (0 : ContCurve m τ) w = 0 := rfl
    change -(M.portOutput (p.curve w) ((0 : ContCurve m τ) w) ((0 : ContCurve m τ) w) j) =
      (-(M.B (p.curve w))ᵀ *ᵥ Dynamics.grad M.H (p.curve w) +
        (M.A (p.curve w))ᵀ *ᵥ Dynamics.grad M.S (p.curve w)) j
    rw [h0]; simp only [portOutput_def, Matrix.mulVec_zero, sub_zero, Matrix.neg_mulVec,
      Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.zero_apply]; ring
  rw [← hcurv, antiderivCurve_neg, Pi.neg_apply]; rfl

end PortMetriplecticStructure

/-! ### Strong-noninteraction counterexample and thermo-mechanical oscillator witness -/

/-- Coordinate evaluation of `Dynamics.grad` from an explicit Fréchet derivative. -/
theorem grad_eq_of_hasFDerivAt {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {L : (Fin n → ℝ) →L[ℝ] ℝ} {x : Fin n → ℝ} (hd : HasFDerivAt f L x) :
    Dynamics.grad f x = fun i ↦ L (Pi.single i 1) := by
  ext i; rw [Dynamics.grad_apply, Dynamics.partialDeriv_apply, hd.fderiv]

/-- Fréchet derivative of a half-square coordinate potential `y ↦ (1 / 2) * (y k * y k)`. -/
theorem hasFDerivAt_half_sq_coord {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * (y k * y k))
      ((1 / 2 : ℝ) • ((x k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k +
        (x k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k)) x :=
  ((hasFDerivAt_apply (𝕜 := ℝ) k x).mul (hasFDerivAt_apply (𝕜 := ℝ) k x)).const_mul (1 / 2 : ℝ)

/-- Smoothness ($C^1$) of a half-square coordinate potential `y ↦ (1 / 2) * (y k * y k)`. -/
theorem contDiff_half_sq_coord {n : ℕ} (k : Fin n) :
    ContDiff ℝ 1 (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * (y k * y k)) :=
  contDiff_const.mul
    ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) k).mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) k))

/-- Without strong noninteraction $B^\top\nabla S = 0$, $A^\top\nabla H = 0$, a genuine closed
`MetriplecticStructure` with continuous skew $\widetilde{J}$ and positive semidefinite
$\mathcal{G}$ admits a closed trajectory $x(t) = e^t$ on $[0, 1]$ whose zero-potential extension
violates $\mathcal{J}(x(0), 0)\nabla(S \oplus 0)(x(0), 0) = 0$. -/
theorem strong_noninteraction_necessary_for_closed_embedding :
    ∃ (M₀ : MetriplecticStructure 1)
      (B A J_port G_port : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ)
      (p₀ : ODEBehaviourSection 1 (fun q ↦ M₀.closedDrift q.2) ⟨1, zero_le_one⟩),
      Continuous B ∧ Continuous A ∧ Continuous J_port ∧ Continuous G_port ∧
      (∀ x, (J_port x)ᵀ = -J_port x) ∧
      (∀ x, (blockMatrix (M₀.G x) (A x) (A x)ᵀ (G_port x)).PosSemidef) ∧
      let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_refl 0, zero_le_one⟩
      blockMatrix (M₀.J (p₀.curve t₀)) (B (p₀.curve t₀))
        (-(B (p₀.curve t₀))ᵀ) (J_port (p₀.curve t₀)) *ᵥ
        joinVec (Dynamics.grad M₀.S (p₀.curve t₀)) 0 ≠ 0 := by
  have hgrad0 : Dynamics.grad (fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) = 0 := by
    ext x i; rw [grad_eq_of_hasFDerivAt (hasFDerivAt_const (0 : ℝ) x)]; simp
  have hgradS : ∀ x : Fin 1 → ℝ,
      Dynamics.grad (fun y : Fin 1 → ℝ ↦ (1 / 2 : ℝ) * (y 0 * y 0)) x = x := fun x ↦ by
    rw [grad_eq_of_hasFDerivAt (hasFDerivAt_half_sq_coord 0 x)]; ext i; fin_cases i; simp; ring
  have hpsd1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨Matrix.transpose_one, fun v ↦ ?_⟩
    simp [dotProduct, Matrix.mulVec, star_trivial, mul_self_nonneg]
  let M₀ : MetriplecticStructure 1 :=
    ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, fun y ↦ (1 / 2 : ℝ) * (y 0 * y 0), continuous_const,
      continuous_const, contDiff_const, contDiff_half_sq_coord 0, fun _ ↦ by simp, fun _ ↦ hpsd1,
      fun _ ↦ by simp, fun _ ↦ by simp [hgrad0]⟩
  let p₀ : ODEBehaviourSection 1 (fun q ↦ M₀.closedDrift q.2) ⟨1, zero_le_one⟩ :=
    ⟨fun t _ ↦ Real.exp t.1, 0, 1, zero_lt_one, fun r _ ↦ Real.exp r,
      contDiffOn_pi.mpr fun _ ↦ Real.contDiff_exp.contDiffOn, fun _ ↦ rfl, fun t ↦ by
        have hdr : ∀ i : Fin 1, M₀.closedDrift (fun _ ↦ Real.exp t.1) i = Real.exp t.1 := fun i ↦ by
          fin_cases i; dsimp only [M₀, MetriplecticStructure.closedDrift]; rw [hgrad0, hgradS]; simp
        refine hasDerivAt_pi.mpr fun i ↦ ?_
        dsimp only; rw [hdr i]; exact Real.hasDerivAt_exp t.1⟩
  refine ⟨M₀, fun _ ↦ 1, 0, 0, 0, p₀, continuous_const, continuous_const, continuous_const,
    continuous_const, fun _ ↦ by simp, fun _ ↦ blockMatrix_posSemidef_zero hpsd1, ?_⟩
  dsimp only; intro hzero
  have hv := congr_fun hzero (Fin.natAdd 1 0)
  dsimp only [M₀, p₀] at hv
  rw [hgradS, blockMatrix_mulVec, joinVec_natAdd] at hv
  simp [Matrix.mulVec, dotProduct] at hv

/-- Gradient of $H(x) = \frac{1}{2}(x_0^2 + x_1^2)$ on $\mathbb{R}^3$. -/
theorem grad_oscH (x : Fin 3 → ℝ) :
    Dynamics.grad (fun y : Fin 3 → ℝ ↦
      (1 / 2 : ℝ) * (y 0 * y 0) + (1 / 2 : ℝ) * (y 1 * y 1)) x = ![x 0, x 1, 0] := by
  change Dynamics.grad ((fun y : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * (y 0 * y 0)) +
    fun y ↦ (1 / 2 : ℝ) * (y 1 * y 1)) x = ![x 0, x 1, 0]
  rw [grad_eq_of_hasFDerivAt ((hasFDerivAt_half_sq_coord 0 x).add (hasFDerivAt_half_sq_coord 1 x))]
  ext i; fin_cases i <;> simp <;> ring

/-- Gradient of $S(x) = -\frac{1}{2} x_2^2$ on $\mathbb{R}^3$. -/
theorem grad_oscS (x : Fin 3 → ℝ) :
    Dynamics.grad (fun y : Fin 3 → ℝ ↦ -((1 / 2 : ℝ) * (y 2 * y 2))) x = ![0, 0, -(x 2)] := by
  change Dynamics.grad (-(fun y : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * (y 2 * y 2))) x = ![0, 0, -(x 2)]
  rw [grad_eq_of_hasFDerivAt (hasFDerivAt_half_sq_coord 2 x).neg]
  ext i; fin_cases i; · simp
  · simp
  · simp; ring

/-- Non-degenerate 3-state, 2-port thermo-mechanical oscillator `PortMetriplecticStructure 3 2`
with $H(x) = \frac{1}{2}(q^2 + p^2)$, $S(x) = -\frac{1}{2}\theta^2$, mechanical port $B$, and
thermal port $(A, \widetilde{G})$. -/
noncomputable def thermoMechanicalOscillator : PortMetriplecticStructure 3 2 where
  J _ := !![0, 1, 0; -1, 0, 0; 0, 0, 0]
  G _ := !![0, 0, 0; 0, 0, 0; 0, 0, 1]
  H y := (1 / 2 : ℝ) * (y 0 * y 0) + (1 / 2 : ℝ) * (y 1 * y 1)
  S y := -((1 / 2 : ℝ) * (y 2 * y 2))
  B _ := !![0, 0; 1, 0; 0, 0]
  A _ := !![0, 0; 0, 0; 0, 1]
  portJ _ := 0
  portG _ := !![0, 0; 0, 2]
  continuous_J := continuous_const
  continuous_G := continuous_const
  contDiff_H := by exact (contDiff_half_sq_coord 0).add (contDiff_half_sq_coord 1)
  contDiff_S := by exact (contDiff_half_sq_coord 2).neg
  skew_J _ := by ext i j; fin_cases i <;> fin_cases j <;> norm_num
  posSemidef_G _ := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> norm_num, fun v ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, star_trivial]
    nlinarith [sq_nonneg (v 2)]
  noninteraction_J_S x := by
    rw [grad_oscS]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  noninteraction_G_H x := by
    rw [grad_oscH]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  continuous_B := continuous_const
  continuous_A := continuous_const
  continuous_J_port := continuous_const
  continuous_G_port := continuous_const
  skew_J_port _ := by simp
  posSemidef_extG _ := by
    rw [blockMatrix_posSemidef_iff]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> norm_num,
      by ext i j; fin_cases i <;> fin_cases j <;> norm_num, fun x z ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_three,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith [sq_nonneg (x 2 + z 1), sq_nonneg (z 1)]
  strong_noninteraction_B_S x := by
    rw [grad_oscS]; ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  strong_noninteraction_A_H x := by
    rw [grad_oscH]; ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Simultaneous mechanical control `![u₀, 0]` and thermal control `![0, τ₁]` are admissible at
every state of `thermoMechanicalOscillator`. -/
theorem thermoMechanicalOscillator_admissible (x : Fin 3 → ℝ) (u₀ τ₁ : ℝ) :
    thermoMechanicalOscillator.IsAdmissiblePortControl x ![u₀, 0] ![0, τ₁] := by
  refine ⟨?_, ?_, by simp [thermoMechanicalOscillator], ?_⟩ <;>
    (ext i; fin_cases i <;>
      simp [thermoMechanicalOscillator, Matrix.mulVec, dotProduct, Fin.sum_univ_two])

/-- Explicit driven `PortMetriplecticSection` of `thermoMechanicalOscillator` on $[0, 1]$ with
simultaneously nonzero mechanical input `![1, 0]` and nonzero thermal input `![0, 1]`. -/
noncomputable def thermoMechanicalOscillatorDrivenSection :
    PortMetriplecticSection thermoMechanicalOscillator ⟨1, zero_le_one⟩ where
  state t := ![1 - Real.cos t.1, Real.sin t.1, 1]
  controlH := ⟨fun _ ↦ ![1, 0], continuous_const⟩
  controlS := ⟨fun _ ↦ ![0, 1], continuous_const⟩
  shiftTime := 0
  isSol := by
    refine ⟨1, zero_lt_one, fun r ↦ ![1 - Real.cos r, Real.sin r, 1], ?_, fun _ ↦ rfl, fun t ↦ ?_⟩
    · refine contDiffOn_pi.mpr fun i ↦ ?_; fin_cases i
      · exact (contDiff_const.sub Real.contDiff_cos).contDiffOn
      · exact Real.contDiff_sin.contDiffOn
      · exact contDiffOn_const
    · have hdrift : thermoMechanicalOscillator.portDrift
          ![1 - Real.cos t.1, Real.sin t.1, 1] ![1, 0] ![0, 1] =
          ![Real.sin t.1, Real.cos t.1, 0] := by
        dsimp only [thermoMechanicalOscillator, PortMetriplecticStructure.portDrift,
          MetriplecticStructure.closedDrift]; rw [grad_oscH, grad_oscS]; ext k; fin_cases k <;> simp
      dsimp only; rw [hdrift]; refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
      · have hd := (hasDerivAt_const t.1 (1 : ℝ)).sub (Real.hasDerivAt_cos t.1)
        simpa using hd.congr_of_eventuallyEq (f := fun r ↦ 1 - Real.cos r)
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      · simpa using Real.hasDerivAt_sin t.1
      · simpa using hasDerivAt_const t.1 (1 : ℝ)
  admissible _ := thermoMechanicalOscillator_admissible _ 1 1

/-- `thermoMechanicalOscillator` realizes a genuine `IsPortControlledSystem` whose controlled
behaviour sheaf admits non-equilibrium trajectories with both ports actively driven. -/
theorem thermoMechanicalOscillator_isPortControlledSystem :
    IsPortControlledSystem thermoMechanicalOscillator.closedMetriplecticSheaf
      thermoMechanicalOscillator.closedToEnclosingMetriplecticEmb
      thermoMechanicalOscillator.portMetriplecticMachine ∧
      thermoMechanicalOscillatorDrivenSection.controlH ≠ 0 ∧
      thermoMechanicalOscillatorDrivenSection.controlS ≠ 0 := by
  refine ⟨thermoMechanicalOscillator.isPortControlledSystem, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv0 := congr_fun (congr_fun (congr_arg ContCurve.toFun h) ⟨0, le_refl 0, zero_le_one⟩) 0
    change (1 : ℝ) = 0 at hv0; norm_num at hv0
  · have hv1 := congr_fun (congr_fun (congr_arg ContCurve.toFun h) ⟨0, le_refl 0, zero_le_one⟩) 1
    change (1 : ℝ) = 0 at hv1; norm_num at hv1

end Papers.arxiv_2406_01303
