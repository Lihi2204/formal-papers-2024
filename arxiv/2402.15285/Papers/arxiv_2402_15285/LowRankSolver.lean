module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Sommer, Robert Gruhlke, Max Kirstein,
   Martin Eigel, Claudia Schillings, "Generative Modelling with Tensor Train approximations of
   Hamilton--Jacobi--Bellman equations", arXiv:2402.15285 (v1),
   https://arxiv.org/abs/2402.15285v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2402_15285.Defs
public import Papers.arxiv_2402_15285.DiffusionHJB
public import Papers.arxiv_2402_15285.FTTRankBounds
public import Papers.arxiv_2402_15285.LinearOperators
public import Papers.arxiv_2402_15285.NonlinearOperators
public import Papers.arxiv_2402_15285.ProjectionRetraction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Bilinear

/-!
# Direct Low-Rank Tensor-Train HJB Solver, Adaptive Time Integration, and Reverse Sampling

Mathematical formalization of Section 4 (`04_Solver.tex`) and the algorithmic and analytical
results of Section 5 (`05_Numerics.tex`) of `arXiv:2402.15285v1` (*Generative Modelling with
Tensor Train approximations of Hamilton--Jacobi--Bellman equations*, David Sommer, Robert Gruhlke,
Max Kirstein, Martin Eigel, and Claudia Schillings) under standard Lean axioms:

1. **Projected HJB PDE and tensor-valued ODE equivalence** (`04_Solver.tex`, lines 15–70,
   `\eqref{eq:projected_hjb}`, `\eqref{eq:tensor_hjb}`): `twiceDeg_le`,
   `polyProjOp_hjbLin_add_hjbNonLin`, `tensorHJBRhs`, `SolvesProjectedHJB`, `SolvesTensorHJB`,
   `solvesProjectedHJB_of_solvesTensorHJB`, `existsUnique_solvesTensorHJB_of_solvesProjectedHJB`,
   and `solvesProjectedHJB_polyEval_iff_solvesTensorHJB`.
2. **Local linearization and Fréchet derivative** (`04_Solver.tex`, lines 73–91,
   `\eqref{eq:linearized_hjb}`, `\eqref{eq:stifness_op}`):
   `hjbNonLinLinearized`, `stiffnessOp`, `admitsTTWithRanks_stiffnessOp`, `linearizedTensorHJBRhs`,
   `tensorHJBRhs_eq_linearizedTensorHJBRhs_add`, and `hasFDerivAt_tensorHJBRhs`.
3. **Time-adaptive explicit Euler scheme with TT rounding** (`04_Solver.tex`, Section 4.1,
   Algorithms 1–2): `eulerProjectStep`, `eulerFullStep`, `eulerStepRankBound`, `eulerRetractStep`,
   retracted power iteration (`powerIterNormalize`, `powerIterStep`, `powerIterRayleigh`,
   `powerDigitPos`, `powerUpperBound`), `stiffnessStepSize`, `projErrorNorm`, `projStepSize`,
   `retractRelErrorLe`, `adaptiveEulerStepSize`, `topDegreeSlice`, `update_pred_le`,
   `truncateModeDegree`, and `adaptiveRankCap`.
4. **Dynamical low-rank approximation, fast model evaluation, and reverse sampling**
   (`04_Solver.tex`, Sections 4.2–4.3; `05_Numerics.tex`, Algorithm 3 and Sections 5.1, 5.3):
   `frobeniusOrthProj`, `dlra_underparametrized_ne_stdNormalPotential`,
   `exists_timeGrid_floor_step`, `polyEval_eq_fttPrefixMat`, `storageCount_polyTT_le`,
   `reverseSamplingStep`, `langevinPostStep`, `norm_lt_reverseSamplingPlus_stdNormal`,
   `posDef_transpose_mul_self_add_smul_one`, and `integral_two_mul_exp_two_mul_sub`.
-/

@[expose] public section

namespace Papers.arxiv_2402_15285

open Finset Matrix MeasureTheory TensorTrain
open scoped InnerProductSpace Matrix

/-! ### 1. Projected HJB PDE and Tensor-Valued ODE Equivalence -/

section ProjectedHJBEquivalence

/-- Coordinatewise degree bound $n_i \le 2 n_i$ embedding $\Pi_{\bm{n}}$ into $\Pi_{2\bm{n}}$. -/
theorem twiceDeg_le {d : ℕ} (n : Fin d → ℕ) (i : Fin d) : n i ≤ 2 * n i :=
  Nat.le_mul_of_pos_left (n i) Nat.zero_lt_two

/-- On `polySpace a b n` (`∀ i, a i < b i`), `polyProjOp` of $\mathrm{Lin}(v) + \mathrm{NonLin}(v)$
acts solely on the nonlinear part because $\mathrm{Lin}$ preserves `polySpace a b n`. -/
theorem polyProjOp_hjbLin_add_hjbNonLin {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {n : Fin d → ℕ} {v : (Fin d → ℝ) → ℝ} (hv : v ∈ polySpace a b n) :
    polyProjOp a b n (fun x ↦ hjbLin v x + hjbNonLin v x) =
      fun x ↦ hjbLin v x + polyProjOp a b n (hjbNonLin v) x := by
  obtain ⟨A, rfl⟩ := mem_polySpace_iff.mp hv
  have hsum : (fun x ↦ hjbLin (polyEval a b n A) x + hjbNonLin (polyEval a b n A) x) =
      polyEval a b (fun i ↦ 2 * n i) (discreteZeroExtend (twiceDeg_le n) (discreteLinOp a b n A) +
        discreteNonLinOp a b n A) := by
    ext x; rw [hjbLin_polyEval_eq hab, hjbNonLin_polyEval_eq hab,
      ← polyEval_discreteZeroExtend (twiceDeg_le n) (discreteLinOp a b n A), polyEval_add]
  rw [hsum, polyProjOp_polyEval_eq hab (twiceDeg_le n), map_add, discreteProjOp_discreteZeroExtend]
  ext x; rw [polyEval_add, ← hjbLin_polyEval_eq hab, hjbNonLin_polyEval_eq hab,
    polyProjOp_polyEval_eq hab (twiceDeg_le n)]

/-- Discrete tensor-valued HJB right-hand side $\bm{L}\bm{A} + \bm{P}\bm{N}\!\!\bm{L}(\bm{A})$. -/
noncomputable def tensorHJBRhs {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (A : ((i : Fin d) → Fin (n i + 1)) → ℝ) : ((i : Fin d) → Fin (n i + 1)) → ℝ :=
  discreteLinOp a b n A + discreteProjOp (twiceDeg_le n) (discreteNonLinOp a b n A)
theorem tensorHJBRhs_def {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (A : ((i : Fin d) → Fin (n i + 1)) → ℝ) : tensorHJBRhs a b n A =
      discreteLinOp a b n A + discreteProjOp (twiceDeg_le n) (discreteNonLinOp a b n A) := rfl

/-- Polynomial reconstruction of `tensorHJBRhs a b n A` splits into $\mathrm{Lin}(v_{\bm{A}})$ plus
$\mathcal{P}_{2\bm{n},\bm{n}}[\mathrm{NonLin}(v_{\bm{A}})]$. -/
theorem polyEval_tensorHJBRhs_eq_add {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (n : Fin d → ℕ) (A : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    polyEval a b n (tensorHJBRhs a b n A) = fun x ↦ hjbLin (polyEval a b n A) x +
      polyProjOp a b n (hjbNonLin (polyEval a b n A)) x := by
  ext x; rw [tensorHJBRhs_def, polyEval_add, ← hjbLin_polyEval_eq hab, hjbNonLin_polyEval_eq hab,
    polyProjOp_polyEval_eq hab (twiceDeg_le n)]

/-- Polynomial reconstruction of `tensorHJBRhs a b n A` equals the projected full HJB operator
$\mathcal{P}_{2\bm{n},\bm{n}}[\mathrm{Lin}(v_{\bm{A}}) + \mathrm{NonLin}(v_{\bm{A}})]$. -/
theorem polyEval_tensorHJBRhs {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (n : Fin d → ℕ)
    (A : ((i : Fin d) → Fin (n i + 1)) → ℝ) : polyEval a b n (tensorHJBRhs a b n A) =
      polyProjOp a b n (fun x ↦ hjbLin (polyEval a b n A) x + hjbNonLin (polyEval a b n A) x) := by
  rw [polyEval_tensorHJBRhs_eq_add hab,
    polyProjOp_hjbLin_add_hjbNonLin hab (mem_polySpace_iff.mpr ⟨A, rfl⟩)]

/-- Projected shifted HJB initial-value PDE $\partial_t v_t = \mathcal{P}_{2\bm{n},\bm{n}}
[\mathrm{Lin}(v_t) + \mathrm{NonLin}(v_t)]$ with $v_0 = \Phi$ on $[0, T] \times K$. -/
def SolvesProjectedHJB {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (T : ℝ)
    (Φ : (Fin d → ℝ) → ℝ) (v : ℝ → (Fin d → ℝ) → ℝ) : Prop :=
  (∀ x ∈ hypercube a b, v 0 x = Φ x) ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ∈ hypercube a b,
    HasDerivWithinAt (fun s ↦ v s x)
      (polyProjOp a b n (fun y ↦ hjbLin (v t) y + hjbNonLin (v t) y) x) (Set.Icc 0 T) t
theorem solvesProjectedHJB_def {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (T : ℝ)
    (Φ : (Fin d → ℝ) → ℝ) (v : ℝ → (Fin d → ℝ) → ℝ) : SolvesProjectedHJB a b n T Φ v ↔
      (∀ x ∈ hypercube a b, v 0 x = Φ x) ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ∈ hypercube a b,
        HasDerivWithinAt (fun s ↦ v s x)
          (polyProjOp a b n (fun y ↦ hjbLin (v t) y + hjbNonLin (v t) y) x) (Set.Icc 0 T) t :=
  Iff.rfl

/-- Tensor-valued initial-value ODE $\dot{\bm{A}}(t) = \bm{L}\bm{A}(t) +
\bm{P}\bm{N}\!\!\bm{L}(\bm{A}(t))$ with $\bm{A}(0) = \bm{A}_0$ on $[0, T]$. -/
def SolvesTensorHJB {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (T : ℝ)
    (A₀ : ((i : Fin d) → Fin (n i + 1)) → ℝ) (A : ℝ → ((i : Fin d) → Fin (n i + 1)) → ℝ) : Prop :=
  A 0 = A₀ ∧ ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt A (tensorHJBRhs a b n (A t)) (Set.Icc 0 T) t
theorem solvesTensorHJB_def {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (T : ℝ)
    (A₀ : ((i : Fin d) → Fin (n i + 1)) → ℝ) (A : ℝ → ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    SolvesTensorHJB a b n T A₀ A ↔ A 0 = A₀ ∧ ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt A (tensorHJBRhs a b n (A t)) (Set.Icc 0 T) t := Iff.rfl

/-- Forward direction of the PDE–ODE equivalence: every solution $\bm{A}$ of `SolvesTensorHJB`
defines a polynomial trajectory $v_t = v_{\bm{A}(t)} \in \mathrm{span}\,\Pi_{\bm{n}}$ solving
`SolvesProjectedHJB`. -/
theorem solvesProjectedHJB_of_solvesTensorHJB {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {n : Fin d → ℕ} {T : ℝ} {A₀ : ((i : Fin d) → Fin (n i + 1)) → ℝ}
    {A : ℝ → ((i : Fin d) → Fin (n i + 1)) → ℝ} (hA : SolvesTensorHJB a b n T A₀ A) :
    let v := fun t ↦ polyEval a b n (A t)
    (∀ t, v t ∈ polySpace a b n) ∧ SolvesProjectedHJB a b n T (polyEval a b n A₀) v := by
  refine ⟨fun t ↦ ⟨A t, rfl⟩, ⟨fun x _ ↦ by dsimp only; rw [hA.1], fun t ht x _ ↦ ?_⟩⟩
  have hcoord := hasDerivWithinAt_pi.mp (hA.2 t ht)
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun α (_ : α ∈ Finset.univ) ↦
    (hcoord α).mul_const (tensorLegendre a b (fun i ↦ (α i).1) x)
  dsimp only; simpa only [← polyEval_def, polyEval_tensorHJBRhs hab] using hsum

/-- Converse existence and uniqueness of the PDE–ODE equivalence: if $v_t \in \mathrm{span}\,
\Pi_{\bm{n}}$ solves `SolvesProjectedHJB` with $\Phi = v_{\bm{A}_0}$ on `hypercube a b`, then there
exists a unique coefficient trajectory $\bm{A}(t)$ representing $v_t$ and solving
`SolvesTensorHJB`. -/
theorem existsUnique_solvesTensorHJB_of_solvesProjectedHJB {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {n : Fin d → ℕ} {T : ℝ} {Φ : (Fin d → ℝ) → ℝ}
    {A₀ : ((i : Fin d) → Fin (n i + 1)) → ℝ} {v : ℝ → (Fin d → ℝ) → ℝ}
    (hΦ : ∀ x ∈ hypercube a b, Φ x = polyEval a b n A₀ x)
    (hv_space : ∀ t, v t ∈ polySpace a b n) (hv : SolvesProjectedHJB a b n T Φ v) :
    ∃! A : ℝ → ((i : Fin d) → Fin (n i + 1)) → ℝ,
      (∀ t, v t = polyEval a b n (A t)) ∧ SolvesTensorHJB a b n T A₀ A := by
  let A : ℝ → ((i : Fin d) → Fin (n i + 1)) → ℝ := fun t ↦ l2LegendreCoeff a b n (v t)
  have hAv : ∀ t, v t = polyEval a b n (A t) := fun t ↦
    (polyEval_l2LegendreCoeff_of_mem_polySpace hab n (hv_space t)).symm
  have hA0 : A 0 = A₀ := (polyEval_eq_on_hypercube_iff hab n (A 0) A₀).mp fun x hx ↦ by
    rw [← hAv 0, hv.1 x hx, hΦ x hx]
  refine ⟨A, ⟨hAv, hA0, fun t ht ↦ ?_⟩, fun A' hA' ↦ funext fun t ↦
    polyEval_injective hab n ((hA'.1 t).symm.trans (hAv t))⟩
  obtain ⟨m, pts, hpts, e, he⟩ := exists_polyEval_hypercube_linearEquiv hab n
  have hev : HasDerivWithinAt (fun s ↦ e (A s)) (e (tensorHJBRhs a b n (A t)))
      (Set.Icc 0 T) t := hasDerivWithinAt_pi.mpr fun j ↦ by
    have hj := hv.2 t ht (pts j) (hpts j)
    have hfn : (fun s ↦ e (A s) j) = fun s ↦ v s (pts j) :=
      funext fun s ↦ (he (A s) j).trans (congr_fun (hAv s).symm (pts j))
    have hrhs : e (tensorHJBRhs a b n (A t)) j =
        polyProjOp a b n (fun y ↦ hjbLin (v t) y + hjbNonLin (v t) y) (pts j) := by
      rw [he, polyEval_tensorHJBRhs hab, ← hAv t]
    rwa [← hfn, ← hrhs] at hj
  let L := e.symm.toLinearMap.toContinuousLinearMap
  simpa [L, Function.comp_def] using L.hasFDerivAt.comp_hasDerivWithinAt t hev

/-- Full equivalence between `SolvesProjectedHJB` on reconstructed polynomial trajectories
$t \mapsto v_{\bm{A}(t)}$ and `SolvesTensorHJB` on coefficient trajectories $\bm{A}$. -/
theorem solvesProjectedHJB_polyEval_iff_solvesTensorHJB {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {n : Fin d → ℕ} {T : ℝ} (A₀ : ((i : Fin d) → Fin (n i + 1)) → ℝ)
    (A : ℝ → ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    SolvesProjectedHJB a b n T (polyEval a b n A₀) (fun t ↦ polyEval a b n (A t)) ↔
      SolvesTensorHJB a b n T A₀ A := by
  refine ⟨fun hv ↦ ?_, fun hA ↦ (solvesProjectedHJB_of_solvesTensorHJB hab hA).2⟩
  obtain ⟨A', ⟨hA'_eval, hA'_sol⟩, -⟩ :=
    existsUnique_solvesTensorHJB_of_solvesProjectedHJB hab (fun _ _ ↦ rfl)
      (fun t ↦ ⟨A t, rfl⟩) hv
  exact (funext fun t ↦ polyEval_injective hab n (hA'_eval t)) ▸ hA'_sol

end ProjectedHJBEquivalence

/-! ### 2. Local Linearization and Stiffness Operator -/

section LocalLinearization

/-- Linearization $\mathrm{NonLin}_{v_0}(v)(x) = -2\langle \nabla v_0(x), \nabla v(x) \rangle -
\mathrm{NonLin}(v_0)(x)$ of `hjbNonLin` around a reference potential $v_0$. -/
noncomputable def hjbNonLinLinearized {d : ℕ} (v₀ v : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  -2 * ⟪gradVec v₀ x, gradVec v x⟫_ℝ - hjbNonLin v₀ x
theorem hjbNonLinLinearized_def {d : ℕ} (v₀ v : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    hjbNonLinLinearized v₀ v x = -2 * ⟪gradVec v₀ x, gradVec v x⟫_ℝ - hjbNonLin v₀ x := rfl

/-- Squared-gradient-norm form $\mathrm{NonLin}_{v_0}(v) = -2\langle \nabla v_0, \nabla v\rangle +
\|\nabla v_0\|_2^2$. -/
theorem hjbNonLinLinearized_eq_add_norm_sq {d : ℕ} (v₀ v : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    hjbNonLinLinearized v₀ v x = -2 * ⟪gradVec v₀ x, gradVec v x⟫_ℝ + ‖gradVec v₀ x‖ ^ 2 := by
  rw [hjbNonLinLinearized_def, hjbNonLin_def]; ring

/-- At $v = v_0$, `hjbNonLinLinearized v₀ v₀` coincides with `hjbNonLin v₀`. -/
@[simp] theorem hjbNonLinLinearized_self {d : ℕ} (v₀ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    hjbNonLinLinearized v₀ v₀ x = hjbNonLin v₀ x := by
  rw [hjbNonLinLinearized_eq_add_norm_sq, real_inner_self_eq_norm_sq, hjbNonLin_def]; ring

/-- Discrete Legendre evaluation identity $\mathrm{NonLin}_{v_{\bm{B}}}(v_{\bm{A}}) =
v_{2\bm{N}\!\!\bm{L}_{\bm{B}}\bm{A} - \bm{N}\!\!\bm{L}(\bm{B})}$ when `∀ i, a i < b i`. -/
theorem hjbNonLinLinearized_polyEval_eq {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (n : Fin d → ℕ) (B A : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    hjbNonLinLinearized (polyEval a b n B) (polyEval a b n A) =
      polyEval a b (fun i ↦ 2 * n i)
        ((2 : ℝ) • discreteLinNonLinOp a b n B A - discreteNonLinOp a b n B) := by
  ext x
  have h2 : -2 * ⟪gradVec (polyEval a b n B) x, gradVec (polyEval a b n A) x⟫_ℝ =
      (2 : ℝ) * (-⟪gradVec (polyEval a b n B) x, gradVec (polyEval a b n A) x⟫_ℝ) := by ring
  rw [hjbNonLinLinearized_def, h2, neg_inner_gradVec_polyEval_eq hab, hjbNonLin_polyEval_eq hab,
    polyEval_sub, polyEval_smul]

/-- Local stiffness linear operator $\bm{H}_{\bm{B}} = \bm{L} + 2\bm{P}\bm{N}\!\!\bm{L}_{\bm{B}}$
governing the Jacobian of `tensorHJBRhs` at $\bm{B}$. -/
noncomputable def stiffnessOp {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (B : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    (((i : Fin d) → Fin (n i + 1)) → ℝ) →ₗ[ℝ] (((i : Fin d) → Fin (n i + 1)) → ℝ) :=
  discreteLinOp a b n +
    (2 : ℝ) • ((discreteProjOp (twiceDeg_le n)).comp (discreteLinNonLinOp a b n B))
theorem stiffnessOp_def {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (B : ((i : Fin d) → Fin (n i + 1)) → ℝ) : stiffnessOp a b n B = discreteLinOp a b n +
      (2 : ℝ) • ((discreteProjOp (twiceDeg_le n)).comp (discreteLinNonLinOp a b n B)) := rfl
@[simp] theorem stiffnessOp_apply {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (B A : ((i : Fin d) → Fin (n i + 1)) → ℝ) : stiffnessOp a b n B A = discreteLinOp a b n A +
      (2 : ℝ) • discreteProjOp (twiceDeg_le n) (discreteLinNonLinOp a b n B A) := rfl

/-- Tensor-Train bond-rank bound for `stiffnessOp a b n B A` when `0 < d`, `B` has TT rank `rB`,
and `A` has TT rank `rA`. -/
theorem admitsTTWithRanks_stiffnessOp {d : ℕ} (hd : 0 < d) (a b : Fin d → ℝ) (n : Fin d → ℕ)
    {rB rA : Fin (d + 1) → ℕ} {B A : ((i : Fin d) → Fin (n i + 1)) → ℝ}
    (hB : AdmitsTTWithRanks rB B) (hA : AdmitsTTWithRanks rA A) :
    AdmitsTTWithRanks
      (TensorTrain.sumRank (scaleBondRank 2 rA) (scaleBondRank 2 (mulBondRank rB rA)))
      (stiffnessOp a b n B A) :=
  admitsTTWithRanks_add hd (admitsTTWithRanks_discreteLinOp hd a b n hA)
    (admitsTTWithRanks_smul hd 2 (admitsTTWithRanks_discreteProjOp (twiceDeg_le n)
      (admitsTTWithRanks_discreteLinNonLinOp hd a b n hB hA)))

/-- Affine linearized tensor HJB right-hand side $(\bm{L} + 2\bm{P}\bm{N}\!\!\bm{L}_{\bm{B}})\bm{A}
- \bm{P}\bm{N}\!\!\bm{L}(\bm{B})$ around $\bm{B}$. -/
noncomputable def linearizedTensorHJBRhs {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (B A : ((i : Fin d) → Fin (n i + 1)) → ℝ) : ((i : Fin d) → Fin (n i + 1)) → ℝ :=
  stiffnessOp a b n B A - discreteProjOp (twiceDeg_le n) (discreteNonLinOp a b n B)
theorem linearizedTensorHJBRhs_def {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (B A : ((i : Fin d) → Fin (n i + 1)) → ℝ) : linearizedTensorHJBRhs a b n B A =
      stiffnessOp a b n B A - discreteProjOp (twiceDeg_le n) (discreteNonLinOp a b n B) := rfl

/-- Polynomial reconstruction of `linearizedTensorHJBRhs` matches $\mathrm{Lin}(v_{\bm{A}}) +
\mathcal{P}_{2\bm{n},\bm{n}}[\mathrm{NonLin}_{v_{\bm{B}}}(v_{\bm{A}})]$. -/
theorem polyEval_linearizedTensorHJBRhs {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (n : Fin d → ℕ) (B A : ((i : Fin d) → Fin (n i + 1)) → ℝ) (x : Fin d → ℝ) :
    polyEval a b n (linearizedTensorHJBRhs a b n B A) x = hjbLin (polyEval a b n A) x +
      polyProjOp a b n (hjbNonLinLinearized (polyEval a b n B) (polyEval a b n A)) x := by
  rw [linearizedTensorHJBRhs_def, stiffnessOp_apply, polyEval_sub, polyEval_add,
    ← hjbLin_polyEval_eq hab, hjbNonLinLinearized_polyEval_eq hab,
    polyProjOp_polyEval_eq hab (twiceDeg_le n), map_sub, map_smul, polyEval_sub, polyEval_smul]
  ring

/-- Exact quadratic Taylor expansion of `tensorHJBRhs` around any reference tensor $\bm{B}$ with
remainder $\bm{P}\bm{N}\!\!\bm{L}(\bm{A} - \bm{B})$. -/
theorem tensorHJBRhs_eq_linearizedTensorHJBRhs_add {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (B A : ((i : Fin d) → Fin (n i + 1)) → ℝ) : tensorHJBRhs a b n A =
      linearizedTensorHJBRhs a b n B A +
        discreteProjOp (twiceDeg_le n) (discreteNonLinOp a b n (A - B)) := by
  have hexp : discreteNonLinOp a b n A =
      (2 : ℝ) • discreteLinNonLinOp a b n B A - discreteNonLinOp a b n B +
        discreteNonLinOp a b n (A - B) := by
    have hadd := discreteNonLinOp_add a b n B (A - B)
    rw [add_sub_cancel, map_sub, discreteLinNonLinOp_self] at hadd
    ext γ; have hγ := congr_fun hadd γ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hγ ⊢; linarith
  rw [tensorHJBRhs_def, hexp, map_add, map_sub, map_smul, linearizedTensorHJBRhs_def,
    stiffnessOp_apply]
  abel

/-- Genuine Fréchet derivative of `tensorHJBRhs a b n` at $\bm{B}$ given by the continuous linear
map `(stiffnessOp a b n B).toContinuousLinearMap`. -/
theorem hasFDerivAt_tensorHJBRhs {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (B : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    HasFDerivAt (tensorHJBRhs a b n) (stiffnessOp a b n B).toContinuousLinearMap B := by
  let P := discreteProjOp (twiceDeg_le n)
  let Qₗ : (((i : Fin d) → Fin (n i + 1)) → ℝ) →ₗ[ℝ]
      (((i : Fin d) → Fin (n i + 1)) → ℝ) →ₗ[ℝ] (((i : Fin d) → Fin (n i + 1)) → ℝ) :=
    { toFun U := P.comp (discreteLinNonLinOp a b n U)
      map_add' U₁ U₂ := LinearMap.ext fun V ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply]
        rw [discreteLinNonLinOp_symm a b n (U₁ + U₂) V, map_add,
          discreteLinNonLinOp_symm a b n V U₁, discreteLinNonLinOp_symm a b n V U₂, map_add]
      map_smul' c U := LinearMap.ext fun V ↦ by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply]
        rw [discreteLinNonLinOp_symm a b n (c • U) V, map_smul,
          discreteLinNonLinOp_symm a b n V U, map_smul] }
  let Q : (((i : Fin d) → Fin (n i + 1)) → ℝ) →L[ℝ]
      (((i : Fin d) → Fin (n i + 1)) → ℝ) →L[ℝ] (((i : Fin d) → Fin (n i + 1)) → ℝ) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp Qₗ).toContinuousLinearMap
  have hQ_diag : (fun A ↦ Q A A) = fun A ↦ P (discreteNonLinOp a b n A) :=
    funext fun A ↦ congr_arg P (discreteLinNonLinOp_self a b n A)
  have hQ_flip : Q.flip B + Q B = (2 : ℝ) • Q B := ContinuousLinearMap.ext fun A ↦ by
    change P (discreteLinNonLinOp a b n A B) + P (discreteLinNonLinOp a b n B A) =
      (2 : ℝ) • P (discreteLinNonLinOp a b n B A)
    rw [discreteLinNonLinOp_symm a b n A B, two_smul]
  have hd := (discreteLinOp a b n).toContinuousLinearMap.hasFDerivAt (x := B) |>.add
    (Q.hasFDerivAt_apply_self B)
  rwa [hQ_diag, hQ_flip] at hd

end LocalLinearization

/-! ### 3. Time-Adaptive Explicit Euler Scheme with TT Retraction -/

section AdaptiveEulerScheme

/-- When `0 < d` and `Y` admits TT rank `r`, `tensorHJBRhs a b n Y` admits TT rank bounded by
$2\bm{r} + 2\bm{r}^2$. -/
theorem admitsTTWithRanks_tensorHJBRhs {d : ℕ} (hd : 0 < d) (a b : Fin d → ℝ) (n : Fin d → ℕ)
    {r : Fin (d + 1) → ℕ} {Y : ((i : Fin d) → Fin (n i + 1)) → ℝ} (hY : AdmitsTTWithRanks r Y) :
    AdmitsTTWithRanks
      (TensorTrain.sumRank (scaleBondRank 2 r) (scaleBondRank 2 (sqBondRank r)))
      (tensorHJBRhs a b n Y) :=
  admitsTTWithRanks_add hd (admitsTTWithRanks_discreteLinOp hd a b n hY)
    (admitsTTWithRanks_discreteProjOp (twiceDeg_le n)
      (admitsTTWithRanks_discreteNonLinOp hd a b n hY))

/-- Unretracted projected explicit Euler step $\overline{\bm{Y}}_{t_n+\tau} = \bm{Y}_{t_n} +
\tau(\bm{L}\bm{Y}_{t_n} + \bm{P}\bm{N}\!\!\bm{L}(\bm{Y}_{t_n}))$ in $\mathbb{R}^{\bm{n}+1}$. -/
noncomputable def eulerProjectStep {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (τ : ℝ)
    (Y : ((i : Fin d) → Fin (n i + 1)) → ℝ) : ((i : Fin d) → Fin (n i + 1)) → ℝ :=
  Y + τ • tensorHJBRhs a b n Y
theorem eulerProjectStep_def {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (τ : ℝ)
    (Y : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    eulerProjectStep a b n τ Y = Y + τ • tensorHJBRhs a b n Y := rfl

/-- Non-projected explicit Euler step $\overline{\overline{\bm{Y}}}_{t_n+\tau} = \bm{Y}_{t_n} +
\tau(\bm{L}\bm{Y}_{t_n} + \bm{N}\!\!\bm{L}(\bm{Y}_{t_n}))$ embedded in $\mathbb{R}^{2\bm{n}+1}$. -/
noncomputable def eulerFullStep {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (τ : ℝ)
    (Y : ((i : Fin d) → Fin (n i + 1)) → ℝ) : ((i : Fin d) → Fin (2 * n i + 1)) → ℝ :=
  discreteZeroExtend (twiceDeg_le n) (Y + τ • discreteLinOp a b n Y) +
    τ • discreteNonLinOp a b n Y
theorem eulerFullStep_def {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (τ : ℝ)
    (Y : ((i : Fin d) → Fin (n i + 1)) → ℝ) : eulerFullStep a b n τ Y =
      discreteZeroExtend (twiceDeg_le n) (Y + τ • discreteLinOp a b n Y) +
        τ • discreteNonLinOp a b n Y := rfl

/-- Bond-rank bound profile $3\bm{r} + 2\bm{r}^2$ (with unit boundary ranks) for a single
unretracted projected explicit Euler step. -/
def eulerStepRankBound {d : ℕ} (r : Fin (d + 1) → ℕ) : Fin (d + 1) → ℕ :=
  TensorTrain.sumRank r
    (TensorTrain.sumRank (scaleBondRank 2 r) (scaleBondRank 2 (sqBondRank r)))
theorem eulerStepRankBound_def {d : ℕ} (r : Fin (d + 1) → ℕ) :
    eulerStepRankBound r = TensorTrain.sumRank r
      (TensorTrain.sumRank (scaleBondRank 2 r) (scaleBondRank 2 (sqBondRank r))) := rfl
@[simp] theorem eulerStepRankBound_zero {d : ℕ} (r : Fin (d + 1) → ℕ) :
    eulerStepRankBound r 0 = 1 := TensorTrain.sumRank_zero _ _
@[simp] theorem eulerStepRankBound_last {d : ℕ} (r : Fin (d + 1) → ℕ) :
    eulerStepRankBound r (Fin.last d) = 1 := TensorTrain.sumRank_last _ _

/-- On every interior bond $0 < k < d$, `eulerStepRankBound r k = 3 * r k + 2 * r k ^ 2`. -/
theorem eulerStepRankBound_interior {d : ℕ} (r : Fin (d + 1) → ℕ) {k : Fin (d + 1)}
    (hk0 : 0 < k.1) (hkd : k.1 < d) : eulerStepRankBound r k = 3 * r k + 2 * r k ^ 2 := by
  rw [eulerStepRankBound_def, TensorTrain.sumRank_interior _ _ hk0.ne' hkd.ne,
    TensorTrain.sumRank_interior _ _ hk0.ne' hkd.ne, scaleBondRank_interior 2 r hk0.ne' hkd.ne,
    scaleBondRank_interior 2 (sqBondRank r) hk0.ne' hkd.ne, sqBondRank_apply]
  ring

/-- For `0 < d` and any step size `τ`, `eulerProjectStep a b n τ Y` admits TT rank bounded by
`eulerStepRankBound r` ($3\bm{r} + 2\bm{r}^2$). -/
theorem admitsTTWithRanks_eulerProjectStep {d : ℕ} (hd : 0 < d) (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (τ : ℝ) {r : Fin (d + 1) → ℕ} {Y : ((i : Fin d) → Fin (n i + 1)) → ℝ}
    (hY : AdmitsTTWithRanks r Y) :
    AdmitsTTWithRanks (eulerStepRankBound r) (eulerProjectStep a b n τ Y) :=
  admitsTTWithRanks_add hd hY
    (admitsTTWithRanks_smul hd τ (admitsTTWithRanks_tensorHJBRhs hd a b n hY))

/-- Retracted explicit Euler step
$\bm{Y}_{t_n+\tau} = \bm{R}_{\bm{r}}(\overline{\bm{Y}}_{t_n+\tau})$ via TT-HOSVD rounding. -/
noncomputable def eulerRetractStep {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (τ : ℝ)
    (Y : ((i : Fin d) → Fin (n i + 1)) → ℝ) : ((i : Fin d) → Fin (n i + 1)) → ℝ :=
  ttHosvdRound r hr0 hrd (eulerProjectStep a b n τ Y)
theorem eulerRetractStep_def {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (τ : ℝ)
    (Y : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    eulerRetractStep a b n r hr0 hrd τ Y = ttHosvdRound r hr0 hrd (eulerProjectStep a b n τ Y) :=
  rfl

/-- `eulerRetractStep` always produces a tensor admitting TT rank `r`. -/
theorem admitsTTWithRanks_eulerRetractStep {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (τ : ℝ)
    (Y : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    AdmitsTTWithRanks r (eulerRetractStep a b n r hr0 hrd τ Y) :=
  admitsTTWithRanks_ttHosvdRound r hr0 hrd _

/-- Continuous function-space form of `eulerProjectStep`: $v_{\overline{\bm{Y}}_{t_n+\tau}} =
v_{\bm{Y}_{t_n}} + \tau (\mathrm{Lin}(v_{\bm{Y}_{t_n}}) +
\mathcal{P}_{2\bm{n},\bm{n}}[\mathrm{NonLin}(v_{\bm{Y}_{t_n}})])$. -/
theorem polyEval_eulerProjectStep {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (n : Fin d → ℕ) (τ : ℝ) (Y : ((i : Fin d) → Fin (n i + 1)) → ℝ) (x : Fin d → ℝ) :
    polyEval a b n (eulerProjectStep a b n τ Y) x = polyEval a b n Y x +
      τ * (hjbLin (polyEval a b n Y) x + polyProjOp a b n (hjbNonLin (polyEval a b n Y)) x) := by
  rw [eulerProjectStep_def, polyEval_add, polyEval_smul,
    congr_fun (polyEval_tensorHJBRhs_eq_add hab n Y) x]

/-- Frobenius-normalized tensor $\hat{\bm{X}} = \bm{X} / \|\bm{X}\|_F$ in retracted power
iteration. -/
noncomputable def powerIterNormalize {d : ℕ} {m : Fin d → ℕ}
    (X : ((i : Fin d) → Fin (m i)) → ℝ) : ((i : Fin d) → Fin (m i)) → ℝ :=
  (Matrix.frobeniusNorm X)⁻¹ • X
theorem powerIterNormalize_def {d : ℕ} {m : Fin d → ℕ} (X : ((i : Fin d) → Fin (m i)) → ℝ) :
    powerIterNormalize X = (Matrix.frobeniusNorm X)⁻¹ • X := rfl

/-- Single retracted power-iteration update $\bm{X}_{k+1} = \bm{R}_{\bm{r}}(\bm{H}_{\bm{Y}}
\hat{\bm{X}}_k)$ estimating the principal real eigenvalue of `stiffnessOp`. -/
noncomputable def powerIterStep {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (Y X : ((i : Fin d) → Fin (n i + 1)) → ℝ) : ((i : Fin d) → Fin (n i + 1)) → ℝ :=
  ttHosvdRound r hr0 hrd (stiffnessOp a b n Y (powerIterNormalize X))
theorem powerIterStep_def {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (Y X : ((i : Fin d) → Fin (n i + 1)) → ℝ) : powerIterStep a b n r hr0 hrd Y X =
      ttHosvdRound r hr0 hrd (stiffnessOp a b n Y (powerIterNormalize X)) := rfl

/-- Rayleigh quotient $\lambda^k = \langle \hat{\bm{X}}_k, \bm{X}_{k+1} \rangle_F$ of the
retracted power iteration. -/
noncomputable def powerIterRayleigh {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (Y X : ((i : Fin d) → Fin (n i + 1)) → ℝ) : ℝ :=
  Matrix.frobeniusInner (powerIterNormalize X) (powerIterStep a b n r hr0 hrd Y X)
theorem powerIterRayleigh_def {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (Y X : ((i : Fin d) → Fin (n i + 1)) → ℝ) : powerIterRayleigh a b n r hr0 hrd Y X =
      Matrix.frobeniusInner (powerIterNormalize X) (powerIterStep a b n r hr0 hrd Y X) := rfl

/-- Unit Frobenius norm of `powerIterNormalize X` for any nonzero tensor `X ≠ 0`. -/
theorem frobeniusNorm_powerIterNormalize {d : ℕ} {m : Fin d → ℕ}
    {X : ((i : Fin d) → Fin (m i)) → ℝ} (hX : X ≠ 0) :
    Matrix.frobeniusNorm (powerIterNormalize X) = 1 := by
  have hpos : 0 < Matrix.frobeniusNorm X := lt_of_le_of_ne (Matrix.frobeniusNorm_nonneg X)
    (Ne.symm ((Matrix.frobeniusNorm_eq_zero X).not.mpr hX))
  rw [powerIterNormalize_def, Matrix.frobeniusNorm_smul, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

/-- Exactness of `powerIterStep` and `powerIterRayleigh` on any nonzero rank-`r` eigentensor
$\bm{H}_{\bm{Y}} \bm{X} = \mu \bm{X}$ when `0 < d`. -/
theorem powerIter_exact_of_eigentensor {d : ℕ} (hd : 0 < d) {a b : Fin d → ℝ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    {Y X : ((i : Fin d) → Fin (n i + 1)) → ℝ} {μ : ℝ}
    (hX0 : X ≠ 0) (hX : AdmitsTTWithRanks r X) (heig : stiffnessOp a b n Y X = μ • X) :
    Matrix.frobeniusNorm (powerIterNormalize X) = 1 ∧
      powerIterStep a b n r hr0 hrd Y X = μ • powerIterNormalize X ∧
      powerIterRayleigh a b n r hr0 hrd Y X = μ := by
  have hnorm := frobeniusNorm_powerIterNormalize hX0
  have hlin : stiffnessOp a b n Y (powerIterNormalize X) = μ • powerIterNormalize X := by
    rw [powerIterNormalize_def, map_smul, heig, smul_comm]
  have hstep : powerIterStep a b n r hr0 hrd Y X = μ • powerIterNormalize X := by
    rw [powerIterStep_def, hlin]
    exact ttHosvdRound_eq_self_of_admitsTTWithRanks r hr0 hrd
      (admitsTTWithRanks_smul hd μ (admitsTTWithRanks_smul hd (Matrix.frobeniusNorm X)⁻¹ hX))
  refine ⟨hnorm, hstep, ?_⟩
  rw [powerIterRayleigh_def, hstep, Matrix.frobeniusInner_smul_right, ← Matrix.sq_frobeniusNorm,
    hnorm, one_pow, mul_one]

/-- First nonzero decimal digit position $P = \lceil -\log_{10} |\lambda| \rceil \in \mathbb{Z}$. -/
noncomputable def powerDigitPos (lam : ℝ) : ℤ := ⌈-Real.logb 10 |lam|⌉
theorem powerDigitPos_def (lam : ℝ) : powerDigitPos lam = ⌈-Real.logb 10 |lam|⌉ := rfl

/-- Conservative digit-rounded eigenvalue upper bound $\overline{\lambda} = \lambda +
10^{-(P + p)}$ with $p \in \mathbb{N}$ significant digits. -/
noncomputable def powerUpperBound (p : ℕ) (lam : ℝ) : ℝ :=
  lam + (10 : ℝ) ^ (-(powerDigitPos lam + (p : ℤ)))
theorem powerUpperBound_def (p : ℕ) (lam : ℝ) :
    powerUpperBound p lam = lam + (10 : ℝ) ^ (-(powerDigitPos lam + (p : ℤ))) := rfl

/-- Strict upper-bound property $\lambda < \overline{\lambda}$ for all $p \in \mathbb{N}$ and
$\lambda \in \mathbb{R}$. -/
theorem lt_powerUpperBound (p : ℕ) (lam : ℝ) : lam < powerUpperBound p lam := by
  rw [powerUpperBound_def, lt_add_iff_pos_right]; exact zpow_pos (by norm_num : (0 : ℝ) < 10) _

/-- Stiffness-limited maximal explicit Euler step size $\tau_\lambda = 2\rho / |\overline{\lambda}|$
with reduction factor $\rho \in (0, 1)$. -/
noncomputable def stiffnessStepSize (ρ lamBar : ℝ) : ℝ := 2 * ρ / |lamBar|
theorem stiffnessStepSize_def (ρ lamBar : ℝ) : stiffnessStepSize ρ lamBar = 2 * ρ / |lamBar| := rfl

/-- Strict positivity of `stiffnessStepSize ρ lamBar` whenever `0 < ρ` and `lamBar ≠ 0`. -/
theorem stiffnessStepSize_pos {ρ lamBar : ℝ} (hρ : 0 < ρ) (hlam : lamBar ≠ 0) :
    0 < stiffnessStepSize ρ lamBar := div_pos (by linarith) (abs_pos.mpr hlam)

/-- Scalar explicit-Euler stability under `stiffnessStepSize`: for any negative real eigenvalue
$\lambda < 0$ with $|\lambda| \le |\overline{\lambda}|$, $\rho \in (0, 1)$, and
$0 < \tau \le 2\rho / |\overline{\lambda}|$, the amplification factor satisfies
$|1 + \tau \lambda| < 1$. -/
theorem abs_one_add_mul_lt_one_of_le_stiffnessStepSize {lam lamBar ρ τ : ℝ}
    (hlam : lam < 0) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hle : |lam| ≤ |lamBar|)
    (hτ0 : 0 < τ) (hτ : τ ≤ stiffnessStepSize ρ lamBar) : |1 + τ * lam| < 1 := by
  have hlam_abs : |lam| = -lam := abs_of_neg hlam
  have hbar_pos : 0 < |lamBar| := lt_of_lt_of_le (by linarith) hle
  have hprod_le : τ * (-lam) ≤ 2 * ρ := calc
    τ * (-lam) = τ * |lam| := by rw [hlam_abs]
    _ ≤ stiffnessStepSize ρ lamBar * |lamBar| :=
      mul_le_mul hτ hle (abs_nonneg _) (div_nonneg (by linarith) hbar_pos.le)
    _ = 2 * ρ := by rw [stiffnessStepSize_def, div_mul_cancel₀ _ hbar_pos.ne']
  have hprod_pos : 0 < τ * (-lam) := mul_pos hτ0 (neg_pos.mpr hlam)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Frobenius norm $\|\mathrm{ext}(\bm{P}\bm{N}\!\!\bm{L}(\bm{Y})) - \bm{N}\!\!\bm{L}(\bm{Y})\|_F$
of the degree-truncation residual of the nonlinear HJB operator. -/
noncomputable def projErrorNorm {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (Y : ((i : Fin d) → Fin (n i + 1)) → ℝ) : ℝ :=
  Matrix.frobeniusNorm
    (discreteZeroExtend (twiceDeg_le n)
      (discreteProjOp (twiceDeg_le n) (discreteNonLinOp a b n Y)) - discreteNonLinOp a b n Y)
theorem projErrorNorm_def {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (Y : ((i : Fin d) → Fin (n i + 1)) → ℝ) : projErrorNorm a b n Y = Matrix.frobeniusNorm
      (discreteZeroExtend (twiceDeg_le n)
        (discreteProjOp (twiceDeg_le n) (discreteNonLinOp a b n Y)) -
        discreteNonLinOp a b n Y) := rfl

/-- Step-size proposal $\tau_{\mathrm{proj}}$ controlling the relative polynomial projection error
of the nonlinear HJB part. -/
noncomputable def projStepSize {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (τ_max δ_proj : ℝ) (Y : ((i : Fin d) → Fin (n i + 1)) → ℝ) : ℝ :=
  if projErrorNorm a b n Y = 0 then τ_max
  else δ_proj * Matrix.frobeniusNorm (discreteNonLinOp a b n Y) / projErrorNorm a b n Y
theorem projStepSize_def {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (τ_max δ_proj : ℝ) (Y : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    projStepSize a b n τ_max δ_proj Y = if projErrorNorm a b n Y = 0 then τ_max
      else δ_proj * Matrix.frobeniusNorm (discreteNonLinOp a b n Y) / projErrorNorm a b n Y := rfl

/-- Strict positivity of `projStepSize` for `0 < τ_max` and `0 < δ_proj`. -/
theorem projStepSize_pos {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) {τ_max δ_proj : ℝ}
    (hτ : 0 < τ_max) (hδ : 0 < δ_proj) (Y : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    0 < projStepSize a b n τ_max δ_proj Y := by
  rw [projStepSize_def]; split_ifs with herr
  · exact hτ
  · have hnl_ne : discreteNonLinOp a b n Y ≠ 0 := fun h0 ↦ herr <| by
      rw [projErrorNorm_def, h0, map_zero, map_zero, sub_self, Matrix.frobeniusNorm_zero]
    have hnl_pos : 0 < Matrix.frobeniusNorm (discreteNonLinOp a b n Y) :=
      lt_of_le_of_ne (Matrix.frobeniusNorm_nonneg _)
        (Ne.symm ((Matrix.frobeniusNorm_eq_zero _).not.mpr hnl_ne))
    exact div_pos (mul_pos hδ hnl_pos)
      (lt_of_le_of_ne (Matrix.frobeniusNorm_nonneg _) (Ne.symm herr))

/-- Local relative projection error bound: for any $0 \le \tau \le \tau_{\mathrm{proj}}$ and
$0 \le \delta_{\mathrm{proj}}$, the Frobenius discrepancy between the zero-extended projected Euler
step and the full degree-$2\bm{n}$ Euler step equals $\tau \cdot \mathrm{projErrorNorm}$ and does
not exceed $\delta_{\mathrm{proj}} \|\bm{N}\!\!\bm{L}(\bm{Y})\|_F$. -/
theorem frobeniusNorm_eulerProjectStep_sub_eulerFullStep_le {d : ℕ} (a b : Fin d → ℝ)
    (n : Fin d → ℕ) {τ_max δ_proj τ : ℝ} {Y : ((i : Fin d) → Fin (n i + 1)) → ℝ}
    (hδ : 0 ≤ δ_proj) (hτ0 : 0 ≤ τ) (hτ : τ ≤ projStepSize a b n τ_max δ_proj Y) :
    Matrix.frobeniusNorm
        (discreteZeroExtend (twiceDeg_le n) (eulerProjectStep a b n τ Y) -
          eulerFullStep a b n τ Y) = τ * projErrorNorm a b n Y ∧
    Matrix.frobeniusNorm
        (discreteZeroExtend (twiceDeg_le n) (eulerProjectStep a b n τ Y) -
          eulerFullStep a b n τ Y) ≤ δ_proj * Matrix.frobeniusNorm (discreteNonLinOp a b n Y) := by
  have hdiff : discreteZeroExtend (twiceDeg_le n) (eulerProjectStep a b n τ Y) -
      eulerFullStep a b n τ Y = τ • (discreteZeroExtend (twiceDeg_le n)
        (discreteProjOp (twiceDeg_le n) (discreteNonLinOp a b n Y)) -
        discreteNonLinOp a b n Y) := by
    rw [eulerProjectStep_def, tensorHJBRhs_def, eulerFullStep_def, smul_add, ← add_assoc,
      map_add, map_smul, add_sub_add_left_eq_sub, ← smul_sub]
  have heq : Matrix.frobeniusNorm
      (discreteZeroExtend (twiceDeg_le n) (eulerProjectStep a b n τ Y) -
        eulerFullStep a b n τ Y) = τ * projErrorNorm a b n Y := by
    rw [hdiff, Matrix.frobeniusNorm_smul, abs_of_nonneg hτ0, projErrorNorm_def]
  refine ⟨heq, heq.le.trans ?_⟩; rw [projStepSize_def] at hτ
  by_cases herr : projErrorNorm a b n Y = 0
  · rw [herr, mul_zero]; exact mul_nonneg hδ (Matrix.frobeniusNorm_nonneg _)
  · simp only [herr, ↓reduceIte] at hτ
    exact (le_div_iff₀ (lt_of_le_of_ne (Matrix.frobeniusNorm_nonneg _) (Ne.symm herr))).mp hτ

/-- Relative TT-HOSVD retraction error criterion $\|\overline{\bm{Y}}_{t_n+\tau} -
\bm{Y}_{t_n+\tau}\|_F \le \delta_{\mathrm{rank}} \|\overline{\bm{Y}}_{t_n+\tau}\|_F$. -/
def retractRelErrorLe {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (δ_rank : ℝ) (Y : ((i : Fin d) → Fin (n i + 1)) → ℝ) (τ : ℝ) : Prop :=
  Matrix.frobeniusNorm (eulerProjectStep a b n τ Y - eulerRetractStep a b n r hr0 hrd τ Y) ≤
    δ_rank * Matrix.frobeniusNorm (eulerProjectStep a b n τ Y)

/-- Quotient form of `retractRelErrorLe` whenever the unretracted Euler iterate is nonzero. -/
theorem retractRelErrorLe_iff_div_le {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (δ_rank : ℝ)
    {Y : ((i : Fin d) → Fin (n i + 1)) → ℝ} {τ : ℝ} (hne : eulerProjectStep a b n τ Y ≠ 0) :
    retractRelErrorLe a b n r hr0 hrd δ_rank Y τ ↔
      Matrix.frobeniusNorm (eulerProjectStep a b n τ Y - eulerRetractStep a b n r hr0 hrd τ Y) /
        Matrix.frobeniusNorm (eulerProjectStep a b n τ Y) ≤ δ_rank :=
  (div_le_iff₀ (lt_of_le_of_ne (Matrix.frobeniusNorm_nonneg _)
    (Ne.symm ((Matrix.frobeniusNorm_eq_zero _).not.mpr hne)))).symm

/-- At $\tau = 0$, `retractRelErrorLe` holds for every rank-`r` iterate `Y` and `0 ≤ δ_rank`. -/
theorem retractRelErrorLe_zero {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    {δ_rank : ℝ} (hδ : 0 ≤ δ_rank) {Y : ((i : Fin d) → Fin (n i + 1)) → ℝ}
    (hY : AdmitsTTWithRanks r Y) : retractRelErrorLe a b n r hr0 hrd δ_rank Y 0 := by
  rw [retractRelErrorLe, eulerRetractStep_def]
  have hp0 : eulerProjectStep a b n 0 Y = Y := by simp [eulerProjectStep_def]
  rw [hp0, ttHosvdRound_eq_self_of_admitsTTWithRanks r hr0 hrd hY, sub_self,
    Matrix.frobeniusNorm_zero]
  exact mul_nonneg hδ (Matrix.frobeniusNorm_nonneg Y)

/-- Combined adaptive explicit Euler step size
$\tau_n = \min\{\tau_{\max}, \tau_\lambda, \tau_{\mathrm{proj}}, \tau_{\mathrm{rank}}, T - t_n\}$.
-/
def adaptiveEulerStepSize (τ_max τ_lam τ_proj τ_rank T t : ℝ) : ℝ :=
  min τ_max (min τ_lam (min τ_proj (min τ_rank (T - t))))
theorem adaptiveEulerStepSize_def (τ_max τ_lam τ_proj τ_rank T t : ℝ) :
    adaptiveEulerStepSize τ_max τ_lam τ_proj τ_rank T t =
      min τ_max (min τ_lam (min τ_proj (min τ_rank (T - t)))) := rfl

/-- Positivity, individual criterion bounds, and terminal-time landing $t + \tau \le T$ for
`adaptiveEulerStepSize`. -/
theorem adaptiveEulerStepSize_properties {τ_max τ_lam τ_proj τ_rank T t : ℝ}
    (hmax : 0 < τ_max) (hlam : 0 < τ_lam) (hproj : 0 < τ_proj) (hrank : 0 < τ_rank) (ht : t < T) :
    let τ := adaptiveEulerStepSize τ_max τ_lam τ_proj τ_rank T t
    0 < τ ∧ τ ≤ τ_max ∧ τ ≤ τ_lam ∧ τ ≤ τ_proj ∧ τ ≤ τ_rank ∧ τ ≤ T - t ∧ t + τ ≤ T := by
  intro τ
  have hpos : 0 < τ := lt_min hmax (lt_min hlam (lt_min hproj (lt_min hrank (sub_pos.mpr ht))))
  have h2345 := min_le_right τ_max (min τ_lam (min τ_proj (min τ_rank (T - t))))
  have h345 := h2345.trans (min_le_right _ _)
  have h45 := h345.trans (min_le_right _ _)
  have h5 : τ ≤ T - t := h45.trans (min_le_right _ _)
  exact ⟨hpos, min_le_left _ _, h2345.trans (min_le_left _ _), h345.trans (min_le_left _ _),
    h45.trans (min_le_left _ _), h5, by linarith⟩

/-- Top-degree order-$(d-1)$ slice $\bm{Y}^k = (\bm{Y}[\bm{\alpha}])_{\alpha_k = n_k}$ along mode
$k$ used for adaptive polynomial degree reduction. -/
def topDegreeSlice {d : ℕ} (n : Fin d → ℕ) (k : Fin d) (Y : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    ((j : {j : Fin d // j ≠ k}) → Fin (n j.1 + 1)) → ℝ :=
  fun rest ↦ Y ((Equiv.piSplitAt k (fun i ↦ Fin (n i + 1))).symm (Fin.last (n k), rest))
theorem topDegreeSlice_def {d : ℕ} (n : Fin d → ℕ) (k : Fin d)
    (Y : ((i : Fin d) → Fin (n i + 1)) → ℝ) (rest : (j : {j : Fin d // j ≠ k}) → Fin (n j.1 + 1)) :
    topDegreeSlice n k Y rest =
      Y ((Equiv.piSplitAt k (fun i ↦ Fin (n i + 1))).symm (Fin.last (n k), rest)) := rfl

/-- Coordinatewise degree bound after decrementing mode `k` from `n k` to `n k - 1`. -/
theorem update_pred_le {d : ℕ} (n : Fin d → ℕ) (k i : Fin d) :
    Function.update n k (n k - 1) i ≤ n i := by
  by_cases h : i = k <;> [subst h; skip] <;> simp [*]

/-- Adaptive mode-`k` polynomial degree truncation mapping $\mathbb{R}^{\bm{n}+1}$ to
$\mathbb{R}^{\mathrm{update}(\bm{n}, k, n_k - 1) + 1}$ by discarding the slice $\alpha_k = n_k$. -/
def truncateModeDegree {d : ℕ} (n : Fin d → ℕ) (k : Fin d)
    (Y : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    ((i : Fin d) → Fin (Function.update n k (n k - 1) i + 1)) → ℝ :=
  discreteProjOp (update_pred_le n k) Y
theorem truncateModeDegree_def {d : ℕ} (n : Fin d → ℕ) (k : Fin d)
    (Y : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    truncateModeDegree n k Y = discreteProjOp (update_pred_le n k) Y := rfl

/-- Mode-`k` polynomial degree truncation preserves `AdmitsTTWithRanks r`. -/
theorem admitsTTWithRanks_truncateModeDegree {d : ℕ} (n : Fin d → ℕ) (k : Fin d)
    {r : Fin (d + 1) → ℕ} {Y : ((i : Fin d) → Fin (n i + 1)) → ℝ} (hY : AdmitsTTWithRanks r Y) :
    AdmitsTTWithRanks r (truncateModeDegree n k Y) :=
  admitsTTWithRanks_discreteProjOp (update_pred_le n k) hY

/-- When $1 \le n_k$, the Frobenius and $L^2(K)$ truncation error of `truncateModeDegree n k Y`
equals $\|\bm{Y}^k\|_F = \mathrm{frobeniusNorm}(\mathrm{topDegreeSlice}\,n\,k\,Y)$. -/
theorem frobeniusNorm_truncateModeDegree_sub_eq_topDegreeSlice {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {n : Fin d → ℕ} {k : Fin d} (hk : 1 ≤ n k)
    (Y : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    Matrix.frobeniusNorm
        (discreteZeroExtend (update_pred_le n k) (truncateModeDegree n k Y) - Y) =
      Matrix.frobeniusNorm (topDegreeSlice n k Y) ∧
    (∫ x in hypercube a b,
        (polyEval a b (Function.update n k (n k - 1)) (truncateModeDegree n k Y) x -
          polyEval a b n Y x) ^ 2) =
      (Matrix.frobeniusNorm (topDegreeSlice n k Y)) ^ 2 := by
  let n' := Function.update n k (n k - 1)
  let sp := Equiv.piSplitAt k (fun i : Fin d ↦ Fin (n i + 1))
  have hcond : ∀ α : (i : Fin d) → Fin (n i + 1),
      (¬ ∀ i, (α i).1 ≤ n' i) ↔ α k = Fin.last (n k) := fun α ↦ ⟨fun hnot ↦ by
    by_contra hne; apply hnot; intro i; by_cases hik : i = k
    · subst hik; simp only [n', Function.update_self]
      have hlt := lt_of_le_of_ne (Nat.le_of_lt_succ (α i).2) (fun heq ↦ hne (Fin.ext heq)); omega
    · simp only [n', Function.update_of_ne hik]; exact Nat.le_of_lt_succ (α i).2,
    fun hlast hall ↦ by have hle := hall k; simp [n', hlast] at hle; omega⟩
  have hsum_eq : (∑ α ∈ Finset.univ.filter
        (fun α : (i : Fin d) → Fin (n i + 1) ↦ ¬ ∀ i, (α i).1 ≤ n' i), (Y α) ^ 2) =
      (Matrix.frobeniusNorm (topDegreeSlice n k Y)) ^ 2 := by
    rw [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def]; simp_rw [← sq, topDegreeSlice_def]
    let emb : ((j : {j : Fin d // j ≠ k}) → Fin (n j.1 + 1)) →
        ((i : Fin d) → Fin (n i + 1)) := fun rest ↦ sp.symm (Fin.last (n k), rest)
    have himg : Finset.univ.filter
        (fun α : (i : Fin d) → Fin (n i + 1) ↦ ¬ ∀ i, (α i).1 ≤ n' i) =
        Finset.univ.image emb := by
      ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcond, Finset.mem_image]
      refine ⟨fun hlast ↦ ⟨(sp α).2, ?_⟩, ?_⟩
      · change sp.symm (Fin.last (n k), (sp α).2) = α
        have h1 : (sp α).1 = Fin.last (n k) := hlast; rw [← h1, Prod.mk.eta, sp.symm_apply_apply]
      · rintro ⟨rest, rfl⟩; change (sp (sp.symm (Fin.last (n k), rest))).1 = Fin.last (n k)
        rw [sp.apply_symm_apply]
    rw [himg, Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj (sp.symm.injective h)).2]
  have hint := integral_polyProjOp_sub_sq_eq hab (update_pred_le n k) Y
  have hfrob := integral_polyProjOp_sub_sq_eq_frobeniusNorm_sub_sq hab (update_pred_le n k) Y
  rw [polyProjOp_polyEval_eq hab (update_pred_le n k) Y, ← truncateModeDegree_def] at hint hfrob
  exact ⟨(sq_eq_sq₀ (Matrix.frobeniusNorm_nonneg _) (Matrix.frobeniusNorm_nonneg _)).mp
    (hfrob.symm.trans (hint.trans hsum_eq)), hint.trans hsum_eq⟩

/-- Componentwise rank cap $\hat{\bm{r}} = \max\{\bm{r}, \bm{r}_\infty\}$ combining `r` with the
standard normal FTT bond rank $\bm{r}_\infty = (1, 2, \dots, 2, 1)$. -/
def adaptiveRankCap {d : ℕ} (r : Fin (d + 1) → ℕ) (k : Fin (d + 1)) : ℕ :=
  max (r k) (scaleBondRank 2 (fun _ ↦ 1) k)
theorem adaptiveRankCap_def {d : ℕ} (r : Fin (d + 1) → ℕ) (k : Fin (d + 1)) :
    adaptiveRankCap r k = max (r k) (scaleBondRank 2 (fun _ ↦ 1) k) := rfl

/-- Boundary and interior properties of `adaptiveRankCap`: preserves unit boundary ranks and
dominates both `r k` and `2` on interior bonds $0 < k < d$. -/
theorem adaptiveRankCap_properties {d : ℕ} {r : Fin (d + 1) → ℕ}
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) :
    adaptiveRankCap r 0 = 1 ∧ adaptiveRankCap r (Fin.last d) = 1 ∧
      (∀ k, r k ≤ adaptiveRankCap r k) ∧
      ∀ k : Fin (d + 1), 0 < k.1 → k.1 < d → 2 ≤ adaptiveRankCap r k := by
  refine ⟨by simp [adaptiveRankCap_def, hr0], by simp [adaptiveRankCap_def, hrd],
    fun _ ↦ le_max_left _ _, fun k hk0 hkd ↦ ?_⟩
  rw [adaptiveRankCap_def, scaleBondRank_interior 2 (fun _ ↦ 1) hk0.ne' hkd.ne, mul_one]
  exact le_max_right _ _

end AdaptiveEulerScheme

/-! ### 4. Dynamical Low-Rank Approximation, Model Evaluation, and Reverse Sampling -/

section DLRAEvaluationAndSampling

private lemma starProjection_transport {F E : Type*} [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : F ≃ₗ[ℝ] E) (V : Submodule ℝ F)
    [hU : (V.map e.toLinearMap).HasOrthogonalProjection] (Z : F) :
    let P : F →ₗ[ℝ] F := e.symm.toLinearMap.comp
      (((V.map e.toLinearMap).starProjection).toLinearMap.comp e.toLinearMap)
    P Z ∈ V ∧ (∀ W ∈ V, P W = W) ∧ P (P Z) = P Z ∧
      ∀ W ∈ V, ‖e (Z - P Z)‖ ≤ ‖e (Z - W)‖ := by
  let U : Submodule ℝ E := V.map e.toLinearMap
  let P : F →ₗ[ℝ] F := e.symm.toLinearMap.comp (U.starProjection.toLinearMap.comp e.toLinearMap)
  have heP : ∀ X : F, e (P X) = U.starProjection (e X) := fun X ↦
    e.apply_symm_apply (U.starProjection (e X))
  have hmem : P Z ∈ V := by
    obtain ⟨W, hWV, hWe⟩ := U.starProjection_apply_mem (e Z)
    exact e.injective (hWe.trans (heP Z).symm) ▸ hWV
  have hself : ∀ W ∈ V, P W = W := fun W hW ↦ e.injective <| by
    rw [heP]; exact Submodule.starProjection_eq_self_iff.mpr ⟨W, hW, rfl⟩
  refine ⟨hmem, hself, hself _ hmem, fun W hW ↦ ?_⟩
  have hUperp : Uᗮ.HasOrthogonalProjection := inferInstance
  have hW0 : Uᗮ.starProjection (e W) = 0 :=
    U.starProjection_orthogonal_apply_eq_zero ⟨W, hW, rfl⟩
  have horth : e (Z - P Z) = Uᗮ.starProjection (e (Z - W)) := by
    rw [map_sub, map_sub, heP, map_sub, hW0, sub_zero, U.starProjection_orthogonal_val]
  rw [horth]
  exact Uᗮ.norm_starProjection_apply_le (e (Z - W))

/-- Orthogonal projection (in Frobenius inner product) onto a linear subspace $V \subset
\mathbb{R}^{\bm{m}}$, transporting `Submodule.starProjection` across `Matrix.tensorEuclideanEquiv`.
-/
noncomputable def frobeniusOrthProj {d : ℕ} {m : Fin d → ℕ}
    (V : Submodule ℝ (((i : Fin d) → Fin (m i)) → ℝ)) :
    (((i : Fin d) → Fin (m i)) → ℝ) →ₗ[ℝ] (((i : Fin d) → Fin (m i)) → ℝ) :=
  Matrix.tensorEuclideanEquiv.symm.toLinearMap.comp
    (((V.map Matrix.tensorEuclideanEquiv.toLinearMap).starProjection).toLinearMap.comp
      Matrix.tensorEuclideanEquiv.toLinearMap)
theorem frobeniusOrthProj_def {d : ℕ} {m : Fin d → ℕ}
    (V : Submodule ℝ (((i : Fin d) → Fin (m i)) → ℝ)) :
    frobeniusOrthProj V = Matrix.tensorEuclideanEquiv.symm.toLinearMap.comp
      (((V.map Matrix.tensorEuclideanEquiv.toLinearMap).starProjection).toLinearMap.comp
        Matrix.tensorEuclideanEquiv.toLinearMap) := rfl

/-- Subspace membership, identity on $V$, idempotence, and Frobenius best-approximation property
$\|\bm{Z} - \mathcal{P}_V \bm{Z}\|_F \le \|\bm{Z} - \bm{W}\|_F$ ($\bm{W} \in V$) of
`frobeniusOrthProj` used in Dynamical Low-Rank Approximation. -/
theorem frobeniusOrthProj_properties {d : ℕ} {m : Fin d → ℕ}
    (V : Submodule ℝ (((i : Fin d) → Fin (m i)) → ℝ)) (Z : ((i : Fin d) → Fin (m i)) → ℝ) :
    frobeniusOrthProj V Z ∈ V ∧ (∀ W ∈ V, frobeniusOrthProj V W = W) ∧
      frobeniusOrthProj V (frobeniusOrthProj V Z) = frobeniusOrthProj V Z ∧
      ∀ W ∈ V, Matrix.frobeniusNorm (Z - frobeniusOrthProj V Z) ≤
        Matrix.frobeniusNorm (Z - W) := by
  obtain ⟨hmem, hself, hidem, hbest⟩ := starProjection_transport Matrix.tensorEuclideanEquiv V Z
  refine ⟨hmem, hself, hidem, fun W hW ↦ ?_⟩
  rw [Matrix.frobeniusNorm_eq_norm, Matrix.frobeniusNorm_eq_norm]
  exact hbest W hW

/-- Monotonicity of bond ranks along a rank-nonincreasing sequence of iterates:
$\bm{r}_{\mathrm{step}} \le \bm{r}_0$. -/
theorem bondRank_le_initial_of_antitone_step {d : ℕ} (r_seq : ℕ → Fin (d + 1) → ℕ)
    (hmono : ∀ step k, r_seq (step + 1) k ≤ r_seq step k) (step : ℕ) (k : Fin (d + 1)) :
    r_seq step k ≤ r_seq 0 k := by
  induction step with
  | zero => exact le_rfl
  | succ s ih => exact (hmono s k).trans ih

/-- Projector-splitting DLRA under-parametrization barrier: if the bond-rank sequence is
monotonically nonincreasing and some interior initial bond satisfies $r_{0,k} < 2$, then no iterate
$\bm{Y}$ of TT rank $\bm{r}_{\mathrm{step}}$ can represent `stdNormalPotential d` on
`hypercube a b`. -/
theorem dlra_underparametrized_ne_stdNormalPotential {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {r_seq : ℕ → Fin (d + 1) → ℕ}
    (hmono : ∀ step k, r_seq (step + 1) k ≤ r_seq step k)
    (hinit : ∃ k : Fin (d + 1), 0 < k.1 ∧ k.1 < d ∧ r_seq 0 k < 2)
    (step : ℕ) (deg : Fin d → ℕ) {Y : ((i : Fin d) → Fin (deg i + 1)) → ℝ}
    (hY : AdmitsTTWithRanks (r_seq step) Y) :
    ∃ x ∈ hypercube a b, polyEval a b deg Y x ≠ stdNormalPotential d x := by
  by_contra h; push Not at h
  obtain ⟨_, _, F, hF⟩ := admitsFTTRep_polyEval_of_admitsTTWithRanks a b deg (hypercube a b) hY
  obtain ⟨k, hk0, hkd, hk_lt⟩ := hinit
  have h2 : 2 ≤ r_seq step k := by
    simpa using two_le_bondRank_stdNormalPotential hab F
      (fun x hx ↦ (hF x hx).trans (h x hx)) hk0 hkd
  have hle := bondRank_le_initial_of_antitone_step r_seq hmono step k
  omega

/-- Arbitrary-time grid floor lookup for low-rank trajectory evaluation: for any strictly
increasing time grid $0 = t_0 < t_1 < \dots < t_N = T$ and query time $t^\ast \in [0, T)$, there
exists $k \in \{0, \dots, N-1\}$ with $t_k = \max\{t_j \le t^\ast\}$, $t_k \le t^\ast < t_{k+1}$,
and $0 \le t^\ast - t_k \le t_{k+1} - t_k$. -/
theorem exists_timeGrid_floor_step {N : ℕ} {T : ℝ} (tGrid : Fin (N + 1) → ℝ)
    (hmono : StrictMono tGrid) (h0 : tGrid 0 = 0) (hN : tGrid (Fin.last N) = T)
    {t_star : ℝ} (ht0 : 0 ≤ t_star) (htT : t_star < T) :
    ∃ k : Fin N, tGrid k.castSucc ≤ t_star ∧ t_star < tGrid k.succ ∧
      (∀ j : Fin (N + 1), tGrid j ≤ t_star → tGrid j ≤ tGrid k.castSucc) ∧
      0 ≤ t_star - tGrid k.castSucc ∧
      t_star - tGrid k.castSucc ≤ tGrid k.succ - tGrid k.castSucc := by
  have hbracket : ∃ k : Fin N, tGrid k.castSucc ≤ t_star ∧ t_star < tGrid k.succ := by
    induction N generalizing T with
    | zero =>
      have heq : (0 : Fin 1) = Fin.last 0 := rfl; linarith [h0.symm.trans (heq ▸ hN)]
    | succ M ih =>
      by_cases hlast : tGrid (Fin.last M).castSucc ≤ t_star
      · exact ⟨Fin.last M, hlast, by rwa [Fin.succ_last, hN]⟩
      · push Not at hlast
        obtain ⟨k₀, hk₀_le, hk₀_lt⟩ := ih (fun j ↦ tGrid j.castSucc)
          (fun _ _ hlt ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hlt)) h0 rfl hlast
        exact ⟨k₀.castSucc, hk₀_le, by rwa [← Fin.castSucc_succ]⟩
  obtain ⟨k, hle, hlt⟩ := hbracket
  refine ⟨k, hle, hlt, fun j hj ↦ ?_, sub_nonneg.mpr hle, by linarith⟩
  exact hmono.monotone (Fin.le_castSucc_iff.mpr (hmono.lt_iff_lt.mp (lt_of_le_of_lt hj hlt)))

/-- Fast matrix-chain polynomial evaluation $v_{\bm{Y}}(x) = Y_1^{x_1} Y_2^{x_2} \cdots Y_d^{x_d}$
for any Tensor Train decomposition `T` in the orthonormal Legendre basis. -/
theorem polyEval_eq_fttPrefixMat {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TensorTrain.TTDecomposition d (fun i ↦ n i + 1) r ℝ) (x : Fin d → ℝ) :
    polyEval a b n T.eval x =
      TensorTrain.fttPrefixMat
        (fun i (α : Fin (n i + 1)) s ↦ orthonormalLegendre (a i) (b i) α.1 s) T d le_rfl x
        ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩ := by
  rw [← fttEval_eq_polyEval, TensorTrain.fttEval_def]

/-- Total core storage bound $\sum_{i=1}^d r_{i-1} (n_i + 1) r_i \le d (N + 1) R_{\max}^2$ for a
polynomial Tensor Train of degree $\bm{n} \le N$ and bond rank $\bm{r} \le R_{\max}$. -/
theorem storageCount_polyTT_le {d N Rmax : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (hn : ∀ i : Fin d, n i ≤ N) (hr : ∀ k : Fin (d + 1), r k ≤ Rmax) :
    TensorTrain.storageCount d (fun i ↦ n i + 1) r ≤ d * (N + 1) * Rmax ^ 2 :=
  TensorTrain.storageCount_le_mul_sq (fun i ↦ Nat.succ_le_succ (hn i)) hr

/-- Score-consistent Euler–Maruyama reverse-time sampling step
$z + \tau (z - (2 - \lambda)\nabla v_{\mathrm{surr}}(z)) + \sqrt{2(1 - \lambda)\tau}\,\xi$ where
$v_{\mathrm{surr}} \approx -\log \pi_{T - t}$. -/
noncomputable def reverseSamplingStep {d : ℕ} (v_surr : (Fin d → ℝ) → ℝ)
    (lam τ : ℝ) (z ξ : Fin d → ℝ) : Fin d → ℝ :=
  z + τ • (z - (2 - lam) • (gradVec v_surr z).ofLp) + Real.sqrt (2 * (1 - lam) * τ) • ξ
theorem reverseSamplingStep_def {d : ℕ} (v_surr : (Fin d → ℝ) → ℝ) (lam τ : ℝ) (z ξ : Fin d → ℝ) :
    reverseSamplingStep v_surr lam τ z ξ =
      z + τ • (z - (2 - lam) • (gradVec v_surr z).ofLp) + Real.sqrt (2 * (1 - lam) * τ) • ξ := rfl
@[simp] theorem reverseSamplingStep_apply {d : ℕ} (v_surr : (Fin d → ℝ) → ℝ)
    (lam τ : ℝ) (z ξ : Fin d → ℝ) (i : Fin d) : reverseSamplingStep v_surr lam τ z ξ i =
      z i + τ * (z i - (2 - lam) * (gradVec v_surr z).ofLp i) +
        Real.sqrt (2 * (1 - lam) * τ) * ξ i := rfl

/-- Unadjusted Langevin postprocessing step $z - \tau \nabla v_{\mathrm{surr}}(z) +
\sqrt{2\tau}\,\xi$. -/
noncomputable def langevinPostStep {d : ℕ} (v_surr : (Fin d → ℝ) → ℝ)
    (τ : ℝ) (z ξ : Fin d → ℝ) : Fin d → ℝ :=
  z - τ • (gradVec v_surr z).ofLp + Real.sqrt (2 * τ) • ξ
theorem langevinPostStep_def {d : ℕ} (v_surr : (Fin d → ℝ) → ℝ) (τ : ℝ) (z ξ : Fin d → ℝ) :
    langevinPostStep v_surr τ z ξ = z - τ • (gradVec v_surr z).ofLp + Real.sqrt (2 * τ) • ξ := rfl
@[simp] theorem langevinPostStep_apply {d : ℕ} (v_surr : (Fin d → ℝ) → ℝ)
    (τ : ℝ) (z ξ : Fin d → ℝ) (i : Fin d) : langevinPostStep v_surr τ z ξ i =
      z i - τ * (gradVec v_surr z).ofLp i + Real.sqrt (2 * τ) * ξ i := rfl

/-- Coordinate partial derivative $\partial_{x_i} v_\infty(z) = z_i$ of `stdNormalPotential`. -/
@[simp] theorem partialDeriv_stdNormalPotential (d : ℕ) (i : Fin d) (z : Fin d → ℝ) :
    partialDeriv i (stdNormalPotential d) z = z i := by
  have hsum : stdNormalPotential d = fun y ↦ ∑ j : Fin d, (1 / 2 : ℝ) * y j ^ 2 :=
    funext fun y ↦ by rw [stdNormalPotential_def, Finset.mul_sum]
  rw [hsum, partialDeriv_sum_coord (fun _ s ↦ (1 / 2 : ℝ) * s ^ 2) i z]
  have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) (z i) (z i) := by
    convert (hasDerivAt_pow 2 (z i)).const_mul (1 / 2 : ℝ) using 1; ring
  exact hd.deriv

/-- Euclidean gradient $\nabla v_\infty(z) = z$ of `stdNormalPotential`. -/
theorem gradVec_stdNormalPotential_ofLp (d : ℕ) (z : Fin d → ℝ) :
    (gradVec (stdNormalPotential d) z).ofLp = z :=
  funext fun i ↦ partialDeriv_stdNormalPotential d i z

/-- Exact drift consistency of `reverseSamplingStep` with `reverseDrift`: when
$v_{\mathrm{surr}}(y) = -\log \pi_{T - t}(y)$, $z - (2 - \lambda) \nabla v_{\mathrm{surr}}(z) =
\mathrm{reverseDrift}\,\pi\,T\,t\,\lambda\,z$, and for `stdNormalPotential d` at $\lambda = 1$ the
deterministic flow step fixes every state $z$. -/
theorem reverseSamplingStep_drift_and_stationary {d : ℕ}
    (π : ℝ → (Fin d → ℝ) → ℝ) (T t lam τ : ℝ) {v_surr : (Fin d → ℝ) → ℝ}
    (hv : ∀ y, v_surr y = -Real.log (π (T - t) y)) (z : Fin d → ℝ) :
    z - (2 - lam) • (gradVec v_surr z).ofLp = reverseDrift π T t lam z ∧
      reverseSamplingStep (stdNormalPotential d) 1 τ z 0 = z := by
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · rw [funext hv, gradVec_neg, WithLp.ofLp_neg, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul, reverseDrift_apply]
    ring
  · rw [reverseSamplingStep_apply, gradVec_ofLp_apply, partialDeriv_stdNormalPotential]
    simp only [sub_self, mul_zero, zero_mul, Real.sqrt_zero, Pi.zero_apply, add_zero]
    ring

/-- Sign-discrepancy witness: replacing the minus sign in `reverseSamplingStep` by `+` on
`stdNormalPotential d` at $\lambda = 1$ yields $(1 + 2\tau) z$, strictly expanding the Euclidean
norm whenever $0 < \tau$ and $z \neq 0$. -/
theorem norm_lt_reverseSamplingPlus_stdNormal {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {z : Fin d → ℝ} (hz : z ≠ 0) :
    z + τ • (z + (2 - (1 : ℝ)) • (gradVec (stdNormalPotential d) z).ofLp) =
        ((1 + 2 * τ) : ℝ) • z ∧
      ‖WithLp.toLp 2 z‖ <
        ‖WithLp.toLp 2
          (z + τ • (z + (2 - (1 : ℝ)) • (gradVec (stdNormalPotential d) z).ofLp))‖ := by
  have heq : z + τ • (z + (2 - (1 : ℝ)) • (gradVec (stdNormalPotential d) z).ofLp) =
      ((1 + 2 * τ) : ℝ) • z := by
    rw [gradVec_stdNormalPotential_ofLp]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨heq, ?_⟩; rw [heq]
  have hnorm_pos : 0 < ‖WithLp.toLp 2 z‖ :=
    norm_pos_iff.mpr fun h0 ↦ hz (by simpa using congr_arg WithLp.ofLp h0)
  have hsmul : WithLp.toLp 2 (((1 + 2 * τ) : ℝ) • z) = (1 + 2 * τ) • WithLp.toLp 2 z := rfl
  rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]; nlinarith

/-- Symmetric positive definiteness of regularized Gram precision matrices
$\Sigma^{-1} = A^\intercal A + \varepsilon I_d$ for every $A \in \mathbb{R}^{d \times d}$ and
$\varepsilon > 0$. -/
theorem posDef_transpose_mul_self_add_smul_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    (Aᵀ * A + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · change (Aᵀ * A + ε • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ = _
    simp [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have hx_pos : 0 < x ⬝ᵥ x := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have hgram_nn : 0 ≤ (A *ᵥ x) ⬝ᵥ (A *ᵥ x) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((A *ᵥ x) i)
    have hexp : star x ⬝ᵥ ((Aᵀ * A + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x) =
        (A *ᵥ x) ⬝ᵥ (A *ᵥ x) + ε * (x ⬝ᵥ x) := by
      rw [star_trivial, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hexp]; linarith [mul_pos hε hx_pos]

/-- Exact Ornstein–Uhlenbeck transition covariance integral
$\int_0^t 2 e^{2(s - t)}\,\mathrm{d}s = 1 - e^{-2t}$ yielding $\Sigma(t) = (1 - e^{-2t}) I_d$. -/
theorem integral_two_mul_exp_two_mul_sub (t : ℝ) :
    (∫ s in (0 : ℝ)..t, 2 * Real.exp (2 * (s - t))) = 1 - Real.exp (-2 * t) := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ Real.exp (2 * (u - t))) (2 * Real.exp (2 * (s - t))) s :=
    fun s _ ↦ by convert (((hasDerivAt_id' s).sub_const t).const_mul (2 : ℝ)).exp using 1; ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ 2 * Real.exp (2 * (s - t))) volume 0 t :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
      ).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; simp [sub_self]

end DLRAEvaluationAndSampling

end Papers.arxiv_2402_15285
