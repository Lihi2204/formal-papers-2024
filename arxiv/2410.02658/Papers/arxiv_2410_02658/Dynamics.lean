module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren Conger, Antoine P. Leeman, Franca
   Hoffmann, "Convex Constrained Controller Synthesis for Evolution Equations",
   arXiv:2410.02658, https://arxiv.org/abs/2410.02658. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.LinearIndependent.LinearPMap.Comp
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Tactic.Abel

/-!
# Strong and Weak Discrete-Time Dynamics and Full-Horizon Lifted Block Operators

This module formalizes the Hilbert-space discrete-time evolution equations, weak test-function
formulations, causal feedback laws, full-horizon lifted block operators, and constructive
Neumann-series invertibility of causal unit-diagonal upper block-triangular partial linear
operators under standard Lean axioms for Lauren Conger, Antoine P. Leeman, and Franca Hoffmann,
*Convex Constrained Controller Synthesis for Evolution Equations* (`arXiv:2410.02658`).

## Main declarations

* `Papers.arxiv_2410_02658.HorizonSpace`: the full-horizon $\ell^2$-product Hilbert space
  $\mathscr{H} := \mathcal{H}^{\otimes (T + 1)}$ modeled as `PiLp 2 (fun _ : Fin (T + 1) ↦ H)`,
  with coordinate injection `horizonSingle`, projection `horizonProj`, and disturbance packing
  `packDisturbance`.
* `Papers.arxiv_2410_02658.StrongStateDynamics`,
  `Papers.arxiv_2410_02658.StrongOutputDynamics`, `Papers.arxiv_2410_02658.StrongDynamics`,
  `Papers.arxiv_2410_02658.WeakStateDynamics`, `Papers.arxiv_2410_02658.WeakOutputDynamics`,
  `Papers.arxiv_2410_02658.WeakDynamics`: step-wise strong and weak discrete-time evolution and
  observation equations on Hilbert spaces, with `StrongDynamics.weakDynamics` for densely defined
  operators and the finite-dimensional Euclidean equivalence
  `strongDynamics_iff_weakDynamics_euclidean`.
* `Papers.arxiv_2410_02658.StepWeakFeedback`, `Papers.arxiv_2410_02658.sub_lt_succ`: step-wise
  weak causal feedback law parameterized by partially defined operator gains
  $K^{t, \tau} : \mathscr{D}(K^{t, \tau}) \subseteq \mathcal{U} \to \mathcal{Z}$.
* `Papers.arxiv_2410_02658.horizonShiftOp`, `Papers.arxiv_2410_02658.horizonDiagOp`,
  `Papers.arxiv_2410_02658.horizonJointDomain`: full-horizon lifted superdiagonal shift operators
  $\mathcal{A}, \mathcal{B}$, block-diagonal observation operator $\mathcal{C}$, and joint test
  domain $\bar{\mathcal{D}} = \mathscr{D}(\mathcal{A}) \cap \mathscr{D}(\mathcal{B})$, together
  with `FullHorizonStateDynamics`, `FullHorizonOutputDynamics`, `FullHorizonFeedback`, and their
  equivalences `weakStateDynamics_iff_fullHorizonStateDynamics` and
  `weakOutputDynamics_iff_fullHorizonOutputDynamics` with the step-wise weak formulations.
* `Papers.arxiv_2410_02658.IsUpperBlockTriangular`,
  `Papers.arxiv_2410_02658.IsLowerBlockTriangular`,
  `Papers.arxiv_2410_02658.upperBlockTriangularOp`,
  `Papers.arxiv_2410_02658.HasIdentityDiag`: causal upper block-triangular partial linear
  operators on `HorizonSpace`, block-entry extraction `blockEntry`, synthesis of causal gain
  families (`stepWeakFeedback_iff_fullHorizonFeedback`), bounded-operator adjoint duality between
  upper and lower block-triangularity, and constructive Neumann-series invertibility
  (`IsUpperBlockTriangular.ker_eq_bot`, `IsUpperBlockTriangular.range_eq_domain`,
  `IsUpperBlockTriangular.inverse`, `HasIdentityDiag.inverse`).

## Source correspondence

* Section 2.1 (`Notation`, `arxiv.tex` lines 78–83): `HorizonSpace`, `horizonSingle`,
  `horizonProj`, `horizonSpace_inner_apply`.
* Section 2.2 (`Strong and Weak Forms of the Dynamics`, `arxiv.tex` lines 84–121):
  `StrongStateDynamics`, `StrongOutputDynamics`, `StrongDynamics`, `WeakStateDynamics`,
  `WeakOutputDynamics`, `WeakDynamics`, `StrongDynamics.weakDynamics`, `toPMap_top_adjoint_eq`,
  `strongDynamics_iff_weakDynamics_euclidean`.
* Section 2.3 (`System Level Synthesis`, `arxiv.tex` lines 139–160): `StepWeakFeedback`.
* Section 3 (`Results`, `arxiv.tex` lines 163–215): `packDisturbance`, `horizonShiftOp`,
  `horizonDiagOp`, `horizonJointDomain`, `FullHorizonStateDynamics`, `FullHorizonOutputDynamics`,
  `FullHorizonFeedback`, `weakStateDynamics_iff_fullHorizonStateDynamics`,
  `weakOutputDynamics_iff_fullHorizonOutputDynamics`, `IsUpperBlockTriangular`,
  `upperBlockTriangularOp`, `stepWeakFeedback_iff_fullHorizonFeedback`,
  `isUpperBlockTriangular_toPMap_iff_adjoint_isLowerBlockTriangular`, `HasIdentityDiag`, and the
  unit-diagonal upper block-triangular invertibility theorems.

## Formalization Notes

None.
-/

@[expose] public section

namespace LinearPMap
export PaperLib.LinearPMap (range range_def mem_range mem_range_iff_exists_mem apply_mem_range
  range_zero range_bot range_neg range_mono toPMap_range graph_map_snd_eq_range'
  inverse_domain_eq_range inverse_range_eq_domain pcomp pcomp_def pcomp_domain pcomp_domain_le
  mem_pcomp_domain apply_mem_domain_of_mem_pcomp_domain pcomp_apply pcomp_apply_mk pcomp_eq_comp
  pcomp_zero zero_pcomp pcomp_bot bot_pcomp pcomp_mono mem_ker_pcomp ker_le_ker_pcomp pcomp_assoc
  id id_def id_domain id_graph id_ker id_range id_apply id_pcomp pcomp_id mem_graph_pcomp)
end LinearPMap

namespace Papers.arxiv_2410_02658

noncomputable section

open Finset WithLp
open scoped InnerProductSpace

/-! ### Full-horizon $\ell^2$-product Hilbert space -/

/-- The $(T + 1)$-step full-horizon $\ell^2$-product space $\mathscr{H} := \mathcal{H}^{\otimes
(T + 1)}$, modeled on `PiLp 2 (fun _ : Fin (T + 1) ↦ H)`. -/
abbrev HorizonSpace (T : ℕ) (H : Type*) : Type _ := PiLp 2 (fun _ : Fin (T + 1) ↦ H)

section HorizonSpaceAPI

/-- Coordinate injection $\iota_t : \mathcal{H} \to \mathscr{H}$ placing $v \in \mathcal{H}$ at
time slot $t \in \{0, \dots, T\}$ and $0$ elsewhere. -/
def horizonSingle (T : ℕ) {H : Type*} [AddCommGroup H] [Module ℝ H] (t : Fin (T + 1)) :
    H →ₗ[ℝ] HorizonSpace T H where
  toFun v := WithLp.toLp 2 (Pi.single t v)
  map_add' u v := by rw [Pi.single_add, WithLp.toLp_add]
  map_smul' c v := by rw [Pi.single_smul, WithLp.toLp_smul, RingHom.id_apply]

/-- Linear coordinate projection $\pi_t : \mathscr{H} \to \mathcal{H}$ extracting the $t$-th time
component of a full-horizon trajectory. -/
def horizonProj (T : ℕ) {H : Type*} [AddCommGroup H] [Module ℝ H] (t : Fin (T + 1)) :
    HorizonSpace T H →ₗ[ℝ] H where
  toFun x := x.ofLp t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Module

variable {T : ℕ} {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Definitional unfolding of `horizonSingle`. -/
theorem horizonSingle_def (t : Fin (T + 1)) (v : H) :
    horizonSingle T t v = WithLp.toLp 2 (Pi.single t v) := rfl

/-- Evaluating `horizonSingle T t v` at a time index `s` yields `if s = t then v else 0`. -/
theorem horizonSingle_apply (t s : Fin (T + 1)) (v : H) :
    horizonSingle T t v s = if s = t then v else 0 := Pi.single_apply t v s

/-- Evaluating `horizonSingle T t v` at the same time index `t` recovers `v`. -/
@[simp, grind =]
theorem horizonSingle_apply_same (t : Fin (T + 1)) (v : H) : horizonSingle T t v t = v := by
  rw [horizonSingle_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Evaluating `horizonSingle T t v` at any distinct time index `s ≠ t` yields `0`. -/
@[simp, grind =]
theorem horizonSingle_apply_of_ne {t s : Fin (T + 1)} (h : s ≠ t) (v : H) :
    horizonSingle T t v s = 0 := by
  rw [horizonSingle_apply, ite_eq_right_iff.mpr fun hst ↦ absurd hst h]

/-- `horizonSingle T t` is injective for every time index `t`. -/
theorem horizonSingle_injective (t : Fin (T + 1)) :
    Function.Injective (horizonSingle T (H := H) t) := fun _ _ huv ↦ by
  simpa using congrArg (fun x : HorizonSpace T H ↦ x t) huv

/-- `horizonSingle T t v = 0` if and only if `v = 0`. -/
@[simp]
theorem horizonSingle_eq_zero_iff (t : Fin (T + 1)) (v : H) :
    horizonSingle T t v = 0 ↔ v = 0 :=
  ⟨fun h ↦ horizonSingle_injective t (by simpa using h), fun h ↦ by simp [h]⟩

/-- Definitional unfolding of `horizonProj`. -/
theorem horizonProj_def (t : Fin (T + 1)) (x : HorizonSpace T H) : horizonProj T t x = x t := rfl

/-- Evaluating `horizonProj T t` at `x` returns `x t`. -/
@[simp, grind =]
theorem horizonProj_apply (t : Fin (T + 1)) (x : HorizonSpace T H) : horizonProj T t x = x t := rfl

/-- Coordinatewise evaluation of a finite sum in `HorizonSpace T H`. -/
@[simp]
theorem horizonSpace_sum_apply {ι : Type*} (s : Finset ι) (f : ι → HorizonSpace T H)
    (t : Fin (T + 1)) : (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t :=
  map_sum (horizonProj T t) f s

/-- Every full-horizon trajectory decomposes into the sum of its time-coordinate injections. -/
theorem horizonSpace_eq_sum_single (x : HorizonSpace T H) :
    x = ∑ t : Fin (T + 1), horizonSingle T t (x t) := by
  ext s
  rw [horizonSpace_sum_apply, Finset.sum_eq_single s]
  · simp
  · exact fun t _ hts ↦ horizonSingle_apply_of_ne hts.symm (x t)
  · exact fun hs ↦ absurd (Finset.mem_univ s) hs

end Module

section InnerProduct

variable {T : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The inner product on `HorizonSpace T H` is the sum of componentwise inner products. -/
@[simp]
theorem horizonSpace_inner_apply (x y : HorizonSpace T H) :
    ⟪x, y⟫_ℝ = ∑ t : Fin (T + 1), ⟪x t, y t⟫_ℝ := PiLp.inner_apply x y

/-- Pairing `x` on the right with `horizonSingle T t v` extracts `⟪x t, v⟫_ℝ`. -/
@[grind =]
theorem inner_horizonSingle_right (x : HorizonSpace T H) (t : Fin (T + 1)) (v : H) :
    ⟪x, horizonSingle T t v⟫_ℝ = ⟪x t, v⟫_ℝ := by
  rw [horizonSpace_inner_apply, Finset.sum_eq_single t]
  · simp
  · intro s _ hst; rw [horizonSingle_apply_of_ne hst, inner_zero_right]
  · exact fun ht ↦ absurd (Finset.mem_univ t) ht

/-- Pairing `horizonSingle T t v` on the left with `x` extracts `⟪v, x t⟫_ℝ`. -/
@[grind =]
theorem inner_horizonSingle_left (t : Fin (T + 1)) (v : H) (x : HorizonSpace T H) :
    ⟪horizonSingle T t v, x⟫_ℝ = ⟪v, x t⟫_ℝ := by
  rw [real_inner_comm, inner_horizonSingle_right, real_inner_comm]

/-- Inner product of two single-slot vectors in `HorizonSpace T H`. -/
theorem inner_horizonSingle_horizonSingle (s t : Fin (T + 1)) (u v : H) :
    ⟪horizonSingle T s u, horizonSingle T t v⟫_ℝ = if s = t then ⟪u, v⟫_ℝ else 0 := by
  rw [inner_horizonSingle_left, horizonSingle_apply]; split_ifs <;> simp

end InnerProduct

end HorizonSpaceAPI

/-! ### Disturbance packing -/

section PackDisturbance

variable {T : ℕ} {X : Type*}

/-- Packs an initial state $x^0 \in \mathcal{X}$ and a $T$-step disturbance sequence
$(w^0, \dots, w^{T-1})$ into $w_x = [x^0, w^0, \dots, w^{T-1}]^\top \in \mathscr{X}$. -/
def packDisturbance (x₀ : X) (w : Fin T → X) : HorizonSpace T X :=
  WithLp.toLp 2 (Fin.cons (α := fun _ ↦ X) x₀ w)

/-- Definitional unfolding of `packDisturbance`. -/
theorem packDisturbance_def (x₀ : X) (w : Fin T → X) :
    packDisturbance x₀ w = WithLp.toLp 2 (Fin.cons (α := fun _ ↦ X) x₀ w) := rfl

/-- At time $0$, `packDisturbance x₀ w` equals the initial state `x₀`. -/
@[simp, grind =]
theorem packDisturbance_zero (x₀ : X) (w : Fin T → X) : packDisturbance x₀ w 0 = x₀ := rfl

/-- At time `t.succ`, `packDisturbance x₀ w` equals `w t`. -/
@[simp, grind =]
theorem packDisturbance_succ (x₀ : X) (w : Fin T → X) (t : Fin T) :
    packDisturbance x₀ w t.succ = w t := Fin.cons_succ (α := fun _ ↦ X) x₀ w t

end PackDisturbance

/-! ### Step-wise strong and weak discrete-time dynamics -/

section StepDynamics

variable {T : ℕ} {X U Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Step-wise strong form of the discrete-time state evolution equation
$x^{t+1} = A^* x^t + B^* u^t + w_x^t$ for $t \in \{0, \dots, T - 1\}$. -/
def StrongStateDynamics [CompleteSpace X] (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (wx : Fin T → X)
    (x : HorizonSpace T X) (u : HorizonSpace T U) : Prop :=
  ∀ t : Fin T, ∃ (hx : x t.castSucc ∈ A.adjoint.domain) (hu : u t.castSucc ∈ B.adjoint.domain),
    x t.succ = A.adjoint ⟨x t.castSucc, hx⟩ + B.adjoint ⟨u t.castSucc, hu⟩ + wx t

/-- Definitional unfolding of `StrongStateDynamics`. -/
theorem strongStateDynamics_def [CompleteSpace X] (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U)
    (wx : Fin T → X) (x : HorizonSpace T X) (u : HorizonSpace T U) :
    StrongStateDynamics A B wx x u ↔
      ∀ t : Fin T, ∃ (hx : x t.castSucc ∈ A.adjoint.domain) (hu : u t.castSucc ∈ B.adjoint.domain),
        x t.succ = A.adjoint ⟨x t.castSucc, hx⟩ + B.adjoint ⟨u t.castSucc, hu⟩ + wx t := Iff.rfl

/-- Step-wise strong form of the observation equation $y^t = C^* x^t + w_y^t$ for
$t \in \{0, \dots, T\}$. -/
def StrongOutputDynamics [CompleteSpace Y] (C : Y →ₗ.[ℝ] X) (wy : HorizonSpace T Y)
    (x : HorizonSpace T X) (y : HorizonSpace T Y) : Prop :=
  ∀ t : Fin (T + 1), ∃ hx : x t ∈ C.adjoint.domain, y t = C.adjoint ⟨x t, hx⟩ + wy t

/-- Definitional unfolding of `StrongOutputDynamics`. -/
theorem strongOutputDynamics_def [CompleteSpace Y] (C : Y →ₗ.[ℝ] X) (wy : HorizonSpace T Y)
    (x : HorizonSpace T X) (y : HorizonSpace T Y) :
    StrongOutputDynamics C wy x y ↔
      ∀ t : Fin (T + 1), ∃ hx : x t ∈ C.adjoint.domain, y t = C.adjoint ⟨x t, hx⟩ + wy t := Iff.rfl

/-- Combined step-wise strong state and observation dynamics on Hilbert spaces. -/
def StrongDynamics [CompleteSpace X] [CompleteSpace Y]
    (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (C : Y →ₗ.[ℝ] X)
    (wx : Fin T → X) (wy : HorizonSpace T Y)
    (x : HorizonSpace T X) (u : HorizonSpace T U) (y : HorizonSpace T Y) : Prop :=
  StrongStateDynamics A B wx x u ∧ StrongOutputDynamics C wy x y

/-- Definitional unfolding of `StrongDynamics`. -/
theorem strongDynamics_def [CompleteSpace X] [CompleteSpace Y]
    (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (C : Y →ₗ.[ℝ] X)
    (wx : Fin T → X) (wy : HorizonSpace T Y)
    (x : HorizonSpace T X) (u : HorizonSpace T U) (y : HorizonSpace T Y) :
    StrongDynamics A B C wx wy x u y ↔
      StrongStateDynamics A B wx x u ∧ StrongOutputDynamics C wy x y := Iff.rfl

/-- Step-wise weak form of the discrete-time state evolution equation: for every
$t \in \{0, \dots, T - 1\}$ and $f \in \mathscr{D}(A) \cap \mathscr{D}(B)$,
$\langle x^{t+1}, f \rangle_{\mathcal{X}} = \langle x^t, A f \rangle_{\mathcal{X}} +
\langle u^t, B f \rangle_{\mathcal{U}} + \langle w_x^t, f \rangle_{\mathcal{X}}$. -/
def WeakStateDynamics (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (wx : Fin T → X)
    (x : HorizonSpace T X) (u : HorizonSpace T U) : Prop :=
  ∀ (t : Fin T) (f : X) (hfA : f ∈ A.domain) (hfB : f ∈ B.domain),
    ⟪x t.succ, f⟫_ℝ = ⟪x t.castSucc, A ⟨f, hfA⟩⟫_ℝ + ⟪u t.castSucc, B ⟨f, hfB⟩⟫_ℝ + ⟪wx t, f⟫_ℝ

/-- Definitional unfolding of `WeakStateDynamics`. -/
theorem weakStateDynamics_def (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (wx : Fin T → X)
    (x : HorizonSpace T X) (u : HorizonSpace T U) :
    WeakStateDynamics A B wx x u ↔
      ∀ (t : Fin T) (f : X) (hfA : f ∈ A.domain) (hfB : f ∈ B.domain),
        ⟪x t.succ, f⟫_ℝ =
          ⟪x t.castSucc, A ⟨f, hfA⟩⟫_ℝ + ⟪u t.castSucc, B ⟨f, hfB⟩⟫_ℝ + ⟪wx t, f⟫_ℝ := Iff.rfl

/-- Step-wise weak form of the discrete-time observation equation: for every
$t \in \{0, \dots, T\}$ and $g \in \mathscr{D}(C)$,
$\langle y^t, g \rangle_{\mathcal{Y}} = \langle x^t, C g \rangle_{\mathcal{X}} +
\langle w_y^t, g \rangle_{\mathcal{Y}}$. -/
def WeakOutputDynamics (C : Y →ₗ.[ℝ] X) (wy : HorizonSpace T Y)
    (x : HorizonSpace T X) (y : HorizonSpace T Y) : Prop :=
  ∀ (t : Fin (T + 1)) (g : Y) (hg : g ∈ C.domain), ⟪y t, g⟫_ℝ = ⟪x t, C ⟨g, hg⟩⟫_ℝ + ⟪wy t, g⟫_ℝ

/-- Definitional unfolding of `WeakOutputDynamics`. -/
theorem weakOutputDynamics_def (C : Y →ₗ.[ℝ] X) (wy : HorizonSpace T Y)
    (x : HorizonSpace T X) (y : HorizonSpace T Y) :
    WeakOutputDynamics C wy x y ↔
      ∀ (t : Fin (T + 1)) (g : Y) (hg : g ∈ C.domain),
        ⟪y t, g⟫_ℝ = ⟪x t, C ⟨g, hg⟩⟫_ℝ + ⟪wy t, g⟫_ℝ := Iff.rfl

/-- Combined step-wise weak state and observation dynamics on Hilbert spaces. -/
def WeakDynamics (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (C : Y →ₗ.[ℝ] X)
    (wx : Fin T → X) (wy : HorizonSpace T Y)
    (x : HorizonSpace T X) (u : HorizonSpace T U) (y : HorizonSpace T Y) : Prop :=
  WeakStateDynamics A B wx x u ∧ WeakOutputDynamics C wy x y

/-- Definitional unfolding of `WeakDynamics`. -/
theorem weakDynamics_def (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (C : Y →ₗ.[ℝ] X)
    (wx : Fin T → X) (wy : HorizonSpace T Y)
    (x : HorizonSpace T X) (u : HorizonSpace T U) (y : HorizonSpace T Y) :
    WeakDynamics A B C wx wy x u y ↔
      WeakStateDynamics A B wx x u ∧ WeakOutputDynamics C wy x y := Iff.rfl

/-- Every strong state trajectory of densely defined operators `A` and `B` is also a weak state
trajectory. -/
theorem StrongStateDynamics.weakStateDynamics [CompleteSpace X]
    {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U}
    (hA : Dense (A.domain : Set X)) (hB : Dense (B.domain : Set X))
    {wx : Fin T → X} {x : HorizonSpace T X} {u : HorizonSpace T U}
    (h : StrongStateDynamics A B wx x u) : WeakStateDynamics A B wx x u := by
  intro t f hfA hfB
  rcases h t with ⟨hx, hu, hxt⟩
  have hAadj : ⟪A.adjoint ⟨x t.castSucc, hx⟩, f⟫_ℝ = ⟪x t.castSucc, A ⟨f, hfA⟩⟫_ℝ :=
    LinearPMap.adjoint_isFormalAdjoint hA ⟨x t.castSucc, hx⟩ ⟨f, hfA⟩
  have hBadj : ⟪B.adjoint ⟨u t.castSucc, hu⟩, f⟫_ℝ = ⟪u t.castSucc, B ⟨f, hfB⟩⟫_ℝ :=
    LinearPMap.adjoint_isFormalAdjoint hB ⟨u t.castSucc, hu⟩ ⟨f, hfB⟩
  rw [hxt, inner_add_left, inner_add_left, hAadj, hBadj]

/-- Every strong output trajectory of a densely defined observation operator `C` is also a weak
output trajectory. -/
theorem StrongOutputDynamics.weakOutputDynamics [CompleteSpace Y]
    {C : Y →ₗ.[ℝ] X} (hC : Dense (C.domain : Set Y))
    {wy : HorizonSpace T Y} {x : HorizonSpace T X} {y : HorizonSpace T Y}
    (h : StrongOutputDynamics C wy x y) : WeakOutputDynamics C wy x y := by
  intro t g hg
  rcases h t with ⟨hx, hyt⟩
  have hCadj : ⟪C.adjoint ⟨x t, hx⟩, g⟫_ℝ = ⟪x t, C ⟨g, hg⟩⟫_ℝ :=
    LinearPMap.adjoint_isFormalAdjoint hC ⟨x t, hx⟩ ⟨g, hg⟩
  rw [hyt, inner_add_left, hCadj]

/-- Every strong solution of the state and observation equations for densely defined operators
`A`, `B`, `C` solves the weak state and observation equations. -/
theorem StrongDynamics.weakDynamics [CompleteSpace X] [CompleteSpace Y]
    {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    (hA : Dense (A.domain : Set X)) (hB : Dense (B.domain : Set X)) (hC : Dense (C.domain : Set Y))
    {wx : Fin T → X} {wy : HorizonSpace T Y}
    {x : HorizonSpace T X} {u : HorizonSpace T U} {y : HorizonSpace T Y}
    (h : StrongDynamics A B C wx wy x u y) : WeakDynamics A B C wx wy x u y :=
  ⟨h.1.weakStateDynamics hA hB, h.2.weakOutputDynamics hC⟩

end StepDynamics

/-! ### Finite-dimensional Euclidean equivalence of strong and weak dynamics -/

section FiniteDimensionalExample

/-- Viewing a continuous linear operator between real Hilbert spaces as an everywhere-defined
`LinearPMap` commutes with taking Hilbert-space adjoints. -/
@[simp]
theorem toPMap_top_adjoint_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (L : E →L[ℝ] F) :
    (L.toLinearMap.toPMap ⊤).adjoint = L.adjoint.toLinearMap.toPMap ⊤ :=
  L.toPMap_adjoint_eq_adjoint_toPMap_of_dense dense_univ

/-- On finite-dimensional Euclidean spaces $\mathbb{R}^{n_x}$, $\mathbb{R}^{n_u}$,
$\mathbb{R}^{n_y}$ equipped with the $\ell^2$ inner product, the strong discrete-time state and
output equations are equivalent to `WeakDynamics`. -/
theorem strongDynamics_iff_weakDynamics_euclidean {T nx nu ny : ℕ}
    (A_clm : EuclideanSpace ℝ (Fin nx) →L[ℝ] EuclideanSpace ℝ (Fin nx))
    (B_clm : EuclideanSpace ℝ (Fin nx) →L[ℝ] EuclideanSpace ℝ (Fin nu))
    (C_clm : EuclideanSpace ℝ (Fin ny) →L[ℝ] EuclideanSpace ℝ (Fin nx))
    (wx : Fin T → EuclideanSpace ℝ (Fin nx)) (wy : HorizonSpace T (EuclideanSpace ℝ (Fin ny)))
    (x : HorizonSpace T (EuclideanSpace ℝ (Fin nx)))
    (u : HorizonSpace T (EuclideanSpace ℝ (Fin nu)))
    (y : HorizonSpace T (EuclideanSpace ℝ (Fin ny))) :
    ((∀ t : Fin T,
        x t.succ = A_clm.adjoint (x t.castSucc) + B_clm.adjoint (u t.castSucc) + wx t) ∧
      (∀ t : Fin (T + 1), y t = C_clm.adjoint (x t) + wy t)) ↔
      WeakDynamics
        (A_clm.toLinearMap.toPMap ⊤)
        (B_clm.toLinearMap.toPMap ⊤)
        (C_clm.toLinearMap.toPMap ⊤) wx wy x u y := by
  constructor
  · rintro ⟨hstate, hout⟩
    refine StrongDynamics.weakDynamics (by simp) (by simp) (by simp) ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [toPMap_top_adjoint_eq, toPMap_top_adjoint_eq]
      exact ⟨Submodule.mem_top, Submodule.mem_top, hstate t⟩
    · rw [toPMap_top_adjoint_eq]; exact ⟨Submodule.mem_top, hout t⟩
  · rintro ⟨hwstate, hwout⟩
    refine ⟨fun t ↦ ext_inner_right ℝ fun f ↦ ?_, fun t ↦ ext_inner_right ℝ fun g ↦ ?_⟩
    · rw [inner_add_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_left]
      exact hwstate t f Submodule.mem_top Submodule.mem_top
    · rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left]
      exact hwout t g Submodule.mem_top

end FiniteDimensionalExample

/-! ### Step-wise causal weak feedback laws -/

section StepFeedback

/-- Arithmetic bound $t - \tau < T + 1$ for time indices $\tau, t \in \mathrm{Fin}(T + 1)$. -/
theorem sub_lt_succ {T : ℕ} (t τ : Fin (T + 1)) : t.val - τ.val < T + 1 :=
  Nat.lt_of_le_of_lt (Nat.sub_le t.val τ.val) t.isLt

/-- Step-wise weak causal feedback law: for every $t \in \{0, \dots, T\}$ and test function
$h \in \bigcap_{\tau = 0}^t \mathscr{D}(K^{t, t - \tau})$,
$\langle u^t, h \rangle_{\mathcal{U}} = \sum_{\tau = 0}^t \langle z^\tau, K^{t, t - \tau} h
\rangle_{\mathcal{Z}}$. -/
def StepWeakFeedback {T : ℕ} {U Z : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (K : Fin (T + 1) → Fin (T + 1) → (U →ₗ.[ℝ] Z))
    (u : HorizonSpace T U) (z : HorizonSpace T Z) : Prop :=
  ∀ (t : Fin (T + 1)) (h : U)
    (hh : ∀ τ : Fin (T + 1), τ ≤ t → h ∈ (K t ⟨t.val - τ.val, sub_lt_succ t τ⟩).domain),
    ⟪u t, h⟫_ℝ =
      ∑ τ ∈ (Finset.Iic t).attach,
        ⟪z τ.1, K t ⟨t.val - τ.1.val, sub_lt_succ t τ.1⟩ ⟨h, hh τ.1 (Finset.mem_Iic.mp τ.2)⟩⟫_ℝ

/-- Definitional unfolding of `StepWeakFeedback`. -/
theorem stepWeakFeedback_def {T : ℕ} {U Z : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (K : Fin (T + 1) → Fin (T + 1) → (U →ₗ.[ℝ] Z))
    (u : HorizonSpace T U) (z : HorizonSpace T Z) :
    StepWeakFeedback K u z ↔
      ∀ (t : Fin (T + 1)) (h : U)
        (hh : ∀ τ : Fin (T + 1), τ ≤ t → h ∈ (K t ⟨t.val - τ.val, sub_lt_succ t τ⟩).domain),
        ⟪u t, h⟫_ℝ =
          ∑ τ ∈ (Finset.Iic t).attach,
            ⟪z τ.1, K t ⟨t.val - τ.1.val, sub_lt_succ t τ.1⟩
              ⟨h, hh τ.1 (Finset.mem_Iic.mp τ.2)⟩⟫_ℝ := Iff.rfl

end StepFeedback

/-! ### Full-horizon lifted shift, block-diagonal, and joint-domain operators -/

section LiftedOperators

section Module

variable {T : ℕ} {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Full-horizon $(T + 1) \times (T + 1)$ superdiagonal shift operator $\mathcal{A}$ lifting
`A : E →ₗ.[ℝ] F` to `HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F`: defined on
`{f | ∀ t : Fin T, f t.succ ∈ A.domain}`, sending `f` at index `t.castSucc` to `A (f t.succ)` and
at `Fin.last T` to `0`. -/
def horizonShiftOp (T : ℕ) (A : E →ₗ.[ℝ] F) : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F where
  domain := ⨅ t : Fin T, A.domain.comap (horizonProj T t.succ)
  toFun :=
    { toFun := fun f ↦ WithLp.toLp 2 fun t : Fin (T + 1) ↦
        if h : t.val < T then
          A ⟨f.1 (Fin.succ ⟨t.val, h⟩), (Submodule.mem_iInf _).mp f.2 ⟨t.val, h⟩⟩
        else 0
      map_add' := fun f g ↦ by
        ext t
        change (if h : t.val < T then _ else (0 : F)) =
          (if h : t.val < T then _ else (0 : F)) + (if h : t.val < T then _ else (0 : F))
        split_ifs with h
        · exact A.map_add ⟨f.1 (Fin.succ ⟨t.val, h⟩), _⟩ ⟨g.1 (Fin.succ ⟨t.val, h⟩), _⟩
        · simp
      map_smul' := fun c f ↦ by
        ext t
        change (if h : t.val < T then _ else (0 : F)) = c • (if h : t.val < T then _ else (0 : F))
        split_ifs with h
        · exact A.map_smul c ⟨f.1 (Fin.succ ⟨t.val, h⟩), _⟩
        · simp }

/-- Membership in `(horizonShiftOp T A).domain` holds iff `f t.succ ∈ A.domain` for all
`t : Fin T` (leaving `f 0` unconstrained). -/
@[simp, grind =]
theorem mem_horizonShiftOp_domain {A : E →ₗ.[ℝ] F} {f : HorizonSpace T E} :
    f ∈ (horizonShiftOp T A).domain ↔ ∀ t : Fin T, f t.succ ∈ A.domain := by
  simp [horizonShiftOp]

/-- Explicit pointwise formula for `horizonShiftOp T A f` at an arbitrary index `t : Fin (T + 1)`.
-/
theorem horizonShiftOp_def (A : E →ₗ.[ℝ] F) (f : (horizonShiftOp T A).domain)
    (t : Fin (T + 1)) :
    horizonShiftOp T A f t =
      if h : t.val < T then
        A ⟨f.1 (Fin.succ ⟨t.val, h⟩), (mem_horizonShiftOp_domain.mp f.2) ⟨t.val, h⟩⟩
      else 0 := rfl

/-- At `t.castSucc` (`t : Fin T`), `horizonShiftOp T A f` evaluates to `A ⟨f t.succ, _⟩`. -/
@[simp, grind =]
theorem horizonShiftOp_apply_castSucc (A : E →ₗ.[ℝ] F) (f : (horizonShiftOp T A).domain)
    (t : Fin T) :
    horizonShiftOp T A f t.castSucc = A ⟨f.1 t.succ, (mem_horizonShiftOp_domain.mp f.2) t⟩ := by
  rw [horizonShiftOp_def]
  split_ifs with h
  · rfl
  · exact absurd (by simp [Fin.val_castSucc] : t.castSucc.val < T) h

/-- At the final time index `Fin.last T`, `horizonShiftOp T A f` evaluates to `0`. -/
@[simp, grind =]
theorem horizonShiftOp_apply_last (A : E →ₗ.[ℝ] F) (f : (horizonShiftOp T A).domain) :
    horizonShiftOp T A f (Fin.last T) = 0 := by
  rw [horizonShiftOp_def, dite_eq_right_iff]; exact fun h ↦ absurd h (Nat.lt_irrefl T)

/-- Full-horizon block-diagonal operator $\mathcal{C} := \mathrm{blkdiag}(C)$ lifting
`C : E →ₗ.[ℝ] F` coordinatewise across all $t \in \{0, \dots, T\}$. -/
def horizonDiagOp (T : ℕ) (C : E →ₗ.[ℝ] F) : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F where
  domain := ⨅ t : Fin (T + 1), C.domain.comap (horizonProj T t)
  toFun :=
    { toFun := fun g ↦ WithLp.toLp 2 fun t : Fin (T + 1) ↦
        C ⟨g.1 t, (Submodule.mem_iInf _).mp g.2 t⟩
      map_add' := fun f g ↦ by ext t; exact C.map_add ⟨f.1 t, _⟩ ⟨g.1 t, _⟩
      map_smul' := fun c f ↦ by ext t; exact C.map_smul c ⟨f.1 t, _⟩ }

/-- Membership in `(horizonDiagOp T C).domain` holds iff every time slice lies in `C.domain`. -/
@[simp, grind =]
theorem mem_horizonDiagOp_domain {C : E →ₗ.[ℝ] F} {g : HorizonSpace T E} :
    g ∈ (horizonDiagOp T C).domain ↔ ∀ t : Fin (T + 1), g t ∈ C.domain := by
  simp [horizonDiagOp]

/-- Pointwise evaluation of `horizonDiagOp T C g` at time step `t`. -/
@[simp, grind =]
theorem horizonDiagOp_apply (C : E →ₗ.[ℝ] F) (g : (horizonDiagOp T C).domain) (t : Fin (T + 1)) :
    horizonDiagOp T C g t = C ⟨g.1 t, (mem_horizonDiagOp_domain.mp g.2) t⟩ := rfl

/-- Explicit unfolding of `horizonDiagOp T C g`. -/
theorem horizonDiagOp_def (C : E →ₗ.[ℝ] F) (g : (horizonDiagOp T C).domain) :
    horizonDiagOp T C g =
      WithLp.toLp 2 fun t : Fin (T + 1) ↦ C ⟨g.1 t, (mem_horizonDiagOp_domain.mp g.2) t⟩ := rfl

/-- A trajectory `f : HorizonSpace T F` belongs to `(horizonDiagOp T C).range` if and only if each
time slice `f t` belongs to `C.range`. -/
theorem mem_horizonDiagOp_range {C : E →ₗ.[ℝ] F} {f : HorizonSpace T F} :
    f ∈ (horizonDiagOp T C).range ↔ ∀ t : Fin (T + 1), f t ∈ C.range := by
  rw [LinearPMap.mem_range]
  constructor
  · rintro ⟨g, rfl⟩ t
    exact LinearPMap.mem_range.mpr ⟨⟨g.1 t, (mem_horizonDiagOp_domain.mp g.2) t⟩, rfl⟩
  · intro hf
    choose u hu using fun t ↦ LinearPMap.mem_range.mp (hf t)
    refine ⟨⟨WithLp.toLp 2 fun t ↦ (u t).1, mem_horizonDiagOp_domain.mpr fun t ↦ (u t).2⟩, ?_⟩
    ext t; exact hu t

end Module

section JointDomain

variable {T : ℕ} {X U : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup U] [Module ℝ U]

/-- Full-horizon joint test-function domain
$\bar{\mathcal{D}} := \mathscr{D}(\mathcal{A}) \cap \mathscr{D}(\mathcal{B}) =
\mathcal{X} \times (\mathscr{D}(A) \cap \mathscr{D}(B))^{\otimes T} \subseteq \mathscr{X}$. -/
def horizonJointDomain (T : ℕ) (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) :
    Submodule ℝ (HorizonSpace T X) :=
  (horizonShiftOp T A).domain ⊓ (horizonShiftOp T B).domain

/-- Definitional unfolding of `horizonJointDomain`. -/
theorem horizonJointDomain_def (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) :
    horizonJointDomain T A B = (horizonShiftOp T A).domain ⊓ (horizonShiftOp T B).domain := rfl

/-- A trajectory `f : HorizonSpace T X` belongs to `horizonJointDomain T A B` if and only if
`f t.succ ∈ A.domain ∧ f t.succ ∈ B.domain` for all `t : Fin T` (`f 0` is unconstrained in `X`). -/
@[simp, grind =]
theorem mem_horizonJointDomain {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {f : HorizonSpace T X} :
    f ∈ horizonJointDomain T A B ↔
      ∀ t : Fin T, f t.succ ∈ A.domain ∧ f t.succ ∈ B.domain := by
  rw [horizonJointDomain_def, Submodule.mem_inf, mem_horizonShiftOp_domain,
    mem_horizonShiftOp_domain, ← forall_and]

/-- Every time-`0` single-slot vector `horizonSingle T 0 v` lies in `horizonJointDomain T A B`. -/
theorem horizonSingle_zero_mem_horizonJointDomain (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (v : X) :
    horizonSingle T 0 v ∈ horizonJointDomain T A B := by
  rw [mem_horizonJointDomain]
  intro t; rw [horizonSingle_apply_of_ne (Fin.succ_ne_zero t)]
  exact ⟨A.domain.zero_mem, B.domain.zero_mem⟩

/-- A single-slot vector `horizonSingle T t.succ v` lies in `horizonJointDomain T A B` when
`v ∈ A.domain` and `v ∈ B.domain`. -/
theorem horizonSingle_succ_mem_horizonJointDomain {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U}
    (t : Fin T) {v : X} (hvA : v ∈ A.domain) (hvB : v ∈ B.domain) :
    horizonSingle T t.succ v ∈ horizonJointDomain T A B := by
  rw [mem_horizonJointDomain]; intro s
  by_cases hst : s = t
  · subst hst; simp [hvA, hvB]
  · rw [horizonSingle_apply_of_ne fun h ↦ hst (Fin.succ_injective _ h)]
    exact ⟨A.domain.zero_mem, B.domain.zero_mem⟩

end JointDomain

end LiftedOperators

/-! ### Full-horizon weak dynamics, feedback, and step-wise equivalences -/

section FullHorizonDynamics

variable {T : ℕ} {X U Y Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Full-horizon weak state evolution equation: for every test trajectory
$f \in \bar{\mathcal{D}} = \mathscr{D}(\mathcal{A}) \cap \mathscr{D}(\mathcal{B})$,
$\langle x, f \rangle_{\mathscr{X}} = \langle x, \mathcal{A} f \rangle_{\mathscr{X}} +
\langle u, \mathcal{B} f \rangle_{\mathscr{U}} + \langle w_x, f \rangle_{\mathscr{X}}$. -/
def FullHorizonStateDynamics (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U)
    (wx : HorizonSpace T X) (x : HorizonSpace T X) (u : HorizonSpace T U) : Prop :=
  ∀ f : horizonJointDomain T A B,
    ⟪x, (f : HorizonSpace T X)⟫_ℝ =
      ⟪x, horizonShiftOp T A ⟨f.1, f.2.1⟩⟫_ℝ +
        ⟪u, horizonShiftOp T B ⟨f.1, f.2.2⟩⟫_ℝ + ⟪wx, (f : HorizonSpace T X)⟫_ℝ

/-- Definitional unfolding of `FullHorizonStateDynamics`. -/
theorem fullHorizonStateDynamics_def (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U)
    (wx : HorizonSpace T X) (x : HorizonSpace T X) (u : HorizonSpace T U) :
    FullHorizonStateDynamics A B wx x u ↔
      ∀ f : horizonJointDomain T A B,
        ⟪x, (f : HorizonSpace T X)⟫_ℝ =
          ⟪x, horizonShiftOp T A ⟨f.1, f.2.1⟩⟫_ℝ +
            ⟪u, horizonShiftOp T B ⟨f.1, f.2.2⟩⟫_ℝ + ⟪wx, (f : HorizonSpace T X)⟫_ℝ := Iff.rfl

/-- Full-horizon weak observation equation: for every $g \in \mathscr{D}(\mathcal{C})$,
$\langle y, g \rangle_{\mathscr{Y}} = \langle x, \mathcal{C} g \rangle_{\mathscr{X}} +
\langle w_y, g \rangle_{\mathscr{Y}}$. -/
def FullHorizonOutputDynamics (C : Y →ₗ.[ℝ] X)
    (wy : HorizonSpace T Y) (x : HorizonSpace T X) (y : HorizonSpace T Y) : Prop :=
  ∀ g : (horizonDiagOp T C).domain,
    ⟪y, (g : HorizonSpace T Y)⟫_ℝ = ⟪x, horizonDiagOp T C g⟫_ℝ + ⟪wy, (g : HorizonSpace T Y)⟫_ℝ

/-- Definitional unfolding of `FullHorizonOutputDynamics`. -/
theorem fullHorizonOutputDynamics_def (C : Y →ₗ.[ℝ] X)
    (wy : HorizonSpace T Y) (x : HorizonSpace T X) (y : HorizonSpace T Y) :
    FullHorizonOutputDynamics C wy x y ↔
      ∀ g : (horizonDiagOp T C).domain,
        ⟪y, (g : HorizonSpace T Y)⟫_ℝ =
          ⟪x, horizonDiagOp T C g⟫_ℝ + ⟪wy, (g : HorizonSpace T Y)⟫_ℝ := Iff.rfl

/-- Full-horizon weak feedback equation $\langle u, h \rangle_{\mathscr{U}} =
\langle z, \mathcal{K} h \rangle_{\mathscr{Z}}$ for all $h \in \mathscr{D}(\mathcal{K})$. -/
def FullHorizonFeedback (K : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Z)
    (u : HorizonSpace T U) (z : HorizonSpace T Z) : Prop :=
  ∀ h : K.domain, ⟪u, (h : HorizonSpace T U)⟫_ℝ = ⟪z, K h⟫_ℝ

/-- Definitional unfolding of `FullHorizonFeedback`. -/
theorem fullHorizonFeedback_def (K : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Z)
    (u : HorizonSpace T U) (z : HorizonSpace T Z) :
    FullHorizonFeedback K u z ↔ ∀ h : K.domain, ⟪u, (h : HorizonSpace T U)⟫_ℝ = ⟪z, K h⟫_ℝ :=
  Iff.rfl

/-- Inner product with `horizonShiftOp T A f` expands as the transition sum
$\sum_{t = 0}^{T - 1} \langle z^t, A f^{t+1} \rangle$. -/
theorem inner_horizonShiftOp {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : E →ₗ.[ℝ] F) (z : HorizonSpace T F) (f : (horizonShiftOp T A).domain) :
    ⟪z, horizonShiftOp T A f⟫_ℝ =
      ∑ t : Fin T, ⟪z t.castSucc, A ⟨f.1 t.succ, (mem_horizonShiftOp_domain.mp f.2) t⟩⟫_ℝ := by
  rw [horizonSpace_inner_apply, Fin.sum_univ_castSucc, horizonShiftOp_apply_last, inner_zero_right,
    add_zero]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [horizonShiftOp_apply_castSucc]

private lemma inner_horizonShiftOp_single_succ {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : E →ₗ.[ℝ] F) (z : HorizonSpace T F) (t : Fin T) {v : E} (hv : v ∈ A.domain)
    (hmem : horizonSingle T t.succ v ∈ (horizonShiftOp T A).domain) :
    ⟪z, horizonShiftOp T A ⟨horizonSingle T t.succ v, hmem⟩⟫_ℝ = ⟪z t.castSucc, A ⟨v, hv⟩⟫_ℝ := by
  rw [inner_horizonShiftOp, Finset.sum_eq_single t]
  · congr 2; ext; exact horizonSingle_apply_same t.succ v
  · intro s _ hst
    have hzero :
        (⟨horizonSingle T t.succ v s.succ, (mem_horizonShiftOp_domain.mp hmem) s⟩ : A.domain) = 0 :=
      Subtype.ext (horizonSingle_apply_of_ne (fun h ↦ hst (Fin.succ_injective _ h)) v)
    rw [hzero, LinearPMap.map_zero, inner_zero_right]
  · exact fun ht ↦ absurd (Finset.mem_univ t) ht

private lemma inner_horizonShiftOp_single_zero {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : E →ₗ.[ℝ] F) (z : HorizonSpace T F) (v : E)
    (hmem : horizonSingle T 0 v ∈ (horizonShiftOp T A).domain) :
    ⟪z, horizonShiftOp T A ⟨horizonSingle T 0 v, hmem⟩⟫_ℝ = 0 := by
  rw [inner_horizonShiftOp]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hzero :
      (⟨horizonSingle T 0 v s.succ, (mem_horizonShiftOp_domain.mp hmem) s⟩ : A.domain) = 0 :=
    Subtype.ext (horizonSingle_apply_of_ne (Fin.succ_ne_zero s) v)
  rw [hzero, LinearPMap.map_zero, inner_zero_right]

/-- Equivalence between the step-wise weak state dynamics with initial state $x^0 = x_0$ and the
full-horizon weak state dynamics driven by `packDisturbance x₀ wx`. -/
theorem weakStateDynamics_iff_fullHorizonStateDynamics
    (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U)
    (x₀ : X) (wx : Fin T → X) (x : HorizonSpace T X) (u : HorizonSpace T U) :
    (WeakStateDynamics A B wx x u ∧ x 0 = x₀) ↔
      FullHorizonStateDynamics A B (packDisturbance x₀ wx) x u := by
  constructor
  · rintro ⟨hw, hx0⟩ ⟨f, hf⟩
    have hfA := mem_horizonShiftOp_domain.mp hf.1
    have hfB := mem_horizonShiftOp_domain.mp hf.2
    rw [horizonSpace_inner_apply x f, Fin.sum_univ_succ,
      horizonSpace_inner_apply (packDisturbance x₀ wx) f, Fin.sum_univ_succ,
      inner_horizonShiftOp A x ⟨f, hf.1⟩, inner_horizonShiftOp B u ⟨f, hf.2⟩,
      packDisturbance_zero, hx0]
    have hsum :
        ∑ t : Fin T, ⟪x t.succ, f t.succ⟫_ℝ =
          ∑ t : Fin T, ⟪x t.castSucc, A ⟨f t.succ, hfA t⟩⟫_ℝ +
            ∑ t : Fin T, ⟪u t.castSucc, B ⟨f t.succ, hfB t⟩⟫_ℝ +
            ∑ t : Fin T, ⟪packDisturbance x₀ wx t.succ, f t.succ⟫_ℝ := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [packDisturbance_succ]; exact hw t (f t.succ) (hfA t) (hfB t)
    rw [hsum]; abel
  · intro hfull
    refine ⟨fun t v hvA hvB ↦ ?_, ext_inner_right ℝ fun v ↦ ?_⟩
    · have hmem := horizonSingle_succ_mem_horizonJointDomain (T := T) t hvA hvB
      have htest := hfull ⟨horizonSingle T t.succ v, hmem⟩
      rwa [inner_horizonSingle_right, inner_horizonSingle_right, packDisturbance_succ,
        inner_horizonShiftOp_single_succ A x t hvA hmem.1,
        inner_horizonShiftOp_single_succ B u t hvB hmem.2] at htest
    · have hmem := horizonSingle_zero_mem_horizonJointDomain (T := T) A B v
      have htest := hfull ⟨horizonSingle T 0 v, hmem⟩
      rw [inner_horizonSingle_right, inner_horizonSingle_right, packDisturbance_zero,
        inner_horizonShiftOp_single_zero A x v hmem.1,
        inner_horizonShiftOp_single_zero B u v hmem.2] at htest
      simpa using htest

/-- Equivalence between the step-wise weak output equation and the full-horizon weak output
equation. -/
theorem weakOutputDynamics_iff_fullHorizonOutputDynamics
    (C : Y →ₗ.[ℝ] X) (wy : HorizonSpace T Y) (x : HorizonSpace T X) (y : HorizonSpace T Y) :
    WeakOutputDynamics C wy x y ↔ FullHorizonOutputDynamics C wy x y := by
  constructor
  · intro hw g
    rw [horizonSpace_inner_apply, horizonSpace_inner_apply, horizonSpace_inner_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ hw t (g.1 t) ((mem_horizonDiagOp_domain.mp g.2) t)
  · intro hfull t v hv
    have hmem : horizonSingle T t v ∈ (horizonDiagOp T C).domain := by
      rw [mem_horizonDiagOp_domain]; intro s
      by_cases hst : s = t
      · subst hst; simpa using hv
      · rw [horizonSingle_apply_of_ne hst]; exact C.domain.zero_mem
    have htest := hfull ⟨horizonSingle T t v, hmem⟩
    rw [inner_horizonSingle_right, inner_horizonSingle_right, horizonSpace_inner_apply] at htest
    have hC_sum :
        ∑ s : Fin (T + 1), ⟪x s, horizonDiagOp T C ⟨horizonSingle T t v, hmem⟩ s⟫_ℝ =
          ⟪x t, C ⟨v, hv⟩⟫_ℝ := by
      rw [Finset.sum_eq_single t]
      · simp only [horizonDiagOp_apply]; congr 2; ext; exact horizonSingle_apply_same t v
      · intro s _ hst
        simp only [horizonDiagOp_apply]
        have hzero :
            (⟨horizonSingle T t v s, (mem_horizonDiagOp_domain.mp hmem) s⟩ : C.domain) = 0 :=
          Subtype.ext (horizonSingle_apply_of_ne hst v)
        rw [hzero, LinearPMap.map_zero, inner_zero_right]
      · exact fun ht ↦ absurd (Finset.mem_univ t) ht
    rwa [hC_sum] at htest

end FullHorizonDynamics

/-! ### Causal upper block-triangular operators and Neumann invertibility -/

section UpperBlockTriangular

section Module

variable {T : ℕ} {E F G : Type*}
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

/-- A partial linear operator $M : \mathscr{E} \to \mathscr{F}$ on `HorizonSpace` is
*upper block-triangular* if its domain decomposes coordinatewise across time slots (`f ∈ M.domain`
implies `horizonSingle T t (f t) ∈ M.domain` for all `t`) and every single-slot input at time `t`
produces zero output at all strictly later time steps `s > t`. -/
def IsUpperBlockTriangular (M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F) : Prop :=
  (∀ (f : HorizonSpace T E) (t : Fin (T + 1)),
      f ∈ M.domain → horizonSingle T t (f t) ∈ M.domain) ∧
    (∀ (s t : Fin (T + 1)) (v : E) (hv : horizonSingle T t v ∈ M.domain),
      t < s → M ⟨horizonSingle T t v, hv⟩ s = 0)

/-- Definitional unfolding of `IsUpperBlockTriangular`. -/
theorem isUpperBlockTriangular_def (M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F) :
    IsUpperBlockTriangular M ↔
      (∀ (f : HorizonSpace T E) (t : Fin (T + 1)),
          f ∈ M.domain → horizonSingle T t (f t) ∈ M.domain) ∧
        (∀ (s t : Fin (T + 1)) (v : E) (hv : horizonSingle T t v ∈ M.domain),
          t < s → M ⟨horizonSingle T t v, hv⟩ s = 0) := Iff.rfl

/-- Dual lower block-triangularity predicate: coordinatewise domain closure together with vanishing
at strictly earlier time slots `s < t`. -/
def IsLowerBlockTriangular (M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F) : Prop :=
  (∀ (f : HorizonSpace T E) (t : Fin (T + 1)),
      f ∈ M.domain → horizonSingle T t (f t) ∈ M.domain) ∧
    (∀ (s t : Fin (T + 1)) (v : E) (hv : horizonSingle T t v ∈ M.domain),
      s < t → M ⟨horizonSingle T t v, hv⟩ s = 0)

/-- Definitional unfolding of `IsLowerBlockTriangular`. -/
theorem isLowerBlockTriangular_def (M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F) :
    IsLowerBlockTriangular M ↔
      (∀ (f : HorizonSpace T E) (t : Fin (T + 1)),
          f ∈ M.domain → horizonSingle T t (f t) ∈ M.domain) ∧
        (∀ (s t : Fin (T + 1)) (v : E) (hv : horizonSingle T t v ∈ M.domain),
          s < t → M ⟨horizonSingle T t v, hv⟩ s = 0) := Iff.rfl

/-- Coordinate domain slice `coordDomain M t := M.domain.comap (horizonSingle T t)` of `M` at `t`.
-/
def coordDomain (M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F) (t : Fin (T + 1)) :
    Submodule ℝ E := M.domain.comap (horizonSingle T t)

/-- Definitional unfolding of `coordDomain`. -/
theorem coordDomain_def (M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F) (t : Fin (T + 1)) :
    coordDomain M t = M.domain.comap (horizonSingle T t) := rfl

/-- Membership in `coordDomain M t` holds iff `horizonSingle T t v ∈ M.domain`. -/
@[simp, grind =]
theorem mem_coordDomain {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F} {t : Fin (T + 1)} {v : E} :
    v ∈ coordDomain M t ↔ horizonSingle T t v ∈ M.domain := Iff.rfl

/-- The `(s, t)` block entry `blockEntry M s t : E →ₗ.[ℝ] F` of a full-horizon partial linear
operator `M`, defined on `coordDomain M t` by `v ↦ (M (horizonSingle T t v)) s`. -/
def blockEntry (M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F) (s t : Fin (T + 1)) :
    E →ₗ.[ℝ] F where
  domain := coordDomain M t
  toFun := (horizonProj T s).comp (M.toFun.comp
    (((horizonSingle T t).comp (coordDomain M t).subtype).codRestrict M.domain fun v ↦ v.2))

/-- The domain of `blockEntry M s t` is `coordDomain M t`. -/
@[simp]
theorem blockEntry_domain (M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F) (s t : Fin (T + 1)) :
    (blockEntry M s t).domain = coordDomain M t := rfl

/-- Pointwise evaluation of `blockEntry M s t` on an element `v : coordDomain M t`. -/
@[simp, grind =]
theorem blockEntry_apply (M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F) (s t : Fin (T + 1))
    (v : (blockEntry M s t).domain) :
    blockEntry M s t v = M ⟨horizonSingle T t v.1, v.2⟩ s := rfl

/-- When `M` is upper block-triangular, `f ∈ M.domain` if and only if every coordinate slice `f t`
belongs to `coordDomain M t`. -/
theorem IsUpperBlockTriangular.mem_domain_iff {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F}
    (hM : IsUpperBlockTriangular M) {f : HorizonSpace T E} :
    f ∈ M.domain ↔ ∀ t : Fin (T + 1), f t ∈ coordDomain M t :=
  ⟨fun hf t ↦ hM.1 f t hf, fun hf ↦ by
    rw [horizonSpace_eq_sum_single f]; exact M.domain.sum_mem fun t _ ↦ hf t⟩

/-- Below-diagonal block entries of an upper block-triangular operator vanish. -/
theorem IsUpperBlockTriangular.blockEntry_eq_zero_of_lt
    {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F}
    (hM : IsUpperBlockTriangular M) {s t : Fin (T + 1)} (hts : t < s)
    (v : (blockEntry M s t).domain) : blockEntry M s t v = 0 := hM.2 s t v.1 v.2 hts

/-- For an upper block-triangular operator `M`, evaluating `M f` at time step `s` expands as the
upper-triangular block sum $\sum_{t \ge s} M_{s, t} (f^t)$. -/
theorem IsUpperBlockTriangular.apply_eq_sum_Ici {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F}
    (hM : IsUpperBlockTriangular M) (f : M.domain) (s : Fin (T + 1)) :
    M f s = ∑ t ∈ Finset.Ici s, blockEntry M s t ⟨f.1 t, hM.1 f.1 t f.2⟩ := by
  have hdecomp :
      f = ∑ t : Fin (T + 1), (⟨horizonSingle T t (f.1 t), hM.1 f.1 t f.2⟩ : M.domain) := by
    apply Subtype.ext; rw [Submodule.coe_sum]; exact horizonSpace_eq_sum_single f.1
  have hmap : M f = ∑ t : Fin (T + 1), M ⟨horizonSingle T t (f.1 t), hM.1 f.1 t f.2⟩ := by
    conv_lhs => rw [hdecomp]
    exact map_sum M.toFun _ _
  rw [hmap, horizonSpace_sum_apply]
  symm
  refine Finset.sum_subset (Finset.subset_univ (Finset.Ici s)) fun t _ hts ↦ ?_
  exact hM.2 s t (f.1 t) (hM.1 f.1 t f.2) (lt_of_not_ge fun hle ↦ hts (Finset.mem_Ici.mpr hle))

/-- If an upper block-triangular operator `M` vanishes at every time slot `t ≥ r` on a domain
element `f`, then `(M f) s = 0` for every `s ≥ r`. -/
theorem IsUpperBlockTriangular.apply_eq_zero_of_forall_ge
    {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F}
    (hM : IsUpperBlockTriangular M) (f : M.domain) {r s : Fin (T + 1)} (hrs : r ≤ s)
    (hf : ∀ t : Fin (T + 1), r ≤ t → f.1 t = 0) : M f s = 0 := by
  rw [hM.apply_eq_sum_Ici f s]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have hzero : (⟨f.1 t, hM.1 f.1 t f.2⟩ : (blockEntry M s t).domain) = 0 :=
    Subtype.ext (hf t (hrs.trans (Finset.mem_Ici.mp ht)))
  rw [hzero, LinearPMap.map_zero]

/-! ### Assembling causal block-operator families (`upperBlockTriangularOp`) -/

/-- Assembles a causal family of partially defined operators
`K : Fin (T + 1) → Fin (T + 1) → (E →ₗ.[ℝ] F)` into the $(T + 1) \times (T + 1)$ upper
block-triangular operator matrix $\mathcal{K}$ whose `(s, t)` block for `s ≤ t` is
`K t ⟨t - s, _⟩` and `0` for `t < s`. -/
def upperBlockTriangularOp (T : ℕ) (K : Fin (T + 1) → Fin (T + 1) → (E →ₗ.[ℝ] F)) :
    HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F where
  domain := ⨅ s : Fin (T + 1), ⨅ t : Fin (T + 1), ⨅ (_ : s ≤ t),
    (K t ⟨t.val - s.val, sub_lt_succ t s⟩).domain.comap (horizonProj T t)
  toFun :=
    { toFun := fun h ↦ WithLp.toLp 2 fun s : Fin (T + 1) ↦
        ∑ t ∈ (Finset.Ici s).attach,
          K t.1 ⟨t.1.val - s.val, sub_lt_succ t.1 s⟩
            ⟨h.1 t.1,
              (Submodule.mem_iInf _).mp
                ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp h.2 s) t.1)
                (Finset.mem_Ici.mp t.2)⟩
      map_add' := fun f g ↦ by
        rw [← WithLp.toLp_add]
        congr 1
        funext s
        rw [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ ↦
          (K t.1 ⟨t.1.val - s.val, sub_lt_succ t.1 s⟩).map_add ⟨f.1 t.1, _⟩ ⟨g.1 t.1, _⟩
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← WithLp.toLp_smul]
        congr 1
        funext s
        rw [Pi.smul_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun t _ ↦
          (K t.1 ⟨t.1.val - s.val, sub_lt_succ t.1 s⟩).map_smul c ⟨f.1 t.1, _⟩ }

/-- Domain membership criterion for `upperBlockTriangularOp T K`. -/
@[simp, grind =]
theorem mem_upperBlockTriangularOp_domain {K : Fin (T + 1) → Fin (T + 1) → (E →ₗ.[ℝ] F)}
    {h : HorizonSpace T E} :
    h ∈ (upperBlockTriangularOp T K).domain ↔
      ∀ s t : Fin (T + 1), s ≤ t → h t ∈ (K t ⟨t.val - s.val, sub_lt_succ t s⟩).domain := by
  simp [upperBlockTriangularOp]

/-- Pointwise evaluation of `upperBlockTriangularOp T K` at time index `s`. -/
@[simp]
theorem upperBlockTriangularOp_apply (K : Fin (T + 1) → Fin (T + 1) → (E →ₗ.[ℝ] F))
    (h : (upperBlockTriangularOp T K).domain) (s : Fin (T + 1)) :
    upperBlockTriangularOp T K h s =
      ∑ t ∈ (Finset.Ici s).attach,
        K t.1 ⟨t.1.val - s.val, sub_lt_succ t.1 s⟩
          ⟨h.1 t.1, (mem_upperBlockTriangularOp_domain.mp h.2) s t.1 (Finset.mem_Ici.mp t.2)⟩ :=
  rfl

/-- Explicit unfolding of `upperBlockTriangularOp T K`. -/
theorem upperBlockTriangularOp_def (K : Fin (T + 1) → Fin (T + 1) → (E →ₗ.[ℝ] F))
    (h : (upperBlockTriangularOp T K).domain) :
    upperBlockTriangularOp T K h =
      WithLp.toLp 2 fun s : Fin (T + 1) ↦
        ∑ t ∈ (Finset.Ici s).attach,
          K t.1 ⟨t.1.val - s.val, sub_lt_succ t.1 s⟩
            ⟨h.1 t.1, (mem_upperBlockTriangularOp_domain.mp h.2) s t.1 (Finset.mem_Ici.mp t.2)⟩ :=
  rfl

/-- Evaluating `upperBlockTriangularOp T K` on `horizonSingle T t v` at `s ≤ t`. -/
theorem upperBlockTriangularOp_apply_single_of_le
    (K : Fin (T + 1) → Fin (T + 1) → (E →ₗ.[ℝ] F))
    {s t : Fin (T + 1)} (hst : s ≤ t) {v : E}
    (hv : horizonSingle T t v ∈ (upperBlockTriangularOp T K).domain) :
    upperBlockTriangularOp T K ⟨horizonSingle T t v, hv⟩ s =
      K t ⟨t.val - s.val, sub_lt_succ t s⟩
        ⟨v, by simpa using (mem_upperBlockTriangularOp_domain.mp hv) s t hst⟩ := by
  rw [upperBlockTriangularOp_apply]
  have ht_mem : t ∈ Finset.Ici s := Finset.mem_Ici.mpr hst
  rw [Finset.sum_eq_single ⟨t, ht_mem⟩]
  · congr 1; ext; exact horizonSingle_apply_same t v
  · intro r _ hrt
    have hzero :
        (⟨horizonSingle T t v r.1,
            (mem_upperBlockTriangularOp_domain.mp hv) s r.1 (Finset.mem_Ici.mp r.2)⟩ :
          (K r.1 ⟨r.1.val - s.val, sub_lt_succ r.1 s⟩).domain) = 0 :=
      Subtype.ext (horizonSingle_apply_of_ne (fun heq ↦ hrt (Subtype.ext heq)) v)
    rw [hzero, LinearPMap.map_zero]
  · exact fun hnot ↦ absurd (Finset.mem_attach _ ⟨t, ht_mem⟩) hnot

/-- Every `upperBlockTriangularOp T K` is upper block-triangular. -/
theorem isUpperBlockTriangular_upperBlockTriangularOp
    (K : Fin (T + 1) → Fin (T + 1) → (E →ₗ.[ℝ] F)) :
    IsUpperBlockTriangular (upperBlockTriangularOp T K) := by
  refine ⟨fun f t hf ↦ ?_, fun s t v hv hts ↦ ?_⟩
  · rw [mem_upperBlockTriangularOp_domain] at hf ⊢
    intro s r hsr
    by_cases hrt : r = t
    · subst hrt; simpa using hf s r hsr
    · rw [horizonSingle_apply_of_ne hrt]
      exact (K r ⟨r.val - s.val, sub_lt_succ r s⟩).domain.zero_mem
  · rw [upperBlockTriangularOp_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hzero :
        (⟨horizonSingle T t v r.1,
            (mem_upperBlockTriangularOp_domain.mp hv) s r.1 (Finset.mem_Ici.mp r.2)⟩ :
          (K r.1 ⟨r.1.val - s.val, sub_lt_succ r.1 s⟩).domain) = 0 :=
      Subtype.ext (horizonSingle_apply_of_ne
        (ne_of_gt (lt_of_lt_of_le hts (Finset.mem_Ici.mp r.2))) v)
    rw [hzero, LinearPMap.map_zero]

/-! ### Algebraic closure of `IsUpperBlockTriangular` -/

/-- Every superdiagonal shift operator `horizonShiftOp T A` is upper block-triangular. -/
theorem isUpperBlockTriangular_horizonShiftOp (A : E →ₗ.[ℝ] F) :
    IsUpperBlockTriangular (horizonShiftOp T A) := by
  refine ⟨fun f t hf ↦ ?_, fun s t v hv hts ↦ ?_⟩
  · rw [mem_horizonShiftOp_domain] at hf ⊢; intro r
    by_cases hrt : r.succ = t
    · rw [← hrt, horizonSingle_apply_same]; exact hf r
    · rw [horizonSingle_apply_of_ne hrt]; exact A.domain.zero_mem
  · rw [horizonShiftOp_def]
    split_ifs with hs
    · have hne : Fin.succ ⟨s.val, hs⟩ ≠ t := by
        intro heq
        have hval := congrArg Fin.val heq
        simp only [Fin.val_succ] at hval
        have hlt : t.val < s.val := hts
        omega
      have hzero :
          (⟨horizonSingle T t v (Fin.succ ⟨s.val, hs⟩),
              (mem_horizonShiftOp_domain.mp hv) ⟨s.val, hs⟩⟩ : A.domain) = 0 :=
        Subtype.ext (horizonSingle_apply_of_ne hne v)
      rw [hzero, LinearPMap.map_zero]
    · rfl

/-- Every block-diagonal operator `horizonDiagOp T C` is upper block-triangular. -/
theorem isUpperBlockTriangular_horizonDiagOp (C : E →ₗ.[ℝ] F) :
    IsUpperBlockTriangular (horizonDiagOp T C) := by
  refine ⟨fun f t hf ↦ ?_, fun s t v hv hts ↦ ?_⟩
  · rw [mem_horizonDiagOp_domain] at hf ⊢; intro r
    by_cases hrt : r = t
    · subst hrt; simpa using hf r
    · rw [horizonSingle_apply_of_ne hrt]; exact C.domain.zero_mem
  · rw [horizonDiagOp_apply]
    have hzero : (⟨horizonSingle T t v s, (mem_horizonDiagOp_domain.mp hv) s⟩ : C.domain) = 0 :=
      Subtype.ext (horizonSingle_apply_of_ne (ne_of_gt hts) v)
    rw [hzero, LinearPMap.map_zero]

/-- Restricting `LinearPMap.id ℝ (HorizonSpace T E)` to a coordinatewise-closed submodule `D`
produces an upper block-triangular operator. -/
theorem isUpperBlockTriangular_id_domRestrict {D : Submodule ℝ (HorizonSpace T E)}
    (hD : ∀ (f : HorizonSpace T E) (t : Fin (T + 1)), f ∈ D → horizonSingle T t (f t) ∈ D) :
    IsUpperBlockTriangular ((LinearPMap.id ℝ (HorizonSpace T E)).domRestrict D) := by
  refine ⟨fun f t hf ↦ ?_, fun s t v hv hts ↦ ?_⟩
  · rw [LinearPMap.domRestrict_domain, LinearPMap.id_domain, Submodule.mem_inf] at hf ⊢
    exact ⟨hD f t hf.1, Submodule.mem_top⟩
  · have hmem : horizonSingle T t v ∈ (LinearPMap.id ℝ (HorizonSpace T E)).domain := by
      rw [LinearPMap.id_domain]; exact Submodule.mem_top
    have heval :
        (LinearPMap.id ℝ (HorizonSpace T E)).domRestrict D ⟨horizonSingle T t v, hv⟩ =
          LinearPMap.id ℝ (HorizonSpace T E) ⟨horizonSingle T t v, hmem⟩ :=
      LinearPMap.domRestrict_apply rfl
    rw [heval, LinearPMap.id_apply]
    exact horizonSingle_apply_of_ne (ne_of_gt hts) v

/-- Negation preserves upper block-triangularity. -/
theorem IsUpperBlockTriangular.neg {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F}
    (hM : IsUpperBlockTriangular M) : IsUpperBlockTriangular (-M) := by
  refine ⟨hM.1, fun s t v hv hts ↦ ?_⟩
  rw [LinearPMap.neg_apply]
  have hproj : (- (M ⟨horizonSingle T t v, hv⟩)) s = - (M ⟨horizonSingle T t v, hv⟩ s) :=
    map_neg (horizonProj T s) _
  rw [hproj, hM.2 s t v hv hts, neg_zero]

/-- Addition preserves upper block-triangularity. -/
theorem IsUpperBlockTriangular.add {M₁ M₂ : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F}
    (h₁ : IsUpperBlockTriangular M₁) (h₂ : IsUpperBlockTriangular M₂) :
    IsUpperBlockTriangular (M₁ + M₂) := by
  refine ⟨fun f t hf ↦ ⟨h₁.1 f t hf.1, h₂.1 f t hf.2⟩, fun s t v hv hts ↦ ?_⟩
  rw [LinearPMap.add_apply]
  have hproj :
      (M₁ ⟨horizonSingle T t v, hv.1⟩ + M₂ ⟨horizonSingle T t v, hv.2⟩) s =
        M₁ ⟨horizonSingle T t v, hv.1⟩ s + M₂ ⟨horizonSingle T t v, hv.2⟩ s :=
    map_add (horizonProj T s) _ _
  rw [hproj, h₁.2 s t v hv.1 hts, h₂.2 s t v hv.2 hts, add_zero]

/-- Subtraction preserves upper block-triangularity. -/
theorem IsUpperBlockTriangular.sub {M₁ M₂ : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F}
    (h₁ : IsUpperBlockTriangular M₁) (h₂ : IsUpperBlockTriangular M₂) :
    IsUpperBlockTriangular (M₁ - M₂) := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Range-conditioned composition `M₁.comp M₂ h` preserves upper block-triangularity. -/
theorem IsUpperBlockTriangular.comp
    {M₁ : HorizonSpace T F →ₗ.[ℝ] HorizonSpace T G}
    {M₂ : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F}
    (h₁ : IsUpperBlockTriangular M₁) (h₂ : IsUpperBlockTriangular M₂)
    (h : ∀ x : M₂.domain, M₂ x ∈ M₁.domain) :
    IsUpperBlockTriangular (M₁.comp M₂ h) := by
  refine ⟨fun f t hf ↦ h₂.1 f t hf, fun s t v hv hts ↦ ?_⟩
  change M₁ ⟨M₂ ⟨horizonSingle T t v, hv⟩, h ⟨horizonSingle T t v, hv⟩⟩ s = 0
  exact h₁.apply_eq_zero_of_forall_ge _ le_rfl fun r hsr ↦ h₂.2 r t v hv (lt_of_lt_of_le hts hsr)

/-- Maximal partial composition `M₁.pcomp M₂` preserves upper block-triangularity whenever
`M₂.range ≤ M₁.domain`. -/
theorem IsUpperBlockTriangular.pcomp_of_range_le
    {M₁ : HorizonSpace T F →ₗ.[ℝ] HorizonSpace T G}
    {M₂ : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F}
    (h₁ : IsUpperBlockTriangular M₁) (h₂ : IsUpperBlockTriangular M₂)
    (hrange : M₂.range ≤ M₁.domain) : IsUpperBlockTriangular (M₁.pcomp M₂) := by
  rw [LinearPMap.pcomp_eq_comp M₁ M₂ fun x ↦ hrange (LinearPMap.apply_mem_range M₂ x)]
  exact h₁.comp h₂ fun x ↦ hrange (LinearPMap.apply_mem_range M₂ x)

end Module

/-! ### Step-wise feedback equivalence and causality adjoint duality -/

section InnerProduct

private lemma sum_attach_eq_sum_dite {ι : Type*} [Fintype ι] (p : Finset ι)
    (P : ι → Prop) [DecidablePred P] (hp : ∀ i, i ∈ p ↔ P i) (f : ∀ i, P i → ℝ) :
    ∑ i ∈ p.attach, f i.1 ((hp i.1).mp i.2) = ∑ i : ι, if h : P i then f i h else 0 := by
  have h1 :
      (∑ i : ι, if h : P i then f i h else 0) =
        ∑ i ∈ p.attach, if h : P i.1 then f i.1 h else 0 := by
    rw [Finset.sum_attach p (fun i ↦ if h : P i then f i h else 0)]
    symm
    exact Finset.sum_subset (Finset.subset_univ p) fun i _ hi ↦
      dite_eq_right_iff.mpr fun hP ↦ absurd ((hp i).mpr hP) hi
  rw [h1]
  exact Finset.sum_congr rfl fun i _ ↦
    (dite_eq_left_iff.mpr fun hnot ↦ absurd ((hp i.1).mp i.2) hnot).symm

/-- Equivalence between step-wise weak causal feedback (`StepWeakFeedback`) and full-horizon weak
feedback (`FullHorizonFeedback`) with `upperBlockTriangularOp T K`. -/
theorem stepWeakFeedback_iff_fullHorizonFeedback {T : ℕ} {U Z : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (K : Fin (T + 1) → Fin (T + 1) → (U →ₗ.[ℝ] Z))
    (u : HorizonSpace T U) (z : HorizonSpace T Z) :
    StepWeakFeedback K u z ↔ FullHorizonFeedback (upperBlockTriangularOp T K) u z := by
  constructor
  · intro hstep h
    have hh := mem_upperBlockTriangularOp_domain.mp h.2
    rw [horizonSpace_inner_apply u h.1, horizonSpace_inner_apply z (upperBlockTriangularOp T K h)]
    have hlhs :
        ∑ t : Fin (T + 1), ⟪u t, h.1 t⟫_ℝ =
          ∑ t : Fin (T + 1), ∑ s : Fin (T + 1),
            if hst : s ≤ t then
              ⟪z s, K t ⟨t.val - s.val, sub_lt_succ t s⟩ ⟨h.1 t, hh s t hst⟩⟫_ℝ
            else 0 := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hstep t (h.1 t) fun s hst ↦ hh s t hst]
      exact sum_attach_eq_sum_dite (Finset.Iic t) (· ≤ t) (fun _ ↦ Finset.mem_Iic)
        fun s hst ↦ ⟪z s, K t ⟨t.val - s.val, sub_lt_succ t s⟩ ⟨h.1 t, hh s t hst⟩⟫_ℝ
    have hrhs :
        ∑ s : Fin (T + 1), ⟪z s, upperBlockTriangularOp T K h s⟫_ℝ =
          ∑ s : Fin (T + 1), ∑ t : Fin (T + 1),
            if hst : s ≤ t then
              ⟪z s, K t ⟨t.val - s.val, sub_lt_succ t s⟩ ⟨h.1 t, hh s t hst⟩⟫_ℝ
            else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [upperBlockTriangularOp_apply, inner_sum]
      exact sum_attach_eq_sum_dite (Finset.Ici s) (s ≤ ·) (fun _ ↦ Finset.mem_Ici)
        fun t hst ↦ ⟪z s, K t ⟨t.val - s.val, sub_lt_succ t s⟩ ⟨h.1 t, hh s t hst⟩⟫_ℝ
    rw [hlhs, hrhs, Finset.sum_comm]
  · intro hfull t v hv
    have hmem : horizonSingle T t v ∈ (upperBlockTriangularOp T K).domain := by
      rw [mem_upperBlockTriangularOp_domain]; intro s r hsr
      by_cases hrt : r = t
      · subst hrt; simpa using hv s hsr
      · rw [horizonSingle_apply_of_ne hrt]
        exact (K r ⟨r.val - s.val, sub_lt_succ r s⟩).domain.zero_mem
    have htest := hfull ⟨horizonSingle T t v, hmem⟩
    rw [inner_horizonSingle_right, horizonSpace_inner_apply] at htest
    rw [htest]
    have hfilter :
        (∑ s : Fin (T + 1), ⟪z s, upperBlockTriangularOp T K ⟨horizonSingle T t v, hmem⟩ s⟫_ℝ) =
          ∑ s ∈ (Finset.Iic t).attach,
            ⟪z s.1, upperBlockTriangularOp T K ⟨horizonSingle T t v, hmem⟩ s.1⟫_ℝ := by
      rw [Finset.sum_attach (Finset.Iic t) (fun s ↦
        ⟪z s, upperBlockTriangularOp T K ⟨horizonSingle T t v, hmem⟩ s⟫_ℝ)]
      symm
      refine Finset.sum_subset (Finset.subset_univ (Finset.Iic t)) fun s _ hs ↦ ?_
      have hts : t < s := lt_of_not_ge fun hle ↦ hs (Finset.mem_Iic.mpr hle)
      rw [(isUpperBlockTriangular_upperBlockTriangularOp K).2 s t v hmem hts, inner_zero_right]
    rw [hfilter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [upperBlockTriangularOp_apply_single_of_le K (Finset.mem_Iic.mp s.2) hmem]

/-- Causality adjoint duality for bounded operators on `HorizonSpace`: a continuous linear operator
`M : HorizonSpace T E →L[ℝ] HorizonSpace T F` is upper block-triangular if and only if its
Hilbert-space adjoint `M.adjoint` is lower block-triangular. -/
theorem isUpperBlockTriangular_toPMap_iff_adjoint_isLowerBlockTriangular {T : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (M : HorizonSpace T E →L[ℝ] HorizonSpace T F) :
    IsUpperBlockTriangular (M.toLinearMap.toPMap ⊤) ↔
      IsLowerBlockTriangular (M.adjoint.toLinearMap.toPMap ⊤) := by
  constructor
  · intro hM
    refine ⟨fun _ _ _ ↦ Submodule.mem_top, fun s t w _ hst ↦ ?_⟩
    change (M.adjoint (horizonSingle T t w)) s = 0
    refine ext_inner_right ℝ fun (v : E) ↦ ?_
    rw [inner_zero_left, ← inner_horizonSingle_right (M.adjoint (horizonSingle T t w)) s v,
      ContinuousLinearMap.adjoint_inner_left, inner_horizonSingle_left]
    have hzero : M (horizonSingle T s v) t = 0 := hM.2 t s v Submodule.mem_top hst
    rw [hzero, inner_zero_right]
  · intro hMadj
    refine ⟨fun _ _ _ ↦ Submodule.mem_top, fun s t v _ hts ↦ ?_⟩
    change (M (horizonSingle T t v)) s = 0
    refine ext_inner_left ℝ fun (w : F) ↦ ?_
    rw [inner_zero_right, ← inner_horizonSingle_left s w (M (horizonSingle T t v)),
      ← ContinuousLinearMap.adjoint_inner_left, inner_horizonSingle_right]
    have hzero : M.adjoint (horizonSingle T s w) t = 0 := hMadj.2 t s w Submodule.mem_top hts
    rw [hzero, inner_zero_left]

end InnerProduct

/-! ### Constructive Neumann invertibility of unit-diagonal upper block-triangular operators -/

section UnitDiagonalInvertibility

variable {T : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A full-horizon partial linear operator $M : \mathscr{E} \to \mathscr{E}$ has *identity blocks
on the diagonal* (`HasIdentityDiag M`) if every single-slot domain element `horizonSingle T t v`
satisfies `(M (horizonSingle T t v)) t = v`. -/
def HasIdentityDiag (M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T E) : Prop :=
  ∀ (t : Fin (T + 1)) (v : E) (hv : horizonSingle T t v ∈ M.domain),
    M ⟨horizonSingle T t v, hv⟩ t = v

/-- Definitional unfolding of `HasIdentityDiag`. -/
theorem hasIdentityDiag_def (M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T E) :
    HasIdentityDiag M ↔
      ∀ (t : Fin (T + 1)) (v : E) (hv : horizonSingle T t v ∈ M.domain),
        M ⟨horizonSingle T t v, hv⟩ t = v := Iff.rfl

/-- Diagonal block entries of an operator satisfying `HasIdentityDiag` act as the identity on each
coordinate domain. -/
theorem HasIdentityDiag.blockEntry_diag {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T E}
    (hdiag : HasIdentityDiag M) (t : Fin (T + 1)) (v : (blockEntry M t t).domain) :
    blockEntry M t t v = v.1 := hdiag t v.1 v.2

/-- Restricting `LinearPMap.id ℝ (HorizonSpace T E)` to any submodule `D` has identity diagonal
blocks. -/
theorem hasIdentityDiag_id_domRestrict (D : Submodule ℝ (HorizonSpace T E)) :
    HasIdentityDiag ((LinearPMap.id ℝ (HorizonSpace T E)).domRestrict D) := by
  intro t v hv
  have hmem : horizonSingle T t v ∈ (LinearPMap.id ℝ (HorizonSpace T E)).domain := by
    rw [LinearPMap.id_domain]; exact Submodule.mem_top
  have heval :
      (LinearPMap.id ℝ (HorizonSpace T E)).domRestrict D ⟨horizonSingle T t v, hv⟩ =
        LinearPMap.id ℝ (HorizonSpace T E) ⟨horizonSingle T t v, hmem⟩ :=
    LinearPMap.domRestrict_apply rfl
  rw [heval, LinearPMap.id_apply, horizonSingle_apply_same]

/-- Subtracting an operator whose diagonal blocks vanish preserves `HasIdentityDiag`. -/
theorem HasIdentityDiag.sub_of_diag_zero {M N : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T E}
    (hM : HasIdentityDiag M)
    (hN : ∀ (t : Fin (T + 1)) (v : E) (hv : horizonSingle T t v ∈ N.domain),
      N ⟨horizonSingle T t v, hv⟩ t = 0) : HasIdentityDiag (M - N) := by
  intro t v hv
  rw [LinearPMap.sub_apply]
  have hproj :
      (M ⟨horizonSingle T t v, hv.1⟩ - N ⟨horizonSingle T t v, hv.2⟩) t =
        M ⟨horizonSingle T t v, hv.1⟩ t - N ⟨horizonSingle T t v, hv.2⟩ t :=
    map_sub (horizonProj T t) _ _
  rw [hproj, hM t v hv.1, hN t v hv.2, sub_zero]

private lemma sub_apply_eq_zero_of_gt {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T E}
    (hM : IsUpperBlockTriangular M) (hdiag : HasIdentityDiag M)
    (x : M.domain) (s : Fin (T + 1)) (hx : ∀ t : Fin (T + 1), s < t → x.1 t = 0) :
    (x.1 - M x) s = 0 := by
  have hproj : (x.1 - M x) s = x.1 s - M x s := map_sub (horizonProj T s) x.1 (M x)
  rw [hproj, hM.apply_eq_sum_Ici x s]
  have hsum : ∑ t ∈ Finset.Ici s, blockEntry M s t ⟨x.1 t, hM.1 x.1 t x.2⟩ = x.1 s := by
    rw [Finset.sum_eq_single s]
    · exact hdiag s (x.1 s) (hM.1 x.1 s x.2)
    · intro t ht hts
      have hzero : (⟨x.1 t, hM.1 x.1 t x.2⟩ : (blockEntry M s t).domain) = 0 :=
        Subtype.ext (hx t (lt_of_le_of_ne (Finset.mem_Ici.mp ht) hts.symm))
      rw [hzero, LinearPMap.map_zero]
    · exact fun hnot ↦ absurd (Finset.mem_Ici.mpr le_rfl) hnot
  rw [hsum, sub_self]

/-- Every upper block-triangular partial linear operator with identity diagonal blocks is injective
(`M.ker = ⊥`), proved by backward induction from time $T$ down to $0$. -/
theorem IsUpperBlockTriangular.ker_eq_bot {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T E}
    (hM : IsUpperBlockTriangular M) (hdiag : HasIdentityDiag M) : M.ker = ⊥ := by
  rw [LinearPMap.ker_eq_bot']; intro x hx0
  have hcoord : ∀ k : ℕ, ∀ s : Fin (T + 1), T - k ≤ s.val → x.1 s = 0 := by
    intro k; induction k with
    | zero =>
      intro s hs
      have hst : s = Fin.last T := Fin.ext (by have := s.isLt; simp only [Fin.val_last]; omega)
      subst hst
      have hsub := sub_apply_eq_zero_of_gt hM hdiag x (Fin.last T) fun t ht ↦
        absurd ht (not_lt_of_ge (Fin.le_last t))
      rwa [hx0, sub_zero] at hsub
    | succ k ih =>
      intro s hs
      have hsub := sub_apply_eq_zero_of_gt hM hdiag x s fun t hst ↦
        ih t (by have : s.val < t.val := hst; omega)
      rwa [hx0, sub_zero] at hsub
  apply Subtype.ext; ext s; exact hcoord T s (by simp)

private def domEndo {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T E}
    (hrange : M.range ≤ M.domain) : M.domain →ₗ[ℝ] M.domain :=
  M.toFun.codRestrict M.domain fun x ↦ hrange (LinearPMap.apply_mem_range M x)

private def nilpotentPart {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T E}
    (hrange : M.range ≤ M.domain) : M.domain →ₗ[ℝ] M.domain :=
  LinearMap.id - domEndo hrange

private lemma nilpotentPart_pow_eq_zero_of_gt {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T E}
    (hM : IsUpperBlockTriangular M) (hdiag : HasIdentityDiag M) (hrange : M.range ≤ M.domain) :
    ∀ (k : ℕ) (x : M.domain) (s : Fin (T + 1)),
      T < s.val + k → ((nilpotentPart hrange ^ k) x).1 s = 0
  | 0, _, s, hs => absurd hs (by have := s.isLt; omega)
  | k + 1, x, s, hs => by
    have hstep :
        (nilpotentPart hrange ^ (k + 1)) x =
          nilpotentPart hrange ((nilpotentPart hrange ^ k) x) := by rw [pow_succ']; rfl
    rw [hstep]
    change (((nilpotentPart hrange ^ k) x).1 - M ((nilpotentPart hrange ^ k) x)) s = 0
    exact sub_apply_eq_zero_of_gt hM hdiag ((nilpotentPart hrange ^ k) x) s fun t hst ↦
      nilpotentPart_pow_eq_zero_of_gt hM hdiag hrange k x t
        (by have : s.val < t.val := hst; omega)

private lemma nilpotentPart_pow_succ_eq_zero {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T E}
    (hM : IsUpperBlockTriangular M) (hdiag : HasIdentityDiag M) (hrange : M.range ≤ M.domain) :
    nilpotentPart hrange ^ (T + 1) = 0 := by
  ext x : 1; apply Subtype.ext; ext s
  exact nilpotentPart_pow_eq_zero_of_gt hM hdiag hrange (T + 1) x s (by omega)

private def neumannInv {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T E}
    (hrange : M.range ≤ M.domain) : M.domain →ₗ[ℝ] M.domain :=
  ∑ k ∈ Finset.range (T + 1), nilpotentPart hrange ^ k

private lemma domEndo_neumannInv_apply {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T E}
    (hM : IsUpperBlockTriangular M) (hdiag : HasIdentityDiag M) (hrange : M.range ≤ M.domain)
    (x : M.domain) : domEndo hrange (neumannInv hrange x) = x := by
  have h1 : domEndo hrange = LinearMap.id - nilpotentPart hrange := by simp [nilpotentPart]
  rw [h1, neumannInv, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply, map_sum]
  have hmul :
      ∑ k ∈ Finset.range (T + 1), nilpotentPart hrange ((nilpotentPart hrange ^ k) x) =
        ∑ k ∈ Finset.range (T + 1), (nilpotentPart hrange ^ (k + 1)) x :=
    Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; rfl
  have hsplit1 :
      ∑ k ∈ Finset.range (T + 1), (nilpotentPart hrange ^ k) x =
        (∑ k ∈ Finset.range T, (nilpotentPart hrange ^ (k + 1)) x) + x := by
    rw [Finset.sum_range_succ', pow_zero, one_apply_eq_self]
  have hsplit2 :
      ∑ k ∈ Finset.range (T + 1), (nilpotentPart hrange ^ (k + 1)) x =
        (∑ k ∈ Finset.range T, (nilpotentPart hrange ^ (k + 1)) x) +
          (nilpotentPart hrange ^ (T + 1)) x := Finset.sum_range_succ _ T
  rw [hmul, hsplit1, hsplit2, nilpotentPart_pow_succ_eq_zero hM hdiag hrange,
    LinearMap.zero_apply, add_zero]
  abel

/-- If `M` is upper block-triangular with identity diagonal and `M.range ≤ M.domain`, then
`M.range = M.domain`. -/
theorem IsUpperBlockTriangular.range_eq_domain {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T E}
    (hM : IsUpperBlockTriangular M) (hdiag : HasIdentityDiag M) (hrange : M.range ≤ M.domain) :
    M.range = M.domain :=
  le_antisymm hrange fun y hy ↦ LinearPMap.mem_range.mpr
    ⟨neumannInv hrange ⟨y, hy⟩, congrArg Subtype.val (domEndo_neumannInv_apply hM hdiag hrange _)⟩

/-- Under `IsUpperBlockTriangular M`, `HasIdentityDiag M`, and `M.range ≤ M.domain`, the domain of
`M.inverse` equals `M.domain`. -/
theorem IsUpperBlockTriangular.inverse_domain_eq_domain
    {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T E}
    (hM : IsUpperBlockTriangular M) (hdiag : HasIdentityDiag M) (hrange : M.range ≤ M.domain) :
    M.inverse.domain = M.domain := by
  rw [LinearPMap.inverse_domain_eq_range, hM.range_eq_domain hdiag hrange]

/-- Under `IsUpperBlockTriangular M` and `HasIdentityDiag M`, the range of `M.inverse` equals
`M.domain`. -/
theorem IsUpperBlockTriangular.inverse_range_eq_domain
    {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T E}
    (hM : IsUpperBlockTriangular M) (hdiag : HasIdentityDiag M) :
    M.inverse.range = M.domain :=
  LinearPMap.inverse_range_eq_domain (hM.ker_eq_bot hdiag)

/-- Left inverse identity on `M.domain`: `M.inverse ⟨M x, hx⟩ = x.1`. -/
theorem IsUpperBlockTriangular.inverse_apply_apply
    {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T E}
    (hM : IsUpperBlockTriangular M) (hdiag : HasIdentityDiag M)
    (x : M.domain) (hx : M x ∈ M.inverse.domain) :
    M.inverse ⟨M x, hx⟩ = x.1 :=
  LinearPMap.inverse_apply_eq (hM.ker_eq_bot hdiag) rfl

/-- Right inverse identity on `M.domain` when `M.range ≤ M.domain`: for any `y : M.domain`,
`M ⟨M.inverse ⟨y.1, hy⟩, hMy⟩ = y.1`. -/
theorem IsUpperBlockTriangular.apply_inverse_apply
    {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T E}
    (hM : IsUpperBlockTriangular M) (hdiag : HasIdentityDiag M) (hrange : M.range ≤ M.domain)
    (y : M.domain)
    (hy : y.1 ∈ M.inverse.domain := by
      rw [hM.inverse_domain_eq_domain hdiag hrange]; exact y.2)
    (hMy : M.inverse ⟨y.1, hy⟩ ∈ M.domain := by
      rw [← hM.inverse_range_eq_domain hdiag]
      exact LinearPMap.apply_mem_range M.inverse ⟨y.1, hy⟩) :
    M ⟨M.inverse ⟨y.1, hy⟩, hMy⟩ = y.1 := by
  let x : M.domain := neumannInv hrange y
  have hMx : M x = y.1 := congrArg Subtype.val (domEndo_neumannInv_apply hM hdiag hrange y)
  have hinv : M.inverse ⟨y.1, hy⟩ = x.1 := LinearPMap.inverse_apply_eq (hM.ker_eq_bot hdiag) hMx
  have hsub : (⟨M.inverse ⟨y.1, hy⟩, hMy⟩ : M.domain) = x := Subtype.ext hinv
  rw [hsub, hMx]

private lemma inverse_eq_neumannInv {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T E}
    (hM : IsUpperBlockTriangular M) (hdiag : HasIdentityDiag M) (hrange : M.range ≤ M.domain)
    (y : M.domain) (hy : y.1 ∈ M.inverse.domain) :
    M.inverse ⟨y.1, hy⟩ = (neumannInv hrange y).1 :=
  LinearPMap.inverse_apply_eq (hM.ker_eq_bot hdiag) (x := neumannInv hrange y)
    (congrArg Subtype.val (domEndo_neumannInv_apply hM hdiag hrange y))

private lemma nilpotentPart_pow_eq_zero_of_ge {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T E}
    (hM : IsUpperBlockTriangular M) (hrange : M.range ≤ M.domain) (r : Fin (T + 1)) :
    ∀ (k : ℕ) (x : M.domain),
      (∀ q : Fin (T + 1), r ≤ q → x.1 q = 0) →
      ∀ s : Fin (T + 1), r ≤ s → ((nilpotentPart hrange ^ k) x).1 s = 0
  | 0, x, hx, s, hrs => hx s hrs
  | k + 1, x, hx, s, hrs => by
    have ih := nilpotentPart_pow_eq_zero_of_ge hM hrange r k x hx
    have hstep :
        (nilpotentPart hrange ^ (k + 1)) x =
          nilpotentPart hrange ((nilpotentPart hrange ^ k) x) := by rw [pow_succ']; rfl
    rw [hstep]
    have hproj :
        (((nilpotentPart hrange ^ k) x).1 - M ((nilpotentPart hrange ^ k) x)) s =
          ((nilpotentPart hrange ^ k) x).1 s - M ((nilpotentPart hrange ^ k) x) s :=
      map_sub (horizonProj T s) _ _
    change (((nilpotentPart hrange ^ k) x).1 - M ((nilpotentPart hrange ^ k) x)) s = 0
    rw [hproj, ih s hrs, zero_sub, neg_eq_zero]
    exact hM.apply_eq_zero_of_forall_ge ((nilpotentPart hrange ^ k) x) hrs ih

/-- Under `IsUpperBlockTriangular M`, `HasIdentityDiag M`, and `M.range ≤ M.domain`, the partial
inverse `M.inverse` is again upper block-triangular. -/
theorem IsUpperBlockTriangular.inverse {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T E}
    (hM : IsUpperBlockTriangular M) (hdiag : HasIdentityDiag M) (hrange : M.range ≤ M.domain) :
    IsUpperBlockTriangular M.inverse := by
  have hdom := hM.inverse_domain_eq_domain hdiag hrange
  refine ⟨fun f t hf ↦ ?_, fun s t v hv hts ↦ ?_⟩
  · rw [hdom] at hf ⊢; exact hM.1 f t hf
  · have hvt : horizonSingle T t v ∈ M.domain := hdom ▸ hv
    rw [inverse_eq_neumannInv hM hdiag hrange ⟨horizonSingle T t v, hvt⟩ hv, neumannInv,
      LinearMap.sum_apply, Submodule.coe_sum, horizonSpace_sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    exact nilpotentPart_pow_eq_zero_of_ge hM hrange s k ⟨horizonSingle T t v, hvt⟩
      (fun q hsq ↦ horizonSingle_apply_of_ne (ne_of_gt (lt_of_lt_of_le hts hsq)) v) s le_rfl

/-- Under `IsUpperBlockTriangular M`, `HasIdentityDiag M`, and `M.range ≤ M.domain`, the partial
inverse `M.inverse` also has identity blocks on the diagonal (`HasIdentityDiag M.inverse`). -/
theorem HasIdentityDiag.inverse {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T E}
    (hM : IsUpperBlockTriangular M) (hdiag : HasIdentityDiag M) (hrange : M.range ≤ M.domain) :
    HasIdentityDiag M.inverse := by
  have hdom := hM.inverse_domain_eq_domain hdiag hrange
  intro t v hv
  have hvt : horizonSingle T t v ∈ M.domain := hdom ▸ hv
  rw [inverse_eq_neumannInv hM hdiag hrange ⟨horizonSingle T t v, hvt⟩ hv, neumannInv,
    LinearMap.sum_apply, Submodule.coe_sum, horizonSpace_sum_apply,
    Finset.sum_range_succ', pow_zero, one_apply_eq_self]
  have hhead : (⟨horizonSingle T t v, hvt⟩ : M.domain).1 t = v := horizonSingle_apply_same t v
  let y : M.domain := nilpotentPart hrange ⟨horizonSingle T t v, hvt⟩
  have hy : ∀ r : Fin (T + 1), t ≤ r → y.1 r = 0 := by
    intro r htr
    rcases eq_or_lt_of_le htr with rfl | hlt
    · have hproj :
          (horizonSingle T t v - M ⟨horizonSingle T t v, hvt⟩) t =
            horizonSingle T t v t - M ⟨horizonSingle T t v, hvt⟩ t :=
        map_sub (horizonProj T t) _ _
      change (horizonSingle T t v - M ⟨horizonSingle T t v, hvt⟩) t = 0
      rw [hproj, horizonSingle_apply_same, hdiag t v hvt, sub_self]
    · exact nilpotentPart_pow_eq_zero_of_ge hM hrange r 1 ⟨horizonSingle T t v, hvt⟩
        (fun q hrq ↦ horizonSingle_apply_of_ne (ne_of_gt (lt_of_lt_of_le hlt hrq)) v) r le_rfl
  have hrest :
      ∑ k ∈ Finset.range T,
          ((nilpotentPart hrange ^ (k + 1)) ⟨horizonSingle T t v, hvt⟩).1 t = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hpow :
        (nilpotentPart hrange ^ (k + 1)) ⟨horizonSingle T t v, hvt⟩ =
          (nilpotentPart hrange ^ k) y := by rw [pow_succ]; rfl
    rw [hpow]
    exact nilpotentPart_pow_eq_zero_of_ge hM hrange t k y hy t le_rfl
  rw [hhead, hrest, zero_add]

end UnitDiagonalInvertibility

end UpperBlockTriangular

end
end Papers.arxiv_2410_02658
