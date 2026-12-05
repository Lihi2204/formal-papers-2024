module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph W. Jerome, "Linear Reduction and
   Homotopy Control for Steady Drift-Diffusion Systems in Narrow Convex Domains",
   arXiv:2412.01918 (v1), https://arxiv.org/abs/2412.01918. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.Dual
import PaperLib.Analysis.FixedPoint.MinkowskiLeraySchauder
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Surjectivity of Monotone Plus Strongly Continuous Operators

This module formalizes Section 2.2 (`Proposition 2.1`, `\label{surj}`) of Jerome's work on linear
reduction and homotopy control for steady drift-diffusion systems: on any (not necessarily
separable) reflexive real Banach space $X$, any coercive operator $L = L_1 + L_2 : X \to X^*$
decomposed into a monotone continuous part $L_1$ and a strongly continuous part $L_2$ is
surjective (boundedness of $L$ is not needed when $L_1$ is norm-continuous and $L_2$ is strongly
continuous, so this strictly generalizes `Proposition 2.1`).

The proof combines:
1. Finite-dimensional Brouwer fixed-point solvability on closed balls (derived from the
   Minkowski-gauge Leray--Schauder theorem) and a Euclidean Riesz isomorphism on
   finite-dimensional Galerkin subspaces $V_S = \mathrm{span}(S)$ for finite $S \subset X$;
2. Reflexive weak compactness and the finite intersection property over all $y \in X$ to obtain
   a weak cluster point $u$ of the Minty sets;
3. Whitley's weak-sequential extraction lemma, strong continuity of $L_2$, and Minty's trick to
   pass to the limit $L(u) = f$.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_01918

open Filter Metric Set TopologicalSpace Topology

section OperatorPredicates

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Monotonicity of a nonlinear operator $L : X \to X^*$ on a real normed space:
$\langle L(u) - L(v), u - v \rangle \ge 0$ for all $u, v \in X$. -/
def IsMonotoneOp (L : X → StrongDual ℝ X) : Prop :=
  ∀ u v : X, 0 ≤ (L u - L v) (u - v)

/-- Unfolding lemma for `IsMonotoneOp`. -/
theorem isMonotoneOp_def (L : X → StrongDual ℝ X) :
    IsMonotoneOp L ↔ ∀ u v : X, 0 ≤ (L u - L v) (u - v) :=
  Iff.rfl

/-- Characterization of `IsMonotoneOp`. -/
@[simp]
theorem isMonotoneOp_iff (L : X → StrongDual ℝ X) :
    IsMonotoneOp L ↔ ∀ u v : X, 0 ≤ (L u - L v) (u - v) :=
  Iff.rfl

/-- The sum of two monotone operators is monotone. -/
theorem IsMonotoneOp.add {L₁ L₂ : X → StrongDual ℝ X}
    (h₁ : IsMonotoneOp L₁) (h₂ : IsMonotoneOp L₂) :
    IsMonotoneOp (L₁ + L₂) := by
  intro u v
  have hsub : (L₁ + L₂) u - (L₁ + L₂) v = (L₁ u - L₁ v) + (L₂ u - L₂ v) := by
    ext w
    simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  rw [hsub, add_apply]
  exact add_nonneg (h₁ u v) (h₂ u v)

/-- A nonnegative scalar multiple of a monotone operator is monotone. -/
theorem IsMonotoneOp.smul {c : ℝ} (hc : 0 ≤ c) {L : X → StrongDual ℝ X}
    (hL : IsMonotoneOp L) :
    IsMonotoneOp (c • L) := by
  intro u v
  have hsub : (c • L) u - (c • L) v = c • (L u - L v) := by
    ext w
    simp [mul_sub]
  rw [hsub, smul_apply, smul_eq_mul]
  exact mul_nonneg hc (hL u v)

/-- Subtracting a constant functional preserves monotonicity. -/
theorem IsMonotoneOp.sub_const {L : X → StrongDual ℝ X}
    (hL : IsMonotoneOp L) (f : StrongDual ℝ X) :
    IsMonotoneOp (fun u ↦ L u - f) := by
  intro u v
  have hsub : (L u - f) - (L v - f) = L u - L v := sub_sub_sub_cancel_right _ _ _
  rw [hsub]
  exact hL u v

/-- A positive-semidefinite bounded linear operator $T : X \to_L X^*$ is monotone. -/
theorem isMonotoneOp_of_continuousLinearMap (T : X →L[ℝ] StrongDual ℝ X)
    (hT : ∀ u : X, 0 ≤ T u u) :
    IsMonotoneOp (fun u ↦ T u) := by
  intro u v
  have hsub : T u - T v = T (u - v) := (map_sub T u v).symm
  rw [hsub]
  exact hT (u - v)

/-- Sequential strong continuity (weak-to-norm continuity) of an operator $L : X \to X^*$:
whenever $u_n \rightharpoonup u$ weakly in $X$, $L(u_n) \to L(u)$ strongly in $X^*$. -/
def IsStronglyContinuousOp (L : X → StrongDual ℝ X) : Prop :=
  ∀ (uSeq : ℕ → X) (u : X),
    Tendsto (fun n ↦ toWeakSpace ℝ X (uSeq n)) atTop (nhds (toWeakSpace ℝ X u)) →
      Tendsto (fun n ↦ L (uSeq n)) atTop (nhds (L u))

/-- Unfolding lemma for `IsStronglyContinuousOp`. -/
theorem isStronglyContinuousOp_def (L : X → StrongDual ℝ X) :
    IsStronglyContinuousOp L ↔
      ∀ (uSeq : ℕ → X) (u : X),
        Tendsto (fun n ↦ toWeakSpace ℝ X (uSeq n)) atTop (nhds (toWeakSpace ℝ X u)) →
          Tendsto (fun n ↦ L (uSeq n)) atTop (nhds (L u)) :=
  Iff.rfl

/-- Characterization of `IsStronglyContinuousOp`. -/
@[simp]
theorem isStronglyContinuousOp_iff (L : X → StrongDual ℝ X) :
    IsStronglyContinuousOp L ↔
      ∀ (uSeq : ℕ → X) (u : X),
        Tendsto (fun n ↦ toWeakSpace ℝ X (uSeq n)) atTop (nhds (toWeakSpace ℝ X u)) →
          Tendsto (fun n ↦ L (uSeq n)) atTop (nhds (L u)) :=
  Iff.rfl

/-- Every strongly continuous operator on a real normed space is norm-to-norm continuous. -/
theorem IsStronglyContinuousOp.continuous {L : X → StrongDual ℝ X}
    (hL : IsStronglyContinuousOp L) :
    Continuous L := by
  refine SeqContinuous.continuous fun uSeq u hu ↦ ?_
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ X (uSeq n)) atTop (nhds (toWeakSpace ℝ X u)) :=
    ((toWeakSpaceCLM ℝ X).continuous.tendsto u).comp hu
  exact hL uSeq u hweak

/-- The sum of two strongly continuous operators is strongly continuous. -/
theorem IsStronglyContinuousOp.add {L₁ L₂ : X → StrongDual ℝ X}
    (h₁ : IsStronglyContinuousOp L₁) (h₂ : IsStronglyContinuousOp L₂) :
    IsStronglyContinuousOp (L₁ + L₂) := by
  intro uSeq u hweak
  exact (h₁ uSeq u hweak).add (h₂ uSeq u hweak)

/-- A constant operator is strongly continuous. -/
theorem IsStronglyContinuousOp.const (f : StrongDual ℝ X) :
    IsStronglyContinuousOp (fun _ ↦ f) :=
  fun _ _ _ ↦ tendsto_const_nhds

/-- Boundedness of an operator $L : X \to X^*$: images of bounded sets in $X$ are bounded in
$X^*$. -/
def IsBoundedOp (L : X → StrongDual ℝ X) : Prop :=
  ∀ s : Set X, Bornology.IsBounded s → Bornology.IsBounded (L '' s)

/-- Unfolding lemma for `IsBoundedOp`. -/
theorem isBoundedOp_def (L : X → StrongDual ℝ X) :
    IsBoundedOp L ↔ ∀ s : Set X, Bornology.IsBounded s → Bornology.IsBounded (L '' s) :=
  Iff.rfl

/-- Characterization of `IsBoundedOp`. -/
@[simp]
theorem isBoundedOp_iff (L : X → StrongDual ℝ X) :
    IsBoundedOp L ↔ ∀ s : Set X, Bornology.IsBounded s → Bornology.IsBounded (L '' s) :=
  Iff.rfl

/-- The sum of two bounded operators is bounded. -/
theorem IsBoundedOp.add {L₁ L₂ : X → StrongDual ℝ X}
    (h₁ : IsBoundedOp L₁) (h₂ : IsBoundedOp L₂) :
    IsBoundedOp (L₁ + L₂) := by
  intro s hs
  obtain ⟨C₁, hC₁⟩ := isBounded_iff_forall_norm_le.mp (h₁ s hs)
  obtain ⟨C₂, hC₂⟩ := isBounded_iff_forall_norm_le.mp (h₂ s hs)
  refine isBounded_iff_forall_norm_le.mpr ⟨C₁ + C₂, ?_⟩
  rintro - ⟨x, hx, rfl⟩
  exact (norm_add_le _ _).trans
    (add_le_add (hC₁ _ (mem_image_of_mem _ hx)) (hC₂ _ (mem_image_of_mem _ hx)))

/-- Coercivity of an operator $L : X \to X^*$:
$\lim_{\|x\| \to \infty} \langle L(x), x \rangle / \|x\| = +\infty$, formalized without division
as $\forall M \in \mathbb{R},\ \exists R > 0,\ \forall x \in X,\ R \le \|x\| \implies
M \|x\| \le \langle L(x), x \rangle$. -/
def IsCoerciveOp (L : X → StrongDual ℝ X) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ x : X, R ≤ ‖x‖ → M * ‖x‖ ≤ L x x

/-- Unfolding lemma for `IsCoerciveOp`. -/
theorem isCoerciveOp_def (L : X → StrongDual ℝ X) :
    IsCoerciveOp L ↔ ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ x : X, R ≤ ‖x‖ → M * ‖x‖ ≤ L x x :=
  Iff.rfl

/-- Characterization of `IsCoerciveOp`. -/
@[simp]
theorem isCoerciveOp_iff (L : X → StrongDual ℝ X) :
    IsCoerciveOp L ↔ ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ x : X, R ≤ ‖x‖ → M * ‖x‖ ≤ L x x :=
  Iff.rfl

/-- Subtracting a bounded linear functional preserves coercivity. -/
theorem IsCoerciveOp.sub_const {L : X → StrongDual ℝ X}
    (hL : IsCoerciveOp L) (f : StrongDual ℝ X) :
    IsCoerciveOp (fun u ↦ L u - f) := by
  intro M
  obtain ⟨R, hR, hbound⟩ := hL (M + ‖f‖)
  refine ⟨R, hR, fun x hx ↦ ?_⟩
  have h1 : (M + ‖f‖) * ‖x‖ ≤ L x x := hbound x hx
  have h2 : f x ≤ ‖f‖ * ‖x‖ := (Real.le_norm_self _).trans (f.le_opNorm x)
  rw [sub_apply]
  linarith

/-- A coercive operator is strictly positive on a sphere of sufficiently large radius $R > 0$. -/
theorem IsCoerciveOp.exists_sphere_pos {L : X → StrongDual ℝ X}
    (hL : IsCoerciveOp L) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : X, ‖x‖ = R → 0 < L x x := by
  obtain ⟨R, hR, hbound⟩ := hL 1
  refine ⟨R, hR, fun x hx ↦ ?_⟩
  have h1 : 1 * ‖x‖ ≤ L x x := hbound x hx.ge
  linarith

end OperatorPredicates

section FiniteDimGalerkin

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Brouwer fixed-point theorem on a closed ball** (for maps continuous on the ball):
if $V$ is a finite-dimensional real normed space, $R > 0$, and $T : V \to V$ is continuous on
$\overline{B}(0, R)$ and maps $\overline{B}(0, R)$ into itself, then $T$ has a fixed point in
$\overline{B}(0, R)$. -/
theorem brouwer_fixedPoint_closedBall_on {R : ℝ} (hR : 0 < R) {T : V → V}
    (hT_cont : ContinuousOn T (closedBall 0 R))
    (hT_maps : ∀ x ∈ closedBall 0 R, T x ∈ closedBall 0 R) :
    ∃ x ∈ closedBall 0 R, T x = x := by
  have hcomp : IsCompact (closedBall (0 : V) R) := isCompact_closedBall 0 R
  have hconv : Convex ℝ (closedBall (0 : V) R) := convex_closedBall 0 R
  have hint : (0 : V) ∈ interior (closedBall 0 R) :=
    mem_interior.mpr ⟨ball 0 R, ball_subset_closedBall, isOpen_ball, mem_ball_self hR⟩
  have hbd : ∀ x ∈ frontier (closedBall (0 : V) R), ∀ t ∈ Ioo (0 : ℝ) 1,
      x ≠ (1 - t) • (0 : V) + t • T x := by
    intro x hx_fr t ht hxeq
    have hx_mem : x ∈ closedBall (0 : V) R := hcomp.isClosed.closure_eq ▸ hx_fr.1
    have hx_not_ball : x ∉ ball (0 : V) R := fun hx_b ↦
      hx_fr.2 (mem_interior.mpr ⟨ball 0 R, ball_subset_closedBall, isOpen_ball, hx_b⟩)
    have hx_norm_le : ‖x‖ ≤ R := by simpa [dist_zero_right] using hx_mem
    rw [mem_ball, dist_zero_right, not_lt] at hx_not_ball
    have hx_norm : ‖x‖ = R := le_antisymm hx_norm_le hx_not_ball
    have hTx_norm : ‖T x‖ ≤ R := by
      simpa [dist_zero_right] using hT_maps x hx_mem
    have hxeq' : x = t • T x := by simpa using hxeq
    have hnorm_eq : ‖x‖ = t * ‖T x‖ := by
      conv_lhs => rw [hxeq']
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    have hlt : t * ‖T x‖ < R := by
      calc
        t * ‖T x‖ ≤ t * R := mul_le_mul_of_nonneg_left hTx_norm ht.1.le
        _ < 1 * R := mul_lt_mul_of_pos_right ht.2 hR
        _ = R := one_mul R
    linarith
  obtain ⟨x, hx, hfix⟩ :=
    TauCeti.leraySchauderFixedPoint_compactConvex hcomp hconv hint hT_cont hbd
  exact ⟨x, hx, hfix⟩

/-- **Brouwer fixed-point theorem on a closed ball**: if $V$ is a finite-dimensional real normed
space, $R > 0$, and $T : V \to V$ is continuous and maps $\overline{B}(0, R)$ into itself, then
$T$ has a fixed point in $\overline{B}(0, R)$. -/
theorem brouwer_fixedPoint_closedBall {R : ℝ} (hR : 0 < R) {T : V → V}
    (hT_cont : Continuous T)
    (hT_maps : ∀ x ∈ closedBall 0 R, T x ∈ closedBall 0 R) :
    ∃ x ∈ closedBall 0 R, T x = x :=
  brouwer_fixedPoint_closedBall_on hR hT_cont.continuousOn hT_maps

/-- **Finite-dimensional Galerkin zero lemma**: on a finite-dimensional real normed space $V$, if
$A : V \to V^*$ is continuous and $\langle A(x), x \rangle > 0$ for all $x \in V$ with
$\|x\| = R$ ($R > 0$), then there exists $x \in \overline{B}(0, R)$ such that $A(x) = 0$. -/
theorem finiteDim_galerkin_zero {R : ℝ} (hR : 0 < R) {A : V → StrongDual ℝ V}
    (hA_cont : Continuous A)
    (hA_bdry : ∀ x : V, ‖x‖ = R → 0 < A x x) :
    ∃ x ∈ closedBall 0 R, A x = 0 := by
  by_contra hno
  push Not at hno
  let n := Module.finrank ℝ V
  let b := Module.finBasis ℝ V
  let e₀ : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    b.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin n) := e₀.toContinuousLinearEquiv
  let riesz := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
  let g : V → V := fun x ↦ e.symm (riesz (A x ∘L e.symm.toContinuousLinearMap))
  have hg_inner : ∀ x : V, inner ℝ (e (g x)) (e x) = A x x := by
    intro x
    have heg : e (g x) = riesz (A x ∘L e.symm.toContinuousLinearMap) := e.apply_symm_apply _
    rw [heg, InnerProductSpace.toDual_symm_apply]
    simp
  have hg_cont : Continuous g := by
    have hcomp_cont : Continuous (fun x : V ↦ A x ∘L e.symm.toContinuousLinearMap) :=
      hA_cont.clm_comp continuous_const
    exact e.symm.continuous.comp (riesz.continuous.comp hcomp_cont)
  have hg_ne : ∀ x ∈ closedBall (0 : V) R, g x ≠ 0 := by
    intro x hx hgx0
    have hA_ne : A x ≠ 0 := hno x hx
    obtain ⟨w, hw⟩ : ∃ w : V, A x w ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hA_ne (ContinuousLinearMap.ext hall)
    have hinner0 : inner ℝ (e (g x)) (e w) = 0 := by simp [hgx0]
    have hinner_eq : inner ℝ (e (g x)) (e w) = A x w := by
      have heg : e (g x) = riesz (A x ∘L e.symm.toContinuousLinearMap) := e.apply_symm_apply _
      rw [heg, InnerProductSpace.toDual_symm_apply]
      simp
    exact hw (hinner_eq.symm.trans hinner0)
  let T : V → V := fun x ↦ (-R / ‖g x‖) • g x
  have hT_cont : ContinuousOn T (closedBall 0 R) := by
    refine ContinuousOn.smul ?_ hg_cont.continuousOn
    refine continuousOn_const.div hg_cont.norm.continuousOn ?_
    intro x hx
    exact norm_ne_zero_iff.mpr (hg_ne x hx)
  have hT_maps : ∀ x ∈ closedBall 0 R, T x ∈ closedBall 0 R := by
    intro x hx
    have hgnorm_pos : 0 < ‖g x‖ := norm_pos_iff.mpr (hg_ne x hx)
    rw [mem_closedBall, dist_zero_right]
    dsimp [T]
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hR, abs_of_pos hgnorm_pos,
      div_mul_cancel₀ _ hgnorm_pos.ne']
  obtain ⟨x, hx, hfix⟩ := brouwer_fixedPoint_closedBall_on hR hT_cont hT_maps
  have hgnorm_pos : 0 < ‖g x‖ := norm_pos_iff.mpr (hg_ne x hx)
  have hx_norm : ‖x‖ = R := by
    calc
      ‖x‖ = ‖T x‖ := by rw [hfix]
      _ = ‖(-R / ‖g x‖) • g x‖ := rfl
      _ = |(-R / ‖g x‖)| * ‖g x‖ := norm_smul _ _
      _ = (R / ‖g x‖) * ‖g x‖ := by
          rw [abs_div, abs_neg, abs_of_pos hR, abs_of_pos hgnorm_pos]
      _ = R := div_mul_cancel₀ R hgnorm_pos.ne'
  have hgx_smul : g x = (-‖g x‖ / R) • x := by
    calc
      g x = ((-‖g x‖ / R) * (-R / ‖g x‖)) • g x := by
          have hprod : (-‖g x‖ / R) * (-R / ‖g x‖) = 1 := by
            field_simp [hR.ne', hgnorm_pos.ne']
          rw [hprod, one_smul]
      _ = (-‖g x‖ / R) • T x := mul_smul _ _ _
      _ = (-‖g x‖ / R) • x := by rw [hfix]
  have hAxx_nonpos : A x x ≤ 0 := by
    rw [← hg_inner x, hgx_smul, map_smul, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    have hcoeff : -‖g x‖ / R ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (norm_nonneg _)) hR.le
    exact mul_nonpos_of_nonpos_of_nonneg hcoeff (sq_nonneg _)
  exact not_lt_of_ge hAxx_nonpos (hA_bdry x hx_norm)

end FiniteDimGalerkin

section Surjectivity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma tendsto_eval_of_tendsto_toWeakSpace {uSeq : ℕ → X} {u : X}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ X (uSeq n)) atTop (nhds (toWeakSpace ℝ X u)))
    (g : StrongDual ℝ X) :
    Tendsto (fun n ↦ g (uSeq n)) atTop (nhds (g u)) := by
  have heval : Continuous (fun w : WeakSpace ℝ X ↦ (topDualPairing ℝ X).flip w g) :=
    WeakBilin.eval_continuous (topDualPairing ℝ X).flip g
  exact (heval.tendsto (toWeakSpace ℝ X u)).comp hweak

private lemma tendsto_dual_apply_of_norm_and_weak {gSeq : ℕ → StrongDual ℝ X} {g : StrongDual ℝ X}
    (hg : Tendsto gSeq atTop (nhds g)) {zSeq : ℕ → X} {z : X} {C : ℝ}
    (hz_bdd : ∀ n : ℕ, ‖zSeq n‖ ≤ C)
    (hz_weak : Tendsto (fun n ↦ toWeakSpace ℝ X (zSeq n)) atTop (nhds (toWeakSpace ℝ X z))) :
    Tendsto (fun n ↦ gSeq n (zSeq n)) atTop (nhds (g z)) := by
  have h1 : Tendsto (fun n ↦ (gSeq n - g) (zSeq n)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun n ↦ ‖gSeq n - g‖ * C) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · calc
        ‖(gSeq n - g) (zSeq n)‖ ≤ ‖gSeq n - g‖ * ‖zSeq n‖ := (gSeq n - g).le_opNorm _
        _ ≤ ‖gSeq n - g‖ * C := mul_le_mul_of_nonneg_left (hz_bdd n) (norm_nonneg _)
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hg).mul_const C
  have h2 : Tendsto (fun n ↦ g (zSeq n)) atTop (nhds (g z)) :=
    tendsto_eval_of_tendsto_toWeakSpace hz_weak g
  simpa using h1.add h2

private lemma exists_finset_norming_of_finiteDimensional
    (E : Submodule ℝ X) [FiniteDimensional ℝ E] :
    ∃ F : Finset (StrongDual ℝ X),
      (∀ g ∈ F, ‖g‖ = 1) ∧
      ∀ w ∈ E, w ≠ 0 → ∃ g ∈ F, (1 / 2 : ℝ) * ‖w‖ ≤ |g w| := by
  classical
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hsphere : IsCompact (sphere (0 : E) 1) := isCompact_sphere (0 : E) 1
  obtain ⟨t, ht_mem, ht_cov⟩ := hsphere.elim_nhds_subcover (fun z : E ↦ ball z (1 / 2))
    (fun z _ ↦ ball_mem_nhds z (by norm_num))
  have hpick : ∀ z : E, ∃ g : StrongDual ℝ X, z ∈ sphere (0 : E) 1 → ‖g‖ = 1 ∧ g (z : X) = 1 := by
    intro z
    by_cases hz : z ∈ sphere (0 : E) 1
    · have hnorm : ‖(z : X)‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz
      obtain ⟨g, hg1, hgx⟩ := exists_dual_vector ℝ (z : X) (by simp [hnorm])
      exact ⟨g, fun _ ↦ ⟨hg1, by rwa [hnorm] at hgx⟩⟩
    · exact ⟨0, fun h ↦ absurd h hz⟩
  let pick : E → StrongDual ℝ X := fun z ↦ Classical.choose (hpick z)
  refine ⟨t.image pick, ?_, ?_⟩
  · intro g hg
    rw [Finset.mem_image] at hg
    obtain ⟨z, hz_t, rfl⟩ := hg
    exact ((Classical.choose_spec (hpick z)) (ht_mem z hz_t)).1
  · intro w hwE hw0
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let u : E := (‖w‖⁻¹) • ⟨w, hwE⟩
    have hu_sphere : u ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm]
      change ‖(‖w‖⁻¹) • w‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have hu_cov := ht_cov hu_sphere
    simp only [mem_iUnion, exists_prop] at hu_cov
    obtain ⟨z, hz_t, hz_ball⟩ := hu_cov
    have hz_spec := (Classical.choose_spec (hpick z)) (ht_mem z hz_t)
    let g : StrongDual ℝ X := pick z
    have hg1 : ‖g‖ = 1 := hz_spec.1
    have hgz : g (z : X) = 1 := hz_spec.2
    have hdist : ‖(z : X) - (u : X)‖ < 1 / 2 := by
      simpa [dist_eq_norm, norm_sub_rev] using mem_ball.mp hz_ball
    have hdiff : g ((z : X) - (u : X)) ≤ ‖g‖ * ‖(z : X) - (u : X)‖ :=
      (le_abs_self _).trans (g.le_opNorm _)
    have hgu_ge : (1 / 2 : ℝ) ≤ g (u : X) := by
      rw [map_sub, hgz, hg1, one_mul] at hdiff
      linarith
    have hgu_eq : g (u : X) = ‖w‖⁻¹ * g w := by
      change g (‖w‖⁻¹ • w) = _
      rw [map_smul, smul_eq_mul]
    rw [hgu_eq] at hgu_ge
    refine ⟨g, Finset.mem_image_of_mem pick hz_t, ?_⟩
    have hgw : (1 / 2 : ℝ) * ‖w‖ ≤ g w := by
      calc (1 / 2 : ℝ) * ‖w‖ ≤ (‖w‖⁻¹ * g w) * ‖w‖ :=
            mul_le_mul_of_nonneg_right hgu_ge hw_pos.le
        _ = g w := by field_simp [hw_pos.ne']
    exact hgw.trans (le_abs_self _)

private lemma exists_seq_tendsto_toWeakSpace_of_mem_closure
    {K A : Set X} (hAK : A ⊆ K)
    (hK_comp : IsCompact (closure (toWeakSpace ℝ X '' K)))
    {u : X} (hu : toWeakSpace ℝ X u ∈ closure (toWeakSpace ℝ X '' A)) :
    ∃ a : ℕ → X, (∀ n : ℕ, a n ∈ A) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ X (a n)) atTop (nhds (toWeakSpace ℝ X u)) := by
  classical
  let V_of : Finset X → Submodule ℝ X := fun T ↦ Submodule.span ℝ (insert u (T : Set X))
  have hV_fin : ∀ T : Finset X, FiniteDimensional ℝ (V_of T) := fun T ↦
    FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet T).insert u)
  let F_of : Finset X → Finset (StrongDual ℝ X) := fun T ↦
    Classical.choose (exists_finset_norming_of_finiteDimensional (V_of T))
  have hF_norm : ∀ T g, g ∈ F_of T → ‖g‖ = 1 := fun T ↦
    (Classical.choose_spec (exists_finset_norming_of_finiteDimensional (V_of T))).1
  have hF_est : ∀ T w, w ∈ V_of T → w ≠ 0 → ∃ g ∈ F_of T, (1 / 2 : ℝ) * ‖w‖ ≤ |g w| := fun T ↦
    (Classical.choose_spec (exists_finset_norming_of_finiteDimensional (V_of T))).2
  have hstep : ∀ (n : ℕ) (F : Finset (StrongDual ℝ X)),
      ∃ x ∈ A, ∀ g ∈ F, |g x - g u| < ((n : ℝ) + 1)⁻¹ := by
    intro n F
    let U : Set (WeakSpace ℝ X) :=
      ⋂ g ∈ F, (fun w : WeakSpace ℝ X ↦ (topDualPairing ℝ X).flip w g) ⁻¹'
        ball (g u) (((n : ℝ) + 1)⁻¹)
    have hU_open : IsOpen U := isOpen_biInter_finset fun g _ ↦
      isOpen_ball.preimage (WeakBilin.eval_continuous (topDualPairing ℝ X).flip g)
    have hu_mem : toWeakSpace ℝ X u ∈ U := by
      simp only [U, mem_iInter, mem_preimage, mem_ball, Real.dist_eq]
      intro g _
      change |g u - g u| < _
      rw [sub_self, abs_zero]
      positivity
    obtain ⟨w, hwU, x, hxA, rfl⟩ := mem_closure_iff.mp hu U hU_open hu_mem
    refine ⟨x, hxA, fun g hg ↦ ?_⟩
    simp only [U, mem_iInter, mem_preimage, mem_ball, Real.dist_eq] at hwU
    exact hwU g hg
  let next : ℕ → Finset X × Finset (StrongDual ℝ X) → Finset X × Finset (StrongDual ℝ X) :=
    fun n st ↦
      let F' := st.2 ∪ F_of st.1
      let x := Classical.choose (hstep n F')
      (insert x st.1, F')
  let state : ℕ → Finset X × Finset (StrongDual ℝ X) := Nat.rec (∅, ∅) next
  let a : ℕ → X := fun n ↦ Classical.choose (hstep n ((state n).2 ∪ F_of (state n).1))
  have ha_mem : ∀ n : ℕ, a n ∈ A := fun n ↦
    (Classical.choose_spec (hstep n ((state n).2 ∪ F_of (state n).1))).1
  have ha_close : ∀ n : ℕ, ∀ g ∈ (state (n + 1)).2, |g (a n) - g u| < ((n : ℝ) + 1)⁻¹ :=
    fun n ↦ (Classical.choose_spec (hstep n ((state n).2 ∪ F_of (state n).1))).2
  have hstate1 : ∀ n : ℕ, (state (n + 1)).1 = insert (a n) (state n).1 := fun _ ↦ rfl
  have hstate2 : ∀ n : ℕ, (state (n + 1)).2 = (state n).2 ∪ F_of (state n).1 := fun _ ↦ rfl
  have hF_sub : ∀ {k n : ℕ}, k ≤ n → (state k).2 ⊆ (state n).2 := by
    intro k n hkn
    induction hkn with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (by rw [hstate2]; exact Finset.subset_union_left)
  have ha_in_state : ∀ {i n : ℕ}, i < n → a i ∈ (state n).1 := by
    intro i n hin
    induction n with
    | zero => omega
    | succ m ih =>
        rw [hstate1]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hin with him | rfl
        · exact Finset.mem_insert_of_mem (ih him)
        · exact Finset.mem_insert_self _ _
  have hstate1_sub : ∀ {k n : ℕ}, k ≤ n → (state k).1 ⊆ (state n).1 := by
    intro k n hkn
    induction hkn with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (by rw [hstate1]; exact Finset.subset_insert _ _)
  obtain ⟨v, φ, hφ_mono, hφ_weak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hK_comp (fun n ↦ hAK (ha_mem n))
  let S₀ : Submodule ℝ X := Submodule.span ℝ (insert u (Set.range a))
  let S : Submodule ℝ X := S₀.topologicalClosure
  have hv_S : v ∈ S := by
    have hweak_mem : ∀ m : ℕ, toWeakSpace ℝ X (a (φ m)) ∈ toWeakSpace ℝ X '' (S : Set X) :=
      fun m ↦ ⟨a (φ m), S₀.le_topologicalClosure
        (Submodule.subset_span (mem_insert_of_mem u ⟨φ m, rfl⟩)), rfl⟩
    have hlim_clos : toWeakSpace ℝ X v ∈ closure (toWeakSpace ℝ X '' (S : Set X)) :=
      mem_closure_of_tendsto hφ_weak (Eventually.of_forall hweak_mem)
    rw [← Convex.toWeakSpace_closure ℝ S.convex,
      (Submodule.isClosed_topologicalClosure S₀).closure_eq] at hlim_clos
    obtain ⟨v', hv'S, hv'eq⟩ := hlim_clos
    exact (toWeakSpace ℝ X).injective hv'eq ▸ hv'S
  have hvu_S : v - u ∈ S :=
    S.sub_mem hv_S (S₀.le_topologicalClosure (Submodule.subset_span (mem_insert _ _)))
  have hg_zero : ∀ k : ℕ, ∀ g ∈ F_of (state k).1, g (v - u) = 0 := by
    intro k g hg
    have hg_v : Tendsto (fun m ↦ g (a (φ m))) atTop (nhds (g v)) :=
      tendsto_eval_of_tendsto_toWeakSpace hφ_weak g
    have hg_u : Tendsto (fun m ↦ g (a (φ m))) atTop (nhds (g u)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      rw [eventually_atTop]
      refine ⟨k, fun m hm ↦ ?_⟩
      have hkm : k ≤ φ m := hm.trans (hφ_mono.id_le m)
      have hg_mem : g ∈ (state (φ m + 1)).2 := by
        have hk1 : g ∈ (state (k + 1)).2 := by
          rw [hstate2]
          exact Finset.mem_union_right _ hg
        exact hF_sub (Nat.succ_le_succ hkm) hk1
      have hclose := ha_close (φ m) g hg_mem
      have hm_le : ((m : ℝ) + 1) ≤ ((φ m : ℝ) + 1) := by
        exact_mod_cast Nat.succ_le_succ (hφ_mono.id_le m)
      have hinv_le : ((φ m : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) hm_le
      simpa [Real.norm_eq_abs] using hclose.le.trans hinv_le
    have heq : g v = g u := tendsto_nhds_unique hg_v hg_u
    rw [map_sub, heq, sub_self]
  have hvu_eq : v = u := by
    by_contra hne
    have hnorm_pos : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let ε : ℝ := ‖v - u‖ / 4
    have hε_pos : 0 < ε := by positivity
    have hvu_clos : v - u ∈ closure (Submodule.span ℝ (insert u (Set.range a)) : Set X) := by
      rwa [← Submodule.topologicalClosure_coe]
    obtain ⟨w, hw_span, hw_dist⟩ := Metric.mem_closure_iff.mp hvu_clos ε hε_pos
    have hw_norm_diff : ‖(v - u) - w‖ < ε := by simpa [dist_eq_norm] using hw_dist
    obtain ⟨T, hT_sub, hw_T⟩ := Submodule.mem_span_finite_of_mem_span hw_span
    have hT_bound : ∀ y ∈ T, ∃ k : ℕ, y ∈ insert u ((state k).1 : Set X) := by
      intro y hyT
      rcases hT_sub hyT with rfl | ⟨i, rfl⟩
      · exact ⟨0, mem_insert _ _⟩
      · exact ⟨i + 1, Set.mem_insert_of_mem u (ha_in_state (Nat.lt_succ_self i))⟩
    choose k_of hk_of using hT_bound
    let k : ℕ := Finset.sup T.attach fun p ↦ k_of p.1 p.2
    have hT_sub_V : (T : Set X) ⊆ (V_of (state k).1 : Set X) := by
      intro y hyT
      refine Submodule.subset_span ?_
      rcases hk_of y hyT with rfl | hy_st
      · exact mem_insert _ _
      · refine Set.mem_insert_of_mem u (hstate1_sub ?_ hy_st)
        exact Finset.le_sup (f := fun p : {y // y ∈ T} ↦ k_of p.1 p.2)
          (Finset.mem_attach T ⟨y, hyT⟩)
    have hw_Vk : w ∈ V_of (state k).1 := (Submodule.span_le.mpr hT_sub_V) hw_T
    have hw_le : ‖w‖ ≤ 2 * ε := by
      by_cases hw0 : w = 0
      · simp [hw0, hε_pos.le]
      · obtain ⟨g, hgF, hg_est⟩ := hF_est (state k).1 w hw_Vk hw0
        have hg1 : ‖g‖ = 1 := hF_norm (state k).1 g hgF
        have hgv : g (v - u) = 0 := hg_zero k g hgF
        have hgw : g w = g (w - (v - u)) := by rw [map_sub, hgv, sub_zero]
        have hbound : (1 / 2 : ℝ) * ‖w‖ < ε := by
          calc (1 / 2 : ℝ) * ‖w‖ ≤ |g w| := hg_est
            _ = |g (w - (v - u))| := by rw [hgw]
            _ ≤ ‖g‖ * ‖w - (v - u)‖ := g.le_opNorm _
            _ = ‖(v - u) - w‖ := by rw [hg1, one_mul, norm_sub_rev]
            _ < ε := hw_norm_diff
        linarith
    have hcontra : ‖v - u‖ < 3 * ε := by
      calc ‖v - u‖ = ‖((v - u) - w) + w‖ := congrArg norm (sub_add_cancel (v - u) w).symm
        _ ≤ ‖(v - u) - w‖ + ‖w‖ := norm_add_le _ _
        _ < ε + 2 * ε := add_lt_add_of_lt_of_le hw_norm_diff hw_le
        _ = 3 * ε := by ring
    dsimp only [ε] at hcontra
    linarith
  exact ⟨fun m ↦ a (φ m), fun m ↦ ha_mem (φ m), hvu_eq ▸ hφ_weak⟩

/-- **Proposition 2.1 (`\label{surj}` of Jerome, arXiv:2412.01918)**:
Let $X$ be a reflexive real Banach space and let $L = L_1 + L_2 : X \to X^*$ satisfy:
1. $L_1$ is monotone and continuous;
2. $L_2$ is strongly continuous;
3. $L$ is coercive.

Then $L$ is surjective. (Notice that boundedness of $L$ in `Proposition 2.1` is redundant once
$L_1$ is norm-continuous and $L_2$ is strongly continuous, so this theorem strictly generalizes
`Proposition 2.1` without assuming separability or boundedness of $L$.) -/
theorem surjective_add_monotone_stronglyContinuous
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {L L₁ L₂ : X → StrongDual ℝ X}
    (hL : L = L₁ + L₂)
    (hL₁_mono : IsMonotoneOp L₁)
    (hL₁_cont : Continuous L₁)
    (hL₂_scont : IsStronglyContinuousOp L₂)
    (hL_coer : IsCoerciveOp L) :
    Function.Surjective L := by
  have hL_cont : Continuous L := by
    rw [hL]
    exact hL₁_cont.add hL₂_scont.continuous
  intro f
  obtain ⟨R, hR, hsphere⟩ := (hL_coer.sub_const f).exists_sphere_pos
  -- Galerkin approximations $x_S \in V_S = \mathrm{span}(S)$ with $\|x_S\| \le R$ and
  -- $(L x_S - f)|_{V_S} = 0$ for every finite subset $S \subset X$.
  have hgalerkin : ∀ S : Finset X, ∃ x : X, x ∈ Submodule.span ℝ (S : Set X) ∧
      x ∈ closedBall 0 R ∧ ∀ w ∈ Submodule.span ℝ (S : Set X), (L x - f) w = 0 := by
    intro S
    let V : Submodule ℝ X := Submodule.span ℝ (S : Set X)
    have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet S)
    let ι : V →L[ℝ] X := V.subtypeL
    let A : V → StrongDual ℝ V := fun v ↦ (L (ι v) - f) ∘L ι
    have hA_cont : Continuous A :=
      ((hL_cont.comp ι.continuous).sub continuous_const).clm_comp continuous_const
    have hA_bdry : ∀ v : V, ‖v‖ = R → 0 < A v v := by
      intro v hv
      have hιv : ‖(v : X)‖ = R := by simpa [ι] using hv
      exact hsphere (v : X) hιv
    obtain ⟨u_S, hu_ball, hu_zero⟩ := finiteDim_galerkin_zero hR hA_cont hA_bdry
    refine ⟨(u_S : X), u_S.2, ?_, fun w hw ↦ ?_⟩
    · simpa [dist_zero_right] using hu_ball
    · have h0 := DFunLike.congr_fun hu_zero ⟨w, hw⟩
      simpa [A, ι] using h0
  choose x hxV hx_ball hx_eq using hgalerkin
  -- Weak compactness of $\overline{B}(0, R)$ and finite intersection property for the Minty sets.
  let K : Set (WeakSpace ℝ X) := toWeakSpace ℝ X '' closedBall (0 : X) R
  have hK_comp : IsCompact K := TauCeti.isCompact_toWeakSpace_closedBall hrefl (0 : X) R
  have hw_comp : IsCompact (closure K) := by rwa [hK_comp.isClosed.closure_eq]
  let M : X → Set X := fun y ↦ { z ∈ closedBall (0 : X) R | 0 ≤ (L₁ y + L₂ z - f) (y - z) }
  let C : X → Set (WeakSpace ℝ X) := fun y ↦ closure (toWeakSpace ℝ X '' M y)
  have hfip : ∀ U : Finset X, (K ∩ ⋂ y ∈ U, C y).Nonempty := by
    intro U
    refine ⟨toWeakSpace ℝ X (x U), ⟨x U, hx_ball U, rfl⟩, ?_⟩
    simp only [mem_iInter]
    intro y hyU
    refine subset_closure ⟨x U, ⟨hx_ball U, ?_⟩, rfl⟩
    have hyV : y ∈ Submodule.span ℝ (U : Set X) := Submodule.subset_span hyU
    have hdiffV : y - x U ∈ Submodule.span ℝ (U : Set X) :=
      (Submodule.span ℝ (U : Set X)).sub_mem hyV (hxV U)
    have hgal := hx_eq U (y - x U) hdiffV
    have hmono := hL₁_mono y (x U)
    have hL₁_eq : L₁ (x U) = L (x U) - L₂ (x U) := by rw [hL, Pi.add_apply, add_sub_cancel_right]
    have hident :
        (L₁ y + L₂ (x U) - f) (y - x U) =
          (L₁ y - L₁ (x U)) (y - x U) + (L (x U) - f) (y - x U) := by
      rw [hL₁_eq]
      simp only [add_apply, sub_apply]
      ring
    rw [hident, hgal, add_zero]
    exact hmono
  obtain ⟨w, hwK, hwC⟩ := hK_comp.inter_iInter_nonempty C (fun _ ↦ isClosed_closure) hfip
  obtain ⟨u, _, rfl⟩ := hwK
  -- Extract a weakly convergent sequence in $M(y)$ for each $y \in X$ via Whitley's lemma.
  have hminty_all : ∀ y : X, 0 ≤ (L₁ y + L₂ u - f) (y - u) := by
    intro y
    have hu_clos : toWeakSpace ℝ X u ∈ closure (toWeakSpace ℝ X '' M y) :=
      mem_iInter.mp hwC y
    have hM_sub : M y ⊆ closedBall (0 : X) R := fun _ hz ↦ hz.1
    obtain ⟨xSeq, hxSeq_M, hweak⟩ :=
      exists_seq_tendsto_toWeakSpace_of_mem_closure hM_sub hw_comp hu_clos
    have hL₂_lim : Tendsto (fun m ↦ L₂ (xSeq m)) atTop (nhds (L₂ u)) :=
      hL₂_scont xSeq u hweak
    have hweak_diff :
        Tendsto (fun m ↦ toWeakSpace ℝ X (y - xSeq m)) atTop (nhds (toWeakSpace ℝ X (y - u))) := by
      have hsub : ∀ m, toWeakSpace ℝ X (y - xSeq m) =
          toWeakSpace ℝ X y - toWeakSpace ℝ X (xSeq m) := fun m ↦ map_sub _ _ _
      simp_rw [hsub, map_sub]
      exact tendsto_const_nhds.sub hweak
    have hbdd_diff : ∀ m : ℕ, ‖y - xSeq m‖ ≤ ‖y‖ + R := by
      intro m
      have hxm : ‖xSeq m‖ ≤ R := by simpa [dist_zero_right] using (hxSeq_M m).1
      exact (norm_sub_le y (xSeq m)).trans (add_le_add_right hxm _)
    have hlim_pair :
        Tendsto (fun m ↦ (L₁ y + L₂ (xSeq m) - f) (y - xSeq m)) atTop
          (nhds ((L₁ y + L₂ u - f) (y - u))) := by
      refine tendsto_dual_apply_of_norm_and_weak ?_ hbdd_diff hweak_diff
      exact (tendsto_const_nhds.add hL₂_lim).sub tendsto_const_nhds
    exact ge_of_tendsto' hlim_pair fun m ↦ (hxSeq_M m).2
  -- Minty's trick: test at $y = u + t w$ for $t = (n + 1)^{-1} \to 0^+$ to obtain $L(u) = f$.
  refine ⟨u, ContinuousLinearMap.ext fun w ↦ ?_⟩
  have hnonneg : ∀ v : X, 0 ≤ (L u - f) v := by
    intro v
    let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ inv_pos.mpr (by positivity)
    have ht_lim : Tendsto t atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hseq_nonneg : ∀ n : ℕ, 0 ≤ (L₁ (u + t n • v) + L₂ u - f) v := by
      intro n
      have h0 := hminty_all (u + t n • v)
      have hdiff : (u + t n • v) - u = t n • v := add_sub_cancel_left u (t n • v)
      rw [hdiff, map_smul, smul_eq_mul] at h0
      exact nonneg_of_mul_nonneg_right h0 (ht_pos n)
    have harg_lim : Tendsto (fun n ↦ u + t n • v) atTop (nhds u) := by
      simpa using tendsto_const_nhds.add (ht_lim.smul_const v)
    have hL₁_arg_lim : Tendsto (fun n ↦ L₁ (u + t n • v)) atTop (nhds (L₁ u)) :=
      (hL₁_cont.tendsto u).comp harg_lim
    have hpair_lim :
        Tendsto (fun n ↦ (L₁ (u + t n • v) + L₂ u - f) v) atTop (nhds ((L u - f) v)) := by
      have heval : Continuous (fun ψ : StrongDual ℝ X ↦ ψ v) :=
        (ContinuousLinearMap.apply ℝ ℝ v).continuous
      have hLu : L₁ u + L₂ u - f = L u - f := by rw [hL, Pi.add_apply]
      rw [← hLu]
      exact (heval.tendsto _).comp ((hL₁_arg_lim.add tendsto_const_nhds).sub tendsto_const_nhds)
    exact ge_of_tendsto' hpair_lim hseq_nonneg
  have h1 : 0 ≤ (L u - f) w := hnonneg w
  have h2 : 0 ≤ (L u - f) (-w) := hnonneg (-w)
  rw [map_neg] at h2
  simp only [sub_apply] at h1 h2 ⊢
  linarith

end Surjectivity

end Papers.arxiv_2412_01918
