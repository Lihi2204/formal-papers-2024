module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilson C. Bernardes, Blas M. Caraballo,
   Udayan B. Darji, Vinícius V. Fávaro, Alfred Peris, "Generalized hyperbolicity, stability and
   expansivity for operators on locally convex spaces", arXiv:2403.02843 (arXiv:2403.02843v2),
   https://arxiv.org/abs/2403.02843, DOI: https://doi.org/10.1016/j.jfa.2024.110696. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Expansivity.Product
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Generalized Hyperbolicity, Sequential Completeness, and TVS Shadowing

This module formalizes binary topological direct sums, generalized hyperbolicity and hyperbolicity
on locally convex and normed spaces, sequential completeness (`IsSeqComplete`), and topological
vector space shadowing definitions (`IsTVSChain`, `IsTVSCycle`, finite, positive, two-sided, and
periodic shadowing) under standard Lean axioms, following Nilson C. Bernardes, Blas M. Caraballo,
Udayan B. Darji, Vinícius V. Fávaro, and Alfred Peris (`arXiv:2403.02843v2`).

Shadowing theorems and complete-seminorm characterizations live in
`Papers.arxiv_2403_02843.GeneralizedHyperbolicShadowing`, while permanence properties and
concrete witnesses live in `Papers.arxiv_2403_02843.GeneralizedHyperbolicPermanence`.

## Main declarations

- **Binary topological direct sums**: `Papers.arxiv_2403_02843.twoSubmodules`,
  `Papers.arxiv_2403_02843.IsTopDirectSum2`, `Papers.arxiv_2403_02843.IsTopDirectSum2.projM`,
  `Papers.arxiv_2403_02843.IsTopDirectSum2.projN`,
  `Papers.arxiv_2403_02843.IsTopDirectSum2.pM`, `Papers.arxiv_2403_02843.IsTopDirectSum2.pN`,
  `Papers.arxiv_2403_02843.IsTopDirectSum2.of_projections`.
- **Generalized hyperbolicity and hyperbolicity**:
  `Papers.arxiv_2403_02843.backwardRightInverse`,
  `Papers.arxiv_2403_02843.IsGenHyperbolicSplittingWith`,
  `Papers.arxiv_2403_02843.IsGenHyperbolicWith`,
  `Papers.arxiv_2403_02843.IsHyperbolicSplittingWith`,
  `Papers.arxiv_2403_02843.IsHyperbolicWith`,
  `Papers.arxiv_2403_02843.HasTrivialHyperbolicSplittingWith`,
  `Papers.arxiv_2403_02843.IsGenHyperbolicSplitting`,
  `Papers.arxiv_2403_02843.IsGenHyperbolic`,
  `Papers.arxiv_2403_02843.IsHyperbolicSplitting`,
  `Papers.arxiv_2403_02843.IsHyperbolic`,
  `Papers.arxiv_2403_02843.HasTrivialHyperbolicSplitting`, seminorm-family independence,
  continuous-linear-automorphism characterizations, and normed-space specializations.
- **Sequential completeness and TVS shadowing**:
  `Papers.arxiv_2403_02843.IsSeqComplete`, `Papers.arxiv_2403_02843.IsTVSChain`,
  `Papers.arxiv_2403_02843.IsTVSCycle`, `Papers.arxiv_2403_02843.HasFiniteShadowingTVS`,
  `Papers.arxiv_2403_02843.HasPositiveShadowingTVS`,
  `Papers.arxiv_2403_02843.HasShadowingTVS`,
  `Papers.arxiv_2403_02843.HasPeriodicShadowingTVS`,
  `Papers.arxiv_2403_02843.HasStrictPeriodicShadowingTVS`, and cycle characterizations.

## Source correspondence

Corresponds to `Manuscript.tex` (Section 2, lines 277–385):

- Binary topological direct sum `X = M ⊕ N` (`\label{oplus}`, lines 285–290, 319–321):
  `twoSubmodules`, `IsTopDirectSum2`, `IsTopDirectSum2.projM`, `IsTopDirectSum2.projN`,
  `IsTopDirectSum2.pM`, `IsTopDirectSum2.pN`, `IsTopDirectSum2.of_projections`.
- Definition 1 (`\label{gh-def}`, lines 316–347): `IsGenHyperbolicSplittingWith`,
  `IsGenHyperbolicWith`, `IsGenHyperbolicSplitting`, `IsGenHyperbolic`, `IsHyperbolicSplitting`,
  `IsHyperbolic`, `HasTrivialHyperbolicSplitting`, seminorm-family independence, and `GL(X)`
  characterizations.
- Sequential completeness and shadowing definitions (lines 360–385): `IsSeqComplete`, `IsTVSChain`,
  `IsTVSCycle`, `HasFiniteShadowingTVS`, `HasPositiveShadowingTVS`, `HasShadowingTVS`,
  `HasPeriodicShadowingTVS`, `HasStrictPeriodicShadowingTVS`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology Uniformity

namespace Papers.arxiv_2403_02843

section SharedHelpers

private lemma clm_mul_apply {𝕜 M : Type*} [Semiring 𝕜] [AddCommMonoid M] [Module 𝕜 M]
    [TopologicalSpace M] (U V : M →L[𝕜] M) (x : M) : (U * V) x = U (V x) := rfl

private lemma one_apply_eq_self {𝕜 M : Type*} [Semiring 𝕜] [AddCommMonoid M] [Module 𝕜 M]
    [TopologicalSpace M] (x : M) : (1 : M →L[𝕜] M) x = x := rfl

private lemma cle_one_apply {𝕜 M : Type*} [Semiring 𝕜] [AddCommMonoid M] [Module 𝕜 M]
    [TopologicalSpace M] (x : M) : (1 : M ≃L[𝕜] M) x = x := rfl

private lemma cle_mul_apply {𝕜 M : Type*} [Semiring 𝕜] [AddCommMonoid M] [Module 𝕜 M]
    [TopologicalSpace M] (U V : M ≃L[𝕜] M) (x : M) : (U * V) x = U (V x) := rfl

private lemma seminorm_sum_le {𝕜 X κ : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (q : Seminorm 𝕜 X) (s : Finset κ) (f : κ → X) :
    q (∑ i ∈ s, f i) ≤ ∑ i ∈ s, q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (map_add_le_add q _ _) (add_le_add_right ih _)

private lemma mem_seminorm_ball_zero_iff {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (q : Seminorm 𝕜 X) {r : ℝ} {x : X} :
    x ∈ q.ball 0 r ↔ q x < r := by
  simp

private lemma periodic_iterate_add_mul_mod {α : Type*} {f : ℕ → α} {p : ℕ}
    (hf : Function.Periodic f p) (n : ℕ) : f n = f (n % p) := by
  conv_lhs => rw [← Nat.div_add_mod n p, add_comm, mul_comm]
  exact (hf.nat_mul (n / p)) (n % p)

end SharedHelpers

section BinaryTopologicalDirectSum

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]

/-- Pair of submodules `M, N : Submodule 𝕜 X` packaged as a `Fin 2`-indexed family `![M, N]`. -/
def twoSubmodules (M N : Submodule 𝕜 X) : Fin 2 → Submodule 𝕜 X := ![M, N]

/-- Definitional equality for `twoSubmodules`. -/
lemma twoSubmodules_def (M N : Submodule 𝕜 X) : twoSubmodules M N = ![M, N] := rfl

/-- Evaluation of `twoSubmodules M N` at `0 : Fin 2`. -/
@[simp, grind =]
lemma twoSubmodules_zero (M N : Submodule 𝕜 X) : twoSubmodules M N 0 = M := rfl

/-- Evaluation of `twoSubmodules M N` at `1 : Fin 2`. -/
@[simp, grind =]
lemma twoSubmodules_one (M N : Submodule 𝕜 X) : twoSubmodules M N 1 = N := rfl

variable [TopologicalSpace X]

/-- Binary topological direct sum predicate `X = M ⊕ N`, defined as
`Dynamics.IsTopologicalDirectSum (twoSubmodules M N)`. -/
def IsTopDirectSum2 (M N : Submodule 𝕜 X) : Prop :=
  Dynamics.IsTopologicalDirectSum (twoSubmodules M N)

/-- Propositional equality unfolding `IsTopDirectSum2`. -/
lemma isTopDirectSum2_def (M N : Submodule 𝕜 X) :
    IsTopDirectSum2 M N = Dynamics.IsTopologicalDirectSum (twoSubmodules M N) := rfl

/-- Equivalence characterizing `IsTopDirectSum2 M N` via `Dynamics.IsTopologicalDirectSum`. -/
@[simp, grind =]
lemma isTopDirectSum2_iff {M N : Submodule 𝕜 X} :
    IsTopDirectSum2 M N ↔
      ∃ e : (∀ i : Fin 2, twoSubmodules M N i) ≃L[𝕜] X,
        ∀ y : ∀ i : Fin 2, twoSubmodules M N i, e y = (y 0 : X) + (y 1 : X) := by
  rw [isTopDirectSum2_def, Dynamics.isTopologicalDirectSum_iff]
  simp only [Fin.sum_univ_two]

/-- Continuous linear projection `X →L[𝕜] M` onto the first summand of `X = M ⊕ N`. -/
noncomputable def IsTopDirectSum2.projM {M N : Submodule 𝕜 X} (h : IsTopDirectSum2 M N) :
    X →L[𝕜] M :=
  (ContinuousLinearMap.proj (R := 𝕜) (φ := fun i : Fin 2 ↦ twoSubmodules M N i) 0).comp
    h.equiv.symm.toContinuousLinearMap

/-- Continuous linear projection `X →L[𝕜] N` onto the second summand of `X = M ⊕ N`. -/
noncomputable def IsTopDirectSum2.projN {M N : Submodule 𝕜 X} (h : IsTopDirectSum2 M N) :
    X →L[𝕜] N :=
  (ContinuousLinearMap.proj (R := 𝕜) (φ := fun i : Fin 2 ↦ twoSubmodules M N i) 1).comp
    h.equiv.symm.toContinuousLinearMap

/-- Ambient continuous linear idempotent `X →L[𝕜] X` with range `M` and kernel `N`. -/
noncomputable def IsTopDirectSum2.pM {M N : Submodule 𝕜 X} (h : IsTopDirectSum2 M N) :
    X →L[𝕜] X :=
  M.subtypeL.comp h.projM

/-- Ambient continuous linear idempotent `X →L[𝕜] X` with range `N` and kernel `M`. -/
noncomputable def IsTopDirectSum2.pN {M N : Submodule 𝕜 X} (h : IsTopDirectSum2 M N) :
    X →L[𝕜] X :=
  N.subtypeL.comp h.projN

/-- Coercing `h.projM x` to `X` agrees with `h.pM x`. -/
lemma IsTopDirectSum2.coe_projM {M N : Submodule 𝕜 X} (h : IsTopDirectSum2 M N) (x : X) :
    (h.projM x : X) = h.pM x := rfl

/-- Coercing `h.projN x` to `X` agrees with `h.pN x`. -/
lemma IsTopDirectSum2.coe_projN {M N : Submodule 𝕜 X} (h : IsTopDirectSum2 M N) (x : X) :
    (h.projN x : X) = h.pN x := rfl

/-- Every `x : X` decomposes as `h.pM x + h.pN x`. -/
@[simp, grind =]
lemma IsTopDirectSum2.pM_add_pN {M N : Submodule 𝕜 X} (h : IsTopDirectSum2 M N) (x : X) :
    h.pM x + h.pN x = x := by
  have hsum := h.sum_equiv_symm x
  rw [Fin.sum_univ_two] at hsum
  exact hsum

/-- Sum of the coerced projections `(h.projM x : X) + (h.projN x : X)` equals `x`. -/
lemma IsTopDirectSum2.coe_projM_add_coe_projN {M N : Submodule 𝕜 X} (h : IsTopDirectSum2 M N)
    (x : X) : (h.projM x : X) + (h.projN x : X) = x := h.pM_add_pN x

/-- Image of `x` under `h.pM` belongs to `M`. -/
@[simp]
lemma IsTopDirectSum2.pM_mem {M N : Submodule 𝕜 X} (h : IsTopDirectSum2 M N) (x : X) :
    h.pM x ∈ M := (h.projM x).2

/-- Image of `x` under `h.pN` belongs to `N`. -/
@[simp]
lemma IsTopDirectSum2.pN_mem {M N : Submodule 𝕜 X} (h : IsTopDirectSum2 M N) (x : X) :
    h.pN x ∈ N := (h.projN x).2

/-- On `y : M`, `h.projM (y : X)` recovers `y`. -/
@[simp, grind =]
lemma IsTopDirectSum2.projM_coe_mem {M N : Submodule 𝕜 X} (h : IsTopDirectSum2 M N) (y : M) :
    h.projM (y : X) = y := h.equiv_symm_coe_self 0 y

/-- On `y : M`, `h.projN (y : X)` vanishes. -/
@[simp, grind =]
lemma IsTopDirectSum2.projN_coe_of_mem_left {M N : Submodule 𝕜 X} (h : IsTopDirectSum2 M N)
    (y : M) : h.projN (y : X) = 0 :=
  h.equiv_symm_coe_of_ne (by decide : (1 : Fin 2) ≠ 0) y

/-- On `z : N`, `h.projM (z : X)` vanishes. -/
@[simp, grind =]
lemma IsTopDirectSum2.projM_coe_of_mem_right {M N : Submodule 𝕜 X} (h : IsTopDirectSum2 M N)
    (z : N) : h.projM (z : X) = 0 :=
  h.equiv_symm_coe_of_ne (by decide : (0 : Fin 2) ≠ 1) z

/-- On `z : N`, `h.projN (z : X)` recovers `z`. -/
@[simp, grind =]
lemma IsTopDirectSum2.projN_coe_mem {M N : Submodule 𝕜 X} (h : IsTopDirectSum2 M N) (z : N) :
    h.projN (z : X) = z := h.equiv_symm_coe_self 1 z

/-- Ambient projection `h.pM` fixes every element of `M`. -/
lemma IsTopDirectSum2.pM_eq_self_of_mem {M N : Submodule 𝕜 X} (h : IsTopDirectSum2 M N)
    {y : X} (hy : y ∈ M) : h.pM y = y :=
  congrArg Subtype.val (h.projM_coe_mem ⟨y, hy⟩)

/-- Ambient projection `h.pN` annihilates every element of `M`. -/
lemma IsTopDirectSum2.pN_eq_zero_of_mem {M N : Submodule 𝕜 X} (h : IsTopDirectSum2 M N)
    {y : X} (hy : y ∈ M) : h.pN y = 0 :=
  congrArg Subtype.val (h.projN_coe_of_mem_left ⟨y, hy⟩)

/-- Ambient projection `h.pM` annihilates every element of `N`. -/
lemma IsTopDirectSum2.pM_eq_zero_of_mem {M N : Submodule 𝕜 X} (h : IsTopDirectSum2 M N)
    {z : X} (hz : z ∈ N) : h.pM z = 0 :=
  congrArg Subtype.val (h.projM_coe_of_mem_right ⟨z, hz⟩)

/-- Ambient projection `h.pN` fixes every element of `N`. -/
lemma IsTopDirectSum2.pN_eq_self_of_mem {M N : Submodule 𝕜 X} (h : IsTopDirectSum2 M N)
    {z : X} (hz : z ∈ N) : h.pN z = z :=
  congrArg Subtype.val (h.projN_coe_mem ⟨z, hz⟩)

/-- Uniqueness of decomposition in a binary topological direct sum `X = M ⊕ N`. -/
lemma IsTopDirectSum2.unique_decomposition {M N : Submodule 𝕜 X} (h : IsTopDirectSum2 M N)
    {y y' : X} (hy : y ∈ M) (hy' : y' ∈ M) {z z' : X} (hz : z ∈ N) (hz' : z' ∈ N)
    (heq : y + z = y' + z') : y = y' ∧ z = z' := by
  have h1 : h.pM (y + z) = h.pM (y' + z') := congrArg h.pM heq
  have h2 : h.pN (y + z) = h.pN (y' + z') := congrArg h.pN heq
  rw [map_add, map_add, h.pM_eq_self_of_mem hy, h.pM_eq_zero_of_mem hz,
    h.pM_eq_self_of_mem hy', h.pM_eq_zero_of_mem hz', add_zero, add_zero] at h1
  rw [map_add, map_add, h.pN_eq_zero_of_mem hy, h.pN_eq_self_of_mem hz,
    h.pN_eq_zero_of_mem hy', h.pN_eq_self_of_mem hz', zero_add, zero_add] at h2
  exact ⟨h1, h2⟩

/-- Constructor building `IsTopDirectSum2 M N` from complementary continuous linear projections
`projM : X →L[𝕜] M` and `projN : X →L[𝕜] N` on a topological module with continuous addition. -/
lemma IsTopDirectSum2.of_projections [ContinuousAdd X] {M N : Submodule 𝕜 X}
    (projM : X →L[𝕜] M) (projN : X →L[𝕜] N)
    (hsum : ∀ x : X, (projM x : X) + (projN x : X) = x)
    (hM_self : ∀ y : M, projM (y : X) = y)
    (hN_self : ∀ z : N, projN (z : X) = z)
    (hN_left : ∀ y : M, projN (y : X) = 0)
    (hM_right : ∀ z : N, projM (z : X) = 0) :
    IsTopDirectSum2 M N := by
  rw [isTopDirectSum2_iff]
  let e : (∀ i : Fin 2, twoSubmodules M N i) ≃L[𝕜] X :=
    { toFun := fun y ↦ (y 0 : X) + (y 1 : X)
      invFun := fun x i ↦ match i with
        | ⟨0, _⟩ => projM x
        | ⟨1, _⟩ => projN x
      left_inv := fun y ↦ funext fun i ↦ by
        let y0 : M := y 0
        let y1 : N := y 1
        fin_cases i
        · change projM ((y0 : X) + (y1 : X)) = y0
          rw [map_add, hM_self y0, hM_right y1, add_zero]
        · change projN ((y0 : X) + (y1 : X)) = y1
          rw [map_add, hN_left y0, hN_self y1, zero_add]
      right_inv := fun x ↦ hsum x
      map_add' := fun y₁ y₂ ↦ by
        change ((y₁ 0 : X) + (y₂ 0 : X)) + ((y₁ 1 : X) + (y₂ 1 : X)) =
          ((y₁ 0 : X) + (y₁ 1 : X)) + ((y₂ 0 : X) + (y₂ 1 : X))
        ac_rfl
      map_smul' := fun c y ↦ by
        change c • (y 0 : X) + c • (y 1 : X) = c • ((y 0 : X) + (y 1 : X))
        rw [smul_add]
      continuous_toFun :=
        (continuous_subtype_val.comp (continuous_apply 0)).add
          (continuous_subtype_val.comp (continuous_apply 1))
      continuous_invFun := continuous_pi fun i ↦ by
        fin_cases i
        · exact projM.continuous
        · exact projN.continuous }
  exact ⟨e, fun _ ↦ rfl⟩

/-- Symmetry of binary topological direct sums `X = M ⊕ N` when addition on `X` is continuous. -/
lemma IsTopDirectSum2.symm [ContinuousAdd X] {M N : Submodule 𝕜 X} (h : IsTopDirectSum2 M N) :
    IsTopDirectSum2 N M :=
  of_projections h.projN h.projM
    (fun x ↦ by rw [add_comm]; exact h.coe_projM_add_coe_projN x)
    h.projN_coe_mem h.projM_coe_mem h.projM_coe_of_mem_right h.projN_coe_of_mem_left

end BinaryTopologicalDirectSum

section GeneralizedHyperbolicityDefs

variable {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- Continuous linear backward right-inverse `S = (T|_N)⁻¹|_N : N →L[𝕜] N` associated to a
submodule `N` satisfying `N ≤ N.map T.toLinearMap` and a topological linear isomorphism
`e : N ≃L[𝕜] N.map T.toLinearMap` agreeing with `T` on `N`. -/
def backwardRightInverse {T : X →L[𝕜] X} {N : Submodule 𝕜 X}
    (hN : N ≤ N.map T.toLinearMap) (e : N ≃L[𝕜] N.map T.toLinearMap) : N →L[𝕜] N :=
  e.symm.toContinuousLinearMap.comp ⟨Submodule.inclusion hN, continuous_inclusion hN⟩

/-- Definitional equality for `backwardRightInverse`. -/
lemma backwardRightInverse_def {T : X →L[𝕜] X} {N : Submodule 𝕜 X}
    (hN : N ≤ N.map T.toLinearMap) (e : N ≃L[𝕜] N.map T.toLinearMap) :
    backwardRightInverse hN e =
      e.symm.toContinuousLinearMap.comp ⟨Submodule.inclusion hN, continuous_inclusion hN⟩ := rfl

/-- Applying `T` after `backwardRightInverse hN e` recovers any `z : N`. -/
@[simp, grind =]
lemma apply_backwardRightInverse {T : X →L[𝕜] X} {N : Submodule 𝕜 X}
    (hN : N ≤ N.map T.toLinearMap) (e : N ≃L[𝕜] N.map T.toLinearMap)
    (he : ∀ z : N, (e z : X) = T (z : X)) (z : N) :
    T (backwardRightInverse hN e z : X) = (z : X) := by
  have h1 : e (backwardRightInverse hN e z) = ⟨(z : X), hN z.2⟩ :=
    e.apply_symm_apply ⟨(z : X), hN z.2⟩
  have h2 : (e (backwardRightInverse hN e z) : X) = (z : X) := congrArg Subtype.val h1
  rwa [he] at h2

/-- Left-inverse property of `backwardRightInverse hN e` on elements `z : N` with `T z ∈ N`. -/
@[simp, grind =]
lemma backwardRightInverse_apply_of_mem {T : X →L[𝕜] X} {N : Submodule 𝕜 X}
    (hN : N ≤ N.map T.toLinearMap) (e : N ≃L[𝕜] N.map T.toLinearMap)
    (he : ∀ z : N, (e z : X) = T (z : X)) (z : N) (hTz : T (z : X) ∈ N) :
    backwardRightInverse hN e ⟨T (z : X), hTz⟩ = z := by
  have heq : (⟨T (z : X), hN hTz⟩ : N.map T.toLinearMap) = e z := Subtype.ext (he z).symm
  change e.symm ⟨T (z : X), hN hTz⟩ = z
  rw [heq, e.symm_apply_apply]

/-- Iterated cancellation `(T ^ m) ((S ^ k) z) = (S ^ (k - m)) z` whenever `m ≤ k`. -/
lemma pow_apply_backwardRightInverse_pow_of_le {T : X →L[𝕜] X} {N : Submodule 𝕜 X}
    (hN : N ≤ N.map T.toLinearMap) (e : N ≃L[𝕜] N.map T.toLinearMap)
    (he : ∀ z : N, (e z : X) = T (z : X)) {m k : ℕ} (hmk : m ≤ k) (z : N) :
    (T ^ m) (((backwardRightInverse hN e ^ k) z : N) : X) =
      (((backwardRightInverse hN e ^ (k - m)) z : N) : X) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    obtain ⟨r, rfl⟩ : ∃ r, k = r + (m + 1) := ⟨k - (m + 1), (Nat.sub_add_cancel hmk).symm⟩
    have hm_le : m ≤ r + (m + 1) := by omega
    calc (T ^ (m + 1)) (((backwardRightInverse hN e ^ (r + (m + 1))) z : N) : X)
        = T ((T ^ m) (((backwardRightInverse hN e ^ (r + (m + 1))) z : N) : X)) := by
            rw [pow_succ', clm_mul_apply]
      _ = T (((backwardRightInverse hN e ^ (r + 1)) z : N) : X) := by
            rw [ih hm_le]
            have hsub : r + (m + 1) - m = r + 1 := by omega
            rw [hsub]
      _ = (((backwardRightInverse hN e ^ r) z : N) : X) := by
            rw [pow_succ', clm_mul_apply, apply_backwardRightInverse hN e he]
      _ = (((backwardRightInverse hN e ^ (r + (m + 1) - (m + 1))) z : N) : X) := by
            rw [Nat.add_sub_cancel]

/-- Generalized hyperbolic splitting `X = M ⊕ N` for `T : X →L[𝕜] X` with respect to a seminorm
family `p : SeminormFamily 𝕜 X ι`. -/
def IsGenHyperbolicSplittingWith (p : SeminormFamily 𝕜 X ι) (T : X →L[𝕜] X)
    (M N : Submodule 𝕜 X) : Prop :=
  IsTopDirectSum2 M N ∧
    (∀ y ∈ M, T y ∈ M) ∧
    ∃ (hN : N ≤ N.map T.toLinearMap) (e : N ≃L[𝕜] N.map T.toLinearMap),
      (∀ z : N, (e z : X) = T (z : X)) ∧
      ∀ α : ι, ∃ β : ι, ∃ c > 0, ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
        (∀ y : M, p α ((T ^ n) (y : X)) ≤ c * t ^ n * p β (y : X)) ∧
        (∀ z : N, p α (((backwardRightInverse hN e ^ n) z : N) : X) ≤ c * t ^ n * p β (z : X))

/-- Propositional equality unfolding `IsGenHyperbolicSplittingWith`. -/
lemma isGenHyperbolicSplittingWith_def (p : SeminormFamily 𝕜 X ι) (T : X →L[𝕜] X)
    (M N : Submodule 𝕜 X) :
    IsGenHyperbolicSplittingWith p T M N =
      (IsTopDirectSum2 M N ∧ (∀ y ∈ M, T y ∈ M) ∧
        ∃ (hN : N ≤ N.map T.toLinearMap) (e : N ≃L[𝕜] N.map T.toLinearMap),
          (∀ z : N, (e z : X) = T (z : X)) ∧
          ∀ α : ι, ∃ β : ι, ∃ c > 0, ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
            (∀ y : M, p α ((T ^ n) (y : X)) ≤ c * t ^ n * p β (y : X)) ∧
            (∀ z : N,
              p α (((backwardRightInverse hN e ^ n) z : N) : X) ≤ c * t ^ n * p β (z : X))) := rfl

/-- Equivalence characterizing `IsGenHyperbolicSplittingWith`. -/
@[simp, grind =]
lemma isGenHyperbolicSplittingWith_iff {p : SeminormFamily 𝕜 X ι} {T : X →L[𝕜] X}
    {M N : Submodule 𝕜 X} :
    IsGenHyperbolicSplittingWith p T M N ↔
      IsTopDirectSum2 M N ∧ (∀ y ∈ M, T y ∈ M) ∧
        ∃ (hN : N ≤ N.map T.toLinearMap) (e : N ≃L[𝕜] N.map T.toLinearMap),
          (∀ z : N, (e z : X) = T (z : X)) ∧
          ∀ α : ι, ∃ β : ι, ∃ c > 0, ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
            (∀ y : M, p α ((T ^ n) (y : X)) ≤ c * t ^ n * p β (y : X)) ∧
            (∀ z : N,
              p α (((backwardRightInverse hN e ^ n) z : N) : X) ≤ c * t ^ n * p β (z : X)) :=
  Iff.rfl

/-- Generalized hyperbolicity of `T : X →L[𝕜] X` with respect to `p : SeminormFamily 𝕜 X ι`. -/
def IsGenHyperbolicWith (p : SeminormFamily 𝕜 X ι) (T : X →L[𝕜] X) : Prop :=
  ∃ M N : Submodule 𝕜 X, IsGenHyperbolicSplittingWith p T M N

/-- Propositional equality unfolding `IsGenHyperbolicWith`. -/
lemma isGenHyperbolicWith_def (p : SeminormFamily 𝕜 X ι) (T : X →L[𝕜] X) :
    IsGenHyperbolicWith p T = ∃ M N : Submodule 𝕜 X, IsGenHyperbolicSplittingWith p T M N := rfl

/-- Equivalence characterizing `IsGenHyperbolicWith`. -/
@[simp, grind =]
lemma isGenHyperbolicWith_iff {p : SeminormFamily 𝕜 X ι} {T : X →L[𝕜] X} :
    IsGenHyperbolicWith p T ↔ ∃ M N : Submodule 𝕜 X, IsGenHyperbolicSplittingWith p T M N :=
  Iff.rfl

/-- Hyperbolic splitting `X = M ⊕ N` with respect to `p : SeminormFamily 𝕜 X ι`. -/
def IsHyperbolicSplittingWith (p : SeminormFamily 𝕜 X ι) (T : X →L[𝕜] X)
    (M N : Submodule 𝕜 X) : Prop :=
  IsGenHyperbolicSplittingWith p T M N ∧ ∀ z ∈ N, T z ∈ N

/-- Propositional equality unfolding `IsHyperbolicSplittingWith`. -/
lemma isHyperbolicSplittingWith_def (p : SeminormFamily 𝕜 X ι) (T : X →L[𝕜] X)
    (M N : Submodule 𝕜 X) :
    IsHyperbolicSplittingWith p T M N =
      (IsGenHyperbolicSplittingWith p T M N ∧ ∀ z ∈ N, T z ∈ N) := rfl

/-- Equivalence characterizing `IsHyperbolicSplittingWith`. -/
@[simp, grind =]
lemma isHyperbolicSplittingWith_iff {p : SeminormFamily 𝕜 X ι} {T : X →L[𝕜] X}
    {M N : Submodule 𝕜 X} :
    IsHyperbolicSplittingWith p T M N ↔
      IsGenHyperbolicSplittingWith p T M N ∧ ∀ z ∈ N, T z ∈ N := Iff.rfl

/-- Hyperbolicity of `T : X →L[𝕜] X` with respect to `p : SeminormFamily 𝕜 X ι`. -/
def IsHyperbolicWith (p : SeminormFamily 𝕜 X ι) (T : X →L[𝕜] X) : Prop :=
  ∃ M N : Submodule 𝕜 X, IsHyperbolicSplittingWith p T M N

/-- Propositional equality unfolding `IsHyperbolicWith`. -/
lemma isHyperbolicWith_def (p : SeminormFamily 𝕜 X ι) (T : X →L[𝕜] X) :
    IsHyperbolicWith p T = ∃ M N : Submodule 𝕜 X, IsHyperbolicSplittingWith p T M N := rfl

/-- Equivalence characterizing `IsHyperbolicWith`. -/
@[simp, grind =]
lemma isHyperbolicWith_iff {p : SeminormFamily 𝕜 X ι} {T : X →L[𝕜] X} :
    IsHyperbolicWith p T ↔ ∃ M N : Submodule 𝕜 X, IsHyperbolicSplittingWith p T M N := Iff.rfl

/-- Hyperbolicity with trivial splitting (`M = ⊥ ∨ N = ⊥`) with respect to `p`. -/
def HasTrivialHyperbolicSplittingWith (p : SeminormFamily 𝕜 X ι) (T : X →L[𝕜] X) : Prop :=
  ∃ M N : Submodule 𝕜 X, IsHyperbolicSplittingWith p T M N ∧ (M = ⊥ ∨ N = ⊥)

/-- Propositional equality unfolding `HasTrivialHyperbolicSplittingWith`. -/
lemma hasTrivialHyperbolicSplittingWith_def (p : SeminormFamily 𝕜 X ι) (T : X →L[𝕜] X) :
    HasTrivialHyperbolicSplittingWith p T =
      ∃ M N : Submodule 𝕜 X, IsHyperbolicSplittingWith p T M N ∧ (M = ⊥ ∨ N = ⊥) := rfl

/-- Equivalence characterizing `HasTrivialHyperbolicSplittingWith`. -/
@[simp, grind =]
lemma hasTrivialHyperbolicSplittingWith_iff {p : SeminormFamily 𝕜 X ι} {T : X →L[𝕜] X} :
    HasTrivialHyperbolicSplittingWith p T ↔
      ∃ M N : Submodule 𝕜 X, IsHyperbolicSplittingWith p T M N ∧ (M = ⊥ ∨ N = ⊥) := Iff.rfl

/-- Intrinsic seminorm-family-independent generalized hyperbolic splitting `X = M ⊕ N` for
`T : X →L[𝕜] X`, quantifying over all continuous `𝕜`-seminorms on `X`. -/
def IsGenHyperbolicSplitting (T : X →L[𝕜] X) (M N : Submodule 𝕜 X) : Prop :=
  IsTopDirectSum2 M N ∧
    (∀ y ∈ M, T y ∈ M) ∧
    ∃ (hN : N ≤ N.map T.toLinearMap) (e : N ≃L[𝕜] N.map T.toLinearMap),
      (∀ z : N, (e z : X) = T (z : X)) ∧
      ∀ q : Seminorm 𝕜 X, Continuous q →
        ∃ r : Seminorm 𝕜 X, Continuous r ∧ ∃ c > 0, ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
          (∀ y : M, q ((T ^ n) (y : X)) ≤ c * t ^ n * r (y : X)) ∧
          (∀ z : N, q (((backwardRightInverse hN e ^ n) z : N) : X) ≤ c * t ^ n * r (z : X))

/-- Propositional equality unfolding `IsGenHyperbolicSplitting`. -/
lemma isGenHyperbolicSplitting_def (T : X →L[𝕜] X) (M N : Submodule 𝕜 X) :
    IsGenHyperbolicSplitting T M N =
      (IsTopDirectSum2 M N ∧ (∀ y ∈ M, T y ∈ M) ∧
        ∃ (hN : N ≤ N.map T.toLinearMap) (e : N ≃L[𝕜] N.map T.toLinearMap),
          (∀ z : N, (e z : X) = T (z : X)) ∧
          ∀ q : Seminorm 𝕜 X, Continuous q →
            ∃ r : Seminorm 𝕜 X, Continuous r ∧ ∃ c > 0, ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
              (∀ y : M, q ((T ^ n) (y : X)) ≤ c * t ^ n * r (y : X)) ∧
              (∀ z : N,
                q (((backwardRightInverse hN e ^ n) z : N) : X) ≤ c * t ^ n * r (z : X))) := rfl

/-- Equivalence characterizing `IsGenHyperbolicSplitting`. -/
@[simp, grind =]
lemma isGenHyperbolicSplitting_iff {T : X →L[𝕜] X} {M N : Submodule 𝕜 X} :
    IsGenHyperbolicSplitting T M N ↔
      IsTopDirectSum2 M N ∧ (∀ y ∈ M, T y ∈ M) ∧
        ∃ (hN : N ≤ N.map T.toLinearMap) (e : N ≃L[𝕜] N.map T.toLinearMap),
          (∀ z : N, (e z : X) = T (z : X)) ∧
          ∀ q : Seminorm 𝕜 X, Continuous q →
            ∃ r : Seminorm 𝕜 X, Continuous r ∧ ∃ c > 0, ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
              (∀ y : M, q ((T ^ n) (y : X)) ≤ c * t ^ n * r (y : X)) ∧
              (∀ z : N,
                q (((backwardRightInverse hN e ^ n) z : N) : X) ≤ c * t ^ n * r (z : X)) :=
  Iff.rfl

/-- Intrinsic generalized hyperbolicity of a continuous linear operator `T : X →L[𝕜] X`. -/
def IsGenHyperbolic (T : X →L[𝕜] X) : Prop :=
  ∃ M N : Submodule 𝕜 X, IsGenHyperbolicSplitting T M N

/-- Propositional equality unfolding `IsGenHyperbolic`. -/
lemma isGenHyperbolic_def (T : X →L[𝕜] X) :
    IsGenHyperbolic T = ∃ M N : Submodule 𝕜 X, IsGenHyperbolicSplitting T M N := rfl

/-- Equivalence characterizing `IsGenHyperbolic`. -/
@[simp, grind =]
lemma isGenHyperbolic_iff {T : X →L[𝕜] X} :
    IsGenHyperbolic T ↔ ∃ M N : Submodule 𝕜 X, IsGenHyperbolicSplitting T M N := Iff.rfl

/-- Intrinsic hyperbolic splitting `X = M ⊕ N` for `T : X →L[𝕜] X`: a generalized hyperbolic
splitting in which both `M` and `N` are `T`-invariant. -/
def IsHyperbolicSplitting (T : X →L[𝕜] X) (M N : Submodule 𝕜 X) : Prop :=
  IsGenHyperbolicSplitting T M N ∧ ∀ z ∈ N, T z ∈ N

/-- Propositional equality unfolding `IsHyperbolicSplitting`. -/
lemma isHyperbolicSplitting_def (T : X →L[𝕜] X) (M N : Submodule 𝕜 X) :
    IsHyperbolicSplitting T M N = (IsGenHyperbolicSplitting T M N ∧ ∀ z ∈ N, T z ∈ N) := rfl

/-- Equivalence characterizing `IsHyperbolicSplitting`. -/
@[simp, grind =]
lemma isHyperbolicSplitting_iff {T : X →L[𝕜] X} {M N : Submodule 𝕜 X} :
    IsHyperbolicSplitting T M N ↔ IsGenHyperbolicSplitting T M N ∧ ∀ z ∈ N, T z ∈ N := Iff.rfl

/-- Intrinsic hyperbolicity of `T : X →L[𝕜] X`. -/
def IsHyperbolic (T : X →L[𝕜] X) : Prop :=
  ∃ M N : Submodule 𝕜 X, IsHyperbolicSplitting T M N

/-- Propositional equality unfolding `IsHyperbolic`. -/
lemma isHyperbolic_def (T : X →L[𝕜] X) :
    IsHyperbolic T = ∃ M N : Submodule 𝕜 X, IsHyperbolicSplitting T M N := rfl

/-- Equivalence characterizing `IsHyperbolic`. -/
@[simp, grind =]
lemma isHyperbolic_iff {T : X →L[𝕜] X} :
    IsHyperbolic T ↔ ∃ M N : Submodule 𝕜 X, IsHyperbolicSplitting T M N := Iff.rfl

/-- Intrinsic hyperbolicity with trivial splitting (`M = ⊥ ∨ N = ⊥`). -/
def HasTrivialHyperbolicSplitting (T : X →L[𝕜] X) : Prop :=
  ∃ M N : Submodule 𝕜 X, IsHyperbolicSplitting T M N ∧ (M = ⊥ ∨ N = ⊥)

/-- Propositional equality unfolding `HasTrivialHyperbolicSplitting`. -/
lemma hasTrivialHyperbolicSplitting_def (T : X →L[𝕜] X) :
    HasTrivialHyperbolicSplitting T =
      ∃ M N : Submodule 𝕜 X, IsHyperbolicSplitting T M N ∧ (M = ⊥ ∨ N = ⊥) := rfl

/-- Equivalence characterizing `HasTrivialHyperbolicSplitting`. -/
@[simp, grind =]
lemma hasTrivialHyperbolicSplitting_iff {T : X →L[𝕜] X} :
    HasTrivialHyperbolicSplitting T ↔
      ∃ M N : Submodule 𝕜 X, IsHyperbolicSplitting T M N ∧ (M = ⊥ ∨ N = ⊥) := Iff.rfl

/-- Every hyperbolic operator is generalized hyperbolic. -/
lemma IsHyperbolic.isGenHyperbolic {T : X →L[𝕜] X} (h : IsHyperbolic T) : IsGenHyperbolic T := by
  obtain ⟨M, N, hMN, _⟩ := h
  exact ⟨M, N, hMN⟩

/-- Every operator with a trivial hyperbolic splitting is hyperbolic. -/
lemma HasTrivialHyperbolicSplitting.isHyperbolic {T : X →L[𝕜] X}
    (h : HasTrivialHyperbolicSplitting T) : IsHyperbolic T := by
  obtain ⟨M, N, hMN, _⟩ := h
  exact ⟨M, N, hMN⟩

private lemma continuous_zero_seminorm : Continuous (0 : Seminorm 𝕜 X) := by
  rw [FunLike.coe_zero]
  exact continuous_zero

private lemma continuous_finset_sup_seminorm {κ : Type*} (q : SeminormFamily 𝕜 X κ)
    (hq : ∀ i : κ, Continuous (q i)) (s : Finset κ) : Continuous ⇑(s.sup q) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Seminorm.bot_eq_zero]; exact continuous_zero_seminorm
  | insert a t _ ih => rw [Finset.sup_insert]; exact (hq a).max ih

/-- Unconditional upgrade from seminorm-family generalized hyperbolic splitting to intrinsic
generalized hyperbolic splitting for any topology-inducing seminorm family `p`. -/
theorem isGenHyperbolicSplitting_of_withSeminorms {p : SeminormFamily 𝕜 X ι}
    (hp : WithSeminorms p) {T : X →L[𝕜] X} {M N : Submodule 𝕜 X}
    (h : IsGenHyperbolicSplittingWith p T M N) :
    IsGenHyperbolicSplitting T M N := by
  classical
  obtain ⟨hsum, hM, hN, e, he, hdec⟩ := h
  refine ⟨hsum, hM, hN, e, he, fun q hq ↦ ?_⟩
  obtain ⟨s, C, hC_ne, hq_le⟩ := Seminorm.bound_of_continuous hp q hq
  have hC_pos : (0 : ℝ) < C := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC_ne)
  by_cases hs : s.Nonempty
  · choose β c hc_pos t ht hbound using hdec
    let r : Seminorm 𝕜 X := s.sup fun α ↦ p (β α)
    have hr_cont : Continuous r :=
      continuous_finset_sup_seminorm (fun α ↦ p (β α)) (fun α ↦ hp.continuous_seminorm (β α)) s
    let c₀ : ℝ := s.sup' hs c
    let t₀ : ℝ := s.sup' hs t
    have ⟨α₀, hα₀⟩ := hs
    have hc₀_pos : 0 < c₀ := lt_of_lt_of_le (hc_pos α₀) (Finset.le_sup' c hα₀)
    have ht₀_lt : t₀ < 1 := by
      obtain ⟨α₁, _, hα₁⟩ := Finset.exists_mem_eq_sup' hs t
      dsimp [t₀]; rw [hα₁]; exact (ht α₁).2
    have ht₀_mem : t₀ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (ht α₀).1 (Finset.le_sup' t hα₀), ht₀_lt⟩
    refine ⟨r, hr_cont, (C : ℝ) * c₀, mul_pos hC_pos hc₀_pos, t₀, ht₀_mem, fun n ↦ ⟨?_, ?_⟩⟩
    · intro y
      have hsup : (s.sup p) ((T ^ n) (y : X)) ≤ c₀ * t₀ ^ n * r (y : X) := by
        refine Seminorm.finset_sup_apply_le (mul_nonneg (mul_nonneg hc₀_pos.le
          (pow_nonneg ht₀_mem.1.le n)) (apply_nonneg r _)) fun α hα ↦ ?_
        calc p α ((T ^ n) (y : X))
            ≤ c α * t α ^ n * p (β α) (y : X) := (hbound α n).1 y
          _ ≤ c₀ * t₀ ^ n * r (y : X) :=
              mul_le_mul (mul_le_mul (Finset.le_sup' c hα)
                (pow_le_pow_left₀ (ht α).1.le (Finset.le_sup' t hα) n)
                (pow_nonneg (ht α).1.le n) hc₀_pos.le)
                (Finset.le_sup (f := fun i ↦ p (β i)) hα (y : X))
                (apply_nonneg _ _) (mul_nonneg hc₀_pos.le (pow_nonneg ht₀_mem.1.le n))
      calc q ((T ^ n) (y : X))
          ≤ (C : ℝ) * (s.sup p) ((T ^ n) (y : X)) := hq_le _
        _ ≤ (C : ℝ) * (c₀ * t₀ ^ n * r (y : X)) := mul_le_mul_of_nonneg_left hsup C.coe_nonneg
        _ = (C : ℝ) * c₀ * t₀ ^ n * r (y : X) := by ring
    · intro z
      let w : X := (((backwardRightInverse hN e ^ n) z : N) : X)
      have hsup : (s.sup p) w ≤ c₀ * t₀ ^ n * r (z : X) := by
        refine Seminorm.finset_sup_apply_le (mul_nonneg (mul_nonneg hc₀_pos.le
          (pow_nonneg ht₀_mem.1.le n)) (apply_nonneg r _)) fun α hα ↦ ?_
        calc p α w
            ≤ c α * t α ^ n * p (β α) (z : X) := (hbound α n).2 z
          _ ≤ c₀ * t₀ ^ n * r (z : X) :=
              mul_le_mul (mul_le_mul (Finset.le_sup' c hα)
                (pow_le_pow_left₀ (ht α).1.le (Finset.le_sup' t hα) n)
                (pow_nonneg (ht α).1.le n) hc₀_pos.le)
                (Finset.le_sup (f := fun i ↦ p (β i)) hα (z : X))
                (apply_nonneg _ _) (mul_nonneg hc₀_pos.le (pow_nonneg ht₀_mem.1.le n))
      calc q w ≤ (C : ℝ) * (s.sup p) w := hq_le _
        _ ≤ (C : ℝ) * (c₀ * t₀ ^ n * r (z : X)) := mul_le_mul_of_nonneg_left hsup C.coe_nonneg
        _ = (C : ℝ) * c₀ * t₀ ^ n * r (z : X) := by ring
  · have hs_eq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    have hq_zero : ∀ x : X, q x = 0 := fun x ↦
      le_antisymm (by simpa [hs_eq] using hq_le x) (apply_nonneg q x)
    refine ⟨0, continuous_zero_seminorm, 1, zero_lt_one, 2⁻¹, by constructor <;> norm_num,
      fun n ↦ ⟨fun y ↦ by simp [hq_zero], fun z ↦ by simp [hq_zero]⟩⟩

/-- Seminorm-family independence of generalized hyperbolic splittings for any upward-directed
seminorm family `p` inducing the topology of `X`. -/
theorem isGenHyperbolicSplitting_iff_with {p : SeminormFamily 𝕜 X ι}
    (hp : WithSeminorms p) (hdir : Dynamics.IsDirectedSeminormFamily p)
    (T : X →L[𝕜] X) (M N : Submodule 𝕜 X) :
    IsGenHyperbolicSplitting T M N ↔ IsGenHyperbolicSplittingWith p T M N := by
  refine ⟨fun ⟨hsum, hM, hN, e, he, hdec⟩ ↦ ⟨hsum, hM, hN, e, he, fun α ↦ ?_⟩,
    isGenHyperbolicSplitting_of_withSeminorms hp⟩
  have : Nonempty ι := ⟨α⟩
  obtain ⟨r, hr_cont, c, hc_pos, t, ht, hbound⟩ := hdec (p α) (hp.continuous_seminorm α)
  obtain ⟨s, C, hC_ne, hr_le⟩ := Seminorm.bound_of_continuous hp r hr_cont
  have hC_pos : (0 : ℝ) < C := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC_ne)
  obtain ⟨β, hβ⟩ := hdir.exists_finset_sup_le s
  refine ⟨β, c * (C : ℝ), mul_pos hc_pos hC_pos, t, ht, fun n ↦ ⟨fun y ↦ ?_, fun z ↦ ?_⟩⟩
  · calc p α ((T ^ n) (y : X))
        ≤ c * t ^ n * r (y : X) := (hbound n).1 y
      _ ≤ c * t ^ n * ((C : ℝ) * p β (y : X)) :=
          mul_le_mul_of_nonneg_left
            (le_trans (hr_le (y : X)) (mul_le_mul_of_nonneg_left (hβ (y : X)) C.coe_nonneg))
            (mul_nonneg hc_pos.le (pow_nonneg ht.1.le n))
      _ = c * (C : ℝ) * t ^ n * p β (y : X) := by ring
  · calc p α (((backwardRightInverse hN e ^ n) z : N) : X)
        ≤ c * t ^ n * r (z : X) := (hbound n).2 z
      _ ≤ c * t ^ n * ((C : ℝ) * p β (z : X)) :=
          mul_le_mul_of_nonneg_left
            (le_trans (hr_le (z : X)) (mul_le_mul_of_nonneg_left (hβ (z : X)) C.coe_nonneg))
            (mul_nonneg hc_pos.le (pow_nonneg ht.1.le n))
      _ = c * (C : ℝ) * t ^ n * p β (z : X) := by ring

/-- Seminorm-family independence of generalized hyperbolicity. -/
theorem isGenHyperbolic_iff_with {p : SeminormFamily 𝕜 X ι}
    (hp : WithSeminorms p) (hdir : Dynamics.IsDirectedSeminormFamily p) (T : X →L[𝕜] X) :
    IsGenHyperbolic T ↔ IsGenHyperbolicWith p T :=
  exists_congr fun M ↦ exists_congr fun N ↦ isGenHyperbolicSplitting_iff_with hp hdir T M N

/-- Seminorm-family independence of hyperbolic splittings. -/
theorem isHyperbolicSplitting_iff_with {p : SeminormFamily 𝕜 X ι}
    (hp : WithSeminorms p) (hdir : Dynamics.IsDirectedSeminormFamily p)
    (T : X →L[𝕜] X) (M N : Submodule 𝕜 X) :
    IsHyperbolicSplitting T M N ↔ IsHyperbolicSplittingWith p T M N :=
  and_congr_left' (isGenHyperbolicSplitting_iff_with hp hdir T M N)

/-- Seminorm-family independence of hyperbolicity. -/
theorem isHyperbolic_iff_with {p : SeminormFamily 𝕜 X ι}
    (hp : WithSeminorms p) (hdir : Dynamics.IsDirectedSeminormFamily p) (T : X →L[𝕜] X) :
    IsHyperbolic T ↔ IsHyperbolicWith p T :=
  exists_congr fun M ↦ exists_congr fun N ↦ isHyperbolicSplitting_iff_with hp hdir T M N

/-- Seminorm-family independence of trivial hyperbolic splittings. -/
theorem hasTrivialHyperbolicSplitting_iff_with {p : SeminormFamily 𝕜 X ι}
    (hp : WithSeminorms p) (hdir : Dynamics.IsDirectedSeminormFamily p) (T : X →L[𝕜] X) :
    HasTrivialHyperbolicSplitting T ↔ HasTrivialHyperbolicSplittingWith p T :=
  exists_congr fun M ↦ exists_congr fun N ↦
    and_congr_left' (isHyperbolicSplitting_iff_with hp hdir T M N)

private lemma symm_mem_of_mem_map_cle (T : X ≃L[𝕜] X) (N : Submodule 𝕜 X)
    (w : N.map (T : X →L[𝕜] X).toLinearMap) : T.symm (w : X) ∈ N := by
  obtain ⟨u, huN, hTu⟩ := w.2
  have hTu' : T u = (w : X) := hTu
  have heq : T.symm (w : X) = u := by rw [← hTu', T.symm_apply_apply]
  rwa [heq]

private def cleMapSubmoduleEquiv (T : X ≃L[𝕜] X) (N : Submodule 𝕜 X) :
    N ≃L[𝕜] N.map (T : X →L[𝕜] X).toLinearMap where
  toFun z := ⟨T (z : X), ⟨(z : X), z.2, rfl⟩⟩
  invFun w := ⟨T.symm (w : X), symm_mem_of_mem_map_cle T N w⟩
  left_inv z := Subtype.ext (T.symm_apply_apply (z : X))
  right_inv w := Subtype.ext (T.apply_symm_apply (w : X))
  map_add' z₁ z₂ := Subtype.ext (map_add T (z₁ : X) (z₂ : X))
  map_smul' c z := Subtype.ext (map_smul T c (z : X))
  continuous_toFun := (T.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (T.symm.continuous.comp continuous_subtype_val).subtype_mk _

private lemma backwardRightInverse_cle_pow_coe (T : X ≃L[𝕜] X) {N : Submodule 𝕜 X}
    (hN : N ≤ N.map (T : X →L[𝕜] X).toLinearMap) (e : N ≃L[𝕜] N.map (T : X →L[𝕜] X).toLinearMap)
    (he : ∀ z : N, (e z : X) = T (z : X)) (n : ℕ) (z : N) :
    (((backwardRightInverse hN e ^ n) z : N) : X) = (T.symm ^ n) (z : X) := by
  induction n generalizing z with
  | zero => simp [cle_one_apply]
  | succ n ih =>
    rw [pow_succ, clm_mul_apply, ih (backwardRightInverse hN e z), pow_succ, cle_mul_apply]
    congr 1
    have hT : T (backwardRightInverse hN e z : X) = (z : X) :=
      apply_backwardRightInverse hN e he z
    calc (backwardRightInverse hN e z : X)
        = T.symm (T (backwardRightInverse hN e z : X)) := (T.symm_apply_apply _).symm
      _ = T.symm (z : X) := by rw [hT]

/-- For an invertible operator `T : X ≃L[𝕜] X`, `IsGenHyperbolicSplittingWith p (T : X →L[𝕜] X)` is
equivalent to `T(M) ⊆ M`, `T⁻¹(N) ⊆ N`, and exponential decay of `T^n|_M` and `T^{-n}|_N`. -/
theorem isGenHyperbolicSplittingWith_cle_iff (p : SeminormFamily 𝕜 X ι) (T : X ≃L[𝕜] X)
    (M N : Submodule 𝕜 X) :
    IsGenHyperbolicSplittingWith p (T : X →L[𝕜] X) M N ↔
      IsTopDirectSum2 M N ∧ (∀ y ∈ M, T y ∈ M) ∧ (∀ z ∈ N, T.symm z ∈ N) ∧
        ∀ α : ι, ∃ β : ι, ∃ c > 0, ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
          (∀ y : M, p α ((T ^ n) (y : X)) ≤ c * t ^ n * p β (y : X)) ∧
          (∀ z : N, p α ((T.symm ^ n) (z : X)) ≤ c * t ^ n * p β (z : X)) := by
  refine ⟨fun ⟨hsum, hM, hN, e, he, hdec⟩ ↦ ⟨hsum, hM, fun z hz ↦ ?_, fun α ↦ ?_⟩,
    fun ⟨hsum, hM, hNsymm, hdec⟩ ↦ ⟨hsum, hM, ?_⟩⟩
  · obtain ⟨w, hwN, hTw⟩ := hN hz
    have hTw' : T w = z := hTw
    have heq : T.symm z = w := by rw [← hTw', T.symm_apply_apply]
    rwa [heq]
  · obtain ⟨β, c, hc, t, ht, hb⟩ := hdec α
    refine ⟨β, c, hc, t, ht, fun n ↦ ⟨fun y ↦ ?_, fun z ↦ ?_⟩⟩
    · rw [Dynamics.cle_pow_apply_eq_clm_pow_apply]; exact (hb n).1 y
    · rw [← backwardRightInverse_cle_pow_coe T hN e he n z]; exact (hb n).2 z
  · have hN : N ≤ N.map (T : X →L[𝕜] X).toLinearMap := fun z hz ↦
      ⟨T.symm z, hNsymm z hz, T.apply_symm_apply z⟩
    let e := cleMapSubmoduleEquiv T N
    have he : ∀ z : N, (e z : X) = T (z : X) := fun _ ↦ rfl
    refine ⟨hN, e, he, fun α ↦ ?_⟩
    obtain ⟨β, c, hc, t, ht, hb⟩ := hdec α
    refine ⟨β, c, hc, t, ht, fun n ↦ ⟨fun y ↦ ?_, fun z ↦ ?_⟩⟩
    · rw [← Dynamics.cle_pow_apply_eq_clm_pow_apply]; exact (hb n).1 y
    · rw [backwardRightInverse_cle_pow_coe T hN e he n z]; exact (hb n).2 z

/-- Intrinsic `GL(X)` characterization of generalized hyperbolic splittings via `T(M) ⊆ M`,
`T⁻¹(N) ⊆ N`, and exponential decay of `T^n|_M` and `T^{-n}|_N`. -/
theorem isGenHyperbolicSplitting_cle_iff (T : X ≃L[𝕜] X) (M N : Submodule 𝕜 X) :
    IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N ↔
      IsTopDirectSum2 M N ∧ (∀ y ∈ M, T y ∈ M) ∧ (∀ z ∈ N, T.symm z ∈ N) ∧
        ∀ q : Seminorm 𝕜 X, Continuous q →
          ∃ r : Seminorm 𝕜 X, Continuous r ∧ ∃ c > 0, ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
            (∀ y : M, q ((T ^ n) (y : X)) ≤ c * t ^ n * r (y : X)) ∧
            (∀ z : N, q ((T.symm ^ n) (z : X)) ≤ c * t ^ n * r (z : X)) := by
  let p : SeminormFamily 𝕜 X {q : Seminorm 𝕜 X // Continuous q} := fun q ↦ q.1
  have h1 : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N ↔
      IsGenHyperbolicSplittingWith p (T : X →L[𝕜] X) M N := by
    simp only [isGenHyperbolicSplitting_iff, isGenHyperbolicSplittingWith_iff, Subtype.forall,
      Subtype.exists, exists_prop, p]
  rw [h1, isGenHyperbolicSplittingWith_cle_iff]
  simp only [Subtype.forall, Subtype.exists, exists_prop, p]

/-- Intrinsic `GL(X)` characterization of hyperbolic splittings: forward `T`-invariance of `M` and
`N` on a binary topological direct sum automatically gives two-sided invariance `T(M) = M` and
`T(N) = N`. -/
theorem isHyperbolicSplitting_cle_iff (T : X ≃L[𝕜] X) (M N : Submodule 𝕜 X) :
    IsHyperbolicSplitting (T : X →L[𝕜] X) M N ↔
      IsTopDirectSum2 M N ∧ (∀ y ∈ M, T y ∈ M) ∧ (∀ z ∈ N, T z ∈ N) ∧
        ∀ q : Seminorm 𝕜 X, Continuous q →
          ∃ r : Seminorm 𝕜 X, Continuous r ∧ ∃ c > 0, ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
            (∀ y : M, q ((T ^ n) (y : X)) ≤ c * t ^ n * r (y : X)) ∧
            (∀ z : N, q ((T.symm ^ n) (z : X)) ≤ c * t ^ n * r (z : X)) := by
  rw [isHyperbolicSplitting_iff, isGenHyperbolicSplitting_cle_iff]
  refine ⟨fun ⟨⟨hsum, hM, _, hdec⟩, hN⟩ ↦ ⟨hsum, hM, hN, hdec⟩,
    fun ⟨hsum, hM, hN, hdec⟩ ↦ ⟨⟨hsum, hM, ?_, hdec⟩, hN⟩⟩
  have hY : ∀ i : Fin 2, ∀ w ∈ twoSubmodules M N i, T w ∈ twoSubmodules M N i := fun i ↦ by
    fin_cases i
    · exact hM
    · exact hN
  exact fun z hz ↦ hsum.symm_mem_of_mem T hY 1 hz

/-- Automatic bijective invariance `T(M) = M` and `T(N) = N` for any hyperbolic splitting of an
automorphism `T : X ≃L[𝕜] X`. -/
theorem IsHyperbolicSplitting.image_eq_of_cle {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (h : IsHyperbolicSplitting (T : X →L[𝕜] X) M N) :
    T '' (M : Set X) = (M : Set X) ∧ T '' (N : Set X) = (N : Set X) := by
  obtain ⟨hsum, hM, hN, _⟩ := (isHyperbolicSplitting_cle_iff T M N).mp h
  have hY : ∀ i : Fin 2, ∀ w ∈ twoSubmodules M N i, T w ∈ twoSubmodules M N i := fun i ↦ by
    fin_cases i
    · exact hM
    · exact hN
  exact ⟨hsum.image_coe_eq T hY 0, hsum.image_coe_eq T hY 1⟩

end GeneralizedHyperbolicityDefs

section GeneralizedHyperbolicityNormed

variable {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Seminormed-space characterization of `IsGenHyperbolicSplitting`. -/
theorem isGenHyperbolicSplitting_normed_iff (T : X →L[𝕜] X) (M N : Submodule 𝕜 X) :
    IsGenHyperbolicSplitting T M N ↔
      IsTopDirectSum2 M N ∧ (∀ y ∈ M, T y ∈ M) ∧
        ∃ (hN : N ≤ N.map T.toLinearMap) (e : N ≃L[𝕜] N.map T.toLinearMap),
          (∀ z : N, (e z : X) = T (z : X)) ∧
          ∃ c > 0, ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
            (∀ y : M, ‖(T ^ n) (y : X)‖ ≤ c * t ^ n * ‖(y : X)‖) ∧
            (∀ z : N, ‖(((backwardRightInverse hN e ^ n) z : N) : X)‖ ≤ c * t ^ n * ‖(z : X)‖) := by
  have hdir : Dynamics.IsDirectedSeminormFamily (fun _ : Unit ↦ normSeminorm 𝕜 X) :=
    Dynamics.isDirectedSeminormFamily_of_subsingleton _
  rw [isGenHyperbolicSplitting_iff_with (norm_withSeminorms 𝕜 X) hdir,
    isGenHyperbolicSplittingWith_iff]
  simp only [Unique.forall_iff, exists_const, coe_normSeminorm]

/-- Seminormed-space characterization of `IsGenHyperbolicSplitting` for `T : X ≃L[𝕜] X`. -/
theorem isGenHyperbolicSplitting_cle_normed_iff (T : X ≃L[𝕜] X) (M N : Submodule 𝕜 X) :
    IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N ↔
      IsTopDirectSum2 M N ∧ (∀ y ∈ M, T y ∈ M) ∧ (∀ z ∈ N, T.symm z ∈ N) ∧
        ∃ c > 0, ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
          (∀ y : M, ‖(T ^ n) (y : X)‖ ≤ c * t ^ n * ‖(y : X)‖) ∧
          (∀ z : N, ‖(T.symm ^ n) (z : X)‖ ≤ c * t ^ n * ‖(z : X)‖) := by
  have hdir : Dynamics.IsDirectedSeminormFamily (fun _ : Unit ↦ normSeminorm 𝕜 X) :=
    Dynamics.isDirectedSeminormFamily_of_subsingleton _
  rw [isGenHyperbolicSplitting_iff_with (norm_withSeminorms 𝕜 X) hdir,
    isGenHyperbolicSplittingWith_cle_iff]
  simp only [Unique.forall_iff, exists_const, coe_normSeminorm]

/-- Seminormed-space characterization of `IsHyperbolicSplitting` for `T : X ≃L[𝕜] X`. -/
theorem isHyperbolicSplitting_cle_normed_iff (T : X ≃L[𝕜] X) (M N : Submodule 𝕜 X) :
    IsHyperbolicSplitting (T : X →L[𝕜] X) M N ↔
      IsTopDirectSum2 M N ∧ (∀ y ∈ M, T y ∈ M) ∧ (∀ z ∈ N, T z ∈ N) ∧
        ∃ c > 0, ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
          (∀ y : M, ‖(T ^ n) (y : X)‖ ≤ c * t ^ n * ‖(y : X)‖) ∧
          (∀ z : N, ‖(T.symm ^ n) (z : X)‖ ≤ c * t ^ n * ‖(z : X)‖) := by
  rw [isHyperbolicSplitting_iff, isGenHyperbolicSplitting_cle_normed_iff]
  refine ⟨fun ⟨⟨hsum, hM, _, hdec⟩, hN⟩ ↦ ⟨hsum, hM, hN, hdec⟩,
    fun ⟨hsum, hM, hN, hdec⟩ ↦ ⟨⟨hsum, hM, ?_, hdec⟩, hN⟩⟩
  have hY : ∀ i : Fin 2, ∀ w ∈ twoSubmodules M N i, T w ∈ twoSubmodules M N i := fun i ↦ by
    fin_cases i
    · exact hM
    · exact hN
  exact fun z hz ↦ hsum.symm_mem_of_mem T hY 1 hz

end GeneralizedHyperbolicityNormed

section SequentialCompleteness

/-- Sequential completeness of a topological additive group `X`: every `0`-neighborhood Cauchy
sequence in `X` converges to a point in `X`. -/
class IsSeqComplete (X : Type*) [AddCommGroup X] [TopologicalSpace X] : Prop where
  tendsto_of_nhds_zero_cauchy :
    ∀ u : ℕ → X, (∀ V ∈ 𝓝 (0 : X), ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, u n - u m ∈ V) →
      ∃ x : X, Filter.Tendsto u Filter.atTop (𝓝 x)

/-- Characterization of `IsSeqComplete X` via `0`-neighborhood Cauchy sequences. -/
theorem isSeqComplete_iff (X : Type*) [AddCommGroup X] [TopologicalSpace X] :
    IsSeqComplete X ↔
      ∀ u : ℕ → X, (∀ V ∈ 𝓝 (0 : X), ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, u n - u m ∈ V) →
        ∃ x : X, Filter.Tendsto u Filter.atTop (𝓝 x) :=
  ⟨fun h ↦ h.tendsto_of_nhds_zero_cauchy, fun h ↦ ⟨h⟩⟩

/-- On a uniform additive group, `CauchySeq u` is equivalent to the `0`-neighborhood Cauchy
condition `∀ V ∈ 𝓝 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, u n - u m ∈ V`. -/
theorem cauchySeq_iff_nhds_zero {X : Type*} [AddCommGroup X] [UniformSpace X]
    [IsUniformAddGroup X] {u : ℕ → X} :
    CauchySeq u ↔ ∀ V ∈ 𝓝 (0 : X), ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, u n - u m ∈ V := by
  have hbasis : (𝓤 X).HasBasis (fun V : Set X ↦ V ∈ 𝓝 (0 : X))
      (fun V ↦ {p : X × X | p.2 - p.1 ∈ V}) := by
    rw [uniformity_eq_comap_nhds_zero]
    exact (𝓝 (0 : X)).basis_sets.comap _
  rw [hbasis.cauchySeq_iff]
  refine forall₂_congr fun V _ ↦ exists_congr fun N ↦ ⟨fun h n hn m hm ↦ h m hm n hn,
    fun h m hm n hn ↦ h n hn m hm⟩

/-- On a uniform additive group, `IsSeqComplete X` is equivalent to convergence of every
`CauchySeq`. -/
theorem isSeqComplete_iff_cauchySeq {X : Type*} [AddCommGroup X] [UniformSpace X]
    [IsUniformAddGroup X] :
    IsSeqComplete X ↔ ∀ u : ℕ → X, CauchySeq u → ∃ x : X, Filter.Tendsto u Filter.atTop (𝓝 x) := by
  simp only [isSeqComplete_iff, cauchySeq_iff_nhds_zero]

/-- Every complete uniform additive group is sequentially complete. -/
instance instIsSeqCompleteOfCompleteSpace {X : Type*} [AddCommGroup X] [UniformSpace X]
    [IsUniformAddGroup X] [CompleteSpace X] : IsSeqComplete X where
  tendsto_of_nhds_zero_cauchy _ hu :=
    cauchySeq_tendsto_of_complete (cauchySeq_iff_nhds_zero.mpr hu)

/-- Absolute convergence implies unconditional convergence (`HasSum`) and seminorm subadditivity on
any sequentially complete polynormable space. -/
theorem exists_hasSum_of_summable_seminorm {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [PolynormableSpace 𝕜 X] [IsSeqComplete X]
    {f : ℕ → X} (hf : ∀ q : Seminorm 𝕜 X, Continuous q → Summable fun n ↦ q (f n)) :
    ∃ x : X, HasSum f x ∧ ∀ q : Seminorm 𝕜 X, Continuous q → q x ≤ ∑' n, q (f n) := by
  let p : SeminormFamily 𝕜 X {q : Seminorm 𝕜 X // Continuous q} := fun q ↦ q.1
  have hp : WithSeminorms p := PolynormableSpace.withSeminorms 𝕜 X
  have _ : IsTopologicalAddGroup X := PolynormableSpace.isTopologicalAddGroup 𝕜 X
  have hsup_cont : ∀ s : Finset {q : Seminorm 𝕜 X // Continuous q}, Continuous ⇑(s.sup p) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty, Seminorm.bot_eq_zero, FunLike.coe_zero]; exact continuous_zero
    | insert a t _ ih => rw [Finset.sup_insert]; exact a.2.max ih
  let u : ℕ → X := fun k ↦ ∑ n ∈ Finset.range k, f n
  have hu_cauchy : ∀ V ∈ 𝓝 (0 : X), ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, u n - u m ∈ V := by
    intro V hV
    obtain ⟨s, ε, hε, hball⟩ := (hp.mem_nhds_iff 0 V).mp hV
    let q : Seminorm 𝕜 X := s.sup p
    have hcau_q : CauchySeq fun k ↦ ∑ n ∈ Finset.range k, q (f n) :=
      (hf q (hsup_cont s)).hasSum.tendsto_sum_nat.cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcau_q ε hε
    refine ⟨N, fun n hn m hm ↦ hball ?_⟩
    rw [mem_seminorm_ball_zero_iff]
    have hbound : ∀ a b : ℕ, a ≤ b → N ≤ a → q (u b - u a) < ε := by
      intro a b hab haN
      have hsub : u b - u a = ∑ k ∈ Finset.Ico a b, f k :=
        (Finset.sum_Ico_eq_sub f hab).symm
      have hreal : ∑ k ∈ Finset.Ico a b, q (f k) =
          (∑ k ∈ Finset.range b, q (f k)) - ∑ k ∈ Finset.range a, q (f k) :=
        Finset.sum_Ico_eq_sub (fun k ↦ q (f k)) hab
      calc q (u b - u a) = q (∑ k ∈ Finset.Ico a b, f k) := by rw [hsub]
        _ ≤ ∑ k ∈ Finset.Ico a b, q (f k) := seminorm_sum_le q _ _
        _ ≤ |∑ k ∈ Finset.Ico a b, q (f k)| := le_abs_self _
        _ = dist (∑ k ∈ Finset.range b, q (f k)) (∑ k ∈ Finset.range a, q (f k)) := by
            rw [hreal, Real.dist_eq]
        _ < ε := hN b (le_trans haN hab) a haN
    rcases le_total m n with hmn | hnm
    · exact hbound m n hmn hm
    · rw [← map_neg_eq_map, neg_sub]
      exact hbound n m hnm hn
  obtain ⟨x, hx_lim⟩ := IsSeqComplete.tendsto_of_nhds_zero_cauchy u hu_cauchy
  have hhasSum : HasSum f x := by
    rw [HasSum, hp.tendsto_nhds]
    rintro ⟨q, hq_cont⟩ ε hε
    have hhalf : 0 < ε / 2 := half_pos hε
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (((hp.tendsto_nhds u x).mp hx_lim) ⟨q, hq_cont⟩ (ε / 2) hhalf)
    have hsum_q : Summable fun n ↦ q (f n) := hf q hq_cont
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hsum_q.hasSum.tendsto_sum_nat (ε / 2) hhalf
    let K : ℕ := max N₁ N₂
    refine Filter.eventually_atTop.mpr ⟨Finset.range K, fun s hs ↦ ?_⟩
    classical
    have hsplit : (∑ n ∈ s, f n) - x = (∑ n ∈ s \ Finset.range K, f n) + (u K - x) := by
      have hs_union : ∑ n ∈ s, f n = (∑ n ∈ s \ Finset.range K, f n) + u K := by
        dsimp [u]; rw [← Finset.sum_sdiff hs]
      rw [hs_union, add_sub_assoc]
    let M : ℕ := max K (s.sup id + 1)
    have hKM : K ≤ M := le_max_left _ _
    have hsdiff_sub : s \ Finset.range K ⊆ Finset.Ico K M := fun n hn ↦ by
      rw [Finset.mem_sdiff, Finset.mem_range, not_lt] at hn
      exact Finset.mem_Ico.mpr ⟨hn.2,
        lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn.1)) (le_max_right _ _)⟩
    have htail : ∑ n ∈ s \ Finset.range K, q (f n) < ε / 2 := by
      have h1 : ∑ n ∈ s \ Finset.range K, q (f n) ≤ ∑ n ∈ Finset.Ico K M, q (f n) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub fun n _ _ ↦ apply_nonneg q (f n)
      have h2 : ∑ n ∈ Finset.Ico K M, q (f n) =
          (∑ n ∈ Finset.range M, q (f n)) - ∑ n ∈ Finset.range K, q (f n) :=
        Finset.sum_Ico_eq_sub (fun n ↦ q (f n)) hKM
      have hK_dist := hN₂ K (le_max_right N₁ N₂)
      rw [Real.dist_eq] at hK_dist
      have hle_tsum : ∑ n ∈ Finset.range M, q (f n) ≤ ∑' n, q (f n) :=
        hsum_q.sum_le_tsum (Finset.range M) fun n _ ↦ apply_nonneg q (f n)
      linarith [(abs_lt.mp hK_dist).1]
    calc q ((∑ n ∈ s, f n) - x)
        = q ((∑ n ∈ s \ Finset.range K, f n) + (u K - x)) := by rw [hsplit]
      _ ≤ q (∑ n ∈ s \ Finset.range K, f n) + q (u K - x) := map_add_le_add q _ _
      _ ≤ (∑ n ∈ s \ Finset.range K, q (f n)) + q (u K - x) :=
          add_le_add_left (seminorm_sum_le q _ _) _
      _ < ε / 2 + ε / 2 := add_lt_add htail (hN₁ K (le_max_left N₁ N₂))
      _ = ε := add_halves ε
  refine ⟨x, hhasSum, fun q hq_cont ↦ ?_⟩
  exact le_of_tendsto_of_tendsto ((hq_cont.tendsto x).comp hhasSum.tendsto_sum_nat)
    (hf q hq_cont).hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall fun _ ↦ seminorm_sum_le q _ _)

/-- Summability and `tsum` seminorm bound on a Hausdorff sequentially complete polynormable space.
-/
theorem summable_and_seminorm_tsum_le {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [PolynormableSpace 𝕜 X] [T2Space X] [IsSeqComplete X]
    {f : ℕ → X} (hf : ∀ q : Seminorm 𝕜 X, Continuous q → Summable fun n ↦ q (f n)) :
    Summable f ∧ ∀ q : Seminorm 𝕜 X, Continuous q → q (∑' n, f n) ≤ ∑' n, q (f n) := by
  obtain ⟨x, hx, hbound⟩ := exists_hasSum_of_summable_seminorm hf
  exact ⟨hx.summable, fun q hq ↦ hx.tsum_eq ▸ hbound q hq⟩

end SequentialCompleteness

section TVSShadowingDefs

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- A finite `U`-chain `(x_j)_{j=0}^k` of `T : X →L[𝕜] X` (`1 ≤ k`). -/
def IsTVSChain (T : X →L[𝕜] X) (U : Set X) (k : ℕ) (x : ℕ → X) : Prop :=
  1 ≤ k ∧ ∀ j < k, T (x j) - x (j + 1) ∈ U

/-- Propositional equality unfolding `IsTVSChain`. -/
lemma isTVSChain_def (T : X →L[𝕜] X) (U : Set X) (k : ℕ) (x : ℕ → X) :
    IsTVSChain T U k x = (1 ≤ k ∧ ∀ j < k, T (x j) - x (j + 1) ∈ U) := rfl

/-- Equivalence characterizing `IsTVSChain`. -/
@[simp, grind =]
lemma isTVSChain_iff {T : X →L[𝕜] X} {U : Set X} {k : ℕ} {x : ℕ → X} :
    IsTVSChain T U k x ↔ 1 ≤ k ∧ ∀ j < k, T (x j) - x (j + 1) ∈ U := Iff.rfl

/-- A `U`-cycle `(x_j)_{j=0}^k` of `T : X →L[𝕜] X`: a `U`-chain with `x k = x 0`. -/
def IsTVSCycle (T : X →L[𝕜] X) (U : Set X) (k : ℕ) (x : ℕ → X) : Prop :=
  IsTVSChain T U k x ∧ x k = x 0

/-- Propositional equality unfolding `IsTVSCycle`. -/
lemma isTVSCycle_def (T : X →L[𝕜] X) (U : Set X) (k : ℕ) (x : ℕ → X) :
    IsTVSCycle T U k x = (IsTVSChain T U k x ∧ x k = x 0) := rfl

/-- Equivalence characterizing `IsTVSCycle`. -/
@[simp, grind =]
lemma isTVSCycle_iff {T : X →L[𝕜] X} {U : Set X} {k : ℕ} {x : ℕ → X} :
    IsTVSCycle T U k x ↔ IsTVSChain T U k x ∧ x k = x 0 := Iff.rfl

/-- Finite shadowing property of `T : X →L[𝕜] X` on a topological module `X`. -/
def HasFiniteShadowingTVS (T : X →L[𝕜] X) : Prop :=
  ∀ V ∈ 𝓝 (0 : X), ∃ U ∈ 𝓝 (0 : X), ∀ (k : ℕ) (x : ℕ → X),
    IsTVSChain T U k x → ∃ a : X, ∀ j ≤ k, x j - (T ^ j) a ∈ V

/-- Propositional equality unfolding `HasFiniteShadowingTVS`. -/
lemma hasFiniteShadowingTVS_def (T : X →L[𝕜] X) :
    HasFiniteShadowingTVS T =
      (∀ V ∈ 𝓝 (0 : X), ∃ U ∈ 𝓝 (0 : X), ∀ (k : ℕ) (x : ℕ → X),
        IsTVSChain T U k x → ∃ a : X, ∀ j ≤ k, x j - (T ^ j) a ∈ V) := rfl

/-- Equivalence characterizing `HasFiniteShadowingTVS`. -/
@[simp, grind =]
lemma hasFiniteShadowingTVS_iff {T : X →L[𝕜] X} :
    HasFiniteShadowingTVS T ↔
      ∀ V ∈ 𝓝 (0 : X), ∃ U ∈ 𝓝 (0 : X), ∀ (k : ℕ) (x : ℕ → X),
        IsTVSChain T U k x → ∃ a : X, ∀ j ≤ k, x j - (T ^ j) a ∈ V := Iff.rfl

/-- Positive shadowing property of `T : X →L[𝕜] X` on a topological module `X`. -/
def HasPositiveShadowingTVS (T : X →L[𝕜] X) : Prop :=
  ∀ V ∈ 𝓝 (0 : X), ∃ U ∈ 𝓝 (0 : X), ∀ x : ℕ → X,
    (∀ j : ℕ, T (x j) - x (j + 1) ∈ U) → ∃ a : X, ∀ j : ℕ, x j - (T ^ j) a ∈ V

/-- Propositional equality unfolding `HasPositiveShadowingTVS`. -/
lemma hasPositiveShadowingTVS_def (T : X →L[𝕜] X) :
    HasPositiveShadowingTVS T =
      (∀ V ∈ 𝓝 (0 : X), ∃ U ∈ 𝓝 (0 : X), ∀ x : ℕ → X,
        (∀ j : ℕ, T (x j) - x (j + 1) ∈ U) → ∃ a : X, ∀ j : ℕ, x j - (T ^ j) a ∈ V) := rfl

/-- Equivalence characterizing `HasPositiveShadowingTVS`. -/
@[simp, grind =]
lemma hasPositiveShadowingTVS_iff {T : X →L[𝕜] X} :
    HasPositiveShadowingTVS T ↔
      ∀ V ∈ 𝓝 (0 : X), ∃ U ∈ 𝓝 (0 : X), ∀ x : ℕ → X,
        (∀ j : ℕ, T (x j) - x (j + 1) ∈ U) → ∃ a : X, ∀ j : ℕ, x j - (T ^ j) a ∈ V := Iff.rfl

/-- Two-sided shadowing property of an invertible operator `T : X ≃L[𝕜] X`. -/
def HasShadowingTVS (T : X ≃L[𝕜] X) : Prop :=
  ∀ V ∈ 𝓝 (0 : X), ∃ U ∈ 𝓝 (0 : X), ∀ x : ℤ → X,
    (∀ j : ℤ, T (x j) - x (j + 1) ∈ U) → ∃ a : X, ∀ j : ℤ, x j - (T ^ j) a ∈ V

/-- Propositional equality unfolding `HasShadowingTVS`. -/
lemma hasShadowingTVS_def (T : X ≃L[𝕜] X) :
    HasShadowingTVS T =
      (∀ V ∈ 𝓝 (0 : X), ∃ U ∈ 𝓝 (0 : X), ∀ x : ℤ → X,
        (∀ j : ℤ, T (x j) - x (j + 1) ∈ U) → ∃ a : X, ∀ j : ℤ, x j - (T ^ j) a ∈ V) := rfl

/-- Equivalence characterizing `HasShadowingTVS`. -/
@[simp, grind =]
lemma hasShadowingTVS_iff {T : X ≃L[𝕜] X} :
    HasShadowingTVS T ↔
      ∀ V ∈ 𝓝 (0 : X), ∃ U ∈ 𝓝 (0 : X), ∀ x : ℤ → X,
        (∀ j : ℤ, T (x j) - x (j + 1) ∈ U) → ∃ a : X, ∀ j : ℤ, x j - (T ^ j) a ∈ V := Iff.rfl

/-- Periodic shadowing property of `T : X →L[𝕜] X`. -/
def HasPeriodicShadowingTVS (T : X →L[𝕜] X) : Prop :=
  ∀ V ∈ 𝓝 (0 : X), ∃ U ∈ 𝓝 (0 : X), ∀ x : ℕ → X,
    (∃ k ≥ 1, Function.Periodic x k) → (∀ j : ℕ, T (x j) - x (j + 1) ∈ U) →
      ∃ a ∈ Function.periodicPts T, ∀ j : ℕ, x j - (T ^ j) a ∈ V

/-- Propositional equality unfolding `HasPeriodicShadowingTVS`. -/
lemma hasPeriodicShadowingTVS_def (T : X →L[𝕜] X) :
    HasPeriodicShadowingTVS T =
      (∀ V ∈ 𝓝 (0 : X), ∃ U ∈ 𝓝 (0 : X), ∀ x : ℕ → X,
        (∃ k ≥ 1, Function.Periodic x k) → (∀ j : ℕ, T (x j) - x (j + 1) ∈ U) →
          ∃ a ∈ Function.periodicPts T, ∀ j : ℕ, x j - (T ^ j) a ∈ V) := rfl

/-- Equivalence characterizing `HasPeriodicShadowingTVS`. -/
@[simp, grind =]
lemma hasPeriodicShadowingTVS_iff {T : X →L[𝕜] X} :
    HasPeriodicShadowingTVS T ↔
      ∀ V ∈ 𝓝 (0 : X), ∃ U ∈ 𝓝 (0 : X), ∀ x : ℕ → X,
        (∃ k ≥ 1, Function.Periodic x k) → (∀ j : ℕ, T (x j) - x (j + 1) ∈ U) →
          ∃ a ∈ Function.periodicPts T, ∀ j : ℕ, x j - (T ^ j) a ∈ V := Iff.rfl

/-- Strict periodic shadowing property of `T : X →L[𝕜] X`. -/
def HasStrictPeriodicShadowingTVS (T : X →L[𝕜] X) : Prop :=
  ∀ V ∈ 𝓝 (0 : X), ∃ U ∈ 𝓝 (0 : X), ∀ (k : ℕ) (x : ℕ → X),
    1 ≤ k → Function.Periodic x k → (∀ j : ℕ, T (x j) - x (j + 1) ∈ U) →
      ∃ a : X, (T ^ k) a = a ∧ ∀ j : ℕ, x j - (T ^ j) a ∈ V

/-- Propositional equality unfolding `HasStrictPeriodicShadowingTVS`. -/
lemma hasStrictPeriodicShadowingTVS_def (T : X →L[𝕜] X) :
    HasStrictPeriodicShadowingTVS T =
      (∀ V ∈ 𝓝 (0 : X), ∃ U ∈ 𝓝 (0 : X), ∀ (k : ℕ) (x : ℕ → X),
        1 ≤ k → Function.Periodic x k → (∀ j : ℕ, T (x j) - x (j + 1) ∈ U) →
          ∃ a : X, (T ^ k) a = a ∧ ∀ j : ℕ, x j - (T ^ j) a ∈ V) := rfl

/-- Equivalence characterizing `HasStrictPeriodicShadowingTVS`. -/
@[simp, grind =]
lemma hasStrictPeriodicShadowingTVS_iff {T : X →L[𝕜] X} :
    HasStrictPeriodicShadowingTVS T ↔
      ∀ V ∈ 𝓝 (0 : X), ∃ U ∈ 𝓝 (0 : X), ∀ (k : ℕ) (x : ℕ → X),
        1 ≤ k → Function.Periodic x k → (∀ j : ℕ, T (x j) - x (j + 1) ∈ U) →
          ∃ a : X, (T ^ k) a = a ∧ ∀ j : ℕ, x j - (T ^ j) a ∈ V := Iff.rfl

/-- Strict periodic shadowing implies periodic shadowing. -/
theorem HasStrictPeriodicShadowingTVS.hasPeriodicShadowingTVS {T : X →L[𝕜] X}
    (h : HasStrictPeriodicShadowingTVS T) : HasPeriodicShadowingTVS T := by
  intro V hV
  obtain ⟨U, hU, hshad⟩ := h V hV
  refine ⟨U, hU, fun x ⟨k, hk, hper⟩ hx ↦ ?_⟩
  obtain ⟨a, ha_per, ha⟩ := hshad k x hk hper hx
  refine ⟨a, ⟨k, hk, ?_⟩, ha⟩
  change (⇑T)^[k] a = a
  rwa [← Dynamics.clm_pow_apply_eq_iterate]

/-- Two-sided shadowing of `T : X ≃L[𝕜] X` implies positive shadowing of `(T : X →L[𝕜] X)`. -/
theorem HasShadowingTVS.hasPositiveShadowingTVS {T : X ≃L[𝕜] X} (h : HasShadowingTVS T) :
    HasPositiveShadowingTVS (T : X →L[𝕜] X) := by
  intro V hV
  obtain ⟨U, hU, hshad⟩ := h V hV
  have h0U : (0 : X) ∈ U := mem_of_mem_nhds hU
  refine ⟨U, hU, fun x hx ↦ ?_⟩
  let x' : ℤ → X := fun j ↦ match j with
    | Int.ofNat n => x n
    | Int.negSucc m => (T.symm ^ (m + 1)) (x 0)
  have hx' : ∀ j : ℤ, T (x' j) - x' (j + 1) ∈ U := by
    intro j
    cases j with
    | ofNat n =>
      have hj1 : Int.ofNat n + 1 = Int.ofNat (n + 1) := rfl
      rw [hj1]; exact hx n
    | negSucc m =>
      cases m with
      | zero =>
        have hj1 : Int.negSucc 0 + 1 = Int.ofNat 0 := rfl
        rw [hj1]
        change T ((T.symm ^ 1) (x 0)) - x 0 ∈ U
        simpa using h0U
      | succ r =>
        have hj1 : Int.negSucc (r + 1) + 1 = Int.negSucc r := rfl
        rw [hj1]
        have hstep : T ((T.symm ^ (r + 2)) (x 0)) = (T.symm ^ (r + 1)) (x 0) := by
          rw [pow_succ', cle_mul_apply, T.apply_symm_apply]
        change T ((T.symm ^ (r + 2)) (x 0)) - (T.symm ^ (r + 1)) (x 0) ∈ U
        rw [hstep, sub_self]; exact h0U
  obtain ⟨a, ha⟩ := hshad x' hx'
  refine ⟨a, fun n ↦ ?_⟩
  have hn := ha (n : ℤ)
  rwa [zpow_natCast, Dynamics.cle_pow_apply_eq_clm_pow_apply] at hn

/-- Positive shadowing implies finite shadowing. -/
theorem HasPositiveShadowingTVS.hasFiniteShadowingTVS {T : X →L[𝕜] X}
    (h : HasPositiveShadowingTVS T) : HasFiniteShadowingTVS T := by
  intro V hV
  obtain ⟨U, hU, hshad⟩ := h V hV
  have h0U : (0 : X) ∈ U := mem_of_mem_nhds hU
  refine ⟨U, hU, fun k x ⟨_, hchain⟩ ↦ ?_⟩
  let x' : ℕ → X := fun j ↦ if j ≤ k then x j else (T ^ (j - k)) (x k)
  have hx' : ∀ j : ℕ, T (x' j) - x' (j + 1) ∈ U := by
    intro j
    by_cases hj : j < k
    · have hj1 : j + 1 ≤ k := hj
      simp only [x', Nat.le_of_lt hj, hj1, ↓reduceIte]
      exact hchain j hj
    · by_cases hjk : j = k
      · subst hjk
        have hk1 : ¬ j + 1 ≤ j := by omega
        simp only [x', le_rfl, hk1, ↓reduceIte, Nat.add_sub_cancel_left, pow_one, sub_self]
        exact h0U
      · have hj_not : ¬ j ≤ k := by omega
        have hj1_not : ¬ j + 1 ≤ k := by omega
        have hsub : j + 1 - k = (j - k) + 1 := by omega
        simp only [x', hj_not, hj1_not, ↓reduceIte, hsub]
        have hpow : (T ^ ((j - k) + 1)) (x k) = T ((T ^ (j - k)) (x k)) := by
          rw [pow_succ', clm_mul_apply]
        rw [hpow, sub_self]; exact h0U
  obtain ⟨a, ha⟩ := hshad x' hx'
  exact ⟨a, fun j hj ↦ by simpa only [x', hj, ↓reduceIte] using ha j⟩

private lemma chain_mod_ext {T : X →L[𝕜] X} {U : Set X} {k : ℕ} {x : ℕ → X}
    (hcyc : IsTVSCycle T U k x) (j : ℕ) :
    T (x (j % k)) - x ((j + 1) % k) ∈ U := by
  obtain ⟨⟨hk, hchain⟩, hxk⟩ := hcyc
  have hr_lt : j % k < k := Nat.mod_lt j hk
  by_cases hr1 : j % k + 1 < k
  · have hj_eq : j + 1 = (j % k + 1) + k * (j / k) := by
      have hdiv := Nat.mod_add_div j k
      omega
    have hmod : (j + 1) % k = j % k + 1 := by
      rw [hj_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1]
    rw [hmod]
    exact hchain (j % k) hr_lt
  · have hr_eq : j % k + 1 = k := by omega
    have hmod : (j + 1) % k = 0 := by
      have hdvd : k ∣ j + 1 := ⟨j / k + 1, by
        have hdiv := Nat.mod_add_div j k
        calc j + 1 = (j % k + 1) + k * (j / k) := by omega
          _ = k + k * (j / k) := by rw [hr_eq]
          _ = k * (j / k + 1) := by ring⟩
      exact Nat.mod_eq_zero_of_dvd hdvd
    have h0_eq : x 0 = x (j % k + 1) := by rw [hr_eq, hxk]
    rw [hmod, h0_eq]
    exact hchain (j % k) hr_lt

/-- Cycle characterization of `HasStrictPeriodicShadowingTVS`: strict periodic shadowing holds if
and only if every `U`-cycle `(x_j)_{j=0}^k` is `V`-shadowed on `{0, …, k}` by `a` with
`(T ^ k) a = a`. -/
theorem hasStrictPeriodicShadowingTVS_iff_cycle (T : X →L[𝕜] X) :
    HasStrictPeriodicShadowingTVS T ↔
      ∀ V ∈ 𝓝 (0 : X), ∃ U ∈ 𝓝 (0 : X), ∀ (k : ℕ) (x : ℕ → X),
        IsTVSCycle T U k x → ∃ a : X, (T ^ k) a = a ∧ ∀ j ≤ k, x j - (T ^ j) a ∈ V := by
  refine ⟨fun h V hV ↦ ?_, fun h V hV ↦ ?_⟩
  · obtain ⟨U, hU, hshad⟩ := h V hV
    refine ⟨U, hU, fun k x hcyc ↦ ?_⟩
    obtain ⟨⟨hk, hch⟩, hxk⟩ := hcyc
    obtain ⟨a, ha_per, ha⟩ := hshad k (fun j ↦ x (j % k)) hk
      (fun j ↦ by simp [Nat.add_mod_right]) (fun j ↦ chain_mod_ext ⟨⟨hk, hch⟩, hxk⟩ j)
    refine ⟨a, ha_per, fun j hj ↦ ?_⟩
    by_cases hjk : j < k
    · simpa [Nat.mod_eq_of_lt hjk] using ha j
    · have hj_eq : j = k := by omega
      subst hj_eq
      have ha0 := ha 0
      simp only [Nat.zero_mod, pow_zero, one_apply_eq_self] at ha0
      rwa [hxk, ha_per]
  · obtain ⟨U, hU, hshad⟩ := h V hV
    refine ⟨U, hU, fun k x hk hper hx ↦ ?_⟩
    have hcyc : IsTVSCycle T U k x := ⟨⟨hk, fun j _ ↦ hx j⟩, hper.eq⟩
    obtain ⟨a, ha_per, ha⟩ := hshad k x hcyc
    refine ⟨a, ha_per, fun j ↦ ?_⟩
    have hx_mod : x j = x (j % k) := periodic_iterate_add_mul_mod hper j
    have hper_a : Function.Periodic (fun n ↦ (T ^ n) a) k := fun n ↦ by
      change (T ^ (n + k)) a = (T ^ n) a
      rw [pow_add, clm_mul_apply, ha_per]
    have ha_mod : (T ^ j) a = (T ^ (j % k)) a := periodic_iterate_add_mul_mod hper_a j
    rw [hx_mod, ha_mod]
    exact ha (j % k) (le_of_lt (Nat.mod_lt j hk))

/-- Under `HasPeriodicShadowingTVS T`, every `U`-cycle `(x_j)_{j=0}^k` has its `k`-periodic
extension `j ↦ x (j % k)` `V`-shadowed by a periodic point `a ∈ Function.periodicPts T`. -/
theorem HasPeriodicShadowingTVS.exists_periodicPt_of_cycle {T : X →L[𝕜] X}
    (h : HasPeriodicShadowingTVS T) {V : Set X} (hV : V ∈ 𝓝 (0 : X)) :
    ∃ U ∈ 𝓝 (0 : X), ∀ (k : ℕ) (x : ℕ → X), IsTVSCycle T U k x →
      ∃ a ∈ Function.periodicPts T,
        (∀ j : ℕ, x (j % k) - (T ^ j) a ∈ V) ∧ ∀ j < k, x j - (T ^ j) a ∈ V := by
  obtain ⟨U, hU, hshad⟩ := h V hV
  refine ⟨U, hU, fun k x hcyc ↦ ?_⟩
  obtain ⟨⟨hk, hch⟩, hxk⟩ := hcyc
  obtain ⟨a, ha_per, ha⟩ := hshad (fun j ↦ x (j % k)) ⟨k, hk, fun j ↦ by simp [Nat.add_mod_right]⟩
    (fun j ↦ chain_mod_ext ⟨⟨hk, hch⟩, hxk⟩ j)
  exact ⟨a, ha_per, ha, fun j hj ↦ by simpa [Nat.mod_eq_of_lt hj] using ha j⟩

end TVSShadowingDefs


end Papers.arxiv_2403_02843
