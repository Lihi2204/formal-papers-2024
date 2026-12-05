module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junfeng Liu, "On Invariant subspace for
   hyponormal operators", arXiv:2401.16201, https://arxiv.org/abs/2401.16201. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormaloidOperator.Basic
public import PaperLib.Analysis.SubnormalOperator.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Semisimple
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Definitions and Preliminary Operator Hierarchy

This module defines the operator-theoretic predicates discussed in Section 1 and Section 2 of
Junfeng Liu, *On Invariant subspace for hyponormal operators* (`arXiv:2401.16201`), built on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, and establishes the preliminary
implications between invariant/hyperinvariant subspaces and normal, subnormal, hyponormal, and
`M`-hyponormal operators.

## Main declarations

* `Papers.arxiv_2401_16201.IsInvariantSubspace`: Closed subspace invariant under a bounded
  linear operator `T`.
* `Papers.arxiv_2401_16201.HasNontrivialInvariantSubspace`: Existence of a nontrivial closed
  invariant subspace (`⊥ ≠ M ∧ M ≠ ⊤`).
* `Papers.arxiv_2401_16201.IsHyperinvariantSubspace`: Closed subspace invariant under every
  bounded linear operator commuting with `T`.
* `Papers.arxiv_2401_16201.HasNontrivialHyperinvariantSubspace`: Existence of a nontrivial closed
  hyperinvariant subspace.
* `Papers.arxiv_2401_16201.IsMHyponormal`: `M`-hyponormality
  (`∃ C > 0, ∀ c x, ‖(T - c • 1).adjoint x‖ ≤ C * ‖(T - c • 1) x‖`).
* `Papers.arxiv_2401_16201.IsUpperTriangularBlockOp`: Upper triangularity of a bounded block
  operator on an `n`-fold Hilbert direct sum `PiLp 2 Hᵢ`.
* `Papers.arxiv_2401_16201.MecheriTheorem38Claim` and
  `Papers.arxiv_2401_16201.MecheriCorollary312Claim`: Formal statements of Theorem 3.8 and
  Corollary 3.12 from Mecheri (2022) quoted in `main.tex:102-130`.
* `Papers.arxiv_2401_16201.HasNontrivialHyperinvariantSubspace.hasNontrivialInvariantSubspace`:
  Every operator with a nontrivial hyperinvariant subspace has a nontrivial invariant subspace.
* `Papers.arxiv_2401_16201.ContinuousLinearMap.IsHyponormal.isMHyponormal`,
  `Papers.arxiv_2401_16201.isMHyponormal_of_isStarNormal`, and
  `Papers.arxiv_2401_16201.isMHyponormal_of_isSubnormal`: Operator class
  inclusions cited in `main.tex:81-83, 121-122`.

## Source correspondence

* `main.tex:73-96` (Section 1, Introduction and Preliminary).
* `main.tex:98-144` (Section 2, Main Results: Theorem 3.8
  `\label{23t1}`, Corollary 3.12, Case 1 `\label{23c1}`, Case 2 `\label{23c2}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_16201

open ContinuousLinearMap Submodule
open scoped InnerProductSpace

section Subspaces

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A closed `𝕜`-subspace `M` of `X` is *invariant* under `T : X →L[𝕜] X` if `T x ∈ M` for all
`x ∈ M` (equivalently `M ∈ Module.End.invtSubmodule (T : Module.End 𝕜 X)`). -/
@[expose] def IsInvariantSubspace (T : X →L[𝕜] X) (M : Submodule 𝕜 X) : Prop :=
  IsClosed (M : Set X) ∧ ∀ x ∈ M, T x ∈ M

/-- Unfolding lemma for `IsInvariantSubspace`. -/
theorem isInvariantSubspace_def (T : X →L[𝕜] X) (M : Submodule 𝕜 X) :
    IsInvariantSubspace T M = (IsClosed (M : Set X) ∧ ∀ x ∈ M, T x ∈ M) :=
  rfl

/-- Characterization of `IsInvariantSubspace` via closedness and pointwise invariance. -/
@[simp, grind =]
theorem isInvariantSubspace_iff (T : X →L[𝕜] X) (M : Submodule 𝕜 X) :
    IsInvariantSubspace T M ↔ IsClosed (M : Set X) ∧ ∀ x ∈ M, T x ∈ M :=
  Iff.rfl

/-- Characterization of `IsInvariantSubspace` via `Module.End.invtSubmodule`. -/
theorem isInvariantSubspace_iff_mem_invtSubmodule (T : X →L[𝕜] X) (M : Submodule 𝕜 X) :
    IsInvariantSubspace T M ↔
      IsClosed (M : Set X) ∧ M ∈ Module.End.invtSubmodule (T : Module.End 𝕜 X) :=
  Iff.rfl

/-- `T : X →L[𝕜] X` has a *nontrivial invariant subspace* if there exists a closed invariant
subspace `M` with `⊥ ≠ M` and `M ≠ ⊤`. -/
@[expose] def HasNontrivialInvariantSubspace (T : X →L[𝕜] X) : Prop :=
  ∃ M : Submodule 𝕜 X, M.IsNontrivial ∧ IsInvariantSubspace T M

/-- Unfolding lemma for `HasNontrivialInvariantSubspace`. -/
theorem hasNontrivialInvariantSubspace_def (T : X →L[𝕜] X) :
    HasNontrivialInvariantSubspace T =
      ∃ M : Submodule 𝕜 X, M.IsNontrivial ∧ IsInvariantSubspace T M :=
  rfl

/-- Characterization of `HasNontrivialInvariantSubspace`. -/
@[simp, grind =]
theorem hasNontrivialInvariantSubspace_iff (T : X →L[𝕜] X) :
    HasNontrivialInvariantSubspace T ↔
      ∃ M : Submodule 𝕜 X, M.IsNontrivial ∧ IsInvariantSubspace T M :=
  Iff.rfl

/-- A closed `𝕜`-subspace `M` of `X` is *hyperinvariant* under `T : X →L[𝕜] X` if `M` is
invariant under every bounded linear operator `S : X →L[𝕜] X` commuting with `T`. -/
@[expose] def IsHyperinvariantSubspace (T : X →L[𝕜] X) (M : Submodule 𝕜 X) : Prop :=
  IsClosed (M : Set X) ∧ ∀ S : X →L[𝕜] X, Commute S T → ∀ x ∈ M, S x ∈ M

/-- Unfolding lemma for `IsHyperinvariantSubspace`. -/
theorem isHyperinvariantSubspace_def (T : X →L[𝕜] X) (M : Submodule 𝕜 X) :
    IsHyperinvariantSubspace T M =
      (IsClosed (M : Set X) ∧ ∀ S : X →L[𝕜] X, Commute S T → ∀ x ∈ M, S x ∈ M) :=
  rfl

/-- Characterization of `IsHyperinvariantSubspace`. -/
@[simp, grind =]
theorem isHyperinvariantSubspace_iff (T : X →L[𝕜] X) (M : Submodule 𝕜 X) :
    IsHyperinvariantSubspace T M ↔
      IsClosed (M : Set X) ∧ ∀ S : X →L[𝕜] X, Commute S T → ∀ x ∈ M, S x ∈ M :=
  Iff.rfl

/-- `T : X →L[𝕜] X` has a *nontrivial hyperinvariant subspace* if there exists a closed
hyperinvariant subspace `M` with `⊥ ≠ M` and `M ≠ ⊤`. -/
@[expose] def HasNontrivialHyperinvariantSubspace (T : X →L[𝕜] X) : Prop :=
  ∃ M : Submodule 𝕜 X, M.IsNontrivial ∧ IsHyperinvariantSubspace T M

/-- Unfolding lemma for `HasNontrivialHyperinvariantSubspace`. -/
theorem hasNontrivialHyperinvariantSubspace_def (T : X →L[𝕜] X) :
    HasNontrivialHyperinvariantSubspace T =
      ∃ M : Submodule 𝕜 X, M.IsNontrivial ∧ IsHyperinvariantSubspace T M :=
  rfl

/-- Characterization of `HasNontrivialHyperinvariantSubspace`. -/
@[simp, grind =]
theorem hasNontrivialHyperinvariantSubspace_iff (T : X →L[𝕜] X) :
    HasNontrivialHyperinvariantSubspace T ↔
      ∃ M : Submodule 𝕜 X, M.IsNontrivial ∧ IsHyperinvariantSubspace T M :=
  Iff.rfl

/-- Every hyperinvariant subspace of `T` is an invariant subspace of `T` (since `T` commutes with
itself). -/
theorem IsHyperinvariantSubspace.isInvariantSubspace {T : X →L[𝕜] X} {M : Submodule 𝕜 X}
    (hM : IsHyperinvariantSubspace T M) : IsInvariantSubspace T M :=
  ⟨hM.1, hM.2 T (Commute.refl T)⟩

/-- If an operator has a nontrivial hyperinvariant subspace, then it has a nontrivial invariant
subspace (`main.tex:81-82`). -/
theorem HasNontrivialHyperinvariantSubspace.hasNontrivialInvariantSubspace {T : X →L[𝕜] X}
    (hT : HasNontrivialHyperinvariantSubspace T) : HasNontrivialInvariantSubspace T := by
  rcases hT with ⟨M, hM_nt, hM_hyp⟩
  exact ⟨M, hM_nt, hM_hyp.isInvariantSubspace⟩

end Subspaces

section ScalarHyperinvariant

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A scalar multiple of the identity has no nontrivial hyperinvariant subspace
(`main.tex:58-60`). -/
theorem not_hasNontrivialHyperinvariantSubspace_smul_one (c : 𝕜) :
    ¬ HasNontrivialHyperinvariantSubspace (c • (1 : X →L[𝕜] X)) := by
  rintro ⟨M, hM_nt, -, hM_hyp⟩
  rcases (Submodule.ne_bot_iff M).mp hM_nt.ne_bot with ⟨x, hxM, hx0⟩
  have hne_top : ∃ y : X, y ∉ M := by
    by_contra! hall
    exact hM_nt.ne_top (eq_top_iff.mpr fun y _ ↦ hall y)
  rcases hne_top with ⟨y, hyM⟩
  obtain ⟨g, -, hgx⟩ := exists_dual_vector 𝕜 x (norm_ne_zero_iff.mpr hx0)
  let f : StrongDual 𝕜 X := ((‖x‖ : 𝕜)⁻¹) • g
  have hfx : f x = 1 := by
    simp only [f, smul_apply, hgx, smul_eq_mul]
    have hnorm : (‖x‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx0
    exact inv_mul_cancel₀ hnorm
  let S : X →L[𝕜] X := f.smulRight y
  have hcomm : Commute S (c • (1 : X →L[𝕜] X)) := by
    ext z
    simp [S, smul_smul]
  have hy_in : y ∈ M := by
    have hSx : S x ∈ M := hM_hyp S hcomm x hxM
    simpa [S, hfx] using hSx
  exact hyM hy_in

end ScalarHyperinvariant

section OperatorClasses

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A bounded operator `T : H →L[𝕜] H` on a Hilbert space is *`M`-hyponormal* if there exists a
constant `C > 0` such that `‖(T - c • 1).adjoint x‖ ≤ C * ‖(T - c • 1) x‖` for all scalars
`c : 𝕜` and vectors `x ∈ H` (Fong 1979; Mecheri 2022, quoted in
`main.tex:118-130`). -/
@[expose] def IsMHyponormal (T : H →L[𝕜] H) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (c : 𝕜) (x : H),
    ‖(T - c • (1 : H →L[𝕜] H)).adjoint x‖ ≤ C * ‖(T - c • (1 : H →L[𝕜] H)) x‖

/-- Unfolding lemma for `IsMHyponormal`. -/
theorem isMHyponormal_def (T : H →L[𝕜] H) :
    IsMHyponormal T = ∃ C : ℝ, 0 < C ∧ ∀ (c : 𝕜) (x : H),
      ‖(T - c • (1 : H →L[𝕜] H)).adjoint x‖ ≤ C * ‖(T - c • (1 : H →L[𝕜] H)) x‖ :=
  rfl

/-- Characterization of `IsMHyponormal`. -/
@[simp, grind =]
theorem isMHyponormal_iff (T : H →L[𝕜] H) :
    IsMHyponormal T ↔ ∃ C : ℝ, 0 < C ∧ ∀ (c : 𝕜) (x : H),
      ‖(T - c • (1 : H →L[𝕜] H)).adjoint x‖ ≤ C * ‖(T - c • (1 : H →L[𝕜] H)) x‖ :=
  Iff.rfl

private lemma isHyponormal_sub_smul_one {T : H →L[𝕜] H} (hT : T.IsHyponormal) (c : 𝕜) :
    (T - c • (1 : H →L[𝕜] H)).IsHyponormal := by
  rw [ContinuousLinearMap.isHyponormal_iff_norm_adjoint_le] at hT ⊢
  intro x
  have hadj : (T - c • (1 : H →L[𝕜] H)).adjoint x = T.adjoint x - star c • x := by
    simp [← ContinuousLinearMap.star_eq_adjoint]
  have hsub : (T - c • (1 : H →L[𝕜] H)) x = T x - c • x := by
    simp
  rw [hadj, hsub, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    @norm_sub_sq 𝕜, @norm_sub_sq 𝕜]
  have hnorm_sq : ‖T.adjoint x‖ ^ 2 ≤ ‖T x‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hT x)
  have hsmul_sq : ‖star c • x‖ ^ 2 = ‖c • x‖ ^ 2 := by
    simp [norm_smul]
  have hre : RCLike.re ⟪T.adjoint x, star c • x⟫_𝕜 = RCLike.re ⟪T x, c • x⟫_𝕜 := by
    rw [inner_smul_right, inner_smul_right, adjoint_inner_left, ← inner_conj_symm (T x) x]
    simp only [RCLike.mul_re, RCLike.star_def, RCLike.conj_re, RCLike.conj_im]
    ring
  linarith

/-- Every hyponormal operator is `M`-hyponormal (`main.tex:122`). -/
theorem ContinuousLinearMap.IsHyponormal.isMHyponormal {T : H →L[𝕜] H} (hT : T.IsHyponormal) :
    IsMHyponormal T := by
  refine ⟨1, zero_lt_one, fun c x ↦ ?_⟩
  simpa using (isHyponormal_iff_norm_adjoint_le (T - c • (1 : H →L[𝕜] H))).mp
    (isHyponormal_sub_smul_one hT c) x

/-- Every normal operator is hyponormal (`main.tex:82, 121-122`). -/
theorem isHyponormal_of_isStarNormal {T : H →L[𝕜] H} (hT : IsStarNormal T) : T.IsHyponormal :=
  hT.isQuasinormal.isHyponormal

/-- Every normal operator is `M`-hyponormal (`main.tex:121-122`). -/
theorem isMHyponormal_of_isStarNormal {T : H →L[𝕜] H} (hT : IsStarNormal T) : IsMHyponormal T :=
  ContinuousLinearMap.IsHyponormal.isMHyponormal (isHyponormal_of_isStarNormal hT)

/-- Every subnormal operator on a complex Hilbert space is `M`-hyponormal
(`main.tex:121-122`). -/
theorem isMHyponormal_of_isSubnormal {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {T : H' →L[ℂ] H'} (hT : T.IsSubnormal) :
    IsMHyponormal T :=
  ContinuousLinearMap.IsHyponormal.isMHyponormal (ContinuousLinearMap.IsSubnormal.isHyponormal hT)

/-- Any `M`-hyponormal operator satisfies `ker T ≤ ker (T.adjoint)`. -/
theorem IsMHyponormal.ker_le_ker_adjoint {T : H →L[𝕜] H} (hT : IsMHyponormal T) :
    LinearMap.ker (T : H →ₗ[𝕜] H) ≤ LinearMap.ker (T.adjoint : H →ₗ[𝕜] H) := by
  rcases hT with ⟨C, -, hC⟩
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  change T x = 0 at hx
  have hle : ‖T.adjoint x‖ ≤ 0 := by
    have h0 := hC 0 x
    simp only [zero_smul, sub_zero] at h0
    rw [hx, norm_zero, mul_zero] at h0
    exact h0
  exact norm_le_zero_iff.mp hle

end OperatorClasses

section BlockOperators

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A bounded operator `T` on an `n`-fold `L²` direct sum `PiLp 2 Hᵢ` is *upper triangular* if
every strictly lower-triangular block `(i, j)` with `j < i` vanishes (`main.tex:105-117`). -/
@[expose] def IsUpperTriangularBlockOp {n : ℕ} {Hᵢ : Fin n → Type*}
    [∀ i, NormedAddCommGroup (Hᵢ i)] [∀ i, InnerProductSpace 𝕜 (Hᵢ i)]
    (T : PiLp 2 Hᵢ →L[𝕜] PiLp 2 Hᵢ) : Prop :=
  ∀ (i j : Fin n), j < i → ∀ v : Hᵢ j, T (PiLp.single 2 j v) i = 0

/-- Unfolding lemma for `IsUpperTriangularBlockOp`. -/
theorem isUpperTriangularBlockOp_def {n : ℕ} {Hᵢ : Fin n → Type*}
    [∀ i, NormedAddCommGroup (Hᵢ i)] [∀ i, InnerProductSpace 𝕜 (Hᵢ i)]
    (T : PiLp 2 Hᵢ →L[𝕜] PiLp 2 Hᵢ) :
    IsUpperTriangularBlockOp T =
      ∀ (i j : Fin n), j < i → ∀ v : Hᵢ j, T (PiLp.single 2 j v) i = 0 :=
  rfl

/-- Characterization of `IsUpperTriangularBlockOp`. -/
@[simp, grind =]
theorem isUpperTriangularBlockOp_iff {n : ℕ} {Hᵢ : Fin n → Type*}
    [∀ i, NormedAddCommGroup (Hᵢ i)] [∀ i, InnerProductSpace 𝕜 (Hᵢ i)]
    (T : PiLp 2 Hᵢ →L[𝕜] PiLp 2 Hᵢ) :
    IsUpperTriangularBlockOp T ↔
      ∀ (i j : Fin n), j < i → ∀ v : Hᵢ j, T (PiLp.single 2 j v) i = 0 :=
  Iff.rfl

/-- Statement of Theorem 3.8 of Mecheri (2022) quoted in `main.tex:102-119`.
Note: `arXiv:2401.16201` demonstrates that Mecheri's published proof contains two invalid steps
(Error 1 and Queries 1), leaving this claim unproved. -/
@[expose] def MecheriTheorem38Claim.{u} : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (Hᵢ : Fin n → Type u)
    [∀ i, NormedAddCommGroup (Hᵢ i)] [∀ i, InnerProductSpace ℂ (Hᵢ i)] [∀ i, CompleteSpace (Hᵢ i)]
    (T : PiLp 2 Hᵢ →L[ℂ] PiLp 2 Hᵢ)
    (T₁₁ : Hᵢ ⟨0, by omega⟩ →L[ℂ] Hᵢ ⟨0, by omega⟩)
    (Tₙₙ : Hᵢ ⟨n - 1, by omega⟩ →L[ℂ] Hᵢ ⟨n - 1, by omega⟩),
    ¬ T.IsScalarOperator →
    IsUpperTriangularBlockOp T →
    (∀ v : Hᵢ ⟨0, by omega⟩, T (PiLp.single 2 ⟨0, by omega⟩ v) ⟨0, by omega⟩ = T₁₁ v) →
    (∀ v : Hᵢ ⟨n - 1, by omega⟩,
      T (PiLp.single 2 ⟨n - 1, by omega⟩ v) ⟨n - 1, by omega⟩ = Tₙₙ v) →
    IsMHyponormal T₁₁ →
    IsMHyponormal Tₙₙ →
    HasNontrivialHyperinvariantSubspace T

/-- Statement of Corollary 3.12 of Mecheri (2022) quoted in `main.tex:125-130`.
Note: `arXiv:2401.16201` observes that this implies the open hyperinvariant subspace problem for
hyponormal and subnormal operators and remains open because Mecheri's proof of Theorem 3.8 fails. -/
@[expose] def MecheriCorollary312Claim.{u} : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H),
    ¬ T.IsScalarOperator →
    IsMHyponormal T →
    HasNontrivialHyperinvariantSubspace T

/-- Abstract implication (`main.tex:59-60`): if `MecheriCorollary312Claim` holds, then every
hyponormal operator on a complex Hilbert space admitting a nontrivial subspace has a nontrivial
invariant subspace. -/
theorem MecheriCorollary312Claim.hyponormal_hasNontrivialInvariantSubspace.{u}
    (hClaim : MecheriCorollary312Claim.{u})
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hdim : ∃ M : Submodule ℂ H, M.IsNontrivial)
    {T : H →L[ℂ] H} (hT : T.IsHyponormal) :
    HasNontrivialInvariantSubspace T := by
  by_cases hSc : T.IsScalarOperator
  · rcases hSc with ⟨c, rfl⟩
    rcases hdim with ⟨M, hM_nt⟩
    rcases (Submodule.ne_bot_iff M).mp hM_nt.ne_bot with ⟨x, hxM, hx0⟩
    have hy_ex : ∃ y : H, y ∉ M := by
      by_contra! hall
      exact hM_nt.ne_top (eq_top_iff.mpr fun y _ ↦ hall y)
    rcases hy_ex with ⟨y, hyM⟩
    let L : Submodule ℂ H := Submodule.span ℂ ({x} : Set H)
    have hL_fin : FiniteDimensional ℂ L :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton x)
    have hL_closed : IsClosed (L : Set H) := L.isClosed_of_finiteDimensional
    have hL_ne_bot : ⊥ ≠ L := by
      intro hbot
      have hxL : x ∈ L := Submodule.subset_span (Set.mem_singleton x)
      rw [← hbot, Submodule.mem_bot] at hxL
      exact hx0 hxL
    have hL_ne_top : L ≠ ⊤ := by
      intro htop
      have hyL : y ∈ L := htop ▸ Submodule.mem_top
      rw [Submodule.mem_span_singleton] at hyL
      rcases hyL with ⟨a, rfl⟩
      exact hyM (M.smul_mem a hxM)
    refine ⟨L, ⟨hL_ne_bot, hL_ne_top⟩, hL_closed, fun z hz ↦ ?_⟩
    simpa using L.smul_mem c hz
  · have hM := ContinuousLinearMap.IsHyponormal.isMHyponormal hT
    exact (hClaim H T hSc hM).hasNontrivialInvariantSubspace

/-- Abstract implication (`main.tex:60-61`): if `MecheriCorollary312Claim` holds, then every
non-scalar subnormal operator on a complex Hilbert space has a nontrivial hyperinvariant
subspace. -/
theorem MecheriCorollary312Claim.subnormal_hasNontrivialHyperinvariantSubspace.{u}
    (hClaim : MecheriCorollary312Claim.{u})
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hnSc : ¬ T.IsScalarOperator) (hT : T.IsSubnormal) :
    HasNontrivialHyperinvariantSubspace T :=
  hClaim H T hnSc (isMHyponormal_of_isSubnormal hT)

end BlockOperators

section RankOneOperators

/-- The standard separable complex sequence Hilbert space `ℓ²(ℕ, ℂ)` (`main.tex:165, 371, 591`). -/
abbrev SeqL2 : Type :=
  lp (fun _ : ℕ ↦ ℂ) 2

/-- The orthogonal direct sum `ℓ² ⊕ ⋯ ⊕ ℓ²` of `n` copies of `ℓ²(ℕ, ℂ)` (`main.tex:165-166`). -/
abbrev DirectSumSeqL2 (n : ℕ) : Type :=
  PiLp 2 (fun _ : Fin n ↦ SeqL2)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The bounded rank-one operator `x ↦ ⟪u, x⟫_ℂ • v` on a complex Hilbert space `H`. -/
@[expose] noncomputable def rankOneOp (u v : H) : H →L[ℂ] H :=
  (innerSL ℂ u).smulRight v

/-- Unfolding lemma for `rankOneOp`. -/
theorem rankOneOp_def (u v : H) : rankOneOp u v = (innerSL ℂ u).smulRight v :=
  rfl

/-- Pointwise evaluation of `rankOneOp`. -/
@[simp, grind =]
theorem rankOneOp_apply (u v x : H) : rankOneOp u v x = ⟪u, x⟫_ℂ • v :=
  rfl

/-- Product of two rank-one operators. -/
@[simp]
theorem rankOneOp_mul_rankOneOp (u₁ v₁ u₂ v₂ : H) :
    rankOneOp u₁ v₁ * rankOneOp u₂ v₂ = ⟪u₁, v₂⟫_ℂ • rankOneOp u₂ v₁ := by
  ext x
  simp [rankOneOp_apply, smul_smul, mul_comm]

/-- A rank-one operator `rankOneOp u u` with `⟪u, u⟫_ℂ = 1` is idempotent. -/
theorem rankOneOp_mul_self_of_inner_eq_one {u : H} (hu : ⟪u, u⟫_ℂ = 1) :
    rankOneOp u u * rankOneOp u u = rankOneOp u u := by
  rw [rankOneOp_mul_rankOneOp, hu, one_smul]

/-- A rank-one operator `rankOneOp u v` with `⟪u, v⟫_ℂ = 0` squares to zero. -/
theorem rankOneOp_sq_of_inner_eq_zero {u v : H} (huv : ⟪u, v⟫_ℂ = 0) :
    rankOneOp u v ^ 2 = 0 := by
  rw [sq, rankOneOp_mul_rankOneOp, huv, zero_smul]

/-- A rank-one operator `rankOneOp u v` with `u ≠ 0`, `v ≠ 0`, and `⟪u, v⟫_ℂ = 0` is not a scalar
multiple of the identity. -/
theorem not_isScalarOperator_rankOneOp_of_inner_eq_zero {u v : H} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : ⟪u, v⟫_ℂ = 0) : ¬ (rankOneOp u v).IsScalarOperator := by
  rw [isScalarOperator_iff]
  rintro ⟨α, hα⟩
  have hsq0 : rankOneOp u v ^ 2 = 0 := rankOneOp_sq_of_inner_eq_zero huv
  rw [hα] at hsq0
  have hαu : (α ^ 2) • u = 0 := by
    have := congrArg (fun f : H →L[ℂ] H ↦ f u) hsq0
    simpa [sq, smul_smul] using this
  rcases smul_eq_zero.mp hαu with hα2 | rfl
  · have hα0 : α = 0 := sq_eq_zero_iff.mp hα2
    have h0 : rankOneOp u v u = 0 := by simp [hα, hα0]
    simp only [rankOneOp_apply, smul_eq_zero, inner_self_eq_zero] at h0
    rcases h0 with rfl | rfl
    · exact hu rfl
    · exact hv rfl
  · exact hu rfl

section CompleteRankOne

variable [CompleteSpace H]

/-- The Hilbert-space adjoint of `rankOneOp u v` is `rankOneOp v u`. -/
@[simp]
theorem adjoint_rankOneOp (u v : H) : (rankOneOp u v).adjoint = rankOneOp v u := by
  ext x
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left, rankOneOp_apply, rankOneOp_apply, inner_smul_left, inner_smul_right,
    ← inner_conj_symm x v, mul_comm]

/-- A rank-one operator `rankOneOp u u` with unit vector `⟪u, u⟫_ℂ = 1` is self-adjoint. -/
theorem isSelfAdjoint_rankOneOp (u : H) : IsSelfAdjoint (rankOneOp u u) :=
  adjoint_rankOneOp u u

/-- A rank-one operator `rankOneOp u u` is normal. -/
theorem isStarNormal_rankOneOp (u : H) : IsStarNormal (rankOneOp u u) :=
  (isSelfAdjoint_rankOneOp u).isStarNormal

end CompleteRankOne

/-- For a unit vector `u` (`⟪u, u⟫_ℂ = 1`) with an orthogonal nonzero vector `w` and any
scalar `c : ℂ`, the spectrum of `c • rankOneOp u u` is `{0, c}`. -/
theorem spectrum_smul_rankOneOp_of_inner_eq_one {u w : H} (hu : ⟪u, u⟫_ℂ = 1)
    (huw : ⟪u, w⟫_ℂ = 0) (hw : w ≠ 0) (c : ℂ) :
    spectrum ℂ (c • rankOneOp u u) = {0, c} := by
  have hu_ne : u ≠ 0 := by
    intro h0
    simp [h0] at hu
  have hidem : rankOneOp u u * rankOneOp u u = rankOneOp u u :=
    rankOneOp_mul_self_of_inner_eq_one hu
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    by_contra! hne
    rcases hne with ⟨hz0, hzc⟩
    have hzc' : z - c ≠ 0 := sub_ne_zero.mpr hzc
    let P : H →L[ℂ] H := rankOneOp u u
    let A : H →L[ℂ] H := algebraMap ℂ (H →L[ℂ] H) z - c • P
    let R : H →L[ℂ] H := z⁻¹ • (1 : H →L[ℂ] H) + (c * z⁻¹ * (z - c)⁻¹) • P
    have hPP : ∀ v : H, P (P v) = P v := fun v ↦ congrArg (fun f : H →L[ℂ] H ↦ f v) hidem
    have hAv : ∀ v : H, A v = z • v - c • P v := fun v ↦ by
      simp [A, Algebra.algebraMap_eq_smul_one]
    have hRv : ∀ v : H, R v = z⁻¹ • v + (c * z⁻¹ * (z - c)⁻¹) • P v := fun _ ↦ rfl
    have hAR : A * R = 1 := by
      ext v
      change A (R v) = v
      rw [hRv, hAv, map_add, map_smul, map_smul, hPP]
      have h1 : z • (z⁻¹ • v) = v := by
        rw [smul_smul, mul_inv_cancel₀ hz0, one_smul]
      have h2 :
          z • ((c * z⁻¹ * (z - c)⁻¹) • P v) -
            (c • (z⁻¹ • P v) + c • ((c * z⁻¹ * (z - c)⁻¹) • P v)) = 0 := by
        simp only [smul_smul, ← add_smul, ← sub_smul]
        have hcoeff : z * (c * z⁻¹ * (z - c)⁻¹) - (c * z⁻¹ + c * (c * z⁻¹ * (z - c)⁻¹)) = 0 := by
          calc
            z * (c * z⁻¹ * (z - c)⁻¹) - (c * z⁻¹ + c * (c * z⁻¹ * (z - c)⁻¹))
                = (z - c) * (z - c)⁻¹ * (c * z⁻¹) - c * z⁻¹ := by ring
            _ = 1 * (c * z⁻¹) - c * z⁻¹ := by rw [mul_inv_cancel₀ hzc']
            _ = 0 := by ring
        rw [hcoeff, zero_smul]
      calc
        z • (z⁻¹ • v + (c * z⁻¹ * (z - c)⁻¹) • P v) -
            c • (z⁻¹ • P v + (c * z⁻¹ * (z - c)⁻¹) • P v)
            = z • (z⁻¹ • v) +
                (z • ((c * z⁻¹ * (z - c)⁻¹) • P v) -
                  (c • (z⁻¹ • P v) + c • ((c * z⁻¹ * (z - c)⁻¹) • P v))) := by
              rw [smul_add, smul_add]
              abel
        _ = v + 0 := by rw [h1, h2]
        _ = v := add_zero v
    have hRA : R * A = 1 := by
      ext v
      change R (A v) = v
      rw [hAv, hRv, map_sub, map_smul, map_smul, hPP]
      have h1 : z⁻¹ • (z • v) = v := by
        rw [smul_smul, inv_mul_cancel₀ hz0, one_smul]
      have h2 :
          (c * z⁻¹ * (z - c)⁻¹) • (z • P v - c • P v) - z⁻¹ • (c • P v) = 0 := by
        simp only [smul_smul, ← sub_smul]
        have hcoeff : (c * z⁻¹ * (z - c)⁻¹) * (z - c) - z⁻¹ * c = 0 := by
          calc
            (c * z⁻¹ * (z - c)⁻¹) * (z - c) - z⁻¹ * c
                = (z - c) * (z - c)⁻¹ * (c * z⁻¹) - c * z⁻¹ := by ring
            _ = 1 * (c * z⁻¹) - c * z⁻¹ := by rw [mul_inv_cancel₀ hzc']
            _ = 0 := by ring
        rw [hcoeff, zero_smul]
      calc
        z⁻¹ • (z • v - c • P v) + (c * z⁻¹ * (z - c)⁻¹) • (z • P v - c • P v)
            = z⁻¹ • (z • v) +
                ((c * z⁻¹ * (z - c)⁻¹) • (z • P v - c • P v) - z⁻¹ • (c • P v)) := by
              rw [smul_sub]
              abel
        _ = v + 0 := by rw [h1, h2]
        _ = v := add_zero v
    exact hz ⟨⟨A, R, hAR, hRA⟩, rfl⟩
  · rintro (rfl | hzc_eq)
    · rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff]
      rintro ⟨U, hU⟩
      have hUw : (U : H →L[ℂ] H) w = 0 := by
        rw [hU]
        simp [huw]
      have hw0 : w = 0 := by
        calc
          w = ((U⁻¹ * U : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) w := by simp
          _ = (↑U⁻¹ : H →L[ℂ] H) ((U : H →L[ℂ] H) w) := rfl
          _ = 0 := by simp [hUw]
      exact hw hw0
    · rw [hzc_eq, spectrum.mem_iff]
      rintro ⟨U, hU⟩
      have hUu : (U : H →L[ℂ] H) u = 0 := by
        rw [hU]
        change (c • (1 : H →L[ℂ] H) - c • rankOneOp u u) u = 0
        simp only [sub_apply, smul_apply, one_apply_eq_self, rankOneOp_apply, hu, one_smul,
          sub_self]
      have hu0 : u = 0 := by
        calc
          u = ((U⁻¹ * U : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) u := by simp
          _ = (↑U⁻¹ : H →L[ℂ] H) ((U : H →L[ℂ] H) u) := rfl
          _ = 0 := by simp [hUu]
      exact hu_ne hu0

/-- For orthogonal nonzero vectors `u, v` (`⟪u, v⟫_ℂ = 0`), the spectrum of `rankOneOp u v` is
`{0}`. -/
theorem spectrum_rankOneOp_of_inner_eq_zero {u v : H} (hu : u ≠ 0) (huv : ⟪u, v⟫_ℂ = 0) :
    spectrum ℂ (rankOneOp u v) = {0} := by
  have hsq : rankOneOp u v * rankOneOp u v = 0 := by
    rw [rankOneOp_mul_rankOneOp, huv, zero_smul]
  ext z
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hz
    by_contra hz0
    let T : H →L[ℂ] H := rankOneOp u v
    let A : H →L[ℂ] H := algebraMap ℂ (H →L[ℂ] H) z - T
    let R : H →L[ℂ] H := z⁻¹ • (1 : H →L[ℂ] H) + (z⁻¹ * z⁻¹) • T
    have hTT : ∀ w : H, T (T w) = 0 := fun w ↦ by
      have := congrArg (fun f : H →L[ℂ] H ↦ f w) hsq
      exact this
    have hAw : ∀ w : H, A w = z • w - T w := fun w ↦ by
      simp [A, Algebra.algebraMap_eq_smul_one]
    have hRw : ∀ w : H, R w = z⁻¹ • w + (z⁻¹ * z⁻¹) • T w := fun _ ↦ rfl
    have hAR : A * R = 1 := by
      ext w
      change A (R w) = w
      rw [hRw, hAw, map_add, map_smul, map_smul, hTT, smul_zero]
      have h1 : z • (z⁻¹ • w) = w := by
        rw [smul_smul, mul_inv_cancel₀ hz0, one_smul]
      have h2 : z • ((z⁻¹ * z⁻¹) • T w) - (z⁻¹ • T w + 0) = 0 := by
        rw [add_zero, smul_smul, ← sub_smul]
        have hcoeff : z * (z⁻¹ * z⁻¹) - z⁻¹ = 0 := by
          calc
            z * (z⁻¹ * z⁻¹) - z⁻¹ = (z * z⁻¹) * z⁻¹ - z⁻¹ := by ring
            _ = 1 * z⁻¹ - z⁻¹ := by rw [mul_inv_cancel₀ hz0]
            _ = 0 := by ring
        rw [hcoeff, zero_smul]
      calc
        z • (z⁻¹ • w + (z⁻¹ * z⁻¹) • T w) - (z⁻¹ • T w + 0)
            = z • (z⁻¹ • w) + (z • ((z⁻¹ * z⁻¹) • T w) - (z⁻¹ • T w + 0)) := by
              rw [smul_add]
              abel
        _ = w + 0 := by rw [h1, h2]
        _ = w := add_zero w
    have hRA : R * A = 1 := by
      ext w
      change R (A w) = w
      rw [hAw, hRw, map_sub, map_smul, hTT]
      have h1 : z⁻¹ • (z • w) = w := by
        rw [smul_smul, inv_mul_cancel₀ hz0, one_smul]
      have h2 : (z⁻¹ * z⁻¹) • (z • T w - 0) - z⁻¹ • T w = 0 := by
        rw [sub_zero, smul_smul, ← sub_smul]
        have hcoeff : (z⁻¹ * z⁻¹) * z - z⁻¹ = 0 := by
          calc
            (z⁻¹ * z⁻¹) * z - z⁻¹ = z⁻¹ * (z⁻¹ * z) - z⁻¹ := by ring
            _ = z⁻¹ * 1 - z⁻¹ := by rw [inv_mul_cancel₀ hz0]
            _ = 0 := by ring
        rw [hcoeff, zero_smul]
      calc
        z⁻¹ • (z • w - T w) + (z⁻¹ * z⁻¹) • (z • T w - 0)
            = z⁻¹ • (z • w) + ((z⁻¹ * z⁻¹) • (z • T w - 0) - z⁻¹ • T w) := by
              rw [smul_sub]
              abel
        _ = w + 0 := by rw [h1, h2]
        _ = w := add_zero w
    exact hz ⟨⟨A, R, hAR, hRA⟩, rfl⟩
  · rintro rfl
    rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff]
    rintro ⟨U, hU⟩
    have hU2 : (U : H →L[ℂ] H) * (U : H →L[ℂ] H) = 0 := by
      rw [hU]
      exact hsq
    have hu0 : u = 0 := by
      calc
        u = ((U⁻¹ * (U⁻¹ * (U * U)) : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) u := by simp
        _ = (↑U⁻¹ : H →L[ℂ] H) ((↑U⁻¹ : H →L[ℂ] H) (((U : H →L[ℂ] H) * (U : H →L[ℂ] H)) u)) := rfl
        _ = 0 := by simp [hU2]
    exact hu hu0

end RankOneOperators

end Papers.arxiv_2401_16201
