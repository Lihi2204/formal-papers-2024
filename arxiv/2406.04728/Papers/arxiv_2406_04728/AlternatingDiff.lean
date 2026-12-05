module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Boglárka Gehér, András
   Imolay, László Lovász, Tamás Schwarcz, "Monotonic Decompositions of Submodular Set
   Functions", arXiv:2406.04728, https://arxiv.org/abs/2406.04728, DOI:
   https://doi.org/10.1137/24m1675357. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2406_04728.AlternatingTheory

/-!
# Difference of Infinite-Alternating Set Functions on Finite Domains

This module formalizes Section 4.4 (`\label{sec:infaltdiff}`, Theorem 4.18
`\label{thm:finite_diff-decomp}`) of *Monotonic Decompositions of Submodular Set Functions*
(`arXiv:2406.04728`) inside `namespace Papers.«arxiv-2406.04728»`, including both proofs given in
the paper:

1. **First proof (linear-algebraic matrix inverse)**: the $(2^{|J|} - 1) \times (2^{|J|} - 1)$
   hit-incidence matrix `hitMatrix` ($\mathbf{P}$) and Choquet Möbius inverse matrix
   `choquetInvMatrix` ($\mathbf{N} = \mathbf{P}^{-1}$), the matrix-positivity characterization
   `isInfAlternatingOn_univ_iff_choquetInvMatrix_mulVec_nonneg`, and the canonical positive/negative
   part decomposition `canonicalDiffFst` ($\mathbf{P}((\mathbf{N}\varphi)^+)$) and
   `canonicalDiffSnd` ($\mathbf{P}((\mathbf{N}\varphi)^-)$).
2. **Second proof (uniform hit-indicator shift)**: the clamped uniform shift constant
   `uniformShiftConst` ($\max(0, m)$), `uniformDiffFst`, and `uniformDiffSnd`, together with
   non-vacuous counterexamples on `Fin 2` (`rawUniformShiftConst_fin_two_neg`) and `Fin 1`
   (`rawUniformShiftConst_fin_one_neg`) showing why clamping $m$ at `0` is needed when every
   nontrivial alternating sum of `φ` is strictly negative.

## Main declarations

- `Papers.«arxiv-2406.04728».setFnToVec`, `Papers.«arxiv-2406.04728».vecToSetFn`,
  `Papers.«arxiv-2406.04728».hitMatrix`, `Papers.«arxiv-2406.04728».choquetInvMatrix`,
  `Papers.«arxiv-2406.04728».choquetInvMatrix_mul_hitMatrix`,
  `Papers.«arxiv-2406.04728».hitMatrix_mul_choquetInvMatrix`,
  `Papers.«arxiv-2406.04728».isInfAlternatingOn_univ_iff_choquetInvMatrix_mulVec_nonneg`,
  `Papers.«arxiv-2406.04728».canonicalDiffFst`, `Papers.«arxiv-2406.04728».canonicalDiffSnd`,
  `Papers.«arxiv-2406.04728».canonicalDiff_isInfAlternatingOn_and_isDiffDecompOn`.
- `Papers.«arxiv-2406.04728».rawUniformShiftConst`, `Papers.«arxiv-2406.04728».uniformShiftConst`,
  `Papers.«arxiv-2406.04728».uniformDiffFst`, `Papers.«arxiv-2406.04728».uniformDiffSnd`,
  `Papers.«arxiv-2406.04728».uniformDiff_isInfAlternatingOn_and_isDiffDecompOn`,
  `Papers.«arxiv-2406.04728».exists_isInfAlternatingOn_diff_eq`,
  `Papers.«arxiv-2406.04728».rawUniformShiftConst_fin_two_neg`.

## Source correspondence

Corresponds to Section 4.4 (`\label{sec:infaltdiff}`, `\label{thm:finite_diff-decomp}`, both the
first and second proofs) of `decomposition.tex` (`arXiv:2406.04728`).

## Formalization notes

In the second proof of Theorem 4.18 (`\label{thm:finite_diff-decomp}`, lines 621–629 of
`decomposition.tex`), `m` is defined as the maximum of `V_φ(A₀; A₁, ..., A_k)` over `k ∈ [|J|]` and
pairwise disjoint `A₀, ..., A_k ⊆ J` with `A_i ≠ ∅` for `i ∈ [k]`, and `φ₂` is set to
`m · ∑_{∅ ≠ A ⊆ J} φ_A`. When `φ = ∑_{∅ ≠ A ⊆ J} φ_A` on any nonempty finite ground set `J` (such
as `J = Fin 2` in `rawUniformShiftConst_fin_two_neg`), every term in that maximum is `≤ -1`, so
`m ≤ -1 < 0` and `m · ∑_{∅ ≠ A ⊆ J} φ_A` is strictly decreasing rather than infinite-alternating.
Replacing `m` with `max 0 m` (`uniformShiftConst`) preserves all properties of the second proof.
-/

public section

namespace Papers.arxiv_2406_04728

open MeasureTheory Set Finset
open scoped Function Matrix

section FiniteDiffDecomposition

private lemma sum_nonempty_finset_eq_erase_empty {J : Type*} [Fintype J] [DecidableEq J]
    (f : Finset J → ℝ) :
    (∑ A : {A : Finset J // A.Nonempty}, f A.1) =
      ∑ B ∈ (Finset.univ : Finset (Finset J)).erase ∅, f B :=
  Finset.sum_bij (fun A _ ↦ A.1)
    (fun A _ ↦ Finset.mem_erase.mpr ⟨A.2.ne_empty, Finset.mem_univ A.1⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext heq)
    (fun B hB ↦ ⟨⟨B, Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hB).1⟩,
      Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Restriction of a set function `φ : Set J → ℝ` to the vector of values on nonempty finsets. -/
def setFnToVec {J : Type*} (φ : Set J → ℝ) (X : {X : Finset J // X.Nonempty}) : ℝ :=
  φ (X.1 : Set J)

/-- Definitional unfolding of `setFnToVec`. -/
theorem setFnToVec_def {J : Type*} (φ : Set J → ℝ) (X : {X : Finset J // X.Nonempty}) :
    setFnToVec φ X = φ (X.1 : Set J) := by rfl

@[simp, grind =]
theorem setFnToVec_apply {J : Type*} (φ : Set J → ℝ) (X : {X : Finset J // X.Nonempty}) :
    setFnToVec φ X = φ (X.1 : Set J) := by rfl

section Matrices

/-- The $(2^{|J|} - 1) \times (2^{|J|} - 1)$ hit-incidence matrix $\mathbf{P}$ indexed by nonempty
subsets `{X : Finset J // X.Nonempty}`, with entry `1` if `(X ∩ Y).Nonempty` and `0` otherwise. -/
noncomputable def hitMatrix (J : Type*) :
    Matrix {X : Finset J // X.Nonempty} {X : Finset J // X.Nonempty} ℝ :=
  Matrix.of fun X Y ↦ by classical exact if (X.1 ∩ Y.1).Nonempty then 1 else 0

/-- Definitional unfolding of `hitMatrix`. -/
theorem hitMatrix_def (J : Type*) :
    hitMatrix J = Matrix.of fun X Y : {X : Finset J // X.Nonempty} ↦
      by classical exact if (X.1 ∩ Y.1).Nonempty then (1 : ℝ) else 0 := by rfl

@[simp, grind =]
theorem hitMatrix_apply {J : Type*} (X Y : {X : Finset J // X.Nonempty}) :
    hitMatrix J X Y = (by classical exact if (X.1 ∩ Y.1).Nonempty then 1 else 0) := by rfl

/-- The $(2^{|J|} - 1) \times (2^{|J|} - 1)$ inverse matrix $\mathbf{N}$ indexed by nonempty
subsets `{X : Finset J // X.Nonempty}`, with entry `-(-1 : ℝ) ^ (X ∩ Y).card` when
`X ∪ Y = Finset.univ` and `0` otherwise. -/
noncomputable def choquetInvMatrix (J : Type*) [Fintype J] :
    Matrix {X : Finset J // X.Nonempty} {X : Finset J // X.Nonempty} ℝ :=
  Matrix.of fun X Y ↦
    by classical exact if X.1 ∪ Y.1 = Finset.univ then -(-1 : ℝ) ^ (X.1 ∩ Y.1).card else 0

/-- Definitional unfolding of `choquetInvMatrix`. -/
theorem choquetInvMatrix_def (J : Type*) [Fintype J] :
    choquetInvMatrix J = Matrix.of fun X Y : {X : Finset J // X.Nonempty} ↦
      by classical exact if X.1 ∪ Y.1 = Finset.univ then -(-1 : ℝ) ^ (X.1 ∩ Y.1).card else 0 :=
  by rfl

@[simp, grind =]
theorem choquetInvMatrix_apply {J : Type*} [Fintype J] (X Y : {X : Finset J // X.Nonempty}) :
    choquetInvMatrix J X Y =
      (by classical exact if X.1 ∪ Y.1 = Finset.univ then -(-1 : ℝ) ^ (X.1 ∩ Y.1).card else 0) :=
  by rfl

private lemma transpose_hitMatrix {J : Type*} : (hitMatrix J)ᵀ = hitMatrix J := by
  classical ext X Y; simp [Matrix.transpose_apply, Finset.inter_comm]

end Matrices

section FintypeDomain

variable {J : Type*} [Fintype J]

private lemma transpose_choquetInvMatrix : (choquetInvMatrix J)ᵀ = choquetInvMatrix J := by
  classical ext X Y; simp [Matrix.transpose_apply, Finset.union_comm, Finset.inter_comm]

/-- Left-inverse identity `choquetInvMatrix J * hitMatrix J = 1`. -/
theorem choquetInvMatrix_mul_hitMatrix [DecidableEq J] :
    choquetInvMatrix J * hitMatrix J = 1 := by
  obtain rfl : ‹DecidableEq J› = Classical.decEq J := Subsingleton.elim _ _
  classical
  ext A B; rw [Matrix.mul_apply, Matrix.one_apply]
  have hchoq := choquetCoeff_hitIndicator A.2 B.2
  rw [choquetCoeff_eq_sum_nonempty (hitIndicator_empty_right _) A.2] at hchoq
  have hlhs : (∑ Y : {X : Finset J // X.Nonempty}, choquetInvMatrix J A Y * hitMatrix J Y B) =
      ∑ Y : {X : Finset J // X.Nonempty},
        (if A.1 ∪ Y.1 = Finset.univ then -(-1 : ℝ) ^ (A.1 ∩ Y.1).card else 0) *
          if (Y.1 ∩ B.1).Nonempty then 1 else 0 := by
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    rw [choquetInvMatrix_apply, hitMatrix_apply]
  have hsum :
      (∑ Y : {X : Finset J // X.Nonempty},
        (if A.1 ∪ Y.1 = Finset.univ then -(-1 : ℝ) ^ (A.1 ∩ Y.1).card else 0) *
          if (Y.1 ∩ B.1).Nonempty then 1 else 0) =
        ∑ Y : Finset J with A.1 ∪ Y = Finset.univ ∧ Y.Nonempty,
          (-(-1 : ℝ) ^ (A.1 ∩ Y).card) * hitIndicator (B.1 : Set J) (Y : Set J) := by
    rw [sum_nonempty_finset_eq_erase_empty
      (fun Y ↦ (if A.1 ∪ Y = Finset.univ then -(-1 : ℝ) ^ (A.1 ∩ Y).card else 0) *
        if (Y ∩ B.1).Nonempty then 1 else 0)]
    have heq_s : (Finset.univ : Finset (Finset J)).erase ∅ =
        (Finset.univ : Finset (Finset J)).filter Finset.Nonempty := by
      ext Y; simp [Finset.nonempty_iff_ne_empty]
    rw [heq_s, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    have hiff : ((Y : Set J) ∩ (B.1 : Set J)).Nonempty ↔ (Y ∩ B.1).Nonempty := by
      rw [← Finset.coe_inter, Finset.coe_nonempty]
    simp only [hitIndicator_def, hiff]
    by_cases hne : Y.Nonempty <;> by_cases hu : A.1 ∪ Y = Finset.univ <;>
      by_cases hYB : (Y ∩ B.1).Nonempty <;> simp [hne, hu, hYB]
  rw [hlhs, hsum, hchoq]
  by_cases hAB : A = B
  · subst hAB; simp
  · have hval : B.1 ≠ A.1 := fun h ↦ hAB (Subtype.ext h.symm)
    simp [hAB, hval]

/-- Right-inverse identity `hitMatrix J * choquetInvMatrix J = 1`. -/
theorem hitMatrix_mul_choquetInvMatrix [DecidableEq J] :
    hitMatrix J * choquetInvMatrix J = 1 := by
  have htr : (hitMatrix J * choquetInvMatrix J)ᵀ = 1 := by
    rw [Matrix.transpose_mul, transpose_choquetInvMatrix, transpose_hitMatrix]
    exact choquetInvMatrix_mul_hitMatrix
  simpa using congrArg Matrix.transpose htr

/-- Extension of a vector `v : {X : Finset J // X.Nonempty} → ℝ` to a set function vanishing at
`∅`. -/
noncomputable def vecToSetFn (v : {X : Finset J // X.Nonempty} → ℝ) (S : Set J) : ℝ :=
  by classical exact if h : S.toFinset.Nonempty then v ⟨S.toFinset, h⟩ else 0

/-- Definitional unfolding of `vecToSetFn`. -/
theorem vecToSetFn_def (v : {X : Finset J // X.Nonempty} → ℝ) (S : Set J) :
    vecToSetFn v S =
      (by classical exact if h : S.toFinset.Nonempty then v ⟨S.toFinset, h⟩ else 0) := by rfl

@[simp, grind =]
theorem vecToSetFn_apply (v : {X : Finset J // X.Nonempty} → ℝ) (S : Set J) :
    vecToSetFn v S =
      (by classical exact if h : S.toFinset.Nonempty then v ⟨S.toFinset, h⟩ else 0) := by rfl

theorem vecToSetFn_empty (v : {X : Finset J // X.Nonempty} → ℝ) :
    vecToSetFn v (∅ : Set J) = 0 := by simp

private lemma vecToSetFn_hitMatrix_mulVec (α : {X : Finset J // X.Nonempty} → ℝ) (S : Set J) :
    vecToSetFn (hitMatrix J *ᵥ α) S =
      ∑ Y : {X : Finset J // X.Nonempty}, α Y * hitIndicator (Y.1 : Set J) S := by
  classical
  rw [vecToSetFn_def]
  split_ifs with hS
  · rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    have hiff : (S.toFinset ∩ Y.1).Nonempty ↔ (S ∩ (Y.1 : Set J)).Nonempty := by
      rw [← Finset.coe_nonempty, Finset.coe_inter, Set.coe_toFinset]
    simp only [hitMatrix_apply, hitIndicator_def, hiff]; ring
  · have hS0 : S = ∅ := by
      have htf : S.toFinset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      simpa using congrArg (fun T : Finset J ↦ (T : Set J)) htf
    subst hS0; simp

private lemma choquetInvMatrix_mulVec_apply {φ : Set J → ℝ} (h0 : φ ∅ = 0)
    (A : {X : Finset J // X.Nonempty}) :
    (choquetInvMatrix J *ᵥ setFnToVec φ) A = choquetCoeff φ A.1 := by
  classical
  have hlhs : (∑ Y : {X : Finset J // X.Nonempty}, choquetInvMatrix J A Y * setFnToVec φ Y) =
      ∑ Y : {X : Finset J // X.Nonempty},
        (if A.1 ∪ Y.1 = Finset.univ then -(-1 : ℝ) ^ (A.1 ∩ Y.1).card else 0) * φ (Y.1 : Set J) :=
    Finset.sum_congr rfl fun Y _ ↦ by
      rw [choquetInvMatrix_apply, setFnToVec_apply]
  rw [choquetCoeff_eq_sum_nonempty h0 A.2, Matrix.mulVec, dotProduct, hlhs,
    sum_nonempty_finset_eq_erase_empty
      (fun Y ↦ (if A.1 ∪ Y = Finset.univ then -(-1 : ℝ) ^ (A.1 ∩ Y).card else 0) * φ (Y : Set J))]
  have heq_s : (Finset.univ : Finset (Finset J)).erase ∅ =
      (Finset.univ : Finset (Finset J)).filter Finset.Nonempty := by
    ext Y; simp [Finset.nonempty_iff_ne_empty]
  rw [heq_s, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  by_cases hne : Y.Nonempty <;> by_cases hu : A.1 ∪ Y = Finset.univ <;> simp [hne, hu]

/-- Matrix characterization of $\infty$-alternating set functions on `[Fintype J]`: a set function
`φ : Set J → ℝ` with `φ ∅ = 0` is $\infty$-alternating on `Set.univ` if and only if
`0 ≤ choquetInvMatrix J *ᵥ setFnToVec φ`. -/
theorem isInfAlternatingOn_univ_iff_choquetInvMatrix_mulVec_nonneg {φ : Set J → ℝ}
    (h0 : φ ∅ = 0) :
    IsInfAlternatingOn Set.univ φ ↔ 0 ≤ choquetInvMatrix J *ᵥ setFnToVec φ := by
  classical
  refine ⟨fun hφ A ↦ ?_, fun hnn ↦ ?_⟩
  · rw [Pi.zero_apply, choquetInvMatrix_mulVec_apply h0 A]; exact hφ.choquetCoeff_nonneg A.1
  · have hfun : φ = fun S ↦ ∑ Y ∈ Finset.univ,
        (choquetInvMatrix J *ᵥ setFnToVec φ) Y * hitIndicator (Y.1 : Set J) S := by
      ext S
      rw [← vecToSetFn_hitMatrix_mulVec, Matrix.mulVec_mulVec, hitMatrix_mul_choquetInvMatrix,
        Matrix.one_mulVec, vecToSetFn_def]
      split_ifs with hS
      · simp
      · have hS0 : S = ∅ := by
          have htf : S.toFinset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
          simpa using congrArg (fun T : Finset J ↦ (T : Set J)) htf
        subst hS0; exact h0
    rw [hfun]
    exact isInfAlternatingOn_sum Finset.univ _ (fun Y _ ↦ hnn Y) _
      fun Y _ ↦ isInfAlternatingOn_hitIndicator Set.univ (Y.1 : Set J)

/-- Positive component $\varphi_1 = \mathbf{P}((\mathbf{N}\varphi)^+)$ in the canonical
linear-algebraic difference decomposition of `φ : Set J → ℝ`. -/
noncomputable def canonicalDiffFst (φ : Set J → ℝ) : Set J → ℝ :=
  vecToSetFn (hitMatrix J *ᵥ fun A ↦ max 0 ((choquetInvMatrix J *ᵥ setFnToVec φ) A))

/-- Definitional unfolding of `canonicalDiffFst`. -/
theorem canonicalDiffFst_def (φ : Set J → ℝ) :
    canonicalDiffFst φ =
      vecToSetFn (hitMatrix J *ᵥ fun A ↦ max 0 ((choquetInvMatrix J *ᵥ setFnToVec φ) A)) := by rfl

/-- Negative component $\varphi_2 = \mathbf{P}((\mathbf{N}\varphi)^-)$ in the canonical
linear-algebraic difference decomposition of `φ : Set J → ℝ`. -/
noncomputable def canonicalDiffSnd (φ : Set J → ℝ) : Set J → ℝ :=
  vecToSetFn (hitMatrix J *ᵥ fun A ↦ max 0 (- (choquetInvMatrix J *ᵥ setFnToVec φ) A))

/-- Definitional unfolding of `canonicalDiffSnd`. -/
theorem canonicalDiffSnd_def (φ : Set J → ℝ) :
    canonicalDiffSnd φ =
      vecToSetFn (hitMatrix J *ᵥ fun A ↦ max 0 (- (choquetInvMatrix J *ᵥ setFnToVec φ) A)) := by
  rfl

/-- First proof of finite $\infty$-alternating difference decomposition: for any set function
`φ : Set J → ℝ` with `φ ∅ = 0` on `[Fintype J]`, `canonicalDiffFst φ` and `canonicalDiffSnd φ` are
$\infty$-alternating on `Set.univ`, satisfy `φ = canonicalDiffFst φ - canonicalDiffSnd φ`, and form
a monotonic diff-decomposition
`IsDiffDecompOn Set.univ φ (canonicalDiffFst φ) (canonicalDiffSnd φ)`. -/
theorem canonicalDiff_isInfAlternatingOn_and_isDiffDecompOn {φ : Set J → ℝ} (h0 : φ ∅ = 0) :
    IsInfAlternatingOn Set.univ (canonicalDiffFst φ) ∧
      IsInfAlternatingOn Set.univ (canonicalDiffSnd φ) ∧
      (∀ X : Set J, φ X = canonicalDiffFst φ X - canonicalDiffSnd φ X) ∧
      IsDiffDecompOn Set.univ φ (canonicalDiffFst φ) (canonicalDiffSnd φ) := by
  have h1 : IsInfAlternatingOn Set.univ (canonicalDiffFst φ) := by
    have hfun : canonicalDiffFst φ = fun S ↦
        ∑ Y ∈ Finset.univ, max 0 ((choquetInvMatrix J *ᵥ setFnToVec φ) Y) *
          hitIndicator (Y.1 : Set J) S := funext fun S ↦ vecToSetFn_hitMatrix_mulVec _ S
    rw [hfun]
    exact isInfAlternatingOn_sum Finset.univ _ (fun _ _ ↦ le_max_left 0 _) _
      fun Y _ ↦ isInfAlternatingOn_hitIndicator Set.univ (Y.1 : Set J)
  have h2 : IsInfAlternatingOn Set.univ (canonicalDiffSnd φ) := by
    have hfun : canonicalDiffSnd φ = fun S ↦
        ∑ Y ∈ Finset.univ, max 0 (- (choquetInvMatrix J *ᵥ setFnToVec φ) Y) *
          hitIndicator (Y.1 : Set J) S := funext fun S ↦ vecToSetFn_hitMatrix_mulVec _ S
    rw [hfun]
    exact isInfAlternatingOn_sum Finset.univ _ (fun _ _ ↦ le_max_left 0 _) _
      fun Y _ ↦ isInfAlternatingOn_hitIndicator Set.univ (Y.1 : Set J)
  have hdiff : ∀ X : Set J, φ X = canonicalDiffFst φ X - canonicalDiffSnd φ X := by
    classical
    intro X
    let u := choquetInvMatrix J *ᵥ setFnToVec φ
    have hpm : (fun A ↦ max 0 (u A)) - (fun A ↦ max 0 (- u A)) = u := by
      ext A; simp only [Pi.sub_apply]
      rcases le_total 0 (u A) with hu | hu
      · rw [max_eq_right hu, max_eq_left (by linarith), sub_zero]
      · rw [max_eq_left hu, max_eq_right (by linarith), zero_sub, neg_neg]
    have hmv : hitMatrix J *ᵥ (fun A ↦ max 0 (u A)) - hitMatrix J *ᵥ (fun A ↦ max 0 (- u A)) =
        setFnToVec φ := by
      rw [← Matrix.mulVec_sub, hpm]
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, hitMatrix_mul_choquetInvMatrix, Matrix.one_mulVec]
    rw [canonicalDiffFst_def, canonicalDiffSnd_def, vecToSetFn_def, vecToSetFn_def]
    split_ifs with hX
    · have hv := congrFun hmv ⟨X.toFinset, hX⟩
      simp only [Pi.sub_apply, setFnToVec_apply, Set.coe_toFinset] at hv
      exact hv.symm
    · have hX0 : X = ∅ := by
        have htf : X.toFinset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hX
        simpa using congrArg (fun T : Finset J ↦ (T : Set J)) htf
      subst hX0; simp [h0]
  refine ⟨h1, h2, hdiff, (isDiffDecompOn_iff Set.univ φ _ _).mpr
    ⟨h1.isSubmodularOn isSetAlgebra_univ, h2.isSubmodularOn isSetAlgebra_univ,
      h1.monotoneOn isSetAlgebra_univ, h2.monotoneOn isSetAlgebra_univ,
      h1.empty_eq_zero, h2.empty_eq_zero, fun X _ ↦ hdiff X⟩⟩

private def validAltSumSet (φ : Set J → ℝ) : Set ℝ :=
  {v : ℝ | ∃ k ∈ Finset.Icc 1 (Fintype.card J),
    ∃ (A₀ : Set J) (A_fam : Fin k → Set J),
      Pairwise (Disjoint on Fin.cons A₀ A_fam) ∧
      (∀ i, (A_fam i).Nonempty) ∧
      v = alternatingSum φ A₀ A_fam}

private lemma finite_validAltSumSet (φ : Set J → ℝ) : (validAltSumSet φ).Finite := by
  have heq : validAltSumSet φ =
      ⋃ k ∈ Finset.Icc 1 (Fintype.card J),
        (fun p : Set J × (Fin k → Set J) ↦ alternatingSum φ p.1 p.2) ''
          {p | Pairwise (Disjoint on Fin.cons p.1 p.2) ∧ ∀ i, (p.2 i).Nonempty} := by
    ext v; simp only [validAltSumSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Prod.exists]
    exact ⟨fun ⟨k, hk, A₀, A_fam, hdj, hne, hv⟩ ↦ ⟨k, hk, A₀, A_fam, ⟨hdj, hne⟩, hv.symm⟩,
      fun ⟨k, hk, A₀, A_fam, ⟨hdj, hne⟩, hv⟩ ↦ ⟨k, hk, A₀, A_fam, hdj, hne, hv.symm⟩⟩
  rw [heq]
  exact Set.Finite.biUnion (Finset.finite_toSet _) fun k _ ↦ Set.toFinite _

/-- Unclamped maximum $m$ of `alternatingSum φ A₀ A_fam` over `1 ≤ k ≤ Fintype.card J` and pairwise
disjoint `A₀, A₁, ..., A_k` with nonempty increments `A₁, ..., A_k` (`0` when `IsEmpty J`). -/
noncomputable def rawUniformShiftConst (φ : Set J → ℝ) : ℝ :=
  sSup (validAltSumSet φ)

/-- Definitional unfolding of `rawUniformShiftConst`. -/
theorem rawUniformShiftConst_def (φ : Set J → ℝ) :
    rawUniformShiftConst φ =
      sSup {v : ℝ | ∃ k ∈ Finset.Icc 1 (Fintype.card J),
        ∃ (A₀ : Set J) (A_fam : Fin k → Set J),
          Pairwise (Disjoint on Fin.cons A₀ A_fam) ∧
          (∀ i, (A_fam i).Nonempty) ∧
          v = alternatingSum φ A₀ A_fam} := by rfl

/-- Nonnegatively clamped uniform shift constant `max 0 (rawUniformShiftConst φ)` for the second
proof of the finite $\infty$-alternating difference decomposition. -/
noncomputable def uniformShiftConst (φ : Set J → ℝ) : ℝ :=
  max 0 (rawUniformShiftConst φ)

/-- Definitional unfolding of `uniformShiftConst`. -/
theorem uniformShiftConst_def (φ : Set J → ℝ) :
    uniformShiftConst φ = max 0 (rawUniformShiftConst φ) := by rfl

/-- Nonnegativity of `uniformShiftConst φ`. -/
theorem uniformShiftConst_nonneg (φ : Set J → ℝ) : 0 ≤ uniformShiftConst φ :=
  le_max_left 0 _

private lemma alternatingSum_le_uniformShiftConst (φ : Set J → ℝ) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 (Fintype.card J)) {A₀ : Set J} {A_fam : Fin k → Set J}
    (hdj : Pairwise (Disjoint on Fin.cons A₀ A_fam)) (hne : ∀ i, (A_fam i).Nonempty) :
    alternatingSum φ A₀ A_fam ≤ uniformShiftConst φ :=
  (le_csSup (finite_validAltSumSet φ).bddAbove ⟨k, hk, A₀, A_fam, hdj, hne, rfl⟩).trans
    (le_max_right 0 _)

/-- Second component `uniformShiftConst φ • sumHitIndicatorLe J (Fintype.card J)` in the uniform
shift difference decomposition of `φ : Set J → ℝ`. -/
noncomputable def uniformDiffSnd (φ : Set J → ℝ) : Set J → ℝ :=
  uniformShiftConst φ • sumHitIndicatorLe J (Fintype.card J)

/-- Definitional unfolding of `uniformDiffSnd`. -/
theorem uniformDiffSnd_def (φ : Set J → ℝ) :
    uniformDiffSnd φ = uniformShiftConst φ • sumHitIndicatorLe J (Fintype.card J) := by rfl

/-- First component `φ + uniformDiffSnd φ` in the uniform shift difference decomposition of
`φ : Set J → ℝ`. -/
noncomputable def uniformDiffFst (φ : Set J → ℝ) : Set J → ℝ :=
  φ + uniformDiffSnd φ

/-- Definitional unfolding of `uniformDiffFst`. -/
theorem uniformDiffFst_def (φ : Set J → ℝ) :
    uniformDiffFst φ = φ + uniformDiffSnd φ := by rfl

/-- Second proof of finite $\infty$-alternating difference decomposition: for any set function
`φ : Set J → ℝ` with `φ ∅ = 0` on `[Fintype J]`, `uniformDiffFst φ` and `uniformDiffSnd φ` are
$\infty$-alternating on `Set.univ`, satisfy `φ = uniformDiffFst φ - uniformDiffSnd φ`, and form a
monotonic diff-decomposition `IsDiffDecompOn Set.univ φ (uniformDiffFst φ) (uniformDiffSnd φ)`. -/
theorem uniformDiff_isInfAlternatingOn_and_isDiffDecompOn {φ : Set J → ℝ} (h0 : φ ∅ = 0) :
    IsInfAlternatingOn Set.univ (uniformDiffFst φ) ∧
      IsInfAlternatingOn Set.univ (uniformDiffSnd φ) ∧
      (∀ X : Set J, φ X = uniformDiffFst φ X - uniformDiffSnd φ X) ∧
      IsDiffDecompOn Set.univ φ (uniformDiffFst φ) (uniformDiffSnd φ) := by
  have h2 : IsInfAlternatingOn Set.univ (uniformDiffSnd φ) :=
    (isInfAlternatingOn_sumHitIndicatorLe J (Fintype.card J)).smul (uniformShiftConst_nonneg φ)
  have h1 : IsInfAlternatingOn Set.univ (uniformDiffFst φ) := by
    rw [isInfAlternatingOn_iff_forall_ge_one_isWeaklyKAlternatingOn isSetAlgebra_univ]
    intro k hk; rw [isWeaklyKAlternatingOn_iff]
    refine ⟨by simp [uniformDiffFst_def, h0, h2.empty_eq_zero], fun A₀ _ A_fam _ hdj ↦ ?_⟩
    by_cases hne : ∀ i, (A_fam i).Nonempty
    · have hne' := hne; choose x hx using hne'
      have hdjA : Pairwise (Disjoint on A_fam) := (pairwise_disjoint_cons_iff.mp hdj).2
      have hxin : Function.Injective x := fun i₁ i₂ heq ↦ by
        by_contra hne_i; exact (hdjA hne_i).le_bot ⟨hx i₁, heq ▸ hx i₂⟩
      have hk_le : k ≤ Fintype.card J := by simpa using Fintype.card_le_of_injective x hxin
      have hφ_le := alternatingSum_le_uniformShiftConst φ (Finset.mem_Icc.mpr ⟨hk, hk_le⟩) hdj hne
      have hsum_le := alternatingSum_sumHitIndicatorLe_le_neg_one hk hk_le hdj hne
      have h2_le : alternatingSum (uniformDiffSnd φ) A₀ A_fam ≤ - uniformShiftConst φ := by
        rw [uniformDiffSnd_def, alternatingSum_smul]; nlinarith [uniformShiftConst_nonneg φ]
      rw [uniformDiffFst_def, alternatingSum_add]; linarith
    · push Not at hne; obtain ⟨j, hj⟩ := hne
      rw [alternatingSum_eq_zero_of_eq_empty (uniformDiffFst φ) A₀ hj]
  have hdiff : ∀ X : Set J, φ X = uniformDiffFst φ X - uniformDiffSnd φ X := fun X ↦ by
    simp [uniformDiffFst_def]
  refine ⟨h1, h2, hdiff, (isDiffDecompOn_iff Set.univ φ _ _).mpr
    ⟨h1.isSubmodularOn isSetAlgebra_univ, h2.isSubmodularOn isSetAlgebra_univ,
      h1.monotoneOn isSetAlgebra_univ, h2.monotoneOn isSetAlgebra_univ,
      h1.empty_eq_zero, h2.empty_eq_zero, fun X _ ↦ hdiff X⟩⟩

end FintypeDomain

/-- Every set function `φ : Set J → ℝ` with `φ ∅ = 0` on a finite ground set `J` can be written as
the difference `φ = φ₁ - φ₂` of two $\infty$-alternating set functions on `Set.univ` (hence
forming a monotonic diff-decomposition on `Set.univ`). -/
theorem exists_isInfAlternatingOn_diff_eq {J : Type*} [Finite J] {φ : Set J → ℝ} (h0 : φ ∅ = 0) :
    ∃ φ₁ φ₂ : Set J → ℝ,
      IsInfAlternatingOn Set.univ φ₁ ∧
        IsInfAlternatingOn Set.univ φ₂ ∧
        (∀ X : Set J, φ X = φ₁ X - φ₂ X) ∧
        IsDiffDecompOn Set.univ φ φ₁ φ₂ := by
  let _ : Fintype J := Fintype.ofFinite J
  exact ⟨canonicalDiffFst φ, canonicalDiffSnd φ,
    canonicalDiff_isInfAlternatingOn_and_isDiffDecompOn h0⟩

/-- On the nontrivial ground set `Fin 2`, `φ = sumHitIndicatorLe (Fin 2) 2` satisfies `φ ∅ = 0` and
has `rawUniformShiftConst φ ≤ -1 < 0`, so the unclamped multiple
`rawUniformShiftConst φ • sumHitIndicatorLe (Fin 2) 2` is not $\infty$-alternating on `Set.univ`
(showing why clamping `uniformShiftConst φ = max 0 (rawUniformShiftConst φ)` is needed in the
second proof of Theorem 4.18). -/
theorem rawUniformShiftConst_fin_two_neg :
    let φ : Set (Fin 2) → ℝ := sumHitIndicatorLe (Fin 2) 2
    φ ∅ = 0 ∧
      rawUniformShiftConst φ ≤ -1 ∧
      ¬ IsInfAlternatingOn Set.univ (rawUniformShiftConst φ • sumHitIndicatorLe (Fin 2) 2) := by
  classical
  dsimp only
  let φ : Set (Fin 2) → ℝ := sumHitIndicatorLe (Fin 2) 2
  have h0 : φ ∅ = 0 := (isInfAlternatingOn_sumHitIndicatorLe (Fin 2) 2).empty_eq_zero
  have hne_set : (validAltSumSet φ).Nonempty := by
    refine ⟨alternatingSum φ ∅ ![{(0 : Fin 2)}], 1, by simp, ∅, ![{(0 : Fin 2)}], ?_, ?_, rfl⟩
    · rw [pairwise_disjoint_cons_iff]
      exact ⟨fun _ ↦ by simp, fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))⟩
    · intro i; fin_cases i; exact Set.singleton_nonempty 0
  have hle_neg1 : rawUniformShiftConst φ ≤ -1 := by
    refine csSup_le hne_set ?_
    rintro v ⟨k, hk, A₀, A_fam, hdj, hne, rfl⟩
    rw [Finset.mem_Icc, Fintype.card_fin] at hk
    exact alternatingSum_sumHitIndicatorLe_le_neg_one hk.1 hk.2 hdj hne
  refine ⟨h0, hle_neg1, fun hinf ↦ ?_⟩
  have hmono := hinf.monotoneOn isSetAlgebra_univ (Set.mem_univ (∅ : Set (Fin 2)))
    (Set.mem_univ Set.univ) (Set.empty_subset _)
  have hemp : (rawUniformShiftConst φ • φ) ∅ = 0 := by simp [h0]
  have huniv_pos : 0 < φ Set.univ := by
    have hmem : (Finset.univ : Finset (Fin 2)) ∈
        Finset.univ.filter (fun A : Finset (Fin 2) ↦ A.Nonempty ∧ A.card ≤ 2) := by simp
    dsimp only [φ]
    rw [sumHitIndicatorLe_apply, ← Finset.add_sum_erase _ _ hmem]
    have h1 : hitIndicator ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) Set.univ = 1 := by
      simp [hitIndicator_univ_of_nonempty]
    have hrest : 0 ≤ ∑ A ∈ (Finset.univ.filter
        (fun A : Finset (Fin 2) ↦ A.Nonempty ∧ A.card ≤ 2)).erase Finset.univ,
          hitIndicator (A : Set (Fin 2)) Set.univ :=
      Finset.sum_nonneg fun A _ ↦ hitIndicator_nonneg _ _
    linarith
  have huniv_neg : (rawUniformShiftConst φ • φ) Set.univ < 0 := by
    rw [Pi.smul_apply, smul_eq_mul]
    nlinarith
  linarith

end FiniteDiffDecomposition

end Papers.arxiv_2406_04728
