module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. I. Kostyukova, "Properties of the
   complementarity set for the cone of copositive matrices", arXiv:2404.17375 (v1),
   https://arxiv.org/abs/2404.17375v1, DOI: https://doi.org/10.1080/02331934.2024.2448312.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17375.AppendixA
public import Papers.arxiv_2404_17375.Cones
public import Papers.arxiv_2404_17375.FaceCones

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Strict Complementarity Assumptions jj)–jjj) and Active-Support Block Operators

This module formalizes Assumptions jj)–jjj) and the active-support principal submatrix and
zero-extension operators $\mathcal{A}(X,s)$ and $\mathcal{B}(W,s)$ from Section 3 of
O. I. Kostyukova, *Properties of the complementarity set for the cone of copositive matrices*
(`arXiv:2404.17375v1`):

1. **Assumptions jj)–jjj) and decomposition uniqueness**: `IsUpperPairBasisIndependent`
   (Assumption jj), basis-independent `IsFaceSpanIndependent` and its equivalence
   `isFaceSpanIndependent_iff_isUpperPairBasisIndependent`, uniqueness of complementary
   face-cone decompositions `IsFaceSpanIndependent.unique_sum_mem_faceCpCone`, and
   `IsExactZeroAnnihilator` (Assumption jjj).
2. **Block restriction $\mathcal{A}(\cdot, Q)$ and zero-extension $\mathcal{B}(\cdot, Q)$**:
   `principalSubmatrix`, `zeroExtendSubmatrix`, round-trip identities, copositive/CP/PSD
   preservation, Frobenius inner-product adjointness `inner_zeroExtendSubmatrix_left`, and the
   active-support kernel characterization `kerSubspace_principalSubmatrix_activeSupport`.

## Main declarations

- `Papers.arxiv_2404_17375.IsUpperPairBasisIndependent`,
  `Papers.arxiv_2404_17375.IsFaceSpanIndependent`,
  `Papers.arxiv_2404_17375.IsExactZeroAnnihilator`,
  `Papers.arxiv_2404_17375.isFaceSpanIndependent_iff_isUpperPairBasisIndependent`.
- `Papers.arxiv_2404_17375.principalSubmatrix`,
  `Papers.arxiv_2404_17375.zeroExtendSubmatrix`,
  `Papers.arxiv_2404_17375.kerSubspace_principalSubmatrix_activeSupport`.

## Source correspondence

`Complement.tex`, Section 3 (`\label{S-3}`, lines 326–345):
- Assumptions jj) and jjj) (`\label{MM2}`, lines 326–329): `IsUpperPairBasisIndependent`,
  `IsFaceSpanIndependent`, `IsExactZeroAnnihilator`.
- Matrix operators $\mathcal{A}(X, s)$ and $\mathcal{B}(W, s)$ (`\label{trans}`, lines 334–345):
  `principalSubmatrix`, `zeroExtendSubmatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix

namespace Papers.arxiv_2404_17375

/-! ### 1. Strict complementarity assumptions jj)–jjj) and decomposition uniqueness -/

section AssumptionsAndUniqueness

/-- **Assumption jj)** (basis-dependent formulation): for basis subsets `J_b s ⊆ J_part s`, the
rank-one symmetric matrices `rankOneSymm (τ i + τ j)` indexed by `(s, (i, j))` with `s ∈ S` and
`(i, j) ∈ upperPairs (J_b s)` are linearly independent over `ℝ`. -/
def IsUpperPairBasisIndependent {P ι σ : Type*} [LinearOrder ι]
    (τ : ι → P → ℝ) (S : Finset σ) (J_b : σ → Finset ι) : Prop :=
  LinearIndependent ℝ
    (fun sp : (s : ↥S) × ↥(upperPairs (J_b s.1)) ↦ rankOneSymm (τ sp.2.1.1 + τ sp.2.1.2))

/-- Definitional equality for `IsUpperPairBasisIndependent`. -/
lemma isUpperPairBasisIndependent_def {P ι σ : Type*} [LinearOrder ι]
    (τ : ι → P → ℝ) (S : Finset σ) (J_b : σ → Finset ι) :
    IsUpperPairBasisIndependent τ S J_b =
      LinearIndependent ℝ
        (fun sp : (s : ↥S) × ↥(upperPairs (J_b s.1)) ↦
          rankOneSymm (τ sp.2.1.1 + τ sp.2.1.2)) := rfl

/-- Basis-independent form of **Assumption jj)**: the subspaces
`Submodule.span ℝ (rankOneSymm '' normZeroFace τ J_part s)` for `s ∈ S` are linearly independent
(`iSupIndep`). -/
def IsFaceSpanIndependent {P ι σ : Type*} (τ : ι → P → ℝ) (S : Finset σ)
    (J_part : σ → Finset ι) : Prop :=
  iSupIndep (fun s : ↥S ↦ Submodule.span ℝ (rankOneSymm '' normZeroFace τ J_part s.1))

/-- Definitional equality for `IsFaceSpanIndependent`. -/
lemma isFaceSpanIndependent_def {P ι σ : Type*} (τ : ι → P → ℝ) (S : Finset σ)
    (J_part : σ → Finset ι) :
    IsFaceSpanIndependent τ S J_part =
      iSupIndep (fun s : ↥S ↦ Submodule.span ℝ (rankOneSymm '' normZeroFace τ J_part s.1)) :=
  rfl

/-- For any choice of basis subsets `J_b s ⊆ J_part s` of `{τ j : j ∈ J_part s}`,
`IsFaceSpanIndependent τ S J_part` is equivalent to `IsUpperPairBasisIndependent τ S J_b`. -/
theorem isFaceSpanIndependent_iff_isUpperPairBasisIndependent {P ι σ : Type*} [LinearOrder ι]
    (τ : ι → P → ℝ) (S : Finset σ) (J_part J_b : σ → Finset ι)
    (hsub : ∀ s ∈ S, J_b s ⊆ J_part s)
    (hli : ∀ s ∈ S, LinearIndependent ℝ (fun j : ↥(J_b s) ↦ τ j))
    (hspan : ∀ s ∈ S, Submodule.span ℝ (τ '' (J_b s : Set ι)) =
      Submodule.span ℝ (τ '' (J_part s : Set ι))) :
    IsFaceSpanIndependent τ S J_part ↔ IsUpperPairBasisIndependent τ S J_b := by
  classical
  let W : ↥S → Submodule ℝ (Matrix.SymmFrobenius P) := fun s ↦
    Submodule.span ℝ (rankOneSymm '' normZeroFace τ J_part s.1)
  have hW_eq : ∀ s : ↥S, W s = Submodule.span ℝ
      (Set.range fun p : ↥(upperPairs (J_b s.1)) ↦ rankOneSymm (τ p.1.1 + τ p.1.2)) := by
    intro s
    have hsp := span_rankOneSymm_normZeroFace_eq_span_upperPairs τ J_part s.1 (hsub s.1 s.2)
      (hspan s.1 s.2)
    have himg : ((fun p : ι × ι ↦ rankOneSymm (τ p.1 + τ p.2)) ''
        (upperPairs (J_b s.1) : Set (ι × ι))) =
        Set.range (fun p : ↥(upperPairs (J_b s.1)) ↦ rankOneSymm (τ p.1.1 + τ p.1.2)) := by
      ext X; simp
    exact hsp.trans (congrArg (Submodule.span ℝ) himg)
  have hli_s : ∀ s : ↥S, LinearIndependent ℝ
      (fun p : ↥(upperPairs (J_b s.1)) ↦ rankOneSymm (τ p.1.1 + τ p.1.2)) := fun s ↦
    linearIndependent_upperPairs_outerSelf_add (hli s.1 s.2)
  rw [isFaceSpanIndependent_def, isUpperPairBasisIndependent_def]
  change iSupIndep W ↔ _
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  refine ⟨fun hind ↦ ?_, fun hli_all T v hv hsum0 s hsT ↦ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    let x : ↥S → Matrix.SymmFrobenius P := fun s ↦
      ∑ p : ↥(upperPairs (J_b s.1)), c ⟨s, p⟩ • rankOneSymm (τ p.1.1 + τ p.1.2)
    have hxW : ∀ s ∈ (Finset.univ : Finset ↥S), x s ∈ W s := fun s _ ↦ by
      rw [hW_eq s]
      exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
    have hsum_x : ∑ s ∈ (Finset.univ : Finset ↥S), x s = 0 := by
      simpa only [x, Fintype.sum_sigma] using hc
    have hx0 := hind Finset.univ x hxW hsum_x
    intro sp
    have hxs0 : x sp.1 = 0 := hx0 sp.1 (Finset.mem_univ sp.1)
    exact Fintype.linearIndependent_iff.mp (hli_s sp.1) (fun p ↦ c ⟨sp.1, p⟩) hxs0 sp.2
  · have hmem : ∀ s ∈ T, ∃ c : ↥(upperPairs (J_b s.1)) → ℝ,
        ∑ p : ↥(upperPairs (J_b s.1)), c p • rankOneSymm (τ p.1.1 + τ p.1.2) = v s := by
      intro s hsT'
      have hvs := hv s hsT'
      rw [hW_eq s, Submodule.mem_span_range_iff_exists_fun] at hvs
      exact hvs
    choose c hc using fun s : ↥T ↦ hmem s.1 s.2
    let d : (s : ↥S) × ↥(upperPairs (J_b s.1)) → ℝ := fun sp ↦
      if hsp : sp.1 ∈ T then c ⟨sp.1, hsp⟩ sp.2 else 0
    have hd_sum : ∑ sp : (s : ↥S) × ↥(upperPairs (J_b s.1)),
        d sp • rankOneSymm (τ sp.2.1.1 + τ sp.2.1.2) = 0 := by
      rw [Fintype.sum_sigma]
      have hsub_sum : ∑ s : ↥S, ∑ p : ↥(upperPairs (J_b s.1)),
          d ⟨s, p⟩ • rankOneSymm (τ p.1.1 + τ p.1.2) =
          ∑ s ∈ T, v s := by
        calc ∑ s : ↥S, ∑ p : ↥(upperPairs (J_b s.1)),
              d ⟨s, p⟩ • rankOneSymm (τ p.1.1 + τ p.1.2)
          _ = ∑ s ∈ T, ∑ p : ↥(upperPairs (J_b s.1)),
              d ⟨s, p⟩ • rankOneSymm (τ p.1.1 + τ p.1.2) := by
              symm
              refine Finset.sum_subset (Finset.subset_univ T) fun s _ hnot ↦ ?_
              exact Finset.sum_eq_zero fun p _ ↦ by simp [d, hnot]
          _ = ∑ s ∈ T, v s := by
              refine Finset.sum_congr rfl fun s hs ↦ ?_
              simpa only [d, hs, ↓reduceDIte] using hc ⟨s, hs⟩
      exact hsub_sum.trans hsum0
    have hd0 := Fintype.linearIndependent_iff.mp hli_all d hd_sum
    rw [← hc ⟨s, hsT⟩]
    exact Finset.sum_eq_zero fun p _ ↦ by
      have hp0 := hd0 ⟨s, p⟩
      simp only [d, hsT, ↓reduceDIte] at hp0
      rw [hp0, zero_smul]

/-- **Uniqueness of complementary face-cone decompositions (Proposition 3.3, part i)**:
under `IsFaceSpanIndependent τ S J_part`, any two families `U₁, U₂` in `faceCpCone τ J_part s`
with `∑ s ∈ S, U₁ s = ∑ s ∈ S, U₂ s` agree on `S`. -/
theorem IsFaceSpanIndependent.unique_sum_mem_faceCpCone {P ι σ : Type*}
    {τ : ι → P → ℝ} {S : Finset σ} {J_part : σ → Finset ι}
    (hind : IsFaceSpanIndependent τ S J_part) {U₁ U₂ : σ → Matrix.SymmFrobenius P}
    (h₁ : ∀ s ∈ S, U₁ s ∈ faceCpCone τ J_part s)
    (h₂ : ∀ s ∈ S, U₂ s ∈ faceCpCone τ J_part s)
    (heq : ∑ s ∈ S, U₁ s = ∑ s ∈ S, U₂ s) :
    ∀ s ∈ S, U₁ s = U₂ s := by
  have hmem : ∀ s : ↥S,
      U₁ s.1 ∈ Submodule.span ℝ (rankOneSymm '' normZeroFace τ J_part s.1) ∧
      U₂ s.1 ∈ Submodule.span ℝ (rankOneSymm '' normZeroFace τ J_part s.1) := fun s ↦ by
    rw [← span_faceCpCone_eq_span_rankOneSymm]
    exact ⟨Submodule.subset_span (h₁ s.1 s.2), Submodule.subset_span (h₂ s.1 s.2)⟩
  have heq' : ∑ s : ↥S, U₁ s.1 = ∑ s : ↥S, U₂ s.1 := by
    simpa only [Finset.sum_coe_sort] using heq
  have hiff := (iSupIndep_iff_finsetSum_eq_imp_eq _).mp hind Finset.univ
    (fun s ↦ U₁ s.1) (fun s ↦ U₂ s.1) (fun s _ ↦ hmem s) heq'
  intro s hs
  exact hiff ⟨s, hs⟩ (Finset.mem_univ _)

/-- **Assumption jjj)**: exact zero-annihilator equality
$M(j) = P_*(s)$ for every $s \in S$ and $j \in J(s)$. -/
def IsExactZeroAnnihilator {P ι σ : Type*} [Fintype P] (X₀ : Matrix.SymmFrobenius P)
    (τ : ι → P → ℝ) (S : Finset σ) (J_part : σ → Finset ι) : Prop :=
  ∀ s ∈ S, ∀ j ∈ J_part s, zeroAnnihilator X₀ (τ j) = activeSupport τ J_part s

/-- Definitional equality for `IsExactZeroAnnihilator`. -/
lemma isExactZeroAnnihilator_def {P ι σ : Type*} [Fintype P] (X₀ : Matrix.SymmFrobenius P)
    (τ : ι → P → ℝ) (S : Finset σ) (J_part : σ → Finset ι) :
    IsExactZeroAnnihilator X₀ τ S J_part =
      (∀ s ∈ S, ∀ j ∈ J_part s, zeroAnnihilator X₀ (τ j) = activeSupport τ J_part s) := rfl

/-- Under `IsZeroCover`, `IsExactZeroAnnihilator` is equivalent to the reverse inclusion
`zeroAnnihilator X₀ (τ j) ⊆ activeSupport τ J_part s`. -/
theorem isExactZeroAnnihilator_iff_subset {P ι σ : Type*} [Fintype P]
    {X₀ : Matrix.SymmFrobenius P} {J : Finset ι} {τ : ι → P → ℝ} {S : Finset σ}
    {J_part : σ → Finset ι} (hcov : IsZeroCover X₀ J τ S J_part) :
    IsExactZeroAnnihilator X₀ τ S J_part ↔
      ∀ s ∈ S, ∀ j ∈ J_part s, zeroAnnihilator X₀ (τ j) ⊆ activeSupport τ J_part s :=
  ⟨fun h s hs j hj ↦ (h s hs j hj).le,
   fun h s hs j hj ↦ Finset.Subset.antisymm (h s hs j hj)
     (activeSupport_subset_zeroAnnihilator hcov hs hj)⟩

end AssumptionsAndUniqueness

/-! ### 2. Block restriction $\mathcal{A}(\cdot, Q)$ and zero-extension $\mathcal{B}(\cdot, Q)$ -/

section BlockSubmatrices

variable {P : Type*}

/-- Principal submatrix operator $\mathcal{A}(X, Q) : \mathbb{S}(P) \to \mathbb{S}(Q)$ extracting
the $Q \times Q$ principal block of a symmetric matrix. -/
def principalSubmatrix (Q : Finset P) :
    Matrix.SymmFrobenius P →ₗ[ℝ] Matrix.SymmFrobenius ↥Q where
  toFun X := Matrix.SymmFrobenius.ofIsSymm (X.toMatrix.submatrix Subtype.val Subtype.val)
    (by ext i j; simp [X.toMatrix_apply_comm])
  map_add' X Y := by ext i j; rfl
  map_smul' c X := by ext i j; rfl

/-- Definitional entry formula for `principalSubmatrix`. -/
@[simp, grind =] lemma toMatrix_principalSubmatrix_apply (Q : Finset P)
    (X : Matrix.SymmFrobenius P) (i j : ↥Q) :
    (principalSubmatrix Q X).toMatrix i j = X.toMatrix i.1 j.1 := rfl

/-- Zero-extension operator $\mathcal{B}(W, Q) : \mathbb{S}(Q) \to \mathbb{S}(P)$ padding a
$Q \times Q$ symmetric matrix by zeros outside $Q \times Q$. -/
noncomputable def zeroExtendSubmatrix (Q : Finset P) :
    Matrix.SymmFrobenius ↥Q →ₗ[ℝ] Matrix.SymmFrobenius P := by
  classical
  exact
    { toFun := fun W ↦
        Matrix.SymmFrobenius.ofIsSymm
          (fun k q ↦
            if hk : k ∈ Q then if hq : q ∈ Q then W.toMatrix ⟨k, hk⟩ ⟨q, hq⟩ else 0 else 0)
          (by
            ext k q
            change (if hq : q ∈ Q then
                if hk : k ∈ Q then W.toMatrix ⟨q, hq⟩ ⟨k, hk⟩ else 0 else 0) =
              if hk : k ∈ Q then if hq : q ∈ Q then W.toMatrix ⟨k, hk⟩ ⟨q, hq⟩ else 0 else 0
            by_cases hk : k ∈ Q <;> by_cases hq : q ∈ Q <;>
              simp [hk, hq, W.toMatrix_apply_comm])
      map_add' := fun W₁ W₂ ↦ by
        ext k q
        change (if hk : k ∈ Q then
            if hq : q ∈ Q then (W₁ + W₂).toMatrix ⟨k, hk⟩ ⟨q, hq⟩ else 0 else 0) =
          (if hk : k ∈ Q then if hq : q ∈ Q then W₁.toMatrix ⟨k, hk⟩ ⟨q, hq⟩ else 0 else 0) +
          (if hk : k ∈ Q then if hq : q ∈ Q then W₂.toMatrix ⟨k, hk⟩ ⟨q, hq⟩ else 0 else 0)
        by_cases hk : k ∈ Q <;> by_cases hq : q ∈ Q <;> simp [hk, hq]
      map_smul' := fun c W ↦ by
        ext k q
        change (if hk : k ∈ Q then
            if hq : q ∈ Q then (c • W).toMatrix ⟨k, hk⟩ ⟨q, hq⟩ else 0 else 0) =
          c * (if hk : k ∈ Q then if hq : q ∈ Q then W.toMatrix ⟨k, hk⟩ ⟨q, hq⟩ else 0 else 0)
        by_cases hk : k ∈ Q <;> by_cases hq : q ∈ Q <;> simp [hk, hq] }

/-- Coordinate formula for `zeroExtendSubmatrix Q W` inside `Q × Q`. -/
@[simp] theorem toMatrix_zeroExtendSubmatrix_apply_mem (Q : Finset P)
    (W : Matrix.SymmFrobenius ↥Q) {k q : P} (hk : k ∈ Q) (hq : q ∈ Q) :
    (zeroExtendSubmatrix Q W).toMatrix k q = W.toMatrix ⟨k, hk⟩ ⟨q, hq⟩ := by
  classical
  change (if hk' : k ∈ Q then if hq' : q ∈ Q then W.toMatrix ⟨k, hk'⟩ ⟨q, hq'⟩ else 0 else 0) =
    W.toMatrix ⟨k, hk⟩ ⟨q, hq⟩
  split_ifs
  rfl

/-- Coordinate vanishing of `zeroExtendSubmatrix Q W` when the row is outside `Q`. -/
@[simp] theorem toMatrix_zeroExtendSubmatrix_apply_notMem_left (Q : Finset P)
    (W : Matrix.SymmFrobenius ↥Q) {k : P} (hk : k ∉ Q) (q : P) :
    (zeroExtendSubmatrix Q W).toMatrix k q = 0 := by
  classical
  change (if hk' : k ∈ Q then if hq' : q ∈ Q then W.toMatrix ⟨k, hk'⟩ ⟨q, hq'⟩ else 0 else 0) = 0
  simp [hk]

/-- Coordinate vanishing of `zeroExtendSubmatrix Q W` when the column is outside `Q`. -/
@[simp] theorem toMatrix_zeroExtendSubmatrix_apply_notMem_right (Q : Finset P)
    (W : Matrix.SymmFrobenius ↥Q) (k : P) {q : P} (hq : q ∉ Q) :
    (zeroExtendSubmatrix Q W).toMatrix k q = 0 := by
  classical
  change (if hk' : k ∈ Q then if hq' : q ∈ Q then W.toMatrix ⟨k, hk'⟩ ⟨q, hq'⟩ else 0 else 0) = 0
  split_ifs <;> rfl

/-- Round-trip identity $\mathcal{A}(\mathcal{B}(W, Q), Q) = W$. -/
@[simp] theorem principalSubmatrix_zeroExtendSubmatrix (Q : Finset P)
    (W : Matrix.SymmFrobenius ↥Q) :
    principalSubmatrix Q (zeroExtendSubmatrix Q W) = W := by
  ext i j
  simp [toMatrix_principalSubmatrix_apply, toMatrix_zeroExtendSubmatrix_apply_mem]

/-- Round-trip identity $\mathcal{B}(\mathcal{A}(U, Q), Q) = U$ when `U` vanishes outside
`Q × Q`. -/
theorem zeroExtendSubmatrix_principalSubmatrix_of_vanishes (Q : Finset P)
    {U : Matrix.SymmFrobenius P} (hU : ∀ k ∉ Q, ∀ q, U.toMatrix k q = 0) :
    zeroExtendSubmatrix Q (principalSubmatrix Q U) = U := by
  ext k q
  by_cases hk : k ∈ Q
  · by_cases hq : q ∈ Q
    · simp [hk, hq]
    · rw [toMatrix_zeroExtendSubmatrix_apply_notMem_right Q _ k hq, U.toMatrix_apply_comm k q,
        hU q hq k]
  · rw [toMatrix_zeroExtendSubmatrix_apply_notMem_left Q _ hk q, hU k hk q]

/-- For `U ∈ faceCpCone τ J_part s`, `zeroExtendSubmatrix (activeSupport τ J_part s)
(principalSubmatrix (activeSupport τ J_part s) U) = U`. -/
theorem zeroExtendSubmatrix_principalSubmatrix_of_mem_faceCpCone {ι σ : Type*} [Fintype P]
    {τ : ι → P → ℝ} {J_part : σ → Finset ι} {s : σ} {U : Matrix.SymmFrobenius P}
    (hU : U ∈ faceCpCone τ J_part s) :
    zeroExtendSubmatrix (activeSupport τ J_part s)
      (principalSubmatrix (activeSupport τ J_part s) U) = U :=
  zeroExtendSubmatrix_principalSubmatrix_of_vanishes _ fun _ hk q ↦
    (toMatrix_apply_eq_zero_of_mem_faceCpCone hU hk q).1

/-- Quadratic form identity for `principalSubmatrix Q X` via zero-extension of `v : ↥Q → ℝ`. -/
theorem dotProduct_mulVec_principalSubmatrix [Fintype P] (Q : Finset P)
    (X : Matrix.SymmFrobenius P) (v : ↥Q → ℝ) :
    let vExt : P → ℝ := by
      classical
      exact fun k ↦ if hk : k ∈ Q then v ⟨k, hk⟩ else 0
    v ⬝ᵥ ((principalSubmatrix Q X).toMatrix *ᵥ v) = vExt ⬝ᵥ (X.toMatrix *ᵥ vExt) := by
  classical
  intro vExt
  simp only [dotProduct, Matrix.mulVec, toMatrix_principalSubmatrix_apply]
  have hv_ext : ∀ j : ↥Q, v j = vExt j.1 := fun j ↦ by simp [vExt, j.2]
  have hleft : ∀ i : ↥Q,
      (∑ j : ↥Q, X.toMatrix i.1 j.1 * v j) = ∑ j : P, X.toMatrix i.1 j * vExt j := fun i ↦ by
    simp_rw [hv_ext]
    rw [Finset.sum_coe_sort Q (fun j ↦ X.toMatrix i.1 j * vExt j)]
    refine Finset.sum_subset (Finset.subset_univ Q) fun j _ hj ↦ ?_
    simp [vExt, hj]
  simp_rw [hleft, hv_ext]
  rw [Finset.sum_coe_sort Q (fun i ↦ vExt i * ∑ j : P, X.toMatrix i j * vExt j)]
  refine Finset.sum_subset (Finset.subset_univ Q) fun i _ hi ↦ ?_
  simp [vExt, hi]

/-- Adjointness of `principalSubmatrix` and `zeroExtendSubmatrix` under the Frobenius inner
product: `inner ℝ X (zeroExtendSubmatrix Q W) = inner ℝ (principalSubmatrix Q X) W`. -/
theorem inner_zeroExtendSubmatrix_left [Fintype P] (Q : Finset P) (X : Matrix.SymmFrobenius P)
    (W : Matrix.SymmFrobenius ↥Q) :
    inner ℝ X (zeroExtendSubmatrix Q W) = inner ℝ (principalSubmatrix Q X) W := by
  classical
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.inner_eq_trace_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  calc ∑ k : P, ∑ q : P, X.toMatrix k q * (zeroExtendSubmatrix Q W).toMatrix q k
    _ = ∑ k ∈ Q, ∑ q ∈ Q, X.toMatrix k q * (zeroExtendSubmatrix Q W).toMatrix q k := by
        symm
        calc ∑ k ∈ Q, ∑ q ∈ Q, X.toMatrix k q * (zeroExtendSubmatrix Q W).toMatrix q k
          _ = ∑ k ∈ Q, ∑ q : P, X.toMatrix k q * (zeroExtendSubmatrix Q W).toMatrix q k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              refine Finset.sum_subset (Finset.subset_univ Q) fun q _ hq ↦ ?_
              rw [toMatrix_zeroExtendSubmatrix_apply_notMem_left Q W hq k, mul_zero]
          _ = ∑ k : P, ∑ q : P, X.toMatrix k q * (zeroExtendSubmatrix Q W).toMatrix q k := by
              refine Finset.sum_subset (Finset.subset_univ Q) fun k _ hk ↦ ?_
              exact Finset.sum_eq_zero fun q _ ↦ by
                rw [toMatrix_zeroExtendSubmatrix_apply_notMem_right Q W q hk, mul_zero]
    _ = ∑ k : ↥Q, ∑ q : ↥Q,
          (principalSubmatrix Q X).toMatrix k q * W.toMatrix q k := by
        rw [← Finset.sum_coe_sort Q]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_coe_sort Q]
        exact Finset.sum_congr rfl fun q _ ↦ by
          rw [toMatrix_zeroExtendSubmatrix_apply_mem Q W q.2 k.2,
            toMatrix_principalSubmatrix_apply]

/-- Principal submatrix of `rankOneSymm t` is `rankOneSymm (fun k : ↥Q ↦ t k.1)`. -/
@[simp] theorem principalSubmatrix_rankOneSymm (Q : Finset P) (t : P → ℝ) :
    principalSubmatrix Q (rankOneSymm t) = rankOneSymm (fun k : ↥Q ↦ t k.1) := by
  ext i j; simp

/-- `principalSubmatrix Q` maps `copositiveCone P` into `copositiveCone ↥Q`. -/
theorem principalSubmatrix_mem_copositiveCone [Fintype P] (Q : Finset P)
    {X : Matrix.SymmFrobenius P} (hX : X ∈ copositiveCone P) :
    principalSubmatrix Q X ∈ copositiveCone ↥Q := by
  classical
  intro v hv
  rw [dotProduct_mulVec_principalSubmatrix]
  refine hX _ fun k ↦ ?_
  by_cases hk : k ∈ Q
  · simp [hk, hv ⟨k, hk⟩]
  · simp [hk]

/-- `principalSubmatrix Q` maps `cpCone P` into `cpCone ↥Q`. -/
theorem principalSubmatrix_mem_cpCone [Fintype P] (Q : Finset P)
    {U : Matrix.SymmFrobenius P} (hU : U ∈ cpCone P) :
    principalSubmatrix Q U ∈ cpCone ↥Q := by
  obtain ⟨m, t, ht, rfl⟩ := mem_cpCone_iff_exists_sum.mp hU
  rw [map_sum]
  exact Submodule.sum_mem (cpCone ↥Q).toPointedCone fun i _ ↦
    (principalSubmatrix_rankOneSymm Q (t i)) ▸ rankOneSymm_mem_cpCone fun k ↦ ht i k.1

/-- `zeroExtendSubmatrix Q` maps `cpCone ↥Q` into `cpCone P`. -/
theorem zeroExtendSubmatrix_mem_cpCone [Fintype P] (Q : Finset P)
    {W : Matrix.SymmFrobenius ↥Q} (hW : W ∈ cpCone ↥Q) :
    zeroExtendSubmatrix Q W ∈ cpCone P := by
  classical
  obtain ⟨m, t, ht, rfl⟩ := mem_cpCone_iff_exists_sum.mp hW
  rw [map_sum]
  refine Submodule.sum_mem (cpCone P).toPointedCone fun i _ ↦ ?_
  let tExt : P → ℝ := fun k ↦ if hk : k ∈ Q then t i ⟨k, hk⟩ else 0
  have heq : zeroExtendSubmatrix Q (rankOneSymm (t i)) = rankOneSymm tExt := by
    ext k q
    by_cases hk : k ∈ Q <;> by_cases hq : q ∈ Q <;> simp [tExt, hk, hq]
  rw [heq]
  exact rankOneSymm_mem_cpCone fun k ↦ by
    dsimp only [tExt]; split_ifs with hk
    · exact ht i ⟨k, hk⟩
    · exact le_rfl

/-- For `X₀ ∈ copositiveCone P` and `s ∈ S` of an `IsZeroCover`, the principal submatrix
`principalSubmatrix (activeSupport τ J_part s) X₀` is positive semidefinite (`ProperCone.psdCone`),
and vanishes on the coordinatewise positive vector `tBar_* = ∑ j ∈ J_part s, τ_* j`. -/
theorem principalSubmatrix_activeSupport_mem_psdCone {ι σ : Type*} [Fintype P]
    {X₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P) {J : Finset ι} {τ : ι → P → ℝ}
    (hτ : ∀ j ∈ J, τ j ∈ normZeroSet X₀) {S : Finset σ} {J_part : σ → Finset ι}
    (hcov : IsZeroCover X₀ J τ S J_part) (hJne : J.Nonempty) {s : σ} (hs : s ∈ S) :
    principalSubmatrix (activeSupport τ J_part s) X₀ ∈
      ProperCone.psdCone ↥(activeSupport τ J_part s) := by
  classical
  let P_s := activeSupport τ J_part s
  let tBar : ↥P_s → ℝ := fun k ↦ ∑ j ∈ J_part s, τ j k.1
  have htBar_pos : ∀ k : ↥P_s, 0 < tBar k := fun k ↦ by
    obtain ⟨j₀, hj₀, hk_supp⟩ := mem_activeSupport_iff.mp k.2
    have hnn : ∀ j ∈ J_part s, ∀ x : P, 0 ≤ τ j x := fun j hj x ↦
      (hτ j (hcov.part_subset hs hj)).1.1 x
    exact Finset.sum_pos' (fun j hj ↦ hnn j hj k.1)
      ⟨j₀, hj₀, (mem_vecSupp_iff_pos_of_nonneg (hnn j₀ hj₀)).mp hk_supp⟩
  have hmulVec0 : (principalSubmatrix P_s X₀).toMatrix *ᵥ tBar = 0 := by
    ext k
    simp only [Matrix.mulVec, dotProduct, toMatrix_principalSubmatrix_apply, tBar, Finset.mul_sum,
      Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hXτ : (X₀.toMatrix *ᵥ τ j) k.1 = 0 :=
      mem_zeroAnnihilator_iff.mp (activeSupport_subset_zeroAnnihilator hcov hs hj k.2)
    rw [← hXτ, Finset.sum_coe_sort P_s (fun x ↦ X₀.toMatrix k.1 x * τ j x)]
    refine Finset.sum_subset (Finset.subset_univ P_s) fun q _ hq ↦ ?_
    have hq_not : q ∉ vecSupp (τ j) := fun h ↦ hq (vecSupp_subset_activeSupport τ J_part hj h)
    rw [notMem_vecSupp_iff.mp hq_not, mul_zero]
  have hsum_pos : 0 < ∑ k : ↥P_s, tBar k := by
    obtain ⟨j₀, hj₀⟩ := hcov.part_nonempty hJne hs
    obtain ⟨k₀, hk₀⟩ :=
      vecSupp_nonempty_of_mem_piStdSimplex (hτ j₀ (hcov.part_subset hs hj₀)).1
    exact Finset.sum_pos' (fun k _ ↦ (htBar_pos k).le)
      ⟨⟨k₀, vecSupp_subset_activeSupport τ J_part hj₀ hk₀⟩, Finset.mem_univ _, htBar_pos _⟩
  let tNorm : ↥P_s → ℝ := (∑ k : ↥P_s, tBar k)⁻¹ • tBar
  have htNorm_pos : ∀ k : ↥P_s, 0 < tNorm k := fun k ↦
    mul_pos (inv_pos.mpr hsum_pos) (htBar_pos k)
  have htNorm_quad : tNorm ⬝ᵥ ((principalSubmatrix P_s X₀).toMatrix *ᵥ tNorm) = 0 := by
    simp only [tNorm, Matrix.mulVec_smul, hmulVec0, smul_zero, dotProduct_zero]
  exact (mem_psdCone_of_mem_copositiveCone_of_pos_quadForm_eq_zero
    (principalSubmatrix_mem_copositiveCone P_s hX₀) htNorm_pos htNorm_quad).2

/-- **Kernel characterization `eq (Hs)`**: for `X₀ ∈ copositiveCone P`, nonempty `normZeroSet X₀`,
vertex indexing `(J, τ)`, maximal cover `(S, J_part)`, and `s ∈ S`, the kernel of
`principalSubmatrix (activeSupport τ J_part s) X₀` equals the linear span of the restricted
vertices `{fun k ↦ τ j k.1 | j ∈ J_part s}`. -/
theorem kerSubspace_principalSubmatrix_activeSupport {ι σ : Type*} [Fintype P]
    {X₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P)
    (hne : (normZeroSet X₀).Nonempty) {J : Finset ι} {τ : ι → P → ℝ}
    (hJ : IsZeroVertexIndexing X₀ J τ) {S : Finset σ} {J_part : σ → Finset ι}
    (hmax : IsMaximalZeroCover X₀ J τ S J_part) {s : σ} (hs : s ∈ S) :
    kerSubspace (principalSubmatrix (activeSupport τ J_part s) X₀).toMatrix =
      Submodule.span ℝ (Set.range fun j : ↥(J_part s) ↦
        fun k : ↥(activeSupport τ J_part s) ↦ τ j.1 k.1) := by
  classical
  have hJne : J.Nonempty := (hJ.nonempty_iff hX₀).mpr hne
  have hτ : ∀ j ∈ J, τ j ∈ normZeroSet X₀ := fun j hj ↦ hJ.mem_normZeroSet hj
  let P_s := activeSupport τ J_part s
  let Xs := principalSubmatrix P_s X₀
  have hXs_psd : Xs.toMatrix.PosSemidef :=
    ProperCone.mem_psdCone_iff.mp
      (principalSubmatrix_activeSupport_mem_psdCone hX₀ hτ hmax.1 hJne hs)
  have hker_tau : ∀ j ∈ J_part s,
      (fun k : ↥P_s ↦ τ j k.1) ∈ kerSubspace Xs.toMatrix := fun j hj ↦ by
    ext k
    change ∑ x : ↥P_s, X₀.toMatrix k.1 x.1 * τ j x.1 = 0
    have hXτ : (X₀.toMatrix *ᵥ τ j) k.1 = 0 :=
      mem_zeroAnnihilator_iff.mp (activeSupport_subset_zeroAnnihilator hmax.1 hs hj k.2)
    rw [← hXτ, Finset.sum_coe_sort P_s (fun x ↦ X₀.toMatrix k.1 x * τ j x)]
    refine Finset.sum_subset (Finset.subset_univ P_s) fun q _ hq ↦ ?_
    have hq_not : q ∉ vecSupp (τ j) := fun h ↦ hq (vecSupp_subset_activeSupport τ J_part hj h)
    rw [notMem_vecSupp_iff.mp hq_not, mul_zero]
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · let tBar : ↥P_s → ℝ := fun k ↦ ∑ j ∈ J_part s, τ j k.1
    have htBar_pos : ∀ k : ↥P_s, 0 < tBar k := fun k ↦ by
      obtain ⟨j₀, hj₀, hk_supp⟩ := mem_activeSupport_iff.mp k.2
      have hnn : ∀ j ∈ J_part s, ∀ x : P, 0 ≤ τ j x := fun j hj x ↦
        (hτ j (hmax.1.part_subset hs hj)).1.1 x
      exact Finset.sum_pos' (fun j hj ↦ hnn j hj k.1)
        ⟨j₀, hj₀, (mem_vecSupp_iff_pos_of_nonneg (hnn j₀ hj₀)).mp hk_supp⟩
    have htBar_ker : tBar ∈ kerSubspace Xs.toMatrix := by
      have hsum : (∑ j ∈ J_part s, fun k : ↥P_s ↦ τ j k.1) ∈ kerSubspace Xs.toMatrix :=
        Submodule.sum_mem _ fun j hj ↦ hker_tau j hj
      convert hsum using 1
      ext k; simp [tBar]
    have hker_ext := span_extremePoints_kerSimplex_eq_kerSubspace htBar_ker htBar_pos
    rw [← hker_ext, Submodule.span_le]
    intro v hv
    have hv_simp : v ∈ kerSimplex Xs.toMatrix := extremePoints_subset hv
    let vExt : P → ℝ := fun k ↦ if hk : k ∈ P_s then v ⟨k, hk⟩ else 0
    have hvExt_zero : vExt ∈ normZeroSet X₀ := by
      refine ⟨⟨fun k ↦ ?_, ?_⟩, ?_⟩
      · dsimp only [vExt]; split_ifs with hk
        · exact hv_simp.2.1 ⟨k, hk⟩
        · exact le_rfl
      · calc ∑ k : P, vExt k
          _ = ∑ k ∈ P_s, vExt k := by
              symm
              refine Finset.sum_subset (Finset.subset_univ P_s) fun k _ hk ↦ ?_
              simp [vExt, hk]
          _ = ∑ k : ↥P_s, v k := by
              rw [← Finset.sum_coe_sort P_s]
              exact Finset.sum_congr rfl fun k _ ↦ by simp [vExt, k.2]
          _ = 1 := hv_simp.2.2
      · have hker0 : Xs.toMatrix *ᵥ v = 0 := LinearMap.mem_ker.mp hv_simp.1
        rw [← dotProduct_mulVec_principalSubmatrix P_s X₀ v, hker0, dotProduct_zero]
    have hvExt_conv : vExt ∈ convexHull ℝ (τ '' (J : Set ι)) := by
      rw [hJ.2, convexHull_zeroVertexSet hX₀]
      exact subset_convexHull ℝ _ hvExt_zero
    obtain ⟨w, hw₀, hw₁, hw_eq⟩ := mem_convexHull_image_finset_iff.mp hvExt_conv
    let J₀ : Finset ι := J.filter fun i ↦ 0 < w i
    have hvExt_eq_J₀ : ∑ i ∈ J₀, w i • τ i = vExt := by
      rw [← hw_eq]
      refine Finset.sum_subset (Finset.filter_subset _ J) fun i hi hi0 ↦ ?_
      have hle : w i ≤ 0 := not_lt.mp fun hpos ↦ hi0 (Finset.mem_filter.mpr ⟨hi, hpos⟩)
      rw [le_antisymm hle (hw₀ i hi), zero_smul]
    have hw_sum_J₀ : ∑ i ∈ J₀, w i = 1 := by
      rw [← hw₁]
      refine Finset.sum_subset (Finset.filter_subset _ J) fun i hi hi0 ↦ ?_
      have hle : w i ≤ 0 := not_lt.mp fun hpos ↦ hi0 (Finset.mem_filter.mpr ⟨hi, hpos⟩)
      exact le_antisymm hle (hw₀ i hi)
    have hJ₀_ne : J₀.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hw_sum_J₀
    have hcompat_Js : ∀ i ∈ J₀, ∀ j ∈ J_part s, ZeroCompatible X₀ (τ j) (τ i) := by
      intro i hi j hj
      have hiJ : i ∈ J := (Finset.mem_filter.mp hi).1
      have hwi : 0 < w i := (Finset.mem_filter.mp hi).2
      have hjJ : j ∈ J := hmax.1.part_subset hs hj
      rw [zeroCompatible_iff_dotProduct_eq_zero hX₀ (hτ j hjJ) (hτ i hiJ)]
      have hsum0 : ∑ a ∈ J₀, w a * (τ a ⬝ᵥ (X₀.toMatrix *ᵥ τ j)) = 0 := by
        have hdot : vExt ⬝ᵥ (X₀.toMatrix *ᵥ τ j) = 0 := by
          change ∑ k : P, vExt k * (X₀.toMatrix *ᵥ τ j) k = 0
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hk : k ∈ P_s
          · rw [mem_zeroAnnihilator_iff.mp (activeSupport_subset_zeroAnnihilator hmax.1 hs hj hk),
              mul_zero]
          · simp [vExt, hk]
        rw [← hdot, ← hvExt_eq_J₀, sum_dotProduct]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [smul_dotProduct, smul_eq_mul]
      have hnonneg : ∀ a ∈ J₀, 0 ≤ w a * (τ a ⬝ᵥ (X₀.toMatrix *ᵥ τ j)) := fun a ha ↦ by
        have haJ := (Finset.mem_filter.mp ha).1
        have hXj := mulVec_nonneg_of_mem_copositiveCone_of_quadForm_eq_zero hX₀
          (hτ j hjJ).1.1 (hτ j hjJ).2
        exact mul_nonneg (hw₀ a haJ)
          (Finset.sum_nonneg fun k _ ↦ mul_nonneg ((hτ a haJ).1.1 k) (hXj k))
      have hai := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i hi
      have hdot0 : τ i ⬝ᵥ (X₀.toMatrix *ᵥ τ j) = 0 := (mul_eq_zero.mp hai).resolve_left hwi.ne'
      have hcomm := (zeroCompatible_iff_dotProduct_eq_zero hX₀ (hτ i hiJ) (hτ j hjJ)).mpr hdot0
      exact (zeroCompatible_iff_dotProduct_eq_zero hX₀ (hτ j hjJ) (hτ i hiJ)).mp
        ((zeroCompatible_comm hX₀ (hτ i hiJ) (hτ j hjJ)).mp hcomm)
    have hJ₀_cl : IsZeroClique X₀ J τ J₀ := by
      refine ⟨Finset.filter_subset _ J, hJ₀_ne, fun a ha b hb ↦ ?_⟩
      have haJ := (Finset.mem_filter.mp ha).1
      have hwa := (Finset.mem_filter.mp ha).2
      have hbJ := (Finset.mem_filter.mp hb).1
      have hwb := (Finset.mem_filter.mp hb).2
      rw [zeroCompatible_iff_dotProduct_eq_zero hX₀ (hτ a haJ) (hτ b hbJ)]
      have hexp : ∑ x ∈ J₀, ∑ y ∈ J₀, (w x * w y) * (τ x ⬝ᵥ (X₀.toMatrix *ᵥ τ y)) = 0 := by
        rw [← hvExt_zero.2, ← hvExt_eq_J₀, Matrix.mulVec_sum, dotProduct_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [sum_dotProduct]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          Matrix.IsSymm.dotProduct_mulVec_comm X₀.isSymm_toMatrix (x := τ y) (y := τ x)]
        ring
      have hnonneg : ∀ x ∈ J₀, ∀ y ∈ J₀,
          0 ≤ (w x * w y) * (τ x ⬝ᵥ (X₀.toMatrix *ᵥ τ y)) := fun x hx y hy ↦ by
        have hxJ := (Finset.mem_filter.mp hx).1
        have hyJ := (Finset.mem_filter.mp hy).1
        have hXy := mulVec_nonneg_of_mem_copositiveCone_of_quadForm_eq_zero hX₀
          (hτ y hyJ).1.1 (hτ y hyJ).2
        exact mul_nonneg (mul_nonneg (hw₀ x hxJ) (hw₀ y hyJ))
          (Finset.sum_nonneg fun k _ ↦ mul_nonneg ((hτ x hxJ).1.1 k) (hXy k))
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
        Finset.sum_nonneg fun y hy ↦ hnonneg x hx y hy).mp hexp a ha
      have hab := (Finset.sum_eq_zero_iff_of_nonneg fun y hy ↦ hnonneg a ha y hy).mp hall b hb
      exact (mul_eq_zero.mp hab).resolve_left (mul_pos hwa hwb).ne'
    have hJ₀_sub_Js : J₀ ⊆ J_part s := by
      have hJs_max : IsMaximalZeroClique X₀ J τ (J_part s) :=
        ((isMaximalZeroCover_iff_maximalCliques hX₀ hτ hJne).mp hmax).2.1 s hs
      have hunion_cl : IsZeroClique X₀ J τ (J_part s ∪ J₀) := by
        obtain ⟨j₀, hj₀⟩ := hmax.1.part_nonempty hJne hs
        refine ⟨Finset.union_subset (hmax.1.part_subset hs) (Finset.filter_subset _ J),
          ⟨j₀, Finset.mem_union_left J₀ hj₀⟩, fun a ha b hb ↦ ?_⟩
        rcases Finset.mem_union.mp ha with ha1 | ha2 <;>
          rcases Finset.mem_union.mp hb with hb1 | hb2
        · exact hmax.1.2.2.1 s hs a ha1 b hb1
        · exact hcompat_Js b hb2 a ha1
        · exact (zeroCompatible_comm hX₀ (hτ a (Finset.mem_filter.mp ha2).1)
            (hτ b (hmax.1.part_subset hs hb1))).mpr (hcompat_Js a ha2 b hb1)
        · exact hJ₀_cl.2.2 a ha2 b hb2
      have heq := hJs_max.2 (J_part s ∪ J₀) hunion_cl Finset.subset_union_left
      exact heq ▸ Finset.subset_union_right
    have hv_eq : v = ∑ i ∈ J₀, w i • (fun k : ↥P_s ↦ τ i k.1) := by
      ext k
      have hk := congrFun hvExt_eq_J₀ k.1
      simp only [vExt, k.2, ↓reduceDIte] at hk
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hk.symm
    rw [hv_eq]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨i, hJ₀_sub_Js hi⟩, rfl⟩
  · rintro _ ⟨j, rfl⟩
    exact hker_tau j.1 j.2

end BlockSubmatrices

end Papers.arxiv_2404_17375
