module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roja Hosseinzadeh, Tatjana Petek, "Maps
   preserving ascent/descent of triple Jordan product", arXiv:2402.19130,
   https://arxiv.org/abs/2402.19130. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Papers.arxiv_2402_19130.AlgebraicDegreeTwo
public import Papers.arxiv_2402_19130.Basic
public import Papers.arxiv_2402_19130.PencilAndAdjacency
public import Papers.arxiv_2402_19130.TripleProductLemmas

import PaperLib.Analysis.OperatorTheory.ElementaryOperator.LocalAlgebraic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.Dual.Submodule

/-!
# Section 3 Structural Reductions for Triple Jordan Product Ascent/Descent Preservers

Formalizes the Section 3 reductions of Hosseinzadeh and Petek (`arXiv:2402.19130`) for surjective
maps $\phi : \mathcal{B}(\mathcal{X}) \to \mathcal{B}(\mathcal{X})$ preserving either the ascent
$\alpha(ABA) = \alpha(\phi(A)\phi(B)\phi(A))$ or the descent
$\delta(ABA) = \delta(\phi(A)\phi(B)\phi(A))$ of triple Jordan products, together with pre-adjoint
ascent/descent duality on reflexive Banach spaces:

1. Preserver predicates `PreservesTripleAscent`, `PreservesTripleDescent`,
   `PreservesTripleMatAscent`, `PreservesTripleMatDescent`.
2. Preservation of $0$, rank-one operators, and rank-one nilpotents in both directions
   (`map_eq_zero_iff_of_preservesTriple`, `isRankOneOp_map_iff_of_preservesTriple`,
   `map_mem_rankOneNilpotents_iff_of_preservesTriple`, `mapsTo_and_surjOn_rankOneNilpotents`).
3. Preservation of linear dependence and rank-one nilpotent adjacency (`prop:sim`, `cor1`) on
   $\mathcal{N}_1(\mathcal{X})$ (`rankOneNilpotent_dep_and_adj_iff`).
4. Ray-fixing scalar-factor reduction (`exists_smul_of_triple_and_rayFixing`) using `lemma_N1` and
   `lemma_tech_ii_finiteRank`.
5. Finite-rank pre-adjoint ascent/descent duality on reflexive Banach spaces
   (`operatorAscent_precomp_eq_operatorDescent`, `operatorDescent_precomp_eq_operatorAscent`).

## Main declarations

- **Preserver predicates**: `PreservesTripleAscent`, `PreservesTripleDescent`,
  `PreservesTripleMatAscent`, `PreservesTripleMatDescent`.
- **Section 3 reductions**: `map_eq_zero_iff_of_preservesTriple`,
  `isRankOneOp_map_iff_of_preservesTriple`, `map_mem_rankOneNilpotents_iff_of_preservesTriple`,
  `mapsTo_and_surjOn_rankOneNilpotents`, `rankOneNilpotent_dep_and_adj_iff`,
  `exists_smul_of_triple_and_rayFixing`.
- **Pre-adjoint ascent/descent duality**: `operatorAscent_precomp_eq_operatorDescent`,
  `operatorDescent_precomp_eq_operatorAscent`.

## Source correspondence

Corresponds to `arXiv:2402.19130` (`main.tex`, compiled text only):
- Section 1, Theorem 1.1 hypotheses: `PreservesTripleAscent`, `PreservesTripleDescent`,
  `PreservesTripleMatAscent`, `PreservesTripleMatDescent`.
- Section 3 (`Proof of the main result`):
  `map_eq_zero_iff_of_preservesTriple`, `isRankOneOp_map_iff_of_preservesTriple`,
  `map_mem_rankOneNilpotents_iff_of_preservesTriple`, `mapsTo_and_surjOn_rankOneNilpotents`,
  `rankOneNilpotent_dep_and_adj_iff`, `exists_smul_of_triple_and_rayFixing`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_19130

/-! ### 1. Triple Jordan Product Ascent and Descent Preserver Predicates -/

section PreserverDefs

/-- A map $\phi : \mathcal{B}(\mathcal{X}) \to \mathcal{B}(\mathcal{X})$ preserves the ascent of
triple Jordan products if $\alpha(ABA) = \alpha(\phi(A)\phi(B)\phi(A))$ for all $A, B$. -/
@[expose] def PreservesTripleAscent {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (φ : (X →L[𝕜] X) → (X →L[𝕜] X)) : Prop :=
  ∀ A B : X →L[𝕜] X, operatorAscent (A * B * A) = operatorAscent (φ A * φ B * φ A)

/-- Definitional expansion of `PreservesTripleAscent`. -/
theorem preservesTripleAscent_def {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (φ : (X →L[𝕜] X) → (X →L[𝕜] X)) :
    PreservesTripleAscent φ =
      (∀ A B : X →L[𝕜] X, operatorAscent (A * B * A) = operatorAscent (φ A * φ B * φ A)) := rfl

/-- Characterization of `PreservesTripleAscent`. -/
@[simp, grind =] theorem preservesTripleAscent_iff {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] (φ : (X →L[𝕜] X) → (X →L[𝕜] X)) :
    PreservesTripleAscent φ ↔
      ∀ A B : X →L[𝕜] X, operatorAscent (A * B * A) = operatorAscent (φ A * φ B * φ A) := Iff.rfl

/-- A map $\phi : \mathcal{B}(\mathcal{X}) \to \mathcal{B}(\mathcal{X})$ preserves the descent of
triple Jordan products if $\delta(ABA) = \delta(\phi(A)\phi(B)\phi(A))$ for all $A, B$. -/
@[expose] def PreservesTripleDescent {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (φ : (X →L[𝕜] X) → (X →L[𝕜] X)) : Prop :=
  ∀ A B : X →L[𝕜] X, operatorDescent (A * B * A) = operatorDescent (φ A * φ B * φ A)

/-- Definitional expansion of `PreservesTripleDescent`. -/
theorem preservesTripleDescent_def {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (φ : (X →L[𝕜] X) → (X →L[𝕜] X)) :
    PreservesTripleDescent φ =
      (∀ A B : X →L[𝕜] X, operatorDescent (A * B * A) = operatorDescent (φ A * φ B * φ A)) := rfl

/-- Characterization of `PreservesTripleDescent`. -/
@[simp, grind =] theorem preservesTripleDescent_iff {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] (φ : (X →L[𝕜] X) → (X →L[𝕜] X)) :
    PreservesTripleDescent φ ↔
      ∀ A B : X →L[𝕜] X, operatorDescent (A * B * A) = operatorDescent (φ A * φ B * φ A) :=
  Iff.rfl

/-- A map $\phi : M_n(R) \to M_n(R)$ preserves the ascent of triple Jordan products if
$\alpha(ABA) = \alpha(\phi(A)\phi(B)\phi(A))$ for all $A, B \in M_n(R)$. -/
@[expose] def PreservesTripleMatAscent {R : Type*} [CommSemiring R] {n : ℕ}
    (φ : Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ A B : Matrix (Fin n) (Fin n) R, matrixAscent (A * B * A) = matrixAscent (φ A * φ B * φ A)

/-- Definitional expansion of `PreservesTripleMatAscent`. -/
theorem preservesTripleMatAscent_def {R : Type*} [CommSemiring R] {n : ℕ}
    (φ : Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R) :
    PreservesTripleMatAscent φ =
      (∀ A B : Matrix (Fin n) (Fin n) R,
        matrixAscent (A * B * A) = matrixAscent (φ A * φ B * φ A)) := rfl

/-- Characterization of `PreservesTripleMatAscent`. -/
@[simp, grind =] theorem preservesTripleMatAscent_iff {R : Type*} [CommSemiring R] {n : ℕ}
    (φ : Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R) :
    PreservesTripleMatAscent φ ↔
      ∀ A B : Matrix (Fin n) (Fin n) R,
        matrixAscent (A * B * A) = matrixAscent (φ A * φ B * φ A) := Iff.rfl

/-- A map $\phi : M_n(R) \to M_n(R)$ preserves the descent of triple Jordan products if
$\delta(ABA) = \delta(\phi(A)\phi(B)\phi(A))$ for all $A, B \in M_n(R)$. -/
@[expose] def PreservesTripleMatDescent {R : Type*} [CommSemiring R] {n : ℕ}
    (φ : Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ A B : Matrix (Fin n) (Fin n) R, matrixDescent (A * B * A) = matrixDescent (φ A * φ B * φ A)

/-- Definitional expansion of `PreservesTripleMatDescent`. -/
theorem preservesTripleMatDescent_def {R : Type*} [CommSemiring R] {n : ℕ}
    (φ : Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R) :
    PreservesTripleMatDescent φ =
      (∀ A B : Matrix (Fin n) (Fin n) R,
        matrixDescent (A * B * A) = matrixDescent (φ A * φ B * φ A)) := rfl

/-- Characterization of `PreservesTripleMatDescent`. -/
@[simp, grind =] theorem preservesTripleMatDescent_iff {R : Type*} [CommSemiring R] {n : ℕ}
    (φ : Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R) :
    PreservesTripleMatDescent φ ↔
      ∀ A B : Matrix (Fin n) (Fin n) R,
        matrixDescent (A * B * A) = matrixDescent (φ A * φ B * φ A) := Iff.rfl

end PreserverDefs

/-! ### 2. Section 3 Reductions: Zero, Rank-One, and Nilpotent Preservation -/

section StepOneReductions

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Surjective maps preserving ascent or descent of triple Jordan products preserve $0$ in both
directions (`lem:0`). -/
theorem map_eq_zero_iff_of_preservesTriple (hX : 3 ≤ Module.rank 𝕜 X)
    {φ : (X →L[𝕜] X) → (X →L[𝕜] X)} (hsurj : Function.Surjective φ)
    (hpres : PreservesTripleAscent φ ∨ PreservesTripleDescent φ) (A : X →L[𝕜] X) :
    φ A = 0 ↔ A = 0 := by
  rcases hpres with hasc | hdsc
  · rw [(lemma_0 hX (φ A)).1, (lemma_0 hX A).1]
    refine ⟨fun hall T ↦ ?_, fun hall S ↦ ?_⟩
    · have h1 := hall (φ T)
      rwa [← hasc A T, ← hasc T A] at h1
    · obtain ⟨T, rfl⟩ := hsurj S
      have h1 := hall T
      rwa [hasc A T, hasc T A] at h1
  · rw [(lemma_0 hX (φ A)).2, (lemma_0 hX A).2]
    refine ⟨fun hall T ↦ ?_, fun hall S ↦ ?_⟩
    · have h1 := hall (φ T)
      rwa [← hdsc A T, ← hdsc T A] at h1
    · obtain ⟨T, rfl⟩ := hsurj S
      have h1 := hall T
      rwa [hdsc A T, hdsc T A] at h1

/-- Surjective maps preserving ascent or descent of triple Jordan products preserve rank-one
operators in both directions (`rk1`). -/
theorem isRankOneOp_map_iff_of_preservesTriple (hX : 3 ≤ Module.rank 𝕜 X)
    {φ : (X →L[𝕜] X) → (X →L[𝕜] X)} (hsurj : Function.Surjective φ)
    (hpres : PreservesTripleAscent φ ∨ PreservesTripleDescent φ) (A : X →L[𝕜] X) :
    IsRankOneOp (φ A) ↔ IsRankOneOp A := by
  by_cases hA0 : A = 0
  · have hφ0 : φ A = 0 := (map_eq_zero_iff_of_preservesTriple hX hsurj hpres A).mpr hA0
    rw [hφ0, hA0]
  · have hφA0 : φ A ≠ 0 := mt (map_eq_zero_iff_of_preservesTriple hX hsurj hpres A).mp hA0
    rcases hpres with hasc | hdsc
    · rw [(lemma_rk1 hX hφA0).1, (lemma_rk1 hX hA0).1]
      refine ⟨fun hall T ↦ ?_, fun hall S ↦ ?_⟩
      · have h1 := hall (φ T)
        rwa [← hasc A T, ← hasc T A] at h1
      · obtain ⟨T, rfl⟩ := hsurj S
        have h1 := hall T
        rwa [hasc A T, hasc T A] at h1
    · rw [(lemma_rk1 hX hφA0).2, (lemma_rk1 hX hA0).2]
      refine ⟨fun hall T ↦ ?_, fun hall S ↦ ?_⟩
      · have h1 := hall (φ T)
        rwa [← hdsc A T, ← hdsc T A] at h1
      · obtain ⟨T, rfl⟩ := hsurj S
        have h1 := hall T
        rwa [hdsc A T, hdsc T A] at h1

private lemma mem_rankOneNilpotents_iff_isRankOneOp_and_not_smul_idem
    (T : X →L[𝕜] X) :
    T ∈ rankOneNilpotents 𝕜 X ↔
      IsRankOneOp T ∧ ¬ ∃ c : 𝕜, ∃ P ∈ rankOneIdempotents 𝕜 X, c ≠ 0 ∧ T = c • P := by
  refine ⟨fun hT ↦ ⟨hT.1, ?_⟩, fun ⟨hro, hnot⟩ ↦ ?_⟩
  · rintro ⟨c, P, hP, hc, rfl⟩
    have hsq0 : (c • P) ^ 2 = 0 := ((mem_rankOneNilpotents_iff_sq_eq_zero _).mp hT).2
    have h0 : (c ^ 2) • P = 0 := by
      calc (c ^ 2) • P = (c ^ 2) • (P * P) := by rw [hP.2]
        _ = (c • P) * (c • P) := by rw [sq, smul_mul_smul_comm]
        _ = (c • P) ^ 2 := by rw [← sq]
        _ = 0 := hsq0
    have hP0 : P = 0 := (smul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hc)
    have hrk := hP.1; rw [isRankOneOp_def, hP0] at hrk; simp at hrk
  · obtain ⟨x, f, hx, hf, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp T).mp hro
    refine (rankOneOp_mem_rankOneNilpotents_iff x f).mpr ⟨hx, hf, ?_⟩
    by_contra hfx
    refine hnot ⟨f x, rankOneOp x ((f x)⁻¹ • f), ?_, hfx, ?_⟩
    · rw [rankOneOp_mem_rankOneIdempotents_iff]
      refine ⟨hx, fun h0 ↦ hf ?_, ?_⟩
      · have h1 := congrArg ((f x) • ·) h0
        rw [smul_smul, mul_inv_cancel₀ hfx, one_smul, smul_zero] at h1
        exact h1
      · simp [inv_mul_cancel₀ hfx]
    · ext y; simp [rankOneOp_apply, smul_smul, mul_inv_cancel_left₀ hfx]

/-- Surjective maps preserving ascent or descent of triple Jordan products preserve rank-one
nilpotents in both directions (`lem:p1`). -/
theorem map_mem_rankOneNilpotents_iff_of_preservesTriple (hX : 3 ≤ Module.rank 𝕜 X)
    {φ : (X →L[𝕜] X) → (X →L[𝕜] X)} (hsurj : Function.Surjective φ)
    (hpres : PreservesTripleAscent φ ∨ PreservesTripleDescent φ) (A : X →L[𝕜] X) :
    φ A ∈ rankOneNilpotents 𝕜 X ↔ A ∈ rankOneNilpotents 𝕜 X := by
  rw [mem_rankOneNilpotents_iff_isRankOneOp_and_not_smul_idem (φ A),
    mem_rankOneNilpotents_iff_isRankOneOp_and_not_smul_idem A]
  refine and_congr (isRankOneOp_map_iff_of_preservesTriple hX hsurj hpres A) ?_
  by_cases hA : IsRankOneOp A
  · have hφA : IsRankOneOp (φ A) :=
      (isRankOneOp_map_iff_of_preservesTriple hX hsurj hpres A).mpr hA
    refine not_congr ?_
    rcases hpres with hasc | hdsc
    · rw [(lemma_p1 hX hφA).1, (lemma_p1 hX hA).1]
      refine ⟨fun hall T ↦ ?_, fun hall S ↦ ?_⟩
      · have h1 := hall (φ T); rwa [← hasc A T] at h1
      · obtain ⟨T, rfl⟩ := hsurj S; have h1 := hall T; rwa [hasc A T] at h1
    · rw [(lemma_p1 hX hφA).2, (lemma_p1 hX hA).2]
      refine ⟨fun hall T ↦ ?_, fun hall S ↦ ?_⟩
      · have h1 := hall (φ T); rwa [← hdsc A T] at h1
      · obtain ⟨T, rfl⟩ := hsurj S; have h1 := hall T; rwa [hdsc A T] at h1
  · have hφA : ¬ IsRankOneOp (φ A) :=
      mt (isRankOneOp_map_iff_of_preservesTriple hX hsurj hpres A).mp hA
    have hsmul_ro : ∀ (c : 𝕜) (P : X →L[𝕜] X),
        P ∈ rankOneIdempotents 𝕜 X → c ≠ 0 → IsRankOneOp (c • P) := by
      intro c P hP hc
      obtain ⟨x, f, hx, hf, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp P).mp hP.1
      have heq : c • rankOneOp x f = rankOneOp (c • x) f := by
        ext z; simp only [smul_apply, rankOneOp_apply, smul_smul, mul_comm]
      rw [heq]
      exact (isRankOneOp_iff_exists_rankOneOp _).mpr ⟨c • x, f, smul_ne_zero hc hx, hf, rfl⟩
    refine ⟨fun _ ⟨c, P, hP, hc, hAP⟩ ↦ hA (hAP ▸ hsmul_ro c P hP hc),
      fun _ ⟨c, P, hP, hc, hφAP⟩ ↦ hφA (hφAP ▸ hsmul_ro c P hP hc)⟩

/-- A surjective preserver of triple Jordan product ascent or descent maps $\mathcal{N}_1(X)$
surjectively onto $\mathcal{N}_1(X)$. -/
theorem mapsTo_and_surjOn_rankOneNilpotents (hX : 3 ≤ Module.rank 𝕜 X)
    {φ : (X →L[𝕜] X) → (X →L[𝕜] X)} (hsurj : Function.Surjective φ)
    (hpres : PreservesTripleAscent φ ∨ PreservesTripleDescent φ) :
    Set.MapsTo φ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X) ∧
      Set.SurjOn φ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X) := by
  refine ⟨fun T hT ↦ (map_mem_rankOneNilpotents_iff_of_preservesTriple hX hsurj hpres T).mpr hT,
    fun S hS ↦ ?_⟩
  obtain ⟨T, rfl⟩ := hsurj S
  exact ⟨T, (map_mem_rankOneNilpotents_iff_of_preservesTriple hX hsurj hpres T).mp hS, rfl⟩

/-- Nonzero scalar multiples preserve membership in $\mathcal{N}_1(\mathcal{X})$. -/
theorem smul_rankOneNilp_mem {N : X →L[𝕜] X} (hN : N ∈ rankOneNilpotents 𝕜 X)
    {c : 𝕜} (hc : c ≠ 0) : c • N ∈ rankOneNilpotents 𝕜 X := by
  obtain ⟨x, f, hx, hf, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp N).mp hN.1
  have hfx : f x = 0 := ((rankOneOp_mem_rankOneNilpotents_iff x f).mp hN).2.2
  have heq : c • rankOneOp x f = rankOneOp (c • x) f := by
    ext z; simp only [smul_apply, rankOneOp_apply, smul_smul, mul_comm]
  rw [heq, rankOneOp_mem_rankOneNilpotents_iff]
  exact ⟨smul_ne_zero hc hx, hf, by simp [hfx]⟩

/-- A preserver of triple Jordan product ascent or descent preserves membership of $NMN$ in
$\mathcal{N}_1(\mathcal{X})$ whenever $N, \phi(N) \in \mathcal{N}_1(\mathcal{X})$. -/
theorem triple_rankOneNilp_mem_iff_of_preservesTriple
    {φ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hpres : PreservesTripleAscent φ ∨ PreservesTripleDescent φ)
    {N M : X →L[𝕜] X} (hN : N ∈ rankOneNilpotents 𝕜 X) (hφN : φ N ∈ rankOneNilpotents 𝕜 X) :
    N * M * N ∈ rankOneNilpotents 𝕜 X ↔ φ N * φ M * φ N ∈ rankOneNilpotents 𝕜 X := by
  have hrk1 : Module.rank 𝕜 (LinearMap.range ((N * M * N : X →L[𝕜] X) : Module.End 𝕜 X)) ≤ 1 := by
    have hle : LinearMap.range ((N * M * N : X →L[𝕜] X) : Module.End 𝕜 X) ≤
        LinearMap.range (N : Module.End 𝕜 X) := by
      rintro _ ⟨y, rfl⟩; exact ⟨M (N y), rfl⟩
    exact (Submodule.rank_mono hle).trans (le_of_eq hN.1)
  have hrk2 : Module.rank 𝕜
      (LinearMap.range ((φ N * φ M * φ N : X →L[𝕜] X) : Module.End 𝕜 X)) ≤ 1 := by
    have hle : LinearMap.range ((φ N * φ M * φ N : X →L[𝕜] X) : Module.End 𝕜 X) ≤
        LinearMap.range (φ N : Module.End 𝕜 X) := by
      rintro _ ⟨y, rfl⟩; exact ⟨φ M (φ N y), rfl⟩
    exact (Submodule.rank_mono hle).trans (le_of_eq hφN.1)
  rcases hpres with hasc | hdsc
  · rw [mem_rankOneNilpotents_iff_operatorAscent_eq_two hrk1,
      mem_rankOneNilpotents_iff_operatorAscent_eq_two hrk2, hasc N M]
  · rw [mem_rankOneNilpotents_iff_operatorDescent_eq_two hrk1,
      mem_rankOneNilpotents_iff_operatorDescent_eq_two hrk2, hdsc N M]

/-- A preserver of triple Jordan product ascent or descent also preserves membership of $MNM$ in
$\mathcal{N}_1(\mathcal{X})$ whenever $N, \phi(N) \in \mathcal{N}_1(\mathcal{X})$. -/
theorem right_triple_rankOneNilp_mem_iff_of_preservesTriple
    {φ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hpres : PreservesTripleAscent φ ∨ PreservesTripleDescent φ)
    {N M : X →L[𝕜] X} (hN : N ∈ rankOneNilpotents 𝕜 X) (hφN : φ N ∈ rankOneNilpotents 𝕜 X) :
    M * N * M ∈ rankOneNilpotents 𝕜 X ↔ φ M * φ N * φ M ∈ rankOneNilpotents 𝕜 X := by
  have hrk1 : Module.rank 𝕜 (LinearMap.range ((M * N * M : X →L[𝕜] X) : Module.End 𝕜 X)) ≤ 1 := by
    have hle : LinearMap.range ((M * N * M : X →L[𝕜] X) : Module.End 𝕜 X) ≤
        (LinearMap.range (N : Module.End 𝕜 X)).map (M : Module.End 𝕜 X) := by
      rintro _ ⟨y, rfl⟩; exact ⟨N (M y), ⟨M y, rfl⟩, rfl⟩
    exact ((Submodule.rank_mono hle).trans (rank_map_le (M : Module.End 𝕜 X) _)).trans
      (le_of_eq hN.1)
  have hrk2 : Module.rank 𝕜
      (LinearMap.range ((φ M * φ N * φ M : X →L[𝕜] X) : Module.End 𝕜 X)) ≤ 1 := by
    have hle : LinearMap.range ((φ M * φ N * φ M : X →L[𝕜] X) : Module.End 𝕜 X) ≤
        (LinearMap.range (φ N : Module.End 𝕜 X)).map (φ M : Module.End 𝕜 X) := by
      rintro _ ⟨y, rfl⟩; exact ⟨φ N (φ M y), ⟨φ M y, rfl⟩, rfl⟩
    exact ((Submodule.rank_mono hle).trans (rank_map_le (φ M : Module.End 𝕜 X) _)).trans
      (le_of_eq hφN.1)
  rcases hpres with hasc | hdsc
  · rw [mem_rankOneNilpotents_iff_operatorAscent_eq_two hrk1,
      mem_rankOneNilpotents_iff_operatorAscent_eq_two hrk2, hasc M N]
  · rw [mem_rankOneNilpotents_iff_operatorDescent_eq_two hrk1,
      mem_rankOneNilpotents_iff_operatorDescent_eq_two hrk2, hdsc M N]

private lemma rankOneNilpotent_dep_iff (hX : 3 ≤ Module.rank 𝕜 X)
    {φ : (X →L[𝕜] X) → (X →L[𝕜] X)} (hsurj : Function.Surjective φ)
    (hpres : PreservesTripleAscent φ ∨ PreservesTripleDescent φ)
    {U V : X →L[𝕜] X} (hU : U ∈ rankOneNilpotents 𝕜 X) (hV : V ∈ rankOneNilpotents 𝕜 X) :
    ¬ LinearIndependent 𝕜 ![U, V] ↔ ¬ LinearIndependent 𝕜 ![φ U, φ V] := by
  obtain ⟨hmaps, hsurjN⟩ := mapsTo_and_surjOn_rankOneNilpotents hX hsurj hpres
  rw [corollary_cor1 hX hU hV, corollary_cor1 hX (hmaps hU) (hmaps hV)]
  refine ⟨fun hall N' hN' ↦ ?_, fun hall N hN ↦ ?_⟩
  · obtain ⟨N, hN, rfl⟩ := hsurjN hN'
    rw [← triple_rankOneNilp_mem_iff_of_preservesTriple hpres hN (hmaps hN),
      ← triple_rankOneNilp_mem_iff_of_preservesTriple hpres hN (hmaps hN)]
    exact hall N hN
  · rw [triple_rankOneNilp_mem_iff_of_preservesTriple hpres hN (hmaps hN),
      triple_rankOneNilp_mem_iff_of_preservesTriple hpres hN (hmaps hN)]
    exact hall (φ N) (hmaps hN)

private lemma rankOneAdj_of_not_linIndep {U V : X →L[𝕜] X}
    (hU : U ∈ rankOneNilpotents 𝕜 X) (hV : V ∈ rankOneNilpotents 𝕜 X)
    (hnd : ¬ LinearIndependent 𝕜 ![U, V]) : RankOneAdj U V := by
  obtain ⟨u, ψ₁, hu, hψ₁, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp U).mp hU.1
  obtain ⟨v, ψ₂, hv, hψ₂, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp V).mp hV.1
  rw [rankOneAdj_rankOneOp_iff hu hψ₁ hv hψ₂]
  left
  by_contra hli_uv
  rw [Fintype.linearIndependent_iff] at hnd
  push Not at hnd
  obtain ⟨a, ha, i₀, hi₀⟩ := hnd
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at ha
  obtain ⟨w, hw⟩ : ∃ w : X, ψ₁ w ≠ 0 := by
    by_contra hall; push Not at hall; exact hψ₁ (ContinuousLinearMap.ext hall)
  have ha_w := DFunLike.congr_fun ha w
  simp only [add_apply, smul_apply, rankOneOp_apply, zero_apply] at ha_w
  have hcomb : (a 0 * ψ₁ w) • u + (a 1 * ψ₂ w) • v = 0 := by
    calc (a 0 * ψ₁ w) • u + (a 1 * ψ₂ w) • v
        = a 0 • (ψ₁ w • u) + a 1 • (ψ₂ w • v) := by simp only [smul_smul]
      _ = 0 := ha_w
  have hc := Fintype.linearIndependent_iff.mp hli_uv ![a 0 * ψ₁ w, a 1 * ψ₂ w]
    (by simpa [Fin.sum_univ_two] using hcomb)
  have ha0 : a 0 = 0 := (mul_eq_zero.mp (hc 0)).resolve_right hw
  have ha1 : a 1 = 0 := by
    by_contra h1
    have hψ₂w : ψ₂ w = 0 := (mul_eq_zero.mp (hc 1)).resolve_left h1
    have hψ₂_zero : ψ₂ = 0 := ContinuousLinearMap.ext fun z ↦ by
      by_cases hψ₁z : ψ₁ z = 0
      · have haz := DFunLike.congr_fun ha z
        simp only [add_apply, smul_apply, rankOneOp_apply, zero_apply, hψ₁z, zero_smul,
          smul_zero, zero_add, smul_smul] at haz
        exact (mul_eq_zero.mp ((smul_eq_zero.mp haz).resolve_right hv)).resolve_left h1
      · have haz := DFunLike.congr_fun ha z
        simp only [smul_apply, rankOneOp_apply, zero_apply, ha0, zero_smul,
          zero_add, smul_smul] at haz
        exact (mul_eq_zero.mp ((smul_eq_zero.mp haz).resolve_right hv)).resolve_left h1
    exact hψ₂ hψ₂_zero
  fin_cases i₀ <;> exact hi₀ (by first | exact ha0 | exact ha1)

private lemma prop_of_not_imp_not {P Q : Prop} (h : ¬ Q → ¬ P) (hp : P) : Q :=
  by_contra fun hq ↦ h hq hp

/-- The restriction of a surjective preserver of triple Jordan product ascent or descent to
$\mathcal{N}_1(X)$ preserves linear dependence (`cor1`) and rank-one adjacency (`prop:sim`) in
both directions. -/
theorem rankOneNilpotent_dep_and_adj_iff (hX : 3 ≤ Module.rank 𝕜 X)
    {φ : (X →L[𝕜] X) → (X →L[𝕜] X)} (hsurj : Function.Surjective φ)
    (hpres : PreservesTripleAscent φ ∨ PreservesTripleDescent φ)
    {M K : X →L[𝕜] X} (hM : M ∈ rankOneNilpotents 𝕜 X) (hK : K ∈ rankOneNilpotents 𝕜 X) :
    (¬ LinearIndependent 𝕜 ![M, K] ↔ ¬ LinearIndependent 𝕜 ![φ M, φ K]) ∧
      (RankOneAdj M K ↔ RankOneAdj (φ M) (φ K)) := by
  have hmaps : Set.MapsTo φ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X) :=
    (mapsTo_and_surjOn_rankOneNilpotents hX hsurj hpres).1
  have hsurjN : Set.SurjOn φ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X) :=
    (mapsTo_and_surjOn_rankOneNilpotents hX hsurj hpres).2
  have hdep := rankOneNilpotent_dep_iff hX hsurj hpres hM hK
  refine ⟨hdep, ?_⟩
  by_cases hli : LinearIndependent 𝕜 ![M, K]
  · have hli' : LinearIndependent 𝕜 ![φ M, φ K] := prop_of_not_imp_not hdep.mpr hli
    rw [proposition_sim hX hM hK hli, proposition_sim hX (hmaps hM) (hmaps hK) hli']
    refine ⟨?_, ?_⟩
    · rintro ⟨B, hB, hMB, hKB, hprop⟩
      have hφB : φ B ∈ rankOneNilpotents 𝕜 X := hmaps hB
      refine ⟨φ B, hφB,
        prop_of_not_imp_not (rankOneNilpotent_dep_iff hX hsurj hpres hM hB).mpr hMB,
        prop_of_not_imp_not (rankOneNilpotent_dep_iff hX hsurj hpres hK hB).mpr hKB,
        fun T' hMT' hKT' ↦ ?_⟩
      obtain ⟨T, rfl⟩ := hsurj T'
      have hMT : M * T * M ∉ rankOneNilpotents 𝕜 X :=
        mt (triple_rankOneNilp_mem_iff_of_preservesTriple hpres (M := T) hM (hmaps hM)).mp hMT'
      have hKT : K * T * K ∉ rankOneNilpotents 𝕜 X :=
        mt (triple_rankOneNilp_mem_iff_of_preservesTriple hpres (M := T) hK (hmaps hK)).mp hKT'
      exact mt (triple_rankOneNilp_mem_iff_of_preservesTriple hpres (M := T) hB hφB).mpr
        (hprop T hMT hKT)
    · rintro ⟨B', hB', hMB', hKB', hprop⟩
      obtain ⟨B, hB, hBeq⟩ := hsurjN hB'
      have hφB : φ B ∈ rankOneNilpotents 𝕜 X := hmaps hB
      refine ⟨B, hB,
        prop_of_not_imp_not
          (fun h ↦ absurd hMB' (hBeq ▸ (rankOneNilpotent_dep_iff hX hsurj hpres hM hB).mp h)) hMB',
        prop_of_not_imp_not
          (fun h ↦ absurd hKB' (hBeq ▸ (rankOneNilpotent_dep_iff hX hsurj hpres hK hB).mp h)) hKB',
        fun T hMT hKT ↦ ?_⟩
      have hMT' : φ M * φ T * φ M ∉ rankOneNilpotents 𝕜 X :=
        mt (triple_rankOneNilp_mem_iff_of_preservesTriple hpres (M := T) hM (hmaps hM)).mpr hMT
      have hKT' : φ K * φ T * φ K ∉ rankOneNilpotents 𝕜 X :=
        mt (triple_rankOneNilp_mem_iff_of_preservesTriple hpres (M := T) hK (hmaps hK)).mpr hKT
      have hBT' : φ B * φ T * φ B ∉ rankOneNilpotents 𝕜 X := by
        rw [hBeq]; exact hprop (φ T) hMT' hKT'
      exact mt (triple_rankOneNilp_mem_iff_of_preservesTriple hpres (M := T) hB hφB).mp hBT'
  · exact ⟨fun _ ↦ rankOneAdj_of_not_linIndep (hmaps hM) (hmaps hK) (hdep.mp hli),
      fun _ ↦ rankOneAdj_of_not_linIndep hM hK hli⟩

end StepOneReductions

/-! ### 3. Core Ray-Fixing Reduction (Section 3, `main.tex` lines 606–617) -/

section RayFixingReduction

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Core Section 3 reduction: if a map $\phi_1 : \mathcal{B}(\mathcal{X}) \to
\mathcal{B}(\mathcal{X})$ preserves zero and rank-one operators, preserves membership of $NAN$
and $ANA$ in $\mathcal{N}_1(\mathcal{X})$ for every $N \in \mathcal{N}_1(\mathcal{X})$, and
respects the separation of algebraic degree-two operators from nonzero scalar shifts in
`lemma_tech_ii_finiteRank`, then $\phi_1(T) = \lambda(T) T$ with $\lambda(T) \ne 0$ for every
$T \in \mathcal{B}(\mathcal{X})$. -/
theorem exists_smul_of_triple_and_rayFixing (hX : 3 ≤ Module.rank 𝕜 X)
    {φ₁ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hzero : ∀ A : X →L[𝕜] X, φ₁ A = 0 ↔ A = 0)
    (hrk1_iff : ∀ A : X →L[𝕜] X, IsRankOneOp (φ₁ A) ↔ IsRankOneOp A)
    (hmem_iff : ∀ (N A : X →L[𝕜] X), N ∈ rankOneNilpotents 𝕜 X →
      (N * A * N ∈ rankOneNilpotents 𝕜 X ↔ N * φ₁ A * N ∈ rankOneNilpotents 𝕜 X))
    (hmem_right_iff : ∀ (N A : X →L[𝕜] X), N ∈ rankOneNilpotents 𝕜 X →
      (A * N * A ∈ rankOneNilpotents 𝕜 X ↔ φ₁ A * N * φ₁ A ∈ rankOneNilpotents 𝕜 X))
    (hsep_ne : ∀ (N A B : X →L[𝕜] X),
      IsIntegral 𝕜 N → FiniteDimensional 𝕜 (LinearMap.range (N : Module.End 𝕜 X)) →
      (∃ c : 𝕜, c ≠ 0 ∧ φ₁ N = c • N) →
      (∃ v : 𝕜, v ≠ 0 ∧ φ₁ A = v • B) →
      ((operatorAscent (N * A * N) ≠ operatorAscent (N * B * N) ∧
          operatorDescent (N * A * N) ≠ operatorDescent (N * B * N)) ∨
        (operatorAscent (A * N * A) ≠ operatorAscent (B * N * B) ∧
          operatorDescent (A * N * A) ≠ operatorDescent (B * N * B))) → False) :
    ∃ lam : (X →L[𝕜] X) → 𝕜, (∀ T : X →L[𝕜] X, lam T ≠ 0) ∧
      ∀ T : X →L[𝕜] X, φ₁ T = lam T • T := by
  have hnt : Nontrivial X := rank_pos_iff_nontrivial (R := 𝕜).mp (lt_of_lt_of_le (by norm_num) hX)
  have h_lin3 : ∀ {T B : X →L[𝕜] X} {v w : 𝕜}, v ≠ 0 →
      φ₁ T = v • B → B = w • ContinuousLinearMap.id 𝕜 X + T →
      (∃ x : X, LinearIndependent 𝕜 ![x, T x, T (T x)]) → w = 0 := by
    intro T B v w hv hφT hB ⟨x, hli⟩
    let vec : Fin 3 → X := ![x, T (T x), T x]
    have hvec : LinearIndependent 𝕜 vec := by
      refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
      rw [Fin.sum_univ_three] at hg
      simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have hc := Fintype.linearIndependent_iff.mp hli ![g 0, g 2, g 1] (by
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        calc g 0 • x + g 2 • T x + g 1 • T (T x)
            = g 0 • x + g 1 • T (T x) + g 2 • T x := by abel
          _ = 0 := hg)
      intro i; fin_cases i
      · exact hc 0
      · exact hc 2
      · exact hc 1
    obtain ⟨f, hf2, hf01⟩ :=
      PaperLib.ContinuousLinearMap.exists_dual_apply_last_one_and_castSucc_zero hvec
    have hfx : f x = 0 := by simpa [vec] using hf01 0
    have hfT2x : f (T (T x)) = 0 := by simpa [vec] using hf01 1
    have hfTx : f (T x) = 1 := by simpa [vec] using hf2
    have hx_ne : x ≠ 0 := hli.ne_zero 0
    have hf_ne : f ≠ 0 := fun hf0 ↦ one_ne_zero (by rw [hf0, zero_apply] at hfTx; exact hfTx.symm)
    let N : X →L[𝕜] X := rankOneOp x f
    have hN : N ∈ rankOneNilpotents 𝕜 X :=
      (rankOneOp_mem_rankOneNilpotents_iff x f).mpr ⟨hx_ne, hf_ne, hfx⟩
    have hTNT : T * N * T = rankOneOp (T x) (T.precomp 𝕜 f) := mul_rankOneOp_mul T T x f
    have hTx_ne : T x ≠ 0 := hli.ne_zero (1 : Fin 3)
    have hTf_ne : T.precomp 𝕜 f ≠ 0 := fun h0 ↦
      (one_ne_zero (α := 𝕜)) (by have h1 := DFunLike.congr_fun h0 x; simp [hfTx] at h1)
    have hTNT_mem : T * N * T ∈ rankOneNilpotents 𝕜 X :=
      hTNT ▸ (rankOneOp_mem_rankOneNilpotents_iff (T x) (T.precomp 𝕜 f)).mpr
        ⟨hTx_ne, hTf_ne, by simp [hfT2x]⟩
    have hφTNT : φ₁ T * N * φ₁ T ∈ rankOneNilpotents 𝕜 X := (hmem_right_iff N T hN).mp hTNT_mem
    have hBNB_eq : B * N * B = (v⁻¹ ^ 2) • (φ₁ T * N * φ₁ T) := by
      rw [hφT, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul, sq]
      have hinv : v⁻¹ * v⁻¹ * v * v = 1 := by
        calc v⁻¹ * v⁻¹ * v * v = (v⁻¹ * v) * (v⁻¹ * v) := by ring
          _ = 1 := by rw [inv_mul_cancel₀ hv, mul_one]
      rw [hinv, one_smul]
    have hBNB_mem : B * N * B ∈ rankOneNilpotents 𝕜 X :=
      hBNB_eq ▸ smul_rankOneNilp_mem hφTNT (pow_ne_zero 2 (inv_ne_zero hv))
    have hBNB_op : B * N * B = rankOneOp (B x) (B.precomp 𝕜 f) := mul_rankOneOp_mul B B x f
    have hfBBx : f (B (B x)) = 0 := by
      have h1 := ((rankOneOp_mem_rankOneNilpotents_iff (B x) (B.precomp 𝕜 f)).mp
        (hBNB_op ▸ hBNB_mem)).2.2
      simpa using h1
    have hBBx : B (B x) = (w ^ 2) • x + (2 * w) • T x + T (T x) := by
      simp only [hB, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
        smul_add, smul_smul, sq, two_mul, add_smul]
      abel
    rw [hBBx, map_add, map_add, map_smul, map_smul, hfx, hfTx, hfT2x, smul_eq_mul,
      smul_eq_mul, mul_zero, mul_one, zero_add, add_zero] at hfBBx
    have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
    exact (mul_eq_zero.mp hfBBx).resolve_left h2
  have hex_smul : ∀ T : X →L[𝕜] X, ∃ c : 𝕜, c ≠ 0 ∧ φ₁ T = c • T := by
    intro T
    by_cases hT0 : T = 0
    · exact ⟨1, one_ne_zero, by rw [hT0, (hzero 0).mpr rfl, smul_zero]⟩
    · obtain ⟨u, v, hv, hφT⟩ := (lemma_N1 hX T (φ₁ T)).mpr (hmem_iff · T)
      by_cases hsc : ∃ c : 𝕜, T = c • ContinuousLinearMap.id 𝕜 X
      · obtain ⟨c, rfl⟩ := hsc
        have hc : c ≠ 0 := fun hc0 ↦ hT0 (by simp [hc0])
        have hφ_ne : φ₁ (c • ContinuousLinearMap.id 𝕜 X) ≠ 0 := mt (hzero _).mp hT0
        have huv : u + v * c ≠ 0 := fun huv0 ↦ hφ_ne (by
          rw [hφT]; ext z
          simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, zero_apply]
          calc u • z + v • (c • z) = (u + v * c) • z := by simp only [add_smul, smul_smul]
            _ = 0 := by rw [huv0, zero_smul])
        refine ⟨(u + v * c) * c⁻¹, mul_ne_zero huv (inv_ne_zero hc), ?_⟩
        rw [hφT]; ext z
        simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply]
        calc u • z + v • (c • z) = (u + v * c) • z := by simp only [add_smul, smul_smul]
          _ = ((u + v * c) * c⁻¹) • (c • z) := by
              rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
      · push Not at hsc
        let w : 𝕜 := v⁻¹ * u
        let B : X →L[𝕜] X := w • ContinuousLinearMap.id 𝕜 X + T
        have hφTB : φ₁ T = v • B := by
          rw [hφT]; ext z
          simp only [B, add_apply, smul_apply, ContinuousLinearMap.id_apply, w]
          calc u • z + v • T z = (v * (v⁻¹ * u)) • z + v • T z := by
                rw [← mul_assoc, mul_inv_cancel₀ hv, one_mul]
            _ = v • ((v⁻¹ * u) • z + T z) := by simp only [smul_add, smul_smul]
        suffices hw0 : w = 0 by
          refine ⟨v, hv, ?_⟩
          rw [hφTB]; simp [B, hw0]
        by_contra hw
        by_cases hro : IsRankOneOp T
        · have hφro : IsRankOneOp (φ₁ T) := (hrk1_iff T).mpr hro
          have hBro : IsRankOneOp B := by
            have hB_eq : B = v⁻¹ • φ₁ T := by
              rw [hφTB, smul_smul, inv_mul_cancel₀ hv, one_smul]
            rw [hB_eq, isRankOneOp_def]
            have hrng : LinearMap.range ((v⁻¹ • φ₁ T : X →L[𝕜] X) : Module.End 𝕜 X) =
                LinearMap.range ((φ₁ T : X →L[𝕜] X) : Module.End 𝕜 X) := by
              ext z; refine ⟨fun ⟨y, hy⟩ ↦ ⟨v⁻¹ • y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨v • y, ?_⟩⟩
              · change φ₁ T (v⁻¹ • y) = z; rw [map_smul]; exact hy
              · change v⁻¹ • φ₁ T (v • y) = z
                rw [map_smul, smul_smul, inv_mul_cancel₀ hv, one_smul]; exact hy
            rw [hrng]; exact hφro
          have hrk_le : Module.rank 𝕜 X ≤ 2 := by
            let rB : Submodule 𝕜 X := LinearMap.range (B : Module.End 𝕜 X)
            let rT : Submodule 𝕜 X := LinearMap.range (T : Module.End 𝕜 X)
            have hsub : LinearMap.range ((ContinuousLinearMap.id 𝕜 X : X →L[𝕜] X) :
                Module.End 𝕜 X) ≤ (rB ⊔ rT : Submodule 𝕜 X) := by
              rintro _ ⟨z, rfl⟩
              have hz : z = w⁻¹ • B z - w⁻¹ • T z := by
                simp only [B, add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_add,
                  smul_smul, inv_mul_cancel₀ hw, one_smul, add_sub_cancel_right]
              rw [hz, sub_eq_add_neg]
              exact Submodule.add_mem_sup (Submodule.smul_mem rB _ ⟨z, rfl⟩)
                (Submodule.neg_mem _ (Submodule.smul_mem rT _ ⟨z, rfl⟩))
            calc Module.rank 𝕜 X
                = Module.rank 𝕜 (LinearMap.range
                    ((ContinuousLinearMap.id 𝕜 X : X →L[𝕜] X) : Module.End 𝕜 X)) := by
                    rw [show LinearMap.range ((ContinuousLinearMap.id 𝕜 X : X →L[𝕜] X) :
                      Module.End 𝕜 X) = ⊤ from LinearMap.range_id, rank_top]
              _ ≤ Module.rank 𝕜 (rB ⊔ rT : Submodule 𝕜 X) := Submodule.rank_mono hsub
              _ ≤ Module.rank 𝕜 rB + Module.rank 𝕜 rT := Submodule.rank_add_le_rank_add_rank rB rT
              _ = 1 + 1 := by rw [hBro, hro]
              _ = 2 := by norm_num
          have h32 : (3 : Cardinal) ≤ 2 := hX.trans hrk_le; norm_num at h32
        · by_cases h3 : ∃ x : X, LinearIndependent 𝕜 ![x, T x, T (T x)]
          · exact hw (h_lin3 hv hφTB rfl h3)
          · push Not at h3
            obtain ⟨hT_int, hT_deg_le⟩ :=
              exists_isIntegral_natDegree_le_two_of_forall_not_linIndep3 hX h3
            have hT_deg : (minpoly 𝕜 T).natDegree = 2 := by
              have hpos : 0 < (minpoly 𝕜 T).natDegree := minpoly.natDegree_pos hT_int
              have hne1 : (minpoly 𝕜 T).natDegree ≠ 1 := fun h1 ↦ by
                set p := minpoly 𝕜 T
                have hp_sum : p =
                    Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
                  conv_lhs => rw [Polynomial.as_sum_range' p 2 (by omega)]
                  simp [Finset.sum_range_succ, ← Polynomial.C_mul_X_pow_eq_monomial]
                have hp1 : p.coeff 1 = 1 := by rw [← h1]; exact (minpoly.monic hT_int).leadingCoeff
                have haeval : Polynomial.aeval T p = 0 := minpoly.aeval 𝕜 T
                rw [hp_sum, hp1] at haeval
                simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
                  Algebra.algebraMap_eq_smul_one, one_smul, one_mul] at haeval
                have hT_sc : T = (-p.coeff 0) • ContinuousLinearMap.id 𝕜 X := by
                  calc T = -(p.coeff 0 • (1 : X →L[𝕜] X)) := eq_neg_of_add_eq_zero_right haeval
                    _ = (-p.coeff 0) • ContinuousLinearMap.id 𝕜 X := by rw [← neg_smul]; rfl
                exact hsc (-p.coeff 0) hT_sc
              omega
            have hrk_ne0 : Module.rank 𝕜 (LinearMap.range (T : Module.End 𝕜 X)) ≠ 0 := fun hrk0 ↦
              hT0 (ContinuousLinearMap.ext fun y ↦
                LinearMap.congr_fun (LinearMap.range_eq_bot.mp (Submodule.rank_eq_zero.mp hrk0)) y)
            have hT_rk : 1 < Module.rank 𝕜 (LinearMap.range (T : Module.End 𝕜 X)) := by
              have h1le : 1 ≤ Module.rank 𝕜 (LinearMap.range (T : Module.End 𝕜 X)) :=
                Cardinal.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hrk_ne0)
              exact lt_of_le_of_ne h1le (Ne.symm hro)
            obtain ⟨N, hintN, hdegN, hfinN, hsep⟩ :=
              lemma_tech_ii_finiteRank hX hT_int hT_deg hT_rk hw
            have hN_lin3 : ∃ x : X, LinearIndependent 𝕜 ![x, N x, N (N x)] := by
              by_contra hall; push Not at hall
              obtain ⟨_, hle2⟩ := exists_isIntegral_natDegree_le_two_of_forall_not_linIndep3 hX hall
              omega
            obtain ⟨uN, vN, hvN, hφN_lin⟩ := (lemma_N1 hX N (φ₁ N)).mpr (hmem_iff · N)
            let wN : 𝕜 := vN⁻¹ * uN
            let BN : X →L[𝕜] X := wN • ContinuousLinearMap.id 𝕜 X + N
            have hφN_BN : φ₁ N = vN • BN := by
              rw [hφN_lin]; ext z
              simp only [BN, add_apply, smul_apply, ContinuousLinearMap.id_apply, wN]
              calc uN • z + vN • N z = (vN * (vN⁻¹ * uN)) • z + vN • N z := by
                    rw [← mul_assoc, mul_inv_cancel₀ hvN, one_mul]
                _ = vN • ((vN⁻¹ * uN) • z + N z) := by simp only [smul_add, smul_smul]
            have hwN0 : wN = 0 := h_lin3 hvN hφN_BN rfl hN_lin3
            have hφN_eq : φ₁ N = vN • N := by rw [hφN_BN]; simp [BN, hwN0]
            exact hsep_ne N T B hintN hfinN ⟨vN, hvN, hφN_eq⟩ ⟨v, hv, hφTB⟩ hsep
  classical
  exact ⟨fun T ↦ Classical.choose (hex_smul T),
    fun T ↦ (Classical.choose_spec (hex_smul T)).1,
    fun T ↦ (Classical.choose_spec (hex_smul T)).2⟩

end RayFixingReduction

/-! ### 4. Pre-Adjoint Ascent/Descent Duality on Reflexive Banach Spaces -/

section ReflexivePreAdjoint

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma isClosed_range_pow_of_finiteDimensional_range {S : X →L[𝕜] X}
    (hfin : FiniteDimensional 𝕜 (LinearMap.range (S : Module.End 𝕜 X))) (k : ℕ) :
    IsClosed (LinearMap.range ((S ^ k : X →L[𝕜] X) : Module.End 𝕜 X) : Set X) := by
  cases k with
  | zero =>
    have htop : LinearMap.range (((S ^ 0 : X →L[𝕜] X)) : Module.End 𝕜 X) = ⊤ :=
      LinearMap.range_eq_top.mpr fun x ↦ ⟨x, rfl⟩
    rw [htop]; exact isClosed_univ
  | succ m =>
    have hle : LinearMap.range ((S ^ (m + 1) : X →L[𝕜] X) : Module.End 𝕜 X) ≤
        LinearMap.range (S : Module.End 𝕜 X) := by
      rintro _ ⟨x, rfl⟩; exact ⟨(S ^ m) x, by rw [pow_succ']; rfl⟩
    have hfin_k : FiniteDimensional 𝕜
        (LinearMap.range ((S ^ (m + 1) : X →L[𝕜] X) : Module.End 𝕜 X)) :=
      Submodule.finiteDimensional_of_le hle
    exact Submodule.isClosed_of_finiteDimensional _

private lemma finiteDimensional_range_precomp {S : X →L[𝕜] X}
    (hfin : FiniteDimensional 𝕜 (LinearMap.range (S : Module.End 𝕜 X))) :
    FiniteDimensional 𝕜
      (LinearMap.range ((S.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) :
        Module.End 𝕜 (StrongDual 𝕜 X))) := by
  let Rng := LinearMap.range (S : Module.End 𝕜 X)
  let π : StrongDual 𝕜 X →ₗ[𝕜] (Rng →ₗ[𝕜] 𝕜) :=
    { toFun := fun f ↦ (f : X →ₗ[𝕜] 𝕜).comp Rng.subtype
      map_add' := fun f g ↦ by ext ⟨x, _⟩; rfl
      map_smul' := fun c f ↦ by ext ⟨x, _⟩; rfl }
  let ψ : (Rng →ₗ[𝕜] 𝕜) →ₗ[𝕜] StrongDual 𝕜 X :=
    { toFun := fun g ↦
        { toFun := fun x ↦ g ⟨S x, ⟨x, rfl⟩⟩
          map_add' := fun x y ↦ by
            have h1 : (⟨S (x + y), ⟨x + y, rfl⟩⟩ : Rng) =
                ⟨S x, ⟨x, rfl⟩⟩ + ⟨S y, ⟨y, rfl⟩⟩ := Subtype.ext (map_add S x y)
            rw [h1, map_add]
          map_smul' := fun c x ↦ by
            have h1 : (⟨S (c • x), ⟨c • x, rfl⟩⟩ : Rng) = c • ⟨S x, ⟨x, rfl⟩⟩ :=
              Subtype.ext (map_smul S c x)
            rw [h1, map_smul]; rfl
          cont := by
            have hcont : Continuous g := LinearMap.continuous_of_finiteDimensional g
            exact hcont.comp (Continuous.subtype_mk S.continuous _) }
      map_add' := fun g₁ g₂ ↦ by ext x; rfl
      map_smul' := fun c g ↦ by ext x; rfl }
  have hle : LinearMap.range ((S.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) :
      Module.End 𝕜 (StrongDual 𝕜 X)) ≤ LinearMap.range ψ := by
    rintro _ ⟨f, rfl⟩
    refine ⟨π f, ContinuousLinearMap.ext fun x ↦ rfl⟩
  have hfin_rng : FiniteDimensional 𝕜 (LinearMap.range ψ) :=
    LinearMap.finiteDimensional_range ψ
  exact Submodule.finiteDimensional_of_le hle

/-- For any bounded finite-rank operator $S \in \mathcal{B}(\mathcal{X})$, the ascent of its
pre-adjoint $S' : \mathcal{X}^* \to \mathcal{X}^*$ equals the descent of $S$. -/
theorem operatorAscent_precomp_eq_operatorDescent {S : X →L[𝕜] X}
    (hfin : FiniteDimensional 𝕜 (LinearMap.range (S : Module.End 𝕜 X))) :
    operatorAscent (S.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) = operatorDescent S := by
  have hcoe_pow : ∀ m : ℕ, ((S : Module.End 𝕜 X) ^ m) = ((S ^ m : X →L[𝕜] X) : Module.End 𝕜 X) := by
    intro m
    induction m with
    | zero => ext x; rfl
    | succ m ihm =>
      ext x; rw [pow_succ', mul_apply_eq_comp, ihm]; rw [pow_succ']; rfl
  have hker_iff : ∀ k : ℕ,
      Module.End.HasAscentAt ((S.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) :
        Module.End 𝕜 (StrongDual 𝕜 X)) k ↔
      Module.End.HasDescentAt (S : Module.End 𝕜 X) k := by
    intro k
    rw [Module.End.hasAscentAt_iff, Module.End.hasDescentAt_iff, hcoe_pow k, hcoe_pow (k + 1)]
    have hpow_apply : ∀ (m : ℕ) (f : StrongDual 𝕜 X),
        (((S.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) :
          Module.End 𝕜 (StrongDual 𝕜 X)) ^ m) f = ((S ^ m).precomp 𝕜) f := by
      intro m
      induction m with
      | zero => intro f; ext x; rfl
      | succ m ihm =>
        intro f; rw [pow_succ', mul_apply_eq_comp, ihm]
        ext x
        change ((S ^ m).precomp 𝕜 f) (S x) = f ((S ^ (m + 1)) x)
        rw [pow_succ]; rfl
    have hclosed_k1 := isClosed_range_pow_of_finiteDimensional_range hfin (k + 1)
    refine ⟨fun hker ↦ ?_, fun hrng ↦ ?_⟩
    · refine le_antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        by_contra hnot
        obtain ⟨f, hfk1, hfx⟩ := Submodule.exists_dual_forall_mem_eq_zero_eq_one hclosed_k1 hnot
        have hf_ker_k1 : f ∈ LinearMap.ker
            ((((S.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) :
              Module.End 𝕜 (StrongDual 𝕜 X)) ^ (k + 1))) := by
          rw [LinearMap.mem_ker, hpow_apply]
          ext y
          exact hfk1 _ ⟨y, rfl⟩
        rw [← hker, LinearMap.mem_ker, hpow_apply] at hf_ker_k1
        have h0 := DFunLike.congr_fun hf_ker_k1 x
        exact one_ne_zero (hfx.symm.trans h0)
      · rintro _ ⟨x, rfl⟩
        refine ⟨S x, ?_⟩
        change ((S ^ (k + 1) : X →L[𝕜] X) : Module.End 𝕜 X) x =
          ((S ^ k : X →L[𝕜] X) : Module.End 𝕜 X) (S x)
        rw [pow_succ]; rfl
    · ext f; simp only [LinearMap.mem_ker, ContinuousLinearMap.ext_iff, zero_apply]
      rw [hpow_apply, hpow_apply]
      refine ⟨fun hall x ↦ ?_, fun hall x ↦ ?_⟩
      · have hx : ((S ^ (k + 1) : X →L[𝕜] X) : Module.End 𝕜 X) x ∈
            LinearMap.range ((S ^ k : X →L[𝕜] X) : Module.End 𝕜 X) := by
          rw [hrng]; exact ⟨x, rfl⟩
        rcases hx with ⟨y, hy⟩
        change f (((S ^ (k + 1) : X →L[𝕜] X) : Module.End 𝕜 X) x) = 0
        rw [← hy]; exact hall y
      · have hx : ((S ^ k : X →L[𝕜] X) : Module.End 𝕜 X) x ∈
            LinearMap.range ((S ^ (k + 1) : X →L[𝕜] X) : Module.End 𝕜 X) := by
          rw [← hrng]; exact ⟨x, rfl⟩
        rcases hx with ⟨y, hy⟩
        change f (((S ^ k : X →L[𝕜] X) : Module.End 𝕜 X) x) = 0
        rw [← hy]; exact hall y
  have hset : {p : ℕ | Module.End.HasAscentAt
      ((S.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) :
        Module.End 𝕜 (StrongDual 𝕜 X)) p} =
      {p : ℕ | Module.End.HasDescentAt (S : Module.End 𝕜 X) p} := by
    ext p; exact hker_iff p
  rw [operatorAscent_def, operatorDescent_def, Module.End.ascent_def, Module.End.descent_def, hset]

/-- On a reflexive Banach space $\mathcal{X}$, the descent of the pre-adjoint
$S' : \mathcal{X}^* \to \mathcal{X}^*$ of a bounded finite-rank operator $S$ equals the ascent
of $S$. -/
theorem operatorDescent_precomp_eq_operatorAscent
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)) {S : X →L[𝕜] X}
    (hfin : FiniteDimensional 𝕜 (LinearMap.range (S : Module.End 𝕜 X))) :
    operatorDescent (S.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) = operatorAscent S := by
  have h1 := operatorAscent_precomp_eq_operatorDescent
    (S := (S.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X))
    (finiteDimensional_range_precomp hfin)
  let J : X ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)) hrefl
  let e : X ≃ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) := J.toLinearEquiv
  have hconj : (((S.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X).precomp 𝕜 :
      StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)) :
        Module.End 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X))) =
      (e.toLinearMap.comp (S : Module.End 𝕜 X)).comp e.symm.toLinearMap := by
    ext ψ f
    obtain ⟨x, rfl⟩ := hrefl ψ
    have he : e.symm (NormedSpace.inclusionInDoubleDual 𝕜 X x) = x := J.symm_apply_apply x
    simp only [ContinuousLinearMap.coe_coe, LinearMap.comp_apply, LinearEquiv.coe_coe, he]
    rfl
  rw [operatorAscent_def, hconj] at h1
  rw [operatorAscent_def]
  exact h1.symm.trans (ascent_conjSemilinear e (S : Module.End 𝕜 X))

end ReflexivePreAdjoint

end Papers.arxiv_2402_19130
