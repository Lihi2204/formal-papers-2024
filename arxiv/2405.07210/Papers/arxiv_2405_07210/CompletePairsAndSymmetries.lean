module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kurbatov, I. V. Kurbatova, "A
   complete pair of solvents of a quadratic matrix pencil", arXiv:2405.07210 (v1),
   https://arxiv.org/abs/2405.07210. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07210.Basic
public import TauCeti.LinearAlgebra.End.JordanChain.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Complete Pairs, Jordan-Chain Splittings, Condition Numbers, and Symmetries

This module formalizes Sections 4 and 5 of Kurbatov and Kurbatova (`arXiv:2405.07210v1`):

1. **Invariant subspaces and complete pairs**: `isRightSolvent_iff_invariant_colSpan` and
   `isCompletePair_iff_invariant_and_isCompl`, characterizing right solvents and complete pairs
   via companion-matrix invariance and direct-sum decomposition of $\mathbb{C}^{2n}$.
2. **Jordan-chain bases of complementary invariant subspaces**: forward existence theorem
   `exists_jordanChainBasis_of_invariant_isCompl`, sharp bipartition converse
   `invariant_and_isCompl_of_jordanChainBasis_partition`, and explicit $2 \times 2$ counterexamples
   `erratum_choice_of_M_converse_counterexample` to the unpartitioned converse.
3. **Obstructions, splitting enumeration, and quotient characterization**:
   `not_exists_isRightSolvent_jordanTwo` (a nilpotent Jordan pencil with no right solvents),
   `counterexample3_isHermitian`, `counterexample3_isRightSolvent_iff`,
   `counterexample3_not_isRightSolvent_one`, and `counterexample3_not_exists_isCompletePair` (a
   selfadjoint scalar pencil with a unique right solvent and no complete pair), splitting counts
   `card_splitting_subsets`, `even_choose_two_mul`, and `card_unordered_splitting_pairs`, and the
   quotient-space Jordan-chain correspondence `quotient_linearIndependent_iff_jordanChains`.
4. **Maximum condition number and spectral symmetries**: `matrixCondNumber`, `pairMaxCondNumber`,
   `conjMatrix`, `conjVec`, reality criteria `real_solvent_of_conj_invariant` and
   `real_solvent_of_span_conjVec_closed` for real/Hermitian pencils, and four-fold spectral
   symmetry `pencilSpectrum_gyroscopic_symm` and `spectrum_companionMatrix_gyroscopic_symm` for
   gyroscopic pencils.

## Main declarations

* `Papers.arxiv_2405_07210.isRightSolvent_iff_invariant_colSpan`,
  `Papers.arxiv_2405_07210.isCompl_colSpan_fromRows_iff_isUnit`,
  `Papers.arxiv_2405_07210.isCompletePair_iff_invariant_and_isCompl`.
* `Papers.arxiv_2405_07210.exists_jordanChainBasis_of_invariant_isCompl`,
  `Papers.arxiv_2405_07210.invariant_and_isCompl_of_jordanChainBasis_partition`,
  `Papers.arxiv_2405_07210.erratum_choice_of_M_converse_counterexample`.
* `Papers.arxiv_2405_07210.not_exists_isRightSolvent_jordanTwo`,
  `Papers.arxiv_2405_07210.counterexample3_isHermitian`,
  `Papers.arxiv_2405_07210.counterexample3_isRightSolvent_iff`,
  `Papers.arxiv_2405_07210.counterexample3_not_isRightSolvent_one`,
  `Papers.arxiv_2405_07210.counterexample3_not_exists_isCompletePair`.
* `Papers.arxiv_2405_07210.card_splitting_subsets`,
  `Papers.arxiv_2405_07210.even_choose_two_mul`,
  `Papers.arxiv_2405_07210.card_unordered_splitting_pairs`,
  `Papers.arxiv_2405_07210.quotient_linearIndependent_iff_jordanChains`.
* `Papers.arxiv_2405_07210.matrixCondNumber`,
  `Papers.arxiv_2405_07210.pairMaxCondNumber`,
  `Papers.arxiv_2405_07210.conjMatrix`, `Papers.arxiv_2405_07210.conjVec`,
  `Papers.arxiv_2405_07210.real_solvent_of_conj_invariant`,
  `Papers.arxiv_2405_07210.real_completePair_of_conj_invariant`,
  `Papers.arxiv_2405_07210.mem_pencilSpectrum_neg_iff`,
  `Papers.arxiv_2405_07210.mem_pencilSpectrum_neg_star_iff`,
  `Papers.arxiv_2405_07210.pencilSpectrum_gyroscopic_symm`,
  `Papers.arxiv_2405_07210.spectrum_companionMatrix_gyroscopic_symm`.

## Source correspondence

Formalizes Sections 4 and 5 of V. G. Kurbatov and I. V. Kurbatova, *A complete pair of solvents of
a quadratic matrix pencil*, `arXiv:2405.07210v1`, under standard Lean axioms.

## Formalization Notes

* In `arXiv:2405.07210v1` Section 4 (lines 754–755), the converse of Proposition `p:choice of M`
  omits the requirement that $\mathcal{M}_1$ and $\mathcal{M}_2$ be spanned by complementary parts
  of a bipartition of the Jordan chains (see `erratum_choice_of_M_converse_counterexample` and
  `invariant_and_isCompl_of_jordanChainBasis_partition`).
* In `arXiv:2405.07210v1` Example `ex:pencil with Jord` (line 780), the intermediate factorization
  displays $\lambda^2 \mathbf{1} + J$ instead of $\lambda^2 \mathbf{1} - J$ before writing
  $X^2 = J$ in line 784.
* In `arXiv:2405.07210v1` Example `ex:counterexample3` (line 801), the unique right solvent of
  $X^2 + 2 X + 1 = 0$ is $X = -1$, rather than $X = 1$ as printed.
-/

@[expose] public section

open Complex Finset Module Submodule
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2405_07210

section InvariantSubspacesAndCompletePairs

variable {n : ℕ}

private lemma mulVec_fromRows_one (X : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    Matrix.mulVec (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X) u =
      Sum.elim u (Matrix.mulVec X u) := by
  ext i
  rcases i with i | i <;> simp

private lemma mulVec_companionMatrix_sum_elim (B C : Matrix (Fin n) (Fin n) ℂ)
    (u w : Fin n → ℂ) :
    Matrix.mulVec (companionMatrix B C) (Sum.elim u w) =
      Sum.elim w (-Matrix.mulVec C u - Matrix.mulVec B w) := by
  rw [companionMatrix_def]
  ext i
  rcases i with i | i
  · simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  · simp [Matrix.mulVec, dotProduct, sub_eq_add_neg, add_comm]

private lemma sum_elim_mem_colSpan_fromRows_one_iff (X : Matrix (Fin n) (Fin n) ℂ)
    (a b : Fin n → ℂ) :
    Sum.elim a b ∈ colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X) ↔
      Matrix.mulVec X a = b := by
  rw [mem_colSpan_iff]
  constructor
  · rintro ⟨c, hc⟩
    rw [mulVec_fromRows_one] at hc
    have hca : c = a := funext fun i ↦ congrFun hc (Sum.inl i)
    subst hca
    exact funext fun i ↦ congrFun hc (Sum.inr i)
  · rintro rfl
    exact ⟨a, mulVec_fromRows_one X a⟩

/-- A matrix $X \in \mathbb{C}^{n \times n}$ is a right solvent of $L(\lambda)$ if and only if
the column span of $\begin{pmatrix} \mathbf{1} \\ X \end{pmatrix}$ is invariant under the
companion matrix $\mathcal{C}_1$. -/
theorem isRightSolvent_iff_invariant_colSpan (B C X : Matrix (Fin n) (Fin n) ℂ) :
    IsRightSolvent B C X ↔
      ∀ v ∈ colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X),
        Matrix.mulVec (companionMatrix B C) v ∈
          colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X) := by
  rw [isRightSolvent_def]
  constructor
  · intro hX v hv
    obtain ⟨u, rfl⟩ := (mem_colSpan_iff _ _).mp hv
    rw [mulVec_fromRows_one, mulVec_companionMatrix_sum_elim,
      sum_elim_mem_colSpan_fromRows_one_iff]
    have hmul := congrArg (fun M ↦ Matrix.mulVec M u) hX
    simp only [Matrix.add_mulVec, sq, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec] at hmul
    ext i
    have hi := congrFun hmul i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    simp only [Pi.neg_apply, Pi.sub_apply]
    linear_combination hi
  · intro hinv
    ext i j
    have hv : Matrix.mulVec (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X) (Pi.single j 1) ∈
        colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X) :=
      (mem_colSpan_iff _ _).mpr ⟨Pi.single j 1, rfl⟩
    have hcv := hinv _ hv
    rw [mulVec_fromRows_one, mulVec_companionMatrix_sum_elim,
      sum_elim_mem_colSpan_fromRows_one_iff] at hcv
    have hi := congrFun hcv i
    have hmul : Matrix.mulVec (X ^ 2 + B * X + C) (Pi.single j 1) i = 0 := by
      simp only [Matrix.add_mulVec, sq, ← Matrix.mulVec_mulVec, Pi.add_apply]
      simp only [Pi.neg_apply, Pi.sub_apply] at hi
      linear_combination hi
    simpa [Matrix.mulVec_single] using hmul

/-- Complementarity of the column spans of $\begin{pmatrix} \mathbf{1} \\ X \end{pmatrix}$ and
$\begin{pmatrix} \mathbf{1} \\ Z \end{pmatrix}$ in $\mathbb{C}^{2n}$ is equivalent to
invertibility of $X - Z$. -/
theorem isCompl_colSpan_fromRows_iff_isUnit (X Z : Matrix (Fin n) (Fin n) ℂ) :
    IsCompl
        (colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X))
        (colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) Z)) ↔
      IsUnit (X - Z) := by
  let M₁ := colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X)
  let M₂ := colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) Z)
  constructor
  · intro hcompl
    refine Matrix.mulVec_injective_iff_isUnit.mp ?_
    change Function.Injective (X - Z).mulVecLin
    rw [injective_iff_map_eq_zero]
    intro u hu
    change Matrix.mulVec (X - Z) u = 0 at hu
    have hXZ : Matrix.mulVec X u = Matrix.mulVec Z u := by
      simpa [Matrix.sub_mulVec, sub_eq_zero] using hu
    have hv₁ : Sum.elim u (Matrix.mulVec X u) ∈ M₁ :=
      (sum_elim_mem_colSpan_fromRows_one_iff X u _).mpr rfl
    have hv₂ : Sum.elim u (Matrix.mulVec X u) ∈ M₂ := by
      rw [hXZ]
      exact (sum_elim_mem_colSpan_fromRows_one_iff Z u _).mpr rfl
    have hv0 : Sum.elim u (Matrix.mulVec X u) = 0 := hcompl.disjoint.le_bot ⟨hv₁, hv₂⟩
    exact funext fun i ↦ congrFun hv0 (Sum.inl i)
  · intro hu
    have hudet : IsUnit (X - Z).det := (X - Z).isUnit_iff_isUnit_det.mp hu
    refine ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun w _ ↦ ?_)⟩
    · obtain ⟨u₁, hu₁⟩ := (mem_colSpan_iff _ _).mp hv.1
      obtain ⟨u₂, hu₂⟩ := (mem_colSpan_iff _ _).mp hv.2
      rw [mulVec_fromRows_one] at hu₁ hu₂
      have hu12 : u₁ = u₂ := funext fun i ↦ by
        have h1 := congrFun hu₁ (Sum.inl i)
        have h2 := congrFun hu₂ (Sum.inl i)
        exact h1.trans h2.symm
      subst hu12
      have hXZ : Matrix.mulVec (X - Z) u₁ = 0 := by
        rw [Matrix.sub_mulVec, sub_eq_zero]
        ext i
        exact (congrFun hu₁ (Sum.inr i)).trans (congrFun hu₂ (Sum.inr i)).symm
      have hu0 : u₁ = 0 := Matrix.mulVec_injective_iff_isUnit.mpr hu (by simpa using hXZ)
      rw [← hu₁, hu0, Matrix.mulVec_zero, Sum.elim_zero_zero]
    · let a : Fin n → ℂ := fun i ↦ w (Sum.inl i)
      let b : Fin n → ℂ := fun i ↦ w (Sum.inr i)
      have hw : w = Sum.elim a b := funext fun i ↦ by rcases i with i | i <;> rfl
      let u₁ : Fin n → ℂ := Matrix.mulVec (X - Z)⁻¹ (b - Matrix.mulVec Z a)
      let u₂ : Fin n → ℂ := a - u₁
      have hv₁ : Sum.elim u₁ (Matrix.mulVec X u₁) ∈ M₁ :=
        (sum_elim_mem_colSpan_fromRows_one_iff X u₁ _).mpr rfl
      have hv₂ : Sum.elim u₂ (Matrix.mulVec Z u₂) ∈ M₂ :=
        (sum_elim_mem_colSpan_fromRows_one_iff Z u₂ _).mpr rfl
      have hsum : Sum.elim u₁ (Matrix.mulVec X u₁) + Sum.elim u₂ (Matrix.mulVec Z u₂) = w := by
        rw [hw]
        ext i
        rcases i with i | i
        · simp [u₂]
        · have hmul : Matrix.mulVec (X - Z) u₁ = b - Matrix.mulVec Z a := by
            simp only [u₁, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hudet,
              Matrix.one_mulVec]
          have hmul_i := congrFun hmul i
          simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply,
            Sum.elim_inr, u₂] at hmul_i ⊢
          linear_combination hmul_i
      rw [← hsum]
      exact Submodule.add_mem_sup hv₁ hv₂

/-- Matrices $X, Z \in \mathbb{C}^{n \times n}$ form a complete pair of right solvents of
$L(\lambda)$ if and only if the column spans of $\begin{pmatrix} \mathbf{1} \\ X \end{pmatrix}$
and $\begin{pmatrix} \mathbf{1} \\ Z \end{pmatrix}$ are $\mathcal{C}_1$-invariant and
complementary in $\mathbb{C}^{2n}$. -/
theorem isCompletePair_iff_invariant_and_isCompl (B C X Z : Matrix (Fin n) (Fin n) ℂ) :
    IsCompletePair B C X Z ↔
      (∀ v ∈ colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X),
        Matrix.mulVec (companionMatrix B C) v ∈
          colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X)) ∧
      (∀ v ∈ colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) Z),
        Matrix.mulVec (companionMatrix B C) v ∈
          colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) Z)) ∧
      IsCompl
        (colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X))
        (colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) Z)) := by
  rw [isCompletePair_def, isRightSolvent_iff_invariant_colSpan B C X,
    isRightSolvent_iff_invariant_colSpan B C Z, isCompl_colSpan_fromRows_iff_isUnit X Z]

end InvariantSubspacesAndCompletePairs

section JordanChainSplittings

private lemma exists_jordanChainBasis_of_end {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (g : Module.End ℂ V) :
    ∃ (ι : Type) (_ : Fintype ι) (len : ι → ℕ) (lam : ι → ℂ)
      (h : ∀ r : ι, Fin (len r + 1) → V),
      (∀ r, h r ⟨0, Nat.zero_lt_succ _⟩ ≠ 0) ∧
      (∀ r, g (h r ⟨0, Nat.zero_lt_succ _⟩) = lam r • h r ⟨0, Nat.zero_lt_succ _⟩) ∧
      (∀ r (i : ℕ) (hi : i < len r),
        g (h r ⟨i + 1, Nat.succ_lt_succ hi⟩) =
          lam r • h r ⟨i + 1, Nat.succ_lt_succ hi⟩ + h r ⟨i, Nat.lt_succ_of_lt hi⟩) ∧
      LinearIndependent ℂ (fun p : Σ r, Fin (len r + 1) ↦ h p.1 p.2) ∧
      Submodule.span ℂ (Set.range fun p : Σ r, Fin (len r + 1) ↦ h p.1 p.2) = ⊤ := by
  classical
  let b := Module.finBasis ℂ V
  have hmem : ∀ k : Fin (Module.finrank ℂ V),
      ∃ f : ℂ →₀ V, (∀ μ, f μ ∈ g.maxGenEigenspace μ) ∧ (f.sum fun _ v ↦ v) = b k := by
    intro k
    have hk : b k ∈ ⨆ μ : ℂ, g.maxGenEigenspace μ := by
      rw [g.iSup_maxGenEigenspace_eq_top]
      exact Submodule.mem_top
    exact (Submodule.mem_iSup_iff_exists_finsupp g.maxGenEigenspace (b k)).mp hk
  choose f hf_mem hf_sum using hmem
  let s : Finset ℂ := Finset.univ.biUnion fun k ↦ (f k).support
  let E : s → Submodule ℂ V := fun μ ↦ g.maxGenEigenspace μ.1
  have hE_inv : ∀ (μ : s) (x : V), x ∈ E μ → (g - μ.1 • (1 : Module.End ℂ V)) x ∈ E μ := by
    intro μ x hx
    have hgx : g x ∈ E μ := g.genEigenspace_mem_invtSubmodule μ.1 ⊤ hx
    simpa only [LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.smul_apply,
      LinearMap.id_apply] using (E μ).sub_mem hgx ((E μ).smul_mem μ.1 hx)
  let gSub : ∀ μ : s, Module.End ℂ (E μ) := fun μ ↦
    (g - μ.1 • (1 : Module.End ℂ V)).restrict (hE_inv μ)
  have h_nil : ∀ μ : s, IsNilpotent (gSub μ) := fun μ ↦
    Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap g μ.1 (hE_inv μ)
  have hex : ∀ μ : s, ∃ (ιμ : Type) (_ : Fintype ιμ), Nonempty ((gSub μ).JordanChainBasis ιμ) :=
    fun μ ↦ Module.End.exists_jordanChainBasis (h_nil μ)
  choose ιμ instFintype cμ_ne using hex
  let cμ : ∀ μ : s, (gSub μ).JordanChainBasis (ιμ μ) := fun μ ↦ Classical.arbitrary _
  let ι : Type := Σ μ : s, ιμ μ
  let len : ι → ℕ := fun r ↦ (cμ r.1).len r.2 - 1
  let lam : ι → ℂ := fun r ↦ r.1.1
  let h : ∀ r : ι, Fin (len r + 1) → V := fun r j ↦
    (((gSub r.1) ^ (len r - (j : ℕ))) ((cμ r.1).head r.2) : V)
  have hlen_succ : ∀ r : ι, len r + 1 = (cμ r.1).len r.2 := fun r ↦
    Nat.sub_add_cancel ((cμ r.1).len_pos r.2)
  have h_indep : iSupIndep E :=
    g.independent_maxGenEigenspace.comp Subtype.coe_injective
  have h_sup : ⨆ μ : s, E μ = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro - ⟨k, rfl⟩
    rw [← hf_sum k, Finsupp.sum]
    refine Submodule.sum_mem _ fun μ hμ ↦ ?_
    have hμs : μ ∈ s := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hμ⟩
    exact Submodule.mem_iSup_of_mem ⟨μ, hμs⟩ (hf_mem k μ)
  have h_int : DirectSum.IsInternal E :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top h_indep h_sup
  let eμ : ∀ μ : s, (Σ i : ιμ μ, Fin ((cμ μ).len i)) ≃ (Σ i : ιμ μ, Fin (len ⟨μ, i⟩ + 1)) :=
    fun μ ↦
      { toFun := fun ⟨i, k⟩ ↦ ⟨i, ⟨len ⟨μ, i⟩ - k.1, by
          have hk := k.isLt
          dsimp only [len]
          omega⟩⟩
        invFun := fun ⟨i, j⟩ ↦ ⟨i, ⟨len ⟨μ, i⟩ - j.1, by
          have hpos := (cμ μ).len_pos i
          dsimp only [len]
          omega⟩⟩
        left_inv := fun ⟨i, k⟩ ↦ Sigma.ext rfl (heq_of_eq (Fin.ext (by
          have hpos := (cμ μ).len_pos i
          have hk := k.isLt
          dsimp only [len]
          omega)))
        right_inv := fun ⟨i, j⟩ ↦ Sigma.ext rfl (heq_of_eq (Fin.ext (by
          exact Nat.sub_sub_self (Nat.lt_succ_iff.mp j.isLt)))) }
  let bμ : ∀ μ : s, Basis (Σ i : ιμ μ, Fin (len ⟨μ, i⟩ + 1)) ℂ (E μ) := fun μ ↦
    (cμ μ).basis.reindex (eμ μ)
  let B := h_int.collectedBasis bμ
  let e : (Σ r : ι, Fin (len r + 1)) ≃ (Σ μ : s, Σ i : ιμ μ, Fin (len ⟨μ, i⟩ + 1)) :=
    Equiv.sigmaAssoc (fun (μ : s) (i : ιμ μ) ↦ Fin (len ⟨μ, i⟩ + 1))
  have hB_apply : ∀ p : Σ r : ι, Fin (len r + 1), B (e p) = h p.1 p.2 := by
    rintro ⟨⟨μ, i⟩, j⟩
    change B ⟨μ, ⟨i, j⟩⟩ = h ⟨μ, i⟩ j
    rw [DirectSum.IsInternal.collectedBasis_coe]
    dsimp only [bμ]
    rw [Basis.reindex_apply, Module.End.JordanChainBasis.basis_apply]
    rfl
  refine ⟨ι, inferInstance, len, lam, h, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hzero
    have hpos : 0 < (cμ r.1).len r.2 := (cμ r.1).len_pos r.2
    have hlen_lt : len r < (cμ r.1).len r.2 := by
      dsimp only [len]
      omega
    have hbasis_ne : (cμ r.1).basis ⟨r.2, ⟨len r, hlen_lt⟩⟩ ≠ 0 :=
      (cμ r.1).basis.ne_zero ⟨r.2, ⟨len r, hlen_lt⟩⟩
    apply hbasis_ne
    ext1
    simpa [h, Module.End.JordanChainBasis.basis_apply] using hzero
  · intro r
    have hpow : (gSub r.1) (((gSub r.1) ^ len r) ((cμ r.1).head r.2)) = 0 := by
      rw [← _root_.mul_apply_eq_comp, ← pow_succ', hlen_succ r, (cμ r.1).pow_len_apply_head r.2]
    have hcoe := congrArg Subtype.val hpow
    change (g - r.1.1 • (1 : Module.End ℂ V))
      (((gSub r.1 ^ len r) ((cμ r.1).head r.2) : E r.1) : V) = 0 at hcoe
    simp only [LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero] at hcoe
    simpa [h, lam] using hcoe
  · intro r i hi
    have hstep_pow : (gSub r.1) (((gSub r.1) ^ (len r - (i + 1))) ((cμ r.1).head r.2)) =
        ((gSub r.1) ^ (len r - i)) ((cμ r.1).head r.2) := by
      rw [← _root_.mul_apply_eq_comp, ← pow_succ']
      congr 2
      omega
    have hcoe := congrArg Subtype.val hstep_pow
    change (g - r.1.1 • (1 : Module.End ℂ V))
      (((gSub r.1 ^ (len r - (i + 1))) ((cμ r.1).head r.2) : E r.1) : V) =
      (((gSub r.1 ^ (len r - i)) ((cμ r.1).head r.2) : E r.1) : V) at hcoe
    simp only [LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_iff_eq_add] at hcoe
    simpa [h, lam, add_comm] using hcoe
  · have hBeq : (fun p : Σ r : ι, Fin (len r + 1) ↦ h p.1 p.2) = B ∘ e :=
      funext fun p ↦ (hB_apply p).symm
    rw [hBeq, linearIndependent_equiv]
    exact B.linearIndependent
  · have hBeq : (fun p : Σ r : ι, Fin (len r + 1) ↦ h p.1 p.2) = B ∘ e :=
      funext fun p ↦ (hB_apply p).symm
    rw [hBeq, EquivLike.range_comp]
    exact B.span_eq

/-- Forward direction of Proposition `p:choice of M`: if $M_1, M_2 \subseteq \mathbb{C}^m$ are
complementary $\mathcal{C}$-invariant subspaces, then $\mathbb{C}^m$ admits a Jordan-chain basis
for $\mathcal{C}$ whose chains each lie wholly in $M_1$ or wholly in $M_2$. -/
theorem exists_jordanChainBasis_of_invariant_isCompl
    {m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    {M₁ M₂ : Submodule ℂ (Fin m → ℂ)}
    (hM₁ : ∀ v ∈ M₁, C.mulVecLin v ∈ M₁)
    (hM₂ : ∀ v ∈ M₂, C.mulVecLin v ∈ M₂)
    (hcompl : IsCompl M₁ M₂) :
    ∃ (ι : Type) (_ : Fintype ι) (len : ι → ℕ) (lam : ι → ℂ)
      (h : ∀ r : ι, Fin (len r + 1) → (Fin m → ℂ)) (inFirst : ι → Bool),
      (∀ r, IsMatrixJordanChain C (lam r) (h r)) ∧
      LinearIndependent ℂ (fun p : Σ r, Fin (len r + 1) ↦ h p.1 p.2) ∧
      Submodule.span ℂ (Set.range fun p : Σ r, Fin (len r + 1) ↦ h p.1 p.2) = ⊤ ∧
      (∀ r, if inFirst r then (∀ j, h r j ∈ M₁) else (∀ j, h r j ∈ M₂)) := by
  obtain ⟨ι₁, _, len₁, lam₁, h₁, hne₁, heig₁, hstep₁, hli₁, hspan₁⟩ :=
    exists_jordanChainBasis_of_end (C.mulVecLin.restrict hM₁)
  obtain ⟨ι₂, _, len₂, lam₂, h₂, hne₂, heig₂, hstep₂, hli₂, hspan₂⟩ :=
    exists_jordanChainBasis_of_end (C.mulVecLin.restrict hM₂)
  let ι : Type := ι₁ ⊕ ι₂
  let len : ι → ℕ := fun r ↦ match r with
    | Sum.inl r₁ => len₁ r₁
    | Sum.inr r₂ => len₂ r₂
  let lam : ι → ℂ := fun r ↦ match r with
    | Sum.inl r₁ => lam₁ r₁
    | Sum.inr r₂ => lam₂ r₂
  let h : ∀ r : ι, Fin (len r + 1) → (Fin m → ℂ) := fun r ↦ match r with
    | Sum.inl r₁ => fun j ↦ (h₁ r₁ j : Fin m → ℂ)
    | Sum.inr r₂ => fun j ↦ (h₂ r₂ j : Fin m → ℂ)
  let inFirst : ι → Bool := Sum.elim (fun _ ↦ true) (fun _ ↦ false)
  have hF : (fun p : Σ r : ι, Fin (len r + 1) ↦ h p.1 p.2) =
      Sum.elim
        (fun p : Σ r₁, Fin (len₁ r₁ + 1) ↦ (h₁ p.1 p.2 : Fin m → ℂ))
        (fun p : Σ r₂, Fin (len₂ r₂ + 1) ↦ (h₂ p.1 p.2 : Fin m → ℂ)) ∘
      Equiv.sumSigmaDistrib (fun r : ι ↦ Fin (len r + 1)) := by
    funext p
    rcases p with ⟨r₁ | r₂, j⟩ <;> rfl
  refine ⟨ι, inferInstance, len, lam, h, inFirst, ?_, ?_, ?_, ?_⟩
  · rintro (r₁ | r₂)
    · rw [isMatrixJordanChain_def]
      refine ⟨fun h0 ↦ hne₁ r₁ (Subtype.ext h0), ?_, ?_⟩
      · have hcoe := congrArg Subtype.val (heig₁ r₁)
        simpa [h, lam] using hcoe
      · intro i hi
        have hcoe := congrArg Subtype.val (hstep₁ r₁ i hi)
        simpa [h, lam] using hcoe
    · rw [isMatrixJordanChain_def]
      refine ⟨fun h0 ↦ hne₂ r₂ (Subtype.ext h0), ?_, ?_⟩
      · have hcoe := congrArg Subtype.val (heig₂ r₂)
        simpa [h, lam] using hcoe
      · intro i hi
        have hcoe := congrArg Subtype.val (hstep₂ r₂ i hi)
        simpa [h, lam] using hcoe
  · have hli₁' : LinearIndependent ℂ
        (fun p : Σ r₁, Fin (len₁ r₁ + 1) ↦ (h₁ p.1 p.2 : Fin m → ℂ)) :=
      (M₁.subtype.linearIndependent_iff (Submodule.ker_subtype M₁)).mpr hli₁
    have hli₂' : LinearIndependent ℂ
        (fun p : Σ r₂, Fin (len₂ r₂ + 1) ↦ (h₂ p.1 p.2 : Fin m → ℂ)) :=
      (M₂.subtype.linearIndependent_iff (Submodule.ker_subtype M₂)).mpr hli₂
    have hdisj : Disjoint
        (Submodule.span ℂ
          (Set.range fun p : Σ r₁, Fin (len₁ r₁ + 1) ↦ (h₁ p.1 p.2 : Fin m → ℂ)))
        (Submodule.span ℂ
          (Set.range fun p : Σ r₂, Fin (len₂ r₂ + 1) ↦ (h₂ p.1 p.2 : Fin m → ℂ))) := by
      refine hcompl.disjoint.mono (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨p, rfl⟩; exact (h₁ p.1 p.2).2
      · rintro _ ⟨p, rfl⟩; exact (h₂ p.1 p.2).2
    rw [hF, linearIndependent_equiv]
    exact hli₁'.sum_type hli₂' hdisj
  · have hsp₁ : Submodule.span ℂ
        (Set.range fun p : Σ r₁, Fin (len₁ r₁ + 1) ↦ (h₁ p.1 p.2 : Fin m → ℂ)) = M₁ := by
      have hmap := congrArg (Submodule.map M₁.subtype) hspan₁
      rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp] at hmap
      exact hmap
    have hsp₂ : Submodule.span ℂ
        (Set.range fun p : Σ r₂, Fin (len₂ r₂ + 1) ↦ (h₂ p.1 p.2 : Fin m → ℂ)) = M₂ := by
      have hmap := congrArg (Submodule.map M₂.subtype) hspan₂
      rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp] at hmap
      exact hmap
    rw [hF, EquivLike.range_comp, Set.Sum.elim_range, Submodule.span_union, hsp₁, hsp₂,
      hcompl.sup_eq_top]
  · rintro (r₁ | r₂)
    · simp only [inFirst, Sum.elim_inl, ↓reduceIte]
      intro j
      exact (h₁ r₁ j).2
    · simp only [inFirst, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte]
      intro j
      exact (h₂ r₂ j).2

private lemma invariant_span_jordanChains
    {m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    {ι : Type*} (len : ι → ℕ) (lam : ι → ℂ)
    (h : ∀ r : ι, Fin (len r + 1) → (Fin m → ℂ))
    (hchain : ∀ r, IsMatrixJordanChain C (lam r) (h r))
    (P : ι → Prop) :
    ∀ v ∈ Submodule.span ℂ {v | ∃ (r : ι) (_ : P r) (j : Fin (len r + 1)), v = h r j},
      C.mulVecLin v ∈
        Submodule.span ℂ {v | ∃ (r : ι) (_ : P r) (j : Fin (len r + 1)), v = h r j} := by
  let M := Submodule.span ℂ {v | ∃ (r : ι) (_ : P r) (j : Fin (len r + 1)), v = h r j}
  intro v hv
  refine Submodule.span_induction (p := fun w _ ↦ C.mulVecLin w ∈ M) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨r, hrP, j, rfl⟩
    obtain ⟨h0ne, h0eig, hstep⟩ := (isMatrixJordanChain_def C (lam r) (h r)).mp (hchain r)
    rcases j with ⟨jval, hjlt⟩
    rcases Nat.eq_zero_or_pos jval with rfl | hjpos
    · have hj0 : (⟨0, hjlt⟩ : Fin (len r + 1)) = ⟨0, Nat.zero_lt_succ (len r)⟩ := rfl
      rw [hj0, Matrix.mulVecLin_apply, h0eig]
      exact M.smul_mem (lam r) (Submodule.subset_span ⟨r, hrP, ⟨0, Nat.zero_lt_succ _⟩, rfl⟩)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
      have hi : i < len r := Nat.succ_lt_succ_iff.mp hjlt
      have hji : (⟨i + 1, hjlt⟩ : Fin (len r + 1)) = ⟨i + 1, Nat.succ_lt_succ hi⟩ := rfl
      rw [hji, Matrix.mulVecLin_apply, hstep i hi]
      exact M.add_mem
        (M.smul_mem (lam r) (Submodule.subset_span ⟨r, hrP, ⟨i + 1, Nat.succ_lt_succ hi⟩, rfl⟩))
        (Submodule.subset_span ⟨r, hrP, ⟨i, Nat.lt_succ_of_lt hi⟩, rfl⟩)
  · simp only [map_zero, zero_mem]
  · intro x y _ _ hx hy
    rw [map_add]
    exact M.add_mem hx hy
  · intro c x _ hx
    rw [map_smul]
    exact M.smul_mem c hx

/-- Sharp partition converse of Proposition `p:choice of M`: given any Jordan-chain basis of
$\mathcal{C}$ and any bipartition `inFirst : ι → Bool` of its chains, the spans $M_1$ and $M_2$ of
the two parts are $\mathcal{C}$-invariant and form a direct-sum decomposition of $\mathbb{C}^m$. -/
theorem invariant_and_isCompl_of_jordanChainBasis_partition
    {m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    {ι : Type*} (len : ι → ℕ) (lam : ι → ℂ)
    (h : ∀ r : ι, Fin (len r + 1) → (Fin m → ℂ))
    (hchain : ∀ r, IsMatrixJordanChain C (lam r) (h r))
    (hli : LinearIndependent ℂ (fun p : Σ r, Fin (len r + 1) ↦ h p.1 p.2))
    (hspan : Submodule.span ℂ (Set.range fun p : Σ r, Fin (len r + 1) ↦ h p.1 p.2) = ⊤)
    (inFirst : ι → Bool) :
    (∀ v ∈ Submodule.span ℂ
        {v | ∃ (r : ι) (_ : inFirst r = true) (j : Fin (len r + 1)), v = h r j},
      C.mulVecLin v ∈ Submodule.span ℂ
        {v | ∃ (r : ι) (_ : inFirst r = true) (j : Fin (len r + 1)), v = h r j}) ∧
    (∀ v ∈ Submodule.span ℂ
        {v | ∃ (r : ι) (_ : inFirst r = false) (j : Fin (len r + 1)), v = h r j},
      C.mulVecLin v ∈ Submodule.span ℂ
        {v | ∃ (r : ι) (_ : inFirst r = false) (j : Fin (len r + 1)), v = h r j}) ∧
    IsCompl
      (Submodule.span ℂ
        {v | ∃ (r : ι) (_ : inFirst r = true) (j : Fin (len r + 1)), v = h r j})
      (Submodule.span ℂ
        {v | ∃ (r : ι) (_ : inFirst r = false) (j : Fin (len r + 1)), v = h r j}) := by
  let M₁ := Submodule.span ℂ
    {v | ∃ (r : ι) (_ : inFirst r = true) (j : Fin (len r + 1)), v = h r j}
  let M₂ := Submodule.span ℂ
    {v | ∃ (r : ι) (_ : inFirst r = false) (j : Fin (len r + 1)), v = h r j}
  refine ⟨invariant_span_jordanChains C len lam h hchain (fun r ↦ inFirst r = true),
    invariant_span_jordanChains C len lam h hchain (fun r ↦ inFirst r = false), ?_⟩
  let S₁ : Set (Σ r, Fin (len r + 1)) := {p | inFirst p.1 = true}
  let S₂ : Set (Σ r, Fin (len r + 1)) := {p | inFirst p.1 = false}
  have hM₁_eq : M₁ = Submodule.span ℂ ((fun p : Σ r, Fin (len r + 1) ↦ h p.1 p.2) '' S₁) := by
    refine congrArg (Submodule.span ℂ) (Set.ext fun v ↦ ?_)
    constructor
    · rintro ⟨r, hr, j, rfl⟩
      exact ⟨⟨r, j⟩, hr, rfl⟩
    · rintro ⟨⟨r, j⟩, hr, rfl⟩
      exact ⟨r, hr, j, rfl⟩
  have hM₂_eq : M₂ = Submodule.span ℂ ((fun p : Σ r, Fin (len r + 1) ↦ h p.1 p.2) '' S₂) := by
    refine congrArg (Submodule.span ℂ) (Set.ext fun v ↦ ?_)
    constructor
    · rintro ⟨r, hr, j, rfl⟩
      exact ⟨⟨r, j⟩, hr, rfl⟩
    · rintro ⟨⟨r, j⟩, hr, rfl⟩
      exact ⟨r, hr, j, rfl⟩
  have hdisj : Disjoint M₁ M₂ := by
    rw [hM₁_eq, hM₂_eq]
    refine hli.disjoint_span_image (Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_)
    change inFirst p.1 = true at hp₁
    change inFirst p.1 = false at hp₂
    rw [hp₁] at hp₂
    cases hp₂
  have hcodisj : Codisjoint M₁ M₂ := by
    rw [codisjoint_iff, ← top_le_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨⟨r, j⟩, rfl⟩
    cases hbr : inFirst r
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨r, hbr, j, rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨r, hbr, j, rfl⟩)
  exact ⟨hdisj, hcodisj⟩

/-- Counterexamples to the unpartitioned converse of Proposition `p:choice of M` in
`arXiv:2405.07210v1` (lines 754–755). On the $2 \times 2$ companion matrix
$\mathcal{C}_1 = \begin{pmatrix} 0 & 1 \\ -2 & 3 \end{pmatrix}$ with eigenvectors
$h_1 = (1, 1)^{\mathsf{T}}$ ($\lambda_1 = 1$) and $h_2 = (1, 2)^{\mathsf{T}}$ ($\lambda_2 = 2$):
1. With $M_1 = \mathbb{C}^2$ and $M_2 = \mathrm{span}\{h_1\}$ (a proper $1$-dimensional subspace),
   every chain of $\{h_1, h_2\}$ lies in $M_1$ or $M_2$ and both subspaces are
   $\mathcal{C}_1$-invariant, yet $\neg\mathrm{IsCompl}\,M_1\,M_2$.
2. With $M_1 = \mathbb{C}^2$ and $M_2 = \mathrm{span}\{h_1 + h_2\}$, every chain lies in $M_1$ or
   $M_2$, yet $M_2$ is neither $\mathcal{C}_1$-invariant nor complementary to $M_1$.
3. Among proper $1$-dimensional subspaces, $M_1 = M_2 = \mathrm{span}\{h_1\}$ gives two
   $\mathcal{C}_1$-invariant subspaces that are not complementary, whereas
   $M_1 = \mathrm{span}\{h_1\}$ and $M_2 = \mathrm{span}\{h_1 + h_2\}$ are complementary while
   $M_2$ is not $\mathcal{C}_1$-invariant. -/
theorem erratum_choice_of_M_converse_counterexample :
    ∃ (h₁ h₂ : Fin 1 ⊕ Fin 1 → ℂ),
      (∀ r : Fin 2, IsMatrixJordanChain
        (companionMatrix (-3 : Matrix (Fin 1) (Fin 1) ℂ) (2 : Matrix (Fin 1) (Fin 1) ℂ))
        (![1, 2] r) (![fun _ : Fin 1 ↦ h₁, fun _ : Fin 1 ↦ h₂] r)) ∧
      LinearIndependent ℂ
        (fun p : Σ _ : Fin 2, Fin 1 ↦ (![fun _ : Fin 1 ↦ h₁, fun _ : Fin 1 ↦ h₂] p.1) p.2) ∧
      Submodule.span ℂ (Set.range
        (fun p : Σ _ : Fin 2, Fin 1 ↦ (![fun _ : Fin 1 ↦ h₁, fun _ : Fin 1 ↦ h₂] p.1) p.2)) =
        ⊤ ∧
      ((Submodule.span ℂ {h₁} : Submodule ℂ (Fin 1 ⊕ Fin 1 → ℂ)) ≠ ⊤ ∧
        Module.finrank ℂ (Submodule.span ℂ {h₁} : Submodule ℂ (Fin 1 ⊕ Fin 1 → ℂ)) = 1 ∧
        (∀ r : Fin 2,
          (∀ j : Fin 1, (![fun _ ↦ h₁, fun _ ↦ h₂] r) j ∈
            (⊤ : Submodule ℂ (Fin 1 ⊕ Fin 1 → ℂ))) ∨
          (∀ j : Fin 1, (![fun _ ↦ h₁, fun _ ↦ h₂] r) j ∈ Submodule.span ℂ {h₁})) ∧
        (∀ v ∈ (⊤ : Submodule ℂ (Fin 1 ⊕ Fin 1 → ℂ)),
          (companionMatrix (-3 : Matrix (Fin 1) (Fin 1) ℂ) (2 : Matrix (Fin 1) (Fin 1) ℂ)).mulVecLin
            v ∈ (⊤ : Submodule ℂ (Fin 1 ⊕ Fin 1 → ℂ))) ∧
        (∀ v ∈ Submodule.span ℂ {h₁},
          (companionMatrix (-3 : Matrix (Fin 1) (Fin 1) ℂ) (2 : Matrix (Fin 1) (Fin 1) ℂ)).mulVecLin
            v ∈ Submodule.span ℂ {h₁}) ∧
        ¬IsCompl (⊤ : Submodule ℂ (Fin 1 ⊕ Fin 1 → ℂ)) (Submodule.span ℂ {h₁})) ∧
      ((Submodule.span ℂ {h₁ + h₂} : Submodule ℂ (Fin 1 ⊕ Fin 1 → ℂ)) ≠ ⊤ ∧
        Module.finrank ℂ (Submodule.span ℂ {h₁ + h₂} : Submodule ℂ (Fin 1 ⊕ Fin 1 → ℂ)) = 1 ∧
        (∀ r : Fin 2,
          (∀ j : Fin 1, (![fun _ ↦ h₁, fun _ ↦ h₂] r) j ∈
            (⊤ : Submodule ℂ (Fin 1 ⊕ Fin 1 → ℂ))) ∨
          (∀ j : Fin 1, (![fun _ ↦ h₁, fun _ ↦ h₂] r) j ∈ Submodule.span ℂ {h₁ + h₂})) ∧
        ¬(∀ v ∈ Submodule.span ℂ {h₁ + h₂},
          (companionMatrix (-3 : Matrix (Fin 1) (Fin 1) ℂ) (2 : Matrix (Fin 1) (Fin 1) ℂ)).mulVecLin
            v ∈ Submodule.span ℂ {h₁ + h₂}) ∧
        ¬IsCompl (⊤ : Submodule ℂ (Fin 1 ⊕ Fin 1 → ℂ)) (Submodule.span ℂ {h₁ + h₂})) ∧
      (¬IsCompl (Submodule.span ℂ {h₁} : Submodule ℂ (Fin 1 ⊕ Fin 1 → ℂ))
        (Submodule.span ℂ {h₁})) ∧
      IsCompl (Submodule.span ℂ {h₁} : Submodule ℂ (Fin 1 ⊕ Fin 1 → ℂ))
        (Submodule.span ℂ {h₁ + h₂}) := by
  let C := companionMatrix (-3 : Matrix (Fin 1) (Fin 1) ℂ) (2 : Matrix (Fin 1) (Fin 1) ℂ)
  let h₁ : Fin 1 ⊕ Fin 1 → ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)
  let h₂ : Fin 1 ⊕ Fin 1 → ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)
  have h3 : (3 : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.diagonal (fun _ ↦ 3) := rfl
  have h2 : (2 : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.diagonal (fun _ ↦ 2) := rfl
  have hh₁_ne : h₁ ≠ 0 := fun h ↦ one_ne_zero (congrFun h (Sum.inl 0))
  have hh₂_ne : h₂ ≠ 0 := fun h ↦ one_ne_zero (congrFun h (Sum.inl 0))
  have h12_ne : h₁ + h₂ ≠ 0 := fun h ↦ by
    have h0 := congrFun h (Sum.inl 0)
    simp [h₁, h₂] at h0
  have hCh₁ : Matrix.mulVec C h₁ = (1 : ℂ) • h₁ := by
    rw [mulVec_companionMatrix_sum_elim]
    ext i
    rcases i with i | i <;> fin_cases i <;> simp [h₁, h2, h3]
    norm_num
  have hCh₂ : Matrix.mulVec C h₂ = (2 : ℂ) • h₂ := by
    rw [mulVec_companionMatrix_sum_elim]
    ext i
    rcases i with i | i <;> fin_cases i <;> simp [h₂, h2, h3]
    norm_num
  have hchain : ∀ r : Fin 2, IsMatrixJordanChain C (![1, 2] r)
      (![fun _ : Fin 1 ↦ h₁, fun _ : Fin 1 ↦ h₂] r) := by
    intro r
    fin_cases r
    · rw [isMatrixJordanChain_def]
      exact ⟨hh₁_ne, hCh₁, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
    · rw [isMatrixJordanChain_def]
      exact ⟨hh₂_ne, hCh₂, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  have hli_pair : LinearIndependent ℂ ![h₁, h₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hinl : c 0 + c 1 = 0 := by
      simpa [Fin.sum_univ_two, h₁, h₂] using congrFun hc (Sum.inl 0)
    have hinr : c 0 + c 1 * 2 = 0 := by
      simpa [Fin.sum_univ_two, h₁, h₂] using congrFun hc (Sum.inr 0)
    have hc1 : c 1 = 0 := by linear_combination hinr - hinl
    have hc0 : c 0 = 0 := by linear_combination hinl - hc1
    fin_cases i <;> assumption
  have hli : LinearIndependent ℂ
      (fun p : Σ _ : Fin 2, Fin 1 ↦ (![fun _ : Fin 1 ↦ h₁, fun _ : Fin 1 ↦ h₂] p.1) p.2) := by
    let e : (Σ _ : Fin 2, Fin 1) ≃ Fin 2 :=
      { toFun := fun p ↦ p.1
        invFun := fun r ↦ ⟨r, 0⟩
        left_inv := fun ⟨r, j⟩ ↦ by fin_cases j; rfl
        right_inv := fun r ↦ rfl }
    have hcomp : (fun p : Σ _ : Fin 2, Fin 1 ↦
        (![fun _ : Fin 1 ↦ h₁, fun _ : Fin 1 ↦ h₂] p.1) p.2) = ![h₁, h₂] ∘ e := by
      ext ⟨r, j⟩
      fin_cases r <;> fin_cases j <;> rfl
    rw [hcomp]
    exact hli_pair.comp e e.injective
  have hspan : Submodule.span ℂ (Set.range
      (fun p : Σ _ : Fin 2, Fin 1 ↦ (![fun _ : Fin 1 ↦ h₁, fun _ : Fin 1 ↦ h₂] p.1) p.2)) =
      ⊤ := by
    rw [eq_top_iff]
    intro w _
    let a : ℂ := 2 * w (Sum.inl 0) - w (Sum.inr 0)
    let b : ℂ := w (Sum.inr 0) - w (Sum.inl 0)
    have hw : w = a • h₁ + b • h₂ := by
      ext i
      rcases i with i | i <;> fin_cases i <;> simp [a, b, h₁, h₂] <;> ring
    rw [hw]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ a (Submodule.subset_span ⟨⟨0, 0⟩, rfl⟩))
      (Submodule.smul_mem _ b (Submodule.subset_span ⟨⟨1, 0⟩, rfl⟩))
  have hnot_inv :
      ¬(∀ v ∈ Submodule.span ℂ {h₁ + h₂}, C.mulVecLin v ∈ Submodule.span ℂ {h₁ + h₂}) := by
    intro hinv
    have hmem := hinv (h₁ + h₂) (Submodule.subset_span (Set.mem_singleton _))
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hCh12 : C.mulVecLin (h₁ + h₂) = h₁ + (2 : ℂ) • h₂ := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_add, hCh₁, hCh₂, one_smul]
    rw [hCh12] at hc
    have hinl : c * (1 + 1) = 1 + 2 := by
      simpa [h₁, h₂] using congrFun hc (Sum.inl 0)
    have hinr : c * (1 + 2) = 1 + 2 * 2 := by
      simpa [h₁, h₂] using congrFun hc (Sum.inr 0)
    have hfalse : (0 : ℂ) = -1 := by linear_combination 3 * hinl - 2 * hinr
    norm_num at hfalse
  have hcompl_12 : IsCompl (Submodule.span ℂ {h₁} : Submodule ℂ (Fin 1 ⊕ Fin 1 → ℂ))
      (Submodule.span ℂ {h₁ + h₂}) := by
    refine ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun v ⟨hv1, hv2⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun w _ ↦ ?_)⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv1
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hv2
      have hinl : b * (1 + 1) = a := by
        simpa [h₁, h₂] using congrFun hb (Sum.inl 0)
      have hinr : b * (1 + 2) = a := by
        simpa [h₁, h₂] using congrFun hb (Sum.inr 0)
      have hb0 : b = 0 := by linear_combination hinr - hinl
      have ha0 : a = 0 := by linear_combination 2 * hb0 - hinl
      simp [ha0]
    · let a : ℂ := 3 * w (Sum.inl 0) - 2 * w (Sum.inr 0)
      let b : ℂ := w (Sum.inr 0) - w (Sum.inl 0)
      have hw : w = a • h₁ + b • (h₁ + h₂) := by
        ext i
        rcases i with i | i <;> fin_cases i <;> simp [a, b, h₁, h₂] <;> ring
      rw [hw]
      exact Submodule.add_mem_sup
        (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton _)))
        (Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_singleton _)))
  refine ⟨h₁, h₂, hchain, hli, hspan, ?_, ?_, ?_, hcompl_12⟩
  · refine ⟨?_, finrank_span_singleton hh₁_ne, fun r ↦ Or.inl fun _ ↦ trivial,
      fun _ _ ↦ trivial, fun v hv ↦ ?_, fun hcompl ↦ ?_⟩
    · intro htop
      have hh2 : h₂ ∈ (Submodule.span ℂ {h₁} : Submodule ℂ (Fin 1 ⊕ Fin 1 → ℂ)) :=
        htop.symm ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hh2
      have hinl : c = 1 := by
        simpa [h₁, h₂] using congrFun hc (Sum.inl 0)
      have hinr : c = 2 := by
        simpa [h₁, h₂] using congrFun hc (Sum.inr 0)
      have h12 : (1 : ℂ) = 2 := hinl.symm.trans hinr
      norm_num at h12
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [map_smul, Matrix.mulVecLin_apply, hCh₁, one_smul]
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
    · have hh1_bot : h₁ ∈ (⊥ : Submodule ℂ (Fin 1 ⊕ Fin 1 → ℂ)) :=
        hcompl.disjoint.le_bot ⟨Submodule.mem_top, Submodule.subset_span (Set.mem_singleton _)⟩
      exact hh₁_ne ((Submodule.eq_bot_iff _).mp rfl h₁ hh1_bot)
  · refine ⟨?_, finrank_span_singleton h12_ne, fun r ↦ Or.inl fun _ ↦ trivial, hnot_inv,
      fun hcompl ↦ ?_⟩
    · intro htop
      have hh1 : h₁ ∈ (Submodule.span ℂ {h₁ + h₂} : Submodule ℂ (Fin 1 ⊕ Fin 1 → ℂ)) :=
        htop.symm ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hh1
      have hinl : c * (1 + 1) = 1 := by
        simpa [h₁, h₂] using congrFun hc (Sum.inl 0)
      have hinr : c * (1 + 2) = 1 := by
        simpa [h₁, h₂] using congrFun hc (Sum.inr 0)
      have hfalse : (0 : ℂ) = 1 := by linear_combination 3 * hinl - 2 * hinr
      norm_num at hfalse
    · have h12_bot : h₁ + h₂ ∈ (⊥ : Submodule ℂ (Fin 1 ⊕ Fin 1 → ℂ)) :=
        hcompl.disjoint.le_bot ⟨Submodule.mem_top, Submodule.subset_span (Set.mem_singleton _)⟩
      exact h12_ne ((Submodule.eq_bot_iff _).mp rfl (h₁ + h₂) h12_bot)
  · intro hcompl
    have hh1_bot : h₁ ∈ (⊥ : Submodule ℂ (Fin 1 ⊕ Fin 1 → ℂ)) :=
      hcompl.disjoint.le_bot
        ⟨Submodule.subset_span (Set.mem_singleton _), Submodule.subset_span (Set.mem_singleton _)⟩
    exact hh₁_ne ((Submodule.eq_bot_iff _).mp rfl h₁ hh1_bot)

end JordanChainSplittings

section CounterexamplesAndEnumeration

/-- Example `ex:pencil with Jord`: the pencil $L(\lambda) = \lambda^2 \mathbf{1} - J$ with
$J = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ has no right solvents (every $X \in
\mathbb{C}^{2 \times 2}$ fails $X^2 = J$). Note: in `arXiv:2405.07210v1` line 780, the
intermediate displayed equation contains a sign typo $\lambda^2 \mathbf{1} + J$ before writing
$X^2 = J$ in line 784. -/
theorem not_exists_isRightSolvent_jordanTwo :
    ¬∃ X : Matrix (Fin 2) (Fin 2) ℂ,
      IsRightSolvent (0 : Matrix (Fin 2) (Fin 2) ℂ) (-!![0, 1; 0, 0]) X := by
  rintro ⟨X, hX⟩
  rw [isRightSolvent_def, Matrix.zero_mul, add_zero, add_neg_eq_zero] at hX
  have h00 : X 0 0 * X 0 0 + X 0 1 * X 1 0 = 0 := by
    have h := congrFun (congrFun hX 0) 0
    simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using h
  have h01 : X 0 0 * X 0 1 + X 0 1 * X 1 1 = 1 := by
    have h := congrFun (congrFun hX 0) 1
    simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using h
  have h10 : X 1 0 * X 0 0 + X 1 1 * X 1 0 = 0 := by
    have h := congrFun (congrFun hX 1) 0
    simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using h
  have h11 : X 1 0 * X 0 1 + X 1 1 * X 1 1 = 0 := by
    have h := congrFun (congrFun hX 1) 1
    simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using h
  have htr_ne : X 0 0 + X 1 1 ≠ 0 := by
    intro htr
    have hmul : X 0 0 * X 0 1 + X 0 1 * X 1 1 = X 0 1 * (X 0 0 + X 1 1) := by ring
    rw [hmul, htr, mul_zero] at h01
    exact zero_ne_one h01
  have hc0 : X 1 0 = 0 := by
    have hmul : X 1 0 * X 0 0 + X 1 1 * X 1 0 = X 1 0 * (X 0 0 + X 1 1) := by ring
    rw [hmul] at h10
    exact (mul_eq_zero.mp h10).resolve_right htr_ne
  rw [hc0, mul_zero, add_zero] at h00
  rw [hc0, zero_mul, zero_add] at h11
  have ha0 : X 0 0 = 0 := mul_self_eq_zero.mp h00
  have hd0 : X 1 1 = 0 := mul_self_eq_zero.mp h11
  apply htr_ne
  rw [ha0, hd0, add_zero]

/-- Example `ex:counterexample3` (Hermitian coefficients): for the scalar equation
$x'' + 2 x' + x = f$, both $1 \times 1$ coefficients $B = 2$ and $C = 1$ are Hermitian. -/
theorem counterexample3_isHermitian :
    (2 : Matrix (Fin 1) (Fin 1) ℂ).IsHermitian ∧ (1 : Matrix (Fin 1) (Fin 1) ℂ).IsHermitian := by
  have h2 : (2 : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.diagonal (fun _ ↦ 2) := rfl
  rw [h2]
  refine ⟨?_, Matrix.isHermitian_one⟩
  ext i j
  fin_cases i
  fin_cases j
  simp

/-- Example `ex:counterexample3` (unique right solvent): for $B = 2$ and $C = 1$ of size
$1 \times 1$, the unique right solvent is $X = -1$. Note: `arXiv:2405.07210v1` line 801 prints
$X = 1$ by a sign typo. -/
theorem counterexample3_isRightSolvent_iff (X : Matrix (Fin 1) (Fin 1) ℂ) :
    IsRightSolvent (2 : Matrix (Fin 1) (Fin 1) ℂ) 1 X ↔
      X = (-1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  rw [isRightSolvent_def]
  have h2 : (2 : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.diagonal (fun _ ↦ 2) := rfl
  rw [h2]
  constructor
  · intro hX
    have h00 := congrFun (congrFun hX 0) 0
    simp only [sq, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq, Matrix.zero_apply] at h00
    have hsq : (X 0 0 + 1) * (X 0 0 + 1) = 0 := by linear_combination h00
    have hx : X 0 0 = -1 := by linear_combination mul_self_eq_zero.mp hsq
    ext i j
    fin_cases i
    fin_cases j
    simpa using hx
  · rintro rfl
    ext i j
    fin_cases i
    fin_cases j
    simp [sq]
    norm_num

/-- Example `ex:counterexample3` (erratum witness): $X = 1$ is not a right solvent of
$X^2 + 2 X + 1 = 0$. -/
theorem counterexample3_not_isRightSolvent_one :
    ¬IsRightSolvent (2 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 := by
  rw [counterexample3_isRightSolvent_iff]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00
  norm_num at h00

/-- Example `ex:counterexample3` (no complete pair): the Hermitian $1 \times 1$ pencil
$L(\lambda) = \lambda^2 + 2 \lambda + 1$ admits no complete pair of right solvents. -/
theorem counterexample3_not_exists_isCompletePair :
    ¬∃ X Z : Matrix (Fin 1) (Fin 1) ℂ, IsCompletePair 2 1 X Z := by
  rintro ⟨X, Z, hX, hZ, hu⟩
  rw [counterexample3_isRightSolvent_iff] at hX hZ
  rw [hX, hZ, sub_self] at hu
  exact not_isUnit_zero hu

/-- Total number of splittings of $2n$ simple Jordan chains into two parts of size $n$ is
$\binom{2n}{n}$. -/
theorem card_splitting_subsets (n : ℕ) :
    (Finset.powersetCard n (Finset.univ : Finset (Fin (2 * n)))).card = Nat.choose (2 * n) n := by
  rw [Finset.card_powersetCard, Finset.card_fin]

private lemma card_unordered_splitting_pairs_mul {n : ℕ} (hn : 0 < n) :
    ((Finset.powersetCard n (Finset.univ : Finset (Fin (2 * n)))).image
      (fun s ↦ ({s, Finset.univ \ s} : Finset (Finset (Fin (2 * n)))))).card * 2 =
      (Finset.powersetCard n (Finset.univ : Finset (Fin (2 * n)))).card := by
  let S := Finset.powersetCard n (Finset.univ : Finset (Fin (2 * n)))
  let pair : Finset (Fin (2 * n)) → Finset (Finset (Fin (2 * n))) :=
    fun s ↦ {s, Finset.univ \ s}
  let U := S.image pair
  have hcomp_mem : ∀ s ∈ S, Finset.univ \ s ∈ S := by
    intro s hs
    rw [Finset.mem_powersetCard] at hs ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ s), Finset.card_univ,
      Fintype.card_fin, hs.2]
    omega
  have hcomp_ne : ∀ s ∈ S, s ≠ Finset.univ \ s := by
    intro s hs heq
    rw [Finset.mem_powersetCard] at hs
    have hdisj : Disjoint s (Finset.univ \ s) := disjoint_sdiff_self_right
    rw [← heq, disjoint_self] at hdisj
    rw [hdisj] at hs
    simp at hs
    omega
  have hcard_pair : ∀ p ∈ U, p.card = 2 := by
    rintro p hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.card_pair (hcomp_ne s hs)
  have hbiUnion : U.biUnion id = S := by
    ext s
    simp only [U, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨p, ⟨t, ht, rfl⟩, hsp⟩
      simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hsp
      rcases hsp with rfl | rfl
      · exact ht
      · exact hcomp_mem t ht
    · intro hs
      exact ⟨pair s, ⟨s, hs, rfl⟩, Finset.mem_insert_self s _⟩
  have hdisj_U : (U : Set (Finset (Finset (Fin (2 * n))))).PairwiseDisjoint id := by
    rintro p₁ hp₁ p₂ hp₂ hne
    obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hp₂
    refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
    apply hne
    change t ∈ pair s₁ at ht₁
    change t ∈ pair s₂ at ht₂
    rw [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with h | h
    · rw [h]
    · rw [h]
      simp only [pair]
      rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ s₂), Finset.pair_comm]
    · rw [← h]
      simp only [pair]
      rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ s₁), Finset.pair_comm]
    · have hs12 : s₁ = s₂ := by
        calc
          s₁ = Finset.univ \ (Finset.univ \ s₁) :=
            (Finset.sdiff_sdiff_eq_self (Finset.subset_univ s₁)).symm
          _ = Finset.univ \ (Finset.univ \ s₂) := by rw [h]
          _ = s₂ := Finset.sdiff_sdiff_eq_self (Finset.subset_univ s₂)
      rw [hs12]
  calc
    U.card * 2 = ∑ _p ∈ U, 2 := by simp
    _ = ∑ p ∈ U, p.card := (Finset.sum_congr rfl hcard_pair).symm
    _ = (U.biUnion id).card := (Finset.card_biUnion hdisj_U).symm
    _ = S.card := by rw [hbiUnion]

/-- For $n > 0$, $\binom{2n}{n}$ is even via the fixed-point-free complement involution
$s \mapsto \mathrm{univ} \setminus s$ on $n$-element subsets of $\mathrm{Fin}(2n)$. -/
theorem even_choose_two_mul {n : ℕ} (hn : 0 < n) : 2 ∣ Nat.choose (2 * n) n := by
  rw [← card_splitting_subsets n, ← card_unordered_splitting_pairs_mul hn, mul_comm]
  exact dvd_mul_right 2 _

/-- For $n > 0$, the number of unordered complementary pairs $\{s, \mathrm{univ} \setminus s\}$
of $n$-element subsets of $\mathrm{Fin}(2n)$ equals $\binom{2n}{n} / 2$. -/
theorem card_unordered_splitting_pairs {n : ℕ} (hn : 0 < n) :
    ((Finset.powersetCard n (Finset.univ : Finset (Fin (2 * n)))).image
      (fun s ↦ ({s, Finset.univ \ s} : Finset (Finset (Fin (2 * n)))))).card =
      Nat.choose (2 * n) n / 2 := by
  rw [← card_splitting_subsets n]
  exact Nat.eq_div_of_mul_eq_left two_ne_zero (card_unordered_splitting_pairs_mul hn)

/-- Remark `r:double jordan block` (chain generation from quotient representatives): for
$N = A - \lambda_0 \mathbf{1}$ and $r > 0$, any element $v \in \ker(N^r)$ whose class in
$\ker(N^r) / \ker(N^{r-1})$ is nonzero generates a Jordan chain
$j \mapsto N^{r - 1 - j} v$ of length $r$ for $A$ corresponding to $\lambda_0$. -/
theorem isMatrixJordanChain_of_quotient_ne_zero
    {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (lam₀ : ℂ) {r : ℕ} (hr : 0 < r)
    (v : LinearMap.ker ((A.mulVecLin - lam₀ • LinearMap.id) ^ r))
    (hv : Submodule.Quotient.mk
      (p := (LinearMap.ker ((A.mulVecLin - lam₀ • LinearMap.id) ^ (r - 1))).comap
        (LinearMap.ker ((A.mulVecLin - lam₀ • LinearMap.id) ^ r)).subtype) v ≠ 0) :
    IsMatrixJordanChain A lam₀
      (fun j : Fin (r - 1 + 1) ↦
        (((A.mulVecLin - lam₀ • LinearMap.id : Module.End ℂ (Fin m → ℂ)) ^
          (r - 1 - (j : ℕ))) (v : Fin m → ℂ))) := by
  let N : Module.End ℂ (Fin m → ℂ) := A.mulVecLin - lam₀ • LinearMap.id
  have hkr : (N ^ r) (v : Fin m → ℂ) = 0 := LinearMap.mem_ker.mp v.2
  rw [isMatrixJordanChain_def]
  refine ⟨fun h0 ↦ hv ?_, ?_, ?_⟩
  · rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.mem_ker]
    simpa [N] using h0
  · have hN0 : N ((N ^ (r - 1 - 0)) (v : Fin m → ℂ)) = 0 := by
      rw [Nat.sub_zero, ← _root_.mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hr]
      exact hkr
    simp only [N, LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero] at hN0
    exact hN0
  · intro i hi
    have hNi : N ((N ^ (r - 1 - (i + 1))) (v : Fin m → ℂ)) =
        (N ^ (r - 1 - i)) (v : Fin m → ℂ) := by
      rw [← _root_.mul_apply_eq_comp, ← pow_succ']
      congr 2
      omega
    simp only [N, LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_iff_eq_add] at hNi
    exact hNi.trans (add_comm _ _)

/-- Remark `r:double jordan block`: for $N = A - \lambda_0 \mathbf{1}$ and $r > 0$, elements
$v_1, \dots, v_s \in \ker(N^r)$ are linearly independent modulo $\ker(N^{r-1})$ if and only if
the $sr$ vectors $N^{r - 1 - j} v_a$ ($0 \le a < s$, $0 \le j < r$) are linearly independent in
$\mathbb{C}^m$ (and when nonzero in the quotient, each $v_a$ generates a Jordan chain of length
$r$). -/
theorem quotient_linearIndependent_iff_jordanChains
    {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (lam₀ : ℂ) {r : ℕ} (hr : 0 < r)
    {s : ℕ} (v : Fin s → LinearMap.ker ((A.mulVecLin - lam₀ • LinearMap.id) ^ r)) :
    ((∀ a, Submodule.Quotient.mk
        (p := (LinearMap.ker ((A.mulVecLin - lam₀ • LinearMap.id) ^ (r - 1))).comap
          (LinearMap.ker ((A.mulVecLin - lam₀ • LinearMap.id) ^ r)).subtype)
        (v a) ≠ 0) →
      ∀ a, IsMatrixJordanChain A lam₀
        (fun j : Fin (r - 1 + 1) ↦
          (((A.mulVecLin - lam₀ • LinearMap.id : Module.End ℂ (Fin m → ℂ)) ^
            (r - 1 - (j : ℕ))) (v a : Fin m → ℂ)))) ∧
    (LinearIndependent ℂ (fun a ↦
        Submodule.Quotient.mk
          (p := (LinearMap.ker ((A.mulVecLin - lam₀ • LinearMap.id) ^ (r - 1))).comap
            (LinearMap.ker ((A.mulVecLin - lam₀ • LinearMap.id) ^ r)).subtype)
          (v a)) ↔
      LinearIndependent ℂ (fun p : Fin s × Fin r ↦
        (((A.mulVecLin - lam₀ • LinearMap.id : Module.End ℂ (Fin m → ℂ)) ^
          (r - 1 - (p.2 : ℕ))) (v p.1 : Fin m → ℂ)))) := by
  refine ⟨fun hv a ↦ isMatrixJordanChain_of_quotient_ne_zero A lam₀ hr (v a) (hv a), ?_⟩
  let N : Module.End ℂ (Fin m → ℂ) := A.mulVecLin - lam₀ • LinearMap.id
  let K_r := LinearMap.ker (N ^ r)
  let K_prev := LinearMap.ker (N ^ (r - 1))
  let P_sub : Submodule ℂ K_r := K_prev.comap K_r.subtype
  let w : Fin s × Fin r → (Fin m → ℂ) := fun p ↦ (N ^ (r - 1 - (p.2 : ℕ))) (v p.1 : Fin m → ℂ)
  have hkr : ∀ a : Fin s, (N ^ r) (v a : Fin m → ℂ) = 0 := fun a ↦
    LinearMap.mem_ker.mp (v a).2
  constructor
  · intro hq
    rw [Fintype.linearIndependent_iff] at hq ⊢
    intro d hd
    have hdown : ∀ (k : ℕ) (j : Fin r), r - 1 - (j : ℕ) = k → ∀ a : Fin s, d (a, j) = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        rintro j rfl a
        have hNj : (N ^ (j : ℕ)) (∑ a' : Fin s, ∑ j' : Fin r, d (a', j') • w (a', j')) = 0 := by
          have hd' : (∑ a' : Fin s, ∑ j' : Fin r, d (a', j') • w (a', j')) = 0 := by
            simpa [Fintype.sum_prod_type] using hd
          rw [hd', map_zero]
        simp_rw [map_sum] at hNj
        have hterm : ∀ (a' : Fin s) (j' : Fin r),
            (N ^ (j : ℕ)) (d (a', j') • w (a', j')) =
              if j' = j then d (a', j) • (N ^ (r - 1)) (v a' : Fin m → ℂ) else 0 := by
          intro a' j'
          rw [map_smul]
          split_ifs with hj'
          · rcases hj' with rfl
            simp only [w, ← _root_.mul_apply_eq_comp, ← pow_add]
            have hexp : (j' : ℕ) + (r - 1 - (j' : ℕ)) = r - 1 := by
              rw [← Nat.pred_eq_sub_one]
              exact Nat.add_sub_of_le (Nat.le_pred_of_lt j'.isLt)
            rw [hexp]
          · obtain ⟨jv, hjv⟩ := j
            obtain ⟨j'v, hj'v⟩ := j'
            have hne_val : j'v ≠ jv := fun h ↦ hj' (Fin.ext h)
            rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
            · have hge : r ≤ jv + (r - 1 - j'v) := by omega
              have hzero : (N ^ jv) (w (a', ⟨j'v, hj'v⟩)) = 0 := by
                simp only [w, ← _root_.mul_apply_eq_comp, ← pow_add]
                exact Module.End.pow_map_zero_of_le hge (hkr a')
              rw [hzero, smul_zero]
            · have hk' : r - 1 - j'v < r - 1 - jv := by omega
              rw [ih _ hk' ⟨j'v, hj'v⟩ rfl a', zero_smul]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, reduceIte, ← map_smul, ← map_sum]
          at hNj
        have hmk : (Submodule.mkQ P_sub) (∑ a' : Fin s, d (a', j) • v a') = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
            Submodule.coe_subtype, LinearMap.mem_ker]
          simpa [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hNj
        rw [map_sum] at hmk
        simp_rw [map_smul, Submodule.mkQ_apply] at hmk
        exact hq (fun a' ↦ d (a', j)) hmk a
    rintro ⟨a, j⟩
    exact hdown (r - 1 - (j : ℕ)) j rfl a
  · intro hw
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have hmk : (Submodule.mkQ P_sub) (∑ a' : Fin s, c a' • v a') = 0 := by
      rw [map_sum]
      simp_rw [map_smul, Submodule.mkQ_apply]
      exact hc
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, LinearMap.mem_ker] at hmk
    have hsum_w : ∑ a' : Fin s, c a' • w (a', ⟨0, hr⟩) = 0 := by
      have hpow0 : (N ^ (r - 1)) (∑ a' : Fin s, c a' • (v a' : Fin m → ℂ)) = 0 := by
        simpa [N, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hmk
      rw [map_sum] at hpow0
      simp_rw [map_smul] at hpow0
      simpa [w] using hpow0
    have hw0 : LinearIndependent ℂ (fun a' : Fin s ↦ w (a', ⟨0, hr⟩)) :=
      hw.comp (fun a' ↦ (a', ⟨0, hr⟩)) (fun a₁ a₂ h ↦ (Prod.mk.inj h).1)
    exact (Fintype.linearIndependent_iff.mp hw0) c hsum_w a

end CounterexamplesAndEnumeration

section ConditionNumberAndSymmetries

variable {n : ℕ}

/-- The condition number $\varkappa(A) = \lVert A \rVert \cdot \lVert A^{-1} \rVert$ of a square
matrix $A \in \mathbb{C}^{n \times n}$ with respect to the Euclidean operator norm. -/
noncomputable def matrixCondNumber (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ‖A‖ * ‖A⁻¹‖

/-- Unfolding lemma for `matrixCondNumber`. -/
theorem matrixCondNumber_def (A : Matrix (Fin n) (Fin n) ℂ) :
    matrixCondNumber A = ‖A‖ * ‖A⁻¹‖ := rfl

/-- Nonnegativity of `matrixCondNumber`. -/
theorem matrixCondNumber_nonneg (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ matrixCondNumber A :=
  mul_nonneg (norm_nonneg A) (norm_nonneg A⁻¹)

/-- For $n > 0$ and an invertible matrix $A \in \mathbb{C}^{n \times n}$,
$\varkappa(A) \ge 1$. -/
theorem one_le_matrixCondNumber [NeZero n] {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    1 ≤ matrixCondNumber A := by
  have hudet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  calc
    (1 : ℝ) = ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := norm_one.symm
    _ = ‖A * A⁻¹‖ := by rw [Matrix.mul_nonsing_inv A hudet]
    _ ≤ ‖A‖ * ‖A⁻¹‖ := norm_mul_le A A⁻¹

/-- The maximum condition number
$\varkappa_{\max} = \max\{\varkappa(X_1), \varkappa(Z_1), \varkappa(X), \varkappa(Z),
\varkappa(X - Z)\}$ associated with a splitting $(X_1, Z_1)$ and a complete pair $(X, Z)$. -/
noncomputable def pairMaxCondNumber (X₁ Z₁ X Z : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  max (matrixCondNumber X₁)
    (max (matrixCondNumber Z₁)
      (max (matrixCondNumber X)
        (max (matrixCondNumber Z) (matrixCondNumber (X - Z)))))

/-- Unfolding lemma for `pairMaxCondNumber`. -/
theorem pairMaxCondNumber_def (X₁ Z₁ X Z : Matrix (Fin n) (Fin n) ℂ) :
    pairMaxCondNumber X₁ Z₁ X Z =
      max (‖X₁‖ * ‖X₁⁻¹‖)
        (max (‖Z₁‖ * ‖Z₁⁻¹‖)
          (max (‖X‖ * ‖X⁻¹‖)
            (max (‖Z‖ * ‖Z⁻¹‖) (‖X - Z‖ * ‖(X - Z)⁻¹‖)))) := rfl

/-- Nonnegativity of `pairMaxCondNumber`. -/
theorem pairMaxCondNumber_nonneg (X₁ Z₁ X Z : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ pairMaxCondNumber X₁ Z₁ X Z :=
  le_trans (matrixCondNumber_nonneg X₁) (le_max_left _ _)

/-- Component bound $\varkappa(X_1) \le \varkappa_{\max}$. -/
theorem matrixCondNumber_fst_le_pairMaxCondNumber (X₁ Z₁ X Z : Matrix (Fin n) (Fin n) ℂ) :
    matrixCondNumber X₁ ≤ pairMaxCondNumber X₁ Z₁ X Z :=
  le_max_left _ _

/-- Component bound $\varkappa(Z_1) \le \varkappa_{\max}$. -/
theorem matrixCondNumber_snd_le_pairMaxCondNumber (X₁ Z₁ X Z : Matrix (Fin n) (Fin n) ℂ) :
    matrixCondNumber Z₁ ≤ pairMaxCondNumber X₁ Z₁ X Z :=
  le_trans (le_max_left _ _) (le_max_right _ _)

/-- Component bound $\varkappa(X) \le \varkappa_{\max}$. -/
theorem matrixCondNumber_third_le_pairMaxCondNumber (X₁ Z₁ X Z : Matrix (Fin n) (Fin n) ℂ) :
    matrixCondNumber X ≤ pairMaxCondNumber X₁ Z₁ X Z :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Component bound $\varkappa(Z) \le \varkappa_{\max}$. -/
theorem matrixCondNumber_fourth_le_pairMaxCondNumber (X₁ Z₁ X Z : Matrix (Fin n) (Fin n) ℂ) :
    matrixCondNumber Z ≤ pairMaxCondNumber X₁ Z₁ X Z :=
  le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- Component bound $\varkappa(X - Z) \le \varkappa_{\max}$. -/
theorem matrixCondNumber_sub_le_pairMaxCondNumber (X₁ Z₁ X Z : Matrix (Fin n) (Fin n) ℂ) :
    matrixCondNumber (X - Z) ≤ pairMaxCondNumber X₁ Z₁ X Z :=
  le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- Entrywise complex conjugation $\overline{A}$ of a complex matrix
$A \in \mathbb{C}^{m \times k}$. -/
def conjMatrix {m k : Type*} (A : Matrix m k ℂ) : Matrix m k ℂ :=
  A.map star

/-- Unfolding lemma for `conjMatrix`. -/
theorem conjMatrix_def {m k : Type*} (A : Matrix m k ℂ) :
    conjMatrix A = A.map star := rfl

@[simp, grind =]
theorem conjMatrix_apply {m k : Type*} (A : Matrix m k ℂ) (i : m) (j : k) :
    conjMatrix A i j = star (A i j) := rfl

/-- Entrywise complex conjugation $\overline{v}$ of a complex vector $v \in \mathbb{C}^m$. -/
def conjVec {m : Type*} (v : m → ℂ) : m → ℂ :=
  fun i ↦ star (v i)

/-- Unfolding lemma for `conjVec`. -/
theorem conjVec_def {m : Type*} (v : m → ℂ) :
    conjVec v = fun i ↦ star (v i) := rfl

@[simp, grind =]
theorem conjVec_apply {m : Type*} (v : m → ℂ) (i : m) :
    conjVec v i = star (v i) := rfl

@[simp]
theorem conjMatrix_conjMatrix {m k : Type*} (A : Matrix m k ℂ) :
    conjMatrix (conjMatrix A) = A := by
  ext i j
  simp

@[simp]
theorem conjVec_conjVec {m : Type*} (v : m → ℂ) :
    conjVec (conjVec v) = v := by
  ext i
  simp

@[simp]
theorem conjMatrix_zero {m k : Type*} :
    conjMatrix (0 : Matrix m k ℂ) = 0 := by
  ext i j
  simp

@[simp]
theorem conjMatrix_one {m : Type*} [DecidableEq m] :
    conjMatrix (1 : Matrix m m ℂ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[simp]
theorem conjMatrix_neg {m k : Type*} (A : Matrix m k ℂ) :
    conjMatrix (-A) = -conjMatrix A := by
  ext i j
  simp

@[simp]
theorem conjMatrix_add {m k : Type*} (A B : Matrix m k ℂ) :
    conjMatrix (A + B) = conjMatrix A + conjMatrix B := by
  ext i j
  simp

@[simp]
theorem conjMatrix_sub {m k : Type*} (A B : Matrix m k ℂ) :
    conjMatrix (A - B) = conjMatrix A - conjMatrix B := by
  ext i j
  simp

@[simp]
theorem conjMatrix_smul {m k : Type*} (c : ℂ) (A : Matrix m k ℂ) :
    conjMatrix (c • A) = star c • conjMatrix A := by
  ext i j
  simp

@[simp]
theorem conjMatrix_mul {m k l : Type*} [Fintype k]
    (A : Matrix m k ℂ) (B : Matrix k l ℂ) :
    conjMatrix (A * B) = conjMatrix A * conjMatrix B := by
  ext i j
  simp [Matrix.mul_apply]

@[simp]
theorem conjMatrix_pow {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (k : ℕ) :
    conjMatrix (A ^ k) = conjMatrix A ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, conjMatrix_mul, ih, pow_succ]

theorem conjMatrix_transpose {m k : Type*} (A : Matrix m k ℂ) :
    conjMatrix Aᵀ = (conjMatrix A)ᵀ := rfl

theorem conjMatrix_conjTranspose {m k : Type*} (A : Matrix m k ℂ) :
    conjMatrix Aᴴ = Aᵀ := by
  ext i j
  simp

@[simp]
theorem conjMatrix_fromBlocks {m₁ m₂ k₁ k₂ : Type*}
    (A₁₁ : Matrix m₁ k₁ ℂ) (A₁₂ : Matrix m₁ k₂ ℂ)
    (A₂₁ : Matrix m₂ k₁ ℂ) (A₂₂ : Matrix m₂ k₂ ℂ) :
    conjMatrix (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) =
      Matrix.fromBlocks (conjMatrix A₁₁) (conjMatrix A₁₂) (conjMatrix A₂₁) (conjMatrix A₂₂) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp

@[simp]
theorem conjVec_zero {m : Type*} : conjVec (0 : m → ℂ) = 0 := by
  ext i
  simp

@[simp]
theorem conjVec_add {m : Type*} (u v : m → ℂ) :
    conjVec (u + v) = conjVec u + conjVec v := by
  ext i
  simp

@[simp]
theorem conjVec_sub {m : Type*} (u v : m → ℂ) :
    conjVec (u - v) = conjVec u - conjVec v := by
  ext i
  simp

@[simp]
theorem conjVec_smul {m : Type*} (c : ℂ) (v : m → ℂ) :
    conjVec (c • v) = star c • conjVec v := by
  ext i
  simp

theorem conjVec_mulVec {m k : Type*} [Fintype k] (A : Matrix m k ℂ) (v : k → ℂ) :
    conjVec (Matrix.mulVec A v) = Matrix.mulVec (conjMatrix A) (conjVec v) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

@[simp]
theorem conjVec_sum_elim {m₁ m₂ : Type*} (u : m₁ → ℂ) (v : m₂ → ℂ) :
    conjVec (Sum.elim u v) = Sum.elim (conjVec u) (conjVec v) := by
  ext i
  rcases i with i | i <;> simp

private lemma isUnit_conjMatrix_iff {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) : IsUnit (conjMatrix A) ↔ IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
  have hdet : (conjMatrix A).det = star A.det :=
    (RingHom.map_det (starRingEnd ℂ) A).symm
  rw [hdet, isUnit_star]

/-- Example `ex:2`: if $B$ and $C$ are real matrices ($\overline{B} = B$ and $\overline{C} = C$),
then the companion matrix $\mathcal{C}_1$ is real ($\overline{\mathcal{C}_1} = \mathcal{C}_1$). -/
theorem conjMatrix_companionMatrix {B C : Matrix (Fin n) (Fin n) ℂ}
    (hB : conjMatrix B = B) (hC : conjMatrix C = C) :
    conjMatrix (companionMatrix B C) = companionMatrix B C := by
  rw [companionMatrix_def, conjMatrix_fromBlocks, conjMatrix_zero, conjMatrix_one,
    conjMatrix_neg, conjMatrix_neg, hB, hC]

/-- If $\overline{B} = B$ and $\overline{C} = C$, then
$L(\overline{\lambda}) = \overline{L(\lambda)}$ for every $\lambda \in \mathbb{C}$. -/
theorem quadPencil_star_eq_conjMatrix {B C : Matrix (Fin n) (Fin n) ℂ}
    (hB : conjMatrix B = B) (hC : conjMatrix C = C) (lam : ℂ) :
    quadPencil B C (star lam) = conjMatrix (quadPencil B C lam) := by
  rw [quadPencil_def, quadPencil_def, conjMatrix_add, conjMatrix_add, conjMatrix_smul,
    conjMatrix_smul, conjMatrix_one, hB, hC, star_pow]

/-- Example `ex:2`: if $\overline{B} = B$ and $\overline{C} = C$, then the spectrum $\sigma(B, C)$
is symmetric with respect to the real axis ($\lambda \in \sigma(B, C) \iff
\overline{\lambda} \in \sigma(B, C)$). -/
theorem mem_pencilSpectrum_star_iff {B C : Matrix (Fin n) (Fin n) ℂ}
    (hB : conjMatrix B = B) (hC : conjMatrix C = C) (lam : ℂ) :
    lam ∈ pencilSpectrum B C ↔ star lam ∈ pencilSpectrum B C := by
  simp only [mem_pencilSpectrum_iff, quadPencil_star_eq_conjMatrix hB hC lam,
    isUnit_conjMatrix_iff]

/-- Example `ex:2`: if $\overline{B} = B$ and $\overline{C} = C$, then the entrywise complex
conjugate $\overline{X}$ of any right solvent $X$ is again a right solvent. -/
theorem isRightSolvent_conjMatrix {B C X : Matrix (Fin n) (Fin n) ℂ}
    (hB : conjMatrix B = B) (hC : conjMatrix C = C) (hX : IsRightSolvent B C X) :
    IsRightSolvent B C (conjMatrix X) := by
  rw [isRightSolvent_def] at hX ⊢
  calc
    conjMatrix X ^ 2 + B * conjMatrix X + C
        = conjMatrix (X ^ 2 + B * X + C) := by
          rw [conjMatrix_add, conjMatrix_add, conjMatrix_pow, conjMatrix_mul, hB, hC]
    _ = conjMatrix 0 := by rw [hX]
    _ = 0 := conjMatrix_zero

/-- Example `ex:2` (reality of solvents): if the column span of
$\begin{pmatrix} \mathbf{1} \\ X \end{pmatrix}$ is closed under entrywise complex conjugation,
then $X$ is a real matrix ($\overline{X} = X$). -/
theorem real_solvent_of_conj_invariant (X : Matrix (Fin n) (Fin n) ℂ)
    (hinv : ∀ v ∈ colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X),
      conjVec v ∈ colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X)) :
    conjMatrix X = X := by
  have hmul : ∀ w : Fin n → ℂ, Matrix.mulVec (conjMatrix X) w = Matrix.mulVec X w := by
    intro w
    let u := conjVec w
    have hu : Matrix.mulVec (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X) u ∈
        colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X) :=
      (mem_colSpan_iff _ _).mpr ⟨u, rfl⟩
    have hconj := hinv _ hu
    rw [mulVec_fromRows_one, conjVec_sum_elim, conjVec_mulVec,
      sum_elim_mem_colSpan_fromRows_one_iff] at hconj
    simpa [u] using hconj.symm
  ext i j
  have hij := congrFun (hmul (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using hij

/-- Example `ex:2` (reality of solvents from conjugation-closed spanning sets): if a set $S$ of
vectors is closed under entrywise complex conjugation and spans the column space of
$\begin{pmatrix} \mathbf{1} \\ X \end{pmatrix}$, then $X$ has real entries ($\overline{X} = X$). -/
theorem real_solvent_of_span_conjVec_closed (X : Matrix (Fin n) (Fin n) ℂ)
    (S : Set (Fin n ⊕ Fin n → ℂ)) (hS : ∀ v ∈ S, conjVec v ∈ S)
    (hspan : Submodule.span ℂ S = colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X)) :
    conjMatrix X = X := by
  refine real_solvent_of_conj_invariant X fun v hv ↦ ?_
  rw [← hspan] at hv ⊢
  refine Submodule.span_induction (p := fun w _ ↦ conjVec w ∈ Submodule.span ℂ S)
    (fun w hw ↦ Submodule.subset_span (hS w hw)) ?_ ?_ ?_ hv
  · rw [conjVec_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [conjVec_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [conjVec_smul]
    exact Submodule.smul_mem _ (star c) hx

/-- Example `ex:2` (reality of complete pairs): if both invariant subspaces associated with a
complete pair $(X, Z)$ are closed under entrywise complex conjugation, then both $X$ and $Z$ are
real matrices. -/
theorem real_completePair_of_conj_invariant (X Z : Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ v ∈ colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X),
      conjVec v ∈ colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X))
    (hZ : ∀ v ∈ colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) Z),
      conjVec v ∈ colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) Z)) :
    conjMatrix X = X ∧ conjMatrix Z = Z :=
  ⟨real_solvent_of_conj_invariant X hX, real_solvent_of_conj_invariant Z hZ⟩

/-- Example `ex:2` (reality of complete pairs from conjugation-closed spanning sets): if two sets
$S_1, S_2$ are closed under entrywise complex conjugation and span the column spaces of
$\begin{pmatrix} \mathbf{1} \\ X \end{pmatrix}$ and $\begin{pmatrix} \mathbf{1} \\ Z \end{pmatrix}$
respectively, then both $X$ and $Z$ have real entries. -/
theorem real_completePair_of_span_conjVec_closed (X Z : Matrix (Fin n) (Fin n) ℂ)
    (S₁ S₂ : Set (Fin n ⊕ Fin n → ℂ))
    (hS₁ : ∀ v ∈ S₁, conjVec v ∈ S₁) (hS₂ : ∀ v ∈ S₂, conjVec v ∈ S₂)
    (hspan₁ : Submodule.span ℂ S₁ = colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X))
    (hspan₂ : Submodule.span ℂ S₂ = colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) Z)) :
    conjMatrix X = X ∧ conjMatrix Z = Z :=
  ⟨real_solvent_of_span_conjVec_closed X S₁ hS₁ hspan₁,
    real_solvent_of_span_conjVec_closed Z S₂ hS₂ hspan₂⟩

/-- Example `ex:3` (gyroscopic pencil transpose symmetry): if $B$ and $C$ are real with $B$
skew-Hermitian ($B^{\mathsf{H}} = -B$) and $C$ Hermitian ($C^{\mathsf{H}} = C$), then
$L(-\lambda) = L(\lambda)^{\mathsf{T}}$ for all $\lambda \in \mathbb{C}$. -/
theorem quadPencil_neg_eq_transpose {B C : Matrix (Fin n) (Fin n) ℂ}
    (hB_real : conjMatrix B = B) (hC_real : conjMatrix C = C)
    (hB_skew : B.conjTranspose = -B) (hC_herm : C.conjTranspose = C) (lam : ℂ) :
    quadPencil B C (-lam) = (quadPencil B C lam).transpose := by
  have hBt : Bᵀ = -B := by
    rw [← conjMatrix_conjTranspose, hB_skew, conjMatrix_neg, hB_real]
  have hCt : Cᵀ = C := by
    rw [← conjMatrix_conjTranspose, hC_herm, hC_real]
  rw [quadPencil_def, quadPencil_def, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one, hBt, hCt]
  simp [neg_smul, smul_neg]

/-- Example `ex:3` (origin symmetry of gyroscopic pencil spectrum): if $B$ and $C$ are real
with $B^{\mathsf{H}} = -B$ and $C^{\mathsf{H}} = C$, then $\lambda \in \sigma(B, C) \iff
-\lambda \in \sigma(B, C)$. -/
theorem mem_pencilSpectrum_neg_iff {B C : Matrix (Fin n) (Fin n) ℂ}
    (hB_real : conjMatrix B = B) (hC_real : conjMatrix C = C)
    (hB_skew : B.conjTranspose = -B) (hC_herm : C.conjTranspose = C) (lam : ℂ) :
    lam ∈ pencilSpectrum B C ↔ -lam ∈ pencilSpectrum B C := by
  simp only [mem_pencilSpectrum_iff,
    quadPencil_neg_eq_transpose hB_real hC_real hB_skew hC_herm lam,
    Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]

/-- Example `ex:3` (imaginary-axis symmetry of gyroscopic pencil spectrum): if $B$ and $C$ are
real with $B^{\mathsf{H}} = -B$ and $C^{\mathsf{H}} = C$, then $\lambda \in \sigma(B, C) \iff
-\overline{\lambda} \in \sigma(B, C)$. -/
theorem mem_pencilSpectrum_neg_star_iff {B C : Matrix (Fin n) (Fin n) ℂ}
    (hB_real : conjMatrix B = B) (hC_real : conjMatrix C = C)
    (hB_skew : B.conjTranspose = -B) (hC_herm : C.conjTranspose = C) (lam : ℂ) :
    lam ∈ pencilSpectrum B C ↔ -star lam ∈ pencilSpectrum B C :=
  (mem_pencilSpectrum_star_iff hB_real hC_real lam).trans
    (mem_pencilSpectrum_neg_iff hB_real hC_real hB_skew hC_herm (star lam))

/-- Example `ex:3` (four-fold spectral symmetry of gyroscopic pencils): if $B$ and $C$ are real
with $B^{\mathsf{H}} = -B$ and $C^{\mathsf{H}} = C$, then $\sigma(B, C)$ is invariant under
$\lambda \mapsto \overline{\lambda}$, $\lambda \mapsto -\lambda$, and
$\lambda \mapsto -\overline{\lambda}$. -/
theorem pencilSpectrum_gyroscopic_symm {B C : Matrix (Fin n) (Fin n) ℂ}
    (hB_real : conjMatrix B = B) (hC_real : conjMatrix C = C)
    (hB_skew : B.conjTranspose = -B) (hC_herm : C.conjTranspose = C) (lam : ℂ) :
    (lam ∈ pencilSpectrum B C ↔ star lam ∈ pencilSpectrum B C) ∧
      (lam ∈ pencilSpectrum B C ↔ -lam ∈ pencilSpectrum B C) ∧
      (lam ∈ pencilSpectrum B C ↔ -star lam ∈ pencilSpectrum B C) :=
  ⟨mem_pencilSpectrum_star_iff hB_real hC_real lam,
    mem_pencilSpectrum_neg_iff hB_real hC_real hB_skew hC_herm lam,
    mem_pencilSpectrum_neg_star_iff hB_real hC_real hB_skew hC_herm lam⟩

/-- Example `ex:3` (four-fold spectral symmetry of the companion matrix of a gyroscopic system):
if $B$ and $C$ are real with $B^{\mathsf{H}} = -B$ and $C^{\mathsf{H}} = C$, then
$\sigma(\mathcal{C}_1)$ is invariant under $\lambda \mapsto \overline{\lambda}$,
$\lambda \mapsto -\lambda$, and $\lambda \mapsto -\overline{\lambda}$. -/
theorem spectrum_companionMatrix_gyroscopic_symm {B C : Matrix (Fin n) (Fin n) ℂ}
    (hB_real : conjMatrix B = B) (hC_real : conjMatrix C = C)
    (hB_skew : B.conjTranspose = -B) (hC_herm : C.conjTranspose = C) (lam : ℂ) :
    (lam ∈ spectrum ℂ (companionMatrix B C) ↔ star lam ∈ spectrum ℂ (companionMatrix B C)) ∧
      (lam ∈ spectrum ℂ (companionMatrix B C) ↔ -lam ∈ spectrum ℂ (companionMatrix B C)) ∧
      (lam ∈ spectrum ℂ (companionMatrix B C) ↔
        -star lam ∈ spectrum ℂ (companionMatrix B C)) := by
  rw [spectrum_companionMatrix]
  exact pencilSpectrum_gyroscopic_symm hB_real hC_real hB_skew hC_herm lam

end ConditionNumberAndSymmetries

end Papers.arxiv_2405_07210
