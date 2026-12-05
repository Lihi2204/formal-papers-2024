module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, "Erasure codes and Tur\'an
   hypercube problems", arXiv:2403.16319, https://arxiv.org/abs/2403.16319. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2403_16319.Basic
public import Papers.arxiv_2403_16319.MatrixRankAndBasis.BasisProbability

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Maximum Nonsingular Submatrices `B(k, d)`

This module formalizes Lemma 2.5 of Noga Alon, *Erasure codes and Turán hypercube problems*
(`arXiv:2403.16319`), establishing structural bounds on the maximum number `B(k, d)` of
nonsingular `k × k` submatrices in a `k × d` binary matrix:

1. **Submatrix count and `B(k, d)` (`nonsingularSubmatrixCount`, `maxNonsingularSubmatrices`)**:
   linear-independence and determinant characterizations
   (`linearIndependent_col_submatrix_iff_isUnit`,
   `linearIndependent_col_submatrix_iff_det_ne_zero`) and basic bounds.
2. **Density monotonicity and `P(k)` lower bound (`maxNonsingularSubmatrices_div_choose_antitone`,
   `basisProb_le_maxNonsingularSubmatrices_div_choose`)**.
3. **Orthogonal-complement duality (`maxNonsingularSubmatrices_sub_right`)**:
   `B(k, d) = B(d - k, d)` for `1 ≤ k < d`.
4. **Upper bounds (`maxNonsingularSubmatrices_div_choose_le`,
   `mul_maxNonsingularSubmatrices_le_mul`, `maxNonsingularSubmatrices_le_floor_div`)**.

## Main declarations

* `Papers.«arxiv-2403.16319».nonsingularSubmatrixCount`
* `Papers.«arxiv-2403.16319».nonsingularSubmatrixCount_def`
* `Papers.«arxiv-2403.16319».nonsingularSubmatrixCount_eq_filter`
* `Papers.«arxiv-2403.16319».linearIndependent_col_submatrix_iff_isUnit`
* `Papers.«arxiv-2403.16319».linearIndependent_col_submatrix_iff_det_ne_zero`
* `Papers.«arxiv-2403.16319».nonsingularSubmatrixCount_le_choose`
* `Papers.«arxiv-2403.16319».maxNonsingularSubmatrices`
* `Papers.«arxiv-2403.16319».maxNonsingularSubmatrices_def`
* `Papers.«arxiv-2403.16319».nonsingularSubmatrixCount_le_maxNonsingularSubmatrices`
* `Papers.«arxiv-2403.16319».exists_matrix_nonsingularSubmatrixCount_eq`
* `Papers.«arxiv-2403.16319».maxNonsingularSubmatrices_le_choose`
* `Papers.«arxiv-2403.16319».maxNonsingularSubmatrices_div_choose_antitone`
* `Papers.«arxiv-2403.16319».basisProb_le_maxNonsingularSubmatrices_div_choose`
* `Papers.«arxiv-2403.16319».maxNonsingularSubmatrices_sub_right`
* `Papers.«arxiv-2403.16319».maxNonsingularSubmatrices_div_choose_le`
* `Papers.«arxiv-2403.16319».mul_maxNonsingularSubmatrices_le_mul`
* `Papers.«arxiv-2403.16319».maxNonsingularSubmatrices_le_floor_div`

## Source correspondence

* `main.tex` (`\label{l25}`): all four parts of Lemma 2.5.

-/

@[expose] public section

namespace Papers.arxiv_2403_16319

open Finset

/-! ### 3. Maximum number of nonsingular submatrices `B(k, d)` -/

section NonsingularSubmatrices

/-- The number of `k × k` nonsingular submatrices (linearly independent `k`-column sets) of a
`k × d` binary matrix `A`. -/
noncomputable def nonsingularSubmatrixCount {k d : ℕ}
    (A : Matrix (Fin k) (Fin d) (ZMod 2)) : ℕ :=
  (@Finset.filter (Finset (Fin d))
    (fun I ↦ LinearIndependent (ZMod 2) (fun i : I ↦ A.col i.1))
    (Classical.decPred _) ((Finset.univ : Finset (Fin d)).powersetCard k)).card

/-- Definitional unfolding of `nonsingularSubmatrixCount`. -/
lemma nonsingularSubmatrixCount_def {k d : ℕ} (A : Matrix (Fin k) (Fin d) (ZMod 2)) :
    nonsingularSubmatrixCount A =
      (@Finset.filter (Finset (Fin d))
        (fun I ↦ LinearIndependent (ZMod 2) (fun i : I ↦ A.col i.1))
        (Classical.decPred _) ((Finset.univ : Finset (Fin d)).powersetCard k)).card := rfl

/-- Rewrites `nonsingularSubmatrixCount` using any decidable predicate instance for linear
independence. -/
lemma nonsingularSubmatrixCount_eq_filter {k d : ℕ}
    (A : Matrix (Fin k) (Fin d) (ZMod 2))
    [inst : DecidablePred fun I : Finset (Fin d) ↦
      LinearIndependent (ZMod 2) (fun i : I ↦ A.col i.1)] :
    nonsingularSubmatrixCount A =
      (((Finset.univ : Finset (Fin d)).powersetCard k).filter
        (fun I : Finset (Fin d) ↦ LinearIndependent (ZMod 2) (fun i : I ↦ A.col i.1))).card := by
  rw [nonsingularSubmatrixCount_def]
  congr 2

/-- Linear independence of the columns indexed by a `k`-element subset `I` is equivalent to
invertibility of the corresponding `k × k` submatrix. -/
theorem linearIndependent_col_submatrix_iff_isUnit {k d : ℕ}
    (A : Matrix (Fin k) (Fin d) (ZMod 2)) {I : Finset (Fin d)} (e : Fin k ≃ I) :
    LinearIndependent (ZMod 2) (fun i : I ↦ A.col i.1) ↔
      IsUnit (A.submatrix id (fun j : Fin k ↦ (e j).1)) := by
  rw [← Matrix.linearIndependent_col_iff_isUnit]
  have hcomp : (A.submatrix id (fun j : Fin k ↦ (e j).1)).col ∘ e.symm =
      fun i : I ↦ A.col i.1 := by
    ext i r; change A r (e (e.symm i)).1 = A r i.1; rw [e.apply_symm_apply]
  exact linearIndependent_equiv' (R := ZMod 2) e.symm hcomp

/-- Linear independence of the columns indexed by a `k`-element subset `I` is equivalent to the
determinant of the corresponding `k × k` submatrix being nonzero. -/
theorem linearIndependent_col_submatrix_iff_det_ne_zero {k d : ℕ}
    (A : Matrix (Fin k) (Fin d) (ZMod 2)) {I : Finset (Fin d)} (e : Fin k ≃ I) :
    LinearIndependent (ZMod 2) (fun i : I ↦ A.col i.1) ↔
      (A.submatrix id (fun j : Fin k ↦ (e j).1)).det ≠ 0 := by
  rw [linearIndependent_col_submatrix_iff_isUnit A e, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

/-- A `k × d` matrix has at most `d.choose k` nonsingular `k × k` submatrices. -/
theorem nonsingularSubmatrixCount_le_choose {k d : ℕ} (A : Matrix (Fin k) (Fin d) (ZMod 2)) :
    nonsingularSubmatrixCount A ≤ d.choose k := by
  classical
  rw [nonsingularSubmatrixCount_eq_filter]
  calc _ ≤ ((Finset.univ : Finset (Fin d)).powersetCard k).card := Finset.card_filter_le _ _
    _ = d.choose k := by simp

/-- The maximum number `B(k, d)` of nonsingular `k × k` submatrices over all `k × d` matrices
over `𝔽₂`. -/
noncomputable def maxNonsingularSubmatrices (k d : ℕ) : ℕ :=
  sSup {m | ∃ A : Matrix (Fin k) (Fin d) (ZMod 2), nonsingularSubmatrixCount A = m}

/-- Definitional unfolding of `maxNonsingularSubmatrices`. -/
lemma maxNonsingularSubmatrices_def (k d : ℕ) :
    maxNonsingularSubmatrices k d =
      sSup {m | ∃ A : Matrix (Fin k) (Fin d) (ZMod 2), nonsingularSubmatrixCount A = m} := rfl

/-- Every `k × d` matrix over `𝔽₂` has at most `B(k, d)` nonsingular `k × k` submatrices. -/
theorem nonsingularSubmatrixCount_le_maxNonsingularSubmatrices {k d : ℕ}
    (A : Matrix (Fin k) (Fin d) (ZMod 2)) :
    nonsingularSubmatrixCount A ≤ maxNonsingularSubmatrices k d := by
  rw [maxNonsingularSubmatrices_def]
  refine le_csSup ⟨d.choose k, ?_⟩ ⟨A, rfl⟩
  rintro _ ⟨B, rfl⟩
  exact nonsingularSubmatrixCount_le_choose B

/-- There exists a `k × d` matrix over `𝔽₂` attaining `B(k, d)`. -/
theorem exists_matrix_nonsingularSubmatrixCount_eq (k d : ℕ) :
    ∃ A : Matrix (Fin k) (Fin d) (ZMod 2),
      nonsingularSubmatrixCount A = maxNonsingularSubmatrices k d := by
  classical
  obtain ⟨A, _, hAmax⟩ := Finset.exists_max_image (Finset.univ :
    Finset (Matrix (Fin k) (Fin d) (ZMod 2))) nonsingularSubmatrixCount ⟨0, Finset.mem_univ _⟩
  refine ⟨A, le_antisymm (nonsingularSubmatrixCount_le_maxNonsingularSubmatrices A) ?_⟩
  rw [maxNonsingularSubmatrices_def]
  refine csSup_le ⟨nonsingularSubmatrixCount (0 : Matrix (Fin k) (Fin d) (ZMod 2)), 0, rfl⟩ ?_
  rintro _ ⟨B, rfl⟩
  exact hAmax B (Finset.mem_univ B)

/-- Trivial binomial upper bound `B(k, d) ≤ d.choose k`. -/
theorem maxNonsingularSubmatrices_le_choose (k d : ℕ) :
    maxNonsingularSubmatrices k d ≤ d.choose k := by
  obtain ⟨A, hA⟩ := exists_matrix_nonsingularSubmatrixCount_eq k d
  exact hA ▸ nonsingularSubmatrixCount_le_choose A

/-- **Monotonicity of nonsingular density (Part 1a)**: for `k ≤ d' ≤ d`,
`B(k, d) / d.choose k ≤ B(k, d') / d'.choose k`. -/
theorem maxNonsingularSubmatrices_div_choose_antitone {k d' d : ℕ}
    (hkd' : k ≤ d') (hd'd : d' ≤ d) :
    (maxNonsingularSubmatrices k d : ℝ) / (d.choose k : ℝ) ≤
      (maxNonsingularSubmatrices k d' : ℝ) / (d'.choose k : ℝ) := by
  classical
  obtain ⟨A, hA⟩ := exists_matrix_nonsingularSubmatrixCount_eq k d
  have hsum_le :
      ∑ J ∈ (Finset.univ : Finset (Fin d)).powersetCard d',
          ((J.powersetCard k).filter (fun I : Finset (Fin d) ↦
            LinearIndependent (ZMod 2) (fun i : I ↦ A.col i.1))).card ≤
        d.choose d' * maxNonsingularSubmatrices k d' := by
    calc _ ≤ ∑ _J ∈ (Finset.univ : Finset (Fin d)).powersetCard d',
            maxNonsingularSubmatrices k d' := by
          refine Finset.sum_le_sum fun J hJ ↦ ?_
          let eJ : Fin d' ≃ J := (J.orderIsoOfFin (Finset.mem_powersetCard.mp hJ).2).toEquiv
          let AJ : Matrix (Fin k) (Fin d') (ZMod 2) := A.submatrix id (fun j ↦ (eJ j).1)
          have hbij :
              ((J.powersetCard k).filter (fun I : Finset (Fin d) ↦
                LinearIndependent (ZMod 2) (fun i : I ↦ A.col i.1))).card =
                nonsingularSubmatrixCount AJ := by
            rw [nonsingularSubmatrixCount_eq_filter]; symm
            refine Finset.card_bij (fun I' _ ↦ I'.image (fun j ↦ (eJ j).1)) ?_ ?_ ?_
            · intro I' hI'
              rw [Finset.mem_filter, Finset.mem_powersetCard] at hI' ⊢
              have hinj : Function.Injective (fun j : Fin d' ↦ (eJ j).1) :=
                fun j₁ j₂ h ↦ eJ.injective (Subtype.ext h)
              refine ⟨⟨Finset.image_subset_iff.mpr fun j _ ↦ (eJ j).2,
                by rw [Finset.card_image_of_injective _ hinj, hI'.1.2]⟩, ?_⟩
              have hbij_ψ : Function.Bijective (fun j : I' ↦
                  (⟨(eJ j.1).1, Finset.mem_image_of_mem _ j.2⟩ : I'.image (fun j ↦ (eJ j).1))) :=
                ⟨fun a b h ↦ Subtype.ext (hinj (Subtype.mk.inj h)), fun x ↦ by
                  obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp x.2
                  exact ⟨⟨j, hj⟩, Subtype.ext hje⟩⟩
              let ψ : I' ≃ I'.image (fun j ↦ (eJ j).1) := Equiv.ofBijective _ hbij_ψ
              have hψ : (fun x : I'.image (fun j ↦ (eJ j).1) ↦ A.col x.1) ∘ ψ =
                  fun j : I' ↦ AJ.col j.1 := funext fun _ ↦ rfl
              exact (linearIndependent_equiv' ψ hψ).mp hI'.2
            · intro I₁ _ I₂ _ hEq
              exact Finset.image_injective (fun j₁ j₂ h ↦ eJ.injective (Subtype.ext h)) hEq
            · intro I hI
              rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
              let I' : Finset (Fin d') := Finset.univ.filter (fun j ↦ (eJ j).1 ∈ I)
              have him : I'.image (fun j ↦ (eJ j).1) = I := by
                ext x
                simp only [I', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun ⟨j, hj, hje⟩ ↦ hje ▸ hj,
                  fun hx ↦ ⟨eJ.symm ⟨x, hI.1.1 hx⟩, by simpa using hx, by simp⟩⟩
              have hinj : Function.Injective (fun j : Fin d' ↦ (eJ j).1) :=
                fun j₁ j₂ h ↦ eJ.injective (Subtype.ext h)
              have hI'c : I'.card = k := by
                rw [← Finset.card_image_of_injective I' hinj, him, hI.1.2]
              refine ⟨I', Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
                ⟨Finset.subset_univ _, hI'c⟩, ?_⟩, him⟩
              have hbij_φ : Function.Bijective (fun j : I' ↦
                  (⟨(eJ j.1).1, (Finset.mem_filter.mp j.2).2⟩ : I)) :=
                ⟨fun a b h ↦ Subtype.ext (hinj (Subtype.mk.inj h)), fun x ↦
                  ⟨⟨eJ.symm ⟨x.1, hI.1.1 x.2⟩, by simp [I', x.2]⟩, Subtype.ext (by simp)⟩⟩
              let φ : I' ≃ I := Equiv.ofBijective _ hbij_φ
              have hφ : (fun i : I ↦ A.col i.1) ∘ φ = fun j : I' ↦ AJ.col j.1 :=
                funext fun _ ↦ rfl
              exact (linearIndependent_equiv' φ hφ).mpr hI.2
          rw [hbij]; exact nonsingularSubmatrixCount_le_maxNonsingularSubmatrices AJ
      _ = d.choose d' * maxNonsingularSubmatrices k d' := by simp
  have hsum_eq :
      ∑ J ∈ (Finset.univ : Finset (Fin d)).powersetCard d',
          ((J.powersetCard k).filter (fun I : Finset (Fin d) ↦
            LinearIndependent (ZMod 2) (fun i : I ↦ A.col i.1))).card =
        (d - k).choose (d' - k) * maxNonsingularSubmatrices k d := by
    rw [← hA, nonsingularSubmatrixCount_eq_filter]
    let goodK := ((Finset.univ : Finset (Fin d)).powersetCard k).filter
      (fun I : Finset (Fin d) ↦ LinearIndependent (ZMod 2) (fun i : I ↦ A.col i.1))
    let allD' := (Finset.univ : Finset (Fin d)).powersetCard d'
    have hswap :
        ∑ J ∈ allD', ((J.powersetCard k).filter (fun I : Finset (Fin d) ↦
            LinearIndependent (ZMod 2) (fun i : I ↦ A.col i.1))).card =
          ∑ J ∈ allD', ∑ I ∈ goodK, if I ⊆ J then 1 else 0 := by
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext I; simp only [goodK, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
    rw [hswap, Finset.sum_comm]
    have hcount : ∀ I ∈ goodK,
        (∑ J ∈ allD', if I ⊆ J then 1 else 0) = (d - k).choose (d' - k) := by
      intro I hI
      have hIcard : I.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
      rw [← Finset.card_filter]
      have hbij : (allD'.filter (I ⊆ ·)).card =
          ((Finset.univ \ I).powersetCard (d' - k)).card := by
        refine Finset.card_bij (fun J _ ↦ J \ I) ?_ ?_ ?_
        · intro J hJ; rw [Finset.mem_filter] at hJ; rw [Finset.mem_powersetCard]
          exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl,
            by rw [Finset.card_sdiff_of_subset hJ.2, (Finset.mem_powersetCard.mp hJ.1).2, hIcard]⟩
        · intro J₁ hJ₁ J₂ hJ₂ heq
          rw [Finset.mem_filter] at hJ₁ hJ₂
          rw [← Finset.sdiff_union_of_subset hJ₁.2, ← Finset.sdiff_union_of_subset hJ₂.2, heq]
        · intro K hK; rw [Finset.mem_powersetCard] at hK
          have hdisj : Disjoint K I := Disjoint.mono_left hK.1 disjoint_sdiff_self_left
          refine ⟨K ∪ I, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            by rw [Finset.card_union_of_disjoint hdisj, hK.2, hIcard]; omega⟩,
            Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hIcard]
    rw [Finset.sum_congr rfl hcount, Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact congrArg (fun s : Finset (Finset (Fin d)) ↦ (d - k).choose (d' - k) * s.card)
      (Finset.filter_congr fun _ _ ↦ Iff.rfl)
  have hnat : d'.choose k * maxNonsingularSubmatrices k d ≤
      d.choose k * maxNonsingularSubmatrices k d' := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.choose_pos (by omega : d' - k ≤ d - k))
    calc (d - k).choose (d' - k) * (d'.choose k * maxNonsingularSubmatrices k d)
        = d'.choose k * ((d - k).choose (d' - k) * maxNonsingularSubmatrices k d) := by ring
      _ ≤ d'.choose k * (d.choose d' * maxNonsingularSubmatrices k d') :=
          Nat.mul_le_mul_left _ (hsum_eq ▸ hsum_le)
      _ = (d.choose k * (d - k).choose (d' - k)) * maxNonsingularSubmatrices k d' := by
          rw [← Nat.choose_mul hkd']; ring
      _ = (d - k).choose (d' - k) * (d.choose k * maxNonsingularSubmatrices k d') := by ring
  have hpos1 : (0 : ℝ) < (d.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (hkd'.trans hd'd)
  have hpos2 : (0 : ℝ) < (d'.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkd'
  rw [div_le_div_iff₀ hpos1 hpos2]
  have hnat_r : (d'.choose k : ℝ) * (maxNonsingularSubmatrices k d : ℝ) ≤
      (d.choose k : ℝ) * (maxNonsingularSubmatrices k d' : ℝ) := by exact_mod_cast hnat
  linarith

/-- **Probabilistic lower bound (Part 1b)**: for `1 ≤ k ≤ d`, `P(k) ≤ B(k, d) / d.choose k`. -/
theorem basisProb_le_maxNonsingularSubmatrices_div_choose {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    basisProb k ≤ (maxNonsingularSubmatrices k d : ℝ) / (d.choose k : ℝ) := by
  classical
  let mat : (Fin d → TauCeti.NonzeroBitVec k) → Matrix (Fin k) (Fin d) (ZMod 2) :=
    fun v ↦ Matrix.of fun i j ↦ (v j).1 i
  have hsum_le :
      (∑ v : Fin d → TauCeti.NonzeroBitVec k, (nonsingularSubmatrixCount (mat v) : ℝ)) ≤
        ((2 : ℝ) ^ k - 1) ^ d * (maxNonsingularSubmatrices k d : ℝ) := by
    calc _ ≤ ∑ _v : Fin d → TauCeti.NonzeroBitVec k, (maxNonsingularSubmatrices k d : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ by
            exact_mod_cast nonsingularSubmatrixCount_le_maxNonsingularSubmatrices (mat v)
      _ = ((2 : ℝ) ^ k - 1) ^ d * (maxNonsingularSubmatrices k d : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow, TauCeti.card_nonzeroBitVec, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
            Nat.cast_ofNat, Nat.cast_one]
  have hsum_eq :
      (∑ v : Fin d → TauCeti.NonzeroBitVec k, (nonsingularSubmatrixCount (mat v) : ℝ)) =
        (d.choose k : ℝ) * ((2 : ℝ) ^ k - 1) ^ d * basisProb k := by
    have hstep1 :
        (∑ v : Fin d → TauCeti.NonzeroBitVec k, (nonsingularSubmatrixCount (mat v) : ℝ)) =
          ∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
            ∑ v : Fin d → TauCeti.NonzeroBitVec k,
              if LinearIndependent (ZMod 2) (fun i : I ↦ (v i.1).1) then (1 : ℝ) else 0 := by
      have hcol (v : Fin d → TauCeti.NonzeroBitVec k) (i : Fin d) : (mat v).col i = (v i).1 := rfl
      simp_rw [nonsingularSubmatrixCount_eq_filter, hcol, Finset.card_filter, Nat.cast_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> simp
    have hinner : ∀ I ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
        (∑ v : Fin d → TauCeti.NonzeroBitVec k,
            if LinearIndependent (ZMod 2) (fun i : I ↦ (v i.1).1) then (1 : ℝ) else 0) =
          ((2 : ℝ) ^ k - 1) ^ d * basisProb k := by
      intro I hI
      have hIcard : I.card = k := (Finset.mem_powersetCard.mp hI).2
      let eI : Fin k ≃ I := (I.orderIsoOfFin hIcard).toEquiv
      let eSplit :
          ((Fin k → TauCeti.NonzeroBitVec k) × ({j : Fin d // j ∉ I} → TauCeti.NonzeroBitVec k)) ≃
            (Fin d → TauCeti.NonzeroBitVec k) :=
        ⟨fun p j ↦ if hj : j ∈ I then p.1 (eI.symm ⟨j, hj⟩) else p.2 ⟨j, hj⟩,
          fun v ↦ (fun r ↦ v (eI r).1, fun j ↦ v j.1),
          fun p ↦ Prod.ext (funext fun r ↦ by simp) (funext fun r ↦ by
            have hnot : (r.1 : Fin d) ∉ I := r.2
            simp [hnot]),
          fun v ↦ by ext j; by_cases hj : j ∈ I <;> simp [hj]⟩
      rw [← eSplit.sum_comp, Fintype.sum_prod_type]
      have hconst : ∀ f : Fin k → TauCeti.NonzeroBitVec k,
          (∑ g : {j : Fin d // j ∉ I} → TauCeti.NonzeroBitVec k,
              if LinearIndependent (ZMod 2) (fun i : I ↦ (eSplit (f, g) i.1).1) then (1 : ℝ)
              else 0) =
            (if LinearIndependent (ZMod 2) (fun r : Fin k ↦ (f r).1) then (1 : ℝ) else 0) *
              ((2 : ℝ) ^ k - 1) ^ (d - k) := by
        intro f
        have hli_iff : ∀ g, LinearIndependent (ZMod 2) (fun i : I ↦ (eSplit (f, g) i.1).1) ↔
            LinearIndependent (ZMod 2) (fun r : Fin k ↦ (f r).1) := fun g ↦
          (linearIndependent_equiv' eI (funext fun r ↦ by
            have hmem : (eI r).1 ∈ I := (eI r).2
            change (if hj : (eI r).1 ∈ I then f (eI.symm ⟨(eI r).1, hj⟩)
              else g ⟨(eI r).1, hj⟩).1 = (f r).1
            simp only [hmem, ↓reduceDIte]
            exact congrArg (fun x ↦ (f x).1) (eI.symm_apply_apply r))).symm
        have hstep : ∀ g : {j : Fin d // j ∉ I} → TauCeti.NonzeroBitVec k,
            (if LinearIndependent (ZMod 2) (fun i : I ↦ (eSplit (f, g) i.1).1) then (1 : ℝ)
              else 0) =
            if LinearIndependent (ZMod 2) (fun r : Fin k ↦ (f r).1) then (1 : ℝ) else 0 :=
          fun g ↦ by rw [hli_iff g]
        rw [Finset.sum_congr rfl (fun g _ ↦ hstep g), Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_coe, hIcard, Nat.cast_pow, TauCeti.card_nonzeroBitVec,
          Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, mul_comm]
      simp_rw [hconst, ← Finset.sum_mul]
      rw [← indepBasisProb_uniform hk, indepBasisProb_eq_sum]
      have hcard_pow :
          (∑ f : Fin k → TauCeti.NonzeroBitVec k,
              if LinearIndependent (ZMod 2) (fun r : Fin k ↦ (f r).1) then (1 : ℝ) else 0) =
            ((2 : ℝ) ^ k - 1) ^ k * ∑ f : Fin k → TauCeti.NonzeroBitVec k,
              if LinearIndependent (ZMod 2) (fun i ↦ (f i).1) then
                ∏ _i : Fin k, ((2 : ℝ) ^ k - 1)⁻¹ else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_
        have hgt : (1 : ℝ) < (2 : ℝ) ^ k := one_lt_pow₀ (by norm_num) (by omega)
        have hpow_ne : ((2 : ℝ) ^ k - 1) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hgt.ne')
        split_ifs
        · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
          exact (mul_inv_cancel₀ hpow_ne).symm
        · simp
      rw [hcard_pow, mul_assoc, mul_comm _ (((2 : ℝ) ^ k - 1) ^ (d - k)), ← mul_assoc,
        ← pow_add, Nat.add_sub_of_le hkd]
    rw [hstep1, Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hgt : (1 : ℝ) < (2 : ℝ) ^ k := one_lt_pow₀ (by norm_num) (by omega)
  have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ k - 1) ^ d := pow_pos (sub_pos.mpr hgt) d
  have hch_pos : (0 : ℝ) < (d.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkd
  have hmul_le : ((2 : ℝ) ^ k - 1) ^ d * ((d.choose k : ℝ) * basisProb k) ≤
      ((2 : ℝ) ^ k - 1) ^ d * (maxNonsingularSubmatrices k d : ℝ) := by
    calc _ = (d.choose k : ℝ) * ((2 : ℝ) ^ k - 1) ^ d * basisProb k := by ring
      _ = ∑ v, (nonsingularSubmatrixCount (mat v) : ℝ) := hsum_eq.symm
      _ ≤ _ := hsum_le
  exact (le_div_iff₀' hch_pos).mpr (le_of_mul_le_mul_left hmul_le hpow_pos)

private lemma maxNonsingularSubmatrices_sub_right_le {k d : ℕ} (hk : 1 ≤ k) (hkd : k < d) :
    maxNonsingularSubmatrices k d ≤ maxNonsingularSubmatrices (d - k) d := by
  classical
  obtain ⟨A, hA⟩ := exists_matrix_nonsingularSubmatrixCount_eq k d
  have hpos_B : 0 < maxNonsingularSubmatrices k d := by
    have hch : (0 : ℝ) < (d.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkd.le
    exact_mod_cast (div_pos_iff_of_pos_right hch).mp
      ((basisProb_pos hk).trans_le (basisProb_le_maxNonsingularSubmatrices_div_choose hk hkd.le))
  rw [← hA, nonsingularSubmatrixCount_eq_filter, Finset.card_pos] at hpos_B
  obtain ⟨I₀, hI₀⟩ := hpos_B
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hI₀
  let e₀ : Fin k ≃ I₀ := (I₀.orderIsoOfFin hI₀.1.2).toEquiv
  have hrow_li : LinearIndependent (ZMod 2) A.row := by
    have hcomp_e₀ : (A.submatrix id (fun j ↦ (e₀ j).1)).col ∘ e₀.symm =
        fun i : I₀ ↦ A.col i.1 := by
      ext i r; change A r (e₀ (e₀.symm i)).1 = A r i.1; rw [e₀.apply_symm_apply]
    have hsub_col : LinearIndependent (ZMod 2) (A.submatrix id (fun j ↦ (e₀ j).1)).col :=
      (linearIndependent_equiv' (R := ZMod 2) e₀.symm hcomp_e₀).mp hI₀.2
    have hsub_row : LinearIndependent (ZMod 2) (A.submatrix id (fun j ↦ (e₀ j).1)).row :=
      Matrix.linearIndependent_row_iff_isUnit.mpr
        (Matrix.linearIndependent_col_iff_isUnit.mp hsub_col)
    exact LinearIndependent.of_comp (LinearMap.funLeft (ZMod 2) (ZMod 2) (fun j ↦ (e₀ j).1))
      hsub_row
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) = d - k := by
    simpa [Fintype.card_fin] using Matrix.finrank_ker_mulVecLin_of_linearIndependent_rows hrow_li
  let b := Module.finBasisOfFinrankEq (ZMod 2) (LinearMap.ker A.mulVecLin) hker_dim
  let A' : Matrix (Fin (d - k)) (Fin d) (ZMod 2) := Matrix.of fun r j ↦ (b r).1 j
  have hiff : ∀ I ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
      LinearIndependent (ZMod 2) (fun i : I ↦ A.col i.1) ↔
        LinearIndependent (ZMod 2) (fun j : (Finset.univ \ I : Finset (Fin d)) ↦ A'.col j.1) := by
    intro I hI
    let I' : Finset (Fin d) := Finset.univ \ I
    have hI'card : I'.card = d - k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        (Finset.mem_powersetCard.mp hI).2]
    let eI' : Fin (d - k) ≃ I' := (I'.orderIsoOfFin hI'card).toEquiv
    let B : Matrix (Fin (d - k)) (Fin (d - k)) (ZMod 2) := A'.submatrix id (fun r ↦ (eI' r).1)
    have hB_col : (fun j : I' ↦ A'.col j.1) ∘ eI' = B.col := rfl
    rw [← linearIndependent_equiv' (R := ZMod 2) eI' hB_col,
      Matrix.linearIndependent_col_iff_row, Fintype.linearIndependent_iff,
      Fintype.linearIndependent_iff]
    constructor
    · intro hA_li w hw
      let xsub : LinearMap.ker A.mulVecLin := ∑ r : Fin (d - k), w r • b r
      have hx_out : ∀ j ∈ I', xsub.1 j = 0 := fun j hj ↦ by
        have hcoord := congrFun hw (eI'.symm ⟨j, hj⟩)
        have hsum : (∑ r : Fin (d - k), w r • B.row r) (eI'.symm ⟨j, hj⟩) = xsub.1 j := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B, A', Matrix.submatrix_apply,
            Matrix.row_apply, Matrix.of_apply, id_eq, eI'.apply_symm_apply]
          simp [xsub]
        exact hsum.symm.trans hcoord
      have hmul : A.mulVec xsub.1 = 0 := LinearMap.mem_ker.mp xsub.2
      have hsum_col : ∑ i : I, xsub.1 i.1 • A.col i.1 = 0 := by
        ext s; have hs := congrFun hmul s
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hs
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I)] at hs
        have hzero : ∑ j ∈ Finset.univ.filter (· ∉ I), A s j * xsub.1 j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hjI : j ∈ I' :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
            rw [hx_out j hjI, mul_zero]
        rw [hzero, add_zero] at hs
        have hsub : ∑ j ∈ Finset.univ.filter (· ∈ I), A s j * xsub.1 j =
            ∑ i : I, (xsub.1 i.1 • A.col i.1) s := by
          rw [← Finset.sum_coe_sort (Finset.univ.filter (· ∈ I)) (fun j ↦ A s j * xsub.1 j)]
          refine Finset.sum_bij (fun j _ ↦ ⟨j.1, (Finset.mem_filter.mp j.2).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
            (fun i _ ↦ ⟨⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩,
              Finset.mem_univ _, rfl⟩) (fun j _ ↦ by simp [mul_comm])
        rw [Finset.sum_apply, ← hsub, hs]; rfl
      have hx_in := hA_li (fun i ↦ xsub.1 i.1) hsum_col
      have hx0 : xsub = 0 := Subtype.ext <| funext fun j ↦ by
        by_cases hj : j ∈ I
        · exact hx_in ⟨j, hj⟩
        · exact hx_out j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩)
      exact (Fintype.linearIndependent_iff.mp b.linearIndependent) w hx0
    · intro hB_row c hc
      let x : Fin d → ZMod 2 := fun j ↦ if hj : j ∈ I then c ⟨j, hj⟩ else 0
      have hx_mem : x ∈ LinearMap.ker A.mulVecLin := by
        rw [LinearMap.mem_ker]; ext s
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I)]
        have hzero : ∑ j ∈ Finset.univ.filter (· ∉ I), A s j * x j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [x, (Finset.mem_filter.mp hj).2]
        rw [hzero, add_zero]
        have hsub_sum : ∑ j ∈ Finset.univ.filter (· ∈ I), A s j * x j =
            ∑ i : I, (c i • A.col i.1) s := by
          rw [← Finset.sum_coe_sort (Finset.univ.filter (· ∈ I)) (fun j ↦ A s j * x j)]
          refine Finset.sum_bij (fun j _ ↦ ⟨j.1, (Finset.mem_filter.mp j.2).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
            (fun i _ ↦ ⟨⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩,
              Finset.mem_univ _, rfl⟩) (fun j _ ↦ by
                simp [x, (Finset.mem_filter.mp j.2).2, mul_comm])
        rw [hsub_sum, ← Finset.sum_apply, hc]; rfl
      let xsub : LinearMap.ker A.mulVecLin := ⟨x, hx_mem⟩
      have hw_sum : ∑ r : Fin (d - k), b.repr xsub r • B.row r = 0 := by
        ext r'
        have hr' := congrFun (congrArg Subtype.val (b.sum_repr xsub)) (eI' r').1
        have hx0 : xsub.1 (eI' r').1 = 0 := by
          change x (eI' r').1 = 0; simp [x, (Finset.mem_sdiff.mp (eI' r').2).2]
        have hsum : (∑ r : Fin (d - k), b.repr xsub r • B.row r) r' =
            (∑ r : Fin (d - k), b.repr xsub r • b r).1 (eI' r').1 := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B, A', Matrix.submatrix_apply,
            Matrix.row_apply, Matrix.of_apply, id_eq]
          rw [Submodule.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
        rw [hsum, hr', hx0]; rfl
      have hx0 : x = 0 := by
        have hrep0 : b.repr xsub = 0 := DFunLike.ext _ _ (hB_row (b.repr xsub) hw_sum)
        have : xsub = 0 := by simpa [hrep0] using (b.sum_repr xsub).symm
        exact congrArg Subtype.val this
      intro i; simpa [x, i.2] using congrFun hx0 i.1
  have hcount_eq : nonsingularSubmatrixCount A = nonsingularSubmatrixCount A' := by
    rw [nonsingularSubmatrixCount_eq_filter, nonsingularSubmatrixCount_eq_filter]
    refine Finset.card_bij (fun I _ ↦ Finset.univ \ I) ?_ ?_ ?_
    · intro I hI; rw [Finset.mem_filter, Finset.mem_powersetCard] at hI ⊢
      exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hI.1.2]⟩,
        (hiff I (Finset.mem_powersetCard.mpr hI.1)).mp hI.2⟩
    · intro I₁ _ I₂ _ heq; ext j
      have hj := eq_iff_iff.mp (congrArg (j ∈ ·) heq)
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hj
      exact not_iff_not.mp hj
    · intro I' hI'; rw [Finset.mem_filter, Finset.mem_powersetCard] at hI'
      let I : Finset (Fin d) := Finset.univ \ I'
      have hIcard : I.card = k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hI'.1.2]; omega
      have hI'eq : Finset.univ \ I = I' := by ext j; simp [I]
      have hI_li' : LinearIndependent (ZMod 2)
          (fun j : (Finset.univ \ I : Finset (Fin d)) ↦ A'.col j.1) := by
        rw [Fintype.linearIndependent_iff]; intro c hc i
        have hsum0 : ∑ j : I', c ⟨j.1, hI'eq.symm ▸ j.2⟩ • A'.col j.1 = 0 := by
          rw [← hc]
          refine Finset.sum_bij (fun j _ ↦ ⟨j.1, hI'eq.symm ▸ j.2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
            (fun j _ ↦ ⟨⟨j.1, hI'eq ▸ j.2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
        exact (Fintype.linearIndependent_iff.mp hI'.2)
          (fun j : I' ↦ c ⟨j.1, hI'eq.symm ▸ j.2⟩) hsum0 ⟨i.1, hI'eq ▸ i.2⟩
      refine ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩,
        (hiff I (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩)).mpr hI_li'⟩, hI'eq⟩
  exact (hA ▸ hcount_eq).trans_le (nonsingularSubmatrixCount_le_maxNonsingularSubmatrices A')

/-- **Duality (Part 2)**: for `1 ≤ k < d`, `B(k, d) = B(d - k, d)`. -/
theorem maxNonsingularSubmatrices_sub_right {k d : ℕ} (hk : 1 ≤ k) (hkd : k < d) :
    maxNonsingularSubmatrices k d = maxNonsingularSubmatrices (d - k) d := by
  refine le_antisymm (maxNonsingularSubmatrices_sub_right_le hk hkd) ?_
  have h1 := maxNonsingularSubmatrices_sub_right_le (k := d - k) (d := d) (by omega) (by omega)
  rwa [Nat.sub_sub_self hkd.le] at h1

/-- **Upper bound for `k^2 ≤ d` (Part 3)**: for `1 ≤ k`, `k^2 ≤ d`, and `k < d`,
`P(k) ≤ B(k, d) / d.choose k ≤ P(k) * d^k / (k! * d.choose k) ≤ P(k) * (1 + k^2 / (d - k))`. -/
theorem maxNonsingularSubmatrices_div_choose_le {k d : ℕ}
    (hk : 1 ≤ k) (hk2 : k ^ 2 ≤ d) (hkd : k < d) :
    basisProb k ≤ (maxNonsingularSubmatrices k d : ℝ) / (d.choose k : ℝ) ∧
      (maxNonsingularSubmatrices k d : ℝ) / (d.choose k : ℝ) ≤
        basisProb k * (d : ℝ) ^ k / ((k.factorial : ℝ) * (d.choose k : ℝ)) ∧
      basisProb k * (d : ℝ) ^ k / ((k.factorial : ℝ) * (d.choose k : ℝ)) ≤
        basisProb k * (1 + (k : ℝ) ^ 2 / ((d : ℝ) - (k : ℝ))) := by
  classical
  have h1 := basisProb_le_maxNonsingularSubmatrices_div_choose hk hkd.le
  obtain ⟨A₀, hA₀⟩ := exists_matrix_nonsingularSubmatrixCount_eq k d
  let e₀ : Fin k → ZMod 2 := Pi.single ⟨0, hk⟩ 1
  let A : Matrix (Fin k) (Fin d) (ZMod 2) := Matrix.of fun i j ↦
    if A₀.col j = 0 then e₀ i else A₀ i j
  have hA_col_ne : ∀ j : Fin d, A.col j ≠ 0 := fun j ↦ by
    by_cases hj : A₀.col j = 0
    · have hcol : A.col j = e₀ := funext fun i ↦ by simp [A, hj]
      rw [hcol]; intro h0; have := congrFun h0 ⟨0, hk⟩; simp [e₀] at this
    · have hcol : A.col j = A₀.col j := funext fun i ↦ by simp [A, hj]
      rwa [hcol]
  have hA_ge : nonsingularSubmatrixCount A₀ ≤ nonsingularSubmatrixCount A := by
    rw [nonsingularSubmatrixCount_eq_filter, nonsingularSubmatrixCount_eq_filter]
    refine Finset.card_le_card fun I hI ↦ ?_
    rw [Finset.mem_filter] at hI ⊢
    have hcongr : (fun i : I ↦ A.col i.1) = fun i : I ↦ A₀.col i.1 := by
      ext i r; simp [A, hI.2.ne_zero i]
    exact ⟨hI.1, hcongr ▸ hI.2⟩
  have hA_eq : nonsingularSubmatrixCount A = maxNonsingularSubmatrices k d :=
    le_antisymm (nonsingularSubmatrixCount_le_maxNonsingularSubmatrices A) (hA₀ ▸ hA_ge)
  let p : TauCeti.NonzeroBitVec k → ℝ := fun v ↦
    ((Finset.univ.filter (fun j : Fin d ↦ A.col j = v.1)).card : ℝ) / (d : ℝ)
  have hp₀ : ∀ v, 0 ≤ p v := fun _ ↦ by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp₁ : ∑ v : TauCeti.NonzeroBitVec k, p v = 1 := by
    rw [← Finset.sum_div]
    have hfib : (∑ v : TauCeti.NonzeroBitVec k,
        (Finset.univ.filter (fun j : Fin d ↦ A.col j = v.1)).card) = d := by
      have hpart := Finset.sum_fiberwise (Finset.univ : Finset (Fin d))
        (fun j ↦ (⟨A.col j, hA_col_ne j⟩ : TauCeti.NonzeroBitVec k)) (fun _ ↦ 1)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
        at hpart
      convert hpart using 1; refine Finset.sum_congr rfl fun v _ ↦ ?_; congr 1
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ TauCeti.NonzeroBitVec.ext h, fun h ↦ congrArg Subtype.val h⟩
    have hfib_r : (∑ v : TauCeti.NonzeroBitVec k,
        ((Finset.univ.filter (fun j : Fin d ↦ A.col j = v.1)).card : ℝ)) = d := by
      exact_mod_cast hfib
    rw [hfib_r, div_self hd_pos.ne']
  have hindep_eq : (d : ℝ) ^ k * indepBasisProb p =
      (k.factorial : ℝ) * (nonsingularSubmatrixCount A : ℝ) := by
    let proj : Fin d → TauCeti.NonzeroBitVec k := fun j ↦ ⟨A.col j, hA_col_ne j⟩
    have hfib : (∑ g : Fin k → Fin d,
        if LinearIndependent (ZMod 2) (fun i ↦ A.col (g i)) then (1 : ℝ) else 0) =
        (d : ℝ) ^ k * indepBasisProb p := by
      rw [indepBasisProb_eq_sum, ← Finset.sum_fiberwise Finset.univ (fun g i ↦ proj (g i)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      have hpart : (Finset.univ.filter (fun g : Fin k → Fin d ↦ (fun i ↦ proj (g i)) = f)) =
          Fintype.piFinset (fun i ↦ Finset.univ.filter (fun j : Fin d ↦ A.col j = (f i).1)) := by
        ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
        rw [funext_iff]
        exact forall_congr' fun i ↦ by
          change (⟨A.col (g i), hA_col_ne (g i)⟩ : TauCeti.NonzeroBitVec k) = f i ↔
            A.col (g i) = (f i).1
          exact TauCeti.NonzeroBitVec.ext_iff
      rw [hpart]
      by_cases hli : LinearIndependent (ZMod 2) (fun i ↦ (f i).1)
      · have hcongr : ∀ g ∈ Fintype.piFinset
            (fun i ↦ Finset.univ.filter (fun j : Fin d ↦ A.col j = (f i).1)),
            (if LinearIndependent (ZMod 2) (fun i ↦ A.col (g i)) then (1 : ℝ) else 0) = 1 := by
          intro g hg
          have hfg : (fun i ↦ A.col (g i)) = fun i ↦ (f i).1 :=
            funext fun i ↦ (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hg i)).2
          rw [hfg]; split_ifs; rfl
        rw [Finset.sum_congr rfl hcongr]; split_ifs
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_piFinset, Nat.cast_prod]
        dsimp only [p]
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact (mul_div_cancel₀ _ (pow_ne_zero k hd_pos.ne')).symm
      · split_ifs
        rw [mul_zero]; refine Finset.sum_eq_zero fun g hg ↦ ?_
        have hfg : (fun i ↦ A.col (g i)) = fun i ↦ (f i).1 :=
          funext fun i ↦ (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hg i)).2
        rw [hfg]; split_ifs; rfl
    have hcount : (∑ g : Fin k → Fin d,
        if LinearIndependent (ZMod 2) (fun i ↦ A.col (g i)) then (1 : ℝ) else 0) =
        (k.factorial : ℝ) * (nonsingularSubmatrixCount A : ℝ) := by
      rw [nonsingularSubmatrixCount_eq_filter, ← Finset.sum_fiberwise Finset.univ
        (fun g : Fin k → Fin d ↦ Finset.univ.image g)]
      let good := ((Finset.univ : Finset (Fin d)).powersetCard k).filter
        (fun I : Finset (Fin d) ↦ LinearIndependent (ZMod 2) (fun i : I ↦ A.col i.1))
      have hcard_part : ∀ I : Finset (Fin d),
          (∑ g ∈ Finset.univ.filter (fun g : Fin k → Fin d ↦ Finset.univ.image g = I),
              if LinearIndependent (ZMod 2) (fun i ↦ A.col (g i)) then (1 : ℝ) else 0) =
            if I ∈ good then (k.factorial : ℝ) else 0 := by
        intro I; by_cases hI : I ∈ good
        · split_ifs
          have hImem := Finset.mem_filter.mp hI
          have hIcard : I.card = k := (Finset.mem_powersetCard.mp hImem.1).2
          have hcongr : ∀ g ∈ Finset.univ.filter
              (fun g : Fin k → Fin d ↦ Finset.univ.image g = I),
              (if LinearIndependent (ZMod 2) (fun i ↦ A.col (g i)) then (1 : ℝ) else 0) = 1 := by
            intro g hg
            have hginj : Function.Injective g := fun i₁ i₂ h ↦
              (Finset.card_image_iff.mp (by
                rw [Finset.card_univ, Fintype.card_fin, (Finset.mem_filter.mp hg).2, hIcard]))
                (Finset.mem_coe.mpr (Finset.mem_univ i₁))
                (Finset.mem_coe.mpr (Finset.mem_univ i₂)) h
            have hbij_φ : Function.Bijective (fun i : Fin k ↦
                (⟨g i, by
                  rw [← (Finset.mem_filter.mp hg).2]
                  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : I)) :=
              ⟨fun i₁ i₂ h ↦ hginj (Subtype.mk.inj h), fun x ↦ by
                have hx : x.1 ∈ Finset.univ.image g := by
                  rw [(Finset.mem_filter.mp hg).2]; exact x.2
                obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
                exact ⟨i, Subtype.ext hi⟩⟩
            let φ : Fin k ≃ I := Equiv.ofBijective _ hbij_φ
            have hφ : (fun i : I ↦ A.col i.1) ∘ φ = fun i : Fin k ↦ A.col (g i) :=
              funext fun _ ↦ rfl
            have hli : LinearIndependent (ZMod 2) (fun i ↦ A.col (g i)) :=
              (linearIndependent_equiv' (R := ZMod 2) φ hφ).mpr hImem.2
            split_ifs; rfl
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hbij : (Finset.univ.filter
              (fun g : Fin k → Fin d ↦ Finset.univ.image g = I)).card =
              k.factorial := by
            let eI : I ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIcard])
            have hk_fac : k.factorial = Fintype.card (Equiv.Perm (Fin k)) := by
              rw [Fintype.card_perm, Fintype.card_fin]
            rw [hk_fac]
            refine Finset.card_bij (fun g hg ↦
              (Equiv.ofBijective (fun i : Fin k ↦ eI ⟨g i, by
                rw [← (Finset.mem_filter.mp hg).2]
                exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
                ⟨fun i₁ i₂ h ↦
                  (Finset.card_image_iff.mp (by
                    rw [Finset.card_univ, Fintype.card_fin, (Finset.mem_filter.mp hg).2, hIcard]))
                    (Finset.mem_coe.mpr (Finset.mem_univ i₁))
                    (Finset.mem_coe.mpr (Finset.mem_univ i₂)) (Subtype.mk.inj (eI.injective h)),
                 fun y ↦ by
                  obtain ⟨x, hxy⟩ := eI.surjective y
                  have hx : x.1 ∈ Finset.univ.image g := by
                    rw [(Finset.mem_filter.mp hg).2]; exact x.2
                  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
                  exact ⟨i, by rw [← hxy]; exact congrArg eI (Subtype.ext hi)⟩⟩))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun g₁ _ g₂ _ h ↦ funext fun i ↦ by
                have hi := congrArg (fun p : Equiv.Perm (Fin k) ↦ (eI.symm (p i)).1) h
                change (eI.symm (eI ⟨g₁ i, _⟩)).1 = (eI.symm (eI ⟨g₂ i, _⟩)).1 at hi
                rw [eI.symm_apply_apply, eI.symm_apply_apply] at hi
                exact hi)
              (fun p _ ↦ ⟨fun i ↦ (eI.symm (p i)).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
                exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eI.symm (p i)).2,
                  fun hx ↦ ⟨p.symm (eI ⟨x, hx⟩), by simp⟩⟩⟩, by
                ext i; simp⟩)
          rw [hbij]
        · split_ifs
          refine Finset.sum_eq_zero fun g hg ↦ ?_
          by_cases hli : LinearIndependent (ZMod 2) (fun i ↦ A.col (g i))
          · exfalso; apply hI
            have hginj : Function.Injective g := fun i₁ i₂ h ↦ hli.injective (by simp [h])
            have hIcard : I.card = k := by
              rw [← (Finset.mem_filter.mp hg).2, Finset.card_image_of_injective _ hginj,
                Finset.card_univ, Fintype.card_fin]
            have hbij_g : Function.Bijective (fun i : Fin k ↦
                (⟨g i, by
                  rw [← (Finset.mem_filter.mp hg).2]
                  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : I)) :=
              ⟨fun i₁ i₂ h ↦ hginj (Subtype.mk.inj h), fun x ↦ by
                have hx : x.1 ∈ Finset.univ.image g := by
                  rw [(Finset.mem_filter.mp hg).2]; exact x.2
                obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
                exact ⟨i, Subtype.ext hi⟩⟩
            let gBij : Fin k ≃ I := Equiv.ofBijective _ hbij_g
            have hcomp : (fun i : Fin k ↦ A.col (g i)) ∘ gBij.symm = fun i : I ↦ A.col i.1 :=
              funext fun x ↦ congrArg (fun y : I ↦ A.col y.1) (gBij.apply_symm_apply x)
            exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩,
              (linearIndependent_equiv' (R := ZMod 2) gBij.symm hcomp).mpr hli⟩
          · split_ifs; rfl
      simp_rw [hcard_part, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_comm]
      exact congrArg (fun s : Finset (Finset (Fin d)) ↦ (k.factorial : ℝ) * (s.card : ℝ))
        (Finset.filter_congr fun _ _ ↦ Iff.rfl)
    exact hfib.symm.trans hcount
  have h2 : (maxNonsingularSubmatrices k d : ℝ) / (d.choose k : ℝ) ≤
      basisProb k * (d : ℝ) ^ k / ((k.factorial : ℝ) * (d.choose k : ℝ)) := by
    have hmul : (k.factorial : ℝ) * (maxNonsingularSubmatrices k d : ℝ) ≤
        (d : ℝ) ^ k * basisProb k := by
      rw [← hA_eq, ← hindep_eq]
      exact mul_le_mul_of_nonneg_left (indepBasisProb_le_basisProb p hp₀ hp₁) (by positivity)
    have hden : (0 : ℝ) < (k.factorial : ℝ) * (d.choose k : ℝ) :=
      mul_pos (by exact_mod_cast Nat.factorial_pos k) (by exact_mod_cast Nat.choose_pos hkd.le)
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hch_ne : (d.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkd.le).ne'
    calc (maxNonsingularSubmatrices k d : ℝ) / (d.choose k : ℝ)
        = (maxNonsingularSubmatrices k d : ℝ) * (k.factorial : ℝ) /
            ((k.factorial : ℝ) * (d.choose k : ℝ)) := by field_simp [hfac_ne, hch_ne]
      _ ≤ basisProb k * (d : ℝ) ^ k / ((k.factorial : ℝ) * (d.choose k : ℝ)) :=
          (div_le_div_iff_of_pos_right hden).mpr (by linarith)
  have h3 : basisProb k * (d : ℝ) ^ k / ((k.factorial : ℝ) * (d.choose k : ℝ)) ≤
      basisProb k * (1 + (k : ℝ) ^ 2 / ((d : ℝ) - (k : ℝ))) := by
    have hdk_pos : (0 : ℝ) < (d : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkd)
    have hdesc : (d : ℝ) ^ k / ((k.factorial : ℝ) * (d.choose k : ℝ)) =
        ∏ i ∈ Finset.range k, ((d : ℝ) / ((d : ℝ) - (i : ℝ))) := by
      have hnat : k.factorial * d.choose k = ∏ i ∈ Finset.range k, (d - i) := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      have hcast : ((k.factorial : ℝ) * (d.choose k : ℝ)) =
          ∏ i ∈ Finset.range k, ((d : ℝ) - (i : ℝ)) := by
        have hnat_r := congrArg (Nat.cast (R := ℝ)) hnat
        rw [Nat.cast_mul, Nat.cast_prod] at hnat_r
        refine hnat_r.trans (Finset.prod_congr rfl fun i hi ↦ ?_)
        exact Nat.cast_sub (Nat.le_trans (Finset.mem_range.mp hi).le hkd.le)
      have hpow_d : (d : ℝ) ^ k = ∏ _i ∈ Finset.range k, (d : ℝ) := by simp
      rw [hcast, hpow_d]
      exact (Finset.prod_div_distrib (fun _ : ℕ ↦ (d : ℝ)) (fun i : ℕ ↦ (d : ℝ) - (i : ℝ))).symm
    let X : ℝ := (k : ℝ) * ((k : ℝ) - 1) / (2 * ((d : ℝ) - (k : ℝ)))
    have hX_nonneg : 0 ≤ X := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hk1)) (by positivity)
    have hX_le_half : X ≤ 1 / 2 := by
      have hk2_r : (k : ℝ) ^ 2 ≤ d := by exact_mod_cast hk2
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hsum_range : ∑ i ∈ Finset.range k, ((i : ℝ) / ((d : ℝ) - (k : ℝ))) = X := by
      rw [← Finset.sum_div]
      have h2 : 2 * ∑ i ∈ Finset.range k, i = k * (k - 1) := by
        rw [Finset.sum_range_id, Nat.mul_div_cancel']
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, hm⟩
        · exact ⟨m * (m + m - 1), by ring⟩
        · rw [show k - 1 = 2 * m by omega]; exact ⟨k * m, by ring⟩
      have h2r := congrArg (Nat.cast (R := ℝ)) h2
      push_cast [Nat.cast_sub hk] at h2r
      have hgauss : ∑ i ∈ Finset.range k, (i : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by linarith
      dsimp only [X]; rw [hgauss, div_div]
    have hprod_le : (∏ i ∈ Finset.range k, ((d : ℝ) / ((d : ℝ) - (i : ℝ)))) ≤
        1 + (k : ℝ) ^ 2 / ((d : ℝ) - (k : ℝ)) := by
      calc _ ≤ ∏ i ∈ Finset.range k, Real.exp ((i : ℝ) / ((d : ℝ) - (k : ℝ))) := by
            refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) fun i hi ↦ ?_
            · have hik : (i : ℝ) < k := by exact_mod_cast Finset.mem_range.mp hi
              have hdi_pos : (0 : ℝ) < (d : ℝ) - (i : ℝ) := by linarith
              positivity
            · have hik : (i : ℝ) < k := by exact_mod_cast Finset.mem_range.mp hi
              have hdi_pos : (0 : ℝ) < (d : ℝ) - (i : ℝ) := by linarith
              have h1' : (d : ℝ) / ((d : ℝ) - (i : ℝ)) = 1 + (i : ℝ) / ((d : ℝ) - (i : ℝ)) := by
                field_simp [hdi_pos.ne']; ring
              have h2' : (i : ℝ) / ((d : ℝ) - (i : ℝ)) ≤ (i : ℝ) / ((d : ℝ) - (k : ℝ)) :=
                div_le_div_of_nonneg_left (by positivity) hdk_pos (by linarith)
              linarith [Real.add_one_le_exp ((i : ℝ) / ((d : ℝ) - (k : ℝ)))]
        _ = Real.exp X := by rw [← Real.exp_sum, hsum_range]
        _ ≤ 1 / (1 - X) := Real.exp_bound_div_one_sub_of_interval hX_nonneg (by linarith)
        _ ≤ 1 + 2 * X := by rw [div_le_iff₀ (by linarith)]; nlinarith
        _ = 1 + (k : ℝ) * ((k : ℝ) - 1) / ((d : ℝ) - (k : ℝ)) := by
            dsimp only [X]; field_simp [hdk_pos.ne']
        _ ≤ 1 + (k : ℝ) ^ 2 / ((d : ℝ) - (k : ℝ)) := by
            have : (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by nlinarith
            gcongr
    rw [mul_div_assoc, hdesc]
    exact mul_le_mul_of_nonneg_left hprod_le (basisProb_pos hk).le
  exact ⟨h1, h2, h3⟩

/-- Double-counting bound `k * B(k, d) ≤ d * B(k - 1, d - 1)` for `2 ≤ k ≤ d`. -/
theorem mul_maxNonsingularSubmatrices_le_mul {k d : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d) :
    k * maxNonsingularSubmatrices k d ≤ d * maxNonsingularSubmatrices (k - 1) (d - 1) := by
  classical
  obtain ⟨A, hA⟩ := exists_matrix_nonsingularSubmatrixCount_eq k d
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  let goodK := @Finset.filter (Finset (Fin (d' + 1)))
    (fun I : Finset (Fin (d' + 1)) ↦ LinearIndependent (ZMod 2) (fun i : I ↦ A.col i.1))
    (Classical.decPred _) ((Finset.univ : Finset (Fin (d' + 1))).powersetCard (k' + 1))
  have hdouble : (k' + 1) * nonsingularSubmatrixCount A =
      ∑ j : Fin (d' + 1), (goodK.filter (j ∈ ·)).card := by
    change (k' + 1) * goodK.card = ∑ j : Fin (d' + 1), (goodK.filter (j ∈ ·)).card
    calc (k' + 1) * goodK.card
        = ∑ _I ∈ goodK, (k' + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ I ∈ goodK, I.card := Finset.sum_congr rfl fun I hI ↦
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2.symm
      _ = ∑ I ∈ goodK, ∑ j : Fin (d' + 1), if j ∈ I then 1 else 0 :=
          Finset.sum_congr rfl fun I _ ↦ by rw [← Finset.card_filter]; simp
      _ = ∑ j : Fin (d' + 1), (goodK.filter (j ∈ ·)).card := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.card_filter]
  have hper_col : ∀ j : Fin (d' + 1),
      (goodK.filter (j ∈ ·)).card ≤ maxNonsingularSubmatrices k' d' := by
    intro j
    by_cases hj0 : A.col j = 0
    · have hempty : goodK.filter (j ∈ ·) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun I hI ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).2.ne_zero
          ⟨j, (Finset.mem_filter.mp hI).2⟩ hj0
      rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    · let v : TauCeti.NonzeroBitVec (k' + 1) := ⟨A.col j, hj0⟩
      let Aj : Matrix (Fin k') (Fin d') (ZMod 2) :=
        Matrix.of fun r s ↦ coordProj v (A.col (j.succAbove s)) r
      have hcard_eq : (goodK.filter (j ∈ ·)).card = nonsingularSubmatrixCount Aj := by
        rw [nonsingularSubmatrixCount_eq_filter]
        refine Finset.card_bij (fun I _ ↦ Finset.univ.filter (fun s : Fin d' ↦ j.succAbove s ∈ I))
          ?_ ?_ ?_
        · intro I hI; rw [Finset.mem_filter] at hI ⊢
          have hjI := hI.2; have hImem := Finset.mem_filter.mp hI.1
          have hIcard : I.card = k' + 1 := (Finset.mem_powersetCard.mp hImem.1).2
          let I' := Finset.univ.filter (fun s : Fin d' ↦ j.succAbove s ∈ I)
          have hI'card : I'.card = k' := by
            have hbij : I'.card = (I.erase j).card := Finset.card_bij (fun s _ ↦ j.succAbove s)
              (fun s hs ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne j s, (Finset.mem_filter.mp hs).2⟩)
              (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
              (fun x hx ↦ by
                obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hx).1
                exact ⟨s, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, (Finset.mem_erase.mp hx).2⟩, rfl⟩)
            rw [hbij, Finset.card_erase_of_mem hjI, hIcard, Nat.add_sub_cancel]
          refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI'card⟩, ?_⟩
          let eI' : Fin k' ≃ I' := (I'.orderIsoOfFin hI'card).toEquiv
          have hcol_eI' : (fun i : I' ↦ Aj.col i.1) ∘ eI' =
              fun r ↦ coordProj v (A.col (j.succAbove (eI' r).1)) := rfl
          refine (linearIndependent_equiv' eI' hcol_eI').mp ?_
          rw [← linearIndependent_cons_iff_coordProj v]
          let φ : Fin (k' + 1) ↪ I := ⟨Fin.cons ⟨j, hjI⟩ (fun r ↦ ⟨j.succAbove (eI' r).1,
            (Finset.mem_filter.mp (eI' r).2).2⟩), fun a b h ↦ by
            cases a using Fin.cases with
            | zero =>
              cases b using Fin.cases with
              | zero => rfl
              | succ r => exact absurd (Subtype.mk.inj h).symm (Fin.succAbove_ne j _)
            | succ r₁ =>
              cases b using Fin.cases with
              | zero => exact absurd (Subtype.mk.inj h) (Fin.succAbove_ne j _)
              | succ r₂ =>
                congr 1; apply eI'.injective
                exact Subtype.ext (Fin.succAbove_right_injective (Subtype.mk.inj h))⟩
          have hcons_eq : (Fin.cons v.1 (fun r ↦ A.col (j.succAbove (eI' r).1)) :
              Fin (k' + 1) → Fin (k' + 1) → ZMod 2) = (fun i : I ↦ A.col i.1) ∘ φ := by
            ext a r; refine Fin.cases rfl (fun _ ↦ rfl) a
          rw [hcons_eq]; exact hImem.2.comp φ φ.injective
        · intro I₁ hI₁ I₂ hI₂ heq; rw [Finset.mem_filter] at hI₁ hI₂; ext x
          by_cases hxj : x = j
          · subst hxj; simp [hI₁.2, hI₂.2]
          · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hxj
            simpa using congrArg (s ∈ ·) heq
        · intro I' hI'; rw [Finset.mem_filter, Finset.mem_powersetCard] at hI'
          let I : Finset (Fin (d' + 1)) := insert j (I'.image j.succAbove)
          have hj_notin : j ∉ I'.image j.succAbove := by
            simp [Fin.succAbove_ne]
          have hIcard : I.card = k' + 1 := by
            rw [Finset.card_insert_of_notMem hj_notin,
              Finset.card_image_of_injective _ Fin.succAbove_right_injective, hI'.1.2]
          let eI' : Fin k' ≃ I' := (I'.orderIsoOfFin hI'.1.2).toEquiv
          have hcons_li : LinearIndependent (ZMod 2)
              (Fin.cons v.1 (fun r ↦ A.col (j.succAbove (eI' r).1)) :
                Fin (k' + 1) → Fin (k' + 1) → ZMod 2) := by
            rw [linearIndependent_cons_iff_coordProj v]
            have hcol_eI' : (fun i : I' ↦ Aj.col i.1) ∘ eI' =
                fun r ↦ coordProj v (A.col (j.succAbove (eI' r).1)) := rfl
            exact (linearIndependent_equiv' eI' hcol_eI').mpr hI'.2
          have hbij_ψ' : Function.Bijective
              (Fin.cons (⟨j, Finset.mem_insert_self _ _⟩ : I)
                (fun r ↦ ⟨j.succAbove (eI' r).1,
                  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (eI' r).2)⟩)) :=
            ⟨fun a b h ↦ by
              cases a using Fin.cases with
              | zero =>
                cases b using Fin.cases with
                | zero => rfl
                | succ r => exact absurd (Subtype.mk.inj h).symm (Fin.succAbove_ne j _)
              | succ r₁ =>
                cases b using Fin.cases with
                | zero => exact absurd (Subtype.mk.inj h) (Fin.succAbove_ne j _)
                | succ r₂ =>
                  congr 1; apply eI'.injective
                  exact Subtype.ext (Fin.succAbove_right_injective (Subtype.mk.inj h)),
             fun x ↦ by
              rcases Finset.mem_insert.mp x.2 with hxj | hxim
              · exact ⟨0, Subtype.ext hxj.symm⟩
              · obtain ⟨s, hs, hsx⟩ := Finset.mem_image.mp hxim
                exact ⟨(eI'.symm ⟨s, hs⟩).succ, Subtype.ext (by simp [hsx])⟩⟩
          let ψ' : Fin (k' + 1) ≃ I := Equiv.ofBijective _ hbij_ψ'
          have hI_li : LinearIndependent (ZMod 2) (fun i : I ↦ A.col i.1) := by
            have hcomp : (Fin.cons v.1 (fun r ↦ A.col (j.succAbove (eI' r).1)) :
                Fin (k' + 1) → Fin (k' + 1) → ZMod 2) ∘ ψ'.symm = fun i : I ↦ A.col i.1 := by
              ext x r
              have hfun : ∀ a : Fin (k' + 1),
                  (Fin.cons v.1 (fun r ↦ A.col (j.succAbove (eI' r).1)) :
                    Fin (k' + 1) → Fin (k' + 1) → ZMod 2) a = A.col (ψ' a).1 := fun a ↦
                Fin.cases rfl (fun _ ↦ rfl) a
              rw [Function.comp_apply, hfun, ψ'.apply_symm_apply]
            exact (linearIndependent_equiv' (R := ZMod 2) ψ'.symm hcomp).mpr hcons_li
          refine ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩, hI_li⟩,
            Finset.mem_insert_self _ _⟩, ?_⟩
          ext s; simp [I, Fin.succAbove_ne, Fin.succAbove_right_injective.eq_iff]
      exact hcard_eq.le.trans (nonsingularSubmatrixCount_le_maxNonsingularSubmatrices Aj)
  calc (k' + 1) * maxNonsingularSubmatrices (k' + 1) (d' + 1)
      = (k' + 1) * nonsingularSubmatrixCount A := by rw [hA]
    _ = ∑ j : Fin (d' + 1), (goodK.filter (j ∈ ·)).card := hdouble
    _ ≤ ∑ _j : Fin (d' + 1), maxNonsingularSubmatrices k' d' :=
        Finset.sum_le_sum fun j _ ↦ hper_col j
    _ = (d' + 1) * maxNonsingularSubmatrices k' d' := by simp

/-- **Inductive projection bound (Part 4)**: for `2 ≤ k ≤ d`,
`B(k, d) ≤ ⌊d * B(k - 1, d - 1) / k⌋`. -/
theorem maxNonsingularSubmatrices_le_floor_div {k d : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d) :
    maxNonsingularSubmatrices k d ≤ (d * maxNonsingularSubmatrices (k - 1) (d - 1)) / k :=
  (Nat.le_div_iff_mul_le (by omega)).mpr
    (mul_comm (maxNonsingularSubmatrices k d) k ▸ mul_maxNonsingularSubmatrices_le_mul hk hkd)

end NonsingularSubmatrices

end Papers.arxiv_2403_16319
