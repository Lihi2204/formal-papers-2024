module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Usman Mushrraf, "Perfect Hermitian rank-metric codes", arXiv:2409.16753 (v1),
https://arxiv.org/abs/2409.16753v1. Original paper copyright (c) 2025 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.AssociationScheme.HermitianRankCount
public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.LinearAlgebra.SesquilinearForm.HermitianCharacter
public import PaperLib.LinearAlgebra.SesquilinearForm.SigmaHermitian
public import Mathlib.FieldTheory.Finite.GaloisField

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Ambient Hermitian Matrix Space, Rank Metric, and Singleton-Like Bound (`arXiv:2409.16753`)

This module formalizes Section 1 and the metric/sphere definitions of Section 2 from
Usman Mushrraf, *"Perfect Hermitian rank-metric codes"* (`arXiv:2409.16753v1`), over an arbitrary
finite quadratic extension $E / K$ realized by a finite field `E` equipped with a quadratic
involution `σ : E →+* E` (`FiniteField.IsQuadraticInvolution σ`, fixed subfield
`K := σ.eqLocusField (RingHom.id E)`, order `q := Matrix.fixedFieldCard σ`, `|E| = q^2`):

1. **Ambient Hermitian space `H_n(q^2)`**: `Matrix.hermitianSubmodule σ (Fin n)` with explicit
   `K`-linear coordinate equivalence `hermitianSubmoduleLinearEquiv`, dimension `n^2`
   (`finrank_hermitianSubmodule`), and cardinality `q ^ (n ^ 2)` (`natCard_hermitianSubmodule`).
2. **Rank metric, spheres, and balls**: `rankDist`, metric axioms (`rankDist_self`,
   `rankDist_eq_zero`, `rankDist_symm`, `rankDist_triangle`), spheres `sphere` and balls `ball` in
   `H_n(q^2)`, center-independence (`card_sphere_eq`, `card_ball_eq`), and
   `ballCard_eq_sum_sphereCard`.
3. **Hermitian rank-metric codes and Singleton-like bound**: `HermitianCode`,
   `minRankDist`, `finrank_le_mul_sub_add_one` (`dim_K(C) ≤ n * (n - d + 1)`), `IsHermitianMRD`,
   and concrete non-vacuity and MRD witnesses on `GaloisField 2 2`.

## Main declarations

* `Papers.arxiv_2409_16753.rankDist`, `Papers.arxiv_2409_16753.sphere`,
  `Papers.arxiv_2409_16753.ball`, `Papers.arxiv_2409_16753.sphereCard`,
  `Papers.arxiv_2409_16753.ballCard`: rank metric, spheres, balls, and center-independent
  cardinalities in `H_n(q^2)`.
* `Papers.arxiv_2409_16753.hermitianSubmoduleLinearEquiv`,
  `Papers.arxiv_2409_16753.finrank_hermitianSubmodule`,
  `Papers.arxiv_2409_16753.natCard_hermitianSubmodule`,
  `Papers.arxiv_2409_16753.natCard_field_eq_fixedFieldCard_sq`,
  `Papers.arxiv_2409_16753.mem_hermitianSubmodule_iff_frobenius`: `K`-dimension `n^2`,
  cardinality `q^(n^2)`, field order `|E| = q^2`, and Frobenius conjugate-transpose characterization
  of `Matrix.hermitianSubmodule σ (Fin n)`.
* `Papers.arxiv_2409_16753.HermitianCode`, `Papers.arxiv_2409_16753.minRankDist`,
  `Papers.arxiv_2409_16753.finrank_le_mul_sub_add_one`,
  `Papers.arxiv_2409_16753.natCard_le_pow_mul_sub_add_one`,
  `Papers.arxiv_2409_16753.IsHermitianMRD`,
  `Papers.arxiv_2409_16753.isHermitianMRD_iff_natCard_eq`: Hermitian rank-metric codes, minimum
  rank distance, Singleton-like bound, and MRD characterizations.
* `Papers.arxiv_2409_16753.exists_hermitianCode_minRankDist_eq`,
  `Papers.arxiv_2409_16753.exists_hermitianCode_mrd_fin_two`: arbitrary-distance `1`-dimensional
  witnesses (`1 ≤ d ≤ n`) and a nontrivial `2`-dimensional Hermitian MRD witness in `H_2(4)`.

## Source correspondence

* `main.tex` (`arXiv:2409.16753v1`):
  * Section 1, Definition 1.1 & preliminaries (lines 139–146): `Matrix.hermitianSubmodule`,
    `natCard_field_eq_fixedFieldCard_sq`, `mem_hermitianSubmodule_iff_frobenius`,
    `finrank_hermitianSubmodule`, `natCard_hermitianSubmodule`, `rankDist`, `HermitianCode`,
    `minRankDist`.
  * Section 1, Theorem 1.2 (, lines 147–151): `finrank_le_mul_sub_add_one`,
    `natCard_le_pow_mul_sub_add_one`, `IsHermitianMRD`, `isHermitianMRD_iff_natCard_eq`.
  * Section 2, sphere and ball definitions (lines 160–169): `sphere`, `ball`, `sphereCard`,
    `ballCard`, `card_sphere_eq`, `card_ball_eq`, `ballCard_eq_sum_sphereCard`,
    `sphereCard_eq_natCard_rank_eq`, `ballCard_eq_natCard_rank_le`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16753

open scoped Matrix BigOperators

section RankMetric

variable {E : Type*} [Field E] {m n : Type*} [Fintype n]

private lemma matrix_rank_eq_zero_iff [Finite m] (A : Matrix m n E) :
    A.rank = 0 ↔ A = 0 := by
  classical
  have : Fintype m := Fintype.ofFinite m
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  constructor
  · intro h
    ext i j
    have hij := congr_fun (LinearMap.congr_fun h (Pi.single j 1)) i
    simpa using hij
  · rintro rfl
    simp

/-- The rank distance `d(A, B) = rank(A - B)` between two `m × n` matrices over a field `E`. -/
noncomputable def rankDist (A B : Matrix m n E) : ℕ :=
  (A - B).rank

/-- Unfolding formula for `rankDist`. -/
theorem rankDist_def (A B : Matrix m n E) :
    rankDist A B = (A - B).rank := rfl

@[simp, grind =]
theorem rankDist_self (A : Matrix m n E) : rankDist A A = 0 := by
  simp [rankDist_def]

/-- `rankDist A B = 0` if and only if `A = B`. -/
@[simp]
theorem rankDist_eq_zero [Finite m] {A B : Matrix m n E} :
    rankDist A B = 0 ↔ A = B := by
  rw [rankDist_def, matrix_rank_eq_zero_iff, sub_eq_zero]

/-- Symmetry of the rank distance: `rankDist A B = rankDist B A`. -/
theorem rankDist_symm (A B : Matrix m n E) : rankDist A B = rankDist B A := by
  rw [rankDist_def, rankDist_def, ← neg_sub B A, Matrix.rank_neg]

/-- Triangle inequality for the rank distance: `rankDist A C ≤ rankDist A B + rankDist B C`. -/
theorem rankDist_triangle (A B C : Matrix m n E) :
    rankDist A C ≤ rankDist A B + rankDist B C := by
  rw [rankDist_def, rankDist_def, rankDist_def, show A - C = (A - B) + (B - C) by abel]
  exact Matrix.rank_add_le (A - B) (B - C)

end RankMetric

section AmbientHermitianSpace

variable {E : Type*} [Field E]

/-- Explicit `K`-linear equivalence between `Matrix.hermitianSubmodule σ (Fin n)` and
`(Fin n → K) × ({p : Fin n × Fin n // p.1 < p.2} → E)`, where `K := σ.eqLocusField (RingHom.id E)`.
-/
def hermitianSubmoduleLinearEquiv (σ : E →+* E) (hσ : Function.Involutive σ) (n : ℕ) :
    Matrix.hermitianSubmodule σ (Fin n) ≃ₗ[σ.eqLocusField (RingHom.id E)]
      (Fin n → σ.eqLocusField (RingHom.id E)) ×
        ({p : Fin n × Fin n // p.1 < p.2} → E) where
  toFun h :=
    (fun i ↦ ⟨h.1 i i, RingHom.mem_eqLocusField.mpr (h.2.apply i i)⟩,
     fun p ↦ h.1 p.1.1 p.1.2)
  invFun := fun ⟨d, u⟩ ↦
    ⟨Matrix.of fun i j ↦
      if hlt : i < j then u ⟨(i, j), hlt⟩
      else if heq : i = j then (d i : E)
      else σ (u ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)⟩),
    Matrix.IsSigmaHermitian.ext fun i j ↦ by
      simp only [Matrix.of_apply]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hnot : ¬ j < i := not_lt.mpr hlt.le
        have hne : j ≠ i := hlt.ne'
        simp only [hlt, ↓reduceDIte, hnot, hne]
        exact hσ _
      · simp only [lt_irrefl, ↓reduceDIte]
        exact RingHom.mem_eqLocusField.mp (d i).2
      · have hnot : ¬ i < j := not_lt.mpr hgt.le
        have hne : i ≠ j := hgt.ne'
        simp only [hgt, ↓reduceDIte, hnot, hne]⟩
  left_inv := fun ⟨A, hA⟩ ↦ by
    ext i j
    simp only [Matrix.of_apply]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt]
    · simp
    · have hnot : ¬ i < j := not_lt.mpr hgt.le
      have hne : i ≠ j := hgt.ne'
      simp only [hnot, hne, ↓reduceDIte]
      exact hA.apply i j
  right_inv := fun ⟨d, u⟩ ↦ by
    refine Prod.ext (funext fun i ↦ Subtype.ext ?_) (funext fun ⟨⟨i, j⟩, hij⟩ ↦ ?_)
    · simp
    · simp [hij]
  map_add' h₁ h₂ := by
    refine Prod.ext (funext fun i ↦ Subtype.ext ?_) (funext fun ⟨⟨i, j⟩, _⟩ ↦ ?_)
    · simp
    · simp
  map_smul' c h := by
    refine Prod.ext (funext fun i ↦ Subtype.ext ?_) (funext fun ⟨⟨i, j⟩, _⟩ ↦ ?_)
    · simp [Subfield.smul_def]
    · simp [Subfield.smul_def]

private lemma two_mul_card_upper_add (n : ℕ) :
    2 * Fintype.card {p : Fin n × Fin n // p.1 < p.2} + n = n ^ 2 := by
  classical
  have hsplit : (Finset.univ : Finset (Fin n × Fin n)).card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card +
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card +
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1).card := by
    have h1 := (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n))) (p := fun p ↦ p.1 < p.2)).symm
    have h2 := (Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun p : Fin n × Fin n ↦ ¬ p.1 < p.2)
      (p := fun p ↦ p.1 = p.2)).symm
    rw [Finset.filter_filter, Finset.filter_filter] at h2
    have hA : (Finset.univ.filter fun p : Fin n × Fin n ↦ ¬ p.1 < p.2 ∧ p.1 = p.2) =
        Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2 := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      rintro rfl
      exact lt_irrefl i
    have hB : (Finset.univ.filter fun p : Fin n × Fin n ↦ ¬ p.1 < p.2 ∧ ¬ p.1 = p.2) =
        Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1 := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2),
        fun h ↦ ⟨not_lt.mpr h.le, h.ne'⟩⟩
    rw [hA, hB] at h2
    omega
  have hdiag : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card = n := by
    have hbij : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card =
        (Finset.univ : Finset (Fin n)).card :=
      Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          exact Prod.ext heq (h₁.symm.trans (heq.trans h₂)))
        (fun i _ ↦ ⟨(i, i), by simp, rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hsym : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1).card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card :=
    Finset.card_bij (fun p _ ↦ p.swap)
      (fun ⟨i, j⟩ h ↦ by simpa using h)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun ⟨i, j⟩ h ↦ ⟨(j, i), by simpa using h, rfl⟩)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag, hsym,
    ← Fintype.card_subtype] at hsplit
  rw [sq]
  omega

/-- The `K`-vector space dimension of `Matrix.hermitianSubmodule σ (Fin n)` is `n ^ 2`. -/
theorem finrank_hermitianSubmodule {σ : E →+* E} (hσ : Function.Involutive σ)
    (hne : σ ≠ RingHom.id E) (n : ℕ) :
    Module.finrank (σ.eqLocusField (RingHom.id E)) (Matrix.hermitianSubmodule σ (Fin n)) =
      n ^ 2 := by
  let K := σ.eqLocusField (RingHom.id E)
  let Upper := {p : Fin n × Fin n // p.1 < p.2}
  let _ : Algebra.IsQuadraticExtension K E := RingHom.isQuadraticExtension_eqLocusField hσ hne
  rw [(hermitianSubmoduleLinearEquiv σ hσ n).finrank_eq, Module.finrank_prod,
    Module.finrank_pi, Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul,
    RingHom.finrank_eqLocusField_eq_two hσ hne, Fintype.card_fin, add_comm, mul_comm _ 2]
  exact two_mul_card_upper_add n

variable [Finite E]

/-- The ambient finite field `E` has cardinality `q ^ 2`, where `q = Matrix.fixedFieldCard σ`. -/
theorem natCard_field_eq_fixedFieldCard_sq {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] :
    Nat.card E = Matrix.fixedFieldCard σ ^ 2 :=
  hσ.natCard_eq_natCard_eqLocusField_sq

/-- Over a finite field `E` with quadratic involution `σ` (`q = Matrix.fixedFieldCard σ`),
`A ∈ Matrix.hermitianSubmodule σ (Fin n)` holds if and only if `(A.map (· ^ q))ᵀ = A`
(matching `A^* = A` over `𝔽_{q^2}`). -/
theorem mem_hermitianSubmodule_iff_frobenius {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n : ℕ} (A : Matrix (Fin n) (Fin n) E) :
    A ∈ Matrix.hermitianSubmodule σ (Fin n) ↔
      (A.map fun x ↦ x ^ Matrix.fixedFieldCard σ)ᵀ = A := by
  have hfun : (⇑σ : E → E) = fun x ↦ x ^ Matrix.fixedFieldCard σ :=
    funext hσ.apply_eq_pow_natCard_eqLocusField
  rw [Matrix.mem_hermitianSubmodule_iff, Matrix.isSigmaHermitian_iff,
    Matrix.sigmaConjTranspose_def, hfun]

/-- The cardinality of `Matrix.hermitianSubmodule σ (Fin n)` is `q ^ (n ^ 2)`. -/
theorem natCard_hermitianSubmodule {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ]
    (n : ℕ) :
    Nat.card (Matrix.hermitianSubmodule σ (Fin n)) = Matrix.fixedFieldCard σ ^ (n ^ 2) := by
  have heq : Matrix.hermitianSubmodule σ (Fin n) ≃ Matrix.hermitianAddSubgroup σ (Fin n) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, Matrix.natCard_hermitianAddSubgroup hσ]

/-- The sphere `S(M, r)` of radius `r` centered at `M` in `H_n(q^2)`. -/
noncomputable def sphere (σ : E →+* E) (n : ℕ)
    (M : Matrix.hermitianSubmodule σ (Fin n)) (r : ℕ) :
    Finset (Matrix.hermitianSubmodule σ (Fin n)) :=
  let _ := Fintype.ofFinite (Matrix.hermitianSubmodule σ (Fin n))
  let _ := Classical.decPred fun N : Matrix.hermitianSubmodule σ (Fin n) ↦
    rankDist M.1 N.1 = r
  Finset.univ.filter fun N : Matrix.hermitianSubmodule σ (Fin n) ↦ rankDist M.1 N.1 = r

/-- Membership characterization for `sphere`. -/
@[simp, grind =]
theorem mem_sphere_iff (σ : E →+* E) (n : ℕ)
    (M N : Matrix.hermitianSubmodule σ (Fin n)) (r : ℕ) :
    N ∈ sphere σ n M r ↔ rankDist M.1 N.1 = r := by
  classical
  unfold sphere
  simp

/-- The ball `B(M, r)` of radius `r` centered at `M` in `H_n(q^2)`. -/
noncomputable def ball (σ : E →+* E) (n : ℕ)
    (M : Matrix.hermitianSubmodule σ (Fin n)) (r : ℕ) :
    Finset (Matrix.hermitianSubmodule σ (Fin n)) :=
  let _ := Fintype.ofFinite (Matrix.hermitianSubmodule σ (Fin n))
  let _ := Classical.decPred fun N : Matrix.hermitianSubmodule σ (Fin n) ↦
    rankDist M.1 N.1 ≤ r
  Finset.univ.filter fun N : Matrix.hermitianSubmodule σ (Fin n) ↦ rankDist M.1 N.1 ≤ r

/-- Membership characterization for `ball`. -/
@[simp, grind =]
theorem mem_ball_iff (σ : E →+* E) (n : ℕ)
    (M N : Matrix.hermitianSubmodule σ (Fin n)) (r : ℕ) :
    N ∈ ball σ n M r ↔ rankDist M.1 N.1 ≤ r := by
  classical
  unfold ball
  simp

/-- A ball of radius `t` is the disjoint union of spheres of radii `0, ..., t`. -/
theorem ball_eq_biUnion_sphere [DecidableEq E] (σ : E →+* E) (n : ℕ)
    (M : Matrix.hermitianSubmodule σ (Fin n)) (t : ℕ) :
    ball σ n M t = (Finset.range (t + 1)).biUnion (sphere σ n M) := by
  ext N
  simp only [mem_ball_iff, Finset.mem_biUnion, Finset.mem_range, mem_sphere_iff]
  exact ⟨fun h ↦ ⟨rankDist M.1 N.1, Nat.lt_succ_of_le h, rfl⟩,
    fun ⟨_, hr, heq⟩ ↦ heq ▸ Nat.lt_succ_iff.mp hr⟩

/-- The center-independent sphere cardinality `S_r` in `H_n(q^2)`. -/
noncomputable def sphereCard (σ : E →+* E) (n r : ℕ) : ℕ :=
  (sphere σ n 0 r).card

/-- Definitional unfolding of `sphereCard`. -/
theorem sphereCard_def (σ : E →+* E) (n r : ℕ) :
    sphereCard σ n r = (sphere σ n 0 r).card := rfl

/-- The center-independent ball cardinality `B_r` in `H_n(q^2)`. -/
noncomputable def ballCard (σ : E →+* E) (n r : ℕ) : ℕ :=
  (ball σ n 0 r).card

/-- Definitional unfolding of `ballCard`. -/
theorem ballCard_def (σ : E →+* E) (n r : ℕ) :
    ballCard σ n r = (ball σ n 0 r).card := rfl

/-- Center-independence of sphere cardinality: `|S(M, r)| = S_r`. -/
@[simp]
theorem card_sphere_eq (σ : E →+* E) (n : ℕ)
    (M : Matrix.hermitianSubmodule σ (Fin n)) (r : ℕ) :
    (sphere σ n M r).card = sphereCard σ n r := by
  rw [sphereCard_def]
  refine Finset.card_bij (fun N _ ↦ M - N) ?_ ?_ ?_
  · intro N hN
    rw [mem_sphere_iff, rankDist_def] at hN
    rw [mem_sphere_iff, rankDist_def, ZeroMemClass.coe_zero, zero_sub, Matrix.rank_neg]
    exact hN
  · intro N₁ _ N₂ _ h
    exact sub_right_injective h
  · intro X hX
    rw [mem_sphere_iff, rankDist_def, ZeroMemClass.coe_zero, zero_sub, Matrix.rank_neg] at hX
    refine ⟨M - X, ?_, by abel⟩
    rw [mem_sphere_iff, rankDist_def, Submodule.coe_sub, sub_sub_cancel]
    exact hX

/-- Center-independence of ball cardinality: `|B(M, r)| = B_r`. -/
@[simp]
theorem card_ball_eq (σ : E →+* E) (n : ℕ)
    (M : Matrix.hermitianSubmodule σ (Fin n)) (r : ℕ) :
    (ball σ n M r).card = ballCard σ n r := by
  rw [ballCard_def]
  refine Finset.card_bij (fun N _ ↦ M - N) ?_ ?_ ?_
  · intro N hN
    rw [mem_ball_iff, rankDist_def] at hN
    rw [mem_ball_iff, rankDist_def, ZeroMemClass.coe_zero, zero_sub, Matrix.rank_neg]
    exact hN
  · intro N₁ _ N₂ _ h
    exact sub_right_injective h
  · intro X hX
    rw [mem_ball_iff, rankDist_def, ZeroMemClass.coe_zero, zero_sub, Matrix.rank_neg] at hX
    refine ⟨M - X, ?_, by abel⟩
    rw [mem_ball_iff, rankDist_def, Submodule.coe_sub, sub_sub_cancel]
    exact hX

/-- The ball cardinality `B_t` equals `∑ r ∈ Finset.range (t + 1), S_r`. -/
theorem ballCard_eq_sum_sphereCard (σ : E →+* E) (n t : ℕ) :
    ballCard σ n t = ∑ r ∈ Finset.range (t + 1), sphereCard σ n r := by
  classical
  rw [ballCard_def, ball_eq_biUnion_sphere, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun r _ ↦ card_sphere_eq σ n 0 r
  · intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro N h₁ h₂
    rw [mem_sphere_iff] at h₁ h₂
    exact hne (h₁.symm.trans h₂)

/-- `sphereCard σ n r` equals the cardinality of `{N ∈ H_n(q^2) | rk(N) = r}`. -/
theorem sphereCard_eq_natCard_rank_eq (σ : E →+* E) (n r : ℕ) :
    sphereCard σ n r =
      Nat.card {N : Matrix.hermitianSubmodule σ (Fin n) // N.1.rank = r} := by
  classical
  let _ : Fintype (Matrix.hermitianSubmodule σ (Fin n)) :=
    Fintype.ofFinite (Matrix.hermitianSubmodule σ (Fin n))
  rw [sphereCard_def, Nat.card_eq_fintype_card]
  refine (Fintype.card_of_subtype (sphere σ n 0 r) fun N ↦ ?_).symm
  rw [mem_sphere_iff, rankDist_def, ZeroMemClass.coe_zero, zero_sub, Matrix.rank_neg]

/-- `ballCard σ n r` equals the cardinality of `{N ∈ H_n(q^2) | rk(N) ≤ r}`. -/
theorem ballCard_eq_natCard_rank_le (σ : E →+* E) (n r : ℕ) :
    ballCard σ n r =
      Nat.card {N : Matrix.hermitianSubmodule σ (Fin n) // N.1.rank ≤ r} := by
  classical
  let _ : Fintype (Matrix.hermitianSubmodule σ (Fin n)) :=
    Fintype.ofFinite (Matrix.hermitianSubmodule σ (Fin n))
  rw [ballCard_def, Nat.card_eq_fintype_card]
  refine (Fintype.card_of_subtype (ball σ n 0 r) fun N ↦ ?_).symm
  rw [mem_ball_iff, rankDist_def, ZeroMemClass.coe_zero, zero_sub, Matrix.rank_neg]

/-- `sphereCard σ n r = 0` whenever `n < r`. -/
theorem sphereCard_eq_zero_of_lt (σ : E →+* E) {n r : ℕ} (hnr : n < r) :
    sphereCard σ n r = 0 := by
  rw [sphereCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro N hN
  rw [mem_sphere_iff, rankDist_def, ZeroMemClass.coe_zero, zero_sub, Matrix.rank_neg] at hN
  have hle : N.1.rank ≤ n := by simpa using Matrix.rank_le_width N.1
  omega

/-- For `n ≤ t`, `ballCard σ n t = |H_n(q^2)| = q ^ (n ^ 2)`. -/
theorem ballCard_eq_of_le {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ]
    {n t : ℕ} (hnt : n ≤ t) :
    ballCard σ n t = Matrix.fixedFieldCard σ ^ (n ^ 2) := by
  classical
  let _ : Fintype (Matrix.hermitianSubmodule σ (Fin n)) :=
    Fintype.ofFinite (Matrix.hermitianSubmodule σ (Fin n))
  rw [ballCard_def]
  have huniv : ball σ n 0 t = Finset.univ := by
    ext N
    simp only [mem_ball_iff, rankDist_def, ZeroMemClass.coe_zero, zero_sub, Matrix.rank_neg,
      Finset.mem_univ, iff_true]
    have hle : N.1.rank ≤ n := by simpa using Matrix.rank_le_width N.1
    exact hle.trans hnt
  rw [huniv, Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_hermitianSubmodule]

end AmbientHermitianSpace

section HermitianRankCodes

variable {E : Type*} [Field E]

/-- A Hermitian rank-metric code of order `n` over `E` (with quadratic involution `σ`) is a
`K`-linear subspace of `Matrix.hermitianSubmodule σ (Fin n)`, where
`K := σ.eqLocusField (RingHom.id E)`. -/
abbrev HermitianCode (σ : E →+* E) (n : ℕ) : Type _ :=
  Submodule (σ.eqLocusField (RingHom.id E)) (Matrix.hermitianSubmodule σ (Fin n))

/-- The minimum rank distance `d(C) = min { rank(A - B) | A, B ∈ C, A ≠ B }` of a Hermitian
rank-metric code `C`. Defaults to `0` when `C = ⊥`. -/
noncomputable def minRankDist {σ : E →+* E} {n : ℕ} (C : HermitianCode σ n) : ℕ :=
  sInf {k : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ rankDist A.1 B.1 = k}

/-- Definitional unfolding of `minRankDist`. -/
theorem minRankDist_def {σ : E →+* E} {n : ℕ} (C : HermitianCode σ n) :
    minRankDist C = sInf {k : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ rankDist A.1 B.1 = k} := rfl

/-- The minimum rank distance of the zero code `⊥` is `0`. -/
@[simp]
theorem minRankDist_bot (σ : E →+* E) (n : ℕ) :
    minRankDist (⊥ : HermitianCode σ n) = 0 := by
  rw [minRankDist_def]
  have hemp : {k : ℕ | ∃ A ∈ (⊥ : HermitianCode σ n),
      ∃ B ∈ (⊥ : HermitianCode σ n), A ≠ B ∧ rankDist A.1 B.1 = k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Submodule.mem_bot, Set.mem_empty_iff_false, iff_false,
      not_exists, not_and]
    rintro A rfl B rfl hne
    exact (hne rfl).elim
  rw [hemp, Nat.sInf_empty]

/-- For any distinct codewords `A ≠ B` in `C`, `minRankDist C ≤ rankDist A.1 B.1`. -/
theorem minRankDist_le_rankDist {σ : E →+* E} {n : ℕ} {C : HermitianCode σ n}
    {A B : Matrix.hermitianSubmodule σ (Fin n)} (hA : A ∈ C) (hB : B ∈ C) (hAB : A ≠ B) :
    minRankDist C ≤ rankDist A.1 B.1 :=
  Nat.sInf_le ⟨A, hA, B, hB, hAB, rfl⟩

/-- Every nonzero codeword `A ∈ C` satisfies `minRankDist C ≤ A.1.rank`. -/
theorem minRankDist_le_rank {σ : E →+* E} {n : ℕ} {C : HermitianCode σ n}
    {A : Matrix.hermitianSubmodule σ (Fin n)} (hA : A ∈ C) (hA0 : A ≠ 0) :
    minRankDist C ≤ A.1.rank := by
  have h := minRankDist_le_rankDist hA C.zero_mem hA0
  simpa [rankDist_def] using h

/-- If `C ≠ ⊥`, the set of pairwise distances is nonempty and `minRankDist C` is attained by a
nonzero codeword `A ∈ C`. -/
theorem exists_eq_minRankDist_of_ne_bot {σ : E →+* E} {n : ℕ} {C : HermitianCode σ n}
    (hC : C ≠ ⊥) :
    ∃ A ∈ C, A ≠ 0 ∧ A.1.rank = minRankDist C := by
  obtain ⟨A, hA, hA0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hne : {k : ℕ | ∃ X ∈ C, ∃ Y ∈ C, X ≠ Y ∧ rankDist X.1 Y.1 = k}.Nonempty :=
    ⟨rankDist A.1 (0 : Matrix.hermitianSubmodule σ (Fin n)).1, A, hA, 0, C.zero_mem, hA0, rfl⟩
  obtain ⟨X, hX, Y, hY, hXY, hdist⟩ := Nat.sInf_mem hne
  refine ⟨X - Y, C.sub_mem hX hY, sub_ne_zero.mpr hXY, ?_⟩
  rw [minRankDist_def, ← hdist, rankDist_def, Submodule.coe_sub]

/-- Every nontrivial code `C ≠ ⊥` has `1 ≤ minRankDist C`. -/
theorem one_le_minRankDist_of_ne_bot {σ : E →+* E} {n : ℕ} {C : HermitianCode σ n}
    (hC : C ≠ ⊥) : 1 ≤ minRankDist C := by
  obtain ⟨A, _, hA0, hr⟩ := exists_eq_minRankDist_of_ne_bot hC
  rw [← hr]
  exact Nat.pos_of_ne_zero fun h0 ↦ hA0 (Subtype.ext ((matrix_rank_eq_zero_iff A.1).mp h0))

/-- Every nontrivial code `C ≠ ⊥` in `H_n(q^2)` satisfies `minRankDist C ≤ n`. -/
theorem minRankDist_le_of_ne_bot {σ : E →+* E} {n : ℕ} {C : HermitianCode σ n}
    (hC : C ≠ ⊥) : minRankDist C ≤ n := by
  obtain ⟨A, _, _, hr⟩ := exists_eq_minRankDist_of_ne_bot hC
  rw [← hr]
  simpa using Matrix.rank_le_width A.1

/-- For a finite field `E` with quadratic involution `σ`, the cardinality of `C` is
`q ^ Module.finrank K C`. -/
theorem natCard_hermitianCode [Finite E] {σ : E →+* E} {n : ℕ} (C : HermitianCode σ n) :
    Nat.card C = Matrix.fixedFieldCard σ ^
      Module.finrank (σ.eqLocusField (RingHom.id E)) C :=
  Module.natCard_eq_pow_finrank

section SingletonBoundHelpers

private lemma neg_natCast_pow_ne_one_rat {q : ℕ} (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) :
    (-(q : ℚ)) ^ k ≠ 1 := by
  have h2 : (2 : ℚ) ≤ (q : ℚ) ^ k := by
    exact_mod_cast le_trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hk)
      (Nat.pow_le_pow_left hq k)
  rw [neg_eq_neg_one_mul (q : ℚ), mul_pow]
  rcases neg_one_pow_eq_or ℚ k with h | h <;> rw [h] <;> linarith

private lemma qBinom_neg_ne_zero {q : ℕ} (hq : 2 ≤ q) {n k : ℕ} (hkn : k ≤ n) :
    qBinom (-(q : ℚ)) n k ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := qBinom_mul_pow_sub_one_ring (-(q : ℚ)) n k
    have hne1 : (-(q : ℚ)) ^ (n - k) - 1 ≠ 0 :=
      sub_ne_zero.mpr (neg_natCast_pow_ne_one_rat hq (by omega))
    have hne2 : (-(q : ℚ)) ^ (k + 1) - 1 ≠ 0 :=
      sub_ne_zero.mpr (neg_natCast_pow_ne_one_rat hq (by omega))
    intro h0
    rw [h0, zero_mul] at hstep
    exact mul_ne_zero (ih (Nat.le_of_succ_le hkn)) hne1 hstep.symm

private lemma qBinom_neg_succ_mul {q m l : ℕ} (hl1 : 1 ≤ l) (hlm : l ≤ m) :
    qBinom (-(q : ℚ)) (m + 1) l * ((-(q : ℚ)) ^ (m - l + 1) - 1) =
      qBinom (-(q : ℚ)) m l * ((-(q : ℚ)) ^ (m + 1) - 1) := by
  obtain ⟨l', hl'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl1)
  rw [Nat.succ_eq_add_one] at hl'
  subst hl'
  have hdual := qBinom_succ_succ_dual (-(q : ℚ)) m l'
  have hstep := qBinom_mul_pow_sub_one_ring (-(q : ℚ)) m l'
  have hm_sub : m - (l' + 1) + 1 = m - l' := by omega
  rw [hm_sub, hdual, add_mul, mul_assoc, ← hstep]
  have hexp : (-(q : ℚ)) ^ (m - l') * (-(q : ℚ)) ^ (l' + 1) = (-(q : ℚ)) ^ (m + 1) := by
    rw [← pow_add, (by omega : (m - l') + (l' + 1) = m + 1)]
  rw [← hexp]
  ring

private noncomputable def macWilliamsSum (q : ℚ) (m n j : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (m + 1),
    (qBinom (-q) m k / qBinom (-q) n k) * AssociationScheme.hermitianP q n k j

private lemma macWilliamsSum_step_coeff_interior {q m n l : ℕ} (hq : 2 ≤ q) (hm : m + 1 ≤ n)
    (hl1 : 1 ≤ l) (hle_m : l ≤ m) :
    (qBinom (-(q : ℚ)) m (l - 1) / qBinom (-(q : ℚ)) n (l - 1)) *
        AssociationScheme.hermitianC (q : ℚ) l +
      (qBinom (-(q : ℚ)) m l / qBinom (-(q : ℚ)) n l) *
        AssociationScheme.hermitianA (q : ℚ) n l +
      (qBinom (-(q : ℚ)) m (l + 1) / qBinom (-(q : ℚ)) n (l + 1)) *
        AssociationScheme.hermitianB (q : ℚ) n l =
    ((-(q : ℚ)) ^ m * ((-(q : ℚ)) ^ (n - m) - 1) / (-(q : ℚ) - 1)) *
      (qBinom (-(q : ℚ)) (m + 1) l / qBinom (-(q : ℚ)) n l) +
    ((1 - (-(q : ℚ)) ^ (m + n)) / (-(q : ℚ) - 1)) *
      (qBinom (-(q : ℚ)) m l / qBinom (-(q : ℚ)) n l) := by
  let r : ℚ := -(q : ℚ)
  let w : ℕ → ℕ → ℚ := fun a k ↦ qBinom r a k / qBinom r n k
  change w m (l - 1) * AssociationScheme.hermitianC (q : ℚ) l +
      w m l * AssociationScheme.hermitianA (q : ℚ) n l +
      w m (l + 1) * AssociationScheme.hermitianB (q : ℚ) n l =
    (r ^ m * (r ^ (n - m) - 1) / (r - 1)) * w (m + 1) l +
      ((1 - r ^ (m + n)) / (r - 1)) * w m l
  have hr_ne : r ≠ 0 := by
    have : (2 : ℚ) ≤ q := by exact_mod_cast hq
    linarith
  have hr1 : r - 1 ≠ 0 :=
    sub_ne_zero.mpr (by simpa [r] using neg_natCast_pow_ne_one_rat hq (le_refl 1))
  have hq_eq : (q : ℚ) = -r := by rw [neg_neg]
  have hwnl : qBinom r n l ≠ 0 := qBinom_neg_ne_zero hq (by omega)
  have hrl : r ^ l - 1 ≠ 0 := sub_ne_zero.mpr (neg_natCast_pow_ne_one_rat hq hl1)
  have hrl1 : r ^ (l + 1) - 1 ≠ 0 :=
    sub_ne_zero.mpr (neg_natCast_pow_ne_one_rat hq (Nat.succ_pos l))
  have hrml1 : r ^ (m - l + 1) - 1 ≠ 0 :=
    sub_ne_zero.mpr (neg_natCast_pow_ne_one_rat hq (by omega))
  have hrnl : r ^ (n - l) - 1 ≠ 0 :=
    sub_ne_zero.mpr (neg_natCast_pow_ne_one_rat hq (by omega))
  have hstep_m1 : qBinom r m l * (r ^ l - 1) =
      qBinom r m (l - 1) * (r ^ (m - l + 1) - 1) := by
    have h := qBinom_mul_pow_sub_one_ring r m (l - 1)
    rwa [Nat.sub_add_cancel hl1, (by omega : m - (l - 1) = m - l + 1)] at h
  have hstep_n1 : qBinom r n l * (r ^ l - 1) =
      qBinom r n (l - 1) * (r ^ (n - l + 1) - 1) := by
    have h := qBinom_mul_pow_sub_one_ring r n (l - 1)
    rwa [Nat.sub_add_cancel hl1, (by omega : n - (l - 1) = n - l + 1)] at h
  have hstep_m2 : qBinom r m (l + 1) * (r ^ (l + 1) - 1) =
      qBinom r m l * (r ^ (m - l) - 1) := qBinom_mul_pow_sub_one_ring r m l
  have hstep_n2 : qBinom r n (l + 1) * (r ^ (l + 1) - 1) =
      qBinom r n l * (r ^ (n - l) - 1) := qBinom_mul_pow_sub_one_ring r n l
  have hstep_ml : qBinom r (m + 1) l * (r ^ (m - l + 1) - 1) =
      qBinom r m l * (r ^ (m + 1) - 1) := qBinom_neg_succ_mul hl1 hle_m
  have hw_prev : w m (l - 1) =
      w m l * ((r ^ (n - l + 1) - 1) / (r ^ (m - l + 1) - 1)) := by
    have hwnl1 : qBinom r n (l - 1) ≠ 0 := qBinom_neg_ne_zero hq (by omega)
    simp only [w]
    rw [eq_div_of_mul_eq hrml1 hstep_m1.symm, eq_div_of_mul_eq
      (sub_ne_zero.mpr (neg_natCast_pow_ne_one_rat hq (by omega))) hstep_n1.symm]
    field_simp [hwnl, hrl, hrml1]
    rfl
  have hw_next : w m (l + 1) =
      w m l * ((r ^ (m - l) - 1) / (r ^ (n - l) - 1)) := by
    have hwnl1 : qBinom r n (l + 1) ≠ 0 := qBinom_neg_ne_zero hq (by omega)
    simp only [w]
    rw [eq_div_of_mul_eq hrl1 hstep_m2, eq_div_of_mul_eq hrl1 hstep_n2]
    field_simp [hwnl, hrl1, hrnl]
  have hw_up : w (m + 1) l =
      w m l * ((r ^ (m + 1) - 1) / (r ^ (m - l + 1) - 1)) := by
    simp only [w]
    rw [eq_div_of_mul_eq hrml1 hstep_ml]
    ring
  rw [hw_prev, hw_next, hw_up]
  simp only [AssociationScheme.hermitianC_def, AssociationScheme.hermitianA_def,
    AssociationScheme.hermitianB_def, mul_zero, pow_zero]
  have hq2n : (q : ℚ) ^ (2 * n) = r ^ (2 * n) := by
    rw [hq_eq, Even.neg_pow (even_two_mul n)]
  have hq2l : (q : ℚ) ^ (2 * l) = r ^ (2 * l) := by
    rw [hq_eq, Even.neg_pow (even_two_mul l)]
  have hq1 : (q : ℚ) + 1 = 1 - r := by rw [hq_eq]; ring
  have h1r : 1 - r ≠ 0 := fun h ↦ hr1 (by linarith)
  rw [show -(q : ℚ) = r from rfl, hq2n, hq2l, hq1]
  set A : ℚ := r ^ l
  set B : ℚ := r ^ m
  set C : ℚ := r ^ n
  have hA : A ≠ 0 := pow_ne_zero l hr_ne
  have hB : B ≠ 0 := pow_ne_zero m hr_ne
  have hC : C ≠ 0 := pow_ne_zero n hr_ne
  have hr_nl1 : r ^ (n - l + 1) = r * C / A :=
    eq_div_of_mul_eq hA (by rw [← pow_add, (by omega : n - l + 1 + l = n + 1), pow_succ'])
  have hr_ml1 : r ^ (m - l + 1) = r * B / A :=
    eq_div_of_mul_eq hA (by rw [← pow_add, (by omega : m - l + 1 + l = m + 1), pow_succ'])
  have hr_l1 : r ^ (l - 1) = A / r :=
    eq_div_of_mul_eq hr_ne (by rw [← pow_succ, Nat.sub_add_cancel hl1])
  have hr_2n : r ^ (2 * n) = C * C := by rw [← pow_add, two_mul]
  have hr_2l : r ^ (2 * l) = A * A := by rw [← pow_add, two_mul]
  have hr_ml : r ^ (m - l) = B / A :=
    eq_div_of_mul_eq hA (by rw [← pow_add, Nat.sub_add_cancel hle_m])
  have hr_nl : r ^ (n - l) = C / A :=
    eq_div_of_mul_eq hA (by rw [← pow_add, Nat.sub_add_cancel (by omega)])
  have hr_nm : r ^ (n - m) = C / B :=
    eq_div_of_mul_eq hB (by rw [← pow_add, Nat.sub_add_cancel (by omega)])
  have hr_m1 : r ^ (m + 1) = r * B := pow_succ' r m
  have hr_mn : r ^ (m + n) = B * C := pow_add r m n
  have hden1' : r * B - A ≠ 0 := by
    have h : r * B - A = A * (r ^ (m - l + 1) - 1) := by rw [hr_ml1]; field_simp [hA]
    rw [h]
    exact mul_ne_zero hA hrml1
  have hden2' : C - A ≠ 0 := by
    have h : C - A = A * (r ^ (n - l) - 1) := by rw [hr_nl]; field_simp [hA]
    rw [h]
    exact mul_ne_zero hA hrnl
  have hdiv1 : r * B / A - 1 = (r * B - A) / A := by field_simp [hA]
  have hdiv2 : C / A - 1 = (C - A) / A := by field_simp [hA]
  rw [hr_nl1, hr_ml1, hr_l1, hr_2n, hr_2l, hr_ml, hr_nl, hr_nm, hr_m1, hr_mn, hdiv1, hdiv2]
  field_simp [hr_ne, hr1, h1r, hA, hB, hC, hden1', hden2']
  ring

private lemma macWilliamsSum_step_coeff {q m n l : ℕ} (hq : 2 ≤ q) (hm : m + 1 ≤ n)
    (hlm : l ≤ m + 1) :
    (if l = 0 then 0 else
      (qBinom (-(q : ℚ)) m (l - 1) / qBinom (-(q : ℚ)) n (l - 1)) *
        AssociationScheme.hermitianC (q : ℚ) l) +
      (qBinom (-(q : ℚ)) m l / qBinom (-(q : ℚ)) n l) *
        AssociationScheme.hermitianA (q : ℚ) n l +
      (qBinom (-(q : ℚ)) m (l + 1) / qBinom (-(q : ℚ)) n (l + 1)) *
        AssociationScheme.hermitianB (q : ℚ) n l =
    ((-(q : ℚ)) ^ m * ((-(q : ℚ)) ^ (n - m) - 1) / (-(q : ℚ) - 1)) *
      (qBinom (-(q : ℚ)) (m + 1) l / qBinom (-(q : ℚ)) n l) +
    ((1 - (-(q : ℚ)) ^ (m + n)) / (-(q : ℚ) - 1)) *
      (qBinom (-(q : ℚ)) m l / qBinom (-(q : ℚ)) n l) := by
  rcases eq_or_ne l 0 with rfl | hl0
  · let r : ℚ := -(q : ℚ)
    let w : ℕ → ℕ → ℚ := fun a k ↦ qBinom r a k / qBinom r n k
    change (if (0 : ℕ) = 0 then 0 else w m (0 - 1) * AssociationScheme.hermitianC (q : ℚ) 0) +
        w m 0 * AssociationScheme.hermitianA (q : ℚ) n 0 +
        w m (0 + 1) * AssociationScheme.hermitianB (q : ℚ) n 0 =
      (r ^ m * (r ^ (n - m) - 1) / (r - 1)) * w (m + 1) 0 +
        ((1 - r ^ (m + n)) / (r - 1)) * w m 0
    have hr1 : r - 1 ≠ 0 :=
      sub_ne_zero.mpr (by simpa [r] using neg_natCast_pow_ne_one_rat hq (le_refl 1))
    have hq_eq : (q : ℚ) = -r := by rw [neg_neg]
    have hwn1 : qBinom r n 1 * (r - 1) = r ^ n - 1 := by
      simpa using qBinom_mul_pow_sub_one_ring r n 0
    have hwm1' : qBinom r m 1 * (r - 1) = r ^ m - 1 := by
      simpa using qBinom_mul_pow_sub_one_ring r m 0
    have hn1_ne : qBinom r n 1 ≠ 0 := qBinom_neg_ne_zero hq (by omega)
    have h2n : (q : ℚ) ^ (2 * n) = r ^ (2 * n) := by
      rw [hq_eq, Even.neg_pow (even_two_mul n)]
    have hq1 : (q : ℚ) + 1 = 1 - r := by rw [hq_eq]; ring
    have h1r : 1 - r ≠ 0 := fun h ↦ hr1 (by linarith)
    simp only [↓reduceIte, zero_add, AssociationScheme.hermitianA_zero, mul_zero,
      AssociationScheme.hermitianB_def, pow_zero, h2n, hq1, w, qBinom_zero_right, div_one]
    have hwm1_eq : qBinom r m 1 = (r ^ m - 1) / (r - 1) := eq_div_of_mul_eq hr1 hwm1'
    have hwn1_eq : qBinom r n 1 = (r ^ n - 1) / (r - 1) := eq_div_of_mul_eq hr1 hwn1
    have hrn_ne : r ^ n - 1 ≠ 0 := sub_ne_zero.mpr (neg_natCast_pow_ne_one_rat hq (by omega))
    rw [hwm1_eq, hwn1_eq]
    have hexp : r ^ (2 * n) - 1 = (r ^ n - 1) * (r ^ n + 1) := by
      rw [mul_comm 2 n, pow_mul]; ring
    have hexp2 : r ^ m * (r ^ (n - m) - 1) = r ^ n - r ^ m := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hexp, hexp2]
    field_simp [hr1, h1r, hrn_ne]
    ring
  · have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl0
    simp only [hl0, ↓reduceIte]
    rcases eq_or_lt_of_le hlm with rfl | hlt
    · let r : ℚ := -(q : ℚ)
      let w : ℕ → ℕ → ℚ := fun a k ↦ qBinom r a k / qBinom r n k
      change w m (m + 1 - 1) * AssociationScheme.hermitianC (q : ℚ) (m + 1) +
          w m (m + 1) * AssociationScheme.hermitianA (q : ℚ) n (m + 1) +
          w m (m + 1 + 1) * AssociationScheme.hermitianB (q : ℚ) n (m + 1) =
        (r ^ m * (r ^ (n - m) - 1) / (r - 1)) * w (m + 1) (m + 1) +
          ((1 - r ^ (m + n)) / (r - 1)) * w m (m + 1)
      have hr1 : r - 1 ≠ 0 :=
        sub_ne_zero.mpr (by simpa [r] using neg_natCast_pow_ne_one_rat hq (le_refl 1))
      have hwm1 : w m (m + 1) = 0 := by
        simp [w, qBinom_eq_zero_of_lt r (Nat.lt_succ_self m)]
      have hwm2 : w m (m + 2) = 0 := by
        simp [w, qBinom_eq_zero_of_lt r (by omega : m < m + 2)]
      have hwnm : qBinom r n m ≠ 0 := qBinom_neg_ne_zero hq (by omega)
      have hwnm1 : qBinom r n (m + 1) ≠ 0 := qBinom_neg_ne_zero hq hm
      have hstep : qBinom r n (m + 1) * (r ^ (m + 1) - 1) =
          qBinom r n m * (r ^ (n - m) - 1) := qBinom_mul_pow_sub_one_ring r n m
      have hrm1 : r ^ (m + 1) - 1 ≠ 0 :=
        sub_ne_zero.mpr (neg_natCast_pow_ne_one_rat hq (Nat.succ_pos m))
      have hrnm : r ^ (n - m) - 1 ≠ 0 :=
        sub_ne_zero.mpr (neg_natCast_pow_ne_one_rat hq (by omega))
      have hwn_ratio : qBinom r n (m + 1) =
          qBinom r n m * (r ^ (n - m) - 1) / (r ^ (m + 1) - 1) :=
        eq_div_of_mul_eq hrm1 hstep
      simp only [w, hwm1, hwm2, zero_mul, add_zero, Nat.add_sub_cancel,
        qBinom_self, AssociationScheme.hermitianC_def]
      rw [show -(q : ℚ) = r from rfl, hwn_ratio]
      field_simp [hr1, hwnm, hrm1, hrnm]
      ring
    · exact macWilliamsSum_step_coeff_interior hq hm hl1 (Nat.lt_succ_iff.mp hlt)

private lemma macWilliamsSum_step {q m n j : ℕ} (hq : 2 ≤ q) (hm : m + 1 ≤ n) :
    AssociationScheme.hermitianP1 (q : ℚ) n j * macWilliamsSum (q : ℚ) m n j =
      ((-(q : ℚ)) ^ m * ((-(q : ℚ)) ^ (n - m) - 1) / (-(q : ℚ) - 1)) *
          macWilliamsSum (q : ℚ) (m + 1) n j +
        ((1 - (-(q : ℚ)) ^ (m + n)) / (-(q : ℚ) - 1)) *
          macWilliamsSum (q : ℚ) m n j := by
  let r : ℚ := -(q : ℚ)
  let w : ℕ → ℕ → ℚ := fun a k ↦ qBinom r a k / qBinom r n k
  let P : ℕ → ℚ := fun k ↦ AssociationScheme.hermitianP (q : ℚ) n k j
  let bPrev : ℕ → ℚ := fun k ↦ if k = 0 then 0 else AssociationScheme.hermitianB (q : ℚ) n (k - 1)
  have hwm1 : w m (m + 1) = 0 := by
    simp [w, qBinom_eq_zero_of_lt r (Nat.lt_succ_self m)]
  have hwm2 : w m (m + 2) = 0 := by
    simp [w, qBinom_eq_zero_of_lt r (by omega : m < m + 2)]
  have hrec : ∀ k : ℕ, AssociationScheme.hermitianP1 (q : ℚ) n j * P k =
      AssociationScheme.hermitianC (q : ℚ) (k + 1) * P (k + 1) +
      AssociationScheme.hermitianA (q : ℚ) n k * P k +
      bPrev k * P (k - 1) := by
    intro k
    rcases k with _ | k
    · have hq1 : (q : ℚ) ≠ -1 := by
        have : (2 : ℚ) ≤ q := by exact_mod_cast hq
        linarith
      simp [P, bPrev, AssociationScheme.hermitianC_one hq1]
    · simp only [P, bPrev, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      exact AssociationScheme.hermitianP1_mul_hermitianP hq (Nat.succ_pos k)
  have hL : AssociationScheme.hermitianP1 (q : ℚ) n j * macWilliamsSum (q : ℚ) m n j =
      ∑ l ∈ Finset.range (m + 2),
        ((if l = 0 then 0 else w m (l - 1) * AssociationScheme.hermitianC (q : ℚ) l) +
          w m l * AssociationScheme.hermitianA (q : ℚ) n l +
          w m (l + 1) * AssociationScheme.hermitianB (q : ℚ) n l) * P l := by
    rw [macWilliamsSum, Finset.mul_sum]
    have hmul : ∀ k ∈ Finset.range (m + 1),
        AssociationScheme.hermitianP1 (q : ℚ) n j * (w m k * P k) =
          w m k * AssociationScheme.hermitianC (q : ℚ) (k + 1) * P (k + 1) +
          w m k * AssociationScheme.hermitianA (q : ℚ) n k * P k +
          w m k * bPrev k * P (k - 1) := fun k _ ↦ by
      rw [mul_left_comm, hrec k]
      ring
    rw [Finset.sum_congr rfl hmul, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hS1 : (∑ k ∈ Finset.range (m + 1),
          w m k * AssociationScheme.hermitianC (q : ℚ) (k + 1) * P (k + 1)) =
        ∑ l ∈ Finset.range (m + 2),
          (if l = 0 then 0 else w m (l - 1) * AssociationScheme.hermitianC (q : ℚ) l) * P l := by
      symm
      rw [Finset.sum_range_succ']
      simp
    have hS2 :
        (∑ k ∈ Finset.range (m + 1), w m k * AssociationScheme.hermitianA (q : ℚ) n k * P k) =
        ∑ l ∈ Finset.range (m + 2),
          w m l * AssociationScheme.hermitianA (q : ℚ) n l * P l := by
      symm
      rw [Finset.sum_range_succ, hwm1, zero_mul, zero_mul, add_zero]
    have hS3 : (∑ k ∈ Finset.range (m + 1), w m k * bPrev k * P (k - 1)) =
        ∑ l ∈ Finset.range (m + 2),
          w m (l + 1) * AssociationScheme.hermitianB (q : ℚ) n l * P l := by
      rw [Finset.sum_range_succ']
      have h0 : w m 0 * bPrev 0 * P (0 - 1) = 0 := by simp [bPrev]
      rw [h0, add_zero]
      have hsub : (∑ k ∈ Finset.range m,
            w m (k + 1) * bPrev (k + 1) * P (k + 1 - 1)) =
          ∑ l ∈ Finset.range m, w m (l + 1) * AssociationScheme.hermitianB (q : ℚ) n l * P l :=
        Finset.sum_congr rfl fun k _ ↦ by simp [bPrev]
      rw [hsub, Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ m, hwm1, hwm2,
        zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero]
    rw [hS1, hS2, hS3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hR : (r ^ m * (r ^ (n - m) - 1) / (r - 1)) * macWilliamsSum (q : ℚ) (m + 1) n j +
        ((1 - r ^ (m + n)) / (r - 1)) * macWilliamsSum (q : ℚ) m n j =
      ∑ l ∈ Finset.range (m + 2),
        ((r ^ m * (r ^ (n - m) - 1) / (r - 1)) * w (m + 1) l +
          ((1 - r ^ (m + n)) / (r - 1)) * w m l) * P l := by
    rw [macWilliamsSum, macWilliamsSum, Finset.mul_sum, Finset.mul_sum]
    have hS4 : (∑ k ∈ Finset.range (m + 1), ((1 - r ^ (m + n)) / (r - 1)) * (w m k * P k)) =
        ∑ l ∈ Finset.range (m + 2), ((1 - r ^ (m + n)) / (r - 1)) * (w m l * P l) := by
      symm
      rw [Finset.sum_range_succ, hwm1, zero_mul, mul_zero, add_zero]
    rw [hS4, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hL, hR]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [macWilliamsSum_step_coeff hq hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]

private lemma macWilliamsSum_eq_prod {q m n j : ℕ} (hq : 2 ≤ q) (hm : m ≤ n) (hj : j ≤ n) :
    macWilliamsSum (q : ℚ) m n j =
      (-(q : ℚ)) ^ (n * m) *
        ∏ s ∈ Finset.range m,
          ((-(q : ℚ)) ^ ((n : ℤ) - s - j) - 1) / (1 - (-(q : ℚ)) ^ (n - s)) := by
  induction m with
  | zero =>
    simp [macWilliamsSum]
  | succ m ih =>
    have hstep := macWilliamsSum_step hq (j := j) hm
    rw [ih (Nat.le_of_succ_le hm)] at hstep
    have hr_ne : -(q : ℚ) ≠ 0 := by
      have : (2 : ℚ) ≤ q := by exact_mod_cast hq
      linarith
    have hr1 : -(q : ℚ) - 1 ≠ 0 := by
      have h1 := neg_natCast_pow_ne_one_rat hq (le_refl 1)
      rw [pow_one] at h1
      exact sub_ne_zero.mpr h1
    have hden_ne : (1 : ℚ) - (-(q : ℚ)) ^ (n - m) ≠ 0 := by
      have h1 := neg_natCast_pow_ne_one_rat hq (by omega : 1 ≤ n - m)
      exact fun h ↦ h1 (by linarith)
    have halpha_ne : (-(q : ℚ)) ^ m * ((-(q : ℚ)) ^ (n - m) - 1) / (-(q : ℚ) - 1) ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero m hr_ne)
        (sub_ne_zero.mpr (neg_natCast_pow_ne_one_rat hq (by omega)))) hr1
    have hcoeff :
        (AssociationScheme.hermitianP1 (q : ℚ) n j -
          (1 - (-(q : ℚ)) ^ (m + n)) / (-(q : ℚ) - 1)) /
        ((-(q : ℚ)) ^ m * ((-(q : ℚ)) ^ (n - m) - 1) / (-(q : ℚ) - 1)) =
        (-(q : ℚ)) ^ n *
          ((-(q : ℚ)) ^ ((n : ℤ) - m - j) - 1) / (1 - (-(q : ℚ)) ^ (n - m)) := by
      have hq1 : (q : ℚ) + 1 = 1 - (-(q : ℚ)) := by ring
      rw [AssociationScheme.hermitianP1_def, hq1]
      have haux : ∀ r : ℚ, r ≠ 0 → r - 1 ≠ 0 → 1 - r ^ (n - m) ≠ 0 →
          ((r ^ (2 * n - j) - 1) / (1 - r) - (1 - r ^ (m + n)) / (r - 1)) /
            (r ^ m * (r ^ (n - m) - 1) / (r - 1)) =
          r ^ n * (r ^ ((n : ℤ) - m - j) - 1) / (1 - r ^ (n - m)) := by
        intro r hr0 hr1' hden'
        have h1r' : 1 - r ≠ 0 := fun h ↦ hr1' (by linarith)
        have hden2' : r ^ (n - m) - 1 ≠ 0 := fun h ↦ hden' (by linarith)
        have hr_zpow : r ^ ((n : ℤ) - m - j) = r ^ (n - j) / r ^ m := by
          apply eq_div_of_mul_eq (pow_ne_zero m hr0)
          rw [← zpow_natCast r (n - j), ← zpow_natCast r m, ← zpow_add₀ hr0]
          congr 1
          omega
        have hr_mn : r ^ (m + n) = r ^ m * r ^ n := pow_add r m n
        have hr_2nj : r ^ (2 * n - j) = r ^ n * r ^ (n - j) := by
          rw [← pow_add, (by omega : n + (n - j) = 2 * n - j)]
        rw [hr_zpow, hr_mn, hr_2nj]
        field_simp [hr0, hr1', h1r', hden', hden2', pow_ne_zero m hr0]
        ring
      exact haux (-(q : ℚ)) hr_ne hr1 hden_ne
    have hsolve : ∀ a x α y β : ℚ, a * x = α * y + β * x → α ≠ 0 →
        y = ((a - β) / α) * x := by
      intro a x α y β heq hα
      apply mul_left_cancel₀ hα
      rw [← mul_assoc, mul_div_cancel₀ _ hα]
      linear_combination -heq
    have hms : macWilliamsSum (q : ℚ) (m + 1) n j =
        ((-(q : ℚ)) ^ n *
          ((-(q : ℚ)) ^ ((n : ℤ) - m - j) - 1) / (1 - (-(q : ℚ)) ^ (n - m))) *
        ((-(q : ℚ)) ^ (n * m) *
          ∏ s ∈ Finset.range m,
            ((-(q : ℚ)) ^ ((n : ℤ) - s - j) - 1) / (1 - (-(q : ℚ)) ^ (n - s))) := by
      rw [← hcoeff]
      exact hsolve _ _ _ _ _ hstep halpha_ne
    rw [hms, Finset.prod_range_succ, mul_add n m 1, mul_one, pow_add]
    ring

private lemma macWilliamsSum_eq_zero_of_le {q m n j : ℕ} (hq : 2 ≤ q) (hm : m ≤ n)
    (hjn : j ≤ n) (hmj : n - m < j) :
    macWilliamsSum (q : ℚ) m n j = 0 := by
  rw [macWilliamsSum_eq_prod hq hm hjn, mul_eq_zero]
  right
  refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : n - j < m)) ?_
  have hz : (n : ℤ) - ((n - j : ℕ) : ℤ) - (j : ℤ) = 0 := by omega
  simp [hz]

private lemma macWilliamsSum_zero_right {q m n : ℕ} (hq : 2 ≤ q) (hm : m ≤ n) :
    macWilliamsSum (q : ℚ) m n 0 = (-1 : ℚ) ^ ((n + 1) * m) * (q : ℚ) ^ (n * m) := by
  rw [macWilliamsSum_eq_prod hq hm (Nat.zero_le n)]
  have hprod : (∏ s ∈ Finset.range m,
        ((-(q : ℚ)) ^ ((n : ℤ) - s - (0 : ℕ)) - 1) / (1 - (-(q : ℚ)) ^ (n - s))) =
      (-1 : ℚ) ^ m := by
    have hterm : ∀ s ∈ Finset.range m,
        ((-(q : ℚ)) ^ ((n : ℤ) - s - (0 : ℕ)) - 1) / (1 - (-(q : ℚ)) ^ (n - s)) = -1 := by
      intro s hs
      have hsm : s < m := Finset.mem_range.mp hs
      have hns : 1 ≤ n - s := by omega
      have hne : (1 : ℚ) - (-(q : ℚ)) ^ (n - s) ≠ 0 :=
        fun h ↦ neg_natCast_pow_ne_one_rat hq hns (by linarith)
      have hz : ((n : ℤ) - s - (0 : ℕ)) = ((n - s : ℕ) : ℤ) := by omega
      rw [hz, zpow_natCast]
      field_simp [hne]
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  rw [hprod, neg_eq_neg_one_mul (q : ℚ), mul_pow]
  have hsign : (-1 : ℚ) ^ (n * m) * (q : ℚ) ^ (n * m) * (-1 : ℚ) ^ m =
      (-1 : ℚ) ^ ((n + 1) * m) * (q : ℚ) ^ (n * m) := by
    rw [mul_right_comm _ ((q : ℚ) ^ (n * m)), ← pow_add, (by ring : n * m + m = (n + 1) * m)]
  exact hsign

private lemma int_isCoprime_one_sub_neg_pow (q k : ℕ) (hk : 1 ≤ k) :
    IsCoprime (1 - (-(q : ℤ)) ^ k) (q : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  refine ⟨1, -((-(q : ℤ)) ^ k), ?_⟩
  rw [pow_succ]
  ring

private lemma qBinom_neg_eq_prod {q n k : ℕ} (hq : 2 ≤ q) (hkn : k ≤ n) :
    qBinom (-(q : ℚ)) n k =
      (∏ s ∈ Finset.range k, ((-(q : ℚ)) ^ (n - s) - 1)) /
        (∏ s ∈ Finset.range k, ((-(q : ℚ)) ^ (s + 1) - 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec := ih (Nat.le_of_succ_le hkn)
    have hstep := qBinom_mul_pow_sub_one_ring (-(q : ℚ)) n k
    have hden_ne : (-(q : ℚ)) ^ (k + 1) - 1 ≠ 0 :=
      sub_ne_zero.mpr (neg_natCast_pow_ne_one_rat hq (Nat.succ_pos k))
    have hprod_ne : (∏ s ∈ Finset.range k, ((-(q : ℚ)) ^ (s + 1) - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ ↦
        sub_ne_zero.mpr (neg_natCast_pow_ne_one_rat hq (Nat.succ_pos s))
    have hsucc : qBinom (-(q : ℚ)) n (k + 1) =
        qBinom (-(q : ℚ)) n k * ((-(q : ℚ)) ^ (n - k) - 1) / ((-(q : ℚ)) ^ (k + 1) - 1) :=
      eq_div_of_mul_eq hden_ne hstep
    rw [hsucc, hrec, Finset.prod_range_succ, Finset.prod_range_succ]
    field_simp [hden_ne, hprod_ne]

private lemma int_qBinom_ratio_mul_denom {q m n k : ℕ} (hq : 2 ≤ q) (hkm : k ≤ m) (hmn : m ≤ n) :
    ∃ c : ℤ, (c : ℚ) =
      (∏ s ∈ Finset.range m, (1 - (-(q : ℤ)) ^ (n - s)) : ℤ) *
        (qBinom (-(q : ℚ)) m k / qBinom (-(q : ℚ)) n k) := by
  let D : ℤ := ∏ s ∈ Finset.range m, (1 - (-(q : ℤ)) ^ (n - s))
  let R : ℤ := ∏ s ∈ Finset.Ico k m, (1 - (-(q : ℤ)) ^ (n - s))
  let Num : ℤ := ∏ s ∈ Finset.range k, (1 - (-(q : ℤ)) ^ (s + 1))
  refine ⟨qBinom (-(q : ℤ)) m k * R * Num, ?_⟩
  have hD_split : D = (∏ s ∈ Finset.range k, (1 - (-(q : ℤ)) ^ (n - s))) * R := by
    simpa [D, R, Nat.zero_add] using
      (Finset.prod_range_mul_prod_Ico (fun s ↦ 1 - (-(q : ℤ)) ^ (n - s)) hkm).symm
  have hqbn_prod := qBinom_neg_eq_prod hq (hkm.trans hmn)
  have hqbm_cast : ((qBinom (-(q : ℤ)) m k : ℤ) : ℚ) = qBinom (-(q : ℚ)) m k := by
    have hmap := RingHom.map_qBinom (Int.castRingHom ℚ) (-(q : ℤ)) m k
    simpa only [eq_intCast, Int.cast_neg, Int.cast_natCast] using hmap
  have hsign_prod :
      (∏ s ∈ Finset.range k, ((1 : ℚ) - (-(q : ℚ)) ^ (n - s))) *
        (∏ s ∈ Finset.range k, ((-(q : ℚ)) ^ (s + 1) - 1)) =
      (∏ s ∈ Finset.range k, ((-(q : ℚ)) ^ (n - s) - 1)) *
        (∏ s ∈ Finset.range k, ((1 : ℚ) - (-(q : ℚ)) ^ (s + 1))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    ring
  have hnum_ne : (∏ s ∈ Finset.range k, ((-(q : ℚ)) ^ (n - s) - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s hs ↦
      sub_ne_zero.mpr (neg_natCast_pow_ne_one_rat hq
        (by have := Finset.mem_range.mp hs; omega))
  have hD_cast : (∏ x ∈ Finset.range m, ((1 : ℚ) - (-(q : ℚ)) ^ (n - x))) =
      (∏ s ∈ Finset.range k, ((1 : ℚ) - (-(q : ℚ)) ^ (n - s))) * (R : ℚ) := by
    exact_mod_cast hD_split
  have hNum_cast : (Num : ℚ) =
      ∏ s ∈ Finset.range k, ((1 : ℚ) - (-(q : ℚ)) ^ (s + 1)) := by
    dsimp only [Num]
    push_cast
    rfl
  push_cast
  change ((qBinom (-(q : ℤ)) m k : ℤ) : ℚ) * (R : ℚ) * (Num : ℚ) =
    (∏ x ∈ Finset.range m, ((1 : ℚ) - (-(q : ℚ)) ^ (n - x))) *
      (qBinom (-(q : ℚ)) m k / qBinom (-(q : ℚ)) n k)
  rw [hqbm_cast, hD_cast, hNum_cast, hqbn_prod, div_div_eq_mul_div]
  set A : ℚ := ∏ s ∈ Finset.range k, ((1 : ℚ) - (-(q : ℚ)) ^ (n - s))
  set B : ℚ := (R : ℚ)
  set C : ℚ := ∏ s ∈ Finset.range k, ((-(q : ℚ)) ^ (n - s) - 1)
  set E : ℚ := ∏ s ∈ Finset.range k, ((-(q : ℚ)) ^ (s + 1) - 1)
  set F : ℚ := ∏ s ∈ Finset.range k, ((1 : ℚ) - (-(q : ℚ)) ^ (s + 1))
  set M : ℚ := qBinom (-(q : ℚ)) m k
  have hAE : A * E = C * F := hsign_prod
  have hC : C ≠ 0 := hnum_ne
  calc M * B * F
      = (C * (M * B * F)) / C := (mul_div_cancel_left₀ _ hC).symm
    _ = ((C * F) * M * B) / C := by ring
    _ = ((A * E) * M * B) / C := by rw [hAE]
    _ = (A * B) * (M * E / C) := by ring

end SingletonBoundHelpers

private lemma sum_hermitianRankCharSum_eq [Finite E] {σ : E →+* E} {n : ℕ}
    (U : AddSubgroup (Matrix.hermitianAddSubgroup σ (Fin n))) [Fintype U] (k : ℕ) :
    (∑ Y : U, AssociationScheme.hermitianRankCharSum k Y.1) =
      (Nat.card U : ℂ) *
        (Nat.card {X : Matrix.hermitianAddSubgroup σ (Fin n) //
          X.1.rank = k ∧ ∀ Y ∈ U, AssociationScheme.hermitianTraceBichar X Y = 1} : ℂ) := by
  classical
  let H := Matrix.hermitianAddSubgroup σ (Fin n)
  let _ : Fintype H := Fintype.ofFinite H
  simp_rw [AssociationScheme.hermitianRankCharSum_eq_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ X ∈ Finset.univ.filter (fun X : H ↦ X.1.rank = k),
      (∑ Y : U, AssociationScheme.hermitianTraceBichar X Y.1) =
        (Nat.card U : ℂ) *
          (if ∀ Y ∈ U, AssociationScheme.hermitianTraceBichar X Y = 1
            then (1 : ℂ) else 0) := by
    intro X _
    let ψ : AddChar H ℂ :=
      { toFun := fun Y ↦ AssociationScheme.hermitianTraceBichar X Y
        map_zero_eq_one' := AssociationScheme.hermitianTraceBichar_zero_right X
        map_add_eq_mul' := fun Y₁ Y₂ ↦ by
          rw [AssociationScheme.hermitianTraceBichar_symm X (Y₁ + Y₂),
            AssociationScheme.hermitianTraceBichar_add_left,
            AssociationScheme.hermitianTraceBichar_symm Y₁ X,
            AssociationScheme.hermitianTraceBichar_symm Y₂ X] }
    have hadd := AddChar.sum_addSubgroup_eq_ite U ψ
    rw [← Nat.card_eq_fintype_card] at hadd
    simpa [ψ, mul_ite, mul_one, mul_zero] using hadd
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  congr 1
  have hfilt : (Finset.univ.filter fun X : H ↦ X.1.rank = k).filter
        (fun X : H ↦ ∀ Y ∈ U, AssociationScheme.hermitianTraceBichar X Y = 1) =
      Finset.univ.filter fun X : H ↦
        X.1.rank = k ∧ ∀ Y ∈ U, AssociationScheme.hermitianTraceBichar X Y = 1 := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hfilt]
  congr 2
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype _ fun X ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]).symm

/-- **Singleton-like bound**: for every Hermitian rank-metric code `C ⊆ H_n(q^2)` of minimum
distance `d`, `dim_K(C) ≤ n * (n - d + 1)`. -/
theorem finrank_le_mul_sub_add_one [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n : ℕ} (C : HermitianCode σ n) :
    Module.finrank (σ.eqLocusField (RingHom.id E)) C ≤ n * (n - minRankDist C + 1) := by
  classical
  rcases eq_or_ne C ⊥ with rfl | hC
  · simp
  set d := minRankDist C
  have hd1 : 1 ≤ d := one_le_minRankDist_of_ne_bot hC
  have hdn : d ≤ n := minRankDist_le_of_ne_bot hC
  set m := n - d + 1
  have hm1 : 1 ≤ m := by omega
  have hmn : m ≤ n := by omega
  set q := Matrix.fixedFieldCard σ
  have hq : 2 ≤ q := @FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField E _ _ σ
  let H := Matrix.hermitianAddSubgroup σ (Fin n)
  let _ : Fintype H := Fintype.ofFinite H
  let U : AddSubgroup H :=
    { carrier := {Y : H | (⟨Y.1, Y.2⟩ : Matrix.hermitianSubmodule σ (Fin n)) ∈ C}
      zero_mem' := C.zero_mem
      add_mem' := fun h₁ h₂ ↦ C.add_mem h₁ h₂
      neg_mem' := fun h ↦ C.neg_mem h }
  let _ : Fintype U := Fintype.ofFinite U
  have hU_card : Nat.card U = Nat.card C := by
    refine Nat.card_congr ?_
    exact
      { toFun := fun ⟨Y, hY⟩ ↦ ⟨⟨Y.1, Y.2⟩, hY⟩
        invFun := fun ⟨Y, hY⟩ ↦ ⟨⟨Y.1, Y.2⟩, hY⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let D : ℤ := ∏ s ∈ Finset.range m, (1 - (-(q : ℤ)) ^ (n - s))
  choose c hc using fun k (hk : k ≤ m) ↦ int_qBinom_ratio_mul_denom hq hk hmn
  let c' : ℕ → ℤ := fun k ↦ if hk : k ≤ m then c k hk else 0
  let M : ℕ → ℕ := fun k ↦
    Nat.card {X : H // X.1.rank = k ∧ ∀ Y ∈ U, AssociationScheme.hermitianTraceBichar X Y = 1}
  have hsum_char : ∀ k : ℕ,
      (∑ Y : U, AssociationScheme.hermitianRankCharSum k Y.1) =
        (Nat.card U : ℂ) * (M k : ℂ) :=
    fun k ↦ sum_hermitianRankCharSum_eq U k
  have hLHS :
      (∑ k ∈ Finset.range (m + 1), (c' k : ℂ) *
        ∑ Y : U, AssociationScheme.hermitianRankCharSum k Y.1) =
      (Nat.card U : ℂ) *
        ((∑ k ∈ Finset.range (m + 1), c' k * (M k : ℤ) : ℤ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsum_char k]
    ring
  have hRHS_Y : ∀ Y : U,
      (∑ k ∈ Finset.range (m + 1),
        (c' k : ℂ) * AssociationScheme.hermitianRankCharSum k Y.1) =
      if Y = 0 then ((D * (-1 : ℤ) ^ ((n + 1) * m) * (q : ℤ) ^ (n * m) : ℤ) : ℂ) else 0 := by
    intro Y
    have hYk : ∀ k ∈ Finset.range (m + 1),
        (c' k : ℂ) * AssociationScheme.hermitianRankCharSum k Y.1 =
          (((D : ℚ) * (qBinom (-(q : ℚ)) m k / qBinom (-(q : ℚ)) n k) *
            AssociationScheme.hermitianP (q : ℚ) n k Y.1.1.rank : ℚ) : ℂ) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkn : k ≤ n := hkm.trans hmn
      have hc' : (c' k : ℚ) = (D : ℚ) * (qBinom (-(q : ℚ)) m k / qBinom (-(q : ℚ)) n k) := by
        simp only [c', dite_eq_left_of_eq_true (eq_true hkm)]
        exact hc k hkm
      change (c' k : ℂ) * AssociationScheme.hermitianRankCharSum k Y.1 = _
      rw [AssociationScheme.hermitianRankCharSum_eq_hermitianP hkn hσ Y.1]
      change ((c' k : ℚ) : ℂ) *
        ((AssociationScheme.hermitianP (q : ℚ) n k Y.1.1.rank : ℚ) : ℂ) = _
      rw [← Rat.cast_mul, hc']
    rw [Finset.sum_congr rfl hYk]
    have hsumQ :
        (∑ k ∈ Finset.range (m + 1),
          ((D : ℚ) * (qBinom (-(q : ℚ)) m k / qBinom (-(q : ℚ)) n k) *
            AssociationScheme.hermitianP (q : ℚ) n k Y.1.1.rank : ℚ)) =
        (D : ℚ) * macWilliamsSum (q : ℚ) m n Y.1.1.rank := by
      rw [macWilliamsSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hcast :
        (∑ k ∈ Finset.range (m + 1),
          (((D : ℚ) * (qBinom (-(q : ℚ)) m k / qBinom (-(q : ℚ)) n k) *
            AssociationScheme.hermitianP (q : ℚ) n k Y.1.1.rank : ℚ) : ℂ)) =
        (((D : ℚ) * macWilliamsSum (q : ℚ) m n Y.1.1.rank : ℚ) : ℂ) := by
      rw [← hsumQ, Rat.cast_sum]
    rw [hcast]
    by_cases hY0 : Y = 0
    · subst hY0
      simp only [↓reduceIte, ZeroMemClass.coe_zero, Matrix.rank_zero]
      rw [macWilliamsSum_zero_right hq hmn]
      push_cast
      ring
    · simp only [hY0, ↓reduceIte]
      have hYsub0 : (⟨Y.1.1, Y.1.2⟩ : Matrix.hermitianSubmodule σ (Fin n)) ≠ 0 :=
        fun h ↦ hY0 (Subtype.ext (Subtype.ext (congr_arg Subtype.val h)))
      have hd_le : d ≤ Y.1.1.rank := minRankDist_le_rank Y.2 hYsub0
      have hjn : Y.1.1.rank ≤ n := by simpa using Matrix.rank_le_width Y.1.1
      rw [macWilliamsSum_eq_zero_of_le hq hmn hjn (by omega), mul_zero, Rat.cast_zero]
  have hRHS :
      (∑ k ∈ Finset.range (m + 1), (c' k : ℂ) *
        ∑ Y : U, AssociationScheme.hermitianRankCharSum k Y.1) =
      ((D * (-1 : ℤ) ^ ((n + 1) * m) * (q : ℤ) ^ (n * m) : ℤ) : ℂ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ Y ∈ (Finset.univ : Finset U),
        (∑ k ∈ Finset.range (m + 1),
          (c' k : ℂ) * AssociationScheme.hermitianRankCharSum k Y.1) =
        if Y = 0 then ((D * (-1 : ℤ) ^ ((n + 1) * m) * (q : ℤ) ^ (n * m) : ℤ) : ℂ) else 0 :=
      fun Y _ ↦ hRHS_Y Y
    rw [Finset.sum_congr rfl hinner]
    simp
  have hdiv : (Nat.card U : ℤ) ∣ D * (-1 : ℤ) ^ ((n + 1) * m) * (q : ℤ) ^ (n * m) := by
    refine ⟨∑ k ∈ Finset.range (m + 1), c' k * (M k : ℤ), ?_⟩
    exact_mod_cast (hLHS.symm.trans hRHS).symm
  rw [hU_card, natCard_hermitianCode] at hdiv
  have hcopD : IsCoprime D (q : ℤ) :=
    IsCoprime.prod_left fun s hs ↦
      int_isCoprime_one_sub_neg_pow q (n - s) (by have := Finset.mem_range.mp hs; omega)
  have hcopSign : IsCoprime ((-1 : ℤ) ^ ((n + 1) * m)) (q : ℤ) :=
    IsCoprime.pow_left ⟨-1, 0, by ring⟩
  have hcop : IsCoprime ((q : ℤ) ^ Module.finrank (σ.eqLocusField (RingHom.id E)) C)
      (D * (-1 : ℤ) ^ ((n + 1) * m)) :=
    (hcopD.mul_left hcopSign).symm.pow_left
  have hdiv_pow : (q : ℤ) ^ Module.finrank (σ.eqLocusField (RingHom.id E)) C ∣
      (q : ℤ) ^ (n * m) := by
    change ((q ^ Module.finrank (σ.eqLocusField (RingHom.id E)) C : ℕ) : ℤ) ∣
      D * (-1 : ℤ) ^ ((n + 1) * m) * (q : ℤ) ^ (n * m) at hdiv
    push_cast at hdiv
    exact hcop.dvd_of_dvd_mul_left hdiv
  have hle_int : (q : ℤ) ^ Module.finrank (σ.eqLocusField (RingHom.id E)) C ≤
      (q : ℤ) ^ (n * m) :=
    Int.le_of_dvd (pow_pos (by exact_mod_cast (by omega : 0 < q)) _) hdiv_pow
  have hle_nat : q ^ Module.finrank (σ.eqLocusField (RingHom.id E)) C ≤ q ^ (n * m) := by
    exact_mod_cast hle_int
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < q)).mp hle_nat

/-- A Hermitian rank-metric code `C ⊆ H_n(q^2)` is a **Hermitian Maximum Rank Distance
(Hermitian MRD) code** if it meets the Singleton-like bound with equality:
`dim_K(C) = n * (n - d(C) + 1)`. -/
def IsHermitianMRD {σ : E →+* E} {n : ℕ} (C : HermitianCode σ n) : Prop :=
  Module.finrank (σ.eqLocusField (RingHom.id E)) C = n * (n - minRankDist C + 1)

/-- Definitional unfolding of `IsHermitianMRD`. -/
@[simp, grind =]
theorem isHermitianMRD_iff {σ : E →+* E} {n : ℕ} (C : HermitianCode σ n) :
    IsHermitianMRD C ↔
      Module.finrank (σ.eqLocusField (RingHom.id E)) C = n * (n - minRankDist C + 1) :=
  Iff.rfl

/-- Cardinality form of the Singleton-like bound: for every Hermitian rank-metric code
`C ⊆ H_n(q^2)` of minimum distance `d`, `|C| ≤ q ^ (n * (n - d + 1))`. -/
theorem natCard_le_pow_mul_sub_add_one [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n : ℕ} (C : HermitianCode σ n) :
    Nat.card C ≤ Matrix.fixedFieldCard σ ^ (n * (n - minRankDist C + 1)) := by
  have hq : 2 ≤ Matrix.fixedFieldCard σ :=
    @FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField E _ _ σ
  rw [natCard_hermitianCode]
  exact Nat.pow_le_pow_right (by omega) (finrank_le_mul_sub_add_one C)

/-- Equivalence between the dimension and cardinality characterizations of Hermitian MRD codes:
`IsHermitianMRD C ↔ |C| = q ^ (n * (n - d(C) + 1))`. -/
theorem isHermitianMRD_iff_natCard_eq [Finite E] {σ : E →+* E}
    {n : ℕ} (C : HermitianCode σ n) :
    IsHermitianMRD C ↔
      Nat.card C = Matrix.fixedFieldCard σ ^ (n * (n - minRankDist C + 1)) := by
  have hq : 1 < Matrix.fixedFieldCard σ :=
    @FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField E _ _ σ
  rw [isHermitianMRD_iff, natCard_hermitianCode, (Nat.pow_right_injective hq).eq_iff]

end HermitianRankCodes

section MRDWitness

private def mat2 {E : Type*} (x y z w : E) : Matrix (Fin 2) (Fin 2) E :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then x else y) else (if j = 0 then z else w)

@[simp]
private lemma mat2_apply_zero_zero {E : Type*} (x y z w : E) :
    mat2 x y z w 0 0 = x := rfl

@[simp]
private lemma mat2_apply_zero_one {E : Type*} (x y z w : E) :
    mat2 x y z w 0 1 = y := rfl

@[simp]
private lemma mat2_apply_one_zero {E : Type*} (x y z w : E) :
    mat2 x y z w 1 0 = z := rfl

@[simp]
private lemma mat2_apply_one_one {E : Type*} (x y z w : E) :
    mat2 x y z w 1 1 = w := rfl

private lemma det_mat2 {E : Type*} [CommRing E] (x y z w : E) :
    (mat2 x y z w).det = x * w - y * z := by
  rw [Matrix.det_fin_two]
  rfl

private lemma exists_hermitianCode_mrd_of_card_four (E : Type*) [Field E] [Finite E]
    (hE : Nat.card E = 4) {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ) :
    ∃ C : HermitianCode σ 2,
      Module.finrank (σ.eqLocusField (RingHom.id E)) C = 2 ∧
        minRankDist C = 2 ∧ IsHermitianMRD C := by
  classical
  let K := σ.eqLocusField (RingHom.id E)
  have hK_card : Nat.card K = 2 := by
    have hsq := hσ.natCard_eq_natCard_eqLocusField_sq
    rw [hE] at hsq
    have hq_gt : 1 < Nat.card K :=
      @FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField E _ _ σ
    nlinarith
  let _ : Fintype K := Fintype.ofFinite K
  have hK_cases : ∀ x : K, x = 0 ∨ x = 1 := by
    intro x
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      have hcard_u : Fintype.card Kˣ = 1 := by
        rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hK_card]
      have hsub : Subsingleton Kˣ := Fintype.card_le_one_iff_subsingleton.mp hcard_u.le
      exact congr_arg Units.val (Subsingleton.elim (Units.mk0 x hx) 1)
  have h2 : (1 : E) + 1 = 0 := by
    rcases hK_cases (1 + 1 : K) with h | h
    · exact congr_arg Subtype.val h
    · simp at h
  let A₁ : Matrix.hermitianSubmodule σ (Fin 2) :=
    ⟨mat2 1 0 0 1, Matrix.IsSigmaHermitian.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [mat2]⟩
  let A₂ : Matrix.hermitianSubmodule σ (Fin 2) :=
    ⟨mat2 0 1 1 1, Matrix.IsSigmaHermitian.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [mat2]⟩
  let v : Fin 2 → Matrix.hermitianSubmodule σ (Fin 2) := ![A₁, A₂]
  have hcomb : ∀ a b : K, (a • A₁ + b • A₂).1 =
      mat2 (a : E) (b : E) (b : E) ((a : E) + (b : E)) := by
    intro a b
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A₁, A₂, mat2, Subfield.smul_def]
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    have hmat : (c 0 • A₁ + c 1 • A₂).1 = 0 := congr_arg Subtype.val hc
    rw [hcomb (c 0) (c 1)] at hmat
    have hc0 : c 0 = 0 := Subtype.ext (by
      have h00 := congr_fun (congr_fun hmat 0) 0
      simpa using h00)
    have hc1 : c 1 = 0 := Subtype.ext (by
      have h01 := congr_fun (congr_fun hmat 0) 1
      simpa using h01)
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
  let C : HermitianCode σ 2 := Submodule.span K (Set.range v)
  have hfin : Module.finrank K C = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hrank_nz : ∀ A ∈ C, A ≠ 0 → A.1.rank = 2 := by
    intro A hA hA0
    rw [Submodule.mem_span_range_iff_exists_fun] at hA
    obtain ⟨c, rfl⟩ := hA
    rw [Fin.sum_univ_two] at hA0 ⊢
    dsimp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at hA0 ⊢
    have hdet : (c 0 • A₁ + c 1 • A₂).1.det ≠ 0 := by
      rw [hcomb (c 0) (c 1), det_mat2]
      rcases hK_cases (c 0) with h0 | h0 <;> rcases hK_cases (c 1) with h1 | h1
      · exfalso
        apply hA0
        rw [h0, h1, zero_smul, zero_smul, add_zero]
      · rw [h0, h1]
        simp
      · rw [h0, h1]
        simp
      · rw [h0, h1]
        simp only [OneMemClass.coe_one, mul_one]
        rw [h2, mul_zero, zero_sub, neg_ne_zero]
        exact one_ne_zero
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  have hC_ne : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hfin
    exact absurd hfin (by decide)
  have hd : minRankDist C = 2 := by
    obtain ⟨A, hA, hA0, hr⟩ := exists_eq_minRankDist_of_ne_bot hC_ne
    exact hr.symm.trans (hrank_nz A hA hA0)
  refine ⟨C, hfin, hd, ?_⟩
  rw [isHermitianMRD_iff, hfin, hd]

/-- Concrete non-vacuity and MRD witness over `E = GaloisField 2 2` (`q = 2`) at `n = 2`:
there exists a `2`-dimensional Hermitian MRD code `C ⊆ H_2(4)` with `minRankDist C = 2`. -/
theorem exists_hermitianCode_mrd_fin_two :
    let E := GaloisField 2 2
    let σ := iterateFrobenius E 2 1
    ∃ C : HermitianCode σ 2,
      Module.finrank (σ.eqLocusField (RingHom.id E)) C = 2 ∧
        minRankDist C = 2 ∧ IsHermitianMRD C :=
  exists_hermitianCode_mrd_of_card_four (GaloisField 2 2)
    ((GaloisField.card 2 2 two_ne_zero).trans (by norm_num))
    FiniteField.isQuadraticInvolution_frobenius_galoisField_two_two

private lemma rank_smul_eq_of_ne_zero {E : Type*} [Field E] {n : ℕ}
    {a : E} (ha : a ≠ 0) (A : Matrix (Fin n) (Fin n) E) :
    (a • A).rank = A.rank := by
  have hle : ∀ (c : E) (M : Matrix (Fin n) (Fin n) E), (c • M).rank ≤ M.rank := fun c M ↦ by
    have hmul : c • M = (c • (1 : Matrix (Fin n) (Fin n) E)) * M := by
      rw [smul_mul_assoc, Matrix.one_mul]
    rw [hmul]
    exact Matrix.rank_mul_le_right _ M
  refine le_antisymm (hle a A) ?_
  have hinv : a⁻¹ • (a • A) = A := inv_smul_smul₀ ha A
  simpa only [hinv] using hle a⁻¹ (a • A)

/-- For every field `E`, ring endomorphism `σ : E →+* E`, and integers `1 ≤ d ≤ n`, there exists a
`1`-dimensional Hermitian rank-metric code `C : HermitianCode σ n` with `minRankDist C = d`. -/
theorem exists_hermitianCode_minRankDist_eq {E : Type*} [Field E] (σ : E →+* E)
    {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    ∃ C : HermitianCode σ n,
      Module.finrank (σ.eqLocusField (RingHom.id E)) C = 1 ∧ minRankDist C = d := by
  let K := σ.eqLocusField (RingHom.id E)
  let P : Matrix.hermitianSubmodule σ (Fin n) :=
    ⟨Matrix.canonicalHermitianProj E n d, Matrix.isSigmaHermitian_canonicalHermitianProj σ n d⟩
  have hPrank : P.1.rank = d := Matrix.rank_canonicalHermitianProj_of_le E hdn
  have hP0 : P ≠ 0 := by
    intro h0
    have hr0 : P.1.rank = 0 := by simp [congr_arg Subtype.val h0]
    omega
  let C : HermitianCode σ n := Submodule.span K {P}
  have hfin : Module.finrank K C = 1 := finrank_span_singleton hP0
  have hC_ne : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hfin
    exact one_ne_zero hfin.symm
  obtain ⟨A, hA, hA0, hr⟩ := exists_eq_minRankDist_of_ne_bot hC_ne
  obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hA
  have hk0 : (k : E) ≠ 0 := by
    intro hk
    exact hA0 (by rw [show k = 0 from Subtype.ext hk, zero_smul])
  have hArank : (k • P).1.rank = d := by
    change ((k : E) • P.1).rank = d
    rw [rank_smul_eq_of_ne_zero hk0, hPrank]
  exact ⟨C, hfin, hr.symm.trans hArank⟩

end MRDWitness

end Papers.arxiv_2409_16753
