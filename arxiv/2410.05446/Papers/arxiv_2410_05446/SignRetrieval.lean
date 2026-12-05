module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Balan, Efstratios Tsoukanis, Matthias
   Wellershoff, "Stability of sorting based embeddings", arXiv:2410.05446,
   https://arxiv.org/abs/2410.05446. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05446.Examples
public import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Example 2: Sign Retrieval and the Mercedes--Benz Frame

This module formalizes Example 2 (sign retrieval and the Mercedes--Benz frame) from Section 1.3 of
Balan, Tsoukanis, and Wellershoff, *Stability of sorting based embeddings* (`arXiv:2410.05446`), in
standard Lean axioms:

* Defines the sign-retrieval operator `signRetrievalOp A x = (|⟨x, a_j⟩|)_j` modulo `ℤˣ = {-1, 1}`
  and proves nonnegativity (`signRetrievalOp_nonneg`) and `ℤˣ`-invariance
  (`isGroupInvariant_signRetrievalOp`).
* Defines `betaMat A X = colDecSort (X * A)` on `Matrix (Fin 2) (Fin n) ℝ` and realizes it via
  `sortedCoorbits` for the row-permutation action of `S₂` (`betaMat_eq_sortedCoorbits`).
* Proves the exact orthogonal Pythagorean identity (`norm_betaMat_sub_sq_eq`) and `S₂`-orbital
  distance decomposition (`orbitDist_permFin2_sq_eq`) via `rowPlus` and `rowMinus`.
* Proves orbit-separation equivalence (`separatesOrbits_betaMat_iff_signRetrievalOp`) and exact
  optimal upper and lower Lipschitz constants `σ₁(A)` (`signRetrievalOp_upper_lipschitz_iff`,
  `betaMat_upper_lipschitz_iff`) and `min_{S ⊆ [D]} √(σ_n²(A_S) + σ_n²(A_{Sᶜ}))`
  (`signRetrievalLowerBound`, `signRetrievalOp_lower_lipschitz_iff`, `betaMat_lower_lipschitz_iff`).
* Evaluates `signRetrievalLowerBound mercedesBenzMatrix = 1 / √2` for the $2 \times 3$
  Mercedes--Benz frame (`signRetrievalLowerBound_mercedesBenzMatrix`), and deduces its lower
  Lipschitz bound and orbit separation (`betaMat_mercedesBenzMatrix_lower_lipschitz`).

## Source correspondence

Read against `main.tex` (`arXiv:2410.05446`):

* Section 1.3 (Example 2, sign retrieval & Mercedes--Benz frame): `signRetrievalOp`,
  `signRetrievalOp_nonneg`, `betaMat`, `rowPlus`, `rowMinus`, `betaMat_eq_sortedCoorbits`,
  `norm_betaMat_sub_sq_eq`, `orbitDist_permFin2_sq_eq`,
  `separatesOrbits_betaMat_iff_signRetrievalOp`, `signRetrievalOp_upper_lipschitz_iff`,
  `betaMat_upper_lipschitz_iff`, `signRetrievalLowerBound`, `signRetrievalOp_lower_lipschitz_iff`,
  `betaMat_lower_lipschitz_iff`, `mercedesBenzMatrix`,
  `signRetrievalLowerBound_mercedesBenzMatrix`, `betaMat_mercedesBenzMatrix_lower_lipschitz`.

## Formalization notes

None for the statements formalized in this module; in the prose of Example 2 (`main.tex` lines 582
and 590), the signal ambient dimension is written `ℝ^d` where `ℝ^n` (`x ∈ ℝ^n` on line 578) is
intended, and the formalization uses `n` consistently.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
open Finset Function PaperLib

namespace Papers.arxiv_2410_05446

section Example2SignRetrieval

open scoped MatrixRowPerm

namespace SignAction

/-- Scoped isometric sign action of `ℤˣ` on any real normed group (used for `G = {-1, 1}`
in sign retrieval). -/
scoped instance intUnitsIsIsometricSMul {E : Type*} [NormedAddCommGroup E] :
    IsIsometricSMul ℤˣ E where
  isometry_smul u := Isometry.of_dist_eq fun x y ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · rw [Units.smul_def]
      simp [dist_neg_neg]

end SignAction

open scoped SignAction

private lemma orbitRel_intUnits_iff {E : Type*} [NormedAddCommGroup E] (x y : E) :
    MulAction.orbitRel ℤˣ E x y ↔ x = y ∨ x = -y := by
  simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨u, rfl⟩
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact Or.inl (one_smul ℤˣ y)
    · exact Or.inr (by simp)
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨-1, by simp⟩

private lemma orbitDist_intUnits_sq_eq {E : Type*} [NormedAddCommGroup E] (x y : E) :
    MulAction.orbitDist ℤˣ (Quotient.mk (MulAction.orbitRel ℤˣ E) x)
        (Quotient.mk (MulAction.orbitRel ℤˣ E) y) ^ 2 =
      min (‖x - y‖ ^ 2) (‖x + y‖ ^ 2) := by
  have hd : MulAction.orbitDist ℤˣ (Quotient.mk (MulAction.orbitRel ℤˣ E) x)
      (Quotient.mk (MulAction.orbitRel ℤˣ E) y) = min ‖x - y‖ ‖x + y‖ := by
    rw [orbitDist_eq_iInf]
    let f : ℤˣ → ℝ := fun u ↦ ‖x - u • y‖
    have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
    refine le_antisymm ?_ ?_
    · refine le_min ?_ ?_
      · simpa only [f, one_smul] using ciInf_le hbdd 1
      · simpa only [f, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_zsmul,
          sub_neg_eq_add] using ciInf_le hbdd (-1)
    · refine le_ciInf fun u ↦ ?_
      rcases Int.units_eq_one_or u with rfl | rfl
      · simpa only [one_smul] using min_le_left ‖x - y‖ ‖x + y‖
      · simpa only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_zsmul,
          sub_neg_eq_add] using min_le_right ‖x - y‖ ‖x + y‖
  rw [hd]
  rcases le_total ‖x - y‖ ‖x + y‖ with h | h
  · have hsq : ‖x - y‖ ^ 2 ≤ ‖x + y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [min_eq_left h, min_eq_left hsq]
  · have hsq : ‖x + y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [min_eq_right h, min_eq_right hsq]

/-- The sign-retrieval operator $\mathcal{A}(x)_j = |\langle x, a_j \rangle|$ for a measurement
matrix $A \in \mathbb{R}^{n \times D}$. -/
noncomputable def signRetrievalOp {n D : ℕ} (A : Matrix (Fin n) (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun j ↦ |⟪x, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ|

theorem signRetrievalOp_def {n D : ℕ} (A : Matrix (Fin n) (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    signRetrievalOp A x = WithLp.toLp 2 fun j ↦ |⟪x, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ| := rfl

@[simp, grind =]
theorem signRetrievalOp_apply {n D : ℕ} (A : Matrix (Fin n) (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin D) :
    signRetrievalOp A x j = |⟪x, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ| := rfl

/-- Every entry of `signRetrievalOp A x` is nonnegative, matching
$\mathcal{A} : \mathbb{R}^n / \{-1, 1\} \to \mathbb{R}_+^D$. -/
theorem signRetrievalOp_nonneg {n D : ℕ} (A : Matrix (Fin n) (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin D) :
    0 ≤ signRetrievalOp A x j :=
  abs_nonneg _

/-- `signRetrievalOp A` is invariant under the sign group `ℤˣ = {-1, 1}`. -/
theorem isGroupInvariant_signRetrievalOp {n D : ℕ} (A : Matrix (Fin n) (Fin D) ℝ) :
    IsGroupInvariant ℤˣ (signRetrievalOp A) := by
  intro x y hxy
  rcases (orbitRel_intUnits_iff x y).mp hxy with rfl | rfl
  · rfl
  · ext j; simp [signRetrievalOp_apply, inner_neg_left, abs_neg]

/-- The sorting-based embedding $\beta_A(X) = \mathrm{sort}(XA)$ on $\mathbb{R}^{2 \times n}$. -/
noncomputable def betaMat {n D : ℕ} (A : Matrix (Fin n) (Fin D) ℝ)
    (X : Matrix (Fin 2) (Fin n) ℝ) : Matrix (Fin 2) (Fin D) ℝ :=
  colDecSort (X * A)

theorem betaMat_def {n D : ℕ} (A : Matrix (Fin n) (Fin D) ℝ) (X : Matrix (Fin 2) (Fin n) ℝ) :
    betaMat A X = colDecSort (X * A) := rfl

@[simp, grind =]
theorem betaMat_apply {n D : ℕ} (A : Matrix (Fin n) (Fin D) ℝ) (X : Matrix (Fin 2) (Fin n) ℝ)
    (i : Fin 2) (j : Fin D) :
    betaMat A X i j = TauCeti.decSort (fun r ↦ (X * A) r j) i := rfl

/-- Normalized row-sum vector $(X_0 + X_1) / \sqrt{2} \in \mathbb{R}^n$ of a $2 \times n$
matrix `X`. -/
noncomputable def rowPlus {n : ℕ} (X : Matrix (Fin 2) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k ↦ (X 0 k + X 1 k) / √2

theorem rowPlus_def {n : ℕ} (X : Matrix (Fin 2) (Fin n) ℝ) :
    rowPlus X = WithLp.toLp 2 fun k ↦ (X 0 k + X 1 k) / √2 := rfl

@[simp, grind =]
theorem rowPlus_apply {n : ℕ} (X : Matrix (Fin 2) (Fin n) ℝ) (k : Fin n) :
    rowPlus X k = (X 0 k + X 1 k) / √2 := rfl

/-- Normalized row-difference vector $(X_0 - X_1) / \sqrt{2} \in \mathbb{R}^n$ of a $2 \times n$
matrix `X`. -/
noncomputable def rowMinus {n : ℕ} (X : Matrix (Fin 2) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k ↦ (X 0 k - X 1 k) / √2

theorem rowMinus_def {n : ℕ} (X : Matrix (Fin 2) (Fin n) ℝ) :
    rowMinus X = WithLp.toLp 2 fun k ↦ (X 0 k - X 1 k) / √2 := rfl

@[simp, grind =]
theorem rowMinus_apply {n : ℕ} (X : Matrix (Fin 2) (Fin n) ℝ) (k : Fin n) :
    rowMinus X k = (X 0 k - X 1 k) / √2 := rfl

/-- `betaMat A` coincides with `sortedCoorbits` for the row-permutation action of
`Equiv.Perm (Fin 2)` on `Matrix (Fin 2) (Fin n) ℝ` under the Frobenius inner product. -/
theorem betaMat_eq_sortedCoorbits {n D : ℕ} (A : Matrix (Fin n) (Fin D) ℝ) :
    let e : Fin 2 ≃ Equiv.Perm (Fin 2) :=
      { toFun := fun i ↦ if i = 0 then 1 else Equiv.swap 0 1
        invFun := fun σ ↦ if σ 0 = 0 then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> decide
        right_inv := fun σ ↦ by
          ext i
          have h0 : σ 0 = 0 ∨ σ 0 = 1 := by have := (σ 0).isLt; omega
          have h1 : σ 1 = 0 ∨ σ 1 = 1 := by have := (σ 1).isLt; omega
          fin_cases i
          · rcases h0 with h0 | h0 <;> simp [h0]
          · rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
            · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
            · simp [h0, h1]
            · simp [h0, h1]
            · exact absurd (σ.injective (h0.trans h1.symm)) (by decide) }
    let Φ : Fin D → Matrix (Fin 2) (Fin n) ℝ := fun j ↦
      Matrix.of fun r k ↦ if r = 0 then A k j else 0
    ∀ X : Matrix (Fin 2) (Fin n) ℝ, betaMat A X = sortedCoorbits e Φ X := by
  intro e Φ X
  ext i j
  rw [betaMat_apply, sortedCoorbits_apply]
  congr 1
  ext r
  rw [coorbit_apply, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [MatrixRowPerm.matrixRowPerm_smul_apply, Φ, Matrix.of_apply]
  fin_cases r
  · simp [e, Matrix.mul_apply, mul_comm]
  · have hswap : (Equiv.swap (0 : Fin 2) 1)⁻¹ = Equiv.swap 0 1 := by decide
    simp [e, hswap, Fin.sum_univ_two, Matrix.mul_apply, mul_comm]

private lemma matrix_of_rowPlus_rowMinus {n : ℕ} (y_p y_m : EuclideanSpace ℝ (Fin n)) :
    let X : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun r k ↦
      if r = 0 then (y_p k + y_m k) / √2 else (y_p k - y_m k) / √2
    rowPlus X = y_p ∧ rowMinus X = y_m := by
  intro X
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : ∀ k, X 0 k = (y_p k + y_m k) / √2 := fun k ↦ by simp [X]
  have h1 : ∀ k, X 1 k = (y_p k - y_m k) / √2 := fun k ↦ by simp [X]
  constructor
  · ext k
    rw [rowPlus_apply, h0 k, h1 k]
    field_simp
    rw [hsq2]
    ring
  · ext k
    rw [rowMinus_apply, h0 k, h1 k]
    field_simp
    rw [hsq2]
    ring

private lemma decSort_fin2_values (a b : ℝ) :
    TauCeti.decSort ![a, b] 0 = max a b ∧ TauCeti.decSort ![a, b] 1 = min a b := by
  rcases le_total a b with hab | hba
  · have hperm : ![a, b] = ![b, a] ∘ Equiv.swap 0 1 := by
      ext i; fin_cases i <;> simp
    have hanti : Antitone ![b, a] := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
    have hdec : TauCeti.decSort ![a, b] = ![b, a] := by
      rw [hperm, TauCeti.decSort_comp_perm, TauCeti.decSort_eq_self_of_antitone hanti]
    rw [hdec, max_eq_right hab, min_eq_left hab]
    exact ⟨rfl, rfl⟩
  · have hanti : Antitone ![a, b] := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
    rw [TauCeti.decSort_eq_self_of_antitone hanti, max_eq_left hba, min_eq_right hba]
    exact ⟨rfl, rfl⟩

private lemma inner_col_eq_transpose_mulVec {n : ℕ} {ι : Type*}
    (A : Matrix (Fin n) ι ℝ) (x : EuclideanSpace ℝ (Fin n)) (j : ι) :
    ⟪x, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ = Matrix.toEuclideanLin Aᵀ x j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.transpose_apply]

private lemma max_min_sub_sq_add (a b c d : ℝ) :
    (max a b - max c d) ^ 2 + (min a b - min c d) ^ 2 =
      ((a + b) / √2 - (c + d) / √2) ^ 2 + (|(a - b) / √2| - |(c - d) / √2|) ^ 2 := by
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have habs_div : ∀ u : ℝ, |u / √2| = |u| / √2 := fun u ↦ by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
  rw [habs_div, habs_div]
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · rw [max_eq_right hab, min_eq_left hab, max_eq_right hcd, min_eq_left hcd,
      abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonpos (sub_nonpos.mpr hcd)]
    field_simp; rw [hsq2]; ring
  · rw [max_eq_right hab, min_eq_left hab, max_eq_left hcd, min_eq_right hcd,
      abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonneg (sub_nonneg.mpr hcd)]
    field_simp; rw [hsq2]; ring
  · rw [max_eq_left hab, min_eq_right hab, max_eq_right hcd, min_eq_left hcd,
      abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonpos (sub_nonpos.mpr hcd)]
    field_simp; rw [hsq2]; ring
  · rw [max_eq_left hab, min_eq_right hab, max_eq_left hcd, min_eq_right hcd,
      abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (sub_nonneg.mpr hcd)]
    field_simp; rw [hsq2]; ring

/-- Exact orthogonal Pythagorean identity for `betaMat A`: the squared Frobenius difference of
`betaMat A X` and `betaMat A Y` splits into `‖Aᵀ (rowPlus X - rowPlus Y)‖²` plus
`‖signRetrievalOp A (rowMinus X) - signRetrievalOp A (rowMinus Y)‖²`. -/
theorem norm_betaMat_sub_sq_eq {n D : ℕ} (A : Matrix (Fin n) (Fin D) ℝ)
    (X Y : Matrix (Fin 2) (Fin n) ℝ) :
    ∑ i : Fin 2, ∑ j : Fin D, (betaMat A X i j - betaMat A Y i j) ^ 2 =
      ‖Matrix.toEuclideanLin Aᵀ (rowPlus X - rowPlus Y)‖ ^ 2 +
        ‖signRetrievalOp A (rowMinus X) - signRetrievalOp A (rowMinus Y)‖ ^ 2 := by
  rw [Finset.sum_comm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hXvec : (fun r ↦ (X * A) r j) = ![(X * A) 0 j, (X * A) 1 j] := by
    ext r; fin_cases r <;> rfl
  have hYvec : (fun r ↦ (Y * A) r j) = ![(Y * A) 0 j, (Y * A) 1 j] := by
    ext r; fin_cases r <;> rfl
  have hX := decSort_fin2_values ((X * A) 0 j) ((X * A) 1 j)
  have hY := decSort_fin2_values ((Y * A) 0 j) ((Y * A) 1 j)
  have inner_pm : ∀ (Z : Matrix (Fin 2) (Fin n) ℝ),
      ⟪rowPlus Z, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ = ((Z * A) 0 j + (Z * A) 1 j) / √2 ∧
      ⟪rowMinus Z, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ = ((Z * A) 0 j - (Z * A) 1 j) / √2 := fun Z ↦ by
    constructor
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply, Matrix.mul_apply,
        ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [rowPlus_def, WithLp.ofLp_toLp, star_trivial]
      ring
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply, Matrix.mul_apply,
        ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [rowMinus_def, WithLp.ofLp_toLp, star_trivial]
      ring
  rw [Fin.sum_univ_two]
  simp_rw [betaMat_apply, hXvec, hYvec]
  rw [hX.1, hX.2, hY.1, hY.2]
  have hterm1 : ‖Matrix.toEuclideanLin Aᵀ (rowPlus X - rowPlus Y) j‖ ^ 2 =
      (((X * A) 0 j + (X * A) 1 j) / √2 - ((Y * A) 0 j + (Y * A) 1 j) / √2) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, map_sub, PiLp.sub_apply, ← inner_col_eq_transpose_mulVec,
      ← inner_col_eq_transpose_mulVec, (inner_pm X).1, (inner_pm Y).1]
  have hterm2 : ‖(signRetrievalOp A (rowMinus X) - signRetrievalOp A (rowMinus Y)) j‖ ^ 2 =
      (|((X * A) 0 j - (X * A) 1 j) / √2| - |((Y * A) 0 j - (Y * A) 1 j) / √2|) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, signRetrievalOp_apply, signRetrievalOp_apply,
      (inner_pm X).2, (inner_pm Y).2]
  rw [hterm1, hterm2]
  exact max_min_sub_sq_add _ _ _ _

/-- Exact orbital distance identity on $\mathbb{R}^{2 \times n} / S_2$: the squared row-permutation
orbital distance splits into `‖rowPlus X - rowPlus Y‖²` plus the squared sign-orbital distance
`orbitDist ℤˣ ⟦rowMinus X⟧ ⟦rowMinus Y⟧ ^ 2`. -/
theorem orbitDist_permFin2_sq_eq {n : ℕ} (X Y : Matrix (Fin 2) (Fin n) ℝ) :
    MulAction.orbitDist (Equiv.Perm (Fin 2))
        (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 2)) _) X)
        (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 2)) _) Y) ^ 2 =
      ‖rowPlus X - rowPlus Y‖ ^ 2 +
        MulAction.orbitDist ℤˣ (Quotient.mk (MulAction.orbitRel ℤˣ _) (rowMinus X))
          (Quotient.mk (MulAction.orbitRel ℤˣ _) (rowMinus Y)) ^ 2 := by
  have hd : MulAction.orbitDist (Equiv.Perm (Fin 2))
      (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 2)) _) X)
      (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 2)) _) Y) =
      min ‖X - Y‖ ‖X - (Equiv.swap (0 : Fin 2) 1) • Y‖ := by
    rw [orbitDist_eq_iInf]
    let f : Equiv.Perm (Fin 2) → ℝ := fun σ ↦ ‖X - σ • Y‖
    have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨σ, rfl⟩; exact norm_nonneg _⟩
    refine le_antisymm (le_min (by simpa only [f, one_smul] using ciInf_le hbdd 1)
        (ciInf_le hbdd (Equiv.swap 0 1))) ?_
    refine le_ciInf fun σ ↦ ?_
    have hcases : σ = 1 ∨ σ = Equiv.swap 0 1 := by
      have h0 : σ 0 = 0 ∨ σ 0 = 1 := by have := (σ 0).isLt; omega
      have h1 : σ 1 = 0 ∨ σ 1 = 1 := by have := (σ 1).isLt; omega
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; ext i; fin_cases i <;> simp [h0, h1]
      · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    rcases hcases with rfl | rfl
    · rw [one_smul]; exact min_le_left _ _
    · exact min_le_right _ _
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq0 : ‖X - Y‖ ^ 2 =
      ‖rowPlus X - rowPlus Y‖ ^ 2 + ‖rowMinus X - rowMinus Y‖ ^ 2 := by
    rw [← norm_frobEquiv 2 n (X - Y), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp only [frobEquiv_apply, Matrix.sub_apply, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      rowPlus_apply, rowMinus_apply]
    field_simp; rw [hsq2]; ring
  have hsq1 : ‖X - (Equiv.swap (0 : Fin 2) 1) • Y‖ ^ 2 =
      ‖rowPlus X - rowPlus Y‖ ^ 2 + ‖rowMinus X + rowMinus Y‖ ^ 2 := by
    rw [← norm_frobEquiv 2 n (X - (Equiv.swap (0 : Fin 2) 1) • Y), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two]
    have hswap : (Equiv.swap (0 : Fin 2) 1)⁻¹ = Equiv.swap 0 1 := by decide
    simp only [frobEquiv_apply, Matrix.sub_apply, MatrixRowPerm.matrixRowPerm_smul_apply, hswap,
      Equiv.swap_apply_left, Equiv.swap_apply_right, PiLp.sub_apply, PiLp.add_apply,
      Real.norm_eq_abs, sq_abs, rowPlus_apply, rowMinus_apply]
    field_simp; rw [hsq2]; ring
  have hsq_min : MulAction.orbitDist (Equiv.Perm (Fin 2))
      (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 2)) _) X)
      (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 2)) _) Y) ^ 2 =
      min (‖X - Y‖ ^ 2) (‖X - (Equiv.swap (0 : Fin 2) 1) • Y‖ ^ 2) := by
    rw [hd]
    rcases le_total ‖X - Y‖ ‖X - (Equiv.swap (0 : Fin 2) 1) • Y‖ with h | h
    · have hsq : ‖X - Y‖ ^ 2 ≤ ‖X - (Equiv.swap (0 : Fin 2) 1) • Y‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [min_eq_left h, min_eq_left hsq]
    · have hsq : ‖X - (Equiv.swap (0 : Fin 2) 1) • Y‖ ^ 2 ≤ ‖X - Y‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [min_eq_right h, min_eq_right hsq]
  rw [hsq_min, hsq0, hsq1, orbitDist_intUnits_sq_eq, min_add_add_left]

private lemma norm_betaMat_sub_sq {n D : ℕ} (A : Matrix (Fin n) (Fin D) ℝ)
    (X Y : Matrix (Fin 2) (Fin n) ℝ) :
    ‖betaMat A X - betaMat A Y‖ ^ 2 =
      ∑ i : Fin 2, ∑ j : Fin D, (betaMat A X i j - betaMat A Y i j) ^ 2 := by
  rw [← norm_frobEquiv, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [frobEquiv_apply, Real.norm_eq_abs, sq_abs]

private lemma exists_matrices_of_zero_rowPlus {n D : ℕ} (A : Matrix (Fin n) (Fin D) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ∃ X Y : Matrix (Fin 2) (Fin n) ℝ,
      rowPlus X = 0 ∧ rowMinus X = x ∧ rowPlus Y = 0 ∧ rowMinus Y = y ∧
      ‖betaMat A X - betaMat A Y‖ = ‖signRetrievalOp A x - signRetrievalOp A y‖ ∧
      MulAction.orbitDist (Equiv.Perm (Fin 2))
          (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 2)) _) X)
          (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 2)) _) Y) =
        MulAction.orbitDist ℤˣ (Quotient.mk (MulAction.orbitRel ℤˣ _) x)
          (Quotient.mk (MulAction.orbitRel ℤˣ _) y) := by
  let X : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun r k ↦ if r = 0 then x k / √2 else -x k / √2
  let Y : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun r k ↦ if r = 0 then y k / √2 else -y k / √2
  have hx_eq : rowPlus X = 0 ∧ rowMinus X = x := by
    have h := matrix_of_rowPlus_rowMinus (0 : EuclideanSpace ℝ (Fin n)) x
    simpa [X, sub_eq_add_neg, neg_div] using h
  have hy_eq : rowPlus Y = 0 ∧ rowMinus Y = y := by
    have h := matrix_of_rowPlus_rowMinus (0 : EuclideanSpace ℝ (Fin n)) y
    simpa [Y, sub_eq_add_neg, neg_div] using h
  refine ⟨X, Y, hx_eq.1, hx_eq.2, hy_eq.1, hy_eq.2, ?_, ?_⟩
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_betaMat_sub_sq, norm_betaMat_sub_sq_eq, hx_eq.1, hx_eq.2, hy_eq.1, hy_eq.2,
      sub_self, map_zero, norm_zero, zero_pow two_ne_zero, zero_add]
  · refine (sq_eq_sq₀ (MulAction.orbitDist_nonneg _ _) (MulAction.orbitDist_nonneg _ _)).mp ?_
    rw [orbitDist_permFin2_sq_eq, hx_eq.1, hx_eq.2, hy_eq.1, hy_eq.2, sub_self, norm_zero,
      zero_pow two_ne_zero, zero_add]

/-- **Orbit separation equivalence in sign retrieval**: $\beta_A(X) = \mathrm{sort}(XA)$ separates
$S_2$-orbits on $\mathbb{R}^{2 \times n}$ if and only if
$\mathcal{A}(x) = (|\langle x, a_j \rangle|)_j$ separates $\{-1, 1\}$-orbits on $\mathbb{R}^n$. -/
theorem separatesOrbits_betaMat_iff_signRetrievalOp {n D : ℕ} (A : Matrix (Fin n) (Fin D) ℝ) :
    SeparatesOrbits (Equiv.Perm (Fin 2)) (betaMat A) ↔
      SeparatesOrbits ℤˣ (signRetrievalOp A) := by
  constructor
  · intro hsep x y hxy
    obtain ⟨X, Y, _, _, _, _, hnb, hdo⟩ := exists_matrices_of_zero_rowPlus A x y
    have hbeta : betaMat A X = betaMat A Y := by
      have h0 : ‖betaMat A X - betaMat A Y‖ = 0 := by rw [hnb, hxy, sub_self, norm_zero]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hrel := hsep X Y hbeta
    exact orbitDist_eq_zero_iff.mp (hdo ▸ orbitDist_eq_zero_iff.mpr hrel)
  · intro hsep X Y huv
    have hnorm0 : ‖betaMat A X - betaMat A Y‖ ^ 2 = 0 := by
      have hsub : betaMat A X - betaMat A Y = 0 := sub_eq_zero.mpr huv
      rw [hsub, norm_zero, zero_pow two_ne_zero]
    rw [norm_betaMat_sub_sq, norm_betaMat_sub_sq_eq] at hnorm0
    have hplus_norm : ‖Matrix.toEuclideanLin Aᵀ (rowPlus X - rowPlus Y)‖ = 0 := by
      have hle : ‖Matrix.toEuclideanLin Aᵀ (rowPlus X - rowPlus Y)‖ ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg ‖signRetrievalOp A (rowMinus X) - signRetrievalOp A (rowMinus Y)‖]
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have hminus_norm : ‖signRetrievalOp A (rowMinus X) - signRetrievalOp A (rowMinus Y)‖ = 0 := by
      have hle : ‖signRetrievalOp A (rowMinus X) - signRetrievalOp A (rowMinus Y)‖ ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg ‖Matrix.toEuclideanLin Aᵀ (rowPlus X - rowPlus Y)‖]
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have hAT_zero : signRetrievalOp A (rowPlus X - rowPlus Y) = signRetrievalOp A 0 := by
      ext j
      have hj0 := congrArg (fun w : EuclideanSpace ℝ (Fin D) ↦ w j) (norm_eq_zero.mp hplus_norm)
      change Matrix.toEuclideanLin Aᵀ (rowPlus X - rowPlus Y) j = 0 at hj0
      rw [signRetrievalOp_apply, signRetrievalOp_apply, inner_zero_left, abs_zero, abs_eq_zero,
        inner_col_eq_transpose_mulVec, hj0]
    have hplus_orb := hsep (rowPlus X - rowPlus Y) 0 hAT_zero
    have hplus_eq : rowPlus X = rowPlus Y := by
      rcases (orbitRel_intUnits_iff (rowPlus X - rowPlus Y) 0).mp hplus_orb with h | h <;>
        exact sub_eq_zero.mp (by simpa using h)
    have hminus_orb : MulAction.orbitRel ℤˣ _ (rowMinus X) (rowMinus Y) :=
      hsep (rowMinus X) (rowMinus Y) (sub_eq_zero.mp (norm_eq_zero.mp hminus_norm))
    have hdist0 : MulAction.orbitDist (Equiv.Perm (Fin 2))
        (Quotient.mk _ X) (Quotient.mk _ Y) ^ 2 = 0 := by
      rw [orbitDist_permFin2_sq_eq, hplus_eq, sub_self, norm_zero,
        orbitDist_eq_zero_iff.mpr hminus_orb]
      norm_num
    exact orbitDist_eq_zero_iff.mp (sq_eq_zero_iff.mp hdist0)

private lemma norm_transpose_le_singularValues_zero {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin n) ι ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin Mᵀ x‖ ≤ (Matrix.toEuclideanLin M).singularValues 0 * ‖x‖ := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ ι :=
    (Matrix.toEuclideanLin Mᵀ).toContinuousLinearMap
  have hnorm : ‖T‖ = (Matrix.toEuclideanLin M).singularValues 0 := by
    rw [opNorm_eq_singularValues_zero]
    have hadj : LinearMap.adjoint (Matrix.toEuclideanLin M) = Matrix.toEuclideanLin Mᵀ := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; rfl
    change (Matrix.toEuclideanLin Mᵀ).singularValues 0 = (Matrix.toEuclideanLin M).singularValues 0
    rw [← hadj, LinearMap.singularValues_adjoint]
  rw [← hnorm]
  exact T.le_opNorm x

private lemma singularValues_mul_norm_le_transpose {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin n) ι ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.toEuclideanLin M).singularValues (n - 1) * ‖x‖ ≤
      ‖Matrix.toEuclideanLin Mᵀ x‖ := by
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanLin Mᵀ
  have hadj : LinearMap.adjoint (Matrix.toEuclideanLin M) = T := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; rfl
  have hsing : (Matrix.toEuclideanLin M).singularValues (n - 1) = T.singularValues (n - 1) := by
    rw [← hadj, LinearMap.singularValues_adjoint]
  rw [hsing]
  refine LinearMap.singularValues_mul_norm_le_norm_apply T ?_
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hspan : T.rightSingularBasis.spanIndices {i | (i : ℕ) ≤ n - 1} = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [← T.rightSingularBasis.sum_repr' v]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    exact T.rightSingularBasis.mem_spanIndices_of_mem
      (by change (i : ℕ) ≤ n - 1; have := Nat.lt_of_lt_of_eq i.isLt hfin; omega)
  rw [hspan]
  trivial

/-- **Upper Lipschitz constant of sign retrieval**: the sharp upper Lipschitz constant of
`signRetrievalOp A : ℝ^n / {±1} → ℝ^D` is the largest singular value `σ₁(A)`. -/
theorem signRetrievalOp_upper_lipschitz_iff {n D : ℕ} (A : Matrix (Fin n) (Fin D) ℝ)
    {C : ℝ} (hC : 0 ≤ C) :
    (∀ x y : EuclideanSpace ℝ (Fin n),
      ‖signRetrievalOp A x - signRetrievalOp A y‖ ≤
        C * MulAction.orbitDist ℤˣ (Quotient.mk _ x) (Quotient.mk _ y)) ↔
      (Matrix.toEuclideanLin A).singularValues 0 ≤ C := by
  have hbound : ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖signRetrievalOp A x - signRetrievalOp A y‖ ≤
        (Matrix.toEuclideanLin A).singularValues 0 *
          MulAction.orbitDist ℤˣ (Quotient.mk _ x) (Quotient.mk _ y) := by
    intro x y
    have hle : ‖signRetrievalOp A x - signRetrievalOp A y‖ ^ 2 ≤
        ((Matrix.toEuclideanLin A).singularValues 0 *
          MulAction.orbitDist ℤˣ (Quotient.mk _ x) (Quotient.mk _ y)) ^ 2 := by
      rw [mul_pow, orbitDist_intUnits_sq_eq, mul_min_of_nonneg _ _ (sq_nonneg _)]
      refine le_min ?_ ?_
      · have h1 : ‖signRetrievalOp A x - signRetrievalOp A y‖ ^ 2 ≤
            ‖Matrix.toEuclideanLin Aᵀ (x - y)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simp only [PiLp.sub_apply, signRetrievalOp_apply, Real.norm_eq_abs, sq_abs,
            ← inner_col_eq_transpose_mulVec, inner_sub_left]
          rw [← sq_abs (|⟪x, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ| -
                |⟪y, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ|),
            ← sq_abs (⟪x, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ - ⟪y, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) 2
        exact h1.trans <| (pow_le_pow_left₀ (norm_nonneg _)
          (norm_transpose_le_singularValues_zero A (x - y)) 2).trans_eq (mul_pow _ _ _)
      · have h2 : ‖signRetrievalOp A x - signRetrievalOp A y‖ ^ 2 ≤
            ‖Matrix.toEuclideanLin Aᵀ (x + y)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simp only [PiLp.sub_apply, signRetrievalOp_apply, Real.norm_eq_abs, sq_abs,
            ← inner_col_eq_transpose_mulVec, inner_add_left]
          rw [← abs_neg ⟪y, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ, ← sub_neg_eq_add,
            ← sq_abs (|⟪x, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ| -
                |-⟪y, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ|),
            ← sq_abs (⟪x, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ - -⟪y, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) 2
        exact h2.trans <| (pow_le_pow_left₀ (norm_nonneg _)
          (norm_transpose_le_singularValues_zero A (x + y)) 2).trans_eq (mul_pow _ _ _)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (LinearMap.singularValues_nonneg _ 0) (MulAction.orbitDist_nonneg _ _))
      two_ne_zero).mp hle
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) ≤ 0 := by simp
      simpa [(Matrix.toEuclideanLin A).singularValues_of_finrank_le_right hr] using hC
    · let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) :=
        Matrix.toEuclideanLin Aᵀ
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
      let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨0, by rw [hfin]; exact hn⟩
      let u := T.rightSingularBasis i₀
      have hu_norm : ‖u‖ = 1 := T.rightSingularBasis.norm_eq_one i₀
      have hdist_u0 : MulAction.orbitDist ℤˣ (Quotient.mk _ u) (Quotient.mk _ (0 : _)) = 1 := by
        have hsq : MulAction.orbitDist ℤˣ (Quotient.mk _ u) (Quotient.mk _ (0 : _)) ^ 2 = 1 := by
          rw [orbitDist_intUnits_sq_eq]; simp [hu_norm]
        exact (pow_eq_one_iff_of_nonneg (MulAction.orbitDist_nonneg _ _) two_ne_zero).mp hsq
      have hsing : ‖signRetrievalOp A u - signRetrievalOp A 0‖ =
          (Matrix.toEuclideanLin A).singularValues 0 := by
        have h0 : signRetrievalOp A 0 = 0 := by ext j; simp [signRetrievalOp_apply]
        have hnorm : ‖signRetrievalOp A u‖ = ‖T u‖ := by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [signRetrievalOp_apply, inner_col_eq_transpose_mulVec, T]
        have hadj : LinearMap.adjoint (Matrix.toEuclideanLin A) = T := by
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; rfl
        rw [h0, sub_zero, hnorm, T.norm_apply_rightSingularBasis i₀]
        change T.singularValues 0 = (Matrix.toEuclideanLin A).singularValues 0
        rw [← hadj, LinearMap.singularValues_adjoint]
      simpa only [hsing, hdist_u0, mul_one] using h u 0
  · intro hle x y
    exact (hbound x y).trans (mul_le_mul_of_nonneg_right hle (MulAction.orbitDist_nonneg _ _))

/-- **Upper Lipschitz constant of `betaMat`**: `betaMat A` has the same sharp upper Lipschitz
constant `σ₁(A)` as `signRetrievalOp A`. -/
theorem betaMat_upper_lipschitz_iff {n D : ℕ} (A : Matrix (Fin n) (Fin D) ℝ)
    {C : ℝ} (hC : 0 ≤ C) :
    (∀ X Y : Matrix (Fin 2) (Fin n) ℝ,
      ‖betaMat A X - betaMat A Y‖ ≤
        C * MulAction.orbitDist (Equiv.Perm (Fin 2)) (Quotient.mk _ X) (Quotient.mk _ Y)) ↔
      (Matrix.toEuclideanLin A).singularValues 0 ≤ C := by
  constructor
  · intro h
    refine (signRetrievalOp_upper_lipschitz_iff A hC).mp fun x y ↦ ?_
    obtain ⟨X, Y, _, _, _, _, hnb, hdo⟩ := exists_matrices_of_zero_rowPlus A x y
    simpa only [hnb, hdo] using h X Y
  · intro hle X Y
    have hsr := (signRetrievalOp_upper_lipschitz_iff A hC).mpr hle (rowMinus X) (rowMinus Y)
    have hsq : ‖betaMat A X - betaMat A Y‖ ^ 2 ≤
        (C * MulAction.orbitDist (Equiv.Perm (Fin 2))
          (Quotient.mk _ X) (Quotient.mk _ Y)) ^ 2 := by
      rw [norm_betaMat_sub_sq, norm_betaMat_sub_sq_eq, mul_pow, orbitDist_permFin2_sq_eq, mul_add]
      have hplus : ‖Matrix.toEuclideanLin Aᵀ (rowPlus X - rowPlus Y)‖ ^ 2 ≤
          C ^ 2 * ‖rowPlus X - rowPlus Y‖ ^ 2 := by
        have h1 := (norm_transpose_le_singularValues_zero A (rowPlus X - rowPlus Y)).trans
          (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ _)
      have hminus : ‖signRetrievalOp A (rowMinus X) - signRetrievalOp A (rowMinus Y)‖ ^ 2 ≤
          C ^ 2 * MulAction.orbitDist ℤˣ (Quotient.mk _ (rowMinus X))
            (Quotient.mk _ (rowMinus Y)) ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hsr 2).trans_eq (mul_pow _ _ _)
      exact add_le_add hplus hminus
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg hC (MulAction.orbitDist_nonneg _ _)) two_ne_zero).mp hsq

/-- The sign-retrieval lower Lipschitz constant
$\min_{S \subseteq [D]} \sqrt{\sigma_n^2(A_S) + \sigma_n^2(A_{S^\mathrm{c}})}$. -/
noncomputable def signRetrievalLowerBound {n D : ℕ} (A : Matrix (Fin n) (Fin D) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun S : Finset (Fin D) ↦
    √((Matrix.toEuclideanLin (A.submatrix id (Subtype.val : {j // j ∈ S} → Fin D))).singularValues
        (n - 1) ^ 2 +
      (Matrix.toEuclideanLin (A.submatrix id (Subtype.val : {j // j ∈ Sᶜ} → Fin D))).singularValues
        (n - 1) ^ 2)

theorem signRetrievalLowerBound_def {n D : ℕ} (A : Matrix (Fin n) (Fin D) ℝ) :
    signRetrievalLowerBound A =
      Finset.univ.inf' Finset.univ_nonempty fun S : Finset (Fin D) ↦
        √((Matrix.toEuclideanLin
            (A.submatrix id (Subtype.val : {j // j ∈ S} → Fin D))).singularValues (n - 1) ^ 2 +
          (Matrix.toEuclideanLin
            (A.submatrix id (Subtype.val : {j // j ∈ Sᶜ} → Fin D))).singularValues (n - 1) ^ 2) :=
  rfl

theorem signRetrievalLowerBound_nonneg {n D : ℕ} (A : Matrix (Fin n) (Fin D) ℝ) :
    0 ≤ signRetrievalLowerBound A := by
  rw [signRetrievalLowerBound_def, Finset.le_inf'_iff]
  intro _ _; exact Real.sqrt_nonneg _

private lemma abs_add_sub_abs_sub_sq (a b : ℝ) :
    (|b + a| - |b - a|) ^ 2 = 4 * min (a ^ 2) (b ^ 2) := by
  rcases le_total (a ^ 2) (b ^ 2) with h | h
  · rw [min_eq_left h]
    have hprod : (b + a) * (b - a) = b ^ 2 - a ^ 2 := by ring
    have hnonneg : 0 ≤ (b + a) * (b - a) := hprod ▸ sub_nonneg.mpr h
    have habs : |b + a| * |b - a| = b ^ 2 - a ^ 2 := by
      rw [← abs_mul, abs_of_nonneg hnonneg, hprod]
    nlinarith [sq_abs (b + a), sq_abs (b - a)]
  · rw [min_eq_right h]
    have hprod : (b + a) * (b - a) = b ^ 2 - a ^ 2 := by ring
    have hnonpos : (b + a) * (b - a) ≤ 0 := hprod ▸ sub_nonpos.mpr h
    have habs : |b + a| * |b - a| = a ^ 2 - b ^ 2 := by
      rw [← abs_mul, abs_of_nonpos hnonpos, hprod]; ring
    nlinarith [sq_abs (b + a), sq_abs (b - a)]

private lemma signRetrievalOp_sub_sq_sum_split {n D : ℕ} (A : Matrix (Fin n) (Fin D) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (S : Finset (Fin D))
    (hx_eq : S = Finset.univ.filter fun j : Fin D ↦
      0 ≤ ⟪x, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ * ⟪y, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ) :
    ‖signRetrievalOp A x - signRetrievalOp A y‖ ^ 2 =
      ‖Matrix.toEuclideanLin (A.submatrix id (Subtype.val : {j // j ∈ S} → Fin D))ᵀ (x - y)‖ ^ 2 +
      ‖Matrix.toEuclideanLin (A.submatrix id (Subtype.val : {j // j ∈ Sᶜ} → Fin D))ᵀ
        (x + y)‖ ^ 2 := by
  have hS : ∀ j ∈ S,
      (|⟪x, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ| - |⟪y, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ|) ^ 2 =
        ⟪x - y, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ ^ 2 := by
    intro j hj
    rw [hx_eq, Finset.mem_filter] at hj
    have hmul : |⟪x, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ| * |⟪y, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ| =
        ⟪x, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ * ⟪y, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ := by
      rw [← abs_mul, abs_of_nonneg hj.2]
    rw [inner_sub_left]
    nlinarith [sq_abs ⟪x, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ,
      sq_abs ⟪y, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ]
  have hSc : ∀ j ∈ Sᶜ,
      (|⟪x, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ| - |⟪y, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ|) ^ 2 =
        ⟪x + y, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ ^ 2 := by
    intro j hj
    rw [Finset.mem_compl, hx_eq, Finset.mem_filter, not_and, not_le] at hj
    have hneg := hj (Finset.mem_univ j)
    have hmul : |⟪x, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ| * |⟪y, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ| =
        -(⟪x, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ * ⟪y, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ) := by
      rw [← abs_mul, abs_of_neg hneg]
    rw [inner_add_left]
    nlinarith [sq_abs ⟪x, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ,
      sq_abs ⟪y, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_sum_compl S]
  congr 1
  · simp_rw [Real.norm_eq_abs, sq_abs, ← inner_col_eq_transpose_mulVec,
      Matrix.submatrix_apply, id_eq]
    rw [Finset.sum_coe_sort S (fun k ↦ ⟪x - y, WithLp.toLp 2 fun i ↦ A i k⟫_ℝ ^ 2)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simpa only [PiLp.sub_apply, signRetrievalOp_apply] using hS j hj
  · simp_rw [Real.norm_eq_abs, sq_abs, ← inner_col_eq_transpose_mulVec,
      Matrix.submatrix_apply, id_eq]
    rw [Finset.sum_coe_sort Sᶜ (fun k ↦ ⟪x + y, WithLp.toLp 2 fun i ↦ A i k⟫_ℝ ^ 2)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simpa only [PiLp.sub_apply, signRetrievalOp_apply] using hSc j hj

private lemma signRetrievalLowerBound_le_norm {n D : ℕ} (A : Matrix (Fin n) (Fin D) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    signRetrievalLowerBound A * MulAction.orbitDist ℤˣ (Quotient.mk _ x) (Quotient.mk _ y) ≤
      ‖signRetrievalOp A x - signRetrievalOp A y‖ := by
  let cOpt := signRetrievalLowerBound A
  have hcOpt_nonneg : 0 ≤ cOpt := signRetrievalLowerBound_nonneg A
  let S : Finset (Fin D) := Finset.univ.filter fun j : Fin D ↦
    0 ≤ ⟪x, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ * ⟪y, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ
  have hsplit := signRetrievalOp_sub_sq_sum_split A x y S rfl
  let A_S := A.submatrix id (Subtype.val : {j // j ∈ S} → Fin D)
  let A_Sc := A.submatrix id (Subtype.val : {j // j ∈ Sᶜ} → Fin D)
  have hS_sq : (Matrix.toEuclideanLin A_S).singularValues (n - 1) ^ 2 * ‖x - y‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin A_Sᵀ (x - y)‖ ^ 2 :=
    (mul_pow _ _ 2).symm.trans_le (pow_le_pow_left₀
      (mul_nonneg (LinearMap.singularValues_nonneg _ _) (norm_nonneg _))
      (singularValues_mul_norm_le_transpose A_S (x - y)) 2)
  have hSc_sq : (Matrix.toEuclideanLin A_Sc).singularValues (n - 1) ^ 2 * ‖x + y‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin A_Scᵀ (x + y)‖ ^ 2 :=
    (mul_pow _ _ 2).symm.trans_le (pow_le_pow_left₀
      (mul_nonneg (LinearMap.singularValues_nonneg _ _) (norm_nonneg _))
      (singularValues_mul_norm_le_transpose A_Sc (x + y)) 2)
  have hc_le : cOpt ^ 2 ≤
      (Matrix.toEuclideanLin A_S).singularValues (n - 1) ^ 2 +
        (Matrix.toEuclideanLin A_Sc).singularValues (n - 1) ^ 2 := by
    have hinf := Finset.inf'_le (f := fun T : Finset (Fin D) ↦
      √((Matrix.toEuclideanLin (A.submatrix id
            (Subtype.val : {j // j ∈ T} → Fin D))).singularValues (n - 1) ^ 2 +
        (Matrix.toEuclideanLin (A.submatrix id
            (Subtype.val : {j // j ∈ Tᶜ} → Fin D))).singularValues (n - 1) ^ 2))
      (Finset.mem_univ S)
    have hsq := pow_le_pow_left₀ hcOpt_nonneg hinf 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hmin_sq : cOpt ^ 2 * min (‖x - y‖ ^ 2) (‖x + y‖ ^ 2) ≤
      ‖signRetrievalOp A x - signRetrievalOp A y‖ ^ 2 := by
    rw [hsplit]
    calc
      cOpt ^ 2 * min (‖x - y‖ ^ 2) (‖x + y‖ ^ 2)
        ≤ ((Matrix.toEuclideanLin A_S).singularValues (n - 1) ^ 2 +
            (Matrix.toEuclideanLin A_Sc).singularValues (n - 1) ^ 2) *
            min (‖x - y‖ ^ 2) (‖x + y‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hc_le (le_min (sq_nonneg _) (sq_nonneg _))
      _ = (Matrix.toEuclideanLin A_S).singularValues (n - 1) ^ 2 *
            min (‖x - y‖ ^ 2) (‖x + y‖ ^ 2) +
          (Matrix.toEuclideanLin A_Sc).singularValues (n - 1) ^ 2 *
            min (‖x - y‖ ^ 2) (‖x + y‖ ^ 2) := add_mul _ _ _
      _ ≤ (Matrix.toEuclideanLin A_S).singularValues (n - 1) ^ 2 * ‖x - y‖ ^ 2 +
          (Matrix.toEuclideanLin A_Sc).singularValues (n - 1) ^ 2 * ‖x + y‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _))
            (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _))
      _ ≤ ‖Matrix.toEuclideanLin A_Sᵀ (x - y)‖ ^ 2 +
          ‖Matrix.toEuclideanLin A_Scᵀ (x + y)‖ ^ 2 := add_le_add hS_sq hSc_sq
  rw [← orbitDist_intUnits_sq_eq, ← mul_pow] at hmin_sq
  exact (pow_le_pow_iff_left₀ (mul_nonneg hcOpt_nonneg (MulAction.orbitDist_nonneg _ _))
    (norm_nonneg _) two_ne_zero).mp hmin_sq

private lemma le_complement_singularValues_pair {n D : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin D) ℝ) {c : ℝ}
    (hc : ∀ x y : EuclideanSpace ℝ (Fin n),
      c * MulAction.orbitDist ℤˣ (Quotient.mk _ x) (Quotient.mk _ y) ≤
        ‖signRetrievalOp A x - signRetrievalOp A y‖) (S : Finset (Fin D)) :
    c ≤ √((Matrix.toEuclideanLin
        (A.submatrix id (Subtype.val : {j // j ∈ S} → Fin D))).singularValues (n - 1) ^ 2 +
      (Matrix.toEuclideanLin
        (A.submatrix id (Subtype.val : {j // j ∈ Sᶜ} → Fin D))).singularValues (n - 1) ^ 2) := by
  let A_S := A.submatrix id (Subtype.val : {j // j ∈ S} → Fin D)
  let A_Sc := A.submatrix id (Subtype.val : {j // j ∈ Sᶜ} → Fin D)
  let TS : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ {j // j ∈ S} :=
    Matrix.toEuclideanLin A_Sᵀ
  let TSc : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ {j // j ∈ Sᶜ} :=
    Matrix.toEuclideanLin A_Scᵀ
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨n - 1, by rw [hfin]; exact Nat.sub_lt hn zero_lt_one⟩
  let u := TS.rightSingularBasis idx
  let v := TSc.rightSingularBasis idx
  have hu_norm : ‖u‖ = 1 := TS.rightSingularBasis.norm_eq_one idx
  have hv_norm : ‖v‖ = 1 := TSc.rightSingularBasis.norm_eq_one idx
  let x : EuclideanSpace ℝ (Fin n) := u + v
  let y : EuclideanSpace ℝ (Fin n) := -u + v
  have hdist2 : MulAction.orbitDist ℤˣ (Quotient.mk _ x) (Quotient.mk _ y) = 2 := by
    have hsq : MulAction.orbitDist ℤˣ (Quotient.mk _ x) (Quotient.mk _ y) ^ 2 = 4 := by
      rw [orbitDist_intUnits_sq_eq]
      have hxy1 : x - y = (2 : ℝ) • u := by dsimp [x, y]; rw [two_smul]; abel
      have hxy2 : x + y = (2 : ℝ) • v := by dsimp [x, y]; rw [two_smul]; abel
      rw [hxy1, hxy2, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num), hu_norm, hv_norm]
      norm_num
    nlinarith [MulAction.orbitDist_nonneg (G := ℤˣ) (Quotient.mk _ x) (Quotient.mk _ y)]
  have hnum_sq : ‖signRetrievalOp A x - signRetrievalOp A y‖ ^ 2 ≤
      4 * ((Matrix.toEuclideanLin A_S).singularValues (n - 1) ^ 2 +
        (Matrix.toEuclideanLin A_Sc).singularValues (n - 1) ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpt : ∀ j : Fin D,
        ‖(signRetrievalOp A x - signRetrievalOp A y) j‖ ^ 2 =
          4 * min (⟪u, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ ^ 2)
            (⟪v, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ ^ 2) := fun j ↦ by
      simp only [PiLp.sub_apply, signRetrievalOp_apply, Real.norm_eq_abs, sq_abs, x, y,
        inner_add_left, inner_neg_left]
      simpa only [sub_eq_add_neg, add_comm ⟪v, _⟫_ℝ] using
        abs_add_sub_abs_sub_sq ⟪u, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ
          ⟪v, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ
    simp_rw [hpt, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← Finset.sum_add_sum_compl S]
    have hsumS : ∑ j ∈ S, min (⟪u, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ ^ 2)
        (⟪v, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ ^ 2) ≤
        (Matrix.toEuclideanLin A_S).singularValues (n - 1) ^ 2 := by
      calc
        ∑ j ∈ S, min (⟪u, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ ^ 2)
            (⟪v, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ ^ 2)
          ≤ ∑ j ∈ S, ⟪u, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ min_le_left _ _
        _ = ‖TS u‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            dsimp only [TS, A_S]
            simp_rw [Real.norm_eq_abs, sq_abs, ← inner_col_eq_transpose_mulVec,
              Matrix.submatrix_apply, id_eq]
            exact (Finset.sum_coe_sort S fun k ↦ ⟪u, WithLp.toLp 2 fun i ↦ A i k⟫_ℝ ^ 2).symm
        _ = (Matrix.toEuclideanLin A_S).singularValues (n - 1) ^ 2 := by
            have hadj : LinearMap.adjoint (Matrix.toEuclideanLin A_S) = TS := by
              rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; rfl
            rw [TS.norm_apply_rightSingularBasis idx]
            change TS.singularValues (n - 1) ^ 2 =
              (Matrix.toEuclideanLin A_S).singularValues (n - 1) ^ 2
            rw [← hadj, LinearMap.singularValues_adjoint]
    have hsumSc : ∑ j ∈ Sᶜ, min (⟪u, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ ^ 2)
        (⟪v, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ ^ 2) ≤
        (Matrix.toEuclideanLin A_Sc).singularValues (n - 1) ^ 2 := by
      calc
        ∑ j ∈ Sᶜ, min (⟪u, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ ^ 2)
            (⟪v, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ ^ 2)
          ≤ ∑ j ∈ Sᶜ, ⟪v, WithLp.toLp 2 fun i ↦ A i j⟫_ℝ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ min_le_right _ _
        _ = ‖TSc v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            dsimp only [TSc, A_Sc]
            simp_rw [Real.norm_eq_abs, sq_abs, ← inner_col_eq_transpose_mulVec,
              Matrix.submatrix_apply, id_eq]
            exact (Finset.sum_coe_sort Sᶜ fun k ↦ ⟪v, WithLp.toLp 2 fun i ↦ A i k⟫_ℝ ^ 2).symm
        _ = (Matrix.toEuclideanLin A_Sc).singularValues (n - 1) ^ 2 := by
            have hadj : LinearMap.adjoint (Matrix.toEuclideanLin A_Sc) = TSc := by
              rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; rfl
            rw [TSc.norm_apply_rightSingularBasis idx]
            change TSc.singularValues (n - 1) ^ 2 =
              (Matrix.toEuclideanLin A_Sc).singularValues (n - 1) ^ 2
            rw [← hadj, LinearMap.singularValues_adjoint]
    exact add_le_add hsumS hsumSc
  have hnum_le : ‖signRetrievalOp A x - signRetrievalOp A y‖ ≤
      2 * √((Matrix.toEuclideanLin A_S).singularValues (n - 1) ^ 2 +
        (Matrix.toEuclideanLin A_Sc).singularValues (n - 1) ^ 2) := by
    have hsq : ‖signRetrievalOp A x - signRetrievalOp A y‖ ^ 2 ≤
        (2 * √((Matrix.toEuclideanLin A_S).singularValues (n - 1) ^ 2 +
          (Matrix.toEuclideanLin A_Sc).singularValues (n - 1) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  have hc2 := (hc x y).trans hnum_le
  rw [hdist2] at hc2
  linarith

/-- **Optimal lower Lipschitz constant of sign retrieval**: for `0 < n`, `c` is a lower Lipschitz
constant for `signRetrievalOp A : ℝ^n / {±1} → ℝ^D` if and only if
`c ≤ signRetrievalLowerBound A`. -/
theorem signRetrievalOp_lower_lipschitz_iff {n D : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin D) ℝ)
    (c : ℝ) :
    (∀ x y : EuclideanSpace ℝ (Fin n),
      c * MulAction.orbitDist ℤˣ (Quotient.mk _ x) (Quotient.mk _ y) ≤
        ‖signRetrievalOp A x - signRetrievalOp A y‖) ↔
      c ≤ signRetrievalLowerBound A := by
  constructor
  · intro hc
    rw [signRetrievalLowerBound_def, Finset.le_inf'_iff]
    intro S _
    exact le_complement_singularValues_pair hn A hc S
  · intro hc x y
    exact (mul_le_mul_of_nonneg_right hc (MulAction.orbitDist_nonneg _ _)).trans
      (signRetrievalLowerBound_le_norm A x y)

/-- **Optimal lower Lipschitz constant of `betaMat`**: for `0 < n`, `c` is a lower Lipschitz
constant for `betaMat A : ℝ^{2 × n} / S_2 → ℝ^{2 × D}` if and only if
`c ≤ signRetrievalLowerBound A`. -/
theorem betaMat_lower_lipschitz_iff {n D : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin D) ℝ)
    (c : ℝ) :
    (∀ X Y : Matrix (Fin 2) (Fin n) ℝ,
      c * MulAction.orbitDist (Equiv.Perm (Fin 2)) (Quotient.mk _ X) (Quotient.mk _ Y) ≤
        ‖betaMat A X - betaMat A Y‖) ↔
      c ≤ signRetrievalLowerBound A := by
  have hcOpt_le_sig :
      signRetrievalLowerBound A ≤ (Matrix.toEuclideanLin A).singularValues (n - 1) := by
    have hinf := Finset.inf'_le (f := fun T : Finset (Fin D) ↦
      √((Matrix.toEuclideanLin (A.submatrix id
            (Subtype.val : {j // j ∈ T} → Fin D))).singularValues (n - 1) ^ 2 +
        (Matrix.toEuclideanLin (A.submatrix id
            (Subtype.val : {j // j ∈ Tᶜ} → Fin D))).singularValues (n - 1) ^ 2))
      (Finset.mem_univ (∅ : Finset (Fin D)))
    have hempty : (Matrix.toEuclideanLin
        (A.submatrix id (Subtype.val : {j // j ∈ (∅ : Finset (Fin D))} → Fin D))).singularValues
        (n - 1) = 0 := by
      have hr : Module.finrank ℝ (EuclideanSpace ℝ {j // j ∈ (∅ : Finset (Fin D))}) ≤ n - 1 := by
        rw [finrank_euclideanSpace]; simp
      exact LinearMap.singularValues_of_finrank_le _ hr
    have hfull : (Matrix.toEuclideanLin
        (A.submatrix id (Subtype.val : {j // j ∈ (∅ : Finset (Fin D))ᶜ} → Fin D))).singularValues
        (n - 1) = (Matrix.toEuclideanLin A).singularValues (n - 1) := by
      let eqv : {j // j ∈ (∅ : Finset (Fin D))ᶜ} ≃ Fin D :=
        Equiv.subtypeUnivEquiv fun j ↦ by simp
      let e : EuclideanSpace ℝ {j // j ∈ (∅ : Finset (Fin D))ᶜ} ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) :=
        LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eqv
      have hcomp : Matrix.toEuclideanLin
          (A.submatrix id (Subtype.val : {j // j ∈ (∅ : Finset (Fin D))ᶜ} → Fin D)) =
          Matrix.toEuclideanLin A ∘ₗ (e : _ →ₗ[ℝ] _) := by
        ext v i
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
          LinearMap.comp_apply]
        change ∑ x, A i x.1 * v x = ∑ j, A i j * e v j
        refine Fintype.sum_equiv eqv _ _ fun x ↦ ?_
        have hex : e v (eqv x) = v x := by
          simp [e, Equiv.piCongrLeft']
        change A i x.1 * v x = A i (eqv x) * e v (eqv x)
        rw [hex]; rfl
      rw [hcomp, LinearMap.singularValues_comp_linearIsometryEquiv]
    rw [hempty, hfull, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq (LinearMap.singularValues_nonneg _ _)] at hinf
    exact hinf
  constructor
  · intro hc
    refine (signRetrievalOp_lower_lipschitz_iff hn A c).mp fun x y ↦ ?_
    obtain ⟨X, Y, _, _, _, _, hnb, hdo⟩ := exists_matrices_of_zero_rowPlus A x y
    simpa only [hnb, hdo] using hc X Y
  · intro hle X Y
    rcases le_or_gt c 0 with hc0 | hc_pos
    · exact (mul_nonpos_of_nonpos_of_nonneg hc0 (MulAction.orbitDist_nonneg _ _)).trans
        (norm_nonneg _)
    · have hsr := (signRetrievalOp_lower_lipschitz_iff hn A c).mpr hle (rowMinus X) (rowMinus Y)
      have hplus_bd : c * ‖rowPlus X - rowPlus Y‖ ≤
          ‖Matrix.toEuclideanLin Aᵀ (rowPlus X - rowPlus Y)‖ := by
        have h1 := mul_le_mul_of_nonneg_right (hle.trans hcOpt_le_sig)
          (norm_nonneg (rowPlus X - rowPlus Y))
        exact h1.trans (singularValues_mul_norm_le_transpose A (rowPlus X - rowPlus Y))
      have hsq : (c * MulAction.orbitDist (Equiv.Perm (Fin 2))
            (Quotient.mk _ X) (Quotient.mk _ Y)) ^ 2 ≤
          ‖betaMat A X - betaMat A Y‖ ^ 2 := by
        rw [norm_betaMat_sub_sq A X Y, norm_betaMat_sub_sq_eq A X Y, mul_pow,
          orbitDist_permFin2_sq_eq X Y, mul_add]
        have h1 : c ^ 2 * ‖rowPlus X - rowPlus Y‖ ^ 2 ≤
            ‖Matrix.toEuclideanLin Aᵀ (rowPlus X - rowPlus Y)‖ ^ 2 :=
          (mul_pow _ _ 2).symm.trans_le
            (pow_le_pow_left₀ (mul_nonneg hc_pos.le (norm_nonneg _)) hplus_bd 2)
        have h2 : c ^ 2 * MulAction.orbitDist ℤˣ (Quotient.mk _ (rowMinus X))
              (Quotient.mk _ (rowMinus Y)) ^ 2 ≤
            ‖signRetrievalOp A (rowMinus X) - signRetrievalOp A (rowMinus Y)‖ ^ 2 :=
          (mul_pow _ _ 2).symm.trans_le
            (pow_le_pow_left₀ (mul_nonneg hc_pos.le (MulAction.orbitDist_nonneg _ _)) hsr 2)
        exact add_le_add h1 h2
      exact (pow_le_pow_iff_left₀ (mul_nonneg hc_pos.le (MulAction.orbitDist_nonneg _ _))
        (norm_nonneg _) two_ne_zero).mp hsq

/-- The $2 \times 3$ Mercedes--Benz frame matrix with unit-norm columns
$(-\sqrt{3}/2, -1/2)^\top$, $(\sqrt{3}/2, -1/2)^\top$, and $(0, 1)^\top$. -/
noncomputable def mercedesBenzMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(√3 / 2)
    | 0, 1 => √3 / 2
    | 0, 2 => 0
    | 1, 0 => -(1 / 2)
    | 1, 1 => -(1 / 2)
    | 1, 2 => 1

private lemma mercedesBenz_pair_ge_half_of_ne {a b : Fin 3} (hab : a ≠ b)
    (z : EuclideanSpace ℝ (Fin 2)) :
    (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤
      ⟪z, WithLp.toLp 2 fun i ↦ mercedesBenzMatrix i a⟫_ℝ ^ 2 +
        ⟪z, WithLp.toLp 2 fun i ↦ mercedesBenzMatrix i b⟫_ℝ ^ 2 := by
  have hn : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have h0 : ⟪z, WithLp.toLp 2 fun i ↦ mercedesBenzMatrix i 0⟫_ℝ =
      -(√3 / 2) * z 0 - (1 / 2) * z 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [mercedesBenzMatrix]; ring
  have h1 : ⟪z, WithLp.toLp 2 fun i ↦ mercedesBenzMatrix i 1⟫_ℝ =
      (√3 / 2) * z 0 - (1 / 2) * z 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [mercedesBenzMatrix]; ring
  have h2 : ⟪z, WithLp.toLp 2 fun i ↦ mercedesBenzMatrix i 2⟫_ℝ = z 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [mercedesBenzMatrix]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [hn]
  fin_cases a <;> fin_cases b <;> dsimp
  · exact absurd rfl hab
  · rw [h0, h1]; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  · rw [h0, h2]; nlinarith [h3, sq_nonneg ((1 / 2 : ℝ) * z 0 + (√3 / 2) * z 1)]
  · rw [h1, h0]; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  · exact absurd rfl hab
  · rw [h1, h2]; nlinarith [h3, sq_nonneg ((1 / 2 : ℝ) * z 0 - (√3 / 2) * z 1)]
  · rw [h2, h0]; nlinarith [h3, sq_nonneg ((1 / 2 : ℝ) * z 0 + (√3 / 2) * z 1)]
  · rw [h2, h1]; nlinarith [h3, sq_nonneg ((1 / 2 : ℝ) * z 0 - (√3 / 2) * z 1)]
  · exact absurd rfl hab

private lemma mercedesBenz_pair_ge_half {T : Finset (Fin 3)} (hT : 2 ≤ T.card)
    (z : EuclideanSpace ℝ (Fin 2)) :
    (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤
      ∑ j ∈ T, ⟪z, WithLp.toLp 2 fun i ↦ mercedesBenzMatrix i j⟫_ℝ ^ 2 := by
  obtain ⟨a, haT, b, hbT, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hT)
  have hsub : ⟪z, WithLp.toLp 2 fun i ↦ mercedesBenzMatrix i a⟫_ℝ ^ 2 +
      ⟪z, WithLp.toLp 2 fun i ↦ mercedesBenzMatrix i b⟫_ℝ ^ 2 ≤
      ∑ j ∈ T, ⟪z, WithLp.toLp 2 fun i ↦ mercedesBenzMatrix i j⟫_ℝ ^ 2 := by
    rw [← Finset.sum_pair (f := fun j : Fin 3 ↦
      ⟪z, WithLp.toLp 2 fun i ↦ mercedesBenzMatrix i j⟫_ℝ ^ 2) hab]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (by intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> assumption)
      fun _ _ _ ↦ sq_nonneg _
  exact (mercedesBenz_pair_ge_half_of_ne hab z).trans hsub

/-- **Mercedes--Benz lower Lipschitz constant**: for `mercedesBenzMatrix`, the optimal lower
Lipschitz constant equals `1 / √2`. -/
theorem signRetrievalLowerBound_mercedesBenzMatrix :
    signRetrievalLowerBound mercedesBenzMatrix = 1 / √2 := by
  refine le_antisymm ?_ ?_
  · let S : Finset (Fin 3) := {2}
    have hinf := Finset.inf'_le (f := fun T : Finset (Fin 3) ↦
      √((Matrix.toEuclideanLin
          (mercedesBenzMatrix.submatrix id (Subtype.val : {j // j ∈ T} → Fin 3))).singularValues
          1 ^ 2 +
        (Matrix.toEuclideanLin
          (mercedesBenzMatrix.submatrix id (Subtype.val : {j // j ∈ Tᶜ} → Fin 3))).singularValues
          1 ^ 2)) (Finset.mem_univ S)
    have hS1 : (Matrix.toEuclideanLin
        (mercedesBenzMatrix.submatrix id (Subtype.val : {j // j ∈ S} → Fin 3))).singularValues
        1 = 0 := by
      have hr : Module.finrank ℝ (EuclideanSpace ℝ {j // j ∈ S}) ≤ 1 := by
        rw [finrank_euclideanSpace]; simp [S]
      exact LinearMap.singularValues_of_finrank_le _ hr
    have hSc1 : (Matrix.toEuclideanLin
        (mercedesBenzMatrix.submatrix id (Subtype.val : {j // j ∈ Sᶜ} → Fin 3))).singularValues
        1 ^ 2 ≤ 1 / 2 := by
      let z : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
      have hz : ‖z‖ = 1 := by simp [z, PiLp.norm_single]
      have hbd := singularValues_mul_norm_le_transpose
        (mercedesBenzMatrix.submatrix id (Subtype.val : {j // j ∈ Sᶜ} → Fin 3)) z
      rw [show (2 - 1 : ℕ) = 1 from rfl, hz, mul_one] at hbd
      have hsq := pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ 1) hbd 2
      have hnorm_z : ‖Matrix.toEuclideanLin
          (mercedesBenzMatrix.submatrix id (Subtype.val : {j // j ∈ Sᶜ} → Fin 3))ᵀ z‖ ^ 2 =
          1 / 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp_rw [Real.norm_eq_abs, sq_abs, ← inner_col_eq_transpose_mulVec,
          Matrix.submatrix_apply, id_eq]
        rw [Finset.sum_coe_sort Sᶜ
          (fun k ↦ ⟪z, WithLp.toLp 2 fun i ↦ mercedesBenzMatrix i k⟫_ℝ ^ 2)]
        have hSc_eq : Sᶜ = {0, 1} := by decide
        rw [hSc_eq, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
        simp only [z, EuclideanSpace.inner_single_left, mercedesBenzMatrix, Matrix.of_apply]
        norm_num
      exact hsq.trans_eq hnorm_z
    refine hinf.trans ?_
    rw [hS1, zero_pow two_ne_zero, zero_add]
    calc
      √((Matrix.toEuclideanLin
          (mercedesBenzMatrix.submatrix id (Subtype.val : {j // j ∈ Sᶜ} → Fin 3))).singularValues
          1 ^ 2)
        ≤ √(1 / 2 : ℝ) := Real.sqrt_le_sqrt hSc1
      _ = 1 / √2 := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  · rw [signRetrievalLowerBound_def, Finset.le_inf'_iff]
    intro S _
    have hcard : 2 ≤ S.card ∨ 2 ≤ Sᶜ.card := by
      have hsum : S.card + Sᶜ.card = 3 := by
        rw [Finset.card_compl, Fintype.card_fin]
        exact Nat.add_sub_of_le (Finset.card_le_univ S |>.trans_eq (Fintype.card_fin 3))
      omega
    have hhalf : ∀ T : Finset (Fin 3), 2 ≤ T.card →
        (1 / 2 : ℝ) ≤
          (Matrix.toEuclideanLin
            (mercedesBenzMatrix.submatrix id (Subtype.val : {j // j ∈ T} → Fin 3))).singularValues
            1 ^ 2 := by
      intro T hT
      let A_T := mercedesBenzMatrix.submatrix id (Subtype.val : {j // j ∈ T} → Fin 3)
      let TT : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ {j // j ∈ T} :=
        Matrix.toEuclideanLin A_Tᵀ
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
      let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨1, by rw [hfin]; decide⟩
      let u := TT.rightSingularBasis idx
      have hu : ‖u‖ = 1 := TT.rightSingularBasis.norm_eq_one idx
      have hev : ‖TT u‖ ^ 2 = (Matrix.toEuclideanLin A_T).singularValues 1 ^ 2 := by
        have hadj : LinearMap.adjoint (Matrix.toEuclideanLin A_T) = TT := by
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; rfl
        rw [TT.norm_apply_rightSingularBasis idx]
        change TT.singularValues 1 ^ 2 = (Matrix.toEuclideanLin A_T).singularValues 1 ^ 2
        rw [← hadj, LinearMap.singularValues_adjoint]
      have hbd := mercedesBenz_pair_ge_half hT u
      rw [hu, one_pow, mul_one] at hbd
      have hTT : ‖TT u‖ ^ 2 = ∑ j ∈ T, ⟪u, WithLp.toLp 2 fun i ↦ mercedesBenzMatrix i j⟫_ℝ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        dsimp only [TT, A_T]
        simp_rw [Real.norm_eq_abs, sq_abs, ← inner_col_eq_transpose_mulVec,
          Matrix.submatrix_apply, id_eq]
        exact Finset.sum_coe_sort T
          (fun k ↦ ⟪u, WithLp.toLp 2 fun i ↦ mercedesBenzMatrix i k⟫_ℝ ^ 2)
      linarith
    have hsum_ge : (1 / 2 : ℝ) ≤
        (Matrix.toEuclideanLin
          (mercedesBenzMatrix.submatrix id (Subtype.val : {j // j ∈ S} → Fin 3))).singularValues
          1 ^ 2 +
        (Matrix.toEuclideanLin
          (mercedesBenzMatrix.submatrix id (Subtype.val : {j // j ∈ Sᶜ} → Fin 3))).singularValues
          1 ^ 2 := by
      rcases hcard with hS | hSc
      · linarith [hhalf S hS, sq_nonneg ((Matrix.toEuclideanLin
          (mercedesBenzMatrix.submatrix id (Subtype.val : {j // j ∈ Sᶜ} → Fin 3))).singularValues
          1)]
      · linarith [hhalf Sᶜ hSc, sq_nonneg ((Matrix.toEuclideanLin
          (mercedesBenzMatrix.submatrix id (Subtype.val : {j // j ∈ S} → Fin 3))).singularValues
          1)]
    rw [show (1 / √2 : ℝ) = √(1 / 2) by rw [Real.sqrt_div (by norm_num), Real.sqrt_one],
      show (2 - 1 : ℕ) = 1 from rfl]
    exact Real.sqrt_le_sqrt hsum_ge

/-- For the Mercedes--Benz frame `mercedesBenzMatrix`, `betaMat mercedesBenzMatrix` satisfies the
lower Lipschitz bound with constant `1 / √2` (which is sharp by `betaMat_lower_lipschitz_iff` and
`signRetrievalLowerBound_mercedesBenzMatrix`) and separates `S₂`-orbits. -/
theorem betaMat_mercedesBenzMatrix_lower_lipschitz :
    (∀ X Y : Matrix (Fin 2) (Fin 2) ℝ,
      (1 / √2) * MulAction.orbitDist (Equiv.Perm (Fin 2))
          (Quotient.mk _ X) (Quotient.mk _ Y) ≤
        ‖betaMat mercedesBenzMatrix X - betaMat mercedesBenzMatrix Y‖) ∧
      SeparatesOrbits (Equiv.Perm (Fin 2)) (betaMat mercedesBenzMatrix) := by
  have hlow := (betaMat_lower_lipschitz_iff (by decide : 0 < 2) mercedesBenzMatrix (1 / √2)).mpr
    signRetrievalLowerBound_mercedesBenzMatrix.ge
  refine ⟨hlow, fun X Y hXY ↦ orbitDist_eq_zero_iff.mp ?_⟩
  have h := hlow X Y
  rw [hXY, sub_self, norm_zero] at h
  have hnonneg : 0 ≤ MulAction.orbitDist (Equiv.Perm (Fin 2))
      (Quotient.mk _ X) (Quotient.mk _ Y) := MulAction.orbitDist_nonneg _ _
  have hpos : (0 : ℝ) < 1 / √2 := by positivity
  exact le_antisymm (nonpos_of_mul_nonpos_right h hpos) hnonneg

end Example2SignRetrieval

end Papers.arxiv_2410_05446
