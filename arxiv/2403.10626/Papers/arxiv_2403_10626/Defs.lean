module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ahmet I. Seven and İbrahim Ünal,
"Congruence invariants of matrix mutation", arXiv:2403.10626 (v2),
https://arxiv.org/abs/2403.10626 (DOI: https://doi.org/10.1016/j.jpaa.2025.107920).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2403.10626/README.md.
-/

public import PaperLib.Algebra.ClusterScattering.QuasiCartanCompanion
public import PaperLib.Algebra.ClusterScattering.TropicalSeed
public import Papers.arxiv_2403_10626.QuadraticForms

/-!
# Quasi-Cartan Companions, Mutation Equivalence, Skew Form $Q_B$, and Casals' $\delta$-Invariant

This module collects the core definitions of Seven and Ünal (`arXiv:2403.10626v2`) by publicly
importing `Basic` (even-diagonal symmetric matrices, unimodular congruence, and modulo-$4$ normal
forms) and `QuadraticForms` (associated bilinear/quadratic forms and modulo-$2$ subspaces), and
developing quasi-Cartan matrices, skew-symmetric mutation equivalence, the skew quadratic form
$Q_B$, the companion bridge $q_A = Q_B$, and Casals' companion $\mathfrak{S}(B)$ and invariant
$\delta(B)$.

## Main declarations

- `Papers.«arxiv-2403.10626».IsQuasiCartan`, `Papers.«arxiv-2403.10626».IsMutationEquivalent`
- `Papers.«arxiv-2403.10626».diag_mod2_eq_zero_of_skew` (`diag_mod2_eq_zero_of_skew`),
  `Papers.«arxiv-2403.10626».ker_mod2Bilin_eq_ker_mulVecLin`,
  `Papers.«arxiv-2403.10626».skewQuadForm`,
  `Papers.«arxiv-2403.10626».assocQuadForm_eq_skewQuadForm`
- `Papers.«arxiv-2403.10626».casalsUpper`, `Papers.«arxiv-2403.10626».casalsCompanion`,
  `Papers.«arxiv-2403.10626».casalsDelta`

## Source correspondence

- `sec:intro`, `eq:matrix-mutation`: Section 1 of `arXiv:2403.10626v2`.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2403_10626

section QuasiCartanAndCasals

/-- A square integer matrix `A` is a (symmetric) *quasi-Cartan matrix* if `A` is symmetric and
every diagonal entry equals `2`. -/
def IsQuasiCartan {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  A.IsSymm ∧ ∀ i : Fin n, A i i = 2

theorem isQuasiCartan_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    IsQuasiCartan A = (A.IsSymm ∧ ∀ i : Fin n, A i i = 2) := rfl

@[simp, grind =]
theorem isQuasiCartan_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} :
    IsQuasiCartan A ↔ A.IsSymm ∧ ∀ i : Fin n, A i i = 2 := Iff.rfl

/-- Every symmetric quasi-Cartan matrix is even-diagonal symmetric. -/
theorem IsQuasiCartan.isEvenDiagSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : IsQuasiCartan A) : IsEvenDiagSymm A :=
  ⟨h.1, fun i ↦ by rw [h.2 i]; exact even_two⟩

/-- Characterization of `TauCeti.IsQuasiCartanCompanion B A (fun _ ↦ 1)` for skew-symmetric `B`
and symmetric quasi-Cartan `A`. -/
theorem isQuasiCartanCompanion_const_one_iff {n : ℕ} {B A : Matrix (Fin n) (Fin n) ℤ} :
    TauCeti.IsQuasiCartanCompanion B A (fun _ ↦ 1) ↔
      Bᵀ = -B ∧ IsQuasiCartan A ∧ ∀ i j : Fin n, i ≠ j → |A i j| = |B i j| := by
  rw [TauCeti.isQuasiCartanCompanion_iff, Matrix.isSkewSymmetrizer_iff]
  constructor
  · rintro ⟨⟨_, hBskew⟩, hAsym, hdiag, habs⟩
    refine ⟨?_, ⟨?_, hdiag⟩, habs⟩
    · ext i j
      have h := hBskew j i
      simp only [one_mul] at h
      rw [Matrix.transpose_apply, Matrix.neg_apply]
      omega
    · ext i j
      have h := hAsym j i
      simp only [one_mul] at h
      rw [Matrix.transpose_apply]
      exact h
  · rintro ⟨hBskew, ⟨hAsym, hdiag⟩, habs⟩
    refine ⟨⟨fun _ ↦ zero_lt_one, fun i j ↦ ?_⟩, fun i j ↦ ?_, hdiag, habs⟩
    · have h := congr_fun (congr_fun hBskew j) i
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      simp only [one_mul]
      omega
    · simp only [one_mul]
      exact hAsym.apply j i

/-- Two square integer matrices `B` and `B'` are *mutation equivalent* if `B'` is obtained from `B`
by mutating along a finite word `w : List (Fin n)` via `TauCeti.matrixAtWord`. -/
def IsMutationEquivalent {n : ℕ} (B B' : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ w : List (Fin n), B' = TauCeti.matrixAtWord B w

theorem isMutationEquivalent_def {n : ℕ} (B B' : Matrix (Fin n) (Fin n) ℤ) :
    IsMutationEquivalent B B' = ∃ w : List (Fin n), B' = TauCeti.matrixAtWord B w := rfl

@[simp, grind =]
theorem isMutationEquivalent_iff {n : ℕ} {B B' : Matrix (Fin n) (Fin n) ℤ} :
    IsMutationEquivalent B B' ↔ ∃ w : List (Fin n), B' = TauCeti.matrixAtWord B w := Iff.rfl

/-- Reflexivity of mutation equivalence. -/
@[refl]
theorem IsMutationEquivalent.refl {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    IsMutationEquivalent B B :=
  ⟨[], rfl⟩

/-- Symmetry of mutation equivalence, via reversal of the mutation word. -/
@[symm]
theorem IsMutationEquivalent.symm {n : ℕ} {B B' : Matrix (Fin n) (Fin n) ℤ}
    (h : IsMutationEquivalent B B') : IsMutationEquivalent B' B := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨w.reverse, (TauCeti.matrixAtWord_reverse_matrixAtWord B w).symm⟩

/-- Transitivity of mutation equivalence, via word concatenation. -/
@[trans]
theorem IsMutationEquivalent.trans {n : ℕ} {B₁ B₂ B₃ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : IsMutationEquivalent B₁ B₂) (h₂ : IsMutationEquivalent B₂ B₃) :
    IsMutationEquivalent B₁ B₃ := by
  obtain ⟨w₁, rfl⟩ := h₁
  obtain ⟨w₂, rfl⟩ := h₂
  exact ⟨w₁ ++ w₂, (TauCeti.matrixAtWord_append B₁ w₁ w₂).symm⟩

/-- `IsMutationEquivalent` is an equivalence relation on `n × n` integer matrices. -/
theorem equivalence_isMutationEquivalent (n : ℕ) : Equivalence (@IsMutationEquivalent n) :=
  ⟨IsMutationEquivalent.refl, IsMutationEquivalent.symm, IsMutationEquivalent.trans⟩

/-- Equivalence of `IsMutationEquivalent` with the symmetric-transitive closure `Relation.EqvGen`
of single-step mutations `TauCeti.squareMatrixMutation`. -/
theorem isMutationEquivalent_iff_eqvGen {n : ℕ} {B B' : Matrix (Fin n) (Fin n) ℤ} :
    IsMutationEquivalent B B' ↔
      Relation.EqvGen (fun X Y : Matrix (Fin n) (Fin n) ℤ ↦
        ∃ k : Fin n, Y = TauCeti.squareMatrixMutation X k) B B' := by
  constructor
  · rintro ⟨w, rfl⟩
    induction w using List.reverseRecOn with
    | nil => exact Relation.EqvGen.refl B
    | append_singleton u k ih =>
      rw [TauCeti.matrixAtWord_append, TauCeti.matrixAtWord_singleton]
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ ⟨k, rfl⟩)
  · intro h
    induction h with
    | rel _ _ hk => obtain ⟨k, rfl⟩ := hk; exact ⟨[k], rfl⟩
    | refl _ => exact IsMutationEquivalent.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Single-step mutation preserves skew-symmetry `Bᵀ = -B`. -/
theorem squareMatrixMutation_skew {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B)
    (k : Fin n) :
    (TauCeti.squareMatrixMutation B k)ᵀ = -TauCeti.squareMatrixMutation B k := by
  rw [TauCeti.squareMatrixMutation_transpose, hB]
  ext i j
  by_cases hi : i = k
  · subst hi
    rw [Matrix.neg_apply, TauCeti.squareMatrixMutation_apply_row,
      TauCeti.squareMatrixMutation_apply_row, neg_neg]
    simp only [Matrix.neg_apply, neg_neg]
  · by_cases hj : j = k
    · subst hj
      rw [Matrix.neg_apply, TauCeti.squareMatrixMutation_apply_col,
        TauCeti.squareMatrixMutation_apply_col, neg_neg]
      simp only [Matrix.neg_apply, neg_neg]
    · simp only [TauCeti.squareMatrixMutation_apply_of_ne hi hj, Matrix.neg_apply, posPart_neg,
        negPart_neg]
      ring

/-- Mutation equivalence preserves skew-symmetry `Bᵀ = -B`. -/
theorem IsMutationEquivalent.skew {n : ℕ} {B B' : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B)
    (hmut : IsMutationEquivalent B B') : B'ᵀ = -B' := by
  obtain ⟨w, rfl⟩ := hmut
  induction w generalizing B with
  | nil => exact hB
  | cons k w ih => exact ih (squareMatrixMutation_skew hB k)

/-- Diagonal entries of a skew-symmetric integer matrix vanish. -/
theorem diag_eq_zero_of_skew {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B)
    (i : Fin n) : B i i = 0 := by
  have h := congr_fun (congr_fun hB i) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  omega

/-- Modulo-`2` reduction of a skew-symmetric integer matrix is symmetric. -/
theorem isSymm_mod2Map_of_skew {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B) :
    (mod2Map B).IsSymm := by
  ext i j
  have h := congr_fun (congr_fun hB i) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  change (B j i : ZMod 2) = (B i j : ZMod 2)
  rw [h, Int.cast_neg, ZMod.neg_eq_self_mod_two]

/-- Diagonal entries of a skew-symmetric integer matrix vanish modulo `2`. -/
theorem diag_mod2_eq_zero_of_skew {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B)
    (i : Fin n) : (B i i : ZMod 2) = 0 := by
  rw [diag_eq_zero_of_skew hB i, Int.cast_zero]

/-- For a skew-symmetric integer matrix `B`, the kernel of `mod2Bilin B` coincides with the
matrix nullspace `LinearMap.ker (mod2Map B).mulVecLin`. -/
theorem ker_mod2Bilin_eq_ker_mulVecLin {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B) :
    LinearMap.ker (mod2Bilin B) = LinearMap.ker (mod2Map B).mulVecLin := by
  have hsym := isSymm_mod2Map_of_skew hB
  have hbil : ∀ u w : Fin n → ZMod 2, mod2Bilin B u w = (mod2Map B *ᵥ u) ⬝ᵥ w := fun u w ↦ by
    rw [mod2Bilin_apply, dotProduct_mulVec]
    congr 1; ext j
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsym.apply i j, mul_comm]
  ext u
  rw [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  simp only [LinearMap.zero_apply]
  constructor
  · intro hu; ext i
    have hi := hu (Pi.single i 1)
    rwa [hbil, dotProduct_single_one] at hi
  · intro hu w
    rw [hbil, hu, zero_dotProduct]

/-- The `ZMod 2`-valued quadratic form `Q_B` associated to a skew-symmetric integer matrix `B`,
characterized by polar form `mod2Bilin B` and `Q_B(e_i) = 1` on the standard basis vectors. -/
def skewQuadForm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hB : Bᵀ = -B) :
    QuadraticForm (ZMod 2) (Fin n → ZMod 2) :=
  diagQuadForm (fun _ ↦ 1) B (isSymm_mod2Map_of_skew hB) (diag_mod2_eq_zero_of_skew hB)

theorem skewQuadForm_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hB : Bᵀ = -B)
    (u : Fin n → ZMod 2) :
    skewQuadForm B hB u =
      ∑ i : Fin n, (u i) ^ 2 +
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (B i j : ZMod 2) * (u i * u j) := by
  change diagQuadForm (fun _ ↦ 1) B (isSymm_mod2Map_of_skew hB) (diag_mod2_eq_zero_of_skew hB) u = _
  rw [diagQuadForm_apply]
  simp only [one_mul]

@[simp, grind =]
theorem skewQuadForm_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hB : Bᵀ = -B)
    (u : Fin n → ZMod 2) :
    skewQuadForm B hB u =
      ∑ i : Fin n, (u i) ^ 2 +
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (B i j : ZMod 2) * (u i * u j) :=
  skewQuadForm_def B hB u

/-- The polar bilinear form of `skewQuadForm B hB` is `mod2Bilin B`. -/
@[simp]
theorem polarBilin_skewQuadForm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hB : Bᵀ = -B) :
    (skewQuadForm B hB).polarBilin = mod2Bilin B :=
  polarBilin_diagQuadForm _ B _ _

/-- `skewQuadForm B hB` evaluates to `1` on every standard basis vector `Pi.single i 1`. -/
theorem skewQuadForm_single_one {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hB : Bᵀ = -B)
    (i : Fin n) :
    skewQuadForm B hB (Pi.single i (1 : ZMod 2)) = 1 :=
  diagQuadForm_single_one _ B _ _ i

/-- Two `ZMod 2`-quadratic forms with equal polar bilinear forms and equal values on standard
basis vectors `Pi.single i 1` coincide. -/
theorem eq_of_polarBilin_and_single {n : ℕ}
    {Q₁ Q₂ : QuadraticForm (ZMod 2) (Fin n → ZMod 2)}
    (hpol : Q₁.polarBilin = Q₂.polarBilin)
    (hsingle : ∀ i : Fin n, Q₁ (Pi.single i (1 : ZMod 2)) = Q₂ (Pi.single i (1 : ZMod 2))) :
    Q₁ = Q₂ := by
  ext u
  have hu : u = ∑ i ∈ Finset.univ, u i • Pi.single i (1 : ZMod 2) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  rw [QuadraticMap.map_sum, QuadraticMap.map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [QuadraticMap.map_smul, QuadraticMap.map_smul, hsingle i]
  · refine Finset.sum_congr rfl fun ij _ ↦ ?_
    induction ij using Sym2.ind with
    | _ x y =>
      simp only [Sym2.map_mk, QuadraticMap.polarSym2_sym2Mk]
      rw [← QuadraticMap.polarBilin_apply_apply Q₁, ← QuadraticMap.polarBilin_apply_apply Q₂,
        hpol]

/-- Uniqueness of `skewQuadForm B hB`: any `ZMod 2`-quadratic form with polar form `mod2Bilin B`
taking the value `1` on every standard basis vector equals `skewQuadForm B hB`. -/
theorem eq_skewQuadForm_of_polarBilin_and_single {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : Bᵀ = -B) (Q : QuadraticForm (ZMod 2) (Fin n → ZMod 2))
    (hpol : Q.polarBilin = mod2Bilin B)
    (hsingle : ∀ i : Fin n, Q (Pi.single i (1 : ZMod 2)) = 1) :
    Q = skewQuadForm B hB := by
  refine eq_of_polarBilin_and_single ?_ ?_
  · rw [hpol]
    exact (polarBilin_skewQuadForm B hB).symm
  · intro i
    rw [hsingle i, skewQuadForm_single_one B hB i]

/-- Companion quadratic-form identity: for any quasi-Cartan companion `A` of a skew-symmetric
integer matrix `B`, the associated quadratic form `assocQuadForm A ...` coincides with
`skewQuadForm B ...`. -/
theorem assocQuadForm_eq_skewQuadForm {n : ℕ} {B A : Matrix (Fin n) (Fin n) ℤ}
    (hBA : TauCeti.IsQuasiCartanCompanion B A (fun _ ↦ 1)) :
    assocQuadForm A (isQuasiCartanCompanion_const_one_iff.mp hBA).2.1.isEvenDiagSymm =
      skewQuadForm B (isQuasiCartanCompanion_const_one_iff.mp hBA).1 := by
  have hchar := isQuasiCartanCompanion_const_one_iff.mp hBA
  rcases hchar with ⟨hBskew, ⟨hAsym, hAdiag⟩, habs⟩
  have hmod2 : mod2Map A = mod2Map B := by
    ext i j
    rw [mod2Map_apply, mod2Map_apply]
    by_cases hij : i = j
    · subst hij
      rw [hAdiag i, diag_eq_zero_of_skew hBskew i]
      decide
    · rw [← ZMod.intCast_abs_mod_two (A i j), ← ZMod.intCast_abs_mod_two (B i j), habs i j hij]
  have hpol : mod2Bilin A = mod2Bilin B := by
    rw [mod2Bilin_def, mod2Bilin_def, hmod2]
  exact eq_skewQuadForm_of_polarBilin_and_single hBskew _
    (by rw [polarBilin_assocQuadForm, hpol])
    fun i ↦ by
      rw [assocQuadForm_single_one A _ i, hAdiag i]
      decide

/-- Casals' upper-triangular matrix `V(B)` with `1` on the diagonal, `B i j` for `i < j`, and
`0` for `i > j`. -/
def casalsUpper {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if i < j then B i j else if i = j then 1 else 0

theorem casalsUpper_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    casalsUpper B = Matrix.of fun i j ↦ if i < j then B i j else if i = j then 1 else 0 := rfl

@[simp, grind =]
theorem casalsUpper_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    casalsUpper B i j = if i < j then B i j else if i = j then 1 else 0 := rfl

/-- Diagonal entries of `casalsUpper B` equal `1`. -/
theorem casalsUpper_apply_self {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    casalsUpper B i i = 1 := by simp

/-- Upper-triangular entries `i < j` of `casalsUpper B` equal `B i j`. -/
theorem casalsUpper_apply_of_lt {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) {i j : Fin n}
    (hij : i < j) : casalsUpper B i j = B i j := by simp [hij]

/-- Strictly lower-triangular entries `j < i` of `casalsUpper B` equal `0`. -/
theorem casalsUpper_apply_of_gt {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) {i j : Fin n}
    (hij : j < i) : casalsUpper B i j = 0 := by
  simp [not_lt.mpr hij.le, hij.ne']

/-- Casals' quasi-Cartan companion `\mathfrak{S}(B) = V(B) + V(B)ᵀ` of a skew-symmetric
integer matrix `B`. -/
def casalsCompanion {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  casalsUpper B + (casalsUpper B)ᵀ

theorem casalsCompanion_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    casalsCompanion B = casalsUpper B + (casalsUpper B)ᵀ := rfl

@[simp, grind =]
theorem casalsCompanion_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    casalsCompanion B i j = casalsUpper B i j + casalsUpper B j i := rfl

/-- Symmetry of `casalsCompanion B`. -/
@[simp]
theorem transpose_casalsCompanion {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    (casalsCompanion B)ᵀ = casalsCompanion B := by
  ext i j; simp [add_comm]

/-- Diagonal entries of `casalsCompanion B` equal `2`. -/
theorem casalsCompanion_apply_self {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    casalsCompanion B i i = 2 := by simp

/-- Off-diagonal entry formula for `casalsCompanion B`. -/
theorem casalsCompanion_apply_of_lt {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) {i j : Fin n}
    (hij : i < j) : casalsCompanion B i j = B i j := by
  rw [casalsCompanion_apply, casalsUpper_apply_of_lt B hij, casalsUpper_apply_of_gt B hij,
    add_zero]

theorem casalsCompanion_apply_of_gt {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) {i j : Fin n}
    (hij : j < i) : casalsCompanion B i j = B j i := by
  rw [casalsCompanion_apply, casalsUpper_apply_of_gt B hij, casalsUpper_apply_of_lt B hij,
    zero_add]

/-- `casalsCompanion B` is a symmetric quasi-Cartan matrix for every `B`. -/
theorem isQuasiCartan_casalsCompanion {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    IsQuasiCartan (casalsCompanion B) :=
  ⟨transpose_casalsCompanion B, casalsCompanion_apply_self B⟩

/-- `casalsCompanion B` is a quasi-Cartan companion of any skew-symmetric matrix `B`. -/
theorem isQuasiCartanCompanion_casalsCompanion {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : Bᵀ = -B) : TauCeti.IsQuasiCartanCompanion B (casalsCompanion B) (fun _ ↦ 1) := by
  refine isQuasiCartanCompanion_const_one_iff.mpr ⟨hB, isQuasiCartan_casalsCompanion B, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [casalsCompanion_apply_of_lt B hlt]
  · rw [casalsCompanion_apply_of_gt B hgt]
    have hsym := congr_fun (congr_fun hB i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hsym
    rw [← abs_neg (B i j), ← hsym]

/-- Casals' `δ`-invariant `δ(B) = det(\mathfrak{S}(B)) mod 4`. -/
def casalsDelta {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : ZMod 4 :=
  ((casalsCompanion B).det : ZMod 4)

theorem casalsDelta_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    casalsDelta B = ((casalsCompanion B).det : ZMod 4) := rfl

@[simp, grind =]
theorem casalsDelta_eq_det_mod4Map {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    casalsDelta B = (mod4Map (casalsCompanion B)).det := by
  simp [casalsDelta_def]

end QuasiCartanAndCasals

end Papers.arxiv_2403_10626
