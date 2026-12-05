module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the Squiral Tiling", arXiv:2409.09847, https://arxiv.org/abs/2409.09847v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09847.Preliminaries
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Phase Pattern Sets and Pattern-Extension Bijections

This module formalizes the phase-shifted subpattern sets $P_{i,j}(T, m \times n)$, their
periodicity modulo $3$, transpose symmetry, upper-left truncation, the $3 \times 3$ decomposition
$P(T, m \times n) = \bigcup_{i,j \in \{1,2,3\}} P_{i,j}(T, m \times n)$, and the pattern-extension
bijections (Lemma `lemma:extension` and Example `ex:extension`) from Section 2 of Johan Nilsson,
*The Pattern Complexity of the Squiral Tiling* (`arXiv:2409.09847v1`), in Lean with standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2409_09847.phaseShiftSubmatrix`: phase-shifted submatrix
  $\mu(X)[i, j, m \times n]$ with modulo-$3$ phase offset.
- `Papers.arxiv_2409_09847.phasePatterns`: the phase pattern set $P_{i,j}(T, m \times n)$.
- `Papers.arxiv_2409_09847.phasePatterns_add_mul_three`: modulo-$3$ periodicity of
  `phasePatterns`.
- `Papers.arxiv_2409_09847.squiralPatterns_eq_biUnion_phasePatterns`: union decomposition of
  $P(T, m \times n)$ into the nine phase sets.
- `Papers.arxiv_2409_09847.ncard_phasePatterns_eq_squiralPatterns`: general injective extension
  bijection giving $|P_{i,j}(T, m \times n)| = |P(T, p \times q)|$.
- `Papers.arxiv_2409_09847.ncard_phasePatterns_one_one_mul_three`,
  `Papers.arxiv_2409_09847.ncard_phasePatterns_five_eq_nine`,
  `Papers.arxiv_2409_09847.ncard_phasePatterns_five_eq`,
  `Papers.arxiv_2409_09847.ncard_phasePatterns_extension`: Example `ex:extension` and
  Lemma `lemma:extension`.

## Source correspondence

- `squiral.tex`:
  - Section 2: `phaseShiftSubmatrix`, `phasePatterns`,
    `phasePatterns_add_mul_three`, `phasePatterns_nonempty`,
    `squiralPatterns_eq_biUnion_phasePatterns`.
  - Section 2:
    `ncard_phasePatterns_eq_squiralPatterns`, `ncard_phasePatterns_one_one_mul_three`,
    `ncard_phasePatterns_five_eq_nine`, `ncard_phasePatterns_five_eq`,
    `ncard_phasePatterns_extension`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_09847

/-- The $m \times n$ phase-shifted subpattern of $\mu(X)$ starting at modulo-$3$ offset
$((i - 1) \bmod 3, (j - 1) \bmod 3)$. -/
def phaseShiftSubmatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) (Fin 2)) (i j : ℕ) :
    Matrix (Fin m) (Fin n) (Fin 2) :=
  Matrix.of fun u v ↦
    substMatrix X ⟨(i - 1) % 3 + u.1, by have := u.2; omega⟩
      ⟨(j - 1) % 3 + v.1, by have := v.2; omega⟩

/-- Definitional unfolding of `phaseShiftSubmatrix`. -/
theorem phaseShiftSubmatrix_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) (Fin 2)) (i j : ℕ) :
    phaseShiftSubmatrix X i j =
      Matrix.of fun u v ↦
        substMatrix X ⟨(i - 1) % 3 + u.1, by have := u.2; omega⟩
          ⟨(j - 1) % 3 + v.1, by have := v.2; omega⟩ :=
  (rfl)

/-- Entrywise evaluation of `phaseShiftSubmatrix`. -/
@[simp, grind =]
theorem phaseShiftSubmatrix_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) (Fin 2)) (i j : ℕ)
    (u : Fin m) (v : Fin n) :
    phaseShiftSubmatrix X i j u v =
      substMatrix X ⟨(i - 1) % 3 + u.1, by have := u.2; omega⟩
        ⟨(j - 1) % 3 + v.1, by have := v.2; omega⟩ :=
  (rfl)

/-- For $i, j \in \{1, 2, 3\}$ and $m, n \ge 1$, `phaseShiftSubmatrix X i j` coincides with the
$1$-indexed subpattern $\mu(X)[i, j, m \times n]$. -/
theorem phaseShiftSubmatrix_eq_subpatternAt {m n : ℕ} (X : Matrix (Fin m) (Fin n) (Fin 2))
    {i j : ℕ} (hi : i ∈ Finset.Icc 1 3) (hj : j ∈ Finset.Icc 1 3)
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    phaseShiftSubmatrix X i j =
      subpatternAt (substMatrix X) i j m n
        (Finset.mem_Icc.mp hi).1 (by have := Finset.mem_Icc.mp hi; omega)
        (Finset.mem_Icc.mp hj).1 (by have := Finset.mem_Icc.mp hj; omega) := by
  have hi' := Finset.mem_Icc.mp hi
  have hj' := Finset.mem_Icc.mp hj
  refine Matrix.ext fun u v ↦ ?_
  simp only [phaseShiftSubmatrix_apply, subpatternAt_apply, substMatrix_apply]
  have himod : (i - 1) % 3 = i - 1 := by omega
  have hjmod : (j - 1) % 3 = j - 1 := by omega
  congr 1
  · congr 1
    · refine Fin.ext ?_
      change ((i - 1) % 3 + u.1) / 3 = (i - 1 + u.1) / 3
      rw [himod]
    · refine Fin.ext ?_
      change ((j - 1) % 3 + v.1) / 3 = (j - 1 + v.1) / 3
      rw [hjmod]
  · refine Fin.ext ?_
    change ((i - 1) % 3 + u.1) % 3 = (i - 1 + u.1) % 3
    rw [himod]
  · refine Fin.ext ?_
    change ((j - 1) % 3 + v.1) % 3 = (j - 1 + v.1) % 3
    rw [hjmod]

/-- The phase pattern set
$P_{i,j}(T, m \times n) := \{\mu(x)[i, j, m \times n] : x \in P(T, m \times n)\}$. -/
def phasePatterns (i j m n : ℕ) : Set (Matrix (Fin m) (Fin n) (Fin 2)) :=
  (phaseShiftSubmatrix · i j) '' squiralPatterns m n

/-- Definitional unfolding of `phasePatterns`. -/
theorem phasePatterns_def (i j m n : ℕ) :
    phasePatterns i j m n = (phaseShiftSubmatrix · i j) '' squiralPatterns m n :=
  (rfl)

/-- Membership characterization for `phasePatterns`. -/
@[simp, grind =]
theorem mem_phasePatterns {i j m n : ℕ} {Y : Matrix (Fin m) (Fin n) (Fin 2)} :
    Y ∈ phasePatterns i j m n ↔
      ∃ X ∈ squiralPatterns m n, phaseShiftSubmatrix X i j = Y :=
  (Iff.rfl)

/-- Periodicity of `phasePatterns` modulo $3$ for positive indices $i, j \ge 1$. -/
@[simp, grind =]
theorem phasePatterns_add_mul_three {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (s t m n : ℕ) :
    phasePatterns (i + 3 * s) (j + 3 * t) m n = phasePatterns i j m n := by
  have h1 : (i + 3 * s - 1) % 3 = (i - 1) % 3 := by
    have : i + 3 * s - 1 = (i - 1) + 3 * s := by omega
    rw [this, Nat.add_mul_mod_self_left]
  have h2 : (j + 3 * t - 1) % 3 = (j - 1) % 3 := by
    have : j + 3 * t - 1 = (j - 1) + 3 * t := by omega
    rw [this, Nat.add_mul_mod_self_left]
  have hfun :
      (fun X : Matrix (Fin m) (Fin n) (Fin 2) ↦
        phaseShiftSubmatrix X (i + 3 * s) (j + 3 * t)) =
      (fun X ↦ phaseShiftSubmatrix X i j) := by
    funext X
    refine Matrix.ext fun u v ↦ ?_
    simp only [phaseShiftSubmatrix_apply]
    congr 1
    · refine Fin.ext ?_
      change (i + 3 * s - 1) % 3 + u.1 = (i - 1) % 3 + u.1
      rw [h1]
    · refine Fin.ext ?_
      change (j + 3 * t - 1) % 3 + v.1 = (j - 1) % 3 + v.1
      rw [h2]
  rw [phasePatterns_def, phasePatterns_def, hfun]

/-- Every phase set `phasePatterns i j m n` is nonempty. -/
theorem phasePatterns_nonempty (i j m n : ℕ) : (phasePatterns i j m n).Nonempty :=
  (squiralPatterns_nonempty m n).image _

/-- Every phase set `phasePatterns i j m n` is finite. -/
theorem phasePatterns_finite (i j m n : ℕ) : (phasePatterns i j m n).Finite :=
  Set.toFinite _

/-- Transposing a phase-shifted submatrix swaps row and column phases and dimensions. -/
@[simp, grind =]
theorem phaseShiftSubmatrix_transpose {m n : ℕ} (X : Matrix (Fin m) (Fin n) (Fin 2)) (i j : ℕ) :
    (phaseShiftSubmatrix X i j).transpose = phaseShiftSubmatrix X.transpose j i := by
  refine Matrix.ext fun u v ↦ ?_
  simp only [Matrix.transpose_apply, phaseShiftSubmatrix_apply, ← substMatrix_transpose]

/-- Transpose symmetry for `phasePatterns`. -/
@[grind =]
theorem transpose_mem_phasePatterns_iff {i j m n : ℕ} {Y : Matrix (Fin m) (Fin n) (Fin 2)} :
    Y.transpose ∈ phasePatterns j i n m ↔ Y ∈ phasePatterns i j m n := by
  constructor
  · rintro ⟨X, hX, hYX⟩
    refine ⟨X.transpose, transpose_mem_squiralPatterns_iff.mpr hX, ?_⟩
    simpa [phaseShiftSubmatrix_transpose] using congrArg Matrix.transpose hYX
  · rintro ⟨X, hX, rfl⟩
    exact ⟨X.transpose, transpose_mem_squiralPatterns_iff.mpr hX,
      (phaseShiftSubmatrix_transpose X i j).symm⟩

/-- Upper-left truncation commutes with phase-shifted subpattern extraction: if $m' \le m$,
$n' \le n$, and $Y \in P_{i,j}(T, m \times n)$, then $Y[1, 1, m' \times n'] \in
P_{i,j}(T, m' \times n')$. -/
theorem submatrixAt_zero_mem_phasePatterns {i j m n m' n' : ℕ}
    (hm : m' ≤ m) (hn : n' ≤ n) {Y : Matrix (Fin m) (Fin n) (Fin 2)}
    (hY : Y ∈ phasePatterns i j m n) :
    submatrixAt Y 0 0 m' n' (by omega) (by omega) ∈ phasePatterns i j m' n' := by
  rw [mem_phasePatterns] at hY
  obtain ⟨X, hX, rfl⟩ := hY
  rw [mem_squiralPatterns] at hX
  obtain ⟨r₀, c₀, rfl⟩ := hX
  let X' : Matrix (Fin m') (Fin n') (Fin 2) :=
    Matrix.of fun u v ↦ squiralTiling (r₀ + u.1, c₀ + v.1)
  refine mem_phasePatterns.mpr ⟨X', mem_squiralPatterns.mpr ⟨r₀, c₀, rfl⟩, Matrix.ext fun u v ↦ ?_⟩
  simp only [phaseShiftSubmatrix_apply, submatrixAt_apply, substMatrix_apply, Matrix.of_apply,
    zero_add]
  rfl

/-- Every $m \times n$ pattern in the squiral tiling belongs to one of the nine phase sets
$P_{i,j}(T, m \times n)$ for $i, j \in \{1, 2, 3\}$, and conversely. -/
theorem squiralPatterns_eq_biUnion_phasePatterns (m n : ℕ) :
    squiralPatterns m n =
      ⋃ i ∈ Finset.Icc 1 3, ⋃ j ∈ Finset.Icc 1 3, phasePatterns i j m n := by
  ext Y
  simp only [mem_squiralPatterns, Set.mem_iUnion, Finset.mem_Icc, mem_phasePatterns]
  constructor
  · rintro ⟨r₀, c₀, rfl⟩
    let qr := (r₀ + 1) / 3
    let dr := ((r₀ + 1) % 3).toNat
    let qc := (c₀ + 1) / 3
    let dc := ((c₀ + 1) % 3).toNat
    have hdr : dr < 3 := by omega
    have hdc : dc < 3 := by omega
    let X : Matrix (Fin m) (Fin n) (Fin 2) :=
      Matrix.of fun u v ↦ squiralTiling (qr + u.1, qc + v.1)
    refine ⟨dr + 1, ⟨by omega, by omega⟩, dc + 1, ⟨by omega, by omega⟩, X, ⟨qr, qc, rfl⟩, ?_⟩
    refine Matrix.ext fun u v ↦ ?_
    simp only [phaseShiftSubmatrix_apply, substMatrix_apply, Matrix.of_apply]
    have hfix := congr_fun substTiling_squiralTiling (r₀ + u.1, c₀ + v.1)
    rw [← hfix, substTiling_apply]
    have hq_r : qr + (((dr + 1 - 1) % 3 + u.1) / 3 : ℕ) = (r₀ + u.1 + 1) / 3 := by omega
    have hq_c : qc + (((dc + 1 - 1) % 3 + v.1) / 3 : ℕ) = (c₀ + v.1 + 1) / 3 := by omega
    have hm_r : ((dr + 1 - 1) % 3 + u.1) % 3 = ((r₀ + u.1 + 1) % 3).toNat := by omega
    have hm_c : ((dc + 1 - 1) % 3 + v.1) % 3 = ((c₀ + v.1 + 1) % 3).toNat := by omega
    congr 1
    · exact congrArg squiralTiling (Prod.ext hq_r hq_c)
    · exact Fin.ext hm_r
    · exact Fin.ext hm_c
  · rintro ⟨i, ⟨hi₁, hi₂⟩, j, ⟨hj₁, hj₂⟩, X, ⟨q_r, q_c, rfl⟩, rfl⟩
    let r₀ : ℤ := 3 * q_r + ((i - 1 : ℕ) : ℤ) - 1
    let c₀ : ℤ := 3 * q_c + ((j - 1 : ℕ) : ℤ) - 1
    refine ⟨r₀, c₀, Matrix.ext fun u v ↦ ?_⟩
    simp only [Matrix.of_apply, phaseShiftSubmatrix_apply, substMatrix_apply]
    have hfix := congr_fun substTiling_squiralTiling (r₀ + u.1, c₀ + v.1)
    rw [← hfix, substTiling_apply]
    have hq_r : (r₀ + u.1 + 1) / 3 = q_r + (((i - 1) % 3 + u.1) / 3 : ℕ) := by omega
    have hq_c : (c₀ + v.1 + 1) / 3 = q_c + (((j - 1) % 3 + v.1) / 3 : ℕ) := by omega
    have hm_r : ((r₀ + u.1 + 1) % 3).toNat = ((i - 1) % 3 + u.1) % 3 := by omega
    have hm_c : ((c₀ + v.1 + 1) % 3).toNat = ((j - 1) % 3 + v.1) % 3 := by omega
    congr 1
    · exact congrArg squiralTiling (Prod.ext hq_r hq_c)
    · exact Fin.ext hm_r
    · exact Fin.ext hm_c

/-- General pattern-extension bijection: whenever $p, q \ge 1$, $i, j \in \{1, 2, 3\}$,
$m, n \ge 1$, $i + m - 1 \in \{3p - 2, 3p - 1, 3p\}$, and $j + n - 1 \in \{3q - 2, 3q - 1, 3q\}$,
the phase pattern set $P_{i,j}(T, m \times n)$ is in bijection with $P(T, p \times q)$, so
$|P_{i,j}(T, m \times n)| = |P(T, p \times q)|$. -/
theorem ncard_phasePatterns_eq_squiralPatterns {p q i j m n : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hi : i ∈ Finset.Icc 1 3) (hj : j ∈ Finset.Icc 1 3)
    (hm₁ : 1 ≤ m) (hn₁ : 1 ≤ n)
    (hm : i + m - 1 ∈ ({3 * p - 2, 3 * p - 1, 3 * p} : Set ℕ))
    (hn : j + n - 1 ∈ ({3 * q - 2, 3 * q - 1, 3 * q} : Set ℕ)) :
    (phasePatterns i j m n).ncard = (squiralPatterns p q).ncard := by
  have hi' := Finset.mem_Icc.mp hi
  have hj' := Finset.mem_Icc.mp hj
  have hpm : p ≤ m := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    omega
  have hqn : q ≤ n := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    omega
  have him_le : (i - 1) + m ≤ 3 * p := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    omega
  have hjn_le : (j - 1) + n ≤ 3 * q := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    omega
  have him_ge : 3 * p - 3 ≤ (i - 1) + (m - 1) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    omega
  have hjn_ge : 3 * q - 3 ≤ (j - 1) + (n - 1) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    omega
  let φ : Matrix (Fin p) (Fin q) (Fin 2) → Matrix (Fin m) (Fin n) (Fin 2) :=
    fun Z ↦ submatrixAt (substMatrix Z) (i - 1) (j - 1) m n him_le hjn_le
  have himg : phasePatterns i j m n = φ '' squiralPatterns p q := by
    ext Y
    simp only [mem_phasePatterns, Set.mem_image, mem_squiralPatterns]
    constructor
    · rintro ⟨X, ⟨r₀, c₀, rfl⟩, rfl⟩
      let Z : Matrix (Fin p) (Fin q) (Fin 2) :=
        Matrix.of fun u v ↦ squiralTiling (r₀ + u.1, c₀ + v.1)
      refine ⟨Z, ⟨r₀, c₀, rfl⟩, Matrix.ext fun u v ↦ ?_⟩
      simp only [φ, submatrixAt_apply, phaseShiftSubmatrix_apply,
        substMatrix_apply, Matrix.of_apply]
      have himod : (i - 1) % 3 = i - 1 := by omega
      have hjmod : (j - 1) % 3 = j - 1 := by omega
      congr 1
      · change squiralTiling (r₀ + (((i - 1) + u.1) / 3 : ℕ), c₀ + (((j - 1) + v.1) / 3 : ℕ)) =
          squiralTiling (r₀ + (((i - 1) % 3 + u.1) / 3 : ℕ), c₀ + (((j - 1) % 3 + v.1) / 3 : ℕ))
        rw [himod, hjmod]
      · refine Fin.ext ?_
        change (i - 1 + u.1) % 3 = ((i - 1) % 3 + u.1) % 3
        rw [himod]
      · refine Fin.ext ?_
        change (j - 1 + v.1) % 3 = ((j - 1) % 3 + v.1) % 3
        rw [hjmod]
    · rintro ⟨Z, ⟨r₀, c₀, rfl⟩, rfl⟩
      let X : Matrix (Fin m) (Fin n) (Fin 2) :=
        Matrix.of fun u v ↦ squiralTiling (r₀ + u.1, c₀ + v.1)
      refine ⟨X, ⟨r₀, c₀, rfl⟩, Matrix.ext fun u v ↦ ?_⟩
      simp only [φ, submatrixAt_apply, phaseShiftSubmatrix_apply,
        substMatrix_apply, Matrix.of_apply]
      have himod : (i - 1) % 3 = i - 1 := by omega
      have hjmod : (j - 1) % 3 = j - 1 := by omega
      congr 1
      · change squiralTiling (r₀ + (((i - 1) % 3 + u.1) / 3 : ℕ),
          c₀ + (((j - 1) % 3 + v.1) / 3 : ℕ)) =
          squiralTiling (r₀ + (((i - 1) + u.1) / 3 : ℕ), c₀ + (((j - 1) + v.1) / 3 : ℕ))
        rw [himod, hjmod]
      · refine Fin.ext ?_
        change ((i - 1) % 3 + u.1) % 3 = (i - 1 + u.1) % 3
        rw [himod]
      · refine Fin.ext ?_
        change ((j - 1) % 3 + v.1) % 3 = (j - 1 + v.1) % 3
        rw [hjmod]
  have hinj : Function.Injective φ := by
    intro Z₁ Z₂ hZ
    refine Matrix.ext fun u v ↦ ?_
    let ru : ℕ := if u.1 = 0 then 0 else 3 * u.1 - (i - 1)
    let cv : ℕ := if v.1 = 0 then 0 else 3 * v.1 - (j - 1)
    have hru_lt : ru < m := by
      have hu := u.2
      dsimp only [ru]
      split_ifs <;> omega
    have hcv_lt : cv < n := by
      have hv := v.2
      dsimp only [cv]
      split_ifs <;> omega
    have hdiv_u : ((i - 1) + ru) / 3 = u.1 := by
      have hu := u.2
      dsimp only [ru]
      split_ifs <;> omega
    have hdiv_v : ((j - 1) + cv) / 3 = v.1 := by
      have hv := v.2
      dsimp only [cv]
      split_ifs <;> omega
    have hcell := congr_fun (congr_fun hZ ⟨ru, hru_lt⟩) ⟨cv, hcv_lt⟩
    simp only [φ, submatrixAt_apply, substMatrix_apply] at hcell
    have hZ₁ : Z₁ ⟨((i - 1) + ru) / 3, by omega⟩ ⟨((j - 1) + cv) / 3, by omega⟩ = Z₁ u v := by
      congr 1
      · exact Fin.ext hdiv_u
      · exact Fin.ext hdiv_v
    have hZ₂ : Z₂ ⟨((i - 1) + ru) / 3, by omega⟩ ⟨((j - 1) + cv) / 3, by omega⟩ = Z₂ u v := by
      congr 1
      · exact Fin.ext hdiv_u
      · exact Fin.ext hdiv_v
    rw [hZ₁, hZ₂] at hcell
    exact squiralBlock_injective_at ⟨((i - 1) + ru) % 3, by omega⟩
      ⟨((j - 1) + cv) % 3, by omega⟩ hcell
  rw [himg, Set.ncard_image_of_injective _ hinj]

/-- Aligned $3p \times 3q$ phase cardinality identity:
$|P_{1,1}(T, (3p) \times (3q))| = |P(T, p \times q)|$ for all $p, q \ge 1$. -/
@[simp, grind =]
theorem ncard_phasePatterns_one_one_mul_three {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (phasePatterns 1 1 (3 * p) (3 * q)).ncard = (squiralPatterns p q).ncard := by
  apply ncard_phasePatterns_eq_squiralPatterns hp hq (by decide) (by decide) (by omega) (by omega)
  · simp
  · simp

/-- Cardinality equality $|P_{3,3}(T, 5 \times 5)| = |P_{1,1}(T, 9 \times 9)|$. -/
theorem ncard_phasePatterns_five_eq_nine :
    (phasePatterns 3 3 5 5).ncard = (phasePatterns 1 1 9 9).ncard := by
  have h5 : (phasePatterns 3 3 5 5).ncard = (squiralPatterns 3 3).ncard :=
    ncard_phasePatterns_eq_squiralPatterns (p := 3) (q := 3)
      (by omega) (by omega) (by decide) (by decide) (by omega) (by omega) (by simp) (by simp)
  have h9 : (phasePatterns 1 1 9 9).ncard = (squiralPatterns 3 3).ncard :=
    ncard_phasePatterns_one_one_mul_three (p := 3) (q := 3) (by omega) (by omega)
  exact h5.trans h9.symm

/-- Extension around $3 \times 3$ supertiles: for $i, j \in \{1, 2, 3\}$,
$m \in \{8 - i, 9 - i, 10 - i\}$, and $n \in \{8 - j, 9 - j, 10 - j\}$,
$|P_{3,3}(T, 5 \times 5)| = |P_{i,j}(T, m \times n)|$. -/
theorem ncard_phasePatterns_five_eq {i j m n : ℕ}
    (hi : i ∈ Finset.Icc 1 3) (hj : j ∈ Finset.Icc 1 3)
    (hm : m ∈ ({8 - i, 9 - i, 10 - i} : Set ℕ))
    (hn : n ∈ ({8 - j, 9 - j, 10 - j} : Set ℕ)) :
    (phasePatterns 3 3 5 5).ncard = (phasePatterns i j m n).ncard := by
  have hi' := Finset.mem_Icc.mp hi
  have hj' := Finset.mem_Icc.mp hj
  have h5 : (phasePatterns 3 3 5 5).ncard = (squiralPatterns 3 3).ncard :=
    ncard_phasePatterns_eq_squiralPatterns (p := 3) (q := 3)
      (by omega) (by omega) (by decide) (by decide) (by omega) (by omega) (by simp) (by simp)
  have hmn : (phasePatterns i j m n).ncard = (squiralPatterns 3 3).ncard := by
    apply ncard_phasePatterns_eq_squiralPatterns (p := 3) (q := 3) (by omega) (by omega) hi hj
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn; omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢; omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn ⊢; omega
  exact h5.trans hmn.symm

/-- Pattern extension lemma: for $i, j \in \{1, 2, 3\}$, $m \in \{8 - i, 9 - i, 10 - i\}$,
$n \in \{8 - j, 9 - j, 10 - j\}$, and $s, t \in \mathbb{N}$,
$|P_{3,3}(T, (5 + 3s) \times (5 + 3t))| = |P_{i,j}(T, (m + 3s) \times (n + 3t))|$. -/
theorem ncard_phasePatterns_extension {i j m n : ℕ}
    (hi : i ∈ Finset.Icc 1 3) (hj : j ∈ Finset.Icc 1 3)
    (hm : m ∈ ({8 - i, 9 - i, 10 - i} : Set ℕ))
    (hn : n ∈ ({8 - j, 9 - j, 10 - j} : Set ℕ)) (s t : ℕ) :
    (phasePatterns 3 3 (5 + 3 * s) (5 + 3 * t)).ncard =
      (phasePatterns i j (m + 3 * s) (n + 3 * t)).ncard := by
  have hi' := Finset.mem_Icc.mp hi
  have hj' := Finset.mem_Icc.mp hj
  have h1 : (phasePatterns 3 3 (5 + 3 * s) (5 + 3 * t)).ncard =
      (squiralPatterns (3 + s) (3 + t)).ncard := by
    apply ncard_phasePatterns_eq_squiralPatterns (p := 3 + s) (q := 3 + t)
      (by omega) (by omega) (by decide) (by decide) (by omega) (by omega)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have h2 : (phasePatterns i j (m + 3 * s) (n + 3 * t)).ncard =
      (squiralPatterns (3 + s) (3 + t)).ncard := by
    apply ncard_phasePatterns_eq_squiralPatterns (p := 3 + s) (q := 3 + t)
      (by omega) (by omega) hi hj
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn; omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢; omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn ⊢; omega
  exact h1.trans h2.symm

end Papers.arxiv_2409_09847
