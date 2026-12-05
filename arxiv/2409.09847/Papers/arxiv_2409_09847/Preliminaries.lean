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

public import Papers.arxiv_2409_09847.Tiling
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Card

/-!
# Subpatterns, Inclusion Monotonicity, and Plateau Stabilization

This module formalizes finite and infinite subpattern extraction (`submatrixAt`, `subpatternAt`),
pattern sets $P(S, m \times n)$ and $P(T, m \times n)$, transposition symmetry
$|P(T, m \times n)| = |P(T, n \times m)|$, supertile inclusion monotonicity, and the unique
plateau stabilization lemma from Section 2 of Johan Nilsson, *The Pattern Complexity of the
Squiral Tiling* (`arXiv:2409.09847v1`), in Lean with standard Lean axioms.

## Main declarations

- **Subpatterns and pattern sets**:
  `Papers.arxiv_2409_09847.submatrixAt`,
  `Papers.arxiv_2409_09847.subpatternAt`,
  `Papers.arxiv_2409_09847.finitePatterns`,
  `Papers.arxiv_2409_09847.finitePatterns_trans`,
  `Papers.arxiv_2409_09847.tilingPatterns`,
  `Papers.arxiv_2409_09847.squiralPatterns`,
  `Papers.arxiv_2409_09847.squiralPatterns_nonempty`,
  `Papers.arxiv_2409_09847.squiralPatterns_eq_iUnion`,
  `Papers.arxiv_2409_09847.transpose_mem_squiralPatterns_iff`,
  `Papers.arxiv_2409_09847.ncard_squiralPatterns_comm`.
- **Inclusion and plateau stabilization**:
  `Papers.arxiv_2409_09847.squiralSupertile_mem_finitePatterns_succ`,
  `Papers.arxiv_2409_09847.finitePatterns_squiralSupertile_mono`,
  `Papers.arxiv_2409_09847.finitePatterns_squiralSupertile_mono_of_le`,
  `Papers.arxiv_2409_09847.mem_finitePatterns_substMatrix_iff`,
  `Papers.arxiv_2409_09847.finitePatterns_squiralSupertile_rect_eq_add`,
  `Papers.arxiv_2409_09847.finitePatterns_squiralSupertile_eq_add`,
  `Papers.arxiv_2409_09847.finitePatterns_squiralSupertile_rect_eq_squiralPatterns`,
  `Papers.arxiv_2409_09847.finitePatterns_squiralSupertile_eq_squiralPatterns`.

## Source correspondence

- `squiral.tex`:
  - Section 2 (subpatterns $S[r, c, n \times k]$ and $P(S, m \times n)$): `submatrixAt`,
    `subpatternAt`, `finitePatterns`, `tilingPatterns`, `squiralPatterns`.
  - Section 2: `squiralSupertile_mem_finitePatterns_succ`,
    `finitePatterns_squiralSupertile_mono`.
  - Section 2: `finitePatterns_squiralSupertile_eq_add`,
    `finitePatterns_squiralSupertile_eq_squiralPatterns`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_09847

/-! ### 1. Submatrices, 1-indexed subpatterns, and pattern sets -/

/-- Zero-indexed $m \times n$ contiguous submatrix of $S$ with upper-left corner at $(r, c)$. -/
def submatrixAt {M N : ℕ} (S : Matrix (Fin M) (Fin N) (Fin 2)) (r c m n : ℕ)
    (hr : r + m ≤ M) (hc : c + n ≤ N) : Matrix (Fin m) (Fin n) (Fin 2) :=
  Matrix.of fun i j ↦ S ⟨r + i.1, by omega⟩ ⟨c + j.1, by omega⟩

/-- Definitional unfolding of `submatrixAt`. -/
theorem submatrixAt_def {M N : ℕ} (S : Matrix (Fin M) (Fin N) (Fin 2)) (r c m n : ℕ)
    (hr : r + m ≤ M) (hc : c + n ≤ N) :
    submatrixAt S r c m n hr hc =
      Matrix.of fun i j ↦ S ⟨r + i.1, by omega⟩ ⟨c + j.1, by omega⟩ :=
  (rfl)

/-- Entrywise evaluation of `submatrixAt`. -/
@[simp, grind =]
theorem submatrixAt_apply {M N : ℕ} (S : Matrix (Fin M) (Fin N) (Fin 2)) (r c m n : ℕ)
    (hr : r + m ≤ M) (hc : c + n ≤ N) (i : Fin m) (j : Fin n) :
    submatrixAt S r c m n hr hc i j = S ⟨r + i.1, by omega⟩ ⟨c + j.1, by omega⟩ :=
  (rfl)

/-- Transposing `submatrixAt` swaps row/column offsets and window dimensions. -/
@[simp, grind =]
theorem submatrixAt_transpose {M N : ℕ} (S : Matrix (Fin M) (Fin N) (Fin 2)) (r c m n : ℕ)
    (hr : r + m ≤ M) (hc : c + n ≤ N) :
    (submatrixAt S r c m n hr hc).transpose = submatrixAt S.transpose c r n m hc hr :=
  Matrix.ext fun _ _ ↦ rfl

/-- Iterated submatrix extraction adds upper-left offsets. -/
@[simp, grind =]
theorem submatrixAt_submatrixAt {M N : ℕ} (S : Matrix (Fin M) (Fin N) (Fin 2))
    (r₁ c₁ m₁ n₁ : ℕ) (hr₁ : r₁ + m₁ ≤ M) (hc₁ : c₁ + n₁ ≤ N)
    (r₂ c₂ m₂ n₂ : ℕ) (hr₂ : r₂ + m₂ ≤ m₁) (hc₂ : c₂ + n₂ ≤ n₁) :
    submatrixAt (submatrixAt S r₁ c₁ m₁ n₁ hr₁ hc₁) r₂ c₂ m₂ n₂ hr₂ hc₂ =
      submatrixAt S (r₁ + r₂) (c₁ + c₂) m₂ n₂ (by omega) (by omega) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [submatrixAt_apply]
  congr 1
  · exact Fin.ext (Nat.add_assoc r₁ r₂ i.1).symm
  · exact Fin.ext (Nat.add_assoc c₁ c₂ j.1).symm

/-- One-indexed $m \times n$ subpattern $S[r, c, m \times n]$ of a finite pattern $S$ with
upper-left corner at $1$-based row $r \ge 1$ and column $c \ge 1$. -/
def subpatternAt {M N : ℕ} (S : Matrix (Fin M) (Fin N) (Fin 2)) (r c m n : ℕ)
    (hr₁ : 1 ≤ r) (hr : r + m - 1 ≤ M) (hc₁ : 1 ≤ c) (hc : c + n - 1 ≤ N) :
    Matrix (Fin m) (Fin n) (Fin 2) :=
  submatrixAt S (r - 1) (c - 1) m n (by omega) (by omega)

/-- Definitional unfolding of `subpatternAt`. -/
theorem subpatternAt_def {M N : ℕ} (S : Matrix (Fin M) (Fin N) (Fin 2)) (r c m n : ℕ)
    (hr₁ : 1 ≤ r) (hr : r + m - 1 ≤ M) (hc₁ : 1 ≤ c) (hc : c + n - 1 ≤ N) :
    subpatternAt S r c m n hr₁ hr hc₁ hc =
      submatrixAt S (r - 1) (c - 1) m n (by omega) (by omega) :=
  (rfl)

/-- Entrywise evaluation of `subpatternAt`. -/
@[simp, grind =]
theorem subpatternAt_apply {M N : ℕ} (S : Matrix (Fin M) (Fin N) (Fin 2)) (r c m n : ℕ)
    (hr₁ : 1 ≤ r) (hr : r + m - 1 ≤ M) (hc₁ : 1 ≤ c) (hc : c + n - 1 ≤ N)
    (i : Fin m) (j : Fin n) :
    subpatternAt S r c m n hr₁ hr hc₁ hc i j =
      S ⟨r - 1 + i.1, by omega⟩ ⟨c - 1 + j.1, by omega⟩ :=
  (rfl)

/-- The set $P(S, m \times n)$ of all $m \times n$ subpatterns occurring in a finite matrix $S$. -/
def finitePatterns {M N : ℕ} (S : Matrix (Fin M) (Fin N) (Fin 2)) (m n : ℕ) :
    Set (Matrix (Fin m) (Fin n) (Fin 2)) :=
  {X | ∃ (r c : ℕ) (hr : r + m ≤ M) (hc : c + n ≤ N), submatrixAt S r c m n hr hc = X}

/-- Definitional unfolding of `finitePatterns`. -/
theorem finitePatterns_def {M N : ℕ} (S : Matrix (Fin M) (Fin N) (Fin 2)) (m n : ℕ) :
    finitePatterns S m n =
      {X | ∃ (r c : ℕ) (hr : r + m ≤ M) (hc : c + n ≤ N), submatrixAt S r c m n hr hc = X} :=
  (rfl)

/-- Membership characterization for `finitePatterns`. -/
@[simp, grind =]
theorem mem_finitePatterns {M N : ℕ} {S : Matrix (Fin M) (Fin N) (Fin 2)} {m n : ℕ}
    {X : Matrix (Fin m) (Fin n) (Fin 2)} :
    X ∈ finitePatterns S m n ↔
      ∃ (r c : ℕ) (hr : r + m ≤ M) (hc : c + n ≤ N), submatrixAt S r c m n hr hc = X :=
  (Iff.rfl)

/-- Transitivity of subpattern occurrence: if $Y$ occurs in $S$ and $X$ occurs in $Y$, then $X$
occurs in $S$. -/
theorem finitePatterns_trans {M N m₁ n₁ m₂ n₂ : ℕ} {S : Matrix (Fin M) (Fin N) (Fin 2)}
    {Y : Matrix (Fin m₁) (Fin n₁) (Fin 2)} (hY : Y ∈ finitePatterns S m₁ n₁) :
    finitePatterns Y m₂ n₂ ⊆ finitePatterns S m₂ n₂ := by
  rintro X ⟨r₂, c₂, hr₂, hc₂, rfl⟩
  obtain ⟨r₁, c₁, hr₁, hc₁, rfl⟩ := hY
  exact ⟨r₁ + r₂, c₁ + c₂, by omega, by omega,
    (submatrixAt_submatrixAt S r₁ c₁ m₁ n₁ hr₁ hc₁ r₂ c₂ m₂ n₂ hr₂ hc₂).symm⟩

/-- The set $P(S, m \times n)$ of all $m \times n$ finite patterns occurring anywhere in an
infinite tiling $S : \mathbb{Z} \times \mathbb{Z} \to \mathrm{Fin}\,2$. -/
def tilingPatterns (S : ℤ × ℤ → Fin 2) (m n : ℕ) : Set (Matrix (Fin m) (Fin n) (Fin 2)) :=
  {X | ∃ r₀ c₀ : ℤ, Matrix.of (fun i j ↦ S (r₀ + i.1, c₀ + j.1)) = X}

/-- Definitional unfolding of `tilingPatterns`. -/
theorem tilingPatterns_def (S : ℤ × ℤ → Fin 2) (m n : ℕ) :
    tilingPatterns S m n =
      {X | ∃ r₀ c₀ : ℤ, Matrix.of (fun i j ↦ S (r₀ + i.1, c₀ + j.1)) = X} :=
  (rfl)

/-- Membership characterization for `tilingPatterns`. -/
@[simp, grind =]
theorem mem_tilingPatterns {S : ℤ × ℤ → Fin 2} {m n : ℕ}
    {X : Matrix (Fin m) (Fin n) (Fin 2)} :
    X ∈ tilingPatterns S m n ↔
      ∃ r₀ c₀ : ℤ, Matrix.of (fun i j ↦ S (r₀ + i.1, c₀ + j.1)) = X :=
  (Iff.rfl)

/-- The set $P(T, m \times n)$ of all $m \times n$ patterns occurring in the infinite squiral
tiling $T$. -/
def squiralPatterns (m n : ℕ) : Set (Matrix (Fin m) (Fin n) (Fin 2)) :=
  tilingPatterns squiralTiling m n

/-- Definitional unfolding of `squiralPatterns`. -/
theorem squiralPatterns_def (m n : ℕ) :
    squiralPatterns m n = tilingPatterns squiralTiling m n :=
  (rfl)

/-- Membership characterization for `squiralPatterns`. -/
@[simp, grind =]
theorem mem_squiralPatterns {m n : ℕ} {X : Matrix (Fin m) (Fin n) (Fin 2)} :
    X ∈ squiralPatterns m n ↔
      ∃ r₀ c₀ : ℤ, Matrix.of (fun i j ↦ squiralTiling (r₀ + i.1, c₀ + j.1)) = X :=
  (Iff.rfl)

/-- Every set `squiralPatterns m n` is nonempty, witnessed at the origin $(0, 0)$. -/
theorem squiralPatterns_nonempty (m n : ℕ) : (squiralPatterns m n).Nonempty :=
  ⟨Matrix.of fun i j ↦ squiralTiling (i.1, j.1), 0, 0, by simp⟩

/-- The patterns occurring in the infinite squiral tiling $T$ are precisely the union of the
patterns occurring in the finite supertiles $T_k$ over all $k \in \mathbb{N}$. -/
theorem squiralPatterns_eq_iUnion (m n : ℕ) :
    squiralPatterns m n = ⋃ k : ℕ, finitePatterns (squiralSupertile k) m n := by
  ext X
  simp only [mem_squiralPatterns, Set.mem_iUnion, mem_finitePatterns]
  constructor
  · rintro ⟨r₀, c₀, rfl⟩
    let B := max (max r₀.natAbs (r₀ + m).natAbs) (max c₀.natAbs (c₀ + n).natAbs)
    have hk : B ≤ supertileHalfWidth (B + 1) := le_supertileHalfWidth_succ B
    have hhw := two_mul_supertileHalfWidth_add_one (B + 1)
    have hr_lo : -(supertileHalfWidth (B + 1) : ℤ) ≤ r₀ := by omega
    have hr_hi : r₀ + m ≤ (supertileHalfWidth (B + 1) : ℤ) := by omega
    have hc_lo : -(supertileHalfWidth (B + 1) : ℤ) ≤ c₀ := by omega
    have hc_hi : c₀ + n ≤ (supertileHalfWidth (B + 1) : ℤ) := by omega
    have hr_bound : (r₀ + supertileHalfWidth (B + 1)).toNat + m ≤ 3 ^ (B + 1) := by omega
    have hc_bound : (c₀ + supertileHalfWidth (B + 1)).toNat + n ≤ 3 ^ (B + 1) := by omega
    refine ⟨B + 1, (r₀ + supertileHalfWidth (B + 1)).toNat,
      (c₀ + supertileHalfWidth (B + 1)).toNat, hr_bound, hc_bound, Matrix.ext fun i j ↦ ?_⟩
    simp only [submatrixAt_apply, Matrix.of_apply]
    have hi := i.2
    have hj := j.2
    have hri₁ : -(supertileHalfWidth (B + 1) : ℤ) ≤ r₀ + i.1 := by omega
    have hri₂ : r₀ + i.1 ≤ (supertileHalfWidth (B + 1) : ℤ) := by omega
    have hcj₁ : -(supertileHalfWidth (B + 1) : ℤ) ≤ c₀ + j.1 := by omega
    have hcj₂ : c₀ + j.1 ≤ (supertileHalfWidth (B + 1) : ℤ) := by omega
    rw [squiralTiling_eq_centeredSupertile hri₁ hri₂ hcj₁ hcj₂,
      centeredSupertile_of_mem hri₁ hri₂ hcj₁ hcj₂]
    congr 1
    · refine Fin.ext ?_
      change (r₀ + supertileHalfWidth (B + 1)).toNat + i.1 =
        (r₀ + i.1 + supertileHalfWidth (B + 1)).toNat
      omega
    · refine Fin.ext ?_
      change (c₀ + supertileHalfWidth (B + 1)).toNat + j.1 =
        (c₀ + j.1 + supertileHalfWidth (B + 1)).toNat
      omega
  · rintro ⟨k, r, c, hr, hc, rfl⟩
    have hhw := two_mul_supertileHalfWidth_add_one k
    refine ⟨(r : ℤ) - supertileHalfWidth k, (c : ℤ) - supertileHalfWidth k,
      Matrix.ext fun i j ↦ ?_⟩
    simp only [Matrix.of_apply, submatrixAt_apply]
    have hi := i.2
    have hj := j.2
    have hri₁ : -(supertileHalfWidth k : ℤ) ≤ (r : ℤ) - supertileHalfWidth k + i.1 := by omega
    have hri₂ : (r : ℤ) - supertileHalfWidth k + i.1 ≤ (supertileHalfWidth k : ℤ) := by omega
    have hcj₁ : -(supertileHalfWidth k : ℤ) ≤ (c : ℤ) - supertileHalfWidth k + j.1 := by omega
    have hcj₂ : (c : ℤ) - supertileHalfWidth k + j.1 ≤ (supertileHalfWidth k : ℤ) := by omega
    rw [squiralTiling_eq_centeredSupertile hri₁ hri₂ hcj₁ hcj₂,
      centeredSupertile_of_mem hri₁ hri₂ hcj₁ hcj₂]
    congr 1
    · refine Fin.ext ?_
      change ((r : ℤ) - supertileHalfWidth k + i.1 + supertileHalfWidth k).toNat = r + i.1
      omega
    · refine Fin.ext ?_
      change ((c : ℤ) - supertileHalfWidth k + j.1 + supertileHalfWidth k).toNat = c + j.1
      omega

/-- A matrix transpose $X^{\mathsf{T}}$ occurs in `squiralPatterns n m` if and only if $X$ occurs
in `squiralPatterns m n`. -/
@[grind =]
theorem transpose_mem_squiralPatterns_iff {m n : ℕ} {X : Matrix (Fin m) (Fin n) (Fin 2)} :
    X.transpose ∈ squiralPatterns n m ↔ X ∈ squiralPatterns m n := by
  constructor
  · rintro ⟨r₀, c₀, h⟩
    refine ⟨c₀, r₀, Matrix.ext fun i j ↦ ?_⟩
    have hij := congr_fun (congr_fun h j) i
    simp only [Matrix.of_apply, Matrix.transpose_apply] at hij ⊢
    rw [← hij, squiralTiling_swap]
  · rintro ⟨r₀, c₀, rfl⟩
    refine ⟨c₀, r₀, Matrix.ext fun i j ↦ ?_⟩
    simp only [Matrix.of_apply, Matrix.transpose_apply]
    exact squiralTiling_swap _ _

/-- Matrix transposition gives a bijection between $m \times n$ and $n \times m$ squiral patterns,
so $|P(T, m \times n)| = |P(T, n \times m)|$. -/
theorem ncard_squiralPatterns_comm (m n : ℕ) :
    (squiralPatterns m n).ncard = (squiralPatterns n m).ncard := by
  have himg : Matrix.transpose '' squiralPatterns m n = squiralPatterns n m := by
    ext Y
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact transpose_mem_squiralPatterns_iff.mpr hX
    · intro hY
      exact ⟨Y.transpose, transpose_mem_squiralPatterns_iff.mpr hY, Matrix.transpose_transpose Y⟩
  have hinj : Function.Injective (Matrix.transpose :
      Matrix (Fin m) (Fin n) (Fin 2) → Matrix (Fin n) (Fin m) (Fin 2)) :=
    fun _ _ h ↦ by simpa using congrArg Matrix.transpose h
  rw [← himg, Set.ncard_image_of_injective _ hinj]

/-! ### 2. Inclusion monotonicity and plateau stabilization -/

/-- Inclusion of supertiles: for every $n \ge 0$, $T_n$ occurs as a $3^n \times 3^n$ subpattern
of $T_{n+1}$ (specifically at the central block $(1, 1)$ as well as the four cross neighbours). -/
theorem squiralSupertile_mem_finitePatterns_succ (n : ℕ) :
    squiralSupertile n ∈ finitePatterns (squiralSupertile (n + 1)) (3 ^ n) (3 ^ n) := by
  have hp := pow_succ' 3 n
  refine ⟨3 ^ n, 3 ^ n, by omega, by omega, Matrix.ext fun u v ↦ ?_⟩
  simp only [submatrixAt_apply]
  have hr : (1 : Fin 3).1 * 3 ^ n + u.1 < 3 ^ (n + 1) := by
    have := u.2; change 1 * 3 ^ n + u.1 < _; omega
  have hc : (1 : Fin 3).1 * 3 ^ n + v.1 < 3 ^ (n + 1) := by
    have := v.2; change 1 * 3 ^ n + v.1 < _; omega
  have h := squiralSupertile_succ_block n 1 1 u v hr hc
  have hb0 : squiralBlock 0 1 1 = 0 := by simp
  simp only [hb0, ↓reduceIte] at h
  rw [← h]
  congr 1
  · exact Fin.ext (by change 3 ^ n + u.1 = 1 * 3 ^ n + u.1; omega)
  · exact Fin.ext (by change 3 ^ n + v.1 = 1 * 3 ^ n + v.1; omega)

/-- Monotonicity of finite supertile pattern sets:
$P(T_n, m \times k) \subseteq P(T_{n+1}, m \times k)$ for all $n, m, k \in \mathbb{N}$. -/
theorem finitePatterns_squiralSupertile_mono (n m k : ℕ) :
    finitePatterns (squiralSupertile n) m k ⊆ finitePatterns (squiralSupertile (n + 1)) m k :=
  finitePatterns_trans (squiralSupertile_mem_finitePatterns_succ n)

/-- Multi-step monotonicity: $P(T_n, m \times k) \subseteq P(T_{n'}, m \times k)$ whenever
$n \le n'$. -/
theorem finitePatterns_squiralSupertile_mono_of_le {n n' : ℕ} (h : n ≤ n') (m k : ℕ) :
    finitePatterns (squiralSupertile n) m k ⊆ finitePatterns (squiralSupertile n') m k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact Set.Subset.rfl
  | succ d ih => exact ih.trans (finitePatterns_squiralSupertile_mono (n + d) m k)

/-- Every $m \times k$ subpattern of $\mu(S)$ (with $1 \le m \le M$ and $1 \le k \le N$) is a
subpattern of $\mu(b)$ for some $m \times k$ subpattern $b$ of $S$. -/
theorem mem_finitePatterns_substMatrix_iff {M N m k : ℕ}
    (S : Matrix (Fin M) (Fin N) (Fin 2)) (hm₁ : 1 ≤ m) (hm : m ≤ M) (hk₁ : 1 ≤ k) (hk : k ≤ N)
    {a : Matrix (Fin m) (Fin k) (Fin 2)} :
    a ∈ finitePatterns (substMatrix S) m k ↔
      ∃ b ∈ finitePatterns S m k, a ∈ finitePatterns (substMatrix b) m k := by
  constructor
  · rintro ⟨R, C, hR, hC, rfl⟩
    let r₀ := min (R / 3) (M - m)
    let c₀ := min (C / 3) (N - k)
    have hr₀ : r₀ + m ≤ M := by omega
    have hc₀ : c₀ + k ≤ N := by omega
    have hR_sub : (R - 3 * r₀) + m ≤ 3 * m := by omega
    have hC_sub : (C - 3 * c₀) + k ≤ 3 * k := by omega
    refine ⟨submatrixAt S r₀ c₀ m k hr₀ hc₀, ⟨r₀, c₀, hr₀, hc₀, rfl⟩,
      R - 3 * r₀, C - 3 * c₀, hR_sub, hC_sub, ?_⟩
    refine Matrix.ext fun i j ↦ ?_
    simp only [submatrixAt_apply, substMatrix_apply]
    have hi := i.2
    have hj := j.2
    have hR_eq : 3 * r₀ + (R - 3 * r₀ + i.1) = R + i.1 := by omega
    have hC_eq : 3 * c₀ + (C - 3 * c₀ + j.1) = C + j.1 := by omega
    have hdiv_r : r₀ + (R - 3 * r₀ + i.1) / 3 = (R + i.1) / 3 := by
      rw [← hR_eq, add_comm (3 * r₀), Nat.add_mul_div_left _ _ (by omega), add_comm]
    have hmod_r : (R - 3 * r₀ + i.1) % 3 = (R + i.1) % 3 := by
      rw [← hR_eq, add_comm (3 * r₀), Nat.add_mul_mod_self_left]
    have hdiv_c : c₀ + (C - 3 * c₀ + j.1) / 3 = (C + j.1) / 3 := by
      rw [← hC_eq, add_comm (3 * c₀), Nat.add_mul_div_left _ _ (by omega), add_comm]
    have hmod_c : (C - 3 * c₀ + j.1) % 3 = (C + j.1) % 3 := by
      rw [← hC_eq, add_comm (3 * c₀), Nat.add_mul_mod_self_left]
    congr 1
    · congr 1
      · exact Fin.ext hdiv_r
      · exact Fin.ext hdiv_c
    · exact Fin.ext hmod_r
    · exact Fin.ext hmod_c
  · rintro ⟨b, ⟨r₀, c₀, hr₀, hc₀, rfl⟩, R', C', hR', hC', rfl⟩
    refine ⟨3 * r₀ + R', 3 * c₀ + C', by omega, by omega, Matrix.ext fun i j ↦ ?_⟩
    simp only [submatrixAt_apply, substMatrix_apply]
    have hR_eq : 3 * r₀ + R' + i.1 = (R' + i.1) + 3 * r₀ := by omega
    have hC_eq : 3 * c₀ + C' + j.1 = (C' + j.1) + 3 * c₀ := by omega
    have hdiv_r : (3 * r₀ + R' + i.1) / 3 = r₀ + (R' + i.1) / 3 := by
      rw [hR_eq, Nat.add_mul_div_left _ _ (by omega), add_comm]
    have hmod_r : (3 * r₀ + R' + i.1) % 3 = (R' + i.1) % 3 := by
      rw [hR_eq, Nat.add_mul_mod_self_left]
    have hdiv_c : (3 * c₀ + C' + j.1) / 3 = c₀ + (C' + j.1) / 3 := by
      rw [hC_eq, Nat.add_mul_div_left _ _ (by omega), add_comm]
    have hmod_c : (3 * c₀ + C' + j.1) % 3 = (C' + j.1) % 3 := by
      rw [hC_eq, Nat.add_mul_mod_self_left]
    congr 1
    · congr 1
      · exact Fin.ext hdiv_r
      · exact Fin.ext hdiv_c
    · exact Fin.ext hmod_r
    · exact Fin.ext hmod_c

/-- Reindexing bridge identifying `finitePatterns (squiralSupertile (n + 1))` with
`finitePatterns (substMatrix (squiralSupertile n))`. -/
private theorem finitePatterns_squiralSupertile_succ_eq (n m k : ℕ) :
    finitePatterns (squiralSupertile (n + 1)) m k =
      finitePatterns (substMatrix (squiralSupertile n)) m k := by
  have hp := pow_succ' 3 n
  ext X
  simp only [mem_finitePatterns]
  constructor
  · rintro ⟨r, c, hr, hc, rfl⟩
    exact ⟨r, c, by omega, by omega, Matrix.ext fun _ _ ↦ by
      simp only [submatrixAt_apply, squiralSupertile_succ_apply]⟩
  · rintro ⟨r, c, hr, hc, rfl⟩
    exact ⟨r, c, by omega, by omega, Matrix.ext fun _ _ ↦ by
      simp only [submatrixAt_apply, squiralSupertile_succ_apply]⟩

/-- Single-step propagation of a supertile pattern plateau: if $1 \le m \le 3^N$,
$1 \le q \le 3^N$, and $P(T_N, m \times q) = P(T_{N+1}, m \times q)$, then
$P(T_{N+1}, m \times q) = P(T_{N+2}, m \times q)$. -/
private theorem finitePatterns_squiralSupertile_step_plateau {N m q : ℕ}
    (hm₁ : 1 ≤ m) (hm : m ≤ 3 ^ N) (hq₁ : 1 ≤ q) (hq : q ≤ 3 ^ N)
    (hplat : finitePatterns (squiralSupertile N) m q =
      finitePatterns (squiralSupertile (N + 1)) m q) :
    finitePatterns (squiralSupertile (N + 1)) m q =
      finitePatterns (squiralSupertile (N + 2)) m q := by
  apply Set.Subset.antisymm
  · exact finitePatterns_squiralSupertile_mono (N + 1) m q
  · intro a ha
    have hpow : 3 ^ N ≤ 3 ^ (N + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [finitePatterns_squiralSupertile_succ_eq (N + 1),
      mem_finitePatterns_substMatrix_iff _ hm₁ (hm.trans hpow) hq₁ (hq.trans hpow)] at ha
    obtain ⟨b, hb, hab⟩ := ha
    rw [← hplat] at hb
    rw [finitePatterns_squiralSupertile_succ_eq N,
      mem_finitePatterns_substMatrix_iff _ hm₁ hm hq₁ hq]
    exact ⟨b, hb, hab⟩

private theorem finitePatterns_squiralSupertile_step_at {n m q : ℕ}
    (hm₁ : 1 ≤ m) (hm : m ≤ 3 ^ n) (hq₁ : 1 ≤ q) (hq : q ≤ 3 ^ n)
    (hplat : finitePatterns (squiralSupertile n) m q =
      finitePatterns (squiralSupertile (n + 1)) m q) (j : ℕ) :
    finitePatterns (squiralSupertile (n + j)) m q =
      finitePatterns (squiralSupertile (n + j + 1)) m q := by
  induction j with
  | zero => simpa using hplat
  | succ j ih =>
    have hpow : 3 ^ n ≤ 3 ^ (n + j) := Nat.pow_le_pow_right (by omega) (by omega)
    have hstep := finitePatterns_squiralSupertile_step_plateau hm₁ (hm.trans hpow)
      hq₁ (hq.trans hpow) ih
    have h1 : n + (j + 1) = n + j + 1 := by omega
    rw [h1]
    exact hstep

/-- Rectangular plateau stabilization: if $1 \le m \le 3^n$, $1 \le q \le 3^n$, and
$P(T_n, m \times q) = P(T_{n+1}, m \times q)$, then $P(T_n, m \times q) = P(T_{n+k}, m \times q)$
for all $k \in \mathbb{N}$ (in particular for all $k \ge 1$). -/
theorem finitePatterns_squiralSupertile_rect_eq_add {n m q : ℕ}
    (hm₁ : 1 ≤ m) (hm : m ≤ 3 ^ n) (hq₁ : 1 ≤ q) (hq : q ≤ 3 ^ n)
    (hplat : finitePatterns (squiralSupertile n) m q =
      finitePatterns (squiralSupertile (n + 1)) m q) (k : ℕ) :
    finitePatterns (squiralSupertile n) m q = finitePatterns (squiralSupertile (n + k)) m q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact ih.trans (finitePatterns_squiralSupertile_step_at hm₁ hm hq₁ hq hplat k)

/-- Unique plateau lemma: if $1 \le m \le 3^n$ and $P(T_n, m \times m) = P(T_{n+1}, m \times m)$,
then $P(T_n, m \times m) = P(T_{n+k}, m \times m)$ for every integer $k \in \mathbb{N}$
(in particular $k \ge 1$). -/
theorem finitePatterns_squiralSupertile_eq_add {n m : ℕ}
    (hm₁ : 1 ≤ m) (hm : m ≤ 3 ^ n)
    (hplat : finitePatterns (squiralSupertile n) m m =
      finitePatterns (squiralSupertile (n + 1)) m m) (k : ℕ) :
    finitePatterns (squiralSupertile n) m m = finitePatterns (squiralSupertile (n + k)) m m :=
  finitePatterns_squiralSupertile_rect_eq_add hm₁ hm hm₁ hm hplat k

/-- Rectangular plateau stabilization to the infinite squiral tiling: if $1 \le m \le 3^n$,
$1 \le q \le 3^n$, and $P(T_n, m \times q) = P(T_{n+1}, m \times q)$, then
$P(T_n, m \times q) = P(T, m \times q)$. -/
theorem finitePatterns_squiralSupertile_rect_eq_squiralPatterns {n m q : ℕ}
    (hm₁ : 1 ≤ m) (hm : m ≤ 3 ^ n) (hq₁ : 1 ≤ q) (hq : q ≤ 3 ^ n)
    (hplat : finitePatterns (squiralSupertile n) m q =
      finitePatterns (squiralSupertile (n + 1)) m q) :
    finitePatterns (squiralSupertile n) m q = squiralPatterns m q := by
  rw [squiralPatterns_eq_iUnion]
  apply Set.Subset.antisymm
  · exact Set.subset_iUnion (fun k ↦ finitePatterns (squiralSupertile k) m q) n
  · refine Set.iUnion_subset fun j ↦ ?_
    rcases le_or_gt j n with hjn | hnj
    · exact finitePatterns_squiralSupertile_mono_of_le hjn m q
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hnj)
      rw [← finitePatterns_squiralSupertile_rect_eq_add hm₁ hm hq₁ hq hplat k]

/-- Unique plateau corollary: if $1 \le m \le 3^n$ and
$P(T_n, m \times m) = P(T_{n+1}, m \times m)$, then $P(T_n, m \times m) = P(T, m \times m)$. -/
theorem finitePatterns_squiralSupertile_eq_squiralPatterns {n m : ℕ}
    (hm₁ : 1 ≤ m) (hm : m ≤ 3 ^ n)
    (hplat : finitePatterns (squiralSupertile n) m m =
      finitePatterns (squiralSupertile (n + 1)) m m) :
    finitePatterns (squiralSupertile n) m m = squiralPatterns m m :=
  finitePatterns_squiralSupertile_rect_eq_squiralPatterns hm₁ hm hm₁ hm hplat

end Papers.arxiv_2409_09847
