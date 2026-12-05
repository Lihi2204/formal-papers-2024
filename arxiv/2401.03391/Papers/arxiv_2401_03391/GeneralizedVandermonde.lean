module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yansheng Wu, Ziling Heng, Chengju Li,
   Cunsheng Ding, "More MDS codes of non-Reed-Solomon type", arXiv:2401.03391 (v1),
   https://arxiv.org/abs/2401.03391. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.GeneralizedVandermonde
public import PaperLib.LinearAlgebra.Determinant.VandermondeDividedDiff
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Complete Homogeneous Symmetric Polynomials and Generalized Vandermonde Matrices

This module formalizes the multivariate complete homogeneous symmetric polynomials
$P_{r, l}(x_1, \dots, x_l)$ and generalized Vandermonde matrices
$V_{k_1, \dots, k_m}(x_1, \dots, x_{m+1})$ over arbitrary commutative rings in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2401_03391.homogSymNat`: the complete homogeneous symmetric polynomial $P_{r, l}$
  for natural degree $r \in \mathbb{N}$ in $l$ variables, defined by the two-parameter recursion
  $P_{r+1, l+1}(x_1, \dots, x_{l+1}) = x_{l+1} P_{r, l+1}(x_1, \dots, x_{l+1}) +
  P_{r+1, l}(x_1, \dots, x_l)$.
* `Papers.arxiv_2401_03391.homogSymNat_eq_completeHomog`: bridge identifying `homogSymNat` with
  `Finset.completeHomog Finset.univ`.
* `Papers.arxiv_2401_03391.homogSymPoly`: the integer-degree extension $P_{r, l}$ for
  $r \in \mathbb{Z}$, vanishing for $r < 0$.
* `Papers.arxiv_2401_03391.weakCompositions`: the finite set of weak compositions of $r$ into $l$
  nonnegative integer parts.
* `Papers.arxiv_2401_03391.homogSymNat_eq_sum_weakCompositions`: the monomial expansion
  $P_{r, l}(x_1, \dots, x_l) = \sum_{d_1 + \dots + d_l = r} \prod_{j=1}^l x_j^{d_j}$.
* `Papers.arxiv_2401_03391.homogSymNat_comp_equiv`,
  `Papers.arxiv_2401_03391.homogSymPoly_comp_equiv`: permutation invariance of $P_{r, l}$.
* `Papers.arxiv_2401_03391.paperVandermonde`, `Papers.arxiv_2401_03391.genVandermonde`:
  the column-oriented Vandermonde matrix $V(x_1, \dots, x_m)$ and generalized Vandermonde matrix
  $V_{k_1, \dots, k_m}(x_1, \dots, x_{m+1})$.
* `Papers.arxiv_2401_03391.genVandermonde_eq_transpose_matrix_genVandermonde`: bridge identifying
  `genVandermonde k x` with `(Matrix.genVandermonde x (Fin.cases 0 k))ᵀ`.
* `Papers.arxiv_2401_03391.genVandermondeMatrixFactor`,
  `Papers.arxiv_2401_03391.genVandermondeFactor`: the $m \times m$ homogeneous symmetric
  polynomial matrix factor $(P_{k_j - s, s + 1}(x_1, \dots, x_{s+1}))_{1 \le j, s \le m}$ and its
  determinant $D_{k_1, \dots, k_m}(x_1, \dots, x_{m+1})$.
* `Papers.arxiv_2401_03391.det_genVandermonde`: the generalized Vandermonde determinant
  factorization
  $\det V_{k_1, \dots, k_m}(x_1, \dots, x_{m+1}) =
  D_{k_1, \dots, k_m}(x_1, \dots, x_{m+1}) \det V(x_1, \dots, x_{m+1})$.
* `Papers.arxiv_2401_03391.det_genVandermonde_skip_last`,
  `Papers.arxiv_2401_03391.det_genVandermonde_skip_two`: explicit evaluations of generalized
  Vandermonde determinants when the top exponent is shifted by $1$ or $2$.

## Source correspondence

* Section II.B, unnumbered defining equations for $P_{r, l}$:
  `homogSymNat`, `homogSymPoly`, `homogSymPoly_rec`, `homogSymPoly_one_right`,
  `homogSymPoly_zero`, `homogSymPoly_neg`.
* Section II.B, Equation (3): `homogSymNat_eq_sum_weakCompositions` and
  `homogSymPoly_natCast_eq_sum_weakCompositions`.
* Section II.B, Lemma 2: `det_genVandermonde`.
* Section IV, proof of Theorem 7 Case (7) (lines 511–534): `det_genVandermonde_skip_last` and
  `det_genVandermonde_skip_two`.
-/

public section

namespace Papers.arxiv_2401_03391

open Finset Matrix

/-! ### Complete homogeneous symmetric polynomials -/

/-- The multivariate complete homogeneous symmetric polynomial $P_{r, l}(x_1, \dots, x_l)$ of
natural degree $r \in \mathbb{N}$ in $l$ variables over a commutative semiring, defined by
recursion on $r$ and $l$. -/
def homogSymNat {R : Type*} [CommSemiring R] : ℕ → ∀ l : ℕ, (Fin l → R) → R
  | 0, _, _ => 1
  | _ + 1, 0, _ => 0
  | r + 1, l + 1, x =>
      x (Fin.last l) * homogSymNat r (l + 1) x + homogSymNat (r + 1) l (x ∘ Fin.castSucc)

@[simp]
theorem homogSymNat_zero_left {R : Type*} [CommSemiring R] (l : ℕ) (x : Fin l → R) :
    homogSymNat 0 l x = 1 := by
  rw [homogSymNat]

@[simp]
theorem homogSymNat_succ_zero {R : Type*} [CommSemiring R] (r : ℕ) (x : Fin 0 → R) :
    homogSymNat (r + 1) 0 x = 0 := by
  rw [homogSymNat]

theorem homogSymNat_succ_succ {R : Type*} [CommSemiring R] (r l : ℕ) (x : Fin (l + 1) → R) :
    homogSymNat (r + 1) (l + 1) x =
      x (Fin.last l) * homogSymNat r (l + 1) x + homogSymNat (r + 1) l (x ∘ Fin.castSucc) := by
  rw [homogSymNat]

@[simp]
theorem homogSymNat_one_right {R : Type*} [CommSemiring R] (r : ℕ) (x : Fin 1 → R) :
    homogSymNat r 1 x = x 0 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [homogSymNat_succ_succ, ih, homogSymNat_succ_zero, add_zero]
    change x 0 * x 0 ^ r = x 0 ^ (r + 1)
    rw [pow_succ']

/-- The recursively defined polynomial `homogSymNat r l x` coincides with the canonical complete
homogeneous symmetric polynomial `Finset.completeHomog Finset.univ x r`. -/
theorem homogSymNat_eq_completeHomog {R : Type*} [CommSemiring R] (r l : ℕ) (x : Fin l → R) :
    homogSymNat r l x = Finset.completeHomog Finset.univ x r := by
  induction r generalizing l with
  | zero =>
    rw [homogSymNat_zero_left, Finset.completeHomog_zero]
  | succ r ihr =>
    induction l with
    | zero =>
      rw [homogSymNat_succ_zero, Finset.univ_eq_empty, Finset.completeHomog_empty_succ]
    | succ l ihl =>
      have huniv :
          (Finset.univ : Finset (Fin (l + 1))) =
            insert (Fin.last l) (Finset.univ.map Fin.castSuccEmb) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
          true_and, true_iff]
        exact Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i
      have hnotmem : Fin.last l ∉ (Finset.univ : Finset (Fin l)).map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Finset.mem_univ, Fin.castSuccEmb_apply, true_and, not_exists]
        intro j
        exact ne_of_lt (Fin.castSucc_lt_last j)
      rw [homogSymNat_succ_succ, ihr (l + 1) x, ihl (x ∘ Fin.castSucc), huniv,
        Finset.completeHomog_insert_succ hnotmem, Finset.completeHomog_map, add_comm]
      rfl

/-- The multivariate complete homogeneous symmetric polynomial $P_{r, l}(x_1, \dots, x_l)$ of
integer degree $r \in \mathbb{Z}$ in $l$ variables, equal to $0$ when $r < 0$ and to
`homogSymNat r.toNat l x` when $r \ge 0$. -/
def homogSymPoly {R : Type*} [CommSemiring R] (r : ℤ) (l : ℕ) (x : Fin l → R) : R :=
  if r < 0 then 0 else homogSymNat r.toNat l x

theorem homogSymPoly_def {R : Type*} [CommSemiring R] (r : ℤ) (l : ℕ) (x : Fin l → R) :
    homogSymPoly r l x = if r < 0 then 0 else homogSymNat r.toNat l x := by
  rfl

@[simp]
theorem homogSymPoly_of_lt_zero {R : Type*} [CommSemiring R] {r : ℤ} (hr : r < 0) (l : ℕ)
    (x : Fin l → R) : homogSymPoly r l x = 0 := by
  simp [homogSymPoly, hr]

/-- For any positive integer $s > 0$, $P_{-s, l}(x_1, \dots, x_l) = 0$. -/
theorem homogSymPoly_neg {R : Type*} [CommSemiring R] {s : ℕ} (hs : 0 < s) (l : ℕ)
    (x : Fin l → R) : homogSymPoly (-(s : ℤ)) l x = 0 := by
  apply homogSymPoly_of_lt_zero
  omega

@[simp]
theorem homogSymPoly_zero {R : Type*} [CommSemiring R] (l : ℕ) (x : Fin l → R) :
    homogSymPoly 0 l x = 1 := by
  simp [homogSymPoly]

@[simp]
theorem homogSymPoly_natCast {R : Type*} [CommSemiring R] (r l : ℕ) (x : Fin l → R) :
    homogSymPoly (r : ℤ) l x = homogSymNat r l x := by
  simp [homogSymPoly]

/-- In one variable, $P_{r, 1}(x_1) = x_1^r$ for every natural degree $r \ge 0$. -/
theorem homogSymPoly_one_right {R : Type*} [CommSemiring R] (r : ℕ) (x : Fin 1 → R) :
    homogSymPoly (r : ℤ) 1 x = x 0 ^ r := by
  simp

/-- The two-parameter recurrence $P_{r, l+1}(x_1, \dots, x_{l+1}) =
x_{l+1} P_{r-1, l+1}(x_1, \dots, x_{l+1}) + P_{r, l}(x_1, \dots, x_l)$ holds for all integer
degrees $r \in \mathbb{Z}$. -/
theorem homogSymPoly_succ_right {R : Type*} [CommSemiring R] (r : ℤ) (l : ℕ)
    (x : Fin (l + 1) → R) :
    homogSymPoly r (l + 1) x =
      x (Fin.last l) * homogSymPoly (r - 1) (l + 1) x +
        homogSymPoly r l (x ∘ Fin.castSucc) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hr1 : r - 1 < 0 := by omega
    simp [hr, hr1]
  · simp
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = (n : ℤ) + 1 := ⟨(r - 1).toNat, by omega⟩
    have hsub : ((n : ℤ) + 1) - 1 = (n : ℤ) := by ring
    have hcast : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hsub, hcast, homogSymPoly_natCast, homogSymPoly_natCast, homogSymPoly_natCast,
      homogSymNat_succ_succ]

/-- The defining recurrence for $P_{r, l+1}$ at any nonzero integer degree $r \ne 0$. -/
theorem homogSymPoly_rec {R : Type*} [CommSemiring R] {r : ℤ} (hr : r ≠ 0) (l : ℕ)
    (x : Fin (l + 1) → R) :
    homogSymPoly r (l + 1) x =
      x (Fin.last l) * homogSymPoly (r - 1) (l + 1) x +
        homogSymPoly r l (x ∘ Fin.castSucc) := by
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · have hlt1 : r - 1 < 0 := by omega
    simp [hlt, hlt1]
  · exact homogSymPoly_succ_right r l x

/-! ### Monomial expansion over weak compositions -/

/-- The finite set of weak compositions of $r \in \mathbb{N}$ into $l$ parts, represented as
tuples $d : \mathrm{Fin}\ l \to \mathbb{N}$ with $\sum_{j} d_j = r$. -/
def weakCompositions (l r : ℕ) : Finset (Fin l → ℕ) :=
  (Fintype.piFinset fun _ : Fin l ↦ Finset.range (r + 1)).filter (fun d ↦ ∑ j : Fin l, d j = r)

@[simp]
theorem mem_weakCompositions {l r : ℕ} {d : Fin l → ℕ} :
    d ∈ weakCompositions l r ↔ ∑ j : Fin l, d j = r := by
  simp only [weakCompositions, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro hsum j
  have hj : d j ≤ ∑ i : Fin l, d i :=
    Finset.single_le_sum (fun i _ ↦ Nat.zero_le (d i)) (mem_univ j)
  omega

private theorem weakCompositions_zero_right (l : ℕ) :
    weakCompositions l 0 = {0} := by
  ext d
  simp only [mem_weakCompositions, mem_singleton, Finset.sum_eq_zero_iff, mem_univ,
    forall_true_left, funext_iff, Pi.zero_apply]

private theorem weakCompositions_zero_left_succ (r : ℕ) :
    weakCompositions 0 (r + 1) = ∅ := by
  ext d
  simp

/-- Monomial expansion of the complete homogeneous symmetric polynomial $P_{r, l}$ over all weak
compositions of $r$ into $l$ parts. -/
theorem homogSymNat_eq_sum_weakCompositions {R : Type*} [CommSemiring R] (r l : ℕ)
    (x : Fin l → R) :
    homogSymNat r l x = ∑ d ∈ weakCompositions l r, ∏ j : Fin l, x j ^ d j := by
  induction r generalizing l with
  | zero =>
    rw [homogSymNat_zero_left, weakCompositions_zero_right, sum_singleton]
    simp
  | succ r ihr =>
    induction l with
    | zero =>
      rw [homogSymNat_succ_zero, weakCompositions_zero_left_succ, sum_empty]
    | succ l ihl =>
      rw [homogSymNat_succ_succ, ihr (l + 1) x, ihl (x ∘ Fin.castSucc), Finset.mul_sum]
      rw [← Finset.sum_filter_add_sum_filter_not (weakCompositions (l + 1) (r + 1))
        (fun d ↦ d (Fin.last l) ≠ 0)]
      congr 1
      · refine Finset.sum_bij
          (fun (d : Fin (l + 1) → ℕ) _ ↦ Fin.snoc (d ∘ Fin.castSucc) (d (Fin.last l) + 1))
          ?_ ?_ ?_ ?_
        · intro d hd
          rw [mem_filter, mem_weakCompositions]
          rw [mem_weakCompositions] at hd
          refine ⟨?_, by simp⟩
          rw [Fin.sum_univ_castSucc] at hd ⊢
          simp only [Fin.snoc_castSucc, Function.comp_apply, Fin.snoc_last]
          omega
        · intro d₁ _ d₂ _ h
          ext j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · have hlast := congr_fun h (Fin.last l)
            simp only [Fin.snoc_last] at hlast
            omega
          · have hcast := congr_fun h (Fin.castSucc i)
            simpa only [Fin.snoc_castSucc, Function.comp_apply] using hcast
        · intro d hd
          rw [mem_filter, mem_weakCompositions] at hd
          refine ⟨Fin.snoc (d ∘ Fin.castSucc) (d (Fin.last l) - 1), ?_, ?_⟩
          · rw [mem_weakCompositions, Fin.sum_univ_castSucc]
            have hd' := hd.1
            rw [Fin.sum_univ_castSucc] at hd'
            simp only [Fin.snoc_castSucc, Function.comp_apply, Fin.snoc_last]
            omega
          · ext j
            refine Fin.lastCases ?_ (fun i ↦ ?_) j
            · simp only [Fin.snoc_last]
              omega
            · simp
        · intro d _
          rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
          simp only [Fin.snoc_castSucc, Function.comp_apply, Fin.snoc_last, pow_succ']
          ring
      · refine Finset.sum_bij (fun (d : Fin l → ℕ) _ ↦ Fin.snoc d 0) ?_ ?_ ?_ ?_
        · intro d hd
          rw [mem_filter, not_not, mem_weakCompositions]
          rw [mem_weakCompositions] at hd
          refine ⟨?_, by simp⟩
          rw [Fin.sum_univ_castSucc]
          simpa using hd
        · intro d₁ _ d₂ _ h
          ext i
          have hcast := congr_fun h (Fin.castSucc i)
          simpa only [Fin.snoc_castSucc] using hcast
        · intro d hd
          rw [mem_filter, not_not, mem_weakCompositions] at hd
          refine ⟨d ∘ Fin.castSucc, ?_, ?_⟩
          · rw [mem_weakCompositions]
            have hd1 := hd.1
            rw [Fin.sum_univ_castSucc, hd.2, add_zero] at hd1
            exact hd1
          · ext j
            refine Fin.lastCases ?_ (fun i ↦ ?_) j
            · simp [hd.2]
            · simp
        · intro d _
          rw [Fin.prod_univ_castSucc]
          simp

/-- Monomial expansion of `homogSymPoly (r : ℤ) l x` over weak compositions of $r$ into $l$
parts. -/
theorem homogSymPoly_natCast_eq_sum_weakCompositions {R : Type*} [CommSemiring R] (r l : ℕ)
    (x : Fin l → R) :
    homogSymPoly (r : ℤ) l x = ∑ d ∈ weakCompositions l r, ∏ j : Fin l, x j ^ d j := by
  rw [homogSymPoly_natCast, homogSymNat_eq_sum_weakCompositions]

/-! ### Permutation invariance and low-degree formulas -/

/-- The complete homogeneous symmetric polynomial `homogSymNat r l` is invariant under any
permutation of the variables. -/
theorem homogSymNat_comp_equiv {R : Type*} [CommSemiring R] {r l : ℕ}
    (e : Fin l ≃ Fin l) (x : Fin l → R) :
    homogSymNat r l (x ∘ e) = homogSymNat r l x := by
  rw [homogSymNat_eq_sum_weakCompositions, homogSymNat_eq_sum_weakCompositions]
  refine Finset.sum_bij (fun (d : Fin l → ℕ) _ ↦ d ∘ e.symm) ?_ ?_ ?_ ?_
  · intro d hd
    rw [mem_weakCompositions] at hd ⊢
    simpa [Function.comp_def] using (Equiv.sum_comp e.symm d).trans hd
  · intro d₁ _ d₂ _ h
    ext j
    have hj := congr_fun h (e j)
    simpa using hj
  · intro d hd
    refine ⟨d ∘ e, ?_, ?_⟩
    · rw [mem_weakCompositions] at hd ⊢
      simpa [Function.comp_def] using (Equiv.sum_comp e d).trans hd
    · ext j
      simp
  · intro d _
    symm
    simpa [Function.comp_def] using Equiv.prod_comp e.symm (fun j ↦ x (e j) ^ d j)

/-- The integer-degree complete homogeneous symmetric polynomial `homogSymPoly r l` is invariant
under any permutation of the variables. -/
theorem homogSymPoly_comp_equiv {R : Type*} [CommSemiring R] {r : ℤ} {l : ℕ}
    (e : Fin l ≃ Fin l) (x : Fin l → R) :
    homogSymPoly r l (x ∘ e) = homogSymPoly r l x := by
  unfold homogSymPoly
  split_ifs
  · rfl
  · exact homogSymNat_comp_equiv e x

@[simp]
theorem homogSymNat_one_left {R : Type*} [CommSemiring R] (l : ℕ) (x : Fin l → R) :
    homogSymNat 1 l x = ∑ i : Fin l, x i := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [homogSymNat_succ_succ, homogSymNat_zero_left, mul_one, ih, Fin.sum_univ_castSucc, add_comm]
    rfl

/-- Explicit quadratic formula $P_{2, l}(x_1, \dots, x_l) = \sum_i x_i^2 + \sum_{i < j} x_i x_j$. -/
theorem homogSymNat_two_left {R : Type*} [CommSemiring R] (l : ℕ) (x : Fin l → R) :
    homogSymNat 2 l x =
      ∑ i : Fin l, x i ^ 2 +
        ∑ i : Fin l, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), x i * x j := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [homogSymNat_succ_succ, homogSymNat_one_left, ih]
    simp only [Fin.sum_univ_castSucc, Function.comp_apply]
    have hlast :
        (∑ j ∈ Finset.univ.filter (fun j : Fin (l + 1) ↦ Fin.last l < j),
          x (Fin.last l) * x j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [mem_filter] at hj
      exact False.elim ((Fin.le_last j).not_gt hj.2)
    have hcast (i : Fin l) :
        (∑ j ∈ Finset.univ.filter (fun j : Fin (l + 1) ↦ Fin.castSucc i < j),
          x (Fin.castSucc i) * x j) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ i < j),
            x (Fin.castSucc i) * x (Fin.castSucc j)) +
            x (Fin.castSucc i) * x (Fin.last l) := by
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
      simp [Fin.castSucc_lt_last]
    rw [hlast, add_zero, mul_add, Finset.mul_sum]
    simp_rw [hcast, Finset.sum_add_distrib, mul_comm (x (Fin.last l))]
    ring

/-! ### Generalized Vandermonde matrices and determinant factorization -/

/-- The column-oriented $m \times m$ Vandermonde matrix $V(x_1, \dots, x_m)$ whose $(r, c)$ entry
is $x_c^r$, equal to `(Matrix.vandermonde x)ᵀ`. -/
def paperVandermonde {R : Type*} [CommSemiring R] {m : ℕ} (x : Fin m → R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun r c ↦ x c ^ (r : ℕ)

@[simp]
theorem paperVandermonde_apply {R : Type*} [CommSemiring R] {m : ℕ} (x : Fin m → R)
    (r c : Fin m) : paperVandermonde x r c = x c ^ (r : ℕ) := by
  rfl

theorem paperVandermonde_eq_transpose_vandermonde {R : Type*} [CommRing R] {m : ℕ}
    (x : Fin m → R) : paperVandermonde x = (Matrix.vandermonde x)ᵀ := by
  rfl

/-- Determinant of the column-oriented Vandermonde matrix $V(x_1, \dots, x_m)$. -/
theorem det_paperVandermonde {R : Type*} [CommRing R] {m : ℕ} (x : Fin m → R) :
    (paperVandermonde x).det = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  rw [paperVandermonde_eq_transpose_vandermonde, Matrix.det_transpose, Matrix.det_vandermonde]

/-- The $(m + 1) \times (m + 1)$ generalized Vandermonde matrix
$V_{k_1, \dots, k_m}(x_1, \dots, x_{m+1})$ with top row $(1, \dots, 1)$ and subsequent rows
$(x_1^{k_j}, \dots, x_{m+1}^{k_j})$. -/
def genVandermonde {R : Type*} [CommSemiring R] {m : ℕ} (k : Fin m → ℕ)
    (x : Fin (m + 1) → R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun r c ↦ Fin.cases 1 (fun j ↦ x c ^ k j) r

@[simp]
theorem genVandermonde_zero_row {R : Type*} [CommSemiring R] {m : ℕ} (k : Fin m → ℕ)
    (x : Fin (m + 1) → R) (c : Fin (m + 1)) : genVandermonde k x 0 c = 1 := by
  rfl

@[simp]
theorem genVandermonde_succ_row {R : Type*} [CommSemiring R] {m : ℕ} (k : Fin m → ℕ)
    (x : Fin (m + 1) → R) (j : Fin m) (c : Fin (m + 1)) :
    genVandermonde k x j.succ c = x c ^ k j := by
  simp [genVandermonde]

/-- When $k_j = j + 1$ for $0 \le j < m$, the generalized Vandermonde matrix coincides with the
standard Vandermonde matrix `paperVandermonde x`. -/
theorem genVandermonde_standard {R : Type*} [CommSemiring R] {m : ℕ} (x : Fin (m + 1) → R) :
    genVandermonde (fun j : Fin m ↦ (j : ℕ) + 1) x = paperVandermonde x := by
  ext r c
  refine Fin.cases ?_ (fun j ↦ ?_) r
  · simp
  · simp

/-- The generalized Vandermonde matrix `genVandermonde k x` coincides with the transpose of the
canonical generalized Vandermonde matrix `Matrix.genVandermonde x (Fin.cases 0 k)`. -/
theorem genVandermonde_eq_transpose_matrix_genVandermonde {R : Type*} [CommSemiring R] {m : ℕ}
    (k : Fin m → ℕ) (x : Fin (m + 1) → R) :
    genVandermonde k x = (Matrix.genVandermonde x (Fin.cases 0 k))ᵀ := by
  ext r c
  refine Fin.cases ?_ (fun j ↦ ?_) r <;> simp [Matrix.genVandermonde_apply]

/-- The $m \times m$ matrix factor
$(P_{k_j - (s + 1), s + 2}(x_1, \dots, x_{s+2}))_{0 \le j, s < m}$
appearing in the generalized Vandermonde determinant formula. -/
def genVandermondeMatrixFactor {R : Type*} [CommSemiring R] {m : ℕ} (k : Fin m → ℕ)
    (x : Fin (m + 1) → R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun j s ↦
    homogSymPoly ((k j : ℤ) - ((s : ℕ) + 1 : ℤ)) ((s : ℕ) + 2)
      (fun t : Fin ((s : ℕ) + 2) ↦ x ⟨t.1, by omega⟩)

@[simp]
theorem genVandermondeMatrixFactor_apply {R : Type*} [CommSemiring R] {m : ℕ} (k : Fin m → ℕ)
    (x : Fin (m + 1) → R) (j s : Fin m) :
    genVandermondeMatrixFactor k x j s =
      homogSymPoly ((k j : ℤ) - ((s : ℕ) + 1 : ℤ)) ((s : ℕ) + 2)
        (fun t : Fin ((s : ℕ) + 2) ↦ x ⟨t.1, by omega⟩) := by
  rfl

/-- The scalar factor $D_{k_1, \dots, k_m}(x_1, \dots, x_{m+1})$, defined as the determinant of
`genVandermondeMatrixFactor k x`. -/
def genVandermondeFactor {R : Type*} [CommRing R] {m : ℕ} (k : Fin m → ℕ)
    (x : Fin (m + 1) → R) : R :=
  (genVandermondeMatrixFactor k x).det

theorem genVandermondeFactor_def {R : Type*} [CommRing R] {m : ℕ} (k : Fin m → ℕ)
    (x : Fin (m + 1) → R) :
    genVandermondeFactor k x = (genVandermondeMatrixFactor k x).det := by
  rfl

/-! ### Divided-difference identity and triangular factorization -/

private theorem snoc_snoc_comp_swap {R : Type*} {l : ℕ} (x : Fin l → R) (y z : R) :
    Fin.snoc (Fin.snoc x z) y ∘
      Equiv.swap (Fin.last (l + 1)) (Fin.castSucc (Fin.last l)) =
      Fin.snoc (Fin.snoc x y) z := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Equiv.swap_apply_left]
  · refine Fin.lastCases ?_ (fun t ↦ ?_) j
    · simp [Equiv.swap_apply_right]
    · have hne1 : Fin.castSucc (Fin.castSucc t) ≠ Fin.last (l + 1) :=
        ne_of_lt (Fin.castSucc_lt_last _)
      have hne2 : Fin.castSucc (Fin.castSucc t) ≠ Fin.castSucc (Fin.last l) := by
        intro h
        exact (ne_of_lt (Fin.castSucc_lt_last t)) (Fin.castSucc_inj.mp h)
      simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-- Two-variable divided-difference identity for complete homogeneous symmetric polynomials:
$P_{r, l+1}(x_1, \dots, x_l, y) - P_{r, l+1}(x_1, \dots, x_l, z) =
(y - z) P_{r-1, l+2}(x_1, \dots, x_l, z, y)$. -/
private theorem homogSymPoly_snoc_sub_snoc {R : Type*} [CommRing R] (r : ℤ) (l : ℕ)
    (x : Fin l → R) (y z : R) :
    homogSymPoly r (l + 1) (Fin.snoc x y) - homogSymPoly r (l + 1) (Fin.snoc x z) =
      (y - z) * homogSymPoly (r - 1) (l + 2) (Fin.snoc (Fin.snoc x z) y) := by
  have hswap_r :
      homogSymPoly r (l + 2) (Fin.snoc (Fin.snoc x y) z) =
        homogSymPoly r (l + 2) (Fin.snoc (Fin.snoc x z) y) := by
    rw [← snoc_snoc_comp_swap x y z, homogSymPoly_comp_equiv]
  have hswap_rm1 :
      homogSymPoly (r - 1) (l + 2) (Fin.snoc (Fin.snoc x y) z) =
        homogSymPoly (r - 1) (l + 2) (Fin.snoc (Fin.snoc x z) y) := by
    rw [← snoc_snoc_comp_swap x y z, homogSymPoly_comp_equiv]
  have hrec1 := homogSymPoly_succ_right r (l + 1) (Fin.snoc (Fin.snoc x z) y)
  have hrec2 := homogSymPoly_succ_right r (l + 1) (Fin.snoc (Fin.snoc x y) z)
  have hinit1 :
      Fin.snoc (Fin.snoc x z) y ∘ Fin.castSucc = Fin.snoc x z := by
    ext i; simp
  have hinit2 :
      Fin.snoc (Fin.snoc x y) z ∘ Fin.castSucc = Fin.snoc x y := by
    ext i; simp
  rw [Fin.snoc_last, hinit1] at hrec1
  rw [Fin.snoc_last, hinit2] at hrec2
  change homogSymPoly r (l + 2) (Fin.snoc (Fin.snoc x z) y) =
    y * homogSymPoly (r - 1) (l + 2) (Fin.snoc (Fin.snoc x z) y) +
      homogSymPoly r (l + 1) (Fin.snoc x z) at hrec1
  change homogSymPoly r (l + 2) (Fin.snoc (Fin.snoc x y) z) =
    z * homogSymPoly (r - 1) (l + 2) (Fin.snoc (Fin.snoc x y) z) +
      homogSymPoly r (l + 1) (Fin.snoc x y) at hrec2
  rw [hswap_r, hswap_rm1] at hrec2
  calc
    homogSymPoly r (l + 1) (Fin.snoc x y) - homogSymPoly r (l + 1) (Fin.snoc x z) =
        (z * homogSymPoly (r - 1) (l + 2) (Fin.snoc (Fin.snoc x z) y) +
            homogSymPoly r (l + 1) (Fin.snoc x y)) -
          (y * homogSymPoly (r - 1) (l + 2) (Fin.snoc (Fin.snoc x z) y) +
            homogSymPoly r (l + 1) (Fin.snoc x z)) +
          (y - z) * homogSymPoly (r - 1) (l + 2) (Fin.snoc (Fin.snoc x z) y) := by
      ring
    _ = homogSymPoly r (l + 2) (Fin.snoc (Fin.snoc x z) y) -
          homogSymPoly r (l + 2) (Fin.snoc (Fin.snoc x z) y) +
          (y - z) * homogSymPoly (r - 1) (l + 2) (Fin.snoc (Fin.snoc x z) y) := by
      rw [← hrec2, ← hrec1]
    _ = (y - z) * homogSymPoly (r - 1) (l + 2) (Fin.snoc (Fin.snoc x z) y) := by
      ring

/-- Totalized initial prefix of length $n$ from $x : \mathrm{Fin}(m + 1) \to R$. -/
private def initPrefix {R : Type*} {m : ℕ} (x : Fin (m + 1) → R) (n : ℕ) : Fin n → R :=
  fun t ↦ if h : t.1 < m + 1 then x ⟨t.1, h⟩ else x 0

private theorem initPrefix_eq_of_le {R : Type*} {m : ℕ} (x : Fin (m + 1) → R) (n : ℕ)
    (hn : n ≤ m + 1) :
    (fun t : Fin n ↦ x ⟨t.1, by omega⟩) = initPrefix x n := by
  ext t
  have ht : t.1 < m + 1 := by omega
  simp [initPrefix, ht]

private theorem initPrefix_full {R : Type*} {m : ℕ} (x : Fin (m + 1) → R) :
    initPrefix x (m + 1) = x := by
  ext t
  simp [initPrefix, t.2]

private theorem snoc_initPrefix {R : Type*} {m : ℕ} (x : Fin (m + 1) → R) (n : ℕ) :
    Fin.snoc (initPrefix x n) (initPrefix x (n + 1) (Fin.last n)) = initPrefix x (n + 1) := by
  ext t
  refine Fin.lastCases ?_ (fun i ↦ ?_) t
  · simp
  · simp [initPrefix]

/-- The Newton product $\prod_{t < n} (y - x_t)$. -/
private def newtonProd {R : Type*} [CommRing R] {m : ℕ} (x : Fin (m + 1) → R) (y : R)
    (n : ℕ) : R :=
  ∏ t : Fin n, (y - initPrefix x n t)

private theorem newtonProd_zero {R : Type*} [CommRing R] {m : ℕ} (x : Fin (m + 1) → R) (y : R) :
    newtonProd x y 0 = 1 := by
  simp [newtonProd]

private theorem newtonProd_succ {R : Type*} [CommRing R] {m : ℕ} (x : Fin (m + 1) → R) (y : R)
    (n : ℕ) :
    newtonProd x y (n + 1) =
      newtonProd x y n * (y - initPrefix x (n + 1) (Fin.last n)) := by
  rw [newtonProd, Fin.prod_univ_castSucc]
  rfl

private theorem newtonProd_eq_zero_of_lt {R : Type*} [CommRing R] {m : ℕ} (x : Fin (m + 1) → R)
    (c : Fin (m + 1)) (n : ℕ) (hcn : (c : ℕ) < n) :
    newtonProd x (x c) n = 0 := by
  unfold newtonProd
  refine Finset.prod_eq_zero (i := ⟨c.1, hcn⟩) (mem_univ _) ?_
  simp [initPrefix, c.2]

/-- Telescoping Newton expansion of $y^d$ into partial complete homogeneous symmetric polynomials
with respect to the nodes $x_0, \dots, x_{N-1}$, plus remainder. -/
private theorem pow_eq_sum_homogSymPoly_add_rem {R : Type*} [CommRing R] {m : ℕ}
    (x : Fin (m + 1) → R) (y : R) (d : ℕ) :
    ∀ N : ℕ,
      y ^ d =
        (∑ n ∈ Finset.range N,
          homogSymPoly ((d : ℤ) - (n : ℤ)) (n + 1) (initPrefix x (n + 1)) *
            newtonProd x y n) +
          newtonProd x y N *
            homogSymPoly ((d : ℤ) - (N : ℤ)) (N + 1) (Fin.snoc (initPrefix x N) y)
  | 0 => by
    simp only [Finset.range_zero, Finset.sum_empty, newtonProd_zero, one_mul, zero_add,
      Nat.cast_zero, sub_zero, homogSymPoly_natCast]
    rw [homogSymNat_one_right]
    rfl
  | N + 1 => by
    rw [pow_eq_sum_homogSymPoly_add_rem x y d N, Finset.sum_range_succ]
    have hstep :=
      homogSymPoly_snoc_sub_snoc ((d : ℤ) - (N : ℤ)) N (initPrefix x N)
        y (initPrefix x (N + 1) (Fin.last N))
    rw [snoc_initPrefix x N] at hstep
    have hstep' :
        homogSymPoly ((d : ℤ) - (N : ℤ)) (N + 1) (Fin.snoc (initPrefix x N) y) =
          homogSymPoly ((d : ℤ) - (N : ℤ)) (N + 1) (initPrefix x (N + 1)) +
            (y - initPrefix x (N + 1) (Fin.last N)) *
              homogSymPoly ((d : ℤ) - ((N + 1 : ℕ) : ℤ)) (N + 2)
                (Fin.snoc (initPrefix x (N + 1)) y) := by
      have hdeg : (d : ℤ) - (N : ℤ) - 1 = (d : ℤ) - ((N + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [← hdeg, ← hstep]
      ring
    rw [hstep', newtonProd_succ x y N]
    change (∑ x_1 ∈ Finset.range N,
        homogSymPoly ((d : ℤ) - (x_1 : ℤ)) (x_1 + 1) (initPrefix x (x_1 + 1)) *
          newtonProd x y x_1) +
      newtonProd x y N *
        (homogSymPoly ((d : ℤ) - (N : ℤ)) (N + 1) (initPrefix x (N + 1)) +
          (y - initPrefix x (N + 1) (Fin.last N)) *
            homogSymPoly ((d : ℤ) - ((N + 1 : ℕ) : ℤ)) (N + 2)
              (Fin.snoc (initPrefix x (N + 1)) y)) =
      (∑ x_1 ∈ Finset.range N,
        homogSymPoly ((d : ℤ) - (x_1 : ℤ)) (x_1 + 1) (initPrefix x (x_1 + 1)) *
          newtonProd x y x_1) +
        homogSymPoly ((d : ℤ) - (N : ℤ)) (N + 1) (initPrefix x (N + 1)) * newtonProd x y N +
        newtonProd x y N * (y - initPrefix x (N + 1) (Fin.last N)) *
          homogSymPoly ((d : ℤ) - ((N + 1 : ℕ) : ℤ)) (N + 2)
            (Fin.snoc (initPrefix x (N + 1)) y)
    ring

/-- Exact Newton expansion of $x_c^d$ for any node $c \in \mathrm{Fin}(m + 1)$. -/
private theorem node_pow_eq_sum_homogSymPoly {R : Type*} [CommRing R] {m : ℕ}
    (x : Fin (m + 1) → R) (c : Fin (m + 1)) (d : ℕ) :
    x c ^ d =
      ∑ n : Fin (m + 1),
        homogSymPoly ((d : ℤ) - (n : ℤ)) (n.1 + 1) (initPrefix x (n.1 + 1)) *
          newtonProd x (x c) n.1 := by
  have h := pow_eq_sum_homogSymPoly_add_rem x (x c) d (m + 1)
  have hzero : newtonProd x (x c) (m + 1) = 0 :=
    newtonProd_eq_zero_of_lt x c (m + 1) c.2
  rw [hzero, zero_mul, add_zero, ← Fin.sum_univ_eq_sum_range] at h
  exact h

/-- The lower factor matrix $L(k, x)$ in the factorization `genVandermonde k x = L * U`. -/
private def genVandermondeLower {R : Type*} [CommRing R] {m : ℕ} (k : Fin m → ℕ)
    (x : Fin (m + 1) → R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun r s ↦
    Fin.cases
      (Fin.cases 1 (fun _ ↦ 0) s)
      (fun j ↦ Fin.cases (x 0 ^ k j) (fun t ↦ genVandermondeMatrixFactor k x j t) s)
      r

/-- The upper-triangular Newton basis matrix $U(x)$ in the factorization
`genVandermonde k x = L * U`. -/
private def genVandermondeUpper {R : Type*} [CommRing R] {m : ℕ}
    (x : Fin (m + 1) → R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun s c ↦ newtonProd x (x c) s.1

private theorem genVandermonde_eq_lower_mul_upper {R : Type*} [CommRing R] {m : ℕ}
    (k : Fin m → ℕ) (x : Fin (m + 1) → R) :
    genVandermonde k x = genVandermondeLower k x * genVandermondeUpper x := by
  ext r c
  rw [Matrix.mul_apply]
  refine Fin.cases ?_ (fun j ↦ ?_) r
  · rw [Fin.sum_univ_succ]
    simp [genVandermondeLower, genVandermondeUpper, newtonProd_zero]
  · rw [genVandermonde_succ_row, node_pow_eq_sum_homogSymPoly x c (k j), Fin.sum_univ_succ,
      Fin.sum_univ_succ]
    congr 1
    · simp only [Fin.val_zero, Nat.cast_zero, sub_zero, homogSymPoly_natCast, newtonProd_zero,
        mul_one, genVandermondeLower, genVandermondeUpper, Matrix.of_apply, Fin.cases_succ,
        Fin.cases_zero]
      rw [homogSymNat_one_right]
      simp [initPrefix]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, genVandermondeLower,
        genVandermondeUpper, genVandermondeMatrixFactor_apply, Matrix.of_apply, Fin.cases_succ]
      rw [initPrefix_eq_of_le x ((s : ℕ) + 2) (by omega)]

private theorem det_genVandermondeLower {R : Type*} [CommRing R] {m : ℕ} (k : Fin m → ℕ)
    (x : Fin (m + 1) → R) :
    (genVandermondeLower k x).det = genVandermondeFactor k x := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hrest :
      (∑ s : Fin m,
        (-1 : R) ^ (s.succ : ℕ) * genVandermondeLower k x 0 s.succ *
          ((genVandermondeLower k x).submatrix Fin.succ s.succ.succAbove).det) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    simp [genVandermondeLower]
  rw [hrest, add_zero]
  have h00 : genVandermondeLower k x 0 0 = 1 := rfl
  have hsub :
      (genVandermondeLower k x).submatrix Fin.succ (Fin.succAbove (0 : Fin (m + 1))) =
        genVandermondeMatrixFactor k x := by
    ext j s
    simp [genVandermondeLower, Fin.succAbove_zero]
  rw [Fin.val_zero, pow_zero, one_mul, h00, one_mul, hsub, genVandermondeFactor_def]

/-- When $k_j = j + 1$ for all $j$ strictly before the last row ($j + 1 < m$), the matrix
`genVandermondeMatrixFactor k x` is lower-triangular with $1$s on the first $m - 1$ diagonal
entries. -/
private theorem genVandermondeMatrixFactor_isLowerTriangular {R : Type*} [CommRing R] {m : ℕ}
    (k : Fin m → ℕ) (x : Fin (m + 1) → R)
    (hk : ∀ j : Fin m, (j : ℕ) + 1 < m → k j = (j : ℕ) + 1) :
    (genVandermondeMatrixFactor k x).IsLowerTriangular := by
  intro j s hjs
  change j < s at hjs
  have hjm : (j : ℕ) + 1 < m := by omega
  rw [genVandermondeMatrixFactor_apply, hk j hjm, homogSymPoly_of_lt_zero]
  omega

private theorem genVandermondeFactor_standard {R : Type*} [CommRing R] {m : ℕ}
    (x : Fin (m + 1) → R) :
    genVandermondeFactor (fun j : Fin m ↦ (j : ℕ) + 1) x = 1 := by
  rw [genVandermondeFactor_def,
    Matrix.det_of_isLowerTriangular _
      (genVandermondeMatrixFactor_isLowerTriangular _ x (fun _ _ ↦ rfl))]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [genVandermondeMatrixFactor_apply]
  have hdeg : (((j : ℕ) + 1 : ℕ) : ℤ) - ((j : ℕ) + 1 : ℤ) = 0 := by push_cast; ring
  rw [hdeg, homogSymPoly_zero]

private theorem det_genVandermondeUpper {R : Type*} [CommRing R] {m : ℕ}
    (x : Fin (m + 1) → R) :
    (genVandermondeUpper x).det = (paperVandermonde x).det := by
  have hstd :=
    congr_arg Matrix.det (genVandermonde_eq_lower_mul_upper (fun j : Fin m ↦ (j : ℕ) + 1) x)
  rw [genVandermonde_standard, Matrix.det_mul, det_genVandermondeLower,
    genVandermondeFactor_standard, one_mul] at hstd
  exact hstd.symm

/-- Factorization of a generalized Vandermonde determinant into the homogeneous symmetric
polynomial factor $D_{k_1, \dots, k_m}(x_1, \dots, x_{m+1})$ times the standard Vandermonde
determinant $\det V(x_1, \dots, x_{m+1})$. -/
theorem det_genVandermonde {R : Type*} [CommRing R] {m : ℕ} (k : Fin m → ℕ)
    (x : Fin (m + 1) → R) :
    (genVandermonde k x).det = genVandermondeFactor k x * (paperVandermonde x).det := by
  rw [genVandermonde_eq_lower_mul_upper, Matrix.det_mul, det_genVandermondeLower,
    det_genVandermondeUpper]

/-! ### Specializations for shifted top exponent -/

/-- Evaluation of `genVandermondeFactor k x` when $k_j = j + 1$ for all $j < m - 1$ and the last
row has exponent $k_{m-1} = m + r$. -/
private theorem genVandermondeFactor_of_last_shift {R : Type*} [CommRing R] {m : ℕ}
    (hm : 1 ≤ m) (r : ℕ) (x : Fin (m + 1) → R) :
    genVandermondeFactor
      (fun j : Fin m ↦ if (j : ℕ) + 1 = m then m + r else (j : ℕ) + 1) x =
      homogSymNat r (m + 1) x := by
  let k : Fin m → ℕ := fun j ↦ if (j : ℕ) + 1 = m then m + r else (j : ℕ) + 1
  have hk_lt : ∀ j : Fin m, (j : ℕ) + 1 < m → k j = (j : ℕ) + 1 := by
    intro j hj
    have hne : (j : ℕ) + 1 ≠ m := ne_of_lt hj
    simp [k, hne]
  rw [genVandermondeFactor_def,
    Matrix.det_of_isLowerTriangular _ (genVandermondeMatrixFactor_isLowerTriangular k x hk_lt)]
  let j_last : Fin m := ⟨m - 1, by omega⟩
  rw [Finset.prod_eq_single j_last]
  · rw [genVandermondeMatrixFactor_apply, initPrefix_eq_of_le x ((j_last : ℕ) + 2) (by omega)]
    have hj_last : (j_last : ℕ) + 1 = m := by
      change (m - 1) + 1 = m
      omega
    have hkj : k j_last = m + r := by simp [k, hj_last]
    have hdeg : (k j_last : ℤ) - ((j_last : ℕ) + 1 : ℤ) = (r : ℤ) := by
      rw [hkj]
      omega
    have hlen : (j_last : ℕ) + 2 = m + 1 := by omega
    rw [hdeg, homogSymPoly_natCast, hlen, initPrefix_full]
  · intro j _ hjne
    have hjm : (j : ℕ) + 1 < m := by
      have : (j : ℕ) ≠ m - 1 := fun h ↦ hjne (Fin.ext h)
      omega
    rw [genVandermondeMatrixFactor_apply, hk_lt j hjm]
    have hdeg : (((j : ℕ) + 1 : ℕ) : ℤ) - ((j : ℕ) + 1 : ℤ) = 0 := by push_cast; ring
    rw [hdeg, homogSymPoly_zero]
  · intro hmem
    exact False.elim (hmem (mem_univ j_last))

/-- Determinant of the generalized Vandermonde matrix with exponents
$(1, 2, \dots, m - 1, m + 1)$. -/
theorem det_genVandermonde_skip_last {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    (x : Fin (m + 1) → R) :
    (genVandermonde (fun j : Fin m ↦ if (j : ℕ) + 1 = m then m + 1 else (j : ℕ) + 1) x).det =
      (∑ i : Fin (m + 1), x i) * (paperVandermonde x).det := by
  rw [det_genVandermonde, genVandermondeFactor_of_last_shift hm 1 x, homogSymNat_one_left]

/-- Determinant of the generalized Vandermonde matrix with exponents
$(1, 2, \dots, m - 1, m + 2)$. -/
theorem det_genVandermonde_skip_two {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    (x : Fin (m + 1) → R) :
    (genVandermonde (fun j : Fin m ↦ if (j : ℕ) + 1 = m then m + 2 else (j : ℕ) + 1) x).det =
      (∑ i : Fin (m + 1), x i ^ 2 +
        ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), x i * x j) *
        (paperVandermonde x).det := by
  rw [det_genVandermonde, genVandermondeFactor_of_last_shift hm 2 x, homogSymNat_two_left]

end Papers.arxiv_2401_03391
