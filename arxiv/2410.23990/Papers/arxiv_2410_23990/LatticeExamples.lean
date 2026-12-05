module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kuhlmann, Timm Oertel, Robert
   Weismantel, "Sparse Approximation in Lattices and Semigroups", arXiv:2410.23990,
   https://arxiv.org/abs/2410.23990v3, DOI: https://doi.org/10.1007/s10107-026-02340-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2410_23990.Defs
public import Papers.arxiv_2410_23990.Lattices

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lattice Exponential-Behavior Prime Matrix Example (`ex_lattice_exponential_behavior`)

Formalizes Example 2 of Kuhlmann, Oertel, and
Weismantel, *Sparse Approximation in Lattices and Semigroups* (`arXiv:2410.23990`), showing
exponential decrease in `k` via the prime-product matrix `ex2Matrix m p` with columns
`q_i e_1` (`1 ≤ i ≤ n`) and `e_2, ..., e_m`.

## Main declarations

* `ex2Q`, `ex2Matrix`, `gcd_ex2Q`: prime-product matrix and subset GCD formula.
* `ex2SubmatrixEmb`, `ex2Submatrix`, `ex2SubmatrixBasis`, `det_ex2SubmatrixBasis`,
  `range_mulVecLin_ex2Submatrix`, `hasFullRowRank_ex2Submatrix`, `latticeDet_ex2Submatrix`:
  submatrices `D_I`, their explicit lattice basis, and `det(D_I ℤ^{|I|+m-1}) = ∏_{i ∉ I} p_i`.
* `intLattice_ex2Matrix`, `hasFullRowRank_ex2Matrix`, `minInvertibleSubdet_ex2Matrix`:
  full lattice generation, full row rank, and `δ(A) = min_i q_i = ∏_{i < n-1} p_i`.
* `ex2Ihat`, `ex2Submatrix_ihat_covering`, `ex_lattice_exponential_behavior`,
  `ex_lattice_exponential_behavior_floor`, `ex_lattice_exponential_behavior_witness`,
  `ex_lattice_exponential_behavior_empty_counterexample`: covering radius on `\hat{I}`, exact
  evaluation `app_{ℤ^{m+n-1}, k, ‖·‖_∞}(A) = ⌊(1/2) ∏_{i < m+n-1-k} p_i⌋`, non-degenerate witness,
  and `I = ∅` counterexample.

## Source correspondence

Section 2 (`\label{ex_lattice_exponential_behavior}`, lines 227–267) of
`sparse_approximation2.tex`.

## Formalization Notes

* `sparse_approximation2.tex:234–236` (Example 2): the subset GCD, sublattice determinant, and
  basis claims require `I.Nonempty`; at `I = ∅`, `∅.gcd (ex2Q p) = 0 ≠ ∏ p_i`, `D_∅` has rank
  `m - 1 < m`, and `{(∏ p_i) e_1, e_2, ..., e_m}` does not generate `D_∅ ℤ^{m-1}` (disproved by
  `ex_lattice_exponential_behavior_empty_counterexample`).
* `sparse_approximation2.tex:259, 264`: the ambient space subscript `\Z^n` in
  `\app_{\Z^n, k, \Vert\cdot\Vert_\infty}(\bA)` should be `\Z^{m+n-1}`.
-/

public section

open Matrix Set

namespace Papers.arxiv_2410_23990

section Example2

private lemma natAbs_cast_real (k : ℤ) : (k.natAbs : ℝ) = |(k : ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl

/-- The partial prime product `q_i = ∏_{j ≠ i} p_j`. -/
def ex2Q {n : ℕ} (p : Fin n → ℕ) (i : Fin n) : ℕ :=
  ∏ j ∈ Finset.univ.erase i, p j

lemma ex2Q_def {n : ℕ} (p : Fin n → ℕ) (i : Fin n) :
    ex2Q p i = ∏ j ∈ Finset.univ.erase i, p j := Eq.refl _

/-- The `m × (n + (m - 1))` integer matrix `(q_1 e_1, ..., q_n e_1, e_2, ..., e_m)`. -/
def ex2Matrix (m : ℕ) {n : ℕ} (p : Fin n → ℕ) : Matrix (Fin m) (Fin (n + (m - 1))) ℤ :=
  Matrix.of fun i j ↦
    if h : j.val < n then
      if i.val = 0 then (ex2Q p ⟨j.val, h⟩ : ℤ) else 0
    else
      if i.val = j.val - n + 1 then 1 else 0

lemma ex2Matrix_def (m : ℕ) {n : ℕ} (p : Fin n → ℕ) :
    ex2Matrix m p = Matrix.of fun i j ↦
      if h : j.val < n then
        if i.val = 0 then (ex2Q p ⟨j.val, h⟩ : ℤ) else 0
      else
        if i.val = j.val - n + 1 then 1 else 0 := Eq.refl _

@[simp] lemma ex2Matrix_apply (m : ℕ) {n : ℕ} (p : Fin n → ℕ)
    (i : Fin m) (j : Fin (n + (m - 1))) :
    ex2Matrix m p i j =
      if h : j.val < n then
        if i.val = 0 then (ex2Q p ⟨j.val, h⟩ : ℤ) else 0
      else
        if i.val = j.val - n + 1 then 1 else 0 := Eq.refl _

/-- For strictly increasing primes `p_0 < ... < p_{n-1}` and any nonempty `I ⊆ Fin n`,
`gcd {q_i | i ∈ I} = ∏_{i ∉ I} p_i`. -/
theorem gcd_ex2Q {n : ℕ} {p : Fin n → ℕ} (hp_mono : StrictMono p)
    (hp_prime : ∀ i, Nat.Prime (p i)) {I : Finset (Fin n)} (hI : I.Nonempty) :
    I.gcd (ex2Q p) = ∏ i ∈ Finset.univ \ I, p i := by
  classical
  let P : ℕ := ∏ i ∈ Finset.univ \ I, p i
  have hdvd_gcd : P ∣ I.gcd (ex2Q p) := Finset.dvd_gcd fun j hj ↦
    Finset.prod_dvd_prod_of_subset _ _ p fun i hi ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_sdiff.mp hi).2 (heq ▸ hj), Finset.mem_univ i⟩
  have hgcd_dvd : I.gcd (ex2Q p) ∣ P := by
    obtain ⟨j₀, hj₀⟩ := hI
    have hunion : Finset.univ.erase j₀ = (Finset.univ \ I) ∪ (I.erase j₀) := by
      ext i; by_cases hi : i ∈ I
      · simp [hi]
      · simp [hi, (show i ≠ j₀ from fun h ↦ hi (h ▸ hj₀))]
    have hdisj : Disjoint (Finset.univ \ I) (I.erase j₀) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_of_mem_erase h2)
    have hprod_eq : ex2Q p j₀ = P * ∏ i ∈ I.erase j₀, p i := by
      rw [ex2Q_def, hunion, Finset.prod_union hdisj]
    have hcoprime : Nat.Coprime (I.gcd (ex2Q p)) (∏ i ∈ I.erase j₀, p i) :=
      Nat.Coprime.prod_right fun i hi ↦ by
        have hcop_q : Nat.Coprime (ex2Q p i) (p i) := by
          rw [ex2Q_def]
          exact Nat.Coprime.prod_left fun j hj ↦
            (Nat.coprime_primes (hp_prime j) (hp_prime i)).mpr
              (hp_mono.injective.ne (Finset.ne_of_mem_erase hj))
        exact hcop_q.coprime_dvd_left (Finset.gcd_dvd (Finset.mem_of_mem_erase hi))
    exact hcoprime.dvd_of_dvd_mul_right (hprod_eq ▸ Finset.gcd_dvd hj₀)
  exact Nat.dvd_antisymm hgcd_dvd hdvd_gcd

private lemma exists_sum_mul_eq_gcd {ι : Type*} (I : Finset ι) (f : ι → ℕ) :
    ∃ c : ι → ℤ, ∑ i ∈ I, c i * (f i : ℤ) = ((I.gcd f : ℕ) : ℤ) := by
  classical
  induction I using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    let u : ℤ := Nat.gcdA (f a) (s.gcd f)
    let v : ℤ := Nat.gcdB (f a) (s.gcd f)
    refine ⟨fun i ↦ if i = a then u else v * c i, ?_⟩
    rw [Finset.sum_insert ha]; dsimp only; rw [ite_eq_left rfl]
    have hsum_s : ∑ i ∈ s, (if i = a then u else v * c i) * (f i : ℤ) =
        v * ∑ i ∈ s, c i * (f i : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
      simp [hia, mul_assoc]
    rw [hsum_s, hc, Finset.gcd_insert]
    change _ = (Nat.gcd (f a) (s.gcd f) : ℤ)
    linarith [Nat.gcd_eq_gcd_ab (f a) (s.gcd f)]

/-- Column embedding selecting the columns `q_i e_1` (`i ∈ I`) and `e_2, ..., e_m` of
`ex2Matrix m p`. -/
noncomputable def ex2SubmatrixEmb (m n : ℕ) (I : Finset (Fin n)) :
    Fin (I.card + (m - 1)) ↪ Fin (n + (m - 1)) where
  toFun j :=
    if h : j.val < I.card then
      ⟨((I.orderIsoOfFin rfl ⟨j.val, h⟩).1).val,
        Nat.lt_of_lt_of_le ((I.orderIsoOfFin rfl ⟨j.val, h⟩).1).isLt (Nat.le_add_right n (m - 1))⟩
    else ⟨n + (j.val - I.card), by have := j.isLt; omega⟩
  inj' j₁ j₂ hj := by
    by_cases h1 : j₁.val < I.card <;> by_cases h2 : j₂.val < I.card
    · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at hj
      have hord : (I.orderIsoOfFin rfl ⟨j₁.val, h1⟩).1 =
          (I.orderIsoOfFin rfl ⟨j₂.val, h2⟩).1 := Fin.ext hj
      have hinj := (I.orderIsoOfFin rfl).injective (Subtype.ext hord)
      exact Fin.ext (by simpa using congrArg Fin.val hinj)
    · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at hj
      have := ((I.orderIsoOfFin rfl ⟨j₁.val, h1⟩).1).isLt; omega
    · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at hj
      have := ((I.orderIsoOfFin rfl ⟨j₂.val, h2⟩).1).isLt; omega
    · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at hj; exact Fin.ext (by omega)

/-- The submatrix `D_I` of `ex2Matrix m p` with columns `q_i e_1` (`i ∈ I`) and `e_2, ..., e_m`.
-/
noncomputable def ex2Submatrix (m : ℕ) {n : ℕ} (p : Fin n → ℕ) (I : Finset (Fin n)) :
    Matrix (Fin m) (Fin (I.card + (m - 1))) ℤ :=
  (ex2Matrix m p).submatrix id (ex2SubmatrixEmb m n I)

lemma ex2Submatrix_def (m : ℕ) {n : ℕ} (p : Fin n → ℕ) (I : Finset (Fin n)) :
    ex2Submatrix m p I = (ex2Matrix m p).submatrix id (ex2SubmatrixEmb m n I) := Eq.refl _

/-- Explicit diagonal lattice basis `diag(∏_{i ∉ I} p_i, 1, ..., 1)` of `D_I ℤ^{|I| + m - 1}`. -/
def ex2SubmatrixBasis (m : ℕ) {n : ℕ} (p : Fin n → ℕ) (I : Finset (Fin n)) :
    Matrix (Fin m) (Fin m) ℤ :=
  Matrix.diagonal fun j : Fin m ↦
    if j.val = 0 then ((∏ r ∈ Finset.univ \ I, p r : ℕ) : ℤ) else 1

lemma ex2SubmatrixBasis_def (m : ℕ) {n : ℕ} (p : Fin n → ℕ) (I : Finset (Fin n)) :
    ex2SubmatrixBasis m p I = Matrix.diagonal fun j : Fin m ↦
      if j.val = 0 then ((∏ r ∈ Finset.univ \ I, p r : ℕ) : ℤ) else 1 := Eq.refl _

/-- For `m ≥ 1`, `det(ex2SubmatrixBasis m p I) = ∏_{i ∉ I} p_i`. -/
theorem det_ex2SubmatrixBasis {m n : ℕ} (hm : 0 < m) (p : Fin n → ℕ) (I : Finset (Fin n)) :
    (ex2SubmatrixBasis m p I).det = ((∏ r ∈ Finset.univ \ I, p r : ℕ) : ℤ) := by
  rw [ex2SubmatrixBasis_def, Matrix.det_diagonal]
  rw [Finset.prod_eq_single (⟨0, hm⟩ : Fin m)]
  · simp
  · intro i _ hi; have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hi0]
  · intro h; exact absurd (Finset.mem_univ (⟨0, hm⟩ : Fin m)) h

private lemma ex2SubmatrixEmb_lt {m n : ℕ} (I : Finset (Fin n))
    (j : Fin (I.card + (m - 1))) (hj : j.val < I.card) :
    ex2SubmatrixEmb m n I j = ⟨((I.orderIsoOfFin rfl ⟨j.val, hj⟩).1).val,
      Nat.lt_of_lt_of_le ((I.orderIsoOfFin rfl ⟨j.val, hj⟩).1).isLt
        (Nat.le_add_right n (m - 1))⟩ :=
  dite_eq_left hj

private lemma ex2SubmatrixEmb_ge {m n : ℕ} (I : Finset (Fin n))
    (j : Fin (I.card + (m - 1))) (hj : ¬ j.val < I.card) :
    ex2SubmatrixEmb m n I j = ⟨n + (j.val - I.card), by have := j.isLt; omega⟩ :=
  dite_eq_right hj

private lemma ex2Submatrix_mulVec_zero {m n : ℕ} (hm : 0 < m) (p : Fin n → ℕ)
    (I : Finset (Fin n)) (x : Fin (I.card + (m - 1)) → ℤ) :
    (ex2Submatrix m p I *ᵥ x) ⟨0, hm⟩ =
      ∑ r : Fin I.card, (ex2Q p (I.orderIsoOfFin rfl r).1 : ℤ) * x ⟨r.val, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, ex2Submatrix_def, Matrix.submatrix_apply, id_eq]
  let S : Finset (Fin (I.card + (m - 1))) :=
    Finset.univ.image (Fin.castLE (Nat.le_add_right I.card (m - 1)))
  rw [← Finset.sum_subset (s₁ := S) (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective (Nat.le_add_right _ _) h)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hemb := ex2SubmatrixEmb_lt (m := m) I (Fin.castLE (Nat.le_add_right I.card (m - 1)) r)
      r.isLt
    have hlt : (ex2SubmatrixEmb m n I (Fin.castLE (Nat.le_add_right I.card (m - 1)) r)).val <
        n := by
      rw [hemb]; exact ((I.orderIsoOfFin rfl r).1).isLt
    simp only [ex2Matrix_apply, hlt, ↓reduceDIte, ↓reduceIte]
    have hidx : (⟨(ex2SubmatrixEmb m n I (Fin.castLE (Nat.le_add_right _ _) r)).val, hlt⟩ :
        Fin n) = (I.orderIsoOfFin rfl r).1 :=
      Fin.ext (by change (ex2SubmatrixEmb m n I _).val = _; rw [hemb]; rfl)
    rw [hidx]; rfl
  · intro j _ hj
    have hge : ¬ j.val < I.card := fun hlt ↦
      hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hemb := ex2SubmatrixEmb_ge (m := m) I j hge
    have hge_n : ¬ (ex2SubmatrixEmb m n I j).val < n := by rw [hemb]; dsimp; omega
    have hne0 : (0 : ℕ) ≠ (ex2SubmatrixEmb m n I j).val - n + 1 := by rw [hemb]; dsimp; omega
    rw [ex2Matrix_apply, dite_eq_right hge_n, ite_eq_right hne0, zero_mul]

private lemma ex2Submatrix_mulVec_of_pos {m n : ℕ} (p : Fin n → ℕ) (I : Finset (Fin n))
    (x : Fin (I.card + (m - 1)) → ℤ) {i : Fin m} (hi : i.val ≠ 0) :
    (ex2Submatrix m p I *ᵥ x) i = x ⟨I.card + (i.val - 1), by have := i.isLt; omega⟩ := by
  let j₀ : Fin (I.card + (m - 1)) := ⟨I.card + (i.val - 1), by have := i.isLt; omega⟩
  simp only [Matrix.mulVec, dotProduct, ex2Submatrix_def, Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_eq_single j₀]
  · have hj₀_ge : ¬ j₀.val < I.card := by simp [j₀]
    have hemb := ex2SubmatrixEmb_ge (m := m) I j₀ hj₀_ge
    have hj₀_ge_n : ¬ (ex2SubmatrixEmb m n I j₀).val < n := by rw [hemb]; dsimp; omega
    have hj₀_eq : i.val = (ex2SubmatrixEmb m n I j₀).val - n + 1 := by
      rw [hemb]; dsimp [j₀]; omega
    rw [ex2Matrix_apply, dite_eq_right hj₀_ge_n, ite_eq_left hj₀_eq, one_mul]
  · intro j _ hne
    by_cases hj : j.val < I.card
    · have hemb := ex2SubmatrixEmb_lt (m := m) I j hj
      have hjn : (ex2SubmatrixEmb m n I j).val < n := by
        rw [hemb]; exact ((I.orderIsoOfFin rfl ⟨j.val, hj⟩).1).isLt
      simp [ex2Matrix_apply, hjn, hi]
    · have hemb := ex2SubmatrixEmb_ge (m := m) I j hj
      have hjn : ¬ (ex2SubmatrixEmb m n I j).val < n := by rw [hemb]; dsimp; omega
      have hne' : i.val ≠ (ex2SubmatrixEmb m n I j).val - n + 1 := by
        rw [hemb]; dsimp; intro heq; exact hne (Fin.ext (by dsimp [j₀]; omega))
      simp [ex2Matrix_apply, hjn, hne']
  · intro h; exact absurd (Finset.mem_univ j₀) h

/-- For `m ≥ 1` and nonempty `I ⊆ Fin n`, the columns of `ex2SubmatrixBasis m p I` generate the
exact lattice `D_I ℤ^{|I| + m - 1}`. -/
theorem range_mulVecLin_ex2Submatrix {m n : ℕ} (hm : 0 < m) {p : Fin n → ℕ}
    (hp_mono : StrictMono p) (hp_prime : ∀ i, Nat.Prime (p i))
    {I : Finset (Fin n)} (hI : I.Nonempty) :
    LinearMap.range (ex2Submatrix m p I).mulVecLin =
      LinearMap.range (ex2SubmatrixBasis m p I).mulVecLin := by
  classical
  let P : ℕ := ∏ r ∈ Finset.univ \ I, p r
  have hgcd : I.gcd (ex2Q p) = P := gcd_ex2Q hp_mono hp_prime hI
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    have hdvd : (P : ℤ) ∣ (ex2Submatrix m p I *ᵥ x) ⟨0, hm⟩ := by
      rw [ex2Submatrix_mulVec_zero hm]
      refine Finset.dvd_sum fun r _ ↦ dvd_mul_of_dvd_left ?_ _
      exact Int.natCast_dvd_natCast.mpr (hgcd ▸ Finset.gcd_dvd (I.orderIsoOfFin rfl r).2)
    obtain ⟨c, hc⟩ := hdvd
    let z : Fin m → ℤ := fun j ↦ if j.val = 0 then c else (ex2Submatrix m p I *ᵥ x) j
    refine ⟨z, funext fun i ↦ ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ex2SubmatrixBasis_def,
      Matrix.mulVec_diagonal]
    by_cases hi0 : i.val = 0
    · obtain rfl : i = ⟨0, hm⟩ := Fin.ext hi0
      simp only [z, ↓reduceIte]; rw [hc, mul_comm]
    · simp only [z, hi0, ↓reduceIte, one_mul]
  · rintro _ ⟨z, rfl⟩
    obtain ⟨c, hc⟩ := exists_sum_mul_eq_gcd I (ex2Q p)
    rw [hgcd] at hc
    let eI := I.orderIsoOfFin rfl
    let x : Fin (I.card + (m - 1)) → ℤ := fun j ↦
      if h : j.val < I.card then z ⟨0, hm⟩ * c (eI ⟨j.val, h⟩).1
      else z ⟨j.val - I.card + 1, by have := j.isLt; omega⟩
    refine ⟨x, funext fun i ↦ ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ex2SubmatrixBasis_def,
      Matrix.mulVec_diagonal]
    by_cases hi0 : i.val = 0
    · obtain rfl : i = ⟨0, hm⟩ := Fin.ext hi0
      rw [ex2Submatrix_mulVec_zero hm]
      have hterm : ∀ r : Fin I.card, (ex2Q p (eI r).1 : ℤ) * x ⟨r.val, by omega⟩ =
          z ⟨0, hm⟩ * (c (eI r).1 * (ex2Q p (eI r).1 : ℤ)) := fun r ↦ by
        dsimp only [x, eI]; rw [dite_eq_left r.isLt]; ring
      have hsum_eI : ∑ r : Fin I.card, c (eI r).1 * (ex2Q p (eI r).1 : ℤ) =
          ∑ a ∈ I, c a * (ex2Q p a : ℤ) := by
        rw [← Finset.sum_coe_sort I]
        exact Equiv.sum_comp eI.toEquiv fun a : I ↦ c a.1 * (ex2Q p a.1 : ℤ)
      have hsum1 : ∑ r : Fin I.card, (ex2Q p (eI r).1 : ℤ) * x ⟨r.val, by omega⟩ =
          z ⟨0, hm⟩ * ∑ r : Fin I.card, c (eI r).1 * (ex2Q p (eI r).1 : ℤ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ hterm r
      rw [hsum1, hsum_eI, hc]; dsimp [P]; rw [mul_comm]
    · rw [ex2Submatrix_mulVec_of_pos p I x hi0]
      have hge : ¬ I.card + (i.val - 1) < I.card := by omega
      simp only [x, hge, ↓reduceDIte, hi0, ↓reduceIte, one_mul]
      exact congrArg z (Fin.ext (by dsimp; omega))

/-- For `m ≥ 1` and nonempty `I ⊆ Fin n`, `ex2Submatrix m p I` has full row rank. -/
theorem hasFullRowRank_ex2Submatrix {m n : ℕ} (hm : 0 < m) {p : Fin n → ℕ}
    (hp_mono : StrictMono p) (hp_prime : ∀ i, Nat.Prime (p i))
    {I : Finset (Fin n)} (hI : I.Nonempty) : HasFullRowRank (ex2Submatrix m p I) := by
  have hP_pos : 0 < ∏ r ∈ Finset.univ \ I, p r := Finset.prod_pos fun r _ ↦ (hp_prime r).pos
  rw [hasFullRowRank_def]
  have htop : LinearMap.range (intMatCast (ex2Submatrix m p I)).mulVecLin = ⊤ := by
    rw [← top_le_iff]; intro v _
    have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]; refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    have hmul : (ex2SubmatrixBasis m p I).mulVecLin (Pi.single i (1 : ℤ)) ∈
        LinearMap.range (ex2Submatrix m p I).mulVecLin := by
      rw [range_mulVecLin_ex2Submatrix hm hp_mono hp_prime hI]; exact ⟨Pi.single i 1, rfl⟩
    obtain ⟨x, hx⟩ := hmul
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hx
    by_cases hi0 : i.val = 0
    · obtain rfl : i = ⟨0, hm⟩ := Fin.ext hi0
      let P : ℕ := ∏ r ∈ Finset.univ \ I, p r
      have hP_real : (P : ℝ) ≠ 0 := by exact_mod_cast hP_pos.ne'
      refine ⟨(P : ℝ)⁻¹ • intVecCast x, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, intMatCast_mulVec_intVecCast]
      have hB0 : (ex2SubmatrixBasis m p I) *ᵥ (Pi.single ⟨0, hm⟩ 1) =
          (P : ℤ) • Pi.single ⟨0, hm⟩ 1 := by
        ext r; simp only [ex2SubmatrixBasis_def, Matrix.mulVec_diagonal,
          Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hr : r = ⟨0, hm⟩
        · subst hr; simp [P]
        · have hr0 : r.val ≠ 0 := fun h ↦ hr (Fin.ext h)
          simp [hr, hr0]
      rw [hx, hB0]; ext r; simp only [Pi.smul_apply, smul_eq_mul, intVecCast_apply,
        Pi.single_apply]
      by_cases hr : r = ⟨0, hm⟩
      · subst hr; simp [inv_mul_cancel₀ hP_real]
      · simp [hr]
    · refine ⟨intVecCast x, ?_⟩
      rw [Matrix.mulVecLin_apply, intMatCast_mulVec_intVecCast, hx]
      have hBi : (ex2SubmatrixBasis m p I) *ᵥ (Pi.single i 1) = Pi.single i 1 := by
        ext r; simp only [ex2SubmatrixBasis_def, Matrix.mulVec_diagonal, Pi.single_apply]
        by_cases hr : r = i
        · subst hr; simp [hi0]
        · simp [hr]
      rw [hBi]; ext r; simp [intVecCast_apply, Pi.single_apply]
  have hr := congrArg (fun S : Submodule ℝ (Fin m → ℝ) ↦ Module.finrank ℝ S) htop
  rwa [finrank_top, Module.finrank_fin_fun] at hr

/-- For `m ≥ 1` and nonempty `I ⊆ Fin n`, `det(D_I ℤ^{|I| + m - 1}) = ∏_{i ∉ I} p_i`. -/
theorem latticeDet_ex2Submatrix {m n : ℕ} (hm : 0 < m) {p : Fin n → ℕ}
    (hp_mono : StrictMono p) (hp_prime : ∀ i, Nat.Prime (p i))
    {I : Finset (Fin n)} (hI : I.Nonempty) :
    latticeDet (ex2Submatrix m p I) = ∏ r ∈ Finset.univ \ I, p r := by
  have hP_pos : 0 < ∏ r ∈ Finset.univ \ I, p r := Finset.prod_pos fun r _ ↦ (hp_prime r).pos
  have hB_det : (ex2SubmatrixBasis m p I).det ≠ 0 := by
    rw [det_ex2SubmatrixBasis hm p I]; exact_mod_cast hP_pos.ne'
  rw [latticeDet_def, range_mulVecLin_ex2Submatrix hm hp_mono hp_prime hI, ← latticeDet_def,
    latticeDet_eq_natAbs_det _ hB_det, det_ex2SubmatrixBasis hm p I, Int.natAbs_natCast]

private lemma ex2Matrix_mulVec_zero {m n : ℕ} (hm : 0 < m) (p : Fin n → ℕ)
    (x : Fin (n + (m - 1)) → ℤ) :
    (ex2Matrix m p *ᵥ x) ⟨0, hm⟩ = ∑ j : Fin n, (ex2Q p j : ℤ) * x ⟨j.val, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct]
  let S : Finset (Fin (n + (m - 1))) := Finset.univ.image (Fin.castLE (Nat.le_add_right n (m - 1)))
  rw [← Finset.sum_subset (s₁ := S) (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective (Nat.le_add_right n (m - 1)) h)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [ex2Matrix_apply, Fin.val_castLE, j.isLt, ↓reduceDIte, ↓reduceIte, Fin.eta]
    exact congrArg ((ex2Q p j : ℤ) * x ·) (Fin.ext rfl)
  · intro j _ hj
    have hge : ¬ (j.val < n) := fun hlt ↦
      hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [ex2Matrix_apply, hge]

private lemma ex2Matrix_mulVec_of_pos {m n : ℕ} (p : Fin n → ℕ) (x : Fin (n + (m - 1)) → ℤ)
    {i : Fin m} (hi : i.val ≠ 0) :
    (ex2Matrix m p *ᵥ x) i = x ⟨n + (i.val - 1), by have := i.isLt; omega⟩ := by
  let j₀ : Fin (n + (m - 1)) := ⟨n + (i.val - 1), by have := i.isLt; omega⟩
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j₀]
  · have hj₀_ge : ¬ (j₀.val < n) := by simp [j₀]
    have hj₀_eq : i.val = j₀.val - n + 1 := by simp [j₀]; omega
    rw [ex2Matrix_apply, dite_eq_right hj₀_ge, ite_eq_left hj₀_eq, one_mul]
  · intro j _ hne
    by_cases hj : j.val < n
    · simp [ex2Matrix_apply, hj, hi]
    · have hne' : i.val ≠ j.val - n + 1 := fun heq ↦ hne (Fin.ext (by simp only [j₀]; omega))
      simp [ex2Matrix_apply, hj, hne']
  · intro h; exact absurd (Finset.mem_univ j₀) h

/-- The columns of `ex2Matrix m p` generate the full integer lattice `ℤ^m`. -/
theorem intLattice_ex2Matrix (m : ℕ) {n : ℕ} (hn : 0 < n) {p : Fin n → ℕ}
    (hp_mono : StrictMono p) (hp_prime : ∀ i, Nat.Prime (p i)) :
    intLattice (ex2Matrix m p) = intVecCast '' Set.univ := by
  refine Set.Subset.antisymm (fun _ ⟨x, hx⟩ ↦
    ⟨ex2Matrix m p *ᵥ x, Set.mem_univ _, hx ▸ (intMatCast_mulVec_intVecCast _ _).symm⟩) ?_
  rintro _ ⟨b, -, rfl⟩; rw [mem_intLattice]
  by_cases hm0 : m = 0
  · subst hm0; exact ⟨0, Subsingleton.elim _ _⟩
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  have hgcd1 : (Finset.univ : Finset (Fin n)).gcd (ex2Q p) = 1 := by
    rw [gcd_ex2Q hp_mono hp_prime ⟨⟨0, hn⟩, Finset.mem_univ _⟩]; simp
  obtain ⟨c, hc⟩ := exists_sum_mul_eq_gcd (Finset.univ : Finset (Fin n)) (ex2Q p)
  rw [hgcd1, Nat.cast_one] at hc
  let x : Fin (n + (m - 1)) → ℤ := fun j ↦
    if h : j.val < n then b ⟨0, hm⟩ * c ⟨j.val, h⟩
    else b ⟨j.val - n + 1, by have := j.isLt; omega⟩
  refine ⟨x, ?_⟩; rw [intMatCast_mulVec_intVecCast]
  refine congrArg intVecCast (funext fun i ↦ ?_)
  by_cases hi0 : i.val = 0
  · obtain rfl : i = ⟨0, hm⟩ := Fin.ext hi0
    rw [ex2Matrix_mulVec_zero hm]
    have hterm : ∀ j : Fin n, (ex2Q p j : ℤ) * x ⟨j.val, by omega⟩ =
        b ⟨0, hm⟩ * (c j * (ex2Q p j : ℤ)) := fun j ↦ by
      dsimp only [x]; rw [dite_eq_left j.isLt]; ring
    simp_rw [hterm, ← Finset.mul_sum, hc, mul_one]
  · rw [ex2Matrix_mulVec_of_pos p x hi0]
    have hge : ¬ (n + (i.val - 1) < n) := by omega
    dsimp only [x]; rw [dite_eq_right hge]; congr 1; ext; simp; omega

/-- The matrix `ex2Matrix m p` has full row rank when `n ≥ 1` and `p` consists of strictly
increasing primes. -/
theorem hasFullRowRank_ex2Matrix (m : ℕ) {n : ℕ} (hn : 0 < n) {p : Fin n → ℕ}
    (hp_mono : StrictMono p) (hp_prime : ∀ i, Nat.Prime (p i)) :
    HasFullRowRank (ex2Matrix m p) := by
  rw [hasFullRowRank_def]
  have htop : LinearMap.range (intMatCast (ex2Matrix m p)).mulVecLin = ⊤ := by
    rw [← top_le_iff]; intro v _
    have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]; refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨x, hx⟩ := (mem_intLattice).mp
      (show intVecCast (Pi.single i (1 : ℤ)) ∈ intLattice (ex2Matrix m p) by
        rw [intLattice_ex2Matrix m hn hp_mono hp_prime]; exact ⟨Pi.single i 1, Set.mem_univ _, rfl⟩)
    exact ⟨intVecCast x, by rw [Matrix.mulVecLin_apply, hx]; ext r; simp [Pi.single_apply]⟩
  have hr := congrArg (fun S : Submodule ℝ (Fin m → ℝ) ↦ Module.finrank ℝ S) htop
  rwa [finrank_top, Module.finrank_fin_fun] at hr

/-- The suffix index set `Ihat = {i : Fin n | n + m - 1 - k ≤ i.val}` in Example 2. -/
def ex2Ihat (m n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ n + m - 1 - k ≤ i.val

lemma ex2Ihat_card {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hmk : m ≤ k) (hkn : k ≤ n + m - 1) :
    (ex2Ihat m n k).card = k - (m - 1) := by
  let t : ℕ := n + m - 1 - k
  have htn : t ≤ n := by omega
  let Khat : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < t
  have hK_eq : Khat = Finset.univ.image (Fin.castLE htn) := by
    ext i; simp only [Khat, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ ↦ by subst hr; exact r.isLt⟩
  have hK_card : Khat.card = t := by
    rw [hK_eq, Finset.card_image_of_injective _ (Fin.castLE_injective htn), Finset.card_fin]
  have hdisj : Disjoint Khat (ex2Ihat m n k) := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by
    dsimp [t] at h1; omega
  have hunion : Khat ∪ ex2Ihat m n k = Finset.univ := by
    ext i; simp only [Khat, ex2Ihat, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; dsimp [t]; omega
  have hsum : Khat.card + (ex2Ihat m n k).card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  omega

/-- Covering bound for `ex2Submatrix m p (ex2Ihat m n k)` via `lemma_lattice_covering_int`:
for every `b ∈ ℤ^m`, `min_{x ∈ ℤ^{|Ihat|+m-1}} ‖D_{Ihat} x - b‖_∞ ≤ ⌊(1/2) ∏_{i < m+n-1-k} p_i⌋`.
-/
theorem ex2Submatrix_ihat_covering {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) {p : Fin n → ℕ}
    (hp_mono : StrictMono p) (hp_prime : ∀ i, Nat.Prime (p i)) (hmk : m ≤ k)
    (b : Fin m → ℤ) :
    submatrixAppAt (intVecCast '' Set.univ) linfNorm
        (intMatCast (ex2Submatrix m p (ex2Ihat m n k))) (intVecCast b) ≤
      ((∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n + m - 1 - k), p i) / 2 : ℕ) := by
  have hI_ne : (ex2Ihat m n k).Nonempty := by
    refine ⟨⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, ?_⟩
    dsimp only [ex2Ihat]; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
  have hsdiff : Finset.univ \ ex2Ihat m n k =
      Finset.univ.filter (fun i : Fin n ↦ i.val < n + m - 1 - k) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, ex2Ihat, Finset.mem_filter, true_and]
    omega
  obtain ⟨x, hx⟩ := lemma_lattice_covering_int (ex2Submatrix m p (ex2Ihat m n k))
    (hasFullRowRank_ex2Submatrix hm hp_mono hp_prime hI_ne) b
  rw [latticeDet_ex2Submatrix hm hp_mono hp_prime hI_ne, hsdiff] at hx
  rw [submatrixAppAt_def]
  have hbdd : BddBelow {r : ℝ | ∃ v ∈ intVecCast '' Set.univ,
      r = linfNorm (intMatCast (ex2Submatrix m p (ex2Ihat m n k)) *ᵥ v - intVecCast b)} :=
    ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ linfNorm_nonneg _⟩
  exact (csInf_le hbdd ⟨intVecCast x, ⟨x, Set.mem_univ x, rfl⟩, rfl⟩).trans hx

private lemma fin_le_of_strictMono {k n : ℕ} {f : Fin k → Fin n} (hf : StrictMono f)
    (a : Fin k) : a.val ≤ (f a).val := by
  rcases a with ⟨a, ha⟩
  induction a with
  | zero => exact Nat.zero_le _
  | succ a ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt ha)) (hf (Nat.lt_succ_self a)))

private lemma prod_filter_lt_le_prod_of_strictMono {n t : ℕ} {p : Fin n → ℕ}
    (hp_mono : StrictMono p) (hp_pos : ∀ i, 1 ≤ p i) {S : Finset (Fin n)} (ht : t ≤ S.card) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < t), p i) ≤ ∏ i ∈ S, p i := by
  have htn : t ≤ n := ht.trans ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let f : Fin t → Fin n := fun u ↦ (e ⟨u.val, lt_of_lt_of_le u.isLt ht⟩).1
  have hf_strict : StrictMono f := fun u₁ u₂ hu ↦
    e.strictMono (show (⟨u₁.val, _⟩ : Fin S.card) < ⟨u₂.val, _⟩ from hu)
  have hprod_t : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < t), p i) =
      ∏ u : Fin t, p ⟨u.val, lt_of_lt_of_le u.isLt htn⟩ :=
    (Finset.prod_bij (fun u _ ↦ ⟨u.val, lt_of_lt_of_le u.isLt htn⟩)
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)).symm
  have hprod_S : ∏ i ∈ S, p i = ∏ v : Fin S.card, p (e v).1 := by
    rw [← Finset.prod_attach S]; exact (Equiv.prod_comp e.toEquiv fun x : S ↦ p x.1).symm
  let g : Fin t ↪ Fin S.card :=
    ⟨fun u ↦ ⟨u.val, lt_of_lt_of_le u.isLt ht⟩,
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hprod_split : ∏ v : Fin S.card, p (e v).1 =
      (∏ v ∈ Finset.univ.image g, p (e v).1) *
        (∏ v ∈ Finset.univ \ Finset.univ.image g, p (e v).1) :=
    (Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image g))).symm.trans (mul_comm _ _)
  rw [hprod_t, hprod_S, hprod_split]
  have hle_left : (∏ u : Fin t, p ⟨u.val, lt_of_lt_of_le u.isLt htn⟩) ≤
      ∏ v ∈ Finset.univ.image g, p (e v).1 := by
    rw [Finset.prod_image (fun a _ b _ h ↦ g.injective h)]
    exact Finset.prod_le_prod fun u _ ↦ hp_mono.monotone
      (show (⟨u.val, lt_of_lt_of_le u.isLt htn⟩ : Fin n) ≤ f u from
        fin_le_of_strictMono hf_strict u)
  exact le_mul_of_le_of_one_le hle_left (Finset.one_le_prod fun v _ ↦ hp_pos (e v).1)

private lemma card_filter_ge_n (m n : ℕ) :
    (Finset.univ.filter fun j : Fin (n + (m - 1)) ↦ n ≤ j.val).card = m - 1 := by
  have heq : (Finset.univ.filter fun j : Fin (n + (m - 1)) ↦ n ≤ j.val) =
      Finset.univ.image (Fin.natAdd n) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hj ↦ ⟨⟨j.val - n, by have := j.isLt; omega⟩, Fin.ext (by simp; omega)⟩,
      fun ⟨r, hr⟩ ↦ by subst hr; simp⟩
  have hinj : Function.Injective (Fin.natAdd n : Fin (m - 1) → Fin (n + (m - 1))) := fun a b h ↦ by
    have hv := congrArg Fin.val h; simp only [Fin.val_natAdd] at hv; exact Fin.ext (by omega)
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_fin]

private lemma ex2Matrix_appAt_le {m n k : ℕ} (hm : 0 < m) {p : Fin n → ℕ}
    (hp_mono : StrictMono p) (hp_prime : ∀ i, Nat.Prime (p i)) (hmk : m ≤ k) (hkn : k ≤ n + m - 1)
    (b₀ : Fin (n + (m - 1)) → ℤ) :
    appAt (intVecCast '' Set.univ) k linfNorm (intMatCast (ex2Matrix m p))
        (intMatCast (ex2Matrix m p) *ᵥ intVecCast b₀) ≤
      ((∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n + m - 1 - k), p i) / 2 : ℕ) := by
  let t : ℕ := n + m - 1 - k
  let Khat : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < t)
  let Ihat : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ t ≤ i.val)
  let Phat : ℕ := ∏ i ∈ Khat, p i
  have hPhat_pos : 0 < Phat := Finset.prod_pos fun i _ ↦ (hp_prime i).pos
  have hIhat_ne : Ihat.Nonempty := ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by dsimp [t]; omega⟩⟩
  have hIhat_card : Ihat.card = k - (m - 1) := by
    have htn : t ≤ n := by dsimp [t]; omega
    have hK_eq : Khat = Finset.univ.image (Fin.castLE htn) := by
      ext i; simp only [Khat, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ ↦ by subst hr; exact r.isLt⟩
    have hK_card : Khat.card = t := by
      rw [hK_eq, Finset.card_image_of_injective _ (Fin.castLE_injective htn), Finset.card_fin]
    have hdisj : Disjoint Khat Ihat := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : Khat ∪ Ihat = Finset.univ := by
      ext i; simp only [Khat, Ihat, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; omega
    have hsum : Khat.card + Ihat.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
    omega
  have hsdiff : Finset.univ \ Ihat = Khat := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, Khat, Ihat]
    omega
  obtain ⟨c, hc⟩ := exists_sum_mul_eq_gcd Ihat (ex2Q p)
  rw [gcd_ex2Q hp_mono hp_prime hIhat_ne, hsdiff] at hc
  let b₁ : Fin m → ℤ := ex2Matrix m p *ᵥ b₀
  let q : ℤ := round ((b₁ ⟨0, hm⟩ : ℝ) / (Phat : ℝ))
  let x : Fin (n + (m - 1)) → ℤ := fun j ↦
    if h : j.val < n then (if ⟨j.val, h⟩ ∈ Ihat then q * c ⟨j.val, h⟩ else 0)
    else b₁ ⟨j.val - n + 1, by have := j.isLt; omega⟩
  have hsupp_x : supportCard (intVecCast x) ≤ k := by
    rw [supportCard_intVecCast, supportCard_def]
    let J₁ : Finset (Fin (n + (m - 1))) := Ihat.image (Fin.castLE (Nat.le_add_right n (m - 1)))
    let J₂ : Finset (Fin (n + (m - 1))) :=
      Finset.univ.filter (fun j : Fin (n + (m - 1)) ↦ n ≤ j.val)
    have hsub : (Finset.univ.filter fun j : Fin (n + (m - 1)) ↦ x j ≠ 0) ⊆ J₁ ∪ J₂ := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_cases hjn : j.val < n
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨j.val, hjn⟩, ?_, Fin.ext rfl⟩)
        by_contra hnot; simp [x, hjn, hnot] at hj
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hjn⟩)
    calc (Finset.univ.filter fun j : Fin (n + (m - 1)) ↦ x j ≠ 0).card
        ≤ (J₁ ∪ J₂).card := Finset.card_le_card hsub
      _ ≤ J₁.card + J₂.card := Finset.card_union_le _ _
      _ ≤ Ihat.card + (m - 1) := Nat.add_le_add Finset.card_image_le (card_filter_ge_n m n).le
      _ = k := by omega
  have hdiff_coord : ∀ i : Fin m,
      ((ex2Matrix m p *ᵥ x) i - b₁ i) =
        if i.val = 0 then q * (Phat : ℤ) - b₁ ⟨0, hm⟩ else 0 := fun i ↦ by
    by_cases hi0 : i.val = 0
    · obtain rfl : i = ⟨0, hm⟩ := Fin.ext hi0
      rw [ite_eq_left rfl, ex2Matrix_mulVec_zero hm]
      have hsum_eq : ∑ j : Fin n, (ex2Q p j : ℤ) * x ⟨j.val, by omega⟩ = q * (Phat : ℤ) := by
        rw [← Finset.sum_subset (s₁ := Ihat) (Finset.subset_univ _)]
        · have hterm : ∀ j ∈ Ihat, (ex2Q p j : ℤ) * x ⟨j.val, by omega⟩ =
              q * (c j * (ex2Q p j : ℤ)) := fun j hj ↦ by
            dsimp only [x]; rw [dite_eq_left j.isLt, ite_eq_left hj]; ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hc]
        · intro j _ hj; dsimp only [x]; rw [dite_eq_left j.isLt, ite_eq_right hj, mul_zero]
      rw [hsum_eq]
    · rw [ite_eq_right hi0, ex2Matrix_mulVec_of_pos p x hi0]
      have hge : ¬ (n + (i.val - 1) < n) := by omega
      have hx_eq : x ⟨n + (i.val - 1), by omega⟩ = b₁ i := by
        dsimp only [x]; rw [dite_eq_right hge]; congr 1; ext; simp; omega
      rw [hx_eq, sub_self]
  have hbound_0 : ((q * (Phat : ℤ) - b₁ ⟨0, hm⟩).natAbs) ≤ Phat / 2 := by
    have hP_pos_real : (0 : ℝ) < (Phat : ℝ) := by exact_mod_cast hPhat_pos
    have hround : |(q : ℝ) * (Phat : ℝ) - (b₁ ⟨0, hm⟩ : ℝ)| ≤ (Phat : ℝ) / 2 := by
      have hdiv := mul_div_cancel₀ (b₁ ⟨0, hm⟩ : ℝ) hP_pos_real.ne'
      have hrew : (q : ℝ) * (Phat : ℝ) - (b₁ ⟨0, hm⟩ : ℝ) =
          (Phat : ℝ) * ((round ((b₁ ⟨0, hm⟩ : ℝ) / (Phat : ℝ)) : ℝ) -
            (b₁ ⟨0, hm⟩ : ℝ) / (Phat : ℝ)) := by dsimp only [q]; linarith
      rw [hrew, abs_mul, abs_of_pos hP_pos_real, abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left (abs_sub_round _) hP_pos_real.le).trans_eq (by ring)
    have h2real : (2 : ℝ) * (((q * (Phat : ℤ) - b₁ ⟨0, hm⟩).natAbs : ℕ) : ℝ) ≤ (Phat : ℝ) := by
      rw [natAbs_cast_real]; push_cast; linarith
    have h2nat : 2 * (q * (Phat : ℤ) - b₁ ⟨0, hm⟩).natAbs ≤ Phat := by exact_mod_cast h2real
    omega
  have hnorm_le : linfNorm (intMatCast (ex2Matrix m p) *ᵥ intVecCast x -
      intMatCast (ex2Matrix m p) *ᵥ intVecCast b₀) ≤ ((Phat / 2 : ℕ) : ℝ) := by
    refine (linfNorm_le_iff (Nat.cast_nonneg _)).mpr fun i ↦ ?_
    have hrew : (intMatCast (ex2Matrix m p) *ᵥ intVecCast x -
        intMatCast (ex2Matrix m p) *ᵥ intVecCast b₀) i =
        (((ex2Matrix m p *ᵥ x) i - b₁ i : ℤ) : ℝ) := by
      simp [intMatCast_mulVec_intVecCast, Pi.sub_apply, intVecCast_apply, b₁]
    rw [hrew, hdiff_coord i]
    split_ifs
    · rw [← natAbs_cast_real]; exact_mod_cast hbound_0
    · simp
  rw [appAt_def]
  have hbdd_at : BddBelow {r : ℝ | ∃ y ∈ intVecCast '' Set.univ,
      supportCard y ≤ k ∧ r = linfNorm (intMatCast (ex2Matrix m p) *ᵥ y -
        intMatCast (ex2Matrix m p) *ᵥ intVecCast b₀)} :=
    ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ linfNorm_nonneg _⟩
  exact (csInf_le hbdd_at ⟨intVecCast x, ⟨x, Set.mem_univ x, rfl⟩, hsupp_x, rfl⟩).trans hnorm_le

/-- For `m, n ≥ 1`, strictly increasing primes `p_0 < ... < p_{n-1}`, and `m ≤ k ≤ n + m - 1`,
`app_{ℤ^{m+n-1}, k, ‖·‖_∞}(ex2Matrix m p) = ⌊(1/2) * ∏_{i < n + m - 1 - k} p_i⌋`. -/
theorem ex_lattice_exponential_behavior {m n k : ℕ} (hm : 0 < m) (hn : 0 < n)
    {p : Fin n → ℕ} (hp_mono : StrictMono p) (hp_prime : ∀ i, Nat.Prime (p i))
    (hmk : m ≤ k) (hkn : k ≤ n + m - 1) :
    app (intVecCast '' Set.univ) k linfNorm (intMatCast (ex2Matrix m p)) =
      ((∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n + m - 1 - k), p i) / 2 : ℕ) := by
  let t : ℕ := n + m - 1 - k
  let Phat : ℕ := ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < t), p i
  have hbound_at : ∀ b ∈ (fun x ↦ intMatCast (ex2Matrix m p) *ᵥ x) '' (intVecCast '' Set.univ),
      appAt (intVecCast '' Set.univ) k linfNorm (intMatCast (ex2Matrix m p)) b ≤
        ((Phat / 2 : ℕ) : ℝ) := by
    rintro _ ⟨_, ⟨b₀, -, rfl⟩, rfl⟩
    exact ex2Matrix_appAt_le hm hp_mono hp_prime hmk hkn b₀
  have hupper : app (intVecCast '' Set.univ) k linfNorm (intMatCast (ex2Matrix m p)) ≤
      ((Phat / 2 : ℕ) : ℝ) := by
    rw [app_def]
    refine csSup_le ⟨appAt (intVecCast '' Set.univ) k linfNorm (intMatCast (ex2Matrix m p)) 0,
        ⟨0, ⟨0, ⟨0, Set.mem_univ 0, intVecCast_zero⟩, mulVec_zero _⟩, rfl⟩⟩ ?_
    rintro _ ⟨b, hb, rfl⟩; exact hbound_at b hb
  have hlower : ((Phat / 2 : ℕ) : ℝ) ≤
      app (intVecCast '' Set.univ) k linfNorm (intMatCast (ex2Matrix m p)) := by
    let N : ℤ := ((Phat / 2 : ℕ) : ℤ) + 1
    let bhat : Fin m → ℤ := fun i ↦ if i.val = 0 then ((Phat / 2 : ℕ) : ℤ) else N
    have hbhat_mem : intVecCast bhat ∈
        (fun x ↦ intMatCast (ex2Matrix m p) *ᵥ x) '' (intVecCast '' Set.univ) := by
      obtain ⟨y, hy⟩ := (mem_intLattice).mp
        (show intVecCast bhat ∈ intLattice (ex2Matrix m p) by
          rw [intLattice_ex2Matrix m hn hp_mono hp_prime]; exact ⟨bhat, Set.mem_univ bhat, rfl⟩)
      exact ⟨intVecCast y, ⟨y, Set.mem_univ y, rfl⟩, hy⟩
    have hat_ge : ((Phat / 2 : ℕ) : ℝ) ≤
        appAt (intVecCast '' Set.univ) k linfNorm
          (intMatCast (ex2Matrix m p)) (intVecCast bhat) := by
      rw [appAt_def]
      refine le_csInf ⟨linfNorm (intMatCast (ex2Matrix m p) *ᵥ 0 - intVecCast bhat),
          ⟨0, ⟨0, Set.mem_univ 0, intVecCast_zero⟩, by simp, rfl⟩⟩ ?_
      rintro r ⟨x, ⟨z, -, rfl⟩, hsupp, rfl⟩
      rw [supportCard_intVecCast] at hsupp
      by_cases hmissing : ∃ r : Fin (m - 1), z ⟨n + r.val, by omega⟩ = 0
      · obtain ⟨r, hr0⟩ := hmissing
        let i₀ : Fin m := ⟨r.val + 1, by omega⟩
        have hi₀0 : i₀.val ≠ 0 := by simp [i₀]
        have hcoord0 : (ex2Matrix m p *ᵥ z) i₀ = 0 := by
          rw [ex2Matrix_mulVec_of_pos p z hi₀0]; exact hr0 ▸ congrArg z (Fin.ext (by simp [i₀]))
        have hgeN : ((Phat / 2 : ℕ) : ℝ) ≤
            |((intMatCast (ex2Matrix m p) *ᵥ intVecCast z - intVecCast bhat) i₀)| := by
          have hbhat_i₀ : bhat i₀ = N := by simp [bhat, hi₀0]
          rw [intMatCast_mulVec_intVecCast, Pi.sub_apply, intVecCast_apply, intVecCast_apply,
            hcoord0, hbhat_i₀, Int.cast_zero, zero_sub, abs_neg]
          have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := by dsimp [N]; positivity
          rw [abs_of_nonneg hN_nonneg]; dsimp only [N]
          rw [Int.cast_add, Int.cast_natCast, Int.cast_one]; linarith
        exact hgeN.trans (abs_apply_le_linfNorm _ i₀)
      · push Not at hmissing
        let I : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ z ⟨j.val, by omega⟩ ≠ 0)
        let J₂ : Finset (Fin (n + (m - 1))) :=
          Finset.univ.filter (fun j : Fin (n + (m - 1)) ↦ n ≤ j.val)
        let J₁ : Finset (Fin (n + (m - 1))) := I.image (Fin.castLE (Nat.le_add_right n (m - 1)))
        have hJ_sub : J₁ ∪ J₂ ⊆ Finset.univ.filter (fun j : Fin (n + (m - 1)) ↦ z j ≠ 0) := by
          intro j hj; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ j, ?_⟩
          rcases Finset.mem_union.mp hj with hj1 | hj2
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj1; exact (Finset.mem_filter.mp ha).2
          · have hjn : n ≤ j.val := (Finset.mem_filter.mp hj2).2
            have hr_eq : (⟨n + (j.val - n), by have := j.isLt; omega⟩ : Fin (n + (m - 1))) = j := by
              ext; simp; omega
            rw [← hr_eq]; exact hmissing ⟨j.val - n, by have := j.isLt; omega⟩
        have hdisj : Disjoint J₁ J₂ := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj1
          exact Nat.not_le_of_lt a.isLt (Finset.mem_filter.mp hj2).2
        have hI_card : I.card ≤ k - (m - 1) := by
          have hle : J₁.card + J₂.card ≤ k := by
            rw [← Finset.card_union_of_disjoint hdisj]
            have hcard_le := Finset.card_le_card hJ_sub
            rw [← supportCard_def z] at hcard_le; exact hcard_le.trans hsupp
          have hJ₁ : J₁.card = I.card :=
            Finset.card_image_of_injective _ (Fin.castLE_injective (Nat.le_add_right n (m - 1)))
          rw [hJ₁, card_filter_ge_n] at hle; omega
        have hcoord0_abs : ((Phat / 2 : ℕ) : ℤ) ≤
            ((ex2Matrix m p *ᵥ z) ⟨0, hm⟩ - ((Phat / 2 : ℕ) : ℤ)).natAbs := by
          by_cases hI_empty : I = ∅
          · have hzero : (ex2Matrix m p *ᵥ z) ⟨0, hm⟩ = 0 := by
              rw [ex2Matrix_mulVec_zero hm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
              have hnot : j ∉ I := by rw [hI_empty]; simp
              have hz0 : z ⟨j.val, by omega⟩ = 0 := by
                by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              rw [hz0, mul_zero]
            rw [hzero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
          · have hI_ne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI_empty
            let P_I : ℕ := ∏ i ∈ Finset.univ \ I, p i
            have hgcd_I : I.gcd (ex2Q p) = P_I := gcd_ex2Q hp_mono hp_prime hI_ne
            have hdvd_sum : (P_I : ℤ) ∣ (ex2Matrix m p *ᵥ z) ⟨0, hm⟩ := by
              rw [ex2Matrix_mulVec_zero hm, ← Finset.sum_subset (s₁ := I) (Finset.subset_univ _)]
              · refine Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_left
                  (Int.natCast_dvd_natCast.mpr (hgcd_I ▸ Finset.gcd_dvd hj)) _
              · intro j _ hj
                have hz0 : z ⟨j.val, by omega⟩ = 0 := by
                  by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
                rw [hz0, mul_zero]
            have hPhat_le_PI : Phat ≤ P_I := by
              have hcard_sdiff : t ≤ (Finset.univ \ I).card := by
                rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
              exact prod_filter_lt_le_prod_of_strictMono hp_mono
                (fun i ↦ (hp_prime i).one_lt.le) hcard_sdiff
            rcases eq_or_ne ((ex2Matrix m p *ᵥ z) ⟨0, hm⟩) 0 with h0 | hne0
            · rw [h0, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
            · obtain ⟨c, hc⟩ := hdvd_sum
              have hc_ne0 : c ≠ 0 := fun hc0 ↦ hne0 (by rw [hc, hc0, mul_zero])
              have hP_le_abs : Phat ≤ ((ex2Matrix m p *ᵥ z) ⟨0, hm⟩).natAbs := by
                rw [hc, Int.natAbs_mul, Int.natAbs_natCast]
                exact hPhat_le_PI.trans (Nat.le_mul_of_pos_right P_I (Int.natAbs_pos.mpr hc_ne0))
              have htri : ((ex2Matrix m p *ᵥ z) ⟨0, hm⟩).natAbs ≤
                  ((ex2Matrix m p *ᵥ z) ⟨0, hm⟩ - ((Phat / 2 : ℕ) : ℤ)).natAbs + Phat / 2 := by
                have hadd : (ex2Matrix m p *ᵥ z) ⟨0, hm⟩ =
                    ((ex2Matrix m p *ᵥ z) ⟨0, hm⟩ - ((Phat / 2 : ℕ) : ℤ)) +
                      ((Phat / 2 : ℕ) : ℤ) := by ring
                conv_lhs => rw [hadd]
                exact (Int.natAbs_add_le _ _).trans_eq (by rw [Int.natAbs_natCast])
              omega
        have hge0 : ((Phat / 2 : ℕ) : ℝ) ≤
            |((intMatCast (ex2Matrix m p) *ᵥ intVecCast z - intVecCast bhat) ⟨0, hm⟩)| := by
          have hbhat0 : bhat ⟨0, hm⟩ = ((Phat / 2 : ℕ) : ℤ) := rfl
          rw [intMatCast_mulVec_intVecCast, Pi.sub_apply, intVecCast_apply, intVecCast_apply,
            hbhat0, ← Int.cast_sub, ← natAbs_cast_real]
          exact_mod_cast hcoord0_abs
        exact hge0.trans (abs_apply_le_linfNorm _ ⟨0, hm⟩)
    have hbdd : BddAbove {r : ℝ | ∃ b ∈ (fun x ↦ intMatCast (ex2Matrix m p) *ᵥ x) ''
        (intVecCast '' Set.univ), r = appAt (intVecCast '' Set.univ) k linfNorm
          (intMatCast (ex2Matrix m p)) b} :=
      ⟨((Phat / 2 : ℕ) : ℝ), fun _ ⟨b, hb, hr⟩ ↦ hr ▸ hbound_at b hb⟩
    rw [app_def]
    exact hat_ge.trans (le_csSup hbdd ⟨intVecCast bhat, hbhat_mem, rfl⟩)
  exact le_antisymm hupper hlower

/-- Floor-notation form of `ex_lattice_exponential_behavior`:
`app_{ℤ^{m+n-1}, k, ‖·‖_∞}(ex2Matrix m p) = ⌊(1/2) * ∏_{i < n + m - 1 - k} p_i⌋`. -/
theorem ex_lattice_exponential_behavior_floor {m n k : ℕ} (hm : 0 < m) (hn : 0 < n)
    {p : Fin n → ℕ} (hp_mono : StrictMono p) (hp_prime : ∀ i, Nat.Prime (p i))
    (hmk : m ≤ k) (hkn : k ≤ n + m - 1) :
    app (intVecCast '' Set.univ) k linfNorm (intMatCast (ex2Matrix m p)) =
      (⌊(1 / 2 : ℝ) *
        ((∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n + m - 1 - k), p i : ℕ) : ℝ)⌋ :
          ℝ) := by
  rw [ex_lattice_exponential_behavior hm hn hp_mono hp_prime hmk hkn]
  set P : ℕ := ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n + m - 1 - k), p i
  have hfloor : ⌊(1 / 2 : ℝ) * (P : ℝ)⌋ = ((P / 2 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    have h1r : (2 : ℝ) * ((P / 2 : ℕ) : ℝ) ≤ (P : ℝ) := by
      exact_mod_cast (show 2 * (P / 2) ≤ P by omega)
    have h2r : (P : ℝ) < (2 : ℝ) * ((P / 2 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (show P < 2 * (P / 2) + 2 by omega)
    constructor <;> linarith
  rw [← Int.cast_natCast (P / 2), ← hfloor]

private lemma ex2Q_last_le {n : ℕ} (hn : 0 < n) {p : Fin n → ℕ} (hp_mono : StrictMono p)
    (hp_pos : ∀ i, 0 < p i) (i : Fin n) :
    ex2Q p ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ ex2Q p i := by
  have hprod : ∀ j : Fin n, ex2Q p j * p j = ∏ r : Fin n, p r := fun j ↦ by
    rw [ex2Q_def, mul_comm, Finset.mul_prod_erase Finset.univ p (Finset.mem_univ j)]
  have hpi_le : p i ≤ p ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
    hp_mono.monotone (show i ≤ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ from Nat.le_pred_of_lt i.isLt)
  have hmul : ex2Q p ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ *
      p ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = ex2Q p i * p i :=
    (hprod ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).trans (hprod i).symm
  have hp_i_pos : 0 < p i := hp_pos i
  nlinarith

/-- For `m, n ≥ 1` and strictly increasing primes `p_0 < ... < p_{n-1}`, the smallest invertible
`m × m` subdeterminant of `ex2Matrix m p` equals `q_{n-1} = ∏_{i < n - 1} p_i`. -/
theorem minInvertibleSubdet_ex2Matrix {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {p : Fin n → ℕ}
    (hp_mono : StrictMono p) (hp_prime : ∀ i, Nat.Prime (p i)) :
    minInvertibleSubdet (ex2Matrix m p) = ex2Q p ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  classical
  have hp_pos : ∀ i, 0 < p i := fun i ↦ (hp_prime i).pos
  have hq_pos : ∀ i, 0 < ex2Q p i := fun i ↦ Finset.prod_pos fun j _ ↦ hp_pos j
  let lastN : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  refine le_antisymm ?_ ?_
  · let s₀ : Fin m ↪ Fin (n + (m - 1)) :=
      { toFun := fun j ↦
          if hj : j.val = 0 then ⟨n - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hn zero_lt_one)
            (Nat.le_add_right n (m - 1))⟩
          else ⟨n + (j.val - 1), by have := j.isLt; omega⟩
        inj' := fun j₁ j₂ h ↦ by
          by_cases h1 : j₁.val = 0 <;> by_cases h2 : j₂.val = 0
          · exact Fin.ext (h1.trans h2.symm)
          · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at h; omega
          · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at h; omega
          · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at h; exact Fin.ext (by omega) }
    have hs₀_0 : ∀ j : Fin m, j.val = 0 → (s₀ j).val = n - 1 := fun j hj ↦
      congrArg Fin.val (dite_eq_left hj)
    have hs₀_pos : ∀ j : Fin m, j.val ≠ 0 → (s₀ j).val = n + (j.val - 1) :=
      fun j hj ↦ congrArg Fin.val (dite_eq_right hj)
    have hdiag : (ex2Matrix m p).submatrix id s₀ =
        Matrix.diagonal fun j : Fin m ↦ if j.val = 0 then (ex2Q p lastN : ℤ) else 1 := by
      ext i j; rw [Matrix.submatrix_apply, id_eq, ex2Matrix_apply, Matrix.diagonal_apply]
      by_cases hj : j.val = 0
      · have hlt : (s₀ j).val < n := by rw [hs₀_0 j hj]; omega
        rw [dite_eq_left hlt]
        have hidx : (⟨(s₀ j).val, hlt⟩ : Fin n) = lastN := Fin.ext (hs₀_0 j hj)
        by_cases hij : i = j
        · subst hij; simp [hj, hidx]
        · have hi0 : i.val ≠ 0 := fun hi ↦ hij (Fin.ext (hi.trans hj.symm))
          simp [hi0, hij]
      · have hge : ¬ (s₀ j).val < n := by rw [hs₀_pos j hj]; omega
        rw [dite_eq_right hge]
        have hsj : (s₀ j).val - n + 1 = j.val := by rw [hs₀_pos j hj]; omega
        by_cases hij : i = j
        · subst hij; simp [hsj, hj]
        · have hne : i.val ≠ (s₀ j).val - n + 1 := fun hi ↦ hij (Fin.ext (hi.trans hsj))
          simp [hne, hij]
    have hdet : ((ex2Matrix m p).submatrix id s₀).det = (ex2Q p lastN : ℤ) := by
      rw [hdiag, Matrix.det_diagonal, Finset.prod_eq_single (⟨0, hm⟩ : Fin m)]
      · simp
      · intro i _ hi; have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hi0]
      · intro h; exact absurd (Finset.mem_univ (⟨0, hm⟩ : Fin m)) h
    have hne : ((ex2Matrix m p).submatrix id s₀).det ≠ 0 := by
      rw [hdet]; exact_mod_cast (hq_pos lastN).ne'
    calc minInvertibleSubdet (ex2Matrix m p)
        ≤ ((ex2Matrix m p).submatrix id s₀).det.natAbs := minInvertibleSubdet_le s₀ hne
      _ = ex2Q p lastN := by rw [hdet, Int.natAbs_natCast]
  · obtain ⟨s, hs_det, hs_min⟩ := exists_submatrix_natAbs_det_eq_minInvertibleSubdet
      (hasFullRowRank_ex2Matrix m hn hp_mono hp_prime)
    rw [← hs_min]
    let M : Matrix (Fin m) (Fin m) ℤ := (ex2Matrix m p).submatrix id s
    have hex_lt : ∃ j₀ : Fin m, (s j₀).val < n := by
      by_contra hno; push Not at hno
      have hi0 : ∀ j : Fin m, M ⟨0, hm⟩ j = 0 := fun j ↦ by
        dsimp only [M]
        rw [Matrix.submatrix_apply, id_eq, ex2Matrix_apply, dite_eq_right (Nat.not_lt.mpr (hno j))]
        have hne0 : (0 : ℕ) ≠ (s j).val - n + 1 := by omega
        rw [ite_eq_right hne0]
      exact hs_det (Matrix.det_eq_zero_of_row_eq_zero ⟨0, hm⟩ hi0)
    obtain ⟨j₀, hj₀⟩ := hex_lt
    have huniq : ∀ j : Fin m, j ≠ j₀ → n ≤ (s j).val := fun j hne ↦ by
      by_contra hlt; push Not at hlt
      let v : Fin m → ℤ := fun c ↦
        if c = j₀ then (ex2Q p ⟨(s j).val, hlt⟩ : ℤ)
        else if c = j then -((ex2Q p ⟨(s j₀).val, hj₀⟩ : ℤ))
        else 0
      have hv_ne : v ≠ 0 := fun hv0 ↦ by
        have hvj₀ := congr_fun hv0 j₀
        simp only [v, ↓reduceIte, Pi.zero_apply] at hvj₀
        exact (hq_pos ⟨(s j).val, hlt⟩).ne' (by exact_mod_cast hvj₀)
      have hMv : M *ᵥ v = 0 := by
        ext i; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        have hsum2 : ∑ c : Fin m, M i c * v c = M i j₀ * v j₀ + M i j * v j := by
          rw [← Finset.sum_subset (s₁ := ({j₀, j} : Finset (Fin m))) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hne.symm]
          · intro c _ hc
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
            simp [v, hc.1, hc.2]
        rw [hsum2]
        by_cases hi0 : i.val = 0
        · simp [M, ex2Matrix_apply, hj₀, hlt, hi0, v, hne]; ring
        · simp [M, ex2Matrix_apply, hj₀, hlt, hi0]
      exact hs_det ((Matrix.exists_mulVec_eq_zero_iff).mp ⟨v, hv_ne, hMv⟩)
    let g : Fin m → Fin m := fun j ↦
      if hj : j = j₀ then ⟨0, hm⟩
      else ⟨(s j).val - n + 1, by have := huniq j hj; have := (s j).isLt; omega⟩
    have hg0 : g j₀ = ⟨0, hm⟩ := dite_eq_left rfl
    have hg_ne : ∀ j : Fin m, (hj : j ≠ j₀) →
        g j = ⟨(s j).val - n + 1, by have := huniq j hj; have := (s j).isLt; omega⟩ :=
      fun j hj ↦ dite_eq_right hj
    have hg_inj : Function.Injective g := fun j₁ j₂ heq ↦ by
      by_cases h1 : j₁ = j₀ <;> by_cases h2 : j₂ = j₀
      · exact h1.trans h2.symm
      · have hge2 := huniq j₂ h2
        rw [h1, hg0, hg_ne j₂ h2] at heq
        have hv := congrArg Fin.val heq; dsimp at hv; omega
      · have hge1 := huniq j₁ h1
        rw [h2, hg_ne j₁ h1, hg0] at heq
        have hv := congrArg Fin.val heq; dsimp at hv; omega
      · have hge1 := huniq j₁ h1; have hge2 := huniq j₂ h2
        rw [hg_ne j₁ h1, hg_ne j₂ h2] at heq
        have hv := congrArg Fin.val heq; dsimp at hv
        exact s.injective (Fin.ext (by omega))
    let eb : Fin m ≃ Fin m :=
      Equiv.ofBijective g ⟨hg_inj, Finite.injective_iff_surjective.mp hg_inj⟩
    let e : Equiv.Perm (Fin m) := eb.symm
    have hperm_j0 : e ⟨0, hm⟩ = j₀ := by
      apply eb.injective
      change eb (eb.symm ⟨0, hm⟩) = g j₀
      rw [eb.apply_symm_apply ⟨0, hm⟩, hg0]
    have hM_diag : M.submatrix id e = Matrix.diagonal fun c : Fin m ↦
        if c.val = 0 then (ex2Q p ⟨(s j₀).val, hj₀⟩ : ℤ) else 1 := by
      ext i c
      dsimp only [M]
      rw [Matrix.submatrix_apply, id_eq, Matrix.submatrix_apply, id_eq, ex2Matrix_apply,
        Matrix.diagonal_apply]
      by_cases hc0 : c.val = 0
      · have hc_eq : c = ⟨0, hm⟩ := Fin.ext hc0
        rw [hc_eq, hperm_j0, dite_eq_left hj₀]
        by_cases hic : i = ⟨0, hm⟩
        · subst hic; simp
        · have hi0 : i.val ≠ 0 := fun h ↦ hic (Fin.ext h)
          simp [hi0, hic]
      · have he_ne : e c ≠ j₀ := fun h ↦ hc0 (by
          have : c = ⟨0, hm⟩ := e.injective (h.trans hperm_j0.symm)
          simp [this])
        have hge : ¬ (s (e c)).val < n := Nat.not_lt.mpr (huniq (e c) he_ne)
        have hge_c : g (e c) = c := eb.apply_symm_apply c
        have hs_val : (s (e c)).val - n + 1 = c.val := by
          have hv := congrArg Fin.val hge_c
          simpa [g, he_ne] using hv
        rw [dite_eq_right hge]
        by_cases hic : i = c
        · subst hic; simp [hs_val, hc0]
        · have hne : i.val ≠ (s (e c)).val - n + 1 := fun h ↦ hic (Fin.ext (h.trans hs_val))
          simp [hne, hic]
    have habs_eq : M.det.natAbs = ex2Q p ⟨(s j₀).val, hj₀⟩ := by
      have hdet_eq := Matrix.det_permute' e M
      have hsign : ((Equiv.Perm.sign e : ℤˣ) : ℤ) = 1 ∨
          ((Equiv.Perm.sign e : ℤˣ) : ℤ) = -1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h]
      have h1 : (M.submatrix id e).det.natAbs = M.det.natAbs := by
        rw [hdet_eq, Int.natAbs_mul]; rcases hsign with hs | hs <;> simp [hs]
      rw [← h1, hM_diag, Matrix.det_diagonal, Finset.prod_eq_single (⟨0, hm⟩ : Fin m)]
      · simp
      · intro i _ hi; have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hi0]
      · intro h; exact absurd (Finset.mem_univ (⟨0, hm⟩ : Fin m)) h
    rw [habs_eq]; exact ex2Q_last_le hn hp_mono hp_pos ⟨(s j₀).val, hj₀⟩

/-- Infimum and prefix-product characterizations of `minInvertibleSubdet (ex2Matrix m p)`:
`δ(A) = min_{i} q_i = ∏_{i < n - 1} p_i`. -/
theorem minInvertibleSubdet_ex2Matrix_eq_prod {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {p : Fin n → ℕ}
    (hp_mono : StrictMono p) (hp_prime : ∀ i, Nat.Prime (p i)) :
    minInvertibleSubdet (ex2Matrix m p) =
      ∏ i : Fin (n - 1), p ⟨i.val, by omega⟩ := by
  rw [minInvertibleSubdet_ex2Matrix hm hn hp_mono hp_prime, ex2Q_def]
  symm
  refine Finset.prod_bij (fun i _ ↦ ⟨i.val, by omega⟩)
    (fun i _ ↦ Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j hj ↦ by
      have hj_ne := (Finset.mem_erase.mp hj).1
      have hj_lt : j.val < n - 1 := by
        have := Fin.val_ne_of_ne hj_ne; dsimp at this; have := j.isLt; omega
      exact ⟨⟨j.val, hj_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

theorem minInvertibleSubdet_ex2Matrix_eq_inf {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {p : Fin n → ℕ}
    (hp_mono : StrictMono p) (hp_prime : ∀ i, Nat.Prime (p i)) :
    minInvertibleSubdet (ex2Matrix m p) =
      Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (ex2Q p) := by
  rw [minInvertibleSubdet_ex2Matrix hm hn hp_mono hp_prime]
  exact le_antisymm
    (Finset.le_inf' _ _ fun i _ ↦ ex2Q_last_le hn hp_mono (fun j ↦ (hp_prime j).pos) i)
    (Finset.inf'_le (ex2Q p) (Finset.mem_univ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))

/-- Counterexample showing that `I.Nonempty` is necessary in Example 2
(`sparse_approximation2.tex:234–236`): for `m = 2`, `n = 2`, `p = ![2, 3]`, and `I = ∅`, the
primes satisfy `StrictMono p` and `∀ i, Nat.Prime (p i)`, yet `∅.gcd (ex2Q p) ≠ ∏ i ∉ ∅, p i`,
`D_∅` does not have full row rank, and `ex2SubmatrixBasis 2 p ∅` does not generate `D_∅ ℤ^1`. -/
theorem ex_lattice_exponential_behavior_empty_counterexample :
    StrictMono (![2, 3] : Fin 2 → ℕ) ∧
      (∀ i : Fin 2, Nat.Prime (![2, 3] i)) ∧
      (∅ : Finset (Fin 2)).gcd (ex2Q ![2, 3]) ≠
        ∏ i ∈ Finset.univ \ (∅ : Finset (Fin 2)), ![2, 3] i ∧
      ¬ HasFullRowRank (ex2Submatrix 2 ![2, 3] ∅) ∧
      LinearMap.range (ex2Submatrix 2 ![2, 3] ∅).mulVecLin ≠
        LinearMap.range (ex2SubmatrixBasis 2 ![2, 3] ∅).mulVecLin := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i
    · exact Nat.prime_two
    · exact Nat.prime_three
  · simp [Finset.gcd_empty, Fin.prod_univ_two]
  · intro hfull; have hle := hfull.le_cols; simp at hle
  · intro heq
    have hmem : (ex2SubmatrixBasis 2 ![2, 3] ∅).mulVecLin (Pi.single 0 1) ∈
        LinearMap.range (ex2Submatrix 2 ![2, 3] ∅).mulVecLin := by
      rw [heq]; exact ⟨Pi.single 0 1, rfl⟩
    obtain ⟨x, hx⟩ := hmem
    have hx0 := congr_fun hx 0
    have hlhs : (ex2Submatrix 2 ![2, 3] ∅ *ᵥ x) 0 = 0 := by
      change (ex2Submatrix 2 ![2, 3] ∅ *ᵥ x) ⟨0, by decide⟩ = 0
      rw [ex2Submatrix_mulVec_zero (by decide) ![2, 3] ∅ x]
      exact Finset.sum_eq_zero fun r _ ↦ absurd r.isLt (by simp)
    have hrhs : (ex2SubmatrixBasis 2 ![2, 3] ∅ *ᵥ Pi.single 0 (1 : ℤ)) 0 = 6 := by
      rw [ex2SubmatrixBasis_def, Matrix.mulVec_diagonal]
      simp [Fin.prod_univ_two]
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hlhs, hrhs] at hx0
    omega

/-- Unconditional non-degenerate witness showing that the hypotheses of
`ex_lattice_exponential_behavior` are jointly satisfiable on `m = 2`, `n = 2`, `k = 2`,
and `p = ![2, 3]`. -/
theorem ex_lattice_exponential_behavior_witness :
    let p : Fin 2 → ℕ := ![2, 3]
    (0 : ℕ) < 2 ∧ (0 : ℕ) < 2 ∧ StrictMono p ∧ (∀ i : Fin 2, Nat.Prime (p i)) ∧
      (2 : ℕ) ≤ 2 ∧ (2 : ℕ) ≤ 2 + 2 - 1 := by
  dsimp only
  refine ⟨by decide, by decide, ?_, ?_, le_rfl, by decide⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i
    · exact Nat.prime_two
    · exact Nat.prime_three

end Example2

end Papers.arxiv_2410_23990

end
