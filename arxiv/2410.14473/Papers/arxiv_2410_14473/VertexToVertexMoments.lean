module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Alexandru Zaharescu,
   "Super-regular polytopes in cyclotomic hypercubes", arXiv:2410.14473 (arXiv:2410.14473v1),
   https://arxiv.org/abs/2410.14473. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14473.NormalizedDistance

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moments of Vertex-to-Vertex Distances in Cyclotomic Hypercubes

Exact closed-form formulas for the average squared normalized distance, fourth moment, and second
moment about the mean of normalized distances between pairs of vertices in the cyclotomic hypercube
$\mathcal{V}(p, N)$.

## Main declarations

- `Papers.«arxiv-2410.14473».avgSqDistVertices`: average squared normalized distance
  $A_{p, N}(\mathcal{V}, \mathcal{V})$ between pairs of vertices in $\mathcal{V}(p, N)$.
- `Papers.«arxiv-2410.14473».avgSqDistVertices_def`,
  `Papers.«arxiv-2410.14473».avgSqDistVertices_eq`: definitional lemma and exact formula
  $A_{p, N}(\mathcal{V}, \mathcal{V}) = \frac{1}{2}(1 - p^{-1} - p^{-2})$.
- `Papers.«arxiv-2410.14473».fourthMomentVertices`: fourth moment
  $L_{p, N}(\mathcal{V}, \mathcal{V})$ of normalized distances between pairs of vertices in
  $\mathcal{V}(p, N)$.
- `Papers.«arxiv-2410.14473».fourthMomentVertices_def`,
  `Papers.«arxiv-2410.14473».fourthMomentVertices_eq`: definitional lemma and exact formula
  $L_{p, N}(\mathcal{V}, \mathcal{V}) = \frac{1}{4(p - 1)}(p - 2 + p^{-1} + 2p^{-2} -
  5p^{-3} - 4p^{-4})$.
- `Papers.«arxiv-2410.14473».secondMomentVertices`: second moment about the mean
  $M_{p, N}(\mathcal{V}, \mathcal{V})$ of squared normalized vertex-to-vertex distances.
- `Papers.«arxiv-2410.14473».secondMomentVertices_def`,
  `Papers.«arxiv-2410.14473».secondMomentVertices_nonneg`,
  `Papers.«arxiv-2410.14473».secondMomentVertices_eq_fourth_sub_sq`,
  `Papers.«arxiv-2410.14473».secondMomentVertices_eq`: definitional lemma, nonnegativity, variance
  decomposition, and exact formula
  $M_{p, N}(\mathcal{V}, \mathcal{V}) = \frac{1}{4(p - 1)}(1 - p^{-2} - 4p^{-3} - 3p^{-4})$.

## Source correspondence

Formalizes Section 4 (`\label{SectionAMVV}`), including `LemmaAverageTwoVertices`
(`\label{eqAverageVV}`), `LemmaMomentLVV` (`\label{eqMomentLVV}`), and `LemmaMomentMVV`
(`\label{eqMomentMVV}`), of `arXiv:2410.14473v1`. Note that the source statements assume $p$ is
an odd prime, whereas the exact moment formulas proved here hold for every prime $p$ (including
$p = 2$) and every integer $N \ge 1$.
-/

public section

namespace Papers.arxiv_2410_14473

open scoped BigOperators

/-! ### Definitions and basic properties -/

/-- The average squared normalized distance $A_{p, N}(\mathcal{V}, \mathcal{V})$ between pairs
of vertices in $\mathcal{V}(p, N)$. -/
noncomputable def avgSqDistVertices {p : ℕ} (hp : p.Prime) (N : ℕ) : ℝ :=
  (((cyclotomicVertices p N).card : ℝ) ^ 2)⁻¹ *
    ∑ α ∈ cyclotomicVertices p N, ∑ β ∈ cyclotomicVertices p N, (normalizedDist hp N α β) ^ 2

/-- Definitional unfolding of `avgSqDistVertices`. -/
theorem avgSqDistVertices_def {p : ℕ} (hp : p.Prime) (N : ℕ) :
    avgSqDistVertices hp N =
      (((cyclotomicVertices p N).card : ℝ) ^ 2)⁻¹ *
        ∑ α ∈ cyclotomicVertices p N, ∑ β ∈ cyclotomicVertices p N,
          (normalizedDist hp N α β) ^ 2 := by rfl

/-- The fourth moment $L_{p, N}(\mathcal{V}, \mathcal{V})$ of normalized distances between pairs
of vertices in $\mathcal{V}(p, N)$. -/
noncomputable def fourthMomentVertices {p : ℕ} (hp : p.Prime) (N : ℕ) : ℝ :=
  (((cyclotomicVertices p N).card : ℝ) ^ 2)⁻¹ *
    ∑ α ∈ cyclotomicVertices p N, ∑ β ∈ cyclotomicVertices p N, (normalizedDist hp N α β) ^ 4

/-- Definitional unfolding of `fourthMomentVertices`. -/
theorem fourthMomentVertices_def {p : ℕ} (hp : p.Prime) (N : ℕ) :
    fourthMomentVertices hp N =
      (((cyclotomicVertices p N).card : ℝ) ^ 2)⁻¹ *
        ∑ α ∈ cyclotomicVertices p N, ∑ β ∈ cyclotomicVertices p N,
          (normalizedDist hp N α β) ^ 4 := by rfl

/-- The second moment about the mean $M_{p, N}(\mathcal{V}, \mathcal{V})$ of squared normalized
distances between pairs of vertices in $\mathcal{V}(p, N)$. -/
noncomputable def secondMomentVertices {p : ℕ} (hp : p.Prime) (N : ℕ) : ℝ :=
  (((cyclotomicVertices p N).card : ℝ) ^ 2)⁻¹ *
    ∑ α ∈ cyclotomicVertices p N, ∑ β ∈ cyclotomicVertices p N,
      ((normalizedDist hp N α β) ^ 2 - avgSqDistVertices hp N) ^ 2

/-- Definitional unfolding of `secondMomentVertices`. -/
theorem secondMomentVertices_def {p : ℕ} (hp : p.Prime) (N : ℕ) :
    secondMomentVertices hp N =
      (((cyclotomicVertices p N).card : ℝ) ^ 2)⁻¹ *
        ∑ α ∈ cyclotomicVertices p N, ∑ β ∈ cyclotomicVertices p N,
          ((normalizedDist hp N α β) ^ 2 - avgSqDistVertices hp N) ^ 2 := by rfl

/-- The second moment about the mean `secondMomentVertices hp N` is nonnegative. -/
theorem secondMomentVertices_nonneg {p : ℕ} (hp : p.Prime) (N : ℕ) :
    0 ≤ secondMomentVertices hp N := by
  rw [secondMomentVertices_def]
  exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Variance decomposition for vertex-to-vertex squared distances:
$M_{p, N}(\mathcal{V}, \mathcal{V}) = L_{p, N}(\mathcal{V}, \mathcal{V}) -
A_{p, N}(\mathcal{V}, \mathcal{V})^2$. -/
theorem secondMomentVertices_eq_fourth_sub_sq {p : ℕ} (hp : p.Prime) (N : ℕ) :
    secondMomentVertices hp N = fourthMomentVertices hp N - (avgSqDistVertices hp N) ^ 2 := by
  let V := cyclotomicVertices p N
  let A := avgSqDistVertices hp N
  have hne : ((V.card : ℝ) ^ 2) ≠ 0 := by
    have hpos : 0 < V.card := (cyclotomicVertices_nonempty p N).card_pos
    positivity
  have hsum : ∑ α ∈ V, ∑ β ∈ V, ((normalizedDist hp N α β) ^ 2 - A) ^ 2 =
      (∑ α ∈ V, ∑ β ∈ V, (normalizedDist hp N α β) ^ 4) -
        2 * A * (∑ α ∈ V, ∑ β ∈ V, (normalizedDist hp N α β) ^ 2) +
        (V.card : ℝ) ^ 2 * A ^ 2 := by
    have hexp : ∀ α β : cyclotomicSubfield p,
        ((normalizedDist hp N α β) ^ 2 - A) ^ 2 =
          (normalizedDist hp N α β) ^ 4 - 2 * A * (normalizedDist hp N α β) ^ 2 + A ^ 2 :=
      fun α β ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring
  rw [secondMomentVertices_def, fourthMomentVertices_def]
  change ((V.card : ℝ) ^ 2)⁻¹ *
      (∑ α ∈ V, ∑ β ∈ V, ((normalizedDist hp N α β) ^ 2 - A) ^ 2) =
    ((V.card : ℝ) ^ 2)⁻¹ * (∑ α ∈ V, ∑ β ∈ V, (normalizedDist hp N α β) ^ 4) - A ^ 2
  rw [hsum, mul_add, mul_sub, mul_left_comm (((V.card : ℝ) ^ 2)⁻¹) (2 * A),
    show ((V.card : ℝ) ^ 2)⁻¹ * ∑ α ∈ V, ∑ β ∈ V, (normalizedDist hp N α β) ^ 2 = A from
      (avgSqDistVertices_def hp N).symm,
    inv_mul_cancel_left₀ hne]
  ring

/-! ### Vertex coordinate sums and symmetry involutions -/

private def vertexPairSet (p N : ℕ) :
    Finset ((Fin (p - 1) → ℤ) × (Fin (p - 1) → ℤ)) :=
  vertexCoords p N ×ˢ vertexCoords p N

private def coordDiff {p : ℕ}
    (ab : (Fin (p - 1) → ℤ) × (Fin (p - 1) → ℤ)) (j : Fin (p - 1)) : ℝ :=
  (ab.2 j : ℝ) - (ab.1 j : ℝ)

private def coordProd {p : ℕ}
    (ab : (Fin (p - 1) → ℤ) × (Fin (p - 1) → ℤ)) (j : Fin (p - 1)) : ℝ :=
  (ab.1 j : ℝ) * (ab.2 j : ℝ)

private def flipCoord {p : ℕ} (j : Fin (p - 1)) (a : Fin (p - 1) → ℤ) : Fin (p - 1) → ℤ :=
  Function.update a j (-a j)

private def flipBoth {p : ℕ} (j : Fin (p - 1))
    (ab : (Fin (p - 1) → ℤ) × (Fin (p - 1) → ℤ)) :
    (Fin (p - 1) → ℤ) × (Fin (p - 1) → ℤ) :=
  (flipCoord j ab.1, flipCoord j ab.2)

private def flipLeft {p : ℕ} (j : Fin (p - 1))
    (ab : (Fin (p - 1) → ℤ) × (Fin (p - 1) → ℤ)) :
    (Fin (p - 1) → ℤ) × (Fin (p - 1) → ℤ) :=
  (flipCoord j ab.1, ab.2)

private lemma mem_vertexCoords_iff {p N : ℕ} {a : Fin (p - 1) → ℤ} :
    a ∈ vertexCoords p N ↔ ∀ j, a j = -(N : ℤ) ∨ a j = (N : ℤ) := by
  rw [vertexCoords_def, Fintype.mem_piFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton]

private lemma sq_coord_eq_of_mem_vertexCoords {p N : ℕ} {a : Fin (p - 1) → ℤ}
    (ha : a ∈ vertexCoords p N) (j : Fin (p - 1)) :
    (a j : ℝ) ^ 2 = (N : ℝ) ^ 2 := by
  rcases mem_vertexCoords_iff.mp ha j with h | h <;> rw [h] <;> push_cast <;> ring

private lemma flipCoord_mem_vertexCoords {p N : ℕ} (j : Fin (p - 1)) {a : Fin (p - 1) → ℤ}
    (ha : a ∈ vertexCoords p N) : flipCoord j a ∈ vertexCoords p N := by
  rw [mem_vertexCoords_iff]
  intro i
  by_cases hij : i = j
  · subst hij
    simp only [flipCoord, Function.update_self]
    rcases mem_vertexCoords_iff.mp ha i with h | h <;> rw [h] <;> simp
  · simp only [flipCoord, Function.update_of_ne hij]
    exact mem_vertexCoords_iff.mp ha i

private lemma flipCoord_invol {p : ℕ} (j : Fin (p - 1)) (a : Fin (p - 1) → ℤ) :
    flipCoord j (flipCoord j a) = a := by
  ext i
  by_cases hij : i = j
  · subst hij; simp [flipCoord]
  · simp [flipCoord, hij]

private lemma flipBoth_mem {p N : ℕ} (j : Fin (p - 1))
    {ab : (Fin (p - 1) → ℤ) × (Fin (p - 1) → ℤ)} (hab : ab ∈ vertexPairSet p N) :
    flipBoth j ab ∈ vertexPairSet p N :=
  Finset.mem_product.mpr
    ⟨flipCoord_mem_vertexCoords j (Finset.mem_product.mp hab).1,
      flipCoord_mem_vertexCoords j (Finset.mem_product.mp hab).2⟩

private lemma flipBoth_invol {p : ℕ} (j : Fin (p - 1))
    (ab : (Fin (p - 1) → ℤ) × (Fin (p - 1) → ℤ)) :
    flipBoth j (flipBoth j ab) = ab :=
  Prod.ext (flipCoord_invol j ab.1) (flipCoord_invol j ab.2)

private lemma flipLeft_mem {p N : ℕ} (j : Fin (p - 1))
    {ab : (Fin (p - 1) → ℤ) × (Fin (p - 1) → ℤ)} (hab : ab ∈ vertexPairSet p N) :
    flipLeft j ab ∈ vertexPairSet p N :=
  Finset.mem_product.mpr
    ⟨flipCoord_mem_vertexCoords j (Finset.mem_product.mp hab).1,
      (Finset.mem_product.mp hab).2⟩

private lemma flipLeft_invol {p : ℕ} (j : Fin (p - 1))
    (ab : (Fin (p - 1) → ℤ) × (Fin (p - 1) → ℤ)) :
    flipLeft j (flipLeft j ab) = ab :=
  Prod.ext (flipCoord_invol j ab.1) rfl

private lemma coordDiff_flipBoth_self {p : ℕ} (j : Fin (p - 1))
    (ab : (Fin (p - 1) → ℤ) × (Fin (p - 1) → ℤ)) :
    coordDiff (flipBoth j ab) j = -coordDiff ab j := by
  simp only [coordDiff, flipBoth, flipCoord, Function.update_self]
  push_cast
  ring

private lemma coordDiff_flipBoth_of_ne {p : ℕ} {j i : Fin (p - 1)} (hij : i ≠ j)
    (ab : (Fin (p - 1) → ℤ) × (Fin (p - 1) → ℤ)) :
    coordDiff (flipBoth j ab) i = coordDiff ab i := by
  simp only [coordDiff, flipBoth, flipCoord, Function.update_of_ne hij]

private lemma coordProd_flipLeft_self {p : ℕ} (j : Fin (p - 1))
    (ab : (Fin (p - 1) → ℤ) × (Fin (p - 1) → ℤ)) :
    coordProd (flipLeft j ab) j = -coordProd ab j := by
  simp only [coordProd, flipLeft, flipCoord, Function.update_self]
  push_cast
  ring

private lemma coordProd_flipLeft_of_ne {p : ℕ} {j i : Fin (p - 1)} (hij : i ≠ j)
    (ab : (Fin (p - 1) → ℤ) × (Fin (p - 1) → ℤ)) :
    coordProd (flipLeft j ab) i = coordProd ab i := by
  simp only [coordProd, flipLeft, flipCoord, Function.update_of_ne hij]

private lemma sum_eq_zero_of_invol_neg {α : Type*} {s : Finset α}
    (g : α → α) (f : α → ℝ)
    (hg_mem : ∀ x ∈ s, g x ∈ s)
    (hg_invol : ∀ x ∈ s, g (g x) = x)
    (hf_neg : ∀ x ∈ s, f (g x) = -f x) :
    ∑ x ∈ s, f x = 0 :=
  Finset.sum_involution (fun x _ ↦ g x)
    (fun x hx ↦ by rw [hf_neg x hx, add_neg_cancel])
    (fun x hx hfx heq ↦ by
      have h1 := hf_neg x hx
      rw [heq] at h1
      exact hfx (by linarith))
    hg_mem
    (fun x hx ↦ hg_invol x hx)

private lemma sum_coordProd_eq_zero (p N : ℕ) (j : Fin (p - 1)) :
    ∑ ab ∈ vertexPairSet p N, coordProd ab j = 0 :=
  sum_eq_zero_of_invol_neg (flipLeft j) (fun ab ↦ coordProd ab j)
    (fun _ h ↦ flipLeft_mem j h) (fun ab _ ↦ flipLeft_invol j ab)
    (fun ab _ ↦ coordProd_flipLeft_self j ab)

private lemma sum_coordProd_mul_eq_zero {p N : ℕ} {j k : Fin (p - 1)} (hjk : j ≠ k) :
    ∑ ab ∈ vertexPairSet p N, coordProd ab j * coordProd ab k = 0 :=
  sum_eq_zero_of_invol_neg (flipLeft j) (fun ab ↦ coordProd ab j * coordProd ab k)
    (fun _ h ↦ flipLeft_mem j h) (fun ab _ ↦ flipLeft_invol j ab)
    (fun ab _ ↦ by rw [coordProd_flipLeft_self j ab, coordProd_flipLeft_of_ne hjk.symm ab]; ring)

private lemma sum_coordDiff_mul_eq_zero {p N : ℕ} {j k : Fin (p - 1)} (hjk : j ≠ k) :
    ∑ ab ∈ vertexPairSet p N, coordDiff ab j * coordDiff ab k = 0 :=
  sum_eq_zero_of_invol_neg (flipBoth j) (fun ab ↦ coordDiff ab j * coordDiff ab k)
    (fun _ h ↦ flipBoth_mem j h) (fun ab _ ↦ flipBoth_invol j ab)
    (fun ab _ ↦ by rw [coordDiff_flipBoth_self j ab, coordDiff_flipBoth_of_ne hjk.symm ab]; ring)

private lemma sum_coordDiff_quad_eq_zero_of_fst_ne {p N : ℕ} {j k m n : Fin (p - 1)}
    (hk : j ≠ k) (hm : j ≠ m) (hn : j ≠ n) :
    ∑ ab ∈ vertexPairSet p N, coordDiff ab j * coordDiff ab k * coordDiff ab m * coordDiff ab n =
      0 :=
  sum_eq_zero_of_invol_neg (flipBoth j)
    (fun ab ↦ coordDiff ab j * coordDiff ab k * coordDiff ab m * coordDiff ab n)
    (fun _ h ↦ flipBoth_mem j h) (fun ab _ ↦ flipBoth_invol j ab)
    (fun ab _ ↦ by
      rw [coordDiff_flipBoth_self j ab, coordDiff_flipBoth_of_ne hk.symm ab,
        coordDiff_flipBoth_of_ne hm.symm ab, coordDiff_flipBoth_of_ne hn.symm ab]
      ring)

private lemma sum_coordDiff_quad_eq_zero {p N : ℕ} {j k m n : Fin (p - 1)}
    (h1 : ¬(j = k ∧ m = n)) (h2 : ¬(j = m ∧ k = n)) (h3 : ¬(j = n ∧ k = m)) :
    ∑ ab ∈ vertexPairSet p N, coordDiff ab j * coordDiff ab k * coordDiff ab m * coordDiff ab n =
      0 := by
  by_cases hjk : j = k
  · have hmn : m ≠ n := fun h ↦ h1 ⟨hjk, h⟩
    by_cases hmj : m = j
    · have hnj : n ≠ j := fun h ↦ hmn (hmj.trans h.symm)
      have hnk : n ≠ k := fun h ↦ hnj (h.trans hjk.symm)
      rw [Finset.sum_congr rfl fun ab _ ↦ show
        coordDiff ab j * coordDiff ab k * coordDiff ab m * coordDiff ab n =
          coordDiff ab n * coordDiff ab j * coordDiff ab k * coordDiff ab m by ring]
      exact sum_coordDiff_quad_eq_zero_of_fst_ne hnj hnk hmn.symm
    · have hmk : m ≠ k := fun h ↦ hmj (h.trans hjk.symm)
      rw [Finset.sum_congr rfl fun ab _ ↦ show
        coordDiff ab j * coordDiff ab k * coordDiff ab m * coordDiff ab n =
          coordDiff ab m * coordDiff ab j * coordDiff ab k * coordDiff ab n by ring]
      exact sum_coordDiff_quad_eq_zero_of_fst_ne hmj hmk hmn
  · by_cases hjm : j = m
    · have hkn : k ≠ n := fun h ↦ h2 ⟨hjm, h⟩
      have hkm : k ≠ m := fun h ↦ hjk (hjm.trans h.symm)
      rw [Finset.sum_congr rfl fun ab _ ↦ show
        coordDiff ab j * coordDiff ab k * coordDiff ab m * coordDiff ab n =
          coordDiff ab k * coordDiff ab j * coordDiff ab m * coordDiff ab n by ring]
      exact sum_coordDiff_quad_eq_zero_of_fst_ne (Ne.symm hjk) hkm hkn
    · by_cases hjn : j = n
      · have hkm : k ≠ m := fun h ↦ h3 ⟨hjn, h⟩
        have hkn : k ≠ n := fun h ↦ hjk (hjn.trans h.symm)
        rw [Finset.sum_congr rfl fun ab _ ↦ show
          coordDiff ab j * coordDiff ab k * coordDiff ab m * coordDiff ab n =
            coordDiff ab k * coordDiff ab j * coordDiff ab m * coordDiff ab n by ring]
        exact sum_coordDiff_quad_eq_zero_of_fst_ne (Ne.symm hjk) hkm hkn
      · exact sum_coordDiff_quad_eq_zero_of_fst_ne hjk hjm hjn

private lemma coordDiff_sq_eq {p N : ℕ} {ab : (Fin (p - 1) → ℤ) × (Fin (p - 1) → ℤ)}
    (hab : ab ∈ vertexPairSet p N) (j : Fin (p - 1)) :
    (coordDiff ab j) ^ 2 = 2 * (N : ℝ) ^ 2 - 2 * coordProd ab j := by
  have h1 := sq_coord_eq_of_mem_vertexCoords (Finset.mem_product.mp hab).1 j
  have h2 := sq_coord_eq_of_mem_vertexCoords (Finset.mem_product.mp hab).2 j
  simp only [coordDiff, coordProd]
  linear_combination h1 + h2

private lemma sum_coordDiff_sq (p N : ℕ) (j : Fin (p - 1)) :
    ∑ ab ∈ vertexPairSet p N, (coordDiff ab j) ^ 2 =
      ((vertexPairSet p N).card : ℝ) * (2 * (N : ℝ) ^ 2) := by
  calc ∑ ab ∈ vertexPairSet p N, (coordDiff ab j) ^ 2
      = ∑ ab ∈ vertexPairSet p N, (2 * (N : ℝ) ^ 2 - 2 * coordProd ab j) :=
          Finset.sum_congr rfl fun _ hab ↦ coordDiff_sq_eq hab j
    _ = ((vertexPairSet p N).card : ℝ) * (2 * (N : ℝ) ^ 2) -
          2 * ∑ ab ∈ vertexPairSet p N, coordProd ab j := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ = ((vertexPairSet p N).card : ℝ) * (2 * (N : ℝ) ^ 2) := by
          rw [sum_coordProd_eq_zero, mul_zero, sub_zero]

private lemma sum_coordDiff_pow_four (p N : ℕ) (j : Fin (p - 1)) :
    ∑ ab ∈ vertexPairSet p N, (coordDiff ab j) ^ 4 =
      ((vertexPairSet p N).card : ℝ) * (8 * (N : ℝ) ^ 4) := by
  have hexp : ∀ ab ∈ vertexPairSet p N,
      (coordDiff ab j) ^ 4 = 8 * (N : ℝ) ^ 4 - 8 * (N : ℝ) ^ 2 * coordProd ab j := fun ab hab ↦ by
    have hsq := coordDiff_sq_eq hab j
    have h1 := sq_coord_eq_of_mem_vertexCoords (Finset.mem_product.mp hab).1 j
    have h2 := sq_coord_eq_of_mem_vertexCoords (Finset.mem_product.mp hab).2 j
    have hp2 : (coordProd ab j) ^ 2 = (N : ℝ) ^ 4 := by
      simp only [coordProd, mul_pow, h1, h2]; ring
    calc (coordDiff ab j) ^ 4
        = ((coordDiff ab j) ^ 2) ^ 2 := by ring
      _ = (2 * (N : ℝ) ^ 2 - 2 * coordProd ab j) ^ 2 := by rw [hsq]
      _ = 4 * (N : ℝ) ^ 4 - 8 * (N : ℝ) ^ 2 * coordProd ab j + 4 * (coordProd ab j) ^ 2 := by
          ring
      _ = 8 * (N : ℝ) ^ 4 - 8 * (N : ℝ) ^ 2 * coordProd ab j := by rw [hp2]; ring
  calc ∑ ab ∈ vertexPairSet p N, (coordDiff ab j) ^ 4
      = ∑ ab ∈ vertexPairSet p N, (8 * (N : ℝ) ^ 4 - 8 * (N : ℝ) ^ 2 * coordProd ab j) :=
          Finset.sum_congr rfl hexp
    _ = ((vertexPairSet p N).card : ℝ) * (8 * (N : ℝ) ^ 4) -
          8 * (N : ℝ) ^ 2 * ∑ ab ∈ vertexPairSet p N, coordProd ab j := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ = ((vertexPairSet p N).card : ℝ) * (8 * (N : ℝ) ^ 4) := by
          rw [sum_coordProd_eq_zero, mul_zero, sub_zero]

private lemma sum_coordDiff_sq_mul_sq {p N : ℕ} {j k : Fin (p - 1)} (hjk : j ≠ k) :
    ∑ ab ∈ vertexPairSet p N, (coordDiff ab j) ^ 2 * (coordDiff ab k) ^ 2 =
      ((vertexPairSet p N).card : ℝ) * (4 * (N : ℝ) ^ 4) := by
  have hexp : ∀ ab ∈ vertexPairSet p N,
      (coordDiff ab j) ^ 2 * (coordDiff ab k) ^ 2 =
        4 * (N : ℝ) ^ 4 - 4 * (N : ℝ) ^ 2 * coordProd ab j -
          4 * (N : ℝ) ^ 2 * coordProd ab k + 4 * (coordProd ab j * coordProd ab k) :=
    fun ab hab ↦ by
      rw [coordDiff_sq_eq hab j, coordDiff_sq_eq hab k]; ring
  calc ∑ ab ∈ vertexPairSet p N, (coordDiff ab j) ^ 2 * (coordDiff ab k) ^ 2
      = ∑ ab ∈ vertexPairSet p N,
          (4 * (N : ℝ) ^ 4 - 4 * (N : ℝ) ^ 2 * coordProd ab j -
            4 * (N : ℝ) ^ 2 * coordProd ab k + 4 * (coordProd ab j * coordProd ab k)) :=
          Finset.sum_congr rfl hexp
    _ = ((vertexPairSet p N).card : ℝ) * (4 * (N : ℝ) ^ 4) -
          4 * (N : ℝ) ^ 2 * (∑ ab ∈ vertexPairSet p N, coordProd ab j) -
          4 * (N : ℝ) ^ 2 * (∑ ab ∈ vertexPairSet p N, coordProd ab k) +
          4 * (∑ ab ∈ vertexPairSet p N, coordProd ab j * coordProd ab k) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum]
    _ = ((vertexPairSet p N).card : ℝ) * (4 * (N : ℝ) ^ 4) := by
          rw [sum_coordProd_eq_zero, sum_coordProd_eq_zero, sum_coordProd_mul_eq_zero hjk]
          ring

private lemma card_fin_sub_one {p : ℕ} (hp : p.Prime) :
    ((Finset.univ : Finset (Fin (p - 1))).card : ℝ) = (p : ℝ) - 1 := by
  rw [Finset.card_univ, Fintype.card_fin, Nat.cast_sub hp.pos, Nat.cast_one]

private lemma sum_sq_eq_double_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, f i * f j := by
  rw [sq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum s f (f i)

private lemma sum_euclidSq {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ ab ∈ vertexPairSet p N, (∑ j : Fin (p - 1), coordDiff ab j ^ 2) =
      ((vertexPairSet p N).card : ℝ) * (2 * ((p : ℝ) - 1) * (N : ℝ) ^ 2) := by
  rw [Finset.sum_comm]
  simp_rw [sum_coordDiff_sq, Finset.sum_const, nsmul_eq_mul, card_fin_sub_one hp]
  ring

private lemma sum_traceNeg_sq {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ ab ∈ vertexPairSet p N, (∑ j : Fin (p - 1), coordDiff ab j) ^ 2 =
      ((vertexPairSet p N).card : ℝ) * (2 * ((p : ℝ) - 1) * (N : ℝ) ^ 2) := by
  simp_rw [sum_sq_eq_double_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin (p - 1),
      ∑ ab ∈ vertexPairSet p N, ∑ k : Fin (p - 1), coordDiff ab j * coordDiff ab k =
        ((vertexPairSet p N).card : ℝ) * (2 * (N : ℝ) ^ 2) := fun j ↦ by
    rw [Finset.sum_comm]
    have hterm : ∀ k : Fin (p - 1),
        ∑ ab ∈ vertexPairSet p N, coordDiff ab j * coordDiff ab k =
          if j = k then ((vertexPairSet p N).card : ℝ) * (2 * (N : ℝ) ^ 2) else 0 := fun k ↦ by
      split_ifs with hjk
      · subst hjk
        simp_rw [← sq]
        exact sum_coordDiff_sq p N j
      · exact sum_coordDiff_mul_eq_zero hjk
    simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [hinner, Finset.sum_const, nsmul_eq_mul, card_fin_sub_one hp]
  ring

private lemma sum_euclidSq_sq {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ ab ∈ vertexPairSet p N, (∑ j : Fin (p - 1), coordDiff ab j ^ 2) ^ 2 =
      ((vertexPairSet p N).card : ℝ) * (4 * (N : ℝ) ^ 4 * ((p : ℝ) - 1) * (p : ℝ)) := by
  simp_rw [sum_sq_eq_double_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin (p - 1),
      ∑ ab ∈ vertexPairSet p N, ∑ k : Fin (p - 1), coordDiff ab j ^ 2 * coordDiff ab k ^ 2 =
        ((vertexPairSet p N).card : ℝ) * (4 * (N : ℝ) ^ 4) * (p : ℝ) := fun j ↦ by
    rw [Finset.sum_comm]
    have hterm : ∀ k : Fin (p - 1),
        ∑ ab ∈ vertexPairSet p N, coordDiff ab j ^ 2 * coordDiff ab k ^ 2 =
          ((vertexPairSet p N).card : ℝ) * (4 * (N : ℝ) ^ 4) +
            if j = k then ((vertexPairSet p N).card : ℝ) * (4 * (N : ℝ) ^ 4) else 0 := fun k ↦ by
      split_ifs with hjk
      · subst hjk
        have h4 : ∀ ab, coordDiff ab j ^ 2 * coordDiff ab j ^ 2 = coordDiff ab j ^ 4 :=
          fun ab ↦ by ring
        simp_rw [h4]
        rw [sum_coordDiff_pow_four]
        ring
      · rw [sum_coordDiff_sq_mul_sq hjk, add_zero]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, nsmul_eq_mul, card_fin_sub_one hp]
    ring
  simp_rw [hinner, Finset.sum_const, nsmul_eq_mul, card_fin_sub_one hp]
  ring

private lemma sum_euclidSq_mul_traceNeg_sq {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ ab ∈ vertexPairSet p N,
        (∑ j : Fin (p - 1), coordDiff ab j ^ 2) * (∑ m : Fin (p - 1), coordDiff ab m) ^ 2 =
      ((vertexPairSet p N).card : ℝ) * (4 * (N : ℝ) ^ 4 * ((p : ℝ) - 1) * (p : ℝ)) := by
  have hexp : ∀ ab,
      (∑ j : Fin (p - 1), coordDiff ab j ^ 2) * (∑ m : Fin (p - 1), coordDiff ab m) ^ 2 =
        ∑ j : Fin (p - 1), ∑ m : Fin (p - 1), ∑ n : Fin (p - 1),
          coordDiff ab j * coordDiff ab j * coordDiff ab m * coordDiff ab n := fun ab ↦ by
    rw [sum_sq_eq_double_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hreduce : ∑ ab ∈ vertexPairSet p N,
      ∑ j : Fin (p - 1), ∑ m : Fin (p - 1), ∑ n : Fin (p - 1),
        coordDiff ab j * coordDiff ab j * coordDiff ab m * coordDiff ab n =
      ∑ ab ∈ vertexPairSet p N, (∑ j : Fin (p - 1), coordDiff ab j ^ 2) ^ 2 := by
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin (p - 1),
        ∑ ab ∈ vertexPairSet p N, ∑ m : Fin (p - 1), ∑ n : Fin (p - 1),
          coordDiff ab j * coordDiff ab j * coordDiff ab m * coordDiff ab n =
          ∑ ab ∈ vertexPairSet p N, ∑ m : Fin (p - 1), coordDiff ab j ^ 2 * coordDiff ab m ^ 2 :=
      fun j ↦ by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := vertexPairSet p N)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hterm : ∀ n : Fin (p - 1),
            ∑ ab ∈ vertexPairSet p N,
              coordDiff ab j * coordDiff ab j * coordDiff ab m * coordDiff ab n =
              if m = n then ∑ ab ∈ vertexPairSet p N, coordDiff ab j ^ 2 * coordDiff ab m ^ 2
              else 0 := fun n ↦ by
          split_ifs with hmn
          · subst hmn
            exact Finset.sum_congr rfl fun ab _ ↦ by ring
          · exact sum_coordDiff_quad_eq_zero (fun h ↦ hmn h.2)
              (fun h ↦ hmn (h.1.symm.trans h.2)) (fun h ↦ hmn (h.2.symm.trans h.1))
        simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [hinner]
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [sum_sq_eq_double_sum]
  simp_rw [hexp]
  rw [hreduce, sum_euclidSq_sq hp N]

private lemma sum_traceNeg_pow_four {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ ab ∈ vertexPairSet p N, (∑ j : Fin (p - 1), coordDiff ab j) ^ 4 =
      ((vertexPairSet p N).card : ℝ) * (4 * (N : ℝ) ^ 4 * ((p : ℝ) - 1) * (3 * (p : ℝ) - 4)) := by
  let C := ((vertexPairSet p N).card : ℝ) * (4 * (N : ℝ) ^ 4)
  have hexp : ∀ ab, (∑ j : Fin (p - 1), coordDiff ab j) ^ 4 =
      ∑ j : Fin (p - 1), ∑ k : Fin (p - 1), ∑ m : Fin (p - 1), ∑ n : Fin (p - 1),
        coordDiff ab j * coordDiff ab k * coordDiff ab m * coordDiff ab n := fun ab ↦ by
    have h4 : (∑ j : Fin (p - 1), coordDiff ab j) ^ 4 =
        (∑ j : Fin (p - 1), ∑ k : Fin (p - 1), coordDiff ab j * coordDiff ab k) *
          (∑ m : Fin (p - 1), ∑ n : Fin (p - 1), coordDiff ab m * coordDiff ab n) := by
      rw [← sum_sq_eq_double_sum]; ring
    rw [h4, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hterm : ∀ j k m n : Fin (p - 1),
      ∑ ab ∈ vertexPairSet p N,
        coordDiff ab j * coordDiff ab k * coordDiff ab m * coordDiff ab n =
        (if j = k then if m = n then (if j = m then 2 * C else C) else 0 else 0) +
        (if j ≠ k then if j = m then if k = n then C else 0 else 0 else 0) +
        (if j ≠ k then if j = n then if k = m then C else 0 else 0 else 0) := by
    intro j k m n
    by_cases h1 : j = k ∧ m = n
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
      split_ifs with hjm
      · subst hjm
        have h4 : ∀ ab, coordDiff ab j * coordDiff ab j * coordDiff ab j * coordDiff ab j =
            coordDiff ab j ^ 4 := fun ab ↦ by ring
        simp_rw [h4]
        rw [sum_coordDiff_pow_four]
        dsimp only [C]; ring
      · have h22 : ∀ ab, coordDiff ab j * coordDiff ab j * coordDiff ab m * coordDiff ab m =
            coordDiff ab j ^ 2 * coordDiff ab m ^ 2 := fun ab ↦ by ring
        simp_rw [h22]
        exact sum_coordDiff_sq_mul_sq hjm
    · by_cases h2 : j = m ∧ k = n
      · rcases h2 with ⟨rfl, rfl⟩
        have hjk : j ≠ k := fun h ↦ h1 ⟨h, h⟩
        simp only [hjk, ↓reduceIte, ne_eq, not_false_eq_true, add_zero, zero_add]
        have h22 : ∀ ab, coordDiff ab j * coordDiff ab k * coordDiff ab j * coordDiff ab k =
            coordDiff ab j ^ 2 * coordDiff ab k ^ 2 := fun ab ↦ by ring
        simp_rw [h22]
        exact sum_coordDiff_sq_mul_sq hjk
      · by_cases h3 : j = n ∧ k = m
        · rcases h3 with ⟨rfl, rfl⟩
          have hjk : j ≠ k := fun h ↦ h1 ⟨h, h.symm⟩
          simp only [hjk, ↓reduceIte, ne_eq, not_false_eq_true, zero_add]
          have h22 : ∀ ab, coordDiff ab j * coordDiff ab k * coordDiff ab k * coordDiff ab j =
              coordDiff ab j ^ 2 * coordDiff ab k ^ 2 := fun ab ↦ by ring
          simp_rw [h22]
          exact sum_coordDiff_sq_mul_sq hjk
        · rw [sum_coordDiff_quad_eq_zero h1 h2 h3]
          split_ifs with ha hb hc hd <;> simp_all
  simp_rw [hexp]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := vertexPairSet p N)]
  have hstep : ∀ j k m : Fin (p - 1),
      ∑ n : Fin (p - 1), ∑ ab ∈ vertexPairSet p N,
        coordDiff ab j * coordDiff ab k * coordDiff ab m * coordDiff ab n =
      (if j = k then if j = m then 2 * C else C else 0) +
        (if j ≠ k then if j = m then C else 0 else 0) +
        (if j ≠ k then if k = m then C else 0 else 0) := fun j k m ↦ by
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib]
    by_cases hjk : j = k <;> by_cases hjm : j = m <;> by_cases hkm : k = m <;>
      simp [hjk, hjm, hkm]
  simp_rw [hstep]
  have hstep2 : ∀ j k : Fin (p - 1),
      ∑ m : Fin (p - 1),
        ((if j = k then if j = m then 2 * C else C else 0) +
          (if j ≠ k then if j = m then C else 0 else 0) +
          (if j ≠ k then if k = m then C else 0 else 0)) =
      (if j = k then ((p : ℝ) - 1) * C + C else 0) +
        (if j ≠ k then 2 * C else 0) := fun j k ↦ by
    simp only [Finset.sum_add_distrib]
    by_cases hjk : j = k
    · subst hjk
      have hsplit : ∀ m : Fin (p - 1),
          (if j = m then 2 * C else C) = C + (if j = m then C else 0) := fun m ↦ by
        split_ifs <;> ring
      simp only [↓reduceIte, ne_eq, not_true_eq_false, Finset.sum_const_zero, add_zero]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        card_fin_sub_one hp, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    · simp only [hjk, ↓reduceIte, Finset.sum_const_zero, zero_add, ne_eq, not_false_eq_true,
        Finset.sum_ite_eq, Finset.mem_univ]
      ring
  simp_rw [hstep2]
  have hstep3 : ∀ j : Fin (p - 1),
      ∑ k : Fin (p - 1),
        ((if j = k then ((p : ℝ) - 1) * C + C else 0) +
          (if j ≠ k then 2 * C else 0)) =
      ((p : ℝ) - 1) * C + C + (((p : ℝ) - 1) * (2 * C) - 2 * C) := fun j ↦ by
    have hsplit : ∀ k : Fin (p - 1),
        (if j ≠ k then 2 * C else 0) = 2 * C - (if j = k then 2 * C else 0) := fun k ↦ by
      by_cases h : j = k <;> simp [h]
    simp_rw [Finset.sum_add_distrib, hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_const, nsmul_eq_mul, card_fin_sub_one hp]
  simp_rw [hstep3, Finset.sum_const, nsmul_eq_mul, card_fin_sub_one hp]
  dsimp only [C]
  ring

private lemma normalizedDist_sq_fromIntCoords {p : ℕ} (hp : p.Prime) (N : ℕ)
    (a b : Fin (p - 1) → ℤ) :
    (normalizedDist hp N (fromIntCoords p a) (fromIntCoords p b)) ^ 2 =
      ((p : ℝ) ^ 2 * (∑ j : Fin (p - 1), coordDiff (a, b) j ^ 2) -
        ((p : ℝ) + 1) * (∑ j : Fin (p - 1), coordDiff (a, b) j) ^ 2) /
      (4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
  have hcoord : ∀ j : Fin (p - 1),
      (coords hp (fromIntCoords p b - fromIntCoords p a) j : ℝ) = coordDiff (a, b) j := fun j ↦ by
    rw [coords_sub hp, Pi.sub_apply, coords_fromIntCoords hp, coords_fromIntCoords hp]
    push_cast
    rfl
  have hE : (euclideanNorm hp (fromIntCoords p b - fromIntCoords p a)) ^ 2 =
      ∑ j : Fin (p - 1), coordDiff (a, b) j ^ 2 := by
    rw [euclideanNorm_sq]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoord j]
  have hT : (Algebra.trace ℚ (cyclotomicSubfield p)
      (fromIntCoords p b - fromIntCoords p a) : ℝ) ^ 2 =
      (∑ j : Fin (p - 1), coordDiff (a, b) j) ^ 2 := by
    rw [trace_eq_neg_sum_coords hp]
    push_cast
    rw [neg_sq]
    exact congrArg (· ^ 2) (Finset.sum_congr rfl fun j _ ↦ hcoord j)
  rw [normalizedDist_sq_eq_coords hp N, hE, hT]

private lemma sum_vertices_eq_sum_vertexPairSet {p : ℕ} (hp : p.Prime) (N : ℕ)
    (f : cyclotomicSubfield p → cyclotomicSubfield p → ℝ) :
    ∑ α ∈ cyclotomicVertices p N, ∑ β ∈ cyclotomicVertices p N, f α β =
      ∑ ab ∈ vertexPairSet p N, f (fromIntCoords p ab.1) (fromIntCoords p ab.2) := by
  rw [sum_cyclotomicVertices hp N]
  simp_rw [sum_cyclotomicVertices hp N]
  exact (Finset.sum_product' (vertexCoords p N) (vertexCoords p N)
    (fun a b ↦ f (fromIntCoords p a) (fromIntCoords p b))).symm

private lemma card_vertexPairSet_eq {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N) :
    ((vertexPairSet p N).card : ℝ) = ((cyclotomicVertices p N).card : ℝ) ^ 2 := by
  rw [vertexPairSet, Finset.card_product, card_vertexCoords p hN, card_cyclotomicVertices hp hN]
  push_cast
  ring

/-! ### Exact moment formulas -/

/-- Exact formula for the average squared normalized distance between two vertices of
$\mathcal{V}(p, N)$:
$A_{p, N}(\mathcal{V}, \mathcal{V}) = \frac{1}{2}(1 - p^{-1} - p^{-2})$. -/
theorem avgSqDistVertices_eq {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N) :
    avgSqDistVertices hp N = (1 / 2 : ℝ) * (1 - 1 / (p : ℝ) - 1 / (p : ℝ) ^ 2) := by
  rw [avgSqDistVertices_def, sum_vertices_eq_sum_vertexPairSet hp N]
  have hterm : ∀ ab : (Fin (p - 1) → ℤ) × (Fin (p - 1) → ℤ),
      (normalizedDist hp N (fromIntCoords p ab.1) (fromIntCoords p ab.2)) ^ 2 =
        ((p : ℝ) ^ 2 * (∑ j : Fin (p - 1), coordDiff ab j ^ 2) -
          ((p : ℝ) + 1) * (∑ j : Fin (p - 1), coordDiff ab j) ^ 2) /
        (4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)) :=
    fun ab ↦ normalizedDist_sq_fromIntCoords hp N ab.1 ab.2
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_euclidSq hp N, sum_traceNeg_sq hp N, card_vertexPairSet_eq hp hN]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hV_ne : ((cyclotomicVertices p N).card : ℝ) ≠ 0 := by
    rw [card_cyclotomicVertices hp hN]; positivity
  field_simp [hV_ne, hp_pos.ne', hp1_pos.ne', hN_pos.ne']
  ring

/-- Exact formula for the fourth moment of normalized distances between pairs of vertices of
$\mathcal{V}(p, N)$:
$L_{p, N}(\mathcal{V}, \mathcal{V}) = \frac{1}{4(p - 1)}(p - 2 + p^{-1} + 2p^{-2} - 5p^{-3} -
4p^{-4})$. -/
theorem fourthMomentVertices_eq {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N) :
    fourthMomentVertices hp N =
      (1 / (4 * ((p : ℝ) - 1))) *
        ((p : ℝ) - 2 + 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 - 5 / (p : ℝ) ^ 3 - 4 / (p : ℝ) ^ 4) := by
  rw [fourthMomentVertices_def, sum_vertices_eq_sum_vertexPairSet hp N]
  have hterm : ∀ ab : (Fin (p - 1) → ℤ) × (Fin (p - 1) → ℤ),
      (normalizedDist hp N (fromIntCoords p ab.1) (fromIntCoords p ab.2)) ^ 4 =
        ((p : ℝ) ^ 4 * (∑ j : Fin (p - 1), coordDiff ab j ^ 2) ^ 2 -
          2 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) *
            ((∑ j : Fin (p - 1), coordDiff ab j ^ 2) *
              (∑ j : Fin (p - 1), coordDiff ab j) ^ 2) +
          ((p : ℝ) + 1) ^ 2 * (∑ j : Fin (p - 1), coordDiff ab j) ^ 4) /
        (4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)) ^ 2 := fun ab ↦ by
    have h2 := normalizedDist_sq_fromIntCoords hp N ab.1 ab.2
    calc (normalizedDist hp N (fromIntCoords p ab.1) (fromIntCoords p ab.2)) ^ 4
        = ((normalizedDist hp N (fromIntCoords p ab.1) (fromIntCoords p ab.2)) ^ 2) ^ 2 := by
          ring
      _ = _ := by rw [h2, div_pow]; ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [sum_euclidSq_sq hp N, sum_euclidSq_mul_traceNeg_sq hp N, sum_traceNeg_pow_four hp N,
    card_vertexPairSet_eq hp hN]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hV_ne : ((cyclotomicVertices p N).card : ℝ) ≠ 0 := by
    rw [card_cyclotomicVertices hp hN]; positivity
  field_simp [hV_ne, hp_pos.ne', hp1_pos.ne', hN_pos.ne']
  ring

/-- Exact formula for the second moment about the mean of squared normalized distances between
pairs of vertices of $\mathcal{V}(p, N)$:
$M_{p, N}(\mathcal{V}, \mathcal{V}) = \frac{1}{4(p - 1)}(1 - p^{-2} - 4p^{-3} - 3p^{-4})$. -/
theorem secondMomentVertices_eq {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N) :
    secondMomentVertices hp N =
      (1 / (4 * ((p : ℝ) - 1))) *
        (1 - 1 / (p : ℝ) ^ 2 - 4 / (p : ℝ) ^ 3 - 3 / (p : ℝ) ^ 4) := by
  rw [secondMomentVertices_eq_fourth_sub_sq, fourthMomentVertices_eq hp hN,
    avgSqDistVertices_eq hp hN]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  field_simp [hp_pos.ne', hp1_pos.ne']
  ring

end Papers.arxiv_2410_14473
