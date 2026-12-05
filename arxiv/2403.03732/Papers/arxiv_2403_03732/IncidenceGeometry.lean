module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nuno Arala and Sam Chow,
"Expansion properties of polynomials over finite fields", arXiv:2403.03732 (v1),
https://arxiv.org/abs/2403.03732. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.FiniteFieldIncidence.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs

import Mathlib.Algebra.Polynomial.Roots

/-!
# Point–Curve Incidence Geometry over Finite Fields

This module formalizes the incidence-geometric foundations of Nuno Arala and Sam Chow,
*"Expansion properties of polynomials over finite fields"* (`arXiv:2403.03732v1`), specifically
Vinh's point–line incidence bound in planar subset and `AffineLine` forms and its higher-degree
generalization to incidences between points in `F × F` and planar graphs of univariate polynomials
of degree at most `n` when `1 ≤ n < |F|`, together with zero-incidence cardinality product bounds
and a prime-field counterexample showing that the positive-degree hypothesis `1 ≤ n` is sharp.

## Main declarations

- `Papers.«arxiv-2403.03732».planarIncidences`,
  `Papers.«arxiv-2403.03732».planarIncidences_eq_sum_right`: incidence count
  `#{(p, q) ∈ P × Q : p ∈ q}` between planar points and planar subsets.
- `Papers.«arxiv-2403.03732».lineFinset_injective`: injectivity of `lineFinset` over any finite
  field.
- `Papers.«arxiv-2403.03732».abs_pointLineIncidences_sub_le_sqrt`,
  `Papers.«arxiv-2403.03732».abs_planarIncidences_lines_sub_le_vinh`: Vinh's point–line
  discrepancy bound `|I(P, L) - |P| |L| / |F|| ≤ |F| ^ (1 / 2) √(|P| |L|)` for `AffineLine`
  families and planar subset families of lines.
- `Papers.«arxiv-2403.03732».polyGraphFinset`, `Papers.«arxiv-2403.03732».coeffPolyGraphFinset`,
  `Papers.«arxiv-2403.03732».exists_coeffPolyGraphFinset_iff`: planar graphs of univariate
  polynomials and equivalence between coefficient-tuple and bounded-`natDegree`
  parameterizations.
- `Papers.«arxiv-2403.03732».polyGraphFinset_injOn_natDegree_le`,
  `Papers.«arxiv-2403.03732».coeffPolyGraphFinset_injective`: uniqueness of polynomial graphs of
  degree at most `n` when `n < |F|`.
- `Papers.«arxiv-2403.03732».abs_planarIncidences_polyGraph_sub_le`,
  `Papers.«arxiv-2403.03732».abs_planarIncidences_natDegree_le_sub_le`: higher-degree
  point–curve discrepancy bound `|I(P, Q) - |P| |Q| / |F|| ≤ |F| ^ (n / 2) √(|P| |Q|)` for
  `1 ≤ n < |F|`.
- `Papers.«arxiv-2403.03732».card_mul_card_le_of_pointLineIncidences_eq_zero`,
  `Papers.«arxiv-2403.03732».card_mul_card_le_of_planarIncidences_lines_eq_zero`,
  `Papers.«arxiv-2403.03732».card_mul_card_le_of_planarIncidences_polyGraph_eq_zero`,
  `Papers.«arxiv-2403.03732».card_mul_card_le_of_planarIncidences_natDegree_le_eq_zero`:
  zero-incidence product bounds `|P| |L| ≤ |F| ^ 3` and `|P| |Q| ≤ |F| ^ (n + 2)`.
- `Papers.«arxiv-2403.03732».exists_counterexample_planarIncidences_polyGraph_zero`,
  `Papers.«arxiv-2403.03732».witness_quadratic_polyGraph_zmod5`: sharpness of `1 ≤ n` at `n = 0`
  over `ZMod 5` and a non-vacuous degree-`2` benchmark over `ZMod 5`.

## Source correspondence

- `\label{VinhThm}` in `main.tex`:
  `Papers.«arxiv-2403.03732».abs_pointLineIncidences_sub_le_sqrt`,
  `Papers.«arxiv-2403.03732».abs_planarIncidences_lines_sub_le_vinh`, and zero-incidence
  consequences `Papers.«arxiv-2403.03732».card_mul_card_le_of_pointLineIncidences_eq_zero`,
  `Papers.«arxiv-2403.03732».card_mul_card_le_of_planarIncidences_lines_eq_zero`.
- `\label{higher}` in `main.tex`:
  `Papers.«arxiv-2403.03732».abs_planarIncidences_polyGraph_sub_le`,
  `Papers.«arxiv-2403.03732».abs_planarIncidences_natDegree_le_sub_le`, uniqueness lemmas
  `Papers.«arxiv-2403.03732».polyGraphFinset_injOn_natDegree_le`,
  `Papers.«arxiv-2403.03732».coeffPolyGraphFinset_injective`, and zero-incidence consequences
  `Papers.«arxiv-2403.03732».card_mul_card_le_of_planarIncidences_polyGraph_eq_zero`,
  `Papers.«arxiv-2403.03732».card_mul_card_le_of_planarIncidences_natDegree_le_eq_zero`.

-/

public section

namespace Papers.arxiv_2403_03732

open FiniteFieldIncidence

/-! ### 1. Planar subset incidences -/

section PlanarIncidences

variable {F : Type*} [DecidableEq F]

/-- Number of incidences `#{(p, q) ∈ P × Q : p ∈ q}` between a finite point set `P ⊆ F × F` and a
finite family `Q` of finite subsets of `F × F`. -/
def planarIncidences (P : Finset (F × F)) (Q : Finset (Finset (F × F))) : ℕ :=
  ((P ×ˢ Q).filter (fun pq ↦ pq.1 ∈ pq.2)).card

theorem planarIncidences_def (P : Finset (F × F)) (Q : Finset (Finset (F × F))) :
    planarIncidences P Q = ((P ×ˢ Q).filter (fun pq ↦ pq.1 ∈ pq.2)).card := by
  rfl

@[simp]
theorem planarIncidences_empty_left (Q : Finset (Finset (F × F))) :
    planarIncidences (∅ : Finset (F × F)) Q = 0 := by
  simp [planarIncidences_def]

@[simp]
theorem planarIncidences_empty_right (P : Finset (F × F)) :
    planarIncidences P ∅ = 0 := by
  simp [planarIncidences_def]

/-- Fiber-sum expression for `planarIncidences` summing intersection sizes over subsets
`q ∈ Q`. -/
theorem planarIncidences_eq_sum_right (P : Finset (F × F)) (Q : Finset (Finset (F × F))) :
    planarIncidences P Q = ∑ q ∈ Q, (P ∩ q).card := by
  rw [planarIncidences_def, Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl (fun q _ ↦ ?_)
  rw [← Finset.card_filter]
  rfl

/-- Fiber-sum expression for `planarIncidences` summing over points `p ∈ P`. -/
theorem planarIncidences_eq_sum_left (P : Finset (F × F)) (Q : Finset (Finset (F × F))) :
    planarIncidences P Q = ∑ p ∈ P, (Q.filter (fun q ↦ p ∈ q)).card := by
  rw [planarIncidences_def, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl (fun _ _ ↦ (Finset.card_filter ..).symm)

/-- Monotonicity of `planarIncidences` in both the point set and the subset family. -/
theorem planarIncidences_mono {P₁ P₂ : Finset (F × F)} {Q₁ Q₂ : Finset (Finset (F × F))}
    (hP : P₁ ⊆ P₂) (hQ : Q₁ ⊆ Q₂) :
    planarIncidences P₁ Q₁ ≤ planarIncidences P₂ Q₂ := by
  rw [planarIncidences_eq_sum_right, planarIncidences_eq_sum_right]
  exact (Finset.sum_le_sum (fun q _ ↦ Finset.card_le_card
    (Finset.inter_subset_inter_right hP))).trans (Finset.sum_le_sum_of_subset hQ)

end PlanarIncidences

/-! ### 2. Vinh's point–line incidence bound in `AffineLine` and planar-subset forms -/

section VinhPointLine

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Over any finite field `F`, an affine line is uniquely determined by its finite point set
`lineFinset ℓ`. -/
theorem lineFinset_injective : Function.Injective (lineFinset (F := F)) := by
  intro ℓ₁ ℓ₂ heq
  by_contra hne
  have hinter : (lineFinset ℓ₁ ∩ lineFinset ℓ₂).card ≤ 1 := card_inter_lineFinset_le_one hne
  rw [← heq, Finset.inter_self, card_lineFinset] at hinter
  have hgt : 1 < Fintype.card F := Fintype.one_lt_card
  omega

/-- Vinh's point–line incidence discrepancy bound in factorized square-root form: for any finite
point set `P ⊆ F × F` and finite affine line set `L`,
`|I(P, L) - |P| |L| / |F|| ≤ |F| ^ (1 / 2) √(|P| |L|)`. -/
theorem abs_pointLineIncidences_sub_le_sqrt
    (P : Finset (F × F)) (L : Finset (AffineLine F)) :
    |(pointLineIncidences P L : ℝ) -
        (P.card : ℝ) * (L.card : ℝ) / (Fintype.card F : ℝ)| ≤
      (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt ((P.card : ℝ) * (L.card : ℝ)) := by
  refine (abs_pointLineIncidences_sub_le_vinh P L).trans_eq ?_
  rw [mul_assoc, Real.mul_rpow (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)), Real.sqrt_eq_rpow]

/-- Vinh's point–line incidence bound for a family `L` of planar subsets realized as affine lines
`lineFinset L₀`: `|I(P, L) - |P| |L| / |F|| ≤ |F| ^ (1 / 2) √(|P| |L|)`. -/
theorem abs_planarIncidences_lines_sub_le_vinh
    (P : Finset (F × F)) (L : Finset (Finset (F × F)))
    (hL : ∀ ℓ ∈ L, ∃ L₀ : AffineLine F, ℓ = lineFinset L₀) :
    |(planarIncidences P L : ℝ) -
        (P.card : ℝ) * (L.card : ℝ) / (Fintype.card F : ℝ)| ≤
      (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt ((P.card : ℝ) * (L.card : ℝ)) := by
  let L₀ : Finset (AffineLine F) := Finset.univ.filter (fun ℓ₀ ↦ lineFinset ℓ₀ ∈ L)
  have himg : L₀.image lineFinset = L := by
    ext ℓ
    simp only [L₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨ℓ₀, hmem, heq⟩ ↦ heq ▸ hmem, fun hmem ↦ by
      rcases hL ℓ hmem with ⟨ℓ₀, rfl⟩
      exact ⟨ℓ₀, hmem, rfl⟩⟩
  have hcard : L.card = L₀.card := by
    rw [← himg, Finset.card_image_of_injective L₀ lineFinset_injective]
  have hinc : planarIncidences P L = pointLineIncidences P L₀ := by
    rw [planarIncidences_eq_sum_right, ← himg, Finset.sum_image lineFinset_injective.injOn,
      pointLineIncidences_def]
  rw [hinc, hcard]
  exact abs_pointLineIncidences_sub_le_sqrt P L₀

/-- Zero-incidence product bound for points and affine lines: if `pointLineIncidences P L = 0`
over a finite field `F`, then `|P| * |L| ≤ |F| ^ 3`. -/
theorem card_mul_card_le_of_pointLineIncidences_eq_zero
    (P : Finset (F × F)) (L : Finset (AffineLine F))
    (h0 : pointLineIncidences P L = 0) :
    P.card * L.card ≤ Fintype.card F ^ 3 := by
  let M : ℝ := (P.card : ℝ) * (L.card : ℝ)
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hM_nonneg : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hvinh := abs_pointLineIncidences_sub_le_sqrt P L
  rw [h0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (div_nonneg hM_nonneg hq_pos.le),
    ← Real.sqrt_eq_rpow] at hvinh
  have hmul : M ≤ (Real.sqrt q * Real.sqrt M) * q := (div_le_iff₀ hq_pos).mp hvinh
  have hsq : M ^ 2 ≤ q ^ 3 * M := by
    calc M ^ 2 ≤ ((Real.sqrt q * Real.sqrt M) * q) ^ 2 :=
          pow_le_pow_left₀ hM_nonneg hmul 2
      _ = Real.sqrt q ^ 2 * Real.sqrt M ^ 2 * q ^ 2 := by ring
      _ = q * M * q ^ 2 := by rw [Real.sq_sqrt hq_pos.le, Real.sq_sqrt hM_nonneg]
      _ = q ^ 3 * M := by ring
  have hle : (P.card : ℝ) * (L.card : ℝ) ≤ (Fintype.card F : ℝ) ^ 3 := by
    rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
    · change M ≤ q ^ 3
      rw [← hM0]
      exact pow_nonneg hq_pos.le 3
    · exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hM_pos
  exact_mod_cast hle

/-- Zero-incidence product bound for planar subset families consisting of affine lines: if every
`ℓ ∈ L` is `lineFinset L₀` for some `L₀ : AffineLine F` and `planarIncidences P L = 0`, then
`|P| * |L| ≤ |F| ^ 3`. -/
theorem card_mul_card_le_of_planarIncidences_lines_eq_zero
    (P : Finset (F × F)) (L : Finset (Finset (F × F)))
    (hL : ∀ ℓ ∈ L, ∃ L₀ : AffineLine F, ℓ = lineFinset L₀)
    (h0 : planarIncidences P L = 0) :
    P.card * L.card ≤ Fintype.card F ^ 3 := by
  let L₀ : Finset (AffineLine F) := Finset.univ.filter (fun ℓ₀ ↦ lineFinset ℓ₀ ∈ L)
  have himg : L₀.image lineFinset = L := by
    ext ℓ
    simp only [L₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨ℓ₀, hmem, heq⟩ ↦ heq ▸ hmem, fun hmem ↦ by
      rcases hL ℓ hmem with ⟨ℓ₀, rfl⟩
      exact ⟨ℓ₀, hmem, rfl⟩⟩
  have hcard : L.card = L₀.card := by
    rw [← himg, Finset.card_image_of_injective L₀ lineFinset_injective]
  have hinc : pointLineIncidences P L₀ = 0 := by
    rw [pointLineIncidences_def,
      ← Finset.sum_image (f := fun q ↦ (P ∩ q).card) lineFinset_injective.injOn,
      himg, ← planarIncidences_eq_sum_right, h0]
  rw [hcard]
  exact card_mul_card_le_of_pointLineIncidences_eq_zero P L₀ hinc

end VinhPointLine

/-! ### 3. Planar polynomial graphs -/

private lemma natDegree_sum_C_mul_X_pow_le {F : Type*} [Semiring F] {n : ℕ}
    (a : Fin (n + 1) → F) :
    (∑ i : Fin (n + 1), Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)).natDegree ≤ n := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ ↦ ?_)
  exact (Polynomial.natDegree_C_mul_X_pow_le (a i) (i : ℕ)).trans (Nat.lt_succ_iff.mp i.isLt)

private lemma coeff_sum_C_mul_X_pow {F : Type*} [Semiring F] {n : ℕ}
    (a : Fin (n + 1) → F) (j : Fin (n + 1)) :
    (∑ i : Fin (n + 1), Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)).coeff (j : ℕ) = a j := by
  rw [Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj]

section PolyGraphSemiring

variable {F : Type*} [Semiring F] [Fintype F] [DecidableEq F]

/-- The finite planar graph `{(x, p.eval x) : x ∈ F}` of a univariate polynomial `p ∈ F[X]`. -/
def polyGraphFinset (p : Polynomial F) : Finset (F × F) :=
  Finset.univ.image (fun x : F ↦ (x, p.eval x))

theorem polyGraphFinset_def (p : Polynomial F) :
    polyGraphFinset p = Finset.univ.image (fun x : F ↦ (x, p.eval x)) := by
  rfl

@[simp, grind =]
theorem mem_polyGraphFinset_iff {p : Polynomial F} {xy : F × F} :
    xy ∈ polyGraphFinset p ↔ xy.2 = p.eval xy.1 := by
  rcases xy with ⟨x, y⟩
  simp only [polyGraphFinset_def, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  exact ⟨fun ⟨t, ht1, ht2⟩ ↦ by subst ht1; exact ht2.symm, fun hy ↦ ⟨x, rfl, hy.symm⟩⟩

@[simp]
theorem card_polyGraphFinset (p : Polynomial F) :
    (polyGraphFinset p).card = Fintype.card F := by
  rw [polyGraphFinset_def, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    Finset.card_univ]

@[simp]
theorem polyGraphFinset_C_add_mul_X (m b : F) :
    polyGraphFinset (Polynomial.C m * Polynomial.X + Polynomial.C b) =
      lineFinset (.nonVertical m b) := by
  ext xy
  simp

/-- The finite planar graph `{(x, ∑ i : Fin (n + 1), a i * x ^ i) : x ∈ F}` associated to a
coefficient tuple `a : Fin (n + 1) → F`. -/
noncomputable def coeffPolyGraphFinset {n : ℕ} (a : Fin (n + 1) → F) : Finset (F × F) :=
  polyGraphFinset (∑ i : Fin (n + 1), Polynomial.C (a i) * Polynomial.X ^ (i : ℕ))

theorem coeffPolyGraphFinset_def {n : ℕ} (a : Fin (n + 1) → F) :
    coeffPolyGraphFinset a =
      polyGraphFinset (∑ i : Fin (n + 1), Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)) := by
  rfl

@[simp, grind =]
theorem mem_coeffPolyGraphFinset_iff {n : ℕ} {a : Fin (n + 1) → F} {xy : F × F} :
    xy ∈ coeffPolyGraphFinset a ↔ xy.2 = ∑ i : Fin (n + 1), a i * xy.1 ^ (i : ℕ) := by
  rw [coeffPolyGraphFinset_def, mem_polyGraphFinset_iff, Polynomial.eval_finsetSum]
  simp

@[simp]
theorem card_coeffPolyGraphFinset {n : ℕ} (a : Fin (n + 1) → F) :
    (coeffPolyGraphFinset a).card = Fintype.card F := by
  rw [coeffPolyGraphFinset_def]
  exact card_polyGraphFinset _

/-- A subset `q ⊆ F × F` is the graph associated to a coefficient tuple `a : Fin (n + 1) → F` if
and only if it is `polyGraphFinset p` for some polynomial `p ∈ F[X]` with `p.natDegree ≤ n`. -/
theorem exists_coeffPolyGraphFinset_iff {n : ℕ} {q : Finset (F × F)} :
    (∃ a : Fin (n + 1) → F, q = coeffPolyGraphFinset a) ↔
      (∃ p : Polynomial F, p.natDegree ≤ n ∧ q = polyGraphFinset p) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, natDegree_sum_C_mul_X_pow_le a, coeffPolyGraphFinset_def a⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fun i ↦ p.coeff (i : ℕ), ?_⟩
    rw [coeffPolyGraphFinset_def]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ Polynomial.C (p.coeff k) * Polynomial.X ^ k) (n + 1)]
    simp only [Polynomial.C_mul_X_pow_eq_monomial]
    exact Polynomial.as_sum_range' p (n + 1) (Nat.lt_succ_of_le hp)

end PolyGraphSemiring

/-! ### 4. Uniqueness and higher-degree point–curve incidence bounds -/

section PolyGraphField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Over a finite field `F` with `n < |F|`, a polynomial of degree at most `n` is uniquely
determined by its planar graph `polyGraphFinset p`. -/
theorem polyGraphFinset_injOn_natDegree_le {n : ℕ} (hq : n < Fintype.card F) :
    Set.InjOn (polyGraphFinset (F := F)) {p : Polynomial F | p.natDegree ≤ n} := by
  intro p₁ hp₁ p₂ hp₂ heq
  by_contra hne
  have hsub : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr hne
  have hroots : (Finset.univ : Finset F).val ⊆ (p₁ - p₂).roots := by
    intro x _
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
    have hmem : (x, p₁.eval x) ∈ polyGraphFinset p₂ := by
      rw [← heq, mem_polyGraphFinset_iff]
    simpa using mem_polyGraphFinset_iff.mp hmem
  have hcard : Fintype.card F ≤ (p₁ - p₂).natDegree := by
    simpa only [Finset.card_univ] using Polynomial.card_le_degree_of_subset_roots hroots
  have hdeg : (p₁ - p₂).natDegree ≤ n :=
    (Polynomial.natDegree_sub_le p₁ p₂).trans (max_le hp₁ hp₂)
  omega

/-- Over a finite field `F` with `n < |F|`, the map `coeffPolyGraphFinset` from coefficient tuples
`Fin (n + 1) → F` to planar subsets is injective. -/
theorem coeffPolyGraphFinset_injective {n : ℕ} (hq : n < Fintype.card F) :
    Function.Injective (coeffPolyGraphFinset (F := F) (n := n)) := by
  intro a₁ a₂ heq
  have hp :
      (∑ i : Fin (n + 1), Polynomial.C (a₁ i) * Polynomial.X ^ (i : ℕ)) =
        ∑ i : Fin (n + 1), Polynomial.C (a₂ i) * Polynomial.X ^ (i : ℕ) :=
    polyGraphFinset_injOn_natDegree_le hq
      (natDegree_sum_C_mul_X_pow_le a₁) (natDegree_sum_C_mul_X_pow_le a₂) heq
  funext j
  have hcoeff := congrArg (fun p ↦ p.coeff (j : ℕ)) hp
  simpa only [coeff_sum_C_mul_X_pow] using hcoeff

/-- Equivalence splitting a degree-`(k + 1)` coefficient tuple into its higher-degree tail
`Fin k → F` and its linear/constant pair `(a₁, a₀) : F × F`. -/
private def coeffSplitEquiv (k : ℕ) : ((Fin k → F) × (F × F)) ≃ (Fin (k + 2) → F) where
  toFun bp := Fin.cons bp.2.2 (Fin.cons bp.2.1 bp.1)
  invFun a := (fun j ↦ a j.succ.succ, (a 1, a 0))
  left_inv := by
    rintro ⟨b, m, c⟩
    ext <;> simp
  right_inv a := by
    ext i
    refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j ↦ ?_) i') i <;> rfl

/-- Polynomial shear bijection `(x, y) ↦ (x, y - ∑ j : Fin k, b j * x ^ (j + 2))` flattening a
fixed higher-degree tail `b : Fin k → F` into affine lines. -/
private def polyShearEquiv {k : ℕ} (b : Fin k → F) : (F × F) ≃ (F × F) where
  toFun xy := (xy.1, xy.2 - ∑ j : Fin k, b j * xy.1 ^ ((j : ℕ) + 2))
  invFun xy := (xy.1, xy.2 + ∑ j : Fin k, b j * xy.1 ^ ((j : ℕ) + 2))
  left_inv xy := by ext <;> simp
  right_inv xy := by ext <;> simp

private lemma mem_polyShear_nonVertical_iff {k : ℕ} (b : Fin k → F) (m c : F) (xy : F × F) :
    polyShearEquiv b xy ∈ lineFinset (.nonVertical m c) ↔
      xy ∈ coeffPolyGraphFinset (Fin.cons c (Fin.cons m b)) := by
  rw [mem_lineFinset_iff, AffineLine.mem_nonVertical, mem_coeffPolyGraphFinset_iff]
  change xy.2 - ∑ j : Fin k, b j * xy.1 ^ ((j : ℕ) + 2) = m * xy.1 + c ↔
    xy.2 = ∑ i : Fin (k + 2), (Fin.cons c (Fin.cons m b) : Fin (k + 2) → F) i * xy.1 ^ (i : ℕ)
  rw [sub_eq_iff_eq_add, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.cons_zero, Fin.val_succ, zero_add, pow_one,
    Fin.cons_succ]
  constructor <;> intro h <;> linear_combination h

private lemma card_inter_coeffPolyGraphFinset_eq_sheared {k : ℕ} (P : Finset (F × F))
    (b : Fin k → F) (m c : F) :
    (P ∩ coeffPolyGraphFinset (Fin.cons c (Fin.cons m b))).card =
      (P.map (polyShearEquiv b).toEmbedding ∩ lineFinset (.nonVertical m c)).card := by
  rw [← Finset.card_map (polyShearEquiv b).toEmbedding]
  congr 1
  ext uv
  simp only [Finset.mem_map, Finset.mem_inter, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨xy, ⟨hxP, hxc⟩, rfl⟩
    exact ⟨⟨xy, hxP, rfl⟩, (mem_polyShear_nonVertical_iff b m c xy).mpr hxc⟩
  · rintro ⟨⟨xy, hxP, rfl⟩, huv⟩
    exact ⟨xy, ⟨hxP, (mem_polyShear_nonVertical_iff b m c xy).mp huv⟩, rfl⟩

/-- Higher-degree point–curve incidence discrepancy bound: for `1 ≤ n < |F|`, any finite point set
`P ⊆ F × F`, and any finite family `Q` of polynomial graphs of degree at most `n` parameterized by
`coeffPolyGraphFinset`, `|I(P, Q) - |P| |Q| / |F|| ≤ |F| ^ (n / 2) √(|P| |Q|)`. -/
theorem abs_planarIncidences_polyGraph_sub_le {n : ℕ} (hn : 1 ≤ n)
    (hq : n < Fintype.card F) (P : Finset (F × F)) (Q : Finset (Finset (F × F)))
    (hQ : ∀ q ∈ Q, ∃ a : Fin (n + 1) → F, q = coeffPolyGraphFinset a) :
    |(planarIncidences P Q : ℝ) -
        (P.card : ℝ) * (Q.card : ℝ) / (Fintype.card F : ℝ)| ≤
      (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) * Real.sqrt ((P.card : ℝ) * (Q.card : ℝ)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hinj : Function.Injective (coeffPolyGraphFinset (F := F) (n := k + 1)) :=
    coeffPolyGraphFinset_injective hq
  let A : Finset (Fin (k + 2) → F) :=
    Finset.univ.filter (fun a ↦ coeffPolyGraphFinset a ∈ Q)
  have hA_img : A.image coeffPolyGraphFinset = Q := by
    ext q
    simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha, heq⟩ ↦ heq ▸ ha, fun hqQ ↦ by
      rcases hQ q hqQ with ⟨a, rfl⟩
      exact ⟨a, hqQ, rfl⟩⟩
  have hQ_card_A : Q.card = A.card := by
    rw [← hA_img, Finset.card_image_of_injective A hinj]
  have hinc_A : planarIncidences P Q = ∑ a ∈ A, (P ∩ coeffPolyGraphFinset a).card := by
    rw [planarIncidences_eq_sum_right, ← hA_img, Finset.sum_image hinj.injOn]
  let S : (Fin k → F) → Finset (F × F) := fun b ↦
    Finset.univ.filter (fun mc : F × F ↦ coeffPolyGraphFinset (coeffSplitEquiv k (b, mc)) ∈ Q)
  have hpull :
      ∀ g : (Fin (k + 2) → F) → ℕ,
        ∑ a ∈ A, g a = ∑ b : Fin k → F, ∑ mc ∈ S b, g (coeffSplitEquiv k (b, mc)) := by
    intro g
    calc ∑ a ∈ A, g a
        = ∑ a : Fin (k + 2) → F, if coeffPolyGraphFinset a ∈ Q then g a else 0 :=
          Finset.sum_filter _ _
      _ = ∑ bp : (Fin k → F) × (F × F),
            if coeffPolyGraphFinset (coeffSplitEquiv k bp) ∈ Q then
              g (coeffSplitEquiv k bp) else 0 :=
          (Equiv.sum_comp (coeffSplitEquiv k) _).symm
      _ = ∑ b : Fin k → F, ∑ mc : F × F,
            if coeffPolyGraphFinset (coeffSplitEquiv k (b, mc)) ∈ Q then
              g (coeffSplitEquiv k (b, mc)) else 0 :=
          Fintype.sum_prod_type _
      _ = ∑ b : Fin k → F, ∑ mc ∈ S b, g (coeffSplitEquiv k (b, mc)) := by
          refine Finset.sum_congr rfl (fun b _ ↦ ?_)
          exact (Finset.sum_filter _ _).symm
  have hA_card : A.card = ∑ b : Fin k → F, (S b).card := by
    simpa using hpull (fun _ ↦ 1)
  have hinc_S :
      planarIncidences P Q =
        ∑ b : Fin k → F, ∑ mc ∈ S b,
          (P ∩ coeffPolyGraphFinset (coeffSplitEquiv k (b, mc))).card := by
    rw [hinc_A, hpull]
  have hfiber_vinh :
      ∀ b : Fin k → F,
        |(∑ mc ∈ S b,
            ((P ∩ coeffPolyGraphFinset (coeffSplitEquiv k (b, mc))).card : ℝ)) -
            (P.card : ℝ) * ((S b).card : ℝ) / (Fintype.card F : ℝ)| ≤
          (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (P.card : ℝ) *
            Real.sqrt ((S b).card : ℝ) := by
    intro b
    let nonVertEmb : (F × F) ↪ AffineLine F :=
      ⟨fun mc ↦ AffineLine.nonVertical mc.1 mc.2, fun ⟨m₁, c₁⟩ ⟨m₂, c₂⟩ h ↦ by
        cases h; rfl⟩
    let P_b : Finset (F × F) := P.map (polyShearEquiv b).toEmbedding
    let L_b : Finset (AffineLine F) := (S b).map nonVertEmb
    have hPb_card : P_b.card = P.card := Finset.card_map _
    have hLb_card : L_b.card = (S b).card := Finset.card_map _
    have hinc_b :
        pointLineIncidences P_b L_b =
          ∑ mc ∈ S b, (P ∩ coeffPolyGraphFinset (coeffSplitEquiv k (b, mc))).card := by
      rw [pointLineIncidences_def, Finset.sum_map]
      refine Finset.sum_congr rfl (fun mc _ ↦ ?_)
      exact (card_inter_coeffPolyGraphFinset_eq_sheared P b mc.1 mc.2).symm
    have hv := abs_pointLineIncidences_sub_le_sqrt P_b L_b
    rw [hPb_card, hLb_card, hinc_b, Nat.cast_sum,
      Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc] at hv
    exact hv
  have hdecomp :
      (planarIncidences P Q : ℝ) -
          (P.card : ℝ) * (Q.card : ℝ) / (Fintype.card F : ℝ) =
        ∑ b : Fin k → F,
          ((∑ mc ∈ S b,
              ((P ∩ coeffPolyGraphFinset (coeffSplitEquiv k (b, mc))).card : ℝ)) -
            (P.card : ℝ) * ((S b).card : ℝ) / (Fintype.card F : ℝ)) := by
    rw [hinc_S, hQ_card_A, hA_card]
    push_cast
    simp only [Finset.sum_sub_distrib, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  have hcs_sq :
      (∑ b : Fin k → F, Real.sqrt ((S b).card : ℝ)) ^ 2 ≤
        ((Fintype.card F : ℝ) ^ k) * (Q.card : ℝ) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → F))
      (fun _ ↦ (1 : ℝ)) (fun b ↦ Real.sqrt ((S b).card : ℝ))
    have hcard_fun : (∑ _b : Fin k → F, (1 : ℝ) ^ 2) = (Fintype.card F : ℝ) ^ k := by
      simp
    have hsum_S : (∑ b : Fin k → F, Real.sqrt ((S b).card : ℝ) ^ 2) = (Q.card : ℝ) := by
      calc ∑ b : Fin k → F, Real.sqrt ((S b).card : ℝ) ^ 2
          = ∑ b : Fin k → F, ((S b).card : ℝ) :=
            Finset.sum_congr rfl (fun b _ ↦ Real.sq_sqrt (Nat.cast_nonneg _))
        _ = (Q.card : ℝ) := by rw [hQ_card_A, hA_card]; push_cast; rfl
    simpa only [one_mul, hcard_fun, hsum_S] using h1
  have hcs :
      ∑ b : Fin k → F, Real.sqrt ((S b).card : ℝ) ≤
        ((Fintype.card F : ℝ) ^ k) ^ (1 / 2 : ℝ) * Real.sqrt (Q.card : ℝ) := by
    have hnonneg : 0 ≤ ∑ b : Fin k → F, Real.sqrt ((S b).card : ℝ) :=
      Finset.sum_nonneg (fun _ _ ↦ Real.sqrt_nonneg _)
    calc ∑ b : Fin k → F, Real.sqrt ((S b).card : ℝ)
        = Real.sqrt ((∑ b : Fin k → F, Real.sqrt ((S b).card : ℝ)) ^ 2) :=
          (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt (((Fintype.card F : ℝ) ^ k) * (Q.card : ℝ)) := Real.sqrt_le_sqrt hcs_sq
      _ = Real.sqrt ((Fintype.card F : ℝ) ^ k) * Real.sqrt (Q.card : ℝ) :=
          Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg _) _) _
      _ = ((Fintype.card F : ℝ) ^ k) ^ (1 / 2 : ℝ) * Real.sqrt (Q.card : ℝ) := by
          rw [Real.sqrt_eq_rpow]
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrpow :
      (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * ((Fintype.card F : ℝ) ^ k) ^ (1 / 2 : ℝ) =
        (Fintype.card F : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_natCast (Fintype.card F : ℝ) k, ← Real.rpow_mul hq_pos.le,
      ← Real.rpow_add hq_pos]
    congr 1
    push_cast
    ring
  calc |(planarIncidences P Q : ℝ) -
          (P.card : ℝ) * (Q.card : ℝ) / (Fintype.card F : ℝ)|
      ≤ ∑ b : Fin k → F,
          |(∑ mc ∈ S b,
              ((P ∩ coeffPolyGraphFinset (coeffSplitEquiv k (b, mc))).card : ℝ)) -
            (P.card : ℝ) * ((S b).card : ℝ) / (Fintype.card F : ℝ)| := by
        rw [hdecomp]
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b : Fin k → F,
          (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (P.card : ℝ) *
            Real.sqrt ((S b).card : ℝ) :=
        Finset.sum_le_sum (fun b _ ↦ hfiber_vinh b)
    _ = ((Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (P.card : ℝ)) *
          ∑ b : Fin k → F, Real.sqrt ((S b).card : ℝ) :=
        (Finset.mul_sum ..).symm
    _ ≤ ((Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (P.card : ℝ)) *
          (((Fintype.card F : ℝ) ^ k) ^ (1 / 2 : ℝ) * Real.sqrt (Q.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hcs
          (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg _))
    _ = ((Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * ((Fintype.card F : ℝ) ^ k) ^ (1 / 2 : ℝ)) *
          (Real.sqrt (P.card : ℝ) * Real.sqrt (Q.card : ℝ)) := by ring
    _ = (Fintype.card F : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) *
          Real.sqrt ((P.card : ℝ) * (Q.card : ℝ)) := by
        rw [hrpow, Real.sqrt_mul (Nat.cast_nonneg _)]

/-- Polynomial-degree formulation of the higher-degree point–curve incidence bound: for
`1 ≤ n < |F|` and any family `Q` of graphs `polyGraphFinset p` with `p.natDegree ≤ n`,
`|I(P, Q) - |P| |Q| / |F|| ≤ |F| ^ (n / 2) √(|P| |Q|)`. -/
theorem abs_planarIncidences_natDegree_le_sub_le {n : ℕ} (hn : 1 ≤ n)
    (hq : n < Fintype.card F) (P : Finset (F × F)) (Q : Finset (Finset (F × F)))
    (hQ : ∀ q ∈ Q, ∃ p : Polynomial F, p.natDegree ≤ n ∧ q = polyGraphFinset p) :
    |(planarIncidences P Q : ℝ) -
        (P.card : ℝ) * (Q.card : ℝ) / (Fintype.card F : ℝ)| ≤
      (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) * Real.sqrt ((P.card : ℝ) * (Q.card : ℝ)) :=
  abs_planarIncidences_polyGraph_sub_le hn hq P Q
    (fun q hqQ ↦ exists_coeffPolyGraphFinset_iff.mpr (hQ q hqQ))

/-- Zero-incidence product bound for polynomial graphs of degree at most `n`: if `1 ≤ n < |F|`,
every `q ∈ Q` has the form `coeffPolyGraphFinset a` for some `a : Fin (n + 1) → F`, and
`planarIncidences P Q = 0`, then `|P| * |Q| ≤ |F| ^ (n + 2)`. -/
theorem card_mul_card_le_of_planarIncidences_polyGraph_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (hq : n < Fintype.card F) (P : Finset (F × F)) (Q : Finset (Finset (F × F)))
    (hQ : ∀ q ∈ Q, ∃ a : Fin (n + 1) → F, q = coeffPolyGraphFinset a)
    (h0 : planarIncidences P Q = 0) :
    P.card * Q.card ≤ Fintype.card F ^ (n + 2) := by
  let M : ℝ := (P.card : ℝ) * (Q.card : ℝ)
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hM_nonneg : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hinc := abs_planarIncidences_polyGraph_sub_le hn hq P Q hQ
  rw [h0, Nat.cast_zero, zero_sub, abs_neg,
    abs_of_nonneg (div_nonneg hM_nonneg hq_pos.le)] at hinc
  have hmul : M ≤ (q ^ ((n : ℝ) / 2) * Real.sqrt M) * q := (div_le_iff₀ hq_pos).mp hinc
  have hrpow_sq : (q ^ ((n : ℝ) / 2)) ^ 2 = q ^ n := by
    rw [← Real.rpow_natCast (q ^ ((n : ℝ) / 2)) 2, ← Real.rpow_mul hq_pos.le]
    have hexp : (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = (n : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  have hsq : M ^ 2 ≤ q ^ (n + 2) * M := by
    calc M ^ 2 ≤ ((q ^ ((n : ℝ) / 2) * Real.sqrt M) * q) ^ 2 :=
          pow_le_pow_left₀ hM_nonneg hmul 2
      _ = (q ^ ((n : ℝ) / 2)) ^ 2 * Real.sqrt M ^ 2 * q ^ 2 := by ring
      _ = q ^ n * M * q ^ 2 := by rw [hrpow_sq, Real.sq_sqrt hM_nonneg]
      _ = q ^ 2 * q ^ n * M := by ring
      _ = q ^ (n + 2) * M := by rw [add_comm, pow_add]
  have hle : (P.card : ℝ) * (Q.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 2) := by
    rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
    · change M ≤ q ^ (n + 2)
      rw [← hM0]
      exact pow_nonneg hq_pos.le _
    · exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hM_pos
  exact_mod_cast hle

/-- Polynomial-degree formulation of the zero-incidence product bound: if `1 ≤ n < |F|`, every
`q ∈ Q` is `polyGraphFinset p` for some `p` with `p.natDegree ≤ n`, and
`planarIncidences P Q = 0`, then `|P| * |Q| ≤ |F| ^ (n + 2)`. -/
theorem card_mul_card_le_of_planarIncidences_natDegree_le_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (hq : n < Fintype.card F) (P : Finset (F × F)) (Q : Finset (Finset (F × F)))
    (hQ : ∀ q ∈ Q, ∃ p : Polynomial F, p.natDegree ≤ n ∧ q = polyGraphFinset p)
    (h0 : planarIncidences P Q = 0) :
    P.card * Q.card ≤ Fintype.card F ^ (n + 2) :=
  card_mul_card_le_of_planarIncidences_polyGraph_eq_zero hn hq P Q
    (fun q hqQ ↦ exists_coeffPolyGraphFinset_iff.mpr (hQ q hqQ)) h0

end PolyGraphField

/-! ### 5. Sharpness at `n = 0` and intended-domain benchmark on `ZMod 5` -/

section SharpnessAndWitnesses

/-- Sharpness of the positive-degree hypothesis `1 ≤ n` in
`abs_planarIncidences_polyGraph_sub_le`: over `ZMod 5` with `0 < |ZMod 5|`, the horizontal axis
`P = {(x, 0) : x ∈ ZMod 5}` and singleton family `Q = {coeffPolyGraphFinset ![0]}` violate the
`n = 0` discrepancy bound strictly. -/
theorem exists_counterexample_planarIncidences_polyGraph_zero :
    ∃ (P : Finset (ZMod 5 × ZMod 5)) (Q : Finset (Finset (ZMod 5 × ZMod 5))),
      0 < Fintype.card (ZMod 5) ∧
        (∀ q ∈ Q, ∃ a : Fin (0 + 1) → ZMod 5, q = coeffPolyGraphFinset a) ∧
        (Fintype.card (ZMod 5) : ℝ) ^ ((0 : ℝ) / 2) *
            Real.sqrt ((P.card : ℝ) * (Q.card : ℝ)) <
          |(planarIncidences P Q : ℝ) -
            (P.card : ℝ) * (Q.card : ℝ) / (Fintype.card (ZMod 5) : ℝ)| := by
  let a₀ : Fin (0 + 1) → ZMod 5 := ![0]
  let P : Finset (ZMod 5 × ZMod 5) := Finset.univ.image (fun x : ZMod 5 ↦ (x, (0 : ZMod 5)))
  let Q : Finset (Finset (ZMod 5 × ZMod 5)) := {coeffPolyGraphFinset a₀}
  refine ⟨P, Q, by simp [ZMod.card], fun q hq ↦ ⟨a₀, Finset.mem_singleton.mp hq⟩, ?_⟩
  have hP_eq : P = coeffPolyGraphFinset a₀ := by
    ext ⟨x, y⟩
    simp [P, a₀, eq_comm]
  have hP_card : P.card = 5 := by
    rw [hP_eq, card_coeffPolyGraphFinset, ZMod.card]
  have hQ_card : Q.card = 1 := Finset.card_singleton _
  have hinc : planarIncidences P Q = 5 := by
    rw [planarIncidences_eq_sum_right, Finset.sum_singleton, ← hP_eq, Finset.inter_self, hP_card]
  rw [hinc, hP_card, hQ_card, ZMod.card]
  push_cast
  have hlhs : (5 : ℝ) ^ ((0 : ℝ) / 2) * Real.sqrt (5 * 1) = Real.sqrt 5 := by norm_num
  have hrhs : |(5 : ℝ) - 5 * 1 / 5| = 4 := by norm_num
  rw [hlhs, hrhs]
  have hlt_sq : Real.sqrt 5 ^ 2 < (4 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hlt_sq

/-- Non-vacuous degree-`2` benchmark on `ZMod 5` satisfying `1 ≤ 2 < |ZMod 5|` with distinct
parabolas `y = x ^ 2` and `y = x ^ 2 + 1`. -/
theorem witness_quadratic_polyGraph_zmod5 :
    coeffPolyGraphFinset (![0, 0, 1] : Fin 3 → ZMod 5) ≠
        coeffPolyGraphFinset (![1, 0, 1] : Fin 3 → ZMod 5) ∧
      |(planarIncidences
            ({((0 : ZMod 5), 0), (1, 1), (2, 4)} : Finset (ZMod 5 × ZMod 5))
            {coeffPolyGraphFinset (![0, 0, 1] : Fin 3 → ZMod 5),
              coeffPolyGraphFinset (![1, 0, 1] : Fin 3 → ZMod 5)} : ℝ) -
          (3 : ℝ) * 2 / 5| ≤
        (5 : ℝ) ^ ((2 : ℝ) / 2) * Real.sqrt (3 * 2) := by
  have hq : 2 < Fintype.card (ZMod 5) := by simp [ZMod.card]
  have hne :
      coeffPolyGraphFinset (![0, 0, 1] : Fin 3 → ZMod 5) ≠
        coeffPolyGraphFinset (![1, 0, 1] : Fin 3 → ZMod 5) := by
    intro heq
    have ha := coeffPolyGraphFinset_injective hq heq
    have h0 := congrFun ha 0
    revert h0
    decide
  refine ⟨hne, ?_⟩
  let P : Finset (ZMod 5 × ZMod 5) := {(0, 0), (1, 1), (2, 4)}
  let Q : Finset (Finset (ZMod 5 × ZMod 5)) :=
    {coeffPolyGraphFinset (![0, 0, 1] : Fin 3 → ZMod 5),
      coeffPolyGraphFinset (![1, 0, 1] : Fin 3 → ZMod 5)}
  have hP_card : P.card = 3 := by decide
  have hQ_card : Q.card = 2 := Finset.card_pair hne
  have hQ_mem : ∀ q ∈ Q, ∃ a : Fin 3 → ZMod 5, q = coeffPolyGraphFinset a := by
    intro q hqQ
    rcases Finset.mem_insert.mp hqQ with rfl | hq2
    · exact ⟨![0, 0, 1], rfl⟩
    · exact ⟨![1, 0, 1], Finset.mem_singleton.mp hq2⟩
  simpa only [hP_card, hQ_card, ZMod.card, Nat.cast_ofNat] using
    abs_planarIncidences_polyGraph_sub_le (n := 2) (by decide) hq P Q hQ_mem

end SharpnessAndWitnesses

end Papers.arxiv_2403_03732
