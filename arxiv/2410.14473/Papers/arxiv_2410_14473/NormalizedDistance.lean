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

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2410_14473.CyclotomicNorm

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Int.Interval
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Cyclotomic Hypercubes, Diameter, Normalized Distance, and Angles

Defines the symmetric cyclotomic hypercube $\mathscr{B}(p, N)$ and its vertex set
$\mathcal{V}(p, N)$ in $\mathbb{Q}(\omega)$, proves the exact cyclotomic diameter
$\mathrm{diam}(\mathscr{B}(p, N)) = 2 N p \sqrt{p - 1}$ for odd primes $p$, introduces the
normalized distance $\mathfrak{d}_{p, N}(\alpha, \beta)$, establishes the origin-to-vertex
squared distance bounds $(p - 1) N^2 \le d(0, \beta)^2 \le (p - 1) p^2 N^2$, and defines the
central angle $\widehat{\alpha O \beta}$ and triangle angle $\widehat{\beta \alpha \gamma}$ via
the trace embedding together with their normalized-distance laws of cosines.

## Main declarations

- `Papers.«arxiv-2410.14473».boxCoords`, `Papers.«arxiv-2410.14473».vertexCoords`,
  `Papers.«arxiv-2410.14473».cyclotomicBox`, `Papers.«arxiv-2410.14473».cyclotomicVertices`,
  `Papers.«arxiv-2410.14473».card_cyclotomicBox`,
  `Papers.«arxiv-2410.14473».card_cyclotomicVertices`: cyclotomic hypercube $\mathscr{B}(p, N)$,
  vertex set $\mathcal{V}(p, N)$, and exact cardinalities $(2N + 1)^{p - 1}$ and $2^{p - 1}$.
- `Papers.«arxiv-2410.14473».boxDiameter`, `Papers.«arxiv-2410.14473».boxDiameter_eq`: cyclotomic
  diameter of $\mathscr{B}(p, N)$ and its exact value $2 N p \sqrt{p - 1}$ for odd primes $p$.
- `Papers.«arxiv-2410.14473».normalizedDist`,
  `Papers.«arxiv-2410.14473».normalizedBoxDiameter_eq_one`,
  `Papers.«arxiv-2410.14473».normalizedVerticesDiameter_eq_one`,
  `Papers.«arxiv-2410.14473».cyclotomicDist_zero_vertex_bounds`: normalized distance
  $\mathfrak{d}_{p, N}$, unit normalized diameters, and origin-to-vertex distance bounds.
- `Papers.«arxiv-2410.14473».centralAngle`,
  `Papers.«arxiv-2410.14473».cos_centralAngle_eq_normalizedDist`,
  `Papers.«arxiv-2410.14473».triangleAngle`,
  `Papers.«arxiv-2410.14473».cos_triangleAngle_eq_normalizedDist`: central and general angles in
  the trace metric and their laws of cosines.

## Source correspondence

Formalizes Section 1 (`eqDeltaTrace`), Subsection 2.3 (`eqCardinalB`), Subsection 2.6
(`LemmaDiameter`, `eqLemmaDiameter`, `eqNormalizedDistance`), and the geometric preliminaries of
Subsection 5.3 (`eqDistanceOVInequalities` and the law of cosines for central angles) of
`arXiv:2410.14473v1`.
-/

public section

namespace Papers.arxiv_2410_14473

open scoped BigOperators RealInnerProductSpace

/-! ### Cyclotomic hypercube $\mathscr{B}(p, N)$, vertices $\mathcal{V}(p, N)$, and diameter -/

/-- The finite set of integer coordinate tuples in $[-N, N]^{p-1}$. -/
def boxCoords (p N : ℕ) : Finset (Fin (p - 1) → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Definitional unfolding of `boxCoords`. -/
theorem boxCoords_def (p N : ℕ) :
    boxCoords p N = Fintype.piFinset fun _ : Fin (p - 1) ↦ Finset.Icc (-(N : ℤ)) (N : ℤ) := by rfl

/-- The finite set of vertex integer coordinate tuples in $\{-N, N\}^{p-1}$. -/
def vertexCoords (p N : ℕ) : Finset (Fin (p - 1) → ℤ) :=
  Fintype.piFinset fun _ ↦ ({-(N : ℤ), (N : ℤ)} : Finset ℤ)

/-- Definitional unfolding of `vertexCoords`. -/
theorem vertexCoords_def (p N : ℕ) :
    vertexCoords p N =
      Fintype.piFinset fun _ : Fin (p - 1) ↦ ({-(N : ℤ), (N : ℤ)} : Finset ℤ) := by rfl

/-- The symmetric cyclotomic hypercube $\mathscr{B}(p, N) \subset \mathbb{Q}(\omega)$. -/
noncomputable def cyclotomicBox (p N : ℕ) : Finset (cyclotomicSubfield p) :=
  (boxCoords p N).image (fromIntCoords p)

/-- Definitional unfolding of `cyclotomicBox`. -/
theorem cyclotomicBox_def (p N : ℕ) :
    cyclotomicBox p N = (boxCoords p N).image (fromIntCoords p) := by rfl

/-- The set of vertices $\mathcal{V}(p, N) \subset \mathscr{B}(p, N)$. -/
noncomputable def cyclotomicVertices (p N : ℕ) : Finset (cyclotomicSubfield p) :=
  (vertexCoords p N).image (fromIntCoords p)

/-- Definitional unfolding of `cyclotomicVertices`. -/
theorem cyclotomicVertices_def (p N : ℕ) :
    cyclotomicVertices p N = (vertexCoords p N).image (fromIntCoords p) := by rfl

/-- Every vertex coordinate tuple lies in `boxCoords p N`. -/
theorem vertexCoords_subset_boxCoords (p N : ℕ) : vertexCoords p N ⊆ boxCoords p N := fun a ha ↦ by
  rw [boxCoords, Fintype.mem_piFinset]
  intro j
  have hj := (Fintype.mem_piFinset.mp ha) j
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rw [Finset.mem_Icc]; rcases hj with h | h <;> rw [h] <;> omega

/-- Every vertex in `cyclotomicVertices p N` belongs to `cyclotomicBox p N`. -/
theorem cyclotomicVertices_subset_cyclotomicBox (p N : ℕ) :
    cyclotomicVertices p N ⊆ cyclotomicBox p N :=
  Finset.image_subset_image (vertexCoords_subset_boxCoords p N)

/-- The cardinality of `boxCoords p N` is $(2N + 1)^{p-1}$. -/
theorem card_boxCoords (p N : ℕ) : (boxCoords p N).card = (2 * N + 1) ^ (p - 1) := by
  rw [boxCoords, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; rw [Int.card_Icc]; omega

/-- For $N \ge 1$, the cardinality of `vertexCoords p N` is $2^{p-1}$. -/
theorem card_vertexCoords (p : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (vertexCoords p N).card = 2 ^ (p - 1) := by
  rw [vertexCoords, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; rw [Finset.card_pair]; omega

/-- The cardinality of $\mathscr{B}(p, N)$ is $(2N + 1)^{p-1}$. -/
theorem card_cyclotomicBox {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (cyclotomicBox p N).card = (2 * N + 1) ^ (p - 1) := by
  rw [cyclotomicBox, Finset.card_image_of_injective _ (fromIntCoords_injective hp), card_boxCoords]

/-- For $N \ge 1$, the cardinality of $\mathcal{V}(p, N)$ is $2^{p-1}$. -/
theorem card_cyclotomicVertices {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N) :
    (cyclotomicVertices p N).card = 2 ^ (p - 1) := by
  rw [cyclotomicVertices, Finset.card_image_of_injective _ (fromIntCoords_injective hp),
    card_vertexCoords p hN]

/-- The origin $0$ belongs to $\mathscr{B}(p, N)$. -/
theorem zero_mem_cyclotomicBox (p N : ℕ) : (0 : cyclotomicSubfield p) ∈ cyclotomicBox p N :=
  Finset.mem_image.mpr ⟨0, Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Icc.mpr (by simp),
    fromIntCoords_zero p⟩

/-- The hypercube $\mathscr{B}(p, N)$ is nonempty. -/
theorem cyclotomicBox_nonempty (p N : ℕ) : (cyclotomicBox p N).Nonempty :=
  ⟨0, zero_mem_cyclotomicBox p N⟩

/-- The vertex set $\mathcal{V}(p, N)$ is nonempty. -/
theorem cyclotomicVertices_nonempty (p N : ℕ) : (cyclotomicVertices p N).Nonempty :=
  ⟨fromIntCoords p (fun _ ↦ (N : ℤ)),
    Finset.mem_image.mpr ⟨fun _ ↦ (N : ℤ), Fintype.mem_piFinset.mpr fun _ ↦ by simp, rfl⟩⟩

/-- For a prime $p$ and $N \ge 1$, the origin $0$ is not a vertex of $\mathscr{B}(p, N)$. -/
theorem zero_not_mem_cyclotomicVertices {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N) :
    (0 : cyclotomicSubfield p) ∉ cyclotomicVertices p N := by
  rw [cyclotomicVertices, Finset.mem_image]
  rintro ⟨a, ha, ha0⟩
  have ha_eq : a = 0 := fromIntCoords_injective hp (ha0.trans (fromIntCoords_zero p).symm)
  have hj := (Fintype.mem_piFinset.mp ha) ⟨0, Nat.sub_pos_of_lt hp.one_lt⟩
  rw [ha_eq] at hj; simp only [Pi.zero_apply, Finset.mem_insert, Finset.mem_singleton] at hj; omega

/-- Membership characterization for `cyclotomicBox p N`. -/
theorem mem_cyclotomicBox_iff (p N : ℕ) (α : cyclotomicSubfield p) :
    α ∈ cyclotomicBox p N ↔
      ∃ a : Fin (p - 1) → ℤ, (∀ j, -(N : ℤ) ≤ a j ∧ a j ≤ (N : ℤ)) ∧ α = fromIntCoords p a := by
  rw [cyclotomicBox, Finset.mem_image]
  refine ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, fun j ↦ Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp ha) j), h.symm⟩,
    fun ⟨a, ha, h⟩ ↦ ⟨a, Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr (ha j), h.symm⟩⟩

/-- Membership characterization for `cyclotomicVertices p N`. -/
theorem mem_cyclotomicVertices_iff (p N : ℕ) (α : cyclotomicSubfield p) :
    α ∈ cyclotomicVertices p N ↔
      ∃ a : Fin (p - 1) → ℤ, (∀ j, a j = -(N : ℤ) ∨ a j = (N : ℤ)) ∧ α = fromIntCoords p a := by
  rw [cyclotomicVertices, Finset.mem_image]
  refine ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, fun j ↦ by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using (Fintype.mem_piFinset.mp ha) j,
      h.symm⟩,
    fun ⟨a, ha, h⟩ ↦ ⟨a, Fintype.mem_piFinset.mpr fun j ↦ by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using ha j, h.symm⟩⟩

/-- Every element of $\mathscr{B}(p, N)$ belongs to $\mathbb{Z}[\omega]$. -/
theorem mem_cyclotomicIntegers_of_mem_cyclotomicBox {p N : ℕ} {α : cyclotomicSubfield p}
    (hα : α ∈ cyclotomicBox p N) : α ∈ cyclotomicIntegers p := by
  rcases Finset.mem_image.mp hα with ⟨a, _, rfl⟩; exact fromIntCoords_mem_cyclotomicIntegers p a

/-- Rewriting a sum over `cyclotomicBox p N` as a sum over `boxCoords p N`. -/
theorem sum_cyclotomicBox {M : Type*} [AddCommMonoid M] {p : ℕ} (hp : p.Prime) (N : ℕ)
    (f : cyclotomicSubfield p → M) :
    (∑ x ∈ cyclotomicBox p N, f x) = ∑ a ∈ boxCoords p N, f (fromIntCoords p a) :=
  Finset.sum_image fun _ _ _ _ h ↦ fromIntCoords_injective hp h

/-- Rewriting a sum over `cyclotomicVertices p N` as a sum over `vertexCoords p N`. -/
theorem sum_cyclotomicVertices {M : Type*} [AddCommMonoid M] {p : ℕ} (hp : p.Prime) (N : ℕ)
    (f : cyclotomicSubfield p → M) :
    (∑ x ∈ cyclotomicVertices p N, f x) = ∑ a ∈ vertexCoords p N, f (fromIntCoords p a) :=
  Finset.sum_image fun _ _ _ _ h ↦ fromIntCoords_injective hp h

/-- Every coordinate of an element of $\mathscr{B}(p, N)$ is an integer in $[-N, N]$. -/
theorem coords_mem_int_of_mem_box {p N : ℕ} (hp : p.Prime) {α : cyclotomicSubfield p}
    (hα : α ∈ cyclotomicBox p N) (j : Fin (p - 1)) :
    ∃ z : ℤ, -(N : ℤ) ≤ z ∧ z ≤ (N : ℤ) ∧ coords hp α j = z := by
  rw [mem_cyclotomicBox_iff] at hα
  rcases hα with ⟨a, ha, rfl⟩
  exact ⟨a j, (ha j).1, (ha j).2, coords_fromIntCoords hp a j⟩

/-- Every $\omega$-basis coordinate of $\alpha \in \mathscr{B}(p, N)$ has absolute value at most
$N$. -/
theorem abs_coords_le_of_mem_box {p N : ℕ} (hp : p.Prime) {α : cyclotomicSubfield p}
    (hα : α ∈ cyclotomicBox p N) (j : Fin (p - 1)) :
    |(coords hp α j : ℝ)| ≤ N := by
  obtain ⟨z, hlo, hhi, hz⟩ := coords_mem_int_of_mem_box hp hα j
  rw [hz]
  have hlo' : -(N : ℝ) ≤ (z : ℝ) := by exact_mod_cast hlo
  have hhi' : (z : ℝ) ≤ (N : ℝ) := by exact_mod_cast hhi
  simpa using abs_le.mpr ⟨hlo', hhi'⟩

/-- Upper bound $\|\boldsymbol{\alpha}\|_E^2 \le (p - 1) N^2$ for $\alpha \in \mathscr{B}(p, N)$. -/
theorem euclideanNorm_sq_le_of_mem_box {p N : ℕ} (hp : p.Prime) {α : cyclotomicSubfield p}
    (hα : α ∈ cyclotomicBox p N) :
    (euclideanNorm hp α) ^ 2 ≤ ((p : ℝ) - 1) * (N : ℝ) ^ 2 := by
  rw [euclideanNorm_sq]
  calc ∑ j : Fin (p - 1), (coords hp α j : ℝ) ^ 2
      ≤ ∑ _j : Fin (p - 1), (N : ℝ) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        have h := abs_coords_le_of_mem_box hp hα j
        rw [← sq_abs (coords hp α j : ℝ)]
        exact sq_le_sq' (by linarith [abs_nonneg (coords hp α j : ℝ)]) h
    _ = ((p : ℝ) - 1) * (N : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub hp.pos, Nat.cast_one]

/-- Upper bound $\mathrm{Tr}(\alpha)^2 \le (p - 1)^2 N^2$ for $\alpha \in \mathscr{B}(p, N)$. -/
theorem trace_sq_le_of_mem_box {p N : ℕ} (hp : p.Prime) {α : cyclotomicSubfield p}
    (hα : α ∈ cyclotomicBox p N) :
    (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) ^ 2 ≤ ((p : ℝ) - 1) ^ 2 * (N : ℝ) ^ 2 := by
  have hcs : (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) ^ 2 ≤
      ((p : ℝ) - 1) * (euclideanNorm hp α) ^ 2 := by
    have htr : (Algebra.trace ℚ (cyclotomicSubfield p) α : ℝ) ^ 2 =
        (∑ j : Fin (p - 1), (coords hp α j : ℝ)) ^ 2 := by
      rw [trace_eq_neg_sum_coords hp α]; push_cast; ring
    rw [htr, euclideanNorm_sq]
    simpa [Nat.cast_sub hp.pos] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (p - 1))))
        (f := fun j ↦ (coords hp α j : ℝ))
  have h1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp.pos
    linarith
  nlinarith [euclideanNorm_sq_le_of_mem_box hp hα]

/-- The cyclotomic diameter
$\mathrm{diam}(\mathscr{B}(p, N)) = \max_{\alpha, \beta \in \mathscr{B}(p, N)} d(\alpha, \beta)$. -/
noncomputable def boxDiameter {p : ℕ} (hp : p.Prime) (N : ℕ) : ℝ :=
  ((cyclotomicBox p N) ×ˢ (cyclotomicBox p N)).sup'
    ((cyclotomicBox_nonempty p N).product (cyclotomicBox_nonempty p N))
    fun x ↦ cyclotomicDist hp x.1 x.2

/-- Definitional unfolding of `boxDiameter`. -/
theorem boxDiameter_def {p : ℕ} (hp : p.Prime) (N : ℕ) :
    boxDiameter hp N =
      ((cyclotomicBox p N) ×ˢ (cyclotomicBox p N)).sup'
        ((cyclotomicBox_nonempty p N).product (cyclotomicBox_nonempty p N))
        (fun x ↦ cyclotomicDist hp x.1 x.2) := by rfl

/-- Any pair of points in $\mathscr{B}(p, N)$ has cyclotomic distance at most `boxDiameter hp N`. -/
theorem cyclotomicDist_le_boxDiameter {p : ℕ} (hp : p.Prime) (N : ℕ)
    {α β : cyclotomicSubfield p} (hα : α ∈ cyclotomicBox p N) (hβ : β ∈ cyclotomicBox p N) :
    cyclotomicDist hp α β ≤ boxDiameter hp N := by
  rw [boxDiameter, Finset.le_sup'_iff]
  exact ⟨(α, β), Finset.mem_product.mpr ⟨hα, hβ⟩, le_rfl⟩

private lemma diam_denom_sq {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1)) ^ 2 =
      (p : ℝ) ^ 2 * (((p : ℝ) - 1) * (2 * (N : ℝ)) ^ 2) := by
  have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp.pos
    linarith
  rw [mul_pow, Real.sq_sqrt hp1]; ring

/-- Upper bound on the cyclotomic distance between any two points of $\mathscr{B}(p, N)$. -/
theorem cyclotomicDist_le_of_mem_box {p : ℕ} (hp : p.Prime) (N : ℕ)
    {α β : cyclotomicSubfield p} (hα : α ∈ cyclotomicBox p N) (hβ : β ∈ cyclotomicBox p N) :
    cyclotomicDist hp α β ≤ 2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1) := by
  rw [mem_cyclotomicBox_iff] at hα hβ
  rcases hα with ⟨a, ha, rfl⟩; rcases hβ with ⟨b, hb, rfl⟩
  have hE : (euclideanNorm hp (fromIntCoords p (b - a))) ^ 2 ≤
      ((p : ℝ) - 1) * (2 * (N : ℝ)) ^ 2 := by
    rw [euclideanNorm_sq]
    have hterm : ∀ j : Fin (p - 1), (coords hp (fromIntCoords p (b - a)) j : ℝ) ^ 2 ≤
        (2 * (N : ℝ)) ^ 2 := fun j ↦ by
      rw [coords_fromIntCoords hp]
      have haj := ha j; have hbj := hb j
      have hsub_z : -(2 * (N : ℤ)) ≤ (b - a) j ∧ (b - a) j ≤ 2 * (N : ℤ) := by
        simp only [Pi.sub_apply]; omega
      have hlo : -(2 * (N : ℝ)) ≤ (((b - a) j : ℤ) : ℝ) := by exact_mod_cast hsub_z.1
      have hhi : (((b - a) j : ℤ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hsub_z.2
      rw [show ((((b - a) j : ℤ) : ℚ) : ℝ) = (((b - a) j : ℤ) : ℝ) by norm_cast]; nlinarith
    calc ∑ j : Fin (p - 1), (coords hp (fromIntCoords p (b - a)) j : ℝ) ^ 2
        ≤ ∑ _j : Fin (p - 1), (2 * (N : ℝ)) ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = ((p : ℝ) - 1) * (2 * (N : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sub hp.pos, Nat.cast_one]
  have hsq : (cyclotomicDist hp (fromIntCoords p a) (fromIntCoords p b)) ^ 2 ≤
      (2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1)) ^ 2 := by
    rw [cyclotomicDist_def, ← fromIntCoords_sub, cyclotomicNorm_sq_eq hp, diam_denom_sq hp N]
    have : 0 ≤ ((p : ℝ) + 1) *
        (Algebra.trace ℚ (cyclotomicSubfield p) (fromIntCoords p (b - a)) : ℝ) ^ 2 := by positivity
    nlinarith
  nlinarith [cyclotomicDist_nonneg hp (fromIntCoords p a) (fromIntCoords p b),
    show 0 ≤ 2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1) by positivity]

private lemma sum_alternating_even_range (m : ℕ) (c : ℤ) :
    ∑ i ∈ Finset.range (2 * m), (if Even i then -c else c) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have h1 : Even (2 * m) := ⟨m, by omega⟩
    have h2 : ¬Even (2 * m + 1) := by rintro ⟨r, hr⟩; omega
    simp [h1, h2]

private lemma exists_diametral_vertices {p : ℕ} (hp : p.Prime) (hodd : Odd p) (N : ℕ) :
    ∃ α ∈ cyclotomicVertices p N, ∃ β ∈ cyclotomicVertices p N,
      cyclotomicDist hp α β = 2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1) := by
  let a : Fin (p - 1) → ℤ := fun j ↦ if Even j.1 then (N : ℤ) else -(N : ℤ)
  let b : Fin (p - 1) → ℤ := fun j ↦ if Even j.1 then -(N : ℤ) else (N : ℤ)
  refine ⟨fromIntCoords p a, (mem_cyclotomicVertices_iff p N _).mpr
      ⟨a, fun j ↦ by by_cases hj : Even j.1 <;> simp [a, hj], rfl⟩,
    fromIntCoords p b, (mem_cyclotomicVertices_iff p N _).mpr
      ⟨b, fun j ↦ by by_cases hj : Even j.1 <;> simp [b, hj], rfl⟩, ?_⟩
  have htr : Algebra.trace ℚ (cyclotomicSubfield p) (fromIntCoords p (b - a)) = 0 := by
    rw [trace_eq_neg_sum_coords hp, neg_eq_zero]; simp_rw [coords_fromIntCoords hp]
    rcases hodd with ⟨m, hm⟩
    have hm' : p - 1 = 2 * m := by omega
    have hsum_int : ∑ j : Fin (p - 1), (b - a) j = 0 := by
      have hcast : ∑ j : Fin (p - 1), (b - a) j =
          ∑ i ∈ Finset.range (2 * m), (if Even i then -(2 * (N : ℤ)) else 2 * (N : ℤ)) := by
        rw [Finset.sum_fin_eq_sum_range, congr_arg Finset.range hm']
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' : i < p - 1 := hm' ▸ Finset.mem_range.mp hi
        simp only [hi', ↓reduceDIte, Pi.sub_apply, a, b]; split_ifs <;> ring
      rw [hcast, sum_alternating_even_range]
    rw [← Int.cast_sum, hsum_int, Int.cast_zero]
  have hE : (euclideanNorm hp (fromIntCoords p (b - a))) ^ 2 =
      ((p : ℝ) - 1) * (2 * (N : ℝ)) ^ 2 := by
    rw [euclideanNorm_sq]
    have hterm : ∀ j : Fin (p - 1),
        (coords hp (fromIntCoords p (b - a)) j : ℝ) ^ 2 = (2 * (N : ℝ)) ^ 2 := fun j ↦ by
      rw [coords_fromIntCoords hp]; simp only [Pi.sub_apply, a, b]; split_ifs <;> push_cast <;> ring
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub hp.pos, Nat.cast_one]
  have hsq : (cyclotomicDist hp (fromIntCoords p a) (fromIntCoords p b)) ^ 2 =
      (2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1)) ^ 2 := by
    rw [cyclotomicDist_def, ← fromIntCoords_sub, cyclotomicNorm_sq_eq hp, htr, hE,
      diam_denom_sq hp N]
    simp only [Rat.cast_zero]; ring
  nlinarith [cyclotomicDist_nonneg hp (fromIntCoords p a) (fromIntCoords p b),
    show 0 ≤ 2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1) by positivity]

/-- For an odd prime $p$ and any $N \in \mathbb{N}$, the cyclotomic diameter of
$\mathscr{B}(p, N)$ equals $2 N p \sqrt{p - 1}$. -/
theorem boxDiameter_eq {p : ℕ} (hp : p.Prime) (hodd : Odd p) (N : ℕ) :
    boxDiameter hp N = 2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1) := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun x hx ↦
      cyclotomicDist_le_of_mem_box hp N (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hx).2
  · obtain ⟨α, hα, β, hβ, hdist⟩ := exists_diametral_vertices hp hodd N
    rw [← hdist]
    exact cyclotomicDist_le_boxDiameter hp N
      (cyclotomicVertices_subset_cyclotomicBox p N hα)
      (cyclotomicVertices_subset_cyclotomicBox p N hβ)

/-! ### Normalized distance $\mathfrak{d}_{p, N}$, origin-to-vertex bounds, and central angle -/

/-- The normalized distance
$\mathfrak{d}_{p, N}(\alpha, \beta) := d(\alpha, \beta) / (2 N p \sqrt{p - 1})$. -/
noncomputable def normalizedDist {p : ℕ} (hp : p.Prime) (N : ℕ)
    (α β : cyclotomicSubfield p) : ℝ :=
  cyclotomicDist hp α β / (2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1))

/-- Definitional unfolding of `normalizedDist`. -/
theorem normalizedDist_def {p : ℕ} (hp : p.Prime) (N : ℕ) (α β : cyclotomicSubfield p) :
    normalizedDist hp N α β =
      cyclotomicDist hp α β / (2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1)) := by rfl

/-- For an odd prime $p$, the normalized distance equals
$d(\alpha, \beta) / \mathrm{diam}(\mathscr{B}(p, N))$. -/
theorem normalizedDist_eq_div_boxDiameter {p : ℕ} (hp : p.Prime) (hodd : Odd p) (N : ℕ)
    (α β : cyclotomicSubfield p) :
    normalizedDist hp N α β = cyclotomicDist hp α β / boxDiameter hp N := by
  rw [normalizedDist, boxDiameter_eq hp hodd N]

/-- Nonnegativity of `normalizedDist`. -/
theorem normalizedDist_nonneg {p : ℕ} (hp : p.Prime) (N : ℕ) (α β : cyclotomicSubfield p) :
    0 ≤ normalizedDist hp N α β := div_nonneg (cyclotomicDist_nonneg hp α β) (by positivity)

@[simp]
theorem normalizedDist_self {p : ℕ} (hp : p.Prime) (N : ℕ) (α : cyclotomicSubfield p) :
    normalizedDist hp N α α = 0 := by simp [normalizedDist]

/-- Symmetry of `normalizedDist`. -/
theorem normalizedDist_comm {p : ℕ} (hp : p.Prime) (N : ℕ) (α β : cyclotomicSubfield p) :
    normalizedDist hp N α β = normalizedDist hp N β α := by
  rw [normalizedDist, cyclotomicDist_comm, normalizedDist]

/-- Triangle inequality for `normalizedDist`. -/
theorem normalizedDist_triangle {p : ℕ} (hp : p.Prime) (N : ℕ) (α β γ : cyclotomicSubfield p) :
    normalizedDist hp N α γ ≤ normalizedDist hp N α β + normalizedDist hp N β γ := by
  unfold normalizedDist; rw [← add_div]
  exact div_le_div_of_nonneg_right (cyclotomicDist_triangle hp α β γ) (by positivity)

private lemma diam_denom_pos {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N) :
    0 < 2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  positivity

/-- Every pair of points in $\mathscr{B}(p, N)$ has normalized distance at most $1$. -/
theorem normalizedDist_le_one_of_mem_box {p : ℕ} (hp : p.Prime) (N : ℕ)
    {α β : cyclotomicSubfield p} (hα : α ∈ cyclotomicBox p N) (hβ : β ∈ cyclotomicBox p N) :
    normalizedDist hp N α β ≤ 1 := by
  unfold normalizedDist
  by_cases hN : N = 0
  · subst hN; simp
  · rw [div_le_one (diam_denom_pos hp (Nat.one_le_iff_ne_zero.mpr hN))]
    exact cyclotomicDist_le_of_mem_box hp N hα hβ

/-- Every point in $\mathscr{B}(p, N)$ has normalized distance at most $1/2$ from the origin. -/
theorem normalizedDist_zero_le_half_of_mem_box {p : ℕ} (hp : p.Prime) (N : ℕ)
    {α : cyclotomicSubfield p} (hα : α ∈ cyclotomicBox p N) :
    normalizedDist hp N 0 α ≤ 1 / 2 := by
  have hneg : -α ∈ cyclotomicBox p N := by
    rw [mem_cyclotomicBox_iff] at hα ⊢
    rcases hα with ⟨a, ha, rfl⟩
    exact ⟨-a, fun j ↦ by have := ha j; simp only [Pi.neg_apply]; omega,
      (fromIntCoords_neg p a).symm⟩
  have h2 : normalizedDist hp N (-α) α = 2 * normalizedDist hp N 0 α := by
    rw [normalizedDist_def, normalizedDist_def, cyclotomicDist_def, cyclotomicDist_def,
      sub_neg_eq_add, sub_zero, ← two_smul ℚ α, cyclotomicNorm_smul_rat]
    norm_num; ring
  linarith [normalizedDist_le_one_of_mem_box hp N hneg hα]

/-- Formula for the squared normalized distance in terms of the cyclotomic distance. -/
theorem normalizedDist_sq_eq {p : ℕ} (hp : p.Prime) (N : ℕ) (α β : cyclotomicSubfield p) :
    (normalizedDist hp N α β) ^ 2 =
      (cyclotomicDist hp α β) ^ 2 / (4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
  rw [normalizedDist, div_pow, diam_denom_sq hp N]; ring

/-- Formula for the squared normalized distance in terms of Euclidean coordinate norm and trace. -/
theorem normalizedDist_sq_eq_coords {p : ℕ} (hp : p.Prime) (N : ℕ) (α β : cyclotomicSubfield p) :
    (normalizedDist hp N α β) ^ 2 =
      ((p : ℝ) ^ 2 * (euclideanNorm hp (β - α)) ^ 2 -
        ((p : ℝ) + 1) * (Algebra.trace ℚ (cyclotomicSubfield p) (β - α) : ℝ) ^ 2) /
      (4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
  rw [normalizedDist_sq_eq hp N α β, cyclotomicDist_def, cyclotomicNorm_sq_eq hp]

/-- For an odd prime $p$ and $N \ge 1$, the normalized diameter of $\mathscr{B}(p, N)$
equals $1$. -/
theorem normalizedBoxDiameter_eq_one {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {N : ℕ} (hN : 1 ≤ N) :
    ((cyclotomicBox p N) ×ˢ (cyclotomicBox p N)).sup'
      ((cyclotomicBox_nonempty p N).product (cyclotomicBox_nonempty p N))
      (fun x ↦ normalizedDist hp N x.1 x.2) = 1 := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun x hx ↦
      normalizedDist_le_one_of_mem_box hp N (Finset.mem_product.mp hx).1
        (Finset.mem_product.mp hx).2
  · obtain ⟨α, hα, β, hβ, hdist⟩ := exists_diametral_vertices hp hodd N
    rw [Finset.le_sup'_iff]
    exact ⟨(α, β), Finset.mem_product.mpr ⟨cyclotomicVertices_subset_cyclotomicBox p N hα,
      cyclotomicVertices_subset_cyclotomicBox p N hβ⟩,
      by rw [normalizedDist, hdist, div_self (diam_denom_pos hp hN).ne']⟩

/-- For an odd prime $p$ and $N \ge 1$, the normalized diameter of $\mathcal{V}(p, N)$
equals $1$. -/
theorem normalizedVerticesDiameter_eq_one {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {N : ℕ} (hN : 1 ≤ N) :
    ((cyclotomicVertices p N) ×ˢ (cyclotomicVertices p N)).sup'
      ((cyclotomicVertices_nonempty p N).product (cyclotomicVertices_nonempty p N))
      (fun x ↦ normalizedDist hp N x.1 x.2) = 1 := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun x hx ↦ normalizedDist_le_one_of_mem_box hp N
      (cyclotomicVertices_subset_cyclotomicBox p N (Finset.mem_product.mp hx).1)
      (cyclotomicVertices_subset_cyclotomicBox p N (Finset.mem_product.mp hx).2)
  · obtain ⟨α, hα, β, hβ, hdist⟩ := exists_diametral_vertices hp hodd N
    rw [Finset.le_sup'_iff]
    exact ⟨(α, β), Finset.mem_product.mpr ⟨hα, hβ⟩,
      by rw [normalizedDist, hdist, div_self (diam_denom_pos hp hN).ne']⟩

/-- For $N \ge 1$, the normalized distance vanishes if and only if the two points coincide. -/
theorem normalizedDist_eq_zero_iff {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N)
    (α β : cyclotomicSubfield p) :
    normalizedDist hp N α β = 0 ↔ α = β := by
  rw [normalizedDist, div_eq_zero_iff, cyclotomicDist_eq_zero_iff,
    or_iff_left (diam_denom_pos hp hN).ne']

/-- Origin-to-vertex squared distance bounds: for any $\beta \in \mathcal{V}(p, N)$,
$(p - 1) N^2 \le d(0, \beta)^2 \le (p - 1) p^2 N^2$. -/
theorem cyclotomicDist_zero_vertex_bounds {p : ℕ} (hp : p.Prime) {N : ℕ}
    {β : cyclotomicSubfield p} (hβ : β ∈ cyclotomicVertices p N) :
    ((p : ℝ) - 1) * (N : ℝ) ^ 2 ≤ (cyclotomicDist hp 0 β) ^ 2 ∧
      (cyclotomicDist hp 0 β) ^ 2 ≤ ((p : ℝ) - 1) * (p : ℝ) ^ 2 * (N : ℝ) ^ 2 := by
  rw [mem_cyclotomicVertices_iff] at hβ; rcases hβ with ⟨b, hb, rfl⟩
  have hE : (euclideanNorm hp (fromIntCoords p b)) ^ 2 = ((p : ℝ) - 1) * (N : ℝ) ^ 2 := by
    rw [euclideanNorm_sq]
    have hterm : ∀ j : Fin (p - 1),
        (coords hp (fromIntCoords p b) j : ℝ) ^ 2 = (N : ℝ) ^ 2 := fun j ↦ by
      rw [coords_fromIntCoords hp]; rcases hb j with h | h <;> rw [h] <;> push_cast <;> ring
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub hp.pos, Nat.cast_one]
  rw [cyclotomicDist_zero_left]
  constructor
  · have h1 : 0 ≤ euclideanNorm hp (fromIntCoords p b) := euclideanNorm_nonneg hp _
    have hle := euclideanNorm_le_cyclotomicNorm hp (fromIntCoords p b)
    rw [← hE]; nlinarith
  · rw [cyclotomicNorm_sq_eq hp, hE]
    have : 0 ≤ ((p : ℝ) + 1) *
        (Algebra.trace ℚ (cyclotomicSubfield p) (fromIntCoords p b) : ℝ) ^ 2 := by positivity
    nlinarith

/-- Normalized origin-to-vertex squared distance bounds: for $N \ge 1$ and
$\beta \in \mathcal{V}(p, N)$, $1 / (4 p^2) \le \mathfrak{d}_{p, N}(0, \beta)^2 \le 1 / 4$. -/
theorem normalizedDist_sq_zero_vertex_bounds {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N)
    {β : cyclotomicSubfield p} (hβ : β ∈ cyclotomicVertices p N) :
    1 / (4 * (p : ℝ) ^ 2) ≤ (normalizedDist hp N 0 β) ^ 2 ∧
      (normalizedDist hp N 0 β) ^ 2 ≤ 1 / 4 := by
  obtain ⟨hlo, hhi⟩ := cyclotomicDist_zero_vertex_bounds hp hβ
  rw [normalizedDist_sq_eq hp N 0 β]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  have hden : 0 < 4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1) := by positivity
  constructor
  · rw [div_le_div_iff₀ (by positivity) hden]
    have hmul : 1 * (4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)) =
        (((p : ℝ) - 1) * (N : ℝ) ^ 2) * (4 * (p : ℝ) ^ 2) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hlo (by positivity)
  · rw [div_le_div_iff₀ hden (by positivity)]
    have hmul : (((p : ℝ) - 1) * (p : ℝ) ^ 2 * (N : ℝ) ^ 2) * 4 =
        4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1) := by ring
    nlinarith

/-- The central angle $\widehat{\alpha O \beta}$ at the origin between $\alpha$ and $\beta$,
defined via the trace embedding $\psi$. -/
noncomputable def centralAngle {p : ℕ} (hp : p.Prime) (α β : cyclotomicSubfield p) : ℝ :=
  InnerProductGeometry.angle (traceMap hp α) (traceMap hp β)

/-- Definitional unfolding of `centralAngle`. -/
theorem centralAngle_def {p : ℕ} (hp : p.Prime) (α β : cyclotomicSubfield p) :
    centralAngle hp α β = InnerProductGeometry.angle (traceMap hp α) (traceMap hp β) := by rfl

/-- Law of cosines for the central angle in terms of the normalized distance $\mathfrak{d}_{p, N}$
when $\alpha \ne 0$, $\beta \ne 0$, and $N \ge 1$. -/
theorem cos_centralAngle_eq_normalizedDist {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N)
    {α β : cyclotomicSubfield p} (hα : α ≠ 0) (hβ : β ≠ 0) :
    Real.cos (centralAngle hp α β) =
      ((normalizedDist hp N 0 α) ^ 2 + (normalizedDist hp N 0 β) ^ 2 -
        (normalizedDist hp N α β) ^ 2) /
      (2 * normalizedDist hp N 0 α * normalizedDist hp N 0 β) := by
  have hlaw :=
    InnerProductGeometry.norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle
      (traceMap hp β) (traceMap hp α)
  rw [InnerProductGeometry.angle_comm,
    show ‖traceMap hp β - traceMap hp α‖ = cyclotomicDist hp α β by
      rw [← traceMap_sub, cyclotomicDist_def, cyclotomicNorm_def],
    show ‖traceMap hp α‖ = cyclotomicDist hp 0 α by
      rw [cyclotomicDist_zero_left, cyclotomicNorm_def],
    show ‖traceMap hp β‖ = cyclotomicDist hp 0 β by
      rw [cyclotomicDist_zero_left, cyclotomicNorm_def]] at hlaw
  have hda : cyclotomicDist hp 0 α ≠ 0 := by
    rw [cyclotomicDist_zero_left, ne_eq, cyclotomicNorm_eq_zero_iff]; exact hα
  have hdb : cyclotomicDist hp 0 β ≠ 0 := by
    rw [cyclotomicDist_zero_left, ne_eq, cyclotomicNorm_eq_zero_iff]; exact hβ
  have hD : 2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1) ≠ 0 := (diam_denom_pos hp hN).ne'
  have hcos : Real.cos (centralAngle hp α β) =
      ((cyclotomicDist hp 0 α) ^ 2 + (cyclotomicDist hp 0 β) ^ 2 -
        (cyclotomicDist hp α β) ^ 2) / (2 * cyclotomicDist hp 0 α * cyclotomicDist hp 0 β) := by
    unfold centralAngle; rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hda) hdb)]; linarith
  rw [hcos]
  set D := 2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1)
  have hnorm : ∀ x y, normalizedDist hp N x y = cyclotomicDist hp x y / D := fun _ _ ↦ rfl
  rw [hnorm, hnorm, hnorm]; field_simp [hD, hda, hdb]

/-- The cosine of the central angle has absolute value at most $1$. -/
theorem abs_cos_centralAngle_le_one {p : ℕ} (hp : p.Prime) (α β : cyclotomicSubfield p) :
    |Real.cos (centralAngle hp α β)| ≤ 1 :=
  Real.abs_cos_le_one _

/-- The angle $\widehat{\beta \alpha \gamma}$ at vertex $\alpha$ between $\beta$ and $\gamma$,
defined via the trace embedding $\psi$. -/
noncomputable def triangleAngle {p : ℕ} (hp : p.Prime) (α β γ : cyclotomicSubfield p) : ℝ :=
  InnerProductGeometry.angle (traceMap hp β - traceMap hp α) (traceMap hp γ - traceMap hp α)

/-- Definitional unfolding of `triangleAngle`. -/
theorem triangleAngle_def {p : ℕ} (hp : p.Prime) (α β γ : cyclotomicSubfield p) :
    triangleAngle hp α β γ =
      InnerProductGeometry.angle (traceMap hp β - traceMap hp α)
        (traceMap hp γ - traceMap hp α) := by rfl

@[simp]
theorem triangleAngle_zero_left {p : ℕ} (hp : p.Prime) (β γ : cyclotomicSubfield p) :
    triangleAngle hp 0 β γ = centralAngle hp β γ := by
  simp [triangleAngle, centralAngle]

/-- Law of cosines for `triangleAngle` in terms of the normalized distance $\mathfrak{d}_{p, N}$
when $\beta \ne \alpha$, $\gamma \ne \alpha$, and $N \ge 1$. -/
theorem cos_triangleAngle_eq_normalizedDist {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N)
    {α β γ : cyclotomicSubfield p} (hβ : β ≠ α) (hγ : γ ≠ α) :
    Real.cos (triangleAngle hp α β γ) =
      ((normalizedDist hp N α β) ^ 2 + (normalizedDist hp N α γ) ^ 2 -
        (normalizedDist hp N β γ) ^ 2) /
      (2 * normalizedDist hp N α β * normalizedDist hp N α γ) := by
  have hlaw :=
    InnerProductGeometry.norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle
      (traceMap hp γ - traceMap hp α) (traceMap hp β - traceMap hp α)
  have hsub : (traceMap hp γ - traceMap hp α) - (traceMap hp β - traceMap hp α) =
      traceMap hp (γ - β) := by
    rw [traceMap_sub]; abel
  rw [InnerProductGeometry.angle_comm, hsub,
    show ‖traceMap hp (γ - β)‖ = cyclotomicDist hp β γ by
      rw [cyclotomicDist_def, cyclotomicNorm_def],
    show ‖traceMap hp β - traceMap hp α‖ = cyclotomicDist hp α β by
      rw [← traceMap_sub, cyclotomicDist_def, cyclotomicNorm_def],
    show ‖traceMap hp γ - traceMap hp α‖ = cyclotomicDist hp α γ by
      rw [← traceMap_sub, cyclotomicDist_def, cyclotomicNorm_def]] at hlaw
  have hdb : cyclotomicDist hp α β ≠ 0 := by
    rw [ne_eq, cyclotomicDist_eq_zero_iff]; exact hβ.symm
  have hdc : cyclotomicDist hp α γ ≠ 0 := by
    rw [ne_eq, cyclotomicDist_eq_zero_iff]; exact hγ.symm
  have hD : 2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1) ≠ 0 := (diam_denom_pos hp hN).ne'
  have hcos : Real.cos (triangleAngle hp α β γ) =
      ((cyclotomicDist hp α β) ^ 2 + (cyclotomicDist hp α γ) ^ 2 -
        (cyclotomicDist hp β γ) ^ 2) / (2 * cyclotomicDist hp α β * cyclotomicDist hp α γ) := by
    unfold triangleAngle; rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hdb) hdc)]; linarith
  rw [hcos]
  set D := 2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1)
  have hnorm : ∀ x y, normalizedDist hp N x y = cyclotomicDist hp x y / D := fun _ _ ↦ rfl
  rw [hnorm, hnorm, hnorm]; field_simp [hD, hdb, hdc]

end Papers.arxiv_2410_14473
