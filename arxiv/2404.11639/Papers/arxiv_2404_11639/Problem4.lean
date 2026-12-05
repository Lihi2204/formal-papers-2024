module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Report on the 49th Annual
   United States of America Mathematical Olympiad", arXiv:2404.11639 (v1),
   https://arxiv.org/abs/2404.11639v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Farey.Neighbors
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Triangle
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximum Number of Unimodular Pairs Among Nonnegative Integer Points

Suppose that $(a_1, b_1), (a_2, b_2), \dots, (a_n, b_n)$ are $n \ge 2$ distinct ordered pairs of
nonnegative integers, and let $N$ denote the number of pairs of indices $(i, j)$ with
$1 \le i < j \le n$ satisfying $|a_i b_j - a_j b_i| = 1$. Following Béla Bajnok's report on the
49th Annual United States of America Mathematical Olympiad (`arXiv:2404.11639v1`), this module
proves under standard Lean axioms that the largest possible value of $N$ is $2n - 3$ for every
$n \ge 2$, and in particular $197$ when $n = 100$.

Both solutions from the source report are formalized in full:

* **First Solution (Shoelace area and coordinate-sum induction)**: two points $P_i = (a_i, b_i)$
  and $P_j = (a_j, b_j)$ are *enchanted* (`AreEnchanted`) if $|a_i b_j - a_j b_i| = 1$, which by
  the Shoelace Formula is equivalent to triangle $O P_i P_j$ in $\mathbb{R}^2$ having Euclidean
  area $1 / 2$. Choosing $P_n$ to maximize $a_i + b_i$, at most two other points can be enchanted
  with $P_n$ because two points with equal signed determinant $a_i b_n - a_n b_i \in \{\pm 1\}$
  differ by a nonzero integer multiple of $(a_n, b_n)$. The extremal value $2n - 3$ is achieved by
  $P_1 = (0, 1), P_2 = (1, 2), \dots, P_n = (1, n)$.
* **Second Solution (Farey sequences and mediant insertion)**: using consecutive Farey fractions
  from `PaperLib.NumberTheory.Farey.Neighbors` (`Rat.fareyFinset`, `Rat.IsConsecutiveFarey`,
  `Rat.AreFareyNeighbors`, and `Rat.mediant`), a point $P_n = (a_n, b_n)$ maximizing
  $\max(a_i, b_i)$ with $a_n \le b_n$ and $b_n \ge 2$ is enchanted only with points satisfying
  $a_i \le b_i$, $b_i \ne 0$, $\gcd(a_i, b_i) = \gcd(a_n, b_n) = 1$, and consecutive adjacency of
  $a_i / b_i$ and $a_n / b_n$ in $\mathcal{F}(b_n)$, yielding at most two neighbors by uniqueness
  of the immediate Farey predecessor and successor. Conversely, iterated mediant insertion
  $(a + a', b + b')$ starting from any unimodular or consecutive Farey pair produces $n$ distinct
  points with $2n - 3$ enchanted pairs.

## Main declarations

* `Papers.arxiv_2404_11639.AreEnchanted`: unimodular relation $|a_1 b_2 - a_2 b_1| = 1$ on
  $\mathbb{N} \times \mathbb{N}$, with `areEnchanted_def`, `areEnchanted_iff`, symmetry,
  irreflexivity, decidability, and coprimality lemmas.
* `Papers.arxiv_2404_11639.natPairPoint`, `Papers.arxiv_2404_11639.volume_originTriangle`,
  `Papers.arxiv_2404_11639.origin_triangle_volume_eq_half_iff_areEnchanted`,
  `Papers.arxiv_2404_11639.areEnchanted_iff_exists_origin_triangle_volume_eq_half`: planar
  Shoelace equivalence with `(triangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))).volume`
  equal to $1 / 2$.
* `Papers.arxiv_2404_11639.enchantedOrderedPairCount`,
  `Papers.arxiv_2404_11639.enchantedOneIndexedCount`,
  `Papers.arxiv_2404_11639.enchantedFinsetCount`: enchanted-pair counts on `Fin n`-indexed
  tuples, $1$-indexed sequences on `Icc 1 n`, and finite sets `Finset (ℕ × ℕ)`, with equivalence
  theorems connecting all three representations.
* `Papers.arxiv_2404_11639.firstSolutionTuple`,
  `Papers.arxiv_2404_11639.enchantedOrderedPairCount_firstSolutionTuple`,
  `Papers.arxiv_2404_11639.card_filter_areEnchanted_le_two_of_max_sum`,
  `Papers.arxiv_2404_11639.enchantedFinsetCount_le`: First Solution witness and upper bound.
* `Papers.arxiv_2404_11639.unitBoxQuadruple`,
  `Papers.arxiv_2404_11639.two_le_max_of_five_le_card`,
  `Papers.arxiv_2404_11639.isConsecutiveFarey_or_symm_of_areEnchanted`,
  `Papers.arxiv_2404_11639.card_filter_areEnchanted_le_two_of_farey`,
  `Papers.arxiv_2404_11639.enchantedFinsetCount_le_farey`: $n = 4$ unit-box boundary witness,
  sharp $n \ge 5$ threshold for $b_n \ge 2$, and standalone Second Solution Farey upper bound.
* `Papers.arxiv_2404_11639.pairMediant`, `Papers.arxiv_2404_11639.iteratedMediantTuple`,
  `Papers.arxiv_2404_11639.enchantedOrderedPairCount_iteratedMediantTuple`,
  `Papers.arxiv_2404_11639.exists_mediant_construction_of_isConsecutiveFarey`: Second Solution
  mediant insertion construction.
* `Papers.arxiv_2404_11639.isGreatest_enchantedOrderedPairCount_100`,
  `Papers.arxiv_2404_11639.isGreatest_enchantedOneIndexedCount_100`,
  `Papers.arxiv_2404_11639.isGreatest_enchantedOrderedPairCount`,
  `Papers.arxiv_2404_11639.isGreatest_enchantedFinsetCount`: main extremal theorems for $n = 100$
  (maximum $197$) and general $n \ge 2$ (maximum $2n - 3$).

## Source correspondence

* Problem statement: `USAMO2020toMathMag.tex`, lines 150–153
  (`arXiv:2404.11639v1`, Problem 4) — `enchantedOneIndexedCount`, `enchantedOrderedPairCount`,
  `isGreatest_enchantedOneIndexedCount_100`, `isGreatest_enchantedOrderedPairCount_100`.
* First Solution: lines 157–162 — `AreEnchanted`, `volume_originTriangle`,
  `areEnchanted_iff_exists_origin_triangle_volume_eq_half`, `firstSolutionTuple`,
  `enchantedOrderedPairCount_firstSolutionTuple`, `card_filter_areEnchanted_le_two_of_max_sum`,
  `enchantedFinsetCount_le`, `isGreatest_enchantedOrderedPairCount`,
  `isGreatest_enchantedFinsetCount`.
* Second Solution: lines 166–177 — `unitBoxQuadruple`, `two_le_max_of_five_le_card`,
  `fst_le_snd_of_areEnchanted`, `snd_ne_zero_of_areEnchanted`,
  `isConsecutiveFarey_or_symm_of_areEnchanted`, `card_filter_areEnchanted_le_two_of_farey`,
  `enchantedFinsetCount_le_farey`, `pairMediant`, `iteratedMediantTuple`,
  `enchantedOrderedPairCount_iteratedMediantTuple`,
  `exists_mediant_construction_of_isConsecutiveFarey`.

## Formalization Notes

* Minor base-case threshold note in Second Solution (`USAMO2020toMathMag.tex`, line 170,
  `arXiv:2404.11639v1`): after setting $n \ge 4$ and arranging $\max(a_n, b_n) \ge \max(a_i, b_i)$
  with $a_n \le b_n$, line 170 remarks that $b_n \ge 2$ because $b_n = 1$ can only occur for
  $n \le 3$. Since $(0, 0)$ is a valid pair of nonnegative integers, the four distinct pairs in
  $\{0, 1\}^2 = \{(0, 0), (1, 0), (1, 1), (0, 1)\}$ (`unitBoxQuadruple`) satisfy
  $\max(a_i, b_i) \le 1$ and $a_4 \le b_4$ at $P_4 = (0, 1)$ with $n = 4$ and $b_4 = 1$ (where
  $P_2 = (1, 0)$ is enchanted with $P_4$ despite $a_2 > b_2$ and $b_2 = 0$). The inequality
  $b_n \ge 2$ holds unconditionally for $n \ge 5$ (`two_le_max_of_five_le_card`), while at $n = 4$
  any configuration with $b_n \le 1$ is contained in $\{0, 1\}^2$ and has $3 \le 5 = 2 \cdot 4 - 3$
  enchanted pairs, so the Second Solution's upper bound `enchantedFinsetCount_le_farey` remains
  valid for all $n \ge 2$.
-/

public section

open EuclideanGeometry
open scoped EuclideanGeometry Real RealInnerProductSpace

namespace Papers.arxiv_2404_11639

/-! ### Signed Determinant, Enchanted Pairs, and Planar Shoelace Area -/

/-- Signed integer determinant $a_1 b_2 - a_2 b_1$ of two nonnegative integer pairs
$p = (a_1, b_1)$ and $q = (a_2, b_2)$. -/
def pairDet (p q : ℕ × ℕ) : ℤ :=
  (p.1 : ℤ) * (q.2 : ℤ) - (q.1 : ℤ) * (p.2 : ℤ)

/-- Definitional unfolding of `pairDet`. -/
lemma pairDet_def (p q : ℕ × ℕ) :
    pairDet p q = (p.1 : ℤ) * (q.2 : ℤ) - (q.1 : ℤ) * (p.2 : ℤ) := by rfl

@[simp, grind =]
lemma pairDet_apply (a₁ b₁ a₂ b₂ : ℕ) :
    pairDet (a₁, b₁) (a₂, b₂) = (a₁ : ℤ) * (b₂ : ℤ) - (a₂ : ℤ) * (b₁ : ℤ) := by rfl

@[simp, grind =]
lemma pairDet_self (p : ℕ × ℕ) : pairDet p p = 0 := by simp [pairDet_def]

private lemma pairDet_comm (p q : ℕ × ℕ) : pairDet q p = -pairDet p q := by
  simp only [pairDet_def]; ring

private lemma pairDet_prodSwap (p q : ℕ × ℕ) : pairDet p.swap q.swap = -pairDet p q := by
  simp only [pairDet_def, Prod.fst_swap, Prod.snd_swap]; ring

/-- Two ordered pairs of nonnegative integers $p = (a_1, b_1)$ and $q = (a_2, b_2)$ are
*enchanted* if $|a_1 b_2 - a_2 b_1| = 1$. -/
def AreEnchanted (p q : ℕ × ℕ) : Prop :=
  |(p.1 : ℤ) * (q.2 : ℤ) - (q.1 : ℤ) * (p.2 : ℤ)| = 1

/-- Definitional unfolding of `AreEnchanted`. -/
lemma areEnchanted_def (p q : ℕ × ℕ) :
    AreEnchanted p q = (|(p.1 : ℤ) * (q.2 : ℤ) - (q.1 : ℤ) * (p.2 : ℤ)| = 1) := by rfl

@[simp, grind =]
lemma areEnchanted_iff {p q : ℕ × ℕ} :
    AreEnchanted p q ↔ |(p.1 : ℤ) * (q.2 : ℤ) - (q.1 : ℤ) * (p.2 : ℤ)| = 1 := by rfl

/-- Characterization of `AreEnchanted` via `pairDet`. -/
lemma areEnchanted_iff_pairDet {p q : ℕ × ℕ} :
    AreEnchanted p q ↔ |pairDet p q| = 1 := by rfl

/-- Characterization of `AreEnchanted` as `pairDet p q = 1 ∨ pairDet p q = -1`. -/
lemma areEnchanted_iff_pairDet_eq {p q : ℕ × ℕ} :
    AreEnchanted p q ↔ pairDet p q = 1 ∨ pairDet p q = -1 := by
  rw [areEnchanted_iff_pairDet, abs_eq (zero_le_one' ℤ)]

/-- Decidability instance for `AreEnchanted`. -/
instance instDecidableAreEnchanted (p q : ℕ × ℕ) : Decidable (AreEnchanted p q) :=
  decidable_of_iff (|(p.1 : ℤ) * (q.2 : ℤ) - (q.1 : ℤ) * (p.2 : ℤ)| = 1) areEnchanted_iff.symm

/-- Symmetry of `AreEnchanted`. -/
lemma AreEnchanted.symm {p q : ℕ × ℕ} (h : AreEnchanted p q) : AreEnchanted q p := by
  rw [areEnchanted_iff_pairDet, pairDet_comm, abs_neg]; exact h

/-- Commutativity equivalence for `AreEnchanted`. -/
lemma areEnchanted_comm {p q : ℕ × ℕ} : AreEnchanted p q ↔ AreEnchanted q p :=
  ⟨AreEnchanted.symm, AreEnchanted.symm⟩

/-- Irreflexivity of `AreEnchanted`: no pair is enchanted with itself. -/
lemma not_areEnchanted_self (p : ℕ × ℕ) : ¬ AreEnchanted p p := by simp [areEnchanted_iff]

/-- Enchanted pairs are distinct. -/
lemma AreEnchanted.ne {p q : ℕ × ℕ} (h : AreEnchanted p q) : p ≠ q := by
  rintro rfl; exact not_areEnchanted_self p h

/-- Reflection $(a, b) \mapsto (b, a)$ across the line $y = x$ preserves `AreEnchanted`. -/
@[grind =]
lemma areEnchanted_prodSwap_iff {p q : ℕ × ℕ} :
    AreEnchanted p.swap q.swap ↔ AreEnchanted p q := by
  rw [areEnchanted_iff_pairDet, areEnchanted_iff_pairDet, pairDet_prodSwap, abs_neg]

/-- The origin $(0, 0)$ is never enchanted with any pair on the right. -/
lemma not_areEnchanted_zero_left (q : ℕ × ℕ) : ¬ AreEnchanted (0, 0) q := by
  simp [areEnchanted_iff]

/-- No pair is enchanted with the origin $(0, 0)$ on the right. -/
lemma not_areEnchanted_zero_right (p : ℕ × ℕ) : ¬ AreEnchanted p (0, 0) := by
  simp [areEnchanted_iff]

private lemma AreEnchanted.ne_zero_left {p q : ℕ × ℕ} (h : AreEnchanted p q) : p ≠ (0, 0) := by
  rintro rfl; exact not_areEnchanted_zero_left q h

private lemma AreEnchanted.one_le_sum_left {p q : ℕ × ℕ} (h : AreEnchanted p q) :
    1 ≤ p.1 + p.2 := by
  rcases p with ⟨_ | a, _ | b⟩
  · exact absurd rfl h.ne_zero_left
  all_goals omega

private lemma AreEnchanted.isCoprime_left {p q : ℕ × ℕ} (h : AreEnchanted p q) :
    IsCoprime (p.1 : ℤ) (p.2 : ℤ) := by
  rcases areEnchanted_iff_pairDet_eq.mp h with hdet | hdet
  · exact ⟨q.2, -(q.1 : ℤ), by rw [pairDet_def] at hdet; linear_combination hdet⟩
  · exact ⟨-(q.2 : ℤ), q.1, by rw [pairDet_def] at hdet; linear_combination -hdet⟩

/-- If `AreEnchanted p q`, then the coordinates of `p` are relatively prime. -/
lemma AreEnchanted.coprime_left {p q : ℕ × ℕ} (h : AreEnchanted p q) :
    Nat.Coprime p.1 p.2 := by
  rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_natCast_natCast]
  exact Int.isCoprime_iff_gcd_eq_one.mp h.isCoprime_left

/-- If `AreEnchanted p q`, then the coordinates of `q` are relatively prime. -/
lemma AreEnchanted.coprime_right {p q : ℕ × ℕ} (h : AreEnchanted p q) :
    Nat.Coprime q.1 q.2 :=
  h.symm.coprime_left

/-- Canonical planar embedding sending $(a, b) \in \mathbb{N} \times \mathbb{N}$ to
$(a, b) \in \mathbb{R}^2 = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 2)$. -/
noncomputable def natPairPoint (p : ℕ × ℕ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(p.1 : ℝ), (p.2 : ℝ)]

/-- Definitional unfolding of `natPairPoint`. -/
lemma natPairPoint_def (p : ℕ × ℕ) :
    natPairPoint p = !₂[(p.1 : ℝ), (p.2 : ℝ)] := by rfl

@[simp, grind =]
lemma natPairPoint_apply_zero (p : ℕ × ℕ) : natPairPoint p 0 = (p.1 : ℝ) := by rfl

@[simp, grind =]
lemma natPairPoint_apply_one (p : ℕ × ℕ) : natPairPoint p 1 = (p.2 : ℝ) := by rfl

@[simp]
lemma natPairPoint_zero : natPairPoint (0, 0) = 0 := by
  ext i; fin_cases i <;> simp [natPairPoint_def]

private lemma inner_euclideanSpace_two (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_euclideanSpace_two (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclideanSpace_two]; ring

private lemma affineIndependent_origin_iff_det_ne_zero (u v : EuclideanSpace ℝ (Fin 2)) :
    AffineIndependent ℝ ![(0 : EuclideanSpace ℝ (Fin 2)), u, v] ↔
      u 0 * v 1 - v 0 * u 1 ≠ 0 := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  let i₁ : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
  let i₂ : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
  let g : {x : Fin 3 // x ≠ 0} → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ ![(0 : EuclideanSpace ℝ (Fin 2)), u, v] i -ᵥ
      ![(0 : EuclideanSpace ℝ (Fin 2)), u, v] 0
  have hsum : ∀ c : {x : Fin 3 // x ≠ 0} → ℝ, ∑ i, c i • g i = c i₁ • u + c i₂ • v := by
    intro c
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i₁, i₂} := by
      ext ⟨x, hx⟩; fin_cases x <;> simp [i₁, i₂] at hx ⊢
    rw [huniv, Finset.sum_pair (by decide)]; simp [g, i₁, i₂]
  constructor
  · intro hli hdet
    have hu0 : u 0 = 0 := by
      have hc : ∑ i, (if i = i₁ then -v 0 else u 0) • g i = 0 := by
        rw [hsum]; ext j; fin_cases j <;> simp [i₁, i₂] <;> linarith
      simpa [i₁, i₂] using hli (fun i ↦ if i = i₁ then -v 0 else u 0) hc i₂
    have hu1 : u 1 = 0 := by
      have hc : ∑ i, (if i = i₁ then -v 1 else u 1) • g i = 0 := by
        rw [hsum]; ext j; fin_cases j <;> simp [i₁, i₂] <;> linarith
      simpa [i₁, i₂] using hli (fun i ↦ if i = i₁ then -v 1 else u 1) hc i₂
    have hc : ∑ i, (if i = i₁ then (1 : ℝ) else 0) • g i = 0 := by
      rw [hsum]; ext j; fin_cases j <;> simp [i₁, i₂, hu0, hu1]
    have h10 : (1 : ℝ) = 0 := by
      simpa [i₁, i₂] using hli (fun i ↦ if i = i₁ then (1 : ℝ) else 0) hc i₁
    exact one_ne_zero h10
  · intro hdet c hc ⟨x, hx⟩
    rw [hsum] at hc
    have hc0 : c i₁ * u 0 + c i₂ * v 0 = 0 := by
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hc
    have hc1 : c i₁ * u 1 + c i₂ * v 1 = 0 := by
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hc
    have hc₁_zero : c i₁ = 0 :=
      mul_right_cancel₀ hdet (by linear_combination v 1 * hc0 - v 0 * hc1)
    have hc₂_zero : c i₂ = 0 :=
      mul_right_cancel₀ hdet (by linear_combination u 0 * hc1 - u 1 * hc0)
    fin_cases x
    · exact absurd rfl hx
    · exact hc₁_zero
    · exact hc₂_zero

/-- The origin and two lattice points `natPairPoint p`, `natPairPoint q` in $\mathbb{R}^2$ are
affinely independent if and only if `pairDet p q ≠ 0`. -/
theorem affineIndependent_origin_natPairPoint_iff {p q : ℕ × ℕ} :
    AffineIndependent ℝ ![(0 : EuclideanSpace ℝ (Fin 2)), natPairPoint p, natPairPoint q] ↔
      pairDet p q ≠ 0 := by
  rw [affineIndependent_origin_iff_det_ne_zero, natPairPoint_apply_zero, natPairPoint_apply_one,
    natPairPoint_apply_zero, natPairPoint_apply_one]
  have hcast : ((pairDet p q : ℤ) : ℝ) = (p.1 : ℝ) * (q.2 : ℝ) - (q.1 : ℝ) * (p.2 : ℝ) := by
    rw [pairDet_def]; push_cast; rfl
  rw [← hcast]
  exact Int.cast_ne_zero (α := ℝ)

private lemma volume_origin_euclidean_triangle {u v : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![(0 : EuclideanSpace ℝ (Fin 2)), u, v]) :
    (⟨![0, u, v], h⟩ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))).volume =
      |u 0 * v 1 - v 0 * u 1| / 2 := by
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![0, u, v], h⟩
  have hdet_ne : u 0 * v 1 - v 0 * u 1 ≠ 0 :=
    (affineIndependent_origin_iff_det_ne_zero u v).mp h
  have hu_ne : u ≠ 0 := fun hu ↦ hdet_ne (by simp [hu])
  have hv_ne : v ≠ 0 := fun hv ↦ hdet_ne (by simp [hv])
  have hvol := t.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2)
    (by decide) (by decide) (by decide)
  change t.volume = 2⁻¹ * dist u 0 * dist 0 v * Real.sin (∠ u 0 v) at hvol
  rw [dist_zero_right, dist_zero_left] at hvol
  have hang : ∠ u (0 : EuclideanSpace ℝ (Fin 2)) v = InnerProductGeometry.angle u v := by
    simp [EuclideanGeometry.angle]
  rw [hang] at hvol
  have hsin_nn : 0 ≤ Real.sin (InnerProductGeometry.angle u v) :=
    InnerProductGeometry.sin_angle_nonneg u v
  have hlhs_nn : 0 ≤ ‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v) := by positivity
  have hcos : ‖u‖ * ‖v‖ * Real.cos (InnerProductGeometry.angle u v) = ⟪u, v⟫ := by
    rw [InnerProductGeometry.cos_angle]
    exact mul_div_cancel₀ ⟪u, v⟫
      (mul_ne_zero (norm_ne_zero_iff.mpr hu_ne) (norm_ne_zero_iff.mpr hv_ne))
  have hsq : (‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v)) ^ 2 =
      |u 0 * v 1 - v 0 * u 1| ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle u v)
    calc
      (‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v)) ^ 2
        = ‖u‖ ^ 2 * ‖v‖ ^ 2 * (1 - Real.cos (InnerProductGeometry.angle u v) ^ 2) := by
          linear_combination ‖u‖ ^ 2 * ‖v‖ ^ 2 * hsc
      _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (‖u‖ * ‖v‖ * Real.cos (InnerProductGeometry.angle u v)) ^ 2 := by
          ring
      _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by rw [hcos]
      _ = (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) - (u 0 * v 0 + u 1 * v 1) ^ 2 := by
          rw [norm_sq_euclideanSpace_two u, norm_sq_euclideanSpace_two v,
            inner_euclideanSpace_two u v]
      _ = |u 0 * v 1 - v 0 * u 1| ^ 2 := by rw [sq_abs]; ring
  have hprod : ‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v) =
      |u 0 * v 1 - v 0 * u 1| :=
    (sq_eq_sq₀ hlhs_nn (abs_nonneg _)).mp hsq
  change t.volume = |u 0 * v 1 - v 0 * u 1| / 2
  rw [hvol]
  linear_combination 2⁻¹ * hprod

/-- Shoelace area formula for triangle $O P Q$ in $\mathbb{R}^2$ with vertices at the origin
$(0, 0)$ and lattice points `natPairPoint p`, `natPairPoint q`. -/
theorem volume_originTriangle {p q : ℕ × ℕ}
    (h : AffineIndependent ℝ ![(0 : EuclideanSpace ℝ (Fin 2)), natPairPoint p, natPairPoint q]) :
    (⟨![0, natPairPoint p, natPairPoint q], h⟩ :
      Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))).volume =
      |(p.1 : ℝ) * (q.2 : ℝ) - (q.1 : ℝ) * (p.2 : ℝ)| / 2 :=
  volume_origin_euclidean_triangle h

/-- Any enchanted pair $(p, q)$ spans a non-degenerate triangle with the origin in
$\mathbb{R}^2$. -/
lemma AreEnchanted.affineIndependent_origin_natPairPoint {p q : ℕ × ℕ} (h : AreEnchanted p q) :
    AffineIndependent ℝ ![(0 : EuclideanSpace ℝ (Fin 2)), natPairPoint p, natPairPoint q] := by
  rw [affineIndependent_origin_natPairPoint_iff]
  intro h0
  rw [areEnchanted_iff_pairDet, h0, abs_zero] at h
  exact zero_ne_one h

/-- Shoelace equivalence for a non-degenerate triangle $O P Q$: its Euclidean area equals $1 / 2$
if and only if $p$ and $q$ are enchanted. -/
theorem origin_triangle_volume_eq_half_iff_areEnchanted {p q : ℕ × ℕ}
    (h : AffineIndependent ℝ ![(0 : EuclideanSpace ℝ (Fin 2)), natPairPoint p, natPairPoint q]) :
    (⟨![0, natPairPoint p, natPairPoint q], h⟩ :
      Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))).volume = 1 / 2 ↔
      AreEnchanted p q := by
  rw [volume_originTriangle h, areEnchanted_iff]
  have hcast : (|(p.1 : ℤ) * (q.2 : ℤ) - (q.1 : ℤ) * (p.2 : ℤ)| : ℝ) =
      |(p.1 : ℝ) * (q.2 : ℝ) - (q.1 : ℝ) * (p.2 : ℝ)| := by push_cast; rfl
  rw [← hcast]
  constructor
  · intro hvol
    have habs : (|(p.1 : ℤ) * (q.2 : ℤ) - (q.1 : ℤ) * (p.2 : ℤ)| : ℝ) = 1 := by linarith
    exact_mod_cast habs
  · intro henc
    have habs : (|(p.1 : ℤ) * (q.2 : ℤ) - (q.1 : ℤ) * (p.2 : ℤ)| : ℝ) = 1 := by
      exact_mod_cast henc
    linarith

/-- Geometric Shoelace characterization of `AreEnchanted`: two nonnegative integer points $p$ and
$q$ are enchanted if and only if $(0, 0)$, `natPairPoint p`, and `natPairPoint q` form a
non-degenerate triangle in $\mathbb{R}^2$ of area $1 / 2$. -/
theorem areEnchanted_iff_exists_origin_triangle_volume_eq_half {p q : ℕ × ℕ} :
    AreEnchanted p q ↔
      ∃ h : AffineIndependent ℝ ![(0 : EuclideanSpace ℝ (Fin 2)),
        natPairPoint p, natPairPoint q],
        (⟨![0, natPairPoint p, natPairPoint q], h⟩ :
          Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))).volume = 1 / 2 :=
  ⟨fun h ↦ ⟨h.affineIndependent_origin_natPairPoint,
    (origin_triangle_volume_eq_half_iff_areEnchanted
      h.affineIndependent_origin_natPairPoint).mpr h⟩,
   fun ⟨h, hvol⟩ ↦ (origin_triangle_volume_eq_half_iff_areEnchanted h).mp hvol⟩

/-! ### Enchanted Pair Counting Formulations and Equivalences -/

/-- Number of enchanted index pairs $(i, j)$ with $i < j$ for a `Fin n`-indexed family
$P : \mathrm{Fin}\ n \to \mathbb{N} \times \mathbb{N}$. -/
def enchantedOrderedPairCount {n : ℕ} (P : Fin n → ℕ × ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun ij ↦
    ij.1 < ij.2 ∧ AreEnchanted (P ij.1) (P ij.2)).card

/-- Definitional unfolding of `enchantedOrderedPairCount`. -/
lemma enchantedOrderedPairCount_def {n : ℕ} (P : Fin n → ℕ × ℕ) :
    enchantedOrderedPairCount P =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun ij ↦
        ij.1 < ij.2 ∧ AreEnchanted (P ij.1) (P ij.2)).card := by rfl

/-- Number of enchanted integer index pairs $(i, j)$ satisfying $1 \le i < j \le n$ for a
$1$-indexed sequence $P : \mathbb{N} \to \mathbb{N} \times \mathbb{N}$. -/
def enchantedOneIndexedCount (n : ℕ) (P : ℕ → ℕ × ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun ij ↦
    ij.1 < ij.2 ∧ AreEnchanted (P ij.1) (P ij.2)).card

/-- Definitional unfolding of `enchantedOneIndexedCount`. -/
lemma enchantedOneIndexedCount_def (n : ℕ) (P : ℕ → ℕ × ℕ) :
    enchantedOneIndexedCount n P =
      ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun ij ↦
        ij.1 < ij.2 ∧ AreEnchanted (P ij.1) (P ij.2)).card := by rfl

/-- Number of unordered enchanted pairs in a finite set $S \subseteq \mathbb{N} \times \mathbb{N}$,
counted via their unique lexicographically increasing representatives `toLex p < toLex q`. -/
def enchantedFinsetCount (S : Finset (ℕ × ℕ)) : ℕ :=
  ((S ×ˢ S).filter fun pq ↦ toLex pq.1 < toLex pq.2 ∧ AreEnchanted pq.1 pq.2).card

/-- Definitional unfolding of `enchantedFinsetCount`. -/
lemma enchantedFinsetCount_def (S : Finset (ℕ × ℕ)) :
    enchantedFinsetCount S =
      ((S ×ˢ S).filter fun pq ↦ toLex pq.1 < toLex pq.2 ∧ AreEnchanted pq.1 pq.2).card := by rfl

@[simp, grind =]
lemma enchantedFinsetCount_empty : enchantedFinsetCount ∅ = 0 := by
  simp [enchantedFinsetCount_def]

@[simp, grind =]
lemma enchantedFinsetCount_singleton (p : ℕ × ℕ) : enchantedFinsetCount {p} = 0 := by
  simp [enchantedFinsetCount_def]

private lemma enchantedFinsetCount_mono {S T : Finset (ℕ × ℕ)} (h : S ⊆ T) :
    enchantedFinsetCount S ≤ enchantedFinsetCount T := by
  rw [enchantedFinsetCount_def, enchantedFinsetCount_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product h h))

private lemma two_mul_card_filter_product_lt {α β : Type*} [LinearOrder β]
    (A : Finset α) {key : α → β} (hkey : Function.Injective key) (P : α → ℕ × ℕ) :
    2 * ((A ×ˢ A).filter fun ab ↦ key ab.1 < key ab.2 ∧ AreEnchanted (P ab.1) (P ab.2)).card =
      ((A ×ˢ A).filter fun ab ↦ AreEnchanted (P ab.1) (P ab.2)).card := by
  let L := (A ×ˢ A).filter fun ab ↦ key ab.1 < key ab.2 ∧ AreEnchanted (P ab.1) (P ab.2)
  let R := (A ×ˢ A).filter fun ab ↦ key ab.2 < key ab.1 ∧ AreEnchanted (P ab.1) (P ab.2)
  let D := (A ×ˢ A).filter fun ab ↦ AreEnchanted (P ab.1) (P ab.2)
  classical
  have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun _ hL hR ↦
    lt_asymm (Finset.mem_filter.mp hL).2.1 (Finset.mem_filter.mp hR).2.1
  have hunion : L ∪ R = D := by
    ext ⟨a, b⟩; simp only [L, R, D, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    refine ⟨by rintro (⟨h, _, he⟩ | ⟨h, _, he⟩) <;> exact ⟨h, he⟩, fun ⟨h, he⟩ ↦ ?_⟩
    rcases lt_trichotomy (key a) (key b) with hlt | heq | hgt
    · exact Or.inl ⟨h, hlt, he⟩
    · exact absurd (hkey heq ▸ he) (not_areEnchanted_self _)
    · exact Or.inr ⟨h, hgt, he⟩
  have hswap : R.card = L.card := Finset.card_bij (fun ab _ ↦ ab.swap)
    (fun ⟨a, b⟩ h ↦ by
      rcases Finset.mem_filter.mp h with ⟨hm, hlt, he⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (Finset.mem_product.mp hm).symm,
        hlt, he.symm⟩)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
    (fun ⟨a, b⟩ h ↦ by
      rcases Finset.mem_filter.mp h with ⟨hm, hlt, he⟩
      exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (Finset.mem_product.mp hm).symm,
        hlt, he.symm⟩, rfl⟩)
  change 2 * L.card = D.card
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hswap, two_mul]

private lemma two_mul_enchantedFinsetCount (S : Finset (ℕ × ℕ)) :
    2 * enchantedFinsetCount S = ((S ×ˢ S).filter fun pq ↦ AreEnchanted pq.1 pq.2).card :=
  two_mul_card_filter_product_lt S toLex.injective id

private lemma two_mul_enchantedOrderedPairCount {n : ℕ} (P : Fin n → ℕ × ℕ) :
    2 * enchantedOrderedPairCount P =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun ij ↦
        AreEnchanted (P ij.1) (P ij.2)).card := by
  simpa [enchantedOrderedPairCount_def] using
    two_mul_card_filter_product_lt (Finset.univ : Finset (Fin n)) Function.injective_id P

/-- Inserting a fresh point $x \notin S$ increases `enchantedFinsetCount` by the number of elements
of $S$ enchanted with $x$. -/
theorem enchantedFinsetCount_insert {S : Finset (ℕ × ℕ)} {x : ℕ × ℕ} (hx : x ∉ S) :
    enchantedFinsetCount (insert x S) =
      enchantedFinsetCount S + (S.filter (AreEnchanted x)).card := by
  apply Nat.mul_left_cancel zero_lt_two
  rw [Nat.mul_add, two_mul_enchantedFinsetCount, two_mul_enchantedFinsetCount]
  let D₀ := (S ×ˢ S).filter fun pq ↦ AreEnchanted pq.1 pq.2
  let D₁ := (S.filter (AreEnchanted x)).image fun q ↦ (x, q)
  let D₂ := (S.filter (AreEnchanted x)).image fun p ↦ (p, x)
  have h01 : Disjoint D₀ D₁ := Finset.disjoint_left.mpr fun _ h0 h1 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨q, _, rfl⟩
    exact hx (Finset.mem_product.mp (Finset.mem_filter.mp h0).1).1
  have h02 : Disjoint D₀ D₂ := Finset.disjoint_left.mpr fun _ h0 h2 ↦ by
    rcases Finset.mem_image.mp h2 with ⟨p, _, rfl⟩
    exact hx (Finset.mem_product.mp (Finset.mem_filter.mp h0).1).2
  have h12 : Disjoint D₁ D₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨q, hq, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨p, _, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact hx (Finset.mem_filter.mp hq).1
  have hdecomp : ((insert x S ×ˢ insert x S).filter fun pq ↦ AreEnchanted pq.1 pq.2) =
      D₀ ∪ (D₁ ∪ D₂) := by
    ext ⟨p, q⟩
    simp only [D₀, D₁, D₂, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨rfl | hp, rfl | hq⟩, henc⟩
      · exact absurd henc (not_areEnchanted_self _)
      · exact Or.inr (Or.inl ⟨q, ⟨hq, henc⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨p, ⟨hp, henc.symm⟩, rfl⟩)
      · exact Or.inl ⟨⟨hp, hq⟩, henc⟩
    · rintro (⟨⟨hp, hq⟩, henc⟩ | ⟨q', ⟨hq', henc⟩, heq⟩ | ⟨p', ⟨hp', henc⟩, heq⟩)
      · exact ⟨⟨Or.inr hp, Or.inr hq⟩, henc⟩
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨⟨Or.inl rfl, Or.inr hq'⟩, henc⟩
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨⟨Or.inr hp', Or.inl rfl⟩, henc.symm⟩
  have hcard₁ : D₁.card = (S.filter (AreEnchanted x)).card :=
    Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
  have hcard₂ : D₂.card = (S.filter (AreEnchanted x)).card :=
    Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1
  rw [hdecomp, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨h01, h02⟩),
    Finset.card_union_of_disjoint h12, hcard₁, hcard₂, two_mul]

/-- Erasing an element $x \in S$ splits `enchantedFinsetCount S` into
`enchantedFinsetCount (S.erase x)` plus the number of elements in $S$ enchanted with $x$. -/
theorem enchantedFinsetCount_eq_erase_add {S : Finset (ℕ × ℕ)} {x : ℕ × ℕ} (hx : x ∈ S) :
    enchantedFinsetCount S =
      enchantedFinsetCount (S.erase x) + ((S.erase x).filter (AreEnchanted x)).card := by
  conv_lhs => rw [← Finset.insert_erase hx]
  exact enchantedFinsetCount_insert (Finset.notMem_erase x S)

/-- Coordinate reflection $(a, b) \mapsto (b, a)$ preserves `enchantedFinsetCount`. -/
theorem enchantedFinsetCount_image_swap (S : Finset (ℕ × ℕ)) :
    enchantedFinsetCount (S.image Prod.swap) = enchantedFinsetCount S := by
  apply Nat.mul_left_cancel zero_lt_two
  rw [two_mul_enchantedFinsetCount, two_mul_enchantedFinsetCount]
  refine Finset.card_bij (fun pq _ ↦ (pq.1.swap, pq.2.swap)) ?_ ?_ ?_
  · rintro ⟨p, q⟩ hpq
    rcases Finset.mem_filter.mp hpq with ⟨hmem, henc⟩
    rcases Finset.mem_product.mp hmem with ⟨hp, hq⟩
    rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
    rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
    simp only [Prod.swap_swap] at henc ⊢
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hp', hq'⟩, areEnchanted_prodSwap_iff.mp henc⟩
  · rintro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ heq
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    exact Prod.ext (Prod.swap_injective h1) (Prod.swap_injective h2)
  · rintro ⟨p, q⟩ hpq
    rcases Finset.mem_filter.mp hpq with ⟨hmem, henc⟩
    rcases Finset.mem_product.mp hmem with ⟨hp, hq⟩
    exact ⟨(p.swap, q.swap), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hq⟩,
        areEnchanted_prodSwap_iff.mpr henc⟩, by simp⟩

private lemma two_mul_enchantedFinsetCount_le_card_mul (S : Finset (ℕ × ℕ)) :
    2 * enchantedFinsetCount S ≤ S.card * (S.card - 1) := by
  rw [two_mul_enchantedFinsetCount]
  have hsub : ((S ×ˢ S).filter fun pq ↦ AreEnchanted pq.1 pq.2) ⊆ S.offDiag := by
    rintro ⟨p, q⟩ hpq
    rcases Finset.mem_filter.mp hpq with ⟨hmem, henc⟩
    rcases Finset.mem_product.mp hmem with ⟨hp, hq⟩
    exact Finset.mem_offDiag.mpr ⟨hp, hq, henc.ne⟩
  calc
    ((S ×ˢ S).filter fun pq ↦ AreEnchanted pq.1 pq.2).card
      ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := S.offDiag_card
    _ = S.card * (S.card - 1) := by
        rcases S.card with _ | m
        · simp
        · simp [Nat.mul_succ]

/-- Equivalence between $1$-indexed `enchantedOneIndexedCount n P` and `0`-indexed
`enchantedOrderedPairCount` via $i \mapsto i + 1$. -/
theorem enchantedOneIndexedCount_eq_enchantedOrderedPairCount (n : ℕ) (P : ℕ → ℕ × ℕ) :
    enchantedOneIndexedCount n P = enchantedOrderedPairCount (fun i : Fin n ↦ P (i.1 + 1)) := by
  rw [enchantedOneIndexedCount_def, enchantedOrderedPairCount_def]
  symm
  refine Finset.card_bij (fun ij _ ↦ (ij.1.1 + 1, ij.2.1 + 1)) ?_ ?_ ?_
  · rintro ⟨i, j⟩ hij
    rcases Finset.mem_filter.mp hij with ⟨_, hlt, henc⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Nat.add_lt_add_right hlt 1, henc⟩
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · rintro ⟨a, b⟩ hab
    rcases Finset.mem_filter.mp hab with ⟨hmem, hlt, henc⟩
    rcases Finset.mem_product.mp hmem with ⟨ha, hb⟩
    rcases Finset.mem_Icc.mp ha with ⟨ha1, han⟩
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hbn⟩
    let i : Fin n := ⟨a - 1, by omega⟩
    let j : Fin n := ⟨b - 1, by omega⟩
    have hi : i.1 + 1 = a := by dsimp [i]; omega
    have hj : j.1 + 1 = b := by dsimp [j]; omega
    exact ⟨(i, j), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, show i < j by change a - 1 < b - 1; omega,
        by simpa only [hi, hj] using henc⟩,
      Prod.ext hi hj⟩

/-- Equivalence between `enchantedOrderedPairCount P` for an injective `Fin n`-tuple $P$ and
`enchantedFinsetCount` of its image `Finset.univ.image P`. -/
theorem enchantedOrderedPairCount_eq_enchantedFinsetCount {n : ℕ} {P : Fin n → ℕ × ℕ}
    (hP : Function.Injective P) :
    enchantedOrderedPairCount P = enchantedFinsetCount (Finset.univ.image P) := by
  apply Nat.mul_left_cancel zero_lt_two
  rw [two_mul_enchantedOrderedPairCount, two_mul_enchantedFinsetCount]
  refine Finset.card_bij (fun ij _ ↦ (P ij.1, P ij.2)) ?_ ?_ ?_
  · rintro ⟨i, j⟩ hij
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
        Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩, (Finset.mem_filter.mp hij).2⟩
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    exact Prod.ext (hP h1) (hP h2)
  · rintro ⟨p, q⟩ hpq
    rcases Finset.mem_filter.mp hpq with ⟨hmem, henc⟩
    rcases Finset.mem_product.mp hmem with ⟨hp, hq⟩
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, henc⟩, rfl⟩

/-- Equivalence between `enchantedOneIndexedCount n P` for a sequence injective on `Set.Icc 1 n`
and `enchantedFinsetCount` of `(Finset.Icc 1 n).image P`. -/
theorem enchantedOneIndexedCount_eq_enchantedFinsetCount {n : ℕ} {P : ℕ → ℕ × ℕ}
    (hP : Set.InjOn P (Set.Icc 1 n)) :
    enchantedOneIndexedCount n P = enchantedFinsetCount ((Finset.Icc 1 n).image P) := by
  have hinj : Function.Injective (fun i : Fin n ↦ P (i.1 + 1)) := fun i j hij ↦ by
    have heq := hP ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hij
    exact Fin.ext (by omega)
  have himg : (Finset.univ : Finset (Fin n)).image (fun i : Fin n ↦ P (i.1 + 1)) =
      (Finset.Icc 1 n).image P := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    refine ⟨fun ⟨i, h⟩ ↦ ⟨i.1 + 1, ⟨by omega, by omega⟩, h⟩, ?_⟩
    rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
    refine ⟨⟨k - 1, by omega⟩, ?_⟩
    congr 1; dsimp only; omega
  rw [enchantedOneIndexedCount_eq_enchantedOrderedPairCount,
    enchantedOrderedPairCount_eq_enchantedFinsetCount hinj, himg]

/-- Exact equality of achievable enchanted-pair counts across injective `Fin n`-tuples and
$n$-element finite subsets of $\mathbb{N} \times \mathbb{N}$. -/
theorem setOf_enchantedOrderedPairCount_eq_setOf_enchantedFinsetCount (n : ℕ) :
    {N : ℕ | ∃ P : Fin n → ℕ × ℕ, Function.Injective P ∧ enchantedOrderedPairCount P = N} =
      {N : ℕ | ∃ S : Finset (ℕ × ℕ), S.card = n ∧ enchantedFinsetCount S = N} := by
  ext N
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨P, hP, rfl⟩
    refine ⟨Finset.univ.image P, ?_, (enchantedOrderedPairCount_eq_enchantedFinsetCount hP).symm⟩
    rw [Finset.card_image_of_injective _ hP, Finset.card_fin]
  · rintro ⟨S, hcard, rfl⟩
    let e : Fin n ≃ S := (finCongr hcard.symm).trans S.equivFin.symm
    let P : Fin n → ℕ × ℕ := fun i ↦ (e i).1
    have hP : Function.Injective P := Subtype.val_injective.comp e.injective
    have himg : Finset.univ.image P = S := by
      ext x
      simp only [P, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
    exact ⟨P, hP, by rw [enchantedOrderedPairCount_eq_enchantedFinsetCount hP, himg]⟩

/-- Exact equality of achievable enchanted-pair counts across `Set.InjOn · (Set.Icc 1 n)` sequences
and injective `Fin n`-tuples. -/
theorem setOf_enchantedOneIndexedCount_eq_setOf_enchantedOrderedPairCount (n : ℕ) :
    {N : ℕ | ∃ P : ℕ → ℕ × ℕ, Set.InjOn P (Set.Icc 1 n) ∧ enchantedOneIndexedCount n P = N} =
      {N : ℕ | ∃ P : Fin n → ℕ × ℕ, Function.Injective P ∧ enchantedOrderedPairCount P = N} := by
  ext N
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨P, hP, rfl⟩
    refine ⟨fun i : Fin n ↦ P (i.1 + 1), fun i j hij ↦ ?_,
      (enchantedOneIndexedCount_eq_enchantedOrderedPairCount n P).symm⟩
    have heq := hP ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hij
    exact Fin.ext (by omega)
  · rintro ⟨P, hP, rfl⟩
    let Q : ℕ → ℕ × ℕ := fun k ↦
      if hk : 1 ≤ k ∧ k ≤ n then P ⟨k - 1, by omega⟩ else (0, 0)
    have hQ_apply : ∀ i : Fin n, Q (i.1 + 1) = P i := fun i ↦ by
      have hk : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ n := ⟨by omega, by omega⟩
      simp only [Q, hk]; congr 1
    have hQ_inj : Set.InjOn Q (Set.Icc 1 n) := by
      rintro a ⟨ha1, han⟩ b ⟨hb1, hbn⟩ hab
      have ha' : 1 ≤ a ∧ a ≤ n := ⟨ha1, han⟩
      have hb' : 1 ≤ b ∧ b ≤ n := ⟨hb1, hbn⟩
      simp only [Q, ha', hb'] at hab
      have hfin := congrArg Fin.val (hP hab)
      dsimp only at hfin; omega
    refine ⟨Q, hQ_inj, ?_⟩
    rw [enchantedOneIndexedCount_eq_enchantedOrderedPairCount]
    congr 1; funext i; exact hQ_apply i

/-! ### First Solution: Extremal Witness and Coordinate-Sum Induction -/

/-- Extremal witness tuple $P_1 = (0, 1), P_2 = (1, 2), \dots, P_n = (1, n)$ from the First
Solution, indexed on `Fin n` via `0 ↦ (0, 1)` and `i ↦ (1, i + 1)` for `i ≥ 1`. -/
def firstSolutionTuple (n : ℕ) (i : Fin n) : ℕ × ℕ :=
  if i.1 = 0 then (0, 1) else (1, i.1 + 1)

/-- Definitional unfolding of `firstSolutionTuple`. -/
lemma firstSolutionTuple_def (n : ℕ) (i : Fin n) :
    firstSolutionTuple n i = if i.1 = 0 then (0, 1) else (1, i.1 + 1) := by rfl

/-- `firstSolutionTuple n` is injective for every $n \in \mathbb{N}$. -/
theorem injective_firstSolutionTuple (n : ℕ) : Function.Injective (firstSolutionTuple n) := by
  intro i j hij
  rw [firstSolutionTuple_def, firstSolutionTuple_def] at hij
  split_ifs at hij with hi hj hj
  · exact Fin.ext (by omega)
  · simp at hij
  · simp at hij
  · rcases Prod.mk.inj hij with ⟨_, h2⟩; exact Fin.ext (by omega)

/-- Characterization of enchanted pairs in `firstSolutionTuple n` for $i < j$: $P_1 = (0, 1)$ is
enchanted with every subsequent point, and $P_k = (1, k)$ is enchanted with $P_{k+1} = (1, k+1)$. -/
theorem areEnchanted_firstSolutionTuple_iff {n : ℕ} {i j : Fin n} (hij : i < j) :
    AreEnchanted (firstSolutionTuple n i) (firstSolutionTuple n j) ↔
      i.1 = 0 ∨ j.1 = i.1 + 1 := by
  have hlt : i.1 < j.1 := hij
  rw [areEnchanted_iff, firstSolutionTuple_def, firstSolutionTuple_def]
  split_ifs with hi0 hj0 hj0
  · omega
  · simp [hi0]
  · omega
  · push_cast
    have hdiff : (1 : ℤ) * ((j.1 : ℤ) + 1) - 1 * ((i.1 : ℤ) + 1) = (j.1 : ℤ) - (i.1 : ℤ) := by
      ring
    rw [hdiff, abs_of_pos (by omega)]
    omega

/-- Exact evaluation: for every $n \ge 2$, `firstSolutionTuple n` has $2n - 3$ enchanted pairs. -/
theorem enchantedOrderedPairCount_firstSolutionTuple {n : ℕ} (hn : 2 ≤ n) :
    enchantedOrderedPairCount (firstSolutionTuple n) = 2 * n - 3 := by
  rw [enchantedOrderedPairCount_def]
  let A : Finset (Fin n × Fin n) :=
    (Finset.Ico 1 n).attach.image fun j ↦ (⟨0, by omega⟩, ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩)
  let B : Finset (Fin n × Fin n) :=
    (Finset.Ico 1 (n - 1)).attach.image fun i ↦
      (⟨i.1, lt_of_lt_of_le (Finset.mem_Ico.mp i.2).2 (Nat.sub_le n 1)⟩,
       ⟨i.1 + 1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ hA hB ↦ by
    rcases Finset.mem_image.mp hA with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨i, _, heq⟩
    have h0 := congrArg (fun x : Fin n × Fin n ↦ x.1.1) heq
    have hi1 := (Finset.mem_Ico.mp i.2).1
    dsimp only at h0; omega
  have heq : ((Finset.univ : Finset (Fin n × Fin n)).filter fun ij ↦
      ij.1 < ij.2 ∧ AreEnchanted (firstSolutionTuple n ij.1) (firstSolutionTuple n ij.2)) =
      A ∪ B := by
    ext ⟨i, j⟩
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨hij, henc⟩
      by_cases hi0 : i.1 = 0
      · refine Or.inl ⟨j.1, Finset.mem_Ico.mpr ⟨?_, j.2⟩, Prod.ext (Fin.ext hi0.symm) rfl⟩
        have : i.1 < j.1 := hij; omega
      · rcases (areEnchanted_firstSolutionTuple_iff hij).mp henc with hi0' | hsucc
        · exact absurd hi0' hi0
        · refine Or.inr ⟨i.1, Finset.mem_Ico.mpr ⟨by omega, ?_⟩, Prod.ext rfl (Fin.ext hsucc.symm)⟩
          have hj_lt := j.2; omega
    · rintro (⟨k, hk, hpair⟩ | ⟨k, hk, hpair⟩)
      · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        have hij : (⟨0, by omega⟩ : Fin n) < ⟨k, (Finset.mem_Ico.mp hk).2⟩ :=
          (Finset.mem_Ico.mp hk).1
        exact ⟨hij, (areEnchanted_firstSolutionTuple_iff hij).mpr (Or.inl rfl)⟩
      · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        have hij : (⟨k, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 (Nat.sub_le n 1)⟩ : Fin n) <
            ⟨k + 1, by have := (Finset.mem_Ico.mp hk).2; omega⟩ := Nat.lt_succ_self k
        exact ⟨hij, (areEnchanted_firstSolutionTuple_iff hij).mpr (Or.inr rfl)⟩
  have hcardA : A.card = n - 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦
      Subtype.ext (congrArg (fun x : Fin n × Fin n ↦ x.2.1) h), Finset.card_attach, Nat.card_Ico]
  have hcardB : B.card = n - 2 := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦
      Subtype.ext (congrArg (fun x : Fin n × Fin n ↦ x.1.1) h), Finset.card_attach, Nat.card_Ico]
    omega
  rw [heq, Finset.card_union_of_disjoint hdisj, hcardA, hcardB]; omega

private lemma eq_of_pairDet_eq_of_sum_le {p q₁ q₂ : ℕ × ℕ} (henc : AreEnchanted q₁ p)
    (hdet : pairDet q₁ p = pairDet q₂ p) (hq₁ : q₁.1 + q₁.2 ≤ p.1 + p.2)
    (hq₂ : q₂.1 + q₂.2 ≤ p.1 + p.2) : q₁ = q₂ := by
  have henc₂ : AreEnchanted q₂ p := by rw [areEnchanted_iff_pairDet, ← hdet]; exact henc
  have hq₁_pos : 1 ≤ q₁.1 + q₁.2 := henc.one_le_sum_left
  have hq₂_pos : 1 ≤ q₂.1 + q₂.2 := henc₂.one_le_sum_left
  rcases henc.symm.isCoprime_left with ⟨u, v, huv⟩
  let dx : ℤ := (q₂.1 : ℤ) - (q₁.1 : ℤ)
  let dy : ℤ := (q₂.2 : ℤ) - (q₁.2 : ℤ)
  have hpar : dx * (p.2 : ℤ) = dy * (p.1 : ℤ) := by
    dsimp only [dx, dy]; rw [pairDet_def, pairDet_def] at hdet; linarith
  let t : ℤ := u * dx + v * dy
  have hdx : dx = t * (p.1 : ℤ) := by dsimp only [t]; linear_combination -dx * huv + v * hpar
  have hdy : dy = t * (p.2 : ℤ) := by dsimp only [t]; linear_combination -dy * huv - u * hpar
  have ht0 : t = 0 := by
    rcases lt_trichotomy t 0 with ht_neg | ht_zero | ht_pos
    · have hsum_eq : ((q₁.1 + q₁.2 : ℕ) : ℤ) =
          ((q₂.1 + q₂.2 : ℕ) : ℤ) + (-t) * ((p.1 + p.2 : ℕ) : ℤ) := by
        push_cast; dsimp only [dx, dy] at hdx hdy; linarith
      have hge : ((p.1 + p.2 : ℕ) : ℤ) ≤ (-t) * ((p.1 + p.2 : ℕ) : ℤ) := by nlinarith
      have hleZ : ((q₁.1 + q₁.2 : ℕ) : ℤ) ≤ ((p.1 + p.2 : ℕ) : ℤ) := by exact_mod_cast hq₁
      have hposZ : (1 : ℤ) ≤ ((q₂.1 + q₂.2 : ℕ) : ℤ) := by exact_mod_cast hq₂_pos
      linarith
    · exact ht_zero
    · have hsum_eq : ((q₂.1 + q₂.2 : ℕ) : ℤ) =
          ((q₁.1 + q₁.2 : ℕ) : ℤ) + t * ((p.1 + p.2 : ℕ) : ℤ) := by
        push_cast; dsimp only [dx, dy] at hdx hdy; linarith
      have hge : ((p.1 + p.2 : ℕ) : ℤ) ≤ t * ((p.1 + p.2 : ℕ) : ℤ) := by nlinarith
      have hleZ : ((q₂.1 + q₂.2 : ℕ) : ℤ) ≤ ((p.1 + p.2 : ℕ) : ℤ) := by exact_mod_cast hq₂
      have hposZ : (1 : ℤ) ≤ ((q₁.1 + q₁.2 : ℕ) : ℤ) := by exact_mod_cast hq₁_pos
      linarith
  rw [ht0, zero_mul] at hdx hdy
  dsimp only [dx, dy] at hdx hdy
  exact Prod.ext (by omega) (by omega)

/-- First Solution degree bound: an element $p$ maximizing $a + b$ over a finite set $S$ is
enchanted with at most two elements of $S$. -/
theorem card_filter_areEnchanted_le_two_of_max_sum {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ}
    (hmax : ∀ q ∈ S, q.1 + q.2 ≤ p.1 + p.2) :
    (S.filter (AreEnchanted p)).card ≤ 2 := by
  let Npos := S.filter fun q ↦ pairDet q p = 1
  let Nneg := S.filter fun q ↦ pairDet q p = -1
  have hsub : S.filter (AreEnchanted p) ⊆ Npos ∪ Nneg := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hqS, henc⟩
    rcases areEnchanted_iff_pairDet_eq.mp henc.symm with h1 | h1
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hqS, h1⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hqS, h1⟩))
  have hpos_le : Npos.card ≤ 1 := Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦ by
    rcases Finset.mem_filter.mp hq₁ with ⟨hq₁S, hd₁⟩
    rcases Finset.mem_filter.mp hq₂ with ⟨hq₂S, hd₂⟩
    exact eq_of_pairDet_eq_of_sum_le (areEnchanted_iff_pairDet_eq.mpr (Or.inl hd₁))
      (hd₁.trans hd₂.symm) (hmax q₁ hq₁S) (hmax q₂ hq₂S)
  have hneg_le : Nneg.card ≤ 1 := Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦ by
    rcases Finset.mem_filter.mp hq₁ with ⟨hq₁S, hd₁⟩
    rcases Finset.mem_filter.mp hq₂ with ⟨hq₂S, hd₂⟩
    exact eq_of_pairDet_eq_of_sum_le (areEnchanted_iff_pairDet_eq.mpr (Or.inr hd₁))
      (hd₁.trans hd₂.symm) (hmax q₁ hq₁S) (hmax q₂ hq₂S)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hpos_le hneg_le))

/-- First Solution upper bound: every finite set $S \subseteq \mathbb{N} \times \mathbb{N}$ of
cardinality $|S| \ge 2$ contains at most $2 |S| - 3$ enchanted pairs. -/
theorem enchantedFinsetCount_le {S : Finset (ℕ × ℕ)} (hS : 2 ≤ S.card) :
    enchantedFinsetCount S ≤ 2 * S.card - 3 := by
  obtain ⟨n, hn⟩ : ∃ n, S.card = n := ⟨S.card, rfl⟩
  rw [hn] at hS ⊢
  induction n generalizing S with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hS with hm2 | hlt
    · have hmul := two_mul_enchantedFinsetCount_le_card_mul S
      rw [hn, ← hm2] at hmul; omega
    · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      rcases S.exists_max_image (fun p : ℕ × ℕ ↦ p.1 + p.2) hne with ⟨p, hpS, hmax⟩
      have hdeg : ((S.erase p).filter (AreEnchanted p)).card ≤ 2 :=
        card_filter_areEnchanted_le_two_of_max_sum fun q hq ↦
          hmax q (Finset.mem_of_mem_erase hq)
      have hih := ih (by omega) (by rw [Finset.card_erase_of_mem hpS, hn]; rfl)
      rw [enchantedFinsetCount_eq_erase_add hpS]; omega

/-! ### Second Solution: Unit-Box $n = 4$ Boundary Witness and Farey Neighbor Bound -/

/-- The four corners $P_1 = (0, 0), P_2 = (1, 0), P_3 = (1, 1), P_4 = (0, 1)$ of the unit square
$\{0, 1\}^2$, witnessing at $n = 4$ that $\max(a_4, b_4) \ge \max(a_i, b_i)$ and $a_4 \le b_4$
allow $b_4 = 1$ (with $P_2 = (1, 0)$ enchanted with $P_4$ while $a_2 > b_2$ and $b_2 = 0$). -/
def unitBoxQuadruple : Fin 4 → ℕ × ℕ :=
  ![(0, 0), (1, 0), (1, 1), (0, 1)]

/-- Definitional unfolding of `unitBoxQuadruple`. -/
lemma unitBoxQuadruple_def :
    unitBoxQuadruple = ![(0, 0), (1, 0), (1, 1), (0, 1)] := by rfl

/-- `unitBoxQuadruple` consists of four distinct pairs of nonnegative integers, satisfies all
normalization assumptions of the Second Solution at $n = 4$ ($\max(a_i, b_i) \le \max(a_4, b_4)$
and $a_4 \le b_4$), yet has $b_4 = 1$, `AreEnchanted (P 1) (P 3)`, $a_2 > b_2$, $b_2 = 0$, and
$3$ enchanted pairs in total. -/
theorem unitBoxQuadruple_properties :
    Function.Injective unitBoxQuadruple ∧
      (∀ i : Fin 4,
        max (unitBoxQuadruple i).1 (unitBoxQuadruple i).2 ≤
          max (unitBoxQuadruple 3).1 (unitBoxQuadruple 3).2) ∧
      (unitBoxQuadruple 3).1 ≤ (unitBoxQuadruple 3).2 ∧
      (unitBoxQuadruple 3).2 = 1 ∧
      AreEnchanted (unitBoxQuadruple 1) (unitBoxQuadruple 3) ∧
      (unitBoxQuadruple 1).2 < (unitBoxQuadruple 1).1 ∧
      (unitBoxQuadruple 1).2 = 0 ∧
      enchantedOrderedPairCount unitBoxQuadruple = 3 := by
  refine ⟨?_, ?_, by decide, rfl, by decide, by decide, rfl, by decide⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [unitBoxQuadruple]
  · intro i; fin_cases i <;> decide

/-- Sharp cardinality threshold for $b_n \ge 2$: for any finite set $S \subseteq \mathbb{N} \times
\mathbb{N}$ with $|S| \ge 5$, every element $p \in S$ maximizing $\max(a, b)$ satisfies
$2 \le \max(p.1, p.2)$. -/
theorem two_le_max_of_five_le_card {S : Finset (ℕ × ℕ)} (hS : 5 ≤ S.card) {p : ℕ × ℕ}
    (hmax : ∀ q ∈ S, max q.1 q.2 ≤ max p.1 p.2) :
    2 ≤ max p.1 p.2 := by
  by_contra hlt
  have hsub : S ⊆ ({0, 1} : Finset ℕ) ×ˢ ({0, 1} : Finset ℕ) := fun q hq ↦ by
    have hq_le : max q.1 q.2 ≤ 1 := (hmax q hq).trans (by omega)
    have h1 : q.1 ≤ 1 := le_trans (le_max_left _ _) hq_le
    have h2 : q.2 ≤ 1 := le_trans (le_max_right _ _) hq_le
    exact Finset.mem_product.mpr ⟨by simp; omega, by simp; omega⟩
  have hcard_le := Finset.card_le_card hsub
  have hbox : (({0, 1} : Finset ℕ) ×ˢ ({0, 1} : Finset ℕ)).card = 4 := by decide
  omega

/-- Second Solution inequality: if $2 \le b_n$, $a_n \le b_n$, and $|a_i b_n - a_n b_i| = 1$, then
$a_i \le b_i$. -/
theorem fst_le_snd_of_areEnchanted {q p : ℕ × ℕ} (hb : 2 ≤ p.2) (hab : p.1 ≤ p.2)
    (henc : AreEnchanted q p) : q.1 ≤ q.2 := by
  by_contra hgt
  have hq : (q.2 : ℤ) + 1 ≤ (q.1 : ℤ) := by omega
  have hdiff_nn : 0 ≤ (q.2 : ℤ) * ((p.2 : ℤ) - (p.1 : ℤ)) :=
    mul_nonneg (Nat.cast_nonneg _) (by omega)
  have hdet_ge : (2 : ℤ) ≤ (q.1 : ℤ) * (p.2 : ℤ) - (p.1 : ℤ) * (q.2 : ℤ) := by
    have hbZ : (2 : ℤ) ≤ (p.2 : ℤ) := by exact_mod_cast hb
    have hstep : ((q.2 : ℤ) + 1) * (p.2 : ℤ) - (p.1 : ℤ) * (q.2 : ℤ) ≤
        (q.1 : ℤ) * (p.2 : ℤ) - (p.1 : ℤ) * (q.2 : ℤ) := by nlinarith
    linarith
  have habs := areEnchanted_iff.mp henc
  rw [abs_of_pos (by omega)] at habs
  omega

/-- Under $2 \le b_n$ and $a_n \le b_n$, any point $q = (a_i, b_i)$ enchanted with $p = (a_n, b_n)$
satisfies $b_i \ne 0$. -/
theorem snd_ne_zero_of_areEnchanted {q p : ℕ × ℕ} (hb : 2 ≤ p.2) (hab : p.1 ≤ p.2)
    (henc : AreEnchanted q p) : q.2 ≠ 0 := by
  intro h0
  have hle := fst_le_snd_of_areEnchanted hb hab henc
  exact henc.ne_zero_left (Prod.ext (by omega) h0)

private lemma num_div_eq_of_coprime_nat {a b : ℕ} (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    ((a : ℚ) / (b : ℚ)).num = (a : ℤ) := by
  have hbZ : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  have hcopZ : IsCoprime (a : ℤ) (b : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_natCast_natCast] using hcop)
  simpa using Rat.num_div_eq_of_isCoprime hbZ hcopZ

private lemma den_div_eq_of_coprime_nat {a b : ℕ} (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    ((a : ℚ) / (b : ℚ)).den = b := by
  have hbZ : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  have hcopZ : IsCoprime (a : ℤ) (b : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_natCast_natCast] using hcop)
  exact Int.ofNat.inj (by simpa using Rat.den_div_eq_of_isCoprime hbZ hcopZ)

/-- Farey consecutive-neighbor characterization for the Second Solution: if $2 \le b_n$,
$a_n \le b_n$, $\max(a_i, b_i) \le b_n$, and `AreEnchanted (a_i, b_i) (a_n, b_n)`, then
$a_i / b_i$ and $a_n / b_n$ are consecutive terms in the Farey sequence `Rat.fareyFinset b_n` in
one of the two orders. -/
theorem isConsecutiveFarey_or_symm_of_areEnchanted {q p : ℕ × ℕ} (hb : 2 ≤ p.2)
    (hab : p.1 ≤ p.2) (hmax : max q.1 q.2 ≤ p.2) (henc : AreEnchanted q p) :
    Rat.IsConsecutiveFarey p.2 ((q.1 : ℚ) / (q.2 : ℚ)) ((p.1 : ℚ) / (p.2 : ℚ)) ∨
      Rat.IsConsecutiveFarey p.2 ((p.1 : ℚ) / (p.2 : ℚ)) ((q.1 : ℚ) / (q.2 : ℚ)) := by
  have hq_le : q.1 ≤ q.2 := fst_le_snd_of_areEnchanted hb hab henc
  have hq_pos : 1 ≤ q.2 := Nat.pos_of_ne_zero (snd_ne_zero_of_areEnchanted hb hab henc)
  have hp_pos : 1 ≤ p.2 := by omega
  let r_q : ℚ := (q.1 : ℚ) / (q.2 : ℚ)
  let r_p : ℚ := (p.1 : ℚ) / (p.2 : ℚ)
  have hrq_num : r_q.num = (q.1 : ℤ) := num_div_eq_of_coprime_nat hq_pos henc.coprime_left
  have hrq_den : r_q.den = q.2 := den_div_eq_of_coprime_nat hq_pos henc.coprime_left
  have hrp_num : r_p.num = (p.1 : ℤ) := num_div_eq_of_coprime_nat hp_pos henc.coprime_right
  have hrp_den : r_p.den = p.2 := den_div_eq_of_coprime_nat hp_pos henc.coprime_right
  have hrq_mem : r_q ∈ Rat.fareyFinset p.2 := by
    rw [Rat.mem_fareyFinset]
    have hqQ : (0 : ℚ) < (q.2 : ℚ) := by exact_mod_cast hq_pos
    exact ⟨⟨by positivity, (div_le_one hqQ).mpr (by exact_mod_cast hq_le)⟩,
      hrq_den.trans_le (le_trans (le_max_right _ _) hmax)⟩
  have hrp_mem : r_p ∈ Rat.fareyFinset p.2 := by
    rw [Rat.mem_fareyFinset]
    have hpQ : (0 : ℚ) < (p.2 : ℚ) := by exact_mod_cast hp_pos
    exact ⟨⟨by positivity, (div_le_one hpQ).mpr (by exact_mod_cast hab)⟩, hrp_den.le⟩
  rcases areEnchanted_iff_pairDet_eq.mp henc with hdet | hdet
  · refine Or.inr ?_
    have hneigh : Rat.AreFareyNeighbors r_p r_q := by
      rw [Rat.areFareyNeighbors_iff, hrq_num, hrp_den, hrp_num, hrq_den]
      simpa [pairDet_def] using hdet
    refine Rat.isConsecutiveFarey_iff.mpr ⟨hrp_mem, hrq_mem, hneigh.lt, fun s hs ⟨h1, h2⟩ ↦ ?_⟩
    have hden_between := hneigh.add_den_le_of_between h1 h2
    have hs_den := (Rat.mem_fareyFinset.mp hs).2
    rw [hrp_den, hrq_den] at hden_between; omega
  · refine Or.inl ?_
    have hneigh : Rat.AreFareyNeighbors r_q r_p := by
      rw [Rat.areFareyNeighbors_iff, hrp_num, hrq_den, hrq_num, hrp_den]
      rw [pairDet_def] at hdet; linarith
    refine Rat.isConsecutiveFarey_iff.mpr ⟨hrq_mem, hrp_mem, hneigh.lt, fun s hs ⟨h1, h2⟩ ↦ ?_⟩
    have hden_between := hneigh.add_den_le_of_between h1 h2
    have hs_den := (Rat.mem_fareyFinset.mp hs).2
    rw [hrq_den, hrp_den] at hden_between; omega

/-- Monotonicity descent for consecutive Farey pairs mentioned in the Second Solution: if
$r, r' \in \mathcal{F}(b_n)$ are not consecutive in $\mathcal{F}(b_n)$, then they are not
consecutive in $\mathcal{F}(Q)$ for any $Q \ge b_n$. -/
theorem not_isConsecutiveFarey_of_le {b Q : ℕ} {r r' : ℚ} (hbQ : b ≤ Q)
    (hr : r ∈ Rat.fareyFinset b) (hr' : r' ∈ Rat.fareyFinset b)
    (hnot : ¬ Rat.IsConsecutiveFarey b r r') :
    ¬ Rat.IsConsecutiveFarey Q r r' := by
  intro hQ; apply hnot
  rw [Rat.isConsecutiveFarey_iff] at hQ ⊢
  exact ⟨hr, hr', hQ.2.2.1, fun s hs ↦ hQ.2.2.2 s (Rat.fareyFinset_mono hbQ hs)⟩

/-- Second Solution Farey degree bound: if $2 \le b_n$, $a_n \le b_n$, and every $q \in S$
satisfies $\max(q.1, q.2) \le b_n$, then at most two elements of $S$ are enchanted with
$p = (a_n, b_n)$. -/
theorem card_filter_areEnchanted_le_two_of_farey {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ}
    (hb : 2 ≤ p.2) (hab : p.1 ≤ p.2) (hmax : ∀ q ∈ S, max q.1 q.2 ≤ p.2) :
    (S.filter (AreEnchanted p)).card ≤ 2 := by
  let toRat : ℕ × ℕ → ℚ := fun q ↦ (q.1 : ℚ) / (q.2 : ℚ)
  let Npred := S.filter fun q ↦ AreEnchanted p q ∧ Rat.IsConsecutiveFarey p.2 (toRat q) (toRat p)
  let Nsucc := S.filter fun q ↦ AreEnchanted p q ∧ Rat.IsConsecutiveFarey p.2 (toRat p) (toRat q)
  have hsub : S.filter (AreEnchanted p) ⊆ Npred ∪ Nsucc := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hqS, henc⟩
    rcases isConsecutiveFarey_or_symm_of_areEnchanted hb hab (hmax q hqS) henc.symm with h1 | h2
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hqS, henc, h1⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hqS, henc, h2⟩))
  have hinj : ∀ {q₁ q₂ : ℕ × ℕ}, AreEnchanted p q₁ → AreEnchanted p q₂ →
      toRat q₁ = toRat q₂ → q₁ = q₂ := by
    intro q₁ q₂ he₁ he₂ hrat
    have hpos₁ : 1 ≤ q₁.2 := Nat.pos_of_ne_zero (snd_ne_zero_of_areEnchanted hb hab he₁.symm)
    have hpos₂ : 1 ≤ q₂.2 := Nat.pos_of_ne_zero (snd_ne_zero_of_areEnchanted hb hab he₂.symm)
    have hn : (q₁.1 : ℤ) = (q₂.1 : ℤ) := by
      rw [← num_div_eq_of_coprime_nat hpos₁ he₁.symm.coprime_left,
        ← num_div_eq_of_coprime_nat hpos₂ he₂.symm.coprime_left]
      exact congrArg Rat.num hrat
    have hd : q₁.2 = q₂.2 := by
      rw [← den_div_eq_of_coprime_nat hpos₁ he₁.symm.coprime_left,
        ← den_div_eq_of_coprime_nat hpos₂ he₂.symm.coprime_left]
      exact congrArg Rat.den hrat
    exact Prod.ext (Int.ofNat.inj hn) hd
  have hpred_le : Npred.card ≤ 1 := Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦ by
    rcases Finset.mem_filter.mp hq₁ with ⟨_, he₁, hc₁⟩
    rcases Finset.mem_filter.mp hq₂ with ⟨_, he₂, hc₂⟩
    have hrefl := Rat.IsConsecutiveFarey.right_eq_of_isConsecutiveFarey
      (Rat.isConsecutiveFarey_one_sub_iff.mpr hc₁) (Rat.isConsecutiveFarey_one_sub_iff.mpr hc₂)
    exact hinj he₁ he₂ (by linarith)
  have hsucc_le : Nsucc.card ≤ 1 := Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦ by
    rcases Finset.mem_filter.mp hq₁ with ⟨_, he₁, hc₁⟩
    rcases Finset.mem_filter.mp hq₂ with ⟨_, he₂, hc₂⟩
    exact hinj he₁ he₂ (Rat.IsConsecutiveFarey.right_eq_of_isConsecutiveFarey hc₁ hc₂)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hpred_le hsucc_le))

private lemma exists_erase_le_add_two_of_two_le_max {S : Finset (ℕ × ℕ)} {p₀ : ℕ × ℕ}
    (hp₀S : p₀ ∈ S) (hmax₀ : ∀ q ∈ S, max q.1 q.2 ≤ max p₀.1 p₀.2)
    (hb₀ : 2 ≤ max p₀.1 p₀.2) :
    ∃ S' : Finset (ℕ × ℕ), S'.card = S.card - 1 ∧
      enchantedFinsetCount S ≤ enchantedFinsetCount S' + 2 := by
  let T : Finset (ℕ × ℕ) := if p₀.1 ≤ p₀.2 then S else S.image Prod.swap
  let p : ℕ × ℕ := if p₀.1 ≤ p₀.2 then p₀ else p₀.swap
  have hT_card : T.card = S.card := by
    dsimp only [T]; split_ifs
    · rfl
    · exact Finset.card_image_of_injective _ Prod.swap_injective
  have hT_cnt : enchantedFinsetCount T = enchantedFinsetCount S := by
    dsimp only [T]; split_ifs
    · rfl
    · exact enchantedFinsetCount_image_swap S
  have hpT : p ∈ T := by
    dsimp only [T, p]; split_ifs
    · exact hp₀S
    · exact Finset.mem_image_of_mem _ hp₀S
  have hab : p.1 ≤ p.2 := by
    dsimp only [p]; split_ifs with hle
    · exact hle
    · simp; omega
  have hmax_p : max p₀.1 p₀.2 = p.2 := by
    dsimp only [p]; split_ifs with hle
    · exact max_eq_right hle
    · simp only [Prod.snd_swap]; exact max_eq_left (by omega)
  have hbp : 2 ≤ p.2 := hmax_p ▸ hb₀
  have hmaxT : ∀ q ∈ T, max q.1 q.2 ≤ p.2 := by
    intro q hq; rw [← hmax_p]; dsimp only [T] at hq; split_ifs at hq
    · exact hmax₀ q hq
    · rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
      simpa [max_comm] using hmax₀ q' hq'
  have hdeg : ((T.erase p).filter (AreEnchanted p)).card ≤ 2 :=
    card_filter_areEnchanted_le_two_of_farey hbp hab fun q hq ↦
      hmaxT q (Finset.mem_of_mem_erase hq)
  refine ⟨T.erase p, by rw [Finset.card_erase_of_mem hpT, hT_card], ?_⟩
  rw [← hT_cnt, enchantedFinsetCount_eq_erase_add hpT]; omega

/-- Standalone Second Solution upper bound via Farey sequences (using `two_le_max_of_five_le_card`
for $n \ge 5$ together with direct base cases $n = 2, 3, 4$): every finite set
$S \subseteq \mathbb{N} \times \mathbb{N}$ of cardinality $|S| \ge 2$ contains at most $2 |S| - 3$
enchanted pairs. -/
theorem enchantedFinsetCount_le_farey {S : Finset (ℕ × ℕ)} (hS : 2 ≤ S.card) :
    enchantedFinsetCount S ≤ 2 * S.card - 3 := by
  obtain ⟨n, hn⟩ : ∃ n, S.card = n := ⟨S.card, rfl⟩
  rw [hn] at hS ⊢
  induction n generalizing S with
  | zero => omega
  | succ m ih =>
    rcases le_or_gt (m + 1) 4 with hle4 | hgt4
    · rcases (show m + 1 = 2 ∨ m + 1 = 3 ∨ m + 1 = 4 by omega) with hm2 | hm3 | hm4
      · have hmul := two_mul_enchantedFinsetCount_le_card_mul S
        rw [hn, hm2] at hmul; omega
      · have hmul := two_mul_enchantedFinsetCount_le_card_mul S
        rw [hn, hm3] at hmul; omega
      · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        rcases S.exists_max_image (fun q : ℕ × ℕ ↦ max q.1 q.2) hne with ⟨p₀, hp₀S, hmax₀⟩
        by_cases hb₀ : 2 ≤ max p₀.1 p₀.2
        · rcases exists_erase_le_add_two_of_two_le_max hp₀S hmax₀ hb₀ with ⟨S', hS'_card, hle⟩
          have h3 : S'.card = 3 := by omega
          have hmul := two_mul_enchantedFinsetCount_le_card_mul S'
          rw [h3] at hmul; omega
        · have hsub : S ⊆ ({0, 1} : Finset ℕ) ×ˢ ({0, 1} : Finset ℕ) := fun q hq ↦ by
            have hq_le : max q.1 q.2 ≤ 1 := (hmax₀ q hq).trans (by omega)
            have h1 : q.1 ≤ 1 := le_trans (le_max_left _ _) hq_le
            have h2 : q.2 ≤ 1 := le_trans (le_max_right _ _) hq_le
            exact Finset.mem_product.mpr ⟨by simp; omega, by simp; omega⟩
          have hle_box := enchantedFinsetCount_mono hsub
          have hbox_cnt :
              enchantedFinsetCount (({0, 1} : Finset ℕ) ×ˢ ({0, 1} : Finset ℕ)) = 3 := by decide
          omega
    · have h5 : 5 ≤ S.card := by omega
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      rcases S.exists_max_image (fun q : ℕ × ℕ ↦ max q.1 q.2) hne with ⟨p₀, hp₀S, hmax₀⟩
      have hb₀ : 2 ≤ max p₀.1 p₀.2 := two_le_max_of_five_le_card h5 hmax₀
      rcases exists_erase_le_add_two_of_two_le_max hp₀S hmax₀ hb₀ with ⟨S', hS'_card, hle⟩
      have hih := ih (by omega) (by omega : S'.card = m)
      omega

/-! ### Second Solution: Mediant Insertion Construction -/

/-- Coordinatewise mediant $(a + a', b + b')$ of two nonnegative integer pairs $(a, b)$ and
$(a', b')$. -/
def pairMediant (p q : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 + q.1, p.2 + q.2)

/-- Definitional unfolding of `pairMediant`. -/
lemma pairMediant_def (p q : ℕ × ℕ) :
    pairMediant p q = (p.1 + q.1, p.2 + q.2) := by rfl

@[simp, grind =]
lemma pairMediant_fst (p q : ℕ × ℕ) : (pairMediant p q).1 = p.1 + q.1 := by rfl

@[simp, grind =]
lemma pairMediant_snd (p q : ℕ × ℕ) : (pairMediant p q).2 = p.2 + q.2 := by rfl

/-- Left unimodular preservation under mediant insertion: if `AreEnchanted p q`, then
`|b (a + a') - a (b + b')| = 1`, i.e., `AreEnchanted p (pairMediant p q)`. -/
theorem areEnchanted_left_pairMediant {p q : ℕ × ℕ} (h : AreEnchanted p q) :
    AreEnchanted p (pairMediant p q) := by
  rw [areEnchanted_iff] at h ⊢
  simp only [pairMediant_fst, pairMediant_snd, Nat.cast_add]
  have heq : (p.1 : ℤ) * ((p.2 : ℤ) + (q.2 : ℤ)) - ((p.1 : ℤ) + (q.1 : ℤ)) * (p.2 : ℤ) =
      (p.1 : ℤ) * (q.2 : ℤ) - (q.1 : ℤ) * (p.2 : ℤ) := by ring
  rwa [heq]

/-- Right unimodular preservation under mediant insertion: if `AreEnchanted p q`, then
`|b' (a + a') - a' (b + b')| = 1`, i.e., `AreEnchanted (pairMediant p q) q`. -/
theorem areEnchanted_pairMediant_right {p q : ℕ × ℕ} (h : AreEnchanted p q) :
    AreEnchanted (pairMediant p q) q := by
  rw [areEnchanted_iff] at h ⊢
  simp only [pairMediant_fst, pairMediant_snd, Nat.cast_add]
  have heq : ((p.1 : ℤ) + (q.1 : ℤ)) * (q.2 : ℤ) - (q.1 : ℤ) * ((p.2 : ℤ) + (q.2 : ℤ)) =
      (p.1 : ℤ) * (q.2 : ℤ) - (q.1 : ℤ) * (p.2 : ℤ) := by ring
  rwa [heq]

/-- Bridge between `pairMediant` and `Rat.mediant`: for any consecutive Farey pair `(r, r')` of
order $Q$, the reduced numerator/denominator pairs `(r.num.natAbs, r.den)` and
`(r'.num.natAbs, r'.den)` are enchanted and their `pairMediant` represents `Rat.mediant r r'` in
lowest terms. -/
theorem pairMediant_eq_mediant_of_isConsecutiveFarey {Q : ℕ} {r r' : ℚ}
    (h : Rat.IsConsecutiveFarey Q r r') :
    let p : ℕ × ℕ := (r.num.natAbs, r.den)
    let q : ℕ × ℕ := (r'.num.natAbs, r'.den)
    AreEnchanted p q ∧
      AreEnchanted p (pairMediant p q) ∧
      AreEnchanted (pairMediant p q) q ∧
      ((pairMediant p q).1 : ℤ) = (Rat.mediant r r').num ∧
      (pairMediant p q).2 = (Rat.mediant r r').den := by
  intro p q
  have hr0 : 0 ≤ r.num := h.num_nonneg
  have hr'0 : 0 ≤ r'.num := Rat.num_nonneg.mpr (Rat.mem_fareyFinset.mp h.right_mem).1.1
  have hp1 : (p.1 : ℤ) = r.num := Int.natAbs_of_nonneg hr0
  have hq1 : (q.1 : ℤ) = r'.num := Int.natAbs_of_nonneg hr'0
  have hdet : r'.num * (r.den : ℤ) - r.num * (r'.den : ℤ) = 1 :=
    Rat.areFareyNeighbors_iff.mp h.areFareyNeighbors
  have henc : AreEnchanted p q := by
    rw [areEnchanted_iff, hp1, hq1]
    have hneg : r.num * (r'.den : ℤ) - r'.num * (r.den : ℤ) = -1 := by linarith
    dsimp only [p, q]; rw [hneg]; norm_num
  refine ⟨henc, areEnchanted_left_pairMediant henc, areEnchanted_pairMediant_right henc, ?_,
    h.mediant_den.symm⟩
  rw [h.mediant_num]; dsimp only [p, q, pairMediant]; omega

/-- Iterated mediant sequence starting from an enchanted pair `(p, q)` by repeatedly inserting the
mediant adjacent to `p`: index `0` is `p`, index `1` is `q`, and index `k + 1` is
`pairMediant p (iteratedMediantTuple p q n k) = ((k - 1) p.1 + q.1, (k - 1) p.2 + q.2)`. -/
def iteratedMediantTuple (p q : ℕ × ℕ) (n : ℕ) (i : Fin n) : ℕ × ℕ :=
  if i.1 = 0 then p else ((i.1 - 1) * p.1 + q.1, (i.1 - 1) * p.2 + q.2)

/-- Definitional unfolding of `iteratedMediantTuple`. -/
lemma iteratedMediantTuple_def (p q : ℕ × ℕ) (n : ℕ) (i : Fin n) :
    iteratedMediantTuple p q n i =
      if i.1 = 0 then p else ((i.1 - 1) * p.1 + q.1, (i.1 - 1) * p.2 + q.2) := by rfl

/-- Stepwise mediant recurrence: for $1 \le k$ and $k + 1 < n$, entry $k + 1$ of
`iteratedMediantTuple p q n` equals `pairMediant p (iteratedMediantTuple p q n k)`. -/
lemma iteratedMediantTuple_succ_eq_pairMediant (p q : ℕ × ℕ) {n k : ℕ} (hk1 : 1 ≤ k)
    (hk : k + 1 < n) :
    iteratedMediantTuple p q n ⟨k + 1, hk⟩ =
      pairMediant p (iteratedMediantTuple p q n ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  have hk0 : k ≠ 0 := by omega
  have hk10 : k + 1 ≠ 0 := by omega
  rw [iteratedMediantTuple_def, iteratedMediantTuple_def]
  simp only [hk0, hk10, ↓reduceIte, pairMediant_def]
  have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
  rw [hsub]
  ext <;> dsimp only <;> ring

/-- Specializing `iteratedMediantTuple` to `(0, 1)` and `(1, 2)` ($0/1$ and $1/2$, consecutive in
$\mathcal{F}(2)$) recovers `firstSolutionTuple` verbatim, as noted at the end of the Second
Solution. -/
theorem iteratedMediantTuple_zero_one_one_two (n : ℕ) :
    iteratedMediantTuple (0, 1) (1, 2) n = firstSolutionTuple n := by
  funext i
  rw [iteratedMediantTuple_def, firstSolutionTuple_def]
  split_ifs with hi0
  · rfl
  · ext
    · simp
    · dsimp only; omega

/-- For any enchanted pair `AreEnchanted p q`, `iteratedMediantTuple p q n` is injective. -/
theorem injective_iteratedMediantTuple {p q : ℕ × ℕ} (henc : AreEnchanted p q) (n : ℕ) :
    Function.Injective (iteratedMediantTuple p q n) := by
  have hp_pos : 1 ≤ p.1 + p.2 := henc.one_le_sum_left
  intro i j hij
  rw [iteratedMediantTuple_def, iteratedMediantTuple_def] at hij
  split_ifs at hij with hi0 hj0 hj0
  · exact Fin.ext (by omega)
  · exfalso
    have hdet : pairDet p ((j.1 - 1) * p.1 + q.1, (j.1 - 1) * p.2 + q.2) = pairDet p q := by
      simp only [pairDet_def, Nat.cast_add, Nat.cast_mul]; ring
    have h0 : pairDet p ((j.1 - 1) * p.1 + q.1, (j.1 - 1) * p.2 + q.2) = 0 := by
      conv_lhs => arg 2; rw [← hij]
      exact pairDet_self p
    rw [h0] at hdet
    rw [areEnchanted_iff_pairDet, ← hdet, abs_zero] at henc
    exact zero_ne_one henc
  · exfalso
    have hdet : pairDet p ((i.1 - 1) * p.1 + q.1, (i.1 - 1) * p.2 + q.2) = pairDet p q := by
      simp only [pairDet_def, Nat.cast_add, Nat.cast_mul]; ring
    have h0 : pairDet p ((i.1 - 1) * p.1 + q.1, (i.1 - 1) * p.2 + q.2) = 0 := by
      conv_lhs => arg 2; rw [hij]
      exact pairDet_self p
    rw [h0] at hdet
    rw [areEnchanted_iff_pairDet, ← hdet, abs_zero] at henc
    exact zero_ne_one henc
  · rcases Prod.mk.inj hij with ⟨h1, h2⟩
    have hsum : (i.1 - 1) * (p.1 + p.2) = (j.1 - 1) * (p.1 + p.2) := by linarith
    have heq : i.1 - 1 = j.1 - 1 := Nat.eq_of_mul_eq_mul_right (by omega) hsum
    exact Fin.ext (by omega)

/-- Exact count for `iteratedMediantTuple`: starting from any enchanted pair `AreEnchanted p q`,
iterated mediant insertion yields $n$ distinct pairs with $2n - 3$ enchanted pairs for every
$n \ge 2$. -/
theorem enchantedOrderedPairCount_iteratedMediantTuple {p q : ℕ × ℕ} (henc : AreEnchanted p q)
    {n : ℕ} (hn : 2 ≤ n) :
    enchantedOrderedPairCount (iteratedMediantTuple p q n) = 2 * n - 3 := by
  have hiff : ∀ {i j : Fin n}, i < j →
      (AreEnchanted (iteratedMediantTuple p q n i) (iteratedMediantTuple p q n j) ↔
        AreEnchanted (firstSolutionTuple n i) (firstSolutionTuple n j)) := by
    intro i j hij
    rw [areEnchanted_firstSolutionTuple_iff hij]
    have hlt : i.1 < j.1 := hij
    rw [areEnchanted_iff_pairDet, iteratedMediantTuple_def, iteratedMediantTuple_def]
    split_ifs with hi0 hj0 hj0
    · omega
    · have hdet : pairDet p ((j.1 - 1) * p.1 + q.1, (j.1 - 1) * p.2 + q.2) = pairDet p q := by
        simp only [pairDet_def, Nat.cast_add, Nat.cast_mul]; ring
      rw [hdet]
      exact ⟨fun _ ↦ Or.inl hi0, fun _ ↦ henc⟩
    · omega
    · have hdet : pairDet ((i.1 - 1) * p.1 + q.1, (i.1 - 1) * p.2 + q.2)
          ((j.1 - 1) * p.1 + q.1, (j.1 - 1) * p.2 + q.2) =
          (((j.1 - 1 : ℕ) : ℤ) - ((i.1 - 1 : ℕ) : ℤ)) * pairDet q p := by
        simp only [pairDet_def, Nat.cast_add, Nat.cast_mul]; ring
      have hqp : |pairDet q p| = 1 := henc.symm
      rw [hdet, abs_mul, hqp, mul_one, abs_of_pos (by omega)]
      constructor
      · intro h1; exact Or.inr (by omega)
      · rintro (h0 | hsucc)
        · exact absurd h0 hi0
        · omega
  rw [enchantedOrderedPairCount_def, ← enchantedOrderedPairCount_firstSolutionTuple hn,
    enchantedOrderedPairCount_def]
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun hij ↦ hiff hij

/-- Starting from any consecutive Farey pair `Rat.IsConsecutiveFarey Q r r'`, iterated mediant
insertion produces an injective `Fin n`-tuple of nonnegative integer pairs with exactly $2n - 3$
enchanted pairs for every $n \ge 2$. -/
theorem exists_mediant_construction_of_isConsecutiveFarey {Q : ℕ} {r r' : ℚ}
    (h : Rat.IsConsecutiveFarey Q r r') {n : ℕ} (hn : 2 ≤ n) :
    let p : ℕ × ℕ := (r.num.natAbs, r.den)
    let q : ℕ × ℕ := (r'.num.natAbs, r'.den)
    Function.Injective (iteratedMediantTuple p q n) ∧
      enchantedOrderedPairCount (iteratedMediantTuple p q n) = 2 * n - 3 := by
  intro p q
  have henc := (pairMediant_eq_mediant_of_isConsecutiveFarey h).1
  exact ⟨injective_iteratedMediantTuple henc n,
    enchantedOrderedPairCount_iteratedMediantTuple henc hn⟩

/-! ### Main Extremal Theorems -/

/-- For every $n \ge 2$, the largest number of enchanted pairs among any finite set of $n$
nonnegative integer pairs is $2n - 3$. -/
theorem isGreatest_enchantedFinsetCount {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest {N : ℕ | ∃ S : Finset (ℕ × ℕ), S.card = n ∧ enchantedFinsetCount S = N}
      (2 * n - 3) := by
  refine ⟨?_, ?_⟩
  · refine ⟨Finset.univ.image (firstSolutionTuple n), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (injective_firstSolutionTuple n), Finset.card_fin]
    · rw [← enchantedOrderedPairCount_eq_enchantedFinsetCount (injective_firstSolutionTuple n),
        enchantedOrderedPairCount_firstSolutionTuple hn]
  · rintro N ⟨S, rfl, rfl⟩
    exact enchantedFinsetCount_le hn

/-- For every $n \ge 2$, the largest number of enchanted pairs $(i, j)$ ($i < j$) over all choices
of $n$ distinct ordered pairs of nonnegative integers $P : \mathrm{Fin}\ n \to \mathbb{N} \times
\mathbb{N}$ is $2n - 3$. -/
theorem isGreatest_enchantedOrderedPairCount {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest {N : ℕ | ∃ P : Fin n → ℕ × ℕ, Function.Injective P ∧ enchantedOrderedPairCount P = N}
      (2 * n - 3) := by
  rw [setOf_enchantedOrderedPairCount_eq_setOf_enchantedFinsetCount]
  exact isGreatest_enchantedFinsetCount hn

/-- For every $n \ge 2$, the largest number of enchanted index pairs $(i, j)$ with
$1 \le i < j \le n$ over all $1$-indexed choices of $n$ distinct ordered pairs of nonnegative
integers is $2n - 3$. -/
theorem isGreatest_enchantedOneIndexedCount {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest
      {N : ℕ | ∃ P : ℕ → ℕ × ℕ, Set.InjOn P (Set.Icc 1 n) ∧ enchantedOneIndexedCount n P = N}
      (2 * n - 3) := by
  rw [setOf_enchantedOneIndexedCount_eq_setOf_enchantedOrderedPairCount]
  exact isGreatest_enchantedOrderedPairCount hn

/-- Over all choices of $100$ distinct ordered pairs of nonnegative integers indexed by `Fin 100`,
the largest possible number of pairs $(i, j)$ with $i < j$ and $|a_i b_j - a_j b_i| = 1$ is
$197$. -/
theorem isGreatest_enchantedOrderedPairCount_100 :
    IsGreatest
      {N : ℕ | ∃ P : Fin 100 → ℕ × ℕ, Function.Injective P ∧ enchantedOrderedPairCount P = N}
      197 := by
  simpa using isGreatest_enchantedOrderedPairCount (n := 100) (by decide)

/-- Over all $1$-indexed choices of $100$ distinct ordered pairs of nonnegative integers
$(a_1, b_1), \dots, (a_{100}, b_{100})$, the largest possible number of pairs of integers $(i, j)$
satisfying $1 \le i < j \le 100$ and $|a_i b_j - a_j b_i| = 1$ is $197$. -/
theorem isGreatest_enchantedOneIndexedCount_100 :
    IsGreatest
      {N : ℕ | ∃ P : ℕ → ℕ × ℕ, Set.InjOn P (Set.Icc 1 100) ∧ enchantedOneIndexedCount 100 P = N}
      197 := by
  simpa using isGreatest_enchantedOneIndexedCount (n := 100) (by decide)

end Papers.arxiv_2404_11639
