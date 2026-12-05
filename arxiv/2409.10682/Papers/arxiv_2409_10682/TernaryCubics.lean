module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Kontorovich, Xin Zhang, "On the
   Local–Global Conjecture for Combinatorial Period Lengths of Closed Billiards on the Regular
   Pentagon", arXiv:2409.10682, https://arxiv.org/abs/2409.10682, DOI:
   https://doi.org/10.1093/imrn/rnaf227. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.MultiplicativeUpperBound
public import PaperLib.NumberTheory.Sieve.TwoStepPrime

import PaperLib.NumberTheory.Sieve.ThreeFormSieve
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ternary Cubics Linear in Each Variable

Formalization of Section `sec:cubics` of Kontorovich and Zhang, *On the Local–Global Conjecture for
Combinatorial Period Lengths of Closed Billiards on the Regular Pentagon* (`arXiv:2409.10682`):
general integral ternary cubics linear in each variable, the slice factorization identity, the
model cubic $F(x, y, z) = x y z + x + y + z$ on positive integers, exact arithmetic
characterizations of the first three slices $z = 1, 2, 3$, and the unconditional upper and lower
asymptotic bounds on the missed-value counts $\mathcal{N}^c(X)$ and $\mathcal{N}_z^c(X)$ for
$z = 1, 2, 3$.

## Main declarations

* `generalTernaryCubic`, `generalTernaryCubic_eq_slice`,
  `generalTernaryCubic_slice_factorization`, `generalTernaryCubic_slice_rat`,
  `exists_generalTernaryCubic_slice_iff`: general nonnegative integral ternary cubics linear in
  each variable and their reducible quadratic slice factorization.
* `modelCubic`, `modelCubicSlice`, `modelCubic_eq_generalTernaryCubic`, `modelCubic_zero_zero`,
  `ModelCubicPosSet`, `ModelCubicSliceSet`, `IsMissedUpToModelCubic`, `modelCubicMissedCount`,
  `modelCubicMissedUpToCount`, `modelCubicMissedCount_le_upTo`,
  `modelCubicMissedUpToCount_antitone`: the model cubic $F(x, y, z) = x y z + x + y + z$, its
  positive value set $\mathcal{N}$, slice images, and missed-value counting functions.
* `modelCubic_slice_one`, `mem_modelCubicSliceSet_one_iff`, `modelCubicMissedUpToCount_one_eq`,
  `modelCubicMissedUpToCount_one_le`, `modelCubicMissedCount_le_div_log`,
  `modelCubicMissedUpToCount_one_ge`: exact composite characterization of the $z = 1$ slice and
  matching $O(X / \log X)$ and $\Omega(X / \log X)$ bounds.
* `modelCubic_slice_two_id`, `not_mem_modelCubicSliceSet_two_iff`,
  `not_mem_modelCubicSliceSet_two_iff_isTwoStepPrime`,
  `modelCubicMissedUpToCount_two_le_add_twoStepPrimeCount`, `modelCubicMissedUpToCount_two_le`,
  `modelCubicMissedCount_le_div_log_sq`: Sophie Germain-type characterization of primes missed by
  $F_2$ and the $O(X / (\log X)^2)$ upper bound.
* `modelCubic_slice_three_id`, `not_exists_three_mul_add_one_mul_iff`,
  `not_mem_modelCubicSliceSet_three_iff`, `missed_upTo_three_iff`,
  `modelCubicMissedUpToCount_three_le`, `modelCubicMissedCount_le_log_log_div_log_cube`: exact
  characterization of numbers missed by $F_1, F_2, F_3$ and the unconditional
  $O(X \log \log X / (\log X)^3)$ upper bound via a three-linear-form Selberg sieve.

## Source correspondence

Corresponds to `arXiv:2409.10682` (`Submit.tex`), Section `sec:cubics` (general ternary cubics,
the model cubic $F(x, y, z) = x y z + x + y + z$, and the $z = 1, 2, 3$ slice analyses and
asymptotic bounds).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_10682

open PaperLib

/-! ### General integral ternary cubics linear in each variable -/

/-- General integral ternary cubic linear in each variable with nonnegative coefficients,
$F(x, y, z) = a x y z + b x y + c y z + d x z + e x + f y + g z + h$. -/
def generalTernaryCubic (a b c d e f g h x y z : ℕ) : ℕ :=
  a * x * y * z + b * x * y + c * y * z + d * x * z + e * x + f * y + g * z + h

/-- For fixed $z$, `generalTernaryCubic` is the bilinear-plus-linear quadratic
$F_z(x, y) = A x y + B x + C y + D$ with $A = a z + b$, $B = d z + e$, $C = c z + f$, and
$D = g z + h$. -/
theorem generalTernaryCubic_eq_slice (a b c d e f g h x y z : ℕ) :
    generalTernaryCubic a b c d e f g h x y z =
      (a * z + b) * x * y + (d * z + e) * x + (c * z + f) * y + (g * z + h) := by
  simp only [generalTernaryCubic]; ring

/-- Integral slice factorization identity for a ternary cubic linear in each variable:
$A F_z(x, y) - (A D - B C) = (A x + C)(A y + B)$ in $\mathbb{Z}$, where $A = a z + b$,
$B = d z + e$, $C = c z + f$, and $D = g z + h$. -/
theorem generalTernaryCubic_slice_factorization (a b c d e f g h x y z : ℕ) :
    ((a * z + b : ℕ) : ℤ) * (generalTernaryCubic a b c d e f g h x y z : ℤ) -
      (((a * z + b : ℕ) : ℤ) * ((g * z + h : ℕ) : ℤ) -
        ((d * z + e : ℕ) : ℤ) * ((c * z + f : ℕ) : ℤ)) =
      (((a * z + b : ℕ) : ℤ) * (x : ℤ) + ((c * z + f : ℕ) : ℤ)) *
        (((a * z + b : ℕ) : ℤ) * (y : ℤ) + ((d * z + e : ℕ) : ℤ)) := by
  simp only [generalTernaryCubic]; push_cast; ring

/-- Rational slice factorization identity
$F_z(x, y) = ((A x + C)(A y + B) + A D - B C) / A$ in $\mathbb{Q}$ when $A = a z + b \ne 0$. -/
theorem generalTernaryCubic_slice_rat (a b c d e f g h x y z : ℕ) (hA : a * z + b ≠ 0) :
    (generalTernaryCubic a b c d e f g h x y z : ℚ) =
      ((((a * z + b : ℕ) : ℚ) * (x : ℚ) + ((c * z + f : ℕ) : ℚ)) *
        (((a * z + b : ℕ) : ℚ) * (y : ℚ) + ((d * z + e : ℕ) : ℚ)) +
        (((a * z + b : ℕ) : ℚ) * ((g * z + h : ℕ) : ℚ) -
          ((d * z + e : ℕ) : ℚ) * ((c * z + f : ℕ) : ℚ))) /
        ((a * z + b : ℕ) : ℚ) := by
  have hA_ne : ((a * z + b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hA
  simp only [generalTernaryCubic]; field_simp [hA_ne]; push_cast; ring

/-- Positive-integer representation characterization for a fixed $z$-slice with $A = a z + b \ge 1$:
$n = F_z(x, y)$ for some $x, y \ge 1$ if and only if $A n - (A D - B C) = (A x + B)(A y + C)$ for
some $x, y \ge 1$. -/
theorem exists_generalTernaryCubic_slice_iff (a b c d e f g h z n : ℕ) (hA : 1 ≤ a * z + b) :
    (∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ generalTernaryCubic a b c d e f g h x y z = n) ↔
      (∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧
        ((a * z + b : ℕ) : ℤ) * (n : ℤ) -
          (((a * z + b : ℕ) : ℤ) * ((g * z + h : ℕ) : ℤ) -
            ((d * z + e : ℕ) : ℤ) * ((c * z + f : ℕ) : ℤ)) =
          (((a * z + b : ℕ) : ℤ) * (x : ℤ) + ((d * z + e : ℕ) : ℤ)) *
            (((a * z + b : ℕ) : ℤ) * (y : ℤ) + ((c * z + f : ℕ) : ℤ))) := by
  have hA_ne : ((a * z + b : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (by omega : a * z + b ≠ 0)
  constructor
  · rintro ⟨x, y, hx, hy, hF⟩
    refine ⟨y, x, hy, hx, ?_⟩
    rw [← hF, generalTernaryCubic_slice_factorization]; ring
  · rintro ⟨x, y, hx, hy, hid⟩
    refine ⟨y, x, hy, hx, ?_⟩
    have hfac := generalTernaryCubic_slice_factorization a b c d e f g h y x z
    have hmul : ((a * z + b : ℕ) : ℤ) * (generalTernaryCubic a b c d e f g h y x z : ℤ) =
        ((a * z + b : ℕ) : ℤ) * (n : ℤ) := by
      linarith [show (((a * z + b : ℕ) : ℤ) * (y : ℤ) + ((c * z + f : ℕ) : ℤ)) *
          (((a * z + b : ℕ) : ℤ) * (x : ℤ) + ((d * z + e : ℕ) : ℤ)) =
          (((a * z + b : ℕ) : ℤ) * (x : ℤ) + ((d * z + e : ℕ) : ℤ)) *
            (((a * z + b : ℕ) : ℤ) * (y : ℤ) + ((c * z + f : ℕ) : ℤ)) by ring]
    exact Int.ofNat.inj (mul_left_cancel₀ hA_ne hmul)

/-! ### The model ternary cubic $F(x, y, z) = x y z + x + y + z$ -/

/-- The model ternary cubic $F(x, y, z) = x y z + x + y + z$. -/
def modelCubic (x y z : ℕ) : ℕ :=
  x * y * z + x + y + z

/-- The $z$-slice $F_z(x, y) = F(x, y, z) = z x y + x + y + z$ of the model ternary cubic. -/
def modelCubicSlice (z x y : ℕ) : ℕ :=
  modelCubic x y z

/-- The model cubic is the specialization of `generalTernaryCubic` to
$(a, b, c, d, e, f, g, h) = (1, 0, 0, 0, 1, 1, 1, 0)$. -/
theorem modelCubic_eq_generalTernaryCubic (x y z : ℕ) :
    modelCubic x y z = generalTernaryCubic 1 0 0 0 1 1 1 0 x y z := by
  simp only [modelCubic, generalTernaryCubic]; ring

/-- Nonnegative triviality of the model cubic: allowing $x = y = 0$ gives $F(0, 0, z) = z$, so
every natural number is represented on $\mathbb{N}^3$. -/
theorem modelCubic_zero_zero (z : ℕ) : modelCubic 0 0 z = z := by
  simp [modelCubic]

/-- The set $\mathcal{N} = F(\mathbb{Z}_{\ge 1}, \mathbb{Z}_{\ge 1}, \mathbb{Z}_{\ge 1})$ of
natural numbers positively represented by the model ternary cubic. -/
def ModelCubicPosSet : Set ℕ :=
  {n : ℕ | ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ modelCubic x y z = n}

/-- The set of natural numbers positively represented by the $j$-th slice $F_j(x, y)$ for
$x, y \ge 1$. -/
def ModelCubicSliceSet (j : ℕ) : Set ℕ :=
  {n : ℕ | ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ modelCubic x y j = n}

/-- Bounded-search characterization of membership in `ModelCubicPosSet`. -/
lemma mem_modelCubicPosSet_iff_exists_Icc {n : ℕ} :
    n ∈ ModelCubicPosSet ↔
      ∃ x ∈ Finset.Icc 1 n, ∃ y ∈ Finset.Icc 1 n, ∃ z ∈ Finset.Icc 1 n, modelCubic x y z = n := by
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, hF⟩
    have hxn : x ≤ n := by rw [← hF]; dsimp only [modelCubic]; omega
    have hyn : y ≤ n := by rw [← hF]; dsimp only [modelCubic]; omega
    have hzn : z ≤ n := by rw [← hF]; dsimp only [modelCubic]; omega
    exact ⟨x, Finset.mem_Icc.mpr ⟨hx, hxn⟩, y, Finset.mem_Icc.mpr ⟨hy, hyn⟩,
      z, Finset.mem_Icc.mpr ⟨hz, hzn⟩, hF⟩
  · rintro ⟨x, hx, y, hy, z, hz, hF⟩
    exact ⟨x, y, z, (Finset.mem_Icc.mp hx).1, (Finset.mem_Icc.mp hy).1,
      (Finset.mem_Icc.mp hz).1, hF⟩

/-- Bounded-search characterization of membership in `ModelCubicSliceSet`. -/
lemma mem_modelCubicSliceSet_iff_exists_Icc {j n : ℕ} :
    n ∈ ModelCubicSliceSet j ↔
      ∃ x ∈ Finset.Icc 1 n, ∃ y ∈ Finset.Icc 1 n, modelCubic x y j = n := by
  constructor
  · rintro ⟨x, y, hx, hy, hF⟩
    have hxn : x ≤ n := by rw [← hF]; dsimp only [modelCubic]; omega
    have hyn : y ≤ n := by rw [← hF]; dsimp only [modelCubic]; omega
    exact ⟨x, Finset.mem_Icc.mpr ⟨hx, hxn⟩, y, Finset.mem_Icc.mpr ⟨hy, hyn⟩, hF⟩
  · rintro ⟨x, hx, y, hy, hF⟩
    exact ⟨x, y, (Finset.mem_Icc.mp hx).1, (Finset.mem_Icc.mp hy).1, hF⟩

/-- Constructive decidability of membership in `ModelCubicPosSet`. -/
instance instDecidableMemModelCubicPosSet (n : ℕ) : Decidable (n ∈ ModelCubicPosSet) :=
  decidable_of_iff
    (∃ x ∈ Finset.Icc 1 n, ∃ y ∈ Finset.Icc 1 n, ∃ z ∈ Finset.Icc 1 n, modelCubic x y z = n)
    mem_modelCubicPosSet_iff_exists_Icc.symm

/-- Constructive decidability of membership in `ModelCubicSliceSet j`. -/
instance instDecidableMemModelCubicSliceSet (j n : ℕ) : Decidable (n ∈ ModelCubicSliceSet j) :=
  decidable_of_iff
    (∃ x ∈ Finset.Icc 1 n, ∃ y ∈ Finset.Icc 1 n, modelCubic x y j = n)
    mem_modelCubicSliceSet_iff_exists_Icc.symm

/-- Predicate that a natural number $n$ is not positively represented by any slice $F_j$ with
$1 \le j \le z$. -/
def IsMissedUpToModelCubic (z n : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ z → n ∉ ModelCubicSliceSet j

/-- Logical unfolding of `IsMissedUpToModelCubic`. -/
@[simp] lemma isMissedUpToModelCubic_iff {z n : ℕ} :
    IsMissedUpToModelCubic z n ↔ ∀ j : ℕ, 1 ≤ j → j ≤ z → n ∉ ModelCubicSliceSet j :=
  Iff.rfl

/-- Constructive decidability of `IsMissedUpToModelCubic`. -/
instance instDecidableIsMissedUpToModelCubic (z n : ℕ) : Decidable (IsMissedUpToModelCubic z n) :=
  decidable_of_iff
    (((Finset.Icc 1 z).filter (fun j ↦ n ∈ ModelCubicSliceSet j)).card = 0) <| by
    simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_Icc,
      IsMissedUpToModelCubic]
    exact ⟨fun h _ hj1 hjz ↦ h ⟨hj1, hjz⟩, fun h _ ⟨hj1, hjz⟩ ↦ h _ hj1 hjz⟩

/-- Every positive slice image `ModelCubicSliceSet j` ($j \ge 1$) is contained in
`ModelCubicPosSet`. -/
theorem modelCubicSliceSet_subset_posSet {j : ℕ} (hj : 1 ≤ j) :
    ModelCubicSliceSet j ⊆ ModelCubicPosSet := by
  rintro n ⟨x, y, hx, hy, hF⟩
  exact ⟨x, y, j, hx, hy, hj, hF⟩

/-- Positive witness for `ModelCubicPosSet`: $F(1, 1, 1) = 4 \in \mathcal{N}$. -/
theorem four_mem_modelCubicPosSet : 4 ∈ ModelCubicPosSet :=
  ⟨1, 1, 1, le_rfl, le_rfl, le_rfl, rfl⟩

/-- Negative witness for `ModelCubicPosSet`: $5 \notin \mathcal{N}$. -/
theorem five_not_mem_modelCubicPosSet : 5 ∉ ModelCubicPosSet := by
  decide

/-- Missed-value counting function $\mathcal{N}^c(X) = \#([1, X] \setminus \mathcal{N})$ of
integers $1 \le n \le \lfloor X \rfloor_+$ not positively represented by $F(x, y, z)$. -/
noncomputable def modelCubicMissedCount (X : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ n ∉ ModelCubicPosSet)).card

/-- Truncated missed-value counting function $\mathcal{N}_z^c(X)$ of integers
$1 \le n \le \lfloor X \rfloor_+$ not represented by any slice $F_j$ for $1 \le j \le z$. -/
noncomputable def modelCubicMissedUpToCount (z : ℕ) (X : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊X⌋₊).filter (IsMissedUpToModelCubic z)).card

/-- For every cutoff $z \in \mathbb{N}$ and real $X$, $\mathcal{N}^c(X) \le \mathcal{N}_z^c(X)$. -/
theorem modelCubicMissedCount_le_upTo (z : ℕ) (X : ℝ) :
    modelCubicMissedCount X ≤ modelCubicMissedUpToCount z X := by
  refine Finset.card_le_card fun n hn ↦ ?_
  rcases Finset.mem_filter.mp hn with ⟨hI, hnot⟩
  exact Finset.mem_filter.mpr ⟨hI, fun j hj1 _ hmem ↦
    hnot (modelCubicSliceSet_subset_posSet hj1 hmem)⟩

/-- Antitonicity of `modelCubicMissedUpToCount` in the slice cutoff $z$: including more slices can
only decrease the number of missed values. -/
theorem modelCubicMissedUpToCount_antitone {z₁ z₂ : ℕ} (h : z₁ ≤ z₂) (X : ℝ) :
    modelCubicMissedUpToCount z₂ X ≤ modelCubicMissedUpToCount z₁ X := by
  refine Finset.card_le_card fun n hn ↦ ?_
  rcases Finset.mem_filter.mp hn with ⟨hI, hnot⟩
  exact Finset.mem_filter.mpr ⟨hI, fun j hj1 hjz ↦ hnot j hj1 (hjz.trans h)⟩

/-! ### Slice $z = 1$: composite characterization and $\Theta(X / \log X)$ bounds -/

/-- Algebraic factorization of the $z = 1$ slice: $F_1(x, y) = (x + 1)(y + 1)$. -/
theorem modelCubic_slice_one (x y : ℕ) : modelCubic x y 1 = (x + 1) * (y + 1) := by
  simp only [modelCubic]; ring

/-- Exact characterization of the $z = 1$ slice: a natural number $n$ is positively represented by
$F_1(x, y) = (x + 1)(y + 1)$ if and only if $n$ is composite ($1 < n$ and $\neg n.\mathrm{Prime}$).
-/
theorem mem_modelCubicSliceSet_one_iff {n : ℕ} :
    n ∈ ModelCubicSliceSet 1 ↔ 1 < n ∧ ¬ n.Prime := by
  constructor
  · rintro ⟨x, y, hx, hy, hF⟩
    rw [modelCubic_slice_one] at hF
    refine ⟨by nlinarith, fun hpr ↦ ?_⟩
    exact Nat.not_prime_mul (by omega : x + 1 ≠ 1) (by omega : y + 1 ≠ 1) (hF ▸ hpr)
  · rintro ⟨hn1, hnpr⟩
    set d : ℕ := n.minFac
    have hd_pr : d.Prime := Nat.minFac_prime (by omega)
    have hd_dvd : d ∣ n := Nat.minFac_dvd n
    set q : ℕ := n / d
    have hmul : d * q = n := Nat.mul_div_cancel' hd_dvd
    have hq_ge : 2 ≤ q := by
      by_contra hlt
      have hq_lt : q < 2 := Nat.lt_of_not_le hlt
      have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
      have hq1 : q = 1 := le_antisymm (Nat.lt_succ_iff.mp hq_lt) hq_pos
      rw [hq1, mul_one] at hmul
      exact hnpr (hmul ▸ hd_pr)
    refine ⟨d - 1, q - 1, by have := hd_pr.two_le; omega, by omega, ?_⟩
    rw [modelCubic_slice_one, Nat.sub_add_cancel hd_pr.one_le, Nat.sub_add_cancel (by omega)]
    exact hmul

/-- Exact count of integers in $[1, \lfloor X \rfloor_+]$ missed by the $z = 1$ slice: for
$X \ge 1$, $\mathcal{N}_1^c(X) = 1 + \pi(\lfloor X \rfloor_+)$. -/
theorem modelCubicMissedUpToCount_one_eq {X : ℝ} (hX : 1 ≤ X) :
    modelCubicMissedUpToCount 1 X = 1 + (Nat.primesLE ⌊X⌋₊).card := by
  have h1_le : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  have hset : (Finset.Icc 1 ⌊X⌋₊).filter (IsMissedUpToModelCubic 1) =
      insert 1 (Nat.primesLE ⌊X⌋₊) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, isMissedUpToModelCubic_iff, Finset.mem_insert,
      Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hn1, hnfl⟩, hall⟩
      have h1 := hall 1 le_rfl le_rfl
      rcases eq_or_lt_of_le hn1 with rfl | hlt
      · exact Or.inl rfl
      · refine Or.inr ⟨hnfl, ?_⟩
        by_contra hnp
        exact h1 (mem_modelCubicSliceSet_one_iff.mpr ⟨hlt, hnp⟩)
    · rintro (rfl | ⟨hnfl, hpr⟩)
      · exact ⟨⟨le_rfl, h1_le⟩, fun j hj1 hj2 h ↦ by
          have : j = 1 := by omega
          subst this; exact (lt_irrefl 1) (mem_modelCubicSliceSet_one_iff.mp h).1⟩
      · exact ⟨⟨hpr.one_le, hnfl⟩, fun j hj1 hj2 h ↦ by
          have : j = 1 := by omega
          subst this; exact (mem_modelCubicSliceSet_one_iff.mp h).2 hpr⟩
  rw [modelCubicMissedUpToCount, hset, Finset.card_insert_of_notMem, add_comm]
  intro h1
  exact Nat.not_prime_one (Nat.mem_primesLE.mp h1).2

/-- Upper bound for the $z = 1$ slice: $\mathcal{N}_1^c(X) \ll X / \log X$ for all $X \ge 3$. -/
theorem modelCubicMissedUpToCount_one_le :
    ∃ C > 0, ∀ X : ℝ, 3 ≤ X →
      (modelCubicMissedUpToCount 1 X : ℝ) ≤ C * X / Real.log X := by
  refine ⟨6, by norm_num, fun X hX ↦ ?_⟩
  have hXpos : 0 < X := by linarith
  have hlog_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have h1_le : (1 : ℝ) ≤ X / Real.log X := by
    rw [le_div_iff₀ hlog_pos, one_mul]
    linarith [Real.log_le_sub_one_of_pos hXpos]
  rw [modelCubicMissedUpToCount_one_eq (by linarith : (1 : ℝ) ≤ X), Nat.cast_add, Nat.cast_one]
  have hpi := Nat.card_primesLE_le_div_log hX
  linarith [show 6 * X / Real.log X = X / Real.log X + 5 * X / Real.log X by ring]

/-- First-slice upper bound for the full missed-value count: $\mathcal{N}^c(X) \ll X / \log X$ for
all $X \ge 3$. -/
theorem modelCubicMissedCount_le_div_log :
    ∃ C > 0, ∀ X : ℝ, 3 ≤ X →
      (modelCubicMissedCount X : ℝ) ≤ C * X / Real.log X := by
  obtain ⟨C, hC, hbd⟩ := modelCubicMissedUpToCount_one_le
  exact ⟨C, hC, fun X hX ↦ (Nat.cast_le.mpr (modelCubicMissedCount_le_upTo 1 X)).trans (hbd X hX)⟩

/-- Matching lower bound for the $z = 1$ slice: $\mathcal{N}_1^c(X) \gg X / \log X$ for all
sufficiently large $X$. -/
theorem modelCubicMissedUpToCount_one_ge :
    ∃ c > 0, ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      c * X / Real.log X ≤ (modelCubicMissedUpToCount 1 X : ℝ) := by
  obtain ⟨c, hc, X₀, hX₀, hge⟩ := Nat.exists_prime_mod_card_ge (d := 1) le_rfl (a := 1)
    isCoprime_one_left
  refine ⟨c, hc, X₀, hX₀, fun X hX ↦ ?_⟩
  have h1 := hge X hX
  rw [Nat.primesMod_one_left] at h1
  rw [modelCubicMissedUpToCount_one_eq (by linarith), Nat.cast_add, Nat.cast_one]
  linarith

/-! ### Slice $z = 2$: two-step prime characterization and $O(X / (\log X)^2)$ bound -/

/-- Algebraic identity for the $z = 2$ slice: $2 F_2(x, y) = (2 x + 1)(2 y + 1) + 3$. -/
theorem modelCubic_slice_two_id (x y : ℕ) :
    2 * modelCubic x y 2 = (2 * x + 1) * (2 * y + 1) + 3 := by
  simp only [modelCubic]; ring

/-- Exact characterization of integers $n \ge 3$ missed by the $z = 2$ slice:
$n \notin F_2(\mathbb{Z}_{\ge 1}, \mathbb{Z}_{\ge 1})$ if and only if $2 n - 3$ is prime. -/
theorem not_mem_modelCubicSliceSet_two_iff {n : ℕ} (hn : 3 ≤ n) :
    n ∉ ModelCubicSliceSet 2 ↔ (2 * n - 3).Prime := by
  set m : ℕ := 2 * n - 3
  have hm3 : 3 ≤ m := by omega
  have hm_odd : m % 2 = 1 := by omega
  constructor
  · intro hnot
    by_contra hnotpr
    set d : ℕ := m.minFac
    have hd_pr : d.Prime := Nat.minFac_prime (by omega)
    have hd_dvd : d ∣ m := Nat.minFac_dvd m
    set q : ℕ := m / d
    have hmul : d * q = m := Nat.mul_div_cancel' hd_dvd
    have hq_ge : 2 ≤ q := by
      by_contra hlt
      have hq_lt : q < 2 := Nat.lt_of_not_le hlt
      have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
      have hq1 : q = 1 := le_antisymm (Nat.lt_succ_iff.mp hq_lt) hq_pos
      rw [hq1, mul_one] at hmul
      exact hnotpr (hmul ▸ hd_pr)
    have hd_odd : d % 2 = 1 := by
      have hmod : (d * q) % 2 = 1 := hmul.symm ▸ hm_odd
      rw [Nat.mul_mod] at hmod
      by_contra h0
      have hd0 : d % 2 = 0 := by omega
      rw [hd0, zero_mul, Nat.zero_mod] at hmod
      omega
    have hq_odd : q % 2 = 1 := by
      have hmod : (d * q) % 2 = 1 := hmul.symm ▸ hm_odd
      rw [Nat.mul_mod] at hmod
      by_contra h0
      have hq0 : q % 2 = 0 := by omega
      rw [hq0, mul_zero, Nat.zero_mod] at hmod
      omega
    have hd3 : 3 ≤ d := by have := hd_pr.two_le; omega
    have hq3 : 3 ≤ q := by omega
    refine hnot ⟨(d - 1) / 2, (q - 1) / 2, by omega, by omega, ?_⟩
    have h2 : 2 * modelCubic ((d - 1) / 2) ((q - 1) / 2) 2 = 2 * n := by
      rw [modelCubic_slice_two_id]
      have hx : 2 * ((d - 1) / 2) + 1 = d := by omega
      have hy : 2 * ((q - 1) / 2) + 1 = q := by omega
      rw [hx, hy, hmul]; omega
    omega
  · rintro hpr ⟨x, y, hx, hy, hF⟩
    have h2 := modelCubic_slice_two_id x y
    rw [hF] at h2
    have hm_eq : (2 * x + 1) * (2 * y + 1) = m := by omega
    exact Nat.not_prime_mul (by omega : 2 * x + 1 ≠ 1) (by omega : 2 * y + 1 ≠ 1) (hm_eq ▸ hpr)

/-- Equivalence with $(2, -3)$-two-step primes: a prime $p \ge 3$ is missed by $F_2$ if and only
if `Nat.IsTwoStepPrime 2 (-3) p`. -/
theorem not_mem_modelCubicSliceSet_two_iff_isTwoStepPrime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    p ∉ ModelCubicSliceSet 2 ↔ Nat.IsTwoStepPrime 2 (-3) p := by
  rw [not_mem_modelCubicSliceSet_two_iff hp3, Nat.isTwoStepPrime_iff]
  simp only [Nat.cast_ofNat]
  have hpos : (0 : ℤ) < 2 * (p : ℤ) + (-3) := by omega
  have habs : (2 * (p : ℤ) + (-3)).natAbs = 2 * p - 3 := by omega
  rw [habs]
  exact ⟨fun h ↦ ⟨hp, hpos, h⟩, fun h ↦ h.2.2⟩

/-- Pointwise counting reduction for the $z = 2$ slice: every $n \in [1, \lfloor X \rfloor_+]$
missed by both $F_1$ and $F_2$ is either $1$, $2$, or a $(2, -3)$-two-step prime. -/
theorem modelCubicMissedUpToCount_two_le_add_twoStepPrimeCount (X : ℝ) :
    modelCubicMissedUpToCount 2 X ≤ 2 + Nat.twoStepPrimeCount 2 (-3) X := by
  rw [modelCubicMissedUpToCount, Nat.twoStepPrimeCount_def]
  have hsub : (Finset.Icc 1 ⌊X⌋₊).filter (IsMissedUpToModelCubic 2) ⊆
      ({1, 2} : Finset ℕ) ∪ (Finset.Ioc 0 ⌊X⌋₊).filter (Nat.IsTwoStepPrime 2 (-3)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hI, hall⟩
    rcases Finset.mem_Icc.mp hI with ⟨hn1, hnfl⟩
    by_cases hle2 : n ≤ 2
    · exact Finset.mem_union_left _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    · have hpr : n.Prime := by
        by_contra hnp
        exact hall 1 le_rfl (by decide) (mem_modelCubicSliceSet_one_iff.mpr ⟨by omega, hnp⟩)
      have hts : Nat.IsTwoStepPrime 2 (-3) n :=
        (not_mem_modelCubicSliceSet_two_iff_isTwoStepPrime hpr (by omega)).mp
          (hall 2 (by decide) le_rfl)
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hnfl⟩, hts⟩)
  calc ((Finset.Icc 1 ⌊X⌋₊).filter (IsMissedUpToModelCubic 2)).card
      ≤ (({1, 2} : Finset ℕ) ∪ (Finset.Ioc 0 ⌊X⌋₊).filter (Nat.IsTwoStepPrime 2 (-3))).card :=
        Finset.card_le_card hsub
    _ ≤ ({1, 2} : Finset ℕ).card +
        ((Finset.Ioc 0 ⌊X⌋₊).filter (Nat.IsTwoStepPrime 2 (-3))).card :=
        Finset.card_union_le _ _
    _ = 2 + ((Finset.Ioc 0 ⌊X⌋₊).filter (Nat.IsTwoStepPrime 2 (-3))).card := by
        rw [Finset.card_pair (by decide : (1 : ℕ) ≠ 2)]

private lemma log_sq_le_self {X : ℝ} (hX : 3 ≤ X) : (Real.log X) ^ 2 ≤ X := by
  have hXpos : 0 < X := by linarith
  have hsq : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
  have h1 := Real.log_le_sub_one_of_pos (div_pos hsq zero_lt_two)
  rw [Real.log_div hsq.ne' two_ne_zero] at h1
  have hlog_le : Real.log X ≤ Real.sqrt X := by
    have h2 : Real.log X = 2 * Real.log (Real.sqrt X) := by
      rw [Real.log_sqrt hXpos.le]; ring
    linarith [Real.log_two_le_one]
  have hsq_le := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 2
  rwa [Real.sq_sqrt hXpos.le] at hsq_le

/-- Upper bound for the $z = 2$ slice: $\mathcal{N}_2^c(X) \ll X / (\log X)^2$ for all $X \ge 3$. -/
theorem modelCubicMissedUpToCount_two_le :
    ∃ C > 0, ∀ X : ℝ, 3 ≤ X →
      (modelCubicMissedUpToCount 2 X : ℝ) ≤ C * X / (Real.log X) ^ 2 := by
  let C₂ : ℝ := 2 + (2 : ℝ) ^ 16 * (((2 * 2 * (-3 : ℤ).natAbs : ℕ) : ℝ) /
    (2 * 2 * (-3 : ℤ).natAbs).totient) ^ 2
  refine ⟨C₂, by dsimp [C₂]; positivity, fun X hX ↦ ?_⟩
  have hlog_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have h2_le : (2 : ℝ) ≤ 2 * X / (Real.log X) ^ 2 := by
    rw [le_div_iff₀ (pow_pos hlog_pos 2)]
    linarith [log_sq_le_self hX]
  have hts := Nat.twoStepPrimeCount_le (k := 2) (by decide) (r := -3) (by decide) hX
  have hle : (modelCubicMissedUpToCount 2 X : ℝ) ≤ 2 + (Nat.twoStepPrimeCount 2 (-3) X : ℝ) := by
    exact_mod_cast modelCubicMissedUpToCount_two_le_add_twoStepPrimeCount X
  calc (modelCubicMissedUpToCount 2 X : ℝ)
      ≤ 2 + (Nat.twoStepPrimeCount 2 (-3) X : ℝ) := hle
    _ ≤ 2 * X / (Real.log X) ^ 2 +
        (2 : ℝ) ^ 16 * (((2 * 2 * (-3 : ℤ).natAbs : ℕ) : ℝ) /
          (2 * 2 * (-3 : ℤ).natAbs).totient) ^ 2 * (X / (Real.log X) ^ 2) :=
        add_le_add h2_le hts
    _ = C₂ * X / (Real.log X) ^ 2 := by dsimp [C₂]; ring

/-- Second-slice upper bound for the full missed-value count:
$\mathcal{N}^c(X) \ll X / (\log X)^2$ for all $X \ge 3$. -/
theorem modelCubicMissedCount_le_div_log_sq :
    ∃ C > 0, ∀ X : ℝ, 3 ≤ X →
      (modelCubicMissedCount X : ℝ) ≤ C * X / (Real.log X) ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := modelCubicMissedUpToCount_two_le
  exact ⟨C, hC, fun X hX ↦ (Nat.cast_le.mpr (modelCubicMissedCount_le_upTo 2 X)).trans (hbd X hX)⟩

/-! ### Slice $z = 3$: arithmetic characterization and $O(X \log \log X / (\log X)^3)$ bound -/

/-- Algebraic identity for the $z = 3$ slice: $3 F_3(x, y) = (3 x + 1)(3 y + 1) + 8$. -/
theorem modelCubic_slice_three_id (x y : ℕ) :
    3 * modelCubic x y 3 = (3 * x + 1) * (3 * y + 1) + 8 := by
  simp only [modelCubic]; ring

private lemma list_prod_mod_three_of_all_two (L : List ℕ) (hL : ∀ q ∈ L, q % 3 = 2) :
    L.prod % 3 = 2 ^ L.length % 3 := by
  induction L with
  | nil => simp
  | cons q t ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ']
    rw [Nat.mul_mod, hL q (List.mem_cons_self ..),
      ih fun r hr ↦ hL r (List.mem_cons_of_mem q hr)]
    conv_rhs => rw [Nat.mul_mod]

private lemma two_pow_mod_three_eq_one_imp_even {k : ℕ} (hk : 2 ^ k % 3 = 1) : k % 2 = 0 := by
  have hmod : ∀ n : ℕ, 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := fun n ↦ by
    induction n with
    | zero => decide
    | succ m ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      split_ifs with hm <;> omega
  rw [hmod] at hk
  split_ifs at hk with h
  · exact h
  · omega

private lemma four_le_prod_of_two_le_length {L : List ℕ} (hlen : 2 ≤ L.length)
    (hge : ∀ q ∈ L, 2 ≤ q) : 4 ≤ L.prod := by
  match L with
  | [] => simp at hlen
  | [_] => simp at hlen
  | a :: b :: t =>
    simp only [List.prod_cons]
    have ha : 2 ≤ a := hge a (List.mem_cons_self ..)
    have hb : 2 ≤ b := hge b (List.mem_cons_of_mem a (List.mem_cons_self ..))
    have ht : 1 ≤ t.prod := by
      have : ∀ l : List ℕ, (∀ q ∈ l, 1 ≤ q) → 1 ≤ l.prod := fun l ↦ by
        induction l with
        | nil => intro _; exact le_rfl
        | cons x xs ih =>
          intro hxs
          rw [List.prod_cons]
          exact Nat.mul_pos (hxs x (List.mem_cons_self ..))
            (ih fun r hr ↦ hxs r (List.mem_cons_of_mem x hr))
      exact this t fun r hr ↦ by
        have := hge r (List.mem_cons_of_mem a (List.mem_cons_of_mem b hr)); omega
    have hbt : 2 ≤ b * t.prod := by nlinarith
    nlinarith

/-- Exact characterization of integers $m > 1$ with $m \equiv 1 \pmod 3$ that have no
representation $m = (3 x + 1)(3 y + 1)$ with $x, y \ge 1$: they are precisely the primes
$m \equiv 1 \pmod 3$ and the products $m = q_1 q_2$ of two primes $q_1, q_2 \equiv 2 \pmod 3$. -/
theorem not_exists_three_mul_add_one_mul_iff {m : ℕ} (hm1 : 1 < m) (hm3 : m % 3 = 1) :
    (¬ ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ (3 * x + 1) * (3 * y + 1) = m) ↔
      (m.Prime ∧ m % 3 = 1) ∨
        (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ % 3 = 2 ∧ q₂ % 3 = 2 ∧ m = q₁ * q₂) := by
  constructor
  · intro hnot
    by_cases hpr : m.Prime
    · exact Or.inl ⟨hpr, hm3⟩
    · right
      set L := m.primeFactorsList
      have hprod : L.prod = m := Nat.prod_primeFactorsList (by omega)
      have hLpr : ∀ q ∈ L, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactorsList hq
      have hno1 : ∀ q ∈ L, q % 3 ≠ 1 := by
        intro q hq hq1
        have hqpr := hLpr q hq
        have hqdvd : q ∣ m := Nat.dvd_of_mem_primeFactorsList hq
        have hq4 : 4 ≤ q := by have := hqpr.two_le; omega
        set b : ℕ := m / q
        have hqb : q * b = m := Nat.mul_div_cancel' hqdvd
        have hb1 : 1 < b := by
          by_contra hle
          have hb_le : b ≤ 1 := Nat.le_of_not_lt hle
          have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hqb; omega
          have hb_eq : b = 1 := le_antisymm hb_le hb_pos
          rw [hb_eq, mul_one] at hqb
          exact hpr (hqb ▸ hqpr)
        have hb3 : b % 3 = 1 := by
          have : (q * b) % 3 = 1 := hqb.symm ▸ hm3
          rw [Nat.mul_mod, hq1] at this; omega
        have hb4 : 4 ≤ b := by omega
        refine hnot ⟨(q - 1) / 3, (b - 1) / 3, by omega, by omega, ?_⟩
        have hx : 3 * ((q - 1) / 3) + 1 = q := by omega
        have hy : 3 * ((b - 1) / 3) + 1 = b := by omega
        rw [hx, hy, hqb]
      have hall2 : ∀ q ∈ L, q % 3 = 2 := fun q hq ↦ by
        have hqpr := hLpr q hq
        have hne1 := hno1 q hq
        have hne3 : q ≠ 3 := fun h3 ↦ by
          have : 3 ∣ m := h3 ▸ Nat.dvd_of_mem_primeFactorsList hq; omega
        have hne0 : q % 3 ≠ 0 := fun h0 ↦ by
          have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
          exact hne3 ((hqpr.eq_one_or_self_of_dvd 3 h3q).resolve_left (by decide)).symm
        omega
      have hlen_ge2 : 2 ≤ L.length := by
        rcases hL : L with _ | ⟨q, _ | ⟨q₂, t⟩⟩
        · rw [hL, List.prod_nil] at hprod; omega
        · rw [hL, List.prod_singleton] at hprod
          exact (hpr (hprod ▸ hLpr q (hL ▸ List.mem_cons_self ..))).elim
        · simp
      have hlen_even : L.length % 2 = 0 := by
        apply two_pow_mod_three_eq_one_imp_even
        rw [← list_prod_mod_three_of_all_two L hall2, hprod, hm3]
      by_cases hlen2 : L.length = 2
      · rcases hL : L with _ | ⟨q₁, _ | ⟨q₂, _ | ⟨q₃, t⟩⟩⟩
        · simp [hL] at hlen2
        · simp [hL] at hlen2
        · refine ⟨q₁, q₂, hLpr q₁ (hL ▸ List.mem_cons_self ..),
            hLpr q₂ (hL ▸ List.mem_cons_of_mem q₁ (List.mem_cons_self ..)),
            hall2 q₁ (hL ▸ List.mem_cons_self ..),
            hall2 q₂ (hL ▸ List.mem_cons_of_mem q₁ (List.mem_cons_self ..)), ?_⟩
          rw [← hprod, hL, List.prod_cons, List.prod_singleton]
        · simp [hL] at hlen2
      · exfalso
        have hlen4 : 4 ≤ L.length := by omega
        set L₁ := L.take 2
        set L₂ := L.drop 2
        have hab : L₁.prod * L₂.prod = m := by
          rw [← List.prod_append, List.take_append_drop, hprod]
        have hL₁_len : L₁.length = 2 := List.length_take_of_le (by omega)
        have hL₂_len : 2 ≤ L₂.length := by simp [L₂]; omega
        have ha4 : 4 ≤ L₁.prod := four_le_prod_of_two_le_length (by omega) fun q hq ↦
          (hLpr q (List.mem_of_mem_take hq)).two_le
        have hb4 : 4 ≤ L₂.prod := four_le_prod_of_two_le_length hL₂_len fun q hq ↦
          (hLpr q (List.mem_of_mem_drop hq)).two_le
        have ha3 : L₁.prod % 3 = 1 := by
          rw [list_prod_mod_three_of_all_two L₁ (fun q hq ↦ hall2 q (List.mem_of_mem_take hq)),
            hL₁_len]
          decide
        have hb3 : L₂.prod % 3 = 1 := by
          have : (L₁.prod * L₂.prod) % 3 = 1 := hab.symm ▸ hm3
          rw [Nat.mul_mod, ha3] at this; omega
        refine hnot ⟨(L₁.prod - 1) / 3, (L₂.prod - 1) / 3, by omega, by omega, ?_⟩
        have hx : 3 * ((L₁.prod - 1) / 3) + 1 = L₁.prod := by omega
        have hy : 3 * ((L₂.prod - 1) / 3) + 1 = L₂.prod := by omega
        rw [hx, hy, hab]
  · rintro (⟨hpr, _⟩ | ⟨q₁, q₂, hq₁, hq₂, hq₁3, hq₂3, hm_eq⟩) ⟨x, y, hx, hy, hxy⟩
    · exact Nat.not_prime_mul (by omega : 3 * x + 1 ≠ 1) (by omega : 3 * y + 1 ≠ 1) (hxy ▸ hpr)
    · obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (by omega : 3 * x + 1 ≠ 1)
      have hpm : p ∣ q₁ * q₂ := hm_eq ▸ hpa.trans ⟨3 * y + 1, hxy.symm⟩
      rcases hp.dvd_mul.mp hpm with hp1 | hp2
      · have hpq1 : p = q₁ := (hq₁.eq_one_or_self_of_dvd p hp1).resolve_left hp.ne_one
        rcases hpq1 ▸ hpa with ⟨c, hc⟩
        have hcb : c * (3 * y + 1) = q₂ := Nat.eq_of_mul_eq_mul_left hq₁.pos <| by
          calc q₁ * (c * (3 * y + 1)) = (q₁ * c) * (3 * y + 1) := by ring
            _ = (3 * x + 1) * (3 * y + 1) := by rw [← hc]
            _ = q₁ * q₂ := hxy.trans hm_eq
        have hby : 3 * y + 1 = q₂ :=
          (hq₂.eq_one_or_self_of_dvd (3 * y + 1) ⟨c, by linarith [hcb]⟩).resolve_left (by omega)
        omega
      · have hpq2 : p = q₂ := (hq₂.eq_one_or_self_of_dvd p hp2).resolve_left hp.ne_one
        rcases hpq2 ▸ hpa with ⟨c, hc⟩
        have hcb : c * (3 * y + 1) = q₁ := Nat.eq_of_mul_eq_mul_left hq₂.pos <| by
          calc q₂ * (c * (3 * y + 1)) = (q₂ * c) * (3 * y + 1) := by ring
            _ = (3 * x + 1) * (3 * y + 1) := by rw [← hc]
            _ = q₁ * q₂ := hxy.trans hm_eq
            _ = q₂ * q₁ := mul_comm q₁ q₂
        have hby : 3 * y + 1 = q₁ :=
          (hq₁.eq_one_or_self_of_dvd (3 * y + 1) ⟨c, by linarith [hcb]⟩).resolve_left (by omega)
        omega

/-- Exact characterization of integers $n \ge 4$ missed by the $z = 3$ slice:
$n \notin F_3(\mathbb{Z}_{\ge 1}, \mathbb{Z}_{\ge 1})$ if and only if $3 n - 8$ is either prime
or a product of two primes congruent to $2 \pmod 3$. -/
theorem not_mem_modelCubicSliceSet_three_iff {n : ℕ} (hn : 4 ≤ n) :
    n ∉ ModelCubicSliceSet 3 ↔
      (3 * n - 8).Prime ∨
        (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ % 3 = 2 ∧ q₂ % 3 = 2 ∧ 3 * n - 8 = q₁ * q₂) := by
  have hm1 : 1 < 3 * n - 8 := by omega
  have hm3 : (3 * n - 8) % 3 = 1 := by omega
  have hmem : n ∈ ModelCubicSliceSet 3 ↔
      ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ (3 * x + 1) * (3 * y + 1) = 3 * n - 8 := by
    constructor
    · rintro ⟨x, y, hx, hy, hF⟩
      have h3 := modelCubic_slice_three_id x y; rw [hF] at h3
      exact ⟨x, y, hx, hy, by omega⟩
    · rintro ⟨x, y, hx, hy, hxy⟩
      refine ⟨x, y, hx, hy, ?_⟩
      have h3 := modelCubic_slice_three_id x y; omega
  rw [hmem, not_exists_three_mul_add_one_mul_iff hm1 hm3]
  simp [hm3]

/-- Combined arithmetic characterization of integers $n \ge 4$ missed by all three slices
$F_1, F_2, F_3$: $n$ is prime, $2 n - 3$ is prime, and $3 n - 8$ is either prime or a product of
two primes congruent to $2 \pmod 3$. -/
theorem missed_upTo_three_iff {n : ℕ} (hn : 4 ≤ n) :
    IsMissedUpToModelCubic 3 n ↔
      n.Prime ∧ (2 * n - 3).Prime ∧
        ((3 * n - 8).Prime ∨
          ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ % 3 = 2 ∧ q₂ % 3 = 2 ∧ 3 * n - 8 = q₁ * q₂) := by
  have h1 : n ∉ ModelCubicSliceSet 1 ↔ n.Prime := by
    rw [mem_modelCubicSliceSet_one_iff]
    exact ⟨fun h ↦ by by_contra hnp; exact h ⟨by omega, hnp⟩, fun hpr h ↦ h.2 hpr⟩
  constructor
  · intro hall
    exact ⟨h1.mp (hall 1 le_rfl (by decide)),
      (not_mem_modelCubicSliceSet_two_iff (by omega)).mp (hall 2 (by decide) (by decide)),
      (not_mem_modelCubicSliceSet_three_iff hn).mp (hall 3 (by decide) le_rfl)⟩
  · rintro ⟨hpr, h2pr, h3⟩ j hj1 hj3
    have hcases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact h1.mpr hpr
    · exact (not_mem_modelCubicSliceSet_two_iff (by omega)).mpr h2pr
    · exact (not_mem_modelCubicSliceSet_three_iff hn).mpr h3

/-! ### Sieve helpers and the $O(X \log \log X / (\log X)^3)$ upper bound -/

private lemma linearFormDiscriminant_three (a b : Fin 3 → ℤ) :
    Int.linearFormDiscriminant 3 a b =
      (a 0 * a 1 * a 2) *
        ((a 0 * b 1 - a 1 * b 0) * (a 0 * b 2 - a 2 * b 0) * (a 1 * b 2 - a 2 * b 1)) := by
  rw [Int.linearFormDiscriminant_def, Fin.prod_univ_three]
  congr 1
  rw [show (∏ p : {p : Fin 3 × Fin 3 // p.1 < p.2}, (a p.1.1 * b p.1.2 - a p.1.2 * b p.1.1)) =
      ∏ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.1 < p.2),
        (a p.1 * b p.2 - a p.2 * b p.1) by
      simpa using (Finset.prod_subtype (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 < p.2)
        (fun _ ↦ by simp) fun p ↦ a p.1 * b p.2 - a p.2 * b p.1).symm,
    Finset.prod_filter, Fintype.prod_prod_type]
  simp [Fin.prod_univ_three, mul_assoc]

private def baseLinearA : Fin 3 → ℤ := ![1, 2, 3]
private def baseLinearB : Fin 3 → ℤ := ![0, -3, -8]

private lemma linearFormDiscriminant_base :
    Int.linearFormDiscriminant 3 baseLinearA baseLinearB = -1008 := by
  rw [linearFormDiscriminant_three]; simp [baseLinearA, baseLinearB]

private def shiftRem (q : ℕ) : ℕ := ((2 * q + 8) / 3) % q
private def shiftQuot (q : ℕ) : ℤ := (3 * (shiftRem q : ℤ) - 8) / (q : ℤ)

private lemma mul_shiftQuot_eq {q : ℕ} (hq3 : q % 3 = 2) :
    (q : ℤ) * shiftQuot q = 3 * (shiftRem q : ℤ) - 8 := by
  have h3dvd : 3 * ((2 * q + 8) / 3) = 2 * q + 8 := by omega
  have hdivmod : q * (((2 * q + 8) / 3) / q) + shiftRem q = (2 * q + 8) / 3 :=
    Nat.div_add_mod ((2 * q + 8) / 3) q
  have hmul : 3 * (shiftRem q : ℤ) - 8 =
      (q : ℤ) * (2 - 3 * ((((2 * q + 8) / 3) / q : ℕ) : ℤ)) := by
    have hZ : (3 : ℤ) * ((q : ℤ) * ((((2 * q + 8) / 3) / q : ℕ) : ℤ) + (shiftRem q : ℤ)) =
        2 * (q : ℤ) + 8 := by exact_mod_cast (by omega :
          3 * (q * (((2 * q + 8) / 3) / q) + shiftRem q) = 2 * q + 8)
    linarith
  exact Int.mul_ediv_cancel' ⟨_, hmul⟩

private def fiberLinearA (q : ℕ) : Fin 3 → ℤ := ![(q : ℤ), 2 * (q : ℤ), 3]
private def fiberLinearB (q : ℕ) : Fin 3 → ℤ :=
  ![(shiftRem q : ℤ), 2 * (shiftRem q : ℤ) - 3, shiftQuot q]

private lemma linearFormDiscriminant_fiber {q : ℕ} (hq3 : q % 3 = 2) :
    Int.linearFormDiscriminant 3 (fiberLinearA q) (fiberLinearB q) = -1008 * (q : ℤ) ^ 3 := by
  have hqs := mul_shiftQuot_eq hq3
  rw [linearFormDiscriminant_three]
  simp only [fiberLinearA, fiberLinearB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc ((q : ℤ) * (2 * (q : ℤ)) * 3) *
      (((q : ℤ) * (2 * (shiftRem q : ℤ) - 3) - 2 * (q : ℤ) * (shiftRem q : ℤ)) *
        ((q : ℤ) * shiftQuot q - 3 * (shiftRem q : ℤ)) *
        (2 * (q : ℤ) * shiftQuot q - 3 * (2 * (shiftRem q : ℤ) - 3)))
      = ((q : ℤ) * (2 * (q : ℤ)) * 3) * ((-3 * (q : ℤ)) * (-8) * (-7)) := by
          congr 1
          have h1 : (q : ℤ) * (2 * (shiftRem q : ℤ) - 3) - 2 * (q : ℤ) * (shiftRem q : ℤ) =
              -3 * (q : ℤ) := by ring
          have h2 : (q : ℤ) * shiftQuot q - 3 * (shiftRem q : ℤ) = -8 := by linarith
          have h3 : 2 * (q : ℤ) * shiftQuot q - 3 * (2 * (shiftRem q : ℤ) - 3) = -7 := by
            linarith
          rw [h1, h2, h3]
    _ = -1008 * (q : ℤ) ^ 3 := by ring

private lemma totient_6048 : (6048 : ℕ).totient = 1728 := by
  have h6048 : (6048 : ℕ) = 2 ^ 5 * 3 ^ 3 * 7 := by decide
  rw [h6048, Nat.totient_mul (by decide : Nat.Coprime (2 ^ 5 * 3 ^ 3) 7),
    Nat.totient_mul (by decide : Nat.Coprime (2 ^ 5) (3 ^ 3)),
    Nat.totient_prime_pow Nat.prime_two (by decide : 0 < 5),
    Nat.totient_prime_pow Nat.prime_three (by decide : 0 < 3),
    Nat.totient_prime (by decide : Nat.Prime 7)]
  decide

private lemma totient_ratio_fiber_le {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hq3 : q % 3 = 2) :
    ((6 * (Int.linearFormDiscriminant 3 (fiberLinearA q) (fiberLinearB q)).natAbs : ℕ) : ℝ) /
      ((6 * (Int.linearFormDiscriminant 3 (fiberLinearA q) (fiberLinearB q)).natAbs).totient : ℝ) ≤
      7 := by
  have habs : (Int.linearFormDiscriminant 3 (fiberLinearA q) (fiberLinearB q)).natAbs =
      1008 * q ^ 3 := by
    rw [linearFormDiscriminant_fiber hq3, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    rfl
  rw [habs, show 6 * (1008 * q ^ 3) = 6048 * q ^ 3 by ring]
  have hcop : Nat.Coprime 6048 (q ^ 3) := by
    refine Nat.Coprime.pow_right 3 (Nat.Coprime.symm (hq.coprime_iff_not_dvd.mpr ?_))
    intro hdvd
    rw [show (6048 : ℕ) = 2 ^ 5 * 3 ^ 3 * 7 by decide] at hdvd
    rcases hq.dvd_mul.mp hdvd with h23 | h7
    · rcases hq.dvd_mul.mp h23 with h2 | h3
      · have := (Nat.prime_two.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow h2)).resolve_left
          hq.ne_one
        omega
      · have := (Nat.prime_three.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow h3)).resolve_left
          hq.ne_one
        omega
    · have := ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd q h7).resolve_left hq.ne_one
      omega
  rw [Nat.totient_mul hcop, totient_6048, Nat.totient_prime_pow hq (by decide : 0 < 3)]
  have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  push_cast
  rw [hsub, div_le_iff₀ (by positivity)]
  nlinarith

private lemma log_cube_le_const_mul_rpow {X : ℝ} (hX : Real.exp (Real.exp 1) ≤ X) :
    (Real.log X) ^ 3 ≤ 384 * X ^ (3 / 4 : ℝ) := by
  have hX_ge1 : (1 : ℝ) ≤ X := (Real.one_le_exp (Real.exp_pos 1).le).trans hX
  have hXpos : 0 < X := by linarith
  have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg hX_ge1
  have h1 := Real.pow_div_factorial_le_exp ((1 / 4 : ℝ) * Real.log X) (by positivity) 3
  have hexp : Real.exp ((1 / 4 : ℝ) * Real.log X) = X ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos hXpos, mul_comm]
  rw [hexp, show (3 : ℕ).factorial = 6 by decide, Nat.cast_ofNat] at h1
  have hpow_le : X ^ (1 / 4 : ℝ) ≤ X ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  have h2 : (Real.log X) ^ 3 ≤ 384 * X ^ (1 / 4 : ℝ) := by
    rw [show ((1 / 4 : ℝ) * Real.log X) ^ 3 = (Real.log X) ^ 3 / 64 by ring] at h1
    linarith
  linarith

private lemma three_le_rpow_three_quarters {X : ℝ} (hX : Real.exp (Real.exp 1) ≤ X) :
    3 ≤ X ^ (3 / 4 : ℝ) := by
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlogX : Real.exp 1 ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX
  have h32 : (3 / 2 : ℝ) ≤ (3 / 4 : ℝ) * Real.log X := by linarith
  have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hcube : (27 / 8 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
    have hc := pow_le_pow_left₀ (by norm_num) hhalf 3
    rw [← Real.exp_nat_mul] at hc; norm_num at hc; linarith
  have hrpow : Real.exp ((3 / 4 : ℝ) * Real.log X) = X ^ (3 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos hXpos, mul_comm]
  linarith [Real.exp_le_exp.mpr h32]

private lemma sum_inv_primesLE_le {X : ℝ} (hX : Real.exp (Real.exp 1) ≤ X) :
    (∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 / (p : ℝ))) ≤ 109 * Real.log (Real.log X) := by
  have h := Nat.sum_inv_primesMod_gt_le (n := 1) le_rfl (a := 1) hX
  have hflt : (Nat.primesMod 1 1 X).filter (fun p ↦ 1 < p) = Nat.primesLE ⌊X⌋₊ := by
    rw [Nat.primesMod_one_left]
    exact Finset.filter_true_of_mem fun p hp ↦ (Nat.prime_of_mem_primesLE hp).one_lt
  rw [hflt, Nat.totient_one, Nat.cast_one, div_one] at h
  exact h

private lemma sifted_cover_of_missed_three {X : ℝ} (hX : Real.exp (Real.exp 1) ≤ X) :
    let z_cut : ℕ := ⌊X ^ (1 / 4 : ℝ)⌋₊
    let P₀ : ℕ := Nat.threeFormSiftingProd 1008 z_cut
    let Q_set : Finset ℕ := (Nat.primesLE z_cut).filter (fun q ↦ 5 ≤ q ∧ q % 3 = 2)
    (Finset.Icc 1 ⌊X⌋₊).filter (IsMissedUpToModelCubic 3) ⊆
      Finset.Icc 1 (max 10 z_cut) ∪
      ((Finset.Icc 1 ⌊X⌋₊).filter
        (fun n ↦ (∏ i : Fin 3, (baseLinearA i * (n : ℤ) + baseLinearB i)).natAbs.gcd P₀ = 1)) ∪
      Q_set.biUnion (fun q ↦
        (Int.linearFormsPrimeFinset 3 (fiberLinearA q) (fiberLinearB q) (X / (q : ℝ))).image
          (fun m ↦ q * m + shiftRem q)) := by
  intro z_cut P₀ Q_set n hn
  rcases Finset.mem_filter.mp hn with ⟨hI, hall⟩
  rcases Finset.mem_Icc.mp hI with ⟨hn1, hnfl⟩
  by_cases hsmall : n ≤ max 10 z_cut
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hn1, hsmall⟩))
  · have hn_gt10 : 10 < n := lt_of_le_of_lt (le_max_left 10 z_cut) (not_le.mp hsmall)
    have hn_gtz : z_cut < n := lt_of_le_of_lt (le_max_right 10 z_cut) (not_le.mp hsmall)
    by_cases hcop : (∏ i : Fin 3, (baseLinearA i * (n : ℤ) + baseLinearB i)).natAbs.gcd P₀ = 1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI, hcop⟩))
    · refine Finset.mem_union_right _ ?_
      rcases (missed_upTo_three_iff (by omega : 4 ≤ n)).mp hall with ⟨hpr, h2pr, h3⟩
      have hprod_eq : (∏ i : Fin 3, (baseLinearA i * (n : ℤ) + baseLinearB i)).natAbs =
          n * (2 * n - 3) * (3 * n - 8) := by
        rw [Fin.prod_univ_three]
        simp only [baseLinearA, baseLinearB, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, one_mul, add_zero]
        have h1 : (2 : ℤ) * (n : ℤ) + (-3) = ((2 * n - 3 : ℕ) : ℤ) := by omega
        have h2 : (3 : ℤ) * (n : ℤ) + (-8) = ((3 * n - 8 : ℕ) : ℤ) := by omega
        rw [h1, h2, ← Nat.cast_mul, ← Nat.cast_mul, Int.natAbs_natCast]
      rw [hprod_eq] at hcop
      obtain ⟨r, hr_pr, hr_dvd⟩ := Nat.exists_prime_and_dvd hcop
      have hr_le : r ≤ z_cut :=
        Nat.le_of_prime_dvd_threeFormSiftingProd hr_pr (hr_dvd.trans (Nat.gcd_dvd_right _ _))
      have hr_3n : r ∣ 3 * n - 8 := by
        rcases hr_pr.dvd_mul.mp (hr_dvd.trans (Nat.gcd_dvd_left _ _)) with h12 | h3d
        · rcases hr_pr.dvd_mul.mp h12 with hrn | hr2
          · have := (hpr.eq_one_or_self_of_dvd r hrn).resolve_left hr_pr.ne_one; omega
          · have := (h2pr.eq_one_or_self_of_dvd r hr2).resolve_left hr_pr.ne_one; omega
        · exact h3d
      have hq_ex : ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ % 3 = 2 ∧ q₂ % 3 = 2 ∧
          3 * n - 8 = q₁ * q₂ ∧ q₁ ≤ z_cut := by
        rcases h3 with h3pr | ⟨q₁, q₂, hq₁, hq₂, hq₁3, hq₂3, heq⟩
        · have := (h3pr.eq_one_or_self_of_dvd r hr_3n).resolve_left hr_pr.ne_one; omega
        · rw [heq] at hr_3n
          rcases hr_pr.dvd_mul.mp hr_3n with hr1 | hr2
          · have hrq1 := (hq₁.eq_one_or_self_of_dvd r hr1).resolve_left hr_pr.ne_one
            exact ⟨q₁, q₂, hq₁, hq₂, hq₁3, hq₂3, heq, hrq1 ▸ hr_le⟩
          · have hrq2 := (hq₂.eq_one_or_self_of_dvd r hr2).resolve_left hr_pr.ne_one
            exact ⟨q₂, q₁, hq₂, hq₁, hq₂3, hq₁3, heq.trans (mul_comm q₁ q₂), hrq2 ▸ hr_le⟩
      rcases hq_ex with ⟨q₁, q₂, hq₁, hq₂, hq₁3, _, h3eq, hq₁_le⟩
      have hn_odd : n % 2 = 1 := (hpr.eq_two_or_odd).resolve_left (by omega)
      have hq₁_ne2 : q₁ ≠ 2 := fun h2 ↦ by rw [h2] at h3eq; omega
      have hq₁_mem : q₁ ∈ Q_set :=
        Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hq₁_le, hq₁⟩,
          by have := hq₁.two_le; omega, hq₁3⟩
      have hrem_lt : shiftRem q₁ < q₁ := Nat.mod_lt _ hq₁.one_le
      have hqs := mul_shiftQuot_eq hq₁3
      have h3sub : (3 : ℤ) * ((n : ℤ) - (shiftRem q₁ : ℤ)) =
          (q₁ : ℤ) * ((q₂ : ℤ) - shiftQuot q₁) := by
        have h3nZ : 3 * (n : ℤ) - 8 = (q₁ : ℤ) * (q₂ : ℤ) := by omega
        linarith
      have hcop3 : IsCoprime (q₁ : ℤ) 3 := by
        have hncop : Nat.Coprime q₁ 3 := hq₁.coprime_iff_not_dvd.mpr fun hdvd ↦ by
          have := (Nat.prime_three.eq_one_or_self_of_dvd q₁ hdvd).resolve_left hq₁.ne_one; omega
        exact_mod_cast hncop.isCoprime
      have hdvdN : q₁ ∣ n - shiftRem q₁ := by
        have hdvdZ := hcop3.dvd_of_dvd_mul_left ⟨(q₂ : ℤ) - shiftQuot q₁, h3sub⟩
        have hcast : ((n - shiftRem q₁ : ℕ) : ℤ) = (n : ℤ) - (shiftRem q₁ : ℤ) := by omega
        rw [← hcast] at hdvdZ
        exact Int.ofNat_dvd.mp hdvdZ
      set m : ℕ := (n - shiftRem q₁) / q₁
      have hnm : q₁ * m + shiftRem q₁ = n := by
        calc q₁ * m + shiftRem q₁ = (n - shiftRem q₁) + shiftRem q₁ := by
              rw [Nat.mul_div_cancel' hdvdN]
          _ = n := Nat.sub_add_cancel (by omega)
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by
        rw [hm0, mul_zero, zero_add] at hnm; omega
      have hm_le : m ≤ ⌊X / (q₁ : ℝ)⌋₊ := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀ (by exact_mod_cast hq₁.pos)]
        have h1 : ((m * q₁ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by nlinarith : m * q₁ ≤ n)
        have h2 : (n : ℝ) ≤ X :=
          (Nat.cast_le.mpr hnfl).trans (Nat.floor_le ((Real.exp_pos _).le.trans hX))
        push_cast at h1; linarith
      refine Finset.mem_biUnion.mpr ⟨q₁, hq₁_mem, Finset.mem_image.mpr ⟨m, ?_, hnm⟩⟩
      rw [Int.mem_linearFormsPrimeFinset_iff]
      refine ⟨⟨hm1, hm_le⟩, fun i ↦ ?_⟩
      have hnmZ : (q₁ : ℤ) * (m : ℤ) + (shiftRem q₁ : ℤ) = (n : ℤ) := by exact_mod_cast hnm
      fin_cases i
      · refine ⟨n, hpr, ?_⟩
        dsimp [fiberLinearA, fiberLinearB]
        exact hnmZ
      · refine ⟨2 * n - 3, h2pr, ?_⟩
        dsimp [fiberLinearA, fiberLinearB]
        have h2nZ : ((2 * n - 3 : ℕ) : ℤ) = 2 * (n : ℤ) - 3 := by omega
        linarith [show 2 * (q₁ : ℤ) * (m : ℤ) + (2 * (shiftRem q₁ : ℤ) - 3) =
          2 * ((q₁ : ℤ) * (m : ℤ) + (shiftRem q₁ : ℤ)) - 3 by ring]
      · refine ⟨q₂, hq₂, ?_⟩
        dsimp [fiberLinearA, fiberLinearB]
        have hmul : (q₁ : ℤ) * (3 * (m : ℤ) + shiftQuot q₁) = (q₁ : ℤ) * (q₂ : ℤ) := by
          have h3nZ : 3 * (n : ℤ) - 8 = (q₁ : ℤ) * (q₂ : ℤ) := by omega
          calc (q₁ : ℤ) * (3 * (m : ℤ) + shiftQuot q₁)
              = 3 * ((q₁ : ℤ) * (m : ℤ)) + (q₁ : ℤ) * shiftQuot q₁ := by ring
            _ = 3 * ((q₁ : ℤ) * (m : ℤ) + (shiftRem q₁ : ℤ)) - 8 := by rw [hqs]; ring
            _ = (q₁ : ℤ) * (q₂ : ℤ) := by rw [hnmZ, h3nZ]
        exact mul_left_cancel₀ (by exact_mod_cast hq₁.ne_zero) hmul

private lemma fiber_sum_le {X : ℝ} (hX : Real.exp (Real.exp 1) ≤ X) :
    (∑ q ∈ (Nat.primesLE ⌊X ^ (1 / 4 : ℝ)⌋₊).filter (fun q ↦ 5 ≤ q ∧ q % 3 = 2),
      (Int.linearFormsPrimeCount 3 (fiberLinearA q) (fiberLinearB q) (X / (q : ℝ)) : ℝ)) ≤
      ((2 : ℝ) ^ 34 * 7 ^ 3 * (64 / 27) * 109) *
        X * Real.log (Real.log X) / (Real.log X) ^ 3 := by
  have hX_ge1 : (1 : ℝ) ≤ X := (Real.one_le_exp (Real.exp_pos 1).le).trans hX
  have hXpos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos 1) <| by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX
  let Q_set : Finset ℕ := (Nat.primesLE ⌊X ^ (1 / 4 : ℝ)⌋₊).filter (fun q ↦ 5 ≤ q ∧ q % 3 = 2)
  have hterm : ∀ q ∈ Q_set,
      (Int.linearFormsPrimeCount 3 (fiberLinearA q) (fiberLinearB q) (X / (q : ℝ)) : ℝ) ≤
        ((2 : ℝ) ^ 34 * 7 ^ 3 * (64 / 27)) * (X / (Real.log X) ^ 3) * (1 / (q : ℝ)) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqP, hq5, hq3⟩
    rcases Nat.mem_primesLE.mp hqP with ⟨hq_le, hq_pr⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pr.pos
    have hq_rle : (q : ℝ) ≤ X ^ (1 / 4 : ℝ) :=
      (Nat.cast_le.mpr hq_le).trans (Nat.floor_le (by positivity))
    have hy_ge_rpow : X ^ (3 / 4 : ℝ) ≤ X / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos]
      calc X ^ (3 / 4 : ℝ) * (q : ℝ)
          ≤ X ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hq_rle (by positivity)
        _ = X := by rw [← Real.rpow_add hXpos]; norm_num
    have hy3 : 3 ≤ X / (q : ℝ) := (three_le_rpow_three_quarters hX).trans hy_ge_rpow
    have hlog_y : (3 / 4 : ℝ) * Real.log X ≤ Real.log (X / (q : ℝ)) := by
      have h1 := Real.log_le_log (by positivity) hy_ge_rpow
      rw [Real.log_rpow hXpos] at h1; linarith
    have hE : Int.linearFormDiscriminant 3 (fiberLinearA q) (fiberLinearB q) ≠ 0 := by
      rw [linearFormDiscriminant_fiber hq3]
      exact mul_ne_zero (by decide) (pow_ne_zero 3 (by exact_mod_cast hq_pr.ne_zero))
    have htot_cube :
        (((6 * (Int.linearFormDiscriminant 3 (fiberLinearA q) (fiberLinearB q)).natAbs : ℕ) : ℝ) /
          ((6 * (Int.linearFormDiscriminant 3 (fiberLinearA q)
            (fiberLinearB q)).natAbs).totient : ℝ)) ^ 3 ≤ 7 ^ 3 :=
      pow_le_pow_left₀ (by positivity) (totient_ratio_fiber_le hq_pr hq5 hq3) 3
    have hdiv_le : (X / (q : ℝ)) / (Real.log (X / (q : ℝ))) ^ 3 ≤
        (64 / 27 : ℝ) * (X / (Real.log X) ^ 3) * (1 / (q : ℝ)) := by
      calc (X / (q : ℝ)) / (Real.log (X / (q : ℝ))) ^ 3
          ≤ (X / (q : ℝ)) / ((3 / 4 : ℝ) * Real.log X) ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ (by positivity) hlog_y 3)
        _ = (64 / 27 : ℝ) * (X / (Real.log X) ^ 3) * (1 / (q : ℝ)) := by ring
    calc (Int.linearFormsPrimeCount 3 (fiberLinearA q) (fiberLinearB q) (X / (q : ℝ)) : ℝ)
        ≤ (2 : ℝ) ^ 34 *
            (((6 * (Int.linearFormDiscriminant 3 (fiberLinearA q)
              (fiberLinearB q)).natAbs : ℕ) : ℝ) /
              ((6 * (Int.linearFormDiscriminant 3 (fiberLinearA q)
                (fiberLinearB q)).natAbs).totient : ℝ)) ^ 3 *
            ((X / (q : ℝ)) / (Real.log (X / (q : ℝ))) ^ 3) :=
          Int.linearFormsPrimeCount_three_le hE hy3
      _ ≤ (2 : ℝ) ^ 34 * 7 ^ 3 * ((64 / 27 : ℝ) * (X / (Real.log X) ^ 3) * (1 / (q : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left htot_cube (by positivity)) hdiv_le
            (div_nonneg (by positivity) (pow_nonneg (by linarith) 3)) (by positivity)
      _ = ((2 : ℝ) ^ 34 * 7 ^ 3 * (64 / 27)) * (X / (Real.log X) ^ 3) * (1 / (q : ℝ)) := by ring
  have hQ_sub : Q_set ⊆ Nat.primesLE ⌊X⌋₊ := by
    intro q hq
    rcases Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1 with ⟨hqz, hqpr⟩
    have hz_le_fl : ⌊X ^ (1 / 4 : ℝ)⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono <| by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
    exact Nat.mem_primesLE.mpr ⟨hqz.trans hz_le_fl, hqpr⟩
  have hsum_inv : (∑ q ∈ Q_set, (1 / (q : ℝ))) ≤ 109 * Real.log (Real.log X) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun _ _ _ ↦ by positivity).trans
      (sum_inv_primesLE_le hX)
  calc (∑ q ∈ Q_set,
        (Int.linearFormsPrimeCount 3 (fiberLinearA q) (fiberLinearB q) (X / (q : ℝ)) : ℝ))
      ≤ ∑ q ∈ Q_set,
          ((2 : ℝ) ^ 34 * 7 ^ 3 * (64 / 27)) * (X / (Real.log X) ^ 3) * (1 / (q : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ((2 : ℝ) ^ 34 * 7 ^ 3 * (64 / 27)) * (X / (Real.log X) ^ 3) *
          ∑ q ∈ Q_set, (1 / (q : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ ((2 : ℝ) ^ 34 * 7 ^ 3 * (64 / 27)) * (X / (Real.log X) ^ 3) *
          (109 * Real.log (Real.log X)) :=
        mul_le_mul_of_nonneg_left hsum_inv (by positivity)
    _ = ((2 : ℝ) ^ 34 * 7 ^ 3 * (64 / 27) * 109) * X * Real.log (Real.log X) /
          (Real.log X) ^ 3 := by ring

/-- Upper bound for the $z = 3$ slice:
$\mathcal{N}_3^c(X) \ll X \log \log X / (\log X)^3$ for all $X \ge e^e$. -/
theorem modelCubicMissedUpToCount_three_le :
    ∃ C > 0, ∀ X : ℝ, Real.exp (Real.exp 1) ≤ X →
      (modelCubicMissedUpToCount 3 X : ℝ) ≤
        C * X * Real.log (Real.log X) / (Real.log X) ^ 3 := by
  let C_A : ℝ := (2 : ℝ) ^ 34 *
    (((6 * (Int.linearFormDiscriminant 3 baseLinearA baseLinearB).natAbs : ℕ) : ℝ) /
      (6 * (Int.linearFormDiscriminant 3 baseLinearA baseLinearB).natAbs).totient) ^ 3
  let C_B : ℝ := (2 : ℝ) ^ 34 * 7 ^ 3 * (64 / 27) * 109
  let C : ℝ := 4224 + C_A + C_B
  refine ⟨C, by dsimp [C, C_A, C_B]; positivity, fun X hX ↦ ?_⟩
  have hX_ge1 : (1 : ℝ) ≤ X := (Real.one_le_exp (Real.exp_pos 1).le).trans hX
  have hXpos : 0 < X := by linarith
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlogX_ge : Real.exp 1 ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos 1) hlogX_ge
  have hll_ge1 : 1 ≤ Real.log (Real.log X) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlogX_ge
  have hX3 : 3 ≤ X := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have hsq := pow_le_pow_left₀ zero_le_two he1 2
      rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; linarith
    linarith [Real.exp_le_exp.mpr he1]
  let z_cut : ℕ := ⌊X ^ (1 / 4 : ℝ)⌋₊
  let P₀ : ℕ := Nat.threeFormSiftingProd 1008 z_cut
  let Q_set : Finset ℕ := (Nat.primesLE z_cut).filter (fun q ↦ 5 ≤ q ∧ q % 3 = 2)
  have hcard_tot : (modelCubicMissedUpToCount 3 X : ℝ) ≤
      ((Finset.Icc 1 (max 10 z_cut)).card : ℝ) +
      (Int.linearFormsSiftedCount 3 baseLinearA baseLinearB X P₀ : ℝ) +
      ∑ q ∈ Q_set,
        (Int.linearFormsPrimeCount 3 (fiberLinearA q) (fiberLinearB q) (X / (q : ℝ)) : ℝ) := by
    have hnat : modelCubicMissedUpToCount 3 X ≤
        (Finset.Icc 1 (max 10 z_cut)).card +
        Int.linearFormsSiftedCount 3 baseLinearA baseLinearB X P₀ +
        ∑ q ∈ Q_set,
          Int.linearFormsPrimeCount 3 (fiberLinearA q) (fiberLinearB q) (X / (q : ℝ)) := by
      rw [modelCubicMissedUpToCount, Int.linearFormsSiftedCount_def]
      calc ((Finset.Icc 1 ⌊X⌋₊).filter (IsMissedUpToModelCubic 3)).card
          ≤ (Finset.Icc 1 (max 10 z_cut) ∪
              ((Finset.Icc 1 ⌊X⌋₊).filter
                (fun n ↦ (∏ i : Fin 3, (baseLinearA i * (n : ℤ) + baseLinearB i)).natAbs.gcd P₀ =
                  1)) ∪
              Q_set.biUnion (fun q ↦
                (Int.linearFormsPrimeFinset 3 (fiberLinearA q) (fiberLinearB q)
                  (X / (q : ℝ))).image (fun m ↦ q * m + shiftRem q))).card :=
            Finset.card_le_card (sifted_cover_of_missed_three hX)
        _ ≤ (Finset.Icc 1 (max 10 z_cut)).card +
            ((Finset.Icc 1 ⌊X⌋₊).filter _).card + (Q_set.biUnion _).card :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        _ ≤ (Finset.Icc 1 (max 10 z_cut)).card +
            ((Finset.Icc 1 ⌊X⌋₊).filter _).card +
            ∑ q ∈ Q_set,
              Int.linearFormsPrimeCount 3 (fiberLinearA q) (fiberLinearB q) (X / (q : ℝ)) := by
            refine Nat.add_le_add_left
              (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ ↦ ?_)) _
            rw [Int.linearFormsPrimeCount_def]; exact Finset.card_image_le
    exact_mod_cast hnat
  have hsmall_bd : ((Finset.Icc 1 (max 10 z_cut)).card : ℝ) ≤ 4224 * X / (Real.log X) ^ 3 := by
    have h1 : ((Finset.Icc 1 (max 10 z_cut)).card : ℝ) ≤ 10 + X ^ (1 / 4 : ℝ) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      have hmax : ((max 10 z_cut : ℕ) : ℝ) ≤ (10 : ℝ) + (z_cut : ℝ) := by
        exact_mod_cast (max_le_add_of_nonneg (Nat.zero_le 10) (Nat.zero_le z_cut) :
          max 10 z_cut ≤ 10 + z_cut)
      linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ X ^ (1 / 4 : ℝ))]
    have h14_ge1 : (1 : ℝ) ≤ X ^ (1 / 4 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
    have h14_bd : X ^ (1 / 4 : ℝ) ≤ 384 * X / (Real.log X) ^ 3 := by
      rw [le_div_iff₀ (pow_pos hlogX_pos 3)]
      calc X ^ (1 / 4 : ℝ) * (Real.log X) ^ 3
          ≤ X ^ (1 / 4 : ℝ) * (384 * X ^ (3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (log_cube_le_const_mul_rpow hX) (by positivity)
        _ = 384 * (X ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ)) := by ring
        _ = 384 * X := by rw [← Real.rpow_add hXpos]; norm_num
    have h10_bd : (10 : ℝ) ≤ 3840 * X / (Real.log X) ^ 3 := by
      linarith [show 3840 * X / (Real.log X) ^ 3 = 10 * (384 * X / (Real.log X) ^ 3) by ring]
    linarith [show 4224 * X / (Real.log X) ^ 3 =
      3840 * X / (Real.log X) ^ 3 + 384 * X / (Real.log X) ^ 3 by ring]
  have hA_bd : (Int.linearFormsSiftedCount 3 baseLinearA baseLinearB X P₀ : ℝ) ≤
      C_A * X / (Real.log X) ^ 3 := by
    have hE : Int.linearFormDiscriminant 3 baseLinearA baseLinearB ≠ 0 := by
      rw [linearFormDiscriminant_base]; decide
    have hP₀ : P₀ = Nat.threeFormSiftingProd
        (Int.linearFormDiscriminant 3 baseLinearA baseLinearB).natAbs z_cut := by
      rw [linearFormDiscriminant_base]; rfl
    rw [hP₀]
    exact (Int.linearFormsSiftedCount_three_le hE hX3).trans_eq (by dsimp [C_A]; ring)
  have h_ll_mul : X / (Real.log X) ^ 3 ≤ X * Real.log (Real.log X) / (Real.log X) ^ 3 :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right hXpos.le hll_ge1) (by positivity)
  have hsmall_ll : 4224 * X / (Real.log X) ^ 3 ≤
      4224 * X * Real.log (Real.log X) / (Real.log X) ^ 3 := by
    have := mul_le_mul_of_nonneg_left h_ll_mul (by norm_num : (0 : ℝ) ≤ 4224)
    linarith [show 4224 * (X / (Real.log X) ^ 3) = 4224 * X / (Real.log X) ^ 3 by ring,
      show 4224 * (X * Real.log (Real.log X) / (Real.log X) ^ 3) =
        4224 * X * Real.log (Real.log X) / (Real.log X) ^ 3 by ring]
  have hA_ll : C_A * X / (Real.log X) ^ 3 ≤
      C_A * X * Real.log (Real.log X) / (Real.log X) ^ 3 := by
    have := mul_le_mul_of_nonneg_left h_ll_mul (show 0 ≤ C_A by dsimp [C_A]; positivity)
    linarith [show C_A * (X / (Real.log X) ^ 3) = C_A * X / (Real.log X) ^ 3 by ring,
      show C_A * (X * Real.log (Real.log X) / (Real.log X) ^ 3) =
        C_A * X * Real.log (Real.log X) / (Real.log X) ^ 3 by ring]
  calc (modelCubicMissedUpToCount 3 X : ℝ)
      ≤ ((Finset.Icc 1 (max 10 z_cut)).card : ℝ) +
          (Int.linearFormsSiftedCount 3 baseLinearA baseLinearB X P₀ : ℝ) +
          ∑ q ∈ Q_set,
            (Int.linearFormsPrimeCount 3 (fiberLinearA q) (fiberLinearB q) (X / (q : ℝ)) : ℝ) :=
        hcard_tot
    _ ≤ 4224 * X * Real.log (Real.log X) / (Real.log X) ^ 3 +
          C_A * X * Real.log (Real.log X) / (Real.log X) ^ 3 +
          C_B * X * Real.log (Real.log X) / (Real.log X) ^ 3 :=
        add_le_add (add_le_add (hsmall_bd.trans hsmall_ll) (hA_bd.trans hA_ll)) (fiber_sum_le hX)
    _ = C * X * Real.log (Real.log X) / (Real.log X) ^ 3 := by dsimp [C]; ring

/-- Third-slice upper bound for the full missed-value count:
$\mathcal{N}^c(X) \ll X \log \log X / (\log X)^3$ for all $X \ge e^e$. -/
theorem modelCubicMissedCount_le_log_log_div_log_cube :
    ∃ C > 0, ∀ X : ℝ, Real.exp (Real.exp 1) ≤ X →
      (modelCubicMissedCount X : ℝ) ≤
        C * X * Real.log (Real.log X) / (Real.log X) ^ 3 := by
  obtain ⟨C, hC, hbd⟩ := modelCubicMissedUpToCount_three_le
  exact ⟨C, hC, fun X hX ↦ (Nat.cast_le.mpr (modelCubicMissedCount_le_upTo 3 X)).trans (hbd X hX)⟩

end Papers.arxiv_2409_10682
