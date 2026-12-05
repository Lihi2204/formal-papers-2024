module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Prabhu, D. Sagaya Rani Jeba, Paul
   Manuel, Akbar Davoodi, "Metric Dimension of Villarceau Grids", arXiv:2410.08662,
   https://arxiv.org/abs/2410.08662. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08662.Defs
public import Mathlib.Data.Rat.Floor

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Villarceau Grids: Metric Dimension Conjecture, Upper Bounds, and Source Discrepancies

This module formalizes under standard Lean axioms the open metric-dimension conjecture for
Villarceau grids $VG^1_{m,n}$ and $VG^2_{m,n}$ when $n > 2m + 1$, unconditional resolving-set
upper bounds in that regime, and executable Lean counterexamples on genuine grid carriers
documenting errata in Prabhu, Jeba, Manuel, and Davoodi, *"Metric Dimension of Villarceau Grids"*
(`arXiv:2410.08662`):

1. **Metric dimension conjecture (`n > 2m + 1`)**: `villarceauMetricDimConjecture` states that for
   all $1 \le m$ and $n > 2m + 1$,
   $$\dim(VG^1_{m,n}) = \dim(VG^2_{m,n}) = \left\lceil \frac{n - 1}{m} \right\rceil + 1,$$
   accompanied by `natCeil_sub_one_div_eq` ($\lceil (n - 1)/m \rceil = (n + m - 2) / m$ for
   $1 \le m, n$) and the equivalent formulation `villarceauMetricDimConjecture_iff`.
2. **Unconditional resolving sets for $n > 2m + 1$**: explicit resolving sets of size
   $k + 1 = \lceil (n - 1)/m \rceil + 1$ for both $VG^1_{m,n}$ (repairing the boundary landmark
   when $m \mid (n - 1)$) and $VG^2_{m,n}$, establishing `vg1_metricDim_le_ceil` and
   `vg2_metricDim_le_ceil`.
3. **Formalized errata counterexamples**:
   * Table 1 diameter of $VG^2_{m,n}$ (`erratum_table1_vg2_diam_counterexample`): on $VG^2_{1,2}$,
     the exact diameter is $2 = 2n - 2 \neq 2n = 4$.
   * Table 1 average distance of $VG^1_{m,n}$ (`erratum_table1_vg1_avg_dist_one_one`): at
     $(m, n) = (1, 1)$, the Table 1 formula evaluates to $41/30$, whereas the true average
     distance over the $6$ unordered pairs (and $12$ ordered distinct pairs) of $VG^1_{1,1}$ is
     $4/3$ (and $1$ over all $16$ ordered pairs).
   * Out-of-bounds proof witnesses (`erratum_lemma2_proof_witness_out_of_bounds`): for $m = 1,
     n = 2$, $(2n - 2m - 3, 2m) = (-1, 2)$ and $(2n - 2m - 3, 0) = (-1, 0)$ lie outside
     $VG^1_{1,2}$.
   * Unquantified sphere-intersection claims (`erratum_lemma4_vg1_sphere_inter_empty`,
     `erratum_lemma8_vg2_sphere_inter_empty`): in $VG^1_{2,3}$ and $VG^2_{2,3}$, the unit spheres
     around $(1, 0), (5, 0)$ and $(0, 0), (4, 0)$ respectively have empty intersection.
   * Out-of-bounds resolving landmark in $VG^1_{m,n}$ when $m \mid (n - 1)$
     (`erratum_vg1_conjecture_witness_odd`, `erratum_vg1_conjecture_witness_even`): at
     $(m, n) = (1, 4)$ ($k = 3$ odd), the proposed landmark $(2n, 2(n + m - km) - 1) = (8, 3)$
     exceeds $2m = 2$; at $(m, n) = (1, 5)$ ($k = 4$ even), $(2n, 1 + 2(km - n)) = (10, -1)$
     has negative second coordinate.

## Main declarations

* `Papers.arxiv_2410_08662.natCeil_sub_one_div_eq`,
  `Papers.arxiv_2410_08662.villarceauMetricDimConjecture`,
  `Papers.arxiv_2410_08662.villarceauMetricDimConjecture_def`,
  `Papers.arxiv_2410_08662.villarceauMetricDimConjecture_iff`.
* `Papers.arxiv_2410_08662.vg1ConjectureBaseVertex`,
  `Papers.arxiv_2410_08662.vg1ConjectureExtraVertex`,
  `Papers.arxiv_2410_08662.vg1ConjectureResolvingFinset`,
  `Papers.arxiv_2410_08662.isMetricGenerator_vg1ConjectureResolvingFinset`,
  `Papers.arxiv_2410_08662.vg1_metricDim_le_ceil`.
* `Papers.arxiv_2410_08662.vg2ConjectureBaseVertex`,
  `Papers.arxiv_2410_08662.vg2ConjectureExtraVertex`,
  `Papers.arxiv_2410_08662.vg2ConjectureResolvingFinset`,
  `Papers.arxiv_2410_08662.isMetricGenerator_vg2ConjectureResolvingFinset`,
  `Papers.arxiv_2410_08662.vg2_metricDim_le_ceil`,
  `Papers.arxiv_2410_08662.vg1_eq_vg2_metricDim_of_conjecture`.
* `Papers.arxiv_2410_08662.erratum_table1_vg2_diam_counterexample`,
  `Papers.arxiv_2410_08662.table1VG1AvgDist`,
  `Papers.arxiv_2410_08662.erratum_table1_vg1_avg_dist_one_one`,
  `Papers.arxiv_2410_08662.erratum_lemma2_proof_witness_out_of_bounds`,
  `Papers.arxiv_2410_08662.erratum_lemma4_vg1_sphere_inter_empty`,
  `Papers.arxiv_2410_08662.erratum_lemma8_vg2_sphere_inter_empty`,
  `Papers.arxiv_2410_08662.erratum_vg1_conjecture_witness_odd`,
  `Papers.arxiv_2410_08662.erratum_vg1_conjecture_witness_even`.

## Source correspondence

* `MDVG22.tex`:
  * Section 2, Table 1 (diameter and average distance formulas).
  * Section 3, Lemma 2, Lemma 4, Lemma 8, Conjecture 1, and the explicit resolving-set
    constructions for $n > 2m + 1$.

## Formalization Notes

* **Table 1 diameter of $VG^2_{m,n}$**: Table 1 lists $\mathrm{diam}(VG^2_{m,n}) = 2n$. The
  exact diameter for $1 \le m < n$ is $2n - 2$, witnessed at $m = 1, n = 2$ by
  `erratum_table1_vg2_diam_counterexample`.
* **Table 1 average distance of $VG^1_{m,n}$**: Table 1 lists a degree-$5$ rational function
  which evaluates to $41/30$ at $(m, n) = (1, 1)$, disagreeing with the true average distance
  $4/3$ over unordered (or ordered distinct) pairs and $1$ over all ordered pairs of
  $VG^1_{1,1} \cong C_4$ (`erratum_table1_vg1_avg_dist_one_one`).
* **Proof of Lemma 2 (Cases 2.3 and 3.3)**: when $n = m + 1$ (e.g. $m = 1, n = 2$), the
  distinguishing vertices $(2n - 2m - 3, 2m)$ and $(2n - 2m - 3, 0)$ have first coordinate $-1$
  and are not vertices of $VG^1_{m,n}$ (`erratum_lemma2_proof_witness_out_of_bounds`).
* **Statements of Lemma 4 and Lemma 8**: stated without existential quantification on the radii
  $(r_1, r_2)$, whereas for arbitrary $(r_1, r_2)$ (such as $r_1 = r_2 = 1$ in $VG^1_{2,3}$ and
  $VG^2_{2,3}$) the sphere intersections $N_{r_1}((1, 0)) \cap N_{r_2}((2n - 1, 0))$ and
  $N_{r_1}((0, 0)) \cap N_{r_2}((2n - 2, 0))$ are empty (`erratum_lemma4_vg1_sphere_inter_empty`,
  `erratum_lemma8_vg2_sphere_inter_empty`).
* **Resolving set construction for $VG^1_{m,n}$ when $n > 2m + 1$ and $m \mid (n - 1)$**: the
  $(k + 1)$-st vertex $(2n, 2(n + m - km) - 1)$ (for $k$ odd) or $(2n, 1 + 2(km - n))$ (for
  $k$ even), where $k = \lceil (n - 1)/m \rceil$, evaluates to $(2n, 2m + 1)$ or $(2n, -1)$ when
  $km = n - 1$, lying outside $[0, 2n] \times [0, 2m]$ (`erratum_vg1_conjecture_witness_odd`,
  `erratum_vg1_conjecture_witness_even`); replacing it by
  $(2n - 1, \text{if } k \equiv 1 \pmod 2 \text{ then } 2m \text{ else } 0)$ yields a valid
  resolving set of cardinality $k + 1$ (`vg1ConjectureResolvingFinset`).
-/

@[expose] public section

namespace Papers.arxiv_2410_08662

/-! ### Conjecture on the Metric Dimension for $n > 2m + 1$ -/

section Conjecture

/-- Integer-division formula for $\lceil (n - 1) / m \rceil$ when $1 \le m$ and $1 \le n$. -/
theorem natCeil_sub_one_div_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nat.ceil (((n : ℚ) - 1) / m) = (n + m - 2) / m := by
  set k : ℕ := (n + m - 2) / m
  have hm_pos : (0 : ℚ) < m := Nat.cast_pos.mpr hm
  have hlt_mul : n + m - 2 < k * m + m := by
    simpa [k, Nat.add_mul, one_mul] using Nat.lt_div_mul_add hm
  have hmul_le : k * m ≤ n + m - 2 := Nat.div_mul_le_self (n + m - 2) m
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hm_pos]
    have hnat : n - 1 ≤ k * m := by omega
    have hrat : ((n - 1 : ℕ) : ℚ) ≤ ((k * m : ℕ) : ℚ) := Nat.cast_le.mpr hnat
    simpa [Nat.cast_sub hn, Nat.cast_mul] using hrat
  · by_cases hk0 : k = 0
    · simp [hk0]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hlt_nat : (k - 1) * m < n - 1 := by
        have hkm : k * m = (k - 1) * m + m := by
          conv_lhs => rw [← Nat.sub_add_cancel hk1, Nat.add_mul, one_mul]
        omega
      have hlt_rat : (((k - 1) * m : ℕ) : ℚ) < ((n - 1 : ℕ) : ℚ) := Nat.cast_lt.mpr hlt_nat
      have hdiv_lt : ((k - 1 : ℕ) : ℚ) < ((n : ℚ) - 1) / m := by
        rw [lt_div_iff₀ hm_pos]
        simpa [Nat.cast_sub hn, Nat.cast_mul] using hlt_rat
      have hceil_gt : k - 1 < Nat.ceil (((n : ℚ) - 1) / m) := Nat.lt_ceil.mpr hdiv_lt
      omega

/-- Conjecture on the exact metric dimension of $VG^1_{m,n}$ and $VG^2_{m,n}$ in the regime
$n > 2m + 1$: both graphs have metric dimension $\lceil (n - 1) / m \rceil + 1$. -/
def villarceauMetricDimConjecture : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 2 * m + 1 < n →
    (vg1Graph m n).metricDim = Nat.ceil (((n : ℚ) - 1) / m) + 1 ∧
      (vg2Graph m n).metricDim = Nat.ceil (((n : ℚ) - 1) / m) + 1

/-- Definitional expansion of `villarceauMetricDimConjecture`. -/
theorem villarceauMetricDimConjecture_def :
    villarceauMetricDimConjecture ↔
      ∀ m n : ℕ, 1 ≤ m → 2 * m + 1 < n →
        (vg1Graph m n).metricDim = Nat.ceil (((n : ℚ) - 1) / m) + 1 ∧
          (vg2Graph m n).metricDim = Nat.ceil (((n : ℚ) - 1) / m) + 1 :=
  Iff.rfl

/-- Equivalent natural-number division formulation of `villarceauMetricDimConjecture`. -/
theorem villarceauMetricDimConjecture_iff :
    villarceauMetricDimConjecture ↔
      ∀ m n : ℕ, 1 ≤ m → 2 * m + 1 < n →
        (vg1Graph m n).metricDim = (n + m - 2) / m + 1 ∧
          (vg2Graph m n).metricDim = (n + m - 2) / m + 1 := by
  refine forall₄_congr fun m n hm hmn ↦ ?_
  rw [natCeil_sub_one_div_eq hm (by omega)]

end Conjecture

/-! ### Unconditional Resolving Sets and Upper Bounds for $n > 2m + 1$ -/

section UpperBounds

private lemma three_le_conjecture_k {m n : ℕ} (hm : 1 ≤ m) (hmn : 2 * m + 1 < n) :
    3 ≤ (n + m - 2) / m := by
  rw [Nat.le_div_iff_mul_le hm]
  omega

private lemma conjecture_k_mul_bounds {m n : ℕ} (hm : 1 ≤ m) (hmn : 2 * m + 1 < n) :
    (n + m - 2) / m * m ≤ n + m - 2 ∧ n - 1 ≤ (n + m - 2) / m * m := by
  have hle : (n + m - 2) / m * m ≤ n + m - 2 := Nat.div_mul_le_self (n + m - 2) m
  have hlt : n + m - 2 < (n + m - 2) / m * m + m := by
    simpa [Nat.add_mul, one_mul] using Nat.lt_div_mul_add hm
  omega

private lemma eq_of_max_abs_sub_eq_int {a b c y₁ y₂ : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hc : a + b = c)
    (h1 : max |a| |y₁| = max |a| |y₂|)
    (h2 : max |b| |y₁ - c| = max |b| |y₂ - c|) :
    y₁ = y₂ := by
  subst hc
  rw [abs_of_nonneg ha, abs_of_nonneg hy₁, abs_of_nonneg hy₂] at h1
  rw [abs_of_nonneg hb] at h2
  rcases le_total y₁ (a + b) with h1' | h1' <;>
    rcases le_total y₂ (a + b) with h2' | h2'
  · rw [abs_of_nonpos (sub_nonpos.mpr h1'), abs_of_nonpos (sub_nonpos.mpr h2')] at h2; omega
  · rw [abs_of_nonpos (sub_nonpos.mpr h1'), abs_of_nonneg (sub_nonneg.mpr h2')] at h2; omega
  · rw [abs_of_nonneg (sub_nonneg.mpr h1'), abs_of_nonpos (sub_nonpos.mpr h2')] at h2; omega
  · rw [abs_of_nonneg (sub_nonneg.mpr h1'), abs_of_nonneg (sub_nonneg.mpr h2')] at h2; omega

/-- Coordinate upper bound $2mt \le 2n - 4$ for base resolving landmarks $r_t$ when
$n > 2m + 1$ and $t < (n + m - 2) / m$. -/
theorem base_two_mul_x_bound {m n t : ℕ} (hmn : 2 * m + 1 < n)
    (ht : t < (n + m - 2) / m) :
    2 * (m : ℤ) * t ≤ 2 * (n : ℤ) - 4 := by
  have hkm : (n + m - 2) / m * m ≤ n + m - 2 := Nat.div_mul_le_self _ _
  have htm : t * m + m ≤ n + m - 2 := by
    calc t * m + m = (t + 1) * m := by ring
      _ ≤ (n + m - 2) / m * m := Nat.mul_le_mul_right m ht
      _ ≤ n + m - 2 := hkm
  have htm_nat : t * m ≤ n - 2 := by omega
  have htm_int : (t : ℤ) * m ≤ (n : ℤ) - 2 := by
    have hcast : ((t * m : ℕ) : ℤ) ≤ ((n - 2 : ℕ) : ℤ) := Nat.cast_le.mpr htm_nat
    omega
  calc 2 * (m : ℤ) * t = 2 * ((t : ℤ) * m) := by ring
    _ ≤ 2 * ((n : ℤ) - 2) := by linarith
    _ = 2 * (n : ℤ) - 4 := by ring

/-- Base resolving landmark $r_t = (1 + 2mt, m(1 + (-1)^{t+1}))$ in $VG^1_{m,n}$ for
$0 \le t < \lceil (n - 1) / m \rceil$. -/
def vg1ConjectureBaseVertex (m n : ℕ) (hmn : 2 * m + 1 < n)
    (t : ℕ) (ht : t < (n + m - 2) / m) : VG1Vertex m n :=
  have h2mt : 2 * (m : ℤ) * t ≤ 2 * (n : ℤ) - 4 := base_two_mul_x_bound hmn ht
  VG1Vertex.mkOfCoords
    (1 + 2 * (m : ℤ) * t)
    (if t % 2 = 0 then 0 else 2 * (m : ℤ))
    (by positivity)
    (by omega)
    (by split_ifs <;> omega)
    (by split_ifs <;> omega)
    (by rw [mul_assoc]; split_ifs <;> omega)

/-- Definitional expansion of `vg1ConjectureBaseVertex`. -/
theorem vg1ConjectureBaseVertex_def (m n : ℕ) (hmn : 2 * m + 1 < n)
    (t : ℕ) (ht : t < (n + m - 2) / m) :
    (vg1ConjectureBaseVertex m n hmn t ht).1 =
      (1 + 2 * (m : ℤ) * t, if t % 2 = 0 then 0 else 2 * (m : ℤ)) :=
  rfl

/-- First coordinate of `vg1ConjectureBaseVertex`. -/
@[simp, grind =]
theorem vg1ConjectureBaseVertex_fst (m n : ℕ) (hmn : 2 * m + 1 < n)
    (t : ℕ) (ht : t < (n + m - 2) / m) :
    (vg1ConjectureBaseVertex m n hmn t ht).1.1 = 1 + 2 * (m : ℤ) * t :=
  rfl

/-- Second coordinate of `vg1ConjectureBaseVertex`. -/
@[simp, grind =]
theorem vg1ConjectureBaseVertex_snd (m n : ℕ) (hmn : 2 * m + 1 < n)
    (t : ℕ) (ht : t < (n + m - 2) / m) :
    (vg1ConjectureBaseVertex m n hmn t ht).1.2 =
      if t % 2 = 0 then 0 else 2 * (m : ℤ) :=
  rfl

/-- Additional resolving landmark $p_*$ in $VG^1_{m,n}$ for $n > 2m + 1$. When $m \nmid (n - 1)$,
this matches $(2n, 2(n + m - km) - 1)$ for $k$ odd and $(2n, 1 + 2(km - n))$ for $k$ even; when
$m \mid (n - 1)$, it repairs the out-of-bounds formula to $(2n - 1, 2m)$ for $k$ odd and
$(2n - 1, 0)$ for $k$ even. -/
def vg1ConjectureExtraVertex (m n : ℕ) (hm : 1 ≤ m) (hmn : 2 * m + 1 < n) :
    VG1Vertex m n :=
  let k : ℕ := (n + m - 2) / m
  let s : ℕ := k * m - (n - 1)
  have hle_nat : k * m ≤ n + m - 2 := Nat.div_mul_le_self (n + m - 2) m
  have hlt_nat : n + m - 2 < k * m + m := by
    simpa [k, Nat.add_mul, one_mul] using Nat.lt_div_mul_add hm
  have hge_nat : n - 1 ≤ k * m := by omega
  if _hs : s = 0 then
    VG1Vertex.mkOfCoords
      (2 * (n : ℤ) - 1)
      (if k % 2 = 1 then 2 * (m : ℤ) else 0)
      (by omega) (by omega)
      (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
  else
    have hlt_km : n ≤ k * m := by omega
    have hlt_int : (n : ℤ) ≤ (k : ℤ) * m := by
      have hcast : ((n : ℕ) : ℤ) ≤ ((k * m : ℕ) : ℤ) := Nat.cast_le.mpr hlt_km
      omega
    have hle_int : (k : ℤ) * m ≤ n + m - 2 := by
      have hcast : ((k * m : ℕ) : ℤ) ≤ ((n + m - 2 : ℕ) : ℤ) := Nat.cast_le.mpr hle_nat
      omega
    VG1Vertex.mkOfCoords
      (2 * (n : ℤ))
      (if k % 2 = 1 then 2 * ((n : ℤ) + m - (k : ℤ) * m) - 1
        else 1 + 2 * ((k : ℤ) * m - n))
      (by omega) (by omega)
      (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)

/-- Coordinate evaluation of `vg1ConjectureExtraVertex` when $m \mid (n - 1)$. -/
@[simp]
theorem vg1ConjectureExtraVertex_of_eq_zero {m n : ℕ} (hm : 1 ≤ m) (hmn : 2 * m + 1 < n)
    (hs : (n + m - 2) / m * m - (n - 1) = 0) :
    (vg1ConjectureExtraVertex m n hm hmn).1 =
      (2 * (n : ℤ) - 1, if ((n + m - 2) / m) % 2 = 1 then 2 * (m : ℤ) else 0) := by
  rw [vg1ConjectureExtraVertex]
  dsimp only
  rw [dite_eq_left hs]
  rfl

/-- Coordinate evaluation of `vg1ConjectureExtraVertex` when $m \nmid (n - 1)$. -/
@[simp]
theorem vg1ConjectureExtraVertex_of_ne_zero {m n : ℕ} (hm : 1 ≤ m) (hmn : 2 * m + 1 < n)
    (hs : (n + m - 2) / m * m - (n - 1) ≠ 0) :
    (vg1ConjectureExtraVertex m n hm hmn).1 =
      (2 * (n : ℤ),
        if ((n + m - 2) / m) % 2 = 1 then
          2 * ((n : ℤ) + m - ((n + m - 2) / m : ℕ) * m) - 1
        else 1 + 2 * (((n + m - 2) / m : ℕ) * m - n)) := by
  rw [vg1ConjectureExtraVertex]
  dsimp only
  rw [dite_eq_right hs]
  rfl

/-- Candidate resolving set of size $\lceil (n - 1) / m \rceil + 1$ for $VG^1_{m,n}$ when
$n > 2m + 1$. -/
def vg1ConjectureResolvingFinset (m n : ℕ) (hm : 1 ≤ m) (hmn : 2 * m + 1 < n) :
    Finset (VG1Vertex m n) :=
  insert (vg1ConjectureExtraVertex m n hm hmn)
    (Finset.univ.image fun t : Fin ((n + m - 2) / m) ↦
      vg1ConjectureBaseVertex m n hmn t.1 t.2)

private lemma vg1ConjectureBaseVertex_mem {m n : ℕ} (hm : 1 ≤ m) (hmn : 2 * m + 1 < n)
    (t : ℕ) (ht : t < (n + m - 2) / m) :
    vg1ConjectureBaseVertex m n hmn t ht ∈ vg1ConjectureResolvingFinset m n hm hmn :=
  Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, rfl⟩)

private lemma vg1ConjectureExtraVertex_mem {m n : ℕ} (hm : 1 ≤ m) (hmn : 2 * m + 1 < n) :
    vg1ConjectureExtraVertex m n hm hmn ∈ vg1ConjectureResolvingFinset m n hm hmn :=
  Finset.mem_insert_self _ _

/-- The resolving finset `vg1ConjectureResolvingFinset` has cardinality
$(n + m - 2) / m + 1 = \lceil (n - 1) / m \rceil + 1$. -/
theorem card_vg1ConjectureResolvingFinset {m n : ℕ} (hm : 1 ≤ m) (hmn : 2 * m + 1 < n) :
    (vg1ConjectureResolvingFinset m n hm hmn).card = (n + m - 2) / m + 1 := by
  have hinj : Function.Injective (fun t : Fin ((n + m - 2) / m) ↦
      vg1ConjectureBaseVertex m n hmn t.1 t.2) := by
    intro a b hab
    have hfst := congrArg (fun v : VG1Vertex m n ↦ v.1.1) hab
    simp only [vg1ConjectureBaseVertex_fst] at hfst
    have hm0 : (m : ℤ) ≠ 0 := by omega
    have hab_int : (a.1 : ℤ) = (b.1 : ℤ) := by
      have : (a.1 : ℤ) * m = (b.1 : ℤ) * m := by linarith
      exact mul_right_cancel₀ hm0 this
    exact Fin.ext (Int.ofNat.inj hab_int)
  have hnotmem : vg1ConjectureExtraVertex m n hm hmn ∉
      Finset.univ.image (fun t : Fin ((n + m - 2) / m) ↦
        vg1ConjectureBaseVertex m n hmn t.1 t.2) := by
    rw [Finset.mem_image]
    rintro ⟨t, -, hteq⟩
    have hfst := congrArg (fun v : VG1Vertex m n ↦ v.1.1) hteq
    have hbound := base_two_mul_x_bound hmn t.2
    rw [vg1ConjectureBaseVertex_fst] at hfst
    by_cases hs : (n + m - 2) / m * m - (n - 1) = 0
    · rw [vg1ConjectureExtraVertex_of_eq_zero hm hmn hs] at hfst
      dsimp only at hfst
      omega
    · rw [vg1ConjectureExtraVertex_of_ne_zero hm hmn hs] at hfst
      dsimp only at hfst
      omega
  rw [vg1ConjectureResolvingFinset, Finset.card_insert_of_notMem hnotmem,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma vg1_dist_eq {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (r u : VG1Vertex m n) :
    (vg1Graph m n).dist r u =
      max (Int.natAbs (u.1.1 - r.1.1)) (Int.natAbs (u.1.2 - r.1.2)) := by
  rw [vg1Graph_dist hm hmn]
  omega

private lemma vg1_dist_int_eq {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {r u v : VG1Vertex m n}
    (h : (vg1Graph m n).dist r u = (vg1Graph m n).dist r v) :
    max |u.1.1 - r.1.1| |u.1.2 - r.1.2| = max |v.1.1 - r.1.1| |v.1.2 - r.1.2| := by
  rw [vg1_dist_eq hm hmn r u, vg1_dist_eq hm hmn r v] at h
  have h1 : ((max (Int.natAbs (u.1.1 - r.1.1)) (Int.natAbs (u.1.2 - r.1.2)) : ℕ) : ℤ) =
      ((max (Int.natAbs (v.1.1 - r.1.1)) (Int.natAbs (v.1.2 - r.1.2)) : ℕ) : ℤ) :=
    congrArg Nat.cast h
  simpa [Nat.cast_max, Int.natCast_natAbs] using h1

private lemma vg1_resolving_fst_eq {m n : ℕ} (hm : 1 ≤ m) (hmn : 2 * m + 1 < n)
    {u v : VG1Vertex m n}
    (hdist : ∀ r ∈ vg1ConjectureResolvingFinset m n hm hmn,
      (vg1Graph m n).dist r u = (vg1Graph m n).dist r v) :
    u.1.1 = v.1.1 := by
  have hk3 : 3 ≤ (n + m - 2) / m := three_le_conjecture_k hm hmn
  have hu := (isVG1Vertex_iff m n u.1).mp u.2
  have hv := (isVG1Vertex_iff m n v.1).mp v.2
  have hd0 := hdist _ (vg1ConjectureBaseVertex_mem hm hmn 0 (by omega))
  have hd2 := hdist _ (vg1ConjectureBaseVertex_mem hm hmn 2 (by omega))
  rw [vg1_dist_eq hm (by omega), vg1_dist_eq hm (by omega)] at hd0 hd2
  simp only [vg1ConjectureBaseVertex_fst, vg1ConjectureBaseVertex_snd, Nat.cast_zero, mul_zero,
    add_zero, Nat.zero_mod, ↓reduceIte, sub_zero, Nat.cast_ofNat, Nat.reduceMod] at hd0 hd2
  by_cases hgt : 2 * m < max (Int.natAbs (u.1.1 - 1)) (Int.natAbs u.1.2)
  · omega
  · have hle1 : u.1.1 ≤ 1 + 4 * (m : ℤ) := by omega
    have hle2 : v.1.1 ≤ 1 + 4 * (m : ℤ) := by omega
    omega

/-- For $1 \le m$ and $n > 2m + 1$, `vg1ConjectureResolvingFinset m n hm hmn` is a metric
generator for `vg1Graph m n`. -/
theorem isMetricGenerator_vg1ConjectureResolvingFinset {m n : ℕ}
    (hm : 1 ≤ m) (hmn : 2 * m + 1 < n) :
    (vg1Graph m n).IsMetricGenerator
      (vg1ConjectureResolvingFinset m n hm hmn : Set (VG1Vertex m n)) := by
  rw [(connected_vg1Graph hm (by omega)).isMetricGenerator_iff_dist]
  intro u v huv
  by_contra hnot
  push Not at hnot
  have hx : u.1.1 = v.1.1 := vg1_resolving_fst_eq hm hmn hnot
  have hu := (isVG1Vertex_iff m n u.1).mp u.2
  have hv := (isVG1Vertex_iff m n v.1).mp v.2
  set k : ℕ := (n + m - 2) / m
  have hk3 : 3 ≤ k := three_le_conjecture_k hm hmn
  have hk_bounds := conjecture_k_mul_bounds hm hmn
  have hy : u.1.2 = v.1.2 := by
    by_cases hx0 : u.1.1 = 0
    · have hd0 := hnot _ (vg1ConjectureBaseVertex_mem hm hmn 0 (by omega))
      rw [vg1_dist_eq hm (by omega), vg1_dist_eq hm (by omega)] at hd0
      simp only [vg1ConjectureBaseVertex_fst, vg1ConjectureBaseVertex_snd, Nat.cast_zero, mul_zero,
        add_zero, Nat.zero_mod, ↓reduceIte, sub_zero] at hd0
      omega
    · by_cases hx_mid : u.1.1 ≤ 1 + 2 * (m : ℤ) * ((k - 1 : ℕ) : ℤ)
      · set t : ℕ := min ((u.1.1.toNat - 1) / (2 * m)) (k - 2)
        have ht1 : t < k := by omega
        have ht2 : t + 1 < k := by omega
        have hu_toNat : ((u.1.1.toNat : ℕ) : ℤ) = u.1.1 := by omega
        have htx_lo : 1 + 2 * (m : ℤ) * t ≤ u.1.1 := by
          have hdiv_le : (u.1.1.toNat - 1) / (2 * m) * (2 * m) ≤ u.1.1.toNat - 1 :=
            Nat.div_mul_le_self _ _
          have ht_le : t * (2 * m) ≤ u.1.1.toNat - 1 :=
            (Nat.mul_le_mul_right (2 * m) (min_le_left _ _)).trans hdiv_le
          have ht_int : (t : ℤ) * (2 * (m : ℤ)) ≤ u.1.1 - 1 := by
            have hcast : ((t * (2 * m) : ℕ) : ℤ) ≤ ((u.1.1.toNat - 1 : ℕ) : ℤ) :=
              Nat.cast_le.mpr ht_le
            push_cast at hcast
            omega
          have hmul : 2 * (m : ℤ) * t = (t : ℤ) * (2 * (m : ℤ)) := by ring
          omega
        have htx_hi : u.1.1 ≤ 1 + 2 * (m : ℤ) * ((t + 1 : ℕ) : ℤ) := by
          by_cases hmin : (u.1.1.toNat - 1) / (2 * m) ≤ k - 2
          · have hteq : t = (u.1.1.toNat - 1) / (2 * m) := min_eq_left hmin
            have hlt_mul : u.1.1.toNat - 1 < t * (2 * m) + 2 * m := by
              rw [hteq]
              simpa [Nat.add_mul, one_mul] using Nat.lt_div_mul_add (by omega : 0 < 2 * m)
            have hlt_int : u.1.1 - 1 < (t : ℤ) * (2 * (m : ℤ)) + 2 * (m : ℤ) := by
              have hcast : ((u.1.1.toNat - 1 : ℕ) : ℤ) < ((t * (2 * m) + 2 * m : ℕ) : ℤ) :=
                Nat.cast_lt.mpr hlt_mul
              push_cast at hcast
              omega
            have hmul : 2 * (m : ℤ) * ((t + 1 : ℕ) : ℤ) =
                (t : ℤ) * (2 * (m : ℤ)) + 2 * (m : ℤ) := by
              push_cast; ring
            omega
          · have hteq : t = k - 2 := min_eq_right (by omega)
            have htk : t + 1 = k - 1 := by omega
            rw [htk]
            exact hx_mid
        push_cast at htx_hi
        have hdt1 := vg1_dist_int_eq hm (by omega)
          (hnot _ (vg1ConjectureBaseVertex_mem hm hmn t ht1))
        have hdt2 := vg1_dist_int_eq hm (by omega)
          (hnot _ (vg1ConjectureBaseVertex_mem hm hmn (t + 1) ht2))
        simp only [vg1ConjectureBaseVertex_fst, vg1ConjectureBaseVertex_snd, ← hx,
          Nat.cast_add, Nat.cast_one] at hdt1 hdt2
        by_cases htpar : t % 2 = 0
        · have htpar1 : (t + 1) % 2 ≠ 0 := by omega
          simp only [htpar, ↓reduceIte, htpar1, sub_zero] at hdt1 hdt2
          rw [abs_sub_comm u.1.1 _] at hdt2
          exact eq_of_max_abs_sub_eq_int (by omega) (by omega) hu.2.2.1 hv.2.2.1
            (by ring) hdt1 hdt2
        · have htpar1 : (t + 1) % 2 = 0 := by omega
          simp only [htpar, ↓reduceIte, htpar1, sub_zero] at hdt1 hdt2
          rw [abs_sub_comm u.1.1 _] at hdt2
          exact eq_of_max_abs_sub_eq_int (by omega) (by omega) hu.2.2.1 hv.2.2.1
            (by ring) hdt2 hdt1
      · have hdtk := vg1_dist_int_eq hm (by omega)
          (hnot _ (vg1ConjectureBaseVertex_mem hm hmn (k - 1) (by omega)))
        have hdp := vg1_dist_int_eq hm (by omega)
          (hnot _ (vg1ConjectureExtraVertex_mem hm hmn))
        simp only [vg1ConjectureBaseVertex_fst, vg1ConjectureBaseVertex_snd, ← hx] at hdtk
        have hk1 : 1 ≤ k := by omega
        have hkm_cast : 2 * (m : ℤ) * ((k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) * m - 2 * m := by
          rw [Nat.cast_sub hk1, Nat.cast_one]; ring
        have hk_nat : (n + m - 2) / m = k := rfl
        by_cases hs : k * m - (n - 1) = 0
        · rw [vg1ConjectureExtraVertex_of_eq_zero hm hmn hs, hk_nat] at hdp
          dsimp only at hdp
          rw [← hx] at hdp
          have hkm_eq : 2 * (k : ℤ) * m = 2 * (n : ℤ) - 2 := by
            have h1 : k * m = n - 1 := by dsimp [k] at *; omega
            have h2 : ((k * m : ℕ) : ℤ) = ((n - 1 : ℕ) : ℤ) := congrArg Nat.cast h1
            rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at h2
            calc 2 * (k : ℤ) * m = 2 * ((k : ℤ) * m) := by ring
              _ = 2 * ((n : ℤ) - 1) := by omega
              _ = 2 * (n : ℤ) - 2 := by ring
          by_cases hkpar : k % 2 = 1
          · have hkpar1 : (k - 1) % 2 = 0 := by omega
            simp only [hkpar, ↓reduceIte, hkpar1, sub_zero] at hdtk hdp
            by_cases hx2n : u.1.1 = 2 * n
            · have h1 : |u.1.1 - (2 * (n : ℤ) - 1)| = 1 := by rw [hx2n]; norm_num
              rw [h1] at hdp
              have hu_le : u.1.2 ≤ 2 * m - 1 := by omega
              have hv_le : v.1.2 ≤ 2 * m - 1 := by omega
              rw [abs_sub_comm u.1.2 _, abs_of_nonneg (by omega),
                abs_sub_comm v.1.2 _, abs_of_nonneg (by omega)] at hdp
              omega
            · rw [abs_sub_comm u.1.1 _] at hdp
              exact eq_of_max_abs_sub_eq_int (by omega) (by omega) hu.2.2.1 hv.2.2.1
                (by rw [hkm_cast, hkm_eq]; ring) hdtk hdp
          · have hkpar1 : (k - 1) % 2 ≠ 0 := by omega
            simp only [hkpar, ↓reduceIte, hkpar1, sub_zero] at hdtk hdp
            by_cases hx2n : u.1.1 = 2 * n
            · have h1 : |u.1.1 - (2 * (n : ℤ) - 1)| = 1 := by rw [hx2n]; norm_num
              rw [h1] at hdp
              have hu_ge : 1 ≤ u.1.2 := by omega
              have hv_ge : 1 ≤ v.1.2 := by omega
              rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)] at hdp
              omega
            · rw [abs_sub_comm u.1.1 _] at hdp
              exact eq_of_max_abs_sub_eq_int (by omega) (by omega) hu.2.2.1 hv.2.2.1
                (by rw [hkm_cast, hkm_eq]; ring) hdp hdtk
        · rw [vg1ConjectureExtraVertex_of_ne_zero hm hmn hs, hk_nat] at hdp
          dsimp only at hdp
          rw [← hx] at hdp
          by_cases hkpar : k % 2 = 1
          · have hkpar1 : (k - 1) % 2 = 0 := by omega
            simp only [hkpar, ↓reduceIte, hkpar1, sub_zero] at hdtk hdp
            rw [abs_sub_comm u.1.1 _] at hdp
            exact eq_of_max_abs_sub_eq_int (by omega) (by omega) hu.2.2.1 hv.2.2.1
              (by rw [hkm_cast]; ring) hdtk hdp
          · have hkpar1 : (k - 1) % 2 ≠ 0 := by omega
            simp only [hkpar, ↓reduceIte, hkpar1] at hdtk hdp
            rw [abs_sub_comm u.1.2 _, abs_sub_comm v.1.2 _] at hdtk
            rw [abs_sub_comm u.1.1 _] at hdp
            have hu_eq : |u.1.2 - (1 + 2 * ((k : ℤ) * m - n))| =
                |(2 * (m : ℤ) - u.1.2) - (2 * (m : ℤ) - (1 + 2 * ((k : ℤ) * m - n)))| := by
              rw [abs_sub_comm u.1.2 _]; congr 1; ring
            have hv_eq : |v.1.2 - (1 + 2 * ((k : ℤ) * m - n))| =
                |(2 * (m : ℤ) - v.1.2) - (2 * (m : ℤ) - (1 + 2 * ((k : ℤ) * m - n)))| := by
              rw [abs_sub_comm v.1.2 _]; congr 1; ring
            rw [hu_eq, hv_eq] at hdp
            have hy' := eq_of_max_abs_sub_eq_int (by omega) (by omega)
              (by omega : 0 ≤ 2 * (m : ℤ) - u.1.2) (by omega : 0 ≤ 2 * (m : ℤ) - v.1.2)
              (by rw [hkm_cast]; ring) hdtk hdp
            omega
  exact huv (VG1Vertex.ext (Prod.ext hx hy))

/-- Unconditional upper bound on $\dim(VG^1_{m,n})$ for $1 \le m$ and $n > 2m + 1$:
$\dim(VG^1_{m,n}) \le \lceil (n - 1) / m \rceil + 1$. -/
theorem vg1_metricDim_le_ceil {m n : ℕ} (hm : 1 ≤ m) (hmn : 2 * m + 1 < n) :
    (vg1Graph m n).metricDim ≤ Nat.ceil (((n : ℚ) - 1) / m) + 1 := by
  rw [natCeil_sub_one_div_eq hm (by omega), ← card_vg1ConjectureResolvingFinset hm hmn]
  exact SimpleGraph.metricDim_le_of_isMetricGenerator
    (isMetricGenerator_vg1ConjectureResolvingFinset hm hmn)

/-- Base resolving landmark $r_t = (2mt, m(1 + (-1)^{t+1}))$ in $VG^2_{m,n}$ for
$0 \le t < \lceil (n - 1) / m \rceil$. -/
def vg2ConjectureBaseVertex (m n : ℕ) (hmn : 2 * m + 1 < n)
    (t : ℕ) (ht : t < (n + m - 2) / m) : VG2Vertex m n :=
  have h2mt : 2 * (m : ℤ) * t ≤ 2 * (n : ℤ) - 4 := base_two_mul_x_bound hmn ht
  VG2Vertex.mkOfCoords
    (2 * (m : ℤ) * t)
    (if t % 2 = 0 then 0 else 2 * (m : ℤ))
    (by positivity)
    (by omega)
    (by split_ifs <;> omega)
    (by split_ifs <;> omega)
    (by rw [mul_assoc]; split_ifs <;> omega)

/-- Definitional expansion of `vg2ConjectureBaseVertex`. -/
theorem vg2ConjectureBaseVertex_def (m n : ℕ) (hmn : 2 * m + 1 < n)
    (t : ℕ) (ht : t < (n + m - 2) / m) :
    (vg2ConjectureBaseVertex m n hmn t ht).1 =
      (2 * (m : ℤ) * t, if t % 2 = 0 then 0 else 2 * (m : ℤ)) :=
  rfl

/-- First coordinate of `vg2ConjectureBaseVertex`. -/
@[simp, grind =]
theorem vg2ConjectureBaseVertex_fst (m n : ℕ) (hmn : 2 * m + 1 < n)
    (t : ℕ) (ht : t < (n + m - 2) / m) :
    (vg2ConjectureBaseVertex m n hmn t ht).1.1 = 2 * (m : ℤ) * t :=
  rfl

/-- Second coordinate of `vg2ConjectureBaseVertex`. -/
@[simp, grind =]
theorem vg2ConjectureBaseVertex_snd (m n : ℕ) (hmn : 2 * m + 1 < n)
    (t : ℕ) (ht : t < (n + m - 2) / m) :
    (vg2ConjectureBaseVertex m n hmn t ht).1.2 =
      if t % 2 = 0 then 0 else 2 * (m : ℤ) :=
  rfl

/-- Additional resolving landmark $p_*$ in $VG^2_{m,n}$ for $n > 2m + 1$:
$(2n - 2, 2(n + m - km - 1))$ when $k = \lceil (n - 1) / m \rceil$ is odd, and
$(2n - 2, 2(km - n + 1))$ when $k$ is even. -/
def vg2ConjectureExtraVertex (m n : ℕ) (hm : 1 ≤ m) (hmn : 2 * m + 1 < n) :
    VG2Vertex m n :=
  let k : ℕ := (n + m - 2) / m
  have hle_nat : k * m ≤ n + m - 2 := Nat.div_mul_le_self (n + m - 2) m
  have hlt_nat : n + m - 2 < k * m + m := by
    simpa [k, Nat.add_mul, one_mul] using Nat.lt_div_mul_add hm
  have hge_nat : n - 1 ≤ k * m := by omega
  have hle_int : (k : ℤ) * m ≤ n + m - 2 := by
    have hcast : ((k * m : ℕ) : ℤ) ≤ ((n + m - 2 : ℕ) : ℤ) := Nat.cast_le.mpr hle_nat
    omega
  have hge_int : (n : ℤ) - 1 ≤ (k : ℤ) * m := by
    have hcast : ((n - 1 : ℕ) : ℤ) ≤ ((k * m : ℕ) : ℤ) := Nat.cast_le.mpr hge_nat
    omega
  VG2Vertex.mkOfCoords
    (2 * (n : ℤ) - 2)
    (if k % 2 = 1 then 2 * ((n : ℤ) + m - (k : ℤ) * m - 1)
      else 2 * ((k : ℤ) * m - n + 1))
    (by omega) (by omega)
    (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)

/-- Coordinate evaluation of `vg2ConjectureExtraVertex`. -/
@[simp, grind =]
theorem vg2ConjectureExtraVertex_apply (m n : ℕ) (hm : 1 ≤ m) (hmn : 2 * m + 1 < n) :
    (vg2ConjectureExtraVertex m n hm hmn).1 =
      (2 * (n : ℤ) - 2,
        if ((n + m - 2) / m) % 2 = 1 then
          2 * ((n : ℤ) + m - ((n + m - 2) / m : ℕ) * m - 1)
        else 2 * (((n + m - 2) / m : ℕ) * m - n + 1)) :=
  rfl

/-- Candidate resolving set of size $\lceil (n - 1) / m \rceil + 1$ for $VG^2_{m,n}$ when
$n > 2m + 1$. -/
def vg2ConjectureResolvingFinset (m n : ℕ) (hm : 1 ≤ m) (hmn : 2 * m + 1 < n) :
    Finset (VG2Vertex m n) :=
  insert (vg2ConjectureExtraVertex m n hm hmn)
    (Finset.univ.image fun t : Fin ((n + m - 2) / m) ↦
      vg2ConjectureBaseVertex m n hmn t.1 t.2)

private lemma vg2ConjectureBaseVertex_mem {m n : ℕ} (hm : 1 ≤ m) (hmn : 2 * m + 1 < n)
    (t : ℕ) (ht : t < (n + m - 2) / m) :
    vg2ConjectureBaseVertex m n hmn t ht ∈ vg2ConjectureResolvingFinset m n hm hmn :=
  Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, rfl⟩)

private lemma vg2ConjectureExtraVertex_mem {m n : ℕ} (hm : 1 ≤ m) (hmn : 2 * m + 1 < n) :
    vg2ConjectureExtraVertex m n hm hmn ∈ vg2ConjectureResolvingFinset m n hm hmn :=
  Finset.mem_insert_self _ _

/-- The resolving finset `vg2ConjectureResolvingFinset` has cardinality
$(n + m - 2) / m + 1 = \lceil (n - 1) / m \rceil + 1$. -/
theorem card_vg2ConjectureResolvingFinset {m n : ℕ} (hm : 1 ≤ m) (hmn : 2 * m + 1 < n) :
    (vg2ConjectureResolvingFinset m n hm hmn).card = (n + m - 2) / m + 1 := by
  have hinj : Function.Injective (fun t : Fin ((n + m - 2) / m) ↦
      vg2ConjectureBaseVertex m n hmn t.1 t.2) := by
    intro a b hab
    have hfst := congrArg (fun v : VG2Vertex m n ↦ v.1.1) hab
    simp only [vg2ConjectureBaseVertex_fst] at hfst
    have hm0 : (m : ℤ) ≠ 0 := by omega
    have hab_int : (a.1 : ℤ) = (b.1 : ℤ) := by
      have : (a.1 : ℤ) * m = (b.1 : ℤ) * m := by linarith
      exact mul_right_cancel₀ hm0 this
    exact Fin.ext (Int.ofNat.inj hab_int)
  have hnotmem : vg2ConjectureExtraVertex m n hm hmn ∉
      Finset.univ.image (fun t : Fin ((n + m - 2) / m) ↦
        vg2ConjectureBaseVertex m n hmn t.1 t.2) := by
    rw [Finset.mem_image]
    rintro ⟨t, -, hteq⟩
    have hfst := congrArg (fun v : VG2Vertex m n ↦ v.1.1) hteq
    have hbound := base_two_mul_x_bound hmn t.2
    rw [vg2ConjectureBaseVertex_fst, vg2ConjectureExtraVertex_apply] at hfst
    dsimp only at hfst
    omega
  rw [vg2ConjectureResolvingFinset, Finset.card_insert_of_notMem hnotmem,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma vg2_dist_eq {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) (r u : VG2Vertex m n) :
    (vg2Graph m n).dist r u =
      max (Int.natAbs (u.1.1 - r.1.1)) (Int.natAbs (u.1.2 - r.1.2)) := by
  rw [vg2Graph_dist hm hmn]
  omega

private lemma vg2_dist_int_eq {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) {r u v : VG2Vertex m n}
    (h : (vg2Graph m n).dist r u = (vg2Graph m n).dist r v) :
    max |u.1.1 - r.1.1| |u.1.2 - r.1.2| = max |v.1.1 - r.1.1| |v.1.2 - r.1.2| := by
  rw [vg2_dist_eq hm hmn r u, vg2_dist_eq hm hmn r v] at h
  have h1 : ((max (Int.natAbs (u.1.1 - r.1.1)) (Int.natAbs (u.1.2 - r.1.2)) : ℕ) : ℤ) =
      ((max (Int.natAbs (v.1.1 - r.1.1)) (Int.natAbs (v.1.2 - r.1.2)) : ℕ) : ℤ) :=
    congrArg Nat.cast h
  simpa [Nat.cast_max, Int.natCast_natAbs] using h1

private lemma vg2_resolving_fst_eq {m n : ℕ} (hm : 1 ≤ m) (hmn : 2 * m + 1 < n)
    {u v : VG2Vertex m n}
    (hdist : ∀ r ∈ vg2ConjectureResolvingFinset m n hm hmn,
      (vg2Graph m n).dist r u = (vg2Graph m n).dist r v) :
    u.1.1 = v.1.1 := by
  have hk3 : 3 ≤ (n + m - 2) / m := three_le_conjecture_k hm hmn
  have hu := (isVG2Vertex_iff m n u.1).mp u.2
  have hv := (isVG2Vertex_iff m n v.1).mp v.2
  have hd0 := hdist _ (vg2ConjectureBaseVertex_mem hm hmn 0 (by omega))
  have hd2 := hdist _ (vg2ConjectureBaseVertex_mem hm hmn 2 (by omega))
  rw [vg2_dist_eq hm (by omega), vg2_dist_eq hm (by omega)] at hd0 hd2
  simp only [vg2ConjectureBaseVertex_fst, vg2ConjectureBaseVertex_snd, Nat.cast_zero, mul_zero,
    Nat.zero_mod, ↓reduceIte, sub_zero, Nat.cast_ofNat, Nat.reduceMod] at hd0 hd2
  by_cases hgt : 2 * m < max (Int.natAbs u.1.1) (Int.natAbs u.1.2)
  · omega
  · have hle1 : u.1.1 ≤ 4 * (m : ℤ) := by omega
    have hle2 : v.1.1 ≤ 4 * (m : ℤ) := by omega
    omega

/-- For $1 \le m$ and $n > 2m + 1$, `vg2ConjectureResolvingFinset m n hm hmn` is a metric
generator for `vg2Graph m n`. -/
theorem isMetricGenerator_vg2ConjectureResolvingFinset {m n : ℕ}
    (hm : 1 ≤ m) (hmn : 2 * m + 1 < n) :
    (vg2Graph m n).IsMetricGenerator
      (vg2ConjectureResolvingFinset m n hm hmn : Set (VG2Vertex m n)) := by
  rw [(connected_vg2Graph hm (by omega)).isMetricGenerator_iff_dist]
  intro u v huv
  by_contra hnot
  push Not at hnot
  have hx : u.1.1 = v.1.1 := vg2_resolving_fst_eq hm hmn hnot
  have hu := (isVG2Vertex_iff m n u.1).mp u.2
  have hv := (isVG2Vertex_iff m n v.1).mp v.2
  set k : ℕ := (n + m - 2) / m
  have hk3 : 3 ≤ k := three_le_conjecture_k hm hmn
  have hk_bounds := conjecture_k_mul_bounds hm hmn
  have hy : u.1.2 = v.1.2 := by
    by_cases hx_mid : u.1.1 ≤ 2 * (m : ℤ) * ((k - 1 : ℕ) : ℤ)
    · set t : ℕ := min (u.1.1.toNat / (2 * m)) (k - 2)
      have ht1 : t < k := by omega
      have ht2 : t + 1 < k := by omega
      have hu_toNat : ((u.1.1.toNat : ℕ) : ℤ) = u.1.1 := by omega
      have htx_lo : 2 * (m : ℤ) * t ≤ u.1.1 := by
        have hdiv_le : u.1.1.toNat / (2 * m) * (2 * m) ≤ u.1.1.toNat :=
          Nat.div_mul_le_self _ _
        have ht_le : t * (2 * m) ≤ u.1.1.toNat :=
          (Nat.mul_le_mul_right (2 * m) (min_le_left _ _)).trans hdiv_le
        have ht_int : (t : ℤ) * (2 * (m : ℤ)) ≤ u.1.1 := by
          have hcast : ((t * (2 * m) : ℕ) : ℤ) ≤ ((u.1.1.toNat : ℕ) : ℤ) :=
            Nat.cast_le.mpr ht_le
          push_cast at hcast
          omega
        have hmul : 2 * (m : ℤ) * t = (t : ℤ) * (2 * (m : ℤ)) := by ring
        omega
      have htx_hi : u.1.1 ≤ 2 * (m : ℤ) * ((t + 1 : ℕ) : ℤ) := by
        by_cases hmin : u.1.1.toNat / (2 * m) ≤ k - 2
        · have hteq : t = u.1.1.toNat / (2 * m) := min_eq_left hmin
          have hlt_mul : u.1.1.toNat < t * (2 * m) + 2 * m := by
            rw [hteq]
            simpa [Nat.add_mul, one_mul] using Nat.lt_div_mul_add (by omega : 0 < 2 * m)
          have hlt_int : u.1.1 < (t : ℤ) * (2 * (m : ℤ)) + 2 * (m : ℤ) := by
            have hcast : ((u.1.1.toNat : ℕ) : ℤ) < ((t * (2 * m) + 2 * m : ℕ) : ℤ) :=
              Nat.cast_lt.mpr hlt_mul
            push_cast at hcast
            omega
          have hmul : 2 * (m : ℤ) * ((t + 1 : ℕ) : ℤ) =
              (t : ℤ) * (2 * (m : ℤ)) + 2 * (m : ℤ) := by
            push_cast; ring
          omega
        · have hteq : t = k - 2 := min_eq_right (by omega)
          have htk : t + 1 = k - 1 := by omega
          rw [htk]
          exact hx_mid
      push_cast at htx_hi
      have hdt1 := vg2_dist_int_eq hm (by omega)
        (hnot _ (vg2ConjectureBaseVertex_mem hm hmn t ht1))
      have hdt2 := vg2_dist_int_eq hm (by omega)
        (hnot _ (vg2ConjectureBaseVertex_mem hm hmn (t + 1) ht2))
      simp only [vg2ConjectureBaseVertex_fst, vg2ConjectureBaseVertex_snd, ← hx,
        Nat.cast_add, Nat.cast_one] at hdt1 hdt2
      by_cases htpar : t % 2 = 0
      · have htpar1 : (t + 1) % 2 ≠ 0 := by omega
        simp only [htpar, ↓reduceIte, htpar1, sub_zero] at hdt1 hdt2
        rw [abs_sub_comm u.1.1 _] at hdt2
        exact eq_of_max_abs_sub_eq_int (by omega) (by omega) hu.2.2.1 hv.2.2.1
          (by ring) hdt1 hdt2
      · have htpar1 : (t + 1) % 2 = 0 := by omega
        simp only [htpar, ↓reduceIte, htpar1, sub_zero] at hdt1 hdt2
        rw [abs_sub_comm u.1.1 _] at hdt2
        exact eq_of_max_abs_sub_eq_int (by omega) (by omega) hu.2.2.1 hv.2.2.1
          (by ring) hdt2 hdt1
    · have hdtk := vg2_dist_int_eq hm (by omega)
        (hnot _ (vg2ConjectureBaseVertex_mem hm hmn (k - 1) (by omega)))
      have hdp := vg2_dist_int_eq hm (by omega)
        (hnot _ (vg2ConjectureExtraVertex_mem hm hmn))
      have hk_nat : (n + m - 2) / m = k := rfl
      simp only [vg2ConjectureBaseVertex_fst, vg2ConjectureBaseVertex_snd,
        vg2ConjectureExtraVertex_apply, ← hx, hk_nat] at hdtk hdp
      have hk1 : 1 ≤ k := by omega
      have hkm_cast : 2 * (m : ℤ) * ((k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) * m - 2 * m := by
        rw [Nat.cast_sub hk1, Nat.cast_one]; ring
      by_cases hkpar : k % 2 = 1
      · have hkpar1 : (k - 1) % 2 = 0 := by omega
        simp only [hkpar, ↓reduceIte, hkpar1, sub_zero] at hdtk hdp
        rw [abs_sub_comm u.1.1 _] at hdp
        exact eq_of_max_abs_sub_eq_int (by omega) (by omega) hu.2.2.1 hv.2.2.1
          (by rw [hkm_cast]; ring) hdtk hdp
      · have hkpar1 : (k - 1) % 2 ≠ 0 := by omega
        simp only [hkpar, ↓reduceIte, hkpar1] at hdtk hdp
        rw [abs_sub_comm u.1.2 _, abs_sub_comm v.1.2 _] at hdtk
        rw [abs_sub_comm u.1.1 _] at hdp
        have hu_eq : |u.1.2 - 2 * ((k : ℤ) * m - n + 1)| =
            |(2 * (m : ℤ) - u.1.2) - (2 * (m : ℤ) - 2 * ((k : ℤ) * m - n + 1))| := by
          rw [abs_sub_comm u.1.2 _]; congr 1; ring
        have hv_eq : |v.1.2 - 2 * ((k : ℤ) * m - n + 1)| =
            |(2 * (m : ℤ) - v.1.2) - (2 * (m : ℤ) - 2 * ((k : ℤ) * m - n + 1))| := by
          rw [abs_sub_comm v.1.2 _]; congr 1; ring
        rw [hu_eq, hv_eq] at hdp
        have hy' := eq_of_max_abs_sub_eq_int (by omega) (by omega)
          (by omega : 0 ≤ 2 * (m : ℤ) - u.1.2) (by omega : 0 ≤ 2 * (m : ℤ) - v.1.2)
          (by rw [hkm_cast]; ring) hdtk hdp
        omega
  exact huv (VG2Vertex.ext (Prod.ext hx hy))

/-- Unconditional upper bound on $\dim(VG^2_{m,n})$ for $1 \le m$ and $n > 2m + 1$:
$\dim(VG^2_{m,n}) \le \lceil (n - 1) / m \rceil + 1$. -/
theorem vg2_metricDim_le_ceil {m n : ℕ} (hm : 1 ≤ m) (hmn : 2 * m + 1 < n) :
    (vg2Graph m n).metricDim ≤ Nat.ceil (((n : ℚ) - 1) / m) + 1 := by
  rw [natCeil_sub_one_div_eq hm (by omega), ← card_vg2ConjectureResolvingFinset hm hmn]
  exact SimpleGraph.metricDim_le_of_isMetricGenerator
    (isMetricGenerator_vg2ConjectureResolvingFinset hm hmn)

/-- Conditional equality $\dim(VG^1_{m,n}) = \dim(VG^2_{m,n})$ for $1 \le m$ and $n > 2m + 1$
under `villarceauMetricDimConjecture`. -/
theorem vg1_eq_vg2_metricDim_of_conjecture (hconj : villarceauMetricDimConjecture)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : 2 * m + 1 < n) :
    (vg1Graph m n).metricDim = (vg2Graph m n).metricDim := by
  obtain ⟨h1, h2⟩ := hconj m n hm hmn
  exact h1.trans h2.symm

end UpperBounds

/-! ### Source Discrepancy Counterexamples on Genuine Carriers -/

section ErrataCounterexamples

/-- Counterexample showing that the diameter of $VG^2_{1,2}$ is $2$ rather than $2n = 4$. -/
theorem erratum_table1_vg2_diam_counterexample :
    (vg2Graph 1 2).diam = 2 ∧
      (∀ u v : VG2Vertex 1 2, (vg2Graph 1 2).dist u v ≤ 2) ∧
      (∃ u v : VG2Vertex 1 2, (vg2Graph 1 2).dist u v = 2) ∧
      (2 : ℕ) ≠ 2 * 2 :=
  ⟨diam_vg2Graph (by decide) (by decide),
    vg2Graph_dist_le (by decide) (by decide),
    exists_vg2Graph_dist_eq_two_mul_sub_two (by decide) (by decide),
    by decide⟩

/-- Rational average-distance formula reported in the architecture comparison table for
$VG^1_{m,n}$. -/
def table1VG1AvgDist (m n : ℚ) : ℚ :=
  (10 * n ^ 3 - 10 * n + 40 * m ^ 2 * n ^ 3 + 40 * m * n ^ 3 + 60 * m ^ 2 * n ^ 2 +
    30 * m * n ^ 2 + 30 * m ^ 2 * n + 20 * m ^ 4 * n + 40 * m ^ 3 * n - 20 * m * n -
    4 * m ^ 5 + 10 * m ^ 3) /
  (15 * (4 * m ^ 2 * n ^ 2 + 4 * m ^ 2 * n + 4 * m * n ^ 2 + m ^ 2 + n ^ 2 - m - n))

/-- Definitional expansion of `table1VG1AvgDist`. -/
theorem table1VG1AvgDist_def (m n : ℚ) :
    table1VG1AvgDist m n =
      (10 * n ^ 3 - 10 * n + 40 * m ^ 2 * n ^ 3 + 40 * m * n ^ 3 + 60 * m ^ 2 * n ^ 2 +
        30 * m * n ^ 2 + 30 * m ^ 2 * n + 20 * m ^ 4 * n + 40 * m ^ 3 * n - 20 * m * n -
        4 * m ^ 5 + 10 * m ^ 3) /
      (15 * (4 * m ^ 2 * n ^ 2 + 4 * m ^ 2 * n + 4 * m * n ^ 2 + m ^ 2 + n ^ 2 - m - n)) :=
  rfl

/-- At $(m, n) = (1, 1)$, `table1VG1AvgDist 1 1 = 41 / 30`, whereas the true average shortest-path
distance in $VG^1_{1,1}$ is $4 / 3$ over unordered pairs (and over ordered distinct pairs), and $1$
over all $16$ ordered pairs. -/
theorem erratum_table1_vg1_avg_dist_one_one :
    table1VG1AvgDist 1 1 = 41 / 30 ∧
      ((Finset.univ.powersetCard 2).sum (fun s : Finset (VG1Vertex 1 1) ↦
        (s.offDiag.sum fun p ↦ ((vg1Graph 1 1).dist p.1 p.2 : ℚ)) / 2) /
          ((Finset.univ.powersetCard 2 : Finset (Finset (VG1Vertex 1 1))).card : ℚ) = 4 / 3 ∧
        (4 / 3 : ℚ) ≠ table1VG1AvgDist 1 1) ∧
      ((Finset.univ : Finset (VG1Vertex 1 1)).offDiag.sum
        (fun p ↦ ((vg1Graph 1 1).dist p.1 p.2 : ℚ)) /
          ((Finset.univ : Finset (VG1Vertex 1 1)).offDiag.card : ℚ) = 4 / 3 ∧
        (4 / 3 : ℚ) ≠ table1VG1AvgDist 1 1) ∧
      ((Finset.univ : Finset (VG1Vertex 1 1 × VG1Vertex 1 1)).sum
        (fun p ↦ ((vg1Graph 1 1).dist p.1 p.2 : ℚ)) /
          (Fintype.card (VG1Vertex 1 1 × VG1Vertex 1 1) : ℚ) = 1 ∧
        (1 : ℚ) ≠ table1VG1AvgDist 1 1) := by
  have htab : table1VG1AvgDist 1 1 = 41 / 30 := by
    rw [table1VG1AvgDist_def]
    norm_num
  have hdist : ∀ u v : VG1Vertex 1 1, (vg1Graph 1 1).dist u v =
      max (Int.natAbs (u.1.1 - v.1.1)) (Int.natAbs (u.1.2 - v.1.2)) :=
    vg1Graph_dist (by decide) (by decide)
  have hcard1 : (Finset.univ.powersetCard 2 : Finset (Finset (VG1Vertex 1 1))).card = 6 := by
    decide
  have hsum1 : (Finset.univ.powersetCard 2).sum (fun s : Finset (VG1Vertex 1 1) ↦
      s.offDiag.sum fun p ↦ max (Int.natAbs (p.1.1.1 - p.2.1.1))
        (Int.natAbs (p.1.1.2 - p.2.1.2))) = 16 := by
    decide
  have hcard2 : (Finset.univ : Finset (VG1Vertex 1 1)).offDiag.card = 12 := by decide
  have hsum2 : (Finset.univ : Finset (VG1Vertex 1 1)).offDiag.sum
      (fun p ↦ max (Int.natAbs (p.1.1.1 - p.2.1.1)) (Int.natAbs (p.1.1.2 - p.2.1.2))) = 16 := by
    decide
  have hcard3 : Fintype.card (VG1Vertex 1 1 × VG1Vertex 1 1) = 16 := by decide
  have hsum3 : (Finset.univ : Finset (VG1Vertex 1 1 × VG1Vertex 1 1)).sum
      (fun p ↦ max (Int.natAbs (p.1.1.1 - p.2.1.1)) (Int.natAbs (p.1.1.2 - p.2.1.2))) = 16 := by
    decide
  simp only [htab, hdist]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
  rw [hcard1, hsum1, hcard2, hsum2, hcard3, hsum3]
  norm_num

/-- For $m = 1$ and $n = 2$, the points $(2n - 2m - 3, 2m) = (-1, 2)$ and
$(2n - 2m - 3, 0) = (-1, 0)$ lie outside $VG^1_{1,2}$. -/
theorem erratum_lemma2_proof_witness_out_of_bounds :
    ¬ isVG1Vertex 1 2 (2 * 2 - 2 * 1 - 3, 2 * 1) ∧
      ¬ isVG1Vertex 1 2 (2 * 2 - 2 * 1 - 3, 0) := by
  decide

/-- In $VG^1_{2,3}$, the unit spheres centered at $(1, 0)$ and $(5, 0)$ have empty
intersection. -/
theorem erratum_lemma4_vg1_sphere_inter_empty :
    ¬ ∃ v : VG1Vertex 2 3,
      (vg1Graph 2 3).dist
          (VG1Vertex.mkOfCoords 1 0 (by decide) (by decide) (by decide) (by decide) (by decide))
          v = 1 ∧
        (vg1Graph 2 3).dist
          (VG1Vertex.mkOfCoords (2 * 3 - 1) 0
            (by decide) (by decide) (by decide) (by decide) (by decide))
          v = 1 := by
  rintro ⟨v, h1, h2⟩
  rw [vg1Graph_dist (by decide) (by decide)] at h1
  rw [vg1Graph_dist (by decide) (by decide)] at h2
  change max (Int.natAbs (1 - v.1.1)) (Int.natAbs (0 - v.1.2)) = 1 at h1
  change max (Int.natAbs ((2 * 3 - 1 : ℤ) - v.1.1)) (Int.natAbs (0 - v.1.2)) = 1 at h2
  omega

/-- In $VG^2_{2,3}$, the unit spheres centered at $(0, 0)$ and $(4, 0)$ have empty
intersection. -/
theorem erratum_lemma8_vg2_sphere_inter_empty :
    ¬ ∃ v : VG2Vertex 2 3,
      (vg2Graph 2 3).dist
          (VG2Vertex.mkOfCoords 0 0 (by decide) (by decide) (by decide) (by decide) (by decide))
          v = 1 ∧
        (vg2Graph 2 3).dist
          (VG2Vertex.mkOfCoords (2 * 3 - 2) 0
            (by decide) (by decide) (by decide) (by decide) (by decide))
          v = 1 := by
  rintro ⟨v, h1, h2⟩
  rw [vg2Graph_dist (by decide) (by decide)] at h1
  rw [vg2Graph_dist (by decide) (by decide)] at h2
  change max (Int.natAbs (0 - v.1.1)) (Int.natAbs (0 - v.1.2)) = 1 at h1
  change max (Int.natAbs ((2 * 3 - 2 : ℤ) - v.1.1)) (Int.natAbs (0 - v.1.2)) = 1 at h2
  omega

/-- For $m = 1$ and $n = 4$ (where $\lceil (4 - 1)/1 \rceil = 3$ is odd), the proposed additional
landmark $(2n, 2(n + m - \lceil (n - 1)/m \rceil m) - 1) = (8, 3)$ lies outside $VG^1_{1,4}$. -/
theorem erratum_vg1_conjecture_witness_odd :
    ¬ isVG1Vertex 1 4
      (2 * 4, 2 * (4 + 1 - (Nat.ceil (((4 : ℚ) - 1) / 1) : ℤ) * 1) - 1) := by
  have hceil : Nat.ceil (((4 : ℚ) - 1) / 1) = 3 := natCeil_sub_one_div_eq (by decide) (by decide)
  rw [hceil]
  decide

/-- For $m = 1$ and $n = 5$ (where $\lceil (5 - 1)/1 \rceil = 4$ is even), the proposed additional
landmark $(2n, 1 + 2(\lceil (n - 1)/m \rceil m - n)) = (10, -1)$ lies outside $VG^1_{1,5}$. -/
theorem erratum_vg1_conjecture_witness_even :
    ¬ isVG1Vertex 1 5
      (2 * 5, 1 + 2 * ((Nat.ceil (((5 : ℚ) - 1) / 1) : ℤ) * 1 - 5)) := by
  have hceil : Nat.ceil (((5 : ℚ) - 1) / 1) = 4 := natCeil_sub_one_div_eq (by decide) (by decide)
  rw [hceil]
  decide

end ErrataCounterexamples

end Papers.arxiv_2410_08662
