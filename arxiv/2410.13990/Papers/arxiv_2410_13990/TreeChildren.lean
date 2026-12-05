module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva G. Goedhart, Yusuf Gurtas, Pamela E.
   Harris, "A tree approach to the happy function", arXiv:2410.13990v1,
   https://arxiv.org/abs/2410.13990v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2410_13990.HappyTree

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset

/-!
# Children Counts in Finite Pruned Happy Trees

This module enumerates the children of vertices in the finite $k$-digit pruned happy trees
$\mathcal{T}_{e,b}^k$ and establishes the exact $k$-digit preimage formula for $S_{e,b}$:

1. **$k$-digit preimages and vertex child counts (`kDigitPreimageCard`,
   `finiteHappyChildrenCard`)**: for $b > 1$ and $k > 0$, `finiteHappyChildrenCard` counts the
   children of a vertex $m$ in $\mathcal{T}_{e,b}^k$, agreeing with `kDigitPreimageCard` on every
   non-root vertex $m > 1$ (`finiteHappyChildrenCard_eq_kDigitPreimageCard_of_one_lt`), whereas at
   $m = 1$ there are $k$ base-$b$ powers $1, b, \dots, b^{k-1} \in [1, b^k)$ mapping to $1$
   (`kDigitPreimageCard_one`) and hence $k - 1$ children of the root
   (`finiteHappyChildrenCard_root`).
2. **Binary trees $\mathcal{T}_{e,2}^k$ (`card_finiteHappyVertex_two_five`,
   `dist_finiteHappyRoot_two_five_le_three`, `exists_dist_finiteHappyRoot_two_five_eq_three`,
   `finiteHappyChildrenCard_two_eq_pred_of_eq_one`, `finiteHappyChildrenCard_two_eq_choose`,
   `finiteHappyChildrenCard_two_eq_zero_of_lt`, `finiteHappyChildrenCard_two_eq`,
   `finiteHappyChildrenCard_two_pos_iff`)**: verification that $\mathcal{T}_{e,2}^5$ has $31$
   vertices and maximum level $3$, together with the complete three-branch child-count formula on
   $\mathcal{T}_{e,2}^k$.
3. **Ternary trees $\mathcal{T}_{e,3}^k$ (`threeFiniteHappyVertex`,
   `finiteHappyChildrenCard_three_vertex`, `finiteHappyChildrenCard_two_three_of_one_lt`,
   `finiteHappyChildrenCard_two_three_of_three_lt`, `finiteHappyChildrenCard_three_of_one_lt`,
   `finiteHappyChildrenCard_three_of_three_lt`, `nineFiniteHappyVertex334`,
   `sixtyThreeFiniteHappyVertex334`, `isChild_nine_sixtyThree_3_3_4`,
   `finiteHappyChildrenCard_nine_3_3_4`)**: vertex $3$ has $\binom{k}{3}$ children for $e > 1$ and
   $k \ge 2$, non-root vertices in $\mathcal{T}_{2,3}^k$ and $\mathcal{T}_{e,3}^k$ have
   $\sum_{j=0}^{\lfloor m / 2^e \rfloor} \binom{k}{j} \binom{k - j}{m - j \cdot 2^e}$ children, and
   in $\mathcal{T}_{3,3}^4$ vertex $63 = 2 \cdot 3^3 + 1 \cdot 3^2$ is a child of $9$, which has
   $12$ children.
4. **General base-$b$ child-count formula and root adjustment (`upperPowerSum`, `upperDigitSum`,
   `maxDigitBound`, `happyChildrenTerm`, `digitMultiplicityFinset`, `digitSumWays`,
   `happyChildrenFormula`, `happyChildrenFormula_eq_sum_happyChildrenTerm`,
   `kDigitPreimageCard_eq_happyChildrenFormula`,
   `finiteHappyChildrenCard_eq_happyChildrenFormula_of_one_lt`, `finiteHappyChildrenCard_eq_if`,
   `finiteHappyChildrenCard_eq_happyChildrenFormula_sub`, `happyChildrenFormula_one`,
   `finiteHappyChildrenCard_root_ne_happyChildrenFormula`,
   `finiteHappyChildrenCard_root_two_three_four_and_formula`)**: equivalence of the top-down
   recursive sum `happyChildrenFormula` with the sum of `happyChildrenTerm` over bounded
   digit-multiplicity functions, exact preimage count for all $m > 0$, exact child count for all
   non-root vertices $m > 1$, unified all-vertex formulas, specializations to bases $2$, $3$, and
   $4$, and the root-vertex $m = 1$ witness.

## Main declarations

* `kDigitPreimageCard`, `finiteHappyChildrenCard`, `finiteHappyChildrenCard_eq_card_filter`,
  `finiteHappyChildrenCard_eq_kDigitPreimageCard_of_one_lt`, `kDigitPreimageCard_one`,
  `finiteHappyChildrenCard_root`.
* `card_finiteHappyVertex_two_five`, `dist_finiteHappyRoot_two_five_le_three`,
  `exists_dist_finiteHappyRoot_two_five_eq_three`, `finiteHappyChildrenCard_two_eq_pred_of_eq_one`,
  `finiteHappyChildrenCard_two_eq_choose`, `finiteHappyChildrenCard_two_eq_zero_of_lt`,
  `finiteHappyChildrenCard_two_eq`, `finiteHappyChildrenCard_two_pos_iff`.
* `threeFiniteHappyVertex`, `finiteHappyChildrenCard_three_vertex`,
  `finiteHappyChildrenCard_two_three_of_one_lt`, `finiteHappyChildrenCard_two_three_of_three_lt`,
  `finiteHappyChildrenCard_three_of_one_lt`, `finiteHappyChildrenCard_three_of_three_lt`,
  `nineFiniteHappyVertex334`, `sixtyThreeFiniteHappyVertex334`, `sixtyThree_ternary_and_happyFn`,
  `happyFn_three_three_63`, `isChild_nine_sixtyThree_3_3_4`, `finiteHappyChildrenCard_nine_3_3_4`.
* `upperPowerSum`, `upperDigitSum`, `maxDigitBound`, `happyChildrenTerm`,
  `digitMultiplicityFinset`, `upperPowerSum_le_of_mem_digitMultiplicityFinset`, `digitSumWays`,
  `happyChildrenFormula`, `happyChildrenFormula_eq_sum_happyChildrenTerm`,
  `happyChildrenFormula_two`, `happyChildrenFormula_three`,
  `kDigitPreimageCard_eq_happyChildrenFormula`,
  `finiteHappyChildrenCard_eq_happyChildrenFormula_of_one_lt`, `finiteHappyChildrenCard_eq_if`,
  `finiteHappyChildrenCard_eq_happyChildrenFormula_sub`, `happyChildrenFormula_one`,
  `finiteHappyChildrenCard_root_ne_happyChildrenFormula`,
  `finiteHappyChildrenCard_root_two_three_four_and_formula`,
  `happyChildrenFormula_two_four_four_ten`.

## Source correspondence

* `arxiv_version.tex`, Section 1 (lines 107–116): `kDigitPreimageCard`, `finiteHappyChildrenCard`,
  `finiteHappyChildrenCard_two_three_of_one_lt`, and `happyChildrenFormula_three`.
* `arxiv_version.tex`, Section 3.1.1, Proposition 3.1.1 (lines 291–316):
  `card_finiteHappyVertex_two_five`, `dist_finiteHappyRoot_two_five_le_three`,
  `exists_dist_finiteHappyRoot_two_five_eq_three`, `finiteHappyChildrenCard_two_eq_pred_of_eq_one`,
  `finiteHappyChildrenCard_two_eq_choose`, `finiteHappyChildrenCard_two_eq_zero_of_lt`,
  `finiteHappyChildrenCard_two_eq`, and `finiteHappyChildrenCard_two_pos_iff`.
* `arxiv_version.tex`, Section 3.1.2, Lemma 3.2, Propositions 3.2.1–3.2.2, Example 3.3
  (lines 326–398): `threeFiniteHappyVertex`, `finiteHappyChildrenCard_three_vertex`,
  `finiteHappyChildrenCard_two_three_of_one_lt`, `finiteHappyChildrenCard_two_three_of_three_lt`,
  `finiteHappyChildrenCard_three_of_one_lt`, `finiteHappyChildrenCard_three_of_three_lt`,
  `nineFiniteHappyVertex334`, `sixtyThreeFiniteHappyVertex334`, `sixtyThree_ternary_and_happyFn`,
  `happyFn_three_three_63`, `isChild_nine_sixtyThree_3_3_4`, and
  `finiteHappyChildrenCard_nine_3_3_4`.
* `arxiv_version.tex`, Section 3.1.3, Theorem 3.4 (lines 401–423): `upperPowerSum`,
  `upperDigitSum`, `maxDigitBound`, `happyChildrenTerm`, `digitMultiplicityFinset`, `digitSumWays`,
  `happyChildrenFormula`, `happyChildrenFormula_eq_sum_happyChildrenTerm`,
  `kDigitPreimageCard_eq_happyChildrenFormula`,
  `finiteHappyChildrenCard_eq_happyChildrenFormula_of_one_lt`, `finiteHappyChildrenCard_eq_if`, and
  `finiteHappyChildrenCard_eq_happyChildrenFormula_sub`.
-/

@[expose] public section

namespace Papers.arxiv_2410_13990

open SimpleGraph

/-! ### Preimage and child cardinality in $\mathcal{T}_{e,b}^k$ -/

/-- The number of positive integers $x \in [1, b^k)$ (at most $k$ base-$b$ digits) satisfying
$S_{e,b}(x) = m$. -/
def kDigitPreimageCard (e b k m : ℕ) : ℕ :=
  ((Finset.Ico 1 (b ^ k)).filter (fun x ↦ happyFn e b x = m)).card

/-- Definitional expansion of `kDigitPreimageCard`. -/
theorem kDigitPreimageCard_def (e b k m : ℕ) :
    kDigitPreimageCard e b k m =
      ((Finset.Ico 1 (b ^ k)).filter (fun x ↦ happyFn e b x = m)).card :=
  rfl

/-- The number of children of vertex $m$ in the finite $k$-digit pruned happy tree
$\mathcal{T}_{e,b}^k$ ($b > 1$, $k > 0$). -/
noncomputable def finiteHappyChildrenCard (e : ℕ) {b k : ℕ} (hb : 1 < b) (hk : 0 < k)
    (m : FiniteHappyVertex e b k) : ℕ :=
  ((isTree_finiteHappyTree e hb hk).childrenFinset (finiteHappyRoot e hb hk) m).card

/-- Definitional expansion of `finiteHappyChildrenCard`. -/
theorem finiteHappyChildrenCard_def (e : ℕ) {b k : ℕ} (hb : 1 < b) (hk : 0 < k)
    (m : FiniteHappyVertex e b k) :
    finiteHappyChildrenCard e hb hk m =
      ((isTree_finiteHappyTree e hb hk).childrenFinset (finiteHappyRoot e hb hk) m).card :=
  rfl

/-- The child count of $m$ in $\mathcal{T}_{e,b}^k$ equals the cardinality of
$\{x \in [2, b^k) \mid S_{e,b}(x) = m\}$. -/
@[simp, grind =]
theorem finiteHappyChildrenCard_eq_card_filter (e : ℕ) {b k : ℕ} (hb : 1 < b) (hk : 0 < k)
    (m : FiniteHappyVertex e b k) :
    finiteHappyChildrenCard e hb hk m =
      ((Finset.Ico 2 (b ^ k)).filter (fun x ↦ happyFn e b x = m.1)).card := by
  rw [finiteHappyChildrenCard_def, card_childrenFinset_finiteHappyTree]

/-- For every non-root vertex $m > 1$ in $\mathcal{T}_{e,b}^k$ ($b > 1$, $k > 0$), `1` is not in the
preimage of $m$ under $S_{e,b}$, so `finiteHappyChildrenCard` equals `kDigitPreimageCard`. -/
theorem finiteHappyChildrenCard_eq_kDigitPreimageCard_of_one_lt {e b k : ℕ} (hb : 1 < b)
    (hk : 0 < k) {m : FiniteHappyVertex e b k} (hm : 1 < m.1) :
    finiteHappyChildrenCard e hb hk m = kDigitPreimageCard e b k m.1 := by
  rw [finiteHappyChildrenCard_eq_card_filter, kDigitPreimageCard_def]
  congr 1
  have hpow : 2 ≤ b ^ k := Nat.one_lt_pow hk.ne' hb
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hx2, hxk⟩, hfn⟩
    exact ⟨⟨by omega, hxk⟩, hfn⟩
  · rintro ⟨⟨hx1, hxk⟩, hfn⟩
    have hx_ne : x ≠ 1 := by
      rintro rfl
      rw [happyFn_one e hb] at hfn
      exact hm.ne hfn
    exact ⟨⟨by omega, hxk⟩, hfn⟩

private lemma exists_eq_pow_of_happyFn_eq_one {e b : ℕ} (he : 0 < e) (hb : 1 < b) :
    ∀ {x : ℕ}, 0 < x → happyFn e b x = 1 → ∃ r : ℕ, x = b ^ r := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro hx hfn
    have hdecomp : x % b + b * (x / b) = x := Nat.mod_add_div x b
    have hmod_lt : x % b < b := Nat.mod_lt x (by omega)
    have hsplit : (x % b) ^ e + happyFn e b (x / b) = 1 := by
      rw [← happyFn_add_mul he hb hmod_lt, hdecomp, hfn]
    rcases eq_or_ne (x / b) 0 with hdiv | hdiv
    · rw [hdiv, happyFn_zero, add_zero] at hsplit
      rw [hdiv, mul_zero, add_zero] at hdecomp
      rw [hdecomp] at hsplit
      have hx1 : x = 1 := by
        by_contra hne
        have hgt : 1 < x ^ e := Nat.one_lt_pow he.ne' (by omega)
        omega
      exact ⟨0, by simp [hx1]⟩
    · have hdiv_pos : 0 < x / b := Nat.pos_of_ne_zero hdiv
      have hfn_pos : 0 < happyFn e b (x / b) := happyFn_pos e hb hdiv_pos
      have hfn_div : happyFn e b (x / b) = 1 := by omega
      have hpow_zero : (x % b) ^ e = 0 := by omega
      have hmod0 : x % b = 0 := (pow_eq_zero_iff he.ne').mp hpow_zero
      obtain ⟨r, hr⟩ := ih (x / b) (Nat.div_lt_self hx hb) hdiv_pos hfn_div
      refine ⟨r + 1, ?_⟩
      rw [← hdecomp, hmod0, zero_add, hr, pow_succ']

/-- For $e > 0$ and $b > 1$, the positive integers below $b^k$ satisfying $S_{e,b}(x) = 1$ are
precisely the $k$ pure base powers $b^0, b^1, \dots, b^{k-1}$, so
`kDigitPreimageCard e b k 1 = k`. -/
theorem kDigitPreimageCard_one {e b : ℕ} (he : 0 < e) (hb : 1 < b) (k : ℕ) :
    kDigitPreimageCard e b k 1 = k := by
  rw [kDigitPreimageCard_def]
  have heq : (Finset.Ico 1 (b ^ k)).filter (fun x ↦ happyFn e b x = 1) =
      (Finset.range k).map ⟨fun r ↦ b ^ r, Nat.pow_right_injective hb⟩ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_map, Finset.mem_range,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨hx1, hxk⟩, hfn⟩
      obtain ⟨r, rfl⟩ := exists_eq_pow_of_happyFn_eq_one he hb hx1 hfn
      exact ⟨r, (Nat.pow_lt_pow_iff_right hb).mp hxk, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨⟨Nat.one_le_pow r b (by omega), (Nat.pow_lt_pow_iff_right hb).mpr hr⟩,
        happyFn_pow_base he hb r⟩
  rw [heq, Finset.card_map, Finset.card_range]

/-- For $e > 0$, $b > 1$, and $k > 0$, the root $1$ of $\mathcal{T}_{e,b}^k$ has exactly $k - 1$
children ($b, b^2, \dots, b^{k-1}$). -/
theorem finiteHappyChildrenCard_root {e b k : ℕ} (he : 0 < e) (hb : 1 < b) (hk : 0 < k) :
    finiteHappyChildrenCard e hb hk (finiteHappyRoot e hb hk) = k - 1 := by
  have hpow : 2 ≤ b ^ k := Nat.one_lt_pow hk.ne' hb
  have hins : (Finset.Ico 1 (b ^ k)).filter (fun x ↦ happyFn e b x = 1) =
      insert 1 ((Finset.Ico 2 (b ^ k)).filter (fun x ↦ happyFn e b x = 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hx1, hxk⟩, hfn⟩
      rcases eq_or_ne x 1 with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨by omega, hxk⟩, hfn⟩
    · rintro (rfl | ⟨⟨hx2, hxk⟩, hfn⟩)
      · exact ⟨⟨le_rfl, hpow⟩, happyFn_one e hb⟩
      · exact ⟨⟨by omega, hxk⟩, hfn⟩
  have hcard := kDigitPreimageCard_one he hb k
  rw [kDigitPreimageCard_def, hins, Finset.card_insert_of_notMem (by simp)] at hcard
  rw [finiteHappyChildrenCard_eq_card_filter, val_finiteHappyRoot]
  omega

/-! ### Binary finite happy trees $\mathcal{T}_{e,2}^k$ -/

/-- For every $e > 0$, the binary $5$-digit pruned happy tree $\mathcal{T}_{e,2}^5$ has $31$
vertices. -/
theorem card_finiteHappyVertex_two_five {e : ℕ} (he : 0 < e) :
    Fintype.card (FiniteHappyVertex e 2 5) = 31 := by
  rw [card_finiteHappyVertex_two he 5]
  rfl

private lemma popcount_iterate_two_eq_one_of_le_five {m : ℕ} (hm0 : 0 < m) (hm5 : m ≤ 5) :
    m.popcount.popcount = 1 := by
  interval_cases m
  · simp
  · rw [show (2 : ℕ) = 2 ^ 1 from rfl, Nat.popcount_two_pow, Nat.popcount_one]
  · rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, Nat.popcount_two_mul_add_one, Nat.popcount_one,
      show 1 + 1 = 2 ^ 1 from rfl, Nat.popcount_two_pow]
  · rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.popcount_two_pow, Nat.popcount_one]
  · rw [show (5 : ℕ) = 2 * 2 + 1 from rfl, Nat.popcount_two_mul_add_one,
      show (2 : ℕ) = 2 ^ 1 from rfl, Nat.popcount_two_pow,
      show 1 + 1 = 2 ^ 1 from rfl, Nat.popcount_two_pow]

/-- Every vertex of $\mathcal{T}_{e,2}^5$ ($e > 0$) lies at distance at most $3$ from the root $1$
(at most three levels above the root). -/
theorem dist_finiteHappyRoot_two_five_le_three {e : ℕ} (he : 0 < e)
    (v : FiniteHappyVertex e 2 5) :
    (finiteHappyTree e 2 5).dist (finiteHappyRoot e one_lt_two (by decide)) v ≤ 3 := by
  rw [dist_finiteHappyRoot_eq_happyHeight]
  refine happyHeight_le_of_iterate_eq_one ?_
  have hv0 : 0 < v.1 := v.2.pos
  have hv32 : v.1 < 2 ^ 5 := v.2.lt_pow
  have hle5 : v.1.popcount ≤ 5 := by
    have hbd := happyFn_le_mul_pred_pow_of_lt_pow (e := e) one_lt_two hv32
    rw [happyFn_two_eq_popcount he] at hbd
    simpa using hbd
  have hpos_pop : 0 < v.1.popcount := Nat.popcount_pos_iff.mpr hv0
  change happyFn e 2 (happyFn e 2 (happyFn e 2 v.1)) = 1
  rw [happyFn_two_eq_popcount he v.1, happyFn_two_eq_popcount he v.1.popcount,
    happyFn_two_eq_popcount he v.1.popcount.popcount,
    popcount_iterate_two_eq_one_of_le_five hpos_pop hle5]

/-- Level $3$ of $\mathcal{T}_{e,2}^5$ ($e > 0$) is attained (for instance at $31 = (11111)_2$). -/
theorem exists_dist_finiteHappyRoot_two_five_eq_three {e : ℕ} (he : 0 < e) :
    ∃ v : FiniteHappyVertex e 2 5,
      (finiteHappyTree e 2 5).dist (finiteHappyRoot e one_lt_two (by decide)) v = 3 := by
  have hv31 : IsFiniteHappyVertex e 2 5 31 :=
    (isFiniteHappyVertex_two_iff he).mpr ⟨by decide, by decide⟩
  refine ⟨⟨31, hv31⟩, ?_⟩
  rw [dist_finiteHappyRoot_eq_happyHeight]
  have hpop31 : (31 : ℕ).popcount = 5 := by
    simpa using Nat.popcount_two_pow_sub_one 5
  have hpop5 : (5 : ℕ).popcount = 2 := by
    rw [show (5 : ℕ) = 2 * 2 + 1 from rfl, Nat.popcount_two_mul_add_one,
      show (2 : ℕ) = 2 ^ 1 from rfl, Nat.popcount_two_pow]
    rfl
  have hpop2 : (2 : ℕ).popcount = 1 := by
    simpa using Nat.popcount_two_pow 1
  refine (happyHeight_eq_iff hv31.isHappyNumber).mpr ⟨?_, fun j hj ↦ ?_⟩
  · change happyFn e 2 (happyFn e 2 (happyFn e 2 31)) = 1
    rw [happyFn_two_eq_popcount he 31, hpop31, happyFn_two_eq_popcount he 5, hpop5,
      happyFn_two_eq_popcount he 2, hpop2]
  · interval_cases j
    · simp
    · change happyFn e 2 31 ≠ 1
      rw [happyFn_two_eq_popcount he 31, hpop31]
      decide
    · change happyFn e 2 (happyFn e 2 31) ≠ 1
      rw [happyFn_two_eq_popcount he 31, hpop31, happyFn_two_eq_popcount he 5, hpop5]
      decide

/-- If $m = 1$ in $\mathcal{T}_{e,2}^k$ ($e > 0$, $k > 0$), then $m$ has $k - 1$ children. -/
theorem finiteHappyChildrenCard_two_eq_pred_of_eq_one {e k : ℕ} (he : 0 < e) (hk : 0 < k)
    {m : FiniteHappyVertex e 2 k} (hm : m.1 = 1) :
    finiteHappyChildrenCard e one_lt_two hk m = k - 1 := by
  obtain rfl : m = finiteHappyRoot e one_lt_two hk := Subtype.ext hm
  exact finiteHappyChildrenCard_root he one_lt_two hk

/-- For every non-root vertex $m > 1$ in $\mathcal{T}_{e,2}^k$ ($e > 0$, $k > 0$), $m$ has
$\binom{k}{m}$ children. -/
theorem finiteHappyChildrenCard_two_eq_choose {e k : ℕ} (he : 0 < e) (hk : 0 < k)
    {m : FiniteHappyVertex e 2 k} (hm : 1 < m.1) :
    finiteHappyChildrenCard e one_lt_two hk m = k.choose m.1 := by
  rw [finiteHappyChildrenCard_eq_kDigitPreimageCard_of_one_lt one_lt_two hk hm,
    kDigitPreimageCard_def]
  have hset : (Finset.Ico 1 (2 ^ k)).filter (fun x ↦ happyFn e 2 x = m.1) =
      (Finset.range (2 ^ k)).filter (fun x ↦ x.popcount = m.1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, happyFn_two_eq_popcount he]
    refine ⟨fun ⟨⟨_, hxk⟩, hpop⟩ ↦ ⟨hxk, hpop⟩, fun ⟨hxk, hpop⟩ ↦ ⟨⟨?_, hxk⟩, hpop⟩⟩
    have hx0 : 0 < x := Nat.popcount_pos_iff.mp (by omega)
    omega
  rw [hset, Nat.card_filter_popcount_eq]

/-- If $m > k$ in $\mathcal{T}_{e,2}^k$ ($k > 0$), then $m$ has $0$ children. -/
theorem finiteHappyChildrenCard_two_eq_zero_of_lt {e k : ℕ} (hk : 0 < k)
    {m : FiniteHappyVertex e 2 k} (hm : k < m.1) :
    finiteHappyChildrenCard e one_lt_two hk m = 0 := by
  rw [finiteHappyChildrenCard_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx
  have hxk : x < 2 ^ k := (Finset.mem_Ico.mp hx).2
  have hbd : happyFn e 2 x ≤ k := by
    simpa using happyFn_le_mul_pred_pow_of_lt_pow (e := e) one_lt_two hxk
  omega

/-- Complete three-branch child-count formula for any vertex $m$ of $\mathcal{T}_{e,2}^k$
($e > 0$, $k > 0$): $k - 1$ children if $m = 1$, $\binom{k}{m}$ children if $1 < m \le k$, and $0$
children if $m > k$. -/
theorem finiteHappyChildrenCard_two_eq {e k : ℕ} (he : 0 < e) (hk : 0 < k)
    (m : FiniteHappyVertex e 2 k) :
    finiteHappyChildrenCard e one_lt_two hk m =
      if m.1 = 1 then k - 1
      else if m.1 ≤ k then k.choose m.1
      else 0 := by
  have hm_pos : 0 < m.1 := m.2.pos
  split_ifs with hm1 hmk
  · exact finiteHappyChildrenCard_two_eq_pred_of_eq_one he hk hm1
  · exact finiteHappyChildrenCard_two_eq_choose he hk (by omega)
  · exact finiteHappyChildrenCard_two_eq_zero_of_lt hk (by omega)

/-- For $e > 0$ and $k > 1$, a vertex $m$ of $\mathcal{T}_{e,2}^k$ has at least one child if and
only if $m \le k$. -/
theorem finiteHappyChildrenCard_two_pos_iff {e k : ℕ} (he : 0 < e) (hk : 1 < k)
    (m : FiniteHappyVertex e 2 k) :
    0 < finiteHappyChildrenCard e one_lt_two (Nat.zero_lt_of_lt hk) m ↔ m.1 ≤ k := by
  rw [finiteHappyChildrenCard_two_eq he (Nat.zero_lt_of_lt hk) m]
  split_ifs with hm1 hmk
  · rw [hm1]
    exact ⟨fun _ ↦ hk.le, fun _ ↦ by omega⟩
  · exact ⟨fun _ ↦ hmk, fun hle ↦ Nat.choose_pos hle⟩
  · exact ⟨fun h ↦ (Nat.lt_irrefl 0 h).elim, fun hle ↦ (hmk hle).elim⟩

/-! ### Auxiliary $k$-digit word combinatorics -/

private def evalFinDigits (b : ℕ) : ∀ {k : ℕ}, (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, w => w 0 + b * evalFinDigits b (Fin.tail w)

private def digitsFin (b : ℕ) : ∀ (k : ℕ), ℕ → (Fin k → ℕ)
  | 0, _ => Fin.elim0
  | k + 1, x => Fin.cons (x % b) (digitsFin b k (x / b))

private lemma evalFinDigits_lt {b : ℕ} (hb : 1 < b) :
    ∀ {k : ℕ} {w : Fin k → ℕ}, (∀ r, w r ≤ b - 1) → evalFinDigits b w < b ^ k
  | 0, _, _ => by simp [evalFinDigits]
  | k + 1, w, hw => by
    rw [evalFinDigits, pow_succ']
    have hw0 : w 0 < b := by have := hw 0; omega
    have htl : evalFinDigits b (Fin.tail w) < b ^ k :=
      evalFinDigits_lt hb (fun r ↦ hw r.succ)
    have hle : evalFinDigits b (Fin.tail w) + 1 ≤ b ^ k := htl
    calc w 0 + b * evalFinDigits b (Fin.tail w)
        < b + b * evalFinDigits b (Fin.tail w) := Nat.add_lt_add_right hw0 _
      _ = b * (evalFinDigits b (Fin.tail w) + 1) := by ring
      _ ≤ b * b ^ k := Nat.mul_le_mul_left b hle

private lemma happyFn_evalFinDigits {e b : ℕ} (he : 0 < e) (hb : 1 < b) :
    ∀ {k : ℕ} {w : Fin k → ℕ}, (∀ r, w r ≤ b - 1) →
      happyFn e b (evalFinDigits b w) = ∑ r : Fin k, w r ^ e
  | 0, _, _ => by simp [evalFinDigits]
  | k + 1, w, hw => by
    have hw0 : w 0 < b := by have := hw 0; omega
    have htl := happyFn_evalFinDigits he hb (w := Fin.tail w) (fun r ↦ hw r.succ)
    rw [evalFinDigits, happyFn_add_mul he hb hw0, htl, Fin.sum_univ_succ]
    rfl

private lemma digitsFin_le {b : ℕ} (hb : 1 < b) :
    ∀ (k x : ℕ) (r : Fin k), digitsFin b k x r ≤ b - 1
  | 0, _, r => Fin.elim0 r
  | k + 1, x, r => by
    refine Fin.cases ?_ (fun i ↦ ?_) r
    · have hlt : x % b < b := Nat.mod_lt x (by omega)
      simp only [digitsFin, Fin.cons_zero]
      omega
    · simpa [digitsFin] using digitsFin_le hb k (x / b) i

private lemma evalFinDigits_digitsFin {b : ℕ} (hb : 1 < b) :
    ∀ (k : ℕ) {x : ℕ}, x < b ^ k → evalFinDigits b (digitsFin b k x) = x
  | 0, x, hx => by
    simp only [pow_zero] at hx
    simp [evalFinDigits, Nat.lt_one_iff.mp hx]
  | k + 1, x, hx => by
    rw [pow_succ'] at hx
    have hdiv : x / b < b ^ k := Nat.div_lt_of_lt_mul hx
    rw [digitsFin, evalFinDigits, Fin.cons_zero, Fin.tail_cons,
      evalFinDigits_digitsFin hb k hdiv, Nat.mod_add_div]

private lemma digitsFin_evalFinDigits {b : ℕ} (hb : 1 < b) :
    ∀ {k : ℕ} {w : Fin k → ℕ}, (∀ r, w r ≤ b - 1) → digitsFin b _ (evalFinDigits b w) = w
  | 0, _, _ => funext fun r ↦ Fin.elim0 r
  | k + 1, w, hw => by
    have hb0 : 0 < b := by omega
    have hw0 : w 0 < b := by have := hw 0; omega
    have htl := digitsFin_evalFinDigits hb (w := Fin.tail w) (fun r ↦ hw r.succ)
    rw [evalFinDigits, digitsFin, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw0,
      Nat.add_mul_div_left _ _ hb0, Nat.div_eq_zero_iff.mpr (Or.inr hw0), zero_add,
      htl, Fin.cons_self_tail]

private def wordWaysFinset (e d k rem : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic d).filter fun w ↦ ∑ r : Fin k, w r ^ e = rem

private lemma card_filter_range_happyFn_eq_card_wordWaysFinset {e b : ℕ} (he : 0 < e)
    (hb : 1 < b) (k m : ℕ) :
    ((Finset.range (b ^ k)).filter (fun x ↦ happyFn e b x = m)).card =
      (wordWaysFinset e (b - 1) k m).card := by
  symm
  refine Finset.card_nbij' (evalFinDigits b) (digitsFin b k) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_coe, wordWaysFinset, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_Iic, Finset.mem_range] at hw ⊢
    exact ⟨evalFinDigits_lt hb hw.1, (happyFn_evalFinDigits he hb hw.1).trans hw.2⟩
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, wordWaysFinset,
      Fintype.mem_piFinset, Finset.mem_Iic] at hx ⊢
    have hle : ∀ r, digitsFin b k x r ≤ b - 1 := digitsFin_le hb k x
    refine ⟨hle, ?_⟩
    rw [← happyFn_evalFinDigits he hb hle, evalFinDigits_digitsFin hb k hx.1, hx.2]
  · intro w hw
    simp only [Finset.mem_coe, wordWaysFinset, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_Iic] at hw
    exact digitsFin_evalFinDigits hb hw.1
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
    exact evalFinDigits_digitsFin hb k hx.1

private lemma card_wordWaysFinset_zero {e : ℕ} (he : 0 < e) (k rem : ℕ) :
    (wordWaysFinset e 0 k rem).card = if rem = 0 then 1 else 0 := by
  have hpi : (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic 0) = {fun _ ↦ 0} := by
    ext w
    simp only [Fintype.mem_piFinset, Finset.mem_Iic, Nat.le_zero, Finset.mem_singleton]
    exact ⟨fun h ↦ funext h, fun h r ↦ congrFun h r⟩
  have hsum0 : (∑ _r : Fin k, (0 : ℕ) ^ e) = 0 := by
    rw [zero_pow he.ne', Finset.sum_const_zero]
  rw [wordWaysFinset, hpi]
  split_ifs with hrem
  · subst hrem
    have hfilt : ({fun _ : Fin k ↦ 0} : Finset (Fin k → ℕ)).filter
        (fun w ↦ ∑ r : Fin k, w r ^ e = 0) = {fun _ ↦ 0} := by
      refine Finset.filter_true_of_mem fun w hw ↦ ?_
      rw [Finset.mem_singleton.mp hw]
      exact hsum0
    rw [hfilt, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw
    rw [Finset.mem_singleton.mp hw, hsum0]
    exact Ne.symm hrem

private lemma card_wordWaysFinset_fiber_eq (e d k rem j : ℕ) (S : Finset (Fin k))
    (hS : S.card = j) (hjrem : j * (d + 1) ^ e ≤ rem) :
    ((wordWaysFinset e (d + 1) k rem).filter
        (fun w ↦ (Finset.univ.filter fun r : Fin k ↦ w r = d + 1) = S)).card =
      (wordWaysFinset e d (k - j) (rem - j * (d + 1) ^ e)).card := by
  classical
  let eqv : Fin (k - j) ≃ {r : Fin k // r ∈ Sᶜ} :=
    Fintype.equivOfCardEq (by simp [hS])
  let fwd : (Fin k → ℕ) → (Fin (k - j) → ℕ) := fun w t ↦ w (eqv t).1
  let bwd : (Fin (k - j) → ℕ) → (Fin k → ℕ) :=
    fun w' r ↦ if hr : r ∈ Sᶜ then w' (eqv.symm ⟨r, hr⟩) else d + 1
  refine Finset.card_nbij' fwd bwd ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, wordWaysFinset, Fintype.mem_piFinset,
      Finset.mem_Iic] at hw ⊢
    obtain ⟨⟨hw_le, hw_sum⟩, hw_eqS⟩ := hw
    refine ⟨fun t ↦ ?_, ?_⟩
    · have hnot : (eqv t).1 ∉ Finset.univ.filter (fun r : Fin k ↦ w r = d + 1) :=
        hw_eqS.symm ▸ Finset.mem_compl.mp (eqv t).2
      rw [Finset.mem_filter] at hnot
      have hne : w (eqv t).1 ≠ d + 1 := fun hc ↦ hnot ⟨Finset.mem_univ _, hc⟩
      have hle := hw_le (eqv t).1
      dsimp [fwd]
      omega
    · have hsum_S : ∑ r ∈ S, w r ^ e = j * (d + 1) ^ e := by
        have hcongr : ∑ r ∈ S, w r ^ e = ∑ _r ∈ S, (d + 1) ^ e := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr' : r ∈ Finset.univ.filter (fun r : Fin k ↦ w r = d + 1) := hw_eqS.symm ▸ hr
          rw [(Finset.mem_filter.mp hr').2]
        rw [hcongr, Finset.sum_const, smul_eq_mul, hS]
      have hsum_compl : ∑ t : Fin (k - j), (fwd w t) ^ e = ∑ r ∈ Sᶜ, w r ^ e := by
        calc ∑ t : Fin (k - j), (w (eqv t).1) ^ e
            = ∑ x : {r : Fin k // r ∈ Sᶜ}, (w x.1) ^ e :=
              Fintype.sum_equiv eqv _ _ fun _ ↦ rfl
          _ = ∑ r ∈ Sᶜ, w r ^ e := Finset.sum_coe_sort Sᶜ (fun r ↦ w r ^ e)
      have htot : (∑ r ∈ S, w r ^ e) + (∑ r ∈ Sᶜ, w r ^ e) = rem :=
        (Finset.sum_add_sum_compl S (fun r ↦ w r ^ e)).trans hw_sum
      rw [hsum_compl]
      omega
  · intro w' hw'
    simp only [Finset.mem_coe, wordWaysFinset, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_Iic] at hw' ⊢
    obtain ⟨hw'_le, hw'_sum⟩ := hw'
    have hbwd_le : ∀ r : Fin k, bwd w' r ≤ d + 1 := fun r ↦ by
      dsimp [bwd]
      split_ifs with hr
      · exact (hw'_le _).trans (Nat.le_succ d)
      · exact le_rfl
    have hbwd_eqS : (Finset.univ.filter fun r : Fin k ↦ bwd w' r = d + 1) = S := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bwd]
      split_ifs with hr
      · have hle := hw'_le (eqv.symm ⟨r, hr⟩)
        have hnotS : r ∉ S := Finset.mem_compl.mp hr
        exact ⟨fun hc ↦ by omega, fun hS' ↦ (hnotS hS').elim⟩
      · have hrS : r ∈ S := Finset.notMem_compl.mp hr
        exact ⟨fun _ ↦ hrS, fun _ ↦ rfl⟩
    refine ⟨⟨hbwd_le, ?_⟩, hbwd_eqS⟩
    have hsum_S : ∑ r ∈ S, (bwd w' r) ^ e = j * (d + 1) ^ e := by
      have hcongr : ∑ r ∈ S, (bwd w' r) ^ e = ∑ _r ∈ S, (d + 1) ^ e := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hnotc : r ∉ Sᶜ := Finset.notMem_compl.mpr hr
        simp only [bwd, hnotc, ↓reduceDIte]
      rw [hcongr, Finset.sum_const, smul_eq_mul, hS]
    have hsum_compl : ∑ r ∈ Sᶜ, (bwd w' r) ^ e = rem - j * (d + 1) ^ e := by
      calc ∑ r ∈ Sᶜ, (bwd w' r) ^ e
          = ∑ x : {r : Fin k // r ∈ Sᶜ}, (bwd w' x.1) ^ e :=
            (Finset.sum_coe_sort Sᶜ (fun r ↦ (bwd w' r) ^ e)).symm
        _ = ∑ x : {r : Fin k // r ∈ Sᶜ}, (w' (eqv.symm x)) ^ e := by
            refine Fintype.sum_congr _ _ fun x ↦ ?_
            simp only [bwd, x.2, ↓reduceDIte]
        _ = ∑ t : Fin (k - j), w' t ^ e :=
            Fintype.sum_equiv eqv.symm _ _ fun _ ↦ rfl
        _ = rem - j * (d + 1) ^ e := hw'_sum
    rw [← Finset.sum_add_sum_compl S (fun r ↦ (bwd w' r) ^ e), hsum_S, hsum_compl]
    omega
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter] at hw
    ext r
    dsimp [bwd, fwd]
    split_ifs with hr
    · simp [eqv.apply_symm_apply]
    · have hrS : r ∈ Finset.univ.filter (fun r : Fin k ↦ w r = d + 1) :=
        hw.2.symm ▸ Finset.notMem_compl.mp hr
      exact (Finset.mem_filter.mp hrS).2.symm
  · intro w' _
    ext t
    dsimp [fwd, bwd]
    simp [(eqv t).2]

private lemma card_wordWaysFinset_succ (e d k rem : ℕ) :
    (wordWaysFinset e (d + 1) k rem).card =
      ∑ j ∈ Finset.range (rem / (d + 1) ^ e + 1),
        k.choose j * (wordWaysFinset e d (k - j) (rem - j * (d + 1) ^ e)).card := by
  have hpow_pos : 0 < (d + 1) ^ e := Nat.pow_pos (Nat.succ_pos d)
  have hbound : ∀ w ∈ wordWaysFinset e (d + 1) k rem,
      (Finset.univ.filter fun r : Fin k ↦ w r = d + 1).card ∈
        Finset.range (rem / (d + 1) ^ e + 1) := by
    intro w hw
    simp only [wordWaysFinset, Finset.mem_filter] at hw
    let S := Finset.univ.filter fun r : Fin k ↦ w r = d + 1
    have hle : S.card * (d + 1) ^ e ≤ rem := by
      have h1 : ∑ r ∈ S, w r ^ e ≤ ∑ r : Fin k, w r ^ e :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ S)
      have h2 : ∑ r ∈ S, w r ^ e = S.card * (d + 1) ^ e := by
        have hc : ∑ r ∈ S, w r ^ e = ∑ _r ∈ S, (d + 1) ^ e :=
          Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
        rw [hc, Finset.sum_const, smul_eq_mul]
      omega
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hpow_pos).mpr hle))
  rw [Finset.card_eq_sum_card_fiberwise hbound]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjrem : j * (d + 1) ^ e ≤ rem :=
    (Nat.le_div_iff_mul_le hpow_pos).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  let sj := (wordWaysFinset e (d + 1) k rem).filter
    fun w ↦ (Finset.univ.filter fun r : Fin k ↦ w r = d + 1).card = j
  have hps : ∀ w ∈ sj, (Finset.univ.filter fun r : Fin k ↦ w r = d + 1) ∈
      (Finset.univ : Finset (Fin k)).powersetCard j := by
    intro w hw
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩
  change sj.card = _
  rw [Finset.card_eq_sum_card_fiberwise hps]
  have hconst : ∀ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
      (sj.filter (fun w ↦ (Finset.univ.filter fun r : Fin k ↦ w r = d + 1) = S)).card =
        (wordWaysFinset e d (k - j) (rem - j * (d + 1) ^ e)).card := by
    intro S hS
    have hS_card : S.card = j := (Finset.mem_powersetCard.mp hS).2
    have hfilt : sj.filter (fun w ↦ (Finset.univ.filter fun r : Fin k ↦ w r = d + 1) = S) =
        (wordWaysFinset e (d + 1) k rem).filter
          (fun w ↦ (Finset.univ.filter fun r : Fin k ↦ w r = d + 1) = S) := by
      ext w
      simp only [sj, Finset.mem_filter]
      exact ⟨fun ⟨⟨hw, _⟩, heq⟩ ↦ ⟨hw, heq⟩, fun ⟨hw, heq⟩ ↦ ⟨⟨hw, heq ▸ hS_card⟩, heq⟩⟩
    rw [hfilt]
    exact card_wordWaysFinset_fiber_eq e d k rem j S hS_card hjrem
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

private lemma card_wordWaysFinset_one {e : ℕ} (he : 0 < e) (k rem : ℕ) :
    (wordWaysFinset e 1 k rem).card = k.choose rem := by
  rw [card_wordWaysFinset_succ e 0 k rem]
  simp only [Nat.zero_add, one_pow, Nat.div_one, mul_one, card_wordWaysFinset_zero he]
  have hcongr : ∀ j ∈ Finset.range (rem + 1),
      k.choose j * (if rem - j = 0 then 1 else 0) = if j = rem then k.choose j else 0 := by
    intro j hj
    have hjle : j ≤ rem := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjeq : j = rem
    · subst hjeq
      simp
    · have hsub : rem - j ≠ 0 := by omega
      simp [hjeq, hsub]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' (Finset.range (rem + 1)) rem]
  simp

private lemma kDigitPreimageCard_eq_card_wordWaysFinset {e b m : ℕ} (he : 0 < e) (hb : 1 < b)
    (hm : 0 < m) (k : ℕ) :
    kDigitPreimageCard e b k m = (wordWaysFinset e (b - 1) k m).card := by
  rw [kDigitPreimageCard_def, ← card_filter_range_happyFn_eq_card_wordWaysFinset he hb k m]
  congr 1
  have h1 : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
  refine ⟨fun ⟨⟨_, hxk⟩, hfn⟩ ↦ ⟨hxk, hfn⟩, fun ⟨hxk, hfn⟩ ↦ ⟨⟨?_, hxk⟩, hfn⟩⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [happyFn_zero] at hfn
    omega
  · omega

/-! ### Ternary finite happy trees $\mathcal{T}_{e,3}^k$ -/

/-- For every $e > 0$ and $k \ge 2$, the integer $3 = (10)_3$ is a vertex of the ternary pruned
happy tree $\mathcal{T}_{e,3}^k$. -/
theorem isFiniteHappyVertex_three {e k : ℕ} (he : 0 < e) (hk : 2 ≤ k) :
    IsFiniteHappyVertex e 3 k 3 := by
  have hb : 1 < 3 := by decide
  have hk0 : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) hk
  have h3lt : 3 < 3 ^ k :=
    lt_of_lt_of_le (by decide : 3 < 3 ^ 2) (Nat.pow_le_pow_right (by omega) hk)
  refine isFiniteHappyVertex_of_happyFn hb (by decide) h3lt ?_
  have hfn : happyFn e 3 3 = 1 := by simpa using happyFn_pow_base he hb 1
  rw [hfn]
  exact isFiniteHappyVertex_one hb hk0

/-- The vertex $3$ of the finite ternary happy tree $\mathcal{T}_{e,3}^k$ ($e > 0$, $k \ge 2$). -/
def threeFiniteHappyVertex {e k : ℕ} (he : 0 < e) (hk : 2 ≤ k) : FiniteHappyVertex e 3 k :=
  ⟨3, isFiniteHappyVertex_three he hk⟩

/-- Definitional expansion of `threeFiniteHappyVertex`. -/
theorem threeFiniteHappyVertex_def {e k : ℕ} (he : 0 < e) (hk : 2 ≤ k) :
    threeFiniteHappyVertex he hk = ⟨3, isFiniteHappyVertex_three he hk⟩ :=
  rfl

@[simp, grind =]
theorem val_threeFiniteHappyVertex {e k : ℕ} (he : 0 < e) (hk : 2 ≤ k) :
    (threeFiniteHappyVertex he hk).1 = 3 :=
  rfl

/-- For every $e > 0$, $k > 0$, and non-root vertex $m > 1$ in $\mathcal{T}_{e,3}^k$, the number of
children of $m$ is
$\sum_{j=0}^{\lfloor m / 2^e \rfloor} \binom{k}{j} \binom{k - j}{m - j \cdot 2^e}$. -/
theorem finiteHappyChildrenCard_three_of_one_lt {e k : ℕ} (he : 0 < e) (hk : 0 < k)
    {m : FiniteHappyVertex e 3 k} (hm : 1 < m.1) :
    finiteHappyChildrenCard e (by decide) hk m =
      ∑ j ∈ Finset.range (m.1 / 2 ^ e + 1), k.choose j * (k - j).choose (m.1 - j * 2 ^ e) := by
  rw [finiteHappyChildrenCard_eq_kDigitPreimageCard_of_one_lt (by decide) hk hm,
    kDigitPreimageCard_eq_card_wordWaysFinset he (by decide) (lt_trans Nat.zero_lt_one hm) k]
  change (wordWaysFinset e (1 + 1) k m.1).card = _
  rw [card_wordWaysFinset_succ e 1 k m.1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [card_wordWaysFinset_one he]

/-- For every $e > 1$ and $k \ge 2$, the vertex $3$ in $\mathcal{T}_{e,3}^k$ has $\binom{k}{3}$
children. -/
theorem finiteHappyChildrenCard_three_vertex {e k : ℕ} (he : 1 < e) (hk : 2 ≤ k) :
    finiteHappyChildrenCard e (by decide) (lt_of_lt_of_le (by decide : 0 < 2) hk)
        (threeFiniteHappyVertex (Nat.zero_lt_of_lt he) hk) =
      k.choose 3 := by
  rw [finiteHappyChildrenCard_three_of_one_lt (Nat.zero_lt_of_lt he)
    (lt_of_lt_of_le (by decide : 0 < 2) hk) (by simp)]
  simp only [val_threeFiniteHappyVertex]
  have hdiv : 3 / 2 ^ e = 0 :=
    Nat.div_eq_zero_iff.mpr (Or.inr (lt_of_lt_of_le (by decide : 3 < 2 ^ 2)
      (Nat.pow_le_pow_right (by decide) he)))
  rw [hdiv]
  simp

/-- For $k > 0$ and any non-root vertex $m > 1$ in $\mathcal{T}_{2,3}^k$, the number of children of
$m$ is $\sum_{j=0}^{\lfloor m / 4 \rfloor} \binom{k}{j} \binom{k - j}{m - 4 j}$. -/
theorem finiteHappyChildrenCard_two_three_of_one_lt {k : ℕ} (hk : 0 < k)
    {m : FiniteHappyVertex 2 3 k} (hm : 1 < m.1) :
    finiteHappyChildrenCard 2 (by decide) hk m =
      ∑ j ∈ Finset.range (m.1 / 4 + 1), k.choose j * (k - j).choose (m.1 - 4 * j) := by
  rw [finiteHappyChildrenCard_three_of_one_lt (by decide : 0 < 2) hk hm]
  simp only [show (2 : ℕ) ^ 2 = 4 from rfl, mul_comm _ 4]

/-- For $k > 0$ and any vertex $m > 3$ in $\mathcal{T}_{2,3}^k$, the number of children of $m$ is
$\sum_{j=0}^{\lfloor m / 4 \rfloor} \binom{k}{j} \binom{k - j}{m - 4 j}$. -/
theorem finiteHappyChildrenCard_two_three_of_three_lt {k : ℕ} (hk : 0 < k)
    {m : FiniteHappyVertex 2 3 k} (hm : 3 < m.1) :
    finiteHappyChildrenCard 2 (by decide) hk m =
      ∑ j ∈ Finset.range (m.1 / 4 + 1), k.choose j * (k - j).choose (m.1 - 4 * j) :=
  finiteHappyChildrenCard_two_three_of_one_lt hk (lt_trans (by decide : 1 < 3) hm)

/-- For $e > 1$, $k > 0$, and any vertex $m > 3$ in $\mathcal{T}_{e,3}^k$, the number of children of
$m$ is $\sum_{j=0}^{\lfloor m / 2^e \rfloor} \binom{k}{j} \binom{k - j}{m - j \cdot 2^e}$. -/
theorem finiteHappyChildrenCard_three_of_three_lt {e k : ℕ} (he : 1 < e) (hk : 0 < k)
    {m : FiniteHappyVertex e 3 k} (hm : 3 < m.1) :
    finiteHappyChildrenCard e (by decide) hk m =
      ∑ j ∈ Finset.range (m.1 / 2 ^ e + 1), k.choose j * (k - j).choose (m.1 - j * 2 ^ e) :=
  finiteHappyChildrenCard_three_of_one_lt (Nat.zero_lt_of_lt he) hk
    (lt_trans (by decide : 1 < 3) hm)

/-- The integer $9 = (100)_3$ belongs to the finite ternary cubic happy tree
$\mathcal{T}_{3,3}^4$. -/
theorem isFiniteHappyVertex_3_3_4_nine : IsFiniteHappyVertex 3 3 4 9 := by
  refine isFiniteHappyVertex_of_happyFn (by decide) (by decide) (by decide) ?_
  have hfn : happyFn 3 3 9 = 1 := by
    simpa using happyFn_pow_base (e := 3) (b := 3) (by decide) (by decide) 2
  rw [hfn]
  exact isFiniteHappyVertex_one (by decide) (by decide)

/-- The vertex $9$ of $\mathcal{T}_{3,3}^4$. -/
def nineFiniteHappyVertex334 : FiniteHappyVertex 3 3 4 :=
  ⟨9, isFiniteHappyVertex_3_3_4_nine⟩

/-- Definitional expansion of `nineFiniteHappyVertex334`. -/
theorem nineFiniteHappyVertex334_def :
    nineFiniteHappyVertex334 = ⟨9, isFiniteHappyVertex_3_3_4_nine⟩ :=
  rfl

@[simp, grind =]
theorem val_nineFiniteHappyVertex334 : nineFiniteHappyVertex334.1 = 9 :=
  rfl

/-- In base $3$ with exponent $3$, $S_{3,3}(63) = 9$. -/
theorem happyFn_three_three_63 : happyFn 3 3 63 = 9 := by
  decide

/-- Ternary decomposition $63 = 2 \cdot 3^3 + 1 \cdot 3^2$ and cubic digit-power evaluation
$S_{3,3}(63) = 2^3 + 1^3 = 9$. -/
theorem sixtyThree_ternary_and_happyFn :
    63 = 2 * 3 ^ 3 + 1 * 3 ^ 2 ∧ happyFn 3 3 63 = 9 :=
  ⟨by decide, happyFn_three_three_63⟩

/-- The integer $63 = (2100)_3$ belongs to the finite ternary cubic happy tree
$\mathcal{T}_{3,3}^4$. -/
theorem isFiniteHappyVertex_3_3_4_sixtyThree : IsFiniteHappyVertex 3 3 4 63 := by
  refine isFiniteHappyVertex_of_happyFn (by decide) (by decide) (by decide) ?_
  rw [happyFn_three_three_63]
  exact isFiniteHappyVertex_3_3_4_nine

/-- The vertex $63$ of $\mathcal{T}_{3,3}^4$. -/
def sixtyThreeFiniteHappyVertex334 : FiniteHappyVertex 3 3 4 :=
  ⟨63, isFiniteHappyVertex_3_3_4_sixtyThree⟩

/-- Definitional expansion of `sixtyThreeFiniteHappyVertex334`. -/
theorem sixtyThreeFiniteHappyVertex334_def :
    sixtyThreeFiniteHappyVertex334 = ⟨63, isFiniteHappyVertex_3_3_4_sixtyThree⟩ :=
  rfl

@[simp, grind =]
theorem val_sixtyThreeFiniteHappyVertex334 : sixtyThreeFiniteHappyVertex334.1 = 63 :=
  rfl

/-- In $\mathcal{T}_{3,3}^4$, vertex $63$ is a child of vertex $9$. -/
theorem isChild_nine_sixtyThree_3_3_4 :
    (isTree_finiteHappyTree 3 (by decide) (by decide)).IsChild
      (finiteHappyRoot 3 (by decide) (by decide))
      nineFiniteHappyVertex334 sixtyThreeFiniteHappyVertex334 := by
  rw [isChild_finiteHappyTree_iff]
  exact ⟨by decide, happyFn_three_three_63⟩

/-- In $\mathcal{T}_{3,3}^4$, vertex $9$ has $12$ children. -/
theorem finiteHappyChildrenCard_nine_3_3_4 :
    finiteHappyChildrenCard 3 (by decide) (by decide) nineFiniteHappyVertex334 = 12 := by
  rw [finiteHappyChildrenCard_three_of_three_lt (by decide : 1 < 3) (by decide : 0 < 4)
    (by decide : 3 < nineFiniteHappyVertex334.1)]
  decide

/-! ### General base-$b$ child-count formula and root discrepancy -/

/-- Partial $e$-power contribution $s_i = \sum_{x=i+1}^{b-1} j_x \cdot x^e$ of base-$b$ digits
strictly above $i$ for a digit-multiplicity map `j : ℕ → ℕ`. -/
def upperPowerSum (e b : ℕ) (j : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ x ∈ Finset.Icc (i + 1) (b - 1), j x * x ^ e

/-- Definitional expansion of `upperPowerSum`. -/
theorem upperPowerSum_def (e b : ℕ) (j : ℕ → ℕ) (i : ℕ) :
    upperPowerSum e b j i = ∑ x ∈ Finset.Icc (i + 1) (b - 1), j x * x ^ e :=
  rfl

/-- Partial digit-count sum $t_i = \sum_{x=i+1}^{b-1} j_x$ of base-$b$ digits strictly above $i$
for a digit-multiplicity map `j : ℕ → ℕ`. -/
def upperDigitSum (b : ℕ) (j : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ x ∈ Finset.Icc (i + 1) (b - 1), j x

/-- Definitional expansion of `upperDigitSum`. -/
theorem upperDigitSum_def (b : ℕ) (j : ℕ → ℕ) (i : ℕ) :
    upperDigitSum b j i = ∑ x ∈ Finset.Icc (i + 1) (b - 1), j x :=
  rfl

/-- Upper bound $u_i = \lfloor (m - s_i) / i^e \rfloor$ on the multiplicity $j_i$ of digit $i$ once
the multiplicities of digits $i + 1, \dots, b - 1$ have been chosen. -/
def maxDigitBound (e b m : ℕ) (j : ℕ → ℕ) (i : ℕ) : ℕ :=
  (m - upperPowerSum e b j i) / i ^ e

/-- Definitional expansion of `maxDigitBound`. -/
theorem maxDigitBound_def (e b m : ℕ) (j : ℕ → ℕ) (i : ℕ) :
    maxDigitBound e b m j i = (m - upperPowerSum e b j i) / i ^ e :=
  rfl

/-- The multinomial placement count
$\bigl(\prod_{i=2}^{b-1} \binom{k - t_i}{j_i}\bigr) \binom{k - t_1}{m - s_1}$ of $k$-digit base-$b$
words realizing digit-multiplicity map `j` and $e$-power digit sum $m$. -/
def happyChildrenTerm (e b k m : ℕ) (j : ℕ → ℕ) : ℕ :=
  (∏ i ∈ Finset.Icc 2 (b - 1), (k - upperDigitSum b j i).choose (j i)) *
    (k - upperDigitSum b j 1).choose (m - upperPowerSum e b j 1)

/-- Definitional expansion of `happyChildrenTerm`. -/
theorem happyChildrenTerm_def (e b k m : ℕ) (j : ℕ → ℕ) :
    happyChildrenTerm e b k m j =
      (∏ i ∈ Finset.Icc 2 (b - 1), (k - upperDigitSum b j i).choose (j i)) *
        (k - upperDigitSum b j 1).choose (m - upperPowerSum e b j 1) :=
  rfl

/-- Computable finite set of digit-multiplicity maps `j : ℕ → ℕ` supported on `{2, ..., b - 1}`
satisfying `j i ≤ maxDigitBound e b m j i` for every `2 ≤ i ≤ b - 1`. -/
def digitMultiplicityFinset (e b m : ℕ) : Finset (ℕ → ℕ) :=
  ((Fintype.piFinset fun _ : Finset.Icc 2 (b - 1) ↦ Finset.range (m + 1)).map
    ⟨fun f x ↦ if hx : x ∈ Finset.Icc 2 (b - 1) then f ⟨x, hx⟩ else 0,
      fun f₁ f₂ h ↦ funext fun ⟨x, hx⟩ ↦ by
        have hx' := congrFun h x
        simpa [hx] using hx'⟩).filter
    fun j ↦ ∀ i : Finset.Icc 2 (b - 1), j i.1 ≤ maxDigitBound e b m j i.1

/-- Definitional expansion of `digitMultiplicityFinset`. -/
theorem digitMultiplicityFinset_def (e b m : ℕ) :
    digitMultiplicityFinset e b m =
      ((Fintype.piFinset fun _ : Finset.Icc 2 (b - 1) ↦ Finset.range (m + 1)).map
        ⟨fun f x ↦ if hx : x ∈ Finset.Icc 2 (b - 1) then f ⟨x, hx⟩ else 0,
          fun f₁ f₂ h ↦ funext fun ⟨x, hx⟩ ↦ by
            have hx' := congrFun h x
            simpa [hx] using hx'⟩).filter
        fun j ↦ ∀ i : Finset.Icc 2 (b - 1), j i.1 ≤ maxDigitBound e b m j i.1 :=
  rfl

@[simp, grind =]
theorem mem_digitMultiplicityFinset {e b m : ℕ} {j : ℕ → ℕ} :
    j ∈ digitMultiplicityFinset e b m ↔
      (∀ x, x ∉ Finset.Icc 2 (b - 1) → j x = 0) ∧
        ∀ i ∈ Finset.Icc 2 (b - 1), j i ≤ maxDigitBound e b m j i := by
  rw [digitMultiplicityFinset_def, Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨⟨f, _, rfl⟩, hbd⟩
    refine ⟨fun x hx ↦ ?_, fun i hi ↦ hbd ⟨i, hi⟩⟩
    change (if hx' : x ∈ Finset.Icc 2 (b - 1) then f ⟨x, hx'⟩ else 0) = 0
    split_ifs
    rfl
  · rintro ⟨hsupp, hbd⟩
    refine ⟨⟨fun i ↦ j i.1, ?_, ?_⟩, fun i ↦ hbd i.1 i.2⟩
    · rw [Fintype.mem_piFinset]
      intro ⟨i, hi⟩
      rw [Finset.mem_range, Nat.lt_succ_iff]
      have hle_bd := hbd i hi
      rw [maxDigitBound_def] at hle_bd
      exact hle_bd.trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
    · ext x
      change (if hx' : x ∈ Finset.Icc 2 (b - 1) then j x else 0) = j x
      split_ifs with hx'
      · rfl
      · exact (hsupp x hx').symm

private lemma upperPowerSum_eq_zero_of_le (e b : ℕ) (j : ℕ → ℕ) {i : ℕ} (hi : b - 1 ≤ i) :
    upperPowerSum e b j i = 0 := by
  rw [upperPowerSum_def]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have := Finset.mem_Icc.mp hx
  omega

private lemma upperDigitSum_eq_zero_of_le (b : ℕ) (j : ℕ → ℕ) {i : ℕ} (hi : b - 1 ≤ i) :
    upperDigitSum b j i = 0 := by
  rw [upperDigitSum_def]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have := Finset.mem_Icc.mp hx
  omega

/-- Every digit-multiplicity map `j ∈ digitMultiplicityFinset e b m` satisfies
`upperPowerSum e b j i ≤ m` for all $i \ge 1$, ensuring that `m - upperPowerSum e b j i` in
`maxDigitBound` and `happyChildrenTerm` never truncates negative differences. -/
theorem upperPowerSum_le_of_mem_digitMultiplicityFinset {e b m : ℕ} {j : ℕ → ℕ}
    (hj : j ∈ digitMultiplicityFinset e b m) {i : ℕ} (hi : 1 ≤ i) :
    upperPowerSum e b j i ≤ m := by
  obtain ⟨_, hbd⟩ := mem_digitMultiplicityFinset.mp hj
  have haux : ∀ r : ℕ, 1 ≤ b - 1 - r → upperPowerSum e b j (b - 1 - r) ≤ m := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [Nat.sub_zero, upperPowerSum_eq_zero_of_le e b j le_rfl]
      exact Nat.zero_le m
    | succ r ih =>
      intro hpos
      set q := b - 1 - (r + 1)
      have hq_pos : 1 ≤ q := hpos
      have hq_succ : q + 1 = b - 1 - r := by omega
      have hq1_mem : q + 1 ∈ Finset.Icc 2 (b - 1) := by
        rw [Finset.mem_Icc]
        omega
      have hjq := hbd (q + 1) hq1_mem
      rw [maxDigitBound_def, hq_succ] at hjq
      have hmul : j (b - 1 - r) * (b - 1 - r) ^ e ≤ m - upperPowerSum e b j (b - 1 - r) :=
        (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mp hjq
      have hIcc : Finset.Icc (q + 1) (b - 1) =
          insert (b - 1 - r) (Finset.Icc (b - 1 - r + 1) (b - 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotMem : b - 1 - r ∉ Finset.Icc (b - 1 - r + 1) (b - 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [upperPowerSum_def, hIcc, Finset.sum_insert hnotMem, ← upperPowerSum_def]
      exact Nat.add_le_of_le_sub (ih (by omega)) hmul
  rcases le_or_gt (b - 1) i with hge | hlt
  · rw [upperPowerSum_eq_zero_of_le e b j hge]
    exact Nat.zero_le m
  · have h_eq : b - 1 - (b - 1 - i) = i := by omega
    have hres := haux (b - 1 - i) (by omega)
    rwa [h_eq] at hres

/-- Top-down recursive enumeration of $k$-letter words over `{0, ..., d}` whose $e$-th digit powers
sum to `rem`. -/
def digitSumWays (e : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, rem => if rem = 0 then 1 else 0
  | 1, k, rem => k.choose rem
  | i + 2, k, rem =>
    ∑ j ∈ Finset.range (rem / (i + 2) ^ e + 1),
      k.choose j * digitSumWays e (i + 1) (k - j) (rem - j * (i + 2) ^ e)

@[simp, grind =]
theorem digitSumWays_zero (e k rem : ℕ) :
    digitSumWays e 0 k rem = if rem = 0 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem digitSumWays_one (e k rem : ℕ) :
    digitSumWays e 1 k rem = k.choose rem :=
  rfl

/-- Recursive step of `digitSumWays` at maximum digit $i + 2$. -/
theorem digitSumWays_add_two (e i k rem : ℕ) :
    digitSumWays e (i + 2) k rem =
      ∑ j ∈ Finset.range (rem / (i + 2) ^ e + 1),
        k.choose j * digitSumWays e (i + 1) (k - j) (rem - j * (i + 2) ^ e) :=
  rfl

private lemma digitSumWays_eq_card_wordWaysFinset {e : ℕ} (he : 0 < e) :
    ∀ (d k rem : ℕ), digitSumWays e d k rem = (wordWaysFinset e d k rem).card
  | 0, k, rem => (card_wordWaysFinset_zero he k rem).symm
  | 1, k, rem => (card_wordWaysFinset_one he k rem).symm
  | i + 2, k, rem => by
    rw [digitSumWays_add_two, card_wordWaysFinset_succ e (i + 1) k rem]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [digitSumWays_eq_card_wordWaysFinset he (i + 1)]

/-- Computable nested binomial formula for the number of $k$-digit base-$b$ positive integers
mapping under $S_{e,b}$ to $m$ (equal to the child count of $m$ in $\mathcal{T}_{e,b}^k$ for every
non-root vertex $m > 1$). -/
def happyChildrenFormula (e b k m : ℕ) : ℕ :=
  digitSumWays e (b - 1) k m

/-- Definitional expansion of `happyChildrenFormula`. -/
theorem happyChildrenFormula_def (e b k m : ℕ) :
    happyChildrenFormula e b k m = digitSumWays e (b - 1) k m :=
  rfl

private lemma upperPowerSum_split (e d : ℕ) (j : ℕ → ℕ) {i : ℕ} (hi : i ≤ d + 1) :
    upperPowerSum e (d + 3) j i =
      j (d + 2) * (d + 2) ^ e +
        upperPowerSum e (d + 2) (fun x ↦ if x = d + 2 then 0 else j x) i := by
  have hIcc : Finset.Icc (i + 1) (d + 2) = insert (d + 2) (Finset.Icc (i + 1) (d + 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : d + 2 ∉ Finset.Icc (i + 1) (d + 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [upperPowerSum_def, upperPowerSum_def]
  change ∑ x ∈ Finset.Icc (i + 1) (d + 2), j x * x ^ e =
    j (d + 2) * (d + 2) ^ e +
      ∑ x ∈ Finset.Icc (i + 1) (d + 1), (if x = d + 2 then 0 else j x) * x ^ e
  rw [hIcc, Finset.sum_insert hnotMem]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hne : x ≠ d + 2 := by
    have := (Finset.mem_Icc.mp hx).2
    omega
  simp [hne]

private lemma upperDigitSum_split (d : ℕ) (j : ℕ → ℕ) {i : ℕ} (hi : i ≤ d + 1) :
    upperDigitSum (d + 3) j i =
      j (d + 2) + upperDigitSum (d + 2) (fun x ↦ if x = d + 2 then 0 else j x) i := by
  have hIcc : Finset.Icc (i + 1) (d + 2) = insert (d + 2) (Finset.Icc (i + 1) (d + 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : d + 2 ∉ Finset.Icc (i + 1) (d + 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [upperDigitSum_def, upperDigitSum_def]
  change ∑ x ∈ Finset.Icc (i + 1) (d + 2), j x =
    j (d + 2) + ∑ x ∈ Finset.Icc (i + 1) (d + 1), (if x = d + 2 then 0 else j x)
  rw [hIcc, Finset.sum_insert hnotMem]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hne : x ≠ d + 2 := by
    have := (Finset.mem_Icc.mp hx).2
    omega
  simp [hne]

private lemma digitSumWays_eq_sum_happyChildrenTerm (e : ℕ) :
    ∀ (d k m : ℕ),
      digitSumWays e (d + 1) k m =
        ∑ j ∈ digitMultiplicityFinset e (d + 2) m, happyChildrenTerm e (d + 2) k m j
  | 0, k, m => by
    have hset : digitMultiplicityFinset e 2 m = {fun _ ↦ 0} := by
      ext j
      simp only [mem_digitMultiplicityFinset, Finset.mem_singleton]
      have hemp : Finset.Icc 2 (2 - 1) = ∅ := by decide
      rw [hemp]
      constructor
      · intro h
        exact funext fun x ↦ h.1 x (Finset.notMem_empty x)
      · rintro rfl
        exact ⟨fun _ _ ↦ rfl, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
    rw [hset, Finset.sum_singleton, happyChildrenTerm_def,
      upperDigitSum_eq_zero_of_le 2 _ le_rfl, upperPowerSum_eq_zero_of_le e 2 _ le_rfl]
    have hemp : Finset.Icc 2 (2 - 1) = ∅ := by decide
    rw [hemp]
    simp
  | d + 1, k, m => by
    let S := (Finset.range (m / (d + 2) ^ e + 1)).sigma fun c ↦
      digitMultiplicityFinset e (d + 2) (m - c * (d + 2) ^ e)
    let splitMap : (ℕ → ℕ) → Σ _ : ℕ, ℕ → ℕ :=
      fun j ↦ ⟨j (d + 2), fun x ↦ if x = d + 2 then 0 else j x⟩
    let mergeMap : (Σ _ : ℕ, ℕ → ℕ) → (ℕ → ℕ) :=
      fun p x ↦ if x = d + 2 then p.1 else p.2 x
    have hupper_top : ∀ j : ℕ → ℕ, upperPowerSum e (d + 3) j (d + 2) = 0 :=
      fun j ↦ upperPowerSum_eq_zero_of_le e (d + 3) j le_rfl
    have hdigit_top : ∀ j : ℕ → ℕ, upperDigitSum (d + 3) j (d + 2) = 0 :=
      fun j ↦ upperDigitSum_eq_zero_of_le (d + 3) j le_rfl
    have hbij :
        ∑ j ∈ digitMultiplicityFinset e (d + 3) m, happyChildrenTerm e (d + 3) k m j =
          ∑ p ∈ S,
            k.choose p.1 *
              happyChildrenTerm e (d + 2) (k - p.1) (m - p.1 * (d + 2) ^ e) p.2 := by
      refine Finset.sum_nbij' splitMap mergeMap ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [mem_digitMultiplicityFinset] at hj
        obtain ⟨hsupp, hbd⟩ := hj
        simp only [S, Finset.mem_sigma, Finset.mem_range, mem_digitMultiplicityFinset, splitMap]
        have hM_mem : d + 2 ∈ Finset.Icc 2 (d + 3 - 1) := by
          rw [Finset.mem_Icc]
          omega
        have hjM := hbd (d + 2) hM_mem
        rw [maxDigitBound_def, hupper_top j, Nat.sub_zero] at hjM
        refine ⟨Nat.lt_succ_of_le hjM, fun x hx ↦ ?_, fun i hi ↦ ?_⟩
        · by_cases hxM : x = d + 2
          · simp [hxM]
          · have hx_not : x ∉ Finset.Icc 2 (d + 3 - 1) := by
              rw [Finset.mem_Icc] at hx ⊢
              omega
            simp [hxM, hsupp x hx_not]
        · have hi_le : i ≤ d + 1 := (Finset.mem_Icc.mp hi).2
          have hi_mem' : i ∈ Finset.Icc 2 (d + 3 - 1) := by
            rw [Finset.mem_Icc] at hi ⊢
            omega
          have hne : i ≠ d + 2 := by omega
          have hji := hbd i hi_mem'
          rw [maxDigitBound_def, upperPowerSum_split e d j hi_le, Nat.sub_add_eq] at hji
          simpa [hne, maxDigitBound_def] using hji
      · intro p hp
        simp only [S, Finset.mem_sigma, Finset.mem_range, mem_digitMultiplicityFinset] at hp
        obtain ⟨hpc, hp_supp, hp_bd⟩ := hp
        rw [mem_digitMultiplicityFinset]
        have hmerge_res : (fun x ↦ if x = d + 2 then 0 else mergeMap p x) = p.2 := by
          ext x
          by_cases hxM : x = d + 2
          · subst hxM
            have hnot : d + 2 ∉ Finset.Icc 2 (d + 2 - 1) := by
              rw [Finset.mem_Icc]
              omega
            simp [hp_supp (d + 2) hnot]
          · simp [mergeMap, hxM]
        refine ⟨fun x hx ↦ ?_, fun i hi ↦ ?_⟩
        · have hxM : x ≠ d + 2 := by
            rintro rfl
            rw [Finset.mem_Icc] at hx
            omega
          have hx_not : x ∉ Finset.Icc 2 (d + 2 - 1) := by
            rw [Finset.mem_Icc] at hx ⊢
            omega
          simp [mergeMap, hxM, hp_supp x hx_not]
        · rcases eq_or_ne i (d + 2) with rfl | hne
          · rw [maxDigitBound_def, hupper_top, Nat.sub_zero]
            simpa [mergeMap] using Nat.lt_succ_iff.mp hpc
          · have hi_le : i ≤ d + 1 := by
              have := (Finset.mem_Icc.mp hi).2
              omega
            have hi_mem : i ∈ Finset.Icc 2 (d + 2 - 1) := by
              rw [Finset.mem_Icc] at hi ⊢
              omega
            have hpi := hp_bd i hi_mem
            rw [maxDigitBound_def, upperPowerSum_split e d (mergeMap p) hi_le]
            simpa [mergeMap, hne, hmerge_res, Nat.sub_add_eq, maxDigitBound_def] using hpi
      · intro j _
        ext x
        by_cases hxM : x = d + 2 <;> simp [mergeMap, splitMap, hxM]
      · intro p hp
        simp only [S, Finset.mem_sigma, mem_digitMultiplicityFinset] at hp
        have hnot : d + 2 ∉ Finset.Icc 2 (d + 2 - 1) := by
          rw [Finset.mem_Icc]
          omega
        have hpM : p.2 (d + 2) = 0 := hp.2.1 (d + 2) hnot
        refine Sigma.ext (by simp [splitMap, mergeMap]) (heq_of_eq ?_)
        ext x
        by_cases hxM : x = d + 2
        · subst hxM
          simp [splitMap, mergeMap, hpM]
        · simp [splitMap, mergeMap, hxM]
      · intro j _
        dsimp only [splitMap]
        rw [happyChildrenTerm_def, happyChildrenTerm_def]
        have hIcc : Finset.Icc 2 (d + 3 - 1) = insert (d + 2) (Finset.Icc 2 (d + 2 - 1)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotMem : d + 2 ∉ Finset.Icc 2 (d + 2 - 1) := by
          simp only [Finset.mem_Icc]
          omega
        rw [hIcc, Finset.prod_insert hnotMem, hdigit_top j, Nat.sub_zero]
        have hprod_eq :
            ∏ i ∈ Finset.Icc 2 (d + 2 - 1), (k - upperDigitSum (d + 3) j i).choose (j i) =
              ∏ i ∈ Finset.Icc 2 (d + 2 - 1),
                (k - j (d + 2) - upperDigitSum (d + 2)
                  (fun x ↦ if x = d + 2 then 0 else j x) i).choose
                  (if i = d + 2 then 0 else j i) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hi_le : i ≤ d + 1 := (Finset.mem_Icc.mp hi).2
          have hne : i ≠ d + 2 := by omega
          rw [upperDigitSum_split d j hi_le, Nat.sub_add_eq]
          simp [hne]
        rw [hprod_eq, upperDigitSum_split d j (Nat.le_add_left 1 d),
          upperPowerSum_split e d j (Nat.le_add_left 1 d), Nat.sub_add_eq, Nat.sub_add_eq,
          mul_assoc]
    rw [digitSumWays_add_two, hbij, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    dsimp only
    rw [← Finset.mul_sum, digitSumWays_eq_sum_happyChildrenTerm e d (k - c) (m - c * (d + 2) ^ e)]

/-- For every base $b > 1$, the recursive formula `happyChildrenFormula e b k m` equals the
finite sum of `happyChildrenTerm e b k m j` over all bounded digit-multiplicity maps
`j ∈ digitMultiplicityFinset e b m`. -/
theorem happyChildrenFormula_eq_sum_happyChildrenTerm {e b : ℕ} (hb : 1 < b) (k m : ℕ) :
    happyChildrenFormula e b k m =
      ∑ j ∈ digitMultiplicityFinset e b m, happyChildrenTerm e b k m j := by
  obtain ⟨d, rfl⟩ : ∃ d, b = d + 2 := ⟨b - 2, by omega⟩
  exact digitSumWays_eq_sum_happyChildrenTerm e d k m

/-- In binary ($b = 2$), `happyChildrenFormula` simplifies directly to $\binom{k}{m}$. -/
@[simp, grind =]
theorem happyChildrenFormula_two (e k m : ℕ) :
    happyChildrenFormula e 2 k m = k.choose m :=
  rfl

/-- In ternary ($b = 3$), `happyChildrenFormula` specializes to
$\sum_{j=0}^{\lfloor m / 2^e \rfloor} \binom{k}{j} \binom{k - j}{m - j \cdot 2^e}$. -/
theorem happyChildrenFormula_three (e k m : ℕ) :
    happyChildrenFormula e 3 k m =
      ∑ j ∈ Finset.range (m / 2 ^ e + 1), k.choose j * (k - j).choose (m - j * 2 ^ e) :=
  rfl

/-- Exact $k$-digit preimage count: for every $e > 0$, $b > 1$, $m > 0$, and $k \in \mathbb{N}$,
the number of positive integers $x \in [1, b^k)$ satisfying $S_{e,b}(x) = m$ equals
`happyChildrenFormula e b k m`. -/
theorem kDigitPreimageCard_eq_happyChildrenFormula {e b m : ℕ} (he : 0 < e) (hb : 1 < b)
    (hm : 0 < m) (k : ℕ) :
    kDigitPreimageCard e b k m = happyChildrenFormula e b k m := by
  rw [kDigitPreimageCard_eq_card_wordWaysFinset he hb hm k, happyChildrenFormula_def,
    digitSumWays_eq_card_wordWaysFinset he]

/-- For every $e > 0$, $b > 1$, $k > 0$, and non-root vertex $m > 1$ in $\mathcal{T}_{e,b}^k$, the
number of children of $m$ in $\mathcal{T}_{e,b}^k$ equals `happyChildrenFormula e b k m.1`. -/
theorem finiteHappyChildrenCard_eq_happyChildrenFormula_of_one_lt {e b k : ℕ} (he : 0 < e)
    (hb : 1 < b) (hk : 0 < k) {m : FiniteHappyVertex e b k} (hm : 1 < m.1) :
    finiteHappyChildrenCard e hb hk m = happyChildrenFormula e b k m.1 := by
  rw [finiteHappyChildrenCard_eq_kDigitPreimageCard_of_one_lt hb hk hm,
    kDigitPreimageCard_eq_happyChildrenFormula he hb (lt_trans Nat.zero_lt_one hm) k]

/-- For every $e > 0$ and $b > 1$, `happyChildrenFormula e b k 1` evaluates to $k$. -/
theorem happyChildrenFormula_one {e b : ℕ} (he : 0 < e) (hb : 1 < b) (k : ℕ) :
    happyChildrenFormula e b k 1 = k :=
  (kDigitPreimageCard_eq_happyChildrenFormula he hb Nat.one_pos k).symm.trans
    (kDigitPreimageCard_one he hb k)

/-- Unified piecewise formula for the child count of every vertex $m$ of $\mathcal{T}_{e,b}^k$
($e > 0$, $b > 1$, $k > 0$): $k - 1$ at the root $m = 1$, and `happyChildrenFormula e b k m.1`
at every non-root vertex $m > 1$. -/
theorem finiteHappyChildrenCard_eq_if {e b k : ℕ} (he : 0 < e) (hb : 1 < b) (hk : 0 < k)
    (m : FiniteHappyVertex e b k) :
    finiteHappyChildrenCard e hb hk m =
      if m.1 = 1 then k - 1 else happyChildrenFormula e b k m.1 := by
  have hm_pos : 0 < m.1 := m.2.pos
  split_ifs with hm1
  · obtain rfl : m = finiteHappyRoot e hb hk := Subtype.ext hm1
    exact finiteHappyChildrenCard_root he hb hk
  · exact finiteHappyChildrenCard_eq_happyChildrenFormula_of_one_lt he hb hk (by omega)

/-- Unified subtraction formula for the child count of every vertex $m$ of $\mathcal{T}_{e,b}^k$
($e > 0$, $b > 1$, $k > 0$), subtracting the single fixed-point preimage $1$ at the root $m = 1$. -/
theorem finiteHappyChildrenCard_eq_happyChildrenFormula_sub {e b k : ℕ} (he : 0 < e)
    (hb : 1 < b) (hk : 0 < k) (m : FiniteHappyVertex e b k) :
    finiteHappyChildrenCard e hb hk m =
      happyChildrenFormula e b k m.1 - if m.1 = 1 then 1 else 0 := by
  rw [finiteHappyChildrenCard_eq_if he hb hk m]
  split_ifs with hm1
  · rw [hm1, happyChildrenFormula_one he hb k]
  · simp

/-- At the root vertex $m = 1$ of $\mathcal{T}_{e,b}^k$ ($e > 0$, $b > 1$, $k > 0$), the true child
count $k - 1$ strictly differs from `happyChildrenFormula e b k 1 = k`. -/
theorem finiteHappyChildrenCard_root_ne_happyChildrenFormula {e b k : ℕ} (he : 0 < e)
    (hb : 1 < b) (hk : 0 < k) :
    finiteHappyChildrenCard e hb hk (finiteHappyRoot e hb hk) ≠
      happyChildrenFormula e b k (finiteHappyRoot e hb hk).1 := by
  rw [finiteHappyChildrenCard_root he hb hk, val_finiteHappyRoot, happyChildrenFormula_one he hb k]
  omega

/-- Concrete root-discrepancy witness on $\mathcal{T}_{2,3}^4$ (`e = 2 > 1`, `b = 3 > 1`,
`k = 4 ≥ 1`): the root $1$ has $3$ children ($3, 9, 27$), whereas `happyChildrenFormula 2 3 4 1`
evaluates to $4$. -/
theorem finiteHappyChildrenCard_root_two_three_four_and_formula :
    finiteHappyChildrenCard 2 (by decide) (by decide)
        (finiteHappyRoot 2 (b := 3) (k := 4) (by decide) (by decide)) = 3 ∧
      happyChildrenFormula 2 3 4 1 = 4 := by
  refine ⟨?_, by decide⟩
  simpa using finiteHappyChildrenCard_root (e := 2) (b := 3) (k := 4)
    (by decide) (by decide) (by decide)

/-- Benchmark evaluation in base $b = 4$ with two nested summation levels (`j_3` and `j_2`): in
$\mathcal{T}_{2,4}^4$, vertex $10 = (22)_4$ has $18$ children ($6$ permutations of $(1, 1, 2, 2)_4$
and $12$ permutations of $(0, 0, 1, 3)_4$). -/
theorem happyChildrenFormula_two_four_four_ten :
    ∃ m : FiniteHappyVertex 2 4 4,
      m.1 = 10 ∧ finiteHappyChildrenCard 2 (by decide) (by decide) m = 18 ∧
        happyChildrenFormula 2 4 4 10 = 18 := by
  have hclosed : 4 * (4 - 1) ^ 2 < 4 ^ 4 := by decide
  have hm10 : IsFiniteHappyVertex 2 4 4 10 :=
    (isFiniteHappyVertex_iff_lt_pow (by decide) hclosed).mpr
      ⟨isHappyNumber_two_four (by decide), by decide⟩
  have hlt1 : 1 < (⟨10, hm10⟩ : FiniteHappyVertex 2 4 4).1 := by
    change 1 < 10
    decide
  refine ⟨⟨10, hm10⟩, rfl, ?_, by decide⟩
  rw [finiteHappyChildrenCard_eq_happyChildrenFormula_of_one_lt (by decide) (by decide)
    (by decide) hlt1]
  change happyChildrenFormula 2 4 4 10 = 18
  decide

end Papers.arxiv_2410_13990
