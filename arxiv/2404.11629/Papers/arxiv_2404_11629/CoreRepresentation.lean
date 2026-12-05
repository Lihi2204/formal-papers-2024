module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Zhou, "Rules and Algorithms for
   Objective Construction of Fuzzy Sets", arXiv:2404.11629 (v1),
   https://arxiv.org/abs/2404.11629. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11629.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Core Representation Theorem for Objective Fuzzy Set Construction

Formalization of Theorem 3 of `arXiv:2404.11629v1` (*Rules and Algorithms for Objective
Construction of Fuzzy Sets* by Lei Zhou) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Analytic properties of `nestedBraceMem` and `cardSeries`**: boundary values at `0` and `1`,
   strict positivity on `(0, 1)`, strict monotonicity and continuity in `t ≥ 0`, strict
   antitonicity in the iteration index `k : ℤ` for `t ∈ (0, 1)`, geometric contraction for
   `k ≥ 0`, summability and continuity of `cardSeries a` on `[0, 1)`, strict monotonicity on
   `[0, 1)`, and divergence as `t → 1⁻` for infinite binary sequences.
2. **Unique membership function (Theorem 3(a))**: every binary sequence `a : BinarySeq` admits a
   unique `t : unitInterval` such that the cardinality series `cardSeries a t` converges to `1`
   (`existsUnique_cardSeries_eq_one`), together with the finite-sequence boundary product
   identity `(cardSeries a 0 - 1) * (cardSeries a 1 - 1) = -M`
   (`cardSeries_zero_one_mul_of_isFinite`).
3. **Greedy inverse algorithm (Theorem 3(b))**: for every target membership degree
   `w : unitInterval` with `0 < (w : ℝ)`, the greedy binary sequence `greedyBinarySeq w hw`
   satisfies `cardSeries (greedyBinarySeq w hw) w = 1` (`cardSeries_greedyBinarySeq`,
   `exists_binarySeq_cardSeries_eq_one`).
-/

public section

namespace Papers.arxiv_2404_11629

open unitInterval

section NestedBraceAnalysis

private lemma expTwoSubOne_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    0 < expTwoSubOne x ∧ expTwoSubOne x < 1 := by
  refine ⟨?_, ?_⟩
  · have hlt : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ x :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h0
    norm_num at hlt
    linarith [expTwoSubOne_def x]
  · have hlt : (2 : ℝ) ^ x < (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
    norm_num at hlt
    linarith [expTwoSubOne_def x]

private lemma logTwoAddOne_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ logTwoAddOne x := by
  rw [logTwoAddOne_def]
  exact Real.logb_nonneg (by norm_num) (by linarith)

private lemma logTwoAddOne_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    0 < logTwoAddOne x ∧ logTwoAddOne x < 1 := by
  refine ⟨?_, ?_⟩
  · rw [logTwoAddOne_def, Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)]
    norm_num
    exact h0
  · rw [logTwoAddOne_def, Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)]
    norm_num
    linarith

private lemma nestedBraceMem_succ {k : ℤ} {t : ℝ} (ht : 0 ≤ t) :
    nestedBraceMem (k + 1) t = expTwoSubOne (nestedBraceMem k t) := by
  cases k with
  | ofNat n =>
      change expTwoSubOne^[n + 1] t = expTwoSubOne (expTwoSubOne^[n] t)
      exact Function.iterate_succ_apply' expTwoSubOne n t
  | negSucc n =>
      cases n with
      | zero =>
          change t = expTwoSubOne (logTwoAddOne t)
          exact (expTwoSubOne_logTwoAddOne (by linarith)).symm
      | succ m =>
          have hiter : ∀ j : ℕ, 0 ≤ logTwoAddOne^[j] t := by
            intro j
            induction j with
            | zero => exact ht
            | succ j ih =>
                rw [Function.iterate_succ_apply']
                exact logTwoAddOne_nonneg ih
          change logTwoAddOne^[m + 1] t = expTwoSubOne (logTwoAddOne^[m + 2] t)
          rw [Function.iterate_succ_apply' logTwoAddOne (m + 1) t]
          exact (expTwoSubOne_logTwoAddOne (by linarith [hiter (m + 1)])).symm

private lemma nestedBraceMem_sub_one (k : ℤ) (t : ℝ) :
    nestedBraceMem (k - 1) t = logTwoAddOne (nestedBraceMem k t) := by
  cases k with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ m =>
          have h1 : Int.ofNat (m + 1) - 1 = (m : ℤ) := by simp [Int.ofNat_eq_natCast]
          have h2 : Int.ofNat (m + 1) = ((m + 1 : ℕ) : ℤ) := rfl
          rw [h1, h2, nestedBraceMem_natCast, nestedBraceMem_natCast,
            Function.iterate_succ_apply' expTwoSubOne m t, logTwoAddOne_expTwoSubOne]
  | negSucc n =>
      change logTwoAddOne^[n + 2] t = logTwoAddOne (logTwoAddOne^[n + 1] t)
      exact Function.iterate_succ_apply' logTwoAddOne (n + 1) t

private lemma nestedBraceMem_zero_arg (k : ℤ) : nestedBraceMem k 0 = 0 := by
  cases k with
  | ofNat n => exact Function.iterate_fixed expTwoSubOne_zero n
  | negSucc n => exact Function.iterate_fixed logTwoAddOne_zero (n + 1)

private lemma nestedBraceMem_one_arg (k : ℤ) : nestedBraceMem k 1 = 1 := by
  cases k with
  | ofNat n => exact Function.iterate_fixed expTwoSubOne_one n
  | negSucc n => exact Function.iterate_fixed logTwoAddOne_one (n + 1)

/-- For $t \in (0, 1)$, every iterate $u_k(t)$ lies strictly in $(0, 1)$. -/
theorem nestedBraceMem_pos {k : ℤ} {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    0 < nestedBraceMem k t ∧ nestedBraceMem k t < 1 := by
  cases k with
  | ofNat n =>
      simp only [Int.ofNat_eq_natCast]
      induction n with
      | zero => exact ⟨h0, h1⟩
      | succ n ih =>
          rw [nestedBraceMem_natCast, Function.iterate_succ_apply']
          exact expTwoSubOne_pos ih.1 ih.2
  | negSucc n =>
      induction n with
      | zero => exact logTwoAddOne_pos h0 h1
      | succ n ih =>
          rw [nestedBraceMem_negSucc, Function.iterate_succ_apply']
          exact logTwoAddOne_pos ih.1 ih.2

private lemma strictMonoOn_expTwoSubOne : StrictMonoOn expTwoSubOne (Set.Ici 0) := by
  intro x _ y _ hxy
  have hlt : (2 : ℝ) ^ x < (2 : ℝ) ^ y := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hxy
  linarith [expTwoSubOne_def x, expTwoSubOne_def y]

private lemma strictMonoOn_logTwoAddOne : StrictMonoOn logTwoAddOne (Set.Ici 0) := by
  intro x hx y _ hxy
  rw [logTwoAddOne_def, logTwoAddOne_def]
  exact Real.logb_lt_logb (by norm_num) (by linarith [hx.out]) (by linarith)

/-- For every $k \in \mathbb{Z}$, $t \mapsto u_k(t)$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_nestedBraceMem (k : ℤ) : StrictMonoOn (nestedBraceMem k) (Set.Ici 0) := by
  cases k with
  | ofNat n =>
      simp only [Int.ofNat_eq_natCast]
      induction n with
      | zero => exact strictMonoOn_id
      | succ n ih =>
          intro x hx y hy hxy
          rw [nestedBraceMem_natCast, Function.iterate_succ_apply',
            nestedBraceMem_natCast, Function.iterate_succ_apply']
          refine strictMonoOn_expTwoSubOne ?_ ?_ (ih hx hy hxy)
          · rw [← nestedBraceMem_zero_arg (n : ℤ)]
            rcases eq_or_lt_of_le hx with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (ih le_rfl hx hlt)
          · rw [← nestedBraceMem_zero_arg (n : ℤ)]
            rcases eq_or_lt_of_le hy with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (ih le_rfl hy hlt)
  | negSucc n =>
      induction n with
      | zero => exact strictMonoOn_logTwoAddOne
      | succ n ih =>
          intro x hx y hy hxy
          have hstep : ∀ z : ℝ, nestedBraceMem (Int.negSucc (n + 1)) z =
              logTwoAddOne (nestedBraceMem (Int.negSucc n) z) := fun z ↦
            Function.iterate_succ_apply' logTwoAddOne (n + 1) z
          rw [hstep x, hstep y]
          refine strictMonoOn_logTwoAddOne ?_ ?_ (ih hx hy hxy)
          · rw [← nestedBraceMem_zero_arg (Int.negSucc n)]
            rcases eq_or_lt_of_le hx with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (ih le_rfl hx hlt)
          · rw [← nestedBraceMem_zero_arg (Int.negSucc n)]
            rcases eq_or_lt_of_le hy with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (ih le_rfl hy hlt)

private lemma continuous_expTwoSubOne : Continuous expTwoSubOne := by
  have heq : expTwoSubOne = fun x : ℝ ↦ (2 : ℝ) ^ x - 1 := funext expTwoSubOne_def
  rw [heq]
  exact (continuous_const.rpow continuous_id fun _ ↦ Or.inl (by norm_num)).sub continuous_const

private lemma continuousOn_logTwoAddOne : ContinuousOn logTwoAddOne (Set.Ici 0) := by
  have hlog : ContinuousOn (fun y : ℝ ↦ Real.log (y + 1)) (Set.Ici 0) :=
    Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn
      fun y hy ↦ Set.mem_compl_singleton_iff.mpr fun h ↦ by linarith [show (0 : ℝ) ≤ y from hy]
  exact hlog.div_const (Real.log 2)

/-- For every $k \in \mathbb{Z}$, $t \mapsto u_k(t)$ is continuous on $[0, \infty)$. -/
theorem continuous_nestedBraceMem (k : ℤ) : ContinuousOn (nestedBraceMem k) (Set.Ici 0) := by
  cases k with
  | ofNat n =>
      simp only [Int.ofNat_eq_natCast]
      induction n with
      | zero => exact continuousOn_id
      | succ n ih =>
          exact (continuous_expTwoSubOne.comp_continuousOn ih).congr fun x _ ↦
            Function.iterate_succ_apply' expTwoSubOne n x
  | negSucc n =>
      induction n with
      | zero => exact continuousOn_logTwoAddOne
      | succ n ih =>
          have hmaps : Set.MapsTo (nestedBraceMem (Int.negSucc n)) (Set.Ici 0) (Set.Ici 0) := by
            intro x hx
            rw [← nestedBraceMem_zero_arg (Int.negSucc n)]
            rcases eq_or_lt_of_le hx with rfl | hlt
            · exact le_rfl
            · exact le_of_lt ((strictMonoOn_nestedBraceMem (Int.negSucc n)) le_rfl hx hlt)
          exact (continuousOn_logTwoAddOne.comp ih hmaps).congr fun x _ ↦
            Function.iterate_succ_apply' logTwoAddOne (n + 1) x

private lemma expTwoSubOne_lt_self {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    expTwoSubOne x < x := by
  have hlog : (0 : ℝ) ≠ Real.log 2 := ne_of_lt (Real.log_pos (by norm_num))
  have hha : (0 : ℝ) < 1 - x := by linarith
  have hhab : (1 - x) + x = 1 := by ring
  have hconv := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
    hlog hha h0 hhab
  simp only [smul_eq_mul] at hconv
  have hexp1 : Real.exp ((1 - x) * 0 + x * Real.log 2) = (2 : ℝ) ^ x := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  rw [hexp1, Real.exp_zero, Real.exp_log (by norm_num)] at hconv
  linarith [expTwoSubOne_def x]

/-- For fixed $t \in (0, 1)$, $k \mapsto u_k(t)$ is strictly decreasing on $\mathbb{Z}$. -/
theorem strictAnti_nestedBraceMem {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    StrictAnti (fun k : ℤ ↦ nestedBraceMem k t) := by
  have hsucc : ∀ k : ℤ, nestedBraceMem (k + 1) t < nestedBraceMem k t := by
    intro k
    rw [nestedBraceMem_succ (le_of_lt h0)]
    have hk := nestedBraceMem_pos (k := k) h0 h1
    exact expTwoSubOne_lt_self hk.1 hk.2
  have hnat : ∀ (a : ℤ) (d : ℕ), nestedBraceMem (a + (d + 1 : ℕ)) t < nestedBraceMem a t := by
    intro a d
    induction d with
    | zero => simpa using hsucc a
    | succ d ih =>
        have heq : a + ((d + 2 : ℕ) : ℤ) = (a + ((d + 1 : ℕ) : ℤ)) + 1 := by omega
        rw [heq]
        exact lt_trans (hsucc _) ih
  intro a b hab
  have hd : b = a + (((b - a - 1).toNat + 1 : ℕ) : ℤ) := by omega
  rw [hd]
  exact hnat a (b - a - 1).toNat

private lemma expTwoSubOne_le_mul_of_le {T x : ℝ} (hT0 : 0 < T) (hx0 : 0 ≤ x) (hxT : x ≤ T) :
    expTwoSubOne x ≤ (((2 : ℝ) ^ T - 1) / T) * x := by
  have ha : 0 ≤ 1 - x / T := by
    have := div_le_one_of_le₀ hxT (le_of_lt hT0)
    linarith
  have hb : 0 ≤ x / T := div_nonneg hx0 (le_of_lt hT0)
  have hhab : (1 - x / T) + x / T = 1 := by ring
  have hconv := strictConvexOn_exp.convexOn.2 (Set.mem_univ (0 : ℝ))
    (Set.mem_univ (Real.log 2 * T)) ha hb hhab
  simp only [smul_eq_mul] at hconv
  have hexp1 : Real.exp ((1 - x / T) * 0 + (x / T) * (Real.log 2 * T)) = (2 : ℝ) ^ x := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    field_simp
    ring
  have hexp2 : Real.exp (Real.log 2 * T) = (2 : ℝ) ^ T := by
    rw [Real.rpow_def_of_pos (by norm_num)]
  rw [hexp1, Real.exp_zero, hexp2] at hconv
  rw [expTwoSubOne_def]
  have hlin : (1 - x / T) * 1 + (x / T) * (2 : ℝ) ^ T - 1 = (((2 : ℝ) ^ T - 1) / T) * x := by
    field_simp
    ring
  linarith

private lemma ratio_nonneg_and_lt_one {T : ℝ} (hT0 : 0 < T) (hT1 : T < 1) :
    0 ≤ ((2 : ℝ) ^ T - 1) / T ∧ ((2 : ℝ) ^ T - 1) / T < 1 := by
  have hpos := expTwoSubOne_pos hT0 hT1
  have hlt := expTwoSubOne_lt_self hT0 hT1
  rw [expTwoSubOne_def] at hpos hlt
  exact ⟨div_nonneg (le_of_lt hpos.1) (le_of_lt hT0), (div_lt_one hT0).mpr hlt⟩

private lemma nestedBraceMem_nonneg (k : ℤ) {t : ℝ} (ht0 : 0 ≤ t) :
    0 ≤ nestedBraceMem k t := by
  rw [← nestedBraceMem_zero_arg k]
  rcases eq_or_lt_of_le ht0 with rfl | hlt
  · exact le_rfl
  · exact le_of_lt ((strictMonoOn_nestedBraceMem k) le_rfl ht0 hlt)

/-- Geometric contraction bound $u_k(t) \le T \left(\frac{2^T - 1}{T}\right)^k$ for
$k \in \mathbb{N}$ and $0 \le t \le T < 1$. -/
theorem nestedBraceMem_natCast_le_geom {T t : ℝ} (hT0 : 0 < T) (hT1 : T < 1)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (k : ℕ) :
    nestedBraceMem (k : ℤ) t ≤ T * (((2 : ℝ) ^ T - 1) / T) ^ k := by
  set r := ((2 : ℝ) ^ T - 1) / T
  have hr := ratio_nonneg_and_lt_one hT0 hT1
  induction k with
  | zero => simpa using htT
  | succ k ih =>
      have hk0 : 0 ≤ nestedBraceMem (k : ℤ) t := nestedBraceMem_nonneg (k : ℤ) ht0
      have hrk : r ^ k ≤ 1 := pow_le_one₀ hr.1 (le_of_lt hr.2)
      have hkT : nestedBraceMem (k : ℤ) t ≤ T := by
        calc
          nestedBraceMem (k : ℤ) t ≤ T * r ^ k := ih
          _ ≤ T * 1 := mul_le_mul_of_nonneg_left hrk (le_of_lt hT0)
          _ = T := mul_one T
      have hsucc : nestedBraceMem ((k + 1 : ℕ) : ℤ) t =
          expTwoSubOne (nestedBraceMem (k : ℤ) t) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact nestedBraceMem_succ ht0
      rw [hsucc]
      calc
        expTwoSubOne (nestedBraceMem (k : ℤ) t)
          ≤ r * nestedBraceMem (k : ℤ) t := expTwoSubOne_le_mul_of_le hT0 hk0 hkT
        _ ≤ r * (T * r ^ k) := mul_le_mul_of_nonneg_left ih hr.1
        _ = T * r ^ (k + 1) := by ring

end NestedBraceAnalysis

section CardSeriesAnalysis

private noncomputable def cardTerm (a : BinarySeq) (t : ℝ) (k : ℤ) : ℝ :=
  if a.coeff k then nestedBraceMem k t else 0

private lemma cardTerm_nonneg (a : BinarySeq) {t : ℝ} (ht0 : 0 ≤ t) (k : ℤ) :
    0 ≤ cardTerm a t k := by
  unfold cardTerm
  split_ifs
  · exact nestedBraceMem_nonneg k ht0
  · exact le_rfl

private lemma cardTerm_le_nestedBraceMem (a : BinarySeq) {t : ℝ} (ht0 : 0 ≤ t) (k : ℤ) :
    cardTerm a t k ≤ nestedBraceMem k t := by
  unfold cardTerm
  split_ifs
  · exact le_rfl
  · exact nestedBraceMem_nonneg k ht0

/-- For every binary sequence `a` and every $t \in [0, 1)$, the cardinality series
$\sum_{k \in \mathbb{Z}} a_k u_k(t)$ is summable. -/
theorem cardSeries_summable_of_lt_one (a : BinarySeq) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable fun k : ℤ ↦ if a.coeff k then nestedBraceMem k t else 0 := by
  change Summable (cardTerm a t)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · let T := (t + 1) / 2
    have hT0 : 0 < T := by dsimp [T]; linarith
    have hT1 : T < 1 := by dsimp [T]; linarith
    have htT : t ≤ T := by dsimp [T]; linarith
    have hr := ratio_nonneg_and_lt_one hT0 hT1
    have hgeom : Summable fun n : ℕ ↦ T * (((2 : ℝ) ^ T - 1) / T) ^ n :=
      (summable_geometric_of_lt_one hr.1 hr.2).mul_left T
    refine Summable.of_nonneg_of_le (fun n ↦ cardTerm_nonneg a ht0 n) (fun n ↦ ?_) hgeom
    exact (cardTerm_le_nestedBraceMem a ht0 n).trans
      (nestedBraceMem_natCast_le_geom hT0 hT1 ht0 htT n)
  · refine summable_of_ne_finset_zero (s := Finset.Iic (-a.mStar).toNat) fun n hn ↦ ?_
    simp only [Finset.mem_Iic, not_le] at hn
    have hlt : -(n : ℤ) < a.mStar := by omega
    simp [cardTerm, a.coeff_of_lt hlt]

private lemma cardSeries_continuousOn_Icc (a : BinarySeq) {T : ℝ} (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (cardSeries a) (Set.Icc 0 T) := by
  set r := ((2 : ℝ) ^ T - 1) / T
  have hr := ratio_nonneg_and_lt_one hT0 hT1
  let u : ℤ → ℝ := fun k ↦
    if k < a.mStar then 0 else if 0 ≤ k then T * r ^ k.toNat else 1
  have hu : Summable u := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · have hgeom : Summable fun n : ℕ ↦ T * r ^ n :=
        (summable_geometric_of_lt_one hr.1 hr.2).mul_left T
      refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hgeom
      · dsimp [u]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (le_of_lt hT0) (pow_nonneg hr.1 n)
      · dsimp [u]
        split_ifs
        · exact mul_nonneg (le_of_lt hT0) (pow_nonneg hr.1 n)
        · simp
    · refine summable_of_ne_finset_zero (s := Finset.Iic (-a.mStar).toNat) fun n hn ↦ ?_
      simp only [Finset.mem_Iic, not_le] at hn
      have hlt : -(n : ℤ) < a.mStar := by omega
      simp [u, hlt]
  refine continuousOn_tsum (u := u) (fun k ↦ ?_) hu (fun k t ht ↦ ?_)
  · by_cases hk : a.coeff k = true
    · simp only [hk, ↓reduceIte]
      exact (continuous_nestedBraceMem k).mono Set.Icc_subset_Ici_self
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      exact continuousOn_const
  · change ‖cardTerm a t k‖ ≤ u k
    rw [Real.norm_of_nonneg (cardTerm_nonneg a ht.1 k)]
    dsimp [u]
    split_ifs with hlt hnonneg
    · simp [cardTerm, a.coeff_of_lt hlt]
    · have heq : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hnonneg
      calc
        cardTerm a t k ≤ nestedBraceMem k t := cardTerm_le_nestedBraceMem a ht.1 k
        _ = nestedBraceMem (k.toNat : ℤ) t := by rw [heq]
        _ ≤ T * r ^ k.toNat := nestedBraceMem_natCast_le_geom hT0 hT1 ht.1 ht.2 k.toNat
    · have h1 : t ≤ 1 := le_trans ht.2 (le_of_lt hT1)
      calc
        cardTerm a t k ≤ nestedBraceMem k t := cardTerm_le_nestedBraceMem a ht.1 k
        _ ≤ nestedBraceMem k 1 := by
          rcases eq_or_lt_of_le h1 with rfl | hlt1
          · exact le_rfl
          · exact le_of_lt ((strictMonoOn_nestedBraceMem k) ht.1 (by norm_num) hlt1)
        _ = 1 := nestedBraceMem_one_arg k

/-- For every binary sequence `a`, $t \mapsto G_{\mathbf{a}}(t)$ is continuous on $[0, 1)$. -/
theorem cardSeries_continuousOn (a : BinarySeq) : ContinuousOn (cardSeries a) (Set.Ico 0 1) := by
  intro t₀ ht₀
  let T := (t₀ + 1) / 2
  have hT0 : 0 < T := by dsimp [T]; linarith [ht₀.1]
  have hT1 : T < 1 := by dsimp [T]; linarith [ht₀.2]
  have ht₀T : t₀ < T := by dsimp [T]; linarith [ht₀.2]
  have hcont := (cardSeries_continuousOn_Icc a hT0 hT1) t₀ ⟨ht₀.1, le_of_lt ht₀T⟩
  have hnhds : Set.Ico (0 : ℝ) T ∈ nhdsWithin t₀ (Set.Ico 0 1) := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio T, isOpen_Iio, ht₀T, ?_⟩
    intro x hx
    exact ⟨hx.2.1, hx.1⟩
  exact (hcont.mono Set.Ico_subset_Icc_self).mono_of_mem_nhdsWithin hnhds

/-- For every binary sequence `a`, $t \mapsto G_{\mathbf{a}}(t)$ is strictly increasing on
$[0, 1)$. -/
theorem cardSeries_strictMonoOn (a : BinarySeq) : StrictMonoOn (cardSeries a) (Set.Ico 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hs₁ := cardSeries_summable_of_lt_one a ht₁.1 ht₁.2
  have hs₂ := cardSeries_summable_of_lt_one a ht₂.1 ht₂.2
  refine hs₁.tsum_lt_tsum (fun k ↦ ?_) (i := 0) ?_ hs₂
  · change cardTerm a t₁ k ≤ cardTerm a t₂ k
    unfold cardTerm
    split_ifs
    · exact le_of_lt ((strictMonoOn_nestedBraceMem k) ht₁.1 ht₂.1 hlt)
    · exact le_rfl
  · simp [a.coeff_zero, hlt]

/-- At $t = 0$, $G_{\mathbf{a}}(0) = 0$ for every binary sequence `a`. -/
@[simp] theorem cardSeries_zero (a : BinarySeq) : cardSeries a 0 = 0 := by
  rw [cardSeries_def]
  have hzero : (fun k : ℤ ↦ if a.coeff k then nestedBraceMem k 0 else 0) = fun _ ↦ 0 := by
    ext k
    simp [nestedBraceMem_zero_arg]
  rw [hzero, tsum_zero]

private lemma continuousOn_finset_nestedBraceMem (F : Finset ℤ) :
    ContinuousOn (fun t : ℝ ↦ ∑ k ∈ F, nestedBraceMem k t) (Set.Ici 0) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert k s hks ih =>
      have heq : (fun t : ℝ ↦ ∑ i ∈ insert k s, nestedBraceMem i t) =
          fun t : ℝ ↦ nestedBraceMem k t + ∑ i ∈ s, nestedBraceMem i t := by
        ext t
        exact Finset.sum_insert hks
      rw [heq]
      exact (continuous_nestedBraceMem k).add ih

/-- If `a` is infinite, then $G_{\mathbf{a}}(t)$ is unbounded on $(0, 1)$. -/
theorem cardSeries_unbounded_of_not_isFinite {a : BinarySeq} (ha : ¬ a.IsFinite) :
    ∀ B : ℝ, ∃ t ∈ Set.Ioo (0 : ℝ) 1, B < cardSeries a t := by
  intro B
  let N : ℕ := Nat.floor (max B 0) + 2
  have hBN : B + 1 < (N : ℝ) := by
    have h1 : B ≤ max B 0 := le_max_left B 0
    have h2 : max B 0 < (Nat.floor (max B 0) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hN : (N : ℝ) = (Nat.floor (max B 0) : ℝ) + 2 := by simp [N]
    linarith
  have hinf : {k : ℤ | a.coeff k = true}.Infinite := ha
  obtain ⟨F, hFsub, hFcard⟩ := hinf.exists_subset_card_eq N
  let g : ℝ → ℝ := fun t ↦ ∑ k ∈ F, nestedBraceMem k t
  have hg_cont : ContinuousOn g (Set.Ici 0) := continuousOn_finset_nestedBraceMem F
  have hg1 : g 1 = (N : ℝ) := by
    simp [g, nestedBraceMem_one_arg, hFcard]
  have h1mem : (1 : ℝ) ∈ Set.Ici 0 := by norm_num
  obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hg_cont 1 h1mem) 1 zero_lt_one
  let t : ℝ := max (1 / 2) (1 - δ / 2)
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht1 : t < 1 := max_lt (by norm_num) (by linarith)
  have hdist : dist t 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have hle : 1 - δ / 2 ≤ t := le_max_right _ _
    linarith
  have hgt : B < g t := by
    have hgdist := hδ (le_of_lt ht0) hdist
    rw [Real.dist_eq, abs_lt, hg1] at hgdist
    linarith [hgdist.1]
  refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
  have hsum_eq : g t = ∑ k ∈ F, cardTerm a t k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hck : a.coeff k = true := hFsub hk
    simp [cardTerm, hck]
  have hle : ∑ k ∈ F, cardTerm a t k ≤ cardSeries a t :=
    (cardSeries_summable_of_lt_one a (le_of_lt ht0) ht1).sum_le_tsum F
      fun k _ ↦ cardTerm_nonneg a (le_of_lt ht0) k
  linarith

/-- If `a` is infinite, the cardinality series at $t = 1$ is not summable. -/
theorem not_summable_cardSeries_one_of_not_isFinite {a : BinarySeq} (ha : ¬ a.IsFinite) :
    ¬ Summable fun k : ℤ ↦ if a.coeff k then nestedBraceMem k 1 else 0 := by
  intro hs
  have htend := hs.tendsto_cofinite_zero
  have hev : ∀ᶠ k : ℤ in Filter.cofinite,
      dist (if a.coeff k then nestedBraceMem k 1 else 0) 0 < (1 / 2 : ℝ) :=
    htend (Metric.ball_mem_nhds 0 (by norm_num))
  rw [Filter.eventually_cofinite] at hev
  apply ha
  refine hev.subset fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq] at hk ⊢
  simp only [hk, ↓reduceIte, nestedBraceMem_one_arg, dist_zero_right, Real.norm_eq_abs, abs_one,
    not_lt]
  norm_num

end CardSeriesAnalysis

section Theorem3PartA

private lemma coeff_eq_false_of_not_mem_toFinset {a : BinarySeq} (ha : a.IsFinite) {k : ℤ}
    (hk : k ∉ ha.toFinset) : a.coeff k = false := by
  by_contra htrue
  simp only [Bool.not_eq_false] at htrue
  exact hk (ha.mem_toFinset.mpr htrue)

/-- Finite-sequence boundary product identity (eq. `\eqref{opposite-sign}`): if `a` is finite
with $M$ nonzero entries other than $a_0$, then
$(G_{\mathbf{a}}(0) - 1)(G_{\mathbf{a}}(1) - 1) = -M$. -/
theorem cardSeries_zero_one_mul_of_isFinite {a : BinarySeq} (ha : a.IsFinite) :
    (cardSeries a 0 - 1) * (cardSeries a 1 - 1) =
      -({k : ℤ | a.coeff k = true ∧ k ≠ 0}.ncard : ℝ) := by
  let S : Finset ℤ := ha.toFinset
  have h0S : (0 : ℤ) ∈ S := ha.mem_toFinset.mpr a.coeff_zero
  have hsum1 : cardSeries a 1 = (S.card : ℝ) := by
    rw [cardSeries_def, tsum_eq_sum (s := S)]
    · refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
      have htrue : a.coeff k = true := ha.mem_toFinset.mp hk
      simp [htrue, nestedBraceMem_one_arg]
    · intro k hk
      simp [coeff_eq_false_of_not_mem_toFinset ha hk]
  have hcard : S.card = (S.erase 0).card + 1 := (Finset.card_erase_add_one h0S).symm
  have herase : ((S.erase 0 : Finset ℤ) : Set ℤ) = {k : ℤ | a.coeff k = true ∧ k ≠ 0} := by
    ext k
    simp [S, ha.mem_toFinset, and_comm]
  have hncard : {k : ℤ | a.coeff k = true ∧ k ≠ 0}.ncard = (S.erase 0).card := by
    rw [← herase, Set.ncard_coe_finset]
  rw [cardSeries_zero, hsum1, hcard, hncard]
  push_cast
  ring

/-- **Theorem 3(a)**: for every binary sequence `a`, there exists a unique $t \in [0, 1]$ such that
the scalar-cardinality series converges and $G_{\mathbf{a}}(t) = 1$. -/
theorem existsUnique_cardSeries_eq_one (a : BinarySeq) :
    ∃! t : I,
      Summable (fun k : ℤ ↦ if a.coeff k then nestedBraceMem k (t : ℝ) else 0) ∧
        cardSeries a (t : ℝ) = 1 := by
  by_cases ha : a.IsFinite
  · let S : Finset ℤ := ha.toFinset
    have h0S : (0 : ℤ) ∈ S := ha.mem_toFinset.mpr a.coeff_zero
    have hfin_eq : ∀ t : ℝ, cardSeries a t = ∑ k ∈ S, nestedBraceMem k t := by
      intro t
      rw [cardSeries_def, tsum_eq_sum (s := S) fun k hk ↦ by
        simp [coeff_eq_false_of_not_mem_toFinset ha hk]]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have htrue : a.coeff k = true := ha.mem_toFinset.mp hk
      simp [htrue]
    have h1val : cardSeries a 1 = (S.card : ℝ) := by
      rw [hfin_eq]
      simp [nestedBraceMem_one_arg]
    have hScard : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
    rcases eq_or_lt_of_le hScard with hcard1 | hcard2
    · have hS0 : S = {0} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨h0S, fun k hk ↦ Finset.card_le_one.mp (le_of_eq hcard1.symm) k hk 0 h0S⟩
      have hsumm1 : Summable fun k : ℤ ↦ if a.coeff k then nestedBraceMem k 1 else 0 :=
        summable_of_ne_finset_zero (s := S) fun k hk ↦ by
          simp [coeff_eq_false_of_not_mem_toFinset ha hk]
      refine ⟨1, ⟨hsumm1, by simp [h1val, ← hcard1]⟩, ?_⟩
      rintro ⟨t, ht0, ht1⟩ ⟨_, hGt⟩
      ext
      simpa [hfin_eq, hS0] using hGt
    · have h1gt : (1 : ℝ) < cardSeries a 1 := by
        rw [h1val]
        exact_mod_cast hcard2
      have hcont : ContinuousOn (cardSeries a) (Set.Icc 0 1) :=
        ((continuousOn_finset_nestedBraceMem S).mono Set.Icc_subset_Ici_self).congr fun t _ ↦
          hfin_eq t
      have hivt : (1 : ℝ) ∈ Set.Icc (cardSeries a 0) (cardSeries a 1) := by
        rw [cardSeries_zero]
        exact ⟨by norm_num, le_of_lt h1gt⟩
      obtain ⟨t₀, ht₀Icc, ht₀eq⟩ := intermediate_value_Icc zero_le_one hcont hivt
      have ht₀1 : t₀ < 1 := by
        rcases eq_or_lt_of_le ht₀Icc.2 with rfl | hlt
        · linarith
        · exact hlt
      let tI : I := ⟨t₀, ht₀Icc⟩
      refine ⟨tI, ⟨cardSeries_summable_of_lt_one a ht₀Icc.1 ht₀1, ht₀eq⟩, ?_⟩
      rintro ⟨t, ht0, ht1⟩ ⟨_, hGt⟩
      have ht_lt1 : t < 1 := by
        rcases eq_or_lt_of_le ht1 with rfl | hlt
        · linarith
        · exact hlt
      ext
      exact (cardSeries_strictMonoOn a).injOn ⟨ht0, ht_lt1⟩ ⟨ht₀Icc.1, ht₀1⟩ (hGt.trans ht₀eq.symm)
  · obtain ⟨t₁, ht₁Ioo, hBt₁⟩ := cardSeries_unbounded_of_not_isFinite ha 1
    have hcont : ContinuousOn (cardSeries a) (Set.Icc 0 t₁) :=
      (cardSeries_continuousOn a).mono (Set.Icc_subset_Ico_right ht₁Ioo.2)
    have hivt : (1 : ℝ) ∈ Set.Icc (cardSeries a 0) (cardSeries a t₁) := by
      rw [cardSeries_zero]
      exact ⟨by norm_num, le_of_lt hBt₁⟩
    obtain ⟨t₀, ht₀Icc, ht₀eq⟩ := intermediate_value_Icc (le_of_lt ht₁Ioo.1) hcont hivt
    have ht₀1 : t₀ < 1 := lt_of_le_of_lt ht₀Icc.2 ht₁Ioo.2
    let tI : I := ⟨t₀, ⟨ht₀Icc.1, le_of_lt ht₀1⟩⟩
    refine ⟨tI, ⟨cardSeries_summable_of_lt_one a ht₀Icc.1 ht₀1, ht₀eq⟩, ?_⟩
    rintro ⟨t, ht0, ht1⟩ ⟨hsumm, hGt⟩
    have ht_lt1 : t < 1 := by
      rcases eq_or_lt_of_le ht1 with rfl | hlt
      · exact False.elim (not_summable_cardSeries_one_of_not_isFinite ha hsumm)
      · exact hlt
    ext
    exact (cardSeries_strictMonoOn a).injOn ⟨ht0, ht_lt1⟩ ⟨ht₀Icc.1, ht₀1⟩ (hGt.trans ht₀eq.symm)

end Theorem3PartA

section Theorem3PartB

private lemma log_two_gt_693 : (693 / 1000 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- Elementary step inequality (eqs. (24) and (28)): for all $\xi \in (0, 1)$,
$2^{2^\xi - 1} + 2^\xi - \xi - 2 > 0$. -/
theorem expTwoSubOne_iter_two_add_sub_gt_zero {ξ : ℝ} (h0 : 0 < ξ) (_h1 : ξ < 1) :
    0 < (2 : ℝ) ^ ((2 : ℝ) ^ ξ - 1) + (2 : ℝ) ^ ξ - ξ - 2 := by
  let f : ℝ → ℝ := fun x ↦ (2 : ℝ) ^ ((2 : ℝ) ^ x - 1) + (2 : ℝ) ^ x - x - 2
  let f' : ℝ → ℝ := fun x ↦
    Real.log 2 * (Real.log 2 * 1 * (2 : ℝ) ^ x) * (2 : ℝ) ^ ((2 : ℝ) ^ x - 1) +
      Real.log 2 * 1 * (2 : ℝ) ^ x - 1
  have hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have h1 : HasDerivAt (fun y : ℝ ↦ (2 : ℝ) ^ y) (Real.log 2 * 1 * (2 : ℝ) ^ x) x :=
      (hasDerivAt_id x).const_rpow h2pos
    have h2 : HasDerivAt (fun y : ℝ ↦ (2 : ℝ) ^ y - 1) (Real.log 2 * 1 * (2 : ℝ) ^ x) x :=
      h1.sub_const 1
    have h3 : HasDerivAt (fun y : ℝ ↦ (2 : ℝ) ^ ((2 : ℝ) ^ y - 1))
        (Real.log 2 * (Real.log 2 * 1 * (2 : ℝ) ^ x) * (2 : ℝ) ^ ((2 : ℝ) ^ x - 1)) x :=
      h2.const_rpow h2pos
    exact ((h3.add h1).sub (hasDerivAt_id x)).sub_const 2
  have hf'pos : ∀ x ∈ Set.Icc (0 : ℝ) ξ, 0 < f' x := by
    intro x hx
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ x := Real.one_le_rpow (by norm_num) hx.1
    have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ x - 1) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    have hlog : (693 / 1000 : ℝ) < Real.log 2 := log_two_gt_693
    have hlog0 : 0 ≤ Real.log 2 := by linarith
    have hterm1 : (Real.log 2) ^ 2 ≤
        Real.log 2 * (Real.log 2 * 1 * (2 : ℝ) ^ x) * (2 : ℝ) ^ ((2 : ℝ) ^ x - 1) := by
      have hmul : (1 : ℝ) * (1 : ℝ) ≤ (2 : ℝ) ^ x * (2 : ℝ) ^ ((2 : ℝ) ^ x - 1) :=
        mul_le_mul hpow1 hpow2 zero_le_one (by linarith)
      nlinarith [sq_nonneg (Real.log 2)]
    have hterm2 : Real.log 2 ≤ Real.log 2 * 1 * (2 : ℝ) ^ x := by
      nlinarith
    have hsq : (693 / 1000 : ℝ) ^ 2 < (Real.log 2) ^ 2 := by nlinarith
    dsimp [f']
    linarith
  have hcont : ContinuousOn f (Set.Icc 0 ξ) := fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' h0 hcont fun x _ ↦ hderiv x
  have hf0 : f 0 = 0 := by norm_num [f]
  have hcpos : 0 < f' c := hf'pos c (Set.Ioo_subset_Icc_self hc)
  rw [hf0, sub_zero, sub_zero] at hslope
  have hdiv : 0 < f ξ / ξ := by linarith
  exact (div_pos_iff_of_pos_right h0).mp hdiv

/-- For fixed $w \in (0, 1)$, $\lim_{n \to \infty} u_n(w) = 0$. -/
theorem tendsto_nestedBraceMem_natCast {w : ℝ} (h0 : 0 < w) (h1 : w < 1) :
    Filter.Tendsto (fun n : ℕ ↦ nestedBraceMem (n : ℤ) w) Filter.atTop (nhds 0) := by
  have hr := ratio_nonneg_and_lt_one h0 h1
  have hgeom : Filter.Tendsto (fun n : ℕ ↦ w * (((2 : ℝ) ^ w - 1) / w) ^ n)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1 hr.2).const_mul w
  refine squeeze_zero (fun n ↦ le_of_lt (nestedBraceMem_pos (k := (n : ℤ)) h0 h1).1)
    (fun n ↦ nestedBraceMem_natCast_le_geom h0 h1 (le_of_lt h0) le_rfl n) hgeom

/-- For fixed $w \in (0, 1)$, $\lim_{n \to \infty} u_{-n}(w) = 1$. -/
theorem tendsto_nestedBraceMem_neg_natCast {w : ℝ} (h0 : 0 < w) (h1 : w < 1) :
    Filter.Tendsto (fun n : ℕ ↦ nestedBraceMem (-(n : ℤ)) w) Filter.atTop (nhds 1) := by
  let x : ℕ → ℝ := fun n ↦ nestedBraceMem (-(n : ℤ)) w
  have hx_mem : ∀ n : ℕ, 0 < x n ∧ x n < 1 := fun n ↦ nestedBraceMem_pos h0 h1
  have hanti := strictAnti_nestedBraceMem h0 h1
  have hx_mono : Monotone x := by
    intro m n hmn
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hanti (by omega))
  have hx_bdd : BddAbove (Set.range x) := ⟨1, by rintro _ ⟨n, rfl⟩; exact le_of_lt (hx_mem n).2⟩
  have htend := tendsto_atTop_ciSup hx_mono hx_bdd
  set L := ⨆ n, x n
  have hL_ge : w ≤ L := by
    have h0le : x 0 ≤ L := le_ciSup hx_bdd 0
    simpa [x] using h0le
  have hL_pos : 0 < L := lt_of_lt_of_le h0 hL_ge
  have hL_le : L ≤ 1 := ciSup_le fun n ↦ le_of_lt (hx_mem n).2
  have hsucc : ∀ n : ℕ, x (n + 1) = logTwoAddOne (x n) := by
    intro n
    have heq : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by omega
    change nestedBraceMem (-((n + 1 : ℕ) : ℤ)) w = logTwoAddOne (nestedBraceMem (-(n : ℤ)) w)
    rw [heq, nestedBraceMem_sub_one]
  have htend_succ : Filter.Tendsto (fun n : ℕ ↦ logTwoAddOne (x n)) Filter.atTop (nhds L) := by
    have hshift : Filter.Tendsto (fun n : ℕ ↦ x (n + 1)) Filter.atTop (nhds L) :=
      htend.comp (Filter.tendsto_add_atTop_nat 1)
    simpa [hsucc] using hshift
  have hcont_log : ContinuousWithinAt logTwoAddOne (Set.Ici 0) L :=
    continuousOn_logTwoAddOne L (le_of_lt hL_pos)
  have htend_log : Filter.Tendsto (fun n : ℕ ↦ logTwoAddOne (x n)) Filter.atTop
      (nhds (logTwoAddOne L)) :=
    hcont_log.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
        (Filter.Eventually.of_forall fun n ↦ le_of_lt (hx_mem n).1))
  have hL_fix : logTwoAddOne L = L := tendsto_nhds_unique htend_log htend_succ
  have hexp_fix : expTwoSubOne L = L := by
    calc
      expTwoSubOne L = expTwoSubOne (logTwoAddOne L) := by rw [hL_fix]
      _ = L := expTwoSubOne_logTwoAddOne (by linarith)
  have hL1 : L = 1 := by
    rcases eq_or_lt_of_le hL_le with hL1 | hlt
    · exact hL1
    · exfalso
      linarith [expTwoSubOne_lt_self hL_pos hlt]
  simpa [x, hL1] using htend

private lemma tendsto_nestedBraceMem_atTop {w : ℝ} (h0 : 0 < w) (h1 : w < 1) :
    Filter.Tendsto (fun k : ℤ ↦ nestedBraceMem k w) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_nestedBraceMem_natCast h0 h1)) ε hε
  refine ⟨(N : ℤ), fun k hk ↦ ?_⟩
  have heq : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg N) hk)
  have hle : N ≤ k.toNat := by omega
  simpa [heq] using hN k.toNat hle

private lemma tendsto_nestedBraceMem_atBot {w : ℝ} (h0 : 0 < w) (h1 : w < 1) :
    Filter.Tendsto (fun k : ℤ ↦ nestedBraceMem k w) Filter.atBot (nhds 1) := by
  rw [Filter.tendsto_def]
  intro s hs
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_nestedBraceMem_neg_natCast h0 h1) hs)
  have hbot : ∀ᶠ k : ℤ in Filter.atBot, nestedBraceMem k w ∈ s := by
    rw [Filter.eventually_atBot]
    refine ⟨-(N : ℤ), fun k hk ↦ ?_⟩
    have heq : -(((-k).toNat : ℕ) : ℤ) = k := by omega
    have hle : N ≤ (-k).toNat := by omega
    have hmem := hN (-k).toNat hle
    dsimp only at hmem
    rwa [heq] at hmem
  exact hbot

private structure GreedyStep where
  idx : ℤ
  rem : ℝ

private noncomputable def greedyInitIndex (w : ℝ) : ℤ :=
  sInf {k : ℤ | k ≠ 0 ∧ nestedBraceMem k w ≤ 1 - w}

private noncomputable def greedyNextIndex (w : ℝ) (st : GreedyStep) : ℤ :=
  sInf {k : ℤ | st.idx < k ∧ k ≠ 0 ∧ nestedBraceMem k w ≤ st.rem}

private noncomputable def greedyStage (w : ℝ) : ℕ → Option GreedyStep
  | 0 =>
      let n₀ := greedyInitIndex w
      some ⟨n₀, (1 - w) - nestedBraceMem n₀ w⟩
  | j + 1 =>
      match greedyStage w j with
      | none => none
      | some st =>
          if 0 < st.rem then
            let n := greedyNextIndex w st
            some ⟨n, st.rem - nestedBraceMem n w⟩
          else
            none

private lemma greedy_init_set_nonempty_bddBelow {w : ℝ} (h0 : 0 < w) (h1 : w < 1) :
    {k : ℤ | k ≠ 0 ∧ nestedBraceMem k w ≤ 1 - w}.Nonempty ∧
      BddBelow {k : ℤ | k ≠ 0 ∧ nestedBraceMem k w ≤ 1 - w} := by
  have hR0 : 0 < 1 - w := by linarith
  have hR1 : 1 - w < 1 := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_nestedBraceMem_atTop h0 h1) (Iio_mem_nhds hR0))
    let k := max N 1
    exact ⟨k, by omega, le_of_lt (hN k (le_max_left _ _))⟩
  · obtain ⟨M, hM⟩ := Filter.eventually_atBot.mp
      ((tendsto_nestedBraceMem_atBot h0 h1) (Ioi_mem_nhds hR1))
    refine ⟨M, fun k hk ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hgt : 1 - w < nestedBraceMem k w := hM k (le_of_lt hlt)
    linarith [hk.2]

private lemma greedy_next_set_nonempty_bddBelow {w : ℝ} (h0 : 0 < w) (h1 : w < 1)
    {st : GreedyStep} (hrem0 : 0 < st.rem) :
    {k : ℤ | st.idx < k ∧ k ≠ 0 ∧ nestedBraceMem k w ≤ st.rem}.Nonempty ∧
      BddBelow {k : ℤ | st.idx < k ∧ k ≠ 0 ∧ nestedBraceMem k w ≤ st.rem} := by
  refine ⟨?_, ?_⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_nestedBraceMem_atTop h0 h1) (Iio_mem_nhds hrem0))
    let k := max N (max (st.idx + 1) 1)
    exact ⟨k, by omega, by omega, le_of_lt (hN k (le_max_left _ _))⟩
  · refine ⟨st.idx, fun k hk ↦ le_of_lt hk.1⟩

private lemma expTwoSubOne_ge_log2_mul (x : ℝ) : Real.log 2 * x ≤ expTwoSubOne x := by
  rw [expTwoSubOne_def, Real.rpow_def_of_pos (by norm_num)]
  linarith [Real.add_one_le_exp (Real.log 2 * x)]

private lemma greedy_gap_at_neg_one {w : ℝ} (h0 : 0 < w) (h1 : w < 1)
    {R : ℝ} (hR : R < nestedBraceMem (-2) w) :
    R - nestedBraceMem (-1) w < nestedBraceMem 1 w := by
  set ξ := nestedBraceMem (-2) w
  have hξ := nestedBraceMem_pos (k := -2) h0 h1
  have hu_neg1 : nestedBraceMem (-1) w = expTwoSubOne ξ := by
    simpa [ξ] using nestedBraceMem_succ (k := -2) (le_of_lt h0)
  have hu0 : w = expTwoSubOne (expTwoSubOne ξ) := by
    simpa [hu_neg1] using nestedBraceMem_succ (k := -1) (le_of_lt h0)
  have hu1 : nestedBraceMem 1 w = expTwoSubOne (expTwoSubOne (expTwoSubOne ξ)) := by simp [hu0]
  have hc : (693 / 1000 : ℝ) < Real.log 2 := log_two_gt_693
  have h1' : (693 / 1000 : ℝ) * ξ ≤ nestedBraceMem (-1) w := by
    rw [hu_neg1]; nlinarith [expTwoSubOne_ge_log2_mul ξ, hξ.1]
  have h2' : (693 / 1000 : ℝ) ^ 2 * ξ ≤ w := by
    rw [hu0]; have hnonneg : 0 ≤ expTwoSubOne ξ := le_of_lt (expTwoSubOne_pos hξ.1 hξ.2).1
    nlinarith [expTwoSubOne_ge_log2_mul (expTwoSubOne ξ), hu_neg1]
  have h3' : (693 / 1000 : ℝ) ^ 3 * ξ ≤ nestedBraceMem 1 w := by
    rw [hu1]
    have hnonneg : 0 ≤ expTwoSubOne (expTwoSubOne ξ) :=
      le_of_lt (expTwoSubOne_pos (expTwoSubOne_pos hξ.1 hξ.2).1 (expTwoSubOne_pos hξ.1 hξ.2).2).1
    nlinarith [expTwoSubOne_ge_log2_mul (expTwoSubOne (expTwoSubOne ξ)), hu0]
  nlinarith [hξ.1]

private lemma rat_lt_two_rpow {a b : ℝ} (n : ℕ) (h : a ^ n < (2 : ℝ) ^ (b * n)) :
    a < (2 : ℝ) ^ b := by
  by_contra hle
  push Not at hle
  have hpow : ((2 : ℝ) ^ b) ^ n ≤ a ^ n := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle n
  rw [← Real.rpow_natCast ((2 : ℝ) ^ b) n, ← Real.rpow_mul (by norm_num)] at hpow
  linarith

private lemma greedy_gap_at_one {w : ℝ} (h0 : 0 < w) (h1 : w < 1)
    (hneg1 : 1 - w < nestedBraceMem (-1) w) :
    (1 - w) - nestedBraceMem 1 w < nestedBraceMem 2 w := by
  have hw_gt : (414 / 1000 : ℝ) < w := by
    by_cases hw_half : (1 / 2 : ℝ) ≤ w
    · linarith
    · push Not at hw_half
      have hlog : (1 / 2 : ℝ) < logTwoAddOne w := by
        simpa [nestedBraceMem_neg_one] using lt_trans (by linarith) hneg1
      have hexp := strictMonoOn_expTwoSubOne (by norm_num)
        (logTwoAddOne_nonneg (le_of_lt h0)) hlog
      rw [expTwoSubOne_logTwoAddOne (by linarith), expTwoSubOne_def] at hexp
      have hbase : (1414 / 1000 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := rat_lt_two_rpow 2 (by norm_num)
      linarith
  have hu1 : (33 / 100 : ℝ) < nestedBraceMem 1 w := by
    have hmono := strictMonoOn_nestedBraceMem 1 (by norm_num) (le_of_lt h0) hw_gt
    have hbase : (133 / 100 : ℝ) < (2 : ℝ) ^ (7 / 17 : ℝ) := rat_lt_two_rpow 17 (by norm_num)
    have h2mon : (2 : ℝ) ^ (7 / 17 : ℝ) ≤ (2 : ℝ) ^ (414 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    simp only [nestedBraceMem_one, expTwoSubOne_def] at hmono ⊢
    linarith
  have hu2 : (257 / 1000 : ℝ) < nestedBraceMem 2 w := by
    have hu1_pos : 0 < nestedBraceMem 1 w := (nestedBraceMem_pos h0 h1).1
    have hmono := strictMonoOn_expTwoSubOne (by norm_num) (le_of_lt hu1_pos) hu1
    have hsucc2 : nestedBraceMem 2 w = expTwoSubOne (nestedBraceMem 1 w) :=
      nestedBraceMem_succ (k := 1) (le_of_lt h0)
    have hbase : (1257 / 1000 : ℝ) < (2 : ℝ) ^ (33 / 100 : ℝ) := rat_lt_two_rpow 100 (by norm_num)
    rw [hsucc2]
    rw [expTwoSubOne_def] at hmono
    linarith
  linarith

private lemma greedy_gap_general {w : ℝ} (h0 : 0 < w) (h1 : w < 1) {n : ℤ} {R : ℝ}
    (hR : R < nestedBraceMem (n - 1) w) :
    R - nestedBraceMem n w < nestedBraceMem (n + 1) w := by
  set ξ := nestedBraceMem (n - 1) w
  have hξ := nestedBraceMem_pos (k := n - 1) h0 h1
  have hun : nestedBraceMem n w = (2 : ℝ) ^ ξ - 1 := by
    have h := nestedBraceMem_succ (k := n - 1) (le_of_lt h0)
    have heq : (n - 1) + 1 = n := sub_add_cancel n 1
    rw [heq, expTwoSubOne_def] at h
    exact h
  have hun1 : nestedBraceMem (n + 1) w = (2 : ℝ) ^ ((2 : ℝ) ^ ξ - 1) - 1 := by
    rw [nestedBraceMem_succ (le_of_lt h0), expTwoSubOne_def, hun]
  have hineq := expTwoSubOne_iter_two_add_sub_gt_zero hξ.1 hξ.2
  linarith

private lemma greedyStage_zero (w : ℝ) :
    greedyStage w 0 =
      some ⟨greedyInitIndex w, (1 - w) - nestedBraceMem (greedyInitIndex w) w⟩ := rfl

private lemma greedyStage_succ (w : ℝ) (j : ℕ) :
    greedyStage w (j + 1) = match greedyStage w j with
      | none => none
      | some st => if 0 < st.rem then
          let n := greedyNextIndex w st
          some ⟨n, st.rem - nestedBraceMem n w⟩
        else none := rfl

private lemma greedy_zero_spec {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) {st₀ : GreedyStep}
    (h0 : greedyStage w 0 = some st₀) :
    st₀.idx = greedyInitIndex w ∧
      st₀.rem = (1 - w) - nestedBraceMem st₀.idx w ∧
      ∀ k : ℤ, k < st₀.idx → k ≠ 0 → 1 - w < nestedBraceMem k w := by
  rw [greedyStage_zero, Option.some.injEq] at h0
  subst h0
  obtain ⟨_, hbdd⟩ := greedy_init_set_nonempty_bddBelow hw0 hw1
  refine ⟨rfl, rfl, fun k hlt hk0 ↦ ?_⟩
  by_contra hle
  push Not at hle
  exact not_lt_of_ge (csInf_le hbdd ⟨hk0, hle⟩) hlt

private lemma greedy_succ_spec {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (j : ℕ)
    {st₀ st₁ : GreedyStep}
    (h0 : greedyStage w j = some st₀) (h1 : greedyStage w (j + 1) = some st₁) :
    0 < st₀.rem ∧ st₀.idx + 1 ≤ st₁.idx ∧
      st₁.rem = st₀.rem - nestedBraceMem st₁.idx w ∧
      nestedBraceMem st₁.idx w ≤ st₀.rem ∧
      (∀ k : ℤ, st₀.idx < k → k < st₁.idx → k ≠ 0 → st₀.rem < nestedBraceMem k w) ∧
      (∀ k : ℤ, st₀.idx < k → k ≠ 0 → nestedBraceMem k w ≤ st₀.rem → st₁.idx ≤ k) := by
  rw [greedyStage_succ, h0] at h1
  dsimp only at h1
  split_ifs at h1 with hpos
  rw [Option.some.injEq] at h1
  subst h1
  obtain ⟨hne, hbdd⟩ := greedy_next_set_nonempty_bddBelow hw0 hw1 hpos
  have hmem := Int.csInf_mem hne hbdd
  change st₀.idx < greedyNextIndex w st₀ ∧ greedyNextIndex w st₀ ≠ 0 ∧
    nestedBraceMem (greedyNextIndex w st₀) w ≤ st₀.rem at hmem
  refine ⟨hpos, by dsimp only; omega, rfl, hmem.2.2, fun k hgt hlt hk0 ↦ ?_, fun k hgt hk0 hle ↦ ?_⟩
  · by_contra hle
    push Not at hle
    exact not_lt_of_ge (csInf_le hbdd ⟨hgt, hk0, hle⟩) hlt
  · exact csInf_le hbdd ⟨hgt, hk0, hle⟩

private lemma greedyStage_inv {w : ℝ} (h0 : 0 < w) (h1 : w < 1) :
    ∀ (j : ℕ) (st : GreedyStep), greedyStage w j = some st →
      st.idx ≠ 0 ∧ 0 ≤ st.rem := by
  intro j
  induction j with
  | zero =>
      intro st hst
      rw [greedyStage_zero, Option.some.injEq] at hst
      subst hst
      obtain ⟨hne, hbdd⟩ := greedy_init_set_nonempty_bddBelow h0 h1
      have hmem := Int.csInf_mem hne hbdd
      change greedyInitIndex w ≠ 0 ∧ nestedBraceMem (greedyInitIndex w) w ≤ 1 - w at hmem
      exact ⟨hmem.1, by linarith [hmem.2]⟩
  | succ j _ =>
      intro st hst
      rw [greedyStage_succ] at hst
      cases hprev : greedyStage w j with
      | none => simp [hprev] at hst
      | some st₀ =>
          simp only [hprev] at hst
          split_ifs at hst with hrem_pos
          rw [Option.some.injEq] at hst
          subst hst
          obtain ⟨hne, hbdd⟩ := greedy_next_set_nonempty_bddBelow h0 h1 hrem_pos
          have hmem := Int.csInf_mem hne hbdd
          change st₀.idx < greedyNextIndex w st₀ ∧ greedyNextIndex w st₀ ≠ 0 ∧
            nestedBraceMem (greedyNextIndex w st₀) w ≤ st₀.rem at hmem
          exact ⟨hmem.2.1, by linarith [hmem.2.2]⟩

private lemma greedyStage_step_rel {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (j : ℕ)
    {st₀ st₁ : GreedyStep}
    (h0 : greedyStage w j = some st₀) (h1 : greedyStage w (j + 1) = some st₁) :
    0 < st₀.rem ∧ st₀.idx + 1 ≤ st₁.idx ∧
      st₁.rem = st₀.rem - nestedBraceMem st₁.idx w := by
  obtain ⟨hpos, hstep, hrem, _, _, _⟩ := greedy_succ_spec hw0 hw1 j h0 h1
  exact ⟨hpos, hstep, hrem⟩

private lemma greedyStage_prev_some {w : ℝ} (j : ℕ) {st : GreedyStep}
    (h : greedyStage w (j + 1) = some st) :
    ∃ st₀ : GreedyStep, greedyStage w j = some st₀ := by
  rw [greedyStage_succ] at h
  cases h0 : greedyStage w j with
  | none => simp [h0] at h
  | some st₀ => exact ⟨st₀, rfl⟩

private lemma greedyStage_le_some {w : ℝ} {i j : ℕ} (hij : i ≤ j) {st : GreedyStep}
    (hj : greedyStage w j = some st) :
    ∃ sti : GreedyStep, greedyStage w i = some sti := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d generalizing st with
  | zero => exact ⟨st, by simpa using hj⟩
  | succ d ih =>
      have heq : i + (d + 1) = (i + d) + 1 := by omega
      rw [heq] at hj
      obtain ⟨st', hst'⟩ := greedyStage_prev_some (i + d) hj
      exact ih (Nat.le_add_right i d) hst'

private lemma greedyStage_idx_mono_le {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {i j : ℕ} (hij : i ≤ j) {sti stj : GreedyStep}
    (hi : greedyStage w i = some sti) (hj : greedyStage w j = some stj) :
    sti.idx + ((j - i : ℕ) : ℤ) ≤ stj.idx := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hdiff : i + d - i = d := Nat.add_sub_cancel_left i d
  rw [hdiff]
  induction d generalizing stj with
  | zero =>
      simp only [Nat.cast_zero, add_zero]
      rw [add_zero, hi, Option.some.injEq] at hj
      subst hj
      exact le_rfl
  | succ d ih =>
      have heq : i + (d + 1) = (i + d) + 1 := by omega
      rw [heq] at hj
      obtain ⟨st', hst'⟩ := greedyStage_prev_some (i + d) hj
      obtain ⟨_, hstep, _⟩ := greedyStage_step_rel hw0 hw1 (i + d) hst' hj
      have hih := ih (Nat.le_add_right i d) hst'
      push_cast
      omega

private lemma greedyStage_partial_sum {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    ∀ (j : ℕ) (st : GreedyStep), greedyStage w j = some st →
      (∑ i ∈ Finset.range (j + 1),
        match greedyStage w i with
        | some s => nestedBraceMem s.idx w
        | none => 0) = (1 - w) - st.rem := by
  intro j
  induction j with
  | zero =>
      intro st hst
      rw [Finset.sum_range_one, hst]
      rw [greedyStage_zero, Option.some.injEq] at hst
      subst hst
      ring
  | succ j ih =>
      intro st hst
      obtain ⟨st₀, hst₀⟩ := greedyStage_prev_some j hst
      obtain ⟨_, _, hrem⟩ := greedyStage_step_rel hw0 hw1 j hst₀ hst
      rw [Finset.sum_range_succ, ih st₀ hst₀, hst]
      linarith

private lemma greedyStage_none_of_rem_zero {w : ℝ} {J : ℕ} {stJ : GreedyStep}
    (hJ : greedyStage w J = some stJ) (hrem : stJ.rem = 0) :
    ∀ j : ℕ, J < j → greedyStage w j = none := by
  intro j hlt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  induction d with
  | zero =>
      rw [greedyStage_succ, hJ]
      dsimp only
      rw [hrem]
      simp
  | succ d ih =>
      have heq : J + (d + 1) + 1 = (J + d + 1) + 1 := by omega
      have hprev : greedyStage w (J + d + 1) = none := ih (by omega)
      rw [heq, greedyStage_succ, hprev]

private lemma greedy_gap_step_pos {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (j : ℕ)
    {st₀ st₁ : GreedyStep}
    (h0 : greedyStage w j = some st₀) (h1 : greedyStage w (j + 1) = some st₁)
    (hidx : 1 ≤ st₀.idx) (hgap : st₀.rem < nestedBraceMem (st₀.idx + 1) w) :
    1 ≤ st₁.idx ∧ st₁.rem < nestedBraceMem (st₁.idx + 1) w := by
  obtain ⟨_, hstep_le, hrem, hle_rem, hskip, _⟩ := greedy_succ_spec hw0 hw1 j h0 h1
  have hn_gt : st₀.idx + 1 < st₁.idx := by
    refine lt_of_le_of_ne hstep_le (fun heq ↦ ?_)
    rw [← heq] at hle_rem
    linarith
  have hlt_sub : st₀.rem < nestedBraceMem (st₁.idx - 1) w :=
    hskip (st₁.idx - 1) (by omega) (by omega) (by omega)
  refine ⟨by omega, ?_⟩
  rw [hrem]
  exact greedy_gap_general hw0 hw1 hlt_sub

private lemma greedy_neg_le_two_gap {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (st : ℕ → GreedyStep) (hst : ∀ j : ℕ, greedyStage w j = some (st j)) :
    ∀ j : ℕ, (st j).idx ≤ -2 → (st j).rem < nestedBraceMem ((st j).idx + 1) w := by
  intro j
  induction j with
  | zero =>
      intro hj
      obtain ⟨_, hrem0, hskip⟩ := greedy_zero_spec hw0 hw1 (hst 0)
      rw [hrem0]
      exact greedy_gap_general hw0 hw1 (hskip ((st 0).idx - 1) (by omega) (by omega))
  | succ j' ih =>
      intro hj
      obtain ⟨_, hstep_le, hrem', hle_rem, hskip, _⟩ :=
        greedy_succ_spec hw0 hw1 j' (hst j') (hst (j' + 1))
      have hprev_le : (st j').idx ≤ -2 := by omega
      have hih := ih hprev_le
      have hn_gt : (st j').idx + 1 < (st (j' + 1)).idx := by
        refine lt_of_le_of_ne hstep_le (fun heq ↦ ?_)
        rw [← heq] at hle_rem
        linarith
      rw [hrem']
      exact greedy_gap_general hw0 hw1
        (hskip ((st (j' + 1)).idx - 1) (by omega) (by omega) (by omega))

private lemma nestedBraceMem_neg_one_lt_sum_four {w : ℝ} (h0 : 0 < w) (h1 : w < 1) :
    nestedBraceMem (-1) w <
      nestedBraceMem 1 w + nestedBraceMem 2 w + nestedBraceMem 3 w + nestedBraceMem 4 w := by
  have hc : (693 / 1000 : ℝ) < Real.log 2 := log_two_gt_693
  have hstep : ∀ k : ℤ, (693 / 1000 : ℝ) * nestedBraceMem k w ≤ nestedBraceMem (k + 1) w := by
    intro k
    rw [nestedBraceMem_succ (le_of_lt h0)]
    have hk := nestedBraceMem_pos (k := k) h0 h1
    nlinarith [expTwoSubOne_ge_log2_mul (nestedBraceMem k w), hk.1]
  have hu : ∀ n : ℕ, (693 / 1000 : ℝ) ^ (n + 1) * nestedBraceMem (-1) w ≤ nestedBraceMem n w := by
    intro n
    induction n with
    | zero => simpa using hstep (-1)
    | succ n ih =>
        have h := hstep n
        have heq : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by omega
        rw [heq] at h
        have hpow : (693 / 1000 : ℝ) ^ (n + 2) * nestedBraceMem (-1) w =
            (693 / 1000 : ℝ) * ((693 / 1000 : ℝ) ^ (n + 1) * nestedBraceMem (-1) w) := by ring
        nlinarith [hpow]
  have hu1 := hu 1; have hu2 := hu 2; have hu3 := hu 3; have hu4 := hu 4
  norm_num only at hu1 hu2 hu3 hu4
  have hpos : 0 < nestedBraceMem (-1) w := (nestedBraceMem_pos (k := -1) h0 h1).1
  nlinarith

private lemma greedy_exists_gap_pos {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (st : ℕ → GreedyStep) (hst : ∀ j : ℕ, greedyStage w j = some (st j)) :
    ∃ j : ℕ, 1 ≤ (st j).idx ∧ (st j).rem < nestedBraceMem ((st j).idx + 1) w := by
  classical
  have hex_pos : ∃ j : ℕ, 1 ≤ (st j).idx := by
    let j := (1 - (st 0).idx).toNat + 1
    have hle := greedyStage_idx_mono_le hw0 hw1 (Nat.zero_le j) (hst 0) (hst j)
    exact ⟨j, by omega⟩
  let j₀ := Nat.find hex_pos
  have hj₀ : 1 ≤ (st j₀).idx := Nat.find_spec hex_pos
  have hmin_j₀ : ∀ i : ℕ, i < j₀ → (st i).idx ≤ -1 := by
    intro i hi
    have hnot : ¬ (1 ≤ (st i).idx) := Nat.find_min hex_pos hi
    have hne0 : (st i).idx ≠ 0 := (greedyStage_inv hw0 hw1 i (st i) (hst i)).1
    omega
  generalize hj₀_def : j₀ = m at hj₀ hmin_j₀
  by_cases hge2 : 2 ≤ (st m).idx
  · refine ⟨m, hj₀, ?_⟩
    cases m with
    | zero =>
        obtain ⟨_, hrem0, hskip⟩ := greedy_zero_spec hw0 hw1 (hst 0)
        rw [hrem0]
        exact greedy_gap_general hw0 hw1 (hskip ((st 0).idx - 1) (by omega) (by omega))
    | succ j' =>
        have hprev_idx : (st j').idx ≤ -1 := hmin_j₀ j' (by omega)
        obtain ⟨_, _, hrem', _, hskip, _⟩ := greedy_succ_spec hw0 hw1 j' (hst j') (hst (j' + 1))
        rw [hrem']
        exact greedy_gap_general hw0 hw1
          (hskip ((st (j' + 1)).idx - 1) (by omega) (by omega) (by omega))
  · have hidx1 : (st m).idx = 1 := by omega
    cases m with
    | zero =>
        obtain ⟨_, hrem0, hskip⟩ := greedy_zero_spec hw0 hw1 (hst 0)
        refine ⟨0, by omega, ?_⟩
        rw [hrem0, hidx1]
        have h2 : (1 : ℤ) + 1 = 2 := by norm_num
        rw [h2]
        exact greedy_gap_at_one hw0 hw1 (hskip (-1) (by omega) (by omega))
    | succ j' =>
        have hprev_le1 : (st j').idx ≤ -1 := hmin_j₀ j' (by omega)
        obtain ⟨_, _, hr1', hle1_rem, hskip0, _⟩ :=
          greedy_succ_spec hw0 hw1 j' (hst j') (hst (j' + 1))
        rw [hidx1] at hle1_rem hr1'
        have hnot_neg1 : (st j').idx ≠ -1 := by
          intro hneg1
          have hlt1 : (st j').rem < nestedBraceMem 1 w := by
            generalize hj'_def : j' = p at hneg1 hprev_le1
            cases p with
            | zero =>
                obtain ⟨_, hrem0, hskip_z⟩ := greedy_zero_spec hw0 hw1 (hst 0)
                rw [hrem0, hneg1]
                exact greedy_gap_at_neg_one hw0 hw1 (hskip_z (-2) (by omega) (by omega))
            | succ j'' =>
                obtain ⟨_, hstep_le'', hrem'', hle_neg1, hskip'', _⟩ :=
                  greedy_succ_spec hw0 hw1 j'' (hst j'') (hst (j'' + 1))
                have hle2 : (st j'').idx ≤ -2 := by omega
                have hne_neg2 : (st j'').idx ≠ -2 := by
                  intro heq2
                  have hgap2 := greedy_neg_le_two_gap hw0 hw1 st hst j'' hle2
                  rw [heq2] at hgap2
                  have h1eq : (-2 : ℤ) + 1 = -1 := by norm_num
                  rw [h1eq] at hgap2
                  rw [hneg1] at hle_neg1
                  linarith
                have hskip2 := hskip'' (-2) (by omega) (by omega) (by omega)
                rw [hrem'', hneg1]
                exact greedy_gap_at_neg_one hw0 hw1 hskip2
          linarith
        have hprev_le2 : (st j').idx ≤ -2 := by omega
        have hlt_neg1 : (st j').rem < nestedBraceMem (-1) w :=
          hskip0 (-1) (by omega) (by omega) (by omega)
        by_cases hgap0 : (st (j' + 1)).rem < nestedBraceMem ((st (j' + 1)).idx + 1) w
        · exact ⟨j' + 1, by omega, hgap0⟩
        · push Not at hgap0
          have h2eq : (st (j' + 1)).idx + 1 = 2 := by omega
          rw [h2eq] at hgap0
          obtain ⟨_, hstep2, hr2', _, _, hmin1⟩ :=
            greedy_succ_spec hw0 hw1 (j' + 1) (hst (j' + 1)) (hst (j' + 2))
          have hidx2 : (st (j' + 2)).idx = 2 := by
            have hle2 := hmin1 2 (by omega) (by omega) hgap0; omega
          by_cases hgap1 : (st (j' + 2)).rem < nestedBraceMem ((st (j' + 2)).idx + 1) w
          · exact ⟨j' + 2, by omega, hgap1⟩
          · push Not at hgap1
            have h3eq : (st (j' + 2)).idx + 1 = 3 := by omega
            rw [h3eq] at hgap1
            obtain ⟨_, hstep3, hr3', _, _, hmin2⟩ :=
              greedy_succ_spec hw0 hw1 (j' + 2) (hst (j' + 2)) (hst (j' + 3))
            have hidx3 : (st (j' + 3)).idx = 3 := by
              have hle3 := hmin2 3 (by omega) (by omega) hgap1; omega
            by_cases hgap2 : (st (j' + 3)).rem < nestedBraceMem ((st (j' + 3)).idx + 1) w
            · exact ⟨j' + 3, by omega, hgap2⟩
            · push Not at hgap2
              have h4eq : (st (j' + 3)).idx + 1 = 4 := by omega
              rw [h4eq] at hgap2
              obtain ⟨_, hstep4, hr4', _, _, hmin3⟩ :=
                greedy_succ_spec hw0 hw1 (j' + 3) (hst (j' + 3)) (hst (j' + 4))
              have hidx4 : (st (j' + 4)).idx = 4 := by
                have hle4 := hmin3 4 (by omega) (by omega) hgap2; omega
              rw [hidx2] at hr2'; rw [hidx3] at hr3'; rw [hidx4] at hr4'
              have hr4_nonneg : 0 ≤ (st (j' + 4)).rem :=
                (greedyStage_inv hw0 hw1 (j' + 4) (st (j' + 4)) (hst (j' + 4))).2
              have hsum4 := nestedBraceMem_neg_one_lt_sum_four hw0 hw1
              linarith

/-- Greedy inverse binary sequence $\mathbf{a}$ for $w \in (0, 1]$ (Theorem 3(b)):
returns `BinarySeq.trivial` when $w = 1$, and for $0 < w < 1$ iteratively selects at stage $j$
the least $n_j \in \mathbb{Z} \setminus \{0\}$ with $n_j > n_{j-1}$ and $u_{n_j}(w) \le R_{j-1}$
while $R_{j-1} > 0$, setting $m^* = \min(0, n_0)$ and $a_k = 1$ iff $k = 0$ or $k = n_j$ for
some active stage $j$. -/
noncomputable def greedyBinarySeq (w : I) (hw : 0 < (w : ℝ)) : BinarySeq := by
  classical
  exact if hw1 : (w : ℝ) = 1 then
    BinarySeq.trivial
  else
    { mStar := min 0 (greedyInitIndex (w : ℝ))
      mStar_le_zero := min_le_left 0 _
      coeff := fun k ↦
        decide (k = 0 ∨
          ∃ (j : ℕ) (st : GreedyStep), greedyStage (w : ℝ) j = some st ∧ st.idx = k)
      coeff_mStar := by
        simp only [decide_eq_true_eq]
        rcases min_cases (0 : ℤ) (greedyInitIndex (w : ℝ)) with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact Or.inl hm
        · exact Or.inr ⟨0, _, rfl, hm.symm⟩
      coeff_zero := by simp
      coeff_of_lt := by
        intro k hk
        simp only [decide_eq_false_iff_not, not_or]
        have hw_lt : (w : ℝ) < 1 := lt_of_le_of_ne w.2.2 hw1
        refine ⟨by omega, ?_⟩
        rintro ⟨j, st, hst, rfl⟩
        obtain ⟨st₀, hst₀⟩ := greedyStage_le_some (Nat.zero_le j) hst
        have hle := greedyStage_idx_mono_le hw hw_lt (Nat.zero_le j) hst₀ hst
        have hinit : st₀.idx = greedyInitIndex (w : ℝ) := by
          rw [greedyStage_zero, Option.some.injEq] at hst₀
          exact (congrArg GreedyStep.idx hst₀).symm
        omega }

/-- **Theorem 3(b) (constructive form)**: for every $w \in (0, 1]$, the greedy binary sequence
`greedyBinarySeq w hw` has a convergent cardinality series summing to $1$ at $t = w$. -/
theorem cardSeries_greedyBinarySeq (w : I) (hw : 0 < (w : ℝ)) :
    Summable (fun k : ℤ ↦
      if (greedyBinarySeq w hw).coeff k then nestedBraceMem k (w : ℝ) else 0) ∧
      cardSeries (greedyBinarySeq w hw) (w : ℝ) = 1 := by
  classical
  by_cases hw1 : (w : ℝ) = 1
  · have hseq : greedyBinarySeq w hw = BinarySeq.trivial := by
      simp only [greedyBinarySeq, hw1, ↓reduceDIte]
    rw [hseq]
    refine ⟨?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := BinarySeq.isFinite_trivial.toFinset) fun k hk ↦ ?_
      simp [coeff_eq_false_of_not_mem_toFinset BinarySeq.isFinite_trivial hk]
    · rw [cardSeries_trivial, hw1]
  · have hw_lt : (w : ℝ) < 1 := lt_of_le_of_ne w.2.2 hw1
    have hcoeff_iff : ∀ k : ℤ, (greedyBinarySeq w hw).coeff k = true ↔
        k = 0 ∨ ∃ (j : ℕ) (st : GreedyStep), greedyStage (w : ℝ) j = some st ∧ st.idx = k := by
      intro k
      simp only [greedyBinarySeq, hw1, ↓reduceDIte, decide_eq_true_eq]
    refine ⟨cardSeries_summable_of_lt_one _ (le_of_lt hw) hw_lt, ?_⟩
    have hinj_stage : ∀ {i j : ℕ} {sti stj : GreedyStep},
        greedyStage (w : ℝ) i = some sti → greedyStage (w : ℝ) j = some stj →
        sti.idx = stj.idx → i = j := by
      intro i j sti stj hsti hstj heq
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hle := greedyStage_idx_mono_le hw hw_lt (le_of_lt hlt) hsti hstj
        have hpos : 1 ≤ ((j - i : ℕ) : ℤ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
        omega
      · rfl
      · have hle := greedyStage_idx_mono_le hw hw_lt (le_of_lt hgt) hstj hsti
        have hpos : 1 ≤ ((i - j : ℕ) : ℤ) := by exact_mod_cast Nat.sub_pos_of_lt hgt
        omega
    by_cases hterm : ∃ (j : ℕ) (st : GreedyStep), greedyStage (w : ℝ) j = some st ∧ st.rem = 0
    · let J := Nat.find hterm
      obtain ⟨stJ, hstJ, hremJ⟩ := Nat.find_spec hterm
      have hnone : ∀ j : ℕ, J < j → greedyStage (w : ℝ) j = none :=
        greedyStage_none_of_rem_zero hstJ hremJ
      let idxAt : ℕ → ℤ := fun j ↦ (greedyStage (w : ℝ) j).elim 0 GreedyStep.idx
      let F : Finset ℤ := (Finset.range (J + 1)).image idxAt
      have hsupp : ∀ k : ℤ, k ∉ insert 0 F →
          (if (greedyBinarySeq w hw).coeff k then nestedBraceMem k (w : ℝ) else 0) = 0 := by
        intro k hk
        simp only [F, Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or, not_exists,
          not_and] at hk
        have hfalse : (greedyBinarySeq w hw).coeff k = false := by
          by_contra htrue
          simp only [Bool.not_eq_false] at htrue
          rcases (hcoeff_iff k).mp htrue with rfl | ⟨j, s, hs, rfl⟩
          · exact hk.1 rfl
          · have hjJ : j ≤ J := by
              by_contra hgt; push Not at hgt; rw [hnone j hgt] at hs; simp at hs
            exact hk.2 j (Nat.lt_succ_of_le hjJ) (by simp [idxAt, hs])
        simp [hfalse]
      have hinj : Set.InjOn idxAt (Finset.range (J + 1)) := by
        intro i hi j hj heq
        simp only [Finset.coe_range, Set.mem_Iio] at hi hj
        obtain ⟨sti, hsti⟩ := greedyStage_le_some (Nat.le_of_lt_succ hi) hstJ
        obtain ⟨stj, hstj⟩ := greedyStage_le_some (Nat.le_of_lt_succ hj) hstJ
        simp only [idxAt, hsti, hstj, Option.elim_some] at heq
        exact hinj_stage hsti hstj heq
      have h0notF : (0 : ℤ) ∉ F := by
        simp only [F, Finset.mem_image, Finset.mem_range, not_exists, not_and]
        intro j hj heq
        obtain ⟨stj, hstj⟩ := greedyStage_le_some (Nat.le_of_lt_succ hj) hstJ
        simp only [idxAt, hstj, Option.elim_some] at heq
        exact (greedyStage_inv hw hw_lt j stj hstj).1 heq
      rw [cardSeries_def, tsum_eq_sum hsupp, Finset.sum_insert h0notF, Finset.sum_image hinj]
      have h0coeff : (greedyBinarySeq w hw).coeff 0 = true := (greedyBinarySeq w hw).coeff_zero
      simp only [h0coeff, ↓reduceIte, nestedBraceMem_zero]
      have hsum_eq :
          (∑ x ∈ Finset.range (J + 1),
            if (greedyBinarySeq w hw).coeff (idxAt x) then
              nestedBraceMem (idxAt x) (w : ℝ)
            else 0) =
          ∑ x ∈ Finset.range (J + 1),
            match greedyStage (w : ℝ) x with
            | some s => nestedBraceMem s.idx (w : ℝ)
            | none => 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨stj, hstj⟩ := greedyStage_le_some (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hstJ
        have hcoeff_j : (greedyBinarySeq w hw).coeff stj.idx = true :=
          (hcoeff_iff _).mpr (Or.inr ⟨j, stj, hstj, rfl⟩)
        simp [idxAt, hstj, hcoeff_j]
      rw [hsum_eq, greedyStage_partial_sum hw hw_lt J stJ hstJ, hremJ]
      ring
    · push Not at hterm
      have hex : ∀ j : ℕ, ∃ st : GreedyStep, greedyStage (w : ℝ) j = some st := by
        intro j
        induction j with
        | zero => exact ⟨_, rfl⟩
        | succ j ih =>
            obtain ⟨st, hst⟩ := ih
            have hrem_pos : 0 < st.rem := lt_of_le_of_ne
              (greedyStage_inv hw hw_lt j st hst).2 (Ne.symm (hterm j st hst))
            refine ⟨⟨greedyNextIndex (w : ℝ) st,
              st.rem - nestedBraceMem (greedyNextIndex (w : ℝ) st) (w : ℝ)⟩, ?_⟩
            rw [greedyStage_succ, hst]; simp [hrem_pos]
      choose st hst using hex
      have hrem_pos : ∀ j : ℕ, 0 < (st j).rem := fun j ↦
        lt_of_le_of_ne (greedyStage_inv hw hw_lt j (st j) (hst j)).2
          (Ne.symm (hterm j (st j) (hst j)))
      have hrem_tendsto : Filter.Tendsto (fun j : ℕ ↦ (st j).rem) Filter.atTop (nhds 0) := by
        let R : ℕ → ℝ := fun j ↦ (st j).rem
        have hR_anti : Antitone R := antitone_nat_of_succ_le fun j ↦ by
          obtain ⟨_, _, hrem_eq⟩ := greedyStage_step_rel hw hw_lt j (hst j) (hst (j + 1))
          have hpos_u : 0 < nestedBraceMem (st (j + 1)).idx (w : ℝ) :=
            (nestedBraceMem_pos hw hw_lt).1
          dsimp only [R]; linarith
        have hR_bdd : BddBelow (Set.range R) :=
          ⟨0, Set.forall_mem_range.mpr fun j ↦ le_of_lt (hrem_pos j)⟩
        let L := ⨅ j : ℕ, R j
        have hR_lim : Filter.Tendsto R Filter.atTop (nhds L) := tendsto_atTop_ciInf hR_anti hR_bdd
        have hL_nonneg : 0 ≤ L := le_ciInf fun j ↦ le_of_lt (hrem_pos j)
        have hL_eq : L = 0 := by
          by_contra hne0
          have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hne0)
          obtain ⟨j₁, hj₁_idx, hj₁_gap⟩ := greedy_exists_gap_pos hw hw_lt st hst
          have hprop : ∀ d : ℕ, 1 ≤ (st (j₁ + d)).idx ∧
              (st (j₁ + d)).rem < nestedBraceMem ((st (j₁ + d)).idx + 1) (w : ℝ) := by
            intro d
            induction d with
            | zero => simpa using ⟨hj₁_idx, hj₁_gap⟩
            | succ d ih =>
                have heq : j₁ + (d + 1) = (j₁ + d) + 1 := by omega
                rw [heq]
                exact greedy_gap_step_pos hw hw_lt (j₁ + d) (hst (j₁ + d))
                  (hst ((j₁ + d) + 1)) ih.1 ih.2
          have hL_le : ∀ d : ℕ, L ≤ nestedBraceMem ((st (j₁ + d)).idx + 1) (w : ℝ) :=
            fun d ↦ le_trans (ciInf_le hR_bdd (j₁ + d)) (le_of_lt (hprop d).2)
          have hidx_lim : Filter.Tendsto (fun d : ℕ ↦ (st (j₁ + d)).idx + 1)
              Filter.atTop Filter.atTop := by
            rw [Filter.tendsto_atTop_atTop]
            refine fun b ↦ ⟨(b - (st j₁).idx).toNat + 1, fun d hd ↦ ?_⟩
            have hle := greedyStage_idx_mono_le hw hw_lt (Nat.le_add_right j₁ d)
              (hst j₁) (hst (j₁ + d))
            have hsub : j₁ + d - j₁ = d := Nat.add_sub_cancel_left j₁ d
            rw [hsub] at hle; omega
          have hu_lim : Filter.Tendsto
              (fun d : ℕ ↦ nestedBraceMem ((st (j₁ + d)).idx + 1) (w : ℝ))
              Filter.atTop (nhds 0) :=
            (tendsto_nestedBraceMem_atTop hw hw_lt).comp hidx_lim
          have hL_le0 : L ≤ 0 := ge_of_tendsto' hu_lim hL_le
          linarith
        simpa [R, hL_eq] using hR_lim
      have hpart_tendsto : Filter.Tendsto
          (fun n : ℕ ↦ ∑ j ∈ Finset.range n, nestedBraceMem ((st j).idx) (w : ℝ))
          Filter.atTop (nhds (1 - (w : ℝ))) := by
        rw [← Filter.tendsto_add_atTop_iff_nat 1]
        have heq : (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), nestedBraceMem ((st j).idx) (w : ℝ)) =
            fun n : ℕ ↦ (1 - (w : ℝ)) - (st n).rem := by
          ext n
          have h := greedyStage_partial_sum hw hw_lt n (st n) (hst n)
          have hsum : (∑ i ∈ Finset.range (n + 1),
              match greedyStage (w : ℝ) i with
              | some s => nestedBraceMem s.idx (w : ℝ)
              | none => 0) =
              ∑ j ∈ Finset.range (n + 1), nestedBraceMem ((st j).idx) (w : ℝ) :=
            Finset.sum_congr rfl fun i _ ↦ by simp [hst i]
          linarith
        rw [heq]; simpa using tendsto_const_nhds.sub hrem_tendsto
      have hhasSum_nat : HasSum (fun j : ℕ ↦ nestedBraceMem ((st j).idx) (w : ℝ)) (1 - (w : ℝ)) :=
        (hasSum_iff_tendsto_nat_of_nonneg
          (fun j ↦ le_of_lt (nestedBraceMem_pos hw hw_lt).1) (1 - (w : ℝ))).mpr hpart_tendsto
      have hinj_idx : Function.Injective (fun j : ℕ ↦ (st j).idx) :=
        fun i j heq ↦ hinj_stage (hst i) (hst j) heq
      let f_zero : ℤ → ℝ := fun k ↦ if k = 0 then (w : ℝ) else 0
      let f_pos : ℤ → ℝ := fun k ↦
        if k ≠ 0 ∧ (greedyBinarySeq w hw).coeff k then nestedBraceMem k (w : ℝ) else 0
      have hhas_zero : HasSum f_zero (w : ℝ) :=
        hasSum_single 0 fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk
      have hhas_pos_nat : HasSum (f_pos ∘ fun j : ℕ ↦ (st j).idx) (1 - (w : ℝ)) := by
        refine hhasSum_nat.congr fun s ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hne0 : (st j).idx ≠ 0 := (greedyStage_inv hw hw_lt j (st j) (hst j)).1
        have hcoeff_j : (greedyBinarySeq w hw).coeff (st j).idx = true :=
          (hcoeff_iff _).mpr (Or.inr ⟨j, st j, hst j, rfl⟩)
        dsimp [Function.comp_apply, f_pos]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd ⟨hne0, hcoeff_j⟩ h).symm
      have hhas_pos : HasSum f_pos (1 - (w : ℝ)) := by
        refine (hinj_idx.hasSum_iff ?_).mp hhas_pos_nat
        intro k hk
        simp only [Set.mem_range, not_exists] at hk
        by_cases hk0 : k = 0
        · subst hk0; simp [f_pos]
        · have hfalse : (greedyBinarySeq w hw).coeff k = false := by
            by_contra htrue
            simp only [Bool.not_eq_false] at htrue
            rcases (hcoeff_iff k).mp htrue with rfl | ⟨j, s, hs, rfl⟩
            · exact hk0 rfl
            · exact hk j (by simp [Option.some.inj ((hst j).symm.trans hs)])
          simp [f_pos, hfalse]
      have hsplit : (fun k : ℤ ↦
          if (greedyBinarySeq w hw).coeff k then nestedBraceMem k (w : ℝ) else 0) =
          fun k : ℤ ↦ f_zero k + f_pos k := by
        ext k
        by_cases hk0 : k = 0
        · subst hk0; simp [f_zero, f_pos, (greedyBinarySeq w hw).coeff_zero]
        · simp [f_zero, f_pos, hk0]
      rw [cardSeries_def, hsplit, (hhas_zero.add hhas_pos).tsum_eq]
      ring

/-- **Theorem 3(b)**: for every $w \in (0, 1]$, there exists a binary sequence `a` whose
scalar-cardinality series converges to $1$ at $t = w$. -/
theorem exists_binarySeq_cardSeries_eq_one (w : I) (hw : 0 < (w : ℝ)) :
    ∃ a : BinarySeq,
      Summable (fun k : ℤ ↦ if a.coeff k then nestedBraceMem k (w : ℝ) else 0) ∧
        cardSeries a (w : ℝ) = 1 :=
  ⟨greedyBinarySeq w hw, cardSeries_greedyBinarySeq w hw⟩

end Theorem3PartB

end Papers.arxiv_2404_11629
