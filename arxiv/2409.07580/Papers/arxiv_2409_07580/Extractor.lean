module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surendra Ghentiyala, Venkatesan Guruswami,
   "New constructions of pseudorandom codes", arXiv:2409.07580,
   https://arxiv.org/abs/2409.07580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07580.PRCDefs
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `(ε, δ)`-Biased Sets and `L₂`-Extractors (Appendix A.1–A.4)

This module formalizes the `(ε, δ)`-biased set and `(k, ℓ)`-`L₂`-extractor definitions and
Lemmas A.3–A.4 (`lem: ts-lem1`, `lem: ts-lem2`, `appendix.tex:3-21`) of Ghentiyala and Guruswami,
*New constructions of pseudorandom codes* (`arXiv:2409.07580`).

## Main definitions

* `Papers.arxiv_2409_07580.boolInnerProd`, `paritySign`: mod-2 inner product and `±1` character.
* `Papers.arxiv_2409_07580.IsEpsDeltaBiased`: `(ε, δ)`-biased subsets of `{0, 1}^n`
  (`appendix.tex:3-5`).
* `Papers.arxiv_2409_07580.avgL1Norm`, `avgL2Norm`, `avgInner`, `IsL2Extractor`:
  `(k, ℓ)`-`L₂`-extractors with error `2^{-r}` (`appendix.tex:7-11`).

## Main results

* `sphere_isEpsDeltaBiased` (`lem: ts-lem1`, `appendix.tex:13-16`): the Hamming sphere `S_{ℓ, n}`
  is `(ℓ^{-c ℓ}, 2^{-c n / ℓ^{0.01}})`-biased for every `1 ≤ ℓ ≤ n^{0.9}`.
* `l2Extractor_of_epsDeltaBiased` & `l2Extractor_transpose_of_epsDeltaBiased` (`lem: ts-lem2`,
  `appendix.tex:18-21`): both the forward matrix `T × {0, 1}^n` and the transpose matrix
  `{0, 1}^n × T` of an `(ε, δ)`-biased set are `L₂`-extractors with optimal `(k, ℓ, r)` trade-off.
-/

public section

namespace Papers.arxiv_2409_07580

open MeasureTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Binary inner product, `±1` parity characters, and hypergeometric expectation -/

/-- Mod-2 inner product `a · x` of two binary vectors `a, x : Fin n → Bool`. -/
@[expose]
def boolInnerProd {n : ℕ} (a x : Fin n → Bool) : Bool :=
  subsetParity (Finset.univ.filter fun i => a i = true) x

theorem boolInnerProd_eq_subsetParity {n : ℕ} (a x : Fin n → Bool) :
    boolInnerProd a x = subsetParity (Finset.univ.filter fun i => a i = true) x :=
  rfl

/-- Sign character `(-1)^b ∈ {-1, 1}` of a boolean `b`. -/
@[expose]
def paritySign (b : Bool) : ℝ :=
  if b then -1 else 1

@[simp]
theorem paritySign_true : paritySign true = -1 :=
  rfl

@[simp]
theorem paritySign_false : paritySign false = 1 :=
  rfl

@[simp]
theorem abs_paritySign (b : Bool) : |paritySign b| = 1 := by
  cases b <;> norm_num [paritySign]

/-- `paritySign` turns `xor` into multiplication. -/
theorem paritySign_xor (a b : Bool) : paritySign (xor a b) = paritySign a * paritySign b := by
  cases a <;> cases b <;> norm_num [paritySign]

/-- `boolInnerProd` is symmetric. -/
theorem boolInnerProd_comm {n : ℕ} (a x : Fin n → Bool) :
    boolInnerProd a x = boolInnerProd x a := by
  simp only [boolInnerProd, subsetParity_eq_decide, subsetWeight_eq_card_filter]
  congr 3
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

/-- `boolInnerProd` is linear in its second argument with respect to bitwise `xor`. -/
theorem boolInnerProd_xor_right {n : ℕ} (a x y : Fin n → Bool) :
    boolInnerProd a (fun i => xor (x i) (y i)) = xor (boolInnerProd a x) (boolInnerProd a y) := by
  have hodd_succ : ∀ k : ℕ, decide (Odd (k + 1)) = !(decide (Odd k)) := fun k => by
    by_cases h : Odd k <;> simp [Nat.odd_add, h]
  have hxor_not : ∀ b1 b2 : Bool,
      ((!(xor b1 b2)) = xor b1 (!b2)) ∧ ((!(xor b1 b2)) = xor (!b1) b2) ∧
        (xor b1 b2 = xor (!b1) (!b2)) := by
    decide
  have hsub : ∀ S : Finset (Fin n),
      subsetParity S (fun i => xor (x i) (y i)) = xor (subsetParity S x) (subsetParity S y) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      have hnot : ∀ z : Fin n → Bool, i ∉ S.filter fun j => z j = true := fun z h =>
        hi (Finset.mem_filter.mp h).1
      have hcard : ∀ z : Fin n → Bool,
          subsetWeight (insert i S) z =
            if z i = true then subsetWeight S z + 1 else subsetWeight S z := fun z => by
        rw [subsetWeight_eq_card_filter, subsetWeight_eq_card_filter, Finset.filter_insert]
        split_ifs with h
        · exact Finset.card_insert_of_notMem (hnot z)
        · rfl
      simp only [subsetParity_eq_decide] at ih ⊢
      cases hx : x i <;> cases hy : y i <;>
        simp only [hcard, hx, hy, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hodd_succ, ih]
      · exact (hxor_not _ _).1
      · exact (hxor_not _ _).2.1
      · exact (hxor_not _ _).2.2
  exact hsub _

/-- `boolInnerProd` is linear in its first argument with respect to bitwise `xor`. -/
theorem boolInnerProd_xor_left {n : ℕ} (a b x : Fin n → Bool) :
    boolInnerProd (fun i => xor (a i) (b i)) x = xor (boolInnerProd a x) (boolInnerProd b x) := by
  rw [boolInnerProd_comm, boolInnerProd_xor_right, boolInnerProd_comm x a, boolInnerProd_comm x b]

/-- Symmetry of `hypergeometricParityBias n m t` in `(m, t)` for `m ≤ n` and `t ≤ n`. -/
theorem hypergeometricParityBias_symm {n m t : ℕ} (hm : m ≤ n) (ht : t ≤ n) :
    hypergeometricParityBias n m t = hypergeometricParityBias n t m := by
  have hwt : ∀ k : ℕ, hypergeometricWeight n m t k = hypergeometricWeight n t m k := by
    intro k
    by_cases hkt : k ≤ t
    · by_cases hkm : k ≤ m
      · rw [hypergeometricWeight_of_le hkt, hypergeometricWeight_of_le hkm]
        have hNt_ne : (n.choose t : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos ht).ne'
        have hNt_top : (n.choose t : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        have hNm_ne : (n.choose m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
        have hNm_top : (n.choose m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        rw [ENNReal.div_eq_div_iff hNm_ne hNm_top hNt_ne hNt_top]
        by_cases hmt : m + t ≤ n + k
        · have h1 : m - k ≤ n - t := by omega
          have h2 : t - k ≤ n - m := by omega
          have h3 : n - t - (m - k) = n - m - (t - k) := by omega
          let F := k.factorial * (m - k).factorial * (t - k).factorial *
            (n - m - (t - k)).factorial * m.factorial * (n - m).factorial *
            t.factorial * (n - t).factorial
          have hFpos : 0 < F := by positivity
          have hnat : n.choose m * (m.choose k * (n - m).choose (t - k)) =
              n.choose t * (t.choose k * (n - t).choose (m - k)) := by
            apply Nat.eq_of_mul_eq_mul_right hFpos
            have e1 := Nat.choose_mul_factorial_mul_factorial hkm
            have e2 := Nat.choose_mul_factorial_mul_factorial h2
            have e3 := Nat.choose_mul_factorial_mul_factorial hm
            have e4 := Nat.choose_mul_factorial_mul_factorial hkt
            have e5 := Nat.choose_mul_factorial_mul_factorial h1
            have e6 := Nat.choose_mul_factorial_mul_factorial ht
            rw [h3] at e5
            calc n.choose m * (m.choose k * (n - m).choose (t - k)) * F
                = (m.choose k * k.factorial * (m - k).factorial) *
                  ((n - m).choose (t - k) * (t - k).factorial * (n - m - (t - k)).factorial) *
                  (n.choose m * m.factorial * (n - m).factorial) *
                  (t.factorial * (n - t).factorial) := by dsimp only [F]; ring
              _ = m.factorial * (n - m).factorial * n.factorial *
                    (t.factorial * (n - t).factorial) := by rw [e1, e2, e3]
              _ = t.factorial * (n - t).factorial * n.factorial *
                    (m.factorial * (n - m).factorial) := by ring
              _ = (t.choose k * k.factorial * (t - k).factorial) *
                  ((n - t).choose (m - k) * (m - k).factorial * (n - m - (t - k)).factorial) *
                  (n.choose t * t.factorial * (n - t).factorial) *
                  (m.factorial * (n - m).factorial) := by rw [e4, e5, e6]
              _ = n.choose t * (t.choose k * (n - t).choose (m - k)) * F := by dsimp only [F]; ring
          exact_mod_cast hnat
        · have g1 : n - m < t - k := by omega
          have g2 : n - t < m - k := by omega
          rw [Nat.choose_eq_zero_of_lt g1, Nat.choose_eq_zero_of_lt g2]; simp
      · rw [hypergeometricWeight_of_le hkt, hypergeometricWeight_of_not_le hkm,
          Nat.choose_eq_zero_of_lt (by omega)]; simp
    · by_cases hkm : k ≤ m
      · rw [hypergeometricWeight_of_not_le hkt, hypergeometricWeight_of_le hkm,
          Nat.choose_eq_zero_of_lt (by omega)]; simp
      · rw [hypergeometricWeight_of_not_le hkt, hypergeometricWeight_of_not_le hkm]
  rw [hypergeometricParityBias_eq_sum, hypergeometricParityBias_eq_sum]
  have heq : ∀ N : ℕ, t ≤ N → m ≤ N →
      ∑ k ∈ Finset.range (t + 1), (-1 : ℝ) ^ k * (hypergeometricWeight n m t k).toReal =
        ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * (hypergeometricWeight n m t k).toReal := by
    intro N htN _
    refine Finset.sum_subset (fun k hk => by simp only [Finset.mem_range] at hk ⊢; omega) ?_
    intro k _ hnot
    rw [hypergeometricWeight_of_not_le (by simp only [Finset.mem_range] at hnot; omega)]
    simp
  have heq2 : ∀ N : ℕ, m ≤ N →
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (hypergeometricWeight n t m k).toReal =
        ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * (hypergeometricWeight n t m k).toReal := by
    intro N hmN
    refine Finset.sum_subset (fun k hk => by simp only [Finset.mem_range] at hk ⊢; omega) ?_
    intro k _ hnot
    rw [hypergeometricWeight_of_not_le (by simp only [Finset.mem_range] at hnot; omega)]
    simp
  rw [heq (max t m) (le_max_left _ _) (le_max_right _ _), heq2 (max t m) (le_max_right _ _)]
  exact Finset.sum_congr rfl fun k _ => by rw [hwt k]

/-- Exact average of `(-1)^{a · x}` over the Hamming sphere `S_{ℓ, n}` equals
`hypergeometricParityBias n |a| ℓ`. -/
theorem avg_paritySign_hammingSphere {n ℓ : ℕ} (hℓ : ℓ ≤ n) (a : Fin n → Bool) :
    (∑ x ∈ hammingSphere ℓ n, paritySign (boolInnerProd a x)) / ((hammingSphere ℓ n).card : ℝ) =
      hypergeometricParityBias n (hammingWeight a) ℓ := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i => a i = true
  have hScard : S.card = hammingWeight a := (hammingWeight_eq_card_filter a).symm
  have hprob := hypergeometricSphere_parity_prob hℓ S
  rw [hScard, hypergeometricParityBias_symm hℓ (hammingWeight_le a)] at hprob
  have hNpos : (0 : ℝ) < (hammingSphere ℓ n).card := by
    exact_mod_cast (hammingSphere_nonempty hℓ).card_pos
  have hfalse_eq : (((Cslib.Probability.PMF.uniformOfFinset (hammingSphere ℓ n)
        (hammingSphere_nonempty hℓ)).map (subsetParity S)) false).toReal =
      (((hammingSphere ℓ n).filter fun x => subsetParity S x = false).card : ℝ) /
        ((hammingSphere ℓ n).card : ℝ) := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun x _ => by
      by_cases h : false = subsetParity S x
      · simp only [h, ↓reduceIte]; exact PMF.apply_ne_top _ _
      · simp [h]]
    have h1 : ∀ x : Fin n → Bool,
        (@ite ℝ≥0∞ (false = subsetParity S x) (Classical.propDecidable _)
          (Cslib.Probability.PMF.uniformOfFinset (hammingSphere ℓ n)
            (hammingSphere_nonempty hℓ) x) 0).toReal =
        if x ∈ (hammingSphere ℓ n).filter (fun x => subsetParity S x = false) then
          ((hammingSphere ℓ n).card : ℝ)⁻¹ else 0 := fun x => by
      simp only [Cslib.Probability.PMF.uniformOfFinset_apply, Finset.mem_filter]
      by_cases hx : x ∈ hammingSphere ℓ n <;> by_cases hs : subsetParity S x = false <;>
        simp [hx, hs, Ne.symm, ENNReal.toReal_inv]
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv]
  have hsum_sign : ∑ x ∈ hammingSphere ℓ n, paritySign (boolInnerProd a x) =
      2 * (((hammingSphere ℓ n).filter fun x => subsetParity S x = false).card : ℝ) -
        ((hammingSphere ℓ n).card : ℝ) := by
    have hpart := (Finset.card_filter_add_card_filter_not (s := hammingSphere ℓ n)
      (p := fun x => subsetParity S x = false))
    have hsum1 : ∑ x ∈ hammingSphere ℓ n, paritySign (boolInnerProd a x) =
        ∑ x ∈ hammingSphere ℓ n, (if subsetParity S x = false then (1 : ℝ) else -1) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      change paritySign (subsetParity S x) = _
      cases subsetParity S x <;> simp [paritySign]
    rw [hsum1, ← Finset.sum_filter_add_sum_filter_not (hammingSphere ℓ n)
      (fun x => subsetParity S x = false)]
    have hs1 : ∑ x ∈ (hammingSphere ℓ n).filter (fun x => subsetParity S x = false),
        (if subsetParity S x = false then (1 : ℝ) else -1) =
        ∑ _x ∈ (hammingSphere ℓ n).filter (fun x => subsetParity S x = false), (1 : ℝ) :=
      Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
    have hs2 : ∑ x ∈ (hammingSphere ℓ n).filter (fun x => ¬ subsetParity S x = false),
        (if subsetParity S x = false then (1 : ℝ) else -1) =
        ∑ _x ∈ (hammingSphere ℓ n).filter (fun x => ¬ subsetParity S x = false), (-1 : ℝ) :=
      Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
    rw [hs1, hs2]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
    have hcast : (((hammingSphere ℓ n).filter fun x => subsetParity S x = false).card : ℝ) +
        (((hammingSphere ℓ n).filter fun x => ¬ subsetParity S x = false).card : ℝ) =
        ((hammingSphere ℓ n).card : ℝ) := by exact_mod_cast hpart
    linarith
  rw [hsum_sign, sub_div, mul_div_assoc, div_self hNpos.ne', ← hfalse_eq, hprob]
  ring

/-! ### `(ε, δ)`-biased sets and `(k, ℓ)`-`L₂`-extractors (`appendix.tex:3-11`) -/

/-- **Definition A.1 (`appendix.tex:3-5`)**: a nonempty set `T ⊆ {0, 1}^n` is `(ε, δ)`-biased if
at most `δ * 2^n` vectors `a ∈ {0, 1}^n` satisfy `|E_{x ∈ T}[(-1)^{a · x}]| > ε`. -/
@[expose]
def IsEpsDeltaBiased {n : ℕ} (T : Finset (Fin n → Bool)) (ε δ : ℝ) : Prop :=
  T.Nonempty ∧
  ((Finset.univ.filter fun a : Fin n → Bool =>
    ε < |(∑ x ∈ T, paritySign (boolInnerProd a x)) / (T.card : ℝ)|).card : ℝ) ≤
    δ * (2 : ℝ) ^ n

/-- Uniform-average `L₁` norm `‖f‖₁ = E_{x ← X}[|f(x)|]` (`appendix.tex:10`). -/
@[expose]
noncomputable def avgL1Norm {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x : X, |f x|) / (Fintype.card X : ℝ)

theorem avgL1Norm_eq_div {X : Type*} [Fintype X] (f : X → ℝ) :
    avgL1Norm f = (∑ x : X, |f x|) / (Fintype.card X : ℝ) :=
  rfl

/-- Uniform-average `L₂` norm `‖f‖₂ = (E_{x ← X}[|f(x)|²])^{1/2}` (`appendix.tex:10`). -/
@[expose]
noncomputable def avgL2Norm {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  Real.sqrt ((∑ x : X, (f x) ^ 2) / (Fintype.card X : ℝ))

theorem avgL2Norm_eq_sqrt {X : Type*} [Fintype X] (f : X → ℝ) :
    avgL2Norm f = Real.sqrt ((∑ x : X, (f x) ^ 2) / (Fintype.card X : ℝ)) :=
  rfl

theorem avgL2Norm_sq {X : Type*} [Fintype X] (f : X → ℝ) :
    avgL2Norm f ^ 2 = (∑ x : X, (f x) ^ 2) / (Fintype.card X : ℝ) :=
  Real.sq_sqrt (by positivity)

@[simp]
theorem avgL2Norm_zero {X : Type*} [Fintype X] : avgL2Norm (0 : X → ℝ) = 0 := by
  simp [avgL2Norm]

/-- Uniform-average inner product `⟨g, f⟩ = E_{x ← X}[g(x) f(x)]` (`appendix.tex:10`). -/
@[expose]
noncomputable def avgInner {X : Type*} [Fintype X] (g f : X → ℝ) : ℝ :=
  (∑ x : X, g x * f x) / (Fintype.card X : ℝ)

theorem avgInner_eq_div {X : Type*} [Fintype X] (g f : X → ℝ) :
    avgInner g f = (∑ x : X, g x * f x) / (Fintype.card X : ℝ) :=
  rfl

/-- **Definition A.2 (`appendix.tex:7-11`)**: a `±1`-valued matrix `M : A × X → {-1, 1}` is a
`(k, ℓ)`-`L₂`-extractor with error `2^{-r}` if for every nonnegative `f : X → ℝ` with
`‖f‖₁ > 0` and `‖f‖₂ / ‖f‖₁ ≤ 2^ℓ`, at most `2^{-k} * |A|` rows `a ∈ A` satisfy
`|⟨M_a, f⟩| / ‖f‖₁ ≥ 2^{-r}`. -/
@[expose]
def IsL2Extractor {A X : Type*} [Fintype A] [Fintype X] (M : A → X → ℝ) (k ℓ r : ℝ) : Prop :=
  (∀ a x, M a x = 1 ∨ M a x = -1) ∧
  ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → 0 < avgL1Norm f → avgL2Norm f / avgL1Norm f ≤ (2 : ℝ) ^ ℓ →
    ((Finset.univ.filter fun a : A =>
      (2 : ℝ) ^ (-r) ≤ |avgInner (M a) f| / avgL1Norm f).card : ℝ) ≤
      (2 : ℝ) ^ (-k) * (Fintype.card A : ℝ)

/-! ### Lemma A.3 (`lem: ts-lem1`, `appendix.tex:13-16`): Hamming spheres are `(ε, δ)`-biased -/

private theorem nonconst_sphere_bias_le {n ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ < n)
    (a : Fin n → Bool) (h0 : 0 < hammingWeight a) (h1 : hammingWeight a < n) :
    |(∑ x ∈ hammingSphere ℓ n, paritySign (boolInnerProd a x)) / ((hammingSphere ℓ n).card : ℝ)| ≤
      1 - 2 / ((2 : ℝ) ^ n) := by
  classical
  have hex_t : ∃ i : Fin n, a i = true := by
    have hne : (Finset.univ.filter fun i : Fin n => a i = true).Nonempty :=
      Finset.card_pos.mp ((hammingWeight_eq_card_filter a).symm.trans_gt h0)
    rcases hne with ⟨i, hi⟩
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  have hex_f : ∃ j : Fin n, a j = false := by
    by_contra hall
    push Not at hall
    have hall_t : ∀ j : Fin n, a j = true := fun j => Bool.eq_true_of_not_eq_false (hall j)
    have hw : hammingWeight a = n := by
      rw [hammingWeight_eq_card_filter]
      have : Finset.univ.filter (fun j : Fin n => a j = true) = Finset.univ := by
        ext j; simp [hall_t j]
      rw [this, Finset.card_univ, Fintype.card_fin]
    omega
  rcases hex_t with ⟨i, hi⟩
  rcases hex_f with ⟨j, hj⟩
  have hij : i ≠ j := fun h => by rw [h, hj] at hi; exact Bool.false_ne_true hi
  let rest : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hrest_card : rest.card = n - 2 := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hle_rest : ℓ - 1 ≤ rest.card := by omega
  rcases Finset.exists_subset_card_eq hle_rest with ⟨R, hRsub, hRcard⟩
  have hiR : i ∉ R := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hRsub h)).2).1 rfl
  have hjR : j ∉ R := fun h => (Finset.mem_erase.mp (hRsub h)).1 rfl
  let x₁ : Fin n → Bool := fun k => decide (k ∈ insert i R)
  let x₂ : Fin n → Bool := fun k => decide (k ∈ insert j R)
  have hx₁_mem : x₁ ∈ hammingSphere ℓ n := by
    rw [mem_hammingSphere, hammingWeight_eq_card_filter]
    have hf : (Finset.univ.filter fun k : Fin n => x₁ k = true) = insert i R := by
      ext k; simp [x₁]
    rw [hf, Finset.card_insert_of_notMem hiR, hRcard]; omega
  have hx₂_mem : x₂ ∈ hammingSphere ℓ n := by
    rw [mem_hammingSphere, hammingWeight_eq_card_filter]
    have hf : (Finset.univ.filter fun k : Fin n => x₂ k = true) = insert j R := by
      ext k; simp [x₂]
    rw [hf, Finset.card_insert_of_notMem hjR, hRcard]; omega
  have hx_ne : x₁ ≠ x₂ := fun h => by
    have := congrFun h i
    simp [x₁, x₂, hij, hiR] at this
  have hpar_opp : paritySign (boolInnerProd a x₁) + paritySign (boolInnerProd a x₂) = 0 := by
    have hdiff : ∀ k : Fin n, xor (x₁ k) (x₂ k) = decide (k = i ∨ k = j) := fun k => by
      by_cases hki : k = i
      · subst hki; simp [x₁, x₂, hij, hiR]
      · by_cases hkj : k = j
        · subst hkj; simp [x₁, x₂, hij.symm, hjR]
        · simp [x₁, x₂, hki, hkj]
    have hxor_prod : boolInnerProd a (fun k => xor (x₁ k) (x₂ k)) = true := by
      rw [boolInnerProd_eq_subsetParity, subsetParity_eq_decide, decide_eq_true_eq,
        subsetWeight_eq_card_filter]
      have hf : ((Finset.univ.filter fun k : Fin n => a k = true).filter
          fun k => xor (x₁ k) (x₂ k) = true) = {i} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdiff k, decide_eq_true_eq,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hak, rfl | rfl⟩
          · rfl
          · rw [hj] at hak; exact absurd hak Bool.false_ne_true
        · rintro rfl; exact ⟨hi, Or.inl rfl⟩
      rw [hf, Finset.card_singleton]; exact odd_one
    rw [boolInnerProd_xor_right] at hxor_prod
    cases h1 : boolInnerProd a x₁ <;> cases h2 : boolInnerProd a x₂ <;>
      simp_all [paritySign]
  have hS_ge2 : 2 ≤ (hammingSphere ℓ n).card := by
    have hsub : ({x₁, x₂} : Finset (Fin n → Bool)) ⊆ hammingSphere ℓ n := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({x₁, x₂} : Finset (Fin n → Bool)).card := (Finset.card_pair hx_ne).symm
      _ ≤ (hammingSphere ℓ n).card := Finset.card_le_card hsub
  let rem := ((hammingSphere ℓ n).erase x₁).erase x₂
  have hrem_card : rem.card = (hammingSphere ℓ n).card - 2 := by
    have hx₂' : x₂ ∈ (hammingSphere ℓ n).erase x₁ := Finset.mem_erase.mpr ⟨hx_ne.symm, hx₂_mem⟩
    rw [Finset.card_erase_of_mem hx₂', Finset.card_erase_of_mem hx₁_mem]; omega
  have hsum_eq : ∑ x ∈ hammingSphere ℓ n, paritySign (boolInnerProd a x) =
      ∑ x ∈ rem, paritySign (boolInnerProd a x) := by
    have hx₂' : x₂ ∈ (hammingSphere ℓ n).erase x₁ := Finset.mem_erase.mpr ⟨hx_ne.symm, hx₂_mem⟩
    rw [← Finset.add_sum_erase (hammingSphere ℓ n) _ hx₁_mem,
      ← Finset.add_sum_erase ((hammingSphere ℓ n).erase x₁) _ hx₂']
    linarith
  have habs_rem : |∑ x ∈ rem, paritySign (boolInnerProd a x)| ≤ (rem.card : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    calc ∑ x ∈ rem, |paritySign (boolInnerProd a x)|
        = ∑ _x ∈ rem, (1 : ℝ) := Finset.sum_congr rfl fun x _ => by
            cases boolInnerProd a x <;> simp [paritySign]
      _ = (rem.card : ℝ) := by simp
  have hNpos : (0 : ℝ) < (hammingSphere ℓ n).card := by
    exact_mod_cast (show 0 < (hammingSphere ℓ n).card by omega)
  have hcard_le : ((hammingSphere ℓ n).card : ℝ) ≤ (2 : ℝ) ^ n := by
    have hle : (hammingSphere ℓ n).card ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ _
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
    exact_mod_cast hle
  rw [abs_div, abs_of_pos hNpos, hsum_eq]
  calc |∑ x ∈ rem, paritySign (boolInnerProd a x)| / ((hammingSphere ℓ n).card : ℝ)
      ≤ (rem.card : ℝ) / ((hammingSphere ℓ n).card : ℝ) :=
        div_le_div_of_nonneg_right habs_rem hNpos.le
    _ = 1 - 2 / ((hammingSphere ℓ n).card : ℝ) := by
        rw [hrem_card, Nat.cast_sub hS_ge2, Nat.cast_ofNat]; field_simp
    _ ≤ 1 - 2 / ((2 : ℝ) ^ n) := by
        have hinv : 2 / ((2 : ℝ) ^ n) ≤ 2 / ((hammingSphere ℓ n).card : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hNpos hcard_le
        linarith

/-- **Lemma A.3 (`lem: ts-lem1`, `appendix.tex:13-16`)**:
there exists a universal constant `c > 0` such that for all `n, ℓ : ℕ` with `1 ≤ ℓ` and
`ℓ ≤ n^{0.9}`, the Hamming sphere `S_{ℓ, n}` is `(ℓ^{-c ℓ}, 2^{-c n / ℓ^{0.01}})`-biased. -/
theorem sphere_isEpsDeltaBiased :
    ∃ c : ℝ, 0 < c ∧ ∀ (n ℓ : ℕ), 1 ≤ ℓ → (ℓ : ℝ) ≤ (n : ℝ) ^ (0.9 : ℝ) →
      IsEpsDeltaBiased (hammingSphere ℓ n)
        ((ℓ : ℝ) ^ (-c * (ℓ : ℝ))) ((2 : ℝ) ^ (-c * (n : ℝ) / ((ℓ : ℝ) ^ (0.01 : ℝ)))) := by
  classical
  -- Universal small constant covering both the asymptotic regime `n ≥ 2^40` and finite `n < 2^40`.
  let N0 : ℕ := 2 ^ 40
  let c : ℝ := min (1 / 1000 : ℝ) (1 / (((2 : ℝ) ^ N0) * ((N0 : ℝ) ^ 2)))
  have hc_pos : 0 < c := by positivity
  have hc_small : c ≤ 1 / 1000 := min_le_left _ _
  have hc_fin : c ≤ 1 / (((2 : ℝ) ^ N0) * ((N0 : ℝ) ^ 2)) := min_le_right _ _
  refine ⟨c, hc_pos, fun n ℓ hℓ1 hℓn => ?_⟩
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  have hn_ge1 : 1 ≤ n := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := by omega
    rw [hn0, Nat.cast_zero, Real.zero_rpow (by norm_num)] at hℓn
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_ge1
  have hℓ_le_n : ℓ ≤ n := by
    have hpow : (n : ℝ) ^ (0.9 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_ge1) (by norm_num)
    rw [Real.rpow_one] at hpow
    exact_mod_cast hℓn.trans hpow
  refine ⟨hammingSphere_nonempty hℓ_le_n, ?_⟩
  rcases eq_or_lt_of_le hℓ1 with rfl | hℓ2
  · -- `ℓ = 1`: `1^(-c) = 1`, and every average of `±1` signs has absolute value `≤ 1`.
    have hemp : (Finset.univ.filter fun a : Fin n → Bool =>
        ((1 : ℕ) : ℝ) ^ (-c * ((1 : ℕ) : ℝ)) <
          |(∑ x ∈ hammingSphere 1 n, paritySign (boolInnerProd a x)) /
            ((hammingSphere 1 n).card : ℝ)|) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_one, Real.one_rpow,
        Finset.notMem_empty, iff_false, not_lt]
      have hNpos : (0 : ℝ) < (hammingSphere 1 n).card := by
        exact_mod_cast (hammingSphere_nonempty hℓ_le_n).card_pos
      rw [abs_div, abs_of_pos hNpos, div_le_one hNpos]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      calc ∑ x ∈ hammingSphere 1 n, |paritySign (boolInnerProd a x)|
          = ∑ _x ∈ hammingSphere 1 n, (1 : ℝ) := Finset.sum_congr rfl fun x _ => by
              cases boolInnerProd a x <;> simp [paritySign]
        _ = ((hammingSphere 1 n).card : ℝ) := by simp
    rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  · -- Now `2 ≤ ℓ ≤ n^{0.9}` (hence `3 ≤ n` and `ℓ < n`).
    have hℓ_lt_n : ℓ < n := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) ^ (0.9 : ℝ) := (by exact_mod_cast hℓ2 : (2 : ℝ) ≤ ℓ).trans hℓn
      have hn_gt2 : (2 : ℝ) < (n : ℝ) := by
        by_contra hle; push Not at hle
        have h1 : (n : ℝ) ^ (0.9 : ℝ) ≤ (2 : ℝ) ^ (0.9 : ℝ) :=
          Real.rpow_le_rpow hn_pos.le hle (by norm_num)
        have h2 : (2 : ℝ) ^ (0.9 : ℝ) < (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
        rw [Real.rpow_one] at h2; linarith
      have hstrict : (n : ℝ) ^ (0.9 : ℝ) < (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
      rw [Real.rpow_one] at hstrict
      exact_mod_cast hℓn.trans_lt hstrict
    have hn3 : 3 ≤ n := by omega
    by_cases hbig : N0 ≤ n
    · -- Asymptotic regime `n ≥ 2^40`: Hoeffding + Krawtchouk bias bound.
      set δ₀ : ℝ := 1 / (8 * (ℓ : ℝ) ^ (0.005 : ℝ))
      have hδ₀_pos : 0 < δ₀ := by positivity
      have hℓ_rpow005 : (1 : ℝ) ≤ (ℓ : ℝ) ^ (0.005 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast hℓ1) (by norm_num)
      have hℓ_rpow001 : (1 : ℝ) ≤ (ℓ : ℝ) ^ (0.01 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast hℓ1) (by norm_num)
      have hn_rpow01 : (16 : ℝ) ≤ (n : ℝ) ^ (0.1 : ℝ) := by
        have h1 : ((2 : ℝ) ^ (40 : ℝ)) ^ (0.1 : ℝ) ≤ (n : ℝ) ^ (0.1 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hbig) (by norm_num)
        have h2 : ((2 : ℝ) ^ (40 : ℝ)) ^ (0.1 : ℝ) = (16 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      have hℓ_le_n16 : (ℓ : ℝ) ≤ (n : ℝ) / 16 := by
        have hmul : (n : ℝ) ^ (0.9 : ℝ) * (n : ℝ) ^ (0.1 : ℝ) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have h1 : 16 * (n : ℝ) ^ (0.9 : ℝ) ≤ (n : ℝ) := by
          nlinarith [Real.rpow_pos_of_pos hn_pos (0.9 : ℝ)]
        linarith
      have hgood_bias : ∀ a : Fin n → Bool, IsDeltaBiased δ₀ a →
          |(∑ x ∈ hammingSphere ℓ n, paritySign (boolInnerProd a x)) /
            ((hammingSphere ℓ n).card : ℝ)| ≤ (ℓ : ℝ) ^ (-c * (ℓ : ℝ)) := by
        intro a ha
        rw [avg_paritySign_hammingSphere hℓ_le_n a]
        have hkr := hypergeometric_parity_bias_abs_le (hammingWeight_le a) hℓ_lt_n
        refine hkr.trans ?_
        have hdiff_le : |(n : ℝ) - 2 * (hammingWeight a : ℝ)| ≤ δ₀ * (n : ℝ) :=
          isDeltaBiased_iff_hammingWeight.mp ha
        have hmin_le : (min (hammingWeight a) (n - hammingWeight a) : ℕ) ≤ n / 2 := by omega
        have hmin_r : ((min (hammingWeight a) (n - hammingWeight a) : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
          have : (2 * (n / 2) : ℕ) ≤ n := Nat.mul_div_le n 2
          have h1 : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          have h2 : ((min (hammingWeight a) (n - hammingWeight a) : ℕ) : ℝ) ≤
              ((n / 2 : ℕ) : ℝ) := by
            exact_mod_cast hmin_le
          linarith
        have hden_ge : (n : ℝ) / 2 ≤ ((n - ℓ : ℕ) : ℝ) := by
          rw [Nat.cast_sub hℓ_le_n]; linarith
        have hden_pos : (0 : ℝ) < ((n - ℓ : ℕ) : ℝ) := by linarith
        have hbase_le : (|(n : ℝ) - 2 * (hammingWeight a : ℝ)| +
              Real.sqrt ((ℓ : ℝ) * ((min (hammingWeight a) (n - hammingWeight a) : ℕ) : ℝ))) /
            ((n - ℓ : ℕ) : ℝ) ≤ (ℓ : ℝ) ^ (-c) := by
          have hnum : |(n : ℝ) - 2 * (hammingWeight a : ℝ)| +
                Real.sqrt ((ℓ : ℝ) * ((min (hammingWeight a) (n - hammingWeight a) : ℕ) : ℝ)) ≤
              δ₀ * (n : ℝ) + Real.sqrt ((ℓ : ℝ) * ((n : ℝ) / 2)) := by
            refine add_le_add hdiff_le (Real.sqrt_le_sqrt ?_)
            exact mul_le_mul_of_nonneg_left hmin_r hℓ_pos.le
          have hfrac : (δ₀ * (n : ℝ) + Real.sqrt ((ℓ : ℝ) * ((n : ℝ) / 2))) / ((n - ℓ : ℕ) : ℝ) ≤
              2 * δ₀ + Real.sqrt (2 * (ℓ : ℝ) / (n : ℝ)) := by
            have h1 : (δ₀ * (n : ℝ) + Real.sqrt ((ℓ : ℝ) * ((n : ℝ) / 2))) / ((n - ℓ : ℕ) : ℝ) ≤
                (δ₀ * (n : ℝ) + Real.sqrt ((ℓ : ℝ) * ((n : ℝ) / 2))) / ((n : ℝ) / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
            refine h1.trans (le_of_eq ?_)
            rw [add_div, show δ₀ * (n : ℝ) / ((n : ℝ) / 2) = 2 * δ₀ by field_simp]
            congr 1
            have hsq : Real.sqrt ((ℓ : ℝ) * ((n : ℝ) / 2)) / ((n : ℝ) / 2) =
                Real.sqrt (2 * (ℓ : ℝ) / (n : ℝ)) := by
              calc Real.sqrt ((ℓ : ℝ) * ((n : ℝ) / 2)) / ((n : ℝ) / 2)
                  = Real.sqrt ((ℓ : ℝ) * ((n : ℝ) / 2)) / Real.sqrt (((n : ℝ) / 2) ^ 2) := by
                    rw [Real.sqrt_sq (by positivity)]
                _ = Real.sqrt (((ℓ : ℝ) * ((n : ℝ) / 2)) / (((n : ℝ) / 2) ^ 2)) :=
                    (Real.sqrt_div (by positivity) _).symm
                _ = Real.sqrt (2 * (ℓ : ℝ) / (n : ℝ)) := by
                    congr 1; field_simp
            exact hsq
          have hstep : (|(n : ℝ) - 2 * (hammingWeight a : ℝ)| +
                Real.sqrt ((ℓ : ℝ) * ((min (hammingWeight a) (n - hammingWeight a) : ℕ) : ℝ))) /
              ((n - ℓ : ℕ) : ℝ) ≤ 2 * δ₀ + Real.sqrt (2 * (ℓ : ℝ) / (n : ℝ)) :=
            (div_le_div_of_nonneg_right hnum hden_pos.le).trans hfrac
          refine hstep.trans ?_
          have hℓ_c_ge : (ℓ : ℝ) ^ (-(1 / 1000 : ℝ)) ≤ (ℓ : ℝ) ^ (-c) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hℓ1) (by linarith)
          refine le_trans ?_ hℓ_c_ge
          by_cases hℓ_small : (ℓ : ℝ) ≤ (2 : ℝ) ^ (22 : ℝ)
          · have h1 : 2 * δ₀ ≤ 1 / 4 := by
              dsimp only [δ₀]
              rw [show 2 * (1 / (8 * (ℓ : ℝ) ^ (0.005 : ℝ))) = 1 / (4 * (ℓ : ℝ) ^ (0.005 : ℝ)) by
                ring]
              exact one_div_le_one_div_of_le (by norm_num) (by linarith)
            have h2 : Real.sqrt (2 * (ℓ : ℝ) / (n : ℝ)) ≤ 1 / 4 := by
              rw [Real.sqrt_le_left (by norm_num)]
              have hn40 : (2 : ℝ) ^ (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbig
              calc 2 * (ℓ : ℝ) / (n : ℝ)
                  ≤ 2 * (2 : ℝ) ^ (22 : ℝ) / (2 : ℝ) ^ (40 : ℝ) := by
                    exact div_le_div₀ (by positivity) (by linarith) (by positivity) hn40
                _ ≤ (1 / 4 : ℝ) ^ 2 := by norm_num
            have hhalf_le : (1 / 2 : ℝ) ≤ (ℓ : ℝ) ^ (-(1 / 1000 : ℝ)) := by
              have h3 : ((2 : ℝ) ^ (22 : ℝ)) ^ (-(1 / 1000 : ℝ)) ≤ (ℓ : ℝ) ^ (-(1 / 1000 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos hℓ_pos hℓ_small (by norm_num)
              have h4 : (1 / 2 : ℝ) ≤ ((2 : ℝ) ^ (22 : ℝ)) ^ (-(1 / 1000 : ℝ)) := by
                rw [← Real.rpow_mul (by norm_num),
                  show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
                exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              exact h4.trans h3
            linarith
          · push Not at hℓ_small
            have hℓ_inv_n : (ℓ : ℝ) / (n : ℝ) ≤ (ℓ : ℝ) ^ (-(1 / 9 : ℝ)) := by
              have h1 : (ℓ : ℝ) ^ ((10 / 9 : ℝ)) ≤ (n : ℝ) := by
                have := Real.rpow_le_rpow hℓ_pos.le hℓn (show (0 : ℝ) ≤ 10 / 9 by norm_num)
                rw [← Real.rpow_mul hn_pos.le] at this
                norm_num at this
                exact this
              calc (ℓ : ℝ) / (n : ℝ) ≤ (ℓ : ℝ) / (ℓ : ℝ) ^ (10 / 9 : ℝ) :=
                    div_le_div_of_nonneg_left hℓ_pos.le (Real.rpow_pos_of_pos hℓ_pos _) h1
                _ = (ℓ : ℝ) ^ (1 - 10 / 9 : ℝ) := by
                    rw [Real.rpow_sub hℓ_pos, Real.rpow_one]
                _ = (ℓ : ℝ) ^ (-(1 / 9 : ℝ)) := by norm_num
            have hsqrt_le : Real.sqrt (2 * (ℓ : ℝ) / (n : ℝ)) ≤
                Real.sqrt 2 * (ℓ : ℝ) ^ (-(1 / 18 : ℝ)) := by
              have h1 : 2 * (ℓ : ℝ) / (n : ℝ) = 2 * ((ℓ : ℝ) / (n : ℝ)) := by ring
              rw [h1, Real.sqrt_mul (by norm_num)]
              refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)
              calc Real.sqrt ((ℓ : ℝ) / (n : ℝ))
                  ≤ Real.sqrt ((ℓ : ℝ) ^ (-(1 / 9 : ℝ))) := Real.sqrt_le_sqrt hℓ_inv_n
                _ = (ℓ : ℝ) ^ (-(1 / 18 : ℝ)) := by
                    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hℓ_pos.le]; norm_num
            have h2_term : Real.sqrt 2 * (ℓ : ℝ) ^ (-(1 / 18 : ℝ)) ≤
                (3 / 4 : ℝ) * (ℓ : ℝ) ^ (-(0.005 : ℝ)) := by
              have hsplit : (ℓ : ℝ) ^ (-(1 / 18 : ℝ)) =
                  (ℓ : ℝ) ^ (-(1 / 18 - 0.005 : ℝ)) * (ℓ : ℝ) ^ (-(0.005 : ℝ)) := by
                rw [← Real.rpow_add hℓ_pos]; congr 1; ring
              rw [hsplit, ← mul_assoc]
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hℓ_pos _).le
              have hpow_le : (ℓ : ℝ) ^ (-(1 / 18 - 0.005 : ℝ)) ≤
                  ((2 : ℝ) ^ (22 : ℝ)) ^ (-(1 / 18 - 0.005 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hℓ_small.le (by norm_num)
              have hnum_le : ((2 : ℝ) ^ (22 : ℝ)) ^ (-(1 / 18 - 0.005 : ℝ)) ≤ (1 / 2 : ℝ) := by
                rw [← Real.rpow_mul (by norm_num),
                  show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
                exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by
                rw [Real.sqrt_le_left (by norm_num)]; norm_num
              have := mul_le_mul hrt2 (hpow_le.trans hnum_le)
                (Real.rpow_pos_of_pos hℓ_pos _).le (by norm_num)
              linarith
            have h1_term : 2 * δ₀ = (1 / 4 : ℝ) * (ℓ : ℝ) ^ (-(0.005 : ℝ)) := by
              dsimp only [δ₀]; rw [Real.rpow_neg hℓ_pos.le]; ring
            have h005_le : (ℓ : ℝ) ^ (-(0.005 : ℝ)) ≤ (ℓ : ℝ) ^ (-(1 / 1000 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hℓ1) (by norm_num)
            linarith
        calc ((|(n : ℝ) - 2 * (hammingWeight a : ℝ)| +
                Real.sqrt ((ℓ : ℝ) * ((min (hammingWeight a) (n - hammingWeight a) : ℕ) : ℝ))) /
              ((n - ℓ : ℕ) : ℝ)) ^ ℓ
            ≤ ((ℓ : ℝ) ^ (-c)) ^ ℓ := pow_le_pow_left₀ (by positivity) hbase_le ℓ
          _ = (ℓ : ℝ) ^ (-c * (ℓ : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ_pos.le]
      -- Every bad `a` must fail `IsDeltaBiased δ₀ a`.
      have hbad_sub : (Finset.univ.filter fun a : Fin n → Bool =>
            (ℓ : ℝ) ^ (-c * (ℓ : ℝ)) <
              |(∑ x ∈ hammingSphere ℓ n, paritySign (boolInnerProd a x)) /
                ((hammingSphere ℓ n).card : ℝ)|) ⊆
          Finset.univ.filter fun a : Fin n → Bool => ¬ IsDeltaBiased δ₀ a := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        intro hdb
        exact not_le_of_gt ha (hgood_bias a hdb)
      have hprob_eq : ((Finset.univ.filter fun a : Fin n → Bool => ¬ IsDeltaBiased δ₀ a).card : ℝ) /
            ((2 : ℝ) ^ n) =
          ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).toOuterMeasure
            {a | ¬ IsDeltaBiased δ₀ a}).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        symm
        refine (Finset.sum_congr rfl (g := fun a =>
          if a ∈ Finset.univ.filter (fun a' : Fin n → Bool => ¬ IsDeltaBiased δ₀ a') then
            ((2 : ℝ) ^ n)⁻¹ else 0) fun a _ => ?_).trans ?_
        · by_cases ha : ¬ IsDeltaBiased δ₀ a
          · simp only [Set.mem_ofPred_eq, ha, Finset.mem_filter, Finset.mem_univ,
              true_and, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_fin, ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat,
              ENNReal.toReal_pow, ENNReal.toReal_ofNat]
          · simp only [Set.mem_ofPred_eq, ha, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
              true_and]
        · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
            div_eq_mul_inv]
      have hhoeff := uniform_not_isDeltaBiased_le (n := n) hδ₀_pos.le
      have hexp_le : 2 * Real.exp (-(δ₀ ^ 2 * (n : ℝ) / 2)) ≤
          (2 : ℝ) ^ (-c * (n : ℝ) / ((ℓ : ℝ) ^ (0.01 : ℝ))) := by
        have hδsq : δ₀ ^ 2 = 1 / (64 * (ℓ : ℝ) ^ (0.01 : ℝ)) := by
          dsimp only [δ₀]
          rw [div_pow, one_pow, mul_pow, ← Real.rpow_natCast ((ℓ : ℝ) ^ (0.005 : ℝ)) 2,
            ← Real.rpow_mul hℓ_pos.le]
          norm_num
        rw [hδsq, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h2eq : (2 : ℝ) * Real.exp (-(1 / (64 * (ℓ : ℝ) ^ (0.01 : ℝ)) * (n : ℝ) / 2)) =
            Real.exp (Real.log 2 - (n : ℝ) / (128 * (ℓ : ℝ) ^ (0.01 : ℝ))) := by
          calc (2 : ℝ) * Real.exp (-(1 / (64 * (ℓ : ℝ) ^ (0.01 : ℝ)) * (n : ℝ) / 2))
              = Real.exp (Real.log 2) *
                  Real.exp (-(1 / (64 * (ℓ : ℝ) ^ (0.01 : ℝ)) * (n : ℝ) / 2)) := by
                rw [Real.exp_log (by norm_num)]
            _ = Real.exp (Real.log 2 - (n : ℝ) / (128 * (ℓ : ℝ) ^ (0.01 : ℝ))) := by
                rw [← Real.exp_add]; congr 1; ring
        rw [h2eq]
        refine Real.exp_le_exp.mpr ?_
        have hratio_big : (1000 : ℝ) ≤ (n : ℝ) / ((ℓ : ℝ) ^ (0.01 : ℝ)) := by
          have hℓ_bound : (ℓ : ℝ) ^ (0.01 : ℝ) ≤ (n : ℝ) ^ (0.01 : ℝ) :=
            Real.rpow_le_rpow hℓ_pos.le (by exact_mod_cast hℓ_le_n) (by norm_num)
          have hdiv_ge : (n : ℝ) / ((n : ℝ) ^ (0.01 : ℝ)) ≤ (n : ℝ) / ((ℓ : ℝ) ^ (0.01 : ℝ)) :=
            div_le_div_of_nonneg_left hn_pos.le (Real.rpow_pos_of_pos hℓ_pos _) hℓ_bound
          have hpow_ge : (1000 : ℝ) ≤ (n : ℝ) ^ (0.99 : ℝ) := by
            have h1 : ((2 : ℝ) ^ (40 : ℝ)) ^ (0.99 : ℝ) ≤ (n : ℝ) ^ (0.99 : ℝ) :=
              Real.rpow_le_rpow (by positivity) (by exact_mod_cast hbig) (by norm_num)
            have h2 : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by norm_num
            have h3 : (2 : ℝ) ^ (10 : ℝ) ≤ ((2 : ℝ) ^ (40 : ℝ)) ^ (0.99 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num)]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            exact (h2.trans h3).trans h1
          have hsub : (n : ℝ) / ((n : ℝ) ^ (0.01 : ℝ)) = (n : ℝ) ^ (0.99 : ℝ) := by
            calc (n : ℝ) / ((n : ℝ) ^ (0.01 : ℝ))
                = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (0.01 : ℝ) := by rw [Real.rpow_one]
              _ = (n : ℝ) ^ (1 - 0.01 : ℝ) := (Real.rpow_sub hn_pos 1 0.01).symm
              _ = (n : ℝ) ^ (0.99 : ℝ) := by norm_num
          linarith
        have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have h1 : Real.log 2 * (-c * (n : ℝ) / (ℓ : ℝ) ^ (0.01 : ℝ)) =
            -(Real.log 2 * c) * ((n : ℝ) / (ℓ : ℝ) ^ (0.01 : ℝ)) := by ring
        rw [h1]
        have h2 : Real.log 2 * c ≤ 1 / 1000 := by nlinarith
        have h3 : (n : ℝ) / (128 * (ℓ : ℝ) ^ (0.01 : ℝ)) =
            (1 / 128 : ℝ) * ((n : ℝ) / (ℓ : ℝ) ^ (0.01 : ℝ)) := by ring
        rw [h3]
        nlinarith
      have hcard_le : ((Finset.univ.filter fun a : Fin n → Bool =>
            (ℓ : ℝ) ^ (-c * (ℓ : ℝ)) <
              |(∑ x ∈ hammingSphere ℓ n, paritySign (boolInnerProd a x)) /
                ((hammingSphere ℓ n).card : ℝ)|).card : ℝ) ≤
          ((Finset.univ.filter fun a : Fin n → Bool => ¬ IsDeltaBiased δ₀ a).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hbad_sub
      calc _ ≤ ((Finset.univ.filter fun a : Fin n → Bool => ¬ IsDeltaBiased δ₀ a).card : ℝ) :=
            hcard_le
        _ = (((Finset.univ.filter fun a : Fin n → Bool => ¬ IsDeltaBiased δ₀ a).card : ℝ) /
              ((2 : ℝ) ^ n)) * (2 : ℝ) ^ n := by field_simp
        _ ≤ (2 : ℝ) ^ (-c * (n : ℝ) / ((ℓ : ℝ) ^ (0.01 : ℝ))) * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right (hprob_eq.symm ▸ hhoeff.trans hexp_le) (by positivity)
    · -- Finite regime `3 ≤ n < 2^40`: only `a = 0` and `a = 1` can exceed `ℓ^{-c ℓ}`!
      push Not at hbig
      have hnonconst : ∀ a : Fin n → Bool, 0 < hammingWeight a → hammingWeight a < n →
          |(∑ x ∈ hammingSphere ℓ n, paritySign (boolInnerProd a x)) /
            ((hammingSphere ℓ n).card : ℝ)| ≤ (ℓ : ℝ) ^ (-c * (ℓ : ℝ)) := by
        intro a h0 h1
        refine (nonconst_sphere_bias_le hℓ1 hℓ_lt_n a h0 h1).trans ?_
        have h2n_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N0 :=
          pow_le_pow_right₀ (by norm_num) hbig.le
        have hℓ_lt_N0 : (ℓ : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast (hℓ_lt_n.trans hbig).le
        have hlog_le : Real.log (ℓ : ℝ) ≤ (ℓ : ℝ) :=
          (Real.log_le_sub_one_of_pos hℓ_pos).trans (by linarith)
        have hmul_le : c * (ℓ : ℝ) * Real.log (ℓ : ℝ) ≤ 1 / ((2 : ℝ) ^ N0) := by
          have hsq : (ℓ : ℝ) * Real.log (ℓ : ℝ) ≤ (N0 : ℝ) ^ 2 := by
            have hlog_nn : 0 ≤ Real.log (ℓ : ℝ) := Real.log_nonneg (by exact_mod_cast hℓ1)
            calc (ℓ : ℝ) * Real.log (ℓ : ℝ) ≤ (ℓ : ℝ) * (ℓ : ℝ) :=
                  mul_le_mul_of_nonneg_left hlog_le hℓ_pos.le
              _ ≤ (N0 : ℝ) * (N0 : ℝ) := mul_le_mul hℓ_lt_N0 hℓ_lt_N0 hℓ_pos.le (by positivity)
              _ = (N0 : ℝ) ^ 2 := (sq _).symm
          calc c * (ℓ : ℝ) * Real.log (ℓ : ℝ)
              = c * ((ℓ : ℝ) * Real.log (ℓ : ℝ)) := by ring
            _ ≤ (1 / (((2 : ℝ) ^ N0) * ((N0 : ℝ) ^ 2))) * ((N0 : ℝ) ^ 2) :=
                mul_le_mul hc_fin hsq
                  (mul_nonneg hℓ_pos.le (Real.log_nonneg (by exact_mod_cast hℓ1))) (by positivity)
            _ = 1 / ((2 : ℝ) ^ N0) := by
                rw [one_div, mul_inv, mul_assoc,
                  inv_mul_cancel₀ (by positivity : ((N0 : ℝ) ^ 2) ≠ 0), mul_one, one_div]
        have hpow_ge : 1 - c * (ℓ : ℝ) * Real.log (ℓ : ℝ) ≤ (ℓ : ℝ) ^ (-c * (ℓ : ℝ)) := by
          rw [Real.rpow_def_of_pos hℓ_pos]
          have := Real.add_one_le_exp (-(c * (ℓ : ℝ) * Real.log (ℓ : ℝ)))
          have heq : Real.log (ℓ : ℝ) * (-c * (ℓ : ℝ)) =
              -(c * (ℓ : ℝ) * Real.log (ℓ : ℝ)) := by ring
          rw [heq]; linarith
        have hdiv_ge : 2 / ((2 : ℝ) ^ N0) ≤ 2 / ((2 : ℝ) ^ n) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) h2n_le
        have h12 : 1 / ((2 : ℝ) ^ N0) ≤ 2 / ((2 : ℝ) ^ N0) :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
        exact (sub_le_sub_left (h12.trans hdiv_ge) 1).trans
          ((sub_le_sub_left hmul_le 1).trans hpow_ge)
      have hbad_sub : (Finset.univ.filter fun a : Fin n → Bool =>
            (ℓ : ℝ) ^ (-c * (ℓ : ℝ)) <
              |(∑ x ∈ hammingSphere ℓ n, paritySign (boolInnerProd a x)) /
                ((hammingSphere ℓ n).card : ℝ)|) ⊆
          ({fun _ => false, fun _ => true} : Finset (Fin n → Bool)) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at ha ⊢
        by_cases h0 : hammingWeight a = 0
        · left
          funext i
          rw [hammingWeight_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
          exact Bool.eq_false_iff.mpr (h0 (Finset.mem_univ i))
        · by_cases h1 : hammingWeight a = n
          · right
            funext i
            rw [hammingWeight_eq_card_filter] at h1
            have hfull : Finset.univ.filter (fun j : Fin n => a j = true) = Finset.univ :=
              Finset.eq_univ_of_card _ (by simpa using h1)
            have hi : i ∈ Finset.univ.filter (fun j : Fin n => a j = true) := by
              rw [hfull]; exact Finset.mem_univ i
            exact (Finset.mem_filter.mp hi).2
          · have hlt : hammingWeight a < n := lt_of_le_of_ne (hammingWeight_le a) h1
            exact absurd (hnonconst a (Nat.pos_of_ne_zero h0) hlt) (not_le_of_gt ha)
      have hcard_le2 : ((Finset.univ.filter fun a : Fin n → Bool =>
            (ℓ : ℝ) ^ (-c * (ℓ : ℝ)) <
              |(∑ x ∈ hammingSphere ℓ n, paritySign (boolInnerProd a x)) /
                ((hammingSphere ℓ n).card : ℝ)|).card : ℝ) ≤ 2 := by
        have h1 : _ ≤ ({fun _ : Fin n => false, fun _ : Fin n => true} : Finset _).card :=
          Finset.card_le_card hbad_sub
        have h2 : ({fun _ : Fin n => false, fun _ : Fin n => true} : Finset _).card ≤ 2 :=
          Finset.card_le_two
        exact_mod_cast h1.trans h2
      refine hcard_le2.trans ?_
      have hℓ_rpow001 : (1 : ℝ) ≤ (ℓ : ℝ) ^ (0.01 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast hℓ1) (by norm_num)
      have hexp_ge1 : (1 : ℝ) ≤ -c * (n : ℝ) / ((ℓ : ℝ) ^ (0.01 : ℝ)) + (n : ℝ) := by
        have hfrac : c * (n : ℝ) / ((ℓ : ℝ) ^ (0.01 : ℝ)) ≤ c * (n : ℝ) :=
          div_le_self (by positivity) hℓ_rpow001
        have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        have hcn : c * (n : ℝ) ≤ (n : ℝ) / 1000 := by nlinarith
        rw [neg_mul, neg_div]; linarith
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ (-c * (n : ℝ) / ((ℓ : ℝ) ^ (0.01 : ℝ)) + (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge1
        _ = (2 : ℝ) ^ (-c * (n : ℝ) / ((ℓ : ℝ) ^ (0.01 : ℝ))) * (2 : ℝ) ^ (n : ℝ) :=
            Real.rpow_add (by norm_num) _ _
        _ = (2 : ℝ) ^ (-c * (n : ℝ) / ((ℓ : ℝ) ^ (0.01 : ℝ))) * (2 : ℝ) ^ n := by
            rw [Real.rpow_natCast]

/-! ### Lemma A.4 (`lem: ts-lem2`, `appendix.tex:18-21`): `L₂`-extractors from biased sets -/

/-- **Lemma A.4 (Forward orientation, `lem: ts-lem2`, `appendix.tex:18-21`)**:
if `T ⊆ {0, 1}^n` is `(ε, δ)`-biased (`0 < δ ≤ ε ≤ 1`), then the parity matrix
`M : T × {0, 1}^n → {-1, 1}`, `M(a, x) = (-1)^{a · x}`, is a `(k, ℓ)`-`L₂`-extractor with error
`2^{-r}` whenever `2^{2 r} * (ε + δ * 2^{2 ℓ}) ≤ 2^{-k}`. -/
theorem l2Extractor_of_epsDeltaBiased {n : ℕ} {T : Finset (Fin n → Bool)} {ε δ k ℓ r : ℝ}
    (hbias : IsEpsDeltaBiased T ε δ) (hε0 : 0 ≤ ε)
    (hparam : (2 : ℝ) ^ (2 * r) * (ε + δ * (2 : ℝ) ^ (2 * ℓ)) ≤ (2 : ℝ) ^ (-k)) :
    IsL2Extractor (fun (a : ↥T) (x : Fin n → Bool) => paritySign (boolInnerProd a.1 x)) k ℓ r := by
  classical
  refine ⟨fun a x => by cases h : boolInnerProd a.1 x <;> simp [paritySign, h], ?_⟩
  intro f hf0 hL1_pos hL2_le
  set N : ℝ := (2 : ℝ) ^ n
  have hN_eq : (Fintype.card (Fin n → Bool) : ℝ) = N := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; simp only [N]; push_cast; rfl
  have hN_pos : 0 < N := by positivity
  have hT_pos : (0 : ℝ) < T.card := by exact_mod_cast hbias.1.card_pos
  have hT_eq : (Fintype.card ↥T : ℝ) = (T.card : ℝ) := by simp
  let g : (Fin n → Bool) → ℝ := fun x => f x / avgL1Norm f
  have hg0 : ∀ x, 0 ≤ g x := fun x => div_nonneg (hf0 x) hL1_pos.le
  have hg_sum : ∑ x : Fin n → Bool, g x = N := by
    dsimp only [g, avgL1Norm]
    rw [← Finset.sum_div, hN_eq]
    have hsum_pos : 0 < ∑ x : Fin n → Bool, f x := by
      have h1 : ∑ x : Fin n → Bool, |f x| = ∑ x : Fin n → Bool, f x :=
        Finset.sum_congr rfl fun x _ => abs_of_nonneg (hf0 x)
      rw [avgL1Norm, hN_eq, h1] at hL1_pos
      exact (div_pos_iff_of_pos_right hN_pos).mp hL1_pos
    have h1 : ∑ x : Fin n → Bool, |f x| = ∑ x : Fin n → Bool, f x :=
      Finset.sum_congr rfl fun x _ => abs_of_nonneg (hf0 x)
    rw [h1]
    field_simp
  have hg_sq : (∑ x : Fin n → Bool, (g x) ^ 2) / N ≤ (2 : ℝ) ^ (2 * ℓ) := by
    have h1 : (avgL2Norm f / avgL1Norm f) ^ 2 ≤ ((2 : ℝ) ^ ℓ) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hL1_pos.le) hL2_le 2
    have hL2_sq : (avgL2Norm f) ^ 2 = (∑ x : Fin n → Bool, (f x) ^ 2) / N := by
      rw [avgL2Norm, hN_eq, Real.sq_sqrt (by positivity)]
    have hpow2 : ((2 : ℝ) ^ ℓ) ^ 2 = (2 : ℝ) ^ (2 * ℓ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ℓ) 2, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [div_pow, hL2_sq, hpow2] at h1
    refine le_trans (le_of_eq ?_) h1
    dsimp only [g]
    simp_rw [div_pow, ← Finset.sum_div]
    ring
  -- Second moment over `a ∈ T`: `E_{a ∈ T}[⟨M_a, g⟩²] ≤ ε + δ * 2^{2 ℓ}`.
  let Bad : Finset (Fin n → Bool) := Finset.univ.filter fun z =>
    ε < |(∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)|
  have h2nd : (∑ a : ↥T, (avgInner (fun x => paritySign (boolInnerProd a.1 x)) g) ^ 2) /
      (T.card : ℝ) ≤ ε + δ * (2 : ℝ) ^ (2 * ℓ) := by
    have hexpand : (∑ a : ↥T, (avgInner (fun x => paritySign (boolInnerProd a.1 x)) g) ^ 2) /
          (T.card : ℝ) =
        (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, g x * g y *
          ((∑ a ∈ T, paritySign (boolInnerProd (fun i => xor (x i) (y i)) a)) / (T.card : ℝ))) /
          (N ^ 2) := by
      have hterm : ∀ a : ↥T, (avgInner (fun x => paritySign (boolInnerProd a.1 x)) g) ^ 2 =
          (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            g x * g y * paritySign (boolInnerProd (fun i => xor (x i) (y i)) a.1)) / (N ^ 2) := by
        intro a
        rw [avgInner, hN_eq, div_pow, sq, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [boolInnerProd_comm _ a.1, boolInnerProd_xor_right, paritySign_xor]
        ring
      simp_rw [hterm]
      rw [← Finset.sum_div]
      have hcoe := Finset.sum_coe_sort T (fun a =>
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          g x * g y * paritySign (boolInnerProd (fun i => xor (x i) (y i)) a))
      rw [hcoe]
      rw [div_div, mul_comm (N ^ 2), ← div_div]
      congr 1
      calc (∑ a ∈ T, ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
              g x * g y * paritySign (boolInnerProd (fun i => xor (x i) (y i)) a)) / (T.card : ℝ)
          = (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ a ∈ T,
              g x * g y * paritySign (boolInnerProd (fun i => xor (x i) (y i)) a)) /
              (T.card : ℝ) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ x : Fin n → Bool, (∑ y : Fin n → Bool, ∑ a ∈ T,
              g x * g y * paritySign (boolInnerProd (fun i => xor (x i) (y i)) a)) /
              (T.card : ℝ) := by
            rw [Finset.sum_div]
        _ = _ := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.mul_sum, mul_div_assoc]
    rw [hexpand]
    -- Change variables `y = x ⊕ z` (involution for each fixed `x`).
    have hcv : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, g x * g y *
          ((∑ a ∈ T, paritySign (boolInnerProd (fun i => xor (x i) (y i)) a)) / (T.card : ℝ)) =
        ∑ z : Fin n → Bool,
          ((∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)) *
            (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i))) := by
      have hinner : ∀ x : Fin n → Bool,
          ∑ y : Fin n → Bool, g x * g y *
            ((∑ a ∈ T, paritySign (boolInnerProd (fun i => xor (x i) (y i)) a)) / (T.card : ℝ)) =
          ∑ z : Fin n → Bool,
            ((∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)) *
              (g x * g (fun i => xor (x i) (z i))) := fun x => by
        let φ : (Fin n → Bool) ≃ (Fin n → Bool) :=
          { toFun := fun y i => xor (x i) (y i)
            invFun := fun z i => xor (x i) (z i)
            left_inv := fun y => by funext i; dsimp only; cases x i <;> cases y i <;> rfl
            right_inv := fun z => by funext i; dsimp only; cases x i <;> cases z i <;> rfl }
        refine Fintype.sum_equiv φ _ _ fun y => ?_
        have hy : (fun i => xor (x i) (φ y i)) = y := φ.left_inv y
        dsimp only [φ, Equiv.coe_fn_mk] at hy ⊢
        rw [hy]
        ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    rw [hcv]
    have hsplit : ∑ z : Fin n → Bool,
          ((∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)) *
            (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i))) ≤
        ε * (N ^ 2) + (Bad.card : ℝ) * (N * (2 : ℝ) ^ (2 * ℓ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => z ∈ Bad)]
      have h1 : ∑ z ∈ Finset.univ.filter (fun z => z ∈ Bad),
            ((∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)) *
              (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i))) ≤
          (Bad.card : ℝ) * (N * (2 : ℝ) ^ (2 * ℓ)) := by
        have hfilt : Finset.univ.filter (fun z : Fin n → Bool => z ∈ Bad) = Bad := by ext z; simp
        rw [hfilt]
        have hterm : ∀ z ∈ Bad,
            ((∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)) *
              (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i))) ≤
            N * (2 : ℝ) ^ (2 * ℓ) := by
          intro z _
          have havg_le1 : |(∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)| ≤ 1 := by
            rw [abs_div, abs_of_pos hT_pos, div_le_one hT_pos]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            calc ∑ a ∈ T, |paritySign (boolInnerProd z a)|
                = ∑ _a ∈ T, (1 : ℝ) := Finset.sum_congr rfl fun a _ => by
                    cases boolInnerProd z a <;> simp [paritySign]
              _ = (T.card : ℝ) := by simp
          have hcs : ∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i)) ≤
              ∑ x : Fin n → Bool, (g x) ^ 2 := by
            have hshift : ∑ x : Fin n → Bool, (g (fun i => xor (x i) (z i))) ^ 2 =
                ∑ x : Fin n → Bool, (g x) ^ 2 := by
              let ψ : (Fin n → Bool) ≃ (Fin n → Bool) :=
                { toFun := fun x i => xor (x i) (z i)
                  invFun := fun x i => xor (x i) (z i)
                  left_inv := fun x => by funext i; dsimp only; cases x i <;> cases z i <;> rfl
                  right_inv := fun x => by funext i; dsimp only; cases x i <;> cases z i <;> rfl }
              exact Fintype.sum_equiv ψ _ _ (fun _ => rfl)
            have hsq : ∑ x : Fin n → Bool, (g x - g (fun i => xor (x i) (z i))) ^ 2 ≥ 0 :=
              Finset.sum_nonneg fun x _ => sq_nonneg _
            have hexp : ∑ x : Fin n → Bool, (g x - g (fun i => xor (x i) (z i))) ^ 2 =
                (∑ x : Fin n → Bool, (g x) ^ 2) +
                (∑ x : Fin n → Bool, (g (fun i => xor (x i) (z i))) ^ 2) -
                2 * ∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i)) := by
              have : ∀ x : Fin n → Bool, (g x - g (fun i => xor (x i) (z i))) ^ 2 =
                  (g x) ^ 2 + (g (fun i => xor (x i) (z i))) ^ 2 -
                    2 * (g x * g (fun i => xor (x i) (z i))) := fun x => by ring
              simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hexp, hshift] at hsq
            linarith
          have hsum_nn : 0 ≤ ∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i)) :=
            Finset.sum_nonneg fun x _ => mul_nonneg (hg0 x) (hg0 _)
          have hsq_le : ∑ x : Fin n → Bool, (g x) ^ 2 ≤ N * (2 : ℝ) ^ (2 * ℓ) := by
            have := (div_le_iff₀ hN_pos).mp hg_sq; linarith
          calc ((∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)) *
                (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i)))
              ≤ 1 * (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i))) :=
                mul_le_mul_of_nonneg_right ((le_abs_self _).trans havg_le1) hsum_nn
            _ ≤ ∑ x : Fin n → Bool, (g x) ^ 2 := by linarith
            _ ≤ N * (2 : ℝ) ^ (2 * ℓ) := hsq_le
        calc ∑ z ∈ Bad, _ ≤ ∑ _z ∈ Bad, (N * (2 : ℝ) ^ (2 * ℓ)) := Finset.sum_le_sum hterm
          _ = (Bad.card : ℝ) * (N * (2 : ℝ) ^ (2 * ℓ)) := by simp
      have h2 : ∑ z ∈ Finset.univ.filter (fun z => z ∉ Bad),
            ((∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)) *
              (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i))) ≤ ε * (N ^ 2) := by
        have hle_good : ∑ z ∈ Finset.univ.filter (fun z => z ∉ Bad),
              ((∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)) *
                (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i))) ≤
            ∑ z ∈ Finset.univ.filter (fun z => z ∉ Bad),
              ε * (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i))) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hnot : z ∉ Bad := (Finset.mem_filter.mp hz).2
          have hle_ε : |(∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)| ≤ ε := by
            simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
            exact hnot
          have hsum_nn : 0 ≤ ∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i)) :=
            Finset.sum_nonneg fun x _ => mul_nonneg (hg0 x) (hg0 _)
          exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hle_ε) hsum_nn
        refine hle_good.trans ?_
        have hsub_all : ∑ z ∈ Finset.univ.filter (fun z => z ∉ Bad),
              ε * (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i))) ≤
            ∑ z : Fin n → Bool, ε * (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i))) :=
          Finset.sum_le_univ_sum_of_nonneg fun z =>
            mul_nonneg hε0 (Finset.sum_nonneg fun x _ => mul_nonneg (hg0 x) (hg0 _))
        refine hsub_all.trans (le_of_eq ?_)
        rw [← Finset.mul_sum, Finset.sum_comm]
        have htot : ∑ x : Fin n → Bool, ∑ z : Fin n → Bool, g x * g (fun i => xor (x i) (z i)) =
            N ^ 2 := by
          have h1 : ∀ x : Fin n → Bool,
              ∑ z : Fin n → Bool, g x * g (fun i => xor (x i) (z i)) = g x * N := fun x => by
            rw [← Finset.mul_sum]
            congr 1
            let ψ : (Fin n → Bool) ≃ (Fin n → Bool) :=
              { toFun := fun z i => xor (x i) (z i)
                invFun := fun y i => xor (x i) (y i)
                left_inv := fun z => by funext i; dsimp only; cases x i <;> cases z i <;> rfl
                right_inv := fun y => by funext i; dsimp only; cases x i <;> cases y i <;> rfl }
            exact (Fintype.sum_equiv ψ _ g (fun _ => rfl)).trans hg_sum
          simp_rw [h1, ← Finset.sum_mul, hg_sum, sq]
        rw [htot]
      linarith
    have hBad_card : (Bad.card : ℝ) ≤ δ * N := hbias.2
    calc (∑ z : Fin n → Bool,
            ((∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)) *
              (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i)))) / (N ^ 2)
        ≤ (ε * (N ^ 2) + (Bad.card : ℝ) * (N * (2 : ℝ) ^ (2 * ℓ))) / (N ^ 2) :=
          div_le_div_of_nonneg_right hsplit (by positivity)
      _ ≤ (ε * (N ^ 2) + (δ * N) * (N * (2 : ℝ) ^ (2 * ℓ))) / (N ^ 2) := by
          refine div_le_div_of_nonneg_right (add_le_add le_rfl ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right hBad_card (by positivity)
      _ = ε + δ * (2 : ℝ) ^ (2 * ℓ) := by field_simp
  -- Markov's inequality on `a ∈ T` with `|⟨M_a, g⟩| ≥ 2^{-r}`.
  let Heavy : Finset ↥T := Finset.univ.filter fun a : ↥T =>
    (2 : ℝ) ^ (-r) ≤ |avgInner (fun x => paritySign (boolInnerProd a.1 x)) f| / avgL1Norm f
  have hmarkov : (Heavy.card : ℝ) * ((2 : ℝ) ^ (-r)) ^ 2 ≤
      ∑ a : ↥T, (avgInner (fun x => paritySign (boolInnerProd a.1 x)) g) ^ 2 := by
    have hsub : ∑ a ∈ Heavy, ((2 : ℝ) ^ (-r)) ^ 2 ≤
        ∑ a ∈ Heavy, (avgInner (fun x => paritySign (boolInnerProd a.1 x)) g) ^ 2 := by
      refine Finset.sum_le_sum fun a ha => ?_
      have hge := (Finset.mem_filter.mp ha).2
      have hinner_eq : avgInner (fun x => paritySign (boolInnerProd a.1 x)) g =
          avgInner (fun x => paritySign (boolInnerProd a.1 x)) f / avgL1Norm f := by
        simp only [avgInner, g]
        simp_rw [← mul_div_assoc]; rw [← Finset.sum_div, div_right_comm]
      rw [hinner_eq, ← sq_abs (avgInner _ f / avgL1Norm f), abs_div, abs_of_pos hL1_pos]
      exact pow_le_pow_left₀ (by positivity) hge 2
    calc (Heavy.card : ℝ) * ((2 : ℝ) ^ (-r)) ^ 2
        = ∑ _a ∈ Heavy, ((2 : ℝ) ^ (-r)) ^ 2 := by simp
      _ ≤ ∑ a ∈ Heavy, (avgInner (fun x => paritySign (boolInnerProd a.1 x)) g) ^ 2 := hsub
      _ ≤ ∑ a : ↥T, (avgInner (fun x => paritySign (boolInnerProd a.1 x)) g) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hpow_inv : ((2 : ℝ) ^ (-r)) ^ 2 * (2 : ℝ) ^ (2 * r) = 1 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-r)) 2, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num), show -r * (2 : ℕ) + 2 * r = 0 by push_cast; ring,
      Real.rpow_zero]
  have hmul := mul_le_mul_of_nonneg_left h2nd
    (show 0 ≤ (2 : ℝ) ^ (2 * r) * (T.card : ℝ) by positivity)
  have hleft : (Heavy.card : ℝ) ≤ (2 : ℝ) ^ (2 * r) * (T.card : ℝ) *
      ((∑ a : ↥T, (avgInner (fun x => paritySign (boolInnerProd a.1 x)) g) ^ 2) /
        (T.card : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hmarkov (show 0 ≤ (2 : ℝ) ^ (2 * r) by positivity)
    have hL : (2 : ℝ) ^ (2 * r) * ((Heavy.card : ℝ) * ((2 : ℝ) ^ (-r)) ^ 2) =
        (Heavy.card : ℝ) := by
      calc (2 : ℝ) ^ (2 * r) * ((Heavy.card : ℝ) * ((2 : ℝ) ^ (-r)) ^ 2)
          = (Heavy.card : ℝ) * (((2 : ℝ) ^ (-r)) ^ 2 * (2 : ℝ) ^ (2 * r)) := by ring
        _ = (Heavy.card : ℝ) := by rw [hpow_inv, mul_one]
    have hR : (2 : ℝ) ^ (2 * r) * (T.card : ℝ) *
          ((∑ a : ↥T, (avgInner (fun x => paritySign (boolInnerProd a.1 x)) g) ^ 2) /
            (T.card : ℝ)) =
        (2 : ℝ) ^ (2 * r) *
          ∑ a : ↥T, (avgInner (fun x => paritySign (boolInnerProd a.1 x)) g) ^ 2 := by
      field_simp
    linarith
  rw [hT_eq]
  calc (Heavy.card : ℝ)
      ≤ (2 : ℝ) ^ (2 * r) * (T.card : ℝ) * (ε + δ * (2 : ℝ) ^ (2 * ℓ)) := hleft.trans hmul
    _ = ((2 : ℝ) ^ (2 * r) * (ε + δ * (2 : ℝ) ^ (2 * ℓ))) * (T.card : ℝ) := by ring
    _ ≤ (2 : ℝ) ^ (-k) * (T.card : ℝ) := mul_le_mul_of_nonneg_right hparam hT_pos.le

/-- **Lemma A.4 (Transpose orientation, needed for sparse-secret learning)**:
if `T ⊆ {0, 1}^n` is `(ε, δ)`-biased (`0 < δ ≤ ε ≤ 1 / 4`), then the transpose parity matrix
`Mᵀ : {0, 1}^n × T → {-1, 1}`, `Mᵀ(a, s) = (-1)^{a · s}`, is a `(k, ℓ)`-`L₂`-extractor with error
`2^{-r}` whenever `2^{2 ℓ + 2 r} * ε ≤ 1 / 2` and `2 * 2^{2 ℓ + 2 r} * δ ≤ 2^{-k}`. -/
theorem l2Extractor_transpose_of_epsDeltaBiased {n : ℕ} {T : Finset (Fin n → Bool)}
    {ε δ k ℓ r : ℝ} (hbias : IsEpsDeltaBiased T ε δ) (hε0 : 0 ≤ ε)
    (hε_small : (2 : ℝ) ^ (2 * ℓ + 2 * r) * ε ≤ 1 / 2)
    (hδ_small : 2 * (2 : ℝ) ^ (2 * ℓ + 2 * r) * δ ≤ (2 : ℝ) ^ (-k)) :
    IsL2Extractor (fun (a : Fin n → Bool) (s : ↥T) => paritySign (boolInnerProd a s.1)) k ℓ r := by
  classical
  refine ⟨fun a s => by cases h : boolInnerProd a s.1 <;> simp [paritySign, h], ?_⟩
  intro f hf0 hL1_pos hL2_le
  set N : ℝ := (2 : ℝ) ^ n
  have hN_eq : (Fintype.card (Fin n → Bool) : ℝ) = N := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; simp only [N]; push_cast; rfl
  have hN_pos : 0 < N := by positivity
  have hT_pos : (0 : ℝ) < T.card := by exact_mod_cast hbias.1.card_pos
  have hT_eq : (Fintype.card ↥T : ℝ) = (T.card : ℝ) := by simp
  let g : ↥T → ℝ := fun s => f s / avgL1Norm f
  have hg_sq : (∑ s : ↥T, (g s) ^ 2) / (T.card : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ) := by
    have h1 : (avgL2Norm f / avgL1Norm f) ^ 2 ≤ ((2 : ℝ) ^ ℓ) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hL1_pos.le) hL2_le 2
    have hL2_sq : (avgL2Norm f) ^ 2 = (∑ s : ↥T, (f s) ^ 2) / (T.card : ℝ) := by
      rw [avgL2Norm, hT_eq, Real.sq_sqrt (by positivity)]
    have hpow2 : ((2 : ℝ) ^ ℓ) ^ 2 = (2 : ℝ) ^ (2 * ℓ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ℓ) 2, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [div_pow, hL2_sq, hpow2] at h1
    refine le_trans (le_of_eq ?_) h1
    dsimp only [g]
    simp_rw [div_pow, ← Finset.sum_div]
    ring
  let B : Finset (Fin n → Bool) := Finset.univ.filter fun a =>
    (2 : ℝ) ^ (-r) ≤ |avgInner (fun s : ↥T => paritySign (boolInnerProd a s.1)) f| / avgL1Norm f
  set β : ℝ := (B.card : ℝ) / N
  have hβ0 : 0 ≤ β := by positivity
  rcases eq_or_lt_of_le hβ0 with hβ_zero | hβ_pos
  · rw [hN_eq]
    have hB0 : (B.card : ℝ) = 0 := by
      have : (B.card : ℝ) / N = 0 := hβ_zero.symm
      exact (div_eq_zero_iff.mp this).resolve_right hN_pos.ne'
    rw [hB0]; positivity
  -- Signed indicator `h(a) = ±1_{a ∈ B}` aligned with `avgInner (M_a) g`.
  let h : (Fin n → Bool) → ℝ := fun a =>
    if a ∈ B then
      if 0 ≤ avgInner (fun s : ↥T => paritySign (boolInnerProd a s.1)) g then 1 else -1
    else 0
  have hh_abs : ∀ a, |h a| = if a ∈ B then 1 else 0 := fun a => by
    dsimp only [h]; split_ifs <;> norm_num
  have hh_sum_abs : ∑ a : Fin n → Bool, |h a| = (B.card : ℝ) := by
    simp_rw [hh_abs, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Lower bound on `E_a[h(a) * ⟨M_a, g⟩]`.
  have hlow : β * (2 : ℝ) ^ (-r) ≤
      (∑ a : Fin n → Bool, h a * avgInner (fun s : ↥T => paritySign (boolInnerProd a s.1)) g) /
        N := by
    have hterm : ∀ a : Fin n → Bool,
        h a * avgInner (fun s : ↥T => paritySign (boolInnerProd a s.1)) g =
          if a ∈ B then |avgInner (fun s : ↥T => paritySign (boolInnerProd a s.1)) g| else 0 := by
      intro a
      dsimp only [h]
      by_cases ha : a ∈ B
      · simp only [ha, ↓reduceIte]
        by_cases hpos : 0 ≤ avgInner (fun s : ↥T => paritySign (boolInnerProd a s.1)) g
        · simp [hpos, abs_of_nonneg hpos]
        · push Not at hpos; simp [not_le.mpr hpos, abs_of_neg hpos]
      · simp [ha]
    simp_rw [hterm, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun a : Fin n → Bool => a ∈ B) = B := by ext a; simp
    rw [hfilt]
    have hge : (B.card : ℝ) * (2 : ℝ) ^ (-r) ≤
        ∑ a ∈ B, |avgInner (fun s : ↥T => paritySign (boolInnerProd a s.1)) g| := by
      calc (B.card : ℝ) * (2 : ℝ) ^ (-r) = ∑ _a ∈ B, (2 : ℝ) ^ (-r) := by simp
        _ ≤ ∑ a ∈ B, |avgInner (fun s : ↥T => paritySign (boolInnerProd a s.1)) g| := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hmem := (Finset.mem_filter.mp ha).2
            have heq : avgInner (fun s : ↥T => paritySign (boolInnerProd a s.1)) g =
                avgInner (fun s : ↥T => paritySign (boolInnerProd a s.1)) f / avgL1Norm f := by
              simp only [avgInner, g]
              simp_rw [← mul_div_assoc]; rw [← Finset.sum_div, div_right_comm]
            rw [heq, abs_div, abs_of_pos hL1_pos]
            exact hmem
    rw [show β * (2 : ℝ) ^ (-r) = (B.card : ℝ) * (2 : ℝ) ^ (-r) / N by dsimp only [β]; ring]
    exact div_le_div_of_nonneg_right hge hN_pos.le
  -- Upper bound via Cauchy–Schwarz over `s ∈ T` and the `(ε, δ)`-biased property of `T`.
  let Bad : Finset (Fin n → Bool) := Finset.univ.filter fun z =>
    ε < |(∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)|
  have h2nd_h : (∑ s : ↥T, ((∑ a : Fin n → Bool, h a * paritySign (boolInnerProd a s.1)) / N) ^ 2) /
      (T.card : ℝ) ≤ ε * β ^ 2 + δ * β := by
    have hexpand : (∑ s : ↥T,
          ((∑ a : Fin n → Bool, h a * paritySign (boolInnerProd a s.1)) / N) ^ 2) /
          (T.card : ℝ) =
        (∑ z : Fin n → Bool,
          ((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
            (∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i)))) / (N ^ 2) := by
      have hterm : ∀ s : ↥T,
          ((∑ a : Fin n → Bool, h a * paritySign (boolInnerProd a s.1)) / N) ^ 2 =
          (∑ a : Fin n → Bool, ∑ a' : Fin n → Bool,
            h a * h a' * paritySign (boolInnerProd (fun i => xor (a i) (a' i)) s.1)) / (N ^ 2) := by
        intro s
        rw [div_pow, sq, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [boolInnerProd_xor_left, paritySign_xor]; ring
      simp_rw [hterm]
      rw [← Finset.sum_div]
      have hcoe := Finset.sum_coe_sort T (fun s =>
        ∑ a : Fin n → Bool, ∑ a' : Fin n → Bool,
          h a * h a' * paritySign (boolInnerProd (fun i => xor (a i) (a' i)) s))
      rw [hcoe]
      rw [div_div, mul_comm (N ^ 2), ← div_div]
      congr 1
      have hswap : (∑ s ∈ T, ∑ a : Fin n → Bool, ∑ a' : Fin n → Bool,
            h a * h a' * paritySign (boolInnerProd (fun i => xor (a i) (a' i)) s)) / (T.card : ℝ) =
          ∑ a : Fin n → Bool, ∑ a' : Fin n → Bool,
            h a * h a' * ((∑ s ∈ T, paritySign (boolInnerProd (fun i => xor (a i) (a' i)) s)) /
              (T.card : ℝ)) := by
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun a' _ => by rw [← Finset.mul_sum, mul_div_assoc]
      rw [hswap]
      have hcv : ∀ a : Fin n → Bool,
          ∑ a' : Fin n → Bool, h a * h a' *
            ((∑ s ∈ T, paritySign (boolInnerProd (fun i => xor (a i) (a' i)) s)) / (T.card : ℝ)) =
          ∑ z : Fin n → Bool, ((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
            (h a * h (fun i => xor (a i) (z i))) := fun a => by
        let φ : (Fin n → Bool) ≃ (Fin n → Bool) :=
          { toFun := fun a' i => xor (a i) (a' i)
            invFun := fun z i => xor (a i) (z i)
            left_inv := fun a' => by funext i; dsimp only; cases a i <;> cases a' i <;> rfl
            right_inv := fun z => by funext i; dsimp only; cases a i <;> cases z i <;> rfl }
        refine Fintype.sum_equiv φ _ _ fun a' => ?_
        have ha' : (fun i => xor (a i) (φ a' i)) = a' := φ.left_inv a'
        dsimp only [φ, Equiv.coe_fn_mk] at ha' ⊢
        rw [ha']; ring
      simp_rw [hcv]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    rw [hexpand]
    have hsplit : ∑ z : Fin n → Bool,
          ((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
            (∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i))) ≤
        ε * (B.card : ℝ) ^ 2 + (Bad.card : ℝ) * (B.card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => z ∈ Bad)]
      have h1 : ∑ z ∈ Finset.univ.filter (fun z => z ∈ Bad),
            ((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
              (∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i))) ≤
          (Bad.card : ℝ) * (B.card : ℝ) := by
        have hfilt : Finset.univ.filter (fun z : Fin n → Bool => z ∈ Bad) = Bad := by ext z; simp
        rw [hfilt]
        have hterm : ∀ z ∈ Bad,
            ((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
              (∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i))) ≤ (B.card : ℝ) := by
          intro z _
          have havg_le1 : |(∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)| ≤ 1 := by
            rw [abs_div, abs_of_pos hT_pos, div_le_one hT_pos]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            calc ∑ s ∈ T, |paritySign (boolInnerProd z s)|
                = ∑ _s ∈ T, (1 : ℝ) := Finset.sum_congr rfl fun s _ => by
                    cases boolInnerProd z s <;> simp [paritySign]
              _ = (T.card : ℝ) := by simp
          have hsum_le : |∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i))| ≤
              (B.card : ℝ) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ a : Fin n → Bool, |h a * h (fun i => xor (a i) (z i))|
                = ∑ a : Fin n → Bool, |h a| * |h (fun i => xor (a i) (z i))| := by
                  simp_rw [abs_mul]
              _ ≤ ∑ a : Fin n → Bool, |h a| * 1 := by
                  refine Finset.sum_le_sum fun a _ =>
                    mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                  rw [hh_abs]; split_ifs <;> norm_num
              _ = (B.card : ℝ) := by simp [hh_sum_abs]
          calc ((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
                (∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i)))
              ≤ |((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
                  (∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i)))| := le_abs_self _
            _ = |(∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)| *
                  |∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i))| := abs_mul _ _
            _ ≤ 1 * (B.card : ℝ) := mul_le_mul havg_le1 hsum_le (abs_nonneg _) (by norm_num)
            _ = (B.card : ℝ) := one_mul _
        calc ∑ z ∈ Bad, _ ≤ ∑ _z ∈ Bad, (B.card : ℝ) := Finset.sum_le_sum hterm
          _ = (Bad.card : ℝ) * (B.card : ℝ) := by simp
      have h2 : ∑ z ∈ Finset.univ.filter (fun z => z ∉ Bad),
            ((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
              (∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i))) ≤ ε * (B.card : ℝ) ^ 2 := by
        have hle_good : ∑ z ∈ Finset.univ.filter (fun z => z ∉ Bad),
              ((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
                (∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i))) ≤
            ∑ z ∈ Finset.univ.filter (fun z => z ∉ Bad),
              ε * ∑ a : Fin n → Bool, |h a| * |h (fun i => xor (a i) (z i))| := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hnot : z ∉ Bad := (Finset.mem_filter.mp hz).2
          have hle_ε : |(∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)| ≤ ε := by
            simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
            exact hnot
          have habs_s : |∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i))| ≤
              ∑ a : Fin n → Bool, |h a| * |h (fun i => xor (a i) (z i))| := by
            simpa [abs_mul] using Finset.abs_sum_le_sum_abs
              (fun a : Fin n → Bool => h a * h (fun i => xor (a i) (z i))) Finset.univ
          calc ((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
                (∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i)))
              ≤ |((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
                  (∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i)))| := le_abs_self _
            _ = |(∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)| *
                  |∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i))| := abs_mul _ _
            _ ≤ ε * ∑ a : Fin n → Bool, |h a| * |h (fun i => xor (a i) (z i))| :=
                mul_le_mul hle_ε habs_s (abs_nonneg _) hε0
        refine hle_good.trans ?_
        have hsub : ∑ z ∈ Finset.univ.filter (fun z => z ∉ Bad),
              ε * ∑ a : Fin n → Bool, |h a| * |h (fun i => xor (a i) (z i))| ≤
            ∑ z : Fin n → Bool, ε * ∑ a : Fin n → Bool, |h a| * |h (fun i => xor (a i) (z i))| :=
          Finset.sum_le_univ_sum_of_nonneg fun z =>
            mul_nonneg hε0 (Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
        refine hsub.trans (le_of_eq ?_)
        rw [← Finset.mul_sum, Finset.sum_comm]
        have htot : ∑ a : Fin n → Bool, ∑ z : Fin n → Bool, |h a| * |h (fun i => xor (a i) (z i))| =
            (B.card : ℝ) ^ 2 := by
          have h1 : ∀ a : Fin n → Bool,
              ∑ z : Fin n → Bool, |h a| * |h (fun i => xor (a i) (z i))| =
                |h a| * (B.card : ℝ) := by
            intro a; rw [← Finset.mul_sum]; congr 1
            let ψ : (Fin n → Bool) ≃ (Fin n → Bool) :=
              { toFun := fun z i => xor (a i) (z i)
                invFun := fun y i => xor (a i) (y i)
                left_inv := fun z => by funext i; dsimp only; cases a i <;> cases z i <;> rfl
                right_inv := fun y => by funext i; dsimp only; cases a i <;> cases y i <;> rfl }
            exact (Fintype.sum_equiv ψ _ (fun y => |h y|) (fun _ => rfl)).trans hh_sum_abs
          simp_rw [h1, ← Finset.sum_mul, hh_sum_abs, sq]
        rw [htot]
      linarith
    have hBad_card : (Bad.card : ℝ) ≤ δ * N := hbias.2
    calc (∑ z : Fin n → Bool,
            ((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
              (∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i)))) / (N ^ 2)
        ≤ (ε * (B.card : ℝ) ^ 2 + (Bad.card : ℝ) * (B.card : ℝ)) / (N ^ 2) :=
          div_le_div_of_nonneg_right hsplit (by positivity)
      _ ≤ (ε * (B.card : ℝ) ^ 2 + (δ * N) * (B.card : ℝ)) / (N ^ 2) := by
          refine div_le_div_of_nonneg_right (add_le_add le_rfl ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right hBad_card (Nat.cast_nonneg _)
      _ = ε * β ^ 2 + δ * β := by dsimp only [β]; field_simp
  -- Cauchy–Schwarz on `E_s[g(s) * E_a[h(a) (-1)^{a · s}]]`.
  have hswap_inner :
      (∑ a : Fin n → Bool, h a * avgInner (fun s : ↥T => paritySign (boolInnerProd a s.1)) g) / N =
      (∑ s : ↥T, g s * ((∑ a : Fin n → Bool, h a * paritySign (boolInnerProd a s.1)) / N)) /
        (T.card : ℝ) := by
    simp only [avgInner, hT_eq]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, div_right_comm _ (T.card : ℝ) N]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ => by ring
  have hcs_sq : (β * (2 : ℝ) ^ (-r)) ^ 2 ≤
      ((∑ s : ↥T, (g s) ^ 2) / (T.card : ℝ)) *
      ((∑ s : ↥T, ((∑ a : Fin n → Bool, h a * paritySign (boolInnerProd a s.1)) / N) ^ 2) /
        (T.card : ℝ)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ↥T) g
      (fun s => (∑ a : Fin n → Bool, h a * paritySign (boolInnerProd a s.1)) / N)
    have hdiv := div_le_div_of_nonneg_right hcs (show 0 ≤ (T.card : ℝ) ^ 2 by positivity)
    rw [← div_pow, ← hswap_inner] at hdiv
    rw [sq (T.card : ℝ), ← div_mul_div_comm] at hdiv
    exact (pow_le_pow_left₀ (by positivity) hlow 2).trans hdiv
  have hquad : β ^ 2 * ((2 : ℝ) ^ (-r)) ^ 2 ≤ (2 : ℝ) ^ (2 * ℓ) * (ε * β ^ 2 + δ * β) := by
    rw [← mul_pow]
    exact hcs_sq.trans (mul_le_mul hg_sq h2nd_h (by positivity) (by positivity))
  have hpow_mul : (2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (-r)) ^ 2 = 1 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-r)) 2, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num), show 2 * r + -r * (2 : ℕ) = 0 by push_cast; ring,
      Real.rpow_zero]
  have hpow_add : (2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ (2 * ℓ) = (2 : ℝ) ^ (2 * ℓ + 2 * r) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hmul2r := mul_le_mul_of_nonneg_left hquad (show 0 ≤ (2 : ℝ) ^ (2 * r) by positivity)
  have hL : (2 : ℝ) ^ (2 * r) * (β ^ 2 * ((2 : ℝ) ^ (-r)) ^ 2) = β ^ 2 := by
    calc _ = β ^ 2 * ((2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (-r)) ^ 2) := by ring
      _ = β ^ 2 := by rw [hpow_mul, mul_one]
  have hR : (2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (2 * ℓ) * (ε * β ^ 2 + δ * β)) =
      ((2 : ℝ) ^ (2 * ℓ + 2 * r) * ε) * β ^ 2 + ((2 : ℝ) ^ (2 * ℓ + 2 * r) * δ) * β := by
    rw [← mul_assoc, hpow_add]; ring
  rw [hL, hR] at hmul2r
  have hhalf_β2 : (1 / 2 : ℝ) * β ^ 2 ≤ ((2 : ℝ) ^ (2 * ℓ + 2 * r) * δ) * β := by
    have h1 : ((2 : ℝ) ^ (2 * ℓ + 2 * r) * ε) * β ^ 2 ≤ (1 / 2 : ℝ) * β ^ 2 :=
      mul_le_mul_of_nonneg_right hε_small (sq_nonneg β)
    linarith
  have hβ_le : β ≤ (2 : ℝ) ^ (-k) := by
    have h1 : β * β ≤ (2 * (2 : ℝ) ^ (2 * ℓ + 2 * r) * δ) * β := by nlinarith [sq β]
    have h2 : β ≤ 2 * (2 : ℝ) ^ (2 * ℓ + 2 * r) * δ := le_of_mul_le_mul_right h1 hβ_pos
    exact h2.trans hδ_small
  rw [hN_eq]
  have hfinal := mul_le_mul_of_nonneg_right hβ_le hN_pos.le
  rwa [show β * N = (B.card : ℝ) by dsimp only [β]; field_simp] at hfinal

end Papers.arxiv_2409_07580
