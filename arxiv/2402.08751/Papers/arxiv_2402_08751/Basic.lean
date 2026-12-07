module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kordag Mehmet Kilic, Jin Sima, Jehoshua
   Bruck, "Nearest Neighbor Representations of Neural Circuits", arXiv:2402.08751,
   https://arxiv.org/abs/2402.08751. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Definitions for Nearest Neighbor Representations of Neural Circuits

This module formalizes the foundational definitions from Kordag Mehmet Kilic, Jin Sima, and
Jehoshua Bruck, *Nearest Neighbor Representations of Neural Circuits* (`arXiv:2402.08751`):

* Nearest Neighbor (NN) representations and NN complexity (`NNRep`, `nnComplexity`, Defs. 1–2).
* Rational anchor resolution (`ratResolution`, `vecResolution`, `matResolution`, `RationalNNRep`,
  Def. 3).
* Linear and exact threshold functions (`linearThresholdFn`, `exactThresholdFn`), convex polytopes
  (`polytopeFn`), and linear systems (`linearSystemFn`).
* Symmetric Boolean function intervals (`symProfile`, `intervalCount`, `leftBoundaries`,
  `rightBoundaries`, `bothBoundaries`, Def. 4) on top of `Cslib.BooleanFunction.IsSymmetric`.
* Linear and exact decision lists (`LinearDecisionList`, `ExactDecisionList`, `domGate`),
  regularity conditions (`RegularityConditions`), and explicit benchmark circuits (`andFn`,
  `orFn`, `eqFn`, `compFn`, `ip2Fn`, `ombFn`, `composeDisjoint`).
-/

public section

namespace Papers.arxiv_2402_08751

open Cslib Finset

/-! ### Bit-string embeddings and squared Euclidean distance -/

/-- Embed a single bit as `0` or `1` in a semiring. -/
@[expose] def bitVal {R : Type*} [Zero R] [One R] (b : Bool) : R :=
  if b then 1 else 0

/-- Embed an `n`-bit string into `EuclideanSpace ℝ (Fin n)` with coordinates in `{0, 1}`. -/
@[expose] def bitVecToEucl {n : ℕ} (x : BitString n) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => bitVal (x i))

/-- Embed a rational vector `v : Fin n → ℚ` into `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def ratVecToEucl {n : ℕ} (v : Fin n → ℚ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => (v i : ℝ))

/-- Squared Euclidean distance on `Fin n → ℝ` (and `Fin n → ℚ`). -/
@[expose] def sqDist {R : Type*} [Ring R] {n : ℕ} (u v : Fin n → R) : R :=
  ∑ i : Fin n, (u i - v i) ^ 2

theorem dist_eq_sqrt_sqDist {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    dist u v = Real.sqrt (sqDist (fun i => u.ofLp i) (fun i => v.ofLp i)) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.dist_eq, sq_abs]

theorem dist_lt_dist_iff_sqDist_lt {n : ℕ} (x p q : EuclideanSpace ℝ (Fin n)) :
    dist x p < dist x q ↔
      sqDist (fun i => x.ofLp i) (fun i => p.ofLp i) <
        sqDist (fun i => x.ofLp i) (fun i => q.ofLp i) := by
  rw [dist_eq_sqrt_sqDist, dist_eq_sqrt_sqDist]
  have hp : 0 ≤ sqDist (fun i => x.ofLp i) (fun i => p.ofLp i) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact Real.sqrt_lt_sqrt_iff hp

theorem sqDist_ratVecToEucl {n : ℕ} (x : BitString n) (v : Fin n → ℚ) :
    sqDist (fun i => (bitVecToEucl x).ofLp i) (fun i => (ratVecToEucl v).ofLp i) =
      ((sqDist (fun i => bitVal (R := ℚ) (x i)) v : ℚ) : ℝ) := by
  simp only [sqDist, bitVecToEucl, ratVecToEucl, bitVal, WithLp.equiv_symm_apply]
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> simp

theorem dist_bitVec_ratVec_lt_iff {n : ℕ} (x : BitString n) (p q : Fin n → ℚ) :
    dist (bitVecToEucl x) (ratVecToEucl p) < dist (bitVecToEucl x) (ratVecToEucl q) ↔
      sqDist (fun i => bitVal (R := ℚ) (x i)) p <
        sqDist (fun i => bitVal (R := ℚ) (x i)) q := by
  rw [dist_lt_dist_iff_sqDist_lt, sqDist_ratVecToEucl, sqDist_ratVecToEucl]
  exact Rat.cast_lt (K := ℝ)

theorem ratVecToEucl_injective {n : ℕ} : Function.Injective (@ratVecToEucl n) := by
  intro u v huv
  funext i
  have h := congrFun (congrArg WithLp.ofLp huv) i
  simp only [ratVecToEucl, WithLp.equiv_symm_apply] at h
  exact Rat.cast_injective h

/-! ### Definition 1 & Definition 2: NN Representations and NN Complexity -/

/-- A Nearest Neighbor (NN) representation of a Boolean function `f : BitString n → Bool`
(Definition 1). It consists of disjoint finite sets of positive (`pos`) and negative (`neg`)
anchors in `ℝⁿ` such that every `1`-input is strictly closer to some positive anchor than to
every negative anchor, and every `0`-input is strictly closer to some negative anchor than to
every positive anchor. -/
structure NNRep {n : ℕ} (f : BooleanFunction n) where
  /-- Positive (label `1`) anchors in `ℝⁿ`. -/
  pos : Finset (EuclideanSpace ℝ (Fin n))
  /-- Negative (label `0`) anchors in `ℝⁿ`. -/
  neg : Finset (EuclideanSpace ℝ (Fin n))
  /-- Positive and negative anchor sets are disjoint. -/
  disjoint : Disjoint pos neg
  /-- Separation for positive inputs: `f x = true` has a strictly closer positive anchor. -/
  sep_pos : ∀ x : BitString n, f x = true →
    ∃ p ∈ pos, ∀ q ∈ neg, dist (bitVecToEucl x) p < dist (bitVecToEucl x) q
  /-- Separation for negative inputs: `f x = false` has a strictly closer negative anchor. -/
  sep_neg : ∀ x : BitString n, f x = false →
    ∃ q ∈ neg, ∀ p ∈ pos, dist (bitVecToEucl x) q < dist (bitVecToEucl x) p

/-- The size `|P ∪ N| = |P| + |N|` of an NN representation (Definition 1). -/
@[expose] def NNRep.size {n : ℕ} {f : BooleanFunction n} (r : NNRep f) : ℕ :=
  r.pos.card + r.neg.card

theorem NNRep.size_eq_card_union {n : ℕ} {f : BooleanFunction n}
    [DecidableEq (EuclideanSpace ℝ (Fin n))] (r : NNRep f) :
    r.size = (r.pos ∪ r.neg).card := by
  rw [Finset.card_union_of_disjoint r.disjoint, NNRep.size]

/-- Every NN representation of an `n`-input Boolean function has at least `1` anchor. -/
theorem NNRep.one_le_size {n : ℕ} {f : BooleanFunction n} (r : NNRep f) : 1 ≤ r.size := by
  let x₀ : BitString n := fun _ => false
  cases hx : f x₀ with
  | true =>
    obtain ⟨p, hp, _⟩ := r.sep_pos x₀ hx
    have hpos : 1 ≤ r.pos.card := Finset.card_pos.mpr ⟨p, hp⟩
    exact Nat.le_trans hpos (Nat.le_add_right _ _)
  | false =>
    obtain ⟨q, hq, _⟩ := r.sep_neg x₀ hx
    have hneg : 1 ≤ r.neg.card := Finset.card_pos.mpr ⟨q, hq⟩
    exact Nat.le_trans hneg (Nat.le_add_left _ _)

/-- Swapping positive and negative anchors represents the negated Boolean function. -/
def NNRep.negate {n : ℕ} {f : BooleanFunction n} (r : NNRep f) :
    NNRep (fun x => !f x) where
  pos := r.neg
  neg := r.pos
  disjoint := r.disjoint.symm
  sep_pos x hx := r.sep_neg x (by simpa using hx)
  sep_neg x hx := r.sep_pos x (by simpa using hx)

@[simp] theorem NNRep.size_negate {n : ℕ} {f : BooleanFunction n} (r : NNRep f) :
    r.negate.size = r.size :=
  Nat.add_comm r.neg.card r.pos.card

/-- Every Boolean function admits a trivial NN representation of size `2 ^ n` using all binary
input vectors as anchors. -/
noncomputable def NNRep.trivial {n : ℕ} (f : BooleanFunction n) : NNRep f := by
  classical
  refine
    { pos := (Finset.univ.filter fun x : BitString n => f x = true).image bitVecToEucl
      neg := (Finset.univ.filter fun x : BitString n => f x = false).image bitVecToEucl
      disjoint := ?_
      sep_pos := ?_
      sep_neg := ?_ }
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨y, hy, hxy⟩
    have hEq : x = y := by
      funext i
      have hi := congrFun (congrArg WithLp.ofLp hxy) i
      simp only [bitVecToEucl, bitVal, WithLp.equiv_symm_apply] at hi
      cases hx' : x i <;> cases hy' : y i <;> simp [hx', hy'] at hi ⊢
    subst hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rw [hx] at hy
    exact Bool.noConfusion hy
  · intro x hx
    refine ⟨bitVecToEucl x, Finset.mem_image.mpr ⟨x, by simp [hx], rfl⟩, fun q hq => ?_⟩
    rcases Finset.mem_image.mp hq with ⟨y, hy, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [dist_self, dist_pos]
    intro hEq
    have : x = y := by
      funext i
      have hi := congrFun (congrArg WithLp.ofLp hEq) i
      simp only [bitVecToEucl, bitVal, WithLp.equiv_symm_apply] at hi
      cases hx' : x i <;> cases hy' : y i <;> simp [hx', hy'] at hi ⊢
    subst this
    rw [hx] at hy
    exact Bool.noConfusion hy
  · intro x hx
    refine ⟨bitVecToEucl x, Finset.mem_image.mpr ⟨x, by simp [hx], rfl⟩, fun p hp => ?_⟩
    rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [dist_self, dist_pos]
    intro hEq
    have : x = y := by
      funext i
      have hi := congrFun (congrArg WithLp.ofLp hEq) i
      simp only [bitVecToEucl, bitVal, WithLp.equiv_symm_apply] at hi
      cases hx' : x i <;> cases hy' : y i <;> simp [hx', hy'] at hi ⊢
    subst this
    rw [hx] at hy
    exact Bool.noConfusion hy

/-- Nearest Neighbor complexity `NN(f)`: the minimum size over all NN representations of `f`
(Definition 2). -/
noncomputable def nnComplexity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  sInf { s : ℕ | ∃ r : NNRep f, r.size = s }

theorem nnComplexity_le {n : ℕ} {f : BooleanFunction n} (r : NNRep f) :
    nnComplexity f ≤ r.size :=
  Nat.sInf_le ⟨r, rfl⟩

theorem exists_nnRep_size_eq_nnComplexity {n : ℕ} (f : BooleanFunction n) :
    ∃ r : NNRep f, r.size = nnComplexity f :=
  Nat.sInf_mem (s := { s : ℕ | ∃ r : NNRep f, r.size = s })
    ⟨(NNRep.trivial f).size, NNRep.trivial f, rfl⟩

theorem one_le_nnComplexity {n : ℕ} (f : BooleanFunction n) : 1 ≤ nnComplexity f := by
  obtain ⟨r, hr⟩ := exists_nnRep_size_eq_nnComplexity f
  rw [← hr]
  exact r.one_le_size

/-! ### Definition 3: Resolution of Rational Numbers, Vectors, Matrices, and NN Representations -/

/-- The resolution `RES(q)` of a reduced rational `q = a / b` (`a = q.num`, `b = q.den > 0`),
defined as `⌈max(log₂(|a| + 1), log₂(b + 1))⌉` (Definition 3). Using `|a| + 1` makes the quantity
canonical and sign-invariant while agreeing with `|a + 1|` for all `a ≥ 0` and dominating
`|a + 1|` everywhere. -/
noncomputable def ratResolution (q : ℚ) : ℕ :=
  Nat.ceil (max (Real.logb 2 ((q.num.natAbs : ℝ) + 1)) (Real.logb 2 ((q.den : ℝ) + 1)))

private theorem nat_ceil_logb_two_eq_clog (k : ℕ) (hk : 1 ≤ k) :
    Nat.ceil (Real.logb 2 (k : ℝ)) = Nat.clog 2 k := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    have hle : (k : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 k := by
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) k
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    calc
      Real.logb 2 (k : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ Nat.clog 2 k) :=
        Real.logb_le_logb_of_le (by norm_num) hkpos hle
      _ = (Nat.clog 2 k : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  · rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
    have hlog : Real.logb 2 (k : ℝ) ≤ (Nat.ceil (Real.logb 2 (k : ℝ)) : ℝ) :=
      Nat.le_ceil _
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hpow : (k : ℝ) ≤ (2 : ℝ) ^ Nat.ceil (Real.logb 2 (k : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
      rw [Real.rpow_logb (by norm_num) (by norm_num) hkpos, Real.rpow_natCast] at h1
      exact h1
    exact_mod_cast hpow

private theorem nat_ceil_max (a b : ℝ) : Nat.ceil (max a b) = max (Nat.ceil a) (Nat.ceil b) := by
  apply le_antisymm
  · rw [Nat.ceil_le, max_le_iff]
    exact ⟨le_trans (Nat.le_ceil a) (by exact_mod_cast le_max_left (Nat.ceil a) (Nat.ceil b)),
      le_trans (Nat.le_ceil b) (by exact_mod_cast le_max_right (Nat.ceil a) (Nat.ceil b))⟩
  · exact max_le (Nat.ceil_mono (le_max_left a b)) (Nat.ceil_mono (le_max_right a b))

private theorem clog_two_two : Nat.clog 2 2 = 1 := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
  · by_contra h
    have h0 : Nat.clog 2 2 = 0 := by omega
    have hle := Nat.le_pow_clog (by norm_num : 1 < 2) 2
    rw [h0] at hle; omega

private theorem clog_two_three : Nat.clog 2 3 = 2 := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]; norm_num
  · by_contra h
    have h1 : Nat.clog 2 3 ≤ 1 := by omega
    have hle := Nat.le_pow_clog (by norm_num : 1 < 2) 3
    have hpow : 2 ^ Nat.clog 2 3 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) h1
    omega

theorem ratResolution_eq_max_clog (q : ℚ) :
    ratResolution q = max (Nat.clog 2 (q.num.natAbs + 1)) (Nat.clog 2 (q.den + 1)) := by
  unfold ratResolution
  rw [nat_ceil_max]
  have h1 : Nat.ceil (Real.logb 2 ((q.num.natAbs : ℝ) + 1)) = Nat.clog 2 (q.num.natAbs + 1) := by
    have := nat_ceil_logb_two_eq_clog (q.num.natAbs + 1) (Nat.succ_pos _)
    simpa [Nat.cast_add, Nat.cast_one] using this
  have h2 : Nat.ceil (Real.logb 2 ((q.den : ℝ) + 1)) = Nat.clog 2 (q.den + 1) := by
    have := nat_ceil_logb_two_eq_clog (q.den + 1) (Nat.succ_pos _)
    simpa [Nat.cast_add, Nat.cast_one] using this
  rw [h1, h2]

theorem one_le_ratResolution (q : ℚ) : 1 ≤ ratResolution q := by
  rw [ratResolution_eq_max_clog]
  have hden : 2 ≤ q.den + 1 := Nat.succ_le_succ q.pos
  have hclog : 1 ≤ Nat.clog 2 (q.den + 1) := by
    rw [← clog_two_two]
    exact Nat.clog_mono_right 2 hden
  exact le_trans hclog (le_max_right _ _)

theorem ratResolution_le_iff (q : ℚ) (r : ℕ) :
    ratResolution q ≤ r ↔ q.num.natAbs + 1 ≤ 2 ^ r ∧ q.den + 1 ≤ 2 ^ r := by
  rw [ratResolution_eq_max_clog, max_le_iff,
    Nat.clog_le_iff_le_pow (by norm_num : 1 < 2),
    Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]

theorem ratResolution_div_le (a : ℤ) (b : ℕ) (hb : 0 < b) (r : ℕ)
    (ha : a.natAbs + 1 ≤ 2 ^ r) (hb' : b + 1 ≤ 2 ^ r) :
    ratResolution ((a : ℚ) / (b : ℚ)) ≤ r := by
  rw [ratResolution_le_iff]
  have hq : ((a : ℚ) / (b : ℚ)) = Rat.divInt a (b : ℤ) := by
    rw [Rat.divInt_eq_div]
    simp
  have hcross : (Rat.divInt a (b : ℤ)).num * (b : ℤ) = a * ((Rat.divInt a (b : ℤ)).den : ℤ) := by
    have h1 : ((Rat.divInt a (b : ℤ) : ℚ) * (b : ℚ)) = (a : ℚ) := by
      rw [← hq, div_mul_cancel₀ _ (by exact_mod_cast hb.ne')]
    have h2 := congrArg (fun x : ℚ => x * ((Rat.divInt a (b : ℤ)).den : ℚ)) h1
    change ((Rat.divInt a (b : ℤ) : ℚ) * (b : ℚ)) * ((Rat.divInt a (b : ℤ)).den : ℚ) =
      (a : ℚ) * ((Rat.divInt a (b : ℤ)).den : ℚ) at h2
    rw [mul_right_comm, Rat.mul_den_eq_num] at h2
    exact_mod_cast h2
  have hnat : (Rat.divInt a (b : ℤ)).num.natAbs * b = a.natAbs * (Rat.divInt a (b : ℤ)).den := by
    have := congrArg Int.natAbs hcross
    simpa [Int.natAbs_mul] using this
  have hnum : ((a : ℚ) / (b : ℚ)).num.natAbs ≤ a.natAbs := by
    rw [hq]
    have hcop : Nat.Coprime (Rat.divInt a (b : ℤ)).num.natAbs (Rat.divInt a (b : ℤ)).den :=
      (Rat.divInt a (b : ℤ)).reduced
    have hdvd : (Rat.divInt a (b : ℤ)).num.natAbs ∣ a.natAbs :=
      hcop.dvd_of_dvd_mul_right ⟨b, hnat.symm⟩
    rcases eq_or_ne a.natAbs 0 with ha0 | ha0
    · have : a = 0 := Int.natAbs_eq_zero.mp ha0
      simp [this]
    · exact Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hdvd
  have hden : ((a : ℚ) / (b : ℚ)).den ≤ b := by
    rw [hq]
    have hcop : Nat.Coprime (Rat.divInt a (b : ℤ)).den (Rat.divInt a (b : ℤ)).num.natAbs :=
      (Rat.divInt a (b : ℤ)).reduced.symm
    have hdvd : (Rat.divInt a (b : ℤ)).den ∣ b :=
      hcop.dvd_of_dvd_mul_left ⟨a.natAbs, by linarith [hnat]⟩
    exact Nat.le_of_dvd hb hdvd
  exact ⟨by omega, by omega⟩

theorem ratResolution_intCast (k : ℤ) :
    ratResolution (k : ℚ) = max (Nat.clog 2 (k.natAbs + 1)) 1 := by
  rw [ratResolution_eq_max_clog]
  simp [clog_two_two]

theorem natAbs_add_one_le_two_pow_ratResolution (q : ℚ) :
    q.num.natAbs + 1 ≤ 2 ^ ratResolution q :=
  ((ratResolution_le_iff q (ratResolution q)).mp le_rfl).1

theorem den_add_one_le_two_pow_ratResolution (q : ℚ) :
    q.den + 1 ≤ 2 ^ ratResolution q :=
  ((ratResolution_le_iff q (ratResolution q)).mp le_rfl).2

theorem ratResolution_zero : ratResolution 0 = 1 := by
  rw [ratResolution_eq_max_clog]
  simp [clog_two_two]

theorem ratResolution_one : ratResolution 1 = 1 := by
  rw [ratResolution_eq_max_clog]
  simp [clog_two_two]

theorem ratResolution_half : ratResolution (1 / 2 : ℚ) = 2 := by
  rw [ratResolution_eq_max_clog]
  have h1 : (1 / 2 : ℚ).num = 1 := by norm_num
  have h2 : (1 / 2 : ℚ).den = 2 := by norm_num
  rw [h1, h2]
  simp [clog_two_two, clog_two_three]

theorem ratResolution_neg (q : ℚ) : ratResolution (-q) = ratResolution q := by
  simp [ratResolution_eq_max_clog, Rat.neg_num, Rat.neg_den]

theorem ratResolution_neg_one : ratResolution (-1) = 1 := by
  rw [show (-1 : ℚ) = -(1 : ℚ) from rfl, ratResolution_neg, ratResolution_one]

theorem ratResolution_neg_two : ratResolution (-2) = 2 := by
  rw [show (-2 : ℚ) = -(2 : ℚ) from rfl, ratResolution_neg]
  have h2 : ratResolution (2 : ℚ) = 2 := by
    rw [show (2 : ℚ) = ((2 : ℤ) : ℚ) from rfl, ratResolution_intCast]
    simp [clog_two_three]
  exact h2

theorem abs_num_add_one_le_natAbs_add_one (q : ℚ) :
    |(q.num : ℝ) + 1| ≤ (q.num.natAbs : ℝ) + 1 := by
  calc
    |(q.num : ℝ) + 1| ≤ |(q.num : ℝ)| + |(1 : ℝ)| := abs_add_le _ _
    _ = (q.num.natAbs : ℝ) + 1 := by simp [Int.cast_abs]

/-- Literal `|a + 1|` from Definition 3 (`main.tex:223`) vanishes at `a = -1` (hitting `log₂ 0`)
and differs on `±2`, unlike `ratResolution`. -/
theorem ratResolution_literal_num_defect :
    |((-1 : ℤ) : ℝ) + 1| = 0 ∧ |((-2 : ℤ) : ℝ) + 1| < |((2 : ℤ) : ℝ) + 1| := by
  norm_num

/-- Resolution of a rational vector `v : Fin m → ℚ`. -/
noncomputable def vecResolution {m : ℕ} (v : Fin m → ℚ) : ℕ :=
  Finset.univ.sup fun i => ratResolution (v i)

theorem vecResolution_le_iff {m : ℕ} {v : Fin m → ℚ} {B : ℕ} :
    vecResolution v ≤ B ↔ ∀ i : Fin m, ratResolution (v i) ≤ B := by
  simp [vecResolution]

theorem ratResolution_le_vecResolution {m : ℕ} (v : Fin m → ℚ) (i : Fin m) :
    ratResolution (v i) ≤ vecResolution v :=
  Finset.le_sup (f := fun k => ratResolution (v k)) (Finset.mem_univ i)

/-- Resolution of a rational matrix `A : Matrix (Fin m) (Fin n) ℚ` (Definition 3). -/
noncomputable def matResolution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : ℕ :=
  Finset.univ.sup fun p : Fin m × Fin n => ratResolution (A p.1 p.2)

/-- Diagonal of `A Aᵀ`, i.e., the vector of squared Euclidean norms of the rows of `A`. -/
@[expose] def diagGram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Fin m → ℚ :=
  fun i => ((∑ j : Fin n, (A i j) ^ 2 : ℤ) : ℚ)

theorem row_sqNorm_add_one_le_two_pow_vecResolution {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) :
    (∑ j : Fin n, (A i j).natAbs ^ 2) + 1 ≤ 2 ^ vecResolution (diagGram A) := by
  have hle : ratResolution (diagGram A i) ≤ vecResolution (diagGram A) :=
    Finset.le_sup (f := fun k => ratResolution (diagGram A k)) (Finset.mem_univ i)
  have h1 := natAbs_add_one_le_two_pow_ratResolution (diagGram A i)
  have hnum : (diagGram A i).num.natAbs = ∑ j : Fin n, (A i j).natAbs ^ 2 := by
    simp only [diagGram, Rat.num_intCast]
    have hnonneg : (0 : ℤ) ≤ ∑ j : Fin n, (A i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcast : ((∑ j : Fin n, (A i j).natAbs ^ 2 : ℕ) : ℤ) = ∑ j : Fin n, (A i j) ^ 2 := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
    have hnat : ((∑ j : Fin n, (A i j) ^ 2).natAbs : ℤ) = ∑ j : Fin n, (A i j) ^ 2 :=
      Int.natAbs_of_nonneg hnonneg
    exact_mod_cast hnat.trans hcast.symm
  rw [hnum] at h1
  exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) hle)

theorem one_le_vecResolution {m : ℕ} (hm : 0 < m) (v : Fin m → ℚ) :
    1 ≤ vecResolution v := by
  have hi : Fin m := ⟨0, hm⟩
  exact le_trans (one_le_ratResolution (v hi))
    (Finset.le_sup (f := fun k => ratResolution (v k)) (Finset.mem_univ hi))

/-- A rational Nearest Neighbor representation of a Boolean function `f : BitString n → Bool`.
This bundles disjoint finite sets of rational anchors in `ℚⁿ` together with strict Euclidean
nearest-neighbor separation, enabling direct resolution measurement (Definition 3) and canonical
coercion to a real `NNRep f`. -/
structure RationalNNRep {n : ℕ} (f : BooleanFunction n) where
  /-- Positive (label `1`) rational anchors in `ℚⁿ`. -/
  pos : Finset (Fin n → ℚ)
  /-- Negative (label `0`) rational anchors in `ℚⁿ`. -/
  neg : Finset (Fin n → ℚ)
  /-- Positive and negative anchor sets are disjoint. -/
  disjoint : Disjoint pos neg
  /-- Separation for positive inputs. -/
  sep_pos : ∀ x : BitString n, f x = true →
    ∃ p ∈ pos, ∀ q ∈ neg,
      dist (bitVecToEucl x) (ratVecToEucl p) < dist (bitVecToEucl x) (ratVecToEucl q)
  /-- Separation for negative inputs. -/
  sep_neg : ∀ x : BitString n, f x = false →
    ∃ q ∈ neg, ∀ p ∈ pos,
      dist (bitVecToEucl x) (ratVecToEucl q) < dist (bitVecToEucl x) (ratVecToEucl p)

/-- The size `|P| + |N|` of a rational NN representation. -/
@[expose] def RationalNNRep.size {n : ℕ} {f : BooleanFunction n} (r : RationalNNRep f) : ℕ :=
  r.pos.card + r.neg.card

/-- The resolution of a rational NN representation: the maximum `ratResolution` over all entries
of all anchors (Definition 3). -/
noncomputable def RationalNNRep.resolution {n : ℕ} {f : BooleanFunction n}
    (r : RationalNNRep f) : ℕ :=
  (r.pos ∪ r.neg).sup fun a => Finset.univ.sup fun j => ratResolution (a j)

/-- Embed a rational NN representation as a real `NNRep f` of the same size. -/
noncomputable def RationalNNRep.toNNRep {n : ℕ} {f : BooleanFunction n}
    (r : RationalNNRep f) : NNRep f := by
  classical
  refine
    { pos := r.pos.image ratVecToEucl
      neg := r.neg.image ratVecToEucl
      disjoint := ?_
      sep_pos := ?_
      sep_neg := ?_ }
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨q, hq, hEq⟩
    have hqp : q = p := ratVecToEucl_injective hEq
    subst hqp
    exact Finset.disjoint_left.mp r.disjoint hp hq
  · intro x hx
    obtain ⟨p, hp, hsep⟩ := r.sep_pos x hx
    refine ⟨ratVecToEucl p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, fun v hv => ?_⟩
    rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
    exact hsep q hq
  · intro x hx
    obtain ⟨q, hq, hsep⟩ := r.sep_neg x hx
    refine ⟨ratVecToEucl q, Finset.mem_image.mpr ⟨q, hq, rfl⟩, fun v hv => ?_⟩
    rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
    exact hsep p hp

@[simp] theorem RationalNNRep.size_toNNRep {n : ℕ} {f : BooleanFunction n}
    (r : RationalNNRep f) : r.toNNRep.size = r.size := by
  classical
  simp only [RationalNNRep.toNNRep, NNRep.size, RationalNNRep.size]
  rw [Finset.card_image_of_injective r.pos ratVecToEucl_injective,
    Finset.card_image_of_injective r.neg ratVecToEucl_injective]

theorem RationalNNRep.nnComplexity_le {n : ℕ} {f : BooleanFunction n} (r : RationalNNRep f) :
    nnComplexity f ≤ r.size := by
  rw [← r.size_toNNRep]
  exact Papers.arxiv_2402_08751.nnComplexity_le r.toNNRep

theorem RationalNNRep.resolution_le {n : ℕ} {f : BooleanFunction n} (r : RationalNNRep f)
    {B : ℕ} (hP : ∀ p ∈ r.pos, ∀ j, ratResolution (p j) ≤ B)
    (hN : ∀ q ∈ r.neg, ∀ j, ratResolution (q j) ≤ B) :
    r.resolution ≤ B := by
  unfold RationalNNRep.resolution
  rw [Finset.sup_le_iff]
  intro a ha
  rw [Finset.sup_le_iff]
  intro j _
  rcases Finset.mem_union.mp (ha : a ∈ r.pos ∪ r.neg) with hp | hq
  · exact hP a hp j
  · exact hN a hq j

/-- Negating labels in a `RationalNNRep` preserves size and resolution. -/
def RationalNNRep.negate {n : ℕ} {f : BooleanFunction n} (r : RationalNNRep f) :
    RationalNNRep (fun x => !f x) where
  pos := r.neg
  neg := r.pos
  disjoint := r.disjoint.symm
  sep_pos x hx := r.sep_neg x (by simpa using hx)
  sep_neg x hx := r.sep_pos x (by simpa using hx)

@[simp] theorem RationalNNRep.size_negate {n : ℕ} {f : BooleanFunction n}
    (r : RationalNNRep f) : r.negate.size = r.size :=
  Nat.add_comm r.neg.card r.pos.card

@[simp] theorem RationalNNRep.resolution_negate {n : ℕ} {f : BooleanFunction n}
    (r : RationalNNRep f) : r.negate.resolution = r.resolution := by
  simp only [RationalNNRep.resolution, RationalNNRep.negate, Finset.union_comm]

/-- Construct a `RationalNNRep` for a constant Boolean function using a single zero anchor
(size `1`, resolution `≤ 1`). -/
def RationalNNRep.const {n : ℕ} (c : Bool) : RationalNNRep (fun _ : BitString n => c) :=
  match c with
  | true =>
    { pos := {fun _ => 0}
      neg := ∅
      disjoint := Finset.disjoint_empty_right _
      sep_pos := fun _ _ =>
        ⟨fun _ => 0, Finset.mem_singleton_self _, fun _ hq => absurd hq (Finset.notMem_empty _)⟩
      sep_neg := fun _ h => Bool.noConfusion h }
  | false =>
    { pos := ∅
      neg := {fun _ => 0}
      disjoint := Finset.disjoint_empty_left _
      sep_pos := fun _ h => Bool.noConfusion h
      sep_neg := fun _ _ =>
        ⟨fun _ => 0, Finset.mem_singleton_self _, fun _ hp => absurd hp (Finset.notMem_empty _)⟩ }

@[simp] theorem RationalNNRep.size_const {n : ℕ} (c : Bool) :
    (RationalNNRep.const (n := n) c).size = 1 := by
  cases c <;> simp [RationalNNRep.const, RationalNNRep.size]

theorem RationalNNRep.resolution_const_le {n : ℕ} (c : Bool) :
    (RationalNNRep.const (n := n) c).resolution ≤ 1 := by
  cases c with
  | true =>
    apply RationalNNRep.resolution_le
    · intro p hp j
      rw [Finset.mem_singleton.mp hp]
      exact ratResolution_zero.le
    · intro _ hq; exact absurd hq (Finset.notMem_empty _)
  | false =>
    apply RationalNNRep.resolution_le
    · intro _ hp; exact absurd hp (Finset.notMem_empty _)
    · intro q hq j
      rw [Finset.mem_singleton.mp hq]
      exact ratResolution_zero.le

/-- Build a `RationalNNRep f` from an indexed family of rational anchors `anchor : ι → Fin n → ℚ`
with Boolean labels `label : ι → Bool`. -/
def RationalNNRep.ofIndexed {n : ℕ} {ι : Type*} [Fintype ι]
    {f : BooleanFunction n} (anchor : ι → Fin n → ℚ) (label : ι → Bool)
    (hdisj : ∀ i j, label i = true → label j = false → anchor i ≠ anchor j)
    (hsep : ∀ x : BitString n, ∃ i : ι, label i = f x ∧
      ∀ j : ι, label j ≠ f x →
        sqDist (fun k => bitVal (R := ℚ) (x k)) (anchor i) <
          sqDist (fun k => bitVal (R := ℚ) (x k)) (anchor j)) :
    RationalNNRep f where
  pos := (Finset.univ.filter fun i => label i = true).image anchor
  neg := (Finset.univ.filter fun i => label i = false).image anchor
  disjoint := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨j, hj, hEq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hdisj i j hi hj hEq.symm
  sep_pos x hx := by
    obtain ⟨i, hi, hlt⟩ := hsep x
    rw [hx] at hi
    refine ⟨anchor i, Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩, fun q hq => ?_⟩
    rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [dist_bitVec_ratVec_lt_iff]
    exact hlt j (by rw [hj, hx]; decide)
  sep_neg x hx := by
    obtain ⟨i, hi, hlt⟩ := hsep x
    rw [hx] at hi
    refine ⟨anchor i, Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩, fun p hp => ?_⟩
    rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [dist_bitVec_ratVec_lt_iff]
    exact hlt j (by rw [hj, hx]; decide)

theorem RationalNNRep.size_ofIndexed_le {n : ℕ} {ι : Type*} [Fintype ι]
    {f : BooleanFunction n} (anchor : ι → Fin n → ℚ) (label : ι → Bool)
    (hdisj : ∀ i j, label i = true → label j = false → anchor i ≠ anchor j)
    (hsep : ∀ x : BitString n, ∃ i : ι, label i = f x ∧
      ∀ j : ι, label j ≠ f x →
        sqDist (fun k => bitVal (R := ℚ) (x k)) (anchor i) <
          sqDist (fun k => bitVal (R := ℚ) (x k)) (anchor j)) :
    (RationalNNRep.ofIndexed anchor label hdisj hsep).size ≤ Fintype.card ι := by
  unfold RationalNNRep.size RationalNNRep.ofIndexed
  dsimp only
  calc
    ((Finset.univ.filter fun i => label i = true).image anchor).card +
        ((Finset.univ.filter fun i => label i = false).image anchor).card
      ≤ (Finset.univ.filter fun i => label i = true).card +
          (Finset.univ.filter fun i => label i = false).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = Fintype.card ι := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
          (fun i => label i = true)
        simpa [Bool.not_eq_true] using h

theorem RationalNNRep.size_ofIndexed_eq {n : ℕ} {ι : Type*} [Fintype ι]
    {f : BooleanFunction n} (anchor : ι → Fin n → ℚ) (label : ι → Bool)
    (hinj : Function.Injective anchor)
    (hdisj : ∀ i j, label i = true → label j = false → anchor i ≠ anchor j)
    (hsep : ∀ x : BitString n, ∃ i : ι, label i = f x ∧
      ∀ j : ι, label j ≠ f x →
        sqDist (fun k => bitVal (R := ℚ) (x k)) (anchor i) <
          sqDist (fun k => bitVal (R := ℚ) (x k)) (anchor j)) :
    (RationalNNRep.ofIndexed anchor label hdisj hsep).size = Fintype.card ι := by
  unfold RationalNNRep.size RationalNNRep.ofIndexed
  dsimp only
  rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (fun i => label i = true)
  simpa [Bool.not_eq_true] using h

theorem RationalNNRep.resolution_ofIndexed_le {n : ℕ} {ι : Type*} [Fintype ι]
    {f : BooleanFunction n} (anchor : ι → Fin n → ℚ) (label : ι → Bool)
    (hdisj : ∀ i j, label i = true → label j = false → anchor i ≠ anchor j)
    (hsep : ∀ x : BitString n, ∃ i : ι, label i = f x ∧
      ∀ j : ι, label j ≠ f x →
        sqDist (fun k => bitVal (R := ℚ) (x k)) (anchor i) <
          sqDist (fun k => bitVal (R := ℚ) (x k)) (anchor j))
    {B : ℕ} (hB : ∀ i j, ratResolution (anchor i j) ≤ B) :
    (RationalNNRep.ofIndexed anchor label hdisj hsep).resolution ≤ B := by
  apply RationalNNRep.resolution_le
  · intro p hp j
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact hB i j
  · intro q hq j
    rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
    exact hB i j

theorem RationalNNRep.mem_pos_union_neg_ofIndexed {n : ℕ} {ι : Type*} [Fintype ι]
    {f : BooleanFunction n} (anchor : ι → Fin n → ℚ) (label : ι → Bool)
    (hdisj : ∀ i j, label i = true → label j = false → anchor i ≠ anchor j)
    (hsep : ∀ x : BitString n, ∃ i : ι, label i = f x ∧
      ∀ j : ι, label j ≠ f x →
        sqDist (fun k => bitVal (R := ℚ) (x k)) (anchor i) <
          sqDist (fun k => bitVal (R := ℚ) (x k)) (anchor j))
    {p : Fin n → ℚ}
    (hp : p ∈ (RationalNNRep.ofIndexed anchor label hdisj hsep).pos ∪
      (RationalNNRep.ofIndexed anchor label hdisj hsep).neg) :
    ∃ i : ι, anchor i = p := by
  unfold RationalNNRep.ofIndexed at hp
  dsimp only at hp
  rcases Finset.mem_union.mp hp with hp1 | hp2
  · rcases Finset.mem_image.mp hp1 with ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩
  · rcases Finset.mem_image.mp hp2 with ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩

/-- Transport a `RationalNNRep` across an extensional equality of Boolean functions. -/
def RationalNNRep.congr {n : ℕ} {f g : BooleanFunction n} (h : ∀ x, f x = g x)
    (r : RationalNNRep f) : RationalNNRep g where
  pos := r.pos
  neg := r.neg
  disjoint := r.disjoint
  sep_pos x hx := r.sep_pos x (by rw [h x]; exact hx)
  sep_neg x hx := r.sep_neg x (by rw [h x]; exact hx)

@[simp] theorem RationalNNRep.size_congr {n : ℕ} {f g : BooleanFunction n}
    (h : ∀ x, f x = g x) (r : RationalNNRep f) : (r.congr h).size = r.size := by
  have hpos : (r.congr h).pos = r.pos := by simp [RationalNNRep.congr]
  have hneg : (r.congr h).neg = r.neg := by simp [RationalNNRep.congr]
  simp [RationalNNRep.size, hpos, hneg]

@[simp] theorem RationalNNRep.resolution_congr {n : ℕ} {f g : BooleanFunction n}
    (h : ∀ x, f x = g x) (r : RationalNNRep f) :
    (r.congr h).resolution = r.resolution := by
  have hpos : (r.congr h).pos = r.pos := by simp [RationalNNRep.congr]
  have hneg : (r.congr h).neg = r.neg := by simp [RationalNNRep.congr]
  simp [RationalNNRep.resolution, hpos, hneg]

/-! ### Threshold Functions, Polytopes, and Regularity Conditions -/

/-- Integer dot product `wᵀ x` for `w : Fin n → ℤ` and binary input `x : BitString n`. -/
@[expose] def dotBit {n : ℕ} (w : Fin n → ℤ) (x : BitString n) : ℤ :=
  ∑ j : Fin n, w j * bitVal (x j)

/-- A linear threshold function `𝟙{wᵀ x ≥ b}` (Section 1). -/
@[expose] def linearThresholdFn {n : ℕ} (w : Fin n → ℤ) (b : ℤ) : BooleanFunction n :=
  fun x => decide (b ≤ dotBit w x)

/-- An exact threshold function `𝟙{wᵀ x = b}` (Section 1). -/
@[expose] def exactThresholdFn {n : ℕ} (w : Fin n → ℤ) (b : ℤ) : BooleanFunction n :=
  fun x => decide (dotBit w x = b)

/-- Predicate stating that `f` is a linear threshold function (`f ∈ LT`). -/
@[expose] def IsLinearThreshold {n : ℕ} (f : BooleanFunction n) : Prop :=
  ∃ (w : Fin n → ℤ) (b : ℤ), ∀ x, f x = linearThresholdFn w b x

/-- Predicate stating that `f` is an exact threshold function (`f ∈ ELT`). -/
@[expose] def IsExactThreshold {n : ℕ} (f : BooleanFunction n) : Prop :=
  ∃ (w : Fin n → ℤ) (b : ℤ), ∀ x, f x = exactThresholdFn w b x

/-- Membership function of a convex polytope `𝟙{A x ≤ b}` (`AND_m ∘ LT_n`, Section 2). -/
@[expose] def polytopeFn {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    BooleanFunction n :=
  fun x => decide (∀ i : Fin m, dotBit (A i) x ≤ b i)

/-- Membership function of a system of linear equations `𝟙{A x = b}` (`AND_m ∘ ELT_n`,
Corollary 1.1). -/
@[expose] def linearSystemFn {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    BooleanFunction n :=
  fun x => decide (∀ i : Fin m, dotBit (A i) x = b i)

/-- Depth-2 circuit with top gate `g` over `m` bottom exact threshold gates (`g ∘ ELT`). -/
@[expose] def symEltCircuit {m n : ℕ} (g : BooleanFunction m)
    (W : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : BooleanFunction n :=
  fun x => g (fun i => exactThresholdFn (W i) (b i) x)

/-- Depth-2 circuit with top gate `g` over `m` bottom linear threshold gates (`g ∘ LT`). -/
@[expose] def symLtCircuit {m n : ℕ} (g : BooleanFunction m)
    (W : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : BooleanFunction n :=
  fun x => g (fun i => linearThresholdFn (W i) (b i) x)

/-- The three regularity conditions of Section 3 on a first-layer weight matrix `W ∈ ℤ^{m×n}`
and bias vector `b ∈ ℤ^m`:
1. All rows of `W` have the same squared Euclidean norm.
2. Distinct rows of `W` are mutually orthogonal (`Wᵢᵀ Wⱼ = 0` for `i ≠ j`).
3. There exists a binary vector `X* ∈ {0, 1}^n` satisfying `W X* = b`. -/
structure RegularityConditions {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : Prop where
  /-- Common squared Euclidean norm across all rows. -/
  same_norm : ∀ i j : Fin m, ∑ k : Fin n, (W i k) ^ 2 = ∑ k : Fin n, (W j k) ^ 2
  /-- Pairwise orthogonality of distinct rows. -/
  orthogonal : ∀ i j : Fin m, i ≠ j → ∑ k : Fin n, W i k * W j k = 0
  /-- Existence of a binary vector `X*` satisfying `W X* = b`. -/
  feasible : ∃ xStar : BitString n, ∀ i : Fin m, dotBit (W i) xStar = b i

theorem dotBit_abs_le_sqNorm {n : ℕ} (w : Fin n → ℤ) (x : BitString n) :
    |dotBit w x| ≤ ∑ j : Fin n, (w j) ^ 2 := by
  calc
    |dotBit w x| = |∑ j : Fin n, w j * bitVal (x j)| := rfl
    _ ≤ ∑ j : Fin n, |w j * bitVal (x j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, (w j) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      cases x j with
      | false => simp [bitVal, sq_nonneg]
      | true =>
        simp only [bitVal, ↓reduceIte, mul_one]
        have h1 : |w j| ≤ |w j| * |w j| := by
          rcases eq_or_ne (w j) 0 with h0 | h0
          · simp [h0]
          · have hge : 1 ≤ |w j| := Int.one_le_abs h0
            nlinarith
        simpa [sq_abs, sq] using h1

theorem dotBit_sub_abs_le_sqNorm {n : ℕ} (w : Fin n → ℤ) (x y : BitString n) :
    |dotBit w x - dotBit w y| ≤ ∑ j : Fin n, (w j) ^ 2 := by
  have hsub : dotBit w x - dotBit w y = ∑ j : Fin n, w j * (bitVal (x j) - bitVal (y j)) := by
    simp only [dotBit, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [hsub]
  calc
    |∑ j : Fin n, w j * (bitVal (x j) - bitVal (y j))|
      ≤ ∑ j : Fin n, |w j * (bitVal (x j) - bitVal (y j))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, (w j) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      cases x j <;> cases y j
      · simp [bitVal, sq_nonneg]
      · simp only [bitVal, Bool.false_eq_true, ↓reduceIte, zero_sub, mul_neg, mul_one, abs_neg]
        rcases eq_or_ne (w j) 0 with h0 | h0
        · simp [h0]
        · have hge : 1 ≤ |w j| := Int.one_le_abs h0
          have : |w j| ≤ |w j| * |w j| := by nlinarith
          simpa [sq_abs, sq] using this
      · simp only [bitVal, Bool.false_eq_true, ↓reduceIte, sub_zero, mul_one]
        rcases eq_or_ne (w j) 0 with h0 | h0
        · simp [h0]
        · have hge : 1 ≤ |w j| := Int.one_le_abs h0
          have : |w j| ≤ |w j| * |w j| := by nlinarith
          simpa [sq_abs, sq] using this
      · simp [bitVal, sq_nonneg]

/-! ### Definition 4: Symmetric Boolean Functions and Intervals -/

/-- Canonical bit string of length `m` having Hamming weight `min k m` (first `k` bits `true`). -/
@[expose] def prefixBitString (m k : ℕ) : BitString m :=
  fun i => decide (i.val < k)

theorem weight_prefixBitString {m k : ℕ} (hk : k ≤ m) :
    BitString.weight (prefixBitString m k) = k := by
  simp only [BitString.weight, prefixBitString, decide_eq_true_eq]
  have hcard : ({i : Fin m | i.val < k} : Finset (Fin m)).card = k := by
    have hbij : Finset.card (Finset.univ.filter fun i : Fin m => i.val < k) =
        Finset.card (Finset.univ : Finset (Fin k)) := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
      · intro b _
        refine ⟨⟨b.val, Nat.lt_of_lt_of_le b.isLt hk⟩, ?_, Fin.ext rfl⟩
        simp [b.isLt]
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  exact hcard

/-- The univariate profile of a Boolean function `g` evaluated at Hamming weight `k`. -/
@[expose] def symProfile {m : ℕ} (g : BooleanFunction m) (k : ℕ) : Bool :=
  g (prefixBitString m k)

theorem symProfile_weight_eq {m : ℕ} {g : BooleanFunction m} (hg : g.IsSymmetric)
    (z : BitString m) : symProfile g (BitString.weight z) = g z :=
  hg _ _ (weight_prefixBitString (BitString.weight_le_length z))

/-- Right boundaries `I₁, …, I_{I(g)-1}` where `symProfile g k ≠ symProfile g (k + 1)`. -/
@[expose] def rightBoundaries {m : ℕ} (g : BooleanFunction m) : Finset ℕ :=
  (Finset.range m).filter fun k => symProfile g k ≠ symProfile g (k + 1)

/-- Left interval boundaries `𝒯 = {I₀ + 1, I₁ + 1, …, I_{I(g)-1} + 1}` (Theorem 2). -/
@[expose] def leftBoundaries {m : ℕ} (g : BooleanFunction m) : Finset ℕ :=
  insert 0 ((rightBoundaries g).image (· + 1))

/-- Both interval boundaries `𝒯 = {I₁, I₁ + 1, …, I_{I(g)-1}, I_{I(g)-1} + 1}` (Theorem 3). -/
@[expose] def bothBoundaries {m : ℕ} (g : BooleanFunction m) : Finset ℕ :=
  rightBoundaries g ∪ (rightBoundaries g).image (· + 1)

/-- Number of maximal constant intervals `I(g)` of a symmetric Boolean function `g` (Def. 4). -/
@[expose] def intervalCount {m : ℕ} (g : BooleanFunction m) : ℕ :=
  (rightBoundaries g).card + 1

theorem one_le_intervalCount {m : ℕ} (g : BooleanFunction m) : 1 ≤ intervalCount g :=
  Nat.succ_le_succ (Nat.zero_le _)

theorem intervalCount_le_add_one {m : ℕ} (g : BooleanFunction m) : intervalCount g ≤ m + 1 := by
  unfold intervalCount rightBoundaries
  exact Nat.add_le_add_right (le_trans (Finset.card_filter_le _ _) (by simp)) 1

theorem mem_leftBoundaries_le {m : ℕ} (g : BooleanFunction m) {t : ℕ}
    (ht : t ∈ leftBoundaries g) : t ≤ m := by
  simp only [leftBoundaries, Finset.mem_insert, Finset.mem_image, rightBoundaries,
    Finset.mem_filter, Finset.mem_range] at ht
  rcases ht with rfl | ⟨k, ⟨hk, _⟩, rfl⟩
  · exact Nat.zero_le _
  · exact hk

theorem mem_bothBoundaries_le {m : ℕ} (g : BooleanFunction m) {t : ℕ}
    (ht : t ∈ bothBoundaries g) : t ≤ m := by
  simp only [bothBoundaries, Finset.mem_union, Finset.mem_image, rightBoundaries,
    Finset.mem_filter, Finset.mem_range] at ht
  rcases ht with ⟨hk, _⟩ | ⟨k, ⟨hk, _⟩, rfl⟩
  · exact Nat.le_of_lt hk
  · exact hk

theorem symProfile_eq_of_no_rightBoundary {m : ℕ} (g : BooleanFunction m) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ m)
    (hno : ∀ k, a ≤ k → k < b → k ∉ rightBoundaries g) :
    symProfile g a = symProfile g b := by
  induction b with
  | zero =>
    have : a = 0 := Nat.eq_zero_of_le_zero hab
    subst this; rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hb' : b ≤ m := Nat.le_of_succ_le hb
      have heq1 : symProfile g a = symProfile g b :=
        ih hab' hb' fun k h1 h2 => hno k h1 (Nat.lt_succ_of_lt h2)
      have hnot : b ∉ rightBoundaries g := hno b hab' (Nat.lt_succ_self b)
      simp only [rightBoundaries, Finset.mem_filter, Finset.mem_range, not_and,
        Classical.not_not] at hnot
      exact heq1.trans (hnot (Nat.lt_of_succ_le hb))

/-- For any Hamming weight `w ≤ m`, the largest left interval boundary `t* ≤ w` lies in the same
interval as `w` (same profile value), and every left boundary `t > t*` satisfies `t > w`. -/
theorem exists_leftBoundary_of_weight {m : ℕ} (g : BooleanFunction m) {w : ℕ} (hw : w ≤ m) :
    ∃ tStar ∈ leftBoundaries g,
      tStar ≤ w ∧
      symProfile g tStar = symProfile g w ∧
      ∀ t ∈ leftBoundaries g, tStar < t → w < t := by
  let S := (leftBoundaries g).filter (· ≤ w)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, Nat.zero_le _⟩⟩
  let tStar := S.max' hS
  have htStar_mem : tStar ∈ S := Finset.max'_mem S hS
  have htStar_lb : tStar ∈ leftBoundaries g := (Finset.mem_filter.mp htStar_mem).1
  have htStar_le : tStar ≤ w := (Finset.mem_filter.mp htStar_mem).2
  refine ⟨tStar, htStar_lb, htStar_le, ?_, ?_⟩
  · apply symProfile_eq_of_no_rightBoundary g htStar_le hw
    intro k hk1 hk2 hkr
    have hk1_mem : k + 1 ∈ leftBoundaries g :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, hkr, rfl⟩)
    have hk1_S : k + 1 ∈ S := Finset.mem_filter.mpr ⟨hk1_mem, hk2⟩
    have hle : k + 1 ≤ tStar := Finset.le_max' S (k + 1) hk1_S
    omega
  · intro t ht hgt
    by_contra hle
    push Not at hle
    have ht_S : t ∈ S := Finset.mem_filter.mpr ⟨ht, hle⟩
    have : t ≤ tStar := Finset.le_max' S t ht_S
    omega

theorem bothBoundaries_eq_empty_iff {m : ℕ} (g : BooleanFunction m) :
    bothBoundaries g = ∅ ↔ intervalCount g = 1 := by
  simp [bothBoundaries, intervalCount, Finset.card_eq_zero]

/-- For any non-constant symmetric `g` (`2 ≤ intervalCount g`) and any weight `w ≤ m`, either the
largest boundary `t ≤ w` or the smallest boundary `t ≥ w` in `bothBoundaries g` has the same
profile value as `w`, and any boundary outside the interval `[t_L, t_R]` lies strictly below `t_L`
or strictly above `t_R`. -/
theorem bothBoundaries_bracket {m : ℕ} (g : BooleanFunction m) (hg : 2 ≤ intervalCount g)
    {w : ℕ} (hw : w ≤ m) :
    (∃ tL ∈ bothBoundaries g, tL ≤ w ∧ symProfile g tL = symProfile g w ∧
        ∀ t ∈ bothBoundaries g, t ≤ w → t ≤ tL) ∨
    (∃ tR ∈ bothBoundaries g, w ≤ tR ∧ symProfile g tR = symProfile g w ∧
        ∀ t ∈ bothBoundaries g, w ≤ t → tR ≤ t) := by
  have hne : (rightBoundaries g).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have : intervalCount g = 1 := by simp [intervalCount, h]
    omega
  let SL := (bothBoundaries g).filter (· ≤ w)
  let SR := (bothBoundaries g).filter (w ≤ ·)
  by_cases hL : SL.Nonempty
  · left
    let tL := SL.max' hL
    have htL_mem := Finset.mem_filter.mp (Finset.max'_mem SL hL)
    refine ⟨tL, htL_mem.1, htL_mem.2, ?_, ?_⟩
    · apply symProfile_eq_of_no_rightBoundary g htL_mem.2 hw
      intro k hk1 hk2 hkr
      have hk1_mem : k + 1 ∈ bothBoundaries g :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hkr, rfl⟩)
      have hk1_SL : k + 1 ∈ SL := Finset.mem_filter.mpr ⟨hk1_mem, hk2⟩
      have hle : k + 1 ≤ tL := Finset.le_max' SL (k + 1) hk1_SL
      omega
    · intro t ht htw
      exact Finset.le_max' SL t (Finset.mem_filter.mpr ⟨ht, htw⟩)
  · right
    have hR : SR.Nonempty := by
      obtain ⟨r, hr⟩ := hne
      have hr_b : r ∈ bothBoundaries g := Finset.mem_union_left _ hr
      by_cases hrw : w ≤ r
      · exact ⟨r, Finset.mem_filter.mpr ⟨hr_b, hrw⟩⟩
      · exfalso
        exact hL ⟨r, Finset.mem_filter.mpr ⟨hr_b, Nat.le_of_not_le hrw⟩⟩
    let tR := SR.min' hR
    have htR_mem := Finset.mem_filter.mp (Finset.min'_mem SR hR)
    refine ⟨tR, htR_mem.1, htR_mem.2, ?_, ?_⟩
    · symm
      apply symProfile_eq_of_no_rightBoundary g htR_mem.2 (mem_bothBoundaries_le g htR_mem.1)
      intro k hk1 hk2 hkr
      have hk_mem : k ∈ bothBoundaries g := Finset.mem_union_left _ hkr
      have hk_SR : k ∈ SR := Finset.mem_filter.mpr ⟨hk_mem, hk1⟩
      have hle : tR ≤ k := Finset.min'_le SR k hk_SR
      omega
    · intro t ht hwt
      exact Finset.min'_le SR t (Finset.mem_filter.mpr ⟨ht, hwt⟩)

/-! ### Linear and Exact Decision Lists (LDLs and EDLs) and DOM Gates -/

/-- A Linear Decision List (LDL) of depth `m` on `n` binary inputs (Section 1 & Section 4). -/
structure LinearDecisionList (m n : ℕ) where
  /-- Weight matrix `W ∈ ℤ^{m×n}` for the `m` linear threshold guards. -/
  weights : Matrix (Fin m) (Fin n) ℤ
  /-- Bias vector `b ∈ ℤ^m`. -/
  biases : Fin m → ℤ
  /-- Output label `z_k ∈ {0, 1}` when guard `k` is the first satisfied guard. -/
  labels : Fin m → Bool
  /-- Default output label `z_{m+1}` when all guards evaluate to `0`. -/
  defaultLabel : Bool

/-- Evaluate a list of Boolean guards sequentially, returning the label of the first `true` guard
or `defaultLabel` if all guards are `false`. -/
@[expose] def evalDecisionListAux : ∀ {m : ℕ}, (Fin m → Bool) → (Fin m → Bool) → Bool → Bool
  | 0, _, _, d => d
  | _ + 1, guards, labels, d =>
    if guards 0 then labels 0
    else evalDecisionListAux (fun i => guards i.succ) (fun i => labels i.succ) d

/-- The Boolean function computed by a Linear Decision List `L`. -/
@[expose] def LinearDecisionList.eval {m n : ℕ} (L : LinearDecisionList m n) : BooleanFunction n :=
  fun x => evalDecisionListAux (fun i => linearThresholdFn (L.weights i) (L.biases i) x)
    L.labels L.defaultLabel

/-- An Exact Decision List (EDL) of depth `m` on `n` binary inputs (Section 1 & Section 4). -/
structure ExactDecisionList (m n : ℕ) where
  /-- Weight matrix `W ∈ ℤ^{m×n}` for the `m` exact threshold guards. -/
  weights : Matrix (Fin m) (Fin n) ℤ
  /-- Bias vector `b ∈ ℤ^m`. -/
  biases : Fin m → ℤ
  /-- Output label `z_k ∈ {0, 1}` when guard `k` is the first satisfied guard. -/
  labels : Fin m → Bool
  /-- Default output label `z_{m+1}` when all guards evaluate to `0`. -/
  defaultLabel : Bool

/-- The Boolean function computed by an Exact Decision List `L`. -/
@[expose] def ExactDecisionList.eval {m n : ℕ} (L : ExactDecisionList m n) : BooleanFunction n :=
  fun x => evalDecisionListAux (fun i => exactThresholdFn (L.weights i) (L.biases i) x)
    L.labels L.defaultLabel

/-- Characterization of `evalDecisionListAux` by the first satisfied guard (or none). -/
theorem evalDecisionListAux_spec {m : ℕ} (guards labels : Fin m → Bool) (d : Bool) :
    (∃ k : Fin m, (∀ j : Fin m, j < k → guards j = false) ∧ guards k = true ∧
        evalDecisionListAux guards labels d = labels k) ∨
    ((∀ j : Fin m, guards j = false) ∧ evalDecisionListAux guards labels d = d) := by
  induction m with
  | zero =>
    right
    exact ⟨fun j => Fin.elim0 j, rfl⟩
  | succ m ih =>
    unfold evalDecisionListAux
    cases h0 : guards 0 with
    | true =>
      left
      refine ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), h0, by simp⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases ih (fun i => guards i.succ) (fun i => labels i.succ) with
        ⟨k, hlt, hk, heval⟩ | ⟨hall, heval⟩
      · left
        refine ⟨k.succ, ?_, hk, heval⟩
        intro j
        refine Fin.cases (fun _ => h0) (fun j' hj => ?_) j
        exact hlt j' (Fin.succ_lt_succ_iff.mp hj)
      · right
        refine ⟨fun j => Fin.cases h0 hall j, heval⟩

/-- The DOMINATION (DOM) gate representation of an LDL / EDL (Eq. (2) & Eq. (3)):
`𝟙{∑_{i=0}^{m-1} (± 2^{m - 1 - i}) g_i ≥ 1 - d}`, where the sign is `+1` if `labels i = true`
and `-1` if `labels i = false`. -/
@[expose] def domGate {m : ℕ} (labels : Fin m → Bool) (d : Bool) : BooleanFunction m :=
  fun z =>
    decide ((1 - bitVal (R := ℤ) d) ≤
      ∑ i : Fin m, (if labels i then (1 : ℤ) else -1) * (2 : ℤ) ^ (m - 1 - i.val) *
        bitVal (z i))

private theorem abs_domSum_lt_pow {m : ℕ} (labels : Fin m → Bool) (z : BitString m) :
    |∑ i : Fin m, (if labels i then (1 : ℤ) else -1) * (2 : ℤ) ^ (m - 1 - i.val) *
        bitVal (z i)| ≤ (2 : ℤ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero]
    have h0 : |(if labels 0 then (1 : ℤ) else -1) * (2 : ℤ) ^ (m + 1 - 1 - 0) * bitVal (z 0)| ≤
        (2 : ℤ) ^ m := by
      cases labels 0 <;> cases z 0 <;>
        simp [bitVal, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) m)]
    have htail := ih (fun i => labels i.succ) (fun i => z i.succ)
    have hsub : ∀ i : Fin m, m + 1 - 1 - i.succ.val = m - 1 - i.val := fun i => by
      simp only [Fin.val_succ]; omega
    have hcongr : (∑ i : Fin m, (if labels i.succ then (1 : ℤ) else -1) *
        (2 : ℤ) ^ (m + 1 - 1 - i.succ.val) * bitVal (z i.succ)) =
        ∑ i : Fin m, (if labels i.succ then (1 : ℤ) else -1) *
        (2 : ℤ) ^ (m - 1 - i.val) * bitVal (z i.succ) := by
      refine Finset.sum_congr rfl fun i _ => by rw [hsub i]
    rw [hcongr]
    have htri := abs_add_le
      ((if labels 0 then (1 : ℤ) else -1) * (2 : ℤ) ^ (m + 1 - 1 - 0) * bitVal (z 0))
      (∑ i : Fin m, (if labels i.succ then (1 : ℤ) else -1) *
        (2 : ℤ) ^ (m - 1 - i.val) * bitVal (z i.succ))
    have hpow : (2 : ℤ) ^ (m + 1) = (2 : ℤ) ^ m + (2 : ℤ) ^ m := by ring
    linarith

/-- Equation (2) (`eq:ldl_lt`): any sequential decision list equals a `DOM` gate over its guards. -/
theorem evalDecisionListAux_eq_domGate {m : ℕ} (guards labels : Fin m → Bool) (d : Bool) :
    evalDecisionListAux guards labels d = domGate labels d guards := by
  induction m with
  | zero =>
    unfold evalDecisionListAux domGate
    cases d <;> simp [bitVal]
  | succ m ih =>
    unfold evalDecisionListAux
    cases h0 : guards 0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (fun i => guards i.succ) (fun i => labels i.succ)]
      unfold domGate
      congr 1
      rw [Fin.sum_univ_succ, h0]
      simp only [bitVal, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsub : m + 1 - 1 - i.succ.val = m - 1 - i.val := by simp [Fin.val_succ]; omega
      rw [hsub]
    | true =>
      simp only [↓reduceIte]
      unfold domGate
      rw [Fin.sum_univ_succ, h0]
      simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
      have hsub : ∀ i : Fin m, m - i.succ.val = m - 1 - i.val := fun i => by
        simp [Fin.val_succ]; omega
      set tail : ℤ := ∑ i : Fin m, (if labels i.succ then (1 : ℤ) else -1) *
          (2 : ℤ) ^ (m - 1 - i.val) * bitVal (guards i.succ)
      have hcongr : (∑ i : Fin m, (if labels i.succ then (1 : ℤ) else -1) *
          (2 : ℤ) ^ (m - i.succ.val) * bitVal (guards i.succ)) = tail :=
        Finset.sum_congr rfl fun i _ => by rw [hsub i]
      rw [hcongr]
      have htail : |tail| ≤ (2 : ℤ) ^ m - 1 :=
        abs_domSum_lt_pow (fun i => labels i.succ) (fun i => guards i.succ)
      have htail_lo : -((2 : ℤ) ^ m - 1) ≤ tail := (abs_le.mp htail).1
      have htail_hi : tail ≤ (2 : ℤ) ^ m - 1 := (abs_le.mp htail).2
      have hpow_pos : (1 : ℤ) ≤ (2 : ℤ) ^ m := one_le_pow₀ (by norm_num)
      cases hl : labels 0 <;> cases d <;> simp only [bitVal, Bool.false_eq_true, ↓reduceIte,
        mul_one, one_mul, neg_mul]
      · exact (decide_eq_false (by omega)).symm
      · exact (decide_eq_false (by omega)).symm
      · exact (decide_eq_true (by omega)).symm
      · exact (decide_eq_true (by omega)).symm

/-! ### Explicit Benchmark Boolean Functions (Section 1 & Table 1) -/

/-- `AND_m`: conjunction of `m` bits (`threshold m m`). -/
@[expose] def andFn (m : ℕ) : BooleanFunction m :=
  fun z => decide (∀ i : Fin m, z i = true)

/-- `OR_m`: disjunction of `m` bits (`threshold m 1`). -/
@[expose] def orFn (m : ℕ) : BooleanFunction m :=
  fun z => decide (∃ i : Fin m, z i = true)

theorem isSymmetric_andFn (m : ℕ) : (andFn m).IsSymmetric := by
  intro x y hxy
  have hx : andFn m x = threshold m m x := by simp [andFn, threshold_self]
  have hy : andFn m y = threshold m m y := by simp [andFn, threshold_self]
  rw [hx, hy]
  exact isSymmetric_threshold m x y hxy

theorem isSymmetric_orFn (m : ℕ) : (orFn m).IsSymmetric := by
  intro x y hxy
  have hx : orFn m x = threshold m 1 x := by simp [orFn, threshold_one_right]
  have hy : orFn m y = threshold m 1 y := by simp [orFn, threshold_one_right]
  rw [hx, hy]
  exact isSymmetric_threshold 1 x y hxy

theorem isSymmetric_parity (m : ℕ) : (Cslib.parity m).IsSymmetric := by
  intro x y hxy
  simp only [Cslib.parity, Cslib.parityOn, BitString.weight] at hxy ⊢
  rw [hxy]

/-- Unsigned `n`-bit integer value `∑_{j=0}^{n-1} 2^j x_j`. -/
@[expose] def unsignedVal {n : ℕ} (x : BitString n) : ℕ :=
  ∑ j : Fin n, 2 ^ j.val * (if x j then 1 else 0)

/-- `EQ_{2n}`: checks equality of two `n`-bit unsigned integers represented on `Fin (2 * n)`. -/
@[expose] def eqFn (n : ℕ) : BooleanFunction (2 * n) :=
  fun x => decide (∀ j : Fin n, x ⟨j.val, by omega⟩ = x ⟨n + j.val, by omega⟩)

/-- `COMP_{2n}`: checks `X ≥ Y` for two `n`-bit unsigned integers on `Fin (2 * n)`. -/
@[expose] def compFn (n : ℕ) : BooleanFunction (2 * n) :=
  fun x => decide (
    unsignedVal (fun j : Fin n => x ⟨n + j.val, by omega⟩) ≤
      unsignedVal (fun j : Fin n => x ⟨j.val, by omega⟩))

/-- `IP2_{2n}`: inner product modulo 2, `⊕_{i=0}^{n-1} (x_i ∧ y_i)`, on `Fin (2 * n)`. -/
@[expose] def ip2Fn (n : ℕ) : BooleanFunction (2 * n) :=
  fun x => Cslib.parity n (fun i : Fin n => x ⟨2 * i.val, by omega⟩ && x ⟨2 * i.val + 1, by omega⟩)

/-- `OMB_m`: the `m`-input ODD-MAX-BIT function, returning `true` iff the first `true` coordinate
has an odd 1-based index (even 0-based index `i.val % 2 = 0`). -/
@[expose] def ombFn (m : ℕ) : BooleanFunction m :=
  fun z => evalDecisionListAux z (fun i => decide (i.val % 2 = 0)) false

/-- Compose a top function `g : BooleanFunction m` with `m` disjoint `k`-input bottom functions
`f_0, …, f_{m-1}` acting on consecutive blocks of `Fin (m * k)`. -/
@[expose] def composeDisjoint {m k : ℕ} (g : BooleanFunction m)
    (bot : Fin m → BooleanFunction k) : BooleanFunction (m * k) :=
  fun x => g (fun i => bot i (fun j => x ⟨i.val * k + j.val, by
    calc i.val * k + j.val < i.val * k + k := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * k := by ring
      _ ≤ m * k := Nat.mul_le_mul_right k i.isLt⟩))

/-- Binary expansion uniqueness: equal unsigned values imply equal bit strings. -/
theorem unsignedVal_injective {n : ℕ} : Function.Injective (@unsignedVal n) := by
  induction n with
  | zero =>
    intro x y _
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro x y hxy
    have hsplit : ∀ z : BitString (n + 1),
        unsignedVal z = (if z 0 then 1 else 0) + 2 * unsignedVal (fun j : Fin n => z j.succ) := by
      intro z
      unfold unsignedVal
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc,
        Finset.mul_sum]
    rw [hsplit x, hsplit y] at hxy
    have h0 : x 0 = y 0 := by
      cases hx : x 0 <;> cases hy : y 0
      · rfl
      · simp [hx, hy] at hxy; omega
      · simp [hx, hy] at hxy; omega
      · rfl
    have htail : unsignedVal (fun j : Fin n => x j.succ) =
        unsignedVal (fun j : Fin n => y j.succ) := by
      rw [h0] at hxy; omega
    have hrest := ih htail
    funext i
    refine Fin.cases h0 (fun j => congrFun hrest j) i

/-- Weight vector `(2^0, …, 2^{n-1}, -2^0, …, -2^{n-1})` realizing `EQ_{2n}` and `COMP_{2n}`. -/
@[expose] def binaryWeight (n : ℕ) : Fin (2 * n) → ℤ :=
  fun j => if j.val < n then (2 : ℤ) ^ j.val else -((2 : ℤ) ^ (j.val - n))

private lemma sum_fin_two_mul {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Fin (2 * n) → α) :
    ∑ i : Fin (2 * n), f i =
      (∑ j : Fin n, f ⟨j.val, by omega⟩) + (∑ j : Fin n, f ⟨n + j.val, by omega⟩) := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (by omega))
  rw [← Fintype.sum_equiv e (fun s => f (e s)) f (fun _ => rfl), Fintype.sum_sum_type]
  congr 1

theorem dotBit_binaryWeight {n : ℕ} (x : BitString (2 * n)) :
    dotBit (binaryWeight n) x =
      (unsignedVal (fun j : Fin n => x ⟨j.val, by omega⟩) : ℤ) -
        (unsignedVal (fun j : Fin n => x ⟨n + j.val, by omega⟩) : ℤ) := by
  unfold dotBit binaryWeight unsignedVal
  rw [sum_fin_two_mul]
  push_cast
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [j.isLt, ↓reduceIte, bitVal]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hnot : ¬ (n + j.val < n) := by omega
    have hsub : n + j.val - n = j.val := by omega
    simp only [hnot, ↓reduceIte, hsub, bitVal, neg_mul]

theorem eqFn_eq_exactThreshold (n : ℕ) (x : BitString (2 * n)) :
    eqFn n x = exactThresholdFn (binaryWeight n) 0 x := by
  unfold eqFn exactThresholdFn
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, dotBit_binaryWeight,
    sub_eq_zero, Int.ofNat_inj]
  constructor
  · intro h
    congr 1; funext j; exact h j
  · intro h j
    exact congrFun (unsignedVal_injective h) j

theorem compFn_eq_linearThreshold (n : ℕ) (x : BitString (2 * n)) :
    compFn n x = linearThresholdFn (binaryWeight n) 0 x := by
  unfold compFn linearThresholdFn
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, dotBit_binaryWeight,
    sub_nonneg, Int.ofNat_le]

theorem sqNorm_binaryWeight_le (n : ℕ) :
    (∑ j : Fin (2 * n), (binaryWeight n j) ^ 2) ≤ (4 : ℤ) ^ n := by
  rw [sum_fin_two_mul]
  have hgeom : ∀ k : ℕ, 3 * (∑ j : Fin k, (4 : ℤ) ^ j.val) = (4 : ℤ) ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      ring
  have h1 : (∑ j : Fin n, (binaryWeight n ⟨j.val, by omega⟩) ^ 2) =
      ∑ j : Fin n, (4 : ℤ) ^ j.val := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [binaryWeight, j.isLt, ↓reduceIte]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h2 : (∑ j : Fin n, (binaryWeight n ⟨n + j.val, by omega⟩) ^ 2) =
      ∑ j : Fin n, (4 : ℤ) ^ j.val := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnot : ¬ (n + j.val < n) := by omega
    have hsub : n + j.val - n = j.val := by omega
    simp only [binaryWeight, hnot, ↓reduceIte, hsub, neg_sq]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h1, h2]
  have hg := hgeom n
  have h4 : (0 : ℤ) ≤ (4 : ℤ) ^ n := pow_nonneg (by norm_num) n
  linarith

/-! ### Public Characterization Lemmas -/

theorem bitVal_eq {R : Type*} [Zero R] [One R] (b : Bool) :
    bitVal (R := R) b = if b then 1 else 0 := rfl

theorem bitVecToEucl_eq {n : ℕ} (x : BitString n) :
    bitVecToEucl x = (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => bitVal (x i)) := rfl

theorem sqDist_eq {R : Type*} [Ring R] {n : ℕ} (u v : Fin n → R) :
    sqDist u v = ∑ i : Fin n, (u i - v i) ^ 2 := rfl

theorem diagGram_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) :
    diagGram A i = ((∑ j : Fin n, (A i j) ^ 2 : ℤ) : ℚ) := rfl

theorem RationalNNRep.size_eq {n : ℕ} {f : BooleanFunction n} (r : RationalNNRep f) :
    r.size = r.pos.card + r.neg.card := rfl

theorem dotBit_eq {n : ℕ} (w : Fin n → ℤ) (x : BitString n) :
    dotBit w x = ∑ j : Fin n, w j * bitVal (x j) := rfl

theorem linearThresholdFn_eq {n : ℕ} (w : Fin n → ℤ) (b : ℤ) (x : BitString n) :
    linearThresholdFn w b x = decide (b ≤ dotBit w x) := rfl

theorem exactThresholdFn_eq {n : ℕ} (w : Fin n → ℤ) (b : ℤ) (x : BitString n) :
    exactThresholdFn w b x = decide (dotBit w x = b) := rfl

theorem polytopeFn_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (x : BitString n) :
    polytopeFn A b x = decide (∀ i : Fin m, dotBit (A i) x ≤ b i) := rfl

theorem linearSystemFn_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (x : BitString n) :
    linearSystemFn A b x = decide (∀ i : Fin m, dotBit (A i) x = b i) := rfl

theorem symEltCircuit_eq {m n : ℕ} (g : BooleanFunction m)
    (W : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (x : BitString n) :
    symEltCircuit g W b x = g (fun i => exactThresholdFn (W i) (b i) x) := rfl

theorem symLtCircuit_eq {m n : ℕ} (g : BooleanFunction m)
    (W : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (x : BitString n) :
    symLtCircuit g W b x = g (fun i => linearThresholdFn (W i) (b i) x) := rfl

theorem prefixBitString_eq (m k : ℕ) (i : Fin m) :
    prefixBitString m k i = decide (i.val < k) := rfl

theorem symProfile_eq {m : ℕ} (g : BooleanFunction m) (k : ℕ) :
    symProfile g k = g (prefixBitString m k) := rfl

theorem rightBoundaries_eq {m : ℕ} (g : BooleanFunction m) :
    rightBoundaries g = (Finset.range m).filter fun k => symProfile g k ≠ symProfile g (k + 1) :=
  rfl

theorem leftBoundaries_eq {m : ℕ} (g : BooleanFunction m) :
    leftBoundaries g = insert 0 ((rightBoundaries g).image (· + 1)) := rfl

theorem bothBoundaries_eq {m : ℕ} (g : BooleanFunction m) :
    bothBoundaries g = rightBoundaries g ∪ (rightBoundaries g).image (· + 1) := rfl

theorem intervalCount_eq {m : ℕ} (g : BooleanFunction m) :
    intervalCount g = (rightBoundaries g).card + 1 := rfl

theorem evalDecisionListAux_succ {m : ℕ} (guards labels : Fin (m + 1) → Bool) (d : Bool) :
    evalDecisionListAux guards labels d =
      if guards 0 then labels 0
      else evalDecisionListAux (fun i => guards i.succ) (fun i => labels i.succ) d := rfl

theorem LinearDecisionList.eval_eq {m n : ℕ} (L : LinearDecisionList m n) (x : BitString n) :
    L.eval x = evalDecisionListAux (fun i => linearThresholdFn (L.weights i) (L.biases i) x)
      L.labels L.defaultLabel := rfl

theorem ExactDecisionList.eval_eq {m n : ℕ} (L : ExactDecisionList m n) (x : BitString n) :
    L.eval x = evalDecisionListAux (fun i => exactThresholdFn (L.weights i) (L.biases i) x)
      L.labels L.defaultLabel := rfl

theorem andFn_eq (m : ℕ) (z : BitString m) :
    andFn m z = decide (∀ i : Fin m, z i = true) := rfl

theorem orFn_eq (m : ℕ) (z : BitString m) :
    orFn m z = decide (∃ i : Fin m, z i = true) := rfl

theorem eqFn_eq (n : ℕ) (x : BitString (2 * n)) :
    eqFn n x = decide (∀ j : Fin n, x ⟨j.val, by omega⟩ = x ⟨n + j.val, by omega⟩) := rfl

theorem compFn_eq (n : ℕ) (x : BitString (2 * n)) :
    compFn n x = decide (
      unsignedVal (fun j : Fin n => x ⟨n + j.val, by omega⟩) ≤
        unsignedVal (fun j : Fin n => x ⟨j.val, by omega⟩)) := rfl

theorem ombFn_eq (m : ℕ) (z : BitString m) :
    ombFn m z = evalDecisionListAux z (fun i => decide (i.val % 2 = 0)) false := rfl

theorem composeDisjoint_eq {m k : ℕ} (g : BooleanFunction m)
    (bot : Fin m → BooleanFunction k) (x : BitString (m * k)) :
    composeDisjoint g bot x = g (fun i => bot i (fun j => x ⟨i.val * k + j.val, by
      calc i.val * k + j.val < i.val * k + k := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * k := by ring
        _ ≤ m * k := Nat.mul_le_mul_right k i.isLt⟩)) := rfl

theorem binaryWeight_eq (n : ℕ) (j : Fin (2 * n)) :
    binaryWeight n j = if j.val < n then (2 : ℤ) ^ j.val else -((2 : ℤ) ^ (j.val - n)) := rfl

end Papers.arxiv_2402_08751
