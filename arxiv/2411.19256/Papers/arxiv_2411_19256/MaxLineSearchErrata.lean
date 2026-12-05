module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoxi Jia, Kai Wang, "Convergence analysis
   of nonmonotone proximal gradient methods under local Lipschitz continuity and
   Kurdyka–Łojasiewicz property", arXiv:2411.19256v2, https://arxiv.org/abs/2411.19256v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19256.MaxLineSearch

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Counterexamples for the Max Line Search Analysis

This module constructs explicit 1-dimensional counterexamples to two statements in Section 4 of
`NMG.tex` (`arXiv:2411.19256`, lines 1715–1805) under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2411.19256».counterexample_prop4_3c`
- `Papers.«arxiv-2411.19256».counterexample_prop4_5`

## Source correspondence

Anchored to `NMG.tex` (`arXiv:2411.19256`):
- Proposition 4.3(c) (`\label{Pro:maxprevious}`, line 1724): `counterexample_prop4_3c`.
- Proposition 4.5 (`\label{Prop:Cons}`, lines 1779–1785): `counterexample_prop4_5`.

-/

public section

open Filter Set
open scoped Topology NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_19256

/-! ### 1. Counterexample to Proposition 4.3(c) -/

section CounterexampleProp43c

noncomputable section

private def epsSeq (n : ℕ) : ℝ := (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n
private def valSeq (n : ℕ) : ℝ := 1 + (1 / 2 : ℝ) ^ n

private def knot : ℕ → ℝ
  | 0 => 0
  | k + 1 => knot k + (if Even k then 1 else epsSeq (k / 2))

private def knotVal (k : ℕ) : ℝ := if Even k then valSeq (k / 2) else 0
private def knotSlp (k : ℕ) : ℝ := if Even k then -1 else -epsSeq (k / 2)

private lemma epsSeq_pos (n : ℕ) : 0 < epsSeq n := by dsimp [epsSeq]; positivity
private lemma valSeq_ge_one (n : ℕ) : 1 ≤ valSeq n := by
  dsimp [valSeq]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]

private lemma knot_zero : knot 0 = 0 := by rfl
private lemma knot_even_succ (n : ℕ) : knot (2 * n + 1) = knot (2 * n) + 1 := by simp [knot]
private lemma knot_odd_succ (n : ℕ) : knot (2 * n + 2) = knot (2 * n + 1) + epsSeq n := by
  simp [knot, show ¬ Even (2 * n + 1) by simp, show (2 * n + 1) / 2 = n by omega]

private lemma knot_lt_succ (k : ℕ) : knot k < knot (k + 1) := by
  dsimp [knot]; split_ifs
  · linarith
  · linarith [epsSeq_pos (k / 2)]

private lemma knot_strictMono : StrictMono knot := strictMono_nat_of_lt_succ knot_lt_succ
private lemma knot_nonneg (k : ℕ) : 0 ≤ knot k :=
  knot_zero ▸ knot_strictMono.monotone (Nat.zero_le k)

private lemma nat_le_knot_two_mul (n : ℕ) : (n : ℝ) ≤ knot (2 * n) := by
  induction n with
  | zero => simp [knot_zero]
  | succ n ih =>
    push_cast; rw [show 2 * (n + 1) = 2 * n + 2 by omega, knot_odd_succ, knot_even_succ]
    linarith [epsSeq_pos n]

private lemma exists_lt_knot_succ (t : ℝ) : ∃ m : ℕ, t < knot (m + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt t
  exact ⟨2 * n, lt_of_lt_of_le hn ((nat_le_knot_two_mul n).trans (knot_lt_succ (2 * n)).le)⟩

private def knotIdx (t : ℝ) : ℕ := Nat.find (exists_lt_knot_succ t)
private lemma lt_knot_knotIdx_succ (t : ℝ) : t < knot (knotIdx t + 1) :=
  Nat.find_spec (exists_lt_knot_succ t)

private lemma knot_knotIdx_le {t : ℝ} (ht : 0 < t) : knot (knotIdx t) ≤ t := by
  cases h : knotIdx t with
  | zero => rw [knot_zero]; exact ht.le
  | succ m =>
    by_contra hlt; push Not at hlt
    exact Nat.find_min (exists_lt_knot_succ t) (by omega : m < knotIdx t) hlt

private lemma knotIdx_eq_of_mem_Ico {k : ℕ} {t : ℝ} (ht : t ∈ Set.Ico (knot k) (knot (k + 1))) :
    knotIdx t = k := by
  have hle : knotIdx t ≤ k := Nat.find_le ht.2
  by_contra hne
  linarith [(knot_strictMono.monotone (show knotIdx t + 1 ≤ k by omega)).trans ht.1,
    lt_knot_knotIdx_succ t]

private def hermite (a b y0 d0 y1 d1 t : ℝ) : ℝ :=
  let s := (t - a) / (b - a)
  y0 * (2 * s ^ 3 - 3 * s ^ 2 + 1) + (b - a) * d0 * (s ^ 3 - 2 * s ^ 2 + s) +
    y1 * (-2 * s ^ 3 + 3 * s ^ 2) + (b - a) * d1 * (s ^ 3 - s ^ 2)

private def hermiteDeriv (a b y0 d0 y1 d1 t : ℝ) : ℝ :=
  let s := (t - a) / (b - a)
  (1 / (b - a)) * (y0 * (6 * s ^ 2 - 6 * s) + (b - a) * d0 * (3 * s ^ 2 - 4 * s + 1) +
    y1 * (-6 * s ^ 2 + 6 * s) + (b - a) * d1 * (3 * s ^ 2 - 2 * s))

private def hermiteDeriv2 (a b y0 d0 y1 d1 t : ℝ) : ℝ :=
  let s := (t - a) / (b - a)
  (1 / (b - a) ^ 2) * (y0 * (12 * s - 6) + (b - a) * d0 * (6 * s - 4) +
    y1 * (-12 * s + 6) + (b - a) * d1 * (6 * s - 2))

private lemma hermite_left {a b y0 d0 y1 d1 : ℝ} : hermite a b y0 d0 y1 d1 a = y0 := by
  simp [hermite]
private lemma hermite_right {a b y0 d0 y1 d1 : ℝ} (hab : a < b) :
    hermite a b y0 d0 y1 d1 b = y1 := by dsimp [hermite]; rw [div_self (sub_pos.2 hab).ne']; ring

private lemma hermiteDeriv_left {a b y0 d0 y1 d1 : ℝ} (hab : a < b) :
    hermiteDeriv a b y0 d0 y1 d1 a = d0 := by
  have hne : b - a ≠ 0 := (sub_pos.2 hab).ne'; dsimp [hermiteDeriv]; simp [hne]

private lemma hermiteDeriv_right {a b y0 d0 y1 d1 : ℝ} (hab : a < b) :
    hermiteDeriv a b y0 d0 y1 d1 b = d1 := by
  have hne : b - a ≠ 0 := (sub_pos.2 hab).ne'
  dsimp [hermiteDeriv]; rw [div_self hne]; field_simp [hne]; ring

private lemma hasDerivAt_hermite {a b y0 d0 y1 d1 : ℝ} (hab : a < b) (t : ℝ) :
    HasDerivAt (hermite a b y0 d0 y1 d1) (hermiteDeriv a b y0 d0 y1 d1 t) t := by
  have hne : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hs : HasDerivAt (fun x : ℝ ↦ (x - a) / (b - a)) (1 / (b - a)) t := by
    simpa using ((hasDerivAt_id t).sub_const a).div_const (b - a)
  have h3 := hs.pow 3; have h2 := hs.pow 2
  convert (((((h3.const_mul 2).sub (h2.const_mul 3)).add_const 1).const_mul y0).add
    (((h3.sub (h2.const_mul 2)).add hs).const_mul ((b - a) * d0))).add
    ((((h3.const_mul (-2)).add (h2.const_mul 3)).const_mul y1).add
      ((h3.sub h2).const_mul ((b - a) * d1))) using 1
  · ext x; dsimp [hermite]; ring
  · dsimp [hermiteDeriv]; field_simp [hne]; ring

private lemma hasDerivAt_hermiteDeriv {a b y0 d0 y1 d1 : ℝ} (hab : a < b) (t : ℝ) :
    HasDerivAt (hermiteDeriv a b y0 d0 y1 d1) (hermiteDeriv2 a b y0 d0 y1 d1 t) t := by
  have hne : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hs : HasDerivAt (fun x : ℝ ↦ (x - a) / (b - a)) (1 / (b - a)) t := by
    simpa using ((hasDerivAt_id t).sub_const a).div_const (b - a)
  have h2 := hs.pow 2
  convert (((((h2.const_mul 6).sub (hs.const_mul 6)).const_mul y0).add
    ((((h2.const_mul 3).sub (hs.const_mul 4)).add_const 1).const_mul ((b - a) * d0))).add
    ((((h2.const_mul (-6)).add (hs.const_mul 6)).const_mul y1).add
      (((h2.const_mul 3).sub (hs.const_mul 2)).const_mul ((b - a) * d1)))).const_mul
    (1 / (b - a)) using 1
  · ext x; dsimp [hermiteDeriv]; ring
  · dsimp [hermiteDeriv2]; field_simp [hne]; ring

private lemma lipschitzOnWith_hermiteDeriv {a b y0 d0 y1 d1 : ℝ} (hab : a < b) :
    ∃ K : ℝ≥0, LipschitzOnWith K (hermiteDeriv a b y0 d0 y1 d1) (Set.Icc a b) := by
  have hpos : 0 < b - a := sub_pos.2 hab
  let C : ℝ := (|y0| * 18 + (b - a) * |d0| * 10 + |y1| * 18 + (b - a) * |d1| * 8) / (b - a) ^ 2
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C.toNNReal, Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc a b)
    (fun t _ ↦ (hasDerivAt_hermiteDeriv hab t).hasDerivWithinAt) fun t ht ↦ ?_⟩
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal C hC_nn, coe_nnNorm, Real.norm_eq_abs]
  let s : ℝ := (t - a) / (b - a)
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.2 ht.1) hpos.le
  have hs1 : s ≤ 1 := (div_le_one hpos).2 (sub_le_sub_right ht.2 a)
  have habs1 : |12 * s - 6| ≤ 18 := abs_le.2 ⟨by linarith, by linarith⟩
  have habs2 : |6 * s - 4| ≤ 10 := abs_le.2 ⟨by linarith, by linarith⟩
  have habs3 : |-12 * s + 6| ≤ 18 := abs_le.2 ⟨by linarith, by linarith⟩
  have habs4 : |6 * s - 2| ≤ 8 := abs_le.2 ⟨by linarith, by linarith⟩
  dsimp [hermiteDeriv2, C]
  change |(1 / (b - a) ^ 2) * (y0 * (12 * s - 6) + (b - a) * d0 * (6 * s - 4) +
    y1 * (-12 * s + 6) + (b - a) * d1 * (6 * s - 2))| ≤ _
  rw [abs_mul, abs_of_pos (one_div_pos.2 (sq_pos_of_pos hpos)), one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have htri1 := abs_add_le (y0 * (12 * s - 6) + (b - a) * d0 * (6 * s - 4) +
    y1 * (-12 * s + 6)) ((b - a) * d1 * (6 * s - 2))
  have htri2 := abs_add_le (y0 * (12 * s - 6) + (b - a) * d0 * (6 * s - 4)) (y1 * (-12 * s + 6))
  have htri3 := abs_add_le (y0 * (12 * s - 6)) ((b - a) * d0 * (6 * s - 4))
  simp only [abs_mul, abs_of_pos hpos] at htri1 htri2 htri3
  nlinarith [abs_nonneg y0, abs_nonneg d0, abs_nonneg y1, abs_nonneg d1,
    mul_nonneg hpos.le (abs_nonneg d0), mul_nonneg hpos.le (abs_nonneg d1)]

private lemma neg_one_le_hermite {a b y0 d0 y1 d1 : ℝ} (hab : a < b)
    (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hd0 : d0 ≤ 0) (hd1 : d1 ≤ 0)
    (hbnd : -1 ≤ (b - a) * d0) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    -1 ≤ hermite a b y0 d0 y1 d1 t := by
  have hpos : 0 < b - a := sub_pos.2 hab
  let s : ℝ := (t - a) / (b - a)
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.2 ht.1) hpos.le
  have hs1 : s ≤ 1 := (div_le_one hpos).2 (sub_le_sub_right ht.2 a)
  have hp1 : 0 ≤ 2 * s ^ 3 - 3 * s ^ 2 + 1 := by
    rw [show 2 * s ^ 3 - 3 * s ^ 2 + 1 = (1 - s) ^ 2 * (2 * s + 1) by ring]; positivity
  have hp2 : 0 ≤ -2 * s ^ 3 + 3 * s ^ 2 := by
    rw [show -2 * s ^ 3 + 3 * s ^ 2 = s ^ 2 * (3 - 2 * s) by ring]; nlinarith [sq_nonneg s]
  have hp3 : s ^ 3 - s ^ 2 ≤ 0 := by
    rw [show s ^ 3 - s ^ 2 = -(s ^ 2 * (1 - s)) by ring]; nlinarith [sq_nonneg s]
  have hp4 : s ^ 3 - 2 * s ^ 2 + s ≤ 1 := by
    rw [show s ^ 3 - 2 * s ^ 2 + s = s * (1 - s) ^ 2 by ring]
    nlinarith [sq_nonneg (1 - s), sq_nonneg s]
  have hd0_prod : (b - a) * d0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le hd0
  have hd1_prod : (b - a) * d1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le hd1
  dsimp [hermite]
  change -1 ≤ y0 * (2 * s ^ 3 - 3 * s ^ 2 + 1) + (b - a) * d0 * (s ^ 3 - 2 * s ^ 2 + s) +
    y1 * (-2 * s ^ 3 + 3 * s ^ 2) + (b - a) * d1 * (s ^ 3 - s ^ 2)
  nlinarith

private def fCE (t : ℝ) : ℝ :=
  if t ≤ 0 then 2 - t
  else let k := knotIdx t
    hermite (knot k) (knot (k + 1)) (knotVal k) (knotSlp k) (knotVal (k + 1)) (knotSlp (k + 1)) t

private def fCE' (t : ℝ) : ℝ :=
  if t ≤ 0 then -1
  else let k := knotIdx t
    hermiteDeriv (knot k) (knot (k + 1)) (knotVal k) (knotSlp k)
      (knotVal (k + 1)) (knotSlp (k + 1)) t

private lemma fCE_eq_hermite_of_mem_Icc {k : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (knot k) (knot (k + 1))) :
    fCE t = hermite (knot k) (knot (k + 1)) (knotVal k) (knotSlp k)
      (knotVal (k + 1)) (knotSlp (k + 1)) t := by
  by_cases htk : t = knot (k + 1)
  · subst htk
    dsimp [fCE]; rw [ite_eq_right (not_le.2 (lt_of_le_of_lt (knot_nonneg k) (knot_lt_succ k))),
      knotIdx_eq_of_mem_Ico (k := k + 1) ⟨le_rfl, knot_lt_succ (k + 1)⟩,
      hermite_left, hermite_right (knot_lt_succ k)]
  · by_cases ht0 : t ≤ 0
    · have hk0 : k = 0 := by
        by_contra hne
        linarith [ht.1,
          show (0 : ℝ) < knot k from knot_zero ▸ knot_strictMono (Nat.pos_of_ne_zero hne)]
      subst hk0; have hteq : t = 0 := le_antisymm ht0 (knot_zero ▸ ht.1)
      subst hteq; rw [← knot_zero, hermite_left]
      simp only [fCE, knot_zero, le_refl, ↓reduceIte, sub_zero, knotVal, Even.zero, Nat.zero_div,
        valSeq, pow_zero]; norm_num
    · dsimp [fCE]; rw [ite_eq_right ht0, knotIdx_eq_of_mem_Ico ⟨ht.1, lt_of_le_of_ne ht.2 htk⟩]

private lemma fCE'_eq_hermiteDeriv_of_mem_Icc {k : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (knot k) (knot (k + 1))) :
    fCE' t = hermiteDeriv (knot k) (knot (k + 1)) (knotVal k) (knotSlp k)
      (knotVal (k + 1)) (knotSlp (k + 1)) t := by
  by_cases htk : t = knot (k + 1)
  · subst htk
    dsimp [fCE']; rw [ite_eq_right (not_le.2 (lt_of_le_of_lt (knot_nonneg k) (knot_lt_succ k))),
      knotIdx_eq_of_mem_Ico (k := k + 1) ⟨le_rfl, knot_lt_succ (k + 1)⟩,
      hermiteDeriv_left (knot_lt_succ (k + 1)), hermiteDeriv_right (knot_lt_succ k)]
  · by_cases ht0 : t ≤ 0
    · have hk0 : k = 0 := by
        by_contra hne
        linarith [ht.1,
          show (0 : ℝ) < knot k from knot_zero ▸ knot_strictMono (Nat.pos_of_ne_zero hne)]
      subst hk0; have hteq : t = 0 := le_antisymm ht0 (knot_zero ▸ ht.1)
      subst hteq; rw [← knot_zero, hermiteDeriv_left (knot_lt_succ 0)]
      simp only [fCE', knot_zero, le_refl, ↓reduceIte, knotSlp, Even.zero]
    · dsimp [fCE']; rw [ite_eq_right ht0, knotIdx_eq_of_mem_Ico ⟨ht.1, lt_of_le_of_ne ht.2 htk⟩]

private lemma fCE_knot (k : ℕ) : fCE (knot k) = knotVal k := by
  rw [fCE_eq_hermite_of_mem_Icc ⟨le_rfl, (knot_lt_succ k).le⟩, hermite_left]
private lemma fCE'_knot (k : ℕ) : fCE' (knot k) = knotSlp k := by
  rw [fCE'_eq_hermiteDeriv_of_mem_Icc ⟨le_rfl, (knot_lt_succ k).le⟩,
    hermiteDeriv_left (knot_lt_succ k)]

private lemma hasDerivAt_fCE (t : ℝ) : HasDerivAt fCE (fCE' t) t := by
  have hIic0 : ∀ s ≤ (0 : ℝ), HasDerivWithinAt fCE (fCE' s) (Set.Iic 0) s := fun s hs ↦ by
    have hd : HasDerivWithinAt (fun x : ℝ ↦ 2 - x) (-1) (Set.Iic 0) s := by
      convert ((hasDerivAt_const s (2 : ℝ)).sub (hasDerivAt_id s)).hasDerivWithinAt using 1
      · rfl
      · ring
    rw [show fCE' s = -1 by simp [fCE', hs]]
    exact hd.congr (fun x hx ↦ by simp [fCE, Set.mem_Iic.1 hx]) (by simp [fCE, hs])
  have hRightKnot : ∀ k : ℕ, HasDerivWithinAt fCE (fCE' (knot k)) (Set.Ici (knot k)) (knot k) :=
    fun k ↦ by
      rw [fCE'_knot]
      have hd : HasDerivWithinAt (hermite (knot k) (knot (k + 1)) (knotVal k) (knotSlp k)
          (knotVal (k + 1)) (knotSlp (k + 1))) (knotSlp k) (Set.Ici (knot k)) (knot k) := by
        simpa [hermiteDeriv_left (knot_lt_succ k)] using
          (hasDerivAt_hermite (knot_lt_succ k) (knot k)).hasDerivWithinAt
      exact hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Icc_mem_nhdsGE (knot_lt_succ k))
        fun _ hx ↦ fCE_eq_hermite_of_mem_Icc hx) (by rw [fCE_knot, hermite_left])
  by_cases ht0 : t < 0
  · exact (hIic0 t ht0.le).hasDerivAt (Iic_mem_nhds ht0)
  · push Not at ht0
    by_cases hteq0 : t = 0
    · subst hteq0
      have hr : HasDerivWithinAt fCE (fCE' 0) (Set.Ici 0) 0 := by
        simpa [knot_zero] using hRightKnot 0
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]; exact (hIic0 0 le_rfl).union hr
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hteq0)
      let k := knotIdx t
      have hk_lo : knot k ≤ t := knot_knotIdx_le htpos
      have hk_hi : t < knot (k + 1) := lt_knot_knotIdx_succ t
      by_cases htk : knot k < t
      · rw [fCE'_eq_hermiteDeriv_of_mem_Icc ⟨hk_lo, hk_hi.le⟩]
        exact ((hasDerivAt_hermite (knot_lt_succ k) t).hasDerivWithinAt.congr
          (fun _ hx ↦ fCE_eq_hermite_of_mem_Icc hx)
          (fCE_eq_hermite_of_mem_Icc ⟨hk_lo, hk_hi.le⟩)).hasDerivAt (Icc_mem_nhds htk hk_hi)
      · have hteqk : t = knot k := le_antisymm (not_lt.1 htk) hk_lo
        cases hk : k with
        | zero => exfalso; rw [hk, knot_zero] at hteqk; exact hteq0 hteqk
        | succ m =>
          rw [hteqk, hk]
          have hleft : HasDerivWithinAt fCE (fCE' (knot (m + 1)))
              (Set.Iic (knot (m + 1))) (knot (m + 1)) := by
            rw [fCE'_knot]
            have hd : HasDerivWithinAt (hermite (knot m) (knot (m + 1)) (knotVal m) (knotSlp m)
                (knotVal (m + 1)) (knotSlp (m + 1)))
                (knotSlp (m + 1)) (Set.Iic (knot (m + 1))) (knot (m + 1)) := by
              simpa [hermiteDeriv_right (knot_lt_succ m)] using
                (hasDerivAt_hermite (knot_lt_succ m) (knot (m + 1))).hasDerivWithinAt
            exact hd.congr_of_eventuallyEq
              (Filter.eventuallyEq_of_mem (Icc_mem_nhdsLE (knot_lt_succ m)) fun _ hx ↦
                fCE_eq_hermite_of_mem_Icc hx)
              (by rw [fCE_knot, hermite_right (knot_lt_succ m)])
          rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]; exact hleft.union (hRightKnot (m + 1))

private lemma lipschitzOnWith_Icc_union {φ : ℝ → ℝ} {a b c : ℝ} {K₁ K₂ : ℝ≥0}
    (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : LipschitzOnWith K₁ φ (Set.Icc a b)) (h2 : LipschitzOnWith K₂ φ (Set.Icc b c)) :
    LipschitzOnWith (max K₁ K₂) φ (Set.Icc a c) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hK1 : (K₁ : ℝ) ≤ (max K₁ K₂ : ℝ≥0) := NNReal.coe_le_coe.2 (le_max_left K₁ K₂)
  have hK2 : (K₂ : ℝ) ≤ (max K₁ K₂ : ℝ≥0) := NNReal.coe_le_coe.2 (le_max_right K₁ K₂)
  have hmid : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc b c,
      dist (φ u) (φ v) ≤ (max K₁ K₂ : ℝ≥0) * dist u v := fun u hu v hv ↦ by
    have d1 := (h1.dist_le_mul u hu b ⟨hab, le_rfl⟩).trans
      (mul_le_mul_of_nonneg_right hK1 dist_nonneg)
    have d2 := (h2.dist_le_mul b ⟨le_rfl, hbc⟩ v hv).trans
      (mul_le_mul_of_nonneg_right hK2 dist_nonneg)
    have hdist : dist u b + dist b v = dist u v := by
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hu.2),
        abs_of_nonpos (sub_nonpos.2 hv.1), abs_of_nonpos (sub_nonpos.2 (hu.2.trans hv.1))]; ring
    calc dist (φ u) (φ v) ≤ dist (φ u) (φ b) + dist (φ b) (φ v) := dist_triangle _ _ _
      _ ≤ (max K₁ K₂ : ℝ≥0) * (dist u b + dist b v) := by linarith
      _ = (max K₁ K₂ : ℝ≥0) * dist u v := by rw [hdist]
  by_cases hxb : x ≤ b <;> by_cases hyb : y ≤ b
  · exact (h1.dist_le_mul x ⟨hx.1, hxb⟩ y ⟨hy.1, hyb⟩).trans
      (mul_le_mul_of_nonneg_right hK1 dist_nonneg)
  · exact hmid x ⟨hx.1, hxb⟩ y ⟨(not_le.1 hyb).le, hy.2⟩
  · rw [dist_comm (φ x) (φ y), dist_comm x y]; exact hmid y ⟨hy.1, hyb⟩ x ⟨(not_le.1 hxb).le, hx.2⟩
  · exact (h2.dist_le_mul x ⟨(not_le.1 hxb).le, hx.2⟩ y ⟨(not_le.1 hyb).le, hy.2⟩).trans
      (mul_le_mul_of_nonneg_right hK2 dist_nonneg)

private lemma locallyLipschitz_fCE' : LocallyLipschitz fCE' := by
  have hIcc : ∀ N : ℕ, ∃ K : ℝ≥0, LipschitzOnWith K fCE' (Set.Icc 0 (knot N)) := fun N ↦ by
    induction N with
    | zero =>
      refine ⟨0, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
      rw [knot_zero] at hx hy; simp [show x = y by linarith [hx.1, hx.2, hy.1, hy.2]]
    | succ N ih =>
      obtain ⟨K₁, hK₁⟩ := ih
      obtain ⟨K₂, hK₂⟩ := lipschitzOnWith_hermiteDeriv
        (y0 := knotVal N) (d0 := knotSlp N) (y1 := knotVal (N + 1)) (d1 := knotSlp (N + 1))
        (knot_lt_succ N)
      refine ⟨max K₁ K₂, lipschitzOnWith_Icc_union (knot_nonneg N) (knot_lt_succ N).le hK₁ ?_⟩
      intro x hx y hy
      rw [fCE'_eq_hermiteDeriv_of_mem_Icc hx, fCE'_eq_hermiteDeriv_of_mem_Icc hy]; exact hK₂ hx hy
  intro t
  obtain ⟨N, htN⟩ := exists_lt_knot_succ t
  obtain ⟨K, hK⟩ := hIcc (N + 1)
  have hIic : LipschitzOnWith 0 fCE' (Set.Iic 0) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      simp [fCE', Set.mem_Iic.1 hx, Set.mem_Iic.1 hy]
  refine ⟨K, Set.Iio (knot (N + 1)), Iio_mem_nhds htN,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hmid : ∀ u ∈ Set.Iic (0 : ℝ), ∀ v ∈ Set.Icc (0 : ℝ) (knot (N + 1)),
      dist (fCE' u) (fCE' v) ≤ K * dist u v := fun u hu v hv ↦ by
    have d1 := hIic.dist_le_mul u hu 0 (Set.mem_Iic.2 le_rfl)
    have d2 := hK.dist_le_mul 0 ⟨le_rfl, knot_nonneg (N + 1)⟩ v hv
    have hu0 : u ≤ 0 := Set.mem_Iic.1 hu
    have hdist : dist 0 v ≤ dist u v := by
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hv.1),
        abs_of_nonpos (sub_nonpos.2 (hu0.trans hv.1))]; linarith
    simp only [NNReal.coe_zero, zero_mul, dist_le_zero] at d1
    calc dist (fCE' u) (fCE' v) ≤ dist (fCE' u) (fCE' 0) + dist (fCE' 0) (fCE' v) :=
          dist_triangle _ _ _
      _ ≤ K * dist 0 v := by rw [d1, dist_self, zero_add]; exact d2
      _ ≤ K * dist u v := mul_le_mul_of_nonneg_left hdist K.coe_nonneg
  by_cases hx0 : x ≤ 0 <;> by_cases hy0 : y ≤ 0
  · exact (hIic.dist_le_mul x hx0 y hy0).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_nonneg K) dist_nonneg)
  · exact hmid x hx0 y ⟨(not_le.1 hy0).le, (Set.mem_Iio.1 hy).le⟩
  · rw [dist_comm (fCE' x) (fCE' y), dist_comm x y]
    exact hmid y hy0 x ⟨(not_le.1 hx0).le, (Set.mem_Iio.1 hx).le⟩
  · exact hK.dist_le_mul x ⟨(not_le.1 hx0).le, (Set.mem_Iio.1 hx).le⟩
      y ⟨(not_le.1 hy0).le, (Set.mem_Iio.1 hy).le⟩

private lemma fCE_ge_neg_one (t : ℝ) : -1 ≤ fCE t := by
  by_cases ht0 : t ≤ 0
  · simp [fCE, ht0]; linarith
  · push Not at ht0
    let k := knotIdx t
    have ht_icc : t ∈ Set.Icc (knot k) (knot (k + 1)) :=
      ⟨knot_knotIdx_le ht0, (lt_knot_knotIdx_succ t).le⟩
    rw [fCE_eq_hermite_of_mem_Icc ht_icc]
    have hval : ∀ j, 0 ≤ knotVal j := fun j ↦ by
      dsimp [knotVal]; split_ifs
      · linarith [valSeq_ge_one (j / 2)]
      · exact le_rfl
    have hslp : ∀ j, knotSlp j ≤ 0 := fun j ↦ by
      dsimp [knotSlp]; split_ifs
      · norm_num
      · linarith [epsSeq_pos (j / 2)]
    have hbnd : -1 ≤ (knot (k + 1) - knot k) * knotSlp k := by
      dsimp [knot, knotSlp]; split_ifs
      · ring_nf; norm_num
      · have he1 : 0 ≤ epsSeq (k / 2) := (epsSeq_pos (k / 2)).le
        have he2 : epsSeq (k / 2) ≤ 1 / 4 := by
          dsimp [epsSeq]
          linarith [show (1 / 2 : ℝ) ^ (k / 2) ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num)]
        nlinarith
    exact neg_one_le_hermite (knot_lt_succ k) (hval k) (hval (k + 1)) (hslp k) (hslp (k + 1))
      hbnd ht_icc

end

/-- Counterexample showing that `ProxGradAssumptions f g` and `ContinuousOnEffDom f g` do not imply
`‖S.x (k + 1) - S.x k‖ → 0` for a max-line-search sequence (`m = 1`) when the sublevel set
`sublevelSet (compositeObj f g) (S.x 0)` is unbounded. -/
theorem counterexample_prop4_3c :
    ∃ (f : ℝ → ℝ) (g : ℝ → EReal) (S : MaxNPGSeq f g),
      ProxGradAssumptions f g ∧ ContinuousOnEffDom f g ∧ S.m = 1 ∧
      (∀ n : ℕ, ‖S.x (2 * n + 1) - S.x (2 * n)‖ = 1) ∧
      ¬ Tendsto (fun k ↦ ‖S.x (k + 1) - S.x k‖) atTop (𝓝 0) := by
  let g : ℝ → EReal := fun _ ↦ (0 : EReal)
  have hgrad : gradient fCE = fCE' := gradient_eq fun t ↦ (hasDerivAt_fCE t).hasGradientAt'
  have hfderiv : fderiv ℝ fCE = fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (fCE' t) :=
    funext fun t ↦ (hasDerivAt_fCE t).hasFDerivAt.fderiv
  have hcd : ContDiff ℝ 1 fCE := contDiff_one_iff_fderiv.2
    ⟨fun t ↦ (hasDerivAt_fCE t).differentiableAt, hfderiv ▸
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
        locallyLipschitz_fCE'.continuous⟩
  have hq_toReal : ∀ x : ℝ, (compositeObj fCE g x).toReal = fCE x := fun x ↦ by
    rw [toReal_compositeObj (g := g) (by simp [g]) (by simp [g])]; simp [g]
  have hAss : ProxGradAssumptions fCE g := proxGradAssumptions_iff.2
    ⟨hcd, lowerSemicontinuous_const,
      ⟨-1, by rintro _ ⟨x, _, rfl⟩; dsimp only; rw [hq_toReal x]; exact fCE_ge_neg_one x⟩,
      ⟨0, 0, fun x ↦ by simp [g]⟩, hgrad ▸ locallyLipschitz_fCE'⟩
  have hCont : ContinuousOnEffDom fCE g := continuousOnEffDom_iff.2
    (hAss.continuous_f.congr fun x ↦ (hq_toReal x).symm).continuousOn
  let maxIdxSeq : ℕ → ℕ := fun k ↦ if Even k then k else k - 1
  let trialSeq : ℕ → ℕ → ℝ := fun k i ↦ knot k - (1 / (2 ^ i : ℝ)) * knotSlp k
  refine ⟨fCE, g, {
    τ := 2, hτ := by norm_num, γMin := 1, γMax := 1, hγMin := zero_lt_one, hγLe := le_rfl,
    m := 1, δ := 1 / 2, hδ := by norm_num,
    x := knot, hx0 := by simp [mem_effDom_iff, g],
    maxIdx := maxIdxSeq,
    hmaxIdx_lo := fun k ↦ by dsimp [maxIdxSeq]; split_ifs <;> omega,
    hmaxIdx_hi := fun k ↦ by dsimp [maxIdxSeq]; split_ifs <;> omega,
    hmaxIdx_max := fun k j hj ↦ by
      rw [hq_toReal, hq_toReal, fCE_knot, fCE_knot]; dsimp [maxIdxSeq, knotVal]
      have hj1 : j = 0 ∨ j = 1 := by omega
      by_cases hk : Even k
      · rcases hj1 with rfl | rfl
        · simp [hk]
        · have hodd : ¬ Even (k - 1) := by obtain ⟨r, rfl⟩ := hk; intro ⟨s, hs⟩; omega
          simp only [hk, ↓reduceIte, hodd]; linarith [valSeq_ge_one (k / 2)]
      · rcases hj1 with rfl | rfl
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun h0 ↦ hk (h0 ▸ Even.zero)
          obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.1 hk
          have hev : Even (k - 1) := ⟨r, by omega⟩
          simp only [hk, ↓reduceIte, Nat.sub_zero, hev]; linarith [valSeq_ge_one ((k - 1) / 2)]
        · simp [hk]
    γ0 := fun _ ↦ 1, hγ0 := fun _ ↦ ⟨le_rfl, le_rfl⟩,
    trial := trialSeq,
    htrial_min := fun k i ↦ isMinOn_univ_iff.2 fun y ↦ by
      have hγ : 0 < (2 : ℝ) ^ i * 1 := by positivity
      rw [proxLinearModel_apply, proxLinearModel_apply, hgrad, fCE'_knot]
      simp only [g, add_zero, EReal.coe_le_coe_iff, RCLike.inner_apply, RCLike.conj_to_real,
        Real.norm_eq_abs, sq_abs]
      dsimp [trialSeq]
      have hsq : 0 ≤ (((2 : ℝ) ^ i * 1) / 2) * (y - (knot k - 1 / 2 ^ i * knotSlp k)) ^ 2 :=
        mul_nonneg (half_pos hγ).le (sq_nonneg _)
      have hne2 : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero i two_ne_zero
      have hid : fCE (knot k) + (y - knot k) * knotSlp k +
          (((2 : ℝ) ^ i * 1) / 2) * (y - knot k) ^ 2 =
          fCE (knot k) + ((knot k - 1 / 2 ^ i * knotSlp k) - knot k) * knotSlp k +
            (((2 : ℝ) ^ i * 1) / 2) * ((knot k - 1 / 2 ^ i * knotSlp k) - knot k) ^ 2 +
            (((2 : ℝ) ^ i * 1) / 2) * (y - (knot k - 1 / 2 ^ i * knotSlp k)) ^ 2 := by
        field_simp [hne2]; ring
      linarith
    backtrack := fun _ ↦ 0,
    hx_succ := fun k ↦ by dsimp [trialSeq, knot, knotSlp]; split_ifs <;> ring,
    haccept := fun k ↦ by
      rw [hq_toReal, hq_toReal, fCE_knot, fCE_knot]
      simp only [pow_zero, one_mul, Real.norm_eq_abs, sq_abs]
      have hstep : knot (k + 1) - knot k = -knotSlp k := by
        dsimp [knot, knotSlp]; split_ifs <;> ring
      rw [hstep, neg_sq]; dsimp [maxIdxSeq, knotVal, knotSlp]
      by_cases hk : Even k
      · have hodd : ¬ Even (k + 1) := by obtain ⟨r, rfl⟩ := hk; intro ⟨s, hs⟩; omega
        simp only [hk, hodd, ↓reduceIte]; linarith [valSeq_ge_one (k / 2)]
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun h0 ↦ hk (h0 ▸ Even.zero)
        obtain ⟨n, rfl⟩ := Nat.not_even_iff_odd.1 hk
        have hev1 : Even (2 * n + 1 + 1) := ⟨n + 1, by omega⟩
        have hev2 : Even (2 * n + 1 - 1) := ⟨n, by omega⟩
        have hnot1 : ¬ Even (2 * n + 1) := by simp
        have hd1 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
        have hd2 : (2 * n + 1 - 1) / 2 = n := by omega
        have hd3 : (2 * n + 1) / 2 = n := by omega
        simp only [hnot1, hev1, hev2, hd1, hd2, hd3, ↓reduceIte]; dsimp [valSeq, epsSeq]
        have hp_nn : 0 ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) n
        have hp_le : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        rw [pow_succ']; nlinarith
    hreject := fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _)
  }, hAss, hCont, rfl, fun n ↦ by simp [knot_even_succ], fun ht ↦ ?_⟩
  have hsub : Tendsto (fun n : ℕ ↦ ‖knot (2 * n + 1) - knot (2 * n)‖) atTop (𝓝 0) :=
    ht.comp (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    hsub.congr fun n ↦ by simp [knot_even_succ]
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hconst)

end CounterexampleProp43c

/-! ### 2. Counterexample to Proposition 4.5 -/
section CounterexampleProp45

/-- Counterexample showing that for nonconvex `g`, even with bounded iterates and arbitrarily
small steps `‖S.x (k + 1) - S.x k‖ ≤ η`, no constant `c > 0` need satisfy
`‖S.x (S.maxIdx (k + 1)) - S.x (k + 1)‖ ≤ c * ‖S.x (S.maxIdx (k + 1)) - S.x (S.maxIdx (k + 1) - 1)‖`
for all `k ≥ kHat`: for every `kHat : ℕ` and `η > 0`, there exist `f`, `g`, and a bounded
max-line-search sequence `S : MaxNPGSeq f g` (`m = 1`) with all step lengths `≤ η` for which the
inequality fails at `k = kHat + 1`. -/
theorem counterexample_prop4_5 (kHat : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (f : ℝ → ℝ) (g : ℝ → EReal) (S : MaxNPGSeq f g),
      ProxGradAssumptions f g ∧ ContinuousOnEffDom f g ∧ S.m = 1 ∧
      Bornology.IsBounded (Set.range S.x) ∧
      (∀ k, ‖S.x (k + 1) - S.x k‖ ≤ η) ∧
      ¬ ∃ c > 0, ∀ k ≥ kHat,
        ‖S.x (S.maxIdx (k + 1)) - S.x (k + 1)‖ ≤
          c * ‖S.x (S.maxIdx (k + 1)) - S.x (S.maxIdx (k + 1) - 1)‖ := by
  let ε : ℝ := min η 1
  have hε_pos : 0 < ε := lt_min hη zero_lt_one; have hε_le_η : ε ≤ η := min_le_left η 1
  let f : ℝ → ℝ := fun _ ↦ 0; let g : ℝ → EReal := fun x ↦ (((x ^ 2 - ε ^ 2) ^ 2 : ℝ) : EReal)
  have hgrad : gradient f = fun _ ↦ 0 :=
    gradient_eq fun x ↦ (hasDerivAt_const x (0 : ℝ)).hasGradientAt'
  have hg_cont : Continuous fun x : ℝ ↦ (x ^ 2 - ε ^ 2) ^ 2 := by fun_prop
  have hq_toReal : ∀ x : ℝ, (compositeObj f g x).toReal = (x ^ 2 - ε ^ 2) ^ 2 := fun x ↦ by
    rw [toReal_compositeObj (g := g) (EReal.coe_ne_bot _) (EReal.coe_ne_top _)]; dsimp [f, g]; simp
  have hAss : ProxGradAssumptions f g := proxGradAssumptions_iff.2
    ⟨contDiff_const, (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous,
      ⟨0, by rintro _ ⟨x, _, rfl⟩; dsimp only; rw [hq_toReal x]; exact sq_nonneg _⟩,
      ⟨0, 0, fun x ↦ EReal.coe_le_coe_iff.2
        (by simp only [RCLike.inner_apply, conj_trivial, mul_zero, add_zero]; exact sq_nonneg _)⟩,
      by rw [hgrad]; exact (LipschitzWith.const 0).locallyLipschitz⟩
  have hCont : ContinuousOnEffDom f g := continuousOnEffDom_iff.2
    (hg_cont.congr fun x ↦ (hq_toReal x).symm).continuousOn
  let γ0Seq : ℕ → ℝ := fun k ↦ if k ≤ kHat then 5 * ε ^ 2 else ε ^ 2
  have hγ0_pos : ∀ k, 0 < γ0Seq k := fun k ↦ by dsimp [γ0Seq]; split_ifs <;> positivity
  let yStar : ℝ := (Real.sqrt 3 / 2) * ε
  have hyStar_sq : yStar ^ 2 = (3 / 4 : ℝ) * ε ^ 2 := by
    dsimp [yStar]; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
  have hyStar_pos : 0 < yStar := mul_pos (half_pos (Real.sqrt_pos.2 (by norm_num))) hε_pos
  have hyStar_le_ε : yStar ≤ ε := by
    have hsqrt : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    dsimp [yStar]; nlinarith
  have hg_dom : ∀ x : ℝ, x ∈ effDom g := fun x ↦ mem_effDom_iff.2 (EReal.coe_lt_top _)
  let chooseMin (xk γ : ℝ) (hγ : 0 < γ) : ℝ :=
    Classical.choose (exists_isMinOn_proxLinearModel hAss (hg_dom xk) hγ)
  have hchooseMin_spec (xk γ : ℝ) (hγ : 0 < γ) :
      IsMinOn (proxLinearModel f g xk γ) Set.univ (chooseMin xk γ hγ) :=
    (Classical.choose_spec (exists_isMinOn_proxLinearModel hAss (hg_dom xk) hγ)).2
  let xSeq : ℕ → ℝ := Nat.rec 0 fun k xk ↦
    if k ≤ kHat then 0
    else if k = kHat + 1 then yStar
    else chooseMin xk (ε ^ 2) (sq_pos_of_pos hε_pos)
  have hx_init : ∀ k ≤ kHat + 1, xSeq k = 0 := fun k hk ↦ by
    induction k with
    | zero => rfl
    | succ k _ => simp [xSeq, show k ≤ kHat by omega]
  have hx_kHat2 : xSeq (kHat + 2) = yStar := by
    simp [xSeq, show ¬ (kHat + 1 ≤ kHat) by omega]
  have hx_tail : ∀ k ≥ kHat + 2,
      xSeq (k + 1) = chooseMin (xSeq k) (ε ^ 2) (sq_pos_of_pos hε_pos) := fun k hk ↦ by
    have h1 : ¬ (k ≤ kHat) := by omega
    have h2 : k ≠ kHat + 1 := by omega
    simp [xSeq, h1, h2]
  have hx_Ioc_tail : ∀ k ≥ kHat + 2, xSeq k ∈ Set.Ioc 0 ε := fun k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => rw [Nat.add_zero, hx_kHat2]; exact ⟨hyStar_pos, hyStar_le_ε⟩
    | succ d ih =>
      have hge : kHat + 2 ≤ kHat + 2 + d := by omega
      obtain ⟨hxk_pos, hxk_le⟩ := ih hge
      rw [← Nat.add_assoc, hx_tail (kHat + 2 + d) hge]
      set xk := xSeq (kHat + 2 + d)
      set y := chooseMin xk (ε ^ 2) (sq_pos_of_pos hε_pos)
      have hle : ∀ z : ℝ, (y ^ 2 - ε ^ 2) ^ 2 + (ε ^ 2 / 2) * (y - xk) ^ 2 ≤
          (z ^ 2 - ε ^ 2) ^ 2 + (ε ^ 2 / 2) * (z - xk) ^ 2 := fun z ↦ by
        have h := isMinOn_univ_iff.1 (hchooseMin_spec xk (ε ^ 2) (sq_pos_of_pos hε_pos)) z
        rw [proxLinearModel_apply, proxLinearModel_apply, hgrad] at h
        simp only [f, g, inner_zero_left, zero_add, Real.norm_eq_abs, sq_abs,
          ← EReal.coe_add, EReal.coe_le_coe_iff] at h
        linarith
      have hy_nonneg : 0 ≤ y := by
        by_contra hlt; push Not at hlt
        have h1 := hle (-y); rw [neg_sq] at h1
        have hlin : (y - xk) ^ 2 - (-y - xk) ^ 2 ≤ 0 :=
          nonpos_of_mul_nonpos_right (by linarith) (half_pos (sq_pos_of_pos hε_pos))
        have hprod : 4 * xk * y = (-y - xk) ^ 2 - (y - xk) ^ 2 := by ring
        nlinarith
      have hy_pos : 0 < y := by
        refine lt_of_le_of_ne hy_nonneg fun hy0 ↦ ?_
        have h1 := hle xk; rw [← hy0] at h1
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, even_two,
          Even.neg_pow, sub_self, mul_zero, add_zero] at h1
        have hdiff_lt : ε ^ 2 - xk ^ 2 < ε ^ 2 := by nlinarith
        have hdiff_nn : 0 ≤ ε ^ 2 - xk ^ 2 := by nlinarith
        have hsq_lt : (xk ^ 2 - ε ^ 2) ^ 2 < ε ^ 4 := by
          rw [show (xk ^ 2 - ε ^ 2) ^ 2 = (ε ^ 2 - xk ^ 2) ^ 2 by ring]; nlinarith
        nlinarith [sq_pos_of_pos hε_pos, sq_pos_of_pos hxk_pos]
      have hy_le : y ≤ ε := by
        by_contra hgt; push Not at hgt
        have h1 := hle ε
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_add] at h1
        have h2 : (ε - xk) ^ 2 < (y - xk) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (y ^ 2 - ε ^ 2), sq_pos_of_pos hε_pos]
      exact ⟨hy_pos, hy_le⟩
  have hx_Icc : ∀ k, xSeq k ∈ Set.Icc 0 ε := fun k ↦ by
    by_cases hk : k ≤ kHat + 1
    · rw [hx_init k hk]; exact ⟨le_rfl, hε_pos.le⟩
    · exact ⟨(hx_Ioc_tail k (by omega)).1.le, (hx_Ioc_tail k (by omega)).2⟩
  let maxIdxSeq : ℕ → ℕ := fun k ↦
    if k = 0 then 0 else if (xSeq (k - 1) ^ 2 - ε ^ 2) ^ 2 ≤ (xSeq k ^ 2 - ε ^ 2) ^ 2 then k
    else k - 1
  let trialSeq : ℕ → ℕ → ℝ := fun k i ↦
    if i = 0 then xSeq (k + 1)
    else chooseMin (xSeq k) (2 ^ i * γ0Seq k) (mul_pos (pow_pos zero_lt_two i) (hγ0_pos k))
  refine ⟨f, g, {
    τ := 2, hτ := by norm_num, γMin := ε ^ 2, γMax := 5 * ε ^ 2,
    hγMin := sq_pos_of_pos hε_pos, hγLe := by nlinarith [sq_pos_of_pos hε_pos],
    m := 1, δ := 1 / 2, hδ := by norm_num,
    x := xSeq, hx0 := mem_effDom_compositeObj_iff.2 (hg_dom 0),
    maxIdx := maxIdxSeq,
    hmaxIdx_lo := fun k ↦ by dsimp [maxIdxSeq]; split_ifs <;> omega,
    hmaxIdx_hi := fun k ↦ by dsimp [maxIdxSeq]; split_ifs <;> omega,
    hmaxIdx_max := fun k j hj ↦ by
      rw [hq_toReal, hq_toReal]; dsimp [maxIdxSeq]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hj1 : j = 0 ∨ j = 1 := by omega
        simp only [hk0, ↓reduceIte]; split_ifs with hle
        · rcases hj1 with rfl | rfl
          · simp
          · exact hle
        · rcases hj1 with rfl | rfl
          · simp only [Nat.sub_zero]; exact (not_le.1 hle).le
          · exact le_rfl
    γ0 := γ0Seq,
    hγ0 := fun k ↦ by
      dsimp [γ0Seq]; split_ifs
      · exact ⟨by nlinarith [sq_pos_of_pos hε_pos], le_rfl⟩
      · exact ⟨le_rfl, by nlinarith [sq_pos_of_pos hε_pos]⟩
    trial := trialSeq,
    htrial_min := fun k i ↦ by
      dsimp [trialSeq]; split_ifs with hi0
      · subst hi0; simp only [pow_zero, one_mul]
        by_cases hk1 : k ≤ kHat
        · rw [hx_init k (by omega), hx_init (k + 1) (by omega)]
          simp only [γ0Seq, hk1, ↓reduceIte]; refine isMinOn_univ_iff.2 fun y ↦ ?_
          rw [proxLinearModel_apply, proxLinearModel_apply, hgrad]
          simp only [f, g, inner_zero_left, zero_add, sub_zero, Real.norm_eq_abs, sq_abs,
            ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
            ← EReal.coe_add, EReal.coe_le_coe_iff]
          nlinarith [sq_nonneg (y ^ 2), sq_nonneg (ε * y)]
        · by_cases hk2 : k = kHat + 1
          · subst hk2; rw [hx_init (kHat + 1) le_rfl, hx_kHat2]
            have hnot : ¬ (kHat + 1 ≤ kHat) := by omega
            simp only [γ0Seq, hnot, ↓reduceIte]; refine isMinOn_univ_iff.2 fun y ↦ ?_
            rw [proxLinearModel_apply, proxLinearModel_apply, hgrad]
            simp only [f, g, inner_zero_left, zero_add, sub_zero, Real.norm_eq_abs, sq_abs,
              ← EReal.coe_add, EReal.coe_le_coe_iff]
            nlinarith [sq_nonneg (y ^ 2 - (3 / 4 : ℝ) * ε ^ 2), hyStar_sq]
          · have hnot : ¬ (k ≤ kHat) := by omega
            simp only [γ0Seq, hnot, ↓reduceIte]; rw [hx_tail k (by omega)]
            exact hchooseMin_spec (xSeq k) (ε ^ 2) (sq_pos_of_pos hε_pos)
      · exact hchooseMin_spec (xSeq k) (2 ^ i * γ0Seq k)
          (mul_pos (pow_pos zero_lt_two i) (hγ0_pos k))
    backtrack := fun _ ↦ 0,
    hx_succ := fun k ↦ by simp [trialSeq],
    haccept := fun k ↦ by
      rw [hq_toReal, hq_toReal]; simp only [pow_zero, one_mul, Real.norm_eq_abs, sq_abs]
      have hmax_le : (xSeq k ^ 2 - ε ^ 2) ^ 2 ≤ (xSeq (maxIdxSeq k) ^ 2 - ε ^ 2) ^ 2 := by
        dsimp [maxIdxSeq]; by_cases hk0 : k = 0
        · subst hk0; simp
        · simp only [hk0, ↓reduceIte]; split_ifs with hle
          · exact le_rfl
          · exact (not_le.1 hle).le
      by_cases hk1 : k ≤ kHat
      · rw [hx_init k (by omega), hx_init (k + 1) (by omega)]
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          sub_zero]
        simpa only [hx_init k (by omega), ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          using hmax_le
      · by_cases hk2 : k = kHat + 1
        · subst hk2; have hnot : ¬ (kHat + 1 ≤ kHat) := by omega
          have hxk := hx_init (kHat + 1) le_rfl
          have hmax' : ε ^ 4 ≤ (xSeq (maxIdxSeq (kHat + 1)) ^ 2 - ε ^ 2) ^ 2 := by
            have h := hmax_le; rw [hxk] at h; linarith [show (0 ^ 2 - ε ^ 2) ^ 2 = ε ^ 4 by ring]
          rw [hx_kHat2, hxk]; simp only [γ0Seq, hnot, ↓reduceIte, sub_zero]
          rw [show (yStar ^ 2 - ε ^ 2) ^ 2 = (1 / 16 : ℝ) * ε ^ 4 by rw [hyStar_sq]; ring,
            show 1 / 2 * (ε ^ 2 / 2) * yStar ^ 2 = (3 / 16 : ℝ) * ε ^ 4 by rw [hyStar_sq]; ring]
          linarith [pow_pos hε_pos 4]
        · have hnot : ¬ (k ≤ kHat) := by omega
          simp only [γ0Seq, hnot, ↓reduceIte]
          have hmin : IsMinOn (proxLinearModel f g (xSeq k) (ε ^ 2)) Set.univ (xSeq (k + 1)) := by
            rw [hx_tail k (by omega)]; exact hchooseMin_spec (xSeq k) (ε ^ 2) (sq_pos_of_pos hε_pos)
          have hopt := isMinOn_univ_iff.1 hmin (xSeq k)
          rw [proxLinearModel_apply, proxLinearModel_apply, hgrad] at hopt
          simp only [f, g, inner_zero_left, zero_add, sub_self, Real.norm_eq_abs, sq_abs,
            ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
            ← EReal.coe_add, EReal.coe_le_coe_iff] at hopt
          have hnn : 0 ≤ (ε ^ 2 / 2) * (xSeq (k + 1) - xSeq k) ^ 2 :=
            mul_nonneg (half_pos (sq_pos_of_pos hε_pos)).le (sq_nonneg _)
          linarith
    hreject := fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _)
  }, hAss, hCont, rfl,
    (Metric.isBounded_Icc (0 : ℝ) ε).subset (Set.range_subset_iff.2 hx_Icc),
    fun k ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hx_Icc (k + 1)).1, (hx_Icc k).2],
        by linarith [(hx_Icc (k + 1)).2, (hx_Icc k).1]⟩,
    fun ⟨c, _, hc⟩ ↦ ?_⟩
  have hmax_eq : maxIdxSeq (kHat + 2) = kHat + 1 := by
    dsimp [maxIdxSeq]; simp only [hx_init (kHat + 1) le_rfl, hx_kHat2]
    have hgt : ¬ (0 ^ 2 - ε ^ 2) ^ 2 ≤ (yStar ^ 2 - ε ^ 2) ^ 2 := by
      rw [hyStar_sq]; push Not; nlinarith [sq_pos_of_pos (sq_pos_of_pos hε_pos)]
    rw [ite_eq_right hgt]
  have hinst := hc (kHat + 1) (Nat.le_succ kHat)
  dsimp only at hinst
  rw [show kHat + 1 + 1 = kHat + 2 by omega, hmax_eq,
    show kHat + 1 - 1 = kHat by omega, hx_init (kHat + 1) le_rfl,
    hx_init kHat (Nat.le_succ kHat), hx_kHat2] at hinst
  simp only [sub_self, norm_zero, mul_zero, zero_sub, norm_neg, Real.norm_of_nonneg hyStar_pos.le]
    at hinst
  linarith

end CounterexampleProp45

end Papers.arxiv_2411_19256
