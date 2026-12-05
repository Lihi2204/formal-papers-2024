module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Grunwald, Grzegorz Serafin, "Explicit
   bounds for Bell numbers and their ratios", arXiv:2408.14182,
   https://arxiv.org/abs/2408.14182, DOI: https://doi.org/10.1016/j.jmaa.2025.129527. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Certified Rational Enclosures for Exponential, Pi, Logarithm, and Lambert $W$

This module provides kernel-verified rational interval certificates under standard Lean axioms for
the transcendental quantities appearing in the finite-index Bell number bounds of
`arXiv:2408.14182`:

* Kernel-fast evaluation combinators (`forceNat`, `allTree`, `bquo`, `fastPow16`, `CertTree`,
  `certTreeGet`) avoiding deep unary recursion and thunk duplication in WHNF reduction.
* Certified $10^{-14}$-scale rational bounds on $\pi$ (`pi_bounds_cert`) and $e$
  (`exp_one_bounds_cert`), together with a general degree-$15$ rational Taylor enclosure
  `expRatBounds` for $\exp(p / q)$ on $[0, 256)$.
* Certified $10^{-11}$-scale lower and upper brackets `lambertWLo` and `lambertWHi` for
  $W_0(m)$ across all $1 \le m \le 743$ (`lambertW_nat_bounds`).
* Certified $10^{-7}$-scale rational lower bounds `logNatLo` for $\ln n$ across all
  $2 \le n \le 310$ (`log_nat_ge_cert`).

## Main declarations

* `forceNat`, `forceNat_eq`, `allTree`, `allTree_eq_true_iff`, `bquo`, `bquo_spec`, `fastPow16`,
  `fastPow16_eq`: kernel-fast reduction combinators and soundness lemmas.
* `piScale`, `piLo`, `piHi`, `pi_bounds_cert`: rational enclosure for `Real.pi`.
* `expOneScale`, `expOneLo`, `expOneHi`, `exp_one_bounds_cert`: rational enclosure for
  `Real.exp 1`.
* `expRatBounds`, `expRatBounds_spec`: general rational interval enclosure for
  `Real.exp ((num : ℝ) / (den : ℝ))`.
* `lambertWScale`, `lambertWLo`, `lambertWHi`, `lambertW_nat_bounds`: certified rational
  enclosures for `Real.lambertW (m : ℝ)` ($1 \le m \le 743$).
* `logNatScale`, `logNatLo`, `log_nat_ge_cert`: certified rational lower bounds for
  `Real.log (n : ℝ)` ($2 \le n \le 310$).

## Source correspondence

* `Bounds_for_Bell_numbers_-_final.tex` (`arXiv:2408.14182`,
  Appendix, lines 1008–1251): certified transcendental enclosures supporting the finite-index
  verifications.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_14182

open Real Set

/-! ### Kernel-fast reduction combinators -/

/-- Force WHNF evaluation of a natural number `u` to a literal before passing it to `k`,
preventing call-by-name duplication of composite arithmetic expressions. -/
@[expose] def forceNat {α : Type*} (u : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn u (k 0) fun m ↦ k (Nat.succ m)

/-- Definitional unfolding of `forceNat`. -/
theorem forceNat_eq {α : Type*} (u : ℕ) (k : ℕ → α) : forceNat u k = k u := by
  cases u <;> rfl

/-- Balanced binary-tree boolean conjunction over `[2 ^ d * i0, 2 ^ d * (i0 + 1))`. -/
@[expose] def allTree : ℕ → (ℕ → Bool) → ℕ → Bool :=
  Nat.rec (fun f i ↦ f i) fun _ ih f i ↦ ih f (2 * i) && ih f (2 * i + 1)

/-- Soundness and completeness of `allTree` over `[2 ^ d * i0, 2 ^ d * (i0 + 1))`. -/
theorem allTree_eq_true_iff (d : ℕ) (f : ℕ → Bool) (i0 : ℕ) :
    allTree d f i0 = true ↔ ∀ j < 2 ^ d, f (2 ^ d * i0 + j) = true := by
  induction d generalizing i0 with
  | zero =>
    simp only [allTree, pow_zero, one_mul, Nat.lt_one_iff]
    constructor
    · intro h j hj
      subst hj
      simpa using h
    · intro h
      simpa using h 0 rfl
  | succ d ih =>
    change (allTree d f (2 * i0) && allTree d f (2 * i0 + 1)) = true ↔ _
    rw [Bool.and_eq_true, ih (2 * i0), ih (2 * i0 + 1)]
    constructor
    · intro ⟨h1, h2⟩ j hj
      by_cases hlt : j < 2 ^ d
      · have heq : 2 ^ d * (2 * i0) + j = 2 ^ (d + 1) * i0 + j := by
          rw [pow_succ]; ring
        rw [← heq]
        exact h1 j hlt
      · have hsub : j - 2 ^ d < 2 ^ d := by rw [pow_succ] at hj; omega
        have heq : 2 ^ d * (2 * i0 + 1) + (j - 2 ^ d) = 2 ^ (d + 1) * i0 + j := by
          have hmul : 2 ^ (d + 1) * i0 = 2 ^ d * (2 * i0) := by rw [pow_succ]; ring
          have hadd : 2 ^ d * (2 * i0 + 1) = 2 ^ d * (2 * i0) + 2 ^ d := by ring
          omega
        rw [← heq]
        exact h2 (j - 2 ^ d) hsub
    · intro h
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · have heq : 2 ^ d * (2 * i0) + j = 2 ^ (d + 1) * i0 + j := by rw [pow_succ]; ring
        rw [heq]
        exact h j (by rw [pow_succ]; omega)
      · have heq : 2 ^ d * (2 * i0 + 1) + j = 2 ^ (d + 1) * i0 + (2 ^ d + j) := by
          rw [pow_succ]; ring
        rw [heq]
        exact h (2 ^ d + j) (by rw [pow_succ]; omega)

/-- Binary-search floor quotient of `num` by `den` on `[lo, lo + 2 ^ d)` using only `Nat.ble`. -/
@[expose] def bquo : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ lo ↦ lo) fun d ih num den lo ↦
    cond (Nat.ble ((lo + 2 ^ d) * den) num) (ih num den (lo + 2 ^ d)) (ih num den lo)

/-- Interval invariant of the binary-search floor quotient `bquo`. -/
theorem bquo_spec (d num den lo : ℕ) (hlo : lo * den ≤ num)
    (hhi : num < (lo + 2 ^ d) * den) :
    bquo d num den lo * den ≤ num ∧
      num < (bquo d num den lo + 1) * den ∧
      lo ≤ bquo d num den lo ∧
      bquo d num den lo < lo + 2 ^ d := by
  induction d generalizing lo with
  | zero =>
    simpa [bquo] using ⟨hlo, hhi⟩
  | succ d ih =>
    let q := cond (Nat.ble ((lo + 2 ^ d) * den) num) (bquo d num den (lo + 2 ^ d))
      (bquo d num den lo)
    change q * den ≤ num ∧ num < (q + 1) * den ∧ lo ≤ q ∧ q < lo + 2 ^ (d + 1)
    dsimp only [q]
    have hpow : lo + 2 ^ (d + 1) = (lo + 2 ^ d) + 2 ^ d := by
      rw [pow_succ]
      omega
    cases hcond : Nat.ble ((lo + 2 ^ d) * den) num
    · simp only [Bool.cond_false]
      have hmid : num < (lo + 2 ^ d) * den := by
        refine Nat.lt_of_not_ge fun hle ↦ ?_
        rw [Nat.ble_eq.mpr hle] at hcond
        cases hcond
      obtain ⟨h1, h2, h3, h4⟩ := ih lo hlo hmid
      exact ⟨h1, h2, h3, by omega⟩
    · simp only [Bool.cond_true]
      have hmid : (lo + 2 ^ d) * den ≤ num := Nat.ble_eq.mp hcond
      have hhi' : num < ((lo + 2 ^ d) + 2 ^ d) * den := by rwa [← hpow]
      obtain ⟨h1, h2, h3, h4⟩ := ih (lo + 2 ^ d) hmid hhi'
      exact ⟨h1, h2, by omega, by omega⟩

/-- Kernel-fast power `b ^ k` for `k < 256` with maximum `^` exponent `16`. -/
@[expose] def fastPow16 (b k : ℕ) : ℕ :=
  forceNat (bquo 4 k 16 0) fun q ↦
    (b ^ 16) ^ q * b ^ (k - q * 16)

/-- Equivalence of `fastPow16 b k` with `b ^ k` for all `k < 256`. -/
theorem fastPow16_eq (b : ℕ) {k : ℕ} (hk : k < 256) : fastPow16 b k = b ^ k := by
  simp only [fastPow16, forceNat_eq]
  obtain ⟨h1, _, _, _⟩ := bquo_spec 4 k 16 0 (by omega) (by omega)
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

/-- Balanced binary tree storing precomputed natural-number certificate entries. -/
inductive CertTree : Type
  | leaf : ℕ → CertTree
  | node : CertTree → CertTree → CertTree

/-- Four-leaf subtree constructor for `CertTree`. -/
@[expose] def certTreeMk4 (a0 a1 a2 a3 : ℕ) : CertTree :=
  .node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3))

/-- Sixteen-leaf subtree constructor for `CertTree`. -/
@[expose] def certTreeMk16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℕ) :
    CertTree :=
  .node
    (.node (certTreeMk4 a0 a1 a2 a3) (certTreeMk4 a4 a5 a6 a7))
    (.node (certTreeMk4 a8 a9 a10 a11) (certTreeMk4 a12 a13 a14 a15))

/-- Four-way internal node constructor for `CertTree`. -/
@[expose] def certTreeNode4 (t0 t1 t2 t3 : CertTree) : CertTree :=
  .node (.node t0 t1) (.node t2 t3)

/-- Index lookup in a `CertTree` of depth `d` anchored at `lo` using only `Nat.ble`. -/
@[expose] def certTreeGet : ℕ → CertTree → ℕ → ℕ → ℕ :=
  Nat.rec
    (fun t _ _ ↦ CertTree.casesOn t (fun v ↦ v) fun _ _ ↦ 0)
    (fun d ih t lo i ↦
      CertTree.casesOn t (fun v ↦ v) fun l r ↦
        cond (Nat.ble (lo + 2 ^ d) i) (ih r (lo + 2 ^ d) i) (ih l lo i))

/-! ### Rational enclosures for `Real.pi` and `Real.exp` -/

/-- Common denominator $10^{14}$ for the rational enclosure of $\pi$. -/
@[expose] def piScale : ℕ := 100000000000000

/-- Definitional unfolding of `piScale`. -/
theorem piScale_def : piScale = 100000000000000 := rfl

/-- Certified numerator $314159265358979$ bounding $10^{14} \pi$ from below. -/
@[expose] def piLo : ℕ := 314159265358979

/-- Definitional unfolding of `piLo`. -/
theorem piLo_def : piLo = 314159265358979 := rfl

/-- Certified numerator $314159265358980$ bounding $10^{14} \pi$ from above. -/
@[expose] def piHi : ℕ := 314159265358980

/-- Definitional unfolding of `piHi`. -/
theorem piHi_def : piHi = 314159265358980 := rfl

/-- Rational enclosure $\mathrm{piLo} / 10^{14} \le \pi \le \mathrm{piHi} / 10^{14}$. -/
theorem pi_bounds_cert :
    (piLo : ℝ) / (piScale : ℝ) ≤ Real.pi ∧ Real.pi ≤ (piHi : ℝ) / (piScale : ℝ) := by
  simp only [piLo, piHi, piScale]
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  constructor <;> linarith

/-- Common denominator $10^{14}$ for the rational enclosure of $e = \exp(1)$. -/
@[expose] def expOneScale : ℕ := 100000000000000

/-- Definitional unfolding of `expOneScale`. -/
theorem expOneScale_def : expOneScale = 100000000000000 := rfl

/-- Certified numerator $271828182845904$ bounding $10^{14} e$ from below. -/
@[expose] def expOneLo : ℕ := 271828182845904

/-- Definitional unfolding of `expOneLo`. -/
theorem expOneLo_def : expOneLo = 271828182845904 := rfl

/-- Certified numerator $271828182845905$ bounding $10^{14} e$ from above. -/
@[expose] def expOneHi : ℕ := 271828182845905

/-- Definitional unfolding of `expOneHi`. -/
theorem expOneHi_def : expOneHi = 271828182845905 := rfl

/-- Rational enclosure $\mathrm{expOneLo} / 10^{14} \le e \le \mathrm{expOneHi} / 10^{14}$. -/
theorem exp_one_bounds_cert :
    (expOneLo : ℝ) / (expOneScale : ℝ) ≤ Real.exp 1 ∧
      Real.exp 1 ≤ (expOneHi : ℝ) / (expOneScale : ℝ) := by
  simp only [expOneLo, expOneHi, expOneScale]
  have h := abs_sub_le_iff.mp Real.exp_one_near_20
  constructor <;> linarith [h.1, h.2]

/-- Numerator of the degree-$15$ Taylor partial sum of $\exp(a / b)$,
scaled by $15! \cdot b^{15}$. -/
@[expose] def expPolyLo (a b : ℕ) : ℕ :=
  ((1307674368000 * b ^ 15 + 1307674368000 * a * b ^ 14) +
    (653837184000 * a ^ 2 * b ^ 13 + 217945728000 * a ^ 3 * b ^ 12)) +
  ((54486432000 * a ^ 4 * b ^ 11 + 10897286400 * a ^ 5 * b ^ 10) +
    (1816214400 * a ^ 6 * b ^ 9 + 259459200 * a ^ 7 * b ^ 8)) +
  (((32432400 * a ^ 8 * b ^ 7 + 3603600 * a ^ 9 * b ^ 6) +
    (360360 * a ^ 10 * b ^ 5 + 32760 * a ^ 11 * b ^ 4)) +
  ((2730 * a ^ 12 * b ^ 3 + 210 * a ^ 13 * b ^ 2) +
    (15 * a ^ 14 * b + a ^ 15)))

private lemma expPoly_bounds {a b : ℕ} (hb : 1 ≤ b) (hab : a ≤ b) :
    (expPolyLo a b : ℝ) / (1307674368000 * (b : ℝ) ^ 15) ≤ Real.exp ((a : ℝ) / (b : ℝ)) ∧
      Real.exp ((a : ℝ) / (b : ℝ)) ≤
        ((expPolyLo a b + a ^ 15 : ℕ) : ℝ) / (1307674368000 * (b : ℝ) ^ 15) := by
  set x : ℝ := (a : ℝ) / (b : ℝ)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := (div_le_one hb_pos).mpr (Nat.cast_le.mpr hab)
  have hsum16 : (expPolyLo a b : ℝ) / (1307674368000 * (b : ℝ) ^ 15) =
      ∑ m ∈ Finset.range 16, x ^ m / (m.factorial : ℝ) := by
    simp only [expPolyLo, x, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial]
    push_cast
    field_simp [hb_pos.ne']
    ring
  constructor
  · rw [hsum16]
    exact Real.sum_le_exp_of_nonneg hx0 16
  · have hub := Real.exp_bound' hx0 hx1 (n := 15) (by decide)
    have hgap : ((expPolyLo a b + a ^ 15 : ℕ) : ℝ) / (1307674368000 * (b : ℝ) ^ 15) =
        (∑ m ∈ Finset.range 15, x ^ m / (m.factorial : ℝ)) +
          2 * x ^ 15 / (Nat.factorial 15 : ℝ) := by
      have hsplit : ∑ m ∈ Finset.range 16, x ^ m / (m.factorial : ℝ) =
          (∑ m ∈ Finset.range 15, x ^ m / (m.factorial : ℝ)) +
            x ^ 15 / (Nat.factorial 15 : ℝ) := Finset.sum_range_succ _ 15
      have hterm : ((a ^ 15 : ℕ) : ℝ) / (1307674368000 * (b : ℝ) ^ 15) =
          x ^ 15 / (Nat.factorial 15 : ℝ) := by
        simp only [x, Nat.factorial]
        push_cast
        field_simp [hb_pos.ne']
      rw [Nat.cast_add, add_div, hsum16, hsplit, hterm]
      ring
    rw [hgap]
    have hrem : x ^ 15 * ((15 : ℝ) + 1) / ((Nat.factorial 15 : ℝ) * 15) ≤
        2 * x ^ 15 / (Nat.factorial 15 : ℝ) := by
      have hx15 : 0 ≤ x ^ 15 := pow_nonneg hx0 15
      simp only [Nat.factorial]
      push_cast
      linarith
    linarith

/-- Rational interval enclosure `(loNum, hiNum, commonDen)` for
$\exp(\mathrm{num} / \mathrm{den})$ on $[0, 256)$. -/
@[expose] def expRatBounds (num den : ℕ) : ℕ × ℕ × ℕ :=
  forceNat (bquo 8 num den 0) fun k ↦
    forceNat (num - k * den) fun a ↦
      forceNat (expPolyLo a den) fun pLo ↦
        (fastPow16 expOneLo k * pLo,
         fastPow16 expOneHi k * (pLo + a ^ 15),
         fastPow16 expOneScale k * (1307674368000 * den ^ 15))

/-- Soundness and positivity of the rational exponential enclosure `expRatBounds`. -/
theorem expRatBounds_spec {num den : ℕ} (hden : 1 ≤ den) (hnum : num < 256 * den) :
    0 < (expRatBounds num den).2.2 ∧
      0 < (expRatBounds num den).1 ∧
      ((expRatBounds num den).1 : ℝ) / ((expRatBounds num den).2.2 : ℝ) ≤
        Real.exp ((num : ℝ) / (den : ℝ)) ∧
      Real.exp ((num : ℝ) / (den : ℝ)) ≤
        ((expRatBounds num den).2.1 : ℝ) / ((expRatBounds num den).2.2 : ℝ) := by
  simp only [expRatBounds, forceNat_eq]
  obtain ⟨hk_lo, hk_hi, _, hk_lt⟩ := bquo_spec 8 num den 0 (by omega) (by simpa using hnum)
  set k := bquo 8 num den 0
  set a := num - k * den
  have hk_step : (k + 1) * den = k * den + den := add_one_mul k den
  have ha_le : a ≤ den := by omega
  have hnum_eq : num = k * den + a := by omega
  rw [fastPow16_eq expOneLo hk_lt, fastPow16_eq expOneHi hk_lt, fastPow16_eq expOneScale hk_lt]
  have hden_pos : 0 < 1307674368000 * den ^ 15 := by positivity
  have hcDen_pos : 0 < expOneScale ^ k * (1307674368000 * den ^ 15) := by
    simp only [expOneScale]
    positivity
  have hpLo_pos : 0 < expPolyLo a den := by
    simp only [expPolyLo]
    have hb15 : 0 < den ^ 15 := pow_pos (by omega) 15
    omega
  have hlo_pos : 0 < expOneLo ^ k * expPolyLo a den := by
    simp only [expOneLo]
    positivity
  have hsplit_exp : Real.exp ((num : ℝ) / (den : ℝ)) =
      Real.exp 1 ^ k * Real.exp ((a : ℝ) / (den : ℝ)) := by
    have hden_r : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : (num : ℝ) / (den : ℝ) = (k : ℝ) * 1 + (a : ℝ) / (den : ℝ) := by
      rw [hnum_eq]
      push_cast
      field_simp [hden_r]
    rw [hdiv, Real.exp_add, Real.exp_nat_mul]
  obtain ⟨he1_lo, he1_hi⟩ := exp_one_bounds_cert
  obtain ⟨hp_lo, hp_hi⟩ := expPoly_bounds hden ha_le
  have hpow_lo : ((expOneLo : ℝ) / (expOneScale : ℝ)) ^ k ≤ Real.exp 1 ^ k :=
    pow_le_pow_left₀ (by positivity) he1_lo k
  have hpow_hi : Real.exp 1 ^ k ≤ ((expOneHi : ℝ) / (expOneScale : ℝ)) ^ k :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he1_hi k
  refine ⟨hcDen_pos, hlo_pos, ?_, ?_⟩
  · rw [hsplit_exp]
    have hmul := mul_le_mul hpow_lo hp_lo (by positivity) (by positivity)
    convert hmul using 1
    push_cast
    rw [div_pow, div_mul_div_comm]
  · rw [hsplit_exp]
    have hmul := mul_le_mul hpow_hi hp_hi (Real.exp_pos _).le (by positivity)
    convert hmul using 1
    push_cast
    rw [div_pow, div_mul_div_comm]

/-! ### Certified rational brackets for `Real.lambertW` ($1 \le m \le 743$) -/

/-- Common denominator $10^{11}$ for the rational brackets on $W_0(m)$. -/
@[expose] def lambertWScale : ℕ := 100000000000

/-- Definitional unfolding of `lambertWScale`. -/
theorem lambertWScale_def : lambertWScale = 100000000000 := rfl

/-- Certificate subtree for `lambertWLo` on `[0, 256)`. -/
@[expose] def lambertWSub0 : CertTree :=
  certTreeNode4
    (certTreeNode4
      (certTreeMk16 0 56714329040 85260550201 104990889496 120216787319
        132672466524 143240477589 152434520498 160581199632 167901641978 174552800274
        180650257550 186281686443 191515223953 196404911324 200994355935)
      (certTreeMk16 205319271746 209409287816 213289264853 216980272560 220500327802
        223864960745 227087655071 230180194526 233152938828 236015045552 238774650275
        241439014057 244014645154 246507400189 248922568815 251264945020)
      (certTreeMk16 253538887511 255748371154 257897030999 259988200152 262024942487
        264010081044 265946222748 267835780044 269680989866 271483930347 273246535584
        274970608713 276657833529 278309784848 279927937758 281513675904)
      (certTreeMk16 283068298937 284593029204 286089017798 287557350007 288999050271
        290415086662 291806374966 293173782402 294518131012 295840200758 297140732362
        298420429907 299679963223 300919970087 302141058243 303343807267))
    (certTreeNode4
      (certTreeMk16 304528770293 305696475600 306847428087 307982110642 309100985404
        310204494946 311293063363 312367097296 313426986877 314473106619 315505816239
        316525461431 317532374592 318526875493 319509271919 320479860257)
      (certTreeMk16 321438926062 322386744572 323323581208 324249692036 325165324199
        326070716335 326966098961 327851694839 328727719320 329594380675 330451880399
        331300413506 332140168803 332971329151 333794071717 334608568205)
      (certTreeMk16 335414985082 336213483787 337004220935 337787348506 338563014029
        339331360751 340092527807 340846650373 341593859815 342334283835 343068046601
        343795268884 344516068173 345230558801 345938852051 346641056270)
      (certTreeMk16 347337276967 348027616912 348712176236 349391052512 350064340850
        350732133973 351394522303 352051594029 352703435188 353350129730 353991759586
        354628404733 355260143257 355887051409 356509203667 357126672786))
    (certTreeNode4
      (certTreeMk16 357739529855 358347844343 358951684154 359551115668 360146203792
        360737011998 361323602368 361906035636 362484371222 363058667276 363628980709
        364195367230 364757881380 365316576564 365871505083 366422718164)
      (certTreeMk16 366970265989 367514197723 368054561544 368591404666 369124773366
        369654713008 370181268070 370704482163 371224398056 371741057694 372254502227
        372764772021 373271906682 373775945077 374276925348 374774884933)
      (certTreeMk16 375269860583 375761888377 376251003741 376737241459 377220635697
        377701220007 378179027351 378654090108 379126440092 379596108563 380063126242
        380527523319 380989329470 381448573867 381905285187 382359491628)
      (certTreeMk16 382811220914 383260500311 383707356633 384151816254 384593905117
        385033648744 385471072244 385906200323 386339057292 386769667074 387198053216
        387624238893 388048246919 388470099751 388889819500 389307427936))
    (certTreeNode4
      (certTreeMk16 389722946494 390136396284 390547798096 390957172405 391364539379
        391769918886 392173330498 392574793496 392974326880 393371949370 393767679415
        394161535194 394553534627 394943695374 395332034843 395718570197)
      (certTreeMk16 396103318353 396486295991 396867519559 397247005272 397624769123
        398000826882 398375194103 398747886127 399118918086 399488304907 399856061314
        400222201834 400586740800 400949692354 401311070449 401670888856)
      (certTreeMk16 402029161164 402385900783 402741120950 403094834729 403447055017
        403797794543 404147065874 404494881418 404841253424 405186193985 405529715046
        405871828397 406212545685 406551878411 406889837932 407226435468)
      (certTreeMk16 407561682098 407895588770 408228166293 408559425351 408889376494
        409218030148 409545396613 409871486067 410196308566 410519874048 410842192334
        411163273128 411483126024 411801760499 412119185926 412435411565))

/-- Certificate subtree for `lambertWLo` on `[256, 512)`. -/
@[expose] def lambertWSub1 : CertTree :=
  certTreeNode4
    (certTreeNode4
      (certTreeMk16 412750446572 413064299997 413376980787 413688497787 413998859742
        414308075298 414616153005 414923101314 415228928585 415533643083 415837252984
        416139766370 416441191237 416741535492 417040806956 417339013366)
      (certTreeMk16 417636162374 417932261549 418227318379 418521340273 418814334559
        419106308489 419397269235 419687223896 419976179497 420264142985 420551121239
        420837121064 421122149194 421406212295 421689316963 421971469727)
      (certTreeMk16 422252677049 422532945324 422812280883 423090689994 423368178859
        423644753619 423920420355 424195185084 424469053765 424742032298 425014126524
        425285342226 425555685131 425825160910 426093775179 426361533496)
      (certTreeMk16 426628441370 426894504253 427159727546 427424116598 427687676707
        427950413120 428212331035 428473435598 428733731910 428993225021 429251919935
        429509821610 429766934955 430023264836 430278816073 430533593440))
    (certTreeNode4
      (certTreeMk16 430787601669 431040845448 431293329421 431545058191 431796036318
        432046268321 432295758678 432544511828 432792532168 433039824056 433286391812
        433532239716 433777372012 434021792905 434265506564 434508517118)
      (certTreeMk16 434750828664 434992445261 435233370933 435473609668 435713165421
        435952042112 436190243627 436427773818 436664636506 436900835477 437136374486
        437371257256 437605487479 437839068813 438072004888 438304299303)
      (certTreeMk16 438535955626 438766977396 438997368122 439227131284 439456270333
        439684788692 439912689754 440139976886 440366653428 440592722690 440818187957
        441043052488 441267319512 441490992236 441714073840 441936567476)
      (certTreeMk16 442158476273 442379803335 442600551741 442820724545 443040324777
        443259355442 443477819524 443695719981 443913059749 444129841740 444346068844
        444561743928 444776869838 444991449397 445205485405 445418980642))
    (certTreeNode4
      (certTreeMk16 445631937868 445844359817 446056249208 446267608735 446478441073
        446688748876 446898534780 447107801399 447316551327 447524787141 447732511396
        447939726629 448146435359 448352640084 448558343286 448763547427)
      (certTreeMk16 448968254951 449172468285 449376189837 449579421998 449782167140
        449984427621 450186205779 450387503935 450588324396 450788669449 450988541367
        451187942405 451386874802 451585340782 451783342553 451980882306)
      (certTreeMk16 452177962218 452374584449 452570751146 452766464439 452961726443
        453156539259 453350904974 453544825657 453738303367 453931340146 454123938023
        454316099011 454507825113 454699118313 454889980587 455080413892)
      (certTreeMk16 455270420176 455460001372 455649159398 455837896163 456026213559
        456214113469 456401597759 456588668286 456775326894 456961575413 457147415662
        457332849447 457517878563 457702504794 457886729909 458070555667))
    (certTreeNode4
      (certTreeMk16 458253983817 458437016094 458619654223 458801899918 458983754880
        459165220800 459346299359 459526992226 459707301059 459887227505 460066773201
        460245939775 460424728841 460603142006 460781180865 460958847003)
      (certTreeMk16 461136141995 461313067406 461489624791 461665815696 461841641656
        462017104196 462192204834 462366945076 462541326419 462715350351 462889018351
        463062331888 463235292423 463407901407 463580160283 463752070483)
      (certTreeMk16 463923633432 464094850547 464265723234 464436252892 464606440911
        464776288673 464945797550 465114968907 465283804102 465452304482 465620471388
        465788306151 465955810096 466122984540 466289830789 466456350146)
      (certTreeMk16 466622543902 466788413343 466953959746 467119184382 467284088511
        467448673390 467612940266 467776890379 467940524962 468103845241 468266852434
        468429547753 468591932402 468754007578 468915774473 469077234269))

/-- Certificate subtree for `lambertWLo` on `[512, 768)`. -/
@[expose] def lambertWSub2 : CertTree :=
  certTreeNode4
    (certTreeNode4
      (certTreeMk16 469238388143 469399237265 469559782799 469720025901 469879967721
        470039609401 470198952081 470357996888 470516744948 470675197377 470833355288
        470991219785 471148791966 471306072925 471463063747 471619765513)
      (certTreeMk16 471776179297 471932306168 472088147186 472243703410 472398975889
        472553965668 472708673786 472863101276 473017249165 473171118475 473324710222
        473478025417 473631065066 473783830166 473936321713 474088540695)
      (certTreeMk16 474240488095 474392164892 474543572058 474694710561 474845581362
        474996185419 475146523683 475296597102 475446406616 475595953163 475745237675
        475894261077 476043024292 476191528236 476339773822 476487761957)
      (certTreeMk16 476635493543 476782969477 476930190653 477077157959 477223872278
        477370334489 477516545467 477662506081 477808217197 477953679676 478098894373
        478243862140 478388583825 478533060271 478677292317 478821280797))
    (certTreeNode4
      (certTreeMk16 478965026542 479108530376 479251793122 479394815597 479537598615
        479680142984 479822449510 479964518993 480106352230 480247950015 480389313136
        480530442378 480671338522 480812002345 480952434619 481092636115)
      (certTreeMk16 481232607597 481372349828 481511863565 481651149561 481790208568
        481929041332 482067648595 482206031097 482344189573 482482124756 482619837374
        482757328150 482894597808 483031647064 483168476632 483305087223)
      (certTreeMk16 483441479545 483577654301 483713612191 483849353913 483984880160
        484120191623 484255288988 484390172939 484524844157 484659303318 484793551097
        484927588163 485061415185 485195032827 485328441750 485461642611)
      (certTreeMk16 485594636066 485727422766 485860003361 485992378495 486124548811
        486256514949 486388277545 486519837233 486651194643 486782350403 486913305138
        487044059469 487174614016 487304969394 487435126217 487565085095))
    (certTreeNode4
      (certTreeMk16 487694846635 487824411442 487953780118 488082953262 488211931471
        488340715338 488469305454 488597702407 488725906783 488853919165 488981740133
        489109370265 489236810135 489364060316 489491121378 489617993887)
      (certTreeMk16 489744678409 489871175506 489997485737 490123609658 490249547826
        490375300791 490500869104 490626253311 490751453958 490876471586 491001306736
        491125959944 491250431746 491374722675 491498833261 491622764033)
      (certTreeMk16 491746515515 491870088231 491993482703 492116699449 492239738985
        492362601827 492485288485 492607799471 492730135290 492852296450 492974283453
        493096096799 493217736989 493339204518 493460499881 493581623570)
      (certTreeMk16 493702576077 493823357888 493943969490 494064411368 494184684002
        494304787874 494424723460 494544491236 494664091677 494783525255 494902792437
        495021893694 495140829490 495259600289 495378206554 495496648743))
    (certTreeNode4
      (certTreeMk16 495614927315 495733042727 495850995432 495968785882 496086414529
        496203881819 496321188201 496438334118 496555320015 496672146331 496788813505
        496905321977 497021672180 497137864549 497253899516 497369777511)
      (certTreeMk16 497485498963 497601064298 497716473941 497831728316 497946827844
        498061772945 498176564036 498291201535 498405685855 498520017411 498634196612
        498748223870 498862099591 498975824182 499089398049 499202821593)
      (certTreeMk16 499316095216 499429219319 499542194299 499655020553 499767698477
        499880228463 499992610903 500104846188 0 0 0
        0 0 0 0 0)
      (certTreeMk16 0 0 0 0 0
        0 0 0 0 0 0
        0 0 0 0 0))

/-- Full depth-$10$ certificate tree for `lambertWLo` covering `[0, 1024)`. -/
@[expose] def lambertWTree : CertTree :=
  certTreeNode4 lambertWSub0 lambertWSub1 lambertWSub2 (.leaf 0)

/-- Certified numerator bounding $10^{11} W_0(m)$ from below for $1 \le m \le 743$. -/
@[expose] def lambertWLo (m : ℕ) : ℕ :=
  certTreeGet 10 lambertWTree 0 m

/-- Certified numerator bounding $10^{11} W_0(m)$ from above for $1 \le m \le 743$. -/
@[expose] def lambertWHi (m : ℕ) : ℕ :=
  lambertWLo m + 1

@[simp] theorem lambertWHi_apply (m : ℕ) : lambertWHi m = lambertWLo m + 1 := rfl

private def checkLambertWEntry (m : ℕ) : Bool :=
  cond (Nat.ble 1 m && Nat.ble m 743)
    (forceNat (lambertWLo m) fun w ↦
      Prod.casesOn (expRatBounds w lambertWScale) fun _ rest1 ↦
        Prod.casesOn rest1 fun eHi1 eDen1 ↦
          Prod.casesOn (expRatBounds (w + 1) lambertWScale) fun eLo2 rest2 ↦
            Prod.casesOn rest2 fun _ eDen2 ↦
              Nat.ble 1 w && Nat.ble (w + 1) (6 * lambertWScale) &&
                Nat.ble (w * eHi1) (m * lambertWScale * eDen1) &&
                Nat.ble (m * lambertWScale * eDen2) ((w + 1) * eLo2))
    true

private lemma checkLambertW_c0 : allTree 7 checkLambertWEntry 0 = true := by rfl
private lemma checkLambertW_c1 : allTree 7 checkLambertWEntry 1 = true := by rfl
private lemma checkLambertW_c2 : allTree 7 checkLambertWEntry 2 = true := by rfl
private lemma checkLambertW_c3 : allTree 7 checkLambertWEntry 3 = true := by rfl
private lemma checkLambertW_c4 : allTree 7 checkLambertWEntry 4 = true := by rfl
private lemma checkLambertW_c5 : allTree 7 checkLambertWEntry 5 = true := by rfl

/-- Certified $10^{-11}$-width rational enclosure for $W_0(m)$ for all $1 \le m \le 743$. -/
theorem lambertW_nat_bounds {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 743) :
    0 < lambertWLo m ∧
      (lambertWLo m : ℝ) / (lambertWScale : ℝ) ≤ Real.lambertW (m : ℝ) ∧
      Real.lambertW (m : ℝ) ≤ (lambertWHi m : ℝ) / (lambertWScale : ℝ) := by
  have hchk : checkLambertWEntry m = true := by
    by_cases h1 : m < 128
    · simpa using (allTree_eq_true_iff 7 checkLambertWEntry 0).mp checkLambertW_c0 m h1
    · by_cases h2 : m < 256
      · have h := (allTree_eq_true_iff 7 checkLambertWEntry 1).mp checkLambertW_c1
          (m - 128) (by omega)
        rwa [show 2 ^ 7 * 1 + (m - 128) = m by omega] at h
      · by_cases h3 : m < 384
        · have h := (allTree_eq_true_iff 7 checkLambertWEntry 2).mp checkLambertW_c2
            (m - 256) (by omega)
          rwa [show 2 ^ 7 * 2 + (m - 256) = m by omega] at h
        · by_cases h4 : m < 512
          · have h := (allTree_eq_true_iff 7 checkLambertWEntry 3).mp checkLambertW_c3
              (m - 384) (by omega)
            rwa [show 2 ^ 7 * 3 + (m - 384) = m by omega] at h
          · by_cases h5 : m < 640
            · have h := (allTree_eq_true_iff 7 checkLambertWEntry 4).mp checkLambertW_c4
                (m - 512) (by omega)
              rwa [show 2 ^ 7 * 4 + (m - 512) = m by omega] at h
            · have h := (allTree_eq_true_iff 7 checkLambertWEntry 5).mp checkLambertW_c5
                (m - 640) (by omega)
              rwa [show 2 ^ 7 * 5 + (m - 640) = m by omega] at h
  have hcond : (Nat.ble 1 m && Nat.ble m 743) = true := by
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
    exact ⟨hm1, hm2⟩
  simp only [checkLambertWEntry, hcond, Bool.cond_true, forceNat_eq] at hchk
  set w := lambertWLo m
  rcases h1 : expRatBounds w lambertWScale with ⟨eLo1, eHi1, eDen1⟩
  rcases h2 : expRatBounds (w + 1) lambertWScale with ⟨eLo2, eHi2, eDen2⟩
  rw [h1, h2] at hchk
  simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
  obtain ⟨⟨⟨hw_pos, hw_top⟩, hle1⟩, hle2⟩ := hchk
  have hscale : 1 ≤ lambertWScale := by simp [lambertWScale]
  have hscale_pos : (0 : ℝ) < (lambertWScale : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_lt : w < 256 * lambertWScale := by omega
  have hw1_lt : w + 1 < 256 * lambertWScale := by omega
  obtain ⟨heDen1_pos, _, _, hexp_hi1⟩ := expRatBounds_spec hscale hw_lt
  obtain ⟨heDen2_pos, _, hexp_lo2, _⟩ := expRatBounds_spec hscale hw1_lt
  rw [h1] at heDen1_pos hexp_hi1
  rw [h2] at heDen2_pos hexp_lo2
  dsimp only at heDen1_pos hexp_hi1 heDen2_pos hexp_lo2
  have hm_ge : -Real.exp (-1) ≤ (m : ℝ) := by
    linarith [Real.exp_pos (-1), Nat.cast_nonneg (α := ℝ) m]
  have hw_div_ge : -1 ≤ (w : ℝ) / (lambertWScale : ℝ) := by
    linarith [show (0 : ℝ) ≤ (w : ℝ) / lambertWScale by positivity]
  have hw1_div_ge : -1 ≤ ((w + 1 : ℕ) : ℝ) / (lambertWScale : ℝ) := by
    linarith [show (0 : ℝ) ≤ ((w + 1 : ℕ) : ℝ) / lambertWScale by positivity]
  refine ⟨by omega, ?_, ?_⟩
  · rw [Real.le_lambertW_iff hm_ge hw_div_ge]
    have hmul : ((w : ℝ) / (lambertWScale : ℝ)) * Real.exp ((w : ℝ) / (lambertWScale : ℝ)) ≤
        ((w : ℝ) / (lambertWScale : ℝ)) * ((eHi1 : ℝ) / (eDen1 : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp_hi1 (by positivity)
    refine hmul.trans ?_
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hscale_pos (Nat.cast_pos.mpr heDen1_pos))]
    have hcast : ((w * eHi1 : ℕ) : ℝ) ≤ ((m * lambertWScale * eDen1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hle1
    push_cast at hcast
    linarith
  · rw [lambertWHi, Real.lambertW_le_iff hm_ge hw1_div_ge]
    have hmul : (((w + 1 : ℕ) : ℝ) / (lambertWScale : ℝ)) * ((eLo2 : ℝ) / (eDen2 : ℝ)) ≤
        (((w + 1 : ℕ) : ℝ) / (lambertWScale : ℝ)) *
          Real.exp (((w + 1 : ℕ) : ℝ) / (lambertWScale : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp_lo2 (by positivity)
    refine le_trans ?_ hmul
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos hscale_pos (Nat.cast_pos.mpr heDen2_pos))]
    have hcast : ((m * lambertWScale * eDen2 : ℕ) : ℝ) ≤ (((w + 1) * eLo2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hle2
    push_cast at hcast ⊢
    linarith

/-! ### Certified rational lower bounds for `Real.log` ($2 \le n \le 310$) -/

/-- Common denominator $10^7$ for the rational lower bounds on $\ln n$. -/
@[expose] def logNatScale : ℕ := 10000000

/-- Definitional unfolding of `logNatScale`. -/
theorem logNatScale_def : logNatScale = 10000000 := rfl

/-- Certificate subtree for `logNatLo` on `[0, 256)`. -/
@[expose] def logNatSub0 : CertTree :=
  certTreeNode4
    (certTreeNode4
      (certTreeMk16 0 0 6931471 10986122 13862943 16094379 17917594 19459101
        20794415 21972245 23025850 23978952 24849066 25649493 26390573 27080502)
      (certTreeMk16 27725887 28332133 28903717 29444389 29957322 30445224 30910424 31354942
        31780538 32188758 32580965 32958368 33322045 33672958 34011973 34339872)
      (certTreeMk16 34657359 34965075 35263605 35553480 35835189 36109179 36375861 36635616
        36888794 37135720 37376696 37612001 37841896 38066624 38286413 38501476)
      (certTreeMk16 38712010 38918202 39120230 39318256 39512437 39702919 39889840 40073331
        40253516 40430512 40604430 40775374 40943445 41108738 41271343 41431347))
    (certTreeNode4
      (certTreeMk16 41588830 41743872 41896547 42046926 42195077 42341065 42484952 42626798
        42766661 42904594 43040650 43174881 43307333 43438054 43567088 43694478)
      (certTreeMk16 43820266 43944491 44067192 44188406 44308167 44426512 44543472 44659081
        44773368 44886363 44998096 45108595 45217885 45325994 45432947 45538768)
      (certTreeMk16 45643481 45747109 45849674 45951198 46051701 46151205 46249728 46347289
        46443908 46539603 46634390 46728288 46821312 46913478 47004803 47095302)
      (certTreeMk16 47184988 47273878 47361984 47449321 47535901 47621739 47706846 47791234
        47874917 47957905 48040210 48121843 48202815 48283137 48362819 48441870))
    (certTreeNode4
      (certTreeMk16 48520302 48598124 48675344 48751973 48828019 48903491 48978397 49052747
        49126548 49199809 49272536 49344739 49416424 49487598 49558270 49628446)
      (certTreeMk16 49698132 49767337 49836066 49904325 49972122 50039463 50106352 50172798
        50238805 50304379 50369526 50434251 50498560 50562458 50625950 50689042)
      (certTreeMk16 50751738 50814043 50875963 50937502 50998664 51059454 51119877 51179938
        51239639 51298987 51357984 51416635 51474944 51532915 51590552 51647859)
      (certTreeMk16 51704839 51761497 51817835 51873858 51929568 51984970 52040066 52094861
        52149357 52203558 52257466 52311086 52364419 52417470 52470240 52522734))
    (certTreeNode4
      (certTreeMk16 52574953 52626901 52678581 52729995 52781146 52832037 52882670 52933048
        52983173 53033049 53082676 53132059 53181199 53230099 53278761 53327187)
      (certTreeMk16 53375380 53423342 53471075 53518581 53565862 53612921 53659760 53706380
        53752784 53798973 53844950 53890717 53936275 53981627 54026773 54071717)
      (certTreeMk16 54116460 54161004 54205349 54249500 54293456 54337220 54380793 54424177
        54467373 54510384 54553211 54595855 54638318 54680601 54722706 54764635)
      (certTreeMk16 54806389 54847969 54889377 54930614 54971682 55012582 55053315 55093883
        55134287 55174528 55214609 55254529 55294290 55333894 55373342 55412635))

/-- Certificate subtree for `logNatLo` on `[256, 512)`. -/
@[expose] def logNatSub1 : CertTree :=
  certTreeNode4
    (certTreeNode4
      (certTreeMk16 55451774 55490760 55529595 55568280 55606816 55645204 55683445 55721540
        55759491 55797298 55834963 55872486 55909869 55947113 55984219 56021188)
      (certTreeMk16 56058020 56094717 56131281 56167710 56204008 56240175 56276211 56312117
        56347896 56383546 56419070 56454468 56489742 56524891 56559918 56594822)
      (certTreeMk16 56629604 56664266 56698809 56733232 56767538 56801726 56835797 56869753
        56903594 56937321 56970934 57004435 57037824 57071102 57104270 57137328)
      (certTreeMk16 57170277 57203117 57235851 57268477 57300997 57333412 57365722 0
        0 0 0 0 0 0 0 0))
    (.leaf 0) (.leaf 0) (.leaf 0)

/-- Full depth-$9$ certificate tree for `logNatLo` covering `[0, 512)`. -/
@[expose] def logNatTree : CertTree :=
  .node logNatSub0 logNatSub1

/-- Certified numerator bounding $10^7 \ln n$ from below for $2 \le n \le 310$. -/
@[expose] def logNatLo (n : ℕ) : ℕ :=
  certTreeGet 9 logNatTree 0 n

private def checkLogEntry (n : ℕ) : Bool :=
  if Nat.ble 2 n && Nat.ble n 310 then
    forceNat (logNatLo n) fun l ↦
      Prod.casesOn (expRatBounds l logNatScale) fun _ rest ↦
        Prod.casesOn rest fun eHi eDen ↦
          Nat.ble 1 l && Nat.ble (l + 1) (6 * logNatScale) && Nat.ble eHi (n * eDen)
  else true

private lemma checkLog_all : allTree 9 checkLogEntry 0 = true := by rfl

/-- Certified rational lower bound $\mathrm{logNatLo}(n) / 10^7 \le \ln n$ for all
$2 \le n \le 310$. -/
theorem log_nat_ge_cert {n : ℕ} (hn1 : 2 ≤ n) (hn2 : n ≤ 310) :
    0 < logNatLo n ∧ (logNatLo n : ℝ) / (logNatScale : ℝ) ≤ Real.log (n : ℝ) := by
  have hchk : checkLogEntry n = true := by
    simpa using (allTree_eq_true_iff 9 checkLogEntry 0).mp checkLog_all n (by omega)
  have hcond : (Nat.ble 2 n && Nat.ble n 310) = true := by
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
    exact ⟨hn1, hn2⟩
  simp only [checkLogEntry, hcond, ↓reduceIte, forceNat_eq] at hchk
  set l := logNatLo n
  rcases h1 : expRatBounds l logNatScale with ⟨eLo, eHi, eDen⟩
  rw [h1] at hchk
  simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
  obtain ⟨⟨hl_pos, hl_top⟩, hle⟩ := hchk
  have hscale : 1 ≤ logNatScale := by simp [logNatScale]
  obtain ⟨heDen_pos, _, _, hexp_hi⟩ := expRatBounds_spec hscale (num := l) (by omega)
  rw [h1] at heDen_pos hexp_hi
  refine ⟨by omega, ?_⟩
  rw [Real.le_log_iff_exp_le (Nat.cast_pos.mpr (by omega))]
  refine hexp_hi.trans ?_
  rw [div_le_iff₀ (Nat.cast_pos.mpr heDen_pos)]
  exact_mod_cast hle

end Papers.arxiv_2408_14182
