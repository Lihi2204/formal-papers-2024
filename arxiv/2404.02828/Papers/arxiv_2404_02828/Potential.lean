module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel de Bondt, "A camel with a less
   strict diet", arXiv:2404.02828 (v1), https://arxiv.org/abs/2404.02828v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Piecewise-Linear Exponential Potential Function (`arXiv:2404.02828v1`, Section 1)

This module formalizes the piecewise-linear exponential potential function $p_B$ and its inverse
$p_B^{-1}$ introduced in Section 1 of Michiel de Bondt, *"A camel with a less strict diet"*,
`arXiv:2404.02828v1`.

## Main declarations

* `potential`: The piecewise-linear exponential potential function
  $p_B(x) = (1 + 2/B)^{\lfloor x \rfloor}(1 + \frac{2}{B}(x - \lfloor x \rfloor))$,
  with positivity (`potential_pos`), strict monotonicity (`potential_strictMono`), integer
  translation (`potential_add_one`, `potential_add_nat`), convexity (`potential_convex_comb`,
  `potential_jensen_two`, `potential_jensen_three`), and cell-wise increment bounds
  (`potential_sub_le_split`).
* `invPotential`: The closed-form inverse potential $p_B^{-1} : (0, \infty) \to \mathbb{R}$, with
  left/right inverse identities (`invPotential_potential`, `potential_invPotential`), order
  equivalences (`invPotential_le_iff`, `le_invPotential_iff`), power scaling
  (`invPotential_pow_mul`), linear segment formulas (`invPotential_linear_base`,
  `invPotential_linear_cell`), and concavity (`invPotential_midpoint_ge`).

## Source correspondence

* Section 1, p. 2: Definition of $p_B : \mathbb{R} \to \mathbb{R}$ and its properties.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_02828

/-- The piecewise-linear exponential potential function
$$p_B(x) = \left(1 + \frac{2}{B}\right)^{\lfloor x \rfloor}
  \left(1 + \frac{2}{B}(x - \lfloor x \rfloor)\right).$$ -/
@[expose] noncomputable def potential (B x : ℝ) : ℝ :=
  (1 + 2 / B) ^ ⌊x⌋ * (1 + (2 / B) * (x - ⌊x⌋))

/-- Unfolding lemma for `potential`. -/
lemma potential_def (B x : ℝ) :
    potential B x = (1 + 2 / B) ^ ⌊x⌋ * (1 + (2 / B) * (x - ⌊x⌋)) :=
  rfl

/-- At integer points $n \in \mathbb{Z}$, $p_B(n) = (1 + 2/B)^n$. -/
@[simp]
lemma potential_int (B : ℝ) (n : ℤ) :
    potential B n = (1 + 2 / B) ^ n := by
  simp [potential_def]

/-- At $0$, $p_B(0) = 1$. -/
@[simp]
lemma potential_zero (B : ℝ) : potential B 0 = 1 := by
  simpa using potential_int B 0

/-- At $1$, $p_B(1) = 1 + 2/B$. -/
@[simp]
lemma potential_one (B : ℝ) : potential B 1 = 1 + 2 / B := by
  simpa using potential_int B 1

/-- Affine support line of $p_B$ associated with cell $[k, k + 1]$. -/
private noncomputable def cellLine (B : ℝ) (k : ℤ) (x : ℝ) : ℝ :=
  (1 + 2 / B) ^ k * (1 + (2 / B) * (x - k))

private lemma cellLine_step {B : ℝ} (hB : 0 < B) (k : ℤ) (x : ℝ) :
    cellLine B (k + 1) x - cellLine B k x =
      (1 + 2 / B) ^ k * (4 / B ^ 2) * (x - ((k : ℝ) + 1)) := by
  have hr : 1 + 2 / B ≠ 0 := by positivity
  unfold cellLine
  rw [zpow_add_one₀ hr]
  push_cast
  field_simp [ne_of_gt hB]
  ring

private lemma cellLine_le_of_le {B : ℝ} (hB : 0 < B) {k m : ℤ} {x : ℝ}
    (hkm : k ≤ m) (hxm : (m : ℝ) ≤ x) :
    cellLine B k x ≤ cellLine B m x := by
  have hnonneg : 0 ≤ m - k := sub_nonneg.mpr hkm
  lift (m - k) to ℕ using hnonneg with d hd
  have hm : m = k + (d : ℤ) := by omega
  subst hm
  clear hd hkm
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : ((k + (d : ℤ) : ℤ) : ℝ) + 1 ≤ x := by push_cast at hxm ⊢; linarith
    have h2 : ((k + (d : ℤ) : ℤ) : ℝ) ≤ x := by linarith
    have hstep := cellLine_step hB (k + (d : ℤ)) x
    have hr : 0 ≤ (1 + 2 / B) ^ (k + (d : ℤ)) := zpow_nonneg (by positivity) _
    have hdiff : 0 ≤ cellLine B (k + (d : ℤ) + 1) x - cellLine B (k + (d : ℤ)) x := by
      rw [hstep]
      positivity
    have hcast : k + ((d + 1 : ℕ) : ℤ) = k + (d : ℤ) + 1 := by omega
    rw [hcast]
    have hih := ih h2
    linarith

private lemma cellLine_le_of_ge {B : ℝ} (hB : 0 < B) {k m : ℤ} {x : ℝ}
    (hmk : m ≤ k) (hxm : x ≤ (m : ℝ)) :
    cellLine B k x ≤ cellLine B m x := by
  have hnonneg : 0 ≤ k - m := sub_nonneg.mpr hmk
  lift (k - m) to ℕ using hnonneg with d hd
  have hk : k = m + (d : ℤ) := by omega
  subst hk
  clear hd hmk
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : x ≤ ((m + (d : ℤ) : ℤ) : ℝ) + 1 := by
      have : ((m : ℝ)) ≤ ((m + (d : ℤ) : ℤ) : ℝ) := by
        push_cast; linarith [show (0 : ℝ) ≤ d by positivity]
      linarith
    have hstep := cellLine_step hB (m + (d : ℤ)) x
    have hr : 0 ≤ (1 + 2 / B) ^ (m + (d : ℤ)) := zpow_nonneg (by positivity) _
    have hneg : cellLine B (m + (d : ℤ) + 1) x - cellLine B (m + (d : ℤ)) x ≤ 0 := by
      rw [hstep]
      have : x - (((m + (d : ℤ) : ℤ) : ℝ) + 1) ≤ 0 := sub_nonpos.mpr h1
      nlinarith [show (0 : ℝ) ≤ (1 + 2 / B) ^ (m + (d : ℤ)) * (4 / B ^ 2) by positivity]
    have hcast : m + ((d + 1 : ℕ) : ℤ) = m + (d : ℤ) + 1 := by omega
    rw [hcast]
    linarith

/-- Every cell affine support line lies below $p_B(x)$ everywhere on $\mathbb{R}$. -/
private lemma cellLine_le_potential {B : ℝ} (hB : 0 < B) (k : ℤ) (x : ℝ) :
    cellLine B k x ≤ potential B x := by
  have heq : potential B x = cellLine B ⌊x⌋ x := rfl
  rw [heq]
  rcases le_total k ⌊x⌋ with hkm | hmk
  · exact cellLine_le_of_le hB hkm (Int.floor_le x)
  · rcases eq_or_lt_of_le hmk with rfl | hlt
    · exact le_rfl
    · have h1 : ⌊x⌋ + 1 ≤ k := by omega
      have hx1 : x ≤ ((⌊x⌋ + 1 : ℤ) : ℝ) := by
        push_cast
        exact le_of_lt (Int.lt_floor_add_one x)
      exact le_trans (cellLine_le_of_ge hB h1 hx1) (by
        have hstep := cellLine_step hB ⌊x⌋ x
        have hr : 0 ≤ (1 + 2 / B) ^ ⌊x⌋ * (4 / B ^ 2) := by positivity
        have hsub : x - ((⌊x⌋ : ℝ) + 1) ≤ 0 := by linarith [Int.lt_floor_add_one x]
        nlinarith)

/-- On $[k, k + 1]$ for $k \in \mathbb{Z}$, $p_B$ is affine with base $(1 + 2/B)^k$. -/
lemma potential_of_mem_Icc {B x : ℝ} (hB : 0 < B) {k : ℤ} (hk1 : (k : ℝ) ≤ x) (hk2 : x ≤ k + 1) :
    potential B x = (1 + 2 / B) ^ k * (1 + (2 / B) * (x - k)) := by
  rcases eq_or_lt_of_le hk2 with rfl | hlt
  · have hcast : (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [hcast, potential_int]
    have hr : 1 + 2 / B ≠ 0 := by positivity
    rw [zpow_add_one₀ hr]
    have hsub : ((k + 1 : ℤ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hsub]
    ring
  · have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨hk1, by exact_mod_cast hlt⟩
    simp [potential_def, hfl]

/-- Translation property $p_B(x + 1) = (1 + 2/B) p_B(x)$ for $B > 0$. -/
lemma potential_add_one {B : ℝ} (hB : 0 < B) (x : ℝ) :
    potential B (x + 1) = (1 + 2 / B) * potential B x := by
  have h1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have h2 : x + 1 ≤ ((⌊x⌋ + 1 : ℤ) : ℝ) + 1 := by
    have : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    push_cast
    linarith
  have h1' : ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ x + 1 := by push_cast; linarith
  rw [potential_of_mem_Icc hB h1' h2, potential_def]
  have hr : (1 + 2 / B) ≠ 0 := by positivity
  rw [zpow_add_one₀ hr]
  push_cast
  ring

/-- Translation by a natural number $m \in \mathbb{N}$: $p_B(x + m) = (1 + 2/B)^m p_B(x)$. -/
lemma potential_add_nat {B : ℝ} (hB : 0 < B) (x : ℝ) (m : ℕ) :
    potential B (x + m) = (1 + 2 / B) ^ m * potential B x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : x + ((m + 1 : ℕ) : ℝ) = (x + m) + 1 := by push_cast; ring
    rw [this, potential_add_one hB, ih, pow_succ']
    ring

/-- Positivity of $p_B(x)$ for all $x \in \mathbb{R}$ when $B > 0$. -/
lemma potential_pos {B : ℝ} (hB : 0 < B) (x : ℝ) : 0 < potential B x := by
  rw [potential_def]
  have hr : 0 < 1 + 2 / B := by positivity
  have hfrac : 0 ≤ x - ⌊x⌋ := sub_nonneg.mpr (Int.floor_le x)
  have hlin : 0 < 1 + (2 / B) * (x - ⌊x⌋) := by positivity
  exact mul_pos (zpow_pos hr _) hlin

/-- Non-negativity of $p_B(x)$ when $B > 0$. -/
lemma potential_nonneg {B : ℝ} (hB : 0 < B) (x : ℝ) : 0 ≤ potential B x :=
  le_of_lt (potential_pos hB x)

/-- Strict monotonicity of $p_B$ on $\mathbb{R}$ when $B > 0$. -/
lemma potential_strictMono {B : ℝ} (hB : 0 < B) : StrictMono (potential B) := by
  intro x y hxy
  have hly : cellLine B ⌊x⌋ y ≤ potential B y := cellLine_le_potential hB ⌊x⌋ y
  have hr : 0 < (1 + 2 / B) ^ ⌊x⌋ * (2 / B) := by positivity
  have hcell : cellLine B ⌊x⌋ x < cellLine B ⌊x⌋ y := by
    unfold cellLine
    nlinarith
  change cellLine B ⌊x⌋ x < potential B y
  exact lt_of_lt_of_le hcell hly

/-- Monotonicity of $p_B$ on $\mathbb{R}$ when $B > 0$. -/
lemma potential_mono {B : ℝ} (hB : 0 < B) : Monotone (potential B) :=
  (potential_strictMono hB).monotone

/-- Convex combination inequality for $p_B$ when $B > 0$. -/
lemma potential_convex_comb {B : ℝ} (hB : 0 < B) (x y : ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    potential B ((1 - t) * x + t * y) ≤ (1 - t) * potential B x + t * potential B y := by
  let z := (1 - t) * x + t * y
  have hz : potential B z = cellLine B ⌊z⌋ z := rfl
  have haff : cellLine B ⌊z⌋ z = (1 - t) * cellLine B ⌊z⌋ x + t * cellLine B ⌊z⌋ y := by
    unfold cellLine
    ring
  have hx := cellLine_le_potential hB ⌊z⌋ x
  have hy := cellLine_le_potential hB ⌊z⌋ y
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  rw [hz, haff]
  nlinarith

/-- Two-point midpoint convexity
$\frac{1}{2} p_B(x) + \frac{1}{2} p_B(z) \ge p_B(\frac{x+z}{2})$. -/
lemma potential_jensen_two {B : ℝ} (hB : 0 < B) (x z : ℝ) :
    potential B ((x + z) / 2) ≤ (potential B x + potential B z) / 2 := by
  have h := potential_convex_comb hB x z (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have heq1 : (1 - (1 / 2 : ℝ)) * x + (1 / 2 : ℝ) * z = (x + z) / 2 := by ring
  have heq2 : (1 - (1 / 2 : ℝ)) * potential B x + (1 / 2 : ℝ) * potential B z =
      (potential B x + potential B z) / 2 := by ring
  rw [heq1, heq2] at h
  exact h

/-- Three-point weighted convexity
$\frac{1}{3} p_B(a) + \frac{2}{3} p_B(b) \ge p_B(\frac{a+2b}{3})$. -/
lemma potential_jensen_three {B : ℝ} (hB : 0 < B) (a b : ℝ) :
    potential B ((a + 2 * b) / 3) ≤ (1 / 3) * potential B a + (2 / 3) * potential B b := by
  have h := potential_convex_comb hB a b (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
  have heq1 : (1 - (2 / 3 : ℝ)) * a + (2 / 3 : ℝ) * b = (a + 2 * b) / 3 := by ring
  have heq2 : (1 - (2 / 3 : ℝ)) * potential B a + (2 / 3 : ℝ) * potential B b =
      (1 / 3) * potential B a + (2 / 3) * potential B b := by ring
  rw [heq1, heq2] at h
  exact h

/-- Increment bound on $(-\infty, k + 1]$: slope of $p_B$ is at most $(2/B)(1 + 2/B)^k$. -/
private lemma potential_sub_le_left {B : ℝ} (hB : 0 < B) (k : ℤ) {a b : ℝ}
    (hab : a ≤ b) (hb : b ≤ (k : ℝ) + 1) :
    potential B b - potential B a ≤ (2 / B) * (1 + 2 / B) ^ k * (b - a) := by
  rcases eq_or_lt_of_le hb with rfl | hlt
  · have hcast : (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) := by push_cast; ring
    have h1 : potential B ((k : ℝ) + 1) = (1 + 2 / B) ^ (k + 1) := by
      rw [hcast, potential_int]
    have h2 : cellLine B k ((k : ℝ) + 1) = (1 + 2 / B) ^ (k + 1) := by
      unfold cellLine
      rw [zpow_add_one₀ (by positivity)]
      field_simp [ne_of_gt hB]
      ring
    have hpa : cellLine B k a ≤ potential B a := cellLine_le_potential hB k a
    have hdiff : cellLine B k ((k : ℝ) + 1) - cellLine B k a =
        (2 / B) * (1 + 2 / B) ^ k * (((k : ℝ) + 1) - a) := by
      unfold cellLine; ring
    linarith
  · have hfl_lt : ⌊b⌋ < k + 1 := Int.floor_lt.mpr (by exact_mod_cast hlt)
    have hfl_le : ⌊b⌋ ≤ k := by omega
    have hpb : potential B b = cellLine B ⌊b⌋ b := rfl
    have hpa : cellLine B ⌊b⌋ a ≤ potential B a := cellLine_le_potential hB ⌊b⌋ a
    have hdiff : cellLine B ⌊b⌋ b - cellLine B ⌊b⌋ a =
        (2 / B) * (1 + 2 / B) ^ ⌊b⌋ * (b - a) := by
      unfold cellLine; ring
    have hr1 : (1 : ℝ) ≤ 1 + 2 / B := by linarith [show (0 : ℝ) < 2 / B by positivity]
    have hpow_le : (1 + 2 / B) ^ ⌊b⌋ ≤ (1 + 2 / B) ^ k :=
      zpow_le_zpow_right₀ hr1 hfl_le
    have hmul_le : (2 / B) * (1 + 2 / B) ^ ⌊b⌋ * (b - a) ≤
        (2 / B) * (1 + 2 / B) ^ k * (b - a) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (sub_nonneg.mpr hab)
    linarith

/-- Increment bound on $[k + 1, k + 2]$: slope of $p_B$ equals $(2/B)(1 + 2/B)^{k+1}$. -/
private lemma potential_sub_le_right {B : ℝ} (hB : 0 < B) (k : ℤ) {a b : ℝ}
    (ha : (k : ℝ) + 1 ≤ a) (hab : a ≤ b) (hb : b ≤ (k : ℝ) + 2) :
    potential B b - potential B a ≤ (2 / B) * (1 + 2 / B) ^ (k + 1) * (b - a) := by
  have ha' : ((k + 1 : ℤ) : ℝ) ≤ a := by push_cast; linarith
  have hb' : b ≤ ((k + 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
  rw [potential_of_mem_Icc hB (le_trans ha' hab) hb',
    potential_of_mem_Icc hB ha' (le_trans hab hb')]
  push_cast
  ring_nf
  exact le_rfl

/-- Cell-wise linear upper bound on increments of $p_B$ across breakpoint $k + 1$ for
$v \le k + 2$. -/
lemma potential_sub_le_split {B : ℝ} (hB : 0 < B) {k : ℤ} {u v : ℝ}
    (huv : u ≤ v) (hv : v ≤ (k : ℝ) + 2) :
    potential B v - potential B u ≤
      (2 / B) * (1 + 2 / B) ^ k * max 0 (min v ((k : ℝ) + 1) - u) +
      (2 / B) * (1 + 2 / B) ^ (k + 1) * max 0 (v - max u ((k : ℝ) + 1)) := by
  let b1 : ℝ := (k : ℝ) + 1
  rcases le_total v b1 with hvb | hbv
  · have hm1 : max 0 (min v b1 - u) = v - u := by
      rw [min_eq_left hvb, max_eq_right (sub_nonneg.mpr huv)]
    have hm2 : max 0 (v - max u b1) = 0 := by
      rw [max_eq_right (le_trans huv hvb), max_eq_left (sub_nonpos.mpr hvb)]
    rw [hm1, hm2, mul_zero, add_zero]
    exact potential_sub_le_left hB k huv hvb
  · rcases le_total u b1 with hub | hbu
    · have hm1 : max 0 (min v b1 - u) = b1 - u := by
        rw [min_eq_right hbv, max_eq_right (sub_nonneg.mpr hub)]
      have hm2 : max 0 (v - max u b1) = v - b1 := by
        rw [max_eq_right hub, max_eq_right (sub_nonneg.mpr hbv)]
      rw [hm1, hm2]
      have h1 := potential_sub_le_left hB k hub le_rfl
      have h2 := potential_sub_le_right hB k le_rfl hbv hv
      linarith
    · have hm1 : max 0 (min v b1 - u) = 0 := by
        rw [min_eq_right hbv, max_eq_left (sub_nonpos.mpr hbu)]
      have hm2 : max 0 (v - max u b1) = v - u := by
        rw [max_eq_left hbu, max_eq_right (sub_nonneg.mpr huv)]
      rw [hm1, hm2, mul_zero, zero_add]
      exact potential_sub_le_right hB k hbu huv hv

/-- Closed-form inverse potential $p_B^{-1}(y)$ for $B > 0$ and $y > 0$. -/
@[expose] noncomputable def invPotential (B y : ℝ) : ℝ :=
  let k : ℤ := ⌊Real.log y / Real.log (1 + 2 / B)⌋
  (k : ℝ) + (B / 2) * (y / (1 + 2 / B) ^ k - 1)

/-- Right inverse identity $p_B(p_B^{-1}(y)) = y$ for $B > 0$ and $y > 0$. -/
@[simp]
lemma potential_invPotential {B y : ℝ} (hB : 0 < B) (hy : 0 < y) :
    potential B (invPotential B y) = y := by
  have hr1 : 1 < 1 + 2 / B := by linarith [show (0 : ℝ) < 2 / B by positivity]
  have hlogr : 0 < Real.log (1 + 2 / B) := Real.log_pos hr1
  let k : ℤ := ⌊Real.log y / Real.log (1 + 2 / B)⌋
  have hk_le : (k : ℝ) ≤ Real.log y / Real.log (1 + 2 / B) := Int.floor_le _
  have hlt_k1 : Real.log y / Real.log (1 + 2 / B) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hk_mul : (k : ℝ) * Real.log (1 + 2 / B) ≤ Real.log y :=
    (le_div_iff₀ hlogr).mp hk_le
  have hk1_mul : Real.log y < ((k : ℝ) + 1) * Real.log (1 + 2 / B) :=
    (div_lt_iff₀ hlogr).mp hlt_k1
  have hpow_pos : 0 < (1 + 2 / B) ^ k := zpow_pos (by positivity) k
  have hpow1_pos : 0 < (1 + 2 / B) ^ (k + 1) := zpow_pos (by positivity) (k + 1)
  have hr_pow_le : (1 + 2 / B) ^ k ≤ y := by
    rw [← Real.log_le_log_iff hpow_pos hy, Real.log_zpow]
    exact hk_mul
  have hy_lt_pow1 : y < (1 + 2 / B) ^ (k + 1) := by
    rw [← Real.log_lt_log_iff hy hpow1_pos, Real.log_zpow]
    push_cast
    exact hk1_mul
  have hratio_ge : 1 ≤ y / (1 + 2 / B) ^ k := (one_le_div hpow_pos).mpr hr_pow_le
  have hratio_lt : y / (1 + 2 / B) ^ k < 1 + 2 / B := by
    rw [div_lt_iff₀ hpow_pos]
    rw [zpow_add_one₀ (by positivity)] at hy_lt_pow1
    linarith [mul_comm ((1 + 2 / B) ^ k) (1 + 2 / B)]
  have hdelta0 : 0 ≤ (B / 2) * (y / (1 + 2 / B) ^ k - 1) := by
    have : 0 ≤ y / (1 + 2 / B) ^ k - 1 := sub_nonneg.mpr hratio_ge
    positivity
  have hdelta1 : (B / 2) * (y / (1 + 2 / B) ^ k - 1) < 1 := by
    have : y / (1 + 2 / B) ^ k - 1 < 2 / B := by linarith
    calc (B / 2) * (y / (1 + 2 / B) ^ k - 1)
        < (B / 2) * (2 / B) := mul_lt_mul_of_pos_left this (by positivity)
      _ = 1 := by field_simp [ne_of_gt hB]
  have hinv_eq : invPotential B y = (k : ℝ) + (B / 2) * (y / (1 + 2 / B) ^ k - 1) := rfl
  have hbound1 : (k : ℝ) ≤ (k : ℝ) + (B / 2) * (y / (1 + 2 / B) ^ k - 1) := by linarith
  have hbound2 : (k : ℝ) + (B / 2) * (y / (1 + 2 / B) ^ k - 1) ≤ (k : ℝ) + 1 := by linarith
  rw [hinv_eq, potential_of_mem_Icc hB hbound1 hbound2]
  have hcancel : (2 / B) * ((k : ℝ) + (B / 2) * (y / (1 + 2 / B) ^ k - 1) - (k : ℝ)) =
      y / (1 + 2 / B) ^ k - 1 := by
    field_simp [ne_of_gt hB]
    ring
  rw [hcancel]
  field_simp [ne_of_gt hpow_pos]
  ring

/-- Left inverse identity $p_B^{-1}(p_B(x)) = x$ for $B > 0$. -/
@[simp]
lemma invPotential_potential {B : ℝ} (hB : 0 < B) (x : ℝ) :
    invPotential B (potential B x) = x :=
  (potential_strictMono hB).injective (potential_invPotential hB (potential_pos hB x))

/-- Order equivalence $p_B^{-1}(y) \le x \iff y \le p_B(x)$ for $B > 0$ and $y > 0$. -/
lemma invPotential_le_iff {B y : ℝ} (hB : 0 < B) (hy : 0 < y) (x : ℝ) :
    invPotential B y ≤ x ↔ y ≤ potential B x := by
  rw [← (potential_strictMono hB).le_iff_le, potential_invPotential hB hy]

/-- Order equivalence $x \le p_B^{-1}(y) \iff p_B(x) \le y$ for $B > 0$ and $y > 0$. -/
lemma le_invPotential_iff {B : ℝ} (hB : 0 < B) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    x ≤ invPotential B y ↔ potential B x ≤ y := by
  rw [← (potential_strictMono hB).le_iff_le, potential_invPotential hB hy]

/-- Strict order equivalence $p_B^{-1}(y) < x \iff y < p_B(x)$ for $B > 0$ and $y > 0$. -/
lemma invPotential_lt_iff {B y : ℝ} (hB : 0 < B) (hy : 0 < y) (x : ℝ) :
    invPotential B y < x ↔ y < potential B x := by
  rw [← (potential_strictMono hB).lt_iff_lt, potential_invPotential hB hy]

/-- Strict order equivalence $x < p_B^{-1}(y) \iff p_B(x) < y$ for $B > 0$ and $y > 0$. -/
lemma lt_invPotential_iff {B : ℝ} (hB : 0 < B) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    x < invPotential B y ↔ potential B x < y := by
  rw [← (potential_strictMono hB).lt_iff_lt, potential_invPotential hB hy]

/-- Monotonicity of $p_B^{-1}$ on $(0, \infty)$. -/
lemma invPotential_mono {B y₁ y₂ : ℝ} (hB : 0 < B) (hy₁ : 0 < y₁) (hy : y₁ ≤ y₂) :
    invPotential B y₁ ≤ invPotential B y₂ := by
  rw [invPotential_le_iff hB hy₁, potential_invPotential hB (lt_of_lt_of_le hy₁ hy)]
  exact hy

/-- Integer power evaluation $p_B^{-1}((1 + 2/B)^n) = n$ for $B > 0$ and $n \in \mathbb{Z}$. -/
@[simp]
lemma invPotential_zpow {B : ℝ} (hB : 0 < B) (n : ℤ) :
    invPotential B ((1 + 2 / B) ^ n) = n := by
  rw [← potential_int, invPotential_potential hB]

/-- Natural power evaluation $p_B^{-1}((1 + 2/B)^m) = m$ for $B > 0$ and $m \in \mathbb{N}$. -/
@[simp]
lemma invPotential_pow {B : ℝ} (hB : 0 < B) (m : ℕ) :
    invPotential B ((1 + 2 / B) ^ m) = m := by
  simpa using invPotential_zpow hB m

/-- At $1$, $p_B^{-1}(1) = 0$ for $B > 0$. -/
@[simp]
lemma invPotential_one {B : ℝ} (hB : 0 < B) : invPotential B 1 = 0 := by
  simpa using invPotential_pow hB 0

/-- Multiplicative step identity $p_B^{-1}((1 + 2/B)^m y) = m + p_B^{-1}(y)$ for $y > 0$. -/
lemma invPotential_pow_mul {B y : ℝ} (hB : 0 < B) (hy : 0 < y) (m : ℕ) :
    invPotential B ((1 + 2 / B) ^ m * y) = (m : ℝ) + invPotential B y := by
  apply (potential_strictMono hB).injective
  have hpos : 0 < (1 + 2 / B) ^ m * y := by positivity
  rw [potential_invPotential hB hpos, add_comm (m : ℝ), potential_add_nat hB,
    potential_invPotential hB hy]

/-- Linear formula for $p_B^{-1}(y)$ on the base interval $1 \le y \le 1 + 2/B$. -/
lemma invPotential_linear_base {B y : ℝ} (hB : 0 < B) (hy1 : 1 ≤ y) (hy2 : y ≤ 1 + 2 / B) :
    invPotential B y = (B / 2) * (y - 1) := by
  apply (potential_strictMono hB).injective
  have hy_pos : 0 < y := by linarith
  rw [potential_invPotential hB hy_pos]
  have hx0 : (0 : ℝ) ≤ (B / 2) * (y - 1) := by
    have : 0 ≤ y - 1 := sub_nonneg.mpr hy1
    positivity
  have hx1 : (B / 2) * (y - 1) ≤ 1 := by
    have : y - 1 ≤ 2 / B := by linarith
    calc (B / 2) * (y - 1) ≤ (B / 2) * (2 / B) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 := by field_simp [ne_of_gt hB]
  have h0' : ((0 : ℤ) : ℝ) ≤ (B / 2) * (y - 1) := by simpa using hx0
  have h1' : (B / 2) * (y - 1) ≤ ((0 : ℤ) : ℝ) + 1 := by simpa using hx1
  rw [potential_of_mem_Icc hB h0' h1']
  simp only [zpow_zero, Int.cast_zero, sub_zero, one_mul]
  field_simp [ne_of_gt hB]
  ring

/-- Linear formula for $p_B^{-1}(y)$ on cell $(1 + 2/B)^m \le y \le (1 + 2/B)^{m+1}$. -/
lemma invPotential_linear_cell {B y : ℝ} (hB : 0 < B) (m : ℕ)
    (hy1 : (1 + 2 / B) ^ m ≤ y) (hy2 : y ≤ (1 + 2 / B) ^ (m + 1)) :
    invPotential B y = (m : ℝ) + (B / 2) * (y / (1 + 2 / B) ^ m - 1) := by
  have hpow : 0 < (1 + 2 / B) ^ m := by positivity
  have hy_pos : 0 < y := lt_of_lt_of_le hpow hy1
  have hr1 : 1 ≤ y / (1 + 2 / B) ^ m := (one_le_div hpow).mpr hy1
  have hr2 : y / (1 + 2 / B) ^ m ≤ 1 + 2 / B := by
    rw [div_le_iff₀ hpow]
    rw [pow_succ'] at hy2
    exact hy2
  have hsplit : y = (1 + 2 / B) ^ m * (y / (1 + 2 / B) ^ m) := by
    field_simp [ne_of_gt hpow]
  conv_lhs => rw [hsplit]
  rw [invPotential_pow_mul hB (by positivity) m, invPotential_linear_base hB hr1 hr2]

/-- Concavity of $p_B^{-1}$ on $(0, \infty)$: midpoint inequality. -/
lemma invPotential_midpoint_ge {B y₁ y₂ : ℝ} (hB : 0 < B) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    (invPotential B y₁ + invPotential B y₂) / 2 ≤ invPotential B ((y₁ + y₂) / 2) := by
  rw [le_invPotential_iff hB _ (by positivity)]
  calc potential B ((invPotential B y₁ + invPotential B y₂) / 2)
      ≤ (potential B (invPotential B y₁) + potential B (invPotential B y₂)) / 2 :=
        potential_jensen_two hB _ _
    _ = (y₁ + y₂) / 2 := by
        rw [potential_invPotential hB hy₁, potential_invPotential hB hy₂]

end Papers.arxiv_2404_02828
