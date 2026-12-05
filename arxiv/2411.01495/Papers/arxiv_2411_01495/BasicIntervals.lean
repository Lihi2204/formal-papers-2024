module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Thiparat Chotibut,
   Fryderyk Falniowski, Michał Misiurewicz, Georgios Piliouras, "Interval maps mimicking circle
   rotations", arXiv:2411.01495, https://arxiv.org/abs/2411.01495. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01495.Defs

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Intervals, Piecewise-Rotation Itinerary, and Forward Orbit of $y_+$

This module formalizes the basic subinterval partition $[m/n, (m + 1)/n]$, the integer cell
itinerary $c_r$ of the piecewise rotation $G$, the unique entry $j^*$ of $G^{j^*}(0)$ into
$[-1/n, 0]$, and the forward itinerary estimates for the upper critical point $u = y_+$ from
Section 3 (`Section3`, proof of Lemma 3.1) of Bielawski, Chotibut, Falniowski, Misiurewicz, and
Piliouras, *Interval maps mimicking circle rotations* (`arXiv:2411.01495`).

## Main declarations

- `Papers.arxiv_2411_01495.basicInterval`: the basic subinterval $[m/n, (m + 1)/n]$.
- `Papers.arxiv_2411_01495.rotationCellIndex`: the exact integer cell index $c_r \in [k - n, k)$
  satisfying $G^r(0) = c_r / n$.
- `Papers.arxiv_2411_01495.idealPiecewiseRotation_iterate_zero`,
  `Papers.arxiv_2411_01495.exists_unique_rotationCellIndex_eq_neg_one`: integer itinerary of $G$
  starting from $0$ and unique arrival at $[-1/n, 0]$.
- `Papers.arxiv_2411_01495.IsRotationMimickingMap.yPlus_iterate_cell_bounds`,
  `Papers.arxiv_2411_01495.IsRotationMimickingMap.yPlus_iterate_lap`,
  `Papers.arxiv_2411_01495.IsRotationMimickingMap.yPlus_lt_iterate_n`: forward itinerary of
  $u = y_+$ and $F^n(y_+) > y_+$.

## Source correspondence

- `rotation-arXiv.tex`, Section `Section3` (lines 336–381):
  - Basic intervals & integer itinerary of $G$: `Papers.arxiv_2411_01495.basicInterval`,
    `Papers.arxiv_2411_01495.rotationCellIndex`,
    `Papers.arxiv_2411_01495.idealPiecewiseRotation_iterate_zero`,
    `Papers.arxiv_2411_01495.exists_unique_rotationCellIndex_eq_neg_one`
  - Forward itinerary of $u = y_+$:
    `Papers.arxiv_2411_01495.IsRotationMimickingMap.yPlus_iterate_cell_bounds`,
    `Papers.arxiv_2411_01495.IsRotationMimickingMap.yPlus_iterate_lap`,
    `Papers.arxiv_2411_01495.IsRotationMimickingMap.yPlus_lt_iterate_n`

## Formalization notes

None.
-/

public section

open Filter Topology Set

namespace Papers.arxiv_2411_01495

section BasicIntervals

/-- The $m$-th basic subinterval $[m/n, (m + 1)/n]$ of width $1/n$. -/
@[expose] noncomputable def basicInterval (n : ℕ) (m : ℤ) : Set ℝ :=
  Set.Icc ((m : ℝ) / (n : ℝ)) (((m + 1 : ℤ) : ℝ) / (n : ℝ))

/-- Defining formula for `basicInterval`. -/
theorem basicInterval_def (n : ℕ) (m : ℤ) :
    basicInterval n m = Set.Icc ((m : ℝ) / (n : ℝ)) (((m + 1 : ℤ) : ℝ) / (n : ℝ)) := rfl

/-- Membership characterization for `basicInterval`. -/
@[simp]
theorem mem_basicInterval_iff {n : ℕ} {m : ℤ} {x : ℝ} :
    x ∈ basicInterval n m ↔ (m : ℝ) / (n : ℝ) ≤ x ∧ x ≤ ((m + 1 : ℤ) : ℝ) / (n : ℝ) :=
  Iff.rfl

/-- Exact integer cell index $c_r = ((r k + (n - k)) \bmod n) + k - n$ such that
$G^r(0) = c_r / n$ for all $r \ge 0$ when $0 < k < n$. -/
@[expose] def rotationCellIndex (k n r : ℕ) : ℤ :=
  (((r * k + (n - k)) % n : ℕ) : ℤ) + (k : ℤ) - (n : ℤ)

/-- Defining formula for `rotationCellIndex`. -/
theorem rotationCellIndex_def (k n r : ℕ) :
    rotationCellIndex k n r = (((r * k + (n - k)) % n : ℕ) : ℤ) + (k : ℤ) - (n : ℤ) := rfl

/-- Pointwise evaluation of `rotationCellIndex`. -/
theorem rotationCellIndex_apply (k n r : ℕ) :
    rotationCellIndex k n r = (((r * k + (n - k)) % n : ℕ) : ℤ) + (k : ℤ) - (n : ℤ) := rfl

/-- At $r = 0$, the cell index is $0$ whenever $0 < k < n$. -/
@[simp]
theorem rotationCellIndex_zero {k n : ℕ} (hk : 0 < k) (hkn : k < n) :
    rotationCellIndex k n 0 = 0 := by
  unfold rotationCellIndex
  have hlt : n - k < n := by omega
  have hsub : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Int.ofNat_sub hkn.le
  rw [zero_mul, zero_add, Nat.mod_eq_of_lt hlt, hsub]
  ring

/-- Recurrence for `rotationCellIndex` when $c_r < 0$: $c_{r+1} = c_r + k$. -/
theorem rotationCellIndex_succ_of_neg {k n : ℕ} (hkn : k < n) (r : ℕ)
    (hneg : rotationCellIndex k n r < 0) :
    rotationCellIndex k n (r + 1) = rotationCellIndex k n r + (k : ℤ) := by
  have hn : 0 < n := by omega
  set a := (r * k + (n - k)) % n
  have ha_lt : a < n := Nat.mod_lt _ hn
  have hneg' : (a : ℤ) + (k : ℤ) - (n : ℤ) < 0 := hneg
  have hak_lt : a + k < n := by omega
  have hmod : ((r + 1) * k + (n - k)) % n = a + k := by
    have heq : (r + 1) * k + (n - k) = (r * k + (n - k)) + k := by ring
    rw [heq, Nat.add_mod, Nat.mod_eq_of_lt (show k < n from hkn), Nat.mod_eq_of_lt hak_lt]
  unfold rotationCellIndex
  rw [hmod, Nat.cast_add]
  ring

/-- Recurrence for `rotationCellIndex` when $c_r \ge 0$: $c_{r+1} = c_r + k - n$. -/
theorem rotationCellIndex_succ_of_nonneg {k n : ℕ} (hkn : k < n) (r : ℕ)
    (hnonneg : 0 ≤ rotationCellIndex k n r) :
    rotationCellIndex k n (r + 1) = rotationCellIndex k n r + (k : ℤ) - (n : ℤ) := by
  have hn : 0 < n := by omega
  set a := (r * k + (n - k)) % n
  have ha_lt : a < n := Nat.mod_lt _ hn
  have hnonneg' : 0 ≤ (a : ℤ) + (k : ℤ) - (n : ℤ) := hnonneg
  have hle : n ≤ a + k := by omega
  have hlt : a + k - n < n := by omega
  have hmod : ((r + 1) * k + (n - k)) % n = a + k - n := by
    have heq : (r + 1) * k + (n - k) = (r * k + (n - k)) + k := by ring
    rw [heq, Nat.add_mod, Nat.mod_eq_of_lt (show k < n from hkn)]
    have hsub : (a + k) % n = (a + k - n) % n := by
      conv_lhs => rw [show a + k = (a + k - n) + n by omega]
      rw [Nat.add_mod_right]
    rw [hsub, Nat.mod_eq_of_lt hlt]
  unfold rotationCellIndex
  rw [hmod]
  have hcast : ((a + k - n : ℕ) : ℤ) = (a : ℤ) + (k : ℤ) - (n : ℤ) := by omega
  rw [hcast]

/-- Exact orbit formula $G^r(0) = c_r / n$ for the piecewise rotation $G$ by $b = k/n$. -/
theorem idealPiecewiseRotation_iterate_zero {k n : ℕ} (hk : 0 < k) (hkn : k < n) (r : ℕ) :
    (idealPiecewiseRotation ((k : ℝ) / (n : ℝ)))^[r] 0 =
      (rotationCellIndex k n r : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_trans hk hkn)
  induction r with
  | zero =>
    rw [Function.iterate_zero_apply, rotationCellIndex_zero hk hkn]
    simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hneg : rotationCellIndex k n r < 0
    · have hlt : (rotationCellIndex k n r : ℝ) / (n : ℝ) < 0 :=
        div_neg_of_neg_of_pos (by exact_mod_cast hneg) hn_pos
      rw [idealPiecewiseRotation_of_neg hlt, rotationCellIndex_succ_of_neg hkn r hneg]
      push_cast
      field_simp
    · have hnonneg : 0 ≤ rotationCellIndex k n r := not_lt.mp hneg
      have hge : 0 ≤ (rotationCellIndex k n r : ℝ) / (n : ℝ) :=
        div_nonneg (by exact_mod_cast hnonneg) hn_pos.le
      rw [idealPiecewiseRotation_of_nonneg hge, rotationCellIndex_succ_of_nonneg hkn r hnonneg]
      push_cast
      field_simp

/-- Range bounds $k - n \le c_r \le k - 1$ for all $r \ge 0$ when $0 < k < n$. -/
theorem rotationCellIndex_bounds {k n : ℕ} (hk : 0 < k) (hkn : k < n) (r : ℕ) :
    (k : ℤ) - (n : ℤ) ≤ rotationCellIndex k n r ∧ rotationCellIndex k n r ≤ (k : ℤ) - 1 := by
  have hn : 0 < n := lt_trans hk hkn
  have hlt : (r * k + (n - k)) % n < n := Nat.mod_lt _ hn
  unfold rotationCellIndex
  omega

/-- $c_r = 0 \iff n \mid r$ when $0 < k < n$ and $\gcd(k, n) = 1$. -/
theorem rotationCellIndex_eq_zero_iff {k n : ℕ} (hk : 0 < k) (hkn : k < n)
    (hcop : Nat.Coprime k n) (r : ℕ) :
    rotationCellIndex k n r = 0 ↔ n ∣ r := by
  have hn : 0 < n := lt_trans hk hkn
  unfold rotationCellIndex
  constructor
  · intro h0
    have hrem : (r * k + (n - k)) % n = n - k := by omega
    have hq1 := Nat.div_add_mod (r * k + (n - k)) n
    rw [hrem] at hq1
    have hdvd : n ∣ r * k := ⟨(r * k + (n - k)) / n, by omega⟩
    exact hcop.symm.dvd_of_dvd_mul_right hdvd
  · rintro ⟨q, rfl⟩
    have hmul : n * q * k + (n - k) = (n - k) + n * (q * k) := by ring
    rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega

/-- At $r = n$, the cell index returns to $0$. -/
theorem rotationCellIndex_period_n {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n) :
    rotationCellIndex k n n = 0 :=
  (rotationCellIndex_eq_zero_iff hk hkn hcop n).mpr dvd_rfl

/-- For $1 \le r \le n - 1$, $c_r \ne 0$. -/
theorem rotationCellIndex_ne_zero {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) :
    rotationCellIndex k n r ≠ 0 := by
  intro h0
  have hdvd : n ∣ r := (rotationCellIndex_eq_zero_iff hk hkn hcop r).mp h0
  have hle : n ≤ r := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Injectivity of $r \mapsto c_r$ on $\{0, \dots, n - 1\}$. -/
theorem rotationCellIndex_injOn {k n : ℕ} (hcop : Nat.Coprime k n) :
    Set.InjOn (rotationCellIndex k n) (Set.Iio n) := by
  have hstep : ∀ r₁ r₂ : ℕ, r₁ < n → r₂ < n → r₁ ≤ r₂ →
      rotationCellIndex k n r₁ = rotationCellIndex k n r₂ → r₁ = r₂ := by
    intro r₁ r₂ hr₁ hr₂ hle heq
    unfold rotationCellIndex at heq
    have hrem : (r₁ * k + (n - k)) % n = (r₂ * k + (n - k)) % n := by omega
    have hq₁ := Nat.div_add_mod (r₁ * k + (n - k)) n
    have hq₂ := Nat.div_add_mod (r₂ * k + (n - k)) n
    have hrk : r₂ * k = r₁ * k + (r₂ - r₁) * k := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hle]
    have hqle : (r₁ * k + (n - k)) / n ≤ (r₂ * k + (n - k)) / n :=
      Nat.div_le_div_right (by omega)
    have hdiff : (r₂ - r₁) * k = n * ((r₂ * k + (n - k)) / n - (r₁ * k + (n - k)) / n) := by
      rw [Nat.mul_sub]
      omega
    have hdvd : n ∣ (r₂ - r₁) * k := ⟨_, hdiff⟩
    have hdvd_sub : n ∣ r₂ - r₁ := hcop.symm.dvd_of_dvd_mul_right hdvd
    by_cases hdiff0 : r₂ - r₁ = 0
    · omega
    · have hge : n ≤ r₂ - r₁ := Nat.le_of_dvd (by omega) hdvd_sub
      omega
  intro r₁ hr₁ r₂ hr₂ heq
  rcases le_total r₁ r₂ with hle | hle
  · exact hstep r₁ r₂ hr₁ hr₂ hle heq
  · exact (hstep r₂ r₁ hr₂ hr₁ hle heq.symm).symm

/-- Existence and uniqueness of $j^* \in \{1, \dots, n - 1\}$ with $c_{j^*} = -1$, so that
$G^{j^*}(0) = -1/n$ enters the critical basic interval $[-1/n, 0]$. -/
theorem exists_unique_rotationCellIndex_eq_neg_one {k n : ℕ} (hk : 0 < k) (hkn : k < n)
    (hcop : Nat.Coprime k n) :
    ∃! jStar : ℕ, 1 ≤ jStar ∧ jStar ≤ n - 1 ∧ rotationCellIndex k n jStar = -1 := by
  have hn : 0 < n := lt_trans hk hkn
  have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hbez := Nat.gcd_eq_gcd_ab k n
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  set m : ℤ := (-Nat.gcdA k n) % (n : ℤ)
  have hm_nonneg : 0 ≤ m := Int.emod_nonneg _ hn_pos.ne'
  have hm_lt : m < (n : ℤ) := Int.emod_lt_of_pos _ hn_pos
  set jStar : ℕ := m.toNat
  have hj_cast : (jStar : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
  have hj_lt : jStar < n := by omega
  have hm_dvd : (n : ℤ) ∣ m + Nat.gcdA k n := by
    have hmod := Int.mul_ediv_add_emod (-Nat.gcdA k n) (n : ℤ)
    refine ⟨-((-Nat.gcdA k n) / (n : ℤ)), ?_⟩
    dsimp [m]
    linarith
  obtain ⟨q, hq⟩ := hm_dvd
  have hjk_int : (jStar : ℤ) * (k : ℤ) + 1 = (n : ℤ) * (q * (k : ℤ) + Nat.gcdB k n) := by
    rw [hj_cast]
    calc m * (k : ℤ) + 1
        = (m + Nat.gcdA k n) * (k : ℤ) + (1 - (k : ℤ) * Nat.gcdA k n) := by ring
      _ = ((n : ℤ) * q) * (k : ℤ) + (n : ℤ) * Nat.gcdB k n := by rw [hq, hbez]; ring
      _ = (n : ℤ) * (q * (k : ℤ) + Nat.gcdB k n) := by ring
  have hjk_mod : (jStar * k) % n = n - 1 := by
    have hdiv := Nat.div_add_mod (jStar * k) n
    have hdiv_z : (n : ℤ) * ((jStar * k) / n : ℕ) + ((jStar * k) % n : ℕ) =
        (jStar : ℤ) * (k : ℤ) := by exact_mod_cast hdiv
    have hlt_rem : (((jStar * k) % n : ℕ) : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr (Nat.mod_lt _ hn)
    have hrem_nonneg : (0 : ℤ) ≤ ((jStar * k) % n : ℕ) := Nat.cast_nonneg _
    have hrem_dvd : (n : ℤ) ∣ ((jStar * k) % n : ℕ) + 1 :=
      ⟨q * (k : ℤ) + Nat.gcdB k n - ((jStar * k) / n : ℕ), by linarith⟩
    obtain ⟨t, ht⟩ := hrem_dvd
    have ht_pos : 0 < t := by nlinarith
    have ht_le : t ≤ 1 := by nlinarith
    have ht_eq : t = 1 := by omega
    rw [ht_eq, mul_one] at ht
    have hrem_eq : ((jStar * k) % n : ℕ) + 1 = n := by
      have : (((jStar * k) % n + 1 : ℕ) : ℤ) = (n : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      exact_mod_cast this
    omega
  have hc_jStar : rotationCellIndex k n jStar = -1 := by
    unfold rotationCellIndex
    have hdiv := Nat.div_add_mod (jStar * k) n
    rw [hjk_mod] at hdiv
    have heq : jStar * k + (n - k) = (n - k - 1) + n * ((jStar * k) / n + 1) := by
      rw [Nat.mul_add, mul_one]
      omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega
  have hj_ne0 : jStar ≠ 0 := by
    intro h0
    rw [h0, rotationCellIndex_zero hk hkn] at hc_jStar
    omega
  refine ⟨jStar, ⟨by omega, by omega, hc_jStar⟩, ?_⟩
  intro j ⟨_, hj2, hcj⟩
  exact rotationCellIndex_injOn hcop (by simp; omega) (by simp; omega)
    (hcj.trans hc_jStar.symm)

/-- One-step cell offset recurrence when $c_r < 0$. -/
theorem cell_step_sub_of_neg {k n : ℕ} (hn : (0 : ℝ) < (n : ℝ)) (hkn : k < n) (g : ℝ → ℝ)
    (r : ℕ) (hneg : rotationCellIndex k n r < 0) (x : ℝ) :
    intervalMap ((k : ℝ) / (n : ℝ)) g x - (rotationCellIndex k n (r + 1) : ℝ) / (n : ℝ) =
      (x - (rotationCellIndex k n r : ℝ) / (n : ℝ)) - g x := by
  rw [intervalMap_apply, rotationCellIndex_succ_of_neg hkn r hneg, Int.cast_add, Int.cast_natCast]
  field_simp
  ring

/-- One-step cell offset recurrence when $c_r \ge 0$. -/
theorem cell_step_sub_of_nonneg {k n : ℕ} (hn : (0 : ℝ) < (n : ℝ)) (hkn : k < n) (g : ℝ → ℝ)
    (r : ℕ) (hnonneg : 0 ≤ rotationCellIndex k n r) (x : ℝ) :
    intervalMap ((k : ℝ) / (n : ℝ)) g x - (rotationCellIndex k n (r + 1) : ℝ) / (n : ℝ) =
      (x - (rotationCellIndex k n r : ℝ) / (n : ℝ)) + (1 - g x) := by
  rw [intervalMap_apply, rotationCellIndex_succ_of_nonneg hkn r hnonneg,
    Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_natCast]
  field_simp
  ring

end BasicIntervals

private lemma nat_sub_one_cast_real {n : ℕ} (hn : 1 ≤ n) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [Nat.cast_sub hn, Nat.cast_one]

private lemma cell_div_le_neg_one_div {c : ℤ} {n : ℕ} (hn : (0 : ℝ) < (n : ℝ)) (hc : c ≤ -1) :
    (c : ℝ) / (n : ℝ) ≤ (-1 : ℝ) / (n : ℝ) :=
  div_le_div_of_nonneg_right (by exact_mod_cast hc) hn.le

private lemma one_div_le_cell_div {c : ℤ} {n : ℕ} (hn : (0 : ℝ) < (n : ℝ)) (hc : 1 ≤ c) :
    (1 : ℝ) / (n : ℝ) ≤ (c : ℝ) / (n : ℝ) :=
  div_le_div_of_nonneg_right (by exact_mod_cast hc) hn.le

namespace IsRotationMimickingMap

variable {k n : ℕ} {g : ℝ → ℝ} {yMinus yPlus ε : ℝ}

/-- Condition (C3) forces the upper critical point $y_+$ to lie in $(0, 1/(2n))$. -/
theorem yPlus_lt_half_inv_n (h : IsRotationMimickingMap k n g yMinus yPlus ε) :
    yPlus < 1 / (2 * (n : ℝ)) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.two_le_n
  have h1 : 0 < ((n : ℝ) - 1) * ε := mul_pos (by linarith) h.eps_pos
  have h2 := h.c3_first
  have h3 := h.c3_second
  linarith

/-- Condition (C4) forces the lower critical point $y_-$ to lie in $(-1/(2n), 0)$. -/
theorem neg_half_inv_n_lt_yMinus (h : IsRotationMimickingMap k n g yMinus yPlus ε) :
    -(1 / (2 * (n : ℝ))) < yMinus := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.two_le_n
  have h1 : 0 < ((n : ℝ) - 1) * ε := mul_pos (by linarith) h.eps_pos
  have h2 := h.c4_first
  have h3 := h.c4_second
  linarith

/-- Forward itinerary error bounds for $u = y_+$ for $1 \le r \le n$:
$F^r(y_+) - c_r / n$ stays within $(r - 1)\varepsilon$ of $1 - g(y_+) + y_+$. -/
theorem yPlus_iterate_cell_bounds (h : IsRotationMimickingMap k n g yMinus yPlus ε)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ n) :
    (1 - g yPlus + yPlus) - ((r - 1 : ℕ) : ℝ) * ε ≤
        (intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] yPlus -
          (rotationCellIndex k n r : ℝ) / (n : ℝ) ∧
      (intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] yPlus -
          (rotationCellIndex k n r : ℝ) / (n : ℝ) ≤
        (1 - g yPlus + yPlus) + ((r - 1 : ℕ) : ℝ) * ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := h.n_pos
  have hk_lt_n := h.k_lt_n
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.two_le_n
  have heps_pos : 0 < ε := h.eps_pos
  have hc3_1 := h.c3_first
  have hc3_2 := h.c3_second
  have hyp_pos : 0 < yPlus := h.yPlus_pos
  induction r with
  | zero => omega
  | succ r ih =>
    rcases eq_or_lt_of_le hr1 with h1 | hr_gt1
    · have hr0 : r = 0 := by omega
      subst hr0
      have hcz : rotationCellIndex k n 0 = 0 := rotationCellIndex_zero h.k_pos hk_lt_n
      rw [Function.iterate_one,
        cell_step_sub_of_nonneg hn_pos hk_lt_n g 0 hcz.ge, hcz]
      simp only [Int.cast_zero, zero_div, sub_zero, Nat.sub_self, Nat.cast_zero, zero_mul,
        add_zero]
      exact ⟨le_of_eq (by ring), le_of_eq (by ring)⟩
    · have hr_ge1 : 1 ≤ r := by omega
      obtain ⟨ih_lo, ih_hi⟩ := ih hr_ge1 (by omega)
      have hr_sub_le : ((r - 1 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
        rw [← nat_sub_one_cast_real (by omega : 1 ≤ n)]
        exact_mod_cast (by omega : r - 1 ≤ n - 1)
      have hmul_le : ((r - 1 : ℕ) : ℝ) * ε ≤ ((n : ℝ) - 1) * ε :=
        mul_le_mul_of_nonneg_right hr_sub_le heps_pos.le
      have hcell_lo : 0 < (intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] yPlus -
          (rotationCellIndex k n r : ℝ) / (n : ℝ) := by linarith
      have hcell_hi : (intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] yPlus -
          (rotationCellIndex k n r : ℝ) / (n : ℝ) < 1 / (2 * (n : ℝ)) := by linarith
      have hr_succ_sub : ((r + 1 - 1 : ℕ) : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by
        rw [show r + 1 - 1 = (r - 1) + 1 by omega, Nat.cast_add, Nat.cast_one]
      rw [Function.iterate_succ_apply']
      set x := (intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] yPlus
      by_cases hneg : rotationCellIndex k n r < 0
      · have hcr_le := cell_div_le_neg_one_div hn_pos (by omega : rotationCellIndex k n r ≤ -1)
        have hhalf : (-1 : ℝ) / (n : ℝ) + 1 / (2 * (n : ℝ)) = -(1 / (2 * (n : ℝ))) := by
          field_simp; ring
        have hx_lt : x < -(1 / (2 * (n : ℝ))) := by linarith
        have hgx_pos : 0 < g x := (h.g_mem_Ioo x).1
        have hgx_lt : g x < ε := h.g_lt_eps x hx_lt
        rw [cell_step_sub_of_neg hn_pos hk_lt_n g r hneg, hr_succ_sub]
        exact ⟨by linarith, by linarith⟩
      · have hnonneg : 0 ≤ rotationCellIndex k n r := not_lt.mp hneg
        have hne0 := rotationCellIndex_ne_zero h.k_pos hk_lt_n h.coprime_kn hr_ge1 (by omega)
        have hcr_ge := one_div_le_cell_div hn_pos (by omega : (1 : ℤ) ≤ rotationCellIndex k n r)
        have hhalf_lt : 1 / (2 * (n : ℝ)) < (1 : ℝ) / (n : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) hn_pos]; linarith
        have hx_gt : 1 / (2 * (n : ℝ)) < x := by linarith
        have hgx_gt : 1 - ε < g x := h.one_sub_eps_lt_g x hx_gt
        have hgx_lt1 : g x < 1 := (h.g_mem_Ioo x).2
        rw [cell_step_sub_of_nonneg hn_pos hk_lt_n g r hnonneg, hr_succ_sub]
        exact ⟨by linarith, by linarith⟩

/-- For every $0 \le r \le n - 1$, $F^r(y_+)$ lies in $(-\infty, -1/(2n)) \subset (-\infty, y_-)$
when $c_r < 0$, and in $[y_+, \infty)$ (with $> 1/(2n)$ for $r \ge 1$) when $c_r \ge 0$. -/
theorem yPlus_iterate_lap (h : IsRotationMimickingMap k n g yMinus yPlus ε)
    {r : ℕ} (hr : r ≤ n - 1) :
    (rotationCellIndex k n r < 0 →
        (intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] yPlus < -(1 / (2 * (n : ℝ))) ∧
          -(1 / (2 * (n : ℝ))) < yMinus) ∧
      (0 ≤ rotationCellIndex k n r →
        yPlus ≤ (intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] yPlus ∧
          (1 ≤ r → 1 / (2 * (n : ℝ)) < (intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] yPlus)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := h.n_pos
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.two_le_n
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · rw [rotationCellIndex_zero h.k_pos h.k_lt_n]
    simp
  · obtain ⟨hlo, hhi⟩ := h.yPlus_iterate_cell_bounds hr_pos (by omega)
    have hr_sub_le : ((r - 1 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
      rw [← nat_sub_one_cast_real (by omega : 1 ≤ n)]
      exact_mod_cast (by omega : r - 1 ≤ n - 1)
    have hmul_le : ((r - 1 : ℕ) : ℝ) * ε ≤ ((n : ℝ) - 1) * ε :=
      mul_le_mul_of_nonneg_right hr_sub_le h.eps_pos.le
    have hcell_lo : 0 < (intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] yPlus -
        (rotationCellIndex k n r : ℝ) / (n : ℝ) := by linarith [h.c3_first, h.yPlus_pos]
    have hcell_hi : (intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] yPlus -
        (rotationCellIndex k n r : ℝ) / (n : ℝ) < 1 / (2 * (n : ℝ)) := by linarith [h.c3_second]
    refine ⟨fun hneg ↦ ?_, fun hnonneg ↦ ?_⟩
    · have hcr_le := cell_div_le_neg_one_div hn_pos (by omega : rotationCellIndex k n r ≤ -1)
      have hhalf : (-1 : ℝ) / (n : ℝ) + 1 / (2 * (n : ℝ)) = -(1 / (2 * (n : ℝ))) := by
        field_simp; ring
      exact ⟨by linarith, h.neg_half_inv_n_lt_yMinus⟩
    · have hne0 := rotationCellIndex_ne_zero h.k_pos h.k_lt_n h.coprime_kn hr_pos hr
      have hcr_ge := one_div_le_cell_div hn_pos (by omega : (1 : ℤ) ≤ rotationCellIndex k n r)
      have hhalf_lt : 1 / (2 * (n : ℝ)) < (1 : ℝ) / (n : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hn_pos]; linarith
      have hgt : 1 / (2 * (n : ℝ)) < (intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] yPlus := by linarith
      exact ⟨(h.yPlus_lt_half_inv_n.trans hgt).le, fun _ ↦ hgt⟩

/-- Lower endpoint expansion: $y_+ < F^n(y_+)$ by condition (C3). -/
theorem yPlus_lt_iterate_n (h : IsRotationMimickingMap k n g yMinus yPlus ε) :
    yPlus < (intervalMap ((k : ℝ) / (n : ℝ)) g)^[n] yPlus := by
  have hn_pos : 1 ≤ n := lt_trans h.k_pos h.k_lt_n
  obtain ⟨hlo, _⟩ := h.yPlus_iterate_cell_bounds hn_pos le_rfl
  rw [rotationCellIndex_period_n h.k_pos h.k_lt_n h.coprime_kn,
    nat_sub_one_cast_real hn_pos] at hlo
  simp only [Int.cast_zero, zero_div, sub_zero] at hlo
  linarith [h.c3_first]

end IsRotationMimickingMap

end Papers.arxiv_2411_01495
