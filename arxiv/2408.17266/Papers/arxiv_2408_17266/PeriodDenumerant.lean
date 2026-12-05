module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eteri Samsonadze,
"Sufficient conditions for solvability of linear Diophantine equations, and Frobenius numbers",
arXiv:2408.17266, https://arxiv.org/abs/2408.17266.
Original paper copyright (c) 2024 Eteri Samsonadze, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2408_17266.Defs
public import Papers.arxiv_2408_17266.CoprimeAndScaling
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Fin.Tuple.Reflection
import TauCeti.Data.ZMod.MulCastHom

/-!
# Periodic Denumerant Formula and LCM-Based Solvability Criteria

This module formalizes the periodic box decomposition of Sylvester's denumerant $P(b)$ and the
resulting sufficient conditions for non-negative solvability of linear Diophantine equations
$\sum_{i=1}^n a_i x_i = b$ with $\gcd(a_1, \dots, a_n) = 1$, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2408.17266».periodBoxSet`, `Papers.«arxiv-2408.17266».periodCoeff`,
  `Papers.«arxiv-2408.17266».periodCutoff`: the bounded solution sets
  $\{x \in \mathbb{N}^n : \sum a_i x_i = r + M k,\ 0 \le x_i \le M/a_i - 1\}$, their
  cardinalities $l_k$, and the upper cutoff $s = \lfloor n - (\sum a_i + r)/M \rfloor$.
- `Papers.«arxiv-2408.17266».denumerant_eq_sum_periodCoeff`: the periodic denumerant expansion
  $P(b) = \sum_{k=0}^s l_k \binom{\lfloor b/M \rfloor + n - 1 - k}{n - 1}$.
- `Papers.«arxiv-2408.17266».sum_periodCoeff_eq`: the corrected total-count identity
  $\sum_{k=0}^s l_k = M^{n-1} / \prod_{i=1}^n a_i$, together with solvability criteria via $l_k$.
- `Papers.«arxiv-2408.17266».isSolvable_of_floor_div_ge`,
  `Papers.«arxiv-2408.17266».isSolvable_of_ge_mul_sub_sum`,
  `Papers.«arxiv-2408.17266».isSolvable_of_ge_pred_mul_tupleLcm`,
  `Papers.«arxiv-2408.17266».isSolvable_of_gt_pred_mul_sub_sum`,
  `Papers.«arxiv-2408.17266».sum_ge_add_two_iff_sub_le`: sufficient solvability thresholds based on
  `tupleLcm a` and $\sum_i a_i$.
- `Papers.«arxiv-2408.17266».periodCutoff_pair`,
  `Papers.«arxiv-2408.17266».periodCutoff_six_seventy_105`,
  `Papers.«arxiv-2408.17266».isSolvable_six_seventy_105_of_gt`,
  `Papers.«arxiv-2408.17266».frobeniusNumber_six_seventy_105`,
  `Papers.«arxiv-2408.17266».frobeniusNumber_six_seventy_105_317`: two-variable specialization and
  the explicit three- and four-variable examples $g(6, 70, 105) = g(6, 70, 105, 317) = 239$.

## Source correspondence

All references are to `Sufficient_conditions_for_solvability.tex`
(`arXiv:2408.17266`, Sections 1–2):

- Equations `(2.2)` (`\label{2.3}`), `(2.3)` (`\label{2.4}`), corrected `(2.4)` (`\label{2.6}`),
  and consequences: `periodBoxSet`, `periodCoeff`, `periodCutoff`, `denumerant_eq_sum_periodCoeff`,
  `sum_periodCoeff_eq`, `exists_periodCoeff_ne_zero`, `isSolvable_iff_exists_periodCoeff_ne_zero`,
  `isSolvable_of_periodCoeff_zero_ne_zero`, `isSolvable_of_denumerant_mod_ne_zero`.
- Theorem 2.1: `isSolvable_of_div_ge_periodCutoff`, `isSolvable_of_floor_div_ge`.
- Proposition 2.2: `isSolvable_of_ge_mul_sub_sum`, `isSolvable_of_ge_pred_mul_tupleLcm`.
- Proposition 2.3 and Introduction threshold: `isSolvable_of_gt_pred_mul_sub_sum` (unconditional
  generalization dropping the redundant side condition), `sum_ge_add_two_iff_sub_le`.
- Two-variable cutoff derivation: `periodCutoff_pair`, `isSolvable_pair_of_gt_via_cutoff`.
- Examples 2.4 and 2.9: `periodCutoff_six_seventy_105`, `isSolvable_six_seventy_105_of_gt`,
  `frobeniusNumber_six_seventy_105`, `frobeniusNumber_six_seventy_105_317`.
-/

@[expose] public section

namespace Papers.arxiv_2408_17266

/-! ### 1. Period box coefficients, cutoff bounds, and basic identities -/

/-- The period box solution set of tuples `x : Fin n → ℕ` satisfying `∑ i, a i * x i = r + M * k`
and `0 ≤ x i ≤ M / a i - 1` for all `i`, where `M = tupleLcm a`. -/
def periodBoxSet {n : ℕ} (a : Fin n → ℕ) (r k : ℕ) : Set (Fin n → ℕ) :=
  {x | (∑ i, a i * x i) = r + tupleLcm a * k ∧ ∀ i, x i ≤ tupleLcm a / a i - 1}

/-- Definitional expansion of `periodBoxSet`. -/
theorem periodBoxSet_def {n : ℕ} (a : Fin n → ℕ) (r k : ℕ) :
    periodBoxSet a r k =
      {x | (∑ i, a i * x i) = r + tupleLcm a * k ∧ ∀ i, x i ≤ tupleLcm a / a i - 1} :=
  rfl

/-- Membership characterization for `periodBoxSet`. -/
@[simp, grind =]
theorem mem_periodBoxSet_iff {n : ℕ} {a : Fin n → ℕ} {r k : ℕ} {x : Fin n → ℕ} :
    x ∈ periodBoxSet a r k ↔
      (∑ i, a i * x i) = r + tupleLcm a * k ∧ ∀ i, x i ≤ tupleLcm a / a i - 1 :=
  Iff.rfl

private def boxBoundFinset {n : ℕ} (a : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.Iic (tupleLcm a / a i - 1)

private theorem mem_boxBoundFinset_iff {n : ℕ} {a : Fin n → ℕ} {x : Fin n → ℕ} :
    x ∈ boxBoundFinset a ↔ ∀ i, x i ≤ tupleLcm a / a i - 1 := by
  simp [boxBoundFinset, Fintype.mem_piFinset, Finset.mem_Iic]

private def periodBoxFinset {n : ℕ} (a : Fin n → ℕ) (r k : ℕ) : Finset (Fin n → ℕ) :=
  {x ∈ boxBoundFinset a | ∑ i, a i * x i = r + tupleLcm a * k}

private theorem coe_periodBoxFinset {n : ℕ} (a : Fin n → ℕ) (r k : ℕ) :
    (periodBoxFinset a r k : Set (Fin n → ℕ)) = periodBoxSet a r k := by
  ext x
  simp only [Finset.mem_coe, periodBoxFinset, Finset.mem_filter, mem_boxBoundFinset_iff,
    mem_periodBoxSet_iff, and_comm]

/-- Every period box set `periodBoxSet a r k` is finite. -/
theorem finite_periodBoxSet {n : ℕ} (a : Fin n → ℕ) (r k : ℕ) :
    (periodBoxSet a r k).Finite := by
  rw [← coe_periodBoxFinset]
  exact Finset.finite_toSet _

/-- The period box coefficient counting non-negative solutions of `∑ i, a i * x i = r + M * k`
inside the box `0 ≤ x i ≤ M / a i - 1`. -/
noncomputable def periodCoeff {n : ℕ} (a : Fin n → ℕ) (r k : ℕ) : ℕ :=
  (periodBoxSet a r k).ncard

/-- Definitional expansion of `periodCoeff`. -/
theorem periodCoeff_def {n : ℕ} (a : Fin n → ℕ) (r k : ℕ) :
    periodCoeff a r k = (periodBoxSet a r k).ncard :=
  rfl

/-- `periodCoeff a r k` equals the cardinality of the filtered box `Finset`. -/
private theorem periodCoeff_eq_card_filter {n : ℕ} (a : Fin n → ℕ) (r k : ℕ) :
    periodCoeff a r k = (periodBoxFinset a r k).card := by
  rw [periodCoeff_def, ← coe_periodBoxFinset, Set.ncard_coe_finset]

/-- `periodCoeff a r k ≠ 0` if and only if `periodBoxSet a r k` is nonempty. -/
theorem periodCoeff_ne_zero_iff {n : ℕ} (a : Fin n → ℕ) (r k : ℕ) :
    periodCoeff a r k ≠ 0 ↔ (periodBoxSet a r k).Nonempty := by
  rw [periodCoeff_def, ← Nat.pos_iff_ne_zero, Set.ncard_pos (finite_periodBoxSet a r k)]

/-- `0 < periodCoeff a r k` if and only if `periodBoxSet a r k` is nonempty. -/
theorem periodCoeff_pos_iff {n : ℕ} (a : Fin n → ℕ) (r k : ℕ) :
    0 < periodCoeff a r k ↔ (periodBoxSet a r k).Nonempty := by
  rw [Nat.pos_iff_ne_zero, periodCoeff_ne_zero_iff]

/-- When `r < tupleLcm a`, the zeroth period box set `periodBoxSet a r 0` coincides with
`solutionSet a (r : ℤ)`. -/
theorem periodBoxSet_zero_eq_solutionSet {n : ℕ} {a : Fin n → ℕ} {r : ℕ}
    (hr : r < tupleLcm a) :
    periodBoxSet a r 0 = solutionSet a (r : ℤ) := by
  ext x
  rw [mem_periodBoxSet_iff, mem_solutionSet_iff, mul_zero, add_zero]
  constructor
  · rintro ⟨hsum, _⟩
    exact_mod_cast hsum
  · intro hsum
    have hsum_nat : ∑ i, a i * x i = r := by exact_mod_cast hsum
    refine ⟨hsum_nat, fun i ↦ ?_⟩
    have hle : a i * x i ≤ r := by
      rw [← hsum_nat]
      exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j * x j)) (Finset.mem_univ i)
    have hmul : a i * (tupleLcm a / a i) = tupleLcm a := Nat.mul_div_cancel' (dvd_tupleLcm a i)
    have hlt_mul : a i * x i < a i * (tupleLcm a / a i) := by
      rw [hmul]
      exact lt_of_le_of_lt hle hr
    have hlt : x i < tupleLcm a / a i := Nat.lt_of_mul_lt_mul_left hlt_mul
    omega

/-- When `r < tupleLcm a`, `periodCoeff a r 0` equals the denumerant `denumerant a (r : ℤ)`. -/
theorem periodCoeff_zero_eq_denumerant {n : ℕ} {a : Fin n → ℕ} {r : ℕ}
    (hr : r < tupleLcm a) :
    periodCoeff a r 0 = denumerant a (r : ℤ) := by
  rw [periodCoeff_def, denumerant_def, periodBoxSet_zero_eq_solutionSet hr]

/-- The periodic denumerant summation cutoff `(n * tupleLcm a - (∑ i, a i + r)) / tupleLcm a`. -/
def periodCutoff {n : ℕ} (a : Fin n → ℕ) (r : ℕ) : ℕ :=
  (n * tupleLcm a - (∑ i, a i + r)) / tupleLcm a

/-- Definitional expansion of `periodCutoff`. -/
theorem periodCutoff_def {n : ℕ} (a : Fin n → ℕ) (r : ℕ) :
    periodCutoff a r = (n * tupleLcm a - (∑ i, a i + r)) / tupleLcm a :=
  rfl

private theorem add_le_lcm_add_gcd {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    x + y ≤ Nat.lcm x y + Nat.gcd x y := by
  let d := Nat.gcd x y
  have hd : 0 < d := Nat.gcd_pos_of_pos_left y hx
  let u := x / d
  let v := y / d
  have hx_eq : x = d * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)).symm
  have hy_eq : y = d * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)).symm
  have hu : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left x y)) hd
  have hv : 1 ≤ v := Nat.div_pos (Nat.le_of_dvd hy (Nat.gcd_dvd_right x y)) hd
  have hlcm_eq : Nat.lcm x y = d * (u * v) := by
    have hmul := Nat.gcd_mul_lcm x y
    have hmul' : d * Nat.lcm x y = d * (d * (u * v)) := by
      calc d * Nat.lcm x y = x * y := hmul
      _ = (d * u) * (d * v) := by rw [← hx_eq, ← hy_eq]
      _ = d * (d * (u * v)) := by ring
    exact Nat.eq_of_mul_eq_mul_left hd hmul'
  have huv : u + v ≤ u * v + 1 := by
    have hprod : (0 : ℤ) ≤ ((u : ℤ) - 1) * ((v : ℤ) - 1) :=
      mul_nonneg (by omega) (by omega)
    zify
    linarith
  have hmul_le : d * (u + v) ≤ d * (u * v + 1) := Nat.mul_le_mul_left d huv
  change x + y ≤ Nat.lcm x y + d
  rw [hlcm_eq, hx_eq, hy_eq]
  linarith

private theorem finset_sum_le_pred_mul_lcm_add_gcd {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (a : ι → ℕ) (ha : ∀ i ∈ s, 0 < a i) :
    ∑ i ∈ s, a i ≤ (s.card - 1) * s.lcm a + s.gcd a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp [Finset.lcm_singleton, Finset.gcd_singleton]
    · have ha_s : ∀ j ∈ s, 0 < a j := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
      have hih := ih hs_ne ha_s
      have hai : 0 < a i := ha i (Finset.mem_insert_self i s)
      have hd_pos : 0 < s.gcd a := by
        rcases hs_ne with ⟨j, hj⟩
        exact Nat.pos_of_ne_zero fun h0 ↦
          (ha_s j hj).ne' (Finset.gcd_eq_zero_iff.mp h0 j hj)
      have hm_pos : 0 < s.lcm a := by
        apply Nat.pos_of_ne_zero
        intro h0
        rcases Finset.lcm_eq_zero_iff.mp h0 with ⟨j, hj, haj⟩
        exact (ha_s j hj).ne' haj
      have hd_dvd_m : s.gcd a ∣ s.lcm a := by
        rcases hs_ne with ⟨j, hj⟩
        exact (Finset.gcd_dvd hj).trans (Finset.dvd_lcm hj)
      have h2 := add_le_lcm_add_gcd hai hd_pos
      have hlcm_ins : (insert i s).lcm a = Nat.lcm (a i) (s.lcm a) := Finset.lcm_insert
      have hgcd_ins : (insert i s).gcd a = Nat.gcd (a i) (s.gcd a) := Finset.gcd_insert
      have hlcm_le : s.lcm a ≤ (insert i s).lcm a := by
        rw [hlcm_ins]
        exact Nat.le_of_dvd (Nat.lcm_pos hai hm_pos) (Nat.dvd_lcm_right _ _)
      have hlcm_gcd_le : Nat.lcm (a i) (s.gcd a) ≤ (insert i s).lcm a := by
        rw [hlcm_ins]
        refine Nat.le_of_dvd (Nat.lcm_pos hai hm_pos) ?_
        exact Nat.lcm_dvd (Nat.dvd_lcm_left _ _) (hd_dvd_m.trans (Nat.dvd_lcm_right _ _))
      have hcard : (insert i s).card - 1 = (s.card - 1) + 1 := by
        rw [Finset.card_insert_of_notMem hi]
        have hpos : 1 ≤ s.card := Finset.Nonempty.card_pos hs_ne
        omega
      rw [Finset.sum_insert hi, hcard, hgcd_ins]
      calc a i + ∑ j ∈ s, a j
          ≤ a i + ((s.card - 1) * s.lcm a + s.gcd a) := Nat.add_le_add_left hih _
        _ = (s.card - 1) * s.lcm a + (a i + s.gcd a) := by ring
        _ ≤ (s.card - 1) * (insert i s).lcm a +
              (Nat.lcm (a i) (s.gcd a) + Nat.gcd (a i) (s.gcd a)) := by
            gcongr
        _ ≤ (s.card - 1) * (insert i s).lcm a +
              ((insert i s).lcm a + Nat.gcd (a i) (s.gcd a)) := by
            gcongr
        _ = ((s.card - 1) + 1) * (insert i s).lcm a + Nat.gcd (a i) (s.gcd a) := by ring

/-- If `1 ≤ n`, all coefficients `a i` are positive, and `tupleGcd a = 1`, then
`∑ i, a i ≤ (n - 1) * tupleLcm a + 1`. -/
theorem sum_le_pred_mul_tupleLcm {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (hcop : tupleGcd a = 1) :
    ∑ i, a i ≤ (n - 1) * tupleLcm a + 1 := by
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have h := finset_sum_le_pred_mul_lcm_add_gcd Finset.univ hs a fun i _ ↦ ha i
  simpa [Finset.card_fin, ← tupleLcm_def, ← tupleGcd_def, hcop] using h

/-- Under `1 ≤ n`, positivity, `tupleGcd a = 1`, and `r < tupleLcm a`, the sum `∑ i, a i + r`
is bounded above by `n * tupleLcm a`. -/
theorem sum_add_le_mul_tupleLcm {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (hcop : tupleGcd a = 1) {r : ℕ} (hr : r < tupleLcm a) :
    ∑ i, a i + r ≤ n * tupleLcm a := by
  have hsum := sum_le_pred_mul_tupleLcm hn ha hcop
  have hn_eq : (n - 1) * tupleLcm a + tupleLcm a = n * tupleLcm a := by
    calc (n - 1) * tupleLcm a + tupleLcm a = (n - 1 + 1) * tupleLcm a := by ring
    _ = n * tupleLcm a := by rw [Nat.sub_add_cancel hn]
  omega

/-- For `1 ≤ n`, positive `a`, and any `r : ℕ`, `periodCutoff a r ≤ n - 1`. -/
theorem periodCutoff_le_pred {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (r : ℕ) :
    periodCutoff a r ≤ n - 1 := by
  have hM : 0 < tupleLcm a := tupleLcm_pos ha
  have hsum_pos : 1 ≤ ∑ i, a i := by
    have hle : a ⟨0, hn⟩ ≤ ∑ i, a i :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j)) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    exact Nat.le_trans (ha ⟨0, hn⟩) hle
  have hlt : n * tupleLcm a - (∑ i, a i + r) < n * tupleLcm a := by
    have hprod_pos : 0 < n * tupleLcm a := Nat.mul_pos hn hM
    omega
  rw [periodCutoff_def]
  have hdiv_lt : (n * tupleLcm a - (∑ i, a i + r)) / tupleLcm a < n :=
    Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hlt)
  omega

/-- Floor identity for the cutoff: for `1 ≤ n`, positive coprime `a`, and `r < tupleLcm a`,
`(periodCutoff a r : ℤ) = ⌊(n : ℝ) - ((∑ i, a i + r : ℕ) : ℝ) / tupleLcm a⌋`. -/
theorem periodCutoff_eq_floor_real {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (hcop : tupleGcd a = 1) {r : ℕ} (hr : r < tupleLcm a) :
    (periodCutoff a r : ℤ) = ⌊(n : ℝ) - ((∑ i, a i + r : ℕ) : ℝ) / tupleLcm a⌋ := by
  have hM_pos : 0 < tupleLcm a := tupleLcm_pos ha
  have hM_real : (0 : ℝ) < tupleLcm a := by exact_mod_cast hM_pos
  have hle := sum_add_le_mul_tupleLcm hn ha hcop hr
  let A : ℕ := n * tupleLcm a - (∑ i, a i + r)
  have hA_eq : (A : ℝ) = (n : ℝ) * tupleLcm a - ((∑ i, a i + r : ℕ) : ℝ) := by
    have hle' : ∑ i, a i + r ≤ n * tupleLcm a := hle
    dsimp [A]
    rw [Nat.cast_sub hle', Nat.cast_mul]
  have hdiv_eq : (A : ℝ) / tupleLcm a =
      (n : ℝ) - ((∑ i, a i + r : ℕ) : ℝ) / tupleLcm a := by
    rw [hA_eq, sub_div, mul_div_cancel_right₀ _ hM_real.ne']
  rw [periodCutoff_def, ← hdiv_eq]
  symm
  rw [Int.floor_eq_iff]
  change ((A / tupleLcm a : ℕ) : ℝ) ≤ (A : ℝ) / tupleLcm a ∧
    (A : ℝ) / tupleLcm a < ((A / tupleLcm a : ℕ) : ℝ) + 1
  have hlo : (A / tupleLcm a) * tupleLcm a ≤ A := Nat.div_mul_le_self A (tupleLcm a)
  have hhi : A < (A / tupleLcm a + 1) * tupleLcm a := by
    have hmod := Nat.mod_lt A hM_pos
    have hdiv := Nat.div_add_mod A (tupleLcm a)
    nlinarith
  have hlo_r : ((A / tupleLcm a : ℕ) : ℝ) * tupleLcm a ≤ (A : ℝ) := by exact_mod_cast hlo
  have hhi_r : (A : ℝ) < (((A / tupleLcm a : ℕ) : ℝ) + 1) * tupleLcm a := by exact_mod_cast hhi
  exact ⟨(le_div_iff₀ hM_real).mpr hlo_r, (div_lt_iff₀ hM_real).mpr hhi_r⟩

/-! ### 2. Periodic denumerant expansion and total period coefficient identity -/

private theorem card_antidiagonalTuple {n t : ℕ} (hn : 1 ≤ n) :
    (Finset.Nat.antidiagonalTuple n t).card = Nat.choose (t + n - 1) (n - 1) := by
  let e : (Fin n → ℕ) ≃ (Fin n →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  have hcard : (Finset.Nat.antidiagonalTuple n t).card =
      ((Finset.univ : Finset (Fin n)).finsuppAntidiag t).card := by
    refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.Nat.mem_antidiagonalTuple] at hx
      rw [Finset.mem_finsuppAntidiag]
      exact ⟨by simpa [e] using hx, Finset.subset_univ _⟩
    · intro x₁ _ x₂ _ h
      exact e.injective h
    · intro f hf
      rw [Finset.mem_finsuppAntidiag] at hf
      refine ⟨f, Finset.Nat.mem_antidiagonalTuple.mpr ?_, ?_⟩
      · simpa using hf.1
      · exact Finsupp.equivFunOnFinite.symm_apply_apply f
  rw [hcard, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_fin]
  have hcomm : n + t - 1 = t + n - 1 := by omega
  rw [hcomm, ← Nat.choose_symm (show t ≤ t + n - 1 by omega)]
  congr 1
  omega

/-- **Periodic denumerant formula**: for `1 ≤ n`, positive coefficients `a`, and `b : ℕ`,
`denumerant a (b : ℤ) = ∑ k ∈ Finset.Iic s, periodCoeff a r k * Nat.choose (b' + n - 1 - k) (n - 1)`
where `M = tupleLcm a`, `r = b % M`, `b' = b / M`, and `s = periodCutoff a r`. -/
theorem denumerant_eq_sum_periodCoeff {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) (b : ℕ) :
    denumerant a (b : ℤ) =
      ∑ k ∈ Finset.Iic (periodCutoff a (b % tupleLcm a)),
        periodCoeff a (b % tupleLcm a) k *
          Nat.choose (b / tupleLcm a + n - 1 - k) (n - 1) := by
  classical
  let M : ℕ := tupleLcm a
  let r : ℕ := b % M
  let b' : ℕ := b / M
  let s : ℕ := periodCutoff a r
  let m : Fin n → ℕ := fun i ↦ M / a i
  have hM_pos : 0 < M := tupleLcm_pos ha
  have hr_lt : r < M := Nat.mod_lt b hM_pos
  have hb_eq : M * b' + r = b := Nat.div_add_mod b M
  have hm_mul : ∀ i, a i * m i = M := fun i ↦ Nat.mul_div_cancel' (dvd_tupleLcm a i)
  have hm_pos : ∀ i, 0 < m i := fun i ↦ Nat.pos_of_mul_pos_left (by rw [hm_mul i]; exact hM_pos)
  let solFinset : Finset (Fin n → ℕ) :=
    {x ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Iic b) | ∑ i, a i * x i = b}
  have hcoe_sol : (solFinset : Set (Fin n → ℕ)) = solutionSet a (b : ℤ) := by
    ext x
    rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, mem_solutionSet_iff]
    constructor
    · rintro ⟨_, hsum⟩
      exact_mod_cast hsum
    · intro hsum
      have hsum_nat : ∑ i, a i * x i = b := by exact_mod_cast hsum
      refine ⟨fun i ↦ Finset.mem_Iic.mpr ?_, hsum_nat⟩
      have hle_mul : x i ≤ a i * x i := Nat.le_mul_of_pos_left (x i) (ha i)
      have hle_sum : a i * x i ≤ ∑ j, a j * x j :=
        Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j * x j)) (Finset.mem_univ i)
      omega
  have hden_card : denumerant a (b : ℤ) = solFinset.card := by
    rw [denumerant_def, ← hcoe_sol, Set.ncard_coe_finset]
  let quotFinset : ℕ → Finset (Fin n → ℕ) :=
    fun k ↦ if k ≤ b' then Finset.Nat.antidiagonalTuple n (b' - k) else ∅
  let T : Finset (Σ _ : ℕ, (Fin n → ℕ) × (Fin n → ℕ)) :=
    (Finset.Iic s).sigma fun k ↦ periodBoxFinset a r k ×ˢ quotFinset k
  have hT_card : T.card = ∑ k ∈ Finset.Iic s,
      periodCoeff a r k * Nat.choose (b' + n - 1 - k) (n - 1) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.card_product, periodCoeff_eq_card_filter]
    congr 1
    have hk_le_s : k ≤ s := Finset.mem_Iic.mp hk
    have hk_le_n : k ≤ n - 1 := hk_le_s.trans (periodCutoff_le_pred hn ha r)
    by_cases hkb : k ≤ b'
    · simp only [quotFinset, hkb, ↓reduceIte, card_antidiagonalTuple hn]
      congr 1
      omega
    · simp only [quotFinset, hkb, ↓reduceIte, Finset.card_empty]
      have hlt_k : b' < k := Nat.lt_of_not_ge hkb
      have hk_pos : 0 < k := Nat.zero_lt_of_lt hlt_k
      have hlt : b' + n - 1 - k < n - 1 := by omega
      exact (Nat.choose_eq_zero_of_lt hlt).symm
  have hbij : T.card = solFinset.card := by
    refine Finset.card_bij (fun p _ i ↦ m i * p.2.2 i + p.2.1 i) ?_ ?_ ?_
    · rintro ⟨k, y, q⟩ hp
      simp only [T, Finset.mem_sigma, Finset.mem_Iic, Finset.mem_product] at hp
      rcases hp with ⟨_, hy, hq⟩
      have hkb : k ≤ b' := by
        by_contra hnot
        simp [quotFinset, hnot] at hq
      simp only [quotFinset, hkb, ↓reduceIte, Finset.Nat.mem_antidiagonalTuple] at hq
      simp only [periodBoxFinset, Finset.mem_filter, mem_boxBoundFinset_iff] at hy
      have hsum : ∑ i, a i * (m i * q i + y i) = b := by
        calc ∑ i, a i * (m i * q i + y i)
            = ∑ i, (M * q i + a i * y i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              calc a i * (m i * q i + y i) = (a i * m i) * q i + a i * y i := by ring
              _ = M * q i + a i * y i := by rw [hm_mul i]
          _ = M * (∑ i, q i) + ∑ i, a i * y i := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = M * (b' - k) + (r + M * k) := by rw [hq, hy.2]
          _ = M * ((b' - k) + k) + r := by ring
          _ = M * b' + r := by rw [Nat.sub_add_cancel hkb]
          _ = b := hb_eq
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i ↦ Finset.mem_Iic.mpr ?_, hsum⟩
      have hle_mul : m i * q i + y i ≤ a i * (m i * q i + y i) :=
        Nat.le_mul_of_pos_left _ (ha i)
      have hle_sum : a i * (m i * q i + y i) ≤ ∑ j, a j * (m j * q j + y j) :=
        Finset.single_le_sum (f := fun j ↦ a j * (m j * q j + y j))
          (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      dsimp only
      omega
    · rintro ⟨k₁, y₁, q₁⟩ hp₁ ⟨k₂, y₂, q₂⟩ hp₂ heq
      simp only [T, Finset.mem_sigma, Finset.mem_Iic, Finset.mem_product,
        periodBoxFinset, Finset.mem_filter, mem_boxBoundFinset_iff] at hp₁ hp₂
      have hy₁_lt : ∀ i, y₁ i < m i := fun i ↦ by
        have hpos := hm_pos i
        have hle : y₁ i ≤ m i - 1 := hp₁.2.1.1 i
        omega
      have hy₂_lt : ∀ i, y₂ i < m i := fun i ↦ by
        have hpos := hm_pos i
        have hle : y₂ i ≤ m i - 1 := hp₂.2.1.1 i
        omega
      have hq_eq : q₁ = q₂ := by
        ext i
        have hi := congrFun heq i
        have h1 : (m i * q₁ i + y₁ i) / m i = q₁ i := by
          rw [add_comm, Nat.add_mul_div_left _ _ (hm_pos i), Nat.div_eq_of_lt (hy₁_lt i),
            zero_add]
        have h2 : (m i * q₂ i + y₂ i) / m i = q₂ i := by
          rw [add_comm, Nat.add_mul_div_left _ _ (hm_pos i), Nat.div_eq_of_lt (hy₂_lt i),
            zero_add]
        rw [← h1, ← h2, hi]
      have hy_eq : y₁ = y₂ := by
        ext i
        have hi := congrFun heq i
        have h1 : (m i * q₁ i + y₁ i) % m i = y₁ i := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hy₁_lt i)]
        have h2 : (m i * q₂ i + y₂ i) % m i = y₂ i := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hy₂_lt i)]
        rw [← h1, ← h2, hi]
      have hk_eq : k₁ = k₂ := by
        have hmul : r + M * k₁ = r + M * k₂ := by
          rw [← hp₁.2.1.2, ← hp₂.2.1.2, hy_eq]
        exact Nat.eq_of_mul_eq_mul_left hM_pos (by omega)
      subst hk_eq hy_eq hq_eq
      rfl
    · intro x hx
      rw [Finset.mem_filter] at hx
      let q : Fin n → ℕ := fun i ↦ x i / m i
      let y : Fin n → ℕ := fun i ↦ x i % m i
      have hy_lt : ∀ i, y i < m i := fun i ↦ Nat.mod_lt (x i) (hm_pos i)
      have hx_decomp : ∀ i, m i * q i + y i = x i := fun i ↦ Nat.div_add_mod (x i) (m i)
      have hsum_xy : M * (∑ i, q i) + ∑ i, a i * y i = M * b' + r := by
        calc M * (∑ i, q i) + ∑ i, a i * y i
            = ∑ i, (M * q i + a i * y i) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = ∑ i, a i * (m i * q i + y i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              calc M * q i + a i * y i = (a i * m i) * q i + a i * y i := by rw [hm_mul i]
              _ = a i * (m i * q i + y i) := by ring
          _ = ∑ i, a i * x i := Finset.sum_congr rfl fun i _ ↦ by rw [hx_decomp i]
          _ = b := hx.2
          _ = M * b' + r := hb_eq.symm
      let Sy : ℕ := ∑ i, a i * y i
      have hmod : Sy % M = r := by
        have h1 : (M * (∑ i, q i) + Sy) % M = Sy % M := Nat.mul_add_mod M (∑ i, q i) Sy
        have h2 : (M * b' + r) % M = r := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
        rw [← h1, hsum_xy, h2]
      let k : ℕ := Sy / M
      have hSy_eq : Sy = r + M * k := by
        have hd := Nat.div_add_mod Sy M
        rw [hmod] at hd
        dsimp only [k]
        omega
      have hy_bound : ∀ i, y i ≤ m i - 1 := fun i ↦ by have := hy_lt i; omega
      have hSy_le : Sy ≤ n * M - ∑ i, a i := by
        have hterm : ∀ i, a i * y i ≤ M - a i := by
          intro i
          calc a i * y i ≤ a i * (m i - 1) := Nat.mul_le_mul_left (a i) (hy_bound i)
          _ = a i * m i - a i := Nat.mul_sub_one (a i) (m i)
          _ = M - a i := by rw [hm_mul i]
        have hsum_term : Sy ≤ ∑ i, (M - a i) := Finset.sum_le_sum fun i _ ↦ hterm i
        have hai_le : ∀ i, a i ≤ M := fun i ↦ Nat.le_of_dvd hM_pos (dvd_tupleLcm a i)
        have hcomp : (∑ i, (M - a i)) + ∑ i, a i = n * M := by
          rw [← Finset.sum_add_distrib]
          calc ∑ i : Fin n, ((M - a i) + a i) = ∑ _i : Fin n, M :=
                Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hai_le i)
            _ = n * M := by simp
        omega
      have hk_le_s : k ≤ s := by
        have hMk : M * k ≤ n * M - (∑ i, a i + r) := by omega
        have hdiv : (M * k) / M ≤ (n * M - (∑ i, a i + r)) / M := Nat.div_le_div_right hMk
        rwa [Nat.mul_div_right k hM_pos] at hdiv
      have hk_sum_q : (∑ i, q i) + k = b' := by
        have hmul : M * ((∑ i, q i) + k) = M * b' := by
          calc M * ((∑ i, q i) + k) = M * (∑ i, q i) + M * k := by ring
          _ = M * (∑ i, q i) + Sy - r := by omega
          _ = M * b' := by omega
        exact Nat.eq_of_mul_eq_mul_left hM_pos hmul
      have hkb : k ≤ b' := by omega
      have hq_sum : ∑ i, q i = b' - k := by omega
      refine ⟨⟨k, y, q⟩, ?_, funext hx_decomp⟩
      simp only [T, Finset.mem_sigma, Finset.mem_Iic, Finset.mem_product,
        periodBoxFinset, Finset.mem_filter, mem_boxBoundFinset_iff, quotFinset, hkb, ↓reduceIte,
        Finset.Nat.mem_antidiagonalTuple]
      exact ⟨hk_le_s, ⟨hy_bound, hSy_eq⟩, hq_sum⟩
  rw [hden_card, ← hbij, hT_card]

private theorem exists_int_sum_eq_finset_gcd {ι : Type*}
    (s : Finset ι) (a : ι → ℕ) :
    ∃ c : ι → ℤ, ∑ i ∈ s, c i * (a i : ℤ) = ((s.gcd a : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    rcases ih with ⟨c, hc⟩
    let u := Nat.gcdA (a i) (s.gcd a)
    let v := Nat.gcdB (a i) (s.gcd a)
    have hbez : (Nat.gcd (a i) (s.gcd a) : ℤ) = (a i : ℤ) * u + ((s.gcd a : ℕ) : ℤ) * v :=
      Nat.gcd_eq_gcd_ab (a i) (s.gcd a)
    refine ⟨fun j ↦ if j = i then u else v * c j, ?_⟩
    rw [Finset.sum_insert hi, Finset.gcd_insert]
    simp only [↓reduceIte]
    have hsum : ∑ j ∈ s, (if j = i then u else v * c j) * (a j : ℤ) =
        v * ∑ j ∈ s, c j * (a j : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp only [hne, ↓reduceIte]
      ring
    rw [hsum, hc]
    change u * (a i : ℤ) + v * ((s.gcd a : ℕ) : ℤ) = (Nat.gcd (a i) (s.gcd a) : ℤ)
    rw [hbez]
    ring

/-- **Corrected total period-coefficient identity (product form)**: for `1 ≤ n`, positive coprime
`a`, and `r < tupleLcm a`,
`(∏ i, a i) * ∑ k ∈ Finset.Iic (periodCutoff a r), periodCoeff a r k = tupleLcm a ^ (n - 1)`. -/
theorem sum_periodCoeff_mul_prod_eq {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (hcop : tupleGcd a = 1) {r : ℕ} (hr : r < tupleLcm a) :
    (∏ i, a i) * ∑ k ∈ Finset.Iic (periodCutoff a r), periodCoeff a r k =
      tupleLcm a ^ (n - 1) := by
  classical
  let M : ℕ := tupleLcm a
  let m : Fin n → ℕ := fun i ↦ M / a i
  have hM_pos : 0 < M := tupleLcm_pos ha
  have hm_mul : ∀ i, a i * m i = M := fun i ↦ Nat.mul_div_cancel' (dvd_tupleLcm a i)
  have hm_mul' : ∀ i, m i * a i = M := fun i ↦ by rw [mul_comm, hm_mul i]
  have hm_pos : ∀ i, 0 < m i := fun i ↦ Nat.pos_of_mul_pos_left (by rw [hm_mul i]; exact hM_pos)
  have instNeZeroM : NeZero M := ⟨hM_pos.ne'⟩
  have instNeZerom : ∀ i, NeZero (m i) := fun i ↦ ⟨(hm_pos i).ne'⟩
  let G := (i : Fin n) → ZMod (m i)
  let Φ : G →+ ZMod M :=
    { toFun := fun g ↦ ∑ i, ZMod.mulCastHom (a i) (hm_mul' i) (g i)
      map_zero' := by
        change ∑ i, ZMod.mulCastHom (a i) (hm_mul' i) (0 : ZMod (m i)) = 0
        simp only [map_zero, Finset.sum_const_zero]
      map_add' := fun g h ↦ by
        change ∑ i, ZMod.mulCastHom (a i) (hm_mul' i) (g i + h i) = _
        simp only [map_add, Finset.sum_add_distrib] }
  obtain ⟨c, hc⟩ := exists_int_sum_eq_finset_gcd Finset.univ a
  rw [← tupleGcd_def, hcop, Nat.cast_one] at hc
  let g₁ : G := fun i ↦ (c i : ZMod (m i))
  have hΦg₁ : Φ g₁ = 1 := by
    change ∑ i, ZMod.mulCastHom (a i) (hm_mul' i) (c i : ZMod (m i)) = 1
    simp_rw [ZMod.mulCastHom_intCast]
    have hcast : ((∑ i, c i * (a i : ℤ) : ℤ) : ZMod M) = 1 := by
      rw [hc]
      norm_num
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hcast
  have hfiber_eq : ∀ z : ZMod M,
      (Finset.univ.filter fun g : G ↦ Φ g = z).card =
        (Finset.univ.filter fun g : G ↦ Φ g = 0).card := by
    intro z
    refine Finset.card_bij (fun g _ ↦ g - z.val • g₁) ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_sub, map_nsmul, hΦg₁, hg.2, nsmul_one, ZMod.natCast_zmod_val, sub_self]
    · intro g₁' _ g₂' _ h
      exact sub_left_injective h
    · intro g hg
      rw [Finset.mem_filter] at hg
      refine ⟨g + z.val • g₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [map_add, map_nsmul, hΦg₁, hg.2, zero_add, nsmul_one, ZMod.natCast_zmod_val]
      · simp
  have hcard_G_eq :
      Fintype.card G = M * (Finset.univ.filter fun g : G ↦ Φ g = (r : ZMod M)).card := by
    have hsum_fibers := Finset.card_eq_sum_card_fiberwise (f := Φ)
      (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset (ZMod M)))
      (fun g _ ↦ Finset.mem_univ (Φ g))
    rw [Finset.card_univ] at hsum_fibers
    have hconst : ∑ z ∈ (Finset.univ : Finset (ZMod M)),
        (Finset.univ.filter fun g : G ↦ Φ g = z).card =
        ∑ _z ∈ (Finset.univ : Finset (ZMod M)),
          (Finset.univ.filter fun g : G ↦ Φ g = (r : ZMod M)).card := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [hfiber_eq z, hfiber_eq (r : ZMod M)]
    rw [hsum_fibers, hconst, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  have hcard_G_prod : Fintype.card G = ∏ i, m i := by
    simp [G, Fintype.card_pi, ZMod.card]
  let B : Finset (Fin n → ℕ) := (Finset.Iic (periodCutoff a r)).biUnion (periodBoxFinset a r)
  have hB_card : B.card = ∑ k ∈ Finset.Iic (periodCutoff a r), periodCoeff a r k := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun k _ ↦ (periodCoeff_eq_card_filter a r k).symm
    · intro k₁ _ k₂ _ hne s hs₁ hs₂ y hy
      have hy₁ := Finset.mem_filter.mp (hs₁ hy)
      have hy₂ := Finset.mem_filter.mp (hs₂ hy)
      have hmul : r + M * k₁ = r + M * k₂ := hy₁.2.symm.trans hy₂.2
      exact absurd (Nat.eq_of_mul_eq_mul_left hM_pos (by omega)) hne
  have hfib_eq_B : (Finset.univ.filter fun g : G ↦ Φ g = (r : ZMod M)).card = B.card := by
    refine Finset.card_bij (fun g _ i ↦ (g i).val) ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter] at hg
      let y : Fin n → ℕ := fun i ↦ (g i).val
      have hy_lt : ∀ i, y i < m i := fun i ↦ ZMod.val_lt (g i)
      have hy_bound : ∀ i, y i ≤ m i - 1 := fun i ↦ by have := hy_lt i; omega
      have hΦ_eq : Φ g = ((∑ i, a i * y i : ℕ) : ZMod M) := by
        change ∑ i, ZMod.mulCastHom (a i) (hm_mul' i) (g i) = _
        have hterm : ∀ i, ZMod.mulCastHom (a i) (hm_mul' i) (g i) =
            ((a i * y i : ℕ) : ZMod M) := by
          intro i
          rw [← ZMod.natCast_zmod_val (g i), ← Int.cast_natCast (g i).val,
            ZMod.mulCastHom_intCast]
          push_cast [y]
          ring
        simp_rw [hterm, Nat.cast_sum]
      have hcast_eq : ((∑ i, a i * y i : ℕ) : ZMod M) = (r : ZMod M) :=
        (hg.2.symm.trans hΦ_eq).symm
      have hmod : (∑ i, a i * y i) % M = r := by
        have hmodEq := (ZMod.natCast_eq_natCast_iff (∑ i, a i * y i) r M).mp hcast_eq
        simpa [Nat.ModEq, Nat.mod_eq_of_lt (show r < M from hr)] using hmodEq
      let Sy : ℕ := ∑ i, a i * y i
      let k : ℕ := Sy / M
      have hSy_eq : Sy = r + M * k := by
        have hd := Nat.div_add_mod Sy M
        rw [hmod] at hd
        dsimp only [k]
        omega
      have hSy_le : Sy ≤ n * M - ∑ i, a i := by
        have hterm : ∀ i, a i * y i ≤ M - a i := fun i ↦ by
          calc a i * y i ≤ a i * (m i - 1) := Nat.mul_le_mul_left (a i) (hy_bound i)
          _ = a i * m i - a i := Nat.mul_sub_one (a i) (m i)
          _ = M - a i := by rw [hm_mul i]
        have hsum_term : Sy ≤ ∑ i, (M - a i) := Finset.sum_le_sum fun i _ ↦ hterm i
        have hai_le : ∀ i, a i ≤ M := fun i ↦ Nat.le_of_dvd hM_pos (dvd_tupleLcm a i)
        have hcomp : (∑ i, (M - a i)) + ∑ i, a i = n * M := by
          rw [← Finset.sum_add_distrib]
          calc ∑ i : Fin n, ((M - a i) + a i) = ∑ _i : Fin n, M :=
                Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hai_le i)
            _ = n * M := by simp
        omega
      have hk_le_s : k ≤ periodCutoff a r := by
        have hMk : M * k ≤ n * M - (∑ i, a i + r) := by omega
        have hdiv : (M * k) / M ≤ (n * M - (∑ i, a i + r)) / M := Nat.div_le_div_right hMk
        rwa [Nat.mul_div_right k hM_pos] at hdiv
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Iic.mpr hk_le_s, ?_⟩
      simp only [periodBoxFinset, Finset.mem_filter, mem_boxBoundFinset_iff]
      exact ⟨hy_bound, hSy_eq⟩
    · intro g₁' _ g₂' _ h
      ext i
      have hi := congrFun h i
      exact ZMod.val_injective (m i) hi
    · intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨k, _, hyk⟩
      simp only [periodBoxFinset, Finset.mem_filter, mem_boxBoundFinset_iff] at hyk
      let g : G := fun i ↦ (y i : ZMod (m i))
      have hy_lt : ∀ i, y i < m i := fun i ↦ by
        have hpos := hm_pos i
        have hle : y i ≤ m i - 1 := hyk.1 i
        omega
      have hg_val : (fun i ↦ (g i).val) = y := funext fun i ↦ ZMod.val_natCast_of_lt (hy_lt i)
      refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hg_val⟩
      change ∑ i, ZMod.mulCastHom (a i) (hm_mul' i) (y i : ZMod (m i)) = (r : ZMod M)
      have hterm : ∀ i, ZMod.mulCastHom (a i) (hm_mul' i) (y i : ZMod (m i)) =
          ((a i * y i : ℕ) : ZMod M) := by
        intro i
        rw [← Int.cast_natCast (y i), ZMod.mulCastHom_intCast]
        push_cast
        ring
      simp_rw [hterm, ← Nat.cast_sum, hyk.2]
      push_cast
      simp
  have hprod_mul : (∏ i, a i) * (M * B.card) = M ^ n := by
    rw [← hfib_eq_B, ← hcard_G_eq, hcard_G_prod, ← Finset.prod_mul_distrib]
    calc ∏ i : Fin n, a i * m i = ∏ _i : Fin n, M :=
          Finset.prod_congr rfl fun i _ ↦ hm_mul i
      _ = M ^ n := by simp
  have hpow : M ^ n = M * M ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_add, pow_one, mul_comm]
  have hmul_eq : M * ((∏ i, a i) * B.card) = M * M ^ (n - 1) := by
    calc M * ((∏ i, a i) * B.card) = (∏ i, a i) * (M * B.card) := by ring
    _ = M ^ n := hprod_mul
    _ = M * M ^ (n - 1) := hpow
  rw [← hB_card]
  exact Nat.eq_of_mul_eq_mul_left hM_pos hmul_eq

/-- **Corrected total period-coefficient identity**: for `1 ≤ n`, positive coprime `a`, and
`r < tupleLcm a`,
`∑ k ∈ Finset.Iic (periodCutoff a r), periodCoeff a r k = tupleLcm a ^ (n - 1) / ∏ i, a i`. -/
theorem sum_periodCoeff_eq {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (hcop : tupleGcd a = 1) {r : ℕ} (hr : r < tupleLcm a) :
    ∑ k ∈ Finset.Iic (periodCutoff a r), periodCoeff a r k =
      tupleLcm a ^ (n - 1) / ∏ i, a i := by
  have hprod_pos : 0 < ∏ i, a i :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (ha i).ne')
  rw [← sum_periodCoeff_mul_prod_eq hn ha hcop hr, Nat.mul_div_right _ hprod_pos]

/-- For `1 ≤ n`, positive coprime `a`, and `r < tupleLcm a`, at least one period box coefficient
`periodCoeff a r k` with `k ≤ periodCutoff a r` is nonzero. -/
theorem exists_periodCoeff_ne_zero {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (hcop : tupleGcd a = 1) {r : ℕ} (hr : r < tupleLcm a) :
    ∃ k ≤ periodCutoff a r, periodCoeff a r k ≠ 0 := by
  have hM_pos : 0 < tupleLcm a := tupleLcm_pos ha
  have hpow_ne : tupleLcm a ^ (n - 1) ≠ 0 := pow_ne_zero _ hM_pos.ne'
  have hsum_ne : ∑ k ∈ Finset.Iic (periodCutoff a r), periodCoeff a r k ≠ 0 := by
    intro hzero
    have hmul := sum_periodCoeff_mul_prod_eq hn ha hcop hr
    rw [hzero, mul_zero] at hmul
    exact hpow_ne hmul.symm
  obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  exact ⟨k, Finset.mem_Iic.mp hk, hne⟩

/-- Solvability criterion via period coefficients: for `1 ≤ n`, positive `a`, and `b : ℕ`,
`IsSolvable a (b : ℤ)` holds if and only if some `k ≤ min (b / tupleLcm a) (periodCutoff a r)` has
`periodCoeff a r k ≠ 0`, where `r = b % tupleLcm a`. -/
theorem isSolvable_iff_exists_periodCoeff_ne_zero {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) (b : ℕ) :
    IsSolvable a (b : ℤ) ↔
      ∃ k ≤ min (b / tupleLcm a) (periodCutoff a (b % tupleLcm a)),
        periodCoeff a (b % tupleLcm a) k ≠ 0 := by
  rw [← denumerant_ne_zero_iff_isSolvable ha, denumerant_eq_sum_periodCoeff hn ha b,
    ne_eq, Finset.sum_eq_zero_iff]
  push Not
  constructor
  · rintro ⟨k, hk, hne⟩
    have hk_le_s : k ≤ periodCutoff a (b % tupleLcm a) := Finset.mem_Iic.mp hk
    have hk_le_n : k ≤ n - 1 := hk_le_s.trans (periodCutoff_le_pred hn ha (b % tupleLcm a))
    have hcoeff_ne : periodCoeff a (b % tupleLcm a) k ≠ 0 := left_ne_zero_of_mul hne
    have hchoose_ne : Nat.choose (b / tupleLcm a + n - 1 - k) (n - 1) ≠ 0 :=
      right_ne_zero_of_mul hne
    have hkb : k ≤ b / tupleLcm a := by
      set q := b / tupleLcm a
      by_contra hgt
      have hlt_k : q < k := Nat.lt_of_not_ge hgt
      have hk_pos : 0 < k := Nat.zero_lt_of_lt hlt_k
      have hlt : q + n - 1 - k < n - 1 := by omega
      exact hchoose_ne (Nat.choose_eq_zero_of_lt hlt)
    exact ⟨k, le_min hkb hk_le_s, hcoeff_ne⟩
  · rintro ⟨k, hk, hne⟩
    have hkb : k ≤ b / tupleLcm a := (le_min_iff.mp hk).1
    have hks : k ≤ periodCutoff a (b % tupleLcm a) := (le_min_iff.mp hk).2
    have hkn : k ≤ n - 1 := hks.trans (periodCutoff_le_pred hn ha (b % tupleLcm a))
    have hchoose_pos : 0 < Nat.choose (b / tupleLcm a + n - 1 - k) (n - 1) :=
      Nat.choose_pos (by omega)
    exact ⟨k, Finset.mem_Iic.mpr hks, mul_ne_zero hne hchoose_pos.ne'⟩

/-- If the zeroth period coefficient `periodCoeff a (b % tupleLcm a) 0` is nonzero, then
`IsSolvable a (b : ℤ)`. -/
theorem isSolvable_of_periodCoeff_zero_ne_zero {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) {b : ℕ}
    (h0 : periodCoeff a (b % tupleLcm a) 0 ≠ 0) :
    IsSolvable a (b : ℤ) :=
  (isSolvable_iff_exists_periodCoeff_ne_zero hn ha b).mpr ⟨0, Nat.zero_le _, h0⟩

/-- If the remainder `b % tupleLcm a` has nonzero denumerant, then `IsSolvable a (b : ℤ)`. -/
theorem isSolvable_of_denumerant_mod_ne_zero {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) {b : ℕ}
    (hden : denumerant a ((b % tupleLcm a : ℕ) : ℤ) ≠ 0) :
    IsSolvable a (b : ℤ) := by
  have hsolv_r : IsSolvable a ((b % tupleLcm a : ℕ) : ℤ) :=
    (denumerant_ne_zero_iff_isSolvable ha).mp hden
  have hsolv_M : IsSolvable a (tupleLcm a : ℤ) := by
    rw [isSolvable_natCast_iff_exists_nat]
    classical
    let i₀ : Fin n := ⟨0, hn⟩
    refine ⟨fun i ↦ if i = i₀ then tupleLcm a / a i₀ else 0, ?_⟩
    simp [i₀, Nat.mul_div_cancel' (dvd_tupleLcm a i₀)]
  have hb_eq : (b : ℤ) = ((b % tupleLcm a : ℕ) : ℤ) + (b / tupleLcm a) • (tupleLcm a : ℤ) := by
    have hd : (tupleLcm a : ℤ) * (b / tupleLcm a : ℕ) + (b % tupleLcm a : ℕ) = (b : ℤ) := by
      exact_mod_cast Nat.div_add_mod b (tupleLcm a)
    rw [nsmul_eq_mul]
    linarith
  rw [hb_eq]
  exact hsolv_r.add (hsolv_M.nsmul (b / tupleLcm a))

/-! ### 3. LCM-based sufficient conditions for solvability -/

/-- Natural-division cutoff criterion: if `1 ≤ n`, all coefficients `a i` are positive,
`tupleGcd a = 1`, and `periodCutoff a (b % tupleLcm a) ≤ b / tupleLcm a`, then
`IsSolvable a (b : ℤ)`. -/
theorem isSolvable_of_div_ge_periodCutoff {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) (hcop : tupleGcd a = 1) {b : ℕ}
    (hle : periodCutoff a (b % tupleLcm a) ≤ b / tupleLcm a) :
    IsSolvable a (b : ℤ) := by
  have hM_pos : 0 < tupleLcm a := tupleLcm_pos ha
  obtain ⟨k, hk_le, hne⟩ := exists_periodCoeff_ne_zero hn ha hcop (Nat.mod_lt b hM_pos)
  exact (isSolvable_iff_exists_periodCoeff_ne_zero hn ha b).mpr
    ⟨k, le_min (hk_le.trans hle) hk_le, hne⟩

/-- Floor-division cutoff criterion: if `1 ≤ n`, all coefficients `a i` are positive,
`tupleGcd a = 1`, and
`⌊(b : ℝ) / tupleLcm a⌋ ≥ ⌊(n : ℝ) - ((∑ i, a i + b % tupleLcm a : ℕ) : ℝ) / tupleLcm a⌋`,
then `IsSolvable a (b : ℤ)`. -/
theorem isSolvable_of_floor_div_ge {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (hcop : tupleGcd a = 1) {b : ℕ}
    (hfloor : ⌊(n : ℝ) - ((∑ i, a i + b % tupleLcm a : ℕ) : ℝ) / tupleLcm a⌋ ≤
      ⌊(b : ℝ) / tupleLcm a⌋) :
    IsSolvable a (b : ℤ) := by
  have hM_pos : 0 < tupleLcm a := tupleLcm_pos ha
  have hM_real : (0 : ℝ) < tupleLcm a := by exact_mod_cast hM_pos
  have hcut := periodCutoff_eq_floor_real hn ha hcop (Nat.mod_lt b hM_pos)
  have hdiv_floor : ((b / tupleLcm a : ℕ) : ℤ) = ⌊(b : ℝ) / tupleLcm a⌋ := by
    symm
    rw [Int.floor_eq_iff]
    have hlo : (b / tupleLcm a) * tupleLcm a ≤ b := Nat.div_mul_le_self b (tupleLcm a)
    have hhi : b < (b / tupleLcm a + 1) * tupleLcm a := by
      have hmod := Nat.mod_lt b hM_pos
      have hdiv := Nat.div_add_mod b (tupleLcm a)
      nlinarith
    have hlo_r : ((b / tupleLcm a : ℕ) : ℝ) * tupleLcm a ≤ (b : ℝ) := by exact_mod_cast hlo
    have hhi_r : (b : ℝ) < (((b / tupleLcm a : ℕ) : ℝ) + 1) * tupleLcm a := by exact_mod_cast hhi
    exact ⟨(le_div_iff₀ hM_real).mpr hlo_r, (div_lt_iff₀ hM_real).mpr hhi_r⟩
  rw [← hcut, ← hdiv_floor] at hfloor
  exact isSolvable_of_div_ge_periodCutoff hn ha hcop (by exact_mod_cast hfloor)

/-- Sufficient solvability threshold `b ≥ n * tupleLcm a - ∑ i, a i` for `1 ≤ n` and positive
coprime `a`. -/
theorem isSolvable_of_ge_mul_sub_sum {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) (hcop : tupleGcd a = 1) {b : ℤ}
    (hb : (n : ℤ) * tupleLcm a - ∑ i, (a i : ℤ) ≤ b) :
    IsSolvable a b := by
  have hM_pos : 0 < tupleLcm a := tupleLcm_pos ha
  have hsum_le : ∑ i, a i ≤ n * tupleLcm a := by
    have hle := sum_le_pred_mul_tupleLcm hn ha hcop
    have hn_eq : (n - 1) * tupleLcm a + tupleLcm a = n * tupleLcm a := by
      calc (n - 1) * tupleLcm a + tupleLcm a = (n - 1 + 1) * tupleLcm a := by ring
      _ = n * tupleLcm a := by rw [Nat.sub_add_cancel hn]
    omega
  have hb_nonneg : 0 ≤ b := by
    have hle_int : ∑ i, (a i : ℤ) ≤ (n : ℤ) * tupleLcm a := by exact_mod_cast hsum_le
    linarith
  lift b to ℕ using hb_nonneg
  have hnat : n * tupleLcm a - ∑ i, a i ≤ b := by
    have hle_int : ((n * tupleLcm a - ∑ i, a i : ℕ) : ℤ) =
        (n : ℤ) * tupleLcm a - ∑ i, (a i : ℤ) := by
      rw [Nat.cast_sub hsum_le, Nat.cast_mul, Nat.cast_sum]
    omega
  have hdiv_le : periodCutoff a (b % tupleLcm a) ≤ b / tupleLcm a := by
    have hd := Nat.div_add_mod b (tupleLcm a)
    have hle_num : n * tupleLcm a - (∑ i, a i + b % tupleLcm a) ≤
        tupleLcm a * (b / tupleLcm a) := by omega
    rw [periodCutoff_def]
    calc (n * tupleLcm a - (∑ i, a i + b % tupleLcm a)) / tupleLcm a
        ≤ (tupleLcm a * (b / tupleLcm a)) / tupleLcm a := Nat.div_le_div_right hle_num
      _ = b / tupleLcm a := Nat.mul_div_right (b / tupleLcm a) hM_pos
  exact isSolvable_of_div_ge_periodCutoff hn ha hcop hdiv_le

/-- Sufficient solvability threshold `b ≥ (n - 1) * tupleLcm a` for `1 ≤ n` and positive
coprime `a`. -/
theorem isSolvable_of_ge_pred_mul_tupleLcm {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) (hcop : tupleGcd a = 1) {b : ℤ}
    (hb : ((n - 1 : ℕ) : ℤ) * tupleLcm a ≤ b) :
    IsSolvable a b := by
  have hM_pos : 0 < tupleLcm a := tupleLcm_pos ha
  have hb_nonneg : 0 ≤ b := le_trans (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hb
  lift b to ℕ using hb_nonneg
  have hnat : (n - 1) * tupleLcm a ≤ b := by exact_mod_cast hb
  have hdiv : n - 1 ≤ b / tupleLcm a := by
    calc n - 1 = ((n - 1) * tupleLcm a) / tupleLcm a := (Nat.mul_div_left (n - 1) hM_pos).symm
    _ ≤ b / tupleLcm a := Nat.div_le_div_right hnat
  have hcut := periodCutoff_le_pred hn ha (b % tupleLcm a)
  exact isSolvable_of_div_ge_periodCutoff hn ha hcop (hcut.trans hdiv)

/-- Exact equivalence between the period-cutoff condition
`periodCutoff a (b % tupleLcm a) ≤ b / tupleLcm a` and the strict threshold
`((n - 1 : ℕ) : ℤ) * tupleLcm a - ∑ i, (a i : ℤ) < b`. -/
theorem periodCutoff_le_div_iff_gt {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (hcop : tupleGcd a = 1) (b : ℕ) :
    periodCutoff a (b % tupleLcm a) ≤ b / tupleLcm a ↔
      ((n - 1 : ℕ) : ℤ) * tupleLcm a - ∑ i, (a i : ℤ) < b := by
  have hM_pos : 0 < tupleLcm a := tupleLcm_pos ha
  have hr_lt : b % tupleLcm a < tupleLcm a := Nat.mod_lt b hM_pos
  have hsum_le : ∑ i, a i + b % tupleLcm a ≤ n * tupleLcm a :=
    sum_add_le_mul_tupleLcm hn ha hcop hr_lt
  have hb_eq : tupleLcm a * (b / tupleLcm a) + b % tupleLcm a = b :=
    Nat.div_add_mod b (tupleLcm a)
  have hn_eq : (n - 1) * tupleLcm a + tupleLcm a = n * tupleLcm a := by
    calc (n - 1) * tupleLcm a + tupleLcm a = (n - 1 + 1) * tupleLcm a := by ring
    _ = n * tupleLcm a := by rw [Nat.sub_add_cancel hn]
  rw [periodCutoff_def, Nat.div_le_iff_le_mul_add_pred hM_pos]
  constructor
  · intro hle
    have hnat : (n - 1) * tupleLcm a < ∑ i, a i + b := by omega
    have hcast : (((n - 1) * tupleLcm a : ℕ) : ℤ) < ((∑ i, a i + b : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast at hcast
    linarith
  · intro hgt
    have hnat : (n - 1) * tupleLcm a < ∑ i, a i + b := by
      have hcast : ((n - 1 : ℕ) : ℤ) * tupleLcm a < ∑ i, (a i : ℤ) + b := by linarith
      exact_mod_cast hcast
    omega

/-- Unconditional strict LCM threshold: for `1 ≤ n`, positive coprime `a`, and any `b : ℤ`,
if `((n - 1 : ℕ) : ℤ) * tupleLcm a - ∑ i, (a i : ℤ) < b`, then `IsSolvable a b`. -/
theorem isSolvable_of_gt_pred_mul_sub_sum {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) (hcop : tupleGcd a = 1) {b : ℤ}
    (hb : ((n - 1 : ℕ) : ℤ) * tupleLcm a - ∑ i, (a i : ℤ) < b) :
    IsSolvable a b := by
  have hsum_le := sum_le_pred_mul_tupleLcm hn ha hcop
  have hb_nonneg : 0 ≤ b := by
    have hcast : ∑ i, (a i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) * tupleLcm a + 1 := by exact_mod_cast hsum_le
    linarith
  lift b to ℕ using hb_nonneg
  exact isSolvable_of_div_ge_periodCutoff hn ha hcop
    ((periodCutoff_le_div_iff_gt hn ha hcop b).mpr hb)

/-- Equivalence of the side conditions `∑ a_i ≥ (n - 2) * M + 2` and `(n - 1) * M - ∑ a_i ≤ M - 2`
for `2 ≤ n`. -/
theorem sum_ge_add_two_iff_sub_le {n : ℕ} (hn : 2 ≤ n) (M S : ℤ) :
    ((n - 2 : ℕ) : ℤ) * M + 2 ≤ S ↔ ((n - 1 : ℕ) : ℤ) * M - S ≤ M - 2 := by
  have hn1 : ((n - 1 : ℕ) : ℤ) = ((n - 2 : ℕ) : ℤ) + 1 := by omega
  rw [hn1]
  constructor <;> intro h <;> linarith

/-! ### 4. Two-variable cutoff characterization and explicit three- and four-variable examples -/

/-- Two-variable characterization of `periodCutoff`: for positive coprime `a₁, a₂` and any `r : ℕ`,
`periodCutoff ![a₁, a₂] r = 1` when `(r : ℤ) ≤ a₁ * a₂ - (a₁ + a₂)` and `0` otherwise. -/
theorem periodCutoff_pair {a₁ a₂ r : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hcop : Nat.Coprime a₁ a₂) :
    periodCutoff ![a₁, a₂] r =
      if (r : ℤ) ≤ (a₁ : ℤ) * a₂ - (a₁ + a₂) then 1 else 0 := by
  have hlcm : tupleLcm ![a₁, a₂] = a₁ * a₂ := by
    rw [tupleLcm_pair]
    exact hcop.lcm_eq_mul
  have hsum : ∑ i, (![a₁, a₂] : Fin 2 → ℕ) i = a₁ + a₂ := by simp [Fin.sum_univ_two]
  have hM_pos : 0 < a₁ * a₂ := Nat.mul_pos ha₁ ha₂
  rw [periodCutoff_def, hlcm, hsum]
  split_ifs with hle
  · change (2 * (a₁ * a₂) - (a₁ + a₂ + r)) / (a₁ * a₂) = 1
    have hsum_le : a₁ + a₂ + r ≤ a₁ * a₂ := by
      have hcast : ((a₁ + a₂ + r : ℕ) : ℤ) ≤ (a₁ : ℤ) * a₂ := by
        push_cast
        linarith
      exact_mod_cast hcast
    have hnum_ge : a₁ * a₂ ≤ 2 * (a₁ * a₂) - (a₁ + a₂ + r) := by omega
    have hnum_lt : 2 * (a₁ * a₂) - (a₁ + a₂ + r) < (a₁ * a₂) * 2 := by omega
    apply Nat.le_antisymm
    · have hdiv := Nat.div_lt_of_lt_mul hnum_lt
      omega
    · calc 1 = (a₁ * a₂) / (a₁ * a₂) := (Nat.div_self hM_pos).symm
      _ ≤ (2 * (a₁ * a₂) - (a₁ + a₂ + r)) / (a₁ * a₂) := Nat.div_le_div_right hnum_ge
  · change (2 * (a₁ * a₂) - (a₁ + a₂ + r)) / (a₁ * a₂) = 0
    have hlt : a₁ * a₂ < a₁ + a₂ + r := by
      push Not at hle
      have hcast : (a₁ : ℤ) * a₂ < ((a₁ + a₂ + r : ℕ) : ℤ) := by
        push_cast
        linarith
      exact_mod_cast hcast
    have hnum_lt : 2 * (a₁ * a₂) - (a₁ + a₂ + r) < a₁ * a₂ := by omega
    exact Nat.div_eq_of_lt hnum_lt

/-- Derivation of two-variable solvability above `a₁ * a₂ - (a₁ + a₂)` directly from
`periodCutoff_pair` and `isSolvable_of_div_ge_periodCutoff`. -/
theorem isSolvable_pair_of_gt_via_cutoff {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hcop : Nat.Coprime a₁ a₂) {b : ℤ} (hb : (a₁ : ℤ) * a₂ - (a₁ + a₂) < b) :
    IsSolvable ![a₁, a₂] b := by
  have ha_pos : ∀ i : Fin 2, 0 < (![a₁, a₂] : Fin 2 → ℕ) i := fun i ↦ by
    fin_cases i <;> assumption
  have hgcd : tupleGcd ![a₁, a₂] = 1 := by
    rw [tupleGcd_pair]
    exact hcop.gcd_eq_one
  have hlcm : tupleLcm ![a₁, a₂] = a₁ * a₂ := by
    rw [tupleLcm_pair]
    exact hcop.lcm_eq_mul
  have hb_nonneg : 0 ≤ b := by
    have hprod_ge : (a₁ : ℤ) * a₂ - (a₁ + a₂) ≥ -1 := by
      have h1 : (1 : ℤ) ≤ a₁ := by exact_mod_cast ha₁
      have h2 : (1 : ℤ) ≤ a₂ := by exact_mod_cast ha₂
      nlinarith
    linarith
  lift b to ℕ using hb_nonneg
  have hcut : periodCutoff ![a₁, a₂] (b % tupleLcm ![a₁, a₂]) ≤ b / tupleLcm ![a₁, a₂] := by
    rw [hlcm, periodCutoff_pair ha₁ ha₂ hcop]
    split_ifs with hle
    · have hb_ge : a₁ * a₂ ≤ b := by
        by_contra hlt
        have hb_lt : b < a₁ * a₂ := Nat.lt_of_not_ge hlt
        have hmod : b % (a₁ * a₂) = b := Nat.mod_eq_of_lt hb_lt
        rw [hmod] at hle
        linarith
      exact Nat.div_pos hb_ge (Nat.mul_pos ha₁ ha₂)
    · exact Nat.zero_le _
  exact isSolvable_of_div_ge_periodCutoff (by decide) ha_pos hgcd hcut

private theorem tupleGcd_six_seventy_105 : tupleGcd ![6, 70, 105] = 1 := by
  apply Nat.dvd_one.mp
  have hd0 : tupleGcd ![6, 70, 105] ∣ 6 := tupleGcd_dvd ![6, 70, 105] 0
  have hd1 : tupleGcd ![6, 70, 105] ∣ 70 := tupleGcd_dvd ![6, 70, 105] 1
  have hd2 : tupleGcd ![6, 70, 105] ∣ 105 := tupleGcd_dvd ![6, 70, 105] 2
  have hdvd : tupleGcd ![6, 70, 105] ∣ Nat.gcd 6 (Nat.gcd 70 105) :=
    Nat.dvd_gcd hd0 (Nat.dvd_gcd hd1 hd2)
  simpa using hdvd

private theorem tupleLcm_six_seventy_105 : tupleLcm ![6, 70, 105] = 210 := by
  apply Nat.dvd_antisymm
  · rw [tupleLcm_dvd_iff]
    intro i
    fin_cases i <;> decide
  · have hm0 : 6 ∣ tupleLcm ![6, 70, 105] := dvd_tupleLcm ![6, 70, 105] 0
    have hm1 : 70 ∣ tupleLcm ![6, 70, 105] := dvd_tupleLcm ![6, 70, 105] 1
    have hm2 : 105 ∣ tupleLcm ![6, 70, 105] := dvd_tupleLcm ![6, 70, 105] 2
    have hdvd : Nat.lcm 6 (Nat.lcm 70 105) ∣ tupleLcm ![6, 70, 105] :=
      Nat.lcm_dvd hm0 (Nat.lcm_dvd hm1 hm2)
    rwa [show Nat.lcm 6 (Nat.lcm 70 105) = 210 by decide] at hdvd

/-- Cutoff formula for `![6, 70, 105]`: for `r < 210`, `periodCutoff ![6, 70, 105] r` equals `2`
when `r ≤ 29` and `1` when `29 < r`. -/
theorem periodCutoff_six_seventy_105 {r : ℕ} (hr : r < 210) :
    periodCutoff ![6, 70, 105] r = if r ≤ 29 then 2 else 1 := by
  have hsum : ∑ i, (![6, 70, 105] : Fin 3 → ℕ) i = 181 := by
    simp [Fin.sum_univ_three]
  rw [periodCutoff_def, tupleLcm_six_seventy_105, hsum]
  split_ifs with hle
  · apply Nat.le_antisymm
    · have hdiv : (3 * 210 - (181 + r)) / 210 < 3 := Nat.div_lt_of_lt_mul (by omega)
      omega
    · have hge : 2 * 210 ≤ 3 * 210 - (181 + r) := by omega
      calc 2 = (2 * 210) / 210 := by decide
      _ ≤ (3 * 210 - (181 + r)) / 210 := Nat.div_le_div_right hge
  · apply Nat.le_antisymm
    · have hdiv : (3 * 210 - (181 + r)) / 210 < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    · have hge : 1 * 210 ≤ 3 * 210 - (181 + r) := by omega
      calc 1 = (1 * 210) / 210 := by decide
      _ ≤ (3 * 210 - (181 + r)) / 210 := Nat.div_le_div_right hge

/-- The equation `6 * x₁ + 70 * x₂ + 105 * x₃ = b` is solvable in non-negative integers for every
`b > 239`. -/
theorem isSolvable_six_seventy_105_of_gt {b : ℤ} (hb : 239 < b) :
    IsSolvable ![6, 70, 105] b := by
  have ha_pos : ∀ i : Fin 3, 0 < (![6, 70, 105] : Fin 3 → ℕ) i := fun i ↦ by
    fin_cases i <;> decide
  have hb_nonneg : 0 ≤ b := by omega
  lift b to ℕ using hb_nonneg
  have hcut : periodCutoff ![6, 70, 105] (b % tupleLcm ![6, 70, 105]) ≤
      b / tupleLcm ![6, 70, 105] := by
    rw [tupleLcm_six_seventy_105, periodCutoff_six_seventy_105 (Nat.mod_lt b (by decide))]
    have hb_eq := Nat.div_add_mod b 210
    split_ifs with hle
    · have hb_ge : 2 * 210 ≤ b := by
        by_contra hlt
        have hdiv_le : b / 210 ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdiv_le with h0 | h1 <;> omega
      calc 2 = (2 * 210) / 210 := by decide
      _ ≤ b / 210 := Nat.div_le_div_right hb_ge
    · have hb_ge : 1 * 210 ≤ b := by omega
      calc 1 = (1 * 210) / 210 := by decide
      _ ≤ b / 210 := Nat.div_le_div_right hb_ge
  exact isSolvable_of_div_ge_periodCutoff (by decide) ha_pos tupleGcd_six_seventy_105 hcut

/-- Explicit three-variable Frobenius number `frobeniusNumber ![6, 70, 105] = 239`. -/
theorem frobeniusNumber_six_seventy_105 : frobeniusNumber ![6, 70, 105] = 239 := by
  rw [frobeniusNumber_eq_iff tupleGcd_six_seventy_105]
  refine ⟨?_, fun _ hb ↦ isSolvable_six_seventy_105_of_gt hb⟩
  rw [isSolvable_iff]
  rintro ⟨x, hx⟩
  rw [Fin.sum_univ_three] at hx
  have hx_nat : 6 * x 0 + 70 * x 1 + 105 * x 2 = 239 := by
    change (6 : ℤ) * (x 0 : ℤ) + 70 * (x 1 : ℤ) + 105 * (x 2 : ℤ) = 239 at hx
    exact_mod_cast hx
  have hx2_lt : x 2 < 3 := by omega
  have hx2_odd : x 2 % 2 = 1 := by omega
  have hx2_eq : x 2 = 1 := by omega
  have hpair : IsSolvable ![3, 35] 67 := by
    rw [show (67 : ℤ) = ((67 : ℕ) : ℤ) from rfl, isSolvable_natCast_iff_exists_nat]
    refine ⟨![x 0, x 1], ?_⟩
    rw [Fin.sum_univ_two]
    change 3 * x 0 + 35 * x 1 = 67
    omega
  have hfrob : frobeniusNumber ![3, 35] = 67 := by
    rw [frobeniusNumber_pair (by decide) (by decide) (by decide)]
    norm_num
  have hgcd : tupleGcd ![3, 35] = 1 := by
    rw [tupleGcd_pair]
    decide
  rw [← hfrob] at hpair
  exact not_isSolvable_frobeniusNumber hgcd hpair

/-- Explicit four-variable Frobenius number `frobeniusNumber ![6, 70, 105, 317] = 239`. -/
theorem frobeniusNumber_six_seventy_105_317 :
    frobeniusNumber ![6, 70, 105, 317] = 239 := by
  have ha_pos : ∀ i : Fin 4, 0 < (![6, 70, 105, 317] : Fin 4 → ℕ) i := fun i ↦ by
    fin_cases i <;> decide
  have hpref : (fun i : Fin 3 ↦ (![6, 70, 105, 317] : Fin 4 → ℕ) (Fin.castLE (by decide) i)) =
      ![6, 70, 105] := by
    ext i
    fin_cases i <;> rfl
  have hcop : tupleGcd
      (fun i : Fin 3 ↦ (![6, 70, 105, 317] : Fin 4 → ℕ) (Fin.castLE (by decide) i)) = 1 := by
    rw [hpref]
    exact tupleGcd_six_seventy_105
  have hgt : ∀ j : Fin 4, 3 ≤ (j : ℕ) →
      frobeniusNumber
          (fun i : Fin 3 ↦ (![6, 70, 105, 317] : Fin 4 → ℕ) (Fin.castLE (by decide) i)) <
        (![6, 70, 105, 317] : Fin 4 → ℕ) j := by
    intro j hj
    rw [hpref, frobeniusNumber_six_seventy_105]
    fin_cases j <;> simp at hj ⊢
  have heq := frobeniusNumber_eq_prefix_of_gt (n := 4) (k := 3) (by decide)
    ha_pos hcop hgt
  rwa [hpref, frobeniusNumber_six_seventy_105] at heq

end Papers.arxiv_2408_17266
