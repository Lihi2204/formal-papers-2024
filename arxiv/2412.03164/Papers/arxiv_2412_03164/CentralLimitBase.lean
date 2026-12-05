module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer,
   "Lebesgue constants for the Walsh system and the discrepancy of the van der Corput sequence",
   arXiv:2412.03164, https://arxiv.org/abs/2412.03164, DOI:
   https://doi.org/10.1007/s00013-024-02087-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03164.CentralLimitDyadic
public import Papers.arxiv_2412_03164.FineFormula
public import Papers.arxiv_2412_03164.VanDerCorputDiscrepancy

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Central Limit Theorem for van der Corput Discrepancy in Arbitrary Base Length

Proves the bridge `vanDerCorputNonnormDisc_eq_nearestIntDyadicSum_self` (`d_n = ∑' r, ‖n / 2^r‖`),
the explicit standard Gaussian CDF integral `cdf_gaussianReal_zero_one_eq_integral`, and the
arbitrary-`N` central limit theorem `vanDerCorputNonnormDisc_clt` (Drmota–Larcher–Pillichshammer)
by decomposing `Finset.range N` into uniform dyadic blocks of length `2 ^ (Nat.log 2 N - K₀)` and
applying `CentralLimitDyadic.tendsto_sSup_dyadicDistSum_cdf_gaussianReal`.

## Main declarations

- `Papers.«arxiv-2412.03164».vanDerCorputNonnormDisc_eq_nearestIntDyadicSum_self`:
  exact equality `d_n = nearestIntDyadicSum n` for all `n : ℕ`.
- `Papers.«arxiv-2412.03164».cdf_gaussianReal_zero_one_eq_integral`:
  `cdf (gaussianReal 0 1) y = (1 / √(2 π)) * ∫ t in Iic y, exp (-t^2 / 2)`.
- `Papers.«arxiv-2412.03164».vanDerCorputNonnormDisc_clt`:
  arbitrary-`N` convergence of the empirical CDF of
  `(d_n - log n / (4 log 2)) / √(log n / (12 log 2))` to `cdf (gaussianReal 0 1)`.

## Source correspondence

- `main.tex` (`arXiv:2412.03164`), paragraph "Applications"
  (L152–164, central limit theorem from Drmota–Larcher–Pillichshammer).
-/

public section

namespace Papers.arxiv_2412_03164

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

/-! ### 1. Exact Béjian–Faure Identity for `d_n` and Gaussian CDF Integral -/

/-- Exact Béjian–Faure nearest-integer dyadic series representation of the non-normalized star
discrepancy of the van der Corput sequence: `d_n = ∑_{r=1}^∞ ‖n / 2^r‖`. -/
theorem vanDerCorputNonnormDisc_eq_nearestIntDyadicSum_self (n : ℕ) :
    vanDerCorputNonnormDisc n = nearestIntDyadicSum n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      set m : ℕ := Nat.log 2 (k + 1)
      have hm_le : 2 ^ m ≤ k + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)
      have hm_lt : k + 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (k + 1)
      set r : ℕ := (k + 1) - 2 ^ m
      have hr_lt : r < 2 ^ m := by rw [pow_succ'] at hm_lt; omega
      have hr_lt_n : r < k + 1 := by omega
      rw [(Nat.add_sub_of_le hm_le).symm, vanDerCorputNonnormDisc_two_pow_add hr_lt.le,
        nearestIntDyadicSum_two_pow_add hr_lt.le, ih r hr_lt_n]

/-- Explicit Gaussian CDF integral expression:
`cdf (gaussianReal 0 1) y = (1 / √(2 π)) * ∫ t in Iic y, exp (-t^2 / 2)`. -/
theorem cdf_gaussianReal_zero_one_eq_integral (y : ℝ) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) y =
      (1 / Real.sqrt (2 * Real.pi)) * ∫ t in Set.Iic y, Real.exp (-t ^ 2 / 2) := by
  rw [TauCeti.Probability.cdf_gaussianReal_eq (0 : ℝ) (v := (1 : ℝ≥0)) one_ne_zero y,
    ← TauCeti.Probability.integral_Iic_gaussianPDFReal (0 : ℝ) (v := (1 : ℝ≥0)) one_ne_zero y]
  have hpdf : ProbabilityTheory.gaussianPDFReal 0 1 =
      fun t : ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2) := by
    ext t
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, one_div]
  rw [hpdf, ← MeasureTheory.integral_const_mul]

/-! ### 2. Dyadic Block Comparison and Arbitrary-`N` Central Limit Theorem -/

private noncomputable def scaledDyadicSum (s k : ℕ) : ℝ :=
  (dyadicDistSum s k - (s : ℝ) / 4) / Real.sqrt ((s : ℝ) / 48)

private noncomputable def discCond (y : ℝ) (n : ℕ) : Prop :=
  vanDerCorputNonnormDisc n ≤
    Real.log (n : ℝ) / (4 * Real.log 2) +
      (y / 4) * Real.sqrt (Real.log (n : ℝ) / (3 * Real.log 2))

private lemma card_filter_congr_dec {α : Type*} (s : Finset α) (p : α → Prop)
    (h₁ h₂ : DecidablePred p) :
    (@Finset.filter α p h₁ s).card = (@Finset.filter α p h₂ s).card :=
  congrArg Finset.card (by ext x; simp)

private lemma vanDerCorputNonnormDisc_block_bounds {K₀ s a k : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a < 2 ^ (K₀ + 1)) (hk : k < 2 ^ s) :
    dyadicDistSum s k ≤ vanDerCorputNonnormDisc (a * 2 ^ s + k) ∧
      vanDerCorputNonnormDisc (a * 2 ^ s + k) ≤ dyadicDistSum s k + ((K₀ : ℝ) + 2) := by
  set n : ℕ := a * 2 ^ s + k
  have hn1 : 1 ≤ n := by
    have hmul : 1 ≤ a * 2 ^ s := Nat.mul_pos ha1 (pow_pos two_pos s)
    omega
  have hn_lt : n < 2 ^ (s + (K₀ + 1)) := calc
    a * 2 ^ s + k < a * 2 ^ s + 2 ^ s := Nat.add_lt_add_left hk _
    _ = (a + 1) * 2 ^ s := by ring
    _ ≤ 2 ^ (K₀ + 1) * 2 ^ s := Nat.mul_le_mul_right (2 ^ s) ha2
    _ = 2 ^ (s + (K₀ + 1)) := by rw [← pow_add, add_comm]
  rw [vanDerCorputNonnormDisc_eq_nearestIntDyadicSum_self,
    nearestIntDyadicSum_eq_finset hn1 hn_lt.le, Finset.sum_range_add]
  have hhead : ∑ r ∈ Finset.range s, Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) =
      dyadicDistSum s k := by
    rw [dyadicDistSum_def]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr1 : r + 1 ≤ s := Finset.mem_range.mp hr
    have h2s_eq : 2 ^ s = 2 ^ (s - (r + 1)) * 2 ^ (r + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hr1]
    have hpow : (2 : ℝ) ^ (r + 1) ≠ 0 := by positivity
    rw [show (n : ℝ) / (2 : ℝ) ^ (r + 1) =
        (k : ℝ) / (2 : ℝ) ^ (r + 1) + ((a * 2 ^ (s - (r + 1)) : ℕ) : ℤ) by
      dsimp only [n]
      conv_lhs => rw [h2s_eq]
      push_cast; field_simp [hpow]; ring]
    exact Real.distInt_add_intCast _ _
  rw [hhead, add_assoc]
  set rem : ℝ :=
    (∑ j ∈ Finset.range (K₀ + 1), Real.distInt ((n : ℝ) / (2 : ℝ) ^ (s + j + 1))) +
      (n : ℝ) / (2 : ℝ) ^ (s + (K₀ + 1))
  have hrem_nn : 0 ≤ rem :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.distInt_nonneg _) (by positivity)
  have hrem_le : rem ≤ (K₀ : ℝ) + 2 := by
    have hsum_le :
        ∑ j ∈ Finset.range (K₀ + 1), Real.distInt ((n : ℝ) / (2 : ℝ) ^ (s + j + 1)) ≤
          (K₀ : ℝ) + 1 := by
      calc ∑ j ∈ Finset.range (K₀ + 1), Real.distInt ((n : ℝ) / (2 : ℝ) ^ (s + j + 1))
          ≤ ∑ _j ∈ Finset.range (K₀ + 1), (1 / 2 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ Real.distInt_le_half _
        _ = ((K₀ : ℝ) + 1) * (1 / 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ (K₀ : ℝ) + 1 := by linarith
    have htail_le : (n : ℝ) / (2 : ℝ) ^ (s + (K₀ + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hn_lt.le
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma abs_sqrt_sub_le_sqrt_sub {A B h : ℝ} (hA : 0 ≤ A) (hh : 0 ≤ h)
    (hAB : A ≤ B) (hBh : B ≤ A + h) :
    |Real.sqrt B - Real.sqrt A| ≤ Real.sqrt h := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hAB))]
  have hle : Real.sqrt B ≤ Real.sqrt A + Real.sqrt h := by
    refine (Real.sqrt_le_sqrt hBh).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hh, Real.sqrt_nonneg A, Real.sqrt_nonneg h]
  linarith

private lemma block_event_sandwich (y : ℝ) {K₀ s a k : ℕ}
    (hs : 1 ≤ s) (ha1 : 1 ≤ a) (ha2 : a < 2 ^ (K₀ + 1)) (hk : k < 2 ^ s) :
    let C : ℝ := ((K₀ : ℝ) + 2) + ((K₀ : ℝ) + 1) / 4 +
      (|y| / 4) * Real.sqrt (((K₀ : ℝ) + 1) / 3)
    (scaledDyadicSum s k ≤ y - C / Real.sqrt ((s : ℝ) / 48) →
        discCond y (a * 2 ^ s + k)) ∧
      (discCond y (a * 2 ^ s + k) →
        scaledDyadicSum s k ≤ y + C / Real.sqrt ((s : ℝ) / 48)) := by
  intro C
  set n : ℕ := a * 2 ^ s + k
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hn_ge : (2 : ℝ) ^ s ≤ (n : ℝ) := by
    exact_mod_cast (le_trans (by simpa using Nat.mul_le_mul_right (2 ^ s) ha1)
      (Nat.le_add_right _ _))
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (s + (K₀ + 1)) := by
    exact_mod_cast (calc a * 2 ^ s + k < a * 2 ^ s + 2 ^ s := Nat.add_lt_add_left hk _
      _ = (a + 1) * 2 ^ s := by ring
      _ ≤ 2 ^ (K₀ + 1) * 2 ^ s := Nat.mul_le_mul_right (2 ^ s) ha2
      _ = 2 ^ (s + (K₀ + 1)) := by rw [← pow_add, add_comm]).le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set L : ℝ := Real.log (n : ℝ) / Real.log 2
  have hs_le_L : (s : ℝ) ≤ L := by
    rw [le_div_iff₀ hlog2_pos, ← Real.log_pow]
    exact Real.log_le_log h2s_pos hn_ge
  have hL_le : L ≤ (s : ℝ) + ((K₀ : ℝ) + 1) := by
    rw [div_le_iff₀ hlog2_pos]
    calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (s + (K₀ + 1))) :=
          Real.log_le_log (lt_of_lt_of_le h2s_pos hn_ge) hn_le
      _ = ((s + (K₀ + 1) : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
      _ = ((s : ℝ) + ((K₀ : ℝ) + 1)) * Real.log 2 := by push_cast; ring
  have hL4 : Real.log (n : ℝ) / (4 * Real.log 2) = L / 4 := by
    dsimp only [L]; field_simp [hlog2_pos.ne']
  have hL3 : Real.log (n : ℝ) / (3 * Real.log 2) = L / 3 := by
    dsimp only [L]; field_simp [hlog2_pos.ne']
  have hsqrt48 : Real.sqrt ((s : ℝ) / 48) = (1 / 4 : ℝ) * Real.sqrt ((s : ℝ) / 3) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4), ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have hsqrt_diff : |Real.sqrt (L / 3) - Real.sqrt ((s : ℝ) / 3)| ≤
      Real.sqrt (((K₀ : ℝ) + 1) / 3) :=
    abs_sqrt_sub_le_sqrt_sub (by positivity) (by positivity) (by linarith) (by linarith)
  have hy_err : |(y / 4) * Real.sqrt (L / 3) - y * Real.sqrt ((s : ℝ) / 48)| ≤
      (|y| / 4) * Real.sqrt (((K₀ : ℝ) + 1) / 3) := by
    rw [hsqrt48, show (y / 4) * Real.sqrt (L / 3) - y * ((1 / 4 : ℝ) * Real.sqrt ((s : ℝ) / 3)) =
        (y / 4) * (Real.sqrt (L / 3) - Real.sqrt ((s : ℝ) / 3)) by ring,
      abs_mul, show |y / 4| = |y| / 4 by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]]
    exact mul_le_mul_of_nonneg_left hsqrt_diff (by positivity)
  have hdisc := vanDerCorputNonnormDisc_block_bounds ha1 ha2 hk
  have hsq_pos : 0 < Real.sqrt ((s : ℝ) / 48) := by
    refine Real.sqrt_pos.mpr ?_
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    positivity
  obtain ⟨hy_lo, hy_hi⟩ := abs_le.mp hy_err
  constructor
  · intro hlo
    rw [scaledDyadicSum, div_le_iff₀ hsq_pos] at hlo
    have h1 : dyadicDistSum s k ≤ (s : ℝ) / 4 + y * Real.sqrt ((s : ℝ) / 48) - C := by
      linarith [show (y - C / Real.sqrt ((s : ℝ) / 48)) * Real.sqrt ((s : ℝ) / 48) =
        y * Real.sqrt ((s : ℝ) / 48) - C by field_simp [hsq_pos.ne']]
    rw [discCond, hL4, hL3]
    have hK0_nn : (0 : ℝ) ≤ ((K₀ : ℝ) + 1) / 4 := by positivity
    dsimp only [C] at h1
    linarith [hdisc.2, hs_le_L, hy_lo]
  · intro hcond
    rw [discCond, hL4, hL3] at hcond
    rw [scaledDyadicSum, div_le_iff₀ hsq_pos]
    have h1 : dyadicDistSum s k - (s : ℝ) / 4 ≤ y * Real.sqrt ((s : ℝ) / 48) + C := by
      dsimp only [C]
      linarith [hdisc.1, hL_le, hy_hi, show (0 : ℝ) ≤ (K₀ : ℝ) + 2 by positivity]
    have h2 : y * Real.sqrt ((s : ℝ) / 48) + C =
        (y + C / Real.sqrt ((s : ℝ) / 48)) * Real.sqrt ((s : ℝ) / 48) := by
      field_simp [hsq_pos.ne']
    linarith

private lemma card_filter_block_bounds (y : ℝ) {K₀ N : ℕ}
    (hN : 2 ^ (K₀ + 1) ≤ N) :
    let m : ℕ := Nat.log 2 N
    let s : ℕ := m - K₀
    let Q : ℕ := N / 2 ^ s
    let C : ℝ := ((K₀ : ℝ) + 2) + ((K₀ : ℝ) + 1) / 4 +
      (|y| / 4) * Real.sqrt (((K₀ : ℝ) + 1) / 3)
    ((Q - 1 : ℕ) : ℝ) *
        ((@Finset.filter ℕ (fun k : ℕ ↦ scaledDyadicSum s k ≤ y - C / Real.sqrt ((s : ℝ) / 48))
          (Classical.decPred _) (Finset.range (2 ^ s))).card : ℝ) ≤
        (((@Finset.filter ℕ (discCond y) (Classical.decPred _) (Finset.range N)).card : ℝ)) ∧
      (((@Finset.filter ℕ (discCond y) (Classical.decPred _) (Finset.range N)).card : ℝ)) ≤
        ((Q - 1 : ℕ) : ℝ) *
          ((@Finset.filter ℕ (fun k : ℕ ↦ scaledDyadicSum s k ≤ y + C / Real.sqrt ((s : ℝ) / 48))
            (Classical.decPred _) (Finset.range (2 ^ s))).card : ℝ) +
          ((N : ℝ) - ((Q - 1 : ℕ) : ℝ) * (2 : ℝ) ^ s) := by
  classical
  intro m s Q C
  have hN_pos : 0 < N := lt_of_lt_of_le (pow_pos two_pos _) hN
  have hm_ge : K₀ + 1 ≤ m := Nat.le_log_of_pow_le one_lt_two hN
  have hs_ge : 1 ≤ s := by dsimp [s]; omega
  have hm_eq : m = s + K₀ := by dsimp [s]; omega
  have hm_le : 2 ^ m ≤ N := Nat.pow_log_le_self 2 hN_pos.ne'
  have hm_lt : N < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self one_lt_two N
  have h2s_pos : 0 < 2 ^ s := pow_pos two_pos s
  have hQ_ge : 2 ^ K₀ ≤ Q := (Nat.le_div_iff_mul_le h2s_pos).mpr
    (by simpa [hm_eq, pow_add, mul_comm (2 ^ s)] using hm_le)
  have hQ_lt : Q < 2 ^ (K₀ + 1) := (Nat.div_lt_iff_lt_mul h2s_pos).mpr
    (by simpa [hm_eq, pow_add, Nat.add_assoc, mul_comm (2 ^ s)] using hm_lt)
  have hQ_mul : Q * 2 ^ s ≤ N := Nat.div_mul_le_self N (2 ^ s)
  let M : Finset ℕ := Finset.Ico (2 ^ s) (Q * 2 ^ s)
  have hM_sub : M ⊆ Finset.range N := fun n hn ↦ by
    rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
  have hM_card : M.card = (Q - 1) * 2 ^ s := by
    rw [Nat.card_Ico, Nat.sub_mul, one_mul]
  have hM_eq : M = (Finset.Ico 1 Q).biUnion fun a ↦
      (Finset.range (2 ^ s)).image fun k ↦ a * 2 ^ s + k := by
    ext n
    simp only [M, Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hn1, hn2⟩
      refine ⟨n / 2 ^ s, ⟨(Nat.le_div_iff_mul_le h2s_pos).mpr (by simpa using hn1),
        (Nat.div_lt_iff_lt_mul h2s_pos).mpr hn2⟩, n % 2 ^ s, Nat.mod_lt n h2s_pos, ?_⟩
      rw [mul_comm, Nat.div_add_mod]
    · rintro ⟨a, ⟨ha1, ha2⟩, k, hk, rfl⟩
      exact ⟨le_trans (by simpa using Nat.mul_le_mul_right (2 ^ s) ha1) (Nat.le_add_right _ _),
        calc a * 2 ^ s + k < a * 2 ^ s + 2 ^ s := Nat.add_lt_add_left hk _
          _ = (a + 1) * 2 ^ s := by ring
          _ ≤ Q * 2 ^ s := Nat.mul_le_mul_right (2 ^ s) ha2⟩
  have hdisj : Set.Pairwise (Finset.Ico 1 Q : Set ℕ) fun a₁ a₂ ↦
      Disjoint ((Finset.range (2 ^ s)).image fun k ↦ a₁ * 2 ^ s + k)
        ((Finset.range (2 ^ s)).image fun k ↦ a₂ * 2 ^ s + k) := by
    intro a₁ _ a₂ _ hne
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨k₂, hk₂, heq⟩
    rw [Finset.mem_range] at hk₁ hk₂
    have hdiv := congr_arg (· / 2 ^ s) heq
    rw [mul_comm a₁, mul_comm a₂, Nat.mul_add_div h2s_pos, Nat.mul_add_div h2s_pos,
      Nat.div_eq_of_lt hk₁, Nat.div_eq_of_lt hk₂, add_zero, add_zero] at hdiv
    exact hne hdiv.symm
  have hfilter_biUnion : M.filter (discCond y) = (Finset.Ico 1 Q).biUnion fun a ↦
      ((Finset.range (2 ^ s)).image fun k ↦ a * 2 ^ s + k).filter (discCond y) := by
    rw [hM_eq]; ext n; simp only [Finset.mem_filter, Finset.mem_biUnion]; tauto
  have hdisj_filt : Set.Pairwise (Finset.Ico 1 Q : Set ℕ) fun a₁ a₂ ↦
      Disjoint (((Finset.range (2 ^ s)).image fun k ↦ a₁ * 2 ^ s + k).filter (discCond y))
        (((Finset.range (2 ^ s)).image fun k ↦ a₂ * 2 ^ s + k).filter (discCond y)) :=
    fun a₁ ha₁ a₂ ha₂ hne ↦
      (hdisj ha₁ ha₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hM_filt_sum : (M.filter (discCond y)).card =
      ∑ a ∈ Finset.Ico 1 Q,
        ((Finset.range (2 ^ s)).filter fun k ↦ discCond y (a * 2 ^ s + k)).card := by
    rw [hfilter_biUnion, Finset.card_biUnion hdisj_filt]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.card_bij (fun n _ ↦ n - a * 2 ^ s) ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_image] at hn
      rcases hn.1 with ⟨k, hk, rfl⟩
      rw [Nat.add_sub_cancel_left]
      exact Finset.mem_filter.mpr ⟨hk, hn.2⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      rw [Finset.mem_filter, Finset.mem_image] at hn₁ hn₂
      rcases hn₁.1 with ⟨k₁, _, rfl⟩
      rcases hn₂.1 with ⟨k₂, _, rfl⟩
      omega
    · intro k hk
      rw [Finset.mem_filter] at hk
      refine ⟨a * 2 ^ s + k, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, hk.1, rfl⟩, hk.2⟩,
        Nat.add_sub_cancel_left _ _⟩
  have hsum_lo : (Q - 1) * (@Finset.filter ℕ
      (fun k : ℕ ↦ scaledDyadicSum s k ≤ y - C / Real.sqrt ((s : ℝ) / 48))
      (Classical.decPred _) (Finset.range (2 ^ s))).card ≤ (M.filter (discCond y)).card := by
    rw [hM_filt_sum, ← Nat.card_Ico 1 Q, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a ha ↦ Finset.card_le_card fun k hk ↦ ?_
    rw [Finset.mem_Ico] at ha; rw [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, (block_event_sandwich y hs_ge ha.1 (ha.2.trans hQ_lt)
      (Finset.mem_range.mp hk.1)).1 hk.2⟩
  have hsum_hi : (M.filter (discCond y)).card ≤ (Q - 1) * (@Finset.filter ℕ
      (fun k : ℕ ↦ scaledDyadicSum s k ≤ y + C / Real.sqrt ((s : ℝ) / 48))
      (Classical.decPred _) (Finset.range (2 ^ s))).card := by
    rw [hM_filt_sum, ← Nat.card_Ico 1 Q, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a ha ↦ Finset.card_le_card fun k hk ↦ ?_
    rw [Finset.mem_Ico] at ha; rw [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, (block_event_sandwich y hs_ge ha.1 (ha.2.trans hQ_lt)
      (Finset.mem_range.mp hk.1)).2 hk.2⟩
  have hlo_N : (M.filter (discCond y)).card ≤ ((Finset.range N).filter (discCond y)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hM_sub)
  have hhi_N : ((Finset.range N).filter (discCond y)).card ≤
      (M.filter (discCond y)).card + (N - (Q - 1) * 2 ^ s) := by
    have hsub : (Finset.range N).filter (discCond y) ⊆
        M.filter (discCond y) ∪ (Finset.range N \ M) := fun n hn ↦ by
      rw [Finset.mem_filter] at hn
      by_cases hm : n ∈ M
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hn.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hn.1, hm⟩)
    have hsdiff : (Finset.range N \ M).card = N - (Q - 1) * 2 ^ s := by
      rw [Finset.card_sdiff_of_subset hM_sub, Finset.card_range, hM_card]
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by rw [hsdiff]))
  have hlo_cast : ((Q - 1 : ℕ) : ℝ) *
      ((@Finset.filter ℕ (fun k : ℕ ↦ scaledDyadicSum s k ≤ y - C / Real.sqrt ((s : ℝ) / 48))
        (Classical.decPred _) (Finset.range (2 ^ s))).card : ℝ) ≤
      ((@Finset.filter ℕ (discCond y) (Classical.decPred _) (Finset.range N)).card : ℝ) := by
    have h1 := hsum_lo.trans hlo_N
    rw [card_filter_congr_dec (Finset.range N) (discCond y) _ (Classical.decPred _)] at h1
    exact_mod_cast h1
  have hhi_cast :
      ((@Finset.filter ℕ (discCond y) (Classical.decPred _) (Finset.range N)).card : ℝ) ≤
        ((Q - 1 : ℕ) : ℝ) *
          ((@Finset.filter ℕ (fun k : ℕ ↦ scaledDyadicSum s k ≤ y + C / Real.sqrt ((s : ℝ) / 48))
            (Classical.decPred _) (Finset.range (2 ^ s))).card : ℝ) +
          ((N : ℝ) - ((Q - 1 : ℕ) : ℝ) * (2 : ℝ) ^ s) := by
    have h1 : ((@Finset.filter ℕ (discCond y) (Classical.decPred _) (Finset.range N)).card : ℕ) ≤
        (Q - 1) * (@Finset.filter ℕ
          (fun k : ℕ ↦ scaledDyadicSum s k ≤ y + C / Real.sqrt ((s : ℝ) / 48))
          (Classical.decPred _) (Finset.range (2 ^ s))).card + (N - (Q - 1) * 2 ^ s) := by
      rw [card_filter_congr_dec (Finset.range N) (discCond y) (Classical.decPred _) _]
      exact hhi_N.trans (Nat.add_le_add_right hsum_hi _)
    have hM_le_N : (Q - 1) * 2 ^ s ≤ N := by
      calc (Q - 1) * 2 ^ s ≤ Q * 2 ^ s := Nat.mul_le_mul_right _ (Nat.sub_le Q 1)
        _ ≤ N := hQ_mul
    have h1R : ((@Finset.filter ℕ (discCond y) (Classical.decPred _)
        (Finset.range N)).card : ℝ) ≤
        (((Q - 1) * (@Finset.filter ℕ
          (fun k : ℕ ↦ scaledDyadicSum s k ≤ y + C / Real.sqrt ((s : ℝ) / 48))
          (Classical.decPred _) (Finset.range (2 ^ s))).card +
            (N - (Q - 1) * 2 ^ s) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast [Nat.cast_sub hM_le_N] at h1R
    exact h1R
  exact ⟨hlo_cast, hhi_cast⟩

private lemma empiricalCdf_sub_cdf_le_sSup (s : ℕ) (x : ℝ) :
    |((@Finset.filter ℕ (fun k : ℕ ↦ scaledDyadicSum s k ≤ x) (Classical.decPred _)
        (Finset.range (2 ^ s))).card : ℝ) / (2 : ℝ) ^ s -
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x| ≤
    sSup (Set.range fun z : ℝ ↦
      |((@Finset.filter ℕ (fun n : ℕ ↦
        (∑ r ∈ Finset.range s, Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) - (s : ℝ) / 4) /
          Real.sqrt ((s : ℝ) / 48) ≤ z) (Classical.decPred _)
        (Finset.range (2 ^ s))).card : ℝ) / (2 : ℝ) ^ s -
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z|) := by
  have hcard_eq : (@Finset.filter ℕ (fun k : ℕ ↦ scaledDyadicSum s k ≤ x) (Classical.decPred _)
        (Finset.range (2 ^ s))).card =
      (@Finset.filter ℕ (fun n : ℕ ↦
        (∑ r ∈ Finset.range s, Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) - (s : ℝ) / 4) /
          Real.sqrt ((s : ℝ) / 48) ≤ x) (Classical.decPred _)
        (Finset.range (2 ^ s))).card := by
    congr 1; exact Finset.filter_congr fun k _ ↦ by simp [scaledDyadicSum, dyadicDistSum_def]
  rw [hcard_eq]
  refine le_csSup ?_ ⟨x, rfl⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨z, rfl⟩
  let q : ℕ → Prop := fun n : ℕ ↦
    (∑ r ∈ Finset.range s, Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) - (s : ℝ) / 4) /
      Real.sqrt ((s : ℝ) / 48) ≤ z
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have h0 : (0 : ℝ) ≤
      ((@Finset.filter ℕ q (Classical.decPred _) (Finset.range (2 ^ s))).card : ℝ) /
        (2 : ℝ) ^ s := by positivity
  have h1 :
      ((@Finset.filter ℕ q (Classical.decPred _) (Finset.range (2 ^ s))).card : ℝ) /
        (2 : ℝ) ^ s ≤ 1 := by
    rw [div_le_one h2s]
    exact_mod_cast (Finset.card_filter_le (Finset.range (2 ^ s)) q).trans (by simp)
  have hc0 : 0 ≤ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z :=
    ProbabilityTheory.cdf_nonneg _ _
  have hc1 : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z ≤ 1 :=
    ProbabilityTheory.cdf_le_one _ _
  rw [abs_le]; constructor <;> linarith

/-- Arbitrary-`N` central limit theorem for the non-normalized star discrepancy of the van der
Corput sequence (`main.tex` L160–164, Drmota–Larcher–Pillichshammer): for every `y : ℝ`,
`# {n < N : d_n ≤ log n / (4 log 2) + (y / 4) √(log n / (3 log 2))} / N → Φ(y)`. -/
theorem vanDerCorputNonnormDisc_clt (y : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦
      (((@Finset.filter ℕ (fun n : ℕ ↦
        vanDerCorputNonnormDisc n ≤
          Real.log (n : ℝ) / (4 * Real.log 2) +
            (y / 4) * Real.sqrt (Real.log (n : ℝ) / (3 * Real.log 2)))
        (Classical.decPred _) (Finset.range N)).card : ℝ) / (N : ℝ)))
      Filter.atTop (nhds (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) y)) := by
  classical
  change Filter.Tendsto (fun N : ℕ ↦
    (((@Finset.filter ℕ (discCond y) (Classical.decPred _) (Finset.range N)).card : ℝ) /
      (N : ℝ)))
    Filter.atTop (nhds (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) y))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hK₀_ex : ∃ K₀ : ℕ, 1 ≤ K₀ ∧ 2 / (2 : ℝ) ^ K₀ < ε / 3 := by
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 6))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨max K 1, le_max_right K 1, ?_⟩
    have hpow : (1 / 2 : ℝ) ^ (max K 1) ≤ (1 / 2 : ℝ) ^ K :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left K 1)
    rw [one_div_pow] at hpow
    have hK' : 1 / (2 : ℝ) ^ K < ε / 6 := by simpa [one_div_pow] using hK
    have h2eq : 2 / (2 : ℝ) ^ (max K 1) = 2 * (1 / (2 : ℝ) ^ (max K 1)) := by ring
    linarith
  obtain ⟨K₀, _, hK₀_eps⟩ := hK₀_ex
  let C : ℝ := ((K₀ : ℝ) + 2) + ((K₀ : ℝ) + 1) / 4 +
    (|y| / 4) * Real.sqrt (((K₀ : ℝ) + 1) / 3)
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨S₁, hS₁⟩ :=
    Metric.tendsto_atTop.mp tendsto_sSup_dyadicDistSum_cdf_gaussianReal (ε / 3) (by positivity)
  obtain ⟨S₂, hS₂⟩ := exists_nat_gt (48 * (3 * C / ε) ^ 2)
  let S₀ : ℕ := max 1 (max S₁ S₂)
  refine ⟨2 ^ (K₀ + S₀), fun N hN ↦ ?_⟩
  have hN_pow : 2 ^ (K₀ + 1) ≤ N :=
    (Nat.pow_le_pow_right two_pos (by omega : K₀ + 1 ≤ K₀ + S₀)).trans hN
  have hN_nat_pos : 0 < N := lt_of_lt_of_le (pow_pos two_pos _) hN_pow
  set m : ℕ := Nat.log 2 N
  set s : ℕ := m - K₀
  set Q : ℕ := N / 2 ^ s
  have hm_ge : K₀ + S₀ ≤ m := Nat.le_log_of_pow_le one_lt_two hN
  have hs_S₀ : S₀ ≤ s := by dsimp [s]; omega
  have hs_pos : 1 ≤ s := le_trans (le_max_left _ _) hs_S₀
  have hs_S₁ : S₁ ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs_S₀
  have hs_S₂ : S₂ ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs_S₀
  have hm_eq : m = s + K₀ := by dsimp [s]; omega
  have hm_le : 2 ^ m ≤ N := Nat.pow_log_le_self 2 hN_nat_pos.ne'
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_nat_pos
  have hQ_ge : 2 ^ K₀ ≤ Q := (Nat.le_div_iff_mul_le (pow_pos two_pos s)).mpr
    (by simpa [hm_eq, pow_add, mul_comm (2 ^ s)] using hm_le)
  have hQ_pos : 1 ≤ Q := le_trans Nat.one_le_two_pow hQ_ge
  have hQ_mul : Q * 2 ^ s ≤ N := Nat.div_mul_le_self N (2 ^ s)
  have hN_lt_Q : N < (Q + 1) * 2 ^ s := by
    have := Nat.lt_mul_div_succ N (pow_pos two_pos s)
    rw [mul_comm] at this; exact this
  have hM_le : (Q - 1) * 2 ^ s ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.sub_le Q 1)).trans hQ_mul
  have hrem_lt : (N : ℝ) - ((Q - 1 : ℕ) : ℝ) * (2 : ℝ) ^ s < 2 * (2 : ℝ) ^ s := by
    have h2s_le : 2 ^ s ≤ Q * 2 ^ s := Nat.le_mul_of_pos_left _ hQ_pos
    have hN_lt_Q' : N < Q * 2 ^ s + 2 ^ s := by rw [add_mul, one_mul] at hN_lt_Q; exact hN_lt_Q
    have hN_sub : N - (Q - 1) * 2 ^ s < 2 * 2 ^ s := by rw [Nat.sub_mul, one_mul]; omega
    have hltR : ((N - (Q - 1) * 2 ^ s : ℕ) : ℝ) < (2 * 2 ^ s : ℝ) := by exact_mod_cast hN_sub
    push_cast [Nat.cast_sub hM_le] at hltR; exact hltR
  have hM_nn : 0 ≤ (N : ℝ) - ((Q - 1 : ℕ) : ℝ) * (2 : ℝ) ^ s := by
    have hM_leR : (((Q - 1 : ℕ) : ℝ) * (2 : ℝ) ^ s) ≤ (N : ℝ) := by exact_mod_cast hM_le
    linarith
  have h2s_div_N : (2 : ℝ) ^ s / (N : ℝ) ≤ 1 / (2 : ℝ) ^ K₀ := by
    rw [div_le_div_iff₀ hN_pos (by positivity), one_mul]
    exact_mod_cast calc 2 ^ s * 2 ^ K₀ = 2 ^ m := by rw [← pow_add, hm_eq]
      _ ≤ N := hm_le
  let δ : ℝ := 1 - ((Q - 1 : ℕ) : ℝ) * (2 : ℝ) ^ s / (N : ℝ)
  have hδ_eq : δ = ((N : ℝ) - ((Q - 1 : ℕ) : ℝ) * (2 : ℝ) ^ s) / (N : ℝ) := by
    dsimp only [δ]; field_simp [hN_pos.ne']
  have hδ_nn : 0 ≤ δ := by rw [hδ_eq]; exact div_nonneg hM_nn hN_pos.le
  have hδ_lt : δ < 2 / (2 : ℝ) ^ K₀ := by
    rw [hδ_eq]
    calc ((N : ℝ) - ((Q - 1 : ℕ) : ℝ) * (2 : ℝ) ^ s) / (N : ℝ)
        < (2 * (2 : ℝ) ^ s) / (N : ℝ) := div_lt_div_of_pos_right hrem_lt hN_pos
      _ = 2 * ((2 : ℝ) ^ s / (N : ℝ)) := by ring
      _ ≤ 2 * (1 / (2 : ℝ) ^ K₀) := mul_le_mul_of_nonneg_left h2s_div_N (by norm_num)
      _ = 2 / (2 : ℝ) ^ K₀ := by ring
  let y_lo : ℝ := y - C / Real.sqrt ((s : ℝ) / 48)
  let y_hi : ℝ := y + C / Real.sqrt ((s : ℝ) / 48)
  set c_lo : ℝ :=
    ((@Finset.filter ℕ (fun k : ℕ ↦ scaledDyadicSum s k ≤ y_lo) (Classical.decPred _)
      (Finset.range (2 ^ s))).card : ℝ)
  set c_hi : ℝ :=
    ((@Finset.filter ℕ (fun k : ℕ ↦ scaledDyadicSum s k ≤ y_hi) (Classical.decPred _)
      (Finset.range (2 ^ s))).card : ℝ)
  let p_lo : ℝ := c_lo / (2 : ℝ) ^ s
  let p_hi : ℝ := c_hi / (2 : ℝ) ^ s
  let p_N : ℝ :=
    ((@Finset.filter ℕ (discCond y) (Classical.decPred _) (Finset.range N)).card : ℝ) / (N : ℝ)
  have hp_lo_le : p_lo ≤ 1 := by
    rw [div_le_one h2s_pos]; dsimp only [c_lo]
    exact_mod_cast (Finset.card_filter_le (Finset.range (2 ^ s)) _).trans_eq
      (Finset.card_range _)
  have hp_hi_nn : 0 ≤ p_hi := div_nonneg (Nat.cast_nonneg _) h2s_pos.le
  obtain ⟨hblk_lo, hblk_hi⟩ := card_filter_block_bounds y hN_pow
  have hpN_lo : p_lo - 2 / (2 : ℝ) ^ K₀ ≤ p_N := by
    have h1 : (1 - δ) * p_lo ≤ p_N := by
      have hid : (1 - δ) * p_lo = (((Q - 1 : ℕ) : ℝ) * c_lo) / (N : ℝ) := by
        dsimp only [δ, p_lo]; field_simp [hN_pos.ne', h2s_pos.ne']; ring
      rw [hid]; exact div_le_div_of_nonneg_right hblk_lo hN_pos.le
    have h2 : δ * p_lo ≤ δ := mul_le_of_le_one_right hδ_nn hp_lo_le
    linarith
  have hpN_hi : p_N ≤ p_hi + 2 / (2 : ℝ) ^ K₀ := by
    have h1 : p_N ≤ (1 - δ) * p_hi + δ := by
      have hid : (1 - δ) * p_hi + δ =
          (((Q - 1 : ℕ) : ℝ) * c_hi + ((N : ℝ) - ((Q - 1 : ℕ) : ℝ) * (2 : ℝ) ^ s)) / (N : ℝ) := by
        dsimp only [δ, p_hi]; field_simp [hN_pos.ne', h2s_pos.ne']; ring
      rw [hid]; exact div_le_div_of_nonneg_right hblk_hi hN_pos.le
    have h2 : (1 - δ) * p_hi ≤ p_hi := by nlinarith
    linarith
  have hsSup_lt : sSup (Set.range fun z : ℝ ↦
      |((@Finset.filter ℕ (fun n : ℕ ↦
        (∑ r ∈ Finset.range s, Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) - (s : ℝ) / 4) /
          Real.sqrt ((s : ℝ) / 48) ≤ z) (Classical.decPred _)
        (Finset.range (2 ^ s))).card : ℝ) / (2 : ℝ) ^ s -
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z|) < ε / 3 := by
    have hdist := hS₁ s hs_S₁; rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  have herr_lo_1 : |p_lo - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) y_lo| <
      ε / 3 := (empiricalCdf_sub_cdf_le_sSup s y_lo).trans_lt hsSup_lt
  have herr_hi_1 : |p_hi - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) y_hi| <
      ε / 3 := (empiricalCdf_sub_cdf_le_sSup s y_hi).trans_lt hsSup_lt
  have hsqrt48_pos : 0 < Real.sqrt ((s : ℝ) / 48) := by
    have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    exact Real.sqrt_pos.mpr (by positivity)
  have hC_div_lt : C / Real.sqrt ((s : ℝ) / 48) < ε / 3 := by
    have hs48 : (3 * C / ε) ^ 2 < (s : ℝ) / 48 := by
      linarith [lt_of_lt_of_le hS₂ (by exact_mod_cast hs_S₂ : (S₂ : ℝ) ≤ s)]
    have hgt : 3 * C / ε < Real.sqrt ((s : ℝ) / 48) :=
      lt_of_le_of_lt (by rw [Real.sqrt_sq (by positivity)])
        (Real.sqrt_lt_sqrt (by positivity) hs48)
    rw [div_lt_iff₀ hsqrt48_pos]
    have hmul := mul_lt_mul_of_pos_right hgt (by positivity : 0 < ε / 3)
    have hleft : (3 * C / ε) * (ε / 3) = C := by field_simp [hε.ne']
    linarith
  have hcdf_lip : ∀ z : ℝ, |z - y| = C / Real.sqrt ((s : ℝ) / 48) →
      |ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z -
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) y| < ε / 3 := by
    intro z hzy
    have hlip := ProbabilityTheory.abs_cdf_gaussianReal_sub_le (0 : ℝ) (v := (1 : ℝ≥0))
      one_ne_zero z y
    have hinv_le : (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; refine Or.inr (Real.le_sqrt_of_sq_le ?_)
      have := Real.two_le_pi; norm_num; linarith
    have hmul : (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ *
        (C / Real.sqrt ((s : ℝ) / 48)) ≤ C / Real.sqrt ((s : ℝ) / 48) :=
      mul_le_of_le_one_left (by positivity) hinv_le
    rw [hzy] at hlip; linarith
  have herr_lo_2 := hcdf_lip y_lo (by
    dsimp only [y_lo]; rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)])
  have herr_hi_2 := hcdf_lip y_hi (by
    dsimp only [y_hi]; rw [add_sub_cancel_left, abs_of_nonneg (by positivity)])
  rw [Real.dist_eq, abs_lt]
  obtain ⟨hl1, _⟩ := abs_lt.mp herr_lo_1
  obtain ⟨hl2, _⟩ := abs_lt.mp herr_lo_2
  obtain ⟨_, hh1⟩ := abs_lt.mp herr_hi_1
  obtain ⟨_, hh2⟩ := abs_lt.mp herr_hi_2
  constructor <;> linarith

end Papers.arxiv_2412_03164
