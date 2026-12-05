module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Berkovich, Aritram Dhar, "New
   Borwein-type conjectures", arXiv:2407.13788, https://arxiv.org/abs/2407.13788, DOI:
   https://doi.org/10.1080/10586458.2025.2471935. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.BorweinConjectures
public import Papers.arxiv_2407_13788.PackedPoly

/-!
# Kernel Verification of the Maple n = 65 Sign-Pattern Checks

Implements lane-parallel SWAR sign-bit checking (`geomMaskAux`, `swarPosNeg`, `swarCheckMask`,
`swarTestSingleZero`) over the base-`2 ^ B` Kronecker-packed representation from
`Papers.«arxiv-2407.13788».PackedPoly`, evaluates `checkConjecture21At65` and
`checkConjecture22At65` inside Lean's kernel under standard Lean axioms, and deduces the exact
half-degree-reduced sign-pattern statements for `(QSeries.borweinPoly ℤ 65 3) ^ 4` and
`(QSeries.borweinPoly ℤ 65 5) ^ 2`.

## Main declarations

* `Papers.«arxiv-2407.13788».geomMaskAux`, `Papers.«arxiv-2407.13788».swarPosNeg`,
  `Papers.«arxiv-2407.13788».swarCheckMask`, `Papers.«arxiv-2407.13788».swarTestSingleZero`:
  lane-parallel SWAR sign-bit checks.
* `Papers.«arxiv-2407.13788».checkConjecture21At65`,
  `Papers.«arxiv-2407.13788».checkConjecture22At65`: kernel-decidable boolean checks for `n = 65`.
* `Papers.«arxiv-2407.13788».checkConjecture21At65_eq_true`,
  `Papers.«arxiv-2407.13788».checkConjecture22At65_eq_true`: kernel evaluations via `decide`.
* `Papers.«arxiv-2407.13788».conjecture21At_four_65_verified`,
  `Papers.«arxiv-2407.13788».conjecture22At_two_65_verified`: verified bridges to
  `QSeries.borweinPoly`.

## Source correspondence

* `main.tex` (`arXiv:2407.13788`):
  * Section 2 Maple check (`\alpha^{(4)}(65) \cdot 65^2 = 3170`): `checkConjecture21At65`,
    `checkConjecture21At65_eq_true`, `conjecture21At_four_65_verified`.
  * Section 2 Maple check (`\tilde\beta^{(2)}(65) \cdot 65^2 = 4274`): `checkConjecture22At65`,
    `checkConjecture22At65_eq_true`, `conjecture22At_two_65_verified`.
-/

public section

namespace Papers.arxiv_2407_13788

open PaperLib
open scoped Polynomial

section ExecutableSWARCore

/-- Geometric bitmask `∑ i ∈ Finset.range k, 2 ^ (i * step)` computed by doubling in `fuel`
steps. -/
@[expose] def geomMaskAux (step : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | fuel + 1, k =>
    let h := geomMaskAux step fuel (k / 2)
    let even := h + (h <<< ((k / 2) * step))
    if k % 2 = 0 then even else 1 + (even <<< step)

/-- Lane-parallel biased differences `(posBits, negBits)` across `L` `B`-bit lanes: bit `B - 1` of
lane `j` is `1` in `posBits` iff `c_j ≥ 0` and `1` in `negBits` iff `c_j ≤ 0`. -/
@[expose] def swarPosNeg (B L : ℕ) (pn : ℕ × ℕ) : ℕ × ℕ :=
  let allBias := (geomMaskAux B 20 L) <<< (B - 1)
  ((allBias + pn.1) - pn.2, (allBias + pn.2) - pn.1)

/-- Check in parallel that bit `B - 1` is `1` at every lane `r + k * s` (`0 ≤ k < K`). -/
@[expose] def swarCheckMask (B s K r : ℕ) (bits : ℕ) : Bool :=
  let mask := (geomMaskAux (s * B) 20 K) <<< (r * B + (B - 1))
  (bits &&& mask) == mask

/-- Check that bit `B - 1` of lane `j` is `0` in `bits`. -/
@[expose] def swarTestSingleZero (B j : ℕ) (bits : ℕ) : Bool :=
  let bit := 1 <<< (j * B + (B - 1))
  (bits &&& bit) == 0

/-- Complete half-degree SWAR verification of `(borweinPoly ℤ 65 3) ^ 4` (`0 mod 3` nonnegativity,
`2 mod 3` threshold `3170`, and strict sign change between `m = 3170` and `m = 3171`). -/
@[expose] def checkConjecture21At65 : Bool :=
  let B := 576
  let m1 := packedMask B 12676
  let m2 := packedMask B 25351
  let p1 := borweinProdTree B m1 3 5 0 65
  let p2 := sqPacked m2 p1
  let p4 := sqPacked m2 p2
  let pn := swarPosNeg B 25351 p4
  swarCheckMask B 3 8451 0 pn.1 &&
  swarCheckMask B 3 3171 2 pn.1 &&
  swarCheckMask B 3 5279 9515 pn.2 &&
  swarCheckMask B 3 8450 1 pn.2 &&
  swarTestSingleZero B 9512 pn.2 &&
  swarTestSingleZero B 9515 pn.1

/-- Complete half-degree SWAR verification of `(borweinPoly ℤ 65 5) ^ 2` (`0 mod 5` nonnegativity,
`3 mod 5` threshold `4790`, `4 mod 5` threshold `4274`, and strict sign changes). -/
@[expose] def checkConjecture22At65 : Bool :=
  let B := 576
  let m2 := packedMask B 42251
  let q1 := borweinProdTree B m2 5 5 0 65
  let q2 := sqPacked m2 q1
  let pn := swarPosNeg B 42251 q2
  swarCheckMask B 5 8451 0 pn.1 &&
  swarCheckMask B 5 4791 3 pn.1 &&
  swarCheckMask B 5 3659 23958 pn.2 &&
  swarCheckMask B 5 8450 2 pn.2 &&
  swarCheckMask B 5 4275 4 pn.1 &&
  swarCheckMask B 5 4175 21379 pn.2 &&
  swarCheckMask B 5 8450 1 pn.2 &&
  swarTestSingleZero B 23953 pn.2 &&
  swarTestSingleZero B 23958 pn.1 &&
  swarTestSingleZero B 21374 pn.2 &&
  swarTestSingleZero B 21379 pn.1

end ExecutableSWARCore

section SWARSpecs

private lemma geomMaskAux_eq (step : ℕ) :
    ∀ fuel k : ℕ, k < 2 ^ fuel →
      geomMaskAux step fuel k = ∑ i ∈ Finset.range k, 2 ^ (i * step) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by simpa using hk
    simp [geomMaskAux]
  | succ fuel ih =>
    intro k hk
    rcases k with _ | _ | k
    · simp [geomMaskAux]
    · simp [geomMaskAux]
    · set n := k + 2
      have hdiv_lt : n / 2 < 2 ^ fuel := by
        have : n < 2 ^ (fuel + 1) := hk
        rw [pow_succ'] at this
        omega
      have ih' := ih (n / 2) hdiv_lt
      have heven : geomMaskAux step fuel (n / 2) +
          (geomMaskAux step fuel (n / 2) <<< ((n / 2) * step)) =
          ∑ i ∈ Finset.range (2 * (n / 2)), 2 ^ (i * step) := by
        rw [ih', Nat.shiftLeft_eq, Finset.sum_mul]
        have hshift : ∑ i ∈ Finset.range (n / 2), 2 ^ (i * step) * 2 ^ ((n / 2) * step) =
            ∑ i ∈ Finset.Ico (n / 2) (2 * (n / 2)), 2 ^ (i * step) := by
          refine Finset.sum_bij (fun i _ ↦ i + n / 2)
            (fun i hi ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_left _ _,
              by have := Finset.mem_range.mp hi; omega⟩)
            (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
            (fun i hi ↦ ⟨i - n / 2, Finset.mem_range.mpr
              (by have := Finset.mem_Ico.mp hi; omega),
              Nat.sub_add_cancel (Finset.mem_Ico.mp hi).1⟩)
            fun i _ ↦ by rw [← pow_add, ← Nat.add_mul]
        rw [hshift, Finset.sum_range_add_sum_Ico _ (by omega : n / 2 ≤ 2 * (n / 2))]
      have hfun : geomMaskAux step (fuel + 1) n =
          if n % 2 = 0 then
            geomMaskAux step fuel (n / 2) + (geomMaskAux step fuel (n / 2) <<< ((n / 2) * step))
          else
            1 + ((geomMaskAux step fuel (n / 2) +
              (geomMaskAux step fuel (n / 2) <<< ((n / 2) * step))) <<< step) := by
        change geomMaskAux step (fuel + 1) (k + 2) = _
        rfl
      rw [hfun]
      split_ifs with hmod
      · rw [heven, show 2 * (n / 2) = n by omega]
      · rw [heven, Nat.shiftLeft_eq, Finset.sum_mul]
        have hodd : n = 2 * (n / 2) + 1 := by omega
        conv_rhs => rw [hodd, Finset.sum_range_succ']
        simp only [Nat.zero_mul, pow_zero]
        rw [add_comm 1]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Nat.add_mul, one_mul, pow_add]

private lemma testBit_sum_two_pow {step K j : ℕ} (hstep : 1 ≤ step) (hj : j < K) :
    (∑ i ∈ Finset.range K, 2 ^ (i * step)).testBit (j * step) = true := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun i ↦ 2 ^ (i * step)) hj.le
  rw [← hsplit, Finset.sum_eq_sum_Ico_succ_bot hj, ← add_assoc]
  have hlow : (∑ i ∈ Finset.range j, 2 ^ (i * step)) < 2 ^ (j * step) := by
    simpa only [one_mul] using
      sum_mul_pow_lt (B := step) j (fun _ ↦ 1) fun _ _ ↦
        one_lt_pow₀ (by decide) (Nat.ne_of_gt hstep)
  have hhigh : ∑ i ∈ Finset.Ico (j + 1) K, 2 ^ (i * step) =
      2 ^ (j * step) * (2 ^ step *
        ∑ i ∈ Finset.Ico (j + 1) K, 2 ^ ((i - (j + 1)) * step)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : j + 1 ≤ i := (Finset.mem_Ico.mp hi).1
    rw [← pow_add, ← pow_add]
    congr 1
    rw [show step + (i - (j + 1)) * step = (1 + (i - (j + 1))) * step by ring, ← Nat.add_mul]
    congr 1
    omega
  set low := ∑ i ∈ Finset.range j, 2 ^ (i * step)
  set high := ∑ i ∈ Finset.Ico (j + 1) K, 2 ^ ((i - (j + 1)) * step)
  rw [hhigh, show low + 2 ^ (j * step) + 2 ^ (j * step) * (2 ^ step * high) =
      low + 2 ^ (j * step) * (1 + 2 ^ step * high) by ring]
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos (j * step)), Nat.div_eq_of_lt hlow, zero_add]
  have heven : 2 ∣ 2 ^ step * high :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.ne_of_gt hstep)) _
  rcases heven with ⟨q, hq⟩
  rw [hq]
  simp

private lemma testBit_swarPosNeg {B L M : ℕ} (hB : 1 ≤ B) (hL : L < 2 ^ 20)
    (hM : M < 2 ^ (B - 1)) {pn : ℕ × ℕ} (hpn : PackedValid B L pn M) {j : ℕ} (hj : j < L) :
    ((swarPosNeg B L pn).1.testBit (j * B + (B - 1)) = true ↔
        0 ≤ (packedToPoly B L pn).coeff j) ∧
      ((swarPosNeg B L pn).2.testBit (j * B + (B - 1)) = true ↔
        (packedToPoly B L pn).coeff j ≤ 0) := by
  rcases packedValid_iff.mp hpn with ⟨hp1, hp2, hsum⟩
  let a := packedSlot B pn.1
  let b := packedSlot B pn.2
  have ha_lt : ∀ i < L, a i < 2 ^ (B - 1) := fun i hi ↦
    (Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr hi)).trans_lt
      (((Nat.le_add_right _ _).trans hsum).trans_lt hM)
  have hb_lt : ∀ i < L, b i < 2 ^ (B - 1) := fun i hi ↦
    (Finset.single_le_sum (f := b) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr hi)).trans_lt
      (((Nat.le_add_left _ _).trans hsum).trans_lt hM)
  have ha_eq : pn.1 = ∑ i ∈ Finset.range L, a i * 2 ^ (i * B) := eq_sum_packedSlot_of_lt L hp1
  have hb_eq : pn.2 = ∑ i ∈ Finset.range L, b i * 2 ^ (i * B) := eq_sum_packedSlot_of_lt L hp2
  have hbias : ((geomMaskAux B 20 L) <<< (B - 1)) =
      ∑ i ∈ Finset.range L, 2 ^ (B - 1) * 2 ^ (i * B) := by
    rw [geomMaskAux_eq B 20 L hL, Nat.shiftLeft_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.mul_comm _ _
  have h2B : 2 ^ B = 2 ^ (B - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hB]
  let S1 := ∑ i ∈ Finset.range L, (2 ^ (B - 1) + a i - b i) * 2 ^ (i * B)
  let S2 := ∑ i ∈ Finset.range L, (2 ^ (B - 1) + b i - a i) * 2 ^ (i * B)
  have hS1_eq : (swarPosNeg B L pn).1 = S1 := by
    rw [swarPosNeg, hbias]
    dsimp only
    have hadd : S1 + pn.2 = (∑ i ∈ Finset.range L, 2 ^ (B - 1) * 2 ^ (i * B)) + pn.1 := by
      rw [ha_eq, hb_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiL := Finset.mem_range.mp hi
      have hbi := hb_lt i hiL
      rw [← Nat.add_mul, ← Nat.add_mul]
      congr 1
      omega
    exact Nat.sub_eq_of_eq_add hadd.symm
  have hS2_eq : (swarPosNeg B L pn).2 = S2 := by
    rw [swarPosNeg, hbias]
    dsimp only
    have hadd : S2 + pn.1 = (∑ i ∈ Finset.range L, 2 ^ (B - 1) * 2 ^ (i * B)) + pn.2 := by
      rw [ha_eq, hb_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiL := Finset.mem_range.mp hi
      have hai := ha_lt i hiL
      rw [← Nat.add_mul, ← Nat.add_mul]
      congr 1
      omega
    exact Nat.sub_eq_of_eq_add hadd.symm
  have hf1_lt : ∀ i < L, 2 ^ (B - 1) + a i - b i < 2 ^ B := fun i hi ↦ by
    have := ha_lt i hi
    omega
  have hf2_lt : ∀ i < L, 2 ^ (B - 1) + b i - a i < 2 ^ B := fun i hi ↦ by
    have := hb_lt i hi
    omega
  have hslotS1 : packedSlot B S1 j = 2 ^ (B - 1) + a j - b j :=
    packedSlot_sum_mul_pow L (fun i ↦ 2 ^ (B - 1) + a i - b i) hf1_lt hj
  have hslotS2 : packedSlot B S2 j = 2 ^ (B - 1) + b j - a j :=
    packedSlot_sum_mul_pow L (fun i ↦ 2 ^ (B - 1) + b i - a i) hf2_lt hj
  have htb_mod : ∀ x, x.testBit (j * B + (B - 1)) =
      (packedSlot B x j).testBit (B - 1) := fun x ↦ by
    rw [packedSlot_def, Nat.testBit_mod_two_pow,
      decide_eq_true (Nat.sub_lt hB (by decide)), Bool.true_and, Nat.testBit_div_two_pow,
      Nat.add_comm]
  rw [hS1_eq, hS2_eq, htb_mod S1, htb_mod S2, hslotS1, hslotS2, coeff_packedToPoly, ite_eq_left hj]
  have haj := ha_lt j hj
  have hbj := hb_lt j hj
  have hcheck : ∀ u v : ℕ, u < 2 ^ (B - 1) → v < 2 ^ (B - 1) →
      ((2 ^ (B - 1) + u - v).testBit (B - 1) = true ↔ v ≤ u) := fun u v hu hv ↦ by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hlt2 : 2 ^ (B - 1) + u - v < 2 ^ (B - 1) * 2 := by omega
    have hdiv_lt : (2 ^ (B - 1) + u - v) / 2 ^ (B - 1) < 2 :=
      Nat.div_lt_of_lt_mul (by linarith)
    by_cases hvu : v ≤ u
    · have hge : 2 ^ (B - 1) ≤ 2 ^ (B - 1) + u - v := by omega
      have hdiv1 : (2 ^ (B - 1) + u - v) / 2 ^ (B - 1) = 1 :=
        le_antisymm (by omega) ((Nat.le_div_iff_mul_le (Nat.two_pow_pos (B - 1))).mpr
          (by simpa using hge))
      simp [hvu, hdiv1]
    · have hlt1 : 2 ^ (B - 1) + u - v < 2 ^ (B - 1) := by omega
      simp [hvu, Nat.div_eq_of_lt hlt1]
  refine ⟨?_, ?_⟩
  · rw [hcheck (a j) (b j) haj hbj]
    dsimp only [a, b]
    omega
  · rw [hcheck (b j) (a j) hbj haj]
    dsimp only [a, b]
    omega

private lemma swarCheckMask_spec {B L M s K r : ℕ} (hB : 1 ≤ B) (hL : L < 2 ^ 20)
    (hs : 1 ≤ s) (hK : K < 2 ^ 20) (hM : M < 2 ^ (B - 1))
    {pn : ℕ × ℕ} (hpn : PackedValid B L pn M)
    (hbound : ∀ k < K, r + k * s < L) :
    (swarCheckMask B s K r (swarPosNeg B L pn).1 = true →
        ∀ k < K, 0 ≤ (packedToPoly B L pn).coeff (r + k * s)) ∧
      (swarCheckMask B s K r (swarPosNeg B L pn).2 = true →
        ∀ k < K, (packedToPoly B L pn).coeff (r + k * s) ≤ 0) := by
  have hmask_tb : ∀ k < K,
      ((geomMaskAux (s * B) 20 K) <<< (r * B + (B - 1))).testBit
        ((r + k * s) * B + (B - 1)) = true := fun k hk ↦ by
    rw [geomMaskAux_eq (s * B) 20 K hK, Nat.testBit_shiftLeft, Nat.add_mul,
      decide_eq_true (by omega : r * B + (B - 1) ≤ r * B + k * s * B + (B - 1)),
      Bool.true_and]
    have hsub : r * B + k * s * B + (B - 1) - (r * B + (B - 1)) = k * (s * B) := by
      have : k * s * B = k * (s * B) := by ring
      omega
    rw [hsub]
    exact testBit_sum_two_pow (Nat.succ_le_of_lt (Nat.mul_pos hs hB)) hk
  have extract (bits mask t : ℕ) : (bits &&& mask) == mask → mask.testBit t = true →
      bits.testBit t = true := fun hbm hm ↦ by
    have heq : bits &&& mask = mask := beq_iff_eq.mp hbm
    have htb : (bits &&& mask).testBit t = mask.testBit t := congrArg (·.testBit t) heq
    rw [Nat.testBit_and, hm, Bool.and_true] at htb
    exact htb
  refine ⟨fun hchk k hk ↦ ?_, fun hchk k hk ↦ ?_⟩
  · have htb := extract _ _ _ hchk (hmask_tb k hk)
    exact (testBit_swarPosNeg hB hL hM hpn (hbound k hk)).1.mp htb
  · have htb := extract _ _ _ hchk (hmask_tb k hk)
    exact (testBit_swarPosNeg hB hL hM hpn (hbound k hk)).2.mp htb

private lemma swarTestSingleZero_spec {B L M j : ℕ} (hB : 1 ≤ B) (hL : L < 2 ^ 20)
    (hM : M < 2 ^ (B - 1)) {pn : ℕ × ℕ} (hpn : PackedValid B L pn M) (hj : j < L) :
    (swarTestSingleZero B j (swarPosNeg B L pn).2 = true →
        0 < (packedToPoly B L pn).coeff j) ∧
      (swarTestSingleZero B j (swarPosNeg B L pn).1 = true →
        (packedToPoly B L pn).coeff j < 0) := by
  have extract : ∀ bits t, ((bits &&& (1 <<< t)) == 0) = true → bits.testBit t = false := by
    intro bits t h
    have heq : bits &&& (1 <<< t) = 0 := beq_iff_eq.mp h
    have htb : (bits &&& (1 <<< t)).testBit t = false := by rw [heq, Nat.zero_testBit]
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, decide_eq_true le_rfl, Bool.true_and,
      Nat.sub_self] at htb
    simpa using htb
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hf : ((swarPosNeg B L pn).2).testBit (j * B + (B - 1)) = false := extract _ _ h
    by_contra hle
    push Not at hle
    have ht := (testBit_swarPosNeg hB hL hM hpn hj).2.mpr hle
    simp [hf] at ht
  · have hf : ((swarPosNeg B L pn).1).testBit (j * B + (B - 1)) = false := extract _ _ h
    by_contra hge
    push Not at hge
    have ht := (testBit_swarPosNeg hB hL hM hpn hj).1.mpr hge
    simp [hf] at ht

private lemma conjecture21At_four_65_aux (p1 p2 p4 : ℕ × ℕ)
    (hp1_valid : PackedValid 576 12676 p1 (2 ^ 130))
    (hp1_coeff : ∀ j < 12676, (packedToPoly 576 12676 p1).coeff j =
      (QSeries.borweinPoly ℤ 65 3).coeff j)
    (hp2 : p2 = sqPacked (packedMask 576 25351) p1)
    (hp4 : p4 = sqPacked (packedMask 576 25351) p2)
    (hchk : (let pn := swarPosNeg 576 25351 p4
      swarCheckMask 576 3 8451 0 pn.1 &&
      swarCheckMask 576 3 3171 2 pn.1 &&
      swarCheckMask 576 3 5279 9515 pn.2 &&
      swarCheckMask 576 3 8450 1 pn.2 &&
      swarTestSingleZero 576 9512 pn.2 &&
      swarTestSingleZero 576 9515 pn.1) = true) :
    (∀ m : ℕ, 0 ≤ ((QSeries.borweinPoly ℤ 65 3) ^ 4).coeff (3 * m)) ∧
      QSeries.HasSingleNonnegNonposThreshold
        (fun m ↦ ((QSeries.borweinPoly ℤ 65 3) ^ 4).coeff (3 * m + 2)) 3170 ∧
      0 < ((QSeries.borweinPoly ℤ 65 3) ^ 4).coeff (3 * 3170 + 2) ∧
      ((QSeries.borweinPoly ℤ 65 3) ^ 4).coeff (3 * 3171 + 2) < 0 := by
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hc0, hc2pos⟩, hc2neg⟩, hc1neg⟩, hgt⟩, hlt⟩
  have hp1_poly : packedToPoly 576 12676 p1 = QSeries.borweinPoly ℤ 65 3 := by
    ext j
    by_cases hj : j < 12676
    · exact hp1_coeff j hj
    · rw [coeff_packedToPoly, ite_eq_right hj]
      have hdeg : (QSeries.borweinPoly ℤ 65 3).natDegree < j := by
        rw [QSeries.natDegree_borweinPoly_three]
        omega
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt hdeg).symm
  have hp1_lift : PackedValid 576 25351 p1 (2 ^ 130) :=
    packedValid_lift (by decide) hp1_valid
  have hp1_poly_lift : packedToPoly 576 25351 p1 = QSeries.borweinPoly ℤ 65 3 := by
    rw [← hp1_poly]
    ext j
    have hv := packedValid_iff.mp hp1_valid
    exact coeff_packedToPoly_lift (by decide) hv.1 hv.2.1 j
  have hp2_spec : PackedValid 576 25351 p2 (2 ^ 260) ∧
      ∀ j < 25351, (packedToPoly 576 25351 p2).coeff j =
        ((QSeries.borweinPoly ℤ 65 3) ^ 2).coeff j := by
    have hmul_b : 2 ^ 130 * 2 ^ 130 < 2 ^ 576 := by
      rw [← pow_add]
      apply Nat.pow_lt_pow_right <;> decide
    have hm := mulPacked_spec hmul_b hp1_lift hp1_lift
    rw [← sqPacked_eq_mulPacked, ← hp2] at hm
    refine ⟨packedValid_mono hm.1 (by rw [← pow_add]), fun j hj ↦ ?_⟩
    rw [hm.2 j hj, hp1_poly_lift, pow_two]
  have hp4_spec : PackedValid 576 25351 p4 (2 ^ 520) ∧
      ∀ j < 25351, (packedToPoly 576 25351 p4).coeff j =
        ((QSeries.borweinPoly ℤ 65 3) ^ 4).coeff j := by
    have hmul_b : 2 ^ 260 * 2 ^ 260 < 2 ^ 576 := by
      rw [← pow_add]
      apply Nat.pow_lt_pow_right <;> decide
    have hm := mulPacked_spec hmul_b hp2_spec.1 hp2_spec.1
    rw [← sqPacked_eq_mulPacked, ← hp4] at hm
    refine ⟨packedValid_mono hm.1 (by rw [← pow_add]), fun j hj ↦ ?_⟩
    rw [hm.2 j hj, coeff_mul_eq_of_eq_lt hp2_spec.2 hp2_spec.2 j hj,
      show (QSeries.borweinPoly ℤ 65 3) ^ 2 * (QSeries.borweinPoly ℤ 65 3) ^ 2 =
        (QSeries.borweinPoly ℤ 65 3) ^ 4 by ring]
  have hMlt : 2 ^ 520 < 2 ^ (576 - 1) := by
    apply Nat.pow_lt_pow_right <;> decide
  have hLlt : (25351 : ℕ) < 2 ^ 20 := by decide
  have hc0_all := (swarCheckMask_spec (by decide : 1 ≤ 576) hLlt (by decide : 1 ≤ 3)
    (by decide) hMlt hp4_spec.1 (fun k hk ↦ by omega)).1 hc0
  have hc2pos_all := (swarCheckMask_spec (by decide : 1 ≤ 576) hLlt (by decide : 1 ≤ 3)
    (by decide) hMlt hp4_spec.1 (fun k hk ↦ by omega)).1 hc2pos
  have hc2neg_all := (swarCheckMask_spec (by decide : 1 ≤ 576) hLlt (by decide : 1 ≤ 3)
    (by decide) hMlt hp4_spec.1 (fun k hk ↦ by omega)).2 hc2neg
  have hc1neg_all := (swarCheckMask_spec (by decide : 1 ≤ 576) hLlt (by decide : 1 ≤ 3)
    (by decide) hMlt hp4_spec.1 (fun k hk ↦ by omega)).2 hc1neg
  have hgt_pt := (swarTestSingleZero_spec (by decide : 1 ≤ 576) hLlt hMlt hp4_spec.1
    (by decide : 9512 < 25351)).1 hgt
  have hlt_pt := (swarTestSingleZero_spec (by decide : 1 ≤ 576) hLlt hMlt hp4_spec.1
    (by decide : 9515 < 25351)).2 hlt
  have hrec : ((QSeries.borweinPoly ℤ 65 3) ^ 4).IsReciprocalAt 50700 := by
    have h := QSeries.isReciprocalAt_borweinPoly_three_pow ℤ 65 4
    rwa [show 3 * 4 * 65 ^ 2 = 50700 by decide] at h
  have hdeg : ((QSeries.borweinPoly ℤ 65 3) ^ 4).natDegree = 50700 := by
    have h := QSeries.natDegree_borweinPoly_pow ℤ 65 3 4
    rwa [show 4 * (3 * (3 - 1) / 2 * 65 ^ 2) = 50700 by decide] at h
  refine ⟨fun m ↦ ?_, ?_, ?_, ?_⟩
  · by_cases hm : 3 * m < 25351
    · rw [show 3 * m = 0 + m * 3 by omega, ← hp4_spec.2 _ (by omega : 0 + m * 3 < 25351)]
      exact hc0_all m (by omega)
    · by_cases hm2 : 3 * m ≤ 50700
      · rw [hrec.coeff_sub hm2, show 50700 - 3 * m = 0 + (16900 - m) * 3 by omega,
          ← hp4_spec.2 _ (by omega : 0 + (16900 - m) * 3 < 25351)]
        exact hc0_all (16900 - m) (by omega)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ (by omega : 50700 < 3 * m))]
  · rw [QSeries.hasSingleNonnegNonposThreshold_iff]
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · have hm' : m ≤ 3170 := by exact_mod_cast hm
      rw [show 3 * m + 2 = 2 + m * 3 by omega, ← hp4_spec.2 _ (by omega : 2 + m * 3 < 25351)]
      exact hc2pos_all m (by omega)
    · have hm' : 3171 ≤ m := by
        have : (3170 : ℕ) < m := by exact_mod_cast hm
        omega
      by_cases hm2 : 3 * m + 2 < 25351
      · rw [show 3 * m + 2 = 9515 + (m - 3171) * 3 by omega, ← hp4_spec.2 _ (by omega)]
        exact hc2neg_all (m - 3171) (by omega)
      · by_cases hm3 : 3 * m + 2 ≤ 50700
        · rw [hrec.coeff_sub hm3, show 50700 - (3 * m + 2) = 1 + (16899 - m) * 3 by omega,
            ← hp4_spec.2 _ (by omega : 1 + (16899 - m) * 3 < 25351)]
          exact hc1neg_all (16899 - m) (by omega)
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (hdeg.symm ▸ (by omega : 50700 < 3 * m + 2))]
  · rw [← hp4_spec.2 _ (by decide : 3 * 3170 + 2 < 25351)]
    exact hgt_pt
  · rw [← hp4_spec.2 _ (by decide : 3 * 3171 + 2 < 25351)]
    exact hlt_pt

private lemma conjecture22At_two_65_aux (q1 q2 : ℕ × ℕ)
    (hq1_valid : PackedValid 576 42251 q1 (2 ^ 260))
    (hq1_coeff : ∀ j < 42251, (packedToPoly 576 42251 q1).coeff j =
      (QSeries.borweinPoly ℤ 65 5).coeff j)
    (hq2 : q2 = sqPacked (packedMask 576 42251) q1)
    (hchk : (let pn := swarPosNeg 576 42251 q2
      swarCheckMask 576 5 8451 0 pn.1 &&
      swarCheckMask 576 5 4791 3 pn.1 &&
      swarCheckMask 576 5 3659 23958 pn.2 &&
      swarCheckMask 576 5 8450 2 pn.2 &&
      swarCheckMask 576 5 4275 4 pn.1 &&
      swarCheckMask 576 5 4175 21379 pn.2 &&
      swarCheckMask 576 5 8450 1 pn.2 &&
      swarTestSingleZero 576 23953 pn.2 &&
      swarTestSingleZero 576 23958 pn.1 &&
      swarTestSingleZero 576 21374 pn.2 &&
      swarTestSingleZero 576 21379 pn.1) = true) :
    (∀ m : ℕ, 0 ≤ ((QSeries.borweinPoly ℤ 65 5) ^ 2).coeff (5 * m)) ∧
      QSeries.HasSingleNonnegNonposThreshold
        (fun m ↦ ((QSeries.borweinPoly ℤ 65 5) ^ 2).coeff (5 * m + 3)) 4790 ∧
      QSeries.HasSingleNonnegNonposThreshold
        (fun m ↦ ((QSeries.borweinPoly ℤ 65 5) ^ 2).coeff (5 * m + 4)) 4274 ∧
      0 < ((QSeries.borweinPoly ℤ 65 5) ^ 2).coeff (5 * 4790 + 3) ∧
      ((QSeries.borweinPoly ℤ 65 5) ^ 2).coeff (5 * 4791 + 3) < 0 ∧
      0 < ((QSeries.borweinPoly ℤ 65 5) ^ 2).coeff (5 * 4274 + 4) ∧
      ((QSeries.borweinPoly ℤ 65 5) ^ 2).coeff (5 * 4275 + 4) < 0 := by
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc0, hc3pos⟩, hc3neg⟩, hc2neg⟩, hc4pos⟩, hc4neg⟩, hc1neg⟩,
      h3gt⟩, h3lt⟩, h4gt⟩, h4lt⟩
  have hq1_poly : packedToPoly 576 42251 q1 = QSeries.borweinPoly ℤ 65 5 := by
    ext j
    by_cases hj : j < 42251
    · exact hq1_coeff j hj
    · rw [coeff_packedToPoly, ite_eq_right hj]
      have hdeg : (QSeries.borweinPoly ℤ 65 5).natDegree < j := by
        rw [QSeries.natDegree_borweinPoly_five]
        omega
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt hdeg).symm
  have hq2_spec : PackedValid 576 42251 q2 (2 ^ 520) ∧
      ∀ j < 42251, (packedToPoly 576 42251 q2).coeff j =
        ((QSeries.borweinPoly ℤ 65 5) ^ 2).coeff j := by
    have hmul_b : 2 ^ 260 * 2 ^ 260 < 2 ^ 576 := by
      rw [← pow_add]
      apply Nat.pow_lt_pow_right <;> decide
    have hm := mulPacked_spec hmul_b hq1_valid hq1_valid
    rw [← sqPacked_eq_mulPacked, ← hq2] at hm
    refine ⟨packedValid_mono hm.1 (by rw [← pow_add]), fun j hj ↦ ?_⟩
    rw [hm.2 j hj, hq1_poly, pow_two]
  have hMlt : 2 ^ 520 < 2 ^ (576 - 1) := by
    apply Nat.pow_lt_pow_right <;> decide
  have hLlt : (42251 : ℕ) < 2 ^ 20 := by decide
  have hc0_all := (swarCheckMask_spec (by decide : 1 ≤ 576) hLlt (by decide : 1 ≤ 5)
    (by decide) hMlt hq2_spec.1 (fun k hk ↦ by omega)).1 hc0
  have hc3pos_all := (swarCheckMask_spec (by decide : 1 ≤ 576) hLlt (by decide : 1 ≤ 5)
    (by decide) hMlt hq2_spec.1 (fun k hk ↦ by omega)).1 hc3pos
  have hc3neg_all := (swarCheckMask_spec (by decide : 1 ≤ 576) hLlt (by decide : 1 ≤ 5)
    (by decide) hMlt hq2_spec.1 (fun k hk ↦ by omega)).2 hc3neg
  have hc2neg_all := (swarCheckMask_spec (by decide : 1 ≤ 576) hLlt (by decide : 1 ≤ 5)
    (by decide) hMlt hq2_spec.1 (fun k hk ↦ by omega)).2 hc2neg
  have hc4pos_all := (swarCheckMask_spec (by decide : 1 ≤ 576) hLlt (by decide : 1 ≤ 5)
    (by decide) hMlt hq2_spec.1 (fun k hk ↦ by omega)).1 hc4pos
  have hc4neg_all := (swarCheckMask_spec (by decide : 1 ≤ 576) hLlt (by decide : 1 ≤ 5)
    (by decide) hMlt hq2_spec.1 (fun k hk ↦ by omega)).2 hc4neg
  have hc1neg_all := (swarCheckMask_spec (by decide : 1 ≤ 576) hLlt (by decide : 1 ≤ 5)
    (by decide) hMlt hq2_spec.1 (fun k hk ↦ by omega)).2 hc1neg
  have h3gt_pt := (swarTestSingleZero_spec (by decide : 1 ≤ 576) hLlt hMlt hq2_spec.1
    (by decide : 23953 < 42251)).1 h3gt
  have h3lt_pt := (swarTestSingleZero_spec (by decide : 1 ≤ 576) hLlt hMlt hq2_spec.1
    (by decide : 23958 < 42251)).2 h3lt
  have h4gt_pt := (swarTestSingleZero_spec (by decide : 1 ≤ 576) hLlt hMlt hq2_spec.1
    (by decide : 21374 < 42251)).1 h4gt
  have h4lt_pt := (swarTestSingleZero_spec (by decide : 1 ≤ 576) hLlt hMlt hq2_spec.1
    (by decide : 21379 < 42251)).2 h4lt
  have hrec : ((QSeries.borweinPoly ℤ 65 5) ^ 2).IsReciprocalAt 84500 := by
    have h := QSeries.isReciprocalAt_borweinPoly_five_pow ℤ 65 2
    rwa [show 10 * 2 * 65 ^ 2 = 84500 by decide] at h
  have hdeg : ((QSeries.borweinPoly ℤ 65 5) ^ 2).natDegree = 84500 := by
    have h := QSeries.natDegree_borweinPoly_pow ℤ 65 5 2
    rwa [show 2 * (5 * (5 - 1) / 2 * 65 ^ 2) = 84500 by decide] at h
  refine ⟨fun m ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hm : 5 * m < 42251
    · rw [show 5 * m = 0 + m * 5 by omega, ← hq2_spec.2 _ (by omega : 0 + m * 5 < 42251)]
      exact hc0_all m (by omega)
    · by_cases hm2 : 5 * m ≤ 84500
      · rw [hrec.coeff_sub hm2, show 84500 - 5 * m = 0 + (16900 - m) * 5 by omega,
          ← hq2_spec.2 _ (by omega : 0 + (16900 - m) * 5 < 42251)]
        exact hc0_all (16900 - m) (by omega)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ (by omega : 84500 < 5 * m))]
  · rw [QSeries.hasSingleNonnegNonposThreshold_iff]
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · have hm' : m ≤ 4790 := by exact_mod_cast hm
      rw [show 5 * m + 3 = 3 + m * 5 by omega, ← hq2_spec.2 _ (by omega : 3 + m * 5 < 42251)]
      exact hc3pos_all m (by omega)
    · have hm' : 4791 ≤ m := by
        have : (4790 : ℕ) < m := by exact_mod_cast hm
        omega
      by_cases hm2 : 5 * m + 3 < 42251
      · rw [show 5 * m + 3 = 23958 + (m - 4791) * 5 by omega, ← hq2_spec.2 _ (by omega)]
        exact hc3neg_all (m - 4791) (by omega)
      · by_cases hm3 : 5 * m + 3 ≤ 84500
        · rw [hrec.coeff_sub hm3, show 84500 - (5 * m + 3) = 2 + (16899 - m) * 5 by omega,
            ← hq2_spec.2 _ (by omega : 2 + (16899 - m) * 5 < 42251)]
          exact hc2neg_all (16899 - m) (by omega)
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (hdeg.symm ▸ (by omega : 84500 < 5 * m + 3))]
  · rw [QSeries.hasSingleNonnegNonposThreshold_iff]
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · have hm' : m ≤ 4274 := by exact_mod_cast hm
      rw [show 5 * m + 4 = 4 + m * 5 by omega, ← hq2_spec.2 _ (by omega : 4 + m * 5 < 42251)]
      exact hc4pos_all m (by omega)
    · have hm' : 4275 ≤ m := by
        have : (4274 : ℕ) < m := by exact_mod_cast hm
        omega
      by_cases hm2 : 5 * m + 4 < 42251
      · rw [show 5 * m + 4 = 21379 + (m - 4275) * 5 by omega, ← hq2_spec.2 _ (by omega)]
        exact hc4neg_all (m - 4275) (by omega)
      · by_cases hm3 : 5 * m + 4 ≤ 84500
        · rw [hrec.coeff_sub hm3, show 84500 - (5 * m + 4) = 1 + (16899 - m) * 5 by omega,
            ← hq2_spec.2 _ (by omega : 1 + (16899 - m) * 5 < 42251)]
          exact hc1neg_all (16899 - m) (by omega)
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (hdeg.symm ▸ (by omega : 84500 < 5 * m + 4))]
  · rw [← hq2_spec.2 _ (by decide : 5 * 4790 + 3 < 42251)]
    exact h3gt_pt
  · rw [← hq2_spec.2 _ (by decide : 5 * 4791 + 3 < 42251)]
    exact h3lt_pt
  · rw [← hq2_spec.2 _ (by decide : 5 * 4274 + 4 < 42251)]
    exact h4gt_pt
  · rw [← hq2_spec.2 _ (by decide : 5 * 4275 + 4 < 42251)]
    exact h4lt_pt

/-- Kernel evaluation of `checkConjecture21At65 = true` via `decide` under standard Lean axioms. -/
theorem checkConjecture21At65_eq_true : checkConjecture21At65 = true := by
  decide

/-- Kernel evaluation of `checkConjecture22At65 = true` via `decide` under standard Lean axioms. -/
theorem checkConjecture22At65_eq_true : checkConjecture22At65 = true := by
  decide

/-- Verified `n = 65, i = 4` theorem deduced from `checkConjecture21At65 = true`: `0 mod 3`
nonnegativity, `2 mod 3` threshold `3170`, and strict sign change between `m = 3170` and
`m = 3171`. -/
theorem conjecture21At_four_65_verified (hchk : checkConjecture21At65 = true) :
    (∀ m : ℕ, 0 ≤ ((QSeries.borweinPoly ℤ 65 3) ^ 4).coeff (3 * m)) ∧
      QSeries.HasSingleNonnegNonposThreshold
        (fun m ↦ ((QSeries.borweinPoly ℤ 65 3) ^ 4).coeff (3 * m + 2)) 3170 ∧
      0 < ((QSeries.borweinPoly ℤ 65 3) ^ 4).coeff (3 * 3170 + 2) ∧
      ((QSeries.borweinPoly ℤ 65 3) ^ 4).coeff (3 * 3171 + 2) < 0 := by
  have hbound : 2 ^ ((65 - 0) * (3 - 1)) < 2 ^ 576 := by
    apply Nat.pow_lt_pow_right <;> decide
  have hspec := borweinProdTree_spec (B := 576) (L := 12676) (k := 3)
    (by decide) (by decide) (by decide) 5 0 65 (by decide) hbound
  rw [show (65 - 0) * (3 - 1) = 130 by decide] at hspec
  refine conjecture21At_four_65_aux
    (borweinProdTree 576 (packedMask 576 12676) 3 5 0 65)
    (sqPacked (packedMask 576 25351) (borweinProdTree 576 (packedMask 576 12676) 3 5 0 65))
    (sqPacked (packedMask 576 25351)
      (sqPacked (packedMask 576 25351) (borweinProdTree 576 (packedMask 576 12676) 3 5 0 65)))
    hspec.1 (fun j hj ↦ ?_) rfl rfl hchk
  rw [hspec.2 j hj, QSeries.borweinPoly_eq_prod_range, Nat.Ico_zero_eq_range]

/-- Verified `n = 65, i = 2` theorem deduced from `checkConjecture22At65 = true`: `0 mod 5`
nonnegativity, `3 mod 5` threshold `4790`, `4 mod 5` threshold `4274`, and strict sign changes at
both thresholds. -/
theorem conjecture22At_two_65_verified (hchk : checkConjecture22At65 = true) :
    (∀ m : ℕ, 0 ≤ ((QSeries.borweinPoly ℤ 65 5) ^ 2).coeff (5 * m)) ∧
      QSeries.HasSingleNonnegNonposThreshold
        (fun m ↦ ((QSeries.borweinPoly ℤ 65 5) ^ 2).coeff (5 * m + 3)) 4790 ∧
      QSeries.HasSingleNonnegNonposThreshold
        (fun m ↦ ((QSeries.borweinPoly ℤ 65 5) ^ 2).coeff (5 * m + 4)) 4274 ∧
      0 < ((QSeries.borweinPoly ℤ 65 5) ^ 2).coeff (5 * 4790 + 3) ∧
      ((QSeries.borweinPoly ℤ 65 5) ^ 2).coeff (5 * 4791 + 3) < 0 ∧
      0 < ((QSeries.borweinPoly ℤ 65 5) ^ 2).coeff (5 * 4274 + 4) ∧
      ((QSeries.borweinPoly ℤ 65 5) ^ 2).coeff (5 * 4275 + 4) < 0 := by
  have hbound : 2 ^ ((65 - 0) * (5 - 1)) < 2 ^ 576 := by
    apply Nat.pow_lt_pow_right <;> decide
  have hspec := borweinProdTree_spec (B := 576) (L := 42251) (k := 5)
    (by decide) (by decide) (by decide) 5 0 65 (by decide) hbound
  rw [show (65 - 0) * (5 - 1) = 260 by decide] at hspec
  refine conjecture22At_two_65_aux
    (borweinProdTree 576 (packedMask 576 42251) 5 5 0 65)
    (sqPacked (packedMask 576 42251) (borweinProdTree 576 (packedMask 576 42251) 5 5 0 65))
    hspec.1 (fun j hj ↦ ?_) rfl hchk
  rw [hspec.2 j hj, QSeries.borweinPoly_eq_prod_range, Nat.Ico_zero_eq_range]

end SWARSpecs

end Papers.arxiv_2407_13788
