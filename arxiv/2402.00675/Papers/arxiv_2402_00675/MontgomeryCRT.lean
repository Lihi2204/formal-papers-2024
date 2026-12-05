module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangwu Xu, Yanze Yang, Yiran Jia, "A CRT
   Framework for Montgomery-Type Modular Reduction", arXiv:2402.00675,
   https://arxiv.org/abs/2402.00675. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2402_00675.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CRT Treatment of Montgomery-Type Modular Reduction (`arXiv:2402.00675`, Sections 2.2 & 3)

This module formalizes the unified CRT analysis of Montgomery-type modular reduction algorithms
from Sections 2.2 and 3 of `arXiv:2402.00675`:

* **Classical Montgomery Reduction** (Algorithm 2.3 `\label{alg-mont}`, `main.tex:302-319`;
  Proposition 3.2 `\label{Mont_correct}`, `main.tex:613-630`):
  - `montgomeryRawStep_crt`, `montgomeryRawStep_lt`, `montgomeryRawStep_pos`: CRT divisibility,
    congruence, and range `(0, 2p)`.
  - `montgomeryRedcLiteral_counterexample`: shows that the strict guard `t > p` in Algorithm 2.3
    (`main.tex:312`) returns `p` rather than `0` when `p ∣ T` (concrete counterexample
    `p = 3, R = 4, T = 3`).
  - `montgomeryRedc_correct` & `montgomeryRedc_mul_montgomeryRep`: sharp repair using `t ≥ p`
    returning the canonical residue in `[0, p)` and preserving Montgomery representations.
* **Signed-Montgomery Reduction** (Algorithm 2.4 `\label{alg-seiler}`, `main.tex:338-353`;
  Proposition 3.3 `\label{Seiler_correct}`, `main.tex:634-678`):
  - `signedMontgomeryRedc` and `seiler_correct`.
* **Plantard Reduction** (Algorithm 2.5 `\label{alg-Plan}`, `main.tex:362-378`):
  - `plantard_crt_quotient_spec`: shared CRT floor identity under `W * T + 2 ^ n * p < 2 ^ (2 * n)`.
  - `plantardRedc` and `plantardRedc_correct` (using `Real.goldenRatio`).
* **Signed Plantard Reduction Analysis & Example 3.1** (Algorithm 2.6 `\label{alg-SignedPlantard}`,
  `main.tex:402-415`; Section 3.3, `main.tex:680-764`):
  - `signedPlantardExact_crt_spec`: proves `K = (h * p - A) / R = A * (-R⁻¹) mod± p` with
    `-p / 2 < K < p / 2`.
  - `signedPlantard_counterexample_signedFloor` and `signedPlantard_counterexample_floor`:
    verifies Example 3.1 (`n = 6, p = 31, α = 0, W = 19, T = -5`) under both `⌊·⌋_s` and `⌊·⌋`.
-/

public section

namespace Papers.arxiv_2402_00675

private theorem coprime_pow_two_of_odd {p : ℕ} (hp : Odd p) (k : ℕ) : p.Coprime (2 ^ k) :=
  (Nat.coprime_two_right.mpr hp).pow_right k

/-! ### Classical Montgomery Reduction (Algorithm 2.3 & Proposition 3.2) -/

/-- Montgomery representation `ǎ = a * R mod p` (`main.tex:294`). -/
@[expose] def montgomeryRep (p R a : ℕ) : ℕ :=
  (a * R) % p

/-- Precomputed Montgomery parameter `k = R - p⁻¹ mod R` (`main.tex:299`). -/
@[expose] def montgomeryParam (p R : ℕ) : ℕ :=
  R - modInv p R

/-- Raw Montgomery quotient step `t = (T + ((T mod R) * k mod R) * p) / R` (`main.tex:310-311`). -/
@[expose] def montgomeryRawStep (p R T : ℕ) : ℕ :=
  (T + ((T % R) * montgomeryParam p R % R) * p) / R

/-- Commuted-factor form of `montgomeryRawStep`, matching `(T + (k * (T mod R) mod R) * p) / R`
used in Scott's butterfly (`main.tex:528-529`). -/
theorem montgomeryRawStep_eq_of_comm (p R T : ℕ) :
    (T + (montgomeryParam p R * (T % R) % R) * p) / R = montgomeryRawStep p R T := by
  unfold montgomeryRawStep
  rw [mul_comm (montgomeryParam p R)]

/-- Literal **Algorithm 2.3** (`\label{alg-mont}`, `main.tex:302-319`), with the strict conditional
branch `if t > p then t - p else t` at `main.tex:312`. -/
@[expose] def montgomeryRedcLiteral (p R T : ℕ) : ℕ :=
  let t := montgomeryRawStep p R T
  if t > p then t - p else t

/-- Repaired **Algorithm 2.3**, using the standard `if t ≥ p then t - p else t`
subtraction so that outputs always lie in `[0, p)`. -/
@[expose] def montgomeryRedc (p R T : ℕ) : ℕ :=
  let t := montgomeryRawStep p R T
  if t ≥ p then t - p else t

/-- Core CRT divisibility and exact-quotient identity for **Proposition 3.2**
(`\label{Mont_correct}`, `main.tex:616-629`): `T + m * p` is divisible by `R` and equals `R * t`
with `t ≡ T * R⁻¹ [MOD p]`. -/
theorem montgomeryRawStep_crt {p R : ℕ} (hp : 1 < p) (hR : 1 < R) (hcop : p.Coprime R) (T : ℕ) :
    let m := (T % R) * montgomeryParam p R % R
    R ∣ T + m * p ∧ montgomeryRawStep p R T ≡ T * modInv R p [MOD p] := by
  intro m
  have hpinv_lt : modInv p R < R := modInv_lt (by omega)
  have hq : (modInv p R : ℤ) * (p : ℤ) + (modInv R p : ℤ) * (R : ℤ) = 1 + (p : ℤ) * (R : ℤ) :=
    qin_identity_int hp hR hcop
  have hk_cast : (montgomeryParam p R : ℤ) = (R : ℤ) - (modInv p R : ℤ) := by
    unfold montgomeryParam
    exact_mod_cast Nat.cast_sub hpinv_lt.le
  -- Step 1: Derive `T * R⁻¹ * R = T + T * k * p` from Qin's identity (`main.tex:618-622`).
  have hstep1 : (T : ℤ) * (modInv R p : ℤ) * (R : ℤ) =
      (T : ℤ) + (T : ℤ) * (montgomeryParam p R : ℤ) * (p : ℤ) := by
    rw [hk_cast]
    have hscaled : (T : ℤ) * ((modInv p R : ℤ) * (p : ℤ) + (modInv R p : ℤ) * (R : ℤ)) =
        (T : ℤ) * (1 + (p : ℤ) * (R : ℤ)) := congrArg ((T : ℤ) * ·) hq
    linarith
  -- Step 2: Reduce `T * k` to `m = (T % R) * k % R` modulo `R` (`main.tex:622-623`).
  have hm_mod : (m : ℤ) ≡ (T : ℤ) * (montgomeryParam p R : ℤ) [ZMOD (R : ℤ)] := by
    have h1 : ((T % R) * montgomeryParam p R % R : ℕ) ≡ (T % R) * montgomeryParam p R [MOD R] :=
      Nat.mod_modEq _ R
    have h2 : (T % R) * montgomeryParam p R ≡ T * montgomeryParam p R [MOD R] :=
      (Nat.mod_modEq T R).mul_right (montgomeryParam p R)
    exact_mod_cast h1.trans h2
  obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp hm_mod
  have hmain : (T : ℤ) * (modInv R p : ℤ) * (R : ℤ) =
      ((T : ℤ) + (m : ℤ) * (p : ℤ)) + a * (R : ℤ) * (p : ℤ) := by
    have hsub : (T : ℤ) * (montgomeryParam p R : ℤ) = (m : ℤ) + (R : ℤ) * a := by linarith
    rw [hstep1, hsub]
    ring
  -- Step 3: Deduce divisibility by `R` and the congruence modulo `p` (`main.tex:625-629`).
  have hdvd_int : (R : ℤ) ∣ ((T : ℤ) + (m : ℤ) * (p : ℤ)) := by
    refine ⟨(T : ℤ) * (modInv R p : ℤ) - a * (p : ℤ), ?_⟩
    linarith
  have hdvd : R ∣ T + m * p := by exact_mod_cast hdvd_int
  refine ⟨hdvd, ?_⟩
  have hmul_div : R * montgomeryRawStep p R T = T + m * p :=
    Nat.mul_div_cancel' hdvd
  have hmul_div_z : (R : ℤ) * (montgomeryRawStep p R T : ℤ) = (T : ℤ) + (m : ℤ) * (p : ℤ) := by
    exact_mod_cast hmul_div
  have hR_ne : (R : ℤ) ≠ 0 := by omega
  have hquot : (montgomeryRawStep p R T : ℤ) = (T : ℤ) * (modInv R p : ℤ) - a * (p : ℤ) := by
    apply mul_left_cancel₀ hR_ne
    linarith
  have hmod_z : (montgomeryRawStep p R T : ℤ) ≡ (T : ℤ) * (modInv R p : ℤ) [ZMOD (p : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨a, by linarith⟩
  exact_mod_cast hmod_z

/-- Upper bound `montgomeryRawStep p R T < 2 * p` whenever `T < R * p` (`main.tex:593, 631`). -/
theorem montgomeryRawStep_lt {p R T : ℕ} (hR : 0 < R) (hT : T < R * p) :
    montgomeryRawStep p R T < 2 * p := by
  unfold montgomeryRawStep
  have hm : (T % R) * montgomeryParam p R % R < R := Nat.mod_lt _ hR
  have hsum : T + ((T % R) * montgomeryParam p R % R) * p < R * (2 * p) := by
    have h1 : ((T % R) * montgomeryParam p R % R) * p ≤ (R - 1) * p :=
      Nat.mul_le_mul_right p (Nat.le_sub_one_of_lt hm)
    have h2 : (R - 1) * p + p = R * p := by
      cases R with
      | zero => omega
      | succ k => simp [Nat.succ_mul]
    nlinarith
  exact (Nat.div_lt_iff_lt_mul hR).mpr (by simpa [mul_comm] using hsum)

/-- Positivity `0 < montgomeryRawStep p R T` when `0 < T` and `R ∣ T + m * p` (`main.tex:593`). -/
theorem montgomeryRawStep_pos {p R T : ℕ} (hp : 1 < p) (hR : 1 < R) (hcop : p.Coprime R)
    (hT : 0 < T) : 0 < montgomeryRawStep p R T := by
  have hdvd := (montgomeryRawStep_crt hp hR hcop T).1
  have hmul : R * montgomeryRawStep p R T =
      T + ((T % R) * montgomeryParam p R % R) * p := Nat.mul_div_cancel' hdvd
  by_contra h0
  have hzero : montgomeryRawStep p R T = 0 := by omega
  rw [hzero, mul_zero] at hmul
  omega

/-- Weak correctness of literal **Algorithm 2.3** (`\label{alg-mont}`, `main.tex:302-319`,
Proposition 3.2 `\label{Mont_correct}`): with the literal guard `if t > p`, the output satisfies
`r ≡ T * R⁻¹ [MOD p]` and `0 < r ≤ p`. -/
theorem montgomeryRedcLiteral_correct_weak {p n T : ℕ} (hp_odd : Odd p) (hp : 1 < p)
    (hR : p < 2 ^ n) (hT_pos : 0 < T) (hT_lt : T < p ^ 2) :
    montgomeryRedcLiteral p (2 ^ n) T ≡ T * modInv (2 ^ n) p [MOD p] ∧
      0 < montgomeryRedcLiteral p (2 ^ n) T ∧ montgomeryRedcLiteral p (2 ^ n) T ≤ p := by
  have hcop : p.Coprime (2 ^ n) := coprime_pow_two_of_odd hp_odd n
  have hR1 : 1 < 2 ^ n := by omega
  have hmod := (montgomeryRawStep_crt hp hR1 hcop T).2
  have hlt : montgomeryRawStep p (2 ^ n) T < 2 * p :=
    montgomeryRawStep_lt (by omega) (by nlinarith)
  have hpos : 0 < montgomeryRawStep p (2 ^ n) T := montgomeryRawStep_pos hp hR1 hcop hT_pos
  dsimp only [montgomeryRedcLiteral]
  split_ifs with hgt
  · refine ⟨?_, by omega, by omega⟩
    have hsub : montgomeryRawStep p (2 ^ n) T - p + p = montgomeryRawStep p (2 ^ n) T := by omega
    have h1 : montgomeryRawStep p (2 ^ n) T - p ≡ montgomeryRawStep p (2 ^ n) T [MOD p] := by
      have : montgomeryRawStep p (2 ^ n) T - p ≡ montgomeryRawStep p (2 ^ n) T - p + p [MOD p] :=
        Nat.add_modEq_right.symm
      rwa [hsub] at this
    exact h1.trans hmod
  · exact ⟨hmod, hpos, by omega⟩

/-- Counterexample showing that the literal strict branch `if t > p` in **Algorithm 2.3**
(`main.tex:312`) fails to reduce to `[0, p)` when `p ∣ T`: for `p = 3`, `R = 2^2 = 4`, `T = 3`,
all `Require` hypotheses hold yet `montgomeryRedcLiteral 3 4 3 = 3 = p`. -/
theorem montgomeryRedcLiteral_counterexample :
    Odd 3 ∧ 1 < 3 ∧ 3 < 2 ^ 2 ∧ 0 < 3 ∧ 3 < 3 ^ 2 ∧
      montgomeryRedcLiteral 3 (2 ^ 2) 3 = 3 := by
  have hinv : modInv 3 4 = 3 :=
    modInv_eq_of_mul_modEq (by decide) (by decide) (by decide) (by decide)
  have hraw : montgomeryRawStep 3 4 3 = 3 := by
    dsimp only [montgomeryRawStep, montgomeryParam]
    rw [hinv]
  refine ⟨⟨1, rfl⟩, by decide, by decide, by decide, by decide, ?_⟩
  dsimp only [montgomeryRedcLiteral]
  rw [show 2 ^ 2 = 4 by rfl, hraw]
  decide

/-- Repaired **Proposition 3.2** (`\label{Mont_correct}`, `main.tex:613-630`) for arbitrary coprime
`p, R > 1` and `T < R * p`: using `if t ≥ p then t - p else t`, `montgomeryRedc p R T` satisfies
`r ≡ T * R⁻¹ [MOD p]` and `r < p`. -/
theorem montgomeryRedc_correct {p R T : ℕ} (hp : 1 < p) (hR : 1 < R) (hcop : p.Coprime R)
    (hT : T < R * p) :
    montgomeryRedc p R T ≡ T * modInv R p [MOD p] ∧ montgomeryRedc p R T < p := by
  have hmod := (montgomeryRawStep_crt hp hR hcop T).2
  have hlt : montgomeryRawStep p R T < 2 * p := montgomeryRawStep_lt (by omega) hT
  dsimp only [montgomeryRedc]
  split_ifs with hge
  · refine ⟨?_, by omega⟩
    have hsub : montgomeryRawStep p R T - p + p = montgomeryRawStep p R T := by omega
    have h1 : montgomeryRawStep p R T - p ≡ montgomeryRawStep p R T [MOD p] := by
      have : montgomeryRawStep p R T - p ≡ montgomeryRawStep p R T - p + p [MOD p] :=
        Nat.add_modEq_right.symm
      rwa [hsub] at this
    exact h1.trans hmod
  · exact ⟨hmod, by omega⟩

/-- Repaired **Proposition 3.2** specialized to **Algorithm 2.3**'s exact hypotheses:
odd `p > 1`, `R = 2 ^ n > p`, and `0 < T < p ^ 2`. -/
theorem montgomeryRedc_pow_two_correct {p n T : ℕ} (hp_odd : Odd p) (hp : 1 < p)
    (hR : p < 2 ^ n) (hT : T < p ^ 2) :
    montgomeryRedc p (2 ^ n) T ≡ T * modInv (2 ^ n) p [MOD p] ∧
      montgomeryRedc p (2 ^ n) T < p :=
  montgomeryRedc_correct hp (by omega) (coprime_pow_two_of_odd hp_odd n) (by nlinarith)

/-- Canonical remainder form: `montgomeryRedc p R T = (T * modInv R p) % p` for `T < R * p`. -/
theorem montgomeryRedc_eq_mod {p R T : ℕ} (hp : 1 < p) (hR : 1 < R) (hcop : p.Coprime R)
    (hT : T < R * p) : montgomeryRedc p R T = (T * modInv R p) % p := by
  obtain ⟨hmod, hlt⟩ := montgomeryRedc_correct hp hR hcop hT
  exact (Nat.mod_eq_of_lt hlt).symm.trans hmod

/-- Multiplicative closure of Montgomery representation (`main.tex:296-297`):
reducing the product of two Montgomery representations yields the Montgomery representation of
their product. -/
theorem montgomeryRedc_mul_montgomeryRep {p R : ℕ} (hp : 1 < p) (hR : p < R) (hcop : p.Coprime R)
    (a b : ℕ) :
    montgomeryRedc p R (montgomeryRep p R a * montgomeryRep p R b) =
      montgomeryRep p R (a * b) := by
  have ha : montgomeryRep p R a < p := Nat.mod_lt _ (by omega)
  have hb : montgomeryRep p R b < p := Nat.mod_lt _ (by omega)
  have hT : montgomeryRep p R a * montgomeryRep p R b < R * p := by nlinarith
  rw [montgomeryRedc_eq_mod hp (by omega) hcop hT]
  unfold montgomeryRep
  have h1 : (a * R) % p * ((b * R) % p) * modInv R p ≡ a * R * (b * R) * modInv R p [MOD p] :=
    ((Nat.mod_modEq (a * R) p).mul (Nat.mod_modEq (b * R) p)).mul_right (modInv R p)
  have h2 : a * R * (b * R) * modInv R p = a * b * R * (R * modInv R p) := by ring
  rw [h2] at h1
  have h3 : a * b * R * (R * modInv R p) ≡ a * b * R * 1 [MOD p] :=
    (mul_modInv_modEq hcop.symm).mul_left (a * b * R)
  have h4 : (a * R) % p * ((b * R) % p) * modInv R p ≡ a * b * R [MOD p] := by
    simpa [mul_one] using h1.trans h3
  exact h4

/-! ### Signed-Montgomery Reduction (Algorithm 2.4 & Proposition 3.3) -/

/-- **Algorithm 2.4** (`\label{alg-seiler}`, `main.tex:338-353`): Seiler's Signed-Montgomery
Reduction. Given `A = a₁ * β + a₀` with `0 ≤ a₀ < β`, computes
`m = a₀ * p⁻¹ mod± β` and returns `a₁ - ⌊m * p / β⌋`. -/
@[expose] def signedMontgomeryRedc (p β : ℕ) (A : ℤ) : ℤ :=
  let a₁ := A / (β : ℤ)
  let a₀ := A % (β : ℤ)
  let m := signedMod (a₀ * (modInv p β : ℤ)) β
  a₁ - (m * (p : ℤ)) / (β : ℤ)

/-- Divisibility remark (`main.tex:652, 678`): `β ∣ (a₀ - m * p)` and `β ∣ (A - m * p)`, where
`a₀ = A % β` and `m = a₀ * p⁻¹ mod± β`. -/
theorem signedMontgomery_dvd {p β : ℕ} (hcop : p.Coprime β) (A : ℤ) :
    let a₀ := A % (β : ℤ)
    let m := signedMod (a₀ * (modInv p β : ℤ)) β
    (β : ℤ) ∣ (a₀ - m * (p : ℤ)) ∧ (β : ℤ) ∣ (A - m * (p : ℤ)) := by
  intro a₀ m
  have hm_mod : m ≡ a₀ * (modInv p β : ℤ) [ZMOD (β : ℤ)] := signedMod_modEq _ β
  have hmp : m * (p : ℤ) ≡ a₀ * ((modInv p β : ℤ) * (p : ℤ)) [ZMOD (β : ℤ)] := by
    simpa [mul_assoc] using hm_mod.mul_right (p : ℤ)
  have hinv : a₀ * ((modInv p β : ℤ) * (p : ℤ)) ≡ a₀ * 1 [ZMOD (β : ℤ)] :=
    (modInv_mul_modEq_int hcop).mul_left a₀
  have hmod_a0 : m * (p : ℤ) ≡ a₀ [ZMOD (β : ℤ)] := by simpa [mul_one] using hmp.trans hinv
  have hdvd_a0 : (β : ℤ) ∣ (a₀ - m * (p : ℤ)) := Int.modEq_iff_dvd.mp hmod_a0
  have hmod_A : m * (p : ℤ) ≡ A [ZMOD (β : ℤ)] := hmod_a0.trans (Int.mod_modEq A β)
  exact ⟨hdvd_a0, Int.modEq_iff_dvd.mp hmod_A⟩

/-- Exact quotient identity (`main.tex:656-662`):
`signedMontgomeryRedc p β A = (A - m * p) / β` (and `a₀ = (m * p) % β`). -/
theorem signedMontgomery_eq_exact_div {p β : ℕ} (hβ : 0 < β) (hcop : p.Coprime β) (A : ℤ) :
    let a₀ := A % (β : ℤ)
    let m := signedMod (a₀ * (modInv p β : ℤ)) β
    signedMontgomeryRedc p β A = (A - m * (p : ℤ)) / (β : ℤ) := by
  intro a₀ m
  have hβz : (0 : ℤ) < (β : ℤ) := by exact_mod_cast hβ
  have hdvd_a0 := (signedMontgomery_dvd hcop A).1
  have hmod_eq : (m * (p : ℤ)) % (β : ℤ) = a₀ := by
    have hmeq : m * (p : ℤ) ≡ a₀ [ZMOD (β : ℤ)] := Int.modEq_iff_dvd.mpr hdvd_a0
    rw [hmeq.eq, Int.emod_eq_of_lt (Int.emod_nonneg A hβz.ne') (Int.emod_lt_of_pos A hβz)]
  have hA_split : A = (β : ℤ) * (A / (β : ℤ)) + a₀ := (Int.mul_ediv_add_emod A (β : ℤ)).symm
  have hmp_split : m * (p : ℤ) = (β : ℤ) * ((m * (p : ℤ)) / (β : ℤ)) + a₀ := by
    have := (Int.mul_ediv_add_emod (m * (p : ℤ)) (β : ℤ)).symm
    rwa [hmod_eq] at this
  have hsub : A - m * (p : ℤ) = (β : ℤ) * (A / (β : ℤ) - (m * (p : ℤ)) / (β : ℤ)) := by
    linarith
  unfold signedMontgomeryRedc
  rw [hsub, Int.mul_ediv_cancel_left _ hβz.ne']

/-- **Proposition 3.3** (`\label{Seiler_correct}`, `main.tex:634-676`): correctness of
**Algorithm 2.4** (`\label{alg-seiler}`, Signed-Montgomery Reduction).
Given odd `p > 1`, `β = 2 ^ n` with `2 * p < β`, and `A` with `-p * β / 2 < A < p * β / 2`
(written `-(p * 2 ^ n : ℤ) < 2 * A` and `2 * A < p * 2 ^ n`), the output `r' = SigRedc(A)`
satisfies `r' ≡ A * β⁻¹ [ZMOD p]` and `-p < r' < p`. -/
theorem seiler_correct {p n : ℕ} (hp_odd : Odd p) (hp : 1 < p) (hβ : 2 * p < 2 ^ n) {A : ℤ}
    (hA_lo : -((p : ℤ) * (2 ^ n : ℤ)) < 2 * A) (hA_hi : 2 * A < (p : ℤ) * (2 ^ n : ℤ)) :
    signedMontgomeryRedc p (2 ^ n) A ≡ A * (modInv (2 ^ n) p : ℤ) [ZMOD (p : ℤ)] ∧
      -(p : ℤ) < signedMontgomeryRedc p (2 ^ n) A ∧
      signedMontgomeryRedc p (2 ^ n) A < (p : ℤ) := by
  set β : ℕ := 2 ^ n
  have hβ_pos : 0 < β := pow_pos two_pos n
  have hβ_gt1 : 1 < β := by omega
  have hcop : p.Coprime β := coprime_pow_two_of_odd hp_odd n
  set a₀ : ℤ := A % (β : ℤ)
  set m : ℤ := signedMod (a₀ * (modInv p β : ℤ)) β
  set r' : ℤ := signedMontgomeryRedc p β A
  -- Step 1: Exact quotient `r' * β = A - m * p` (`main.tex:652-662`).
  have hr'_eq : r' = (A - m * (p : ℤ)) / (β : ℤ) := signedMontgomery_eq_exact_div hβ_pos hcop A
  have hdvd : (β : ℤ) ∣ (A - m * (p : ℤ)) := (signedMontgomery_dvd hcop A).2
  have hr'_mul : (β : ℤ) * r' = A - m * (p : ℤ) := by
    rw [hr'_eq]
    exact Int.mul_ediv_cancel' hdvd
  -- Step 2: Congruence `r' ≡ A * β⁻¹ [ZMOD p]` (`main.tex:640-654`).
  have hmod_step : (β : ℤ) * r' ≡ A [ZMOD (p : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨m, by linarith⟩
  have hmod : r' ≡ A * (modInv β p : ℤ) [ZMOD (p : ℤ)] := by
    have hmul := hmod_step.mul_right (modInv β p : ℤ)
    have h1 : (β : ℤ) * r' * (modInv β p : ℤ) = r' * ((modInv β p : ℤ) * (β : ℤ)) := by ring
    have h2 : r' * ((modInv β p : ℤ) * (β : ℤ)) ≡ r' * 1 [ZMOD (p : ℤ)] :=
      (modInv_mul_modEq_int hcop.symm).mul_left r'
    have h3 : r' ≡ (β : ℤ) * r' * (modInv β p : ℤ) [ZMOD (p : ℤ)] := by
      simpa [h1, mul_one] using h2.symm
    exact h3.trans hmul
  -- Step 3: Strict range `-p < r' < p` (`main.tex:667-672`).
  have hm_bounds : -(β : ℤ) ≤ 2 * m ∧ 2 * m < (β : ℤ) := signedMod_bounds _ hβ_pos
  have hp_pos_z : (0 : ℤ) < (p : ℤ) := by omega
  have hβ_pos_z : (0 : ℤ) < (β : ℤ) := by exact_mod_cast hβ_pos
  have hmp_lo : -((β : ℤ) * (p : ℤ)) ≤ 2 * (m * (p : ℤ)) := by nlinarith
  have hmp_hi : 2 * (m * (p : ℤ)) < (β : ℤ) * (p : ℤ) := by nlinarith
  have hpβ_comm : (p : ℤ) * (2 ^ n : ℤ) = (β : ℤ) * (p : ℤ) := by
    change (p : ℤ) * (2 ^ n : ℤ) = ((2 ^ n : ℕ) : ℤ) * (p : ℤ)
    push_cast
    ring
  have hlo_mul : -((β : ℤ) * (p : ℤ)) < (β : ℤ) * r' := by
    linarith [hA_lo, hmp_hi, hr'_mul, hpβ_comm]
  have hhi_mul : (β : ℤ) * r' < (β : ℤ) * (p : ℤ) := by
    linarith [hA_hi, hmp_lo, hr'_mul, hpβ_comm]
  have hr'_lo : -(p : ℤ) < r' :=
    lt_of_mul_lt_mul_left (by simpa [mul_neg] using hlo_mul) hβ_pos_z.le
  have hr'_hi : r' < (p : ℤ) := lt_of_mul_lt_mul_left hhi_mul hβ_pos_z.le
  exact ⟨hmod, hr'_lo, hr'_hi⟩

/-! ### Shared CRT Engine for Plantard & Modified Plantard Reduction -/

/-- Core Plantard formula `⌊((⌊(W * T * μ mod 2^(2n)) / 2^n⌋ + 1) * p) / 2^n⌋` shared by
**Algorithm 2.5** (`\label{alg-Plan}`, `main.tex:370`) and **Algorithm 4.1**
(`\label{alg-ModifiedPlantard}`, `main.tex:799`). -/
@[expose] def plantardRedcRaw (n p W T : ℕ) : ℕ :=
  let R := 2 ^ (2 * n)
  let μ := modInv p R
  let h := W * T * μ % R
  ((h / 2 ^ n + 1) * p) / 2 ^ n

/-- Unified CRT specification for `plantardRedcRaw`: whenever `p > 1` is odd, `0 < n`, and
`W * T + 2 ^ n * p < 2 ^ (2 * n)`, the exact CRT quotient `K = (h * p - W * T) / 2 ^ (2 * n)` is
an integer equal to `plantardRedcRaw n p W T`, satisfying `K ≡ -W * T * (2 ^ (2 * n))⁻¹ [ZMOD p]`
and `0 ≤ K < p`. -/
theorem plantard_crt_quotient_spec {n p W T : ℕ} (hp_odd : Odd p) (hp : 1 < p) (hn : 0 < n)
    (hbound : W * T + 2 ^ n * p < 2 ^ (2 * n)) :
    let R := 2 ^ (2 * n)
    let h := W * T * modInv p R % R
    (R : ℤ) ∣ ((h : ℤ) * (p : ℤ) - ((W * T : ℕ) : ℤ)) ∧
      (plantardRedcRaw n p W T : ℤ) = ((h : ℤ) * (p : ℤ) - ((W * T : ℕ) : ℤ)) / (R : ℤ) ∧
      (plantardRedcRaw n p W T : ℤ) ≡ -(((W * T : ℕ) : ℤ) * (modInv R p : ℤ)) [ZMOD (p : ℤ)] ∧
      plantardRedcRaw n p W T < p := by
  intro R h
  have hR_pos : 0 < R := pow_pos two_pos (2 * n)
  have hR_gt1 : 1 < R := by
    have h2n : 1 ≤ 2 * n := by omega
    calc
      1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) h2n
  have hcop : p.Coprime R := coprime_pow_two_of_odd hp_odd (2 * n)
  have hRz : (0 : ℤ) < (R : ℤ) := by exact_mod_cast hR_pos
  have h2n_pos : 0 < 2 ^ n := pow_pos two_pos n
  have h2nz : (0 : ℤ) < (2 ^ n : ℤ) := by exact_mod_cast h2n_pos
  have hR_sq : (R : ℤ) = (2 ^ n : ℤ) * (2 ^ n : ℤ) := by
    dsimp only [R]
    rw [two_mul, pow_add]
    push_cast
    rfl
  -- Step 1: CRT identity `h * p - A = (A - a) * p * R - A * R⁻¹ * R` (`main.tex:811-818`).
  have hq := crt_scaled_identity hp hR_gt1 hcop ((W * T : ℕ) : ℤ)
  have hh_mod : (h : ℤ) ≡ ((W * T : ℕ) : ℤ) * (modInv p R : ℤ) [ZMOD (R : ℤ)] := by
    exact_mod_cast Nat.mod_modEq (W * T * modInv p R) R
  obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp hh_mod
  have hhp_sub_A : (h : ℤ) * (p : ℤ) - ((W * T : ℕ) : ℤ) =
      ((((W * T : ℕ) : ℤ) - a) * (p : ℤ) - ((W * T : ℕ) : ℤ) * (modInv R p : ℤ)) * (R : ℤ) := by
    have hsub : ((W * T : ℕ) : ℤ) * (modInv p R : ℤ) = (h : ℤ) + (R : ℤ) * a := by linarith
    rw [hsub] at hq
    linarith
  have hdvd : (R : ℤ) ∣ ((h : ℤ) * (p : ℤ) - ((W * T : ℕ) : ℤ)) :=
    ⟨(((W * T : ℕ) : ℤ) - a) * (p : ℤ) - ((W * T : ℕ) : ℤ) * (modInv R p : ℤ), by linarith⟩
  obtain ⟨K, hK_def⟩ : ∃ K : ℤ, K = ((h : ℤ) * (p : ℤ) - ((W * T : ℕ) : ℤ)) / (R : ℤ) := ⟨_, rfl⟩
  have hK_mul : K * (R : ℤ) = (h : ℤ) * (p : ℤ) - ((W * T : ℕ) : ℤ) := by
    rw [hK_def, mul_comm]
    exact Int.mul_ediv_cancel' hdvd
  have hK_eq : K = (((W * T : ℕ) : ℤ) - a) * (p : ℤ) - ((W * T : ℕ) : ℤ) * (modInv R p : ℤ) := by
    apply mul_right_cancel₀ hRz.ne'
    linarith
  have hK_mod : K ≡ -(((W * T : ℕ) : ℤ) * (modInv R p : ℤ)) [ZMOD (p : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨a - ((W * T : ℕ) : ℤ), by linarith⟩
  -- Step 2: Show `K = ⌊((⌊h / 2^n⌋ + 1) * p) / 2^n⌋` (`main.tex:820-834`).
  obtain ⟨q0, hq0_def⟩ : ∃ q0 : ℕ, q0 = h / 2 ^ n := ⟨_, rfl⟩
  obtain ⟨r0, hr0_def⟩ : ∃ r0 : ℕ, r0 = h % 2 ^ n := ⟨_, rfl⟩
  have hh_split : (h : ℤ) = (q0 : ℤ) * (2 ^ n : ℤ) + (r0 : ℤ) := by
    have hnat : h = q0 * 2 ^ n + r0 := by
      rw [hq0_def, hr0_def, mul_comm]
      exact (Nat.div_add_mod h (2 ^ n)).symm
    exact_mod_cast hnat
  have hr0_lt : (r0 : ℤ) < (2 ^ n : ℤ) := by
    rw [hr0_def]
    exact_mod_cast Nat.mod_lt h h2n_pos
  have hr0_nonneg : (0 : ℤ) ≤ (r0 : ℤ) := Int.natCast_nonneg r0
  have hA_nonneg : (0 : ℤ) ≤ ((W * T : ℕ) : ℤ) := Int.natCast_nonneg _
  have hp_pos_z : (0 : ℤ) < (p : ℤ) := by omega
  have hbound_z : ((W * T : ℕ) : ℤ) + (2 ^ n : ℤ) * (p : ℤ) < (R : ℤ) := by
    exact_mod_cast hbound
  have hK_2n_sq : K * (2 ^ n : ℤ) * (2 ^ n : ℤ) = (h : ℤ) * (p : ℤ) - ((W * T : ℕ) : ℤ) := by
    rw [mul_assoc, ← hR_sq, hK_mul]
  have hupper : K * (2 ^ n : ℤ) ≤ ((q0 : ℤ) + 1) * (p : ℤ) := by
    have h1 : K * (2 ^ n : ℤ) * (2 ^ n : ℤ) ≤ ((q0 : ℤ) + 1) * (p : ℤ) * (2 ^ n : ℤ) := by
      have hrp : (r0 : ℤ) * (p : ℤ) ≤ (2 ^ n : ℤ) * (p : ℤ) :=
        mul_le_mul_of_nonneg_right hr0_lt.le hp_pos_z.le
      rw [hK_2n_sq, hh_split]
      linarith
    exact le_of_mul_le_mul_right h1 h2nz
  have hlower : ((q0 : ℤ) + 1) * (p : ℤ) < (K + 1) * (2 ^ n : ℤ) := by
    have h1 : ((q0 : ℤ) + 1) * (p : ℤ) * (2 ^ n : ℤ) < (K + 1) * (2 ^ n : ℤ) * (2 ^ n : ℤ) := by
      have hrp : (0 : ℤ) ≤ (r0 : ℤ) * (p : ℤ) := mul_nonneg hr0_nonneg hp_pos_z.le
      have hrhs : (K + 1) * (2 ^ n : ℤ) * (2 ^ n : ℤ) =
          (h : ℤ) * (p : ℤ) - ((W * T : ℕ) : ℤ) + (R : ℤ) := by
        calc
          (K + 1) * (2 ^ n : ℤ) * (2 ^ n : ℤ)
            = K * (2 ^ n : ℤ) * (2 ^ n : ℤ) + (2 ^ n : ℤ) * (2 ^ n : ℤ) := by ring
          _ = (h : ℤ) * (p : ℤ) - ((W * T : ℕ) : ℤ) + (R : ℤ) := by rw [hK_2n_sq, ← hR_sq]
      rw [hrhs, hh_split]
      linarith
    exact lt_of_mul_lt_mul_right h1 h2nz.le
  have hK_div : (((q0 : ℤ) + 1) * (p : ℤ)) / (2 ^ n : ℤ) = K := by
    have hrem_lo : 0 ≤ ((q0 : ℤ) + 1) * (p : ℤ) - (2 ^ n : ℤ) * K := by linarith
    have hrem_hi : ((q0 : ℤ) + 1) * (p : ℤ) - (2 ^ n : ℤ) * K < (2 ^ n : ℤ) := by linarith
    have hsplit : ((q0 : ℤ) + 1) * (p : ℤ) =
        (2 ^ n : ℤ) * K + (((q0 : ℤ) + 1) * (p : ℤ) - (2 ^ n : ℤ) * K) := by ring
    rw [hsplit, Int.mul_add_ediv_left _ _ h2nz.ne', Int.ediv_eq_zero_of_lt hrem_lo hrem_hi,
      add_zero]
  have hraw_eq : (plantardRedcRaw n p W T : ℤ) = K := by
    have hcast : (plantardRedcRaw n p W T : ℤ) =
        (((q0 : ℤ) + 1) * (p : ℤ)) / (2 ^ n : ℤ) := by
      dsimp only [plantardRedcRaw]
      rw [← hq0_def]
      push_cast
      rfl
    rw [hcast, hK_div]
  -- Step 3: Bounds `0 ≤ K < p` (`main.tex:836-844`).
  have hh_lt : (h : ℤ) < (R : ℤ) := by exact_mod_cast Nat.mod_lt _ hR_pos
  have hK_lt_p : K < (p : ℤ) := by
    have hhp_lt : (h : ℤ) * (p : ℤ) < (R : ℤ) * (p : ℤ) := mul_lt_mul_of_pos_right hh_lt hp_pos_z
    have hKR_lt : K * (R : ℤ) < (p : ℤ) * (R : ℤ) := by linarith [hK_mul, hhp_lt, hA_nonneg]
    exact lt_of_mul_lt_mul_right hKR_lt hRz.le
  have hraw_lt_p : plantardRedcRaw n p W T < p := by
    have : (plantardRedcRaw n p W T : ℤ) < (p : ℤ) := by rwa [hraw_eq]
    exact_mod_cast this
  exact ⟨hdvd, hraw_eq.trans hK_def, by rwa [hraw_eq], hraw_lt_p⟩

/-! ### Plantard Reduction Algorithm (Algorithm 2.5) -/

/-- **Algorithm 2.5** (`\label{alg-Plan}`, `main.tex:362-378`): Plantard Reduction Algorithm. -/
@[expose] def plantardRedc (n p W T : ℕ) : ℕ :=
  let r := plantardRedcRaw n p W T
  if r = p then 0 else r

/-- Correctness of **Algorithm 2.5** (`\label{alg-Plan}`, `main.tex:362-378`):
for odd `p > 1`, `p < 2^n / φ` (where `φ = Real.goldenRatio`), and `0 ≤ W, T ≤ p`,
`plantardRedc n p W T` satisfies `r ≡ -W * T * (2^(2n))⁻¹ [ZMOD p]` and `0 ≤ r < p`. -/
theorem plantardRedc_correct {n p W T : ℕ} (hp_odd : Odd p) (hp : 1 < p)
    (hphi : (p : ℝ) < (2 ^ n : ℝ) / Real.goldenRatio) (hW : W ≤ p) (hT : T ≤ p) :
    (plantardRedc n p W T : ℤ) ≡ -(((W * T : ℕ) : ℤ) * (modInv (2 ^ (2 * n)) p : ℤ))
      [ZMOD (p : ℤ)] ∧ plantardRedc n p W T < p := by
  obtain ⟨φ, hφ_def⟩ : ∃ φ : ℝ, φ = Real.goldenRatio := ⟨_, rfl⟩
  have hphi_pos : 0 < φ := by rw [hφ_def]; exact Real.goldenRatio_pos
  have hphi_gt1 : 1 < φ := by rw [hφ_def]; exact Real.one_lt_goldenRatio
  have hphi_sq : φ ^ 2 = φ + 1 := by rw [hφ_def]; exact Real.goldenRatio_sq
  have hphi' : (p : ℝ) < (2 ^ n : ℝ) / φ := by rwa [hφ_def]
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hlt1 : (1 : ℝ) / φ < 1 := (div_lt_one hphi_pos).2 hphi_gt1
    simp only [pow_zero] at hphi'
    linarith
  -- From `p < 2^n / φ` and `φ^2 = φ + 1`, deduce `p^2 + 2^n * p < 2^(2n)`.
  have hbound : W * T + 2 ^ n * p < 2 ^ (2 * n) := by
    have hmul : (p : ℝ) * φ < (2 ^ n : ℝ) := (lt_div_iff₀ hphi_pos).mp hphi'
    have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hdiv : (p : ℝ) / (2 ^ n : ℝ) < 1 / φ := by
      rw [div_lt_div_iff₀ h2n_pos hphi_pos]
      simpa [one_mul] using hmul
    have hdiv_nonneg : 0 ≤ (p : ℝ) / (2 ^ n : ℝ) := by positivity
    have hinv_id : (1 / φ) ^ 2 + 1 / φ = 1 := by
      have hne : φ ≠ 0 := hphi_pos.ne'
      field_simp [hne]
      linarith [hphi_sq]
    have hquad : ((p : ℝ) / (2 ^ n : ℝ)) ^ 2 + (p : ℝ) / (2 ^ n : ℝ) < 1 := by
      nlinarith [hdiv, hdiv_nonneg, hinv_id]
    have hpow_pos : (0 : ℝ) < (2 ^ n : ℝ) ^ 2 := by positivity
    have hscaled := mul_lt_mul_of_pos_right hquad hpow_pos
    have hsimp : (((p : ℝ) / (2 ^ n : ℝ)) ^ 2 + (p : ℝ) / (2 ^ n : ℝ)) * (2 ^ n : ℝ) ^ 2 =
        (p : ℝ) ^ 2 + (2 ^ n : ℝ) * (p : ℝ) := by
      field_simp [h2n_pos.ne']
    have h2n : ((2 ^ n : ℝ)) ^ 2 = (2 ^ (2 * n) : ℝ) := by rw [← pow_mul, mul_comm]
    have hreal : (p : ℝ) ^ 2 + (2 ^ n : ℝ) * (p : ℝ) < (2 ^ (2 * n) : ℝ) := by
      linarith [hscaled, hsimp, h2n]
    have hnat : p * p + 2 ^ n * p < 2 ^ (2 * n) := by
      have hreal' : ((p * p + 2 ^ n * p : ℕ) : ℝ) < ((2 ^ (2 * n) : ℕ) : ℝ) := by
        push_cast
        linarith [hreal, sq (p : ℝ)]
      exact_mod_cast hreal'
    have hWT : W * T ≤ p * p := Nat.mul_le_mul hW hT
    omega
  obtain ⟨_, _, hmod, hlt⟩ := plantard_crt_quotient_spec hp_odd hp hn hbound
  have hne : plantardRedcRaw n p W T ≠ p := hlt.ne
  dsimp only [plantardRedc]
  rw [ite_eq_right hne]
  exact ⟨hmod, hlt⟩

/-! ### Signed Plantard Reduction Analysis & Example 3.1 (Section 3.3) -/

/-- Exact CRT quotient `K = (h * p - W * T) / 2^(2n)` in Section 3.3 (`main.tex:725-730`), where
`μ = p⁻¹ mod± 2^(2n)` and `h = W * T * μ mod± 2^(2n)`. -/
@[expose] def signedPlantardExact (n p : ℕ) (W T : ℤ) : ℤ :=
  let R := 2 ^ (2 * n)
  let μ := signedMod (modInv p R : ℤ) R
  let h := signedMod (W * T * μ) R
  (h * (p : ℤ) - W * T) / (R : ℤ)

/-- CRT analysis of **Algorithm 2.6** (`main.tex:700-730`): for odd `p > 1`, `α + 1 < n`,
`p < 2 ^ (n - α - 1)`, and `W, T ∈ [-p * 2^α, p * 2^α]`, the exact quotient
`K = (h * p - W * T) / 2^(2n)` is an integer satisfying:
1. `2^(2n) ∣ (h * p - W * T)`,
2. `K ≡ -W * T * (2^(2n))⁻¹ [ZMOD p]`,
3. `-p < 2 * K ∧ 2 * K < p` (i.e., `-p / 2 < K < p / 2`), and
4. `K = signedMod (-W * T * (2^(2n))⁻¹) p`. -/
theorem signedPlantardExact_crt_spec {n α p : ℕ} (hp_odd : Odd p) (hp : 1 < p)
    (hα : α + 1 < n) (hp_lt : p < 2 ^ (n - α - 1)) {W T : ℤ}
    (hW_lo : -((p : ℤ) * (2 ^ α : ℤ)) ≤ W) (hW_hi : W ≤ (p : ℤ) * (2 ^ α : ℤ))
    (hT_lo : -((p : ℤ) * (2 ^ α : ℤ)) ≤ T) (hT_hi : T ≤ (p : ℤ) * (2 ^ α : ℤ)) :
    let R := 2 ^ (2 * n)
    let μ := signedMod (modInv p R : ℤ) R
    let h := signedMod (W * T * μ) R
    let K := signedPlantardExact n p W T
    (R : ℤ) ∣ (h * (p : ℤ) - W * T) ∧
      K ≡ -(W * T * (modInv R p : ℤ)) [ZMOD (p : ℤ)] ∧
      -(p : ℤ) < 2 * K ∧ 2 * K < (p : ℤ) ∧
      K = signedMod (-(W * T * (modInv R p : ℤ))) p := by
  intro R μ h K
  have hR_pos : 0 < R := pow_pos two_pos (2 * n)
  have hR_gt1 : 1 < R := by
    have : 1 ≤ 2 * n := by omega
    calc
      1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) this
  have hcop : p.Coprime R := coprime_pow_two_of_odd hp_odd (2 * n)
  obtain ⟨A, hA_def⟩ : ∃ A : ℤ, A = W * T := ⟨_, rfl⟩
  -- Step 1: Express `h * p + A * R⁻¹ * R = A + (δ * A - ℓ) * p * R` (`main.tex:703-719`).
  have hq := crt_scaled_identity hp hR_gt1 hcop A
  have hμ_mod : μ ≡ (modInv p R : ℤ) [ZMOD (R : ℤ)] := signedMod_modEq _ R
  have hh_mod : h ≡ A * (modInv p R : ℤ) [ZMOD (R : ℤ)] := by
    have h1 : h ≡ W * T * μ [ZMOD (R : ℤ)] := signedMod_modEq (W * T * μ) R
    rw [← hA_def] at h1
    exact h1.trans (hμ_mod.mul_left A)
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hh_mod
  have hhp_sub_A : h * (p : ℤ) - A = ((A - c) * (p : ℤ) - A * (modInv R p : ℤ)) * (R : ℤ) := by
    have hsub : A * (modInv p R : ℤ) = h + (R : ℤ) * c := by linarith
    have hq' : (h + (R : ℤ) * c) * (p : ℤ) + A * (modInv R p : ℤ) * (R : ℤ) =
        A + A * (p : ℤ) * (R : ℤ) := by
      simpa [hsub] using hq
    linarith
  have hdvd : (R : ℤ) ∣ (h * (p : ℤ) - A) :=
    ⟨(A - c) * (p : ℤ) - A * (modInv R p : ℤ), by linarith⟩
  have hRz : (0 : ℤ) < (R : ℤ) := by exact_mod_cast hR_pos
  obtain ⟨Kv, hKv_def⟩ : ∃ Kv : ℤ, Kv = K := ⟨_, rfl⟩
  have hK_mul : Kv * (R : ℤ) = h * (p : ℤ) - A := by
    rw [hKv_def]
    change ((h * (p : ℤ) - W * T) / (R : ℤ)) * (R : ℤ) = h * (p : ℤ) - A
    rw [← hA_def, mul_comm]
    exact Int.mul_ediv_cancel' hdvd
  have hK_eq : Kv = (A - c) * (p : ℤ) - A * (modInv R p : ℤ) := by
    apply mul_right_cancel₀ hRz.ne'
    linarith
  have hK_mod : Kv ≡ -(A * (modInv R p : ℤ)) [ZMOD (p : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨c - A, by linarith⟩
  -- Step 2: Bound `|A| < R / 4` and `-R / 2 ≤ h < R / 2` to get `-p / 2 < K < p / 2`
  -- (`main.tex:725-730`).
  have hh_bounds : -(R : ℤ) ≤ 2 * h ∧ 2 * h < (R : ℤ) := signedMod_bounds _ hR_pos
  have h2αp : 2 ^ α * p < 2 ^ (n - 1) := by
    have hmul := Nat.mul_lt_mul_of_pos_left hp_lt (pow_pos two_pos α)
    rwa [← pow_add, show α + (n - α - 1) = n - 1 by omega] at hmul
  have h4A_bound : 4 * (2 ^ (2 * α) * p ^ 2) < R := by
    have hsq : (2 ^ α * p) ^ 2 < (2 ^ (n - 1)) ^ 2 := Nat.pow_lt_pow_left h2αp (by decide)
    have h1 : (2 ^ α * p) ^ 2 = 2 ^ (2 * α) * p ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm α 2]
    have h2 : 4 * (2 ^ (n - 1)) ^ 2 = R := by
      dsimp only [R]
      rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]
      congr 1
      omega
    nlinarith
  have hB_eq : ((2 ^ (2 * α) * p ^ 2 : ℕ) : ℤ) =
      ((p : ℤ) * (2 ^ α : ℤ)) * ((p : ℤ) * (2 ^ α : ℤ)) := by
    push_cast
    rw [two_mul, pow_add]
    ring
  have hA_lo : -((2 ^ (2 * α) * p ^ 2 : ℕ) : ℤ) ≤ A := by
    rw [hB_eq, hA_def]
    have h1 : ((p : ℤ) * (2 ^ α : ℤ) + W) * ((p : ℤ) * (2 ^ α : ℤ) - T) ≥ 0 :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : ((p : ℤ) * (2 ^ α : ℤ) - W) * ((p : ℤ) * (2 ^ α : ℤ) + T) ≥ 0 :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hA_hi : A ≤ ((2 ^ (2 * α) * p ^ 2 : ℕ) : ℤ) := by
    rw [hB_eq, hA_def]
    have h1 : ((p : ℤ) * (2 ^ α : ℤ) - W) * ((p : ℤ) * (2 ^ α : ℤ) - T) ≥ 0 :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : ((p : ℤ) * (2 ^ α : ℤ) + W) * ((p : ℤ) * (2 ^ α : ℤ) + T) ≥ 0 :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h4B_lt : 4 * ((2 ^ (2 * α) * p ^ 2 : ℕ) : ℤ) < (R : ℤ) := by
    exact_mod_cast h4A_bound
  have h4A_lo : -(R : ℤ) < 4 * A := by linarith
  have h4A_hi : 4 * A < (R : ℤ) := by linarith
  have hp_pos_z : (0 : ℤ) < (p : ℤ) := by omega
  have h2hp_lo : -(R : ℤ) * (p : ℤ) ≤ 2 * (h * (p : ℤ)) := by
    have := mul_le_mul_of_nonneg_right hh_bounds.1 hp_pos_z.le
    linarith
  have h2hp_hi : 2 * (h * (p : ℤ)) < (R : ℤ) * (p : ℤ) := by
    have := mul_lt_mul_of_pos_right hh_bounds.2 hp_pos_z
    linarith
  have h4KR_lo : -(2 * (p : ℤ) + 1) * (R : ℤ) < (4 * Kv) * (R : ℤ) := by
    linarith [hK_mul, h2hp_lo, h4A_hi]
  have h4KR_hi : (4 * Kv) * (R : ℤ) < (2 * (p : ℤ) + 1) * (R : ℤ) := by
    linarith [hK_mul, h2hp_hi, h4A_lo]
  have h4K_lo : -(2 * (p : ℤ) + 1) < 4 * Kv := lt_of_mul_lt_mul_right h4KR_lo hRz.le
  have h4K_hi : 4 * Kv < 2 * (p : ℤ) + 1 := lt_of_mul_lt_mul_right h4KR_hi hRz.le
  -- Since `p` is odd, `-(2p + 1) < 4K < 2p + 1` implies `-p < 2K < p`.
  rcases hp_odd with ⟨m, hm⟩
  have hK_lo : -(p : ℤ) < 2 * Kv := by
    have : (p : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
    omega
  have hK_hi : 2 * Kv < (p : ℤ) := by
    have : (p : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
    omega
  have hK_signed : Kv = signedMod (-(A * (modInv R p : ℤ))) p :=
    ((signedMod_eq_iff _ (by omega) Kv).2 ⟨hK_mod, by linarith, hK_hi⟩).symm
  rw [← hA_def, ← hKv_def]
  exact ⟨hdvd, hK_mod, hK_lo, hK_hi, hK_signed⟩

/-- **Algorithm 2.6** (`\label{alg-SignedPlantard}`, `main.tex:402-415`) using the signed floor
operation `⌊·⌋_s` (Huang et al.'s interpretation, `main.tex:410, 749-755`). -/
@[expose] def signedPlantardRedcSignedFloor (n α p : ℕ) (W T : ℤ) : ℤ :=
  let R := 2 ^ (2 * n)
  let μ := signedMod (modInv p R : ℤ) R
  let h := signedMod (W * T * μ) R
  let q := signedFloor ((h : ℚ) / (2 ^ n : ℚ))
  signedFloor ((((q + (2 ^ α : ℤ)) * (p : ℤ) : ℤ) : ℚ) / (2 ^ n : ℚ))

/-- **Algorithm 2.6** using the usual floor operation `⌊·⌋`
(two's-complement arithmetic right shift interpretation, `main.tex:427, 758-763`). -/
@[expose] def signedPlantardRedcFloor (n α p : ℕ) (W T : ℤ) : ℤ :=
  let R := 2 ^ (2 * n)
  let μ := signedMod (modInv p R : ℤ) R
  let h := signedMod (W * T * μ) R
  let q := h / (2 ^ n : ℤ)
  ((q + (2 ^ α : ℤ)) * (p : ℤ)) / (2 ^ n : ℤ)

/-- Explicit integer-arithmetic form of `signedPlantardRedcSignedFloor` using `Int.tdiv`. -/
theorem signedPlantardRedcSignedFloor_eq_tdiv (n α p : ℕ) (W T : ℤ) :
    signedPlantardRedcSignedFloor n α p W T =
      let R := 2 ^ (2 * n)
      let μ := signedMod (modInv p R : ℤ) R
      let h := signedMod (W * T * μ) R
      let q := h.tdiv (2 ^ n : ℤ)
      ((q + (2 ^ α : ℤ)) * (p : ℤ)).tdiv (2 ^ n : ℤ) := by
  unfold signedPlantardRedcSignedFloor
  have hpos : 0 < 2 ^ n := pow_pos two_pos n
  have hcast : ((2 ^ n : ℕ) : ℚ) = (2 ^ n : ℚ) := by push_cast; rfl
  rw [← hcast, signedFloor_intCast_div_natCast_eq_tdiv _ hpos,
    signedFloor_intCast_div_natCast_eq_tdiv _ hpos]
  push_cast
  rfl

/-- **Example 3.1** intermediate calculations (`main.tex:742-750`): for `n = 6, p = 31, α = 0`,
`W = 19, T = -5`, we have `μ = -1057`, `R⁻¹ mod± p = 8`, `h = -1985`, and `K = -15`. -/
theorem signedPlantard_example_values :
    let R := 2 ^ (2 * 6)
    let μ := signedMod (modInv 31 R : ℤ) R
    let h := signedMod ((19 : ℤ) * (-5) * μ) R
    Odd 31 ∧ 1 < 31 ∧ 0 + 1 < 6 ∧ 31 < 2 ^ (6 - 0 - 1) ∧
      μ = -1057 ∧ signedMod (modInv R 31 : ℤ) 31 = 8 ∧ h = -1985 ∧
      signedPlantardExact 6 31 19 (-5) = -15 := by
  have hμ_inv : modInv 31 4096 = 3039 :=
    modInv_eq_of_mul_modEq (by decide) (by decide) (by decide) (by decide)
  have hR_inv : modInv 4096 31 = 8 :=
    modInv_eq_of_mul_modEq (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨15, rfl⟩, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · change signedMod (modInv 31 4096 : ℤ) 4096 = -1057
    rw [hμ_inv]
    decide
  · change signedMod (modInv 4096 31 : ℤ) 31 = 8
    rw [hR_inv]
    decide
  · change signedMod ((19 : ℤ) * (-5) * signedMod (modInv 31 4096 : ℤ) 4096) 4096 = -1985
    rw [hμ_inv]
    decide
  · unfold signedPlantardExact
    change (signedMod ((19 : ℤ) * (-5) * signedMod (modInv 31 4096 : ℤ) 4096) 4096 * 31 -
      19 * -5) / 4096 = -15
    rw [hμ_inv]
    decide

/-- **Example 3.1, Case 1** (`main.tex:749-755`): disproof of **Algorithm 2.6** under the
signed-floor interpretation `⌊·⌋_s`.
For `n = 6, p = 31, α = 0, W = 19, T = -5`, the algorithm outputs `-14 ≠ -15 = K`
(and `-14 ≢ -15 [ZMOD 31]`). -/
theorem signedPlantard_counterexample_signedFloor :
    signedPlantardRedcSignedFloor 6 0 31 19 (-5) = -14 ∧
      signedPlantardExact 6 31 19 (-5) = -15 ∧
      ¬ (signedPlantardRedcSignedFloor 6 0 31 19 (-5) ≡
        signedPlantardExact 6 31 19 (-5) [ZMOD (31 : ℤ)]) := by
  have hμ_inv : modInv 31 4096 = 3039 :=
    modInv_eq_of_mul_modEq (by decide) (by decide) (by decide) (by decide)
  have hval : signedPlantardRedcSignedFloor 6 0 31 19 (-5) = -14 := by
    rw [signedPlantardRedcSignedFloor_eq_tdiv]
    change (((signedMod ((19 : ℤ) * (-5) * signedMod (modInv 31 4096 : ℤ) 4096) 4096).tdiv 64 +
      1) * 31).tdiv 64 = -14
    rw [hμ_inv]
    decide
  have hexact : signedPlantardExact 6 31 19 (-5) = -15 :=
    signedPlantard_example_values.2.2.2.2.2.2.2
  refine ⟨hval, hexact, ?_⟩
  rw [hval, hexact]
  decide

/-- **Example 3.1, Case 2** (`main.tex:758-763`): disproof of **Algorithm 2.6** under the usual
floor (two's-complement right shift) interpretation
`⌊·⌋`. For `n = 6, p = 31, α = 0, W = 19, T = -5`, the algorithm outputs `-16 ≠ -15 = K`
(and `-16 ≢ -15 [ZMOD 31]`). -/
theorem signedPlantard_counterexample_floor :
    signedPlantardRedcFloor 6 0 31 19 (-5) = -16 ∧
      signedPlantardExact 6 31 19 (-5) = -15 ∧
      ¬ (signedPlantardRedcFloor 6 0 31 19 (-5) ≡
        signedPlantardExact 6 31 19 (-5) [ZMOD (31 : ℤ)]) := by
  have hμ_inv : modInv 31 4096 = 3039 :=
    modInv_eq_of_mul_modEq (by decide) (by decide) (by decide) (by decide)
  have hval : signedPlantardRedcFloor 6 0 31 19 (-5) = -16 := by
    unfold signedPlantardRedcFloor
    change (((signedMod ((19 : ℤ) * (-5) * signedMod (modInv 31 4096 : ℤ) 4096) 4096) / 64 +
      1) * 31) / 64 = -16
    rw [hμ_inv]
    decide
  have hexact : signedPlantardExact 6 31 19 (-5) = -15 :=
    signedPlantard_example_values.2.2.2.2.2.2.2
  refine ⟨hval, hexact, ?_⟩
  rw [hval, hexact]
  decide

end Papers.arxiv_2402_00675

end
