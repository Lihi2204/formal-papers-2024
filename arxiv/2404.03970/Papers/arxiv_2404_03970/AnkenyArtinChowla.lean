module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Walsh, "A question of Erd\"{o}s on
   $3$-powerful numbers and an elliptic curve analogue of the Ankeny-Artin-Chowla conjecture",
   arXiv:2404.03970, https://arxiv.org/abs/2404.03970. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Zsqrtd.PellUnitHeight
public import Papers.arxiv_2404_03970.PowerfulNumbers
public import Papers.arxiv_2404_03970.WeierstrassDenominators

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Ankeny--Artin--Chowla Conjecture and Conjecture 3.1 (EC-AAC)

This module formalizes Section 3 of P. G. Walsh, *A question of Erd\H{o}s on $3$-powerful numbers
and an elliptic curve analogue of the Ankeny-Artin-Chowla conjecture* (`arXiv:2404.03970`):

1. **Classical Ankeny--Artin--Chowla (AAC) conjecture and Mordell's extension
   (`AnkenyArtinChowlaConjecture`, `MordellAACConjecture`)**: for primes $p \equiv 1 \pmod 4$
   (respectively $p \equiv 3 \pmod 4$), writing the fundamental unit of $\mathbb{Q}(\sqrt{p})$ as
   $\varepsilon_p = (t + u\sqrt{p})/2$ via `Pell.minPellFourM p` and `Pell.minPellFourN p`, the
   conjecture asserts $p \nmid u$.
2. **Unit-power equivalence (`pellFourSeqM`, `pellFourSeqN`,
   `prime_dvd_pellFourSeqN_iff`, `ankenyArtinChowla_iff_unit_power`)**: for any odd prime $p$ and
   any positive power $\varepsilon_p^k = (t_k + u_k \sqrt{p})/2$ ($k \ge 1$), we prove
   $p \mid u_k \iff p \mid k \cdot u$, establishing the equivalence between $p \nmid u$ and the
   statement that every unit $(a + b\sqrt{p})/2 = \varepsilon_p^k > 1$ with $p \mid b$ satisfies
   $p \mid k$.
3. **Conjecture 3.1 (EC-AAC) and Diophantine descent (`ECAACForCurve2`, `ECAACForCurve4`,
   `EllipticCurveAACConjecture`, `walsh_ec_aac_diophantine_solutions`)**: for an odd prime $p$,
   if $P$ generates $E_{p,2} : Y^2 = X^3 - 432 p^2$ (respectively $E_{p,4} : Y^2 = X^3 - 432 p^4$)
   and $Q = k P = (u/d^2, v/d^3)$ ($k \ge 1$) satisfies $p \mid d$, then $p \mid k$; moreover,
   such points $Q$ yield pairwise coprime integer solutions to $x^3 + y^3 = p^4 z^3$ and
   $x^3 + y^3 = p^5 z^3$ respectively.
4. **Composite discriminant verification (`composite_discr_forty_six_fundamental_unit`)**: exact
   verification of Walsh's example $d = 46$, showing `Pell.minPellFourM 46 = 48670`,
   `Pell.minPellFourN 46 = 7176`, and $46 \mid 7176$.

## Main declarations

- `Papers.arxiv_2404_03970.AnkenyArtinChowlaConjecture`: the 1952 Ankeny--Artin--Chowla
  conjecture for primes $p \equiv 1 \pmod 4$.
- `Papers.arxiv_2404_03970.MordellAACConjecture`: Mordell's 1961 extension for primes
  $p \equiv 3 \pmod 4$.
- `Papers.arxiv_2404_03970.pellFourSeqM`, `Papers.arxiv_2404_03970.pellFourSeqN`,
  `Papers.arxiv_2404_03970.prime_dvd_pellFourSeqN_iff`,
  `Papers.arxiv_2404_03970.ankenyArtinChowla_iff_unit_power`: Lucas--Pell power sequences and
  the exact equivalence between AAC and the unit-power formulation.
- `Papers.arxiv_2404_03970.ECAACForCurve2`, `Papers.arxiv_2404_03970.ECAACForCurve4`,
  `Papers.arxiv_2404_03970.EllipticCurveAACConjecture`: Conjecture 3.1 (EC-AAC) for $E_{p,2}$
  and $E_{p,4}$.
- `Papers.arxiv_2404_03970.walsh_ec_aac_diophantine_solutions`: Diophantine solutions to
  $x^3 + y^3 = p^4 z^3$ and $x^3 + y^3 = p^5 z^3$ from points $Q = k P$ with $p \mid d$.
- `Papers.arxiv_2404_03970.composite_discr_forty_six_fundamental_unit`: concrete verification
  that $d = 46$ satisfies $46 \mid \mathrm{minPellFourN}(46)$.

## Source correspondence

- `main.tex` (`arXiv:2404.03970`, Section 3 lines 196–210):
  - Classical AAC conjecture and Mordell's extension: `AnkenyArtinChowlaConjecture`,
    `MordellAACConjecture`.
  - Equivalent formulation via unit powers: `pellFourSeqM`, `pellFourSeqN`,
    `prime_dvd_pellFourSeqN_iff`, `ankenyArtinChowla_iff_unit_power`.
  - Conjecture 3.1 (EC-AAC): `ECAACForCurve2`, `ECAACForCurve4`, `EllipticCurveAACConjecture`,
    `walsh_ec_aac_diophantine_solutions`.
  - Composite discriminant $d = 46$: `composite_discr_forty_six_fundamental_unit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_03970

/-! ### Classical AAC Conjecture, Mordell's Extension, and Unit-Power Equivalence -/

section ClassicalAAC

/-- **Ankeny--Artin--Chowla (AAC) conjecture** (`arXiv:2404.03970`, Section 3; Ankeny--Artin--Chowla
1952): for every prime `p ≡ 1 [MOD 4]`, writing the fundamental unit of `ℚ(√p)` as
`ε_p = (t + u * √p) / 2` with `t = Pell.minPellFourM p` and `u = Pell.minPellFourN p`,
`p` does not divide `u`. -/
def AnkenyArtinChowlaConjecture : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ¬ (p ∣ Pell.minPellFourN p)

/-- Defining equivalence for `AnkenyArtinChowlaConjecture`. -/
@[simp, grind =]
theorem ankenyArtinChowlaConjecture_iff :
    AnkenyArtinChowlaConjecture ↔
      ∀ p : ℕ, p.Prime → p % 4 = 1 → ¬ (p ∣ Pell.minPellFourN p) :=
  Iff.rfl

/-- **Mordell's extension of the AAC conjecture** (`arXiv:2404.03970`, Section 3; Mordell 1961):
for every prime `p ≡ 3 [MOD 4]`, `p` does not divide `Pell.minPellFourN p`.
(As remarked in `arXiv:2404.03970` Section 3, Reinhart 2024 exhibited a counterexample prime
`p ≡ 3 [MOD 4]`.) -/
def MordellAACConjecture : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p ∣ Pell.minPellFourN p)

/-- Defining equivalence for `MordellAACConjecture`. -/
@[simp, grind =]
theorem mordellAACConjecture_iff :
    MordellAACConjecture ↔
      ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p ∣ Pell.minPellFourN p) :=
  Iff.rfl

/-- Integer norm sign `ε ∈ {1, -1}` of a `±4` Pell solution `(t, u)` satisfying
`t ^ 2 - d * u ^ 2 = 4 * ε`. -/
def pellFourNormSign (d t u : ℤ) : ℤ :=
  (t ^ 2 - d * u ^ 2) / 4

/-- First Lucas--Pell coordinate `t_k` defined by the linear recurrence
`t_{k+2} = t * t_{k+1} - ε * t_k` with `t_0 = 2`, `t_1 = t`, representing
`((t + u * √d) / 2) ^ k = (t_k + u_k * √d) / 2`. -/
def pellFourSeqM (t ε : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => t
  | k + 2 => t * pellFourSeqM t ε (k + 1) - ε * pellFourSeqM t ε k

/-- Second Lucas--Pell coordinate `u_k` defined by the linear recurrence
`u_{k+2} = t * u_{k+1} - ε * u_k` with `u_0 = 0`, `u_1 = u`, representing
`((t + u * √d) / 2) ^ k = (t_k + u_k * √d) / 2`. -/
def pellFourSeqN (t u ε : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => u
  | k + 2 => t * pellFourSeqN t u ε (k + 1) - ε * pellFourSeqN t u ε k

@[simp, grind =]
lemma pellFourSeqM_zero (t ε : ℤ) : pellFourSeqM t ε 0 = 2 := rfl

@[simp, grind =]
lemma pellFourSeqM_one (t ε : ℤ) : pellFourSeqM t ε 1 = t := rfl

lemma pellFourSeqM_add_two (t ε : ℤ) (k : ℕ) :
    pellFourSeqM t ε (k + 2) = t * pellFourSeqM t ε (k + 1) - ε * pellFourSeqM t ε k := rfl

@[simp, grind =]
lemma pellFourSeqN_zero (t u ε : ℤ) : pellFourSeqN t u ε 0 = 0 := rfl

@[simp, grind =]
lemma pellFourSeqN_one (t u ε : ℤ) : pellFourSeqN t u ε 1 = u := rfl

lemma pellFourSeqN_add_two (t u ε : ℤ) (k : ℕ) :
    pellFourSeqN t u ε (k + 2) = t * pellFourSeqN t u ε (k + 1) - ε * pellFourSeqN t u ε k := rfl

/-- Exact algebraic power identity `((t + u * √d) / 2) ^ k = (t_k + u_k * √d) / 2` in `ℝ`
whenever `t ^ 2 - d * u ^ 2 = 4 * ε`. -/
theorem quadraticUnit_pow_eq_pellFourSeq {d : ℕ} {t u ε : ℤ}
    (hsol : t ^ 2 - (d : ℤ) * u ^ 2 = 4 * ε) :
    ∀ k : ℕ,
      (((t : ℝ) + (u : ℝ) * Real.sqrt (d : ℝ)) / 2) ^ k =
        ((pellFourSeqM t ε k : ℝ) + (pellFourSeqN t u ε k : ℝ) * Real.sqrt (d : ℝ)) / 2 := by
  have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  have hsolR : (t : ℝ) ^ 2 - (d : ℝ) * (u : ℝ) ^ 2 = 4 * (ε : ℝ) := by exact_mod_cast hsol
  have hquad :
      (((t : ℝ) + (u : ℝ) * Real.sqrt (d : ℝ)) / 2) ^ 2 =
        (t : ℝ) * (((t : ℝ) + (u : ℝ) * Real.sqrt (d : ℝ)) / 2) - (ε : ℝ) := by
    linear_combination (1 / 4 : ℝ) * ((u : ℝ) ^ 2 * hsq - hsolR)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · simp
    · have hpow : (((t : ℝ) + (u : ℝ) * Real.sqrt (d : ℝ)) / 2) ^ (k + 1 + 1) =
          (t : ℝ) * (((t : ℝ) + (u : ℝ) * Real.sqrt (d : ℝ)) / 2) ^ (k + 1) -
            (ε : ℝ) * (((t : ℝ) + (u : ℝ) * Real.sqrt (d : ℝ)) / 2) ^ k := by
        calc _ = (((t : ℝ) + (u : ℝ) * Real.sqrt (d : ℝ)) / 2) ^ k *
                  (((t : ℝ) + (u : ℝ) * Real.sqrt (d : ℝ)) / 2) ^ 2 := by ring
          _ = (((t : ℝ) + (u : ℝ) * Real.sqrt (d : ℝ)) / 2) ^ k *
                ((t : ℝ) * (((t : ℝ) + (u : ℝ) * Real.sqrt (d : ℝ)) / 2) - (ε : ℝ)) := by
              rw [hquad]
          _ = _ := by ring
      rw [hpow, ih (k + 1) (by omega), ih k (by omega)]
      simp only [pellFourSeqM_add_two, pellFourSeqN_add_two, Int.cast_sub, Int.cast_mul]
      ring

/-- Every power `(t_k, u_k)` satisfies the `±4` Pell equation
`t_k ^ 2 - d * u_k ^ 2 = 4 * ε ^ k`. -/
theorem pellFourSeq_pell_eq {d : ℕ} {t u ε : ℤ}
    (hsol : t ^ 2 - (d : ℤ) * u ^ 2 = 4 * ε) :
    ∀ k : ℕ, pellFourSeqM t ε k ^ 2 - (d : ℤ) * pellFourSeqN t u ε k ^ 2 = 4 * ε ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · simpa using hsol
    · simp only [pellFourSeqM_add_two, pellFourSeqN_add_two]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      -- Auxiliary cross-term identity: t_m * t_{m+1} - d * u_m * u_{m+1} = 2 * t * ε ^ m.
      have hcross : ∀ m ≤ k,
          pellFourSeqM t ε m * pellFourSeqM t ε (m + 1) -
            (d : ℤ) * pellFourSeqN t u ε m * pellFourSeqN t u ε (m + 1) = 2 * t * ε ^ m := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ihm =>
          simp only [pellFourSeqM_add_two, pellFourSeqN_add_two]
          have hm1 := ih (m + 1) (by omega)
          have hprev := ihm (by omega)
          linear_combination t * hm1 - ε * hprev + (0 : ℤ) * hsol
      have hc := hcross k le_rfl
      linear_combination t ^ 2 * h1 + ε ^ 2 * h0 - 2 * t * ε * hc

private lemma pellFourSeqN_congr_mod {p : ℕ} {t u ε : ℤ}
    (hfour : (t ^ 2 - 4 * ε) % (p : ℤ) = 0) :
    ∀ k : ℕ, 1 ≤ k →
      ((2 : ℤ) ^ (k - 1) * pellFourSeqN t u ε k - (k : ℤ) * t ^ (k - 1) * u) % (p : ℤ) = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · omega
    · simp
    · rcases k with _ | k
      · have h0 : (2 : ℤ) ^ (0 + 1 + 1 - 1) * pellFourSeqN t u ε (0 + 1 + 1) -
            ((0 + 1 + 1 : ℕ) : ℤ) * t ^ (0 + 1 + 1 - 1) * u = 0 := by
          simp [pellFourSeqN_add_two]; ring
        rw [h0]
        exact Int.zero_emod _
      · have ih1 := ih (k + 2) (by omega) (by omega)
        have ih0 := ih (k + 1) (by omega) (by omega)
        have hsub : k + 1 + 1 + 1 - 1 = k + 2 := by omega
        rw [hsub, pellFourSeqN_add_two t u ε (k + 1)]
        have hrel : (2 : ℤ) ^ (k + 2) *
              (t * pellFourSeqN t u ε (k + 2) - ε * pellFourSeqN t u ε (k + 1)) -
            ((k + 3 : ℕ) : ℤ) * t ^ (k + 2) * u =
            2 * t * ((2 : ℤ) ^ (k + 1) * pellFourSeqN t u ε (k + 2) -
              ((k + 2 : ℕ) : ℤ) * t ^ (k + 1) * u) -
            4 * ε * ((2 : ℤ) ^ k * pellFourSeqN t u ε (k + 1) -
              ((k + 1 : ℕ) : ℤ) * t ^ k * u) +
            ((k + 1 : ℕ) : ℤ) * t ^ k * u * (t ^ 2 - 4 * ε) := by
          push_cast
          ring
        rw [hrel]
        obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero ih1
        obtain ⟨q0, hq0⟩ := Int.dvd_of_emod_eq_zero ih0
        obtain ⟨qf, hqf⟩ := Int.dvd_of_emod_eq_zero hfour
        simp only [Nat.add_sub_cancel] at hq0
        rw [show k + 2 - 1 = k + 1 from rfl] at hq1
        rw [hq1, hq0, hqf]
        refine Int.emod_eq_zero_of_dvd
          ⟨2 * t * q1 - 4 * ε * q0 + ((k + 1 : ℕ) : ℤ) * t ^ k * u * qf, ?_⟩
        ring

/-- **Prime divisibility criterion for unit powers** (`arXiv:2404.03970`, Section 3):
for an odd prime `p` and `(t, u) = (Pell.minPellFourM p, Pell.minPellFourN p)`, writing
`ε_p ^ k = (t_k + u_k * √p) / 2` for `k ≥ 1`, we have `p ∣ u_k ↔ p ∣ k * u`. -/
theorem prime_dvd_pellFourSeqN_iff {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    {k : ℕ} (hk : 1 ≤ k) :
    let t : ℤ := (Pell.minPellFourM p : ℤ)
    let u : ℤ := (Pell.minPellFourN p : ℤ)
    let ε : ℤ := pellFourNormSign p t u
    (p : ℤ) ∣ pellFourSeqN t u ε k ↔ (p : ℤ) ∣ (k : ℤ) * u := by
  dsimp only
  have hnot_sq : ¬ IsSquare p := hp.not_isSquare
  have hsol_nat := Pell.isPellFourSol_minPellFour_of_not_isSquare hnot_sq
  have hsol_eq : (Pell.minPellFourM p : ℤ) ^ 2 - (p : ℤ) * (Pell.minPellFourN p : ℤ) ^ 2 =
      4 * pellFourNormSign p (Pell.minPellFourM p : ℤ) (Pell.minPellFourN p : ℤ) := by
    dsimp only [pellFourNormSign]
    rcases hsol_nat with ⟨_, _, hpos⟩ | ⟨_, _, hneg⟩
    · have hz : (Pell.minPellFourM p : ℤ) ^ 2 - (p : ℤ) * (Pell.minPellFourN p : ℤ) ^ 2 = 4 := by
        zify at hpos; omega
      omega
    · have hz : (Pell.minPellFourM p : ℤ) ^ 2 - (p : ℤ) * (Pell.minPellFourN p : ℤ) ^ 2 = -4 := by
        zify at hneg; omega
      omega
  have hfour : ((Pell.minPellFourM p : ℤ) ^ 2 -
      4 * pellFourNormSign p (Pell.minPellFourM p : ℤ) (Pell.minPellFourN p : ℤ)) %
        (p : ℤ) = 0 := by
    have heq : (Pell.minPellFourM p : ℤ) ^ 2 -
        4 * pellFourNormSign p (Pell.minPellFourM p : ℤ) (Pell.minPellFourN p : ℤ) =
        (p : ℤ) * (Pell.minPellFourN p : ℤ) ^ 2 := by linarith
    rw [heq]
    exact Int.mul_emod_right _ _
  have hcong := pellFourSeqN_congr_mod (u := (Pell.minPellFourN p : ℤ)) hfour k hk
  have hdvd_diff : (p : ℤ) ∣
      (2 : ℤ) ^ (k - 1) * pellFourSeqN (Pell.minPellFourM p : ℤ) (Pell.minPellFourN p : ℤ)
        (pellFourNormSign p (Pell.minPellFourM p : ℤ) (Pell.minPellFourN p : ℤ)) k -
      (k : ℤ) * (Pell.minPellFourM p : ℤ) ^ (k - 1) * (Pell.minPellFourN p : ℤ) :=
    Int.dvd_of_emod_eq_zero hcong
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_ndvd2 : ¬ ((p : ℤ) ∣ 2) := by
    intro h2
    have h2n : p ∣ 2 := Int.ofNat_dvd.mp h2
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) h2n
    have hge2 : 2 ≤ p := hp.two_le
    omega
  have hp_ndvd2pow : ¬ ((p : ℤ) ∣ (2 : ℤ) ^ (k - 1)) := fun h => hp_ndvd2 (hp_int.dvd_of_dvd_pow h)
  have hp_ndvdt : ¬ ((p : ℤ) ∣ (Pell.minPellFourM p : ℤ)) := by
    intro ht
    have h4_dvd : (p : ℤ) ∣
        4 * pellFourNormSign p (Pell.minPellFourM p : ℤ) (Pell.minPellFourN p : ℤ) := by
      rw [← hsol_eq]
      exact dvd_sub (dvd_pow ht (by decide)) (dvd_mul_right _ _)
    have heps : pellFourNormSign p (Pell.minPellFourM p : ℤ) (Pell.minPellFourN p : ℤ) = 1 ∨
        pellFourNormSign p (Pell.minPellFourM p : ℤ) (Pell.minPellFourN p : ℤ) = -1 := by
      dsimp only [pellFourNormSign]
      rcases hsol_nat with ⟨_, _, hpos⟩ | ⟨_, _, hneg⟩
      · left
        have hz : (Pell.minPellFourM p : ℤ) ^ 2 - (p : ℤ) * (Pell.minPellFourN p : ℤ) ^ 2 = 4 := by
          zify at hpos; omega
        omega
      · right
        have hz : (Pell.minPellFourM p : ℤ) ^ 2 - (p : ℤ) * (Pell.minPellFourN p : ℤ) ^ 2 = -4 := by
          zify at hneg; omega
        omega
    have h4 : (p : ℤ) ∣ (2 : ℤ) ^ 2 := by
      rcases heps with he1 | hem1
      · rw [he1, mul_one] at h4_dvd; exact h4_dvd
      · rw [hem1, mul_neg_one, dvd_neg] at h4_dvd; exact h4_dvd
    exact hp_ndvd2 (hp_int.dvd_of_dvd_pow h4)
  have hp_ndvdtpow : ¬ ((p : ℤ) ∣ (Pell.minPellFourM p : ℤ) ^ (k - 1)) :=
    fun h => hp_ndvdt (hp_int.dvd_of_dvd_pow h)
  constructor
  · intro h1
    have h2 : (p : ℤ) ∣
        (k : ℤ) * (Pell.minPellFourM p : ℤ) ^ (k - 1) * (Pell.minPellFourN p : ℤ) := by
      have heq : (k : ℤ) * (Pell.minPellFourM p : ℤ) ^ (k - 1) * (Pell.minPellFourN p : ℤ) =
          (2 : ℤ) ^ (k - 1) * pellFourSeqN (Pell.minPellFourM p : ℤ) (Pell.minPellFourN p : ℤ)
            (pellFourNormSign p (Pell.minPellFourM p : ℤ) (Pell.minPellFourN p : ℤ)) k -
          ((2 : ℤ) ^ (k - 1) * pellFourSeqN (Pell.minPellFourM p : ℤ) (Pell.minPellFourN p : ℤ)
            (pellFourNormSign p (Pell.minPellFourM p : ℤ) (Pell.minPellFourN p : ℤ)) k -
          (k : ℤ) * (Pell.minPellFourM p : ℤ) ^ (k - 1) * (Pell.minPellFourN p : ℤ)) := by ring
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_right h1 _) hdvd_diff
    rw [mul_right_comm] at h2
    exact (hp_int.dvd_mul.mp h2).resolve_right hp_ndvdtpow
  · intro h1
    have h2 : (p : ℤ) ∣ (2 : ℤ) ^ (k - 1) *
        pellFourSeqN (Pell.minPellFourM p : ℤ) (Pell.minPellFourN p : ℤ)
          (pellFourNormSign p (Pell.minPellFourM p : ℤ) (Pell.minPellFourN p : ℤ)) k := by
      have heq : (2 : ℤ) ^ (k - 1) *
          pellFourSeqN (Pell.minPellFourM p : ℤ) (Pell.minPellFourN p : ℤ)
            (pellFourNormSign p (Pell.minPellFourM p : ℤ) (Pell.minPellFourN p : ℤ)) k =
          ((2 : ℤ) ^ (k - 1) * pellFourSeqN (Pell.minPellFourM p : ℤ) (Pell.minPellFourN p : ℤ)
            (pellFourNormSign p (Pell.minPellFourM p : ℤ) (Pell.minPellFourN p : ℤ)) k -
          (k : ℤ) * (Pell.minPellFourM p : ℤ) ^ (k - 1) * (Pell.minPellFourN p : ℤ)) +
          (k : ℤ) * (Pell.minPellFourM p : ℤ) ^ (k - 1) * (Pell.minPellFourN p : ℤ) := by ring
      rw [heq]
      refine dvd_add hdvd_diff ?_
      rw [mul_right_comm]
      exact dvd_mul_of_dvd_left h1 _
    exact (hp_int.dvd_mul.mp h2).resolve_left hp_ndvd2pow

/-- **Equivalence with the unit-power formulation** (`arXiv:2404.03970`, Section 3):
for any odd prime `p`, `¬ (p ∣ Pell.minPellFourN p)` holds if and only if every positive power
`ε_p ^ k = (t_k + u_k * √p) / 2` (`k ≥ 1`) with `p ∣ u_k` has exponent `k` divisible by `p`. -/
theorem ankenyArtinChowla_iff_unit_power {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) :
    ¬ (p ∣ Pell.minPellFourN p) ↔
      ∀ k : ℕ, 1 ≤ k →
        let t : ℤ := (Pell.minPellFourM p : ℤ)
        let u : ℤ := (Pell.minPellFourN p : ℤ)
        let ε : ℤ := pellFourNormSign p t u
        (p : ℤ) ∣ pellFourSeqN t u ε k → p ∣ k := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  constructor
  · dsimp only
    intro hndvd k hk hdvdk
    have hiff := prime_dvd_pellFourSeqN_iff hp hp_odd hk
    dsimp only at hiff
    rw [hiff] at hdvdk
    have hp_ndvdu : ¬ ((p : ℤ) ∣ (Pell.minPellFourN p : ℤ)) :=
      fun h => hndvd (Int.ofNat_dvd.mp h)
    have hpk : (p : ℤ) ∣ (k : ℤ) := (hp_int.dvd_mul.mp hdvdk).resolve_right hp_ndvdu
    exact Int.ofNat_dvd.mp hpk
  · intro hpow hdvd
    have h1 := hpow 1 le_rfl (by simpa [pellFourSeqN_one] using Int.ofNat_dvd.mpr hdvd)
    exact hp.not_dvd_one h1

end ClassicalAAC

/-! ### Conjecture 3.1: Elliptic Curve Analogue of AAC (EC-AAC) -/

section EllipticCurveAAC

/-- **Conjecture 3.1 (EC-AAC) for `E_{p,2} : Y ^ 2 = X ^ 3 - 432 * p ^ 2`**
(`arXiv:2404.03970`, Section 3, Conjecture 3.1): if `p` is an odd prime, `P` is a generator of
`E_{p,2}(ℚ)` of infinite order, and `k ≥ 1` is a positive integer such that `Q = k • P` has
denominator `pointDenom Q` divisible by `p`, then `p ∣ k`. -/
def ECAACForCurve2 : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 2 →
    ∀ (P : (shortWeierstrassCurve ((-432 * (p : ℤ) ^ 2 : ℤ) : ℚ)).toAffine.Point),
      (∀ n : ℤ, n ≠ 0 → n • P ≠ 0) →
      AddSubgroup.zmultiples P = ⊤ →
      ∀ k : ℕ, 1 ≤ k → p ∣ pointDenom ((k : ℤ) • P) → p ∣ k

/-- **Conjecture 3.1 (EC-AAC) for `E_{p,4} : Y ^ 2 = X ^ 3 - 432 * p ^ 4`**
(`arXiv:2404.03970`, Section 3, Conjecture 3.1): if `p` is an odd prime, `P` is a generator of
`E_{p,4}(ℚ)` of infinite order, and `k ≥ 1` is a positive integer such that `Q = k • P` has
denominator `pointDenom Q` divisible by `p`, then `p ∣ k`. -/
def ECAACForCurve4 : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 2 →
    ∀ (P : (shortWeierstrassCurve ((-432 * (p : ℤ) ^ 4 : ℤ) : ℚ)).toAffine.Point),
      (∀ n : ℤ, n ≠ 0 → n • P ≠ 0) →
      AddSubgroup.zmultiples P = ⊤ →
      ∀ k : ℕ, 1 ≤ k → p ∣ pointDenom ((k : ℤ) • P) → p ∣ k

/-- **Conjecture 3.1 (EC-AAC)** (`arXiv:2404.03970`, Section 3, Conjecture 3.1): combined statement
for both families `E_{p,2} : Y ^ 2 = X ^ 3 - 432 * p ^ 2` and
`E_{p,4} : Y ^ 2 = X ^ 3 - 432 * p ^ 4`. -/
def EllipticCurveAACConjecture : Prop :=
  ECAACForCurve2 ∧ ECAACForCurve4

/-- Defining equivalence for `EllipticCurveAACConjecture`. -/
@[simp, grind =]
theorem ellipticCurveAACConjecture_iff :
    EllipticCurveAACConjecture ↔ ECAACForCurve2 ∧ ECAACForCurve4 :=
  Iff.rfl

/-- **Diophantine consequence of `p ∣ d` on `E_{p,2}` and `E_{p,4}`** (`arXiv:2404.03970`,
Section 3, line 203): for any odd prime `p`, if a nonzero rational point `Q` on
`E_{p,2} : Y ^ 2 = X ^ 3 - 432 * p ^ 2` (respectively `E_{p,4} : Y ^ 2 = X ^ 3 - 432 * p ^ 4`)
satisfies `p ∣ pointDenom Q`, then `walshTriple` yields a pairwise coprime integer solution
`(x, y, z)` to `x ^ 3 + y ^ 3 = p ^ 4 * z ^ 3` (respectively `x ^ 3 + y ^ 3 = p ^ 5 * z ^ 3`). -/
theorem walsh_ec_aac_diophantine_solutions {p : ℕ} (hp : p.Prime) :
    (∀ Q : (shortWeierstrassCurve ((-432 * (p : ℤ) ^ 2 : ℤ) : ℚ)).toAffine.Point,
      Q ≠ 0 → p ∣ pointDenom Q →
        let t := walshTriple p (pointNumX Q) (pointNumY Q) (pointDenom Q : ℤ)
        let z := t.2.2 / (p : ℤ)
        t.1 ^ 3 + t.2.1 ^ 3 = (p : ℤ) ^ 4 * z ^ 3 ∧
          0 < z ∧
          Nat.Coprime t.1.natAbs t.2.1.natAbs ∧
          Nat.Coprime t.2.1.natAbs z.natAbs ∧
          Nat.Coprime t.1.natAbs z.natAbs) ∧
    (∀ Q : (shortWeierstrassCurve ((-432 * (p : ℤ) ^ 4 : ℤ) : ℚ)).toAffine.Point,
      Q ≠ 0 → p ∣ pointDenom Q →
        let t := walshTriple (p ^ 2) (pointNumX Q) (pointNumY Q) (pointDenom Q : ℤ)
        let z := t.2.2 / (p : ℤ)
        t.1 ^ 3 + t.2.1 ^ 3 = (p : ℤ) ^ 5 * z ^ 3 ∧
          0 < z ∧
          Nat.Coprime t.1.natAbs t.2.1.natAbs ∧
          Nat.Coprime t.2.1.natAbs z.natAbs ∧
          Nat.Coprime t.1.natAbs z.natAbs) := by
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine ⟨fun Q hQ hpd => ?_, fun Q hQ hpd => ?_⟩
  · obtain ⟨hd_pos, _, _, _, _, hcop, heq_uvd⟩ := point_coords_lowest_terms hQ
    have heq_uvd' : pointNumY Q ^ 2 = pointNumX Q ^ 3 -
        432 * (p : ℤ) ^ 2 * (pointDenom Q : ℤ) ^ 6 := by
      linarith
    have hu_ne : pointNumX Q ≠ 0 := by
      intro hu0
      have hy0 : pointNumY Q ^ 2 = -432 * (p : ℤ) ^ 2 * (pointDenom Q : ℤ) ^ 6 := by
        rw [hu0] at heq_uvd'; linarith
      have hy_nonneg : 0 ≤ pointNumY Q ^ 2 := sq_nonneg _
      have hrhs_neg : -432 * (p : ℤ) ^ 2 * (pointDenom Q : ℤ) ^ 6 < 0 := by
        have hp_pos : (0 : ℤ) < (p : ℤ) ^ 2 := sq_pos_of_ne_zero hp_ne
        have hd_zpos : (0 : ℤ) < (pointDenom Q : ℤ) ^ 6 :=
          pow_pos (Int.natCast_pos.mpr hd_pos) 6
        nlinarith
      linarith
    obtain ⟨_, h2, _, _, h5, h6, h7, h8⟩ :=
      walshTriple_prime_pow_four hp (Int.natCast_pos.mpr hd_pos) hu_ne hcop heq_uvd'
        (Int.ofNat_dvd.mpr hpd)
    exact ⟨h2, h5, Int.isCoprime_iff_nat_coprime.mp h6,
      Int.isCoprime_iff_nat_coprime.mp h8, Int.isCoprime_iff_nat_coprime.mp h7⟩
  · obtain ⟨hd_pos, _, _, _, _, hcop, heq_uvd⟩ := point_coords_lowest_terms hQ
    have heq_uvd' : pointNumY Q ^ 2 = pointNumX Q ^ 3 -
        432 * (p : ℤ) ^ 4 * (pointDenom Q : ℤ) ^ 6 := by
      linarith
    have hu_ne : pointNumX Q ≠ 0 := by
      intro hu0
      have hy0 : pointNumY Q ^ 2 = -432 * (p : ℤ) ^ 4 * (pointDenom Q : ℤ) ^ 6 := by
        rw [hu0] at heq_uvd'; linarith
      have hy_nonneg : 0 ≤ pointNumY Q ^ 2 := sq_nonneg _
      have hrhs_neg : -432 * (p : ℤ) ^ 4 * (pointDenom Q : ℤ) ^ 6 < 0 := by
        have hp_pos : (0 : ℤ) < (p : ℤ) ^ 4 := pow_pos (Int.natCast_pos.mpr hp.pos) 4
        have hd_zpos : (0 : ℤ) < (pointDenom Q : ℤ) ^ 6 :=
          pow_pos (Int.natCast_pos.mpr hd_pos) 6
        nlinarith
      linarith
    obtain ⟨_, h2, _, _, h5, h6, h7, h8⟩ :=
      walshTriple_prime_pow_five hp (Int.natCast_pos.mpr hd_pos) hu_ne hcop heq_uvd'
        (Int.ofNat_dvd.mpr hpd)
    exact ⟨h2, h5, Int.isCoprime_iff_nat_coprime.mp h6,
      Int.isCoprime_iff_nat_coprime.mp h8, Int.isCoprime_iff_nat_coprime.mp h7⟩

end EllipticCurveAAC

/-! ### Composite Discriminant Example `d = 46` -/

section CompositeDiscriminantExample

private lemma forty_six_even_of_isPellFourSol {m n : ℕ} (h : Pell.IsPellFourSol 46 m n) :
    ∃ x y : ℕ, m = 2 * x ∧ n = 2 * y ∧ 1 ≤ x ∧ 1 ≤ y ∧ x ^ 2 = 46 * y ^ 2 + 1 := by
  have hm_even : Even m := by
    rcases Nat.even_or_odd m with hev | ⟨k, rfl⟩
    · exact hev
    · exfalso
      have hk2 : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
      rcases h with ⟨_, _, hpos⟩ | ⟨_, _, hneg⟩ <;> omega
  obtain ⟨x, rfl⟩ := hm_even
  have hx2 : (x + x) ^ 2 = 4 * x ^ 2 := by ring
  have hn_even : Even n := by
    rcases Nat.even_or_odd n with hev | ⟨k, rfl⟩
    · exact hev
    · exfalso
      have hk2 : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
      rcases h with ⟨_, _, hpos⟩ | ⟨_, _, hneg⟩ <;> omega
  obtain ⟨y, rfl⟩ := hn_even
  have hy2 : (y + y) ^ 2 = 4 * y ^ 2 := by ring
  refine ⟨x, y, by omega, by omega, ?_, ?_, ?_⟩
  · rcases h with ⟨hm1, _, _⟩ | ⟨hm1, _, _⟩ <;> omega
  · rcases h with ⟨_, hn1, _⟩ | ⟨_, hn1, _⟩ <;> omega
  · rcases h with ⟨_, _, hpos⟩ | ⟨_, _, hneg⟩
    · omega
    · exfalso
      have hx_div : x = 23 * (x / 23) + x % 23 := (Nat.div_add_mod x 23).symm
      have hsq23 : x ^ 2 =
          23 * (23 * (x / 23) ^ 2 + 2 * (x / 23) * (x % 23)) + (x % 23) ^ 2 := by
        conv_lhs => rw [hx_div]
        ring
      have hmod23 : (x % 23) ^ 2 % 23 = 22 := by omega
      have hlt23 : x % 23 < 23 := Nat.mod_lt x (by decide)
      generalize x % 23 = r at hlt23 hmod23
      interval_cases r <;> omega

private def isResidue46 (m y : ℕ) : Bool :=
  (List.range m).any fun r => r ^ 2 % m == (46 * (y % m) ^ 2 + 1) % m

private lemma isResidue46_of_pell_one {x y m : ℕ} (hm : 0 < m) (h : x ^ 2 = 46 * y ^ 2 + 1) :
    isResidue46 m y = true := by
  rw [isResidue46, List.any_eq_true]
  refine ⟨x % m, List.mem_range.mpr (Nat.mod_lt x hm), beq_iff_eq.mpr ?_⟩
  have hmod : x ^ 2 % m = (46 * y ^ 2 + 1) % m := congrArg (· % m) h
  simpa [Nat.pow_mod, Nat.add_mod, Nat.mul_mod] using hmod

/-- **Concrete composite discriminant example `d = 46`** (`arXiv:2404.03970`, Section 3, line 210):
the fundamental unit of `ℚ(√46)` is `(48670 + 7176 * √46) / 2 = 24335 + 3588 * √46`
(`Pell.minPellFourM 46 = 48670`, `Pell.minPellFourN 46 = 7176`), and `46 ∣ Pell.minPellFourN 46`
(`7176 = 46 * 156`). -/
theorem composite_discr_forty_six_fundamental_unit :
    Pell.minPellFourM 46 = 48670 ∧
      Pell.minPellFourN 46 = 7176 ∧
      46 ∣ Pell.minPellFourN 46 := by
  have hsol_48670 : Pell.IsPellFourSol 46 48670 7176 :=
    Or.inl ⟨by decide, by decide, by decide⟩
  have hminM : Pell.minPellFourM 46 = 48670 := by
    rw [Pell.minPellFourM_def]
    refine le_antisymm (Nat.sInf_le ⟨7176, hsol_48670⟩) ?_
    obtain ⟨n, hn⟩ := Nat.sInf_mem (s := {m | ∃ n, Pell.IsPellFourSol 46 m n})
      ⟨48670, 7176, hsol_48670⟩
    obtain ⟨x, y, hm_eq, _, _, hy1, hxy⟩ := forty_six_even_of_isPellFourSol hn
    by_contra hlt
    have hy_lt : y < 3588 := by nlinarith
    have hcheck :
        ((List.range 60).all fun q =>
          (List.range 60).all fun r =>
            let y₀ := 60 * q + r
            y₀ == 0 || 3588 ≤ y₀ ||
              !([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].all
                fun m => isResidue46 m y₀)) = true := by
      decide
    have hq_all := List.all_eq_true.mp hcheck (y / 60) (List.mem_range.mpr (by omega))
    have hy_all := List.all_eq_true.mp hq_all (y % 60)
      (List.mem_range.mpr (Nat.mod_lt y (by decide)))
    dsimp only at hy_all
    rw [Nat.div_add_mod y 60] at hy_all
    have hy_ne0 : (y == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hy_not_ge : decide (3588 ≤ y) = false := decide_eq_false (by omega)
    rw [hy_ne0, hy_not_ge, Bool.false_or, Bool.false_or, Bool.not_eq_true'] at hy_all
    have hm_true :
        ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].all
          fun m => isResidue46 m y) = true := by
      rw [List.all_eq_true]
      intro m hm
      have hm_pos : 0 < m := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;> decide
      exact isResidue46_of_pell_one hm_pos hxy
    rw [hm_true] at hy_all
    exact Bool.false_ne_true hy_all.symm
  have hminN : Pell.minPellFourN 46 = 7176 := by
    rw [Pell.minPellFourN_def, hminM]
    refine le_antisymm (Nat.sInf_le hsol_48670) ?_
    have hn := Nat.sInf_mem (s := {n | Pell.IsPellFourSol 46 48670 n}) ⟨7176, hsol_48670⟩
    rcases hn with ⟨_, _, hpos⟩ | ⟨_, _, hneg⟩ <;> nlinarith
  refine ⟨hminM, hminN, ?_⟩
  rw [hminN]
  decide

end CompositeDiscriminantExample

end Papers.arxiv_2404_03970
