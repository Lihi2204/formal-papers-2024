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
2. **Unit-power and arbitrary-unit equivalences (`pellFourSeqM`, `pellFourSeqN`,
   `prime_dvd_pellFourSeqN_iff`, `ankenyArtinChowla_iff_unit_power`,
   `ankenyArtinChowla_iff_quadratic_unit`)**: for any odd prime $p$ and any positive power
   $\varepsilon_p^k = (t_k + u_k \sqrt{p})/2$ ($k \ge 1$), we prove $p \mid u_k$ iff
   $p \mid k \cdot u$, establishing the equivalence between $p \nmid u$ and both the unit-power
   statement and the arbitrary-unit statement over all units $(a + b\sqrt{p})/2 > 1$ of
   $\mathcal{O}_{\mathbb{Q}(\sqrt{p})}$ with $p \mid b$.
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
  `Papers.arxiv_2404_03970.ankenyArtinChowla_iff_unit_power`,
  `Papers.arxiv_2404_03970.ankenyArtinChowla_iff_quadratic_unit`: Lucas--Pell power sequences and
  the exact equivalences between AAC, the unit-power formulation, and the arbitrary-unit
  formulation.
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
  - Equivalent formulation via unit powers and arbitrary quadratic units: `pellFourSeqM`,
    `pellFourSeqN`, `prime_dvd_pellFourSeqN_iff`, `ankenyArtinChowla_iff_unit_power`,
    `ankenyArtinChowla_iff_quadratic_unit`.
  - Conjecture 3.1 (EC-AAC): `ECAACForCurve2`, `ECAACForCurve4`, `EllipticCurveAACConjecture`,
    `walsh_ec_aac_diophantine_solutions`.
  - Composite discriminant $d = 46$: `composite_discr_forty_six_fundamental_unit`.

## Formalization Notes

None.
-/

public section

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
@[grind =]
theorem ankenyArtinChowlaConjecture_iff :
    AnkenyArtinChowlaConjecture ↔
      ∀ p : ℕ, p.Prime → p % 4 = 1 → ¬ (p ∣ Pell.minPellFourN p) := by
  unfold AnkenyArtinChowlaConjecture
  exact Iff.rfl

/-- **Mordell's extension of the AAC conjecture** (`arXiv:2404.03970`, Section 3; Mordell 1961):
for every prime `p ≡ 3 [MOD 4]`, `p` does not divide `Pell.minPellFourN p`.
(As remarked in `arXiv:2404.03970` Section 3, Reinhart 2024 exhibited a counterexample prime
`p ≡ 3 [MOD 4]`.) -/
def MordellAACConjecture : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p ∣ Pell.minPellFourN p)

/-- Defining equivalence for `MordellAACConjecture`. -/
@[grind =]
theorem mordellAACConjecture_iff :
    MordellAACConjecture ↔
      ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p ∣ Pell.minPellFourN p) := by
  unfold MordellAACConjecture
  exact Iff.rfl

/-- Integer norm sign `ε ∈ {1, -1}` of a `±4` Pell solution `(t, u)` satisfying
`t ^ 2 - d * u ^ 2 = 4 * ε`. -/
@[expose] def pellFourNormSign (d t u : ℤ) : ℤ :=
  (t ^ 2 - d * u ^ 2) / 4

/-- First Lucas--Pell coordinate `t_k` defined by the linear recurrence
`t_{k+2} = t * t_{k+1} - ε * t_k` with `t_0 = 2`, `t_1 = t`, representing
`((t + u * √d) / 2) ^ k = (t_k + u_k * √d) / 2`. -/
@[expose] def pellFourSeqM (t ε : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => t
  | k + 2 => t * pellFourSeqM t ε (k + 1) - ε * pellFourSeqM t ε k

/-- Second Lucas--Pell coordinate `u_k` defined by the linear recurrence
`u_{k+2} = t * u_{k+1} - ε * u_k` with `u_0 = 0`, `u_1 = u`, representing
`((t + u * √d) / 2) ^ k = (t_k + u_k * √d) / 2`. -/
@[expose] def pellFourSeqN (t u ε : ℤ) : ℕ → ℤ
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

private lemma isIntegral_rat_iff_int {q : ℚ} (hq : IsIntegral ℤ (q : ℝ)) :
    ∃ z : ℤ, (z : ℚ) = q := by
  have hq' : IsIntegral ℤ q := by
    rwa [show (q : ℝ) = algebraMap ℚ ℝ q from rfl, isIntegral_algebraMap_iff] at hq
  exact IsIntegrallyClosed.isIntegral_iff.mp hq'

private lemma quad_pow_conj_eq (p : ℕ) (r s : ℚ) :
    ∀ n : ℕ, ∃ R S : ℚ,
      ((r : ℝ) + (s : ℝ) * Real.sqrt (p : ℝ)) ^ n = (R : ℝ) + (S : ℝ) * Real.sqrt (p : ℝ) ∧
        ((r : ℝ) - (s : ℝ) * Real.sqrt (p : ℝ)) ^ n = (R : ℝ) - (S : ℝ) * Real.sqrt (p : ℝ)
  | 0 => ⟨1, 0, by simp, by simp⟩
  | n + 1 => by
    obtain ⟨R, S, h1, h2⟩ := quad_pow_conj_eq p r s n
    refine ⟨r * R + s * S * (p : ℚ), r * S + s * R, ?_, ?_⟩
    · rw [pow_succ, h1]
      have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
      push_cast
      linear_combination (s : ℝ) * (S : ℝ) * hsq
    · rw [pow_succ, h2]
      have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
      push_cast
      linear_combination (s : ℝ) * (S : ℝ) * hsq

private lemma quad_sum_conj_eq (p : ℕ) (r s : ℚ) (P : Polynomial ℤ) :
    ∀ Sset : Finset ℕ, ∃ R S : ℚ,
      ∑ i ∈ Sset, (P.coeff i : ℝ) * ((r : ℝ) + (s : ℝ) * Real.sqrt (p : ℝ)) ^ i =
        (R : ℝ) + (S : ℝ) * Real.sqrt (p : ℝ) ∧
      ∑ i ∈ Sset, (P.coeff i : ℝ) * ((r : ℝ) - (s : ℝ) * Real.sqrt (p : ℝ)) ^ i =
        (R : ℝ) - (S : ℝ) * Real.sqrt (p : ℝ) := by
  intro Sset
  induction Sset using Finset.induction with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | @insert i s' hi ih =>
    obtain ⟨R₁, S₁, h1, h2⟩ := ih
    obtain ⟨R₂, S₂, hp1, hp2⟩ := quad_pow_conj_eq p r s i
    refine ⟨R₁ + P.coeff i * R₂, S₁ + P.coeff i * S₂, ?_, ?_⟩
    · rw [Finset.sum_insert hi, h1, hp1]
      push_cast
      ring
    · rw [Finset.sum_insert hi, h2, hp2]
      push_cast
      ring

private lemma isPellFourSol_of_unit_integralClosure {p : ℕ} (hp : p.Prime)
    {a b : ℤ}
    (hu_gt : 1 < ((a : ℝ) + (b : ℝ) * Real.sqrt (p : ℝ)) / 2)
    (hu_unit : ∃ hu : IsIntegral ℤ (((a : ℝ) + (b : ℝ) * Real.sqrt (p : ℝ)) / 2),
      IsUnit (⟨((a : ℝ) + (b : ℝ) * Real.sqrt (p : ℝ)) / 2, hu⟩ : integralClosure ℤ ℝ)) :
    a ^ 2 - (p : ℤ) * b ^ 2 = 4 ∨ a ^ 2 - (p : ℤ) * b ^ 2 = -4 := by
  set u : ℝ := ((a : ℝ) + (b : ℝ) * Real.sqrt (p : ℝ)) / 2
  set v : ℝ := ((a : ℝ) - (b : ℝ) * Real.sqrt (p : ℝ)) / 2
  obtain ⟨hu_int, ⟨u_unit, hu_eq⟩⟩ := hu_unit
  have hv_eq : v = (a : ℝ) - u := by dsimp only [u, v]; ring
  have hv_int : IsIntegral ℤ v := by
    rw [hv_eq]
    exact IsIntegral.sub (isIntegral_intCast a) hu_int
  have huv_eq : u * v = (((((a ^ 2 - (p : ℤ) * b ^ 2 : ℤ) : ℚ) / 4 : ℚ)) : ℝ) := by
    dsimp only [u, v]
    have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
    push_cast
    linear_combination -(b : ℝ) ^ 2 * hsq / 4
  have huv_int : IsIntegral ℤ (u * v) := hu_int.mul hv_int
  rw [huv_eq] at huv_int
  obtain ⟨k, hk⟩ := isIntegral_rat_iff_int huv_int
  have hD_eq : a ^ 2 - (p : ℤ) * b ^ 2 = 4 * k := by
    have hk' : ((a ^ 2 - (p : ℤ) * b ^ 2 : ℤ) : ℚ) = ((4 * k : ℤ) : ℚ) := by
      have h1 : (((a ^ 2 - (p : ℤ) * b ^ 2 : ℤ) : ℚ)) =
          4 * (((a ^ 2 - (p : ℤ) * b ^ 2 : ℤ) : ℚ) / 4) := by ring
      rw [h1, ← hk]
      push_cast; ring
    exact_mod_cast hk'
  have hk0 : k ≠ 0 := by
    intro hk0'
    rw [hk0', mul_zero] at hD_eq
    have hab : (a : ℝ) ^ 2 = (p : ℝ) * (b : ℝ) ^ 2 := by
      have : (a : ℤ) ^ 2 = (p : ℤ) * b ^ 2 := by linarith
      exact_mod_cast this
    by_cases hb0 : b = 0
    · rw [hb0, Int.cast_zero, zero_pow (by decide), mul_zero, sq_eq_zero_iff] at hab
      have ha0 : a = 0 := by exact_mod_cast hab
      have hu0 : u = 0 := by dsimp only [u]; rw [ha0, hb0]; simp
      linarith
    · have hirr := Nat.Prime.irrational_sqrt hp
      apply hirr
      have hb_ne : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb0
      have hsq_eq : Real.sqrt (p : ℝ) ^ 2 = ((a : ℝ) / (b : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg p), div_pow]
        field_simp [hb_ne]
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
      · exact ⟨(a : ℚ) / (b : ℚ), by push_cast; rw [hpos]⟩
      · exact ⟨-(a : ℚ) / (b : ℚ), by push_cast; rw [hneg]; ring⟩
  have hu_inv_eq : (↑((u_unit⁻¹ : (integralClosure ℤ ℝ)ˣ) : integralClosure ℤ ℝ) : ℝ) = u⁻¹ := by
    have hmul : (↑(u_unit : integralClosure ℤ ℝ) : ℝ) *
        (↑((u_unit⁻¹ : (integralClosure ℤ ℝ)ˣ) : integralClosure ℤ ℝ) : ℝ) = 1 := by
      have h1 : ((u_unit : integralClosure ℤ ℝ) *
          ((u_unit⁻¹ : (integralClosure ℤ ℝ)ˣ) : integralClosure ℤ ℝ)) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h2 := congrArg (fun x : integralClosure ℤ ℝ => (x : ℝ)) h1
      simpa only [MulMemClass.coe_mul, OneMemClass.coe_one] using h2
    have hu_val : (↑(u_unit : integralClosure ℤ ℝ) : ℝ) = u := congrArg Subtype.val hu_eq
    rw [hu_val] at hmul
    exact mul_left_cancel₀ (by linarith : u ≠ 0) (by rw [hmul, mul_inv_cancel₀ (by linarith)])
  have hu_inv_int : IsIntegral ℤ u⁻¹ := by
    rw [← hu_inv_eq]
    exact ((u_unit⁻¹ : (integralClosure ℤ ℝ)ˣ) : integralClosure ℤ ℝ).2
  have huv_k : u * v = (k : ℝ) := by
    rw [huv_eq, ← hk]
    push_cast
    ring
  have hv0 : v ≠ 0 := by
    intro hv0'
    rw [hv0', mul_zero] at huv_k
    exact hk0 (by exact_mod_cast huv_k.symm)
  have hu_inv_rs : u⁻¹ = (((a : ℚ) / (2 * k : ℚ) : ℚ) : ℝ) +
      (((-(b : ℚ) / (2 * k : ℚ) : ℚ) : ℝ)) * Real.sqrt (p : ℝ) := by
    have h1 : u * ((((a : ℚ) / (2 * k : ℚ) : ℚ) : ℝ) +
        (((-(b : ℚ) / (2 * k : ℚ) : ℚ) : ℝ)) * Real.sqrt (p : ℝ)) = 1 := by
      have h2 : (((a : ℚ) / (2 * k : ℚ) : ℚ) : ℝ) +
          (((-(b : ℚ) / (2 * k : ℚ) : ℚ) : ℝ)) * Real.sqrt (p : ℝ) = v / (k : ℝ) := by
        dsimp only [v]
        push_cast
        have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
        field_simp [hk_ne]
        ring
      rw [h2, mul_div_assoc', huv_k, div_self (Int.cast_ne_zero.mpr hk0)]
    exact mul_left_cancel₀ (by linarith : u ≠ 0) (by rw [mul_inv_cancel₀ (by linarith), h1])
  have hv_inv_rs : v⁻¹ = (((a : ℚ) / (2 * k : ℚ) : ℚ) : ℝ) -
      (((-(b : ℚ) / (2 * k : ℚ) : ℚ) : ℝ)) * Real.sqrt (p : ℝ) := by
    have h1 : v * ((((a : ℚ) / (2 * k : ℚ) : ℚ) : ℝ) -
        (((-(b : ℚ) / (2 * k : ℚ) : ℚ) : ℝ)) * Real.sqrt (p : ℝ)) = 1 := by
      have h2 : (((a : ℚ) / (2 * k : ℚ) : ℚ) : ℝ) -
          (((-(b : ℚ) / (2 * k : ℚ) : ℚ) : ℝ)) * Real.sqrt (p : ℝ) = u / (k : ℝ) := by
        dsimp only [u]
        push_cast
        have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
        field_simp [hk_ne]
        ring
      rw [h2, mul_div_assoc', mul_comm v u, huv_k, div_self (Int.cast_ne_zero.mpr hk0)]
    exact mul_left_cancel₀ hv0 (by rw [mul_inv_cancel₀ hv0, h1])
  have ⟨P, hP_monic, hP_eval⟩ := hu_inv_int
  obtain ⟨R, S, hRu, hRv⟩ :=
    quad_sum_conj_eq p ((a : ℚ) / (2 * k : ℚ)) (-(b : ℚ) / (2 * k : ℚ)) P
      (Finset.range (P.natDegree + 1))
  have halg : algebraMap ℤ ℝ = Int.castRingHom ℝ := RingHom.ext fun z => rfl
  have hPu : P.eval₂ (algebraMap ℤ ℝ) u⁻¹ = (R : ℝ) + (S : ℝ) * Real.sqrt (p : ℝ) := by
    rw [halg, Polynomial.eval₂_eq_sum_range, hu_inv_rs]
    simpa using hRu
  have hPv : P.eval₂ (algebraMap ℤ ℝ) v⁻¹ = (R : ℝ) - (S : ℝ) * Real.sqrt (p : ℝ) := by
    rw [halg, Polynomial.eval₂_eq_sum_range, hv_inv_rs]
    simpa using hRv
  have hRS0 : R = 0 ∧ S = 0 := by
    have h0 : (R : ℝ) + (S : ℝ) * Real.sqrt (p : ℝ) = 0 := by rw [← hPu, hP_eval]
    by_cases hS : S = 0
    · rw [hS, Rat.cast_zero, zero_mul, add_zero] at h0
      exact ⟨by exact_mod_cast h0, hS⟩
    · exfalso
      apply Nat.Prime.irrational_sqrt hp
      refine ⟨-R / S, ?_⟩
      have hSq : (S : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hS
      have hrat : Real.sqrt (p : ℝ) = -(R : ℝ) / (S : ℝ) := by
        field_simp [hSq]; linarith
      push_cast; rw [hrat]
  have hv_inv_int : IsIntegral ℤ v⁻¹ :=
    ⟨P, hP_monic, by rw [hPv, hRS0.1, hRS0.2]; simp⟩
  have hkinv_int : IsIntegral ℤ (((k : ℚ)⁻¹ : ℚ) : ℝ) := by
    have hmul_inv : (((k : ℚ)⁻¹ : ℚ) : ℝ) = u⁻¹ * v⁻¹ := by
      push_cast
      rw [← mul_inv, huv_k]
    rw [hmul_inv]
    exact IsIntegral.mul hu_inv_int hv_inv_int
  obtain ⟨z, hz⟩ := isIntegral_rat_iff_int hkinv_int
  have hzk : z * k = 1 := by
    have hq : (z : ℚ) * (k : ℚ) = 1 := by
      rw [hz, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hk0)]
    exact_mod_cast hq
  have hk_pm : k = 1 ∨ k = -1 := by
    have h1 := Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact hzk)
    exact h1
  rcases hk_pm with rfl | rfl <;> omega

private lemma exists_pow_quadraticFundamentalUnit_of_pellFour {p : ℕ} (hp : p.Prime)
    (hp_odd : p ≠ 2) {a b : ℤ}
    (hu_gt : 1 < ((a : ℝ) + (b : ℝ) * Real.sqrt (p : ℝ)) / 2)
    (hsol : a ^ 2 - (p : ℤ) * b ^ 2 = 4 ∨ a ^ 2 - (p : ℤ) * b ^ 2 = -4) :
    ∃ m : ℕ, 1 ≤ m ∧
      ((a : ℝ) + (b : ℝ) * Real.sqrt (p : ℝ)) / 2 = Pell.quadraticFundamentalUnit p ^ m := by
  set u : ℝ := ((a : ℝ) + (b : ℝ) * Real.sqrt (p : ℝ)) / 2
  set εp : ℝ := Pell.quadraticFundamentalUnit p
  have hnot_sq : ¬ IsSquare p := hp.not_isSquare
  have hεp_gt : 1 < εp := Pell.one_lt_quadraticFundamentalUnit_of_not_isSquare hnot_sq
  have hpow_unbdd : ∃ n : ℕ, u < εp ^ n := pow_unbounded_of_one_lt u hεp_gt
  classical
  set n : ℕ := Nat.find hpow_unbdd
  have hn_spec : u < εp ^ n := Nat.find_spec hpow_unbdd
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    have hn_eq0 : n = 0 := by omega
    rw [hn_eq0, pow_zero] at hn_spec
    linarith
  set m : ℕ := n - 1
  have hm_succ : m + 1 = n := Nat.sub_add_cancel hn_pos
  have hm_le : εp ^ m ≤ u := by
    by_contra hlt
    push Not at hlt
    have hlt' : m < n := by omega
    exact Nat.find_min hpow_unbdd hlt' hlt
  have hm_lt : u < εp ^ (m + 1) := by rwa [hm_succ]
  set t : ℤ := (Pell.minPellFourM p : ℤ)
  set u₀ : ℤ := (Pell.minPellFourN p : ℤ)
  set ε : ℤ := pellFourNormSign p t u₀
  have hsol_nat := Pell.isPellFourSol_minPellFour_of_not_isSquare hnot_sq
  have hsol_fund : t ^ 2 - (p : ℤ) * u₀ ^ 2 = 4 * ε := by
    dsimp only [t, u₀, ε, pellFourNormSign]
    rcases hsol_nat with ⟨_, _, hpos⟩ | ⟨_, _, hneg⟩
    · have hz : (Pell.minPellFourM p : ℤ) ^ 2 - (p : ℤ) * (Pell.minPellFourN p : ℤ) ^ 2 = 4 := by
        zify at hpos; omega
      omega
    · have hz : (Pell.minPellFourM p : ℤ) ^ 2 - (p : ℤ) * (Pell.minPellFourN p : ℤ) ^ 2 = -4 := by
        zify at hneg; omega
      omega
  have hε_pm : ε = 1 ∨ ε = -1 := by
    dsimp only [ε, pellFourNormSign]
    rcases hsol_nat with ⟨_, _, hpos⟩ | ⟨_, _, hneg⟩
    · left
      have hz : t ^ 2 - (p : ℤ) * u₀ ^ 2 = 4 := by
        dsimp only [t, u₀]; zify at hpos; omega
      rw [hz]; norm_num
    · right
      have hz : t ^ 2 - (p : ℤ) * u₀ ^ 2 = -4 := by
        dsimp only [t, u₀]; zify at hneg; omega
      rw [hz]; norm_num
  set tm : ℤ := pellFourSeqM t ε m
  set um : ℤ := pellFourSeqN t u₀ ε m
  have hpow_m : εp ^ m = ((tm : ℝ) + (um : ℝ) * Real.sqrt (p : ℝ)) / 2 :=
    quadraticUnit_pow_eq_pellFourSeq hsol_fund m
  have hsol_m : tm ^ 2 - (p : ℤ) * um ^ 2 = 4 * ε ^ m := pellFourSeq_pell_eq hsol_fund m
  have hεm_pm : ε ^ m = 1 ∨ ε ^ m = -1 := by
    rcases hε_pm with he | he <;> simp [he, neg_one_pow_eq_or]
  have hεp_pos : 0 < εp := by linarith
  have hpow_m_pos : 0 < εp ^ m := pow_pos hεp_pos m
  have hpow_inv : (εp ^ m)⁻¹ = ((ε ^ m * tm : ℤ) - (ε ^ m * um : ℤ) * Real.sqrt (p : ℝ)) / 2 := by
    have hmul : (((tm : ℝ) + (um : ℝ) * Real.sqrt (p : ℝ)) / 2) *
        (((ε ^ m * tm : ℤ) - (ε ^ m * um : ℤ) * Real.sqrt (p : ℝ)) / 2) = 1 := by
      have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
      have hsol_mr : (tm : ℝ) ^ 2 - (p : ℝ) * (um : ℝ) ^ 2 = 4 * (ε : ℝ) ^ m := by
        exact_mod_cast hsol_m
      have hε2 : ((ε : ℝ) ^ m) ^ 2 = 1 := by
        rcases hεm_pm with h | h <;>
          simp [show (ε : ℝ) ^ m = ((ε ^ m : ℤ) : ℝ) by push_cast; rfl, h]
      push_cast
      calc (((tm : ℝ) + (um : ℝ) * Real.sqrt (p : ℝ)) / 2) *
            (((ε : ℝ) ^ m * (tm : ℝ) - (ε : ℝ) ^ m * (um : ℝ) * Real.sqrt (p : ℝ)) / 2)
          = (ε : ℝ) ^ m * ((tm : ℝ) ^ 2 - (um : ℝ) ^ 2 * Real.sqrt (p : ℝ) ^ 2) / 4 := by ring
        _ = (ε : ℝ) ^ m * (4 * (ε : ℝ) ^ m) / 4 := by
            rw [hsq]; linear_combination (ε : ℝ) ^ m * hsol_mr / 4
        _ = ((ε : ℝ) ^ m) ^ 2 := by ring
        _ = 1 := hε2
    rw [← hpow_m] at hmul
    exact mul_left_cancel₀ hpow_m_pos.ne' (by rw [mul_inv_cancel₀ hpow_m_pos.ne', hmul])
  set y : ℝ := u * (εp ^ m)⁻¹
  have hy_ge : 1 ≤ y := by
    dsimp only [y]
    rwa [le_mul_inv_iff₀ hpow_m_pos, one_mul]
  have hy_lt : y < εp := by
    dsimp only [y]
    rw [mul_inv_lt_iff₀ hpow_m_pos, ← pow_succ']
    exact hm_lt
  by_cases hy1 : y = 1
  · have hu_eq : u = εp ^ m := by
      calc u = y * εp ^ m := by dsimp only [y]; rw [inv_mul_cancel_right₀ hpow_m_pos.ne']
        _ = εp ^ m := by rw [hy1, one_mul]
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have hm_eq0 : m = 0 := by omega
      rw [hm_eq0, pow_zero] at hu_eq
      linarith
    exact ⟨m, hm1, hu_eq⟩
  · exfalso
    have hy_gt : 1 < y := lt_of_le_of_ne hy_ge (Ne.symm hy1)
    have hp_mod2 : (p : ℤ) % 2 = 1 := by
      have hp2 := hp.eq_two_or_odd.resolve_left hp_odd
      omega
    have hab_par : a % 2 = b % 2 := by
      have ha2 : a ^ 2 % 2 = (p * b ^ 2) % 2 := by rcases hsol with h | h <;> omega
      have hsqa : a ^ 2 % 2 = a % 2 := by
        rcases Int.emod_two_eq_zero_or_one a with h | h <;> simp [sq, Int.mul_emod, h]
      have hsqb : b ^ 2 % 2 = b % 2 := by
        rcases Int.emod_two_eq_zero_or_one b with h | h <;> simp [sq, Int.mul_emod, h]
      rw [Int.mul_emod, hp_mod2, hsqb, one_mul, Int.emod_emod] at ha2
      omega
    have htm_par : tm % 2 = um % 2 := by
      have htm2 : tm ^ 2 % 2 = (p * um ^ 2) % 2 := by rcases hεm_pm with h | h <;> omega
      have hsqt : tm ^ 2 % 2 = tm % 2 := by
        rcases Int.emod_two_eq_zero_or_one tm with h | h <;> simp [sq, Int.mul_emod, h]
      have hsqu : um ^ 2 % 2 = um % 2 := by
        rcases Int.emod_two_eq_zero_or_one um with h | h <;> simp [sq, Int.mul_emod, h]
      rw [Int.mul_emod, hp_mod2, hsqu, one_mul, Int.emod_emod] at htm2
      omega
    have ha'_even : (2 : ℤ) ∣ ε ^ m * (a * tm - (p : ℤ) * b * um) := by
      refine Int.dvd_of_emod_eq_zero ?_
      have h1 : (a * tm - (p : ℤ) * b * um) % 2 = 0 := by
        rw [Int.sub_emod, Int.mul_emod a tm, Int.mul_emod ((p : ℤ) * b) um,
          Int.mul_emod (p : ℤ) b, hp_mod2, hab_par, htm_par]
        rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
          rcases Int.emod_two_eq_zero_or_one um with hu | hu <;>
          simp [hb, hu]
      rw [Int.mul_emod, h1, mul_zero, Int.zero_emod]
    have hb'_even : (2 : ℤ) ∣ ε ^ m * (b * tm - a * um) := by
      refine Int.dvd_of_emod_eq_zero ?_
      have h1 : (b * tm - a * um) % 2 = 0 := by
        rw [Int.sub_emod, Int.mul_emod b tm, Int.mul_emod a um, hab_par, htm_par]
        rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
          rcases Int.emod_two_eq_zero_or_one um with hu | hu <;>
          simp [hb, hu]
      rw [Int.mul_emod, h1, mul_zero, Int.zero_emod]
    set a' : ℤ := (ε ^ m * (a * tm - (p : ℤ) * b * um)) / 2
    set b' : ℤ := (ε ^ m * (b * tm - a * um)) / 2
    have hy_eq : y = ((a' : ℝ) + (b' : ℝ) * Real.sqrt (p : ℝ)) / 2 := by
      have ha'_real : (a' : ℝ) =
          ((ε : ℝ) ^ m * ((a : ℝ) * (tm : ℝ) - (p : ℝ) * (b : ℝ) * (um : ℝ))) / 2 := by
        have h1 : 2 * a' = ε ^ m * (a * tm - (p : ℤ) * b * um) := Int.mul_ediv_cancel' ha'_even
        have h1r : (2 : ℝ) * (a' : ℝ) =
            (ε : ℝ) ^ m * ((a : ℝ) * (tm : ℝ) - (p : ℝ) * (b : ℝ) * (um : ℝ)) := by
          exact_mod_cast h1
        linarith
      have hb'_real : (b' : ℝ) = ((ε : ℝ) ^ m * ((b : ℝ) * (tm : ℝ) - (a : ℝ) * (um : ℝ))) / 2 := by
        have h1 : 2 * b' = ε ^ m * (b * tm - a * um) := Int.mul_ediv_cancel' hb'_even
        have h1r : (2 : ℝ) * (b' : ℝ) =
            (ε : ℝ) ^ m * ((b : ℝ) * (tm : ℝ) - (a : ℝ) * (um : ℝ)) := by
          exact_mod_cast h1
        linarith
      dsimp only [y]
      rw [hpow_inv, ha'_real, hb'_real]
      have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
      dsimp only [u]
      push_cast
      calc (((a : ℝ) + (b : ℝ) * Real.sqrt (p : ℝ)) / 2) *
            (((ε : ℝ) ^ m * (tm : ℝ) - (ε : ℝ) ^ m * (um : ℝ) * Real.sqrt (p : ℝ)) / 2)
          = ((ε : ℝ) ^ m * ((a : ℝ) * (tm : ℝ) - (b : ℝ) * (um : ℝ) * Real.sqrt (p : ℝ) ^ 2) +
              (ε : ℝ) ^ m * ((b : ℝ) * (tm : ℝ) - (a : ℝ) * (um : ℝ)) * Real.sqrt (p : ℝ)) / 4 := by
            ring
        _ = ((ε : ℝ) ^ m * ((a : ℝ) * (tm : ℝ) - (p : ℝ) * (b : ℝ) * (um : ℝ)) / 2 +
              (ε : ℝ) ^ m * ((b : ℝ) * (tm : ℝ) - (a : ℝ) * (um : ℝ)) / 2 *
                Real.sqrt (p : ℝ)) / 2 := by rw [hsq]; ring
    have hsol_y : a' ^ 2 - (p : ℤ) * b' ^ 2 = 4 ∨ a' ^ 2 - (p : ℤ) * b' ^ 2 = -4 := by
      have ha'_mul : 2 * a' = ε ^ m * (a * tm - (p : ℤ) * b * um) := Int.mul_ediv_cancel' ha'_even
      have hb'_mul : 2 * b' = ε ^ m * (b * tm - a * um) := Int.mul_ediv_cancel' hb'_even
      have hident : 4 * (a' ^ 2 - (p : ℤ) * b' ^ 2) =
          (ε ^ m) ^ 2 * (a ^ 2 - (p : ℤ) * b ^ 2) * (tm ^ 2 - (p : ℤ) * um ^ 2) := by
        have h1 : 4 * (a' ^ 2 - (p : ℤ) * b' ^ 2) = (2 * a') ^ 2 - (p : ℤ) * (2 * b') ^ 2 := by ring
        rw [h1, ha'_mul, hb'_mul]
        ring
      have hεm2 : (ε ^ m) ^ 2 = 1 := by rcases hεm_pm with h | h <;> simp [h]
      rw [hεm2, one_mul, hsol_m] at hident
      rcases hsol with h4 | hm4 <;> rcases hεm_pm with he1 | hem1
      · left; rw [h4, he1] at hident; linarith
      · right; rw [h4, hem1] at hident; linarith
      · right; rw [hm4, he1] at hident; linarith
      · left; rw [hm4, hem1] at hident; linarith
    set v' : ℝ := ((a' : ℝ) - (b' : ℝ) * Real.sqrt (p : ℝ)) / 2
    have hyv' : y * v' = (a' ^ 2 - (p : ℤ) * b' ^ 2 : ℤ) / 4 := by
      rw [hy_eq]
      dsimp only [v']
      have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
      push_cast
      linear_combination -(b' : ℝ) ^ 2 * hsq / 4
    have hv'_abs : |v'| < 1 := by
      have hmul_abs : |y| * |v'| = 1 := by
        rw [← abs_mul, hyv']
        rcases hsol_y with h | h <;> rw [h] <;> norm_num
      have hy_pos : 0 < y := by linarith
      rw [abs_of_pos hy_pos] at hmul_abs
      have hv'_eq : |v'| = y⁻¹ := by
        exact mul_left_cancel₀ hy_pos.ne' (by rw [hmul_abs, mul_inv_cancel₀ hy_pos.ne'])
      rw [hv'_eq]
      exact inv_lt_one_of_one_lt₀ hy_gt
    have ha'_pos : 1 ≤ a' := by
      have h1 : -1 < v' := (abs_lt.mp hv'_abs).1
      have ha'_r : (a' : ℝ) = y + v' := by rw [hy_eq]; dsimp only [v']; ring
      have : (0 : ℝ) < (a' : ℝ) := by linarith
      exact_mod_cast (show (0 : ℤ) < a' by exact_mod_cast this)
    have hb'_pos : 1 ≤ b' := by
      have h1 : v' < 1 := (abs_lt.mp hv'_abs).2
      have hb'_r : (b' : ℝ) * Real.sqrt (p : ℝ) = y - v' := by rw [hy_eq]; dsimp only [v']; ring
      have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)
      have hb'_r_pos : 0 < (b' : ℝ) := by nlinarith
      exact_mod_cast (show (0 : ℤ) < b' by exact_mod_cast hb'_r_pos)
    have hsol_nat' : Pell.IsPellFourSol p a'.natAbs b'.natAbs := by
      rcases hsol_y with h | h
      · left
        refine ⟨by omega, by omega, ?_⟩
        zify
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
        linarith
      · right
        refine ⟨by omega, by omega, ?_⟩
        zify
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
        linarith
    have ht_le_a' : t ≤ a' := by
      have hmin : Pell.minPellFourM p ≤ a'.natAbs := by
        rw [Pell.minPellFourM_def]
        exact Nat.sInf_le ⟨b'.natAbs, hsol_nat'⟩
      zify at hmin
      rwa [abs_of_nonneg (by omega)] at hmin
    have hb'_lt_u0 : b' < u₀ := by
      by_contra hge
      have hle_r : (t : ℝ) ≤ (a' : ℝ) := by exact_mod_cast ht_le_a'
      have hle_b : (u₀ : ℝ) ≤ (b' : ℝ) := by exact_mod_cast (by omega : u₀ ≤ b')
      have hsqrt_nonneg : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
      have hle_y : εp ≤ y := by
        rw [hy_eq]
        change ((t : ℝ) + (u₀ : ℝ) * Real.sqrt (p : ℝ)) / 2 ≤
          ((a' : ℝ) + (b' : ℝ) * Real.sqrt (p : ℝ)) / 2
        nlinarith
      linarith
    have hu0_sq_sub : 3 ≤ u₀ ^ 2 - b' ^ 2 := by nlinarith
    have hp_ge3 : 3 ≤ (p : ℤ) := by
      have := hp.two_le
      omega
    have ht_nn : 0 ≤ t := Int.natCast_nonneg _
    have hineq : (p : ℤ) * (u₀ ^ 2 - b' ^ 2) ≤ 8 := by
      have ha2 : 0 ≤ a' ^ 2 - t ^ 2 := by nlinarith
      rcases hsol_y with hy4 | hym4 <;> rcases hsol_nat with ⟨_, _, hp4⟩ | ⟨_, _, hm4⟩
      · have htp : t ^ 2 - (p : ℤ) * u₀ ^ 2 = 4 := by zify at hp4; dsimp only [t, u₀]; linarith
        linarith
      · have htp : t ^ 2 - (p : ℤ) * u₀ ^ 2 = -4 := by zify at hm4; dsimp only [t, u₀]; linarith
        linarith
      · have htp : t ^ 2 - (p : ℤ) * u₀ ^ 2 = 4 := by zify at hp4; dsimp only [t, u₀]; linarith
        linarith
      · have htp : t ^ 2 - (p : ℤ) * u₀ ^ 2 = -4 := by zify at hm4; dsimp only [t, u₀]; linarith
        linarith
    nlinarith

/-- **Equivalence with the arbitrary-unit formulation** (`arXiv:2404.03970`, Section 3, line 198):
for any odd prime `p`, `¬ (p ∣ Pell.minPellFourN p)` holds if and only if every unit
`u = (a + b * √p) / 2 > 1` in `integralClosure ℤ ℝ` with `(p : ℤ) ∣ b` equals
`ε_p ^ (k * p)` for some positive integer `k`. -/
theorem ankenyArtinChowla_iff_quadratic_unit {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) :
    ¬ (p ∣ Pell.minPellFourN p) ↔
      ∀ a b : ℤ,
        let u : ℝ := ((a : ℝ) + (b : ℝ) * Real.sqrt (p : ℝ)) / 2
        1 < u →
        (∃ hu : IsIntegral ℤ u, IsUnit (⟨u, hu⟩ : integralClosure ℤ ℝ)) →
        (p : ℤ) ∣ b →
        ∃ k : ℕ, 1 ≤ k ∧ u = Pell.quadraticFundamentalUnit p ^ (k * p) := by
  have hnot_sq : ¬ IsSquare p := hp.not_isSquare
  set t : ℤ := (Pell.minPellFourM p : ℤ)
  set u₀ : ℤ := (Pell.minPellFourN p : ℤ)
  set ε : ℤ := pellFourNormSign p t u₀
  have hsol_nat := Pell.isPellFourSol_minPellFour_of_not_isSquare hnot_sq
  have hsol_fund : t ^ 2 - (p : ℤ) * u₀ ^ 2 = 4 * ε := by
    dsimp only [t, u₀, ε, pellFourNormSign]
    rcases hsol_nat with ⟨_, _, hpos⟩ | ⟨_, _, hneg⟩
    · have hz : (Pell.minPellFourM p : ℤ) ^ 2 - (p : ℤ) * (Pell.minPellFourN p : ℤ) ^ 2 = 4 := by
        zify at hpos; omega
      omega
    · have hz : (Pell.minPellFourM p : ℤ) ^ 2 - (p : ℤ) * (Pell.minPellFourN p : ℤ) ^ 2 = -4 := by
        zify at hneg; omega
      omega
  have hε_pm : ε = 1 ∨ ε = -1 := by
    dsimp only [ε, pellFourNormSign]
    rcases hsol_nat with ⟨_, _, hpos⟩ | ⟨_, _, hneg⟩
    · left
      have hz : t ^ 2 - (p : ℤ) * u₀ ^ 2 = 4 := by
        dsimp only [t, u₀]; zify at hpos; omega
      rw [hz]; norm_num
    · right
      have hz : t ^ 2 - (p : ℤ) * u₀ ^ 2 = -4 := by
        dsimp only [t, u₀]; zify at hneg; omega
      rw [hz]; norm_num
  constructor
  · intro hndvd a b u hu_gt hu_unit hpb
    have hsol := isPellFourSol_of_unit_integralClosure hp hu_gt hu_unit
    obtain ⟨m, hm1, hm_eq⟩ := exists_pow_quadraticFundamentalUnit_of_pellFour hp hp_odd hu_gt hsol
    have hpow_m : Pell.quadraticFundamentalUnit p ^ m =
        ((pellFourSeqM t ε m : ℝ) + (pellFourSeqN t u₀ ε m : ℝ) * Real.sqrt (p : ℝ)) / 2 :=
      quadraticUnit_pow_eq_pellFourSeq hsol_fund m
    have hb_eq : b = pellFourSeqN t u₀ ε m := by
      have heq_r : ((a : ℝ) + (b : ℝ) * Real.sqrt (p : ℝ)) / 2 =
          ((pellFourSeqM t ε m : ℝ) + (pellFourSeqN t u₀ ε m : ℝ) * Real.sqrt (p : ℝ)) / 2 := by
        rw [← hpow_m]; exact hm_eq
      have hlin : ((a - pellFourSeqM t ε m : ℤ) : ℝ) +
          ((b - pellFourSeqN t u₀ ε m : ℤ) : ℝ) * Real.sqrt (p : ℝ) = 0 := by
        push_cast; linarith
      by_contra hne
      have hne_z : b - pellFourSeqN t u₀ ε m ≠ 0 := sub_ne_zero.mpr hne
      apply Nat.Prime.irrational_sqrt hp
      refine ⟨-(a - pellFourSeqM t ε m : ℚ) / (b - pellFourSeqN t u₀ ε m : ℚ), ?_⟩
      have hne_r : ((b - pellFourSeqN t u₀ ε m : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne_z
      have hrat : Real.sqrt (p : ℝ) =
          -((a - pellFourSeqM t ε m : ℤ) : ℝ) / ((b - pellFourSeqN t u₀ ε m : ℤ) : ℝ) := by
        field_simp [hne_r]; linarith
      rw [hrat]; push_cast; ring
    rw [hb_eq] at hpb
    have hpm : p ∣ m := (ankenyArtinChowla_iff_unit_power hp hp_odd).mp hndvd m hm1 hpb
    obtain ⟨k, hk_eq⟩ := hpm
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      rw [this, mul_zero] at hk_eq
      omega
    refine ⟨k, hk1, ?_⟩
    change ((a : ℝ) + (b : ℝ) * Real.sqrt (p : ℝ)) / 2 =
      Pell.quadraticFundamentalUnit p ^ (k * p)
    rw [hm_eq, hk_eq, mul_comm]
  · intro hunit hdvd
    have hε_gt : 1 < Pell.quadraticFundamentalUnit p :=
      Pell.one_lt_quadraticFundamentalUnit_of_not_isSquare hnot_sq
    have hpoly : Pell.quadraticFundamentalUnit p ^ 2 -
        (t : ℝ) * Pell.quadraticFundamentalUnit p + (ε : ℝ) = 0 := by
      have hsqrt : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
      have hsol_r : (t : ℝ) ^ 2 - (p : ℝ) * (u₀ : ℝ) ^ 2 = 4 * (ε : ℝ) := by
        exact_mod_cast hsol_fund
      dsimp only [Pell.quadraticFundamentalUnit, t, u₀]
      linear_combination (u₀ : ℝ) ^ 2 * hsqrt / 4 - hsol_r / 4
    have hu_unit : ∃ hu : IsIntegral ℤ (Pell.quadraticFundamentalUnit p),
        IsUnit (⟨Pell.quadraticFundamentalUnit p, hu⟩ : integralClosure ℤ ℝ) :=
      ⟨Pell.isIntegral_int_of_quadratic_unit hpoly,
        Pell.isUnit_integralClosure_of_quadratic_unit hε_pm hpoly⟩
    obtain ⟨k, hk1, hpow⟩ := hunit t u₀ hε_gt hu_unit (Int.ofNat_dvd.mpr hdvd)
    have hpow' : Pell.quadraticFundamentalUnit p = Pell.quadraticFundamentalUnit p ^ (k * p) := hpow
    have hkp_gt : 1 < k * p := by nlinarith [hp.two_le]
    have hlt : Pell.quadraticFundamentalUnit p ^ 1 < Pell.quadraticFundamentalUnit p ^ (k * p) :=
      pow_lt_pow_right₀ hε_gt hkp_gt
    rw [pow_one] at hlt
    linarith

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

/-- Defining equivalence for `ECAACForCurve2`. -/
@[grind =]
theorem eCAACForCurve2_iff :
    ECAACForCurve2 ↔
      ∀ (p : ℕ), p.Prime → p ≠ 2 →
        ∀ (P : (shortWeierstrassCurve ((-432 * (p : ℤ) ^ 2 : ℤ) : ℚ)).toAffine.Point),
          (∀ n : ℤ, n ≠ 0 → n • P ≠ 0) →
          AddSubgroup.zmultiples P = ⊤ →
          ∀ k : ℕ, 1 ≤ k → p ∣ pointDenom ((k : ℤ) • P) → p ∣ k := by
  unfold ECAACForCurve2
  exact Iff.rfl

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

/-- Defining equivalence for `ECAACForCurve4`. -/
@[grind =]
theorem eCAACForCurve4_iff :
    ECAACForCurve4 ↔
      ∀ (p : ℕ), p.Prime → p ≠ 2 →
        ∀ (P : (shortWeierstrassCurve ((-432 * (p : ℤ) ^ 4 : ℤ) : ℚ)).toAffine.Point),
          (∀ n : ℤ, n ≠ 0 → n • P ≠ 0) →
          AddSubgroup.zmultiples P = ⊤ →
          ∀ k : ℕ, 1 ≤ k → p ∣ pointDenom ((k : ℤ) • P) → p ∣ k := by
  unfold ECAACForCurve4
  exact Iff.rfl

/-- **Conjecture 3.1 (EC-AAC)** (`arXiv:2404.03970`, Section 3, Conjecture 3.1): combined statement
for both families `E_{p,2} : Y ^ 2 = X ^ 3 - 432 * p ^ 2` and
`E_{p,4} : Y ^ 2 = X ^ 3 - 432 * p ^ 4`. -/
def EllipticCurveAACConjecture : Prop :=
  ECAACForCurve2 ∧ ECAACForCurve4

/-- Defining equivalence for `EllipticCurveAACConjecture`. -/
@[grind =]
theorem ellipticCurveAACConjecture_iff :
    EllipticCurveAACConjecture ↔ ECAACForCurve2 ∧ ECAACForCurve4 := by
  unfold EllipticCurveAACConjecture
  exact Iff.rfl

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
