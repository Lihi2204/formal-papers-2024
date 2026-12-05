module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "On Kepler's geometric
   approach to consonances", arXiv:2409.04119 (v1), https://arxiv.org/abs/2409.04119v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Papers.arxiv_2409_04119.MusicalIntervals

import Mathlib.Data.Int.Log
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Kepler Map, Denominator Monotonicity, Height, and Kepler Sequences

This module formalizes the Kepler map $K : \mathfrak{S} \to \mathfrak{S}$ sending a musical
interval $\sigma = [m_\sigma / n_\sigma]$ to $[(n_\sigma - m_\sigma) / m_\sigma]$, proves its
denominator monotonicity $\mathcal{N}(K(\sigma)) \le \mathcal{N}(\sigma)$ (with equality if and
only if $\sigma = \mathfrak{o}$) and finite termination at the octave $\mathfrak{o}$, defines the
height $\mathfrak{h}(\sigma) = \min\{\ell \in \mathbb{N}_0 : K^\ell(\sigma) = \mathfrak{o}\}$ and
the first and second Kepler sequences $\mathfrak{K}_1(\sigma), \mathfrak{K}_2(\sigma)$, and
evaluates them on the classical musical intervals. All results are proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2409_04119.keplerRatio`, `Papers.arxiv_2409_04119.kepler`: the Kepler ratio
  $(n_\sigma - m_\sigma) / m_\sigma \in \mathbb{Q}_+$ and Kepler map
  $K(\sigma) = [(n_\sigma - m_\sigma) / m_\sigma]$ on $\mathfrak{S}$.
* `Papers.arxiv_2409_04119.intervalDen_and_intervalNum_kepler_of_ne_octave`,
  `Papers.arxiv_2409_04119.intervalDen_comp_kepler`: explicit canonical fraction of $K(\sigma)$
  and monotonicity $\mathcal{N}(K(\sigma)) \le \mathcal{N}(\sigma)$ with equality iff
  $\sigma = \mathfrak{o}$.
* `Papers.arxiv_2409_04119.exists_pos_iterate_kepler_eq_octave`: finite termination
  $\exists \ell > 0, K^\ell(\sigma) = \mathfrak{o}$.
* `Papers.arxiv_2409_04119.height`, `Papers.arxiv_2409_04119.height_eq_sInf`,
  `Papers.arxiv_2409_04119.firstKeplerSeq`, `Papers.arxiv_2409_04119.secondKeplerSeq`: the
  height $\mathfrak{h}(\sigma)$ and the first and second Kepler sequences $\mathfrak{K}_1(\sigma)$
  and $\mathfrak{K}_2(\sigma)$.
* `Papers.arxiv_2409_04119.minorThird`, `Papers.arxiv_2409_04119.majorThird`,
  `Papers.arxiv_2409_04119.fourth`, `Papers.arxiv_2409_04119.fifth`,
  `Papers.arxiv_2409_04119.minorSixth`, `Papers.arxiv_2409_04119.majorSixth`: classical
  intervals and their Kepler sequences.

## Source correspondence

* Urs Frauenfelder, *On Kepler's geometric approach to consonances*, `arXiv:2409.04119v1`:
  * `main.tex` lines 84–96, equation `\label{pos}`: the Kepler map $K$ and positivity bounds
    $0 < (n_\sigma - m_\sigma) / m_\sigma \le 1$.
  * `main.tex` lines 98–167, Lemma `\label{mono}`, equations `\label{k1}`, `\label{fix}`:
    monotonicity of $\mathcal{N}$ under $K$.
  * `main.tex` lines 168–194, Corollary `\label{monocor}`: finite termination at $\mathfrak{o}$,
    height $\mathfrak{h}$, and first and second Kepler sequences $\mathfrak{K}_1, \mathfrak{K}_2$.
  * `main.tex` lines 195–229, equations `\label{k1sext}`–`\label{k2quarte}`: Kepler sequences of
    the minor sixth $[5/8]$, minor third $[5/6]$, and fourth $[3/4]$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_04119

/-! ### 1. The Kepler Map $K$ and Denominator Monotonicity -/

/-- For every musical interval $\sigma \in \mathfrak{S}$, the ratio
$(n_\sigma - m_\sigma) / m_\sigma$ is strictly positive. -/
theorem keplerRatio_pos (σ : MusicalInterval) :
    0 < ((intervalDen σ : ℚ) - (intervalNum σ : ℚ)) / (intervalNum σ : ℚ) := by
  have hm : (0 : ℚ) < (intervalNum σ : ℚ) := Nat.cast_pos.mpr (intervalNum_pos σ)
  have hlt : (intervalNum σ : ℚ) < (intervalDen σ : ℚ) :=
    Nat.cast_lt.mpr (intervalNum_lt_intervalDen σ)
  exact div_pos (sub_pos.mpr hlt) hm

/-- For every musical interval $\sigma \in \mathfrak{S}$, the ratio
$(n_\sigma - m_\sigma) / m_\sigma$ is at most $1$. -/
theorem keplerRatio_le_one (σ : MusicalInterval) :
    ((intervalDen σ : ℚ) - (intervalNum σ : ℚ)) / (intervalNum σ : ℚ) ≤ 1 := by
  have hm : (0 : ℚ) < (intervalNum σ : ℚ) := Nat.cast_pos.mpr (intervalNum_pos σ)
  have hle : (intervalDen σ : ℚ) ≤ 2 * (intervalNum σ : ℚ) := by
    exact_mod_cast intervalDen_le_two_mul_intervalNum σ
  rw [div_le_one hm]
  linarith

/-- For $\sigma \ne \mathfrak{o}$, the Kepler ratio $(n_\sigma - m_\sigma) / m_\sigma$ is
strictly less than $1$. -/
theorem keplerRatio_lt_one_of_ne_octave {σ : MusicalInterval} (hσ : σ ≠ octave) :
    ((intervalDen σ : ℚ) - (intervalNum σ : ℚ)) / (intervalNum σ : ℚ) < 1 := by
  have hm : (0 : ℚ) < (intervalNum σ : ℚ) := Nat.cast_pos.mpr (intervalNum_pos σ)
  have hlt : (intervalDen σ : ℚ) < 2 * (intervalNum σ : ℚ) := by
    exact_mod_cast intervalDen_lt_two_mul_intervalNum_of_ne_octave hσ
  rw [div_lt_one hm]
  linarith

/-- The positive rational ratio $(n_\sigma - m_\sigma) / m_\sigma \in \mathbb{Q}_+$ underlying
the Kepler map. -/
noncomputable def keplerRatio (σ : MusicalInterval) : PosRat :=
  ⟨((intervalDen σ : ℚ) - (intervalNum σ : ℚ)) / (intervalNum σ : ℚ), keplerRatio_pos σ⟩

/-- Coercion of `keplerRatio σ` to $\mathbb{Q}$. -/
@[simp]
theorem keplerRatio_coe (σ : MusicalInterval) :
    (keplerRatio σ : ℚ) =
      ((intervalDen σ : ℚ) - (intervalNum σ : ℚ)) / (intervalNum σ : ℚ) := by
  rfl

/-- The Kepler map $K : \mathfrak{S} \to \mathfrak{S}$ sending a musical interval $\sigma$ to
$[(n_\sigma - m_\sigma) / m_\sigma]$. -/
noncomputable def kepler (σ : MusicalInterval) : MusicalInterval :=
  mkInterval (keplerRatio σ)

/-- Explicit definition of the Kepler map in terms of `mkInterval` and `keplerRatio`. -/
theorem kepler_def (σ : MusicalInterval) : kepler σ = mkInterval (keplerRatio σ) := by rfl

/-- The octave $\mathfrak{o}$ is a fixed point of the Kepler map: $K(\mathfrak{o}) =
\mathfrak{o}$. -/
@[simp]
theorem kepler_octave : kepler octave = octave := by
  nth_rw 2 [octave_eq_mkInterval_one]
  rw [kepler_def, mkInterval_eq_mkInterval_iff, octaveRel_iff]
  exact ⟨0, by simp; norm_num⟩

/-- For $\sigma \ne \mathfrak{o}$, there exists a unique nonnegative integer $\ell \in
\mathbb{N}$ rescaling $(n_\sigma - m_\sigma) / m_\sigma$ by $2^\ell$ into $[1/2, 1)$. -/
theorem existsUnique_kepler_exponent {σ : MusicalInterval} (hσ : σ ≠ octave) :
    ∃! ℓ : ℕ,
      (1 / 2 : ℚ) ≤ (2 : ℚ) ^ ℓ * (keplerRatio σ : ℚ) ∧
      (2 : ℚ) ^ ℓ * (keplerRatio σ : ℚ) < 1 := by
  set r : ℚ := (keplerRatio σ : ℚ)
  have hr_pos : 0 < r := (keplerRatio σ).2
  have hr_lt : r < 1 := keplerRatio_lt_one_of_ne_octave hσ
  have h2_gt : 1 < (2 : ℕ) := by decide
  have hlog_le : (2 : ℚ) ^ Int.log 2 r ≤ r := Int.zpow_log_le_self h2_gt hr_pos
  have hlt_log : r < (2 : ℚ) ^ (Int.log 2 r + 1) := Int.lt_zpow_succ_log_self h2_gt r
  have hlog_neg : Int.log 2 r < 0 := by
    by_contra hge
    push Not at hge
    have : (1 : ℚ) ≤ (2 : ℚ) ^ Int.log 2 r := by
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hge
    linarith
  let ℓ : ℕ := (-(Int.log 2 r + 1)).toNat
  have hℓ_cast : (ℓ : ℤ) = -(Int.log 2 r + 1) := Int.toNat_of_nonneg (by omega)
  have hpow_eq : (2 : ℚ) ^ ℓ = (2 : ℚ) ^ (ℓ : ℤ) := (zpow_natCast (2 : ℚ) ℓ).symm
  have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ ℓ := pow_pos (by norm_num) ℓ
  refine ⟨ℓ, ⟨?_, ?_⟩, ?_⟩
  · have hmul : (2 : ℚ) ^ ℓ * (2 : ℚ) ^ Int.log 2 r = 1 / 2 := by
      rw [hpow_eq, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      have hexp : (ℓ : ℤ) + Int.log 2 r = -1 := by omega
      rw [hexp]
      norm_num
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left hlog_le hpow_pos.le
  · have hmul : (2 : ℚ) ^ ℓ * (2 : ℚ) ^ (Int.log 2 r + 1) = 1 := by
      rw [hpow_eq, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      have hexp : (ℓ : ℤ) + (Int.log 2 r + 1) = 0 := by omega
      rw [hexp, zpow_zero]
    rw [← hmul]
    exact mul_lt_mul_of_pos_left hlt_log hpow_pos
  · rintro ℓ' ⟨hlo', hhi'⟩
    have hlo : (1 / 2 : ℚ) ≤ (2 : ℚ) ^ ℓ * r := by
      have hmul : (2 : ℚ) ^ ℓ * (2 : ℚ) ^ Int.log 2 r = 1 / 2 := by
        rw [hpow_eq, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        have hexp : (ℓ : ℤ) + Int.log 2 r = -1 := by omega
        rw [hexp]
        norm_num
      rw [← hmul]
      exact mul_le_mul_of_nonneg_left hlog_le hpow_pos.le
    have hhi : (2 : ℚ) ^ ℓ * r < 1 := by
      have hmul : (2 : ℚ) ^ ℓ * (2 : ℚ) ^ (Int.log 2 r + 1) = 1 := by
        rw [hpow_eq, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        have hexp : (ℓ : ℤ) + (Int.log 2 r + 1) = 0 := by omega
        rw [hexp, zpow_zero]
      rw [← hmul]
      exact mul_lt_mul_of_pos_left hlt_log hpow_pos
    have hrel : (2 : ℚ) ^ ℓ' * r = (2 : ℚ) ^ ((ℓ' : ℤ) - (ℓ : ℤ)) * ((2 : ℚ) ^ ℓ * r) := by
      rw [← mul_assoc, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]
      have hne : (2 : ℚ) ^ ℓ ≠ 0 := hpow_pos.ne'
      field_simp
    have hdiff := zpow_two_eq_zero_of_mem_Ico hlo' hhi' hlo hhi hrel
    omega

/-- Coprimality of $m_\sigma$ and $n_\sigma - m_\sigma$ inherited from
$\mathrm{gcd}(n_\sigma, m_\sigma) = 1$. -/
theorem coprime_intervalNum_sub (σ : MusicalInterval) :
    Nat.Coprime (intervalNum σ) (intervalDen σ - intervalNum σ) := by
  have hle : intervalNum σ ≤ intervalDen σ := (intervalNum_lt_intervalDen σ).le
  exact (Nat.coprime_sub_self_right hle).mpr (coprime_intervalDen_intervalNum σ).symm

/-- Explicit canonical representation formula for $K(\sigma)$ when $\sigma \ne \mathfrak{o}$: if
$1/2 \le 2^\ell (n_\sigma - m_\sigma) / m_\sigma < 1$ and $m_\sigma = 2^k \mu$ with $\mu$ odd,
then $n_{K(\sigma)} = 2^{k - \ell} \mu$ and $m_{K(\sigma)} = 2^{\ell - k}(n_\sigma - m_\sigma)$
(where subtraction in $\mathbb{N}$ denotes $\max\{0, -\}$). -/
theorem intervalDen_and_intervalNum_kepler_of_ne_octave {σ : MusicalInterval}
    {ℓ k μ : ℕ}
    (hlo : (1 / 2 : ℚ) ≤
      (2 : ℚ) ^ ℓ * (((intervalDen σ : ℚ) - (intervalNum σ : ℚ)) / (intervalNum σ : ℚ)))
    (hhi : (2 : ℚ) ^ ℓ *
      (((intervalDen σ : ℚ) - (intervalNum σ : ℚ)) / (intervalNum σ : ℚ)) < 1)
    (hμ : Odd μ) (hm : intervalNum σ = 2 ^ k * μ) :
    intervalDen (kepler σ) = 2 ^ (k - ℓ) * μ ∧
      intervalNum (kepler σ) = 2 ^ (ℓ - k) * (intervalDen σ - intervalNum σ) := by
  set n := intervalDen σ
  set m := intervalNum σ
  have hm_lt_n : m < n := intervalNum_lt_intervalDen σ
  have hsub_pos : 0 < n - m := Nat.sub_pos_of_lt hm_lt_n
  have hμ_pos : 0 < μ := Odd.pos hμ
  have hm_pos' : 0 < 2 ^ (ℓ - k) * (n - m) := Nat.mul_pos (Nat.two_pow_pos _) hsub_pos
  have hn_pos' : 0 < 2 ^ (k - ℓ) * μ := Nat.mul_pos (Nat.two_pow_pos _) hμ_pos
  have hshort :
      (2 : ℚ) ^ ℓ * (((n : ℚ) - (m : ℚ)) / (m : ℚ)) =
        ((2 ^ (ℓ - k) * (n - m) : ℕ) : ℚ) / ((2 ^ (k - ℓ) * μ : ℕ) : ℚ) := by
    have hcast_sub : ((n - m : ℕ) : ℚ) = (n : ℚ) - (m : ℚ) := Nat.cast_sub hm_lt_n.le
    have hcast_m : (m : ℚ) = (2 : ℚ) ^ k * (μ : ℚ) := by
      rw [hm]
      push_cast
      rfl
    have hexp : (ℓ - k) + k = (k - ℓ) + ℓ := by omega
    have hpow : (2 : ℚ) ^ (ℓ - k) * (2 : ℚ) ^ k = (2 : ℚ) ^ (k - ℓ) * (2 : ℚ) ^ ℓ := by
      rw [← pow_add, ← pow_add, hexp]
    have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (intervalNum_pos σ).ne'
    have hμ_ne : (μ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hμ_pos.ne'
    have h2kℓ_ne : (2 : ℚ) ^ (k - ℓ) ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast [hcast_sub]
    rw [hcast_m]
    field_simp
    calc
      (2 : ℚ) ^ ℓ * ((n : ℚ) - (2 : ℚ) ^ k * (μ : ℚ)) * (2 : ℚ) ^ (k - ℓ)
          = ((2 : ℚ) ^ (k - ℓ) * (2 : ℚ) ^ ℓ) * ((n : ℚ) - (2 : ℚ) ^ k * (μ : ℚ)) := by ring
      _ = ((2 : ℚ) ^ (ℓ - k) * (2 : ℚ) ^ k) * ((n : ℚ) - (2 : ℚ) ^ k * (μ : ℚ)) := by rw [hpow]
      _ = (2 : ℚ) ^ k * ((n : ℚ) - (2 : ℚ) ^ k * (μ : ℚ)) * (2 : ℚ) ^ (ℓ - k) := by ring
  have hrelprim0 : Nat.Coprime m (n - m) := coprime_intervalNum_sub σ
  have hrelprim : Nat.Coprime μ (n - m) :=
    hrelprim0.coprime_dvd_left ⟨2 ^ k, by rw [hm, mul_comm]⟩
  have hcop : Nat.gcd (2 ^ (k - ℓ) * μ) (2 ^ (ℓ - k) * (n - m)) = 1 := by
    change Nat.Coprime (2 ^ (k - ℓ) * μ) (2 ^ (ℓ - k) * (n - m))
    by_cases hρ : k - ℓ = 0
    · rw [hρ, pow_zero, one_mul]
      have hμ2 : Nat.Coprime μ 2 := Nat.coprime_two_right.mpr hμ
      exact (hμ2.pow_right (ℓ - k)).mul_right hrelprim
    · have hτ : ℓ - k = 0 := by omega
      have hk_pos : 0 < k := by omega
      rw [hτ, pow_zero, one_mul]
      have h2_dvd_m : 2 ∣ m := by
        rw [hm]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 hk_pos.ne') μ
      have h2_not_dvd : ¬ 2 ∣ n - m := fun hdvd ↦
        Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) h2_dvd_m hdvd hrelprim0
      have h2_cop : Nat.Coprime 2 (n - m) :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2_not_dvd
      exact (h2_cop.pow_left (k - ℓ)).mul_left hrelprim
  have hrep : IsCanonicalRep (kepler σ) (2 ^ (ℓ - k) * (n - m)) (2 ^ (k - ℓ) * μ) := by
    rw [isCanonicalRep_iff]
    refine ⟨hm_pos', hn_pos', ?_, ?_, ?_, hcop⟩
    · rw [kepler_def, mkInterval_eq_mkInterval_iff, octaveRel_iff]
      refine ⟨-(ℓ : ℤ), ?_⟩
      rw [keplerRatio_coe, zpow_neg, zpow_natCast]
      change ((n : ℚ) - (m : ℚ)) / (m : ℚ) =
        ((2 : ℚ) ^ ℓ)⁻¹ * (((2 ^ (ℓ - k) * (n - m) : ℕ) : ℚ) / ((2 ^ (k - ℓ) * μ : ℕ) : ℚ))
      have hpow_ne : (2 : ℚ) ^ ℓ ≠ 0 := pow_ne_zero ℓ (by norm_num)
      rw [← hshort]
      field_simp
    · rwa [← hshort]
    · rwa [← hshort]
  exact (intervalNum_eq_and_intervalDen_eq_iff.mpr hrep).symm

/-- For every musical interval $\sigma \ne \mathfrak{o}$, the canonical denominator of $K(\sigma)$
divides the canonical numerator of $\sigma$ up to a power of $2$: there exists $j \in \mathbb{N}$
such that $2^j n_{K(\sigma)} = m_\sigma$. -/
theorem exists_two_pow_mul_intervalDen_kepler_eq_intervalNum {σ : MusicalInterval}
    (hσ : σ ≠ octave) :
    ∃ j : ℕ, 2 ^ j * intervalDen (kepler σ) = intervalNum σ := by
  obtain ⟨ℓ, ⟨hlo, hhi⟩, -⟩ := existsUnique_kepler_exponent hσ
  obtain ⟨k, μ, hμ, hm⟩ := Nat.exists_eq_two_pow_mul_odd (intervalNum_pos σ).ne'
  obtain ⟨hden, -⟩ := intervalDen_and_intervalNum_kepler_of_ne_octave hlo hhi hμ hm
  refine ⟨k - (k - ℓ), ?_⟩
  rw [hden, ← mul_assoc, ← pow_add]
  have hexp : k - (k - ℓ) + (k - ℓ) = k := by omega
  rw [hexp, hm]

/-- For every musical interval $\sigma \ne \mathfrak{o}$, the Kepler map strictly decreases the
canonical denominator: $\mathcal{N}(K(\sigma)) < \mathcal{N}(\sigma)$. -/
theorem intervalDen_kepler_lt_of_ne_octave {σ : MusicalInterval} (hσ : σ ≠ octave) :
    intervalDen (kepler σ) < intervalDen σ := by
  obtain ⟨j, hj⟩ := exists_two_pow_mul_intervalDen_kepler_eq_intervalNum hσ
  have hle : intervalDen (kepler σ) ≤ intervalNum σ := by
    rw [← hj]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j)
  exact lt_of_le_of_lt hle (intervalNum_lt_intervalDen σ)

/-- The canonical denominator map $\mathcal{N}$ is nonincreasing along the Kepler map:
$\mathcal{N}(K(\sigma)) \le \mathcal{N}(\sigma)$. -/
theorem intervalDen_kepler_le (σ : MusicalInterval) :
    intervalDen (kepler σ) ≤ intervalDen σ := by
  by_cases hσ : σ = octave
  · rw [hσ, kepler_octave]
  · exact (intervalDen_kepler_lt_of_ne_octave hσ).le

/-- Equality $\mathcal{N}(K(\sigma)) = \mathcal{N}(\sigma)$ holds if and only if $\sigma$ is the
octave $\mathfrak{o}$. -/
theorem intervalDen_kepler_eq_iff (σ : MusicalInterval) :
    intervalDen (kepler σ) = intervalDen σ ↔ σ = octave := by
  constructor
  · intro heq
    by_contra hσ
    exact (intervalDen_kepler_lt_of_ne_octave hσ).ne heq
  · rintro rfl
    rw [kepler_octave]

/-- Monotonicity of $\mathcal{N}$ under the Kepler map $K$: for every musical interval
$\sigma \in \mathfrak{S}$, $(\mathcal{N} \circ K)(\sigma) \le \mathcal{N}(\sigma)$, with equality
if and only if $\sigma = \mathfrak{o}$. -/
theorem intervalDen_comp_kepler (σ : MusicalInterval) :
    (intervalDen ∘ kepler) σ ≤ intervalDen σ ∧
      ((intervalDen ∘ kepler) σ = intervalDen σ ↔ σ = octave) :=
  ⟨intervalDen_kepler_le σ, intervalDen_kepler_eq_iff σ⟩

/-! ### 2. Finite Termination, Height $\mathfrak{h}$, and Kepler Sequences -/

private lemma exists_pos_iterate_intervalDen_le_two :
    ∀ (k : ℕ) (σ : MusicalInterval), intervalDen σ - 2 ≤ k →
      ∃ ℓ > 0, intervalDen (kepler^[ℓ] σ) ≤ 2
  | 0, σ, hk => by
    have h2 := two_le_intervalDen σ
    have hn2 : intervalDen σ = 2 := by omega
    have hσ : σ = octave := (eq_octave_iff_intervalDen_eq_two σ).mpr hn2
    exact ⟨1, Nat.one_pos, by simp [hσ]⟩
  | k + 1, σ, hk => by
    by_cases hσ : σ = octave
    · exact ⟨1, Nat.one_pos, by simp [hσ]⟩
    · have hlt := intervalDen_kepler_lt_of_ne_octave hσ
      have h2 := two_le_intervalDen (kepler σ)
      obtain ⟨ℓ, hℓ_pos, hℓ⟩ :=
        exists_pos_iterate_intervalDen_le_two k (kepler σ) (by omega)
      refine ⟨ℓ + 1, Nat.succ_pos ℓ, ?_⟩
      simpa [Function.iterate_succ_apply] using hℓ

/-- For every musical interval $\sigma \in \mathfrak{S}$, there exists a positive integer
$\ell > 0$ such that $K^\ell(\sigma) = \mathfrak{o}$. -/
theorem exists_pos_iterate_kepler_eq_octave (σ : MusicalInterval) :
    ∃ ℓ > 0, kepler^[ℓ] σ = octave := by
  obtain ⟨ℓ, hℓ_pos, hle⟩ := exists_pos_iterate_intervalDen_le_two (intervalDen σ - 2) σ le_rfl
  have hge := two_le_intervalDen (kepler^[ℓ] σ)
  have heq : intervalDen (kepler^[ℓ] σ) = 2 := le_antisymm hle hge
  exact ⟨ℓ, hℓ_pos, (eq_octave_iff_intervalDen_eq_two _).mpr heq⟩

/-- Every musical interval reaches the octave after finitely many applications of the Kepler
map. -/
theorem exists_iterate_kepler_eq_octave (σ : MusicalInterval) :
    ∃ ℓ : ℕ, kepler^[ℓ] σ = octave :=
  let ⟨ℓ, _, hℓ⟩ := exists_pos_iterate_kepler_eq_octave σ
  ⟨ℓ, hℓ⟩

/-- The height $\mathfrak{h}(\sigma) = \min\{\ell \in \mathbb{N}_0 : K^\ell(\sigma) =
\mathfrak{o}\}$ of a musical interval $\sigma \in \mathfrak{S}$. -/
noncomputable def height (σ : MusicalInterval) : ℕ :=
  @Nat.find (fun ℓ ↦ kepler^[ℓ] σ = octave) (Classical.decPred _)
    (exists_iterate_kepler_eq_octave σ)

/-- Iterating the Kepler map `height σ` times yields the octave. -/
@[simp]
theorem kepler_iterate_height (σ : MusicalInterval) : kepler^[height σ] σ = octave :=
  @Nat.find_spec (fun ℓ ↦ kepler^[ℓ] σ = octave) (Classical.decPred _)
    (exists_iterate_kepler_eq_octave σ)

/-- Minimality of `height σ`: if $K^\ell(\sigma) = \mathfrak{o}$, then $\mathfrak{h}(\sigma) \le
\ell$. -/
theorem height_le_of_iterate_eq_octave {σ : MusicalInterval} {ℓ : ℕ}
    (h : kepler^[ℓ] σ = octave) : height σ ≤ ℓ :=
  @Nat.find_min' (fun ℓ ↦ kepler^[ℓ] σ = octave) (Classical.decPred _)
    (exists_iterate_kepler_eq_octave σ) ℓ h

/-- For every $\ell < \mathfrak{h}(\sigma)$, the iterate $K^\ell(\sigma)$ is distinct from the
octave $\mathfrak{o}$. -/
theorem iterate_kepler_ne_octave_of_lt_height {σ : MusicalInterval} {ℓ : ℕ}
    (hℓ : ℓ < height σ) : kepler^[ℓ] σ ≠ octave :=
  fun h ↦ (not_le_of_gt hℓ) (height_le_of_iterate_eq_octave h)

/-- Characterization of `height σ` as the unique least nonnegative integer $m$ satisfying
$K^m(\sigma) = \mathfrak{o}$. -/
theorem height_eq_iff {σ : MusicalInterval} {m : ℕ} :
    height σ = m ↔ kepler^[m] σ = octave ∧ ∀ ℓ < m, kepler^[ℓ] σ ≠ octave := by
  constructor
  · rintro rfl
    exact ⟨kepler_iterate_height σ, fun _ hℓ ↦ iterate_kepler_ne_octave_of_lt_height hℓ⟩
  · rintro ⟨hm, hmin⟩
    apply le_antisymm (height_le_of_iterate_eq_octave hm)
    by_contra hlt
    exact hmin (height σ) (Nat.lt_of_not_ge hlt) (kepler_iterate_height σ)

/-- The height $\mathfrak{h}(\sigma)$ equals the infimum
$\inf\{\ell \in \mathbb{N} : K^\ell(\sigma) = \mathfrak{o}\}$. -/
theorem height_eq_sInf (σ : MusicalInterval) :
    height σ = sInf { ℓ : ℕ | kepler^[ℓ] σ = octave } := by
  apply le_antisymm
  · exact le_csInf ⟨height σ, kepler_iterate_height σ⟩
      (fun _ hℓ ↦ height_le_of_iterate_eq_octave hℓ)
  · exact Nat.sInf_le (kepler_iterate_height σ)

/-- The octave is the unique musical interval of height $0$. -/
@[simp]
theorem height_eq_zero_iff (σ : MusicalInterval) : height σ = 0 ↔ σ = octave := by
  constructor
  · intro h0
    have hiter := kepler_iterate_height σ
    rwa [h0, Function.iterate_zero, id_eq] at hiter
  · rintro rfl
    exact Nat.eq_zero_of_le_zero (height_le_of_iterate_eq_octave (ℓ := 0) rfl)

/-- The height of the octave is $0$. -/
@[simp]
theorem height_octave : height octave = 0 :=
  (height_eq_zero_iff octave).mpr rfl

/-- For $\sigma \ne \mathfrak{o}$, one step of the Kepler map decreases the height by $1$:
$\mathfrak{h}(\sigma) = \mathfrak{h}(K(\sigma)) + 1$. -/
theorem height_eq_succ_of_ne_octave {σ : MusicalInterval} (hσ : σ ≠ octave) :
    height σ = height (kepler σ) + 1 := by
  apply le_antisymm
  · apply height_le_of_iterate_eq_octave
    rw [Function.iterate_succ_apply]
    exact kepler_iterate_height (kepler σ)
  · have hne : height σ ≠ 0 := mt (height_eq_zero_iff σ).mp hσ
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hiter : kepler^[m] (kepler σ) = octave := by
      rw [← Function.iterate_succ_apply, ← hm]
      exact kepler_iterate_height σ
    have hle : height (kepler σ) ≤ m := height_le_of_iterate_eq_octave hiter
    omega

/-- Along the Kepler orbit up to `height σ`, the height satisfies
$\mathfrak{h}(K^i(\sigma)) = \mathfrak{h}(\sigma) - i$. -/
theorem height_iterate_kepler {σ : MusicalInterval} {i : ℕ} (hi : i ≤ height σ) :
    height (kepler^[i] σ) = height σ - i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi_le : i ≤ height σ := Nat.le_of_succ_le hi
    have hih := ih hi_le
    have hne : kepler^[i] σ ≠ octave := by
      intro heq
      have h0 : height (kepler^[i] σ) = 0 := (height_eq_zero_iff _).mpr heq
      omega
    rw [Function.iterate_succ_apply']
    have hstep := height_eq_succ_of_ne_octave hne
    omega

/-- The first Kepler sequence $\mathfrak{K}_1(\sigma) = (\sigma, K(\sigma), \dots,
K^{\mathfrak{h}(\sigma)}(\sigma))$ of a musical interval $\sigma \in \mathfrak{S}$. -/
noncomputable def firstKeplerSeq (σ : MusicalInterval) : List MusicalInterval :=
  List.ofFn (fun i : Fin (height σ + 1) ↦ kepler^[i.1] σ)

/-- The second Kepler sequence $\mathfrak{K}_2(\sigma) = \mathcal{N}(\mathfrak{K}_1(\sigma)) =
(\mathcal{N}(\sigma), \mathcal{N}(K(\sigma)), \dots, \mathcal{N}(K^{\mathfrak{h}(\sigma)}(\sigma)))$
of canonical denominators along the Kepler orbit of $\sigma$. -/
noncomputable def secondKeplerSeq (σ : MusicalInterval) : List ℕ :=
  (firstKeplerSeq σ).map intervalDen

/-- The length of the first Kepler sequence $\mathfrak{K}_1(\sigma)$ is $\mathfrak{h}(\sigma) +
1$. -/
@[simp]
theorem firstKeplerSeq_length (σ : MusicalInterval) :
    (firstKeplerSeq σ).length = height σ + 1 := by
  simp [firstKeplerSeq]

/-- The length of the second Kepler sequence $\mathfrak{K}_2(\sigma)$ is $\mathfrak{h}(\sigma) +
1$. -/
@[simp]
theorem secondKeplerSeq_length (σ : MusicalInterval) :
    (secondKeplerSeq σ).length = height σ + 1 := by
  simp [secondKeplerSeq]

/-- The second Kepler sequence is obtained by mapping `intervalDen` over `firstKeplerSeq`. -/
theorem secondKeplerSeq_eq_map (σ : MusicalInterval) :
    secondKeplerSeq σ = (firstKeplerSeq σ).map intervalDen := by
  rfl

/-- Membership in the first Kepler sequence $\mathfrak{K}_1(\sigma)$: $\tau \in
\mathfrak{K}_1(\sigma)$ if and only if $\tau = K^i(\sigma)$ for some $i \le
\mathfrak{h}(\sigma)$. -/
theorem mem_firstKeplerSeq_iff {σ τ : MusicalInterval} :
    τ ∈ firstKeplerSeq σ ↔ ∃ i ≤ height σ, kepler^[i] σ = τ := by
  rw [firstKeplerSeq, List.mem_ofFn]
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩
    exact ⟨i, Nat.lt_succ_iff.mp hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, Nat.lt_succ_iff.mpr hi⟩, rfl⟩

/-- Membership in the second Kepler sequence $\mathfrak{K}_2(\sigma)$: $n \in
\mathfrak{K}_2(\sigma)$ if and only if $n = \mathcal{N}(K^i(\sigma))$ for some $i \le
\mathfrak{h}(\sigma)$. -/
theorem mem_secondKeplerSeq_iff {σ : MusicalInterval} {n : ℕ} :
    n ∈ secondKeplerSeq σ ↔ ∃ i ≤ height σ, intervalDen (kepler^[i] σ) = n := by
  rw [secondKeplerSeq_eq_map, List.mem_map]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨i, hi, rfl⟩ := mem_firstKeplerSeq_iff.mp hτ
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨kepler^[i] σ, mem_firstKeplerSeq_iff.mpr ⟨i, hi, rfl⟩, rfl⟩

/-- The first Kepler sequence of the octave is the singleton `[\mathfrak{o}]`. -/
@[simp]
theorem firstKeplerSeq_octave : firstKeplerSeq octave = [octave] := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have hi0 : i = 0 := by
      simp only [List.length_singleton] at hi₂
      omega
    subst hi0
    simp [firstKeplerSeq]

/-- The second Kepler sequence of the octave is `[2]`. -/
@[simp]
theorem secondKeplerSeq_octave : secondKeplerSeq octave = [2] := by
  rw [secondKeplerSeq_eq_map, firstKeplerSeq_octave]
  simp

/-- Recursive unfolding of the first Kepler sequence for $\sigma \ne \mathfrak{o}$. -/
theorem firstKeplerSeq_of_ne_octave {σ : MusicalInterval} (hσ : σ ≠ octave) :
    firstKeplerSeq σ = σ :: firstKeplerSeq (kepler σ) := by
  apply List.ext_getElem
  · simp [height_eq_succ_of_ne_octave hσ]
  · intro i hi₁ hi₂
    cases i with
    | zero => simp [firstKeplerSeq]
    | succ j =>
      rw [List.getElem_cons_succ]
      simp only [firstKeplerSeq, List.getElem_ofFn, Function.iterate_succ_apply]

/-- Recursive unfolding of the second Kepler sequence for $\sigma \ne \mathfrak{o}$. -/
theorem secondKeplerSeq_of_ne_octave {σ : MusicalInterval} (hσ : σ ≠ octave) :
    secondKeplerSeq σ = intervalDen σ :: secondKeplerSeq (kepler σ) := by
  rw [secondKeplerSeq_eq_map, firstKeplerSeq_of_ne_octave hσ, List.map_cons,
    ← secondKeplerSeq_eq_map]

/-! ### 3. Classical Musical Intervals and Worked Kepler Sequences -/

/-- The minor third $[5/6] \in \mathfrak{S}$. -/
def minorThird : MusicalInterval := mkInterval ⟨5 / 6, by norm_num⟩

/-- The major third $[4/5] \in \mathfrak{S}$. -/
def majorThird : MusicalInterval := mkInterval ⟨4 / 5, by norm_num⟩

/-- The fourth $[3/4] \in \mathfrak{S}$. -/
def fourth : MusicalInterval := mkInterval ⟨3 / 4, by norm_num⟩

/-- The fifth $[2/3] \in \mathfrak{S}$. -/
def fifth : MusicalInterval := mkInterval ⟨2 / 3, by norm_num⟩

/-- The minor sixth $[5/8] \in \mathfrak{S}$. -/
def minorSixth : MusicalInterval := mkInterval ⟨5 / 8, by norm_num⟩

/-- The major sixth $[3/5] \in \mathfrak{S}$. -/
def majorSixth : MusicalInterval := mkInterval ⟨3 / 5, by norm_num⟩

private lemma canonicalRep_of_eq {σ : MusicalInterval} {q : PosRat} (m n : ℕ)
    (hσ : σ = mkInterval q) (hm : 0 < m) (hn : 0 < n)
    (hq : (q : ℚ) = (m : ℚ) / (n : ℚ))
    (hlo : (1 / 2 : ℚ) ≤ (m : ℚ) / (n : ℚ))
    (hhi : (m : ℚ) / (n : ℚ) < 1)
    (hgcd : Nat.gcd n m = 1) :
    intervalNum σ = m ∧ intervalDen σ = n := by
  rw [intervalNum_eq_and_intervalDen_eq_iff, isCanonicalRep_iff]
  refine ⟨hm, hn, ?_, hlo, hhi, hgcd⟩
  rw [hσ]
  congr 1
  exact Subtype.ext hq

/-- Canonical numerator of the minor third $[5/6]$. -/
@[simp]
theorem intervalNum_minorThird : intervalNum minorThird = 5 :=
  (canonicalRep_of_eq 5 6 rfl (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by decide)).1

/-- Canonical denominator of the minor third $[5/6]$. -/
@[simp]
theorem intervalDen_minorThird : intervalDen minorThird = 6 :=
  (canonicalRep_of_eq 5 6 rfl (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by decide)).2

/-- Canonical numerator of the major third $[4/5]$. -/
@[simp]
theorem intervalNum_majorThird : intervalNum majorThird = 4 :=
  (canonicalRep_of_eq 4 5 rfl (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by decide)).1

/-- Canonical denominator of the major third $[4/5]$. -/
@[simp]
theorem intervalDen_majorThird : intervalDen majorThird = 5 :=
  (canonicalRep_of_eq 4 5 rfl (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by decide)).2

/-- Canonical numerator of the fourth $[3/4]$. -/
@[simp]
theorem intervalNum_fourth : intervalNum fourth = 3 :=
  (canonicalRep_of_eq 3 4 rfl (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by decide)).1

/-- Canonical denominator of the fourth $[3/4]$. -/
@[simp]
theorem intervalDen_fourth : intervalDen fourth = 4 :=
  (canonicalRep_of_eq 3 4 rfl (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by decide)).2

/-- Canonical numerator of the fifth $[2/3]$. -/
@[simp]
theorem intervalNum_fifth : intervalNum fifth = 2 :=
  (canonicalRep_of_eq 2 3 rfl (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by decide)).1

/-- Canonical denominator of the fifth $[2/3]$. -/
@[simp]
theorem intervalDen_fifth : intervalDen fifth = 3 :=
  (canonicalRep_of_eq 2 3 rfl (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by decide)).2

/-- Canonical numerator of the minor sixth $[5/8]$. -/
@[simp]
theorem intervalNum_minorSixth : intervalNum minorSixth = 5 :=
  (canonicalRep_of_eq 5 8 rfl (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by decide)).1

/-- Canonical denominator of the minor sixth $[5/8]$. -/
@[simp]
theorem intervalDen_minorSixth : intervalDen minorSixth = 8 :=
  (canonicalRep_of_eq 5 8 rfl (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by decide)).2

/-- Canonical numerator of the major sixth $[3/5]$. -/
@[simp]
theorem intervalNum_majorSixth : intervalNum majorSixth = 3 :=
  (canonicalRep_of_eq 3 5 rfl (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by decide)).1

/-- Canonical denominator of the major sixth $[3/5]$. -/
@[simp]
theorem intervalDen_majorSixth : intervalDen majorSixth = 5 :=
  (canonicalRep_of_eq 3 5 rfl (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by decide)).2

/-- The Kepler map sends the minor sixth $[5/8]$ to the major sixth $[3/5]$. -/
@[simp]
theorem kepler_minorSixth : kepler minorSixth = majorSixth := by
  rw [kepler_def, majorSixth, mkInterval_eq_mkInterval_iff, octaveRel_iff]
  exact ⟨0, by simp; norm_num⟩

/-- The Kepler map sends the major sixth $[3/5]$ to the fifth $[2/3]$. -/
@[simp]
theorem kepler_majorSixth : kepler majorSixth = fifth := by
  rw [kepler_def, fifth, mkInterval_eq_mkInterval_iff, octaveRel_iff]
  exact ⟨0, by simp; norm_num⟩

/-- The Kepler map sends the fifth $[2/3]$ to the octave $[1/2]$. -/
@[simp]
theorem kepler_fifth : kepler fifth = octave := by
  rw [kepler_def, octave_eq_mkInterval_one, mkInterval_eq_mkInterval_iff, octaveRel_iff]
  exact ⟨-1, by simp; norm_num⟩

/-- The Kepler map sends the minor third $[5/6]$ to the major third $[4/5]$. -/
@[simp]
theorem kepler_minorThird : kepler minorThird = majorThird := by
  rw [kepler_def, majorThird, mkInterval_eq_mkInterval_iff, octaveRel_iff]
  exact ⟨-2, by simp; norm_num⟩

/-- The Kepler map sends the major third $[4/5]$ to the octave $[1/2]$. -/
@[simp]
theorem kepler_majorThird : kepler majorThird = octave := by
  rw [kepler_def, octave_eq_mkInterval_one, mkInterval_eq_mkInterval_iff, octaveRel_iff]
  exact ⟨-2, by simp; norm_num⟩

/-- The Kepler map sends the fourth $[3/4]$ to the fifth $[2/3]$. -/
@[simp]
theorem kepler_fourth : kepler fourth = fifth := by
  rw [kepler_def, fifth, mkInterval_eq_mkInterval_iff, octaveRel_iff]
  exact ⟨-1, by simp; norm_num⟩

private lemma ne_octave_of_intervalDen_ne_two {σ : MusicalInterval} (h : intervalDen σ ≠ 2) :
    σ ≠ octave :=
  mt (eq_octave_iff_intervalDen_eq_two σ).mp h

/-- The first Kepler sequence of the fifth $[2/3]$ is `([2/3], [1/2])`. -/
theorem firstKeplerSeq_fifth : firstKeplerSeq fifth = [fifth, octave] := by
  rw [firstKeplerSeq_of_ne_octave (ne_octave_of_intervalDen_ne_two (by simp)),
    kepler_fifth, firstKeplerSeq_octave]

/-- The first Kepler sequence of the major sixth $[3/5]$ is `([3/5], [2/3], [1/2])`. -/
theorem firstKeplerSeq_majorSixth :
    firstKeplerSeq majorSixth = [majorSixth, fifth, octave] := by
  rw [firstKeplerSeq_of_ne_octave (ne_octave_of_intervalDen_ne_two (by simp)),
    kepler_majorSixth, firstKeplerSeq_fifth]

/-- The first Kepler sequence of the minor sixth $[5/8]$ is
`([5/8], [3/5], [2/3], [1/2])`. -/
theorem firstKeplerSeq_minorSixth :
    firstKeplerSeq minorSixth = [minorSixth, majorSixth, fifth, octave] := by
  rw [firstKeplerSeq_of_ne_octave (ne_octave_of_intervalDen_ne_two (by simp)),
    kepler_minorSixth, firstKeplerSeq_majorSixth]

/-- The second Kepler sequence of the minor sixth $[5/8]$ is `(8, 5, 3, 2)`. -/
theorem secondKeplerSeq_minorSixth : secondKeplerSeq minorSixth = [8, 5, 3, 2] := by
  rw [secondKeplerSeq_eq_map, firstKeplerSeq_minorSixth]
  simp

/-- The first Kepler sequence of the major third $[4/5]$ is `([4/5], [1/2])`. -/
theorem firstKeplerSeq_majorThird :
    firstKeplerSeq majorThird = [majorThird, octave] := by
  rw [firstKeplerSeq_of_ne_octave (ne_octave_of_intervalDen_ne_two (by simp)),
    kepler_majorThird, firstKeplerSeq_octave]

/-- The first Kepler sequence of the minor third $[5/6]$ is `([5/6], [4/5], [1/2])`. -/
theorem firstKeplerSeq_minorThird :
    firstKeplerSeq minorThird = [minorThird, majorThird, octave] := by
  rw [firstKeplerSeq_of_ne_octave (ne_octave_of_intervalDen_ne_two (by simp)),
    kepler_minorThird, firstKeplerSeq_majorThird]

/-- The second Kepler sequence of the minor third $[5/6]$ is `(6, 5, 2)`. -/
theorem secondKeplerSeq_minorThird : secondKeplerSeq minorThird = [6, 5, 2] := by
  rw [secondKeplerSeq_eq_map, firstKeplerSeq_minorThird]
  simp

/-- The first Kepler sequence of the fourth $[3/4]$ is `([3/4], [2/3], [1/2])`. -/
theorem firstKeplerSeq_fourth : firstKeplerSeq fourth = [fourth, fifth, octave] := by
  rw [firstKeplerSeq_of_ne_octave (ne_octave_of_intervalDen_ne_two (by simp)),
    kepler_fourth, firstKeplerSeq_fifth]

/-- The second Kepler sequence of the fourth $[3/4]$ is `(4, 3, 2)`. -/
theorem secondKeplerSeq_fourth : secondKeplerSeq fourth = [4, 3, 2] := by
  rw [secondKeplerSeq_eq_map, firstKeplerSeq_fourth]
  simp

/-- The second Kepler sequence of the major sixth $[3/5]$ is `(5, 3, 2)`. -/
theorem secondKeplerSeq_majorSixth : secondKeplerSeq majorSixth = [5, 3, 2] := by
  rw [secondKeplerSeq_eq_map, firstKeplerSeq_majorSixth]
  simp

/-- The second Kepler sequence of the fifth $[2/3]$ is `(3, 2)`. -/
theorem secondKeplerSeq_fifth : secondKeplerSeq fifth = [3, 2] := by
  rw [secondKeplerSeq_eq_map, firstKeplerSeq_fifth]
  simp

/-- The second Kepler sequence of the major third $[4/5]$ is `(5, 2)`. -/
theorem secondKeplerSeq_majorThird : secondKeplerSeq majorThird = [5, 2] := by
  rw [secondKeplerSeq_eq_map, firstKeplerSeq_majorThird]
  simp

end Papers.arxiv_2409_04119
