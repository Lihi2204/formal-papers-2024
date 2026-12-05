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

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.Data.Int.Log
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Group of Musical Intervals and Canonical Fraction Representatives

This module formalizes the multiplicative group $\mathbb{Q}_+$ of positive rational numbers, the
octave equivalence relation $q_1 \sim q_2 \iff q_1 = 2^n q_2$ ($n \in \mathbb{Z}$), the quotient
abelian group $\mathfrak{S} = \mathbb{Q}_+ / \sim$ of musical intervals with identity element
$\mathfrak{o} = [1] = [1/2]$, and the existence and uniqueness of the canonical reduced fraction
representative $m_\sigma / n_\sigma \in [1/2, 1)$ with $\mathrm{gcd}(n_\sigma, m_\sigma) = 1$,
inducing the canonical numerator and denominator maps $\mathcal{M}, \mathcal{N} : \mathfrak{S} \to
\mathbb{N}$. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_04119.PosRat`: the multiplicative group $\mathbb{Q}_+$ of positive
  rational numbers.
* `Papers.arxiv_2409_04119.octaveRel`: octave equivalence $q_1 = 2^n q_2$ ($n \in \mathbb{Z}$)
  on $\mathbb{Q}_+$.
* `Papers.arxiv_2409_04119.MusicalInterval`: the quotient abelian group $\mathfrak{S} =
  \mathbb{Q}_+ / \langle 2 \rangle$ of musical intervals, with identity `octave`.
* `Papers.arxiv_2409_04119.IsCanonicalRep`,
  `Papers.arxiv_2409_04119.existsUnique_canonicalRep`: existence and uniqueness of the coprime
  positive integer pair $(m_\sigma, n_\sigma)$ with $\sigma = [m_\sigma / n_\sigma]$ and
  $1/2 \le m_\sigma / n_\sigma < 1$.
* `Papers.arxiv_2409_04119.intervalNum`, `Papers.arxiv_2409_04119.intervalDen`: the canonical
  numerator and denominator maps $\mathcal{M}(\sigma) = m_\sigma$ and
  $\mathcal{N}(\sigma) = n_\sigma$.

## Source correspondence

* Urs Frauenfelder, *On Kepler's geometric approach to consonances*, `arXiv:2409.04119v1`:
  * `main.tex` lines 58–69: positive rationals $\mathbb{Q}_+$, octave equivalence $\sim$, the
    group $\mathfrak{S} = \mathbb{Q}_+ / \sim$ of musical intervals, and the octave
    $\mathfrak{o} = [1] = [1/2]$.
  * `main.tex` lines 70–83, 90–91, equation `\label{rep}`: unique canonical representative
    $(m_\sigma, n_\sigma)$, maps $\mathcal{M}, \mathcal{N} : \mathfrak{S} \to \mathbb{N}$, and
    bounds $1 < n_\sigma / m_\sigma \le 2$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_04119

/-! ### 1. Positive Rationals, Octave Equivalence, and Musical Intervals -/

/-- The multiplicative abelian group $\mathbb{Q}_+ = \{q \in \mathbb{Q} : 0 < q\}$ of positive
rational numbers. -/
abbrev PosRat : Type := { q : ℚ // 0 < q }

/-- Octave equivalence on positive rational numbers: $q_1 \sim q_2$ holds when $q_1 = 2^n q_2$
for some integer $n \in \mathbb{Z}$. -/
def octaveRel (q₁ q₂ : PosRat) : Prop :=
  ∃ n : ℤ, (q₁ : ℚ) = (2 : ℚ) ^ n * (q₂ : ℚ)

/-- Unfolding characterization of `octaveRel`. -/
@[simp]
theorem octaveRel_iff {q₁ q₂ : PosRat} :
    octaveRel q₁ q₂ ↔ ∃ n : ℤ, (q₁ : ℚ) = (2 : ℚ) ^ n * (q₂ : ℚ) := by
  rfl

/-- Octave equivalence is an equivalence relation on $\mathbb{Q}_+$. -/
theorem equivalence_octaveRel : Equivalence octaveRel where
  refl q := ⟨0, by simp⟩
  symm := by
    rintro q₁ q₂ ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [hn, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), neg_add_cancel, zpow_zero,
      one_mul]
  trans := by
    rintro q₁ q₂ q₃ ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [hm, hn, ← mul_assoc, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]

/-- The positive rational number $2 \in \mathbb{Q}_+$ generating octave shifts. -/
def twoPosRat : PosRat := ⟨2, by norm_num⟩

/-- Coercion of `twoPosRat` to $\mathbb{Q}$ is $2$. -/
@[simp]
theorem twoPosRat_coe : (twoPosRat : ℚ) = 2 := by rfl

private lemma coe_twoPosRat_pow (k : ℕ) : ((twoPosRat ^ k : PosRat) : ℚ) = (2 : ℚ) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact congrArg₂ (· * ·) ih rfl

private lemma coe_twoPosRat_zpow (n : ℤ) : ((twoPosRat ^ n : PosRat) : ℚ) = (2 : ℚ) ^ n := by
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, coe_twoPosRat_pow]
  | negSucc k =>
    simp only [zpow_negSucc, Positive.coe_inv, coe_twoPosRat_pow]

/-- The abelian group $\mathfrak{S} = \mathbb{Q}_+ / \langle 2 \rangle$ of musical intervals
modulo octave equivalence. -/
abbrev MusicalInterval : Type := PosRat ⧸ Subgroup.zpowers twoPosRat

/-- The octave equivalence class $[q] \in \mathfrak{S}$ of a positive rational $q \in
\mathbb{Q}_+$. -/
def mkInterval (q : PosRat) : MusicalInterval := QuotientGroup.mk q

/-- The canonical quotient group homomorphism $\mathbb{Q}_+ \to \mathfrak{S}$. -/
def mkIntervalHom : PosRat →* MusicalInterval :=
  QuotientGroup.mk' (Subgroup.zpowers twoPosRat)

/-- Evaluation of `mkIntervalHom` agrees with `mkInterval`. -/
@[simp]
theorem mkIntervalHom_apply (q : PosRat) : mkIntervalHom q = mkInterval q := by rfl

/-- The quotient map `mkInterval` preserves multiplication of positive rationals. -/
@[simp]
theorem mkInterval_mul (q₁ q₂ : PosRat) :
    mkInterval (q₁ * q₂) = mkInterval q₁ * mkInterval q₂ := by
  rfl

/-- Two positive rationals represent the same musical interval if and only if they are related by
octave equivalence. -/
theorem mkInterval_eq_mkInterval_iff {q₁ q₂ : PosRat} :
    mkInterval q₁ = mkInterval q₂ ↔ octaveRel q₁ q₂ := by
  rw [mkInterval, mkInterval, QuotientGroup.eq, Subgroup.mem_zpowers_iff, octaveRel_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have hcoe : (q₁ : ℚ)⁻¹ * (q₂ : ℚ) = (2 : ℚ) ^ k := by
      have := congrArg Subtype.val hk.symm
      simpa [coe_twoPosRat_zpow] using this
    have hq₁ : (q₁ : ℚ) ≠ 0 := q₁.2.ne'
    have hq₂ : (q₂ : ℚ) ≠ 0 := q₂.2.ne'
    have h2 : (2 : ℚ) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
    rw [zpow_neg]
    calc
      (q₁ : ℚ) = (q₂ : ℚ) * ((q₁ : ℚ)⁻¹ * (q₂ : ℚ))⁻¹ := by field_simp
      _ = (q₂ : ℚ) * ((2 : ℚ) ^ k)⁻¹ := by rw [hcoe]
      _ = ((2 : ℚ) ^ k)⁻¹ * (q₂ : ℚ) := mul_comm _ _
  · rintro ⟨n, hn⟩
    refine ⟨-n, Subtype.ext ?_⟩
    rw [coe_twoPosRat_zpow]
    have hq₁ : (q₁ : ℚ) ≠ 0 := q₁.2.ne'
    have hq₂ : (q₂ : ℚ) ≠ 0 := q₂.2.ne'
    have h2 : (2 : ℚ) ^ n ≠ 0 := zpow_ne_zero n (by norm_num)
    change (2 : ℚ) ^ (-n) = (q₁ : ℚ)⁻¹ * (q₂ : ℚ)
    rw [zpow_neg, hn]
    field_simp

/-- Every musical interval is represented by some positive rational number. -/
theorem mkInterval_surjective : Function.Surjective mkInterval :=
  QuotientGroup.mk_surjective

/-- The octave $\mathfrak{o} = 1 \in \mathfrak{S}$, the identity element of the group of musical
intervals. -/
def octave : MusicalInterval := 1

/-- The octave is the multiplicative identity of `MusicalInterval`. -/
theorem octave_eq_one : octave = (1 : MusicalInterval) := by rfl

/-- The octave is the equivalence class $[1] \in \mathfrak{S}$. -/
theorem octave_eq_mkInterval_one : octave = mkInterval 1 := by rfl

/-- The octave is the equivalence class $[1/2] \in \mathfrak{S}$. -/
theorem octave_eq_mkInterval_half : octave = mkInterval ⟨1 / 2, by norm_num⟩ := by
  rw [octave_eq_mkInterval_one, mkInterval_eq_mkInterval_iff, octaveRel_iff]
  exact ⟨1, by norm_num⟩

/-! ### 2. Canonical Representative $(m_\sigma, n_\sigma)$ and Maps $\mathcal{M}, \mathcal{N}$ -/

/-- Predicate expressing that positive integers $(m, n)$ form the canonical reduced fraction
representative of a musical interval $\sigma \in \mathfrak{S}$ in $[1/2, 1)$:
$\sigma = [m / n]$, $1/2 \le m / n < 1$, and $\mathrm{gcd}(n, m) = 1$. -/
def IsCanonicalRep (σ : MusicalInterval) (m n : ℕ) : Prop :=
  ∃ (hm : 0 < m) (hn : 0 < n),
    σ = mkInterval ⟨(m : ℚ) / (n : ℚ), div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)⟩ ∧
    (1 / 2 : ℚ) ≤ (m : ℚ) / (n : ℚ) ∧
    (m : ℚ) / (n : ℚ) < 1 ∧
    Nat.gcd n m = 1

/-- Explicit characterization of `IsCanonicalRep`. -/
theorem isCanonicalRep_iff {σ : MusicalInterval} {m n : ℕ} :
    IsCanonicalRep σ m n ↔
      ∃ (hm : 0 < m) (hn : 0 < n),
        σ = mkInterval ⟨(m : ℚ) / (n : ℚ),
          div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)⟩ ∧
        (1 / 2 : ℚ) ≤ (m : ℚ) / (n : ℚ) ∧
        (m : ℚ) / (n : ℚ) < 1 ∧
        Nat.gcd n m = 1 := by
  rfl

/-- Any integer power of $2$ relating two rationals in $[1/2, 1)$ has exponent $0$, showing that
$[1/2, 1)$ intersects each octave-equivalence class in at most one element. -/
theorem zpow_two_eq_zero_of_mem_Ico {r₁ r₂ : ℚ} {k : ℤ}
    (hr₁_lo : (1 / 2 : ℚ) ≤ r₁) (hr₁_hi : r₁ < 1)
    (hr₂_lo : (1 / 2 : ℚ) ≤ r₂) (hr₂_hi : r₂ < 1)
    (heq : r₁ = (2 : ℚ) ^ k * r₂) : k = 0 := by
  by_contra hk
  rcases lt_or_gt_of_ne hk with hk_neg | hk_pos
  · have hk_le : k ≤ -1 := Int.le_sub_one_of_lt hk_neg
    have hpow_le : (2 : ℚ) ^ k ≤ (2 : ℚ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hk_le
    have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ k := zpow_pos (by norm_num) k
    have hlt : (2 : ℚ) ^ k * r₂ < (2 : ℚ) ^ k * 1 :=
      mul_lt_mul_of_pos_left hr₂_hi hpow_pos
    have : r₁ < 1 / 2 := by
      calc
        r₁ = (2 : ℚ) ^ k * r₂ := heq
        _ < (2 : ℚ) ^ k * 1 := hlt
        _ = (2 : ℚ) ^ k := mul_one _
        _ ≤ (2 : ℚ) ^ (-1 : ℤ) := hpow_le
        _ = 1 / 2 := by norm_num
    linarith
  · have hk_ge : (1 : ℤ) ≤ k := hk_pos
    have hpow_ge : (2 : ℚ) ^ (1 : ℤ) ≤ (2 : ℚ) ^ k :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hk_ge
    have hr₂_nonneg : (0 : ℚ) ≤ r₂ := by linarith
    have : (1 : ℚ) ≤ r₁ := by
      calc
        (1 : ℚ) = 2 * (1 / 2 : ℚ) := by norm_num
        _ ≤ (2 : ℚ) ^ (1 : ℤ) * r₂ := by
          rw [zpow_one]
          exact mul_le_mul_of_nonneg_left hr₂_lo (by norm_num)
        _ ≤ (2 : ℚ) ^ k * r₂ := mul_le_mul_of_nonneg_right hpow_ge hr₂_nonneg
        _ = r₁ := heq.symm
    linarith

/-- Every musical interval $\sigma \in \mathfrak{S}$ admits a unique pair $(m_\sigma, n_\sigma)$
of positive integers satisfying $\sigma = [m_\sigma / n_\sigma]$,
$1/2 \le m_\sigma / n_\sigma < 1$, and $\mathrm{gcd}(n_\sigma, m_\sigma) = 1$. -/
theorem existsUnique_canonicalRep (σ : MusicalInterval) :
    ∃! mn : ℕ × ℕ, IsCanonicalRep σ mn.1 mn.2 := by
  obtain ⟨q, rfl⟩ := mkInterval_surjective σ
  let k : ℤ := -(Int.log 2 (q : ℚ) + 1)
  let r : ℚ := (2 : ℚ) ^ k * (q : ℚ)
  have h2_gt : 1 < (2 : ℕ) := by decide
  have hlog_le : (2 : ℚ) ^ Int.log 2 (q : ℚ) ≤ (q : ℚ) :=
    Int.zpow_log_le_self h2_gt q.2
  have hlt_log : (q : ℚ) < (2 : ℚ) ^ (Int.log 2 (q : ℚ) + 1) :=
    Int.lt_zpow_succ_log_self h2_gt (q : ℚ)
  have hk_pos : (0 : ℚ) < (2 : ℚ) ^ k := zpow_pos (by norm_num) k
  have hr_lo : (1 / 2 : ℚ) ≤ r := by
    have hmul : (2 : ℚ) ^ k * (2 : ℚ) ^ Int.log 2 (q : ℚ) = 1 / 2 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      have hexp : k + Int.log 2 (q : ℚ) = -1 := by omega
      rw [hexp]
      norm_num
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left hlog_le hk_pos.le
  have hr_hi : r < 1 := by
    have hmul : (2 : ℚ) ^ k * (2 : ℚ) ^ (Int.log 2 (q : ℚ) + 1) = 1 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      have hexp : k + (Int.log 2 (q : ℚ) + 1) = 0 := by omega
      rw [hexp, zpow_zero]
    rw [← hmul]
    exact mul_lt_mul_of_pos_left hlt_log hk_pos
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr_lo
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  have hm_pos : 0 < r.num.natAbs := Int.natAbs_pos.mpr hnum_pos.ne'
  have hn_pos : 0 < r.den := r.den_pos
  have hr_eq : ((r.num.natAbs : ℚ) / (r.den : ℚ)) = r := by
    have hcast : (r.num.natAbs : ℚ) = (r.num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
    rw [hcast, Rat.num_div_den]
  refine ⟨(r.num.natAbs, r.den), ?_, ?_⟩
  · refine ⟨hm_pos, hn_pos, ?_, ?_, ?_, ?_⟩
    · symm
      rw [mkInterval_eq_mkInterval_iff, octaveRel_iff]
      refine ⟨k, ?_⟩
      change ((r.num.natAbs : ℚ) / (r.den : ℚ)) = (2 : ℚ) ^ k * (q : ℚ)
      exact hr_eq
    · change (1 / 2 : ℚ) ≤ (r.num.natAbs : ℚ) / (r.den : ℚ)
      rwa [hr_eq]
    · change (r.num.natAbs : ℚ) / (r.den : ℚ) < 1
      rwa [hr_eq]
    · rw [Nat.gcd_comm]
      exact r.reduced
  · rintro ⟨m', n'⟩ ⟨hm', hn', hmk', hlo', hhi', hgcd'⟩
    have hrel : octaveRel
        ⟨(m' : ℚ) / (n' : ℚ), div_pos (Nat.cast_pos.mpr hm') (Nat.cast_pos.mpr hn')⟩
        ⟨(r.num.natAbs : ℚ) / (r.den : ℚ),
          div_pos (Nat.cast_pos.mpr hm_pos) (Nat.cast_pos.mpr hn_pos)⟩ := by
      rw [← mkInterval_eq_mkInterval_iff, ← hmk']
      symm
      rw [mkInterval_eq_mkInterval_iff, octaveRel_iff]
      refine ⟨k, ?_⟩
      change ((r.num.natAbs : ℚ) / (r.den : ℚ)) = (2 : ℚ) ^ k * (q : ℚ)
      exact hr_eq
    obtain ⟨j, hj⟩ := hrel
    change ((m' : ℚ) / (n' : ℚ)) = (2 : ℚ) ^ j * ((r.num.natAbs : ℚ) / (r.den : ℚ)) at hj
    have hj0 : j = 0 := zpow_two_eq_zero_of_mem_Ico hlo' hhi'
      (by rwa [hr_eq]) (by rwa [hr_eq]) hj
    rw [hj0, zpow_zero, one_mul] at hj
    have hn'_ne : (n' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn'.ne'
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hmul_q : (m' : ℚ) * (r.den : ℚ) = (r.num.natAbs : ℚ) * (n' : ℚ) :=
      (div_eq_div_iff hn'_ne hden_ne).mp hj
    have hmul_nat : m' * r.den = r.num.natAbs * n' := by exact_mod_cast hmul_q
    have hcop' : Nat.Coprime m' n' := by
      rw [Nat.Coprime, Nat.gcd_comm]
      exact hgcd'
    have hdvd1 : m' ∣ r.num.natAbs :=
      hcop'.dvd_of_dvd_mul_right ⟨r.den, hmul_nat.symm⟩
    have hdvd2 : r.num.natAbs ∣ m' :=
      r.reduced.dvd_of_dvd_mul_right ⟨n', hmul_nat⟩
    have hm_eq : m' = r.num.natAbs := Nat.dvd_antisymm hdvd1 hdvd2
    subst hm_eq
    have hn_eq : r.den = n' := Nat.eq_of_mul_eq_mul_left hm' hmul_nat
    exact Prod.ext rfl hn_eq.symm

/-- The canonical numerator map $\mathcal{M} : \mathfrak{S} \to \mathbb{N}$, sending a musical
interval $\sigma$ to the unique positive integer $m_\sigma$ in its canonical reduced fraction
representative $m_\sigma / n_\sigma \in [1/2, 1)$. -/
noncomputable def intervalNum (σ : MusicalInterval) : ℕ :=
  (existsUnique_canonicalRep σ).choose.1

/-- The canonical denominator map $\mathcal{N} : \mathfrak{S} \to \mathbb{N}$, sending a musical
interval $\sigma$ to the unique positive integer $n_\sigma$ in its canonical reduced fraction
representative $m_\sigma / n_\sigma \in [1/2, 1)$. -/
noncomputable def intervalDen (σ : MusicalInterval) : ℕ :=
  (existsUnique_canonicalRep σ).choose.2

/-- The pair `(intervalNum σ, intervalDen σ)` is the canonical representative of `σ`. -/
theorem isCanonicalRep_intervalNum_intervalDen (σ : MusicalInterval) :
    IsCanonicalRep σ (intervalNum σ) (intervalDen σ) :=
  (existsUnique_canonicalRep σ).choose_spec.1

/-- Uniqueness characterization of `intervalNum` and `intervalDen`: they equal `(m, n)` if and
only if `IsCanonicalRep σ m n` holds. -/
theorem intervalNum_eq_and_intervalDen_eq_iff {σ : MusicalInterval} {m n : ℕ} :
    intervalNum σ = m ∧ intervalDen σ = n ↔ IsCanonicalRep σ m n := by
  constructor
  · rintro ⟨rfl, rfl⟩
    exact isCanonicalRep_intervalNum_intervalDen σ
  · intro h
    have heq := (existsUnique_canonicalRep σ).choose_spec.2 (m, n) h
    exact ⟨(Prod.ext_iff.mp heq).1.symm, (Prod.ext_iff.mp heq).2.symm⟩

/-- The canonical numerator $m_\sigma = \mathcal{M}(\sigma)$ is strictly positive. -/
theorem intervalNum_pos (σ : MusicalInterval) : 0 < intervalNum σ :=
  (isCanonicalRep_intervalNum_intervalDen σ).1

/-- The canonical denominator $n_\sigma = \mathcal{N}(\sigma)$ is strictly positive. -/
theorem intervalDen_pos (σ : MusicalInterval) : 0 < intervalDen σ :=
  (isCanonicalRep_intervalNum_intervalDen σ).2.1

/-- Every musical interval has canonical fraction $m_\sigma / n_\sigma$ representing $\sigma$. -/
theorem mkInterval_intervalNum_div_intervalDen (σ : MusicalInterval) :
    mkInterval ⟨(intervalNum σ : ℚ) / (intervalDen σ : ℚ),
      div_pos (Nat.cast_pos.mpr (intervalNum_pos σ))
        (Nat.cast_pos.mpr (intervalDen_pos σ))⟩ = σ :=
  (isCanonicalRep_intervalNum_intervalDen σ).2.2.1.symm

/-- The canonical fraction $m_\sigma / n_\sigma$ is at least $1/2$. -/
theorem half_le_intervalNum_div_intervalDen (σ : MusicalInterval) :
    (1 / 2 : ℚ) ≤ (intervalNum σ : ℚ) / (intervalDen σ : ℚ) :=
  (isCanonicalRep_intervalNum_intervalDen σ).2.2.2.1

/-- The canonical fraction $m_\sigma / n_\sigma$ is strictly less than $1$. -/
theorem intervalNum_div_intervalDen_lt_one (σ : MusicalInterval) :
    (intervalNum σ : ℚ) / (intervalDen σ : ℚ) < 1 :=
  (isCanonicalRep_intervalNum_intervalDen σ).2.2.2.2.1

/-- The canonical denominator and numerator satisfy $\mathrm{gcd}(n_\sigma, m_\sigma) = 1$. -/
theorem gcd_intervalDen_intervalNum (σ : MusicalInterval) :
    Nat.gcd (intervalDen σ) (intervalNum σ) = 1 :=
  (isCanonicalRep_intervalNum_intervalDen σ).2.2.2.2.2

/-- The canonical denominator $n_\sigma$ and numerator $m_\sigma$ are coprime. -/
theorem coprime_intervalDen_intervalNum (σ : MusicalInterval) :
    Nat.Coprime (intervalDen σ) (intervalNum σ) :=
  gcd_intervalDen_intervalNum σ

/-- The canonical numerator is strictly smaller than the canonical denominator:
$m_\sigma < n_\sigma$. -/
theorem intervalNum_lt_intervalDen (σ : MusicalInterval) : intervalNum σ < intervalDen σ := by
  have hn : (0 : ℚ) < (intervalDen σ : ℚ) := Nat.cast_pos.mpr (intervalDen_pos σ)
  have hlt : (intervalNum σ : ℚ) < (intervalDen σ : ℚ) :=
    (div_lt_one hn).mp (intervalNum_div_intervalDen_lt_one σ)
  exact_mod_cast hlt

/-- Every musical interval has canonical denominator at least $2$. -/
theorem two_le_intervalDen (σ : MusicalInterval) : 2 ≤ intervalDen σ := by
  have hm := intervalNum_pos σ
  have hlt := intervalNum_lt_intervalDen σ
  omega

/-- The canonical denominator satisfies $n_\sigma \le 2 m_\sigma$. -/
theorem intervalDen_le_two_mul_intervalNum (σ : MusicalInterval) :
    intervalDen σ ≤ 2 * intervalNum σ := by
  have hn : (0 : ℚ) < (intervalDen σ : ℚ) := Nat.cast_pos.mpr (intervalDen_pos σ)
  have hle := half_le_intervalNum_div_intervalDen σ
  have hq : (intervalDen σ : ℚ) ≤ 2 * (intervalNum σ : ℚ) := by
    have := mul_le_mul_of_nonneg_right hle hn.le
    rw [div_mul_cancel₀ _ hn.ne'] at this
    linarith
  exact_mod_cast hq

/-- The reciprocal canonical ratio $n_\sigma / m_\sigma$ satisfies $1 < n_\sigma / m_\sigma \le
2$. -/
theorem one_lt_and_le_two_intervalDen_div_intervalNum (σ : MusicalInterval) :
    1 < (intervalDen σ : ℚ) / (intervalNum σ : ℚ) ∧
      (intervalDen σ : ℚ) / (intervalNum σ : ℚ) ≤ 2 := by
  have hm : (0 : ℚ) < (intervalNum σ : ℚ) := Nat.cast_pos.mpr (intervalNum_pos σ)
  have hlt : (intervalNum σ : ℚ) < (intervalDen σ : ℚ) :=
    Nat.cast_lt.mpr (intervalNum_lt_intervalDen σ)
  have hle : (intervalDen σ : ℚ) ≤ 2 * (intervalNum σ : ℚ) := by
    exact_mod_cast intervalDen_le_two_mul_intervalNum σ
  exact ⟨(one_lt_div hm).mpr hlt, (div_le_iff₀ hm).mpr (by linarith)⟩

/-- A musical interval is uniquely determined by its canonical numerator and denominator. -/
theorem intervalNum_and_intervalDen_injective {σ τ : MusicalInterval}
    (hm : intervalNum σ = intervalNum τ) (hn : intervalDen σ = intervalDen τ) : σ = τ := by
  rw [← mkInterval_intervalNum_div_intervalDen σ, ← mkInterval_intervalNum_div_intervalDen τ]
  congr 1
  apply Subtype.ext
  change (intervalNum σ : ℚ) / (intervalDen σ : ℚ) =
    (intervalNum τ : ℚ) / (intervalDen τ : ℚ)
  rw [hm, hn]

private lemma isCanonicalRep_octave : IsCanonicalRep octave 1 2 := by
  refine ⟨by decide, by decide, ?_, by norm_num, by norm_num, by decide⟩
  rw [octave_eq_mkInterval_half]
  congr 1

/-- The canonical numerator of the octave is $m_{\mathfrak{o}} = 1$. -/
@[simp]
theorem intervalNum_octave : intervalNum octave = 1 :=
  ((intervalNum_eq_and_intervalDen_eq_iff.mpr isCanonicalRep_octave)).1

/-- The canonical denominator of the octave is $n_{\mathfrak{o}} = 2$. -/
@[simp]
theorem intervalDen_octave : intervalDen octave = 2 :=
  ((intervalNum_eq_and_intervalDen_eq_iff.mpr isCanonicalRep_octave)).2

/-- A musical interval equals the octave if and only if its canonical denominator is $2$. -/
theorem eq_octave_iff_intervalDen_eq_two (σ : MusicalInterval) :
    σ = octave ↔ intervalDen σ = 2 := by
  constructor
  · rintro rfl
    exact intervalDen_octave
  · intro hn
    have hm_pos := intervalNum_pos σ
    have hm_lt := intervalNum_lt_intervalDen σ
    have hm : intervalNum σ = 1 := by omega
    exact intervalNum_and_intervalDen_injective (hm.trans intervalNum_octave.symm)
      (hn.trans intervalDen_octave.symm)

/-- Any musical interval distinct from the octave has canonical denominator strictly greater
than $2$. -/
theorem intervalDen_gt_two_of_ne_octave {σ : MusicalInterval} (hσ : σ ≠ octave) :
    2 < intervalDen σ := by
  have hle := two_le_intervalDen σ
  have hne : intervalDen σ ≠ 2 := mt (eq_octave_iff_intervalDen_eq_two σ).mpr hσ
  omega

/-- Any musical interval distinct from the octave satisfies the strict inequality
$n_\sigma < 2 m_\sigma$. -/
theorem intervalDen_lt_two_mul_intervalNum_of_ne_octave {σ : MusicalInterval} (hσ : σ ≠ octave) :
    intervalDen σ < 2 * intervalNum σ := by
  have hle := intervalDen_le_two_mul_intervalNum σ
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hgcd := gcd_intervalDen_intervalNum σ
    rw [heq] at hgcd
    have hdvd : intervalNum σ ∣ Nat.gcd (2 * intervalNum σ) (intervalNum σ) :=
      Nat.dvd_gcd ⟨2, mul_comm _ _⟩ (dvd_refl _)
    rw [hgcd] at hdvd
    have hm1 : intervalNum σ = 1 := Nat.eq_one_of_dvd_one hdvd
    have hn2 : intervalDen σ = 2 := by omega
    exact hσ ((eq_octave_iff_intervalDen_eq_two σ).mpr hn2)

end Papers.arxiv_2409_04119
