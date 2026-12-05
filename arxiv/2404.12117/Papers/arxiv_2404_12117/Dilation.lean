module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander P. Mangerel, "On a Goldbach-Type
   Problem for the Liouville Function", arXiv:2404.12117, https://arxiv.org/abs/2404.12117, DOI:
   https://doi.org/10.1093/imrn/rnae149. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12117.ExpSum

import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.NormNum.Prime

/-!
# Iterative Descent and Full Exponential-Sum Dilation Property

This module constructs the partition sets $\mathcal{A}_{q,r}$ of
$\{1, \dots, p - 1\} \times \{0, \dots, q - 1\}$, defines the descent maps $\psi_r$ and pair
signatures, proves the transition invariants and signature product formula, and establishes the
full dilation property $S_\lambda(d\xi) = \lambda(d) S_\lambda(\xi)$ for all $1 \le d < p$.

## Main declarations

- `Papers.arxiv_2404_12117.iterSet`, `Papers.arxiv_2404_12117.psiR`,
  `Papers.arxiv_2404_12117.ValidChain`, `Papers.arxiv_2404_12117.IsSignature`,
  `Papers.arxiv_2404_12117.signature`, `Papers.arxiv_2404_12117.iterState`: partition sets
  $\mathcal{A}_{q,r}$, descent maps $\psi_r$, and pair signatures.
- `Papers.arxiv_2404_12117.psiR_add_mul_eq`, `Papers.arxiv_2404_12117.psiR_dvd`,
  `Papers.arxiv_2404_12117.psiR_fst_eq_fract`, `Papers.arxiv_2404_12117.psiR_mem_iterSet`,
  `Papers.arxiv_2404_12117.psiR_liouville_add`,
  `Papers.arxiv_2404_12117.psiR_liouville_mul_eq`: transition invariants of $\psi_r$.
- `Papers.arxiv_2404_12117.isSignature_signature`,
  `Papers.arxiv_2404_12117.isSignature_unique`: existence and uniqueness of pair signatures.
- `Papers.arxiv_2404_12117.liouville_mul_eq_prod_signature`: iterative product formula along a
  signature.
- `Papers.arxiv_2404_12117.liouvilleExpSum_mul_of_lt`: full dilation property
  $S_\lambda(d\xi) = \lambda(d) S_\lambda(\xi)$ for all $1 \le d < p$.

## Source correspondence

- `LGConjV5.tex` (`arXiv:2404.12117`):
  - Section 3.1: `iterSet`, `existsUnique_mem_iterSet`, `psiR`.
  - Lemma: `psiR_add_mul_eq`, `psiR_dvd`, `psiR_fst_eq_fract`,
    `psiR_mem_iterSet`, `psiR_liouville_add`, `psiR_liouville_mul_eq`.
  - Definition (`signature`): `ValidChain`, `IsSignature`, `signature`, `iterState`,
    `isSignature_signature`, `isSignature_unique`.
  - Lemma: `liouville_mul_eq_prod_signature`.
  - Proposition: `liouvilleExpSum_mul_of_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_12117

open ArithmeticFunction Complex Finset

/-- The partition sets $\mathcal{A}_{q,r}$ of $\{1, \dots, p - 1\} \times \{0, \dots, q - 1\}$
for $1 \le r \le q$. -/
def iterSet (p q r : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ico 1 p) ×ˢ (Finset.range q)).filter fun x ↦
    if r = q then x.2 = 0
    else 1 ≤ r ∧ r < q ∧ p * q < (x.1 + x.2 * p) * (r + 1) ∧ (x.1 + x.2 * p) * r < p * q

/-- Membership in `iterSet p q q` characterizes pairs $(m, 0)$ with $1 \le m < p$
(when $0 < q$). -/
theorem mem_iterSet_self_iff {p q : ℕ} (hq : 0 < q) (x : ℕ × ℕ) :
    x ∈ iterSet p q q ↔ 1 ≤ x.1 ∧ x.1 < p ∧ x.2 = 0 := by
  simp only [iterSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range,
    ↓reduceIte]
  omega

/-- Membership in `iterSet p q r` for $1 \le r < q$. -/
theorem mem_iterSet_of_lt_iff {p q r : ℕ} (hr1 : 1 ≤ r) (hrq : r < q) (x : ℕ × ℕ) :
    x ∈ iterSet p q r ↔
      1 ≤ x.1 ∧ x.1 < p ∧ x.2 < q ∧
        p * q < (x.1 + x.2 * p) * (r + 1) ∧ (x.1 + x.2 * p) * r < p * q := by
  simp only [iterSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hrq.ne), hr1, hrq, true_and]
  omega

/-- Real-division equivalence for membership in `iterSet p q r` ($1 \le r < q$). -/
theorem mem_iterSet_of_lt_iff_rdiv {p q r : ℕ} (hr1 : 1 ≤ r) (hrq : r < q) (x : ℕ × ℕ) :
    x ∈ iterSet p q r ↔
      1 ≤ x.1 ∧ x.1 < p ∧ x.2 < q ∧
        (p * q : ℝ) / ((r : ℝ) + 1) < (x.1 : ℝ) + (x.2 : ℝ) * (p : ℝ) ∧
        (x.1 : ℝ) + (x.2 : ℝ) * (p : ℝ) < (p * q : ℝ) / (r : ℝ) := by
  rw [mem_iterSet_of_lt_iff hr1 hrq]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  have h1 : (p * q : ℝ) / ((r : ℝ) + 1) < (x.1 : ℝ) + (x.2 : ℝ) * (p : ℝ) ↔
      p * q < (x.1 + x.2 * p) * (r + 1) := by
    rw [div_lt_iff₀ hr1_pos]
    exact_mod_cast Iff.rfl
  have h2 : (x.1 : ℝ) + (x.2 : ℝ) * (p : ℝ) < (p * q : ℝ) / (r : ℝ) ↔
      (x.1 + x.2 * p) * r < p * q := by
    rw [lt_div_iff₀ hr_pos]
    exact_mod_cast Iff.rfl
  rw [h1, h2]

/-- Partition property of $\{\mathcal{A}_{q,r}\}_{1 \le r \le q}$ on
$\{1, \dots, p - 1\} \times \{0, \dots, q - 1\}$. -/
theorem existsUnique_mem_iterSet {p q : ℕ} (hp : p.Prime) (hq1 : 1 < q) (hqp : q < p)
    {m j : ℕ} (hm1 : 1 ≤ m) (hmp : m < p) (hjq : j < q) :
    ∃! r : ℕ, 1 ≤ r ∧ r ≤ q ∧ (m, j) ∈ iterSet p q r := by
  by_cases hj0 : j = 0
  · refine ⟨q, ⟨by omega, le_rfl, (mem_iterSet_self_iff (by omega) (m, j)).mpr ⟨hm1, hmp, hj0⟩⟩,
      ?_⟩
    rintro r ⟨hr1, hrq, hmem⟩
    rcases eq_or_lt_of_le hrq with rfl | hr_lt
    · rfl
    · have hgt := ((mem_iterSet_of_lt_iff hr1 hr_lt (m, j)).mp hmem).2.2.2.1
      dsimp only at hgt
      rw [hj0, zero_mul, add_zero] at hgt
      nlinarith
  · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
    have hmjp_gt : p < m + j * p := by nlinarith
    have hmjp_pos : 0 < m + j * p := by omega
    have hmjp_lt : m + j * p < p * q := by
      have : j + 1 ≤ q := hjq
      nlinarith
    set r := (p * q) / (m + j * p)
    have hr1 : 1 ≤ r := Nat.div_pos hmjp_lt.le hmjp_pos
    have hr_lt : r < q := by
      rw [Nat.div_lt_iff_lt_mul hmjp_pos]
      nlinarith
    have hle : r * (m + j * p) ≤ p * q := Nat.div_mul_le_self (p * q) (m + j * p)
    have hgt : p * q < (r + 1) * (m + j * p) := by
      rw [mul_comm (r + 1)]
      exact Nat.lt_mul_div_succ (p * q) hmjp_pos
    have hne : r * (m + j * p) ≠ p * q := by
      intro heq
      have hpdvd : p ∣ r * (m + j * p) := ⟨q, heq⟩
      rcases hp.dvd_mul.mp hpdvd with hpr | hpmjp
      · exact absurd (Nat.le_of_dvd (by omega) hpr) (by omega)
      · have hpm : p ∣ m := (Nat.dvd_add_left (dvd_mul_left p j)).mp hpmjp
        exact absurd (Nat.le_of_dvd hm1 hpm) (by omega)
    have hmem_r : (m, j) ∈ iterSet p q r := by
      rw [mem_iterSet_of_lt_iff hr1 hr_lt]
      refine ⟨hm1, hmp, hjq, ?_, ?_⟩
      · simpa [mul_comm] using hgt
      · exact lt_of_le_of_ne (by simpa [mul_comm] using hle) (by simpa [mul_comm] using hne)
    refine ⟨r, ⟨hr1, hr_lt.le, hmem_r⟩, ?_⟩
    rintro s ⟨hs1, hsq, hmem_s⟩
    rcases eq_or_lt_of_le hsq with rfl | hs_lt
    · have := ((mem_iterSet_self_iff (by omega) (m, j)).mp hmem_s).2.2
      exact absurd this hj0
    · have hs_bounds := ((mem_iterSet_of_lt_iff hs1 hs_lt (m, j)).mp hmem_s).2.2.2
      dsimp only at hs_bounds
      by_contra hrs
      rcases lt_or_gt_of_ne hrs with hlt | hgt'
      · have hs1_le : s + 1 ≤ r := hlt
        have : (m + j * p) * (s + 1) ≤ (m + j * p) * r := Nat.mul_le_mul_left _ hs1_le
        have : (m + j * p) * r < p * q := by nlinarith
        omega
      · have hr1_le : r + 1 ≤ s := hgt'
        have : (m + j * p) * (r + 1) ≤ (m + j * p) * s := Nat.mul_le_mul_left _ hr1_le
        have : p * q < (m + j * p) * (r + 1) := by nlinarith
        omega

/-- The transition map $\psi_r(m, j) = (\lceil rm/p \rceil p - rm, q - jr - \lceil rm/p \rceil)$
for $1 \le r \le q - 1$. -/
noncomputable def psiR (p q r : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  (⌈(r * x.1 : ℝ) / p⌉₊ * p - r * x.1, q - x.2 * r - ⌈(r * x.1 : ℝ) / p⌉₊)

/-- Definitional expansion of `psiR`. -/
theorem psiR_def (p q r : ℕ) (x : ℕ × ℕ) :
    psiR p q r x =
      (⌈(r * x.1 : ℝ) / p⌉₊ * p - r * x.1, q - x.2 * r - ⌈(r * x.1 : ℝ) / p⌉₊) :=
  rfl

private lemma natCeil_mul_div_prime_eq {p r m : ℕ} (hp : p.Prime)
    (hr1 : 1 ≤ r) (hrp : r < p) (hm1 : 1 ≤ m) (hmp : m < p) :
    ⌈(r * m : ℝ) / p⌉₊ = (r * m) / p + 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hndvd : ¬ p ∣ r * m := by
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with hpr | hpm
    · exact absurd (Nat.le_of_dvd hr1 hpr) (by omega)
    · exact absurd (Nat.le_of_dvd hm1 hpm) (by omega)
  have hmod_pos : 0 < (r * m) % p :=
    Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hdiv_eq := Nat.div_add_mod (r * m) p
  have hlt1 : (((r * m) / p : ℕ) : ℝ) < (r * m : ℝ) / p := by
    rw [lt_div_iff₀ hp_pos]
    have hnat : ((r * m) / p) * p < r * m := by nlinarith
    exact_mod_cast hnat
  have hle2 : (r * m : ℝ) / p ≤ (((r * m) / p + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp_pos]
    have hnat : r * m ≤ ((r * m) / p + 1) * p := by
      have := Nat.mod_lt (r * m) hp.pos
      nlinarith
    exact_mod_cast hnat
  exact le_antisymm (Nat.ceil_le.mpr hle2) (Nat.succ_le_of_lt (Nat.lt_ceil.mpr hlt1))

/-- Explicit quotient-and-remainder form of `psiR` on `iterSet p q r`. -/
theorem psiR_eq_mod_div {p q r m j : ℕ} (hp : p.Prime) (hr1 : 1 ≤ r) (hrq : r < q)
    (hqp : q < p) (hmem : (m, j) ∈ iterSet p q r) :
    psiR p q r (m, j) = (p - (r * m) % p, q - j * r - ((r * m) / p + 1)) := by
  obtain ⟨hm1, hmp, _, _, _⟩ := (mem_iterSet_of_lt_iff hr1 hrq (m, j)).mp hmem
  dsimp only at hm1 hmp
  have hceil := natCeil_mul_div_prime_eq hp hr1 (hrq.trans hqp) hm1 hmp
  set d := (r * m) / p
  set rem := (r * m) % p
  have hdiv_eq : p * d + rem = r * m := Nat.div_add_mod (r * m) p
  have hmod_le : rem ≤ p := (Nat.mod_lt _ hp.pos).le
  rw [psiR_def]
  dsimp only
  rw [hceil]
  refine Prod.ext ?_ rfl
  have h1 : (d + 1) * p = r * m + (p - rem) := by
    zify [hmod_le]
    have hdivZ : (p : ℤ) * d + rem = (r : ℤ) * m := by exact_mod_cast hdiv_eq
    linear_combination hdivZ
  omega

/-- Fundamental linear combination identity $m' + j' p = pq - r(m + jp)$ for $(m', j') =
\psi_r(m, j)$. -/
theorem psiR_add_mul_eq {p q r m j : ℕ} (hp : p.Prime) (hr1 : 1 ≤ r) (hrq : r < q)
    (hqp : q < p) (hmem : (m, j) ∈ iterSet p q r) :
    (psiR p q r (m, j)).1 + (psiR p q r (m, j)).2 * p = p * q - (m + j * p) * r := by
  obtain ⟨hm1, hmp, _, _, hlt⟩ := (mem_iterSet_of_lt_iff hr1 hrq (m, j)).mp hmem
  dsimp only at hm1 hmp hlt
  rw [psiR_eq_mod_div hp hr1 hrq hqp hmem]
  dsimp only
  set d := (r * m) / p
  set rem := (r * m) % p
  have hdiv_eq : p * d + rem = r * m := Nat.div_add_mod (r * m) p
  have hmod_lt : rem < p := Nat.mod_lt _ hp.pos
  have hjr_bound : j * r + (d + 1) ≤ q := by
    have hp_mul : p * (j * r + d) < p * q := by
      have : p * d ≤ r * m := by omega
      nlinarith
    have := Nat.lt_of_mul_lt_mul_left hp_mul
    omega
  have hjr_le : j * r ≤ q := le_trans (Nat.le_add_right _ _) hjr_bound
  have hsub2_le : d + 1 ≤ q - j * r := Nat.le_sub_of_add_le' hjr_bound
  have hexpand : (p - rem) + (q - j * r - (d + 1)) * p + (m + j * p) * r = p * q := by
    zify [hmod_lt.le, hjr_le, hsub2_le]
    have hdivZ : (p : ℤ) * d + rem = (r : ℤ) * m := by exact_mod_cast hdiv_eq
    linear_combination -hdivZ
  omega

/-- Congruence preservation: if $q \mid m + jp$, then $q \mid m' + j'p$ for $(m', j') =
\psi_r(m, j)$. -/
theorem psiR_dvd {p q r m j : ℕ} (hp : p.Prime) (hr1 : 1 ≤ r) (hrq : r < q)
    (hqp : q < p) (hmem : (m, j) ∈ iterSet p q r) (hdvd : q ∣ m + j * p) :
    q ∣ (psiR p q r (m, j)).1 + (psiR p q r (m, j)).2 * p := by
  rw [psiR_add_mul_eq hp hr1 hrq hqp hmem]
  exact Nat.dvd_sub (dvd_mul_left q p) (dvd_mul_of_dvd_left hdvd r)

/-- Fractional-part representation of the first coordinate of $\psi_r(m, j)$:
$m' = p \{-rm / p\} = p (1 - \{rm / p\})$. -/
theorem psiR_fst_eq_fract {p q r m j : ℕ} (hp : p.Prime) (hr1 : 1 ≤ r) (hrq : r < q)
    (hqp : q < p) (hmem : (m, j) ∈ iterSet p q r) :
    ((psiR p q r (m, j)).1 : ℝ) = (p : ℝ) * Int.fract (-(r * m : ℝ) / p) ∧
      ((psiR p q r (m, j)).1 : ℝ) = (p : ℝ) * (1 - Int.fract ((r * m : ℝ) / p)) := by
  obtain ⟨hm1, hmp, _, _, _⟩ := (mem_iterSet_of_lt_iff hr1 hrq (m, j)).mp hmem
  dsimp only at hm1 hmp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hndvd : ¬ p ∣ r * m := by
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with hpr | hpm
    · exact absurd (Nat.le_of_dvd hr1 hpr) (by omega)
    · exact absurd (Nat.le_of_dvd hm1 hpm) (by omega)
  have hmod_pos : 0 < (r * m) % p :=
    Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hmod_lt : (r * m) % p < p := Nat.mod_lt _ hp.pos
  have hdiv_eq := Nat.div_add_mod (r * m) p
  have hfract : Int.fract ((r * m : ℝ) / p) = (((r * m) % p : ℕ) : ℝ) / p := by
    have hsplit : (r * m : ℝ) / p = (((r * m) / p : ℕ) : ℝ) + (((r * m) % p : ℕ) : ℝ) / p := by
      have hcast : (r * m : ℝ) = (p : ℝ) * (((r * m) / p : ℕ) : ℝ) + (((r * m) % p : ℕ) : ℝ) := by
        exact_mod_cast hdiv_eq.symm
      rw [hcast, add_div, mul_div_cancel_left₀ _ hp_pos.ne']
    rw [hsplit, Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨by positivity,
      (div_lt_one hp_pos).mpr (by exact_mod_cast hmod_lt)⟩]
  have hfst : ((psiR p q r (m, j)).1 : ℝ) = (p : ℝ) - (((r * m) % p : ℕ) : ℝ) := by
    rw [psiR_eq_mod_div hp hr1 hrq hqp hmem]
    dsimp only
    rw [Nat.cast_sub hmod_lt.le]
  have h2 : ((psiR p q r (m, j)).1 : ℝ) = (p : ℝ) * (1 - Int.fract ((r * m : ℝ) / p)) := by
    rw [hfst, hfract]
    field_simp [hp_pos.ne']
  have hfract_ne : Int.fract ((r * m : ℝ) / p) ≠ 0 := by
    rw [hfract]
    exact div_ne_zero (Nat.cast_ne_zero.mpr hmod_pos.ne') hp_pos.ne'
  have hneg_fract : Int.fract (-(r * m : ℝ) / p) = 1 - Int.fract ((r * m : ℝ) / p) := by
    rw [neg_div, Int.fract_neg hfract_ne]
  exact ⟨by rw [hneg_fract, h2], h2⟩

/-- Strict index advance: $\psi_r(m, j) \in \bigcup_{r + 1 \le s \le q} \mathcal{A}_{q,s}$. -/
theorem psiR_mem_iterSet {p q r m j : ℕ} (hp : p.Prime) (hr1 : 1 ≤ r) (hrq : r < q)
    (hqp : q < p) (hmem : (m, j) ∈ iterSet p q r) :
    ∃ s : ℕ, r < s ∧ s ≤ q ∧ psiR p q r (m, j) ∈ iterSet p q s := by
  obtain ⟨hm1, hmp, hjq, hgt, hlt⟩ := (mem_iterSet_of_lt_iff hr1 hrq (m, j)).mp hmem
  dsimp only at hm1 hmp hjq hgt hlt
  have hpsi := psiR_eq_mod_div hp hr1 hrq hqp hmem
  have hndvd : ¬ p ∣ r * m := by
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with hpr | hpm
    · exact absurd (Nat.le_of_dvd hr1 hpr) (by omega)
    · exact absurd (Nat.le_of_dvd hm1 hpm) (by omega)
  have hmod_pos : 0 < (r * m) % p :=
    Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hmod_lt : (r * m) % p < p := Nat.mod_lt _ hp.pos
  have hm'_pos : 1 ≤ (psiR p q r (m, j)).1 := by rw [hpsi]; dsimp only; omega
  have hm'_lt : (psiR p q r (m, j)).1 < p := by rw [hpsi]; dsimp only; omega
  have hj'_lt : (psiR p q r (m, j)).2 < q := by
    rw [hpsi]
    dsimp only
    set d := (r * m) / p
    clear_value d
    omega
  obtain ⟨s, ⟨hs1, hsq, hmem_s⟩, _⟩ :=
    existsUnique_mem_iterSet hp (by omega) hqp hm'_pos hm'_lt hj'_lt
  refine ⟨s, ?_, hsq, hmem_s⟩
  have hsum_eq := psiR_add_mul_eq hp hr1 hrq hqp hmem
  have hsum_lt2 : ((psiR p q r (m, j)).1 + (psiR p q r (m, j)).2 * p) * (r + 1) < p * q := by
    zify [hlt.le] at hsum_eq ⊢
    have hgtZ : (p : ℤ) * q < ((m : ℤ) + j * p) * (r + 1) := by exact_mod_cast hgt
    have hrZ : (1 : ℤ) ≤ r := by exact_mod_cast hr1
    nlinarith
  rcases eq_or_lt_of_le hsq with rfl | hs_lt
  · exact hrq
  · have hs_gt := ((mem_iterSet_of_lt_iff hs1 hs_lt _).mp hmem_s).2.2.2.1
    dsimp only at hs_gt
    by_contra hle_sr
    push Not at hle_sr
    have : (s + 1) ≤ (r + 1) := by omega
    have hle_prod := Nat.mul_le_mul_left ((psiR p q r (m, j)).1 + (psiR p q r (m, j)).2 * p) this
    omega

/-- Multiplicative step identity: if $|\mathcal{L}_\lambda(p)| = p - 1$ and $q \mid m + jp$, then
$\lambda(m + jp) = \lambda(r)\lambda(p - 1)\lambda(m' + j'p)$ for $(m', j') = \psi_r(m, j)$. -/
theorem psiR_liouville_add {p q r m j : ℕ} (hp : p.Prime)
    (hEq : |liouvilleConvSum p| = (p : ℤ) - 1) (hr1 : 1 ≤ r) (hrq : r < q) (hqp : q < p)
    (hmem : (m, j) ∈ iterSet p q r) (hdvd : q ∣ m + j * p) :
    liouville (m + j * p) =
      liouville r * liouville (p - 1) *
        liouville ((psiR p q r (m, j)).1 + (psiR p q r (m, j)).2 * p) := by
  obtain ⟨hm1, hmp, _, _, hlt⟩ := (mem_iterSet_of_lt_iff hr1 hrq (m, j)).mp hmem
  dsimp only at hm1 hmp hlt
  obtain ⟨t, ht⟩ := hdvd
  have ht1 : 1 ≤ t := by
    by_contra h0
    simp only [not_le, Nat.lt_one_iff] at h0
    subst h0
    simp at ht
    omega
  have htr_lt : t * r < p := by
    have : (q * t) * r < p * q := by rwa [← ht]
    have : q * (t * r) < q * p := by linarith
    exact Nat.lt_of_mul_lt_mul_left this
  have htr1 : 1 ≤ t * r := Nat.mul_pos ht1 hr1
  have hconv := liouville_mul_sub_eq_of_abs_liouvilleConvSum_eq hEq htr1 htr_lt
  have hsub_eq : p - t * r = ((psiR p q r (m, j)).1 + (psiR p q r (m, j)).2 * p) / q := by
    have hpsi := psiR_add_mul_eq hp hr1 hrq hqp hmem
    have hq_pos : 0 < q := by omega
    have hmul_q : q * (p - t * r) = (psiR p q r (m, j)).1 + (psiR p q r (m, j)).2 * p := by
      zify [htr_lt.le, hlt.le] at hpsi ⊢
      have htZ : (m : ℤ) + j * p = q * t := by exact_mod_cast ht
      linear_combination -hpsi + (r : ℤ) * htZ
    rw [← hmul_q, Nat.mul_div_cancel_left _ hq_pos]
  have hdvd_psi := psiR_dvd hp hr1 hrq hqp hmem ⟨t, ht⟩
  have hpsi_eq : (psiR p q r (m, j)).1 + (psiR p q r (m, j)).2 * p = q * (p - t * r) := by
    rw [hsub_eq, Nat.mul_div_cancel' hdvd_psi]
  have hstep : liouville (t * r) = liouville (p - 1) * liouville (p - t * r) := by
    calc
      liouville (t * r) = (liouville (t * r) * liouville (p - t * r)) * liouville (p - t * r) := by
          rw [mul_assoc, liouville_mul_self_eq_one (by omega), mul_one]
      _ = liouville (p - 1) * liouville (p - t * r) := by rw [hconv]
  rw [ht, hpsi_eq, liouville_apply_mul q t, liouville_apply_mul q (p - t * r)]
  calc
    liouville q * liouville t
      = liouville q * (liouville r * (liouville t * liouville r)) := by
          rw [← mul_assoc (liouville r), mul_comm (liouville r) (liouville t), mul_assoc,
            liouville_mul_self_eq_one (by omega), mul_one]
    _ = liouville q * (liouville r * liouville (t * r)) := by rw [liouville_apply_mul t r]
    _ = liouville q * (liouville r * (liouville (p - 1) * liouville (p - t * r))) := by
          rw [hstep]
    _ = liouville r * liouville (p - 1) * (liouville q * liouville (p - t * r)) := by ring

/-- Rewritten step identity:
$\lambda(m)\lambda(m + jp) = [\lambda(rm)\lambda((rm) \bmod p)] \lambda(m')\lambda(m' + j'p)$
for $(m', j') = \psi_r(m, j)$. -/
theorem psiR_liouville_mul_eq {p q r m j : ℕ} (hp : p.Prime)
    (hEq : |liouvilleConvSum p| = (p : ℤ) - 1) (hr1 : 1 ≤ r) (hrq : r < q) (hqp : q < p)
    (hmem : (m, j) ∈ iterSet p q r) (hdvd : q ∣ m + j * p) :
    liouville m * liouville (m + j * p) =
      (liouville (r * m) * liouville ((r * m) % p)) *
        (liouville (psiR p q r (m, j)).1 *
          liouville ((psiR p q r (m, j)).1 + (psiR p q r (m, j)).2 * p)) := by
  obtain ⟨hm1, hmp, _, _, _⟩ := (mem_iterSet_of_lt_iff hr1 hrq (m, j)).mp hmem
  dsimp only at hm1 hmp
  have hndvd : ¬ p ∣ r * m := by
    intro hdvd'
    rcases hp.dvd_mul.mp hdvd' with hpr | hpm
    · exact absurd (Nat.le_of_dvd hr1 hpr) (by omega)
    · exact absurd (Nat.le_of_dvd hm1 hpm) (by omega)
  have hmod_pos : 0 < (r * m) % p :=
    Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hmod_lt : (r * m) % p < p := Nat.mod_lt _ hp.pos
  have hm'_eq : (psiR p q r (m, j)).1 = p - (r * m) % p := by
    rw [psiR_eq_mod_div hp hr1 hrq hqp hmem]
  have hconv := liouville_mul_sub_eq_of_abs_liouvilleConvSum_eq hEq hmod_pos hmod_lt
  have hm'_rel : liouville (psiR p q r (m, j)).1 = liouville (p - 1) * liouville ((r * m) % p) := by
    rw [hm'_eq]
    calc
      liouville (p - (r * m) % p)
        = (liouville ((r * m) % p) * liouville (p - (r * m) % p)) * liouville ((r * m) % p) := by
            rw [mul_comm (liouville ((r * m) % p)), mul_assoc,
              liouville_mul_self_eq_one hmod_pos.ne', mul_one]
      _ = liouville (p - 1) * liouville ((r * m) % p) := by rw [hconv]
  have hadd := psiR_liouville_add hp hEq hr1 hrq hqp hmem hdvd
  have hp1_sq : liouville (p - 1) ^ 2 = 1 := liouville_sq_eq_one (by have := hp.two_le; omega)
  have hmod_sq : liouville ((r * m) % p) ^ 2 = 1 := liouville_sq_eq_one hmod_pos.ne'
  rw [hadd, hm'_rel, liouville_apply_mul r m]
  set A := liouville ((psiR p q r (m, j)).1 + (psiR p q r (m, j)).2 * p)
  calc
    liouville m * (liouville r * liouville (p - 1) * A)
      = liouville r * liouville m * liouville (p - 1) * A * 1 := by ring
    _ = liouville r * liouville m * liouville (p - 1) * A *
          (liouville ((r * m) % p) ^ 2) := by rw [hmod_sq]
    _ = (liouville r * liouville m * liouville ((r * m) % p)) *
          (liouville (p - 1) * liouville ((r * m) % p) * A) := by ring

/-- Recursive membership predicate for an orbit chain under $\psi_{r_1}, \dots, \psi_{r_k}$
terminating in $\mathcal{A}_{q,q}$. -/
def ValidChain (p q : ℕ) : ℕ × ℕ → List ℕ → Prop
  | x, [] => x ∈ iterSet p q q
  | x, r :: rs => 1 ≤ r ∧ r < q ∧ x ∈ iterSet p q r ∧ ValidChain p q (psiR p q r x) rs

/-- Signature predicate: $(r_1, \dots, r_k)$ is the signature of $(m, j)$ if
$1 \le r_1 < \dots < r_k < q$, each step lies in $\mathcal{A}_{q, r_i}$, and the terminal
iterate lies in $\mathcal{A}_{q,q}$. -/
def IsSignature (p q m j : ℕ) (rs : List ℕ) : Prop :=
  rs.Pairwise (· < ·) ∧ ValidChain p q (m, j) rs

/-- Intermediate state $(m_i, j_i)$ along a signature tuple `rs`. -/
noncomputable def iterState (p q : ℕ) (x : ℕ × ℕ) (rs : List ℕ) (i : ℕ) : ℕ × ℕ :=
  (rs.take i).foldl (fun acc r ↦ psiR p q r acc) x

/-- Evaluating `iterState` at step `0` returns the initial pair. -/
@[simp]
theorem iterState_zero (p q : ℕ) (x : ℕ × ℕ) (rs : List ℕ) :
    iterState p q x rs 0 = x := rfl

/-- One-step recursion for `iterState`. -/
theorem iterState_succ (p q : ℕ) (x : ℕ × ℕ) (rs : List ℕ) {i : ℕ} (hi : i < rs.length) :
    iterState p q x rs (i + 1) = psiR p q rs[i] (iterState p q x rs i) := by
  simp only [iterState, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Fuel-bounded recursive helper computing the signature of a pair. -/
noncomputable def signatureAux (p q : ℕ) : ℕ → ℕ × ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, x =>
    if 0 < q then
      if x.2 = 0 then []
      else
        let r := (p * q) / (x.1 + x.2 * p)
        r :: signatureAux p q fuel (psiR p q r x)
    else []

/-- Constructive signature of a pair $(m, j) \in \{1, \dots, p - 1\} \times \{0, \dots, q - 1\}$. -/
noncomputable def signature (p q m j : ℕ) : List ℕ :=
  signatureAux p q q (m, j)

private lemma validChain_bounds {p q : ℕ} {x : ℕ × ℕ} {rs : List ℕ}
    (hv : ValidChain p q x rs) : ∀ r ∈ rs, 1 ≤ r ∧ r < q := by
  induction rs generalizing x with
  | nil => simp
  | cons r rs ih =>
    rcases hv with ⟨hr1, hrq, _, hv'⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact ⟨hr1, hrq⟩
    · exact ih hv' s hs'

private lemma iterSet_unique {p q r₁ r₂ : ℕ} (hp : p.Prime) (hq1 : 1 < q) (hqp : q < p)
    {x : ℕ × ℕ} (hr₁1 : 1 ≤ r₁) (hr₁q : r₁ ≤ q) (h₁ : x ∈ iterSet p q r₁)
    (hr₂1 : 1 ≤ r₂) (hr₂q : r₂ ≤ q) (h₂ : x ∈ iterSet p q r₂) :
    r₁ = r₂ := by
  have hx : 1 ≤ x.1 ∧ x.1 < p ∧ x.2 < q := by
    rcases eq_or_lt_of_le hr₁q with rfl | hlt
    · have h := (mem_iterSet_self_iff (by omega) x).mp h₁
      exact ⟨h.1, h.2.1, by omega⟩
    · have h := (mem_iterSet_of_lt_iff hr₁1 hlt x).mp h₁
      exact ⟨h.1, h.2.1, h.2.2.1⟩
  have huniq := existsUnique_mem_iterSet hp hq1 hqp hx.1 hx.2.1 hx.2.2
  exact huniq.unique ⟨hr₁1, hr₁q, h₁⟩ ⟨hr₂1, hr₂q, h₂⟩

private lemma validChain_le_mem {p q : ℕ} (hp : p.Prime) (hq1 : 1 < q) (hqp : q < p) :
    ∀ (rs : List ℕ) {x : ℕ × ℕ}, ValidChain p q x rs →
      ∀ s ∈ rs, ∀ r : ℕ, 1 ≤ r → r ≤ q → x ∈ iterSet p q r → r ≤ s := by
  intro rs
  induction rs with
  | nil => simp
  | cons r₁ rs ih =>
    intro x hv s hs r hr1 hrq hxr
    rcases hv with ⟨hr₁1, hr₁q, hx_mem, hv'⟩
    have hrr₁ : r = r₁ :=
      iterSet_unique hp hq1 hqp hr1 hrq hxr hr₁1 hr₁q.le hx_mem
    subst hrr₁
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact le_rfl
    · obtain ⟨t, hrt, htq, hpsi_mem⟩ := psiR_mem_iterSet hp hr₁1 hr₁q hqp hx_mem
      exact hrt.le.trans (ih hv' s hs' t (by omega) htq hpsi_mem)

private lemma signatureAux_valid {p q : ℕ} (hp : p.Prime) (hq1 : 1 < q) (hqp : q < p) :
    ∀ (fuel : ℕ) {x : ℕ × ℕ} {r₀ : ℕ},
      1 ≤ r₀ → r₀ ≤ q → q - r₀ ≤ fuel → x ∈ iterSet p q r₀ →
        ValidChain p q x (signatureAux p q fuel x) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x r₀ hr₀1 hr₀q hfuel hmem
    have hr₀_eq : r₀ = q := by omega
    rw [hr₀_eq] at hmem
    have hx2 : x.2 = 0 := ((mem_iterSet_self_iff (by omega) x).mp hmem).2.2
    simp [signatureAux, ValidChain, hmem]
  | succ fuel ih =>
    intro x r₀ hr₀1 hr₀q hfuel hmem
    rcases eq_or_lt_of_le hr₀q with hr₀_eq | hr₀_lt
    · rw [hr₀_eq] at hmem
      have hx2 : x.2 = 0 := ((mem_iterSet_self_iff (by omega) x).mp hmem).2.2
      simp [signatureAux, show 0 < q by omega, hx2, ValidChain, hmem]
    · obtain ⟨hx1, hxp, hxq, hgt, hlt⟩ := (mem_iterSet_of_lt_iff hr₀1 hr₀_lt x).mp hmem
      have hx2_ne : x.2 ≠ 0 := by
        intro h0; rw [h0, zero_mul, add_zero] at hgt; nlinarith
      have hr_eq : (p * q) / (x.1 + x.2 * p) = r₀ := by
        have hle : r₀ * (x.1 + x.2 * p) ≤ p * q := by nlinarith
        have hlt' : p * q < (r₀ + 1) * (x.1 + x.2 * p) := by nlinarith
        exact Nat.div_eq_of_lt_le hle hlt'
      simp only [signatureAux, show 0 < q by omega, ↓reduceIte, hx2_ne, hr_eq]
      obtain ⟨s, hrs, hsq, hpsi_mem⟩ := psiR_mem_iterSet hp hr₀1 hr₀_lt hqp hmem
      exact ⟨hr₀1, hr₀_lt, hmem, ih (by omega) hsq (by omega) hpsi_mem⟩

/-- `signature p q m j` satisfies `IsSignature p q m j`. -/
theorem isSignature_signature {p q m j : ℕ} (hp : p.Prime) (hq1 : 1 < q) (hqp : q < p)
    (hm1 : 1 ≤ m) (hmp : m < p) (hjq : j < q) :
    IsSignature p q m j (signature p q m j) := by
  obtain ⟨r₀, ⟨hr₀1, hr₀q, hmem⟩, _⟩ := existsUnique_mem_iterSet hp hq1 hqp hm1 hmp hjq
  have hv : ValidChain p q (m, j) (signature p q m j) :=
    signatureAux_valid hp hq1 hqp q hr₀1 hr₀q (by omega) hmem
  refine ⟨?_, hv⟩
  suffices ∀ (rs : List ℕ) (x : ℕ × ℕ), ValidChain p q x rs → rs.Pairwise (· < ·) from
    this _ _ hv
  intro rs
  induction rs with
  | nil => intro _ _; simp
  | cons r rs ih =>
    intro x hv_step
    rcases hv_step with ⟨hr1, hrq, hmem_x, hv'⟩
    refine List.pairwise_cons.mpr ⟨fun s hs ↦ ?_, ih _ hv'⟩
    obtain ⟨t, hrt, htq, hpsi_mem⟩ := psiR_mem_iterSet hp hr1 hrq hqp hmem_x
    exact hrt.trans_le (validChain_le_mem hp hq1 hqp rs hv' s hs t (by omega) htq hpsi_mem)

/-- Uniqueness of the signature of $(m, j)$. -/
theorem isSignature_unique {p q m j : ℕ} (hp : p.Prime) (hq1 : 1 < q) (hqp : q < p)
    {rs : List ℕ} (hsig : IsSignature p q m j rs) :
    rs = signature p q m j := by
  suffices ∀ (rs₁ rs₂ : List ℕ) (x : ℕ × ℕ),
      ValidChain p q x rs₁ → ValidChain p q x rs₂ → rs₁ = rs₂ by
    rcases hsig with ⟨_, hv₁⟩
    cases rs with
    | nil =>
      have hm1 : 1 ≤ m := ((mem_iterSet_self_iff (by omega) (m, j)).mp hv₁).1
      have hmp : m < p := ((mem_iterSet_self_iff (by omega) (m, j)).mp hv₁).2.1
      have hj0 : j = 0 := ((mem_iterSet_self_iff (by omega) (m, j)).mp hv₁).2.2
      exact this [] _ (m, j) hv₁ (isSignature_signature hp hq1 hqp hm1 hmp (by omega)).2
    | cons r₁ rs' =>
      rcases hv₁ with ⟨hr₁1, hr₁q, hx_mem, hv'⟩
      obtain ⟨hm1, hmp, hjq, _, _⟩ := (mem_iterSet_of_lt_iff hr₁1 hr₁q (m, j)).mp hx_mem
      exact this (r₁ :: rs') _ (m, j) ⟨hr₁1, hr₁q, hx_mem, hv'⟩
        (isSignature_signature hp hq1 hqp hm1 hmp hjq).2
  intro rs₁
  induction rs₁ with
  | nil =>
    intro rs₂ x hv₁ hv₂
    cases rs₂ with
    | nil => rfl
    | cons r₂ rs₂' =>
      rcases hv₂ with ⟨hr₂1, hr₂q, hmem₂, _⟩
      have hne : q = r₂ := iterSet_unique hp hq1 hqp (by omega) le_rfl hv₁ hr₂1 hr₂q.le hmem₂
      omega
  | cons r₁ rs₁' ih =>
    intro rs₂ x hv₁ hv₂
    rcases hv₁ with ⟨hr₁1, hr₁q, hmem₁, hv₁'⟩
    cases rs₂ with
    | nil =>
      have hne : r₁ = q := iterSet_unique hp hq1 hqp hr₁1 hr₁q.le hmem₁ (by omega) le_rfl hv₂
      omega
    | cons r₂ rs₂' =>
      rcases hv₂ with ⟨hr₂1, hr₂q, hmem₂, hv₂'⟩
      have hr_eq : r₁ = r₂ := iterSet_unique hp hq1 hqp hr₁1 hr₁q.le hmem₁ hr₂1 hr₂q.le hmem₂
      subst hr_eq
      rw [ih rs₂' _ hv₁' hv₂']

/-- Iterative product identity along a signature: if $p$ is prime,
$|\mathcal{L}_\lambda(p)| = p - 1$, $1 < q < p$, $q \mid m + jp$, and $(m, j)$ has signature
$(r_1, \dots, r_k)$, then
$\lambda(m)\lambda(m + jp) = \prod_{i=0}^{k-1} \lambda(m_i r_{i+1})
\lambda((r_{i+1} m_i) \bmod p)$. -/
theorem liouville_mul_eq_prod_signature {p q m j : ℕ} (hp : p.Prime)
    (hEq : |liouvilleConvSum p| = (p : ℤ) - 1) (hq1 : 1 < q) (hqp : q < p)
    (hdvd : q ∣ m + j * p) {rs : List ℕ} (hsig : IsSignature p q m j rs) :
    liouville m * liouville (m + j * p) =
      ∏ i : Fin rs.length,
        (liouville ((iterState p q (m, j) rs i).1 * rs[i]) *
          liouville ((rs[i] * (iterState p q (m, j) rs i).1) % p)) := by
  suffices ∀ (rs : List ℕ) (x : ℕ × ℕ), ValidChain p q x rs → q ∣ x.1 + x.2 * p →
      liouville x.1 * liouville (x.1 + x.2 * p) =
        ∏ i : Fin rs.length,
          (liouville ((iterState p q x rs i).1 * rs[i]) *
            liouville ((rs[i] * (iterState p q x rs i).1) % p)) from
    this rs (m, j) hsig.2 hdvd
  intro rs
  induction rs with
  | nil =>
    intro x hv _
    have hx := (mem_iterSet_self_iff (by omega) x).mp hv
    simp only [hx.2.2, zero_mul, add_zero, List.length_nil, Fin.prod_univ_zero]
    exact liouville_mul_self_eq_one (by omega)
  | cons r rs' ih =>
    intro x hv hdvd_x
    rcases hv with ⟨hr1, hrq, hmem_x, hv'⟩
    have hstep := psiR_liouville_mul_eq hp hEq hr1 hrq hqp hmem_x hdvd_x
    have hdvd' := psiR_dvd hp hr1 hrq hqp hmem_x hdvd_x
    have hrec := ih (psiR p q r x) hv' hdvd'
    simp only [List.length_cons, Fin.prod_univ_succ, Fin.getElem_fin, Fin.val_zero, iterState_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    have hstate : ∀ i : Fin rs'.length,
        iterState p q x (r :: rs') (i.1 + 1) = iterState p q (psiR p q r x) rs' i.1 := by
      intro i
      simp [iterState, List.take_succ_cons]
    simp_rw [hstate]
    simp only [Fin.getElem_fin] at hrec
    rw [← hrec, mul_comm x.1 r]
    exact hstep

private lemma validChain_iterState_fst_mem {p q : ℕ} :
    ∀ (rs : List ℕ) (x : ℕ × ℕ), ValidChain p q x rs →
      ∀ i : Fin rs.length, 1 ≤ (iterState p q x rs i).1 ∧ (iterState p q x rs i).1 < p := by
  intro rs
  induction rs with
  | nil => intro x _ i; exact Fin.elim0 i
  | cons r rs' ih =>
    intro x hv i
    rcases hv with ⟨hr1, hrq, hmem_x, hv'⟩
    obtain ⟨hx1, hxp, _, _, _⟩ := (mem_iterSet_of_lt_iff hr1 hrq x).mp hmem_x
    refine Fin.cases ?_ ?_ i
    · exact ⟨hx1, hxp⟩
    · intro j
      have hstate : iterState p q x (r :: rs') j.succ = iterState p q (psiR p q r x) rs' j := by
        simp [iterState, List.take_succ_cons]
      rw [hstate]
      exact ih (psiR p q r x) hv' j

private lemma liouvilleExpSum_prime_mul_of_lt_dil {p q : ℕ} [NeZero p] (hp : p.Prime)
    (hEq : |liouvilleConvSum p| = (p : ℤ) - 1) (hq : q.Prime) (hq3 : 3 < q) (hqp : q < p)
    (hdil_lt : ∀ r : ℕ, 1 ≤ r → r < q →
      ∀ ζ : ZMod p, liouvilleExpSum p ((r : ZMod p) * ζ) =
        (liouville r : ℂ) * liouvilleExpSum p ζ)
    (ξ : ZMod p) :
    liouvilleExpSum p ((q : ZMod p) * ξ) = (liouville q : ℂ) * liouvilleExpSum p ξ := by
  have : Fact p.Prime := ⟨hp⟩
  have hq1 : 1 < q := hq.one_lt
  have hq_eq_neg : liouville q = -1 := liouville_apply_prime hq
  have hpair_one : ∀ m j : ℕ, 1 ≤ m → m < p → j < q → q ∣ m + j * p →
      liouville m * liouville (m + j * p) = 1 := by
    intro m j hm1 hmp hjq hdvd
    set rs := signature p q m j
    have hsig := isSignature_signature hp hq1 hqp hm1 hmp hjq
    rw [liouville_mul_eq_prod_signature hp hEq hq1 hqp hdvd hsig]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hr_mem : rs[i] ∈ rs := List.getElem_mem i.2
    obtain ⟨hr1, hrq⟩ := validChain_bounds hsig.2 rs[i] hr_mem
    obtain ⟨hmi1, hmip⟩ := validChain_iterState_fst_mem rs (m, j) hsig.2 i
    have hper := liouville_mod_eq_mul_of_dilation hp hr1 (hrq.trans hqp)
      (hdil_lt rs[i] hr1 hrq) hmi1 hmip
    rw [hper, liouville_apply_mul _ rs[i], mul_comm (liouville _) (liouville rs[i])]
    calc
      liouville rs[i] * liouville (iterState p q (m, j) rs i).1 *
          (liouville rs[i] * liouville (iterState p q (m, j) rs i).1)
        = (liouville rs[i] ^ 2) * (liouville (iterState p q (m, j) rs i).1 ^ 2) := by ring
      _ = 1 := by rw [liouville_sq_eq_one (by omega), liouville_sq_eq_one (by omega), mul_one]
  have hq_ne : (q : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
    exact absurd (Nat.le_of_dvd hq.pos hdvd) (by omega)
  have hinner := sum_liouvilleExpSum_mul_conj p q
  have hrow : ∀ m ∈ Finset.Ico 1 p,
      (∑ n ∈ Finset.Ico 1 p,
        if ((q * n : ℕ) : ZMod p) = (m : ZMod p) then
          (liouville m : ℂ) * (liouville n : ℂ)
        else 0) = -1 := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    set n₀ := ((q : ZMod p)⁻¹ * (m : ZMod p)).val
    have hn₀_cast : (n₀ : ZMod p) = (q : ZMod p)⁻¹ * (m : ZMod p) := ZMod.natCast_zmod_val _
    have hn₀_lt : n₀ < p := ZMod.val_lt _
    have hm_ne : (m : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp h0
      exact absurd (Nat.le_of_dvd hm.1 hdvd) (by omega)
    have hn₀_pos : 1 ≤ n₀ := by
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      have : (n₀ : ZMod p) = 0 := by simp [h0]
      rw [hn₀_cast] at this
      exact mul_ne_zero (inv_ne_zero hq_ne) hm_ne this
    have hcong : ((q * n₀ : ℕ) : ZMod p) = (m : ZMod p) := by
      push_cast
      rw [hn₀_cast, ← mul_assoc, mul_inv_cancel₀ hq_ne, one_mul]
    rw [Finset.sum_eq_single n₀]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcong h)]
      have hsub_dvd : (p : ℤ) ∣ ((q * n₀ : ℤ) - (m : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [← Nat.cast_mul]
        exact sub_eq_zero.mpr hcong
      obtain ⟨jZ, hjZ⟩ := hsub_dvd
      have hm_le_qn : m ≤ q * n₀ := by
        by_contra hlt_qn
        push Not at hlt_qn
        have hj_neg : jZ < 0 := by nlinarith
        have : (p : ℤ) * jZ ≤ -(p : ℤ) := by nlinarith
        omega
      have hj_nn : 0 ≤ jZ := by nlinarith
      set j := jZ.toNat
      have hj_eq : q * n₀ = m + j * p := by
        have hjZ_eq : (j : ℤ) = jZ := Int.toNat_of_nonneg hj_nn
        zify
        rw [hjZ_eq]
        linarith
      have hp1 := hpair_one m j hm.1 hm.2 (by nlinarith) ⟨n₀, hj_eq.symm⟩
      have hmul_val : liouville m * liouville n₀ = -1 := by
        have hstep : liouville q * (liouville m * liouville n₀) = 1 := by
          calc
            liouville q * (liouville m * liouville n₀)
              = liouville m * (liouville q * liouville n₀) := by ring
            _ = liouville m * liouville (q * n₀) := by rw [← liouville_apply_mul q n₀]
            _ = liouville m * liouville (m + j * p) := by rw [hj_eq]
            _ = 1 := hp1
        rw [hq_eq_neg] at hstep
        linarith
      exact_mod_cast hmul_val
    · intro n hn hnn₀
      rw [Finset.mem_Ico] at hn
      have hne : ((q * n : ℕ) : ZMod p) ≠ (m : ZMod p) := by
        intro hcast
        have heq_z : (n : ZMod p) = (n₀ : ZMod p) := by
          rw [hn₀_cast, ← hcast]
          push_cast
          rw [← mul_assoc, inv_mul_cancel₀ hq_ne, one_mul]
        exact hnn₀ ((ZMod.val_natCast_of_lt hn.2).symm.trans
          ((congrArg ZMod.val heq_z).trans (ZMod.val_natCast_of_lt hn₀_lt)))
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hn₀_pos, hn₀_lt⟩) hnot
  have hdouble :
      (∑ m ∈ Finset.Ico 1 p, ∑ n ∈ Finset.Ico 1 p,
        if ((q * n : ℕ) : ZMod p) = (m : ZMod p) then
          (liouville m : ℂ) * (liouville n : ℂ)
        else 0) = -((p - 1 : ℕ) : ℂ) := by
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_neg_one]
  rw [hdouble] at hinner
  have hinner' : ∑ ζ : ZMod p, liouvilleExpSum p ((q : ZMod p) * ζ) *
      starRingEnd ℂ (liouvilleExpSum p ζ) = (-1 : ℤ) * (p : ℂ) * ((p - 1 : ℕ) : ℂ) := by
    rw [hinner]; push_cast; ring
  have hres := liouvilleExpSum_dilate_of_inner_eq p hp hq1.le hqp (-1) (by norm_num) hinner' ξ
  simpa [hq_eq_neg] using hres

/-- Full exponential-sum dilation property: if $p$ is prime and $|\mathcal{L}_\lambda(p)| = p - 1$,
then for every $1 \le d < p$ and $\xi \in \mathbb{Z}/p\mathbb{Z}$,
$S_\lambda(d\xi) = \lambda(d) S_\lambda(\xi)$. -/
theorem liouvilleExpSum_mul_of_lt {p : ℕ} [NeZero p] (hp : p.Prime)
    (hEq : |liouvilleConvSum p| = (p : ℤ) - 1) {d : ℕ} (hd1 : 1 ≤ d) (hdp : d < p) (ξ : ZMod p) :
    liouvilleExpSum p ((d : ZMod p) * ξ) = (liouville d : ℂ) * liouvilleExpSum p ξ := by
  have : Fact p.Prime := ⟨hp⟩
  induction d using Nat.strong_induction_on generalizing ξ with
  | ind q ih =>
    rcases eq_or_lt_of_le hd1 with rfl | hq1
    · simp [liouville_apply_one]
    · by_cases hq_prime : q.Prime
      · have hq_eq_neg : liouville q = -1 := liouville_apply_prime hq_prime
        rcases lt_trichotomy q 3 with hq2 | rfl | hq3
        · have hq_eq : q = 2 := by omega
          subst hq_eq
          rcases eq_or_lt_of_le (show 3 ≤ p by omega) with rfl | hp3
          · rw [hq_eq_neg]
            simp only [Int.cast_neg, Int.cast_one, neg_one_mul, liouvilleExpSum_def]
            have hico : Finset.Ico 1 3 = {1, 2} := by decide
            rw [hico, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
              Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), liouville_apply_one, hq_eq_neg]
            push_cast
            have h22 : (2 : ZMod 3) * 2 = 1 := rfl
            have h4 : (2 : ZMod 3) * ((2 : ZMod 3) * ξ) = ξ := by
              rw [← mul_assoc, h22, one_mul]
            simp_rw [one_mul, h4]
            ring
          · rw [Nat.cast_ofNat, liouvilleExpSum_two_mul hp hp3 hEq ξ, hq_eq_neg]
            push_cast; ring
        · rw [Nat.cast_ofNat, liouvilleExpSum_three_mul hp hdp hEq ξ, hq_eq_neg]
          push_cast; ring
        · exact liouvilleExpSum_prime_mul_of_lt_dil hp hEq hq_prime hq3 hdp
            (fun r hr1 hrq ζ ↦ ih r hrq hr1 (hrq.trans hdp) ζ) ξ
      · obtain ⟨a, ⟨b, hb⟩, ha2, haq⟩ := Nat.exists_dvd_of_not_prime2 hq1 hq_prime
        have hb1 : 1 < b := by nlinarith
        have hbq : b < q := by nlinarith
        rw [hb, Nat.cast_mul, mul_assoc, ih a haq (by omega) (haq.trans hdp) ((b : ZMod p) * ξ),
          ih b hbq hb1.le (hbq.trans hdp) ξ, liouville_apply_mul a b]
        push_cast
        ring

end Papers.arxiv_2404_12117
