module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Hyčko, "An algorithm for counting
   number of all (normal) fuzzy subgroups in $U_{6n}$", arXiv:2402.12543v1,
   https://arxiv.org/abs/2402.12543v1. Original paper copyright (c) 2024 Marek Hyčko, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12543.Subgroups

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Normal Subgroups of $U_{6n}$ and Prime-Power Parameterization

This module classifies all normal subgroups of $U_{6n}$ ($n \ge 1$) and develops the extended
prime-power parameterization of all subgroups and normal subgroups of $U_{6n}$:

- **Normality criteria** (`subgroupA_normal_iff`, `subgroupAB_normal`,
  `subgroupABPow_not_normal`, `subgroupAB1_not_normal`, `subgroupAB2_not_normal`): proves that
  $\langle a^t \rangle \trianglelefteq U_{6n}$ iff $t$ is even, $\langle a^t, b \rangle
  \trianglelefteq U_{6n}$ for all $t \mid 2n$, and none of the non-degenerate cyclic subgroups
  $\langle a^t b \rangle$ or $\langle a^t b^2 \rangle$ is normal.
- **Complete normal subgroup classification** (`NormalSubgroupTag`, `normalSubgroupEquiv`,
  `allNormalSubgroups_classification`): every normal subgroup of $U_{6n}$ is uniquely represented by
  either `cyclicA t` ($t \mid 2n$, $t$ even) or `semidirectAB t` ($t \mid 2n$).
- **Extended prime-power parameterization** (`ExtendedPrimeDecomp`, `canonicalExtendedPrimeDecomp`,
  `subgroup_primePower_classification`, `normalSubgroup_primePower_classification`,
  `subgroupEquiv_primePower`, `normalSubgroupEquiv_primePower`, `card_subgroups_eq`,
  `card_normalSubgroups_eq`): parameterizes all subgroups and normal subgroups of $U_{6n}$ via the
  extended canonical decomposition $n = 2^{p_2} 3^{p_3} \prod_{p \in P} p^{k_p}$ ($p \neq 2, 3$).

## Main declarations

- `Papers.arxiv_2402_12543.U6n.subgroupA_normal_iff`,
  `Papers.arxiv_2402_12543.U6n.subgroupAB_normal`,
  `Papers.arxiv_2402_12543.U6n.subgroupABPow_not_normal`.
- `Papers.arxiv_2402_12543.U6n.NormalSubgroupTag`,
  `Papers.arxiv_2402_12543.U6n.allNormalSubgroups_classification`,
  `Papers.arxiv_2402_12543.U6n.normalSubgroupEquiv`.
- `Papers.arxiv_2402_12543.U6n.ExtendedPrimeDecomp`,
  `Papers.arxiv_2402_12543.U6n.canonicalExtendedPrimeDecomp`,
  `Papers.arxiv_2402_12543.U6n.subgroup_primePower_classification`,
  `Papers.arxiv_2402_12543.U6n.normalSubgroup_primePower_classification`,
  `Papers.arxiv_2402_12543.U6n.card_subgroups_eq`,
  `Papers.arxiv_2402_12543.U6n.card_normalSubgroups_eq`.

## Source correspondence

Formalizes Section 1 (Normal subgroup classification and prime-power parameterization) of Marek
Hyčko, *"An algorithm for counting number of all (normal) fuzzy subgroups in $U_{6n}$"*,
`arXiv:2402.12543v1` (`main.tex`, lines 148–239):
- `\label{thm:allnormal}`: `allNormalSubgroups_classification`, `normalSubgroupEquiv`.
- Extended prime-power parameterization (`main.tex:221–239`): `ExtendedPrimeDecomp`,
  `subgroup_primePower_classification`, `normalSubgroup_primePower_classification`,
  `card_subgroups_eq`, `card_normalSubgroups_eq`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_12543

namespace U6n

/-! ### 1. Normality Criteria for Subgroups of $U_{6n}$ -/

private lemma pow_a_mem_center_of_even (n t : ℕ) [NeZero n] (hteven : Even t) :
    (a n) ^ t ∈ Subgroup.center (U6n n) := by
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨⟨⟨r, _⟩, ⟨s, _⟩⟩, rfl, _⟩ := exists_unique_canonical n g
  have hright : ((a n) ^ r * (b n) ^ s) * (a n) ^ t = (a n) ^ (r + t) * (b n) ^ s := by
    simpa [pow_zero, mul_one] using canonical_mul_even n r s t 0 hteven
  have hleft : (a n) ^ t * ((a n) ^ r * (b n) ^ s) = (a n) ^ (r + t) * (b n) ^ s := by
    rcases Nat.even_or_odd r with hreven | hrodd
    · have h := canonical_mul_even n t 0 r s hreven
      simpa [pow_zero, mul_one, zero_add, Nat.add_comm t r] using h
    · have h := canonical_mul_odd n t 0 r s hrodd
      simpa [pow_zero, mul_one, mul_zero, zero_add, Nat.add_comm t r] using h
  exact hright.trans hleft.symm

/-- Normality criterion for $\langle a^t \rangle$: for $t \mid 2n$ ($n \ge 1$),
$\langle a^t \rangle$ is normal in $U_{6n}$ if and only if $t$ is even. -/
theorem subgroupA_normal_iff (n t : ℕ) [NeZero n] (ht : t ∣ 2 * n) :
    (subgroupA n t).Normal ↔ Even t := by
  constructor
  · intro hnorm
    by_contra hne
    have htodd : Odd t := Nat.not_even_iff_odd.mp hne
    obtain ⟨m, rfl⟩ := htodd
    have hconj : b n * (a n) ^ (2 * m + 1) * (b n)⁻¹ ∈ subgroupA n (2 * m + 1) :=
      hnorm.conj_mem ((a n) ^ (2 * m + 1)) (pow_a_mem_subgroupA n (2 * m + 1)) (b n)
    have hcomm2m : b n * (a n) ^ (2 * m) = (a n) ^ (2 * m) * b n :=
      Subgroup.mem_center_iff.mp (pow_a_mem_center_of_even n (2 * m) ⟨m, two_mul m⟩) (b n)
    have hbinv : (b n)⁻¹ = (b n) ^ 2 := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', b_pow_three]
    have hcalc : b n * (a n) ^ (2 * m + 1) * (b n)⁻¹ =
        (a n) ^ (2 * m + 1) * (b n) ^ 1 := by
      calc b n * (a n) ^ (2 * m + 1) * (b n)⁻¹
          = (b n * (a n) ^ (2 * m)) * a n * (b n) ^ 2 := by
            rw [pow_succ, hbinv, mul_assoc (b n) ((a n) ^ (2 * m)) (a n)]
        _ = (a n) ^ (2 * m) * (b n * a n) * (b n) ^ 2 := by rw [hcomm2m]; group
        _ = (a n) ^ (2 * m) * (a n * (b n) ^ 2) * (b n) ^ 2 := by rw [b_mul_a]
        _ = ((a n) ^ (2 * m) * a n) * ((b n) ^ 2 * (b n) ^ 2) := by group
        _ = ((a n) ^ (2 * m) * a n) * ((b n) ^ 3 * b n) := by
            rw [← pow_add, show (2 : ℕ) + 2 = 3 + 1 by decide, pow_add, pow_one]
        _ = (a n) ^ (2 * m + 1) * (b n) ^ 1 := by
            rw [← pow_succ, b_pow_three, one_mul, pow_one]
    rw [hcalc] at hconj
    have hmem :=
      (canonical_mem_subgroupA_iff n (2 * m + 1) (2 * m + 1) 1 ht (by decide)).mp hconj
    omega
  · intro hteven
    have hle : subgroupA n t ≤ Subgroup.center (U6n n) := by
      rw [subgroupA_def, Subgroup.closure_le, Set.singleton_subset_iff]
      exact pow_a_mem_center_of_even n t hteven
    exact Subgroup.normal_of_le_center hle

/-- Realization of $\langle a^t, b \rangle$ ($t \mid 2n$) as the preimage of a subgroup of the
abelian quotient $\mathbb{Z}/2n\mathbb{Z}$ under `projA n`. -/
theorem subgroupAB_eq_comap_projA (n t : ℕ) [NeZero n] (ht : t ∣ 2 * n) :
    subgroupAB n t =
      (Subgroup.closure {Multiplicative.ofAdd (t : ZMod (2 * n))}).comap (projA n) := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  refine le_antisymm ?_ ?_
  · rw [subgroupAB_def, Subgroup.closure_le]
    intro y hy
    rcases hy with rfl | rfl
    · rw [SetLike.mem_coe, Subgroup.mem_comap, map_pow, projA_a, ← ofAdd_nsmul, nsmul_one]
      exact Subgroup.subset_closure (Set.mem_singleton _)
    · rw [SetLike.mem_coe, Subgroup.mem_comap, projA_b]
      exact Subgroup.one_mem _
  · intro x hx
    obtain ⟨⟨⟨r, _⟩, ⟨s, _⟩⟩, rfl, _⟩ := exists_unique_canonical n x
    rw [Subgroup.mem_comap, projA_canonical, ← Subgroup.zpowers_eq_closure,
      Subgroup.mem_zpowers_iff] at hx
    obtain ⟨z, hz⟩ := hx
    have hadd : (r : ZMod (2 * n)) = z * (t : ZMod (2 * n)) := by
      have h1 := Multiplicative.ofAdd.injective hz
      simpa [zsmul_eq_mul] using h1.symm
    obtain ⟨k, _, hk⟩ := exists_lt_div_of_zmod_mul_eq h2n ht ⟨z, hadd⟩
    have hzdvd : ((2 * n : ℕ) : ℤ) ∣ (r : ℤ) - (t * k : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [← Nat.cast_mul, hk, sub_self]
    obtain ⟨c, hc⟩ := hzdvd
    have ⟨q, hq⟩ := ht
    have htr : t ∣ r := by
      refine Int.ofNat_dvd.mp ⟨(q : ℤ) * c + (k : ℤ), ?_⟩
      calc (r : ℤ) = ((r : ℤ) - (t * k : ℤ)) + (t * k : ℤ) := by ring
        _ = ((2 * n : ℕ) : ℤ) * c + (t * k : ℤ) := by rw [hc]
        _ = ((t * q : ℕ) : ℤ) * c + (t * k : ℤ) := by rw [hq]
        _ = (t : ℤ) * ((q : ℤ) * c + (k : ℤ)) := by push_cast; ring
    exact (canonical_mem_subgroupAB_iff n t r s ht).mpr htr

/-- Every subgroup $\langle a^t, b \rangle$ ($t \mid 2n$, $n \ge 1$) is normal in $U_{6n}$. -/
theorem subgroupAB_normal (n t : ℕ) [NeZero n] (ht : t ∣ 2 * n) :
    (subgroupAB n t).Normal := by
  rw [subgroupAB_eq_comap_projA n t ht]
  infer_instance

/-- None of the non-degenerate cyclic subgroups $\langle a^t b \rangle$ ($s = 1$) or
$\langle a^t b^2 \rangle$ ($s = 2$) is normal in $U_{6n}$ ($n \ge 1$). -/
theorem subgroupABPow_not_normal (n t s : ℕ) [NeZero n] (ht : t ∣ 2 * n)
    (hvalid : Odd t ∨ (Even t ∧ (2 * n / t) % 3 = 0)) (hs : s = 1 ∨ s = 2) :
    ¬ (subgroupABPow n t s).Normal := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  have htlt : t < 2 * n := by
    by_contra hge
    have hteq : t = 2 * n := le_antisymm (Nat.le_of_dvd h2n ht) (not_lt.mp hge)
    rcases hvalid with htodd | ⟨_, hdvd3⟩
    · exact (Nat.not_even_iff_odd.mpr htodd)
        (hteq ▸ even_iff_two_dvd.mpr (dvd_mul_right 2 n))
    · rw [hteq, Nat.div_self h2n] at hdvd3
      omega
  have hq1 : 1 < 2 * n / t := by
    by_contra hle
    push Not at hle
    have h2 : 2 * n ≤ t := by
      calc 2 * n = t * (2 * n / t) := (Nat.mul_div_cancel' ht).symm
        _ ≤ t * 1 := Nat.mul_le_mul_left t hle
        _ = t := mul_one t
    omega
  intro hnorm
  have hconj : a n * ((a n) ^ t * (b n) ^ s) * (a n)⁻¹ ∈ subgroupABPow n t s :=
    hnorm.conj_mem ((a n) ^ t * (b n) ^ s) (gen_mem_subgroupABPow n t s) (a n)
  have hcomm_at : a n * (a n) ^ t = (a n) ^ t * a n := by rw [← pow_succ', ← pow_succ]
  have hconj_eq : a n * ((a n) ^ t * (b n) ^ s) * (a n)⁻¹ = (a n) ^ t * (b n) ^ (3 - s) := by
    rcases hs with rfl | rfl
    · calc a n * ((a n) ^ t * (b n) ^ 1) * (a n)⁻¹
          = (a n * (a n) ^ t) * b n * (a n)⁻¹ := by simp; group
        _ = (a n) ^ t * (a n * b n) * (a n)⁻¹ := by rw [hcomm_at]; group
        _ = (a n) ^ t * ((b n) ^ 2 * a n) * (a n)⁻¹ := by rw [b_sq_mul_a]
        _ = (a n) ^ t * (b n) ^ (3 - 1) := by norm_num; group
    · calc a n * ((a n) ^ t * (b n) ^ 2) * (a n)⁻¹
          = (a n * (a n) ^ t) * (b n) ^ 2 * (a n)⁻¹ := by group
        _ = (a n) ^ t * (a n * (b n) ^ 2) * (a n)⁻¹ := by rw [hcomm_at]; group
        _ = (a n) ^ t * (b n * a n) * (a n)⁻¹ := by rw [b_mul_a]
        _ = (a n) ^ t * (b n) ^ (3 - 2) := by norm_num; group
  rw [hconj_eq] at hconj
  obtain ⟨k, hk, hpow⟩ := (mem_subgroupABPow_valid n t s ht hvalid _).mp hconj
  have hp := congrArg (projA n) hpow
  simp only [map_pow, projA_canonical] at hp
  have hadd : ((t * k : ℕ) : ZMod (2 * n)) = ((t * 1 : ℕ) : ZMod (2 * n)) := by
    have h1 := Multiplicative.ofAdd.injective hp
    simpa [nsmul_eq_mul, mul_comm _ (t : ZMod (2 * n))] using h1
  have hk1 : k = 1 := (zmod_mul_eq_iff_of_dvd h2n ht hk hq1).mp hadd
  subst hk1
  have hcanon : (a n) ^ t * (b n) ^ s = (a n) ^ t * (b n) ^ (3 - s) := by simpa using hpow
  have hs_eq := ((canonical_eq_iff n htlt htlt (by omega) (by omega)).mp hcanon).2
  omega

/-- For $t \mid 2n$ ($n \ge 1$) with $t$ odd or $3 \mid (2n/t)$, $\langle a^t b \rangle$ is not
normal in $U_{6n}$. -/
theorem subgroupAB1_not_normal (n t : ℕ) [NeZero n] (ht : t ∣ 2 * n)
    (hvalid : Odd t ∨ (Even t ∧ (2 * n / t) % 3 = 0)) :
    ¬ (subgroupAB1 n t).Normal := by
  rw [← subgroupABPow_one]
  exact subgroupABPow_not_normal n t 1 ht hvalid (Or.inl rfl)

/-- For $t \mid 2n$ ($n \ge 1$) with $t$ odd or $3 \mid (2n/t)$, $\langle a^t b^2 \rangle$ is not
normal in $U_{6n}$. -/
theorem subgroupAB2_not_normal (n t : ℕ) [NeZero n] (ht : t ∣ 2 * n)
    (hvalid : Odd t ∨ (Even t ∧ (2 * n / t) % 3 = 0)) :
    ¬ (subgroupAB2 n t).Normal := by
  rw [← subgroupABPow_two]
  exact subgroupABPow_not_normal n t 2 ht hvalid (Or.inr rfl)

/-! ### 2. Complete Classification of Normal Subgroups -/

/-- Canonical index type for the mutually distinct normal subgroups of $U_{6n}$:
1. `cyclicA t` representing $\langle a^t \rangle$ for $1 \le t \le 2n$, $t \mid 2n$, $t$ even,
2. `semidirectAB t` representing $\langle a^t, b \rangle$ for $1 \le t \le 2n$, $t \mid 2n$. -/
inductive NormalSubgroupTag (n : ℕ) : Type
  | cyclicA (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * n) (hdvd : t ∣ 2 * n) (heven : Even t)
  | semidirectAB (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * n) (hdvd : t ∣ 2 * n)

/-- Embedding from `NormalSubgroupTag n` into `SubgroupTag n`. -/
@[expose] def NormalSubgroupTag.toSubgroupTag {n : ℕ} : NormalSubgroupTag n → SubgroupTag n
  | .cyclicA t ht1 ht2 hdvd _ => .cyclicA t ht1 ht2 hdvd
  | .semidirectAB t ht1 ht2 hdvd => .semidirectAB t ht1 ht2 hdvd

/-- Map from canonical normal subgroup indices `NormalSubgroupTag n` to subgroups of `U6n n`. -/
@[expose] def NormalSubgroupTag.toSubgroup {n : ℕ} (s : NormalSubgroupTag n) : Subgroup (U6n n) :=
  s.toSubgroupTag.toSubgroup

@[simp] lemma NormalSubgroupTag.toSubgroup_cyclicA {n t : ℕ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * n) (hdvd : t ∣ 2 * n) (heven : Even t) :
    (NormalSubgroupTag.cyclicA t ht1 ht2 hdvd heven).toSubgroup = subgroupA n t :=
  rfl

@[simp] lemma NormalSubgroupTag.toSubgroup_semidirectAB {n t : ℕ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * n) (hdvd : t ∣ 2 * n) :
    (NormalSubgroupTag.semidirectAB t ht1 ht2 hdvd).toSubgroup = subgroupAB n t :=
  rfl

lemma NormalSubgroupTag.toSubgroupTag_injective {n : ℕ} :
    Function.Injective (NormalSubgroupTag.toSubgroupTag (n := n)) := by
  rintro (⟨t₁, ht₁1, ht₁2, hdvd₁, he₁⟩ | ⟨t₁, ht₁1, ht₁2, hdvd₁⟩)
    (⟨t₂, ht₂1, ht₂2, hdvd₂, he₂⟩ | ⟨t₂, ht₂1, ht₂2, hdvd₂⟩) h
  · simp only [NormalSubgroupTag.toSubgroupTag, SubgroupTag.cyclicA.injEq] at h
    subst h
    rfl
  · simp [NormalSubgroupTag.toSubgroupTag] at h
  · simp [NormalSubgroupTag.toSubgroupTag] at h
  · simp only [NormalSubgroupTag.toSubgroupTag, SubgroupTag.semidirectAB.injEq] at h
    subst h
    rfl

/-- Every subgroup indexed by `NormalSubgroupTag n` ($n \ge 1$) is normal in `U6n n`. -/
instance NormalSubgroupTag.instNormal {n : ℕ} [NeZero n] (s : NormalSubgroupTag n) :
    s.toSubgroup.Normal := by
  rcases s with ⟨t, _, _, hdvd, heven⟩ | ⟨t, _, _, hdvd⟩
  · exact (subgroupA_normal_iff n t hdvd).mpr heven
  · exact subgroupAB_normal n t hdvd

/-- Injectivity (mutual distinction) of `NormalSubgroupTag.toSubgroup` on `U6n n` ($n \ge 1$). -/
theorem NormalSubgroupTag.toSubgroup_injective (n : ℕ) [NeZero n] :
    Function.Injective (NormalSubgroupTag.toSubgroup (n := n)) :=
  (SubgroupTag.toSubgroup_injective n).comp NormalSubgroupTag.toSubgroupTag_injective

/-- Complete classification of all normal subgroups of $U_{6n}$:
every normal subgroup $H \trianglelefteq U_{6n}$ ($n \ge 1$) is uniquely represented by an index
`s : NormalSubgroupTag n`, i.e., `∃! s : NormalSubgroupTag n, s.toSubgroup = H`. -/
theorem allNormalSubgroups_classification (n : ℕ) [NeZero n] (H : Subgroup (U6n n))
    [hN : H.Normal] :
    ∃! s : NormalSubgroupTag n, s.toSubgroup = H := by
  rcases exists_subgroup_classification n H with
    ⟨t, ht1, ht2, hdvd, rfl⟩ | ⟨t, ht1, ht2, hdvd, rfl⟩ |
    ⟨t, _, _, hdvd, hv, rfl⟩ | ⟨t, _, _, hdvd, hv, rfl⟩
  · have heven : Even t := (subgroupA_normal_iff n t hdvd).mp hN
    exact ⟨.cyclicA t ht1 ht2 hdvd heven, rfl,
      fun s hs ↦ NormalSubgroupTag.toSubgroup_injective n hs⟩
  · exact ⟨.semidirectAB t ht1 ht2 hdvd, rfl,
      fun s hs ↦ NormalSubgroupTag.toSubgroup_injective n hs⟩
  · exact absurd hN (subgroupAB1_not_normal n t hdvd hv)
  · exact absurd hN (subgroupAB2_not_normal n t hdvd hv)

/-- Explicit bijection `NormalSubgroupTag n ≃ {H : Subgroup (U6n n) // H.Normal}` between
canonical normal subgroup indices and all normal subgroups of $U_{6n}$ ($n \ge 1$). -/
@[expose] noncomputable def normalSubgroupEquiv (n : ℕ) [NeZero n] :
    NormalSubgroupTag n ≃ {H : Subgroup (U6n n) // H.Normal} :=
  Equiv.ofBijective
    (fun s ↦ ⟨s.toSubgroup, s.instNormal⟩)
    ⟨fun _s₁ _s₂ h ↦ NormalSubgroupTag.toSubgroup_injective n (Subtype.ext_iff.mp h),
     fun ⟨H, hN⟩ ↦
       let ⟨s, hs, _⟩ := @allNormalSubgroups_classification n _ H hN
       ⟨s, Subtype.ext hs⟩⟩

@[simp] lemma normalSubgroupEquiv_apply_coe {n : ℕ} [NeZero n] (s : NormalSubgroupTag n) :
    (normalSubgroupEquiv n s : Subgroup (U6n n)) = s.toSubgroup :=
  rfl

/-! ### 3. Extended Prime-Power Parameterization (`main.tex:221–239`) -/

/-- Extended prime-power decomposition $n = 2^{p_2} 3^{p_3} \prod_{p \in P} p^{k_p}$ where $P$
is a finite set of primes distinct from $2$ and $3$, and `exp p = 0` outside $P$. -/
structure ExtendedPrimeDecomp (n : ℕ) where
  /-- The 2-adic valuation $p_2 = v_2(n) \ge 0$. -/
  p₂ : ℕ
  /-- The 3-adic valuation $p_3 = v_3(n) \ge 0$. -/
  p₃ : ℕ
  /-- Finite set $P$ of prime factors of $n$ distinct from $2$ and $3$. -/
  oddPrimes : Finset ℕ
  /-- Prime-power exponent function $p \mapsto k_p$ supported on `oddPrimes`. -/
  exp : ℕ → ℕ
  /-- Every element of `oddPrimes` is a prime distinct from $2$ and $3$. -/
  prime_mem : ∀ p ∈ oddPrimes, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3
  /-- Exponents vanish outside `oddPrimes`. -/
  exp_zero_of_notMem : ∀ p ∉ oddPrimes, exp p = 0
  /-- Extended canonical factorization identity $n = 2^{p_2} 3^{p_3} \prod_{p \in P} p^{k_p}$. -/
  eq_prod : n = 2 ^ p₂ * 3 ^ p₃ * ∏ p ∈ oddPrimes, p ^ exp p

/-- Value $2^{s_2} 3^{s_3} \prod_{p \in P} p^{t_p}$ of a prime-power exponent tuple. -/
@[expose] def evalPrimeDecomp (s₂ s₃ : ℕ) (P : Finset ℕ) (t : ℕ → ℕ) : ℕ :=
  2 ^ s₂ * 3 ^ s₃ * ∏ p ∈ P, p ^ t p

/-- Unfolding equation for `evalPrimeDecomp`. -/
theorem evalPrimeDecomp_def (s₂ s₃ : ℕ) (P : Finset ℕ) (t : ℕ → ℕ) :
    evalPrimeDecomp s₂ s₃ P t = 2 ^ s₂ * 3 ^ s₃ * ∏ p ∈ P, p ^ t p :=
  rfl

private lemma evalPrimeDecomp_ne_zero (s₂ s₃ : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3) (t : ℕ → ℕ) :
    evalPrimeDecomp s₂ s₃ P t ≠ 0 := by
  rw [evalPrimeDecomp_def]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ (by decide))) ?_
  exact Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hP p hp).1.ne_zero

private lemma factorization_evalPrimeDecomp (s₂ s₃ : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3) (t : ℕ → ℕ) :
    (evalPrimeDecomp s₂ s₃ P t).factorization =
      Finsupp.single 2 s₂ + Finsupp.single 3 s₃ +
        ∑ p ∈ P, Finsupp.single p (t p) := by
  rw [evalPrimeDecomp_def]
  have h1 : 2 ^ s₂ * 3 ^ s₃ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ (by decide))
  have h2 : (∏ p ∈ P, p ^ t p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hP p hp).1.ne_zero
  rw [Nat.factorization_mul h1 h2,
    Nat.factorization_mul (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ (by decide)),
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
    Nat.factorization_prod (fun p hp ↦ pow_ne_zero _ (hP p hp).1.ne_zero)]
  congr 1
  exact Finset.sum_congr rfl (fun p hp ↦ (hP p hp).1.factorization_pow)

private lemma finsupp_sum_single_apply (P : Finset ℕ) (t : ℕ → ℕ) (q : ℕ) :
    (∑ p ∈ P, Finsupp.single p (t p)) q = ∑ p ∈ P, Finsupp.single p (t p) q := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private lemma factorization_evalPrimeDecomp_two (s₂ s₃ : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3) (t : ℕ → ℕ) :
    (evalPrimeDecomp s₂ s₃ P t).factorization 2 = s₂ := by
  rw [factorization_evalPrimeDecomp s₂ s₃ P hP t, Finsupp.add_apply, Finsupp.add_apply]
  have h22 : (Finsupp.single 2 s₂) 2 = s₂ := Finsupp.single_eq_same
  have h32 : (Finsupp.single 3 s₃) 2 = 0 := Finsupp.single_eq_of_ne (by decide)
  have hsum : (∑ p ∈ P, Finsupp.single p (t p)) 2 = 0 := by
    rw [finsupp_sum_single_apply]
    exact Finset.sum_eq_zero (fun p hp ↦ Finsupp.single_eq_of_ne (hP p hp).2.1.symm)
  rw [h22, h32, hsum, add_zero, add_zero]

private lemma factorization_evalPrimeDecomp_three (s₂ s₃ : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3) (t : ℕ → ℕ) :
    (evalPrimeDecomp s₂ s₃ P t).factorization 3 = s₃ := by
  rw [factorization_evalPrimeDecomp s₂ s₃ P hP t, Finsupp.add_apply, Finsupp.add_apply]
  have h23 : (Finsupp.single 2 s₂) 3 = 0 := Finsupp.single_eq_of_ne (by decide)
  have h33 : (Finsupp.single 3 s₃) 3 = s₃ := Finsupp.single_eq_same
  have hsum : (∑ p ∈ P, Finsupp.single p (t p)) 3 = 0 := by
    rw [finsupp_sum_single_apply]
    exact Finset.sum_eq_zero (fun p hp ↦ Finsupp.single_eq_of_ne (hP p hp).2.2.symm)
  rw [h23, h33, hsum, zero_add, add_zero]

private lemma factorization_evalPrimeDecomp_mem (s₂ s₃ : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3) (t : ℕ → ℕ) {q : ℕ} (hq : q ∈ P) :
    (evalPrimeDecomp s₂ s₃ P t).factorization q = t q := by
  rw [factorization_evalPrimeDecomp s₂ s₃ P hP t, Finsupp.add_apply, Finsupp.add_apply]
  have h2q : (Finsupp.single 2 s₂) q = 0 := Finsupp.single_eq_of_ne (hP q hq).2.1
  have h3q : (Finsupp.single 3 s₃) q = 0 := Finsupp.single_eq_of_ne (hP q hq).2.2
  have hsum : (∑ p ∈ P, Finsupp.single p (t p)) q = t q := by
    rw [finsupp_sum_single_apply]
    exact (Finset.sum_eq_single q
      (fun p _ hpq ↦ (Finsupp.single_eq_of_ne hpq.symm : (Finsupp.single p (t p)) q = 0))
      (fun hnot ↦ absurd hq hnot)).trans Finsupp.single_eq_same
  rw [h2q, h3q, hsum, add_zero, zero_add]

private lemma factorization_evalPrimeDecomp_notMem (s₂ s₃ : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3) (t : ℕ → ℕ)
    {q : ℕ} (hqP : q ∉ P) (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    (evalPrimeDecomp s₂ s₃ P t).factorization q = 0 := by
  rw [factorization_evalPrimeDecomp s₂ s₃ P hP t, Finsupp.add_apply, Finsupp.add_apply]
  have h2q : (Finsupp.single 2 s₂) q = 0 := Finsupp.single_eq_of_ne hq2
  have h3q : (Finsupp.single 3 s₃) q = 0 := Finsupp.single_eq_of_ne hq3
  have hsum : (∑ p ∈ P, Finsupp.single p (t p)) q = 0 := by
    rw [finsupp_sum_single_apply]
    exact Finset.sum_eq_zero (fun p hp ↦ Finsupp.single_eq_of_ne (fun h ↦ hqP (h ▸ hp)))
  rw [h2q, h3q, hsum]

/-- Canonical extended prime decomposition of any $n \ge 1$ (`[NeZero n]`) obtained from
`Nat.factorization n`. -/
@[expose] noncomputable def canonicalExtendedPrimeDecomp (n : ℕ) [NeZero n] :
    ExtendedPrimeDecomp n where
  p₂ := n.factorization 2
  p₃ := n.factorization 3
  oddPrimes := (n.primeFactors.erase 2).erase 3
  exp := fun p ↦ if p ∈ (n.primeFactors.erase 2).erase 3 then n.factorization p else 0
  prime_mem := fun p hp ↦ by
    have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
    have hp' := Finset.mem_erase.mp (Finset.mem_erase.mp hp).2
    exact ⟨Nat.prime_of_mem_primeFactors hp'.2, hp'.1, hp3⟩
  exp_zero_of_notMem := fun p hp ↦ by simp [hp]
  eq_prod := by
    set P := (n.primeFactors.erase 2).erase 3
    have hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3 := fun p hp ↦ by
      have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
      have hp' := Finset.mem_erase.mp (Finset.mem_erase.mp hp).2
      exact ⟨Nat.prime_of_mem_primeFactors hp'.2, hp'.1, hp3⟩
    set k : ℕ → ℕ := fun p ↦ if p ∈ P then n.factorization p else 0
    change n = evalPrimeDecomp (n.factorization 2) (n.factorization 3) P k
    have hn0 : n ≠ 0 := NeZero.ne n
    have he0 : evalPrimeDecomp (n.factorization 2) (n.factorization 3) P k ≠ 0 :=
      evalPrimeDecomp_ne_zero _ _ P hP k
    refine Nat.eq_of_factorization_eq hn0 he0 (fun q ↦ ?_)
    by_cases hq2 : q = 2
    · subst hq2
      rw [factorization_evalPrimeDecomp_two _ _ P hP k]
    · by_cases hq3 : q = 3
      · subst hq3
        rw [factorization_evalPrimeDecomp_three _ _ P hP k]
      · by_cases hqP : q ∈ P
        · rw [factorization_evalPrimeDecomp_mem _ _ P hP k hqP]
          simp [k, hqP]
        · rw [factorization_evalPrimeDecomp_notMem _ _ P hP k hqP hq2 hq3]
          have hqnf : q ∉ n.primeFactors := by
            intro hmem
            exact hqP (Finset.mem_erase.mpr ⟨hq3, Finset.mem_erase.mpr ⟨hq2, hmem⟩⟩)
          rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at hqnf

/-- Existence of an extended prime-power decomposition $n = 2^{p_2} 3^{p_3} \prod_{p \in P} p^{k_p}$
for every positive integer $n \ge 1$. -/
theorem exists_extendedPrimeDecomp (n : ℕ) [NeZero n] :
    Nonempty (ExtendedPrimeDecomp n) :=
  ⟨canonicalExtendedPrimeDecomp n⟩

private lemma two_mul_eq_evalPrimeDecomp {n : ℕ} (d : ExtendedPrimeDecomp n) :
    2 * n = evalPrimeDecomp (d.p₂ + 1) d.p₃ d.oddPrimes d.exp := by
  nth_rw 1 [d.eq_prod]
  rw [evalPrimeDecomp_def, pow_succ']
  ring

/-- Characterization of divisors $1 \le k \le 2n$, $k \mid 2n$ in terms of an extended prime-power
decomposition $n = 2^{p_2} 3^{p_3} \prod_{p \in P} p^{k_p}$, together with uniqueness of the
exponents $(s_2, s_3, (t_p)_{p \in P})$. -/
theorem mem_divisors_two_mul_iff_primePower {n : ℕ} [NeZero n] (d : ExtendedPrimeDecomp n) (k : ℕ) :
    (1 ≤ k ∧ k ≤ 2 * n ∧ k ∣ 2 * n) ↔
      ∃ s₂ s₃ : ℕ, ∃ t : ℕ → ℕ,
        s₂ ≤ d.p₂ + 1 ∧ s₃ ≤ d.p₃ ∧
        (∀ p ∈ d.oddPrimes, t p ≤ d.exp p) ∧
        (∀ p ∉ d.oddPrimes, t p = 0) ∧
        k = evalPrimeDecomp s₂ s₃ d.oddPrimes t := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  have h2n_eq : 2 * n = evalPrimeDecomp (d.p₂ + 1) d.p₃ d.oddPrimes d.exp :=
    two_mul_eq_evalPrimeDecomp d
  constructor
  · rintro ⟨hk1, _, hdvd⟩
    have hk0 : k ≠ 0 := by omega
    refine ⟨k.factorization 2, k.factorization 3,
      fun p ↦ if p ∈ d.oddPrimes then k.factorization p else 0,
      ?_, ?_, ?_, fun p hp ↦ by simp [hp], ?_⟩
    · have hle := (Nat.factorization_le_iff_dvd hk0 (Nat.ne_of_gt h2n)).mpr hdvd 2
      rwa [h2n_eq, factorization_evalPrimeDecomp_two _ _ d.oddPrimes d.prime_mem d.exp] at hle
    · have hle := (Nat.factorization_le_iff_dvd hk0 (Nat.ne_of_gt h2n)).mpr hdvd 3
      rwa [h2n_eq, factorization_evalPrimeDecomp_three _ _ d.oddPrimes d.prime_mem d.exp] at hle
    · intro p hp
      have hle := (Nat.factorization_le_iff_dvd hk0 (Nat.ne_of_gt h2n)).mpr hdvd p
      simp only [hp, ↓reduceIte]
      rwa [h2n_eq, factorization_evalPrimeDecomp_mem _ _ d.oddPrimes d.prime_mem d.exp hp] at hle
    · set t : ℕ → ℕ := fun p ↦ if p ∈ d.oddPrimes then k.factorization p else 0
      have he0 : evalPrimeDecomp (k.factorization 2) (k.factorization 3) d.oddPrimes t ≠ 0 :=
        evalPrimeDecomp_ne_zero _ _ d.oddPrimes d.prime_mem t
      refine Nat.eq_of_factorization_eq hk0 he0 (fun q ↦ ?_)
      by_cases hq2 : q = 2
      · subst hq2; rw [factorization_evalPrimeDecomp_two _ _ d.oddPrimes d.prime_mem t]
      · by_cases hq3 : q = 3
        · subst hq3; rw [factorization_evalPrimeDecomp_three _ _ d.oddPrimes d.prime_mem t]
        · by_cases hqP : q ∈ d.oddPrimes
          · rw [factorization_evalPrimeDecomp_mem _ _ d.oddPrimes d.prime_mem t hqP]
            simp [t, hqP]
          · rw [factorization_evalPrimeDecomp_notMem _ _ d.oddPrimes d.prime_mem t hqP hq2 hq3]
            have hle := (Nat.factorization_le_iff_dvd hk0 (Nat.ne_of_gt h2n)).mpr hdvd q
            rw [h2n_eq, factorization_evalPrimeDecomp_notMem _ _ d.oddPrimes d.prime_mem d.exp
              hqP hq2 hq3] at hle
            omega
  · rintro ⟨s₂, s₃, t, hs₂, hs₃, ht, _, rfl⟩
    set k := evalPrimeDecomp s₂ s₃ d.oddPrimes t
    have hk0 : k ≠ 0 := evalPrimeDecomp_ne_zero s₂ s₃ d.oddPrimes d.prime_mem t
    have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hdvd : k ∣ 2 * n := by
      rw [h2n_eq, ← Nat.factorization_le_iff_dvd hk0
        (evalPrimeDecomp_ne_zero _ _ d.oddPrimes d.prime_mem d.exp)]
      intro q
      by_cases hq2 : q = 2
      · subst hq2
        rw [factorization_evalPrimeDecomp_two _ _ d.oddPrimes d.prime_mem t,
          factorization_evalPrimeDecomp_two _ _ d.oddPrimes d.prime_mem d.exp]
        exact hs₂
      · by_cases hq3 : q = 3
        · subst hq3
          rw [factorization_evalPrimeDecomp_three _ _ d.oddPrimes d.prime_mem t,
            factorization_evalPrimeDecomp_three _ _ d.oddPrimes d.prime_mem d.exp]
          exact hs₃
        · by_cases hqP : q ∈ d.oddPrimes
          · rw [factorization_evalPrimeDecomp_mem _ _ d.oddPrimes d.prime_mem t hqP,
              factorization_evalPrimeDecomp_mem _ _ d.oddPrimes d.prime_mem d.exp hqP]
            exact ht q hqP
          · rw [factorization_evalPrimeDecomp_notMem _ _ d.oddPrimes d.prime_mem t hqP hq2 hq3,
              factorization_evalPrimeDecomp_notMem _ _ d.oddPrimes d.prime_mem d.exp hqP hq2 hq3]
    exact ⟨hkpos, Nat.le_of_dvd h2n hdvd, hdvd⟩

/-- Uniqueness of the prime-power exponent representation $(s_2, s_3, t)$ for
`k = evalPrimeDecomp s₂ s₃ P t`. -/
theorem evalPrimeDecomp_inj {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3)
    {s₂ s₃ s₂' s₃' : ℕ} {t t' : ℕ → ℕ}
    (ht0 : ∀ p ∉ P, t p = 0) (ht0' : ∀ p ∉ P, t' p = 0)
    (h : evalPrimeDecomp s₂ s₃ P t = evalPrimeDecomp s₂' s₃' P t') :
    s₂ = s₂' ∧ s₃ = s₃' ∧ t = t' := by
  have hs₂ : s₂ = s₂' := by
    have h2 := congrArg (fun m ↦ Nat.factorization m 2) h
    simpa [factorization_evalPrimeDecomp_two _ _ P hP] using h2
  have hs₃ : s₃ = s₃' := by
    have h3 := congrArg (fun m ↦ Nat.factorization m 3) h
    simpa [factorization_evalPrimeDecomp_three _ _ P hP] using h3
  refine ⟨hs₂, hs₃, funext fun p ↦ ?_⟩
  by_cases hp : p ∈ P
  · have hp' := congrArg (fun m ↦ Nat.factorization m p) h
    simpa [factorization_evalPrimeDecomp_mem _ _ P hP _ hp] using hp'
  · exact (ht0 p hp).trans (ht0' p hp).symm

/-- Parity criterion for `evalPrimeDecomp`: $2^{s_2} 3^{s_3} \prod_{p \in P} p^{t_p}$ is even iff
$1 \le s_2$. -/
lemma even_evalPrimeDecomp_iff {s₂ s₃ : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3) (t : ℕ → ℕ) :
    Even (evalPrimeDecomp s₂ s₃ P t) ↔ 1 ≤ s₂ := by
  have hk0 : evalPrimeDecomp s₂ s₃ P t ≠ 0 := evalPrimeDecomp_ne_zero s₂ s₃ P hP t
  rw [even_iff_two_dvd]
  refine ⟨fun h2 ↦ ?_, fun h1 ↦ dvd_trans (pow_dvd_pow 2 h1) ?_⟩
  · have hpos := Nat.prime_two.factorization_pos_of_dvd hk0 h2
    rwa [factorization_evalPrimeDecomp_two s₂ s₃ P hP t] at hpos
  · have hproj := Nat.ordProj_dvd (evalPrimeDecomp s₂ s₃ P t) 2
    rwa [factorization_evalPrimeDecomp_two s₂ s₃ P hP t] at hproj

private lemma odd_evalPrimeDecomp_iff {s₂ s₃ : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3) (t : ℕ → ℕ) :
    Odd (evalPrimeDecomp s₂ s₃ P t) ↔ s₂ = 0 := by
  rw [← Nat.not_even_iff_odd, even_evalPrimeDecomp_iff hP t]
  omega

private lemma three_dvd_two_mul_div_evalPrimeDecomp_iff {n : ℕ} [NeZero n]
    (d : ExtendedPrimeDecomp n) {s₂ s₃ : ℕ} {t : ℕ → ℕ}
    (hkdvd : evalPrimeDecomp s₂ s₃ d.oddPrimes t ∣ 2 * n) :
    (2 * n / evalPrimeDecomp s₂ s₃ d.oddPrimes t) % 3 = 0 ↔ s₃ + 1 ≤ d.p₃ := by
  set k := evalPrimeDecomp s₂ s₃ d.oddPrimes t
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  have hk0 : k ≠ 0 := evalPrimeDecomp_ne_zero s₂ s₃ d.oddPrimes d.prime_mem t
  have hq0 : 2 * n / k ≠ 0 :=
    Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd h2n hkdvd) (Nat.pos_of_dvd_of_pos hkdvd h2n))
  have hmul : k * (2 * n / k) = 2 * n := Nat.mul_div_cancel' hkdvd
  have hfact : k.factorization 3 + (2 * n / k).factorization 3 = d.p₃ := by
    have h1 := congrArg (fun m ↦ Nat.factorization m 3) hmul
    rw [Nat.factorization_mul hk0 hq0, Finsupp.add_apply] at h1
    nth_rw 2 [two_mul_eq_evalPrimeDecomp d] at h1
    rw [factorization_evalPrimeDecomp_three _ _ d.oddPrimes d.prime_mem d.exp] at h1
    exact h1
  have hk3 : k.factorization 3 = s₃ :=
    factorization_evalPrimeDecomp_three s₂ s₃ d.oddPrimes d.prime_mem t
  have hq3 : (2 * n / k).factorization 3 = d.p₃ - s₃ := by omega
  rw [← Nat.dvd_iff_mod_eq_zero]
  refine ⟨fun h3 ↦ ?_, fun hs₃ ↦ ?_⟩
  · have hpos := Nat.prime_three.factorization_pos_of_dvd hq0 h3
    omega
  · have h1le : 1 ≤ (2 * n / k).factorization 3 := by omega
    exact dvd_trans (pow_dvd_pow 3 h1le) (by simpa using Nat.ordProj_dvd (2 * n / k) 3)

/-- Parameter space for all subgroups of $U_{6n}$ relative to `d`:
- constructors `cyclicA` (`0 ≤ s₂ ≤ p₂ + 1`, `0 ≤ s₃ ≤ p₃`),
- `semidirectAB` (`0 ≤ s₂ ≤ p₂ + 1`, `0 ≤ s₃ ≤ p₃`),
- `cyclicAB1` and `cyclicAB2` (`s₂ = 0` with `0 ≤ s₃ ≤ p₃`,
  or `1 ≤ s₂ ≤ p₂ + 1` with `s₃ + 1 ≤ p₃`). -/
inductive PrimePowerSubgroupParam {n : ℕ} (d : ExtendedPrimeDecomp n) : Type
  | cyclicA (s₂ s₃ : ℕ) (t : ℕ → ℕ)
      (hs₂ : s₂ ≤ d.p₂ + 1) (hs₃ : s₃ ≤ d.p₃)
      (ht : ∀ p ∈ d.oddPrimes, t p ≤ d.exp p) (ht0 : ∀ p ∉ d.oddPrimes, t p = 0)
  | semidirectAB (s₂ s₃ : ℕ) (t : ℕ → ℕ)
      (hs₂ : s₂ ≤ d.p₂ + 1) (hs₃ : s₃ ≤ d.p₃)
      (ht : ∀ p ∈ d.oddPrimes, t p ≤ d.exp p) (ht0 : ∀ p ∉ d.oddPrimes, t p = 0)
  | cyclicAB1 (s₂ s₃ : ℕ) (t : ℕ → ℕ)
      (hs₂ : s₂ ≤ d.p₂ + 1) (hs₃ : s₃ ≤ d.p₃)
      (ht : ∀ p ∈ d.oddPrimes, t p ≤ d.exp p) (ht0 : ∀ p ∉ d.oddPrimes, t p = 0)
      (hbranch : s₂ = 0 ∨ (1 ≤ s₂ ∧ s₃ + 1 ≤ d.p₃))
  | cyclicAB2 (s₂ s₃ : ℕ) (t : ℕ → ℕ)
      (hs₂ : s₂ ≤ d.p₂ + 1) (hs₃ : s₃ ≤ d.p₃)
      (ht : ∀ p ∈ d.oddPrimes, t p ≤ d.exp p) (ht0 : ∀ p ∉ d.oddPrimes, t p = 0)
      (hbranch : s₂ = 0 ∨ (1 ≤ s₂ ∧ s₃ + 1 ≤ d.p₃))

/-- Map from `PrimePowerSubgroupParam d` to `Subgroup (U6n n)`. -/
@[expose] def PrimePowerSubgroupParam.toSubgroup {n : ℕ} {d : ExtendedPrimeDecomp n} :
    PrimePowerSubgroupParam d → Subgroup (U6n n)
  | .cyclicA s₂ s₃ t _ _ _ _ => subgroupA n (evalPrimeDecomp s₂ s₃ d.oddPrimes t)
  | .semidirectAB s₂ s₃ t _ _ _ _ => subgroupAB n (evalPrimeDecomp s₂ s₃ d.oddPrimes t)
  | .cyclicAB1 s₂ s₃ t _ _ _ _ _ => subgroupAB1 n (evalPrimeDecomp s₂ s₃ d.oddPrimes t)
  | .cyclicAB2 s₂ s₃ t _ _ _ _ _ => subgroupAB2 n (evalPrimeDecomp s₂ s₃ d.oddPrimes t)

/-- Helper decomposing any positive divisor $k \mid 2n$ into its prime-power exponents. -/
@[expose] noncomputable def ofDivisorTwoMul {n : ℕ} [NeZero n]
    (d : ExtendedPrimeDecomp n) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 2 * n ∧ k ∣ 2 * n) :
    {p : ℕ × ℕ × (ℕ → ℕ) //
      p.1 ≤ d.p₂ + 1 ∧ p.2.1 ≤ d.p₃ ∧
      (∀ q ∈ d.oddPrimes, p.2.2 q ≤ d.exp q) ∧
      (∀ q ∉ d.oddPrimes, p.2.2 q = 0) ∧
      evalPrimeDecomp p.1 p.2.1 d.oddPrimes p.2.2 = k} :=
  let h := (mem_divisors_two_mul_iff_primePower d k).mp hk
  ⟨(Classical.choose h,
    Classical.choose (Classical.choose_spec h),
    Classical.choose (Classical.choose_spec (Classical.choose_spec h))),
   have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
   ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.symm⟩⟩

/-- Conversion from `PrimePowerSubgroupParam d` to `SubgroupTag n`. -/
@[expose] def PrimePowerSubgroupParam.toSubgroupTag {n : ℕ} [NeZero n]
    {d : ExtendedPrimeDecomp n} : PrimePowerSubgroupParam d → SubgroupTag n
  | .cyclicA s₂ s₃ t hs₂ hs₃ ht ht0 =>
      have hk := (mem_divisors_two_mul_iff_primePower d _).mpr
        ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0, rfl⟩
      .cyclicA _ hk.1 hk.2.1 hk.2.2
  | .semidirectAB s₂ s₃ t hs₂ hs₃ ht ht0 =>
      have hk := (mem_divisors_two_mul_iff_primePower d _).mpr
        ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0, rfl⟩
      .semidirectAB _ hk.1 hk.2.1 hk.2.2
  | .cyclicAB1 s₂ s₃ t hs₂ hs₃ ht ht0 hbranch =>
      have hk := (mem_divisors_two_mul_iff_primePower d _).mpr
        ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0, rfl⟩
      have hvalid : Odd (evalPrimeDecomp s₂ s₃ d.oddPrimes t) ∨
          (Even (evalPrimeDecomp s₂ s₃ d.oddPrimes t) ∧
            (2 * n / evalPrimeDecomp s₂ s₃ d.oddPrimes t) % 3 = 0) := by
        rcases hbranch with rfl | ⟨hs₂1, hs₃lt⟩
        · exact Or.inl ((odd_evalPrimeDecomp_iff d.prime_mem t).mpr rfl)
        · exact Or.inr ⟨(even_evalPrimeDecomp_iff d.prime_mem t).mpr hs₂1,
            (three_dvd_two_mul_div_evalPrimeDecomp_iff d hk.2.2).mpr hs₃lt⟩
      .cyclicAB1 _ hk.1 hk.2.1 hk.2.2 hvalid
  | .cyclicAB2 s₂ s₃ t hs₂ hs₃ ht ht0 hbranch =>
      have hk := (mem_divisors_two_mul_iff_primePower d _).mpr
        ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0, rfl⟩
      have hvalid : Odd (evalPrimeDecomp s₂ s₃ d.oddPrimes t) ∨
          (Even (evalPrimeDecomp s₂ s₃ d.oddPrimes t) ∧
            (2 * n / evalPrimeDecomp s₂ s₃ d.oddPrimes t) % 3 = 0) := by
        rcases hbranch with rfl | ⟨hs₂1, hs₃lt⟩
        · exact Or.inl ((odd_evalPrimeDecomp_iff d.prime_mem t).mpr rfl)
        · exact Or.inr ⟨(even_evalPrimeDecomp_iff d.prime_mem t).mpr hs₂1,
            (three_dvd_two_mul_div_evalPrimeDecomp_iff d hk.2.2).mpr hs₃lt⟩
      .cyclicAB2 _ hk.1 hk.2.1 hk.2.2 hvalid

private lemma PrimePowerSubgroupParam.toSubgroupTag_injective {n : ℕ} [NeZero n]
    {d : ExtendedPrimeDecomp n} :
    Function.Injective (PrimePowerSubgroupParam.toSubgroupTag (d := d)) := by
  rintro (⟨s₂, s₃, t, hs₂, hs₃, ht, ht0⟩ | ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0⟩ |
      ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0, hb⟩ | ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0, hb⟩)
    (⟨s₂', s₃', t', hs₂', hs₃', ht', ht0'⟩ | ⟨s₂', s₃', t', hs₂', hs₃', ht', ht0'⟩ |
      ⟨s₂', s₃', t', hs₂', hs₃', ht', ht0', hb'⟩ |
      ⟨s₂', s₃', t', hs₂', hs₃', ht', ht0', hb'⟩) h
  · simp only [PrimePowerSubgroupParam.toSubgroupTag, SubgroupTag.cyclicA.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := evalPrimeDecomp_inj d.prime_mem ht0 ht0' h
    rfl
  · simp [PrimePowerSubgroupParam.toSubgroupTag] at h
  · simp [PrimePowerSubgroupParam.toSubgroupTag] at h
  · simp [PrimePowerSubgroupParam.toSubgroupTag] at h
  · simp [PrimePowerSubgroupParam.toSubgroupTag] at h
  · simp only [PrimePowerSubgroupParam.toSubgroupTag, SubgroupTag.semidirectAB.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := evalPrimeDecomp_inj d.prime_mem ht0 ht0' h
    rfl
  · simp [PrimePowerSubgroupParam.toSubgroupTag] at h
  · simp [PrimePowerSubgroupParam.toSubgroupTag] at h
  · simp [PrimePowerSubgroupParam.toSubgroupTag] at h
  · simp [PrimePowerSubgroupParam.toSubgroupTag] at h
  · simp only [PrimePowerSubgroupParam.toSubgroupTag, SubgroupTag.cyclicAB1.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := evalPrimeDecomp_inj d.prime_mem ht0 ht0' h
    rfl
  · simp [PrimePowerSubgroupParam.toSubgroupTag] at h
  · simp [PrimePowerSubgroupParam.toSubgroupTag] at h
  · simp [PrimePowerSubgroupParam.toSubgroupTag] at h
  · simp [PrimePowerSubgroupParam.toSubgroupTag] at h
  · simp only [PrimePowerSubgroupParam.toSubgroupTag, SubgroupTag.cyclicAB2.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := evalPrimeDecomp_inj d.prime_mem ht0 ht0' h
    rfl

/-- Explicit equivalence between `PrimePowerSubgroupParam d` and `SubgroupTag n`. -/
@[expose] noncomputable def primePowerSubgroupTagEquiv {n : ℕ} [NeZero n]
    (d : ExtendedPrimeDecomp n) :
    PrimePowerSubgroupParam d ≃ SubgroupTag n where
  toFun := PrimePowerSubgroupParam.toSubgroupTag
  invFun
    | .cyclicA k hk1 hk2 hdvd =>
      let u := ofDivisorTwoMul d k ⟨hk1, hk2, hdvd⟩
      .cyclicA u.1.1 u.1.2.1 u.1.2.2 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1
    | .semidirectAB k hk1 hk2 hdvd =>
      let u := ofDivisorTwoMul d k ⟨hk1, hk2, hdvd⟩
      .semidirectAB u.1.1 u.1.2.1 u.1.2.2 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1
    | .cyclicAB1 k hk1 hk2 hdvd hvalid =>
      let u := ofDivisorTwoMul d k ⟨hk1, hk2, hdvd⟩
      have hbranch : u.1.1 = 0 ∨ (1 ≤ u.1.1 ∧ u.1.2.1 + 1 ≤ d.p₃) := by
        rw [← u.2.2.2.2.2] at hvalid hdvd
        rcases hvalid with hkodd | ⟨hkeven, hk3⟩
        · exact Or.inl ((odd_evalPrimeDecomp_iff d.prime_mem u.1.2.2).mp hkodd)
        · exact Or.inr ⟨(even_evalPrimeDecomp_iff d.prime_mem u.1.2.2).mp hkeven,
            (three_dvd_two_mul_div_evalPrimeDecomp_iff d hdvd).mp hk3⟩
      .cyclicAB1 u.1.1 u.1.2.1 u.1.2.2 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 hbranch
    | .cyclicAB2 k hk1 hk2 hdvd hvalid =>
      let u := ofDivisorTwoMul d k ⟨hk1, hk2, hdvd⟩
      have hbranch : u.1.1 = 0 ∨ (1 ≤ u.1.1 ∧ u.1.2.1 + 1 ≤ d.p₃) := by
        rw [← u.2.2.2.2.2] at hvalid hdvd
        rcases hvalid with hkodd | ⟨hkeven, hk3⟩
        · exact Or.inl ((odd_evalPrimeDecomp_iff d.prime_mem u.1.2.2).mp hkodd)
        · exact Or.inr ⟨(even_evalPrimeDecomp_iff d.prime_mem u.1.2.2).mp hkeven,
            (three_dvd_two_mul_div_evalPrimeDecomp_iff d hdvd).mp hk3⟩
      .cyclicAB2 u.1.1 u.1.2.1 u.1.2.2 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 hbranch
  left_inv p := by
    apply PrimePowerSubgroupParam.toSubgroupTag_injective
    rcases p with ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0⟩ | ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0⟩ |
      ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0, hb⟩ | ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0, hb⟩
    · simp only [PrimePowerSubgroupParam.toSubgroupTag, SubgroupTag.cyclicA.injEq]
      exact (ofDivisorTwoMul d _ _).2.2.2.2.2
    · simp only [PrimePowerSubgroupParam.toSubgroupTag, SubgroupTag.semidirectAB.injEq]
      exact (ofDivisorTwoMul d _ _).2.2.2.2.2
    · simp only [PrimePowerSubgroupParam.toSubgroupTag, SubgroupTag.cyclicAB1.injEq]
      exact (ofDivisorTwoMul d _ _).2.2.2.2.2
    · simp only [PrimePowerSubgroupParam.toSubgroupTag, SubgroupTag.cyclicAB2.injEq]
      exact (ofDivisorTwoMul d _ _).2.2.2.2.2
  right_inv s := by
    rcases s with ⟨k, hk1, hk2, hdvd⟩ | ⟨k, hk1, hk2, hdvd⟩ |
      ⟨k, hk1, hk2, hdvd, hvalid⟩ | ⟨k, hk1, hk2, hdvd, hvalid⟩
    · simp only [PrimePowerSubgroupParam.toSubgroupTag, SubgroupTag.cyclicA.injEq]
      exact (ofDivisorTwoMul d k ⟨hk1, hk2, hdvd⟩).2.2.2.2.2
    · simp only [PrimePowerSubgroupParam.toSubgroupTag, SubgroupTag.semidirectAB.injEq]
      exact (ofDivisorTwoMul d k ⟨hk1, hk2, hdvd⟩).2.2.2.2.2
    · simp only [PrimePowerSubgroupParam.toSubgroupTag, SubgroupTag.cyclicAB1.injEq]
      exact (ofDivisorTwoMul d k ⟨hk1, hk2, hdvd⟩).2.2.2.2.2
    · simp only [PrimePowerSubgroupParam.toSubgroupTag, SubgroupTag.cyclicAB2.injEq]
      exact (ofDivisorTwoMul d k ⟨hk1, hk2, hdvd⟩).2.2.2.2.2

/-- Explicit bijection between `PrimePowerSubgroupParam d` and all subgroups of `U6n n`
($n \ge 1$). -/
@[expose] noncomputable def subgroupEquiv_primePower {n : ℕ} [NeZero n]
    (d : ExtendedPrimeDecomp n) :
    PrimePowerSubgroupParam d ≃ Subgroup (U6n n) :=
  (primePowerSubgroupTagEquiv d).trans (subgroupEquiv n)

@[simp] lemma subgroupEquiv_primePower_apply {n : ℕ} [NeZero n]
    (d : ExtendedPrimeDecomp n) (p : PrimePowerSubgroupParam d) :
    subgroupEquiv_primePower d p = p.toSubgroup := by
  rw [subgroupEquiv_primePower, Equiv.trans_apply, subgroupEquiv_apply]
  rcases p with ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0⟩ | ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0⟩ |
    ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0, hb⟩ | ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0, hb⟩ <;> rfl

/-- Explicit prime-power classification of all subgroups of $U_{6n}$ (`main.tex:222–231`):
for any extended prime decomposition $n = 2^{p_2} 3^{p_3} \prod_{p \in P} p^{k_p}$, every subgroup
of $U_{6n}$ is uniquely represented by a parameter `p : PrimePowerSubgroupParam d`. -/
theorem subgroup_primePower_classification {n : ℕ} [NeZero n]
    (d : ExtendedPrimeDecomp n) (H : Subgroup (U6n n)) :
    ∃! p : PrimePowerSubgroupParam d, p.toSubgroup = H := by
  refine ⟨(subgroupEquiv_primePower d).symm H, ?_, fun p hp ↦ ?_⟩
  · exact (subgroupEquiv_primePower_apply d _).symm.trans
      ((subgroupEquiv_primePower d).apply_symm_apply H)
  · rw [← hp, ← subgroupEquiv_primePower_apply d p]
    exact ((subgroupEquiv_primePower d).symm_apply_apply p).symm

/-- Parameter space for all normal subgroups of $U_{6n}$ relative to an extended prime
decomposition `d` (`main.tex:233–238`):
- `cyclicA`: $1 \le s_2 \le p_2 + 1$, $0 \le s_3 \le p_3$, $0 \le t_p \le k_p$,
- `semidirectAB`: $0 \le s_2 \le p_2 + 1$, $0 \le s_3 \le p_3$, $0 \le t_p \le k_p$. -/
inductive PrimePowerNormalParam {n : ℕ} (d : ExtendedPrimeDecomp n) : Type
  | cyclicA (s₂ s₃ : ℕ) (t : ℕ → ℕ)
      (hs₂1 : 1 ≤ s₂) (hs₂ : s₂ ≤ d.p₂ + 1) (hs₃ : s₃ ≤ d.p₃)
      (ht : ∀ p ∈ d.oddPrimes, t p ≤ d.exp p) (ht0 : ∀ p ∉ d.oddPrimes, t p = 0)
  | semidirectAB (s₂ s₃ : ℕ) (t : ℕ → ℕ)
      (hs₂ : s₂ ≤ d.p₂ + 1) (hs₃ : s₃ ≤ d.p₃)
      (ht : ∀ p ∈ d.oddPrimes, t p ≤ d.exp p) (ht0 : ∀ p ∉ d.oddPrimes, t p = 0)

/-- Map from `PrimePowerNormalParam d` to subgroups of `U6n n`. -/
@[expose] def PrimePowerNormalParam.toSubgroup {n : ℕ} {d : ExtendedPrimeDecomp n} :
    PrimePowerNormalParam d → Subgroup (U6n n)
  | .cyclicA s₂ s₃ t _ _ _ _ _ => subgroupA n (evalPrimeDecomp s₂ s₃ d.oddPrimes t)
  | .semidirectAB s₂ s₃ t _ _ _ _ => subgroupAB n (evalPrimeDecomp s₂ s₃ d.oddPrimes t)

/-- Conversion from `PrimePowerNormalParam d` to `NormalSubgroupTag n`. -/
@[expose] def PrimePowerNormalParam.toNormalTag {n : ℕ} [NeZero n]
    {d : ExtendedPrimeDecomp n} : PrimePowerNormalParam d → NormalSubgroupTag n
  | .cyclicA s₂ s₃ t hs₂1 hs₂ hs₃ ht ht0 =>
      have hk := (mem_divisors_two_mul_iff_primePower d _).mpr
        ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0, rfl⟩
      have heven : Even (evalPrimeDecomp s₂ s₃ d.oddPrimes t) :=
        (even_evalPrimeDecomp_iff d.prime_mem t).mpr hs₂1
      .cyclicA _ hk.1 hk.2.1 hk.2.2 heven
  | .semidirectAB s₂ s₃ t hs₂ hs₃ ht ht0 =>
      have hk := (mem_divisors_two_mul_iff_primePower d _).mpr
        ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0, rfl⟩
      .semidirectAB _ hk.1 hk.2.1 hk.2.2

private lemma PrimePowerNormalParam.toNormalTag_injective {n : ℕ} [NeZero n]
    {d : ExtendedPrimeDecomp n} :
    Function.Injective (PrimePowerNormalParam.toNormalTag (d := d)) := by
  rintro (⟨s₂, s₃, t, hs₂1, hs₂, hs₃, ht, ht0⟩ | ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0⟩)
    (⟨s₂', s₃', t', hs₂1', hs₂', hs₃', ht', ht0'⟩ | ⟨s₂', s₃', t', hs₂', hs₃', ht', ht0'⟩) h
  · simp only [PrimePowerNormalParam.toNormalTag, NormalSubgroupTag.cyclicA.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := evalPrimeDecomp_inj d.prime_mem ht0 ht0' h
    rfl
  · simp [PrimePowerNormalParam.toNormalTag] at h
  · simp [PrimePowerNormalParam.toNormalTag] at h
  · simp only [PrimePowerNormalParam.toNormalTag, NormalSubgroupTag.semidirectAB.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := evalPrimeDecomp_inj d.prime_mem ht0 ht0' h
    rfl

/-- Explicit equivalence between `PrimePowerNormalParam d` and `NormalSubgroupTag n`. -/
@[expose] noncomputable def primePowerNormalTagEquiv {n : ℕ} [NeZero n]
    (d : ExtendedPrimeDecomp n) :
    PrimePowerNormalParam d ≃ NormalSubgroupTag n where
  toFun := PrimePowerNormalParam.toNormalTag
  invFun
    | .cyclicA k hk1 hk2 hdvd heven =>
      let u := ofDivisorTwoMul d k ⟨hk1, hk2, hdvd⟩
      have hs₂1 : 1 ≤ u.1.1 := by
        rw [← u.2.2.2.2.2] at heven
        exact (even_evalPrimeDecomp_iff d.prime_mem u.1.2.2).mp heven
      .cyclicA u.1.1 u.1.2.1 u.1.2.2 hs₂1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1
    | .semidirectAB k hk1 hk2 hdvd =>
      let u := ofDivisorTwoMul d k ⟨hk1, hk2, hdvd⟩
      .semidirectAB u.1.1 u.1.2.1 u.1.2.2 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1
  left_inv p := by
    apply PrimePowerNormalParam.toNormalTag_injective
    rcases p with ⟨s₂, s₃, t, hs₂1, hs₂, hs₃, ht, ht0⟩ | ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0⟩
    · simp only [PrimePowerNormalParam.toNormalTag, NormalSubgroupTag.cyclicA.injEq]
      exact (ofDivisorTwoMul d _ _).2.2.2.2.2
    · simp only [PrimePowerNormalParam.toNormalTag, NormalSubgroupTag.semidirectAB.injEq]
      exact (ofDivisorTwoMul d _ _).2.2.2.2.2
  right_inv s := by
    rcases s with ⟨k, hk1, hk2, hdvd, heven⟩ | ⟨k, hk1, hk2, hdvd⟩
    · simp only [PrimePowerNormalParam.toNormalTag, NormalSubgroupTag.cyclicA.injEq]
      exact (ofDivisorTwoMul d k ⟨hk1, hk2, hdvd⟩).2.2.2.2.2
    · simp only [PrimePowerNormalParam.toNormalTag, NormalSubgroupTag.semidirectAB.injEq]
      exact (ofDivisorTwoMul d k ⟨hk1, hk2, hdvd⟩).2.2.2.2.2

/-- Every subgroup indexed by `PrimePowerNormalParam d` ($n \ge 1$) is normal in `U6n n`. -/
instance PrimePowerNormalParam.instNormal {n : ℕ} [NeZero n] {d : ExtendedPrimeDecomp n}
    (p : PrimePowerNormalParam d) : p.toSubgroup.Normal := by
  rcases p with ⟨s₂, s₃, t, hs₂1, hs₂, hs₃, ht, ht0⟩ | ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0⟩
  · have hk := (mem_divisors_two_mul_iff_primePower d _).mpr ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0, rfl⟩
    exact (subgroupA_normal_iff n _ hk.2.2).mpr ((even_evalPrimeDecomp_iff d.prime_mem t).mpr hs₂1)
  · have hk := (mem_divisors_two_mul_iff_primePower d _).mpr ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0, rfl⟩
    exact subgroupAB_normal n _ hk.2.2

/-- Explicit bijection between `PrimePowerNormalParam d` and all normal subgroups of `U6n n`
($n \ge 1$). -/
@[expose] noncomputable def normalSubgroupEquiv_primePower {n : ℕ} [NeZero n]
    (d : ExtendedPrimeDecomp n) :
    PrimePowerNormalParam d ≃ {H : Subgroup (U6n n) // H.Normal} :=
  (primePowerNormalTagEquiv d).trans (normalSubgroupEquiv n)

@[simp] lemma normalSubgroupEquiv_primePower_apply_coe {n : ℕ} [NeZero n]
    (d : ExtendedPrimeDecomp n) (p : PrimePowerNormalParam d) :
    (normalSubgroupEquiv_primePower d p : Subgroup (U6n n)) = p.toSubgroup := by
  rw [normalSubgroupEquiv_primePower, Equiv.trans_apply, normalSubgroupEquiv_apply_coe]
  rcases p with ⟨s₂, s₃, t, hs₂1, hs₂, hs₃, ht, ht0⟩ | ⟨s₂, s₃, t, hs₂, hs₃, ht, ht0⟩ <;> rfl

/-- Explicit prime-power classification of all normal subgroups of $U_{6n}$ (`main.tex:233–238`):
for any extended prime decomposition $n = 2^{p_2} 3^{p_3} \prod_{p \in P} p^{k_p}$, every normal
subgroup of $U_{6n}$ is uniquely represented by a parameter `p : PrimePowerNormalParam d`. -/
theorem normalSubgroup_primePower_classification {n : ℕ} [NeZero n]
    (d : ExtendedPrimeDecomp n) (H : Subgroup (U6n n)) [hN : H.Normal] :
    ∃! p : PrimePowerNormalParam d, p.toSubgroup = H := by
  refine ⟨(normalSubgroupEquiv_primePower d).symm ⟨H, hN⟩, ?_, fun p hp ↦ ?_⟩
  · exact (normalSubgroupEquiv_primePower_apply_coe d _).symm.trans
      (congrArg Subtype.val ((normalSubgroupEquiv_primePower d).apply_symm_apply ⟨H, hN⟩))
  · have hsub : (normalSubgroupEquiv_primePower d p) = ⟨H, hN⟩ :=
      Subtype.ext ((normalSubgroupEquiv_primePower_apply_coe d p).trans hp)
    rw [← hsub]
    exact ((normalSubgroupEquiv_primePower d).symm_apply_apply p).symm

private def oddPrimeExpEquiv {n : ℕ} (d : ExtendedPrimeDecomp n) :
    {t : ℕ → ℕ // (∀ p ∈ d.oddPrimes, t p ≤ d.exp p) ∧ (∀ p ∉ d.oddPrimes, t p = 0)} ≃
      (Π p : d.oddPrimes, Fin (d.exp p + 1)) where
  toFun t p := ⟨t.1 p.1, Nat.lt_succ_of_le (t.2.1 p.1 p.2)⟩
  invFun f :=
    ⟨fun p ↦ if hp : p ∈ d.oddPrimes then (f ⟨p, hp⟩).1 else 0,
     fun p hp ↦ by simp only [hp, ↓reduceDIte]; exact Nat.lt_succ_iff.mp (f ⟨p, hp⟩).2,
     fun p hp ↦ by simp only [hp, ↓reduceDIte]⟩
  left_inv t := by
    ext p
    by_cases hp : p ∈ d.oddPrimes
    · simp [hp]
    · simp [hp, t.2.2 p hp]
  right_inv f := by
    ext ⟨p, hp⟩
    simp [hp]

private def cyclicABBranchEquiv {n : ℕ} (d : ExtendedPrimeDecomp n) :
    {p : ℕ × ℕ × (ℕ → ℕ) //
      p.1 ≤ d.p₂ + 1 ∧ p.2.1 ≤ d.p₃ ∧
      (∀ q ∈ d.oddPrimes, p.2.2 q ≤ d.exp q) ∧
      (∀ q ∉ d.oddPrimes, p.2.2 q = 0) ∧
      (p.1 = 0 ∨ (1 ≤ p.1 ∧ p.2.1 + 1 ≤ d.p₃))} ≃
      (Fin (d.p₃ + 1) × (Π p : d.oddPrimes, Fin (d.exp p + 1))) ⊕
        (Fin (d.p₂ + 1) × Fin d.p₃ × (Π p : d.oddPrimes, Fin (d.exp p + 1))) where
  toFun x :=
    if hs0 : x.1.1 = 0 then
      Sum.inl (⟨x.1.2.1, Nat.lt_succ_of_le x.2.2.1⟩,
        oddPrimeExpEquiv d ⟨x.1.2.2, x.2.2.2.1, x.2.2.2.2.1⟩)
    else
      have hbr : 1 ≤ x.1.1 ∧ x.1.2.1 + 1 ≤ d.p₃ := x.2.2.2.2.2.resolve_left hs0
      Sum.inr (⟨x.1.1 - 1, by omega⟩, ⟨x.1.2.1, by omega⟩,
        oddPrimeExpEquiv d ⟨x.1.2.2, x.2.2.2.1, x.2.2.2.2.1⟩)
  invFun
    | Sum.inl (s₃, f) =>
      let t := (oddPrimeExpEquiv d).symm f
      ⟨(0, s₃.1, t.1), Nat.zero_le _, Nat.lt_succ_iff.mp s₃.2, t.2.1, t.2.2, Or.inl rfl⟩
    | Sum.inr (s₂', s₃, f) =>
      let t := (oddPrimeExpEquiv d).symm f
      have hs₂' : s₂'.1 + 1 ≤ d.p₂ + 1 := s₂'.2
      have hs₃lt : s₃.1 + 1 ≤ d.p₃ := s₃.2
      ⟨(s₂'.1 + 1, s₃.1, t.1), hs₂', le_of_lt hs₃lt, t.2.1, t.2.2,
        Or.inr ⟨Nat.succ_pos s₂'.1, hs₃lt⟩⟩
  left_inv x := by
    by_cases hs0 : x.1.1 = 0
    · simp only [hs0, ↓reduceDIte, Equiv.symm_apply_apply]
      ext <;> simp [hs0]
    · simp only [hs0, ↓reduceDIte, Equiv.symm_apply_apply]
      ext
      · dsimp; omega
      · rfl
      · rfl
  right_inv
    | Sum.inl (s₃, f) => by
      simp [Equiv.apply_symm_apply]
    | Sum.inr (s₂', s₃, f) => by
      have hne : s₂'.1 + 1 ≠ 0 := Nat.succ_ne_zero s₂'.1
      simp only [hne, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, Subtype.coe_eta,
        Equiv.apply_symm_apply]

/-- Closed-form count of all subgroups of $U_{6n}$ in terms of an extended prime decomposition
$n = 2^{p_2} 3^{p_3} \prod_{p \in P} p^{k_p}$:
$|SG(U_{6n})| = 2\big((p_2 + 3)(p_3 + 1) + (p_2 + 1) p_3\big) \prod_{p \in P} (k_p + 1)$. -/
theorem card_subgroups_eq {n : ℕ} [NeZero n] (d : ExtendedPrimeDecomp n) :
    Nat.card (Subgroup (U6n n)) =
      2 * ((d.p₂ + 3) * (d.p₃ + 1) + (d.p₂ + 1) * d.p₃) *
        ∏ p ∈ d.oddPrimes, (d.exp p + 1) := by
  let T := Π p : d.oddPrimes, Fin (d.exp p + 1)
  let B := (Fin (d.p₂ + 2) × Fin (d.p₃ + 1) × T)
  let C := (Fin (d.p₃ + 1) × T) ⊕ (Fin (d.p₂ + 1) × Fin d.p₃ × T)
  let e : PrimePowerSubgroupParam d ≃ (B ⊕ B) ⊕ (C ⊕ C) :=
    { toFun := fun
        | .cyclicA s₂ s₃ t hs₂ hs₃ ht ht0 =>
          Sum.inl (Sum.inl (⟨s₂, Nat.lt_succ_of_le hs₂⟩, ⟨s₃, Nat.lt_succ_of_le hs₃⟩,
            oddPrimeExpEquiv d ⟨t, ht, ht0⟩))
        | .semidirectAB s₂ s₃ t hs₂ hs₃ ht ht0 =>
          Sum.inl (Sum.inr (⟨s₂, Nat.lt_succ_of_le hs₂⟩, ⟨s₃, Nat.lt_succ_of_le hs₃⟩,
            oddPrimeExpEquiv d ⟨t, ht, ht0⟩))
        | .cyclicAB1 s₂ s₃ t hs₂ hs₃ ht ht0 hb =>
          Sum.inr (Sum.inl (cyclicABBranchEquiv d ⟨(s₂, s₃, t), hs₂, hs₃, ht, ht0, hb⟩))
        | .cyclicAB2 s₂ s₃ t hs₂ hs₃ ht ht0 hb =>
          Sum.inr (Sum.inr (cyclicABBranchEquiv d ⟨(s₂, s₃, t), hs₂, hs₃, ht, ht0, hb⟩))
      invFun := fun
        | Sum.inl (Sum.inl (s₂, s₃, f)) =>
          let t := (oddPrimeExpEquiv d).symm f
          .cyclicA s₂.1 s₃.1 t.1 (Nat.lt_succ_iff.mp s₂.2) (Nat.lt_succ_iff.mp s₃.2) t.2.1 t.2.2
        | Sum.inl (Sum.inr (s₂, s₃, f)) =>
          let t := (oddPrimeExpEquiv d).symm f
          .semidirectAB s₂.1 s₃.1 t.1
            (Nat.lt_succ_iff.mp s₂.2) (Nat.lt_succ_iff.mp s₃.2) t.2.1 t.2.2
        | Sum.inr (Sum.inl y) =>
          let x := (cyclicABBranchEquiv d).symm y
          .cyclicAB1 x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
        | Sum.inr (Sum.inr y) =>
          let x := (cyclicABBranchEquiv d).symm y
          .cyclicAB2 x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
      left_inv := fun
        | .cyclicA s₂ s₃ t hs₂ hs₃ ht ht0 => by simp [Equiv.symm_apply_apply]
        | .semidirectAB s₂ s₃ t hs₂ hs₃ ht ht0 => by simp [Equiv.symm_apply_apply]
        | .cyclicAB1 s₂ s₃ t hs₂ hs₃ ht ht0 hb => by simp [Equiv.symm_apply_apply]
        | .cyclicAB2 s₂ s₃ t hs₂ hs₃ ht ht0 hb => by simp [Equiv.symm_apply_apply]
      right_inv := fun
        | Sum.inl (Sum.inl (s₂, s₃, f)) => by simp [Equiv.apply_symm_apply]
        | Sum.inl (Sum.inr (s₂, s₃, f)) => by simp [Equiv.apply_symm_apply]
        | Sum.inr (Sum.inl y) => by simp [Equiv.apply_symm_apply]
        | Sum.inr (Sum.inr y) => by simp [Equiv.apply_symm_apply] }
  have hT : Fintype.card T = ∏ p ∈ d.oddPrimes, (d.exp p + 1) := by
    dsimp only [T]
    rw [Fintype.card_pi]
    simp_rw [Fintype.card_fin]
    exact Finset.prod_coe_sort d.oddPrimes (fun p ↦ d.exp p + 1)
  have hB : Nat.card B = (d.p₂ + 2) * (d.p₃ + 1) * Fintype.card T := by
    dsimp only [B]
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
    ring
  have hC : Nat.card C = (d.p₃ + 1) * Fintype.card T + (d.p₂ + 1) * d.p₃ * Fintype.card T := by
    dsimp only [C]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [← Nat.card_congr (subgroupEquiv_primePower d), Nat.card_congr e,
    Nat.card_sum, Nat.card_sum, Nat.card_sum, hB, hC, hT]
  ring

/-- Closed-form count of all normal subgroups of $U_{6n}$ in terms of an extended prime
decomposition $n = 2^{p_2} 3^{p_3} \prod_{p \in P} p^{k_p}$:
$|SG_n(U_{6n})| = (2 p_2 + 3)(p_3 + 1) \prod_{p \in P} (k_p + 1)$. -/
theorem card_normalSubgroups_eq {n : ℕ} [NeZero n] (d : ExtendedPrimeDecomp n) :
    Nat.card {H : Subgroup (U6n n) // H.Normal} =
      (2 * d.p₂ + 3) * (d.p₃ + 1) * ∏ p ∈ d.oddPrimes, (d.exp p + 1) := by
  let T := Π p : d.oddPrimes, Fin (d.exp p + 1)
  let A := Fin (d.p₂ + 1) × Fin (d.p₃ + 1) × T
  let B := Fin (d.p₂ + 2) × Fin (d.p₃ + 1) × T
  let e : PrimePowerNormalParam d ≃ A ⊕ B :=
    { toFun := fun
        | .cyclicA s₂ s₃ t hs₂1 hs₂ hs₃ ht ht0 =>
          Sum.inl (⟨s₂ - 1, by omega⟩, ⟨s₃, Nat.lt_succ_of_le hs₃⟩,
            oddPrimeExpEquiv d ⟨t, ht, ht0⟩)
        | .semidirectAB s₂ s₃ t hs₂ hs₃ ht ht0 =>
          Sum.inr (⟨s₂, Nat.lt_succ_of_le hs₂⟩, ⟨s₃, Nat.lt_succ_of_le hs₃⟩,
            oddPrimeExpEquiv d ⟨t, ht, ht0⟩)
      invFun := fun
        | Sum.inl (s₂', s₃, f) =>
          let t := (oddPrimeExpEquiv d).symm f
          .cyclicA (s₂'.1 + 1) s₃.1 t.1 (by omega) (by omega) (Nat.lt_succ_iff.mp s₃.2) t.2.1 t.2.2
        | Sum.inr (s₂, s₃, f) =>
          let t := (oddPrimeExpEquiv d).symm f
          .semidirectAB s₂.1 s₃.1 t.1
            (Nat.lt_succ_iff.mp s₂.2) (Nat.lt_succ_iff.mp s₃.2) t.2.1 t.2.2
      left_inv := fun
        | .cyclicA s₂ s₃ t hs₂1 hs₂ hs₃ ht ht0 => by
          simp only [Equiv.symm_apply_apply]
          congr 1
          omega
        | .semidirectAB s₂ s₃ t hs₂ hs₃ ht ht0 => by simp [Equiv.symm_apply_apply]
      right_inv := fun
        | Sum.inl (s₂', s₃, f) => by
          simp only [Nat.add_sub_cancel, Fin.eta, Subtype.coe_eta, Equiv.apply_symm_apply]
        | Sum.inr (s₂, s₃, f) => by simp [Equiv.apply_symm_apply] }
  have hT : Fintype.card T = ∏ p ∈ d.oddPrimes, (d.exp p + 1) := by
    dsimp only [T]
    rw [Fintype.card_pi]
    simp_rw [Fintype.card_fin]
    exact Finset.prod_coe_sort d.oddPrimes (fun p ↦ d.exp p + 1)
  have hA : Nat.card A = (d.p₂ + 1) * (d.p₃ + 1) * Fintype.card T := by
    dsimp only [A]
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
    ring
  have hB : Nat.card B = (d.p₂ + 2) * (d.p₃ + 1) * Fintype.card T := by
    dsimp only [B]
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [← Nat.card_congr (normalSubgroupEquiv_primePower d), Nat.card_congr e,
    Nat.card_sum, hA, hB, hT]
  ring

/-- Concrete non-degenerate instantiation of `ExtendedPrimeDecomp`, `card_subgroups_eq`, and
`card_normalSubgroups_eq` on $n = 30 = 2^1 \cdot 3^1 \cdot 5^1$ ($U_{180}$), confirming
$|SG(U_{180})| = 40$ and $|SG_n(U_{180})| = 20$. -/
theorem u180_primePower_witness :
    ∃ d : ExtendedPrimeDecomp 30,
      d.p₂ = 1 ∧ d.p₃ = 1 ∧ d.oddPrimes = {5} ∧ d.exp 5 = 1 ∧
      Nat.card (Subgroup (U6n 30)) = 40 ∧
      Nat.card {H : Subgroup (U6n 30) // H.Normal} = 20 := by
  let d : ExtendedPrimeDecomp 30 :=
    { p₂ := 1
      p₃ := 1
      oddPrimes := {5}
      exp := fun p ↦ if p = 5 then 1 else 0
      prime_mem := fun p hp ↦ by
        simp only [Finset.mem_singleton] at hp
        subst hp
        exact ⟨by decide, by decide, by decide⟩
      exp_zero_of_notMem := fun p hp ↦ by
        simp only [Finset.mem_singleton] at hp
        simp [hp]
      eq_prod := by decide }
  refine ⟨d, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [card_subgroups_eq d]
    simp [d]
  · rw [card_normalSubgroups_eq d]
    simp [d]

end U6n

end Papers.arxiv_2402_12543

end
