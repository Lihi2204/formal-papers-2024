module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "Finite groups with
   dense solitary subgroups", arXiv:2412.08782, https://arxiv.org/abs/2412.08782v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2412_08782.DenseSolitary
public import Papers.arxiv_2412_08782.ZMConjugacy
public import Papers.arxiv_2412_08782.Zassenhaus

/-!
# Classification of Finite Groups with Dense Solitary Subgroups

This module formalizes Lemma 2.2, Theorem 1.1, explicit group isomorphisms for the symmetric group
$S_3 \cong \mathrm{ZM}(3, 2, 2)$ and dicyclic group $\mathrm{Dic}_3 \cong \mathrm{ZM}(3, 4, 2)$,
and all concrete group examples from Marius Tărnăuceanu, *Finite groups with dense solitary
subgroups* (`arXiv:2412.08782v1`).

## Main declarations

* `Papers.arxiv_2412_08782.ZMGroup.isSolitary_iff`,
  `Papers.arxiv_2412_08782.ZMGroup.solitarySet_eq`,
  `Papers.arxiv_2412_08782.ZMGroup.isSolitary_iff_dvd`,
  `Papers.arxiv_2412_08782.ZMGroup.isSolitary_iff_of_prime_m`:
  Lemma 2.2 ($\mathrm{Sol}(\mathrm{ZM}(m, n, r)) = \{H_{(m_1, n_1, 0)} \in L(\mathrm{ZM}(m, n, r))
  \mid m_1 \mid r^{n_1} - 1\}$) and its prime-$m$ specialization.
* `Papers.arxiv_2412_08782.ZMGroup.hasDenseSolitarySubgroups_iff`,
  `Papers.arxiv_2412_08782.hasDenseSolitarySubgroups_iff_isCyclic_or_zmGroup`:
  Theorem 1.1 (a finite group $G$ has dense solitary subgroups if and only if $G$ is either cyclic
  or a ZM-group $\mathrm{ZM}(m, n, r)$ with $m$ prime, $d = o_m(r)$ prime, and
  $n = d^\alpha p^\beta$ for a prime $p \neq d$, $\alpha \ge 1$, and $\beta \in \{0, 1\}$).
* `Papers.arxiv_2412_08782.permFinThreeMulEquivZMGroup`,
  `Papers.arxiv_2412_08782.hasDenseSolitarySubgroups_perm_fin_three`,
  `Papers.arxiv_2412_08782.quaternionGroupThreeMulEquivZMGroup`,
  `Papers.arxiv_2412_08782.hasDenseSolitarySubgroups_quaternionGroup_three`,
  `Papers.arxiv_2412_08782.hasDenseSolitarySubgroups_zmGroup_3_2_2`,
  `Papers.arxiv_2412_08782.hasDenseSolitarySubgroups_zmGroup_3_4_2`,
  `Papers.arxiv_2412_08782.hasDenseSolitarySubgroups_zmGroup_13_6_12`,
  `Papers.arxiv_2412_08782.hasDenseSolitarySubgroups_zmGroup_13_12_12`,
  `Papers.arxiv_2412_08782.nonvacuity_theorem_1_1_zmGroup_13_6_12`:
  explicit group isomorphisms, concrete group witnesses, and joint non-vacuity verification.

## Source correspondence

* `main.tex` (`arXiv:2412.08782v1`):
  * Section 1, Theorem 1.1 (lines 83–85):
    `hasDenseSolitarySubgroups_iff_isCyclic_or_zmGroup`.
  * Section 1, line 87 (examples):
    `permFinThreeMulEquivZMGroup`, `hasDenseSolitarySubgroups_perm_fin_three`,
    `quaternionGroupThreeMulEquivZMGroup`, `hasDenseSolitarySubgroups_quaternionGroup_three`,
    `hasDenseSolitarySubgroups_zmGroup_3_2_2`, `hasDenseSolitarySubgroups_zmGroup_3_4_2`,
    `hasDenseSolitarySubgroups_zmGroup_13_6_12`, `hasDenseSolitarySubgroups_zmGroup_13_12_12`.
  * Section 2, Lemma 2.2 (lines 116–124):
    `ZMGroup.isSolitary_iff`, `ZMGroup.solitarySet_eq`, `ZMGroup.isSolitary_iff_dvd`.
  * Section 2, Proof of Theorem 1.1 (lines 128–155):
    `ZMGroup.isSolitary_iff_of_prime_m`, `ZMGroup.hasDenseSolitarySubgroups_imp`,
    `ZMGroup.hasDenseSolitarySubgroups_of_prime_params`, `ZMGroup.hasDenseSolitarySubgroups_iff`,
    `hasDenseSolitarySubgroups_iff_isCyclic_or_zmGroup`.

## Formalization Notes

In Section 1, line 87 of `arXiv:2412.08782v1`, $\mathrm{ZM}(13, 6, 2)$ does not satisfy
$2^6 \equiv 1 \pmod{13}$ (see `ZMGroup.not_validParams_13_6_2` and
`ZMGroup.natCard_zmGroup_13_6_2`); the repaired triple $(13, 6, 12)$ yields the genuine
order-$78$ ZM-group `ZMGroup 13 6 12` with dense solitary subgroups
(`hasDenseSolitarySubgroups_zmGroup_13_6_12`).
-/

public section

namespace Papers.arxiv_2412_08782

open Subgroup
open scoped IsMulCommutative

/-! ### 1. Lattice of Solitary Subgroups of a ZM-Group -/

namespace ZMGroup

/-- Under `ValidParams m n r`, a subgroup `H` of `ZMGroup m n r` is solitary if and only if
`H = H_{(m₁, n₁, 0)}` for some `(m₁, n₁, 0) ∈ calhounSet m n r` with `m₁ ∣ r ^ n₁ - 1`. -/
theorem isSolitary_iff {m n r : ℕ} (h : ValidParams m n r)
    (H : Subgroup (ZMGroup m n r)) :
    H.IsSolitary ↔
      ∃ m₁ n₁ : ℕ,
        (m₁, n₁, 0) ∈ calhounSet m n r ∧ m₁ ∣ r ^ n₁ - 1 ∧
          H = calhounSubgroup m n r m₁ n₁ 0 := by
  have hsymm :
      (∀ K : Subgroup (ZMGroup m n r), Nonempty (H ≃* K) → K = H) ↔
        (∀ K : Subgroup (ZMGroup m n r), Nonempty (H ≃* K) → H = K) :=
    ⟨fun f K e ↦ (f K e).symm, fun f K e ↦ (f K e).symm⟩
  rw [Subgroup.isSolitary_iff_symm, hsymm, forall_mulEquiv_eq_iff_normal h]
  constructor
  · intro hnorm
    let t := (calhounEquiv h).symm H
    have hH : calhounSubgroup m n r t.1.1 t.1.2.1 t.1.2.2 = H :=
      (calhounEquiv_apply h t).symm.trans ((calhounEquiv h).apply_symm_apply H)
    have hnorm' : (calhounSubgroup m n r t.1.1 t.1.2.1 t.1.2.2).Normal := hH ▸ hnorm
    obtain ⟨hs0, hdvd⟩ := (normal_calhounSubgroup_iff h t.2).mp hnorm'
    have ht₀ : (t.1.1, t.1.2.1, 0) ∈ calhounSet m n r := by
      have ht2 : (t.1.1, t.1.2.1, t.1.2.2) ∈ calhounSet m n r := t.2
      rwa [hs0] at ht2
    exact ⟨t.1.1, t.1.2.1, ht₀, hdvd, by rw [← hH, hs0]⟩
  · rintro ⟨m₁, n₁, ht₀, hdvd, rfl⟩
    exact (normal_calhounSubgroup_iff h ht₀).mpr ⟨rfl, hdvd⟩

/-- Under `ValidParams m n r`, the set of solitary subgroups of `ZMGroup m n r` equals
$\{H_{(m_1, n_1, 0)} \in L(\mathrm{ZM}(m, n, r)) \mid m_1 \mid r^{n_1} - 1\}$. -/
theorem solitarySet_eq {m n r : ℕ} (h : ValidParams m n r) :
    {H : Subgroup (ZMGroup m n r) | H.IsSolitary} =
      {H | ∃ m₁ n₁ : ℕ,
        (m₁, n₁, 0) ∈ calhounSet m n r ∧ m₁ ∣ r ^ n₁ - 1 ∧
          H = calhounSubgroup m n r m₁ n₁ 0} := by
  ext H
  exact isSolitary_iff h H

/-- Divisor-parameterized characterization of solitary subgroups: under `ValidParams m n r`,
`H ≤ ZMGroup m n r` is solitary if and only if `H = H_{(m₁, n₁, 0)}` with `m₁ ∣ m`, `n₁ ∣ n`, and
`m₁ ∣ r ^ n₁ - 1`. -/
theorem isSolitary_iff_dvd {m n r : ℕ} (h : ValidParams m n r)
    (H : Subgroup (ZMGroup m n r)) :
    H.IsSolitary ↔
      ∃ m₁ n₁ : ℕ, m₁ ∣ m ∧ n₁ ∣ n ∧ m₁ ∣ r ^ n₁ - 1 ∧
        H = calhounSubgroup m n r m₁ n₁ 0 := by
  rw [isSolitary_iff h]
  refine ⟨fun ⟨m₁, n₁, ht₀, hdvd, hH⟩ ↦ ⟨m₁, n₁, ht₀.1, ht₀.2.1, hdvd, hH⟩,
    fun ⟨m₁, n₁, hm₁, hn₁, hdvd, hH⟩ ↦ ⟨m₁, n₁, ?_, hdvd, hH⟩⟩
  have hm₁_pos : 0 < m₁ := Nat.pos_of_dvd_of_pos hm₁ h.pos_m
  simp [hm₁, hn₁, hm₁_pos]

/-- When `ValidParams m n r` holds and `m` is prime, the solitary subgroups of `ZMGroup m n r` are
precisely $\{H_{(1, n_1, 0)} \mid n_1 \mid n\} \cup
\{H_{(m, n_1, 0)} \mid d \mid n_1 \land n_1 \mid n\}$ where $d = o_m(r)$. -/
theorem isSolitary_iff_of_prime_m {m n r : ℕ} (h : ValidParams m n r) (hm : m.Prime)
    (H : Subgroup (ZMGroup m n r)) :
    H.IsSolitary ↔
      (∃ n₁ : ℕ, n₁ ∣ n ∧ H = calhounSubgroup m n r 1 n₁ 0) ∨
        (∃ n₁ : ℕ, n₁ ∣ n ∧ multOrder m r ∣ n₁ ∧ H = calhounSubgroup m n r m n₁ 0) := by
  rw [isSolitary_iff_dvd h]
  constructor
  · rintro ⟨m₁, n₁, hm₁, hn₁, hdvd, hH⟩
    rcases (Nat.dvd_prime hm).mp hm₁ with rfl | hm₁_eq
    · exact Or.inl ⟨n₁, hn₁, hH⟩
    · rw [hm₁_eq] at hdvd hH
      refine Or.inr ⟨n₁, hn₁, ?_, hH⟩
      have hmod : r ^ n₁ ≡ 1 [MOD m] :=
        ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ h.2.2.1)).mpr hdvd).symm
      exact multOrder_dvd_iff_modEq.mpr hmod
  · rintro (⟨n₁, hn₁, hH⟩ | ⟨n₁, hn₁, hd_dvd, hH⟩)
    · exact ⟨1, n₁, one_dvd _, hn₁, one_dvd _, hH⟩
    · have hmod : r ^ n₁ ≡ 1 [MOD m] := multOrder_dvd_iff_modEq.mp hd_dvd
      have hdvd : m ∣ r ^ n₁ - 1 :=
        (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ h.2.2.1)).mp hmod.symm
      exact ⟨m, n₁, dvd_rfl, hn₁, hdvd, hH⟩

/-! ### 3. Subgroup Lattice Structure and Criterion for Dense Solitary Subgroups in ZM-Groups -/

private lemma subgroup_dichotomy_of_prime_m {m n r : ℕ} (h : ValidParams m n r) (hm : m.Prime)
    (H : Subgroup (ZMGroup m n r)) :
    (∃ n₁ : ℕ, n₁ ∣ n ∧ H = calhounSubgroup m n r 1 n₁ 0) ∨
      (∃ n₁ s : ℕ, (m, n₁, s) ∈ calhounSet m n r ∧ H = calhounSubgroup m n r m n₁ s) := by
  let t := (calhounEquiv h).symm H
  have hH : calhounSubgroup m n r t.1.1 t.1.2.1 t.1.2.2 = H :=
    (calhounEquiv_apply h t).symm.trans ((calhounEquiv h).apply_symm_apply H)
  obtain ⟨hm₁, hn₁, hs_lt, -⟩ := mem_calhounSet_iff.mp t.2
  rcases (Nat.dvd_prime hm).mp hm₁ with hm1 | hmm
  · have hs0 : t.1.2.2 = 0 := by omega
    refine Or.inl ⟨t.1.2.1, hn₁, ?_⟩
    rw [← hH, hm1, hs0]
  · refine Or.inr ⟨t.1.2.1, t.1.2.2, ?_, ?_⟩
    · have ht : (t.1.1, t.1.2.1, t.1.2.2) ∈ calhounSet m n r := t.2
      rwa [hmm] at ht
    · rw [← hH, hmm]

private lemma zpowers_natCast_le_iff {n n₁ n₂ : ℕ} (hn : 0 < n) (hn₁ : n₁ ∣ n) (hn₂ : n₂ ∣ n) :
    Subgroup.zpowers (Multiplicative.ofAdd ((n₁ : ℕ) : ZMod n)) ≤
      Subgroup.zpowers (Multiplicative.ofAdd ((n₂ : ℕ) : ZMod n)) ↔ n₂ ∣ n₁ := by
  constructor
  · intro hle
    rcases Subgroup.mem_zpowers_iff.mp (hle (Subgroup.mem_zpowers _)) with ⟨k, hk⟩
    rw [← ofAdd_zsmul, Multiplicative.ofAdd.injective.eq_iff, zsmul_eq_mul, mul_comm] at hk
    have hdvd_zmod : ((n₂ : ℕ) : ZMod n) ∣ ((n₁ : ℕ) : ZMod n) := ⟨(k : ZMod n), hk.symm⟩
    have : NeZero n := ⟨hn.ne'⟩
    have h0 : ((n₁ : ℕ) : ZMod (Nat.gcd n₂ n)) = 0 := by
      have hg_dvd_n : Nat.gcd n₂ n ∣ n := Nat.gcd_dvd_right n₂ n
      have hg_dvd_n₂ : Nat.gcd n₂ n ∣ n₂ := Nat.gcd_dvd_left n₂ n
      obtain ⟨c, hc⟩ := hdvd_zmod
      have hc' := congrArg (ZMod.castHom hg_dvd_n (ZMod (Nat.gcd n₂ n))) hc
      simp only [map_mul, map_natCast] at hc'
      rw [(ZMod.natCast_eq_zero_iff n₂ _).mpr hg_dvd_n₂, zero_mul] at hc'
      exact hc'
    have hgcd := (ZMod.natCast_eq_zero_iff n₁ _).mp h0
    rwa [Nat.gcd_eq_left hn₂] at hgcd
  · rintro ⟨q, rfl⟩
    rw [Subgroup.zpowers_le]
    refine Subgroup.mem_zpowers_iff.mpr ⟨(q : ℤ), ?_⟩
    rw [← ofAdd_zsmul, Multiplicative.ofAdd.injective.eq_iff, zsmul_eq_mul]
    push_cast
    ring

private lemma zpowers_b_pow_lt_iff {m n r n₁ n₂ : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) (hn₁ : n₁ ∣ n) (hn₂ : n₂ ∣ n) :
    Subgroup.zpowers ((b m n r) ^ n₁) < Subgroup.zpowers ((b m n r) ^ n₂) ↔
      n₂ ∣ n₁ ∧ n₂ < n₁ := by
  rw [lt_iff_le_and_ne, zpowers_b_pow_le_iff hm hn hr hn₁ hn₂]
  refine and_congr_right fun hdvd ↦ ⟨fun hne ↦ ?_, fun hlt heq ↦ ?_⟩
  · have hn₁_pos : 0 < n₁ := Nat.pos_of_dvd_of_pos hn₁ hn
    refine lt_of_le_of_ne (Nat.le_of_dvd hn₁_pos hdvd) fun heq ↦ hne ?_
    rw [heq]
  · have := finite_of_modEq hm hn hr
    have hcard := congrArg (fun S : Subgroup (ZMGroup m n r) ↦ Nat.card S) heq
    rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_pow, orderOf_pow,
      orderOf_b_of_modEq hm hn hr, Nat.gcd_eq_right hn₁, Nat.gcd_eq_right hn₂] at hcard
    have hqn₁_pos : 0 < n / n₁ := Nat.div_pos (Nat.le_of_dvd hn hn₁) (Nat.pos_of_dvd_of_pos hn₁ hn)
    have hmul : (n / n₁) * n₁ = (n / n₁) * n₂ := by
      rw [Nat.div_mul_cancel hn₁, hcard, Nat.div_mul_cancel hn₂]
    have := Nat.eq_of_mul_eq_mul_left hqn₁_pos hmul
    omega

private lemma calhounSubgroup_m_le_calhounSubgroup_one {m n r n₁ n₂ s : ℕ}
    (h : ValidParams m n r) (ht₁ : (m, n₁, s) ∈ calhounSet m n r) (hn₂ : n₂ ∣ n) :
    calhounSubgroup m n r m n₁ s ≤ calhounSubgroup m n r 1 n₂ 0 ↔ n₂ ∣ n₁ := by
  have hn₁ : n₁ ∣ n := (mem_calhounSet_iff.mp ht₁).2.1
  constructor
  · intro hle
    have hmap := Subgroup.map_mono (f := actExpHom m n r) hle
    rw [map_actExpHom_calhounSubgroup, map_actExpHom_calhounSubgroup] at hmap
    exact (zpowers_natCast_le_iff h.pos_n hn₁ hn₂).mp hmap
  · intro hdvd
    rw [calhounSubgroup_def, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · rw [a_pow_self]; exact one_mem _
    · rw [alpha_def]
      refine mul_mem ?_ ?_
      · exact ((zpowers_b_pow_le_calhounSubgroup_zero_iff hn₂).mpr hdvd) (Subgroup.mem_zpowers _)
      · have ha1 : a m n r = (a m n r) ^ (1 : ℕ) := (pow_one _).symm
        have ha_mem : a m n r ∈ calhounSubgroup m n r 1 n₂ 0 := by
          rw [ha1, calhounSubgroup_def]
          exact Subgroup.subset_closure (Set.mem_insert _ _)
        exact pow_mem ha_mem s

private lemma calhounSubgroup_m_lt_calhounSubgroup_one {m n r n₁ n₂ s : ℕ}
    (h : ValidParams m n r) (ht₁ : (m, n₁, s) ∈ calhounSet m n r) (hn₂ : n₂ ∣ n)
    (hdvd : n₂ ∣ n₁) :
    calhounSubgroup m n r m n₁ s < calhounSubgroup m n r 1 n₂ 0 := by
  have := h.finite
  have hn₁ : n₁ ∣ n := (mem_calhounSet_iff.mp ht₁).2.1
  refine lt_of_le_of_ne ((calhounSubgroup_m_le_calhounSubgroup_one h ht₁ hn₂).mpr hdvd) fun heq ↦ ?_
  have ht₂ : (1, n₂, 0) ∈ calhounSet m n r := by simp [hn₂]
  have hcard := congrArg (fun S : Subgroup (ZMGroup m n r) ↦ Nat.card S) heq
  rw [natCard_calhounSubgroup h ht₁, natCard_calhounSubgroup h ht₂,
    div_mul_div_eq_mul_div_mul h.pos_m h.pos_n dvd_rfl hn₁,
    div_mul_div_eq_mul_div_mul h.pos_m h.pos_n (one_dvd m) hn₂,
    Nat.div_self h.pos_m, one_mul, Nat.div_one] at hcard
  have hq_le : n / n₁ ≤ n / n₂ :=
    Nat.div_le_div_left (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hn₁ h.pos_n) hdvd)
      (Nat.pos_of_dvd_of_pos hn₂ h.pos_n)
  have hq_pos : 0 < n / n₁ :=
    Nat.div_pos (Nat.le_of_dvd h.pos_n hn₁) (Nat.pos_of_dvd_of_pos hn₁ h.pos_n)
  have hm2 := h.1
  nlinarith

private lemma calhounSubgroup_m_lt_calhounSubgroup_m_imp {m n r n₁ s₁ n₂ s₂ : ℕ}
    (h : ValidParams m n r) (ht₁ : (m, n₁, s₁) ∈ calhounSet m n r)
    (ht₂ : (m, n₂, s₂) ∈ calhounSet m n r)
    (hlt : calhounSubgroup m n r m n₁ s₁ < calhounSubgroup m n r m n₂ s₂) :
    n₂ ∣ n₁ ∧ n₂ < n₁ := by
  have := h.finite
  have hn₁ : n₁ ∣ n := (mem_calhounSet_iff.mp ht₁).2.1
  have hn₂ : n₂ ∣ n := (mem_calhounSet_iff.mp ht₂).2.1
  have hmap := Subgroup.map_mono (f := actExpHom m n r) hlt.le
  rw [map_actExpHom_calhounSubgroup, map_actExpHom_calhounSubgroup] at hmap
  have hdvd := (zpowers_natCast_le_iff h.pos_n hn₁ hn₂).mp hmap
  refine ⟨hdvd,
    lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hn₁ h.pos_n) hdvd) fun heq ↦ ?_⟩
  have hcard : Nat.card (calhounSubgroup m n r m n₁ s₁) =
      Nat.card (calhounSubgroup m n r m n₂ s₂) := by
    rw [natCard_calhounSubgroup h ht₁, natCard_calhounSubgroup h ht₂, heq]
  exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le (by omega))

private lemma zpowers_b_pow_lt_calhounSubgroup_m {m n r n₁ n₂ s₂ : ℕ}
    (h : ValidParams m n r) (hm : m.Prime) (hn₁ : n₁ ∣ n) (hd_dvd : multOrder m r ∣ n₁)
    (ht₂ : (m, n₂, s₂) ∈ calhounSet m n r) (hdvd : n₂ ∣ n₁) (hlt : n₂ < n₁) :
    Subgroup.zpowers ((b m n r) ^ n₁) < calhounSubgroup m n r m n₂ s₂ := by
  have := h.finite
  have hn₂ : n₂ ∣ n := (mem_calhounSet_iff.mp ht₂).2.1
  have hn₁_pos : 0 < n₁ := Nat.pos_of_dvd_of_pos hn₁ h.pos_n
  have hn₂_pos : 0 < n₂ := Nat.pos_of_dvd_of_pos hn₂ h.pos_n
  let q := n₁ / n₂
  have hq_mul : q * n₂ = n₁ := Nat.div_mul_cancel hdvd
  have hle : Subgroup.zpowers ((b m n r) ^ n₁) ≤ calhounSubgroup m n r m n₂ s₂ := by
    rw [Subgroup.zpowers_le]
    have hmem_alpha : alpha m n r n₂ s₂ ∈ calhounSubgroup m n r m n₂ s₂ := by
      rw [calhounSubgroup_def]
      exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hpow := pow_mem hmem_alpha q
    rw [alpha_pow, hq_mul] at hpow
    have hm_dvd_exp : m ∣ s₂ * ∑ j ∈ Finset.range q, r ^ (j * n₂) := by
      rcases (Nat.dvd_prime hm).mp (Nat.gcd_dvd_left m (r ^ n₂ - 1)) with hg1 | hgm
      · refine dvd_mul_of_dvd_right ?_ s₂
        have hcop : Nat.Coprime m (r ^ n₂ - 1) := hg1
        have hgeom := mul_geomSum_pow hn₂_pos h.two_le_r q
        rw [hq_mul] at hgeom
        have hmod : r ^ n₁ ≡ 1 [MOD m] := multOrder_dvd_iff_modEq.mp hd_dvd
        have hm_rn1 : m ∣ r ^ n₁ - 1 :=
          (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ h.2.2.1)).mp hmod.symm
        rw [← hgeom] at hm_rn1
        exact hcop.dvd_of_dvd_mul_left hm_rn1
      · have hugcd := ((mem_calhounSet_iff_gcd_dvd h).mp ht₂).2.2.2
        rw [hgm] at hugcd
        exact dvd_mul_of_dvd_left hugcd _
    obtain ⟨k, hk⟩ := hm_dvd_exp
    rw [hk, pow_mul, a_pow_self, one_pow, mul_one] at hpow
    exact hpow
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hcard := congrArg (fun S : Subgroup (ZMGroup m n r) ↦ Nat.card S) heq
  rw [Nat.card_zpowers, orderOf_pow, orderOf_b_of_modEq h.pos_m h.pos_n h.2.2.2.2.2,
    Nat.gcd_eq_right hn₁, natCard_calhounSubgroup h ht₂,
    div_mul_div_eq_mul_div_mul h.pos_m h.pos_n dvd_rfl hn₂,
    Nat.div_self h.pos_m, one_mul] at hcard
  have hqn₁_pos : 0 < n / n₁ := Nat.div_pos (Nat.le_of_dvd h.pos_n hn₁) hn₁_pos
  have hmul : (n / n₁) * n₁ = (n / n₁) * n₂ := by
    rw [Nat.div_mul_cancel hn₁, hcard, Nat.div_mul_cancel hn₂]
  have := Nat.eq_of_mul_eq_mul_left hqn₁_pos hmul
  omega

private lemma calhounSubgroup_m_lt_zpowers_b_pow {m n r n₁ s₁ n₂ : ℕ}
    (h : ValidParams m n r) (hd_dvd : multOrder m r ∣ n₂)
    (ht₁ : (m, n₁, s₁) ∈ calhounSet m n r) (hdvd : n₂ ∣ n₁) (hlt : n₂ < n₁) :
    calhounSubgroup m n r m n₁ s₁ < Subgroup.zpowers ((b m n r) ^ n₂) := by
  have := h.finite
  have hn₁ : n₁ ∣ n := (mem_calhounSet_iff.mp ht₁).2.1
  have hn₂ : n₂ ∣ n := hdvd.trans hn₁
  have hle : calhounSubgroup m n r m n₁ s₁ ≤ Subgroup.zpowers ((b m n r) ^ n₂) := by
    rw [calhounSubgroup_def, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · rw [a_pow_self]; exact one_mem _
    · rw [alpha_def]
      refine mul_mem ?_ ?_
      · exact (zpowers_b_pow_le_iff h.pos_m h.pos_n h.2.2.2.2.2 hn₁ hn₂).mpr hdvd
          (Subgroup.mem_zpowers _)
      · have hugcd := ((mem_calhounSet_iff_gcd_dvd h).mp ht₁).2.2.2
        have hmod : r ^ n₁ ≡ 1 [MOD m] := multOrder_dvd_iff_modEq.mp (hd_dvd.trans hdvd)
        have hm_rn1 : m ∣ r ^ n₁ - 1 :=
          (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ h.2.2.1)).mp hmod.symm
        have hgcd_m : Nat.gcd m (r ^ n₁ - 1) = m :=
          Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd dvd_rfl hm_rn1)
        rw [hgcd_m] at hugcd
        obtain ⟨k, hk⟩ := hugcd
        rw [hk, pow_mul, a_pow_self, one_pow]
        exact one_mem _
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hcard := congrArg (fun S : Subgroup (ZMGroup m n r) ↦ Nat.card S) heq
  rw [natCard_calhounSubgroup h ht₁, Nat.card_zpowers, orderOf_pow,
    orderOf_b_of_modEq h.pos_m h.pos_n h.2.2.2.2.2, Nat.gcd_eq_right hn₂,
    div_mul_div_eq_mul_div_mul h.pos_m h.pos_n dvd_rfl hn₁,
    Nat.div_self h.pos_m, one_mul] at hcard
  have hqn₁_pos : 0 < n / n₁ :=
    Nat.div_pos (Nat.le_of_dvd h.pos_n hn₁) (Nat.pos_of_dvd_of_pos hn₁ h.pos_n)
  have hmul : (n / n₁) * n₁ = (n / n₁) * n₂ := by
    rw [Nat.div_mul_cancel hn₁, hcard, Nat.div_mul_cancel hn₂]
  have := Nat.eq_of_mul_eq_mul_left hqn₁_pos hmul
  omega

private lemma calhounSubgroup_one_lt_calhounSubgroup_one {m n r n₁ n₂ : ℕ} (h : ValidParams m n r)
    (hn₁ : n₁ ∣ n) (hn₂ : n₂ ∣ n) (hdvd : n₂ ∣ n₁) (hlt : n₂ < n₁) :
    calhounSubgroup m n r 1 n₁ 0 < calhounSubgroup m n r 1 n₂ 0 := by
  have := h.finite
  have hle : calhounSubgroup m n r 1 n₁ 0 ≤ calhounSubgroup m n r 1 n₂ 0 := by
    rw [calhounSubgroup_def, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · rw [alpha_def, pow_zero, mul_one]
      exact ((zpowers_b_pow_le_calhounSubgroup_zero_iff hn₂).mpr hdvd) (Subgroup.mem_zpowers _)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have ht₁ : (1, n₁, 0) ∈ calhounSet m n r := by simp [hn₁]
  have ht₂ : (1, n₂, 0) ∈ calhounSet m n r := by simp [hn₂]
  have hcard := congrArg (fun S : Subgroup (ZMGroup m n r) ↦ Nat.card S) heq
  rw [natCard_calhounSubgroup h ht₁, natCard_calhounSubgroup h ht₂,
    div_mul_div_eq_mul_div_mul h.pos_m h.pos_n (one_dvd m) hn₁,
    div_mul_div_eq_mul_div_mul h.pos_m h.pos_n (one_dvd m) hn₂, Nat.div_one] at hcard
  have hq_eq : n / n₁ = n / n₂ := Nat.eq_of_mul_eq_mul_left h.pos_m hcard
  have hqn₁_pos : 0 < n / n₁ :=
    Nat.div_pos (Nat.le_of_dvd h.pos_n hn₁) (Nat.pos_of_dvd_of_pos hn₁ h.pos_n)
  have hmul : (n / n₁) * n₁ = (n / n₁) * n₂ := by
    rw [Nat.div_mul_cancel hn₁, hq_eq, Nat.div_mul_cancel hn₂]
  have := Nat.eq_of_mul_eq_mul_left hqn₁_pos hmul
  omega

/-- Necessity of the prime-power arithmetic conditions for dense solitary subgroups in
`ZMGroup m n r`: under `ValidParams m n r`, if `ZMGroup m n r` has dense solitary subgroups, then
`m` is prime, `d = multOrder m r` is prime, and `n = d ^ α * p ^ β` for a prime `p ≠ d`,
`1 ≤ α`, and `β ≤ 1`. -/
theorem hasDenseSolitarySubgroups_imp {m n r : ℕ} (h : ValidParams m n r)
    (hdense : HasDenseSolitarySubgroups (ZMGroup m n r)) :
    m.Prime ∧ (multOrder m r).Prime ∧
      ∃ p α β : ℕ,
        p.Prime ∧ p ≠ multOrder m r ∧ 1 ≤ α ∧ β ≤ 1 ∧ n = multOrder m r ^ α * p ^ β := by
  have := h.finite
  have hioo := hasDenseSolitarySubgroups_iff_ioo_nonempty.mp hdense
  have hm_prime : m.Prime := by
    by_contra hm_not
    obtain ⟨m₁, hm₁_dvd, hm₁_ge2, hm₁_lt⟩ := Nat.exists_dvd_of_not_prime2 h.1 hm_not
    have hm₁_pos : 0 < m₁ := Nat.pos_of_dvd_of_pos hm₁_dvd h.pos_m
    have ht_bot : (m, 1, 0) ∈ calhounSet m n r := by simp [h.pos_m]
    have ht_mid : (m₁, 1, 0) ∈ calhounSet m n r := by simp [hm₁_dvd, hm₁_pos]
    have hlt1 : calhounSubgroup m n r m 1 0 < calhounSubgroup m n r m₁ 1 0 := by
      have hle : calhounSubgroup m n r m 1 0 ≤ calhounSubgroup m n r m₁ 1 0 := by
        rw [calhounSubgroup_def, Subgroup.closure_le]
        rintro g (rfl | rfl)
        · rw [a_pow_self]; exact one_mem _
        · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hcard := congrArg (fun S : Subgroup (ZMGroup m n r) ↦ Nat.card S) heq
      rw [natCard_calhounSubgroup h ht_bot, natCard_calhounSubgroup h ht_mid,
        div_mul_div_eq_mul_div_mul h.pos_m h.pos_n dvd_rfl (one_dvd n),
        div_mul_div_eq_mul_div_mul h.pos_m h.pos_n hm₁_dvd (one_dvd n),
        Nat.div_self h.pos_m, one_mul, Nat.div_one] at hcard
      have hqm₁_eq1 : m / m₁ = 1 :=
        Nat.eq_of_mul_eq_mul_right h.pos_n (hcard.symm.trans (one_mul n).symm)
      have hm_eq : m = m₁ := by rw [← Nat.div_mul_cancel hm₁_dvd, hqm₁_eq1, one_mul]
      omega
    have hlt2 : calhounSubgroup m n r m₁ 1 0 < calhounSubgroup m n r 1 1 0 := by
      rw [calhounSubgroup_one_one_zero]
      refine lt_of_le_of_ne le_top fun heq ↦ ?_
      have hcard := congrArg (fun S : Subgroup (ZMGroup m n r) ↦ Nat.card S) heq
      rw [natCard_calhounSubgroup h ht_mid, Subgroup.card_top,
        natCard_of_modEq h.pos_m h.pos_n h.2.2.2.2.2,
        div_mul_div_eq_mul_div_mul h.pos_m h.pos_n hm₁_dvd (one_dvd n), Nat.div_one] at hcard
      have hqm₁_eqm : m / m₁ = m := Nat.eq_of_mul_eq_mul_right h.pos_n hcard
      have hm_eq1 : m * 1 = m * m₁ := by
        rw [mul_one]
        conv_rhs => arg 1; rw [← hqm₁_eqm]
        exact (Nat.div_mul_cancel hm₁_dvd).symm
      have := Nat.eq_of_mul_eq_mul_left h.pos_m hm_eq1
      omega
    obtain ⟨X, hXsol, hX1, hX2⟩ := hioo ⟨calhounSubgroup m n r m₁ 1 0, hlt1, hlt2⟩
    obtain ⟨m', n₁, hm', hn₁, hdvd_r, rfl⟩ := (isSolitary_iff_dvd h X).mp hXsol
    rw [calhounSubgroup_self_zero, pow_one] at hX1
    have hn₁_dvd1 : n₁ ∣ 1 :=
      (zpowers_b_pow_le_calhounSubgroup_zero_iff hn₁).mp (by simpa using hX1.le)
    obtain rfl : n₁ = 1 := Nat.dvd_one.mp hn₁_dvd1
    rw [pow_one] at hdvd_r
    have hm'_eq1 : m' = 1 := Nat.eq_one_of_dvd_one
      ((h.2.2.2.2.1.coprime_dvd_left hm').gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd_r)
    subst hm'_eq1
    exact hX2.ne rfl
  let d := multOrder m r
  have hd_dvd_n : d ∣ n := multOrder_dvd_of_modEq h.2.2.2.2.2
  have hd_prime : d.Prime := by
    by_contra hd_not
    obtain ⟨k, hk_dvd, hk_ge2, hk_lt⟩ := Nat.exists_dvd_of_not_prime2 h.two_le_multOrder hd_not
    have hk_dvd_n : k ∣ n := hk_dvd.trans hd_dvd_n
    have hlt1 : Subgroup.zpowers ((b m n r) ^ d) < Subgroup.zpowers ((b m n r) ^ k) :=
      (zpowers_b_pow_lt_iff h.pos_m h.pos_n h.2.2.2.2.2 hd_dvd_n hk_dvd_n).mpr ⟨hk_dvd, hk_lt⟩
    have hlt2 : Subgroup.zpowers ((b m n r) ^ k) < Subgroup.zpowers ((b m n r) ^ 1) :=
      (zpowers_b_pow_lt_iff h.pos_m h.pos_n h.2.2.2.2.2 hk_dvd_n (one_dvd n)).mpr
        ⟨one_dvd k, by omega⟩
    obtain ⟨X, hXsol, hX1, hX2⟩ := hioo ⟨Subgroup.zpowers ((b m n r) ^ k), hlt1, hlt2⟩
    rcases (isSolitary_iff_of_prime_m h hm_prime X).mp hXsol with
      ⟨n₁, hn₁, rfl⟩ | ⟨n₁, hn₁, hd_dvd_n₁, rfl⟩
    · have := (calhounSubgroup_le_zpowers_b_pow_iff h (by simp [hn₁]) (one_dvd n)).mp hX2.le
      exact hm_prime.ne_one this.1.symm
    · rw [calhounSubgroup_self_zero] at hX1
      have hle := (zpowers_b_pow_le_iff h.pos_m h.pos_n h.2.2.2.2.2 hn₁ hd_dvd_n).mpr hd_dvd_n₁
      exact not_lt_of_ge hle hX1
  refine ⟨hm_prime, hd_prime, ?_⟩
  let α := n.factorization d
  let n' := n / d ^ α
  have hα_pos : 1 ≤ α := hd_prime.factorization_pos_of_dvd h.pos_n.ne' hd_dvd_n
  have hda_dvd : d ^ α ∣ n := Nat.ordProj_dvd n d
  have hn_fact : n = d ^ α * n' := (Nat.mul_div_cancel' hda_dvd).symm
  have hd_ndvd_n' : ¬ d ∣ n' := Nat.not_dvd_ordCompl hd_prime h.pos_n.ne'
  have hn'_dvd : n' ∣ n := Nat.div_dvd_of_dvd hda_dvd
  have hn'_pos : 0 < n' := Nat.pos_of_dvd_of_pos hn'_dvd h.pos_n
  rcases eq_or_lt_of_le (show 1 ≤ n' from hn'_pos) with hn'1 | hn'_gt1
  · refine ⟨if d = 2 then 3 else 2, α, 0, ?_, ?_, hα_pos, Nat.zero_le 1, ?_⟩
    · split_ifs <;> decide
    · split_ifs with hd2
      · omega
      · exact Ne.symm hd2
    · rw [pow_zero, mul_one, hn_fact, ← hn'1, mul_one]
  · have hn'_prime : n'.Prime := by
      by_contra hn'_not
      obtain ⟨q, hq_dvd, hq_ge2, hq_lt⟩ := Nat.exists_dvd_of_not_prime2 hn'_gt1 hn'_not
      have hq_dvd_n : q ∣ n := hq_dvd.trans hn'_dvd
      have hlt1 : Subgroup.zpowers ((b m n r) ^ n') < Subgroup.zpowers ((b m n r) ^ q) :=
        (zpowers_b_pow_lt_iff h.pos_m h.pos_n h.2.2.2.2.2 hn'_dvd hq_dvd_n).mpr ⟨hq_dvd, hq_lt⟩
      have hlt2 : Subgroup.zpowers ((b m n r) ^ q) < Subgroup.zpowers ((b m n r) ^ 1) :=
        (zpowers_b_pow_lt_iff h.pos_m h.pos_n h.2.2.2.2.2 hq_dvd_n (one_dvd n)).mpr
          ⟨one_dvd q, by omega⟩
      obtain ⟨X, hXsol, hX1, hX2⟩ := hioo ⟨Subgroup.zpowers ((b m n r) ^ q), hlt1, hlt2⟩
      rcases (isSolitary_iff_of_prime_m h hm_prime X).mp hXsol with
        ⟨n₁, hn₁, rfl⟩ | ⟨n₁, hn₁, hd_dvd_n₁, rfl⟩
      · have := (calhounSubgroup_le_zpowers_b_pow_iff h (by simp [hn₁]) (one_dvd n)).mp hX2.le
        exact hm_prime.ne_one this.1.symm
      · rw [calhounSubgroup_self_zero] at hX1
        have hn₁_dvd_n' :=
          (zpowers_b_pow_le_iff h.pos_m h.pos_n h.2.2.2.2.2 hn'_dvd hn₁).mp hX1.le
        exact hd_ndvd_n' (hd_dvd_n₁.trans hn₁_dvd_n')
    refine ⟨n', α, 1, hn'_prime, fun h_eq ↦ hd_ndvd_n' (h_eq ▸ dvd_rfl), hα_pos, le_rfl, ?_⟩
    rw [pow_one, hn_fact]

private lemma dvd_prime_pow_mul_prime_pow_le_one {d p α β k : ℕ}
    (hd : d.Prime) (hp : p.Prime) (hβ : β ≤ 1) (hk : k ∣ d ^ α * p ^ β) :
    d ∣ k ∨ k = 1 ∨ (β = 1 ∧ k = p) := by
  obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hk
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hd).mp hu
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hv
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [pow_zero, one_mul]
    have hj1 : j ≤ 1 := hj.trans hβ
    interval_cases j
    · exact Or.inr (Or.inl (pow_zero p))
    · exact Or.inr (Or.inr ⟨by omega, pow_one p⟩)
  · left
    exact dvd_mul_of_dvd_left (dvd_pow_self d hi0) _

/-- Sufficiency of the prime-power arithmetic conditions for dense solitary subgroups in
`ZMGroup m n r`: if `ValidParams m n r` holds with `m` prime, `d = multOrder m r` prime, and
`n = d ^ α * p ^ β` (`p` prime, `p ≠ d`, `β ≤ 1`), then `ZMGroup m n r` has dense solitary
subgroups. -/
theorem hasDenseSolitarySubgroups_of_prime_params {m n r p α β : ℕ} (h : ValidParams m n r)
    (hm : m.Prime) (hd : (multOrder m r).Prime) (hp : p.Prime) (hpd : p ≠ multOrder m r)
    (hβ : β ≤ 1) (hn_eq : n = multOrder m r ^ α * p ^ β) :
    HasDenseSolitarySubgroups (ZMGroup m n r) := by
  have := h.finite
  rw [hasDenseSolitarySubgroups_iff_ioo_nonempty]
  intro H K ⟨Y, hHY, hYK⟩
  let d := multOrder m r
  have hd_dvd_n : d ∣ n := multOrder_dvd_of_modEq h.2.2.2.2.2
  rcases subgroup_dichotomy_of_prime_m h hm Y with
    ⟨n_Y, hn_Y, rfl⟩ | ⟨n_Y, s_Y, ht_Y, rfl⟩
  · refine ⟨calhounSubgroup m n r 1 n_Y 0, ?_, hHY, hYK⟩
    exact (isSolitary_iff_of_prime_m h hm _).mpr (Or.inl ⟨n_Y, hn_Y, rfl⟩)
  · have hn_Y : n_Y ∣ n := (mem_calhounSet_iff.mp ht_Y).2.1
    have hH_type : ∃ n_H s_H : ℕ,
        (m, n_H, s_H) ∈ calhounSet m n r ∧ H = calhounSubgroup m n r m n_H s_H := by
      rcases subgroup_dichotomy_of_prime_m h hm H with
        ⟨n_H, hn_H, rfl⟩ | ⟨n_H, s_H, ht_H, rfl⟩
      · exfalso
        have ht_H1 : (1, n_H, 0) ∈ calhounSet m n r := by simp [hn_H]
        have hdvd_card := Subgroup.card_dvd_of_le hHY.le
        rw [natCard_calhounSubgroup h ht_H1, natCard_calhounSubgroup h ht_Y,
          div_mul_div_eq_mul_div_mul h.pos_m h.pos_n (one_dvd m) hn_H,
          div_mul_div_eq_mul_div_mul h.pos_m h.pos_n dvd_rfl hn_Y,
          Nat.div_one, Nat.div_self h.pos_m, one_mul] at hdvd_card
        have hm_dvd_n : m ∣ n :=
          (dvd_mul_right m (n / n_H)).trans (hdvd_card.trans (Nat.div_dvd_of_dvd hn_Y))
        have hm_eq1 := Nat.eq_one_of_dvd_one
          (h.2.2.2.1.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hm_dvd_n)
        exact hm.ne_one hm_eq1
      · exact ⟨n_H, s_H, ht_H, rfl⟩
    obtain ⟨n_H, s_H, ht_H, rfl⟩ := hH_type
    have hn_H : n_H ∣ n := (mem_calhounSet_iff.mp ht_H).2.1
    obtain ⟨hn_Y_dvd_H, hn_Y_lt_H⟩ :=
      calhounSubgroup_m_lt_calhounSubgroup_m_imp h ht_H ht_Y hHY
    rcases subgroup_dichotomy_of_prime_m h hm K with
      ⟨n_K, hn_K, rfl⟩ | ⟨n_K, s_K, ht_K, rfl⟩
    · have hn_K_dvd_Y : n_K ∣ n_Y :=
        (calhounSubgroup_m_le_calhounSubgroup_one h ht_Y hn_K).mp hYK.le
      have hn_K_dvd_H : n_K ∣ n_H := hn_K_dvd_Y.trans hn_Y_dvd_H
      have hn_K_lt_H : n_K < n_H :=
        lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hn_Y h.pos_n) hn_K_dvd_Y) hn_Y_lt_H
      refine ⟨calhounSubgroup m n r 1 n_H 0, ?_, ?_, ?_⟩
      · exact (isSolitary_iff_of_prime_m h hm _).mpr (Or.inl ⟨n_H, hn_H, rfl⟩)
      · exact calhounSubgroup_m_lt_calhounSubgroup_one h ht_H hn_H dvd_rfl
      · exact calhounSubgroup_one_lt_calhounSubgroup_one h hn_H hn_K hn_K_dvd_H hn_K_lt_H
    · have hn_K : n_K ∣ n := (mem_calhounSet_iff.mp ht_K).2.1
      obtain ⟨hn_K_dvd_Y, hn_K_lt_Y⟩ :=
        calhounSubgroup_m_lt_calhounSubgroup_m_imp h ht_Y ht_K hYK
      have hn_Y_fact : n_Y ∣ d ^ α * p ^ β := hn_eq ▸ hn_Y
      rcases dvd_prime_pow_mul_prime_pow_le_one hd hp hβ hn_Y_fact with
        hd_dvd_Y | rfl | ⟨hβ1, hn_Yp⟩
      · refine ⟨Subgroup.zpowers ((b m n r) ^ n_Y), ?_, ?_, ?_⟩
        · rw [← calhounSubgroup_self_zero]
          exact (isSolitary_iff_of_prime_m h hm _).mpr (Or.inr ⟨n_Y, hn_Y, hd_dvd_Y, rfl⟩)
        · exact calhounSubgroup_m_lt_zpowers_b_pow h hd_dvd_Y ht_H hn_Y_dvd_H hn_Y_lt_H
        · exact zpowers_b_pow_lt_calhounSubgroup_m h hm hn_Y hd_dvd_Y ht_K hn_K_dvd_Y hn_K_lt_Y
      · exfalso
        have hn_K_pos : 0 < n_K := Nat.pos_of_dvd_of_pos hn_K h.pos_n
        omega
      · rw [hn_Yp] at hn_K_dvd_Y hn_Y_dvd_H
        have hn_K_eq1 : n_K = 1 := by
          rcases (Nat.dvd_prime hp).mp hn_K_dvd_Y with h1 | hp_eq
          · exact h1
          · omega
        have hn_H_fact : n_H ∣ d ^ α * p ^ 1 := hβ1 ▸ hn_eq ▸ hn_H
        have hd_dvd_H : d ∣ n_H := by
          rcases dvd_prime_pow_mul_prime_pow_le_one hd hp le_rfl hn_H_fact with
            hd_H | hH1 | ⟨-, hHp⟩
          · exact hd_H
          · omega
          · omega
        have hd_dvd_H_strict : d < n_H := by
          refine lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hn_H h.pos_n) hd_dvd_H) ?_
          rintro rfl
          rcases (Nat.dvd_prime hd).mp hn_Y_dvd_H with hp1 | hpd_eq
          · exact hp.ne_one hp1
          · exact hpd hpd_eq
        refine ⟨Subgroup.zpowers ((b m n r) ^ d), ?_, ?_, ?_⟩
        · rw [← calhounSubgroup_self_zero]
          exact (isSolitary_iff_of_prime_m h hm _).mpr (Or.inr ⟨d, hd_dvd_n, dvd_rfl, rfl⟩)
        · exact calhounSubgroup_m_lt_zpowers_b_pow h dvd_rfl ht_H hd_dvd_H hd_dvd_H_strict
        · rw [hn_K_eq1] at ht_K ⊢
          exact zpowers_b_pow_lt_calhounSubgroup_m h hm hd_dvd_n dvd_rfl ht_K (one_dvd d)
            h.two_le_multOrder

/-- Complete arithmetic characterization of dense solitary subgroups in `ZMGroup m n r` under
`ValidParams m n r`. -/
theorem hasDenseSolitarySubgroups_iff {m n r : ℕ} (h : ValidParams m n r) :
    HasDenseSolitarySubgroups (ZMGroup m n r) ↔
      m.Prime ∧ (multOrder m r).Prime ∧
        ∃ p α β : ℕ,
          p.Prime ∧ p ≠ multOrder m r ∧ 1 ≤ α ∧ β ≤ 1 ∧ n = multOrder m r ^ α * p ^ β :=
  ⟨hasDenseSolitarySubgroups_imp h, fun ⟨hm, hd, _, _, _, hp, hpd, _, hβ, hn_eq⟩ ↦
    hasDenseSolitarySubgroups_of_prime_params h hm hd hp hpd hβ hn_eq⟩

end ZMGroup

/-! ### 2. Classification of Finite Groups with Dense Solitary Subgroups -/

/-- A finite group $G$ has dense solitary subgroups if and only if $G$ is either cyclic or
isomorphic to a ZM-group $\mathrm{ZM}(m, n, r)$ where $m$ is prime, $d = o_m(r)$ is prime, and
$n = d^\alpha p^\beta$ with $p$ prime, $p \neq d$, $\alpha \ge 1$, and $\beta \in \{0, 1\}$. -/
theorem hasDenseSolitarySubgroups_iff_isCyclic_or_zmGroup
    {G : Type*} [Group G] [Finite G] :
    HasDenseSolitarySubgroups G ↔
      IsCyclic G ∨
        ∃ m n r : ℕ,
          ZMGroup.ValidParams m n r ∧ m.Prime ∧ (ZMGroup.multOrder m r).Prime ∧
            (∃ p α β : ℕ,
              p.Prime ∧ p ≠ ZMGroup.multOrder m r ∧ 1 ≤ α ∧ β ≤ 1 ∧
                n = ZMGroup.multOrder m r ^ α * p ^ β) ∧
            Nonempty (G ≃* ZMGroup m n r) := by
  constructor
  · intro hdense
    by_cases hcyc : IsCyclic G
    · exact Or.inl hcyc
    · have hz : IsZGroup G := hdense.isZGroup
      have hzm : Group.IsZMGroup G := Group.isZMGroup_of_isZGroup_of_not_isCyclic hcyc
      obtain ⟨m, n, r, hv, ⟨e⟩⟩ := Group.isZMGroup_iff_exists_zmGroup.mp hzm
      have hdense_zm : HasDenseSolitarySubgroups (ZMGroup m n r) :=
        (hasDenseSolitarySubgroups_iff_of_mulEquiv e).mp hdense
      obtain ⟨hm, hd, hparams⟩ := ZMGroup.hasDenseSolitarySubgroups_imp hv hdense_zm
      exact Or.inr ⟨m, n, r, hv, hm, hd, hparams, ⟨e⟩⟩
  · rintro (hcyc | ⟨m, n, r, hv, hm, hd, ⟨_, _, _, hp, hpd, _, hβ, hn_eq⟩, ⟨e⟩⟩)
    · exact hasDenseSolitarySubgroups_of_isCyclic
    · have hdense_zm : HasDenseSolitarySubgroups (ZMGroup m n r) :=
        ZMGroup.hasDenseSolitarySubgroups_of_prime_params hv hm hd hp hpd hβ hn_eq
      exact (hasDenseSolitarySubgroups_iff_of_mulEquiv e).mpr hdense_zm

/-! ### 3. Explicit Isomorphisms and Concrete Group Witnesses -/

private theorem multOrder_3_2 : ZMGroup.multOrder 3 2 = 2 := by
  have hdvd : ZMGroup.multOrder 3 2 ∣ 2 := ZMGroup.multOrder_dvd_iff_modEq.mpr (by decide)
  have hpos : 0 < ZMGroup.multOrder 3 2 := ZMGroup.multOrder_pos (n := 2) (by decide) (by decide)
  have hle : ZMGroup.multOrder 3 2 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hpow : (2 : ZMod 3) ^ ZMGroup.multOrder 3 2 = 1 := pow_orderOf_eq_one (2 : ZMod 3)
  set k := ZMGroup.multOrder 3 2
  interval_cases k <;> revert hpow <;> decide

/-- Explicit multiplicative equivalence between the symmetric group `Equiv.Perm (Fin 3)` ($S_3$)
and `ZMGroup 3 2 2`. -/
noncomputable def permFinThreeMulEquivZMGroup : Equiv.Perm (Fin 3) ≃* ZMGroup 3 2 2 := by
  let a₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let b₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let φ : ZMGroup 3 2 2 →* Equiv.Perm (Fin 3) :=
    ZMGroup.lift a₀ b₀ (by decide) (by decide) (by decide)
  have hsurj : Function.Surjective φ := by
    have hex : ∀ g : Equiv.Perm (Fin 3),
        ∃ i : Fin 3, ∃ j : Fin 2, a₀ ^ (i : ℕ) * b₀ ^ (j : ℕ) = g := by decide
    intro g
    obtain ⟨i, j, hij⟩ := hex g
    refine ⟨(ZMGroup.a 3 2 2) ^ (i : ℕ) * (ZMGroup.b 3 2 2) ^ (j : ℕ), ?_⟩
    simp only [map_mul, map_pow, φ, ZMGroup.lift_a, ZMGroup.lift_b, hij]
  have _ : Finite (ZMGroup 3 2 2) := ZMGroup.validParams_3_2_2.finite
  let _ : Fintype (ZMGroup 3 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card (ZMGroup 3 2 2) = Fintype.card (Equiv.Perm (Fin 3)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ZMGroup.natCard_of_modEq (by decide) (by decide) (by decide), Nat.card_perm,
      Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, hcard⟩
  exact (MulEquiv.ofBijective φ hbij).symm

/-- Explicit multiplicative equivalence between the dicyclic group `QuaternionGroup 3`
($\mathrm{Dic}_3$) and `ZMGroup 3 4 2`. -/
noncomputable def quaternionGroupThreeMulEquivZMGroup : QuaternionGroup 3 ≃* ZMGroup 3 4 2 := by
  let a := ZMGroup.a 3 4 2
  let b := ZMGroup.b 3 4 2
  have ha3 : a ^ 3 = 1 := ZMGroup.a_pow_self 3 4 2
  have hb4 : b ^ 4 = 1 := ZMGroup.b_pow_self 3 4 2
  have hconj : b⁻¹ * a * b = a ^ 2 := ZMGroup.b_inv_mul_a_mul_b 3 4 2
  have hcomm_b2 : a * b ^ 2 = b ^ 2 * a := by
    have h1 : b⁻¹ * (b⁻¹ * a * b) * b = b⁻¹ * a ^ 2 * b := by rw [hconj]
    have h2 : (b⁻¹ * a * b) * (b⁻¹ * a * b) = (a ^ 2) ^ 2 := by rw [hconj, sq (a ^ 2)]
    have h3 : (a ^ 2) ^ 2 = a := by
      calc (a ^ 2) ^ 2 = a ^ 3 * a := by group
        _ = a := by rw [ha3, one_mul]
    have h4 : (b ^ 2)⁻¹ * a * b ^ 2 = a := by
      calc (b ^ 2)⁻¹ * a * b ^ 2 = b⁻¹ * (b⁻¹ * a * b) * b := by rw [sq b, mul_inv_rev]; group
        _ = b⁻¹ * a ^ 2 * b := h1
        _ = (b⁻¹ * a * b) * (b⁻¹ * a * b) := by rw [sq a]; group
        _ = a := h2.trans h3
    calc a * b ^ 2 = b ^ 2 * ((b ^ 2)⁻¹ * a * b ^ 2) := by group
      _ = b ^ 2 * a := by rw [h4]
  let a' : ZMGroup 3 4 2 := a * b ^ 2
  let x' : ZMGroup 3 4 2 := b
  have ha'6 : a' ^ (2 * 3) = 1 := by
    dsimp only [a']
    rw [Commute.mul_pow hcomm_b2, show 2 * 3 = 3 * 2 from rfl, pow_mul, ha3, one_pow, one_mul,
      ← pow_mul, show 2 * (3 * 2) = 4 * 3 from rfl, pow_mul, hb4, one_pow]
  have hx'2 : x' ^ 2 = a' ^ 3 := by
    dsimp only [x', a']
    rw [Commute.mul_pow hcomm_b2, ha3, one_mul, ← pow_mul,
      show 2 * 3 = 4 + 2 from rfl, pow_add, hb4, one_mul]
  have hconj_xa : x' * a * x'⁻¹ = a ^ 2 := by
    dsimp only [x']
    calc b * a * b⁻¹ = b ^ 2 * (b⁻¹ * a * b) * (b ^ 2)⁻¹ := by
          rw [sq b, mul_inv_rev]; group
      _ = b ^ 2 * a ^ 2 * (b ^ 2)⁻¹ := by rw [hconj]
      _ = (b ^ 2 * a) * a * (b ^ 2)⁻¹ := by rw [sq a]; group
      _ = (a * b ^ 2) * a * (b ^ 2)⁻¹ := by rw [hcomm_b2]
      _ = a * (b ^ 2 * a) * (b ^ 2)⁻¹ := by group
      _ = a * (a * b ^ 2) * (b ^ 2)⁻¹ := by rw [hcomm_b2]
      _ = a ^ 2 := by rw [sq a]; group
  have hconj' : x' * a' * x'⁻¹ = a'⁻¹ := by
    have ha3' : a ^ 2 * a = 1 := by rw [← pow_succ, ha3]
    have hinv : a'⁻¹ = a ^ 2 * (b ^ 2)⁻¹ := by
      refine inv_eq_of_mul_eq_one_right ?_
      dsimp only [a']
      calc (a * b ^ 2) * (a ^ 2 * (b ^ 2)⁻¹)
          = (b ^ 2 * a) * (a ^ 2 * (b ^ 2)⁻¹) := by rw [hcomm_b2]
        _ = b ^ 2 * (a ^ 2 * a) * (b ^ 2)⁻¹ := by group
        _ = 1 := by rw [ha3', mul_one, mul_inv_cancel]
    rw [hinv]
    dsimp only [a']
    calc x' * (a * b ^ 2) * x'⁻¹
        = (x' * a * x'⁻¹) * b ^ 2 := by dsimp only [x']; group
      _ = a ^ 2 * b ^ 2 := by rw [hconj_xa]
      _ = a ^ 2 * (b ^ 2)⁻¹ := by
        congr 1
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← pow_add, show 2 + 2 = 4 from rfl, hb4]
  let ψ : QuaternionGroup 3 →* ZMGroup 3 4 2 :=
    QuaternionGroup.liftHom ha'6 hx'2 hconj'
  have hsurj : Function.Surjective ψ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← ZMGroup.closure_a_b 3 4 2, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · refine ⟨QuaternionGroup.a 1 * (QuaternionGroup.xa 0) ^ 2, ?_⟩
      simp only [map_mul, map_pow, ψ, QuaternionGroup.liftHom_a, QuaternionGroup.liftHom_xa]
      rw [show ((1 : ZMod (2 * 3)).cast : ℤ) = 1 from by decide,
        show ((0 : ZMod (2 * 3)).cast : ℤ) = 0 from by decide]
      dsimp only [a', x']
      rw [zpow_one, zpow_zero, mul_one, mul_assoc, ← pow_add, show 2 + 2 = 4 from rfl, hb4, mul_one]
    · exact ⟨QuaternionGroup.xa 0, QuaternionGroup.liftHom_xa ha'6 hx'2 hconj' 0⟩
  have _ : Finite (ZMGroup 3 4 2) := ZMGroup.validParams_3_4_2.finite
  let _ : Fintype (ZMGroup 3 4 2) := Fintype.ofFinite _
  have hcard : Fintype.card (QuaternionGroup 3) = Fintype.card (ZMGroup 3 4 2) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      QuaternionGroup.nat_card, ZMGroup.natCard_of_modEq (by decide) (by decide) (by decide)]
  have hbij : Function.Bijective ψ :=
    (Fintype.bijective_iff_surjective_and_card ψ).mpr ⟨hsurj, hcard⟩
  exact MulEquiv.ofBijective ψ hbij

/-- The ZM-group `ZMGroup 3 2 2` ($m = 3$, $d = 2$, $\alpha = 1$, $p = 3$, $\beta = 0$) has
dense solitary subgroups. -/
theorem hasDenseSolitarySubgroups_zmGroup_3_2_2 :
    HasDenseSolitarySubgroups (ZMGroup 3 2 2) :=
  ZMGroup.hasDenseSolitarySubgroups_of_prime_params (p := 3) (α := 1) (β := 0)
    ZMGroup.validParams_3_2_2 (by decide)
    (by rw [multOrder_3_2]; decide) (by decide : Nat.Prime 3)
    (by rw [multOrder_3_2]; decide) (Nat.zero_le 1)
    (by rw [multOrder_3_2]; decide)

/-- The symmetric group `Equiv.Perm (Fin 3)` ($S_3 \cong \mathrm{ZM}(3, 2, 2)$) has dense solitary
subgroups. -/
theorem hasDenseSolitarySubgroups_perm_fin_three :
    HasDenseSolitarySubgroups (Equiv.Perm (Fin 3)) :=
  (hasDenseSolitarySubgroups_iff_of_mulEquiv permFinThreeMulEquivZMGroup).mpr
    hasDenseSolitarySubgroups_zmGroup_3_2_2

/-- The ZM-group `ZMGroup 3 4 2` ($m = 3$, $d = 2$, $\alpha = 2$, $p = 3$, $\beta = 0$) has
dense solitary subgroups. -/
theorem hasDenseSolitarySubgroups_zmGroup_3_4_2 :
    HasDenseSolitarySubgroups (ZMGroup 3 4 2) :=
  ZMGroup.hasDenseSolitarySubgroups_of_prime_params (p := 3) (α := 2) (β := 0)
    ZMGroup.validParams_3_4_2 (by decide)
    (by rw [multOrder_3_2]; decide) (by decide : Nat.Prime 3)
    (by rw [multOrder_3_2]; decide) (Nat.zero_le 1)
    (by rw [multOrder_3_2]; decide)

/-- The dicyclic group `QuaternionGroup 3` ($\mathrm{Dic}_3 \cong \mathrm{ZM}(3, 4, 2)$) has
dense solitary subgroups. -/
theorem hasDenseSolitarySubgroups_quaternionGroup_three :
    HasDenseSolitarySubgroups (QuaternionGroup 3) :=
  (hasDenseSolitarySubgroups_iff_of_mulEquiv quaternionGroupThreeMulEquivZMGroup).mpr
    hasDenseSolitarySubgroups_zmGroup_3_4_2

/-- The order-$78$ ZM-group `ZMGroup 13 6 12` ($m = 13$, $d = 2$, $\alpha = 1$, $p = 3$,
$\beta = 1$) has dense solitary subgroups. -/
theorem hasDenseSolitarySubgroups_zmGroup_13_6_12 :
    HasDenseSolitarySubgroups (ZMGroup 13 6 12) :=
  ZMGroup.hasDenseSolitarySubgroups_of_prime_params (p := 3) (α := 1) (β := 1)
    ZMGroup.validParams_13_6_12 (by decide)
    (by rw [ZMGroup.multOrder_13_12]; decide) (by decide : Nat.Prime 3)
    (by rw [ZMGroup.multOrder_13_12]; decide) le_rfl
    (by rw [ZMGroup.multOrder_13_12]; decide)

/-- The order-$156$ ZM-group `ZMGroup 13 12 12` ($m = 13$, $d = 2$, $\alpha = 2$, $p = 3$,
$\beta = 1$) has dense solitary subgroups. -/
theorem hasDenseSolitarySubgroups_zmGroup_13_12_12 :
    HasDenseSolitarySubgroups (ZMGroup 13 12 12) :=
  ZMGroup.hasDenseSolitarySubgroups_of_prime_params (p := 3) (α := 2) (β := 1)
    ZMGroup.validParams_13_12_12 (by decide)
    (by rw [ZMGroup.multOrder_13_12]; decide) (by decide : Nat.Prime 3)
    (by rw [ZMGroup.multOrder_13_12]; decide) le_rfl
    (by rw [ZMGroup.multOrder_13_12]; decide)

/-- Joint non-vacuity witness on the genuine non-abelian group `ZMGroup 13 6 12` of order $78$:
it is finite, non-commutative, non-cyclic, satisfies `Group.IsZMGroup`, and has dense solitary
subgroups. -/
theorem nonvacuity_theorem_1_1_zmGroup_13_6_12 :
    Finite (ZMGroup 13 6 12) ∧
      Nat.card (ZMGroup 13 6 12) = 78 ∧
      ¬ IsMulCommutative (ZMGroup 13 6 12) ∧
      ¬ IsCyclic (ZMGroup 13 6 12) ∧
      Group.IsZMGroup (ZMGroup 13 6 12) ∧
      HasDenseSolitarySubgroups (ZMGroup 13 6 12) :=
  ⟨ZMGroup.validParams_13_6_12.finite,
    ZMGroup.natCard_of_modEq (by decide) (by decide) (by decide),
    ZMGroup.validParams_13_6_12.not_isMulCommutative,
    ZMGroup.validParams_13_6_12.not_isCyclic,
    ZMGroup.validParams_13_6_12.isZMGroup,
    hasDenseSolitarySubgroups_zmGroup_13_6_12⟩

end Papers.arxiv_2412_08782

end
