module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Costantino Delizia, Mikel E. Garciarena,
   Marialaura Noce, "On verbal subgroups of the group of automorphisms of regular rooted trees",
   arXiv:2402.08501, https://arxiv.org/abs/2402.08501. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2402_08501.WreathCalculus

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.IntervalCases

/-!
# Finite Symmetric and Alternating Group Prerequisites

This module establishes the finite permutation group prerequisites used in the formalization of
Delizia, Garciarena, and Noce (*On verbal subgroups of the group of automorphisms of regular
rooted trees*, `arXiv:2402.08501`):

1. **Center of $\mathrm{Sym}(d)$**: for $3 \le d$, `Subgroup.center (Equiv.Perm (Fin d)) = ⊥`,
   and for any $\sigma \neq 1$, there exists $\tau$ with $\sigma \cdot \sigma^\tau \neq 1$.
2. **Normal closure in $\mathrm{Alt}(d)$**: for $d \neq 4$, the normal closure in
   $\mathrm{Alt}(d)$ (and hence in $\mathrm{Sym}(d)$) of any nontrivial even permutation contains
   $\mathrm{Alt}(d)$.
3. **$2$-part of $\exp(\mathrm{Alt}(d))$**: for odd $d \ge 3$ with $2^k < d < 2^{k+1}$, the
   $2$-part of $\mathrm{Monoid.exponent}\;(\mathrm{alternatingGroup}\;(\mathrm{Fin}\;d))$ is
   $2^{k-1}$ when $d = 2^k + 1$ and $2^k$ when $d \ge 2^k + 2$.

## Main declarations

- `Papers.arxiv_2402_08501.perm_center_eq_bot_of_three_le`
- `Papers.arxiv_2402_08501.exists_mul_paperConj_ne_one_of_ne_one`
- `Papers.arxiv_2402_08501.alternatingGroup_normalClosure_eq_top`
- `Papers.arxiv_2402_08501.alternatingGroup_le_normalClosure_perm`
- `Papers.arxiv_2402_08501.two_part_exponent_alternatingGroup_odd`
- `Papers.arxiv_2402_08501.exists_two_pow_mul_odd_exponent_alternatingGroup`

## Source correspondence

- `survey.tex`:
  - Section 3 (Lemma 14): normal closure in $\mathrm{Alt}(d)$ for $d \neq 4$;
  - Section 4 (Proposition 15 and Lemma 17): trivial center of $\mathrm{Sym}(d)$ for $d \ge 3$
    and exact $2$-part of $\exp(\mathrm{Alt}(d))$ for odd $d \ge 3$.
-/

public section

namespace Papers.arxiv_2402_08501

/-! ### 1. Center of `Equiv.Perm (Fin d)` and Normal Closure in `alternatingGroup (Fin d)` -/

section CenterAndNormalClosure

/-- For `3 ≤ d`, the center of `Equiv.Perm (Fin d)` is trivial. -/
theorem perm_center_eq_bot_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    Subgroup.center (Equiv.Perm (Fin d)) = ⊥ := by
  rw [eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  ext a
  rw [Equiv.Perm.one_apply]
  obtain ⟨b, hab⟩ : ∃ b : Fin d, b ≠ a := by
    have : Nontrivial (Fin d) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    exact exists_ne a
  obtain ⟨c, hca, hcb⟩ : ∃ c : Fin d, c ≠ a ∧ c ≠ b := by
    by_cases ha0 : a = ⟨0, by omega⟩
    · by_cases hb1 : b = ⟨1, by omega⟩
      · exact ⟨⟨2, by omega⟩, by simp [ha0], by simp [hb1]⟩
      · exact ⟨⟨1, by omega⟩, by simp [ha0], fun h ↦ hb1 h.symm⟩
    · by_cases hb0 : b = ⟨0, by omega⟩
      · by_cases ha1 : a = ⟨1, by omega⟩
        · exact ⟨⟨2, by omega⟩, by simp [ha1], by simp [hb0]⟩
        · exact ⟨⟨1, by omega⟩, fun h ↦ ha1 h.symm, by simp [hb0]⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ ha0 h.symm, fun h ↦ hb0 h.symm⟩
  have hmem_pair : ∀ {y : Fin d}, y ≠ a → σ a = a ∨ σ a = y := fun {y} hya ↦ by
    have hcomm := Subgroup.mem_center_iff.mp hσ (Equiv.swap a y)
    have hfx : Equiv.swap a y (σ a) = σ y := by
      simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_left] using DFunLike.congr_fun hcomm a
    by_cases haa : σ a = a
    · exact Or.inl haa
    · by_cases hay : σ a = y
      · exact Or.inr hay
      · exfalso
        rw [Equiv.swap_apply_of_ne_of_ne haa hay] at hfx
        exact hya (σ.injective hfx).symm
  rcases hmem_pair hab with h1 | h1
  · exact congrArg Fin.val h1
  · rcases hmem_pair hca with h2 | h2
    · exact congrArg Fin.val h2
    · exfalso; exact hcb (h2.symm.trans h1)

/-- For `3 ≤ d` and `σ ≠ 1` in `Equiv.Perm (Fin d)`, some conjugate `paperConj σ τ` satisfies
`σ * paperConj σ τ ≠ 1`. -/
theorem exists_mul_paperConj_ne_one_of_ne_one {d : ℕ} (hd : 3 ≤ d)
    {σ : Equiv.Perm (Fin d)} (hσ : σ ≠ 1) :
    ∃ τ : Equiv.Perm (Fin d), σ * paperConj σ τ ≠ 1 := by
  by_cases hsq : σ * σ = 1
  · have hnot : σ ∉ Subgroup.center (Equiv.Perm (Fin d)) := by
      rw [perm_center_eq_bot_of_three_le hd, Subgroup.mem_bot]
      exact hσ
    rw [Subgroup.mem_center_iff, not_forall] at hnot
    obtain ⟨τ, hτ⟩ := hnot
    refine ⟨τ, fun heq ↦ hτ ?_⟩
    have hinv : σ⁻¹ = σ := inv_eq_of_mul_eq_one_left hsq
    have hconj : paperConj σ τ = σ := by
      calc
        paperConj σ τ = σ⁻¹ * (σ * paperConj σ τ) := by simp
        _ = σ⁻¹ := by rw [heq, mul_one]
        _ = σ := hinv
    rw [paperConj_def] at hconj
    calc
      τ * σ = τ * (τ⁻¹ * σ * τ) := by rw [hconj]
      _ = σ * τ := by simp [mul_assoc]
  · exact ⟨1, by simpa [paperConj_one_right] using hsq⟩

/-- Normal closure of any nontrivial element of `alternatingGroup (Fin d)` equals `⊤` when
`d ≠ 4`. -/
theorem alternatingGroup_normalClosure_eq_top {d : ℕ} (hd : d ≠ 4)
    {σ : alternatingGroup (Fin d)} (hσ : σ ≠ 1) :
    Subgroup.normalClosure ({σ} : Set (alternatingGroup (Fin d))) = ⊤ := by
  by_cases h5 : 5 ≤ d
  · have : IsSimpleGroup (alternatingGroup (Fin d)) :=
      alternatingGroup.isSimpleGroup (by simpa using h5)
    let N := Subgroup.normalClosure ({σ} : Set (alternatingGroup (Fin d)))
    rcases Subgroup.Normal.eq_bot_or_eq_top N with hbot | htop
    · exfalso
      exact hσ (Subgroup.mem_bot.mp (hbot ▸ Subgroup.subset_normalClosure rfl))
    · exact htop
  · have h4 : d ≤ 3 := by omega
    interval_cases d
    · exact False.elim (hσ (Subsingleton.elim _ _))
    · exact False.elim (hσ (Subsingleton.elim _ _))
    · have hbot : alternatingGroup (Fin 2) = ⊥ :=
        alternatingGroup.eq_bot_of_card_le_two (by simp)
      exact False.elim (hσ (Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ σ.2))))
    · have hcard : Nat.card (alternatingGroup (Fin 3)) = 3 := by
        rw [nat_card_alternatingGroup, Nat.card_fin]
        decide
      have hcy : Subgroup.zpowers σ = ⊤ := by
        refine Subgroup.eq_top_of_le_card _ ?_
        rw [hcard, Nat.card_zpowers]
        have hdvd : orderOf σ ∣ 3 := by
          have h := orderOf_dvd_natCard σ
          rwa [hcard] at h
        rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
        · exact False.elim (hσ (orderOf_eq_one_iff.mp h1))
        · exact h3.ge
      rw [eq_top_iff, ← hcy, Subgroup.zpowers_le]
      exact Subgroup.subset_normalClosure rfl

/-- When `d ≠ 4`, the normal closure in `Equiv.Perm (Fin d)` of any nontrivial even
permutation contains `alternatingGroup (Fin d)`. -/
theorem alternatingGroup_le_normalClosure_perm {d : ℕ} (hd : d ≠ 4)
    {σ : Equiv.Perm (Fin d)} (hσ_alt : σ ∈ alternatingGroup (Fin d)) (hσ : σ ≠ 1) :
    alternatingGroup (Fin d) ≤ Subgroup.normalClosure ({σ} : Set (Equiv.Perm (Fin d))) := by
  let σ₀ : alternatingGroup (Fin d) := ⟨σ, hσ_alt⟩
  have hσ₀ : σ₀ ≠ 1 := fun h ↦ hσ (congrArg Subtype.val h)
  have htop := alternatingGroup_normalClosure_eq_top hd hσ₀
  let N : Subgroup (Equiv.Perm (Fin d)) :=
    Subgroup.normalClosure ({σ} : Set (Equiv.Perm (Fin d)))
  have hle : Subgroup.normalClosure ({σ₀} : Set (alternatingGroup (Fin d))) ≤
      N.comap (alternatingGroup (Fin d)).subtype := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro τ rfl
    exact Subgroup.subset_normalClosure rfl
  rw [htop, top_le_iff] at hle
  intro x hx
  have hx' : (⟨x, hx⟩ : alternatingGroup (Fin d)) ∈
      N.comap (alternatingGroup (Fin d)).subtype := by
    rw [hle]
    exact Subgroup.mem_top _
  exact hx'

end CenterAndNormalClosure

/-! ### 2. Exact 2-Part of `Monoid.exponent (alternatingGroup (Fin d))` for Odd `d ≥ 3` -/

section AlternatingExponent

private lemma two_pow_dvd_lcm_iff {a b m : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    2 ^ m ∣ Nat.lcm a b ↔ 2 ^ m ∣ a ∨ 2 ^ m ∣ b := by
  constructor
  · intro h
    obtain ⟨r₁, u₁, hu₁, rfl⟩ := Nat.exists_eq_two_pow_mul_odd ha
    obtain ⟨r₂, u₂, hu₂, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hb
    have hdvd_prod : Nat.lcm (2 ^ r₁ * u₁) (2 ^ r₂ * u₂) ∣ 2 ^ max r₁ r₂ * (u₁ * u₂) := by
      refine Nat.lcm_dvd ?_ ?_
      · exact mul_dvd_mul (Nat.pow_dvd_pow 2 (le_max_left r₁ r₂)) (dvd_mul_right u₁ u₂)
      · exact mul_dvd_mul (Nat.pow_dvd_pow 2 (le_max_right r₁ r₂)) (dvd_mul_left u₂ u₁)
    have hpow : 2 ^ m ∣ 2 ^ max r₁ r₂ * (u₁ * u₂) := h.trans hdvd_prod
    have hcop : Nat.Coprime (2 ^ m) (u₁ * u₂) := by
      refine Nat.Coprime.pow_left m ?_
      exact (Nat.prime_two.coprime_iff_not_dvd).mpr (Odd.not_two_dvd_nat (hu₁.mul hu₂))
    have hm_le : m ≤ max r₁ r₂ :=
      (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp (hcop.dvd_of_dvd_mul_right hpow)
    rcases le_max_iff.mp hm_le with h1 | h2
    · exact Or.inl (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 h1) u₁)
    · exact Or.inr (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 h2) u₂)
  · rintro (h | h)
    · exact h.trans (Nat.dvd_lcm_left a b)
    · exact h.trans (Nat.dvd_lcm_right a b)

private lemma two_pow_dvd_multiset_lcm {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) {m : ℕ}
    (hm : 1 ≤ m) (hdvd : 2 ^ m ∣ s.lcm) :
    ∃ x ∈ s, 2 ^ m ∣ x := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.lcm_zero] at hdvd
    have : 2 ∣ 1 := (Nat.pow_dvd_pow 2 hm).trans (by simpa using hdvd)
    omega
  | @cons a t ih =>
    simp only [Multiset.lcm_cons] at hdvd
    have ha : a ≠ 0 := (hs a (Multiset.mem_cons_self a t)).ne'
    have ht_pos : ∀ x ∈ t, 0 < x := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    have ht_ne : t.lcm ≠ 0 := by
      intro h0
      have : 0 ∈ t := by
        rw [← Multiset.lcm_eq_zero_iff]
        exact h0
      exact (ht_pos 0 this).ne' rfl
    rcases (two_pow_dvd_lcm_iff ha ht_ne).mp hdvd with h1 | h2
    · exact ⟨a, Multiset.mem_cons_self a t, h1⟩
    · obtain ⟨x, hx, hxd⟩ := ih ht_pos h2
      exact ⟨x, Multiset.mem_cons_of_mem hx, hxd⟩

private lemma two_pow_dvd_exponent_iff {G : Type*} [Group G] [Finite G] {m : ℕ} (hm : 1 ≤ m) :
    2 ^ m ∣ Monoid.exponent G ↔ ∃ g : G, 2 ^ m ∣ orderOf g := by
  constructor
  · intro hdvd
    have he_ne : Monoid.exponent G ≠ 0 := Monoid.exponent_ne_zero_of_finite
    obtain ⟨v, o, ho, he⟩ := Nat.exists_eq_two_pow_mul_odd he_ne
    have hmv : m ≤ v := by
      have hcop : Nat.Coprime (2 ^ m) o :=
        Nat.Coprime.pow_left m ((Nat.prime_two.coprime_iff_not_dvd).mpr ho.not_two_dvd_nat)
      have hpow : 2 ^ m ∣ 2 ^ v := hcop.dvd_of_dvd_mul_right (he ▸ hdvd)
      exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hpow
    by_contra hno
    push Not at hno
    have hall : ∀ g : G, orderOf g ∣ 2 ^ (v - 1) * o := by
      intro g
      have hge : orderOf g ∣ 2 ^ v * o := he ▸ Monoid.order_dvd_exponent g
      have hgne : orderOf g ≠ 0 := by
        intro h0; rw [h0, zero_dvd_iff] at hge; omega
      obtain ⟨r, u, hu, hgu⟩ := Nat.exists_eq_two_pow_mul_odd hgne
      have hr_lt : r < m := by
        by_contra hle
        exact hno g (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) u |> (hgu ▸ ·))
      have hcop : Nat.Coprime u (2 ^ v) :=
        (Nat.prime_two.coprime_iff_not_dvd).mpr hu.not_two_dvd_nat |>.symm.pow_right v
      have huo : u ∣ o :=
        hcop.dvd_of_dvd_mul_left (dvd_trans (hgu ▸ dvd_mul_left u (2 ^ r)) hge)
      rw [hgu]
      exact mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) huo
    have hdvd_half : Monoid.exponent G ∣ 2 ^ (v - 1) * o :=
      Monoid.exponent_dvd.mpr hall
    have hle : 2 ^ v * o ≤ 2 ^ (v - 1) * o :=
      Nat.le_of_dvd (mul_pos (pow_pos (by decide) _) ho.pos) (he ▸ hdvd_half)
    have hp_lt : 2 ^ (v - 1) < 2 ^ v := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    nlinarith [ho.pos]
  · rintro ⟨g, hg⟩
    exact hg.trans (Monoid.order_dvd_exponent g)

private lemma perm_fin_disjoint_cycle {d m : ℕ} (hm : 2 ≤ m)
    (P : Fin d → Prop) [DecidablePred P] (e : Fin m ≃ Subtype P) :
    let c : Equiv.Perm (Fin d) := (finRotate m).extendDomain e
    c.IsCycle ∧ c.cycleType = {m} ∧ c.support ⊆ Finset.univ.filter P := by
  intro c
  refine ⟨(isCycle_finRotate_of_le hm).extendDomain e, ?_, ?_⟩
  · rw [Equiv.Perm.cycleType_extendDomain, cycleType_finRotate_of_le hm]
  · intro x hx
    rw [Equiv.Perm.support_extend_domain, Finset.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    simp [Finset.mem_filter, (e i).2]

/-- Exact $2$-part of `Monoid.exponent (alternatingGroup (Fin d))` for `3 ≤ d` given
`2 ^ k < d < 2 ^ (k + 1)`. -/
theorem two_part_exponent_alternatingGroup_odd {d k : ℕ} (hd : 3 ≤ d)
    (hk_lo : 2 ^ k < d) (hk_hi : d < 2 ^ (k + 1)) :
    (d = 2 ^ k + 1 →
      ∃ o : ℕ, Odd o ∧ Monoid.exponent (alternatingGroup (Fin d)) = 2 ^ (k - 1) * o) ∧
    (2 ^ k + 2 ≤ d →
      ∃ o : ℕ, Odd o ∧ Monoid.exponent (alternatingGroup (Fin d)) = 2 ^ k * o) := by
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    omega
  let e := Monoid.exponent (alternatingGroup (Fin d))
  have he_ne : e ≠ 0 := Monoid.exponent_ne_zero_of_finite
  obtain ⟨v, o, ho, he_eq⟩ := Nat.exists_eq_two_pow_mul_odd he_ne
  have hv_le_k : v ≤ k := by
    by_contra hgt
    have hk1_le : k + 1 ≤ v := by omega
    have hpow : 2 ^ (k + 1) ∣ e := by
      rw [he_eq]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hk1_le) o
    obtain ⟨g, hg⟩ := (two_pow_dvd_exponent_iff (by omega : 1 ≤ k + 1)).mp hpow
    rw [← Subgroup.orderOf_coe, ← Equiv.Perm.lcm_cycleType] at hg
    obtain ⟨c, hc_mem, hc_dvd⟩ := two_pow_dvd_multiset_lcm
      (fun x hx ↦ lt_of_lt_of_le (by decide : 0 < 2) (Equiv.Perm.two_le_of_mem_cycleType hx))
      (by omega : 1 ≤ k + 1) hg
    have hc_pos : 0 < c := lt_of_lt_of_le (by decide) (Equiv.Perm.two_le_of_mem_cycleType hc_mem)
    have hc_le : 2 ^ (k + 1) ≤ c := Nat.le_of_dvd hc_pos hc_dvd
    have hc_le_d : c ≤ d :=
      (Equiv.Perm.le_card_support_of_mem_cycleType hc_mem).trans
        (by simpa using g.1.support.card_le_univ)
    omega
  constructor
  · intro hd_eq
    have hv_le : v ≤ k - 1 := by
      by_contra hgt
      have hv_eq : v = k := by omega
      have hpow : 2 ^ k ∣ e := by
        rw [he_eq, hv_eq]
        exact dvd_mul_right _ o
      obtain ⟨g, hg⟩ := (two_pow_dvd_exponent_iff hk1).mp hpow
      rw [← Subgroup.orderOf_coe, ← Equiv.Perm.lcm_cycleType] at hg
      obtain ⟨c, hc_mem, hc_dvd⟩ := two_pow_dvd_multiset_lcm
        (fun x hx ↦ lt_of_lt_of_le (by decide : 0 < 2) (Equiv.Perm.two_le_of_mem_cycleType hx))
        hk1 hg
      have hc_pos : 0 < c :=
        lt_of_lt_of_le (by decide) (Equiv.Perm.two_le_of_mem_cycleType hc_mem)
      have hc_le : 2 ^ k ≤ c := Nat.le_of_dvd hc_pos hc_dvd
      have hc_le_d : c ≤ d :=
        (Equiv.Perm.le_card_support_of_mem_cycleType hc_mem).trans
          (by simpa using g.1.support.card_le_univ)
      obtain ⟨t, ht⟩ := hc_dvd
      have h2k_ge2 : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
      have ht1 : t = 1 := by nlinarith
      have hc_eq : c = 2 ^ k := by rw [ht, ht1, mul_one]
      have hctype : g.1.cycleType = {2 ^ k} :=
        Equiv.Perm.cycleType_of_card_le_mem_cycleType_add_two
          (by simp [hd_eq])
          (hc_eq ▸ hc_mem)
      have hsign : g.1.sign = -1 := by
        rw [Equiv.Perm.sign_of_cycleType, hctype]
        simp only [Multiset.sum_singleton, Multiset.card_singleton]
        have heven : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
        rw [pow_add, heven.neg_one_pow, pow_one, one_mul]
      have hg_sign : g.1.sign = 1 := Equiv.Perm.mem_alternatingGroup.mp g.2
      rw [hsign] at hg_sign
      exact absurd hg_sign (by decide)
    have hk_le : k - 1 ≤ v := by
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · omega
      · let m := 2 ^ (k - 1)
        have hm2 : 2 ≤ m := by
          calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2m_lt : 2 * m ≤ d := by
          have : 2 * m = 2 ^ k := by
            rw [mul_comm, ← pow_succ]
            congr 1; omega
          omega
        let P₁ : Fin d → Prop := fun x ↦ x.1 < m
        let P₂ : Fin d → Prop := fun x ↦ m ≤ x.1 ∧ x.1 < 2 * m
        let e₁ : Fin m ≃ Subtype P₁ :=
          { toFun := fun i ↦ ⟨⟨i.1, by omega⟩, by simp [P₁]⟩
            invFun := fun x ↦ ⟨x.1.1, x.2⟩
            left_inv := fun i ↦ Fin.ext rfl
            right_inv := fun x ↦ Subtype.ext (Fin.ext rfl) }
        let e₂ : Fin m ≃ Subtype P₂ :=
          { toFun := fun i ↦ ⟨⟨m + i.1, by omega⟩, by simp only [P₂]; omega⟩
            invFun := fun x ↦ ⟨x.1.1 - m, by have hx := x.2; simp only [P₂] at hx; omega⟩
            left_inv := fun i ↦ Fin.ext (by simp)
            right_inv := fun x ↦
              Subtype.ext (Fin.ext (by have hx := x.2; simp only [P₂] at hx; dsimp; omega)) }
        obtain ⟨hc₁_cyc, hc₁_ct, hc₁_supp⟩ := perm_fin_disjoint_cycle hm2 P₁ e₁
        obtain ⟨hc₂_cyc, hc₂_ct, hc₂_supp⟩ := perm_fin_disjoint_cycle hm2 P₂ e₂
        let c₁ := (finRotate m).extendDomain e₁
        let c₂ := (finRotate m).extendDomain e₂
        have hdisj : c₁.Disjoint c₂ := by
          rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_left]
          intro x hx₁ hx₂
          have h1 := (Finset.mem_filter.mp (hc₁_supp hx₁)).2
          have h2 := (Finset.mem_filter.mp (hc₂_supp hx₂)).2
          simp only [P₁, P₂] at h1 h2
          omega
        have hc₁_sign : c₁.sign = (-1 : ℤˣ) ^ (m + 1) := by
          rw [Equiv.Perm.sign_of_cycleType, hc₁_ct]
          simp
        have hc₂_sign : c₂.sign = (-1 : ℤˣ) ^ (m + 1) := by
          rw [Equiv.Perm.sign_of_cycleType, hc₂_ct]
          simp
        have hmem_alt : c₁ * c₂ ∈ alternatingGroup (Fin d) := by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul, hc₁_sign, hc₂_sign, ← pow_two,
            Int.units_sq]
        let g : alternatingGroup (Fin d) := ⟨c₁ * c₂, hmem_alt⟩
        have hord : orderOf g = m := by
          rw [← Subgroup.orderOf_coe, ← Equiv.Perm.lcm_cycleType, hdisj.cycleType_mul, hc₁_ct,
            hc₂_ct]
          simp
        have hmdvd : m ∣ e := hord ▸ Monoid.order_dvd_exponent g
        have hcop : Nat.Coprime (2 ^ (k - 1)) o :=
          Nat.Coprime.pow_left (k - 1)
            ((Nat.prime_two.coprime_iff_not_dvd).mpr ho.not_two_dvd_nat)
        have hpow : 2 ^ (k - 1) ∣ 2 ^ v := hcop.dvd_of_dvd_mul_right (he_eq ▸ hmdvd)
        exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hpow
    have hv_eq : v = k - 1 := le_antisymm hv_le hk_le
    exact ⟨o, ho, by change e = 2 ^ (k - 1) * o; rw [← hv_eq, he_eq]⟩
  · intro hd_ge
    have hk_le : k ≤ v := by
      let m := 2 ^ k
      have hm2 : 2 ≤ m := by
        calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
      let P₁ : Fin d → Prop := fun x ↦ x.1 < m
      let e₁ : Fin m ≃ Subtype P₁ :=
        { toFun := fun i ↦ ⟨⟨i.1, by omega⟩, by simp [P₁]⟩
          invFun := fun x ↦ ⟨x.1.1, x.2⟩
          left_inv := fun i ↦ Fin.ext rfl
          right_inv := fun x ↦ Subtype.ext (Fin.ext rfl) }
      obtain ⟨hc₁_cyc, hc₁_ct, hc₁_supp⟩ := perm_fin_disjoint_cycle hm2 P₁ e₁
      let c₁ := (finRotate m).extendDomain e₁
      let x₀ : Fin d := ⟨m, by omega⟩
      let x₁ : Fin d := ⟨m + 1, by omega⟩
      have hx₀₁ : x₀ ≠ x₁ := by simp [x₀, x₁, Fin.ext_iff]
      let c₂ : Equiv.Perm (Fin d) := Equiv.swap x₀ x₁
      have hdisj : c₁.Disjoint c₂ := by
        rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_left]
        intro x hx₁ hx₂
        have h1 := (Finset.mem_filter.mp (hc₁_supp hx₁)).2
        rw [Equiv.Perm.support_swap hx₀₁, Finset.mem_insert, Finset.mem_singleton] at hx₂
        simp only [P₁] at h1
        rcases hx₂ with rfl | rfl <;> (dsimp only [x₀, x₁] at h1; omega)
      have hc₁_sign : c₁.sign = -1 := by
        rw [Equiv.Perm.sign_of_cycleType, hc₁_ct]
        simp only [Multiset.sum_singleton, Multiset.card_singleton]
        have heven : Even m := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
        rw [pow_add, heven.neg_one_pow, pow_one, one_mul]
      have hc₂_sign : c₂.sign = -1 := Equiv.Perm.sign_swap hx₀₁
      have hmem_alt : c₁ * c₂ ∈ alternatingGroup (Fin d) := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, hc₁_sign, hc₂_sign]
        rfl
      let g : alternatingGroup (Fin d) := ⟨c₁ * c₂, hmem_alt⟩
      have hc₂_ct : c₂.cycleType = {2} := by
        rw [(Equiv.Perm.isCycle_swap hx₀₁).cycleType, Equiv.Perm.card_support_swap hx₀₁]
      have hord : orderOf g = m := by
        rw [← Subgroup.orderOf_coe, ← Equiv.Perm.lcm_cycleType, hdisj.cycleType_mul, hc₁_ct,
          hc₂_ct]
        have h2m : 2 ∣ m := dvd_pow_self 2 (by omega)
        rw [Multiset.singleton_add, Multiset.lcm_cons, Multiset.lcm_singleton, normalize_eq,
          lcm_eq_nat_lcm, Nat.lcm_eq_left h2m]
      have hmdvd : m ∣ e := hord ▸ Monoid.order_dvd_exponent g
      have hcop : Nat.Coprime (2 ^ k) o :=
        Nat.Coprime.pow_left k ((Nat.prime_two.coprime_iff_not_dvd).mpr ho.not_two_dvd_nat)
      have hpow : 2 ^ k ∣ 2 ^ v := hcop.dvd_of_dvd_mul_right (he_eq ▸ hmdvd)
      exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hpow
    have hv_eq : v = k := le_antisymm hv_le_k hk_le
    exact ⟨o, ho, by change e = 2 ^ k * o; rw [← hv_eq, he_eq]⟩

/-- Convenient wrapper for `two_part_exponent_alternatingGroup_odd` using `k := Nat.log 2 d`. -/
theorem exists_two_pow_mul_odd_exponent_alternatingGroup {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    let k := Nat.log 2 d
    1 ≤ k ∧ 2 ^ k < d ∧ d < 2 ^ (k + 1) ∧
      (d = 2 ^ k + 1 →
        ∃ o : ℕ, Odd o ∧ Monoid.exponent (alternatingGroup (Fin d)) = 2 ^ (k - 1) * o) ∧
      (2 ^ k + 2 ≤ d →
        (∃ s : ℕ, 2 ≤ s ∧ s ≤ 2 ^ k - 1 ∧ d = 2 ^ k + s) ∧
        ∃ o : ℕ, Odd o ∧ Monoid.exponent (alternatingGroup (Fin d)) = 2 ^ k * o) := by
  intro k
  have hk1 : 1 ≤ k := Nat.log_pos (by decide : 1 < 2) (by omega)
  have hk_le : 2 ^ k ≤ d := Nat.pow_log_le_self 2 (by omega)
  have hk_ne : 2 ^ k ≠ d := by
    intro heq
    have heven : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    rw [heq] at heven
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  have hk_lo : 2 ^ k < d := lt_of_le_of_ne hk_le hk_ne
  have hk_hi : d < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  have hmain := two_part_exponent_alternatingGroup_odd hd hk_lo hk_hi
  refine ⟨hk1, hk_lo, hk_hi, hmain.1, fun hd_ge ↦ ⟨?_, hmain.2 hd_ge⟩⟩
  refine ⟨d - 2 ^ k, by omega, ?_, by omega⟩
  have h2pow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
  omega

end AlternatingExponent

end Papers.arxiv_2402_08501
