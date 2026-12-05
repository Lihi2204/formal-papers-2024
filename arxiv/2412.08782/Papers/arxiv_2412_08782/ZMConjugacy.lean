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

public import Papers.arxiv_2412_08782.ZMSubgroups

/-!
# Conjugacy, Isomorphism, Normality, and Canonical Subgroups in ZM-Groups

This module formalizes the Brandl–Cutolo–Rinauro conjugacy/order/isomorphism equivalence,
Tărnăuceanu's normality criterion $H_{(m_1, n_1, s)} \trianglelefteq \mathrm{ZM}(m, n, r) \iff
s = 0 \land m_1 \mid r^{n_1} - 1$, and canonical subgroup containment identities in
$\mathrm{ZM}(m, n, r)$ used in Section 2 (Lemma 2.2 and Theorem 1.1) of Marius Tărnăuceanu,
*Finite groups with dense solitary subgroups* (`arXiv:2412.08782v1`).

## Main declarations

* `Papers.arxiv_2412_08782.ZMGroup.conj_a_zpow_calhounSubgroup_zero`,
  `Papers.arxiv_2412_08782.ZMGroup.exists_conj_a_zpow_calhounSubgroup_zero`,
  `Papers.arxiv_2412_08782.ZMGroup.natCard_eq_iff_isConj`,
  `Papers.arxiv_2412_08782.ZMGroup.nonempty_mulEquiv_iff_isConj`,
  `Papers.arxiv_2412_08782.ZMGroup.forall_mulEquiv_eq_iff_normal`,
  `Papers.arxiv_2412_08782.ZMGroup.normal_calhounSubgroup_iff`:
  conjugacy, cardinality, isomorphism, and normality equivalences.
* `Papers.arxiv_2412_08782.ZMGroup.calhounSubgroup_one_one_zero`,
  `Papers.arxiv_2412_08782.ZMGroup.calhounSubgroup_one_self_zero`,
  `Papers.arxiv_2412_08782.ZMGroup.calhounSubgroup_self_zero`,
  `Papers.arxiv_2412_08782.ZMGroup.calhounSubgroup_self_multOrder_zero`,
  `Papers.arxiv_2412_08782.ZMGroup.zpowers_b_pow_le_iff`,
  `Papers.arxiv_2412_08782.ZMGroup.zpowers_a_le_calhounSubgroup_iff`,
  `Papers.arxiv_2412_08782.ZMGroup.calhounSubgroup_le_zpowers_b_pow_iff`,
  `Papers.arxiv_2412_08782.ZMGroup.zpowers_b_pow_le_calhounSubgroup_zero_iff`:
  canonical subgroup identities and containment criteria.

## Source correspondence

* `main.tex` (`arXiv:2412.08782v1`):
  * Section 2, lines 116–152: `ZMGroup.natCard_eq_iff_isConj`,
    `ZMGroup.nonempty_mulEquiv_iff_isConj`, `ZMGroup.forall_mulEquiv_eq_iff_normal`,
    `ZMGroup.normal_calhounSubgroup_iff`, and canonical subgroup containment identities.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_08782

open Subgroup
open scoped Pointwise

namespace ZMGroup

/-! ### 1. Conjugacy, Cardinality, Isomorphism, and Normality Equivalences -/

section ConjugacyAndNormality

private lemma a_zpow_mul_b_pow (m n r x : ℕ) (z : ℤ) :
    (a m n r) ^ z * (b m n r) ^ x =
      (b m n r) ^ x * (a m n r) ^ (z * ((r ^ x : ℕ) : ℤ)) := by
  cases z with
  | ofNat y =>
    rw [Int.ofNat_eq_natCast, ← Nat.cast_mul, zpow_natCast, zpow_natCast]
    exact a_pow_mul_b_pow m n r y x
  | negSucc y =>
    have hpos := a_pow_mul_b_pow m n r (y + 1) x
    have heq : (b m n r) ^ x * (a m n r) ^ (-(((y + 1 : ℕ) : ℤ) * ((r ^ x : ℕ) : ℤ))) =
        ((a m n r) ^ (y + 1))⁻¹ * (b m n r) ^ x := by
      apply mul_left_cancel (a := (a m n r) ^ (y + 1))
      calc (a m n r) ^ (y + 1) *
              ((b m n r) ^ x * (a m n r) ^ (-(((y + 1 : ℕ) : ℤ) * ((r ^ x : ℕ) : ℤ))))
          = ((a m n r) ^ (y + 1) * (b m n r) ^ x) *
              (a m n r) ^ (-(((y + 1 : ℕ) : ℤ) * ((r ^ x : ℕ) : ℤ))) := by rw [mul_assoc]
        _ = (b m n r) ^ x * ((a m n r) ^ ((y + 1) * r ^ x) *
              (a m n r) ^ (-(((y + 1 : ℕ) : ℤ) * ((r ^ x : ℕ) : ℤ)))) := by
            rw [hpos, mul_assoc]
        _ = (b m n r) ^ x := by
            rw [← zpow_natCast ((a m n r)) ((y + 1) * r ^ x), Nat.cast_mul, zpow_neg,
              mul_inv_cancel, mul_one]
        _ = (a m n r) ^ (y + 1) * (((a m n r) ^ (y + 1))⁻¹ * (b m n r) ^ x) := by group
    rw [Int.negSucc_eq, neg_mul, zpow_neg, ← Nat.cast_add_one, zpow_natCast]
    exact heq.symm

/-- Conjugating $H_{(m_1, n_1, 0)}$ by $a^z$ ($z \in \mathbb{Z}$) yields $H_{(m_1, n_1, s)}$
whenever $z (r^{n_1} - 1) \equiv s \pmod{m_1}$. -/
theorem conj_a_zpow_calhounSubgroup_zero {m n r m₁ n₁ s : ℕ} {z : ℤ}
    (hz : z * (((r ^ n₁ : ℕ) : ℤ) - 1) ≡ (s : ℤ) [ZMOD (m₁ : ℤ)]) :
    MulAut.conj ((a m n r) ^ z) • calhounSubgroup m n r m₁ n₁ 0 =
      calhounSubgroup m n r m₁ n₁ s := by
  obtain ⟨c, hc⟩ := hz.symm.dvd
  have hexp : z * (((r ^ n₁ : ℕ) : ℤ) - 1) = (s : ℤ) + (m₁ : ℤ) * c := by
    linear_combination hc
  have hconj_a : MulAut.conj ((a m n r) ^ z) ((a m n r) ^ m₁) = (a m n r) ^ m₁ := by
    rw [MulAut.conj_apply, ← zpow_natCast, ← zpow_add, ← zpow_sub, add_sub_cancel_left,
      zpow_natCast]
  have hconj_b : MulAut.conj ((a m n r) ^ z) (alpha m n r n₁ 0) =
      alpha m n r n₁ s * ((a m n r) ^ m₁) ^ c := by
    rw [MulAut.conj_apply, alpha_def, pow_zero, mul_one, a_zpow_mul_b_pow, mul_assoc,
      ← zpow_neg, ← zpow_add]
    have hlin : z * ((r ^ n₁ : ℕ) : ℤ) + -z = z * (((r ^ n₁ : ℕ) : ℤ) - 1) := by ring
    rw [hlin, hexp, zpow_add, zpow_natCast, zpow_mul, zpow_natCast, alpha_def, mul_assoc]
  rw [calhounSubgroup_def, calhounSubgroup_def, Subgroup.smul_closure]
  have himg : MulAut.conj ((a m n r) ^ z) • ({(a m n r) ^ m₁, alpha m n r n₁ 0} :
        Set (ZMGroup m n r)) =
      {(a m n r) ^ m₁, alpha m n r n₁ s * ((a m n r) ^ m₁) ^ c} := by
    ext x
    simp only [Set.mem_smul_set, Set.mem_insert_iff, Set.mem_singleton_iff, MulAut.smul_def]
    constructor
    · rintro ⟨y, (rfl | rfl), rfl⟩
      · exact Or.inl hconj_a
      · exact Or.inr hconj_b
    · rintro (rfl | rfl)
      · exact ⟨(a m n r) ^ m₁, Or.inl rfl, hconj_a⟩
      · exact ⟨alpha m n r n₁ 0, Or.inr rfl, hconj_b⟩
  rw [himg]
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
  · rintro g (rfl | rfl)
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · exact mul_mem
        (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) c)
  · rintro g (rfl | rfl)
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · have h1 : alpha m n r n₁ s * ((a m n r) ^ m₁) ^ c ∈
          Subgroup.closure {(a m n r) ^ m₁, alpha m n r n₁ s * ((a m n r) ^ m₁) ^ c} :=
        Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have h2 : (((a m n r) ^ m₁) ^ c)⁻¹ ∈
          Subgroup.closure {(a m n r) ^ m₁, alpha m n r n₁ s * ((a m n r) ^ m₁) ^ c} :=
        inv_mem (zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) c)
      simpa [mul_assoc] using mul_mem h1 h2

/-- Under `ValidParams m n r`, for every `(m₁, n₁, s) ∈ calhounSet m n r` there exists `z : ℤ`
such that conjugating $H_{(m_1, n_1, 0)}$ by $a^z$ gives $H_{(m_1, n_1, s)}$. -/
theorem exists_conj_a_zpow_calhounSubgroup_zero {m n r m₁ n₁ s : ℕ} (h : ValidParams m n r)
    (ht : (m₁, n₁, s) ∈ calhounSet m n r) :
    ∃ z : ℤ,
      MulAut.conj ((a m n r) ^ z) • calhounSubgroup m n r m₁ n₁ 0 =
        calhounSubgroup m n r m₁ n₁ s := by
  obtain ⟨_, hn₁, _, hugcd⟩ := (mem_calhounSet_iff_gcd_dvd h).mp ht
  obtain ⟨w, rfl⟩ := hugcd
  let B : ℕ := r ^ n₁ - 1
  let u : ℕ := Nat.gcd m₁ B
  have hbez := Nat.gcd_eq_gcd_ab m₁ B
  let z : ℤ := Nat.gcdB m₁ B * (w : ℤ)
  have hrn₁_ge : 1 ≤ r ^ n₁ := Nat.one_le_pow _ _ h.2.2.1
  have hB_cast : (B : ℤ) = ((r ^ n₁ : ℕ) : ℤ) - 1 := by
    dsimp only [B]
    rw [Nat.cast_sub hrn₁_ge, Nat.cast_one]
  refine ⟨z, conj_a_zpow_calhounSubgroup_zero ?_⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨Nat.gcdA m₁ B * (w : ℤ), ?_⟩
  rw [← hB_cast]
  change ((u * w : ℕ) : ℤ) - (Nat.gcdB m₁ B * (w : ℤ)) * (B : ℤ) =
    (m₁ : ℤ) * (Nat.gcdA m₁ B * (w : ℤ))
  rw [Nat.cast_mul]
  change (u : ℤ) * (w : ℤ) - (Nat.gcdB m₁ B * (w : ℤ)) * (B : ℤ) =
    (m₁ : ℤ) * (Nat.gcdA m₁ B * (w : ℤ))
  linear_combination (w : ℤ) * hbez

private lemma isConj_coe_set_iff_exists_conj_smul {G : Type*} [Group G] (H K : Subgroup G) :
    IsConj (H : Set G) (K : Set G) ↔ ∃ g : G, MulAut.conj g • H = K := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨g, hg⟩ := Set.isUnit_iff_singleton.mp c.isUnit
    have hmul : ({g} : Set G) * (H : Set G) = (K : Set G) * {g} := by
      simpa [SemiconjBy, hg] using hc
    refine ⟨g, le_antisymm ?_ ?_⟩
    · rintro _ ⟨x, hxH, rfl⟩
      have hxg : (MulAut.conj g x) * g ∈ ({g} : Set G) * (H : Set G) := by
        rw [MulAut.conj_apply, inv_mul_cancel_right]
        exact Set.mul_mem_mul (Set.mem_singleton g) hxH
      rw [hmul] at hxg
      obtain ⟨k, hkK, v, hv, hkv⟩ := Set.mem_mul.mp hxg
      rw [Set.mem_singleton_iff.mp hv] at hkv
      exact (mul_right_cancel hkv) ▸ hkK
    · intro k hkK
      have hkg : k * g ∈ ({g} : Set G) * (H : Set G) := by
        rw [hmul]
        exact Set.mul_mem_mul hkK (Set.mem_singleton g)
      obtain ⟨u, hu, x, hxH, hux⟩ := Set.mem_mul.mp hkg
      rw [Set.mem_singleton_iff.mp hu] at hux
      refine ⟨x, hxH, ?_⟩
      change MulAut.conj g x = k
      rw [MulAut.conj_apply, hux, mul_inv_cancel_right]
  · rintro ⟨g, rfl⟩
    let c : (Set G)ˣ := (Set.isUnit_singleton g).unit
    have hc_val : (c : Set G) = {g} := IsUnit.unit_spec (Set.isUnit_singleton g)
    refine ⟨c, ?_⟩
    rw [SemiconjBy, hc_val]
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, h, hhH, rfl⟩ := Set.mem_mul.mp hx
      rw [Set.mem_singleton_iff.mp hu]
      have hmem : g * h * g⁻¹ ∈ (MulAut.conj g • H : Subgroup G) :=
        ⟨h, hhH, rfl⟩
      have heq : (g * h * g⁻¹) * g = g * h := inv_mul_cancel_right _ _
      exact heq ▸ Set.mul_mem_mul hmem (Set.mem_singleton g)
    · intro hx
      obtain ⟨w, hw, v, hv, rfl⟩ := Set.mem_mul.mp hx
      rw [Set.mem_singleton_iff.mp hv]
      obtain ⟨h, hhH, rfl⟩ := hw
      change (g * h * g⁻¹) * g ∈ ({g} : Set G) * (H : Set G)
      rw [inv_mul_cancel_right]
      exact Set.mul_mem_mul (Set.mem_singleton g) hhH

private lemma eq_params_of_natCard_calhounSubgroup_eq {m n r m₁ n₁ s₁ m₂ n₂ s₂ : ℕ}
    (h : ValidParams m n r) (ht₁ : (m₁, n₁, s₁) ∈ calhounSet m n r)
    (ht₂ : (m₂, n₂, s₂) ∈ calhounSet m n r)
    (hcard : Nat.card (calhounSubgroup m n r m₁ n₁ s₁) =
      Nat.card (calhounSubgroup m n r m₂ n₂ s₂)) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  obtain ⟨hm₁, hn₁, -, -⟩ := mem_calhounSet_iff.mp ht₁
  obtain ⟨hm₂, hn₂, -, -⟩ := mem_calhounSet_iff.mp ht₂
  dsimp only at hm₁ hn₁ hm₂ hn₂
  rw [natCard_calhounSubgroup h ht₁, natCard_calhounSubgroup h ht₂,
    div_mul_div_eq_mul_div_mul h.pos_m h.pos_n hm₁ hn₁,
    div_mul_div_eq_mul_div_mul h.pos_m h.pos_n hm₂ hn₂] at hcard
  have hqm₁_dvd : m / m₁ ∣ m := Nat.div_dvd_of_dvd hm₁
  have hqm₂_dvd : m / m₂ ∣ m := Nat.div_dvd_of_dvd hm₂
  have hqn₁_dvd : n / n₁ ∣ n := Nat.div_dvd_of_dvd hn₁
  have hqn₂_dvd : n / n₂ ∣ n := Nat.div_dvd_of_dvd hn₂
  have hcop₁₂ : (m / m₁).Coprime (n / n₂) :=
    (h.2.2.2.1.coprime_dvd_left hqm₁_dvd).coprime_dvd_right hqn₂_dvd
  have hcop₂₁ : (m / m₂).Coprime (n / n₁) :=
    (h.2.2.2.1.coprime_dvd_left hqm₂_dvd).coprime_dvd_right hqn₁_dvd
  have hqm_eq : m / m₁ = m / m₂ := Nat.dvd_antisymm
    (hcop₁₂.dvd_of_dvd_mul_right (hcard ▸ dvd_mul_right (m / m₁) (n / n₁)))
    (hcop₂₁.dvd_of_dvd_mul_right (hcard.symm ▸ dvd_mul_right (m / m₂) (n / n₂)))
  have hqm₁_pos : 0 < m / m₁ :=
    Nat.div_pos (Nat.le_of_dvd h.pos_m hm₁) (Nat.pos_of_dvd_of_pos hm₁ h.pos_m)
  have hm₁_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left hqm₁_pos <| by
    rw [Nat.div_mul_cancel hm₁, hqm_eq, Nat.div_mul_cancel hm₂]
  have hqn_eq : n / n₁ = n / n₂ :=
    Nat.eq_of_mul_eq_mul_left hqm₁_pos (by rwa [← hqm_eq] at hcard)
  have hqn₁_pos : 0 < n / n₁ :=
    Nat.div_pos (Nat.le_of_dvd h.pos_n hn₁) (Nat.pos_of_dvd_of_pos hn₁ h.pos_n)
  have hn₁_eq : n₁ = n₂ := Nat.eq_of_mul_eq_mul_left hqn₁_pos <| by
    rw [Nat.div_mul_cancel hn₁, hqn_eq, Nat.div_mul_cancel hn₂]
  exact ⟨hm₁_eq, hn₁_eq⟩

/-- **Subgroup order vs. conjugation equivalence** (Brandl–Cutolo–Rinauro 1995): under
`ValidParams m n r`, two subgroups `H` and `K` of `ZMGroup m n r` have the same cardinality if and
only if there exists `g : ZMGroup m n r` with `MulAut.conj g • H = K`. -/
theorem natCard_eq_iff_exists_conj_smul {m n r : ℕ} (h : ValidParams m n r)
    (H K : Subgroup (ZMGroup m n r)) :
    Nat.card H = Nat.card K ↔ ∃ g : ZMGroup m n r, MulAut.conj g • H = K := by
  constructor
  · intro hcard
    let t₁ := (calhounEquiv h).symm H
    let t₂ := (calhounEquiv h).symm K
    have hH : calhounSubgroup m n r t₁.1.1 t₁.1.2.1 t₁.1.2.2 = H :=
      (calhounEquiv_apply h t₁).symm.trans ((calhounEquiv h).apply_symm_apply H)
    have hK : calhounSubgroup m n r t₂.1.1 t₂.1.2.1 t₂.1.2.2 = K :=
      (calhounEquiv_apply h t₂).symm.trans ((calhounEquiv h).apply_symm_apply K)
    rw [← hH, ← hK] at hcard ⊢
    obtain ⟨hm_eq, hn_eq⟩ := eq_params_of_natCard_calhounSubgroup_eq h t₁.2 t₂.2 hcard
    have ht₂' : (t₁.1.1, t₁.1.2.1, t₂.1.2.2) ∈ calhounSet m n r := by
      rw [hm_eq, hn_eq]
      exact t₂.2
    obtain ⟨z₁, hz₁⟩ := exists_conj_a_zpow_calhounSubgroup_zero h t₁.2
    obtain ⟨z₂, hz₂⟩ := exists_conj_a_zpow_calhounSubgroup_zero h ht₂'
    refine ⟨(a m n r) ^ (z₂ - z₁), ?_⟩
    rw [hm_eq, hn_eq] at hz₂ ⊢
    rw [hm_eq, hn_eq] at hz₁
    rw [← hz₁, ← mul_smul, ← map_mul, ← zpow_add, sub_add_cancel, hz₂]
  · rintro ⟨g, rfl⟩
    exact Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) H).toEquiv

/-- **Subgroup order vs. `IsConj` equivalence**: under `ValidParams m n r`, two subgroups `H` and
`K` of `ZMGroup m n r` have the same cardinality if and only if they are conjugate (`IsConj` in
`Set (ZMGroup m n r)`). -/
theorem natCard_eq_iff_isConj {m n r : ℕ} (h : ValidParams m n r)
    (H K : Subgroup (ZMGroup m n r)) :
    Nat.card H = Nat.card K ↔
      IsConj (H : Set (ZMGroup m n r)) (K : Set (ZMGroup m n r)) :=
  (natCard_eq_iff_exists_conj_smul h H K).trans (isConj_coe_set_iff_exists_conj_smul H K).symm

/-- **Subgroup isomorphism vs. conjugation equivalence**: under `ValidParams m n r`, two subgroups
`H` and `K` of `ZMGroup m n r` are isomorphic if and only if there exists `g : ZMGroup m n r` with
`MulAut.conj g • H = K`. -/
theorem nonempty_mulEquiv_iff_exists_conj_smul {m n r : ℕ} (h : ValidParams m n r)
    (H K : Subgroup (ZMGroup m n r)) :
    Nonempty (H ≃* K) ↔ ∃ g : ZMGroup m n r, MulAut.conj g • H = K := by
  constructor
  · rintro ⟨e⟩
    exact (natCard_eq_iff_exists_conj_smul h H K).mp (Nat.card_congr e.toEquiv)
  · rintro ⟨g, rfl⟩
    exact ⟨Subgroup.equivSMul (MulAut.conj g) H⟩

/-- **Subgroup isomorphism vs. `IsConj` equivalence**: under `ValidParams m n r`, two subgroups
`H` and `K` of `ZMGroup m n r` are isomorphic if and only if they are conjugate (`IsConj` in
`Set (ZMGroup m n r)`). -/
theorem nonempty_mulEquiv_iff_isConj {m n r : ℕ} (h : ValidParams m n r)
    (H K : Subgroup (ZMGroup m n r)) :
    Nonempty (H ≃* K) ↔
      IsConj (H : Set (ZMGroup m n r)) (K : Set (ZMGroup m n r)) :=
  (nonempty_mulEquiv_iff_exists_conj_smul h H K).trans
    (isConj_coe_set_iff_exists_conj_smul H K).symm

/-- Under `ValidParams m n r`, a subgroup `H` of `ZMGroup m n r` is the unique isomorphic copy of
itself in `ZMGroup m n r` if and only if `H` is normal. -/
theorem forall_mulEquiv_eq_iff_normal {m n r : ℕ} (h : ValidParams m n r)
    (H : Subgroup (ZMGroup m n r)) :
    (∀ K : Subgroup (ZMGroup m n r), Nonempty (H ≃* K) → H = K) ↔ H.Normal := by
  constructor
  · intro hsol
    refine Subgroup.Normal.of_conjugate_fixed fun g ↦ ?_
    exact (hsol (MulAut.conj g • H) ⟨Subgroup.equivSMul (MulAut.conj g) H⟩).symm
  · intro hnorm K hHK
    obtain ⟨g, rfl⟩ := (nonempty_mulEquiv_iff_exists_conj_smul h H K).mp hHK
    exact (Subgroup.Normal.conj_smul_eq_self g H).symm

/-- **Normality criterion for subgroups of a ZM-group**: under `ValidParams m n r`, for
`(m₁, n₁, s) ∈ calhounSet m n r`,
$$H_{(m_1, n_1, s)} \trianglelefteq \mathrm{ZM}(m, n, r) \iff s = 0 \land m_1 \mid r^{n_1} - 1.$$ -/
theorem normal_calhounSubgroup_iff {m n r m₁ n₁ s : ℕ} (h : ValidParams m n r)
    (ht : (m₁, n₁, s) ∈ calhounSet m n r) :
    (calhounSubgroup m n r m₁ n₁ s).Normal ↔ s = 0 ∧ m₁ ∣ r ^ n₁ - 1 := by
  obtain ⟨hm₁, hn₁, hs_lt, -⟩ := mem_calhounSet_iff.mp ht
  dsimp only at hm₁ hn₁ hs_lt
  have hm₁_pos : 0 < m₁ := Nat.pos_of_dvd_of_pos hm₁ h.pos_m
  constructor
  · intro hnorm
    have ht₀ : (m₁, n₁, 0) ∈ calhounSet m n r := by
      simp [hm₁, hn₁, hm₁_pos]
    have hcard₀ : Nat.card (calhounSubgroup m n r m₁ n₁ s) =
        Nat.card (calhounSubgroup m n r m₁ n₁ 0) := by
      rw [natCard_calhounSubgroup h ht, natCard_calhounSubgroup h ht₀]
    obtain ⟨g₀, hg₀⟩ := (natCard_eq_iff_exists_conj_smul h _ _).mp hcard₀
    rw [Subgroup.Normal.conj_smul_eq_self g₀] at hg₀
    have hinj₀ := calhounSubgroup_injective h (a₁ := ⟨(m₁, n₁, s), ht⟩)
      (a₂ := ⟨(m₁, n₁, 0), ht₀⟩) hg₀
    have hs0 : s = 0 := congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.2) (congrArg Subtype.val hinj₀)
    refine ⟨hs0, ?_⟩
    let u := Nat.gcd m₁ (r ^ n₁ - 1)
    by_contra hndvd
    have hu_dvd_m₁ : u ∣ m₁ := Nat.gcd_dvd_left _ _
    have hu_pos : 0 < u := Nat.pos_of_dvd_of_pos hu_dvd_m₁ hm₁_pos
    have hu_lt : u < m₁ := lt_of_le_of_ne (Nat.le_of_dvd hm₁_pos hu_dvd_m₁) fun heq ↦
      hndvd (heq ▸ Nat.gcd_dvd_right m₁ (r ^ n₁ - 1))
    have htu : (m₁, n₁, u) ∈ calhounSet m n r :=
      (mem_calhounSet_iff_gcd_dvd h).mpr ⟨hm₁, hn₁, hu_lt, dvd_rfl⟩
    have hcardu : Nat.card (calhounSubgroup m n r m₁ n₁ s) =
        Nat.card (calhounSubgroup m n r m₁ n₁ u) := by
      rw [natCard_calhounSubgroup h ht, natCard_calhounSubgroup h htu]
    obtain ⟨gu, hgu⟩ := (natCard_eq_iff_exists_conj_smul h _ _).mp hcardu
    rw [Subgroup.Normal.conj_smul_eq_self gu] at hgu
    have hinju := calhounSubgroup_injective h (a₁ := ⟨(m₁, n₁, s), ht⟩)
      (a₂ := ⟨(m₁, n₁, u), htu⟩) hgu
    have hsu : s = u := congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.2) (congrArg Subtype.val hinju)
    omega
  · rintro ⟨rfl, hdvd⟩
    rw [← forall_mulEquiv_eq_iff_normal h]
    intro K ⟨e⟩
    let t := (calhounEquiv h).symm K
    have hK : calhounSubgroup m n r t.1.1 t.1.2.1 t.1.2.2 = K :=
      (calhounEquiv_apply h t).symm.trans ((calhounEquiv h).apply_symm_apply K)
    have hcard : Nat.card (calhounSubgroup m n r m₁ n₁ 0) =
        Nat.card (calhounSubgroup m n r t.1.1 t.1.2.1 t.1.2.2) := by
      rw [hK]
      exact Nat.card_congr e.toEquiv
    obtain ⟨hm_eq, hn_eq⟩ := eq_params_of_natCard_calhounSubgroup_eq h ht t.2 hcard
    have ht_gcd := (mem_calhounSet_iff_gcd_dvd h).mp t.2
    rw [← hm_eq, ← hn_eq, Nat.gcd_eq_left hdvd] at ht_gcd
    have hs₂0 : t.1.2.2 = 0 := Nat.eq_zero_of_dvd_of_lt ht_gcd.2.2.2 ht_gcd.2.2.1
    rw [← hK, ← hm_eq, ← hn_eq, hs₂0]

end ConjugacyAndNormality

/-! ### 2. Canonical Subgroup Identities and Cyclic-Power Containment -/

section CanonicalSubgroups

private lemma dvd_of_zsmul_natCast_zmod_eq {n d k : ℕ} {z : ℤ} (hd : d ∣ n)
    (hz : z • (d : ZMod n) = (k : ZMod n)) : d ∣ k := by
  have hint : (((z * (d : ℤ)) : ℤ) : ZMod n) = ((k : ℤ) : ZMod n) := by
    rw [zsmul_eq_mul] at hz; push_cast; linear_combination hz
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp hint
  obtain ⟨q, hq⟩ := hd
  exact Int.natCast_dvd_natCast.mp ⟨z + q * c, by
    have hq' : (n : ℤ) = (d : ℤ) * (q : ℤ) := by exact_mod_cast hq
    linear_combination hc + c * hq'⟩

/-- $H_{(1, 1, 0)}$ is the whole group `⊤ : Subgroup (ZMGroup m n r)`. -/
@[simp, grind =]
theorem calhounSubgroup_one_one_zero (m n r : ℕ) :
    calhounSubgroup m n r 1 1 0 = ⊤ := by
  simp [calhounSubgroup_def, alpha_def]

/-- $H_{(1, n, 0)}$ is the normal base cyclic subgroup `⟨a⟩`. -/
@[simp, grind =]
theorem calhounSubgroup_one_self_zero (m n r : ℕ) :
    calhounSubgroup m n r 1 n 0 = Subgroup.zpowers (a m n r) := by
  rw [calhounSubgroup_def, alpha_def, pow_one, b_pow_self, pow_zero, mul_one]
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.zpowers_le.mpr ?_)
  · rintro g (rfl | rfl)
    · exact Subgroup.mem_zpowers _
    · exact one_mem _
  · exact Subgroup.subset_closure (Set.mem_insert _ _)

/-- For any `n₁ : ℕ`, $H_{(m, n_1, 0)}$ is the cyclic subgroup `⟨b ^ n₁⟩`. -/
@[simp, grind =]
theorem calhounSubgroup_self_zero (m n r n₁ : ℕ) :
    calhounSubgroup m n r m n₁ 0 = Subgroup.zpowers ((b m n r) ^ n₁) := by
  rw [calhounSubgroup_def, alpha_def, a_pow_self, pow_zero, mul_one]
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.zpowers_le.mpr ?_)
  · rintro g (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _
  · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Under `ValidParams m n r`, $H_{(m, d, 0)}$ equals the center $Z(\mathrm{ZM}(m, n, r))$ where
$d = o_m(r)$. -/
theorem calhounSubgroup_self_multOrder_zero {m n r : ℕ} (h : ValidParams m n r) :
    calhounSubgroup m n r m (multOrder m r) 0 = Subgroup.center (ZMGroup m n r) := by
  rw [calhounSubgroup_self_zero, center_eq h]

/-- For divisors `n₁ ∣ n` and `n₂ ∣ n` (when `0 < m`, `0 < n`, and `r ^ n ≡ 1 [MOD m]`),
`⟨b ^ n₁⟩ ≤ ⟨b ^ n₂⟩ ↔ n₂ ∣ n₁`. -/
theorem zpowers_b_pow_le_iff {m n r n₁ n₂ : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) (hn₁ : n₁ ∣ n) (hn₂ : n₂ ∣ n) :
    Subgroup.zpowers ((b m n r) ^ n₁) ≤ Subgroup.zpowers ((b m n r) ^ n₂) ↔ n₂ ∣ n₁ := by
  have := finite_of_modEq hm hn hr
  constructor
  · intro hle
    have hdvd := Subgroup.card_dvd_of_le hle
    rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_pow, orderOf_pow,
      orderOf_b_of_modEq hm hn hr, Nat.gcd_eq_right hn₁, Nat.gcd_eq_right hn₂] at hdvd
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    have hmul : n * n₁ = n * (n₂ * k) := by
      calc n * n₁ = ((n / n₂) * n₂) * n₁ := by rw [Nat.div_mul_cancel hn₂]
        _ = (((n / n₁) * k) * n₂) * n₁ := by rw [hk]
        _ = ((n / n₁) * n₁) * (n₂ * k) := by ring
        _ = n * (n₂ * k) := by rw [Nat.div_mul_cancel hn₁]
    exact Nat.eq_of_mul_eq_mul_left hn hmul
  · rintro ⟨k, rfl⟩
    rw [Subgroup.zpowers_le, pow_mul]
    exact pow_mem (Subgroup.mem_zpowers _) k

/-- Under `ValidParams m n r`, for `(m₁, n₁, s) ∈ calhounSet m n r`,
`⟨a⟩ ≤ H_{(m₁, n₁, s)} ↔ m₁ = 1`. -/
theorem zpowers_a_le_calhounSubgroup_iff {m n r m₁ n₁ s : ℕ} (h : ValidParams m n r)
    (ht : (m₁, n₁, s) ∈ calhounSet m n r) :
    Subgroup.zpowers (a m n r) ≤ calhounSubgroup m n r m₁ n₁ s ↔ m₁ = 1 := by
  have := h.finite
  obtain ⟨hm₁, -, -, -⟩ := mem_calhounSet_iff.mp ht
  dsimp only at hm₁
  constructor
  · intro hle
    have hinf : calhounSubgroup m n r m₁ n₁ s ⊓ Subgroup.zpowers (a m n r) =
        Subgroup.zpowers (a m n r) := inf_eq_right.mpr hle
    rw [calhounSubgroup_inf_zpowers_a h ht] at hinf
    have hcard := congrArg (fun S : Subgroup (ZMGroup m n r) ↦ Nat.card S) hinf
    rw [Nat.card_zpowers, orderOf_pow, orderOf_a_of_modEq h.pos_m h.pos_n h.2.2.2.2.2,
      Nat.gcd_eq_right hm₁, natCard_zpowers_a h.pos_m h.pos_n h.2.2.2.2.2] at hcard
    have hmul : m * m₁ = m * 1 := by
      calc m * m₁ = (m / m₁) * m₁ := by rw [hcard]
        _ = m * 1 := by rw [Nat.div_mul_cancel hm₁, mul_one]
    exact Nat.eq_of_mul_eq_mul_left h.pos_m hmul
  · rintro rfl
    rw [calhounSubgroup_def, pow_one]
    exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Set.mem_insert _ _))

/-- Under `ValidParams m n r`, for `(m₁, n₁, s) ∈ calhounSet m n r` and `n₂ ∣ n`,
`H_{(m₁, n₁, s)} ≤ ⟨b ^ n₂⟩ ↔ m₁ = m ∧ n₂ ∣ n₁ ∧ s = 0`. -/
theorem calhounSubgroup_le_zpowers_b_pow_iff {m n r m₁ n₁ s n₂ : ℕ} (h : ValidParams m n r)
    (ht : (m₁, n₁, s) ∈ calhounSet m n r) (hn₂ : n₂ ∣ n) :
    calhounSubgroup m n r m₁ n₁ s ≤ Subgroup.zpowers ((b m n r) ^ n₂) ↔
      m₁ = m ∧ n₂ ∣ n₁ ∧ s = 0 := by
  obtain ⟨hm₁, hn₁, hs_lt, -⟩ := mem_calhounSet_iff.mp ht
  dsimp only at hm₁ hn₁ hs_lt
  have hsub_b : Subgroup.zpowers ((b m n r) ^ n₂) ≤ Subgroup.zpowers (b m n r) :=
    Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers _) n₂)
  constructor
  · intro hle
    have hinf_bot : calhounSubgroup m n r m₁ n₁ s ⊓ Subgroup.zpowers (a m n r) = ⊥ := by
      rw [eq_bot_iff]
      refine (inf_le_inf_right _ (hle.trans hsub_b)).trans ?_
      rw [inf_comm, zpowers_a_inf_zpowers_b h.pos_m h.pos_n h.2.2.2.2.2]
    rw [calhounSubgroup_inf_zpowers_a h ht, Subgroup.zpowers_eq_bot] at hinf_bot
    have hm_dvd_m₁ : m ∣ m₁ := by
      rw [← orderOf_a_of_modEq h.pos_m h.pos_n h.2.2.2.2.2]
      exact orderOf_dvd_of_pow_eq_one hinf_bot
    have hm₁_eq : m₁ = m := Nat.dvd_antisymm hm₁ hm_dvd_m₁
    have hα_mem : alpha m n r n₁ s ∈ Subgroup.zpowers ((b m n r) ^ n₂) :=
      hle (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hα_mem
    have hexp := congrArg (actExpHom m n r) hz
    rw [map_zpow, map_pow, actExpHom_b, actExpHom_alpha, ← ofAdd_nsmul, ← ofAdd_zsmul] at hexp
    have hzmod : (z • (n₂ : ZMod n)) = (n₁ : ZMod n) := by
      simpa [nsmul_eq_mul] using Multiplicative.ofAdd.injective hexp
    have hn₂_dvd_n₁ : n₂ ∣ n₁ := dvd_of_zsmul_natCast_zmod_eq hn₂ hzmod
    have has_mem_inf : (a m n r) ^ s ∈
        Subgroup.zpowers (a m n r) ⊓ Subgroup.zpowers (b m n r) :=
      ⟨pow_mem (Subgroup.mem_zpowers _) s, by
        simpa [alpha_def, mul_assoc] using mul_mem
          (inv_mem (pow_mem (Subgroup.mem_zpowers (b m n r)) n₁)) (hsub_b hα_mem)⟩
    rw [zpowers_a_inf_zpowers_b h.pos_m h.pos_n h.2.2.2.2.2, Subgroup.mem_bot] at has_mem_inf
    have hm_dvd_s : m ∣ s := by
      rw [← orderOf_a_of_modEq h.pos_m h.pos_n h.2.2.2.2.2]
      exact orderOf_dvd_of_pow_eq_one has_mem_inf
    exact ⟨hm₁_eq, hn₂_dvd_n₁, Nat.eq_zero_of_dvd_of_lt hm_dvd_s (hm₁_eq ▸ hs_lt)⟩
  · rintro ⟨rfl, hdvd, rfl⟩
    rw [calhounSubgroup_self_zero]
    exact (zpowers_b_pow_le_iff h.pos_m h.pos_n h.2.2.2.2.2 hn₁ hn₂).mpr hdvd

/-- Whenever `n₁ ∣ n`, `⟨b ^ n₂⟩ ≤ H_{(m₁, n₁, 0)} ↔ n₁ ∣ n₂` for all `m, r, m₁, n₂ : ℕ`. -/
theorem zpowers_b_pow_le_calhounSubgroup_zero_iff {m n r m₁ n₁ n₂ : ℕ} (hn₁ : n₁ ∣ n) :
    Subgroup.zpowers ((b m n r) ^ n₂) ≤ calhounSubgroup m n r m₁ n₁ 0 ↔ n₁ ∣ n₂ := by
  constructor
  · intro hle
    have hexp : actExpHom m n r ((b m n r) ^ n₂) ∈
        (calhounSubgroup m n r m₁ n₁ 0).map (actExpHom m n r) :=
      Subgroup.mem_map_of_mem _ (hle (Subgroup.mem_zpowers _))
    rw [map_actExpHom_calhounSubgroup, map_pow, actExpHom_b, ← ofAdd_nsmul, nsmul_eq_mul,
      mul_one] at hexp
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hexp
    exact dvd_of_zsmul_natCast_zmod_eq hn₁
      (Multiplicative.ofAdd.injective (by simpa [← ofAdd_zsmul] using hz))
  · rintro ⟨k, rfl⟩
    rw [Subgroup.zpowers_le, pow_mul]
    have hα : alpha m n r n₁ 0 ∈ calhounSubgroup m n r m₁ n₁ 0 :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact pow_mem (by simpa [alpha_def] using hα) k

end CanonicalSubgroups

end ZMGroup

end Papers.arxiv_2412_08782

end
