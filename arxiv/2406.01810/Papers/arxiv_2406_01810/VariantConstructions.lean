module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Czesław Bagiński, Kamil Zabielski, "The
   Modular Isomorphism Problem – the alternative perspective on counterexamples",
   arXiv:2406.01810 (v1), https://arxiv.org/abs/2406.01810, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107826. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import PaperLib.GroupTheory.SpecificGroups.Semidihedral
public import Papers.arxiv_2406_01810.Presentations

import TauCeti.Data.ZMod.Two

/-!
# Variant Ambient Constructions Over Generalized Quaternion and Semidihedral $2$-Groups

We formalize Remark 6 (iii) (`\label{rem:last-remarkable}` (iii)) of Bagiński and Zabielski
(`arXiv:2406.01810v1`, lines 326–327): replacing the dihedral group $K = D_{2^{k+1}}$ in the
ambient product $P = K \times C_{2^n} \times C_{2^m}$ ($n > m \ge k \ge 3$) by either the
generalized quaternion group $Q_{2^{k+1}}$ (`QuaternionGroup (2 ^ (k - 1))`) or the semidihedral
group $SD_{2^{k+1}}$ (`SemidihedralGroup (k - 3)`) produces subgroups $G_Q, H_Q$ and
$G_{\mathrm{SD}}, H_{\mathrm{SD}}$ isomorphic to $G$ and $H$ respectively.

For $Q_{2^{k+1}}$:
* $t_Q = xa_0$ (order $4$, with $t_Q^2 = a_{2^{k-1}} \in Z(Q_{2^{k+1}})$ of order $2$) and
  $s_Q = xa_1$ (order $4$, with $s_Q^2 = a_{2^{k-1}}$) satisfy $t_Q^{-1} s_Q = a_1 = r_Q$ and
  $t_Q^{-1} r_Q t_Q = r_Q^{-1} = r_Q u_Q$ with $u_Q = a_{-2}$, where
  $t_Q^{-1} u_Q t_Q = u_Q^{-1}$ and $r_Q^{-1} u_Q r_Q = u_Q$.
* Setting $x_Q = (t_Q, c, 1)$, $y_Q = (s_Q, 1, d)$, and $z_Q = (r_Q, 1, d)$, we obtain
  $G_Q = \langle x_Q, y_Q \rangle \cong G$ via `nonempty_mulEquiv_groupG_of_twoGroup` and
  $H_Q = \langle x_Q, z_Q \rangle \cong H$ via `liftFromPresentedH`.

For $SD_{2^{k+1}}$ (`SemidihedralGroup (k - 3)`):
* Let $t_{\mathrm{SD}} = (0, 1)$ (order $2$) and $s_{\mathrm{SD}} = (1, 1)$ (order $4$, with
  $s_{\mathrm{SD}}^2 = (2^{k-1}, 0) \in Z(SD_{2^{k+1}})$), and
  $r_{\mathrm{SD}} = (1, 0)$ (order $2^k$, with $t_{\mathrm{SD}}^{-1} r_{\mathrm{SD}}
  t_{\mathrm{SD}} = r_{\mathrm{SD}} u_{\mathrm{SD}}$ where $u_{\mathrm{SD}} = (2^{k-1}-2, 0)$).
* Setting $x_{\mathrm{SD}} = (t_{\mathrm{SD}}, c, 1)$, $y_{\mathrm{SD}} = (s_{\mathrm{SD}}, 1, d)$,
  and $z_{\mathrm{SD}} = (r_{\mathrm{SD}}, 1, d)$, we obtain $G_{\mathrm{SD}} \cong G$ and
  $H_{\mathrm{SD}} \cong H$.

## Main declarations

* `Papers.«arxiv-2406.01810».quatT`, `Papers.«arxiv-2406.01810».quatS`,
  `Papers.«arxiv-2406.01810».quatR`, `Papers.«arxiv-2406.01810».quatGroupG`,
  `Papers.«arxiv-2406.01810».quatGroupH`,
  `Papers.«arxiv-2406.01810».nonempty_mulEquiv_quatGroupG_groupG`,
  `Papers.«arxiv-2406.01810».nonempty_mulEquiv_quatGroupH_groupH`: generalized quaternion
  realizations of $G$ and $H$.
* `Papers.«arxiv-2406.01810».sdT`, `Papers.«arxiv-2406.01810».sdS`,
  `Papers.«arxiv-2406.01810».sdR`, `Papers.«arxiv-2406.01810».sdGroupG`,
  `Papers.«arxiv-2406.01810».sdGroupH`,
  `Papers.«arxiv-2406.01810».nonempty_mulEquiv_sdGroupG_groupG`,
  `Papers.«arxiv-2406.01810».nonempty_mulEquiv_sdGroupH_groupH`: semidihedral realizations of
  $G$ and $H$.

## Source correspondence

* `main.tex` (`arXiv:2406.01810v1`):
  * `\label{rem:last-remarkable}` (part (iii)): `quatGroupG`, `quatGroupH`,
    `nonempty_mulEquiv_quatGroupG_groupG`, `nonempty_mulEquiv_quatGroupH_groupH`, `sdGroupG`,
    `sdGroupH`, `nonempty_mulEquiv_sdGroupG_groupG`, `nonempty_mulEquiv_sdGroupH_groupH`.

## Formalization notes

* None.
-/

public section

open Subgroup
open scoped commutatorElement

namespace Papers.arxiv_2406_01810

/-! ### 1. Shared Recognition Helpers for Variant Ambient Constructions -/

section VariantHelpers

private lemma bij_of_surj_of_card_le_var {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hsurj : Function.Surjective f) (hcard : Nat.card α ≤ Nat.card β) :
    Function.Bijective f := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  have hle : Fintype.card β ≤ Fintype.card α := Fintype.card_le_of_surjective f hsurj
  exact (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, le_antisymm hcard hle⟩

private lemma commutator_map_le_prod_bot {K₀ : Type*} [Group K₀] {n m : ℕ}
    (S : Subgroup (K₀ × C n × D m)) :
    (commutator ↥S).map S.subtype ≤ (commutator K₀).prod ⊥ := by
  rw [Subgroup.map_le_iff_le_comap, _root_.commutator_def, Subgroup.commutator_le]
  intro a _ b _
  rw [Subgroup.mem_comap, map_commutatorElement]
  refine ⟨Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), ?_⟩
  simp [commutatorElement_def]

private lemma disjoint_sq_commutator_of_variant {m n : ℕ}
    (hm2 : 2 ≤ m) (hnm : m < n)
    {K₀ : Type*} [Group K₀] {t₀ s₀ : K₀}
    (ht2_cent : t₀ ^ 2 ∈ Subgroup.center K₀)
    (ht4 : (t₀ ^ 2) ^ 2 = 1) (hs4 : (s₀ ^ 2) ^ 2 = 1)
    {S : Subgroup (K₀ × C n × D m)}
    (hx_mem : (t₀, cGen n, (1 : D m)) ∈ S) (hy_mem : (s₀, (1 : C n), dGen m) ∈ S) :
    Subgroup.closure ({(⟨(t₀, cGen n, 1), hx_mem⟩ : ↥S) ^ 2,
        (⟨(s₀, 1, dGen m), hy_mem⟩ : ↥S) ^ 2} : Set ↥S) ⊓ commutator ↥S = ⊥ := by
  let xS : ↥S := ⟨(t₀, cGen n, 1), hx_mem⟩
  let yS : ↥S := ⟨(s₀, 1, dGen m), hy_mem⟩
  rw [eq_bot_iff]
  intro g ⟨hsq, hcomm_mem⟩
  have hgCD : g.1.2.1 = 1 ∧ g.1.2.2 = 1 :=
    Prod.mk.inj ((commutator_map_le_prod_bot S) ⟨g, hcomm_mem, rfl⟩).2
  let u0 : K₀ × C n × D m := (t₀, cGen n, (1 : D m)) ^ 2
  let v0 : K₀ × C n × D m := (s₀, (1 : C n), dGen m) ^ 2
  have hcomm_uv : Commute u0 v0 := by
    refine prod3_ext ?_ (mul_comm _ _) (mul_comm _ _)
    exact (Subgroup.mem_center_iff.mp ht2_cent _).symm
  let f : Multiplicative (ℤ × ℤ) →* K₀ × C n × D m :=
    { toFun := fun p ↦ u0 ^ (Multiplicative.toAdd p).1 * v0 ^ (Multiplicative.toAdd p).2
      map_one' := by
        change u0 ^ (0 : ℤ) * v0 ^ (0 : ℤ) = 1
        rw [zpow_zero, zpow_zero, mul_one]
      map_mul' := fun p q ↦ by
        let p' := Multiplicative.toAdd p
        let q' := Multiplicative.toAdd q
        change u0 ^ (p'.1 + q'.1) * v0 ^ (p'.2 + q'.2) =
          (u0 ^ p'.1 * v0 ^ p'.2) * (u0 ^ q'.1 * v0 ^ q'.2)
        calc u0 ^ (p'.1 + q'.1) * v0 ^ (p'.2 + q'.2)
            = u0 ^ p'.1 * (u0 ^ q'.1 * v0 ^ p'.2) * v0 ^ q'.2 := by
              rw [zpow_add, zpow_add]; group
          _ = u0 ^ p'.1 * (v0 ^ p'.2 * u0 ^ q'.1) * v0 ^ q'.2 := by
              rw [((hcomm_uv.zpow_left q'.1).zpow_right p'.2).eq]
          _ = (u0 ^ p'.1 * v0 ^ p'.2) * (u0 ^ q'.1 * v0 ^ q'.2) := by group }
  have hle_range : Subgroup.closure ({xS ^ 2, yS ^ 2} : Set ↥S) ≤
      Subgroup.comap S.subtype f.range := by
    rw [Subgroup.closure_le]
    rintro w (rfl | rfl)
    · exact ⟨Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)), by simp [f, xS, u0]⟩
    · exact ⟨Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)), by simp [f, yS, v0]⟩
  obtain ⟨p, hij⟩ := hle_range hsq
  obtain ⟨⟨i, j⟩, rfl⟩ := Multiplicative.ofAdd.surjective p
  change u0 ^ i * v0 ^ j = g.1 at hij
  have hu0 : u0 = (t₀ ^ 2, cGen n ^ 2, (1 : D m)) := prod3_ext rfl rfl (one_pow 2)
  have hv0 : v0 = (s₀ ^ 2, (1 : C n), dGen m ^ 2) := prod3_ext rfl (one_pow 2) rfl
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  have hC1 : (cGen n ^ 2) ^ i = 1 := by
    have hc := congrArg (fun p : K₀ × C n × D m ↦ p.2.1) hij
    rw [hgCD.1] at hc
    simpa [hu0, hv0] using hc
  have hD1 : (dGen m ^ 2) ^ j = 1 := by
    have hd := congrArg (fun p : K₀ × C n × D m ↦ p.2.2) hij
    rw [hgCD.2] at hd
    simpa [hu0, hv0] using hd
  have hi_even : (2 : ℤ) ∣ i := by
    have hdiv : ((2 ^ (n - 1) : ℕ) : ℤ) ∣ i := by
      rw [← orderOf_cGen_sq hn1, orderOf_dvd_iff_zpow_eq_one]; exact hC1
    have h2dvd : 2 ∣ 2 ^ (n - 1) := dvd_pow_self 2 (by omega)
    exact dvd_trans (by exact_mod_cast h2dvd) hdiv
  have hj_even : (2 : ℤ) ∣ j := by
    have hdiv : ((2 ^ (m - 1) : ℕ) : ℤ) ∣ j := by
      rw [← orderOf_dGen_sq hm1, orderOf_dvd_iff_zpow_eq_one]; exact hD1
    have h2dvd : 2 ∣ 2 ^ (m - 1) := dvd_pow_self 2 (by omega)
    exact dvd_trans (by exact_mod_cast h2dvd) hdiv
  have hK1 : g.1.1 = 1 := by
    have hk_eq := congrArg (fun p : K₀ × C n × D m ↦ p.1) hij
    obtain ⟨qi, rfl⟩ := hi_even
    obtain ⟨qj, rfl⟩ := hj_even
    have hi1 : (t₀ ^ 2) ^ ((2 : ℤ) * qi) = 1 := by
      rw [zpow_mul, zpow_ofNat, ht4, one_zpow]
    have hj1 : (s₀ ^ 2) ^ ((2 : ℤ) * qj) = 1 := by
      rw [zpow_mul, zpow_ofNat, hs4, one_zpow]
    simpa [hu0, hv0, hi1, hj1] using hk_eq.symm
  exact Subgroup.mem_bot.mpr (Subtype.ext (prod3_ext hK1 hgCD.1 hgCD.2))

private lemma nonempty_mulEquiv_groupG_of_variant {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n)
    {K₀ : Type*} [Group K₀] (hK_card : Nat.card K₀ = 2 ^ (k + 1))
    {t₀ s₀ : K₀} (ht2_cent : t₀ ^ 2 ∈ Subgroup.center K₀)
    (hs2_cent : s₀ ^ 2 ∈ Subgroup.center K₀)
    (ht_ord_dvd : orderOf t₀ ∣ 2 ^ (k - 1)) (hs_ord_dvd : orderOf s₀ ∣ 2 ^ (k - 1))
    (hK_gen : Subgroup.closure ({t₀, s₀} : Set K₀) = ⊤)
    (hK_comm : Nat.card ↥(commutator K₀) = 2 ^ (k - 1))
    {S : Subgroup (K₀ × C n × D m)}
    (hS_eq : S = Subgroup.closure { (t₀, cGen n, (1 : D m)), (s₀, (1 : C n), dGen m) })
    (ht4 : (t₀ ^ 2) ^ 2 = 1) (hs4 : (s₀ ^ 2) ^ 2 = 1) :
    Nonempty (↥S ≃* ↥(groupG k m n)) := by
  have hx_mem : (t₀, cGen n, (1 : D m)) ∈ S := by
    rw [hS_eq]; exact Subgroup.subset_closure (by simp)
  have hy_mem : (s₀, (1 : C n), dGen m) ∈ S := by
    rw [hS_eq]; exact Subgroup.subset_closure (by simp)
  have hS_disj_comm :=
    disjoint_sq_commutator_of_variant (by omega) hnm ht2_cent ht4 hs4 hx_mem hy_mem
  let xS : ↥S := ⟨(t₀, cGen n, 1), hx_mem⟩
  let yS : ↥S := ⟨(s₀, 1, dGen m), hy_mem⟩
  have hS_gen : Subgroup.closure ({xS, yS} : Set ↥S) = ⊤ := by
    rw [← Subgroup.map_subtype_inj, Subgroup.map_top, Subgroup.range_subtype, MonoidHom.map_closure]
    simp only [Set.image_insert_eq, Set.image_singleton, Subgroup.coe_subtype]
    exact hS_eq.symm
  have hP2 : IsPGroup 2 (K₀ × C n × D m) := IsPGroup.of_card (n := (k + 1) + n + m) (by
    have hn0 : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
    have hm0 : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
    rw [Nat.card_prod, Nat.card_prod, hK_card, Nat.card_congr Multiplicative.toAdd,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_zmod]
    ring)
  have hS2 : IsPGroup 2 ↥S := hP2.to_subgroup S
  have hxS_ord : orderOf xS = 2 ^ n := by
    rw [← orderOf_injective S.subtype Subtype.coe_injective]
    change orderOf (t₀, cGen n, (1 : D m)) = 2 ^ n
    rw [Prod.orderOf, Prod.orderOf, orderOf_cGen, orderOf_one, Nat.lcm_one_right]
    exact Nat.lcm_eq_right (ht_ord_dvd.trans (pow_dvd_pow 2 (by omega)))
  have hyS_ord : orderOf yS = 2 ^ m := by
    rw [← orderOf_injective S.subtype Subtype.coe_injective]
    change orderOf (s₀, (1 : C n), dGen m) = 2 ^ m
    rw [Prod.orderOf, Prod.orderOf, orderOf_one, orderOf_dGen, Nat.lcm_one_left]
    exact Nat.lcm_eq_right (hs_ord_dvd.trans (pow_dvd_pow 2 (by omega)))
  have hxS2_cent : xS ^ 2 ∈ Subgroup.center ↥S := by
    rw [Subgroup.mem_center_iff]
    intro g
    apply Subtype.ext
    refine prod3_ext ?_ (mul_comm _ _) (mul_comm _ _)
    exact Subgroup.mem_center_iff.mp ht2_cent g.1.1
  have hyS2_cent : yS ^ 2 ∈ Subgroup.center ↥S := by
    rw [Subgroup.mem_center_iff]
    intro g
    apply Subtype.ext
    refine prod3_ext ?_ (mul_comm _ _) (mul_comm _ _)
    exact Subgroup.mem_center_iff.mp hs2_cent g.1.1
  have hS_comm : Nat.card ↥(commutator ↥S) = 2 ^ (k - 1) := by
    let πK : ↥S →* K₀ := (MonoidHom.fst K₀ (C n × D m)).comp S.subtype
    have hπK_surj : Function.Surjective πK := by
      rw [← MonoidHom.range_eq_top, eq_top_iff, ← hK_gen, Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact ⟨xS, rfl⟩
      · exact ⟨yS, rfl⟩
    have hmap : (commutator ↥S).map πK = commutator K₀ :=
      _root_.map_commutator_of_surjective hπK_surj
    have hsub_map : (commutator ↥S).map S.subtype ≤ (commutator K₀).prod ⊥ :=
      commutator_map_le_prod_bot S
    let πC : ↥(_root_.commutator ↥S) →* K₀ := πK.comp (_root_.commutator ↥S).subtype
    have hinj : Function.Injective πC := by
      rw [injective_iff_map_eq_one]
      rintro ⟨c, hc⟩ hc1
      apply Subtype.ext
      have hcK : c.1.1 = 1 := hc1
      have hc_mem : c.1 ∈ (commutator ↥S).map S.subtype := ⟨c, hc, rfl⟩
      have hc_prod := hsub_map hc_mem
      have hcCD : c.1.2 = 1 := hc_prod.2
      exact Subtype.ext (Prod.ext hcK hcCD)
    let eC : ↥(_root_.commutator ↥S) ≃ ↥(_root_.commutator K₀) :=
      Equiv.ofBijective (fun c ↦ ⟨πK c.1, hmap ▸ ⟨c.1, c.2, rfl⟩⟩)
        ⟨fun a b h ↦ hinj (congrArg Subtype.val h), fun ⟨k, hk⟩ ↦ by
          rw [← hmap] at hk
          obtain ⟨s, hs, rfl⟩ := hk
          exact ⟨⟨s, hs⟩, rfl⟩⟩
    rw [Nat.card_congr eC, hK_comm]
  have hdisj_sq : Subgroup.zpowers (xS ^ 2) ⊓ Subgroup.zpowers (yS ^ 2) = ⊥ := by
    rw [eq_bot_iff]
    intro g ⟨hgx, hgy⟩
    have hx_eq : ((xS ^ 2 : ↥S) : K₀ × C n × D m) = (t₀ ^ 2, cGen n ^ 2, (1 : D m)) := by
      change (t₀, cGen n, (1 : D m)) ^ 2 = _
      exact prod3_ext rfl rfl (by simp)
    have hy_eq : ((yS ^ 2 : ↥S) : K₀ × C n × D m) = (s₀ ^ 2, (1 : C n), dGen m ^ 2) := by
      change (s₀, (1 : C n), dGen m) ^ 2 = _
      exact prod3_ext rfl (by simp) rfl
    have hgc : g.1.2.1 = 1 := by
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hgy
      have hval := congrArg (fun z : ↥S ↦ z.1.2.1) hj
      have h1 : (yS ^ 2 : ↥S).1.2.1 = 1 := by rw [hy_eq]
      change ((yS ^ 2) ^ j : ↥S).1.2.1 = g.1.2.1 at hval
      have hpow : ((yS ^ 2) ^ j : ↥S).1.2.1 = ((yS ^ 2 : ↥S).1.2.1) ^ j := by
        rw [Subgroup.coe_zpow]; rfl
      rw [← hval, hpow, h1, one_zpow]
    have hgd : g.1.2.2 = 1 := by
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hgx
      have hval := congrArg (fun z : ↥S ↦ z.1.2.2) hi
      have h1 : (xS ^ 2 : ↥S).1.2.2 = 1 := by rw [hx_eq]
      change ((xS ^ 2) ^ i : ↥S).1.2.2 = g.1.2.2 at hval
      have hpow : ((xS ^ 2) ^ i : ↥S).1.2.2 = ((xS ^ 2 : ↥S).1.2.2) ^ i := by
        rw [Subgroup.coe_zpow]; rfl
      rw [← hval, hpow, h1, one_zpow]
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hgx
    have hic : cGen n ^ ((2 : ℤ) * i) = 1 := by
      have hval := congrArg (fun z : ↥S ↦ z.1.2.1) hi
      change ((xS ^ 2) ^ i : ↥S).1.2.1 = g.1.2.1 at hval
      have hpow : ((xS ^ 2) ^ i : ↥S).1.2.1 = ((xS ^ 2 : ↥S).1.2.1) ^ i := by
        rw [Subgroup.coe_zpow]; rfl
      rw [hpow, hx_eq, hgc] at hval
      rw [zpow_mul, zpow_ofNat]
      exact hval
    have hdvd_i : ((2 ^ n : ℕ) : ℤ) ∣ (2 : ℤ) * i := by
      rw [← orderOf_cGen n, orderOf_dvd_iff_zpow_eq_one]
      exact hic
    have hdvd_half : ((2 ^ (n - 1) : ℕ) : ℤ) ∣ i := by
      obtain ⟨q, hq⟩ := hdvd_i
      refine ⟨q, ?_⟩
      have hexp : ((2 ^ n : ℕ) : ℤ) = 2 * ((2 ^ (n - 1) : ℕ) : ℤ) := by
        have hnat : 2 ^ n = 2 * 2 ^ (n - 1) := by
          nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ, mul_comm]
        exact_mod_cast hnat
      rw [hexp, mul_assoc] at hq
      exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hq
    have hgK : g.1.1 = 1 := by
      have hval := congrArg (fun z : ↥S ↦ z.1.1) hi
      have hpow_k : (t₀ ^ 2) ^ i = 1 := by
        obtain ⟨q, hq⟩ := hdvd_half
        rw [hq, zpow_mul, zpow_natCast, ← pow_mul]
        have hdvd_t : orderOf t₀ ∣ 2 * 2 ^ (n - 1) :=
          ht_ord_dvd.trans (dvd_trans (pow_dvd_pow 2 (by omega)) (dvd_mul_left _ _))
        rw [orderOf_dvd_iff_pow_eq_one.mp hdvd_t, one_zpow]
      change ((xS ^ 2) ^ i : ↥S).1.1 = g.1.1 at hval
      have hpow : ((xS ^ 2) ^ i : ↥S).1.1 = ((xS ^ 2 : ↥S).1.1) ^ i := by
        rw [Subgroup.coe_zpow]; rfl
      rw [hpow, hx_eq] at hval
      exact hval.symm.trans hpow_k
    exact Subgroup.mem_bot.mpr (Subtype.ext (prod3_ext hgK hgc hgd))
  exact nonempty_mulEquiv_groupG_of_twoGroup hk hmk hnm hS2 hS_gen hxS_ord hyS_ord
    hxS2_cent hyS2_cent hS_comm hS_disj_comm hdisj_sq

private lemma nonempty_mulEquiv_groupH_of_variant {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n)
    {K₀ : Type*} [Group K₀] [Finite K₀] (hK_card : Nat.card K₀ = 2 ^ (k + 1))
    {t₀ r₀ u₀ : K₀} (hK_gen : Subgroup.closure ({t₀, r₀} : Set K₀) = ⊤)
    (ht_pow : t₀ ^ (2 ^ n) = 1) (hr_pow : r₀ ^ (2 ^ m) = 1) (hu_pow : u₀ ^ (2 ^ (k - 1)) = 1)
    (hconj_r : t₀⁻¹ * r₀ * t₀ = r₀ * u₀) (hconj_ut : t₀⁻¹ * u₀ * t₀ = u₀⁻¹)
    (hconj_ur : r₀⁻¹ * u₀ * r₀ = u₀)
    {S : Subgroup (K₀ × C n × D m)}
    (hS_eq : S = Subgroup.closure { (t₀, cGen n, (1 : D m)), (r₀, (1 : C n), dGen m) })
    (hc2_mem : ((1 : K₀), cGen n ^ 2, (1 : D m)) ∈ S)
    (hd2_mem : ((1 : K₀), (1 : C n), dGen m ^ 2) ∈ S) :
    Nonempty (↥S ≃* ↥(groupH k m n)) := by
  have hx_mem : (t₀, cGen n, (1 : D m)) ∈ S := by
    rw [hS_eq]; exact Subgroup.subset_closure (by simp)
  have hz_mem : (r₀, (1 : C n), dGen m) ∈ S := by
    rw [hS_eq]; exact Subgroup.subset_closure (by simp)
  let xS : ↥S := ⟨(t₀, cGen n, 1), hx_mem⟩
  let zS : ↥S := ⟨(r₀, 1, dGen m), hz_mem⟩
  have hu_mem : (u₀, (1 : C n), (1 : D m)) ∈ S := by
    have heq : (u₀, (1 : C n), (1 : D m)) =
        (r₀, (1 : C n), dGen m)⁻¹ * ((t₀, cGen n, (1 : D m))⁻¹ *
          (r₀, (1 : C n), dGen m) * (t₀, cGen n, (1 : D m))) := by
      refine prod3_ext ?_ (by simp) (by simp)
      change u₀ = r₀⁻¹ * (t₀⁻¹ * r₀ * t₀)
      rw [hconj_r]; group
    rw [heq]
    exact S.mul_mem (S.inv_mem hz_mem) (S.mul_mem (S.mul_mem (S.inv_mem hx_mem) hz_mem) hx_mem)
  let uS : ↥S := ⟨(u₀, 1, 1), hu_mem⟩
  have hxS_pow : xS ^ (2 ^ n) = 1 := by
    apply Subtype.ext
    refine prod3_ext ht_pow ?_ ?_
    · change cGen n ^ (2 ^ n) = 1
      exact orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq (orderOf_cGen n))
    · change (1 : D m) ^ (2 ^ n) = 1; exact one_pow _
  have hzS_pow : zS ^ (2 ^ m) = 1 := by
    apply Subtype.ext
    refine prod3_ext hr_pow ?_ ?_
    · change (1 : C n) ^ (2 ^ m) = 1; exact one_pow _
    · change dGen m ^ (2 ^ m) = 1
      exact orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq (orderOf_dGen m))
  have huS_pow : uS ^ (2 ^ (k - 1)) = 1 := by
    apply Subtype.ext
    refine prod3_ext hu_pow ?_ ?_
    · change (1 : C n) ^ (2 ^ (k - 1)) = 1; exact one_pow _
    · change (1 : D m) ^ (2 ^ (k - 1)) = 1; exact one_pow _
  have hzxS : xS⁻¹ * zS * xS = zS * uS := by
    apply Subtype.ext
    refine prod3_ext hconj_r (by simp [xS, zS, uS]) (by simp [xS, zS, uS])
  have huxS : xS⁻¹ * uS * xS = uS⁻¹ := by
    apply Subtype.ext
    refine prod3_ext hconj_ut (by simp [xS, uS]) (by simp [xS, uS])
  have huzS : zS⁻¹ * uS * zS = uS := by
    apply Subtype.ext
    refine prod3_ext hconj_ur (by simp [zS, uS]) (by simp [zS, uS])
  let φ : ↥(groupH k m n) →* ↥S :=
    liftFromPresentedH hk hmk hnm hxS_pow hzS_pow huS_pow hzxS huxS huzS
  have hS_gen : Subgroup.closure ({xS, zS} : Set ↥S) = ⊤ := by
    rw [← Subgroup.map_subtype_inj, Subgroup.map_top, Subgroup.range_subtype, MonoidHom.map_closure]
    simp only [Set.image_insert_eq, Set.image_singleton, Subgroup.coe_subtype]
    exact hS_eq.symm
  have hφ_surj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hS_gen, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact ⟨xH k m n, liftFromPresentedH_xH hk hmk hnm hxS_pow hzS_pow huS_pow hzxS huxS huzS⟩
    · exact ⟨zH k m n, liftFromPresentedH_zH hk hmk hnm hxS_pow hzS_pow huS_pow hzxS huxS huzS⟩
  let π₁ : ↥S →* K₀ := (MonoidHom.fst K₀ (C n × D m)).comp S.subtype
  have hπ₁_surj : Function.Surjective π₁ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hK_gen, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact ⟨xS, rfl⟩
    · exact ⟨zS, rfl⟩
  let c2S : ↥π₁.ker := ⟨⟨((1 : K₀), cGen n ^ 2, (1 : D m)), hc2_mem⟩, rfl⟩
  let d2S : ↥π₁.ker := ⟨⟨((1 : K₀), (1 : C n), dGen m ^ 2), hd2_mem⟩, rfl⟩
  let fK : ↥(Subgroup.zpowers c2S) × ↥(Subgroup.zpowers d2S) →* ↥π₁.ker :=
    { toFun := fun p ↦ p.1.1 * p.2.1
      map_one' := by simp
      map_mul' := fun p q ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hp : p.2.1.1.1.1 = 1 := p.2.1.2
        have hq : q.1.1.1.1.1 = 1 := q.1.1.2
        have h1 : p.2.1.1.1 * q.1.1.1.1 = q.1.1.1.1 * p.2.1.1.1 :=
          prod3_ext (by rw [Prod.fst_mul, Prod.fst_mul, hp, hq]) (mul_comm _ _) (mul_comm _ _)
        change (p.1.1.1.1 * q.1.1.1.1) * (p.2.1.1.1 * q.2.1.1.1) =
            (p.1.1.1.1 * p.2.1.1.1) * (q.1.1.1.1 * q.2.1.1.1)
        rw [mul_assoc p.1.1.1.1, ← mul_assoc q.1.1.1.1, ← h1, mul_assoc p.2.1.1.1, ← mul_assoc] }
  have hfK_inj : Function.Injective fK := by
    rw [injective_iff_map_eq_one]
    rintro ⟨⟨a, ⟨i, hi⟩⟩, ⟨b, ⟨j, hj⟩⟩⟩ hab
    have hval : a.1.1 * b.1.1 = 1 := congrArg (fun z : ↥π₁.ker ↦ z.1.1) hab
    have ha_eq : a.1.1 = ((1 : K₀), cGen n ^ ((2 : ℤ) * i), (1 : D m)) := by
      have ha' := congrArg (fun z : ↥π₁.ker ↦ z.1.1) hi
      change ((1 : K₀), cGen n ^ 2, (1 : D m)) ^ i = a.1.1 at ha'
      rw [← ha']
      refine prod3_ext (by simp) ?_ (by simp)
      change (cGen n ^ 2) ^ i = cGen n ^ ((2 : ℤ) * i)
      rw [zpow_mul, zpow_ofNat]
    have hb_eq : b.1.1 = ((1 : K₀), (1 : C n), dGen m ^ ((2 : ℤ) * j)) := by
      have hb' := congrArg (fun z : ↥π₁.ker ↦ z.1.1) hj
      change ((1 : K₀), (1 : C n), dGen m ^ 2) ^ j = b.1.1 at hb'
      rw [← hb']
      refine prod3_ext (by simp) (by simp) ?_
      change (dGen m ^ 2) ^ j = dGen m ^ ((2 : ℤ) * j)
      rw [zpow_mul, zpow_ofNat]
    rw [ha_eq, hb_eq] at hval
    have haC : cGen n ^ ((2 : ℤ) * i) = 1 := by
      have h2 := congrArg (fun p : K₀ × C n × D m ↦ p.2.1) hval
      simpa using h2
    have hbD : dGen m ^ ((2 : ℤ) * j) = 1 := by
      have h3 := congrArg (fun p : K₀ × C n × D m ↦ p.2.2) hval
      simpa using h3
    have ha1 : a = 1 := Subtype.ext (Subtype.ext (by rw [ha_eq, haC]; rfl))
    have hb1 : b = 1 := Subtype.ext (Subtype.ext (by rw [hb_eq, hbD]; rfl))
    exact Prod.ext (Subtype.ext ha1) (Subtype.ext hb1)
  have hker_card : 2 ^ (n - 1) * 2 ^ (m - 1) ≤ Nat.card ↥π₁.ker := by
    have hle : Nat.card (↥(Subgroup.zpowers c2S) × ↥(Subgroup.zpowers d2S)) ≤ Nat.card ↥π₁.ker :=
      Nat.card_le_card_of_injective fK hfK_inj
    have hc2_ord : orderOf c2S = 2 ^ (n - 1) := by
      rw [← orderOf_injective π₁.ker.subtype Subtype.coe_injective,
        ← orderOf_injective S.subtype Subtype.coe_injective]
      change orderOf ((1 : K₀), cGen n ^ 2, (1 : D m)) = 2 ^ (n - 1)
      rw [Prod.orderOf, Prod.orderOf, orderOf_one, orderOf_one, orderOf_cGen_sq (by omega),
        Nat.lcm_one_right, Nat.lcm_one_left]
    have hd2_ord : orderOf d2S = 2 ^ (m - 1) := by
      rw [← orderOf_injective π₁.ker.subtype Subtype.coe_injective,
        ← orderOf_injective S.subtype Subtype.coe_injective]
      change orderOf ((1 : K₀), (1 : C n), dGen m ^ 2) = 2 ^ (m - 1)
      rw [Prod.orderOf, Prod.orderOf, orderOf_one, orderOf_one, orderOf_dGen_sq (by omega),
        Nat.lcm_one_left, Nat.lcm_one_left]
    rwa [Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers, hc2_ord, hd2_ord] at hle
  have hS_card_ge : Nat.card ↥(groupH k m n) ≤ Nat.card ↥S := by
    have hidx : (π₁.ker).index = Nat.card K₀ := by
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hπ₁_surj,
        Nat.card_congr Subgroup.topEquiv.toEquiv]
    have hcardS : Nat.card ↥S = Nat.card K₀ * Nat.card ↥π₁.ker := by
      rw [← hidx, Subgroup.index_mul_card]
    rw [hcardS, hK_card, natCard_groupH hk hmk hnm]
    calc 2 ^ (n + m + k - 1)
        = 2 ^ (k + 1) * (2 ^ (n - 1) * 2 ^ (m - 1)) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ (k + 1) * Nat.card ↥π₁.ker := Nat.mul_le_mul_left _ hker_card
  have : Finite ↥(groupH k m n) := inferInstance
  have : Finite ↥S := inferInstance
  exact ⟨(MulEquiv.ofBijective φ (bij_of_surj_of_card_le_var hφ_surj hS_card_ge)).symm⟩

end VariantHelpers

/-! ### 2. Generalized Quaternion Construction $Q_{2^{k+1}}$ -/

section QuaternionVariant

/-- First generator $t_Q = xa_0 \in Q_{2^{k+1}}$ (of order $4$, with $t_Q^2 = a_{2^{k-1}}$). -/
@[expose] def quatT (k : ℕ) : QuaternionGroup (2 ^ (k - 1)) := QuaternionGroup.xa 0

/-- Second generator $s_Q = xa_1 \in Q_{2^{k+1}}$ (of order $4$, with $s_Q^2 = a_{2^{k-1}}$). -/
@[expose] def quatS (k : ℕ) : QuaternionGroup (2 ^ (k - 1)) := QuaternionGroup.xa 1

/-- Rotation generator $r_Q = a_1 \in Q_{2^{k+1}}$ of order $2^k$. -/
@[expose] def quatR (k : ℕ) : QuaternionGroup (2 ^ (k - 1)) := QuaternionGroup.a 1

/-- Subgroup $G_Q = \langle (t_Q, c, 1),\, (s_Q, 1, d) \rangle \le Q_{2^{k+1}} \times
C_{2^n} \times C_{2^m}$. -/
@[expose] def quatGroupG (k m n : ℕ) :
    Subgroup (QuaternionGroup (2 ^ (k - 1)) × C n × D m) :=
  Subgroup.closure { (quatT k, cGen n, (1 : D m)), (quatS k, (1 : C n), dGen m) }

/-- Subgroup $H_Q = \langle (t_Q, c, 1),\, (r_Q, 1, d) \rangle \le Q_{2^{k+1}} \times
C_{2^n} \times C_{2^m}$. -/
@[expose] def quatGroupH (k m n : ℕ) :
    Subgroup (QuaternionGroup (2 ^ (k - 1)) × C n × D m) :=
  Subgroup.closure { (quatT k, cGen n, (1 : D m)), (quatR k, (1 : C n), dGen m) }

/-- Unfolding equation for `quatGroupG`. -/
theorem quatGroupG_def (k m n : ℕ) :
    quatGroupG k m n =
      Subgroup.closure { (quatT k, cGen n, (1 : D m)), (quatS k, (1 : C n), dGen m) } := rfl

/-- Unfolding equation for `quatGroupH`. -/
theorem quatGroupH_def (k m n : ℕ) :
    quatGroupH k m n =
      Subgroup.closure { (quatT k, cGen n, (1 : D m)), (quatR k, (1 : C n), dGen m) } := rfl

private lemma quat_facts {k : ℕ} (hk : 3 ≤ k) :
    Nat.card (QuaternionGroup (2 ^ (k - 1))) = 2 ^ (k + 1) ∧
      quatT k ^ 2 ∈ Subgroup.center (QuaternionGroup (2 ^ (k - 1))) ∧
      quatS k ^ 2 ∈ Subgroup.center (QuaternionGroup (2 ^ (k - 1))) ∧
      orderOf (quatT k) = 4 ∧ orderOf (quatS k) = 4 ∧
      Subgroup.closure ({quatT k, quatS k} : Set (QuaternionGroup (2 ^ (k - 1)))) = ⊤ ∧
      Subgroup.closure ({quatT k, quatR k} : Set (QuaternionGroup (2 ^ (k - 1)))) = ⊤ ∧
      Nat.card ↥(commutator (QuaternionGroup (2 ^ (k - 1)))) = 2 ^ (k - 1) := by
  have hk_ge2 : 2 ≤ 2 ^ (k - 1) := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hk0 : NeZero (2 ^ (k - 1)) := ⟨pow_ne_zero _ (by decide)⟩
  have hcard : Nat.card (QuaternionGroup (2 ^ (k - 1))) = 2 ^ (k + 1) := by
    rw [QuaternionGroup.nat_card, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
    congr 1; omega
  have ht2 : quatT k ^ 2 = QuaternionGroup.a ((2 ^ (k - 1) : ℕ) : ZMod (2 * 2 ^ (k - 1))) := by
    rw [quatT, sq, QuaternionGroup.xa_mul_xa, sub_zero, add_zero]
  have hs2 : quatS k ^ 2 = QuaternionGroup.a ((2 ^ (k - 1) : ℕ) : ZMod (2 * 2 ^ (k - 1))) := by
    rw [quatS, sq, QuaternionGroup.xa_mul_xa, add_sub_cancel_right]
  have hcent : QuaternionGroup.a ((2 ^ (k - 1) : ℕ) : ZMod (2 * 2 ^ (k - 1))) ∈
      Subgroup.center (QuaternionGroup (2 ^ (k - 1))) := by
    rw [QuaternionGroup.center_eq_zpowers_a hk_ge2]
    exact Subgroup.mem_zpowers _
  have ht2_cent : quatT k ^ 2 ∈ Subgroup.center (QuaternionGroup (2 ^ (k - 1))) := ht2 ▸ hcent
  have hs2_cent : quatS k ^ 2 ∈ Subgroup.center (QuaternionGroup (2 ^ (k - 1))) := hs2 ▸ hcent
  have hordT : orderOf (quatT k) = 4 := QuaternionGroup.orderOf_xa _
  have hordS : orderOf (quatS k) = 4 := QuaternionGroup.orderOf_xa _
  have ha_zpow (i : ZMod (2 * 2 ^ (k - 1))) :
      QuaternionGroup.a i = (quatR k) ^ (ZMod.cast i : ℤ) := by
    have hpow : ∀ m : ℕ, (quatR k) ^ m = QuaternionGroup.a (m : ZMod (2 * 2 ^ (k - 1))) := by
      intro m
      induction m with
      | zero => rw [pow_zero, Nat.cast_zero, QuaternionGroup.a_zero]
      | succ m ih =>
        rw [pow_succ, ih, quatR, QuaternionGroup.a_mul_a, Nat.cast_add, Nat.cast_one]
    have hinv (j : ZMod (2 * 2 ^ (k - 1))) :
        (QuaternionGroup.a j)⁻¹ = QuaternionGroup.a (-j) :=
      inv_eq_of_mul_eq_one_right (by rw [QuaternionGroup.a_mul_a, add_neg_cancel,
        QuaternionGroup.a_zero])
    have hind : ∀ z : ℤ, (quatR k) ^ z = QuaternionGroup.a (z : ZMod (2 * 2 ^ (k - 1))) := by
      intro z
      cases z with
      | ofNat m =>
        rw [Int.ofNat_eq_natCast, zpow_natCast, hpow, Int.cast_natCast]
      | negSucc m =>
        rw [zpow_negSucc, hpow, hinv, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    rw [hind, ZMod.intCast_zmod_cast]
  have hgenTR :
      Subgroup.closure ({quatT k, quatR k} : Set (QuaternionGroup (2 ^ (k - 1)))) = ⊤ := by
    rw [eq_top_iff]
    rintro (i | i) _
    · rw [ha_zpow i]
      exact zpow_mem (Subgroup.subset_closure (by simp)) _
    · have hxa : QuaternionGroup.xa i = quatT k * (quatR k) ^ (ZMod.cast i : ℤ) := by
        rw [← ha_zpow i, quatT, QuaternionGroup.xa_mul_a, zero_add]
      rw [hxa]
      exact mul_mem (Subgroup.subset_closure (by simp))
        (zpow_mem (Subgroup.subset_closure (by simp)) _)
  have hgenTS :
      Subgroup.closure ({quatT k, quatS k} : Set (QuaternionGroup (2 ^ (k - 1)))) = ⊤ := by
    rw [eq_top_iff, ← hgenTR, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · have htr : quatT k * quatR k = quatS k := by
        rw [quatT, quatR, quatS, QuaternionGroup.xa_mul_a, zero_add]
      have hr_eq : quatR k = (quatT k)⁻¹ * quatS k := by
        rw [← htr, inv_mul_cancel_left]
      rw [hr_eq]
      exact mul_mem (inv_mem (Subgroup.subset_closure (by simp)))
        (Subgroup.subset_closure (by simp))
  have hcomm : Nat.card ↥(commutator (QuaternionGroup (2 ^ (k - 1)))) = 2 ^ (k - 1) := by
    rw [QuaternionGroup.commutator_eq_zpowers_a_two, Nat.card_zpowers,
      QuaternionGroup.orderOf_a]
    have h2 : 2 * 2 ^ (k - 1) = 2 ^ k := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    have hval2 : (2 : ZMod (2 * 2 ^ (k - 1))).val = 2 := by
      rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hval2, h2, Nat.gcd_eq_right (dvd_pow_self 2 (by omega)),
      show 2 ^ k / 2 = 2 ^ (k - 1) by
        nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
        exact Nat.mul_div_cancel _ (by decide : 0 < 2)]
  exact ⟨hcard, ht2_cent, hs2_cent, hordT, hordS, hgenTS, hgenTR, hcomm⟩

/-- **Generalized quaternion realization of $G$** (`\label{rem:last-remarkable}` (iii)):
`quatGroupG k m n` is isomorphic to `groupG k m n` for all $n > m \ge k \ge 3$. -/
theorem nonempty_mulEquiv_quatGroupG_groupG {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) :
    Nonempty (↥(quatGroupG k m n) ≃* ↥(groupG k m n)) := by
  obtain ⟨hcard, ht2_cent, hs2_cent, hordT, hordS, hgenTS, _, hcomm⟩ := quat_facts hk
  have ht_dvd : orderOf (quatT k) ∣ 2 ^ (k - 1) := by
    rw [hordT, show (4 : ℕ) = 2 ^ 2 by decide]; exact pow_dvd_pow 2 (by omega)
  have hs_dvd : orderOf (quatS k) ∣ 2 ^ (k - 1) := by
    rw [hordS, show (4 : ℕ) = 2 ^ 2 by decide]; exact pow_dvd_pow 2 (by omega)
  have hT4 : (quatT k ^ 2) ^ 2 = 1 := by
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hordT]
  have hS4 : (quatS k ^ 2) ^ 2 = 1 := by
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hordS]
  exact nonempty_mulEquiv_groupG_of_variant hk hmk hnm hcard ht2_cent hs2_cent ht_dvd hs_dvd
    hgenTS hcomm (quatGroupG_def k m n) hT4 hS4

/-- **Generalized quaternion realization of $H$** (`\label{rem:last-remarkable}` (iii)):
`quatGroupH k m n` is isomorphic to `groupH k m n` for all $n > m \ge k \ge 3$. -/
theorem nonempty_mulEquiv_quatGroupH_groupH {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) :
    Nonempty (↥(quatGroupH k m n) ≃* ↥(groupH k m n)) := by
  obtain ⟨hcard, _, _, hordT, _, _, hgenTR, _⟩ := quat_facts hk
  have hk0 : NeZero (2 ^ (k - 1)) := ⟨pow_ne_zero _ (by decide)⟩
  let uQ : QuaternionGroup (2 ^ (k - 1)) := QuaternionGroup.a (-2)
  have h2 : 2 * 2 ^ (k - 1) = 2 ^ k := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have ha_pow : ∀ j : ℕ, (QuaternionGroup.a (1 : ZMod (2 * 2 ^ (k - 1))) ^ j) =
      QuaternionGroup.a (j : ZMod (2 * 2 ^ (k - 1))) := by
    intro j
    induction j with
    | zero => rw [pow_zero, Nat.cast_zero, QuaternionGroup.a_zero]
    | succ j ih =>
      rw [pow_succ, ih, QuaternionGroup.a_mul_a, Nat.cast_add, Nat.cast_one]
  have ht_pow : quatT k ^ (2 ^ n) = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, hordT, show (4 : ℕ) = 2 ^ 2 by decide]
    exact pow_dvd_pow 2 (by omega)
  have hr_pow : quatR k ^ (2 ^ m) = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, quatR, QuaternionGroup.orderOf_a_one, h2]
    exact pow_dvd_pow 2 hmk
  have hu_pow : uQ ^ (2 ^ (k - 1)) = 1 := by
    have huQ_inv : uQ = (QuaternionGroup.a (2 : ZMod (2 * 2 ^ (k - 1))))⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      change QuaternionGroup.a 2 * QuaternionGroup.a (-2) = 1
      rw [QuaternionGroup.a_mul_a, add_neg_cancel, QuaternionGroup.a_zero]
    have hpow2 : (QuaternionGroup.a (1 : ZMod (2 * 2 ^ (k - 1)))) ^ 2 =
        QuaternionGroup.a (2 : ZMod (2 * 2 ^ (k - 1))) := by
      rw [ha_pow 2]; rfl
    rw [huQ_inv, inv_pow, inv_eq_one, ← hpow2, ← pow_mul, ha_pow, ZMod.natCast_self,
      QuaternionGroup.a_zero]
  have h2n_eq : ((2 ^ (k - 1) : ℕ) : ZMod (2 * 2 ^ (k - 1))) * 2 = 0 := by
    rw [show (2 : ZMod (2 * 2 ^ (k - 1))) = ((2 : ℕ) : ZMod (2 * 2 ^ (k - 1))) from rfl,
      ← Nat.cast_mul, mul_comm, ZMod.natCast_self]
  have hconj_r : (quatT k)⁻¹ * quatR k * quatT k = quatR k * uQ := by
    have ht4 : quatT k ^ 4 = 1 := hordT ▸ pow_orderOf_eq_one _
    have ht_inv : (quatT k)⁻¹ = quatT k ^ 3 := by
      apply inv_eq_of_mul_eq_one_right; rw [← pow_succ', ht4]
    rw [ht_inv, show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one, quatT, sq,
      QuaternionGroup.xa_mul_xa, sub_zero, add_zero, QuaternionGroup.a_mul_xa,
      quatR, QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa]
    change QuaternionGroup.a _ = QuaternionGroup.a 1 * QuaternionGroup.a (-2)
    rw [QuaternionGroup.a_mul_a]
    congr 1; linear_combination h2n_eq
  have hconj_ut : (quatT k)⁻¹ * uQ * quatT k = uQ⁻¹ := by
    have ht4 : quatT k ^ 4 = 1 := hordT ▸ pow_orderOf_eq_one _
    have ht_inv : (quatT k)⁻¹ = quatT k ^ 3 := by
      apply inv_eq_of_mul_eq_one_right; rw [← pow_succ', ht4]
    have huQ_inv : uQ⁻¹ = QuaternionGroup.a (2 : ZMod (2 * 2 ^ (k - 1))) := by
      apply inv_eq_of_mul_eq_one_right
      change QuaternionGroup.a (-2) * QuaternionGroup.a 2 = 1
      rw [QuaternionGroup.a_mul_a, neg_add_cancel, QuaternionGroup.a_zero]
    rw [ht_inv, show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one, quatT, sq,
      QuaternionGroup.xa_mul_xa, sub_zero, add_zero, QuaternionGroup.a_mul_xa]
    change _ * QuaternionGroup.a (-2) * _ = _
    rw [QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa, huQ_inv]
    congr 1; linear_combination h2n_eq
  have hconj_ur : (quatR k)⁻¹ * uQ * quatR k = uQ := by
    have hr_inv : (quatR k)⁻¹ = QuaternionGroup.a (-1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [quatR, QuaternionGroup.a_mul_a, add_neg_cancel, QuaternionGroup.a_zero]
    rw [hr_inv, quatR]
    change QuaternionGroup.a (-1) * QuaternionGroup.a (-2) * QuaternionGroup.a 1 =
      QuaternionGroup.a (-2)
    rw [QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_a]
    congr 1; ring
  have hc2_mem : ((1 : QuaternionGroup (2 ^ (k - 1))), cGen n ^ 2, (1 : D m)) ∈
      quatGroupH k m n := by
    have hx_mem : (quatT k, cGen n, (1 : D m)) ∈ quatGroupH k m n :=
      quatGroupH_def k m n ▸ Subgroup.subset_closure (by simp)
    have hz_mem : (quatR k, (1 : C n), dGen m) ∈ quatGroupH k m n :=
      quatGroupH_def k m n ▸ Subgroup.subset_closure (by simp)
    have hu_mem : (uQ, (1 : C n), (1 : D m)) ∈ quatGroupH k m n := by
      have heq : (uQ, (1 : C n), (1 : D m)) =
          (quatR k, (1 : C n), dGen m)⁻¹ * ((quatT k, cGen n, (1 : D m))⁻¹ *
            (quatR k, (1 : C n), dGen m) * (quatT k, cGen n, (1 : D m))) := by
        refine prod3_ext ?_ (by simp) (by simp)
        change uQ = (quatR k)⁻¹ * ((quatT k)⁻¹ * quatR k * quatT k)
        rw [hconj_r]; group
      rw [heq]
      exact (quatGroupH k m n).mul_mem ((quatGroupH k m n).inv_mem hz_mem)
        ((quatGroupH k m n).mul_mem ((quatGroupH k m n).mul_mem
          ((quatGroupH k m n).inv_mem hx_mem) hz_mem) hx_mem)
    have hu_half : uQ ^ (2 ^ (k - 2)) = quatT k ^ 2 := by
      have ha_neg : ∀ j : ℕ, (QuaternionGroup.a (-1 : ZMod (2 * 2 ^ (k - 1))) ^ j) =
          QuaternionGroup.a (-(j : ZMod (2 * 2 ^ (k - 1)))) := by
        intro j
        induction j with
        | zero => rw [pow_zero, Nat.cast_zero, neg_zero, QuaternionGroup.a_zero]
        | succ j ih =>
          rw [pow_succ, ih, QuaternionGroup.a_mul_a, Nat.cast_add, Nat.cast_one]
          congr 1; ring
      have huQ_pow : uQ = QuaternionGroup.a (-1 : ZMod (2 * 2 ^ (k - 1))) ^ 2 := by
        rw [sq, QuaternionGroup.a_mul_a]; change QuaternionGroup.a (-2) = _; congr 1; ring
      rw [huQ_pow, ← pow_mul, ha_neg, quatT, sq, QuaternionGroup.xa_mul_xa, sub_zero, add_zero]
      have h2k : 2 * 2 ^ (k - 2) = 2 ^ (k - 1) := by
        have hk1 : k - 1 = (k - 2) + 1 := by omega
        rw [hk1, pow_succ, mul_comm]
      rw [h2k]
      congr 1
      apply eq_of_sub_eq_zero
      have hadd : ((2 ^ (k - 1) : ℕ) : ZMod (2 * 2 ^ (k - 1))) +
          ((2 ^ (k - 1) : ℕ) : ZMod (2 * 2 ^ (k - 1))) = 0 := by
        rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
      linear_combination -hadd
    have hx2_mem := (quatGroupH k m n).pow_mem hx_mem 2
    have hu_half_mem := (quatGroupH k m n).pow_mem hu_mem (2 ^ (k - 2))
    have heq2 : ((1 : QuaternionGroup (2 ^ (k - 1))), cGen n ^ 2, (1 : D m)) =
        ((quatT k, cGen n, (1 : D m)) ^ 2) * ((uQ, (1 : C n), (1 : D m)) ^ (2 ^ (k - 2)))⁻¹ := by
      refine prod3_ext ?_ (by simp) (by simp)
      change 1 = quatT k ^ 2 * (uQ ^ (2 ^ (k - 2)))⁻¹
      rw [hu_half, mul_inv_cancel]
    rw [heq2]
    exact (quatGroupH k m n).mul_mem hx2_mem ((quatGroupH k m n).inv_mem hu_half_mem)
  have hd2_mem : ((1 : QuaternionGroup (2 ^ (k - 1))), (1 : C n), dGen m ^ 2) ∈
      quatGroupH k m n := by
    have hz_mem : (quatR k, (1 : C n), dGen m) ∈ quatGroupH k m n :=
      quatGroupH_def k m n ▸ Subgroup.subset_closure (by simp)
    have hx_mem : (quatT k, cGen n, (1 : D m)) ∈ quatGroupH k m n :=
      quatGroupH_def k m n ▸ Subgroup.subset_closure (by simp)
    have hu_mem : (uQ, (1 : C n), (1 : D m)) ∈ quatGroupH k m n := by
      have heq : (uQ, (1 : C n), (1 : D m)) =
          (quatR k, (1 : C n), dGen m)⁻¹ * ((quatT k, cGen n, (1 : D m))⁻¹ *
            (quatR k, (1 : C n), dGen m) * (quatT k, cGen n, (1 : D m))) := by
        refine prod3_ext ?_ (by simp) (by simp)
        change uQ = (quatR k)⁻¹ * ((quatT k)⁻¹ * quatR k * quatT k)
        rw [hconj_r]; group
      rw [heq]
      exact (quatGroupH k m n).mul_mem ((quatGroupH k m n).inv_mem hz_mem)
        ((quatGroupH k m n).mul_mem ((quatGroupH k m n).mul_mem
          ((quatGroupH k m n).inv_mem hx_mem) hz_mem) hx_mem)
    have hr2_u : quatR k ^ 2 * uQ = 1 := by
      rw [quatR, sq, QuaternionGroup.a_mul_a]
      change QuaternionGroup.a (1 + 1) * QuaternionGroup.a (-2) = 1
      rw [QuaternionGroup.a_mul_a]
      have h0 : (1 : ZMod (2 * 2 ^ (k - 1))) + 1 + (-2) = 0 := by ring
      rw [h0, QuaternionGroup.a_zero]
    have heq2 : ((1 : QuaternionGroup (2 ^ (k - 1))), (1 : C n), dGen m ^ 2) =
        ((quatR k, (1 : C n), dGen m) ^ 2) * (uQ, (1 : C n), (1 : D m)) := by
      refine prod3_ext hr2_u.symm (by simp) (by simp)
    rw [heq2]
    exact (quatGroupH k m n).mul_mem ((quatGroupH k m n).pow_mem hz_mem 2) hu_mem
  exact nonempty_mulEquiv_groupH_of_variant hk hmk hnm hcard hgenTR ht_pow hr_pow hu_pow
    hconj_r hconj_ut hconj_ur (quatGroupH_def k m n) hc2_mem hd2_mem

end QuaternionVariant

/-! ### 3. Semidihedral Construction $SD_{2^{k+1}}$ -/

section SemidihedralVariant

/-- First generator $t_{\mathrm{SD}} = (0, 1) \in SD_{k-3}$ of order $2$. -/
@[expose] def sdT (k : ℕ) : SemidihedralGroup (k - 3) :=
  ⟨1, Multiplicative.ofAdd 1⟩

/-- Second generator $s_{\mathrm{SD}} = (1, 1) \in SD_{k-3}$ of order $4$ with
$s_{\mathrm{SD}}^2 = (2^{k-1}, 0) \in Z(SD_{k-3})$. -/
@[expose] def sdS (k : ℕ) : SemidihedralGroup (k - 3) :=
  ⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd 1⟩

/-- Rotation generator $r_{\mathrm{SD}} = (1, 0) \in SD_{k-3}$ of order $2^k$. -/
@[expose] def sdR (k : ℕ) : SemidihedralGroup (k - 3) :=
  SemidirectProduct.inl (Multiplicative.ofAdd 1)

/-- Subgroup $G_{\mathrm{SD}} = \langle (t_{\mathrm{SD}}, c, 1),\, (s_{\mathrm{SD}}, 1, d) \rangle
\le SD_{k-3} \times C_{2^n} \times C_{2^m}$. -/
@[expose] def sdGroupG (k m n : ℕ) :
    Subgroup (SemidihedralGroup (k - 3) × C n × D m) :=
  Subgroup.closure { (sdT k, cGen n, (1 : D m)), (sdS k, (1 : C n), dGen m) }

/-- Subgroup $H_{\mathrm{SD}} = \langle (t_{\mathrm{SD}}, c, 1),\, (r_{\mathrm{SD}}, 1, d) \rangle
\le SD_{k-3} \times C_{2^n} \times C_{2^m}$. -/
@[expose] def sdGroupH (k m n : ℕ) :
    Subgroup (SemidihedralGroup (k - 3) × C n × D m) :=
  Subgroup.closure { (sdT k, cGen n, (1 : D m)), (sdR k, (1 : C n), dGen m) }

/-- Unfolding equation for `sdGroupG`. -/
theorem sdGroupG_def (k m n : ℕ) :
    sdGroupG k m n =
      Subgroup.closure { (sdT k, cGen n, (1 : D m)), (sdS k, (1 : C n), dGen m) } := rfl

/-- Unfolding equation for `sdGroupH`. -/
theorem sdGroupH_def (k m n : ℕ) :
    sdGroupH k m n =
      Subgroup.closure { (sdT k, cGen n, (1 : D m)), (sdR k, (1 : C n), dGen m) } := rfl

private lemma sd_facts {k : ℕ} (hk : 3 ≤ k) :
    Nat.card (SemidihedralGroup (k - 3)) = 2 ^ (k + 1) ∧
      sdT k ^ 2 = 1 ∧
      sdS k ^ 2 ∈ Subgroup.center (SemidihedralGroup (k - 3)) ∧
      orderOf (sdT k) = 2 ∧ orderOf (sdS k) = 4 ∧
      Subgroup.closure ({sdT k, sdS k} : Set (SemidihedralGroup (k - 3))) = ⊤ ∧
      Subgroup.closure ({sdT k, sdR k} : Set (SemidihedralGroup (k - 3))) = ⊤ ∧
      Nat.card ↥(commutator (SemidihedralGroup (k - 3))) = 2 ^ (k - 1) := by
  have hk3 : k - 3 + 3 = k := Nat.sub_add_cancel hk
  have hk4 : k - 3 + 4 = k + 1 := by omega
  have hk2 : k - 3 + 2 = k - 1 := by omega
  have hcard : Nat.card (SemidihedralGroup (k - 3)) = 2 ^ (k + 1) := by
    rw [SemidihedralGroup.nat_card, hk4]
  have ht2 : sdT k ^ 2 = 1 := by
    simpa [sdT, hk3] using SemidihedralGroup.coset_sq (k - 3) 0
  have hs2 : sdS k ^ 2 = SemidirectProduct.inl
      (Multiplicative.ofAdd ((2 : ZMod (2 ^ (k - 3 + 3))) ^ (k - 3 + 2))) := by
    simpa [sdS] using SemidihedralGroup.coset_sq (k - 3) 1
  have hs2_cent : sdS k ^ 2 ∈ Subgroup.center (SemidihedralGroup (k - 3)) := by
    rw [hs2, SemidihedralGroup.center_eq_zpowers]
    exact Subgroup.mem_zpowers _
  have hordT : orderOf (sdT k) = 2 := by
    simpa [sdT] using SemidihedralGroup.orderOf_coset_of_even (k - 3) (i := 0) (by simp)
  have hordS : orderOf (sdS k) = 4 := by
    have h1odd : Odd (1 : ZMod (2 ^ (k - 3 + 3))).val := by
      have : Fact (1 < 2 ^ (k - 3 + 3)) := ⟨by
        calc 1 < 2 ^ 3 := by decide
          _ ≤ 2 ^ (k - 3 + 3) := Nat.pow_le_pow_right (by decide) (by omega)⟩
      rw [ZMod.val_one]; exact odd_one
    simpa [sdS] using SemidihedralGroup.orderOf_coset_of_odd (k - 3) h1odd
  have ha_zpow (i : ZMod (2 ^ (k - 3 + 3))) :
      SemidirectProduct.inl (φ := SplitMetacyclicGroup.action (2 ^ (k - 3 + 3)) 2
        (SemidihedralGroup.scaleUnit (k - 3)) (SemidihedralGroup.scaleUnit_sq (k - 3)))
        (Multiplicative.ofAdd i) = (sdR k) ^ (ZMod.cast i : ℤ) := by
    have hpow : ∀ m : ℕ, (sdR k) ^ m = SemidirectProduct.inl
        (Multiplicative.ofAdd (m : ZMod (2 ^ (k - 3 + 3)))) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih, sdR, ← map_mul, ← ofAdd_add, Nat.cast_add, Nat.cast_one]
    have hinv (j : ZMod (2 ^ (k - 3 + 3))) :
        (SemidirectProduct.inl (φ := SplitMetacyclicGroup.action (2 ^ (k - 3 + 3)) 2
          (SemidihedralGroup.scaleUnit (k - 3)) (SemidihedralGroup.scaleUnit_sq (k - 3)))
          (Multiplicative.ofAdd j))⁻¹ = SemidirectProduct.inl (Multiplicative.ofAdd (-j)) := by
      rw [← map_inv, ← ofAdd_neg]
    have hind : ∀ z : ℤ, (sdR k) ^ z = SemidirectProduct.inl
        (Multiplicative.ofAdd (z : ZMod (2 ^ (k - 3 + 3)))) := by
      intro z
      cases z with
      | ofNat m =>
        rw [Int.ofNat_eq_natCast, zpow_natCast, hpow, Int.cast_natCast]
      | negSucc m =>
        rw [zpow_negSucc, hpow, hinv, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    rw [hind, ZMod.intCast_zmod_cast]
  have hgenTR : Subgroup.closure ({sdT k, sdR k} : Set (SemidihedralGroup (k - 3))) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, y⟩ _
    rcases y.eq_one_or_eq_ofAdd_one with rfl | rfl
    · have h1 : (⟨x, 1⟩ : SemidihedralGroup (k - 3)) =
          SemidirectProduct.inl (Multiplicative.ofAdd (Multiplicative.toAdd x)) := by
        refine SemidirectProduct.ext ?_ rfl
        simp
      rw [h1, ha_zpow]
      exact zpow_mem (Subgroup.subset_closure (by simp)) _
    · have h2 : (⟨x, Multiplicative.ofAdd 1⟩ : SemidihedralGroup (k - 3)) =
          SemidirectProduct.inl (Multiplicative.ofAdd (Multiplicative.toAdd x)) * sdT k := by
        refine SemidirectProduct.ext ?_ (by simp [sdT])
        simp [sdT]
      rw [h2, ha_zpow]
      exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) _)
        (Subgroup.subset_closure (by simp))
  have hgenTS : Subgroup.closure ({sdT k, sdS k} : Set (SemidihedralGroup (k - 3))) = ⊤ := by
    rw [eq_top_iff, ← hgenTR, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · have hr_eq : sdR k = sdS k * sdT k := by
        refine SemidirectProduct.ext ?_ ?_
        · simp [sdR, sdS, sdT]
        · change (1 : Multiplicative (ZMod 2)) =
              Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1
          rw [← ofAdd_add]; decide
      rw [hr_eq]
      exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  have hcomm : Nat.card ↥(commutator (SemidihedralGroup (k - 3))) = 2 ^ (k - 1) := by
    rw [SemidihedralGroup.natCard_commutator, hk2]
  exact ⟨hcard, ht2, hs2_cent, hordT, hordS, hgenTS, hgenTR, hcomm⟩

/-- **Semidihedral realization of $G$** (`\label{rem:last-remarkable}` (iii)):
`sdGroupG k m n` is isomorphic to `groupG k m n` for all $n > m \ge k \ge 3$. -/
theorem nonempty_mulEquiv_sdGroupG_groupG {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) :
    Nonempty (↥(sdGroupG k m n) ≃* ↥(groupG k m n)) := by
  obtain ⟨hcard, ht2, hs2_cent, hordT, hordS, hgenTS, _, hcomm⟩ := sd_facts hk
  have ht2_cent : sdT k ^ 2 ∈ Subgroup.center (SemidihedralGroup (k - 3)) := by
    rw [ht2]; exact one_mem _
  have ht_dvd : orderOf (sdT k) ∣ 2 ^ (k - 1) := by
    rw [hordT]; exact dvd_pow_self 2 (by omega)
  have hs_dvd : orderOf (sdS k) ∣ 2 ^ (k - 1) := by
    rw [hordS, show (4 : ℕ) = 2 ^ 2 by decide]; exact pow_dvd_pow 2 (by omega)
  have hT4 : (sdT k ^ 2) ^ 2 = 1 := by
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hordT]; decide
  have hS4 : (sdS k ^ 2) ^ 2 = 1 := by
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hordS]
  exact nonempty_mulEquiv_groupG_of_variant hk hmk hnm hcard ht2_cent hs2_cent ht_dvd hs_dvd
    hgenTS hcomm (sdGroupG_def k m n) hT4 hS4

/-- **Semidihedral realization of $H$** (`\label{rem:last-remarkable}` (iii)):
`sdGroupH k m n` is isomorphic to `groupH k m n` for all $n > m \ge k \ge 3$. -/
theorem nonempty_mulEquiv_sdGroupH_groupH {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) :
    Nonempty (↥(sdGroupH k m n) ≃* ↥(groupH k m n)) := by
  obtain ⟨hcard, ht2, _, hordT, _, _, hgenTR, _⟩ := sd_facts hk
  have : Finite (SemidihedralGroup (k - 3)) :=
    Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ (by decide))
  have hk3 : k - 3 + 3 = k := Nat.sub_add_cancel hk
  let uVal : ZMod (2 ^ (k - 3 + 3)) := (2 : ZMod (2 ^ (k - 3 + 3))) ^ (k - 3 + 2) - 2
  let uSD : SemidihedralGroup (k - 3) := SemidirectProduct.inl (Multiplicative.ofAdd uVal)
  have hpow2 : ∀ (c : ZMod (2 ^ (k - 3 + 3))) (j : ℕ),
      (SemidirectProduct.inl (φ := SplitMetacyclicGroup.action (2 ^ (k - 3 + 3)) 2
        (SemidihedralGroup.scaleUnit (k - 3)) (SemidihedralGroup.scaleUnit_sq (k - 3)))
        (Multiplicative.ofAdd c)) ^ j =
      SemidirectProduct.inl (φ := SplitMetacyclicGroup.action (2 ^ (k - 3 + 3)) 2
        (SemidihedralGroup.scaleUnit (k - 3)) (SemidihedralGroup.scaleUnit_sq (k - 3)))
        (Multiplicative.ofAdd ((j : ZMod (2 ^ (k - 3 + 3))) * c)) := fun c j ↦ by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
  have h2pow_mul_zero {a b : ℕ} (hab : k - 3 + 3 ≤ a + b) :
      (2 : ZMod (2 ^ (k - 3 + 3))) ^ a * (2 : ZMod (2 ^ (k - 3 + 3))) ^ b = 0 := by
    rw [← pow_add (2 : ZMod (2 ^ (k - 3 + 3)))]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2 ^ (a + b)) (2 ^ (k - 3 + 3))).mpr
      (Nat.pow_dvd_pow 2 hab)
  have ht_pow : sdT k ^ (2 ^ n) = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, hordT]; exact dvd_pow_self 2 (by omega)
  have hr_pow : sdR k ^ (2 ^ m) = 1 := by
    have hordR : orderOf (sdR k) = 2 ^ k := by
      rw [sdR, orderOf_injective _ SemidirectProduct.inl_injective]
      change addOrderOf (1 : ZMod (2 ^ (k - 3 + 3))) = 2 ^ k
      rw [ZMod.addOrderOf_one, hk3]
    rw [← orderOf_dvd_iff_pow_eq_one, hordR]
    exact pow_dvd_pow 2 hmk
  have hu_pow : uSD ^ (2 ^ (k - 1)) = 1 := by
    change (SemidirectProduct.inl (Multiplicative.ofAdd uVal)) ^ (2 ^ (k - 1)) = 1
    rw [hpow2, Nat.cast_pow, Nat.cast_ofNat]
    have hmul : (2 : ZMod (2 ^ (k - 3 + 3))) ^ (k - 1) * uVal = 0 := by
      have h1 := h2pow_mul_zero (a := k - 1) (b := k - 3 + 2) (by omega)
      have h2 : (2 : ZMod (2 ^ (k - 3 + 3))) ^ (k - 1) * 2 = 0 := by
        rw [← pow_succ (2 : ZMod (2 ^ (k - 3 + 3)))]
        exact_mod_cast (ZMod.natCast_eq_zero_iff (2 ^ (k - 1 + 1)) (2 ^ (k - 3 + 3))).mpr
          (Nat.pow_dvd_pow 2 (by omega))
      change (2 : ZMod (2 ^ (k - 3 + 3))) ^ (k - 1) *
          ((2 : ZMod (2 ^ (k - 3 + 3))) ^ (k - 3 + 2) - 2) = 0
      linear_combination h1 - h2
    rw [hmul, ofAdd_zero, map_one]
  have ht_inv : (sdT k)⁻¹ = sdT k := inv_eq_of_mul_eq_one_right (by rw [← sq, ht2])
  have hconj_inl (i : ZMod (2 ^ (k - 3 + 3))) :
      (sdT k)⁻¹ * SemidirectProduct.inl (Multiplicative.ofAdd i) * sdT k =
        SemidirectProduct.inl (Multiplicative.ofAdd
          ((SemidihedralGroup.scaleUnit (k - 3) : ZMod (2 ^ (k - 3 + 3))) * i)) := by
    rw [ht_inv]
    conv_lhs => rhs; rw [← ht_inv]
    exact SplitMetacyclicGroup.conj_s_inl (2 ^ (k - 3 + 3)) 2
      (SemidihedralGroup.scaleUnit (k - 3)) (SemidihedralGroup.scaleUnit_sq (k - 3)) i
  have hconj_r : (sdT k)⁻¹ * sdR k * sdT k = sdR k * uSD := by
    change (sdT k)⁻¹ * SemidirectProduct.inl (Multiplicative.ofAdd 1) * sdT k =
      SemidirectProduct.inl (Multiplicative.ofAdd 1) *
        SemidirectProduct.inl (Multiplicative.ofAdd uVal)
    rw [hconj_inl, ← map_mul, ← ofAdd_add, SemidihedralGroup.val_scaleUnit]
    congr 2
    dsimp only [uVal]
    ring
  have hconj_ut : (sdT k)⁻¹ * uSD * sdT k = uSD⁻¹ := by
    change (sdT k)⁻¹ * SemidirectProduct.inl (Multiplicative.ofAdd uVal) * sdT k =
      (SemidirectProduct.inl (Multiplicative.ofAdd uVal))⁻¹
    rw [hconj_inl, ← map_inv, ← ofAdd_neg, SemidihedralGroup.val_scaleUnit]
    congr 2
    have hzero := h2pow_mul_zero (a := k - 3 + 2) (b := k - 3 + 2) (by omega)
    have htwo : (2 : ZMod (2 ^ (k - 3 + 3))) *
        (2 : ZMod (2 ^ (k - 3 + 3))) ^ (k - 3 + 2) = 0 := by
      rw [mul_comm, ← pow_succ (2 : ZMod (2 ^ (k - 3 + 3)))]
      exact_mod_cast ZMod.natCast_self _
    dsimp only [uVal]
    linear_combination hzero - htwo
  have hconj_ur : (sdR k)⁻¹ * uSD * sdR k = uSD := by
    change (sdR k)⁻¹ * SemidirectProduct.inl (Multiplicative.ofAdd uVal) * sdR k =
        SemidirectProduct.inl (Multiplicative.ofAdd uVal)
    rw [sdR, ← map_inv, ← map_mul, ← map_mul]
    congr 1
    exact mul_right_comm _ _ _ |>.trans (by simp [mul_comm])
  have hc2_mem : ((1 : SemidihedralGroup (k - 3)), cGen n ^ 2, (1 : D m)) ∈ sdGroupH k m n := by
    have hx_mem : (sdT k, cGen n, (1 : D m)) ∈ sdGroupH k m n :=
      sdGroupH_def k m n ▸ Subgroup.subset_closure (by simp)
    have heq : ((1 : SemidihedralGroup (k - 3)), cGen n ^ 2, (1 : D m)) =
        (sdT k, cGen n, (1 : D m)) ^ 2 := prod3_ext ht2.symm rfl (by simp)
    rw [heq]
    exact (sdGroupH k m n).pow_mem hx_mem 2
  have hd2_mem : ((1 : SemidihedralGroup (k - 3)), (1 : C n), dGen m ^ 2) ∈ sdGroupH k m n := by
    have hx_mem : (sdT k, cGen n, (1 : D m)) ∈ sdGroupH k m n :=
      sdGroupH_def k m n ▸ Subgroup.subset_closure (by simp)
    have hz_mem : (sdR k, (1 : C n), dGen m) ∈ sdGroupH k m n :=
      sdGroupH_def k m n ▸ Subgroup.subset_closure (by simp)
    have hu_mem : (uSD, (1 : C n), (1 : D m)) ∈ sdGroupH k m n := by
      have heq : (uSD, (1 : C n), (1 : D m)) =
          (sdR k, (1 : C n), dGen m)⁻¹ * ((sdT k, cGen n, (1 : D m))⁻¹ *
            (sdR k, (1 : C n), dGen m) * (sdT k, cGen n, (1 : D m))) := by
        refine prod3_ext ?_ (by simp) (by simp)
        change uSD = (sdR k)⁻¹ * ((sdT k)⁻¹ * sdR k * sdT k)
        rw [hconj_r]; group
      rw [heq]
      exact (sdGroupH k m n).mul_mem ((sdGroupH k m n).inv_mem hz_mem)
        ((sdGroupH k m n).mul_mem ((sdGroupH k m n).mul_mem
          ((sdGroupH k m n).inv_mem hx_mem) hz_mem) hx_mem)
    have hu_half : sdR k ^ 2 * uSD * uSD ^ (2 ^ (k - 2)) = 1 := by
      change sdR k ^ 2 * SemidirectProduct.inl (Multiplicative.ofAdd uVal) *
          SemidirectProduct.inl (Multiplicative.ofAdd uVal) ^ (2 ^ (k - 2)) = 1
      rw [sdR, hpow2, hpow2, ← map_mul, ← map_mul, ← ofAdd_add, ← ofAdd_add,
        Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, mul_one]
      have h0 : (2 : ZMod (2 ^ (k - 3 + 3))) + uVal +
          (2 : ZMod (2 ^ (k - 3 + 3))) ^ (k - 2) * uVal = 0 := by
        have h_sq := h2pow_mul_zero (a := k - 2) (b := k - 3 + 2) (by omega)
        have h_pow : (2 : ZMod (2 ^ (k - 3 + 3))) ^ (k - 2) * 2 =
            (2 : ZMod (2 ^ (k - 3 + 3))) ^ (k - 3 + 2) := by
          rw [← pow_succ (2 : ZMod (2 ^ (k - 3 + 3))), show k - 2 + 1 = k - 3 + 2 by omega]
        change (2 : ZMod (2 ^ (k - 3 + 3))) +
            ((2 : ZMod (2 ^ (k - 3 + 3))) ^ (k - 3 + 2) - 2) +
            (2 : ZMod (2 ^ (k - 3 + 3))) ^ (k - 2) *
              ((2 : ZMod (2 ^ (k - 3 + 3))) ^ (k - 3 + 2) - 2) = 0
        linear_combination h_sq - h_pow
      rw [h0, ofAdd_zero, map_one]
    have heq2 : ((1 : SemidihedralGroup (k - 3)), (1 : C n), dGen m ^ 2) =
        ((sdR k, (1 : C n), dGen m) ^ 2) * (uSD, (1 : C n), (1 : D m)) *
          ((uSD, (1 : C n), (1 : D m)) ^ (2 ^ (k - 2))) := by
      refine prod3_ext hu_half.symm (by simp) (by simp)
    rw [heq2]
    exact (sdGroupH k m n).mul_mem
      ((sdGroupH k m n).mul_mem ((sdGroupH k m n).pow_mem hz_mem 2) hu_mem)
      ((sdGroupH k m n).pow_mem hu_mem (2 ^ (k - 2)))
  exact nonempty_mulEquiv_groupH_of_variant hk hmk hnm hcard hgenTR ht_pow hr_pow hu_pow
    hconj_r hconj_ut hconj_ur (sdGroupH_def k m n) hc2_mem hd2_mem

end SemidihedralVariant

end Papers.arxiv_2406_01810

end
