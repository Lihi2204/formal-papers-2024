module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis, Carmine Monetta, "On
   neighborhoods in the enhanced power graph associated with a finite group", arXiv:2408.16545,
   https://arxiv.org/abs/2408.16545. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16545.Abelian
public import Papers.arxiv_2408_16545.Families
import PaperLib.GroupTheory.Finite.Carter
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.OddCyclicMaximal
import PaperLib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Main Characterization and Lower Bound for Enhanced Power Graph Neighborhoods

This module proves Proposition `pro:maxcyc`, Theorem `thm:main.cyc`, and Proposition `pro:nG`
from Lewis and Monetta (`arXiv:2408.16545`), together with intended-domain witness theorems, all
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_16545.maxCyclicNeighborhoodSize_eq_exponent_iff_of_cyclic_maximal`:
  Proposition `pro:maxcyc` characterizing `n_G = exp(G)` for finite `p`-groups of order
  `p ^ (α + 1)` admitting a cyclic subgroup of order `p ^ α`.
- `Papers.arxiv_2408_16545.le_maxCyclicNeighborhoodSize_of_not_cyclic_exp_dihedral`: structural
  lower bound `p ^ (α + 1) - p ^ α + p ^ (α - 1) ≤ n_G` whenever a finite `p`-group `G` of
  exponent `p ^ α` is neither cyclic, nor of exponent `p`, nor a dihedral `2`-group.
- `Papers.arxiv_2408_16545.maxCyclicNeighborhoodSize_eq_exponent_iff`: Theorem `thm:main.cyc`
  showing that a nontrivial finite `p`-group satisfies `n_G = exp(G)` if and only if it is cyclic,
  has exponent `p`, or is a dihedral `2`-group.
- `Papers.arxiv_2408_16545.le_maxCyclicNeighborhoodSize_of_exponent_lt`: Proposition `pro:nG`
  showing that `n_G > exp(G)` implies `n_G ≥ p ^ (α + 1) - p ^ α + p ^ (α - 1)`.
- `Papers.arxiv_2408_16545.witness_main_dihedral_eight`,
  `Papers.arxiv_2408_16545.witness_lower_bound_c9_c3`, and
  `Papers.arxiv_2408_16545.witness_cyclic_maximal_modular_27`: non-vacuity witnesses on
  intended finite `p`-groups.

## Source correspondence

Formalized from Mark L. Lewis and Carmine Monetta, *On neighborhoods in the enhanced power graph
associated with a finite group* (`arXiv:2408.16545`):

- Section `I`: Theorem `thm:main.cyc` and Proposition `pro:nG`.
- Section `C`, Subsection *Nonabelian `p`-groups*: Proposition `pro:maxcyc` and the proof of
  Theorem `thm:main.cyc`.
-/

namespace Papers.arxiv_2408_16545

public section

/-! ### Auxiliary `p`-group and dihedral subgroup lemmas -/

section Helpers

private lemma isMulCommutative_of_isCyclic {G : Type*} [Group G] [IsCyclic G] :
    IsMulCommutative G := by
  obtain ⟨g, hg⟩ := ‹IsCyclic G›
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := hg x
  obtain ⟨b, rfl⟩ := hg y
  rw [← zpow_add, add_comm, zpow_add]

private lemma not_isCyclic_of_exponent_lt_natCard {G : Type*} [Group G] [Finite G]
    (h : Monoid.exponent G < Nat.card G) : ¬ IsCyclic G := by
  intro hcyc
  obtain ⟨g, hg⟩ := hcyc
  have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
  have hord : orderOf g = Nat.card G := by
    rw [← Nat.card_zpowers, htop]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  have hdvd : Nat.card G ∣ Monoid.exponent G := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one g)
  have hpos : 0 < Monoid.exponent G := Nat.pos_of_ne_zero fun h0 ↦ by
    have hcard_dvd := Group.exponent_dvd_nat_card (G := G)
    rw [h0, zero_dvd_iff] at hcard_dvd
    exact Nat.card_pos.ne' hcard_dvd
  exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt h)

private lemma exists_overgroup_card_mul_prime {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) {S : Subgroup G} (hS : S < ⊤) :
    ∃ H : Subgroup G, S ≤ H ∧ (S.subgroupOf H).Normal ∧ Nat.card H = p * Nat.card S := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent G := hG.isNilpotent
  have hlt : S < Subgroup.normalizer (S : Set G) := Subgroup.lt_normalizer_of_lt_top hS
  let N : Subgroup G := Subgroup.normalizer (S : Set G)
  let SN : Subgroup N := S.subgroupOf N
  have hSN_norm : SN.Normal := Subgroup.normal_in_normalizer
  have hSN_lt : SN < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply ne_of_lt hlt
    apply le_antisymm (le_of_lt hlt)
    intro g hg
    have : (⟨g, hg⟩ : N) ∈ SN := htop.symm ▸ Subgroup.mem_top _
    exact this
  have hQ_nontriv : Nontrivial (N ⧸ SN) := by
    obtain ⟨x, hx⟩ : ∃ x : N, x ∉ SN := by
      by_contra hall
      push Not at hall
      exact (ne_of_lt hSN_lt) (eq_top_iff.mpr fun x _ ↦ hall x)
    exact ⟨⟨QuotientGroup.mk x, 1, fun h ↦ hx ((QuotientGroup.eq_one_iff x).mp h)⟩⟩
  have hQ_p : IsPGroup p (N ⧸ SN) := (hG.to_subgroup N).to_quotient SN
  have hp_dvd : p ∣ Nat.card (N ⧸ SN) := by
    obtain ⟨k, hk⟩ := hQ_p.exists_card_eq
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero] at hk
      exact absurd hk (ne_of_gt (Finite.one_lt_card_iff_nontrivial.mpr hQ_nontriv))
    rw [hk]
    exact dvd_pow_self p (by omega)
  have : Fintype (N ⧸ SN) := Fintype.ofFinite _
  obtain ⟨q, hq_ord⟩ :=
    exists_prime_orderOf_dvd_card (G := N ⧸ SN) p (by rwa [← Nat.card_eq_fintype_card])
  let KQ : Subgroup (N ⧸ SN) := Subgroup.zpowers q
  let KN : Subgroup N := KQ.comap (QuotientGroup.mk' SN)
  let H : Subgroup G := KN.map N.subtype
  have hSN_le_KN : SN ≤ KN := by
    intro x hx
    change QuotientGroup.mk x ∈ KQ
    rw [(QuotientGroup.eq_one_iff x).mpr hx]
    exact one_mem KQ
  have hS_le_H : S ≤ H := by
    intro x hx
    exact ⟨⟨x, Subgroup.le_normalizer hx⟩, hSN_le_KN hx, rfl⟩
  have hS_norm_H : (S.subgroupOf H).Normal := by
    refine ⟨fun x hx g ↦ ?_⟩
    rcases g with ⟨g, ⟨⟨g', hg'N⟩, _, rfl⟩⟩
    change g' * x.1 * g'⁻¹ ∈ S
    exact (Subgroup.mem_normalizer_iff.mp hg'N x.1).mp hx
  have hcard_KQ : Nat.card KQ = p := by
    rw [Nat.card_zpowers, hq_ord]
  have hcard_SN : Nat.card SN = Nat.card S :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, Subgroup.le_normalizer x.2⟩, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hcard_KN : Nat.card KN = p * Nat.card S := by
    let φ : KN →* KQ :=
      MonoidHom.codRestrict ((QuotientGroup.mk' SN).comp KN.subtype) KQ fun x ↦ x.2
    have hsurj : Function.Surjective φ := by
      rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective SN y
      exact ⟨⟨z, hy⟩, rfl⟩
    have hkerφ : φ.ker = SN.subgroupOf KN := by
      ext x
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
      exact QuotientGroup.eq_one_iff x.1
    have hcard_ker : Nat.card φ.ker = Nat.card SN := by
      rw [hkerφ]
      exact Nat.card_congr
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, hSN_le_KN x.2⟩, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hq_eq : Nat.card (KN ⧸ φ.ker) = Nat.card KQ :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
    have hmul := φ.ker.card_mul_index
    rw [Subgroup.index_eq_card, hq_eq, hcard_KQ, hcard_ker, hcard_SN, mul_comm] at hmul
    exact hmul.symm
  have hcard_H : Nat.card H = p * Nat.card S := by
    rw [← hcard_KN]
    exact (Nat.card_congr
      (Subgroup.equivMapOfInjective KN N.subtype Subtype.val_injective).toEquiv).symm
  exact ⟨H, hS_le_H, hS_norm_H, hcard_H⟩

private lemma maxCyclicNeighborhoodSize_bound_of_cyclic_maximal_not_dihedral
    {G : Type*} [Group G] {p α : ℕ} (hp : p.Prime)
    (hcard : Nat.card G = p ^ (α + 1)) (hnc : ¬ IsCyclic G) (hα : 2 ≤ α)
    {A : Subgroup G} [IsCyclic A] (hA_idx : A.index = p)
    (hnotD : p = 2 → ¬ Nonempty (G ≃* DihedralGroup (2 ^ α))) :
    p ^ (α + 1) - p ^ α + p ^ (α - 1) ≤ maxCyclicNeighborhoodSize G := by
  rcases IsPGroup.nonempty_mulEquiv_of_card_prime_pow_of_index_eq hp hcard hnc hA_idx with
    ⟨_, hP⟩ | ⟨hp2, _, hM⟩ | ⟨rfl, h4, hM⟩ | ⟨rfl, _, hD⟩ | ⟨rfl, _, hQ⟩ | ⟨rfl, h4, hS⟩
  · obtain ⟨e⟩ := hP
    have hswap :
        Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (α + 1 - 1))) ≃*
          Multiplicative (ZMod (p ^ α)) × Multiplicative (ZMod p) := by
      rw [Nat.add_sub_cancel]
      exact MulEquiv.prodComm
    rw [maxCyclicNeighborhoodSize_congr (e.trans hswap)]
    exact le_maxCyclicNeighborhoodSize_prod_prime_pow_prime hp hα
  · obtain ⟨e⟩ := hM
    rw [show α + 1 - 3 = α - 2 by omega] at e
    rw [maxCyclicNeighborhoodSize_congr e]
    exact le_maxCyclicNeighborhoodSize_modularMaximalCyclicGroup hp hα (fun h ↦ (hp2 h).elim)
  · obtain ⟨e⟩ := hM
    rw [show α + 1 - 3 = α - 2 by omega] at e
    rw [maxCyclicNeighborhoodSize_congr e]
    exact le_maxCyclicNeighborhoodSize_modularMaximalCyclicGroup Nat.prime_two hα (fun _ ↦ by omega)
  · rw [Nat.add_sub_cancel] at hD
    exact (hnotD rfl hD).elim
  · obtain ⟨e⟩ := hQ
    rw [show α + 1 - 2 = α - 1 by omega] at e
    rw [maxCyclicNeighborhoodSize_congr e]
    exact le_maxCyclicNeighborhoodSize_quaternionGroup_two_pow hα
  · obtain ⟨e⟩ := hS
    rw [show α + 1 - 4 = α - 3 by omega] at e
    rw [maxCyclicNeighborhoodSize_congr e]
    exact le_maxCyclicNeighborhoodSize_semidihedralGroup (by omega)

private lemma zpowers_eq_comap_dihedralRotations {H : Type*} [Group H] {α : ℕ} (hα : 2 ≤ α)
    (e : H ≃* DihedralGroup (2 ^ α)) {x : H} (hx : orderOf x = 2 ^ α) :
    Subgroup.zpowers x = (TauCeti.dihedralRotations (2 ^ α)).comap e.toMonoidHom := by
  have : NeZero (2 ^ α) := ⟨pow_ne_zero α (by decide)⟩
  have hfinite : Finite H := Finite.of_equiv _ e.symm.toEquiv
  have hmem : e x ∈ TauCeti.dihedralRotations (2 ^ α) := by
    cases h : e x with
    | r i => exact TauCeti.r_mem_dihedralRotations i
    | sr i =>
      have hord2 : orderOf (e x) = 2 := by
        rw [h]
        exact orderOf_eq_prime (sq (DihedralGroup.sr i) ▸ DihedralGroup.sr_mul_self i)
          (TauCeti.dihedralSr_ne_one i) (hp := ⟨Nat.prime_two⟩)
      have hord_eq : orderOf (e x) = 2 ^ α := by rw [MulEquiv.orderOf_eq, hx]
      have h4 : 4 ≤ 2 ^ α := by
        simpa [show (4 : ℕ) = 2 ^ 2 by decide] using
          Nat.pow_le_pow_right (by decide : 0 < 2) hα
      omega
  have hle : Subgroup.zpowers x ≤ (TauCeti.dihedralRotations (2 ^ α)).comap e.toMonoidHom :=
    Subgroup.zpowers_le.mpr hmem
  have hcard1 : (Subgroup.zpowers x : Set H).ncard = 2 ^ α :=
    (Nat.card_coe_set_eq _).symm.trans ((Nat.card_zpowers x).trans hx)
  have hcard2 : (((TauCeti.dihedralRotations (2 ^ α)).comap e.toMonoidHom : Subgroup H) :
      Set H).ncard = 2 ^ α := by
    let eR : (TauCeti.dihedralRotations (2 ^ α)).comap e.toMonoidHom ≃*
        TauCeti.dihedralRotations (2 ^ α) :=
      { toFun := fun g ↦ ⟨e g.1, g.2⟩
        invFun := fun g ↦ ⟨e.symm g.1, by simp [g.2]⟩
        left_inv := fun g ↦ Subtype.ext (e.symm_apply_apply g.1)
        right_inv := fun g ↦ Subtype.ext (e.apply_symm_apply g.1)
        map_mul' := fun g₁ g₂ ↦ Subtype.ext (map_mul e g₁.1 g₂.1) }
    rw [← Nat.card_coe_set_eq]
    change Nat.card ((TauCeti.dihedralRotations (2 ^ α)).comap e.toMonoidHom) = 2 ^ α
    rw [Nat.card_congr eR.toEquiv, TauCeti.card_dihedralRotations]
  apply SetLike.coe_injective
  refine Set.eq_of_subset_of_ncard_le (SetLike.coe_subset_coe.mpr hle) ?_ (Set.toFinite _)
  rw [hcard1, hcard2]

private lemma dihedral_extension_bound {K : Type*} [Group K] [Finite K] {α : ℕ} (hα : 2 ≤ α)
    (hexp : Monoid.exponent K = 2 ^ α) (H : Subgroup K) [hH_norm : H.Normal]
    (hH_idx : H.index = 2) (eH : H ≃* DihedralGroup (2 ^ α))
    {x : K} (hxH : x ∈ H) (hx_ord : orderOf x = 2 ^ α) :
    2 ^ (α + 1) - 2 ^ α + 2 ^ (α - 1) ≤ maxCyclicNeighborhoodSize K := by
  have : NeZero (2 ^ α) := ⟨pow_ne_zero α (by decide)⟩
  have h4 : 4 ≤ 2 ^ α := by
    simpa [show (4 : ℕ) = 2 ^ 2 by decide] using Nat.pow_le_pow_right (by decide : 0 < 2) hα
  have h2α_ne1 : 2 ^ α ≠ 1 := by omega
  have h2α_ne2 : 2 ^ α ≠ 2 := by omega
  have hxH_ord : orderOf (⟨x, hxH⟩ : H) = 2 ^ α := by
    rw [Subgroup.orderOf_mk, hx_ord]
  have hA_eq :
      Subgroup.zpowers (⟨x, hxH⟩ : H) =
        (TauCeti.dihedralRotations (2 ^ α)).comap eH.toMonoidHom :=
    zpowers_eq_comap_dihedralRotations hα eH hxH_ord
  have hchar := DihedralGroup.characteristic_dihedralRotations h2α_ne1 h2α_ne2
  have hx_norm : (Subgroup.zpowers x).Normal := by
    refine ⟨fun g hg k ↦ ?_⟩
    have hgH : g ∈ H := Subgroup.zpowers_le.mpr hxH hg
    have hgA : (⟨g, hgH⟩ : H) ∈ Subgroup.zpowers (⟨x, hxH⟩ : H) := by
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hg
      exact Subgroup.mem_zpowers_iff.mpr ⟨m, Subtype.ext (by simpa using hm)⟩
    let φ : MulAut H :=
      { toFun := fun h ↦ ⟨k * h.1 * k⁻¹, hH_norm.conj_mem h.1 h.2 k⟩
        invFun := fun h ↦ ⟨k⁻¹ * h.1 * k, by simpa using hH_norm.conj_mem h.1 h.2 k⁻¹⟩
        left_inv := fun h ↦ Subtype.ext (by group)
        right_inv := fun h ↦ Subtype.ext (by group)
        map_mul' := fun h₁ h₂ ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
    let ψ : MulAut (DihedralGroup (2 ^ α)) := eH.symm.trans (φ.trans eH)
    have hrot : eH ⟨g, hgH⟩ ∈ TauCeti.dihedralRotations (2 ^ α) := by
      have : (⟨g, hgH⟩ : H) ∈ (TauCeti.dihedralRotations (2 ^ α)).comap eH.toMonoidHom :=
        hA_eq ▸ hgA
      exact this
    have hψ_mem : ψ (eH ⟨g, hgH⟩) ∈ TauCeti.dihedralRotations (2 ^ α) := by
      have hfix : (TauCeti.dihedralRotations (2 ^ α)).comap ψ.symm.toMonoidHom =
          TauCeti.dihedralRotations (2 ^ α) := hchar.fixed ψ.symm
      rw [← hfix]
      change ψ.symm (ψ (eH ⟨g, hgH⟩)) ∈ TauCeti.dihedralRotations (2 ^ α)
      simpa using hrot
    have hφ_mem : φ ⟨g, hgH⟩ ∈ Subgroup.zpowers (⟨x, hxH⟩ : H) := by
      rw [hA_eq]
      change eH (φ ⟨g, hgH⟩) ∈ TauCeti.dihedralRotations (2 ^ α)
      simpa [ψ] using hψ_mem
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hφ_mem
    exact Subgroup.mem_zpowers_iff.mpr ⟨m, by simpa [φ] using congrArg Subtype.val hm⟩
  have hsq_mem : ∀ a : K, a ^ 2 ∈ Subgroup.zpowers x := by
    intro a
    have ha2H : a ^ 2 ∈ H := by
      have : Fintype (K ⧸ H) := Fintype.ofFinite _
      have hq : (QuotientGroup.mk a : K ⧸ H) ^ 2 = 1 := by
        rw [← show Fintype.card (K ⧸ H) = 2 by
          rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hH_idx]]
        exact pow_card_eq_one
      rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
    by_contra hnot
    have ha2_notA : (⟨a ^ 2, ha2H⟩ : H) ∉ Subgroup.zpowers (⟨x, hxH⟩ : H) := by
      intro hmem
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
      exact hnot (Subgroup.mem_zpowers_iff.mpr ⟨m, by simpa using congrArg Subtype.val hm⟩)
    have ha2_notRot : eH ⟨a ^ 2, ha2H⟩ ∉ TauCeti.dihedralRotations (2 ^ α) := by
      rw [hA_eq] at ha2_notA
      exact ha2_notA
    have hx_rot : eH ⟨x, hxH⟩ ∈ TauCeti.dihedralRotations (2 ^ α) := by
      have : (⟨x, hxH⟩ : H) ∈ (TauCeti.dihedralRotations (2 ^ α)).comap eH.toMonoidHom :=
        hA_eq ▸ Subgroup.mem_zpowers _
      exact this
    have hinv_eH : eH ⟨a ^ 2, ha2H⟩ * eH ⟨x, hxH⟩ * (eH ⟨a ^ 2, ha2H⟩)⁻¹ = (eH ⟨x, hxH⟩)⁻¹ :=
      TauCeti.conj_eq_inv_of_notMem_dihedralRotations ha2_notRot hx_rot
    have hinv : a ^ 2 * x * (a ^ 2)⁻¹ = x⁻¹ := by
      have hH_eq :
          (⟨a ^ 2, ha2H⟩ : H) * ⟨x, hxH⟩ * (⟨a ^ 2, ha2H⟩ : H)⁻¹ = (⟨x, hxH⟩ : H)⁻¹ := by
        apply eH.injective
        rw [map_mul, map_mul, map_inv, map_inv]
        exact hinv_eH
      simpa using congrArg Subtype.val hH_eq
    obtain ⟨u, hu⟩ := Subgroup.mem_zpowers_iff.mp (hx_norm.conj_mem x (Subgroup.mem_zpowers x) a)
    have hconj2 : a ^ 2 * x * (a ^ 2)⁻¹ = x ^ (u ^ 2) := by
      calc
        a ^ 2 * x * (a ^ 2)⁻¹ = a * (a * x * a⁻¹) * a⁻¹ := by rw [sq, mul_inv_rev]; group
        _ = a * x ^ u * a⁻¹ := by rw [← hu]
        _ = (a * x * a⁻¹) ^ u := conj_zpow.symm
        _ = (x ^ u) ^ u := by rw [← hu]
        _ = x ^ (u ^ 2) := by rw [← zpow_mul, sq]
    have hzpow_eq : x ^ (u ^ 2) = x ^ (-1 : ℤ) := by
      rw [← hconj2, hinv, zpow_neg_one]
    rw [zpow_eq_zpow_iff_modEq, hx_ord] at hzpow_eq
    have hdvd_pow : ((2 ^ α : ℕ) : ℤ) ∣ u ^ 2 - (-1) := Int.ModEq.dvd hzpow_eq.symm
    have h4_dvd_pow : (4 : ℤ) ∣ ((2 ^ α : ℕ) : ℤ) := by
      have : 4 ∣ 2 ^ α := by
        simpa [show (4 : ℕ) = 2 ^ 2 by decide] using Nat.pow_dvd_pow 2 hα
      exact_mod_cast this
    have h4_dvd : (4 : ℤ) ∣ u ^ 2 + 1 := by
      have := h4_dvd_pow.trans hdvd_pow
      simpa [sub_neg_eq_add] using this
    obtain ⟨q, hq⟩ := h4_dvd
    have hmod : (u % 4) * (u % 4) % 4 = (u ^ 2) % 4 := by
      rw [sq, ← Int.mul_emod]
    have hmod2 : (u ^ 2 + 1) % 4 = 0 := by omega
    have hu_range : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
    rcases hu_range with h0 | h1 | h2 | h3
    · rw [h0] at hmod; omega
    · rw [h1] at hmod; omega
    · rw [h2] at hmod; omega
    · rw [h3] at hmod; omega
  obtain ⟨a, ha_notH⟩ : ∃ a : K, a ∉ H := by
    by_contra hall
    push Not at hall
    have htop : H = ⊤ := eq_top_iff.mpr fun g _ ↦ hall g
    rw [htop, Subgroup.index_top] at hH_idx
    omega
  let bH : H := eH.symm (DihedralGroup.sr 0)
  let b : K := bH.1
  have hbH : b ∈ H := bH.2
  have hb_conj : b * x * b⁻¹ = x⁻¹ := by
    have hb_notRot : eH bH ∉ TauCeti.dihedralRotations (2 ^ α) := by
      simp [bH, TauCeti.sr_notMem_dihedralRotations]
    have hx_rot : eH ⟨x, hxH⟩ ∈ TauCeti.dihedralRotations (2 ^ α) := by
      have : (⟨x, hxH⟩ : H) ∈ (TauCeti.dihedralRotations (2 ^ α)).comap eH.toMonoidHom :=
        hA_eq ▸ Subgroup.mem_zpowers _
      exact this
    have hH_eq : bH * ⟨x, hxH⟩ * bH⁻¹ = (⟨x, hxH⟩ : H)⁻¹ := by
      apply eH.injective
      rw [map_mul, map_mul, map_inv, map_inv]
      exact TauCeti.conj_eq_inv_of_notMem_dihedralRotations hb_notRot hx_rot
    simpa [b] using congrArg Subtype.val hH_eq
  classical
  let c : K := if a * x * a⁻¹ = x⁻¹ then a * b else a
  have hc_notH : c ∉ H := by
    dsimp only [c]
    split_ifs
    · intro hab
      exact ha_notH (by simpa using H.mul_mem hab (H.inv_mem hbH))
    · exact ha_notH
  have hc_notX : c ∉ Subgroup.zpowers x := fun h ↦ hc_notH (Subgroup.zpowers_le.mpr hxH h)
  have hc_not_inv : c * x * c⁻¹ ≠ x⁻¹ := by
    dsimp only [c]
    split_ifs with hinv
    · have hcomm : (a * b) * x * (a * b)⁻¹ = x := by
        calc
          (a * b) * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ := by group
          _ = a * x⁻¹ * a⁻¹ := by rw [hb_conj]
          _ = (a * x * a⁻¹)⁻¹ := by group
          _ = (x⁻¹)⁻¹ := by rw [hinv]
          _ = x := inv_inv x
      rw [hcomm]
      intro hxx
      have hx2 : x ^ 2 = 1 := by
        rw [sq]
        calc
          x * x = x * x⁻¹ := by rw [← hxx]
          _ = 1 := mul_inv_cancel x
      have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hx2
      rw [hx_ord] at hdvd
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    · exact hinv
  let H' : Subgroup K := Subgroup.zpowers x ⊔ Subgroup.zpowers c
  have hx_mem_H' : x ∈ H' := Subgroup.mem_sup_left (Subgroup.mem_zpowers x)
  have hc_mem_H' : c ∈ H' := Subgroup.mem_sup_right (Subgroup.mem_zpowers c)
  have hX_le_H' : Subgroup.zpowers x ≤ H' := le_sup_left
  let A' : Subgroup H' := (Subgroup.zpowers x).subgroupOf H'
  have hA'_norm : A'.Normal := ⟨fun g hg k ↦ hx_norm.conj_mem g.1 hg k.1⟩
  have hA'_cyc : IsCyclic A' := by
    let eA' : Subgroup.zpowers x ≃* A' :=
      { toFun := fun g ↦ ⟨⟨g.1, hX_le_H' g.2⟩, g.2⟩
        invFun := fun g ↦ ⟨g.1.1, g.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact isCyclic_of_surjective eA' eA'.surjective
  have hA'_card : Nat.card A' = 2 ^ α := by
    let eA' : Subgroup.zpowers x ≃* A' :=
      { toFun := fun g ↦ ⟨⟨g.1, hX_le_H' g.2⟩, g.2⟩
        invFun := fun g ↦ ⟨g.1.1, g.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    rw [← Nat.card_congr eA'.toEquiv, Nat.card_zpowers, hx_ord]
  have hA'_idx : A'.index = 2 := by
    let q : H' ⧸ A' := QuotientGroup.mk ⟨c, hc_mem_H'⟩
    have hq_ne1 : q ≠ 1 := by
      intro h1
      exact hc_notX ((QuotientGroup.eq_one_iff (⟨c, hc_mem_H'⟩ : H')).mp h1)
    have hq_sq : q ^ 2 = 1 := by
      change QuotientGroup.mk ((⟨c, hc_mem_H'⟩ : H') ^ 2) = 1
      rw [QuotientGroup.eq_one_iff]
      exact hsq_mem c
    have hq_ord : orderOf q = 2 := orderOf_eq_prime hq_sq hq_ne1 (hp := ⟨Nat.prime_two⟩)
    have hgen : Subgroup.zpowers q = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨⟨g, hgH'⟩, rfl⟩ := QuotientGroup.mk_surjective y
      let M : Subgroup K := ((Subgroup.zpowers q).comap (QuotientGroup.mk' A')).map H'.subtype
      have hH'_le_M : H' ≤ M := by
        refine sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_)
        · refine ⟨⟨x, hx_mem_H'⟩, ?_, rfl⟩
          change QuotientGroup.mk (⟨x, hx_mem_H'⟩ : H') ∈ Subgroup.zpowers q
          have : (QuotientGroup.mk (⟨x, hx_mem_H'⟩ : H') : H' ⧸ A') = 1 :=
            (QuotientGroup.eq_one_iff (N := A') (⟨x, hx_mem_H'⟩ : H')).mpr (Subgroup.mem_zpowers x)
          rw [this]
          exact one_mem _
        · exact ⟨⟨c, hc_mem_H'⟩, Subgroup.mem_zpowers q, rfl⟩
      obtain ⟨g', hg'mem, hg'eq⟩ := hH'_le_M hgH'
      have hsub_eq : g' = ⟨g, hgH'⟩ := Subtype.ext hg'eq
      rw [← hsub_eq]
      exact hg'mem
    rw [Subgroup.index_eq_card, ← Nat.card_congr Subgroup.topEquiv.toEquiv, ← hgen,
      Nat.card_zpowers, hq_ord]
  have hH'_card : Nat.card H' = 2 ^ (α + 1) := by
    have hmul := A'.card_mul_index
    rw [hA'_card, hA'_idx, ← pow_succ] at hmul
    exact hmul.symm
  have hH'_exp : Monoid.exponent H' ≤ 2 ^ α := by
    have hdvd : Monoid.exponent H' ∣ Monoid.exponent K :=
      Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦
        Subtype.ext (by simpa using Monoid.pow_exponent_eq_one g.1)
    rw [hexp] at hdvd
    exact Nat.le_of_dvd (pow_pos (by decide) α) hdvd
  have hH'_nc : ¬ IsCyclic H' := by
    apply not_isCyclic_of_exponent_lt_natCard
    rw [hH'_card, pow_succ]
    have hpos : 0 < 2 ^ α := pow_pos (by decide) α
    omega
  have hH'_notD : ¬ Nonempty (H' ≃* DihedralGroup (2 ^ α)) := by
    rintro ⟨e'⟩
    have hxH'_ord : orderOf (⟨x, hx_mem_H'⟩ : H') = 2 ^ α := by
      rw [Subgroup.orderOf_mk, hx_ord]
    have hA'_eq :
        Subgroup.zpowers (⟨x, hx_mem_H'⟩ : H') =
          (TauCeti.dihedralRotations (2 ^ α)).comap e'.toMonoidHom :=
      zpowers_eq_comap_dihedralRotations hα e' hxH'_ord
    have hc_notRot : e' ⟨c, hc_mem_H'⟩ ∉ TauCeti.dihedralRotations (2 ^ α) := by
      intro hmem
      have : (⟨c, hc_mem_H'⟩ : H') ∈ Subgroup.zpowers (⟨x, hx_mem_H'⟩ : H') := by
        rw [hA'_eq]
        exact hmem
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp this
      exact hc_notX (Subgroup.mem_zpowers_iff.mpr ⟨m, by simpa using congrArg Subtype.val hm⟩)
    have hx_rot : e' ⟨x, hx_mem_H'⟩ ∈ TauCeti.dihedralRotations (2 ^ α) := by
      have : (⟨x, hx_mem_H'⟩ : H') ∈ (TauCeti.dihedralRotations (2 ^ α)).comap e'.toMonoidHom :=
        hA'_eq ▸ Subgroup.mem_zpowers _
      exact this
    have hH'_eq :
        (⟨c, hc_mem_H'⟩ : H') * ⟨x, hx_mem_H'⟩ * (⟨c, hc_mem_H'⟩ : H')⁻¹ =
          (⟨x, hx_mem_H'⟩ : H')⁻¹ := by
      apply e'.injective
      rw [map_mul, map_mul, map_inv, map_inv]
      exact TauCeti.conj_eq_inv_of_notMem_dihedralRotations hc_notRot hx_rot
    exact hc_not_inv (by simpa using congrArg Subtype.val hH'_eq)
  have : Nontrivial H' := Finite.one_lt_card_iff_nontrivial.mp (by rw [hH'_card]; omega)
  have hbound : 2 ^ (α + 1) - 2 ^ α + 2 ^ (α - 1) ≤ maxCyclicNeighborhoodSize H' :=
    maxCyclicNeighborhoodSize_bound_of_cyclic_maximal_not_dihedral
      Nat.prime_two hH'_card hH'_nc hα hA'_idx (fun _ ↦ hH'_notD)
  exact hbound.trans (maxCyclicNeighborhoodSize_subgroup_le H')

end Helpers

/-! ### Proposition `pro:maxcyc`, Theorem `thm:main.cyc`, and Proposition `pro:nG` -/

section MainResults

/-- Proposition `pro:maxcyc`: Let `p` be a prime and `G` a `p`-group of order `p ^ (α + 1)`
admitting a cyclic subgroup of order `p ^ α`. Then `n_G = exp(G)` if and only if `G` is cyclic,
has exponent `p`, or is isomorphic to `DihedralGroup (2 ^ α)` (with `p = 2`). -/
theorem maxCyclicNeighborhoodSize_eq_exponent_iff_of_cyclic_maximal {G : Type*} [Group G]
    {p α : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ (α + 1))
    (hcyc : ∃ A : Subgroup G, IsCyclic A ∧ Nat.card A = p ^ α) :
    maxCyclicNeighborhoodSize G = Monoid.exponent G ↔
      IsCyclic G ∨ Monoid.exponent G = p ∨
        (p = 2 ∧ Nonempty (G ≃* DihedralGroup (2 ^ α))) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hcard]
    calc
      1 < 2 := by decide
      _ ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (α + 1) := Nat.pow_le_pow_right hp.pos (Nat.succ_le_succ (Nat.zero_le α)))
  constructor
  · intro heq
    by_cases hcomm : IsMulCommutative G
    · rcases (maxCyclicNeighborhoodSize_eq_exponent_iff_of_abelian hp hG).mp heq with
        hGcyc | hEA
      · exact Or.inl hGcyc
      · right; left
        have hdvd : Monoid.exponent G ∣ p :=
          Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ hEA.pow_eq_one (Subgroup.mem_top x)
        have hlt1 : 1 < Monoid.exponent G := Monoid.one_lt_exponent
        exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (by omega)
    · rcases classification_nonabelian_cyclic_maximal hp hcomm hcard hcyc with
        ⟨hodd, h22, h23⟩
      by_cases hp2 : p = 2
      · subst hp2
        have hα2 : 2 ≤ α := by
          by_contra hlt
          have hαle : α ≤ 1 := by omega
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hαle with rfl | rfl
          · have h2 : Nat.card G = 2 := by simpa using hcard
            have : IsCyclic G := isCyclic_of_prime_card h2
            exact hcomm isMulCommutative_of_isCyclic
          · have h4 : Nat.card G = 4 := by simpa using hcard
            have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
            have hcomm4 : IsMulCommutative G :=
              IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by simpa using h4)
            exact hcomm hcomm4
        rcases eq_or_lt_of_le hα2 with rfl | hα3
        · rcases h22 rfl rfl with hD | hQ
          · exact Or.inr (Or.inr ⟨rfl, hD⟩)
          · obtain ⟨eQ⟩ := hQ
            have hlt : Monoid.exponent (QuaternionGroup 2) <
                maxCyclicNeighborhoodSize (QuaternionGroup 2) := by
              simpa using
                exponent_lt_maxCyclicNeighborhoodSize_quaternionGroup_two_pow (α := 2) le_rfl
            rw [← maxCyclicNeighborhoodSize_congr eQ, ← Monoid.exponent_eq_of_mulEquiv eQ] at hlt
            omega
        · rcases h23 rfl hα3 with hM | hD | hQ | hS
          · obtain ⟨eM⟩ := hM
            have hlt := exponent_lt_maxCyclicNeighborhoodSize_modularMaximalCyclicGroup
              Nat.prime_two (by omega : 2 ≤ α) (fun _ ↦ hα3)
            rw [← maxCyclicNeighborhoodSize_congr eM, ← Monoid.exponent_eq_of_mulEquiv eM] at hlt
            omega
          · exact Or.inr (Or.inr ⟨rfl, hD⟩)
          · obtain ⟨eQ⟩ := hQ
            have hlt := exponent_lt_maxCyclicNeighborhoodSize_quaternionGroup_two_pow hα2
            rw [← maxCyclicNeighborhoodSize_congr eQ, ← Monoid.exponent_eq_of_mulEquiv eQ] at hlt
            omega
          · obtain ⟨eS⟩ := hS
            have hlt := exponent_lt_maxCyclicNeighborhoodSize_semidihedralGroup hα3
            rw [← maxCyclicNeighborhoodSize_congr eS, ← Monoid.exponent_eq_of_mulEquiv eS] at hlt
            omega
      · obtain ⟨hα2, ⟨eM⟩⟩ := hodd hp2
        have hlt := exponent_lt_maxCyclicNeighborhoodSize_modularMaximalCyclicGroup hp hα2
          (fun h ↦ (hp2 h).elim)
        rw [← maxCyclicNeighborhoodSize_congr eM, ← Monoid.exponent_eq_of_mulEquiv eM] at hlt
        omega
  · rintro (hGcyc | hexp_p | ⟨rfl, ⟨eD⟩⟩)
    · exact maxCyclicNeighborhoodSize_eq_exponent_of_isCyclic
    · rw [hexp_p]
      exact maxCyclicNeighborhoodSize_eq_prime_of_exponent_eq_prime hp hG hexp_p
    · rw [maxCyclicNeighborhoodSize_congr eD, Monoid.exponent_eq_of_mulEquiv eD]
      exact maxCyclicNeighborhoodSize_dihedralGroup_two_pow α

/-- Structural lower bound: if a finite `p`-group `G` of exponent `p ^ α` is neither cyclic, nor
of exponent `p`, nor a dihedral `2`-group, then `p ^ (α + 1) - p ^ α + p ^ (α - 1) ≤ n_G`. -/
theorem le_maxCyclicNeighborhoodSize_of_not_cyclic_exp_dihedral {G : Type*} [Group G] [Finite G]
    {p α : ℕ} (hp : p.Prime) (hG : IsPGroup p G) (hexp : Monoid.exponent G = p ^ α)
    (hnc : ¬ IsCyclic G) (hneq : Monoid.exponent G ≠ p)
    (hnotD : p = 2 → ¬ ∃ β : ℕ, Nonempty (G ≃* DihedralGroup (2 ^ β))) :
    p ^ (α + 1) - p ^ α + p ^ (α - 1) ≤ maxCyclicNeighborhoodSize G := by
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hexp
    have hsub : Subsingleton G := ⟨fun a b ↦ by
      have ha := Monoid.pow_exponent_eq_one a
      have hb := Monoid.pow_exponent_eq_one b
      rw [hexp, pow_one] at ha hb
      exact ha.trans hb.symm⟩
    exact hnc inferInstance
  have hα1 : α ≠ 1 := by
    intro h1
    rw [h1, pow_one] at hexp
    exact hneq hexp
  have hα2 : 2 ≤ α := by omega
  obtain ⟨x, hx_ord⟩ := exists_orderOf_eq_exponent_of_isPGroup hp hG
  rw [hexp] at hx_ord
  have hX_lt : Subgroup.zpowers x < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    exact hnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, htop⟩)
  obtain ⟨H, hX_le_H, _, hH_card⟩ := exists_overgroup_card_mul_prime hp hG hX_lt
  rw [Nat.card_zpowers, hx_ord, ← pow_succ'] at hH_card
  have hH_exp_le : Monoid.exponent H ≤ p ^ α := by
    have hdvd : Monoid.exponent H ∣ Monoid.exponent G :=
      Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦
        Subtype.ext (by simpa using Monoid.pow_exponent_eq_one g.1)
    rw [hexp] at hdvd
    exact Nat.le_of_dvd (pow_pos hp.pos α) hdvd
  have hH_nc : ¬ IsCyclic H := by
    apply not_isCyclic_of_exponent_lt_natCard
    rw [hH_card, pow_succ]
    have hpos : 0 < p ^ α := pow_pos hp.pos α
    have h2 : 2 ≤ p := hp.two_le
    nlinarith
  let A : Subgroup H := (Subgroup.zpowers x).subgroupOf H
  have : IsCyclic A := by
    let eA : Subgroup.zpowers x ≃* A :=
      { toFun := fun g ↦ ⟨⟨g.1, hX_le_H g.2⟩, g.2⟩
        invFun := fun g ↦ ⟨g.1.1, g.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact isCyclic_of_surjective eA eA.surjective
  have hA_card : Nat.card A = p ^ α := by
    let eA : Subgroup.zpowers x ≃* A :=
      { toFun := fun g ↦ ⟨⟨g.1, hX_le_H g.2⟩, g.2⟩
        invFun := fun g ↦ ⟨g.1.1, g.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    rw [← Nat.card_congr eA.toEquiv, Nat.card_zpowers, hx_ord]
  have hA_idx : A.index = p := by
    have hmul := A.card_mul_index
    rw [hA_card, hH_card, pow_succ] at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos α) hmul
  have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hH_card]
    calc
      1 < 2 ^ 3 := by decide
      _ ≤ p ^ (α + 1) :=
        (Nat.pow_le_pow_left hp.two_le 3).trans (Nat.pow_le_pow_right hp.pos (by omega)))
  by_cases hHD : p = 2 ∧ Nonempty (H ≃* DihedralGroup (2 ^ α))
  · rcases hHD with ⟨rfl, ⟨eH⟩⟩
    have hH_lt : H < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      exact hnotD rfl ⟨α,
        ⟨(Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr htop.symm)).trans eH⟩⟩
    obtain ⟨K, hH_le_K, hHK_norm, hK_card⟩ :=
      exists_overgroup_card_mul_prime Nat.prime_two hG hH_lt
    have hK_exp : Monoid.exponent K = 2 ^ α := by
      have hdvd1 : 2 ^ α ∣ Monoid.exponent K := by
        rw [← hx_ord,
          ← Subgroup.orderOf_mk (H := K) x (hH_le_K (hX_le_H (Subgroup.mem_zpowers x)))]
        exact orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one _)
      have hdvd2 : Monoid.exponent K ∣ 2 ^ α := by
        rw [← hexp]
        exact Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦
          Subtype.ext (by simpa using Monoid.pow_exponent_eq_one g.1)
      exact Nat.dvd_antisymm hdvd2 hdvd1
    let HK : Subgroup K := H.subgroupOf K
    have : HK.Normal := hHK_norm
    let eHK : HK ≃* H :=
      { toFun := fun g ↦ ⟨g.1.1, g.2⟩
        invFun := fun g ↦ ⟨⟨g.1, hH_le_K g.2⟩, g.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    have hHK_idx : HK.index = 2 := by
      have hmul := HK.card_mul_index
      rw [Nat.card_congr eHK.toEquiv, hK_card, mul_comm (Nat.card H)] at hmul
      exact Nat.eq_of_mul_eq_mul_right (by rw [hH_card]; exact pow_pos (by decide) _) hmul
    have hxK_mem : (⟨x, hH_le_K (hX_le_H (Subgroup.mem_zpowers x))⟩ : K) ∈ HK :=
      hX_le_H (Subgroup.mem_zpowers x)
    have hxK_ord : orderOf (⟨x, hH_le_K (hX_le_H (Subgroup.mem_zpowers x))⟩ : K) = 2 ^ α := by
      rw [Subgroup.orderOf_mk, hx_ord]
    have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (by
      rw [hK_card, hH_card]
      have : 1 < 2 ^ (α + 1) := Nat.one_lt_pow (by omega) (by decide)
      omega)
    exact (dihedral_extension_bound hα2 hK_exp HK hHK_idx (eHK.trans eH) hxK_mem hxK_ord).trans
      (maxCyclicNeighborhoodSize_subgroup_le K)
  · have hbound : p ^ (α + 1) - p ^ α + p ^ (α - 1) ≤ maxCyclicNeighborhoodSize H :=
      maxCyclicNeighborhoodSize_bound_of_cyclic_maximal_not_dihedral
        hp hH_card hH_nc hα2 hA_idx (fun hp2 hD ↦ hHD ⟨hp2, hD⟩)
    exact hbound.trans (maxCyclicNeighborhoodSize_subgroup_le H)

/-- Theorem `thm:main.cyc`: Let `G` be a nontrivial finite `p`-group. Then `n_G = exp(G)` if and
only if `G` is cyclic, has exponent `p`, or is a dihedral `2`-group. -/
theorem maxCyclicNeighborhoodSize_eq_exponent_iff {G : Type*} [Group G] [Finite G]
    [Nontrivial G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    maxCyclicNeighborhoodSize G = Monoid.exponent G ↔
      IsCyclic G ∨ Monoid.exponent G = p ∨
        (p = 2 ∧ ∃ α : ℕ, Nonempty (G ≃* DihedralGroup (2 ^ α))) := by
  constructor
  · intro heq
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨hnc, hneq, hnotD⟩
    obtain ⟨α, hexp⟩ := exists_exponent_eq_pow_of_isPGroup hp hG
    have hα2 : 2 ≤ α := by
      have hlt1 : 1 < Monoid.exponent G := Monoid.one_lt_exponent
      have h0 : α ≠ 0 := fun h ↦ by rw [h, pow_zero] at hexp; omega
      have h1 : α ≠ 1 := fun h ↦ hneq (by rw [h, pow_one] at hexp; exact hexp)
      omega
    have hle := le_maxCyclicNeighborhoodSize_of_not_cyclic_exp_dihedral
      hp hG hexp hnc hneq (fun hp2 ⟨β, hβ⟩ ↦ (hnotD hp2 β).false hβ.some)
    have h2le : 2 * p ^ α ≤ p ^ (α + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right (p ^ α) hp.two_le
    have hpos : 0 < p ^ (α - 1) := pow_pos hp.pos (α - 1)
    omega
  · rintro (hcyc | hexp_p | ⟨rfl, α, ⟨eD⟩⟩)
    · exact maxCyclicNeighborhoodSize_eq_exponent_of_isCyclic
    · rw [hexp_p]
      exact maxCyclicNeighborhoodSize_eq_prime_of_exponent_eq_prime hp hG hexp_p
    · rw [maxCyclicNeighborhoodSize_congr eD, Monoid.exponent_eq_of_mulEquiv eD]
      exact maxCyclicNeighborhoodSize_dihedralGroup_two_pow α

/-- Proposition `pro:nG`: Let `G` be a finite `p`-group of exponent `p ^ α` satisfying
`n_G > exp(G)`. Then `n_G ≥ p ^ (α + 1) - p ^ α + p ^ (α - 1)`. -/
theorem le_maxCyclicNeighborhoodSize_of_exponent_lt {G : Type*} [Group G] [Finite G]
    {p α : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (hexp : Monoid.exponent G = p ^ α)
    (hlt : Monoid.exponent G < maxCyclicNeighborhoodSize G) :
    p ^ (α + 1) - p ^ α + p ^ (α - 1) ≤ maxCyclicNeighborhoodSize G := by
  have : Nontrivial G := by
    rcases subsingleton_or_nontrivial G with hsub | hnontriv
    · have h0 : maxCyclicNeighborhoodSize G = 0 := by
        have hempty : {x : G | x ≠ 1} = ∅ :=
          Set.eq_empty_of_forall_notMem fun x h ↦ h (Subsingleton.elim x 1)
        simp [maxCyclicNeighborhoodSize_def, hempty]
      omega
    · exact hnontriv
  have hne : maxCyclicNeighborhoodSize G ≠ Monoid.exponent G := ne_of_gt hlt
  have hnot : ¬ (IsCyclic G ∨ Monoid.exponent G = p ∨
      (p = 2 ∧ ∃ β : ℕ, Nonempty (G ≃* DihedralGroup (2 ^ β)))) :=
    mt (maxCyclicNeighborhoodSize_eq_exponent_iff hp hG).mpr hne
  push Not at hnot
  rcases hnot with ⟨hnc, hneq, hnotD⟩
  exact le_maxCyclicNeighborhoodSize_of_not_cyclic_exp_dihedral
    hp hG hexp hnc hneq (fun hp2 ⟨β, hβ⟩ ↦ (hnotD hp2 β).false hβ.some)

end MainResults

/-! ### Non-vacuity witnesses on intended finite `p`-groups -/

section Witnesses

/-- Non-vacuity witness for Theorem `thm:main.cyc`: `DihedralGroup 4` (order `8`) is a
nonabelian finite `2`-group of exponent `4` with `n_G = exp(G) = 4`. -/
theorem witness_main_dihedral_eight :
    IsPGroup 2 (DihedralGroup 4) ∧
      ¬ IsCyclic (DihedralGroup 4) ∧
      Monoid.exponent (DihedralGroup 4) = 4 ∧
      maxCyclicNeighborhoodSize (DihedralGroup 4) = 4 := by
  have hP : IsPGroup 2 (DihedralGroup 4) :=
    IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; decide)
  have hexp : Monoid.exponent (DihedralGroup 4) = 4 :=
    exponent_dihedralGroup_two_pow (α := 2) (by decide)
  have hn : maxCyclicNeighborhoodSize (DihedralGroup 4) = 4 := by
    simpa [hexp] using maxCyclicNeighborhoodSize_dihedralGroup_two_pow 2
  have hnc : ¬ IsCyclic (DihedralGroup 4) :=
    not_isCyclic_of_exponent_lt_natCard (by rw [hexp, DihedralGroup.nat_card]; decide)
  exact ⟨hP, hnc, hexp, hn⟩

/-- Non-vacuity witness for Proposition `pro:nG`: `C_9 × C_3` (order `27`) is a finite `3`-group
of exponent `9` satisfying `n_G > exp(G)` and attaining the sharp lower bound `21`. -/
theorem witness_lower_bound_c9_c3 :
    IsPGroup 3 (Multiplicative (ZMod 9) × Multiplicative (ZMod 3)) ∧
      Monoid.exponent (Multiplicative (ZMod 9) × Multiplicative (ZMod 3)) = 3 ^ 2 ∧
      Monoid.exponent (Multiplicative (ZMod 9) × Multiplicative (ZMod 3)) <
        maxCyclicNeighborhoodSize (Multiplicative (ZMod 9) × Multiplicative (ZMod 3)) ∧
      maxCyclicNeighborhoodSize (Multiplicative (ZMod 9) × Multiplicative (ZMod 3)) =
        3 ^ 3 - 3 ^ 2 + 3 := by
  let G := Multiplicative (ZMod 9) × Multiplicative (ZMod 3)
  have hcard : Nat.card G = 3 ^ 3 := by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod]
    decide
  have hP : IsPGroup 3 G := IsPGroup.of_card hcard
  have hexp : Monoid.exponent G = 3 ^ 2 := by
    refine Nat.dvd_antisymm ?_ ?_
    · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ Prod.ext ?_ ?_
      · change g.1 ^ 9 = 1
        rw [← ofAdd_toAdd g.1, ← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
        have h9 : (9 : ZMod 9) = 0 := by decide
        rw [h9, zero_mul, ofAdd_zero]
      · change g.2 ^ 9 = 1
        rw [← ofAdd_toAdd g.2, ← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
        have h9 : (9 : ZMod 3) = 0 := by decide
        rw [h9, zero_mul, ofAdd_zero]
    · let g : G := (Multiplicative.ofAdd 1, 1)
      have hord : orderOf g = 9 := by
        rw [orderOf_eq_iff (by decide)]
        refine ⟨?_, fun m hlt hm ↦ ?_⟩
        · refine Prod.ext ?_ (one_pow 9)
          change Multiplicative.ofAdd (1 : ZMod 9) ^ 9 = 1
          rw [← ofAdd_nsmul]; decide
        · intro h
          have h1 := congrArg Prod.fst h
          change Multiplicative.ofAdd (1 : ZMod 9) ^ m = 1 at h1
          rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one] at h1
          have hz : (m : ZMod 9) = 0 := Multiplicative.ofAdd.injective h1
          have hdvd : 9 ∣ m := (ZMod.natCast_eq_zero_iff m 9).mp hz
          exact absurd (Nat.le_of_dvd hm hdvd) (not_le_of_gt hlt)
      have hdvd : orderOf g ∣ Monoid.exponent G :=
        orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one g)
      simpa [hord] using hdvd
  have hn : maxCyclicNeighborhoodSize G = 3 ^ 3 - 3 ^ 2 + 3 :=
    maxCyclicNeighborhoodSize_prod_prime_sq_prime Nat.prime_three
  have hlt : Monoid.exponent G < maxCyclicNeighborhoodSize G := by
    rw [hexp, hn]; decide
  exact ⟨hP, hexp, hlt, hn⟩

/-- Non-vacuity witness for Proposition `pro:maxcyc`: `ModularMaximalCyclicGroup 3 0` (order `27`)
is a nonabelian `3`-group with a cyclic maximal subgroup of order `9`, exponent `9`, and
`n_G > exp(G)`. -/
theorem witness_cyclic_maximal_modular_27 :
    Nat.card (ModularMaximalCyclicGroup 3 0) = 3 ^ 3 ∧
      (∃ A : Subgroup (ModularMaximalCyclicGroup 3 0), IsCyclic A ∧ Nat.card A = 3 ^ 2) ∧
      Monoid.exponent (ModularMaximalCyclicGroup 3 0) = 9 ∧
      Monoid.exponent (ModularMaximalCyclicGroup 3 0) <
        maxCyclicNeighborhoodSize (ModularMaximalCyclicGroup 3 0) := by
  have hcard : Nat.card (ModularMaximalCyclicGroup 3 0) = 3 ^ 3 :=
    ModularMaximalCyclicGroup.nat_card 3 0
  let A : Subgroup (ModularMaximalCyclicGroup 3 0) := SplitMetacyclicGroup.baseSubgroup _ _ _ _
  have hA_card : Nat.card A = 3 ^ 2 := by
    have hmul := A.card_mul_index
    rw [SplitMetacyclicGroup.index_baseSubgroup, hcard] at hmul
    omega
  have hexp : Monoid.exponent (ModularMaximalCyclicGroup 3 0) = 9 := by
    simpa using exponent_modularMaximalCyclicGroup (p := 3) (k := 0) Nat.prime_three
  have hlt := exponent_lt_maxCyclicNeighborhoodSize_modularMaximalCyclicGroup
    (p := 3) (α := 2) Nat.prime_three le_rfl (by decide)
  exact ⟨hcard, ⟨A, inferInstance, hA_card⟩, hexp, hlt⟩

end Witnesses

end

end Papers.arxiv_2408_16545
