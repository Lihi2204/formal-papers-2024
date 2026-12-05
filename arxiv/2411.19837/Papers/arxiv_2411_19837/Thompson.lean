module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan Farrell, Chris Parker, "The
   connectivity of the normalising and permuting graph of a finite soluble group",
   arXiv:2411.19837, https://arxiv.org/abs/2411.19837. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.FixedPointFree
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Sylow

import PaperLib.GroupTheory.Finite.Fitting
import PaperLib.GroupTheory.PGroup.ElemAbelian
import Papers.arxiv_2411_19837.AschbacherAbelian

/-!
# Thompson's Nilpotency Lemma for Finite Soluble Groups

This module formalizes Thompson's theorem for finite soluble groups (under standard Lean axioms,
via the abelian case of Aschbacher's fixed-point lemma from `AschbacherAbelian.lean`), together
with the coprime fixed-point-free quotient, centralizer-lifting, and invariant-Sylow lemmas used
in Farrell and Parker (2024):

1. `fixedPointFree_quotient_of_fixedPointFree`: a fixed-point-free automorphism
   of a finite group induces a fixed-point-free automorphism on the quotient by any invariant
   normal subgroup.
2. `fixedPointFree_conj_lifts_centralizer`: coprime centralizer lifting for an element acting
   fixed-point-freely on a normal subgroup $F \le Z$ and trivially on $Z / F$.
3. `coprime_orderOf_natCard_of_fixedPointFree` and `exists_invariant_sylow_of_fixedPointFree`: a
   fixed-point-free automorphism of prime order $r$ satisfies $\gcd(r, |G|) = 1$ and stabilizes a
   Sylow $q$-subgroup for every prime $q$.
4. `isNilpotent_of_fixedPointFree_prime_order`: if a finite soluble group admits a
   fixed-point-free automorphism of prime order, then it is nilpotent.
5. `isNilpotent_subgroup_of_fixedPointFree_conj`: subgroup-conjugation corollary of Thompson's
   lemma.

## Source correspondence

* `Normalising_and_Permuting_Graphs.tex`:
  - Lemma `\label{Thompson}` (under the standing finite-soluble convention):
    `isNilpotent_of_fixedPointFree_prime_order` and `isNilpotent_subgroup_of_fixedPointFree_conj`.
  - Coprime centralizer lifting used in Lemma `\label{yF normal}`:
    `fixedPointFree_conj_lifts_centralizer`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_19837

open Subgroup
open scoped commutatorElement

/-! ### 1. Induced Automorphisms on Invariant Subgroups and Quotients -/

private def restrictAut {G : Type*} [Group G] (H : Subgroup G) (α : MulAut G)
    (hH : H.map α.toMonoidHom = H) : MulAut ↥H where
  toFun x := ⟨α x.1, by have hx := Subgroup.mem_map_of_mem α.toMonoidHom x.2; rwa [hH] at hx⟩
  invFun x := ⟨α⁻¹ x.1, by
    have hx : x.1 ∈ H.map α.toMonoidHom := by rw [hH]; exact x.2
    rcases Subgroup.mem_map.mp hx with ⟨y, hy, hyx⟩
    have hy' : α⁻¹ x.1 = y := by rw [← hyx]; exact α.symm_apply_apply y
    exact hy' ▸ hy⟩
  left_inv x := Subtype.ext (α.symm_apply_apply x.1)
  right_inv x := Subtype.ext (α.apply_symm_apply x.1)
  map_mul' x y := Subtype.ext (map_mul α x.1 y.1)

private theorem restrictAut_apply {G : Type*} [Group G] (H : Subgroup G) (α : MulAut G)
    (hH : H.map α.toMonoidHom = H) (x : ↥H) : (restrictAut H α hH x).1 = α x.1 := by
  rfl

private theorem restrictAut_pow_apply {G : Type*} [Group G] (H : Subgroup G) (α : MulAut G)
    (hH : H.map α.toMonoidHom = H) (k : ℕ) (x : ↥H) :
    ((restrictAut H α hH ^ k) x).1 = (α ^ k) x.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, restrictAut_apply, ih, pow_succ', MulAut.mul_apply]

private theorem map_eq_of_mem_zpowers {G : Type*} [Group G] {H : Subgroup G} {α : MulAut G}
    (hH : H.map α.toMonoidHom = H) {β : MulAut G} (hβ : β ∈ Subgroup.zpowers α) :
    H.map β.toMonoidHom = H := by
  let stab : Subgroup (MulAut G) :=
    { carrier := {γ : MulAut G | H.map γ.toMonoidHom = H}
      one_mem' := Subgroup.map_id H
      mul_mem' := fun {γ₁ γ₂} h₁ h₂ ↦ by
        change H.map (γ₁.toMonoidHom.comp γ₂.toMonoidHom) = H
        rw [← Subgroup.map_map, h₂, h₁]
      inv_mem' := fun {γ} hγ ↦ by
        have hcomp : γ⁻¹.toMonoidHom.comp γ.toMonoidHom = MonoidHom.id G := by
          ext x; exact γ.symm_apply_apply x
        calc H.map γ⁻¹.toMonoidHom = (H.map γ.toMonoidHom).map γ⁻¹.toMonoidHom := by rw [hγ]
          _ = H.map (γ⁻¹.toMonoidHom.comp γ.toMonoidHom) := Subgroup.map_map _ _ _
          _ = H := by rw [hcomp, Subgroup.map_id] }
  exact (Subgroup.zpowers_le (H := stab)).mpr hH hβ

private theorem nontrivial_of_ne_bot {G : Type*} [Group G] {H : Subgroup G} (hH : H ≠ ⊥) :
    Nontrivial ↥H := by
  obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH
  exact ⟨⟨x, 1, hx⟩⟩

private def quotientAut {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (α : MulAut G)
    (hN : N.map α.toMonoidHom = N) : MulAut (G ⧸ N) :=
  QuotientGroup.congr N N α hN

private theorem quotientAut_mk {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (α : MulAut G)
    (hN : N.map α.toMonoidHom = N) (g : G) :
    quotientAut N α hN (g : G ⧸ N) = (α g : G ⧸ N) := by
  rfl

private theorem quotientAut_pow_mk {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (α : MulAut G) (hN : N.map α.toMonoidHom = N) (k : ℕ) (g : G) :
    (quotientAut N α hN ^ k) (g : G ⧸ N) = ((α ^ k) g : G ⧸ N) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, ih, quotientAut_mk, pow_succ', MulAut.mul_apply]

/-- A fixed-point-free automorphism of a finite group induces a fixed-point-free automorphism on
the quotient by any invariant normal subgroup. -/
theorem fixedPointFree_quotient_of_fixedPointFree {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] {α : MulAut G} (hN : N.map α.toMonoidHom = N)
    (hfpf : MonoidHom.FixedPointFree α) :
    MonoidHom.FixedPointFree (QuotientGroup.congr N N α hN) := by
  let αN : MulAut ↥N := restrictAut N α hN
  have hαN_fpf : MonoidHom.FixedPointFree αN := fun x hx ↦
    Subtype.ext (hfpf x.1 (congrArg Subtype.val hx))
  intro q hq
  induction q using QuotientGroup.induction_on with
  | H g =>
    change (α g : G ⧸ N) = (g : G ⧸ N) at hq
    have hg : g⁻¹ * α g ∈ N := QuotientGroup.eq.mp hq.symm
    obtain ⟨n, hn⟩ := hαN_fpf.commutatorMap_surjective ⟨g⁻¹ * α g, hg⟩
    have hn_val : n.1 * (α n.1)⁻¹ = g⁻¹ * α g := by
      simpa [MonoidHom.commutatorMap_apply, div_eq_mul_inv, αN, restrictAut_apply] using
        congrArg Subtype.val hn
    have hfix : α (g * n.1) = g * n.1 := by
      rw [map_mul]
      calc α g * α n.1 = g * (g⁻¹ * α g) * α n.1 := by group
        _ = g * (n.1 * (α n.1)⁻¹) * α n.1 := by rw [← hn_val]
        _ = g * n.1 := by group
    have hgn : g * n.1 = 1 := hfpf (g * n.1) hfix
    exact (QuotientGroup.eq_one_iff g).mpr (eq_inv_of_mul_eq_one_left hgn ▸ N.inv_mem n.2)

/-! ### 2. Coprime Centralizer Lifting -/

/-- If `y` acts fixed-point-freely by conjugation on a finite normal subgroup `F ≤ Z` and
centralizes the quotient `Z / F`, then every coset of `F` in `Z` contains a centralizer of `y`,
and `|Z / F|` divides `|C_G(y) ∩ Z|`. -/
theorem fixedPointFree_conj_lifts_centralizer {G : Type*} [Group G] [Finite G]
    {F Z : Subgroup G} [F.Normal] (hFZ : F ≤ Z) {y : G}
    (hfpf : ∀ f ∈ F, y * f * y⁻¹ = f → f = 1)
    (hcent : ∀ z ∈ Z, z⁻¹ * (y * z * y⁻¹) ∈ F) :
    (∀ z ∈ Z, ∃ f ∈ F, Commute y (z * f)) ∧
      Nat.card (Z ⧸ F.subgroupOf Z) ∣ Nat.card ↥(Subgroup.centralizer ({y} : Set G) ⊓ Z) := by
  let αF : MulAut ↥F := MulAut.conjNormal y
  have hαF_fpf : MonoidHom.FixedPointFree αF := fun f hf ↦
    Subtype.ext (hfpf f.1 f.2 (congrArg Subtype.val hf))
  have hlift : ∀ z ∈ Z, ∃ f ∈ F, Commute y (z * f) := fun z hz ↦ by
    obtain ⟨f, hf⟩ := hαF_fpf.commutatorMap_surjective ⟨z⁻¹ * (y * z * y⁻¹), hcent z hz⟩
    have hf_val : f.1 * (y * f.1 * y⁻¹)⁻¹ = z⁻¹ * (y * z * y⁻¹) := by
      simpa [MonoidHom.commutatorMap_apply, div_eq_mul_inv, αF] using congrArg Subtype.val hf
    refine ⟨f.1, f.2, ?_⟩
    change y * (z * f.1) = (z * f.1) * y
    have hconj : y * (z * f.1) * y⁻¹ = z * f.1 := by
      calc y * (z * f.1) * y⁻¹ = (y * z * y⁻¹) * (y * f.1 * y⁻¹) := by group
        _ = z * (z⁻¹ * (y * z * y⁻¹)) * (y * f.1 * y⁻¹) := by group
        _ = z * (f.1 * (y * f.1 * y⁻¹)⁻¹) * (y * f.1 * y⁻¹) := by rw [← hf_val]
        _ = z * f.1 := by group
    calc y * (z * f.1) = (y * (z * f.1) * y⁻¹) * y := by group
      _ = (z * f.1) * y := by rw [hconj]
  refine ⟨hlift, ?_⟩
  let φ : ↥(Subgroup.centralizer ({y} : Set G) ⊓ Z) →* (Z ⧸ F.subgroupOf Z) :=
    (QuotientGroup.mk' (F.subgroupOf Z)).comp (Subgroup.inclusion inf_le_right)
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    induction q using QuotientGroup.induction_on with
    | H z =>
      obtain ⟨f, hfF, hcomm⟩ := hlift z.1 z.2
      have hmemC : z.1 * f ∈ Subgroup.centralizer ({y} : Set G) := by
        rw [Subgroup.mem_centralizer_iff]
        intro g hg
        rw [Set.mem_singleton_iff.mp hg]
        exact hcomm.eq
      refine ⟨⟨z.1 * f, ⟨hmemC, Z.mul_mem z.2 (hFZ hfF)⟩⟩, ?_⟩
      change ((⟨z.1 * f, Z.mul_mem z.2 (hFZ hfF)⟩ : ↥Z) : Z ⧸ F.subgroupOf Z) =
        (z : Z ⧸ F.subgroupOf Z)
      rw [QuotientGroup.eq]
      change (z.1 * f)⁻¹ * z.1 ∈ F
      have hval : (z.1 * f)⁻¹ * z.1 = f⁻¹ := by group
      rw [hval]
      exact F.inv_mem hfF
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun c hc ↦ by
    have hcF : c.1 ∈ F := (QuotientGroup.eq_one_iff (⟨c.1, c.2.2⟩ : ↥Z)).mp hc
    have hcomm : y * c.1 = c.1 * y :=
      Subgroup.mem_centralizer_iff.mp c.2.1 y (Set.mem_singleton y)
    exact Subtype.ext (hfpf c.1 hcF (by rw [hcomm]; group))
  exact dvd_of_eq (Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm)

/-! ### 3. Order Coprimality and Invariant Sylow Subgroups -/

/-- A fixed-point-free automorphism of prime order `r` of a finite group `G` satisfies
`Nat.Coprime r (Nat.card G)`. -/
theorem coprime_orderOf_natCard_of_fixedPointFree {G : Type*} [Group G] [Finite G]
    {α : MulAut G} (hord : (orderOf α).Prime) (hfpf : MonoidHom.FixedPointFree α) :
    Nat.Coprime (orderOf α) (Nat.card G) := by
  have : Fact (orderOf α).Prime := ⟨hord⟩
  let A : Subgroup (MulAut G) := Subgroup.zpowers α
  have hA : IsPGroup (orderOf α) A := IsPGroup.of_card (by rw [Nat.card_zpowers α, pow_one])
  have hfix : MulAction.fixedPoints A G = {1} := by
    ext g
    simp only [MulAction.mem_fixedPoints, Set.mem_singleton_iff]
    exact ⟨fun hg ↦ hfpf g (hg ⟨α, Subgroup.mem_zpowers α⟩), fun h ⟨a, _⟩ ↦ h ▸ map_one a⟩
  have hmod : Nat.card G ≡ 1 [MOD orderOf α] := by
    have h := hA.card_modEq_card_fixedPoints G
    have h1 : Nat.card (MulAction.fixedPoints A G) = 1 := by
      rw [hfix, Nat.card_coe_set_eq, Set.ncard_singleton]
    rwa [h1] at h
  refine hord.coprime_iff_not_dvd.mpr fun hdvd ↦ hord.ne_one ?_
  have h10 : 0 ≡ 1 [MOD orderOf α] := (Nat.modEq_zero_iff_dvd.mpr hdvd).symm.trans hmod
  exact Nat.dvd_one.mp ((Nat.modEq_iff_dvd' zero_le_one).mp h10)

/-- A fixed-point-free automorphism of prime order of a finite group stabilizes a Sylow
`q`-subgroup for every prime `q`. -/
theorem exists_invariant_sylow_of_fixedPointFree {G : Type*} [Group G] [Finite G]
    {α : MulAut G} (hord : (orderOf α).Prime) (hfpf : MonoidHom.FixedPointFree α)
    {q : ℕ} (hq : q.Prime) :
    ∃ Q : Sylow q G, (Q : Subgroup G).map α.toMonoidHom = (Q : Subgroup G) := by
  have : Fact (orderOf α).Prime := ⟨hord⟩
  have : Fact q.Prime := ⟨hq⟩
  let A : Subgroup (MulAut G) := Subgroup.zpowers α
  have hA : IsPGroup (orderOf α) A := IsPGroup.of_card (by rw [Nat.card_zpowers α, pow_one])
  have hcop : Nat.Coprime (orderOf α) (Nat.card G) :=
    coprime_orderOf_natCard_of_fixedPointFree hord hfpf
  have hnot_dvd : ¬ orderOf α ∣ Nat.card (Sylow q G) := fun hdvd ↦ by
    obtain ⟨P₀⟩ := Sylow.nonempty (p := q) (G := G)
    have hcard_sylow : Nat.card (Sylow q G) = (Subgroup.normalizer (P₀ : Set G)).index := by
      rw [Nat.card_congr P₀.equivQuotientNormalizer]; rfl
    exact (hord.coprime_iff_not_dvd.mp hcop)
      (hdvd.trans (hcard_sylow ▸ Subgroup.index_dvd_card _))
  obtain ⟨Q, hQ⟩ := hA.nonempty_fixed_point_of_prime_not_dvd_card (Sylow q G) hnot_dvd
  exact ⟨Q, congrArg (fun P : Sylow q G ↦ (P : Subgroup G)) (hQ ⟨α, Subgroup.mem_zpowers α⟩)⟩

/-! ### 4. Thompson's Lemma for Finite Soluble Groups -/

private theorem orderOf_prime_of_fpf_pow_eq_one {H : Type*} [Group H] [Nontrivial H]
    {β : MulAut H} {r : ℕ} (hr : r.Prime) (hpow : β ^ r = 1)
    (hfpf : MonoidHom.FixedPointFree β) : orderOf β = r := by
  have hβ_ne : β ≠ 1 := fun h1 ↦ by
    obtain ⟨x, hx⟩ := exists_ne (1 : H)
    exact hx (hfpf x (by simp [h1]))
  exact (hr.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
    (mt orderOf_eq_one_iff.mp hβ_ne)

private theorem injective_of_prime_card_of_apply_ne_one {X Y : Type*} [Group X] [Finite X]
    [Group Y] {r : ℕ} (hr : r.Prime) (hX : Nat.card X = r) {f : X →* Y} {x₀ : X}
    (hx₀ : f x₀ ≠ 1) : Function.Injective f := by
  rw [← MonoidHom.ker_eq_bot_iff]
  rcases hr.eq_one_or_self_of_dvd _ (hX ▸ Subgroup.card_subgroup_dvd_card f.ker) with h1 | htop
  · exact Subgroup.eq_bot_of_card_eq f.ker h1
  · exfalso
    have hker_top : f.ker = ⊤ := Subgroup.eq_top_of_card_eq f.ker (htop.trans hX.symm)
    exact hx₀ (MonoidHom.mem_ker.mp (hker_top.symm ▸ Subgroup.mem_top x₀))

private theorem isElemAbelian_of_minimal_inv_normal {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {α : MulAut G} {N : Subgroup G} [N.Normal]
    (hN_ne : N ≠ ⊥) (hN_inv : N.map α.toMonoidHom = N)
    (hN_min : ∀ H : Subgroup G, H.Normal → H ≠ ⊥ → H.map α.toMonoidHom = H → H ≤ N → H = N) :
    ∃ p : ℕ, p.Prime ∧ N.IsElemAbelian p ∧ IsPGroup p N := by
  have hcomm_bot : ⁅N, N⁆ = ⊥ := by
    by_contra hne
    have hinv : (⁅N, N⁆ : Subgroup G).map α.toMonoidHom = ⁅N, N⁆ := by
      rw [Subgroup.map_commutator, hN_inv]
    have heq : ⁅N, N⁆ = N :=
      hN_min ⁅N, N⁆ inferInstance hne hinv (Subgroup.commutator_le_left N N)
    have htop_comm : commutator ↥N = ⊤ := by
      apply Subgroup.map_injective N.subtype_injective
      rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top,
        Subgroup.range_subtype, heq]
    have hder : ∀ k : ℕ, Subgroup.derivedSeries ↥N k = ⊤ := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Subgroup.derivedSeries_succ, ih]; exact htop_comm
    obtain ⟨k, hk⟩ := Group.IsSolvable.solvable (G := ↥N)
    rw [hder k] at hk
    exact hN_ne (eq_bot_iff.mpr fun x hx ↦ by
      have hxbot : (⟨x, hx⟩ : ↥N) ∈ (⊥ : Subgroup ↥N) := hk ▸ Subgroup.mem_top _
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp hxbot)))
  have hN_comm : IsMulCommutative ↥N := ⟨⟨fun a b ↦ by
    have hmem : (⁅a.1, b.1⁆ : G) ∈ (⊥ : Subgroup G) := by
      rw [← hcomm_bot]
      exact Subgroup.commutator_mem_commutator a.2 b.2
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem
    exact Subtype.ext hmem⟩⟩
  have : Nontrivial ↥N := nontrivial_of_ne_bot hN_ne
  obtain ⟨p, hp, hp_dvd⟩ :=
    Nat.exists_prime_and_dvd (Nat.ne_of_gt (Finite.one_lt_card_iff_nontrivial.mpr this))
  have : Fact p.Prime := ⟨hp⟩
  let E : Subgroup G :=
    { carrier := {x : G | x ∈ N ∧ x ^ p = 1}
      one_mem' := ⟨N.one_mem, one_pow p⟩
      mul_mem' := fun {a b} ha hb ↦ ⟨N.mul_mem ha.1 hb.1, by
        have hcab : Commute a b := congrArg Subtype.val (hN_comm.1.1 ⟨a, ha.1⟩ ⟨b, hb.1⟩)
        rw [hcab.mul_pow, ha.2, hb.2, mul_one]⟩
      inv_mem' := fun {a} ha ↦ ⟨N.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hE_norm : E.Normal :=
    ⟨fun x hx g ↦ ⟨‹N.Normal›.conj_mem x hx.1 g, by rw [conj_pow, hx.2]; group⟩⟩
  have hE_inv : E.map α.toMonoidHom = E := by
    ext g
    simp only [Subgroup.mem_map, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ ⟨by rw [← hN_inv]; exact Subgroup.mem_map_of_mem _ hx.1,
        by rw [← map_pow, hx.2, map_one]⟩, fun hg ↦ ?_⟩
    rcases Subgroup.mem_map.mp (hN_inv.symm ▸ hg.1) with ⟨y, hy, hyx⟩
    have hxN : α⁻¹ g ∈ N := (by rw [← hyx]; exact α.symm_apply_apply y : α⁻¹ g = y) ▸ hy
    exact ⟨α⁻¹ g, ⟨hxN, by rw [← map_pow, hg.2, map_one]⟩, α.apply_symm_apply g⟩
  have hE_ne : E ≠ ⊥ := by
    have : Fintype ↥N := Fintype.ofFinite ↥N
    rw [Nat.card_eq_fintype_card] at hp_dvd
    obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card p hp_dvd (G := ↥N)
    have hx_ne : x.1 ≠ 1 := fun h1 ↦ hp.ne_one (by
      rw [← hx_ord, show x = 1 from Subtype.ext h1, orderOf_one])
    have hx_pow : x.1 ^ p = 1 :=
      congrArg Subtype.val (show x ^ p = 1 by rw [← hx_ord]; exact pow_orderOf_eq_one x)
    exact fun hbot ↦ hx_ne (Subgroup.mem_bot.mp (hbot ▸ (⟨x.2, hx_pow⟩ : x.1 ∈ E)))
  have hE_eq : E = N := hN_min E hE_norm hE_ne hE_inv fun _ hx ↦ hx.1
  have hpowN : ∀ x ∈ N, x ^ p = 1 := fun x hx ↦ (by rw [← hE_eq] at hx; exact hx.2)
  refine ⟨p, hp, ⟨hN_comm, hpowN⟩, fun x ↦ ⟨1, ?_⟩⟩
  rw [pow_one]
  exact Subtype.ext (hpowN x.1 x.2)

private theorem false_of_not_le_centralizer {G : Type*} [Group G] [Finite G]
    {α : MulAut G} {p q r : ℕ} [Fact p.Prime] (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hqr : q ≠ r) (hord : orderOf α = r) (hfpf : MonoidHom.FixedPointFree α)
    {N Q : Subgroup G} [N.Normal] (hN_ea : N.IsElemAbelian p) (hN_ne : N ≠ ⊥)
    (hN_inv : N.map α.toMonoidHom = N) (hQ_pgrp : IsPGroup q Q)
    (hQ_inv : Q.map α.toMonoidHom = Q) (hnot : ¬ Q ≤ Subgroup.centralizer (N : Set G)) :
    False := by
  have : Fact q.Prime := ⟨hq⟩
  let C : Subgroup G := Subgroup.centralizer (N : Set G)
  have hC_norm : C.Normal := ⟨fun c hc g ↦ by
    rw [Subgroup.mem_centralizer_iff] at hc ⊢
    intro n hn
    have hgn : g⁻¹ * n * g ∈ N := by simpa using ‹N.Normal›.conj_mem n hn g⁻¹
    have hcomm := hc (g⁻¹ * n * g) hgn
    calc n * (g * c * g⁻¹) = g * ((g⁻¹ * n * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * n * g)) * g⁻¹ := by rw [hcomm]
      _ = g * c * g⁻¹ * n := by group⟩
  let C₀ : Subgroup ↥Q := C.subgroupOf Q
  let Qbar := ↥Q ⧸ C₀
  have hQbar_pgrp : IsPGroup q Qbar :=
    hQ_pgrp.of_surjective (QuotientGroup.mk' C₀) (QuotientGroup.mk'_surjective C₀)
  have hC₀_ne_top : C₀ ≠ ⊤ := fun htop ↦ hnot fun x hx ↦ by
    have hxC₀ : (⟨x, hx⟩ : ↥Q) ∈ C₀ := by rw [htop]; trivial
    exact hxC₀
  have : Nontrivial Qbar := QuotientGroup.nontrivial_iff.mpr hC₀_ne_top
  have : Group.IsNilpotent Qbar := hQbar_pgrp.isNilpotent
  let Z : Subgroup Qbar := Subgroup.center Qbar
  have hZ_ne : Z ≠ ⊥ := Group.IsNilpotent.center_ne_bot Qbar
  let X := ↥(Subgroup.zpowers α)
  have hX_card : Nat.card X = r := by rw [Nat.card_zpowers α, hord]
  have hN_inv_X : ∀ x : X, N.map x.1.toMonoidHom = N := fun x ↦ map_eq_of_mem_zpowers hN_inv x.2
  have hQ_inv_X : ∀ x : X, Q.map x.1.toMonoidHom = Q := fun x ↦ map_eq_of_mem_zpowers hQ_inv x.2
  let φQ : X →* MulAut ↥Q :=
    { toFun := fun x ↦ restrictAut Q x.1 (hQ_inv_X x)
      map_one' := MulEquiv.ext fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ MulEquiv.ext fun _ ↦ Subtype.ext rfl }
  have hC₀_inv_X : ∀ x : X, C₀.map (φQ x).toMonoidHom = C₀ := fun x ↦ by
    have hC_mem : ∀ (γ : MulAut G), N.map γ.toMonoidHom = N → ∀ c ∈ C, γ c ∈ C := by
      intro γ hγ c hc
      rw [Subgroup.mem_centralizer_iff] at hc ⊢
      intro n hn
      rcases Subgroup.mem_map.mp (hγ.symm ▸ hn) with ⟨m, hm, rfl⟩
      change γ m * γ c = γ c * γ m
      rw [← map_mul, ← map_mul, hc m hm]
    ext y
    simp only [Subgroup.mem_map, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      Subgroup.mem_subgroupOf, C₀]
    refine ⟨fun ⟨w, hw, h⟩ ↦ h ▸ hC_mem x.1 (hN_inv_X x) w.1 hw, fun hy ↦
      ⟨(φQ x)⁻¹ y, hC_mem x.1⁻¹ (map_eq_of_mem_zpowers hN_inv (Subgroup.inv_mem _ x.2)) y.1 hy,
        (φQ x).apply_symm_apply y⟩⟩
  let φQbar : X →* MulAut Qbar :=
    { toFun := fun x ↦ quotientAut C₀ (φQ x) (hC₀_inv_X x)
      map_one' := MulEquiv.ext fun u ↦ by
        induction u using QuotientGroup.induction_on with | H w => simp [quotientAut_mk]
      map_mul' := fun _ _ ↦ MulEquiv.ext fun u ↦ by
        induction u using QuotientGroup.induction_on with | H w => simp [quotientAut_mk] }
  let φ : X →* MulAut ↥Z :=
    { toFun := fun x ↦ restrictAut Z (φQbar x)
        (Subgroup.characteristic_iff_map_eq.mp inferInstance (φQbar x))
      map_one' := MulEquiv.ext fun z ↦ Subtype.ext (by simp [restrictAut_apply])
      map_mul' := fun _ _ ↦ MulEquiv.ext fun z ↦ Subtype.ext (by simp [restrictAut_apply]) }
  let x₀ : X := ⟨α, Subgroup.mem_zpowers α⟩
  have hφ_inj : Function.Injective φ :=
    injective_of_prime_card_of_apply_ne_one hr hX_card (x₀ := x₀) fun hφx₀ ↦ by
      have hαQ_fpf : MonoidHom.FixedPointFree (φQ x₀) := fun w hw ↦
        Subtype.ext (hfpf w.1 (congrArg Subtype.val hw))
      have hαQbar_fpf : MonoidHom.FixedPointFree (φQbar x₀) :=
        fixedPointFree_quotient_of_fixedPointFree (hC₀_inv_X x₀) hαQ_fpf
      obtain ⟨z, hz_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hZ_ne
      have hfix : φQbar x₀ z.1 = z.1 := congrArg Subtype.val (DFunLike.congr_fun hφx₀ z)
      exact hz_ne (Subtype.ext (hαQbar_fpf z.1 hfix))
  let ψQ : ↥Q →* MulAut ↥N := (MulAut.conjNormal (H := N)).comp Q.subtype
  have hψQ_ker : ψQ.ker = C₀ := by
    ext w
    simp only [MonoidHom.mem_ker, MulEquiv.ext_iff, Subgroup.mem_subgroupOf,
      Subgroup.mem_centralizer_iff, ψQ, C₀, C]
    refine ⟨fun hw n hn ↦ ?_, fun hw n ↦ Subtype.ext (by
      change w.1 * n.1 * w.1⁻¹ = n.1; rw [← hw n.1 n.2]; group)⟩
    have h1 : w.1 * n * w.1⁻¹ = n := congrArg Subtype.val (hw ⟨n, hn⟩)
    calc n * w.1 = (w.1 * n * w.1⁻¹) * w.1 := by rw [h1]
      _ = w.1 * n := by group
  let ψQbar : Qbar →* MulAut ↥N := QuotientGroup.lift C₀ ψQ (fun _ hw ↦ hψQ_ker.symm ▸ hw)
  have hψQbar_inj : Function.Injective ψQbar := by
    rw [← MonoidHom.ker_eq_bot_iff]
    ext u
    induction u using QuotientGroup.induction_on with
    | H w =>
      rw [MonoidHom.mem_ker, Subgroup.mem_bot, QuotientGroup.eq_one_iff]
      change ψQ w = 1 ↔ w ∈ C₀
      rw [← MonoidHom.mem_ker, hψQ_ker]
  let ψZ : ↥Z →* MulAut ↥N := ψQbar.comp Z.subtype
  have hψZ_inj : Function.Injective ψZ := hψQbar_inj.comp Z.subtype_injective
  let ρX : X →* MulAut ↥N :=
    { toFun := fun x ↦ restrictAut N x.1 (hN_inv_X x)
      map_one' := MulEquiv.ext fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ MulEquiv.ext fun _ ↦ Subtype.ext rfl }
  have hρX_inj : Function.Injective ρX :=
    injective_of_prime_card_of_apply_ne_one hr hX_card (x₀ := x₀) fun hρx₀ ↦ by
      obtain ⟨m, hm_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN_ne
      exact hm_ne (Subtype.ext (hfpf m.1 (congrArg Subtype.val (DFunLike.congr_fun hρx₀ m))))
  let ρAut : ↥Z ⋊[φ] X →* MulAut ↥N :=
    SemidirectProduct.lift ψZ ρX fun x ↦ MonoidHom.ext fun ⟨u, _⟩ ↦ MulEquiv.ext fun m ↦ by
      induction u using QuotientGroup.induction_on with
      | H w =>
        apply Subtype.ext
        change x.1 w.1 * m.1 * (x.1 w.1)⁻¹ = x.1 (w.1 * x.1⁻¹ m.1 * w.1⁻¹)
        simp [map_mul, map_inv]
  have hZ_pgrp : IsPGroup q ↥Z := hQbar_pgrp.to_subgroup Z
  have hρAut_inj : Function.Injective ρAut := by
    rw [injective_iff_map_eq_one]
    rintro ⟨z, x⟩ hzx
    have hmul : ψZ z * ρX x = 1 := hzx
    have heq_inv : ψZ z = (ρX x)⁻¹ := eq_inv_of_mul_eq_one_left hmul
    obtain ⟨k, hk⟩ := hZ_pgrp z
    have hd₁ : orderOf (ψZ z) ∣ q ^ k :=
      orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hk, map_one])
    have hx_pow : x ^ r = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hX_card ▸ orderOf_dvd_natCard x)
    have hd₂ : orderOf (ψZ z) ∣ r := by
      rw [heq_inv, orderOf_inv]
      exact orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hx_pow, map_one])
    have hcop_qr : Nat.Coprime (q ^ k) r := ((Nat.coprime_primes hq hr).mpr hqr).pow_left k
    have hψz1 : ψZ z = 1 :=
      orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop_qr.gcd_eq_one ▸ Nat.dvd_gcd hd₁ hd₂))
    have hz1 : z = 1 := hψZ_inj (hψz1.trans (map_one ψZ).symm)
    have hx1 : x = 1 := hρX_inj ((by simpa [hψz1] using hmul : ρX x = 1).trans (map_one ρX).symm)
    exact SemidirectProduct.ext hz1 hx1
  let _ : CommGroup ↥N := hN_ea.commGroup
  let _ : Module (ZMod p) (Additive ↥N) := hN_ea.moduleZMod
  let autToEnd : MulAut ↥N →* Module.End (ZMod p) (Additive ↥N) :=
    { toFun := fun f ↦ f.toMonoidHom.toZModLinearMap p
      map_one' := LinearMap.ext fun _ ↦ by simp
      map_mul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  have haut_inj : Function.Injective autToEnd := fun _ _ h ↦
    MulEquiv.ext fun m ↦ Additive.ofMul.injective (by
      simpa [autToEnd] using LinearMap.congr_fun h (Additive.ofMul m))
  let ρ : Representation (ZMod p) (↥Z ⋊[φ] X) (Additive ↥N) := autToEnd.comp ρAut
  obtain ⟨v, hv0, hv_fix⟩ :=
    aschbacher_exists_nonzero_fixed_of_abelian hq hr hpq hZ_pgrp hX_card φ hφ_inj ρ
      (haut_inj.comp hρAut_inj)
  have hm_fix : α (Additive.toMul v).1 = (Additive.toMul v).1 := congrArg Subtype.val
    (by simpa [ρ, autToEnd, ρAut, ρX, x₀] using congrArg Additive.toMul (hv_fix x₀))
  exact hv0 (Additive.toMul.injective ((Subtype.ext (hfpf _ hm_fix)).trans toMul_zero.symm))

private theorem isNilpotent_of_fixedPointFree_prime_order_aux.{u} :
    ∀ n : ℕ, ∀ {G : Type u} [Group G] [Finite G] [Group.IsSolvable G],
      Nat.card G = n → ∀ {α : MulAut G}, (orderOf α).Prime →
      MonoidHom.FixedPointFree α → Group.IsNilpotent G := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ _ hn α hord hfpf
    by_cases hsub : Subsingleton G
    · exact Group.isNilpotent_of_subsingleton
    · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
      set r := orderOf α with hr_def
      have hr : r.Prime := hord
      have hcop_G : Nat.Coprime r (Nat.card G) :=
        coprime_orderOf_natCard_of_fixedPointFree hord hfpf
      have hex : ∃ k : ℕ, ∃ H : Subgroup G,
          H.Normal ∧ H ≠ ⊥ ∧ H.map α.toMonoidHom = H ∧ Nat.card H = k :=
        ⟨Nat.card (⊤ : Subgroup G), ⊤, inferInstance, top_ne_bot,
          Subgroup.map_top_of_surjective _ α.surjective, rfl⟩
      obtain ⟨N, hN_norm, hN_ne, hN_inv, hN_card⟩ := Nat.find_spec hex
      have hN_min : ∀ H : Subgroup G, H.Normal → H ≠ ⊥ → H.map α.toMonoidHom = H →
          H ≤ N → H = N := fun H hHn hHne hHinv hHN ↦
        Subgroup.eq_of_le_of_card_ge hHN (hN_card ▸ Nat.find_min' hex ⟨H, hHn, hHne, hHinv, rfl⟩)
      obtain ⟨p, hp, hN_ea, hN_pgrp⟩ := isElemAbelian_of_minimal_inv_normal hN_ne hN_inv hN_min
      have : Fact p.Prime := ⟨hp⟩
      by_cases hN_top : N = ⊤
      · have : IsMulCommutative G := ⟨⟨fun a b ↦ congrArg Subtype.val
          (hN_ea.isMulCommutative.1.1 ⟨a, hN_top ▸ trivial⟩ ⟨b, hN_top ▸ trivial⟩)⟩⟩
        exact CommGroup.isNilpotent
      · have hquot_nilp : ∀ (M : Subgroup G) [M.Normal],
            M ≠ ⊥ → M ≠ ⊤ → M.map α.toMonoidHom = M → Group.IsNilpotent (G ⧸ M) := by
          intro M _ hM_ne hM_top hM_inv
          let β := quotientAut M α hM_inv
          have hβ_fpf : MonoidHom.FixedPointFree β :=
            fixedPointFree_quotient_of_fixedPointFree hM_inv hfpf
          have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.mpr hM_top
          have hβ_pow : β ^ r = 1 := MulEquiv.ext fun q ↦ by
            induction q using QuotientGroup.induction_on with
            | H g => rw [quotientAut_pow_mk, hr_def, pow_orderOf_eq_one]; rfl
          have hβ_ord : orderOf β = r := orderOf_prime_of_fpf_pow_eq_one hr hβ_pow hβ_fpf
          have : Nontrivial ↥M := nontrivial_of_ne_bot hM_ne
          have hM_gt1 : 1 < Nat.card ↥M := Finite.one_lt_card_iff_nontrivial.mpr this
          have hcard_lt : Nat.card (G ⧸ M) < n := by
            rw [← hn]
            have hlag := Subgroup.card_mul_index M
            rw [Subgroup.index_eq_card] at hlag
            have hpos : 0 < Nat.card (G ⧸ M) := Nat.card_pos
            nlinarith
          exact ih (Nat.card (G ⧸ M)) hcard_lt rfl (hβ_ord ▸ hr) hβ_fpf
        have hGN_nilp : Group.IsNilpotent (G ⧸ N) := hquot_nilp N hN_ne hN_top hN_inv
        by_cases hother : ∃ M : Subgroup G,
            M.Normal ∧ M ≠ ⊥ ∧ M.map α.toMonoidHom = M ∧ ¬ N ≤ M
        · obtain ⟨M, hM_norm, hM_ne, hM_inv, hnot_le⟩ := hother
          have : Group.IsNilpotent (G ⧸ M) :=
            hquot_nilp M hM_ne (fun ht ↦ hnot_le (ht ▸ le_top)) hM_inv
          have hinf_bot : N ⊓ M = ⊥ := by
            by_contra hne
            have hinv : (N ⊓ M).map α.toMonoidHom = N ⊓ M := by
              rw [Subgroup.map_inf N M α.toMonoidHom α.injective, hN_inv, hM_inv]
            exact hnot_le ((hN_min (N ⊓ M) inferInstance hne hinv inf_le_left) ▸ inf_le_right)
          let ψ : G →* (G ⧸ N) × (G ⧸ M) := (QuotientGroup.mk' N).prod (QuotientGroup.mk' M)
          refine Subgroup.isNilpotent_of_ker_le_center ψ fun g hg ↦ ?_
          rw [MonoidHom.mem_ker, Prod.ext_iff] at hg
          have hg1 : g = 1 := Subgroup.mem_bot.mp (hinf_bot ▸
            ⟨(QuotientGroup.eq_one_iff g).mp hg.1, (QuotientGroup.eq_one_iff g).mp hg.2⟩)
          exact hg1 ▸ Subgroup.one_mem _
        · push Not at hother
          by_cases hGN_p : IsPGroup p (G ⧸ N)
          · obtain ⟨a, ha⟩ := hGN_p.exists_card_eq
            obtain ⟨b, hb⟩ := hN_pgrp.exists_card_eq
            have hG_card : Nat.card G = p ^ (b + a) := by
              have hlag := Subgroup.card_mul_index N
              rw [Subgroup.index_eq_card, ha, hb, ← pow_add] at hlag
              exact hlag.symm
            exact (IsPGroup.of_card hG_card).isNilpotent
          · exfalso
            have hex_q : ∃ q ∈ (Nat.card (G ⧸ N)).primeFactors,
                q ≠ p ∧ Subgroup.pCore q (G ⧸ N) ≠ ⊥ := by
              by_contra hall
              push Not at hall
              have hle : (⊤ : Subgroup (G ⧸ N)) ≤ Subgroup.pCore p (G ⧸ N) := by
                rw [← Subgroup.fittingSubgroup_eq_top_iff.mpr hGN_nilp,
                  Subgroup.fittingSubgroup_eq_iSup_pCore]
                refine iSup₂_le fun q hq ↦ ?_
                by_cases hqp : q = p
                · subst hqp; exact le_rfl
                · rw [hall q hq hqp]; exact bot_le
              exact hGN_p (Subgroup.pCore_eq_top_iff.mp (top_unique hle))
            obtain ⟨q, hq_mem, hqp, hO_ne⟩ := hex_q
            have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
            have : Fact q.Prime := ⟨hq⟩
            have hpq : p ≠ q := hqp.symm
            have hqr : q ≠ r := fun heq ↦ by
              subst heq
              have hlag := Subgroup.card_mul_index N
              rw [Subgroup.index_eq_card] at hlag
              exact (hr.coprime_iff_not_dvd.mp hcop_G)
                ((Nat.dvd_of_mem_primeFactors hq_mem).trans (hlag ▸ dvd_mul_left _ _))
            let αbar := quotientAut N α hN_inv
            let O : Subgroup (G ⧸ N) := Subgroup.pCore q (G ⧸ N)
            have hO_pgrp : IsPGroup q O := Subgroup.isPGroup_pCore q (G ⧸ N)
            have hO_inv : O.map αbar.toMonoidHom = O :=
              Subgroup.characteristic_iff_map_eq.mp inferInstance αbar
            let K : Subgroup G := O.comap (QuotientGroup.mk' N)
            have hN_le_K : N ≤ K := fun g hg ↦ by
              change (g : G ⧸ N) ∈ O; rw [(QuotientGroup.eq_one_iff g).mpr hg]; exact O.one_mem
            have hK_ne : K ≠ ⊥ := fun hbot ↦ hN_ne (le_bot_iff.mp (hbot ▸ hN_le_K))
            have hK_inv : K.map α.toMonoidHom = K := by
              ext g
              simp only [Subgroup.mem_map, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
                Subgroup.mem_comap, QuotientGroup.mk'_apply, K]
              refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ by
                rw [← quotientAut_mk N α hN_inv x, ← hO_inv]
                exact Subgroup.mem_map_of_mem αbar.toMonoidHom hx, fun hg ↦ ?_⟩
              refine ⟨α⁻¹ g, ?_, α.apply_symm_apply g⟩
              have h1 : αbar ((α⁻¹ g : G) : G ⧸ N) ∈ O := by
                rw [quotientAut_mk, show α (α⁻¹ g) = g from α.apply_symm_apply g]; exact hg
              rcases Subgroup.mem_map.mp (hO_inv.symm ▸ h1) with ⟨y, hy, hyx⟩
              exact (αbar.injective hyx.symm : ((α⁻¹ g : G) : G ⧸ N) = y) ▸ hy
            let αK := restrictAut K α hK_inv
            have hαK_fpf : MonoidHom.FixedPointFree αK := fun x hx ↦
              Subtype.ext (hfpf x.1 (congrArg Subtype.val hx))
            have : Nontrivial ↥K := nontrivial_of_ne_bot hK_ne
            have hαK_pow : αK ^ r = 1 := MulEquiv.ext fun x ↦ Subtype.ext (by
              rw [restrictAut_pow_apply, hr_def, pow_orderOf_eq_one]; rfl)
            have hαK_ord : orderOf αK = r := orderOf_prime_of_fpf_pow_eq_one hr hαK_pow hαK_fpf
            obtain ⟨Q₀, hQ₀_inv⟩ :=
              exists_invariant_sylow_of_fixedPointFree (hαK_ord ▸ hr) hαK_fpf hq
            let Q : Subgroup G := (Q₀ : Subgroup ↥K).map K.subtype
            have hQ_pgrp : IsPGroup q Q := Q₀.isPGroup.map K.subtype
            have hQ_inv : Q.map α.toMonoidHom = Q := by
              have hcomm : α.toMonoidHom.comp K.subtype = K.subtype.comp αK.toMonoidHom :=
                MonoidHom.ext fun _ ↦ rfl
              calc Q.map α.toMonoidHom = (Q₀ : Subgroup ↥K).map (α.toMonoidHom.comp K.subtype) :=
                    Subgroup.map_map _ _ _
                _ = ((Q₀ : Subgroup ↥K).map αK.toMonoidHom).map K.subtype := by
                    rw [hcomm, ← Subgroup.map_map]
                _ = Q := by rw [hQ₀_inv]
            by_cases hQC : Q ≤ Subgroup.centralizer (N : Set G)
            · have hK_card : Nat.card ↥K = Nat.card ↥O * Nat.card ↥N := by
                let πK : ↥K →* ↥O :=
                  { toFun := fun x ↦ ⟨QuotientGroup.mk' N x.1, x.2⟩
                    map_one' := Subtype.ext (map_one _)
                    map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
                have hπK_surj : Function.Surjective πK := fun ⟨u, hu⟩ ↦ by
                  induction u using QuotientGroup.induction_on with
                  | H g => exact ⟨⟨g, hu⟩, Subtype.ext rfl⟩
                have hker_card : Nat.card πK.ker = Nat.card ↥N := Nat.card_congr
                  ⟨fun x ↦ ⟨x.1.1,
                      (QuotientGroup.eq_one_iff x.1.1).mp (congrArg Subtype.val x.2)⟩,
                   fun x ↦ ⟨⟨x.1, hN_le_K x.2⟩,
                      Subtype.ext ((QuotientGroup.eq_one_iff x.1).mpr x.2)⟩,
                   fun _ ↦ rfl, fun _ ↦ rfl⟩
                have hlag := Subgroup.card_mul_index πK.ker
                rw [Subgroup.index_eq_card, hker_card,
                  Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πK hπK_surj).toEquiv,
                  mul_comm] at hlag
                exact hlag.symm
              obtain ⟨a, ha⟩ := hO_pgrp.exists_card_eq
              obtain ⟨b, hb⟩ := hN_pgrp.exists_card_eq
              have hQ_card : Nat.card ↥Q = Nat.card ↥O := by
                have heQ := (Subgroup.equivMapOfInjective (Q₀ : Subgroup ↥K) K.subtype
                  K.subtype_injective).toEquiv
                rw [← Nat.card_congr heQ, Sylow.card_eq_multiplicity Q₀, hK_card, ha, hb,
                  Nat.factorization_mul (pow_ne_zero a hq.ne_zero) (pow_ne_zero b hp.ne_zero),
                  Finsupp.add_apply, hq.factorization_pow, hp.factorization_pow,
                  Finsupp.single_eq_same, Finsupp.single_eq_of_ne hqp, add_zero]
              have hQ_ne : Q ≠ ⊥ := by
                have : Nontrivial ↥O := nontrivial_of_ne_bot hO_ne
                have h1 : 1 < Nat.card ↥Q := hQ_card ▸ Finite.one_lt_card_iff_nontrivial.mpr this
                have : Nontrivial ↥Q := Finite.one_lt_card_iff_nontrivial.mp h1
                obtain ⟨x, hx⟩ := exists_ne (1 : ↥Q)
                exact fun hbot ↦ hx (Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ x.2)))
              have hNQ_bot : N ⊓ Q = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
                obtain ⟨k₁, hk₁⟩ := hN_pgrp ⟨x, hx.1⟩
                obtain ⟨k₂, hk₂⟩ := hQ_pgrp ⟨x, hx.2⟩
                have hcop_pq : Nat.Coprime (p ^ k₁) (q ^ k₂) :=
                  ((Nat.coprime_primes hp hq).mpr hpq).pow k₁ k₂
                exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp
                  (hcop_pq.gcd_eq_one ▸ Nat.dvd_gcd
                    (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hk₁))
                    (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hk₂)))))
              have hsup_eq : N ⊔ Q = K := by
                have hle : N ⊔ Q ≤ K := sup_le hN_le_K (by rintro _ ⟨x, _, rfl⟩; exact x.2)
                let μ : ↥N × ↥Q → ↥(N ⊔ Q) := fun pq ↦
                  ⟨pq.1.1 * pq.2.1, Subgroup.mul_mem _ ((le_sup_left : N ≤ N ⊔ Q) pq.1.2)
                    ((le_sup_right : Q ≤ N ⊔ Q) pq.2.2)⟩
                have hμ_inj : Function.Injective μ := by
                  rintro ⟨n₁, q₁⟩ ⟨n₂, q₂⟩ h
                  have heq : n₁.1 * q₁.1 = n₂.1 * q₂.1 := congrArg Subtype.val h
                  have hmem : n₂.1⁻¹ * n₁.1 ∈ N ⊓ Q := ⟨N.mul_mem (N.inv_mem n₂.2) n₁.2, by
                    have hqeq : n₂.1⁻¹ * n₁.1 = q₂.1 * q₁.1⁻¹ := by
                      calc n₂.1⁻¹ * n₁.1 = n₂.1⁻¹ * (n₁.1 * q₁.1) * q₁.1⁻¹ := by group
                        _ = n₂.1⁻¹ * (n₂.1 * q₂.1) * q₁.1⁻¹ := by rw [heq]
                        _ = q₂.1 * q₁.1⁻¹ := by group
                    exact hqeq ▸ Q.mul_mem q₂.2 (Q.inv_mem q₁.2)⟩
                  rw [hNQ_bot, Subgroup.mem_bot] at hmem
                  have hn_eq : n₁.1 = n₂.1 := (eq_of_inv_mul_eq_one hmem).symm
                  exact Prod.ext (Subtype.ext hn_eq) (Subtype.ext (mul_left_cancel (hn_eq ▸ heq)))
                have hcard_ge : Nat.card ↥K ≤ Nat.card ↥(N ⊔ Q) := by
                  have h1 := Nat.card_le_card_of_injective μ hμ_inj
                  rwa [Nat.card_prod, hQ_card, mul_comm, ← hK_card] at h1
                exact Subgroup.eq_of_le_of_card_ge hle hcard_ge
              have hQ₀_norm : (Q₀ : Subgroup ↥K).Normal := ⟨fun x hx k ↦ by
                have hk_norm : k.1 ∈ Subgroup.normalizer (Q : Set G) := by
                  have hle : N ⊔ Q ≤ Subgroup.normalizer (Q : Set G) :=
                    sup_le (fun n hn ↦ (Subgroup.mem_normalizer_iff).mpr fun g ↦
                      ⟨fun hg ↦ by
                        have hc := Subgroup.mem_centralizer_iff.mp (hQC hg) n hn
                        rw [show n * g * n⁻¹ = g by rw [hc]; group]; exact hg,
                       fun hg ↦ by
                        have hc := Subgroup.mem_centralizer_iff.mp (hQC hg) n hn
                        have : g = n * g * n⁻¹ := by
                          calc g = n⁻¹ * ((n * g * n⁻¹) * n) := by group
                            _ = n⁻¹ * (n * (n * g * n⁻¹)) := by rw [← hc]
                            _ = n * g * n⁻¹ := by group
                        exact this ▸ hg⟩) Subgroup.le_normalizer
                  exact hle (hsup_eq.symm ▸ k.2)
                have hconjQ : k.1 * x.1 * k.1⁻¹ ∈ Q :=
                  (Subgroup.mem_normalizer_iff.mp hk_norm x.1).mp
                    (Subgroup.mem_map_of_mem K.subtype hx)
                rcases Subgroup.mem_map.mp hconjQ with ⟨y, hy, hy_eq⟩
                exact (Subtype.ext hy_eq.symm : k * x * k⁻¹ = y) ▸ hy⟩
              have hQ₀_char := Sylow.characteristic_of_normal Q₀ hQ₀_norm
              have hQ_norm : Q.Normal := ⟨fun x hx g ↦ by
                rcases Subgroup.mem_map.mp hx with ⟨y, hy, rfl⟩
                have hmap := Subgroup.characteristic_iff_map_eq.mp hQ₀_char (MulAut.conjNormal g)
                have hmem : MulAut.conjNormal g y ∈ (Q₀ : Subgroup ↥K) := by
                  rw [← hmap]; exact Subgroup.mem_map_of_mem (MulAut.conjNormal g).toMonoidHom hy
                exact Subgroup.mem_map_of_mem K.subtype hmem⟩
              have hN_le_Q : N ≤ Q := hother Q hQ_norm hQ_ne hQ_inv
              exact hN_ne (le_bot_iff.mp (hNQ_bot ▸ le_inf le_rfl hN_le_Q))
            · exact false_of_not_le_centralizer hq hr hpq hqr hr_def.symm hfpf hN_ea hN_ne
                hN_inv hQ_pgrp hQ_inv hQC

/-- **Thompson's lemma for finite soluble groups**: if a finite soluble group admits a
fixed-point-free automorphism of prime order, then it is nilpotent. -/
theorem isNilpotent_of_fixedPointFree_prime_order {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {α : MulAut G} (hord : (orderOf α).Prime)
    (hfpf : MonoidHom.FixedPointFree α) : Group.IsNilpotent G :=
  isNilpotent_of_fixedPointFree_prime_order_aux (Nat.card G) rfl hord hfpf

/-! ### 5. Subgroup-Conjugation Corollary -/

private def conjAutOfMemNormalizer {G : Type*} [Group G] {H : Subgroup G} {y : G}
    (hy : y ∈ Subgroup.normalizer (H : Set G)) : MulAut ↥H where
  toFun a := ⟨y * a.1 * y⁻¹, (Subgroup.mem_normalizer_iff.mp hy a.1).mp a.2⟩
  invFun a := ⟨y⁻¹ * a.1 * y, by
    have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hy) a.1).mp a.2
    simpa using this⟩
  left_inv a := Subtype.ext (by group)
  right_inv a := Subtype.ext (by group)
  map_mul' a b := Subtype.ext (by
    change y * (a.1 * b.1) * y⁻¹ = (y * a.1 * y⁻¹) * (y * b.1 * y⁻¹); group)

private theorem conjAutOfMemNormalizer_pow_apply {G : Type*} [Group G] {H : Subgroup G} {y : G}
    (hy : y ∈ Subgroup.normalizer (H : Set G)) (k : ℕ) (a : ↥H) :
    ((conjAutOfMemNormalizer hy ^ k) a).1 = y ^ k * a.1 * (y ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply]
    change y * ((conjAutOfMemNormalizer hy ^ k) a).1 * y⁻¹ =
      y ^ (k + 1) * a.1 * (y ^ (k + 1))⁻¹
    rw [ih, pow_succ']; group

/-- Subgroup-conjugation form of Thompson's lemma: if an element `y` of prime order normalizes a
subgroup `H` of a finite soluble group `G` and satisfies `C_G(y) ∩ H = 1`, then `H` is nilpotent
and `gcd(orderOf y, |H|) = 1`. -/
theorem isNilpotent_subgroup_of_fixedPointFree_conj {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {H : Subgroup G} {y : G}
    (hy : y ∈ Subgroup.normalizer (H : Set G)) (hord : (orderOf y).Prime)
    (hfpf : Subgroup.centralizer ({y} : Set G) ⊓ H = ⊥) :
    Group.IsNilpotent H ∧ Nat.Coprime (orderOf y) (Nat.card H) := by
  by_cases hH : H = ⊥
  · subst hH
    exact ⟨Group.isNilpotent_of_subsingleton, by simp⟩
  · have : Nontrivial ↥H := nontrivial_of_ne_bot hH
    let α : MulAut ↥H := conjAutOfMemNormalizer hy
    have hα_fpf : MonoidHom.FixedPointFree α := fun a ha ↦ by
      have hconj : y * a.1 * y⁻¹ = a.1 := congrArg Subtype.val ha
      have hcomm : y * a.1 = a.1 * y := by
        calc y * a.1 = (y * a.1 * y⁻¹) * y := by group
          _ = a.1 * y := by rw [hconj]
      have haC : a.1 ∈ Subgroup.centralizer ({y} : Set G) := by
        rw [Subgroup.mem_centralizer_iff]
        intro g hg
        rw [Set.mem_singleton_iff.mp hg]
        exact hcomm
      exact Subtype.ext (Subgroup.mem_bot.mp (hfpf ▸ ⟨haC, a.2⟩))
    have hα_pow : α ^ orderOf y = 1 := MulEquiv.ext fun a ↦ Subtype.ext (by
      rw [conjAutOfMemNormalizer_pow_apply, pow_orderOf_eq_one]; simp)
    have hα_ord : orderOf α = orderOf y := orderOf_prime_of_fpf_pow_eq_one hord hα_pow hα_fpf
    exact ⟨isNilpotent_of_fixedPointFree_prime_order (hα_ord ▸ hord) hα_fpf,
      hα_ord ▸ coprime_orderOf_natCard_of_fixedPointFree (hα_ord ▸ hord) hα_fpf⟩

end Papers.arxiv_2411_19837
